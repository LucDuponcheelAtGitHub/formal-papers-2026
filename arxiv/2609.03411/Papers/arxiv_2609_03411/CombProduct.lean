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
# AVD Total Coloring of Comb Products (`arXiv:2609.03411`, Section 6)

Formalization of Section 6 of Amitayu Banerjee, J. Geetha, and K. Somasundaram,
*Adjacent vertex distinguishing total chromatic number of graph products* (`arXiv:2609.03411`),
staged in `AVD_total_coloring_of_Product.tex`.

Using `Δ(G ▷_o H) = max (Δ(G) + deg_H(o)) Δ(H)` (`maxDegree_combProd`; line 979 of
the source displays an extra `Δ(G) + Δ(H)` term, while Cases (I)–(II) use the true value), we
unify Cases (I)–(II) over `Fin (Δ(G) + 2) ⊕ (Fin (deg_H(o) + 1) ⊕ Fin (Δ(G ▷_o H) - (Δ(G) +
deg_H(o))))`: `combProdColoring` glues `fG` on `G` with recolored fiber colorings `fH v` of `H`
matching `fG` at `o`, avoiding an incident `G`-edge color, and mapping `H`-edges at `o` onto
`Fin (deg_H(o) + 1) \ {d_v}`. Injectivity of `d_v` when `|V| ≤ deg_H(o) + 1` gives Theorem 6.1,
while an AVD `fG` removes the order bound (Theorem 6.2). `combProdUniqueLeftIso` and concrete
`[Nontrivial]` witnesses on $K_2 \triangleright_0 K_2$ and $C_4 \triangleright_0 K_2$ are included.

## Main declarations

- **Construction & Claim 5**: `combProdUniqueLeftIso`, `combProdEdgeColor`, `combProdColoringFun`,
  `combProdColoringFun_valid`, `combProdColoring`, `claim5_combProd_avd_total_coloring`.
- **Main theorems**: `satisfiesAvdTotalColoringConjecture_combProd_of_card_le`,
  `satisfiesAvdTotalColoringConjecture_combProd_of_connected`,
  `satisfiesAvdTotalColoringConjecture_combProd`,
  `IsAvdTotalType.satisfiesAvdTotalColoringConjecture_combProd`.
- **Concrete witnesses ($K_2 \triangleright_0 K_2$ and $C_4 \triangleright_0 K_2$)**:
  `satisfiesAvdTotalColoringConjecture_top_fin_two_combProd`,
  `isAvdTotalType_completeBipartite_fin_two`,
  `satisfiesAvdTotalColoringConjecture_c4_combProd_k2`.

## Source correspondence

- `AVD_total_coloring_of_Product.tex`, Section 6 (lines 970–1188):
  - Theorem 6.1 (`AVD_total_coloring_of_Product.tex:972-976`):
    `satisfiesAvdTotalColoringConjecture_combProd_of_card_le`,
    `satisfiesAvdTotalColoringConjecture_combProd_of_connected`.
  - Claim 5 (`AVD_total_coloring_of_Product.tex:1110-1138`): `combProdColoringFun_valid`,
    `combProdColoring`, `claim5_combProd_avd_total_coloring`.
  - Theorem 6.2 (`AVD_total_coloring_of_Product.tex:1155-1157`):
    `satisfiesAvdTotalColoringConjecture_combProd`,
    `IsAvdTotalType.satisfiesAvdTotalColoringConjecture_combProd`.
-/

public section

namespace Papers.arxiv_2609_03411

open SimpleGraph

/-! ### Explicit AVD total coloring construction on comb products -/

section Construction

variable {V W α β : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- When `V` has a unique vertex, the comb product `G.combProd H o` is isomorphic to `H`. -/
@[expose] def combProdUniqueLeftIso [Unique V] (G : SimpleGraph V) (H : SimpleGraph W) (o : W) :
    combProd G H o ≃g H where
  toFun x := x.2
  invFun w := (default, w)
  left_inv x := Prod.ext (Unique.uniq _ x.1).symm rfl
  right_inv _ := rfl
  map_rel_iff' := fun {x y} ↦ by
    dsimp; rw [combProd_adj]; have hxy : x.1 = y.1 := Subsingleton.elim x.1 y.1
    exact ⟨fun hH ↦ Or.inr ⟨hxy, hH⟩,
      fun h ↦ h.elim (fun hG ↦ absurd hxy (G.ne_of_adj hG.1)) And.right⟩

@[simp, grind =] theorem combProdUniqueLeftIso_apply [Unique V] (G : SimpleGraph V)
    (H : SimpleGraph W) (o : W) (x : V × W) : combProdUniqueLeftIso G H o x = x.2 := rfl

@[simp, grind =] theorem combProdUniqueLeftIso_symm_apply [Unique V] (G : SimpleGraph V)
    (H : SimpleGraph W) (o : W) (w : W) :
    (combProdUniqueLeftIso G H o).symm w = (default, w) := rfl

lemma combProd_adj_spine_of_ne {o : W} {x y : V × W} (hxy : (combProd G H o).Adj x y)
    (hne : x.1 ≠ y.1) : G.Adj x.1 y.1 ∧ x.2 = o ∧ y.2 = o :=
  (combProd_adj.mp hxy).elim id (fun h ↦ absurd h.1 hne)

lemma combProd_adj_fiber_of_eq {o : W} {x y : V × W} (hxy : (combProd G H o).Adj x y)
    (heq : x.1 = y.1) : H.Adj x.2 y.2 :=
  (combProd_adj.mp hxy).elim (fun h ↦ absurd heq (G.ne_of_adj h.1)) And.right

/-- Color assignment on an ordered adjacent pair `(x, y)` in `G.combProd H o`: fiber edges in `H_v`
receive `fH v`, while spine edges along `G` receive `Sum.inl (fG _)`. -/
@[expose] def combProdEdgeColor [DecidableEq V] (o : W) (fG : G.totalGraph.Coloring α)
    (fH : V → H.totalGraph.Coloring (α ⊕ β)) (x y : V × W) (hxy : (combProd G H o).Adj x y) :
    α ⊕ β :=
  if hx : x.1 = y.1 then fH x.1 (Sum.inr ⟨s(x.2, y.2), combProd_adj_fiber_of_eq hxy hx⟩)
  else Sum.inl (fG (Sum.inr ⟨s(x.1, y.1), (combProd_adj_spine_of_ne hxy hx).1⟩))

lemma combProdEdgeColor_def [DecidableEq V] (o : W) (fG : G.totalGraph.Coloring α)
    (fH : V → H.totalGraph.Coloring (α ⊕ β)) (x y : V × W) (hxy : (combProd G H o).Adj x y) :
    combProdEdgeColor o fG fH x y hxy =
      if hx : x.1 = y.1 then fH x.1 (Sum.inr ⟨s(x.2, y.2), combProd_adj_fiber_of_eq hxy hx⟩)
      else Sum.inl (fG (Sum.inr ⟨s(x.1, y.1), (combProd_adj_spine_of_ne hxy hx).1⟩)) := rfl

/-- Symmetry of `combProdEdgeColor` under swapping endpoints of an edge in `G.combProd H o`. -/
lemma combProdEdgeColor_symm [DecidableEq V] (o : W) (fG : G.totalGraph.Coloring α)
    (fH : V → H.totalGraph.Coloring (α ⊕ β)) (x y : V × W) (hxy : (combProd G H o).Adj x y) :
    combProdEdgeColor o fG fH y x hxy.symm = combProdEdgeColor o fG fH x y hxy := by
  rw [combProdEdgeColor_def, combProdEdgeColor_def]
  rcases x with ⟨v₁, w₁⟩; rcases y with ⟨v₂, w₂⟩; dsimp only at hxy ⊢
  if hx : v₁ = v₂ then
    subst hx; rw [dite_eq_left_of_eq_true (eq_true rfl), dite_eq_left_of_eq_true (eq_true rfl)]
    exact congrArg (fun e ↦ fH v₁ (Sum.inr e)) (Subtype.ext Sym2.eq_swap)
  else
    have hy : v₂ ≠ v₁ := fun h ↦ hx h.symm; simp only [hx, hy, ↓reduceDIte]
    exact congrArg (fun e ↦ Sum.inl (fG (Sum.inr e))) (Subtype.ext Sym2.eq_swap)

/-- Underlying color assignment on `(V × W) ⊕ (G.combProd H o).edgeSet` into `α ⊕ β`. -/
@[expose] def combProdColoringFun [DecidableEq V] (o : W) (fG : G.totalGraph.Coloring α)
    (fH : V → H.totalGraph.Coloring (α ⊕ β)) : (V × W) ⊕ (combProd G H o).edgeSet → α ⊕ β
  | Sum.inl x => fH x.1 (Sum.inl x.2)
  | Sum.inr e => EdgeLabeling.mk (combProdEdgeColor o fG fH) (combProdEdgeColor_symm o fG fH) e

lemma combProdColoringFun_def [DecidableEq V] (o : W) (fG : G.totalGraph.Coloring α)
    (fH : V → H.totalGraph.Coloring (α ⊕ β)) (z : (V × W) ⊕ (combProd G H o).edgeSet) :
    combProdColoringFun o fG fH z = match z with
      | Sum.inl x => fH x.1 (Sum.inl x.2)
      | Sum.inr e =>
        EdgeLabeling.mk (combProdEdgeColor o fG fH) (combProdEdgeColor_symm o fG fH) e := by
  cases z <;> rfl

@[simp, grind =] theorem combProdColoringFun_inl [DecidableEq V] (o : W)
    (fG : G.totalGraph.Coloring α) (fH : V → H.totalGraph.Coloring (α ⊕ β)) (x : V × W) :
    combProdColoringFun o fG fH (Sum.inl x) = fH x.1 (Sum.inl x.2) := rfl

/-- Evaluation of `combProdColoringFun` on a fiber edge inside `H_v`. -/
theorem combProdColoringFun_inr_fiber [DecidableEq V] (o : W) (fG : G.totalGraph.Coloring α)
    (fH : V → H.totalGraph.Coloring (α ⊕ β)) (v : V) {w₁ w₂ : W}
    (hadj : (combProd G H o).Adj (v, w₁) (v, w₂)) :
    combProdColoringFun o fG fH (Sum.inr ⟨s((v, w₁), (v, w₂)), hadj⟩) =
      fH v (Sum.inr ⟨s(w₁, w₂), combProd_adj_fiber_of_eq hadj rfl⟩) := by
  change EdgeLabeling.get (EdgeLabeling.mk (combProdEdgeColor o fG fH)
    (combProdEdgeColor_symm o fG fH)) (v, w₁) (v, w₂) hadj = _
  rw [EdgeLabeling.get_mk, combProdEdgeColor_def]; simp

/-- Evaluation of `combProdColoringFun` on a spine edge along `G`. -/
theorem combProdColoringFun_inr_spine [DecidableEq V] (o : W) (fG : G.totalGraph.Coloring α)
    (fH : V → H.totalGraph.Coloring (α ⊕ β)) {u v : V} (hG : G.Adj u v)
    (hadj : (combProd G H o).Adj (u, o) (v, o)) :
    combProdColoringFun o fG fH (Sum.inr ⟨s((u, o), (v, o)), hadj⟩) =
      Sum.inl (fG (Sum.inr ⟨s(u, v), hG⟩)) := by
  change EdgeLabeling.get (EdgeLabeling.mk (combProdEdgeColor o fG fH)
    (combProdEdgeColor_symm o fG fH)) (u, o) (v, o) hadj = _
  rw [EdgeLabeling.get_mk, combProdEdgeColor_def]; simp only [G.ne_of_adj hG, ↓reduceDIte]

private lemma exists_edge_eq_of_mem {U : Type*} {K : SimpleGraph U} {u : U}
    (e : K.edgeSet) (hmem : u ∈ (e : Sym2 U)) :
    ∃ (u' : U) (hK : K.Adj u u'), e = ⟨s(u, u'), hK⟩ := by
  rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
  rcases Sym2.mem_iff.mp hmem with rfl | rfl
  exacts [⟨b, he, rfl⟩, ⟨a, he.symm, Subtype.ext Sym2.eq_swap⟩]

private lemma exists_combProd_edge_eq_spine_or_fiber {o : W} {v : V} {w : W}
    (e : (combProd G H o).edgeSet) (hmem : (v, w) ∈ (e : Sym2 (V × W))) :
    (∃ (v' : V) (hadj : (combProd G H o).Adj (v, o) (v', o)),
        G.Adj v v' ∧ w = o ∧ e = ⟨s((v, o), (v', o)), hadj⟩) ∨
      (∃ (w' : W) (hadj : (combProd G H o).Adj (v, w) (v, w')),
        e = ⟨s((v, w), (v, w')), hadj⟩) := by
  obtain ⟨⟨v', w'⟩, hadj, heq⟩ := exists_edge_eq_of_mem e hmem
  rcases combProd_adj.mp hadj with ⟨hG, hw, hw'⟩ | ⟨hv, _⟩
  · dsimp only at hw hw'; subst w; subst w'; exact Or.inl ⟨v', hadj, hG, rfl, heq⟩
  · dsimp only at hv; subst v'; exact Or.inr ⟨w', hadj, heq⟩

private lemma combProd_edge_inl_inr_ne [DecidableEq V] (o : W) (fG : G.totalGraph.Coloring α)
    (fH : V → H.totalGraph.Coloring (α ⊕ β))
    (h_agree : ∀ v, fH v (Sum.inl o) = Sum.inl (fG (Sum.inl v)))
    {x : V × W} {e : (combProd G H o).edgeSet} (hx : x ∈ (e : Sym2 (V × W))) :
    combProdColoringFun o fG fH (Sum.inl x) ≠ combProdColoringFun o fG fH (Sum.inr e) := by
  rcases x with ⟨v, w⟩
  obtain ⟨v', hadj, hG, hw, rfl⟩ | ⟨w', hadj, rfl⟩ := exists_combProd_edge_eq_spine_or_fiber e hx
  · subst w; rw [combProdColoringFun_inl, combProdColoringFun_inr_spine o fG fH hG hadj, h_agree]
    exact fun heq ↦ fG.valid (totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_left v v')) (Sum.inl.inj heq)
  · rw [combProdColoringFun_inl, combProdColoringFun_inr_fiber]
    exact (fH v).valid (totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_left w w'))

/-- Proper total coloring property: `combProdColoringFun` assigns distinct colors to adjacent
elements of `(G.combProd H o).totalGraph` whenever fiber colorings agree with `fG` at `o` and map
edges incident to `o` into `Sum.inr`. -/
theorem combProdColoringFun_valid [DecidableEq V] (o : W) (fG : G.totalGraph.Coloring α)
    (fH : V → H.totalGraph.Coloring (α ⊕ β))
    (h_agree : ∀ v, fH v (Sum.inl o) = Sum.inl (fG (Sum.inl v)))
    (h_edges : ∀ v (e : H.edgeSet), o ∈ (e : Sym2 W) → ∃ b : β, fH v (Sum.inr e) = Sum.inr b) :
    ∀ {u v : (V × W) ⊕ (combProd G H o).edgeSet}, (combProd G H o).totalGraph.Adj u v →
      combProdColoringFun o fG fH u ≠ combProdColoringFun o fG fH v := by
  rintro (⟨v₁, w₁⟩ | e₁) (⟨v₂, w₂⟩ | e₂) hadj
  · rw [totalGraph_adj_inl_inl, combProd_adj] at hadj; simp only [combProdColoringFun_inl]
    rcases hadj with ⟨hG, hw₁, hw₂⟩ | ⟨hv, hH⟩
    · dsimp only at hw₁ hw₂; subst w₁; subst w₂; rw [h_agree v₁, h_agree v₂]
      exact fun heq ↦ fG.valid (totalGraph_adj_inl_inl.mpr hG) (Sum.inl.inj heq)
    · dsimp only at hv; subst v₂; exact (fH v₁).valid (totalGraph_adj_inl_inl.mpr hH)
  · exact combProd_edge_inl_inr_ne o fG fH h_agree (totalGraph_adj_inl_inr.mp hadj)
  · exact (combProd_edge_inl_inr_ne o fG fH h_agree (totalGraph_adj_inr_inl.mp hadj)).symm
  · obtain ⟨hne, ⟨v, w⟩, hmem₁, hmem₂⟩ := totalGraph_adj_inr_inr.mp hadj
    obtain ⟨v₁, hadj₁, hG₁, hw₁, rfl⟩ | ⟨w₁, hadj₁, rfl⟩ :=
      exists_combProd_edge_eq_spine_or_fiber e₁ hmem₁ <;>
      obtain ⟨v₂, hadj₂, hG₂, hw₂, rfl⟩ | ⟨w₂, hadj₂, rfl⟩ :=
        exists_combProd_edge_eq_spine_or_fiber e₂ hmem₂
    · rw [combProdColoringFun_inr_spine o fG fH hG₁ hadj₁,
        combProdColoringFun_inr_spine o fG fH hG₂ hadj₂]
      refine fun heq ↦ fG.valid (totalGraph_adj_inr_inr.mpr ⟨fun heG ↦ ?_, v,
        Sym2.mem_mk_left v v₁, Sym2.mem_mk_left v v₂⟩) (Sum.inl.inj heq)
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heG) with ⟨_, rfl⟩ | ⟨hv₂, _⟩
      exacts [hne rfl, G.loopless.irrefl v (hv₂ ▸ hG₂)]
    · subst w; rw [combProdColoringFun_inr_spine o fG fH hG₁ hadj₁, combProdColoringFun_inr_fiber]
      obtain ⟨b, hb⟩ := h_edges v ⟨s(o, w₂), combProd_adj_fiber_of_eq hadj₂ rfl⟩
        (Sym2.mem_mk_left o w₂)
      exact hb ▸ Sum.inl_ne_inr
    · subst w; rw [combProdColoringFun_inr_fiber, combProdColoringFun_inr_spine o fG fH hG₂ hadj₂]
      obtain ⟨b, hb⟩ := h_edges v ⟨s(o, w₁), combProd_adj_fiber_of_eq hadj₁ rfl⟩
        (Sym2.mem_mk_left o w₁)
      exact hb ▸ Sum.inr_ne_inl
    · rw [combProdColoringFun_inr_fiber, combProdColoringFun_inr_fiber]
      have hH₂ := combProd_adj_fiber_of_eq hadj₂ rfl
      refine (fH v).valid (totalGraph_adj_inr_inr.mpr ⟨fun heH ↦ ?_, w,
        Sym2.mem_mk_left w w₁, Sym2.mem_mk_left w w₂⟩)
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heH) with ⟨_, rfl⟩ | ⟨hw₂', _⟩
      exacts [hne rfl, H.loopless.irrefl w (hw₂' ▸ hH₂)]

/-- Proper total coloring of `G.combProd H o` with palette `α ⊕ β`, gluing a total coloring `fG`
of `G` with fiber total colorings `fH v` of `H`. -/
@[expose] def combProdColoring [DecidableEq V] (o : W) (fG : G.totalGraph.Coloring α)
    (fH : V → H.totalGraph.Coloring (α ⊕ β))
    (h_agree : ∀ v, fH v (Sum.inl o) = Sum.inl (fG (Sum.inl v)))
    (h_edges : ∀ v (e : H.edgeSet), o ∈ (e : Sym2 W) → ∃ b : β, fH v (Sum.inr e) = Sum.inr b) :
    (combProd G H o).totalGraph.Coloring (α ⊕ β) :=
  Coloring.mk (combProdColoringFun o fG fH) (combProdColoringFun_valid o fG fH h_agree h_edges)

lemma combProdColoring_def [DecidableEq V] (o : W) (fG : G.totalGraph.Coloring α)
    (fH : V → H.totalGraph.Coloring (α ⊕ β))
    (h_agree : ∀ v, fH v (Sum.inl o) = Sum.inl (fG (Sum.inl v)))
    (h_edges : ∀ v (e : H.edgeSet), o ∈ (e : Sym2 W) → ∃ b : β, fH v (Sum.inr e) = Sum.inr b) :
    combProdColoring o fG fH h_agree h_edges = Coloring.mk (combProdColoringFun o fG fH)
      (combProdColoringFun_valid o fG fH h_agree h_edges) := rfl

@[simp, grind =] theorem combProdColoring_inl [DecidableEq V] (o : W)
    (fG : G.totalGraph.Coloring α) (fH : V → H.totalGraph.Coloring (α ⊕ β))
    (h_agree : ∀ v, fH v (Sum.inl o) = Sum.inl (fG (Sum.inl v)))
    (h_edges : ∀ v (e : H.edgeSet), o ∈ (e : Sym2 W) → ∃ b : β, fH v (Sum.inr e) = Sum.inr b)
    (x : V × W) : combProdColoring o fG fH h_agree h_edges (Sum.inl x) = fH x.1 (Sum.inl x.2) := rfl

@[simp, grind =] theorem combProdColoring_inr [DecidableEq V] (o : W)
    (fG : G.totalGraph.Coloring α) (fH : V → H.totalGraph.Coloring (α ⊕ β))
    (h_agree : ∀ v, fH v (Sum.inl o) = Sum.inl (fG (Sum.inl v)))
    (h_edges : ∀ v (e : H.edgeSet), o ∈ (e : Sym2 W) → ∃ b : β, fH v (Sum.inr e) = Sum.inr b)
    (e : (combProd G H o).edgeSet) : combProdColoring o fG fH h_agree h_edges (Sum.inr e) =
      combProdColoringFun o fG fH (Sum.inr e) := rfl

private lemma totalColorSet_combProdColoring [DecidableEq V] (o : W) (fG : G.totalGraph.Coloring α)
    (fH : V → H.totalGraph.Coloring (α ⊕ β))
    (h_agree : ∀ v, fH v (Sum.inl o) = Sum.inl (fG (Sum.inl v)))
    (h_edges : ∀ v (e : H.edgeSet), o ∈ (e : Sym2 W) → ∃ b : β, fH v (Sum.inr e) = Sum.inr b)
    (v : V) (w : W) :
    (combProd G H o).totalColorSet (combProdColoring o fG fH h_agree h_edges) (v, w) =
      H.totalColorSet (fH v) w ∪ {c | w = o ∧ c ∈ Sum.inl '' G.edgeColorSet fG v} := by
  ext c
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_image, mem_totalColorSet_iff,
    mem_edgeColorSet_iff, combProdColoring_inl, combProdColoring_inr]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with rfl | ⟨e, hmem, hedge⟩
    · exact Or.inl (Or.inl rfl)
    · obtain ⟨v', hadj, hG, hw, rfl⟩ | ⟨w', hadj, rfl⟩ :=
        exists_combProd_edge_eq_spine_or_fiber e hmem
      · rw [combProdColoringFun_inr_spine o fG fH hG hadj] at hedge
        exact Or.inr ⟨hw, _, ⟨⟨s(v, v'), hG⟩, Sym2.mem_mk_left v v', rfl⟩, hedge⟩
      · rw [combProdColoringFun_inr_fiber] at hedge
        exact Or.inl (Or.inr ⟨⟨s(w, w'), combProd_adj_fiber_of_eq hadj rfl⟩,
          Sym2.mem_mk_left w w', hedge⟩)
  · rcases h with (rfl | ⟨eH, hmemH, rfl⟩) | ⟨hw, _, ⟨eG, hmemG, rfl⟩, rfl⟩
    · exact Or.inl rfl
    · obtain ⟨w', hH, rfl⟩ := exists_edge_eq_of_mem eH hmemH
      refine Or.inr ⟨⟨s((v, w), (v, w')), combProd_adj.mpr (Or.inr ⟨rfl, hH⟩)⟩,
        Sym2.mem_mk_left (v, w) (v, w'), ?_⟩
      rw [combProdColoringFun_inr_fiber]
    · subst w; obtain ⟨v', hG, rfl⟩ := exists_edge_eq_of_mem eG hmemG
      refine Or.inr ⟨⟨s((v, o), (v', o)), combProd_adj.mpr (Or.inl ⟨hG, rfl, rfl⟩)⟩,
        Sym2.mem_mk_left (v, o) (v', o), ?_⟩
      rw [combProdColoringFun_inr_spine o fG fH hG]

private lemma setOf_and_eq_empty {γ : Type*} {w o : W} {S : Set γ} (hw : w ≠ o) :
    {c : γ | w = o ∧ c ∈ S} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ hw h.1

private lemma claim5_case_o_adj [DecidableEq V] (o : W) (fG : G.totalGraph.Coloring α)
    (fH : V → H.totalGraph.Coloring (α ⊕ β))
    (h_agree : ∀ v, fH v (Sum.inl o) = Sum.inl (fG (Sum.inl v)))
    (h_edges : ∀ v (e : H.edgeSet), o ∈ (e : Sym2 W) → ∃ b : β, fH v (Sum.inr e) = Sum.inr b)
    {v : V} (hH_avd : H.IsAvdTotalColoring (fH v))
    (h_step2 : G.edgeColorSet fG v = ∅ ∨ ∃ a ∈ G.edgeColorSet fG v, Sum.inl a ∉ Set.range (fH v))
    {w : W} (hH : H.Adj o w) :
    (combProd G H o).totalColorSet (combProdColoring o fG fH h_agree h_edges) (v, o) ≠
      (combProd G H o).totalColorSet (combProdColoring o fG fH h_agree h_edges) (v, w) := by
  intro heq
  rw [totalColorSet_combProdColoring, totalColorSet_combProdColoring,
    setOf_and_eq_empty (H.ne_of_adj hH).symm, Set.union_empty] at heq
  rcases h_step2 with hemp | ⟨a, ha, ha_out⟩
  · have hemp_o : {c : α ⊕ β | o = o ∧ c ∈ Sum.inl '' G.edgeColorSet fG v} = ∅ := by simp [hemp]
    rw [hemp_o, Set.union_empty] at heq; exact hH_avd.ne_of_adj hH heq
  · have hmem : Sum.inl a ∈ H.totalColorSet (fH v) w := heq ▸ Or.inr ⟨rfl, a, ha, rfl⟩
    rcases mem_totalColorSet_iff.mp hmem with hv_eq | ⟨e, _, he_eq⟩
    exacts [ha_out ⟨Sum.inl w, hv_eq⟩, ha_out ⟨Sum.inr e, he_eq⟩]

/-- Adjacent-vertex-distinguishing property for `combProdColoring`: holds whenever every fiber
coloring `fH v` is AVD, each non-isolated vertex of `G` has an incident edge color omitted from
`fH v`, and spine-adjacent vertices `(u, o)` and `(v, o)` are separated either in `G` or in `H_u`,
`H_v` edge colors at `o`. -/
theorem claim5_combProd_avd_total_coloring [DecidableEq V] (o : W) (fG : G.totalGraph.Coloring α)
    (fH : V → H.totalGraph.Coloring (α ⊕ β))
    (h_agree : ∀ v, fH v (Sum.inl o) = Sum.inl (fG (Sum.inl v)))
    (h_edges : ∀ v (e : H.edgeSet), o ∈ (e : Sym2 W) → ∃ b : β, fH v (Sum.inr e) = Sum.inr b)
    (hH_avd : ∀ v, H.IsAvdTotalColoring (fH v))
    (h_step2 : ∀ v,
      G.edgeColorSet fG v = ∅ ∨ ∃ a ∈ G.edgeColorSet fG v, Sum.inl a ∉ Set.range (fH v))
    (h_spine : ∀ {u v : V}, G.Adj u v →
      G.totalColorSet fG u ≠ G.totalColorSet fG v ∨
        Sum.inr ⁻¹' H.edgeColorSet (fH u) o ≠ Sum.inr ⁻¹' H.edgeColorSet (fH v) o) :
    (combProd G H o).IsAvdTotalColoring (combProdColoring o fG fH h_agree h_edges) := by
  rintro ⟨v₁, w₁⟩ ⟨v₂, w₂⟩ hadj heq
  rcases combProd_adj.mp hadj with ⟨hG, hw₁, hw₂⟩ | ⟨hv, hH⟩
  · dsimp only at hw₁ hw₂; subst w₁; subst w₂; rcases h_spine hG with hGne | hRne
    · have hpre : ∀ v, Sum.inl ⁻¹' (combProd G H o).totalColorSet
          (combProdColoring o fG fH h_agree h_edges) (v, o) = G.totalColorSet fG v := fun v ↦ by
        rw [totalColorSet_combProdColoring]; ext a
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, true_and, Set.mem_image,
          mem_totalColorSet_iff, h_agree]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases h with (ha | ⟨e, he, hedge⟩) | ⟨a', ha', heq'⟩
          · exact Or.inl (Sum.inl.inj ha)
          · obtain ⟨b, hb⟩ := h_edges v e he; exact absurd (hb.symm.trans hedge) Sum.inr_ne_inl
          · rw [Sum.inl.inj heq'] at ha'; exact Or.inr (mem_edgeColorSet_iff.mp ha')
        · exact h.elim (fun ha ↦ ha ▸ Or.inl (Or.inl rfl))
            (fun ha ↦ Or.inr ⟨a, mem_edgeColorSet_iff.mpr ha, rfl⟩)
      exact hGne (by simpa [hpre] using congrArg (Sum.inl ⁻¹' ·) heq)
    · have hpre : ∀ v, Sum.inr ⁻¹' (combProd G H o).totalColorSet
          (combProdColoring o fG fH h_agree h_edges) (v, o) =
          Sum.inr ⁻¹' H.edgeColorSet (fH v) o := fun v ↦ by
        rw [totalColorSet_combProdColoring]; ext b
        simp only [Set.mem_preimage, Set.mem_union, Set.mem_ofPred_eq, true_and, Set.mem_image,
          totalColorSet_eq_insert_edgeColorSet, Set.mem_insert_iff, h_agree, Sum.inr_ne_inl,
          Sum.inl_ne_inr]
        exact ⟨fun h ↦ h.elim (fun h' ↦ h'.elim False.elim id) (fun ⟨_, _, hf⟩ ↦ hf.elim),
          fun h ↦ Or.inl (Or.inr h)⟩
      exact hRne (by simpa [hpre] using congrArg (Sum.inr ⁻¹' ·) heq)
  · dsimp only at hv; subst v₂
    if hw₁ : w₁ = o then
      subst w₁; exact claim5_case_o_adj o fG fH h_agree h_edges (hH_avd v₁) (h_step2 v₁) hH heq
    else if hw₂ : w₂ = o then
      subst w₂
      exact claim5_case_o_adj o fG fH h_agree h_edges (hH_avd v₁) (h_step2 v₁) hH.symm heq.symm
    else
      rw [totalColorSet_combProdColoring, totalColorSet_combProdColoring,
        setOf_and_eq_empty hw₁, setOf_and_eq_empty hw₂, Set.union_empty, Set.union_empty] at heq
      exact (hH_avd v₁).ne_of_adj hH heq

end Construction

/-! ### Main theorems for comb products -/

section MainTheorems

variable {V W : Type*}

private lemma exists_fiber_recoloring [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (o : W)
    (fG : G.totalGraph.Coloring (Fin (G.maxDegree + 2)))
    (φ : H.totalGraph.Coloring (Fin (H.maxDegree + 2))) (v : V) (dv : Fin (H.degree o + 1)) :
    ∃ ι : Fin (H.maxDegree + 2) ↪ Fin (G.maxDegree + 2) ⊕ (Fin (H.degree o + 1) ⊕
        Fin (max (G.maxDegree + H.degree o) H.maxDegree - (G.maxDegree + H.degree o))),
      let fHv := H.totalGraph.recolorOfEmbedding ι φ
      fHv (Sum.inl o) = Sum.inl (fG (Sum.inl v)) ∧
      (∀ e : H.edgeSet, o ∈ (e : Sym2 W) → ∃ b, fHv (Sum.inr e) = Sum.inr b) ∧
      Sum.inr ⁻¹' H.edgeColorSet fHv o = Sum.inl '' {c : Fin (H.degree o + 1) | c ≠ dv} ∧
      (G.edgeColorSet fG v = ∅ ∨ ∃ a ∈ G.edgeColorSet fG v, Sum.inl a ∉ Set.range fHv) := by
  classical
  let d := H.degree o; let M := max (G.maxDegree + d) H.maxDegree
  let Pal := Fin (G.maxDegree + 2) ⊕ (Fin (d + 1) ⊕ Fin (M - (G.maxDegree + d)))
  let av : Fin (G.maxDegree + 2) := fG (Sum.inl v)
  obtain ⟨ev, hev_ne, hev_spec⟩ : ∃ ev : Fin (G.maxDegree + 2),
      ev ≠ av ∧ (G.edgeColorSet fG v = ∅ ∨ ev ∈ G.edgeColorSet fG v) := by
    by_cases hnbr : ∃ r : V, G.Adj v r
    · obtain ⟨r, hr⟩ := hnbr
      refine ⟨fG (Sum.inr ⟨s(v, r), hr⟩), ?_, Or.inr ⟨⟨s(v, r), hr⟩, Sym2.mem_mk_left v r, rfl⟩⟩
      exact fun h ↦ fG.valid (totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_left v r)) h.symm
    · push Not at hnbr
      obtain ⟨ev, hev⟩ : (Finset.univ.erase av : Finset (Fin (G.maxDegree + 2))).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ av), Finset.card_fin]
        omega
      refine ⟨ev, (Finset.mem_erase.mp hev).1, Or.inl ?_⟩; ext a
      simp only [mem_edgeColorSet_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      rintro e hmem _; obtain ⟨y, hy, _⟩ := exists_edge_eq_of_mem e hmem; exact hnbr y hy
  let c₀ : Fin (H.maxDegree + 2) := φ (Sum.inl o)
  let gNbr : H.neighborSet o → Fin (H.maxDegree + 2) := fun w ↦ φ (Sum.inr ⟨s(o, w.1), w.2⟩)
  have hgNbr_inj : Function.Injective gNbr := fun w₁ w₂ hcol ↦ by_contra fun hne ↦ by
    have hedge : (⟨s(o, w₁.1), w₁.2⟩ : H.edgeSet) ≠ ⟨s(o, w₂.1), w₂.2⟩ := fun heq ↦ by
      rcases Sym2.eq_iff.mp (congrArg Subtype.val heq) with ⟨_, hw⟩ | ⟨hw₂, _⟩
      · exact hne (Subtype.ext hw)
      · have h2 := w₂.2; rw [← hw₂] at h2; exact H.loopless.irrefl o h2
    exact φ.valid (totalGraph_adj_inr_inr.mpr ⟨hedge, o, Sym2.mem_mk_left o w₁.1,
      Sym2.mem_mk_left o w₂.1⟩) hcol
  let S₂ : Finset (Fin (H.maxDegree + 2)) := Finset.univ.image gNbr
  have hS₂_card : S₂.card = d := by
    rw [Finset.card_image_of_injective _ hgNbr_inj, Finset.card_univ, card_neighborSet_eq_degree]
  have hc₀_not : c₀ ∉ S₂ := fun hmem ↦ by
    obtain ⟨w, -, hw⟩ := Finset.mem_image.mp hmem
    exact φ.valid (totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_left o w.1)) hw.symm
  have hS₂_eq : ∀ c, c ∈ S₂ ↔ c ∈ H.edgeColorSet φ o := fun c ↦ by
    simp only [S₂, Finset.mem_image, Finset.mem_univ, true_and, mem_edgeColorSet_iff, gNbr]
    exact ⟨fun ⟨w, hw⟩ ↦ ⟨⟨s(o, w.1), w.2⟩, Sym2.mem_mk_left o w.1, hw⟩, fun ⟨e, hmem, he⟩ ↦ by
      obtain ⟨w', hw', rfl⟩ := exists_edge_eq_of_mem e hmem; exact ⟨⟨w', hw'⟩, he⟩⟩
  let S₃ : Finset (Fin (H.maxDegree + 2)) := Finset.univ \ insert c₀ S₂
  let T₂ : Finset Pal := (Finset.univ.erase dv).image (fun c ↦ Sum.inr (Sum.inl c))
  have hT₂_card : T₂.card = d := by
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h)),
      Finset.card_erase_of_mem (Finset.mem_univ dv), Finset.card_fin]; omega
  let T₃ : Finset Pal := ((Finset.univ : Finset Pal).erase (Sum.inl av)).erase (Sum.inl ev) \ T₂
  have h_inl_not_T₂ : ∀ a : Fin (G.maxDegree + 2), Sum.inl a ∉ T₂ := fun a h ↦ by
    obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h; exact Sum.inr_ne_inl heq
  have hT₂_sub : T₂ ⊆ ((Finset.univ : Finset Pal).erase (Sum.inl av)).erase (Sum.inl ev) :=
    fun p hp ↦ Finset.mem_erase.mpr ⟨fun h ↦ h_inl_not_T₂ ev (h ▸ hp),
      Finset.mem_erase.mpr ⟨fun h ↦ h_inl_not_T₂ av (h ▸ hp), Finset.mem_univ p⟩⟩
  have hle : S₃.card ≤ T₃.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_insert_of_notMem hc₀_not, hS₂_card, Finset.card_sdiff_of_subset hT₂_sub,
      Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨fun h ↦ hev_ne (Sum.inl.inj h),
        Finset.mem_univ (Sum.inl ev)⟩),
      Finset.card_erase_of_mem (Finset.mem_univ (Sum.inl av)), hT₂_card]
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    have := H.degree_le_maxDegree o; have := le_max_left (G.maxDegree + d) H.maxDegree
    have := le_max_right (G.maxDegree + d) H.maxDegree; omega
  have hav_T₃ : Sum.inl av ∉ T₃ := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).2).1 rfl
  have hev_T₃ : Sum.inl ev ∉ T₃ := fun h ↦
    (Finset.mem_erase.mp (Finset.mem_sdiff.mp h).1).1 rfl
  let e₂ : S₂ ≃ T₂ := Fintype.equivOfCardEq (by simp [Fintype.card_coe, hS₂_card, hT₂_card])
  obtain ⟨f₃⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card S₃ ≤ Fintype.card T₃ by simp [Fintype.card_coe, hle])
  let ιFun : Fin (H.maxDegree + 2) → Pal := fun c ↦
    if hc₁ : c = c₀ then Sum.inl av else if hc₂ : c ∈ S₂ then (e₂ ⟨c, hc₂⟩).1
    else (f₃ ⟨c, Finset.mem_sdiff.mpr ⟨Finset.mem_univ c, by simp [hc₁, hc₂]⟩⟩).1
  have hι_inj : Function.Injective ιFun := fun c₁ c₂ heq ↦ by
    dsimp only [ιFun] at heq
    by_cases h1 : c₁ = c₀ <;> by_cases h2 : c₂ = c₀ <;> simp only [h1, h2, ↓reduceDIte] at heq
    · exact h1.trans h2.symm
    · split_ifs at heq with h2'
      exacts [(h_inl_not_T₂ av (heq ▸ (e₂ ⟨c₂, h2'⟩).2)).elim, (hav_T₃ (heq ▸ (f₃ _).2)).elim]
    · split_ifs at heq with h1'
      · exact (h_inl_not_T₂ av (heq.symm ▸ (e₂ ⟨c₁, h1'⟩).2)).elim
      · exact (hav_T₃ (heq.symm ▸ (f₃ _).2)).elim
    · by_cases h1' : c₁ ∈ S₂ <;> by_cases h2' : c₂ ∈ S₂ <;> simp only [h1', h2', ↓reduceDIte] at heq
      exacts [congrArg Subtype.val (e₂.injective (Subtype.ext heq)),
        (Finset.disjoint_left.mp disjoint_sdiff_self_right (e₂ ⟨c₁, h1'⟩).2 (heq ▸ (f₃ _).2)).elim,
        (Finset.disjoint_left.mp disjoint_sdiff_self_right
          (e₂ ⟨c₂, h2'⟩).2 (heq.symm ▸ (f₃ _).2)).elim,
        congrArg Subtype.val (f₃.injective (Subtype.ext heq))]
  let ι : Fin (H.maxDegree + 2) ↪ Pal := ⟨ιFun, hι_inj⟩
  refine ⟨ι, by change ιFun c₀ = Sum.inl av; simp [ιFun], fun e he ↦ ?_, ?_, ?_⟩
  · have hmem : φ (Sum.inr e) ∈ S₂ := (hS₂_eq _).mpr ⟨e, he, rfl⟩
    have hc_ne : φ (Sum.inr e) ≠ c₀ := (φ.valid (totalGraph_adj_inl_inr.mpr he)).symm
    have hval : ι (φ (Sum.inr e)) ∈ T₂ := by
      change ιFun (φ (Sum.inr e)) ∈ T₂; simp only [ιFun, hc_ne, ↓reduceDIte, hmem]
      exact (e₂ ⟨φ (Sum.inr e), hmem⟩).2
    obtain ⟨c, _, hc_eq⟩ := Finset.mem_image.mp hval; exact ⟨Sum.inl c, hc_eq.symm⟩
  · rw [edgeColorSet_recolorOfEmbedding]
    have hImg : ι '' H.edgeColorSet φ o = (T₂ : Set Pal) := by
      ext p; simp only [Set.mem_image, Finset.mem_coe]; constructor
      · rintro ⟨c, hc, rfl⟩; have hcS := (hS₂_eq c).mpr hc
        have hne : c ≠ c₀ := fun h ↦ hc₀_not (h ▸ hcS)
        change ιFun c ∈ T₂; simp only [ιFun, hne, ↓reduceDIte, hcS]; exact (e₂ ⟨c, hcS⟩).2
      · intro hp; obtain ⟨⟨c, hcS⟩, hce⟩ := e₂.surjective ⟨p, hp⟩
        refine ⟨c, (hS₂_eq c).mp hcS, ?_⟩; have hne : c ≠ c₀ := fun h ↦ hc₀_not (h ▸ hcS)
        change ιFun c = p; simp only [ιFun, hne, ↓reduceDIte, hcS]; exact congrArg Subtype.val hce
    rw [hImg]; ext b; dsimp only [T₂]
    simp only [Set.mem_preimage, Finset.mem_coe, Finset.mem_image, Finset.mem_erase,
      Finset.mem_univ, and_true, Sum.inr.injEq, Set.mem_image]
    exact ⟨fun ⟨c, hc, heq⟩ ↦ ⟨c, hc, heq⟩, fun ⟨c, hc, heq⟩ ↦ ⟨c, hc, heq⟩⟩
  · rcases hev_spec with hemp | hev_mem
    · exact Or.inl hemp
    · refine Or.inr ⟨ev, hev_mem, ?_⟩; rintro ⟨x, hx⟩
      change ιFun (φ x) = Sum.inl ev at hx; dsimp only [ιFun] at hx; split_ifs at hx with h1 h2
      exacts [hev_ne (Sum.inl.inj hx.symm), h_inl_not_T₂ ev (hx ▸ (e₂ ⟨φ x, h2⟩).2),
        hev_T₃ (hx ▸ (f₃ _).2)]

private lemma satisfiesAvdTCC_combProd_core [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (o : W) (hH : H.AvdTotalColorable (H.maxDegree + 2))
    (h_sep : ∃ fG : G.totalGraph.Coloring (Fin (G.maxDegree + 2)),
      ∃ dOf : V → Fin (H.degree o + 1),
        ∀ {u v : V}, G.Adj u v → G.totalColorSet fG u ≠ G.totalColorSet fG v ∨ dOf u ≠ dOf v) :
    (combProd G H o).SatisfiesAvdTotalColoringConjecture := by
  classical
  obtain ⟨fG, dOf, h_sep⟩ := h_sep; obtain ⟨φ, hφ⟩ := hH
  have hrec := fun v ↦ exists_fiber_recoloring o fG φ v (dOf v)
  let ι : V → _ := fun v ↦ (hrec v).choose
  let fH := fun v ↦ H.totalGraph.recolorOfEmbedding (ι v) φ
  have h_agree : ∀ v, fH v (Sum.inl o) = Sum.inl (fG (Sum.inl v)) := fun v ↦ (hrec v).choose_spec.1
  have h_edges : ∀ v (e : H.edgeSet), o ∈ (e : Sym2 W) → ∃ b, fH v (Sum.inr e) = Sum.inr b :=
    fun v ↦ (hrec v).choose_spec.2.1
  have h_avd : (combProd G H o).IsAvdTotalColoring (combProdColoring o fG fH h_agree h_edges) := by
    refine claim5_combProd_avd_total_coloring o fG fH h_agree h_edges
      (fun v ↦ hφ.recolorOfEmbedding (ι v)) (fun v ↦ (hrec v).choose_spec.2.2.2) fun {u v} huv ↦ ?_
    rcases h_sep huv with hGne | hDne
    · exact Or.inl hGne
    · refine Or.inr ?_; rw [(hrec u).choose_spec.2.2.1, (hrec v).choose_spec.2.2.1]; intro heq
      have hinj := Set.image_injective.mpr Sum.inl_injective heq
      have hmem : dOf v ∈ {c : Fin (H.degree o + 1) | c ≠ dOf u} := hDne.symm
      rw [hinj] at hmem; exact hmem rfl
  have hcard : Fintype.card (Fin (G.maxDegree + 2) ⊕ (Fin (H.degree o + 1) ⊕
      Fin (max (G.maxDegree + H.degree o) H.maxDegree - (G.maxDegree + H.degree o)))) =
      (combProd G H o).maxDegree + 3 := by
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
      maxDegree_combProd G H o]
    have hle := le_max_left (G.maxDegree + H.degree o) H.maxDegree; omega
  exact satisfiesAvdTotalColoringConjecture_iff_avdTotalColorable.mpr
    (hcard ▸ h_avd.avdTotalColorable)

private lemma satisfiesAvdTCC_combProd_card [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
    (o : W) (hG : G.SatisfiesTotalColoringConjecture)
    (hH : H.AvdTotalColorable (H.maxDegree + 2)) (hcard : Fintype.card V ≤ H.degree o + 1) :
    (combProd G H o).SatisfiesAvdTotalColoringConjecture := by
  classical
  obtain ⟨fG⟩ := satisfiesTotalColoringConjecture_iff_colorable.mp hG
  let dOf : V → Fin (H.degree o + 1) := fun v ↦ Fin.castLE hcard (Fintype.equivFin V v)
  refine satisfiesAvdTCC_combProd_core o hH ⟨fG, dOf, fun huv ↦ Or.inr ?_⟩
  exact fun heq ↦ G.ne_of_adj huv ((Fintype.equivFin V).injective (Fin.castLE_injective hcard heq))

private lemma avdTotalColorable_of_isAvdTotalType_two [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsAvdTotalType 2) : G.AvdTotalColorable (G.maxDegree + 2) := by
  rw [isAvdTotalType_def] at hG
  exact avdTotalChromaticNumber_le_iff_avdTotalColorable.mp (by simpa [Nat.cast_add] using hG.le)

/-- General bound form: if `G` satisfies the TCC, `H` is AVD `(Δ(H) + 2)`-total-colorable, and
`Fintype.card V ≤ H.degree o + 1`, then `G.combProd H o` satisfies the AVD total coloring
conjecture. -/
theorem satisfiesAvdTotalColoringConjecture_combProd_of_card_le [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj] (o : W)
    (hG : G.SatisfiesTotalColoringConjecture) (hH : H.AvdTotalColorable (H.maxDegree + 2))
    (hcard : Fintype.card V ≤ H.degree o + 1) :
    (combProd G H o).SatisfiesAvdTotalColoringConjecture := by
  classical
  rcases isEmpty_or_nonempty V with _ | _
  · exact satisfiesAvdTotalColoringConjecture_iff_avdTotalColorable.mpr
      (AvdTotalColorable.of_isEmpty (combProd G H o) _)
  · have _ : Nonempty W := ⟨o⟩; exact satisfiesAvdTCC_combProd_card o hG hH hcard

/-- Exact source form of the order-bounded comb-product theorem: if `G` and `H` are connected,
`G` satisfies the TCC, `H` is AVD total type `2`, and `Fintype.card V ≤ H.degree o + 1`, then
`G.combProd H o` satisfies the AVD total coloring conjecture. -/
theorem satisfiesAvdTotalColoringConjecture_combProd_of_connected [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj] (o : W)
    (hGc : G.Connected) (hHc : H.Connected) (hG : G.SatisfiesTotalColoringConjecture)
    (hH : H.IsAvdTotalType 2) (hcard : Fintype.card V ≤ H.degree o + 1) :
    (combProd G H o).SatisfiesAvdTotalColoringConjecture := by
  have _ : Nonempty V := hGc.nonempty; have _ : Nonempty W := hHc.nonempty
  exact satisfiesAvdTCC_combProd_card o hG (avdTotalColorable_of_isAvdTotalType_two hH) hcard

/-- General bound form without order restriction: if both `G` and `H` are AVD
`(Δ + 2)`-total-colorable, then `G.combProd H o` satisfies the AVD total coloring conjecture. -/
theorem satisfiesAvdTotalColoringConjecture_combProd [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (o : W)
    (hG : G.AvdTotalColorable (G.maxDegree + 2)) (hH : H.AvdTotalColorable (H.maxDegree + 2)) :
    (combProd G H o).SatisfiesAvdTotalColoringConjecture := by
  classical
  rcases isEmpty_or_nonempty V with _ | _
  · exact satisfiesAvdTotalColoringConjecture_iff_avdTotalColorable.mpr
      (AvdTotalColorable.of_isEmpty (combProd G H o) _)
  · have _ : Nonempty W := ⟨o⟩; obtain ⟨fG, hfG⟩ := hG
    exact satisfiesAvdTCC_combProd_core o hH ⟨fG, fun _ ↦ 0, fun huv ↦ Or.inl (hfG.ne_of_adj huv)⟩

/-- Exact source form without order restriction: if `G` and `H` are connected graphs of AVD total
type `2`, then `G.combProd H o` satisfies the AVD total coloring conjecture. -/
theorem IsAvdTotalType.satisfiesAvdTotalColoringConjecture_combProd [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj] (o : W)
    (hGc : G.Connected) (hHc : H.Connected) (hG : G.IsAvdTotalType 2) (hH : H.IsAvdTotalType 2) :
    (combProd G H o).SatisfiesAvdTotalColoringConjecture := by
  have _ : Nonempty V := hGc.nonempty; have _ : Nonempty W := hHc.nonempty
  obtain ⟨fG, hfG⟩ := avdTotalColorable_of_isAvdTotalType_two hG
  exact satisfiesAvdTCC_combProd_core o (avdTotalColorable_of_isAvdTotalType_two hH)
    ⟨fG, fun _ ↦ 0, fun huv ↦ Or.inl (hfG.ne_of_adj huv)⟩

end MainTheorems

/-! ### Concrete `[Nontrivial]` witnesses on $K_2$ and $C_4$ comb products -/

section Witnesses

private lemma connected_top_fin_two : (⊤ : SimpleGraph (Fin 2)).Connected :=
  ⟨fun u v ↦ by fin_cases u <;> fin_cases v <;>
    first | exact Reachable.refl _ | exact Adj.reachable (by decide)⟩

/-- Witness for the order-bounded theorem: $K_2 \triangleright_0 K_2$ satisfies the AVD total
coloring conjecture (`|V(K_2)| = 2 ≤ deg_{K_2}(0) + 1 = 2`). -/
theorem satisfiesAvdTotalColoringConjecture_top_fin_two_combProd :
    (combProd (⊤ : SimpleGraph (Fin 2))
      (⊤ : SimpleGraph (Fin 2)) 0).SatisfiesAvdTotalColoringConjecture := by
  have hTCC : (⊤ : SimpleGraph (Fin 2)).SatisfiesTotalColoringConjecture :=
    satisfiesTotalColoringConjecture_iff.mpr <|
      (⊤ : SimpleGraph (Fin 2)).chromaticNumber_totalGraph_le_avdTotalChromaticNumber.trans <| by
        rw [avdTotalChromaticNumber_top_fin_two, maxDegree_top]; exact_mod_cast (by omega : 3 ≤ 3)
  exact satisfiesAvdTotalColoringConjecture_combProd_of_connected 0
    connected_top_fin_two connected_top_fin_two hTCC isAvdTotalType_top_fin_two_two (by decide)

/-- The 4-cycle $C_4 = K_{2, 2}$ is connected and has AVD total type `2`
(`χ''_a(C_4) = 4 = Δ + 2`). -/
theorem isAvdTotalType_completeBipartite_fin_two
    [DecidableRel (completeBipartiteGraph (Fin 2) (Fin 2)).Adj] :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Connected ∧
      (completeBipartiteGraph (Fin 2) (Fin 2)).IsAvdTotalType 2 := by
  let C₄ := completeBipartiteGraph (Fin 2) (Fin 2)
  have hconn : C₄.Connected := ⟨fun u v ↦ by
    rcases u with i | j <;> rcases v with i' | j'
    · exact (Adj.reachable (by simp [C₄] : C₄.Adj (.inl i) (.inr 0))).trans
        (Adj.reachable (by simp [C₄]))
    · exact Adj.reachable (by simp [C₄])
    · exact Adj.reachable (by simp [C₄])
    · exact (Adj.reachable (by simp [C₄] : C₄.Adj (.inr j) (.inl 0))).trans
        (Adj.reachable (by simp [C₄]))⟩
  have hdeg : ∀ x, C₄.degree x = 2 := fun x ↦ by
    rcases x with i | j <;> simp only [← card_neighborFinset_eq_degree]
    · rw [show C₄.neighborFinset (.inl i) = Finset.univ.map Function.Embedding.inr by
        ext (_ | _) <;> simp [C₄, mem_neighborFinset], Finset.card_map, Finset.card_fin]
    · rw [show C₄.neighborFinset (.inr j) = Finset.univ.map Function.Embedding.inl by
        ext (_ | _) <;> simp [C₄, mem_neighborFinset], Finset.card_map, Finset.card_fin]
  have hmax : C₄.maxDegree = 2 := le_antisymm
    (maxDegree_le_of_forall_degree_le _ _ fun x ↦ (hdeg x).le)
    (by simpa [hdeg (.inl 0)] using C₄.degree_le_maxDegree (.inl 0))
  exact ⟨hconn, le_antisymm
    (IsBipartite.completeBipartiteGraph _ _).avdTotalChromaticNumber_le_maxDegree_add_two
    (C₄.maxDegree_add_two_le_avdTotalChromaticNumber_of_adj_maxDegree
      (by simp [C₄] : C₄.Adj (.inl 0) (.inr 0))
      ((hdeg (.inl 0)).trans hmax.symm) ((hdeg (.inr 0)).trans hmax.symm))⟩

/-- Witness for the unrestricted theorem (`|V(C_4)| = 4 > deg_{K_2}(0) + 1`):
$C_4 \triangleright_0 K_2$ satisfies the AVD total coloring conjecture. -/
theorem satisfiesAvdTotalColoringConjecture_c4_combProd_k2 :
    (combProd (completeBipartiteGraph (Fin 2) (Fin 2))
      (⊤ : SimpleGraph (Fin 2)) 0).SatisfiesAvdTotalColoringConjecture := by
  classical
  obtain ⟨hC₄_conn, hC₄_type⟩ := isAvdTotalType_completeBipartite_fin_two
  exact IsAvdTotalType.satisfiesAvdTotalColoringConjecture_combProd 0
    hC₄_conn connected_top_fin_two hC₄_type isAvdTotalType_top_fin_two_two

end Witnesses

end Papers.arxiv_2609_03411
