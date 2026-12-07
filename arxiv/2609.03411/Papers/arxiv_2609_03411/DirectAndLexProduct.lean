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
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Papers.arxiv_2609_03411.Preliminaries

/-!
# AVD Total Coloring of Direct and Lexicographic Products (`arXiv:2609.03411`, Section 4)

Adjacent-vertex-distinguishing (AVD) total coloring bounds for direct and lexicographic products:
1. **Tian–Wang bipartite bridge**: `IsBipartite.avdTotalChromaticNumber_le_maxDegree_add_two`
   from `PaperLib.Combinatorics.EdgeColoring.AvdTotalColoring` (`χ''_a(G) ≤ Δ(G) + 2`).
2. **Direct product**: `G.tensorProd H` is bipartite if `G` or `H` is bipartite, giving
   `χ''_a(G × H) ≤ Δ(G × H) + 2` for all finite bipartite `G` and finite `H`.
3. **Lexicographic product**: for finite bipartite `G` with a perfect matching and nontrivial finite
   Type 1 `H` (`H.totalGraph.Colorable (H.maxDegree + 1)`), constructs `lexProdAvdColoring` with
   `Δ(G ∘ H) + 3` colors via Kőnig edge colorings and `antiCirculantEntry (k + 2)`,
   proves the AVD property, and deduces AVDTCC, witnessed on $K_2 \circ P_3$.

## Main declarations

- **Direct product**: `IsBipartite.tensorProd_left`, `IsBipartite.tensorProd_right`,
  `IsBipartite.avdTotalChromaticNumber_tensorProd_le`,
  `IsBipartite.avdTotalChromaticNumber_tensorProd_right_le`,
  `avdTotalChromaticNumber_tensorProd_le_of_connected_card_ge_three`.
- **Matching & coloring**: `Subgraph.IsPerfectMatching.partner`,
  `IsBipartiteWith.ncard_eq_of_isPerfectMatching`, `lexProdSliceEmbed`, `lexProdCrossJoinColor`,
  `lexProdEdgeLabeling`, `lexProdAvdColoring`, `isAvdTotalColoring_lexProdAvdColoring`.
- **Lexicographic AVDTCC & witnesses**: `avdTotalColorable_lexProd_of_isBipartite_perfectMatching`,
  `satisfiesAvdTotalColoringConjecture_lexProd_of_colorable`,
  `satisfiesAvdTotalColoringConjecture_lexProd`,
  `satisfiesAvdTotalColoringConjecture_lexProd_of_balanced`,
  `avdTotalChromaticNumber_top_fin_two_tensorProd_top_fin_three_le`,
  `isPerfectMatching_top_fin_two`, `isTotalType_one_pathGraph_three`,
  `avdTotalColorable_top_fin_two_lexProd_pathGraph_three`,
  `satisfiesAvdTotalColoringConjecture_top_fin_two_lexProd_pathGraph_three`.

## Source correspondence

`AVD_total_coloring_of_Product.tex` (`arXiv:2609.03411v1`, Section 4, lines 530–760):
- Theorem 4.1 (`AVD_total_coloring_of_Product.tex:532-534`):
  `SimpleGraph.IsBipartite.avdTotalChromaticNumber_le_maxDegree_add_two`.
- Theorem 4.2 (`AVD_total_coloring_of_Product.tex:538-540`): `IsBipartite.tensorProd_left`,
  `IsBipartite.tensorProd_right`, `IsBipartite.avdTotalChromaticNumber_tensorProd_le`,
  `avdTotalChromaticNumber_tensorProd_le_of_connected_card_ge_three`.
- Claim 3 (`AVD_total_coloring_of_Product.tex:720-760`): `lexProdEdgeLabeling`,
  `lexProdAvdColoring`, `isAvdTotalColoring_lexProdAvdColoring`.
- Theorem 4.3 (`AVD_total_coloring_of_Product.tex:543-545`):
  `avdTotalColorable_lexProd_of_isBipartite_perfectMatching`,
  `satisfiesAvdTotalColoringConjecture_lexProd`,
  `satisfiesAvdTotalColoringConjecture_lexProd_of_balanced`.

-/

public section

namespace Papers.arxiv_2609_03411

open SimpleGraph

/-! ### 1. Direct Product (Tian–Wang Bridge and Tensor Product Bound) -/

section DirectProduct

variable {V W : Type*}

/-- The direct (tensor) product `G.tensorProd H` is bipartite whenever `G` is bipartite. -/
theorem IsBipartite.tensorProd_left {G : SimpleGraph V} (hG : G.IsBipartite)
    (H : SimpleGraph W) : (G.tensorProd H).IsBipartite :=
  let ⟨c⟩ := hG; ⟨Coloring.mk (fun x ↦ c x.1) fun hadj ↦ c.valid (tensorProd_adj.mp hadj).1⟩

/-- The direct (tensor) product `G.tensorProd H` is bipartite whenever `H` is bipartite. -/
theorem IsBipartite.tensorProd_right (G : SimpleGraph V) {H : SimpleGraph W}
    (hH : H.IsBipartite) : (G.tensorProd H).IsBipartite :=
  let ⟨c⟩ := hH; ⟨Coloring.mk (fun x ↦ c x.2) fun hadj ↦ c.valid (tensorProd_adj.mp hadj).2⟩

/-- For any finite bipartite graph `G` and any finite graph `H`, `χ''_a(G × H) ≤ Δ(G × H) + 2`. -/
theorem IsBipartite.avdTotalChromaticNumber_tensorProd_le [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsBipartite) :
    (G.tensorProd H).avdTotalChromaticNumber ≤ (G.tensorProd H).maxDegree + 2 :=
  (IsBipartite.tensorProd_left hG H).avdTotalChromaticNumber_le_maxDegree_add_two

/-- For any finite graph `G` and any finite bipartite graph `H`, `χ''_a(G × H) ≤ Δ(G × H) + 2`. -/
theorem IsBipartite.avdTotalChromaticNumber_tensorProd_right_le [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hH : H.IsBipartite) :
    (G.tensorProd H).avdTotalChromaticNumber ≤ (G.tensorProd H).maxDegree + 2 :=
  (IsBipartite.tensorProd_right G hH).avdTotalChromaticNumber_le_maxDegree_add_two

/-- If `G` is a finite bipartite graph and `H` is a connected finite graph of order at least `3`,
then `χ''_a(G × H) ≤ Δ(G × H) + 2`. -/
theorem avdTotalChromaticNumber_tensorProd_le_of_connected_card_ge_three [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hG : G.IsBipartite) : H.Connected → 3 ≤ Fintype.card W →
      (G.tensorProd H).avdTotalChromaticNumber ≤ (G.tensorProd H).maxDegree + 2 :=
  fun _ _ ↦ IsBipartite.avdTotalChromaticNumber_tensorProd_le hG

end DirectProduct

/-! ### 2. Perfect-Matching Partner and Lexicographic Coloring Construction -/

section MatchingPartner

variable {V : Type*} {G : SimpleGraph V}

/-- The unique vertex matched to `v` by a perfect matching `M`. -/
@[expose] noncomputable def Subgraph.IsPerfectMatching.partner {M : G.Subgraph}
    (hM : M.IsPerfectMatching) (v : V) : V := (Subgraph.isPerfectMatching_iff.mp hM v).choose

/-- Definitional expansion of `Subgraph.IsPerfectMatching.partner`. -/
lemma Subgraph.IsPerfectMatching.partner_def {M : G.Subgraph} (hM : M.IsPerfectMatching) (v : V) :
    Subgraph.IsPerfectMatching.partner hM v = (Subgraph.isPerfectMatching_iff.mp hM v).choose := rfl

lemma Subgraph.IsPerfectMatching.adj_partner {M : G.Subgraph} (hM : M.IsPerfectMatching) (v : V) :
    M.Adj v (Subgraph.IsPerfectMatching.partner hM v) :=
  (Subgraph.isPerfectMatching_iff.mp hM v).choose_spec.1

lemma Subgraph.IsPerfectMatching.partner_eq_iff {M : G.Subgraph} (hM : M.IsPerfectMatching)
    {v w : V} : Subgraph.IsPerfectMatching.partner hM v = w ↔ M.Adj v w :=
  ⟨fun h ↦ h ▸ Subgraph.IsPerfectMatching.adj_partner hM v,
    fun hadj ↦ ((Subgraph.isPerfectMatching_iff.mp hM v).choose_spec.2 w hadj).symm⟩

@[simp, grind =]
lemma Subgraph.IsPerfectMatching.partner_partner {M : G.Subgraph} (hM : M.IsPerfectMatching)
    (v : V) : Subgraph.IsPerfectMatching.partner hM (Subgraph.IsPerfectMatching.partner hM v) = v :=
  (Subgraph.IsPerfectMatching.partner_eq_iff hM).mpr
    (Subgraph.IsPerfectMatching.adj_partner hM v).symm

/-- Every bipartite graph with a perfect matching is balanced (`X.ncard = Y.ncard`). -/
theorem IsBipartiteWith.ncard_eq_of_isPerfectMatching {X Y : Set V} (hB : G.IsBipartiteWith X Y)
    {M : G.Subgraph} (hM : M.IsPerfectMatching) : X.ncard = Y.ncard := by
  let e : X ≃ Y :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨Subgraph.IsPerfectMatching.partner hM x,
        hB.mem_of_mem_adj hx (M.adj_sub (Subgraph.IsPerfectMatching.adj_partner hM x))⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨Subgraph.IsPerfectMatching.partner hM y,
        hB.mem_of_mem_adj' hy (M.adj_sub (Subgraph.IsPerfectMatching.adj_partner hM y).symm)⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (Subgraph.IsPerfectMatching.partner_partner hM x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (Subgraph.IsPerfectMatching.partner_partner hM y) }
  rw [← Nat.card_coe_set_eq X, ← Nat.card_coe_set_eq Y]; exact Nat.card_congr e

end MatchingPartner

section LexProdConstruction

/-- Embedding of the `(k + 2)`-symbol Latin-square palette into `(Fin m × Fin k) ⊕ Fin 2`
sending `< k` to slice `(i, r)` and `k, k + 1` to the auxiliary pair `Fin 2`. -/
@[expose] def lexProdSliceEmbed (m k : ℕ) (i : Fin m) : Fin (k + 2) ↪ (Fin m × Fin k) ⊕ Fin 2 where
  toFun r := if hr : r.val < k then Sum.inl (i, ⟨r.val, hr⟩) else Sum.inr ⟨r.val - k, by omega⟩
  inj' r₁ r₂ h := by
    dsimp only at h
    by_cases h₁ : r₁.val < k <;> by_cases h₂ : r₂.val < k <;> simp only [h₁, h₂, ↓reduceDIte] at h
    · exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) (Prod.mk.inj (Sum.inl.inj h)).2)
    · exact False.elim (Sum.inl_ne_inr h)
    · exact False.elim (Sum.inr_ne_inl h)
    · have hv := congrArg Fin.val (Sum.inr.inj h); dsimp only at hv; exact Fin.ext (by omega)

/-- Definitional expansion of `SimpleGraph.lexProdSliceEmbed`. -/
lemma lexProdSliceEmbed_def (m k : ℕ) (i : Fin m) (r : Fin (k + 2)) :
    lexProdSliceEmbed m k i r =
      if hr : r.val < k then Sum.inl (i, ⟨r.val, hr⟩) else Sum.inr ⟨r.val - k, by omega⟩ := rfl

@[simp, grind =] lemma lexProdSliceEmbed_apply (m k : ℕ) (i : Fin m) (r : Fin (k + 2)) :
    lexProdSliceEmbed m k i r =
      if hr : r.val < k then Sum.inl (i, ⟨r.val, hr⟩) else Sum.inr ⟨r.val - k, by omega⟩ := rfl

lemma lexProdSliceEmbed_ne_inl {m k : ℕ} {i₁ i₂ : Fin m} (hi : i₁ ≠ i₂)
    (r₁ : Fin (k + 2)) (r₂ : Fin k) : lexProdSliceEmbed m k i₁ r₁ ≠ Sum.inl (i₂, r₂) := by
  rw [lexProdSliceEmbed_apply]; split_ifs with hr
  · exact fun h ↦ hi (Prod.mk.inj (Sum.inl.inj h)).1
  · exact Sum.inr_ne_inl

private lemma fin_two_eq_zero_of_ne {a b : Fin 2} (hab : a ≠ b) (ha : a ≠ 0) : b = 0 := by
  fin_cases a <;> fin_cases b <;> simp_all

variable {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
  [DecidableRel G.Adj] [DecidableRel H.Adj]
  (cV : G.Coloring (Fin 2)) (M : G.Subgraph) (θ : G.EdgeLabeling (Fin G.maxDegree))
  (φ : H.totalGraph.Coloring (Fin (H.maxDegree + 1)))
  (ψ : (completeBipartiteGraph W W).EdgeLabeling (Fin (Fintype.card W)))
  (eW : W ≃ Fin (Fintype.card W))

/-- Cross-fiber join edge color for a directed base adjacency `hG : G.Adj u v` (`u ∈ X`, `v ∈ Y`),
using `antiCirculantEntry` on matching edges and `ψ` on non-matching edges. -/
@[expose] noncomputable def lexProdCrossJoinColor {u v : V} (a b : W) (hG : G.Adj u v) :
    (Fin G.maxDegree × Fin (Fintype.card W)) ⊕ Fin 2 :=
  let _ : DecidableRel M.Adj := Classical.decRel M.Adj
  if M.Adj u v then
    lexProdSliceEmbed G.maxDegree (Fintype.card W) (θ ⟨s(u, v), hG⟩)
      (antiCirculantEntry (Fintype.card W + 2)
        (Fin.castLE (Nat.le_add_right _ 2) (eW b)) (Fin.castLE (Nat.le_add_right _ 2) (eW a)))
  else Sum.inl (θ ⟨s(u, v), hG⟩, ψ ⟨s(Sum.inl a, Sum.inr b), Or.inl ⟨rfl, rfl⟩⟩)

/-- Definitional expansion of `lexProdCrossJoinColor`. -/
lemma lexProdCrossJoinColor_def {u v : V} (a b : W) (hG : G.Adj u v) :
    lexProdCrossJoinColor M θ ψ eW a b hG =
      (let _ : DecidableRel M.Adj := Classical.decRel M.Adj
       if M.Adj u v then
         lexProdSliceEmbed G.maxDegree (Fintype.card W) (θ ⟨s(u, v), hG⟩)
           (antiCirculantEntry (Fintype.card W + 2)
             (Fin.castLE (Nat.le_add_right _ 2) (eW b))
             (Fin.castLE (Nat.le_add_right _ 2) (eW a)))
       else Sum.inl (θ ⟨s(u, v), hG⟩, ψ ⟨s(Sum.inl a, Sum.inr b), Or.inl ⟨rfl, rfl⟩⟩)) := rfl

private lemma lexProdPairEdgeColor_symm (x y : V × W) (h : (G.lexProd H).Adj x y) :
    (let _ : DecidableEq V := Classical.decEq V
     if huv : y.1 = x.1 then
       Sum.inl (φ (Sum.inr ⟨s(y.2, x.2),
         (lexProd_adj.mp h.symm).elim (fun hG ↦ absurd huv hG.ne) fun ⟨_, hH⟩ ↦ hH⟩))
     else
       let hG : G.Adj y.1 x.1 := (lexProd_adj.mp h.symm).resolve_right fun ⟨heq, _⟩ ↦ huv heq
       Sum.inr (if cV y.1 = 0 then lexProdCrossJoinColor M θ ψ eW y.2 x.2 hG
         else lexProdCrossJoinColor M θ ψ eW x.2 y.2 hG.symm)) =
    (let _ : DecidableEq V := Classical.decEq V
     if huv : x.1 = y.1 then
       Sum.inl (φ (Sum.inr ⟨s(x.2, y.2),
         (lexProd_adj.mp h).elim (fun hG ↦ absurd huv hG.ne) fun ⟨_, hH⟩ ↦ hH⟩))
     else
       let hG : G.Adj x.1 y.1 := (lexProd_adj.mp h).resolve_right fun ⟨heq, _⟩ ↦ huv heq
       Sum.inr (if cV x.1 = 0 then lexProdCrossJoinColor M θ ψ eW x.2 y.2 hG
         else lexProdCrossJoinColor M θ ψ eW y.2 x.2 hG.symm)) := by
  dsimp only
  by_cases huv : x.1 = y.1
  · have hyx : y.1 = x.1 := huv.symm; simp only [eq_true huv, eq_true hyx, ↓reduceDIte]
    have hH : H.Adj x.2 y.2 := (lexProd_adj.mp h).elim (fun hG ↦ absurd huv hG.ne) fun ⟨_, hh⟩ ↦ hh
    exact congrArg (fun e : H.edgeSet ↦ Sum.inl (φ (Sum.inr e)))
      (Subtype.ext Sym2.eq_swap : (⟨s(y.2, x.2), hH.symm⟩ : H.edgeSet) = ⟨s(x.2, y.2), hH⟩)
  · have hyx : y.1 ≠ x.1 := Ne.symm huv
    have hG : G.Adj x.1 y.1 := (lexProd_adj.mp h).resolve_right fun ⟨heq, _⟩ ↦ huv heq
    have hcne : cV x.1 ≠ cV y.1 := cV.valid hG; simp only [eq_false huv, eq_false hyx, ↓reduceDIte]
    by_cases hcx : cV x.1 = 0
    · simp only [hcx, show cV y.1 ≠ 0 from fun heq ↦ hcne (hcx.trans heq.symm), ↓reduceIte]
    · simp only [hcx, fin_two_eq_zero_of_ne hcne hcx, ↓reduceIte]

/-- Edge labeling of `G.lexProd H` into `Fin (H.maxDegree + 1) ⊕ (Fin G.maxDegree × Fin k) ⊕ Fin 2`
combining `φ` inside `H`-fibers and `lexProdCrossJoinColor` across distinct fibers. -/
@[expose] noncomputable def lexProdEdgeLabeling :
    (G.lexProd H).EdgeLabeling
      (Fin (H.maxDegree + 1) ⊕ (Fin G.maxDegree × Fin (Fintype.card W)) ⊕ Fin 2) :=
  EdgeLabeling.mk
    (fun (x y : V × W) (h : (G.lexProd H).Adj x y) ↦
      let _ : DecidableEq V := Classical.decEq V
      if huv : x.1 = y.1 then
        Sum.inl (φ (Sum.inr ⟨s(x.2, y.2),
          (lexProd_adj.mp h).elim (fun hG ↦ absurd huv hG.ne) fun ⟨_, hH⟩ ↦ hH⟩))
      else
        let hG : G.Adj x.1 y.1 := (lexProd_adj.mp h).resolve_right fun ⟨heq, _⟩ ↦ huv heq
        Sum.inr (if cV x.1 = 0 then lexProdCrossJoinColor M θ ψ eW x.2 y.2 hG
          else lexProdCrossJoinColor M θ ψ eW y.2 x.2 hG.symm))
    (fun x y h ↦ by exact lexProdPairEdgeColor_symm cV M θ φ ψ eW x y h)

/-- Definitional expansion of `SimpleGraph.lexProdEdgeLabeling` on an ordered pair. -/
lemma lexProdEdgeLabeling_def (x y : V × W) (h : (G.lexProd H).Adj x y) :
    lexProdEdgeLabeling cV M θ φ ψ eW ⟨s(x, y), h⟩ =
      (let _ : DecidableEq V := Classical.decEq V
       if huv : x.1 = y.1 then
         Sum.inl (φ (Sum.inr ⟨s(x.2, y.2),
           (lexProd_adj.mp h).elim (fun hG ↦ absurd huv hG.ne) fun ⟨_, hH⟩ ↦ hH⟩))
       else
         let hG : G.Adj x.1 y.1 := (lexProd_adj.mp h).resolve_right fun ⟨heq, _⟩ ↦ huv heq
         Sum.inr (if cV x.1 = 0 then lexProdCrossJoinColor M θ ψ eW x.2 y.2 hG
           else lexProdCrossJoinColor M θ ψ eW y.2 x.2 hG.symm)) := rfl

private lemma lexProdEdgeLabeling_same_fst {u : V} {a b : W} (hH : H.Adj a b) :
    lexProdEdgeLabeling cV M θ φ ψ eW ⟨s((u, a), (u, b)), lexProd_adj_same_fst.mpr hH⟩ =
      Sum.inl (φ (Sum.inr ⟨s(a, b), hH⟩)) := by
  rw [lexProdEdgeLabeling_def]; simp only [↓reduceDIte]

private lemma lexProdEdgeLabeling_cross {u v : V} (a b : W) (hG : G.Adj u v) :
    lexProdEdgeLabeling cV M θ φ ψ eW ⟨s((u, a), (v, b)), lexProd_adj.mpr (Or.inl hG)⟩ =
      Sum.inr (if cV u = 0 then lexProdCrossJoinColor M θ ψ eW a b hG
        else lexProdCrossJoinColor M θ ψ eW b a hG.symm) := by
  rw [lexProdEdgeLabeling_def]; simp only [hG.ne, ↓reduceDIte]

private noncomputable def lexProdVertColor (hM : M.IsPerfectMatching) (p : V × W) :
    Fin (H.maxDegree + 1) ⊕ (Fin G.maxDegree × Fin (Fintype.card W)) ⊕ Fin 2 :=
  if cV p.1 = 0 then
    Sum.inr (lexProdSliceEmbed G.maxDegree (Fintype.card W)
      (θ ⟨s(p.1, Subgraph.IsPerfectMatching.partner hM p.1),
        M.adj_sub (Subgraph.IsPerfectMatching.adj_partner hM p.1)⟩)
      (antiCirculantEntry (Fintype.card W + 2)
        ⟨Fintype.card W, Nat.lt_add_of_pos_right Nat.zero_lt_two⟩
        (Fin.castLE (Nat.le_add_right _ 2) (eW p.2))))
  else Sum.inl (φ (Sum.inl p.2))

private lemma lexProdTotal_valid_inl_inl (hM : M.IsPerfectMatching) {p q : V × W}
    (hadj : (G.lexProd H).Adj p q) :
    lexProdVertColor cV M θ φ eW hM p ≠ lexProdVertColor cV M θ φ eW hM q := by
  rcases p with ⟨u, a⟩; rcases q with ⟨v, b⟩
  rcases lexProd_adj.mp hadj with hG | ⟨huv, hH⟩
  · have hcne : cV u ≠ cV v := cV.valid hG
    by_cases hcu : cV u = 0
    · simp [lexProdVertColor, hcu, show cV v ≠ 0 from fun h ↦ hcne (hcu.trans h.symm)]
    · simp [lexProdVertColor, hcu, fin_two_eq_zero_of_ne hcne hcu]
  · dsimp only at huv hH; subst huv
    by_cases hcu : cV u = 0
    · simp only [lexProdVertColor, hcu, ↓reduceIte]; intro heq
      have hcol := (lexProdSliceEmbed G.maxDegree (Fintype.card W) _).injective (Sum.inr.inj heq)
      rw [← antiCirculantLatinSquare_apply,
        ← antiCirculantLatinSquare_apply] at hcol
      exact H.ne_of_adj hH (eW.injective (Fin.castLE_injective _
        ((antiCirculantLatinSquare _).row_injective _ hcol)))
    · simp only [lexProdVertColor, hcu, ↓reduceIte]
      exact fun heq ↦ φ.valid (totalGraph_adj_inl_inl.mpr hH) (Sum.inl.inj heq)

private lemma lexProdTotal_valid_inl_inr (hM : M.IsPerfectMatching) (hθ : G.IsProperEdgeColoring θ)
    {p : V × W} {e : (G.lexProd H).edgeSet} (hp : p ∈ (e : Sym2 (V × W))) :
    lexProdVertColor cV M θ φ eW hM p ≠ lexProdEdgeLabeling cV M θ φ ψ eW e := by
  rcases p with ⟨u, a⟩; rcases e with ⟨e, he⟩
  obtain ⟨⟨v, b⟩, rfl⟩ := Sym2.mem_iff_exists.mp hp; rw [mem_edgeSet] at he
  rcases lexProd_adj.mp he with hG | ⟨huv, hH⟩
  · dsimp only at hG; rw [lexProdEdgeLabeling_cross cV M θ φ ψ eW a b hG]
    by_cases hcu : cV u = 0
    · simp only [lexProdVertColor, hcu, ↓reduceIte, lexProdCrossJoinColor_def]
      by_cases huvM : M.Adj u v
      · have hpart : Subgraph.IsPerfectMatching.partner hM u = v :=
          (Subgraph.IsPerfectMatching.partner_eq_iff hM).mpr huvM
        simp only [eq_true huvM, ↓reduceIte, hpart]; intro heq
        have hcol := (lexProdSliceEmbed G.maxDegree (Fintype.card W) _).injective (Sum.inr.inj heq)
        rw [← antiCirculantLatinSquare_apply,
          ← antiCirculantLatinSquare_apply] at hcol
        have hrow := congrArg Fin.val ((antiCirculantLatinSquare _).col_injective
          (Fin.castLE (Nat.le_add_right _ 2) (eW a)) hcol)
        simp only [Fin.val_castLE] at hrow; have := (eW b).isLt; omega
      · simp only [eq_false huvM, ↓reduceIte]
        have hne : Subgraph.IsPerfectMatching.partner hM u ≠ v :=
          fun h ↦ huvM ((Subgraph.IsPerfectMatching.partner_eq_iff hM).mp h)
        have hθne : θ ⟨s(u, Subgraph.IsPerfectMatching.partner hM u),
            M.adj_sub (Subgraph.IsPerfectMatching.adj_partner hM u)⟩ ≠ θ ⟨s(u, v), hG⟩ :=
          fun heq ↦ hne (isProperEdgeColoring_iff_forall_adj.mp hθ u
            (Subgraph.IsPerfectMatching.partner hM u) v
            (M.adj_sub (Subgraph.IsPerfectMatching.adj_partner hM u)) hG heq)
        exact fun heq ↦ lexProdSliceEmbed_ne_inl hθne _ _ (Sum.inr.inj heq)
    · simp only [lexProdVertColor, hcu, ↓reduceIte]; exact Sum.inl_ne_inr
  · dsimp only at huv hH; subst huv; rw [lexProdEdgeLabeling_same_fst cV M θ φ ψ eW hH]
    by_cases hcu : cV u = 0
    · simp only [lexProdVertColor, hcu, ↓reduceIte]; exact Sum.inr_ne_inl
    · simp only [lexProdVertColor, hcu, ↓reduceIte]
      exact fun heq ↦ φ.valid (totalGraph_adj_inl_inr.mpr (Sym2.mem_mk_left a b)) (Sum.inl.inj heq)

private lemma crossJoinColor_ne_right (hψ : (completeBipartiteGraph W W).IsProperEdgeColoring ψ)
    {u v : V} (hG : G.Adj u v) {a b₁ b₂ : W} (hb : b₁ ≠ b₂) :
    lexProdCrossJoinColor M θ ψ eW a b₁ hG ≠ lexProdCrossJoinColor M θ ψ eW a b₂ hG := by
  dsimp only [lexProdCrossJoinColor]
  by_cases hM : M.Adj u v
  · simp only [eq_true hM, ↓reduceIte]; intro heq
    have hcol := (lexProdSliceEmbed G.maxDegree (Fintype.card W) _).injective heq
    rw [← antiCirculantLatinSquare_apply,
      ← antiCirculantLatinSquare_apply] at hcol
    exact hb (eW.injective (Fin.castLE_injective _
      ((antiCirculantLatinSquare _).col_injective _ hcol)))
  · simp only [eq_false hM, ↓reduceIte]
    exact fun heq ↦ hb (Sum.inr.inj (isProperEdgeColoring_iff_forall_adj.mp hψ (Sum.inl a)
      (Sum.inr b₁) (Sum.inr b₂) (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      (Prod.mk.inj (Sum.inl.inj heq)).2))

private lemma crossJoinColor_ne_left (hψ : (completeBipartiteGraph W W).IsProperEdgeColoring ψ)
    {u v : V} (hG : G.Adj u v) {a₁ a₂ b : W} (ha : a₁ ≠ a₂) :
    lexProdCrossJoinColor M θ ψ eW a₁ b hG ≠ lexProdCrossJoinColor M θ ψ eW a₂ b hG := by
  dsimp only [lexProdCrossJoinColor]
  by_cases hM : M.Adj u v
  · simp only [eq_true hM, ↓reduceIte]; intro heq
    have hcol := (lexProdSliceEmbed G.maxDegree (Fintype.card W) _).injective heq
    rw [← antiCirculantLatinSquare_apply,
      ← antiCirculantLatinSquare_apply] at hcol
    exact ha (eW.injective (Fin.castLE_injective _
      ((antiCirculantLatinSquare _).row_injective _ hcol)))
  · simp only [eq_false hM, ↓reduceIte]; intro heq
    have hψeq := (Prod.mk.inj (Sum.inl.inj heq)).2
    have hswap : ∀ x : W, (⟨s(Sum.inl x, Sum.inr b), Or.inl ⟨rfl, rfl⟩⟩ :
        (completeBipartiteGraph W W).edgeSet) = ⟨s(Sum.inr b, Sum.inl x), Or.inr ⟨rfl, rfl⟩⟩ :=
      fun _ ↦ Subtype.ext Sym2.eq_swap
    rw [hswap a₁, hswap a₂] at hψeq
    exact ha (Sum.inl.inj (isProperEdgeColoring_iff_forall_adj.mp hψ (Sum.inr b) (Sum.inl a₁)
      (Sum.inl a₂) (Or.inr ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) hψeq))

private lemma crossJoinColor_ne_of_color_ne {u₁ v₁ u₂ v₂ : V}
    {hG₁ : G.Adj u₁ v₁} {hG₂ : G.Adj u₂ v₂} (hθne : θ ⟨s(u₁, v₁), hG₁⟩ ≠ θ ⟨s(u₂, v₂), hG₂⟩)
    (hnotM : ¬ (M.Adj u₁ v₁ ∧ M.Adj u₂ v₂)) (a₁ b₁ a₂ b₂ : W) :
    lexProdCrossJoinColor M θ ψ eW a₁ b₁ hG₁ ≠ lexProdCrossJoinColor M θ ψ eW a₂ b₂ hG₂ := by
  dsimp only [lexProdCrossJoinColor]
  by_cases h₁ : M.Adj u₁ v₁ <;> by_cases h₂ : M.Adj u₂ v₂
  · exact False.elim (hnotM ⟨h₁, h₂⟩)
  · simp only [eq_true h₁, eq_false h₂, ↓reduceIte]; exact lexProdSliceEmbed_ne_inl hθne _ _
  · simp only [eq_false h₁, eq_true h₂, ↓reduceIte]
    exact (lexProdSliceEmbed_ne_inl hθne.symm _ _).symm
  · simp only [eq_false h₁, eq_false h₂, ↓reduceIte]
    exact fun heq ↦ hθne (Prod.mk.inj (Sum.inl.inj heq)).1

private lemma lexProdTotal_valid_inr_inr (hM : M.IsPerfectMatching)
    (hθ : G.IsProperEdgeColoring θ) (hψ : (completeBipartiteGraph W W).IsProperEdgeColoring ψ)
    {e₁ e₂ : (G.lexProd H).edgeSet} (hne : e₁ ≠ e₂)
    (hp : ∃ p, p ∈ (e₁ : Sym2 (V × W)) ∧ p ∈ (e₂ : Sym2 (V × W))) :
    lexProdEdgeLabeling cV M θ φ ψ eW e₁ ≠ lexProdEdgeLabeling cV M θ φ ψ eW e₂ := by
  obtain ⟨⟨u, a⟩, hp₁, hp₂⟩ := hp; rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩
  obtain ⟨⟨v₁, b₁⟩, rfl⟩ := Sym2.mem_iff_exists.mp hp₁
  obtain ⟨⟨v₂, b₂⟩, rfl⟩ := Sym2.mem_iff_exists.mp hp₂; rw [mem_edgeSet] at he₁ he₂
  have hqne : (v₁, b₁) ≠ (v₂, b₂) := fun h ↦ hne (Subtype.ext (congrArg (s((u, a), ·)) h))
  rcases lexProd_adj.mp he₁ with hG₁ | ⟨huv₁, hH₁⟩ <;>
    rcases lexProd_adj.mp he₂ with hG₂ | ⟨huv₂, hH₂⟩
  · dsimp only at hG₁ hG₂
    rw [lexProdEdgeLabeling_cross cV M θ φ ψ eW a b₁ hG₁,
      lexProdEdgeLabeling_cross cV M θ φ ψ eW a b₂ hG₂]
    by_cases hv : v₁ = v₂
    · subst hv; have hb : b₁ ≠ b₂ := fun h ↦ hqne (by rw [h])
      by_cases hcu : cV u = 0 <;> simp only [hcu, ↓reduceIte]
      · exact Sum.inr_injective.ne (crossJoinColor_ne_right M θ ψ eW hψ hG₁ hb)
      · exact Sum.inr_injective.ne (crossJoinColor_ne_left M θ ψ eW hψ hG₁.symm hb)
    · have hθne : θ ⟨s(u, v₁), hG₁⟩ ≠ θ ⟨s(u, v₂), hG₂⟩ := fun heq ↦
        hv (isProperEdgeColoring_iff_forall_adj.mp hθ u v₁ v₂ hG₁ hG₂ heq)
      by_cases hcu : cV u = 0 <;> simp only [hcu, ↓reduceIte]
      · exact Sum.inr_injective.ne (crossJoinColor_ne_of_color_ne M θ ψ eW hθne
          (fun ⟨hm₁, hm₂⟩ ↦ hv (hM.1.eq_of_adj_left hm₁ hm₂)) a b₁ a b₂)
      · have hθne' : θ ⟨s(v₁, u), hG₁.symm⟩ ≠ θ ⟨s(v₂, u), hG₂.symm⟩ := by
          rwa [← (Subtype.ext Sym2.eq_swap : (⟨s(u, v₁), hG₁⟩ : G.edgeSet) = ⟨s(v₁, u), hG₁.symm⟩),
            ← (Subtype.ext Sym2.eq_swap : (⟨s(u, v₂), hG₂⟩ : G.edgeSet) = ⟨s(v₂, u), hG₂.symm⟩)]
        exact Sum.inr_injective.ne (crossJoinColor_ne_of_color_ne M θ ψ eW hθne'
          (fun ⟨hm₁, hm₂⟩ ↦ hv (hM.1.eq_of_adj_right hm₁ hm₂)) b₁ a b₂ a)
  · dsimp only at hG₁ huv₂ hH₂; subst huv₂
    rw [lexProdEdgeLabeling_cross cV M θ φ ψ eW a b₁ hG₁,
      lexProdEdgeLabeling_same_fst cV M θ φ ψ eW hH₂]; exact Sum.inr_ne_inl
  · dsimp only at huv₁ hH₁ hG₂; subst huv₁
    rw [lexProdEdgeLabeling_same_fst cV M θ φ ψ eW hH₁,
      lexProdEdgeLabeling_cross cV M θ φ ψ eW a b₂ hG₂]; exact Sum.inl_ne_inr
  · dsimp only at huv₁ huv₂ hH₁ hH₂; subst huv₁; subst huv₂
    have hb : b₁ ≠ b₂ := fun h ↦ hqne (by rw [h])
    rw [lexProdEdgeLabeling_same_fst cV M θ φ ψ eW hH₁,
      lexProdEdgeLabeling_same_fst cV M θ φ ψ eW hH₂]
    refine fun heq ↦ φ.valid (totalGraph_adj_inr_inr.mpr ⟨fun h ↦ hb ?_, a,
      Sym2.mem_mk_left a b₁, Sym2.mem_mk_left a b₂⟩) (Sum.inl.inj heq)
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨_, hbb⟩ | ⟨hab, _⟩
    · exact hbb
    · exact False.elim (H.ne_of_adj hH₂ hab)

/-- Explicit proper total coloring of `G.lexProd H` over
`Fin (H.maxDegree + 1) ⊕ (Fin G.maxDegree × Fin (Fintype.card W)) ⊕ Fin 2`. -/
@[expose]
noncomputable def lexProdAvdColoring (hM : M.IsPerfectMatching) (hθ : G.IsProperEdgeColoring θ)
    (hψ : (completeBipartiteGraph W W).IsProperEdgeColoring ψ) :
    (G.lexProd H).totalGraph.Coloring
      (Fin (H.maxDegree + 1) ⊕ (Fin G.maxDegree × Fin (Fintype.card W)) ⊕ Fin 2) :=
  Coloring.mk
    (fun
      | Sum.inl p =>
        if cV p.1 = 0 then
          Sum.inr (lexProdSliceEmbed G.maxDegree (Fintype.card W)
            (θ ⟨s(p.1, Subgraph.IsPerfectMatching.partner hM p.1),
              M.adj_sub (Subgraph.IsPerfectMatching.adj_partner hM p.1)⟩)
            (antiCirculantEntry (Fintype.card W + 2)
              ⟨Fintype.card W, Nat.lt_add_of_pos_right Nat.zero_lt_two⟩
              (Fin.castLE (Nat.le_add_right _ 2) (eW p.2))))
        else Sum.inl (φ (Sum.inl p.2))
      | Sum.inr e => lexProdEdgeLabeling cV M θ φ ψ eW e)
    (by
      rintro (p | e₁) (q | e₂) hadj
      · exact lexProdTotal_valid_inl_inl cV M θ φ eW hM (totalGraph_adj_inl_inl.mp hadj)
      · exact lexProdTotal_valid_inl_inr cV M θ φ ψ eW hM hθ (totalGraph_adj_inl_inr.mp hadj)
      · exact (lexProdTotal_valid_inl_inr cV M θ φ ψ eW hM hθ
          (totalGraph_adj_inr_inl.mp hadj)).symm
      · obtain ⟨hne, hp⟩ := totalGraph_adj_inr_inr.mp hadj
        exact lexProdTotal_valid_inr_inr cV M θ φ ψ eW hM hθ hψ hne hp)

/-- Definitional expansion of `lexProdAvdColoring`. -/
lemma lexProdAvdColoring_def (hM : M.IsPerfectMatching) (hθ : G.IsProperEdgeColoring θ)
    (hψ : (completeBipartiteGraph W W).IsProperEdgeColoring ψ)
    (x : (V × W) ⊕ (G.lexProd H).edgeSet) :
    lexProdAvdColoring cV M θ φ ψ eW hM hθ hψ x =
      match x with
      | Sum.inl p =>
        if cV p.1 = 0 then
          Sum.inr (lexProdSliceEmbed G.maxDegree (Fintype.card W)
            (θ ⟨s(p.1, Subgraph.IsPerfectMatching.partner hM p.1),
              M.adj_sub (Subgraph.IsPerfectMatching.adj_partner hM p.1)⟩)
            (antiCirculantEntry (Fintype.card W + 2)
              ⟨Fintype.card W, Nat.lt_add_of_pos_right Nat.zero_lt_two⟩
              (Fin.castLE (Nat.le_add_right _ 2) (eW p.2))))
        else Sum.inl (φ (Sum.inl p.2))
      | Sum.inr e => lexProdEdgeLabeling cV M θ φ ψ eW e := by cases x <;> rfl

@[simp, grind =] lemma lexProdAvdColoring_inl (hM : M.IsPerfectMatching)
    (hθ : G.IsProperEdgeColoring θ) (hψ : (completeBipartiteGraph W W).IsProperEdgeColoring ψ)
    (p : V × W) : lexProdAvdColoring cV M θ φ ψ eW hM hθ hψ (Sum.inl p) =
      (if cV p.1 = 0 then
         Sum.inr (lexProdSliceEmbed G.maxDegree (Fintype.card W)
           (θ ⟨s(p.1, Subgraph.IsPerfectMatching.partner hM p.1),
             M.adj_sub (Subgraph.IsPerfectMatching.adj_partner hM p.1)⟩)
           (antiCirculantEntry (Fintype.card W + 2)
             ⟨Fintype.card W, Nat.lt_add_of_pos_right Nat.zero_lt_two⟩
             (Fin.castLE (Nat.le_add_right _ 2) (eW p.2))))
       else Sum.inl (φ (Sum.inl p.2))) := rfl

@[simp, grind =] lemma lexProdAvdColoring_inr (hM : M.IsPerfectMatching)
    (hθ : G.IsProperEdgeColoring θ) (hψ : (completeBipartiteGraph W W).IsProperEdgeColoring ψ)
    (e : (G.lexProd H).edgeSet) :
    lexProdAvdColoring cV M θ φ ψ eW hM hθ hψ (Sum.inr e) =
      lexProdEdgeLabeling cV M θ φ ψ eW e := rfl

/-! ### 3. Claim 3 and Theorem 4.3 (AVD Property and AVDTCC for Lexicographic Products) -/

private lemma ncard_totalColorSet_inter_inr (hM : M.IsPerfectMatching)
    (hθ : G.IsProperEdgeColoring θ) (hψ : (completeBipartiteGraph W W).IsProperEdgeColoring ψ)
    (x : V) (a : W) :
    ((G.lexProd H).totalColorSet (lexProdAvdColoring cV M θ φ ψ eW hM hθ hψ) (x, a) ∩
      Set.range Sum.inr).ncard = (if cV x = 0 then 1 else 0) + G.degree x * Fintype.card W := by
  classical
  let c := lexProdAvdColoring cV M θ φ ψ eW hM hθ hψ
  let S := (G.lexProd H).totalGraphStarClique (x, a) ∩ c ⁻¹' Set.range Sum.inr
  have hinj : Set.InjOn c ((G.lexProd H).totalGraphStarClique (x, a)) := fun p hp q hq hpq ↦ by
    by_contra hne; exact c.valid ((G.lexProd H).isClique_totalGraphStarClique (x, a) hp hq hne) hpq
  have himg : (G.lexProd H).totalColorSet c (x, a) ∩ Set.range Sum.inr = c '' S := by
    ext z; simp only [totalColorSet_def, Set.mem_inter_iff, Set.mem_image, Set.mem_preimage, S]
    exact ⟨fun ⟨⟨p, hp, hcp⟩, hz⟩ ↦ ⟨p, ⟨hp, hcp ▸ hz⟩, hcp⟩,
      fun ⟨p, ⟨hp, hz⟩, hcp⟩ ↦ ⟨⟨p, hp, hcp⟩, hcp ▸ hz⟩⟩
  rw [himg, (hinj.mono Set.inter_subset_left).ncard_image]
  let g : G.neighborSet x × W → (V × W) ⊕ (G.lexProd H).edgeSet := fun p ↦
    Sum.inr ⟨s((x, a), (p.1.1, p.2)), lexProd_adj.mpr (Or.inl p.1.2)⟩
  have hg_inj : Function.Injective g := by
    rintro ⟨⟨y₁, hy₁⟩, b₁⟩ ⟨⟨y₂, hy₂⟩, b₂⟩ heq
    rcases Sym2.eq_iff.mp (congrArg Subtype.val (Sum.inr.inj heq)) with ⟨_, h2⟩ | ⟨h1, _⟩
    · cases h2; rfl
    · exact False.elim (G.ne_of_adj hy₂ (congrArg Prod.fst h1))
  have hS_eq : S = (if cV x = 0 then {Sum.inl (x, a)} else ∅) ∪ Set.range g := by
    ext p; simp only [S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_union, Set.mem_range]
    rcases p with q | ⟨e, he⟩
    · rw [mem_totalGraphStarClique_inl]
      have hng : ¬ ∃ y, g y = Sum.inl q := by rintro ⟨_, hy⟩; exact Sum.inr_ne_inl hy
      by_cases hc0 : cV x = 0
      · simp only [hc0, ↓reduceIte, Set.mem_singleton_iff, Sum.inl.injEq, hng, or_false]
        exact ⟨fun ⟨hq, _⟩ ↦ hq, fun hq ↦ ⟨hq, by
          subst hq; simp only [c, lexProdAvdColoring_inl, hc0, ↓reduceIte]; exact ⟨_, rfl⟩⟩⟩
      · simp only [hc0, ↓reduceIte, Set.mem_empty_iff_false, hng, or_self, iff_false]
        rintro ⟨rfl, _, h⟩; simp only [c, lexProdAvdColoring_inl, hc0, ↓reduceIte] at h
        exact Sum.inl_ne_inr h.symm
    · rw [mem_totalGraphStarClique_inr]; constructor
      · rintro ⟨hmem, hrange⟩
        obtain ⟨⟨y, b⟩, rfl⟩ := Sym2.mem_iff_exists.mp hmem; rw [mem_edgeSet] at he
        rcases lexProd_adj.mp he with hG | ⟨hxy, hH⟩
        · exact Or.inr ⟨(⟨y, hG⟩, b), rfl⟩
        · dsimp only at hxy hH; subst hxy; exfalso
          change c (Sum.inr ⟨s((x, a), (x, b)), _⟩) ∈ Set.range Sum.inr at hrange
          rw [lexProdAvdColoring_inr, lexProdEdgeLabeling_same_fst cV M θ φ ψ eW hH] at hrange
          exact Sum.inl_ne_inr hrange.choose_spec.symm
      · rintro (h | ⟨⟨⟨y, hy⟩, b⟩, hgb⟩)
        · split_ifs at h <;> simp_all
        · cases hgb; refine ⟨Sym2.mem_mk_left _ _, ?_⟩
          change c (Sum.inr ⟨s((x, a), (y, b)), _⟩) ∈ Set.range Sum.inr
          rw [lexProdAvdColoring_inr, lexProdEdgeLabeling_cross cV M θ φ ψ eW a b hy]
          exact ⟨_, rfl⟩
  change S.ncard = _; rw [hS_eq]
  have hrg : (Set.range g).ncard = G.degree x * Fintype.card W := by
    rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofInjective g hg_inj).symm,
      Nat.card_eq_fintype_card, Fintype.card_prod, card_neighborSet_eq_degree]
  by_cases hc0 : cV x = 0
  · simp only [hc0, ↓reduceIte, Set.singleton_union]
    rw [Set.ncard_insert_of_notMem (by rintro ⟨_, hp⟩; exact Sum.inl_ne_inr hp.symm)
      (Set.toFinite _), hrg, add_comm]
  · simp only [hc0, ↓reduceIte, Set.empty_union, zero_add, hrg]

private lemma edge_color_eq_slice_iff (hM : M.IsPerfectMatching) (hθ : G.IsProperEdgeColoring θ)
    (u : V) (x : W) (r : Fin (Fintype.card W + 2)) :
    (∃ e : (G.lexProd H).edgeSet, (u, x) ∈ (e : Sym2 (V × W)) ∧
      lexProdEdgeLabeling cV M θ φ ψ eW e = Sum.inr (lexProdSliceEmbed G.maxDegree
        (Fintype.card W) (θ ⟨s(u, Subgraph.IsPerfectMatching.partner hM u),
          M.adj_sub (Subgraph.IsPerfectMatching.adj_partner hM u)⟩) r)) ↔
      ∃ y : W, (if cV u = 0 then
          antiCirculantEntry (Fintype.card W + 2)
            (Fin.castLE (Nat.le_add_right _ 2) (eW y)) (Fin.castLE (Nat.le_add_right _ 2) (eW x))
        else
          antiCirculantEntry (Fintype.card W + 2)
            (Fin.castLE (Nat.le_add_right _ 2) (eW x))
            (Fin.castLE (Nat.le_add_right _ 2) (eW y))) = r := by
  let w := Subgraph.IsPerfectMatching.partner hM u
  let hwG : G.Adj u w := M.adj_sub (Subgraph.IsPerfectMatching.adj_partner hM u)
  have hMuw : M.Adj u w := Subgraph.IsPerfectMatching.adj_partner hM u
  have hMwu : M.Adj w u := hMuw.symm
  have hslice_inj : Function.Injective (fun r' ↦ Sum.inr (lexProdSliceEmbed G.maxDegree
      (Fintype.card W) (θ ⟨s(u, w), hwG⟩) r') : Fin (Fintype.card W + 2) →
        Fin (H.maxDegree + 1) ⊕ (Fin G.maxDegree × Fin (Fintype.card W)) ⊕ Fin 2) :=
    Sum.inr_injective.comp (lexProdSliceEmbed G.maxDegree (Fintype.card W) _).injective
  constructor
  · rintro ⟨⟨e, he⟩, hmem, hedge⟩
    obtain ⟨⟨v, y⟩, rfl⟩ := Sym2.mem_iff_exists.mp hmem; rw [mem_edgeSet] at he
    rcases lexProd_adj.mp he with hG | ⟨huv, hH⟩
    · dsimp only at hG; rw [lexProdEdgeLabeling_cross cV M θ φ ψ eW x y hG] at hedge
      by_cases hvw : v = w
      · subst hvw; refine ⟨y, ?_⟩
        by_cases hc0 : cV u = 0 <;> simp only [hc0, ↓reduceIte] at hedge ⊢
        · simp only [lexProdCrossJoinColor_def, eq_true hMuw, ↓reduceIte] at hedge
          exact hslice_inj hedge
        · simp only [lexProdCrossJoinColor_def, eq_true hMwu, ↓reduceIte,
            (Subtype.ext Sym2.eq_swap : (⟨s(w, u), hG.symm⟩ : G.edgeSet) = ⟨s(u, w), hwG⟩)] at hedge
          exact hslice_inj hedge
      · exfalso
        by_cases hc0 : cV u = 0 <;> simp only [hc0, ↓reduceIte] at hedge
        · have hnotM : ¬ M.Adj u v :=
            fun hm ↦ hvw ((Subgraph.IsPerfectMatching.partner_eq_iff hM).mpr hm).symm
          simp only [lexProdCrossJoinColor_def, eq_false hnotM, ↓reduceIte] at hedge
          exact lexProdSliceEmbed_ne_inl (fun hcol ↦
            hvw (isProperEdgeColoring_iff_forall_adj.mp hθ u w v hwG hG hcol).symm) r _
            (Sum.inr.inj hedge.symm)
        · have hnotM : ¬ M.Adj v u :=
            fun hm ↦ hvw ((Subgraph.IsPerfectMatching.partner_eq_iff hM).mpr hm.symm).symm
          simp only [lexProdCrossJoinColor_def, eq_false hnotM, ↓reduceIte] at hedge
          have hθne : θ ⟨s(u, w), hwG⟩ ≠ θ ⟨s(v, u), hG.symm⟩ := fun hcol ↦ hvw
            (isProperEdgeColoring_iff_forall_adj.mp hθ u w v hwG hG
              (hcol.trans (congrArg θ (Subtype.ext Sym2.eq_swap :
                (⟨s(v, u), hG.symm⟩ : G.edgeSet) = ⟨s(u, v), hG⟩)))).symm
          exact lexProdSliceEmbed_ne_inl hθne r _ (Sum.inr.inj hedge.symm)
    · dsimp only at huv hH; subst huv
      rw [lexProdEdgeLabeling_same_fst cV M θ φ ψ eW hH] at hedge
      exact False.elim (Sum.inl_ne_inr hedge)
  · rintro ⟨y, hy⟩
    refine ⟨⟨s((u, x), (w, y)), lexProd_adj.mpr (Or.inl hwG)⟩, Sym2.mem_mk_left _ _, ?_⟩
    rw [lexProdEdgeLabeling_cross cV M θ φ ψ eW x y hwG]
    by_cases hc0 : cV u = 0 <;> simp only [hc0, ↓reduceIte] at hy ⊢
    · simp only [lexProdCrossJoinColor_def, eq_true hMuw, ↓reduceIte, hy]; rfl
    · simp only [lexProdCrossJoinColor_def, eq_true hMwu, ↓reduceIte,
        (Subtype.ext Sym2.eq_swap : (⟨s(w, u), hwG.symm⟩ : G.edgeSet) = ⟨s(u, w), hwG⟩), hy]; rfl

private lemma fin_mod_eq_castLE {k : ℕ} (j : Fin k) {hmod : (0 + j.val) % (k + 2) < k + 2} :
    (⟨(0 + j.val) % (k + 2), hmod⟩ : Fin (k + 2)) = Fin.castLE (Nat.le_add_right k 2) j :=
  Fin.ext (by simp [Nat.mod_eq_of_lt (by omega : j.val < k + 2)])

private lemma preimage_slice_totalColorSet_of_ne_zero (hM : M.IsPerfectMatching)
    (hθ : G.IsProperEdgeColoring θ) (hψ : (completeBipartiteGraph W W).IsProperEdgeColoring ψ)
    {u : V} (hc : cV u ≠ 0) (x : W) :
    (fun r ↦ Sum.inr (lexProdSliceEmbed G.maxDegree (Fintype.card W)
      (θ ⟨s(u, Subgraph.IsPerfectMatching.partner hM u),
        M.adj_sub (Subgraph.IsPerfectMatching.adj_partner hM u)⟩) r)) ⁻¹'
        (G.lexProd H).totalColorSet (lexProdAvdColoring cV M θ φ ψ eW hM hθ hψ) (u, x) =
      (submatrixRowSet (Fintype.card W + 2) (Fintype.card W) 0
        (Fin.castLE (Nat.le_add_right _ 2) (eW x)) : Set (Fin (Fintype.card W + 2))) := by
  ext r; simp only [Set.mem_preimage, mem_totalColorSet_iff, lexProdAvdColoring_inl,
    lexProdAvdColoring_inr, SetLike.mem_coe, mem_submatrixRowSet_iff, hc, ↓reduceIte,
    Sum.inl_ne_inr, false_or, edge_color_eq_slice_iff cV M θ φ ψ eW hM hθ u x r]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨eW y, by rwa [fin_mod_eq_castLE (eW y)]⟩,
    fun ⟨j, hj⟩ ↦ ⟨eW.symm j, by rw [Equiv.apply_symm_apply]; rwa [← fin_mod_eq_castLE j]⟩⟩

private lemma preimage_slice_totalColorSet_of_zero (hM : M.IsPerfectMatching)
    (hθ : G.IsProperEdgeColoring θ) (hψ : (completeBipartiteGraph W W).IsProperEdgeColoring ψ)
    {u : V} (hc : cV u = 0) (x : W) :
    (fun r ↦ Sum.inr (lexProdSliceEmbed G.maxDegree (Fintype.card W)
      (θ ⟨s(u, Subgraph.IsPerfectMatching.partner hM u),
        M.adj_sub (Subgraph.IsPerfectMatching.adj_partner hM u)⟩) r)) ⁻¹'
        (G.lexProd H).totalColorSet (lexProdAvdColoring cV M θ φ ψ eW hM hθ hψ) (u, x) =
      (submatrixColSet (Fintype.card W + 2) (Fintype.card W + 1) 0
        (Fin.castLE (Nat.le_add_right _ 2) (eW x)) : Set (Fin (Fintype.card W + 2))) := by
  have hslice_inj : Function.Injective (fun r ↦ Sum.inr (lexProdSliceEmbed G.maxDegree
      (Fintype.card W) (θ ⟨s(u, Subgraph.IsPerfectMatching.partner hM u),
        M.adj_sub (Subgraph.IsPerfectMatching.adj_partner hM u)⟩) r) :
      Fin (Fintype.card W + 2) →
        Fin (H.maxDegree + 1) ⊕ (Fin G.maxDegree × Fin (Fintype.card W)) ⊕ Fin 2) :=
    Sum.inr_injective.comp (lexProdSliceEmbed G.maxDegree (Fintype.card W) _).injective
  have hk_eq : ∀ (n : ℕ) (hlt : (0 + n) % (Fintype.card W + 2) < Fintype.card W + 2),
      n = Fintype.card W → (⟨(0 + n) % (Fintype.card W + 2), hlt⟩ : Fin (Fintype.card W + 2)) =
        ⟨Fintype.card W, Nat.lt_add_of_pos_right Nat.zero_lt_two⟩ := fun _ _ hn ↦
    Fin.ext (by subst hn; simp [Nat.mod_eq_of_lt (by omega : Fintype.card W < Fintype.card W + 2)])
  ext r; simp only [Set.mem_preimage, mem_totalColorSet_iff, lexProdAvdColoring_inl,
    lexProdAvdColoring_inr, SetLike.mem_coe, mem_submatrixColSet_iff]
  rw [edge_color_eq_slice_iff cV M θ φ ψ eW hM hθ u x r]
  simp only [hc, ↓reduceIte, hslice_inj.eq_iff]
  refine ⟨?_, ?_⟩
  · rintro (hvert | ⟨y, hy⟩)
    · exact ⟨⟨Fintype.card W, Nat.lt_succ_self _⟩, by rwa [hk_eq _ _ rfl]⟩
    · exact ⟨⟨(eW y).val, Nat.lt_succ_of_lt (eW y).isLt⟩, by rwa [fin_mod_eq_castLE (eW y)]⟩
  · rintro ⟨j, hj⟩
    by_cases hjlt : j.val < Fintype.card W
    · exact Or.inr ⟨eW.symm ⟨j.val, hjlt⟩, by
        rw [Equiv.apply_symm_apply]; rwa [← fin_mod_eq_castLE ⟨j.val, hjlt⟩]⟩
    · exact Or.inl (by rwa [← hk_eq j.val _ (by omega)])

/-- The explicit coloring `lexProdAvdColoring` is an adjacent-vertex-distinguishing total coloring
of `G.lexProd H` whenever `W` is nontrivial. -/
theorem isAvdTotalColoring_lexProdAvdColoring [Nontrivial W] (hM : M.IsPerfectMatching)
    (hθ : G.IsProperEdgeColoring θ) (hψ : (completeBipartiteGraph W W).IsProperEdgeColoring ψ) :
    (G.lexProd H).IsAvdTotalColoring (lexProdAvdColoring cV M θ φ ψ eW hM hθ hψ) := by
  rintro ⟨u, a⟩ ⟨v, b⟩ hadj heq
  rcases lexProd_adj.mp hadj with hG | ⟨huv, hH⟩
  · have hslice := congrArg (fun S ↦ (S ∩ Set.range Sum.inr).ncard) heq
    rw [ncard_totalColorSet_inter_inr, ncard_totalColorSet_inter_inr] at hslice
    have hk : 1 < Fintype.card W := Fintype.one_lt_card
    have hcne : cV u ≠ cV v := cV.valid hG
    by_cases hcu : cV u = 0
    · simp only [hcu, show cV v ≠ 0 from fun h ↦ hcne (hcu.trans h.symm), ↓reduceIte,
        zero_add] at hslice
      have hmod := congrArg (· % Fintype.card W) hslice
      rw [Nat.add_mul_mod_self_right, Nat.mul_mod_left, Nat.mod_eq_of_lt hk] at hmod; omega
    · simp only [hcu, fin_two_eq_zero_of_ne hcne hcu, ↓reduceIte, zero_add] at hslice
      have hmod := congrArg (· % Fintype.card W) hslice
      rw [Nat.add_mul_mod_self_right, Nat.mul_mod_left, Nat.mod_eq_of_lt hk] at hmod; omega
  · subst huv
    have hab : eW a ≠ eW b := fun h ↦ H.ne_of_adj hH (eW.injective h)
    let slice : Fin (Fintype.card W + 2) →
        Fin (H.maxDegree + 1) ⊕ (Fin G.maxDegree × Fin (Fintype.card W)) ⊕ Fin 2 :=
      fun r ↦ Sum.inr (lexProdSliceEmbed G.maxDegree (Fintype.card W)
        (θ ⟨s(u, Subgraph.IsPerfectMatching.partner hM u),
          M.adj_sub (Subgraph.IsPerfectMatching.adj_partner hM u)⟩) r)
    have hpre := congrArg (slice ⁻¹' ·) heq
    by_cases hcu : cV u = 0
    · rw [preimage_slice_totalColorSet_of_zero cV M θ φ ψ eW hM hθ hψ hcu a,
        preimage_slice_totalColorSet_of_zero cV M θ φ ψ eW hM hθ hψ hcu b] at hpre
      exact submatrixColSet_castLE_ne_of_ne (Nat.le_add_right _ 2)
        (Nat.zero_lt_succ _) (Nat.lt_succ_self _) 0 hab (Finset.coe_injective hpre)
    · rw [preimage_slice_totalColorSet_of_ne_zero cV M θ φ ψ eW hM hθ hψ hcu a,
        preimage_slice_totalColorSet_of_ne_zero cV M θ φ ψ eW hM hθ hψ hcu b] at hpre
      exact submatrixRowSet_castLE_ne_of_ne (Nat.le_add_right _ 2)
        Fintype.card_pos (Nat.lt_add_of_pos_right Nat.zero_lt_two) 0 hab
        (Finset.coe_injective hpre)

end LexProdConstruction

section LexProdMain

variable {V W : Type*}

/-- Any finite bipartite graph `G` with a perfect matching and any nontrivial finite graph `H` whose
total graph is `(H.maxDegree + 1)`-colorable satisfy `G.lexProd H` is AVD
`(Δ(G.lexProd H) + 3)`-total-colorable. -/
theorem avdTotalColorable_lexProd_of_isBipartite_perfectMatching [Fintype V] [Fintype W]
    [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
    [DecidableRel (G.lexProd H).Adj] (hG : G.IsBipartite)
    (hM : ∃ M : G.Subgraph, M.IsPerfectMatching)
    (hH : H.totalGraph.Colorable (H.maxDegree + 1)) :
    (G.lexProd H).AvdTotalColorable ((G.lexProd H).maxDegree + 3) := by
  classical
  cases isEmpty_or_nonempty V with
  | inl _ => exact AvdTotalColorable.of_isEmpty (G.lexProd H) _
  | inr _ =>
    obtain ⟨θ, hθ⟩ := IsBipartite.exists_isProperEdgeColoring_maxDegree hG
    obtain ⟨cV⟩ := hG; obtain ⟨M, hM⟩ := hM; obtain ⟨φ⟩ := hH
    obtain ⟨ψ, hψ⟩ := exists_isProperEdgeColoring_completeBipartite W W
    have hψ' : (completeBipartiteGraph W W).IsProperEdgeColoring
        (ψ.compRight (Fin.cast (max_self (Fintype.card W)))) :=
      hψ.compRight_of_injective (Fin.cast_injective _)
    have hc : (G.lexProd H).IsAvdTotalColoring
        (lexProdAvdColoring cV M θ φ _ (Fintype.equivFin W) hM hθ hψ') :=
      isAvdTotalColoring_lexProdAvdColoring cV M θ φ _ (Fintype.equivFin W) hM hθ hψ'
    have hcard : Fintype.card
        (Fin (H.maxDegree + 1) ⊕ (Fin G.maxDegree × Fin (Fintype.card W)) ⊕ Fin 2) =
        (G.lexProd H).maxDegree + 3 := by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_fin, Fintype.card_fin, maxDegree_lexProd]; ring
    exact hcard ▸ hc.avdTotalColorable

/-- If `G` is a finite bipartite graph with a perfect matching and `H` is a nontrivial finite graph
with `(H.maxDegree + 1)`-colorable total graph, then `G.lexProd H` satisfies AVDTCC. -/
theorem satisfiesAvdTotalColoringConjecture_lexProd_of_colorable [Finite V] [Fintype W]
    [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
    (hG : G.IsBipartite) (hM : ∃ M : G.Subgraph, M.IsPerfectMatching)
    (hH : H.totalGraph.Colorable (H.maxDegree + 1)) :
    (G.lexProd H).SatisfiesAvdTotalColoringConjecture := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  exact satisfiesAvdTotalColoringConjecture_iff_avdTotalColorable.mpr
    (avdTotalColorable_lexProd_of_isBipartite_perfectMatching hG hM hH)

/-- If `G` is a finite bipartite graph with a perfect matching and `H` is a nontrivial finite Type 1
graph, then `G.lexProd H` satisfies the AVD Total Coloring Conjecture. -/
theorem satisfiesAvdTotalColoringConjecture_lexProd [Finite V] [Fintype W] [Nontrivial W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
    (hG : G.IsBipartite) (hM : ∃ M : G.Subgraph, M.IsPerfectMatching)
    (hH : H.IsTotalType 1) : (G.lexProd H).SatisfiesAvdTotalColoringConjecture :=
  satisfiesAvdTotalColoringConjecture_lexProd_of_colorable hG hM
    (isTotalType_one_iff_colorable.mp hH)

/-- Explicit balanced-bipartition form of `satisfiesAvdTotalColoringConjecture_lexProd`. -/
theorem satisfiesAvdTotalColoringConjecture_lexProd_of_balanced [Finite V] [Fintype W]
    [Nontrivial W] {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj]
    {X Y : Set V} (hB : G.IsBipartiteWith X Y) :
    X.ncard = Y.ncard → (∃ M : G.Subgraph, M.IsPerfectMatching) → H.IsTotalType 1 →
      (G.lexProd H).SatisfiesAvdTotalColoringConjecture :=
  fun _ hM hH ↦ satisfiesAvdTotalColoringConjecture_lexProd hB.isBipartite hM hH

end LexProdMain

/-! ### 4. Concrete Non-Vacuity Witnesses -/

section Witnesses

/-- Direct product witness: `χ''_a(K_2 × K_3) ≤ Δ(K_2 × K_3) + 2`. -/
theorem avdTotalChromaticNumber_top_fin_two_tensorProd_top_fin_three_le :
    ((⊤ : SimpleGraph (Fin 2)).tensorProd (⊤ : SimpleGraph (Fin 3))).avdTotalChromaticNumber ≤
      ((⊤ : SimpleGraph (Fin 2)).tensorProd (⊤ : SimpleGraph (Fin 3))).maxDegree + 2 :=
  avdTotalChromaticNumber_tensorProd_le_of_connected_card_ge_three
    ⟨Coloring.mk id (fun {_ _} h ↦ h)⟩ connected_top (by decide)

/-- The top subgraph of $K_2$ is a perfect matching. -/
theorem isPerfectMatching_top_fin_two :
    (⊤ : (⊤ : SimpleGraph (Fin 2)).Subgraph).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]; intro v; fin_cases v
  · exact ⟨1, Subgraph.top_adj.mpr (by decide), fun y hy ↦ by fin_cases y <;> simp_all⟩
  · exact ⟨0, Subgraph.top_adj.mpr (by decide), fun y hy ↦ by fin_cases y <;> simp_all⟩

/-- The path graph $P_3$ is Type 1 (`χ''(P_3) = Δ(P_3) + 1 = 3`). -/
theorem isTotalType_one_pathGraph_three : (pathGraph 3).IsTotalType 1 := by
  rw [isTotalType_def, chromaticNumber_totalGraph_pathGraph_three, maxDegree_pathGraph_three]
  norm_cast

/-- Lexicographic product witness: $K_2 \circ P_3$ is AVD `8`-total-colorable (`Δ + 3 = 8`). -/
theorem avdTotalColorable_top_fin_two_lexProd_pathGraph_three :
    ((⊤ : SimpleGraph (Fin 2)).lexProd (pathGraph 3)).AvdTotalColorable 8 := by
  have h := avdTotalColorable_lexProd_of_isBipartite_perfectMatching
    ⟨Coloring.mk id (fun {_ _} h ↦ h)⟩ ⟨⊤, isPerfectMatching_top_fin_two⟩
    (isTotalType_one_iff_colorable.mp isTotalType_one_pathGraph_three)
  have hmax : ((⊤ : SimpleGraph (Fin 2)).lexProd (pathGraph 3)).maxDegree = 5 := by
    rw [maxDegree_lexProd, maxDegree_pathGraph_three, maxDegree_top]; norm_num
  rwa [hmax] at h

/-- The lexicographic product $K_2 \circ P_3$ satisfies the AVD Total Coloring Conjecture. -/
theorem satisfiesAvdTotalColoringConjecture_top_fin_two_lexProd_pathGraph_three :
    ((⊤ : SimpleGraph (Fin 2)).lexProd (pathGraph 3)).SatisfiesAvdTotalColoringConjecture :=
  satisfiesAvdTotalColoringConjecture_lexProd
    ⟨Coloring.mk id (fun {_ _} h ↦ h)⟩ ⟨⊤, isPerfectMatching_top_fin_two⟩
    isTotalType_one_pathGraph_three

end Witnesses

end Papers.arxiv_2609_03411
