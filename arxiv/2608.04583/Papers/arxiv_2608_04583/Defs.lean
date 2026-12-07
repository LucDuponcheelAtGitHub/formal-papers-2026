module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Bülte, Philip Mayer, Lars Müller,
   Petra Mutzel, "A Separator-based Algorithm for the Graph Edit Distance Problem",
   arXiv:2608.04583, https://arxiv.org/abs/2608.04583. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.NNReal.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Set.Card
import Mathlib.Order.CompleteLattice.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Graph Edit Distance: Definitions and Adapted Node Edit Cost Decompositions

This module formalizes Section 3 (Preliminaries, node maps, edit costs, induced edit costs,
Graph Edit Distance, and restricted GED), Section 4.1 (cut edit costs, adapted node edit costs,
and decomposition identities), Lemma 4.2 (combining GEDs of disjoint subgraphs), and the
dummy-vertex padding equivalence of Appendix A from Bülte, Mayer, Müller, and Mutzel,
*A Separator-based Algorithm for the Graph Edit Distance Problem* (`arXiv:2608.04583`).

## Main definitions

* `Papers.arxiv_2608_04583.EdgeEditCost`: edge edit cost model (`sub`, `del`, `ins`) encoding
  substitutions, deletions, insertions, and zero non-edge cost on pairs of simple graphs.
* `Papers.arxiv_2608_04583.nodeEditCost`, `Papers.arxiv_2608_04583.edgeEditCost`,
  `Papers.arxiv_2608_04583.inducedEditCost`: induced edit costs of a node bijection (`def:IEC`).
* `Papers.arxiv_2608_04583.partialNodeEditCost`, `Papers.arxiv_2608_04583.partialEdgeEditCost`,
  `Papers.arxiv_2608_04583.partialInducedEditCost`: induced edit costs of a partial node map.
* `Papers.arxiv_2608_04583.ged`, `Papers.arxiv_2608_04583.restrictedGed`: Graph Edit Distance
  and restricted Graph Edit Distance (`def:restrictedGED`).
* `Papers.arxiv_2608_04583.cutEditCost`, `Papers.arxiv_2608_04583.cutInsertCost`,
  `Papers.arxiv_2608_04583.adaptedNodeEditCost`,
  `Papers.arxiv_2608_04583.adaptedInducedEditCost`: cut edit costs (`def:deltaec`), cut
  insertion costs (`c_δ^+`), and adapted node edit costs (`def:anec`).

## Main results

* `Papers.arxiv_2608_04583.inducedEditCost_split` (`lemma:delatec`, `main.tex:308`):
  `c(φ) = c(ψ₁) + c(ψ₂) + c_δ(ψ₁, ψ₂)`.
* `Papers.arxiv_2608_04583.inducedEditCost_eq_add_adapted_left` and
  `Papers.arxiv_2608_04583.inducedEditCost_eq_add_adapted_right`
  (`observation:aec`, `main.tex:342`): absorbing cut costs into adapted node edit costs.
* `Papers.arxiv_2608_04583.restrictedGed_eq_add_ged_adapted`
  (`lemma:restricted_ged_to_induced_costs`, `main.tex:347`):
  `GED^ψ(G, H) = c(ψ) + GED(G - U, H - im(ψ), c_V^ψ, c_E)`.
* `Papers.arxiv_2608_04583.ged_eq_iInf_restrictedGed` (Observation, `main.tex:366`) and
  `Papers.arxiv_2608_04583.ged_eq_iInf_adapted` (`lemma:ged-embed`, `main.tex:373`).
* `Papers.arxiv_2608_04583.ged_disjoint_union` (`lemma:ged-split`, `main.tex:458`):
  combining GEDs of two vertex-disjoint subgraphs with no cross-edges.
* `Papers.arxiv_2608_04583.ged_dummy_padding` (Appendix A, `main.tex:719-721`): dummy-vertex
  padding reduction for unequal graph sizes.
-/

public section

namespace Papers.arxiv_2608_04583

open scoped NNReal BigOperators

/-! ### 1. Potential Edges and Edge Edit Cost Model -/

section EditCosts

variable {V W : Type*}

/-- Edge edit cost model between two simple graphs `G` and `H`, separating substitution costs
(`e ∈ E(G), f ∈ E(H)`), deletion costs (`e ∈ E(G), f ∉ E(H)`), and insertion costs
(`e ∉ E(G), f ∈ E(H)`), with non-edge to non-edge edits automatically costing `0`
(`main.tex:192-206`). -/
@[ext]
structure EdgeEditCost (G : SimpleGraph V) (H : SimpleGraph W) where
  /-- Cost of substituting an edge `e ∈ E(G)` by an edge `f ∈ E(H)`. -/
  sub : Sym2 V → Sym2 W → ℝ≥0
  /-- Cost of deleting an edge `e ∈ E(G)` mapped to a non-edge in `H`. -/
  del : Sym2 V → ℝ≥0
  /-- Cost of inserting an edge `f ∈ E(H)` from a non-edge in `G`. -/
  ins : Sym2 W → ℝ≥0

/-- Evaluation of an edge edit cost model on potential edges `(e, f)` (`main.tex:200-206`). -/
noncomputable def EdgeEditCost.eval {G : SimpleGraph V} {H : SimpleGraph W}
    (cE : EdgeEditCost G H) (e : Sym2 V) (f : Sym2 W) : ℝ≥0 := by
  classical
  exact if e ∈ G.edgeSet then (if f ∈ H.edgeSet then cE.sub e f else cE.del e)
    else (if f ∈ H.edgeSet then cE.ins f else 0)

/-- Cost `c_E(∅, f)` of mapping a non-edge of `G` to a potential edge `f` of `H`
(`main.tex:203-205`, `main.tex:453`). -/
noncomputable def EdgeEditCost.insCost {G : SimpleGraph V} {H : SimpleGraph W}
    (cE : EdgeEditCost G H) (f : Sym2 W) : ℝ≥0 := by
  classical
  exact if f ∈ H.edgeSet then cE.ins f else 0

@[simp]
theorem EdgeEditCost.eval_of_mem_of_mem {G : SimpleGraph V} {H : SimpleGraph W}
    (cE : EdgeEditCost G H) {e : Sym2 V} {f : Sym2 W}
    (he : e ∈ G.edgeSet) (hf : f ∈ H.edgeSet) :
    cE.eval e f = cE.sub e f := by
  classical
  exact (by simp [EdgeEditCost.eval, he, hf] : cE.eval e f = cE.sub e f)

@[simp]
theorem EdgeEditCost.eval_of_mem_of_notMem {G : SimpleGraph V} {H : SimpleGraph W}
    (cE : EdgeEditCost G H) {e : Sym2 V} {f : Sym2 W}
    (he : e ∈ G.edgeSet) (hf : f ∉ H.edgeSet) :
    cE.eval e f = cE.del e := by
  classical
  exact (by simp [EdgeEditCost.eval, he, hf] : cE.eval e f = cE.del e)

@[simp]
theorem EdgeEditCost.eval_of_notMem_of_mem {G : SimpleGraph V} {H : SimpleGraph W}
    (cE : EdgeEditCost G H) {e : Sym2 V} {f : Sym2 W}
    (he : e ∉ G.edgeSet) (hf : f ∈ H.edgeSet) :
    cE.eval e f = cE.ins f := by
  classical
  exact (by simp [EdgeEditCost.eval, he, hf] : cE.eval e f = cE.ins f)

@[simp]
theorem EdgeEditCost.eval_of_notMem_of_notMem {G : SimpleGraph V} {H : SimpleGraph W}
    (cE : EdgeEditCost G H) {e : Sym2 V} {f : Sym2 W}
    (he : e ∉ G.edgeSet) (hf : f ∉ H.edgeSet) :
    cE.eval e f = 0 := by
  classical
  exact (by simp [EdgeEditCost.eval, he, hf] : cE.eval e f = 0)

/-- For any non-edge `e ∉ E(G)`, the edit cost `cE.eval e f` depends only on `f` and equals
`cE.insCost f`. -/
theorem EdgeEditCost.eval_of_notMem {G : SimpleGraph V} {H : SimpleGraph W}
    (cE : EdgeEditCost G H) {e : Sym2 V} (he : e ∉ G.edgeSet) (f : Sym2 W) :
    cE.eval e f = cE.insCost f := by
  classical
  simp [EdgeEditCost.eval, EdgeEditCost.insCost, he]

/-- Restriction of an edge edit cost model to induced subgraphs `G[U]` and `H[T]`. -/
@[expose, simps]
def EdgeEditCost.induce {G : SimpleGraph V} {H : SimpleGraph W}
    (cE : EdgeEditCost G H) (U : Set V) (T : Set W) :
    EdgeEditCost (G.induce U) (H.induce T) where
  sub e f := cE.sub (Sym2.map Subtype.val e) (Sym2.map Subtype.val f)
  del e := cE.del (Sym2.map Subtype.val e)
  ins f := cE.ins (Sym2.map Subtype.val f)

private lemma mem_edgeSet_induce_iff {G : SimpleGraph V} {U : Set V} (e : Sym2 U) :
    e ∈ (G.induce U).edgeSet ↔ Sym2.map Subtype.val e ∈ G.edgeSet := by
  refine Sym2.ind (fun x y ↦ ?_) e
  change (G.induce U).Adj x y ↔ G.Adj x.1 y.1
  rfl

@[simp]
theorem EdgeEditCost.eval_induce {G : SimpleGraph V} {H : SimpleGraph W}
    (cE : EdgeEditCost G H) (U : Set V) (T : Set W) (e : Sym2 U) (f : Sym2 T) :
    (cE.induce U T).eval e f = cE.eval (Sym2.map Subtype.val e) (Sym2.map Subtype.val f) := by
  classical
  simp only [EdgeEditCost.eval, EdgeEditCost.induce_sub, EdgeEditCost.induce_del,
    EdgeEditCost.induce_ins, mem_edgeSet_induce_iff]

@[simp]
theorem EdgeEditCost.insCost_induce {G : SimpleGraph V} {H : SimpleGraph W}
    (cE : EdgeEditCost G H) (U : Set V) (T : Set W) (f : Sym2 T) :
    (cE.induce U T).insCost f = cE.insCost (Sym2.map Subtype.val f) := by
  classical
  simp only [EdgeEditCost.insCost, EdgeEditCost.induce_ins, mem_edgeSet_induce_iff]

/-- Pullback of an `EdgeEditCost` along vertex maps `f : V' → V` and `g : W' → W`. -/
@[expose, simps]
def EdgeEditCost.comap {V' W' : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (cE : EdgeEditCost G H) (f : V' → V) (g : W' → W) :
    EdgeEditCost (G.comap f) (H.comap g) where
  sub e₁ e₂ := cE.sub (Sym2.map f e₁) (Sym2.map g e₂)
  del e₁ := cE.del (Sym2.map f e₁)
  ins e₂ := cE.ins (Sym2.map g e₂)

private lemma mem_edgeSet_comap_iff {V' : Type*} {G : SimpleGraph V} (f : V' → V) (e : Sym2 V') :
    e ∈ (G.comap f).edgeSet ↔ Sym2.map f e ∈ G.edgeSet := by
  refine Sym2.ind (fun x y ↦ ?_) e
  change G.Adj (f x) (f y) ↔ G.Adj (f x) (f y)
  rfl

@[simp]
theorem EdgeEditCost.eval_comap {V' W' : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (cE : EdgeEditCost G H) (f : V' → V) (g : W' → W) (e₁ : Sym2 V') (e₂ : Sym2 W') :
    (cE.comap f g).eval e₁ e₂ = cE.eval (Sym2.map f e₁) (Sym2.map g e₂) := by
  classical
  simp only [EdgeEditCost.eval, EdgeEditCost.comap_sub, EdgeEditCost.comap_del,
    EdgeEditCost.comap_ins, mem_edgeSet_comap_iff]

@[simp]
theorem EdgeEditCost.insCost_comap {V' W' : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (cE : EdgeEditCost G H) (f : V' → V) (g : W' → W) (e₂ : Sym2 W') :
    (cE.comap f g).insCost e₂ = cE.insCost (Sym2.map g e₂) := by
  classical
  simp only [EdgeEditCost.insCost, EdgeEditCost.comap_ins, mem_edgeSet_comap_iff]

/-- The finite set of potential edges `binom(V, 2)` of a finite vertex type `V` (`main.tex:68`). -/
noncomputable def potEdges (V : Type*) [Fintype V] : Finset (Sym2 V) := by
  classical
  exact (⊤ : SimpleGraph V).edgeFinset

theorem mem_potEdges_iff [Fintype V] {e : Sym2 V} :
    e ∈ potEdges V ↔ ¬ e.IsDiag := by
  classical
  simp [potEdges]

theorem card_potEdges (V : Type*) [Fintype V] :
    (potEdges V).card = (Fintype.card V).choose 2 := by
  classical
  simpa [potEdges] using SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := V)

end EditCosts

/-! ### 2. Induced Edit Costs, Graph Edit Distance, and Restricted GED -/

section GED

variable {V W : Type*} [Fintype V]

/-- Induced node edit cost `c_V(φ) = ∑_{v ∈ V} c_V(v, φ(v))` (`def:IEC`, `main.tex:213`). -/
def nodeEditCost (cV : V → W → ℝ≥0) (φ : V ≃ W) : ℝ≥0 :=
  ∑ v : V, cV v (φ v)

/-- Induced edge edit cost `c_E(φ) = ∑_{e ∈ binom(V, 2)} c_E(e, φ[e])` (`def:IEC`,
`main.tex:213`). -/
noncomputable def edgeEditCost {G : SimpleGraph V} {H : SimpleGraph W}
    (cE : EdgeEditCost G H) (φ : V ≃ W) : ℝ≥0 :=
  ∑ e ∈ potEdges V, cE.eval e (Sym2.map φ e)

/-- Total induced edit cost `c(φ) = c_V(φ) + c_E(φ)` of a node map `φ : V ≃ W`
(`def:IEC`, `main.tex:216`). -/
noncomputable def inducedEditCost {G : SimpleGraph V} {H : SimpleGraph W}
    (cV : V → W → ℝ≥0) (cE : EdgeEditCost G H) (φ : V ≃ W) : ℝ≥0 :=
  nodeEditCost cV φ + edgeEditCost cE φ

/-- Induced node edit cost of a partial node map `ψ : U ↪ W` (`main.tex:219`). -/
noncomputable def partialNodeEditCost (cV : V → W → ℝ≥0) {U : Set V} (ψ : U ↪ W) : ℝ≥0 := by
  let _ : Fintype U := Fintype.ofFinite U
  exact ∑ u : U, cV u.1 (ψ u)

/-- Induced edge edit cost of a partial node map `ψ : U ↪ W` (`main.tex:219`). -/
noncomputable def partialEdgeEditCost {G : SimpleGraph V} {H : SimpleGraph W}
    (cE : EdgeEditCost G H) {U : Set V} (ψ : U ↪ W) : ℝ≥0 := by
  let _ : Fintype U := Fintype.ofFinite U
  exact ∑ e ∈ potEdges U, cE.eval (Sym2.map Subtype.val e) (Sym2.map ψ e)

/-- Total induced edit cost `c(ψ)` of a partial node map `ψ : U ↪ W` (`main.tex:219`). -/
noncomputable def partialInducedEditCost {G : SimpleGraph V} {H : SimpleGraph W}
    (cV : V → W → ℝ≥0) (cE : EdgeEditCost G H) {U : Set V} (ψ : U ↪ W) : ℝ≥0 :=
  partialNodeEditCost cV ψ + partialEdgeEditCost cE ψ

/-- Graph Edit Distance `GED(G, H, c_V, c_E) = min { c(φ) : φ ∈ Bij(V, W) }`
(`main.tex:225-230`). -/
noncomputable def ged (G : SimpleGraph V) (H : SimpleGraph W)
    (cV : V → W → ℝ≥0) (cE : EdgeEditCost G H) : ℝ≥0 :=
  ⨅ φ : V ≃ W, inducedEditCost cV cE φ

/-- Restricted Graph Edit Distance `GED^ψ(G, H, c_V, c_E)` minimizing `c(φ)` over all node maps
`φ : V ≃ W` extending a partial node map `ψ : U ↪ W` (`def:restrictedGED`, `main.tex:233-238`). -/
noncomputable def restrictedGed (G : SimpleGraph V) (H : SimpleGraph W)
    (cV : V → W → ℝ≥0) (cE : EdgeEditCost G H) (U : Set V) (ψ : U ↪ W) : ℝ≥0 :=
  ⨅ φ : {φ : V ≃ W // ∀ u : U, φ u.1 = ψ u}, inducedEditCost cV cE φ.1

/-- Semantic sum formula for `nodeEditCost`. -/
theorem nodeEditCost_eq_sum (cV : V → W → ℝ≥0) (φ : V ≃ W) :
    nodeEditCost cV φ = ∑ v : V, cV v (φ v) := by
  rfl

/-- Semantic sum formula for `edgeEditCost`. -/
theorem edgeEditCost_eq_sum {G : SimpleGraph V} {H : SimpleGraph W}
    (cE : EdgeEditCost G H) (φ : V ≃ W) :
    edgeEditCost cE φ = ∑ e ∈ potEdges V, cE.eval e (Sym2.map φ e) := by rfl

/-- Semantic additive split of `inducedEditCost`. -/
theorem inducedEditCost_eq_add {G : SimpleGraph V} {H : SimpleGraph W}
    (cV : V → W → ℝ≥0) (cE : EdgeEditCost G H) (φ : V ≃ W) :
    inducedEditCost cV cE φ = nodeEditCost cV φ + edgeEditCost cE φ := by rfl

/-- Semantic infimum formula for `ged`. -/
theorem ged_eq_iInf (G : SimpleGraph V) (H : SimpleGraph W)
    (cV : V → W → ℝ≥0) (cE : EdgeEditCost G H) :
    ged G H cV cE = ⨅ φ : V ≃ W, inducedEditCost cV cE φ := by rfl

/-- `ged` is invariant under relabeling vertices of `G` and `H` by equivalences `eV` and `eW`. -/
theorem ged_comap_equiv {V' W' : Type*} [Fintype V']
    {G : SimpleGraph V} {H : SimpleGraph W} (cV : V → W → ℝ≥0) (cE : EdgeEditCost G H)
    (eV : V' ≃ V) (eW : W' ≃ W) :
    ged (G.comap eV) (H.comap eW) (fun v w ↦ cV (eV v) (eW w)) (cE.comap eV eW) =
      ged G H cV cE := by
  classical
  let eqMap : (V' ≃ W') ≃ (V ≃ W) :=
    { toFun := fun φ ↦ eV.symm.trans (φ.trans eW)
      invFun := fun ψ ↦ eV.trans (ψ.trans eW.symm)
      left_inv := fun φ ↦ by ext x; simp
      right_inv := fun ψ ↦ by ext x; simp }
  unfold ged
  refine eqMap.iInf_congr (fun φ ↦ ?_)
  unfold inducedEditCost nodeEditCost edgeEditCost
  congr 1
  · exact (Fintype.sum_equiv eV (fun v' ↦ cV (eV v') (eW (φ v')))
      (fun v ↦ cV v (eqMap φ v)) (fun v' ↦ by simp [eqMap])).symm
  · have himg : (potEdges V').image (Sym2.map eV) = potEdges V := by
      ext e
      simp only [Finset.mem_image, mem_potEdges_iff]
      constructor
      · rintro ⟨e', he', rfl⟩
        refine Sym2.ind (fun a b ↦ ?_) e' he'
        intro hab h
        rw [Sym2.mk_isDiag_iff] at hab
        change s(eV a, eV b).IsDiag at h
        rw [Sym2.mk_isDiag_iff] at h
        exact hab (eV.injective h)
      · intro he
        refine ⟨Sym2.map eV.symm e, ?_, by rw [Sym2.map_map]; simp⟩
        refine Sym2.ind (fun a b ↦ ?_) e he
        intro hab h
        rw [Sym2.mk_isDiag_iff] at hab
        change s(eV.symm a, eV.symm b).IsDiag at h
        rw [Sym2.mk_isDiag_iff] at h
        exact hab (eV.symm.injective h)
    rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ Sym2.map.injective eV.injective h)]
    refine Finset.sum_congr rfl (fun e' _ ↦ ?_)
    rw [EdgeEditCost.eval_comap, Sym2.map_map]
    congr 1
    rw [Sym2.map_map]
    congr 1
    ext x
    simp [eqMap]

/-- `ged` is bounded above by the induced cost of any bijection `φ : V ≃ W`. -/
theorem ged_le_inducedEditCost {G : SimpleGraph V} {H : SimpleGraph W}
    (cV : V → W → ℝ≥0) (cE : EdgeEditCost G H) (φ : V ≃ W) :
    ged G H cV cE ≤ inducedEditCost cV cE φ :=
  ciInf_le (OrderBot.bddBelow (Set.range (inducedEditCost cV cE))) φ

/-- Characterization of lower bounds on `ged` when `|V| = |W|`. -/
theorem le_ged_iff [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (cV : V → W → ℝ≥0) (cE : EdgeEditCost G H)
    (hcard : Fintype.card V = Fintype.card W) {r : ℝ≥0} :
    r ≤ ged G H cV cE ↔ ∀ φ : V ≃ W, r ≤ inducedEditCost cV cE φ := by
  have : Nonempty (V ≃ W) := ⟨Fintype.equivOfCardEq hcard⟩
  exact le_ciInf_iff (OrderBot.bddBelow _)

/-- When `|V| = |W|`, there exists an optimal node bijection attaining `ged G H cV cE`. -/
theorem exists_optimal_nodeMap [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (cV : V → W → ℝ≥0) (cE : EdgeEditCost G H)
    (hcard : Fintype.card V = Fintype.card W) :
    ∃ φ : V ≃ W, inducedEditCost cV cE φ = ged G H cV cE := by
  have : Nonempty (V ≃ W) := ⟨Fintype.equivOfCardEq hcard⟩
  obtain ⟨φ, hφ⟩ := exists_eq_ciInf_of_finite (f := inducedEditCost cV cE)
  exact ⟨φ, hφ⟩

/-- For any bijection `ψEquiv : U ≃ T`, the partial induced edit cost of `Subtype.val ∘ ψEquiv`
equals the full induced edit cost on the induced subgraphs `(G[U], H[T])`. -/
theorem partialInducedEditCost_eq_inducedEditCost_induce {G : SimpleGraph V} {H : SimpleGraph W}
    (cV : V → W → ℝ≥0) (cE : EdgeEditCost G H) {U : Set V} {T : Set W}
    (ψEquiv : U ≃ T) :
    let _ : Fintype U := Fintype.ofFinite U
    partialInducedEditCost cV cE
      (ψEquiv.toEmbedding.trans (Function.Embedding.subtype (· ∈ T))) =
      inducedEditCost (fun u t ↦ cV u.1 t.1) (cE.induce U T) ψEquiv := by
  let _ : Fintype U := Fintype.ofFinite U
  unfold partialInducedEditCost partialNodeEditCost partialEdgeEditCost
    inducedEditCost nodeEditCost edgeEditCost
  congr 1
  refine Finset.sum_congr rfl (fun e _ ↦ ?_)
  rw [EdgeEditCost.eval_induce, Sym2.map_map]
  rfl

end GED

/-! ### 3. Cut Edit Costs, Adapted Node Edit Costs, and Decomposition Lemmas -/

section AdaptedCosts

variable {V W : Type*}

private lemma ged_induce_congr_right [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    (cV : V → W → ℝ≥0) (cE : EdgeEditCost G H) (U : Set V) {T₁ T₂ : Set W} (hT : T₁ = T₂) :
    let _ : Fintype U := Fintype.ofFinite U
    ged (G.induce U) (H.induce T₁) (fun v w ↦ cV v.1 w.1) (cE.induce U T₁) =
      ged (G.induce U) (H.induce T₂) (fun v w ↦ cV v.1 w.1) (cE.induce U T₂) := by
  subst hT
  rfl

/-- Restriction of a node bijection `φ : V ≃ W` to a vertex subset `U ⊆ V` as a partial map. -/
def restrictNodeMap (φ : V ≃ W) (U : Set V) : U ↪ W :=
  (Function.Embedding.subtype (· ∈ U)).trans φ.toEmbedding

@[simp]
theorem restrictNodeMap_apply (φ : V ≃ W) (U : Set V) (u : U) :
    restrictNodeMap φ U u = φ u.1 := by
  rfl

/-- Cut edit costs `c_δ(ψ₁, ψ₂) = ∑_{v₁ ∈ V₁} ∑_{v₂ ∈ V₂} c_E({v₁, v₂}, {ψ₁(v₁), ψ₂(v₂)})`
(`def:deltaec`, `main.tex:296-302`). -/
noncomputable def cutEditCost [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    (cE : EdgeEditCost G H) {V₁ V₂ : Set V} (ψ₁ : V₁ ↪ W) (ψ₂ : V₂ ↪ W) : ℝ≥0 := by
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  exact ∑ v₁ : V₁, ∑ v₂ : V₂, cE.eval s(v₁.1, v₂.1) s(ψ₁ v₁, ψ₂ v₂)

/-- Cut insertion costs `c_δ^+(W₁) = ∑_{w₁ ∈ W₁} ∑_{w₂ ∈ W \ W₁} c_E(∅, {w₁, w₂})`
(`main.tex:453`). -/
noncomputable def cutInsertCost [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (cE : EdgeEditCost G H) (W₁ : Set W) : ℝ≥0 := by
  let _ : Fintype W₁ := Fintype.ofFinite W₁
  let _ : Fintype (W₁ᶜ : Set W) := Fintype.ofFinite (W₁ᶜ : Set W)
  exact ∑ w₁ : W₁, ∑ w₂ : (W₁ᶜ : Set W), cE.insCost s(w₁.1, w₂.1)

/-- Semantic sum formula for `cutInsertCost`. -/
theorem cutInsertCost_eq_sum [Finite W] {G : SimpleGraph V} {H : SimpleGraph W}
    (cE : EdgeEditCost G H) (W₁ : Set W) :
    let _ : Fintype W₁ := Fintype.ofFinite W₁
    let _ : Fintype (W₁ᶜ : Set W) := Fintype.ofFinite (W₁ᶜ : Set W)
    cutInsertCost cE W₁ = ∑ w₁ : W₁, ∑ w₂ : (W₁ᶜ : Set W), cE.insCost s(w₁.1, w₂.1) := by
  rfl

/-- Adapted node edit costs `c_V^{ψ₁}(v, w) = c_V(v, w) + ∑_{v' ∈ V₁} c_E({v', v}, {ψ₁(v'), w})`
(`def:anec`, `main.tex:326-331`). -/
noncomputable def adaptedNodeEditCost [Finite V] {G : SimpleGraph V} {H : SimpleGraph W}
    (cV : V → W → ℝ≥0) (cE : EdgeEditCost G H) {V₁ : Set V} (ψ₁ : V₁ ↪ W)
    (v : V) (w : W) : ℝ≥0 := by
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  exact cV v w + ∑ v' : V₁, cE.eval s(v'.1, v) s(ψ₁ v', w)

/-- Adapted induced edit cost `c^{ψ₁}(ψ₂) = ∑_{v ∈ V₂} c_V^{ψ₁}(v, ψ₂(v)) + c_E(ψ₂)`
(`def:anec`, `main.tex:335`). -/
noncomputable def adaptedInducedEditCost [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    (cV : V → W → ℝ≥0) (cE : EdgeEditCost G H) {V₁ V₂ : Set V}
    (ψ₁ : V₁ ↪ W) (ψ₂ : V₂ ↪ W) : ℝ≥0 :=
  partialNodeEditCost (adaptedNodeEditCost cV cE ψ₁) ψ₂ + partialEdgeEditCost cE ψ₂

private lemma card_compl_eq_of_embedding [Fintype V] [Fintype W]
    (hcard : Fintype.card V = Fintype.card W) (U : Set V) (ψ : U ↪ W) :
    let _ : Fintype (Uᶜ : Set V) := Fintype.ofFinite (Uᶜ : Set V)
    let _ : Fintype ((Set.range ψ)ᶜ : Set W) := Fintype.ofFinite ((Set.range ψ)ᶜ : Set W)
    Fintype.card (Uᶜ : Set V) = Fintype.card ((Set.range ψ)ᶜ : Set W) := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype (Uᶜ : Set V) := Fintype.ofFinite (Uᶜ : Set V)
  let _ : Fintype (Set.range ψ) := Fintype.ofFinite (Set.range ψ)
  let _ : Fintype ((Set.range ψ)ᶜ : Set W) := Fintype.ofFinite ((Set.range ψ)ᶜ : Set W)
  have h1 : Fintype.card U + Fintype.card (Uᶜ : Set V) = Fintype.card V := by
    have he : (U ⊕ (Uᶜ : Set V)) ≃ V :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun v ↦ if hv : v ∈ U then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨v, hv⟩
        left_inv := by
          rintro (⟨v, hv⟩ | ⟨v, hv⟩)
          · simp [hv]
          · have hv' : v ∉ U := hv; simp [hv']
        right_inv := fun v ↦ by by_cases hv : v ∈ U <;> simp [hv] }
    rw [← Fintype.card_sum, Fintype.card_congr he]
  have h2 : Fintype.card (Set.range ψ) + Fintype.card ((Set.range ψ)ᶜ : Set W) =
      Fintype.card W := by
    have he : (Set.range ψ ⊕ ((Set.range ψ)ᶜ : Set W)) ≃ W :=
      { toFun := Sum.elim Subtype.val Subtype.val
        invFun := fun w ↦ if hw : w ∈ Set.range ψ then Sum.inl ⟨w, hw⟩ else Sum.inr ⟨w, hw⟩
        left_inv := by
          rintro (⟨w, hw⟩ | ⟨w, hw⟩)
          · simp [hw]
          · have hw' : w ∉ Set.range ψ := hw; simp [hw']
        right_inv := fun w ↦ by by_cases hw : w ∈ Set.range ψ <;> simp [hw] }
    rw [← Fintype.card_sum, Fintype.card_congr he]
  have hr : Fintype.card U = Fintype.card (Set.range ψ) :=
    Fintype.card_congr (Equiv.ofInjective ψ ψ.injective)
  omega

private lemma sum_fintype_split_compl [Fintype V] (U : Set V) (f : V → ℝ≥0) :
    let _ : Fintype U := Fintype.ofFinite U
    let _ : Fintype (Uᶜ : Set V) := Fintype.ofFinite (Uᶜ : Set V)
    ∑ v : V, f v = (∑ u : U, f u.1) + ∑ u : (Uᶜ : Set V), f u.1 := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype (Uᶜ : Set V) := Fintype.ofFinite (Uᶜ : Set V)
  let heq : (U ⊕ (Uᶜ : Set V)) ≃ V :=
    { toFun := Sum.elim Subtype.val Subtype.val
      invFun := fun v ↦ if hv : v ∈ U then Sum.inl ⟨v, hv⟩ else Sum.inr ⟨v, hv⟩
      left_inv := by
        rintro (⟨v, hv⟩ | ⟨v, hv⟩)
        · simp [hv]
        · have hv' : v ∉ U := hv
          simp [hv']
      right_inv := fun v ↦ by by_cases hv : v ∈ U <;> simp [hv] }
  rw [← Fintype.sum_equiv heq (fun x ↦ f (heq x)) f (fun _ ↦ rfl), Fintype.sum_sum_type]
  rfl

private lemma sum_potEdges_split_compl [Fintype V] (U : Set V) (g : Sym2 V → ℝ≥0) :
    let _ : Fintype U := Fintype.ofFinite U
    let _ : Fintype (Uᶜ : Set V) := Fintype.ofFinite (Uᶜ : Set V)
    ∑ e ∈ potEdges V, g e =
      (∑ e ∈ potEdges U, g (Sym2.map Subtype.val e)) +
        (∑ e ∈ potEdges (Uᶜ : Set V), g (Sym2.map Subtype.val e)) +
        ∑ u : U, ∑ v : (Uᶜ : Set V), g s(u.1, v.1) := by
  classical
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype (Uᶜ : Set V) := Fintype.ofFinite (Uᶜ : Set V)
  let s1 : Finset (Sym2 V) := (potEdges U).image (Sym2.map Subtype.val)
  let s2 : Finset (Sym2 V) := (potEdges (Uᶜ : Set V)).image (Sym2.map Subtype.val)
  let s3 : Finset (Sym2 V) := (Finset.univ : Finset (U × (Uᶜ : Set V))).image
    (fun p ↦ s(p.1.1, p.2.1))
  have hinj1 : Function.Injective (Sym2.map (Subtype.val : U → V)) :=
    Sym2.map.injective Subtype.val_injective
  have hinj2 : Function.Injective (Sym2.map (Subtype.val : (Uᶜ : Set V) → V)) :=
    Sym2.map.injective Subtype.val_injective
  have hinj3 : Function.Injective (fun p : U × (Uᶜ : Set V) ↦ s(p.1.1, p.2.1)) := by
    rintro ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩ h
    rw [Sym2.eq_iff] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hu₁ hv₂
  have h12 : Disjoint s1 s2 := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    rcases Finset.mem_image.mp he1 with ⟨e₁, _, rfl⟩
    rcases Finset.mem_image.mp he2 with ⟨e₂, _, heq⟩
    refine Sym2.ind (fun a b ↦ ?_) e₁ heq
    intro heq
    refine Sym2.ind (fun c d ↦ ?_) e₂ heq
    intro heq
    change s(c.1, d.1) = s(a.1, b.1) at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hac, _⟩ | ⟨hcb, _⟩
    · exact c.2 (hac ▸ a.2)
    · exact c.2 (hcb ▸ b.2)
  have h13 : Disjoint s1 s3 := by
    rw [Finset.disjoint_left]
    intro e he1 he3
    rcases Finset.mem_image.mp he1 with ⟨e₁, _, rfl⟩
    rcases Finset.mem_image.mp he3 with ⟨⟨u, v⟩, _, heq⟩
    refine Sym2.ind (fun a b ↦ ?_) e₁ heq
    intro heq
    change s(u.1, v.1) = s(a.1, b.1) at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, hvb⟩ | ⟨_, hva⟩
    · exact v.2 (hvb ▸ b.2)
    · exact v.2 (hva ▸ a.2)
  have h23 : Disjoint s2 s3 := by
    rw [Finset.disjoint_left]
    intro e he2 he3
    rcases Finset.mem_image.mp he2 with ⟨e₂, _, rfl⟩
    rcases Finset.mem_image.mp he3 with ⟨⟨u, v⟩, _, heq⟩
    refine Sym2.ind (fun a b ↦ ?_) e₂ heq
    intro heq
    change s(u.1, v.1) = s(a.1, b.1) at heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨hua, _⟩ | ⟨hub, _⟩
    · exact a.2 (hua ▸ u.2)
    · exact b.2 (hub ▸ u.2)
  have hunion : potEdges V = (s1 ∪ s2) ∪ s3 := by
    ext e
    refine Sym2.ind (fun a b ↦ ?_) e
    simp only [mem_potEdges_iff, Sym2.mk_isDiag_iff, Finset.mem_union,
      Finset.mem_image, Finset.mem_univ, true_and, s1, s2, s3]
    constructor
    · intro hab
      by_cases ha : a ∈ U <;> by_cases hb : b ∈ U
      · left; left
        refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
        rw [Sym2.mk_isDiag_iff]
        exact fun h ↦ hab (congrArg Subtype.val h)
      · right
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
      · right
        exact ⟨(⟨b, hb⟩, ⟨a, ha⟩), Sym2.eq_swap⟩
      · left; right
        refine ⟨s(⟨a, ha⟩, ⟨b, hb⟩), ?_, rfl⟩
        rw [Sym2.mk_isDiag_iff]
        exact fun h ↦ hab (congrArg Subtype.val h)
    · rintro ((⟨e₁, he₁, heq⟩ | ⟨e₂, he₂, heq⟩) | ⟨⟨u, v⟩, heq⟩)
      · refine Sym2.ind (fun x y ↦ ?_) e₁ he₁ heq
        intro hxy heq hab
        subst hab
        change s(x.1, y.1) = s(a, a) at heq
        rw [Sym2.eq_iff] at heq
        rw [Sym2.mk_isDiag_iff] at hxy
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hxy (Subtype.ext (h1.trans h2.symm))
        · exact hxy (Subtype.ext (h1.trans h2.symm))
      · refine Sym2.ind (fun x y ↦ ?_) e₂ he₂ heq
        intro hxy heq hab
        subst hab
        change s(x.1, y.1) = s(a, a) at heq
        rw [Sym2.eq_iff] at heq
        rw [Sym2.mk_isDiag_iff] at hxy
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact hxy (Subtype.ext (h1.trans h2.symm))
        · exact hxy (Subtype.ext (h1.trans h2.symm))
      · intro hab
        subst hab
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact v.2 (h2.trans h1.symm ▸ u.2)
        · exact v.2 (h2.trans h1.symm ▸ u.2)
  rw [hunion, Finset.sum_union (Finset.disjoint_union_left.mpr ⟨h13, h23⟩),
    Finset.sum_union h12]
  have hs1 : ∑ e ∈ s1, g e = ∑ e ∈ potEdges U, g (Sym2.map Subtype.val e) :=
    Finset.sum_image (fun _ _ _ _ h ↦ hinj1 h)
  have hs2 : ∑ e ∈ s2, g e = ∑ e ∈ potEdges (Uᶜ : Set V), g (Sym2.map Subtype.val e) :=
    Finset.sum_image (fun _ _ _ _ h ↦ hinj2 h)
  have hs3 : ∑ e ∈ s3, g e = ∑ u : U, ∑ v : (Uᶜ : Set V), g s(u.1, v.1) := by
    rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj3 h), Fintype.sum_prod_type]
  rw [hs1, hs2, hs3]

/-- **Lemma `lemma:delatec`** (`main.tex:308-313`): for any node bijection `φ : V ≃ W` and
bipartition `V = U ⊔ Uᶜ`, the induced edit cost splits as
`c(φ) = c(φ|_U) + c(φ|_{Uᶜ}) + c_δ(φ|_U, φ|_{Uᶜ})`. -/
theorem inducedEditCost_split [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    (cV : V → W → ℝ≥0) (cE : EdgeEditCost G H) (φ : V ≃ W) (U : Set V) :
    inducedEditCost cV cE φ =
      partialInducedEditCost cV cE (restrictNodeMap φ U) +
        partialInducedEditCost cV cE (restrictNodeMap φ Uᶜ) +
        cutEditCost cE (restrictNodeMap φ U) (restrictNodeMap φ Uᶜ) := by
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype (Uᶜ : Set V) := Fintype.ofFinite (Uᶜ : Set V)
  have hnode : nodeEditCost cV φ =
      partialNodeEditCost cV (restrictNodeMap φ U) +
        partialNodeEditCost cV (restrictNodeMap φ Uᶜ) := by
    unfold nodeEditCost partialNodeEditCost
    simpa only [restrictNodeMap_apply] using sum_fintype_split_compl U (fun v ↦ cV v (φ v))
  have hedge : edgeEditCost cE φ =
      partialEdgeEditCost cE (restrictNodeMap φ U) +
        partialEdgeEditCost cE (restrictNodeMap φ Uᶜ) +
        cutEditCost cE (restrictNodeMap φ U) (restrictNodeMap φ Uᶜ) := by
    unfold edgeEditCost partialEdgeEditCost cutEditCost
    have hsplit := sum_potEdges_split_compl U (fun e ↦ cE.eval e (Sym2.map φ e))
    rw [hsplit]
    congr 1
    · congr 1
      · refine Finset.sum_congr rfl (fun e _ ↦ ?_)
        rw [Sym2.map_map]
        rfl
      · refine Finset.sum_congr rfl (fun e _ ↦ ?_)
        rw [Sym2.map_map]
        rfl
  unfold inducedEditCost partialInducedEditCost
  rw [hnode, hedge]
  abel

/-- **Observation `observation:aec` (left form)** (`main.tex:342-344`):
`c(φ) = c(ψ₁) + c^{ψ₁}(ψ₂)` where `ψ₁ = φ|_U` and `ψ₂ = φ|_{Uᶜ}`. -/
theorem inducedEditCost_eq_add_adapted_left [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    (cV : V → W → ℝ≥0) (cE : EdgeEditCost G H) (φ : V ≃ W) (U : Set V) :
    inducedEditCost cV cE φ =
      partialInducedEditCost cV cE (restrictNodeMap φ U) +
        adaptedInducedEditCost cV cE (restrictNodeMap φ U) (restrictNodeMap φ Uᶜ) := by
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype (Uᶜ : Set V) := Fintype.ofFinite (Uᶜ : Set V)
  rw [inducedEditCost_split cV cE φ U]
  have hadapt :
      adaptedInducedEditCost cV cE (restrictNodeMap φ U) (restrictNodeMap φ Uᶜ) =
        partialInducedEditCost cV cE (restrictNodeMap φ Uᶜ) +
          cutEditCost cE (restrictNodeMap φ U) (restrictNodeMap φ Uᶜ) := by
    unfold adaptedInducedEditCost partialInducedEditCost partialNodeEditCost
      adaptedNodeEditCost cutEditCost
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    abel
  rw [hadapt, add_assoc]

/-- **Observation `observation:aec` (right form)** (`main.tex:342-344`):
`c(φ) = c(ψ₂) + c^{ψ₂}(ψ₁)` where `ψ₁ = φ|_U` and `ψ₂ = φ|_{Uᶜ}`. -/
theorem inducedEditCost_eq_add_adapted_right [Fintype V] {G : SimpleGraph V} {H : SimpleGraph W}
    (cV : V → W → ℝ≥0) (cE : EdgeEditCost G H) (φ : V ≃ W) (U : Set V) :
    inducedEditCost cV cE φ =
      partialInducedEditCost cV cE (restrictNodeMap φ Uᶜ) +
        adaptedInducedEditCost cV cE (restrictNodeMap φ Uᶜ) (restrictNodeMap φ U) := by
  let _ : Fintype U := Fintype.ofFinite U
  let _ : Fintype (Uᶜ : Set V) := Fintype.ofFinite (Uᶜ : Set V)
  rw [inducedEditCost_split cV cE φ U]
  have hcut_symm :
      cutEditCost cE (restrictNodeMap φ U) (restrictNodeMap φ Uᶜ) =
        cutEditCost cE (restrictNodeMap φ Uᶜ) (restrictNodeMap φ U) := by
    unfold cutEditCost
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun v _ ↦ Finset.sum_congr rfl (fun u _ ↦ ?_))
    rw [Sym2.eq_swap (a := u.1), Sym2.eq_swap (a := restrictNodeMap φ U u)]
  have hadapt :
      adaptedInducedEditCost cV cE (restrictNodeMap φ Uᶜ) (restrictNodeMap φ U) =
        partialInducedEditCost cV cE (restrictNodeMap φ U) +
          cutEditCost cE (restrictNodeMap φ Uᶜ) (restrictNodeMap φ U) := by
    unfold adaptedInducedEditCost partialInducedEditCost partialNodeEditCost
      adaptedNodeEditCost cutEditCost
    rw [Finset.sum_add_distrib, Finset.sum_comm]
    abel
  rw [hcut_symm, hadapt]
  abel

/-- Canonical bijection between node maps `φ : V ≃ W` extending `ψ : U ↪ W` and node maps
`χ : Uᶜ ≃ (Set.range ψ)ᶜ` between the remaining vertex sets. -/
noncomputable def extensionEquiv {U : Set V} (ψ : U ↪ W) :
    {φ : V ≃ W // ∀ u : U, φ u.1 = ψ u} ≃ ((Uᶜ : Set V) ≃ ((Set.range ψ)ᶜ : Set W)) := by
  classical
  refine
    { toFun := fun ⟨φ, hφ⟩ ↦
        { toFun := fun v ↦
            ⟨φ v.1, by
              rintro ⟨u, hu⟩
              have h1 : φ u.1 = φ v.1 := (hφ u).trans hu
              exact v.2 (φ.injective h1 ▸ u.2)⟩
          invFun := fun w ↦
            ⟨φ.symm w.1, by
              intro hv
              apply w.2
              refine ⟨⟨φ.symm w.1, hv⟩, ?_⟩
              rw [← hφ ⟨φ.symm w.1, hv⟩, Equiv.apply_symm_apply]⟩
          left_inv := fun v ↦ Subtype.ext (φ.symm_apply_apply v.1)
          right_inv := fun w ↦ Subtype.ext (φ.apply_symm_apply w.1) }
      invFun := fun χ ↦
        ⟨{ toFun := fun v ↦ if hv : v ∈ U then ψ ⟨v, hv⟩ else (χ ⟨v, hv⟩).1
           invFun := fun w ↦
             if hw : w ∈ Set.range ψ then (Equiv.ofInjective ψ ψ.injective |>.symm ⟨w, hw⟩).1
             else (χ.symm ⟨w, hw⟩).1
           left_inv := fun v ↦ by
             by_cases hv : v ∈ U
             · have hmem : ψ ⟨v, hv⟩ ∈ Set.range ψ := ⟨⟨v, hv⟩, rfl⟩
               simp only [hv, ↓reduceDIte, hmem]
               have h := (Equiv.ofInjective ψ ψ.injective).symm_apply_apply ⟨v, hv⟩
               exact congrArg Subtype.val h
             · have hmem : (χ ⟨v, hv⟩).1 ∉ Set.range ψ := (χ ⟨v, hv⟩).2
               simp only [hv, ↓reduceDIte, hmem]
               exact congrArg Subtype.val (χ.symm_apply_apply ⟨v, hv⟩)
           right_inv := fun w ↦ by
             by_cases hw : w ∈ Set.range ψ
             · rcases hw with ⟨u, rfl⟩
               have hmem : ψ u ∈ Set.range ψ := ⟨u, rfl⟩
               simp only [hmem, ↓reduceDIte]
               have h := (Equiv.ofInjective ψ ψ.injective).symm_apply_apply u
               have hu : ((Equiv.ofInjective ψ ψ.injective).symm ⟨ψ u, hmem⟩).1 ∈ U :=
                 ((Equiv.ofInjective ψ ψ.injective).symm ⟨ψ u, hmem⟩).2
               simp only [hu, ↓reduceDIte]
               exact congrArg ψ h
             · have hnot : (χ.symm ⟨w, hw⟩).1 ∉ U := (χ.symm ⟨w, hw⟩).2
               simp only [hw, ↓reduceDIte, hnot]
               exact congrArg Subtype.val (χ.apply_symm_apply ⟨w, hw⟩) },
         fun u ↦ by simp [u.2]⟩
      left_inv := fun ⟨φ, hφ⟩ ↦ by
        apply Subtype.ext; ext v
        by_cases hv : v ∈ U
        · simp [hv, hφ ⟨v, hv⟩]
        · simp [hv]
      right_inv := fun χ ↦ by
        ext v
        have hv : v.1 ∉ U := v.2
        simp [hv] }

/-- **Lemma `lemma:restricted_ged_to_induced_costs`** (`main.tex:347-352`): for `U ⊆ V` and
`ψ : U ↪ W` with `|V| = |W|`,
`GED^ψ(G, H) = c(ψ) + GED(G - U, H - im(ψ), c_V^ψ, c_E)`. -/
theorem restrictedGed_eq_add_ged_adapted [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (cV : V → W → ℝ≥0) (cE : EdgeEditCost G H)
    (hcard : Fintype.card V = Fintype.card W) (U : Set V) (ψ : U ↪ W) :
    let _ : Fintype (Uᶜ : Set V) := Fintype.ofFinite (Uᶜ : Set V)
    restrictedGed G H cV cE U ψ =
      partialInducedEditCost cV cE ψ +
        ged (G.induce Uᶜ) (H.induce (Set.range ψ)ᶜ)
          (fun v w ↦ adaptedNodeEditCost cV cE ψ v.1 w.1)
          (cE.induce Uᶜ (Set.range ψ)ᶜ) := by
  classical
  let _ : Fintype (Uᶜ : Set V) := Fintype.ofFinite (Uᶜ : Set V)
  let _ : Fintype ((Set.range ψ)ᶜ : Set W) := Fintype.ofFinite ((Set.range ψ)ᶜ : Set W)
  have hcard_compl : Fintype.card (Uᶜ : Set V) = Fintype.card ((Set.range ψ)ᶜ : Set W) :=
    card_compl_eq_of_embedding hcard U ψ
  have : Nonempty ((Uᶜ : Set V) ≃ ((Set.range ψ)ᶜ : Set W)) := ⟨Fintype.equivOfCardEq hcard_compl⟩
  have hcost : ∀ φ : {φ : V ≃ W // ∀ u : U, φ u.1 = ψ u},
      inducedEditCost cV cE φ.1 =
        partialInducedEditCost cV cE ψ +
          inducedEditCost (fun v w ↦ adaptedNodeEditCost cV cE ψ v.1 w.1)
            (cE.induce Uᶜ (Set.range ψ)ᶜ) (extensionEquiv ψ φ) := by
    intro ⟨φ, hφ⟩
    rw [inducedEditCost_eq_add_adapted_left cV cE φ U]
    have hres : restrictNodeMap φ U = ψ := by
      ext u; exact hφ u
    rw [hres]
    congr 1
    unfold adaptedInducedEditCost inducedEditCost
    congr 1
    unfold partialEdgeEditCost edgeEditCost
    refine Finset.sum_congr rfl (fun e _ ↦ ?_)
    rw [EdgeEditCost.eval_induce, Sym2.map_map]
    rfl
  unfold restrictedGed ged
  calc
    (⨅ φ : {φ : V ≃ W // ∀ u : U, φ u.1 = ψ u}, inducedEditCost cV cE φ.1)
      = ⨅ φ : {φ : V ≃ W // ∀ u : U, φ u.1 = ψ u},
          (partialInducedEditCost cV cE ψ +
            inducedEditCost (fun v w ↦ adaptedNodeEditCost cV cE ψ v.1 w.1)
              (cE.induce Uᶜ (Set.range ψ)ᶜ) (extensionEquiv ψ φ)) :=
          iInf_congr hcost
    _ = ⨅ χ : (Uᶜ : Set V) ≃ ((Set.range ψ)ᶜ : Set W),
          (partialInducedEditCost cV cE ψ +
            inducedEditCost (fun v w ↦ adaptedNodeEditCost cV cE ψ v.1 w.1)
              (cE.induce Uᶜ (Set.range ψ)ᶜ) χ) :=
          (extensionEquiv ψ).iInf_congr (fun _ ↦ rfl)
    _ = partialInducedEditCost cV cE ψ +
          ⨅ χ : (Uᶜ : Set V) ≃ ((Set.range ψ)ᶜ : Set W),
            inducedEditCost (fun v w ↦ adaptedNodeEditCost cV cE ψ v.1 w.1)
              (cE.induce Uᶜ (Set.range ψ)ᶜ) χ := by
          obtain ⟨χ₀, hχ₀⟩ := exists_eq_ciInf_of_finite
            (f := fun χ : (Uᶜ : Set V) ≃ ((Set.range ψ)ᶜ : Set W) ↦
              inducedEditCost (fun v w ↦ adaptedNodeEditCost cV cE ψ v.1 w.1)
                (cE.induce Uᶜ (Set.range ψ)ᶜ) χ)
          apply le_antisymm
          · rw [← hχ₀]
            exact ciInf_le (OrderBot.bddBelow _) χ₀
          · exact le_ciInf (fun χ ↦ add_le_add le_rfl (ciInf_le (OrderBot.bddBelow _) χ))

/-- **Observation** (`main.tex:366-371`): for any `U ⊆ V` with `|V| = |W|`,
`GED(G, H) = min_{ψ ∈ Inj(U, W)} GED^ψ(G, H)`. -/
theorem ged_eq_iInf_restrictedGed [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (cV : V → W → ℝ≥0) (cE : EdgeEditCost G H)
    (hcard : Fintype.card V = Fintype.card W) (U : Set V) :
    ged G H cV cE = ⨅ ψ : U ↪ W, restrictedGed G H cV cE U ψ := by
  have : Nonempty (V ≃ W) := ⟨Fintype.equivOfCardEq hcard⟩
  have : Nonempty (U ↪ W) := ⟨restrictNodeMap (Classical.arbitrary (V ≃ W)) U⟩
  apply le_antisymm
  · refine le_ciInf (fun ψ ↦ ?_)
    let _ : Fintype (Uᶜ : Set V) := Fintype.ofFinite (Uᶜ : Set V)
    let _ : Fintype ((Set.range ψ)ᶜ : Set W) := Fintype.ofFinite ((Set.range ψ)ᶜ : Set W)
    have hcard_compl : Fintype.card (Uᶜ : Set V) = Fintype.card ((Set.range ψ)ᶜ : Set W) :=
      card_compl_eq_of_embedding hcard U ψ
    have : Nonempty {φ : V ≃ W // ∀ u : U, φ u.1 = ψ u} :=
      ⟨(extensionEquiv ψ).symm (Fintype.equivOfCardEq hcard_compl)⟩
    exact le_ciInf (fun φ ↦ ged_le_inducedEditCost cV cE φ.1)
  · refine le_ciInf (fun φ ↦ ?_)
    refine (ciInf_le (OrderBot.bddBelow _) (restrictNodeMap φ U)).trans ?_
    exact ciInf_le
      (f := fun φ' : {φ' : V ≃ W // ∀ u : U, φ' u.1 = restrictNodeMap φ U u} ↦
        inducedEditCost cV cE φ'.1)
      (OrderBot.bddBelow _) ⟨φ, fun _ ↦ rfl⟩

/-- **Corollary `lemma:ged-embed`** (`main.tex:373-378`): for any `U ⊆ V` with `|V| = |W|`,
`GED(G, H) = min_{ψ ∈ Inj(U, W)} (c(ψ) + GED(G - U, H - im(ψ), c_V^ψ, c_E))`. -/
theorem ged_eq_iInf_adapted [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (cV : V → W → ℝ≥0) (cE : EdgeEditCost G H)
    (hcard : Fintype.card V = Fintype.card W) (U : Set V) :
    let _ : Fintype (Uᶜ : Set V) := Fintype.ofFinite (Uᶜ : Set V)
    ged G H cV cE =
      ⨅ ψ : U ↪ W,
        partialInducedEditCost cV cE ψ +
          ged (G.induce Uᶜ) (H.induce (Set.range ψ)ᶜ)
            (fun v w ↦ adaptedNodeEditCost cV cE ψ v.1 w.1)
            (cE.induce Uᶜ (Set.range ψ)ᶜ) := by
  let _ : Fintype (Uᶜ : Set V) := Fintype.ofFinite (Uᶜ : Set V)
  rw [ged_eq_iInf_restrictedGed cV cE hcard U]
  exact iInf_congr (fun ψ ↦ restrictedGed_eq_add_ged_adapted cV cE hcard U ψ)

/-! ### 4. Combining GEDs of Disjoint Subgraphs (`lemma:ged-split`) -/

/-- When there are no edges of `G` between `V₁` and `V₁ᶜ`, the cut edit cost `c_δ(ψ₁, ψ₂)` depends
only on `W₁ = im(ψ₁)` and equals `c_δ^+(W₁)` (`main.tex:451-455`). -/
theorem cutEditCost_eq_cutInsertCost_of_no_cross_edges [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (cE : EdgeEditCost G H) (φ : V ≃ W) {V₁ : Set V}
    (hno : ∀ ⦃v₁ v₂ : V⦄, v₁ ∈ V₁ → v₂ ∉ V₁ → ¬ G.Adj v₁ v₂) :
    cutEditCost cE (restrictNodeMap φ V₁) (restrictNodeMap φ V₁ᶜ) =
      cutInsertCost cE (Set.range (restrictNodeMap φ V₁)) := by
  classical
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype (V₁ᶜ : Set V) := Fintype.ofFinite (V₁ᶜ : Set V)
  let _ : Fintype (Set.range (restrictNodeMap φ V₁)) :=
    Fintype.ofFinite (Set.range (restrictNodeMap φ V₁))
  let _ : Fintype ((Set.range (restrictNodeMap φ V₁))ᶜ : Set W) :=
    Fintype.ofFinite ((Set.range (restrictNodeMap φ V₁))ᶜ : Set W)
  let e₁ : V₁ ≃ Set.range (restrictNodeMap φ V₁) :=
    Equiv.ofInjective (restrictNodeMap φ V₁) (restrictNodeMap φ V₁).injective
  let e₂ : (V₁ᶜ : Set V) ≃ ((Set.range (restrictNodeMap φ V₁))ᶜ : Set W) :=
    extensionEquiv (restrictNodeMap φ V₁) ⟨φ, fun _ ↦ rfl⟩
  unfold cutEditCost cutInsertCost
  have h1 : ∀ v₁ : V₁, ∀ v₂ : (V₁ᶜ : Set V),
      cE.eval s(v₁.1, v₂.1) s(restrictNodeMap φ V₁ v₁, restrictNodeMap φ V₁ᶜ v₂) =
        cE.insCost s((e₁ v₁).1, (e₂ v₂).1) := by
    intro v₁ v₂
    have hnot : s(v₁.1, v₂.1) ∉ G.edgeSet := by
      rw [SimpleGraph.mem_edgeSet]
      exact hno v₁.2 v₂.2
    rw [cE.eval_of_notMem hnot]
    rfl
  calc
    ∑ v₁ : V₁, ∑ v₂ : (V₁ᶜ : Set V),
        cE.eval s(v₁.1, v₂.1) s(restrictNodeMap φ V₁ v₁, restrictNodeMap φ V₁ᶜ v₂)
      = ∑ v₁ : V₁, ∑ v₂ : (V₁ᶜ : Set V), cE.insCost s((e₁ v₁).1, (e₂ v₂).1) :=
          Fintype.sum_congr _ _ (fun v₁ ↦ Fintype.sum_congr _ _ (fun v₂ ↦ h1 v₁ v₂))
    _ = ∑ w₁ : Set.range (restrictNodeMap φ V₁),
          ∑ w₂ : ((Set.range (restrictNodeMap φ V₁))ᶜ : Set W),
            cE.insCost s(w₁.1, w₂.1) := by
          rw [← Fintype.sum_equiv e₁ _
              (fun w₁ ↦ ∑ w₂ : ((Set.range (restrictNodeMap φ V₁))ᶜ : Set W),
                cE.insCost s(w₁.1, w₂.1)) (fun v₁ ↦ ?_)]
          exact Fintype.sum_equiv e₂ _ (fun w₂ ↦ cE.insCost s((e₁ v₁).1, w₂.1)) (fun _ ↦ rfl)

/-- For a fixed `ψ₁ : V₁ ↪ W` when `G` has no edges between `V₁` and `V₁ᶜ`,
`GED^{ψ₁}(G, H) = c(ψ₁) + c_δ^+(im(ψ₁)) + GED(G[V₁ᶜ], H - im(ψ₁))` (`main.tex:466-470`). -/
theorem restrictedGed_eq_of_no_cross_edges [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (cV : V → W → ℝ≥0) (cE : EdgeEditCost G H)
    (hcard : Fintype.card V = Fintype.card W) {V₁ : Set V}
    (hno : ∀ ⦃v₁ v₂ : V⦄, v₁ ∈ V₁ → v₂ ∉ V₁ → ¬ G.Adj v₁ v₂) (ψ₁ : V₁ ↪ W) :
    let _ : Fintype (V₁ᶜ : Set V) := Fintype.ofFinite (V₁ᶜ : Set V)
    restrictedGed G H cV cE V₁ ψ₁ =
      partialInducedEditCost cV cE ψ₁ + cutInsertCost cE (Set.range ψ₁) +
        ged (G.induce V₁ᶜ) (H.induce (Set.range ψ₁)ᶜ)
          (fun v w ↦ cV v.1 w.1) (cE.induce V₁ᶜ (Set.range ψ₁)ᶜ) := by
  classical
  let _ : Fintype (V₁ᶜ : Set V) := Fintype.ofFinite (V₁ᶜ : Set V)
  let _ : Fintype ((Set.range ψ₁)ᶜ : Set W) := Fintype.ofFinite ((Set.range ψ₁)ᶜ : Set W)
  have hcard_compl : Fintype.card (V₁ᶜ : Set V) = Fintype.card ((Set.range ψ₁)ᶜ : Set W) :=
    card_compl_eq_of_embedding hcard V₁ ψ₁
  have : Nonempty ((V₁ᶜ : Set V) ≃ ((Set.range ψ₁)ᶜ : Set W)) :=
    ⟨Fintype.equivOfCardEq hcard_compl⟩
  have hcost : ∀ φ : {φ : V ≃ W // ∀ u : V₁, φ u.1 = ψ₁ u},
      inducedEditCost cV cE φ.1 =
        partialInducedEditCost cV cE ψ₁ + cutInsertCost cE (Set.range ψ₁) +
          inducedEditCost (fun v w ↦ cV v.1 w.1) (cE.induce V₁ᶜ (Set.range ψ₁)ᶜ)
            (extensionEquiv ψ₁ φ) := by
    intro ⟨φ, hφ⟩
    rw [inducedEditCost_split cV cE φ V₁]
    have hres : restrictNodeMap φ V₁ = ψ₁ := by ext u; exact hφ u
    have hcut := cutEditCost_eq_cutInsertCost_of_no_cross_edges cE φ hno
    rw [hcut, hres]
    have h2 : partialInducedEditCost cV cE (restrictNodeMap φ V₁ᶜ) =
        inducedEditCost (fun v w ↦ cV v.1 w.1) (cE.induce V₁ᶜ (Set.range ψ₁)ᶜ)
          (extensionEquiv ψ₁ ⟨φ, hφ⟩) := by
      unfold partialInducedEditCost inducedEditCost
      congr 1
      unfold partialEdgeEditCost edgeEditCost
      refine Finset.sum_congr rfl (fun e _ ↦ ?_)
      rw [EdgeEditCost.eval_induce, Sym2.map_map]
      rfl
    rw [h2]
    abel
  unfold restrictedGed ged
  calc
    (⨅ φ : {φ : V ≃ W // ∀ u : V₁, φ u.1 = ψ₁ u}, inducedEditCost cV cE φ.1)
      = ⨅ φ : {φ : V ≃ W // ∀ u : V₁, φ u.1 = ψ₁ u},
          (partialInducedEditCost cV cE ψ₁ + cutInsertCost cE (Set.range ψ₁) +
            inducedEditCost (fun v w ↦ cV v.1 w.1) (cE.induce V₁ᶜ (Set.range ψ₁)ᶜ)
              (extensionEquiv ψ₁ φ)) :=
          iInf_congr hcost
    _ = ⨅ χ : (V₁ᶜ : Set V) ≃ ((Set.range ψ₁)ᶜ : Set W),
          (partialInducedEditCost cV cE ψ₁ + cutInsertCost cE (Set.range ψ₁) +
            inducedEditCost (fun v w ↦ cV v.1 w.1) (cE.induce V₁ᶜ (Set.range ψ₁)ᶜ) χ) :=
          (extensionEquiv ψ₁).iInf_congr (fun _ ↦ rfl)
    _ = partialInducedEditCost cV cE ψ₁ + cutInsertCost cE (Set.range ψ₁) +
          ⨅ χ : (V₁ᶜ : Set V) ≃ ((Set.range ψ₁)ᶜ : Set W),
            inducedEditCost (fun v w ↦ cV v.1 w.1) (cE.induce V₁ᶜ (Set.range ψ₁)ᶜ) χ := by
          obtain ⟨χ₀, hχ₀⟩ := exists_eq_ciInf_of_finite
            (f := fun χ : (V₁ᶜ : Set V) ≃ ((Set.range ψ₁)ᶜ : Set W) ↦
              inducedEditCost (fun v w ↦ cV v.1 w.1) (cE.induce V₁ᶜ (Set.range ψ₁)ᶜ) χ)
          apply le_antisymm
          · rw [← hχ₀]
            exact ciInf_le (OrderBot.bddBelow _) χ₀
          · exact le_ciInf (fun χ ↦ add_le_add le_rfl (ciInf_le (OrderBot.bddBelow _) χ))

/-- **Lemma `lemma:ged-split`** (Combining GEDs of disjoint subgraphs, `main.tex:458-463`):
if `V = V₁ ⊔ V₁ᶜ` has no edges of `G` between `V₁` and `V₁ᶜ` and `|V| = |W|`, then
`GED(G, H) = min_{W₁ ⊆ W, |W₁| = |V₁|} (GED(G[V₁], H[W₁]) + GED(G[V₁ᶜ], H - W₁) + c_δ^+(W₁))`. -/
theorem ged_disjoint_union [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    (cV : V → W → ℝ≥0) (cE : EdgeEditCost G H)
    (hcard : Fintype.card V = Fintype.card W) {V₁ : Set V}
    (hno : ∀ ⦃v₁ v₂ : V⦄, v₁ ∈ V₁ → v₂ ∉ V₁ → ¬ G.Adj v₁ v₂) :
    let _ : Fintype V₁ := Fintype.ofFinite V₁
    let _ : Fintype (V₁ᶜ : Set V) := Fintype.ofFinite (V₁ᶜ : Set V)
    ged G H cV cE =
      ⨅ W₁ : {W₁ : Finset W // W₁.card = Fintype.card V₁},
        ged (G.induce V₁) (H.induce (W₁.1 : Set W))
            (fun v w ↦ cV v.1 w.1) (cE.induce V₁ (W₁.1 : Set W)) +
          ged (G.induce V₁ᶜ) (H.induce (W₁.1 : Set W)ᶜ)
            (fun v w ↦ cV v.1 w.1) (cE.induce V₁ᶜ (W₁.1 : Set W)ᶜ) +
          cutInsertCost cE (W₁.1 : Set W) := by
  classical
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype (V₁ᶜ : Set V) := Fintype.ofFinite (V₁ᶜ : Set V)
  have hle_card : Fintype.card V₁ ≤ Fintype.card W := by
    rw [← hcard]
    exact Fintype.card_subtype_le (fun v : V ↦ v ∈ V₁)
  obtain ⟨W₀, -, hW₀⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset W)) hle_card
  have : Nonempty {W₁ : Finset W // W₁.card = Fintype.card V₁} := ⟨⟨W₀, hW₀⟩⟩
  have : Nonempty (V ≃ W) := ⟨Fintype.equivOfCardEq hcard⟩
  have : Nonempty (V₁ ↪ W) := ⟨restrictNodeMap (Classical.arbitrary (V ≃ W)) V₁⟩
  rw [ged_eq_iInf_restrictedGed cV cE hcard V₁]
  apply le_antisymm
  · refine le_ciInf (fun ⟨W₁, hW₁⟩ ↦ ?_)
    have hcard₁ : Fintype.card V₁ = Fintype.card (W₁ : Set W) := by
      have hc : Fintype.card (W₁ : Set W) = W₁.card := Fintype.card_coe W₁
      omega
    obtain ⟨ψe, hψe⟩ := exists_optimal_nodeMap
      (G := G.induce V₁) (H := H.induce (W₁ : Set W))
      (fun v w ↦ cV v.1 w.1) (cE.induce V₁ (W₁ : Set W)) hcard₁
    let ψ₁ : V₁ ↪ W := ψe.toEmbedding.trans (Function.Embedding.subtype (· ∈ (W₁ : Set W)))
    have hrange : Set.range ψ₁ = (W₁ : Set W) := by
      ext w
      constructor
      · rintro ⟨v, rfl⟩; exact (ψe v).2
      · intro hw
        exact ⟨ψe.symm ⟨w, hw⟩, by simp [ψ₁]⟩
    have hpart : partialInducedEditCost cV cE ψ₁ =
        ged (G.induce V₁) (H.induce (W₁ : Set W))
          (fun v w ↦ cV v.1 w.1) (cE.induce V₁ (W₁ : Set W)) := by
      rw [← hψe]
      exact partialInducedEditCost_eq_inducedEditCost_induce cV cE ψe
    refine (ciInf_le (OrderBot.bddBelow _) ψ₁).trans ?_
    rw [restrictedGed_eq_of_no_cross_edges cV cE hcard hno ψ₁, hpart,
      ged_induce_congr_right cV cE V₁ᶜ (congrArg compl hrange), hrange]
    exact le_of_eq (by abel)
  · refine le_ciInf (fun ψ₁ ↦ ?_)
    rw [restrictedGed_eq_of_no_cross_edges cV cE hcard hno ψ₁]
    let W₁ : Finset W := (Finset.univ : Finset V₁).image ψ₁
    have hW₁_coe : (W₁ : Set W) = Set.range ψ₁ := by
      ext w
      simp [W₁]
    have hW₁_card : W₁.card = Fintype.card V₁ := by
      rw [Finset.card_image_of_injective _ ψ₁.injective, Finset.card_univ]
    refine (ciInf_le (OrderBot.bddBelow _) ⟨W₁, hW₁_card⟩).trans ?_
    let ψe : V₁ ≃ (W₁ : Set W) :=
      (Equiv.ofInjective ψ₁ ψ₁.injective).trans
        (Equiv.subtypeEquivRight (fun w ↦ by rw [hW₁_coe]))
    have hpart : partialInducedEditCost cV cE ψ₁ =
        inducedEditCost (fun v w ↦ cV v.1 w.1) (cE.induce V₁ (W₁ : Set W)) ψe := by
      have h := partialInducedEditCost_eq_inducedEditCost_induce cV cE ψe
      have hψ_eq : ψe.toEmbedding.trans (Function.Embedding.subtype (· ∈ (W₁ : Set W))) = ψ₁ := by
        ext v; simp [ψe]
      rw [hψ_eq] at h
      exact h
    have hged₁ :
        ged (G.induce V₁) (H.induce (W₁ : Set W))
          (fun v w ↦ cV v.1 w.1) (cE.induce V₁ (W₁ : Set W)) ≤
        partialInducedEditCost cV cE ψ₁ := by
      rw [hpart]
      exact ged_le_inducedEditCost _ _ ψe
    rw [ged_induce_congr_right cV cE V₁ᶜ (congrArg compl hW₁_coe.symm), ← hW₁_coe]
    have hadd := add_le_add hged₁ (le_refl (cutInsertCost cE (W₁ : Set W) +
      ged (G.induce V₁ᶜ) (H.induce (W₁ : Set W)ᶜ)
        (fun v w ↦ cV v.1 w.1) (cE.induce V₁ᶜ (W₁ : Set W)ᶜ)))
    convert hadd using 1 <;> abel

end AdaptedCosts

/-! ### 5. Dummy-Vertex Padding for Unequal Graph Sizes (Appendix A) -/

section DummyPadding

variable {V W : Type*}

/-- Injective GED from a smaller graph `G` (`|V| ≤ |W|`) to `H`, where unmapped vertices of `H`
incur node insertion costs `insV w` and unmapped edges of `H` incur edge insertion costs
(`main.tex:719-721`). -/
noncomputable def injectiveGed [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W)
    (cV : V → W → ℝ≥0) (insV : W → ℝ≥0) (cE : EdgeEditCost G H) : ℝ≥0 := by
  classical
  exact ⨅ ψ : V ↪ W,
    (∑ v : V, cV v (ψ v)) +
      (let _ : Fintype ((Set.range ψ)ᶜ : Set W) := Fintype.ofFinite _
       ∑ w : ((Set.range ψ)ᶜ : Set W), insV w.1) +
      (∑ e ∈ potEdges V, cE.eval e (Sym2.map ψ e)) +
      (∑ f ∈ (potEdges W).filter (fun f ↦ f ∉ (potEdges V).image (Sym2.map ψ)), cE.insCost f)

/-- Graph obtained by adding `k` isolated dummy vertices `Fin k` to `G` (`main.tex:719`). -/
def addDummyVertices (G : SimpleGraph V) (k : ℕ) : SimpleGraph (V ⊕ Fin k) where
  Adj u v := match u, v with
    | Sum.inl x, Sum.inl y => G.Adj x y
    | _, _ => False
  symm := ⟨by
    rintro (x | i) (y | j) h
    · exact h.symm
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by
    rintro (x | i) h
    · exact G.loopless.irrefl x h
    · exact h⟩

/-- Edge edit cost model extended from `(G, H)` to `(G + V_ε, H)`. -/
def EdgeEditCost.addDummy {G : SimpleGraph V} {H : SimpleGraph W}
    (cE : EdgeEditCost G H) (k : ℕ) : EdgeEditCost (addDummyVertices G k) H where
  sub e f :=
    Sym2.lift ⟨fun u v ↦ match u, v with
      | Sum.inl x, Sum.inl y => cE.sub s(x, y) f
      | _, _ => 0,
      fun u v ↦ by
        cases u <;> cases v <;> simp [Sym2.eq_swap]⟩ e
  del e :=
    Sym2.lift ⟨fun u v ↦ match u, v with
      | Sum.inl x, Sum.inl y => cE.del s(x, y)
      | _, _ => 0,
      fun u v ↦ by
        cases u <;> cases v <;> simp [Sym2.eq_swap]⟩ e
  ins f := cE.ins f

private lemma eval_addDummy_inl {G : SimpleGraph V} {H : SimpleGraph W}
    (cE : EdgeEditCost G H) (k : ℕ) (e : Sym2 V) (f : Sym2 W) :
    (cE.addDummy k).eval (Sym2.map Sum.inl e) f = cE.eval e f := by
  classical
  refine Sym2.ind (fun x y ↦ ?_) e
  have hmem : s((Sum.inl x : V ⊕ Fin k), Sum.inl y) ∈ (addDummyVertices G k).edgeSet ↔
      s(x, y) ∈ G.edgeSet := Iff.rfl
  change (if s((Sum.inl x : V ⊕ Fin k), Sum.inl y) ∈ (addDummyVertices G k).edgeSet then
      if f ∈ H.edgeSet then (cE.addDummy k).sub s(Sum.inl x, Sum.inl y) f
      else (cE.addDummy k).del s(Sum.inl x, Sum.inl y)
    else if f ∈ H.edgeSet then (cE.addDummy k).ins f else 0) = cE.eval s(x, y) f
  simp only [EdgeEditCost.eval, hmem, EdgeEditCost.addDummy, Sym2.lift_mk]

/-- **Appendix A dummy-vertex padding** (`main.tex:719-721`): adding `k = |W| - |V|` isolated
dummy vertices to `G` with node cost `c_V(ε_i, w) = insV w` yields a balanced GED instance whose
GED equals `injectiveGed`. -/
theorem ged_dummy_padding [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (cV : V → W → ℝ≥0) (insV : W → ℝ≥0) (cE : EdgeEditCost G H)
    (hle : Fintype.card V ≤ Fintype.card W) :
    ged (addDummyVertices G (Fintype.card W - Fintype.card V)) H
      (Sum.elim cV (fun _ w ↦ insV w)) (cE.addDummy (Fintype.card W - Fintype.card V)) =
    injectiveGed G H cV insV cE := by
  classical
  let k := Fintype.card W - Fintype.card V
  have hcard : Fintype.card (V ⊕ Fin k) = Fintype.card W := by
    simp only [Fintype.card_sum, Fintype.card_fin, k]; omega
  have : Nonempty ((V ⊕ Fin k) ≃ W) := ⟨Fintype.equivOfCardEq hcard⟩
  have hcost : ∀ φ : (V ⊕ Fin k) ≃ W,
      let ψ : V ↪ W := (Function.Embedding.inl).trans φ.toEmbedding
      inducedEditCost (Sum.elim cV (fun _ w ↦ insV w)) (cE.addDummy k) φ =
        (∑ v : V, cV v (ψ v)) +
          (let _ : Fintype ((Set.range ψ)ᶜ : Set W) := Fintype.ofFinite _
           ∑ w : ((Set.range ψ)ᶜ : Set W), insV w.1) +
          (∑ e ∈ potEdges V, cE.eval e (Sym2.map ψ e)) +
          (∑ f ∈ (potEdges W).filter (fun f ↦ f ∉ (potEdges V).image (Sym2.map ψ)),
            cE.insCost f) := by
    intro φ
    let ψ : V ↪ W := (Function.Embedding.inl).trans φ.toEmbedding
    let _ : Fintype ((Set.range ψ)ᶜ : Set W) := Fintype.ofFinite _
    have hnode : nodeEditCost (Sum.elim cV (fun _ w ↦ insV w)) φ =
        (∑ v : V, cV v (ψ v)) + ∑ w : ((Set.range ψ)ᶜ : Set W), insV w.1 := by
      unfold nodeEditCost
      rw [Fintype.sum_sum_type]
      congr 1
      let fD : Fin k → ((Set.range ψ)ᶜ : Set W) := fun i ↦
        ⟨φ (Sum.inr i), by
          rintro ⟨v, hv⟩
          exact Sum.inl_ne_inr (φ.injective hv)⟩
      have hfD : Function.Bijective fD := by
        refine ⟨fun i j h ↦ ?_, fun ⟨w, hw⟩ ↦ ?_⟩
        · exact Sum.inr.inj (φ.injective (congrArg Subtype.val h))
        · cases h : φ.symm w with
          | inl v =>
            exfalso
            exact hw ⟨v, by have := congrArg φ h; simpa [ψ] using this.symm⟩
          | inr i =>
            refine ⟨i, Subtype.ext ?_⟩
            have := congrArg φ h
            simpa [fD] using this.symm
      exact Fintype.sum_equiv (Equiv.ofBijective fD hfD) _ (fun w ↦ insV w.1) (fun _ ↦ rfl)
    have hedge : edgeEditCost (cE.addDummy k) φ =
        (∑ e ∈ potEdges V, cE.eval e (Sym2.map ψ e)) +
          ∑ f ∈ (potEdges W).filter (fun f ↦ f ∉ (potEdges V).image (Sym2.map ψ)),
            cE.insCost f := by
      unfold edgeEditCost
      let sInl : Finset (Sym2 (V ⊕ Fin k)) := (potEdges V).image (Sym2.map Sum.inl)
      have hsub : sInl ⊆ potEdges (V ⊕ Fin k) := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨e₀, he₀, rfl⟩
        rw [mem_potEdges_iff] at he₀ ⊢
        refine Sym2.ind (fun a b ↦ ?_) e₀ he₀
        intro hab h
        rw [Sym2.mk_isDiag_iff] at hab
        change s((Sum.inl a : V ⊕ Fin k), Sum.inl b).IsDiag at h
        rw [Sym2.mk_isDiag_iff] at h
        exact hab (Sum.inl.inj h)
      rw [← Finset.sum_sdiff hsub]
      rw [add_comm]
      congr 1
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ Sym2.map.injective Sum.inl_injective h)]
        refine Finset.sum_congr rfl (fun e _ ↦ ?_)
        rw [eval_addDummy_inl, Sym2.map_map]
        rfl
      · have hbij :
            ∑ e ∈ potEdges (V ⊕ Fin k) \ sInl, (cE.addDummy k).eval e (Sym2.map φ e) =
            ∑ e ∈ potEdges (V ⊕ Fin k) \ sInl, cE.insCost (Sym2.map φ e) := by
          refine Finset.sum_congr rfl (fun e he ↦ ?_)
          rw [Finset.mem_sdiff] at he
          have hnotE : e ∉ (addDummyVertices G k).edgeSet := by
            refine Sym2.ind (fun u v ↦ ?_) e he
            intro he
            cases u with
            | inl x =>
              cases v with
              | inl y =>
                intro hadj
                apply he.2
                refine Finset.mem_image.mpr ⟨s(x, y), ?_, rfl⟩
                rw [mem_potEdges_iff, Sym2.mk_isDiag_iff]
                exact G.ne_of_adj hadj
              | inr j => exact id
            | inr i => exact id
          rw [(cE.addDummy k).eval_of_notMem hnotE]
          rfl
        rw [hbij]
        have himg : (potEdges (V ⊕ Fin k) \ sInl).image (Sym2.map φ) =
            (potEdges W).filter (fun f ↦ f ∉ (potEdges V).image (Sym2.map ψ)) := by
          ext f
          simp only [Finset.mem_image, Finset.mem_sdiff, Finset.mem_filter]
          constructor
          · rintro ⟨e, ⟨he, hne⟩, rfl⟩
            refine ⟨?_, ?_⟩
            · rw [mem_potEdges_iff] at he ⊢
              refine Sym2.ind (fun u v ↦ ?_) e he
              intro huv h
              rw [Sym2.mk_isDiag_iff] at huv
              change s(φ u, φ v).IsDiag at h
              rw [Sym2.mk_isDiag_iff] at h
              exact huv (φ.injective h)
            · rintro ⟨e₀, he₀, heq⟩
              apply hne
              refine Finset.mem_image.mpr ⟨e₀, he₀, ?_⟩
              apply Sym2.map.injective φ.injective
              rw [Sym2.map_map]
              exact heq
          · rintro ⟨hf, hnot⟩
            refine ⟨Sym2.map φ.symm f, ⟨?_, ?_⟩, ?_⟩
            · rw [mem_potEdges_iff] at hf ⊢
              refine Sym2.ind (fun x y ↦ ?_) f hf
              intro hxy h
              rw [Sym2.mk_isDiag_iff] at hxy
              change s(φ.symm x, φ.symm y).IsDiag at h
              rw [Sym2.mk_isDiag_iff] at h
              exact hxy (φ.symm.injective h)
            · intro hmem
              rcases Finset.mem_image.mp hmem with ⟨e₀, he₀, heq⟩
              apply hnot
              refine ⟨e₀, he₀, ?_⟩
              have h1 := congrArg (Sym2.map φ) heq
              rw [Sym2.map_map, Sym2.map_map] at h1
              simpa [ψ] using h1
            · rw [Sym2.map_map]
              simp
        rw [← himg, Finset.sum_image (fun _ _ _ _ h ↦ Sym2.map.injective φ.injective h)]
    unfold inducedEditCost
    rw [hnode, hedge]
    abel
  have : Nonempty (V ↪ W) :=
    ⟨(Function.Embedding.inl).trans (Classical.arbitrary ((V ⊕ Fin k) ≃ W)).toEmbedding⟩
  unfold ged injectiveGed
  apply le_antisymm
  · refine le_ciInf (fun ψ ↦ ?_)
    have hcard_compl :
        let _ : Fintype ((Set.range ψ)ᶜ : Set W) := Fintype.ofFinite _
        Fintype.card (Fin k) = Fintype.card ((Set.range ψ)ᶜ : Set W) := by
      let _ : Fintype (Set.range ψ) := Fintype.ofFinite _
      let _ : Fintype ((Set.range ψ)ᶜ : Set W) := Fintype.ofFinite _
      have he : (Set.range ψ ⊕ ((Set.range ψ)ᶜ : Set W)) ≃ W :=
        { toFun := Sum.elim Subtype.val Subtype.val
          invFun := fun w ↦ if hw : w ∈ Set.range ψ then Sum.inl ⟨w, hw⟩ else Sum.inr ⟨w, hw⟩
          left_inv := by
            rintro (⟨w, hw⟩ | ⟨w, hw⟩)
            · simp [hw]
            · have hw' : w ∉ Set.range ψ := hw; simp [hw']
          right_inv := fun w ↦ by by_cases hw : w ∈ Set.range ψ <;> simp [hw] }
      have hc : Fintype.card (Set.range ψ) + Fintype.card ((Set.range ψ)ᶜ : Set W) =
          Fintype.card W := by
        rw [← Fintype.card_sum, Fintype.card_congr he]
      have hr : Fintype.card V = Fintype.card (Set.range ψ) :=
        Fintype.card_congr (Equiv.ofInjective ψ ψ.injective)
      rw [Fintype.card_fin]; omega
    let _ : Fintype ((Set.range ψ)ᶜ : Set W) := Fintype.ofFinite _
    let eR : Fin k ≃ ((Set.range ψ)ᶜ : Set W) := Fintype.equivOfCardEq hcard_compl
    let φ : (V ⊕ Fin k) ≃ W :=
      { toFun := Sum.elim ψ (fun i ↦ (eR i).1)
        invFun := fun w ↦
          if hw : w ∈ Set.range ψ then Sum.inl ((Equiv.ofInjective ψ ψ.injective).symm ⟨w, hw⟩)
          else Sum.inr (eR.symm ⟨w, hw⟩)
        left_inv := by
          rintro (v | i)
          · have hv : ψ v ∈ Set.range ψ := ⟨v, rfl⟩
            simp only [Sum.elim_inl, hv, ↓reduceDIte]
            exact congrArg Sum.inl ((Equiv.ofInjective ψ ψ.injective).symm_apply_apply v)
          · have hi : (eR i).1 ∉ Set.range ψ := (eR i).2
            simp only [Sum.elim_inr, hi, ↓reduceDIte]
            exact congrArg Sum.inr (eR.symm_apply_apply i)
        right_inv := fun w ↦ by
          by_cases hw : w ∈ Set.range ψ
          · rcases hw with ⟨v, rfl⟩
            have hv : ψ v ∈ Set.range ψ := ⟨v, rfl⟩
            simp only [hv, ↓reduceDIte, Sum.elim_inl]
            exact congrArg ψ ((Equiv.ofInjective ψ ψ.injective).symm_apply_apply v)
          · simp only [hw, ↓reduceDIte, Sum.elim_inr]
            exact congrArg Subtype.val (eR.apply_symm_apply ⟨w, hw⟩) }
    have hψ_eq : (Function.Embedding.inl).trans φ.toEmbedding = ψ := by
      ext v; rfl
    refine (ciInf_le (OrderBot.bddBelow _) φ).trans ?_
    have hcostφ := hcost φ
    dsimp only at hcostφ
    rw [hψ_eq] at hcostφ
    exact le_of_eq hcostφ
  · refine le_ciInf (fun φ ↦ ?_)
    rw [hcost φ]
    exact ciInf_le (OrderBot.bddBelow _) ((Function.Embedding.inl).trans φ.toEmbedding)

end DummyPadding

/-! ### 6. Concrete Non-Degenerate Witness -/

/-- Non-degenerate witness on `Fin 3` showing that the Graph Edit Distance between the path graph
`P_3` and the complete graph `K_3` under unit edge edit costs and zero node costs equals `1`. -/
theorem ged_path3_complete3_eq_one :
    let G : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}
    let H : SimpleGraph (Fin 3) := ⊤
    let cV : Fin 3 → Fin 3 → ℝ≥0 := fun _ _ ↦ 0
    let cE : EdgeEditCost G H := ⟨fun _ _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1⟩
    ged G H cV cE = 1 := by
  classical
  dsimp only
  let G : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}
  let H : SimpleGraph (Fin 3) := ⊤
  let cV : Fin 3 → Fin 3 → ℝ≥0 := fun _ _ ↦ 0
  let cE : EdgeEditCost G H := ⟨fun _ _ ↦ 0, fun _ ↦ 1, fun _ ↦ 1⟩
  have hpe : potEdges (Fin 3) = {s(0, 1), s(0, 2), s(1, 2)} := by
    ext e
    refine Sym2.ind (fun a b ↦ ?_) e
    rw [mem_potEdges_iff, Sym2.mk_isDiag_iff]
    fin_cases a <;> fin_cases b <;> simp
  have hcost : ∀ φ : Fin 3 ≃ Fin 3, inducedEditCost cV cE φ = 1 := by
    intro φ
    unfold inducedEditCost nodeEditCost edgeEditCost
    rw [hpe]
    have h01 : s((0 : Fin 3), 1) ∈ G.edgeSet := by simp [G]
    have h12 : s((1 : Fin 3), 2) ∈ G.edgeSet := by simp [G]
    have h02 : s((0 : Fin 3), 2) ∉ G.edgeSet := by simp [G]
    have hf : ∀ {a b : Fin 3}, a ≠ b → Sym2.map φ s(a, b) ∈ H.edgeSet := by
      intro a b hab
      change H.Adj (φ a) (φ b)
      exact φ.injective.ne hab
    simp only [cV, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [cE.eval_of_mem_of_mem h01 (hf (by decide)),
      cE.eval_of_notMem_of_mem h02 (hf (by decide)),
      cE.eval_of_mem_of_mem h12 (hf (by decide))]
    simp [cE]
  apply le_antisymm
  · exact (ged_le_inducedEditCost cV cE (Equiv.refl _)).trans_eq (hcost _)
  · exact (le_ged_iff cV cE rfl).mpr (fun φ ↦ le_of_eq (hcost φ).symm)

end Papers.arxiv_2608_04583
