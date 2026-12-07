module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rosenke, Mark Scheibner,
   "Fanciful Figurines flip Free Flood-It -- Polynomial-Time Miniature Painting on Co-gem-free
   Graphs", arXiv:2602.00690 (v1), https://arxiv.org/abs/2602.00690. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Foundations.Combinatorics.SimpleGraph.DominatingSet
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Sort

/-!
# Core Definitions for Miniature Painting and Free Flood-It (`arXiv:2602.00690v1`)

This module defines the graph-theoretic, combinatorial, and algorithmic notions from Sections 2–5
of Rosenke and Scheibner, *"Fanciful Figurines flip Free Flood-It -- Polynomial-Time Miniature
Painting on Co-gem-free Graphs"* (`arXiv:2602.00690v1`), built on Mathlib's `SimpleGraph`,
PaperLib's `SimpleGraph.IsCograph`, and CslibFrontier's `SimpleGraph.IsDominatingSet`,
`Cslib.Complexity.Graph`, and multi-tape Turing-machine complexity encodings.

## Main definitions

* `coGemGraph`, `IsCoGemFree`, `IsInducedP4`, `IsSeparator`: co-gems (`P₄ ⊔ K₁`), co-gem-free
  graphs, induced `P₄` vertex sets, and graph separators (`sec:preliminaries`).
* `Painting`, `totalPainting`, `emptyPainting`, `IsMonochromatic`, `IsPaintingArea`,
  `sameColorGraph`, `colorComponent`, `IsColorComponent`: partial/total paintings and color
  components (`sec:preliminaries`).
* `Stroke`, `applyStroke`, `applyPlan`, `paintingAt`, `IsPaintingPlan`, `IsOptimalPlan`,
  `CanPaintIn`, `CanPaintInLe`, `finalizedSet`, `finalizingIndex`: brush strokes, painting plans,
  and finalizing indices (`sec:preliminaries`).
* `IsRecursiveStroke`, `IsRecursivePlan`, `FloodMove`, `applyFlood`, `applyFloodSeq`,
  `IsConstantPainting`, `IsFloodingSeq`, `CanFloodIn`, `CanFloodInLe`: recursive painting plans
  and Free Flood-It moves (`sec:equivalence`).
* `IsCanonicalPlan`, `IsTwelveCanonical`, `IsMaximalCanonical`, `IsMaximalTwelveCanonical`,
  `planHead`, `planTail`, `finishingIndexQuad`, `finishingIndexOfFinset`: canonical painting plans,
  maximality, and finishing indices (`sec:canonical_paint_plans`, `sec:polynomial_time_algorithm`).
* `PaintingInstance`, `PaintingDecisionInstance`, `EncodedStroke`, `EncodedPlan`,
  `encPaintingInstance`, `encPaintingDecisionInstance`, `encEncodedPlan`, `decodePlan`,
  `MiniaturePaintingLang`, `FreeFloodItLang`: binary-encoded computational instances and languages.
-/

public section

namespace Papers.arxiv_2602_00690

open SimpleGraph

/-! ### Co-gems, induced `P₄`s, and separators -/

section GraphNotions

variable {V W : Type*}

/-- Graph homomorphism between induced subgraphs induced by subset inclusion. -/
private def induceHomOfSubset {G : SimpleGraph V} {A B : Set V} (h : A ⊆ B) :
    G.induce A →g G.induce B where
  toFun x := ⟨x.1, h x.2⟩
  map_rel' h' := h'

/-- The co-gem graph on `Fin 5`: an induced `P₄` on `{0, 1, 2, 3}` together with one isolated
vertex `4` (`main.tex`, Figure 1(c)). -/
@[expose]
def coGemGraph : SimpleGraph (Fin 5) where
  Adj i j := (i.val < 3 ∧ j.val = i.val + 1) ∨ (j.val < 3 ∧ i.val = j.val + 1)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega⟩

/-- Decidable adjacency for `coGemGraph`. -/
instance instDecidableRelCoGemGraphAdj : DecidableRel coGemGraph.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i.val < 3 ∧ j.val = i.val + 1) ∨ (j.val < 3 ∧ i.val = j.val + 1)))

/-- Adjacency characterization of `coGemGraph`. -/
theorem coGemGraph_adj {i j : Fin 5} :
    coGemGraph.Adj i j ↔ (i.val < 3 ∧ j.val = i.val + 1) ∨ (j.val < 3 ∧ i.val = j.val + 1) :=
  Iff.rfl

/-- `coGemGraph` is isomorphic to `pathGraph 4 ⊕g (⊥ : SimpleGraph Unit)`. -/
def coGemGraphIso : coGemGraph ≃g (pathGraph 4) ⊕g (⊥ : SimpleGraph Unit) where
  toFun i := if h : i.val < 4 then .inl ⟨i.val, h⟩ else .inr ()
  invFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr () => 4
  left_inv i := by
    fin_cases i <;> rfl
  right_inv x := by
    rcases x with i | ⟨⟩
    · fin_cases i <;> rfl
    · rfl
  map_rel_iff' {i j} := by
    fin_cases i <;> fin_cases j <;>
      simp [coGemGraph_adj, pathGraph_adj]

/-- A graph `G` is co-gem-free if it admits no induced embedding of `coGemGraph`. -/
def IsCoGemFree (G : SimpleGraph V) : Prop :=
  IsEmpty (coGemGraph ↪g G)

/-- Characterization of `IsCoGemFree` via embeddings of `coGemGraph`. -/
theorem isCoGemFree_iff {G : SimpleGraph V} :
    IsCoGemFree G ↔ IsEmpty (coGemGraph ↪g G) :=
  Iff.rfl

/-- Explicit five-vertex characterization of co-gem-freeness: `G` has no induced `P₄` together
with a fifth vertex non-adjacent to all four vertices of the `P₄`. -/
theorem isCoGemFree_iff_forall_five {G : SimpleGraph V} :
    IsCoGemFree G ↔ ∀ a b c d x : V,
      ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ ¬ G.Adj a c ∧ ¬ G.Adj a d ∧ ¬ G.Adj b d ∧
          x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d ∧
          ¬ G.Adj a x ∧ ¬ G.Adj b x ∧ ¬ G.Adj c x ∧ ¬ G.Adj d x) := by
  constructor
  · intro hG a b c d x ⟨hab, hbc, hcd, hac, had, hbd, hxa, hxb, hxc, hxd, hax, hbx, hcx, hdx⟩
    have hab_ne : a ≠ b := hab.ne
    have hbc_ne : b ≠ c := hbc.ne
    have hcd_ne : c ≠ d := hcd.ne
    have hac_ne : a ≠ c := fun h ↦ had (h ▸ hcd)
    have hbd_ne : b ≠ d := fun h ↦ had (h ▸ hab)
    have had_ne : a ≠ d := fun h ↦ hbd (h ▸ hab.symm)
    let f : Fin 5 → V
      | 0 => a
      | 1 => b
      | 2 => c
      | 3 => d
      | 4 => x
    have hinj : Function.Injective f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp only [f] at hij <;> first
        | rfl
        | exact (hab_ne hij).elim | exact (hab_ne hij.symm).elim
        | exact (hbc_ne hij).elim | exact (hbc_ne hij.symm).elim
        | exact (hcd_ne hij).elim | exact (hcd_ne hij.symm).elim
        | exact (hac_ne hij).elim | exact (hac_ne hij.symm).elim
        | exact (had_ne hij).elim | exact (had_ne hij.symm).elim
        | exact (hbd_ne hij).elim | exact (hbd_ne hij.symm).elim
        | exact (hxa hij).elim | exact (hxa hij.symm).elim
        | exact (hxb hij).elim | exact (hxb hij.symm).elim
        | exact (hxc hij).elim | exact (hxc hij.symm).elim
        | exact (hxd hij).elim | exact (hxd hij.symm).elim
    refine hG.false ⟨⟨f, hinj⟩, ?_⟩
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [f, Function.Embedding.coeFn_mk, coGemGraph_adj] <;>
      first
        | exact iff_of_false (G.loopless.irrefl _) (by decide)
        | exact iff_of_true hab (by decide)
        | exact iff_of_true hab.symm (by decide)
        | exact iff_of_true hbc (by decide)
        | exact iff_of_true hbc.symm (by decide)
        | exact iff_of_true hcd (by decide)
        | exact iff_of_true hcd.symm (by decide)
        | exact iff_of_false hac (by decide)
        | exact iff_of_false (fun h ↦ hac h.symm) (by decide)
        | exact iff_of_false had (by decide)
        | exact iff_of_false (fun h ↦ had h.symm) (by decide)
        | exact iff_of_false hbd (by decide)
        | exact iff_of_false (fun h ↦ hbd h.symm) (by decide)
        | exact iff_of_false hax (by decide)
        | exact iff_of_false (fun h ↦ hax h.symm) (by decide)
        | exact iff_of_false hbx (by decide)
        | exact iff_of_false (fun h ↦ hbx h.symm) (by decide)
        | exact iff_of_false hcx (by decide)
        | exact iff_of_false (fun h ↦ hcx h.symm) (by decide)
        | exact iff_of_false hdx (by decide)
        | exact iff_of_false (fun h ↦ hdx h.symm) (by decide)
  · intro h
    refine ⟨fun e ↦ ?_⟩
    refine h (e 0) (e 1) (e 2) (e 3) (e 4) ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact e.map_rel_iff.mpr (by decide)
    · exact e.map_rel_iff.mpr (by decide)
    · exact e.map_rel_iff.mpr (by decide)
    · exact fun h' ↦ by have := e.map_rel_iff.mp h'; revert this; decide
    · exact fun h' ↦ by have := e.map_rel_iff.mp h'; revert this; decide
    · exact fun h' ↦ by have := e.map_rel_iff.mp h'; revert this; decide
    · exact e.injective.ne (by decide)
    · exact e.injective.ne (by decide)
    · exact e.injective.ne (by decide)
    · exact e.injective.ne (by decide)
    · exact fun h' ↦ by have := e.map_rel_iff.mp h'; revert this; decide
    · exact fun h' ↦ by have := e.map_rel_iff.mp h'; revert this; decide
    · exact fun h' ↦ by have := e.map_rel_iff.mp h'; revert this; decide
    · exact fun h' ↦ by have := e.map_rel_iff.mp h'; revert this; decide

/-- Co-gem-freeness pulls back along induced embeddings. -/
theorem IsCoGemFree.of_embedding {G : SimpleGraph V} {H : SimpleGraph W}
    (hH : IsCoGemFree H) (f : G ↪g H) : IsCoGemFree G :=
  ⟨fun e ↦ hH.false (e.trans f)⟩

/-- Co-gem-freeness is hereditary on induced subgraphs. -/
theorem IsCoGemFree.induce {G : SimpleGraph V} (hG : IsCoGemFree G) (S : Set V) :
    IsCoGemFree (G.induce S) :=
  hG.of_embedding (Embedding.induce S)

/-- Co-gem-freeness is invariant under graph isomorphism. -/
theorem isCoGemFree_congr {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    IsCoGemFree G ↔ IsCoGemFree H :=
  ⟨fun hG ↦ hG.of_embedding e.symm.toEmbedding, fun hH ↦ hH.of_embedding e.toEmbedding⟩

/-- Every cograph (`P₄`-free graph) is co-gem-free. -/
theorem isCoGemFree_of_isCograph {G : SimpleGraph V} (hG : G.IsCograph) : IsCoGemFree G := by
  rw [isCoGemFree_iff_forall_five]
  intro a b c d x h
  exact (SimpleGraph.isCograph_iff_forall_four.mp hG) a b c d
    ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-- A vertex subset `D ⊆ V` induces a `P₄` in `G` if `G[D]` is isomorphic to `pathGraph 4`. -/
def IsInducedP4 (G : SimpleGraph V) (D : Set V) : Prop :=
  Nonempty (pathGraph 4 ≃g G.induce D)

/-- Characterization of `IsInducedP4`. -/
theorem isInducedP4_iff {G : SimpleGraph V} {D : Set V} :
    IsInducedP4 G D ↔ Nonempty (pathGraph 4 ≃g G.induce D) :=
  Iff.rfl

/-- An induced `P₄` subset has cardinality `4` (as `Set.ncard`). -/
theorem IsInducedP4.ncard_eq_four {G : SimpleGraph V} {D : Set V} (hD : IsInducedP4 G D) :
    D.ncard = 4 := by
  obtain ⟨e⟩ := hD
  rw [← Nat.card_coe_set_eq, Nat.card_eq_of_bijective e.symm.toEquiv e.symm.toEquiv.bijective,
    Nat.card_fin]

/-- An induced `P₄` subset is finite. -/
theorem IsInducedP4.finite {G : SimpleGraph V} {D : Set V} (hD : IsInducedP4 G D) : D.Finite := by
  obtain ⟨e⟩ := hD
  exact Set.finite_coe_iff.mp (Finite.of_equiv (Fin 4) e.toEquiv)

/-- An induced `P₄` subset is nonempty and connected in `G`. -/
theorem IsInducedP4.connected {G : SimpleGraph V} {D : Set V} (hD : IsInducedP4 G D) :
    (G.induce D).Connected := by
  obtain ⟨e⟩ := hD
  exact e.connected_iff.mp (SimpleGraph.connected_pathGraph_add_one 3)

/-- A graph `G` is not a cograph iff it contains a vertex subset inducing a `P₄`. -/
theorem not_isCograph_iff_exists_isInducedP4 {G : SimpleGraph V} :
    ¬ G.IsCograph ↔ ∃ D : Set V, IsInducedP4 G D := by
  rw [SimpleGraph.not_isCograph_iff]
  constructor
  · rintro ⟨e⟩
    exact ⟨Set.range e, ⟨e.isoInduceRange⟩⟩
  · rintro ⟨D, ⟨e⟩⟩
    exact ⟨e.toEmbedding.trans (Embedding.induce D)⟩

/-- A vertex set `S ⊆ V` is a separator of `G` when `G - S` (`G.induce Sᶜ`) is disconnected,
i.e. contains two vertices in distinct connected components (`main.tex`, `sec:preliminaries`). -/
def IsSeparator (G : SimpleGraph V) (S : Set V) : Prop :=
  ¬ (G.induce Sᶜ).Preconnected

/-- Characterization of `IsSeparator` as non-preconnectedness of `G - S`. -/
theorem isSeparator_iff_not_preconnected {G : SimpleGraph V} {S : Set V} :
    IsSeparator G S ↔ ¬ (G.induce Sᶜ).Preconnected :=
  Iff.rfl

/-- Explicit characterization of `IsSeparator`: there exist two vertices outside `S` not
reachable from each other in `G - S`. -/
theorem isSeparator_iff {G : SimpleGraph V} {S : Set V} :
    IsSeparator G S ↔
      ∃ (u v : V) (hu : u ∉ S) (hv : v ∉ S),
        ¬ (G.induce Sᶜ).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  simp only [IsSeparator, SimpleGraph.Preconnected, not_forall, Subtype.exists, Set.mem_compl_iff]
  exact ⟨fun ⟨u, hu, v, hv, h⟩ ↦ ⟨u, v, hu, hv, h⟩, fun ⟨u, v, hu, hv, h⟩ ↦ ⟨u, hu, v, hv, h⟩⟩

end GraphNotions

/-! ### Paintings, painting areas, and color components -/

section Paintings

variable {V C : Type*}

/-- A (possibly partial) painting of a graph on vertex set `V` with color set `C`
(`main.tex`, `sec:preliminaries`). Unpainted vertices map to `none`. -/
abbrev Painting (V C : Type*) := V → Option C

/-- The total painting determined by a template `t : V → C`. -/
@[expose]
def totalPainting (t : V → C) : Painting V C :=
  fun v ↦ some (t v)

/-- The initial unpainted painting leaving every vertex undefined. -/
@[expose]
def emptyPainting : Painting V C :=
  fun _ ↦ none

@[simp]
theorem totalPainting_apply (t : V → C) (v : V) : totalPainting t v = some (t v) :=
  rfl

@[simp]
theorem emptyPainting_apply (v : V) : (emptyPainting (V := V) (C := C)) v = none :=
  rfl

/-- A vertex subset `A ⊆ V` is monochromatic in a painting `p` if all vertices in `A` share the
same `Option C` value (including all being undefined; `main.tex`, `sec:preliminaries`). -/
def IsMonochromatic (p : Painting V C) (A : Set V) : Prop :=
  ∀ ⦃u v : V⦄, u ∈ A → v ∈ A → p u = p v

/-- Characterization of `IsMonochromatic`. -/
theorem isMonochromatic_iff {p : Painting V C} {A : Set V} :
    IsMonochromatic p A ↔ ∀ ⦃u v : V⦄, u ∈ A → v ∈ A → p u = p v :=
  Iff.rfl

/-- Monotonicity of `IsMonochromatic` under subsets. -/
theorem IsMonochromatic.mono {p : Painting V C} {A B : Set V}
    (h : IsMonochromatic p B) (hAB : A ⊆ B) : IsMonochromatic p A :=
  fun _ _ hu hv ↦ h (hAB hu) (hAB hv)

/-- Every subset is monochromatic under `emptyPainting`. -/
theorem isMonochromatic_emptyPainting (A : Set V) :
    IsMonochromatic (emptyPainting (V := V) (C := C)) A :=
  fun _ _ _ _ ↦ rfl

/-- A painting area of `G` is a nonempty connected vertex subset `A ⊆ V` (`G[A]` connected). -/
def IsPaintingArea (G : SimpleGraph V) (A : Set V) : Prop :=
  (G.induce A).Connected

/-- Characterization of `IsPaintingArea` as connectedness of `G.induce A`. -/
theorem isPaintingArea_iff_connected {G : SimpleGraph V} {A : Set V} :
    IsPaintingArea G A ↔ (G.induce A).Connected :=
  Iff.rfl

/-- Projection from `IsPaintingArea` to `(G.induce A).Connected`. -/
theorem IsPaintingArea.connected {G : SimpleGraph V} {A : Set V} (h : IsPaintingArea G A) :
    (G.induce A).Connected :=
  h

/-- Projection from `IsPaintingArea` to `A.Nonempty`. -/
theorem IsPaintingArea.nonempty {G : SimpleGraph V} {A : Set V} (h : IsPaintingArea G A) :
    A.Nonempty :=
  Set.nonempty_coe_sort.mp (SimpleGraph.Connected.nonempty h)

/-- Projection from `IsPaintingArea` to `(G.induce A).Preconnected`. -/
theorem IsPaintingArea.preconnected {G : SimpleGraph V} {A : Set V} (h : IsPaintingArea G A) :
    (G.induce A).Preconnected :=
  SimpleGraph.Connected.preconnected h

/-- An induced `P₄` subset is a painting area. -/
theorem IsInducedP4.isPaintingArea {G : SimpleGraph V} {D : Set V} (hD : IsInducedP4 G D) :
    IsPaintingArea G D :=
  hD.connected

/-- Characterization of `IsPaintingArea` as nonempty and preconnected induced subgraph. -/
theorem isPaintingArea_iff {G : SimpleGraph V} {A : Set V} :
    IsPaintingArea G A ↔ A.Nonempty ∧ (G.induce A).Preconnected := by
  constructor
  · intro h
    exact ⟨h.nonempty, h.preconnected⟩
  · rintro ⟨hne, hpre⟩
    have : Nonempty A := Set.nonempty_coe_sort.mpr hne
    exact ⟨hpre⟩

/-- Every singleton `{v}` is a painting area. -/
theorem isPaintingArea_singleton (G : SimpleGraph V) (v : V) : IsPaintingArea G {v} := by
  rw [isPaintingArea_iff]
  refine ⟨Set.singleton_nonempty v, fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
  simp only [Set.mem_singleton_iff] at hx hy
  subst hx; subst hy; exact Reachable.rfl

/-- `Set.univ` is a painting area whenever `G` is connected. -/
theorem isPaintingArea_univ {G : SimpleGraph V} (hG : G.Connected) :
    IsPaintingArea G Set.univ := by
  rw [isPaintingArea_iff]
  refine ⟨⟨hG.nonempty.some, Set.mem_univ _⟩, fun ⟨u, _⟩ ⟨v, _⟩ ↦ ?_⟩
  obtain ⟨w⟩ := hG.preconnected u v
  exact ⟨w.induce Set.univ (fun _ _ ↦ Set.mem_univ _)⟩

/-- The union of two intersecting painting areas is a painting area. -/
theorem IsPaintingArea.union {G : SimpleGraph V} {A B : Set V}
    (hA : IsPaintingArea G A) (hB : IsPaintingArea G B) (hAB : (A ∩ B).Nonempty) :
    IsPaintingArea G (A ∪ B) := by
  obtain ⟨z, hzA, hzB⟩ := hAB
  rw [isPaintingArea_iff]
  refine ⟨⟨z, Or.inl hzA⟩, fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  have hreach_z : ∀ (x : V) (hx : x ∈ A ∪ B),
      (G.induce (A ∪ B)).Reachable ⟨x, hx⟩ ⟨z, Or.inl hzA⟩ := by
    intro x hx
    rcases hx with hxA | hxB
    · obtain ⟨p⟩ := hA.preconnected ⟨x, hxA⟩ ⟨z, hzA⟩
      exact ⟨p.map (induceHomOfSubset Set.subset_union_left)⟩
    · obtain ⟨p⟩ := hB.preconnected ⟨x, hxB⟩ ⟨z, hzB⟩
      exact ⟨p.map (induceHomOfSubset Set.subset_union_right)⟩
  exact (hreach_z u hu).trans (hreach_z v hv).symm

/-- Adding a vertex adjacent to some element of a painting area preserves being a painting area. -/
theorem IsPaintingArea.insert_of_adj {G : SimpleGraph V} {A : Set V} {v u : V}
    (hA : IsPaintingArea G A) (hu : u ∈ A) (hadj : G.Adj u v) :
    IsPaintingArea G (insert v A) := by
  rw [isPaintingArea_iff]
  refine ⟨Set.insert_nonempty v A, fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
  have hreach_u : ∀ (w : V) (hw : w ∈ insert v A),
      (G.induce (insert v A)).Reachable ⟨w, hw⟩ ⟨u, Set.mem_insert_of_mem v hu⟩ := by
    intro w hw
    rcases Set.mem_insert_iff.mp hw with rfl | hwA
    · exact Adj.reachable hadj.symm
    · obtain ⟨p⟩ := hA.preconnected ⟨w, hwA⟩ ⟨u, hu⟩
      exact ⟨p.map (induceHomOfSubset (Set.subset_insert v A))⟩
  exact (hreach_u x hx).trans (hreach_u y hy).symm

/-- Any superset of a connected dominating set is a painting area (`main.tex`, lines 407–409). -/
theorem isPaintingArea_of_superset_dominating {G : SimpleGraph V} {D A : Set V}
    (hD : IsPaintingArea G D) (hdom : G.IsDominatingSet D) (hDA : D ⊆ A) :
    IsPaintingArea G A := by
  obtain ⟨d₀, hd₀⟩ := (isPaintingArea_iff.mp hD).1
  rw [isPaintingArea_iff]
  refine ⟨⟨d₀, hDA hd₀⟩, fun ⟨u, hu⟩ ⟨v, hv⟩ ↦ ?_⟩
  have hreach_d₀ : ∀ (x : V) (hx : x ∈ A), (G.induce A).Reachable ⟨x, hx⟩ ⟨d₀, hDA hd₀⟩ := by
    intro x hx
    rcases (SimpleGraph.isDominatingSet_iff.mp hdom) x with hxD | ⟨d, hdD, hxd⟩
    · obtain ⟨p⟩ := hD.preconnected ⟨x, hxD⟩ ⟨d₀, hd₀⟩
      exact ⟨p.map (induceHomOfSubset hDA)⟩
    · obtain ⟨p⟩ := hD.preconnected ⟨d, hdD⟩ ⟨d₀, hd₀⟩
      exact (Adj.reachable (show (G.induce A).Adj ⟨x, hx⟩ ⟨d, hDA hdD⟩ from hxd)).trans
        ⟨p.map (induceHomOfSubset hDA)⟩
  exact (hreach_d₀ u hu).trans (hreach_d₀ v hv).symm

/-- The subgraph of `G` keeping only edges between identically painted vertices. -/
@[expose]
def sameColorGraph (G : SimpleGraph V) (p : Painting V C) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ p u = p v
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h.1⟩

/-- Every walk in `sameColorGraph G p` has constant painting value. -/
theorem sameColorGraph_eq_of_reachable {G : SimpleGraph V} {p : Painting V C} {u v : V}
    (h : (sameColorGraph G p).Reachable u v) : p u = p v := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => rfl
  | cons hadj _ ih => exact hadj.2.trans ih

/-- The color component of a vertex `v` in `G` with respect to painting `p`. -/
def colorComponent (G : SimpleGraph V) (p : Painting V C) (v : V) : Set V :=
  {w : V | (sameColorGraph G p).Reachable v w}

/-- Membership in `colorComponent`. -/
theorem mem_colorComponent_iff {G : SimpleGraph V} {p : Painting V C} {v w : V} :
    w ∈ colorComponent G p v ↔ (sameColorGraph G p).Reachable v w :=
  Iff.rfl

/-- Every vertex belongs to its own color component. -/
theorem self_mem_colorComponent (G : SimpleGraph V) (p : Painting V C) (v : V) :
    v ∈ colorComponent G p v :=
  Reachable.rfl

/-- Two vertices in the same color component have the same color under `p`. -/
theorem painting_eq_of_mem_colorComponent {G : SimpleGraph V} {p : Painting V C} {v w : V}
    (hw : w ∈ colorComponent G p v) : p w = p v :=
  (sameColorGraph_eq_of_reachable hw).symm

/-- Every `colorComponent` is monochromatic. -/
theorem isMonochromatic_colorComponent (G : SimpleGraph V) (p : Painting V C) (v : V) :
    IsMonochromatic p (colorComponent G p v) :=
  fun _ _ hu hw ↦
    (painting_eq_of_mem_colorComponent hu).trans (painting_eq_of_mem_colorComponent hw).symm

/-- Every `colorComponent` is a painting area (nonempty and connected in `G`). -/
theorem isPaintingArea_colorComponent (G : SimpleGraph V) (p : Painting V C) (v : V) :
    IsPaintingArea G (colorComponent G p v) := by
  rw [isPaintingArea_iff]
  refine ⟨⟨v, self_mem_colorComponent G p v⟩, fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩
  have hlift : ∀ {a b : V} (r : (sameColorGraph G p).Walk a b) (ha : a ∈ colorComponent G p v),
      (G.induce (colorComponent G p v)).Reachable ⟨a, ha⟩ ⟨b, ha.trans ⟨r⟩⟩ := by
    intro a b r
    induction r with
    | nil => intro _; exact Reachable.rfl
    | @cons x₁ x₂ x₃ h₁₂ r' ihr =>
      intro hx₁
      have hx₂ : x₂ ∈ colorComponent G p v := hx₁.trans h₁₂.reachable
      exact (Adj.reachable (show (G.induce (colorComponent G p v)).Adj ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
        from h₁₂.1)).trans (ihr hx₂)
  obtain ⟨qx⟩ := hx
  obtain ⟨qy⟩ := hy
  exact (hlift qx (self_mem_colorComponent G p v)).symm.trans
    (hlift qy (self_mem_colorComponent G p v))

/-- If `w ∈ colorComponent G p v`, then `colorComponent G p w = colorComponent G p v`. -/
theorem colorComponent_eq_of_mem {G : SimpleGraph V} {p : Painting V C} {v w : V}
    (hw : w ∈ colorComponent G p v) : colorComponent G p w = colorComponent G p v := by
  ext z
  exact ⟨fun hz ↦ hw.trans hz, fun hz ↦ hw.symm.trans hz⟩

/-- Any monochromatic painting area containing `v` is contained in `colorComponent G p v`. -/
theorem subset_colorComponent_of_isPaintingArea {G : SimpleGraph V} {p : Painting V C}
    {A : Set V} {v : V} (hA : IsPaintingArea G A) (hmono : IsMonochromatic p A) (hv : v ∈ A) :
    A ⊆ colorComponent G p v := by
  intro w hw
  obtain ⟨q⟩ := hA.preconnected ⟨v, hv⟩ ⟨w, hw⟩
  have hlift : ∀ {x y : A} (r : (G.induce A).Walk x y),
      (sameColorGraph G p).Reachable x.1 y.1 := by
    intro x y r
    induction r with
    | nil => exact Reachable.rfl
    | @cons x₁ x₂ x₃ h₁₂ _ ih =>
      exact (Adj.reachable (show (sameColorGraph G p).Adj x₁.1 x₂.1 from
        ⟨h₁₂, hmono x₁.2 x₂.2⟩)).trans ih
  exact hlift q

/-- A vertex subset `A ⊆ V` is a color component of `(G, p)` if it is a maximal monochromatic
painting area (`main.tex`, `sec:preliminaries`). -/
def IsColorComponent (G : SimpleGraph V) (p : Painting V C) (A : Set V) : Prop :=
  IsPaintingArea G A ∧ IsMonochromatic p A ∧
    ∀ B : Set V, A ⊆ B → IsPaintingArea G B → IsMonochromatic p B → B = A

/-- `A` is a color component of `(G, p)` iff `A = colorComponent G p v` for some `v`. -/
theorem isColorComponent_iff_exists_colorComponent {G : SimpleGraph V} {p : Painting V C}
    {A : Set V} : IsColorComponent G p A ↔ ∃ v : V, A = colorComponent G p v := by
  constructor
  · rintro ⟨hA, hmono, hmax⟩
    obtain ⟨v, hv⟩ := (isPaintingArea_iff.mp hA).1
    refine ⟨v, (hmax (colorComponent G p v)
      (subset_colorComponent_of_isPaintingArea hA hmono hv)
      (isPaintingArea_colorComponent G p v)
      (isMonochromatic_colorComponent G p v)).symm⟩
  · rintro ⟨v, rfl⟩
    refine ⟨isPaintingArea_colorComponent G p v, isMonochromatic_colorComponent G p v,
      fun B hsub hB hmono ↦ Set.Subset.antisymm
        (subset_colorComponent_of_isPaintingArea hB hmono (hsub (self_mem_colorComponent G p v)))
        hsub⟩

/-- No vertex outside a color component adjacent to it can share its color. -/
theorem ne_painting_of_adj_of_isColorComponent {G : SimpleGraph V} {p : Painting V C}
    {A : Set V} (hA : IsColorComponent G p A) {u w : V} (hu : u ∈ A) (hw : w ∉ A)
    (hadj : G.Adj u w) : p u ≠ p w := by
  intro heq
  obtain ⟨v, rfl⟩ := isColorComponent_iff_exists_colorComponent.mp hA
  exact hw (hu.trans (Adj.reachable (show (sameColorGraph G p).Adj u w from ⟨hadj, heq⟩)))

end Paintings

/-! ### Brush strokes, painting plans, and finalizing indices -/

section PaintingPlans

variable {V C : Type*}

/-- A brush stroke `(area, color)` painting a vertex subset with a color (`main.tex`, line 290). -/
@[ext]
structure Stroke (V C : Type*) where
  /-- The vertex subset painted by the stroke. -/
  area : Set V
  /-- The color applied by the stroke. -/
  color : C

/-- Applying a stroke `σ` to a painting `p` overwrites vertices in `σ.area` with `some σ.color`
and leaves all other vertices unchanged (`main.tex`, line 291). -/
noncomputable def applyStroke (σ : Stroke V C) (p : Painting V C) : Painting V C := by
  classical exact fun v ↦ if v ∈ σ.area then some σ.color else p v

/-- Evaluation of `applyStroke` on a vertex inside `σ.area`. -/
theorem applyStroke_of_mem {σ : Stroke V C} {p : Painting V C} {v : V} (hv : v ∈ σ.area) :
    applyStroke σ p v = some σ.color := by
  classical simp [applyStroke, hv]

/-- Evaluation of `applyStroke` on a vertex outside `σ.area`. -/
theorem applyStroke_of_notMem {σ : Stroke V C} {p : Painting V C} {v : V} (hv : v ∉ σ.area) :
    applyStroke σ p v = p v := by
  classical simp [applyStroke, hv]

/-- Applying a sequence of strokes sequentially from left to right. -/
noncomputable def applyPlan (P : List (Stroke V C)) (p : Painting V C) : Painting V C :=
  P.foldl (fun q σ ↦ applyStroke σ q) p

@[simp]
theorem applyPlan_nil (p : Painting V C) : applyPlan ([] : List (Stroke V C)) p = p := by
  rfl

@[simp]
theorem applyPlan_cons (σ : Stroke V C) (P : List (Stroke V C)) (p : Painting V C) :
    applyPlan (σ :: P) p = applyPlan P (applyStroke σ p) := by
  rfl

theorem applyPlan_append (P Q : List (Stroke V C)) (p : Painting V C) :
    applyPlan (P ++ Q) p = applyPlan Q (applyPlan P p) := by
  exact List.foldl_append

/-- The intermediate painting `pᵢ` after the first `i` strokes of `P` (`main.tex`, line 293). -/
noncomputable def paintingAt (P : List (Stroke V C)) (i : ℕ) : Painting V C :=
  applyPlan (P.take i) emptyPainting

theorem paintingAt_eq_applyPlan_take (P : List (Stroke V C)) (i : ℕ) :
    paintingAt P i = applyPlan (P.take i) emptyPainting := by
  rfl

@[simp]
theorem paintingAt_zero (P : List (Stroke V C)) : paintingAt P 0 = emptyPainting := by
  rfl

theorem paintingAt_succ {P : List (Stroke V C)} {i : ℕ} (hi : i < P.length) :
    paintingAt P (i + 1) = applyStroke P[i] (paintingAt P i) := by
  simp only [paintingAt, List.take_succ_eq_append_getElem hi, applyPlan_append, applyPlan_cons,
    applyPlan_nil]

theorem paintingAt_length (P : List (Stroke V C)) :
    paintingAt P P.length = applyPlan P emptyPainting := by
  simp only [paintingAt, List.take_length]

/-- Pointwise evaluation of `applyPlan` when no stroke in `P` covers `v`. -/
theorem applyPlan_eq_of_forall_notMem {P : List (Stroke V C)} {p : Painting V C} {v : V}
    (h : ∀ σ ∈ P, v ∉ σ.area) : applyPlan P p v = p v := by
  induction P generalizing p with
  | nil => rfl
  | cons σ Q ih =>
    rw [applyPlan_cons, ih (fun τ hτ ↦ h τ (List.mem_cons_of_mem σ hτ)),
      applyStroke_of_notMem (h σ List.mem_cons_self)]

/-- Pointwise evaluation of `applyPlan` determined by the last stroke covering `v`. -/
theorem applyPlan_eq_some_of_last {P : List (Stroke V C)} {p : Painting V C} {v : V}
    {i : ℕ} (hi : i < P.length) (hmem : v ∈ P[i].area)
    (hlast : ∀ j (hj : j < P.length), i < j → v ∉ P[j].area) :
    applyPlan P p v = some P[i].color := by
  have hsplit : P = P.take i ++ [P[i]] ++ P.drop (i + 1) := by
    rw [List.append_assoc, List.singleton_append, List.getElem_cons_drop, List.take_append_drop]
  conv_lhs => rw [hsplit]
  rw [applyPlan_append, applyPlan_append, applyPlan_cons, applyPlan_nil,
    applyPlan_eq_of_forall_notMem, applyStroke_of_mem hmem]
  intro σ hσ
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hσ
  rw [List.length_drop] at hk
  rw [List.getElem_drop]
  exact hlast (i + 1 + k) (by omega) (by omega)

/-- If `applyPlan P emptyPainting v = some c`, then some stroke of `P` covers `v`, and the last
such stroke has color `c`. -/
theorem exists_last_stroke_of_applyPlan_eq_some {P : List (Stroke V C)} {v : V} {c : C}
    (h : applyPlan P emptyPainting v = some c) :
    ∃ (i : ℕ) (hi : i < P.length),
      v ∈ P[i].area ∧ (∀ j (hj : j < P.length), i < j → v ∉ P[j].area) ∧ P[i].color = c := by
  induction P using List.reverseRecOn with
  | nil => simp [applyPlan_nil, emptyPainting] at h
  | append_singleton Q σ ih =>
    rw [applyPlan_append, applyPlan_cons, applyPlan_nil] at h
    by_cases hv : v ∈ σ.area
    · rw [applyStroke_of_mem hv] at h
      have hc : σ.color = c := Option.some.inj h
      refine ⟨Q.length, by simp, by simp [hv], ?_, by simp [hc]⟩
      intro j hj hlt
      rw [List.length_append, List.length_singleton] at hj
      omega
    · rw [applyStroke_of_notMem hv] at h
      obtain ⟨i, hi, hmem, hlast, hcol⟩ := ih h
      refine ⟨i, by rw [List.length_append]; omega, ?_, ?_, ?_⟩
      · rwa [List.getElem_append_left hi]
      · intro j hj hlt
        rw [List.length_append, List.length_singleton] at hj
        by_cases hjQ : j < Q.length
        · rw [List.getElem_append_left hjQ]
          exact hlast j hjQ hlt
        · have hj_eq : j = Q.length := by omega
          subst hj_eq
          simpa using hv
      · rwa [List.getElem_append_left hi]

/-- A painting plan for template `t` on `G` is a nonempty list of valid painting-area strokes
whose sequential application to `emptyPainting` yields `totalPainting t` (`main.tex`, line 293). -/
def IsPaintingPlan (G : SimpleGraph V) (t : V → C) (P : List (Stroke V C)) : Prop :=
  P ≠ [] ∧ (∀ σ ∈ P, IsPaintingArea G σ.area) ∧ applyPlan P emptyPainting = totalPainting t

/-- Characterization of `IsPaintingPlan`. -/
theorem isPaintingPlan_iff {G : SimpleGraph V} {t : V → C} {P : List (Stroke V C)} :
    IsPaintingPlan G t P ↔
      P ≠ [] ∧ (∀ σ ∈ P, IsPaintingArea G σ.area) ∧ applyPlan P emptyPainting = totalPainting t :=
  Iff.rfl

/-- A valid painting plan is nonempty. -/
theorem IsPaintingPlan.ne_nil {G : SimpleGraph V} {t : V → C} {P : List (Stroke V C)}
    (h : IsPaintingPlan G t P) : P ≠ [] :=
  h.1

/-- Every stroke area in a valid painting plan is a painting area. -/
theorem IsPaintingPlan.area_isPaintingArea {G : SimpleGraph V} {t : V → C} {P : List (Stroke V C)}
    (h : IsPaintingPlan G t P) {σ : Stroke V C} (hσ : σ ∈ P) : IsPaintingArea G σ.area :=
  h.2.1 σ hσ

/-- Applying a valid painting plan to `emptyPainting` yields `totalPainting t`. -/
theorem IsPaintingPlan.applyPlan_eq {G : SimpleGraph V} {t : V → C} {P : List (Stroke V C)}
    (h : IsPaintingPlan G t P) : applyPlan P emptyPainting = totalPainting t :=
  h.2.2

/-- An optimal painting plan has minimum stroke count among all painting plans for `(G, t)`. -/
def IsOptimalPlan (G : SimpleGraph V) (t : V → C) (P : List (Stroke V C)) : Prop :=
  IsPaintingPlan G t P ∧ ∀ Q : List (Stroke V C), IsPaintingPlan G t Q → P.length ≤ Q.length

/-- Characterization of `IsOptimalPlan`. -/
theorem isOptimalPlan_iff {G : SimpleGraph V} {t : V → C} {P : List (Stroke V C)} :
    IsOptimalPlan G t P ↔
      IsPaintingPlan G t P ∧ ∀ Q : List (Stroke V C), IsPaintingPlan G t Q → P.length ≤ Q.length :=
  Iff.rfl

/-- An optimal painting plan is a valid painting plan. -/
theorem IsOptimalPlan.isPaintingPlan {G : SimpleGraph V} {t : V → C} {P : List (Stroke V C)}
    (h : IsOptimalPlan G t P) : IsPaintingPlan G t P :=
  h.1

/-- An optimal painting plan has length at most any other painting plan. -/
theorem IsOptimalPlan.length_le {G : SimpleGraph V} {t : V → C} {P : List (Stroke V C)}
    (h : IsOptimalPlan G t P) {Q : List (Stroke V C)} (hQ : IsPaintingPlan G t Q) :
    P.length ≤ Q.length :=
  h.2 Q hQ

/-- `G` can be painted with template `t` in exactly `s` strokes. -/
def CanPaintIn (G : SimpleGraph V) (t : V → C) (s : ℕ) : Prop :=
  ∃ P : List (Stroke V C), IsPaintingPlan G t P ∧ P.length = s

/-- Characterization of `CanPaintIn`. -/
theorem canPaintIn_iff {G : SimpleGraph V} {t : V → C} {s : ℕ} :
    CanPaintIn G t s ↔ ∃ P : List (Stroke V C), IsPaintingPlan G t P ∧ P.length = s :=
  Iff.rfl

/-- `G` can be painted with template `t` in at most `k` strokes (decision problem
`k-Miniature Painting`, `main.tex`, line 298). -/
def CanPaintInLe (G : SimpleGraph V) (t : V → C) (k : ℕ) : Prop :=
  ∃ P : List (Stroke V C), IsPaintingPlan G t P ∧ P.length ≤ k

/-- Characterization of `CanPaintInLe`. -/
theorem canPaintInLe_iff {G : SimpleGraph V} {t : V → C} {k : ℕ} :
    CanPaintInLe G t k ↔ ∃ P : List (Stroke V C), IsPaintingPlan G t P ∧ P.length ≤ k :=
  Iff.rfl

/-- The set `F_P(i)` of vertices finalized by stroke `i` (0-indexed) of `P`
(`main.tex`, line 306). -/
def finalizedSet (P : List (Stroke V C)) (i : ℕ) : Set V :=
  {v : V | ∃ hi : i < P.length, v ∈ P[i].area ∧ ∀ j (hj : j < P.length), i < j → v ∉ P[j].area}

/-- Membership characterization of `finalizedSet`. -/
theorem mem_finalizedSet_iff {P : List (Stroke V C)} {i : ℕ} {v : V} :
    v ∈ finalizedSet P i ↔
      ∃ hi : i < P.length, v ∈ P[i].area ∧ ∀ j (hj : j < P.length), i < j → v ∉ P[j].area :=
  Iff.rfl

/-- Finalized sets at distinct indices are pairwise disjoint. -/
theorem disjoint_finalizedSet {P : List (Stroke V C)} {i j : ℕ} (hij : i ≠ j) :
    Disjoint (finalizedSet P i) (finalizedSet P j) := by
  rw [Set.disjoint_left]
  rintro v ⟨hi, hvi, hlast_i⟩ ⟨hj, hvj, hlast_j⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hlast_i j hj hlt hvj
  · exact hlast_j i hi hgt hvi

/-- Every vertex in `finalizedSet P i` lies in `P[i].area`. -/
theorem finalizedSet_subset_area {P : List (Stroke V C)} {i : ℕ} (hi : i < P.length) :
    finalizedSet P i ⊆ P[i].area :=
  fun _ ⟨_, hmem, _⟩ ↦ hmem

/-- The 0-indexed finalizing index `f_P(v)` of vertex `v` in plan `P`: the maximum index `i`
with `v ∈ P[i].area` (or `0` if `v` is never painted; `main.tex`, line 304). -/
noncomputable def finalizingIndex (P : List (Stroke V C)) (v : V) : ℕ := by
  classical
  let S := (Finset.range P.length).filter (fun i ↦ ∃ hi : i < P.length, v ∈ P[i].area)
  exact if h : S.Nonempty then S.max' h else 0

/-- Characterization of `finalizingIndex` on any vertex covered by `P`. -/
theorem finalizingIndex_spec {P : List (Stroke V C)} {v : V} {i : ℕ}
    (hi : i < P.length) (hmem : v ∈ P[i].area)
    (hlast : ∀ j (hj : j < P.length), i < j → v ∉ P[j].area) :
    finalizingIndex P v = i := by
  classical
  let S := (Finset.range P.length).filter (fun k ↦ ∃ hk : k < P.length, v ∈ P[k].area)
  have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hi, hmem⟩
  have hne : S.Nonempty := ⟨i, hiS⟩
  have hmax : S.max' hne = i := by
    refine le_antisymm ?_ (Finset.le_max' S i hiS)
    rw [Finset.max'_le_iff]
    intro k hk
    obtain ⟨_, hk_lt, hvk⟩ := Finset.mem_filter.mp hk
    by_contra hgt
    exact hlast k hk_lt (by omega) hvk
  simp [finalizingIndex, S, hne, hmax]

/-- For a valid painting plan `P` for `t`, every vertex `v` has `finalizingIndex P v < P.length`,
is finalized at that index, and receives color `t v` there. -/
theorem mem_finalizedSet_finalizingIndex {G : SimpleGraph V} {t : V → C} {P : List (Stroke V C)}
    (hP : IsPaintingPlan G t P) (v : V) :
    v ∈ finalizedSet P (finalizingIndex P v) ∧
      ∃ hi : finalizingIndex P v < P.length, P[finalizingIndex P v].color = t v := by
  have hv : applyPlan P emptyPainting v = some (t v) := congrFun hP.2.2 v
  obtain ⟨i, hi, hmem, hlast, hcol⟩ := exists_last_stroke_of_applyPlan_eq_some hv
  have hf : finalizingIndex P v = i := finalizingIndex_spec hi hmem hlast
  rw [hf]
  exact ⟨⟨hi, hmem, hlast⟩, hi, hcol⟩

/-- `v ∈ finalizedSet P i` iff `finalizingIndex P v = i` (for a valid painting plan `P`). -/
theorem mem_finalizedSet_iff_finalizingIndex_eq {G : SimpleGraph V} {t : V → C}
    {P : List (Stroke V C)} (hP : IsPaintingPlan G t P) {v : V} {i : ℕ} :
    v ∈ finalizedSet P i ↔ finalizingIndex P v = i := by
  constructor
  · rintro ⟨hi, hmem, hlast⟩
    exact finalizingIndex_spec hi hmem hlast
  · rintro rfl
    exact (mem_finalizedSet_finalizingIndex hP v).1

/-- In an optimal painting plan, every stroke finalizes at least one vertex. -/
theorem finalizedSet_nonempty_of_isOptimalPlan {G : SimpleGraph V} {t : V → C}
    {P : List (Stroke V C)} (hopt : IsOptimalPlan G t P) {i : ℕ} (hi : i < P.length) :
    (finalizedSet P i).Nonempty := by
  by_contra hempty
  rw [Set.not_nonempty_iff_eq_empty] at hempty
  let Q := P.eraseIdx i
  have hQlen : Q.length = P.length - 1 := List.length_eraseIdx_of_lt hi
  have hQne : Q ≠ [] := by
    intro hnil
    have hlen1 : P.length = 1 := by
      have : Q.length = 0 := by simp [hnil]
      omega
    have hv_exists : ∀ v : V, False := by
      intro v
      have hv := (mem_finalizedSet_finalizingIndex hopt.1 v).1
      have hfi : finalizingIndex P v < P.length := hv.1
      have hfi0 : finalizingIndex P v = i := by omega
      rw [hfi0, hempty] at hv
      exact hv
    obtain ⟨v, _⟩ := (isPaintingArea_iff.mp (hopt.1.2.1 P[0] (List.getElem_mem (by omega)))).1
    exact hv_exists v
  have hQareas : ∀ σ ∈ Q, IsPaintingArea G σ.area :=
    fun σ hσ ↦ hopt.1.2.1 σ (List.mem_of_mem_eraseIdx hσ)
  have hQpaint : applyPlan Q emptyPainting = totalPainting t := by
    funext v
    obtain ⟨⟨hj, hvj, hlast_j⟩, _, hcol_j⟩ := mem_finalizedSet_finalizingIndex hopt.1 v
    set j := finalizingIndex P v
    have hji : j ≠ i := by
      intro heq
      have hmemi : v ∈ finalizedSet P i := heq ▸ ⟨hj, hvj, hlast_j⟩
      rw [hempty] at hmemi
      exact hmemi
    rw [totalPainting_apply]
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · refine (applyPlan_eq_some_of_last (i := j) (by rw [hQlen]; omega) ?_ ?_).trans ?_
      · simpa only [Q, List.getElem_eraseIdx, hlt, dite_true] using hvj
      · intro k hk hjk
        have hkP : k < P.length - 1 := hQlen ▸ hk
        by_cases hki : k < i
        · simpa only [Q, List.getElem_eraseIdx, hki, dite_true] using hlast_j k (by omega) hjk
        · simpa only [Q, List.getElem_eraseIdx, hki, dite_false] using
            hlast_j (k + 1) (by omega) (by omega)
      · simpa only [Q, List.getElem_eraseIdx, hlt, dite_true] using congrArg some hcol_j
    · have hj_not_lt : ¬ j - 1 < i := by omega
      refine (applyPlan_eq_some_of_last (i := j - 1) (by rw [hQlen]; omega) ?_ ?_).trans ?_
      · simp only [Q, List.getElem_eraseIdx, hj_not_lt, dite_false,
          Nat.sub_add_cancel (by omega : 1 ≤ j)]
        exact hvj
      · intro k hk hjk
        have hkP : k < P.length - 1 := hQlen ▸ hk
        have hk_not_lt : ¬ k < i := by omega
        simpa only [Q, List.getElem_eraseIdx, hk_not_lt, dite_false] using
          hlast_j (k + 1) (by omega) (by omega)
      · simp only [Q, List.getElem_eraseIdx, hj_not_lt, dite_false,
          Nat.sub_add_cancel (by omega : 1 ≤ j)]
        exact congrArg some hcol_j
  have hle := hopt.2 Q ⟨hQne, hQareas, hQpaint⟩
  omega

/-- Every color used in `t` must appear as the color of at least one stroke in any painting plan. -/
theorem color_mem_of_isPaintingPlan {G : SimpleGraph V} {t : V → C} {P : List (Stroke V C)}
    (hP : IsPaintingPlan G t P) (v : V) : ∃ σ ∈ P, σ.color = t v := by
  obtain ⟨_, hi, hcol⟩ := mem_finalizedSet_finalizingIndex hP v
  exact ⟨P[finalizingIndex P v], List.getElem_mem hi, hcol⟩

/-- Lower bound: any painting plan uses at least as many strokes as distinct colors in `t`. -/
theorem card_image_le_length_of_isPaintingPlan [Fintype V] [DecidableEq C]
    {G : SimpleGraph V} {t : V → C} {P : List (Stroke V C)} (hP : IsPaintingPlan G t P) :
    (Finset.univ.image t).card ≤ P.length := by
  have hsub : Finset.univ.image t ⊆ (P.map Stroke.color).toFinset := by
    intro c hc
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨σ, hσ, hcol⟩ := color_mem_of_isPaintingPlan hP v
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨σ, hσ, hcol⟩)
  exact (Finset.card_le_card hsub).trans ((List.toFinset_card_le _).trans (by simp))

end PaintingPlans

/-! ### Recursive painting plans and Free Flood-It -/

section EquivalenceDefs

variable {V C : Type*}

/-- A stroke `σ` is recursive with respect to painting `p` if `σ.area` is a painting area, is
monochromatic in `p`, and becomes a color component after applying `σ` (`main.tex`, line 337). -/
def IsRecursiveStroke (G : SimpleGraph V) (p : Painting V C) (σ : Stroke V C) : Prop :=
  IsPaintingArea G σ.area ∧ IsMonochromatic p σ.area ∧ IsColorComponent G (applyStroke σ p) σ.area

/-- Characterization of `IsRecursiveStroke`. -/
theorem isRecursiveStroke_iff {G : SimpleGraph V} {p : Painting V C} {σ : Stroke V C} :
    IsRecursiveStroke G p σ ↔
      IsPaintingArea G σ.area ∧ IsMonochromatic p σ.area ∧
        IsColorComponent G (applyStroke σ p) σ.area :=
  Iff.rfl

/-- A painting plan `P` is recursive if every stroke `P[i]` is recursive with respect to `pᵢ`
and the first stroke covers all of `V` (`main.tex`, lines 338–340). -/
def IsRecursivePlan (G : SimpleGraph V) (t : V → C) (P : List (Stroke V C)) : Prop :=
  IsPaintingPlan G t P ∧
    (∀ (i : ℕ) (hi : i < P.length), IsRecursiveStroke G (paintingAt P i) P[i]) ∧
    ∀ h : 0 < P.length, P[0].area = Set.univ

/-- Characterization of `IsRecursivePlan`. -/
theorem isRecursivePlan_iff {G : SimpleGraph V} {t : V → C} {P : List (Stroke V C)} :
    IsRecursivePlan G t P ↔
      IsPaintingPlan G t P ∧
        (∀ (i : ℕ) (hi : i < P.length), IsRecursiveStroke G (paintingAt P i) P[i]) ∧
        ∀ h : 0 < P.length, P[0].area = Set.univ :=
  Iff.rfl

/-- A single move `(pivot, color)` in Free Flood-It (`main.tex`, line 319). -/
@[ext]
structure FloodMove (V C : Type*) where
  /-- The pivot vertex whose color component is flooded. -/
  pivot : V
  /-- The new color assigned to that color component. -/
  color : C

/-- Result of applying a Free Flood-It move `m` to a total painting `p` (`main.tex`, line 322). -/
noncomputable def applyFlood (G : SimpleGraph V) (p : V → C) (m : FloodMove V C) : V → C := by
  classical
  exact fun v ↦ if v ∈ colorComponent G (totalPainting p) m.pivot then m.color else p v

/-- Evaluation of `applyFlood` inside the pivot's color component. -/
theorem applyFlood_of_mem {G : SimpleGraph V} {p : V → C} {m : FloodMove V C} {v : V}
    (hv : v ∈ colorComponent G (totalPainting p) m.pivot) :
    applyFlood G p m v = m.color := by
  classical simp [applyFlood, hv]

/-- Evaluation of `applyFlood` outside the pivot's color component. -/
theorem applyFlood_of_notMem {G : SimpleGraph V} {p : V → C} {m : FloodMove V C} {v : V}
    (hv : v ∉ colorComponent G (totalPainting p) m.pivot) :
    applyFlood G p m v = p v := by
  classical simp [applyFlood, hv]

/-- Sequential application of a list of Free Flood-It moves. -/
noncomputable def applyFloodSeq (G : SimpleGraph V) (p : V → C) (S : List (FloodMove V C)) :
    V → C :=
  S.foldl (applyFlood G) p

@[simp]
theorem applyFloodSeq_nil (G : SimpleGraph V) (p : V → C) :
    applyFloodSeq G p [] = p := by
  rfl

@[simp]
theorem applyFloodSeq_cons (G : SimpleGraph V) (p : V → C) (m : FloodMove V C)
    (S : List (FloodMove V C)) :
    applyFloodSeq G p (m :: S) = applyFloodSeq G (applyFlood G p m) S := by rfl

/-- A total painting is constant (monochromatic on all of `V`). -/
def IsConstantPainting (p : V → C) : Prop :=
  ∀ u v : V, p u = p v

/-- Characterization of `IsConstantPainting`. -/
theorem isConstantPainting_iff {p : V → C} : IsConstantPainting p ↔ ∀ u v : V, p u = p v :=
  Iff.rfl

/-- `S` is a valid flooding sequence for `(G, p₀)` if applying `S` produces a constant painting
(`main.tex`, line 327). -/
def IsFloodingSeq (G : SimpleGraph V) (p₀ : V → C) (S : List (FloodMove V C)) : Prop :=
  IsConstantPainting (applyFloodSeq G p₀ S)

/-- Characterization of `IsFloodingSeq`. -/
theorem isFloodingSeq_iff {G : SimpleGraph V} {p₀ : V → C} {S : List (FloodMove V C)} :
    IsFloodingSeq G p₀ S ↔ IsConstantPainting (applyFloodSeq G p₀ S) :=
  Iff.rfl

/-- `(G, p₀)` can be flooded in exactly `s` moves. -/
def CanFloodIn (G : SimpleGraph V) (p₀ : V → C) (s : ℕ) : Prop :=
  ∃ S : List (FloodMove V C), IsFloodingSeq G p₀ S ∧ S.length = s

/-- Characterization of `CanFloodIn`. -/
theorem canFloodIn_iff {G : SimpleGraph V} {p₀ : V → C} {s : ℕ} :
    CanFloodIn G p₀ s ↔ ∃ S : List (FloodMove V C), IsFloodingSeq G p₀ S ∧ S.length = s :=
  Iff.rfl

/-- `(G, p₀)` can be flooded in at most `k` moves. -/
def CanFloodInLe (G : SimpleGraph V) (p₀ : V → C) (k : ℕ) : Prop :=
  ∃ S : List (FloodMove V C), IsFloodingSeq G p₀ S ∧ S.length ≤ k

/-- Characterization of `CanFloodInLe`. -/
theorem canFloodInLe_iff {G : SimpleGraph V} {p₀ : V → C} {k : ℕ} :
    CanFloodInLe G p₀ k ↔ ∃ S : List (FloodMove V C), IsFloodingSeq G p₀ S ∧ S.length ≤ k :=
  Iff.rfl

end EquivalenceDefs

/-! ### Canonical painting plans, maximality, and finishing indices -/

section CanonicalDefs

variable {V C : Type*}

/-- The head of a `(D, k, ≺)`-canonical painting plan: the first `P.length - k` strokes
(`main.tex`, line 437). -/
@[expose]
def planHead (k : ℕ) (P : List (Stroke V C)) : List (Stroke V C) :=
  P.take (P.length - k)

/-- The tail of a `(D, k, ≺)`-canonical painting plan: the last `min P.length k` strokes
(`main.tex`, line 437). -/
@[expose]
def planTail (k : ℕ) (P : List (Stroke V C)) : List (Stroke V C) :=
  P.drop (P.length - k)

@[simp]
theorem planHead_append_planTail (k : ℕ) (P : List (Stroke V C)) :
    planHead k P ++ planTail k P = P :=
  List.take_append_drop _ _

@[simp]
theorem length_planHead (k : ℕ) (P : List (Stroke V C)) :
    (planHead k P).length = P.length - k := by
  simp only [planHead, List.length_take]
  omega

@[simp]
theorem length_planTail (k : ℕ) (P : List (Stroke V C)) :
    (planTail k P).length = min P.length k := by
  simp only [planTail, List.length_drop]
  omega

/-- Indexed lookup in `planHead k P`. -/
theorem planHead_getElem {k : ℕ} {P : List (Stroke V C)} {j : ℕ}
    (hj : j < (planHead k P).length) :
    (planHead k P)[j] = P[j]'(by rw [length_planHead] at hj; omega) := by
  simp only [planHead, List.getElem_take]

/-- Indexed lookup in `planTail k P`. -/
theorem planTail_getElem {k : ℕ} {P : List (Stroke V C)} {j : ℕ}
    (hj : j < (planTail k P).length) :
    (planTail k P)[j] = P[P.length - k + j]'(by rw [length_planTail] at hj; omega) := by
  simp only [planTail, List.getElem_drop]

/-- A painting plan `P` is `(D, k, r)`-canonical if `D` is a connected dominating set of `G`,
every head stroke `i < P.length - k` paints `t⁻¹(cᵢ) ∪ D`, and head stroke colors strictly
increase with respect to `r` (`main.tex`, lines 424–430). -/
def IsCanonicalPlan (G : SimpleGraph V) (t : V → C) (D : Set V) (k : ℕ)
    (r : C → C → Prop) (P : List (Stroke V C)) : Prop :=
  IsPaintingPlan G t P ∧ IsPaintingArea G D ∧ G.IsDominatingSet D ∧
    (∀ (i : ℕ) (hi : i < P.length - k), P[i].area = t ⁻¹' {P[i].color} ∪ D) ∧
    (∀ (i j : ℕ) (hi : i < P.length - k) (hj : j < P.length - k),
      i < j → r P[i].color P[j].color)

/-- Characterization of `IsCanonicalPlan`. -/
theorem isCanonicalPlan_iff {G : SimpleGraph V} {t : V → C} {D : Set V} {k : ℕ}
    {r : C → C → Prop} {P : List (Stroke V C)} :
    IsCanonicalPlan G t D k r P ↔
      IsPaintingPlan G t P ∧ IsPaintingArea G D ∧ G.IsDominatingSet D ∧
        (∀ (i : ℕ) (hi : i < P.length - k), P[i].area = t ⁻¹' {P[i].color} ∪ D) ∧
        (∀ (i j : ℕ) (hi : i < P.length - k) (hj : j < P.length - k),
          i < j → r P[i].color P[j].color) :=
  Iff.rfl

/-- Increasing the tail budget `k` preserves canonicity. -/
theorem IsCanonicalPlan.mono_k {G : SimpleGraph V} {t : V → C} {D : Set V} {k₁ k₂ : ℕ}
    {r : C → C → Prop} {P : List (Stroke V C)}
    (h : IsCanonicalPlan G t D k₁ r P) (hk : k₁ ≤ k₂) :
    IsCanonicalPlan G t D k₂ r P :=
  ⟨h.1, h.2.1, h.2.2.1,
    fun i hi ↦ h.2.2.2.1 i (by omega),
    fun i j hi hj hij ↦ h.2.2.2.2 i j (by omega) (by omega) hij⟩

/-- A painting plan is `(12, r)`-canonical if it is `(D, 12, r)`-canonical for some dominating
induced `P₄` `D` (`main.tex`, lines 498–500). -/
def IsTwelveCanonical (G : SimpleGraph V) (t : V → C) (r : C → C → Prop)
    (P : List (Stroke V C)) : Prop :=
  ∃ D : Set V, IsInducedP4 G D ∧ IsCanonicalPlan G t D 12 r P

/-- Characterization of `IsTwelveCanonical`. -/
theorem isTwelveCanonical_iff {G : SimpleGraph V} {t : V → C} {r : C → C → Prop}
    {P : List (Stroke V C)} :
    IsTwelveCanonical G t r P ↔ ∃ D : Set V, IsInducedP4 G D ∧ IsCanonicalPlan G t D 12 r P :=
  Iff.rfl

/-- A `(D, k, r)`-canonical plan `P` is maximal if no vertex `v ∉ P[i].area` can be added to any
stroke `i` while preserving `(D, k, r)`-canonicity (`main.tex`, lines 534–536). -/
def IsMaximalCanonical (G : SimpleGraph V) (t : V → C) (D : Set V) (k : ℕ)
    (r : C → C → Prop) (P : List (Stroke V C)) : Prop :=
  IsCanonicalPlan G t D k r P ∧
    ∀ (i : ℕ) (hi : i < P.length) (v : V), v ∉ P[i].area →
      ¬ IsCanonicalPlan G t D k r (P.set i ⟨insert v P[i].area, P[i].color⟩)

/-- Characterization of `IsMaximalCanonical`. -/
theorem isMaximalCanonical_iff {G : SimpleGraph V} {t : V → C} {D : Set V} {k : ℕ}
    {r : C → C → Prop} {P : List (Stroke V C)} :
    IsMaximalCanonical G t D k r P ↔
      IsCanonicalPlan G t D k r P ∧
        ∀ (i : ℕ) (hi : i < P.length) (v : V), v ∉ P[i].area →
          ¬ IsCanonicalPlan G t D k r (P.set i ⟨insert v P[i].area, P[i].color⟩) :=
  Iff.rfl

/-- A plan is maximal `(12, r)`-canonical if it is maximal `(D, 12, r)`-canonical for some
dominating induced `P₄` `D`. -/
def IsMaximalTwelveCanonical (G : SimpleGraph V) (t : V → C) (r : C → C → Prop)
    (P : List (Stroke V C)) : Prop :=
  ∃ D : Set V, IsInducedP4 G D ∧ IsMaximalCanonical G t D 12 r P

/-- Characterization of `IsMaximalTwelveCanonical`. -/
theorem isMaximalTwelveCanonical_iff {G : SimpleGraph V} {t : V → C} {r : C → C → Prop}
    {P : List (Stroke V C)} :
    IsMaximalTwelveCanonical G t r P ↔
      ∃ D : Set V, IsInducedP4 G D ∧ IsMaximalCanonical G t D 12 r P :=
  Iff.rfl

/-- The numerical finishing index `s³ a + s² b + s c + d` of four sorted finalizing indices
(`main.tex`, line 463). -/
@[expose]
def finishingIndexQuad (s a b c d : ℕ) : ℕ :=
  s ^ 3 * a + s ^ 2 * b + s * c + d

/-- Strict monotonicity of `finishingIndexQuad` under pointwise `≤` with at least one `<`,
provided `0 < s`. -/
theorem finishingIndexQuad_lt_of_le {s a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ}
    (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) (hc : c₁ ≤ c₂) (hd : d₁ ≤ d₂)
    (hlt : a₁ < a₂ ∨ b₁ < b₂ ∨ c₁ < c₂ ∨ d₁ < d₂) (hs : 0 < s) :
    finishingIndexQuad s a₁ b₁ c₁ d₁ < finishingIndexQuad s a₂ b₂ c₂ d₂ := by
  unfold finishingIndexQuad
  have hs1 : 0 < s ^ 2 := by positivity
  have hs2 : 0 < s ^ 3 := by positivity
  have h1 : s ^ 3 * a₁ ≤ s ^ 3 * a₂ := Nat.mul_le_mul_left _ ha
  have h2 : s ^ 2 * b₁ ≤ s ^ 2 * b₂ := Nat.mul_le_mul_left _ hb
  have h3 : s * c₁ ≤ s * c₂ := Nat.mul_le_mul_left _ hc
  rcases hlt with h | h | h | h
  · have := Nat.mul_lt_mul_of_pos_left h hs2; omega
  · have := Nat.mul_lt_mul_of_pos_left h hs1; omega
  · have := Nat.mul_lt_mul_of_pos_left h hs; omega
  · omega

/-- Strict monotonicity of `finishingIndexQuad` when the first coordinate strictly increases
and all coordinates of the first quadruple are `< s`. -/
theorem finishingIndexQuad_lt_of_fst_lt {s a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ}
    (hb₁ : b₁ < s) (hc₁ : c₁ < s) (hd₁ : d₁ < s) (ha : a₁ < a₂) :
    finishingIndexQuad s a₁ b₁ c₁ d₁ < finishingIndexQuad s a₂ b₂ c₂ d₂ := by
  unfold finishingIndexQuad
  have hstep : s ^ 3 * (a₁ + 1) ≤ s ^ 3 * a₂ := Nat.mul_le_mul_left _ ha
  have hbound : s ^ 2 * b₁ + s * c₁ + d₁ < s ^ 3 := by
    have h1 : s ^ 2 * b₁ ≤ s ^ 2 * (s - 1) := Nat.mul_le_mul_left _ (by omega)
    have h2 : s * c₁ ≤ s * (s - 1) := Nat.mul_le_mul_left _ (by omega)
    have h3 : d₁ ≤ s - 1 := by omega
    have hs1 : 1 ≤ s := by omega
    zify [hs1] at h1 h2 h3 ⊢
    nlinarith
  nlinarith

/-- Upper bound `finishingIndexQuad s a b c d < s ^ 4` when each coordinate is `< s`. -/
theorem finishingIndexQuad_lt_pow_four {s a b c d : ℕ}
    (ha : a < s) (hb : b < s) (hc : c < s) (hd : d < s) :
    finishingIndexQuad s a b c d < s ^ 4 := by
  unfold finishingIndexQuad
  have h1 : s ^ 3 * a ≤ s ^ 3 * (s - 1) := Nat.mul_le_mul_left _ (by omega)
  have h2 : s ^ 2 * b ≤ s ^ 2 * (s - 1) := Nat.mul_le_mul_left _ (by omega)
  have h3 : s * c ≤ s * (s - 1) := Nat.mul_le_mul_left _ (by omega)
  have hs1 : 1 ≤ s := by omega
  zify [hs1] at h1 h2 h3 ⊢
  nlinarith

/-- Sorted list of finalizing indices of a finite vertex set `D` with respect to plan `P`. -/
noncomputable def sortedFinalizingIndices (P : List (Stroke V C))
    (D : Finset V) : List ℕ :=
  (D.toList.map (finalizingIndex P)).mergeSort (· ≤ ·)

/-- Length of `sortedFinalizingIndices P D` equals `D.card`. -/
theorem length_sortedFinalizingIndices (P : List (Stroke V C))
    (D : Finset V) : (sortedFinalizingIndices P D).length = D.card := by
  simp only [sortedFinalizingIndices, List.length_mergeSort, List.length_map, Finset.length_toList]

/-- `sortedFinalizingIndices P D` is sorted non-decreasingly. -/
theorem pairwise_sortedFinalizingIndices (P : List (Stroke V C))
    (D : Finset V) : (sortedFinalizingIndices P D).Pairwise (· ≤ ·) :=
  (List.pairwise_mergeSort (le := fun a b : ℕ ↦ decide (a ≤ b))
    (fun a b c hab hbc ↦ by simpa using le_trans (by simpa using hab) (by simpa using hbc))
    (fun a b ↦ by simpa using le_total a b) _).imp fun {a b} hab ↦ by simpa using hab

/-- `sortedFinalizingIndices P D` is a permutation of `D.toList.map (finalizingIndex P)`. -/
theorem perm_sortedFinalizingIndices (P : List (Stroke V C))
    (D : Finset V) : (sortedFinalizingIndices P D).Perm (D.toList.map (finalizingIndex P)) :=
  List.mergeSort_perm _ _

/-- Membership characterization of `sortedFinalizingIndices`. -/
theorem mem_sortedFinalizingIndices_iff {P : List (Stroke V C)}
    {D : Finset V} {x : ℕ} :
    x ∈ sortedFinalizingIndices P D ↔ ∃ v ∈ D, finalizingIndex P v = x := by
  rw [(perm_sortedFinalizingIndices P D).mem_iff, List.mem_map]
  simp only [Finset.mem_toList]

/-- Congruence of `sortedFinalizingIndices` when two plans agree on `finalizingIndex` over `D`. -/
theorem sortedFinalizingIndices_congr {P P' : List (Stroke V C)} {D : Finset V}
    (h : ∀ v ∈ D, finalizingIndex P v = finalizingIndex P' v) :
    sortedFinalizingIndices P D = sortedFinalizingIndices P' D := by
  unfold sortedFinalizingIndices
  congr 1
  exact List.map_congr_left fun v hv ↦ h v (Finset.mem_toList.mp hv)

/-- Finishing index `f_P(D)` of a 4-vertex subset `D` in a plan `P` (`main.tex`, line 463). -/
noncomputable def finishingIndexOfFinset (P : List (Stroke V C))
    (D : Finset V) : ℕ :=
  let L := sortedFinalizingIndices P D
  finishingIndexQuad P.length (L.getD 0 0) (L.getD 1 0) (L.getD 2 0) (L.getD 3 0)

/-- Characterization of `finishingIndexOfFinset` in terms of `finishingIndexQuad`. -/
theorem finishingIndexOfFinset_eq (P : List (Stroke V C)) (D : Finset V) :
    finishingIndexOfFinset P D =
      finishingIndexQuad P.length
        ((sortedFinalizingIndices P D).getD 0 0)
        ((sortedFinalizingIndices P D).getD 1 0)
        ((sortedFinalizingIndices P D).getD 2 0)
        ((sortedFinalizingIndices P D).getD 3 0) := by
  rfl

end CanonicalDefs

/-! ### Binary-encoded computational instances and languages -/

section ComputationalDefs

open Cslib.Complexity Turing.MultiTapeTM

/-- An encoded instance `(graph, colors)` of the optimization problem **Miniature Painting**:
`graph` is a `Cslib.Complexity.Graph`, and the `i`-th distinct declared vertex receives color
`colors.getD i 0`. -/
@[ext]
structure PaintingInstance where
  /-- The underlying graph given by declared vertices and edge list. -/
  graph : Cslib.Complexity.Graph
  /-- Color assignment aligned with `graph.distinctVertices` (defaulting to `0`). -/
  colors : List ℕ
  deriving DecidableEq, Repr, Inhabited

/-- The template function `V → ℕ` induced by a `PaintingInstance` on the subtype of declared
vertices of `inst.graph`. -/
@[expose]
def PaintingInstance.template (inst : PaintingInstance) :
    {v // v ∈ inst.graph.vertices} → ℕ :=
  fun v ↦ inst.colors.getD (inst.graph.distinctVertices.idxOf v.1) 0

/-- Value of `inst.template` at a vertex `v` in terms of `inst.colors` and `distinctVertices`. -/
theorem PaintingInstance.template_eq_getD (inst : PaintingInstance)
    (v : {x // x ∈ inst.graph.vertices}) :
    inst.template v = inst.colors.getD (inst.graph.distinctVertices.idxOf v.1) 0 :=
  rfl

/-- An encoded decision instance `(inst, bound)` for `k-Miniature Painting` or
`k-Free Flood-It`. -/
@[ext]
structure PaintingDecisionInstance where
  /-- The graph and template colors. -/
  inst : PaintingInstance
  /-- The target stroke / move bound. -/
  bound : ℕ
  deriving DecidableEq, Repr, Inhabited

/-- An encoded brush stroke `(areaVertices, color)` on `ℕ`-labelled vertices. -/
abbrev EncodedStroke := List ℕ × ℕ

/-- An encoded painting plan as a list of encoded strokes. -/
abbrev EncodedPlan := List EncodedStroke

/-- Binary encoding of `PaintingInstance` as a framed pair `(encGraph, encList encNat)`. -/
enc_structure encPaintingInstance : PaintingInstance where
  graph : encGraph,
  colors : (encList encNat)

/-- Binary encoding of `PaintingDecisionInstance` as a framed pair
`(encPaintingInstance, encNat)`. -/
enc_structure encPaintingDecisionInstance : PaintingDecisionInstance where
  inst : encPaintingInstance,
  bound : encNat

/-- Binary encoding of `EncodedStroke` as `(encList encNat, encNat)`. -/
abbrev encEncodedStroke : EncodedStroke ↪ List Bool :=
  encPair (encList encNat) encNat

/-- Binary encoding of `EncodedPlan` as `encList encEncodedStroke`. -/
abbrev encEncodedPlan : EncodedPlan ↪ List Bool :=
  encList encEncodedStroke

/-- Binary encoding of `List EncodedPlan` as `encList encEncodedPlan`. -/
abbrev encEncodedPlanList : List EncodedPlan ↪ List Bool :=
  encList encEncodedPlan

/-- Decoding an `EncodedStroke` onto the declared vertices of `G`. -/
@[expose]
def decodeStroke (G : Cslib.Complexity.Graph) (σ : EncodedStroke) :
    Stroke {v // v ∈ G.vertices} ℕ :=
  ⟨{v | v.1 ∈ σ.1}, σ.2⟩

/-- Decoding an `EncodedPlan` onto the declared vertices of `G`. -/
@[expose]
def decodePlan (G : Cslib.Complexity.Graph) (P : EncodedPlan) :
    List (Stroke {v // v ∈ G.vertices} ℕ) :=
  P.map (decodeStroke G)

@[simp]
theorem length_decodePlan (G : Cslib.Complexity.Graph) (P : EncodedPlan) :
    (decodePlan G P).length = P.length := by
  simp only [decodePlan, List.length_map]

/-- Area of a decoded stroke. -/
theorem decodeStroke_area (G : Cslib.Complexity.Graph) (σ : EncodedStroke) :
    (decodeStroke G σ).area = {v | v.1 ∈ σ.1} :=
  rfl

/-- Color of a decoded stroke. -/
theorem decodeStroke_color (G : Cslib.Complexity.Graph) (σ : EncodedStroke) :
    (decodeStroke G σ).color = σ.2 :=
  rfl

/-- Decoding the empty encoded plan yields the empty painting plan. -/
@[simp]
theorem decodePlan_nil (G : Cslib.Complexity.Graph) : decodePlan G [] = [] :=
  rfl

/-- Decoding a cons encoded plan. -/
theorem decodePlan_cons (G : Cslib.Complexity.Graph) (σ : EncodedStroke) (P : EncodedPlan) :
    decodePlan G (σ :: P) = decodeStroke G σ :: decodePlan G P :=
  rfl

/-- Decoding distributes over list concatenation. -/
theorem decodePlan_append (G : Cslib.Complexity.Graph) (P Q : EncodedPlan) :
    decodePlan G (P ++ Q) = decodePlan G P ++ decodePlan G Q :=
  List.map_append

/-- Indexed lookup into a decoded plan. -/
theorem decodePlan_getElem (G : Cslib.Complexity.Graph) (P : EncodedPlan) {i : ℕ}
    (hi : i < (decodePlan G P).length) :
    (decodePlan G P)[i] = decodeStroke G (P[i]'(by rwa [length_decodePlan] at hi)) := by
  simp only [decodePlan, List.getElem_map]

/-- Membership in a decoded plan. -/
theorem mem_decodePlan_iff {G : Cslib.Complexity.Graph} {P : EncodedPlan}
    {τ : Stroke {v // v ∈ G.vertices} ℕ} :
    τ ∈ decodePlan G P ↔ ∃ σ ∈ P, decodeStroke G σ = τ :=
  List.mem_map

/-- A decoded plan is empty iff the encoded plan is empty. -/
theorem decodePlan_eq_nil_iff {G : Cslib.Complexity.Graph} {P : EncodedPlan} :
    decodePlan G P = [] ↔ P = [] :=
  List.map_eq_nil_iff

/-- `planHead` commutes with `decodePlan`. -/
theorem planHead_decodePlan (G : Cslib.Complexity.Graph) (k : ℕ) (P : EncodedPlan) :
    planHead k (decodePlan G P) = decodePlan G (P.take (P.length - k)) := by
  simp only [planHead, decodePlan, List.length_map, List.map_take]

/-- Polynomial-time projection `PaintingInstance.graph`. -/
theorem computableInPolyTime_paintingInstance_graph :
    ComputableInPolyTime PaintingInstance.graph encPaintingInstance encGraph :=
  encPaintingInstance_graph_polyTime ComputableInPolyTime.id'

/-- Polynomial-time projection `PaintingInstance.colors`. -/
theorem computableInPolyTime_paintingInstance_colors :
    ComputableInPolyTime PaintingInstance.colors encPaintingInstance (encList encNat) :=
  encPaintingInstance_colors_polyTime ComputableInPolyTime.id'

/-- Polynomial-time projection `PaintingDecisionInstance.inst`. -/
theorem computableInPolyTime_paintingDecisionInstance_inst :
    ComputableInPolyTime PaintingDecisionInstance.inst
      encPaintingDecisionInstance encPaintingInstance :=
  encPaintingDecisionInstance_inst_polyTime ComputableInPolyTime.id'

/-- Polynomial-time projection `PaintingDecisionInstance.bound`. -/
theorem computableInPolyTime_paintingDecisionInstance_bound :
    ComputableInPolyTime PaintingDecisionInstance.bound
      encPaintingDecisionInstance encNat :=
  encPaintingDecisionInstance_bound_polyTime ComputableInPolyTime.id'

/-- Polynomial-time constructor `PaintingDecisionInstance.mk`. -/
theorem computableInPolyTime_paintingDecisionInstance_mk :
    ComputableInPolyTime (fun p : PaintingInstance × ℕ ↦ PaintingDecisionInstance.mk p.1 p.2)
      (encPair encPaintingInstance encNat) encPaintingDecisionInstance :=
  encPaintingDecisionInstance_mk_polyTime
    (ComputableInPolyTime.fst encPaintingInstance encNat)
    (ComputableInPolyTime.snd encPaintingInstance encNat)

/-- The decision language for **Miniature Painting** restricted to instances satisfying a
structural predicate `Pred` (e.g. cographs, co-gem-free graphs, trees with 3 colors). -/
def MiniaturePaintingLang (Pred : PaintingInstance → Prop) : Set PaintingDecisionInstance :=
  {x | Pred x.inst ∧ CanPaintInLe x.inst.graph.induced x.inst.template x.bound}

/-- Membership characterization of `MiniaturePaintingLang`. -/
theorem mem_miniaturePaintingLang_iff {Pred : PaintingInstance → Prop}
    {x : PaintingDecisionInstance} :
    x ∈ MiniaturePaintingLang Pred ↔
      Pred x.inst ∧ CanPaintInLe x.inst.graph.induced x.inst.template x.bound :=
  Iff.rfl

/-- The decision language for **Free Flood-It** restricted to instances satisfying `Pred`. -/
def FreeFloodItLang (Pred : PaintingInstance → Prop) : Set PaintingDecisionInstance :=
  {x | Pred x.inst ∧ CanFloodInLe x.inst.graph.induced x.inst.template x.bound}

/-- Membership characterization of `FreeFloodItLang`. -/
theorem mem_freeFloodItLang_iff {Pred : PaintingInstance → Prop}
    {x : PaintingDecisionInstance} :
    x ∈ FreeFloodItLang Pred ↔
      Pred x.inst ∧ CanFloodInLe x.inst.graph.induced x.inst.template x.bound :=
  Iff.rfl

end ComputationalDefs

end Papers.arxiv_2602_00690
