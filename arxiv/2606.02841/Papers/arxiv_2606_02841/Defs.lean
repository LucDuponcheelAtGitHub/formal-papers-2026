module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sigurd Gaukstad, Melvin Vaupel, Valdemar
   Kargård Olsen, Erik Hermansen, Benjamin Dunn, "Learning Coherent Representations: A
   Topological Approach to Interpretability", arXiv:2606.02841 (v1),
   https://arxiv.org/abs/2606.02841v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Core Definitions for Coherent Matrices and Filtered Simplicial Interleavings

This module provides the shared definitions and structures for the formalization of
`arXiv:2606.02841v1` (*Learning Coherent Representations: A Topological Approach to
Interpretability*), built on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`PreAbstractSimplicialComplex`, `AbstractSimplicialComplex`, `SimplicialMap`, `Realization`,
`EuclideanSpace`, `Matrix`, `convexHull`, and `Convexity.StdSimplex`).

## Main declarations

* Filtered complexes, Vietoris--Rips complexes, and interleavings:
  `Papers.arxiv_2606_02841.FilteredSimplicialComplex`,
  `Papers.arxiv_2606_02841.vietorisRipsComplexAt`,
  `Papers.arxiv_2606_02841.vietorisRipsAbstractComplex`,
  `Papers.arxiv_2606_02841.vietorisRipsFiltration`,
  `Papers.arxiv_2606_02841.finsetVietorisRipsComplexAt`,
  `Papers.arxiv_2606_02841.finsetVietorisRipsFiltration`,
  `Papers.arxiv_2606_02841.euclideanVietorisRipsRealization`,
  `Papers.arxiv_2606_02841.AreContiguous`,
  `Papers.arxiv_2606_02841.InterleavingData`,
  `Papers.arxiv_2606_02841.AreInterleaved`,
  `Papers.arxiv_2606_02841.ContiguousInterleavingData`,
  `Papers.arxiv_2606_02841.AffineInterleavingData`,
  `Papers.arxiv_2606_02841.AreAffineInterleaved`,
  `Papers.arxiv_2606_02841.ContiguousAffineInterleavingData`.
* Admissible matrices, normalization kernels, barycenters, and coherence:
  `Papers.arxiv_2606_02841.rowVec`, `Papers.arxiv_2606_02841.colVec`,
  `Papers.arxiv_2606_02841.rowFinset`, `Papers.arxiv_2606_02841.colFinset`,
  `Papers.arxiv_2606_02841.rowSet`, `Papers.arxiv_2606_02841.colSet`,
  `Papers.arxiv_2606_02841.IsAdmissibleMatrix`,
  `Papers.arxiv_2606_02841.IsProbVec`,
  `Papers.arxiv_2606_02841.NonnegNonzeroVec`,
  `Papers.arxiv_2606_02841.NormalizationKernel`,
  `Papers.arxiv_2606_02841.rowWeightMatrix`, `Papers.arxiv_2606_02841.colWeightMatrix`,
  `Papers.arxiv_2606_02841.rowConvexHull`, `Papers.arxiv_2606_02841.colConvexHull`,
  `Papers.arxiv_2606_02841.rowFrechetObjective`, `Papers.arxiv_2606_02841.colFrechetObjective`,
  `Papers.arxiv_2606_02841.rowBarycenter`, `Papers.arxiv_2606_02841.colBarycenter`,
  `Papers.arxiv_2606_02841.phiLinearExt`, `Papers.arxiv_2606_02841.psiLinearExt`,
  `Papers.arxiv_2606_02841.IsAffineRowBarycenterExt`,
  `Papers.arxiv_2606_02841.IsAffineColBarycenterExt`,
  `Papers.arxiv_2606_02841.rowRoundtrip`, `Papers.arxiv_2606_02841.colRoundtrip`,
  `Papers.arxiv_2606_02841.rowFrechetVar`, `Papers.arxiv_2606_02841.colFrechetVar`,
  `Papers.arxiv_2606_02841.IsEpsLocal`,
  `Papers.arxiv_2606_02841.rowCovering`, `Papers.arxiv_2606_02841.colCovering`,
  `Papers.arxiv_2606_02841.IsEpsCovered`, `Papers.arxiv_2606_02841.IsEpsCoherent`,
  `Papers.arxiv_2606_02841.IsBarycentricLipschitz`,
  `Papers.arxiv_2606_02841.IsBarycentricOneLipschitz`.

## Source correspondence

* `main.tex`:
  - Section 3 (lines 206–330): standing assumptions, Definition 3.1, Definition 3.11.
  - Appendix C (lines 1176–1245): filtered simplicial complexes, Vietoris--Rips filtrations,
    Euclidean realization, Definition C.7 (contiguous simplicial maps).
-/

public section

noncomputable section

open Set Topology
open scoped BigOperators Matrix InnerProductSpace

namespace Papers.arxiv_2606_02841

/-! ### 1. Filtered Simplicial Complexes and Vietoris--Rips Filtrations -/

/-- A filtered simplicial complex over a preordered index type `I` with ambient vertex type `V`
consists of a monotone family `complex : I → PreAbstractSimplicialComplex V` whose total active
vertex set `⋃ s : I, (complex s).vertices` is finite. -/
structure FilteredSimplicialComplex (I : Type*) [Preorder I] (V : Type*) where
  /-- The simplicial complex at filtration index `s : I`. -/
  complex : I → PreAbstractSimplicialComplex V
  /-- Inclusion monotonicity: if `s ≤ t`, then `complex s ≤ complex t`. -/
  mono : Monotone complex
  /-- Finiteness of the total active vertex set across all filtration indices. -/
  finite_vertexSet : (⋃ s : I, (complex s).vertices).Finite

namespace FilteredSimplicialComplex

variable {I : Type*} [Preorder I] {V : Type*}

/-- The total active vertex set `V(F) = ⋃ s : I, V(F_s)` of a filtered simplicial complex `F`. -/
def vertexSet (F : FilteredSimplicialComplex I V) : Set V :=
  ⋃ s : I, (F.complex s).vertices

theorem vertexSet_def (F : FilteredSimplicialComplex I V) :
    F.vertexSet = ⋃ s : I, (F.complex s).vertices := by rfl

@[simp, grind =]
theorem mem_vertexSet_iff {F : FilteredSimplicialComplex I V} {v : V} :
    v ∈ F.vertexSet ↔ ∃ s : I, v ∈ (F.complex s).vertices :=
  Set.mem_iUnion

/-- The active vertex set at any filtration parameter `s` is contained in `F.vertexSet`. -/
theorem vertices_subset_vertexSet (F : FilteredSimplicialComplex I V) (s : I) :
    (F.complex s).vertices ⊆ F.vertexSet :=
  Set.subset_iUnion (fun i ↦ (F.complex i).vertices) s

/-- Every complex `F.complex s` in a filtered simplicial complex is finite. -/
theorem isFinite_at (F : FilteredSimplicialComplex I V) (s : I) :
    (F.complex s).IsFinite :=
  F.finite_vertexSet.subset (F.vertices_subset_vertexSet s)

/-- Every complex `F.complex s` in a filtered simplicial complex has finitely many faces. -/
theorem finite_faces_at (F : FilteredSimplicialComplex I V) (s : I) :
    (F.complex s).faces.Finite :=
  PreAbstractSimplicialComplex.isFinite_iff_faces_finite.mp (F.isFinite_at s)

/-- The canonical inclusion simplicial map `F_s ↪ F_t` for `s ≤ t`. -/
@[expose] def inclusion [DecidableEq V] (F : FilteredSimplicialComplex I V) {s t : I}
    (hst : s ≤ t) :
    PreAbstractSimplicialComplex.SimplicialMap (F.complex s) (F.complex t) :=
  PreAbstractSimplicialComplex.SimplicialMap.inclusion (F.mono hst)

theorem inclusion_def [DecidableEq V] (F : FilteredSimplicialComplex I V) {s t : I} (hst : s ≤ t) :
    F.inclusion hst = PreAbstractSimplicialComplex.SimplicialMap.inclusion (F.mono hst) := by rfl

@[simp]
theorem coe_inclusion [DecidableEq V] (F : FilteredSimplicialComplex I V) {s t : I} (hst : s ≤ t) :
    ⇑(F.inclusion hst) = _root_.id := by
  rw [F.inclusion_def hst, PreAbstractSimplicialComplex.SimplicialMap.coe_inclusion]

@[simp]
theorem inclusion_apply [DecidableEq V] (F : FilteredSimplicialComplex I V) {s t : I}
    (hst : s ≤ t) (v : V) : F.inclusion hst v = v := by
  rw [F.inclusion_def hst, PreAbstractSimplicialComplex.SimplicialMap.inclusion_apply]

@[simp]
theorem inclusion_refl [DecidableEq V] (F : FilteredSimplicialComplex I V) (s : I) :
    F.inclusion (le_refl s) = PreAbstractSimplicialComplex.SimplicialMap.id (F.complex s) :=
  DFunLike.ext _ _ fun _ ↦ by simp [F.inclusion_def]

@[simp]
theorem inclusion_comp [DecidableEq V] (F : FilteredSimplicialComplex I V) {r s t : I}
    (hrs : r ≤ s) (hst : s ≤ t) :
    (F.inclusion hst).comp (F.inclusion hrs) = F.inclusion (hrs.trans hst) :=
  DFunLike.ext _ _ fun _ ↦ by simp [F.inclusion_def]

end FilteredSimplicialComplex

/-- The Vietoris--Rips simplicial complex `VR_t(V)` at scale parameter `t : ℝ` on a pseudometric
space `V`: a nonempty finite set `σ : Finset V` is a simplex iff `dist x y ≤ 2 * t` for all
`x, y ∈ σ`. -/
def vietorisRipsComplexAt (V : Type*) [PseudoMetricSpace V] (t : ℝ) :
    PreAbstractSimplicialComplex V where
  faces := {σ : Finset V | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ 2 * t}
  isRelLowerSet_faces := fun {_} hσ ↦
    ⟨hσ.1, fun _ hτσ hτ ↦ ⟨hτ, fun x hx y hy ↦ hσ.2 x (hτσ hx) y (hτσ hy)⟩⟩

theorem vietorisRipsComplexAt_def (V : Type*) [PseudoMetricSpace V] (t : ℝ) :
    (vietorisRipsComplexAt V t).faces =
      {σ : Finset V | σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ 2 * t} := by rfl

@[simp, grind =]
theorem mem_vietorisRipsComplexAt_iff {V : Type*} [PseudoMetricSpace V] {t : ℝ} {σ : Finset V} :
    σ ∈ vietorisRipsComplexAt V t ↔ σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ 2 * t := by rfl

/-- The Vietoris--Rips complex is monotone in the scale parameter `t : ℝ`. -/
theorem vietorisRipsComplexAt_mono (V : Type*) [PseudoMetricSpace V] :
    Monotone (vietorisRipsComplexAt V) := by
  intro s t hst σ hσ
  refine ⟨hσ.1, fun x hx y hy ↦ (hσ.2 x hx y hy).trans ?_⟩
  linarith

/-- For negative scale `t < 0`, the Vietoris--Rips complex has no faces. -/
theorem vietorisRipsComplexAt_eq_bot_of_neg {V : Type*} [PseudoMetricSpace V] {t : ℝ}
    (ht : t < 0) : vietorisRipsComplexAt V t = ⊥ := by
  refine le_antisymm (fun σ hσ ↦ ?_) bot_le
  obtain ⟨x, hx⟩ := hσ.1
  have hxx := hσ.2 x hx x hx
  rw [dist_self] at hxx
  exact False.elim (by linarith)

/-- A singleton `{v}` belongs to `vietorisRipsComplexAt V t` iff `0 ≤ t`. -/
theorem singleton_mem_vietorisRipsComplexAt_iff {V : Type*} [PseudoMetricSpace V] {t : ℝ} {v : V} :
    ({v} : Finset V) ∈ vietorisRipsComplexAt V t ↔ 0 ≤ t := by
  simp only [mem_vietorisRipsComplexAt_iff, Finset.singleton_nonempty, Finset.mem_singleton,
    forall_eq, dist_self, true_and]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- For non-negative scale `0 ≤ t`, every point of `V` is an active vertex of
`vietorisRipsComplexAt V t`. -/
theorem vertices_vietorisRipsComplexAt_of_nonneg {V : Type*} [PseudoMetricSpace V] {t : ℝ}
    (ht : 0 ≤ t) : (vietorisRipsComplexAt V t).vertices = Set.univ := by
  ext v
  simp [PreAbstractSimplicialComplex.mem_vertices, ht]

/-- For negative scale `t < 0`, the active vertex set of `vietorisRipsComplexAt V t` is empty. -/
theorem vertices_vietorisRipsComplexAt_of_neg {V : Type*} [PseudoMetricSpace V] {t : ℝ}
    (ht : t < 0) : (vietorisRipsComplexAt V t).vertices = ∅ := by
  rw [vietorisRipsComplexAt_eq_bot_of_neg ht, PreAbstractSimplicialComplex.vertices_bot]

/-- The Vietoris--Rips `AbstractSimplicialComplex` at non-negative scale `0 ≤ t`, containing every
singleton `{v}` as a vertex. -/
def vietorisRipsAbstractComplex (V : Type*) [PseudoMetricSpace V] (t : ℝ) (ht : 0 ≤ t) :
    AbstractSimplicialComplex V where
  toPreAbstractSimplicialComplex := vietorisRipsComplexAt V t
  singleton_mem _ := singleton_mem_vietorisRipsComplexAt_iff.mpr ht

@[simp]
theorem toPreAbstractSimplicialComplex_vietorisRipsAbstractComplex
    (V : Type*) [PseudoMetricSpace V] (t : ℝ) (ht : 0 ≤ t) :
    (vietorisRipsAbstractComplex V t ht).toPreAbstractSimplicialComplex =
      vietorisRipsComplexAt V t := by rfl

@[simp, grind =]
theorem mem_vietorisRipsAbstractComplex_iff {V : Type*} [PseudoMetricSpace V] {t : ℝ}
    (ht : 0 ≤ t) {σ : Finset V} :
    σ ∈ vietorisRipsAbstractComplex V t ht ↔
      σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist x y ≤ 2 * t := by rfl

/-- The Vietoris--Rips filtered simplicial complex over `ℝ` on a finite pseudometric space `V`. -/
@[expose] def vietorisRipsFiltration (V : Type*) [PseudoMetricSpace V] [Finite V] :
    FilteredSimplicialComplex ℝ V where
  complex := vietorisRipsComplexAt V
  mono := vietorisRipsComplexAt_mono V
  finite_vertexSet := Set.toFinite _

@[simp]
theorem vietorisRipsFiltration_complex (V : Type*) [PseudoMetricSpace V] [Finite V] (t : ℝ) :
    (vietorisRipsFiltration V).complex t = vietorisRipsComplexAt V t := by rfl

/-- The Vietoris--Rips complex at scale `t : ℝ` on a finite sample set `P : Finset X` in an ambient
pseudometric space `X`. -/
@[expose] def finsetVietorisRipsComplexAt {X : Type*} [PseudoMetricSpace X] (P : Finset X) (t : ℝ) :
    PreAbstractSimplicialComplex P :=
  vietorisRipsComplexAt P t

theorem finsetVietorisRipsComplexAt_def {X : Type*} [PseudoMetricSpace X] (P : Finset X) (t : ℝ) :
    finsetVietorisRipsComplexAt P t = vietorisRipsComplexAt P t := by rfl

@[simp, grind =]
theorem mem_finsetVietorisRipsComplexAt_iff {X : Type*} [PseudoMetricSpace X] {P : Finset X}
    {t : ℝ} {σ : Finset P} :
    σ ∈ finsetVietorisRipsComplexAt P t ↔
      σ.Nonempty ∧ ∀ x ∈ σ, ∀ y ∈ σ, dist (x : X) (y : X) ≤ 2 * t := by rfl

/-- The Vietoris--Rips filtered simplicial complex over `ℝ` on a finite sample set `P : Finset X` in
an ambient pseudometric space `X`. -/
@[expose] def finsetVietorisRipsFiltration {X : Type*} [PseudoMetricSpace X] (P : Finset X) :
    FilteredSimplicialComplex ℝ P :=
  vietorisRipsFiltration P

theorem finsetVietorisRipsFiltration_def {X : Type*} [PseudoMetricSpace X] (P : Finset X) :
    finsetVietorisRipsFiltration P = vietorisRipsFiltration P := by rfl

@[simp]
theorem finsetVietorisRipsFiltration_complex {X : Type*} [PseudoMetricSpace X] (P : Finset X)
    (t : ℝ) : (finsetVietorisRipsFiltration P).complex t = vietorisRipsComplexAt P t := by rfl

/-- The embedded geometric realization of `VR_t(P)` in `EuclideanSpace ℝ (Fin d)` for a finite set
of sample points `P : Finset (EuclideanSpace ℝ (Fin d))`, defined as the union over all simplices
`σ ∈ VR_t(P)` of the convex hull of the vertices of `σ` in `ℝ^d`. -/
def euclideanVietorisRipsRealization {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  ⋃ σ ∈ vietorisRipsComplexAt P t, convexHull ℝ (Subtype.val '' (σ : Set P))

theorem euclideanVietorisRipsRealization_def {d : ℕ}
    (P : Finset (EuclideanSpace ℝ (Fin d))) (t : ℝ) :
    euclideanVietorisRipsRealization P t =
      ⋃ σ ∈ vietorisRipsComplexAt P t, convexHull ℝ (Subtype.val '' (σ : Set P)) := by rfl

@[simp, grind =]
theorem mem_euclideanVietorisRipsRealization_iff {d : ℕ}
    {P : Finset (EuclideanSpace ℝ (Fin d))} {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ euclideanVietorisRipsRealization P t ↔
      ∃ σ ∈ vietorisRipsComplexAt P t, x ∈ convexHull ℝ (Subtype.val '' (σ : Set P)) := by
  simp [euclideanVietorisRipsRealization]

/-! ### 2. Contiguity and Interleaving Structures -/

/-- Two simplicial maps `f, g : SimplicialMap K L` are contiguous if `σ.image f ∪ σ.image g ∈ L`
for every simplex `σ ∈ K`. -/
abbrev AreContiguous {α β : Type*} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (f g : PreAbstractSimplicialComplex.SimplicialMap K L) : Prop :=
  PreAbstractSimplicialComplex.AreContiguous f g

theorem areContiguous_iff {α β : Type*} [DecidableEq β]
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {f g : PreAbstractSimplicialComplex.SimplicialMap K L} :
    AreContiguous f g ↔ ∀ ⦃σ : Finset α⦄, σ ∈ K → σ.image f ∪ σ.image g ∈ L :=
  Iff.rfl

/-- A topological $\delta$-interleaving between `ℝ`-filtered simplicial complexes `K` and `L`
consists of families of simplicial maps `f t : K_t → L_{t+δ}` and `g t : L_t → K_{t+δ}` for
`δ ≥ 0` such that the persistence transition rectangles and `2δ`-shift triangles commute up to
homotopy after passing to geometric realizations. -/
structure InterleavingData {α β : Type*} [DecidableEq α] [DecidableEq β]
    (K : FilteredSimplicialComplex ℝ α) (L : FilteredSimplicialComplex ℝ β) (δ : ℝ) where
  /-- Non-negativity of the interleaving shift `δ ≥ 0`. -/
  nonneg_δ : 0 ≤ δ
  /-- Forward family of simplicial maps `f_t : K_t → L_{t+δ}`. -/
  f : ∀ t : ℝ, PreAbstractSimplicialComplex.SimplicialMap (K.complex t) (L.complex (t + δ))
  /-- Backward family of simplicial maps `g_t : L_t → K_{t+δ}`. -/
  g : ∀ t : ℝ, PreAbstractSimplicialComplex.SimplicialMap (L.complex t) (K.complex (t + δ))
  /-- Rectangular compatibility for `f` up to homotopy on geometric realizations. -/
  comm_f : ∀ ⦃t s : ℝ⦄ (hts : t ≤ s),
    ((L.inclusion (by linarith)).comp (f t)).onVertexComplex.realizationMap.Homotopic
      ((f s).comp (K.inclusion hts)).onVertexComplex.realizationMap
  /-- Rectangular compatibility for `g` up to homotopy on geometric realizations. -/
  comm_g : ∀ ⦃t s : ℝ⦄ (hts : t ≤ s),
    ((K.inclusion (by linarith)).comp (g t)).onVertexComplex.realizationMap.Homotopic
      ((g s).comp (L.inclusion hts)).onVertexComplex.realizationMap
  /-- Triangular compatibility on `K` up to homotopy on geometric realizations. -/
  tri_K : ∀ t : ℝ,
    ((g (t + δ)).comp (f t)).onVertexComplex.realizationMap.Homotopic
      (K.inclusion (by linarith : t ≤ (t + δ) + δ)).onVertexComplex.realizationMap
  /-- Triangular compatibility on `L` up to homotopy on geometric realizations. -/
  tri_L : ∀ t : ℝ,
    ((f (t + δ)).comp (g t)).onVertexComplex.realizationMap.Homotopic
      (L.inclusion (by linarith : t ≤ (t + δ) + δ)).onVertexComplex.realizationMap

/-- Two `ℝ`-filtered simplicial complexes `K` and `L` are $\delta$-interleaved if there exists an
`InterleavingData K L δ`. -/
@[expose] def AreInterleaved {α β : Type*} [DecidableEq α] [DecidableEq β]
    (K : FilteredSimplicialComplex ℝ α) (L : FilteredSimplicialComplex ℝ β) (δ : ℝ) : Prop :=
  Nonempty (InterleavingData K L δ)

theorem areInterleaved_def {α β : Type*} [DecidableEq α] [DecidableEq β]
    (K : FilteredSimplicialComplex ℝ α) (L : FilteredSimplicialComplex ℝ β) (δ : ℝ) :
    AreInterleaved K L δ ↔ Nonempty (InterleavingData K L δ) := by rfl

/-- A combinatorial (contiguity-level) $\delta$-interleaving between `ℝ`-filtered simplicial
complexes `K` and `L` consists of families of simplicial maps `f t : K_t → L_{t+δ}` and
`g t : L_t → K_{t+δ}` for `δ ≥ 0` whose transition rectangles and `2δ`-shift triangles commute up
to simplicial contiguity. -/
structure ContiguousInterleavingData {α β : Type*} [DecidableEq α] [DecidableEq β]
    (K : FilteredSimplicialComplex ℝ α) (L : FilteredSimplicialComplex ℝ β) (δ : ℝ) where
  /-- Non-negativity of the interleaving shift `δ ≥ 0`. -/
  nonneg_δ : 0 ≤ δ
  /-- Forward family of simplicial maps `f_t : K_t → L_{t+δ}`. -/
  f : ∀ t : ℝ, PreAbstractSimplicialComplex.SimplicialMap (K.complex t) (L.complex (t + δ))
  /-- Backward family of simplicial maps `g_t : L_t → K_{t+δ}`. -/
  g : ∀ t : ℝ, PreAbstractSimplicialComplex.SimplicialMap (L.complex t) (K.complex (t + δ))
  /-- Rectangular compatibility for `f` up to simplicial contiguity. -/
  comm_f : ∀ ⦃t s : ℝ⦄ (hts : t ≤ s),
    AreContiguous ((L.inclusion (by linarith)).comp (f t)) ((f s).comp (K.inclusion hts))
  /-- Rectangular compatibility for `g` up to simplicial contiguity. -/
  comm_g : ∀ ⦃t s : ℝ⦄ (hts : t ≤ s),
    AreContiguous ((K.inclusion (by linarith)).comp (g t)) ((g s).comp (L.inclusion hts))
  /-- Triangular compatibility on `K` up to simplicial contiguity. -/
  tri_K : ∀ t : ℝ,
    AreContiguous ((g (t + δ)).comp (f t)) (K.inclusion (by linarith : t ≤ (t + δ) + δ))
  /-- Triangular compatibility on `L` up to simplicial contiguity. -/
  tri_L : ∀ t : ℝ,
    AreContiguous ((f (t + δ)).comp (g t)) (L.inclusion (by linarith : t ≤ (t + δ) + δ))

/-- For `K ≥ 1`, `δ ≥ 0`, and `t ≥ 0`, `t ≤ K * (K * t + δ) + δ`. -/
theorem affine_shift_le_double {K δ t : ℝ} (hK : 1 ≤ K) (hδ : 0 ≤ δ) (ht : 0 ≤ t) :
    t ≤ K * (K * t + δ) + δ := by
  have h1 : t ≤ K * t := by nlinarith
  have h2 : K * t ≤ K * (K * t + δ) := by nlinarith
  linarith

/-- A topological affine `(K, δ)`-interleaving (multiplicative factor `K ≥ 1`, additive shift
`δ ≥ 0`) on non-negative filtration scales `t ≥ 0`, with scale shift `t ↦ K * t + δ` and
round-trip shift `t ↦ K * (K * t + δ) + δ`. When `K = 1`, this recovers additive `δ`-interleaving
on `ℝ≥0`. -/
structure AffineInterleavingData {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : FilteredSimplicialComplex ℝ α) (G : FilteredSimplicialComplex ℝ β) (K δ : ℝ) where
  /-- Multiplicative Lipschitz factor `1 ≤ K`. -/
  one_le_K : 1 ≤ K
  /-- Non-negativity of the additive shift `0 ≤ δ`. -/
  nonneg_δ : 0 ≤ δ
  /-- Forward family `f_t : F_t → G_{K * t + δ}` for `0 ≤ t`. -/
  f : ∀ (t : ℝ), 0 ≤ t →
    PreAbstractSimplicialComplex.SimplicialMap (F.complex t) (G.complex (K * t + δ))
  /-- Backward family `g_t : G_t → F_{K * t + δ}` for `0 ≤ t`. -/
  g : ∀ (t : ℝ), 0 ≤ t →
    PreAbstractSimplicialComplex.SimplicialMap (G.complex t) (F.complex (K * t + δ))
  /-- Rectangular compatibility for `f` up to homotopy on geometric realizations. -/
  comm_f : ∀ ⦃t s : ℝ⦄ (ht : 0 ≤ t) (hs : 0 ≤ s) (hts : t ≤ s),
    ((G.inclusion (by nlinarith)).comp (f t ht)).onVertexComplex.realizationMap.Homotopic
      ((f s hs).comp (F.inclusion hts)).onVertexComplex.realizationMap
  /-- Rectangular compatibility for `g` up to homotopy on geometric realizations. -/
  comm_g : ∀ ⦃t s : ℝ⦄ (ht : 0 ≤ t) (hs : 0 ≤ s) (hts : t ≤ s),
    ((F.inclusion (by nlinarith)).comp (g t ht)).onVertexComplex.realizationMap.Homotopic
      ((g s hs).comp (G.inclusion hts)).onVertexComplex.realizationMap
  /-- Triangular compatibility on `F` up to homotopy on geometric realizations. -/
  tri_F : ∀ (t : ℝ) (ht : 0 ≤ t),
    ((g (K * t + δ) (by nlinarith)).comp (f t ht)).onVertexComplex.realizationMap.Homotopic
      (F.inclusion (affine_shift_le_double one_le_K nonneg_δ ht)).onVertexComplex.realizationMap
  /-- Triangular compatibility on `G` up to homotopy on geometric realizations. -/
  tri_G : ∀ (t : ℝ) (ht : 0 ≤ t),
    ((f (K * t + δ) (by nlinarith)).comp (g t ht)).onVertexComplex.realizationMap.Homotopic
      (G.inclusion (affine_shift_le_double one_le_K nonneg_δ ht)).onVertexComplex.realizationMap

/-- Existence of an affine `(K, δ)`-interleaving on non-negative scales between `F` and `G`. -/
@[expose] def AreAffineInterleaved {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : FilteredSimplicialComplex ℝ α) (G : FilteredSimplicialComplex ℝ β) (K δ : ℝ) : Prop :=
  Nonempty (AffineInterleavingData F G K δ)

theorem areAffineInterleaved_def {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : FilteredSimplicialComplex ℝ α) (G : FilteredSimplicialComplex ℝ β) (K δ : ℝ) :
    AreAffineInterleaved F G K δ ↔ Nonempty (AffineInterleavingData F G K δ) := by rfl

/-- Contiguity-level affine `(K, δ)`-interleaving on non-negative scales `0 ≤ t`. -/
structure ContiguousAffineInterleavingData {α β : Type*} [DecidableEq α] [DecidableEq β]
    (F : FilteredSimplicialComplex ℝ α) (G : FilteredSimplicialComplex ℝ β) (K δ : ℝ) where
  /-- Multiplicative Lipschitz factor `1 ≤ K`. -/
  one_le_K : 1 ≤ K
  /-- Non-negativity of the additive shift `0 ≤ δ`. -/
  nonneg_δ : 0 ≤ δ
  /-- Forward family `f_t : F_t → G_{K * t + δ}` for `0 ≤ t`. -/
  f : ∀ (t : ℝ), 0 ≤ t →
    PreAbstractSimplicialComplex.SimplicialMap (F.complex t) (G.complex (K * t + δ))
  /-- Backward family `g_t : G_t → F_{K * t + δ}` for `0 ≤ t`. -/
  g : ∀ (t : ℝ), 0 ≤ t →
    PreAbstractSimplicialComplex.SimplicialMap (G.complex t) (F.complex (K * t + δ))
  /-- Rectangular compatibility for `f` up to simplicial contiguity. -/
  comm_f : ∀ ⦃t s : ℝ⦄ (ht : 0 ≤ t) (hs : 0 ≤ s) (hts : t ≤ s),
    AreContiguous ((G.inclusion (by nlinarith)).comp (f t ht)) ((f s hs).comp (F.inclusion hts))
  /-- Rectangular compatibility for `g` up to simplicial contiguity. -/
  comm_g : ∀ ⦃t s : ℝ⦄ (ht : 0 ≤ t) (hs : 0 ≤ s) (hts : t ≤ s),
    AreContiguous ((F.inclusion (by nlinarith)).comp (g t ht)) ((g s hs).comp (G.inclusion hts))
  /-- Triangular compatibility on `F` up to simplicial contiguity. -/
  tri_F : ∀ (t : ℝ) (ht : 0 ≤ t),
    AreContiguous ((g (K * t + δ) (by nlinarith)).comp (f t ht))
      (F.inclusion (affine_shift_le_double one_le_K nonneg_δ ht))
  /-- Triangular compatibility on `G` up to simplicial contiguity. -/
  tri_G : ∀ (t : ℝ) (ht : 0 ≤ t),
    AreContiguous ((f (K * t + δ) (by nlinarith)).comp (g t ht))
      (G.inclusion (affine_shift_le_double one_le_K nonneg_δ ht))

/-! ### 3. Matrix Rows, Columns, Normalization Kernels, Barycenters, and Coherence -/

variable {m n d : ℕ}

/-- The $i$-th row vector $r_i \in \mathbb{R}^n$ of a matrix $M \in \mathbb{R}^{m \times n}$. -/
def rowVec (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun j ↦ M i j)

/-- The $j$-th column vector $c_j \in \mathbb{R}^m$ of a matrix $M \in \mathbb{R}^{m \times n}$. -/
def colVec (M : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ M i j)

theorem rowVec_def (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowVec M i = WithLp.toLp 2 (fun j ↦ M i j) := by rfl

theorem colVec_def (M : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colVec M j = WithLp.toLp 2 (fun i ↦ M i j) := by rfl

@[simp, grind =] theorem rowVec_apply (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    rowVec M i j = M i j := by rfl

@[simp, grind =] theorem colVec_apply (M : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) (i : Fin m) :
    colVec M j i = M i j := by rfl

/-- The finite set of row vectors $\mathcal{R} = \{r_1, \dots, r_m\} \subset \mathbb{R}^n$. -/
def rowFinset (M : Matrix (Fin m) (Fin n) ℝ) : Finset (EuclideanSpace ℝ (Fin n)) := by
  classical exact Finset.univ.image (rowVec M)

/-- The finite set of column vectors $\mathcal{C} = \{c_1, \dots, c_n\} \subset \mathbb{R}^m$. -/
def colFinset (M : Matrix (Fin m) (Fin n) ℝ) : Finset (EuclideanSpace ℝ (Fin m)) := by
  classical exact Finset.univ.image (colVec M)

/-- The set of row vectors $\mathcal{R} = \{r_1, \dots, r_m\} \subset \mathbb{R}^n$. -/
def rowSet (M : Matrix (Fin m) (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin n)) := Set.range (rowVec M)

/-- The set of column vectors $\mathcal{C} = \{c_1, \dots, c_n\} \subset \mathbb{R}^m$. -/
def colSet (M : Matrix (Fin m) (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin m)) := Set.range (colVec M)

theorem rowSet_def (M : Matrix (Fin m) (Fin n) ℝ) : rowSet M = Set.range (rowVec M) := by rfl
theorem colSet_def (M : Matrix (Fin m) (Fin n) ℝ) : colSet M = Set.range (colVec M) := by rfl

@[simp] theorem coe_rowFinset (M : Matrix (Fin m) (Fin n) ℝ) :
    (rowFinset M : Set (EuclideanSpace ℝ (Fin n))) = rowSet M := by
  classical simp [rowFinset, rowSet]

@[simp] theorem coe_colFinset (M : Matrix (Fin m) (Fin n) ℝ) :
    (colFinset M : Set (EuclideanSpace ℝ (Fin m))) = colSet M := by
  classical simp [colFinset, colSet]

@[simp, grind =] theorem mem_rowFinset_iff (M : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n)) : r ∈ rowFinset M ↔ ∃ i, rowVec M i = r := by
  classical simp [rowFinset]

@[simp, grind =] theorem mem_colFinset_iff (M : Matrix (Fin m) (Fin n) ℝ)
    (c : EuclideanSpace ℝ (Fin m)) : c ∈ colFinset M ↔ ∃ j, colVec M j = c := by
  classical simp [colFinset]

theorem rowVec_mem_rowFinset (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) :
    rowVec M i ∈ rowFinset M := (mem_rowFinset_iff M _).mpr ⟨i, rfl⟩

theorem colVec_mem_colFinset (M : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    colVec M j ∈ colFinset M := (mem_colFinset_iff M _).mpr ⟨j, rfl⟩

theorem rowVec_mem_rowSet (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) : rowVec M i ∈ rowSet M :=
  ⟨i, rfl⟩

theorem colVec_mem_colSet (M : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : colVec M j ∈ colSet M :=
  ⟨j, rfl⟩

/-- A matrix $M \in \mathbb{R}^{m \times n}$ is entrywise non-negative. -/
@[expose] def IsNonnegMatrix (M : Matrix (Fin m) (Fin n) ℝ) : Prop := ∀ i j, 0 ≤ M i j

/-- A matrix $M \in \mathbb{R}^{m \times n}$ has no zero rows ($r_i \neq 0$ for all $i$). -/
@[expose] def HasNoZeroRows (M : Matrix (Fin m) (Fin n) ℝ) : Prop := ∀ i, rowVec M i ≠ 0

/-- A matrix $M \in \mathbb{R}^{m \times n}$ has no zero columns ($c_j \neq 0$ for all $j$). -/
@[expose] def HasNoZeroCols (M : Matrix (Fin m) (Fin n) ℝ) : Prop := ∀ j, colVec M j ≠ 0

/-- Standing matrix admissibility hypothesis: $M \in \mathbb{R}_+^{m \times n}$ is entrywise
non-negative and has no zero rows and no zero columns. -/
@[expose] def IsAdmissibleMatrix (M : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  IsNonnegMatrix M ∧ HasNoZeroRows M ∧ HasNoZeroCols M

theorem isNonnegMatrix_def (M : Matrix (Fin m) (Fin n) ℝ) :
    IsNonnegMatrix M ↔ ∀ i j, 0 ≤ M i j := by rfl

theorem hasNoZeroRows_def (M : Matrix (Fin m) (Fin n) ℝ) :
    HasNoZeroRows M ↔ ∀ i, rowVec M i ≠ 0 := by rfl

theorem hasNoZeroCols_def (M : Matrix (Fin m) (Fin n) ℝ) :
    HasNoZeroCols M ↔ ∀ j, colVec M j ≠ 0 := by rfl

theorem isAdmissibleMatrix_def (M : Matrix (Fin m) (Fin n) ℝ) :
    IsAdmissibleMatrix M ↔ IsNonnegMatrix M ∧ HasNoZeroRows M ∧ HasNoZeroCols M := by rfl

@[simp, grind =] theorem hasNoZeroRows_iff (M : Matrix (Fin m) (Fin n) ℝ) :
    HasNoZeroRows M ↔ ∀ i, ∃ j, M i j ≠ 0 := by
  refine ⟨fun h i ↦ ?_, fun h i hzero ↦ ?_⟩
  · by_contra hzero; push Not at hzero; exact h i (by ext j; simp [hzero j])
  · rcases h i with ⟨j, hj⟩; exact hj (by simpa using congr_fun (congr_arg WithLp.ofLp hzero) j)

@[simp, grind =] theorem hasNoZeroCols_iff (M : Matrix (Fin m) (Fin n) ℝ) :
    HasNoZeroCols M ↔ ∀ j, ∃ i, M i j ≠ 0 := by
  refine ⟨fun h j ↦ ?_, fun h j hzero ↦ ?_⟩
  · by_contra hzero; push Not at hzero; exact h j (by ext i; simp [hzero i])
  · rcases h j with ⟨i, hi⟩; exact hi (by simpa using congr_fun (congr_arg WithLp.ofLp hzero) i)

/-- A weight vector $w \in \mathbb{R}^d$ lies in the probability simplex $\Delta^{d-1}$ if
$w_j \ge 0$ for all $j$ and $\sum_j w_j = 1$, matching Mathlib's canonical
`Convexity.StdSimplex ℝ (Fin d)`. -/
@[expose] def IsProbVec (w : Fin d → ℝ) : Prop :=
  (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1

theorem isProbVec_def (w : Fin d → ℝ) :
    IsProbVec w ↔ (∀ j, 0 ≤ w j) ∧ ∑ j, w j = 1 := by rfl

/-- Exact identification of `IsProbVec` with the range of Mathlib's canonical
`Convexity.StdSimplex ℝ (Fin d)`. -/
theorem isProbVec_iff_mem_range_stdSimplex (w : Fin d → ℝ) :
    IsProbVec w ↔
      w ∈ Set.range (fun s : Convexity.StdSimplex ℝ (Fin d) ↦ (s.weights : Fin d → ℝ)) := by
  rw [Convexity.StdSimplex.range_toFun_comp_weights]
  simp [IsProbVec]

theorem isProbVec_single [DecidableEq (Fin d)] (i : Fin d) :
    IsProbVec (Pi.single i (1 : ℝ)) := by
  refine ⟨fun j ↦ ?_, by simp⟩
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_eq_of_ne h]

/-- The non-negative non-zero cone $\mathbb{R}_+^d \setminus \{0\}$ in $\mathbb{R}^d$. -/
@[expose] def NonnegNonzeroVec (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | (∀ j, 0 ≤ x j) ∧ x ≠ 0}

theorem nonnegNonzeroVec_def (d : ℕ) :
    NonnegNonzeroVec d = {x | (∀ j, 0 ≤ x j) ∧ x ≠ 0} := by rfl

@[simp, grind =] theorem mem_nonnegNonzeroVec_iff (x : EuclideanSpace ℝ (Fin d)) :
    x ∈ NonnegNonzeroVec d ↔ (∀ j, 0 ≤ x j) ∧ x ≠ 0 := by rfl

theorem rowVec_mem_nonnegNonzeroVec {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (i : Fin m) : rowVec M i ∈ NonnegNonzeroVec n :=
  ⟨fun j ↦ hM.1 i j, hM.2.1 i⟩

theorem colVec_mem_nonnegNonzeroVec {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (j : Fin n) : colVec M j ∈ NonnegNonzeroVec m :=
  ⟨fun i ↦ hM.1 i j, hM.2.2 j⟩

/-- A normalization kernel $\sigma : \mathbb{R}_+^d \setminus \{0\} \to \Delta^{d-1}$ is a function
that is continuous on $\mathbb{R}_+^d \setminus \{0\}$ and maps every non-negative non-zero vector
into the probability simplex $\Delta^{d-1}$ (`Convexity.StdSimplex ℝ (Fin d)`). -/
structure NormalizationKernel (d : ℕ) where
  /-- The underlying function mapping a vector in $\mathbb{R}^d$ to a weight vector. -/
  toFun : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)
  /-- Every non-negative non-zero vector is mapped into $\Delta^{d-1}$. -/
  isProbVec' :
    ∀ ⦃x : EuclideanSpace ℝ (Fin d)⦄, x ∈ NonnegNonzeroVec d → IsProbVec (toFun x)
  /-- Continuity on $\mathbb{R}_+^d \setminus \{0\}$. -/
  continuousOn' : ContinuousOn toFun (NonnegNonzeroVec d)

instance instCoeFunNormalizationKernel :
    CoeFun (NormalizationKernel d) (fun _ ↦ EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) :=
  ⟨NormalizationKernel.toFun⟩

@[ext] theorem NormalizationKernel.ext {σ₁ σ₂ : NormalizationKernel d} (h : ∀ x, σ₁ x = σ₂ x) :
    σ₁ = σ₂ := by cases σ₁; cases σ₂; congr; exact funext h

theorem NormalizationKernel.isProbVec (σ : NormalizationKernel d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ NonnegNonzeroVec d) :
    IsProbVec (σ x) := σ.isProbVec' hx

theorem NormalizationKernel.continuousOn (σ : NormalizationKernel d) :
    ContinuousOn σ (NonnegNonzeroVec d) := σ.continuousOn'

theorem NormalizationKernel.weight_nonneg (σ : NormalizationKernel d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ NonnegNonzeroVec d) (j : Fin d) : 0 ≤ σ x j :=
  (σ.isProbVec hx).1 j

theorem NormalizationKernel.sum_weight_eq_one (σ : NormalizationKernel d)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ NonnegNonzeroVec d) : ∑ j : Fin d, σ x j = 1 :=
  (σ.isProbVec hx).2

/-- The row-weight matrix $W \in \mathbb{R}^{m \times n}$ with $W_{i,\cdot} = \sigma_R(r_i)$. -/
def rowWeightMatrix (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n) :
    Matrix (Fin m) (Fin n) ℝ := fun i j ↦ σR (rowVec M i) j

/-- The column-weight matrix $V \in \mathbb{R}^{n \times m}$ with $V_{j,\cdot} = \sigma_C(c_j)$. -/
def colWeightMatrix (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m) :
    Matrix (Fin n) (Fin m) ℝ := fun j i ↦ σC (colVec M j) i

/-- The row-weight space $\mathcal{W} = \{w^{(1)}, \dots, w^{(m)}\} \subset \Delta^{n-1}$. -/
def rowWeightSet (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n) : Set (Fin n → ℝ) :=
  Set.range (rowWeightMatrix M σR)

/-- The column-weight space $\mathcal{V} = \{v^{(1)}, \dots, v^{(n)}\} \subset \Delta^{m-1}$. -/
def colWeightSet (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m) : Set (Fin m → ℝ) :=
  Set.range (colWeightMatrix M σC)

theorem rowWeightMatrix_def (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n) :
    rowWeightMatrix M σR = fun i j ↦ σR (rowVec M i) j := by rfl

theorem colWeightMatrix_def (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m) :
    colWeightMatrix M σC = fun j i ↦ σC (colVec M j) i := by rfl

@[simp, grind =] theorem rowWeightMatrix_apply (M : Matrix (Fin m) (Fin n) ℝ)
    (σR : NormalizationKernel n) (i : Fin m) (j : Fin n) :
    rowWeightMatrix M σR i j = σR (rowVec M i) j := by rfl

@[simp, grind =] theorem colWeightMatrix_apply (M : Matrix (Fin m) (Fin n) ℝ)
    (σC : NormalizationKernel m) (j : Fin n) (i : Fin m) :
    colWeightMatrix M σC j i = σC (colVec M j) i := by rfl

theorem rowWeightSet_def (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n) :
    rowWeightSet M σR = Set.range (rowWeightMatrix M σR) := by rfl

theorem colWeightSet_def (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m) :
    colWeightSet M σC = Set.range (colWeightMatrix M σC) := by rfl

theorem rowWeightMatrix_isProbVec {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (σR : NormalizationKernel n) (i : Fin m) :
    IsProbVec (rowWeightMatrix M σR i) :=
  σR.isProbVec (rowVec_mem_nonnegNonzeroVec hM i)

theorem colWeightMatrix_isProbVec {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (σC : NormalizationKernel m) (j : Fin n) :
    IsProbVec (colWeightMatrix M σC j) :=
  σC.isProbVec (colVec_mem_nonnegNonzeroVec hM j)

theorem rowWeightMatrix_nonneg {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (σR : NormalizationKernel n) (i : Fin m) (j : Fin n) :
    0 ≤ rowWeightMatrix M σR i j :=
  σR.weight_nonneg (rowVec_mem_nonnegNonzeroVec hM i) j

theorem colWeightMatrix_nonneg {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (σC : NormalizationKernel m) (j : Fin n) (i : Fin m) :
    0 ≤ colWeightMatrix M σC j i :=
  σC.weight_nonneg (colVec_mem_nonnegNonzeroVec hM j) i

theorem sum_rowWeightMatrix_eq_one {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (σR : NormalizationKernel n) (i : Fin m) :
    ∑ j : Fin n, rowWeightMatrix M σR i j = 1 :=
  σR.sum_weight_eq_one (rowVec_mem_nonnegNonzeroVec hM i)

theorem sum_colWeightMatrix_eq_one {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : IsAdmissibleMatrix M) (σC : NormalizationKernel m) (j : Fin n) :
    ∑ i : Fin m, colWeightMatrix M σC j i = 1 :=
  σC.sum_weight_eq_one (colVec_mem_nonnegNonzeroVec hM j)

/-- The convex hull $\mathrm{conv}(\mathcal{R}) \subset \mathbb{R}^n$ of the row vectors of $M$. -/
def rowConvexHull (M : Matrix (Fin m) (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  convexHull ℝ (rowSet M)

/-- The convex hull $\mathrm{conv}(\mathcal{C}) \subset \mathbb{R}^m$ of the column vectors of
$M$. -/
def colConvexHull (M : Matrix (Fin m) (Fin n) ℝ) : Set (EuclideanSpace ℝ (Fin m)) :=
  convexHull ℝ (colSet M)

theorem rowConvexHull_def (M : Matrix (Fin m) (Fin n) ℝ) :
    rowConvexHull M = convexHull ℝ (rowSet M) := by rfl

theorem colConvexHull_def (M : Matrix (Fin m) (Fin n) ℝ) :
    colConvexHull M = convexHull ℝ (colSet M) := by rfl

/-- The Fréchet mean objective $\mu \mapsto \sum_{j=1}^n w_j^{(i)} \|\mu - c_j\|_2^2$ for row
$i$. -/
def rowFrechetObjective (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (i : Fin m) (μ : EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ j : Fin n, rowWeightMatrix M σR i j * ‖μ - colVec M j‖ ^ 2

/-- The Fréchet mean objective $\mu \mapsto \sum_{i=1}^m v_i^{(j)} \|\mu - r_i\|_2^2$ for column
$j$. -/
def colFrechetObjective (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m)
    (j : Fin n) (μ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin m, colWeightMatrix M σC j i * ‖μ - rowVec M i‖ ^ 2

theorem rowFrechetObjective_def (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (i : Fin m) (μ : EuclideanSpace ℝ (Fin m)) :
    rowFrechetObjective M σR i μ =
      ∑ j : Fin n, rowWeightMatrix M σR i j * ‖μ - colVec M j‖ ^ 2 := by rfl

theorem colFrechetObjective_def (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m)
    (j : Fin n) (μ : EuclideanSpace ℝ (Fin n)) :
    colFrechetObjective M σC j μ =
      ∑ i : Fin m, colWeightMatrix M σC j i * ‖μ - rowVec M i‖ ^ 2 := by rfl

/-- The closed-form row barycenter $\phi(r_i) = \sum_{j=1}^n w_j^{(i)} c_j = w^{(i)} M^T$. -/
def rowBarycenter (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (i : Fin m) : EuclideanSpace ℝ (Fin m) :=
  ∑ j : Fin n, rowWeightMatrix M σR i j • colVec M j

/-- The closed-form column barycenter $\psi(c_j) = \sum_{i=1}^m v_i^{(j)} r_i = v^{(j)} M$. -/
def colBarycenter (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m)
    (j : Fin n) : EuclideanSpace ℝ (Fin n) :=
  ∑ i : Fin m, colWeightMatrix M σC j i • rowVec M i

theorem rowBarycenter_def (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n) (i : Fin m) :
    rowBarycenter M σR i = ∑ j : Fin n, rowWeightMatrix M σR i j • colVec M j := by rfl

theorem colBarycenter_def (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m) (j : Fin n) :
    colBarycenter M σC j = ∑ i : Fin m, colWeightMatrix M σC j i • rowVec M i := by rfl

/-- Closed-form matrix product identity $\phi(r_i) = w^{(i)} M^T$ in coordinates. -/
@[simp, grind =] theorem rowBarycenter_apply (M : Matrix (Fin m) (Fin n) ℝ)
    (σR : NormalizationKernel n) (i k : Fin m) :
    rowBarycenter M σR i k = (rowWeightMatrix M σR * Mᵀ) i k := by
  simp [rowBarycenter, Matrix.mul_apply]

/-- Closed-form matrix product identity $\psi(c_j) = v^{(j)} M$ in coordinates. -/
@[simp, grind =] theorem colBarycenter_apply (M : Matrix (Fin m) (Fin n) ℝ)
    (σC : NormalizationKernel m) (j l : Fin n) :
    colBarycenter M σC j l = (colWeightMatrix M σC * M) j l := by
  simp [colBarycenter, Matrix.mul_apply]

/-- Linear extension of $\phi$ on barycentric weight vectors:
$\alpha \mapsto \sum_{i=1}^m \alpha_i \phi(r_i)$. -/
def phiLinearExt (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (α : Fin m → ℝ) : EuclideanSpace ℝ (Fin m) :=
  ∑ i : Fin m, α i • rowBarycenter M σR i

/-- Linear extension of $\psi$ on barycentric weight vectors:
$\beta \mapsto \sum_{j=1}^n \beta_j \psi(c_j)$. -/
def psiLinearExt (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m)
    (β : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) :=
  ∑ j : Fin n, β j • colBarycenter M σC j

theorem phiLinearExt_def (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (α : Fin m → ℝ) : phiLinearExt M σR α = ∑ i : Fin m, α i • rowBarycenter M σR i := by rfl

theorem psiLinearExt_def (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m)
    (β : Fin n → ℝ) : psiLinearExt M σC β = ∑ j : Fin n, β j • colBarycenter M σC j := by rfl

@[simp] theorem phiLinearExt_single (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (i : Fin m) : phiLinearExt M σR (Pi.single i 1) = rowBarycenter M σR i := by
  classical simp [phiLinearExt, Pi.single_apply]

@[simp] theorem psiLinearExt_single (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m)
    (j : Fin n) : psiLinearExt M σC (Pi.single j 1) = colBarycenter M σC j := by
  classical simp [psiLinearExt, Pi.single_apply]

/-- A genuine affine extension $\phi : \mathrm{conv}(\mathcal{R}) \to \mathrm{conv}(\mathcal{C})$
of the row barycenter map $\tilde\phi$, mapping every convex combination $\sum_i \alpha_i r_i$
to $\sum_i \alpha_i \tilde\phi(r_i)$. -/
@[expose] def IsAffineRowBarycenterExt (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ α : Fin m → ℝ, IsProbVec α →
    φ (∑ i : Fin m, α i • rowVec M i) = phiLinearExt M σR α

/-- A genuine affine extension $\psi : \mathrm{conv}(\mathcal{C}) \to \mathrm{conv}(\mathcal{R})$
of the column barycenter map $\tilde\psi$, mapping every convex combination $\sum_j \beta_j c_j$
to $\sum_j \beta_j \tilde\psi(c_j)$. -/
@[expose] def IsAffineColBarycenterExt (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m)
    (ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ β : Fin n → ℝ, IsProbVec β →
    ψ (∑ j : Fin n, β j • colVec M j) = psiLinearExt M σC β

theorem isAffineRowBarycenterExt_def (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    IsAffineRowBarycenterExt M σR φ ↔
      ∀ α : Fin m → ℝ, IsProbVec α →
        φ (∑ i : Fin m, α i • rowVec M i) = phiLinearExt M σR α := by rfl

theorem isAffineColBarycenterExt_def (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m)
    (ψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)) :
    IsAffineColBarycenterExt M σC ψ ↔
      ∀ β : Fin n → ℝ, IsProbVec β →
        ψ (∑ j : Fin n, β j • colVec M j) = psiLinearExt M σC β := by rfl

/-- The barycentric round-trip $\psi \circ \phi(r_i) = \sum_{j=1}^n w_j^{(i)} \psi(c_j)$. -/
def rowRoundtrip (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (i : Fin m) : EuclideanSpace ℝ (Fin n) :=
  psiLinearExt M σC (rowWeightMatrix M σR i)

/-- The barycentric round-trip $\phi \circ \psi(c_j) = \sum_{i=1}^m v_i^{(j)} \phi(r_i)$. -/
def colRoundtrip (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (j : Fin n) : EuclideanSpace ℝ (Fin m) :=
  phiLinearExt M σR (colWeightMatrix M σC j)

theorem rowRoundtrip_def (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (i : Fin m) :
    rowRoundtrip M σR σC i = ∑ j : Fin n, rowWeightMatrix M σR i j • colBarycenter M σC j := by rfl

theorem colRoundtrip_def (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (j : Fin n) :
    colRoundtrip M σR σC j = ∑ i : Fin m, colWeightMatrix M σC j i • rowBarycenter M σR i := by rfl

/-- The Fréchet variance $\mathrm{Var}_{\mathcal{R}}(r_i) =
\sum_{j=1}^n w_j^{(i)} \|\phi(r_i) - c_j\|_2^2$ of row $i$. -/
def rowFrechetVar (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n) (i : Fin m) : ℝ :=
  ∑ j : Fin n, rowWeightMatrix M σR i j * ‖rowBarycenter M σR i - colVec M j‖ ^ 2

/-- The Fréchet variance $\mathrm{Var}_{\mathcal{C}}(c_j) =
\sum_{i=1}^m v_i^{(j)} \|\psi(c_j) - r_i\|_2^2$ of column $j$. -/
def colFrechetVar (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m) (j : Fin n) : ℝ :=
  ∑ i : Fin m, colWeightMatrix M σC j i * ‖colBarycenter M σC j - rowVec M i‖ ^ 2

theorem rowFrechetVar_def (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n) (i : Fin m) :
    rowFrechetVar M σR i =
      ∑ j : Fin n, rowWeightMatrix M σR i j * ‖rowBarycenter M σR i - colVec M j‖ ^ 2 := by rfl

theorem colFrechetVar_def (M : Matrix (Fin m) (Fin n) ℝ) (σC : NormalizationKernel m) (j : Fin n) :
    colFrechetVar M σC j =
      ∑ i : Fin m, colWeightMatrix M σC j i * ‖colBarycenter M σC j - rowVec M i‖ ^ 2 := by rfl

/-- A matrix $M$ is $\epsilon$-local if $\mathrm{Var}_{\mathcal{R}}(r_i) \le \epsilon$ and
$\mathrm{Var}_{\mathcal{C}}(c_j) \le \epsilon$ for all $i, j$. -/
@[expose] def IsEpsLocal (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (ε : ℝ) : Prop :=
  (∀ i, rowFrechetVar M σR i ≤ ε) ∧ (∀ j, colFrechetVar M σC j ≤ ε)

theorem isEpsLocal_def (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (ε : ℝ) :
    IsEpsLocal M σR σC ε ↔
      (∀ i, rowFrechetVar M σR i ≤ ε) ∧ (∀ j, colFrechetVar M σC j ≤ ε) := by rfl

/-- The covering $\mathrm{Cov}_{\mathcal{R}}(r_i) =
\sum_{j=1}^n w_j^{(i)} \|r_i - \psi(c_j)\|_2^2$ of row $i$. -/
def rowCovering (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (i : Fin m) : ℝ :=
  ∑ j : Fin n, rowWeightMatrix M σR i j * ‖rowVec M i - colBarycenter M σC j‖ ^ 2

/-- The covering $\mathrm{Cov}_{\mathcal{C}}(c_j) =
\sum_{i=1}^m v_i^{(j)} \|c_j - \phi(r_i)\|_2^2$ of column $j$. -/
def colCovering (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (j : Fin n) : ℝ :=
  ∑ i : Fin m, colWeightMatrix M σC j i * ‖colVec M j - rowBarycenter M σR i‖ ^ 2

theorem rowCovering_def (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (i : Fin m) :
    rowCovering M σR σC i =
      ∑ j : Fin n, rowWeightMatrix M σR i j * ‖rowVec M i - colBarycenter M σC j‖ ^ 2 := by rfl

theorem colCovering_def (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (j : Fin n) :
    colCovering M σR σC j =
      ∑ i : Fin m, colWeightMatrix M σC j i * ‖colVec M j - rowBarycenter M σR i‖ ^ 2 := by rfl

/-- A matrix $M$ is $\epsilon$-covered if $\mathrm{Cov}_{\mathcal{R}}(r_i) \le \epsilon$ and
$\mathrm{Cov}_{\mathcal{C}}(c_j) \le \epsilon$ for all $i, j$. -/
@[expose] def IsEpsCovered (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (ε : ℝ) : Prop :=
  (∀ i, rowCovering M σR σC i ≤ ε) ∧ (∀ j, colCovering M σR σC j ≤ ε)

theorem isEpsCovered_def (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (ε : ℝ) :
    IsEpsCovered M σR σC ε ↔
      (∀ i, rowCovering M σR σC i ≤ ε) ∧ (∀ j, colCovering M σR σC j ≤ ε) := by rfl

/-- A matrix $M$ is $\epsilon$-coherent if it is both $\epsilon$-local and $\epsilon$-covered. -/
@[expose] def IsEpsCoherent (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (ε : ℝ) : Prop :=
  IsEpsLocal M σR σC ε ∧ IsEpsCovered M σR σC ε

theorem isEpsCoherent_def (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (ε : ℝ) :
    IsEpsCoherent M σR σC ε ↔ IsEpsLocal M σR σC ε ∧ IsEpsCovered M σR σC ε := by rfl

/-- The linearly extended barycentric maps $\phi$ and $\psi$ are $K$-Lipschitz on convex
combinations of rows and columns. In `CoherentMatrices`, this is proved equivalent (for `K : ℝ≥0`)
to the existence of genuine `K`-Lipschitz affine extensions on `rowConvexHull M` and
`colConvexHull M`. -/
@[expose] def IsBarycentricLipschitz (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (K : ℝ) : Prop :=
  (∀ α₁ : Fin m → ℝ, IsProbVec α₁ → ∀ α₂ : Fin m → ℝ, IsProbVec α₂ →
    ‖phiLinearExt M σR α₁ - phiLinearExt M σR α₂‖ ≤
      K * ‖(∑ i : Fin m, α₁ i • rowVec M i) - ∑ i : Fin m, α₂ i • rowVec M i‖) ∧
  (∀ β₁ : Fin n → ℝ, IsProbVec β₁ → ∀ β₂ : Fin n → ℝ, IsProbVec β₂ →
    ‖psiLinearExt M σC β₁ - psiLinearExt M σC β₂‖ ≤
      K * ‖(∑ j : Fin n, β₁ j • colVec M j) - ∑ j : Fin n, β₂ j • colVec M j‖)

/-- The linearly extended barycentric maps $\phi$ and $\psi$ are $1$-Lipschitz. -/
@[expose] def IsBarycentricOneLipschitz (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) : Prop := IsBarycentricLipschitz M σR σC 1

theorem isBarycentricLipschitz_def (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) (K : ℝ) :
    IsBarycentricLipschitz M σR σC K ↔
      (∀ α₁ : Fin m → ℝ, IsProbVec α₁ → ∀ α₂ : Fin m → ℝ, IsProbVec α₂ →
        ‖phiLinearExt M σR α₁ - phiLinearExt M σR α₂‖ ≤
          K * ‖(∑ i : Fin m, α₁ i • rowVec M i) - ∑ i : Fin m, α₂ i • rowVec M i‖) ∧
      (∀ β₁ : Fin n → ℝ, IsProbVec β₁ → ∀ β₂ : Fin n → ℝ, IsProbVec β₂ →
        ‖psiLinearExt M σC β₁ - psiLinearExt M σC β₂‖ ≤
          K * ‖(∑ j : Fin n, β₁ j • colVec M j) - ∑ j : Fin n, β₂ j • colVec M j‖) := by rfl

theorem isBarycentricOneLipschitz_def (M : Matrix (Fin m) (Fin n) ℝ) (σR : NormalizationKernel n)
    (σC : NormalizationKernel m) :
    IsBarycentricOneLipschitz M σR σC ↔ IsBarycentricLipschitz M σR σC 1 := by rfl

end Papers.arxiv_2606_02841

end
