module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Garett Cunningham, Daniel Zach, Stefan
   Friedl, "Formalizing Abstract Simplicial Complexes & Stellar Subdivisions in Lean",
   arXiv:2607.10216 (v1), https://arxiv.org/abs/2607.10216. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.Combinatorics.Graph.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Maps
public import TauCeti.AlgebraicTopology.SimplicialComplex.Simplex.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Foundational Constructions, Morphisms, Isomorphisms, and Coercions

This module formalizes the foundational constructions of Section 2 and Section 2.1 of
Garett Cunningham, Daniel Zach, and Stefan Friedl, *Formalizing Abstract Simplicial Complexes &
Stellar Subdivisions in Lean* (`arXiv:2607.10216v1`), under standard Lean axioms on Mathlib's
canonical `PreAbstractSimplicialComplex` carrier, TauCeti's `SimplicialMap`, and PaperLib's
`PreAbstractSimplicialComplex.vertices` and `PreAbstractSimplicialComplex.oneSkeleton`.

## Main declarations

- `Papers.arxiv_2607_10216.vertices_eq`, `vertices_setOf`, `subset_vertices_of_mem`,
  `notMem_face_of_notMem_vertices`: union, existential, and face-containment characterizations of
  `PreAbstractSimplicialComplex.vertices`
  (`PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity`).
- `Papers.arxiv_2607_10216.ofGeometric`, `ofAbstract`, `ofAbstract_ofGeometric_id`,
  `ofGeometric_ofAbstract_id`: conversions between geometric and abstract simplicial complexes.
- `Papers.arxiv_2607_10216.graphOfAbstract`, `adj_graphOfAbstract_iff_oneSkeleton_adj`:
  conversion from an abstract simplicial complex to a multigraph `Graph E (Finset E)`, connected to
  `PreAbstractSimplicialComplex.oneSkeleton`
  (`PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex`).
- `Papers.arxiv_2607_10216.faceDim`, `dim`: integer-valued face and finite-complex dimension
  with `-1` convention on the empty complex.
- `Papers.arxiv_2607_10216.IsSimplicialIso`, `SimplicialIso`, `monusShiftedSimplex`,
  `monusZeroSimplex`, `monusSimplicialIso`: propositional and bundled vertex-restricted
  simplicial isomorphisms and the non-bijective ambient monus isomorphism on `ℕ`.
- `Papers.arxiv_2607_10216.SimplicialCoe`, `simplicialCoe_union`: vertex-injective simplicial
  coercions and distributivity over unions.

## Source correspondence

- `main.tex`, `arXiv:2607.10216v1` (Section 2 and Section 2.1, lines 155–325):
  - Lines 176–186: `PreAbstractSimplicialComplex.vertices` (`Contiguity`), `vertices_eq`,
    `vertices_setOf`.
  - Lines 190–205: `ofGeometric`, `ofAbstract`, `ofAbstract_ofGeometric_id`,
    `ofGeometric_ofAbstract_id`.
  - Lines 221–237: `faceDim`, `dim`,
    `PreAbstractSimplicialComplex.oneSkeleton` (`CliqueComplex`), `graphOfAbstract`.
  - Lines 239–300: `IsSimplicialIso`, `SimplicialIso`,
    `monusShiftedSimplex`, `monusZeroSimplex`, `monusSimplicialIso`.
  - Lines 302–322: `SimplicialCoe`, `simplicialCoe_union`.

## Formalization Notes

- `dim` (`main.tex:223-226`) is defined using `K.faces.Finite` (defaulting to `-1` outside
  finite-face complexes) rather than a `[Fintype K.faces]` typeclass argument, remaining
  mathematically equivalent on finite complexes while avoiding `Fintype` synthesis diamonds.
-/

public section

namespace Papers.arxiv_2607_10216

open Finset PreAbstractSimplicialComplex Set

section Vertices

variable {E F : Type*}

/-- Every face `s ∈ K` has underlying set contained in `K.vertices`. -/
theorem subset_vertices_of_mem {K : PreAbstractSimplicialComplex E} {s : Finset E}
    (hs : s ∈ K) : (s : Set E) ⊆ K.vertices :=
  fun _ hx ↦ mem_vertices_of_mem hs hx

/-- Any element outside `K.vertices` avoids every face of `K`. -/
theorem notMem_face_of_notMem_vertices {K : PreAbstractSimplicialComplex E} {s : Finset E}
    {x : E} (hx : x ∉ K.vertices) (hs : s ∈ K) : x ∉ s :=
  notMem_of_singleton_notMem hx hs

/-- The vertex set equals the union of all faces viewed as subsets of the ambient type. -/
theorem vertices_eq (K : PreAbstractSimplicialComplex E) :
    K.vertices = ⋃ s ∈ K.faces, (s : Set E) := by
  ext x
  simp only [mem_vertices, Set.mem_iUnion, Finset.mem_coe]
  exact ⟨fun hx ↦ ⟨{x}, hx, Finset.mem_singleton_self x⟩,
    fun ⟨s, hs, hx⟩ ↦ singleton_mem_of_mem hs hx⟩

/-- The vertex set equals `{x | ∃ s ∈ K, x ∈ s}`. -/
theorem vertices_setOf (K : PreAbstractSimplicialComplex E) :
    K.vertices = {x | ∃ s ∈ K, x ∈ s} := by
  ext x
  simp only [mem_vertices, Set.mem_ofPred_eq]
  exact ⟨fun hx ↦ ⟨{x}, hx, Finset.mem_singleton_self x⟩,
    fun ⟨s, hs, hx⟩ ↦ singleton_mem_of_mem hs hx⟩

@[scoped simp]
theorem vertices_sup (K L : PreAbstractSimplicialComplex E) :
    (K ⊔ L).vertices = K.vertices ∪ L.vertices := by
  rfl

@[scoped simp]
theorem vertices_inf (K L : PreAbstractSimplicialComplex E) :
    (K ⊓ L).vertices = K.vertices ∩ L.vertices := by
  rfl

@[scoped simp]
theorem vertices_simplex (s : Finset E) :
    (simplex s).vertices = (s : Set E) := by
  ext x
  simp [mem_vertices]

@[scoped simp]
theorem vertices_map [DecidableEq F] (K : PreAbstractSimplicialComplex E) (f : E → F) :
    (K.map f).vertices = f '' K.vertices := by
  ext y
  simp only [mem_vertices, mem_map_iff, Set.mem_image]
  constructor
  · rintro ⟨s, hs, hsf⟩
    have hy : y ∈ s.image f := hsf ▸ Finset.mem_singleton_self y
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨x, singleton_mem_of_mem hs hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨{x}, hx, Finset.image_singleton f x⟩

end Vertices

section GeometricAndGraphs

variable {𝕜 E : Type*}

/-- Forget the geometric data of a `Geometry.SimplicialComplex` to obtain its underlying
abstract simplicial complex. -/
@[expose]
def ofGeometric [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (K : Geometry.SimplicialComplex 𝕜 E) : PreAbstractSimplicialComplex E :=
  K.toPreAbstractSimplicialComplex

lemma ofGeometric_def [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (K : Geometry.SimplicialComplex 𝕜 E) :
    ofGeometric K = K.toPreAbstractSimplicialComplex :=
  rfl

@[simp, grind =]
theorem faces_ofGeometric [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (K : Geometry.SimplicialComplex 𝕜 E) : (ofGeometric K).faces = K.faces :=
  rfl

@[simp, grind =]
theorem mem_ofGeometric [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
    {K : Geometry.SimplicialComplex 𝕜 E} {s : Finset E} :
    s ∈ ofGeometric K ↔ s ∈ K.faces :=
  Iff.rfl

/-- Equip an abstract simplicial complex with affine-independence and convex-hull intersection
witnesses to obtain a `Geometry.SimplicialComplex`. -/
@[expose]
def ofAbstract [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (K : PreAbstractSimplicialComplex E)
    (indep : ∀ {s}, s ∈ K.faces → AffineIndependent 𝕜 ((↑) : s → E))
    (inter_subset_convexHull : ∀ {s t}, s ∈ K.faces → t ∈ K.faces →
      convexHull 𝕜 (s : Set E) ∩ convexHull 𝕜 (t : Set E) ⊆
        convexHull 𝕜 (s ∩ t : Set E)) :
    Geometry.SimplicialComplex 𝕜 E :=
  ⟨K, indep, inter_subset_convexHull⟩

lemma ofAbstract_def [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (K : PreAbstractSimplicialComplex E)
    (indep : ∀ {s}, s ∈ K.faces → AffineIndependent 𝕜 ((↑) : s → E))
    (inter_subset_convexHull : ∀ {s t}, s ∈ K.faces → t ∈ K.faces →
      convexHull 𝕜 (s : Set E) ∩ convexHull 𝕜 (t : Set E) ⊆
        convexHull 𝕜 (s ∩ t : Set E)) :
    ofAbstract K indep inter_subset_convexHull = ⟨K, indep, inter_subset_convexHull⟩ :=
  rfl

@[simp, grind =]
theorem faces_ofAbstract [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (K : PreAbstractSimplicialComplex E)
    (indep : ∀ {s}, s ∈ K.faces → AffineIndependent 𝕜 ((↑) : s → E))
    (inter_subset_convexHull : ∀ {s t}, s ∈ K.faces → t ∈ K.faces →
      convexHull 𝕜 (s : Set E) ∩ convexHull 𝕜 (t : Set E) ⊆
        convexHull 𝕜 (s ∩ t : Set E)) :
    (ofAbstract K indep inter_subset_convexHull).faces = K.faces :=
  rfl

/-- Reconstructing a geometric simplicial complex from its underlying abstract simplicial complex
recovers the original complex. -/
@[simp]
theorem ofAbstract_ofGeometric_id [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (K : Geometry.SimplicialComplex 𝕜 E) :
    ofAbstract (ofGeometric K) K.indep K.inter_subset_convexHull = K :=
  rfl

/-- Forgetting the geometric witnesses of `ofAbstract` recovers the original abstract complex. -/
@[simp]
theorem ofGeometric_ofAbstract_id [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
    (K : PreAbstractSimplicialComplex E)
    (indep : ∀ {s}, s ∈ K.faces → AffineIndependent 𝕜 ((↑) : s → E))
    (inter_subset_convexHull : ∀ {s t}, s ∈ K.faces → t ∈ K.faces →
      convexHull 𝕜 (s : Set E) ∩ convexHull 𝕜 (t : Set E) ⊆
        convexHull 𝕜 (s ∩ t : Set E)) :
    ofGeometric (ofAbstract K indep inter_subset_convexHull) = K :=
  rfl

/-- Convert an abstract simplicial complex `K` into a `Graph E (Finset E)` whose vertex set is
`K.vertices` and whose edges are the 1-dimensional faces `{u, v} ∈ K` with `u ≠ v`. -/
def graphOfAbstract (K : PreAbstractSimplicialComplex E) : Graph E (Finset E) where
  vertexSet := K.vertices
  IsLink e u v := e ∈ K ∧ u ≠ v ∧ ∀ z, z ∈ e ↔ z = u ∨ z = v
  edgeSet := {e | ∃ u v, e ∈ K ∧ u ≠ v ∧ ∀ z, z ∈ e ↔ z = u ∨ z = v}
  isLink_symm := by
    intro e _
    exact ⟨fun u v ⟨he, hne, hmem⟩ ↦ ⟨he, hne.symm, fun z ↦ (hmem z).trans or_comm⟩⟩
  eq_or_eq_of_isLink_of_isLink := by
    intro e x y v w h₁ h₂
    exact (h₂.2.2 x).mp ((h₁.2.2 x).mpr (Or.inl rfl))
  edge_mem_iff_exists_isLink _ := Iff.rfl
  left_mem_of_isLink := by
    intro e x y h
    exact singleton_mem_of_mem h.1 ((h.2.2 x).mpr (Or.inl rfl))

@[simp, grind =]
theorem vertexSet_graphOfAbstract (K : PreAbstractSimplicialComplex E) :
    (graphOfAbstract K).vertexSet = K.vertices := by
  rfl

@[simp, grind =]
theorem isLink_graphOfAbstract_iff [DecidableEq E] {K : PreAbstractSimplicialComplex E}
    {e : Finset E} {u v : E} :
    (graphOfAbstract K).IsLink e u v ↔ e ∈ K ∧ u ≠ v ∧ e = {u, v} := by
  change (e ∈ K ∧ u ≠ v ∧ ∀ z, z ∈ e ↔ z = u ∨ z = v) ↔ e ∈ K ∧ u ≠ v ∧ e = {u, v}
  constructor
  · rintro ⟨he, hne, hmem⟩
    refine ⟨he, hne, ?_⟩
    ext z
    simp [hmem z]
  · rintro ⟨he, hne, rfl⟩
    refine ⟨he, hne, fun z ↦ ?_⟩
    simp

/-- Two vertices are adjacent in the multigraph `graphOfAbstract K` iff they are adjacent in the
canonical 1-skeleton simple graph `K.oneSkeleton`. -/
theorem adj_graphOfAbstract_iff_oneSkeleton_adj
    {K : PreAbstractSimplicialComplex E} {u v : E} :
    (graphOfAbstract K).Adj u v ↔ K.oneSkeleton.Adj u v := by
  classical
  rw [PreAbstractSimplicialComplex.oneSkeleton_adj]
  constructor
  · rintro ⟨e, he⟩
    obtain ⟨heK, hne, rfl⟩ := isLink_graphOfAbstract_iff.mp he
    exact ⟨hne, heK⟩
  · rintro ⟨hne, huv⟩
    exact ⟨{u, v}, isLink_graphOfAbstract_iff.mpr ⟨huv, hne, rfl⟩⟩

end GeometricAndGraphs

section Dimension

variable {E : Type*}

/-- Dimension `|s| - 1 : ℤ` of a finite vertex set `s` viewed as a simplex. -/
def faceDim (s : Finset E) : ℤ :=
  (s.card : ℤ) - 1

lemma faceDim_def : (faceDim : Finset E → ℤ) = fun s ↦ (s.card : ℤ) - 1 := by
  rfl

@[simp, grind =]
theorem faceDim_apply (s : Finset E) : faceDim s = (s.card : ℤ) - 1 := by
  rfl

theorem faceDim_empty : faceDim (∅ : Finset E) = -1 := by
  simp [faceDim_apply]

theorem faceDim_singleton (x : E) : faceDim ({x} : Finset E) = 0 := by
  simp [faceDim_apply]

/-- Integer-valued dimension of a finite abstract simplicial complex `K`, equal to the maximum of
`faceDim s` over `s ∈ K` together with `-1` so that `dim ⊥ = -1`. -/
noncomputable def dim (K : PreAbstractSimplicialComplex E) : ℤ := by
  classical
  exact if h : K.faces.Finite then
    (h.toFinset.image faceDim ∪ {-1}).max'
      (Finset.union_nonempty.mpr (Or.inr (Finset.singleton_nonempty (-1))))
  else -1

/-- Explicit `Finset.max'` formula for `dim K` when `K` has finitely many faces. -/
theorem dim_eq_max' {K : PreAbstractSimplicialComplex E} (hK : K.faces.Finite) :
    dim K = (hK.toFinset.image faceDim ∪ {-1}).max'
      (Finset.union_nonempty.mpr (Or.inr (Finset.singleton_nonempty (-1)))) := by
  unfold dim
  split_ifs
  rfl

@[simp]
theorem dim_bot : dim (⊥ : PreAbstractSimplicialComplex E) = -1 := by
  have hfin : (⊥ : PreAbstractSimplicialComplex E).faces.Finite := Set.finite_empty
  rw [dim_eq_max' hfin]
  have hemp : hfin.toFinset = ∅ := Finset.eq_empty_of_forall_notMem fun s h ↦
    hfin.mem_toFinset.mp h
  simp [hemp]

/-- Every abstract simplicial complex satisfies `-1 ≤ dim K`. -/
theorem neg_one_le_dim (K : PreAbstractSimplicialComplex E) : -1 ≤ dim K := by
  classical
  by_cases hK : K.faces.Finite
  · rw [dim_eq_max' hK]
    exact Finset.le_max' _ (-1) (Finset.mem_union_right _ (Finset.mem_singleton_self (-1)))
  · unfold dim
    rw [dite_eq_right_iff.mpr fun h ↦ (hK h).elim]

/-- Outside the finite-face regime, the totalized `dim` defaults to `-1`. -/
theorem dim_of_infinite {K : PreAbstractSimplicialComplex E} (hK : ¬ K.faces.Finite) :
    dim K = -1 := by
  classical
  unfold dim
  exact dite_eq_right_iff.mpr fun h ↦ (hK h).elim

/-- Every face of a finite complex `K` has dimension at most `dim K`. -/
theorem faceDim_le_dim {K : PreAbstractSimplicialComplex E} (hK : K.faces.Finite) {s : Finset E}
    (hs : s ∈ K) : faceDim s ≤ dim K := by
  classical
  rw [dim_eq_max' hK]
  exact Finset.le_max' _ (faceDim s)
    (Finset.mem_union_left _ (Finset.mem_image_of_mem faceDim (hK.mem_toFinset.mpr hs)))

/-- Upper bound characterization of `dim K` for a finite complex `K`. -/
theorem dim_le_iff {K : PreAbstractSimplicialComplex E} (hK : K.faces.Finite) {d : ℤ} :
    dim K ≤ d ↔ -1 ≤ d ∧ ∀ s ∈ K, faceDim s ≤ d := by
  classical
  rw [dim_eq_max' hK, Finset.max'_le_iff]
  constructor
  · intro h
    refine ⟨h (-1) (Finset.mem_union_right _ (Finset.mem_singleton_self (-1))), fun s hs ↦ ?_⟩
    exact h (faceDim s)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem faceDim (hK.mem_toFinset.mpr hs)))
  · rintro ⟨hd, hs⟩ x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨s, hsmem, rfl⟩ := Finset.mem_image.mp hx
      exact hs s (hK.mem_toFinset.mp hsmem)
    · rw [Finset.mem_singleton.mp hx]
      exact hd

/-- Exact value characterization of `dim K` for a finite complex `K`. -/
theorem dim_eq_iff {K : PreAbstractSimplicialComplex E} (hK : K.faces.Finite) {d : ℤ} :
    dim K = d ↔ (-1 ≤ d ∧ ∀ s ∈ K, faceDim s ≤ d) ∧ (d = -1 ∨ ∃ s ∈ K, faceDim s = d) := by
  classical
  constructor
  · rintro rfl
    refine ⟨(dim_le_iff hK).mp le_rfl, ?_⟩
    have hmem : dim K ∈ hK.toFinset.image faceDim ∪ {-1} := by
      rw [dim_eq_max' hK]
      exact Finset.max'_mem _ _
    rcases Finset.mem_union.mp hmem with hmem | hmem
    · obtain ⟨s, hs, hds⟩ := Finset.mem_image.mp hmem
      exact Or.inr ⟨s, hK.mem_toFinset.mp hs, hds⟩
    · exact Or.inl (Finset.mem_singleton.mp hmem)
  · rintro ⟨hle, rfl | ⟨s, hs, rfl⟩⟩
    · exact le_antisymm ((dim_le_iff hK).mpr hle) (neg_one_le_dim K)
    · exact le_antisymm ((dim_le_iff hK).mpr hle) (faceDim_le_dim hK hs)

/-- Subcomplexes of a finite complex have no larger dimension. -/
theorem dim_mono {K L : PreAbstractSimplicialComplex E} (hL : L.faces.Finite) (hKL : K ≤ L) :
    dim K ≤ dim L := by
  have hK : K.faces.Finite := hL.subset hKL
  rw [dim_le_iff hK]
  exact ⟨neg_one_le_dim L, fun s hs ↦ faceDim_le_dim hL (hKL hs)⟩

@[simp]
theorem dim_simplex_singleton (x : E) : dim (simplex {x}) = 0 := by
  have hfin : (simplex {x}).faces.Finite := finite_faces_simplex {x}
  refine (dim_eq_iff hfin).mpr ⟨⟨by norm_num, fun s hs ↦ ?_⟩,
    Or.inr ⟨{x}, self_mem_simplex.mpr (Finset.singleton_nonempty x), faceDim_singleton x⟩⟩
  have hsub : s ⊆ {x} := (mem_simplex.mp hs).2
  have hcard : s.card ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
  simp only [faceDim_apply]
  omega

end Dimension

section SimplicialMapsAndIsos

variable {E F G : Type*}

/-- Propositional simplicial isomorphism predicate: `f : SimplicialMap K L` admits an inverse
simplicial map `g : SimplicialMap L K` such that `g ∘ f` and `f ∘ g` restrict to the identity on
`K.vertices` and `L.vertices`, respectively. -/
def IsSimplicialIso [DecidableEq E] [DecidableEq F] {K : PreAbstractSimplicialComplex E}
    {L : PreAbstractSimplicialComplex F} (f : K.SimplicialMap L) : Prop :=
  ∃ g : L.SimplicialMap K,
    K.vertices.domRestrict (g ∘ f) = K.vertices.domRestrict id ∧
    L.vertices.domRestrict (f ∘ g) = L.vertices.domRestrict id

lemma isSimplicialIso_def [DecidableEq E] [DecidableEq F] {K : PreAbstractSimplicialComplex E}
    {L : PreAbstractSimplicialComplex F} (f : K.SimplicialMap L) :
    IsSimplicialIso f =
      (∃ g : L.SimplicialMap K,
        K.vertices.domRestrict (g ∘ f) = K.vertices.domRestrict id ∧
        L.vertices.domRestrict (f ∘ g) = L.vertices.domRestrict id) := by
  rfl

@[simp, grind =]
theorem isSimplicialIso_iff [DecidableEq E] [DecidableEq F] {K : PreAbstractSimplicialComplex E}
    {L : PreAbstractSimplicialComplex F} {f : K.SimplicialMap L} :
    IsSimplicialIso f ↔
      ∃ g : L.SimplicialMap K,
        (∀ x ∈ K.vertices, g (f x) = x) ∧ (∀ y ∈ L.vertices, f (g y) = y) := by
  unfold IsSimplicialIso
  constructor
  · rintro ⟨g, hgf, hfg⟩
    exact ⟨g, fun x hx ↦ congrFun hgf ⟨x, hx⟩, fun y hy ↦ congrFun hfg ⟨y, hy⟩⟩
  · rintro ⟨g, hgf, hfg⟩
    exact ⟨g, funext fun ⟨x, hx⟩ ↦ hgf x hx, funext fun ⟨y, hy⟩ ↦ hfg y hy⟩

/-- Bundled simplicial isomorphism between abstract simplicial complexes `K` and `L`, inverse on
`K.vertices` and `L.vertices`. -/
@[ext]
structure SimplicialIso [DecidableEq E] [DecidableEq F]
    (K : PreAbstractSimplicialComplex E) (L : PreAbstractSimplicialComplex F) where
  /-- Forward simplicial map from `K` to `L`. -/
  toFun : K.SimplicialMap L
  /-- Inverse simplicial map from `L` to `K`. -/
  invFun : L.SimplicialMap K
  /-- Left-inverse law restricted to `K.vertices`. -/
  left_inv : ∀ {x : E}, x ∈ K.vertices → invFun (toFun x) = x
  /-- Right-inverse law restricted to `L.vertices`. -/
  right_inv : ∀ {y : F}, y ∈ L.vertices → toFun (invFun y) = y

namespace SimplicialIso

section Basic

variable [DecidableEq E] [DecidableEq F] [DecidableEq G]
variable {K : PreAbstractSimplicialComplex E} {L : PreAbstractSimplicialComplex F}
variable {Z : PreAbstractSimplicialComplex G}

/-- The forward map of a `SimplicialIso` satisfies `IsSimplicialIso`. -/
theorem isSimplicialIso_toFun (e : SimplicialIso K L) : IsSimplicialIso e.toFun :=
  isSimplicialIso_iff.mpr ⟨e.invFun, fun _ hx ↦ e.left_inv hx, fun _ hy ↦ e.right_inv hy⟩

/-- Reflexive simplicial isomorphism on `K`. -/
def refl (K : PreAbstractSimplicialComplex E) : SimplicialIso K K where
  toFun := SimplicialMap.id K
  invFun := SimplicialMap.id K
  left_inv _ := by simp [SimplicialMap.id_apply]
  right_inv _ := by simp [SimplicialMap.id_apply]

@[simp]
theorem toFun_refl (K : PreAbstractSimplicialComplex E) :
    (refl K).toFun = SimplicialMap.id K := by
  rfl

@[simp]
theorem invFun_refl (K : PreAbstractSimplicialComplex E) :
    (refl K).invFun = SimplicialMap.id K := by
  rfl

/-- Symmetric inverse of a simplicial isomorphism. -/
def symm (e : SimplicialIso K L) : SimplicialIso L K where
  toFun := e.invFun
  invFun := e.toFun
  left_inv hy := e.right_inv hy
  right_inv hx := e.left_inv hx

@[simp]
theorem toFun_symm (e : SimplicialIso K L) : e.symm.toFun = e.invFun := by rfl

@[simp]
theorem invFun_symm (e : SimplicialIso K L) : e.symm.invFun = e.toFun := by rfl

/-- Composition of two simplicial isomorphisms. -/
def trans (e₁ : SimplicialIso K L) (e₂ : SimplicialIso L Z) : SimplicialIso K Z where
  toFun := e₂.toFun.comp e₁.toFun
  invFun := e₁.invFun.comp e₂.invFun
  left_inv hx := by
    simp only [SimplicialMap.comp_apply]
    rw [e₂.left_inv (e₁.toFun.map_mem_vertices hx), e₁.left_inv hx]
  right_inv hz := by
    simp only [SimplicialMap.comp_apply]
    rw [e₁.right_inv (e₂.invFun.map_mem_vertices hz), e₂.right_inv hz]

@[simp]
theorem toFun_trans (e₁ : SimplicialIso K L) (e₂ : SimplicialIso L Z) :
    (e₁.trans e₂).toFun = e₂.toFun.comp e₁.toFun := by
  rfl

@[simp]
theorem invFun_trans (e₁ : SimplicialIso K L) (e₂ : SimplicialIso L Z) :
    (e₁.trans e₂).invFun = e₁.invFun.comp e₂.invFun := by
  rfl

/-- The forward map of a `SimplicialIso` is injective on `K.vertices`. -/
theorem injOn_vertices (e : SimplicialIso K L) : Set.InjOn e.toFun K.vertices :=
  fun _ hx₁ _ hx₂ h ↦ by rw [← e.left_inv hx₁, ← e.left_inv hx₂, h]

/-- Applying `invFun` after `toFun` to any subset of `K.vertices` recovers that subset. -/
theorem image_invFun_image_toFun (e : SimplicialIso K L) {s : Finset E}
    (hs : (s : Set E) ⊆ K.vertices) : (s.image e.toFun).image e.invFun = s := by
  ext x
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
    rwa [e.left_inv (hs hz)]
  · intro hx
    exact ⟨e.toFun x, ⟨x, hx, rfl⟩, e.left_inv (hs hx)⟩

/-- Applying `toFun` after `invFun` to any subset of `L.vertices` recovers that subset. -/
theorem image_toFun_image_invFun (e : SimplicialIso K L) {t : Finset F}
    (ht : (t : Set F) ⊆ L.vertices) : (t.image e.invFun).image e.toFun = t :=
  e.symm.image_invFun_image_toFun ht

/-- Every simplicial isomorphism maps `K` onto `L`. -/
theorem map_toFun_eq (e : SimplicialIso K L) : K.map e.toFun = L := by
  ext t
  change t ∈ K.map e.toFun ↔ t ∈ L
  rw [mem_map_iff]
  constructor
  · rintro ⟨s, hs, rfl⟩
    exact e.toFun.map_face hs
  · intro ht
    refine ⟨t.image e.invFun, e.invFun.map_face ht, e.image_toFun_image_invFun ?_⟩
    exact subset_vertices_of_mem ht

/-- For any subset `s` of `K.vertices`, `s ∈ K` iff `s.image e.toFun ∈ L`. -/
theorem image_mem_iff (e : SimplicialIso K L) {s : Finset E} (hs : (s : Set E) ⊆ K.vertices) :
    s.image e.toFun ∈ L ↔ s ∈ K := by
  refine ⟨fun hL ↦ ?_, fun hK ↦ e.toFun.map_face hK⟩
  have h := e.invFun.map_face hL
  rwa [e.image_invFun_image_toFun hs] at h

/-- A simplicial isomorphism preserves the cardinality of any finset contained in `K.vertices`. -/
theorem card_image_eq (e : SimplicialIso K L) {s : Finset E} (hs : (s : Set E) ⊆ K.vertices) :
    (s.image e.toFun).card = s.card :=
  Finset.card_image_of_injOn (e.injOn_vertices.mono hs)

end Basic

end SimplicialIso

/-- A simplicial map satisfies `IsSimplicialIso` iff it extends to a `SimplicialIso`. -/
theorem isSimplicialIso_iff_exists_simplicialIso [DecidableEq E] [DecidableEq F]
    {K : PreAbstractSimplicialComplex E} {L : PreAbstractSimplicialComplex F}
    {f : K.SimplicialMap L} :
    IsSimplicialIso f ↔ ∃ e : SimplicialIso K L, e.toFun = f := by
  rw [isSimplicialIso_iff]
  constructor
  · rintro ⟨g, h₁, h₂⟩
    exact ⟨{ toFun := f, invFun := g, left_inv := fun hx ↦ h₁ _ hx,
             right_inv := fun hy ↦ h₂ _ hy }, rfl⟩
  · rintro ⟨e, rfl⟩
    exact ⟨e.invFun, fun _ hx ↦ e.left_inv hx, fun _ hy ↦ e.right_inv hy⟩

/-- The `(n - 1)`-simplex on `{1, ..., n} ⊆ ℕ`, used in the monus isomorphism example. -/
def monusShiftedSimplex (n : ℕ) : PreAbstractSimplicialComplex ℕ :=
  simplex (Finset.Icc 1 n)

lemma monusShiftedSimplex_def (n : ℕ) : monusShiftedSimplex n = simplex (Finset.Icc 1 n) := by
  rfl

@[simp, grind =]
theorem mem_monusShiftedSimplex_iff {n : ℕ} {s : Finset ℕ} :
    s ∈ monusShiftedSimplex n ↔ s.Nonempty ∧ s ⊆ Finset.Icc 1 n := by
  change s ∈ simplex (Finset.Icc 1 n) ↔ _
  exact mem_simplex

/-- The `(n - 1)`-simplex on `{0, ..., n - 1} ⊆ ℕ`, image of `monusShiftedSimplex n` under
`x ↦ x - 1`. -/
def monusZeroSimplex (n : ℕ) : PreAbstractSimplicialComplex ℕ :=
  simplex (Finset.range n)

lemma monusZeroSimplex_def (n : ℕ) : monusZeroSimplex n = simplex (Finset.range n) := by
  rfl

@[simp, grind =]
theorem mem_monusZeroSimplex_iff {n : ℕ} {s : Finset ℕ} :
    s ∈ monusZeroSimplex n ↔ s.Nonempty ∧ s ⊆ Finset.range n := by
  change s ∈ simplex (Finset.range n) ↔ _
  exact mem_simplex

/-- The truncated-subtraction map `x ↦ x - 1` on `ℕ` induces a simplicial isomorphism between
`P({1, ..., n}) \ {∅}` and `P({0, ..., n - 1}) \ {∅}`, even though `x ↦ x - 1` is not injective
on `ℕ` (`0 - 1 = 1 - 1 = 0`). -/
def monusSimplicialIso (n : ℕ) :
    SimplicialIso (monusShiftedSimplex n) (monusZeroSimplex n) where
  toFun :=
    { toFun := fun x ↦ x - 1
      map_face' := fun s hs ↦ by
        obtain ⟨hne, hsub⟩ := mem_monusShiftedSimplex_iff.mp hs
        refine mem_monusZeroSimplex_iff.mpr ⟨hne.image _, fun y hy ↦ ?_⟩
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
        have hxIcc := Finset.mem_Icc.mp (hsub hx)
        exact Finset.mem_range.mpr (by omega) }
  invFun :=
    { toFun := fun y ↦ y + 1
      map_face' := fun t ht ↦ by
        obtain ⟨hne, hsub⟩ := mem_monusZeroSimplex_iff.mp ht
        refine mem_monusShiftedSimplex_iff.mpr ⟨hne.image _, fun x hx ↦ ?_⟩
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        have hyr := Finset.mem_range.mp (hsub hy)
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩ }
  left_inv := fun {x} hx ↦ by
    have hxIcc : 1 ≤ x ∧ x ≤ n := by
      rw [mem_vertices, mem_monusShiftedSimplex_iff] at hx
      simpa [Finset.mem_Icc] using hx.2 (Finset.mem_singleton_self x)
    change (x - 1) + 1 = x
    omega
  right_inv := fun {y} _ ↦ by
    change (y + 1) - 1 = y
    omega

@[simp]
theorem toFun_monusSimplicialIso_apply (n x : ℕ) :
    (monusSimplicialIso n).toFun x = x - 1 := by
  rfl

/-- The ambient map of `monusSimplicialIso` is not globally injective on `ℕ`. -/
theorem not_injective_monusSimplicialIso (n : ℕ) :
    ¬ Function.Injective (monusSimplicialIso n).toFun := by
  intro hinj
  have h01 : (monusSimplicialIso n).toFun 0 = (monusSimplicialIso n).toFun 1 := by
    simp [toFun_monusSimplicialIso_apply]
  exact zero_ne_one (hinj h01)

end SimplicialMapsAndIsos

section SimplicialCoercions

variable {E F G : Type*}

/-- A simplicial coercion on `K` into target vertex type `F`: a map `coe : E → F` that is
injective on `K.vertices`. -/
@[ext]
structure SimplicialCoe (K : PreAbstractSimplicialComplex E) (F : Type*) where
  /-- Underlying vertex relabeling function. -/
  coe : E → F
  /-- Localized injectivity on `K.vertices`. -/
  injOn : Set.InjOn coe K.vertices

namespace SimplicialCoe

/-- Image simplicial complex `φ(K) = K.map φ.coe` under a simplicial coercion `φ`. -/
def image [DecidableEq F] {K : PreAbstractSimplicialComplex E} (φ : SimplicialCoe K F) :
    PreAbstractSimplicialComplex F :=
  K.map φ.coe

lemma image_def [DecidableEq F] {K : PreAbstractSimplicialComplex E} (φ : SimplicialCoe K F) :
    φ.image = K.map φ.coe := by
  rfl

@[simp, grind =]
theorem mem_image_iff [DecidableEq F] {K : PreAbstractSimplicialComplex E}
    (φ : SimplicialCoe K F) {t : Finset F} :
    t ∈ φ.image ↔ ∃ s ∈ K, s.image φ.coe = t := by
  change t ∈ K.map φ.coe ↔ _
  exact mem_map_iff

/-- Restrict a simplicial coercion to any subcomplex `K' ≤ K`. -/
def restrict {K K' : PreAbstractSimplicialComplex E} (φ : SimplicialCoe K F) (h : K' ≤ K) :
    SimplicialCoe K' F where
  coe := φ.coe
  injOn := φ.injOn.mono (vertices_mono h)

@[simp]
theorem coe_restrict {K K' : PreAbstractSimplicialComplex E} (φ : SimplicialCoe K F)
    (h : K' ≤ K) : (φ.restrict h).coe = φ.coe := by
  rfl

/-- Any globally injective function `f : E → F` induces a simplicial coercion on `K`. -/
def ofInjective (K : PreAbstractSimplicialComplex E) {f : E → F} (hf : Function.Injective f) :
    SimplicialCoe K F where
  coe := f
  injOn := hf.injOn

@[simp]
theorem coe_ofInjective (K : PreAbstractSimplicialComplex E) {f : E → F}
    (hf : Function.Injective f) : (ofInjective K hf).coe = f := by
  rfl

/-- Every simplicial isomorphism induces a simplicial coercion on its domain. -/
def ofSimplicialIso [DecidableEq E] [DecidableEq F] {K : PreAbstractSimplicialComplex E}
    {L : PreAbstractSimplicialComplex F} (e : SimplicialIso K L) : SimplicialCoe K F where
  coe := e.toFun
  injOn := e.injOn_vertices

@[simp]
theorem coe_ofSimplicialIso [DecidableEq E] [DecidableEq F] {K : PreAbstractSimplicialComplex E}
    {L : PreAbstractSimplicialComplex F} (e : SimplicialIso K L) :
    (ofSimplicialIso e).coe = e.toFun := by rfl

/-- Composing a simplicial coercion `φ : SimplicialCoe K F` with a simplicial isomorphism out of
`φ.image` yields a simplicial coercion into the target type. -/
def compSimplicialIso [DecidableEq F] [DecidableEq G] {K : PreAbstractSimplicialComplex E}
    {L : PreAbstractSimplicialComplex G} (φ : SimplicialCoe K F) (e : SimplicialIso φ.image L) :
    SimplicialCoe K G where
  coe := e.toFun ∘ φ.coe
  injOn := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    have h₁ : φ.coe x₁ ∈ φ.image.vertices := by
      rw [image_def, vertices_map]
      exact ⟨x₁, hx₁, rfl⟩
    have h₂ : φ.coe x₂ ∈ φ.image.vertices := by
      rw [image_def, vertices_map]
      exact ⟨x₂, hx₂, rfl⟩
    exact φ.injOn hx₁ hx₂ (e.injOn_vertices h₁ h₂ heq)

@[simp]
theorem coe_compSimplicialIso [DecidableEq F] [DecidableEq G] {K : PreAbstractSimplicialComplex E}
    {L : PreAbstractSimplicialComplex G} (φ : SimplicialCoe K F) (e : SimplicialIso φ.image L) :
    (φ.compSimplicialIso e).coe = e.toFun ∘ φ.coe := by rfl

/-- Over a nonempty domain type `E`, any simplicial coercion `φ : SimplicialCoe K F` induces a
simplicial isomorphism between `K` and its image `φ.image`. -/
noncomputable def toSimplicialIsoImage [Nonempty E] [DecidableEq E] [DecidableEq F]
    {K : PreAbstractSimplicialComplex E} (φ : SimplicialCoe K F) :
    SimplicialIso K φ.image where
  toFun :=
    { toFun := φ.coe
      map_face' := fun s hs ↦ φ.mem_image_iff.mpr ⟨s, hs, rfl⟩ }
  invFun :=
    { toFun := Function.invFunOn φ.coe K.vertices
      map_face' := fun t ht ↦ by
        obtain ⟨s, hs, rfl⟩ := φ.mem_image_iff.mp ht
        have hsub : (s : Set E) ⊆ K.vertices := subset_vertices_of_mem hs
        have himg : (s.image φ.coe).image (Function.invFunOn φ.coe K.vertices) = s := by
          ext x
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
            rwa [Set.InjOn.leftInvOn_invFunOn φ.injOn (hsub hz)]
          · intro hx
            exact ⟨φ.coe x, ⟨x, hx, rfl⟩, Set.InjOn.leftInvOn_invFunOn φ.injOn (hsub hx)⟩
        rwa [himg] }
  left_inv := fun {x} hx ↦ Set.InjOn.leftInvOn_invFunOn φ.injOn hx
  right_inv := fun {y} hy ↦ by
    rw [image_def, vertices_map] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    change φ.coe (Function.invFunOn φ.coe K.vertices (φ.coe x)) = φ.coe x
    rw [Set.InjOn.leftInvOn_invFunOn φ.injOn hx]

@[simp]
theorem toFun_toSimplicialIsoImage_apply [Nonempty E] [DecidableEq E] [DecidableEq F]
    {K : PreAbstractSimplicialComplex E} (φ : SimplicialCoe K F) (x : E) :
    φ.toSimplicialIsoImage.toFun x = φ.coe x := by
  rfl

/-- For two subsets `s, t` of `K.vertices`, `φ` preserves equality of images: `s.image φ.coe =
t.image φ.coe ↔ s = t`. -/
theorem image_eq_image_iff [DecidableEq F] {K : PreAbstractSimplicialComplex E}
    (φ : SimplicialCoe K F) {s t : Finset E} (hs : (s : Set E) ⊆ K.vertices)
    (ht : (t : Set E) ⊆ K.vertices) :
    s.image φ.coe = t.image φ.coe ↔ s = t := by
  refine ⟨fun h ↦ Finset.ext fun x ↦ ⟨fun hxs ↦ ?_, fun hxt ↦ ?_⟩, fun h ↦ h ▸ rfl⟩
  · have hfx : φ.coe x ∈ t.image φ.coe := h ▸ Finset.mem_image_of_mem φ.coe hxs
    obtain ⟨y, hyt, hyx⟩ := Finset.mem_image.mp hfx
    have hxy : x = y := φ.injOn (hs hxs) (ht hyt) hyx.symm
    exact hxy ▸ hyt
  · have hfx : φ.coe x ∈ s.image φ.coe := h.symm ▸ Finset.mem_image_of_mem φ.coe hxt
    obtain ⟨y, hys, hyx⟩ := Finset.mem_image.mp hfx
    have hxy : x = y := φ.injOn (ht hxt) (hs hys) hyx.symm
    exact hxy ▸ hys

/-- For any subset `s` of `K.vertices`, `s.image φ.coe ∈ φ.image ↔ s ∈ K`. -/
theorem finset_image_mem_image_iff [DecidableEq F] {K : PreAbstractSimplicialComplex E}
    (φ : SimplicialCoe K F) {s : Finset E} (hs : (s : Set E) ⊆ K.vertices) :
    s.image φ.coe ∈ φ.image ↔ s ∈ K := by
  rw [mem_image_iff]
  refine ⟨fun ⟨t, ht, hts⟩ ↦ ?_, fun hK ↦ ⟨s, hK, rfl⟩⟩
  have hts_eq : t = s := (φ.image_eq_image_iff (subset_vertices_of_mem ht) hs).mp hts
  exact hts_eq ▸ ht

end SimplicialCoe

/-- A simplicial coercion on `K ⊔ L` distributes over unions:
`φ(K ⊔ L) = (φ.restrict le_sup_left)(K) ⊔ (φ.restrict le_sup_right)(L)`. -/
theorem simplicialCoe_union [DecidableEq F] {K L : PreAbstractSimplicialComplex E}
    (φ : SimplicialCoe (K ⊔ L) F) :
    φ.image = (φ.restrict le_sup_left).image ⊔ (φ.restrict le_sup_right).image := by
  ext t
  change t ∈ φ.image ↔
    t ∈ (φ.restrict le_sup_left).image ∨ t ∈ (φ.restrict le_sup_right).image
  rw [SimplicialCoe.mem_image_iff, SimplicialCoe.mem_image_iff, SimplicialCoe.mem_image_iff,
    SimplicialCoe.coe_restrict, SimplicialCoe.coe_restrict]
  change (∃ s, (s ∈ K ∨ s ∈ L) ∧ s.image φ.coe = t) ↔
    (∃ s ∈ K, s.image φ.coe = t) ∨ (∃ s ∈ L, s.image φ.coe = t)
  aesop

end SimplicialCoercions

end Papers.arxiv_2607_10216

end
