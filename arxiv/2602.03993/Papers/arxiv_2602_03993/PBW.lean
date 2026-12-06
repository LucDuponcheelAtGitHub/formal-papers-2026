module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Arskyi and Oksana Bezushchak,
   "When Is a Bogolyubov Automorphism Inner?", arXiv:2602.03993 (2026-02-03),
   https://arxiv.org/abs/2602.03993v1. Original paper copyright (c) 2026 Nikita Arskyi and
   Oksana Bezushchak, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.CliffordAlgebra.OrderedBasis

/-!
# Subspace Clifford algebras and PBW ordered-product basis

This module recalls the subspace inclusion theory and the Poincaré-Birkhoff-Witt ordered-product
basis for Clifford algebras over possibly infinite-dimensional modules, together with the
determinant action of an orthogonal equivalence on the top product of an orthogonal basis, from
`PaperLib.LinearAlgebra.CliffordAlgebra.OrderedBasis` in `namespace Papers.arxiv_2602_03993`
for `arXiv:2602.03993v1`. All results use only standard Lean axioms.

## Main declarations

* `Papers.arxiv_2602_03993.subspaceIsometry`: the canonical quadratic isometry
  `(f.restrict W) →qᵢ f` induced by submodule inclusion `W.subtype`.
* `Papers.arxiv_2602_03993.subspaceMap`: the algebra homomorphism
  `CliffordAlgebra (f.restrict W) →ₐ[R] CliffordAlgebra f` induced by `subspaceIsometry f W`.
* `Papers.arxiv_2602_03993.subspaceAlgebra`: the subalgebra `(subspaceMap f W).range` of
  `CliffordAlgebra f`, coinciding with `Algebra.adjoin R (ι f '' (W : Set M))`.
* `Papers.arxiv_2602_03993.subspaceMap_injective`: over a field with `2 ≠ 0`, `subspaceMap f W` is
  injective.
* `Papers.arxiv_2602_03993.subspaceMap_mem_evenOdd_iff`: over a field with `2 ≠ 0`,
  `subspaceMap f W` reflects and preserves the `ℤ/2`-grading `evenOdd`.
* `Papers.arxiv_2602_03993.orderedProd`: the ordered product `((s.sort.map b).map (ι f)).prod`
  attached to a linearly ordered basis `b` and finite subset `s : Finset I`.
* `Papers.arxiv_2602_03993.pbwBasis`: the PBW basis of `CliffordAlgebra f` indexed by `Finset I`
  when `2` is invertible, for any linearly ordered index type `I` (possibly infinite).
* `Papers.arxiv_2602_03993.exists_finiteDimensional_subspace_mem` and
  `Papers.arxiv_2602_03993.exists_finiteDimensional_subspace_mem_pair`: over a field, any element
  (or pair of elements) of `CliffordAlgebra f` lies in `subspaceAlgebra f W` for a
  finite-dimensional subspace `W`.
* `Papers.arxiv_2602_03993.equivOfIsometry_prod_map_ι_eq_det_smul`: over a field with `2 ≠ 0`, an
  isometric automorphism acts on the ordered product of a finite orthogonal basis by scalar
  multiplication by its determinant.
* `Papers.arxiv_2602_03993.equivOfIsometry_subspaceMap`: intertwining of `equivOfIsometry` with
  `subspaceMap` under a compatible invariant subspace restriction.
-/

public section

namespace Papers.arxiv_2602_03993

open QuadraticMap

section SubspaceIsometry

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [AddCommMonoid N] [Module R N]

/-- The canonical quadratic isometry `(f.restrict W) →qᵢ f` induced by the submodule inclusion
`W.subtype`. -/
abbrev subspaceIsometry (f : QuadraticMap R M N) (W : Submodule R M) :
    (f.restrict W) →qᵢ f :=
  CliffordAlgebra.subspaceIsometry f W

/-- Defining formula for `subspaceIsometry`. -/
theorem subspaceIsometry_def (f : QuadraticMap R M N) (W : Submodule R M) :
    subspaceIsometry f W = { toLinearMap := W.subtype, map_app' := fun _ ↦ rfl } :=
  CliffordAlgebra.subspaceIsometry_def f W

/-- Applying `subspaceIsometry f W` to a vector in `W` returns its coercion to `M`. -/
theorem subspaceIsometry_apply (f : QuadraticMap R M N) (W : Submodule R M) (w : W) :
    subspaceIsometry f W w = (w : M) :=
  CliffordAlgebra.subspaceIsometry_apply f W w

/-- The underlying linear map of `subspaceIsometry f W` is `W.subtype`. -/
theorem toLinearMap_subspaceIsometry (f : QuadraticMap R M N) (W : Submodule R M) :
    (subspaceIsometry f W).toLinearMap = W.subtype :=
  CliffordAlgebra.toLinearMap_subspaceIsometry f W

end SubspaceIsometry

section Subspace

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The canonical `R`-algebra homomorphism `CliffordAlgebra (f.restrict W) →ₐ[R] CliffordAlgebra f`
induced by the subspace inclusion `subspaceIsometry f W`. -/
abbrev subspaceMap (f : QuadraticForm R M) (W : Submodule R M) :
    CliffordAlgebra (f.restrict W) →ₐ[R] CliffordAlgebra f :=
  CliffordAlgebra.subspaceMap f W

/-- Defining formula for `subspaceMap`. -/
theorem subspaceMap_def (f : QuadraticForm R M) (W : Submodule R M) :
    subspaceMap f W = CliffordAlgebra.map (subspaceIsometry f W) :=
  CliffordAlgebra.subspaceMap_def f W

/-- `subspaceMap f W` sends the canonical generator `ι (f.restrict W) w` to `ι f w`. -/
theorem subspaceMap_ι (f : QuadraticForm R M) (W : Submodule R M) (w : W) :
    subspaceMap f W (CliffordAlgebra.ι (f.restrict W) w) = CliffordAlgebra.ι f (w : M) :=
  CliffordAlgebra.subspaceMap_ι f W w

/-- The Clifford subalgebra generated by a submodule `W : Submodule R M`, defined as the range
of `subspaceMap f W`. -/
abbrev subspaceAlgebra (f : QuadraticForm R M) (W : Submodule R M) :
    Subalgebra R (CliffordAlgebra f) :=
  CliffordAlgebra.subspaceAlgebra f W

/-- Defining formula for `subspaceAlgebra`. -/
theorem subspaceAlgebra_def (f : QuadraticForm R M) (W : Submodule R M) :
    subspaceAlgebra f W = (subspaceMap f W).range :=
  CliffordAlgebra.subspaceAlgebra_def f W

/-- An element of `CliffordAlgebra f` belongs to `subspaceAlgebra f W` if and only if it is in
the image of `subspaceMap f W`. -/
theorem mem_subspaceAlgebra_iff {f : QuadraticForm R M} {W : Submodule R M}
    {x : CliffordAlgebra f} :
    x ∈ subspaceAlgebra f W ↔
      ∃ y : CliffordAlgebra (f.restrict W), subspaceMap f W y = x :=
  CliffordAlgebra.mem_subspaceAlgebra_iff

/-- The image under `ι f` of every vector in `W` belongs to `subspaceAlgebra f W`. -/
theorem ι_mem_subspaceAlgebra {f : QuadraticForm R M} {W : Submodule R M} {w : M} (hw : w ∈ W) :
    CliffordAlgebra.ι f w ∈ subspaceAlgebra f W :=
  CliffordAlgebra.ι_mem_subspaceAlgebra hw

/-- `subspaceAlgebra f W` equals the `R`-subalgebra generated by `ι f '' (W : Set M)`. -/
theorem subspaceAlgebra_eq_adjoin (f : QuadraticForm R M) (W : Submodule R M) :
    subspaceAlgebra f W = Algebra.adjoin R (CliffordAlgebra.ι f '' (W : Set M)) :=
  CliffordAlgebra.subspaceAlgebra_eq_adjoin f W

/-- `subspaceAlgebra f` is monotone with respect to submodule inclusion. -/
theorem subspaceAlgebra_mono {f : QuadraticForm R M} {W W' : Submodule R M} (h : W ≤ W') :
    subspaceAlgebra f W ≤ subspaceAlgebra f W' :=
  CliffordAlgebra.subspaceAlgebra_mono h

/-- Over a field of characteristic different from `2`, `subspaceMap f W` is injective. -/
theorem subspaceMap_injective {F V : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup V] [Module F V] (f : QuadraticForm F V) (W : Submodule F V) :
    Function.Injective (subspaceMap f W) :=
  CliffordAlgebra.subspaceMap_injective f W

/-- Over a field of characteristic different from `2`, `subspaceMap f W` both preserves and
reflects membership in the `ℤ/2`-graded pieces `evenOdd`. -/
theorem subspaceMap_mem_evenOdd_iff {F V : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup V] [Module F V] (f : QuadraticForm F V) (W : Submodule F V)
    {i : ZMod 2} {x : CliffordAlgebra (f.restrict W)} :
    subspaceMap f W x ∈ CliffordAlgebra.evenOdd f i ↔
      x ∈ CliffordAlgebra.evenOdd (f.restrict W) i :=
  CliffordAlgebra.subspaceMap_mem_evenOdd_iff f W

end Subspace

section PBW

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- The ordered product of Clifford generators `ι f (b i₁) * ⋯ * ι f (b iₖ)` indexed by the
increasing enumeration `s.sort` of a finite subset `s : Finset I`. -/
noncomputable abbrev orderedProd (f : QuadraticForm R M) {I : Type*} [LinearOrder I]
    (b : Module.Basis I R M) (s : Finset I) : CliffordAlgebra f :=
  CliffordAlgebra.orderedProd f b s

/-- Defining formula for `orderedProd`. -/
theorem orderedProd_def (f : QuadraticForm R M) {I : Type*} [LinearOrder I]
    (b : Module.Basis I R M) (s : Finset I) :
    orderedProd f b s = ((s.sort.map b).map (CliffordAlgebra.ι f)).prod :=
  CliffordAlgebra.orderedProd_def f b s

/-- The ordered product over the empty subset is `1`. -/
theorem orderedProd_empty (f : QuadraticForm R M) {I : Type*} [LinearOrder I]
    (b : Module.Basis I R M) :
    orderedProd f b ∅ = 1 :=
  CliffordAlgebra.orderedProd_empty f b

/-- The ordered product over a singleton `{i}` is the generator `ι f (b i)`. -/
theorem orderedProd_singleton (f : QuadraticForm R M) {I : Type*} [LinearOrder I]
    (b : Module.Basis I R M) (i : I) :
    orderedProd f b {i} = CliffordAlgebra.ι f (b i) :=
  CliffordAlgebra.orderedProd_singleton f b i

/-- Inserting an index `a` strictly smaller than every element of `s` multiplies
`orderedProd f b s` on the left by `ι f (b a)`. -/
theorem orderedProd_insert_of_forall_lt (f : QuadraticForm R M) {I : Type*} [LinearOrder I]
    (b : Module.Basis I R M) {a : I} {s : Finset I} (ha : ∀ x ∈ s, a < x) :
    orderedProd f b (insert a s) = CliffordAlgebra.ι f (b a) * orderedProd f b s :=
  CliffordAlgebra.orderedProd_insert_of_forall_lt f b ha

/-- When `2` is invertible, the ordered products `orderedProd f b` attached to a basis `b`
of `M` are linearly independent in `CliffordAlgebra f`. -/
theorem orderedProd_linearIndependent [Invertible (2 : R)] (f : QuadraticForm R M)
    {I : Type*} [LinearOrder I] (b : Module.Basis I R M) :
    LinearIndependent R (orderedProd f b) :=
  CliffordAlgebra.orderedProd_linearIndependent f b

/-- When `2` is invertible, the ordered products `orderedProd f b` attached to a basis `b`
of `M` span `CliffordAlgebra f`. -/
theorem span_orderedProd_eq_top [Invertible (2 : R)] (f : QuadraticForm R M)
    {I : Type*} [LinearOrder I] (b : Module.Basis I R M) :
    Submodule.span R (Set.range (orderedProd f b)) = ⊤ :=
  CliffordAlgebra.span_orderedProd_eq_top f b

/-- The Poincaré-Birkhoff-Witt ordered-product basis of `CliffordAlgebra f` attached to a
linearly ordered basis `b : Module.Basis I R M`, over any commutative ring with `2` invertible
and any linearly ordered index type `I` (possibly infinite). -/
noncomputable abbrev pbwBasis (f : QuadraticForm R M) [Invertible (2 : R)]
    {I : Type*} [LinearOrder I] (b : Module.Basis I R M) :
    Module.Basis (Finset I) R (CliffordAlgebra f) :=
  CliffordAlgebra.pbwBasis f b

/-- Evaluating `pbwBasis f b` on a finite subset `s` gives `orderedProd f b s`. -/
theorem pbwBasis_apply (f : QuadraticForm R M) [Invertible (2 : R)]
    {I : Type*} [LinearOrder I] (b : Module.Basis I R M) (s : Finset I) :
    pbwBasis f b s = orderedProd f b s :=
  CliffordAlgebra.pbwBasis_apply f b s

end PBW

section FiniteSubspace

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

/-- Over a field, every element of `CliffordAlgebra f` lies in `subspaceAlgebra f W` for some
finite-dimensional subspace `W` of `V`. -/
theorem exists_finiteDimensional_subspace_mem (f : QuadraticForm F V) (x : CliffordAlgebra f) :
    ∃ W : Submodule F V, FiniteDimensional F W ∧ x ∈ subspaceAlgebra f W :=
  CliffordAlgebra.exists_finiteDimensional_subspace_mem f x

/-- Over a field, any two elements of `CliffordAlgebra f` lie in `subspaceAlgebra f W` for a
common finite-dimensional subspace `W` of `V`. -/
theorem exists_finiteDimensional_subspace_mem_pair (f : QuadraticForm F V)
    (x y : CliffordAlgebra f) :
    ∃ W : Submodule F V,
      FiniteDimensional F W ∧ x ∈ subspaceAlgebra f W ∧ y ∈ subspaceAlgebra f W :=
  CliffordAlgebra.exists_finiteDimensional_subspace_mem_pair f x y

end FiniteSubspace

section IsometryAction

/-- Over a field of characteristic different from `2`, an isometric automorphism `ψ` acts on the
ordered product of a finite orthogonal basis `b` by scalar multiplication by `LinearMap.det ψ`. -/
theorem equivOfIsometry_prod_map_ι_eq_det_smul {F V : Type*} [Field F] [NeZero (2 : F)]
    [AddCommGroup V] [Module F V] {Q : QuadraticForm F V} (ψ : Q.IsometryEquiv Q) {n : ℕ}
    (b : Module.Basis (Fin n) F V) (hb : ∀ i j, i ≠ j → Q.IsOrtho (b i) (b j)) :
    CliffordAlgebra.equivOfIsometry ψ (((List.ofFn b).map (CliffordAlgebra.ι Q)).prod) =
      LinearMap.det ψ.toLinearMap • (((List.ofFn b).map (CliffordAlgebra.ι Q)).prod) :=
  CliffordAlgebra.equivOfIsometry_prod_map_ι_eq_det_smul ψ b hb

/-- If an isometric automorphism `φ` restricts to an isometric automorphism `φW` on a submodule
`W`, then `equivOfIsometry φ` intertwines `subspaceMap f W` with `equivOfIsometry φW`. -/
theorem equivOfIsometry_subspaceMap {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {f : QuadraticForm R M} (φ : f.IsometryEquiv f) {W : Submodule R M}
    (φW : (f.restrict W).IsometryEquiv (f.restrict W))
    (hφ : ∀ w : W, (φW w : M) = φ (w : M)) (a : CliffordAlgebra (f.restrict W)) :
    CliffordAlgebra.equivOfIsometry φ (subspaceMap f W a) =
      subspaceMap f W (CliffordAlgebra.equivOfIsometry φW a) :=
  CliffordAlgebra.equivOfIsometry_subspaceMap φ φW hφ a

end IsometryAction

end Papers.arxiv_2602_03993
