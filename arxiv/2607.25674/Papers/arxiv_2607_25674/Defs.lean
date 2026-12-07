module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Siejwa, "Closure operators on
   semilattice-ordered semigroups and spectrality of induced operations", arXiv:2607.25674 (v2),
   https://arxiv.org/abs/2607.25674. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Order.Closure
public import Mathlib.Order.Filter.Ultrafilter.Basic
public import Mathlib.Topology.Constructible
public import Mathlib.Topology.Spectral.Basic
public import Mathlib.Topology.Spectral.ConstructibleTopology
public import Mathlib.Topology.Spectral.Hom
public import Mathlib.Topology.WithTopology
public import TauCeti.Topology.Spectral.ConstructibleTopology

import Mathlib.Topology.Compactness.Compact
import TauCeti.Topology.Spectral.PatchCriterion
import TauCeti.Topology.Spectral.ProConstructible
import TauCeti.Topology.Spectral.SpectralMap

/-!
# Background: Semilattice-Ordered Semigroups, Closure Operators, and Spectral Spaces

This module formalizes Section 2 (`\label{background}`) and the foundational carriers of
Damian Siejwa, *Closure operators on semilattice-ordered semigroups and spectrality of induced
operations* (`arXiv:2607.25674v2`):

1. Semilattice-ordered semigroups (`IsSemilatticeOrderedSemigroup`), monotonicity of multiplication
   and join, and the canonical construction from additively idempotent semirings.
2. Closure operators on `Set S` (`ClosureOperator (Set S)`), algebraic closure operators
   (`IsAlgebraicClosure`), multiplicative closure operators (`IsMultiplicativeClosure`),
   order-compatible closure operators (`IsOrderCompatibleClosure`), and finitely generated closed
   subsets (`IsFinitelyGeneratedClosed`, `FinitelyGeneratedClosed`).
3. Spectral space preliminaries: patch continuity of spectral maps
   (`spectrality_implies_continuity_in_the_patch_topology`), compactness and Hausdorffness of the
   patch topology (`spectral_space_with_patch_top_is_compact`), binary products of spectral spaces
   and identification of `(X × Y)^cons` with `X^cons × Y^cons` (`spectralSpace_prod`,
   `constructibleTopology_prod`, `withConstructibleTopologyProdHomeomorph`), closedness of
   patch-closed specialization-stable sets
   (`closed_in_patch_and_stable_under_specialization_is_closed`), and Finocchiaro's ultrafilter
   criterion (`ultrafilter_criterion`).
4. The hull-kernel spectral space `HullKernel S` on `Set S`, specialization order coinciding with
   set inclusion (`specializes_hullKernel_iff`), the subspace `ClosedSpace c` of `c`-closed
   subsets, subbasic opens/closeds `subbasicOpen` ($D_X(E)$) and `subbasicClosed` ($V_X(E)$), and
   induced operations `inducedOp`, `inducedMap`, `leftTrans`, and `rightTrans`.

## Main declarations

- `Papers.«arxiv-2607.25674».IsSemilatticeOrderedSemigroup`
- `Papers.«arxiv-2607.25674».IsAlgebraicClosure`
- `Papers.«arxiv-2607.25674».IsMultiplicativeClosure`
- `Papers.«arxiv-2607.25674».IsOrderCompatibleClosure`
- `Papers.«arxiv-2607.25674».spectrality_implies_continuity_in_the_patch_topology`
- `Papers.«arxiv-2607.25674».spectral_space_with_patch_top_is_compact`
- `Papers.«arxiv-2607.25674».closed_in_patch_and_stable_under_specialization_is_closed`
- `Papers.«arxiv-2607.25674».ultrafilter_criterion`
- `Papers.«arxiv-2607.25674».HullKernel`, `Papers.«arxiv-2607.25674».ClosedSpace`
- `Papers.«arxiv-2607.25674».inducedOp`, `Papers.«arxiv-2607.25674».inducedMap`

## Source correspondence

- `main.tex` (`arXiv:2607.25674v2`), Section 2
  (`\label{background}`):
  - Semilattice-ordered semigroups (`main.tex:70-74`): `IsSemilatticeOrderedSemigroup`,
    `le_iff_sup_eq_right`, `mul_le_mul_of_le`, `semilatticeSupOfIdempotentSemiring`,
    `isSemilatticeOrderedSemigroup_of_idempotent_semiring`.
  - Closure operators (`main.tex:75-82`): `IsAlgebraicClosure`, `isAlgebraicClosure_iff`.
  - Spectral spaces and patch topology (`main.tex:85-120`):
    `\label{spectrality_implies_continuity_in_the_patch_topology}` ->
    `spectrality_implies_continuity_in_the_patch_topology`;
    `\label{spectral_space_with_patch_top_is_compact}` ->
    `spectral_space_with_patch_top_is_compact`;
    product spectrality and patch compatibility (`main.tex:110`) ->
    `spectralSpace_prod`, `constructibleTopology_prod`,
    `withConstructibleTopologyProdHomeomorph`;
    `\label{closed_in_patch_and_stable_under_specialization_is_closed}` ->
    `closed_in_patch_and_stable_under_specialization_is_closed`.
  - Ultrafilter criterion (`main.tex:123-139`, `\label{ultrafilter_criterion}`):
    `ultrafilterSubbasisLocus`, `ultrafilter_criterion`.
  - Hull-kernel topology and specialization (`main.tex:141-155`):
    `HullKernel`, `hullKernelD`, `hullKernelV`, `instSpectralSpaceHullKernel`,
    `isCompact_hullKernelD`, `specializes_hullKernel_iff`, `ClosedSpace`, `subbasicOpen`,
    `subbasicClosed`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_25674

open Set Filter Topology TopologicalSpace
open scoped Pointwise

/-! ### Semilattice-ordered semigroups -/

/-- A *semilattice-ordered semigroup* is a nonempty type `S` equipped with a semigroup
multiplication `*` and a join-semilattice operation `⊔` such that multiplication distributes over
join on both sides (`x * (y ⊔ z) = x * y ⊔ x * z` and `(x ⊔ y) * z = x * z ⊔ y * z`). -/
class IsSemilatticeOrderedSemigroup (S : Type*) [Semigroup S] [SemilatticeSup S] : Prop where
  /-- The underlying carrier is nonempty. -/
  nonempty : Nonempty S
  /-- Left distributivity of multiplication over join. -/
  mul_sup (x y z : S) : x * (y ⊔ z) = x * y ⊔ x * z
  /-- Right distributivity of multiplication over join. -/
  sup_mul (x y z : S) : (x ⊔ y) * z = x * z ⊔ y * z

scoped instance instNonemptyOfIsSemilatticeOrderedSemigroup (S : Type*) [Semigroup S]
    [SemilatticeSup S] [h : IsSemilatticeOrderedSemigroup S] : Nonempty S :=
  h.nonempty

/-- In a join-semilattice, `x ≤ y` holds if and only if `x ⊔ y = y`. -/
theorem le_iff_sup_eq_right {S : Type*} [SemilatticeSup S] (x y : S) : x ≤ y ↔ x ⊔ y = y :=
  sup_eq_right.symm

section SemilatticeOrderedSemigroup

variable {S : Type*} [Semigroup S] [SemilatticeSup S] [IsSemilatticeOrderedSemigroup S]

/-- Left multiplication in a semilattice-ordered semigroup is order-preserving. -/
theorem mul_le_mul_left_of_le {y z : S} (h : y ≤ z) (x : S) : x * y ≤ x * z := by
  rw [le_iff_sup_eq_right] at h ⊢
  rw [← IsSemilatticeOrderedSemigroup.mul_sup, h]

/-- Right multiplication in a semilattice-ordered semigroup is order-preserving. -/
theorem mul_le_mul_right_of_le {x y : S} (h : x ≤ y) (z : S) : x * z ≤ y * z := by
  rw [le_iff_sup_eq_right] at h ⊢
  rw [← IsSemilatticeOrderedSemigroup.sup_mul, h]

/-- Multiplication in a semilattice-ordered semigroup is monotone in both arguments. -/
theorem mul_le_mul_of_le {x y u v : S} (hxy : x ≤ y) (huv : u ≤ v) : x * u ≤ y * v :=
  (mul_le_mul_left_of_le huv x).trans (mul_le_mul_right_of_le hxy v)

end SemilatticeOrderedSemigroup

/-- An additively idempotent non-unital semiring induces a join-semilattice structure with
`x ⊔ y := x + y`. -/
@[instance_reducible]
def semilatticeSupOfIdempotentSemiring (R : Type*) [NonUnitalSemiring R]
    (hidem : ∀ x : R, x + x = x) : SemilatticeSup R where
  sup := (· + ·)
  le x y := x + y = y
  le_refl := hidem
  le_trans x y z hxy hyz := by rw [← hyz, ← add_assoc, hxy]
  le_antisymm x y hxy hyx := by rw [← hyx, add_comm, hxy]
  le_sup_left x y := by rw [← add_assoc, hidem]
  le_sup_right x y := by rw [add_comm x y, ← add_assoc, hidem, add_comm]
  sup_le x y z hxz hyz := by rw [add_assoc, hyz, hxz]

/-- Every additively idempotent non-unital semiring forms a semilattice-ordered semigroup under
multiplication and `x ⊔ y := x + y`. -/
theorem isSemilatticeOrderedSemigroup_of_idempotent_semiring (R : Type*) [NonUnitalSemiring R]
    (hidem : ∀ x : R, x + x = x) :
    @IsSemilatticeOrderedSemigroup R _ (semilatticeSupOfIdempotentSemiring R hidem) :=
  let _ := semilatticeSupOfIdempotentSemiring R hidem
  { nonempty := ⟨0⟩
    mul_sup := mul_add
    sup_mul := add_mul }

/-! ### Closure operator properties -/

/-- A closure operator `c` on `Set S` is *algebraic* (of finite type) if every closure `c A` is the
union of `c F` over all finite subsets `F ⊆ A`. -/
def IsAlgebraicClosure {S : Type*} (c : ClosureOperator (Set S)) : Prop :=
  ∀ A : Set S, c A = ⋃ (F : Finset S) (_ : (F : Set S) ⊆ A), c (F : Set S)

theorem isAlgebraicClosure_def {S : Type*} (c : ClosureOperator (Set S)) :
    IsAlgebraicClosure c ↔
      ∀ A : Set S, c A = ⋃ (F : Finset S) (_ : (F : Set S) ⊆ A), c (F : Set S) :=
  Iff.rfl

/-- Under an algebraic closure operator, an element belongs to `c A` if and only if it belongs to
`c F` for some finite subset `F ⊆ A`. -/
theorem IsAlgebraicClosure.mem_closure_iff {S : Type*} {c : ClosureOperator (Set S)}
    (hc : IsAlgebraicClosure c) {A : Set S} {x : S} :
    x ∈ c A ↔ ∃ F : Finset S, (F : Set S) ⊆ A ∧ x ∈ c (F : Set S) := by
  conv_lhs => rw [hc A]
  simp

/-- Under an algebraic closure operator, a finite subset `G` is contained in `c A` if and only if
`G ⊆ c F` for some finite subset `F ⊆ A`. -/
theorem IsAlgebraicClosure.finset_subset_closure_iff {S : Type*} {c : ClosureOperator (Set S)}
    (hc : IsAlgebraicClosure c) {G : Finset S} {A : Set S} :
    (G : Set S) ⊆ c A ↔ ∃ F : Finset S, (F : Set S) ⊆ A ∧ (G : Set S) ⊆ c (F : Set S) := by
  classical
  constructor
  · intro hG
    have hex : ∀ g : G, ∃ F : Finset S, (F : Set S) ⊆ A ∧ g.1 ∈ c (F : Set S) :=
      fun g ↦ hc.mem_closure_iff.1 (hG g.2)
    choose B hBA hgB using hex
    refine ⟨G.attach.biUnion B, ?_, ?_⟩
    · intro z hz
      obtain ⟨g, _, hzg⟩ := Finset.mem_biUnion.1 (Finset.mem_coe.1 hz)
      exact hBA g hzg
    · intro g hg
      have hsub : (B ⟨g, hg⟩ : Set S) ⊆ (G.attach.biUnion B : Finset S) := by
        intro z hz
        exact Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨⟨g, hg⟩, Finset.mem_attach _ _, hz⟩)
      exact c.monotone hsub (hgB ⟨g, hg⟩)
  · rintro ⟨F, hFA, hGF⟩
    exact hGF.trans (c.monotone hFA)

/-- A closure operator `c` on `Set S` is *multiplicative* if `c (A * B) = c (c A * c B)` for all
subsets `A, B ⊆ S`. -/
def IsMultiplicativeClosure {S : Type*} [Mul S] (c : ClosureOperator (Set S)) : Prop :=
  ∀ A B : Set S, c (A * B) = c (c A * c B)

@[simp]
theorem isMultiplicativeClosure_iff {S : Type*} [Mul S] (c : ClosureOperator (Set S)) :
    IsMultiplicativeClosure c ↔ ∀ A B : Set S, c (A * B) = c (c A * c B) :=
  Iff.rfl

/-- For any closure operator `c` on `Set S`, `c (A * B) ⊆ c (c A * c B)` always holds. -/
theorem closure_mul_subset_closure_mul_closure {S : Type*} [Mul S]
    (c : ClosureOperator (Set S)) (A B : Set S) :
    c (A * B) ⊆ c (c A * c B) :=
  c.monotone (Set.mul_subset_mul (c.le_closure A) (c.le_closure B))

/-- A closure operator `c` on `Set S` is *order-compatible* if `x ≤ y` implies `c {x} ⊆ c {y}` for
all `x, y ∈ S`. -/
def IsOrderCompatibleClosure {S : Type*} [LE S] (c : ClosureOperator (Set S)) : Prop :=
  ∀ ⦃x y : S⦄, x ≤ y → c {x} ⊆ c {y}

@[simp]
theorem isOrderCompatibleClosure_iff {S : Type*} [LE S] (c : ClosureOperator (Set S)) :
    IsOrderCompatibleClosure c ↔ ∀ ⦃x y : S⦄, x ≤ y → c {x} ⊆ c {y} :=
  Iff.rfl

/-! ### Spectral spaces, patch topology, and ultrafilter criterion -/

/-- A spectral map between topological spaces is continuous with respect to their patch
(constructible) topologies. -/
theorem spectrality_implies_continuity_in_the_patch_topology {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f : X → Y} (hf : IsSpectralMap f) :
    Continuous[constructibleTopology X, constructibleTopology Y] f :=
  hf.continuous_constructibleTopology

/-- A spectral space equipped with its patch (constructible) topology is quasi-compact and
Hausdorff. -/
theorem spectral_space_with_patch_top_is_compact (X : Type*) [TopologicalSpace X]
    [SpectralSpace X] :
    CompactSpace (WithConstructibleTopology X) ∧ T2Space (WithConstructibleTopology X) :=
  ⟨inferInstance, inferInstance⟩

/-- The product of two spectral spaces is a spectral space. -/
theorem spectralSpace_prod (X Y : Type*) [tX : TopologicalSpace X] [tY : TopologicalSpace Y]
    [SpectralSpace X] [SpectralSpace Y] : SpectralSpace (X × Y) := by
  have hb := (PrespectralSpace.isTopologicalBasis (X := X)).prod
    (PrespectralSpace.isTopologicalBasis (X := Y))
  have hgen := hb.eq_generateFrom
  have hc : @CompactSpace (X × Y)
      (@instTopologicalSpaceProd X Y (constructibleTopology X) (constructibleTopology Y)) := by
    refine @Function.Surjective.compactSpace
      (WithConstructibleTopology X × WithConstructibleTopology Y) (X × Y) _
      (@instTopologicalSpaceProd X Y (constructibleTopology X) (constructibleTopology Y))
      (fun q ↦ (WithTopology.ofTopology q.1, WithTopology.ofTopology q.2)) ?_ inferInstance ?_
    · refine (@continuous_prodMk
        (WithConstructibleTopology X × WithConstructibleTopology Y) X Y _
        (constructibleTopology X) (constructibleTopology Y) _ _).2 ⟨?_, ?_⟩
      · exact @Continuous.comp _ _ _ _ _ (constructibleTopology X) _ _
          (WithTopology.continuous_ofTopology (constructibleTopology X)) continuous_fst
      · exact @Continuous.comp _ _ _ _ _ (constructibleTopology Y) _ _
          (WithTopology.continuous_ofTopology (constructibleTopology Y)) continuous_snd
    · rintro ⟨x, y⟩
      exact ⟨(WithTopology.toTopology _ x, WithTopology.toTopology _ y), rfl⟩
  have hT0 : @T0Space (X × Y) (@instTopologicalSpaceProd X Y tX tY) := inferInstance
  refine @TauCeti.spectralSpace_of_isClopen_generateFrom (X × Y) _
    (@instTopologicalSpaceProd X Y (constructibleTopology X) (constructibleTopology Y))
    (@instTopologicalSpaceProd X Y tX tY) hgen hc ?_ hT0
  rintro W ⟨U, ⟨hUo, hUc⟩, V, ⟨hVo, hVc⟩, rfl⟩
  exact @IsClopen.prod X Y (constructibleTopology X) (constructibleTopology Y) U V
    (hUc.isClopen_constructibleTopology_of_isOpen hUo)
    (hVc.isClopen_constructibleTopology_of_isOpen hVo)

scoped instance instSpectralSpaceProd {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [SpectralSpace X] [SpectralSpace Y] : SpectralSpace (X × Y) :=
  spectralSpace_prod X Y

/-- Canonical homeomorphism `(X × Y)^cons ≃ₜ X^cons × Y^cons` for spectral spaces `X` and `Y`. -/
noncomputable def withConstructibleTopologyProdHomeomorph (X Y : Type*) [TopologicalSpace X]
    [TopologicalSpace Y] [SpectralSpace X] [SpectralSpace Y] :
    WithConstructibleTopology (X × Y) ≃ₜ
      WithConstructibleTopology X × WithConstructibleTopology Y := by
  let e : WithConstructibleTopology (X × Y) ≃
      WithConstructibleTopology X × WithConstructibleTopology Y :=
    { toFun := fun p ↦
        (WithTopology.toTopology (constructibleTopology X) (WithTopology.ofTopology p).1,
         WithTopology.toTopology (constructibleTopology Y) (WithTopology.ofTopology p).2)
      invFun := fun q ↦
        WithTopology.toTopology (constructibleTopology (X × Y))
          (WithTopology.ofTopology q.1, WithTopology.ofTopology q.2)
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfst : IsSpectralMap (Prod.fst : X × Y → X) :=
    ⟨continuous_fst, fun U _ hUc ↦ by
      have heq : (Prod.fst : X × Y → X) ⁻¹' U = U ×ˢ Set.univ := by ext ⟨x, y⟩; simp
      rw [heq]
      exact hUc.prod isCompact_univ⟩
  have hsnd : IsSpectralMap (Prod.snd : X × Y → Y) :=
    ⟨continuous_snd, fun V _ hVc ↦ by
      have heq : (Prod.snd : X × Y → Y) ⁻¹' V = Set.univ ×ˢ V := by ext ⟨x, y⟩; simp
      rw [heq]
      exact isCompact_univ.prod hVc⟩
  have hcont : Continuous e :=
    hfst.continuous_withConstructibleTopology.prodMk hsnd.continuous_withConstructibleTopology
  exact hcont.homeoOfEquivCompactToT2

/-- On a product of spectral spaces, the patch (constructible) topology coincides with the product
of the patch topologies: `(X × Y)^cons = X^cons × Y^cons`. -/
theorem constructibleTopology_prod (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]
    [SpectralSpace X] [SpectralSpace Y] :
    constructibleTopology (X × Y) =
      @instTopologicalSpaceProd X Y (constructibleTopology X) (constructibleTopology Y) := by
  ext W
  let h := withConstructibleTopologyProdHomeomorph X Y
  have hiff := h.symm.isOpen_preimage (s := WithTopology.ofTopology ⁻¹' W)
  rw [WithConstructibleTopology.isOpen_iff] at hiff
  have heq_pre : h.symm ⁻¹' (WithTopology.ofTopology ⁻¹' W) =
      (fun q : WithConstructibleTopology X × WithConstructibleTopology Y ↦
        (WithTopology.ofTopology q.1, WithTopology.ofTopology q.2)) ⁻¹' W := rfl
  rw [heq_pre] at hiff
  constructor
  · intro hW
    have hopenQ : IsOpen ((fun q : WithConstructibleTopology X × WithConstructibleTopology Y ↦
        (WithTopology.ofTopology q.1, WithTopology.ofTopology q.2)) ⁻¹' W) :=
      hiff.2 hW
    have hcont : @Continuous (X × Y)
        (WithConstructibleTopology X × WithConstructibleTopology Y)
        (@instTopologicalSpaceProd X Y (constructibleTopology X) (constructibleTopology Y)) _
        (fun p ↦ (WithTopology.toTopology (constructibleTopology X) p.1,
          WithTopology.toTopology (constructibleTopology Y) p.2)) := by
      refine (@continuous_prodMk (X × Y)
        (WithConstructibleTopology X) (WithConstructibleTopology Y)
        (@instTopologicalSpaceProd X Y (constructibleTopology X) (constructibleTopology Y))
        _ _ _ _).2 ⟨?_, ?_⟩
      · exact @Continuous.comp _ _ _
          (@instTopologicalSpaceProd X Y (constructibleTopology X) (constructibleTopology Y))
          (constructibleTopology X) _ _ _
          (WithTopology.continuous_toTopology (constructibleTopology X))
          (@continuous_fst X Y (constructibleTopology X) (constructibleTopology Y))
      · exact @Continuous.comp _ _ _
          (@instTopologicalSpaceProd X Y (constructibleTopology X) (constructibleTopology Y))
          (constructibleTopology Y) _ _ _
          (WithTopology.continuous_toTopology (constructibleTopology Y))
          (@continuous_snd X Y (constructibleTopology X) (constructibleTopology Y))
    exact @IsOpen.preimage _ _
      (@instTopologicalSpaceProd X Y (constructibleTopology X) (constructibleTopology Y)) _ _
      hcont _ hopenQ
  · intro hW
    refine hiff.1 ?_
    have hcont : @Continuous (WithConstructibleTopology X × WithConstructibleTopology Y) (X × Y)
        _ (@instTopologicalSpaceProd X Y (constructibleTopology X) (constructibleTopology Y))
        (fun q ↦ (WithTopology.ofTopology q.1, WithTopology.ofTopology q.2)) := by
      refine (@continuous_prodMk
        (WithConstructibleTopology X × WithConstructibleTopology Y) X Y _
        (constructibleTopology X) (constructibleTopology Y) _ _).2 ⟨?_, ?_⟩
      · exact @Continuous.comp _ _ _ _ _ (constructibleTopology X) _ _
          (WithTopology.continuous_ofTopology (constructibleTopology X)) continuous_fst
      · exact @Continuous.comp _ _ _ _ _ (constructibleTopology Y) _ _
          (WithTopology.continuous_ofTopology (constructibleTopology Y)) continuous_snd
    exact @IsOpen.preimage _ _ _
      (@instTopologicalSpaceProd X Y (constructibleTopology X) (constructibleTopology Y))
      _ hcont _ hW

/-- In a spectral space, every subset that is closed in the patch topology and stable under
specialization is closed in the spectral topology. -/
theorem closed_in_patch_and_stable_under_specialization_is_closed {X : Type*}
    [TopologicalSpace X] [SpectralSpace X] {E : Set X}
    (hpatch : IsClosed[constructibleTopology X] E) (hspec : StableUnderSpecialization E) :
    IsClosed E :=
  (TauCeti.isProConstructible_iff_isClosed.2 hpatch).isClosed_iff_stableUnderSpecialization.2 hspec

/-- The ultrafilter subbasis locus
`X_𝕊(U) = {x ∈ X | ∀ S ∈ 𝕊, x ∈ S ↔ S ∈ U}` appearing in Finocchiaro's ultrafilter criterion. -/
def ultrafilterSubbasisLocus {X : Type*} (𝕊 : Set (Set X)) (U : Ultrafilter X) : Set X :=
  {x : X | ∀ S ∈ 𝕊, x ∈ S ↔ S ∈ U}

@[simp]
theorem mem_ultrafilterSubbasisLocus_iff {X : Type*} {𝕊 : Set (Set X)} {U : Ultrafilter X}
    {x : X} : x ∈ ultrafilterSubbasisLocus 𝕊 U ↔ ∀ S ∈ 𝕊, x ∈ S ↔ S ∈ U :=
  Iff.rfl

/-- Finocchiaro's ultrafilter criterion: a topological space `X` is spectral if and only if it is
`T₀` and admits an open subbasis `𝕊` such that `ultrafilterSubbasisLocus 𝕊 U` is nonempty for
every ultrafilter `U` on `X`. -/
theorem ultrafilter_criterion (X : Type*) [t : TopologicalSpace X] :
    SpectralSpace X ↔
      T0Space X ∧ ∃ 𝕊 : Set (Set X), t = generateFrom 𝕊 ∧
        ∀ U : Ultrafilter X, (ultrafilterSubbasisLocus 𝕊 U).Nonempty := by
  constructor
  · intro hspec
    refine ⟨inferInstance, {S : Set X | IsOpen S ∧ IsCompact S},
      (PrespectralSpace.isTopologicalBasis (X := X)).eq_generateFrom, fun U ↦ ?_⟩
    let Ucons : Ultrafilter (WithConstructibleTopology X) :=
      U.map (WithTopology.toTopology (constructibleTopology X))
    obtain ⟨y, -, hyU⟩ := isCompact_iff_ultrafilter_le_nhds.1
      (isCompact_univ : IsCompact (Set.univ : Set (WithConstructibleTopology X)))
      Ucons (Filter.le_principal_iff.2 Filter.univ_mem)
    refine ⟨WithTopology.ofTopology y, fun S ⟨hSo, hSc⟩ ↦ ?_⟩
    have hclopen : IsClopen (WithTopology.ofTopology ⁻¹' S :
        Set (WithConstructibleTopology X)) :=
      hSc.isClopen_preimage_ofTopology_of_isOpen hSo
    constructor
    · intro hxS
      exact hyU (hclopen.isOpen.mem_nhds hxS)
    · intro hSU
      by_contra hxnotS
      have hcompl : Sᶜ ∈ (U : Filter X) := hyU (hclopen.compl.isOpen.mem_nhds hxnotS)
      exact Filter.empty_notMem (U : Filter X) (by simpa using Filter.inter_mem hSU hcompl)
  · rintro ⟨hT0, 𝕊, ht𝕊, hU⟩
    let 𝔹 : Set (Set X) := 𝕊 ∪ compl '' 𝕊
    have hcomp : @CompactSpace X (generateFrom 𝔹) := by
      refine @CompactSpace.mk X (generateFrom 𝔹)
        ((@isCompact_iff_ultrafilter_le_nhds X (generateFrom 𝔹) Set.univ).2 fun U _ ↦ ?_)
      obtain ⟨x, hx⟩ := hU U
      refine ⟨x, Set.mem_univ x, ?_⟩
      rw [@nhds_generateFrom X 𝔹, le_iInf₂_iff]
      rintro T ⟨hxT, hT𝕊 | ⟨S, hS𝕊, rfl⟩⟩
      · exact Filter.le_principal_iff.2 ((hx T hT𝕊).1 hxT)
      · rw [Filter.le_principal_iff]
        rcases U.mem_or_compl_mem S with hSU | hScU
        · exfalso
          exact hxT ((hx S hS𝕊).2 hSU)
        · exact hScU
    have hclopen : ∀ S ∈ 𝕊, @IsClopen X (generateFrom 𝔹) S := by
      intro S hS
      refine ⟨(@isOpen_compl_iff X S (generateFrom 𝔹)).1
        (@isOpen_generateFrom_of_mem X 𝔹 Sᶜ (Or.inr ⟨S, hS, rfl⟩)),
        @isOpen_generateFrom_of_mem X 𝔹 S (Or.inl hS)⟩
    exact @TauCeti.spectralSpace_of_isClopen_generateFrom X 𝕊 (generateFrom 𝔹) t
      ht𝕊 hcomp hclopen hT0

/-! ### Hull-kernel topology on `P(S)` and subspace `X` of `cl`-closed sets -/

/-- The power set `P(S)` endowed with the hull-kernel topology, whose open subbasis consists of
the sets `D(F) = {A ⊆ S | F ⊈ A}` for finite subsets `F ⊆ S`. -/
@[ext]
structure HullKernel (S : Type*) where
  /-- Underlying subset of `S`. -/
  toSet : Set S

/-- Basic hull-kernel open set `D(E) = {A ∈ P(S) | E ⊈ A}`. -/
def hullKernelD {S : Type*} (E : Set S) : Set (HullKernel S) :=
  {A : HullKernel S | ¬ E ⊆ A.toSet}

/-- Basic hull-kernel closed set `V(E) = {A ∈ P(S) | E ⊆ A}`. -/
def hullKernelV {S : Type*} (E : Set S) : Set (HullKernel S) :=
  {A : HullKernel S | E ⊆ A.toSet}

@[simp]
theorem mem_hullKernelD_iff {S : Type*} {E : Set S} {A : HullKernel S} :
    A ∈ hullKernelD E ↔ ¬ E ⊆ A.toSet :=
  Iff.rfl

@[simp]
theorem mem_hullKernelV_iff {S : Type*} {E : Set S} {A : HullKernel S} :
    A ∈ hullKernelV E ↔ E ⊆ A.toSet :=
  Iff.rfl

@[simp]
theorem compl_hullKernelD {S : Type*} (E : Set S) :
    (hullKernelD E)ᶜ = hullKernelV E := by
  ext A
  simp

@[simp]
theorem compl_hullKernelV {S : Type*} (E : Set S) :
    (hullKernelV E)ᶜ = hullKernelD E := by
  ext A
  simp

theorem hullKernelD_eq_biUnion {S : Type*} (E : Set S) :
    hullKernelD E = ⋃ x ∈ E, hullKernelD ({x} : Set S) := by
  ext A
  simp [Set.subset_def]

theorem hullKernelV_eq_biInter {S : Type*} (E : Set S) :
    hullKernelV E = ⋂ x ∈ E, hullKernelV ({x} : Set S) := by
  ext A
  simp [Set.subset_def]

/-- Open subbasis `{D(F) | F ∈ P_fin(S)}` defining the hull-kernel topology on `P(S)`. -/
def hullKernelSubbasis (S : Type*) : Set (Set (HullKernel S)) :=
  Set.range fun F : Finset S ↦ hullKernelD (F : Set S)

@[simp]
theorem mem_hullKernelSubbasis_iff {S : Type*} {U : Set (HullKernel S)} :
    U ∈ hullKernelSubbasis S ↔ ∃ F : Finset S, hullKernelD (F : Set S) = U :=
  Iff.rfl

instance instTopologicalSpaceHullKernel (S : Type*) : TopologicalSpace (HullKernel S) :=
  generateFrom (hullKernelSubbasis S)

theorem isOpen_hullKernelD_finset {S : Type*} (F : Finset S) :
    IsOpen (hullKernelD (F : Set S)) :=
  isOpen_generateFrom_of_mem ⟨F, rfl⟩

theorem isClosed_hullKernelV_finset {S : Type*} (F : Finset S) :
    IsClosed (hullKernelV (F : Set S)) := by
  rw [← compl_hullKernelD]
  exact (isOpen_hullKernelD_finset F).isClosed_compl

theorem isOpen_hullKernelD_singleton {S : Type*} (x : S) :
    IsOpen (hullKernelD ({x} : Set S)) := by
  simpa using isOpen_hullKernelD_finset ({x} : Finset S)

theorem isClosed_hullKernelV_singleton {S : Type*} (x : S) :
    IsClosed (hullKernelV ({x} : Set S)) := by
  simpa using isClosed_hullKernelV_finset ({x} : Finset S)

theorem isOpen_hullKernelD {S : Type*} (E : Set S) : IsOpen (hullKernelD E) := by
  rw [hullKernelD_eq_biUnion]
  exact isOpen_biUnion fun x _ ↦ isOpen_hullKernelD_singleton x

theorem isClosed_hullKernelV {S : Type*} (E : Set S) : IsClosed (hullKernelV E) := by
  rw [← compl_hullKernelD]
  exact (isOpen_hullKernelD E).isClosed_compl

instance instT0SpaceHullKernel (S : Type*) : T0Space (HullKernel S) := by
  rw [t0Space_iff_inseparable]
  intro A B hAB
  ext x
  have hmem := hAB.mem_open_iff (isOpen_hullKernelD_singleton x)
  simpa [not_iff_not] using hmem

instance instSpectralSpaceHullKernel (S : Type*) : SpectralSpace (HullKernel S) := by
  classical
  let e : HullKernel S ≃ (S → Bool) :=
    { toFun := fun A s ↦ decide (s ∈ A.toSet)
      invFun := fun f ↦ ⟨{s | f s = true}⟩
      left_inv := fun A ↦ by ext s; simp
      right_inv := fun f ↦ by funext s; cases h : f s <;> simp [h] }
  let tCantor : TopologicalSpace (HullKernel S) := TopologicalSpace.induced e inferInstance
  have hcomp : @CompactSpace (HullKernel S) tCantor :=
    Homeomorph.compactSpace (Equiv.toHomeomorphOfIsInducing e ⟨rfl⟩).symm
  have hclopen_single : ∀ s : S, @IsClopen (HullKernel S) tCantor (hullKernelD ({s} : Set S)) := by
    intro s
    have heq : hullKernelD ({s} : Set S) = e ⁻¹' ((fun f : S → Bool ↦ f s) ⁻¹' {false}) := by
      ext A
      simp [e]
    rw [heq]
    exact @IsClopen.preimage _ _ tCantor _ _
      (IsClopen.preimage (isClopen_discrete {false}) (continuous_apply s)) e continuous_induced_dom
  have hclopen : ∀ U ∈ hullKernelSubbasis S, @IsClopen (HullKernel S) tCantor U := by
    rintro _ ⟨F, rfl⟩
    dsimp only
    have heq : hullKernelD (F : Set S) = ⋃ s ∈ F, hullKernelD ({s} : Set S) := by
      rw [hullKernelD_eq_biUnion]
      simp
    rw [heq]
    exact @isClopen_biUnion_finset (HullKernel S) tCantor _ F
      (fun s ↦ hullKernelD ({s} : Set S)) fun s _ ↦ hclopen_single s
  exact @TauCeti.spectralSpace_of_isClopen_generateFrom (HullKernel S) (hullKernelSubbasis S)
    tCantor (instTopologicalSpaceHullKernel S) rfl hcomp hclopen (instT0SpaceHullKernel S)

/-- Every subbasic open subset `D(F)` (`F` finite) is quasi-compact in `HullKernel S`. -/
theorem isCompact_hullKernelD {S : Type*} (F : Finset S) :
    IsCompact (hullKernelD (F : Set S)) := by
  classical
  let e : HullKernel S ≃ (S → Bool) :=
    { toFun := fun A s ↦ decide (s ∈ A.toSet)
      invFun := fun f ↦ ⟨{s | f s = true}⟩
      left_inv := fun A ↦ by ext s; simp
      right_inv := fun f ↦ by funext s; cases h : f s <;> simp [h] }
  let tCantor : TopologicalSpace (HullKernel S) := TopologicalSpace.induced e inferInstance
  have hcomp : @CompactSpace (HullKernel S) tCantor :=
    Homeomorph.compactSpace (Equiv.toHomeomorphOfIsInducing e ⟨rfl⟩).symm
  have hclopen_single : ∀ s : S, @IsClopen (HullKernel S) tCantor (hullKernelD ({s} : Set S)) := by
    intro s
    have heq : hullKernelD ({s} : Set S) = e ⁻¹' ((fun f : S → Bool ↦ f s) ⁻¹' {false}) := by
      ext A
      simp [e]
    rw [heq]
    exact @IsClopen.preimage _ _ tCantor _ _
      (IsClopen.preimage (isClopen_discrete {false}) (continuous_apply s)) e continuous_induced_dom
  have hclopen : ∀ U ∈ hullKernelSubbasis S, @IsClopen (HullKernel S) tCantor U := by
    rintro _ ⟨G, rfl⟩
    dsimp only
    have heq : hullKernelD (G : Set S) = ⋃ s ∈ G, hullKernelD ({s} : Set S) := by
      rw [hullKernelD_eq_biUnion]
      simp
    rw [heq]
    exact @isClopen_biUnion_finset (HullKernel S) tCantor _ G
      (fun s ↦ hullKernelD ({s} : Set S)) fun s _ ↦ hclopen_single s
  exact @TauCeti.isCompact_of_isClopen_generateFrom (HullKernel S) (hullKernelSubbasis S)
    tCantor (instTopologicalSpaceHullKernel S) rfl hcomp hclopen _ ⟨F, rfl⟩

/-- In the hull-kernel topology on `P(S)`, `B ∈ closure {A}` (i.e. `A ⤳ B`) holds if and only if
`A ⊆ B`. -/
theorem specializes_hullKernel_iff {S : Type*} {A B : HullKernel S} :
    (A ⤳ B) ↔ A.toSet ⊆ B.toSet := by
  rw [specializes_iff_forall_open]
  constructor
  · intro h x hxA
    by_contra hxB
    exact (h (hullKernelD ({x} : Set S)) (isOpen_hullKernelD_singleton x) (by simpa using hxB))
      (by simpa using hxA)
  · intro hAB U hUo hBU
    have hb := isTopologicalBasis_of_subbasis (rfl :
      instTopologicalSpaceHullKernel S = generateFrom (hullKernelSubbasis S))
    obtain ⟨V, ⟨f, ⟨_, hfsub⟩, rfl⟩, hBV, hVU⟩ := hb.exists_subset_of_mem_open hBU hUo
    refine hVU (Set.mem_sInter.2 fun W hWf ↦ ?_)
    obtain ⟨F, rfl⟩ := hfsub hWf
    have hBF : ¬ (F : Set S) ⊆ B.toSet := Set.mem_sInter.1 hBV _ hWf
    exact fun hAF ↦ hBF (hAF.trans hAB)

/-- The subset `{A ∈ P(S) | c(A) = A}` of `HullKernel S` consisting of `c`-closed subsets. -/
def closedSubspaceSet {S : Type*} (c : ClosureOperator (Set S)) : Set (HullKernel S) :=
  {A : HullKernel S | c.IsClosed A.toSet}

@[simp]
theorem mem_closedSubspaceSet_iff {S : Type*} {c : ClosureOperator (Set S)} {A : HullKernel S} :
    A ∈ closedSubspaceSet c ↔ c.IsClosed A.toSet :=
  Iff.rfl

/-- The topological space `X = {A ∈ P(S) | c(A) = A}` endowed with the subspace topology induced
by the hull-kernel topology on `HullKernel S`. -/
abbrev ClosedSpace {S : Type*} (c : ClosureOperator (Set S)) : Type _ :=
  ↥(closedSubspaceSet c)

/-- Underlying subset of `S` represented by an element of `ClosedSpace c`. -/
def ClosedSpace.carrier {S : Type*} {c : ClosureOperator (Set S)} (A : ClosedSpace c) : Set S :=
  A.1.toSet

@[simp]
theorem ClosedSpace.carrier_mk {S : Type*} {c : ClosureOperator (Set S)} (A : Set S)
    (hA : c.IsClosed A) : ClosedSpace.carrier (c := c) ⟨⟨A⟩, hA⟩ = A :=
  rfl

@[simp]
theorem ClosedSpace.closure_carrier {S : Type*} {c : ClosureOperator (Set S)}
    (A : ClosedSpace c) : c A.carrier = A.carrier :=
  A.2.closure_eq

@[ext]
theorem ClosedSpace.ext {S : Type*} {c : ClosureOperator (Set S)} {A B : ClosedSpace c}
    (h : A.carrier = B.carrier) : A = B :=
  Subtype.ext (HullKernel.ext h)

instance instPartialOrderClosedSpace {S : Type*} (c : ClosureOperator (Set S)) :
    PartialOrder (ClosedSpace c) where
  le A B := A.carrier ⊆ B.carrier
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h1 h2 := ClosedSpace.ext (Set.Subset.antisymm h1 h2)

@[simp]
theorem ClosedSpace.le_iff_subset {S : Type*} {c : ClosureOperator (Set S)}
    {A B : ClosedSpace c} : A ≤ B ↔ A.carrier ⊆ B.carrier := by
  rfl

/-- Construct an element of `ClosedSpace c` by taking the `c`-closure of any `A ⊆ S`. -/
def ClosedSpace.ofClosure {S : Type*} (c : ClosureOperator (Set S)) (A : Set S) : ClosedSpace c :=
  ⟨⟨c A⟩, c.isClosed_closure A⟩

@[simp]
theorem ClosedSpace.carrier_ofClosure {S : Type*} (c : ClosureOperator (Set S)) (A : Set S) :
    (ClosedSpace.ofClosure c A).carrier = c A := by
  rfl

/-- Specialization in `ClosedSpace c` coincides with set inclusion. -/
theorem specializes_closedSpace_iff {S : Type*} {c : ClosureOperator (Set S)}
    {A B : ClosedSpace c} : (A ⤳ B) ↔ A.carrier ⊆ B.carrier := by
  rw [← Topology.IsInducing.subtypeVal.specializes_iff, specializes_hullKernel_iff]
  rfl

/-- Subbasic open subset `D_X(E) = D(E) ∩ X = {A ∈ X | E ⊈ A}` in `ClosedSpace c`. -/
def subbasicOpen {S : Type*} (c : ClosureOperator (Set S)) (E : Set S) : Set (ClosedSpace c) :=
  {A : ClosedSpace c | ¬ E ⊆ A.carrier}

/-- Subbasic closed subset `V_X(E) = V(E) ∩ X = {A ∈ X | E ⊆ A}` in `ClosedSpace c`. -/
def subbasicClosed {S : Type*} (c : ClosureOperator (Set S)) (E : Set S) : Set (ClosedSpace c) :=
  {A : ClosedSpace c | E ⊆ A.carrier}

@[simp]
theorem mem_subbasicOpen_iff {S : Type*} {c : ClosureOperator (Set S)} {E : Set S}
    {A : ClosedSpace c} : A ∈ subbasicOpen c E ↔ ¬ E ⊆ A.carrier := by
  rfl

@[simp]
theorem mem_subbasicClosed_iff {S : Type*} {c : ClosureOperator (Set S)} {E : Set S}
    {A : ClosedSpace c} : A ∈ subbasicClosed c E ↔ E ⊆ A.carrier := by
  rfl

@[simp]
theorem compl_subbasicOpen {S : Type*} (c : ClosureOperator (Set S)) (E : Set S) :
    (subbasicOpen c E)ᶜ = subbasicClosed c E := by
  ext A
  simp

@[simp]
theorem compl_subbasicClosed {S : Type*} (c : ClosureOperator (Set S)) (E : Set S) :
    (subbasicClosed c E)ᶜ = subbasicOpen c E := by
  ext A
  simp

theorem subbasicOpen_eq_preimage {S : Type*} (c : ClosureOperator (Set S)) (E : Set S) :
    subbasicOpen c E = Subtype.val ⁻¹' hullKernelD E := by
  rfl

theorem subbasicClosed_eq_preimage {S : Type*} (c : ClosureOperator (Set S)) (E : Set S) :
    subbasicClosed c E = Subtype.val ⁻¹' hullKernelV E := by
  rfl

theorem isOpen_subbasicOpen {S : Type*} (c : ClosureOperator (Set S)) (E : Set S) :
    IsOpen (subbasicOpen c E) :=
  (isOpen_hullKernelD E).preimage continuous_subtype_val

theorem isClosed_subbasicClosed {S : Type*} (c : ClosureOperator (Set S)) (E : Set S) :
    IsClosed (subbasicClosed c E) :=
  (isClosed_hullKernelV E).preimage continuous_subtype_val

theorem subbasicOpen_eq_biUnion {S : Type*} (c : ClosureOperator (Set S)) (E : Set S) :
    subbasicOpen c E = ⋃ x ∈ E, subbasicOpen c ({x} : Set S) := by
  ext A
  simp [Set.subset_def]

theorem subbasicClosed_eq_biInter {S : Type*} (c : ClosureOperator (Set S)) (E : Set S) :
    subbasicClosed c E = ⋂ x ∈ E, subbasicClosed c ({x} : Set S) := by
  ext A
  simp [Set.subset_def]

/-- The family `{D_X(F) | F ∈ P_fin(S)}` is an open subbasis of `ClosedSpace c`. -/
theorem eq_generateFrom_subbasicOpen {S : Type*} (c : ClosureOperator (Set S)) :
    (inferInstance : TopologicalSpace (ClosedSpace c)) =
      generateFrom (Set.range fun F : Finset S ↦ subbasicOpen c (F : Set S)) := by
  change TopologicalSpace.induced Subtype.val (generateFrom (hullKernelSubbasis S)) = _
  rw [induced_generateFrom_eq]
  congr 1
  ext U
  simp [hullKernelSubbasis, subbasicOpen_eq_preimage]

/-! ### Induced binary operation, translations, and finitely generated closed sets -/

/-- Binary operation `A ⋆ B := (A * B)^cl` induced on `ClosedSpace c` by the multiplication on
`S`. -/
def inducedOp {S : Type*} [Mul S] (c : ClosureOperator (Set S))
    (A B : ClosedSpace c) : ClosedSpace c :=
  ClosedSpace.ofClosure c (A.carrier * B.carrier)

@[simp]
theorem carrier_inducedOp {S : Type*} [Mul S] (c : ClosureOperator (Set S))
    (A B : ClosedSpace c) :
    (inducedOp c A B).carrier = c (A.carrier * B.carrier) := by
  rfl

/-- Uncurried binary map `⋆ : X × X → X` on `ClosedSpace c`. -/
def inducedMap {S : Type*} [Mul S] (c : ClosureOperator (Set S)) :
    ClosedSpace c × ClosedSpace c → ClosedSpace c :=
  fun p ↦ inducedOp c p.1 p.2

@[simp]
theorem inducedMap_apply {S : Type*} [Mul S] (c : ClosureOperator (Set S))
    (p : ClosedSpace c × ClosedSpace c) :
    inducedMap c p = inducedOp c p.1 p.2 := by
  rfl

/-- Right translation `R_B : X → X` given by `R_B(A) = A ⋆ B`. -/
def rightTrans {S : Type*} [Mul S] (c : ClosureOperator (Set S)) (B : ClosedSpace c) :
    ClosedSpace c → ClosedSpace c :=
  fun A ↦ inducedOp c A B

@[simp]
theorem rightTrans_apply {S : Type*} [Mul S] (c : ClosureOperator (Set S))
    (B A : ClosedSpace c) : rightTrans c B A = inducedOp c A B := by
  rfl

/-- Left translation `L_A : X → X` given by `L_A(B) = A ⋆ B`. -/
def leftTrans {S : Type*} [Mul S] (c : ClosureOperator (Set S)) (A : ClosedSpace c) :
    ClosedSpace c → ClosedSpace c :=
  fun B ↦ inducedOp c A B

@[simp]
theorem leftTrans_apply {S : Type*} [Mul S] (c : ClosureOperator (Set S))
    (A B : ClosedSpace c) : leftTrans c A B = inducedOp c A B := by
  rfl

theorem inducedOp_mono {S : Type*} [Mul S] (c : ClosureOperator (Set S))
    {A₁ A₂ B₁ B₂ : ClosedSpace c} (hA : A₁ ≤ A₂) (hB : B₁ ≤ B₂) :
    inducedOp c A₁ B₁ ≤ inducedOp c A₂ B₂ :=
  c.monotone (Set.mul_subset_mul hA hB)

/-- A closed subset `A ∈ X` is *finitely generated* if `A = c(F)` for some finite subset `F ⊆ S`. -/
def IsFinitelyGeneratedClosed {S : Type*} (c : ClosureOperator (Set S))
    (A : ClosedSpace c) : Prop :=
  ∃ F : Finset S, A.carrier = c (F : Set S)

@[simp]
theorem isFinitelyGeneratedClosed_iff {S : Type*} (c : ClosureOperator (Set S))
    (A : ClosedSpace c) :
    IsFinitelyGeneratedClosed c A ↔ ∃ F : Finset S, A.carrier = c (F : Set S) := by
  rfl

/-- The poset `X_fin` of finitely generated `c`-closed subsets of `S`, ordered by inclusion. -/
abbrev FinitelyGeneratedClosed {S : Type*} (c : ClosureOperator (Set S)) : Type _ :=
  {A : ClosedSpace c // IsFinitelyGeneratedClosed c A}

/-- Construct an element of `FinitelyGeneratedClosed c` from a finite subset `F ⊆ S`. -/
def FinitelyGeneratedClosed.ofFinset {S : Type*} (c : ClosureOperator (Set S)) (F : Finset S) :
    FinitelyGeneratedClosed c :=
  ⟨ClosedSpace.ofClosure c (F : Set S), F, ClosedSpace.carrier_ofClosure c (F : Set S)⟩

@[simp]
theorem FinitelyGeneratedClosed.carrier_ofFinset {S : Type*} (c : ClosureOperator (Set S))
    (F : Finset S) :
    (FinitelyGeneratedClosed.ofFinset c F).1.carrier = c (F : Set S) := by
  rfl

end Papers.arxiv_2607_25674
