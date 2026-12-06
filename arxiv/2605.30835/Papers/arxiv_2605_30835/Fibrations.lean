module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Toshihiro Yamaguchi and Shoji Yokura,
"The group of homotopy self-equivalences is a Lax functor", arXiv:2605.30835 (v1),
https://arxiv.org/abs/2605.30835. Original paper copyright (c) 2026 Toshihiro Yamaguchi and
Shoji Yokura, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.AlgebraicTopology.Sphere.DivisionHopf
public import Papers.arxiv_2605_30835.CorrespondenceBicat
public import Papers.arxiv_2605_30835.SelfEquiv
public import Papers.arxiv_2605_30835.UniversalBundle

import PaperLib.AlgebraicTopology.Sphere.HopfDegreeObstruction
import TauCeti.Geometry.Sphere.Circle

/-!
# Strictness of the Homotopy Self-Equivalence Lax Functor on Fibrations

This module formalizes Section 5 (*"On `ℰ` of fibrations"*) of Toshihiro Yamaguchi and Shoji Yokura,
*"The group of homotopy self-equivalences is a Lax functor"* (`arXiv:2605.30835v1`).

Given continuous maps `f : C(X, Y)` and `g : C(Y, Z)`, the fiber-duct inclusion
`ℰ(g) © ℰ(f) ≤ ℰ(g ∘ f)` is an equality when `(f, g)` is an *`ℰ`-strict-functor pair*
(`IsEStrictFunctorPair f g`). We establish:

1. **Invariance and trivial fibrations**: homotopy invariance and homotopy-equivalence diagram
   invariance of `IsEStrictFunctorPair`, strictness on canonical product projections
   `X ↪ X × Z → Z` over path-connected bases, and strictness for every homotopy-trivial fibration
   (`IsHomotopyTrivialFibration.isEStrictFunctorPair`).
2. **Division-algebra Hopf fibrations** (Theorem 5.3):
   - The complex Hopf fibration `S¹ ↪ S³ → S²` satisfies `ℰ(f) = ⊤` and
     `ℰ(g) = {(1, 1), (1, -1)}`, hence `ℰ(g) © ℰ(f) = ⊤ = ℰ(g ∘ f)` and forms an
     `ℰ`-strict-functor pair (`isEStrictFunctorPair_complexHopf`, proved under standard Lean
     axioms).
   - Both the quaternionic Hopf fibration `S³ ↪ S⁷ → S⁴` and the octonionic Hopf fibration
     `S⁷ ↪ S¹⁵ → S⁸` satisfy `ℰ(f) = ⊤` and `ℰ(g) = ⊥ = {(1, 1)}`, so
     `ℰ(g) © ℰ(f) = {(1, 1), (-1, 1)} ≠ ⊤ = ℰ(g ∘ f)` and neither is an `ℰ`-strict-functor pair
     (`not_isEStrictFunctorPair_quaternionicHopf`, `not_isEStrictFunctorPair_octonionicHopf`).
3. **Contractible middle spaces and geometric fibrations** (Theorem 5.8, Corollary 5.11, and
   Remarks 5.12–5.13): whenever `Y` is contractible and `Z` is path-connected, `ℰ(f) = ⊤`,
   `ℰ(g) = ⊤`, `ℰ(g) © ℰ(f) = ⊤`, `(f, g)` is an `ℰ`-strict-functor pair
   (`isEStrictFunctorPair_of_contractibleSpace`), and the subgroup fiber product
   `ℰ(f) ×_{ℰ(Y)} ℰ(g)` is canonically isomorphic to `ℰ(X) × ℰ(Z)`. As corollaries, the based
   loop-path fibration `ΩX ↪ PX → X` over a path-connected space `X` and Milnor's strong-topology
   universal principal `G`-bundle `G ↪ EG → BG` for any topological group `G` are
   `ℰ`-strict-functor pairs, illustrated on `S²` and `Circle` where the self-equivalence groups are
   nontrivial.

## Main declarations

- `IsEStrictFunctorPair`, `isEStrictFunctorPair_iff_le`, `isEStrictFunctorPair_congr`,
  `isEStrictFunctorPair_iff_of_homotopyEquiv`: `ℰ`-strict-functor pairs and their homotopy and
  homotopy-equivalence invariance.
- `prodSliceLeft`, `isEStrictFunctorPair_prodSliceLeft_snd`, `IsHomotopyTrivialFibration`,
  `isHomotopyTrivialFibration_prodSliceLeft_snd`, `IsHomotopyTrivialFibration.isEStrictFunctorPair`:
  homotopy-trivial fibrations over path-connected bases are `ℰ`-strict-functor pairs.
- `mapSelfEquivSubgroup_euclideanComplexHopfFiber`,
  `mem_mapSelfEquivSubgroup_euclideanHopfMap_iff`, `fiberDuct_complexHopf_eq_top`,
  `isEStrictFunctorPair_complexHopf`: `ℰ`-strictness of the complex Hopf fibration `S¹ ↪ S³ → S²`.
- `mapSelfEquivSubgroup_euclideanQuaternionicHopfFiber`,
  `mapSelfEquivSubgroup_euclideanQuaternionicHopfMap`, `mem_fiberDuct_quaternionicHopf_iff`,
  `not_isEStrictFunctorPair_quaternionicHopf`: non-strictness of the quaternionic Hopf fibration
  `S³ ↪ S⁷ → S⁴`.
- `mapSelfEquivSubgroup_euclideanOctonionicHopfFiber`,
  `mapSelfEquivSubgroup_euclideanOctonionicHopfMap`, `mem_fiberDuct_octonionicHopf_iff`,
  `not_isEStrictFunctorPair_octonionicHopf`: non-strictness of the octonionic Hopf fibration
  `S⁷ ↪ S¹⁵ → S⁸`.
- `mapSelfEquivSubgroup_eq_top_of_contractibleSpace_right`,
  `mapSelfEquivSubgroup_eq_top_of_contractibleSpace_left`,
  `fiberDuct_mapSelfEquivSubgroup_eq_top_of_contractibleSpace`,
  `isEStrictFunctorPair_of_contractibleSpace`, `corrFiberProdOfContractibleSpaceMulEquiv`:
  contractible middle spaces and fiber product identification.
- `isEStrictFunctorPair_loopPathFibration`, `isEStrictFunctorPair_milnorUniversalBundle`,
  `isPrincipalBundle_and_isEStrictFunctorPair_milnorUniversalBundle`,
  `nontrivial_and_isEStrictFunctorPair_loopPathFibration_sphere2`,
  `instNontrivialHomotopySelfEquivGroupCircle`,
  `nontrivial_and_isEStrictFunctorPair_milnorUniversalBundle_circle`: loop-path fibrations, Milnor
  strong-topology universal principal bundles, and non-degenerate intended-domain witnesses.

## Source correspondence

Anchored to `YamaYokuLaX.20260529.tex` (`arXiv:2605.30835v1`):

- Section 5, Definition 5.1 (lines 826–828): `IsEStrictFunctorPair`, `isEStrictFunctorPair_iff`,
  `isEStrictFunctorPair_iff_le`, `isEStrictFunctorPair_congr`,
  `isEStrictFunctorPair_iff_of_homotopyEquiv`.
- Section 5, Proposition 5.2 (lines 830–857): `prodSliceLeft`,
  `isEStrictFunctorPair_prodSliceLeft_snd`, `IsHomotopyTrivialFibration`,
  `isHomotopyTrivialFibration_prodSliceLeft_snd`, `IsHomotopyTrivialFibration.isEStrictFunctorPair`,
  `nontrivial_and_isEStrictFunctorPair_prodSliceLeft_spheres`.
- Section 5, Theorem 5.3 and Eqs. (5.4)–(5.7) (lines 867–929):
  `mapSelfEquivSubgroup_euclideanComplexHopfFiber`,
  `mem_mapSelfEquivSubgroup_euclideanHopfMap_iff`, `fiberDuct_complexHopf_eq_top`,
  `isEStrictFunctorPair_complexHopf`, `mapSelfEquivSubgroup_euclideanQuaternionicHopfFiber`,
  `mapSelfEquivSubgroup_euclideanQuaternionicHopfMap`, `mem_fiberDuct_quaternionicHopf_iff`,
  `not_isEStrictFunctorPair_quaternionicHopf`, `mapSelfEquivSubgroup_euclideanOctonionicHopfFiber`,
  `mapSelfEquivSubgroup_euclideanOctonionicHopfMap`, `mem_fiberDuct_octonionicHopf_iff`,
  `not_isEStrictFunctorPair_octonionicHopf`.
- Section 5, Theorem 5.8, Eqs. (5.9)–(5.10), and Remark 5.13 (lines 932–954, 968–982):
  `mapSelfEquivSubgroup_eq_top_of_contractibleSpace_right`,
  `mapSelfEquivSubgroup_eq_top_of_contractibleSpace_left`,
  `fiberDuct_mapSelfEquivSubgroup_eq_top_of_contractibleSpace`,
  `isEStrictFunctorPair_of_contractibleSpace`, `corrFiberProdOfContractibleSpaceMulEquiv`.
- Section 5, Corollary 5.11 and Remark 5.12 (lines 957–965):
  `isEStrictFunctorPair_loopPathFibration`, `isEStrictFunctorPair_milnorUniversalBundle`,
  `isPrincipalBundle_and_isEStrictFunctorPair_milnorUniversalBundle`,
  `nontrivial_and_isEStrictFunctorPair_loopPathFibration_sphere2`,
  `instNontrivialHomotopySelfEquivGroupCircle`,
  `nontrivial_and_isEStrictFunctorPair_milnorUniversalBundle_circle`.
-/

public section

open scoped ContinuousMap Topology Topology.Homotopy

universe u u₁ u₂ u₃ u₁' u₂' u₃'

namespace Papers.arxiv_2605_30835

/-! ### 1. `ℰ`-strict-functor pairs and homotopy / homotopy-equivalence invariance -/

private theorem fiberDuct_mapSelfEquivSubgroup_le_priv {X : Type u₁} {Y : Type u₂} {Z : Type u₃}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) :
    fiberDuct (mapSelfEquivSubgroup g) (mapSelfEquivSubgroup f) ≤
      mapSelfEquivSubgroup (g.comp f) := by
  rintro ⟨uX, uZ⟩ ⟨uY, huf, hug⟩
  obtain ⟨hX, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv uX
  obtain ⟨hY, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv uY
  obtain ⟨hZ, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv uZ
  rw [ofHomotopyEquiv_mem_mapSelfEquivSubgroup_iff] at huf hug ⊢
  have h1 : ((g.comp f).comp hX.toFun).Homotopic ((g.comp hY.toFun).comp f) := by
    rw [g.comp_assoc f hX.toFun, g.comp_assoc hY.toFun f]
    exact (ContinuousMap.Homotopic.refl g).comp huf
  have h2 : ((g.comp hY.toFun).comp f).Homotopic (hZ.toFun.comp (g.comp f)) := by
    rw [← hZ.toFun.comp_assoc g f]
    exact hug.comp (ContinuousMap.Homotopic.refl f)
  exact h1.trans h2

/-- Two composable continuous maps `f : C(X, Y)` and `g : C(Y, Z)` form an `ℰ`-strict-functor pair
if the fiber-duct composition `ℰ(g) © ℰ(f)` of their homotopy self-equivalence correspondences
equals `ℰ(g ∘ f)`. -/
@[expose]
def IsEStrictFunctorPair {X : Type u₁} {Y : Type u₂} {Z : Type u₃}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) : Prop :=
  fiberDuct (mapSelfEquivSubgroup g) (mapSelfEquivSubgroup f) =
    mapSelfEquivSubgroup (g.comp f)

@[simp, grind =]
theorem isEStrictFunctorPair_iff {X : Type u₁} {Y : Type u₂} {Z : Type u₃}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} :
    IsEStrictFunctorPair f g ↔
      fiberDuct (mapSelfEquivSubgroup g) (mapSelfEquivSubgroup f) =
        mapSelfEquivSubgroup (g.comp f) := Iff.rfl

/-- Because `ℰ(g) © ℰ(f) ≤ ℰ(g ∘ f)` always holds, `(f, g)` is an `ℰ`-strict-functor pair if and
only if `ℰ(g ∘ f) ≤ ℰ(g) © ℰ(f)`. -/
theorem isEStrictFunctorPair_iff_le {X : Type u₁} {Y : Type u₂} {Z : Type u₃}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} :
    IsEStrictFunctorPair f g ↔
      mapSelfEquivSubgroup (g.comp f) ≤
        fiberDuct (mapSelfEquivSubgroup g) (mapSelfEquivSubgroup f) :=
  ⟨fun h ↦ h.ge, fun h ↦ le_antisymm (fiberDuct_mapSelfEquivSubgroup_le_priv f g) h⟩

/-- Homotopy invariance of `IsEStrictFunctorPair` in both map arguments. -/
theorem isEStrictFunctorPair_congr {X : Type u₁} {Y : Type u₂} {Z : Type u₃}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f₁ f₂ : C(X, Y)} {g₁ g₂ : C(Y, Z)}
    (hf : f₁.Homotopic f₂) (hg : g₁.Homotopic g₂) :
    IsEStrictFunctorPair f₁ g₁ ↔ IsEStrictFunctorPair f₂ g₂ := by
  rw [isEStrictFunctorPair_iff, isEStrictFunctorPair_iff,
    mapSelfEquivSubgroup_eq_of_homotopic hf, mapSelfEquivSubgroup_eq_of_homotopic hg,
    mapSelfEquivSubgroup_eq_of_homotopic (hg.comp hf)]

private def conjHomotopyEnd {A : Type u₁} {A' : Type u₁'}
    [TopologicalSpace A] [TopologicalSpace A'] (e : A ≃ₕ A') :
    HomotopyEnd A →* HomotopyEnd A' where
  toFun x := ⟨_root_.Quotient.lift
    (fun k : C(A, A) ↦ ContinuousMap.Homotopic.Quotient.mk (e.toFun.comp (k.comp e.invFun)))
    (fun _ _ hk ↦ ContinuousMap.Homotopic.Quotient.sound
      ((ContinuousMap.Homotopic.refl e.toFun).comp
        ((ContinuousMap.Homotopic.setoid_r_iff.mp hk).comp
          (ContinuousMap.Homotopic.refl e.invFun))))
    x.toQuotient⟩
  map_one' := by
    rw [HomotopyEnd.ext_iff]
    change ContinuousMap.Homotopic.Quotient.mk (e.toFun.comp ((ContinuousMap.id A).comp e.invFun)) =
      ContinuousMap.Homotopic.Quotient.mk (ContinuousMap.id A')
    rw [ContinuousMap.id_comp]
    exact ContinuousMap.Homotopic.Quotient.sound e.right_inv
  map_mul' x y := by
    induction x, y using HomotopyEnd.ind₂ with | h k₁ k₂ =>
    rw [← HomotopyEnd.mk_comp, HomotopyEnd.ext_iff]
    change ContinuousMap.Homotopic.Quotient.mk (e.toFun.comp ((k₁.comp k₂).comp e.invFun)) =
      ContinuousMap.Homotopic.Quotient.mk ((e.toFun.comp (k₁.comp e.invFun)).comp
        (e.toFun.comp (k₂.comp e.invFun)))
    apply ContinuousMap.Homotopic.Quotient.sound
    have hassoc : (e.toFun.comp (k₁.comp e.invFun)).comp (e.toFun.comp (k₂.comp e.invFun)) =
        e.toFun.comp ((k₁.comp ((e.invFun.comp e.toFun).comp k₂)).comp e.invFun) := by
      ext a'; rfl
    rw [hassoc]
    refine (ContinuousMap.Homotopic.refl e.toFun).comp
      (((ContinuousMap.Homotopic.refl k₁).comp ?_).comp
        (ContinuousMap.Homotopic.refl e.invFun)).symm
    simpa only [ContinuousMap.id_comp] using e.left_inv.comp (ContinuousMap.Homotopic.refl k₂)

private theorem conjHomotopyEnd_comp_symm {A : Type u₁} {A' : Type u₁'}
    [TopologicalSpace A] [TopologicalSpace A'] (e : A ≃ₕ A') (x : HomotopyEnd A') :
    conjHomotopyEnd e (conjHomotopyEnd e.symm x) = x := by
  induction x with | h k =>
  change HomotopyEnd.mk (e.toFun.comp ((e.invFun.comp (k.comp e.toFun)).comp e.invFun)) =
    HomotopyEnd.mk k
  rw [HomotopyEnd.mk_eq_mk_iff]
  have hassoc : e.toFun.comp ((e.invFun.comp (k.comp e.toFun)).comp e.invFun) =
      (e.toFun.comp e.invFun).comp (k.comp (e.toFun.comp e.invFun)) := by
    ext a'; rfl
  rw [hassoc]
  have h1 : ((e.toFun.comp e.invFun).comp (k.comp (e.toFun.comp e.invFun))).Homotopic
      ((ContinuousMap.id A').comp (k.comp (ContinuousMap.id A'))) :=
    e.right_inv.comp ((ContinuousMap.Homotopic.refl k).comp e.right_inv)
  simpa only [ContinuousMap.id_comp, ContinuousMap.comp_id] using h1

private def conjSelfEquivMulEquiv {A : Type u₁} {A' : Type u₁'}
    [TopologicalSpace A] [TopologicalSpace A'] (e : A ≃ₕ A') :
    HomotopySelfEquivGroup A ≃* HomotopySelfEquivGroup A' :=
  Units.mapEquiv
    { conjHomotopyEnd e with
      invFun := conjHomotopyEnd e.symm
      left_inv := conjHomotopyEnd_comp_symm e.symm
      right_inv := conjHomotopyEnd_comp_symm e }

private theorem conjSelfEquivMulEquiv_ofHomotopyEquiv {A : Type u₁} {A' : Type u₁'}
    [TopologicalSpace A] [TopologicalSpace A'] (e : A ≃ₕ A') (hA : A ≃ₕ A) :
    conjSelfEquivMulEquiv e (HomotopySelfEquivGroup.ofHomotopyEquiv hA) =
      HomotopySelfEquivGroup.ofHomotopyEquiv (e.symm.trans (hA.trans e)) :=
  Units.ext rfl

private theorem conjSelfEquiv_mem_mapSelfEquivSubgroup {X : Type u₁} {Y : Type u₂}
    {X' : Type u₁'} {Y' : Type u₂'}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    {f : C(X, Y)} {f' : C(X', Y')} (eX : X ≃ₕ X') (eY : Y ≃ₕ Y')
    (hf : (eY.toFun.comp f).Homotopic (f'.comp eX.toFun))
    {u : HomotopySelfEquivGroup X × HomotopySelfEquivGroup Y}
    (hu : u ∈ mapSelfEquivSubgroup f) :
    (conjSelfEquivMulEquiv eX u.1, conjSelfEquivMulEquiv eY u.2) ∈
      mapSelfEquivSubgroup f' := by
  rcases u with ⟨uX, uY⟩
  obtain ⟨hX, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv uX
  obtain ⟨hY, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv uY
  rw [conjSelfEquivMulEquiv_ofHomotopyEquiv, conjSelfEquivMulEquiv_ofHomotopyEquiv,
    ofHomotopyEquiv_mem_mapSelfEquivSubgroup_iff]
  rw [ofHomotopyEquiv_mem_mapSelfEquivSubgroup_iff] at hu
  change (f'.comp (eX.toFun.comp (hX.toFun.comp eX.invFun))).Homotopic
    ((eY.toFun.comp (hY.toFun.comp eY.invFun)).comp f')
  have h1 : (f'.comp (eX.toFun.comp (hX.toFun.comp eX.invFun))).Homotopic
      ((eY.toFun.comp f).comp (hX.toFun.comp eX.invFun)) := by
    rw [← f'.comp_assoc eX.toFun]
    exact hf.symm.comp (ContinuousMap.Homotopic.refl _)
  have h2 : ((eY.toFun.comp f).comp (hX.toFun.comp eX.invFun)).Homotopic
      ((eY.toFun.comp hY.toFun).comp (f.comp eX.invFun)) := by
    have hassoc1 : (eY.toFun.comp f).comp (hX.toFun.comp eX.invFun) =
        eY.toFun.comp ((f.comp hX.toFun).comp eX.invFun) := by ext x'; rfl
    have hassoc2 : (eY.toFun.comp hY.toFun).comp (f.comp eX.invFun) =
        eY.toFun.comp ((hY.toFun.comp f).comp eX.invFun) := by ext x'; rfl
    rw [hassoc1, hassoc2]
    exact (ContinuousMap.Homotopic.refl eY.toFun).comp
      (hu.comp (ContinuousMap.Homotopic.refl eX.invFun))
  have h3 : ((eY.toFun.comp hY.toFun).comp (f.comp eX.invFun)).Homotopic
      ((eY.toFun.comp (hY.toFun.comp eY.invFun)).comp ((eY.toFun.comp f).comp eX.invFun)) := by
    have hassoc : (eY.toFun.comp (hY.toFun.comp eY.invFun)).comp
          ((eY.toFun.comp f).comp eX.invFun) =
        (eY.toFun.comp hY.toFun).comp ((eY.invFun.comp eY.toFun).comp (f.comp eX.invFun)) := by
      ext x'; rfl
    rw [hassoc]
    simpa only [ContinuousMap.id_comp] using
      (ContinuousMap.Homotopic.refl (eY.toFun.comp hY.toFun)).comp
        (eY.left_inv.symm.comp (ContinuousMap.Homotopic.refl (f.comp eX.invFun)))
  have h4 : ((eY.toFun.comp (hY.toFun.comp eY.invFun)).comp
        ((eY.toFun.comp f).comp eX.invFun)).Homotopic
      ((eY.toFun.comp (hY.toFun.comp eY.invFun)).comp f') := by
    refine (ContinuousMap.Homotopic.refl _).comp ?_
    have h4a : ((eY.toFun.comp f).comp eX.invFun).Homotopic
        (f'.comp (eX.toFun.comp eX.invFun)) := by
      rw [← f'.comp_assoc]
      exact hf.comp (ContinuousMap.Homotopic.refl eX.invFun)
    exact h4a.trans (by simpa only [ContinuousMap.comp_id] using
      (ContinuousMap.Homotopic.refl f').comp eX.right_inv)
  exact h1.trans (h2.trans (h3.trans h4))

private theorem symm_homotopic_comm {X : Type u₁} {Y : Type u₂}
    {X' : Type u₁'} {Y' : Type u₂'}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace X'] [TopologicalSpace Y']
    {f : C(X, Y)} {f' : C(X', Y')} (eX : X ≃ₕ X') (eY : Y ≃ₕ Y')
    (hf : (eY.toFun.comp f).Homotopic (f'.comp eX.toFun)) :
    (eY.symm.toFun.comp f').Homotopic (f.comp eX.symm.toFun) := by
  change (eY.invFun.comp f').Homotopic (f.comp eX.invFun)
  have h1 : (eY.invFun.comp f').Homotopic
      ((eY.invFun.comp f').comp (eX.toFun.comp eX.invFun)) := by
    simpa only [ContinuousMap.comp_id] using
      (ContinuousMap.Homotopic.refl (eY.invFun.comp f')).comp eX.right_inv.symm
  have h2 : ((eY.invFun.comp f').comp (eX.toFun.comp eX.invFun)).Homotopic
      ((eY.invFun.comp eY.toFun).comp (f.comp eX.invFun)) := by
    have hassoc1 : (eY.invFun.comp f').comp (eX.toFun.comp eX.invFun) =
        eY.invFun.comp ((f'.comp eX.toFun).comp eX.invFun) := by ext x'; rfl
    have hassoc2 : (eY.invFun.comp eY.toFun).comp (f.comp eX.invFun) =
        eY.invFun.comp ((eY.toFun.comp f).comp eX.invFun) := by ext x'; rfl
    rw [hassoc1, hassoc2]
    exact (ContinuousMap.Homotopic.refl eY.invFun).comp
      (hf.symm.comp (ContinuousMap.Homotopic.refl eX.invFun))
  have h3 : ((eY.invFun.comp eY.toFun).comp (f.comp eX.invFun)).Homotopic
      (f.comp eX.invFun) := by
    simpa only [ContinuousMap.id_comp] using
      eY.left_inv.comp (ContinuousMap.Homotopic.refl (f.comp eX.invFun))
  exact h1.trans (h2.trans h3)

private theorem isEStrictFunctorPair_of_homotopyEquiv_imp
    {X : Type u₁} {Y : Type u₂} {Z : Type u₃}
    {X' : Type u₁'} {Y' : Type u₂'} {Z' : Type u₃'}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace Z']
    {f : C(X, Y)} {g : C(Y, Z)} {f' : C(X', Y')} {g' : C(Y', Z')}
    (eX : X ≃ₕ X') (eY : Y ≃ₕ Y') (eZ : Z ≃ₕ Z')
    (hf : (eY.toFun.comp f).Homotopic (f'.comp eX.toFun))
    (hg : (eZ.toFun.comp g).Homotopic (g'.comp eY.toFun))
    (hfg : IsEStrictFunctorPair f g) :
    IsEStrictFunctorPair f' g' := by
  rw [isEStrictFunctorPair_iff_le] at hfg ⊢
  rintro ⟨uX', uZ'⟩ hu'
  have hgf1 : (eZ.toFun.comp (g.comp f)).Homotopic (g'.comp (eY.toFun.comp f)) := by
    rw [← eZ.toFun.comp_assoc g f, ← g'.comp_assoc eY.toFun f]
    exact hg.comp (ContinuousMap.Homotopic.refl f)
  have hgf2 : (g'.comp (eY.toFun.comp f)).Homotopic ((g'.comp f').comp eX.toFun) := by
    rw [g'.comp_assoc f' eX.toFun]
    exact (ContinuousMap.Homotopic.refl g').comp hf
  have hgf : (eZ.toFun.comp (g.comp f)).Homotopic ((g'.comp f').comp eX.toFun) :=
    hgf1.trans hgf2
  have hu : (conjSelfEquivMulEquiv eX.symm uX', conjSelfEquivMulEquiv eZ.symm uZ') ∈
      mapSelfEquivSubgroup (g.comp f) :=
    conjSelfEquiv_mem_mapSelfEquivSubgroup eX.symm eZ.symm (symm_homotopic_comm eX eZ hgf) hu'
  obtain ⟨uY, huf, hug⟩ := hfg hu
  have hEqX : conjSelfEquivMulEquiv eX (conjSelfEquivMulEquiv eX.symm uX') = uX' :=
    (conjSelfEquivMulEquiv eX).apply_symm_apply uX'
  have hEqZ : conjSelfEquivMulEquiv eZ (conjSelfEquivMulEquiv eZ.symm uZ') = uZ' :=
    (conjSelfEquivMulEquiv eZ).apply_symm_apply uZ'
  refine ⟨conjSelfEquivMulEquiv eY uY, ?_, ?_⟩
  · have h := conjSelfEquiv_mem_mapSelfEquivSubgroup eX eY hf huf
    rwa [hEqX] at h
  · have h := conjSelfEquiv_mem_mapSelfEquivSubgroup eY eZ hg hug
    rwa [hEqZ] at h

/-- Homotopy-equivalence diagram invariance of `IsEStrictFunctorPair`: if homotopy equivalences
`eX : X ≃ₕ X'`, `eY : Y ≃ₕ Y'`, and `eZ : Z ≃ₕ Z'` intertwine `(f, g)` with `(f', g')` up to
homotopy, then `(f, g)` is an `ℰ`-strict-functor pair if and only if `(f', g')` is an
`ℰ`-strict-functor pair. -/
theorem isEStrictFunctorPair_iff_of_homotopyEquiv
    {X : Type u₁} {Y : Type u₂} {Z : Type u₃}
    {X' : Type u₁'} {Y' : Type u₂'} {Z' : Type u₃'}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [TopologicalSpace X'] [TopologicalSpace Y'] [TopologicalSpace Z']
    {f : C(X, Y)} {g : C(Y, Z)} {f' : C(X', Y')} {g' : C(Y', Z')}
    (eX : X ≃ₕ X') (eY : Y ≃ₕ Y') (eZ : Z ≃ₕ Z')
    (hf : (eY.toFun.comp f).Homotopic (f'.comp eX.toFun))
    (hg : (eZ.toFun.comp g).Homotopic (g'.comp eY.toFun)) :
    IsEStrictFunctorPair f g ↔ IsEStrictFunctorPair f' g' :=
  ⟨isEStrictFunctorPair_of_homotopyEquiv_imp eX eY eZ hf hg,
    isEStrictFunctorPair_of_homotopyEquiv_imp eX.symm eY.symm eZ.symm
      (symm_homotopic_comm eX eY hf) (symm_homotopic_comm eY eZ hg)⟩

/-! ### 2. Homotopy-trivial fibrations -/

/-- The slice fiber inclusion `i₁ : C(X, X × Z)` at `z₀ : Z`, sending `x ↦ (x, z₀)`. -/
@[expose]
def prodSliceLeft (X : Type u₁) {Z : Type u₂} [TopologicalSpace X] [TopologicalSpace Z]
    (z₀ : Z) : C(X, X × Z) :=
  ⟨fun x ↦ (x, z₀), continuous_id.prodMk continuous_const⟩

@[simp, grind =]
theorem prodSliceLeft_apply {X : Type u₁} {Z : Type u₂} [TopologicalSpace X] [TopologicalSpace Z]
    (z₀ : Z) (x : X) :
    prodSliceLeft X z₀ x = (x, z₀) := rfl

@[simp]
theorem snd_comp_prodSliceLeft (X : Type u₁) {Z : Type u₂} [TopologicalSpace X]
    [TopologicalSpace Z] (z₀ : Z) :
    ContinuousMap.snd.comp (prodSliceLeft X z₀) = ContinuousMap.const X z₀ := rfl

/-- Over a path-connected base space `Z`, the canonical product fibration `X ↪ X × Z → Z` with
slice inclusion `prodSliceLeft X z₀` and second projection `ContinuousMap.snd` is an
`ℰ`-strict-functor pair. -/
theorem isEStrictFunctorPair_prodSliceLeft_snd {Z : Type u₂} [TopologicalSpace Z]
    [PathConnectedSpace Z] (X : Type u₁) [TopologicalSpace X] (z₀ : Z) :
    IsEStrictFunctorPair (prodSliceLeft X z₀) ContinuousMap.snd := by
  rw [isEStrictFunctorPair_iff_le]
  rintro ⟨uX, uZ⟩ -
  obtain ⟨hX, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv uX
  obtain ⟨hZ, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv uZ
  refine ⟨HomotopySelfEquivGroup.ofHomotopyEquiv (hX.prodCongr hZ), ?_, ?_⟩
  · rw [ofHomotopyEquiv_mem_mapSelfEquivSubgroup_iff]
    let γ := PathConnectedSpace.somePath z₀ (hZ.toFun z₀)
    exact ⟨{
      toFun := fun p ↦ (hX.toFun p.2, γ p.1)
      continuous_toFun :=
        (hX.toFun.continuous.comp continuous_snd).prodMk (γ.continuous.comp continuous_fst)
      map_zero_left := fun x ↦ Prod.ext rfl γ.source
      map_one_left := fun x ↦ Prod.ext rfl γ.target }⟩
  · rw [ofHomotopyEquiv_mem_mapSelfEquivSubgroup_iff]
    exact ContinuousMap.Homotopic.refl _

/-- Two maps `f : C(X, Y)` and `g : C(Y, Z)` form a homotopy-trivial fibration if there exist a
point `z₀ : Z` and a homotopy equivalence `e : Y ≃ₕ X × Z` intertwining `f` with
`prodSliceLeft X z₀` and `g` with `ContinuousMap.snd` up to homotopy. -/
@[expose]
def IsHomotopyTrivialFibration {X : Type u₁} {Y : Type u₂} {Z : Type u₃}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (f : C(X, Y)) (g : C(Y, Z)) : Prop :=
  ∃ (z₀ : Z) (e : Y ≃ₕ X × Z),
    (e.toFun.comp f).Homotopic (prodSliceLeft X z₀) ∧
      (ContinuousMap.snd.comp e.toFun).Homotopic g

/-- Unfolding characterization of `IsHomotopyTrivialFibration`. -/
theorem isHomotopyTrivialFibration_iff {X : Type u₁} {Y : Type u₂} {Z : Type u₃}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} :
    IsHomotopyTrivialFibration f g ↔
      ∃ (z₀ : Z) (e : Y ≃ₕ X × Z),
        (e.toFun.comp f).Homotopic (prodSliceLeft X z₀) ∧
          (ContinuousMap.snd.comp e.toFun).Homotopic g := Iff.rfl

/-- The canonical product fibration `(prodSliceLeft X z₀, ContinuousMap.snd)` is a homotopy-trivial
fibration. -/
theorem isHomotopyTrivialFibration_prodSliceLeft_snd (X : Type u₁) {Z : Type u₂}
    [TopologicalSpace X] [TopologicalSpace Z] (z₀ : Z) :
    IsHomotopyTrivialFibration (prodSliceLeft X z₀) ContinuousMap.snd :=
  ⟨z₀, ContinuousMap.HomotopyEquiv.refl (X × Z),
    ContinuousMap.Homotopic.refl _, ContinuousMap.Homotopic.refl _⟩

/-- Every homotopy-trivial fibration `X → Y → Z` over a path-connected base space `Z` is an
`ℰ`-strict-functor pair. -/
theorem IsHomotopyTrivialFibration.isEStrictFunctorPair
    {X : Type u₁} {Y : Type u₂} {Z : Type u₃}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] [PathConnectedSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} (h : IsHomotopyTrivialFibration f g) :
    IsEStrictFunctorPair f g := by
  obtain ⟨z₀, e, hf, hg⟩ := h
  refine (isEStrictFunctorPair_iff_of_homotopyEquiv (ContinuousMap.HomotopyEquiv.refl X) e
    (ContinuousMap.HomotopyEquiv.refl Z) hf hg.symm).mpr
    (isEStrictFunctorPair_prodSliceLeft_snd X z₀)

/-! ### 3. The three classical division-algebra Hopf fibrations -/

private theorem pathConnectedSpace_euclideanSphere_succ (m : ℕ) :
    PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1) := by
  have hrank : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin (m + 2))) := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : 1 < m + 2)
  exact isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_sphere hrank 0 zero_le_one)

/-- Non-degenerate intended-domain witness for homotopy-trivial fibrations on `S¹ × S²`: both
`ℰ(S¹)` and `ℰ(S²)` are nontrivial, and the slice product fibration `S¹ ↪ S¹ × S² → S²` is a
homotopy-trivial fibration and an `ℰ`-strict-functor pair. -/
theorem nontrivial_and_isEStrictFunctorPair_prodSliceLeft_spheres :
    Nontrivial (HomotopySelfEquivGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) ∧
      Nontrivial (HomotopySelfEquivGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      IsHomotopyTrivialFibration
        (prodSliceLeft (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
          (TauCeti.sphereNorthPole 2)) ContinuousMap.snd ∧
      IsEStrictFunctorPair
        (prodSliceLeft (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
          (TauCeti.sphereNorthPole 2)) ContinuousMap.snd := by
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    pathConnectedSpace_euclideanSphere_succ 1
  exact ⟨inferInstance, inferInstance,
    isHomotopyTrivialFibration_prodSliceLeft_snd _ _,
    (isHomotopyTrivialFibration_prodSliceLeft_snd _ _).isEStrictFunctorPair⟩

/-- Because the complex Hopf fiber inclusion `S¹ ↪ S³` is nullhomotopic in the path-connected
sphere `S³`, its homotopy self-equivalence group `ℰ(f)` is `⊤ = ℰ(S¹) × ℰ(S³)`. -/
@[simp]
theorem mapSelfEquivSubgroup_euclideanComplexHopfFiber :
    mapSelfEquivSubgroup PaperLib.AlgebraicTopology.Sphere.euclideanComplexHopfFiber = ⊤ := by
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    pathConnectedSpace_euclideanSphere_succ 2
  exact mapSelfEquivSubgroup_eq_top_of_nullhomotopic
    PaperLib.AlgebraicTopology.Sphere.nullhomotopic_euclideanComplexHopfFiber

/-- Characterization of the homotopy self-equivalence subgroup `ℰ(g)` of the complex Hopf map
`S³ → S²`: a pair `u = (u₁, u₂) ∈ ℰ(S³) × ℰ(S²)` belongs to `ℰ(g)` if and only if `u₁ = 1`
(so `ℰ(g) = {(1_{S³}, 1_{S²}), (1_{S³}, -1_{S²})}`). -/
@[simp, grind =]
theorem mem_mapSelfEquivSubgroup_euclideanHopfMap_iff
    {u : HomotopySelfEquivGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ×
      HomotopySelfEquivGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)} :
    u ∈ mapSelfEquivSubgroup TauCeti.euclideanHopfMap ↔ u.1 = 1 := by
  rcases u with ⟨u₁, u₂⟩
  obtain ⟨e₁, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv u₁
  obtain ⟨e₂, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv u₂
  have hu₁ : IsUnit e₁.toFun.sphereDegree := by
    rw [← val_sphereHomotopySelfEquivMulEquiv_ofHomotopyEquiv]
    exact (sphereHomotopySelfEquivMulEquiv 3 (HomotopySelfEquivGroup.ofHomotopyEquiv e₁)).isUnit
  have hu₂ : IsUnit e₂.toFun.sphereDegree := by
    rw [← val_sphereHomotopySelfEquivMulEquiv_ofHomotopyEquiv]
    exact (sphereHomotopySelfEquivMulEquiv 2 (HomotopySelfEquivGroup.ofHomotopyEquiv e₂)).isUnit
  rw [ofHomotopyEquiv_mem_mapSelfEquivSubgroup_iff,
    PaperLib.AlgebraicTopology.Sphere.euclideanHopfMap_homotopic_comp_iff_of_isUnit_sphereDegree
      hu₁ hu₂]
  change e₁.toFun.sphereDegree = 1 ↔ HomotopySelfEquivGroup.ofHomotopyEquiv e₁ = 1
  rw [← val_sphereHomotopySelfEquivMulEquiv_ofHomotopyEquiv, Units.val_eq_one,
    MulEquiv.map_eq_one_iff]

/-- For the complex Hopf fibration `S¹ ↪ S³ → S²`, the fiber-duct `ℰ(g) © ℰ(f)` is the full
product `⊤ = ℰ(S¹) × ℰ(S²)`. -/
theorem fiberDuct_complexHopf_eq_top :
    fiberDuct (mapSelfEquivSubgroup TauCeti.euclideanHopfMap)
      (mapSelfEquivSubgroup PaperLib.AlgebraicTopology.Sphere.euclideanComplexHopfFiber) = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨u₁, u₂⟩ -
  exact ⟨1, by simp, by simp⟩

/-- The complex Hopf fibration `S¹ ↪ S³ → S²` is an `ℰ`-strict-functor pair. -/
theorem isEStrictFunctorPair_complexHopf :
    IsEStrictFunctorPair
      PaperLib.AlgebraicTopology.Sphere.euclideanComplexHopfFiber TauCeti.euclideanHopfMap := by
  rw [isEStrictFunctorPair_iff_le, fiberDuct_complexHopf_eq_top]
  exact le_top

/-- Because the quaternionic Hopf fiber inclusion `S³ ↪ S⁷` is nullhomotopic in the path-connected
sphere `S⁷`, its homotopy self-equivalence group `ℰ(f)` is `⊤ = ℰ(S³) × ℰ(S⁷)`. -/
@[simp]
theorem mapSelfEquivSubgroup_euclideanQuaternionicHopfFiber :
    mapSelfEquivSubgroup
      PaperLib.AlgebraicTopology.Sphere.euclideanQuaternionicHopfFiber = ⊤ := by
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) 1) :=
    pathConnectedSpace_euclideanSphere_succ 6
  exact mapSelfEquivSubgroup_eq_top_of_nullhomotopic
    PaperLib.AlgebraicTopology.Sphere.nullhomotopic_euclideanQuaternionicHopfFiber

/-- The homotopy self-equivalence subgroup `ℰ(g)` of the quaternionic Hopf map `S⁷ → S⁴` is trivial
(`⊥ = {(1_{S⁷}, 1_{S⁴})}`). -/
@[simp]
theorem mapSelfEquivSubgroup_euclideanQuaternionicHopfMap :
    mapSelfEquivSubgroup PaperLib.AlgebraicTopology.Sphere.euclideanQuaternionicHopfMap = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨u₁, u₂⟩ hu
  obtain ⟨e₁, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv u₁
  obtain ⟨e₂, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv u₂
  have hu₁ : IsUnit e₁.toFun.sphereDegree := by
    rw [← val_sphereHomotopySelfEquivMulEquiv_ofHomotopyEquiv]
    exact (sphereHomotopySelfEquivMulEquiv 7 (HomotopySelfEquivGroup.ofHomotopyEquiv e₁)).isUnit
  have hu₂ : IsUnit e₂.toFun.sphereDegree := by
    rw [← val_sphereHomotopySelfEquivMulEquiv_ofHomotopyEquiv]
    exact (sphereHomotopySelfEquivMulEquiv 4 (HomotopySelfEquivGroup.ofHomotopyEquiv e₂)).isUnit
  rw [ofHomotopyEquiv_mem_mapSelfEquivSubgroup_iff,
    PaperLib.AlgebraicTopology.Sphere.quaternionicHopf_homotopic_comp_iff_of_isUnit_sphereDegree
      hu₁ hu₂] at hu
  rcases hu with ⟨hd₁, hd₂⟩
  rw [← val_sphereHomotopySelfEquivMulEquiv_ofHomotopyEquiv, Units.val_eq_one,
    MulEquiv.map_eq_one_iff] at hd₁ hd₂
  exact Subgroup.mem_bot.mpr (Prod.ext hd₁ hd₂)

/-- For the quaternionic Hopf fibration `S³ ↪ S⁷ → S⁴`, a pair `u = (u₁, u₂) ∈ ℰ(S³) × ℰ(S⁴)`
belongs to `ℰ(g) © ℰ(f)` if and only if `u₂ = 1`
(so `ℰ(g) © ℰ(f) = {(1_{S³}, 1_{S⁴}), (-1_{S³}, 1_{S⁴})}`). -/
@[grind =]
theorem mem_fiberDuct_quaternionicHopf_iff
    {u : HomotopySelfEquivGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ×
      HomotopySelfEquivGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1)} :
    u ∈ fiberDuct
        (mapSelfEquivSubgroup PaperLib.AlgebraicTopology.Sphere.euclideanQuaternionicHopfMap)
        (mapSelfEquivSubgroup PaperLib.AlgebraicTopology.Sphere.euclideanQuaternionicHopfFiber) ↔
      u.2 = 1 := by
  simp [Prod.ext_iff]

open PaperLib.AlgebraicTopology.Sphere in
/-- The quaternionic Hopf fibration `S³ ↪ S⁷ → S⁴` is not an `ℰ`-strict-functor pair. -/
theorem not_isEStrictFunctorPair_quaternionicHopf :
    ¬ IsEStrictFunctorPair
      euclideanQuaternionicHopfFiber
      euclideanQuaternionicHopfMap := by
  intro h
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 5)) 1) :=
    pathConnectedSpace_euclideanSphere_succ 3
  have hcomp : mapSelfEquivSubgroup
      (euclideanQuaternionicHopfMap.comp euclideanQuaternionicHopfFiber) = ⊤ := by
    rw [euclideanQuaternionicHopfMap_comp_euclideanQuaternionicHopfFiber]
    exact mapSelfEquivSubgroup_const_eq_top _ _
  rw [isEStrictFunctorPair_iff, hcomp] at h
  have hmem : ((1 : HomotopySelfEquivGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
      sphereNegOneSelfEquiv 4) ∈
      fiberDuct
        (mapSelfEquivSubgroup PaperLib.AlgebraicTopology.Sphere.euclideanQuaternionicHopfMap)
        (mapSelfEquivSubgroup
          PaperLib.AlgebraicTopology.Sphere.euclideanQuaternionicHopfFiber) := by
    rw [h]
    exact Subgroup.mem_top _
  exact sphereNegOneSelfEquiv_ne_one 4 (mem_fiberDuct_quaternionicHopf_iff.mp hmem)

/-- Because the octonionic Hopf fiber inclusion `S⁷ ↪ S¹⁵` is nullhomotopic in the path-connected
sphere `S¹⁵`, its homotopy self-equivalence group `ℰ(f)` is `⊤ = ℰ(S⁷) × ℰ(S¹⁵)`. -/
@[simp]
theorem mapSelfEquivSubgroup_euclideanOctonionicHopfFiber :
    mapSelfEquivSubgroup
      PaperLib.AlgebraicTopology.Sphere.euclideanOctonionicHopfFiber = ⊤ := by
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 16)) 1) :=
    pathConnectedSpace_euclideanSphere_succ 14
  exact mapSelfEquivSubgroup_eq_top_of_nullhomotopic
    PaperLib.AlgebraicTopology.Sphere.nullhomotopic_euclideanOctonionicHopfFiber

/-- The homotopy self-equivalence subgroup `ℰ(g)` of the octonionic Hopf map `S¹⁵ → S⁸` is trivial
(`⊥ = {(1_{S¹⁵}, 1_{S⁸})}`). -/
@[simp]
theorem mapSelfEquivSubgroup_euclideanOctonionicHopfMap :
    mapSelfEquivSubgroup PaperLib.AlgebraicTopology.Sphere.euclideanOctonionicHopfMap = ⊥ := by
  rw [eq_bot_iff]
  rintro ⟨u₁, u₂⟩ hu
  obtain ⟨e₁, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv u₁
  obtain ⟨e₂, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv u₂
  have hu₁ : IsUnit e₁.toFun.sphereDegree := by
    rw [← val_sphereHomotopySelfEquivMulEquiv_ofHomotopyEquiv]
    exact (sphereHomotopySelfEquivMulEquiv 15 (HomotopySelfEquivGroup.ofHomotopyEquiv e₁)).isUnit
  have hu₂ : IsUnit e₂.toFun.sphereDegree := by
    rw [← val_sphereHomotopySelfEquivMulEquiv_ofHomotopyEquiv]
    exact (sphereHomotopySelfEquivMulEquiv 8 (HomotopySelfEquivGroup.ofHomotopyEquiv e₂)).isUnit
  rw [ofHomotopyEquiv_mem_mapSelfEquivSubgroup_iff,
    PaperLib.AlgebraicTopology.Sphere.octonionicHopf_homotopic_comp_iff_of_isUnit_sphereDegree
      hu₁ hu₂] at hu
  rcases hu with ⟨hd₁, hd₂⟩
  rw [← val_sphereHomotopySelfEquivMulEquiv_ofHomotopyEquiv, Units.val_eq_one,
    MulEquiv.map_eq_one_iff] at hd₁ hd₂
  exact Subgroup.mem_bot.mpr (Prod.ext hd₁ hd₂)

/-- For the octonionic Hopf fibration `S⁷ ↪ S¹⁵ → S⁸`, a pair `u = (u₁, u₂) ∈ ℰ(S⁷) × ℰ(S⁸)`
belongs to `ℰ(g) © ℰ(f)` if and only if `u₂ = 1`
(so `ℰ(g) © ℰ(f) = {(1_{S⁷}, 1_{S⁸}), (-1_{S⁷}, 1_{S⁸})}`). -/
@[grind =]
theorem mem_fiberDuct_octonionicHopf_iff
    {u : HomotopySelfEquivGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) 1) ×
      HomotopySelfEquivGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 9)) 1)} :
    u ∈ fiberDuct
        (mapSelfEquivSubgroup PaperLib.AlgebraicTopology.Sphere.euclideanOctonionicHopfMap)
        (mapSelfEquivSubgroup PaperLib.AlgebraicTopology.Sphere.euclideanOctonionicHopfFiber) ↔
      u.2 = 1 := by
  simp [Prod.ext_iff]

open PaperLib.AlgebraicTopology.Sphere in
/-- The octonionic Hopf fibration `S⁷ ↪ S¹⁵ → S⁸` is not an `ℰ`-strict-functor pair. -/
theorem not_isEStrictFunctorPair_octonionicHopf :
    ¬ IsEStrictFunctorPair
      euclideanOctonionicHopfFiber
      euclideanOctonionicHopfMap := by
  intro h
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 9)) 1) :=
    pathConnectedSpace_euclideanSphere_succ 7
  have hcomp : mapSelfEquivSubgroup
      (euclideanOctonionicHopfMap.comp euclideanOctonionicHopfFiber) = ⊤ := by
    rw [euclideanOctonionicHopfMap_comp_euclideanOctonionicHopfFiber]
    exact mapSelfEquivSubgroup_const_eq_top _ _
  rw [isEStrictFunctorPair_iff, hcomp] at h
  have hmem : ((1 : HomotopySelfEquivGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 8)) 1)),
      sphereNegOneSelfEquiv 8) ∈
      fiberDuct
        (mapSelfEquivSubgroup PaperLib.AlgebraicTopology.Sphere.euclideanOctonionicHopfMap)
        (mapSelfEquivSubgroup PaperLib.AlgebraicTopology.Sphere.euclideanOctonionicHopfFiber) := by
    rw [h]
    exact Subgroup.mem_top _
  exact sphereNegOneSelfEquiv_ne_one 8 (mem_fiberDuct_octonionicHopf_iff.mp hmem)

/-! ### 4. Contractible middle spaces and fiber product vs. fiber-duct -/

/-- For any continuous map `f : C(X, Y)` into a contractible space `Y`, the homotopy
self-equivalence subgroup `ℰ(f)` equals `⊤ = ℰ(X) × ℰ(Y)`. -/
@[simp]
theorem mapSelfEquivSubgroup_eq_top_of_contractibleSpace_right
    {X : Type u₁} {Y : Type u₂} [TopologicalSpace X] [TopologicalSpace Y] [ContractibleSpace Y]
    (f : C(X, Y)) :
    mapSelfEquivSubgroup f = ⊤ := by
  obtain ⟨y₀, hy₀⟩ := (contractible_iff_id_nullhomotopic Y).mp ‹_›
  have hf_const : f.Homotopic (ContinuousMap.const X y₀) :=
    hy₀.comp (ContinuousMap.Homotopic.refl f)
  exact mapSelfEquivSubgroup_eq_top_of_homotopic_const hf_const

/-- For any continuous map `g : C(Y, Z)` from a contractible space `Y` into a path-connected space
`Z`, the homotopy self-equivalence subgroup `ℰ(g)` equals `⊤ = ℰ(Y) × ℰ(Z)`. -/
@[simp]
theorem mapSelfEquivSubgroup_eq_top_of_contractibleSpace_left
    {Y : Type u₂} {Z : Type u₃} [TopologicalSpace Y] [TopologicalSpace Z]
    [ContractibleSpace Y] [PathConnectedSpace Z] (g : C(Y, Z)) :
    mapSelfEquivSubgroup g = ⊤ := by
  obtain ⟨y₀, hy₀⟩ := (contractible_iff_id_nullhomotopic Y).mp ‹_›
  have hg_const : g.Homotopic (ContinuousMap.const Y (g y₀)) :=
    (ContinuousMap.Homotopic.refl g).comp hy₀
  exact mapSelfEquivSubgroup_eq_top_of_homotopic_const hg_const

/-- Whenever `Y` is contractible and `Z` is path-connected, the fiber-duct composition
`ℰ(g) © ℰ(f)` of any continuous maps `f : C(X, Y)` and `g : C(Y, Z)` equals `⊤ = ℰ(X) × ℰ(Z)`. -/
theorem fiberDuct_mapSelfEquivSubgroup_eq_top_of_contractibleSpace
    {X : Type u₁} {Y : Type u₂} {Z : Type u₃}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [ContractibleSpace Y] [PathConnectedSpace Z] (f : C(X, Y)) (g : C(Y, Z)) :
    fiberDuct (mapSelfEquivSubgroup g) (mapSelfEquivSubgroup f) = ⊤ := by
  rw [mapSelfEquivSubgroup_eq_top_of_contractibleSpace_right f,
    mapSelfEquivSubgroup_eq_top_of_contractibleSpace_left g, top_fiberDuct_top]

/-- Any pair of continuous maps `f : C(X, Y)` and `g : C(Y, Z)` with `Y` contractible and `Z`
path-connected forms an `ℰ`-strict-functor pair. -/
theorem isEStrictFunctorPair_of_contractibleSpace
    {X : Type u₁} {Y : Type u₂} {Z : Type u₃}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [ContractibleSpace Y] [PathConnectedSpace Z] (f : C(X, Y)) (g : C(Y, Z)) :
    IsEStrictFunctorPair f g := by
  rw [isEStrictFunctorPair_iff_le,
    fiberDuct_mapSelfEquivSubgroup_eq_top_of_contractibleSpace f g]
  exact le_top

/-- When `Y` is contractible and `Z` is path-connected, `ℰ(Y)` is trivial and the subgroup fiber
product `ℰ(f) ×_{ℰ(Y)} ℰ(g)` is canonically isomorphic to `ℰ(X) × ℰ(Z)` via outer projection. -/
@[expose]
def corrFiberProdOfContractibleSpaceMulEquiv
    {X : Type u₁} {Y : Type u₂} {Z : Type u₃}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [ContractibleSpace Y] [PathConnectedSpace Z] (f : C(X, Y)) (g : C(Y, Z)) :
    ↥(corrFiberProd (mapSelfEquivSubgroup f) (mapSelfEquivSubgroup g)) ≃*
      HomotopySelfEquivGroup X × HomotopySelfEquivGroup Z :=
  (corrFiberProdOfSubsingletonMulEquiv
      (mapSelfEquivSubgroup f) (mapSelfEquivSubgroup g)).trans <|
    (MulEquiv.subgroupCongr
      (fiberDuct_mapSelfEquivSubgroup_eq_top_of_contractibleSpace f g)).trans Subgroup.topEquiv

@[simp, grind =]
theorem corrFiberProdOfContractibleSpaceMulEquiv_apply
    {X : Type u₁} {Y : Type u₂} {Z : Type u₃}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [ContractibleSpace Y] [PathConnectedSpace Z] (f : C(X, Y)) (g : C(Y, Z))
    (q : ↥(corrFiberProd (mapSelfEquivSubgroup f) (mapSelfEquivSubgroup g))) :
    corrFiberProdOfContractibleSpaceMulEquiv f g q = corrOuterProj q.1 := rfl

@[simp, grind =]
theorem coe_corrFiberProdOfContractibleSpaceMulEquiv_symm_apply
    {X : Type u₁} {Y : Type u₂} {Z : Type u₃}
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [ContractibleSpace Y] [PathConnectedSpace Z] (f : C(X, Y)) (g : C(Y, Z))
    (p : HomotopySelfEquivGroup X × HomotopySelfEquivGroup Z) :
    ((corrFiberProdOfContractibleSpaceMulEquiv f g).symm p :
      (HomotopySelfEquivGroup X × HomotopySelfEquivGroup Y) ×
        (HomotopySelfEquivGroup Y × HomotopySelfEquivGroup Z)) =
      ((p.1, 1), (1, p.2)) := rfl

/-! ### 5. Based loop-path fibrations, Milnor universal bundles, and non-vacuity witnesses -/

/-- For any path-connected topological space `X` and basepoint `x₀ : X`, the based loop-path
fibration `Ω X x₀ ↪ PX → X` is an `ℰ`-strict-functor pair. -/
theorem isEStrictFunctorPair_loopPathFibration {X : Type u} [TopologicalSpace X]
    [PathConnectedSpace X] (x₀ : X) :
    IsEStrictFunctorPair (loopToBasedPath x₀) (basedPathEndpoint x₀) :=
  isEStrictFunctorPair_of_contractibleSpace (loopToBasedPath x₀) (basedPathEndpoint x₀)

/-- For any topological group `G`, Milnor's strong-topology universal principal `G`-bundle
`G ↪ EG → BG` is a locally trivial principal `G`-bundle with jointly continuous free `G`-action,
open quotient projection, exact basepoint fiber, and `ℰ`-strict-functor pair property. -/
theorem isPrincipalBundle_and_isEStrictFunctorPair_milnorUniversalBundle (G : Type u)
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    ContinuousSMul G (MilnorUniversalBundle G) ∧
      IsOpenMap (milnorClassifyingProj G) ∧
      (∀ n, IsOpen (milnorTrivBase G n)) ∧
      ⋃ n, milnorTrivBase G n = Set.univ ∧
      (∀ n, Nonempty (↥(milnorTrivDom G n) ≃ₜ ↥(milnorTrivBase G n) × G)) ∧
      Topology.IsEmbedding (milnorFiberIncl G) ∧
      Set.range (milnorFiberIncl G) =
        milnorClassifyingProj G ⁻¹' {milnorClassifyingBasepoint G} ∧
      IsEStrictFunctorPair (milnorFiberIncl G) (milnorClassifyingProj G) :=
  ⟨instContinuousSMulMilnorUniversalBundle G,
   isOpenMap_milnorClassifyingProj G,
   isOpen_milnorTrivBase G,
   iUnion_milnorTrivBase G,
   fun n ↦ ⟨milnorLocalTriv G n⟩,
   isEmbedding_milnorFiberIncl,
   range_milnorFiberIncl,
   isEStrictFunctorPair_of_contractibleSpace (milnorFiberIncl G) (milnorClassifyingProj G)⟩

/-- For any topological group `G`, Milnor's strong-topology universal principal `G`-bundle
`G ↪ EG → BG` is an `ℰ`-strict-functor pair. -/
theorem isEStrictFunctorPair_milnorUniversalBundle (G : Type u) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] :
    IsEStrictFunctorPair (milnorFiberIncl G) (milnorClassifyingProj G) :=
  (isPrincipalBundle_and_isEStrictFunctorPair_milnorUniversalBundle G).2.2.2.2.2.2.2

/-- Non-degenerate intended-domain witness for the based loop-path fibration on `S²`: `ℰ(S²)` is
nontrivial and `(loopToBasedPath, basedPathEndpoint)` at the north pole of `S²` forms an
`ℰ`-strict-functor pair. -/
theorem nontrivial_and_isEStrictFunctorPair_loopPathFibration_sphere2 :
    Nontrivial (HomotopySelfEquivGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
      IsEStrictFunctorPair
        (loopToBasedPath (TauCeti.sphereNorthPole 2))
        (basedPathEndpoint (TauCeti.sphereNorthPole 2)) := by
  have : PathConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    pathConnectedSpace_euclideanSphere_succ 1
  exact ⟨inferInstance, isEStrictFunctorPair_loopPathFibration (TauCeti.sphereNorthPole 2)⟩

/-- The compact Lie group `Circle` has a nontrivial group of homotopy self-equivalences
`ℰ(Circle) ≃* ℰ(S¹) ≃* ℤˣ`. -/
instance instNontrivialHomotopySelfEquivGroupCircle :
    Nontrivial (HomotopySelfEquivGroup Circle) :=
  (conjSelfEquivMulEquiv
    TauCeti.EuclideanSpace.sphereHomeomorphCircle.toHomotopyEquiv).symm.toEquiv.nontrivial

/-- Non-degenerate intended-domain witness for Milnor's universal principal bundle on the compact
topological group `Circle`: `ℰ(Circle)` is nontrivial and
`(milnorFiberIncl Circle, milnorClassifyingProj Circle)` forms an `ℰ`-strict-functor pair. -/
theorem nontrivial_and_isEStrictFunctorPair_milnorUniversalBundle_circle :
    Nontrivial (HomotopySelfEquivGroup Circle) ∧
      IsEStrictFunctorPair (milnorFiberIncl Circle) (milnorClassifyingProj Circle) :=
  ⟨inferInstance, isEStrictFunctorPair_milnorUniversalBundle Circle⟩

end Papers.arxiv_2605_30835
