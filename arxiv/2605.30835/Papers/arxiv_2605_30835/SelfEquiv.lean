module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Toshihiro Yamaguchi and Shoji Yokura,
"The group of homotopy self-equivalences is a Lax functor", arXiv:2605.30835 (v1),
https://arxiv.org/abs/2605.30835. Original paper copyright (c) 2026 Toshihiro Yamaguchi and
Shoji Yokura, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.AlgebraicTopology.Sphere.HopfClassification
public import PaperLib.GroupTheory.Subgroup.Simple

/-!
# Groups of Homotopy Self-Equivalences of Spaces and Continuous Maps

This module formalizes Sections 2 and 3 of Toshihiro Yamaguchi and Shoji Yokura,
*"The group of homotopy self-equivalences is a Lax functor"* (`arXiv:2605.30835v1`).

For a topological space `X`, the free homotopy set `[X, X]` carries a non-commutative composition
monoid structure `[f][g] := [f ∘ g]` wrapped in `HomotopyEnd X` (avoiding any typeclass diamond
with the pointwise group instance on `ContinuousMap.Homotopic.Quotient X G` for topological groups
`G`). Its group of units `HomotopySelfEquivGroup X := (HomotopyEnd X)ˣ` is the group `ℰ(X)` of
homotopy self-equivalences of `X`, trivial on contractible spaces and isomorphic to `ℤˣ = {1, -1}`
on every Euclidean sphere `Sⁿ` (`n ≥ 0`) via `ContinuousMap.sphereDegree`.

For a continuous map `f : C(X, Y)`, the subgroup `mapSelfEquivSubgroup f ≤ ℰ(X) × ℰ(Y)` (`ℰ(f)`)
consists of pairs `([h_X], [h_Y])` making `f ∘ h_X ≃ h_Y ∘ f`, equivalently the stabilizer of
`[f] ∈ [X, Y]` under the right-left action `([h_X], [h_Y]), [f] ↦ [h_Y⁻¹ ∘ f ∘ h_X]`, yielding
the Orbit–Stabilizer bijection `(ℰ(X) × ℰ(Y)) ⧸ ℰ(f) ≃ 𝒪(f)`. We formalize `ℰ`-maps,
co-`ℰ`-maps, strong `ℰ`-maps, and strong co-`ℰ`-maps via subgroup graphs and transposed graphs,
prove their projection-bijectivity and projection-section characterizations, establish `ℰ(c) = ⊤`
for constant and nullhomotopic maps into path-connected targets, and deduce that constant maps
cannot be strong `ℰ`-maps or strong co-`ℰ`-maps under nontriviality of `ℰ(Y)` or `ℰ(X)`.

## Main declarations

- `HomotopyEnd`, `HomotopyEnd.mk`, `exists_homotopyEnd_mul_ne_comm`: composition monoid `[X, X]`
  and non-commutativity.
- `HomotopySelfEquivGroup`, `HomotopyEnd.isUnit_mk_iff`, `HomotopySelfEquivGroup.ofHomotopyEquiv`,
  `HomotopySelfEquivGroup.exists_ofHomotopyEquiv`: unit group `ℰ(X) = [X, X]ˣ`.
- `sphereHomotopySelfEquivMulEquiv`, `sphereNegOneSelfEquiv`,
  `instNontrivialHomotopySelfEquivGroupSphere`, `eq_one_or_eq_sphereNegOneSelfEquiv`:
  `ℰ(Sⁿ) ≃* ℤˣ` for all `n : ℕ`.
- `mapSelfEquivSubgroup`, `mapSelfEquivFstHom`, `mapSelfEquivSndHom`,
  `mapSelfEquivSubgroup_eq_of_homotopic`, `mapSelfEquivSubgroup_id`,
  `mapSelfEquivSubgroupIdMulEquiv`: map self-equivalence group `ℰ(f) ≤ ℰ(X) × ℰ(Y)` and diagonal
  identification `ℰ(id_X) ≃* ℰ(X)`.
- `rightLeftAct`, `mem_mapSelfEquivSubgroup_iff_rightLeftAct_eq`, `rightLeftOrbit`,
  `rightLeftOrbitEquiv`: right-left action `ℛℒ` and Orbit–Stabilizer bijection
  `(ℰ(X) × ℰ(Y)) ⧸ ℰ(f) ≃ 𝒪(f)`.
- `coGraphSubgroup`, `IsEMap`, `IsCoEMap`, `IsStrongEMap`, `IsStrongCoEMap`,
  `isStrongEMap_iff_bijective_fstHom`, `isStrongCoEMap_iff_bijective_sndHom`, `isStrongEMap_id`,
  `isStrongCoEMap_id`, `isEMap_iff_exists_section_fstHom`, `isCoEMap_iff_exists_section_sndHom`:
  `(co-)ℰ`-maps and strong variants.
- `mapSelfEquivSubgroup_const_eq_top`, `mapSelfEquivSubgroup_eq_top_of_homotopic_const`,
  `mapSelfEquivSubgroup_eq_top_of_nullhomotopic`, `not_isStrongEMap_const`,
  `not_isStrongCoEMap_const`: `ℰ(f) = ⊤` for constant and nullhomotopic maps into path-connected
  targets.

## Source correspondence

Anchored to `YamaYokuLaX.20260529.tex` (`arXiv:2605.30835v1`):

- Section 2, Eq. (2.1) (lines 161–186): `HomotopyEnd`, `exists_homotopyEnd_mul_ne_comm`,
  `HomotopySelfEquivGroup`, `HomotopyEnd.isUnit_mk_iff`, `HomotopySelfEquivGroup.ofHomotopyEquiv`,
  `HomotopySelfEquivGroup.exists_ofHomotopyEquiv`, `sphereHomotopySelfEquivMulEquiv`,
  `sphereNegOneSelfEquiv`, `eq_one_or_eq_sphereNegOneSelfEquiv`.
- Section 3, Definition 3.1, Eq. (3.2), and Remark 3.3 (lines 191–219): `mapSelfEquivSubgroup`,
  `ofHomotopyEquiv_mem_mapSelfEquivSubgroup_iff`, `mapSelfEquivFstHom`, `mapSelfEquivSndHom`,
  `mapSelfEquivSubgroup_eq_of_homotopic`, `mapSelfEquivSubgroup_id`,
  `mapSelfEquivSubgroupIdMulEquiv`.
- Section 3, right-left action and Remark 3.4 (lines 221–231): `rightLeftAct`,
  `mem_mapSelfEquivSubgroup_iff_rightLeftAct_eq`, `rightLeftOrbit`, `rightLeftOrbitEquiv`.
- Section 3, Definitions 3.5 and 3.8, Eqs. (3.6)–(3.7), Proposition 3.9, and Remark 3.14
  (lines 237–268, 314–315): `coGraphSubgroup`, `IsEMap`, `IsCoEMap`, `IsStrongEMap`,
  `IsStrongCoEMap`, `isStrongEMap_iff_bijective_fstHom`, `isStrongCoEMap_iff_bijective_sndHom`,
  `isStrongEMap_id`, `isStrongCoEMap_id`, `isEMap_iff_exists_section_fstHom`,
  `isCoEMap_iff_exists_section_sndHom`.
- Section 3, Lemmas 3.10 and 3.12, Eq. (3.11), and Corollary 3.13 (lines 269–312):
  `mapSelfEquivSubgroup_const_eq_top`, `mapSelfEquivSubgroup_eq_top_of_homotopic_const`,
  `mapSelfEquivSubgroup_eq_top_of_nullhomotopic`, `not_isStrongEMap_const`,
  `not_isStrongCoEMap_const`.
-/

public section

open scoped ContinuousMap RealInnerProductSpace Topology Topology.Homotopy unitInterval

universe u v

namespace Papers.arxiv_2605_30835

/-! ### 1. Composition monoid `[X, X]` on free homotopy endomorphisms -/

/-- Wrapper around the free homotopy quotient `[X, X] = ContinuousMap.Homotopic.Quotient X X`
carrying the composition monoid structure `[f] * [g] = [f ∘ g]`. -/
@[ext]
structure HomotopyEnd (X : Type u) [TopologicalSpace X] : Type u where
  /-- Wrap a free homotopy class in `HomotopyEnd X`. -/
  ofQuotient ::
  /-- Underlying free homotopy class in `ContinuousMap.Homotopic.Quotient X X`. -/
  toQuotient : ContinuousMap.Homotopic.Quotient X X

namespace HomotopyEnd

section Basic

variable {X : Type u} [TopologicalSpace X]

/-- The free homotopy class `[f] ∈ [X, X]` of a continuous self-map `f : C(X, X)` as an element of
`HomotopyEnd X`. -/
@[expose]
def mk (f : C(X, X)) : HomotopyEnd X := ⟨ContinuousMap.Homotopic.Quotient.mk f⟩

@[simp, grind =] theorem toQuotient_mk (f : C(X, X)) :
    (mk f).toQuotient = ContinuousMap.Homotopic.Quotient.mk f := rfl

@[simp, grind =] theorem ofQuotient_toQuotient (x : HomotopyEnd X) :
    ofQuotient x.toQuotient = x := rfl

/-- Two continuous self-maps represent equal elements of `HomotopyEnd X` if and only if they are
freely homotopic. -/
@[simp, grind =] theorem mk_eq_mk_iff {f g : C(X, X)} : mk f = mk g ↔ f.Homotopic g := by
  rw [HomotopyEnd.ext_iff, toQuotient_mk, toQuotient_mk, ContinuousMap.Homotopic.Quotient.eq]

/-- The canonical projection `C(X, X) → HomotopyEnd X` is surjective. -/
theorem mk_surjective : Function.Surjective (mk (X := X)) := fun x ↦
  (ContinuousMap.Homotopic.Quotient.mk_surjective x.toQuotient).imp fun _ hf ↦ HomotopyEnd.ext hf

/-- Quotient induction principle for `HomotopyEnd`. -/
@[induction_eliminator]
protected theorem ind {motive : HomotopyEnd X → Prop} (h : ∀ f : C(X, X), motive (mk f))
    (x : HomotopyEnd X) : motive x := by
  rcases x with ⟨q⟩
  induction q using ContinuousMap.Homotopic.Quotient.ind with | h f => exact h f

/-- Two-variable quotient induction principle for `HomotopyEnd`. -/
@[elab_as_elim]
protected theorem ind₂ {Y : Type v} [TopologicalSpace Y]
    {motive : HomotopyEnd X → HomotopyEnd Y → Prop}
    (h : ∀ (f : C(X, X)) (g : C(Y, Y)), motive (mk f) (mk g))
    (x : HomotopyEnd X) (y : HomotopyEnd Y) : motive x y := by
  induction x with | h f => induction y with | h g => exact h f g

/-- Composition of continuous self-maps endows `HomotopyEnd X` with a monoid structure satisfying
`mk f * mk g = mk (f.comp g)` and `1 = mk (.id X)`. -/
instance instMonoid : Monoid (HomotopyEnd X) where
  one := mk (.id X)
  mul x y := ⟨_root_.Quotient.map₂ ContinuousMap.comp
    (fun _ _ hf _ _ hg ↦
      (ContinuousMap.Homotopic.setoid_r_iff.mp hf).comp
        (ContinuousMap.Homotopic.setoid_r_iff.mp hg))
    x.toQuotient y.toQuotient⟩
  mul_assoc x y z := by
    induction x, y using HomotopyEnd.ind₂ with | h f g =>
    induction z with | h k => exact congrArg mk (f.comp_assoc g k)
  one_mul x := by induction x with | h f => exact congrArg mk (ContinuousMap.id_comp f)
  mul_one x := by induction x with | h f => exact congrArg mk (ContinuousMap.comp_id f)

/-- `HomotopyEnd X` is inhabited by `1 = mk (.id X)`. -/
instance instInhabited : Inhabited (HomotopyEnd X) := ⟨1⟩

@[simp, grind =] theorem mk_id : mk (.id X) = 1 := rfl
@[simp, grind =] theorem mk_comp (f g : C(X, X)) : mk (f.comp g) = mk f * mk g := rfl

/-- A continuous self-map `f : C(X, X)` defines a unit in `HomotopyEnd X` if and only if it admits
a two-sided homotopy inverse `g : C(X, X)`. -/
theorem isUnit_mk_iff {f : C(X, X)} :
    IsUnit (mk f) ↔
      ∃ g : C(X, X), (g.comp f).Homotopic (.id X) ∧ (f.comp g).Homotopic (.id X) := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun ⟨g, hgf, hfg⟩ ↦ ?_⟩
  · obtain ⟨g, hg⟩ := mk_surjective ((u⁻¹ : (HomotopyEnd X)ˣ) : HomotopyEnd X)
    have h1 : mk g * mk f = 1 := by rw [hg, ← hu, Units.inv_mul]
    have h2 : mk f * mk g = 1 := by rw [hg, ← hu, Units.mul_inv]
    exact ⟨g, by rwa [← mk_comp, ← mk_id, mk_eq_mk_iff] at h1,
      by rwa [← mk_comp, ← mk_id, mk_eq_mk_iff] at h2⟩
  · exact ⟨⟨mk f, mk g, by rw [← mk_comp, ← mk_id, mk_eq_mk_iff]; exact hfg,
      by rw [← mk_comp, ← mk_id, mk_eq_mk_iff]; exact hgf⟩, rfl⟩

/-- On a contractible space `X`, the composition monoid `HomotopyEnd X` is a subsingleton. -/
instance instSubsingletonOfContractibleSpace [ContractibleSpace X] :
    Subsingleton (HomotopyEnd X) :=
  ⟨fun x y ↦ HomotopyEnd.ext (Subsingleton.elim x.toQuotient y.toQuotient)⟩

end Basic

/-! ### Bimodule composition of `HomotopyEnd` on `[X, Y]` -/

section ActionOnQuotient

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- Precomposition `[f] ∘ [h_X] = [f ∘ h_X]` of a class in `[X, Y]` with an element of
`HomotopyEnd X`. -/
@[expose]
def compQuotientRight (q : ContinuousMap.Homotopic.Quotient X Y) (a : HomotopyEnd X) :
    ContinuousMap.Homotopic.Quotient X Y :=
  _root_.Quotient.map₂ ContinuousMap.comp
    (fun _ _ hf _ _ ha ↦
      (ContinuousMap.Homotopic.setoid_r_iff.mp hf).comp
        (ContinuousMap.Homotopic.setoid_r_iff.mp ha))
    q a.toQuotient

@[simp, grind =] theorem compQuotientRight_mk (f : C(X, Y)) (hX : C(X, X)) :
    compQuotientRight (ContinuousMap.Homotopic.Quotient.mk f) (mk hX) =
      ContinuousMap.Homotopic.Quotient.mk (f.comp hX) := rfl

@[simp, grind =] theorem compQuotientRight_one (q : ContinuousMap.Homotopic.Quotient X Y) :
    compQuotientRight q 1 = q := by
  induction q using ContinuousMap.Homotopic.Quotient.ind with | h f =>
  exact congrArg ContinuousMap.Homotopic.Quotient.mk (ContinuousMap.comp_id f)

/-- Right associativity of `compQuotientRight` with multiplication in `HomotopyEnd X`. -/
theorem compQuotientRight_mul (q : ContinuousMap.Homotopic.Quotient X Y)
    (a₁ a₂ : HomotopyEnd X) :
    compQuotientRight q (a₁ * a₂) = compQuotientRight (compQuotientRight q a₁) a₂ := by
  induction q using ContinuousMap.Homotopic.Quotient.ind with | h f =>
  induction a₁, a₂ using HomotopyEnd.ind₂ with | h g₁ g₂ =>
  exact congrArg ContinuousMap.Homotopic.Quotient.mk (f.comp_assoc g₁ g₂).symm

/-- Postcomposition `[h_Y] ∘ [f] = [h_Y ∘ f]` of an element of `HomotopyEnd Y` with a class in
`[X, Y]`. -/
@[expose]
def compQuotientLeft (b : HomotopyEnd Y) (q : ContinuousMap.Homotopic.Quotient X Y) :
    ContinuousMap.Homotopic.Quotient X Y :=
  _root_.Quotient.map₂ ContinuousMap.comp
    (fun _ _ hb _ _ hf ↦
      (ContinuousMap.Homotopic.setoid_r_iff.mp hb).comp
        (ContinuousMap.Homotopic.setoid_r_iff.mp hf))
    b.toQuotient q

@[simp, grind =] theorem compQuotientLeft_mk (hY : C(Y, Y)) (f : C(X, Y)) :
    compQuotientLeft (mk hY) (ContinuousMap.Homotopic.Quotient.mk f) =
      ContinuousMap.Homotopic.Quotient.mk (hY.comp f) := rfl

@[simp, grind =] theorem compQuotientLeft_one (q : ContinuousMap.Homotopic.Quotient X Y) :
    compQuotientLeft 1 q = q := by
  induction q using ContinuousMap.Homotopic.Quotient.ind with | h f =>
  exact congrArg ContinuousMap.Homotopic.Quotient.mk (ContinuousMap.id_comp f)

/-- Left associativity of `compQuotientLeft` with multiplication in `HomotopyEnd Y`. -/
theorem compQuotientLeft_mul (b₁ b₂ : HomotopyEnd Y)
    (q : ContinuousMap.Homotopic.Quotient X Y) :
    compQuotientLeft (b₁ * b₂) q = compQuotientLeft b₁ (compQuotientLeft b₂ q) := by
  induction b₁, b₂ using HomotopyEnd.ind₂ with | h k₁ k₂ =>
  induction q using ContinuousMap.Homotopic.Quotient.ind with | h f =>
  exact congrArg ContinuousMap.Homotopic.Quotient.mk (k₁.comp_assoc k₂ f)

/-- Left postcomposition and right precomposition commute on `[X, Y]`. -/
theorem compQuotientLeft_compQuotientRight (b : HomotopyEnd Y)
    (q : ContinuousMap.Homotopic.Quotient X Y) (a : HomotopyEnd X) :
    compQuotientLeft b (compQuotientRight q a) =
      compQuotientRight (compQuotientLeft b q) a := by
  induction b with | h hY =>
  induction q using ContinuousMap.Homotopic.Quotient.ind with | h f =>
  induction a with | h hX =>
  exact congrArg ContinuousMap.Homotopic.Quotient.mk (hY.comp_assoc f hX)

end ActionOnQuotient

end HomotopyEnd

/-- Non-commutativity witness for `[X, X]`: on `Bool` with the discrete topology, the constant
self-maps at `true` and `false` do not commute in `HomotopyEnd Bool`. -/
theorem exists_homotopyEnd_mul_ne_comm :
    ∃ f g : HomotopyEnd Bool, f * g ≠ g * f := by
  refine ⟨HomotopyEnd.mk (.const Bool true), HomotopyEnd.mk (.const Bool false), ?_⟩
  rw [← HomotopyEnd.mk_comp, ← HomotopyEnd.mk_comp, Ne, HomotopyEnd.mk_eq_mk_iff]
  rintro ⟨H⟩
  let γ : Path true false := H.evalAt true
  have htf : true = false :=
    ZerothHomotopy.mk_injective_of_totallyDisconnectedSpace (ZerothHomotopy.sound γ)
  simp at htf

/-! ### 2. Group `ℰ(X) = [X, X]ˣ` of homotopy self-equivalences and sphere computation -/

/-- The group `ℰ(X) := [X, X]ˣ` of homotopy classes of homotopy self-equivalences of a topological
space `X`, defined as the unit group of the composition monoid `HomotopyEnd X`. -/
abbrev HomotopySelfEquivGroup (X : Type u) [TopologicalSpace X] : Type u :=
  (HomotopyEnd X)ˣ

namespace HomotopySelfEquivGroup

variable {X : Type u} [TopologicalSpace X]

/-- Bundled conversion of a self-homotopy equivalence `e : X ≃ₕ X` into an element of
`HomotopySelfEquivGroup X`. -/
@[expose]
def ofHomotopyEquiv (e : X ≃ₕ X) : HomotopySelfEquivGroup X where
  val := HomotopyEnd.mk e.toFun
  inv := HomotopyEnd.mk e.invFun
  val_inv := by
    rw [← HomotopyEnd.mk_comp, ← HomotopyEnd.mk_id, HomotopyEnd.mk_eq_mk_iff]
    exact e.right_inv
  inv_val := by
    rw [← HomotopyEnd.mk_comp, ← HomotopyEnd.mk_id, HomotopyEnd.mk_eq_mk_iff]
    exact e.left_inv

@[simp] theorem val_ofHomotopyEquiv (e : X ≃ₕ X) :
    (ofHomotopyEquiv e : HomotopyEnd X) = HomotopyEnd.mk e.toFun := rfl

@[simp] theorem inv_ofHomotopyEquiv (e : X ≃ₕ X) :
    (((ofHomotopyEquiv e)⁻¹ : HomotopySelfEquivGroup X) : HomotopyEnd X) =
      HomotopyEnd.mk e.invFun := rfl

@[simp, grind =] theorem ofHomotopyEquiv_eq_iff {e₁ e₂ : X ≃ₕ X} :
    ofHomotopyEquiv e₁ = ofHomotopyEquiv e₂ ↔ e₁.toFun.Homotopic e₂.toFun := by
  rw [Units.ext_iff, val_ofHomotopyEquiv, val_ofHomotopyEquiv, HomotopyEnd.mk_eq_mk_iff]

/-- The identity homotopy equivalence maps to `1` in `HomotopySelfEquivGroup X`. -/
theorem ofHomotopyEquiv_refl :
    ofHomotopyEquiv (ContinuousMap.HomotopyEquiv.refl X) = 1 := Units.ext rfl

/-- Symmetry of self-homotopy equivalences corresponds to inversion in
`HomotopySelfEquivGroup X`. -/
theorem ofHomotopyEquiv_symm (e : X ≃ₕ X) :
    ofHomotopyEquiv e.symm = (ofHomotopyEquiv e)⁻¹ := Units.ext rfl

/-- Diagrammatic composition `e₁.trans e₂` of self-homotopy equivalences corresponds to the product
`ofHomotopyEquiv e₂ * ofHomotopyEquiv e₁` under `[f] * [g] = [f ∘ g]`. -/
theorem ofHomotopyEquiv_trans (e₁ e₂ : X ≃ₕ X) :
    ofHomotopyEquiv (e₁.trans e₂) = ofHomotopyEquiv e₂ * ofHomotopyEquiv e₁ := Units.ext rfl

/-- Every element of `HomotopySelfEquivGroup X` is represented by a bundled self-homotopy
equivalence `e : X ≃ₕ X`. -/
theorem exists_ofHomotopyEquiv (u : HomotopySelfEquivGroup X) :
    ∃ e : X ≃ₕ X, ofHomotopyEquiv e = u := by
  obtain ⟨f, hf⟩ := HomotopyEnd.mk_surjective (u : HomotopyEnd X)
  obtain ⟨g, hg⟩ := HomotopyEnd.mk_surjective
    ((u⁻¹ : HomotopySelfEquivGroup X) : HomotopyEnd X)
  have h1 : HomotopyEnd.mk g * HomotopyEnd.mk f = 1 := by
    rw [hf, hg, Units.inv_mul]
  have h2 : HomotopyEnd.mk f * HomotopyEnd.mk g = 1 := by
    rw [hf, hg, Units.mul_inv]
  exact ⟨⟨f, g,
    by rwa [← HomotopyEnd.mk_comp, ← HomotopyEnd.mk_id, HomotopyEnd.mk_eq_mk_iff] at h1,
    by rwa [← HomotopyEnd.mk_comp, ← HomotopyEnd.mk_id, HomotopyEnd.mk_eq_mk_iff] at h2⟩,
    Units.ext hf⟩

/-- On a contractible space `X`, the group `HomotopySelfEquivGroup X` of homotopy self-equivalences
is trivial (`Subsingleton`). -/
instance instSubsingletonOfContractibleSpace [ContractibleSpace X] :
    Subsingleton (HomotopySelfEquivGroup X) := inferInstance

end HomotopySelfEquivGroup

section Sphere

/-- Monoid homomorphism `[Sⁿ, Sⁿ] →* ℤ` induced by `ContinuousMap.sphereDegree` for all `n : ℕ`. -/
@[expose]
noncomputable def sphereDegreeEndHom (n : ℕ) :
    HomotopyEnd (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) →* ℤ where
  toFun x := _root_.Quotient.lift ContinuousMap.sphereDegree
    (fun _ _ h ↦ (ContinuousMap.Homotopic.setoid_r_iff.mp h).sphereDegree_eq) x.toQuotient
  map_one' := ContinuousMap.sphereDegree_id
  map_mul' x y := by
    induction x, y using HomotopyEnd.ind₂ with | h f g =>
    exact ContinuousMap.sphereDegree_comp f g

@[simp, grind =] theorem sphereDegreeEndHom_mk (n : ℕ)
    (f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    sphereDegreeEndHom n (HomotopyEnd.mk f) = f.sphereDegree := rfl

/-- Standard hyperplane reflection along the first basis vector on `Sⁿ`, packaged as an involutive
self-homotopy equivalence of mapping degree `-1` for every `n : ℕ`. -/
@[expose]
noncomputable def sphereReflectionEquiv (n : ℕ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₕ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
  let v : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 1
  let r := (ℝ ∙ v)ᗮ.reflection
  let R : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    ⟨r.toLinearIsometry.unitSphereMap, r.toLinearIsometry.continuous_unitSphereMap⟩
  have hRR : R.comp R = ContinuousMap.id _ := by
    ext x : 1
    apply Subtype.ext
    simp [R, r, LinearIsometry.coe_unitSphereMap_apply]
  { toFun := R
    invFun := R
    left_inv := hRR ▸ ContinuousMap.Homotopic.refl _
    right_inv := hRR ▸ ContinuousMap.Homotopic.refl _ }

@[simp, grind =]
theorem sphereDegree_sphereReflectionEquiv (n : ℕ) :
    (sphereReflectionEquiv n).toFun.sphereDegree = -1 := by
  have hv : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) ≠ 0 := by
    intro h0
    have h1 : (EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) 0 = 0 := by rw [h0]; rfl
    simp at h1
  exact ContinuousMap.sphereDegree_reflection hv

/-- Explicit homotopy self-equivalence class `-[id_{Sⁿ}] ∈ ℰ(Sⁿ)` of mapping degree `-1`, defined
for every `n : ℕ` as the class of a hyperplane reflection. -/
@[expose]
noncomputable def sphereNegOneSelfEquiv (n : ℕ) :
    HomotopySelfEquivGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  HomotopySelfEquivGroup.ofHomotopyEquiv (sphereReflectionEquiv n)

private lemma homotopic_id_of_sphereDegree_eq_one_all {n : ℕ}
    {f : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1,
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)}
    (hd : f.sphereDegree = 1) : f.Homotopic (.id _) := by
  cases n with
  | zero =>
    have hE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 :=
      finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)
    let p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 := TauCeti.sphereNorthPole 0
    have hpair (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) : y = p ∨ y = -p := by
      rcases (TauCeti.sphere_eq_pair_of_finrank_eq_one hE p.2).subset y.2 with hy | hy
      · exact Or.inl (Subtype.ext hy)
      · exact Or.inr (Subtype.ext (Set.mem_singleton_iff.mp hy))
    rcases hpair (f p) with hfp | hfp <;> rcases hpair (f (-p)) with hfm | hfm
    · have hf : f = ContinuousMap.const _ p := by
        ext x : 1; rcases hpair x with rfl | rfl <;> simp [hfp, hfm]
      rw [hf, ContinuousMap.sphereDegree_const] at hd
      omega
    · have hf : f = ContinuousMap.id _ := by
        ext x : 1; rcases hpair x with rfl | rfl <;> simp [hfp, hfm]
      exact hf ▸ ContinuousMap.Homotopic.refl _
    · have hf : f = ContinuousMap.sphereAntipodal _ := by
        ext x : 1; rcases hpair x with rfl | rfl <;> simp [hfp, hfm]
      rw [hf, ContinuousMap.sphereDegree_sphereAntipodal, hE] at hd
      omega
    · have hf : f = ContinuousMap.const _ (-p) := by
        ext x : 1; rcases hpair x with rfl | rfl <;> simp [hfp, hfm]
      rw [hf, ContinuousMap.sphereDegree_const] at hd
      omega
  | succ m =>
    exact (ContinuousMap.homotopic_iff_sphereDegree_eq_euclideanSpace (by omega)).mpr
      (hd.trans ContinuousMap.sphereDegree_id.symm)

/-- Group isomorphism `ℰ(Sⁿ) ≃* ℤˣ` sending `[h] ↦ deg(h)` for every `n : ℕ` (including `n = 0`). -/
@[expose]
noncomputable def sphereHomotopySelfEquivMulEquiv (n : ℕ) :
    HomotopySelfEquivGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) ≃* ℤˣ :=
  MulEquiv.ofBijective (Units.map (sphereDegreeEndHom n))
    ⟨by
      refine (MonoidHom.ker_eq_bot_iff (Units.map (sphereDegreeEndHom n))).mp ?_
      rw [eq_bot_iff]
      intro u hu
      obtain ⟨e, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv u
      have hd : e.toFun.sphereDegree = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hu)
      rw [Subgroup.mem_bot, ← HomotopySelfEquivGroup.ofHomotopyEquiv_refl,
        HomotopySelfEquivGroup.ofHomotopyEquiv_eq_iff]
      exact homotopic_id_of_sphereDegree_eq_one_all hd,
     fun z ↦ by
      rcases Int.units_eq_one_or z with rfl | rfl
      · exact ⟨1, map_one _⟩
      · refine ⟨sphereNegOneSelfEquiv n, Units.ext ?_⟩
        change sphereDegreeEndHom n (sphereNegOneSelfEquiv n : HomotopyEnd _) = -1
        rw [sphereNegOneSelfEquiv, HomotopySelfEquivGroup.val_ofHomotopyEquiv,
          sphereDegreeEndHom_mk, sphereDegree_sphereReflectionEquiv]⟩

@[simp, grind =] theorem val_sphereHomotopySelfEquivMulEquiv_ofHomotopyEquiv (n : ℕ)
    (e : Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 ≃ₕ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :
    (sphereHomotopySelfEquivMulEquiv n (HomotopySelfEquivGroup.ofHomotopyEquiv e) : ℤ) =
      e.toFun.sphereDegree := rfl

/-- Under `sphereHomotopySelfEquivMulEquiv n`, the reflection class `sphereNegOneSelfEquiv n` maps
to `-1 : ℤˣ`. -/
@[simp, grind =] theorem sphereHomotopySelfEquivMulEquiv_sphereNegOneSelfEquiv (n : ℕ) :
    sphereHomotopySelfEquivMulEquiv n (sphereNegOneSelfEquiv n) = -1 :=
  Units.ext (sphereDegree_sphereReflectionEquiv n)

@[simp, grind =] theorem sphereHomotopySelfEquivMulEquiv_symm_neg_one (n : ℕ) :
    (sphereHomotopySelfEquivMulEquiv n).symm (-1) = sphereNegOneSelfEquiv n :=
  (sphereHomotopySelfEquivMulEquiv n).injective (by simp)

@[simp] theorem sphereNegOneSelfEquiv_ne_one (n : ℕ) : sphereNegOneSelfEquiv n ≠ 1 := fun h ↦ by
  have h1 := congrArg (sphereHomotopySelfEquivMulEquiv n) h
  rw [sphereHomotopySelfEquivMulEquiv_sphereNegOneSelfEquiv, map_one] at h1
  exact absurd (congrArg Units.val h1) (by decide)

@[simp] theorem sphereNegOneSelfEquiv_mul_self (n : ℕ) :
    sphereNegOneSelfEquiv n * sphereNegOneSelfEquiv n = 1 :=
  (sphereHomotopySelfEquivMulEquiv n).injective (by simp)

@[simp] theorem sphereNegOneSelfEquiv_inv (n : ℕ) :
    (sphereNegOneSelfEquiv n)⁻¹ = sphereNegOneSelfEquiv n :=
  inv_eq_of_mul_eq_one_right (sphereNegOneSelfEquiv_mul_self n)

/-- For `1 ≤ n`, the underlying homotopy endomorphism of `sphereNegOneSelfEquiv n` equals the class
of `TauCeti.sphereDegreeMap n (-1)`. -/
theorem val_sphereNegOneSelfEquiv_eq_mk_sphereDegreeMap {n : ℕ} (hn : 1 ≤ n) :
    (sphereNegOneSelfEquiv n :
        HomotopyEnd (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) =
      HomotopyEnd.mk (TauCeti.sphereDegreeMap n (-1)) := by
  rw [sphereNegOneSelfEquiv, HomotopySelfEquivGroup.val_ofHomotopyEquiv,
    HomotopyEnd.mk_eq_mk_iff,
    ContinuousMap.homotopic_iff_sphereDegree_eq_euclideanSpace hn,
    sphereDegree_sphereReflectionEquiv, TauCeti.sphereDegree_sphereDegreeMap hn]

/-- For every `n : ℕ`, the group `ℰ(Sⁿ)` of homotopy self-equivalences of the `n`-sphere is
nontrivial. -/
instance instNontrivialHomotopySelfEquivGroupSphere (n : ℕ) :
    Nontrivial (HomotopySelfEquivGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :=
  ⟨⟨sphereNegOneSelfEquiv n, 1, sphereNegOneSelfEquiv_ne_one n⟩⟩

/-- Exhaustive two-element classification of `ℰ(Sⁿ)`: every homotopy self-equivalence class of `Sⁿ`
is either `1 = [id_{Sⁿ}]` or `sphereNegOneSelfEquiv n = -[id_{Sⁿ}]`. -/
theorem eq_one_or_eq_sphereNegOneSelfEquiv {n : ℕ}
    (u : HomotopySelfEquivGroup (Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)) :
    u = 1 ∨ u = sphereNegOneSelfEquiv n :=
  (Int.units_eq_one_or (sphereHomotopySelfEquivMulEquiv n u)).imp
    (fun h ↦ (sphereHomotopySelfEquivMulEquiv n).injective (h.trans (map_one _).symm))
    (fun h ↦ (sphereHomotopySelfEquivMulEquiv n).injective
      (h.trans (sphereHomotopySelfEquivMulEquiv_sphereNegOneSelfEquiv n).symm))

end Sphere

/-! ### 3. Group `ℰ(f)` of homotopy self-equivalences of a continuous map `f : C(X, Y)` -/

section MapSelfEquiv

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The group `ℰ(f) ≤ ℰ(X) × ℰ(Y)` of homotopy classes of homotopy self-equivalences of a
continuous map `f : C(X, Y)`, consisting of pairs `([h_X], [h_Y])` with `f ∘ h_X ≃ h_Y ∘ f`. -/
@[expose]
def mapSelfEquivSubgroup (f : C(X, Y)) :
    Subgroup (HomotopySelfEquivGroup X × HomotopySelfEquivGroup Y) where
  carrier := {u | HomotopyEnd.compQuotientRight (ContinuousMap.Homotopic.Quotient.mk f)
      (u.1 : HomotopyEnd X) =
    HomotopyEnd.compQuotientLeft (u.2 : HomotopyEnd Y) (ContinuousMap.Homotopic.Quotient.mk f)}
  one_mem' := by simp
  mul_mem' {u v} hu hv := by
    change HomotopyEnd.compQuotientRight (ContinuousMap.Homotopic.Quotient.mk f)
        (u.1 * v.1 : HomotopyEnd X) =
      HomotopyEnd.compQuotientLeft (u.2 * v.2 : HomotopyEnd Y)
        (ContinuousMap.Homotopic.Quotient.mk f)
    rw [HomotopyEnd.compQuotientRight_mul, hu, ← HomotopyEnd.compQuotientLeft_compQuotientRight,
      hv, ← HomotopyEnd.compQuotientLeft_mul]
  inv_mem' {u} hu := by
    let u1inv : HomotopyEnd X := ((u.1⁻¹ : HomotopySelfEquivGroup X) : HomotopyEnd X)
    let u2inv : HomotopyEnd Y := ((u.2⁻¹ : HomotopySelfEquivGroup Y) : HomotopyEnd Y)
    exact Eq.symm <| calc HomotopyEnd.compQuotientLeft u2inv (ContinuousMap.Homotopic.Quotient.mk f)
      _ = HomotopyEnd.compQuotientLeft u2inv
          (HomotopyEnd.compQuotientRight (ContinuousMap.Homotopic.Quotient.mk f)
            ((u.1 : HomotopyEnd X) * u1inv)) := by
          rw [Units.mul_inv, HomotopyEnd.compQuotientRight_one]
      _ = HomotopyEnd.compQuotientRight
          (HomotopyEnd.compQuotientLeft (u2inv * (u.2 : HomotopyEnd Y))
            (ContinuousMap.Homotopic.Quotient.mk f)) u1inv := by
          rw [HomotopyEnd.compQuotientRight_mul, hu,
            HomotopyEnd.compQuotientLeft_compQuotientRight, HomotopyEnd.compQuotientLeft_mul]
      _ = HomotopyEnd.compQuotientRight (ContinuousMap.Homotopic.Quotient.mk f) u1inv := by
          rw [Units.inv_mul, HomotopyEnd.compQuotientLeft_one]

/-- Membership criterion for `mapSelfEquivSubgroup f`. -/
theorem mem_mapSelfEquivSubgroup_iff {f : C(X, Y)}
    {u : HomotopySelfEquivGroup X × HomotopySelfEquivGroup Y} :
    u ∈ mapSelfEquivSubgroup f ↔
      HomotopyEnd.compQuotientRight (ContinuousMap.Homotopic.Quotient.mk f) (u.1 : HomotopyEnd X) =
        HomotopyEnd.compQuotientLeft (u.2 : HomotopyEnd Y)
          (ContinuousMap.Homotopic.Quotient.mk f) := Iff.rfl

/-- A pair of self-homotopy equivalences `(h_X, h_Y)` represents an element of `ℰ(f)` if and only if
`f ∘ h_X ≃ h_Y ∘ f`. -/
@[simp, grind =] theorem ofHomotopyEquiv_mem_mapSelfEquivSubgroup_iff {f : C(X, Y)} {hX : X ≃ₕ X}
    {hY : Y ≃ₕ Y} :
    (HomotopySelfEquivGroup.ofHomotopyEquiv hX, HomotopySelfEquivGroup.ofHomotopyEquiv hY) ∈
        mapSelfEquivSubgroup f ↔ (f.comp hX.toFun).Homotopic (hY.toFun.comp f) := by
  rw [mem_mapSelfEquivSubgroup_iff, HomotopySelfEquivGroup.val_ofHomotopyEquiv,
    HomotopySelfEquivGroup.val_ofHomotopyEquiv, HomotopyEnd.compQuotientRight_mk,
    HomotopyEnd.compQuotientLeft_mk, ContinuousMap.Homotopic.Quotient.eq]

/-- First projection homomorphism `p₁ : ℰ(f) →* ℰ(X)` restricting `π₁ : ℰ(X) × ℰ(Y) →* ℰ(X)`. -/
@[expose]
def mapSelfEquivFstHom (f : C(X, Y)) : mapSelfEquivSubgroup f →* HomotopySelfEquivGroup X :=
  (MonoidHom.fst (HomotopySelfEquivGroup X) (HomotopySelfEquivGroup Y)).comp
    (mapSelfEquivSubgroup f).subtype

@[simp, grind =] theorem mapSelfEquivFstHom_apply (f : C(X, Y)) (u : mapSelfEquivSubgroup f) :
    mapSelfEquivFstHom f u = u.1.1 := rfl

/-- Second projection homomorphism `p₂ : ℰ(f) →* ℰ(Y)` restricting `π₂ : ℰ(X) × ℰ(Y) →* ℰ(Y)`. -/
@[expose]
def mapSelfEquivSndHom (f : C(X, Y)) : mapSelfEquivSubgroup f →* HomotopySelfEquivGroup Y :=
  (MonoidHom.snd (HomotopySelfEquivGroup X) (HomotopySelfEquivGroup Y)).comp
    (mapSelfEquivSubgroup f).subtype

@[simp, grind =] theorem mapSelfEquivSndHom_apply (f : C(X, Y)) (u : mapSelfEquivSubgroup f) :
    mapSelfEquivSndHom f u = u.1.2 := rfl

/-- Freely homotopic maps `f ≃ g` have identical homotopy self-equivalence groups `ℰ(f) = ℰ(g)`. -/
theorem mapSelfEquivSubgroup_eq_of_homotopic {f g : C(X, Y)} (h : f.Homotopic g) :
    mapSelfEquivSubgroup f = mapSelfEquivSubgroup g := by
  ext u
  rw [mem_mapSelfEquivSubgroup_iff, mem_mapSelfEquivSubgroup_iff,
    ContinuousMap.Homotopic.Quotient.sound h]

end MapSelfEquiv

section IdentityMap

/-- For the identity map `id_X : C(X, X)`, `ℰ(id_X)` coincides with the diagonal subgroup
`Δ(ℰ(X)) ≤ ℰ(X) × ℰ(X)`. -/
theorem mapSelfEquivSubgroup_id (X : Type u) [TopologicalSpace X] :
    mapSelfEquivSubgroup (ContinuousMap.id X) = Subgroup.diagonal (HomotopySelfEquivGroup X) := by
  ext ⟨u₁, u₂⟩
  obtain ⟨e₁, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv u₁
  obtain ⟨e₂, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv u₂
  simp

/-- Group isomorphism `ℰ(id_X) ≃* ℰ(X)` given by the first projection from the diagonal subgroup. -/
@[expose]
def mapSelfEquivSubgroupIdMulEquiv {X : Type u} [TopologicalSpace X] :
    mapSelfEquivSubgroup (ContinuousMap.id X) ≃* HomotopySelfEquivGroup X where
  toFun := mapSelfEquivFstHom (ContinuousMap.id X)
  invFun u := ⟨(u, u), by rw [mapSelfEquivSubgroup_id]; simp⟩
  left_inv x := by
    rcases x with ⟨⟨u₁, u₂⟩, hx⟩
    have hdiag : u₁ = u₂ := by simpa [mapSelfEquivSubgroup_id] using hx
    subst hdiag; rfl
  right_inv _ := rfl
  map_mul' := map_mul (mapSelfEquivFstHom (ContinuousMap.id X))

@[simp, grind =] theorem mapSelfEquivSubgroupIdMulEquiv_apply {X : Type u} [TopologicalSpace X]
    (x : mapSelfEquivSubgroup (ContinuousMap.id X)) :
    mapSelfEquivSubgroupIdMulEquiv x = x.1.1 := rfl

@[simp, grind =] theorem mapSelfEquivSubgroupIdMulEquiv_symm_apply {X : Type u}
    [TopologicalSpace X] (u : HomotopySelfEquivGroup X) :
    (mapSelfEquivSubgroupIdMulEquiv.symm u :
      HomotopySelfEquivGroup X × HomotopySelfEquivGroup X) = (u, u) := rfl

end IdentityMap

/-! ### 4. Right-left action `ℛℒ` of `ℰ(X) × ℰ(Y)` on `[X, Y]` and Orbit–Stabilizer bijection -/

section RightLeftAction

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- The right-left action `ℛℒ(([h_X], [h_Y]), [f]) := [h_Y]⁻¹ [f] [h_X]` of
`ℰ(X) × ℰ(Y)` on `[X, Y] = ContinuousMap.Homotopic.Quotient X Y`. -/
@[expose]
def rightLeftAct (u : HomotopySelfEquivGroup X × HomotopySelfEquivGroup Y)
    (q : ContinuousMap.Homotopic.Quotient X Y) : ContinuousMap.Homotopic.Quotient X Y :=
  HomotopyEnd.compQuotientLeft ((u.2⁻¹ : HomotopySelfEquivGroup Y) : HomotopyEnd Y)
    (HomotopyEnd.compQuotientRight q (u.1 : HomotopyEnd X))

@[simp, grind =] theorem rightLeftAct_ofHomotopyEquiv_mk (hX : X ≃ₕ X) (hY : Y ≃ₕ Y)
    (f : C(X, Y)) :
    rightLeftAct (HomotopySelfEquivGroup.ofHomotopyEquiv hX,
        HomotopySelfEquivGroup.ofHomotopyEquiv hY) (ContinuousMap.Homotopic.Quotient.mk f) =
      ContinuousMap.Homotopic.Quotient.mk (hY.invFun.comp (f.comp hX.toFun)) := rfl

/-- The identity pair `(1, 1)` acts trivially under `rightLeftAct`. -/
@[simp, grind =] theorem rightLeftAct_one (q : ContinuousMap.Homotopic.Quotient X Y) :
    rightLeftAct 1 q = q := by
  simp [rightLeftAct]

/-- Right-action associativity law for `rightLeftAct`: `ℛℒ(u * v, q) = ℛℒ(v, ℛℒ(u, q))`. -/
theorem rightLeftAct_mul (u v : HomotopySelfEquivGroup X × HomotopySelfEquivGroup Y)
    (q : ContinuousMap.Homotopic.Quotient X Y) :
    rightLeftAct (u * v) q = rightLeftAct v (rightLeftAct u q) := by
  change HomotopyEnd.compQuotientLeft ↑(u.2 * v.2)⁻¹
      (HomotopyEnd.compQuotientRight q ↑(u.1 * v.1)) =
    HomotopyEnd.compQuotientLeft ↑v.2⁻¹
      (HomotopyEnd.compQuotientRight
        (HomotopyEnd.compQuotientLeft ↑u.2⁻¹ (HomotopyEnd.compQuotientRight q ↑u.1)) ↑v.1)
  rw [mul_inv_rev, Units.val_mul, Units.val_mul, HomotopyEnd.compQuotientLeft_mul,
    HomotopyEnd.compQuotientRight_mul, HomotopyEnd.compQuotientLeft_compQuotientRight]

/-- Right `MulAction` of `ℰ(X) × ℰ(Y)` (packaged via `MulOpposite`) on `[X, Y]`. -/
instance instMulActionOppositeQuotient :
    MulAction (HomotopySelfEquivGroup X × HomotopySelfEquivGroup Y)ᵐᵒᵖ
      (ContinuousMap.Homotopic.Quotient X Y) where
  smul u q := rightLeftAct u.unop q
  one_smul := rightLeftAct_one
  mul_smul u v q := rightLeftAct_mul v.unop u.unop q

@[simp, grind =] theorem op_smul_quotient_eq_rightLeftAct
    (u : HomotopySelfEquivGroup X × HomotopySelfEquivGroup Y)
    (q : ContinuousMap.Homotopic.Quotient X Y) :
    MulOpposite.op u • q = rightLeftAct u q := rfl

/-- Stabilizer characterization of `ℰ(f)`: `u ∈ ℰ(f)` if and only if `u` fixes `[f]` under
`rightLeftAct`. -/
theorem mem_mapSelfEquivSubgroup_iff_rightLeftAct_eq {f : C(X, Y)}
    {u : HomotopySelfEquivGroup X × HomotopySelfEquivGroup Y} :
    u ∈ mapSelfEquivSubgroup f ↔
      rightLeftAct u (ContinuousMap.Homotopic.Quotient.mk f) =
        ContinuousMap.Homotopic.Quotient.mk f := by
  rw [mem_mapSelfEquivSubgroup_iff, rightLeftAct]
  refine ⟨fun h ↦ by rw [h, ← HomotopyEnd.compQuotientLeft_mul, Units.inv_mul,
    HomotopyEnd.compQuotientLeft_one], fun h ↦ ?_⟩
  let u2inv : HomotopyEnd Y := ((u.2⁻¹ : HomotopySelfEquivGroup Y) : HomotopyEnd Y)
  calc HomotopyEnd.compQuotientRight (ContinuousMap.Homotopic.Quotient.mk f) (u.1 : HomotopyEnd X)
    _ = HomotopyEnd.compQuotientLeft ((u.2 : HomotopyEnd Y) * u2inv)
        (HomotopyEnd.compQuotientRight (ContinuousMap.Homotopic.Quotient.mk f)
          (u.1 : HomotopyEnd X)) := by
        rw [Units.mul_inv, HomotopyEnd.compQuotientLeft_one]
    _ = HomotopyEnd.compQuotientLeft (u.2 : HomotopyEnd Y)
        (ContinuousMap.Homotopic.Quotient.mk f) := by
        rw [HomotopyEnd.compQuotientLeft_mul, h]

/-- The orbit `𝒪(f) ⊆ [X, Y]` of `[f]` under the right-left action of `ℰ(X) × ℰ(Y)`. -/
@[expose]
def rightLeftOrbit (f : C(X, Y)) : Set (ContinuousMap.Homotopic.Quotient X Y) :=
  Set.range fun u : HomotopySelfEquivGroup X × HomotopySelfEquivGroup Y ↦
    rightLeftAct u (ContinuousMap.Homotopic.Quotient.mk f)

/-- Membership criterion for the right-left orbit `rightLeftOrbit f`. -/
theorem mem_rightLeftOrbit_iff {f : C(X, Y)} {q : ContinuousMap.Homotopic.Quotient X Y} :
    q ∈ rightLeftOrbit f ↔ ∃ u : HomotopySelfEquivGroup X × HomotopySelfEquivGroup Y,
      rightLeftAct u (ContinuousMap.Homotopic.Quotient.mk f) = q := Iff.rfl

/-- Orbit–Stabilizer bijection `(ℰ(X) × ℰ(Y)) ⧸ ℰ(f) ≃ 𝒪(f)` sending a left coset `u · ℰ(f)` to
`ℛℒ(u⁻¹, [f])`. -/
@[expose]
noncomputable def rightLeftOrbitEquiv (f : C(X, Y)) :
    (HomotopySelfEquivGroup X × HomotopySelfEquivGroup Y) ⧸ mapSelfEquivSubgroup f ≃
      rightLeftOrbit f :=
  Equiv.ofBijective
    (Quotient.lift
      (fun u : HomotopySelfEquivGroup X × HomotopySelfEquivGroup Y ↦
        (⟨rightLeftAct u⁻¹ (ContinuousMap.Homotopic.Quotient.mk f), ⟨u⁻¹, rfl⟩⟩ :
          rightLeftOrbit f))
      fun u₁ u₂ hrel ↦ Subtype.ext <| by
        have hmem : u₁⁻¹ * u₂ ∈ mapSelfEquivSubgroup f := QuotientGroup.leftRel_apply.mp hrel
        rw [mem_mapSelfEquivSubgroup_iff_rightLeftAct_eq, rightLeftAct_mul] at hmem
        calc rightLeftAct u₁⁻¹ (ContinuousMap.Homotopic.Quotient.mk f)
          _ = rightLeftAct (u₂ * u₂⁻¹)
              (rightLeftAct u₁⁻¹ (ContinuousMap.Homotopic.Quotient.mk f)) := by
              rw [mul_inv_cancel, rightLeftAct_one]
          _ = rightLeftAct u₂⁻¹ (ContinuousMap.Homotopic.Quotient.mk f) := by
              rw [rightLeftAct_mul, hmem])
    ⟨Quotient.ind₂ fun u₁ u₂ heq ↦ Quotient.sound <| QuotientGroup.leftRel_apply.mpr <| by
        have hact : rightLeftAct u₁⁻¹ (ContinuousMap.Homotopic.Quotient.mk f) =
            rightLeftAct u₂⁻¹ (ContinuousMap.Homotopic.Quotient.mk f) := congrArg Subtype.val heq
        rw [mem_mapSelfEquivSubgroup_iff_rightLeftAct_eq, rightLeftAct_mul, hact,
          ← rightLeftAct_mul, inv_mul_cancel, rightLeftAct_one],
     fun ⟨q, u, hu⟩ ↦ ⟨QuotientGroup.mk u⁻¹, Subtype.ext (by simpa using hu)⟩⟩

@[simp, grind =] theorem coe_rightLeftOrbitEquiv_mk (f : C(X, Y))
    (u : HomotopySelfEquivGroup X × HomotopySelfEquivGroup Y) :
    (rightLeftOrbitEquiv f (QuotientGroup.mk u) : ContinuousMap.Homotopic.Quotient X Y) =
      rightLeftAct u⁻¹ (ContinuousMap.Homotopic.Quotient.mk f) := rfl

end RightLeftAction

/-! ### 5. `ℰ`-maps, co-`ℰ`-maps, strong variants, and projection characterizations -/

section EMaps

/-- The transposed graph `Γ_ψ^t = {(ψ h, h) | h ∈ F} ≤ G × F` of a group homomorphism
`ψ : F →* G`. -/
@[expose]
def coGraphSubgroup {G : Type*} {F : Type*} [Group G] [Group F] (ψ : F →* G) :
    Subgroup (G × F) where
  carrier := {p | ψ p.2 = p.1}
  one_mem' := map_one ψ
  mul_mem' {a b} ha hb := by change ψ (a.2 * b.2) = a.1 * b.1; rw [map_mul, ha, hb]
  inv_mem' {a} ha := by change ψ a.2⁻¹ = a.1⁻¹; rw [map_inv, ha]

@[simp, grind =] theorem mem_coGraphSubgroup_iff {G : Type*} {F : Type*} [Group G] [Group F]
    {ψ : F →* G} {p : G × F} : p ∈ coGraphSubgroup ψ ↔ ψ p.2 = p.1 := Iff.rfl

variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous map `f : C(X, Y)` is an `ℰ`-map if there exists a group homomorphism
`φ : ℰ(X) →* ℰ(Y)` whose graph `Γ_φ` is contained in `ℰ(f)`. -/
@[expose]
def IsEMap (f : C(X, Y)) : Prop :=
  ∃ φ : HomotopySelfEquivGroup X →* HomotopySelfEquivGroup Y, φ.graph ≤ mapSelfEquivSubgroup f

/-- Unfolding characterization of `IsEMap`. -/
theorem isEMap_iff {f : C(X, Y)} :
    IsEMap f ↔ ∃ φ : HomotopySelfEquivGroup X →* HomotopySelfEquivGroup Y,
      φ.graph ≤ mapSelfEquivSubgroup f := Iff.rfl

/-- A continuous map `f : C(X, Y)` is a co-`ℰ`-map if there exists a group homomorphism
`ψ : ℰ(Y) →* ℰ(X)` whose transposed graph `Γ_ψ^t` is contained in `ℰ(f)`. -/
@[expose]
def IsCoEMap (f : C(X, Y)) : Prop :=
  ∃ ψ : HomotopySelfEquivGroup Y →* HomotopySelfEquivGroup X,
    coGraphSubgroup ψ ≤ mapSelfEquivSubgroup f

/-- Unfolding characterization of `IsCoEMap`. -/
theorem isCoEMap_iff {f : C(X, Y)} :
    IsCoEMap f ↔ ∃ ψ : HomotopySelfEquivGroup Y →* HomotopySelfEquivGroup X,
      coGraphSubgroup ψ ≤ mapSelfEquivSubgroup f := Iff.rfl

/-- A continuous map `f : C(X, Y)` is a strong `ℰ`-map if `ℰ(f)` is equal to the graph `Γ_φ` of
some group homomorphism `φ : ℰ(X) →* ℰ(Y)`. -/
@[expose]
def IsStrongEMap (f : C(X, Y)) : Prop :=
  ∃ φ : HomotopySelfEquivGroup X →* HomotopySelfEquivGroup Y, φ.graph = mapSelfEquivSubgroup f

/-- Unfolding characterization of `IsStrongEMap`. -/
theorem isStrongEMap_iff {f : C(X, Y)} :
    IsStrongEMap f ↔ ∃ φ : HomotopySelfEquivGroup X →* HomotopySelfEquivGroup Y,
      φ.graph = mapSelfEquivSubgroup f := Iff.rfl

/-- A continuous map `f : C(X, Y)` is a strong co-`ℰ`-map if `ℰ(f)` is equal to the transposed
graph `Γ_ψ^t` of some group homomorphism `ψ : ℰ(Y) →* ℰ(X)`. -/
@[expose]
def IsStrongCoEMap (f : C(X, Y)) : Prop :=
  ∃ ψ : HomotopySelfEquivGroup Y →* HomotopySelfEquivGroup X,
    coGraphSubgroup ψ = mapSelfEquivSubgroup f

/-- Unfolding characterization of `IsStrongCoEMap`. -/
theorem isStrongCoEMap_iff {f : C(X, Y)} :
    IsStrongCoEMap f ↔ ∃ ψ : HomotopySelfEquivGroup Y →* HomotopySelfEquivGroup X,
      coGraphSubgroup ψ = mapSelfEquivSubgroup f := Iff.rfl

/-- Every strong `ℰ`-map is an `ℰ`-map. -/
theorem IsStrongEMap.isEMap {f : C(X, Y)} (hf : IsStrongEMap f) : IsEMap f :=
  hf.imp fun _ hφ ↦ hφ.le

/-- Every strong co-`ℰ`-map is a co-`ℰ`-map. -/
theorem IsStrongCoEMap.isCoEMap {f : C(X, Y)} (hf : IsStrongCoEMap f) : IsCoEMap f :=
  hf.imp fun _ hψ ↦ hψ.le

/-- A continuous map `f : C(X, Y)` is a strong `ℰ`-map if and only if the first projection
`p₁ : ℰ(f) →* ℰ(X)` is a group isomorphism (bijective). -/
theorem isStrongEMap_iff_bijective_fstHom {f : C(X, Y)} :
    IsStrongEMap f ↔ Function.Bijective (mapSelfEquivFstHom f) := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨fun a b hab ↦ ?_, fun u ↦ ?_⟩, fun hb ↦ ?_⟩
  · have ha : φ a.1.1 = a.1.2 := MonoidHom.mem_graph.mp (hφ.symm ▸ a.2)
    have hb' : φ b.1.1 = b.1.2 := MonoidHom.mem_graph.mp (hφ.symm ▸ b.2)
    exact Subtype.ext (Prod.ext hab (ha.symm.trans ((congrArg φ hab).trans hb')))
  · exact ⟨⟨(u, φ u), hφ ▸ MonoidHom.mem_graph.mpr rfl⟩, rfl⟩
  · let e := MulEquiv.ofBijective (mapSelfEquivFstHom f) hb
    refine ⟨(mapSelfEquivSndHom f).comp e.symm.toMonoidHom, SetLike.ext fun p ↦ ?_⟩
    rw [MonoidHom.mem_graph, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    refine ⟨fun hp ↦ Prod.ext (e.apply_symm_apply p.1).symm hp.symm ▸ (e.symm p.1).2, fun hp ↦ ?_⟩
    have hs : e.symm p.1 = ⟨p, hp⟩ := e.symm_apply_eq.mpr rfl
    rw [hs]; rfl

/-- A continuous map `f : C(X, Y)` is a strong co-`ℰ`-map if and only if the second projection
`p₂ : ℰ(f) →* ℰ(Y)` is a group isomorphism (bijective). -/
theorem isStrongCoEMap_iff_bijective_sndHom {f : C(X, Y)} :
    IsStrongCoEMap f ↔ Function.Bijective (mapSelfEquivSndHom f) := by
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ⟨fun a b hab ↦ ?_, fun v ↦ ?_⟩, fun hb ↦ ?_⟩
  · have ha : ψ a.1.2 = a.1.1 := mem_coGraphSubgroup_iff.mp (hψ.symm ▸ a.2)
    have hb' : ψ b.1.2 = b.1.1 := mem_coGraphSubgroup_iff.mp (hψ.symm ▸ b.2)
    exact Subtype.ext (Prod.ext (ha.symm.trans ((congrArg ψ hab).trans hb')) hab)
  · exact ⟨⟨(ψ v, v), hψ ▸ mem_coGraphSubgroup_iff.mpr rfl⟩, rfl⟩
  · let e := MulEquiv.ofBijective (mapSelfEquivSndHom f) hb
    refine ⟨(mapSelfEquivFstHom f).comp e.symm.toMonoidHom, SetLike.ext fun p ↦ ?_⟩
    rw [mem_coGraphSubgroup_iff, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
    refine ⟨fun hp ↦ Prod.ext hp.symm (e.apply_symm_apply p.2).symm ▸ (e.symm p.2).2, fun hp ↦ ?_⟩
    have hs : e.symm p.2 = ⟨p, hp⟩ := e.symm_apply_eq.mpr rfl
    rw [hs]; rfl

/-- The identity map `id_X : C(X, X)` is a strong `ℰ`-map, witnessed by `id_{ℰ(X)}`. -/
theorem isStrongEMap_id : IsStrongEMap (ContinuousMap.id X) :=
  ⟨MonoidHom.id (HomotopySelfEquivGroup X), by
    rw [mapSelfEquivSubgroup_id]; ext p; simp [MonoidHom.mem_graph]⟩

/-- The identity map `id_X : C(X, X)` is a strong co-`ℰ`-map, witnessed by `id_{ℰ(X)}`. -/
theorem isStrongCoEMap_id : IsStrongCoEMap (ContinuousMap.id X) :=
  ⟨MonoidHom.id (HomotopySelfEquivGroup X), by
    rw [mapSelfEquivSubgroup_id]; ext p; simp [eq_comm]⟩

/-- A continuous map `f : C(X, Y)` is an `ℰ`-map if and only if the first projection
`p₁ : ℰ(f) →* ℰ(X)` admits a group homomorphism section `s : ℰ(X) →* ℰ(f)`. -/
theorem isEMap_iff_exists_section_fstHom {f : C(X, Y)} :
    IsEMap f ↔ ∃ s : HomotopySelfEquivGroup X →* mapSelfEquivSubgroup f,
      (mapSelfEquivFstHom f).comp s = MonoidHom.id _ := by
  refine ⟨fun ⟨φ, hφ⟩ ↦ ⟨{
    toFun := fun u ↦ ⟨(u, φ u), hφ (MonoidHom.mem_graph.mpr rfl)⟩
    map_one' := by ext <;> simp
    map_mul' := fun _ _ ↦ by ext <;> simp }, MonoidHom.ext fun _ ↦ rfl⟩, fun ⟨s, hs⟩ ↦ ?_⟩
  refine ⟨(mapSelfEquivSndHom f).comp s, fun p hp ↦ ?_⟩
  rw [MonoidHom.mem_graph, MonoidHom.comp_apply, mapSelfEquivSndHom_apply] at hp
  exact Prod.ext (DFunLike.congr_fun hs p.1).symm hp.symm ▸ (s p.1).2

/-- A continuous map `f : C(X, Y)` is a co-`ℰ`-map if and only if the second projection
`p₂ : ℰ(f) →* ℰ(Y)` admits a group homomorphism section `s : ℰ(Y) →* ℰ(f)`. -/
theorem isCoEMap_iff_exists_section_sndHom {f : C(X, Y)} :
    IsCoEMap f ↔ ∃ s : HomotopySelfEquivGroup Y →* mapSelfEquivSubgroup f,
      (mapSelfEquivSndHom f).comp s = MonoidHom.id _ := by
  refine ⟨fun ⟨ψ, hψ⟩ ↦ ⟨{
    toFun := fun v ↦ ⟨(ψ v, v), hψ (mem_coGraphSubgroup_iff.mpr rfl)⟩
    map_one' := by ext <;> simp
    map_mul' := fun _ _ ↦ by ext <;> simp }, MonoidHom.ext fun _ ↦ rfl⟩, fun ⟨s, hs⟩ ↦ ?_⟩
  refine ⟨(mapSelfEquivFstHom f).comp s, fun p hp ↦ ?_⟩
  rw [mem_coGraphSubgroup_iff, MonoidHom.comp_apply, mapSelfEquivFstHom_apply] at hp
  exact Prod.ext hp.symm (DFunLike.congr_fun hs p.2).symm ▸ (s p.2).2

end EMaps

/-! ### 6. Constant and nullhomotopic maps into path-connected targets -/

section ConstantAndNullhomotopic

variable {Y : Type v} [TopologicalSpace Y] [PathConnectedSpace Y]

/-- When `Y` is path-connected, the homotopy self-equivalence group `ℰ(c)` of any constant map
`c = const X y₀ : C(X, Y)` is the full product `ℰ(X) × ℰ(Y)` (`⊤`). -/
theorem mapSelfEquivSubgroup_const_eq_top (X : Type u) [TopologicalSpace X] (y₀ : Y) :
    mapSelfEquivSubgroup (ContinuousMap.const X y₀) = ⊤ := by
  rw [eq_top_iff]; rintro ⟨u₁, u₂⟩ -
  obtain ⟨hX, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv u₁
  obtain ⟨hY, rfl⟩ := HomotopySelfEquivGroup.exists_ofHomotopyEquiv u₂
  rw [ofHomotopyEquiv_mem_mapSelfEquivSubgroup_iff]
  let γ := PathConnectedSpace.somePath y₀ (hY.toFun y₀)
  exact ⟨⟨⟨fun p ↦ γ p.1, γ.continuous.comp continuous_fst⟩, fun _ ↦ γ.source, fun _ ↦ γ.target⟩⟩

/-- When `Y` is path-connected, any continuous map `f : C(X, Y)` freely homotopic to a constant map
has `ℰ(f) = ⊤`. -/
theorem mapSelfEquivSubgroup_eq_top_of_homotopic_const {X : Type u} [TopologicalSpace X]
    {f : C(X, Y)} {y₀ : Y} (hf : f.Homotopic (ContinuousMap.const X y₀)) :
    mapSelfEquivSubgroup f = ⊤ :=
  (mapSelfEquivSubgroup_eq_of_homotopic hf).trans (mapSelfEquivSubgroup_const_eq_top X y₀)

/-- When `Y` is path-connected, any nullhomotopic continuous map `f : C(X, Y)` has `ℰ(f) = ⊤`. -/
theorem mapSelfEquivSubgroup_eq_top_of_nullhomotopic {X : Type u} [TopologicalSpace X]
    {f : C(X, Y)} (hf : f.Nullhomotopic) : mapSelfEquivSubgroup f = ⊤ :=
  let ⟨_, hy₀⟩ := hf; mapSelfEquivSubgroup_eq_top_of_homotopic_const hy₀

/-- If `Y` is path-connected and `ℰ(Y)` is nontrivial, no constant map `const X y₀ : C(X, Y)` can
be a strong `ℰ`-map. -/
theorem not_isStrongEMap_const [Nontrivial (HomotopySelfEquivGroup Y)]
    (X : Type u) [TopologicalSpace X] (y₀ : Y) : ¬ IsStrongEMap (ContinuousMap.const X y₀) := by
  rintro ⟨φ, hφ⟩; rw [mapSelfEquivSubgroup_const_eq_top] at hφ
  obtain ⟨v, hv⟩ := exists_ne (1 : HomotopySelfEquivGroup Y)
  have hmem : ((1 : HomotopySelfEquivGroup X), v) ∈ φ.graph := hφ.symm ▸ Subgroup.mem_top _
  rw [MonoidHom.mem_graph, map_one] at hmem; exact hv hmem.symm

/-- If `Y` is path-connected and `ℰ(X)` is nontrivial, no constant map `const X y₀ : C(X, Y)` can
be a strong co-`ℰ`-map. -/
theorem not_isStrongCoEMap_const {X : Type u} [TopologicalSpace X]
    [Nontrivial (HomotopySelfEquivGroup X)] (y₀ : Y) :
    ¬ IsStrongCoEMap (ContinuousMap.const X y₀) := by
  rintro ⟨ψ, hψ⟩; rw [mapSelfEquivSubgroup_const_eq_top] at hψ
  obtain ⟨u, hu⟩ := exists_ne (1 : HomotopySelfEquivGroup X)
  have hmem : (u, (1 : HomotopySelfEquivGroup Y)) ∈ coGraphSubgroup ψ :=
    hψ.symm ▸ Subgroup.mem_top _
  rw [mem_coGraphSubgroup_iff, map_one] at hmem; exact hu hmem.symm

end ConstantAndNullhomotopic

end Papers.arxiv_2605_30835
