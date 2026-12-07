module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Andrea Pinamonti, Dung The
   Tran, Boqing Xue, "Sharp refined-direction Kakeya estimates in finite Heisenberg groups",
   arXiv:2608.14059v1, https://arxiv.org/abs/2608.14059v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_14059.Defs
public import Mathlib.Algebra.Group.Action.Basic
public import Mathlib.Algebra.Group.Action.Pretransitive
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Module.Equiv.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine Symplectic Symmetry Group and Probabilistic Covering of Refined Directions

This module formalizes the affine symplectic symmetry group $\mathcal{G}_n$ of the finite
Heisenberg group $\mathbb{H}_n(\mathbb{F}_q)$, its induced transitive action on the refined
direction space $\mathcal{D}_n$, the covariance of the refined-direction Kakeya maximal operator
$\mathcal{M}^{\mathrm{rd}}$, and the probabilistic covering lemma moving copies of any nonempty
direction set $\Omega \subset \mathcal{D}_n$ so that their union covers at least half of the affine
chart $\mathcal{D}_n^{\mathrm{aff}}$, under standard Lean axioms.

## Main declarations

- `symplecticSubgroup`, `SymplecticAut`, `exists_symplecticAut_apply_eq`: the linear symplectic
  group $\mathrm{Sp}(V, \sigma)$ and its transitivity on nonzero horizontal vectors.
- `AffineSymplectic`, `affineSymplecticPerm`, `smulFinset`: the affine symplectic group
  $\mathcal{G}_n$, its group law, its action by permutations on $\mathbb{H}_n(\mathbb{F})$, and
  pointwise transport of finite subsets.
- `smulFinset_horizontalLinePts`, `refinedDir_smul`, `exists_smul_refinedDirection_eq`,
  `instIsPretransitiveAffineSymplecticRefinedDirection`: preservation of horizontal lines and
  well-defined transitive induced action on $\mathcal{D}_n$.
- `refinedMaximalOp_comp_inv_smul`, `refinedMaximalOp_charFun_smulFinset`,
  `richDirections_smulFinset`: covariance of $\mathcal{M}^{\mathrm{rd}}$ and equivariance of
  $\lambda$-rich refined direction sets under $\mathcal{G}_n$.
- `card_filter_inv_smul_mem_mul_card`, `exists_affineSymplectic_covering`: uniform fiber counting
  and deterministic covering of at least $\frac{1}{2} |\mathbb{F}|^{2n}$ directions in
  $\mathcal{D}_n^{\mathrm{aff}}$ by $J \le 6 |\mathbb{F}|^{2n} / |\Omega|$ translates of $\Omega$.

## Source correspondence

- Section 5 (`eq:affine-symplectic-map`, `eq:symmetry-composition`): `symplecticSubgroup`,
  `SymplecticAut`, `AffineSymplectic`, `instGroupAffineSymplectic`,
  `instMulActionAffineSymplecticHeisenbergN`, `smul_heisenbergN_eq_mul`, `affineSymplecticPerm`.
- Section 5, Lemma 5.1 (`lem:symmetry-action`, `eq:direction-action`, `eq:maximal-covariance`,
  `eq:image-horizontal-line`): `smulFinset_horizontalLinePts`,
  `instMulActionAffineSymplecticHorizontalLine`, `instMulActionAffineSymplecticRefinedDirection`,
  `smul_mkRefinedDirection`, `refinedDir_smul`, `exists_smul_refinedDirection_eq`,
  `instIsPretransitiveAffineSymplecticRefinedDirection`, `refinedMaximalOp_comp_inv_smul`,
  `refinedMaximalOp_charFun_smulFinset`, `richDirections_smulFinset`.
- Section 5, Lemma 5.2 (`lem:covering-direction-set`): `card_filter_inv_smul_mem_mul_card`,
  `exists_affineSymplectic_covering`.

-/

public section

namespace Papers.arxiv_2608_14059

open scoped LinearAlgebra.Projectivization

/-! ### Linear symplectic group and transitivity on nonzero horizontal vectors -/

/-- Subgroup $\mathrm{Sp}(V, \sigma)$ of linear automorphisms preserving `symplecticForm`. -/
def symplecticSubgroup (n : ℕ) (𝔽 : Type*) [CommRing 𝔽] :
    Subgroup (HorizontalSpace n 𝔽 ≃ₗ[𝔽] HorizontalSpace n 𝔽) where
  carrier := {S | ∀ z w, symplecticForm n 𝔽 (S z) (S w) = symplecticForm n 𝔽 z w}
  mul_mem' {S S'} hS hS' z w := by
    change symplecticForm n 𝔽 (S (S' z)) (S (S' w)) = symplecticForm n 𝔽 z w
    rw [hS, hS']
  one_mem' _ _ := rfl
  inv_mem' {S} hS z w := by simpa using (hS (S.symm z) (S.symm w)).symm

/-- Membership criterion for `symplecticSubgroup n 𝔽`. -/
@[simp] theorem mem_symplecticSubgroup_iff {n : ℕ} {𝔽 : Type*} [CommRing 𝔽]
    {S : HorizontalSpace n 𝔽 ≃ₗ[𝔽] HorizontalSpace n 𝔽} :
    S ∈ symplecticSubgroup n 𝔽 ↔
      ∀ z w, symplecticForm n 𝔽 (S z) (S w) = symplecticForm n 𝔽 z w := Iff.rfl

/-- Type $\mathrm{Sp}(V, \sigma)$ of symplectic linear automorphisms of `HorizontalSpace n 𝔽`. -/
abbrev SymplecticAut (n : ℕ) (𝔽 : Type*) [CommRing 𝔽] : Type _ := symplecticSubgroup n 𝔽

/-- Every element of `SymplecticAut n 𝔽` preserves `symplecticForm`. -/
theorem symplecticForm_symplecticAut {n : ℕ} {𝔽 : Type*} [CommRing 𝔽]
    (S : SymplecticAut n 𝔽) (z w : HorizontalSpace n 𝔽) :
    symplecticForm n 𝔽 (S.1 z) (S.1 w) = symplecticForm n 𝔽 z w := S.2 z w

/-- `Finite` structure on `SymplecticAut n 𝔽` over a finite base ring. -/
instance instFiniteSymplecticAut {n : ℕ} {𝔽 : Type*} [CommRing 𝔽] [Finite 𝔽] :
    Finite (SymplecticAut n 𝔽) :=
  Finite.of_injective
    (fun S : SymplecticAut n 𝔽 ↦ (S.1 : HorizontalSpace n 𝔽 → HorizontalSpace n 𝔽))
    fun _ _ h ↦ Subtype.ext (DFunLike.coe_injective h)

/-- Noncomputable `Fintype` instance on `SymplecticAut n 𝔽` over a `Fintype` ring. -/
noncomputable instance instFintypeSymplecticAut {n : ℕ} {𝔽 : Type*} [CommRing 𝔽] [Fintype 𝔽] :
    Fintype (SymplecticAut n 𝔽) := Fintype.ofFinite _

/-- Classical `DecidableEq` instance on `SymplecticAut n 𝔽`. -/
noncomputable instance instDecidableEqSymplecticAut {n : ℕ} {𝔽 : Type*} [CommRing 𝔽] :
    DecidableEq (SymplecticAut n 𝔽) := Classical.decEq _

section SymplecticTransvection
variable {n : ℕ} {𝔽 : Type*} [CommRing 𝔽]

private def symplecticTransvectionEquiv (v : HorizontalSpace n 𝔽) (a : 𝔽) :
    HorizontalSpace n 𝔽 ≃ₗ[𝔽] HorizontalSpace n 𝔽 where
  toFun u := u + (a * symplecticForm n 𝔽 u v) • v
  map_add' u₁ u₂ := by
    simp only [LinearMap.BilinForm.add_left, mul_add, add_smul]
    abel
  map_smul' c u := by
    simp only [LinearMap.BilinForm.smul_left, RingHom.id_apply, smul_add, smul_smul]
    congr 1; congr 1; ring
  invFun u := u + (-a * symplecticForm n 𝔽 u v) • v
  left_inv u := by
    simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left, symplecticForm_self,
      mul_zero, add_zero, neg_mul, neg_smul, add_neg_cancel_right]
  right_inv u := by
    simp only [LinearMap.BilinForm.add_left, LinearMap.BilinForm.neg_left,
      LinearMap.BilinForm.smul_left, symplecticForm_self, mul_zero, neg_zero, add_zero, neg_mul,
      neg_smul, neg_add_cancel_right]

private def symplecticTransvection (v : HorizontalSpace n 𝔽) (a : 𝔽) : SymplecticAut n 𝔽 :=
  ⟨symplecticTransvectionEquiv v a, fun z w ↦ by
    change symplecticForm n 𝔽 (z + (a * symplecticForm n 𝔽 z v) • v)
      (w + (a * symplecticForm n 𝔽 w v) • v) = symplecticForm n 𝔽 z w
    rw [LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right, LinearMap.BilinForm.add_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
      LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right, symplecticForm_self,
      symplecticForm_swap v w]
    ring⟩

private theorem symplecticTransvection_apply (v : HorizontalSpace n 𝔽) (a : 𝔽)
    (u : HorizontalSpace n 𝔽) :
    (symplecticTransvection v a).1 u = u + (a * symplecticForm n 𝔽 u v) • v := rfl

end SymplecticTransvection

section SymplecticTransitivity
variable {n : ℕ} {𝔽 : Type*} [Field 𝔽]

private theorem exists_symplecticAut_of_form_ne_zero {x y : HorizontalSpace n 𝔽}
    (hxy : symplecticForm n 𝔽 x y ≠ 0) :
    ∃ S : SymplecticAut n 𝔽, S.1 x = y := by
  refine ⟨symplecticTransvection (y - x) (symplecticForm n 𝔽 x y)⁻¹, ?_⟩
  rw [symplecticTransvection_apply, LinearMap.BilinForm.sub_right, symplecticForm_self, sub_zero,
    inv_mul_cancel₀ hxy, one_smul, add_sub_cancel]

/-- The linear symplectic group acts transitively on nonzero vectors of `HorizontalSpace n 𝔽`. -/
theorem exists_symplecticAut_apply_eq {w w' : HorizontalSpace n 𝔽} (hw : w ≠ 0) (hw' : w' ≠ 0) :
    ∃ S : SymplecticAut n 𝔽, S.1 w = w' := by
  obtain ⟨u₁, hu₁⟩ := exists_symplecticForm_eq hw 1
  obtain ⟨u₂, hu₂⟩ := exists_symplecticForm_eq hw' 1
  have hex : ∃ u : HorizontalSpace n 𝔽,
      symplecticForm n 𝔽 u w ≠ 0 ∧ symplecticForm n 𝔽 u w' ≠ 0 := by
    by_cases h₁ : symplecticForm n 𝔽 u₁ w' ≠ 0
    · exact ⟨u₁, by simp [hu₁], h₁⟩
    · push Not at h₁
      by_cases h₂ : symplecticForm n 𝔽 u₂ w ≠ 0
      · exact ⟨u₂, h₂, by simp [hu₂]⟩
      · push Not at h₂
        refine ⟨u₁ + u₂, ?_, ?_⟩
        · rw [LinearMap.BilinForm.add_left, hu₁, h₂, add_zero]; exact one_ne_zero
        · rw [LinearMap.BilinForm.add_left, h₁, hu₂, zero_add]; exact one_ne_zero
  rcases hex with ⟨u, huw, huw'⟩
  have hwu : symplecticForm n 𝔽 w u ≠ 0 := by
    rw [symplecticForm_swap]; exact neg_ne_zero.mpr huw
  obtain ⟨S₁, hS₁⟩ := exists_symplecticAut_of_form_ne_zero hwu
  obtain ⟨S₂, hS₂⟩ := exists_symplecticAut_of_form_ne_zero huw'
  refine ⟨S₂ * S₁, ?_⟩
  change S₂.1 (S₁.1 w) = w'
  rw [hS₁, hS₂]

end SymplecticTransitivity

/-! ### Affine symplectic group and action on the Heisenberg group -/

/-- The affine symplectic group $\mathcal{G}_n = V \times \mathbb{F} \times \mathrm{Sp}(V, \sigma)$
acting on $\mathbb{H}_n(\mathbb{F})$. -/
@[ext]
structure AffineSymplectic (n : ℕ) (𝔽 : Type*) [CommRing 𝔽] where
  /-- Horizontal translation component in $V = \mathbb{F}^n \times \mathbb{F}^n$. -/
  b : HorizontalSpace n 𝔽
  /-- Central translation component in $\mathbb{F}$. -/
  τ : 𝔽
  /-- Symplectic linear automorphism component in $\mathrm{Sp}(V, \sigma)$. -/
  S : SymplecticAut n 𝔽

section AffineSymplecticCommRing
variable {n : ℕ} {𝔽 : Type*} [CommRing 𝔽]

/-- Canonical equivalence between `AffineSymplectic n 𝔽` and the product of its coordinates. -/
def affineSymplecticEquivProd :
    AffineSymplectic n 𝔽 ≃ HorizontalSpace n 𝔽 × 𝔽 × SymplecticAut n 𝔽 where
  toFun g := (g.b, g.τ, g.S)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coordinate projection of `affineSymplecticEquivProd`. -/
@[simp] theorem affineSymplecticEquivProd_apply (g : AffineSymplectic n 𝔽) :
    affineSymplecticEquivProd g = (g.b, g.τ, g.S) := by rfl

/-- Inverse coordinate map of `affineSymplecticEquivProd`. -/
@[simp] theorem affineSymplecticEquivProd_symm_apply
    (x : HorizontalSpace n 𝔽 × 𝔽 × SymplecticAut n 𝔽) :
    affineSymplecticEquivProd.symm x = ⟨x.1, x.2.1, x.2.2⟩ := by rfl

/-- `Finite` instance on `AffineSymplectic n 𝔽` over a finite base ring. -/
instance instFiniteAffineSymplectic [Finite 𝔽] : Finite (AffineSymplectic n 𝔽) :=
  Finite.of_equiv _ affineSymplecticEquivProd.symm

/-- Noncomputable `Fintype` instance on `AffineSymplectic n 𝔽` over a `Fintype` ring. -/
noncomputable instance instFintypeAffineSymplectic [Fintype 𝔽] :
    Fintype (AffineSymplectic n 𝔽) := Fintype.ofFinite _

/-- Classical `DecidableEq` instance on `AffineSymplectic n 𝔽`. -/
noncomputable instance instDecidableEqAffineSymplectic :
    DecidableEq (AffineSymplectic n 𝔽) := Classical.decEq _

/-- Composition law $g_{b, \tau, S} \circ g_{b', \tau', S'} =
g_{b + S b', \tau + \tau' + \sigma(b, S b'), S S'}$ on `AffineSymplectic n 𝔽`. -/
instance instMulAffineSymplectic : Mul (AffineSymplectic n 𝔽) :=
  ⟨fun g g' ↦ ⟨g.b + g.S.1 g'.b, g.τ + g'.τ + symplecticForm n 𝔽 g.b (g.S.1 g'.b), g.S * g'.S⟩⟩

/-- Identity element $g_{0, 0, \mathrm{Id}_V}$ of `AffineSymplectic n 𝔽`. -/
instance instOneAffineSymplectic : One (AffineSymplectic n 𝔽) := ⟨⟨0, 0, 1⟩⟩

/-- Inverse $g_{b, \tau, S}^{-1} = g_{-S^{-1} b, -\tau, S^{-1}}$ in `AffineSymplectic n 𝔽`. -/
instance instInvAffineSymplectic : Inv (AffineSymplectic n 𝔽) :=
  ⟨fun g ↦ ⟨-g.S⁻¹.1 g.b, -g.τ, g.S⁻¹⟩⟩

/-- Horizontal translation coordinate of a product in `AffineSymplectic n 𝔽`. -/
@[simp] theorem mul_b (g g' : AffineSymplectic n 𝔽) : (g * g').b = g.b + g.S.1 g'.b := rfl

/-- Central translation coordinate of a product in `AffineSymplectic n 𝔽`. -/
@[simp] theorem mul_τ (g g' : AffineSymplectic n 𝔽) :
    (g * g').τ = g.τ + g'.τ + symplecticForm n 𝔽 g.b (g.S.1 g'.b) := rfl

/-- Linear symplectic coordinate of a product in `AffineSymplectic n 𝔽`. -/
@[simp] theorem mul_S (g g' : AffineSymplectic n 𝔽) : (g * g').S = g.S * g'.S := rfl

/-- Horizontal translation coordinate of `1 : AffineSymplectic n 𝔽`. -/
@[simp] theorem one_b : (1 : AffineSymplectic n 𝔽).b = 0 := rfl

/-- Central translation coordinate of `1 : AffineSymplectic n 𝔽`. -/
@[simp] theorem one_τ : (1 : AffineSymplectic n 𝔽).τ = 0 := rfl

/-- Linear symplectic coordinate of `1 : AffineSymplectic n 𝔽`. -/
@[simp] theorem one_S : (1 : AffineSymplectic n 𝔽).S = 1 := rfl

/-- Horizontal translation coordinate of an inverse in `AffineSymplectic n 𝔽`. -/
@[simp] theorem inv_b (g : AffineSymplectic n 𝔽) : g⁻¹.b = -g.S⁻¹.1 g.b := rfl

/-- Central translation coordinate of an inverse in `AffineSymplectic n 𝔽`. -/
@[simp] theorem inv_τ (g : AffineSymplectic n 𝔽) : g⁻¹.τ = -g.τ := rfl

/-- Linear symplectic coordinate of an inverse in `AffineSymplectic n 𝔽`. -/
@[simp] theorem inv_S (g : AffineSymplectic n 𝔽) : g⁻¹.S = g.S⁻¹ := rfl

/-- Group structure on `AffineSymplectic n 𝔽`. -/
instance instGroupAffineSymplectic : Group (AffineSymplectic n 𝔽) where
  mul_assoc g g' g'' := by
    ext1
    · simp [map_add, add_assoc]
    · simp only [mul_τ, mul_b, mul_S, Subgroup.coe_mul, mul_apply_eq_comp, map_add,
        LinearMap.add_apply, symplecticForm_symplecticAut]
      ring
    · exact mul_assoc g.S g'.S g''.S
  one_mul g := by ext1 <;> simp
  mul_one g := by ext1 <;> simp
  inv_mul_cancel g := by
    ext1
    · simp
    · simp
    · exact inv_mul_cancel g.S

/-- Inhabited instance on `AffineSymplectic n 𝔽` given by the identity transformation. -/
instance instInhabitedAffineSymplectic : Inhabited (AffineSymplectic n 𝔽) := ⟨1⟩

/-- Scalar action $g_{b, \tau, S}(z, t) = (b + S z, \tau + t + \sigma(b, S z))$ of
`AffineSymplectic n 𝔽` on `HeisenbergN n 𝔽`. -/
instance instSMulAffineSymplecticHeisenbergN :
    SMul (AffineSymplectic n 𝔽) (HeisenbergN n 𝔽) :=
  ⟨fun g p ↦ ⟨g.b + g.S.1 p.z, g.τ + p.t + symplecticForm n 𝔽 g.b (g.S.1 p.z)⟩⟩

/-- Horizontal coordinate of `g • p` in `HeisenbergN n 𝔽`. -/
@[simp] theorem smul_heisenbergN_z (g : AffineSymplectic n 𝔽) (p : HeisenbergN n 𝔽) :
    (g • p).z = g.b + g.S.1 p.z := rfl

/-- Central coordinate of `g • p` in `HeisenbergN n 𝔽`. -/
@[simp] theorem smul_heisenbergN_t (g : AffineSymplectic n 𝔽) (p : HeisenbergN n 𝔽) :
    (g • p).t = g.τ + p.t + symplecticForm n 𝔽 g.b (g.S.1 p.z) := rfl

/-- Multiplicative group action of `AffineSymplectic n 𝔽` on `HeisenbergN n 𝔽`. -/
instance instMulActionAffineSymplecticHeisenbergN :
    MulAction (AffineSymplectic n 𝔽) (HeisenbergN n 𝔽) where
  one_smul p := HeisenbergN.ext (by simp) (by simp)
  mul_smul g g' p := HeisenbergN.ext
    (by simp [map_add, add_assoc])
    (by
      simp only [smul_heisenbergN_t, smul_heisenbergN_z, mul_τ, mul_b, mul_S, Subgroup.coe_mul,
        mul_apply_eq_comp, map_add, LinearMap.add_apply, symplecticForm_symplecticAut]
      ring)

/-- Factorization $g_{b, \tau, S}(z, t) = (b, \tau) \cdot (S z, t)$ in `HeisenbergN n 𝔽`. -/
theorem smul_heisenbergN_eq_mul (g : AffineSymplectic n 𝔽) (p : HeisenbergN n 𝔽) :
    g • p = (⟨g.b, g.τ⟩ : HeisenbergN n 𝔽) * ⟨g.S.1 p.z, p.t⟩ := rfl

/-- Permutation of `HeisenbergN n 𝔽` induced by an affine symplectic transformation. -/
def affineSymplecticPerm (g : AffineSymplectic n 𝔽) : Equiv.Perm (HeisenbergN n 𝔽) :=
  MulAction.toPerm g

/-- Forward evaluation of `affineSymplecticPerm`. -/
@[simp] theorem affineSymplecticPerm_apply (g : AffineSymplectic n 𝔽) (p : HeisenbergN n 𝔽) :
    affineSymplecticPerm g p = g • p := by rfl

/-- Inverse evaluation of `affineSymplecticPerm`. -/
@[simp] theorem affineSymplecticPerm_symm_apply (g : AffineSymplectic n 𝔽) (p : HeisenbergN n 𝔽) :
    (affineSymplecticPerm g).symm p = g⁻¹ • p := by rfl

/-- Reindexing a full sum over `HeisenbergN n 𝔽` by an inverse affine symplectic map. -/
theorem sum_univ_inv_smul [Fintype 𝔽] {M : Type*} [AddCommMonoid M]
    (g : AffineSymplectic n 𝔽) (f : HeisenbergN n 𝔽 → M) :
    (∑ p : HeisenbergN n 𝔽, f (g⁻¹ • p)) = ∑ p : HeisenbergN n 𝔽, f p :=
  Equiv.sum_comp (affineSymplecticPerm g).symm f

end AffineSymplecticCommRing

/-! ### Pointwise image of finite sets under group actions -/

/-- Image $\{g \cdot x : x \in E\}$ of a finite set under a scalar action. -/
noncomputable def smulFinset {α β : Type*} [SMul α β] (g : α) (E : Finset β) : Finset β := by
  classical exact E.image (g • ·)

/-- Existential membership characterization for `smulFinset g E`. -/
theorem mem_smulFinset_iff_exists {α β : Type*} [SMul α β] {g : α} {E : Finset β} {x : β} :
    x ∈ smulFinset g E ↔ ∃ y ∈ E, g • y = x := by
  classical simp [smulFinset]

/-- Group-action membership criterion $x \in g \cdot E \iff g^{-1} \cdot x \in E$. -/
@[simp] theorem mem_smulFinset_iff {α β : Type*} [Group α] [MulAction α β] {g : α} {E : Finset β}
    {x : β} : x ∈ smulFinset g E ↔ g⁻¹ • x ∈ E := by
  rw [mem_smulFinset_iff_exists]
  exact ⟨fun ⟨y, hy, hgy⟩ ↦ by rwa [← hgy, inv_smul_smul],
    fun hx ↦ ⟨g⁻¹ • x, hx, smul_inv_smul g x⟩⟩

/-- Identity action on `smulFinset`. -/
@[simp] theorem one_smulFinset {α β : Type*} [Group α] [MulAction α β] (E : Finset β) :
    smulFinset (1 : α) E = E := by
  ext x; simp

/-- Multiplicative associativity $(g g') \cdot E = g \cdot (g' \cdot E)$ on `smulFinset`. -/
theorem mul_smulFinset {α β : Type*} [Group α] [MulAction α β] (g g' : α) (E : Finset β) :
    smulFinset (g * g') E = smulFinset g (smulFinset g' E) := by
  ext x; simp [mul_inv_rev, mul_smul]

/-- Every group element preserves the cardinality of finite sets under `smulFinset`. -/
@[simp] theorem card_smulFinset {α β : Type*} [Group α] [MulAction α β] (g : α) (E : Finset β) :
    (smulFinset g E).card = E.card := by
  classical
  unfold smulFinset
  exact Finset.card_image_of_injective E (MulAction.injective g)

/-- Change of variables for sums over `smulFinset g E`. -/
theorem sum_smulFinset {α β M : Type*} [Group α] [MulAction α β] [AddCommMonoid M]
    (g : α) (E : Finset β) (f : β → M) :
    ∑ x ∈ smulFinset g E, f x = ∑ y ∈ E, f (g • y) := by
  classical
  unfold smulFinset
  exact Finset.sum_image fun _ _ _ _ h ↦ MulAction.injective g h

/-- Characteristic function identity $\mathbf{1}_{g(E)}(x) = \mathbf{1}_E(g^{-1} x)$. -/
theorem charFun_smulFinset {α β : Type*} [Group α] [MulAction α β] (g : α) (E : Finset β)
    (x : β) : charFun (smulFinset g E) x = charFun E (g⁻¹ • x) := by
  by_cases hx : g⁻¹ • x ∈ E
  · rw [charFun_of_mem (mem_smulFinset_iff.mpr hx), charFun_of_mem hx]
  · rw [charFun_of_notMem (mt mem_smulFinset_iff.mp hx), charFun_of_notMem hx]

/-! ### Action on refined directions, horizontal lines, and maximal operator covariance -/

section DirectionActionField
variable {n : ℕ} {𝔽 : Type*} [Field 𝔽]

/-- Linear automorphism $(w, c) \mapsto (S w, c + \sigma(b, S w))$ of $V \times \mathbb{F}$
underlying the projective action of `AffineSymplectic n 𝔽` on refined directions. -/
def affineDirectionEquiv (g : AffineSymplectic n 𝔽) :
    (HorizontalSpace n 𝔽 × 𝔽) ≃ₗ[𝔽] (HorizontalSpace n 𝔽 × 𝔽) where
  toFun wc := (g.S.1 wc.1, wc.2 + symplecticForm n 𝔽 g.b (g.S.1 wc.1))
  map_add' wc₁ wc₂ := by
    ext1
    · exact map_add g.S.1 wc₁.1 wc₂.1
    · simp only [Prod.snd_add, Prod.fst_add, map_add]
      ring
  map_smul' c wc := by
    ext1
    · exact map_smul g.S.1 c wc.1
    · simp only [Prod.smul_snd, Prod.smul_fst, map_smul, RingHom.id_apply, smul_eq_mul]
      ring
  invFun wc := (g.S⁻¹.1 wc.1, wc.2 - symplecticForm n 𝔽 g.b wc.1)
  left_inv wc := by
    ext1
    · exact g.S.1.symm_apply_apply wc.1
    · simp
  right_inv wc := by
    ext1
    · exact g.S.1.apply_symm_apply wc.1
    · dsimp only
      rw [Subgroup.coe_inv, LinearEquiv.coe_inv, g.S.1.apply_symm_apply, sub_add_cancel]

/-- Evaluation formula for `affineDirectionEquiv`. -/
@[simp] theorem affineDirectionEquiv_apply (g : AffineSymplectic n 𝔽)
    (wc : HorizontalSpace n 𝔽 × 𝔽) :
    affineDirectionEquiv g wc = (g.S.1 wc.1, wc.2 + symplecticForm n 𝔽 g.b (g.S.1 wc.1)) := by rfl

private theorem directionProjectiveMap_rep_fst_ne_zero (g : AffineSymplectic n 𝔽)
    (ϑ : RefinedDirection n 𝔽) :
    (Projectivization.map (affineDirectionEquiv g).toLinearMap
      (affineDirectionEquiv g).injective ϑ.1).rep.1 ≠ 0 := by
  have hmk : Projectivization.map (affineDirectionEquiv g).toLinearMap
      (affineDirectionEquiv g).injective ϑ.1 =
      Projectivization.mk 𝔽 (affineDirectionEquiv g ϑ.1.rep)
        ((map_zero (affineDirectionEquiv g).toLinearMap) ▸
          (affineDirectionEquiv g).injective.ne ϑ.1.rep_ne_zero) := by
    conv_lhs => rw [← Projectivization.mk_rep ϑ.1]
    rfl
  rw [hmk]
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep 𝔽 (affineDirectionEquiv g ϑ.1.rep)
    ((map_zero (affineDirectionEquiv g).toLinearMap) ▸
      (affineDirectionEquiv g).injective.ne ϑ.1.rep_ne_zero)
  have hfst : (a : 𝔽) • g.S.1 ϑ.1.rep.1 =
      (Projectivization.mk 𝔽 (affineDirectionEquiv g ϑ.1.rep) _).rep.1 := congrArg Prod.fst ha
  rw [← hfst]
  exact smul_ne_zero a.ne_zero ((LinearEquiv.map_ne_zero_iff g.S.1).mpr ϑ.2)

/-- Induced action $g_{b, \tau, S} \cdot [w : c] = [S w : c + \sigma(b, S w)]$ of
`AffineSymplectic n 𝔽` on `RefinedDirection n 𝔽`. -/
noncomputable instance instMulActionAffineSymplecticRefinedDirection :
    MulAction (AffineSymplectic n 𝔽) (RefinedDirection n 𝔽) where
  smul g ϑ :=
    ⟨Projectivization.map (affineDirectionEquiv g).toLinearMap
      (affineDirectionEquiv g).injective ϑ.1,
      by exact directionProjectiveMap_rep_fst_ne_zero g ϑ⟩
  one_smul ϑ := by
    obtain ⟨w, hw, c, rfl⟩ := exists_rep_refinedDirection ϑ
    apply Subtype.ext
    change Projectivization.map (affineDirectionEquiv 1).toLinearMap
      (affineDirectionEquiv 1).injective (mkRefinedDirection hw c).1 = (mkRefinedDirection hw c).1
    rw [coe_mkRefinedDirection, Projectivization.map_mk, Projectivization.mk_eq_mk_iff]
    exact ⟨1, by simp⟩
  mul_smul g g' ϑ := by
    obtain ⟨w, hw, c, rfl⟩ := exists_rep_refinedDirection ϑ
    apply Subtype.ext
    change Projectivization.map (affineDirectionEquiv (g * g')).toLinearMap
      (affineDirectionEquiv (g * g')).injective (mkRefinedDirection hw c).1 =
      Projectivization.map (affineDirectionEquiv g).toLinearMap (affineDirectionEquiv g).injective
        (Projectivization.map (affineDirectionEquiv g').toLinearMap
          (affineDirectionEquiv g').injective (mkRefinedDirection hw c).1)
    rw [coe_mkRefinedDirection, Projectivization.map_mk, Projectivization.map_mk,
      Projectivization.map_mk, Projectivization.mk_eq_mk_iff]
    refine ⟨1, Prod.ext (by simp) ?_⟩
    simp only [one_smul, LinearEquiv.coe_coe, affineDirectionEquiv_apply, mul_b, mul_S,
      Subgroup.coe_mul, mul_apply_eq_comp, map_add, LinearMap.add_apply,
      symplecticForm_symplecticAut]
    ring

/-- Explicit homogeneous-coordinate formula $g \cdot [w : c] = [S w : c + \sigma(b, S w)]$. -/
@[simp] theorem smul_mkRefinedDirection (g : AffineSymplectic n 𝔽) {w : HorizontalSpace n 𝔽}
    (hw : w ≠ 0) (c : 𝔽) :
    g • mkRefinedDirection hw c =
      mkRefinedDirection ((LinearEquiv.map_ne_zero_iff g.S.1).mpr hw)
        (c + symplecticForm n 𝔽 g.b (g.S.1 w)) := by
  apply Subtype.ext
  change Projectivization.map (affineDirectionEquiv g).toLinearMap
    (affineDirectionEquiv g).injective (mkRefinedDirection hw c).1 = _
  rw [coe_mkRefinedDirection, coe_mkRefinedDirection, Projectivization.map_mk]
  rfl

/-- Transitivity of `AffineSymplectic n 𝔽` on `RefinedDirection n 𝔽`. -/
theorem exists_smul_refinedDirection_eq (ϑ ϑ' : RefinedDirection n 𝔽) :
    ∃ g : AffineSymplectic n 𝔽, g • ϑ = ϑ' := by
  obtain ⟨w, hw, c, rfl⟩ := exists_rep_refinedDirection ϑ
  obtain ⟨w', hw', c', rfl⟩ := exists_rep_refinedDirection ϑ'
  obtain ⟨S, hSw⟩ := exists_symplecticAut_apply_eq hw hw'
  obtain ⟨b, hb⟩ := exists_symplecticForm_eq hw' (c' - c)
  refine ⟨⟨b, 0, S⟩, ?_⟩
  rw [smul_mkRefinedDirection, mkRefinedDirection_eq_iff]
  exact ⟨1, by simpa using hSw.symm, by simp [hSw, hb]⟩

/-- `MulAction.IsPretransitive` instance for `AffineSymplectic n 𝔽` on `RefinedDirection n 𝔽`. -/
instance instIsPretransitiveAffineSymplecticRefinedDirection :
    MulAction.IsPretransitive (AffineSymplectic n 𝔽) (RefinedDirection n 𝔽) :=
  ⟨exists_smul_refinedDirection_eq⟩

end DirectionActionField

section FiniteFieldSymmetry
variable {n : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]

/-- Every affine symplectic transformation maps horizontal lines to horizontal lines according to
$g(L_{p, w}) = L_{g(p), S w}$. -/
theorem smulFinset_horizontalLinePts (g : AffineSymplectic n 𝔽) (p : HeisenbergN n 𝔽)
    (w : HorizontalSpace n 𝔽) :
    smulFinset g (horizontalLinePts p w) = horizontalLinePts (g • p) (g.S.1 w) := by
  have hpt : ∀ s : 𝔽,
      g • (⟨p.z + s • w, p.t + s * symplecticForm n 𝔽 p.z w⟩ : HeisenbergN n 𝔽) =
        ⟨(g • p).z + s • g.S.1 w,
          (g • p).t + s * symplecticForm n 𝔽 (g • p).z (g.S.1 w)⟩ := fun s ↦ by
    apply HeisenbergN.ext
    · simp [map_add, map_smul, add_assoc]
    · simp only [smul_heisenbergN_t, smul_heisenbergN_z, map_add, map_smul, LinearMap.add_apply,
        smul_eq_mul, symplecticForm_symplecticAut]
      ring
  ext q
  rw [mem_smulFinset_iff_exists, mem_horizontalLinePts_iff]
  constructor
  · rintro ⟨r, hr, rfl⟩
    rcases mem_horizontalLinePts_iff.mp hr with ⟨s, rfl⟩
    exact ⟨s, hpt s⟩
  · rintro ⟨s, rfl⟩
    exact ⟨⟨p.z + s • w, p.t + s * symplecticForm n 𝔽 p.z w⟩,
      mem_horizontalLinePts_iff.mpr ⟨s, rfl⟩, hpt s⟩

private theorem smulFinset_mem_horizontalLines (g : AffineSymplectic n 𝔽)
    {L : Finset (HeisenbergN n 𝔽)} (hL : L ∈ horizontalLines n 𝔽) :
    smulFinset g L ∈ horizontalLines n 𝔽 := by
  obtain ⟨p, w, hw, rfl⟩ := mem_horizontalLines_iff.mp hL
  exact mem_horizontalLines_iff.mpr
    ⟨g • p, g.S.1 w, (LinearEquiv.map_ne_zero_iff g.S.1).mpr hw,
      smulFinset_horizontalLinePts g p w⟩

/-- Induced action of `AffineSymplectic n 𝔽` on `HorizontalLine n 𝔽`. -/
noncomputable instance instMulActionAffineSymplecticHorizontalLine :
    MulAction (AffineSymplectic n 𝔽) (HorizontalLine n 𝔽) where
  smul g L := ⟨smulFinset g L.1, by exact smulFinset_mem_horizontalLines g L.2⟩
  one_smul L := Subtype.ext (one_smulFinset L.1)
  mul_smul g g' L := Subtype.ext (mul_smulFinset g g' L.1)

/-- Point-set coercion of `g • L` for a horizontal line `L`. -/
@[simp] theorem coe_smul_horizontalLine (g : AffineSymplectic n 𝔽) (L : HorizontalLine n 𝔽) :
    (g • L).1 = smulFinset g L.1 := rfl

/-- Action of `AffineSymplectic n 𝔽` on `mkHorizontalLine p hw`. -/
@[simp] theorem smul_mkHorizontalLine (g : AffineSymplectic n 𝔽) (p : HeisenbergN n 𝔽)
    {w : HorizontalSpace n 𝔽} (hw : w ≠ 0) :
    g • mkHorizontalLine p hw =
      mkHorizontalLine (g • p) ((LinearEquiv.map_ne_zero_iff g.S.1).mpr hw) := by
  apply Subtype.ext
  rw [coe_smul_horizontalLine, coe_mkHorizontalLine, coe_mkHorizontalLine]
  exact smulFinset_horizontalLinePts g p w

/-- Equivariance $\mathrm{Dir}(g(L)) = g \cdot \mathrm{Dir}(L)$ of `refinedDir`. -/
@[simp] theorem refinedDir_smul (g : AffineSymplectic n 𝔽) (L : HorizontalLine n 𝔽) :
    refinedDir (g • L) = g • refinedDir L := by
  obtain ⟨p, w, hw, rfl⟩ := exists_rep_horizontalLine L
  rw [smul_mkHorizontalLine, refinedDir_mkHorizontalLine, refinedDir_mkHorizontalLine,
    smul_mkRefinedDirection]
  refine congrArg (mkRefinedDirection ((LinearEquiv.map_ne_zero_iff g.S.1).mpr hw)) ?_
  simp only [smul_heisenbergN_z, map_add, LinearMap.add_apply, symplecticForm_symplecticAut,
    add_comm]

/-- Equivariance of direction fibers `linesInDirection` under `AffineSymplectic n 𝔽`. -/
theorem linesInDirection_smul (g : AffineSymplectic n 𝔽) (ϑ : RefinedDirection n 𝔽) :
    linesInDirection (g • ϑ) = smulFinset g (linesInDirection ϑ) := by
  ext L
  rw [mem_linesInDirection, mem_smulFinset_iff, mem_linesInDirection, refinedDir_smul]
  exact ⟨fun h ↦ by rw [h, inv_smul_smul], fun h ↦ by rw [← h, smul_inv_smul]⟩

private theorem refinedMaximalOp_comp_inv_smul_le (g : AffineSymplectic n 𝔽)
    (F : HeisenbergN n 𝔽 → ℂ) (ϑ : RefinedDirection n 𝔽) :
    refinedMaximalOp (fun p ↦ F (g⁻¹ • p)) (g • ϑ) ≤ refinedMaximalOp F ϑ := by
  refine refinedMaximalOp_le_iff.mpr fun L' hL' ↦ ?_
  have hdir : refinedDir (g⁻¹ • L') = ϑ := by
    rw [refinedDir_smul, hL', inv_smul_smul]
  have hL'eq : L'.1 = smulFinset g (g⁻¹ • L').1 := by
    rw [← coe_smul_horizontalLine, smul_inv_smul]
  rw [hL'eq, sum_smulFinset]
  simp only [inv_smul_smul]
  exact sum_le_refinedMaximalOp F hdir

/-- Covariance $\mathcal{M}^{\mathrm{rd}}(F \circ g^{-1})(g \cdot \vartheta) =
\mathcal{M}^{\mathrm{rd}} F(\vartheta)$ of the refined-direction maximal operator. -/
theorem refinedMaximalOp_comp_inv_smul (g : AffineSymplectic n 𝔽) (F : HeisenbergN n 𝔽 → ℂ)
    (ϑ : RefinedDirection n 𝔽) :
    refinedMaximalOp (fun p ↦ F (g⁻¹ • p)) (g • ϑ) = refinedMaximalOp F ϑ := by
  apply le_antisymm (refinedMaximalOp_comp_inv_smul_le g F ϑ)
  have hrev := refinedMaximalOp_comp_inv_smul_le g⁻¹ (fun p ↦ F (g⁻¹ • p)) (g • ϑ)
  simpa [inv_smul_smul] using hrev

/-- Covariance $\mathcal{M}^{\mathrm{rd}} \mathbf{1}_{g(E)}(g \cdot \vartheta) =
\mathcal{M}^{\mathrm{rd}} \mathbf{1}_E(\vartheta)$ for characteristic functions. -/
theorem refinedMaximalOp_charFun_smulFinset (g : AffineSymplectic n 𝔽)
    (E : Finset (HeisenbergN n 𝔽)) (ϑ : RefinedDirection n 𝔽) :
    refinedMaximalOp (charFun (smulFinset g E)) (g • ϑ) = refinedMaximalOp (charFun E) ϑ := by
  have hfun : charFun (smulFinset g E) = fun p ↦ charFun E (g⁻¹ • p) :=
    funext (charFun_smulFinset g E)
  rw [hfun, refinedMaximalOp_comp_inv_smul]

/-- Equivariance $\Omega_\lambda(g(E)) = g \cdot \Omega_\lambda(E)$ of $\lambda$-rich refined
direction sets. -/
theorem richDirections_smulFinset (g : AffineSymplectic n 𝔽) (E : Finset (HeisenbergN n 𝔽))
    (lam : ℝ) : richDirections (smulFinset g E) lam = smulFinset g (richDirections E lam) := by
  ext ϑ
  have hEq := refinedMaximalOp_charFun_smulFinset g E (g⁻¹ • ϑ)
  rw [smul_inv_smul] at hEq
  rw [mem_richDirections_iff, mem_smulFinset_iff, mem_richDirections_iff, hEq]

/-! ### Probabilistic covering of the affine chart by affine symplectic translates -/

private theorem card_inv_smul_fiber_eq (ϑ₀ y₁ y₂ : RefinedDirection n 𝔽) :
    (Finset.univ.filter fun g : AffineSymplectic n 𝔽 ↦ g⁻¹ • ϑ₀ = y₁).card =
      (Finset.univ.filter fun g : AffineSymplectic n 𝔽 ↦ g⁻¹ • ϑ₀ = y₂).card := by
  obtain ⟨h, hh⟩ := exists_smul_refinedDirection_eq y₁ y₂
  refine Finset.card_bij (fun g _ ↦ g * h⁻¹) (fun g hg ↦ ?_) (fun g₁ _ g₂ _ heq ↦ ?_)
    (fun g' hg' ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg ⊢
    rw [mul_inv_rev, inv_inv, mul_smul, hg, hh]
  · exact mul_right_cancel heq
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg' ⊢
    refine ⟨g' * h, ?_, by simp⟩
    rw [mul_inv_rev, mul_smul, hg', ← hh, inv_smul_smul]

/-- Uniform fiber identity $|\{g \in \mathcal{G}_n : g^{-1} \cdot \vartheta_0 \in \Omega\}|
\cdot |\mathcal{D}_n| = |\Omega| \cdot |\mathcal{G}_n|$. -/
theorem card_filter_inv_smul_mem_mul_card (ϑ₀ : RefinedDirection n 𝔽)
    (Ω : Finset (RefinedDirection n 𝔽)) :
    (Finset.univ.filter fun g : AffineSymplectic n 𝔽 ↦ g⁻¹ • ϑ₀ ∈ Ω).card *
      Fintype.card (RefinedDirection n 𝔽) =
    Ω.card * Fintype.card (AffineSymplectic n 𝔽) := by
  let fiber : RefinedDirection n 𝔽 → Finset (AffineSymplectic n 𝔽) :=
    fun y ↦ Finset.univ.filter fun g ↦ g⁻¹ • ϑ₀ = y
  have hconst : ∀ y : RefinedDirection n 𝔽, (fiber y).card = (fiber ϑ₀).card :=
    fun y ↦ card_inv_smul_fiber_eq ϑ₀ y ϑ₀
  have huniv : Fintype.card (AffineSymplectic n 𝔽) =
      Fintype.card (RefinedDirection n 𝔽) * (fiber ϑ₀).card := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := fun g : AffineSymplectic n 𝔽 ↦ g⁻¹ • ϑ₀)
      (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ] at hpart
    calc
      Fintype.card (AffineSymplectic n 𝔽)
        = ∑ y : RefinedDirection n 𝔽, (fiber y).card := hpart
      _ = ∑ _y : RefinedDirection n 𝔽, (fiber ϑ₀).card :=
          Finset.sum_congr rfl fun y _ ↦ hconst y
      _ = Fintype.card (RefinedDirection n 𝔽) * (fiber ϑ₀).card := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  have hΩcard : (Finset.univ.filter fun g : AffineSymplectic n 𝔽 ↦ g⁻¹ • ϑ₀ ∈ Ω).card =
      Ω.card * (fiber ϑ₀).card := by
    have hpart := Finset.card_eq_sum_card_fiberwise
      (f := fun g : AffineSymplectic n 𝔽 ↦ g⁻¹ • ϑ₀)
      (s := Finset.univ.filter fun g : AffineSymplectic n 𝔽 ↦ g⁻¹ • ϑ₀ ∈ Ω) (t := Ω)
      (fun _ hg ↦ (Finset.mem_filter.mp hg).2)
    have hfib : ∀ y ∈ Ω,
        ((Finset.univ.filter fun g : AffineSymplectic n 𝔽 ↦ g⁻¹ • ϑ₀ ∈ Ω).filter
          fun g ↦ g⁻¹ • ϑ₀ = y) = fiber y := fun y hy ↦ by
      ext g
      simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hgy; exact hgy ▸ hy
    calc
      (Finset.univ.filter fun g : AffineSymplectic n 𝔽 ↦ g⁻¹ • ϑ₀ ∈ Ω).card
        = ∑ y ∈ Ω, (fiber y).card :=
          hpart.trans (Finset.sum_congr rfl fun y hy ↦ congrArg Finset.card (hfib y hy))
      _ = ∑ _y ∈ Ω, (fiber ϑ₀).card := Finset.sum_congr rfl fun y _ ↦ hconst y
      _ = Ω.card * (fiber ϑ₀).card := by rw [Finset.sum_const, smul_eq_mul]
  rw [hΩcard, huniv]
  ring

private theorem card_filter_notMem_smulFinset_mul_card (ϑ₀ : RefinedDirection n 𝔽)
    (Ω : Finset (RefinedDirection n 𝔽)) :
    (Finset.univ.filter fun g : AffineSymplectic n 𝔽 ↦ ϑ₀ ∉ smulFinset g Ω).card *
      Fintype.card (RefinedDirection n 𝔽) =
    (Fintype.card (RefinedDirection n 𝔽) - Ω.card) * Fintype.card (AffineSymplectic n 𝔽) := by
  set D := Fintype.card (RefinedDirection n 𝔽)
  set Gcard := Fintype.card (AffineSymplectic n 𝔽)
  have hgood : (Finset.univ.filter fun g : AffineSymplectic n 𝔽 ↦ ϑ₀ ∈ smulFinset g Ω).card * D =
      Ω.card * Gcard := by
    simpa only [mem_smulFinset_iff] using card_filter_inv_smul_mem_mul_card ϑ₀ Ω
  have hsum : (Finset.univ.filter fun g : AffineSymplectic n 𝔽 ↦ ϑ₀ ∈ smulFinset g Ω).card +
      (Finset.univ.filter fun g : AffineSymplectic n 𝔽 ↦ ϑ₀ ∉ smulFinset g Ω).card = Gcard := by
    simpa only [Finset.card_univ] using Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (AffineSymplectic n 𝔽))) (fun g ↦ ϑ₀ ∈ smulFinset g Ω)
  have hle : Ω.card ≤ D := Finset.card_le_univ Ω
  apply Nat.add_left_cancel (n := Ω.card * Gcard)
  calc
    Ω.card * Gcard +
        (Finset.univ.filter fun g : AffineSymplectic n 𝔽 ↦ ϑ₀ ∉ smulFinset g Ω).card * D
      = ((Finset.univ.filter fun g : AffineSymplectic n 𝔽 ↦ ϑ₀ ∈ smulFinset g Ω).card +
          (Finset.univ.filter fun g : AffineSymplectic n 𝔽 ↦ ϑ₀ ∉ smulFinset g Ω).card) * D := by
        rw [add_mul, hgood]
    _ = D * Gcard := by rw [hsum, mul_comm]
    _ = Ω.card * Gcard + (D - Ω.card) * Gcard := by
        rw [← add_mul, Nat.add_sub_of_le hle]

private theorem exp_neg_two_le_quarter : Real.exp (-2) ≤ 1 / 4 := by
  have he : (5 / 2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he2 : (4 : ℝ) ≤ Real.exp 2 := by
    have hsq : (25 / 4 : ℝ) ≤ Real.exp 1 ^ 2 := by nlinarith
    have hexp2 : Real.exp 1 ^ 2 = Real.exp 2 := by
      rw [← Real.exp_nat_mul]; norm_num
    linarith
  rw [Real.exp_neg]
  have hpos : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
  rw [inv_eq_one_div, div_le_div_iff₀ hpos (by positivity)]
  linarith

/-- Any nonempty subset $\Omega \subset \mathcal{D}_n$ ($n \ge 2$) admits $1 \le J \le
6 |\mathbb{F}|^{2n} / |\Omega|$ affine symplectic translates whose union covers at least
$\frac{1}{2} |\mathbb{F}|^{2n}$ elements of the affine direction chart
$\mathcal{D}_n^{\mathrm{aff}}$. -/
theorem exists_affineSymplectic_covering (hn : 2 ≤ n) {Ω : Finset (RefinedDirection n 𝔽)}
    (hΩ : Ω.Nonempty) :
    ∃ (J : ℕ) (g : Fin J → AffineSymplectic n 𝔽),
      1 ≤ J ∧
      (J : ℝ) ≤ 6 * (Fintype.card 𝔽 : ℝ) ^ (2 * n) / (Ω.card : ℝ) ∧
      ((Fintype.card 𝔽 : ℝ) ^ (2 * n)) / 2 ≤
        (((affineChartDirections n 𝔽).filter fun ϑ ↦
          ∃ j : Fin J, ϑ ∈ smulFinset (g j) Ω).card : ℝ) := by
  set q : ℕ := Fintype.card 𝔽
  set D : ℕ := Fintype.card (RefinedDirection n 𝔽)
  set Gcard : ℕ := Fintype.card (AffineSymplectic n 𝔽)
  have hn1 : 1 ≤ n := le_trans (by decide : 1 ≤ 2) hn
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have h4_le_q2n : 4 ≤ q ^ (2 * n) := calc
    4 ≤ 2 ^ (2 * 2) := by decide
    _ ≤ 2 ^ (2 * n) := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.mul_le_mul_left 2 hn)
    _ ≤ q ^ (2 * n) := Nat.pow_le_pow_left hq2 (2 * n)
  have hD_ge : q ^ (2 * n) ≤ D := pow_le_card_refinedDirection hn1
  have hD_lt : D < 2 * q ^ (2 * n) := card_refinedDirection_lt_two_mul hn1
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) (h4_le_q2n.trans hD_ge)
  have hD_pos_real : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD_pos
  have hΩ_pos : 0 < Ω.card := Finset.card_pos.mpr hΩ
  have hΩ_pos_real : (0 : ℝ) < (Ω.card : ℝ) := Nat.cast_pos.mpr hΩ_pos
  have hΩ_le_D : Ω.card ≤ D := Finset.card_le_univ Ω
  have hΩ_le_D_real : (Ω.card : ℝ) ≤ (D : ℝ) := Nat.cast_le.mpr hΩ_le_D
  let J : ℕ := ⌈2 * (D : ℝ) / (Ω.card : ℝ)⌉₊
  have hJ_pos : 1 ≤ J := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
  have hJ_upper : (J : ℝ) ≤ 6 * (q : ℝ) ^ (2 * n) / (Ω.card : ℝ) := by
    have hceil : (J : ℝ) ≤ 2 * (D : ℝ) / (Ω.card : ℝ) + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hone : (1 : ℝ) ≤ (D : ℝ) / (Ω.card : ℝ) := (one_le_div hΩ_pos_real).mpr hΩ_le_D_real
    have hD_le_real : (D : ℝ) ≤ 2 * (q : ℝ) ^ (2 * n) := by exact_mod_cast hD_lt.le
    have hadd : 2 * (D : ℝ) / (Ω.card : ℝ) + (D : ℝ) / (Ω.card : ℝ) =
        3 * (D : ℝ) / (Ω.card : ℝ) := by ring
    calc
      (J : ℝ) ≤ 3 * (D : ℝ) / (Ω.card : ℝ) := by linarith
      _ ≤ 3 * (2 * (q : ℝ) ^ (2 * n)) / (Ω.card : ℝ) :=
        div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left hD_le_real (by positivity)) hΩ_pos_real.le
      _ = 6 * (q : ℝ) ^ (2 * n) / (Ω.card : ℝ) := by ring
  let badSingle : RefinedDirection n 𝔽 → Finset (AffineSymplectic n 𝔽) :=
    fun ϑ₀ ↦ Finset.univ.filter fun g₀ ↦ ϑ₀ ∉ smulFinset g₀ Ω
  let badTuple : RefinedDirection n 𝔽 → Finset (Fin J → AffineSymplectic n 𝔽) :=
    fun ϑ₀ ↦ Finset.univ.filter fun g ↦ ∀ j : Fin J, ϑ₀ ∉ smulFinset (g j) Ω
  have hbadTuple_card : ∀ ϑ₀ : RefinedDirection n 𝔽,
      (badTuple ϑ₀).card = (badSingle ϑ₀).card ^ J := fun ϑ₀ ↦ by
    have hpi : badTuple ϑ₀ = Fintype.piFinset (fun _ : Fin J ↦ badSingle ϑ₀) := by
      ext g
      simp [badTuple, badSingle, Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hbadTuple_bound : ∀ ϑ₀ : RefinedDirection n 𝔽,
      ((badTuple ϑ₀).card : ℝ) ≤
        Real.exp (-2) * (Fintype.card (Fin J → AffineSymplectic n 𝔽) : ℝ) := fun ϑ₀ ↦ by
    set r : ℝ := (Ω.card : ℝ) / (D : ℝ)
    have hr_nonneg : 0 ≤ r := div_nonneg hΩ_pos_real.le hD_pos_real.le
    have hmul_nat : (badSingle ϑ₀).card * D = (D - Ω.card) * Gcard :=
      card_filter_notMem_smulFinset_mul_card ϑ₀ Ω
    have hmul_real : ((badSingle ϑ₀).card : ℝ) * (D : ℝ) =
        ((D : ℝ) - (Ω.card : ℝ)) * (Gcard : ℝ) := by
      have hcast : (((badSingle ϑ₀).card * D : ℕ) : ℝ) = (((D - Ω.card) * Gcard : ℕ) : ℝ) :=
        congrArg Nat.cast hmul_nat
      simpa only [Nat.cast_mul, Nat.cast_sub hΩ_le_D] using hcast
    have hsingle_eq : ((badSingle ϑ₀).card : ℝ) = (1 - r) * (Gcard : ℝ) := by
      apply mul_right_cancel₀ hD_pos_real.ne'
      rw [hmul_real]
      dsimp only [r]
      field_simp [hD_pos_real.ne']
    have h1sub_nonneg : 0 ≤ 1 - r :=
      sub_nonneg.mpr (div_le_one_of_le₀ hΩ_le_D_real hD_pos_real.le)
    have hexp_step : 1 - r ≤ Real.exp (-r) := by
      have h := Real.add_one_le_exp (-r)
      linarith
    have hJ_ge : 2 * (D : ℝ) / (Ω.card : ℝ) ≤ (J : ℝ) := Nat.le_ceil _
    have hexp_arg : (J : ℝ) * (-r) ≤ -2 := by
      have hprod : 2 ≤ (J : ℝ) * r := by
        have hmul := mul_le_mul_of_nonneg_right hJ_ge hr_nonneg
        have hsimp : (2 * (D : ℝ) / (Ω.card : ℝ)) * r = 2 := by
          dsimp only [r]
          field_simp [hΩ_pos_real.ne', hD_pos_real.ne']
        linarith
      linarith
    have hpow_le : (1 - r) ^ J ≤ Real.exp (-2) := calc
      (1 - r) ^ J
        ≤ Real.exp (-r) ^ J := pow_le_pow_left₀ h1sub_nonneg hexp_step J
      _ = Real.exp ((J : ℝ) * (-r)) := (Real.exp_nat_mul (-r) J).symm
      _ ≤ Real.exp (-2) := Real.exp_le_exp.mpr hexp_arg
    have hcard_pi : (Fintype.card (Fin J → AffineSymplectic n 𝔽) : ℝ) = (Gcard : ℝ) ^ J := by
      rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
    rw [hbadTuple_card ϑ₀, Nat.cast_pow, hsingle_eq, mul_pow, hcard_pi]
    exact mul_le_mul_of_nonneg_right hpow_le (by positivity)
  set A := affineChartDirections n 𝔽
  let uncovered : (Fin J → AffineSymplectic n 𝔽) → Finset (RefinedDirection n 𝔽) :=
    fun g ↦ A.filter fun ϑ ↦ ¬∃ j : Fin J, ϑ ∈ smulFinset (g j) Ω
  have hsum_eq : (∑ g : Fin J → AffineSymplectic n 𝔽, (uncovered g).card) =
      ∑ ϑ ∈ A, (badTuple ϑ).card := by
    simp only [uncovered, badTuple, Finset.card_filter, not_exists]
    exact Finset.sum_comm
  have hsum_real : (∑ g : Fin J → AffineSymplectic n 𝔽, ((uncovered g).card : ℝ)) ≤
      (Fintype.card (Fin J → AffineSymplectic n 𝔽) : ℝ) * (Real.exp (-2) * (A.card : ℝ)) := by
    have hcast : (∑ g : Fin J → AffineSymplectic n 𝔽, ((uncovered g).card : ℝ)) =
        ∑ ϑ ∈ A, ((badTuple ϑ).card : ℝ) := by exact_mod_cast hsum_eq
    rw [hcast]
    calc
      ∑ ϑ ∈ A, ((badTuple ϑ).card : ℝ)
        ≤ ∑ _ϑ ∈ A, Real.exp (-2) * (Fintype.card (Fin J → AffineSymplectic n 𝔽) : ℝ) :=
          Finset.sum_le_sum fun ϑ _ ↦ hbadTuple_bound ϑ
      _ = (A.card : ℝ) * (Real.exp (-2) * (Fintype.card (Fin J → AffineSymplectic n 𝔽) : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Fintype.card (Fin J → AffineSymplectic n 𝔽) : ℝ) *
            (Real.exp (-2) * (A.card : ℝ)) := by ring
  obtain ⟨g, hg⟩ : ∃ g : Fin J → AffineSymplectic n 𝔽,
      ((uncovered g).card : ℝ) ≤ Real.exp (-2) * (A.card : ℝ) := by
    by_contra! hall
    have hlt : ∑ _g : Fin J → AffineSymplectic n 𝔽, Real.exp (-2) * (A.card : ℝ) <
        ∑ g : Fin J → AffineSymplectic n 𝔽, ((uncovered g).card : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun g _ ↦ hall g
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
    linarith
  refine ⟨J, g, hJ_pos, hJ_upper, ?_⟩
  set covered := A.filter fun ϑ ↦ ∃ j : Fin J, ϑ ∈ smulFinset (g j) Ω
  have hpart : covered.card + (uncovered g).card = A.card :=
    Finset.card_filter_add_card_filter_not (s := A)
      (fun ϑ ↦ ∃ j : Fin J, ϑ ∈ smulFinset (g j) Ω)
  have hpart_real : (covered.card : ℝ) = (A.card : ℝ) - ((uncovered g).card : ℝ) := by
    have hcast : ((covered.card + (uncovered g).card : ℕ) : ℝ) = (A.card : ℝ) :=
      congrArg Nat.cast hpart
    rw [Nat.cast_add] at hcast
    linarith
  have hAcard_real : (A.card : ℝ) = (q : ℝ) ^ (2 * n) - 1 := by
    have hA : A.card = q ^ (2 * n) - 1 := card_affineChartDirections
    have h1_le : 1 ≤ q ^ (2 * n) := le_trans (by decide : 1 ≤ 4) h4_le_q2n
    rw [hA, Nat.cast_sub h1_le, Nat.cast_pow, Nat.cast_one]
  have h4_real : (4 : ℝ) ≤ (q : ℝ) ^ (2 * n) := by exact_mod_cast h4_le_q2n
  have hexp_bound : 3 / 4 ≤ 1 - Real.exp (-2) := by linarith [exp_neg_two_le_quarter]
  have hA_nonneg : 0 ≤ (A.card : ℝ) := Nat.cast_nonneg _
  calc
    (q : ℝ) ^ (2 * n) / 2
      ≤ (3 / 4 : ℝ) * ((q : ℝ) ^ (2 * n) - 1) := by linarith
    _ = (3 / 4 : ℝ) * (A.card : ℝ) := by rw [hAcard_real]
    _ ≤ (1 - Real.exp (-2)) * (A.card : ℝ) := mul_le_mul_of_nonneg_right hexp_bound hA_nonneg
    _ = (A.card : ℝ) - Real.exp (-2) * (A.card : ℝ) := by ring
    _ ≤ (A.card : ℝ) - ((uncovered g).card : ℝ) := sub_le_sub_left hg _
    _ = (covered.card : ℝ) := hpart_real.symm

end FiniteFieldSymmetry

end Papers.arxiv_2608_14059
