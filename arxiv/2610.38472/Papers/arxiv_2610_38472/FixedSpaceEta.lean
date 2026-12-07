module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jiaqi Liao, "EKR Results for Cuspidal
Representations of GL_2(q)" ("EKR Results for Some Cuspidal Representations"),
arXiv:2610.38472 (v3), https://arxiv.org/abs/2610.38472. Original paper copyright (c) 2026
Jiaqi Liao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.RepresentationTheory.Character
public import Papers.arxiv_2610_38472.CuspidalCharParams
public import Papers.arxiv_2610_38472.GL2CharacterTable
public import Papers.arxiv_2610_38472.SpectralGraphBounds
public import TauCeti.RepresentationTheory.CharacterTable.GL2.Cuspidal.Irreducible

import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RepresentationTheory.Invariants
import TauCeti.Algebra.Group.Units.Basic
import TauCeti.FieldTheory.Finite.Card
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.NormalForm
import TauCeti.RepresentationTheory.CharacterTable.GL2.Cuspidal.Basic
import TauCeti.RepresentationTheory.FDRep.Basic

/-!
# Fixed-Space Dimensions `η`, Intersecting Families, and Cayley Graphs

This module formalizes agreement subspaces, fixed-point dimensions `η`, `t`-intersecting families,
derangement Cayley graphs, the character-average formula for `η`, and the conjugacy-class
evaluation of `η` from `arXiv:2610.38472v3`:

1. **Agreement, fixed spaces, `η`, and derangement Cayley graphs**:
   `agreeSubspace`, `fixedSubspace`, `eta`, `IsIntersectingFamily`, and `derangementCayley`,
   including invariance under conjugation and representation equivalence, subgroup reduction, and
   equivalence between `t`-intersecting families and independent sets in `derangementCayley`.
2. **Character-average formula and cuspidal `η` evaluation**:
   `eta_eq_orderOf_inv_sum_character` expresses `η(g)` as `(o(g))⁻¹ ∑_{i=1}^{o(g)} χ_ρ(g^i)`,
   and `eta_of_isConj_gl2C1`, `eta_of_isConj_gl2C2`, `eta_of_isConj_gl2C3`,
   `eta_of_isConj_gl2C4`, `eta_of_isConj_gl2C4_nat`, plus specializations to `TauCeti.GL2Cuspidal`,
   compute `η(g)` across all four conjugacy-class families of `GL₂(𝔽_q)`.

## Main declarations

* `Papers.arxiv_2610_38472.agreeSubspace`, `Papers.arxiv_2610_38472.fixedSubspace`,
  `Papers.arxiv_2610_38472.eta`.
* `Papers.arxiv_2610_38472.IsIntersectingFamily`,
  `Papers.arxiv_2610_38472.derangementCayley`.
* `Papers.arxiv_2610_38472.eta_eq_orderOf_inv_sum_character`,
  `Papers.arxiv_2610_38472.ringChar_eq_of_card_eq_pow`.
* `Papers.arxiv_2610_38472.eta_of_isConj_gl2C1`,
  `Papers.arxiv_2610_38472.eta_of_isConj_gl2C2`,
  `Papers.arxiv_2610_38472.eta_of_isConj_gl2C3`,
  `Papers.arxiv_2610_38472.eta_of_isConj_gl2C4`,
  `Papers.arxiv_2610_38472.eta_of_isConj_gl2C4_nat`.

## Source correspondence

Corresponds to `EKR06.tex` (`arXiv:2610.38472v3`):
* Section 1 (line 161): `agreeSubspace`, `fixedSubspace`, `agreeSubspace_eq_fixedSubspace`.
* Section 3 (line 250) and Section 4 (line 398): `eta`, `IsIntersectingFamily`,
  `derangementCayley`, `isIntersectingFamily_iff_isIndepSet`.
* Section 3.1 (`\label{eta}`, lines 253–284): `eta_eq_orderOf_inv_sum_character` and the four
  conjugacy-class evaluations `eta_of_isConj_gl2C1` through `eta_of_isConj_gl2C4_nat`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2610_38472

/-! ### 1. Agreement Subspaces, Fixed Subspaces, and `η` -/

section FixedSpace

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- Agreement subspace `{v : V | ρ g₁ v = ρ g₂ v}` of two elements in a complex representation
`ρ : Representation ℂ G V`. -/
def agreeSubspace (ρ : Representation ℂ G V) (g₁ g₂ : G) : Submodule ℂ V :=
  LinearMap.ker (ρ g₁ - ρ g₂)

/-- Definitional expansion of `agreeSubspace`. -/
theorem agreeSubspace_def (ρ : Representation ℂ G V) (g₁ g₂ : G) :
    agreeSubspace ρ g₁ g₂ = LinearMap.ker (ρ g₁ - ρ g₂) := by
  rw [agreeSubspace]

/-- Membership in `agreeSubspace ρ g₁ g₂` is `ρ g₁ v = ρ g₂ v`. -/
@[simp, grind =]
theorem mem_agreeSubspace_iff {ρ : Representation ℂ G V} {g₁ g₂ : G} {v : V} :
    v ∈ agreeSubspace ρ g₁ g₂ ↔ ρ g₁ v = ρ g₂ v := by
  rw [agreeSubspace_def, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]

/-- Fixed subspace `{v : V | ρ g v = v}` of a group element `g` in a complex representation
`ρ : Representation ℂ G V`. -/
def fixedSubspace (ρ : Representation ℂ G V) (g : G) : Submodule ℂ V :=
  LinearMap.ker (ρ g - LinearMap.id)

/-- Definitional expansion of `fixedSubspace`. -/
theorem fixedSubspace_def (ρ : Representation ℂ G V) (g : G) :
    fixedSubspace ρ g = LinearMap.ker (ρ g - LinearMap.id) := by
  rw [fixedSubspace]

/-- Membership in `fixedSubspace ρ g` is `ρ g v = v`. -/
@[simp, grind =]
theorem mem_fixedSubspace_iff {ρ : Representation ℂ G V} {g : G} {v : V} :
    v ∈ fixedSubspace ρ g ↔ ρ g v = v := by
  rw [fixedSubspace_def, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero]

/-- Agreement subspace of `(g₁, g₂)` equals the fixed subspace of `g₂⁻¹ * g₁`. -/
theorem agreeSubspace_eq_fixedSubspace (ρ : Representation ℂ G V) (g₁ g₂ : G) :
    agreeSubspace ρ g₁ g₂ = fixedSubspace ρ (g₂⁻¹ * g₁) := by
  ext v
  rw [mem_agreeSubspace_iff, mem_fixedSubspace_iff, map_mul, mul_apply_eq_comp]
  constructor
  · intro h
    rw [h, ← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
  · intro h
    have h1 := congrArg (ρ g₂) h
    rwa [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at h1

/-- `fixedSubspace ρ 1` is the whole representation space. -/
@[simp]
theorem fixedSubspace_one (ρ : Representation ℂ G V) :
    fixedSubspace ρ 1 = ⊤ := by
  ext v
  simp

/-- Inversion preserves `fixedSubspace`. -/
@[simp]
theorem fixedSubspace_inv (ρ : Representation ℂ G V) (g : G) :
    fixedSubspace ρ g⁻¹ = fixedSubspace ρ g := by
  ext v
  simp only [mem_fixedSubspace_iff]
  constructor
  · intro h
    have h1 := congrArg (ρ g) h
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self] at h1
    exact h1.symm
  · intro h
    have h1 := congrArg (ρ g⁻¹) h
    rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self] at h1
    exact h1.symm

/-- `fixedSubspace ρ g` equals the invariants of `ρ` restricted to `Subgroup.zpowers g`. -/
theorem fixedSubspace_eq_invariants (ρ : Representation ℂ G V) (g : G) :
    fixedSubspace ρ g = Representation.invariants (ρ.comp (Subgroup.zpowers g).subtype) := by
  ext v
  rw [mem_fixedSubspace_iff]
  have hz : ∀ x : Subgroup.zpowers g,
      x ∈ Subgroup.zpowers (⟨g, Subgroup.mem_zpowers g⟩ : Subgroup.zpowers g) :=
    fun ⟨x, hx⟩ ↦ by
      obtain ⟨k, rfl⟩ := hx
      exact ⟨k, by ext; simp⟩
  rw [Representation.mem_invariants_iff_of_forall_mem_zpowers _ _ hz v]
  rfl

/-- Fixed-space dimension `η(g) := dim_ℂ {v ∈ V | ρ g v = v}`. -/
noncomputable def eta (ρ : Representation ℂ G V) (g : G) : ℕ :=
  Module.finrank ℂ (fixedSubspace ρ g)

/-- Definitional expansion of `eta`. -/
theorem eta_def (ρ : Representation ℂ G V) (g : G) :
    eta ρ g = Module.finrank ℂ (fixedSubspace ρ g) := by
  rw [eta]

/-- At the identity element, `eta ρ 1 = Module.finrank ℂ V`. -/
@[simp]
theorem eta_one (ρ : Representation ℂ G V) : eta ρ 1 = Module.finrank ℂ V := by
  rw [eta_def, fixedSubspace_one, finrank_top]

/-- Inversion preserves `eta`. -/
@[simp]
theorem eta_inv (ρ : Representation ℂ G V) (g : G) : eta ρ g⁻¹ = eta ρ g := by
  rw [eta_def, eta_def, fixedSubspace_inv]

/-- Conjugation preserves `eta`. -/
@[simp]
theorem eta_conj (ρ : Representation ℂ G V) (h g : G) : eta ρ (h * g * h⁻¹) = eta ρ g := by
  let e : fixedSubspace ρ g ≃ₗ[ℂ] fixedSubspace ρ (h * g * h⁻¹) :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨ρ h v, by
        rw [mem_fixedSubspace_iff] at hv ⊢
        calc
          ρ (h * g * h⁻¹) (ρ h v) = (ρ (h * g * h⁻¹) * ρ h) v :=
            (mul_apply_eq_comp _ _ _).symm
          _ = ρ (h * g * h⁻¹ * h) v := by rw [← map_mul]
          _ = ρ (h * g) v := by simp [mul_assoc]
          _ = ρ h (ρ g v) := by rw [map_mul, mul_apply_eq_comp]
          _ = ρ h v := by rw [hv]⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨ρ h⁻¹ w, by
        rw [mem_fixedSubspace_iff] at hw ⊢
        calc
          ρ g (ρ h⁻¹ w) = (ρ g * ρ h⁻¹) w := (mul_apply_eq_comp _ _ _).symm
          _ = ρ (g * h⁻¹) w := by rw [← map_mul]
          _ = ρ (h⁻¹ * (h * g * h⁻¹)) w := by simp [mul_assoc]
          _ = ρ h⁻¹ (ρ (h * g * h⁻¹) w) := by rw [map_mul, mul_apply_eq_comp]
          _ = ρ h⁻¹ w := by rw [hw]⟩
      left_inv := fun ⟨v, _⟩ ↦ by
        ext
        dsimp only
        rw [← mul_apply_eq_comp, ← map_mul, inv_mul_cancel, map_one, one_apply_eq_self]
      right_inv := fun ⟨w, _⟩ ↦ by
        ext
        dsimp only
        rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  rw [eta_def, eta_def]
  exact e.symm.finrank_eq

/-- Conjugate group elements have the same `eta`. -/
theorem eta_eq_of_isConj {ρ : Representation ℂ G V} {g₁ g₂ : G} (h : IsConj g₁ g₂) :
    eta ρ g₁ = eta ρ g₂ := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  exact (eta_conj ρ c g₁).symm

/-- Equivalent complex representations have identical `eta`. -/
theorem eta_eq_of_equiv {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (φ : ρ.Equiv σ) (g : G) :
    eta ρ g = eta σ g := by
  let e : fixedSubspace ρ g ≃ₗ[ℂ] fixedSubspace σ g :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨φ v, by
        rw [mem_fixedSubspace_iff] at hv ⊢
        have hcom := LinearMap.congr_fun (φ.1.2 g) v
        change φ (ρ g v) = σ g (φ v) at hcom
        rw [← hcom, hv]⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨φ.symm w, by
        rw [mem_fixedSubspace_iff] at hw ⊢
        have hcom := LinearMap.congr_fun (φ.symm.1.2 g) w
        change φ.symm (σ g w) = ρ g (φ.symm w) at hcom
        rw [← hcom, hw]⟩
      left_inv := fun ⟨v, _⟩ ↦ by ext; simp
      right_inv := fun ⟨w, _⟩ ↦ by ext; simp
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp }
  rw [eta_def, eta_def]
  exact e.finrank_eq

/-- If `eta ρ g = Module.finrank ℂ V` in a finite-dimensional representation, then `ρ g` acts as
the identity. -/
theorem apply_eq_self_of_eta_eq_finrank [FiniteDimensional ℂ V] {ρ : Representation ℂ G V} {g : G}
    (h : eta ρ g = Module.finrank ℂ V) (v : V) : ρ g v = v := by
  rw [eta_def] at h
  have htop : fixedSubspace ρ g = ⊤ := Submodule.eq_top_of_finrank_eq h
  have hv : v ∈ fixedSubspace ρ g := htop ▸ Submodule.mem_top
  exact mem_fixedSubspace_iff.mp hv

end FixedSpace

/-! ### 2. Intersecting Families and Derangement Cayley Graphs -/

section IntersectingAndCayley

variable {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]

/-- A subset `S ⊆ G` is `t`-intersecting with respect to `ρ : Representation ℂ G V` if for all
`g₁, g₂ ∈ S`, the agreement subspace `{v | ρ g₁ v = ρ g₂ v}` has dimension at least `t`. -/
def IsIntersectingFamily (ρ : Representation ℂ G V) (t : ℕ) (S : Set G) : Prop :=
  ∀ g₁ ∈ S, ∀ g₂ ∈ S, t ≤ Module.finrank ℂ (agreeSubspace ρ g₁ g₂)

/-- Definitional expansion of `IsIntersectingFamily`. -/
theorem isIntersectingFamily_def (ρ : Representation ℂ G V) (t : ℕ) (S : Set G) :
    IsIntersectingFamily ρ t S ↔
      ∀ g₁ ∈ S, ∀ g₂ ∈ S, t ≤ Module.finrank ℂ (agreeSubspace ρ g₁ g₂) := by
  rw [IsIntersectingFamily]

/-- Characterization of `IsIntersectingFamily`. -/
@[simp, grind =]
theorem isIntersectingFamily_iff {ρ : Representation ℂ G V} {t : ℕ} {S : Set G} :
    IsIntersectingFamily ρ t S ↔
      ∀ g₁ ∈ S, ∀ g₂ ∈ S, t ≤ Module.finrank ℂ (agreeSubspace ρ g₁ g₂) := by
  rw [IsIntersectingFamily]

/-- `IsIntersectingFamily ρ t S` in terms of `eta`. -/
theorem isIntersectingFamily_iff_forall_eta {ρ : Representation ℂ G V} {t : ℕ} {S : Set G} :
    IsIntersectingFamily ρ t S ↔ ∀ g₁ ∈ S, ∀ g₂ ∈ S, t ≤ eta ρ (g₂⁻¹ * g₁) := by
  rw [isIntersectingFamily_iff]
  refine ⟨fun h g₁ hg₁ g₂ hg₂ ↦ ?_, fun h g₁ hg₁ g₂ hg₂ ↦ ?_⟩
  · rw [eta_def, ← agreeSubspace_eq_fixedSubspace]
    exact h g₁ hg₁ g₂ hg₂
  · rw [agreeSubspace_eq_fixedSubspace, ← eta_def]
    exact h g₁ hg₁ g₂ hg₂

/-- A subgroup `K` is `t`-intersecting if and only if `t ≤ eta ρ g` for all `g ∈ K`. -/
theorem isIntersectingFamily_subgroup (ρ : Representation ℂ G V) (t : ℕ) (K : Subgroup G) :
    IsIntersectingFamily ρ t (K : Set G) ↔ ∀ g ∈ K, t ≤ eta ρ g := by
  rw [isIntersectingFamily_iff_forall_eta]
  constructor
  · intro h g hg
    have h1 := h g hg 1 K.one_mem
    rwa [inv_one, one_mul] at h1
  · intro h g₁ hg₁ g₂ hg₂
    exact h (g₂⁻¹ * g₁) (K.mul_mem (K.inv_mem hg₂) hg₁)

/-- Equivalence of complex representations preserves `t`-intersecting families. -/
theorem isIntersectingFamily_of_equiv {W : Type*} [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (φ : ρ.Equiv σ)
    {t : ℕ} {S : Set G} :
    IsIntersectingFamily ρ t S ↔ IsIntersectingFamily σ t S := by
  simp only [isIntersectingFamily_iff_forall_eta, eta_eq_of_equiv φ]

/-- The derangement Cayley graph `Cay(G, {g : G | eta ρ g < t})`. -/
def derangementCayley (ρ : Representation ℂ G V) (t : ℕ) : SimpleGraph G :=
  SimpleGraph.mulCayley {g : G | eta ρ g < t}

/-- Definitional expansion of `derangementCayley`. -/
theorem derangementCayley_def (ρ : Representation ℂ G V) (t : ℕ) :
    derangementCayley ρ t = SimpleGraph.mulCayley {g : G | eta ρ g < t} := by
  rw [derangementCayley]

/-- The connection set `{g : G | eta ρ g < t}` of `derangementCayley ρ t` is invariant under
conjugation. -/
theorem eta_lt_conj_invariant (ρ : Representation ℂ G V) (t : ℕ) :
    ∀ g ∈ {g : G | eta ρ g < t}, ∀ h : G, h * g * h⁻¹ ∈ {g : G | eta ρ g < t} := by
  intro g hg h
  simpa only [Set.mem_ofPred_eq, eta_conj] using hg

/-- Adjacency in `derangementCayley ρ t`. -/
theorem derangementCayley_adj_iff (ρ : Representation ℂ G V) (t : ℕ) (g₁ g₂ : G) :
    (derangementCayley ρ t).Adj g₁ g₂ ↔ g₁ ≠ g₂ ∧ eta ρ (g₂⁻¹ * g₁) < t := by
  rw [derangementCayley_def, SimpleGraph.mulCayley_adj]
  simp only [Set.mem_ofPred_eq]
  have hsym : eta ρ (g₁⁻¹ * g₂) = eta ρ (g₂⁻¹ * g₁) := by
    rw [← eta_inv ρ (g₁⁻¹ * g₂)]
    simp
  rw [hsym, or_self]

/-- Any `t`-intersecting family is an independent set of `derangementCayley ρ t`. -/
theorem isIndepSet_derangementCayley_of_isIntersectingFamily {ρ : Representation ℂ G V} {t : ℕ}
    {S : Set G} (hS : IsIntersectingFamily ρ t S) :
    (derangementCayley ρ t).IsIndepSet S := by
  rw [isIntersectingFamily_iff_forall_eta] at hS
  intro g₁ hg₁ g₂ hg₂ hne hadj
  rw [derangementCayley_adj_iff] at hadj
  exact absurd (hS g₁ hg₁ g₂ hg₂) (not_le.mpr hadj.2)

/-- Provided `t ≤ Module.finrank ℂ V` (i.e. `t ≤ eta ρ 1`), `S` is `t`-intersecting if and only if
`S` is an independent set of `derangementCayley ρ t`. -/
theorem isIntersectingFamily_iff_isIndepSet {ρ : Representation ℂ G V} {t : ℕ} {S : Set G}
    (ht : t ≤ Module.finrank ℂ V) :
    IsIntersectingFamily ρ t S ↔ (derangementCayley ρ t).IsIndepSet S := by
  refine ⟨isIndepSet_derangementCayley_of_isIntersectingFamily, fun hS ↦ ?_⟩
  rw [isIntersectingFamily_iff_forall_eta]
  intro g₁ hg₁ g₂ hg₂
  by_cases heq : g₁ = g₂
  · subst heq
    simpa [eta_one] using ht
  · have hnot : ¬ (derangementCayley ρ t).Adj g₁ g₂ := hS hg₁ hg₂ heq
    rw [derangementCayley_adj_iff] at hnot
    by_contra hlt
    exact hnot ⟨heq, not_le.mp hlt⟩

end IntersectingAndCayley

/-! ### 3. Character-Average Formula and `Lemma \ref{eta}` -/

section CharacterAverageHelpers

private lemma sum_fin_pow_succ_eq_propInd {n : ℕ} (u : ℂˣ) (hu : u ^ n = 1) :
    ∑ i : Fin n, (u : ℂ) ^ (i.val + 1) = (n : ℂ) * propInd ℂ (u = 1) := by
  by_cases h1 : u = 1
  · subst h1
    simp
  · rw [propInd_of_false _ h1, mul_zero]
    have hmul : ∑ i : Fin n, (u : ℂ) ^ (i.val + 1) =
        (u : ℂ) * ∑ i : Fin n, (u : ℂ) ^ i.val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']
    rw [hmul, Fin.sum_univ_eq_sum_range]
    have hgeom := geom_sum_mul (u : ℂ) n
    have hu1 : (u : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr fun heq ↦ h1 (Units.ext heq)
    have hpow : (u : ℂ) ^ n = 1 := by rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
    rw [hpow, sub_self, mul_eq_zero] at hgeom
    rw [hgeom.resolve_right hu1, mul_zero]

private lemma sum_fin_mul_filter_dvd {d m : ℕ} (hd : 0 < d) (hm : 0 < m) (f : ℕ → ℂ) :
    ∑ i : Fin (d * m), (if d ∣ i.val + 1 then f (i.val + 1) else 0) =
      ∑ j : Fin m, f (d * (j.val + 1)) := by
  let S : Finset (Fin (d * m)) := Finset.univ.filter (fun i : Fin (d * m) ↦ d ∣ i.val + 1)
  have hfilt : (∑ i : Fin (d * m), (if d ∣ i.val + 1 then f (i.val + 1) else 0)) =
      ∑ i ∈ S, f (i.val + 1) := by
    rw [Finset.sum_filter]
  rw [hfilt]
  refine (Finset.sum_nbij'
    (i := fun j : Fin m ↦ ⟨d * (j.val + 1) - 1, by
      have h1 : 1 ≤ d * (j.val + 1) := Nat.mul_pos hd (Nat.succ_pos _)
      have h2 : d * (j.val + 1) ≤ d * m := Nat.mul_le_mul_left d j.isLt
      omega⟩)
    (j := fun i : Fin (d * m) ↦ ⟨(i.val + 1) / d - 1, by
      have hdiv : (i.val + 1) / d ≤ (d * m) / d := Nat.div_le_div_right i.isLt
      rw [Nat.mul_div_cancel_left m hd] at hdiv
      omega⟩)
    (fun j _ ↦ by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 : 1 ≤ d * (j.val + 1) := Nat.mul_pos hd (Nat.succ_pos _)
      rw [Nat.sub_add_cancel h1]
      exact dvd_mul_right d _)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j _ ↦ by
      ext
      have h1 : 1 ≤ d * (j.val + 1) := Nat.mul_pos hd (Nat.succ_pos _)
      dsimp only
      rw [Nat.sub_add_cancel h1, Nat.mul_div_cancel_left _ hd]
      omega)
    (fun i hi ↦ by
      have hdvd : d ∣ i.val + 1 := (Finset.mem_filter.mp hi).2
      have hpos : 0 < (i.val + 1) / d :=
        Nat.div_pos (Nat.le_of_dvd (Nat.succ_pos _) hdvd) hd
      ext
      dsimp only
      rw [Nat.sub_add_cancel hpos, Nat.mul_div_cancel' hdvd]
      omega)
    (fun j _ ↦ by
      have h1 : 1 ≤ d * (j.val + 1) := Nat.mul_pos hd (Nat.succ_pos _)
      dsimp only
      rw [Nat.sub_add_cancel h1])).symm

private lemma char_eq_of_isConj {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {g₁ g₂ : G} (h : IsConj g₁ g₂) :
    ρ.character g₁ = ρ.character g₂ := by
  obtain ⟨c, rfl⟩ := isConj_iff.mp h
  exact (ρ.char_conj g₁ c).symm

end CharacterAverageHelpers

section CharacterAverage

/-- Character-average formula for `eta`: for any finite group `G` and finite-dimensional complex
representation `ρ : Representation ℂ G V`,
`(eta ρ g : ℂ) = (orderOf g : ℂ)⁻¹ * ∑ i : Fin (orderOf g), ρ.character (g ^ (i.val + 1))`. -/
theorem eta_eq_orderOf_inv_sum_character {G V : Type*} [Group G] [Finite G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ G V) (g : G) :
    (eta ρ g : ℂ) =
      (orderOf g : ℂ)⁻¹ * ∑ i : Fin (orderOf g), ρ.character (g ^ (i.val + 1)) := by
  let H := Subgroup.zpowers g
  let _ : Fintype H := Fintype.ofFinite H
  have hord_pos : 0 < orderOf g := orderOf_pos g
  have hcard : Nat.card H = orderOf g := Nat.card_zpowers g
  let _ : Invertible (Nat.card H : ℂ) :=
    invertibleOfNonzero (by rw [hcard]; exact Nat.cast_ne_zero.mpr hord_pos.ne')
  have havg := Representation.card_inv_mul_sum_char_eq_finrank (ρ.comp H.subtype)
  rw [← fixedSubspace_eq_invariants, ← eta_def, hcard] at havg
  let f : Fin (orderOf g) → H :=
    fun i ↦ ⟨g ^ (i.val + 1), H.pow_mem (Subgroup.mem_zpowers g) _⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have heq : g ^ (i.val + 1) = g ^ (j.val + 1) := congrArg Subtype.val hij
    rw [pow_succ, pow_succ] at heq
    exact Fin.ext (pow_injOn_Iio_orderOf i.isLt j.isLt (mul_right_cancel heq))
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hinj, by rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, hcard]⟩
  have hsum : ∑ i : Fin (orderOf g), ρ.character (g ^ (i.val + 1)) =
      ∑ x : H, Representation.character (ρ.comp H.subtype) x := by
    refine Fintype.sum_bijective f hbij _ _ fun i ↦ ?_
    rfl
  rw [hsum, havg]

/-- Representations of a finite group with equal characters have the same `eta`. -/
theorem eta_eq_of_character_eq {G V₁ V₂ : Type*} [Group G] [Finite G]
    [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂}
    (hchar : ρ₁.character = ρ₂.character) (g : G) :
    eta ρ₁ g = eta ρ₂ g := by
  apply Nat.cast_injective (R := ℂ)
  simp_rw [eta_eq_orderOf_inv_sum_character, hchar]

/-- If a finite field `F` has cardinality `p ^ f` with `p` prime, then `ringChar F = p`. -/
theorem ringChar_eq_of_card_eq_pow {F : Type*} [Field F] [Fintype F] {p f : ℕ}
    (hp : Nat.Prime p) (hcard : Fintype.card F = p ^ f) :
    ringChar F = p := by
  obtain ⟨q, hq_char, n, hq_prime, hq_card⟩ := FiniteField.card' F
  have hpow : q ^ (n : ℕ) = p ^ f := hq_card.symm.trans hcard
  have hdvd : q ∣ p ^ f := ⟨q ^ (n.val - 1), by
    rw [← hpow, ← pow_succ', Nat.sub_add_cancel n.pos]⟩
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq_prime hp).mp (hq_prime.dvd_of_dvd_pow hdvd)
  rw [ringChar.eq_iff.mpr hq_char, hqp]

end CharacterAverage

section CuspidalEta

private lemma scalar_injective {F : Type*} [Field F] :
    Function.Injective (Matrix.GeneralLinearGroup.scalar (Fin 2) : Fˣ →* GL (Fin 2) F) := by
  intro a b h
  have hmat := congrArg (fun u : GL (Fin 2) F ↦ (u : Matrix (Fin 2) (Fin 2) F)) h
  have h00 := congrFun₂ hmat 0 0
  simp only [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply] at h00
  exact Units.ext h00

private lemma gl2C3_mul {F : Type*} [Field F] (a b c d : Fˣ) :
    gl2C3 a b * gl2C3 c d = gl2C3 (a * c) (b * d) := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two, coe_gl2C3]

private lemma gl2C3_one {F : Type*} [Field F] :
    gl2C3 (1 : Fˣ) 1 = 1 := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_gl2C3]

private lemma gl2C3_pow {F : Type*} [Field F] (x y : Fˣ) (k : ℕ) :
    gl2C3 x y ^ k = gl2C3 (x ^ k) (y ^ k) := by
  induction k with
  | zero => simp [gl2C3_one]
  | succ k ih => rw [pow_succ, pow_succ, pow_succ, ih, gl2C3_mul]

private lemma gl2C3_self {F : Type*} [Field F] (x : Fˣ) :
    gl2C3 x x = gl2C1 x := by
  apply Units.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [coe_gl2C3, coe_gl2C1]

private lemma orderOf_gl2C3 {F : Type*} [Field F] [Finite F] (x y : Fˣ) :
    orderOf (gl2C3 x y) = orderOf (x / y) * orderOf (y ^ orderOf (x / y)) := by
  let r := x / y
  let d := orderOf r
  let s := y ^ d
  let m := orderOf s
  have hd_pos : 0 < d := orderOf_pos r
  have hy_pos : 0 < orderOf y := orderOf_pos y
  have hpows : ∀ k : ℕ, gl2C3 x y ^ k = 1 ↔ Nat.lcm d (orderOf y) ∣ k := fun k ↦ by
    rw [gl2C3_pow]
    have heq1 : gl2C3 (x ^ k) (y ^ k) = 1 ↔ x ^ k = 1 ∧ y ^ k = 1 := by
      rw [← gl2C3_one (F := F)]
      constructor
      · intro h
        have hmat := congrArg (fun u : GL (Fin 2) F ↦ (u : Matrix (Fin 2) (Fin 2) F)) h
        have h00 := congrFun₂ hmat 0 0
        have h11 := congrFun₂ hmat 1 1
        simp only [coe_gl2C3, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, Units.val_one] at h00 h11
        exact ⟨Units.ext h00, Units.ext h11⟩
      · rintro ⟨hx, hy⟩
        rw [hx, hy]
    rw [heq1]
    have hxy : (x ^ k = 1 ∧ y ^ k = 1) ↔ (r ^ k = 1 ∧ y ^ k = 1) := by
      simp only [r, div_pow]
      constructor
      · rintro ⟨hx, hy⟩; exact ⟨by rw [hx, hy, div_one], hy⟩
      · rintro ⟨hr, hy⟩; exact ⟨by rw [hy, div_one] at hr; exact hr, hy⟩
    rw [hxy, ← orderOf_dvd_iff_pow_eq_one, ← orderOf_dvd_iff_pow_eq_one, Nat.lcm_dvd_iff]
  have hord_lcm : orderOf (gl2C3 x y) = Nat.lcm d (orderOf y) := by
    refine Nat.dvd_antisymm ?_ ?_
    · exact orderOf_dvd_iff_pow_eq_one.mpr ((hpows _).mpr dvd_rfl)
    · exact (hpows _).mp (pow_orderOf_eq_one _)
  rw [hord_lcm]
  have hm_eq : m = orderOf y / Nat.gcd (orderOf y) d := orderOf_pow' y hd_pos.ne'
  have hgcd_pos : 0 < Nat.gcd d (orderOf y) := Nat.gcd_pos_of_pos_left _ hd_pos
  have hmul_eq : d * m * Nat.gcd d (orderOf y) = Nat.lcm d (orderOf y) * Nat.gcd d (orderOf y) := by
    rw [hm_eq, mul_assoc, Nat.gcd_comm d (orderOf y),
      Nat.div_mul_cancel (Nat.gcd_dvd_left (orderOf y) d), Nat.gcd_comm, Nat.lcm_mul_gcd]
  exact (Nat.mul_right_cancel hgcd_pos hmul_eq).symm

variable {F K V : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K] [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- Fixed-space dimension on scalar class `c₁(x)` (`Lemma \ref{eta}`). -/
theorem eta_of_isConj_gl2C1 {χ : Kˣ →* ℂˣ} {ψ : AddChar F ℂ}
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character = (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1)
    {x : Fˣ} {g : GL (Fin 2) F} (hg : IsConj g (gl2C1 x)) :
    eta ρ g =
      (Fintype.card F - 1) * propInd ℕ (χ (Units.map (algebraMap F K : F →* K) x) = 1) := by
  rw [eta_eq_of_isConj hg]
  have havg := eta_eq_orderOf_inv_sum_character ρ (gl2C1 x)
  have hord : orderOf (gl2C1 x) = orderOf x := by
    rw [gl2C1_def]
    exact orderOf_injective (Matrix.GeneralLinearGroup.scalar (Fin 2)) scalar_injective x
  have hpow : ∀ k : ℕ, gl2C1 x ^ k = gl2C1 (x ^ k) := fun k ↦ by
    rw [gl2C1_def, gl2C1_def, map_pow]
  let u : ℂˣ := χ (Units.map (algebraMap F K : F →* K) x)
  have hu_pow : u ^ orderOf x = 1 := by
    rw [← map_pow, ← map_pow, pow_orderOf_eq_one, map_one, map_one]
  have hsum : ∑ i : Fin (orderOf (gl2C1 x)), ρ.character (gl2C1 x ^ (i.val + 1)) =
      ((Fintype.card F : ℂ) - 1) * ((orderOf x : ℂ) * propInd ℂ (u = 1)) := by
    rw [hord]
    calc
      (∑ i : Fin (orderOf x), ρ.character (gl2C1 x ^ (i.val + 1)))
        = ∑ i : Fin (orderOf x), ((Fintype.card F : ℂ) - 1) * (u : ℂ) ^ (i.val + 1) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hpow, hchar, gl2CuspidalVirtualCharacter_gl2C1, map_pow, map_pow,
            Units.val_pow_eq_pow_val]
      _ = ((Fintype.card F : ℂ) - 1) * ∑ i : Fin (orderOf x), (u : ℂ) ^ (i.val + 1) :=
          (Finset.mul_sum _ _ _).symm
      _ = ((Fintype.card F : ℂ) - 1) * ((orderOf x : ℂ) * propInd ℂ (u = 1)) := by
          rw [sum_fin_pow_succ_eq_propInd u hu_pow]
  rw [hsum, hord] at havg
  have hord_ne : (orderOf x : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (orderOf_pos x).ne'
  apply Nat.cast_injective (R := ℂ)
  rw [havg]
  push_cast [Fintype.one_lt_card.le]
  dsimp only [u]
  rw [natCast_propInd]
  field_simp [hord_ne]

/-- Fixed-space dimension on non-semisimple Jordan class `c₂(x)` (`Lemma \ref{eta}`). -/
theorem eta_of_isConj_gl2C2 {χ : Kˣ →* ℂˣ} {ψ : AddChar F ℂ} (hψ : ψ ≠ 1)
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character = (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1)
    {x : Fˣ} {g : GL (Fin 2) F} (hg : IsConj g (gl2C2 x)) :
    eta ρ g =
      (Fintype.card F / ringChar F - 1) *
        propInd ℕ (χ (Units.map (algebraMap F K : F →* K) x) = 1) := by
  rw [eta_eq_of_isConj hg]
  obtain ⟨p₀, hp₀_char, n, hp₀_prime, hq_card⟩ := FiniteField.card' F
  have hp_eq : ringChar F = p₀ := ringChar.eq_iff.mpr hp₀_char
  let p := ringChar F
  let m := orderOf x
  have hp_prime : Nat.Prime p := by rw [show p = p₀ from hp_eq]; exact hp₀_prime
  have hp_pos : 0 < p := hp_prime.pos
  have hm_pos : 0 < m := orderOf_pos x
  have hp_dvd_q : p ∣ Fintype.card F := by
    rw [hq_card, ← hp_eq]
    exact dvd_pow_self p n.ne_zero
  have hm_dvd : m ∣ Fintype.card F - 1 := by
    have h := orderOf_dvd_natCard x
    rwa [Nat.card_units, Nat.card_eq_fintype_card] at h
  have hcop : Nat.Coprime p m := by
    rw [hp_prime.coprime_iff_not_dvd]
    intro hpm
    have hp_dvd_qm1 : p ∣ Fintype.card F - 1 := dvd_trans hpm hm_dvd
    have hp_dvd_one : p ∣ 1 := by
      have hsub := Nat.dvd_sub hp_dvd_q hp_dvd_qm1
      have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
      rwa [show Fintype.card F - (Fintype.card F - 1) = 1 by omega] at hsub
    exact hp_prime.ne_one (Nat.dvd_one.mp hp_dvd_one)
  let t : Multiplicative F := Multiplicative.ofAdd ((x⁻¹ : Fˣ) : F)
  have hc2_eq : TauCeti.scalarUnipotentHom F (x, t) = gl2C2 x := by
    rw [TauCeti.scalarUnipotentHom_apply, toAdd_ofAdd, ← Units.val_mul, mul_inv_cancel,
      Units.val_one, gl2C2_def]
  have hpow_c2 : ∀ k : ℕ, gl2C2 x ^ k =
      TauCeti.jordanGL (x ^ k) ((x ^ k : F) * ((k : F) * ((x⁻¹ : Fˣ) : F))) := fun k ↦ by
    rw [← hc2_eq, ← map_pow, Prod.pow_mk, TauCeti.scalarUnipotentHom_apply, toAdd_pow,
      toAdd_ofAdd, nsmul_eq_mul, Units.val_pow_eq_pow_val]
  have hp_cast : (p : F) = 0 := (ringChar.spec F p).mpr dvd_rfl
  have hord_c2 : orderOf (gl2C2 x) = p * m := by
    refine Nat.dvd_antisymm ?_ ?_
    · refine orderOf_dvd_iff_pow_eq_one.mpr ?_
      rw [hpow_c2, pow_mul', pow_orderOf_eq_one, one_pow, Nat.cast_mul, hp_cast, zero_mul,
        zero_mul, mul_zero, TauCeti.jordanGL_zero, map_one]
    · have h1 : TauCeti.scalarUnipotentHom F (x ^ orderOf (gl2C2 x), t ^ orderOf (gl2C2 x)) =
          TauCeti.scalarUnipotentHom F (1, 1) := by
        rw [← Prod.pow_mk, map_pow, hc2_eq, pow_orderOf_eq_one]
        exact (map_one (TauCeti.scalarUnipotentHom F)).symm
      have hpair : (x ^ orderOf (gl2C2 x), t ^ orderOf (gl2C2 x)) = (1, 1) :=
        TauCeti.scalarUnipotentHom_injective h1
      have hxm : m ∣ orderOf (gl2C2 x) :=
        orderOf_dvd_iff_pow_eq_one.mpr (congrArg Prod.fst hpair)
      have htp : p ∣ orderOf (gl2C2 x) := by
        have ht1 := congrArg Multiplicative.toAdd (congrArg Prod.snd hpair)
        simp only [t, toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, mul_eq_zero,
          Units.ne_zero, or_false] at ht1
        exact (ringChar.spec F _).mp ht1
      exact hcop.mul_dvd_of_dvd_of_dvd htp hxm
  let u : ℂˣ := χ (Units.map (algebraMap F K : F →* K) x)
  have hu_pow : u ^ m = 1 := by
    rw [← map_pow, ← map_pow, pow_orderOf_eq_one, map_one, map_one]
  have hu_p_iff : u ^ p = 1 ↔ u = 1 := by
    refine ⟨fun hup ↦ ?_, fun h ↦ by rw [h, one_pow]⟩
    have hd1 : orderOf u ∣ p := orderOf_dvd_iff_pow_eq_one.mpr hup
    have hd2 : orderOf u ∣ m := orderOf_dvd_iff_pow_eq_one.mpr hu_pow
    have hgcd : orderOf u ∣ Nat.gcd p m := Nat.dvd_gcd hd1 hd2
    rw [hcop] at hgcd
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hgcd)
  have hterm : ∀ k : ℕ, ρ.character (gl2C2 x ^ k) =
      -(u : ℂ) ^ k + if p ∣ k then (Fintype.card F : ℂ) * (u : ℂ) ^ k else 0 := fun k ↦ by
    rw [hpow_c2]
    by_cases hpk : p ∣ k
    · have hk0 : (k : F) = 0 := (ringChar.spec F k).mpr hpk
      rw [hk0, zero_mul, mul_zero, TauCeti.jordanGL_zero, ← gl2C1_def, hchar,
        gl2CuspidalVirtualCharacter_gl2C1, map_pow, map_pow, Units.val_pow_eq_pow_val,
        ite_eq_left hpk]
      ring
    · have hk0 : (k : F) ≠ 0 := mt (ringChar.spec F k).mp hpk
      have hb0 : (x ^ k : F) * ((k : F) * ((x⁻¹ : Fˣ) : F)) ≠ 0 :=
        mul_ne_zero (x ^ k).ne_zero (mul_ne_zero hk0 x⁻¹.ne_zero)
      let bu := Units.mk0 _ hb0
      have hconj : IsConj (TauCeti.jordanGL (x ^ k) (bu : F)) (gl2C2 (x ^ k)) := by
        rw [gl2C2_def]
        exact TauCeti.isConj_jordanGL (x ^ k) bu
      change ρ.character (TauCeti.jordanGL (x ^ k) (bu : F)) = _
      rw [char_eq_of_isConj hconj, hchar, gl2CuspidalVirtualCharacter_gl2C2 χ hψ, map_pow, map_pow,
        Units.val_pow_eq_pow_val, ite_eq_right hpk, add_zero]
  have havg := eta_eq_orderOf_inv_sum_character ρ (gl2C2 x)
  rw [hord_c2] at havg
  have hsum : ∑ i : Fin (p * m), ρ.character (gl2C2 x ^ (i.val + 1)) =
      (Fintype.card F : ℂ) * (m : ℂ) * propInd ℂ (u = 1) -
        ((p * m : ℕ) : ℂ) * propInd ℂ (u = 1) := by
    calc
      (∑ i : Fin (p * m), ρ.character (gl2C2 x ^ (i.val + 1)))
        = ∑ i : Fin (p * m),
            (-(u : ℂ) ^ (i.val + 1) +
              if p ∣ i.val + 1 then (Fintype.card F : ℂ) * (u : ℂ) ^ (i.val + 1) else 0) :=
          Finset.sum_congr rfl fun i _ ↦ hterm (i.val + 1)
      _ = (∑ i : Fin (p * m), -(u : ℂ) ^ (i.val + 1)) +
            ∑ i : Fin (p * m),
              (if p ∣ i.val + 1 then (Fintype.card F : ℂ) * (u : ℂ) ^ (i.val + 1) else 0) :=
          Finset.sum_add_distrib
      _ = -((p * m : ℕ) : ℂ) * propInd ℂ (u = 1) +
            ∑ j : Fin m, (Fintype.card F : ℂ) * ((u ^ p : ℂˣ) : ℂ) ^ (j.val + 1) := by
          rw [Finset.sum_neg_distrib, sum_fin_pow_succ_eq_propInd u (by
            rw [pow_mul', hu_pow, one_pow]), sum_fin_mul_filter_dvd hp_pos hm_pos
            (fun k ↦ (Fintype.card F : ℂ) * (u : ℂ) ^ k)]
          congr 1
          · ring
          · refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Units.val_pow_eq_pow_val, pow_mul]
      _ = (Fintype.card F : ℂ) * (m : ℂ) * propInd ℂ (u = 1) -
            ((p * m : ℕ) : ℂ) * propInd ℂ (u = 1) := by
          rw [← Finset.mul_sum, sum_fin_pow_succ_eq_propInd (u ^ p) (by
            rw [← pow_mul, mul_comm, pow_mul, hu_pow, one_pow]), propInd_iff hu_p_iff]
          ring
  rw [hsum] at havg
  have h1_div : 1 ≤ Fintype.card F / p :=
    Nat.div_pos (Nat.le_of_dvd Fintype.card_pos hp_dvd_q) hp_pos
  have h1_div' : 1 ≤ Fintype.card F / ringChar F := h1_div
  have hq_div : ((Fintype.card F / p : ℕ) : ℂ) * (p : ℂ) = (Fintype.card F : ℂ) := by
    exact_mod_cast Nat.div_mul_cancel hp_dvd_q
  have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  apply Nat.cast_injective (R := ℂ)
  rw [havg]
  push_cast [h1_div']
  dsimp only [u]
  rw [natCast_propInd, ← hq_div]
  field_simp [hp_ne, hm_ne]
  dsimp only [p]

/-- Fixed-space dimension on split semisimple class `c₃(x, y)` (`x ≠ y`, `Lemma \ref{eta}`). -/
theorem eta_of_isConj_gl2C3 {χ : Kˣ →* ℂˣ} {ψ : AddChar F ℂ}
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character = (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1)
    {x y : Fˣ} (hxy : x ≠ y) {g : GL (Fin 2) F} (hg : IsConj g (gl2C3 x y)) :
    eta ρ g =
      ((Fintype.card F - 1) / orderOf (x / y)) *
        propInd ℕ (χ (Units.map (algebraMap F K : F →* K) (y ^ orderOf (x / y))) = 1) := by
  rw [eta_eq_of_isConj hg]
  let r := x / y
  let d := orderOf r
  let s := y ^ d
  let m := orderOf s
  have hd_pos : 0 < d := orderOf_pos r
  have hm_pos : 0 < m := orderOf_pos s
  have hord : orderOf (gl2C3 x y) = d * m := orderOf_gl2C3 x y
  have hd_dvd_qm1 : d ∣ Fintype.card F - 1 := by
    have h := orderOf_dvd_natCard r
    rwa [Nat.card_units, Nat.card_eq_fintype_card] at h
  have heq_iff : ∀ k : ℕ, x ^ k = y ^ k ↔ d ∣ k := fun k ↦ by
    rw [orderOf_dvd_iff_pow_eq_one]
    simp only [r, div_pow, div_eq_one]
  let u : ℂˣ := χ (Units.map (algebraMap F K : F →* K) s)
  have hu_pow : u ^ m = 1 := by
    rw [← map_pow, ← map_pow, pow_orderOf_eq_one, map_one, map_one]
  have hterm : ∀ k : ℕ, ρ.character (gl2C3 x y ^ k) =
      if d ∣ k then ((Fintype.card F : ℂ) - 1) * (u : ℂ) ^ (k / d) else 0 := fun k ↦ by
    rw [gl2C3_pow]
    by_cases hdk : d ∣ k
    · have hxk : x ^ k = s ^ (k / d) := by
        dsimp only [s]
        rw [(heq_iff k).mpr hdk, ← pow_mul, Nat.mul_div_cancel' hdk]
      have hyk : y ^ k = s ^ (k / d) := by
        dsimp only [s]
        rw [← pow_mul, Nat.mul_div_cancel' hdk]
      rw [hxk, hyk, gl2C3_self, hchar, gl2CuspidalVirtualCharacter_gl2C1, map_pow, map_pow,
        Units.val_pow_eq_pow_val, ite_eq_left hdk]
    · have hne : x ^ k ≠ y ^ k := mt (heq_iff k).mp hdk
      rw [hchar, gl2CuspidalVirtualCharacter_gl2C3 χ ψ hne, ite_eq_right hdk]
  have havg := eta_eq_orderOf_inv_sum_character ρ (gl2C3 x y)
  rw [hord] at havg
  have hsum : ∑ i : Fin (d * m), ρ.character (gl2C3 x y ^ (i.val + 1)) =
      ((Fintype.card F : ℂ) - 1) * ((m : ℂ) * propInd ℂ (u = 1)) := by
    calc
      (∑ i : Fin (d * m), ρ.character (gl2C3 x y ^ (i.val + 1)))
        = ∑ i : Fin (d * m),
            (if d ∣ i.val + 1 then ((Fintype.card F : ℂ) - 1) * (u : ℂ) ^ ((i.val + 1) / d)
              else 0) :=
          Finset.sum_congr rfl fun i _ ↦ hterm (i.val + 1)
      _ = ∑ j : Fin m, ((Fintype.card F : ℂ) - 1) * (u : ℂ) ^ (j.val + 1) := by
          rw [sum_fin_mul_filter_dvd hd_pos hm_pos
            (fun k ↦ ((Fintype.card F : ℂ) - 1) * (u : ℂ) ^ (k / d))]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Nat.mul_div_cancel_left _ hd_pos]
      _ = ((Fintype.card F : ℂ) - 1) * ∑ j : Fin m, (u : ℂ) ^ (j.val + 1) :=
          (Finset.mul_sum _ _ _).symm
      _ = ((Fintype.card F : ℂ) - 1) * ((m : ℂ) * propInd ℂ (u = 1)) := by
          rw [sum_fin_pow_succ_eq_propInd u hu_pow]
  rw [hsum] at havg
  have hqm1_div : (((Fintype.card F - 1) / d : ℕ) : ℂ) * (d : ℂ) = (Fintype.card F : ℂ) - 1 := by
    have hmul : ((Fintype.card F - 1) / d) * d = Fintype.card F - 1 :=
      Nat.div_mul_cancel hd_dvd_qm1
    have hmulC : (((Fintype.card F - 1) / d : ℕ) : ℂ) * (d : ℂ) = ((Fintype.card F - 1 : ℕ) : ℂ) :=
      by exact_mod_cast hmul
    rw [hmulC, Nat.cast_sub Fintype.one_lt_card.le, Nat.cast_one]
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have _ := hxy
  apply Nat.cast_injective (R := ℂ)
  rw [havg]
  push_cast
  dsimp only [u, s]
  rw [natCast_propInd, ← hqm1_div]
  field_simp [hd_ne, hm_ne]
  dsimp only [d, r]

/-- Fixed-space dimension on elliptic class `c₄(z)` (`z ∉ F`, `ℤ`-valued form,
`Lemma \ref{eta}`). -/
theorem eta_of_isConj_gl2C4 {ε : Fˣ} {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F))
    (hns : ¬ IsSquare (ε : F)) {χ : Kˣ →* ℂˣ} {ψ : AddChar F ℂ}
    {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character = (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1)
    {z : Kˣ} (hz : (z : K) ∉ Set.range (algebraMap F K)) {g : GL (Fin 2) F}
    (hg : IsConj g (gl2C4 r hr_sq hns z)) :
    (eta ρ g : ℤ) =
      (((Fintype.card F + 1) / cosetOrder F K z : ℕ) : ℤ) *
        propInd ℤ (χ z ^ cosetOrder F K z = 1) - 2 * propInd ℤ (χ z = 1) := by
  have : Finite K := Module.finite_of_finite F
  rw [eta_eq_of_isConj hg]
  have _ := hz
  let e := cosetOrder F K z
  let n := orderOf z
  let m := n / e
  let c := gl2C4 r hr_sq hns z
  have he_pos : 0 < e := cosetOrder_pos z
  have hn_pos : 0 < n := orderOf_pos z
  have he_dvd_n : e ∣ n := cosetOrder_dvd_orderOf z
  have he_dvd_q1 : e ∣ Fintype.card F + 1 := cosetOrder_dvd_card_add_one z
  have hn_eq : e * m = n := Nat.mul_div_cancel' he_dvd_n
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn_pos he_dvd_n) he_pos
  have hord_c : orderOf c = n :=
    orderOf_injective (gl2C4 r hr_sq hns) (gl2C4_injective r hr_sq hns) z
  have hpow_c : ∀ k : ℕ, c ^ k = gl2C4 r hr_sq hns (z ^ k) :=
    fun k ↦ (map_pow (gl2C4 r hr_sq hns) z k).symm
  have hz_pow_sq : (z ^ Fintype.card F) ^ Fintype.card F = z := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← Nat.card_eq_fintype_card (α := F)]
    exact TauCeti.FiniteField.pow_natCard_pow_natCard (K := F) (z : K)
  have hq_iff : χ (z ^ Fintype.card F) = 1 ↔ χ z = 1 := by
    constructor
    · intro h
      rw [← hz_pow_sq, map_pow, h, one_pow]
    · intro h
      rw [map_pow, h, one_pow]
  have hterm : ∀ k : ℕ, ρ.character (c ^ k) =
      -((χ z : ℂ) ^ k + (χ (z ^ Fintype.card F) : ℂ) ^ k) +
        if e ∣ k then ((Fintype.card F : ℂ) + 1) * (χ z : ℂ) ^ k else 0 := fun k ↦ by
    rw [hpow_c]
    by_cases hek : e ∣ k
    · have hmem : z ^ k ∈ baseUnitsSubgroup F K :=
        (pow_mem_baseUnitsSubgroup_iff_cosetOrder_dvd z k).mpr hek
      rw [baseUnitsSubgroup_def] at hmem
      obtain ⟨u, hu⟩ := hmem
      have hz_fix : (z ^ k) ^ Fintype.card F = z ^ k := by
        rw [← hu]
        simpa [Nat.card_eq_fintype_card] using
          TauCeti.FiniteField.units_map_algebraMap_pow_natCard (K := F) (L := K) u
      have hχ_fix : (χ (z ^ Fintype.card F) : ℂ) ^ k = (χ z : ℂ) ^ k := by
        rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← map_pow, ← map_pow,
          ← pow_mul, mul_comm, pow_mul, hz_fix]
      rw [← hu, gl2C4_map_algebraMap, hchar, gl2CuspidalVirtualCharacter_gl2C1, hu, map_pow,
        Units.val_pow_eq_pow_val, ite_eq_left hek, hχ_fix]
      ring
    · have hnot : ((z ^ k : Kˣ) : K) ∉ Set.range (algebraMap F K) := by
        rw [← mem_baseUnitsSubgroup_iff, pow_mem_baseUnitsSubgroup_iff_cosetOrder_dvd]
        exact hek
      rw [hchar, gl2CuspidalVirtualCharacter_gl2C4 hr_sq hns χ ψ hnot,
        ← pow_mul z k (Fintype.card F), mul_comm k (Fintype.card F),
        pow_mul z (Fintype.card F) k, map_pow, map_pow,
        Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ite_eq_right hek, add_zero]
  have havg := eta_eq_orderOf_inv_sum_character ρ c
  rw [hord_c, ← hn_eq] at havg
  have hχz_n : χ z ^ (e * m) = 1 := by rw [hn_eq, ← map_pow, pow_orderOf_eq_one, map_one]
  have hχzq_n : χ (z ^ Fintype.card F) ^ (e * m) = 1 := by
    rw [← map_pow, ← pow_mul, mul_comm (Fintype.card F), pow_mul, hn_eq, pow_orderOf_eq_one,
      one_pow, map_one]
  have hχze_m : (χ z ^ e) ^ m = 1 := by rw [← pow_mul, hχz_n]
  have hsum : ∑ i : Fin (e * m), ρ.character (c ^ (i.val + 1)) =
      ((Fintype.card F : ℂ) + 1) * (m : ℂ) * propInd ℂ (χ z ^ e = 1) -
        2 * ((e * m : ℕ) : ℂ) * propInd ℂ (χ z = 1) := by
    calc
      (∑ i : Fin (e * m), ρ.character (c ^ (i.val + 1)))
        = ∑ i : Fin (e * m),
            (-((χ z : ℂ) ^ (i.val + 1) + (χ (z ^ Fintype.card F) : ℂ) ^ (i.val + 1)) +
              if e ∣ i.val + 1 then ((Fintype.card F : ℂ) + 1) * (χ z : ℂ) ^ (i.val + 1)
                else 0) :=
          Finset.sum_congr rfl fun i _ ↦ hterm (i.val + 1)
      _ = -(∑ i : Fin (e * m), (χ z : ℂ) ^ (i.val + 1) +
              ∑ i : Fin (e * m), (χ (z ^ Fintype.card F) : ℂ) ^ (i.val + 1)) +
            ∑ i : Fin (e * m),
              (if e ∣ i.val + 1 then ((Fintype.card F : ℂ) + 1) * (χ z : ℂ) ^ (i.val + 1)
                else 0) := by
          rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.sum_add_distrib]
      _ = -(((e * m : ℕ) : ℂ) * propInd ℂ (χ z = 1) +
              ((e * m : ℕ) : ℂ) * propInd ℂ (χ (z ^ Fintype.card F) = 1)) +
            ((Fintype.card F : ℂ) + 1) * ∑ j : Fin m, ((χ z ^ e : ℂˣ) : ℂ) ^ (j.val + 1) := by
          rw [sum_fin_pow_succ_eq_propInd (χ z) hχz_n,
            sum_fin_pow_succ_eq_propInd (χ (z ^ Fintype.card F)) hχzq_n,
            sum_fin_mul_filter_dvd he_pos hm_pos
              (fun k ↦ ((Fintype.card F : ℂ) + 1) * (χ z : ℂ) ^ k), Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Units.val_pow_eq_pow_val, pow_mul]
      _ = ((Fintype.card F : ℂ) + 1) * (m : ℂ) * propInd ℂ (χ z ^ e = 1) -
            2 * ((e * m : ℕ) : ℂ) * propInd ℂ (χ z = 1) := by
          rw [sum_fin_pow_succ_eq_propInd (χ z ^ e) hχze_m, propInd_iff hq_iff]
          ring
  rw [hsum] at havg
  have hq1_div : (((Fintype.card F + 1) / e : ℕ) : ℂ) * (e : ℂ) = (Fintype.card F : ℂ) + 1 := by
    have hmul : ((Fintype.card F + 1) / e) * e = Fintype.card F + 1 :=
      Nat.div_mul_cancel he_dvd_q1
    have hmulC : (((Fintype.card F + 1) / e : ℕ) : ℂ) * (e : ℂ) =
        ((Fintype.card F + 1 : ℕ) : ℂ) := by exact_mod_cast hmul
    rw [hmulC, Nat.cast_add, Nat.cast_one]
  have he_ne : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr he_pos.ne'
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  apply Int.cast_injective (α := ℂ)
  rw [Int.cast_natCast, havg]
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
  have hpi₁ : (propInd ℤ (χ z ^ e = 1) : ℂ) = propInd ℂ (χ z ^ e = 1) := by
    by_cases h : χ z ^ e = 1 <;> simp [h]
  have hpi₂ : (propInd ℤ (χ z = 1) : ℂ) = propInd ℂ (χ z = 1) := by
    by_cases h : χ z = 1 <;> simp [h]
  rw [hpi₁, hpi₂, ← hq1_div]
  push_cast
  field_simp [he_ne, hm_ne]
  dsimp only [e]
  ring

/-- Fixed-space dimension on elliptic class `c₄(z)` (`z ∉ F`, `ℕ`-valued form under
`IsCuspidalChar F K χ`, `Lemma \ref{eta}`). -/
theorem eta_of_isConj_gl2C4_nat {ε : Fˣ} {r : K} (hr_sq : r ^ 2 = algebraMap F K (ε : F))
    (hns : ¬ IsSquare (ε : F)) {χ : Kˣ →* ℂˣ} (hχ : IsCuspidalChar F K χ)
    {ψ : AddChar F ℂ} {ρ : Representation ℂ (GL (Fin 2) F) V}
    (hchar : ρ.character = (TauCeti.GL2CuspidalVirtualCharacter F K χ ψ).1)
    {z : Kˣ} (hz : (z : K) ∉ Set.range (algebraMap F K)) {g : GL (Fin 2) F}
    (hg : IsConj g (gl2C4 r hr_sq hns z)) :
    eta ρ g =
      ((Fintype.card F + 1) / cosetOrder F K z) * propInd ℕ (χ z ^ cosetOrder F K z = 1) -
        2 * propInd ℕ (χ z = 1) := by
  have hint := eta_of_isConj_gl2C4 hr_sq hns hchar hz hg
  by_cases hz1 : χ z = 1
  · have hze : χ z ^ cosetOrder F K z = 1 := by rw [hz1, one_pow]
    have hle : 2 ≤ (Fintype.card F + 1) / cosetOrder F K z :=
      two_le_div_cosetOrder_of_apply_eq_one hχ hz1
    simp only [propInd_of_true _ hze, propInd_of_true _ hz1, mul_one] at hint ⊢
    omega
  · simp only [propInd_of_false _ hz1, mul_zero, sub_zero] at hint ⊢
    have hnat : ((propInd ℕ (χ z ^ cosetOrder F K z = 1) : ℕ) : ℤ) =
        propInd ℤ (χ z ^ cosetOrder F K z = 1) := by
      by_cases h : χ z ^ cosetOrder F K z = 1 <;> simp [h]
    rw [← hnat] at hint
    exact Int.ofNat.inj hint

end CuspidalEta

section GL2CuspidalCorollaries

variable {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
  [Algebra.IsQuadraticExtension F K]

/-- Specialization of `eta_of_isConj_gl2C1` to `(TauCeti.GL2Cuspidal χ hχ).ρ`. -/
theorem eta_gl2Cuspidal_of_isConj_gl2C1 {χ : Kˣ →* ℂˣ}
    (hχ : χ.comp (powMonoidHom (Fintype.card F)) ≠ χ) {x : Fˣ} {g : GL (Fin 2) F}
    (hg : IsConj g (gl2C1 x)) :
    eta (TauCeti.GL2Cuspidal (F := F) (E := K) χ hχ).ρ g =
      (Fintype.card F - 1) * propInd ℕ (χ (Units.map (algebraMap F K : F →* K) x) = 1) :=
  eta_of_isConj_gl2C1 (TauCeti.character_GL2Cuspidal χ hχ) hg

/-- Specialization of `eta_of_isConj_gl2C2` to `(TauCeti.GL2Cuspidal χ hχ).ρ`. -/
theorem eta_gl2Cuspidal_of_isConj_gl2C2 {χ : Kˣ →* ℂˣ}
    (hχ : χ.comp (powMonoidHom (Fintype.card F)) ≠ χ) {x : Fˣ} {g : GL (Fin 2) F}
    (hg : IsConj g (gl2C2 x)) :
    eta (TauCeti.GL2Cuspidal (F := F) (E := K) χ hχ).ρ g =
      (Fintype.card F / ringChar F - 1) *
        propInd ℕ (χ (Units.map (algebraMap F K : F →* K) x) = 1) :=
  eta_of_isConj_gl2C2
    (by simpa using AddChar.FiniteField.primitiveChar_to_Complex_isPrimitive F one_ne_zero)
    (TauCeti.character_GL2Cuspidal χ hχ) hg

/-- Specialization of `eta_of_isConj_gl2C3` to `(TauCeti.GL2Cuspidal χ hχ).ρ`. -/
theorem eta_gl2Cuspidal_of_isConj_gl2C3 {χ : Kˣ →* ℂˣ}
    (hχ : χ.comp (powMonoidHom (Fintype.card F)) ≠ χ) {x y : Fˣ} (hxy : x ≠ y)
    {g : GL (Fin 2) F} (hg : IsConj g (gl2C3 x y)) :
    eta (TauCeti.GL2Cuspidal (F := F) (E := K) χ hχ).ρ g =
      ((Fintype.card F - 1) / orderOf (x / y)) *
        propInd ℕ (χ (Units.map (algebraMap F K : F →* K) (y ^ orderOf (x / y))) = 1) :=
  eta_of_isConj_gl2C3 (TauCeti.character_GL2Cuspidal χ hχ) hxy hg

/-- Specialization of `eta_of_isConj_gl2C4` to `(TauCeti.GL2Cuspidal χ hχ).ρ`. -/
theorem eta_gl2Cuspidal_of_isConj_gl2C4 {ε : Fˣ} {r : K}
    (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F)) {χ : Kˣ →* ℂˣ}
    (hχ : χ.comp (powMonoidHom (Fintype.card F)) ≠ χ) {z : Kˣ}
    (hz : (z : K) ∉ Set.range (algebraMap F K)) {g : GL (Fin 2) F}
    (hg : IsConj g (gl2C4 r hr_sq hns z)) :
    (eta (TauCeti.GL2Cuspidal (F := F) (E := K) χ hχ).ρ g : ℤ) =
      (((Fintype.card F + 1) / cosetOrder F K z : ℕ) : ℤ) *
        propInd ℤ (χ z ^ cosetOrder F K z = 1) - 2 * propInd ℤ (χ z = 1) :=
  eta_of_isConj_gl2C4 hr_sq hns (TauCeti.character_GL2Cuspidal χ hχ) hz hg

/-- Specialization of `eta_of_isConj_gl2C4_nat` to `(TauCeti.GL2Cuspidal χ hχ).ρ`. -/
theorem eta_gl2Cuspidal_of_isConj_gl2C4_nat {ε : Fˣ} {r : K}
    (hr_sq : r ^ 2 = algebraMap F K (ε : F)) (hns : ¬ IsSquare (ε : F)) {χ : Kˣ →* ℂˣ}
    (hχ : χ.comp (powMonoidHom (Fintype.card F)) ≠ χ) {z : Kˣ}
    (hz : (z : K) ∉ Set.range (algebraMap F K)) {g : GL (Fin 2) F}
    (hg : IsConj g (gl2C4 r hr_sq hns z)) :
    eta (TauCeti.GL2Cuspidal (F := F) (E := K) χ hχ).ρ g =
      ((Fintype.card F + 1) / cosetOrder F K z) * propInd ℕ (χ z ^ cosetOrder F K z = 1) -
        2 * propInd ℕ (χ z = 1) :=
  eta_of_isConj_gl2C4_nat hr_sq hns ((isCuspidalChar_iff_pow_card_ne χ).mpr hχ)
    (TauCeti.character_GL2Cuspidal χ hχ) hz hg

end GL2CuspidalCorollaries

end Papers.arxiv_2610_38472
