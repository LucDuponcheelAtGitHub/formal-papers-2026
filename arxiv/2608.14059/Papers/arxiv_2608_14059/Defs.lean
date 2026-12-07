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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.LinearAlgebra.Projectivization.Cardinality

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Core Definitions and Line Geometry for Finite Heisenberg Kakeya Estimates

This module develops the foundational algebraic, projective, incidence-geometric, and
functional-analytic definitions for refined-direction Kakeya maximal estimates on the finite
Heisenberg group $\mathbb{H}_n(\mathbb{F}_q)$ under standard Lean axioms.

## Main declarations

- `HorizontalSpace`, `symplecticForm`: horizontal space $\mathbb{F}^n \times \mathbb{F}^n$ and
  standard alternating form $\sigma((x, y), (x', y')) = x \cdot y' - y \cdot x'$.
- `HeisenbergN`: finite Heisenberg group $\mathbb{H}_n(\mathbb{F})$ with group law
  $(z, t) \cdot (z', t') = (z + z', t + t' + \sigma(z, z'))$.
- `RefinedDirection`, `mkRefinedDirection`, `affineChartDirections`, `affineChartEquiv`:
  refined-direction space $\mathcal{D}_n$ and affine chart $\mathcal{D}_n^{\mathrm{aff}}$.
- `horizontalLinePts`, `HorizontalLine`, `refinedDir`, `linesThroughPointEquiv`:
  horizontal lines $L_{p, w}$, refined-direction map, and point-line incidence geometry.
- `normalizedLinePts`, `normalizedLineEquiv`: central-coordinate parametrization $L_w(\rho)$ of
  horizontal lines with refined direction $[w : 1]$.
- `refinedMaximalOp`, `charFun`, `richDirections`, `normalizedRichVectors`, `Selector`,
  `selectorOp`: maximal operator $\mathcal{M}^{\mathrm{rd}}$, rich direction sets, and selectors.
- `admissibleExponents`, `criticalExponent`, `tildeCriticalExponent`, `phi1`–`phi4`,
  `criticalPhase`: critical exponent $A_n^{\mathrm{rd}}(u, v)$ and phase $\Phi_n(\alpha, \beta)$.

## Source correspondence

- Section 1.2 (`eq:symplectic-form`, `eq:group-law`, `eq:horizontal-line`, `eq:refined-direction`,
  `eq:direction-space`, `eq:cardinalities`, `eq:maximal-operator`): `HorizontalSpace`,
  `symplecticForm`, `HeisenbergN`, `horizontalLinePts`, `HorizontalLine`, `refinedDir`,
  `RefinedDirection`, `card_heisenbergN`, `card_spatialDirections`, `card_refinedDirection`,
  `refinedMaximalOp`, `richDirections`.
- Section 1.4, Definition 1.5 (`def:critical-exponent`, `eq:four-functionals`, `eq:Phi`):
  `admissibleExponents`, `criticalExponent`, `tildeCriticalExponent`, `phi1`–`phi4`,
  `criticalPhase`.
- Section 2, Lemma 2.1 (`lem:line-geometry`) and selector formulas (`eq:selector`,
  `eq:selector-dominated`, `eq:max-selector`): `linesThroughPointEquiv`, `card_linesThroughPoint`,
  `refinedDir_injOn_linesThroughPoint`, `subsingleton_linesThroughPair`, `Selector`, `selectorOp`,
  `norm_selectorOp_le_refinedMaximalOp`, `exists_maximizing_selector`.
- Section 4.1, Lemma 4.1 (`eq:affine-chart-directions`, `lem:normalized-horizontal-lines`,
  `eq:affine-chart-cardinality`, `eq:normalized-rich-vectors`, `eq:normalized-rich-cardinality`):
  `affineChartDirections`, `affineChartEquiv`, `card_affineChartDirections`, `normalizedLinePts`,
  `normalizedLineEquiv`, `normalizedRichVectors`, `card_normalizedRichVectors_eq`.
-/

public section

namespace Papers.arxiv_2608_14059

open scoped ENNReal LinearAlgebra.Projectivization

/-! ### Horizontal symplectic vector space -/

/-- Horizontal vector space $\mathbb{F}^n \times \mathbb{F}^n$ of $\mathbb{H}_n(\mathbb{F})$. -/
abbrev HorizontalSpace (n : ℕ) (𝔽 : Type*) : Type _ := (Fin n → 𝔽) × (Fin n → 𝔽)

/-- Standard symplectic form $\sigma((x, y), (x', y')) = x \cdot y' - y \cdot x'$. -/
def symplecticForm (n : ℕ) (𝔽 : Type*) [CommRing 𝔽] :
    LinearMap.BilinForm 𝔽 (HorizontalSpace n 𝔽) :=
  LinearMap.mk₂ 𝔽 (fun z z' ↦ z.1 ⬝ᵥ z'.2 - z.2 ⬝ᵥ z'.1)
    (fun z₁ z₂ z' ↦ by simp only [Prod.fst_add, Prod.snd_add, add_dotProduct]; ring)
    (fun c z z' ↦ by simp only [Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]; ring)
    (fun z z₁ z₂ ↦ by simp only [Prod.fst_add, Prod.snd_add, dotProduct_add]; ring)
    (fun c z z' ↦ by simp only [Prod.smul_fst, Prod.smul_snd, dotProduct_smul, smul_eq_mul]; ring)

section SymplecticCommRing
variable {n : ℕ} {𝔽 : Type*} [CommRing 𝔽]

/-- Explicit formula for `symplecticForm` in terms of coordinate dot products. -/
@[simp] theorem symplecticForm_apply (z z' : HorizontalSpace n 𝔽) :
    symplecticForm n 𝔽 z z' = z.1 ⬝ᵥ z'.2 - z.2 ⬝ᵥ z'.1 := by rfl

/-- The standard symplectic form on `HorizontalSpace n 𝔽` is alternating. -/
theorem symplecticForm_isAlt : (symplecticForm n 𝔽).IsAlt := fun z ↦ by simp [dotProduct_comm]

/-- Any horizontal vector is isotropic under `symplecticForm`. -/
@[simp high] theorem symplecticForm_self (z : HorizontalSpace n 𝔽) :
    symplecticForm n 𝔽 z z = 0 := symplecticForm_isAlt z

/-- Skew-symmetry of `symplecticForm`. -/
theorem symplecticForm_swap (z z' : HorizontalSpace n 𝔽) :
    symplecticForm n 𝔽 z z' = -symplecticForm n 𝔽 z' z := by
  simp only [symplecticForm_apply, dotProduct_comm z'.1 z.2, dotProduct_comm z'.2 z.1]; ring

private theorem eq_zero_of_forall_symplecticForm_left {z : HorizontalSpace n 𝔽}
    (hz : ∀ w : HorizontalSpace n 𝔽, symplecticForm n 𝔽 z w = 0) : z = 0 := by
  ext i
  · simpa using hz (0, Pi.single i 1)
  · have h := hz (Pi.single i 1, 0)
    simp only [symplecticForm_apply, dotProduct_zero, dotProduct_single, mul_one, zero_sub,
      neg_eq_zero] at h
    exact h

/-- Noncomputable `Fintype` instance on symplectic affine hyperplanes. -/
noncomputable instance instFintypeSymplecticHyperplane [Fintype 𝔽]
    (w : HorizontalSpace n 𝔽) (c : 𝔽) :
    Fintype {ρ : HorizontalSpace n 𝔽 // symplecticForm n 𝔽 ρ w = c} := Fintype.ofFinite _

end SymplecticCommRing

/-- Cardinality of `HorizontalSpace n 𝔽` over a finite type `𝔽`. -/
theorem card_horizontalSpace {n : ℕ} {𝔽 : Type*} [Fintype 𝔽] :
    Fintype.card (HorizontalSpace n 𝔽) = Fintype.card 𝔽 ^ (2 * n) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add, two_mul]

section SymplecticField
variable {n : ℕ} {𝔽 : Type*} [Field 𝔽]

/-- Over a field, `symplecticForm` is nondegenerate (both left- and right-separating). -/
theorem symplecticForm_nondegenerate : (symplecticForm n 𝔽).Nondegenerate :=
  ⟨fun _ hz ↦ eq_zero_of_forall_symplecticForm_left hz, fun _ hw ↦
    eq_zero_of_forall_symplecticForm_left fun z ↦ by rw [symplecticForm_swap, hw z, neg_zero]⟩

/-- For `w ≠ 0` and `c : 𝔽`, the functional `z ↦ symplecticForm n 𝔽 z w` attains `c`. -/
theorem exists_symplecticForm_eq {w : HorizontalSpace n 𝔽} (hw : w ≠ 0) (c : 𝔽) :
    ∃ z : HorizontalSpace n 𝔽, symplecticForm n 𝔽 z w = c := by
  have hex : ∃ z₀ : HorizontalSpace n 𝔽, symplecticForm n 𝔽 z₀ w ≠ 0 := by
    by_contra! h0; exact hw (symplecticForm_nondegenerate.2 w h0)
  rcases hex with ⟨z₀, hz₀⟩
  refine ⟨(c * (symplecticForm n 𝔽 z₀ w)⁻¹) • z₀, ?_⟩
  rw [LinearMap.map_smul₂, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hz₀, mul_one]

/-- Vector-space dimension of `HorizontalSpace n 𝔽` over a field `𝔽`. -/
theorem finrank_horizontalSpace : Module.finrank 𝔽 (HorizontalSpace n 𝔽) = 2 * n := by
  rw [Module.finrank_prod, Module.finrank_fin_fun, two_mul]

/-- Every symplectic affine hyperplane with `w ≠ 0` has cardinality `|𝔽| ^ (2 * n - 1)`. -/
theorem card_symplecticHyperplane [Fintype 𝔽] {w : HorizontalSpace n 𝔽} (hw : w ≠ 0) (c : 𝔽) :
    Fintype.card {ρ : HorizontalSpace n 𝔽 // symplecticForm n 𝔽 ρ w = c} =
      Fintype.card 𝔽 ^ (2 * n - 1) := by
  classical
  have hn : 1 ≤ n := by
    by_contra! hn0; obtain rfl : n = 0 := Nat.lt_one_iff.mp hn0; exact hw (Subsingleton.elim w 0)
  obtain ⟨u₀, hu₀⟩ := exists_symplecticForm_eq hw 1
  obtain ⟨ρ₀, hρ₀⟩ := exists_symplecticForm_eq hw c
  let φ : HorizontalSpace n 𝔽 →ₗ[𝔽] 𝔽 := (symplecticForm n 𝔽).flip w
  have hφu : φ u₀ = 1 := hu₀
  have hφρ : φ ρ₀ = c := hρ₀
  let eSplit : HorizontalSpace n 𝔽 ≃ {v : HorizontalSpace n 𝔽 // φ v = 0} × 𝔽 :=
    { toFun := fun z ↦ (⟨z - φ z • u₀, by simp [hφu]⟩, φ z)
      invFun := fun vs ↦ vs.1.1 + vs.2 • u₀
      left_inv := fun z ↦ sub_add_cancel z (φ z • u₀)
      right_inv := fun ⟨⟨v, hv⟩, s⟩ ↦ by
        have hsum : φ (v + s • u₀) = s := by simp [hv, hφu]
        exact Prod.ext (Subtype.ext (by simp [hsum])) hsum }
  let eTrans : {v : HorizontalSpace n 𝔽 // φ v = 0} ≃
      {ρ : HorizontalSpace n 𝔽 // symplecticForm n 𝔽 ρ w = c} :=
    { toFun := fun v ↦ ⟨ρ₀ + v.1, by change φ (ρ₀ + v.1) = c; simp [hφρ, v.2]⟩
      invFun := fun ρ ↦ ⟨ρ.1 - ρ₀, by have hρ : φ ρ.1 = c := ρ.2; simp [hρ, hφρ]⟩
      left_inv := fun v ↦ Subtype.ext (add_sub_cancel_left ρ₀ v.1)
      right_inv := fun ρ ↦ Subtype.ext (add_sub_cancel ρ₀ ρ.1) }
  have hker : Fintype.card {v : HorizontalSpace n 𝔽 // φ v = 0} * Fintype.card 𝔽 =
      Fintype.card 𝔽 ^ (2 * n - 1) * Fintype.card 𝔽 := by
    rw [← Fintype.card_prod, ← Fintype.card_congr eSplit, card_horizontalSpace, ← pow_succ]
    congr 2; lia
  rw [← Fintype.card_congr eTrans]
  exact Nat.mul_right_cancel Fintype.card_pos hker

end SymplecticField

/-! ### Finite Heisenberg group -/

/-- The Heisenberg group $\mathbb{H}_n(\mathbb{F}) = (\mathbb{F}^n \times \mathbb{F}^n) \times
\mathbb{F}$. -/
@[ext]
structure HeisenbergN (n : ℕ) (𝔽 : Type*) where
  /-- Horizontal coordinate in $\mathbb{F}^n \times \mathbb{F}^n$. -/
  z : HorizontalSpace n 𝔽
  /-- Central coordinate in $\mathbb{F}$. -/
  t : 𝔽
  deriving DecidableEq

/-- Canonical bijection between `HeisenbergN n 𝔽` and `HorizontalSpace n 𝔽 × 𝔽`. -/
def equivProd {n : ℕ} {𝔽 : Type*} : HeisenbergN n 𝔽 ≃ HorizontalSpace n 𝔽 × 𝔽 :=
  ⟨fun p ↦ (p.z, p.t), fun q ↦ ⟨q.1, q.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Coordinate projection of `equivProd`. -/
@[simp] theorem equivProd_apply {n : ℕ} {𝔽 : Type*} (p : HeisenbergN n 𝔽) :
    equivProd p = (p.z, p.t) := by rfl

/-- Inverse coordinate map of `equivProd`. -/
@[simp] theorem equivProd_symm_apply {n : ℕ} {𝔽 : Type*} (q : HorizontalSpace n 𝔽 × 𝔽) :
    equivProd.symm q = ⟨q.1, q.2⟩ := by rfl

/-- Default origin element of `HeisenbergN n 𝔽` when `𝔽` has a zero. -/
instance instInhabitedHeisenbergN {n : ℕ} {𝔽 : Type*} [Zero 𝔽] : Inhabited (HeisenbergN n 𝔽) :=
  ⟨⟨0, 0⟩⟩

/-- `Fintype` structure on `HeisenbergN n 𝔽` induced by `equivProd`. -/
instance instFintypeHeisenbergN {n : ℕ} {𝔽 : Type*} [Fintype 𝔽] : Fintype (HeisenbergN n 𝔽) :=
  Fintype.ofEquiv _ equivProd.symm

/-- `Finite` structure on `HeisenbergN n 𝔽` induced by `equivProd`. -/
instance instFiniteHeisenbergN {n : ℕ} {𝔽 : Type*} [Finite 𝔽] : Finite (HeisenbergN n 𝔽) :=
  Finite.of_equiv _ equivProd.symm

section HeisenbergCommRing
variable {n : ℕ} {𝔽 : Type*} [CommRing 𝔽]

/-- Heisenberg group multiplication $(z, t) \cdot (z', t') = (z + z', t + t' + \sigma(z, z'))$. -/
instance instMulHeisenbergN : Mul (HeisenbergN n 𝔽) :=
  ⟨fun p p' ↦ ⟨p.z + p'.z, p.t + p'.t + symplecticForm n 𝔽 p.z p'.z⟩⟩

/-- Identity element $(0, 0)$ of `HeisenbergN n 𝔽`. -/
instance instOneHeisenbergN : One (HeisenbergN n 𝔽) := ⟨⟨0, 0⟩⟩

/-- Inverse $(z, t)^{-1} = (-z, -t)$ in `HeisenbergN n 𝔽`. -/
instance instInvHeisenbergN : Inv (HeisenbergN n 𝔽) := ⟨fun p ↦ ⟨-p.z, -p.t⟩⟩

/-- Horizontal coordinate of a Heisenberg product. -/
@[simp] theorem mul_z (p p' : HeisenbergN n 𝔽) : (p * p').z = p.z + p'.z := by rfl

/-- Central coordinate of a Heisenberg product. -/
@[simp] theorem mul_t (p p' : HeisenbergN n 𝔽) :
    (p * p').t = p.t + p'.t + symplecticForm n 𝔽 p.z p'.z := by rfl

/-- Horizontal coordinate of the identity in `HeisenbergN n 𝔽`. -/
@[simp] theorem one_z : (1 : HeisenbergN n 𝔽).z = 0 := by rfl

/-- Central coordinate of the identity in `HeisenbergN n 𝔽`. -/
@[simp] theorem one_t : (1 : HeisenbergN n 𝔽).t = 0 := by rfl

/-- Horizontal coordinate of an inverse in `HeisenbergN n 𝔽`. -/
@[simp] theorem inv_z (p : HeisenbergN n 𝔽) : p⁻¹.z = -p.z := by rfl

/-- Central coordinate of an inverse in `HeisenbergN n 𝔽`. -/
@[simp] theorem inv_t (p : HeisenbergN n 𝔽) : p⁻¹.t = -p.t := by rfl

/-- Group structure on `HeisenbergN n 𝔽`. -/
instance instGroupHeisenbergN : Group (HeisenbergN n 𝔽) where
  mul_assoc p q r := HeisenbergN.ext (by simp [add_assoc])
    (by simp only [mul_t, mul_z, LinearMap.BilinForm.add_left, LinearMap.BilinForm.add_right]; ring)
  one_mul p := HeisenbergN.ext (by simp) (by simp)
  mul_one p := HeisenbergN.ext (by simp) (by simp)
  inv_mul_cancel p := HeisenbergN.ext (by simp) (by simp)

/-- Right multiplication by `⟨s • w, 0⟩` displaces `p` along the horizontal line along `w`. -/
theorem mul_horizontal_zero (p : HeisenbergN n 𝔽) (s : 𝔽) (w : HorizontalSpace n 𝔽) :
    p * ⟨s • w, 0⟩ = ⟨p.z + s • w, p.t + s * symplecticForm n 𝔽 p.z w⟩ :=
  HeisenbergN.ext (by simp) (by simp)

end HeisenbergCommRing

/-- Cardinality $|\mathbb{H}_n(\mathbb{F})| = |\mathbb{F}|^{2n+1}$ of `HeisenbergN n 𝔽`. -/
theorem card_heisenbergN {n : ℕ} {𝔽 : Type*} [Fintype 𝔽] :
    Fintype.card (HeisenbergN n 𝔽) = Fintype.card 𝔽 ^ (2 * n + 1) := by
  rw [Fintype.card_congr equivProd, Fintype.card_prod, card_horizontalSpace, pow_succ]

/-- For $n \ge 1$ and odd $|\mathbb{F}|$, $\mathbb{H}_n(\mathbb{F})$ is non-abelian. -/
theorem exists_mul_comm_ne {n : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    (hn : 1 ≤ n) (hq : Odd (Fintype.card 𝔽)) :
    ∃ p p' : HeisenbergN n 𝔽, p * p' ≠ p' * p := by
  let i₀ : Fin n := ⟨0, hn⟩
  let p : HeisenbergN n 𝔽 := ⟨(Pi.single i₀ 1, 0), 0⟩
  let p' : HeisenbergN n 𝔽 := ⟨(0, Pi.single i₀ 1), 0⟩
  refine ⟨p, p', fun hEq ↦ ?_⟩
  have hchar : ringChar 𝔽 ≠ 2 := fun h2 ↦
    Nat.not_even_iff_odd.mpr hq (Nat.even_iff.mpr (FiniteField.even_card_of_char_two h2))
  have ht : (p * p').t = (p' * p).t := congrArg HeisenbergN.t hEq
  simp only [p, p', mul_t, symplecticForm_apply, dotProduct_zero, single_dotProduct,
    Pi.single_eq_same, one_mul, sub_zero, zero_sub, zero_add] at ht
  exact Ring.neg_one_ne_one_of_char_ne_two hchar ht.symm

/-! ### Projective spatial directions, refined directions, and affine chart -/

/-- Space $\mathcal{D}_n = \{[w : c] \in \mathbb{P}(\mathbb{F}^{2n} \times \mathbb{F}) : w \neq 0\}$
of refined directions. -/
abbrev RefinedDirection (n : ℕ) (𝔽 : Type*) [Field 𝔽] : Type _ :=
  {ϑ : ℙ 𝔽 (HorizontalSpace n 𝔽 × 𝔽) // ϑ.rep.1 ≠ 0}

section RefinedDirectionField
variable {n : ℕ} {𝔽 : Type*} [Field 𝔽]

/-- Classical `DecidableEq` instance on `RefinedDirection n 𝔽`. -/
noncomputable scoped instance instDecidableEqRefinedDirection :
    DecidableEq (RefinedDirection n 𝔽) :=
  Classical.decEq _

/-- Construct $[w : c] \in \mathcal{D}_n$ from $w \neq 0$ and $c \in \mathbb{F}$. -/
noncomputable def mkRefinedDirection {w : HorizontalSpace n 𝔽} (hw : w ≠ 0) (c : 𝔽) :
    RefinedDirection n 𝔽 :=
  ⟨Projectivization.mk 𝔽 (w, c) (fun h ↦ hw (congrArg Prod.fst h)), by
    obtain ⟨a, ha⟩ :=
      Projectivization.exists_smul_eq_mk_rep 𝔽 (w, c) (fun h ↦ hw (congrArg Prod.fst h))
    rw [← congrArg Prod.fst ha, Units.smul_def]; exact smul_ne_zero a.ne_zero hw⟩

/-- Underlying projective point of `mkRefinedDirection hw c`. -/
@[simp] theorem coe_mkRefinedDirection {w : HorizontalSpace n 𝔽} (hw : w ≠ 0) (c : 𝔽) :
    (mkRefinedDirection hw c).1 =
      Projectivization.mk 𝔽 (w, c) (fun h ↦ hw (congrArg Prod.fst h)) := by rfl

/-- Homogeneous-coordinate equality criterion for refined directions $[w : c] = [w' : c']$. -/
theorem mkRefinedDirection_eq_iff {w w' : HorizontalSpace n 𝔽} (hw : w ≠ 0) (hw' : w' ≠ 0)
    {c c' : 𝔽} : mkRefinedDirection hw c = mkRefinedDirection hw' c' ↔
      ∃ a : 𝔽ˣ, (a : 𝔽) • w' = w ∧ (a : 𝔽) * c' = c := by
  rw [Subtype.ext_iff, coe_mkRefinedDirection, coe_mkRefinedDirection,
    Projectivization.mk_eq_mk_iff]
  exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, congrArg Prod.fst ha, congrArg Prod.snd ha⟩,
    fun ⟨a, hwEq, hcEq⟩ ↦ ⟨a, Prod.ext hwEq hcEq⟩⟩

/-- Every refined direction admits homogeneous coordinates $[w : c]$ with $w \neq 0$. -/
theorem exists_rep_refinedDirection (ϑ : RefinedDirection n 𝔽) :
    ∃ (w : HorizontalSpace n 𝔽) (hw : w ≠ 0) (c : 𝔽), ϑ = mkRefinedDirection hw c :=
  ⟨ϑ.1.rep.1, ϑ.2, ϑ.1.rep.2,
    Subtype.ext <| (Projectivization.mk_rep ϑ.1).symm.trans (coe_mkRefinedDirection _ _).symm⟩

end RefinedDirectionField

private theorem sum_geom_lt_pow {q m : ℕ} (hq : 2 ≤ q) :
    ∑ i ∈ Finset.range m, q ^ i < q ^ m := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    exact (Nat.add_lt_add_right ih (q ^ k)).trans_le
      ((mul_two (q ^ k)).symm ▸ Nat.mul_le_mul_left (q ^ k) hq)

section FiniteFieldGeometry
variable {n : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]

/-- Noncomputable `Fintype` instance on `ℙ 𝔽 (HorizontalSpace n 𝔽)`. -/
noncomputable scoped instance instFintypeSpatialDirections : Fintype (ℙ 𝔽 (HorizontalSpace n 𝔽)) :=
  Fintype.ofFinite _

/-- Noncomputable `Fintype` instance on `ℙ 𝔽 (HorizontalSpace n 𝔽 × 𝔽)`. -/
noncomputable scoped instance instFintypeAmbientProjectivization :
    Fintype (ℙ 𝔽 (HorizontalSpace n 𝔽 × 𝔽)) := Fintype.ofFinite _

/-- Noncomputable `Fintype` instance on `RefinedDirection n 𝔽`. -/
noncomputable scoped instance instFintypeRefinedDirection : Fintype (RefinedDirection n 𝔽) :=
  Fintype.ofFinite _

/-- Exact cardinality of the projective space of spatial directions. -/
theorem card_spatialDirections : Fintype.card (ℙ 𝔽 (HorizontalSpace n 𝔽)) =
    ∑ i ∈ Finset.range (2 * n), Fintype.card 𝔽 ^ i := by
  simpa only [Nat.card_eq_fintype_card] using
    Projectivization.card_of_finrank 𝔽 (HorizontalSpace n 𝔽) finrank_horizontalSpace

/-- Lower bound $|\mathbb{F}|^{2n-1} \le |\mathbb{P}^{2n-1}(\mathbb{F})|$ for $n \ge 1$. -/
theorem pow_le_card_spatialDirections (hn : 1 ≤ n) :
    Fintype.card 𝔽 ^ (2 * n - 1) ≤ Fintype.card (ℙ 𝔽 (HorizontalSpace n 𝔽)) := by
  rw [card_spatialDirections]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.mpr (by lia))

/-- Upper bound $|\mathbb{P}^{2n-1}(\mathbb{F})| \le 2 |\mathbb{F}|^{2n-1}$ for $n \ge 1$. -/
theorem card_spatialDirections_le_two_mul (hn : 1 ≤ n) :
    Fintype.card (ℙ 𝔽 (HorizontalSpace n 𝔽)) ≤ 2 * Fintype.card 𝔽 ^ (2 * n - 1) := by
  have h2n : 2 * n - 1 + 1 = 2 * n := Nat.sub_add_cancel (by lia)
  have hq : 2 ≤ Fintype.card 𝔽 := Fintype.one_lt_card
  conv_lhs => rw [card_spatialDirections, ← h2n, Finset.sum_range_succ]
  rw [two_mul (Fintype.card 𝔽 ^ (2 * n - 1))]
  exact Nat.add_le_add_right (sum_geom_lt_pow hq).le (Fintype.card 𝔽 ^ (2 * n - 1))

/-- Exact cardinality $|\mathcal{D}_n| = \sum_{i=1}^{2n} |\mathbb{F}|^i$. -/
theorem card_refinedDirection : Fintype.card (RefinedDirection n 𝔽) =
    ∑ i ∈ Finset.Icc 1 (2 * n), Fintype.card 𝔽 ^ i := by
  classical
  have hv0 : ((0 : HorizontalSpace n 𝔽), (1 : 𝔽)) ≠ 0 := fun h ↦ one_ne_zero (congrArg Prod.snd h)
  let vertPt : ℙ 𝔽 (HorizontalSpace n 𝔽 × 𝔽) := Projectivization.mk 𝔽 (0, 1) hv0
  have hvert_rep : vertPt.rep.1 = 0 := by
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep 𝔽 (0, 1) hv0
    simpa using (congrArg Prod.fst ha).symm
  have hvert_iff : ∀ ϑ : ℙ 𝔽 (HorizontalSpace n 𝔽 × 𝔽), ϑ.rep.1 = 0 ↔ ϑ = vertPt := fun ϑ ↦
    ⟨fun h0 ↦ by
      have h2 : ϑ.rep.2 ≠ 0 := fun h20 ↦ ϑ.rep_ne_zero (Prod.ext h0 h20)
      rw [← Projectivization.mk_rep ϑ, Projectivization.mk_eq_mk_iff]
      exact ⟨Units.mk0 ϑ.rep.2 h2, Prod.ext (by simp [h0]) (by simp)⟩,
     fun hEq ↦ hEq ▸ hvert_rep⟩
  let eDecomp : RefinedDirection n 𝔽 ⊕ Unit ≃ ℙ 𝔽 (HorizontalSpace n 𝔽 × 𝔽) :=
    { toFun := Sum.elim Subtype.val (fun _ ↦ vertPt)
      invFun := fun ϑ ↦ if h : ϑ.rep.1 = 0 then Sum.inr () else Sum.inl ⟨ϑ, h⟩
      left_inv := by
        rintro (⟨ϑ, hϑ⟩ | ⟨⟩)
        · simp [hϑ]
        · simp [hvert_rep]
      right_inv := fun ϑ ↦ by
        dsimp only; split_ifs with h
        · exact ((hvert_iff ϑ).mp h).symm
        · rfl }
  have hfinrank : Module.finrank 𝔽 (HorizontalSpace n 𝔽 × 𝔽) = 2 * n + 1 := by
    rw [Module.finrank_prod, finrank_horizontalSpace, Module.finrank_self]
  have hAmb : Fintype.card (ℙ 𝔽 (HorizontalSpace n 𝔽 × 𝔽)) =
      ∑ i ∈ Finset.range (2 * n + 1), Fintype.card 𝔽 ^ i := by
    simpa only [Nat.card_eq_fintype_card] using
      Projectivization.card_of_finrank 𝔽 (HorizontalSpace n 𝔽 × 𝔽) hfinrank
  have hRange : Finset.range (2 * n + 1) = insert 0 (Finset.Icc 1 (2 * n)) := by
    ext i; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; lia
  have hSum : Fintype.card (RefinedDirection n 𝔽) + 1 =
      (∑ i ∈ Finset.Icc 1 (2 * n), Fintype.card 𝔽 ^ i) + 1 := by
    calc
      Fintype.card (RefinedDirection n 𝔽) + 1
        = Fintype.card (RefinedDirection n 𝔽 ⊕ Unit) := by simp
      _ = Fintype.card (ℙ 𝔽 (HorizontalSpace n 𝔽 × 𝔽)) := Fintype.card_congr eDecomp
      _ = ∑ i ∈ Finset.range (2 * n + 1), Fintype.card 𝔽 ^ i := hAmb
      _ = (∑ i ∈ Finset.Icc 1 (2 * n), Fintype.card 𝔽 ^ i) + 1 := by
        rw [hRange, Finset.sum_insert (by simp), pow_zero, add_comm]
  exact Nat.add_right_cancel hSum

/-- Lower bound $|\mathbb{F}|^{2n} \le |\mathcal{D}_n|$ for $n \ge 1$. -/
theorem pow_le_card_refinedDirection (hn : 1 ≤ n) :
    Fintype.card 𝔽 ^ (2 * n) ≤ Fintype.card (RefinedDirection n 𝔽) := by
  rw [card_refinedDirection]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_Icc.mpr ⟨by lia, le_rfl⟩)

/-- Strict upper bound $|\mathcal{D}_n| < 2 |\mathbb{F}|^{2n}$ for $n \ge 1$. -/
theorem card_refinedDirection_lt_two_mul (hn : 1 ≤ n) :
    Fintype.card (RefinedDirection n 𝔽) < 2 * Fintype.card 𝔽 ^ (2 * n) := by
  have hIcc : Finset.Icc 1 (2 * n) = insert (2 * n) (Finset.Icc 1 (2 * n - 1)) := by
    ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; lia
  have hnotMem : 2 * n ∉ Finset.Icc 1 (2 * n - 1) := by simp only [Finset.mem_Icc]; lia
  have hsub : Finset.Icc 1 (2 * n - 1) ⊆ Finset.range (2 * n) := fun i hi ↦ by
    simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; lia
  have hq : 2 ≤ Fintype.card 𝔽 := Fintype.one_lt_card
  rw [card_refinedDirection, hIcc, Finset.sum_insert hnotMem, two_mul (Fintype.card 𝔽 ^ (2 * n))]
  exact Nat.add_lt_add_left
    ((Finset.sum_le_sum_of_subset hsub).trans_lt (sum_geom_lt_pow hq)) (Fintype.card 𝔽 ^ (2 * n))

end FiniteFieldGeometry

/-- The affine chart $\mathcal{D}_n^{\mathrm{aff}} = \{[\xi : c] \in \mathcal{D}_n : c \neq 0\}$. -/
noncomputable def affineChartDirections (n : ℕ) (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] :
    Finset (RefinedDirection n 𝔽) := by
  classical exact Finset.univ.filter fun ϑ ↦ ϑ.1.rep.2 ≠ 0

/-- Membership characterization for `affineChartDirections` in terms of representatives. -/
theorem mem_affineChartDirections_iff {n : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]
    {ϑ : RefinedDirection n 𝔽} : ϑ ∈ affineChartDirections n 𝔽 ↔ ϑ.1.rep.2 ≠ 0 := by
  classical simp [affineChartDirections]

/-- Homogeneous-coordinate criterion $[w : c] \in \mathcal{D}_n^{\mathrm{aff}} \iff c \neq 0$. -/
@[simp] theorem mem_affineChartDirections_mkRefinedDirection {n : ℕ} {𝔽 : Type*}
    [Field 𝔽] [Fintype 𝔽] {w : HorizontalSpace n 𝔽} (hw : w ≠ 0) {c : 𝔽} :
    mkRefinedDirection hw c ∈ affineChartDirections n 𝔽 ↔ c ≠ 0 := by
  rw [mem_affineChartDirections_iff]
  obtain ⟨a, ha⟩ :=
    Projectivization.exists_smul_eq_mk_rep 𝔽 (w, c) (fun h ↦ hw (congrArg Prod.fst h))
  have h2 : (a : 𝔽) * c = (mkRefinedDirection hw c).1.rep.2 := congrArg Prod.snd ha
  rw [← h2, mul_ne_zero_iff]
  exact and_iff_right a.ne_zero

/-- Bijection $w \mapsto [w : 1]$ from $V \setminus \{0\}$ onto $\mathcal{D}_n^{\mathrm{aff}}$. -/
noncomputable def affineChartEquiv (n : ℕ) (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] :
    {w : HorizontalSpace n 𝔽 // w ≠ 0} ≃
      {ϑ : RefinedDirection n 𝔽 // ϑ ∈ affineChartDirections n 𝔽} where
  toFun w :=
    ⟨mkRefinedDirection w.2 1, (mem_affineChartDirections_mkRefinedDirection w.2).mpr one_ne_zero⟩
  invFun ϑ :=
    ⟨(ϑ.1.1.rep.2)⁻¹ • ϑ.1.1.rep.1,
      smul_ne_zero (inv_ne_zero (mem_affineChartDirections_iff.mp ϑ.2)) ϑ.1.2⟩
  left_inv := fun ⟨w, hw⟩ ↦ by
    apply Subtype.ext; dsimp only
    obtain ⟨a, ha⟩ :=
      Projectivization.exists_smul_eq_mk_rep 𝔽 (w, (1 : 𝔽)) (fun h ↦ hw (congrArg Prod.fst h))
    have h1 : (a : 𝔽) • w = (mkRefinedDirection hw 1).1.rep.1 := congrArg Prod.fst ha
    have h2 : (a : 𝔽) = (mkRefinedDirection hw 1).1.rep.2 := by
      simpa [Units.smul_def] using congrArg Prod.snd ha
    rw [← h1, ← h2, inv_smul_smul₀ a.ne_zero]
  right_inv := fun ⟨ϑ, hϑ⟩ ↦ by
    apply Subtype.ext; dsimp only
    have hc : ϑ.1.rep.2 ≠ 0 := mem_affineChartDirections_iff.mp hϑ
    have hrep : ϑ = mkRefinedDirection ϑ.2 ϑ.1.rep.2 :=
      Subtype.ext <| (Projectivization.mk_rep ϑ.1).symm.trans (coe_mkRefinedDirection _ _).symm
    conv_rhs => rw [hrep]
    exact (mkRefinedDirection_eq_iff _ _).mpr
      ⟨(Units.mk0 ϑ.1.rep.2 hc)⁻¹, by simp, inv_mul_cancel₀ hc⟩

section AffineAndLinePts
variable {n : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]

/-- Evaluation formula for `affineChartEquiv`. -/
@[simp] theorem affineChartEquiv_apply (w : {w : HorizontalSpace n 𝔽 // w ≠ 0}) :
    (affineChartEquiv n 𝔽 w).1 = mkRefinedDirection w.2 1 := by rfl

/-- Cardinality $|\mathcal{D}_n^{\mathrm{aff}}| = |\mathbb{F}|^{2n} - 1$. -/
theorem card_affineChartDirections :
    (affineChartDirections n 𝔽).card = Fintype.card 𝔽 ^ (2 * n) - 1 := by
  classical
  have h0 : Fintype.card {x : HorizontalSpace n 𝔽 // x = 0} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨0, rfl⟩, fun x ↦ Subtype.ext x.2⟩
  rw [← Fintype.card_coe, ← Fintype.card_congr (affineChartEquiv n 𝔽),
    Fintype.card_subtype_compl, h0, card_horizontalSpace]

/-! ### Horizontal lines, refined-direction map, and line incidence geometry -/

/-- Point set $L_{p, w} = \{(z_0 + s w, t_0 + s \sigma(z_0, w)) : s \in \mathbb{F}\}$. -/
noncomputable def horizontalLinePts (p : HeisenbergN n 𝔽) (w : HorizontalSpace n 𝔽) :
    Finset (HeisenbergN n 𝔽) := by
  classical exact Finset.univ.image fun s : 𝔽 ↦ ⟨p.z + s • w, p.t + s * symplecticForm n 𝔽 p.z w⟩

/-- Membership criterion for `horizontalLinePts p w`. -/
@[simp] theorem mem_horizontalLinePts_iff {p q : HeisenbergN n 𝔽} {w : HorizontalSpace n 𝔽} :
    q ∈ horizontalLinePts p w ↔
      ∃ s : 𝔽, q = ⟨p.z + s • w, p.t + s * symplecticForm n 𝔽 p.z w⟩ := by
  classical simp only [horizontalLinePts, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

/-- Every base point $p$ lies on `horizontalLinePts p w`. -/
theorem self_mem_horizontalLinePts (p : HeisenbergN n 𝔽) (w : HorizontalSpace n 𝔽) :
    p ∈ horizontalLinePts p w :=
  mem_horizontalLinePts_iff.mpr ⟨0, HeisenbergN.ext (by simp) (by simp)⟩

/-- Every horizontal line with nonzero spatial direction $w$ contains $|\mathbb{F}|$ points. -/
theorem card_horizontalLinePts (p : HeisenbergN n 𝔽) {w : HorizontalSpace n 𝔽} (hw : w ≠ 0) :
    (horizontalLinePts p w).card = Fintype.card 𝔽 := by
  classical
  unfold horizontalLinePts
  rw [Finset.card_image_of_injective, Finset.card_univ]
  intro s₁ s₂ hs
  have hsub : (s₁ - s₂) • w = 0 := by
    rw [sub_smul, sub_eq_zero]; exact add_left_cancel (congrArg HeisenbergN.z hs)
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hw)

/-- Equality criterion for horizontal lines $L_{p, w} = L_{p', w'}$ with $w, w' \neq 0$. -/
theorem horizontalLinePts_eq_iff {p p' : HeisenbergN n 𝔽} {w w' : HorizontalSpace n 𝔽}
    (hw : w ≠ 0) (hw' : w' ≠ 0) :
    horizontalLinePts p w = horizontalLinePts p' w' ↔
      p' ∈ horizontalLinePts p w ∧ ∃ a : 𝔽ˣ, (a : 𝔽) • w = w' := by
  constructor
  · intro hEq
    have hp' : p' ∈ horizontalLinePts p w := hEq ▸ self_mem_horizontalLinePts p' w'
    have hq₁ : (⟨p'.z + (1 : 𝔽) • w', p'.t + 1 * symplecticForm n 𝔽 p'.z w'⟩ : HeisenbergN n 𝔽) ∈
        horizontalLinePts p w := by rw [hEq, mem_horizontalLinePts_iff]; exact ⟨1, rfl⟩
    rcases mem_horizontalLinePts_iff.mp hp' with ⟨s₀, hp'Eq⟩
    rcases mem_horizontalLinePts_iff.mp hq₁ with ⟨s₁, hq₁Eq⟩
    have hz : (s₁ - s₀) • w = w' := by
      have hz' : p'.z + (1 : 𝔽) • w' = p.z + s₁ • w := congrArg HeisenbergN.z hq₁Eq
      rw [congrArg HeisenbergN.z hp'Eq, one_smul, add_assoc] at hz'
      rw [sub_smul, ← add_left_cancel hz', add_sub_cancel_left]
    have hmk : Projectivization.mk 𝔽 w' hw' = Projectivization.mk 𝔽 w hw :=
      (Projectivization.mk_eq_mk_iff' 𝔽 w' w hw' hw).mpr ⟨s₁ - s₀, hz⟩
    exact ⟨hp', (Projectivization.mk_eq_mk_iff 𝔽 w' w hw' hw).mp hmk⟩
  · rintro ⟨hp', ⟨a, rfl⟩⟩
    rcases mem_horizontalLinePts_iff.mp hp' with ⟨s₀, rfl⟩
    have hσ : symplecticForm n 𝔽 (p.z + s₀ • w) ((a : 𝔽) • w) =
        (a : 𝔽) * symplecticForm n 𝔽 p.z w := by
      rw [LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left,
        LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right, symplecticForm_self,
        mul_zero, mul_zero, add_zero]
    ext q; simp only [mem_horizontalLinePts_iff]
    constructor
    · rintro ⟨s, rfl⟩
      refine ⟨(s - s₀) * (a : 𝔽)⁻¹, HeisenbergN.ext ?_ ?_⟩
      · dsimp only
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ a.ne_zero, mul_one, add_assoc, ← add_smul,
          add_sub_cancel]
      · dsimp only; rw [hσ]
        calc
          p.t + s * symplecticForm n 𝔽 p.z w
            = p.t + s₀ * symplecticForm n 𝔽 p.z w +
                (s - s₀) * ((a : 𝔽)⁻¹ * (a : 𝔽)) * symplecticForm n 𝔽 p.z w := by
              rw [inv_mul_cancel₀ a.ne_zero, mul_one]; ring
          _ = p.t + s₀ * symplecticForm n 𝔽 p.z w +
                (s - s₀) * (a : 𝔽)⁻¹ * ((a : 𝔽) * symplecticForm n 𝔽 p.z w) := by ring
    · rintro ⟨s', rfl⟩
      refine ⟨s₀ + s' * (a : 𝔽), HeisenbergN.ext ?_ ?_⟩
      · dsimp only; rw [add_smul, mul_smul, add_assoc]
      · dsimp only; rw [hσ]; ring

end AffineAndLinePts

/-- The finite family of all horizontal lines in `HeisenbergN n 𝔽`. -/
noncomputable def horizontalLines (n : ℕ) (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] :
    Finset (Finset (HeisenbergN n 𝔽)) := by
  classical
  exact (Finset.univ ×ˢ (Finset.univ.filter fun w : HorizontalSpace n 𝔽 ↦ w ≠ 0)).image
    fun pw ↦ horizontalLinePts pw.1 pw.2

/-- The subtype of horizontal lines in `HeisenbergN n 𝔽`. -/
abbrev HorizontalLine (n : ℕ) (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] : Type _ :=
  {L : Finset (HeisenbergN n 𝔽) // L ∈ horizontalLines n 𝔽}

section FiniteFieldGeometry
variable {n : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]

/-- Characterization of membership in `horizontalLines n 𝔽`. -/
theorem mem_horizontalLines_iff {L : Finset (HeisenbergN n 𝔽)} :
    L ∈ horizontalLines n 𝔽 ↔
      ∃ (p : HeisenbergN n 𝔽) (w : HorizontalSpace n 𝔽), w ≠ 0 ∧ L = horizontalLinePts p w := by
  classical
  simp only [horizontalLines, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    Finset.mem_filter, true_and]
  exact ⟨fun ⟨pw, hw, hL⟩ ↦ ⟨pw.1, pw.2, hw, hL.symm⟩,
    fun ⟨p, w, hw, hL⟩ ↦ ⟨(p, w), hw, hL.symm⟩⟩

/-- Noncomputable `Fintype` instance on `HorizontalLine n 𝔽`. -/
noncomputable instance instFintypeHorizontalLine : Fintype (HorizontalLine n 𝔽) :=
  Fintype.ofFinite _

/-- Classical `DecidableEq` instance on `HorizontalLine n 𝔽`. -/
noncomputable instance instDecidableEqHorizontalLine : DecidableEq (HorizontalLine n 𝔽) :=
  Classical.decEq _

/-- Construct the horizontal line $L_{p, w}$ through $p$ with nonzero spatial direction $w$. -/
noncomputable def mkHorizontalLine (p : HeisenbergN n 𝔽) {w : HorizontalSpace n 𝔽} (hw : w ≠ 0) :
    HorizontalLine n 𝔽 :=
  ⟨horizontalLinePts p w, mem_horizontalLines_iff.mpr ⟨p, w, hw, rfl⟩⟩

/-- Point-set coercion of `mkHorizontalLine p hw`. -/
@[simp] theorem coe_mkHorizontalLine (p : HeisenbergN n 𝔽) {w : HorizontalSpace n 𝔽} (hw : w ≠ 0) :
    (mkHorizontalLine p hw).1 = horizontalLinePts p w := by rfl

/-- Every horizontal line is of the form `mkHorizontalLine p hw`. -/
theorem exists_rep_horizontalLine (L : HorizontalLine n 𝔽) :
    ∃ (p : HeisenbergN n 𝔽) (w : HorizontalSpace n 𝔽) (hw : w ≠ 0), L = mkHorizontalLine p hw := by
  obtain ⟨p, w, hw, hL⟩ := mem_horizontalLines_iff.mp L.2
  exact ⟨p, w, hw, Subtype.ext hL⟩

/-- Equality criterion for `mkHorizontalLine`. -/
theorem mkHorizontalLine_eq_iff {p p' : HeisenbergN n 𝔽} {w w' : HorizontalSpace n 𝔽}
    (hw : w ≠ 0) (hw' : w' ≠ 0) :
    mkHorizontalLine p hw = mkHorizontalLine p' hw' ↔
      p' ∈ horizontalLinePts p w ∧ ∃ a : 𝔽ˣ, (a : 𝔽) • w = w' := by
  rw [Subtype.ext_iff, coe_mkHorizontalLine, coe_mkHorizontalLine, horizontalLinePts_eq_iff hw hw']

/-- Every horizontal line contains $|\mathbb{F}|$ points. -/
theorem card_horizontalLine (L : HorizontalLine n 𝔽) : L.1.card = Fintype.card 𝔽 := by
  obtain ⟨p, w, hw, rfl⟩ := exists_rep_horizontalLine L; exact card_horizontalLinePts p hw

/-- Refined direction $\mathrm{Dir}(L_{p, w}) = [w : \sigma(z_0, w)] \in \mathcal{D}_n$. -/
noncomputable def refinedDir (L : HorizontalLine n 𝔽) : RefinedDirection n 𝔽 :=
  let h := exists_rep_horizontalLine L
  mkRefinedDirection h.choose_spec.choose_spec.choose
    (symplecticForm n 𝔽 h.choose.z h.choose_spec.choose)

/-- Evaluation $\mathrm{Dir}(L_{p, w}) = [w : \sigma(p.z, w)]$ on `mkHorizontalLine p hw`. -/
@[simp] theorem refinedDir_mkHorizontalLine (p : HeisenbergN n 𝔽) {w : HorizontalSpace n 𝔽}
    (hw : w ≠ 0) :
    refinedDir (mkHorizontalLine p hw) = mkRefinedDirection hw (symplecticForm n 𝔽 p.z w) := by
  let h := exists_rep_horizontalLine (mkHorizontalLine p hw)
  set p₀ := h.choose; set w₀ := h.choose_spec.choose; set hw₀ := h.choose_spec.choose_spec.choose
  have hEq : mkHorizontalLine p₀ hw₀ = mkHorizontalLine p hw :=
    h.choose_spec.choose_spec.choose_spec.symm
  obtain ⟨hp, a, ha⟩ := (mkHorizontalLine_eq_iff hw₀ hw).mp hEq
  rcases mem_horizontalLinePts_iff.mp hp with ⟨s, hpEq⟩
  have hz : p.z = p₀.z + s • w₀ := congrArg HeisenbergN.z hpEq
  change mkRefinedDirection hw₀ (symplecticForm n 𝔽 p₀.z w₀) =
    mkRefinedDirection hw (symplecticForm n 𝔽 p.z w)
  rw [mkRefinedDirection_eq_iff]
  refine ⟨a⁻¹, ?_, ?_⟩
  · calc
      ((a⁻¹ : 𝔽ˣ) : 𝔽) • w = (a : 𝔽)⁻¹ • ((a : 𝔽) • w₀) := by rw [Units.val_inv_eq_inv_val, ha]
      _ = w₀ := inv_smul_smul₀ a.ne_zero w₀
  · calc
      ((a⁻¹ : 𝔽ˣ) : 𝔽) * symplecticForm n 𝔽 p.z w
        = (a : 𝔽)⁻¹ * symplecticForm n 𝔽 (p₀.z + s • w₀) ((a : 𝔽) • w₀) := by
          rw [Units.val_inv_eq_inv_val, hz, ha]
      _ = symplecticForm n 𝔽 p₀.z w₀ := by
          rw [LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left,
            LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right, symplecticForm_self,
            mul_zero, mul_zero, add_zero, inv_mul_cancel_left₀ a.ne_zero]

/-- Surjectivity of `refinedDir`. -/
theorem refinedDir_surjective : Function.Surjective (refinedDir (n := n) (𝔽 := 𝔽)) := fun ϑ ↦ by
  obtain ⟨w, hw, c, rfl⟩ := exists_rep_refinedDirection ϑ
  obtain ⟨z₀, hz₀⟩ := exists_symplecticForm_eq hw c
  exact ⟨mkHorizontalLine ⟨z₀, 0⟩ hw, by simp [hz₀]⟩

/-- Spatial direction $[w] \in \mathbb{P}(\mathbb{F}^{2n})$ of a horizontal line. -/
noncomputable def spatialDir (L : HorizontalLine n 𝔽) : ℙ 𝔽 (HorizontalSpace n 𝔽) :=
  Projectivization.mk 𝔽 (refinedDir L).1.rep.1 (refinedDir L).2

/-- Evaluation of `spatialDir` on `mkHorizontalLine p hw`. -/
@[simp] theorem spatialDir_mkHorizontalLine (p : HeisenbergN n 𝔽) {w : HorizontalSpace n 𝔽}
    (hw : w ≠ 0) : spatialDir (mkHorizontalLine p hw) = Projectivization.mk 𝔽 w hw := by
  have haux : ∀ ϑ : RefinedDirection n 𝔽,
      ϑ = mkRefinedDirection hw (symplecticForm n 𝔽 p.z w) →
        Projectivization.mk 𝔽 ϑ.1.rep.1 ϑ.2 = Projectivization.mk 𝔽 w hw := by
    rintro _ rfl; rw [Projectivization.mk_eq_mk_iff]
    obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep 𝔽
      (w, symplecticForm n 𝔽 p.z w) (fun h ↦ hw (congrArg Prod.fst h))
    exact ⟨a, congrArg Prod.fst ha⟩
  exact haux (refinedDir (mkHorizontalLine p hw)) (refinedDir_mkHorizontalLine p hw)

private theorem mkHorizontalLine_spatialDir_rep {p : HeisenbergN n 𝔽} {L : HorizontalLine n 𝔽}
    (hp : p ∈ L.1) : mkHorizontalLine p (spatialDir L).rep_ne_zero = L := by
  obtain ⟨q, w, hw, rfl⟩ := exists_rep_horizontalLine L
  set d := spatialDir (mkHorizontalLine q hw)
  have hd : d = Projectivization.mk 𝔽 w hw := spatialDir_mkHorizontalLine q hw
  rw [eq_comm, mkHorizontalLine_eq_iff hw d.rep_ne_zero]
  exact ⟨hp, hd ▸ Projectivization.exists_smul_eq_mk_rep 𝔽 w hw⟩

/-- Bijection between horizontal lines through $p$ and $\mathbb{P}^{2n-1}(\mathbb{F})$. -/
noncomputable def linesThroughPointEquiv (p : HeisenbergN n 𝔽) :
    {L : HorizontalLine n 𝔽 // p ∈ L.1} ≃ ℙ 𝔽 (HorizontalSpace n 𝔽) where
  toFun L := spatialDir L.1
  invFun d := ⟨mkHorizontalLine p d.rep_ne_zero, self_mem_horizontalLinePts p d.rep⟩
  left_inv := fun ⟨_, hpL⟩ ↦ Subtype.ext (mkHorizontalLine_spatialDir_rep hpL)
  right_inv d := by dsimp only; rw [spatialDir_mkHorizontalLine, Projectivization.mk_rep]

/-- Evaluation of `linesThroughPointEquiv` via `spatialDir`. -/
@[simp] theorem linesThroughPointEquiv_apply (p : HeisenbergN n 𝔽)
    (L : {L : HorizontalLine n 𝔽 // p ∈ L.1}) : linesThroughPointEquiv p L = spatialDir L.1 := by
  rfl

/-- Noncomputable `Fintype` instance on `{L : HorizontalLine n 𝔽 // p ∈ L.1}`. -/
noncomputable instance instFintypeLinesThroughPoint (p : HeisenbergN n 𝔽) :
    Fintype {L : HorizontalLine n 𝔽 // p ∈ L.1} := Fintype.ofFinite _

/-- Every point lies on $|\mathbb{P}^{2n-1}(\mathbb{F})|$ horizontal lines. -/
theorem card_linesThroughPoint (p : HeisenbergN n 𝔽) :
    Fintype.card {L : HorizontalLine n 𝔽 // p ∈ L.1} =
      Fintype.card (ℙ 𝔽 (HorizontalSpace n 𝔽)) := Fintype.card_congr (linesThroughPointEquiv p)

/-- Horizontal lines through a common point $p$ have pairwise distinct refined directions. -/
theorem refinedDir_injOn_linesThroughPoint (p : HeisenbergN n 𝔽) :
    Set.InjOn refinedDir {L : HorizontalLine n 𝔽 | p ∈ L.1} := by
  intro L₁ hL₁ L₂ hL₂ hDir
  have hSpat : spatialDir L₁ = spatialDir L₂ := by unfold spatialDir; simp only [hDir]
  have hEq : linesThroughPointEquiv p ⟨L₁, hL₁⟩ = linesThroughPointEquiv p ⟨L₂, hL₂⟩ := by
    simpa only [linesThroughPointEquiv_apply] using hSpat
  exact congrArg Subtype.val ((linesThroughPointEquiv p).injective hEq)

/-- Two distinct points $p \neq p'$ lie on at most one common horizontal line. -/
theorem subsingleton_linesThroughPair {p p' : HeisenbergN n 𝔽} (hne : p ≠ p') :
    Set.Subsingleton {L : HorizontalLine n 𝔽 | p ∈ L.1 ∧ p' ∈ L.1} := by
  rintro L₁ ⟨hp₁, hp'₁⟩ L₂ ⟨hp₂, hp'₂⟩
  have hDirEq : ∀ (L : HorizontalLine n 𝔽), p ∈ L.1 → p' ∈ L.1 →
      ∃ hsub : p'.z - p.z ≠ 0, spatialDir L = Projectivization.mk 𝔽 (p'.z - p.z) hsub := by
    intro L hp hp'
    have hL := mkHorizontalLine_spatialDir_rep hp
    rw [← hL, coe_mkHorizontalLine, mem_horizontalLinePts_iff] at hp'
    rcases hp' with ⟨s, hp'Eq⟩
    have hs : s ≠ 0 := fun hs0 ↦
      hne (hp'Eq.trans <| hs0 ▸ HeisenbergN.ext (by simp) (by simp)).symm
    have hsubEq : p'.z - p.z = s • (spatialDir L).rep := by
      rw [congrArg HeisenbergN.z hp'Eq, add_sub_cancel_left]
    have hsub : p'.z - p.z ≠ 0 := hsubEq ▸ smul_ne_zero hs (spatialDir L).rep_ne_zero
    refine ⟨hsub, ?_⟩
    rw [← Projectivization.mk_rep (spatialDir L), eq_comm, Projectivization.mk_eq_mk_iff']
    exact ⟨s, hsubEq.symm⟩
  obtain ⟨hsub, h₁⟩ := hDirEq L₁ hp₁ hp'₁
  obtain ⟨_, h₂⟩ := hDirEq L₂ hp₂ hp'₂
  rw [← mkHorizontalLine_spatialDir_rep hp₁, ← mkHorizontalLine_spatialDir_rep hp₂]
  exact congrArg (fun d : ℙ 𝔽 (HorizontalSpace n 𝔽) ↦ mkHorizontalLine p d.rep_ne_zero)
    (h₁.trans h₂.symm)

/-! ### Normalized horizontal lines in the affine direction chart -/

/-- Normalized point set $L_w(\rho) = \{(\rho + s w, s) : s \in \mathbb{F}\}$. -/
noncomputable def normalizedLinePts (w ρ : HorizontalSpace n 𝔽) : Finset (HeisenbergN n 𝔽) := by
  classical exact Finset.univ.image fun s : 𝔽 ↦ ⟨ρ + s • w, s⟩

/-- Membership criterion for `normalizedLinePts w ρ`. -/
@[simp] theorem mem_normalizedLinePts_iff {w ρ : HorizontalSpace n 𝔽} {q : HeisenbergN n 𝔽} :
    q ∈ normalizedLinePts w ρ ↔ ∃ s : 𝔽, q = ⟨ρ + s • w, s⟩ := by
  classical simp only [normalizedLinePts, Finset.mem_image, Finset.mem_univ, true_and, eq_comm]

/-- Whenever $\sigma(\rho, w) = 1$, $L_w(\rho)$ coincides with $L_{(\rho, 0), w}$. -/
theorem normalizedLinePts_eq_horizontalLinePts {w ρ : HorizontalSpace n 𝔽}
    (hρ : symplecticForm n 𝔽 ρ w = 1) : normalizedLinePts w ρ = horizontalLinePts ⟨ρ, 0⟩ w := by
  ext q; simp [hρ]

/-- Bijection $\rho \mapsto L_{(\rho, 0), w}$ from $\{\rho \in V : \sigma(\rho, w) = 1\}$ onto
horizontal lines of refined direction $[w : 1]$. -/
noncomputable def normalizedLineEquiv {w : HorizontalSpace n 𝔽} (hw : w ≠ 0) :
    {ρ : HorizontalSpace n 𝔽 // symplecticForm n 𝔽 ρ w = 1} ≃
      {L : HorizontalLine n 𝔽 // refinedDir L = mkRefinedDirection hw 1} :=
  Equiv.ofBijective (fun ρ ↦ ⟨mkHorizontalLine ⟨ρ.1, 0⟩ hw, by simp [ρ.2]⟩)
    ⟨by
      rintro ⟨ρ₁, hρ₁⟩ ⟨ρ₂, _⟩ hEq; apply Subtype.ext
      have hLine : horizontalLinePts ⟨ρ₁, 0⟩ w = horizontalLinePts ⟨ρ₂, 0⟩ w :=
        congrArg (fun x ↦ x.1.1) hEq
      have hMem : (⟨ρ₂, 0⟩ : HeisenbergN n 𝔽) ∈ normalizedLinePts w ρ₁ := by
        rw [normalizedLinePts_eq_horizontalLinePts hρ₁, hLine]
        exact self_mem_horizontalLinePts ⟨ρ₂, 0⟩ w
      rcases mem_normalizedLinePts_iff.mp hMem with ⟨s, hs⟩
      obtain rfl : s = 0 := (congrArg HeisenbergN.t hs).symm
      simpa using (congrArg HeisenbergN.z hs).symm,
     by
      rintro ⟨L, hL⟩
      obtain ⟨p, ξ, hξ, rfl⟩ := exists_rep_horizontalLine L
      rw [refinedDir_mkHorizontalLine, mkRefinedDirection_eq_iff] at hL
      rcases hL with ⟨a, hξEq, ha⟩; rw [mul_one] at ha
      have hσpw : symplecticForm n 𝔽 p.z w = 1 := mul_left_cancel₀ a.ne_zero <| by
        rw [mul_one, ← LinearMap.BilinForm.smul_right, hξEq, ha]
      let ρ : HorizontalSpace n 𝔽 := p.z - p.t • w
      have hρ : symplecticForm n 𝔽 ρ w = 1 := by
        rw [LinearMap.BilinForm.sub_left, LinearMap.BilinForm.smul_left, hσpw,
          symplecticForm_self, mul_zero, sub_zero]
      refine ⟨⟨ρ, hρ⟩, Subtype.ext ?_⟩
      dsimp only; rw [eq_comm, mkHorizontalLine_eq_iff hξ hw]
      refine ⟨?_, a⁻¹, by rw [← hξEq, Units.val_inv_eq_inv_val, inv_smul_smul₀ a.ne_zero]⟩
      refine mem_horizontalLinePts_iff.mpr ⟨-p.t * (a : 𝔽)⁻¹, HeisenbergN.ext ?_ ?_⟩
      · dsimp only [ρ]
        rw [← hξEq, smul_smul, mul_assoc, inv_mul_cancel₀ a.ne_zero, mul_one, neg_smul,
          sub_eq_add_neg]
      · dsimp only; rw [← ha, mul_assoc, inv_mul_cancel₀ a.ne_zero, mul_one, add_neg_cancel]⟩

/-- Evaluation of `normalizedLineEquiv` as a horizontal line. -/
@[simp] theorem normalizedLineEquiv_apply {w : HorizontalSpace n 𝔽} (hw : w ≠ 0)
    (ρ : {ρ : HorizontalSpace n 𝔽 // symplecticForm n 𝔽 ρ w = 1}) :
    (normalizedLineEquiv hw ρ).1 = mkHorizontalLine ⟨ρ.1, 0⟩ hw := by rfl

/-- Point-set identity for `normalizedLineEquiv`. -/
theorem normalizedLineEquiv_pts {w : HorizontalSpace n 𝔽} (hw : w ≠ 0)
    (ρ : {ρ : HorizontalSpace n 𝔽 // symplecticForm n 𝔽 ρ w = 1}) :
    (normalizedLineEquiv hw ρ).1.1 = normalizedLinePts w ρ.1 := by
  rw [normalizedLineEquiv_apply, coe_mkHorizontalLine, ← normalizedLinePts_eq_horizontalLinePts ρ.2]

/-! ### Maximal operator, rich refined directions, and selectors -/

/-- Finite fiber of horizontal lines having refined direction $\vartheta \in \mathcal{D}_n$. -/
noncomputable def linesInDirection (ϑ : RefinedDirection n 𝔽) : Finset (HorizontalLine n 𝔽) :=
  Finset.univ.filter fun L ↦ refinedDir L = ϑ

/-- Membership criterion for `linesInDirection ϑ`. -/
@[simp] theorem mem_linesInDirection {ϑ : RefinedDirection n 𝔽} {L : HorizontalLine n 𝔽} :
    L ∈ linesInDirection ϑ ↔ refinedDir L = ϑ := by simp [linesInDirection]

/-- Every refined direction fiber `linesInDirection ϑ` is nonempty. -/
theorem linesInDirection_nonempty (ϑ : RefinedDirection n 𝔽) : (linesInDirection ϑ).Nonempty :=
  let ⟨L, hL⟩ := refinedDir_surjective ϑ; ⟨L, mem_linesInDirection.mpr hL⟩

/-- Refined-direction Kakeya maximal operator $(\mathcal{M}^{\mathrm{rd}} F)(\vartheta)$. -/
noncomputable def refinedMaximalOp (F : HeisenbergN n 𝔽 → ℂ) (ϑ : RefinedDirection n 𝔽) : ℝ :=
  (linesInDirection ϑ).sup' (linesInDirection_nonempty ϑ) fun L ↦ ∑ p ∈ L.1, ‖F p‖

/-- Every line sum $\sum_{p \in L} |F(p)|$ with $\mathrm{Dir}(L) = \vartheta$ is bounded by
`refinedMaximalOp F ϑ`. -/
theorem sum_le_refinedMaximalOp (F : HeisenbergN n 𝔽 → ℂ) {L : HorizontalLine n 𝔽}
    {ϑ : RefinedDirection n 𝔽} (hL : refinedDir L = ϑ) :
    ∑ p ∈ L.1, ‖F p‖ ≤ refinedMaximalOp F ϑ :=
  Finset.le_sup' (fun L' : HorizontalLine n 𝔽 ↦ ∑ p ∈ L'.1, ‖F p‖) (mem_linesInDirection.mpr hL)

/-- Attainment of `refinedMaximalOp F ϑ` on a horizontal line of direction $\vartheta$. -/
theorem exists_line_sum_eq_refinedMaximalOp (F : HeisenbergN n 𝔽 → ℂ) (ϑ : RefinedDirection n 𝔽) :
    ∃ L : HorizontalLine n 𝔽, refinedDir L = ϑ ∧ ∑ p ∈ L.1, ‖F p‖ = refinedMaximalOp F ϑ := by
  obtain ⟨L, hL, hmax⟩ :=
    Finset.exists_mem_eq_sup' (linesInDirection_nonempty ϑ) fun L' ↦ ∑ p ∈ L'.1, ‖F p‖
  exact ⟨L, mem_linesInDirection.mp hL, hmax.symm⟩

/-- Upper-bound characterization for `refinedMaximalOp F ϑ`. -/
theorem refinedMaximalOp_le_iff {F : HeisenbergN n 𝔽 → ℂ} {ϑ : RefinedDirection n 𝔽} {M : ℝ} :
    refinedMaximalOp F ϑ ≤ M ↔
      ∀ L : HorizontalLine n 𝔽, refinedDir L = ϑ → ∑ p ∈ L.1, ‖F p‖ ≤ M := by
  unfold refinedMaximalOp; rw [Finset.sup'_le_iff]; simp only [mem_linesInDirection]

/-- Lower-bound characterization for `refinedMaximalOp F ϑ`. -/
theorem le_refinedMaximalOp_iff {F : HeisenbergN n 𝔽 → ℂ} {ϑ : RefinedDirection n 𝔽} {M : ℝ} :
    M ≤ refinedMaximalOp F ϑ ↔
      ∃ L : HorizontalLine n 𝔽, refinedDir L = ϑ ∧ M ≤ ∑ p ∈ L.1, ‖F p‖ :=
  ⟨fun hM ↦ let ⟨L, hL, hsum⟩ := exists_line_sum_eq_refinedMaximalOp F ϑ
    ⟨L, hL, hM.trans_eq hsum.symm⟩,
   fun ⟨_, hL, hM⟩ ↦ hM.trans (sum_le_refinedMaximalOp F hL)⟩

/-- Pointwise nonnegativity of `refinedMaximalOp F`. -/
theorem refinedMaximalOp_nonneg (F : HeisenbergN n 𝔽 → ℂ) (ϑ : RefinedDirection n 𝔽) :
    0 ≤ refinedMaximalOp F ϑ :=
  let ⟨_, hL⟩ := refinedDir_surjective ϑ
  (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (sum_le_refinedMaximalOp F hL)

/-- The maximal operator vanishes on the zero function. -/
@[simp] theorem refinedMaximalOp_zero : refinedMaximalOp (0 : HeisenbergN n 𝔽 → ℂ) = 0 := by
  ext ϑ
  exact le_antisymm (refinedMaximalOp_le_iff.mpr fun _ _ ↦ by simp) (refinedMaximalOp_nonneg 0 ϑ)

/-- Replacing $F$ by its pointwise modulus $|F|$ leaves `refinedMaximalOp` unchanged. -/
theorem refinedMaximalOp_norm_eq (F : HeisenbergN n 𝔽 → ℂ) :
    refinedMaximalOp (fun p ↦ (‖F p‖ : ℂ)) = refinedMaximalOp F := by ext ϑ; simp [refinedMaximalOp]

/-- Pointwise modulus monotonicity of `refinedMaximalOp`. -/
theorem refinedMaximalOp_mono {F G : HeisenbergN n 𝔽 → ℂ} (hFG : ∀ p, ‖F p‖ ≤ ‖G p‖)
    (ϑ : RefinedDirection n 𝔽) : refinedMaximalOp F ϑ ≤ refinedMaximalOp G ϑ :=
  refinedMaximalOp_le_iff.mpr fun _ hL ↦
    (Finset.sum_le_sum fun p _ ↦ hFG p).trans (sum_le_refinedMaximalOp G hL)

/-- Subadditivity of `refinedMaximalOp`. -/
theorem refinedMaximalOp_add_le (F G : HeisenbergN n 𝔽 → ℂ) (ϑ : RefinedDirection n 𝔽) :
    refinedMaximalOp (F + G) ϑ ≤ refinedMaximalOp F ϑ + refinedMaximalOp G ϑ :=
  refinedMaximalOp_le_iff.mpr fun _ hL ↦
    (Finset.sum_le_sum fun p _ ↦ norm_add_le (F p) (G p)).trans <| Finset.sum_add_distrib.trans_le
      (add_le_add (sum_le_refinedMaximalOp F hL) (sum_le_refinedMaximalOp G hL))

/-- Absolute scalar homogeneity of `refinedMaximalOp`. -/
theorem refinedMaximalOp_const_smul (c : ℂ) (F : HeisenbergN n 𝔽 → ℂ) (ϑ : RefinedDirection n 𝔽) :
    refinedMaximalOp (c • F) ϑ = ‖c‖ * refinedMaximalOp F ϑ := by
  apply le_antisymm
  · refine refinedMaximalOp_le_iff.mpr fun L hL ↦ ?_
    calc
      ∑ p ∈ L.1, ‖(c • F) p‖ = ‖c‖ * ∑ p ∈ L.1, ‖F p‖ := by simp [Finset.mul_sum]
      _ ≤ ‖c‖ * refinedMaximalOp F ϑ :=
        mul_le_mul_of_nonneg_left (sum_le_refinedMaximalOp F hL) (norm_nonneg c)
  · obtain ⟨L, hL, hsum⟩ := exists_line_sum_eq_refinedMaximalOp F ϑ
    exact (by rw [← hsum]; simp [Finset.mul_sum] :
      ‖c‖ * refinedMaximalOp F ϑ = ∑ p ∈ L.1, ‖(c • F) p‖).trans_le
      (sum_le_refinedMaximalOp (c • F) hL)

end FiniteFieldGeometry

/-- Complex-valued characteristic function $\mathbf{1}_E : \alpha \to \mathbb{C}$ of $E$. -/
noncomputable def charFun {α : Type*} (E : Finset α) (x : α) : ℂ := by
  classical exact if x ∈ E then 1 else 0

/-- Value of `charFun E` on a member of `E`. -/
theorem charFun_of_mem {α : Type*} {E : Finset α} {x : α} (hx : x ∈ E) : charFun E x = 1 := by
  classical simp [charFun, hx]

/-- Value of `charFun E` outside `E`. -/
theorem charFun_of_notMem {α : Type*} {E : Finset α} {x : α} (hx : x ∉ E) : charFun E x = 0 := by
  classical simp [charFun, hx]

/-- Norm of `charFun E x` on a member of `E`. -/
theorem norm_charFun_of_mem {α : Type*} {E : Finset α} {x : α} (hx : x ∈ E) :
    ‖charFun E x‖ = 1 := by rw [charFun_of_mem hx, norm_one]

/-- Norm of `charFun E x` outside `E`. -/
theorem norm_charFun_of_notMem {α : Type*} {E : Finset α} {x : α} (hx : x ∉ E) :
    ‖charFun E x‖ = 0 := by rw [charFun_of_notMem hx, norm_zero]

/-- Pointwise formula for the norm of `charFun E`. -/
theorem norm_charFun {α : Type*} [DecidableEq α] (E : Finset α) (x : α) :
    ‖charFun E x‖ = if x ∈ E then 1 else 0 := by
  by_cases hx : x ∈ E <;> simp [hx, norm_charFun_of_mem, norm_charFun_of_notMem]

/-- Summing `‖charFun E x‖` over a finite set `S` counts `(S ∩ E).card`. -/
theorem sum_norm_charFun_eq_card_inter {α : Type*} [DecidableEq α] (S E : Finset α) :
    ∑ x ∈ S, ‖charFun E x‖ = ((S ∩ E).card : ℝ) := by simp [norm_charFun]

section RichAndSelectors
variable {n : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]

/-- Level set $\Omega_\lambda(E)$ of $\lambda$-rich refined directions. -/
noncomputable def richDirections (E : Finset (HeisenbergN n 𝔽)) (lam : ℝ) :
    Finset (RefinedDirection n 𝔽) :=
  Finset.univ.filter fun ϑ ↦ lam ≤ refinedMaximalOp (charFun E) ϑ

/-- Membership criterion for `richDirections E lam`. -/
@[simp] theorem mem_richDirections_iff {E : Finset (HeisenbergN n 𝔽)} {lam : ℝ}
    {ϑ : RefinedDirection n 𝔽} :
    ϑ ∈ richDirections E lam ↔ lam ≤ refinedMaximalOp (charFun E) ϑ := by simp [richDirections]

/-- Normalized vector representatives $\widetilde{\Omega}_\lambda(E) \subset V \setminus \{0\}$. -/
noncomputable def normalizedRichVectors (E : Finset (HeisenbergN n 𝔽)) (lam : ℝ) :
    Finset (HorizontalSpace n 𝔽) := by
  classical
  exact Finset.univ.filter fun w ↦ w ≠ 0 ∧ ∃ ρ : HorizontalSpace n 𝔽,
    symplecticForm n 𝔽 ρ w = 1 ∧ lam ≤ ((normalizedLinePts w ρ ∩ E).card : ℝ)

/-- Characterization of `normalizedRichVectors E lam` via `richDirections E lam`. -/
theorem mem_normalizedRichVectors_iff_richDirections {E : Finset (HeisenbergN n 𝔽)} {lam : ℝ}
    {w : HorizontalSpace n 𝔽} : w ∈ normalizedRichVectors E lam ↔
      ∃ hw : w ≠ 0, mkRefinedDirection hw 1 ∈ richDirections E lam := by
  classical
  simp only [normalizedRichVectors, Finset.mem_filter, Finset.mem_univ, true_and,
    mem_richDirections_iff, le_refinedMaximalOp_iff]
  constructor
  · rintro ⟨hw, ρ, hρ, hlam⟩
    refine ⟨hw, (normalizedLineEquiv hw ⟨ρ, hρ⟩).1, (normalizedLineEquiv hw ⟨ρ, hρ⟩).2, ?_⟩
    rwa [normalizedLineEquiv_pts, sum_norm_charFun_eq_card_inter]
  · rintro ⟨hw, L, hL, hlam⟩
    obtain ⟨⟨ρ, hρ⟩, hEq⟩ := (normalizedLineEquiv hw).surjective ⟨L, hL⟩
    have hpts : L.1 = normalizedLinePts w ρ := by
      rw [← congrArg (fun x ↦ x.1.1) hEq, normalizedLineEquiv_pts]
    rw [hpts, sum_norm_charFun_eq_card_inter] at hlam
    exact ⟨hw, ρ, hρ, hlam⟩

/-- Cardinality identity $|\widetilde{\Omega}_\lambda(E)| =
|\Omega_\lambda(E) \cap \mathcal{D}_n^{\mathrm{aff}}|$. -/
theorem card_normalizedRichVectors_eq (E : Finset (HeisenbergN n 𝔽)) (lam : ℝ) :
    (normalizedRichVectors E lam).card =
      (Finset.filter (fun ϑ ↦ ϑ ∈ affineChartDirections n 𝔽) (richDirections E lam)).card := by
  classical
  refine Finset.card_bij
    (fun w hw ↦ mkRefinedDirection (mem_normalizedRichVectors_iff_richDirections.mp hw).choose 1)
    (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ hEq ↦ ?_) (fun ϑ hϑ ↦ ?_)
  · obtain ⟨hw', hrich⟩ := mem_normalizedRichVectors_iff_richDirections.mp hw
    exact Finset.mem_filter.mpr
      ⟨hrich, (mem_affineChartDirections_mkRefinedDirection hw').mpr one_ne_zero⟩
  · obtain ⟨hw₁', _⟩ := mem_normalizedRichVectors_iff_richDirections.mp hw₁
    obtain ⟨hw₂', _⟩ := mem_normalizedRichVectors_iff_richDirections.mp hw₂
    have hSub : affineChartEquiv n 𝔽 ⟨w₁, hw₁'⟩ = affineChartEquiv n 𝔽 ⟨w₂, hw₂'⟩ :=
      Subtype.ext (by simpa only [affineChartEquiv_apply] using hEq)
    exact congrArg Subtype.val ((affineChartEquiv n 𝔽).injective hSub)
  · rcases Finset.mem_filter.mp hϑ with ⟨hrich, haff⟩
    obtain ⟨⟨w, hw⟩, hEq⟩ := (affineChartEquiv n 𝔽).surjective ⟨ϑ, haff⟩
    have hmk : mkRefinedDirection hw 1 = ϑ := by
      simpa only [affineChartEquiv_apply] using congrArg Subtype.val hEq
    exact ⟨w, mem_normalizedRichVectors_iff_richDirections.mpr ⟨hw, hmk ▸ hrich⟩, hmk⟩

end RichAndSelectors

/-- Line selector $\mathcal{S} = (L_\vartheta)_{\vartheta \in \mathcal{D}_n}$ with
$\mathrm{Dir}(L_\vartheta) = \vartheta$. -/
abbrev Selector (n : ℕ) (𝔽 : Type*) [Field 𝔽] [Fintype 𝔽] : Type _ :=
  (ϑ : RefinedDirection n 𝔽) → {L : HorizontalLine n 𝔽 // refinedDir L = ϑ}

section Selectors
variable {n : ℕ} {𝔽 : Type*} [Field 𝔽] [Fintype 𝔽]

/-- Selectors exist over every finite field since `refinedDir` is surjective. -/
instance instNonemptySelector : Nonempty (Selector n 𝔽) :=
  ⟨fun ϑ ↦ ⟨(refinedDir_surjective ϑ).choose, (refinedDir_surjective ϑ).choose_spec⟩⟩

/-- Linear operator $(T_{\mathcal{S}} f)(\vartheta) = \sum_{p \in L_\vartheta} f(p)$. -/
noncomputable def selectorOp (𝒮 : Selector n 𝔽) :
    (HeisenbergN n 𝔽 → ℂ) →ₗ[ℂ] (RefinedDirection n 𝔽 → ℂ) where
  toFun f ϑ := ∑ p ∈ (𝒮 ϑ).1.1, f p
  map_add' _ _ := by ext; exact Finset.sum_add_distrib
  map_smul' _ _ := by ext; simp [Finset.mul_sum]

/-- Pointwise evaluation formula for `selectorOp`. -/
@[simp] theorem selectorOp_apply (𝒮 : Selector n 𝔽) (f : HeisenbergN n 𝔽 → ℂ)
    (ϑ : RefinedDirection n 𝔽) : selectorOp 𝒮 f ϑ = ∑ p ∈ (𝒮 ϑ).1.1, f p := by rfl

/-- Every selector operator is pointwise dominated in modulus by `refinedMaximalOp`. -/
theorem norm_selectorOp_le_refinedMaximalOp (𝒮 : Selector n 𝔽) (f : HeisenbergN n 𝔽 → ℂ)
    (ϑ : RefinedDirection n 𝔽) : ‖selectorOp 𝒮 f ϑ‖ ≤ refinedMaximalOp f ϑ :=
  (norm_sum_le (𝒮 ϑ).1.1 f).trans (sum_le_refinedMaximalOp f (𝒮 ϑ).2)

/-- Existence of a maximizing selector $(T_{\mathcal{S}} |F|)(\vartheta) =
(\mathcal{M}^{\mathrm{rd}} F)(\vartheta)$. -/
theorem exists_maximizing_selector_apply (F : HeisenbergN n 𝔽 → ℂ) :
    ∃ 𝒮 : Selector n 𝔽,
      ∀ ϑ, selectorOp 𝒮 (fun p ↦ (‖F p‖ : ℂ)) ϑ = (refinedMaximalOp F ϑ : ℂ) := by
  refine ⟨fun ϑ ↦ ⟨(exists_line_sum_eq_refinedMaximalOp F ϑ).choose,
    (exists_line_sum_eq_refinedMaximalOp F ϑ).choose_spec.1⟩, fun ϑ ↦ ?_⟩
  rw [selectorOp_apply, ← Complex.ofReal_sum]
  exact congrArg Complex.ofReal (exists_line_sum_eq_refinedMaximalOp F ϑ).choose_spec.2

/-- Norm formulation of maximizing selector linearization. -/
theorem exists_maximizing_selector (F : HeisenbergN n 𝔽 → ℂ) :
    ∃ 𝒮 : Selector n 𝔽,
      ∀ ϑ, ‖selectorOp 𝒮 (fun p ↦ (‖F p‖ : ℂ)) ϑ‖ = refinedMaximalOp F ϑ := by
  obtain ⟨𝒮, h𝒮⟩ := exists_maximizing_selector_apply F
  exact ⟨𝒮, fun ϑ ↦ by
    rw [h𝒮 ϑ, Complex.norm_real, Real.norm_of_nonneg (refinedMaximalOp_nonneg F ϑ)]⟩

end Selectors

/-! ### Critical exponents and piecewise linear phase functionals -/

private theorem piLp_norm_nonneg (u : ℝ≥0∞) {ι : Type*} [Fintype ι]
    {β : ι → Type*} [∀ i, SeminormedAddCommGroup (β i)] (x : PiLp u β) : 0 ≤ ‖x‖ := by
  rcases u.trichotomy with (rfl | rfl | hu)
  · rw [PiLp.norm_eq_card]; exact Nat.cast_nonneg _
  · rw [PiLp.norm_eq_ciSup]; exact Real.iSup_nonneg fun i ↦ norm_nonneg (x i)
  · rw [PiLp.norm_eq_sum hu]
    exact Real.rpow_nonneg (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg (x i)) _) _

/-- Admissible powers $a \ge 0$ for uniform $\ell^u(\mathbb{H}_n(\mathbb{F}_q)) \to
\ell^v(\mathcal{D}_n)$ estimates over odd-cardinality finite fields. -/
def admissibleExponents (n : ℕ) (u v : ℝ≥0∞) : Set ℝ :=
  {a : ℝ | 0 ≤ a ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (𝔽 : Type) [Field 𝔽] [Fintype 𝔽], Odd (Fintype.card 𝔽) →
      ∀ F : HeisenbergN n 𝔽 → ℂ,
        ‖WithLp.toLp v (refinedMaximalOp F)‖ ≤
          C * (Fintype.card 𝔽 : ℝ) ^ a * ‖WithLp.toLp u F‖}

/-- Membership characterization for `admissibleExponents n u v`. -/
theorem mem_admissibleExponents_iff {n : ℕ} {u v : ℝ≥0∞} {a : ℝ} :
    a ∈ admissibleExponents n u v ↔
      0 ≤ a ∧ ∃ C : ℝ, 0 < C ∧
        ∀ (𝔽 : Type) [Field 𝔽] [Fintype 𝔽], Odd (Fintype.card 𝔽) →
          ∀ F : HeisenbergN n 𝔽 → ℂ,
            ‖WithLp.toLp v (refinedMaximalOp F)‖ ≤
              C * (Fintype.card 𝔽 : ℝ) ^ a * ‖WithLp.toLp u F‖ := by rfl

/-- `admissibleExponents n u v` is bounded below by $0$. -/
theorem admissibleExponents_bddBelow (n : ℕ) (u v : ℝ≥0∞) :
    BddBelow (admissibleExponents n u v) := ⟨0, fun _ ha ↦ ha.1⟩

/-- Upward closure of `admissibleExponents n u v` for $a \le b$. -/
theorem admissibleExponents_mono {n : ℕ} {u v : ℝ≥0∞} {a b : ℝ}
    (ha : a ∈ admissibleExponents n u v) (hab : a ≤ b) : b ∈ admissibleExponents n u v := by
  rcases ha with ⟨ha0, C, hC, hBound⟩
  refine ⟨ha0.trans hab, C, hC, fun 𝔽 _ _ hq F ↦ (hBound 𝔽 hq F).trans ?_⟩
  have h1q : (1 : ℝ) ≤ (Fintype.card 𝔽 : ℝ) := by exact_mod_cast Fintype.one_lt_card.le
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1q hab) hC.le)
    (piLp_norm_nonneg u (WithLp.toLp u F))

/-- Nonemptiness of `admissibleExponents n u v` for $1 \le u$ and $1 \le v$. -/
theorem admissibleExponents_nonempty {n : ℕ} {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) :
    (admissibleExponents n u v).Nonempty := by
  have : Fact (1 ≤ u) := ⟨hu⟩; have : Fact (1 ≤ v) := ⟨hv⟩
  refine ⟨2 * (n : ℝ) + 2, by positivity, 1, zero_lt_one, fun 𝔽 _ _ _ F ↦ ?_⟩
  set q : ℕ := Fintype.card 𝔽
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hsup : ‖refinedMaximalOp F‖ ≤ (q : ℝ) * ‖WithLp.toLp u F‖ := by
    rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Nat.cast_nonneg q) (norm_nonneg _))]
    intro ϑ; rw [Real.norm_of_nonneg (refinedMaximalOp_nonneg F ϑ), refinedMaximalOp_le_iff]
    intro L _
    exact (Finset.sum_le_sum fun p _ ↦ PiLp.norm_apply_le (WithLp.toLp u F) p).trans_eq <| by
      rw [Finset.sum_const, card_horizontalLine L, nsmul_eq_mul]
  have hcard : Fintype.card (RefinedDirection n 𝔽) ≤ q ^ (2 * n + 1) := by
    rw [card_refinedDirection]
    have hsub : Finset.Icc 1 (2 * n) ⊆ Finset.range (2 * n + 1) := fun i hi ↦ by
      simp only [Finset.mem_Icc, Finset.mem_range] at hi ⊢; lia
    exact (Finset.sum_le_sum_of_subset hsub).trans (sum_geom_lt_pow hq2).le
  have htoReal : (1 / v).toReal ≤ 1 := by
    have hdiv : 1 / v ≤ 1 := one_div v ▸ ENNReal.inv_le_one.mpr hv
    exact (ENNReal.toReal_mono ENNReal.one_ne_top hdiv).trans_eq ENNReal.toReal_one
  have hlip := (PiLp.lipschitzWith_toLp v (fun _ : RefinedDirection n 𝔽 ↦ ℝ)).dist_le_mul
    (refinedMaximalOp F) 0
  simp only [WithLp.toLp_zero, dist_zero_right, NNReal.coe_rpow, NNReal.coe_natCast] at hlip
  have hrpow :
      (Fintype.card (RefinedDirection n 𝔽) : ℝ) ^ (1 / v).toReal ≤ (q : ℝ) ^ (2 * n + 1) := by
    calc
      (Fintype.card (RefinedDirection n 𝔽) : ℝ) ^ (1 / v).toReal
        ≤ ((q ^ (2 * n + 1) : ℕ) : ℝ) ^ (1 / v).toReal :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hcard) ENNReal.toReal_nonneg
      _ ≤ ((q ^ (2 * n + 1) : ℕ) : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast one_le_pow₀ (by lia : 1 ≤ q)) htoReal
      _ = (q : ℝ) ^ (2 * n + 1) := by rw [Real.rpow_one, Nat.cast_pow]
  calc
    ‖WithLp.toLp v (refinedMaximalOp F)‖
      ≤ (Fintype.card (RefinedDirection n 𝔽) : ℝ) ^ (1 / v).toReal * ‖refinedMaximalOp F‖ := hlip
    _ ≤ (q : ℝ) ^ (2 * n + 1) * ((q : ℝ) * ‖WithLp.toLp u F‖) :=
        mul_le_mul hrpow hsup (norm_nonneg _) (pow_nonneg (Nat.cast_nonneg q) _)
    _ = 1 * (q : ℝ) ^ (2 * (n : ℝ) + 2) * ‖WithLp.toLp u F‖ := by
        have hexp : (2 * (n : ℝ) + 2) = ((2 * n + 2 : ℕ) : ℝ) := by push_cast; ring
        rw [hexp, Real.rpow_natCast, one_mul, pow_succ]; ring

/-- Critical exponent $A_n^{\mathrm{rd}}(u, v) = \inf \mathrm{admissibleExponents}(n, u, v)$. -/
noncomputable def criticalExponent (n : ℕ) (u v : ℝ≥0∞) : ℝ := sInf (admissibleExponents n u v)

/-- Unfolding lemma for `criticalExponent`. -/
theorem criticalExponent_def (n : ℕ) (u v : ℝ≥0∞) :
    criticalExponent n u v = sInf (admissibleExponents n u v) := by rfl

/-- Nonnegativity of `criticalExponent n u v`. -/
theorem criticalExponent_nonneg (n : ℕ) (u v : ℝ≥0∞) : 0 ≤ criticalExponent n u v :=
  Real.sInf_nonneg fun _ ha ↦ ha.1

/-- Every admissible exponent $a$ bounds `criticalExponent n u v` from above. -/
theorem criticalExponent_le {n : ℕ} {u v : ℝ≥0∞} {a : ℝ} (ha : a ∈ admissibleExponents n u v) :
    criticalExponent n u v ≤ a := csInf_le (admissibleExponents_bddBelow n u v) ha

/-- Greatest-lower-bound criterion for `criticalExponent n u v` when $1 \le u$ and $1 \le v$. -/
theorem le_criticalExponent {n : ℕ} {u v : ℝ≥0∞} (hu : 1 ≤ u) (hv : 1 ≤ v) {b : ℝ}
    (hb : ∀ a ∈ admissibleExponents n u v, b ≤ a) : b ≤ criticalExponent n u v :=
  le_csInf (admissibleExponents_nonempty hu hv) hb

/-- Reciprocal-parameter critical exponent $\widetilde{A}_n^{\mathrm{rd}}(\alpha, \beta)$. -/
noncomputable def tildeCriticalExponent (n : ℕ) (α β : ℝ) : ℝ :=
  criticalExponent n (ENNReal.ofReal α)⁻¹ (ENNReal.ofReal β)⁻¹

/-- Unfolding lemma for `tildeCriticalExponent`. -/
theorem tildeCriticalExponent_def (n : ℕ) (α β : ℝ) :
    tildeCriticalExponent n α β = criticalExponent n (ENNReal.ofReal α)⁻¹ (ENNReal.ofReal β)⁻¹ := by
  rfl

/-- First linear phase functional $\phi_1(\alpha, \beta) = (2n - 1) \beta$. -/
def phi1 (n : ℕ) : ℝ → ℝ → ℝ := fun _ β ↦ (2 * (n : ℝ) - 1) * β

/-- Evaluation of `phi1`. -/
@[simp] theorem phi1_apply (n : ℕ) (α β : ℝ) : phi1 n α β = (2 * (n : ℝ) - 1) * β := by rfl

/-- Second linear phase functional $\phi_2(\alpha, \beta) = 1 - \alpha$. -/
def phi2 : ℕ → ℝ → ℝ → ℝ := fun _ α _ ↦ 1 - α

/-- Evaluation of `phi2`. -/
@[simp] theorem phi2_apply (n : ℕ) (α β : ℝ) : phi2 n α β = 1 - α := by rfl

/-- Third linear phase functional $\phi_3(\alpha, \beta) = 2n \beta - \alpha$. -/
def phi3 (n : ℕ) (α β : ℝ) : ℝ := 2 * (n : ℝ) * β - α

/-- Evaluation of `phi3`. -/
@[simp] theorem phi3_apply (n : ℕ) (α β : ℝ) : phi3 n α β = 2 * (n : ℝ) * β - α := by rfl

/-- Fourth linear phase functional $\phi_4(\alpha, \beta) = 1 + 2n \beta - (2n + 1) \alpha$. -/
def phi4 (n : ℕ) (α β : ℝ) : ℝ := 1 + 2 * (n : ℝ) * β - (2 * (n : ℝ) + 1) * α

/-- Evaluation of `phi4`. -/
@[simp] theorem phi4_apply (n : ℕ) (α β : ℝ) :
    phi4 n α β = 1 + 2 * (n : ℝ) * β - (2 * (n : ℝ) + 1) * α := by rfl

/-- Critical piecewise linear phase $\Phi_n(\alpha, \beta) = \max_{1 \le j \le 4} \phi_j$. -/
def criticalPhase (n : ℕ) (α β : ℝ) : ℝ :=
  max (max (phi1 n α β) (phi2 n α β)) (max (phi3 n α β) (phi4 n α β))

/-- Unfolding formula for `criticalPhase`. -/
theorem criticalPhase_def (n : ℕ) (α β : ℝ) :
    criticalPhase n α β = max (max (phi1 n α β) (phi2 n α β)) (max (phi3 n α β) (phi4 n α β)) := by
  rfl

/-- Upper-bound characterization for `criticalPhase n α β`. -/
theorem criticalPhase_le_iff {n : ℕ} {α β c : ℝ} :
    criticalPhase n α β ≤ c ↔
      phi1 n α β ≤ c ∧ phi2 n α β ≤ c ∧ phi3 n α β ≤ c ∧ phi4 n α β ≤ c := by
  rw [criticalPhase_def, max_le_iff, max_le_iff, max_le_iff, and_assoc]

end Papers.arxiv_2608_14059
