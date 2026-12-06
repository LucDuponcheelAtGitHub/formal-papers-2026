module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cesar Hilario, Rodrigo Salomão, Renato Vidal
   Martins, "Maximal singular curves over finite fields from elliptic and hyperelliptic curves",
   arXiv:2609.22557 (v3), https://arxiv.org/abs/2609.22557. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Algebraic
public import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basic
public import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
public import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Genus.Basic
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.RingTheory.Adjoin.PowerBasis
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Basis
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Conorm
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Degree
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Fibre
import TauCeti.FieldTheory.FunctionField.ConstantExtension.ResidueField
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Unramified
import TauCeti.FieldTheory.FunctionField.Divisor.ProductFormula
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Galois
import TauCeti.FieldTheory.FunctionField.Place.Extension.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.Galois.SquareRoot
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Odd-Degree Hyperelliptic Setup, Interpolation Data, and Degree-Two Places

Standing function-field setup (`finiteDimensional_of_oddModel`, `genus_eq_of_oddModel`,
`placeInfty`, `hyperellipticInvolution`), quadratic interpolation (`interpPoly`, `quotientPoly`,
`functional_equation`), degree-two place characterization (`residueFieldEquivOverMinpoly`,
`degree_eq_two_and_fibre_over_minpoly`), and quadratic constant-extension splitting
(`exists_splitting_constantExtension`) for odd-degree elliptic and hyperelliptic curves
`y² = f(x)` over finite fields of odd characteristic, under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_22557

open Polynomial TauCeti AlgebraicGeometry
open scoped IntermediateField

universe u u₂ v v₂

theorem odd_of_eq_two_mul_add_one {n g : ℕ} (h : n = 2 * g + 1) : Odd n := ⟨g, h⟩

/-! ### Section 1: Standing Odd-Degree Hyperelliptic Setup -/

/-- The coordinate function `x` of `F` viewed over `RatFunc k`. -/
noncomputable def coordX (k F : Type*) [Field k] [Field F] [Algebra (RatFunc k) F] : F :=
  algebraMap (RatFunc k) F RatFunc.X

/-- The function `ξ = x⁻¹`, of valuation `2` at `P_∞`. -/
noncomputable def xi (k F : Type*) [Field k] [Field F] [Algebra (RatFunc k) F] : F :=
  (coordX k F)⁻¹

/-- The local parameter `γ = y x^{-(g+1)}` at `P_∞`. -/
noncomputable def localParamInfty (k : Type*) {F : Type*} [Field k] [Field F]
    [Algebra (RatFunc k) F] (y : F) (g : ℕ) : F :=
  y * (coordX k F)⁻¹ ^ (g + 1)

/-- The `k`-algebra embedding `k[X] →ₐ[k] F` evaluating polynomials at `coordX k F`. -/
noncomputable def polyToF (k F : Type*) [Field k] [Field F] [Algebra (RatFunc k) F]
    [Algebra k F] : k[X] →ₐ[k] F :=
  Polynomial.aeval (coordX k F)

section CoordBase

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra (RatFunc k) F]

theorem coordX_def : coordX k F = algebraMap (RatFunc k) F RatFunc.X := by rfl

theorem coordX_ne_zero : coordX k F ≠ 0 := by
  rw [coordX_def]; exact (_root_.map_ne_zero _).mpr RatFunc.X_ne_zero

theorem xi_def : xi k F = (coordX k F)⁻¹ := by rfl

theorem localParamInfty_def (y : F) (g : ℕ) :
    localParamInfty k y g = y * (coordX k F)⁻¹ ^ (g + 1) := by rfl

section OddModelBase

variable {f : k[X]} {y : F} (hodd : Odd f.natDegree) (hgen : (RatFunc k)⟮y⟯ = ⊤)
  (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
include hodd hgen hy

theorem finrank_ratFunc_eq_two_of_oddModel : Module.finrank (RatFunc k) F = 2 :=
  finrank_ratFunc_eq_two_of_sq_eq_of_odd hodd hgen hy

theorem finiteDimensional_of_oddModel : FiniteDimensional (RatFunc k) F :=
  Module.finite_of_finrank_pos (by
    rw [finrank_ratFunc_eq_two_of_oddModel hodd hgen hy]; exact Nat.zero_lt_two)

theorem isSeparable_of_oddModel (h2 : (2 : k) ≠ 0) : Algebra.IsSeparable (RatFunc k) F := by
  have h2R : (2 : RatFunc k) ≠ 0 := by
    rwa [← map_ofNat (algebraMap k (RatFunc k)) 2, ne_eq, map_eq_zero]
  exact Algebra.isSeparable_of_finrank_eq_two h2R (finrank_ratFunc_eq_two_of_oddModel hodd hgen hy)

end OddModelBase

end CoordBase

section OddModel

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra (RatFunc k) F] [Algebra k F]

theorem polyToF_def : polyToF k F = Polynomial.aeval (coordX k F) := by rfl

theorem polyToF_apply (p : k[X]) : polyToF k F p = Polynomial.aeval (coordX k F) p := by rfl

@[simp] theorem polyToF_X : polyToF k F Polynomial.X = coordX k F := by
  rw [polyToF_apply, aeval_X]

@[simp] theorem polyToF_C (c : k) : polyToF k F (Polynomial.C c) = algebraMap k F c := by
  rw [polyToF_apply, aeval_C]

variable [IsScalarTower k (RatFunc k) F]

theorem transcendental_coordX : Transcendental k (coordX k F) := by
  rw [coordX_def]
  exact (transcendental_algebraMap_iff (algebraMap (RatFunc k) F).injective).mpr
    (RatFunc.transcendental_X (K := k))

theorem polyToF_eq_algebraMap (p : k[X]) :
    polyToF k F p = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) p) := by
  let φ : k[X] →ₐ[k] F :=
    (IsScalarTower.toAlgHom k (RatFunc k) F).comp (IsScalarTower.toAlgHom k k[X] (RatFunc k))
  exact DFunLike.congr_fun
    (Polynomial.algHom_ext (by simp [polyToF_def, φ, coordX_def, RatFunc.algebraMap_X]) :
      polyToF k F = φ) p

theorem polyToF_injective : Function.Injective (polyToF k F) := fun _ _ h ↦ by
  rw [polyToF_eq_algebraMap, polyToF_eq_algebraMap] at h
  exact (RatFunc.algebraMap_injective k) ((algebraMap (RatFunc k) F).injective h)

theorem polyToF_ne_zero {p : k[X]} (hp : p ≠ 0) : polyToF k F p ≠ 0 := fun h ↦
  hp (polyToF_injective (h.trans (map_zero (polyToF k F)).symm))

theorem y_ne_zero_of_oddModel {f : k[X]} (hodd : Odd f.natDegree) {y : F}
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) : y ≠ 0 := by
  intro hy0; rw [hy0, zero_pow two_ne_zero] at hy
  have hf0 : f ≠ 0 := fun hf ↦ Nat.not_odd_zero (by rwa [hf, Polynomial.natDegree_zero] at hodd)
  exact polyToF_ne_zero (F := F) hf0 (by rw [polyToF_eq_algebraMap, ← hy])

section ModelResults

variable {f : k[X]} {y : F} (hodd : Odd f.natDegree) (hgen : (RatFunc k)⟮y⟯ = ⊤)
  (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
include hodd hgen hy

theorem isFunctionField_of_oddModel : IsFunctionField k F := by
  have : FiniteDimensional (RatFunc k) F := finiteDimensional_of_oddModel hodd hgen hy
  exact isFunctionField_iff_functionField.mpr inferInstance

theorem isIntegrallyClosedIn_of_oddModel : IsIntegrallyClosedIn k F :=
  isIntegrallyClosedIn_of_sq_eq_of_odd hodd hgen hy

/-- The unique place `P_∞` of `F / k` lying over `Place.infty k`. -/
noncomputable def placeInfty : Place k F :=
  (Place.existsUnique_restrict_eq_infty_of_sq_eq_of_odd (F := F) hodd hgen hy).choose

theorem placeInfty_def :
    placeInfty hodd hgen hy =
      (Place.existsUnique_restrict_eq_infty_of_sq_eq_of_odd (F := F) hodd hgen hy).choose := by rfl

theorem restrict_placeInfty [FiniteDimensional (RatFunc k) F] :
    (placeInfty hodd hgen hy).restrict k (RatFunc k) = Place.infty k :=
  (Place.existsUnique_restrict_eq_infty_of_sq_eq_of_odd (F := F) hodd hgen hy).choose_spec.1

@[simp] theorem degree_placeInfty : (placeInfty hodd hgen hy).degree = 1 :=
  (Place.existsUnique_restrict_eq_infty_of_sq_eq_of_odd (F := F) hodd hgen hy).choose_spec.2.1

theorem eq_placeInfty_of_restrict_eq_infty [FiniteDimensional (RatFunc k) F] (Q : Place k F)
    (hQ : Q.restrict k (RatFunc k) = Place.infty k) : Q = placeInfty hodd hgen hy :=
  (Place.existsUnique_restrict_eq_infty_of_sq_eq_of_odd (F := F) hodd hgen hy).choose_spec.2.2 Q hQ

theorem ramificationIdx_placeInfty [FiniteDimensional (RatFunc k) F] :
    Place.ramificationIdx (RatFunc k) (placeInfty hodd hgen hy) = 2 := by
  have htot := Place.isTotallyRamified_of_sq_eq_of_odd hodd hgen hy
    (restrict_placeInfty hodd hgen hy)
  rw [Place.isTotallyRamified_iff] at htot
  rw [htot, finrank_ratFunc_eq_two_of_oddModel hodd hgen hy]

@[simp] theorem ord_placeInfty_coordX : (placeInfty hodd hgen hy).ord (coordX k F) = -2 := by
  have : FiniteDimensional (RatFunc k) F := finiteDimensional_of_oddModel hodd hgen hy
  rw [coordX_def, Place.ord_algebraMap_restrict k (RatFunc k), restrict_placeInfty hodd hgen hy,
    ramificationIdx_placeInfty hodd hgen hy, Place.ord_infty, RatFunc.intDegree_X]; norm_num

theorem ord_placeInfty_polyToF (p : k[X]) :
    (placeInfty hodd hgen hy).ord (polyToF k F p) = -(2 * (p.natDegree : ℤ)) := by
  have : FiniteDimensional (RatFunc k) F := finiteDimensional_of_oddModel hodd hgen hy
  rw [polyToF_eq_algebraMap, Place.ord_algebraMap_restrict k (RatFunc k),
    restrict_placeInfty hodd hgen hy, ramificationIdx_placeInfty hodd hgen hy,
    Place.ord_infty, RatFunc.intDegree_polynomial]; ring

theorem ord_polyToF_nonneg_of_ne_placeInfty {Q : Place k F}
    (hQ : Q ≠ placeInfty hodd hgen hy) (p : k[X]) : 0 ≤ Q.ord (polyToF k F p) := by
  have : FiniteDimensional (RatFunc k) F := finiteDimensional_of_oddModel hodd hgen hy
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible (Q.restrict k (RatFunc k)) with
    hinf | ⟨q, hq, hQq⟩
  · exact absurd (eq_placeInfty_of_restrict_eq_infty hodd hgen hy Q hinf) hQ
  · rw [polyToF_eq_algebraMap, Place.ord_algebraMap_eq_of_restrict_eq hq hQq]
    exact mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem ord_y_nonneg_of_ne_placeInfty {Q : Place k F} (hQ : Q ≠ placeInfty hodd hgen hy) :
    0 ≤ Q.ord y := by
  have hsq : 0 ≤ Q.ord (y ^ 2) := by
    rw [hy, ← polyToF_eq_algebraMap]
    exact ord_polyToF_nonneg_of_ne_placeInfty hodd hgen hy hQ f
  rw [Place.ord_pow] at hsq; push_cast at hsq; linarith

theorem polyToF_mem_integers_of_ne_placeInfty {Q : Place k F}
    (hQ : Q ≠ placeInfty hodd hgen hy) (p : k[X]) : polyToF k F p ∈ Q.integers :=
  Q.mem_integers_iff_ord_nonneg.mpr (ord_polyToF_nonneg_of_ne_placeInfty hodd hgen hy hQ p)

theorem coordX_mem_integers_of_ne_placeInfty {Q : Place k F}
    (hQ : Q ≠ placeInfty hodd hgen hy) : coordX k F ∈ Q.integers := by
  simpa only [polyToF_X] using polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hQ Polynomial.X

theorem y_mem_integers_of_ne_placeInfty {Q : Place k F}
    (hQ : Q ≠ placeInfty hodd hgen hy) : y ∈ Q.integers :=
  Q.mem_integers_iff_ord_nonneg.mpr (ord_y_nonneg_of_ne_placeInfty hodd hgen hy hQ)

@[simp] theorem ord_placeInfty_xi : (placeInfty hodd hgen hy).ord (xi k F) = 2 := by
  rw [xi_def, Place.ord_inv, ord_placeInfty_coordX]; norm_num

/-- Pole divisor of any nonzero polynomial `p(x)`: `div_∞(p(x)) = (2 deg p) P_∞`. -/
theorem poles_polyToF (hF : IsFunctionField k F) {p : k[X]} (hp : p ≠ 0) :
    Divisor.poles hF (Units.mk0 (polyToF k F p) (polyToF_ne_zero hp)) =
      ((2 * p.natDegree : ℕ) : ℤ) • WeilDivisor.ofPoint (placeInfty hodd hgen hy) :=
  Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg hF
    (by rw [Units.val_mk0, ord_placeInfty_polyToF hodd hgen hy p]; push_cast; rfl)
    (fun Q hQ ↦ ord_polyToF_nonneg_of_ne_placeInfty hodd hgen hy hQ p)

/-- Pole divisor of `x`: `div_∞(x) = 2 P_∞`. -/
theorem poles_coordX (hF : IsFunctionField k F) :
    Divisor.poles hF (Units.mk0 (coordX k F) coordX_ne_zero) =
      (2 : ℤ) • WeilDivisor.ofPoint (placeInfty hodd hgen hy) := by
  simpa [polyToF_X] using poles_polyToF hodd hgen hy hF (Polynomial.X_ne_zero (R := k))

end ModelResults

section GenusResults

variable {g : ℕ} {f : k[X]} {y : F} (hdeg : f.natDegree = 2 * g + 1)
  (hgen : (RatFunc k)⟮y⟯ = ⊤)
  (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
include hdeg hgen hy

theorem genus_eq_of_oddModel (h2 : (2 : k) ≠ 0) (hf : Squarefree f) : genus k F = g := by
  rw [genus_eq_of_sq_eq h2 hf (by omega) hgen hy, hdeg]; omega

@[simp] theorem ord_placeInfty_y :
    (placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy).ord y = -(2 * (g : ℤ) + 1) := by
  have hodd := odd_of_eq_two_mul_add_one hdeg
  have hsq := congrArg (placeInfty hodd hgen hy).ord hy
  rw [Place.ord_pow, ← polyToF_eq_algebraMap, ord_placeInfty_polyToF hodd hgen hy] at hsq
  have : (placeInfty hodd hgen hy).ord y = -(2 * (g : ℤ) + 1) := by
    rw [hdeg] at hsq; push_cast at hsq; linarith
  exact this

@[simp] theorem ord_placeInfty_localParamInfty :
    (placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy).ord (localParamInfty k y g) = 1 := by
  rw [localParamInfty_def,
    (placeInfty _ hgen hy).ord_mul (y_ne_zero_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hy)
      (pow_ne_zero _ (inv_ne_zero coordX_ne_zero)),
    ord_placeInfty_y hdeg hgen hy, Place.ord_pow, Place.ord_inv, ord_placeInfty_coordX]
  push_cast; ring

theorem isUniformizer_placeInfty_localParamInfty :
    (placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy).valuation.IsUniformizer
      (localParamInfty k y g) :=
  (placeInfty _ hgen hy).isUniformizer_iff_ord_eq_one.mpr
    (ord_placeInfty_localParamInfty hdeg hgen hy)

/-- Pole divisor of `y`: `div_∞(y) = (2g + 1) P_∞`. -/
theorem poles_y (hF : IsFunctionField k F) :
    Divisor.poles hF (Units.mk0 y (y_ne_zero_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hy)) =
      (2 * (g : ℤ) + 1) •
        WeilDivisor.ofPoint (placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy) := by
  simpa using Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg hF
    (z := Units.mk0 y (y_ne_zero_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hy))
    (P := placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy) (n := 2 * g + 1)
    (by rw [Units.val_mk0, ord_placeInfty_y hdeg hgen hy]; push_cast; ring)
    (fun Q hQ ↦ ord_y_nonneg_of_ne_placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy hQ)

end GenusResults

end OddModel

/-! ### Section 2: Hyperelliptic Involution and Conjugate Places -/

section Involution

variable {k : Type u} {F : Type v} [Field k] [Field F]
  [Algebra (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
  {f : k[X]} {y : F} (hodd : Odd f.natDegree) (hgen : (RatFunc k)⟮y⟯ = ⊤)
  (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
include hodd hgen hy

omit [Algebra k F] [IsScalarTower k (RatFunc k) F] in
private noncomputable def involutionOverRatFunc : F ≃ₐ[RatFunc k] F :=
  (exists_algEquiv_apply_eq_neg_of_sq_eq (finrank_ratFunc_eq_two_of_oddModel hodd hgen hy)
    hgen hy).choose

omit [Algebra k F] [IsScalarTower k (RatFunc k) F] in
private theorem involutionOverRatFunc_y : involutionOverRatFunc hodd hgen hy y = -y :=
  (exists_algEquiv_apply_eq_neg_of_sq_eq (finrank_ratFunc_eq_two_of_oddModel hodd hgen hy)
    hgen hy).choose_spec

/-- The hyperelliptic involution `ι : F ≃ₐ[k] F` fixing `RatFunc k` and mapping `y ↦ -y`. -/
noncomputable def hyperellipticInvolution : F ≃ₐ[k] F :=
  (involutionOverRatFunc hodd hgen hy).restrictScalars k

@[simp] theorem hyperellipticInvolution_algebraMap_ratFunc (r : RatFunc k) :
    hyperellipticInvolution hodd hgen hy (algebraMap (RatFunc k) F r) =
      algebraMap (RatFunc k) F r :=
  (involutionOverRatFunc hodd hgen hy).commutes r

@[simp] theorem hyperellipticInvolution_coordX :
    hyperellipticInvolution hodd hgen hy (coordX k F) = coordX k F :=
  hyperellipticInvolution_algebraMap_ratFunc hodd hgen hy RatFunc.X

@[simp] theorem hyperellipticInvolution_y : hyperellipticInvolution hodd hgen hy y = -y :=
  involutionOverRatFunc_y hodd hgen hy

@[simp] theorem hyperellipticInvolution_aeval_poly (p : k[X]) :
    hyperellipticInvolution hodd hgen hy (polyToF k F p) = polyToF k F p := by
  rw [polyToF_eq_algebraMap, hyperellipticInvolution_algebraMap_ratFunc]

@[simp] theorem hyperellipticInvolution_invol (z : F) :
    hyperellipticInvolution hodd hgen hy (hyperellipticInvolution hodd hgen hy z) = z := by
  set σ := involutionOverRatFunc hodd hgen hy
  let eqSub : IntermediateField (RatFunc k) F :=
    (AlgHom.equalizer (σ.toAlgHom.comp σ.toAlgHom) (AlgHom.id (RatFunc k) F)).toIntermediateField
      (fun a ha ↦ by rw [AlgHom.mem_equalizer] at ha ⊢; simp [map_inv₀, ha])
  have htop : (RatFunc k)⟮y⟯ ≤ eqSub := IntermediateField.adjoin_le_iff.mpr fun a ha ↦ by
    rw [Set.mem_singleton_iff.mp ha]
    change σ (σ y) = y
    rw [involutionOverRatFunc_y, map_neg, involutionOverRatFunc_y, neg_neg]
  exact htop (hgen ▸ IntermediateField.mem_top)

@[simp] theorem hyperellipticInvolution_symm :
    (hyperellipticInvolution hodd hgen hy).symm = hyperellipticInvolution hodd hgen hy := by
  ext z; apply (hyperellipticInvolution hodd hgen hy).injective
  rw [AlgEquiv.apply_symm_apply, hyperellipticInvolution_invol]

/-- The hyperelliptic conjugate `P⁻` of a place `P` under the hyperelliptic involution. -/
noncomputable def conjugatePlace (P : Place k F) : Place k F :=
  P.map (hyperellipticInvolution hodd hgen hy)

theorem conjugatePlace_def (P : Place k F) :
    conjugatePlace hodd hgen hy P = P.map (hyperellipticInvolution hodd hgen hy) := by rfl

@[simp] theorem conjugatePlace_invol (P : Place k F) :
    conjugatePlace hodd hgen hy (conjugatePlace hodd hgen hy P) = P := by
  rw [conjugatePlace_def, conjugatePlace_def, Place.map_map,
    show (hyperellipticInvolution hodd hgen hy).trans (hyperellipticInvolution hodd hgen hy) =
      AlgEquiv.refl from AlgEquiv.ext (hyperellipticInvolution_invol hodd hgen hy),
    Place.map_refl]

@[simp] theorem degree_conjugatePlace (P : Place k F) :
    (conjugatePlace hodd hgen hy P).degree = P.degree := Place.degree_map _ _

@[simp] theorem restrict_conjugatePlace [FiniteDimensional (RatFunc k) F] (P : Place k F) :
    (conjugatePlace hodd hgen hy P).restrict k (RatFunc k) = P.restrict k (RatFunc k) :=
  Place.restrict_map_restrictScalars P (involutionOverRatFunc hodd hgen hy)

theorem ord_conjugatePlace_apply (P : Place k F) (z : F) :
    (conjugatePlace hodd hgen hy P).ord (hyperellipticInvolution hodd hgen hy z) = P.ord z :=
  Place.ord_map_apply _ _ _

@[simp] theorem ord_conjugatePlace (P : Place k F) (z : F) :
    (conjugatePlace hodd hgen hy P).ord z = P.ord (hyperellipticInvolution hodd hgen hy z) := by
  rw [conjugatePlace_def, Place.ord_map, hyperellipticInvolution_symm]

@[simp] theorem conjugatePlace_placeInfty :
    conjugatePlace hodd hgen hy (placeInfty hodd hgen hy) = placeInfty hodd hgen hy := by
  have : FiniteDimensional (RatFunc k) F := finiteDimensional_of_oddModel hodd hgen hy
  exact eq_placeInfty_of_restrict_eq_infty hodd hgen hy _
    (by rw [restrict_conjugatePlace, restrict_placeInfty])

end Involution

/-! ### Section 3: Quadratic Field `k₂ / k`, Minimal Polynomial, and Interpolation Lemmas -/

section QuadraticInterpolation

variable {k : Type u} {k₂ : Type u₂} [Field k] [Field k₂] [Algebra k k₂]

theorem irreducible_minpoly_quad (hfin : Module.finrank k k₂ = 2) (α : k₂) :
    Irreducible (minpoly k α) := by
  have : FiniteDimensional k k₂ := Module.finite_of_finrank_pos (by omega)
  exact minpoly.irreducible (Algebra.IsIntegral.isIntegral α)

variable [Finite k]

/-- In any field extension `k₂ / k` of a finite field `k`, `z ^ #k = z ↔ z ∈ k`. -/
theorem pow_card_eq_self_iff (z : k₂) :
    z ^ Nat.card k = z ↔ z ∈ Set.range (algebraMap k k₂) := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]
  refine ⟨fun hz ↦ ?_, fun ⟨c, hc⟩ ↦ hc ▸ by rw [← map_pow, FiniteField.pow_card]⟩
  let p : k₂[X] := Polynomial.X ^ Fintype.card k - Polynomial.X
  have hp_deg : p.natDegree = Fintype.card k := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt (by simp [Fintype.one_lt_card]),
      Polynomial.natDegree_X_pow]
  have hp0 : p ≠ 0 := fun h0 ↦ by
    have := Fintype.one_lt_card (α := k); rw [h0, Polynomial.natDegree_zero] at hp_deg; omega
  let S : Finset k₂ := Finset.univ.image (algebraMap k k₂)
  have hsub : S ⊆ p.roots.toFinset := fun a ha ↦ by
    rcases Finset.mem_image.mp ha with ⟨c, -, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
    simp [p, ← map_pow, FiniteField.pow_card]
  have hle : p.roots.toFinset.card ≤ S.card := (Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' p).trans (by
      rw [hp_deg, Finset.card_image_of_injective _ (algebraMap k k₂).injective, Finset.card_univ]))
  have hzmem : z ∈ S := (Finset.eq_of_subset_of_card_le hsub hle).symm ▸ by
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]; simp [p, hz]
  rcases Finset.mem_image.mp hzmem with ⟨c, -, rfl⟩; exact ⟨c, rfl⟩

private noncomputable def frobHom : k₂ →ₐ[k] k₂ :=
  let _ : Fintype k := Fintype.ofFinite k
  FiniteField.frobeniusAlgHom k k₂

private theorem frobHom_apply (z : k₂) : frobHom (k := k) z = z ^ Nat.card k := by
  let _ : Fintype k := Fintype.ofFinite k; rw [Nat.card_eq_fintype_card]; rfl

theorem pow_card_sq_eq_self (hfin : Module.finrank k k₂ = 2) (z : k₂) :
    (z ^ Nat.card k) ^ Nat.card k = z := by
  let _ : Fintype k := Fintype.ofFinite k
  have : FiniteDimensional k k₂ := Module.finite_of_finrank_pos (by omega)
  have : Finite k₂ := Module.finite_of_finite k
  let _ : Fintype k₂ := Fintype.ofFinite k₂
  rw [← pow_mul, ← sq, Nat.card_eq_fintype_card, ← hfin, ← Module.card_eq_pow_finrank]
  exact FiniteField.pow_card z

section QuadElements

variable (hfin : Module.finrank k k₂ = 2)
include hfin

private theorem mem_range_add_pow_card (α : k₂) :
    α + α ^ Nat.card k ∈ Set.range (algebraMap k k₂) :=
  (pow_card_eq_self_iff (k := k) _).mp (by
    rw [← frobHom_apply, map_add, frobHom_apply, frobHom_apply, pow_card_sq_eq_self hfin α,
      add_comm])

private theorem mem_range_mul_pow_card (α : k₂) :
    α ^ (1 + Nat.card k) ∈ Set.range (algebraMap k k₂) :=
  (pow_card_eq_self_iff (k := k) _).mp (by
    rw [pow_add, pow_one, ← frobHom_apply, map_mul, frobHom_apply, frobHom_apply,
      pow_card_sq_eq_self hfin α, mul_comm])

/-- The trace `σ = α + α^q` descended to `k`. -/
noncomputable def quadTrace (α : k₂) : k := (mem_range_add_pow_card hfin α).choose

@[simp] theorem algebraMap_quadTrace (α : k₂) :
    algebraMap k k₂ (quadTrace hfin α) = α + α ^ Nat.card k :=
  (mem_range_add_pow_card hfin α).choose_spec

/-- The norm `η = α^(1 + q)` descended to `k`. -/
noncomputable def quadNorm (α : k₂) : k := (mem_range_mul_pow_card hfin α).choose

@[simp] theorem algebraMap_quadNorm (α : k₂) :
    algebraMap k k₂ (quadNorm hfin α) = α ^ (1 + Nat.card k) :=
  (mem_range_mul_pow_card hfin α).choose_spec

theorem algebraMap_quadNorm_eq_mul (α : k₂) :
    algebraMap k k₂ (quadNorm hfin α) = α * α ^ Nat.card k := by
  rw [algebraMap_quadNorm, pow_add, pow_one]

section QuadAlpha

variable {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
include hα

/-- The minimal polynomial of `α ∈ k₂ \ k` is `φ(X) = X² - σ X + η`. -/
theorem minpoly_eq_quad :
    minpoly k α =
      Polynomial.X ^ 2 - Polynomial.C (quadTrace hfin α) * Polynomial.X +
        Polynomial.C (quadNorm hfin α) := by
  have : FiniteDimensional k k₂ := Module.finite_of_finrank_pos (by omega)
  have hα_int : IsIntegral k α := Algebra.IsIntegral.isIntegral α
  set φ : k[X] := Polynomial.X ^ 2 - Polynomial.C (quadTrace hfin α) * Polynomial.X +
    Polynomial.C (quadNorm hfin α)
  have hφ_map : φ.map (algebraMap k k₂) =
      (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C (α ^ Nat.card k)) := by
    simp only [φ, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, algebraMap_quadTrace, algebraMap_quadNorm_eq_mul,
      map_add, map_mul]; ring
  have hφ_deg : φ.natDegree = 2 := by
    have h := congrArg Polynomial.natDegree hφ_map
    rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap k k₂).injective,
      Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C] at h
  have hφ_monic : φ.Monic := by
    rw [Polynomial.Monic, ← (algebraMap k k₂).injective.eq_iff, map_one,
      ← Polynomial.leadingCoeff_map_of_injective (algebraMap k k₂).injective, hφ_map]
    exact ((Polynomial.monic_X_sub_C _).mul (Polynomial.monic_X_sub_C _)).leadingCoeff
  have hmin_ge : 2 ≤ (minpoly k α).natDegree := by
    have hpos := minpoly.natDegree_pos hα_int
    by_contra hlt
    have h1 : (minpoly k α).natDegree = 1 := by omega
    have hlin := Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq h1)
    rw [show (minpoly k α).coeff 1 = 1 from h1 ▸ (minpoly.monic hα_int).leadingCoeff,
      map_one, one_mul] at hlin
    have hroot := minpoly.aeval k α
    rw [hlin, map_add, aeval_X, aeval_C] at hroot
    exact hα ⟨-(minpoly k α).coeff 0, by rw [map_neg]; linear_combination -hroot⟩
  rcases minpoly.dvd k α (by rw [← Polynomial.eval_map_algebraMap, hφ_map]; simp) with ⟨r, hr⟩
  have hr0 : r ≠ 0 := fun h ↦ hφ_monic.ne_zero (by rw [hr, h, mul_zero])
  have hmul_deg := congrArg Polynomial.natDegree hr
  rw [hφ_deg, Polynomial.natDegree_mul (minpoly.ne_zero hα_int) hr0] at hmul_deg
  have hrdeg : r.natDegree = 0 := by omega
  have hrlc : r.leadingCoeff = 1 := by
    have := congrArg Polynomial.leadingCoeff hr
    rw [Polynomial.leadingCoeff_mul, hφ_monic.leadingCoeff,
      (minpoly.monic hα_int).leadingCoeff, one_mul] at this
    exact this.symm
  have hr1 : r = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hrdeg]
    simpa [Polynomial.leadingCoeff, hrdeg] using congrArg Polynomial.C hrlc
  rw [hr, hr1, mul_one]

theorem minpoly_map_eq_mul :
    (minpoly k α).map (algebraMap k k₂) =
      (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C (α ^ Nat.card k)) := by
  rw [minpoly_eq_quad hfin hα]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, algebraMap_quadTrace, algebraMap_quadNorm_eq_mul,
    map_add, map_mul]; ring

@[simp] theorem natDegree_minpoly_quad : (minpoly k α).natDegree = 2 := by
  have h := congrArg Polynomial.natDegree (minpoly_map_eq_mul hfin hα)
  rwa [Polynomial.natDegree_map_eq_of_injective (algebraMap k k₂).injective,
    Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _),
    Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C] at h

theorem discriminant_ne_zero : quadTrace hfin α ^ 2 - 4 * quadNorm hfin α ≠ 0 := fun h0 ↦ by
  have h1 := congrArg (algebraMap k k₂) h0
  simp only [map_sub, map_pow, map_mul, map_ofNat, map_zero, algebraMap_quadTrace,
    algebraMap_quadNorm_eq_mul] at h1
  have hsq : (α - α ^ Nat.card k) ^ 2 = 0 := by linear_combination h1
  exact hα ((pow_card_eq_self_iff α).mp (sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)).symm)

/-- Away from characteristic `2`, the discriminant `σ² - 4η` is a non-square in `k`. -/
theorem discriminant_not_isSquare (h2 : (2 : k) ≠ 0) :
    ¬ IsSquare (quadTrace hfin α ^ 2 - 4 * quadNorm hfin α) := by
  rintro ⟨d, hd⟩
  have h1 := congrArg (algebraMap k k₂) hd
  simp only [map_sub, map_pow, map_mul, map_ofNat, algebraMap_quadTrace,
    algebraMap_quadNorm_eq_mul] at h1
  have hsq : (α - α ^ Nat.card k) ^ 2 = (algebraMap k k₂ d) ^ 2 := by linear_combination h1
  have h2k₂ : (2 : k₂) ≠ 0 := by rwa [← map_ofNat (algebraMap k k₂) 2, ne_eq, map_eq_zero]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · exact hα ⟨(quadTrace hfin α + d) / 2, by
      rw [map_div₀, map_add, map_ofNat, algebraMap_quadTrace]
      exact (div_eq_iff h2k₂).mpr (by linear_combination -hpos)⟩
  · exact hα ⟨(quadTrace hfin α - d) / 2, by
      rw [map_div₀, map_sub, map_ofNat, algebraMap_quadTrace]
      exact (div_eq_iff h2k₂).mpr (by linear_combination -hneg)⟩

omit hfin in
private theorem sub_pow_card_ne_zero : α ^ Nat.card k - α ≠ 0 := fun h ↦
  hα ((pow_card_eq_self_iff α).mp (sub_eq_zero.mp h))

private theorem mem_range_interpSlope (β : k₂) :
    (β ^ Nat.card k - β) / (α ^ Nat.card k - α) ∈ Set.range (algebraMap k k₂) :=
  (pow_card_eq_self_iff (k := k) _).mp (by
    rw [← frobHom_apply, map_div₀, map_sub, map_sub, frobHom_apply, frobHom_apply,
      frobHom_apply, frobHom_apply, pow_card_sq_eq_self hfin β, pow_card_sq_eq_self hfin α]
    have hne := sub_pow_card_ne_zero hα
    rw [div_eq_div_iff (fun h ↦ hne (by linear_combination -h)) hne]; ring)

/-- The slope `ℓ₁ = (β^q - β)/(α^q - α)` descended to `k`. -/
noncomputable def interpSlope (β : k₂) : k := (mem_range_interpSlope hfin hα β).choose

@[simp] theorem algebraMap_interpSlope (β : k₂) :
    algebraMap k k₂ (interpSlope hfin hα β) = (β ^ Nat.card k - β) / (α ^ Nat.card k - α) :=
  (mem_range_interpSlope hfin hα β).choose_spec

private theorem mem_range_interpIntercept (β : k₂) :
    β - algebraMap k k₂ (interpSlope hfin hα β) * α ∈ Set.range (algebraMap k k₂) :=
  (pow_card_eq_self_iff (k := k) _).mp (by
    rw [← frobHom_apply, map_sub, map_mul, AlgHom.commutes, frobHom_apply, frobHom_apply,
      algebraMap_interpSlope]
    have hne := sub_pow_card_ne_zero hα; field_simp [hne]; ring)

/-- The intercept `ℓ₀ = β - ℓ₁ α` descended to `k`. -/
noncomputable def interpIntercept (β : k₂) : k := (mem_range_interpIntercept hfin hα β).choose

@[simp] theorem algebraMap_interpIntercept (β : k₂) :
    algebraMap k k₂ (interpIntercept hfin hα β) =
      β - algebraMap k k₂ (interpSlope hfin hα β) * α :=
  (mem_range_interpIntercept hfin hα β).choose_spec

/-- The unique linear polynomial `λ(X) = ℓ₀ + ℓ₁ X ∈ k[X]` with `λ(α) = β` and `λ(α^q) = β^q`. -/
noncomputable def interpPoly (β : k₂) : k[X] :=
  Polynomial.C (interpIntercept hfin hα β) + Polynomial.C (interpSlope hfin hα β) * Polynomial.X

theorem interpPoly_def (β : k₂) :
    interpPoly hfin hα β =
      Polynomial.C (interpIntercept hfin hα β) +
        Polynomial.C (interpSlope hfin hα β) * Polynomial.X := by rfl

theorem natDegree_interpPoly_le_one (β : k₂) : (interpPoly hfin hα β).natDegree ≤ 1 := by
  rw [interpPoly_def]
  exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
    ((Polynomial.natDegree_mul_le).trans (by simp)))

@[simp] theorem aeval_interpPoly (β : k₂) : Polynomial.aeval α (interpPoly hfin hα β) = β := by
  rw [interpPoly_def, map_add, map_mul, aeval_C, aeval_C, aeval_X, algebraMap_interpIntercept]
  ring

@[simp] theorem aeval_pow_card_interpPoly (β : k₂) :
    Polynomial.aeval (α ^ Nat.card k) (interpPoly hfin hα β) = β ^ Nat.card k := by
  rw [← frobHom_apply, ← frobHom_apply, Polynomial.aeval_algHom_apply, aeval_interpPoly]

theorem eq_interpPoly_of_aeval_eq (β : k₂) {lam : k[X]} (hdeg : lam.natDegree ≤ 1)
    (heval : Polynomial.aeval α lam = β) : lam = interpPoly hfin hα β := by
  by_contra hne
  have hle := Polynomial.natDegree_le_of_dvd (minpoly.dvd k α (by simp [heval]))
    (sub_ne_zero.mpr hne)
  have := (Polynomial.natDegree_sub_le lam (interpPoly hfin hα β)).trans
    (max_le hdeg (natDegree_interpPoly_le_one hfin hα β))
  rw [natDegree_minpoly_quad hfin hα] at hle; omega

/-- **Lemma 3.1**: existence and uniqueness of the interpolating polynomial
`λ` of degree `≤ 1` over `k`. -/
theorem existsUnique_interpPoly (β : k₂) :
    ∃! lam : k[X], lam.natDegree ≤ 1 ∧
      Polynomial.aeval α lam = β ∧ Polynomial.aeval (α ^ Nat.card k) lam = β ^ Nat.card k :=
  ⟨interpPoly hfin hα β,
    ⟨natDegree_interpPoly_le_one hfin hα β, aeval_interpPoly hfin hα β,
      aeval_pow_card_interpPoly hfin hα β⟩,
    fun _ ⟨hdeg, heval, _⟩ ↦ eq_interpPoly_of_aeval_eq hfin hα β hdeg heval⟩

@[simp] theorem interpSlope_eq_zero_iff (β : k₂) :
    interpSlope hfin hα β = 0 ↔ β ∈ Set.range (algebraMap k k₂) := by
  rw [← (algebraMap k k₂).injective.eq_iff, map_zero, algebraMap_interpSlope,
    div_eq_zero_iff, sub_eq_zero, or_iff_left (sub_pow_card_ne_zero hα), pow_card_eq_self_iff]

theorem interpPoly_eq_C_iff (β : k₂) (b : k) :
    interpPoly hfin hα β = Polynomial.C b ↔ algebraMap k k₂ b = β :=
  ⟨fun h ↦ by simpa [aeval_C] using (congrArg (Polynomial.aeval α) h).symm,
   fun h ↦ (eq_interpPoly_of_aeval_eq hfin hα β (by simp) (by simp [h])).symm⟩

theorem mem_range_algebraMap_iff_interpPoly_eq_C (β : k₂) :
    (∃ b : k, algebraMap k k₂ b = β) ↔ ∃ b : k, interpPoly hfin hα β = Polynomial.C b := by
  simp only [interpPoly_eq_C_iff]

/-- **Lemma 3.2**: divisibility `φ ∣ f - λ²` in `k[X]`. -/
theorem minpoly_dvd_sub_interpPoly_sq {f : k[X]} {β : k₂} (hβ : β ^ 2 = Polynomial.aeval α f) :
    minpoly k α ∣ f - (interpPoly hfin hα β) ^ 2 :=
  minpoly.dvd k α (by simp [hβ])

/-- **Lemma 3.2**: the quotient polynomial `h = (f - λ²) / φ ∈ k[X]`. -/
noncomputable def quotientPoly (f : k[X]) (β : k₂) : k[X] :=
  (f - (interpPoly hfin hα β) ^ 2) /ₘ minpoly k α

theorem quotientPoly_def (f : k[X]) (β : k₂) :
    quotientPoly hfin hα f β = (f - (interpPoly hfin hα β) ^ 2) /ₘ minpoly k α := by rfl

theorem minpoly_mul_quotientPoly {f : k[X]} {β : k₂} (hβ : β ^ 2 = Polynomial.aeval α f) :
    minpoly k α * quotientPoly hfin hα f β = f - (interpPoly hfin hα β) ^ 2 := by
  have : FiniteDimensional k k₂ := Module.finite_of_finrank_pos (by omega)
  have hmod : (f - (interpPoly hfin hα β) ^ 2) %ₘ minpoly k α = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd (minpoly.monic (Algebra.IsIntegral.isIntegral α))).mpr
      (minpoly_dvd_sub_interpPoly_sq hfin hα hβ)
  have hdiv := Polynomial.modByMonic_add_div (f - (interpPoly hfin hα β) ^ 2) (minpoly k α)
  rw [hmod, zero_add] at hdiv; exact hdiv

private theorem natDegree_interpPoly_sq_lt {g : ℕ} (hg : 1 ≤ g) {f : k[X]}
    (hdeg : f.natDegree = 2 * g + 1) (β : k₂) :
    ((interpPoly hfin hα β) ^ 2).natDegree < f.natDegree := by
  have hle : ((interpPoly hfin hα β) ^ 2).natDegree ≤ 2 :=
    (Polynomial.natDegree_pow_le).trans
      ((Nat.mul_le_mul_left 2 (natDegree_interpPoly_le_one hfin hα β)).trans (by norm_num))
  omega

theorem quotientPoly_ne_zero {g : ℕ} (hg : 1 ≤ g) {f : k[X]} (hdeg : f.natDegree = 2 * g + 1)
    {β : k₂} (hβ : β ^ 2 = Polynomial.aeval α f) : quotientPoly hfin hα f β ≠ 0 := fun h0 ↦ by
  have hmul := minpoly_mul_quotientPoly hfin hα hβ
  rw [h0, mul_zero] at hmul
  have hsub := Polynomial.natDegree_sub_eq_left_of_natDegree_lt
    (natDegree_interpPoly_sq_lt hfin hα hg hdeg β)
  rw [← hmul, Polynomial.natDegree_zero] at hsub; omega

/-- **Lemma 3.2**: `deg h = 2g - 1`. -/
theorem natDegree_quotientPoly {g : ℕ} (hg : 1 ≤ g) {f : k[X]}
    (hdeg : f.natDegree = 2 * g + 1) {β : k₂} (hβ : β ^ 2 = Polynomial.aeval α f) :
    (quotientPoly hfin hα f β).natDegree = 2 * g - 1 := by
  have : FiniteDimensional k k₂ := Module.finite_of_finrank_pos (by omega)
  have hmul := congrArg Polynomial.natDegree (minpoly_mul_quotientPoly hfin hα hβ)
  rw [Polynomial.natDegree_mul (minpoly.ne_zero (Algebra.IsIntegral.isIntegral α))
      (quotientPoly_ne_zero hfin hα hg hdeg hβ), natDegree_minpoly_quad hfin hα,
    Polynomial.natDegree_sub_eq_left_of_natDegree_lt
      (natDegree_interpPoly_sq_lt hfin hα hg hdeg β), hdeg] at hmul
  omega

/-- **Lemma 3.2**: `h` and `f` have the same leading coefficient. -/
theorem leadingCoeff_quotientPoly {g : ℕ} (hg : 1 ≤ g) {f : k[X]}
    (hdeg : f.natDegree = 2 * g + 1) {β : k₂} (hβ : β ^ 2 = Polynomial.aeval α f) :
    (quotientPoly hfin hα f β).leadingCoeff = f.leadingCoeff := by
  have : FiniteDimensional k k₂ := Module.finite_of_finrank_pos (by omega)
  have hmul := congrArg Polynomial.leadingCoeff (minpoly_mul_quotientPoly hfin hα hβ)
  rwa [Polynomial.leadingCoeff_mul, (minpoly.monic (Algebra.IsIntegral.isIntegral α)).leadingCoeff,
    one_mul, Polynomial.leadingCoeff_sub_of_degree_lt
      (Polynomial.degree_lt_degree (natDegree_interpPoly_sq_lt hfin hα hg hdeg β))] at hmul

/-- The shifted coordinate `t = y - λ(x)` in `F`. -/
noncomputable def shiftedY {F : Type v} [Field F] [Algebra (RatFunc k) F] [Algebra k F]
    (β : k₂) (y : F) : F :=
  y - polyToF k F (interpPoly hfin hα β)

theorem shiftedY_def {F : Type v} [Field F] [Algebra (RatFunc k) F] [Algebra k F]
    (β : k₂) (y : F) : shiftedY hfin hα β y = y - polyToF k F (interpPoly hfin hα β) := by rfl

/-- The functional equation `t² + 2 λ(x) t = φ(x) h(x)`. -/
theorem functional_equation {F : Type v} [Field F] [Algebra (RatFunc k) F] [Algebra k F]
    [IsScalarTower k (RatFunc k) F] {f : k[X]} {β : k₂} (hβ : β ^ 2 = Polynomial.aeval α f)
    {y : F} (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    shiftedY hfin hα β y ^ 2 +
        2 * polyToF k F (interpPoly hfin hα β) * shiftedY hfin hα β y =
      polyToF k F (minpoly k α) * polyToF k F (quotientPoly hfin hα f β) := by
  have hy' : polyToF k F f = y ^ 2 := by rw [polyToF_eq_algebraMap, hy]
  rw [shiftedY_def, ← map_mul, minpoly_mul_quotientPoly hfin hα hβ, map_sub, map_pow, hy']; ring

private theorem adjoin_alpha_eq_top : Algebra.adjoin k ({α} : Set k₂) = ⊤ := by
  have : FiniteDimensional k k₂ := Module.finite_of_finrank_pos (by omega)
  let pb := Algebra.adjoin.powerBasis (Algebra.IsIntegral.isIntegral (R := k) α)
  exact Subalgebra.toSubmodule.injective (Submodule.eq_top_of_finrank_eq (by
    change Module.finrank k (Algebra.adjoin k ({α} : Set k₂)) = Module.finrank k k₂
    rw [pb.finrank, Algebra.adjoin.powerBasis_dim, natDegree_minpoly_quad hfin hα, hfin]))

private noncomputable def quadPowerBasis : PowerBasis k k₂ :=
  let _ : FiniteDimensional k k₂ := Module.finite_of_finrank_pos (by omega)
  PowerBasis.ofAdjoinEqTop (Algebra.IsIntegral.isIntegral (R := k) α)
    (adjoin_alpha_eq_top hfin hα)

private theorem quadPowerBasis_gen : (quadPowerBasis hfin hα).gen = α := rfl

end QuadAlpha

end QuadElements

end QuadraticInterpolation

/-! ### Section 4: The Degree-Two Places `P` and `P⁻` over `Place.adicOfIrreducible hφ` -/

section DegreeTwoPlaces

variable {k : Type u} {k₂ : Type u₂} {F : Type v}
  [Field k] [Field k₂] [Algebra k k₂]
  [Field F] [Algebra (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
  (hfin : Module.finrank k k₂ = 2) {α : k₂} {f : k[X]} {y : F}
  (hodd : Odd f.natDegree) (hgen : (RatFunc k)⟮y⟯ = ⊤)
  (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
include hfin hodd hgen hy

section OverMinpoly

variable [FiniteDimensional (RatFunc k) F] {P : Place k F}
  (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
include hP

theorem ne_placeInfty_of_restrict_eq_minpoly : P ≠ placeInfty hodd hgen hy := by
  intro hEq; rw [hEq, restrict_placeInfty] at hP
  exact Place.adicOfIrreducible_ne_infty _ hP.symm

theorem conjugate_ne_placeInfty :
    conjugatePlace hodd hgen hy P ≠ placeInfty hodd hgen hy :=
  ne_placeInfty_of_restrict_eq_minpoly hfin hodd hgen hy (by rw [restrict_conjugatePlace, hP])

theorem ramificationIdx_eq_one_over_minpoly (h2 : (2 : k) ≠ 0) (hf : Squarefree f)
    (hfα : Polynomial.aeval α f ≠ 0) : Place.ramificationIdx (RatFunc k) P = 1 := by
  have : Algebra.IsSeparable (RatFunc k) F := isSeparable_of_oddModel hodd hgen hy h2
  exact Place.ramificationIdx_eq_one_of_restrict_eq h2 hf hgen hy (irreducible_minpoly_quad hfin α)
    (fun hd ↦ hfα ((minpoly.dvd_iff).mp hd)) hP

theorem ord_polyToF_minpoly_eq_one (h2 : (2 : k) ≠ 0) (hf : Squarefree f)
    (hfα : Polynomial.aeval α f ≠ 0) : P.ord (polyToF k F (minpoly k α)) = 1 := by
  rw [polyToF_eq_algebraMap, Place.ord_algebraMap_restrict k (RatFunc k), hP,
    ramificationIdx_eq_one_over_minpoly hfin hodd hgen hy hP h2 hf hfα,
    Place.ord_adicOfIrreducible_algebraMap_irreducible (irreducible_minpoly_quad hfin α)
      (irreducible_minpoly_quad hfin α)]
  simp

omit hodd hgen in
theorem ord_y_eq_zero_over_minpoly (hfα : Polynomial.aeval α f ≠ 0) : P.ord y = 0 := by
  have hsq := congrArg P.ord hy
  rw [Place.ord_pow, Place.ord_algebraMap_eq_of_restrict_eq (irreducible_minpoly_quad hfin α) hP,
    multiplicity_eq_zero_of_not_dvd (fun hd ↦ hfα ((minpoly.dvd_iff).mp hd))] at hsq
  push_cast at hsq; omega

theorem residue_polyToF_minpoly_eq_zero :
    IsLocalRing.residue P.integers
      ⟨polyToF k F (minpoly k α), polyToF_mem_integers_of_ne_placeInfty hodd hgen hy
        (ne_placeInfty_of_restrict_eq_minpoly hfin hodd hgen hy hP) (minpoly k α)⟩ = 0 := by
  refine (P.residue_eq_zero_iff_ord_pos
    (polyToF_ne_zero (irreducible_minpoly_quad hfin α).ne_zero)).mpr ?_
  dsimp only; rw [polyToF_eq_algebraMap]
  exact Place.ord_algebraMap_pos_of_restrict_eq (irreducible_minpoly_quad hfin α) hP
    (irreducible_minpoly_quad hfin α).ne_zero dvd_rfl

end OverMinpoly

section FiniteFieldPlaces

variable [Finite k] (hα : α ∉ Set.range (algebraMap k k₂))
include hα

/-- Pole divisor of `u = φ(x)`: `div_∞(φ(x)) = 4 P_∞`. -/
theorem poles_u (hF : IsFunctionField k F) :
    Divisor.poles hF
      (Units.mk0 (polyToF k F (minpoly k α))
        (polyToF_ne_zero (irreducible_minpoly_quad hfin α).ne_zero)) =
      (4 : ℤ) • WeilDivisor.ofPoint (placeInfty hodd hgen hy) := by
  have h := poles_polyToF hodd hgen hy hF (irreducible_minpoly_quad hfin α).ne_zero
  rw [natDegree_minpoly_quad hfin hα] at h; simpa using h

private theorem ord_conjugate_shiftedY (β : k₂) (P : Place k F) :
    (conjugatePlace hodd hgen hy P).ord (shiftedY hfin hα β y) =
      P.ord (y + polyToF k F (interpPoly hfin hα β)) := by
  rw [ord_conjugatePlace, shiftedY_def, map_sub, hyperellipticInvolution_y,
    hyperellipticInvolution_aeval_poly,
    show -y - polyToF k F (interpPoly hfin hα β) =
      -(y + polyToF k F (interpPoly hfin hα β)) by ring, Place.ord_neg]

section OverMinpolyFinite

variable [FiniteDimensional (RatFunc k) F] {P : Place k F}
  (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
include hP

omit hodd hgen hy in
theorem ord_polyToF_interpPoly_eq_zero_over_minpoly {β : k₂} (hβ0 : β ≠ 0) :
    P.ord (polyToF k F (interpPoly hfin hα β)) = 0 := by
  rw [polyToF_eq_algebraMap,
    Place.ord_algebraMap_eq_of_restrict_eq (irreducible_minpoly_quad hfin α) hP,
    multiplicity_eq_zero_of_not_dvd (fun hd ↦
      hβ0 (by simpa [aeval_interpPoly] using (minpoly.dvd_iff).mp hd))]
  simp

private theorem aeval_residue_coordX_minpoly_eq_zero :
    Polynomial.aeval
        (IsLocalRing.residue P.integers
          ⟨coordX k F, coordX_mem_integers_of_ne_placeInfty hodd hgen hy
            (ne_placeInfty_of_restrict_eq_minpoly hfin hodd hgen hy hP)⟩)
        (minpoly k (quadPowerBasis hfin hα).gen) = 0 := by
  rw [quadPowerBasis_gen, ← Place.residue_aeval]
  have hsub : Polynomial.aeval
      (⟨coordX k F, coordX_mem_integers_of_ne_placeInfty hodd hgen hy
        (ne_placeInfty_of_restrict_eq_minpoly hfin hodd hgen hy hP)⟩ : P.integers)
      (minpoly k α) =
      ⟨polyToF k F (minpoly k α), polyToF_mem_integers_of_ne_placeInfty hodd hgen hy
        (ne_placeInfty_of_restrict_eq_minpoly hfin hodd hgen hy hP) (minpoly k α)⟩ :=
    Subtype.ext ((Place.coe_aeval_integers _ _ _).trans (polyToF_apply _).symm)
  rw [hsub]; exact residue_polyToF_minpoly_eq_zero hfin hodd hgen hy hP

variable (hPdeg : P.degree = 2)
include hPdeg

/-- The `k`-algebra isomorphism `k₂ ≃ₐ[k] P.ResidueField` sending `α ↦ x(P)`. -/
noncomputable def residueFieldEquivOverMinpoly : k₂ ≃ₐ[k] P.ResidueField :=
  let _ : FiniteDimensional k k₂ := Module.finite_of_finrank_pos (by omega)
  let _ : FiniteDimensional k P.ResidueField :=
    P.finiteDimensional_residueField (isFunctionField_of_oddModel hodd hgen hy)
  let φhom : k₂ →ₐ[k] P.ResidueField :=
    (quadPowerBasis hfin hα).lift _ (aeval_residue_coordX_minpoly_eq_zero hfin hodd hgen hy hα hP)
  have hdim : Module.finrank k P.ResidueField = Module.finrank k k₂ := by
    rw [← Place.degree_eq_finrank, hfin, hPdeg]
  AlgEquiv.ofBijective φhom
    ⟨φhom.injective,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim.symm).mp φhom.injective⟩

@[simp] theorem residueFieldEquivOverMinpoly_alpha :
    residueFieldEquivOverMinpoly hfin hodd hgen hy hα hP hPdeg α =
      IsLocalRing.residue P.integers
        ⟨coordX k F, coordX_mem_integers_of_ne_placeInfty hodd hgen hy
          (ne_placeInfty_of_restrict_eq_minpoly hfin hodd hgen hy hP)⟩ :=
  (quadPowerBasis hfin hα).lift_gen _ (aeval_residue_coordX_minpoly_eq_zero hfin hodd hgen hy hα hP)

theorem residueFieldEquivOverMinpoly_beta {β : k₂} (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) :
    residueFieldEquivOverMinpoly hfin hodd hgen hy hα hP hPdeg β =
      IsLocalRing.residue P.integers
        ⟨y, y_mem_integers_of_ne_placeInfty hodd hgen hy
          (ne_placeInfty_of_restrict_eq_minpoly hfin hodd hgen hy hP)⟩ := by
  have hPinf := ne_placeInfty_of_restrict_eq_minpoly hfin hodd hgen hy hP
  have hxint := coordX_mem_integers_of_ne_placeInfty hodd hgen hy hPinf
  have hyint := y_mem_integers_of_ne_placeInfty hodd hgen hy hPinf
  set e := residueFieldEquivOverMinpoly hfin hodd hgen hy hα hP hPdeg
  have heβ : e β = IsLocalRing.residue P.integers
      (Polynomial.aeval (⟨coordX k F, hxint⟩ : P.integers) (interpPoly hfin hα β)) := by
    calc e β = e (Polynomial.aeval α (interpPoly hfin hα β)) := by rw [aeval_interpPoly]
      _ = Polynomial.aeval (e α) (interpPoly hfin hα β) :=
        (Polynomial.aeval_algHom_apply e.toAlgHom α _).symm
      _ = IsLocalRing.residue P.integers _ := by
        rw [residueFieldEquivOverMinpoly_alpha, Place.residue_aeval]
  rw [heβ]
  have hsub : (⟨y, hyint⟩ : P.integers) -
      Polynomial.aeval (⟨coordX k F, hxint⟩ : P.integers) (interpPoly hfin hα β) =
      ⟨shiftedY hfin hα β y, P.mem_integers_iff_ord_nonneg.mpr (by omega)⟩ :=
    Subtype.ext (by simp [Place.coe_aeval_integers, shiftedY_def, polyToF_apply])
  have hres0 : IsLocalRing.residue P.integers
      ⟨shiftedY hfin hα β y, P.mem_integers_iff_ord_nonneg.mpr (by omega)⟩ = 0 := by
    by_cases ht0 : shiftedY hfin hα β y = 0
    · rw [show (⟨shiftedY hfin hα β y, _⟩ : P.integers) = 0 from Subtype.ext ht0, map_zero]
    · exact (P.residue_eq_zero_iff_ord_pos ht0).mpr (by dsimp only; omega)
  exact (sub_eq_zero.mp (by rw [← map_sub, hsub, hres0])).symm

/-- The `k`-algebra isomorphism `k₂ ≃ₐ[k] (P⁻).ResidueField` sending `α ↦ x(P⁻)`, `-β ↦ y(P⁻)`. -/
noncomputable def residueFieldEquivConjugate :
    k₂ ≃ₐ[k] (conjugatePlace hodd hgen hy P).ResidueField :=
  (residueFieldEquivOverMinpoly hfin hodd hgen hy hα hP hPdeg).trans
    (Place.residueFieldEquivMap (hyperellipticInvolution hodd hgen hy) P)

@[simp] theorem residueFieldEquivConjugate_alpha :
    residueFieldEquivConjugate hfin hodd hgen hy hα hP hPdeg α =
      IsLocalRing.residue (conjugatePlace hodd hgen hy P).integers
        ⟨coordX k F, coordX_mem_integers_of_ne_placeInfty hodd hgen hy
          (conjugate_ne_placeInfty hfin hodd hgen hy hP)⟩ := by
  change Place.residueFieldEquivMap _ P
      (residueFieldEquivOverMinpoly hfin hodd hgen hy hα hP hPdeg α) = _
  rw [residueFieldEquivOverMinpoly_alpha, Place.residueFieldEquivMap_residue]
  congr 1
  exact Subtype.ext (by rw [Place.coe_integersEquivMap, hyperellipticInvolution_coordX])

theorem residueFieldEquivConjugate_neg_beta {β : k₂} (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) :
    residueFieldEquivConjugate hfin hodd hgen hy hα hP hPdeg (-β) =
      IsLocalRing.residue (conjugatePlace hodd hgen hy P).integers
        ⟨y, y_mem_integers_of_ne_placeInfty hodd hgen hy
          (conjugate_ne_placeInfty hfin hodd hgen hy hP)⟩ := by
  change Place.residueFieldEquivMap _ P
      (residueFieldEquivOverMinpoly hfin hodd hgen hy hα hP hPdeg (-β)) = _
  rw [map_neg, residueFieldEquivOverMinpoly_beta hfin hodd hgen hy hα hP hPdeg ht,
    map_neg, Place.residueFieldEquivMap_residue, ← map_neg]
  congr 1
  exact Subtype.ext (by simp [Place.coe_integersEquivMap, hyperellipticInvolution_y])

theorem residue_coordX_notMem_range :
    IsLocalRing.residue P.integers
        ⟨coordX k F, coordX_mem_integers_of_ne_placeInfty hodd hgen hy
          (ne_placeInfty_of_restrict_eq_minpoly hfin hodd hgen hy hP)⟩ ∉
      Set.range (algebraMap k P.ResidueField) := by
  rintro ⟨c, hc⟩
  set e := residueFieldEquivOverMinpoly hfin hodd hgen hy hα hP hPdeg
  rw [← residueFieldEquivOverMinpoly_alpha hfin hodd hgen hy hα hP hPdeg, ← e.commutes c] at hc
  exact hα ⟨c, e.injective hc⟩

theorem residue_coordX_conjugate_notMem_range :
    IsLocalRing.residue (conjugatePlace hodd hgen hy P).integers
        ⟨coordX k F, coordX_mem_integers_of_ne_placeInfty hodd hgen hy
          (conjugate_ne_placeInfty hfin hodd hgen hy hP)⟩ ∉
      Set.range (algebraMap k (conjugatePlace hodd hgen hy P).ResidueField) := by
  rintro ⟨c, hc⟩
  set e := residueFieldEquivConjugate hfin hodd hgen hy hα hP hPdeg
  rw [← residueFieldEquivConjugate_alpha hfin hodd hgen hy hα hP hPdeg, ← e.commutes c] at hc
  exact hα ⟨c, e.injective hc⟩

theorem residue_y_mem_range_iff {β : k₂} (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) :
    IsLocalRing.residue P.integers
        ⟨y, y_mem_integers_of_ne_placeInfty hodd hgen hy
          (ne_placeInfty_of_restrict_eq_minpoly hfin hodd hgen hy hP)⟩ ∈
      Set.range (algebraMap k P.ResidueField) ↔ β ∈ Set.range (algebraMap k k₂) := by
  set e := residueFieldEquivOverMinpoly hfin hodd hgen hy hα hP hPdeg
  rw [← residueFieldEquivOverMinpoly_beta hfin hodd hgen hy hα hP hPdeg ht]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, e.injective ((e.commutes c).trans hc)⟩,
         fun ⟨c, hc⟩ ↦ ⟨c, (e.commutes c).symm.trans (congrArg e hc)⟩⟩

end OverMinpolyFinite

end FiniteFieldPlaces

end DegreeTwoPlaces

section SplittingOverMinpoly

variable {k : Type u} {k₂ : Type u₂} {F : Type v}
  [Field k] [Finite k] [Field k₂] [Algebra k k₂]
  [Field F] [Algebra (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F]
  (h2 : (2 : k) ≠ 0) (hfin : Module.finrank k k₂ = 2) {α : k₂}
  (hα : α ∉ Set.range (algebraMap k k₂)) {g : ℕ} (hg : 1 ≤ g) {f : k[X]} (hf : Squarefree f)
  (hdeg : f.natDegree = 2 * g + 1) {β : k₂} (hβ : β ^ 2 = Polynomial.aeval α f)
  (hfα : Polynomial.aeval α f ≠ 0) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
  (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
include h2 hfin hα hg hf hdeg hβ hfα hgen hy

section WithPlace

variable {P : Place k F}
  (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
include hP

/-- At any place `P` over `Place.adicOfIrreducible hφ` with `f(α) = β² ≠ 0`,
`0 ≤ v_P(t)`, `0 ≤ v_P(y + λ(x))`, and `1 ≤ v_P(t) ↔ v_P(y + λ(x)) = 0`. -/
theorem ord_shiftedY_dichotomy :
    0 ≤ P.ord (shiftedY hfin hα β y) ∧
      0 ≤ P.ord (y + polyToF k F (interpPoly hfin hα β)) ∧
      (1 ≤ P.ord (shiftedY hfin hα β y) ↔
        P.ord (y + polyToF k F (interpPoly hfin hα β)) = 0) := by
  have hodd := odd_of_eq_two_mul_add_one hdeg
  have hPinf := ne_placeInfty_of_restrict_eq_minpoly hfin hodd hgen hy hP
  have hβ0 : β ≠ 0 := fun h ↦ hfα (by rw [← hβ, h, zero_pow two_ne_zero])
  have hyint := y_mem_integers_of_ne_placeInfty hodd hgen hy hPinf
  have hlamint := polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hPinf (interpPoly hfin hα β)
  have ht_nn := P.mem_integers_iff_ord_nonneg.mp (sub_mem hyint hlamint)
  have hs_nn := P.mem_integers_iff_ord_nonneg.mp (add_mem hyint hlamint)
  have hprod : shiftedY hfin hα β y * (y + polyToF k F (interpPoly hfin hα β)) =
      polyToF k F (minpoly k α) * polyToF k F (quotientPoly hfin hα f β) := by
    have hfe := functional_equation hfin hα hβ hy
    rw [shiftedY_def] at hfe ⊢; linear_combination hfe
  have hφ0 := polyToF_ne_zero (F := F) (irreducible_minpoly_quad hfin α).ne_zero
  have hh0 := polyToF_ne_zero (F := F) (quotientPoly_ne_zero hfin hα hg hdeg hβ)
  obtain ⟨ht0, hs0⟩ := mul_ne_zero_iff.mp (hprod ▸ mul_ne_zero hφ0 hh0)
  have hsum : 1 ≤ P.ord (shiftedY hfin hα β y) +
      P.ord (y + polyToF k F (interpPoly hfin hα β)) := by
    rw [← P.ord_mul ht0 hs0, hprod, P.ord_mul hφ0 hh0,
      ord_polyToF_minpoly_eq_one hfin hodd hgen hy hP h2 hf hfα]
    have := ord_polyToF_nonneg_of_ne_placeInfty hodd hgen hy hPinf (quotientPoly hfin hα f β)
    omega
  have hdiff : (y + polyToF k F (interpPoly hfin hα β)) + -(shiftedY hfin hα β y) =
      algebraMap k F 2 * polyToF k F (interpPoly hfin hα β) := by
    rw [shiftedY_def, map_ofNat]; ring
  have h20 : algebraMap k F 2 ≠ 0 := (_root_.map_ne_zero _).mpr h2
  have hlam0 : polyToF k F (interpPoly hfin hα β) ≠ 0 := fun h ↦ by
    have he := congrArg (Polynomial.aeval α) (polyToF_injective (h.trans (map_zero _).symm))
    simp [hβ0] at he
  have hmin := P.min_ord_le_ord_add (hdiff ▸ mul_ne_zero h20 hlam0)
  rw [Place.ord_neg, hdiff, P.ord_mul h20 hlam0, P.ord_algebraMap, zero_add,
    ord_polyToF_interpPoly_eq_zero_over_minpoly hfin hα hP hβ0] at hmin
  exact ⟨ht_nn, hs_nn, ⟨fun _ ↦ by omega, fun _ ↦ by omega⟩⟩

theorem ord_shiftedY_conjugatePlace_eq_zero (ht : 1 ≤ P.ord (shiftedY hfin hα β y)) :
    (conjugatePlace (odd_of_eq_two_mul_add_one hdeg) hgen hy P).ord (shiftedY hfin hα β y) = 0 := by
  rw [ord_conjugate_shiftedY]
  exact (ord_shiftedY_dichotomy h2 hfin hα hg hf hdeg hβ hfα hgen hy hP).2.2.mp ht

theorem place_ne_conjugatePlace :
    P ≠ conjugatePlace (odd_of_eq_two_mul_add_one hdeg) hgen hy P := fun hEq ↦ by
  have hd := ord_shiftedY_dichotomy h2 hfin hα hg hf hdeg hβ hfα hgen hy hP
  have hord : P.ord (shiftedY hfin hα β y) = P.ord (y + polyToF k F (interpPoly hfin hα β)) := by
    conv_lhs => rw [hEq]
    exact ord_conjugate_shiftedY hfin (odd_of_eq_two_mul_add_one hdeg) hgen hy hα β P
  omega

/-- Every place `P` over `Place.adicOfIrreducible hφ` (with `f(α) = β² ≠ 0`) has degree `2`,
and `{P, P⁻}` is the entire fibre over `Place.adicOfIrreducible hφ`. -/
theorem degree_eq_two_and_fibre_over_minpoly :
    P.degree = 2 ∧
      ∀ R : Place k F,
        R.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α) →
          R = P ∨ R = conjugatePlace (odd_of_eq_two_mul_add_one hdeg) hgen hy P := by
  classical
  have hodd := odd_of_eq_two_mul_add_one hdeg
  set P' := conjugatePlace hodd hgen hy P
  have hne := place_ne_conjugatePlace h2 hfin hα hg hf hdeg hβ hfα hgen hy hP
  have hP' : P'.restrict k (RatFunc k) =
      Place.adicOfIrreducible (irreducible_minpoly_quad hfin α) := by
    rw [restrict_conjugatePlace, hP]
  have hsum := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank k (RatFunc k)
    (Place.adicOfIrreducible (irreducible_minpoly_quad hfin α)) {P, P'} (fun Q hQ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl <;> assumption)
  rw [Finset.sum_pair hne, finrank_ratFunc_eq_two_of_oddModel hodd hgen hy] at hsum
  have he1 := Place.ramificationIdx_pos (RatFunc k) P
  have hf1 := Place.one_le_relativeDegree k (RatFunc k) P
  have he2 := Place.ramificationIdx_pos (RatFunc k) P'
  have hf2 := Place.one_le_relativeDegree k (RatFunc k) P'
  have hrel : Place.relativeDegree k (RatFunc k) P = 1 := by nlinarith
  refine ⟨by rw [Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k), hP,
    Place.degree_adicOfIrreducible, natDegree_minpoly_quad hfin hα, hrel, mul_one], fun R hR ↦ ?_⟩
  by_contra hRne; push Not at hRne
  have hsum3 := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank k (RatFunc k)
    (Place.adicOfIrreducible (irreducible_minpoly_quad hfin α)) {R, P, P'} (fun Q hQ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl | rfl <;> assumption)
  rw [Finset.sum_insert (by simp [hRne.1, hRne.2]), Finset.sum_pair hne,
    finrank_ratFunc_eq_two_of_oddModel hodd hgen hy] at hsum3
  have := Place.ramificationIdx_pos (RatFunc k) R
  have := Place.one_le_relativeDegree k (RatFunc k) R
  nlinarith

end WithPlace

/-- Existence and uniqueness of the place `P` over `Place.adicOfIrreducible hφ` with
`1 ≤ P.ord (y - λ(x))`. -/
theorem existsUnique_place_over_minpoly_ord_shiftedY_pos :
    ∃! P : Place k F,
      P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α) ∧
        1 ≤ P.ord (shiftedY hfin hα β y) := by
  have hodd := odd_of_eq_two_mul_add_one hdeg
  obtain ⟨P₀, hP₀⟩ := Place.restrict_surjective_of_finiteDimensional (IsFunctionField.ratFunc k)
    (isFunctionField_of_oddModel hodd hgen hy)
    (Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
  replace hP₀ : P₀.restrict k (RatFunc k) =
      Place.adicOfIrreducible (irreducible_minpoly_quad hfin α) := hP₀
  have ⟨P, hP, ht⟩ : ∃ P : Place k F,
      P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α) ∧
        1 ≤ P.ord (shiftedY hfin hα β y) := by
    by_cases h1 : 1 ≤ P₀.ord (shiftedY hfin hα β y)
    · exact ⟨P₀, hP₀, h1⟩
    · refine ⟨conjugatePlace hodd hgen hy P₀, by rw [restrict_conjugatePlace, hP₀], ?_⟩
      have hd := ord_shiftedY_dichotomy h2 hfin hα hg hf hdeg hβ hfα hgen hy hP₀
      rw [ord_conjugate_shiftedY]
      have : P₀.ord (y + polyToF k F (interpPoly hfin hα β)) ≠ 0 := fun h0 ↦ h1 (hd.2.2.mpr h0)
      omega
  refine ⟨P, ⟨hP, ht⟩, fun Q ⟨hQ, hQt⟩ ↦ ?_⟩
  rcases (degree_eq_two_and_fibre_over_minpoly h2 hfin hα hg hf hdeg hβ hfα hgen hy hP).2 Q hQ
    with rfl | rfl
  · rfl
  · have := ord_shiftedY_conjugatePlace_eq_zero h2 hfin hα hg hf hdeg hβ hfα hgen hy hP ht; omega

end SplittingOverMinpoly

/-! ### Section 5: Splitting in a Quadratic Constant Field Extension -/

section ConstantExtensionSplitting

variable {k : Type u} {k₂ : Type u₂} {F : Type v} {F₂ : Type v₂}
  [Field k] [Field k₂] [Algebra k k₂] [Field F] [Algebra k F]
  [Field F₂] [Algebra k F₂] [Algebra k₂ F₂] [Algebra F F₂]
  [IsScalarTower k k₂ F₂] [IsScalarTower k F F₂]

private theorem conorm_ofPoint_pair {hcomp : constantCompositum F k₂ F₂ = ⊤}
    [FiniteDimensional F F₂] [Algebra.IsSeparable k k₂]
    (R : Place k F) (Q₁ Q₂ : Place k₂ F₂) (hne : Q₁ ≠ Q₂)
    (hset : {Q : Place k₂ F₂ | Q.restrict k F = R} = {Q₁, Q₂}) :
    Divisor.conorm k₂ F₂ (WeilDivisor.ofPoint R) =
      WeilDivisor.ofPoint Q₁ + WeilDivisor.ofPoint Q₂ := by
  ext Q
  rw [Divisor.coeff_conorm, Place.ramificationIdx_eq_one_of_constantCompositum_eq_top
    (k := k) hcomp Q, Nat.cast_one, one_mul, WeilDivisor.coeff_add]
  have hmem : Q.restrict k F = R ↔ Q = Q₁ ∨ Q = Q₂ := by
    change Q ∈ {Q : Place k₂ F₂ | Q.restrict k F = R} ↔ Q ∈ ({Q₁, Q₂} : Set (Place k₂ F₂))
    rw [hset]
  by_cases h1 : Q = Q₁
  · subst h1; simp [hmem.mpr (Or.inl rfl), WeilDivisor.coeff_ofPoint_of_ne hne]
  · by_cases h2' : Q = Q₂
    · subst h2'; simp [hmem.mpr (Or.inr rfl), WeilDivisor.coeff_ofPoint_of_ne hne.symm]
    · simp [WeilDivisor.coeff_ofPoint_of_ne h1, WeilDivisor.coeff_ofPoint_of_ne h2',
        WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ (hmem.mp h).elim h1 h2')]

variable [Finite k]

private theorem normal_quad_of_finrank_eq_two (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) : Normal k k₂ := by
  have : FiniteDimensional k k₂ := Module.finite_of_finrank_pos (by omega)
  have : Polynomial.IsSplittingField k k₂ (minpoly k α) := ⟨by
    rw [minpoly_map_eq_mul hfin hα]
    exact Polynomial.Splits.mul (Polynomial.Splits.X_sub_C _) (Polynomial.Splits.X_sub_C _), by
    rw [eq_top_iff, ← adjoin_alpha_eq_top hfin hα, Algebra.adjoin_le_iff]
    intro a ha; rw [Set.mem_singleton_iff.mp ha]
    exact Algebra.subset_adjoin ((Polynomial.mem_rootSet_of_ne
      (irreducible_minpoly_quad hfin α).ne_zero).mpr (minpoly.aeval k α))⟩
  exact Normal.of_isSplittingField (minpoly k α)

private theorem isGalois_constantExtension (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (hcomp : constantCompositum F k₂ F₂ = ⊤) :
    IsGalois F F₂ := by
  have : FiniteDimensional k k₂ := Module.finite_of_finrank_pos (by omega)
  have : Algebra.IsSeparable F F₂ := isSeparable_of_constantCompositum_eq_top (k := k) hcomp
  have : Polynomial.IsSplittingField F F₂ ((minpoly k α).map (algebraMap k F)) := ⟨by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq k F F₂,
      IsScalarTower.algebraMap_eq k k₂ F₂, ← Polynomial.map_map, minpoly_map_eq_mul hfin hα,
      Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_C, Polynomial.map_C]
    exact Polynomial.Splits.mul (Polynomial.Splits.X_sub_C _) (Polynomial.Splits.X_sub_C _), by
    rw [eq_top_iff, ← adjoin_range_algebraMap_of_constantCompositum_eq_top (k := k) hcomp,
      Algebra.adjoin_le_iff]
    rintro _ ⟨c, rfl⟩
    have hc : c ∈ Algebra.adjoin k ({α} : Set k₂) := by rw [adjoin_alpha_eq_top hfin hα]; trivial
    induction hc using Algebra.adjoin_induction with
    | mem a ha =>
      rw [Set.mem_singleton_iff.mp ha]
      refine Algebra.subset_adjoin ((Polynomial.mem_rootSet_of_ne
        (Polynomial.map_ne_zero (irreducible_minpoly_quad hfin α).ne_zero)).mpr ?_)
      rw [Polynomial.aeval_map_algebraMap, ← IsScalarTower.coe_toAlgHom' k k₂ F₂,
        Polynomial.aeval_algHom_apply]
      simp [minpoly.aeval]
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply k k₂ F₂, IsScalarTower.algebraMap_apply k F F₂]
      exact Subalgebra.algebraMap_mem _ _
    | add _ _ _ _ ha hb => rw [map_add]; exact Subalgebra.add_mem _ ha hb
    | mul _ _ _ _ ha hb => rw [map_mul]; exact Subalgebra.mul_mem _ ha hb⟩
  have : Normal F F₂ := Normal.of_isSplittingField ((minpoly k α).map (algebraMap k F))
  exact ⟨⟩

private theorem gal_swap_alpha (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) (hcomp : constantCompositum F k₂ F₂ = ⊤)
    (σ : F₂ ≃ₐ[F] F₂) (hσ : σ ≠ 1) :
    σ (algebraMap k₂ F₂ α) = algebraMap k₂ F₂ (α ^ Nat.card k) := by
  have : FiniteDimensional k k₂ := Module.finite_of_finrank_pos (by omega)
  have hroot : Polynomial.aeval (σ (algebraMap k₂ F₂ α))
      ((minpoly k α).map (algebraMap k k₂)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap]
    change Polynomial.aeval ((σ.restrictScalars k).toAlgHom (algebraMap k₂ F₂ α)) (minpoly k α) = 0
    rw [Polynomial.aeval_algHom_apply, ← IsScalarTower.coe_toAlgHom' k k₂ F₂,
      Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero, map_zero]
  rw [minpoly_map_eq_mul hfin hα, map_mul, map_sub, map_sub, aeval_X, aeval_C, aeval_C,
    mul_eq_zero, sub_eq_zero, sub_eq_zero] at hroot
  refine hroot.resolve_left fun hfix ↦ hσ (AlgEquiv.ext fun z ↦ ?_)
  simp only [AlgEquiv.one_apply]
  have hz : z ∈ Algebra.adjoin F (Set.range (algebraMap k₂ F₂)) := by
    rw [adjoin_range_algebraMap_of_constantCompositum_eq_top (k := k) hcomp]; trivial
  induction hz using Algebra.adjoin_induction with
  | mem _ ha =>
    rcases ha with ⟨c, rfl⟩
    have hc : c ∈ Algebra.adjoin k ({α} : Set k₂) := by rw [adjoin_alpha_eq_top hfin hα]; trivial
    induction hc using Algebra.adjoin_induction with
    | mem a ha' => rw [Set.mem_singleton_iff.mp ha']; exact hfix
    | algebraMap r =>
      rw [← IsScalarTower.algebraMap_apply k k₂ F₂, IsScalarTower.algebraMap_apply k F F₂,
        σ.commutes]
    | add _ _ _ _ ha' hb' => rw [map_add, map_add, ha', hb']
    | mul _ _ _ _ ha' hb' => rw [map_mul, map_mul, ha', hb']
  | algebraMap r => exact σ.commutes r
  | add _ _ _ _ ha hb => simp [ha, hb]
  | mul _ _ _ _ ha hb => simp [ha, hb]

variable [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]

/-- In a quadratic constant field extension `F₂ = F · k₂`, a degree-two place `P` over
`Place.adicOfIrreducible hφ` (with `1 ≤ P.ord (y - λ(x))`) and its conjugate `P⁻` each split into
two distinct degree-1 places `P₁, P₂` and `P₁⁻, P₂⁻`, `P_∞` extends uniquely to `P_∞'` of degree 1,
and `div(x - α) = P₁ + P₁⁻ - 2 P_∞'`. -/
theorem exists_splitting_constantExtension [FiniteDimensional (RatFunc k) F]
    [FiniteDimensional k k₂] [FiniteDimensional F F₂] (h2 : (2 : k) ≠ 0)
    (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
    {g : ℕ} (hg : 1 ≤ g) {f : k[X]} (hf : Squarefree f) (hdeg : f.natDegree = 2 * g + 1)
    {β : k₂} (hβ : β ^ 2 = Polynomial.aeval α f) (hfα : Polynomial.aeval α f ≠ 0)
    {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    {P : Place k F}
    (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (ht : 1 ≤ P.ord (shiftedY hfin hα β y))
    (hcomp : constantCompositum F k₂ F₂ = ⊤) :
    let hF₂ : IsFunctionField k₂ F₂ :=
      (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen
        hy).of_constantCompositum_eq_top hcomp
    let x₂ : F₂ := algebraMap F F₂ (coordX k F)
    let y₂ : F₂ := algebraMap F F₂ y
    ∃ (P₁ P₂ P₁' P₂' Pinf' : Place k₂ F₂),
      P₁ ≠ P₂ ∧ P₁' ≠ P₂' ∧
      P₁.degree = 1 ∧ P₂.degree = 1 ∧ P₁'.degree = 1 ∧ P₂'.degree = 1 ∧ Pinf'.degree = 1 ∧
      P₁.restrict k F = P ∧ P₂.restrict k F = P ∧
      P₁'.restrict k F = conjugatePlace (odd_of_eq_two_mul_add_one hdeg) hgen hy P ∧
      P₂'.restrict k F = conjugatePlace (odd_of_eq_two_mul_add_one hdeg) hgen hy P ∧
      Pinf'.restrict k F = placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy ∧
      Divisor.conorm k₂ F₂ (WeilDivisor.ofPoint P) =
        WeilDivisor.ofPoint P₁ + WeilDivisor.ofPoint P₂ ∧
      Divisor.conorm k₂ F₂
          (WeilDivisor.ofPoint (conjugatePlace (odd_of_eq_two_mul_add_one hdeg) hgen hy P)) =
        WeilDivisor.ofPoint P₁' + WeilDivisor.ofPoint P₂' ∧
      Divisor.conorm k₂ F₂
          (WeilDivisor.ofPoint (placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy)) =
        WeilDivisor.ofPoint Pinf' ∧
      P₁.ord (x₂ - algebraMap k₂ F₂ α) = 1 ∧ P₁'.ord (x₂ - algebraMap k₂ F₂ α) = 1 ∧
      1 ≤ P₁.ord (y₂ - algebraMap k₂ F₂ β) ∧
      1 ≤ P₂.ord (y₂ - algebraMap k₂ F₂ (β ^ Nat.card k)) ∧
      1 ≤ P₁'.ord (y₂ + algebraMap k₂ F₂ β) ∧
      1 ≤ P₂'.ord (y₂ + algebraMap k₂ F₂ (β ^ Nat.card k)) ∧
      ∃ hxα : x₂ - algebraMap k₂ F₂ α ≠ 0,
        Divisor.principal hF₂ (Units.mk0 (x₂ - algebraMap k₂ F₂ α) hxα) =
          WeilDivisor.ofPoint P₁ + WeilDivisor.ofPoint P₁' -
            (2 : ℤ) • WeilDivisor.ofPoint Pinf' := by
  classical
  have hodd := odd_of_eq_two_mul_add_one hdeg
  have : Normal k k₂ := normal_quad_of_finrank_eq_two hfin hα
  have : IsGalois F F₂ := isGalois_constantExtension hfin hα hcomp
  have hF : IsFunctionField k F := isFunctionField_of_oddModel hodd hgen hy
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_oddModel hodd hgen hy
  have hF₂ : IsFunctionField k₂ F₂ := hF.of_constantCompositum_eq_top hcomp
  set P' := conjugatePlace hodd hgen hy P
  set Pinf := placeInfty hodd hgen hy
  set x₂ : F₂ := algebraMap F F₂ (coordX k F)
  set y₂ : F₂ := algebraMap F F₂ y
  have hord_map (Q : Place k₂ F₂) (z : F) : Q.ord (algebraMap F F₂ z) = (Q.restrict k F).ord z := by
    rw [Place.ord_algebraMap_restrict k F Q z,
      Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := k) hcomp Q,
      Nat.cast_one, one_mul]
  obtain ⟨Pinf', hPinf'r, hPinf'u⟩ :=
    Place.existsUnique_restrict_eq_of_degree_eq_one_of_constantCompositum_eq_top
      hF hcomp (degree_placeInfty hodd hgen hy)
  have hPinf'deg : Pinf'.degree = 1 := by
    have hsum := Place.finsum_degree_restrict_eq_degree_of_constantCompositum_eq_top
      hF hex hcomp Pinf
    have hset : {Q : Place k₂ F₂ | Q.restrict k F = Pinf} = {Pinf'} :=
      Set.ext fun Q ↦ ⟨fun hQ ↦ hPinf'u Q hQ, fun hQ ↦ hQ ▸ hPinf'r⟩
    rw [hset, finsum_mem_singleton, degree_placeInfty] at hsum; exact hsum
  have hconorm_inf : Divisor.conorm k₂ F₂ (WeilDivisor.ofPoint Pinf) =
      WeilDivisor.ofPoint Pinf' := by
    ext Q
    rw [Divisor.coeff_conorm, Place.ramificationIdx_eq_one_of_constantCompositum_eq_top
      (k := k) hcomp Q, Nat.cast_one, one_mul]
    by_cases hQ : Q = Pinf'
    · subst hQ; simp [Pinf, hPinf'r]
    · simp [Pinf, WeilDivisor.coeff_ofPoint_of_ne hQ,
        WeilDivisor.coeff_ofPoint_of_ne (fun h ↦ hQ (hPinf'u Q h))]
  have hPdeg := (degree_eq_two_and_fibre_over_minpoly h2 hfin hα hg hf hdeg hβ hfα hgen hy hP).1
  have eP := residueFieldEquivOverMinpoly hfin hodd hgen hy hα hP hPdeg
  have eP' := residueFieldEquivConjugate hfin hodd hgen hy hα hP hPdeg
  obtain ⟨A₁, A₂, hA12, hsetA⟩ := Set.ncard_eq_two.mp (by
    rw [Place.ncard_setOf_restrict_eq_eq_degree_of_constantCompositum_eq_top
      hF hex hcomp P eP.symm.toAlgHom, hPdeg])
  obtain ⟨B₁, B₂, hB12, hsetB⟩ := Set.ncard_eq_two.mp (by
    rw [Place.ncard_setOf_restrict_eq_eq_degree_of_constantCompositum_eq_top
      hF hex hcomp P' eP'.symm.toAlgHom, degree_conjugatePlace, hPdeg])
  have hfac : algebraMap F F₂ (polyToF k F (minpoly k α)) =
      (x₂ - algebraMap k₂ F₂ α) * (x₂ - algebraMap k₂ F₂ (α ^ Nat.card k)) := by
    have h1 := congrArg (Polynomial.aeval x₂) (minpoly_map_eq_mul hfin hα)
    rw [Polynomial.aeval_map_algebraMap, map_mul, map_sub, map_sub, aeval_X, aeval_C, aeval_C] at h1
    change (IsScalarTower.toAlgHom k F F₂) (polyToF k F (minpoly k α)) = _
    rw [← h1, polyToF_apply, ← Polynomial.aeval_algHom_apply]; rfl
  have hx_sub_ne (c : k₂) : x₂ - algebraMap k₂ F₂ c ≠ 0 := fun h0 ↦ by
    have hord := Pinf'.ord_algebraMap (k := k₂) c
    rw [← sub_eq_zero.mp h0, hord_map, hPinf'r, ord_placeInfty_coordX] at hord; norm_num at hord
  have hpair_ord (R : Place k F) (Q₁ Q₂ : Place k₂ F₂)
      (hR : R.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
      (hne12 : Q₁ ≠ Q₂) (hQ1r : Q₁.restrict k F = R) (hQ2r : Q₂.restrict k F = R) :
      ∃ Qα Qαq : Place k₂ F₂,
        ({Qα, Qαq} : Set (Place k₂ F₂)) = {Q₁, Q₂} ∧ Qα ≠ Qαq ∧
        Qα.restrict k F = R ∧ Qαq.restrict k F = R ∧
        Qα.ord (x₂ - algebraMap k₂ F₂ α) = 1 ∧
        Qαq.ord (x₂ - algebraMap k₂ F₂ (α ^ Nat.card k)) = 1 := by
    have hsum_ord (Q : Place k₂ F₂) (hQr : Q.restrict k F = R) :
        Q.ord (x₂ - algebraMap k₂ F₂ α) + Q.ord (x₂ - algebraMap k₂ F₂ (α ^ Nat.card k)) = 1 ∧
        0 ≤ Q.ord (x₂ - algebraMap k₂ F₂ α) ∧
        0 ≤ Q.ord (x₂ - algebraMap k₂ F₂ (α ^ Nat.card k)) := by
      have hx2_int : x₂ ∈ Q.integers := Q.mem_integers_iff_ord_nonneg.mpr (by
        rw [hord_map, hQr, ← polyToF_X]
        exact ord_polyToF_nonneg_of_ne_placeInfty hodd hgen hy
          (ne_placeInfty_of_restrict_eq_minpoly hfin hodd hgen hy hR) Polynomial.X)
      refine ⟨?_, Q.mem_integers_iff_ord_nonneg.mp (sub_mem hx2_int (Q.algebraMap_mem_integers _)),
        Q.mem_integers_iff_ord_nonneg.mp (sub_mem hx2_int (Q.algebraMap_mem_integers _))⟩
      rw [← Q.ord_mul (hx_sub_ne α) (hx_sub_ne _), ← hfac, hord_map, hQr,
        ord_polyToF_minpoly_eq_one hfin hodd hgen hy hR h2 hf hfα]
    have hqr (Q : Place k₂ F₂) :
        ((Place.constantsEquiv k k₂ F₂).symm Q).restrict k F = Q.restrict k F := by
      rw [Place.restrict_eq_iff_integers_le]
      intro z hz; rw [Place.integers_constantsEquiv_symm]
      exact (Place.mem_integers_restrict_iff k F Q z).mp hz
    have hqord (Q : Place k₂ F₂) (z : F₂) :
        ((Place.constantsEquiv k k₂ F₂).symm Q).ord z = Q.ord z := by
      rw [Place.ord_def, Place.ord_def, Place.valuation_constantsEquiv_symm]
    obtain ⟨σ, hσ⟩ := Place.exists_smul_eq_of_restrict_eq
      ((hqr Q₁).trans (hQ1r.trans (hQ2r.symm.trans (hqr Q₂).symm)))
    have hσne : σ ≠ 1 := fun h1 ↦
      hne12 ((Place.constantsEquiv k k₂ F₂).symm.injective (by rwa [h1, one_smul] at hσ))
    have hord_tr : Q₂.ord (x₂ - algebraMap k₂ F₂ (α ^ Nat.card k)) =
        Q₁.ord (x₂ - algebraMap k₂ F₂ α) := by
      rw [← hqord Q₂, ← hqord Q₁, ← hσ, show x₂ - algebraMap k₂ F₂ (α ^ Nat.card k) =
        σ (x₂ - algebraMap k₂ F₂ α) by
          rw [map_sub, σ.commutes, gal_swap_alpha hfin hα hcomp σ hσne], Place.ord_smul_apply]
    obtain ⟨hs1, ha1, hb1⟩ := hsum_ord Q₁ hQ1r
    obtain ⟨hs2, ha2, hb2⟩ := hsum_ord Q₂ hQ2r
    by_cases hQ1a : Q₁.ord (x₂ - algebraMap k₂ F₂ α) = 1
    · exact ⟨Q₁, Q₂, rfl, hne12, hQ1r, hQ2r, hQ1a, by omega⟩
    · exact ⟨Q₂, Q₁, Set.pair_comm Q₂ Q₁, hne12.symm, hQ2r, hQ1r, by omega, by omega⟩
  have hP'r_rat : P'.restrict k (RatFunc k) =
      Place.adicOfIrreducible (irreducible_minpoly_quad hfin α) := by
    rw [restrict_conjugatePlace, hP]
  obtain ⟨P₁, P₂, hPset, hP12, hP1r, hP2r, hP1x, hP2x⟩ := hpair_ord P A₁ A₂ hP hA12
    (by simpa [← hsetA] using Set.mem_insert A₁ {A₂})
    (by simpa [← hsetA] using Set.mem_insert_of_mem A₁ (Set.mem_singleton A₂))
  obtain ⟨P₁', P₂', hP'set, hP'12, hP1'r, hP2'r, hP1'x, hP2'x⟩ := hpair_ord P' B₁ B₂ hP'r_rat hB12
    (by simpa [← hsetB] using Set.mem_insert B₁ {B₂})
    (by simpa [← hsetB] using Set.mem_insert_of_mem B₁ (Set.mem_singleton B₂))
  have hdeg1 {Q : Place k₂ F₂} {R : Place k F} (hQr : Q.restrict k F = R)
      (eR : k₂ ≃ₐ[k] R.ResidueField) : Q.degree = 1 :=
    Place.degree_eq_one_of_constantCompositum_eq_top hF hex hcomp Q
      (by rw [hQr]; exact eR.symm.toAlgHom)
  have hord_y_sub (Q : Place k₂ F₂) (R : Place k F) (a b : k₂) (s : ℤ)
      (hQr : Q.restrict k F = R) (hQx : Q.ord (x₂ - algebraMap k₂ F₂ a) = 1)
      (hlam : Polynomial.aeval a (interpPoly hfin hα β) = b)
      (hs : s = 1 ∧ 1 ≤ R.ord (y - polyToF k F (interpPoly hfin hα β)) ∨
        s = -1 ∧ 1 ≤ R.ord (y + polyToF k F (interpPoly hfin hα β))) :
      1 ≤ Q.ord (y₂ - s • algebraMap k₂ F₂ b) := by
    have hsub_ne : y₂ - s • algebraMap k₂ F₂ b ≠ 0 := fun h0 ↦ by
      have hord_inf := Pinf'.ord_algebraMap (k := k₂) (s • b)
      rw [show algebraMap k₂ F₂ (s • b) = y₂ by rw [map_zsmul]; exact (sub_eq_zero.mp h0).symm,
        hord_map, hPinf'r, ord_placeInfty_y hdeg hgen hy] at hord_inf; omega
    have hlin : algebraMap F F₂ (polyToF k F (interpPoly hfin hα β)) - algebraMap k₂ F₂ b =
        algebraMap k F₂ (interpSlope hfin hα β) * (x₂ - algebraMap k₂ F₂ a) := by
      have hb : algebraMap k₂ F₂ b = algebraMap k F₂ (interpIntercept hfin hα β) +
          algebraMap k F₂ (interpSlope hfin hα β) * algebraMap k₂ F₂ a := by
        rw [← hlam, interpPoly_def, map_add, map_mul, aeval_C, aeval_C, aeval_X, map_add, map_mul,
          ← IsScalarTower.algebraMap_apply k k₂ F₂, ← IsScalarTower.algebraMap_apply k k₂ F₂]
      rw [interpPoly_def, map_add, map_mul, polyToF_C, polyToF_C, polyToF_X, map_add, map_mul,
        ← IsScalarTower.algebraMap_apply k F F₂, ← IsScalarTower.algebraMap_apply k F F₂, hb]
      ring
    set u := y₂ - s • algebraMap F F₂ (polyToF k F (interpPoly hfin hα β))
    set v := s • (algebraMap k F₂ (interpSlope hfin hα β) * (x₂ - algebraMap k₂ F₂ a))
    have huv : y₂ - s • algebraMap k₂ F₂ b = u + v := by
      simp only [u, v, ← hlin, smul_sub]; abel
    have hu_ord : 1 ≤ Q.ord u := by
      rcases hs with ⟨rfl, hpos⟩ | ⟨rfl, hpos⟩
      · rw [show u = algebraMap F F₂ (y - polyToF k F (interpPoly hfin hα β)) by
          simp only [u, y₂, one_zsmul, map_sub], hord_map, hQr]; exact hpos
      · rw [show u = algebraMap F F₂ (y + polyToF k F (interpPoly hfin hα β)) by
          simp only [u, y₂, neg_smul, one_zsmul, sub_neg_eq_add, map_add], hord_map, hQr]
        exact hpos
    by_cases hslope : interpSlope hfin hα β = 0
    · rw [huv, show v = 0 by simp [v, hslope], add_zero]; exact hu_ord
    · have hv_ord : 1 ≤ Q.ord v := by
        have hord_mul : Q.ord (algebraMap k F₂ (interpSlope hfin hα β) *
            (x₂ - algebraMap k₂ F₂ a)) = 1 := by
          rw [Q.ord_mul ((_root_.map_ne_zero _).mpr hslope) (hx_sub_ne a),
            IsScalarTower.algebraMap_apply k k₂ F₂, Q.ord_algebraMap, zero_add, hQx]
        rcases hs with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · simp only [v, one_zsmul]; omega
        · simp only [v, neg_smul, one_zsmul, Place.ord_neg]; omega
      rw [huv]; exact (le_min hu_ord hv_ord).trans (Q.min_ord_le_ord_add (huv ▸ hsub_ne))
  have ht_pos_P' : 1 ≤ P'.ord (y + polyToF k F (interpPoly hfin hα β)) := by
    have h1 : P'.ord (shiftedY hfin hα β y) = 0 :=
      ord_shiftedY_conjugatePlace_eq_zero h2 hfin hα hg hf hdeg hβ hfα hgen hy hP ht
    have hd := ord_shiftedY_dichotomy h2 hfin hα hg hf hdeg hβ hfα hgen hy hP'r_rat
    have : P'.ord (y + polyToF k F (interpPoly hfin hα β)) ≠ 0 :=
      fun h0 ↦ by have := hd.2.2.mpr h0; omega
    omega
  have hpoles_xα : Divisor.poles hF₂ (Units.mk0 (x₂ - algebraMap k₂ F₂ α) (hx_sub_ne α)) =
      (2 : ℤ) • WeilDivisor.ofPoint Pinf' := by
    simpa using Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg hF₂
      (z := Units.mk0 (x₂ - algebraMap k₂ F₂ α) (hx_sub_ne α)) (P := Pinf') (n := 2)
      (by
        rw [Units.val_mk0, sub_eq_add_neg, Pinf'.ord_add_eq_min_of_ord_ne
          ((_root_.map_ne_zero _).mpr coordX_ne_zero)
          (neg_ne_zero.mpr ((_root_.map_ne_zero _).mpr (fun h0 ↦ hα ⟨0, by rw [map_zero, h0]⟩)))]
        · rw [hord_map, hPinf'r, ord_placeInfty_coordX, Place.ord_neg, Pinf'.ord_algebraMap]
          norm_num
        · rw [hord_map, hPinf'r, ord_placeInfty_coordX, Place.ord_neg, Pinf'.ord_algebraMap]
          norm_num)
      (fun Q hQ ↦ by
        rw [Units.val_mk0]
        have hx2_int : x₂ ∈ Q.integers := Q.mem_integers_iff_ord_nonneg.mpr (by
          rw [hord_map, ← polyToF_X]
          exact ord_polyToF_nonneg_of_ne_placeInfty hodd hgen hy (fun h ↦ hQ (hPinf'u Q h))
            Polynomial.X)
        exact Q.mem_integers_iff_ord_nonneg.mp (sub_mem hx2_int (Q.algebraMap_mem_integers α)))
  have hP1_ne_P1' : P₁ ≠ P₁' := fun h ↦
    place_ne_conjugatePlace h2 hfin hα hg hf hdeg hβ hfα hgen hy hP
      (hP1r.symm.trans (by rw [h, hP1'r]))
  have hzeros_eq : Divisor.zeros hF₂ (Units.mk0 (x₂ - algebraMap k₂ F₂ α) (hx_sub_ne α)) =
      WeilDivisor.ofPoint P₁ + WeilDivisor.ofPoint P₁' := by
    symm
    refine Divisor.eq_of_le_of_degree_eq hF₂ (WeilDivisor.le_iff.mpr fun Q ↦ ?_) ?_
    · rw [Divisor.coeff_zeros, Units.val_mk0, WeilDivisor.coeff_add]
      by_cases h1 : Q = P₁
      · subst h1; simp [WeilDivisor.coeff_ofPoint_of_ne hP1_ne_P1', hP1x]
      · by_cases h2' : Q = P₁'
        · subst h2'; simp [WeilDivisor.coeff_ofPoint_of_ne hP1_ne_P1'.symm, hP1'x]
        · simp [WeilDivisor.coeff_ofPoint_of_ne h1, WeilDivisor.coeff_ofPoint_of_ne h2']
    · rw [Divisor.degree_zeros_eq_degree_poles, hpoles_xα, Divisor.degree_add,
        Divisor.degree_ofPoint, Divisor.degree_ofPoint, Divisor.degree_zsmul,
        Divisor.degree_ofPoint, hdeg1 hP1r eP, hdeg1 hP1'r eP', hPinf'deg]; norm_num
  exact ⟨P₁, P₂, P₁', P₂', Pinf', hP12, hP'12,
    hdeg1 hP1r eP, hdeg1 hP2r eP, hdeg1 hP1'r eP', hdeg1 hP2'r eP', hPinf'deg,
    hP1r, hP2r, hP1'r, hP2'r, hPinf'r,
    conorm_ofPoint_pair (hcomp := hcomp) P P₁ P₂ hP12 (hsetA.trans hPset.symm),
    conorm_ofPoint_pair (hcomp := hcomp) P' P₁' P₂' hP'12 (hsetB.trans hP'set.symm),
    hconorm_inf, hP1x, hP1'x,
    by simpa only [one_zsmul] using
      (hord_y_sub P₁ P α β 1 hP1r hP1x (aeval_interpPoly hfin hα β) (Or.inl ⟨rfl, ht⟩)),
    by simpa only [one_zsmul] using
      (hord_y_sub P₂ P _ _ 1 hP2r hP2x (aeval_pow_card_interpPoly hfin hα β) (Or.inl ⟨rfl, ht⟩)),
    by simpa only [neg_smul, one_zsmul, sub_neg_eq_add] using
      (hord_y_sub P₁' P' α β (-1) hP1'r hP1'x (aeval_interpPoly hfin hα β)
        (Or.inr ⟨rfl, ht_pos_P'⟩)),
    by simpa only [neg_smul, one_zsmul, sub_neg_eq_add] using
      (hord_y_sub P₂' P' _ _ (-1) hP2'r hP2'x (aeval_pow_card_interpPoly hfin hα β)
        (Or.inr ⟨rfl, ht_pos_P'⟩)),
    hx_sub_ne α, by rw [← Divisor.zeros_sub_poles, hzeros_eq, hpoles_xα]⟩

end ConstantExtensionSplitting

attribute [nolint defsWithUnderscore] coordX xi localParamInfty polyToF placeInfty
  hyperellipticInvolution conjugatePlace quadTrace quadNorm interpSlope interpIntercept interpPoly
  quotientPoly shiftedY residueFieldEquivOverMinpoly residueFieldEquivConjugate
end Papers.arxiv_2609_22557
