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

public import PaperLib.FieldTheory.FunctionField.Maximal
public import PaperLib.NumberTheory.FunctionField.ClosedPoint
public import Papers.arxiv_2609_22557.HyperellipticSetup

import TauCeti.FieldTheory.FunctionField.Hyperelliptic.RationalPoint
import TauCeti.FieldTheory.FunctionField.Place.Extension.RatFunc

/-!
# Admissible Degree-Two Places and Maximal-Curve Point Counts (Remark 3.7)

This module formalizes Remark 3.7 of Hilario, Salomão, and Martins
(arXiv:2609.22557v3) under standard Lean axioms:

1. **Quadratic constant-extension identity** (`card_rationalPlaces_constantExtension_two`,
   `closedPointCount_two_eq_card_constantExtension`,
   `exists_quadratic_constantExtension_card_places`):
   expressing `B_2(C̃) = (#C̃(k₂) - #C̃(k)) / 2` for a quadratic constant field extension `k₂ / k`.
2. **Maximal curves over `q = s^2`** (`placeDegreeDivSum_two_of_isMaximal`,
   `card_rationalPlaces_quadExtension_of_isMaximal`, `two_mul_closedPointCount_two_of_isMaximal`,
   `closedPointCount_two_of_isMaximal`): deriving `#C̃(𝔽_{s^4}) = s^4 + 1 - 2 g s^2` and
   `B_2(C̃) = (s^4 - (2g + 1) s^2 - 2 g s) / 2` from `FunctionField.IsMaximal hF`.
3. **Bounds on excluded degree-two places** (`degTwoPlacesOverDegOne`, `degTwoPlacesOverRoot`,
   `degTwoAdmissiblePlaces`, `exists_degTwoPlace_over_X_sub_C_iff_not_isSquare`,
   `natCard_degTwoPlacesOverDegOne_le`, `natCard_degTwoPlacesOverRoot_le`,
   `closedPointCount_two_le_card_admissible_add`): bounding places over `x = a ∈ k` by `|k|` and
   places over quadratic roots of `f` by `g`.
4. **Sufficient existence criterion** (`exists_admissible_degreeTwo_place`,
   `exists_admissible_degreeTwo_place_of_isMaximal`): showing `|k| + g < B_2(C̃)` guarantees a
   degree-two place `P` together with `(α, β)` in `P.ResidueField` satisfying all standing
   hypotheses of Theorems 3.3, 3.4, and 3.5.
-/

public section

noncomputable section

open Polynomial TauCeti
open scoped IntermediateField

namespace Papers.arxiv_2609_22557

universe u v

/-! ### Section 1: Quadratic Constant-Extension Formula for `B_2(C̃)` -/

section ConstantExtensionCount

private theorem closedPointCount_one_eq_natCard_set {k F : Type*} [Field k] [Field F]
    [Algebra k F] :
    closedPointCount k F 1 = Nat.card {P : Place k F | P.degree = 1} := by
  rw [closedPointCount_def]
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)).symm

/-- For a quadratic constant field extension `F₂ = F · k₂` over a finite exact constant field `k`,
`#C̃(k₂) = #C̃(k) + 2 B_2(C̃)`. -/
theorem card_rationalPlaces_constantExtension_two
    {k k₂ F F₂ : Type*} [Field k] [Finite k] [Field k₂] [Field F] [Field F₂]
    [Algebra k k₂] [Algebra k F] [Algebra k F₂] [Algebra k₂ F₂] [Algebra F F₂]
    [IsScalarTower k k₂ F₂] [IsScalarTower k F F₂]
    [FiniteDimensional k k₂] [Normal k k₂]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hsplit : Polynomial.IsSplittingField k k₂ (X ^ (Nat.card k ^ 2) - X))
    (hcomp : constantCompositum F k₂ F₂ = ⊤) :
    Nat.card {P' : Place k₂ F₂ | P'.degree = 1} =
      Nat.card {P : Place k F | P.degree = 1} + 2 * closedPointCount k F 2 := by
  have hcount := rationalPlaceCount_constantExtension hF hex zero_lt_two hsplit hcomp
  rw [rationalPlaceCount_def, placeDegreeDivSum_two hF,
    closedPointCount_one_eq_natCard_set] at hcount
  exact hcount

/-- For a quadratic constant field extension `F₂ = F · k₂` over a finite exact constant field `k`,
`B_2(C̃) = (#C̃(k₂) - #C̃(k)) / 2`. -/
theorem closedPointCount_two_eq_card_constantExtension
    {k k₂ F F₂ : Type*} [Field k] [Finite k] [Field k₂] [Field F] [Field F₂]
    [Algebra k k₂] [Algebra k F] [Algebra k F₂] [Algebra k₂ F₂] [Algebra F F₂]
    [IsScalarTower k k₂ F₂] [IsScalarTower k F F₂]
    [FiniteDimensional k k₂] [Normal k k₂]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hsplit : Polynomial.IsSplittingField k k₂ (X ^ (Nat.card k ^ 2) - X))
    (hcomp : constantCompositum F k₂ F₂ = ⊤) :
    closedPointCount k F 2 =
      (Nat.card {P' : Place k₂ F₂ | P'.degree = 1} -
        Nat.card {P : Place k F | P.degree = 1}) / 2 := by
  have h := card_rationalPlaces_constantExtension_two hF hex hsplit hcomp
  omega

/-- Existential wrapper constructing a quadratic constant extension `F₂ = F · k₂` in
`AlgebraicClosure F` satisfying `#C̃(k₂) = #C̃(k) + 2 B_2(C̃)` and
`B_2(C̃) = (#C̃(k₂) - #C̃(k)) / 2`. -/
theorem exists_quadratic_constantExtension_card_places
    {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) :
    ∃ (F₂ : IntermediateField F (AlgebraicClosure F)) (k₂ : IntermediateField k F₂),
      FiniteDimensional k k₂ ∧ Normal k k₂ ∧
        Polynomial.IsSplittingField k k₂ (X ^ (Nat.card k ^ 2) - X) ∧
        constantCompositum F k₂ F₂ = ⊤ ∧
        Nat.card k₂ = Nat.card k ^ 2 ∧ Module.finrank k k₂ = 2 ∧
        IsIntegrallyClosedIn k₂ F₂ ∧ IsFunctionField k₂ F₂ ∧ genus k₂ F₂ = genus k F ∧
        Nat.card {P' : Place k₂ F₂ | P'.degree = 1} =
          Nat.card {P : Place k F | P.degree = 1} + 2 * closedPointCount k F 2 ∧
        closedPointCount k F 2 =
          (Nat.card {P' : Place k₂ F₂ | P'.degree = 1} -
            Nat.card {P : Place k F | P.degree = 1}) / 2 := by
  obtain ⟨F₂, k₂, hfd, hnorm, hsplit, hcomp, hcard, hrank, hex₂, hF₂, hg₂⟩ :=
    exists_constantExtension_of_pos hF hex (n := 2) zero_lt_two
  have _ : FiniteDimensional k k₂ := hfd
  have _ : Normal k k₂ := hnorm
  exact ⟨F₂, k₂, hfd, hnorm, hsplit, hcomp, hcard, hrank, hex₂, hF₂, hg₂,
    card_rationalPlaces_constantExtension_two hF hex hsplit hcomp,
    closedPointCount_two_eq_card_constantExtension hF hex hsplit hcomp⟩

end ConstantExtensionCount

/-! ### Section 2: Exact Formulas for Maximal Curves over `𝔽_{s^2}` -/

section MaximalFormulas

variable {k F : Type*} [Field k] [Finite k] [Field F] [Algebra k F]

omit [Finite k] in
private theorem rationalPlaceCard_eq_closedPointCount_one (hF : IsFunctionField k F) :
    rationalPlaceCard hF = closedPointCount k F 1 := by
  rw [rationalPlaceCard_def, ← Nat.card_coe_set_eq, closedPointCount_one_eq_natCard_set]

/-- For a maximal function field `F / k` with `|k| = s ^ 2`,
`a₁(F / k) = s ^ 2 + 1 + 2 * genus k F * s`. -/
theorem closedPointCount_one_of_isMaximal (hF : IsFunctionField k F) {s : ℕ}
    (hs : Nat.card k = s ^ 2) (hmax : FunctionField.IsMaximal hF) :
    closedPointCount k F 1 = s ^ 2 + 1 + 2 * genus k F * s := by
  rw [← rationalPlaceCard_eq_closedPointCount_one hF]
  rw [(FunctionField.isMaximal_iff_of_natCard_eq_sq hF hs).mp hmax]
  ring

/-- For a maximal function field `F / k` over an exact constant field of cardinality `s ^ 2`,
`N₂(F / k) = s ^ 4 + 1 - 2 g s ^ 2` in `ℤ`. -/
theorem placeDegreeDivSum_two_of_isMaximal_int (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {s : ℕ} (hs : Nat.card k = s ^ 2)
    (hmax : FunctionField.IsMaximal hF) :
    (placeDegreeDivSum k F 2 : ℤ) =
      (s : ℤ) ^ 4 + 1 - 2 * (genus k F : ℤ) * (s : ℤ) ^ 2 := by
  have hzeta := (FunctionField.isMaximal_iff_zetaPolynomial_eq hF hex hs).mp hmax
  obtain ⟨R, hRcard, hRne, hRprod, htrace⟩ :=
    exists_reciprocalRoots_and_trace_formula hF hex
  have hRprod' : ((1 + Polynomial.C (s : ℤ) * Polynomial.X) ^ (2 * genus k F)).map
      (Int.castRingHom ℂ) = (R.map fun α ↦ 1 - Polynomial.C α * Polynomial.X).prod := by
    rw [← hzeta]; exact hRprod
  have hall : ∀ α ∈ R, α = -(s : ℂ) := fun α hα ↦ by
    have hα0 := hRne α hα
    have hev := congrArg (Polynomial.eval α⁻¹) hRprod'
    have hrhs : (R.map fun β ↦ 1 - Polynomial.C β * Polynomial.X).prod.eval α⁻¹ = 0 := by
      rw [Polynomial.eval_multiset_prod]
      refine Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨1 - Polynomial.C α * Polynomial.X,
        Multiset.mem_map_of_mem _ hα, ?_⟩)
      simp [mul_inv_cancel₀ hα0]
    rw [hrhs, Polynomial.eval_map, Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_one,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X] at hev
    simp only [Int.coe_castRingHom, Int.cast_natCast] at hev
    have h1 : 1 + (s : ℂ) * α⁻¹ = 0 := eq_zero_of_pow_eq_zero hev
    have hmul := congrArg (· * α) h1
    simp only [add_mul, one_mul, mul_assoc, inv_mul_cancel₀ hα0, mul_one, zero_mul] at hmul
    linear_combination hmul
  have hRrep : R = Multiset.replicate (2 * genus k F) (-(s : ℂ)) :=
    Multiset.eq_replicate.mpr ⟨hRcard, hall⟩
  have hsum_sq : (R.map (· ^ 2)).sum = 2 * (genus k F : ℂ) * (s : ℂ) ^ 2 := by
    rw [hRrep, Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
    push_cast; ring
  have htr2 := htrace 2 zero_lt_two
  rw [hsum_sq, hs] at htr2
  push_cast at htr2
  have hcast : ((placeDegreeDivSum k F 2 : ℤ) : ℂ) =
      (((s : ℤ) ^ 4 + 1 - 2 * (genus k F : ℤ) * (s : ℤ) ^ 2 : ℤ) : ℂ) := by
    push_cast; linear_combination htr2
  exact_mod_cast hcast

/-- For a maximal function field `F / k` over an exact constant field of cardinality `s ^ 2`,
`N₂(F / k) = s ^ 4 + 1 - 2 g s ^ 2` in `ℕ`. -/
theorem placeDegreeDivSum_two_of_isMaximal (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {s : ℕ} (hs : Nat.card k = s ^ 2)
    (hmax : FunctionField.IsMaximal hF) :
    placeDegreeDivSum k F 2 = s ^ 4 + 1 - 2 * genus k F * s ^ 2 := by
  have hint := placeDegreeDivSum_two_of_isMaximal_int hF hex hs hmax
  have hle : 2 * genus k F * s ^ 2 ≤ s ^ 4 + 1 := by
    have hnn : (0 : ℤ) ≤ (placeDegreeDivSum k F 2 : ℤ) := Int.natCast_nonneg _
    rw [hint] at hnn
    have hleZ : ((2 * genus k F * s ^ 2 : ℕ) : ℤ) ≤ ((s ^ 4 + 1 : ℕ) : ℤ) := by
      push_cast; linarith
    exact Int.ofNat_le.mp hleZ
  have hcast : ((placeDegreeDivSum k F 2 : ℕ) : ℤ) =
      ((s ^ 4 + 1 - 2 * genus k F * s ^ 2 : ℕ) : ℤ) := by
    rw [hint, Int.ofNat_sub hle]; push_cast; ring
  exact Int.ofNat.inj hcast

/-- For a maximal function field `F / k` over `|k| = s ^ 2` and a quadratic constant extension
`F₂ = F · k₂`, `#C̃(k₂) = s ^ 4 + 1 - 2 g s ^ 2`. -/
theorem card_rationalPlaces_quadExtension_of_isMaximal
    {k₂ F₂ : Type*} [Field k₂] [Field F₂] [Algebra k k₂] [Algebra k F₂] [Algebra k₂ F₂]
    [Algebra F F₂] [IsScalarTower k k₂ F₂] [IsScalarTower k F F₂]
    [FiniteDimensional k k₂] [Normal k k₂]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {s : ℕ}
    (hs : Nat.card k = s ^ 2) (hmax : FunctionField.IsMaximal hF)
    (hsplit : Polynomial.IsSplittingField k k₂ (X ^ (Nat.card k ^ 2) - X))
    (hcomp : constantCompositum F k₂ F₂ = ⊤) :
    Nat.card {P' : Place k₂ F₂ | P'.degree = 1} = s ^ 4 + 1 - 2 * genus k F * s ^ 2 := by
  have hcount := rationalPlaceCount_constantExtension hF hex zero_lt_two hsplit hcomp
  rw [rationalPlaceCount_def] at hcount
  exact hcount.trans (placeDegreeDivSum_two_of_isMaximal hF hex hs hmax)

/-- For a maximal function field `F / k` over an exact constant field of cardinality `s ^ 2`,
`2 B_2(C̃) = s ^ 4 - (2 g + 1) s ^ 2 - 2 g s` in `ℤ`. -/
theorem two_mul_closedPointCount_two_of_isMaximal_int (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {s : ℕ} (hs : Nat.card k = s ^ 2)
    (hmax : FunctionField.IsMaximal hF) :
    (2 : ℤ) * (closedPointCount k F 2 : ℤ) =
      (s : ℤ) ^ 4 - (2 * (genus k F : ℤ) + 1) * (s : ℤ) ^ 2 - 2 * (genus k F : ℤ) * s := by
  have hN2 := placeDegreeDivSum_two_of_isMaximal_int hF hex hs hmax
  have hdec : (placeDegreeDivSum k F 2 : ℤ) =
      (closedPointCount k F 1 : ℤ) + 2 * (closedPointCount k F 2 : ℤ) := by
    exact_mod_cast placeDegreeDivSum_two hF
  have hN1 : (closedPointCount k F 1 : ℤ) =
      (s : ℤ) ^ 2 + 1 + 2 * (genus k F : ℤ) * s := by
    exact_mod_cast closedPointCount_one_of_isMaximal hF hs hmax
  linarith

/-- For a maximal function field `F / k` over an exact constant field of cardinality `s ^ 2`,
`2 B_2(C̃) = s ^ 4 - (2 g + 1) s ^ 2 - 2 g s` in `ℕ`. -/
theorem two_mul_closedPointCount_two_of_isMaximal (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {s : ℕ} (hs : Nat.card k = s ^ 2)
    (hmax : FunctionField.IsMaximal hF) :
    2 * closedPointCount k F 2 = s ^ 4 - (2 * genus k F + 1) * s ^ 2 - 2 * genus k F * s := by
  have hint := two_mul_closedPointCount_two_of_isMaximal_int hF hex hs hmax
  have hle1 : (2 * genus k F + 1) * s ^ 2 + 2 * genus k F * s ≤ s ^ 4 := by
    have hnn : (0 : ℤ) ≤ (2 : ℤ) * (closedPointCount k F 2 : ℤ) := by positivity
    rw [hint] at hnn
    have hleZ : (((2 * genus k F + 1) * s ^ 2 + 2 * genus k F * s : ℕ) : ℤ) ≤
        ((s ^ 4 : ℕ) : ℤ) := by
      push_cast; linarith
    exact Int.ofNat_le.mp hleZ
  have hcast : ((2 * closedPointCount k F 2 : ℕ) : ℤ) =
      ((s ^ 4 - (2 * genus k F + 1) * s ^ 2 - 2 * genus k F * s : ℕ) : ℤ) := by
    rw [show s ^ 4 - (2 * genus k F + 1) * s ^ 2 - 2 * genus k F * s =
        s ^ 4 - ((2 * genus k F + 1) * s ^ 2 + 2 * genus k F * s) from Nat.sub_sub ..,
      Int.ofNat_sub hle1]
    push_cast; linear_combination hint
  exact Int.ofNat.inj hcast

/-- For a maximal function field `F / k` over an exact constant field of cardinality `s ^ 2`,
`B_2(C̃) = (s ^ 4 - (2 g + 1) s ^ 2 - 2 g s) / 2`. -/
theorem closedPointCount_two_of_isMaximal (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {s : ℕ} (hs : Nat.card k = s ^ 2)
    (hmax : FunctionField.IsMaximal hF) :
    closedPointCount k F 2 =
      (s ^ 4 - (2 * genus k F + 1) * s ^ 2 - 2 * genus k F * s) / 2 := by
  have h := two_mul_closedPointCount_two_of_isMaximal hF hex hs hmax
  omega

end MaximalFormulas

/-! ### Section 3: Excluded Degree-Two Place Bounds and Pigeonhole Criterion -/

section AdmissibleBounds

/-- Degree-two places of `F / k` whose `x`-coordinate is `k`-rational (`deg (P|_{k(x)}) = 1`). -/
def degTwoPlacesOverDegOne (k F : Type*) [Field k] [Field F] [Algebra (RatFunc k) F]
    [Algebra k F] [IsScalarTower k (RatFunc k) F] [Algebra.IsIntegral (RatFunc k) F] :
    Set (Place k F) :=
  {P : Place k F | P.degree = 2 ∧ (P.restrict k (RatFunc k)).degree = 1}

theorem degTwoPlacesOverDegOne_def (k F : Type*) [Field k] [Field F] [Algebra (RatFunc k) F]
    [Algebra k F] [IsScalarTower k (RatFunc k) F] [Algebra.IsIntegral (RatFunc k) F] :
    degTwoPlacesOverDegOne k F =
      {P : Place k F | P.degree = 2 ∧ (P.restrict k (RatFunc k)).degree = 1} := by
  rfl

theorem mem_degTwoPlacesOverDegOne_iff {k F : Type*} [Field k] [Field F]
    [Algebra (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
    [Algebra.IsIntegral (RatFunc k) F] (P : Place k F) :
    P ∈ degTwoPlacesOverDegOne k F ↔ P.degree = 2 ∧ (P.restrict k (RatFunc k)).degree = 1 :=
  Iff.rfl

/-- Degree-two places of `F / k` lying over an irreducible quadratic divisor of `f`
(`f(x(P)) = 0`). -/
def degTwoPlacesOverRoot (k F : Type*) [Field k] [Field F] [Algebra (RatFunc k) F]
    [Algebra k F] [IsScalarTower k (RatFunc k) F] [Algebra.IsIntegral (RatFunc k) F]
    (f : k[X]) : Set (Place k F) :=
  {P : Place k F | P.degree = 2 ∧ (P.restrict k (RatFunc k)).degree = 2 ∧
    ∃ (φ : k[X]) (hφ : Irreducible φ), φ ∣ f ∧
      P.restrict k (RatFunc k) = Place.adicOfIrreducible hφ}

theorem degTwoPlacesOverRoot_def (k F : Type*) [Field k] [Field F] [Algebra (RatFunc k) F]
    [Algebra k F] [IsScalarTower k (RatFunc k) F] [Algebra.IsIntegral (RatFunc k) F]
    (f : k[X]) :
    degTwoPlacesOverRoot k F f =
      {P : Place k F | P.degree = 2 ∧ (P.restrict k (RatFunc k)).degree = 2 ∧
        ∃ (φ : k[X]) (hφ : Irreducible φ), φ ∣ f ∧
          P.restrict k (RatFunc k) = Place.adicOfIrreducible hφ} := by
  rfl

theorem mem_degTwoPlacesOverRoot_iff {k F : Type*} [Field k] [Field F]
    [Algebra (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
    [Algebra.IsIntegral (RatFunc k) F] (f : k[X]) (P : Place k F) :
    P ∈ degTwoPlacesOverRoot k F f ↔
      P.degree = 2 ∧ (P.restrict k (RatFunc k)).degree = 2 ∧
        ∃ (φ : k[X]) (hφ : Irreducible φ), φ ∣ f ∧
          P.restrict k (RatFunc k) = Place.adicOfIrreducible hφ :=
  Iff.rfl

/-- Admissible degree-two places of `F / k`: `deg P = 2`, `x(P) ∉ k`, and `f(x(P)) ≠ 0`. -/
def degTwoAdmissiblePlaces (k F : Type*) [Field k] [Field F] [Algebra (RatFunc k) F]
    [Algebra k F] (f : k[X]) : Set (Place k F) :=
  {P : Place k F | P.degree = 2 ∧
    ∃ hx : coordX k F ∈ P.integers,
      IsLocalRing.residue P.integers ⟨coordX k F, hx⟩ ∉
        Set.range (algebraMap k P.ResidueField) ∧
      Polynomial.aeval (IsLocalRing.residue P.integers ⟨coordX k F, hx⟩) f ≠ 0}

theorem degTwoAdmissiblePlaces_def (k F : Type*) [Field k] [Field F] [Algebra (RatFunc k) F]
    [Algebra k F] (f : k[X]) :
    degTwoAdmissiblePlaces k F f =
      {P : Place k F | P.degree = 2 ∧
        ∃ hx : coordX k F ∈ P.integers,
          IsLocalRing.residue P.integers ⟨coordX k F, hx⟩ ∉
            Set.range (algebraMap k P.ResidueField) ∧
          Polynomial.aeval (IsLocalRing.residue P.integers ⟨coordX k F, hx⟩) f ≠ 0} := by
  rfl

theorem mem_degTwoAdmissiblePlaces_iff {k F : Type*} [Field k] [Field F]
    [Algebra (RatFunc k) F] [Algebra k F] (f : k[X]) (P : Place k F) :
    P ∈ degTwoAdmissiblePlaces k F f ↔
      P.degree = 2 ∧
        ∃ hx : coordX k F ∈ P.integers,
          IsLocalRing.residue P.integers ⟨coordX k F, hx⟩ ∉
            Set.range (algebraMap k P.ResidueField) ∧
          Polynomial.aeval (IsLocalRing.residue P.integers ⟨coordX k F, hx⟩) f ≠ 0 :=
  Iff.rfl

section PolyDivisors

variable {k : Type u} [Field k]

private theorem isCoprime_of_monic_irreducible_ne {φ ψ : k[X]}
    (hφm : φ.Monic) (hφi : Irreducible φ) (hψm : ψ.Monic) (hψi : Irreducible ψ) (hne : φ ≠ ψ) :
    IsCoprime φ ψ := by
  refine EuclideanDomain.isCoprime_of_dvd (fun h ↦ hφi.ne_zero h.1) fun d hd_nu _ hdφ hdψ ↦ ?_
  rcases hdφ with ⟨r, hr⟩
  rcases hφi.isUnit_or_isUnit hr with hdu | hru
  · exact hd_nu hdu
  · rcases hru with ⟨u, rfl⟩
    have hφd : φ ∣ d := ⟨(u⁻¹ : k[X]ˣ), by rw [hr, mul_assoc, Units.mul_inv, mul_one]⟩
    have hφψ : φ ∣ ψ := hφd.trans hdψ
    rcases hφψ with ⟨s, hs⟩
    rcases hψi.isUnit_or_isUnit hs with hφu | hsu
    · exact hφi.not_isUnit hφu
    · exact hne (Polynomial.eq_of_monic_of_associated hφm hψm ⟨hsu.unit, hs.symm⟩)

private theorem finite_and_natCard_monic_irreducible_quad_divisors_le {g : ℕ} {f : k[X]}
    (hdeg : f.natDegree = 2 * g + 1) :
    Finite {φ : k[X] // φ.Monic ∧ Irreducible φ ∧ φ.natDegree = 2 ∧ φ ∣ f} ∧
      Nat.card {φ : k[X] // φ.Monic ∧ Irreducible φ ∧ φ.natDegree = 2 ∧ φ ∣ f} ≤ g := by
  classical
  let S : Set k[X] := {φ : k[X] | φ.Monic ∧ Irreducible φ ∧ φ.natDegree = 2 ∧ φ ∣ f}
  have hfinset_le : ∀ T : Finset k[X], (∀ φ ∈ T, φ ∈ S) → T.card ≤ g := by
    intro T hT
    have hprod_dvd : ∏ φ ∈ T, φ ∣ f := by
      induction T using Finset.induction_on with
      | empty => simp
      | @insert φ T' hφT ih =>
        rw [Finset.prod_insert hφT]
        have hφS := hT φ (Finset.mem_insert_self φ T')
        have hT'S : ∀ ψ ∈ T', ψ ∈ S := fun ψ hψ ↦ hT ψ (Finset.mem_insert_of_mem hψ)
        have hcop : IsCoprime φ (∏ ψ ∈ T', ψ) := IsCoprime.prod_right fun ψ hψ ↦
          isCoprime_of_monic_irreducible_ne hφS.1 hφS.2.1 (hT'S ψ hψ).1 (hT'S ψ hψ).2.1
            fun hEq ↦ hφT (hEq ▸ hψ)
        exact hcop.mul_dvd hφS.2.2.2 (ih hT'S)
    have hf0 : f ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hdeg; omega
    have hdeg_le := Polynomial.natDegree_le_of_dvd hprod_dvd hf0
    have hprod_deg : (∏ φ ∈ T, φ).natDegree = 2 * T.card := by
      have hmon : ∀ φ ∈ T, φ.Monic := fun φ hφ ↦ (hT φ hφ).1
      rw [Polynomial.natDegree_prod' T (fun φ ↦ φ) (by
        rw [Finset.prod_eq_one (fun φ hφ ↦ (hmon φ hφ).leadingCoeff)]
        exact one_ne_zero)]
      calc ∑ φ ∈ T, φ.natDegree = ∑ _φ ∈ T, 2 := Finset.sum_congr rfl fun φ hφ ↦ (hT φ hφ).2.2.1
        _ = T.card * 2 := Finset.sum_const _
        _ = 2 * T.card := mul_comm _ _
    rw [hprod_deg, hdeg] at hdeg_le
    omega
  have hSfin : S.Finite := by
    by_contra hinf
    obtain ⟨T, hTS, hTcard⟩ := Set.Infinite.exists_subset_card_eq hinf (g + 1)
    have := hfinset_le T fun φ hφ ↦ hTS hφ
    omega
  have hfin_sub : Finite {φ : k[X] // φ ∈ S} := hSfin.to_subtype
  refine ⟨hfin_sub, ?_⟩
  change Nat.card {φ : k[X] // φ ∈ S} ≤ g
  have hcard_eq : Nat.card {φ : k[X] // φ ∈ S} = hSfin.toFinset.card := by
    rw [← Set.ncard_eq_toFinset_card S hSfin, ← Nat.card_coe_set_eq S]
  rw [hcard_eq]
  exact hfinset_le hSfin.toFinset fun _ h ↦ hSfin.mem_toFinset.mp h

end PolyDivisors

section OddModelAnalysis

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F] [Algebra.IsIntegral (RatFunc k) F]

omit [Algebra.IsIntegral (RatFunc k) F] in
private theorem ne_placeInfty_of_degree_eq_two {f : k[X]} (hodd : Odd f.natDegree) {y : F}
    (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    {P : Place k F} (hP : P.degree = 2) : P ≠ placeInfty hodd hgen hy := fun hEq ↦ by
  rw [hEq, degree_placeInfty] at hP; omega

private theorem restrict_ne_infty_of_degree_eq_two {f : k[X]} (hodd : Odd f.natDegree) {y : F}
    (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    {P : Place k F} (hP : P.degree = 2) :
    P.restrict k (RatFunc k) ≠ Place.infty k := fun hinf ↦ by
  have : FiniteDimensional (RatFunc k) F := finiteDimensional_of_oddModel hodd hgen hy
  exact ne_placeInfty_of_degree_eq_two hodd hgen hy hP
    (eq_placeInfty_of_restrict_eq_infty hodd hgen hy P hinf)

private theorem unique_degTwo_over_degOne_place {f : k[X]} (hodd : Odd f.natDegree) {y : F}
    (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    {q : Place k (RatFunc k)} (hq : q.degree = 1) {P₁ P₂ : Place k F}
    (hP₁d : P₁.degree = 2) (hP₂d : P₂.degree = 2)
    (hP₁r : P₁.restrict k (RatFunc k) = q) (hP₂r : P₂.restrict k (RatFunc k) = q) :
    P₁ = P₂ := by
  classical
  have : FiniteDimensional (RatFunc k) F := finiteDimensional_of_oddModel hodd hgen hy
  have hf₁ : Place.relativeDegree k (RatFunc k) P₁ = 2 := by
    have hd := Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k) P₁
    rw [hP₁d, hP₁r, hq, one_mul] at hd; exact hd.symm
  have hf₂ : Place.relativeDegree k (RatFunc k) P₂ = 2 := by
    have hd := Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k) P₂
    rw [hP₂d, hP₂r, hq, one_mul] at hd; exact hd.symm
  by_contra hne
  have hsum := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank k (RatFunc k) q {P₁, P₂}
    fun Q hQ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl <;> assumption
  rw [Finset.sum_pair hne, hf₁, hf₂, finrank_ratFunc_eq_two_of_oddModel hodd hgen hy] at hsum
  have := Place.ramificationIdx_pos (RatFunc k) P₁
  have := Place.ramificationIdx_pos (RatFunc k) P₂
  nlinarith

/-- Over `x = a` (`a ∈ k`), there exists a degree-two place of `y² = f(x)` if and only if
`f(a)` is not a square in `k`. -/
theorem exists_degTwoPlace_over_X_sub_C_iff_not_isSquare (h2 : (2 : k) ≠ 0) {f : k[X]}
    (hf : Squarefree f) (hodd : Odd f.natDegree) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) (a : k) :
    (∃ P : Place k F, P.degree = 2 ∧
      P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C a)) ↔
      ¬ IsSquare (f.eval a) := by
  classical
  have : FiniteDimensional (RatFunc k) F := finiteDimensional_of_oddModel hodd hgen hy
  have hF : IsFunctionField k F := isFunctionField_of_oddModel hodd hgen hy
  set q₀ := Place.adicOfIrreducible (irreducible_X_sub_C a)
  constructor
  · rintro ⟨P, hPdeg, hPr⟩ ⟨b, hb⟩
    have hab : b ^ 2 = f.eval a := by rw [sq, hb]
    by_cases hb0 : b = 0
    · subst hb0
      have hdvd : X - C a ∣ f := dvd_iff_isRoot.mpr (by simpa using hab.symm)
      have hsq := congrArg P.ord hy
      rw [Place.ord_pow, Place.ord_algebraMap_restrict k (RatFunc k), hPr,
        Place.ord_adicOfIrreducible_algebraMap_of_squarefree (irreducible_X_sub_C a) hf,
        ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h), mul_one] at hsq
      have he2 : Place.ramificationIdx (RatFunc k) P = 2 := by
        have hle_e := Place.ramificationIdx_le_finrank (RatFunc k) P
        have hpos_e := Place.ramificationIdx_pos (RatFunc k) P
        rw [finrank_ratFunc_eq_two_of_oddModel hodd hgen hy] at hle_e
        omega
      have hf2 : Place.relativeDegree k (RatFunc k) P = 2 := by
        have hd := Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k) P
        rw [hPdeg, hPr, Place.degree_adicOfIrreducible_X_sub_C, one_mul] at hd; exact hd.symm
      have hle := Place.ramificationIdx_mul_relativeDegree_le_finrank k (RatFunc k) P
      rw [he2, hf2, finrank_ratFunc_eq_two_of_oddModel hodd hgen hy] at hle; omega
    · obtain ⟨Q, hQr, hQd, _, _, _⟩ :=
        Place.exists_ord_sub_pos_of_sq_eq h2 hf hodd.pos hgen hy hb0 hab
      have hne : P ≠ Q := fun hEq ↦ by rw [hEq, hQd] at hPdeg; omega
      have hsum := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank k (RatFunc k) q₀ {P, Q}
        fun R hR ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hR
          rcases hR with rfl | rfl <;> assumption
      have hfP : Place.relativeDegree k (RatFunc k) P = 2 := by
        have hd := Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k) P
        rw [hPdeg, hPr, Place.degree_adicOfIrreducible_X_sub_C, one_mul] at hd; exact hd.symm
      rw [Finset.sum_pair hne, hfP, finrank_ratFunc_eq_two_of_oddModel hodd hgen hy] at hsum
      have := Place.ramificationIdx_pos (RatFunc k) P
      have := Place.ramificationIdx_pos (RatFunc k) Q
      have := Place.one_le_relativeDegree k (RatFunc k) Q
      nlinarith
  · intro hnsq
    obtain ⟨P, hP⟩ :=
      Place.restrict_surjective_of_finiteDimensional (IsFunctionField.ratFunc k) hF q₀
    replace hP : P.restrict k (RatFunc k) = q₀ := hP
    have hdeg_rel : P.degree = Place.relativeDegree k (RatFunc k) P := by
      rw [Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k) P, hP,
        Place.degree_adicOfIrreducible_X_sub_C, one_mul]
    have hle : Place.relativeDegree k (RatFunc k) P ≤ 2 := by
      have hle_fin := Place.ramificationIdx_mul_relativeDegree_le_finrank k (RatFunc k) P
      have hpos_e := Place.ramificationIdx_pos (RatFunc k) P
      rw [finrank_ratFunc_eq_two_of_oddModel hodd hgen hy] at hle_fin
      nlinarith
    have hge : 1 ≤ Place.relativeDegree k (RatFunc k) P :=
      Place.one_le_relativeDegree k (RatFunc k) P
    refine ⟨P, ?_, hP⟩
    by_contra hne2
    have hP1 : P.degree = 1 := by omega
    have hPinf : P ≠ placeInfty hodd hgen hy := fun hEq ↦ by
      rw [hEq, restrict_placeInfty] at hP
      exact Place.adicOfIrreducible_ne_infty _ hP.symm
    have hx_int := coordX_mem_integers_of_ne_placeInfty hodd hgen hy hPinf
    have hy_int := y_mem_integers_of_ne_placeInfty hodd hgen hy hPinf
    set e := (P.residueFieldEquivOfDegreeEqOne hP1).symm
    set b : k := e (IsLocalRing.residue P.integers ⟨y, hy_int⟩)
    have hx_res : IsLocalRing.residue P.integers ⟨coordX k F, hx_int⟩ =
        algebraMap k P.ResidueField a := by
      rw [← sub_eq_zero, Place.algebraMap_residueField, ← map_sub,
        P.residue_eq_zero_iff_ord_pos]
      · change 0 < P.ord (coordX k F - algebraMap k F a)
        rw [show coordX k F - algebraMap k F a =
            algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (X - C a)) by
          rw [← polyToF_eq_algebraMap, map_sub, polyToF_X, polyToF_C]]
        exact Place.ord_algebraMap_pos_of_restrict_eq (irreducible_X_sub_C a) hP
          (X_sub_C_ne_zero a) dvd_rfl
      · change coordX k F - algebraMap k F a ≠ 0
        rw [show coordX k F - algebraMap k F a = polyToF k F (X - C a) by simp]
        exact polyToF_ne_zero (X_sub_C_ne_zero a)
    have hsq_int : (⟨y, hy_int⟩ : P.integers) ^ 2 =
        Polynomial.aeval (⟨coordX k F, hx_int⟩ : P.integers) f := Subtype.ext (by
      change y ^ 2 = ((Polynomial.aeval (⟨coordX k F, hx_int⟩ : P.integers) f : P.integers) : F)
      rw [Place.coe_aeval_integers, ← polyToF_apply, polyToF_eq_algebraMap, hy])
    have hsq_k : b ^ 2 = f.eval a := by
      have h := congrArg (fun z : P.integers ↦ e (IsLocalRing.residue P.integers z)) hsq_int
      rw [map_pow, map_pow, Place.residue_aeval, hx_res] at h
      simpa [b, e, Polynomial.aeval_algebraMap_apply] using h
    exact hnsq ⟨b, by rw [← sq, hsq_k]⟩

/-- At most `|k|` places of degree `2` have a `k`-rational `x`-coordinate. -/
theorem natCard_degTwoPlacesOverDegOne_le [Finite k] {f : k[X]} (hodd : Odd f.natDegree) {y : F}
    (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    Nat.card (degTwoPlacesOverDegOne k F) ≤ Nat.card k := by
  have hex_a (P : degTwoPlacesOverDegOne k F) :
      ∃ a : k, P.1.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C a) := by
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C P.2.2 with hinf | ⟨a, ha⟩
    · exact absurd hinf (restrict_ne_infty_of_degree_eq_two hodd hgen hy P.2.1)
    · exact ⟨a, ha⟩
  let φ : degTwoPlacesOverDegOne k F → k := fun P ↦ (hex_a P).choose
  have hinj : Function.Injective φ := fun P₁ P₂ hEq ↦ by
    apply Subtype.ext
    have h1 : P₁.1.restrict k (RatFunc k) =
        Place.adicOfIrreducible (irreducible_X_sub_C (φ P₁)) := (hex_a P₁).choose_spec
    have h2 : P₂.1.restrict k (RatFunc k) =
        Place.adicOfIrreducible (irreducible_X_sub_C (φ P₂)) := (hex_a P₂).choose_spec
    rw [hEq] at h1
    exact unique_degTwo_over_degOne_place hodd hgen hy
      (Place.degree_adicOfIrreducible_X_sub_C (φ P₂)) P₁.2.1 P₂.2.1 h1 h2
  exact Nat.card_le_card_of_injective φ hinj

private theorem unique_place_over_irreducible_dvd {f : k[X]} (hf : Squarefree f)
    (hodd : Odd f.natDegree) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    {φ : k[X]} (hφ : Irreducible φ) (hφf : φ ∣ f) {P₁ P₂ : Place k F}
    (hP₁ : P₁.restrict k (RatFunc k) = Place.adicOfIrreducible hφ)
    (hP₂ : P₂.restrict k (RatFunc k) = Place.adicOfIrreducible hφ) :
    P₁ = P₂ := by
  classical
  have : FiniteDimensional (RatFunc k) F := finiteDimensional_of_oddModel hodd hgen hy
  have he (P : Place k F) (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible hφ) :
      Place.ramificationIdx (RatFunc k) P = 2 := by
    have hsq := congrArg P.ord hy
    rw [Place.ord_pow, Place.ord_algebraMap_restrict k (RatFunc k), hP,
      Place.ord_adicOfIrreducible_algebraMap_of_squarefree hφ hf,
      ite_eq_left_iff.mpr (fun h ↦ absurd hφf h), mul_one] at hsq
    have hle := Place.ramificationIdx_le_finrank (RatFunc k) P
    have hpos_e := Place.ramificationIdx_pos (RatFunc k) P
    rw [finrank_ratFunc_eq_two_of_oddModel hodd hgen hy] at hle
    omega
  by_contra hne
  have hsum := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank k (RatFunc k)
    (Place.adicOfIrreducible hφ) {P₁, P₂} fun Q hQ ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hQ
      rcases hQ with rfl | rfl <;> assumption
  rw [Finset.sum_pair hne, he P₁ hP₁, he P₂ hP₂, finrank_ratFunc_eq_two_of_oddModel hodd hgen hy]
    at hsum
  have := Place.one_le_relativeDegree k (RatFunc k) P₁
  have := Place.one_le_relativeDegree k (RatFunc k) P₂
  nlinarith

/-- At most `g` places of degree `2` lie over an irreducible quadratic factor of `f`. -/
theorem natCard_degTwoPlacesOverRoot_le {g : ℕ} {f : k[X]} (hf : Squarefree f)
    (hdeg : f.natDegree = 2 * g + 1) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    Nat.card (degTwoPlacesOverRoot k F f) ≤ g := by
  have hodd := odd_of_eq_two_mul_add_one hdeg
  let S := {φ : k[X] // φ.Monic ∧ Irreducible φ ∧ φ.natDegree = 2 ∧ φ ∣ f}
  have hex_monic (P : degTwoPlacesOverRoot k F f) :
      ∃ φ : S, P.1.restrict k (RatFunc k) = Place.adicOfIrreducible φ.2.2.1 := by
    obtain ⟨_, hqdeg, q, hqi, hqf, hPq⟩ := P.2
    have hq0 : q.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hqi.ne_zero
    set φ : k[X] := q * Polynomial.C q.leadingCoeff⁻¹
    have hφ_ass : Associated q φ :=
      ⟨(Polynomial.isUnit_C.mpr (inv_ne_zero hq0).isUnit).unit, rfl⟩
    have hφm : φ.Monic := Polynomial.monic_mul_C_of_leadingCoeff_mul_eq_one (mul_inv_cancel₀ hq0)
    have hφi : Irreducible φ := hφ_ass.irreducible_iff.mp hqi
    have hφdeg : φ.natDegree = 2 := by
      have h := Place.degree_adicOfIrreducible hφi
      rw [← (Place.adicOfIrreducible_eq_adicOfIrreducible_iff hqi hφi).mpr hφ_ass, ← hPq,
        hqdeg] at h
      exact h.symm
    have hφf : φ ∣ f := hφ_ass.symm.dvd.trans hqf
    refine ⟨⟨φ, hφm, hφi, hφdeg, hφf⟩, ?_⟩
    rw [hPq, Place.adicOfIrreducible_eq_adicOfIrreducible_iff]
    exact hφ_ass
  let ψ : degTwoPlacesOverRoot k F f → S := fun P ↦ (hex_monic P).choose
  have hinj : Function.Injective ψ := fun P₁ P₂ hEq ↦ by
    apply Subtype.ext
    have h1 := (hex_monic P₁).choose_spec
    have h2 := (hex_monic P₂).choose_spec
    change P₁.1.restrict k (RatFunc k) = Place.adicOfIrreducible (ψ P₁).2.2.1 at h1
    change P₂.1.restrict k (RatFunc k) = Place.adicOfIrreducible (ψ P₂).2.2.1 at h2
    rw [hEq] at h1
    exact unique_place_over_irreducible_dvd hf hodd hgen hy (ψ P₂).2.2.1 (ψ P₂).2.2.2.2 h1 h2
  obtain ⟨hSfin, hSle⟩ := finite_and_natCard_monic_irreducible_quad_divisors_le (k := k) hdeg
  exact (Nat.card_le_card_of_injective ψ hinj).trans hSle

private theorem degTwo_subset_union {g : ℕ} {f : k[X]}
    (hdeg : f.natDegree = 2 * g + 1) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    {P : Place k F | P.degree = 2} ⊆
      degTwoAdmissiblePlaces k F f ∪ degTwoPlacesOverDegOne k F ∪
        degTwoPlacesOverRoot k F f := by
  intro P hPdeg
  have hodd := odd_of_eq_two_mul_add_one hdeg
  have : FiniteDimensional (RatFunc k) F := finiteDimensional_of_oddModel hodd hgen hy
  have hPinf := ne_placeInfty_of_degree_eq_two hodd hgen hy hPdeg
  have hPr_ne := restrict_ne_infty_of_degree_eq_two hodd hgen hy hPdeg
  obtain ⟨q, hq, hPq⟩ := (Place.eq_infty_or_exists_eq_adicOfIrreducible
    (P.restrict k (RatFunc k))).resolve_left hPr_ne
  have hqdeg : (P.restrict k (RatFunc k)).degree = 1 ∨
      (P.restrict k (RatFunc k)).degree = 2 := by
    have hd := Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k) P
    rw [hPdeg] at hd
    have hq1 : 1 ≤ (P.restrict k (RatFunc k)).degree := by
      rw [hPq, Place.degree_adicOfIrreducible]
      exact Nat.pos_of_ne_zero fun h0 ↦
        hq.not_isUnit (Polynomial.isUnit_iff_degree_eq_zero.mpr
          ((Polynomial.degree_eq_iff_natDegree_eq hq.ne_zero).mpr h0))
    have hf1 := Place.one_le_relativeDegree k (RatFunc k) P
    have : (P.restrict k (RatFunc k)).degree ≤ 2 := by nlinarith
    omega
  rcases hqdeg with hd1 | hd2
  · exact Or.inl (Or.inr ⟨hPdeg, hd1⟩)
  · have hx := coordX_mem_integers_of_ne_placeInfty hodd hgen hy hPinf
    set α : P.ResidueField := IsLocalRing.residue P.integers ⟨coordX k F, hx⟩
    have hα_root : Polynomial.aeval α q = 0 := by
      have hpos : 0 < P.ord (polyToF k F q) := by
        rw [polyToF_eq_algebraMap]
        exact Place.ord_algebraMap_pos_of_restrict_eq hq hPq hq.ne_zero dvd_rfl
      have hres0 := (P.residue_eq_zero_iff_ord_pos (f := ⟨polyToF k F q,
        polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hPinf q⟩)
          (polyToF_ne_zero hq.ne_zero)).mpr
        hpos
      have hsub : (⟨polyToF k F q, polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hPinf q⟩ :
          P.integers) = Polynomial.aeval ⟨coordX k F, hx⟩ q :=
        Subtype.ext (by simp [Place.coe_aeval_integers, polyToF_apply])
      rwa [hsub, Place.residue_aeval] at hres0
    have hα : α ∉ Set.range (algebraMap k P.ResidueField) := by
      rintro ⟨c, hc⟩
      rw [← hc, Polynomial.aeval_algebraMap_apply] at hα_root
      have hc0 : q.eval c = 0 :=
        (algebraMap k P.ResidueField).injective (hα_root.trans (map_zero _).symm)
      obtain ⟨r, hr⟩ := Polynomial.dvd_iff_isRoot.mpr hc0
      rcases hq.isUnit_or_isUnit hr with hu | hu
      · exact Polynomial.not_isUnit_X_sub_C c hu
      · have hdegq : q.natDegree = 2 := by rw [← Place.degree_adicOfIrreducible hq, ← hPq, hd2]
        have hr0 : r ≠ 0 := fun h0 ↦ hq.ne_zero (by rw [hr, h0, mul_zero])
        have hm := congrArg Polynomial.natDegree hr
        rw [hdegq, Polynomial.natDegree_mul (X_sub_C_ne_zero c) hr0, Polynomial.natDegree_X_sub_C,
          Polynomial.natDegree_eq_zero_of_isUnit hu] at hm
        omega
    by_cases hfα : Polynomial.aeval α f = 0
    · have hdvd : q ∣ f := by
        have hfin : Module.finrank k P.ResidueField = 2 := by
          rw [← Place.degree_eq_finrank, hPdeg]
        have hmin_dvd : minpoly k α ∣ f := minpoly.dvd k α hfα
        have hmin_q : minpoly k α ∣ q := minpoly.dvd k α hα_root
        obtain ⟨r, hr⟩ := hmin_q
        rcases hq.isUnit_or_isUnit hr with hu | hru
        · exact absurd hu (irreducible_minpoly_quad hfin α).not_isUnit
        · have hass' : Associated (minpoly k α) q := ⟨hru.unit, hr.symm⟩
          exact hass'.symm.dvd.trans hmin_dvd
      exact Or.inr ⟨hPdeg, hd2, q, hq, hdvd, hPq⟩
    · exact Or.inl (Or.inl ⟨hPdeg, hx, hα, hfα⟩)

/-- **Remark 3.7 pigeonhole lower bound**:
`B_2(C̃) ≤ #{admissible degree-2 places} + |k| + g`. -/
theorem closedPointCount_two_le_card_admissible_add [Finite k] {g : ℕ} {f : k[X]}
    (hf : Squarefree f) (hdeg : f.natDegree = 2 * g + 1) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    closedPointCount k F 2 ≤
      Nat.card (degTwoAdmissiblePlaces k F f) + Nat.card k + g := by
  have hodd := odd_of_eq_two_mul_add_one hdeg
  have hF := isFunctionField_of_oddModel hodd hgen hy
  have hfin2 : {P : Place k F | P.degree = 2}.Finite := finite_setOf_place_degree_eq hF 2
  have hfin_adm : (degTwoAdmissiblePlaces k F f).Finite :=
    hfin2.subset fun _ h ↦ h.1
  have hfin_d1 : (degTwoPlacesOverDegOne k F).Finite :=
    hfin2.subset fun _ h ↦ h.1
  have hfin_rt : (degTwoPlacesOverRoot k F f).Finite :=
    hfin2.subset fun _ h ↦ h.1
  have hsub := degTwo_subset_union hdeg hgen hy
  have hcard_le : closedPointCount k F 2 ≤
      Nat.card (degTwoAdmissiblePlaces k F f) + Nat.card (degTwoPlacesOverDegOne k F) +
        Nat.card (degTwoPlacesOverRoot k F f) := by
    rw [closedPointCount_def, ← Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦ Iff.rfl)]
    simp only [Nat.card_coe_set_eq]
    calc {P : Place k F | P.degree = 2}.ncard
        ≤ (degTwoAdmissiblePlaces k F f ∪ degTwoPlacesOverDegOne k F ∪
            degTwoPlacesOverRoot k F f).ncard :=
          Set.ncard_le_ncard hsub ((hfin_adm.union hfin_d1).union hfin_rt)
      _ ≤ (degTwoAdmissiblePlaces k F f ∪ degTwoPlacesOverDegOne k F).ncard +
            (degTwoPlacesOverRoot k F f).ncard := Set.ncard_union_le _ _
      _ ≤ (degTwoAdmissiblePlaces k F f).ncard + (degTwoPlacesOverDegOne k F).ncard +
            (degTwoPlacesOverRoot k F f).ncard := by
          gcongr; exact Set.ncard_union_le _ _
  have hd1 := natCard_degTwoPlacesOverDegOne_le hodd hgen hy
  have hrt := natCard_degTwoPlacesOverRoot_le hf hdeg hgen hy
  omega

/-- Equivalent lower-bound form of Remark 3.7:
`B_2(C̃) - |k| - g ≤ #{admissible degree-2 places}`. -/
theorem card_admissible_ge_sub [Finite k] {g : ℕ} {f : k[X]} (hf : Squarefree f)
    (hdeg : f.natDegree = 2 * g + 1) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    closedPointCount k F 2 - Nat.card k - g ≤ Nat.card (degTwoAdmissiblePlaces k F f) := by
  have := closedPointCount_two_le_card_admissible_add hf hdeg hgen hy
  omega

/-! ### Section 4: Extracting an Admissible Degree-Two Place with Standing Hypotheses -/

/-- Any degree-two place `P` of an odd-degree model with `x(P) ∉ k` and `f(x(P)) ≠ 0` satisfies
all remaining standing hypotheses of Theorems 3.3, 3.4, and 3.5 for `(P, α, β)` with
`k₂ = P.ResidueField`. -/
theorem admissible_place_standing_hypotheses [Finite k] {g : ℕ} {f : k[X]}
    (hdeg : f.natDegree = 2 * g + 1) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    {P : Place k F} (hPdeg : P.degree = 2) (hx : coordX k F ∈ P.integers)
    (hα : IsLocalRing.residue P.integers ⟨coordX k F, hx⟩ ∉
      Set.range (algebraMap k P.ResidueField)) :
    let α : P.ResidueField := IsLocalRing.residue P.integers ⟨coordX k F, hx⟩
    have hy_int : y ∈ P.integers :=
      y_mem_integers_of_ne_placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy
        (fun hEq ↦ by rw [hEq, degree_placeInfty] at hPdeg; omega)
    let β : P.ResidueField := IsLocalRing.residue P.integers ⟨y, hy_int⟩
    have hfin : Module.finrank k P.ResidueField = 2 := by rw [← Place.degree_eq_finrank, hPdeg]
    β ^ 2 = Polynomial.aeval α f ∧
      P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α) ∧
      1 ≤ P.ord (shiftedY hfin hα β y) := by
  intro α hy_int β hfin
  have hodd := odd_of_eq_two_mul_add_one hdeg
  have : FiniteDimensional (RatFunc k) F := finiteDimensional_of_oddModel hodd hgen hy
  have hPinf := ne_placeInfty_of_degree_eq_two hodd hgen hy hPdeg
  have hβ : β ^ 2 = Polynomial.aeval α f := by
    have hsq_int : (⟨y, hy_int⟩ : P.integers) ^ 2 =
        Polynomial.aeval (⟨coordX k F, hx⟩ : P.integers) f := Subtype.ext (by
      change y ^ 2 = ((Polynomial.aeval (⟨coordX k F, hx⟩ : P.integers) f : P.integers) : F)
      rw [Place.coe_aeval_integers, ← polyToF_apply, polyToF_eq_algebraMap, hy])
    have hres := congrArg (IsLocalRing.residue P.integers) hsq_int
    rwa [map_pow, Place.residue_aeval] at hres
  have hPr : P.restrict k (RatFunc k) =
      Place.adicOfIrreducible (irreducible_minpoly_quad hfin α) := by
    obtain ⟨q, hq, hPq⟩ := (Place.eq_infty_or_exists_eq_adicOfIrreducible
      (P.restrict k (RatFunc k))).resolve_left
      (restrict_ne_infty_of_degree_eq_two hodd hgen hy hPdeg)
    have hpos : 0 < P.ord (polyToF k F q) := by
      rw [polyToF_eq_algebraMap]
      exact Place.ord_algebraMap_pos_of_restrict_eq hq hPq hq.ne_zero dvd_rfl
    have hres0 := (P.residue_eq_zero_iff_ord_pos (f := ⟨polyToF k F q,
      polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hPinf q⟩) (polyToF_ne_zero hq.ne_zero)).mpr
      hpos
    have hsub : (⟨polyToF k F q, polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hPinf q⟩ :
        P.integers) = Polynomial.aeval ⟨coordX k F, hx⟩ q :=
      Subtype.ext (by simp [Place.coe_aeval_integers, polyToF_apply])
    rw [hsub, Place.residue_aeval] at hres0
    have hmin_dvd : minpoly k α ∣ q := minpoly.dvd k α hres0
    obtain ⟨r, hr⟩ := hmin_dvd
    have hru : IsUnit r := (hq.isUnit_or_isUnit hr).resolve_left
      (irreducible_minpoly_quad hfin α).not_isUnit
    rw [hPq, Place.adicOfIrreducible_eq_adicOfIrreducible_iff]
    exact Associated.symm ⟨hru.unit, hr.symm⟩
  have ht_ne0 : shiftedY hfin hα β y ≠ 0 := by
    rw [shiftedY_def]
    intro h0
    have hyeq := sub_eq_zero.mp h0
    set Pinf := placeInfty hodd hgen hy
    by_cases hlam0 : interpPoly hfin hα β = 0
    · rw [hlam0, map_zero] at hyeq
      exact y_ne_zero_of_oddModel hodd hy hyeq
    · have hord := congrArg Pinf.ord hyeq
      rw [ord_placeInfty_y hdeg hgen hy, ord_placeInfty_polyToF hodd hgen hy] at hord
      omega
  have ht_mem : shiftedY hfin hα β y ∈ P.integers := by
    rw [shiftedY_def]
    exact sub_mem hy_int (polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hPinf _)
  have ht_res : IsLocalRing.residue P.integers ⟨shiftedY hfin hα β y, ht_mem⟩ = 0 := by
    have hsub : (⟨shiftedY hfin hα β y, ht_mem⟩ : P.integers) =
        ⟨y, hy_int⟩ - Polynomial.aeval ⟨coordX k F, hx⟩ (interpPoly hfin hα β) :=
      Subtype.ext (by simp [Place.coe_aeval_integers, shiftedY_def, polyToF_apply])
    rw [hsub, map_sub, Place.residue_aeval, aeval_interpPoly, sub_self]
  have ht_pos : 1 ≤ P.ord (shiftedY hfin hα β y) := by
    have h := (P.residue_eq_zero_iff_ord_pos ht_ne0).mp ht_res
    dsimp only at h
    omega
  exact ⟨hβ, hPr, ht_pos⟩

/-- **Remark 3.7 sufficient existence criterion**: if `|k| + g < B_2(C̃)`, then there exists a
degree-two place `P` of `F / k` together with `α, β ∈ P.ResidueField` satisfying all standing
hypotheses of Theorems 3.3, 3.4, and 3.5 (`α ∉ k`, `β² = f(α) ≠ 0`, `P|_{k(x)} = P_{minpoly α}`,
`1 ≤ v_P(y - λ(x))`). -/
theorem exists_admissible_degreeTwo_place [Finite k] {g : ℕ} {f : k[X]}
    (hf : Squarefree f) (hdeg : f.natDegree = 2 * g + 1) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    (hcnt : Nat.card k + g < closedPointCount k F 2) :
    ∃ P : Place k F, P.degree = 2 ∧
      ∃ (hx : coordX k F ∈ P.integers) (hy_int : y ∈ P.integers),
        let α : P.ResidueField := IsLocalRing.residue P.integers ⟨coordX k F, hx⟩
        let β : P.ResidueField := IsLocalRing.residue P.integers ⟨y, hy_int⟩
        ∃ (hfin : Module.finrank k P.ResidueField = 2)
          (hα : α ∉ Set.range (algebraMap k P.ResidueField)),
          β ^ 2 = Polynomial.aeval α f ∧
            Polynomial.aeval α f ≠ 0 ∧
            P.restrict k (RatFunc k) =
              Place.adicOfIrreducible (irreducible_minpoly_quad hfin α) ∧
            1 ≤ P.ord (shiftedY hfin hα β y) := by
  have hle := closedPointCount_two_le_card_admissible_add hf hdeg hgen hy
  have hpos : 0 < Nat.card (degTwoAdmissiblePlaces k F f) := by omega
  obtain ⟨⟨P, hP⟩⟩ := (Nat.card_pos_iff.mp hpos).1
  obtain ⟨hPdeg, hx, hα, hfα⟩ := hP
  have hy_int := y_mem_integers_of_ne_placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy
    (ne_placeInfty_of_degree_eq_two (odd_of_eq_two_mul_add_one hdeg) hgen hy hPdeg)
  have hfin : Module.finrank k P.ResidueField = 2 := by rw [← Place.degree_eq_finrank, hPdeg]
  obtain ⟨hβ, hPr, ht⟩ := admissible_place_standing_hypotheses hdeg hgen hy hPdeg hx hα
  exact ⟨P, hPdeg, hx, hy_int, hfin, hα, hβ, hfα, hPr, ht⟩

/-- Specialization of the Remark 3.7 sufficient criterion to a maximal odd-degree hyperelliptic
function field over `|k| = s ^ 2`: whenever `(2g + 3) s² + 2g s + 2g < s⁴`, an admissible
degree-two place satisfying all standing hypotheses exists. -/
theorem exists_admissible_degreeTwo_place_of_isMaximal [Finite k] (h2 : (2 : k) ≠ 0)
    {g : ℕ} {f : k[X]} (hf : Squarefree f) (hdeg : f.natDegree = 2 * g + 1)
    {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    {s : ℕ} (hs : Nat.card k = s ^ 2)
    (hmax : FunctionField.IsMaximal (isFunctionField_of_oddModel
      (odd_of_eq_two_mul_add_one hdeg) hgen hy))
    (hineq : (2 * (g : ℤ) + 3) * (s : ℤ) ^ 2 + 2 * (g : ℤ) * s + 2 * (g : ℤ) < (s : ℤ) ^ 4) :
    ∃ P : Place k F, P.degree = 2 ∧
      ∃ (hx : coordX k F ∈ P.integers) (hy_int : y ∈ P.integers),
        let α : P.ResidueField := IsLocalRing.residue P.integers ⟨coordX k F, hx⟩
        let β : P.ResidueField := IsLocalRing.residue P.integers ⟨y, hy_int⟩
        ∃ (hfin : Module.finrank k P.ResidueField = 2)
          (hα : α ∉ Set.range (algebraMap k P.ResidueField)),
          β ^ 2 = Polynomial.aeval α f ∧
            Polynomial.aeval α f ≠ 0 ∧
            P.restrict k (RatFunc k) =
              Place.adicOfIrreducible (irreducible_minpoly_quad hfin α) ∧
            1 ≤ P.ord (shiftedY hfin hα β y) := by
  have hodd := odd_of_eq_two_mul_add_one hdeg
  have hF := isFunctionField_of_oddModel hodd hgen hy
  have hex := isIntegrallyClosedIn_of_oddModel hodd hgen hy
  have h2B := two_mul_closedPointCount_two_of_isMaximal_int hF hex hs hmax
  rw [genus_eq_of_oddModel hdeg hgen hy h2 hf] at h2B
  have hcnt : Nat.card k + g < closedPointCount k F 2 := by
    have hZ : (Nat.card k : ℤ) + (g : ℤ) < (closedPointCount k F 2 : ℤ) := by
      rw [hs]; push_cast; linarith
    exact_mod_cast hZ
  exact exists_admissible_degreeTwo_place hf hdeg hgen hy hcnt

end OddModelAnalysis

end AdmissibleBounds

attribute [nolint defsWithUnderscore] degTwoPlacesOverDegOne degTwoPlacesOverRoot
  degTwoAdmissiblePlaces
end Papers.arxiv_2609_22557
