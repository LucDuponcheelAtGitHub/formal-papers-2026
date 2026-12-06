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

public import Papers.arxiv_2609_22557.CurveNormalization
public import Papers.arxiv_2609_22557.ProjectiveModelBridge
public import Papers.arxiv_2609_22557.SingularCurves
public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Basic
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Curve
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Proper
import TauCeti.AlgebraicGeometry.Curves.TwoChartModel.Regular
import TauCeti.FieldTheory.FunctionField.Consequences.GenusZero
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Projective Model of the Nodal Plane Cubic (Section 2.2, Example 2.5)

This module constructs the projective nodal plane cubic `C_q : (X² + Y²) Z + X Y² = 0 ⊂ ℙ²`
for Example 2.5 of Hilario, Salomão, and Martins (arXiv:2609.22557v3),
as the scheme-theoretic image of the birational parametrization `ℙ¹ → ℙ²`,
`t ↦ (t² + 1 : t(t² + 1) : -t²)`, together with its normalization isomorphism, branch
correspondence, and fiber injectivity away from the node `Q₀ = (0 : 0 : 1)`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial TauCeti TauCeti.AlgebraicGeometry

namespace Papers.arxiv_2609_22557

universe u

section PlaneCubicModel

variable (k : Type u) [Field k]

/-- The rational parametrization tuple `(X₀ : X₁ : X₂) = (t² + 1 : t (t² + 1) : -t²)` in
`RatFunc k` for the nodal plane cubic `(X₀² + X₁²) X₂ + X₀ X₁² = 0 ⊂ ℙ²`. -/
def planeCubicTuple : Fin 3 → RatFunc k :=
  ![RatFunc.X ^ 2 + 1, RatFunc.X * (RatFunc.X ^ 2 + 1), -(RatFunc.X ^ 2)]

theorem planeCubicTuple_def :
    planeCubicTuple k =
      ![RatFunc.X ^ 2 + 1, RatFunc.X * (RatFunc.X ^ 2 + 1), -(RatFunc.X ^ 2)] := by rfl

@[simp]
theorem planeCubicTuple_zero : planeCubicTuple k 0 = RatFunc.X ^ 2 + 1 := by
  rw [planeCubicTuple_def]; rfl

@[simp]
theorem planeCubicTuple_one : planeCubicTuple k 1 = RatFunc.X * (RatFunc.X ^ 2 + 1) := by
  rw [planeCubicTuple_def]; rfl

@[simp]
theorem planeCubicTuple_two : planeCubicTuple k 2 = -(RatFunc.X ^ 2) := by
  rw [planeCubicTuple_def]; rfl

/-- The homogeneous cubic equation `(X₀² + X₁²) X₂ + X₀ X₁² = 0` holds on `planeCubicTuple`. -/
theorem planeCubic_equation :
    (planeCubicTuple k 0 ^ 2 + planeCubicTuple k 1 ^ 2) * planeCubicTuple k 2 +
      planeCubicTuple k 0 * planeCubicTuple k 1 ^ 2 = 0 := by
  simp only [planeCubicTuple_zero, planeCubicTuple_one, planeCubicTuple_two]; ring

theorem planeCubicTuple_two_ne_zero : planeCubicTuple k 2 ≠ 0 := by
  rw [planeCubicTuple_two, neg_ne_zero]
  exact pow_ne_zero 2 (RatFunc.X_ne_zero (K := k))

theorem planeCubicTuple_zero_ne_zero : planeCubicTuple k 0 ≠ 0 := by
  rw [planeCubicTuple_zero]
  have hne : (Polynomial.X ^ 2 + 1 : k[X]) ≠ 0 := by
    intro h0; have := congrArg (fun p : k[X] ↦ p.eval 0) h0; simp at this
  have heq : (RatFunc.X ^ 2 + 1 : RatFunc k) =
      algebraMap k[X] (RatFunc k) (Polynomial.X ^ 2 + 1) := by simp [RatFunc.algebraMap_X]
  rw [heq]; exact RatFunc.algebraMap_ne_zero hne

theorem planeCubicTuple_one_ne_zero : planeCubicTuple k 1 ≠ 0 := by
  rw [planeCubicTuple_one]
  exact mul_ne_zero (RatFunc.X_ne_zero (K := k)) (planeCubicTuple_zero_ne_zero k)

private theorem adjoin_ratFunc_X_eq_top :
    IntermediateField.adjoin k ({(RatFunc.X : RatFunc k)} : Set (RatFunc k)) = ⊤ := by
  rw [eq_top_iff]; intro z _
  rw [← RatFunc.num_div_denom z]
  have hpoly : ∀ p : k[X], algebraMap k[X] (RatFunc k) p ∈
      IntermediateField.adjoin k ({(RatFunc.X : RatFunc k)} : Set (RatFunc k)) := fun p ↦ by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add]; exact add_mem hp hq
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C]
      exact mul_mem (IntermediateField.algebraMap_mem _ a)
        (pow_mem (IntermediateField.subset_adjoin k _ (Set.mem_singleton _)) n)
  exact div_mem (hpoly z.num) (hpoly z.denom)

/-- The smooth rational curve `ℙ¹_k = twoChartModel (RatFunc k)` normalizing `C_q`. -/
abbrev planeCubicSmooth : Scheme.{u} :=
  twoChartModel (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))

/-- The projective parametrization morphism `ℙ¹_k ⟶ ℙ²_k` sending
`t ↦ (t² + 1 : t(t² + 1) : -t²)`. -/
abbrev planeCubicMorphism : planeCubicSmooth k ⟶ projectiveSpace k 2 :=
  projMorphismOfTuple (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
    (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) 2

/-- The nodal plane cubic `C_q : (x² + y²) z + x y² = 0 ⊂ ℙ²_k` as the scheme-theoretic image of
`planeCubicMorphism k`. -/
abbrev planeCubicCurve : Scheme.{u} :=
  imageCurve (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
    (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) 2

/-- The normalization morphism `ℙ¹_k ⟶ C_q`. -/
abbrev toPlaneCubicCurve : planeCubicSmooth k ⟶ planeCubicCurve k :=
  toImageCurve (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
    (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) 2

/-- The closed immersion `C_q ↪ ℙ²_k`. -/
abbrev planeCubicCurveι : planeCubicCurve k ⟶ projectiveSpace k 2 :=
  imageCurveι (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
    (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) 2

/-- Birationality on the affine chart `{Z ≠ 0}`: `k(x, y) = k(t)` since `t = y / x`. -/
theorem planeCubic_birational_chart2 :
    IntermediateField.adjoin k
        (Set.range fun j : Fin 2 ↦
          planeCubicTuple k ((2 : Fin 3).succAbove j) / planeCubicTuple k 2) = ⊤ := by
  rw [eq_top_iff]; intro z _
  have hx_mem : (planeCubicTuple k 0 / planeCubicTuple k 2) ∈
      IntermediateField.adjoin k (Set.range fun j : Fin 2 ↦
        planeCubicTuple k ((2 : Fin 3).succAbove j) / planeCubicTuple k 2) :=
    IntermediateField.subset_adjoin k _ ⟨0, rfl⟩
  have hy_mem : (planeCubicTuple k 1 / planeCubicTuple k 2) ∈
      IntermediateField.adjoin k (Set.range fun j : Fin 2 ↦
        planeCubicTuple k ((2 : Fin 3).succAbove j) / planeCubicTuple k 2) :=
    IntermediateField.subset_adjoin k _ ⟨1, rfl⟩
  have hratio : (planeCubicTuple k 1 / planeCubicTuple k 2) /
      (planeCubicTuple k 0 / planeCubicTuple k 2) = RatFunc.X := by
    rw [div_div_div_cancel_right₀ (planeCubicTuple_two_ne_zero k), planeCubicTuple_one,
      planeCubicTuple_zero]
    exact mul_div_cancel_right₀ _ (planeCubicTuple_zero_ne_zero k)
  have hX_mem : (RatFunc.X : RatFunc k) ∈ IntermediateField.adjoin k (Set.range fun j : Fin 2 ↦
      planeCubicTuple k ((2 : Fin 3).succAbove j) / planeCubicTuple k 2) :=
    hratio ▸ div_mem hy_mem hx_mem
  exact (IntermediateField.adjoin_simple_le_iff.mpr hX_mem)
    (by rw [adjoin_ratFunc_X_eq_top]; trivial)

/-- Birationality on the affine chart `{X ≠ 0}`: `k(y/x, z/x) = k(t)` since `y/x = t`. -/
theorem planeCubic_birational_chart0 :
    IntermediateField.adjoin k
        (Set.range fun j : Fin 2 ↦
          planeCubicTuple k ((0 : Fin 3).succAbove j) / planeCubicTuple k 0) = ⊤ := by
  rw [eq_top_iff]; intro z _
  have h1_mem : (planeCubicTuple k 1 / planeCubicTuple k 0) ∈
      IntermediateField.adjoin k (Set.range fun j : Fin 2 ↦
        planeCubicTuple k ((0 : Fin 3).succAbove j) / planeCubicTuple k 0) :=
    IntermediateField.subset_adjoin k _ ⟨0, rfl⟩
  have hratio : planeCubicTuple k 1 / planeCubicTuple k 0 = RatFunc.X := by
    rw [planeCubicTuple_one, planeCubicTuple_zero]
    exact mul_div_cancel_right₀ _ (planeCubicTuple_zero_ne_zero k)
  exact (IntermediateField.adjoin_simple_le_iff.mpr (hratio ▸ h1_mem))
    (by rw [adjoin_ratFunc_X_eq_top]; trivial)

/-- Birationality on the affine chart `{Y ≠ 0}`: `k(x/y, z/y) = k(t)` since `x/y = t⁻¹`. -/
theorem planeCubic_birational_chart1 :
    IntermediateField.adjoin k
        (Set.range fun j : Fin 2 ↦
          planeCubicTuple k ((1 : Fin 3).succAbove j) / planeCubicTuple k 1) = ⊤ := by
  rw [eq_top_iff]; intro z _
  have h0_mem : (planeCubicTuple k 0 / planeCubicTuple k 1) ∈
      IntermediateField.adjoin k (Set.range fun j : Fin 2 ↦
        planeCubicTuple k ((1 : Fin 3).succAbove j) / planeCubicTuple k 1) :=
    IntermediateField.subset_adjoin k _ ⟨0, rfl⟩
  have hratio : (planeCubicTuple k 0 / planeCubicTuple k 1)⁻¹ = RatFunc.X := by
    rw [inv_div, planeCubicTuple_one, planeCubicTuple_zero]
    exact mul_div_cancel_right₀ _ (planeCubicTuple_zero_ne_zero k)
  exact (IntermediateField.adjoin_simple_le_iff.mpr (hratio ▸ inv_mem h0_mem))
    (by rw [adjoin_ratFunc_X_eq_top]; trivial)

/-- `C_q` is an integral proper curve over `k`. -/
instance instIsCurveOverPlaneCubicCurve : (planeCubicCurve k).IsCurveOver k :=
  isCurveOver_imageCurve (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
    (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) (planeCubicTuple_two_ne_zero k)
    (planeCubicTuple_two_ne_zero k) (planeCubic_birational_chart2 k)

/-- `C_q` is geometrically irreducible (`k` is integrally closed in `k(C_q)`). -/
theorem isIntegrallyClosedIn_planeCubicCurve :
    IsIntegrallyClosedIn k (planeCubicCurve k).functionField :=
  isIntegrallyClosedIn_imageCurve_functionField (IsFunctionField.ratFunc k)
    (RatFunc.X_ne_zero (K := k)) (RatFunc.transcendental_X (K := k)) (planeCubicTuple k)
    (planeCubicTuple_two_ne_zero k) (planeCubicTuple_two_ne_zero k)
    (planeCubic_birational_chart2 k) (isIntegrallyClosedIn_ratFunc (k := k))

/-- `ℙ¹_k ⟶ C_q` is canonically isomorphic to the normalization of `C_q`. -/
def planeCubicSmoothIsoNormalization :
    planeCubicSmooth k ≅ curveNormalization (planeCubicCurve k) :=
  (twoChartModelIsoNormalization (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
    (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) (planeCubicTuple_two_ne_zero k)
    (planeCubicTuple_two_ne_zero k) (planeCubic_birational_chart2 k)).trans
    (curveNormalizationIso (planeCubicCurve k)).symm

/-- The function-field isomorphism `k(C_q) ≃ₐ[k] k(t)`. -/
abbrev planeCubicFunctionFieldEquiv : (planeCubicCurve k).functionField ≃ₐ[k] RatFunc k :=
  imageCurveFunctionFieldEquiv (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
    (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) (planeCubicTuple_two_ne_zero k)
    (planeCubicTuple_two_ne_zero k) (planeCubic_birational_chart2 k)

/-- The geometric genus of `C_q` is `0`. -/
theorem geometricGenus_planeCubicCurve : geometricGenus k (planeCubicCurve k) = 0 := by
  let e := planeCubicFunctionFieldEquiv k
  rw [geometricGenus_def, genus_eq_of_ringEquiv (RingEquiv.refl k) e.symm.toRingEquiv
    (fun c ↦ e.symm.commutes c), genus_ratFunc]

end PlaneCubicModel

section PlaneCubicGeometry

variable {k : Type u} [Field k]

theorem poly_X_sq_add_one_ne_zero : (Polynomial.X ^ 2 + 1 : k[X]) ≠ 0 := by
  intro h0; have := congrArg (fun p : k[X] ↦ p.eval 0) h0; simp at this

theorem poly_X_sq_add_one_natDegree :
    (Polynomial.X ^ 2 + 1 : k[X]).natDegree = 2 := by compute_degree!

private theorem algebraMap_X_sq_add_one :
    algebraMap k[X] (RatFunc k) (Polynomial.X ^ 2 + 1) = (RatFunc.X ^ 2 + 1 : RatFunc k) := by
  simp [RatFunc.algebraMap_X]

theorem ord_infty_X_sq_add_one :
    (Place.infty k).ord (RatFunc.X ^ 2 + 1 : RatFunc k) = -2 := by
  rw [← algebraMap_X_sq_add_one, Place.ord_infty, RatFunc.intDegree_polynomial,
    poly_X_sq_add_one_natDegree]; rfl

private theorem ord_infty_X_mul_X_sq_add_one :
    (Place.infty k).ord (RatFunc.X * (RatFunc.X ^ 2 + 1) : RatFunc k) = -3 := by
  rw [(Place.infty k).ord_mul (RatFunc.X_ne_zero (K := k))
      (by simpa [planeCubicTuple_zero] using planeCubicTuple_zero_ne_zero k),
    Place.ord_infty, RatFunc.intDegree_X, ord_infty_X_sq_add_one]; norm_num

private theorem ord_infty_neg_X_sq :
    (Place.infty k).ord (-(RatFunc.X ^ 2) : RatFunc k) = -2 := by
  rw [Place.ord_neg, Place.ord_pow, Place.ord_infty, RatFunc.intDegree_X]; norm_num

private theorem ord_X_nonneg_of_ne_infty {P : Place k (RatFunc k)} (hinf : P ≠ Place.infty k) :
    0 ≤ P.ord (RatFunc.X : RatFunc k) := by
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
  · exact (hinf rfl).elim
  · rw [← RatFunc.algebraMap_X, Place.ord_adicOfIrreducible_algebraMap hq]
    exact Nat.cast_nonneg _

theorem ord_X_sq_add_one_nonneg {P : Place k (RatFunc k)} (hinf : P ≠ Place.infty k) :
    0 ≤ P.ord (RatFunc.X ^ 2 + 1) := by
  have hX : (RatFunc.X : RatFunc k) ∈ P.integers :=
    P.mem_integers_iff_ord_nonneg.mpr (ord_X_nonneg_of_ne_infty hinf)
  exact P.mem_integers_iff_ord_nonneg.mp (add_mem (pow_mem hX 2) P.integers.one_mem)

theorem ord_X_eq_zero_of_ord_X_sq_add_one_pos {P : Place k (RatFunc k)}
    (hpos : 0 < P.ord (RatFunc.X ^ 2 + 1)) : P.ord (RatFunc.X : RatFunc k) = 0 := by
  have hinf : P ≠ Place.infty k := fun h ↦ by rw [h, ord_infty_X_sq_add_one] at hpos; omega
  have hnn := ord_X_nonneg_of_ne_infty hinf
  by_contra hne0
  have hsq : 0 < P.ord (RatFunc.X ^ 2 : RatFunc k) := by rw [Place.ord_pow]; omega
  have hmin := P.min_ord_le_ord_add (f := RatFunc.X ^ 2 + 1) (g := -(RatFunc.X ^ 2))
    (by rw [show RatFunc.X ^ 2 + 1 + -(RatFunc.X ^ 2) = (1 : RatFunc k) by ring]; exact one_ne_zero)
  rw [Place.ord_neg, show RatFunc.X ^ 2 + 1 + -(RatFunc.X ^ 2) = (1 : RatFunc k) by ring,
    Place.ord_one] at hmin
  omega

theorem ord_adicOfIrreducible_pos_iff_dvd {q p : k[X]} (hq : Irreducible q) (hp : p ≠ 0) :
    0 < (Place.adicOfIrreducible hq).ord (algebraMap k[X] (RatFunc k) p) ↔ q ∣ p := by
  rw [Place.ord_adicOfIrreducible_algebraMap hq]
  have hfin : FiniteMultiplicity q p := .of_not_isUnit hq.not_isUnit hp
  rw [← pow_one q, hfin.pow_dvd_iff_le_multiplicity, pow_one]; omega

theorem associated_of_irreducible_dvd {q r : k[X]} (hq : Irreducible q)
    (hr : Irreducible r) (hdvd : q ∣ r) : Associated q r := by
  obtain ⟨u, hu⟩ := hdvd
  rcases hr.isUnit_or_isUnit hu with hqu | huu
  · exact (hq.not_isUnit hqu).elim
  · exact ⟨huu.unit, hu.symm⟩

theorem X_sq_add_one_eq_mul_of_sq {r : k} (hr : -1 = r * r) :
    (Polynomial.X ^ 2 + 1 : k[X]) =
      (Polynomial.X - Polynomial.C r) * (Polynomial.X + Polynomial.C r) := by
  have h1 : (Polynomial.C r : k[X]) * Polynomial.C r = -1 := by
    rw [← map_mul, ← hr, map_neg, map_one]
  linear_combination h1

private theorem isCoprime_X_sub_add_of_sq (h2 : (2 : k) ≠ 0) {r : k} (hr : -1 = r * r) :
    IsCoprime (Polynomial.X - Polynomial.C r : k[X]) (Polynomial.X + Polynomial.C r) := by
  have hr0 : r ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hr; exact neg_ne_zero.mpr one_ne_zero hr
  have h2r0 : (2 : k) * r ≠ 0 := mul_ne_zero h2 hr0
  refine ⟨-Polynomial.C (2 * r)⁻¹, Polynomial.C (2 * r)⁻¹, ?_⟩
  have hcalc : (-Polynomial.C (2 * r)⁻¹) * (Polynomial.X - Polynomial.C r) +
      Polynomial.C (2 * r)⁻¹ * (Polynomial.X + Polynomial.C r) =
      Polynomial.C ((2 * r)⁻¹ * (2 * r)) := by
    rw [map_mul, map_mul, map_ofNat]; ring
  rw [hcalc, inv_mul_cancel₀ h2r0, map_one]

/-- `X² + 1` is irreducible over `k` iff `-1` is not a square in `k`. -/
theorem irreducible_X_sq_add_one_iff :
    Irreducible (Polynomial.X ^ 2 + 1 : k[X]) ↔ ¬ IsSquare (-1 : k) := by
  have hdeg2 := poly_X_sq_add_one_natDegree (k := k)
  rw [Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)]
  constructor
  · rintro h ⟨r, hr⟩
    have hmem : r ∈ (Polynomial.X ^ 2 + 1 : k[X]).roots :=
      (Polynomial.mem_roots poly_X_sq_add_one_ne_zero).mpr
        (by simp [Polynomial.IsRoot, sq, ← hr])
    rw [h] at hmem; simp at hmem
  · intro hns; rw [Multiset.eq_zero_iff_forall_notMem]; intro r hr
    have hroot : r ^ 2 + 1 = 0 := by
      simpa [Polynomial.IsRoot] using Polynomial.isRoot_of_mem_roots hr
    exact hns ⟨r, by linear_combination -hroot⟩

/-- If `q ∣ p` for every irreducible factor `q` of `X² + 1` (and `2 ≠ 0`), then `X² + 1 ∣ p`. -/
theorem X_sq_add_one_dvd_of_forall_irred (h2 : (2 : k) ≠ 0) {p : k[X]}
    (hfactor : ∀ q : k[X], Irreducible q → q ∣ (Polynomial.X ^ 2 + 1 : k[X]) → q ∣ p) :
    (Polynomial.X ^ 2 + 1 : k[X]) ∣ p := by
  by_cases hirr : Irreducible (Polynomial.X ^ 2 + 1 : k[X])
  · exact hfactor _ hirr dvd_rfl
  · obtain ⟨r, hr⟩ : IsSquare (-1 : k) := not_not.mp (irreducible_X_sq_add_one_iff.not.mp hirr)
    have hfac := X_sq_add_one_eq_mul_of_sq hr
    have hirr2 : Irreducible (Polynomial.X + Polynomial.C r : k[X]) := by
      simpa [sub_neg_eq_add] using Polynomial.irreducible_X_sub_C (-r)
    rw [hfac]
    exact (isCoprime_X_sub_add_of_sq h2 hr).mul_dvd
      (hfactor _ (Polynomial.irreducible_X_sub_C r) (hfac ▸ dvd_mul_right _ _))
      (hfactor _ hirr2 (hfac ▸ dvd_mul_left _ _))

/-- Existence of a place of `k(t)` at which `t² + 1` vanishes. -/
theorem exists_place_ord_X_sq_add_one_pos :
    ∃ P : Place k (RatFunc k), 0 < P.ord (RatFunc.X ^ 2 + 1) := by
  have hnu : ¬ IsUnit (Polynomial.X ^ 2 + 1 : k[X]) := fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    have := poly_X_sq_add_one_natDegree (k := k); omega
  obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnu poly_X_sq_add_one_ne_zero
  exact ⟨Place.adicOfIrreducible hq_irr, by
    rw [← algebraMap_X_sq_add_one]
    exact (ord_adicOfIrreducible_pos_iff_dvd hq_irr poly_X_sq_add_one_ne_zero).mpr hq_dvd⟩

theorem ord_add_pos_or_zero {P : Place k (RatFunc k)} {u v : RatFunc k}
    (hu : u = 0 ∨ 0 < P.ord u) (hv : v = 0 ∨ 0 < P.ord v) :
    u + v = 0 ∨ 0 < P.ord (u + v) := by
  by_cases huv : u + v = 0
  · exact Or.inl huv
  · right; rcases hu with rfl | hu
    · rcases hv with rfl | hv; · exact absurd (add_zero 0) huv
      · rwa [zero_add]
    · rcases hv with rfl | hv; · rwa [add_zero]
      · exact lt_of_lt_of_le (lt_min hu hv) (P.min_ord_le_ord_add huv)

theorem ord_mul_pos_or_zero {P : Place k (RatFunc k)} {u v : RatFunc k}
    (hu : u = 0 ∨ 0 < P.ord u) (hv : v = 0 ∨ 0 ≤ P.ord v) :
    u * v = 0 ∨ 0 < P.ord (u * v) := by
  by_cases huv : u * v = 0
  · exact Or.inl huv
  · right; rw [P.ord_mul (left_ne_zero_of_mul huv) (right_ne_zero_of_mul huv)]
    rcases hu with rfl | hu; · exact absurd (zero_mul _) huv
    rcases hv with rfl | hv; · exact absurd (mul_zero _) huv
    omega

/-- The codimension-one point of `C_q` corresponding to a place `P` of `k(t)`. -/
def planeCubicPointOfPlace (P : Place k (RatFunc k)) : CodimensionOnePoint (planeCubicCurve k) :=
  let p := (twoChartModel.equivPlace (hF := IsFunctionField.ratFunc k)
    (hx := RatFunc.X_ne_zero (K := k)) (RatFunc.transcendental_X (K := k))).symm P
  have hcoh : Order.coheight (toPlaneCubicCurve k (p : planeCubicSmooth k)) = 1 := by
    have : (planeCubicSmooth k).IsCurveOver k :=
      twoChartModel.isCurveOver (RatFunc.transcendental_X (K := k))
    let iso := planeCubicSmoothIsoNormalization k
    have hcomp : iso.hom ≫ curveNormalizationHom (planeCubicCurve k) = toPlaneCubicCurve k := by
      dsimp only [iso, planeCubicSmoothIsoNormalization, Iso.trans_hom, Iso.symm_hom]
      rw [Category.assoc]
      have hinv : (curveNormalizationIso (planeCubicCurve k)).inv ≫
          curveNormalizationHom (planeCubicCurve k) =
          ((planeCubicCurve k).fromSpecStalk
            (genericPoint (planeCubicCurve k))).fromNormalization := by
        rw [← curveNormalizationIso_hom_fromNormalization, Iso.inv_hom_id_assoc]
      rw [hinv]
      exact twoChartModelIsoNormalization_hom_fromNormalization _ _ _ _ _ _ _
    rw [← hcomp, Scheme.Hom.comp_apply]
    refine coheight_curveNormalizationHom_eq_one (k := k) (X := planeCubicCurve k) _ ?_
    have hne : iso.hom (p : planeCubicSmooth k) ≠
        genericPoint (curveNormalization (planeCubicCurve k)) := by
      intro hgen
      have hgen_p : (p : planeCubicSmooth k) = genericPoint (planeCubicSmooth k) := by
        have h1 := congrArg iso.inv hgen
        have h2 : iso.inv (iso.hom (p : planeCubicSmooth k)) = (p : planeCubicSmooth k) := by
          change (iso.hom ≫ iso.inv) (p : planeCubicSmooth k) = _; rw [iso.hom_inv_id]; rfl
        rw [h2] at h1; rw [h1]
        exact Scheme.Hom.genericPoint_eq_of_isDominant iso.inv
      exact (Scheme.coheight_eq_one_iff_ne_genericPoint
        (Scheme.IsCurveOver.topologicalKrullDim_eq_one (X := planeCubicSmooth k) k).le).mp p.2
        hgen_p
    exact (Scheme.coheight_eq_one_iff_ne_genericPoint
      (Scheme.IsCurveOver.topologicalKrullDim_eq_one
        (X := curveNormalization (planeCubicCurve k)) k).le).mpr hne
  ⟨toPlaneCubicCurve k (p : planeCubicSmooth k), hcoh⟩

/-- Underlying point of `planeCubicPointOfPlace P` on `planeCubicCurve k`. -/
@[simp]
theorem coe_planeCubicPointOfPlace (P : Place k (RatFunc k)) :
    (planeCubicPointOfPlace P : planeCubicCurve k) =
      toPlaneCubicCurve k
        (((twoChartModel.equivPlace (hF := IsFunctionField.ratFunc k)
          (hx := RatFunc.X_ne_zero (K := k)) (RatFunc.transcendental_X (K := k))).symm P :
          CodimensionOnePoint (planeCubicSmooth k)) : planeCubicSmooth k) := by rfl

/-- Characterization of branches of `planeCubicPointOfPlace P` via
`planeCubicFunctionFieldEquiv`. -/
theorem branches_planeCubicPointOfPlace_iff (Q : CodimensionOnePoint (planeCubicCurve k))
    (P : Place k (RatFunc k)) :
    Place.map (planeCubicFunctionFieldEquiv k).symm P ∈ branches k (planeCubicCurve k) Q ↔
      planeCubicPointOfPlace P = Q := by
  have : (planeCubicSmooth k).IsCurveOver k :=
    twoChartModel.isCurveOver (RatFunc.transcendental_X (K := k))
  have : IsNoetherian (planeCubicSmooth k) := twoChartModel.isNoetherian
  have : AlgebraicGeometry.IsRegular (planeCubicSmooth k) :=
    ⟨twoChartModel.isRegularLocalRing_stalk⟩
  have : IsFinite (toPlaneCubicCurve k) :=
    isFinite_toImageCurve (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
      (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) (planeCubicTuple_two_ne_zero k)
      (planeCubicTuple_two_ne_zero k) (planeCubic_birational_chart2 k)
  have : IsDominant (toPlaneCubicCurve k) := instIsDominantToImageCurve _ _ _ _ _
  have : (toPlaneCubicCurve k).IsOver (Spec (.of k)) := instIsOverToImageCurve _ _ _ _ _
  let e_rat := twoChartModel.functionFieldEquiv (hF := IsFunctionField.ratFunc k)
    (hx := RatFunc.X_ne_zero (K := k)) (RatFunc.transcendental_X (K := k))
  have hfun : (planeCubicFunctionFieldEquiv k : (planeCubicCurve k).functionField → RatFunc k) =
      e_rat ∘ (toPlaneCubicCurve k).functionFieldMap := by
    ext z
    exact (imageCurveFunctionFieldEquiv_apply _ _ _ _ _ _ _ z).trans
      (by rw [imageCurveFunctionFieldHom_apply, Scheme.Hom.functionFieldAlgHom_apply]; rfl)
  have hbij : Function.Bijective (toPlaneCubicCurve k).functionFieldMap :=
    ((Equiv.bijective e_rat.toEquiv).of_comp_iff' _).mp
      (hfun ▸ (planeCubicFunctionFieldEquiv k).bijective)
  let p := (twoChartModel.equivPlace (hF := IsFunctionField.ratFunc k)
    (hx := RatFunc.X_ne_zero (K := k)) (RatFunc.transcendental_X (K := k))).symm P
  let e_f := AlgEquiv.ofBijective ((toPlaneCubicCurve k).functionFieldAlgHom k)
    (bijective_functionFieldAlgHom (toPlaneCubicCurve k) hbij)
  let hfib := branchesEquivFiberOfRegularFiniteBirational (k := k) (toPlaneCubicCurve k) hbij Q
  have hplace_toPlace : ∀ q : CodimensionOnePoint (planeCubicSmooth k),
      have : IsRegularLocalRing ((planeCubicSmooth k).presheaf.stalk (q : planeCubicSmooth k)) :=
        (inferInstance : IsRegular (planeCubicSmooth k)).isRegularLocalRing_stalk (q : _)
      have : IsDiscreteValuationRing ((planeCubicSmooth k).presheaf.stalk (q : _)) :=
        CodimensionOnePoint.isDiscreteValuationRing_stalk q
      Place.map e_f.symm ((planeCubicSmooth k).toPlace (k := k) (q : planeCubicSmooth k)) =
        Place.map (planeCubicFunctionFieldEquiv k).symm
          (twoChartModel.equivPlace (hF := IsFunctionField.ratFunc k)
            (hx := RatFunc.X_ne_zero (K := k)) (RatFunc.transcendental_X (K := k)) q) := by
    intro q _ _
    apply Place.integers_injective; ext z
    rw [Place.mem_integers_map_iff, Place.mem_integers_map_iff,
      show e_f.symm.symm = e_f from rfl,
      show (planeCubicFunctionFieldEquiv k).symm.symm = planeCubicFunctionFieldEquiv k from rfl,
      Scheme.mem_toPlace_integers_iff_exists_stalk,
      twoChartModel.mem_integers_equivPlace_iff (RatFunc.transcendental_X (K := k)) q]
    have hcomp : planeCubicFunctionFieldEquiv k z = e_rat (e_f z) :=
      (congrFun hfun z).trans (congrArg e_rat (Scheme.Hom.functionFieldAlgHom_apply k _ z).symm)
    rw [hcomp]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, congrArg e_rat ha⟩, fun ⟨a, ha⟩ ↦ ⟨a, e_rat.injective ha⟩⟩
  have hmap_inj : Function.Injective (Place.map (planeCubicFunctionFieldEquiv k).symm) := by
    intro R₁ R₂ hR
    apply Place.integers_injective; ext w
    have h1 := congrArg (fun R : Place k (planeCubicCurve k).functionField ↦
      (planeCubicFunctionFieldEquiv k).symm w ∈ R.integers) hR
    simpa [Place.mem_integers_map_iff] using h1
  constructor
  · intro hbr
    let x := hfib.symm ⟨Place.map (planeCubicFunctionFieldEquiv k).symm P, hbr⟩
    have hmem : toPlaneCubicCurve k (x.1 : planeCubicSmooth k) = (Q : planeCubicCurve k) := x.2
    have hEq : (hfib x : Place k (planeCubicCurve k).functionField) =
        Place.map e_f.symm ((planeCubicSmooth k).toPlace (k := k) (x.1 : planeCubicSmooth k)) :=
      branchesEquivFiberOfRegularFiniteBirational_apply (k := k) (toPlaneCubicCurve k) hbij Q x
    have happly : (hfib x : Place k (planeCubicCurve k).functionField) =
        Place.map (planeCubicFunctionFieldEquiv k).symm P :=
      congrArg Subtype.val (hfib.apply_symm_apply _)
    have hP_eq : P = twoChartModel.equivPlace (hF := IsFunctionField.ratFunc k)
        (hx := RatFunc.X_ne_zero (K := k)) (RatFunc.transcendental_X (K := k)) x.1 :=
      hmap_inj (happly.symm.trans (hEq.trans (hplace_toPlace x.1)))
    have hpeq : x.1 = p := by
      apply (twoChartModel.equivPlace (hF := IsFunctionField.ratFunc k)
        (hx := RatFunc.X_ne_zero (K := k)) (RatFunc.transcendental_X (K := k))).injective
      rw [Equiv.apply_symm_apply]; exact hP_eq.symm
    exact Subtype.ext
      (by change toPlaneCubicCurve k (p : planeCubicSmooth k) = _; rw [← hpeq]; exact hmem)
  · intro hPQ
    have hmem : toPlaneCubicCurve k (p : planeCubicSmooth k) = (Q : planeCubicCurve k) :=
      congrArg Subtype.val hPQ
    have hbr := (hfib ⟨p, hmem⟩).2
    have hEq : (hfib ⟨p, hmem⟩ : Place k (planeCubicCurve k).functionField) =
        Place.map e_f.symm ((planeCubicSmooth k).toPlace (k := k) (p : planeCubicSmooth k)) :=
      branchesEquivFiberOfRegularFiniteBirational_apply (k := k) (toPlaneCubicCurve k)
        hbij Q ⟨p, hmem⟩
    have hsame : (hfib ⟨p, hmem⟩).1 = Place.map (planeCubicFunctionFieldEquiv k).symm P :=
      hEq.trans ((hplace_toPlace p).trans (by rw [Equiv.apply_symm_apply]))
    exact hsame ▸ hbr

theorem mem_localSubring_planeCubic_iff (Q : CodimensionOnePoint (planeCubicCurve k))
    (z : (planeCubicCurve k).functionField) :
    z ∈ localSubring k (planeCubicCurve k) Q ↔
      planeCubicFunctionFieldEquiv k z ∈
        stalkSubalgebra (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
          (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) 2 (Q : planeCubicCurve k) := by
  rw [mem_localSubring_iff, mem_stalkSubalgebra_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a, (imageCurveFunctionFieldEquiv_apply _ _ _ _ _ _ _ _).symm⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, (planeCubicFunctionFieldEquiv k).injective ?_⟩
    exact (imageCurveFunctionFieldEquiv_apply _ _ _ _ _ _ _ _).trans ha

theorem mem_chartOpen_of_reg {P : Place k (RatFunc k)} {i : Fin 3}
    (hsi : planeCubicTuple k i ≠ 0)
    (hreg : ∀ j : Fin 3, planeCubicTuple k j / planeCubicTuple k i ∈ P.integers) :
    (planeCubicPointOfPlace P : planeCubicCurve k) ∈
      chartOpenOnImageCurve (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
        (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) 2 i := by
  rw [chartOpenOnImageCurve_def]
  change planeCubicCurveι k (toPlaneCubicCurve k _) ∈ projectiveSpaceBasicOpen k 2 i
  rw [← Scheme.Hom.comp_apply, toImageCurve_comp_imageCurveι]
  exact projMorphismOfTuple_mem_basicOpen _ _ _ _ (planeCubicTuple_two_ne_zero k) hsi P hreg

private theorem reg_chart2_of_ord_pos {P : Place k (RatFunc k)}
    (hpos : 0 < P.ord (RatFunc.X ^ 2 + 1)) :
    ∀ j : Fin 3, planeCubicTuple k j / planeCubicTuple k 2 ∈ P.integers := by
  have hX := ord_X_eq_zero_of_ord_X_sq_add_one_pos hpos
  have h2ord : P.ord (planeCubicTuple k 2) = 0 := by
    rw [planeCubicTuple_two, Place.ord_neg, Place.ord_pow, hX]; norm_num
  intro j; rw [div_mem_integers_iff_ord_le P (planeCubicTuple_two_ne_zero k)]
  intro _; fin_cases j
  · change P.ord (planeCubicTuple k 2) ≤ P.ord (planeCubicTuple k 0)
    rw [h2ord, planeCubicTuple_zero]; omega
  · change P.ord (planeCubicTuple k 2) ≤ P.ord (planeCubicTuple k 1)
    rw [h2ord, planeCubicTuple_one, P.ord_mul (RatFunc.X_ne_zero (K := k))
      (by simpa [planeCubicTuple_zero] using planeCubicTuple_zero_ne_zero k), hX, zero_add]
    omega
  · exact le_rfl

theorem reg_chart1_infty :
    ∀ j : Fin 3, planeCubicTuple k j / planeCubicTuple k 1 ∈ (Place.infty k).integers := by
  intro j; rw [div_mem_integers_iff_ord_le (Place.infty k) (planeCubicTuple_one_ne_zero k)]
  intro _; fin_cases j
  · change (Place.infty k).ord (planeCubicTuple k 1) ≤ (Place.infty k).ord (planeCubicTuple k 0)
    rw [planeCubicTuple_zero, planeCubicTuple_one, ord_infty_X_mul_X_sq_add_one,
      ord_infty_X_sq_add_one]; norm_num
  · exact le_rfl
  · change (Place.infty k).ord (planeCubicTuple k 1) ≤ (Place.infty k).ord (planeCubicTuple k 2)
    rw [planeCubicTuple_one, planeCubicTuple_two, ord_infty_X_mul_X_sq_add_one,
      ord_infty_neg_X_sq]; norm_num

theorem reg_chart0_of_ord_zero {P : Place k (RatFunc k)} (hinf : P ≠ Place.infty k)
    (hord0 : P.ord (RatFunc.X ^ 2 + 1) = 0) :
    ∀ j : Fin 3, planeCubicTuple k j / planeCubicTuple k 0 ∈ P.integers := by
  have hXnn := ord_X_nonneg_of_ne_infty hinf
  intro j; rw [div_mem_integers_iff_ord_le P (planeCubicTuple_zero_ne_zero k)]
  intro _; fin_cases j
  · exact le_rfl
  · change P.ord (planeCubicTuple k 0) ≤ P.ord (planeCubicTuple k 1)
    rw [planeCubicTuple_zero, planeCubicTuple_one, P.ord_mul (RatFunc.X_ne_zero (K := k))
      (by simpa [planeCubicTuple_zero] using planeCubicTuple_zero_ne_zero k), hord0, add_zero]
    exact hXnn
  · change P.ord (planeCubicTuple k 0) ≤ P.ord (planeCubicTuple k 2)
    rw [planeCubicTuple_zero, planeCubicTuple_two, hord0, Place.ord_neg, Place.ord_pow]; omega

/-- Every place `P` with `0 < P.ord (t² + 1)` maps to the same point `Q₀ = (0 : 0 : 1)`. -/
private theorem planeCubicPointOfPlace_eq_of_ord_X_sq_add_one_pos
    {P₁ P₂ : Place k (RatFunc k)} (h1 : 0 < P₁.ord (RatFunc.X ^ 2 + 1))
    (h2 : 0 < P₂.ord (RatFunc.X ^ 2 + 1)) :
    planeCubicPointOfPlace P₁ = planeCubicPointOfPlace P₂ := by
  have hres0 (P : Place k (RatFunc k)) (hpos : 0 < P.ord (RatFunc.X ^ 2 + 1)) (j : Fin 2) :
      IsLocalRing.residue P.integers
        ⟨planeCubicTuple k ((2 : Fin 3).succAbove j) / planeCubicTuple k 2,
          reg_chart2_of_ord_pos hpos ((2 : Fin 3).succAbove j)⟩ = 0 := by
    have hX := ord_X_eq_zero_of_ord_X_sq_add_one_pos hpos
    have h2ord : P.ord (planeCubicTuple k 2) = 0 := by
      rw [planeCubicTuple_two, Place.ord_neg, Place.ord_pow, hX]; norm_num
    fin_cases j
    · refine (P.residue_eq_zero_iff_ord_pos (f := ⟨planeCubicTuple k 0 / planeCubicTuple k 2,
        reg_chart2_of_ord_pos hpos 0⟩)
        (div_ne_zero (planeCubicTuple_zero_ne_zero k) (planeCubicTuple_two_ne_zero k))).mpr ?_
      change 0 < P.ord (planeCubicTuple k 0 / planeCubicTuple k 2)
      rw [P.ord_div (planeCubicTuple_zero_ne_zero k) (planeCubicTuple_two_ne_zero k), h2ord,
        sub_zero, planeCubicTuple_zero]; exact hpos
    · refine (P.residue_eq_zero_iff_ord_pos (f := ⟨planeCubicTuple k 1 / planeCubicTuple k 2,
        reg_chart2_of_ord_pos hpos 1⟩)
        (div_ne_zero (planeCubicTuple_one_ne_zero k) (planeCubicTuple_two_ne_zero k))).mpr ?_
      change 0 < P.ord (planeCubicTuple k 1 / planeCubicTuple k 2)
      rw [P.ord_div (planeCubicTuple_one_ne_zero k) (planeCubicTuple_two_ne_zero k), h2ord,
        sub_zero, planeCubicTuple_one, P.ord_mul (RatFunc.X_ne_zero (K := k))
          (by simpa [planeCubicTuple_zero] using planeCubicTuple_zero_ne_zero k), hX, zero_add]
      exact hpos
  apply Subtype.ext
  change toImageCurve _ _ _ _ _ _ = toImageCurve _ _ _ _ _ _
  rw [toImageCurve_eq_iff_projMorphismOfTuple_eq]
  refine (projMorphismOfTuple_eq_iff_residue_eq (IsFunctionField.ratFunc k)
    (RatFunc.X_ne_zero (K := k)) (RatFunc.transcendental_X (K := k)) (planeCubicTuple k)
    (planeCubicTuple_two_ne_zero k) (planeCubicTuple_two_ne_zero k) P₁ P₂
    (reg_chart2_of_ord_pos h1) (reg_chart2_of_ord_pos h2) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun j ↦ by simpa using hres0 P₁ h1 j) (fun j ↦ by simpa using hres0 P₂ h2 j)).mpr
    (fun _ ↦ rfl)

end PlaneCubicGeometry

/-- The node `Q₀ = (0 : 0 : 1)` on the plane cubic `C_q`. -/
def planeCubicNode (k : Type u) [Field k] : CodimensionOnePoint (planeCubicCurve k) :=
  planeCubicPointOfPlace (exists_place_ord_X_sq_add_one_pos (k := k)).choose

/-- Unfolding lemma for `planeCubicNode k`. -/
theorem planeCubicNode_def (k : Type u) [Field k] :
    planeCubicNode k =
      planeCubicPointOfPlace (exists_place_ord_X_sq_add_one_pos (k := k)).choose := by rfl

section PlaneCubicGeometry

variable {k : Type u} [Field k]

/-- Every place `P` with `0 < P.ord (t² + 1)` maps to `planeCubicNode k`. -/
theorem planeCubicPointOfPlace_eq_node_of_ord_pos {P : Place k (RatFunc k)}
    (hpos : 0 < P.ord (RatFunc.X ^ 2 + 1)) :
    planeCubicPointOfPlace P = planeCubicNode k :=
  planeCubicPointOfPlace_eq_of_ord_X_sq_add_one_pos hpos
    (exists_place_ord_X_sq_add_one_pos (k := k)).choose_spec

theorem planeCubicNode_mem_chart2 :
    (planeCubicNode k : planeCubicCurve k) ∈
      chartOpenOnImageCurve (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
        (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) 2 2 :=
  mem_chartOpen_of_reg (planeCubicTuple_two_ne_zero k)
    (reg_chart2_of_ord_pos (exists_place_ord_X_sq_add_one_pos (k := k)).choose_spec)

/-- The place `P` is a branch over `Q₀` if and only if `0 < P.ord (t² + 1)`. -/
theorem planeCubicPointOfPlace_eq_node_iff (P : Place k (RatFunc k)) :
    planeCubicPointOfPlace P = planeCubicNode k ↔ 0 < P.ord (RatFunc.X ^ 2 + 1) := by
  refine ⟨fun hEq ↦ ?_, planeCubicPointOfPlace_eq_node_of_ord_pos⟩
  by_contra hnot
  set P₀ := (exists_place_ord_X_sq_add_one_pos (k := k)).choose
  have hP0 : 0 < P₀.ord (RatFunc.X ^ 2 + 1) :=
    (exists_place_ord_X_sq_add_one_pos (k := k)).choose_spec
  have hP₀_reg2 := reg_chart2_of_ord_pos hP0
  have hP_chart2 : (planeCubicPointOfPlace P : planeCubicCurve k) ∈
      chartOpenOnImageCurve (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
        (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) 2 2 :=
    hEq ▸ planeCubicNode_mem_chart2 (k := k)
  have hP_sub : ∀ z ∈ chartSubalgebra (k := k) (planeCubicTuple k) 2, z ∈ P.integers :=
    fun z hz ↦ chartSubalgebra_le_integers_of_mem_chartOpen (IsFunctionField.ratFunc k)
      (RatFunc.X_ne_zero (K := k)) (RatFunc.transcendental_X (K := k)) (planeCubicTuple k)
      (planeCubicTuple_two_ne_zero k) (planeCubicTuple_two_ne_zero k) hP_chart2 rfl hz
  have hP_reg2 : ∀ j : Fin 3, planeCubicTuple k j / planeCubicTuple k 2 ∈ P.integers := by
    intro j; fin_cases j
    · exact hP_sub _ (div_mem_chartSubalgebra (planeCubicTuple k) 2 0)
    · exact hP_sub _ (div_mem_chartSubalgebra (planeCubicTuple k) 2 1)
    · change planeCubicTuple k 2 / planeCubicTuple k 2 ∈ P.integers
      rw [div_self (planeCubicTuple_two_ne_zero k)]; exact P.integers.one_mem
  have hproj : projMorphismOfTuple (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
      (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) 2 _ =
      projMorphismOfTuple (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
      (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) 2 _ :=
    (toImageCurve_eq_iff_projMorphismOfTuple_eq _ _ _ _ _).mp (congrArg Subtype.val hEq)
  have hker := (projMorphismOfTuple_eq_iff_ker_eq (IsFunctionField.ratFunc k)
    (RatFunc.X_ne_zero (K := k)) (RatFunc.transcendental_X (K := k)) (planeCubicTuple k)
    (planeCubicTuple_two_ne_zero k) (planeCubicTuple_two_ne_zero k) P P₀ hP_reg2 hP₀_reg2).mp hproj
  have hX0_ker : MvPolynomial.X (0 : Fin 2) ∈ RingHom.ker ((IsLocalRing.residue P₀.integers).comp
      (placeChartEvalAlgHom (planeCubicTuple k) P₀ 2 hP₀_reg2).toRingHom) := by
    rw [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      placeChartEvalAlgHom_X]
    have hX0 := ord_X_eq_zero_of_ord_X_sq_add_one_pos hP0
    have h20 : P₀.ord (planeCubicTuple k 2) = 0 := by
      rw [planeCubicTuple_two, Place.ord_neg, Place.ord_pow, hX0]; norm_num
    refine (P₀.residue_eq_zero_iff_ord_pos (f := ⟨planeCubicTuple k 0 / planeCubicTuple k 2,
      hP₀_reg2 0⟩)
      (div_ne_zero (planeCubicTuple_zero_ne_zero k) (planeCubicTuple_two_ne_zero k))).mpr ?_
    change 0 < P₀.ord (planeCubicTuple k 0 / planeCubicTuple k 2)
    rw [P₀.ord_div (planeCubicTuple_zero_ne_zero k) (planeCubicTuple_two_ne_zero k), h20, sub_zero,
      planeCubicTuple_zero]; exact hP0
  rw [← hker, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    placeChartEvalAlgHom_X] at hX0_ker
  have hpos_div : 0 < P.ord (planeCubicTuple k 0 / planeCubicTuple k 2) :=
    (P.residue_eq_zero_iff_ord_pos (f := ⟨planeCubicTuple k 0 / planeCubicTuple k 2, hP_reg2 0⟩)
      (div_ne_zero (planeCubicTuple_zero_ne_zero k) (planeCubicTuple_two_ne_zero k))).mp hX0_ker
  rw [P.ord_div (planeCubicTuple_zero_ne_zero k) (planeCubicTuple_two_ne_zero k),
    planeCubicTuple_zero, planeCubicTuple_two, Place.ord_neg, Place.ord_pow] at hpos_div
  by_cases hinf : P = Place.infty k
  · subst hinf; rw [ord_infty_X_sq_add_one, Place.ord_infty, RatFunc.intDegree_X] at hpos_div; omega
  · have := ord_X_nonneg_of_ne_infty hinf; omega

/-- Away from `{t² + 1 = 0}`, the parametrization `planeCubicPointOfPlace` is injective. -/
theorem planeCubicPointOfPlace_injective_away_from_node {P₁ P₂ : Place k (RatFunc k)}
    (h1 : ¬ 0 < P₁.ord (RatFunc.X ^ 2 + 1))
    (hEq : planeCubicPointOfPlace P₁ = planeCubicPointOfPlace P₂) : P₁ = P₂ := by
  have h2 : ¬ 0 < P₂.ord (RatFunc.X ^ 2 + 1) := fun hpos2 ↦
    h1 ((planeCubicPointOfPlace_eq_node_iff P₁).mp
      (hEq.trans (planeCubicPointOfPlace_eq_node_of_ord_pos hpos2)))
  have hproj : projMorphismOfTuple (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
      (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) 2 _ =
      projMorphismOfTuple (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
      (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) 2 _ :=
    (toImageCurve_eq_iff_projMorphismOfTuple_eq _ _ _ _ _).mp (congrArg Subtype.val hEq)
  by_cases h1inf : P₁ = Place.infty k
  · subst h1inf
    have hreg1 := reg_chart1_infty (k := k)
    have hP1_chart1 := mem_chartOpen_of_reg (planeCubicTuple_one_ne_zero k) hreg1
    have hP2_chart1 : (planeCubicPointOfPlace P₂ : planeCubicCurve k) ∈
        chartOpenOnImageCurve (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
          (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) 2 1 := by
      rw [← congrArg Subtype.val hEq]; exact hP1_chart1
    have hP2_sub : ∀ z ∈ chartSubalgebra (k := k) (planeCubicTuple k) 1, z ∈ P₂.integers :=
      fun z hz ↦ chartSubalgebra_le_integers_of_mem_chartOpen (IsFunctionField.ratFunc k)
        (RatFunc.X_ne_zero (K := k)) (RatFunc.transcendental_X (K := k)) (planeCubicTuple k)
        (planeCubicTuple_two_ne_zero k) (planeCubicTuple_one_ne_zero k) hP2_chart1 rfl hz
    have hP2_reg1 : ∀ j : Fin 3, planeCubicTuple k j / planeCubicTuple k 1 ∈ P₂.integers := by
      intro j; fin_cases j
      · exact hP2_sub _ (div_mem_chartSubalgebra (planeCubicTuple k) 1 0)
      · change planeCubicTuple k 1 / planeCubicTuple k 1 ∈ P₂.integers
        rw [div_self (planeCubicTuple_one_ne_zero k)]; exact P₂.integers.one_mem
      · exact hP2_sub _ (div_mem_chartSubalgebra (planeCubicTuple k) 1 1)
    have hker := (projMorphismOfTuple_eq_iff_ker_eq (IsFunctionField.ratFunc k)
      (RatFunc.X_ne_zero (K := k)) (RatFunc.transcendental_X (K := k)) (planeCubicTuple k)
      (planeCubicTuple_two_ne_zero k) (planeCubicTuple_one_ne_zero k) (Place.infty k) P₂
      hreg1 hP2_reg1).mp hproj
    have h0_ker : MvPolynomial.X (0 : Fin 2) ∈ RingHom.ker
        ((IsLocalRing.residue (Place.infty k).integers).comp
          (placeChartEvalAlgHom (planeCubicTuple k) (Place.infty k) 1 hreg1).toRingHom) := by
      rw [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
        placeChartEvalAlgHom_X]
      refine ((Place.infty k).residue_eq_zero_iff_ord_pos
        (f := ⟨planeCubicTuple k 0 / planeCubicTuple k 1, hreg1 0⟩)
        (div_ne_zero (planeCubicTuple_zero_ne_zero k) (planeCubicTuple_one_ne_zero k))).mpr ?_
      change 0 < (Place.infty k).ord (planeCubicTuple k 0 / planeCubicTuple k 1)
      rw [(Place.infty k).ord_div (planeCubicTuple_zero_ne_zero k) (planeCubicTuple_one_ne_zero k),
        planeCubicTuple_zero, planeCubicTuple_one, ord_infty_X_sq_add_one,
        ord_infty_X_mul_X_sq_add_one]; norm_num
    rw [hker, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
      placeChartEvalAlgHom_X] at h0_ker
    have hpos : 0 < P₂.ord (planeCubicTuple k 0 / planeCubicTuple k 1) :=
      (P₂.residue_eq_zero_iff_ord_pos (f := ⟨planeCubicTuple k 0 / planeCubicTuple k 1, hP2_reg1 0⟩)
        (div_ne_zero (planeCubicTuple_zero_ne_zero k) (planeCubicTuple_one_ne_zero k))).mp h0_ker
    have hsimp : planeCubicTuple k 0 / planeCubicTuple k 1 = (RatFunc.X : RatFunc k)⁻¹ := by
      rw [planeCubicTuple_zero, planeCubicTuple_one]
      have h0 := planeCubicTuple_zero_ne_zero k; rw [planeCubicTuple_zero] at h0
      rw [div_mul_cancel_right₀ h0]
    rw [hsimp, Place.ord_inv] at hpos
    by_contra h2inf
    have := ord_X_nonneg_of_ne_infty (Ne.symm h2inf); omega
  · have h1_ord0 : P₁.ord (RatFunc.X ^ 2 + 1) = 0 :=
      le_antisymm (not_lt.mp h1) (ord_X_sq_add_one_nonneg h1inf)
    have hreg1 := reg_chart0_of_ord_zero h1inf h1_ord0
    have hP1_chart0 := mem_chartOpen_of_reg (planeCubicTuple_zero_ne_zero k) hreg1
    have hP2_chart0 : (planeCubicPointOfPlace P₂ : planeCubicCurve k) ∈
        chartOpenOnImageCurve (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
          (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) 2 0 := by
      rw [← congrArg Subtype.val hEq]; exact hP1_chart0
    have hP2_sub : ∀ z ∈ chartSubalgebra (k := k) (planeCubicTuple k) 0, z ∈ P₂.integers :=
      fun z hz ↦ chartSubalgebra_le_integers_of_mem_chartOpen (IsFunctionField.ratFunc k)
        (RatFunc.X_ne_zero (K := k)) (RatFunc.transcendental_X (K := k)) (planeCubicTuple k)
        (planeCubicTuple_two_ne_zero k) (planeCubicTuple_zero_ne_zero k) hP2_chart0 rfl hz
    have hP2_reg0 : ∀ j : Fin 3, planeCubicTuple k j / planeCubicTuple k 0 ∈ P₂.integers := by
      intro j; fin_cases j
      · change planeCubicTuple k 0 / planeCubicTuple k 0 ∈ P₂.integers
        rw [div_self (planeCubicTuple_zero_ne_zero k)]; exact P₂.integers.one_mem
      · exact hP2_sub _ (div_mem_chartSubalgebra (planeCubicTuple k) 0 0)
      · exact hP2_sub _ (div_mem_chartSubalgebra (planeCubicTuple k) 0 1)
    have hX_eq : planeCubicTuple k 1 / planeCubicTuple k 0 = (RatFunc.X : RatFunc k) := by
      rw [planeCubicTuple_one, planeCubicTuple_zero]
      have h0 := planeCubicTuple_zero_ne_zero k; rw [planeCubicTuple_zero] at h0
      exact mul_div_cancel_right₀ _ h0
    have hP2_X : (RatFunc.X : RatFunc k) ∈ P₂.integers := hX_eq ▸ hP2_reg0 1
    have h2inf : P₂ ≠ Place.infty k := fun h ↦ by
      rw [h, Place.mem_integers_iff_ord_nonneg, Place.ord_infty, RatFunc.intDegree_X] at hP2_X
      omega
    have hker := (projMorphismOfTuple_eq_iff_ker_eq (IsFunctionField.ratFunc k)
      (RatFunc.X_ne_zero (K := k)) (RatFunc.transcendental_X (K := k)) (planeCubicTuple k)
      (planeCubicTuple_two_ne_zero k) (planeCubicTuple_zero_ne_zero k) P₁ P₂ hreg1
      hP2_reg0).mp hproj
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P₁ with rfl | ⟨q₁, hq₁, rfl⟩
    · exact (h1inf rfl).elim
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P₂ with rfl | ⟨q₂, hq₂, rfl⟩
    · exact (h2inf rfl).elim
    have heval_poly : ∀ (q : k[X]) (P : Place k (RatFunc k)) (hreg : ∀ j : Fin 3,
        planeCubicTuple k j / planeCubicTuple k 0 ∈ P.integers),
        (placeChartEvalAlgHom (planeCubicTuple k) P 0 hreg
          (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) q) : RatFunc k) =
          algebraMap k[X] (RatFunc k) q := fun q P hreg ↦ by
      induction q using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ =>
        rw [map_add, map_add, Subring.coe_add, hp₁, hp₂, map_add]
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow,
          Subring.coe_mul, Subring.coe_pow, map_mul, map_pow, RatFunc.algebraMap_C,
          RatFunc.algebraMap_X]
        have hC : (placeChartEvalAlgHom (planeCubicTuple k) P 0 hreg
            (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (Polynomial.C a)) : RatFunc k) =
            RatFunc.C a := by rw [Polynomial.aeval_C, AlgHom.commutes]; rfl
        have hX : (placeChartEvalAlgHom (planeCubicTuple k) P 0 hreg
            (Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) (Polynomial.X : k[X])) : RatFunc k) =
            RatFunc.X := by rw [Polynomial.aeval_X, placeChartEvalAlgHom_X]; exact hX_eq
        rw [hC, hX]
    let f : MvPolynomial (Fin 2) k := Polynomial.aeval (MvPolynomial.X (0 : Fin 2)) q₁
    have heval := heval_poly q₁
    have hf_ker1 : f ∈ RingHom.ker
        ((IsLocalRing.residue (Place.adicOfIrreducible hq₁).integers).comp
          (placeChartEvalAlgHom (planeCubicTuple k)
            (Place.adicOfIrreducible hq₁) 0 hreg1).toRingHom) := by
      rw [RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
      refine ((Place.adicOfIrreducible hq₁).residue_eq_zero_iff_ord_pos
        (by rw [heval]; exact RatFunc.algebraMap_ne_zero hq₁.ne_zero)).mpr ?_
      rw [heval]
      exact (ord_adicOfIrreducible_pos_iff_dvd hq₁ hq₁.ne_zero).mpr dvd_rfl
    rw [hker, RingHom.mem_ker, RingHom.comp_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe] at hf_ker1
    have hpos2 : 0 < (Place.adicOfIrreducible hq₂).ord (algebraMap k[X] (RatFunc k) q₁) := by
      have h' := ((Place.adicOfIrreducible hq₂).residue_eq_zero_iff_ord_pos
        (by rw [heval]; exact RatFunc.algebraMap_ne_zero hq₁.ne_zero)).mp hf_ker1
      rwa [heval] at h'
    have hdvd : q₂ ∣ q₁ := (ord_adicOfIrreducible_pos_iff_dvd hq₂ hq₁.ne_zero).mp hpos2
    exact (Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq₁ hq₂).mpr
      (associated_of_irreducible_dvd hq₂ hq₁ hdvd).symm


end PlaneCubicGeometry

attribute [nolint defsWithUnderscore] planeCubicTuple planeCubicSmooth planeCubicMorphism
  planeCubicCurve toPlaneCubicCurve planeCubicCurveι planeCubicSmoothIsoNormalization
  planeCubicFunctionFieldEquiv planeCubicPointOfPlace planeCubicNode
end Papers.arxiv_2609_22557
