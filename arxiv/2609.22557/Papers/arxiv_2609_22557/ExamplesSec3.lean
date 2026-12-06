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

public import Papers.arxiv_2609_22557.ConcreteCurves
public import Papers.arxiv_2609_22557.EllipticAndCone
public import Papers.arxiv_2609_22557.MainConstruction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Place.Extension.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Explicit Examples of Section 3.5 and Genus-Four Rosa–Stöhr Cone Witness

This module formalizes the explicit examples of Section 3.5 of
Hilario, Salomão, and Martins (arXiv:2609.22557v3), together with a genuine genus-four
instantiation of the Rosa–Stöhr cone model of Theorem 3.5:

* **Degree-two place constructor** (`quadPlace`, `quadPlace_standing_hypotheses`): constructs the
  unique degree-two place `P` of `HyperellipticFF f` lying over a quadratic point `(α, β)` and
  verifies all standing hypotheses of Theorems 3.3, 3.4, and 3.5.
* **Example 3.9**: `curveG1max` (`y² = x³ + 1` over `𝔽_25` via the modified
  elliptic projection of Theorem 3.4) with explicit equations `(Ie)` and `(IIe)`, one non-split
  node, `g = 1`, `π = 2`, `#C_e(𝔽_25) = 37`, and Aubry–Perret maximality over `𝔽_25`.
* **Example 3.10**: `curveG1cusp` (`y² = x³ + 1` over `𝔽_25` via Theorem
  3.3) with explicit equations `(I)` and `(II)`, one non-split node and one ordinary cusp
  `⟨2, 3⟩`, `g = 1`, `π = 3`, `#C(𝔽_25) = 37`, and non-maximality over `𝔽_25`.
* **Example 3.11**: `curveG2max` (`y² = x⁵ + 1` over `𝔽_81` via Theorem 3.3)
  with explicit equations `(I)` and `(II)`, one non-split node, `g = 2`, `π = 3`,
  `#C(𝔽_81) = 119`, and Aubry–Perret maximality over `𝔽_81`.
* **Example 3.12**: `curveG2twonodes` (`y² = x⁵ - x + 1` over `𝔽_3` via
  Theorem 3.3(d)) with explicit equations `(I)` and `(II)`, two non-split nodes `Q` and `Q⁻`,
  `g = 2`, `π = 4`, and `#C(𝔽_3) = 9`.
* **Remark 3.13**: non-existence of any degree-two place of
  `HyperellipticFF fG1max` over `𝔽_25` with `𝔽_25`-rational `y`-residue.
* **Genus-four Rosa–Stöhr cone witness**: `curveG4cone` (`y² = x⁹ - x + 1` over `𝔽_3` via
  Theorem 3.5) with explicit Rosa–Stöhr normal form, unique non-split node at the vertex `Q'`,
  `g = 4`, `π = 5`, `#C'(𝔽_3) = 8`, Gorensteinness, conductor `𝔪_{P⁻}`, and the `g¹_3` cone-ruling
  pencil with unique base point `Q'`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

namespace Papers.arxiv_2609_22557

universe u u₂

/-! ### Section 1: Degree-Two Place Constructor and Coefficient Helpers -/

section PlaceConstructor

variable {k : Type u} {k₂ : Type u₂} [Field k] [Finite k] [Field k₂] [Algebra k k₂]
  (h2 : (2 : k) ≠ 0) (hfin : Module.finrank k k₂ = 2) {α : k₂}
  (hα : α ∉ Set.range (algebraMap k k₂)) {g : ℕ} (hg : 1 ≤ g) {f : k[X]} (hf : Squarefree f)
  (hdeg : f.natDegree = 2 * g + 1) [Fact (Odd f.natDegree)] {β : k₂}
  (hβ : β ^ 2 = aeval α f) (hfα : aeval α f ≠ 0)

/-- The unique degree-two place `P` of `HyperellipticFF f` lying over `minpoly k α` with
`1 ≤ P.ord (y - λ(x))`. -/
def quadPlace : Place k (HyperellipticFF f) :=
  (existsUnique_place_over_minpoly_ord_shiftedY_pos h2 hfin hα hg hf hdeg hβ hfα
    (adjoin_hyperellipticY f) (hyperellipticY_sq f)).choose

theorem quadPlace_def :
    quadPlace h2 hfin hα hg hf hdeg hβ hfα =
      (existsUnique_place_over_minpoly_ord_shiftedY_pos h2 hfin hα hg hf hdeg hβ hfα
        (adjoin_hyperellipticY f) (hyperellipticY_sq f)).choose := by rfl

theorem quadPlace_restrict :
    (quadPlace h2 hfin hα hg hf hdeg hβ hfα).restrict k (RatFunc k) =
      Place.adicOfIrreducible (irreducible_minpoly_quad hfin α) :=
  (existsUnique_place_over_minpoly_ord_shiftedY_pos h2 hfin hα hg hf hdeg hβ hfα
    (adjoin_hyperellipticY f) (hyperellipticY_sq f)).choose_spec.1.1

theorem quadPlace_ord_shiftedY :
    1 ≤ (quadPlace h2 hfin hα hg hf hdeg hβ hfα).ord
      (shiftedY hfin hα β (hyperellipticY f)) :=
  (existsUnique_place_over_minpoly_ord_shiftedY_pos h2 hfin hα hg hf hdeg hβ hfα
    (adjoin_hyperellipticY f) (hyperellipticY_sq f)).choose_spec.1.2

theorem quadPlace_unique {Q : Place k (HyperellipticFF f)}
    (hQr : Q.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
    (hQt : 1 ≤ Q.ord (shiftedY hfin hα β (hyperellipticY f))) :
    Q = quadPlace h2 hfin hα hg hf hdeg hβ hfα :=
  (existsUnique_place_over_minpoly_ord_shiftedY_pos h2 hfin hα hg hf hdeg hβ hfα
    (adjoin_hyperellipticY f) (hyperellipticY_sq f)).choose_spec.2 Q ⟨hQr, hQt⟩

theorem quadPlace_degree : (quadPlace h2 hfin hα hg hf hdeg hβ hfα).degree = 2 :=
  (degree_eq_two_and_fibre_over_minpoly h2 hfin hα hg hf hdeg hβ hfα
    (adjoin_hyperellipticY f) (hyperellipticY_sq f)
    (quadPlace_restrict h2 hfin hα hg hf hdeg hβ hfα)).1

theorem quadPlace_ord_minpoly :
    (quadPlace h2 hfin hα hg hf hdeg hβ hfα).ord
      (polyToF k (HyperellipticFF f) (minpoly k α)) = 1 :=
  ord_polyToF_minpoly_eq_one hfin (odd_of_eq_two_mul_add_one hdeg) (adjoin_hyperellipticY f)
    (hyperellipticY_sq f) (quadPlace_restrict h2 hfin hα hg hf hdeg hβ hfα) h2 hf hfα

/-- Summary verification of all standing function-field and place hypotheses required by
Theorems 3.3, 3.4, and 3.5 for `HyperellipticFF f` and `quadPlace`. -/
theorem quadPlace_standing_hypotheses :
    let P := quadPlace h2 hfin hα hg hf hdeg hβ hfα
    IsFunctionField k (HyperellipticFF f) ∧
      IsIntegrallyClosedIn k (HyperellipticFF f) ∧
      FiniteDimensional (RatFunc k) (HyperellipticFF f) ∧
      P.degree = 2 ∧
      0 < P.ord (polyToF k (HyperellipticFF f) (minpoly k α)) ∧
      0 < P.ord (shiftedY hfin hα β (hyperellipticY f)) := by
  refine ⟨isFunctionField_hyperellipticFF f, isIntegrallyClosedIn_hyperellipticFF f,
    instFiniteDimensionalHyperellipticFF f, quadPlace_degree h2 hfin hα hg hf hdeg hβ hfα, ?_, ?_⟩
  · rw [quadPlace_ord_minpoly]; norm_num
  · have := quadPlace_ord_shiftedY h2 hfin hα hg hf hdeg hβ hfα; omega

end PlaceConstructor

section PrivateHelpers

private theorem interp_coeffs_of_linear {k k₂ : Type*} [Field k] [Finite k] [Field k₂]
    [Algebra k k₂] {hfin : Module.finrank k k₂ = 2} {α : k₂}
    {hα : α ∉ Set.range (algebraMap k k₂)} {β : k₂} {c₁ c₀ : k}
    (h : interpPoly hfin hα β = C c₁ * X + C c₀) :
    interpIntercept hfin hα β = c₀ ∧ interpSlope hfin hα β = c₁ := by
  have h0 := congrArg (fun p : k[X] ↦ p.coeff 0) h
  have h1 := congrArg (fun p : k[X] ↦ p.coeff 1) h
  rw [interpPoly_def] at h0 h1
  exact ⟨by simpa using h0, by simpa using h1⟩

private theorem interp_coeffs_of_one {k k₂ : Type*} [Field k] [Finite k] [Field k₂]
    [Algebra k k₂] {hfin : Module.finrank k k₂ = 2} {α : k₂}
    {hα : α ∉ Set.range (algebraMap k k₂)} {β : k₂}
    (h : interpPoly hfin hα β = 1) :
    interpIntercept hfin hα β = 1 ∧ interpSlope hfin hα β = 0 :=
  interp_coeffs_of_linear (by rw [h, map_zero, zero_mul, zero_add, map_one])

private theorem two_ne_zero_zmod3 : (2 : ZMod 3) ≠ 0 := by decide

private theorem f5_zero : (5 : F25) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 5) F25) 5, (by decide : (5 : ZMod 5) = 0), map_zero]

private theorem f3_zero : (3 : F81) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 3) F81) 3, (by decide : (3 : ZMod 3) = 0), map_zero]

private theorem two_mul_4a_add_1 : (2 : F25) * (4 * a25 + 1) = 3 * a25 + 2 := by
  linear_combination a25 * f5_zero

private theorem two_mul_θ81_pow_70 : (2 : F81) * θ81 ^ 70 = θ81 ^ 30 := by
  have h2 : (2 : F81) = -1 := by linear_combination f3_zero
  rw [h2, ← θ81_pow_forty, show θ81 ^ 40 * θ81 ^ 70 = θ81 ^ 80 * θ81 ^ 30 by ring,
    θ81_pow_eighty, one_mul]

private theorem two_mul_θ81_pow_50 : (2 : F81) * θ81 ^ 50 = θ81 ^ 10 := by
  have h2 : (2 : F81) = -1 := by linear_combination f3_zero
  rw [h2, ← θ81_pow_forty, show θ81 ^ 40 * θ81 ^ 50 = θ81 ^ 80 * θ81 ^ 10 by ring,
    θ81_pow_eighty, one_mul]

end PrivateHelpers

/-! ### Section 2: Example 3.9 (`ex:g1max`, `g = 1`, One Node, Maximal over `𝔽_25`) -/

section ExampleG1Max

/-- The degree-two place `P` of `y² = x³ + 1` over `𝔽_25` lying over `(αG1max, βG1max)`. -/
def placeG1max : Place F25 (HyperellipticFF fG1max) :=
  quadPlace two_ne_zero_F25 finrank_F625 α_g1max_notMem_range (g := 1) le_rfl
    squarefree_f_g1max natDegree_f_g1max interpolation_f_g1max.1 interpolation_f_g1max.2.1

theorem place_g1max_restrict :
    placeG1max.restrict F25 (RatFunc F25) =
      Place.adicOfIrreducible (irreducible_minpoly_quad finrank_F625 αG1max) :=
  quadPlace_restrict two_ne_zero_F25 finrank_F625 α_g1max_notMem_range (g := 1) le_rfl
    squarefree_f_g1max natDegree_f_g1max interpolation_f_g1max.1 interpolation_f_g1max.2.1

theorem place_g1max_ord_shiftedY :
    1 ≤ placeG1max.ord
      (shiftedY finrank_F625 α_g1max_notMem_range βG1max (hyperellipticY fG1max)) :=
  quadPlace_ord_shiftedY two_ne_zero_F25 finrank_F625 α_g1max_notMem_range (g := 1) le_rfl
    squarefree_f_g1max natDegree_f_g1max interpolation_f_g1max.1 interpolation_f_g1max.2.1

/-- The modified elliptic curve `C_e ⊂ ℙ³` of Example 3.9 (`y² = x³ + 1` over `𝔽_25`). -/
abbrev curveG1max : Scheme :=
  ellipticCurve finrank_F625 α_g1max_notMem_range natDegree_f_g1max βG1max
    (adjoin_hyperellipticY fG1max) (hyperellipticY_sq fG1max)

/-- The unique non-split node `Q = Φ_e(P)` of `curveG1max`. -/
abbrev nodeG1max : CodimensionOnePoint curveG1max :=
  ellipticPointOfPlace finrank_F625 α_g1max_notMem_range natDegree_f_g1max βG1max
    (adjoin_hyperellipticY fG1max) (hyperellipticY_sq fG1max) placeG1max

/-- Explicit coordinate formula for `z` and equations `(Ie)` and `(IIe)` of Example 3.9. -/
theorem example_g1max_equations :
    let F := HyperellipticFF fG1max
    let u := polyToF F25 F (minpoly F25 αG1max)
    let t := shiftedY finrank_F625 α_g1max_notMem_range βG1max (hyperellipticY fG1max)
    let z := ellipticZ finrank_F625 α_g1max_notMem_range βG1max (hyperellipticY fG1max)
    u = polyToF F25 F (X ^ 2 + C (a25 + 3)) ∧
      z = coordX F25 F * t + algebraMap F25 F (4 * a25 + 1) * u ∧
      t ^ 2 * u =
        (z - algebraMap F25 F (4 * a25 + 1) * u) ^ 2 + algebraMap F25 F (a25 + 3) * t ^ 2 ∧
      t ^ 3 + algebraMap F25 F (3 * a25 + 2) * t * (z - algebraMap F25 F (4 * a25 + 1) * u) +
          algebraMap F25 F (2 * a25) * t ^ 2 =
        u * (z - algebraMap F25 F (4 * a25 + 1) * u) + algebraMap F25 F (3 * a25) * u * t := by
  intro F u t z
  obtain ⟨hβ, -, hmin, hσ, hη, hlam, hquot⟩ := interpolation_f_g1max
  obtain ⟨hl0, hl1⟩ := interp_coeffs_of_linear (hlam.trans lam_g1max_def)
  have hIe := elliptic_eq_Ie finrank_F625 α_g1max_notMem_range βG1max (hyperellipticY fG1max)
  have hIIe := elliptic_eq_IIe finrank_F625 α_g1max_notMem_range natDegree_f_g1max hβ
    (hyperellipticY_sq fG1max)
  have hh1 : (quotientPoly finrank_F625 α_g1max_notMem_range fG1max βG1max).coeff 1 = 1 := by
    rw [hquot, h_g1max_def]; simp
  have hh0 : (quotientPoly finrank_F625 α_g1max_notMem_range fG1max βG1max).coeff 0 = 3 * a25 :=
    by rw [hquot, h_g1max_def]; simp
  refine ⟨by simp [u, hmin, φ_g1max_def], by dsimp only [z]; rw [ellipticZ_def, hl1], ?_, ?_⟩
  · dsimp only at hIe
    rw [hl1, hσ, hη, map_zero, zero_mul, zero_mul, sub_zero] at hIe
    exact hIe
  · dsimp only at hIIe
    rw [hl1, hl0, hh1, hh0, map_one, one_mul] at hIIe
    have h2l1 : (2 : F) * algebraMap F25 F (4 * a25 + 1) = algebraMap F25 F (3 * a25 + 2) := by
      rw [← map_ofNat (algebraMap F25 F) 2, ← map_mul, two_mul_4a_add_1]
    have h2l0 : (2 : F) * algebraMap F25 F a25 = algebraMap F25 F (2 * a25) := by
      rw [← map_ofNat (algebraMap F25 F) 2, ← map_mul]
    rw [h2l1, h2l0] at hIIe
    linear_combination hIIe

/-- **Example 3.9**: `curveG1max` (`y² = x³ + 1` over `𝔽_25` via
Theorem 3.4) has exact singular locus `{nodeG1max}` consisting of one non-split node, geometric
genus `1`, arithmetic genus `2`, `37` rational points over `𝔽_25`, and attains the Aubry–Perret
bound. -/
theorem example_g1max :
    let _ : curveG1max.IsCurveOver F25 :=
      isCurveOver_ellipticCurve finrank_F625 α_g1max_notMem_range natDegree_f_g1max βG1max
        (adjoin_hyperellipticY fG1max) (hyperellipticY_sq fG1max)
    IsNonSplitSingularity F25 curveG1max nodeG1max ∧
      singularLocus F25 curveG1max = {nodeG1max} ∧
      geometricGenus F25 curveG1max = 1 ∧
      arithmeticGenus F25 curveG1max = 2 ∧
      (curveG1max ↘ Spec (.of F25)).numberOfRationalPoints F25 = 37 ∧
      IsMaximalCurve F25 curveG1max := by
  intro _
  obtain ⟨hns, -, hsing, hgeom, harith, hpts, hmax⟩ :=
    theorem_elliptic finrank_F625 α_g1max_notMem_range natDegree_f_g1max βG1max
      (adjoin_hyperellipticY fG1max) (hyperellipticY_sq fG1max)
      two_ne_zero_F25 squarefree_f_g1max interpolation_f_g1max.1 interpolation_f_g1max.2.1
      place_g1max_restrict place_g1max_ord_shiftedY
  have hserre : Nat.card {R : Place F25 (HyperellipticFF fG1max) | R.degree = 1} =
      Nat.card F25 + 1 + 1 * Nat.floor (2 * Real.sqrt (Nat.card F25 : ℝ)) := by
    have h := f_g1max_attains_serreBound
    rwa [genus_f_g1max, FunctionField.serreBound_def] at h
  refine ⟨hns, hsing, hgeom, harith, ?_, hmax hserre⟩
  rw [hpts, natCard_rationalPlaces_f_g1max]

end ExampleG1Max

/-! ### Section 3: Example 3.10 (`ex:g1cusp`, `g = 1`, Node and Cusp over `𝔽_25`) -/

section ExampleG1Cusp

/-- The curve `C ⊂ ℙ³` of Example 3.10 (`y² = x³ + 1` over `𝔽_25` via Theorem 3.3). -/
abbrev curveG1cusp : Scheme :=
  mainCurve finrank_F625 α_g1max_notMem_range (g := 1) natDegree_f_g1max βG1max
    (adjoin_hyperellipticY fG1max) (hyperellipticY_sq fG1max)

/-- The non-split node `Q = Φ(P)` of `curveG1cusp`. -/
abbrev nodeG1cusp : CodimensionOnePoint curveG1cusp :=
  pointQ finrank_F625 α_g1max_notMem_range (g := 1) natDegree_f_g1max βG1max
    (adjoin_hyperellipticY fG1max) (hyperellipticY_sq fG1max) placeG1max

/-- The ordinary cusp `Q_∞ = Φ(P_∞)` of `curveG1cusp`. -/
abbrev cuspG1cusp : CodimensionOnePoint curveG1cusp :=
  pointQInfty finrank_F625 α_g1max_notMem_range (g := 1) natDegree_f_g1max βG1max
    (adjoin_hyperellipticY fG1max) (hyperellipticY_sq fG1max)

/-- Explicit equations `(I)` and `(II)` of Example 3.10. -/
theorem example_g1cusp_equations :
    let F := HyperellipticFF fG1max
    let s := mainTuple finrank_F625 α_g1max_notMem_range βG1max (hyperellipticY fG1max)
    let u := s 0; let w := s 1; let t := s 2
    w ^ 2 + algebraMap F25 F (a25 + 3) * u ^ 2 = u ^ 3 ∧
      u * t ^ 2 + algebraMap F25 F (2 * a25) * u * t +
          algebraMap F25 F (3 * a25 + 2) * w * t =
        u * w + algebraMap F25 F (3 * a25) * u ^ 2 := by
  intro F s u w t
  obtain ⟨hβ, -, -, hσ, hη, hlam, hquot⟩ := interpolation_f_g1max
  obtain ⟨hl0, hl1⟩ := interp_coeffs_of_linear (hlam.trans lam_g1max_def)
  have hI := relation_I finrank_F625 α_g1max_notMem_range βG1max (hyperellipticY fG1max)
  have hII := relation_II_genus_one finrank_F625 α_g1max_notMem_range natDegree_f_g1max hβ
    (hyperellipticY_sq fG1max)
  have hh1 : (quotientPoly finrank_F625 α_g1max_notMem_range fG1max βG1max).coeff 1 = 1 := by
    rw [hquot, h_g1max_def]; simp
  have hh0 : (quotientPoly finrank_F625 α_g1max_notMem_range fG1max βG1max).coeff 0 = 3 * a25 :=
    by rw [hquot, h_g1max_def]; simp
  refine ⟨?_, ?_⟩
  · dsimp only at hI
    rw [hσ, hη, map_zero, zero_mul, zero_mul, sub_zero] at hI
    exact hI
  · dsimp only at hII
    rw [hl0, hl1, hh1, hh0, map_one, one_mul] at hII
    have h2l0 : (2 : F) * algebraMap F25 F a25 = algebraMap F25 F (2 * a25) := by
      rw [← map_ofNat (algebraMap F25 F) 2, ← map_mul]
    have h2l1 : (2 : F) * algebraMap F25 F (4 * a25 + 1) = algebraMap F25 F (3 * a25 + 2) := by
      rw [← map_ofNat (algebraMap F25 F) 2, ← map_mul, two_mul_4a_add_1]
    rw [h2l0, h2l1] at hII
    exact hII

/-- **Example 3.10**: `curveG1cusp` (`y² = x³ + 1` over `𝔽_25` via
Theorem 3.3) has exact singular locus `{nodeG1cusp, cuspG1cusp}` consisting of a non-split node
and an ordinary cusp (`⟨2, 3⟩`, `δ = 1`), geometric genus `1`, arithmetic genus `3`, `37` rational
points over `𝔽_25`, and does not attain the Aubry–Perret bound. -/
theorem example_g1cusp :
    let _ : curveG1cusp.IsCurveOver F25 :=
      isCurveOver_mainCurve finrank_F625 α_g1max_notMem_range (g := 1) natDegree_f_g1max βG1max
        (adjoin_hyperellipticY fG1max) (hyperellipticY_sq fG1max)
    let Pinf := placeInfty (odd_of_eq_two_mul_add_one (g := 1) natDegree_f_g1max)
      (adjoin_hyperellipticY fG1max) (hyperellipticY_sq fG1max)
    nodeG1cusp ≠ cuspG1cusp ∧
      IsNonSplitSingularity F25 curveG1cusp nodeG1cusp ∧
      IsOrdinaryCusp F25 curveG1cusp cuspG1cusp
        (placeOfMainCurve finrank_F625 α_g1max_notMem_range (g := 1) natDegree_f_g1max βG1max
          (adjoin_hyperellipticY fG1max) (hyperellipticY_sq fG1max) Pinf) ∧
      singularityDegree F25 curveG1cusp cuspG1cusp = 1 ∧
      singularLocus F25 curveG1cusp = {nodeG1cusp, cuspG1cusp} ∧
      geometricGenus F25 curveG1cusp = 1 ∧
      arithmeticGenus F25 curveG1cusp = 3 ∧
      (curveG1cusp ↘ Spec (.of F25)).numberOfRationalPoints F25 = 37 ∧
      ¬ IsMaximalCurve F25 curveG1cusp := by
  intro _ Pinf
  obtain ⟨hns, hsing, harith, hpts, -⟩ :=
    thm_construction_c finrank_F625 α_g1max_notMem_range (g := 1) natDegree_f_g1max βG1max
      (adjoin_hyperellipticY fG1max) (hyperellipticY_sq fG1max) place_g1max_restrict
      two_ne_zero_F25 le_rfl squarefree_f_g1max interpolation_f_g1max.1 interpolation_f_g1max.2.1
      place_g1max_ord_shiftedY β_g1max_notMem_range
  obtain ⟨hcusp, hδ1, -⟩ :=
    pointQInfty_genus_one finrank_F625 α_g1max_notMem_range (g := 1) natDegree_f_g1max βG1max
      (adjoin_hyperellipticY fG1max) (hyperellipticY_sq fG1max) rfl
  have hnotmax := (thm_construction_f_not_maximal finrank_F625 α_g1max_notMem_range (g := 1)
    natDegree_f_g1max βG1max (adjoin_hyperellipticY fG1max) (hyperellipticY_sq fG1max)
    place_g1max_restrict two_ne_zero_F25 le_rfl squarefree_f_g1max interpolation_f_g1max.1
    interpolation_f_g1max.2.1 place_g1max_ord_shiftedY (Or.inl rfl)).1
  have hgeom := geometricGenus_mainCurve finrank_F625 α_g1max_notMem_range (g := 1)
    natDegree_f_g1max βG1max (adjoin_hyperellipticY fG1max) (hyperellipticY_sq fG1max)
    two_ne_zero_F25 squarefree_f_g1max
  have hne := pointQ_ne_pointQInfty finrank_F625 α_g1max_notMem_range (g := 1) natDegree_f_g1max
    βG1max (adjoin_hyperellipticY fG1max) (hyperellipticY_sq fG1max) place_g1max_restrict
  refine ⟨hne, hns, hcusp, hδ1, ?_, hgeom, ?_, ?_, hnotmax⟩
  · simpa using hsing
  · rw [harith, hδ1]
  · rw [hpts, natCard_rationalPlaces_f_g1max]

end ExampleG1Cusp

/-! ### Section 4: Example 3.11 (`ex:g2max`, `g = 2`, One Node, Maximal over `𝔽_81`) -/

section ExampleG2Max

/-- The degree-two place `P` of `y² = x⁵ + 1` over `𝔽_81` lying over `(αG2max, βG2max)`. -/
def placeG2max : Place F81 (HyperellipticFF fG2max) :=
  quadPlace two_ne_zero_F81 finrank_F6561 α_g2max_notMem_range (g := 2) (by decide)
    squarefree_f_g2max natDegree_f_g2max interpolation_f_g2max.1 interpolation_f_g2max.2.1

theorem place_g2max_restrict :
    placeG2max.restrict F81 (RatFunc F81) =
      Place.adicOfIrreducible (irreducible_minpoly_quad finrank_F6561 αG2max) :=
  quadPlace_restrict two_ne_zero_F81 finrank_F6561 α_g2max_notMem_range (g := 2) (by decide)
    squarefree_f_g2max natDegree_f_g2max interpolation_f_g2max.1 interpolation_f_g2max.2.1

theorem place_g2max_ord_shiftedY :
    1 ≤ placeG2max.ord
      (shiftedY finrank_F6561 α_g2max_notMem_range βG2max (hyperellipticY fG2max)) :=
  quadPlace_ord_shiftedY two_ne_zero_F81 finrank_F6561 α_g2max_notMem_range (g := 2) (by decide)
    squarefree_f_g2max natDegree_f_g2max interpolation_f_g2max.1 interpolation_f_g2max.2.1

/-- The curve `C ⊂ ℙ³` of Example 3.11 (`y² = x⁵ + 1` over `𝔽_81` via Theorem 3.3). -/
abbrev curveG2max : Scheme :=
  mainCurve finrank_F6561 α_g2max_notMem_range (g := 2) natDegree_f_g2max βG2max
    (adjoin_hyperellipticY fG2max) (hyperellipticY_sq fG2max)

/-- The unique non-split node `Q = Φ(P)` of `curveG2max`. -/
abbrev nodeG2max : CodimensionOnePoint curveG2max :=
  pointQ finrank_F6561 α_g2max_notMem_range (g := 2) natDegree_f_g2max βG2max
    (adjoin_hyperellipticY fG2max) (hyperellipticY_sq fG2max) placeG2max

/-- Explicit equations `(I)` and `(II)` of Example 3.11. -/
theorem example_g2max_equations :
    let F := HyperellipticFF fG2max
    let s := mainTuple finrank_F6561 α_g2max_notMem_range βG2max (hyperellipticY fG2max)
    let u := s 0; let w := s 1; let t := s 2
    w ^ 2 - algebraMap F81 F (θ81 ^ 68) * u * w + algebraMap F81 F (θ81 ^ 30) * u ^ 2 = u ^ 3 ∧
      u ^ 2 * t ^ 2 + algebraMap F81 F (θ81 ^ 30) * u ^ 2 * t +
          algebraMap F81 F (θ81 ^ 10) * w * u * t =
        w ^ 3 + algebraMap F81 F (θ81 ^ 68) * w ^ 2 * u +
          algebraMap F81 F (θ81 ^ 51) * w * u ^ 2 + algebraMap F81 F (θ81 ^ 40) * u ^ 3 := by
  intro F s u w t
  obtain ⟨hβ, -, -, hσ, hη, hlam, hquot⟩ := interpolation_f_g2max
  obtain ⟨hl0, hl1⟩ := interp_coeffs_of_linear (hlam.trans lam_g2max_def)
  have hI := relation_I finrank_F6561 α_g2max_notMem_range βG2max (hyperellipticY fG2max)
  have hII := relation_II finrank_F6561 α_g2max_notMem_range (g := 2) le_rfl natDegree_f_g2max hβ
    (hyperellipticY_sq fG2max)
  refine ⟨?_, ?_⟩
  · dsimp only at hI; rw [hσ, hη] at hI; exact hI
  · dsimp only at hII
    rw [hl0, hl1, hquot, homogenizedQuotient_def] at hII
    have h2l0 : (2 : F) * algebraMap F81 F (θ81 ^ 70) = algebraMap F81 F (θ81 ^ 30) := by
      rw [← map_ofNat (algebraMap F81 F) 2, ← map_mul, two_mul_θ81_pow_70]
    have h2l1 : (2 : F) * algebraMap F81 F (θ81 ^ 50) = algebraMap F81 F (θ81 ^ 10) := by
      rw [← map_ofNat (algebraMap F81 F) 2, ← map_mul, two_mul_θ81_pow_50]
    have hc0 : hG2max.coeff 0 = θ81 ^ 40 := by
      rw [h_g2max_def]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    have hc1 : hG2max.coeff 1 = θ81 ^ 51 := by
      rw [h_g2max_def]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    have hc2 : hG2max.coeff 2 = θ81 ^ 68 := by
      rw [h_g2max_def]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    have hc3 : hG2max.coeff 3 = 1 := by
      rw [h_g2max_def]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      norm_num
    rw [show 2 * 2 - 2 = 2 by rfl, show 2 * 2 - 3 = 1 by rfl, show 2 * 2 - 1 = 3 by rfl,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hc0, hc1, hc2, hc3, h2l0, h2l1] at hII
    simp only [pow_zero, pow_one, mul_one, one_mul, map_one] at hII
    linear_combination hII

/-- **Example 3.11**: `curveG2max` (`y² = x⁵ + 1` over `𝔽_81` via
Theorem 3.3) has exact singular locus `{nodeG2max}` consisting of one non-split node, geometric
genus `2`, arithmetic genus `3`, `119` rational points over `𝔽_81`, and attains the Aubry–Perret
bound over `𝔽_81`. -/
theorem example_g2max :
    let _ : curveG2max.IsCurveOver F81 :=
      isCurveOver_mainCurve finrank_F6561 α_g2max_notMem_range (g := 2) natDegree_f_g2max βG2max
        (adjoin_hyperellipticY fG2max) (hyperellipticY_sq fG2max)
    IsNonSplitSingularity F81 curveG2max nodeG2max ∧
      singularLocus F81 curveG2max = {nodeG2max} ∧
      geometricGenus F81 curveG2max = 2 ∧
      arithmeticGenus F81 curveG2max = 3 ∧
      (curveG2max ↘ Spec (.of F81)).numberOfRationalPoints F81 = 119 ∧
      IsMaximalCurve F81 curveG2max := by
  intro _
  obtain ⟨hns, hsing, harith, hpts, -⟩ :=
    thm_construction_c finrank_F6561 α_g2max_notMem_range (g := 2) natDegree_f_g2max βG2max
      (adjoin_hyperellipticY fG2max) (hyperellipticY_sq fG2max) place_g2max_restrict
      two_ne_zero_F81 (by decide) squarefree_f_g2max interpolation_f_g2max.1
      interpolation_f_g2max.2.1 place_g2max_ord_shiftedY β_g2max_notMem_range
  have hδ0 := singularityDegree_pointQInfty_eq_zero finrank_F6561 α_g2max_notMem_range (g := 2)
    natDegree_f_g2max βG2max (adjoin_hyperellipticY fG2max) (hyperellipticY_sq fG2max)
    le_rfl (by decide)
  have hgeom := geometricGenus_mainCurve finrank_F6561 α_g2max_notMem_range (g := 2)
    natDegree_f_g2max βG2max (adjoin_hyperellipticY fG2max) (hyperellipticY_sq fG2max)
    two_ne_zero_F81 squarefree_f_g2max
  have harith3 : arithmeticGenus F81 curveG2max = 3 := by rw [harith, hδ0]
  have hpts119 : (curveG2max ↘ Spec (.of F81)).numberOfRationalPoints F81 = 119 := by
    rw [hpts, natCard_rationalPlaces_f_g2max]
  have hmax : IsMaximalCurve F81 curveG2max := by
    rw [isMaximalCurve_iff, hpts119, hgeom, harith3]
    have hserre := f_g2max_attains_serreBound
    rw [natCard_rationalPlaces_f_g2max, genus_f_g2max, FunctionField.serreBound_def] at hserre
    omega
  exact ⟨hns, by simpa using hsing, hgeom, harith3, hpts119, hmax⟩

end ExampleG2Max

/-! ### Section 5: Example 3.12 (`ex:g2twonodes`, `g = 2`, Two Nodes over `𝔽_3`) -/

section ExampleG2TwoNodes

/-- The degree-two place `P` of `y² = x⁵ - x + 1` over `𝔽_3` lying over `(αF3trig, 1)`. -/
def placeF3trig : Place (ZMod 3) (HyperellipticFF fF3trig) :=
  quadPlace two_ne_zero_zmod3 finrank_F9_trig α_F3trig_notMem_range (g := 2) (by decide)
    squarefree_f_F3trig natDegree_f_F3trig interpolation_f_F3trig.1 interpolation_f_F3trig.2.1

theorem place_F3trig_restrict :
    placeF3trig.restrict (ZMod 3) (RatFunc (ZMod 3)) =
      Place.adicOfIrreducible (irreducible_minpoly_quad finrank_F9_trig αF3trig) :=
  quadPlace_restrict two_ne_zero_zmod3 finrank_F9_trig α_F3trig_notMem_range (g := 2) (by decide)
    squarefree_f_F3trig natDegree_f_F3trig interpolation_f_F3trig.1 interpolation_f_F3trig.2.1

theorem place_F3trig_ord_shiftedY :
    1 ≤ placeF3trig.ord
      (shiftedY finrank_F9_trig α_F3trig_notMem_range βF3trig (hyperellipticY fF3trig)) :=
  quadPlace_ord_shiftedY two_ne_zero_zmod3 finrank_F9_trig α_F3trig_notMem_range (g := 2)
    (by decide) squarefree_f_F3trig natDegree_f_F3trig interpolation_f_F3trig.1
    interpolation_f_F3trig.2.1

/-- The curve `C ⊂ ℙ³` of Example 3.12 (`y² = x⁵ - x + 1` over `𝔽_3` via Theorem 3.3(d)). -/
abbrev curveG2twonodes : Scheme :=
  mainCurve finrank_F9_trig α_F3trig_notMem_range (g := 2) natDegree_f_F3trig βF3trig
    (adjoin_hyperellipticY fF3trig) (hyperellipticY_sq fF3trig)

/-- The non-split node `Q = Φ(P)` of `curveG2twonodes`. -/
abbrev nodeQG2twonodes : CodimensionOnePoint curveG2twonodes :=
  pointQ finrank_F9_trig α_F3trig_notMem_range (g := 2) natDegree_f_F3trig βF3trig
    (adjoin_hyperellipticY fF3trig) (hyperellipticY_sq fF3trig) placeF3trig

/-- The conjugate non-split node `Q⁻ = Φ(P⁻)` of `curveG2twonodes`. -/
abbrev nodeQConjG2twonodes : CodimensionOnePoint curveG2twonodes :=
  pointQConj finrank_F9_trig α_F3trig_notMem_range (g := 2) natDegree_f_F3trig βF3trig
    (adjoin_hyperellipticY fF3trig) (hyperellipticY_sq fF3trig) placeF3trig

/-- Explicit equations `(I)` and `(II)` of Example 3.12. -/
theorem example_g2twonodes_equations :
    let s := mainTuple finrank_F9_trig α_F3trig_notMem_range βF3trig (hyperellipticY fF3trig)
    let u := s 0; let w := s 1; let t := s 2
    w ^ 2 + u ^ 2 = u ^ 3 ∧ u ^ 2 * t ^ 2 + 2 * u ^ 2 * t = w ^ 3 + 2 * w * u ^ 2 := by
  intro s u w t
  obtain ⟨hβ, -, -, hσ, hη, hlam, hquot⟩ := interpolation_f_F3trig
  obtain ⟨hl0, hl1⟩ := interp_coeffs_of_one hlam
  have hI := relation_I finrank_F9_trig α_F3trig_notMem_range βF3trig (hyperellipticY fF3trig)
  have hII := relation_II finrank_F9_trig α_F3trig_notMem_range (g := 2) le_rfl natDegree_f_F3trig
    hβ (hyperellipticY_sq fF3trig)
  refine ⟨?_, ?_⟩
  · dsimp only at hI
    rw [hσ, hη, map_zero, map_one, zero_mul, zero_mul, sub_zero, one_mul] at hI
    exact hI
  · dsimp only at hII
    rw [hl0, hl1, hquot, homogenizedQuotient_def] at hII
    have hc0 : (X ^ 3 - X : (ZMod 3)[X]).coeff 0 = 0 := by
      simp only [coeff_sub, coeff_X_pow, coeff_X]; decide
    have hc1 : (X ^ 3 - X : (ZMod 3)[X]).coeff 1 = 2 := by
      simp only [coeff_sub, coeff_X_pow, coeff_X]; decide
    have hc2 : (X ^ 3 - X : (ZMod 3)[X]).coeff 2 = 0 := by
      simp only [coeff_sub, coeff_X_pow, coeff_X]; decide
    have hc3 : (X ^ 3 - X : (ZMod 3)[X]).coeff 3 = 1 := by
      simp only [coeff_sub, coeff_X_pow, coeff_X]; decide
    rw [show 2 * 2 - 2 = 2 by rfl, show 2 * 2 - 3 = 1 by rfl, show 2 * 2 - 1 = 3 by rfl,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hc0, hc1, hc2, hc3] at hII
    simp only [map_zero, map_one, map_ofNat, pow_zero, pow_one, zero_mul, mul_zero, add_zero,
      zero_add, one_mul, mul_one] at hII
    linear_combination hII

/-- **Example 3.12**: `curveG2twonodes` (`y² = x⁵ - x + 1` over `𝔽_3`
via Theorem 3.3(d)) has exact singular locus `{nodeQG2twonodes, nodeQConjG2twonodes}` consisting
of two distinct non-split nodes, geometric genus `2`, arithmetic genus `4`, and `9` rational points
over `𝔽_3` (arising from `#C̃(𝔽_3) = 7`). -/
theorem example_g2twonodes :
    let _ : curveG2twonodes.IsCurveOver (ZMod 3) :=
      isCurveOver_mainCurve finrank_F9_trig α_F3trig_notMem_range (g := 2) natDegree_f_F3trig
        βF3trig (adjoin_hyperellipticY fF3trig) (hyperellipticY_sq fF3trig)
    nodeQG2twonodes ≠ nodeQConjG2twonodes ∧
      IsNonSplitSingularity (ZMod 3) curveG2twonodes nodeQG2twonodes ∧
      IsNonSplitSingularity (ZMod 3) curveG2twonodes nodeQConjG2twonodes ∧
      singularLocus (ZMod 3) curveG2twonodes = {nodeQG2twonodes, nodeQConjG2twonodes} ∧
      geometricGenus (ZMod 3) curveG2twonodes = 2 ∧
      arithmeticGenus (ZMod 3) curveG2twonodes = 4 ∧
      (curveG2twonodes ↘ Spec (.of (ZMod 3))).numberOfRationalPoints (ZMod 3) = 9 := by
  intro _
  obtain ⟨hnsQ, hnsQ', hsing, harith, hpts, -⟩ :=
    thm_construction_d finrank_F9_trig α_F3trig_notMem_range (g := 2) natDegree_f_F3trig βF3trig
      (adjoin_hyperellipticY fF3trig) (hyperellipticY_sq fF3trig) place_F3trig_restrict
      two_ne_zero_zmod3 (by decide) squarefree_f_F3trig interpolation_f_F3trig.1
      interpolation_f_F3trig.2.1 place_F3trig_ord_shiftedY β_F3trig_mem_range
  have hδ0 := singularityDegree_pointQInfty_eq_zero finrank_F9_trig α_F3trig_notMem_range (g := 2)
    natDegree_f_F3trig βF3trig (adjoin_hyperellipticY fF3trig) (hyperellipticY_sq fF3trig)
    le_rfl (by decide)
  have hgeom := geometricGenus_mainCurve finrank_F9_trig α_F3trig_notMem_range (g := 2)
    natDegree_f_F3trig βF3trig (adjoin_hyperellipticY fF3trig) (hyperellipticY_sq fF3trig)
    two_ne_zero_zmod3 squarefree_f_F3trig
  have hne := pointQ_ne_pointQConj finrank_F9_trig α_F3trig_notMem_range (g := 2) natDegree_f_F3trig
    βF3trig (adjoin_hyperellipticY fF3trig) (hyperellipticY_sq fF3trig) place_F3trig_restrict
    two_ne_zero_zmod3 (by decide) squarefree_f_F3trig interpolation_f_F3trig.1
    interpolation_f_F3trig.2.1 place_F3trig_ord_shiftedY
  refine ⟨hne, hnsQ, hnsQ', by simpa using hsing, hgeom, ?_, ?_⟩
  · rw [harith, hδ0]
  · rw [hpts, natCard_rationalPlaces_f_F3trig]

end ExampleG2TwoNodes

/-! ### Section 6: Remark 3.13 (`rem:cased`, No Degree-Two Place with Rational `y`-Residue) -/

section RemarkCaseD

/-- **Remark 3.13**: on the maximal elliptic curve `y² = x³ + 1` over `𝔽_25`,
no place `P` of degree `2` has an `𝔽_25`-rational `y`-residue; equivalently, Theorem 3.3(d) cannot
be realized on `y² = x³ + 1` over `𝔽_25`. -/
theorem remark_cased_no_rational_y_residue (P : Place F25 (HyperellipticFF fG1max))
    (hPdeg : P.degree = 2) :
    ∃ hy : hyperellipticY fG1max ∈ P.integers,
      IsLocalRing.residue P.integers ⟨hyperellipticY fG1max, hy⟩ ∉
        Set.range (algebraMap F25 P.ResidueField) := by
  have hodd := instFactOddNatDegreeFG1Max.out
  have hPinf : P ≠ placeInfty hodd (adjoin_hyperellipticY fG1max) (hyperellipticY_sq fG1max) :=
    fun hEq ↦ by rw [hEq, degree_placeInfty] at hPdeg; omega
  have hx_int : coordX F25 (HyperellipticFF fG1max) ∈ P.integers :=
    coordX_mem_integers_of_ne_placeInfty hodd (adjoin_hyperellipticY fG1max)
      (hyperellipticY_sq fG1max) hPinf
  have hy_int : hyperellipticY fG1max ∈ P.integers :=
    y_mem_integers_of_ne_placeInfty hodd (adjoin_hyperellipticY fG1max)
      (hyperellipticY_sq fG1max) hPinf
  refine ⟨hy_int, ?_⟩
  rintro ⟨b, hb⟩
  let x_int : P.integers := ⟨coordX F25 (HyperellipticFF fG1max), hx_int⟩
  let y_int : P.integers := ⟨hyperellipticY fG1max, hy_int⟩
  let xbar : P.ResidueField := IsLocalRing.residue P.integers x_int
  have hsq_int : y_int ^ 2 = aeval x_int fG1max := Subtype.ext (by
    change hyperellipticY fG1max ^ 2 = ((aeval x_int fG1max : P.integers) : _)
    rw [Place.coe_aeval_integers, ← polyToF_apply, polyToF_eq_algebraMap, hyperellipticY_sq])
  have hsq_res : aeval xbar fG1max = algebraMap F25 P.ResidueField (b ^ 2) := by
    have h := congrArg (IsLocalRing.residue P.integers) hsq_int
    rw [map_pow, Place.residue_aeval] at h
    rw [← h, ← hb, map_pow]
  by_cases hxrat : xbar ∈ Set.range (algebraMap F25 P.ResidueField)
  · rcases hxrat with ⟨a, ha⟩
    have hab : b ^ 2 = fG1max.eval a := by
      apply (algebraMap F25 P.ResidueField).injective
      rw [← hsq_res, ← ha, aeval_algebraMap_apply]; rfl
    have hx_sub_ne : coordX F25 (HyperellipticFF fG1max) -
        algebraMap F25 (HyperellipticFF fG1max) a ≠ 0 := by
      rw [show coordX F25 (HyperellipticFF fG1max) -
          algebraMap F25 (HyperellipticFF fG1max) a =
          polyToF F25 (HyperellipticFF fG1max) (X - C a) by simp]
      exact polyToF_ne_zero (X_sub_C_ne_zero a)
    have hx_ord : 0 < P.ord (polyToF F25 (HyperellipticFF fG1max) (X - C a)) := by
      have hsub : (x_int - algebraMap F25 P.integers a : P.integers).1 =
          polyToF F25 (HyperellipticFF fG1max) (X - C a) := by
        change coordX F25 (HyperellipticFF fG1max) -
          algebraMap F25 (HyperellipticFF fG1max) a = _
        simp
      have hne : (x_int - algebraMap F25 P.integers a : P.integers).1 ≠ 0 := by
        rwa [hsub, show polyToF F25 (HyperellipticFF fG1max) (X - C a) =
          coordX F25 (HyperellipticFF fG1max) - algebraMap F25 _ a by simp]
      have hpos := (P.residue_eq_zero_iff_ord_pos hne).mp (by
        rw [map_sub, ← Place.algebraMap_residueField, ha, sub_self])
      rwa [hsub] at hpos
    have hPr : P.restrict F25 (RatFunc F25) = Place.adicOfIrreducible (irreducible_X_sub_C a) := by
      rcases Place.eq_infty_or_exists_eq_adicOfIrreducible (P.restrict F25 (RatFunc F25)) with
        hinf | ⟨q, hq, hPq⟩
      · exact absurd (eq_placeInfty_of_restrict_eq_infty hodd (adjoin_hyperellipticY fG1max)
          (hyperellipticY_sq fG1max) P hinf) hPinf
      · rw [polyToF_eq_algebraMap, Place.ord_algebraMap_eq_of_restrict_eq hq hPq] at hx_ord
        have hqdvd : q ∣ X - C a := by
          by_contra hnd; simp [multiplicity_eq_zero_of_not_dvd hnd] at hx_ord
        rcases hqdvd with ⟨r, hr⟩
        have hu := ((irreducible_X_sub_C a).isUnit_or_isUnit hr).resolve_left hq.not_isUnit
        rw [hPq, Place.adicOfIrreducible_eq_adicOfIrreducible_iff]
        exact ⟨hu.unit, hr.symm⟩
    have hy_sub_ne : hyperellipticY fG1max - algebraMap F25 (HyperellipticFF fG1max) b ≠ 0 :=
      fun h0 ↦ by
        have hord := congrArg
          (placeInfty hodd (adjoin_hyperellipticY fG1max) (hyperellipticY_sq fG1max)).ord
          (sub_eq_zero.mp h0)
        rw [ord_placeInfty_y (g := 1) natDegree_f_g1max (adjoin_hyperellipticY fG1max)
          (hyperellipticY_sq fG1max), Place.ord_algebraMap] at hord
        norm_num at hord
    have hy_ord : 0 < P.ord (hyperellipticY fG1max - algebraMap F25 _ b) :=
      (P.residue_eq_zero_iff_ord_pos (f := y_int - algebraMap F25 P.integers b) hy_sub_ne).mp
        (by rw [map_sub, ← Place.algebraMap_residueField, hb, sub_self])
    have hdeg1 := (existsUnique_place_over_X_sub_C two_ne_zero_F25 squarefree_f_g1max hodd
      (adjoin_hyperellipticY fG1max) (hyperellipticY_sq fG1max) hab).2 P hPr hy_ord
    omega
  · have hfin : Module.finrank F25 P.ResidueField = 2 := by
      rw [← Place.degree_eq_finrank, hPdeg]
    exact no_rational_beta_f_g1max_quad hfin xbar hxrat b hsq_res

/-- **Remark 3.13** (combined algebraic and place-theoretic form): neither
`𝔽_625 \ 𝔽_25` nor any degree-two place `P` of `HyperellipticFF fG1max` admits an `𝔽_25`-rational
`y`-coordinate. -/
theorem remark_cased :
    (¬ ∃ (α : F625) (b : F25),
      α ∉ Set.range (algebraMap F25 F625) ∧ α ^ 3 + 1 = algebraMap F25 F625 (b ^ 2)) ∧
      ∀ P : Place F25 (HyperellipticFF fG1max), P.degree = 2 →
        ∃ hy : hyperellipticY fG1max ∈ P.integers,
          IsLocalRing.residue P.integers ⟨hyperellipticY fG1max, hy⟩ ∉
            Set.range (algebraMap F25 P.ResidueField) :=
  ⟨no_rational_beta_f_g1max, remark_cased_no_rational_y_residue⟩

end RemarkCaseD

/-! ### Section 7: Genus-Four Rosa–Stöhr Cone Witness (`fG4 = X^9 - X + 1` over `𝔽_3`) -/

section GenusFourConeWitness

/-- The degree-two place `P` of `y² = x⁹ - x + 1` over `𝔽_3` lying over `(αF3trig, 1)`. -/
def placeG4 : Place (ZMod 3) (HyperellipticFF fG4) :=
  quadPlace two_ne_zero_zmod3 finrank_F9_trig α_F3trig_notMem_range (g := 4) (by decide)
    squarefree_f_g4 natDegree_f_g4 interpolation_f_g4.1 interpolation_f_g4.2.1

theorem place_g4_restrict :
    placeG4.restrict (ZMod 3) (RatFunc (ZMod 3)) =
      Place.adicOfIrreducible (irreducible_minpoly_quad finrank_F9_trig αF3trig) :=
  quadPlace_restrict two_ne_zero_zmod3 finrank_F9_trig α_F3trig_notMem_range (g := 4) (by decide)
    squarefree_f_g4 natDegree_f_g4 interpolation_f_g4.1 interpolation_f_g4.2.1

theorem place_g4_ord_shiftedY :
    1 ≤ placeG4.ord
      (shiftedY finrank_F9_trig α_F3trig_notMem_range βG4 (hyperellipticY fG4)) :=
  quadPlace_ord_shiftedY two_ne_zero_zmod3 finrank_F9_trig α_F3trig_notMem_range (g := 4)
    (by decide) squarefree_f_g4 natDegree_f_g4 interpolation_f_g4.1 interpolation_f_g4.2.1

/-- The Rosa–Stöhr cone curve `C' ⊂ ℙ⁴` for `y² = x⁹ - x + 1` over `𝔽_3` (Theorem 3.5). -/
abbrev curveG4cone : Scheme :=
  coneCurve finrank_F9_trig α_F3trig_notMem_range (g := 4) natDegree_f_g4 βG4
    (adjoin_hyperellipticY fG4) (hyperellipticY_sq fG4)

/-- The cone vertex `Q' = Ψ(P⁻) = (0 : 0 : 0 : 0 : 1)` of `curveG4cone`. -/
abbrev vertexG4cone : CodimensionOnePoint curveG4cone :=
  coneVertex finrank_F9_trig α_F3trig_notMem_range (g := 4) le_rfl natDegree_f_g4 βG4
    (adjoin_hyperellipticY fG4) (hyperellipticY_sq fG4) placeG4

/-- The point at infinity `Ψ(P_∞) = (0 : 0 : 0 : 1 : 0)` of `curveG4cone`. -/
abbrev inftyG4cone : CodimensionOnePoint curveG4cone :=
  conePointOfPlace finrank_F9_trig α_F3trig_notMem_range (g := 4) le_rfl natDegree_f_g4 βG4
    (adjoin_hyperellipticY fG4) (hyperellipticY_sq fG4)
    (placeInfty (odd_of_eq_two_mul_add_one (g := 4) natDegree_f_g4)
      (adjoin_hyperellipticY fG4) (hyperellipticY_sq fG4))

/-- Explicit Rosa–Stöhr normal form equation `(x² + 1) Y² + 2 Y - (x⁷ - x⁵ + x³ - x) = 0` for
`fG4 = X^9 - X + 1` over `𝔽_3`. -/
theorem witness_g4cone_equation :
    let F := HyperellipticFF fG4
    let x := coordX (ZMod 3) F
    let Y := coneY finrank_F9_trig α_F3trig_notMem_range βG4 (hyperellipticY fG4)
    (x ^ 2 + 1) * Y ^ 2 + 2 * Y - (x ^ 7 - x ^ 5 + x ^ 3 - x) = 0 := by
  intro F x Y
  obtain ⟨hβ, -, hmin, -, -, hlam, hquot⟩ := interpolation_f_g4
  have hRS := rosaStohr_equation finrank_F9_trig α_F3trig_notMem_range hβ (hyperellipticY_sq fG4)
  have hu : polyToF (ZMod 3) F (minpoly (ZMod 3) αF3trig) = x ^ 2 + 1 := by
    rw [hmin, polyF9_trig_def]; simp [x]
  rw [hu, hlam, hquot] at hRS
  simp only [map_add, map_sub, map_pow, map_one, polyToF_X, mul_one] at hRS
  exact hRS

/-- **Genus-four Rosa–Stöhr cone witness** (joint non-vacuity of Theorem 3.5):
on the genuine genus-four curve `y² = x⁹ - x + 1` over `𝔽_3` with `(αF3trig, 1)`, the projective
cone curve `curveG4cone ⊂ ℙ⁴` satisfies every conclusion of Theorem 3.5: normalization is an
isomorphism away from `vertexG4cone`, `Sing C' = {vertexG4cone}` is a single non-split node,
`g = 4`, `π = 5`, `#C'(𝔽_3) = 8 = #C̃(𝔽_3) + 1`, `C'` is Gorenstein with conductor `𝔪_{P⁻}` and
Maroni invariant zero, and the cone rulings cut out a `g¹_3` with local degrees `2` at
`inftyG4cone`, `1` at `vertexG4cone`, `0` elsewhere, and unique base point `vertexG4cone`. -/
theorem witness_g4cone :
    let hodd := odd_of_eq_two_mul_add_one (g := 4) natDegree_f_g4
    let hF := isFunctionField_of_oddModel hodd (adjoin_hyperellipticY fG4) (hyperellipticY_sq fG4)
    let _ : curveG4cone.IsCurveOver (ZMod 3) :=
      isCurveOver_coneCurve finrank_F9_trig α_F3trig_notMem_range (g := 4) le_rfl natDegree_f_g4
        βG4 (adjoin_hyperellipticY fG4) (hyperellipticY_sq fG4)
    let Pconj := conjugatePlace hodd (adjoin_hyperellipticY fG4) (hyperellipticY_sq fG4) placeG4
    let hs0 : coneTuple finrank_F9_trig α_F3trig_notMem_range 4 βG4 (hyperellipticY fG4) 0 ≠ 0 :=
      by rw [coneTuple_zero finrank_F9_trig α_F3trig_notMem_range (by decide)]; exact one_ne_zero
    let eC := imageCurveFunctionFieldEquiv hF (coordX_ne_zero (k := ZMod 3)) transcendental_coordX
      (coneTuple finrank_F9_trig α_F3trig_notMem_range 4 βG4 (hyperellipticY fG4)) hs0 hs0
      (cone_birational_chart0 finrank_F9_trig α_F3trig_notMem_range (g := 4) le_rfl βG4
        (adjoin_hyperellipticY fG4))
    have hcl : IsClosed ({(vertexG4cone : curveG4cone)} : Set curveG4cone) :=
      TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one
        (Scheme.IsCurveOver.coheight_le_one (k := ZMod 3)) vertexG4cone.2
    IsIso ((toConeCurve finrank_F9_trig α_F3trig_notMem_range (g := 4) natDegree_f_g4 βG4
          (adjoin_hyperellipticY fG4) (hyperellipticY_sq fG4)) ∣_
        (⟨{(vertexG4cone : curveG4cone)}ᶜ, hcl.isOpen_compl⟩ : curveG4cone.Opens)) ∧
      IsNonSplitSingularity (ZMod 3) curveG4cone vertexG4cone ∧
      branches (ZMod 3) curveG4cone vertexG4cone = {Pconj.map eC.symm} ∧
      singularLocus (ZMod 3) curveG4cone = {vertexG4cone} ∧
      geometricGenus (ZMod 3) curveG4cone = 4 ∧
      arithmeticGenus (ZMod 3) curveG4cone = 5 ∧
      (curveG4cone ↘ Spec (.of (ZMod 3))).numberOfRationalPoints (ZMod 3) = 8 ∧
      (curveG4cone ↘ Spec (.of (ZMod 3))).numberOfRationalPoints (ZMod 3) =
        Nat.card {R : Place (ZMod 3) (HyperellipticFF fG4) | R.degree = 1} + 1 ∧
      (∀ Q : CodimensionOnePoint curveG4cone, IsGorensteinPoint (ZMod 3) curveG4cone Q) ∧
      (∀ a : integralClosureLocal (ZMod 3) curveG4cone vertexG4cone,
        a ∈ conductorSubmodule (ZMod 3) curveG4cone vertexG4cone ↔
          eC a.1 = 0 ∨ 1 ≤ Pconj.ord (eC a.1)) ∧
      pencilStalkLocalDeg (ZMod 3) curveG4cone (eC.symm (coordX (ZMod 3) _)) inftyG4cone = 2 ∧
      pencilStalkLocalDeg (ZMod 3) curveG4cone (eC.symm (coordX (ZMod 3) _)) vertexG4cone = 1 ∧
      (∀ Q : CodimensionOnePoint curveG4cone, Q ≠ inftyG4cone → Q ≠ vertexG4cone →
        pencilStalkLocalDeg (ZMod 3) curveG4cone (eC.symm (coordX (ZMod 3) _)) Q = 0) ∧
      (∀ Q : CodimensionOnePoint curveG4cone,
        IsPrincipalPencilStalk (ZMod 3) curveG4cone (eC.symm (coordX (ZMod 3) _)) Q ↔
          Q ≠ vertexG4cone) ∧
      maroniInvariant (ZMod 3) (riemannRochSpace
        (((4 : ℤ) - 1) • Divisor.poles hF (Units.mk0 (coordX (ZMod 3) _) (coordX_ne_zero)) +
          WeilDivisor.ofPoint Pconj)) (coordX (ZMod 3) _) = 0 := by
  intro hodd hF _ Pconj hs0 eC hcl
  obtain ⟨hiso, hns, hbr, hsing, hgeom, harith, hpts, -, hgor, hcond, hdeg2, hdeg1, hdeg0, hprin,
      hmar⟩ :=
    theorem_cone finrank_F9_trig α_F3trig_notMem_range (g := 4) le_rfl natDegree_f_g4 βG4
      (adjoin_hyperellipticY fG4) (hyperellipticY_sq fG4) two_ne_zero_zmod3 squarefree_f_g4
      interpolation_f_g4.1 interpolation_f_g4.2.1 place_g4_restrict place_g4_ord_shiftedY
  exact ⟨hiso, hns, hbr, hsing, hgeom, harith, by rw [hpts, natCard_rationalPlaces_f_g4], hpts,
    hgor, hcond, hdeg2, hdeg1, hdeg0, hprin, hmar⟩

end GenusFourConeWitness

attribute [nolint defsWithUnderscore] quadPlace placeG1max curveG1max nodeG1max curveG1cusp
  nodeG1cusp cuspG1cusp placeG2max curveG2max nodeG2max placeF3trig curveG2twonodes
  nodeQG2twonodes nodeQConjG2twonodes placeG4 curveG4cone vertexG4cone inftyG4cone
end Papers.arxiv_2609_22557
