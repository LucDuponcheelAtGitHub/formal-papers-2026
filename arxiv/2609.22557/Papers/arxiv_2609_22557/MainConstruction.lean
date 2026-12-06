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

public import Papers.arxiv_2609_22557.MainModel

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.RatFunc.Transcendental

/-!
# Singular Locus, Point Counts, Maximality, and Standard Functions (Theorem 3.3 & Corollary 4.5)

This module completes the formalization of Section 3.2 (Theorem 3.3)
and Corollary 4.5 of Hilario, Salomão, and Martins
(arXiv:2609.22557v3), building on `Papers.arxiv_2609_22557.MainModel` (publicly re-exported):
fibers and local rings at `Q`, `Q⁻`, and `Q_∞`, the ordinary cusp at `Q_∞` for `g = 1` and value
semigroup bounds for `g ≥ 4` (Theorem 3.3(e)), the exact singular locus, arithmetic genus, and
rational point count (Theorem 3.3(c)–(d)), Aubry–Perret maximality (Theorem 3.3(f)), and local
regularity of `(x, y, u)` at the non-split nodes (Corollary 4.5).

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial TauCeti TauCeti.AlgebraicGeometry
open scoped IntermediateField

namespace Papers.arxiv_2609_22557

universe u u₂

section MainCurveAnalysis

variable {k F : Type u} {k₂ : Type u₂} [Field k] [Finite k] [Field k₂] [Algebra k k₂]
  [Field F] [Algebra (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
  (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
  {g : ℕ} {f : k[X]} (hdeg : f.natDegree = 2 * g + 1) (β : k₂) {y : F}
  (hgen : (RatFunc k)⟮y⟯ = ⊤)
  (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))

section WithPlaceP

variable [FiniteDimensional (RatFunc k) F] {P : Place k F}
  (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))

include hP in
theorem pointQ_ne_pointQInfty :
    pointQ hfin hα hdeg β hgen hy P ≠ pointQInfty hfin hα hdeg β hgen hy := fun h ↦
  ne_placeInfty_of_restrict_eq_minpoly hfin (odd_of_eq_two_mul_add_one hdeg) hgen hy hP
    ((mainPointOfPlace_eq_pointQInfty_iff hfin hα hdeg β hgen hy P).mp h)

include hP in
theorem pointQConj_ne_pointQInfty :
    pointQConj hfin hα hdeg β hgen hy P ≠ pointQInfty hfin hα hdeg β hgen hy := fun h ↦
  conjugate_ne_placeInfty hfin (odd_of_eq_two_mul_add_one hdeg) hgen hy hP
    ((mainPointOfPlace_eq_pointQInfty_iff hfin hα hdeg β hgen hy _).mp h)

variable (h2 : (2 : k) ≠ 0) (hg : 1 ≤ g) (hf : Squarefree f)
  (hβ : β ^ 2 = Polynomial.aeval α f) (hfα : Polynomial.aeval α f ≠ 0)

include hα hP h2 hg hf hβ hfα in
/-- Every affine place `R ∉ {P, P⁻, P_∞}` has `R.ord (φ(x)) = 0`. -/
theorem ord_u_eq_zero_of_ne_places {R : Place k F}
    (hRinf : R ≠ placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy)
    (hRP : R ≠ P) (hRP' : R ≠ conjugatePlace (odd_of_eq_two_mul_add_one hdeg) hgen hy P) :
    R.ord (polyToF k F (minpoly k α)) = 0 := by
  have hodd := odd_of_eq_two_mul_add_one hdeg
  have hnn := ord_polyToF_nonneg_of_ne_placeInfty hodd hgen hy hRinf (minpoly k α)
  by_contra hne0
  rcases Place.eq_infty_or_exists_eq_adicOfIrreducible (R.restrict k (RatFunc k)) with
    hinf | ⟨q, hq, hRq⟩
  · exact hRinf (eq_placeInfty_of_restrict_eq_infty hodd hgen hy R hinf)
  have hpos : 0 < R.ord (polyToF k F (minpoly k α)) := by omega
  rw [polyToF_eq_algebraMap, Place.ord_algebraMap_eq_of_restrict_eq hq hRq] at hpos
  have hqdvd : q ∣ minpoly k α := by
    by_contra hndvd; rw [multiplicity_eq_zero_of_not_dvd hndvd] at hpos; simp at hpos
  have hRmin : R.restrict k (RatFunc k) =
      Place.adicOfIrreducible (irreducible_minpoly_quad hfin α) := by
    rw [hRq, Place.adicOfIrreducible_eq_adicOfIrreducible_iff]
    rcases hqdvd with ⟨r, hr⟩
    have hu := ((irreducible_minpoly_quad hfin α).isUnit_or_isUnit hr).resolve_left hq.not_isUnit
    exact ⟨hu.unit, hr.symm⟩
  rcases (degree_eq_two_and_fibre_over_minpoly h2 hfin hα hg hf hdeg hβ hfα hgen hy hP).2 R hRmin
    with rfl | rfl
  · exact hRP rfl
  · exact hRP' rfl

variable (ht : 1 ≤ P.ord (shiftedY hfin hα β y))
include hP h2 hg hf hβ hfα ht

/-- `P` is the unique place of `F / k` mapping to `Q = Φ(P)`. -/
theorem mainPointOfPlace_eq_pointQ_iff (R : Place k F) :
    mainPointOfPlace hfin hα hdeg β hgen hy R = pointQ hfin hα hdeg β hgen hy P ↔ R = P := by
  refine ⟨fun hEq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hodd := odd_of_eq_two_mul_add_one hdeg
  have hPinf := ne_placeInfty_of_restrict_eq_minpoly hfin hodd hgen hy hP
  have hQ3 := (mainPointOfPlace_mem_chartOpen3_iff hfin hα hdeg β hgen hy P).mpr hPinf
  have hRinf := (mainPointOfPlace_mem_chartOpen3_iff hfin hα hdeg β hgen hy R).mp (hEq ▸ hQ3)
  obtain ⟨hu_ch, _, ht_ch⟩ := u_w_t_mem_chartSubalgebra3 (y := y) hfin hα β
  have hu_pos : 0 < R.ord (polyToF k F (minpoly k α)) :=
    (ord_pos_iff_of_mainPointOfPlace_eq hfin hα hdeg β hgen hy hEq
      (mem_stalkSubalgebra_of_chartSubalgebra hfin hα hdeg β hgen hy
        (mainTuple_three_ne_zero hfin hα β y) hQ3 hu_ch)).mp
      (by rw [ord_polyToF_minpoly_eq_one hfin hodd hgen hy hP h2 hf hfα]; norm_num)
  have ht_pos : 0 < R.ord (shiftedY hfin hα β y) :=
    (ord_pos_iff_of_mainPointOfPlace_eq hfin hα hdeg β hgen hy hEq
      (mem_stalkSubalgebra_of_chartSubalgebra hfin hα hdeg β hgen hy
        (mainTuple_three_ne_zero hfin hα β y) hQ3 ht_ch)).mp (by omega)
  by_contra hRP
  have hRP' : R = conjugatePlace hodd hgen hy P := by
    by_contra hne'
    have := ord_u_eq_zero_of_ne_places hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα hRinf hRP hne'
    omega
  rw [hRP', ord_shiftedY_conjugatePlace_eq_zero h2 hfin hα hg hf hdeg hβ hfα hgen hy hP ht]
    at ht_pos
  omega

/-- `Q`, `Q⁻`, and `Q_∞` are pairwise distinct points of `mainCurve`. -/
theorem pointQ_ne_pointQConj :
    pointQ hfin hα hdeg β hgen hy P ≠ pointQConj hfin hα hdeg β hgen hy P := fun h ↦ by
  exact (place_ne_conjugatePlace h2 hfin hα hg hf hdeg hβ hfα hgen hy hP).symm
    ((mainPointOfPlace_eq_pointQ_iff hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht _).mp h.symm)

/-- `P⁻` is the unique place of `F / k` mapping to `Q⁻ = Φ(P⁻)`. -/
theorem mainPointOfPlace_eq_pointQConj_iff (R : Place k F) :
    mainPointOfPlace hfin hα hdeg β hgen hy R = pointQConj hfin hα hdeg β hgen hy P ↔
      R = conjugatePlace (odd_of_eq_two_mul_add_one hdeg) hgen hy P := by
  refine ⟨fun hEq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hodd := odd_of_eq_two_mul_add_one hdeg
  set P' := conjugatePlace hodd hgen hy P
  have hP'r : P'.restrict k (RatFunc k) =
      Place.adicOfIrreducible (irreducible_minpoly_quad hfin α) := by
    rw [restrict_conjugatePlace, hP]
  have hQ'3 := (mainPointOfPlace_mem_chartOpen3_iff hfin hα hdeg β hgen hy P').mpr
    (conjugate_ne_placeInfty hfin hodd hgen hy hP)
  have hRinf := (mainPointOfPlace_mem_chartOpen3_iff hfin hα hdeg β hgen hy R).mp (hEq ▸ hQ'3)
  obtain ⟨hu_ch, _, _⟩ := u_w_t_mem_chartSubalgebra3 (y := y) hfin hα β
  have hu_pos : 0 < R.ord (polyToF k F (minpoly k α)) :=
    (ord_pos_iff_of_mainPointOfPlace_eq hfin hα hdeg β hgen hy hEq
      (mem_stalkSubalgebra_of_chartSubalgebra hfin hα hdeg β hgen hy
        (mainTuple_three_ne_zero hfin hα β y) hQ'3 hu_ch)).mp
      (by rw [ord_polyToF_minpoly_eq_one hfin hodd hgen hy hP'r h2 hf hfα]; norm_num)
  by_contra hne'
  have hRP : R ≠ P := fun h ↦ pointQ_ne_pointQConj hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht
    (h ▸ hEq)
  have := ord_u_eq_zero_of_ne_places hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα hRinf hRP hne'
  omega

/-- The residue of `t = y - λ(x)` at `P⁻` is `residueFieldEquivConjugate (-2 * β)`. -/
theorem residue_shiftedY_conjugate :
    have hodd := odd_of_eq_two_mul_add_one hdeg
    have hPdeg := (degree_eq_two_and_fibre_over_minpoly h2 hfin hα hg hf hdeg hβ hfα hgen hy hP).1
    IsLocalRing.residue (conjugatePlace hodd hgen hy P).integers
        ⟨shiftedY hfin hα β y, (shiftedY_def hfin hα β y).symm ▸ sub_mem
          (y_mem_integers_of_ne_placeInfty hodd hgen hy
            (conjugate_ne_placeInfty hfin hodd hgen hy hP))
          (polyToF_mem_integers_of_ne_placeInfty hodd hgen hy
            (conjugate_ne_placeInfty hfin hodd hgen hy hP) (interpPoly hfin hα β))⟩ =
      residueFieldEquivConjugate hfin hodd hgen hy hα hP hPdeg (-2 * β) := by
  intro hodd hPdeg
  set P' := conjugatePlace hodd hgen hy P
  set e' := residueFieldEquivConjugate hfin hodd hgen hy hα hP hPdeg
  have hP'inf := conjugate_ne_placeInfty hfin hodd hgen hy hP
  have hxint := coordX_mem_integers_of_ne_placeInfty hodd hgen hy hP'inf
  have hlam_res : IsLocalRing.residue P'.integers
      ⟨polyToF k F (interpPoly hfin hα β),
        polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hP'inf _⟩ = e' β := by
    have h1 : (⟨polyToF k F (interpPoly hfin hα β),
        polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hP'inf _⟩ : P'.integers) =
        Polynomial.aeval (⟨coordX k F, hxint⟩ : P'.integers) (interpPoly hfin hα β) :=
      Subtype.ext (by dsimp only; rw [polyToF_apply, Place.coe_aeval_integers])
    rw [h1, Place.residue_aeval, ← residueFieldEquivConjugate_alpha hfin hodd hgen hy hα hP hPdeg,
      Polynomial.aeval_algHom_apply, aeval_interpPoly]
  rw [show (⟨shiftedY hfin hα β y, _⟩ : P'.integers) =
      ⟨y, y_mem_integers_of_ne_placeInfty hodd hgen hy hP'inf⟩ -
        ⟨polyToF k F (interpPoly hfin hα β),
          polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hP'inf _⟩ from
      Subtype.ext (shiftedY_def _ _ _ _),
    map_sub, ← residueFieldEquivConjugate_neg_beta hfin hodd hgen hy hα hP hPdeg ht, hlam_res,
    show (-2 : k₂) * β = -β - β by ring, map_sub]

/-- **Step 7 at `Q`**: `𝒪_{C,Q} = k + 𝔪_P`, so `Q = Φ(P)` is a non-split node with branch `P`. -/
theorem stalkSubalgebra_pointQ_eq :
    stalkSubalgebra (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
        (coordX_ne_zero (k := k) (F := F)) (transcendental_coordX (k := k) (F := F))
        (mainTuple hfin hα β y) 3
        (pointQ hfin hα hdeg β hgen hy P : mainCurve hfin hα hdeg β hgen hy) =
      nonSplitNodeSubalgebra P := by
  have hodd := odd_of_eq_two_mul_add_one hdeg; have hF := isFunctionField_of_oddModel hodd hgen hy
  have hPdeg := (degree_eq_two_and_fibre_over_minpoly h2 hfin hα hg hf hdeg hβ hfα hgen hy hP).1
  have hPinf := ne_placeInfty_of_restrict_eq_minpoly hfin hodd hgen hy hP
  have hQ3 := (mainPointOfPlace_mem_chartOpen3_iff hfin hα hdeg β hgen hy P).mpr hPinf
  have hQv := (mainPointOfPlace_val hfin hα hdeg β hgen hy P).symm
  have huord := ord_polyToF_minpoly_eq_one hfin hodd hgen hy hP h2 hf hfα
  obtain ⟨hu_ch, hw_ch, _⟩ := u_w_t_mem_chartSubalgebra3 (y := y) hfin hα β
  have hle : stalkSubalgebra hF (coordX_ne_zero (k := k) (F := F))
      (transcendental_coordX (k := k) (F := F)) (mainTuple hfin hα β y) 3
      (pointQ hfin hα hdeg β hgen hy P : mainCurve hfin hα hdeg β hgen hy) ≤
      nonSplitNodeSubalgebra P := fun z hz ↦ by
    obtain ⟨a, ha, b, hb, hb0, hbord, rfl⟩ := (mem_stalkSubalgebra_iff_exists_div _ _ _ _
      (mainTuple_three_ne_zero hfin hα β y) (mainTuple_three_ne_zero hfin hα β y) hQ3 hQv z).mp hz
    rw [chartSubalgebra_def] at ha hb
    refine (mem_nonSplitNodeSubalgebra_iff_exists_const P (a / b)).mpr ?_
    obtain ⟨c, hc⟩ := exists_const_sub_ord_ge_of_generators_ord_ge P (m := 1) le_rfl
      (S := Set.range fun j : Fin 3 ↦
        mainTuple hfin hα β y ((3 : Fin 4).succAbove j) / mainTuple hfin hα β y 3)
      (fun g ⟨j, hj⟩ _ ↦ by
        subst hj; dsimp only; rw [mainTuple_three, div_one]; fin_cases j
        · change (1 : ℤ) ≤ P.ord (mainTuple hfin hα β y ((3 : Fin 4).succAbove 0))
          rw [show (3 : Fin 4).succAbove 0 = 0 by decide, mainTuple_zero, huord]
        · change (1 : ℤ) ≤ P.ord (mainTuple hfin hα β y ((3 : Fin 4).succAbove 1))
          rw [show (3 : Fin 4).succAbove 1 = 1 by decide, mainTuple_one,
            P.ord_mul coordX_ne_zero (polyToF_ne_zero (irreducible_minpoly_quad hfin α).ne_zero),
            huord]
          have := P.mem_integers_iff_ord_nonneg.mp
            (coordX_mem_integers_of_ne_placeInfty hodd hgen hy hPinf)
          omega
        · change (1 : ℤ) ≤ P.ord (mainTuple hfin hα β y ((3 : Fin 4).succAbove 2))
          rw [show (3 : Fin 4).succAbove 2 = 2 by decide, mainTuple_two]; exact ht)
      ha hb hb0 hbord
    exact ⟨c, hc.imp_right fun h ↦ by omega⟩
  have hcond := exists_conductor_stalkSubalgebra_of_unibranch hF (coordX_ne_zero (k := k) (F := F))
    (transcendental_coordX (k := k) (F := F)) (mainTuple hfin hα β y)
    (mainTuple_three_ne_zero hfin hα β y) (mainTuple_three_ne_zero hfin hα β y)
    (mainTuple_birational_chart3 hfin hα β hgen) hQ3 hQv fun p' hp' ↦
    (twoChartModel.equivPlace (transcendental_coordX (k := k) (F := F))).injective (by
      rw [Equiv.apply_symm_apply]
      refine (mainPointOfPlace_eq_pointQ_iff hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht _).mp
        (Subtype.ext ?_)
      rw [mainPointOfPlace_val, Equiv.symm_apply_apply]; exact hp')
  have hwu : (coordX k F * polyToF k F (minpoly k α)) / polyToF k F (minpoly k α) = coordX k F :=
    mul_div_cancel_right₀ _ (polyToF_ne_zero (irreducible_minpoly_quad hfin α).ne_zero)
  exact eq_constants_add_maxIdeal_of_uniformizer_and_nonrational_ratio P _ hPdeg hle hcond
    (mem_stalkSubalgebra_of_chartSubalgebra hfin hα hdeg β hgen hy
      (mainTuple_three_ne_zero hfin hα β y) hQ3 hu_ch) huord
    (mem_stalkSubalgebra_of_chartSubalgebra hfin hα hdeg β hgen hy
      (mainTuple_three_ne_zero hfin hα β y) hQ3 hw_ch)
    (hwu.symm ▸ coordX_mem_integers_of_ne_placeInfty hodd hgen hy hPinf)
    (by
      convert residue_coordX_notMem_range hfin hodd hgen hy hα hP hPdeg using 2
      exact congrArg (IsLocalRing.residue P.integers) (Subtype.ext hwu))

theorem isNonSplitSingularity_pointQ :
    let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα hdeg β hgen hy
    IsNonSplitSingularity k (mainCurve hfin hα hdeg β hgen hy)
      (pointQ hfin hα hdeg β hgen hy P) := by
  intro _
  exact isNonSplitSingularity_of_stalkSubalgebra_eq_nonSplitNodeSubalgebra hfin hα hdeg β hgen hy P
    (fun R hR ↦
      (mainPointOfPlace_eq_pointQ_iff hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht R).mp hR)
    (degree_eq_two_and_fibre_over_minpoly h2 hfin hα hg hf hdeg hβ hfα hgen hy hP).1
    (stalkSubalgebra_pointQ_eq hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht)

/-- When `β ∉ k`, `Q⁻ = Φ(P⁻)` is a smooth point of `mainCurve` (`δ_{Q⁻} = 0`). -/
theorem singularityDegree_pointQConj_eq_zero (hβnot : β ∉ Set.range (algebraMap k k₂)) :
    let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα hdeg β hgen hy
    singularityDegree k (mainCurve hfin hα hdeg β hgen hy)
      (pointQConj hfin hα hdeg β hgen hy P) = 0 := by
  intro _
  have hodd := odd_of_eq_two_mul_add_one hdeg; have hF := isFunctionField_of_oddModel hodd hgen hy
  set P' := conjugatePlace hodd hgen hy P
  have hPdeg := (degree_eq_two_and_fibre_over_minpoly h2 hfin hα hg hf hdeg hβ hfα hgen hy hP).1
  have hP'r : P'.restrict k (RatFunc k) =
      Place.adicOfIrreducible (irreducible_minpoly_quad hfin α) := by
    rw [restrict_conjugatePlace, hP]
  have hQ'3 := (mainPointOfPlace_mem_chartOpen3_iff hfin hα hdeg β hgen hy P').mpr
    (conjugate_ne_placeInfty hfin hodd hgen hy hP)
  have hQ'v := (mainPointOfPlace_val hfin hα hdeg β hgen hy P').symm
  obtain ⟨hu_ch, _, ht_ch⟩ := u_w_t_mem_chartSubalgebra3 (y := y) hfin hα β
  set S := stalkSubalgebra hF (coordX_ne_zero (k := k) (F := F))
    (transcendental_coordX (k := k) (F := F)) (mainTuple hfin hα β y) 3
    (pointQConj hfin hα hdeg β hgen hy P : mainCurve hfin hα hdeg β hgen hy)
  have hSP : ∀ r ∈ S, r ∈ P'.integers := fun _ hr ↦
    stalkSubalgebra_le_integers _ _ _ _ _ hQ'v hr
  have hcond := exists_conductor_stalkSubalgebra_of_unibranch hF (coordX_ne_zero (k := k) (F := F))
    (transcendental_coordX (k := k) (F := F)) (mainTuple hfin hα β y)
    (mainTuple_three_ne_zero hfin hα β y) (mainTuple_three_ne_zero hfin hα β y)
    (mainTuple_birational_chart3 hfin hα β hgen) hQ'3 hQ'v fun p' hp' ↦
    (twoChartModel.equivPlace (transcendental_coordX (k := k) (F := F))).injective (by
      rw [Equiv.apply_symm_apply]
      refine (mainPointOfPlace_eq_pointQConj_iff hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht _).mp
        (Subtype.ext ?_)
      rw [mainPointOfPlace_val, Equiv.symm_apply_apply]; exact hp')
  have huS : polyToF k F (minpoly k α) ∈ S := mem_stalkSubalgebra_of_chartSubalgebra hfin hα hdeg β
    hgen hy (mainTuple_three_ne_zero hfin hα β y) hQ'3 hu_ch
  have htS : shiftedY hfin hα β y ∈ S := mem_stalkSubalgebra_of_chartSubalgebra hfin hα hdeg β
    hgen hy (mainTuple_three_ne_zero hfin hα β y) hQ'3 ht_ch
  have hres_t_not : IsLocalRing.residue P'.integers ⟨shiftedY hfin hα β y, hSP _ htS⟩ ∉
      Set.range (algebraMap k P'.ResidueField) := by
    rintro ⟨c, hc⟩
    have hres := residue_shiftedY_conjugate hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht
    set e' := residueFieldEquivConjugate hfin hodd hgen hy hα hP hPdeg
    have heq' : e' (algebraMap k k₂ c) = e' (-2 * β) := (e'.commutes c).trans (hc.trans hres)
    have h2k2 : (-2 : k₂) ≠ 0 := neg_ne_zero.mpr fun h ↦
      h2 ((algebraMap k k₂).injective (by rw [map_ofNat, map_zero]; exact h))
    refine hβnot ⟨c / (-2), ?_⟩
    have h1 := e'.injective heq'
    rw [map_div₀, map_neg, map_ofNat]
    exact (div_eq_iff h2k2).mpr (by linear_combination h1)
  have hres_surj : ∀ w : P'.ResidueField,
      ∃ r, ∃ hr : r ∈ S, IsLocalRing.residue P'.integers ⟨r, hSP r hr⟩ = w := by
    let tbar : P'.ResidueField := IsLocalRing.residue P'.integers ⟨shiftedY hfin hα β y, hSP _ htS⟩
    have hlin : LinearIndependent k ![((1 : P'.ResidueField)), tbar] := by
      rw [Fintype.linearIndependent_iff]; intro c hc i
      have hsum : algebraMap k P'.ResidueField (c 0) +
          algebraMap k P'.ResidueField (c 1) * tbar = 0 := by
        simpa [Fin.sum_univ_two, Algebra.smul_def] using hc
      have hc1 : c 1 = 0 := by_contra fun h1 ↦ hres_t_not ⟨-(c 0 / c 1), by
        have h1' : algebraMap k P'.ResidueField (c 1) ≠ 0 := (_root_.map_ne_zero _).mpr h1
        rw [map_neg, map_div₀]; field_simp [h1']; linear_combination -hsum⟩
      have hc0 : c 0 = 0 := (algebraMap k P'.ResidueField).injective (by simpa [hc1] using hsum)
      fin_cases i <;> assumption
    have hfinP' : Module.finrank k P'.ResidueField = 2 := by
      rw [← P'.degree_eq_finrank, degree_conjugatePlace, hPdeg]
    have : FiniteDimensional k P'.ResidueField :=
      Module.finite_of_finrank_pos (by rw [hfinP']; omega)
    have hspan : Submodule.span k (Set.range ![((1 : P'.ResidueField)), tbar]) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hlin, Fintype.card_fin, hfinP'])
    intro w
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k (x := w)).mp
      (hspan.symm ▸ Submodule.mem_top)
    refine ⟨algebraMap k F (c 0) + algebraMap k F (c 1) * shiftedY hfin hα β y,
      add_mem (S.algebraMap_mem _) (mul_mem (S.algebraMap_mem _) htS), ?_⟩
    rw [show (⟨algebraMap k F (c 0) + algebraMap k F (c 1) * shiftedY hfin hα β y, _⟩ :
          P'.integers) =
        algebraMap k P'.integers (c 0) +
          algebraMap k P'.integers (c 1) * ⟨shiftedY hfin hα β y, hSP _ htS⟩
        from Subtype.ext rfl, map_add, map_mul, ← hc, Fin.sum_univ_two]
    simp [Algebra.smul_def, tbar]; rfl
  exact singularityDegree_eq_zero_of_stalkSubalgebra_eq_integers hfin hα hdeg β hgen hy P'
    (eq_integers_of_uniformizer_and_residue_surj P' S hSP hcond hres_surj
      ⟨_, huS, ord_polyToF_minpoly_eq_one hfin hodd hgen hy hP'r h2 hf hfα⟩)

/-- When `β ∈ k`, `𝒪_{C,Q⁻} = k + 𝔪_{P⁻}`, so `Q⁻ = Φ(P⁻)` is a non-split node with branch `P⁻`. -/
theorem stalkSubalgebra_pointQConj_eq (hβmem : β ∈ Set.range (algebraMap k k₂)) :
    stalkSubalgebra (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
        (coordX_ne_zero (k := k) (F := F)) (transcendental_coordX (k := k) (F := F))
        (mainTuple hfin hα β y) 3
        (pointQConj hfin hα hdeg β hgen hy P : mainCurve hfin hα hdeg β hgen hy) =
      nonSplitNodeSubalgebra (conjugatePlace (odd_of_eq_two_mul_add_one hdeg) hgen hy P) := by
  have hodd := odd_of_eq_two_mul_add_one hdeg; have hF := isFunctionField_of_oddModel hodd hgen hy
  set P' := conjugatePlace hodd hgen hy P
  have hPdeg := (degree_eq_two_and_fibre_over_minpoly h2 hfin hα hg hf hdeg hβ hfα hgen hy hP).1
  have hP'deg : P'.degree = 2 := by rw [degree_conjugatePlace, hPdeg]
  have hP'r : P'.restrict k (RatFunc k) =
      Place.adicOfIrreducible (irreducible_minpoly_quad hfin α) := by
    rw [restrict_conjugatePlace, hP]
  have hP'inf := conjugate_ne_placeInfty hfin hodd hgen hy hP
  have hQ'3 := (mainPointOfPlace_mem_chartOpen3_iff hfin hα hdeg β hgen hy P').mpr hP'inf
  have hQ'v := (mainPointOfPlace_val hfin hα hdeg β hgen hy P').symm
  have huord := ord_polyToF_minpoly_eq_one hfin hodd hgen hy hP'r h2 hf hfα
  obtain ⟨hu_ch, hw_ch, _⟩ := u_w_t_mem_chartSubalgebra3 (y := y) hfin hα β
  obtain ⟨b, hb⟩ := hβmem
  have ht_shift_ord : shiftedY hfin hα β y + algebraMap k F (2 * b) = 0 ∨
      1 ≤ P'.ord (shiftedY hfin hα β y + algebraMap k F (2 * b)) := by
    by_cases h0 : shiftedY hfin hα β y + algebraMap k F (2 * b) = 0; · exact Or.inl h0
    · right
      have htint : shiftedY hfin hα β y ∈ P'.integers :=
        (shiftedY_def hfin hα β y).symm ▸ sub_mem
          (y_mem_integers_of_ne_placeInfty hodd hgen hy hP'inf)
          (polyToF_mem_integers_of_ne_placeInfty hodd hgen hy hP'inf (interpPoly hfin hα β))
      have hint : shiftedY hfin hα β y + algebraMap k F (2 * b) ∈ P'.integers :=
        add_mem htint (P'.algebraMap_mem_integers _)
      have hres0 : IsLocalRing.residue P'.integers ⟨_, hint⟩ = 0 := by
        rw [show (⟨shiftedY hfin hα β y + algebraMap k F (2 * b), hint⟩ : P'.integers) =
            ⟨shiftedY hfin hα β y, htint⟩ + algebraMap k P'.integers (2 * b) from Subtype.ext rfl,
          map_add, residue_shiftedY_conjugate hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht]
        set e' := residueFieldEquivConjugate hfin hodd hgen hy hα hP hPdeg
        change e' (-2 * β) + algebraMap k P'.ResidueField (2 * b) = 0
        rw [← e'.commutes (2 * b), ← map_add, map_mul, map_ofNat, hb,
          show (-2 : k₂) * β + 2 * β = 0 by ring, map_zero]
      have hpos := (P'.residue_eq_zero_iff_ord_pos h0).mp hres0
      dsimp only at hpos; omega
  have hle : stalkSubalgebra hF (coordX_ne_zero (k := k) (F := F))
      (transcendental_coordX (k := k) (F := F)) (mainTuple hfin hα β y) 3
      (pointQConj hfin hα hdeg β hgen hy P : mainCurve hfin hα hdeg β hgen hy) ≤
      nonSplitNodeSubalgebra P' := fun z hz ↦ by
    obtain ⟨a, ha, d, hd, hd0, hdord, rfl⟩ := (mem_stalkSubalgebra_iff_exists_div _ _ _ _
      (mainTuple_three_ne_zero hfin hα β y) (mainTuple_three_ne_zero hfin hα β y) hQ'3 hQ'v z).mp
      hz
    let G : Set F := {polyToF k F (minpoly k α), coordX k F * polyToF k F (minpoly k α),
      shiftedY hfin hα β y + algebraMap k F (2 * b)}
    have hch_le : chartSubalgebra (k := k) (mainTuple hfin hα β y) 3 ≤ Algebra.adjoin k G := by
      rw [chartSubalgebra_def, Algebra.adjoin_le_iff]; rintro _ ⟨j, rfl⟩
      dsimp only; rw [mainTuple_three, div_one]; fin_cases j
      · change mainTuple hfin hα β y ((3 : Fin 4).succAbove 0) ∈ Algebra.adjoin k G
        rw [show (3 : Fin 4).succAbove 0 = 0 by decide, mainTuple_zero]
        exact Algebra.subset_adjoin (by simp [G])
      · change mainTuple hfin hα β y ((3 : Fin 4).succAbove 1) ∈ Algebra.adjoin k G
        rw [show (3 : Fin 4).succAbove 1 = 1 by decide, mainTuple_one]
        exact Algebra.subset_adjoin (by simp [G])
      · change mainTuple hfin hα β y ((3 : Fin 4).succAbove 2) ∈ Algebra.adjoin k G
        rw [show (3 : Fin 4).succAbove 2 = 2 by decide, mainTuple_two,
          show shiftedY hfin hα β y =
            (shiftedY hfin hα β y + algebraMap k F (2 * b)) - algebraMap k F (2 * b) by ring]
        exact sub_mem (Algebra.subset_adjoin (by simp [G])) (Subalgebra.algebraMap_mem _ _)
    obtain ⟨c, hc⟩ := exists_const_sub_ord_ge_of_generators_ord_ge P' (m := 1) le_rfl (S := G)
      (fun g hg hg0 ↦ by
        simp only [G, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
        rcases hg with rfl | rfl | rfl
        · rw [huord]; norm_num
        · rw [P'.ord_mul coordX_ne_zero (polyToF_ne_zero (irreducible_minpoly_quad hfin α).ne_zero),
            huord]
          have := P'.mem_integers_iff_ord_nonneg.mp
            (coordX_mem_integers_of_ne_placeInfty hodd hgen hy hP'inf)
          omega
        · exact ht_shift_ord.resolve_left hg0) (hch_le ha) (hch_le hd) hd0 hdord
    exact (mem_nonSplitNodeSubalgebra_iff_exists_const P' _).mpr ⟨c, hc.imp_right fun h ↦ by omega⟩
  have hcond := exists_conductor_stalkSubalgebra_of_unibranch hF (coordX_ne_zero (k := k) (F := F))
    (transcendental_coordX (k := k) (F := F)) (mainTuple hfin hα β y)
    (mainTuple_three_ne_zero hfin hα β y) (mainTuple_three_ne_zero hfin hα β y)
    (mainTuple_birational_chart3 hfin hα β hgen) hQ'3 hQ'v fun p' hp' ↦
    (twoChartModel.equivPlace (transcendental_coordX (k := k) (F := F))).injective (by
      rw [Equiv.apply_symm_apply]
      refine (mainPointOfPlace_eq_pointQConj_iff hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht _).mp
        (Subtype.ext ?_)
      rw [mainPointOfPlace_val, Equiv.symm_apply_apply]; exact hp')
  have hwu : (coordX k F * polyToF k F (minpoly k α)) / polyToF k F (minpoly k α) = coordX k F :=
    mul_div_cancel_right₀ _ (polyToF_ne_zero (irreducible_minpoly_quad hfin α).ne_zero)
  exact eq_constants_add_maxIdeal_of_uniformizer_and_nonrational_ratio P' _ hP'deg hle hcond
    (mem_stalkSubalgebra_of_chartSubalgebra hfin hα hdeg β hgen hy
      (mainTuple_three_ne_zero hfin hα β y) hQ'3 hu_ch) huord
    (mem_stalkSubalgebra_of_chartSubalgebra hfin hα hdeg β hgen hy
      (mainTuple_three_ne_zero hfin hα β y) hQ'3 hw_ch)
    (hwu.symm ▸ coordX_mem_integers_of_ne_placeInfty hodd hgen hy hP'inf)
    (by
      convert residue_coordX_conjugate_notMem_range hfin hodd hgen hy hα hP hPdeg using 2
      exact congrArg (IsLocalRing.residue P'.integers) (Subtype.ext hwu))

theorem isNonSplitSingularity_pointQConj (hβmem : β ∈ Set.range (algebraMap k k₂)) :
    let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα hdeg β hgen hy
    IsNonSplitSingularity k (mainCurve hfin hα hdeg β hgen hy)
      (pointQConj hfin hα hdeg β hgen hy P) := by
  intro _
  exact isNonSplitSingularity_of_stalkSubalgebra_eq_nonSplitNodeSubalgebra hfin hα hdeg β hgen hy _
    (fun R hR ↦
      (mainPointOfPlace_eq_pointQConj_iff hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht R).mp hR)
    (by rw [degree_conjugatePlace,
      (degree_eq_two_and_fibre_over_minpoly h2 hfin hα hg hf hdeg hβ hfα hgen hy hP).1])
    (stalkSubalgebra_pointQConj_eq hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht hβmem)

end WithPlaceP

/-! #### Behavior at the Point at Infinity `Q_∞` (Theorem 3.3(e)) -/

theorem isUnibranch_pointQInfty :
    let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα hdeg β hgen hy
    IsUnibranch k (mainCurve hfin hα hdeg β hgen hy)
      (pointQInfty hfin hα hdeg β hgen hy) := by
  intro _
  exact (isUnibranch_mainPointOfPlace_iff hfin hα hdeg β hgen hy _).mpr fun R hR ↦
    (mainPointOfPlace_eq_pointQInfty_iff hfin hα hdeg β hgen hy R).mp hR

theorem isRationalPoint_pointQInfty :
    let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα hdeg β hgen hy
    IsRationalPoint k (mainCurve hfin hα hdeg β hgen hy)
      (pointQInfty hfin hα hdeg β hgen hy) := by
  intro _
  exact isRationalPoint_of_mem_branches_of_degree_eq_one _ _
    ((mem_branches_mainCurve_iff hfin hα hdeg β hgen hy _ _).mpr rfl)
    (by rw [placeOfMainCurve_def, Place.degree_map, degree_placeInfty])

private theorem pointQInfty_mem_chartOpen1 (hg : 1 ≤ g) (hg2 : g ≤ 2) :
    (pointQInfty hfin hα hdeg β hgen hy : mainCurve hfin hα hdeg β hgen hy) ∈
      chartOpenOnImageCurve
        (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
        (coordX_ne_zero (k := k) (F := F)) (transcendental_coordX (k := k) (F := F))
        (mainTuple hfin hα β y) 3 1 := by
  rw [chartOpenOnImageCurve_def, mainPointOfPlace_val]
  change mainCurveι hfin hα hdeg β hgen hy (toMainCurve hfin hα hdeg β hgen hy _) ∈
    projectiveSpaceBasicOpen k 3 1
  rw [← Scheme.Hom.comp_apply, toImageCurve_comp_imageCurveι]
  exact (mainMorphism_placeInfty_le_two hfin hα hdeg β hgen hy hg hg2).1

private theorem pointQInfty_mem_chartOpen2 (hg3 : 3 ≤ g) :
    (pointQInfty hfin hα hdeg β hgen hy : mainCurve hfin hα hdeg β hgen hy) ∈
      chartOpenOnImageCurve
        (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
        (coordX_ne_zero (k := k) (F := F)) (transcendental_coordX (k := k) (F := F))
        (mainTuple hfin hα β y) 3 2 := by
  rw [chartOpenOnImageCurve_def, mainPointOfPlace_val]
  change mainCurveι hfin hα hdeg β hgen hy (toMainCurve hfin hα hdeg β hgen hy _) ∈
    projectiveSpaceBasicOpen k 3 2
  rw [← Scheme.Hom.comp_apply, toImageCurve_comp_imageCurveι]
  exact (mainMorphism_placeInfty_ge_three hfin hα hdeg β hgen hy hg3).1

/-- **Theorem 3.3(e) (`2 ≤ g ≤ 3`)**: `Q_∞ = Φ(P_∞)` is a smooth point of `mainCurve`. -/
theorem singularityDegree_pointQInfty_eq_zero (hg2 : 2 ≤ g) (hg3 : g ≤ 3) :
    let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα hdeg β hgen hy
    singularityDegree k (mainCurve hfin hα hdeg β hgen hy)
      (pointQInfty hfin hα hdeg β hgen hy) = 0 := by
  intro _
  have hodd := odd_of_eq_two_mul_add_one hdeg; have hF := isFunctionField_of_oddModel hodd hgen hy
  set Pinf := placeInfty hodd hgen hy
  set S := stalkSubalgebra hF (coordX_ne_zero (k := k) (F := F))
    (transcendental_coordX (k := k) (F := F)) (mainTuple hfin hα β y) 3
    (pointQInfty hfin hα hdeg β hgen hy : mainCurve hfin hα hdeg β hgen hy)
  have hQinfv := (mainPointOfPlace_val hfin hα hdeg β hgen hy Pinf).symm
  have hSP : ∀ r ∈ S, r ∈ Pinf.integers := fun _ hr ↦
    stalkSubalgebra_le_integers _ _ _ _ _ hQinfv hr
  have hres_surj : ∀ w : Pinf.ResidueField,
      ∃ r, ∃ hr : r ∈ S, IsLocalRing.residue Pinf.integers ⟨r, hSP r hr⟩ = w := fun w ↦ by
    let c := (Pinf.residueFieldEquivOfDegreeEqOne (degree_placeInfty hodd hgen hy)).symm w
    refine ⟨algebraMap k F c, S.algebraMap_mem c, ?_⟩
    change algebraMap k Pinf.ResidueField c = w
    rw [← Pinf.residueFieldEquivOfDegreeEqOne_apply (degree_placeInfty hodd hgen hy) c,
      AlgEquiv.apply_symm_apply]
  have huni_p : ∀ p' : CodimensionOnePoint (mainSmooth hdeg hgen hy),
      toMainCurve hfin hα hdeg β hgen hy (p' : _) = (pointQInfty hfin hα hdeg β hgen hy : _) →
        p' = (twoChartModel.equivPlace (transcendental_coordX (k := k) (F := F))).symm Pinf :=
    fun p' hp' ↦
    (twoChartModel.equivPlace (transcendental_coordX (k := k) (F := F))).injective (by
      rw [Equiv.apply_symm_apply]
      refine (mainPointOfPlace_eq_pointQInfty_iff hfin hα hdeg β hgen hy _).mp (Subtype.ext ?_)
      rw [mainPointOfPlace_val, Equiv.symm_apply_apply]; exact hp')
  refine singularityDegree_eq_zero_of_stalkSubalgebra_eq_integers hfin hα hdeg β hgen hy Pinf ?_
  have hg_cases : g = 2 ∨ g = 3 := by omega
  rcases hg_cases with rfl | rfl
  · have hQ1 := pointQInfty_mem_chartOpen1 hfin hα hdeg β hgen hy (by omega) le_rfl
    have hcond := exists_conductor_stalkSubalgebra_of_unibranch hF
      (coordX_ne_zero (k := k) (F := F)) (transcendental_coordX (k := k) (F := F))
      (mainTuple hfin hα β y) (mainTuple_three_ne_zero hfin hα β y)
      (mainTuple_one_ne_zero hfin hα β y)
      (mainTuple_birational_chart hfin hα β hgen 1 (mainTuple_one_ne_zero hfin hα β y))
      hQ1 hQinfv huni_p
    have hmem_t : mainTuple hfin hα β y 2 / mainTuple hfin hα β y 1 ∈ S := by
      have hm := div_mem_chartSubalgebra (k := k) (mainTuple hfin hα β y) 1 1
      rw [show (1 : Fin 4).succAbove 1 = 2 by decide] at hm
      exact mem_stalkSubalgebra_of_chartSubalgebra hfin hα hdeg β hgen hy
        (mainTuple_one_ne_zero hfin hα β y) hQ1 hm
    obtain ⟨_, ht_ord, _⟩ := ord_placeInfty_chart1_ratios hfin hα hdeg β hgen hy (by omega)
    exact eq_integers_of_uniformizer_and_residue_surj Pinf S hSP hcond hres_surj
      ⟨_, hmem_t, by
        change (placeInfty hodd hgen hy).ord (mainTuple hfin hα β y 2 / mainTuple hfin hα β y 1) = 1
        omega⟩
  · have hQ2 := pointQInfty_mem_chartOpen2 hfin hα hdeg β hgen hy le_rfl
    have h2ne := mainTuple_two_ne_zero hfin hα hdeg β hgen hy (by omega)
    have hcond := exists_conductor_stalkSubalgebra_of_unibranch hF
      (coordX_ne_zero (k := k) (F := F)) (transcendental_coordX (k := k) (F := F))
      (mainTuple hfin hα β y) (mainTuple_three_ne_zero hfin hα β y) h2ne
      (mainTuple_birational_chart hfin hα β hgen 2 h2ne) hQ2 hQinfv huni_p
    have hmem_w : mainTuple hfin hα β y 1 / mainTuple hfin hα β y 2 ∈ S := by
      have hm := div_mem_chartSubalgebra (k := k) (mainTuple hfin hα β y) 2 1
      rw [show (2 : Fin 4).succAbove 1 = 1 by decide] at hm
      exact mem_stalkSubalgebra_of_chartSubalgebra hfin hα hdeg β hgen hy h2ne hQ2 hm
    obtain ⟨_, hw_ord, _⟩ := ord_placeInfty_chart2_ratios hfin hα hdeg β hgen hy (by omega)
    exact eq_integers_of_uniformizer_and_residue_surj Pinf S hSP hcond hres_surj
      ⟨_, hmem_w, by
        change (placeInfty hodd hgen hy).ord (mainTuple hfin hα β y 1 / mainTuple hfin hα β y 2) = 1
        omega⟩

/-- **Theorem 3.3(e) (`g = 1`)**: `Q_∞ = Φ(P_∞)` is an ordinary cusp with value semigroup
`⟨2, 3⟩`, singularity degree `δ_{Q_∞} = 1`, and local ring `𝒪_{C,Q_∞} = k + 𝔪_{P_∞}²`. -/
theorem pointQInfty_genus_one (hg1 : g = 1) :
    let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα hdeg β hgen hy
    let C := mainCurve hfin hα hdeg β hgen hy
    let Qinf := pointQInfty hfin hα hdeg β hgen hy
    let Pinf := placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy
    IsOrdinaryCusp k C Qinf (placeOfMainCurve hfin hα hdeg β hgen hy Pinf) ∧
      singularityDegree k C Qinf = 1 ∧
      ∀ z : F, z ∈ stalkSubalgebra
          (isFunctionField_of_oddModel (odd_of_eq_two_mul_add_one hdeg) hgen hy)
          (coordX_ne_zero (k := k) (F := F)) (transcendental_coordX (k := k) (F := F))
          (mainTuple hfin hα β y) 3 (Qinf : C) ↔
        ∃ c : k, z - algebraMap k F c = 0 ∨ 2 ≤ Pinf.ord (z - algebraMap k F c) := by
  subst hg1; intro _ C Qinf Pinf
  have hodd := odd_of_eq_two_mul_add_one hdeg; have hF := isFunctionField_of_oddModel hodd hgen hy
  have hQ1 := pointQInfty_mem_chartOpen1 hfin hα hdeg β hgen hy le_rfl (by omega)
  have hQinfv := (mainPointOfPlace_val hfin hα hdeg β hgen hy Pinf).symm
  obtain ⟨h0, h2, h3⟩ := ord_placeInfty_chart1_ratios hfin hα hdeg β hgen hy le_rfl
  have hgen_ge : ∀ r ∈ Set.range (fun j : Fin 3 ↦
      mainTuple hfin hα β y ((1 : Fin 4).succAbove j) / mainTuple hfin hα β y 1),
      r ≠ 0 → (2 : ℤ) ≤ Pinf.ord r := by
    rintro _ ⟨j, rfl⟩ _; fin_cases j
    · change (2 : ℤ) ≤ Pinf.ord (mainTuple hfin hα β y ((1 : Fin 4).succAbove 0) / _)
      rw [show (1 : Fin 4).succAbove 0 = 0 by decide]; dsimp only [Pinf]; omega
    · change (2 : ℤ) ≤ Pinf.ord (mainTuple hfin hα β y ((1 : Fin 4).succAbove 1) / _)
      rw [show (1 : Fin 4).succAbove 1 = 2 by decide]; dsimp only [Pinf]; omega
    · change (2 : ℤ) ≤ Pinf.ord (mainTuple hfin hα β y ((1 : Fin 4).succAbove 2) / _)
      rw [show (1 : Fin 4).succAbove 2 = 3 by decide]; dsimp only [Pinf]; omega
  have h2_mem : 2 ∈ valueSemigroup k C Qinf (placeOfMainCurve hfin hα hdeg β hgen hy Pinf) :=
    (mem_valueSemigroup_mainCurve_iff hfin hα hdeg β hgen hy Qinf Pinf 2).mpr
      ⟨mainTuple hfin hα β y 0 / mainTuple hfin hα β y 1,
        mem_stalkSubalgebra_of_chartSubalgebra hfin hα hdeg β hgen hy
          (mainTuple_one_ne_zero hfin hα β y) hQ1 (by
            have hm := div_mem_chartSubalgebra (k := k) (mainTuple hfin hα β y) 1 0
            rwa [show (1 : Fin 4).succAbove 0 = 0 by decide] at hm),
        div_ne_zero (mainTuple_zero_ne_zero hfin hα β y) (mainTuple_one_ne_zero hfin hα β y), h0⟩
  have h3_mem : 3 ∈ valueSemigroup k C Qinf (placeOfMainCurve hfin hα hdeg β hgen hy Pinf) :=
    (mem_valueSemigroup_mainCurve_iff hfin hα hdeg β hgen hy Qinf Pinf 3).mpr
      ⟨mainTuple hfin hα β y 2 / mainTuple hfin hα β y 1,
        mem_stalkSubalgebra_of_chartSubalgebra hfin hα hdeg β hgen hy
          (mainTuple_one_ne_zero hfin hα β y) hQ1 (by
            have hm := div_mem_chartSubalgebra (k := k) (mainTuple hfin hα β y) 1 1
            rwa [show (1 : Fin 4).succAbove 1 = 2 by decide] at hm),
        div_ne_zero (mainTuple_two_ne_zero hfin hα hdeg β hgen hy le_rfl)
          (mainTuple_one_ne_zero hfin hα β y), by dsimp only [Pinf]; omega⟩
  have h1_not : 1 ∉ valueSemigroup k C Qinf (placeOfMainCurve hfin hα hdeg β hgen hy Pinf) := by
    rw [mem_valueSemigroup_mainCurve_iff]; rintro ⟨z, hz, _, hord⟩
    obtain ⟨a, ha, b, hb, hb0, hbord, rfl⟩ := (mem_stalkSubalgebra_iff_exists_div _ _ _ _
      (mainTuple_three_ne_zero hfin hα β y) (mainTuple_one_ne_zero hfin hα β y) hQ1 hQinfv z).mp hz
    rw [chartSubalgebra_def] at ha hb
    have := notMem_valueSemigroup_of_generators_ord_ge Pinf (m := 2) (by omega) hgen_ge ha hb hb0
      hbord (by omega)
    omega
  have hne1_mem : ∀ n : ℕ, n ≠ 1 → n ∈ AddSubmonoid.closure ({2, 3} : Set ℕ) := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn1
      match n with
      | 0 => exact zero_mem _
      | 1 => exact absurd rfl hn1
      | 2 => exact AddSubmonoid.subset_closure (by simp)
      | 3 => exact AddSubmonoid.subset_closure (by simp)
      | m + 4 =>
        exact (show m + 2 + 2 = m + 4 by omega) ▸
          add_mem (ih (m + 2) (by omega) (by omega)) (AddSubmonoid.subset_closure (by simp))
  have hcusp : IsOrdinaryCusp k C Qinf (placeOfMainCurve hfin hα hdeg β hgen hy Pinf) := by
    rw [isOrdinaryCusp_iff]
    refine le_antisymm ?_ (AddSubmonoid.closure_le.mpr ?_)
    · intro n hn; exact hne1_mem n fun h1 ↦ h1_not (h1 ▸ hn)
    · intro n hn; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl <;> assumption
  have hcompl : ((valueSemigroup k C Qinf (placeOfMainCurve hfin hα hdeg β hgen hy Pinf) :
      Set ℕ)ᶜ) = {1} := by
    ext n; simp only [Set.mem_compl_iff, SetLike.mem_coe, Set.mem_singleton_iff]
    exact ⟨fun hnot ↦ by_contra fun hne1 ↦ hnot
      (by rw [(isOrdinaryCusp_iff Qinf _).mp hcusp]; exact hne1_mem n hne1), fun h1 ↦ h1 ▸ h1_not⟩
  have hδ1 : singularityDegree k C Qinf = 1 := by
    rw [singularityDegree_eq_ncard_gaps Qinf (placeOfMainCurve hfin hα hdeg β hgen hy Pinf)
      (isUnibranch_pointQInfty hfin hα hdeg β hgen hy)
      ((mem_branches_mainCurve_iff hfin hα hdeg β hgen hy Qinf Pinf).mpr rfl)
      (by rw [placeOfMainCurve_def, Place.degree_map, degree_placeInfty]), hcompl,
      Set.ncard_singleton]
  refine ⟨hcusp, hδ1, fun z ↦ ⟨fun hz ↦ ?_, fun ⟨c, hc⟩ ↦ ?_⟩⟩
  · obtain ⟨a, ha, b, hb, hb0, hbord, rfl⟩ := (mem_stalkSubalgebra_iff_exists_div _ _ _ _
      (mainTuple_three_ne_zero hfin hα β y) (mainTuple_one_ne_zero hfin hα β y) hQ1 hQinfv z).mp hz
    rw [chartSubalgebra_def] at ha hb
    exact exists_const_sub_ord_ge_of_generators_ord_ge Pinf (m := 2) (by omega) hgen_ge ha hb hb0
      hbord
  · set S := stalkSubalgebra hF (coordX_ne_zero (k := k) (F := F))
      (transcendental_coordX (k := k) (F := F)) (mainTuple hfin hα β y) 3 (Qinf : C)
    let M_S : Submodule k Pinf.integers :=
      { carrier := {x : Pinf.integers | (x : F) ∈ S}, zero_mem' := zero_mem S,
        add_mem' := fun ha hb ↦ add_mem ha hb,
        smul_mem' := fun r {x} hx ↦ by
          change ((r • x : Pinf.integers) : F) ∈ S
          rw [Algebra.smul_def, show ((algebraMap k Pinf.integers r * x : Pinf.integers) : F) =
            r • (x : F) from by rw [Algebra.smul_def]; rfl]
          exact S.smul_mem hx r }
    let M_T : Submodule k Pinf.integers :=
      { carrier := {x : Pinf.integers | ∃ c : k, (x : F) - algebraMap k F c = 0 ∨
          2 ≤ Pinf.ord ((x : F) - algebraMap k F c)},
        zero_mem' := ⟨0, Or.inl (by simp)⟩,
        add_mem' := fun {a b} ⟨ca, ha⟩ ⟨cb, hb⟩ ↦ ⟨ca + cb, by
          have hsub : ((a + b : Pinf.integers) : F) - algebraMap k F (ca + cb) =
              (a.1 - algebraMap k F ca) + (b.1 - algebraMap k F cb) := by
            change (a.1 + b.1) - algebraMap k F (ca + cb) = _; rw [map_add]; ring
          rw [hsub]; by_cases h0 : (a.1 - algebraMap k F ca) + (b.1 - algebraMap k F cb) = 0
          · exact Or.inl h0
          · right; rcases ha with ha | ha <;> rcases hb with hb | hb
            · exact absurd (by simp [ha, hb]) h0
            · simpa [ha] using hb
            · simpa [hb] using ha
            · exact (le_min ha hb).trans (Pinf.min_ord_le_ord_add h0)⟩,
        smul_mem' := fun r {a} ⟨ca, ha⟩ ↦ ⟨r * ca, by
          have hsm : ((r • a : Pinf.integers) : F) - algebraMap k F (r * ca) =
              algebraMap k F r * (a.1 - algebraMap k F ca) := by
            rw [Algebra.smul_def, show ((algebraMap k Pinf.integers r * a : Pinf.integers) : F) =
              algebraMap k F r * a.1 from rfl, map_mul]; ring
          rw [hsm]
          by_cases hr0 : r = 0; · exact Or.inl (by simp [hr0])
          · rcases ha with ha | ha; · exact Or.inl (by simp [ha])
            · right
              have ha0 : a.1 - algebraMap k F ca ≠ 0 :=
                fun h ↦ by rw [h, Pinf.ord_zero] at ha; omega
              rw [Pinf.ord_mul ((_root_.map_ne_zero _).mpr hr0) ha0, Pinf.ord_algebraMap, zero_add]
              exact ha⟩ }
    have hST : M_S ≤ M_T := fun ⟨w, _⟩ hw ↦ by
      obtain ⟨a, ha, b, hb, hb0, hbord, rfl⟩ := (mem_stalkSubalgebra_iff_exists_div _ _ _ _
        (mainTuple_three_ne_zero hfin hα β y) (mainTuple_one_ne_zero hfin hα β y) hQ1 hQinfv w).mp
        hw
      rw [chartSubalgebra_def] at ha hb
      exact exists_const_sub_ord_ge_of_generators_ord_ge Pinf (m := 2) (by omega) hgen_ge ha hb hb0
        hbord
    have hT_ne_top : M_T ≠ ⊤ := fun htop ↦ by
      obtain ⟨π, hπ0, hπ1⟩ := Pinf.exists_ne_zero_ord_eq 1
      have hπint : π ∈ Pinf.integers := Pinf.mem_integers_iff_ord_nonneg.mpr (by omega)
      obtain ⟨c', hc'⟩ := (htop.symm ▸ Submodule.mem_top : (⟨π, hπint⟩ : Pinf.integers) ∈ M_T)
      dsimp only at hc'
      have hc'0 : c' = 0 := by_contra fun hne ↦ by
        have hord := Pinf.ord_add_eq_min_of_ord_ne hπ0
          (neg_ne_zero.mpr ((_root_.map_ne_zero _).mpr hne))
          (by rw [Place.ord_neg, Pinf.ord_algebraMap, hπ1]; omega)
        rw [Place.ord_neg, Pinf.ord_algebraMap, hπ1, ← sub_eq_add_neg] at hord
        rcases hc' with h0 | hle; · rw [sub_eq_zero.mp h0, Pinf.ord_algebraMap] at hπ1; omega
        · omega
      rw [hc'0, map_zero, sub_zero] at hc'
      rcases hc' with h0 | hle; · exact hπ0 h0
      · omega
    let eC := mainCurveFunctionFieldEquiv hfin hα hdeg β hgen hy
    have hic : ∀ w : C.functionField, w ∈ integralClosureLocal k C Qinf ↔ eC w ∈ Pinf.integers :=
      fun w ↦ by
        rw [mem_integralClosureLocal_iff_forall_branches]
        refine ⟨fun h ↦ by
            have h1 := h _ ((mem_branches_mainCurve_iff hfin hα hdeg β hgen hy Qinf Pinf).mpr rfl)
            rwa [placeOfMainCurve_def, Place.mem_integers_map_iff, AlgEquiv.symm_symm] at h1,
          fun hw P' hP' ↦ by
            obtain ⟨R', rfl⟩ := exists_place_eq_placeOfMainCurve hfin hα hdeg β hgen hy P'
            have hR' := (mainPointOfPlace_eq_pointQInfty_iff hfin hα hdeg β hgen hy R').mp
              ((mem_branches_mainCurve_iff hfin hα hdeg β hgen hy Qinf R').mp hP')
            subst hR'; rwa [placeOfMainCurve_def, Place.mem_integers_map_iff, AlgEquiv.symm_symm]⟩
    let eIC : (integralClosureLocal k C Qinf).toSubmodule ≃ₗ[k] Pinf.integers :=
      { toFun := fun w ↦ ⟨eC w.1, (hic w.1).mp w.2⟩
        invFun := fun w ↦ ⟨eC.symm w.1, (hic _).mpr (by simp [w.2])⟩
        left_inv := fun _ ↦ Subtype.ext (eC.symm_apply_apply _)
        right_inv := fun _ ↦ Subtype.ext (eC.apply_symm_apply _)
        map_add' := fun _ _ ↦ Subtype.ext (map_add eC _ _)
        map_smul' := fun r w ↦ Subtype.ext (by
          dsimp only [RingHom.id_apply]; rw [SetLike.val_smul, map_smul, Algebra.smul_def,
            Algebra.smul_def]; rfl) }
    have heqv := Submodule.Quotient.equiv
      ((localSubring k C Qinf).toSubmodule.comap
        (integralClosureLocal k C Qinf).toSubmodule.subtype)
      M_S eIC (Submodule.ext fun w ↦ by
        simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
          Subalgebra.mem_toSubmodule, LinearEquiv.coe_coe]
        refine ⟨fun ⟨u, hu, huw⟩ ↦ ?_, fun hw ↦ ⟨eIC.symm w, ?_, eIC.apply_symm_apply w⟩⟩
        · change (w : F) ∈ S; rw [← congrArg Subtype.val huw]
          exact (mem_localSubring_mainCurve_iff hfin hα hdeg β hgen hy Qinf u.1).mp hu
        · rw [mem_localSubring_mainCurve_iff]; change eC (eC.symm w.1) ∈ S
          rw [AlgEquiv.apply_symm_apply]; exact hw)
    have : Module.Finite k ((integralClosureLocal k C Qinf).toSubmodule ⧸
        ((localSubring k C Qinf).toSubmodule.comap
          (integralClosureLocal k C Qinf).toSubmodule.subtype)) :=
      finiteDimensional_integralClosureLocal_quot (k := k) Qinf
    have : Module.Finite k (Pinf.integers ⧸ M_S) := Module.Finite.equiv heqv
    have hdimS : Module.finrank k (Pinf.integers ⧸ M_S) = 1 := by
      rw [← heqv.finrank_eq, ← singularityDegree_def, hδ1]
    have hposT : 0 < Module.finrank k (Pinf.integers ⧸ M_T) := by
      have : Nontrivial (Pinf.integers ⧸ M_T) := Submodule.Quotient.nontrivial_iff.mpr hT_ne_top
      have : Module.Finite k (Pinf.integers ⧸ M_T) :=
        Module.Finite.equiv (Submodule.quotientQuotientEquivQuotient M_S M_T hST)
      exact Module.finrank_pos
    have hsub_add := Submodule.finrank_quotient_add_finrank (M_T.map M_S.mkQ)
    rw [(Submodule.quotientQuotientEquivQuotient M_S M_T hST).finrank_eq, hdimS] at hsub_add
    have hbot : M_T.map M_S.mkQ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    have hzint : z ∈ Pinf.integers :=
      (show (z - algebraMap k F c) + algebraMap k F c = z by ring) ▸ add_mem
        (hc.elim (fun h0 ↦ h0 ▸ zero_mem _)
          (fun hle ↦ Pinf.mem_integers_iff_ord_nonneg.mpr (by omega)))
        (Pinf.algebraMap_mem_integers c)
    have hmemS : (⟨z, hzint⟩ : Pinf.integers) ∈ M_S := (Submodule.Quotient.mk_eq_zero M_S).mp
      (by simpa using (hbot ▸ Submodule.mem_map_of_mem
        (show (⟨z, hzint⟩ : Pinf.integers) ∈ M_T from ⟨c, hc⟩) :
          M_S.mkQ ⟨z, hzint⟩ ∈ (⊥ : Submodule k (Pinf.integers ⧸ M_S))))
    exact hmemS

/-- **Theorem 3.3(e) (`g ≥ 4`)**: `Q_∞ = Φ(P_∞)` is a rational unibranch singular point whose
value semigroup contains `⟨2g - 5, 2g - 3, 2g + 1⟩`, with
`2g - 6 ≤ δ_{Q_∞} ≤ #(ℕ \ ⟨2g - 5, 2g - 3, 2g + 1⟩)`. -/
theorem pointQInfty_ge_four (hg4 : 4 ≤ g) :
    let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα hdeg β hgen hy
    let C := mainCurve hfin hα hdeg β hgen hy
    let Qinf := pointQInfty hfin hα hdeg β hgen hy
    let Pinf := placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy
    let Sgen : AddSubmonoid ℕ := AddSubmonoid.closure {2 * g - 5, 2 * g - 3, 2 * g + 1}
    Sgen ≤ valueSemigroup k C Qinf (placeOfMainCurve hfin hα hdeg β hgen hy Pinf) ∧
      2 * g - 6 ≤ singularityDegree k C Qinf ∧
      singularityDegree k C Qinf ≤ ((Sgen : Set ℕ)ᶜ).ncard ∧
      0 < singularityDegree k C Qinf := by
  intro _ C Qinf Pinf Sgen
  have hQ2 := pointQInfty_mem_chartOpen2 hfin hα hdeg β hgen hy (by omega)
  have hQinfv := (mainPointOfPlace_val hfin hα hdeg β hgen hy Pinf).symm
  have h2ne := mainTuple_two_ne_zero hfin hα hdeg β hgen hy (by omega)
  obtain ⟨h0, h1, h3⟩ := ord_placeInfty_chart2_ratios hfin hα hdeg β hgen hy (by omega)
  have hSgen_le : Sgen ≤
      valueSemigroup k C Qinf (placeOfMainCurve hfin hα hdeg β hgen hy Pinf) := by
    refine AddSubmonoid.closure_le.mpr fun n hn ↦ ?_
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    change n ∈ valueSemigroup k C Qinf (placeOfMainCurve hfin hα hdeg β hgen hy Pinf)
    rw [mem_valueSemigroup_mainCurve_iff]
    rcases hn with rfl | rfl | rfl
    · refine ⟨mainTuple hfin hα β y 1 / mainTuple hfin hα β y 2,
        mem_stalkSubalgebra_of_chartSubalgebra hfin hα hdeg β hgen hy h2ne hQ2 (by
          have hm := div_mem_chartSubalgebra (k := k) (mainTuple hfin hα β y) 2 1
          rwa [show (2 : Fin 4).succAbove 1 = 1 by decide] at hm),
        div_ne_zero (mainTuple_one_ne_zero hfin hα β y) h2ne, by dsimp only [Pinf]; omega⟩
    · refine ⟨mainTuple hfin hα β y 0 / mainTuple hfin hα β y 2,
        mem_stalkSubalgebra_of_chartSubalgebra hfin hα hdeg β hgen hy h2ne hQ2 (by
          have hm := div_mem_chartSubalgebra (k := k) (mainTuple hfin hα β y) 2 0
          rwa [show (2 : Fin 4).succAbove 0 = 0 by decide] at hm),
        div_ne_zero (mainTuple_zero_ne_zero hfin hα β y) h2ne, by dsimp only [Pinf]; omega⟩
    · refine ⟨mainTuple hfin hα β y 3 / mainTuple hfin hα β y 2,
        mem_stalkSubalgebra_of_chartSubalgebra hfin hα hdeg β hgen hy h2ne hQ2 (by
          have hm := div_mem_chartSubalgebra (k := k) (mainTuple hfin hα β y) 2 2
          rwa [show (2 : Fin 4).succAbove 2 = 3 by decide] at hm),
        div_ne_zero (mainTuple_three_ne_zero hfin hα β y) h2ne, by dsimp only [Pinf]; omega⟩
  have hgen_ge : ∀ r ∈ Set.range (fun j : Fin 3 ↦
      mainTuple hfin hα β y ((2 : Fin 4).succAbove j) / mainTuple hfin hα β y 2),
      r ≠ 0 → ((2 * g - 5 : ℕ) : ℤ) ≤ Pinf.ord r := by
    rintro _ ⟨j, rfl⟩ _; fin_cases j
    · change ((2 * g - 5 : ℕ) : ℤ) ≤ Pinf.ord (mainTuple hfin hα β y ((2 : Fin 4).succAbove 0) / _)
      rw [show (2 : Fin 4).succAbove 0 = 0 by decide]; dsimp only [Pinf]; omega
    · change ((2 * g - 5 : ℕ) : ℤ) ≤ Pinf.ord (mainTuple hfin hα β y ((2 : Fin 4).succAbove 1) / _)
      rw [show (2 : Fin 4).succAbove 1 = 1 by decide]; dsimp only [Pinf]; omega
    · change ((2 * g - 5 : ℕ) : ℤ) ≤ Pinf.ord (mainTuple hfin hα β y ((2 : Fin 4).succAbove 2) / _)
      rw [show (2 : Fin 4).succAbove 2 = 3 by decide]; dsimp only [Pinf]; omega
  have hδ_eq : singularityDegree k C Qinf =
      ((valueSemigroup k C Qinf (placeOfMainCurve hfin hα hdeg β hgen hy Pinf) : Set ℕ)ᶜ).ncard :=
    singularityDegree_eq_ncard_gaps Qinf (placeOfMainCurve hfin hα hdeg β hgen hy Pinf)
      (isUnibranch_pointQInfty hfin hα hdeg β hgen hy)
      ((mem_branches_mainCurve_iff hfin hα hdeg β hgen hy Qinf Pinf).mpr rfl)
      (by rw [placeOfMainCurve_def, Place.degree_map, degree_placeInfty])
  have hIco_sub : (Finset.Ico 1 (2 * g - 5) : Set ℕ) ⊆
      ((valueSemigroup k C Qinf (placeOfMainCurve hfin hα hdeg β hgen hy Pinf) : Set ℕ)ᶜ) := by
    intro n hn hmem
    rw [Finset.mem_coe, Finset.mem_Ico] at hn
    obtain ⟨z, hz, _, hord⟩ :=
      (mem_valueSemigroup_mainCurve_iff hfin hα hdeg β hgen hy Qinf Pinf n).mp hmem
    obtain ⟨a, ha, b, hb, hb0, hbord, rfl⟩ := (mem_stalkSubalgebra_iff_exists_div _ _ _ _
      (mainTuple_three_ne_zero hfin hα β y) h2ne hQ2 hQinfv z).mp hz
    rw [chartSubalgebra_def] at ha hb
    have := notMem_valueSemigroup_of_generators_ord_ge Pinf (m := 2 * g - 5) (by omega) hgen_ge
      ha hb hb0 hbord (by omega)
    omega
  have hfin_Sgen : ((Sgen : Set ℕ)ᶜ).Finite := by
    set a := 2 * g - 5; set b := 2 * g - 3
    have ha_mem : a ∈ Sgen := AddSubmonoid.subset_closure (by simp [a])
    have hb_mem : b ∈ Sgen := AddSubmonoid.subset_closure (by simp [b])
    refine (Finset.finite_toSet (Finset.range (a * b))).subset fun n hn ↦ ?_
    rw [Finset.mem_coe, Finset.mem_range]; by_contra hge; push Not at hge
    apply hn; change n ∈ Sgen
    have hq : b ≤ n / a := Nat.le_div_iff_mul_le (by omega) |>.mpr (by rw [mul_comm]; exact hge)
    have hr : n % a < a := Nat.mod_lt n (by omega)
    have hdiv : n = (n / a) * a + n % a := by rw [mul_comm, Nat.div_add_mod]
    by_cases hev : (n % a) % 2 = 0
    · let j := (n % a) / 2
      have hdecomp : n = (n / a - j) * a + j * b := by
        have : n / a ≥ j := by omega
        have : (n / a - j) * a + j * (a + 2) = (n / a) * a + 2 * j := by
          zify [this]; ring
        have hb_eq : b = a + 2 := by omega
        rw [hb_eq, this]; omega
      rw [hdecomp]; exact add_mem (nsmul_mem ha_mem _) (nsmul_mem hb_mem _)
    · let j := (n % a + a) / 2
      have hdecomp : n = (n / a - 1 - j) * a + j * b := by
        have hj_le : j + 1 ≤ n / a := by omega
        have h1 : (n / a - 1 - j) * a + j * (a + 2) = (n / a - 1) * a + 2 * j := by
          zify [show j ≤ n / a - 1 by omega, show 1 ≤ n / a by omega]; ring
        have h2' : (n / a - 1) * a + a = (n / a) * a := by
          zify [show 1 ≤ n / a by omega]; ring
        have hb_eq : b = a + 2 := by omega
        rw [hb_eq, h1]; omega
      rw [hdecomp]; exact add_mem (nsmul_mem ha_mem _) (nsmul_mem hb_mem _)
  have hlo : 2 * g - 6 ≤ singularityDegree k C Qinf := by
    rw [hδ_eq]; have hle := Set.ncard_le_ncard hIco_sub
      (finite_compl_valueSemigroup Qinf _ (isUnibranch_pointQInfty hfin hα hdeg β hgen hy)
        ((mem_branches_mainCurve_iff hfin hα hdeg β hgen hy Qinf Pinf).mpr rfl))
    rw [Set.ncard_coe_finset, Nat.card_Ico] at hle; omega
  have hhi : singularityDegree k C Qinf ≤ ((Sgen : Set ℕ)ᶜ).ncard := by
    rw [hδ_eq]; exact Set.ncard_le_ncard (fun n hn hS ↦ hn (hSgen_le hS)) hfin_Sgen
  exact ⟨hSgen_le, hlo, hhi, by omega⟩

private theorem rationalBranchCount_pointQInfty :
    let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα hdeg β hgen hy
    rationalBranchCount k (mainCurve hfin hα hdeg β hgen hy)
      (pointQInfty hfin hα hdeg β hgen hy) = 1 := by
  intro _
  set C := mainCurve hfin hα hdeg β hgen hy; set Qinf := pointQInfty hfin hα hdeg β hgen hy
  set Pinf := placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy
  have hsing : {B : Place k C.functionField | B ∈ branches k C Qinf ∧ B.degree = 1} =
      {placeOfMainCurve hfin hα hdeg β hgen hy Pinf} := Set.Subset.antisymm
    (fun B ⟨hB, _⟩ ↦ by
      obtain ⟨R, rfl⟩ := exists_place_eq_placeOfMainCurve hfin hα hdeg β hgen hy B
      rw [(mainPointOfPlace_eq_pointQInfty_iff hfin hα hdeg β hgen hy R).mp
        ((mem_branches_mainCurve_iff hfin hα hdeg β hgen hy Qinf R).mp hB)]
      exact Set.mem_singleton _)
    (Set.singleton_subset_iff.mpr
      ⟨(mem_branches_mainCurve_iff hfin hα hdeg β hgen hy Qinf Pinf).mpr rfl,
        by rw [placeOfMainCurve_def, Place.degree_map, degree_placeInfty]⟩)
  dsimp only [C, Qinf] at hsing; rw [rationalBranchCount_def, hsing, Nat.card_unique]

private theorem natCard_rationalPlaces_mainCurve :
    Nat.card {B : Place k (mainCurve hfin hα hdeg β hgen hy).functionField | B.degree = 1} =
      Nat.card {R : Place k F | R.degree = 1} :=
  Nat.card_congr ((Place.mapEquiv (mainCurveFunctionFieldEquiv hfin hα hdeg β hgen hy)).subtypeEquiv
    fun _ ↦ by simp [Place.degree_map])

private theorem singularityDegree_pointQInfty_pos_iff (hg : 1 ≤ g) :
    let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα hdeg β hgen hy
    0 < singularityDegree k (mainCurve hfin hα hdeg β hgen hy)
        (pointQInfty hfin hα hdeg β hgen hy) ↔ g = 1 ∨ 4 ≤ g := by
  intro _
  constructor
  · intro hpos; by_contra hnot
    have := singularityDegree_pointQInfty_eq_zero hfin hα hdeg β hgen hy (by omega) (by omega)
    omega
  · rintro (rfl | hg4)
    · rw [(pointQInfty_genus_one hfin hα hdeg β hgen hy rfl).2.1]; norm_num
    · exact (pointQInfty_ge_four hfin hα hdeg β hgen hy hg4).2.2.2

end MainCurveAnalysis

/-! ### Section 4: Theorem 3.3(c), (d), (f) and Corollary 4.5 -/

private theorem rationalBranchCount_eq_zero_of_isNonSplit {k : Type u} [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [X.IsCurveOver k] {Q : CodimensionOnePoint X}
    (hns : IsNonSplitSingularity k X Q) : rationalBranchCount k X Q = 0 := by
  obtain ⟨_, _, _, hdeg2⟩ := (isNonSplitSingularity_iff Q).mp hns
  have hemp : {B : Place k X.functionField | B ∈ branches k X Q ∧ B.degree = 1} = ∅ :=
    Set.eq_empty_of_forall_notMem fun B ⟨hB, hd1⟩ ↦ by have := hdeg2 B hB; omega
  simp [rationalBranchCount_def, hemp]

section MainTheoremAndCorollary

variable {k F : Type u} {k₂ : Type u₂} [Field k] [Finite k] [Field k₂] [Algebra k k₂]
  [Field F] [Algebra (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F]
  (hfin : Module.finrank k k₂ = 2) {α : k₂} (hα : α ∉ Set.range (algebraMap k k₂))
  {g : ℕ} {f : k[X]} (hdeg : f.natDegree = 2 * g + 1) (β : k₂) {y : F}
  (hgen : (RatFunc k)⟮y⟯ = ⊤)
  (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
  {P : Place k F}
  (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_minpoly_quad hfin α))
  (h2 : (2 : k) ≠ 0) (hg : 1 ≤ g) (hf : Squarefree f)
  (hβ : β ^ 2 = Polynomial.aeval α f) (hfα : Polynomial.aeval α f ≠ 0)
  (ht : 1 ≤ P.ord (shiftedY hfin hα β y))

include hP h2 hg hf hβ hfα ht

/-- **Theorem 3.3(c)** (`β ∉ k`): exact singular locus, arithmetic genus `g + 1 + δ_{Q_∞}`, and
rational point count `#C(k) = #C̃(k) + 1`. -/
theorem thm_construction_c (hβnot : β ∉ Set.range (algebraMap k k₂)) :
    let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα hdeg β hgen hy
    let C := mainCurve hfin hα hdeg β hgen hy
    let Q := pointQ hfin hα hdeg β hgen hy P
    let Qinf := pointQInfty hfin hα hdeg β hgen hy
    IsNonSplitSingularity k C Q ∧
      singularLocus k C = (if g = 1 ∨ 4 ≤ g then {Q, Qinf} else {Q}) ∧
      arithmeticGenus k C = g + 1 + singularityDegree k C Qinf ∧
      (C ↘ Spec (.of k)).numberOfRationalPoints k =
        Nat.card {R : Place k F | R.degree = 1} + 1 ∧
      (C ↘ Spec (.of k)).numberOfRationalPoints k =
        ((curveNormalization C) ↘ Spec (.of k)).numberOfRationalPoints k + 1 := by
  classical
  intro _ C Q Qinf
  have hnsQ := isNonSplitSingularity_pointQ hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht
  have hδQ : singularityDegree k C Q = 1 := ((isNonSplitSingularity_iff Q).mp hnsQ).2.1
  have hQneInf : Q ≠ Qinf := pointQ_ne_pointQInfty hfin hα hdeg β hgen hy hP
  have hpos_iff : 0 < singularityDegree k C Qinf ↔ g = 1 ∨ 4 ≤ g :=
    singularityDegree_pointQInfty_pos_iff hfin hα hdeg β hgen hy hg
  have hsing : singularLocus k C = (if g = 1 ∨ 4 ≤ g then {Q, Qinf} else {Q}) := by
    ext X; rw [mem_singularLocus_iff]
    obtain ⟨R, rfl⟩ := exists_mainPointOfPlace_eq hfin hα hdeg β hgen hy X
    by_cases hRP : R = P
    · subst hRP; split_ifs <;> simp [Q, hδQ]
    · by_cases hRinf : R = placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy
      · subst hRinf; change 0 < singularityDegree k C Qinf ↔ _
        by_cases hg' : g = 1 ∨ 4 ≤ g <;> simp [hg', hpos_iff, Q, Qinf, hQneInf.symm]
      · by_cases hRP' : R = conjugatePlace (odd_of_eq_two_mul_add_one hdeg) hgen hy P
        · subst hRP'
          have h0 : singularityDegree k C (pointQConj hfin hα hdeg β hgen hy P) = 0 :=
            singularityDegree_pointQConj_eq_zero hfin hα hdeg β hgen hy hP h2 hg hf hβ
              hfα ht hβnot
          have hneQ : pointQConj hfin hα hdeg β hgen hy P ≠ Q :=
            (pointQ_ne_pointQConj hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht).symm
          have hneInf : pointQConj hfin hα hdeg β hgen hy P ≠ Qinf :=
            pointQConj_ne_pointQInfty hfin hα hdeg β hgen hy hP
          split_ifs <;> simp [h0, hneQ, hneInf]
        · have h0 := (affine_fiber_unique_and_smooth hfin hα hdeg β hgen hy h2 hf R hRinf
            (ord_u_eq_zero_of_ne_places hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα hRinf hRP
              hRP')).2
          have hneQ : mainPointOfPlace hfin hα hdeg β hgen hy R ≠ Q := fun h ↦
            hRP ((mainPointOfPlace_eq_pointQ_iff hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht
              R).mp h)
          have hneInf : mainPointOfPlace hfin hα hdeg β hgen hy R ≠ Qinf := fun h ↦
            hRinf ((mainPointOfPlace_eq_pointQInfty_iff hfin hα hdeg β hgen hy R).mp h)
          split_ifs <;> simp [C, h0, hneQ, hneInf]
  have hfinS := finite_singularLocus (k := k) (X := C)
  have htot : totalSingularityDegree k C = 1 + singularityDegree k C Qinf := by
    rw [totalSingularityDegree_eq_sum]
    by_cases hg' : g = 1 ∨ 4 ≤ g
    · have hS : hfinS.toFinset = {Q, Qinf} := by ext X; simp [hsing, hg']
      rw [hS, Finset.sum_pair hQneInf, hδQ]
    · have hS : hfinS.toFinset = {Q} := by ext X; simp [hsing, hg']
      have h0 : singularityDegree k C Qinf = 0 := Nat.eq_zero_of_not_pos (mt hpos_iff.mp hg')
      rw [hS, Finset.sum_singleton, hδQ, h0]
  have harith : arithmeticGenus k C = g + 1 + singularityDegree k C Qinf := by
    rw [arithmeticGenus_def, geometricGenus_mainCurve hfin hα hdeg β hgen hy h2 hf, htot]; omega
  have hpts_norm := numberOfRationalPoints_eq_normalization_add_finset_sum (k := k) (X := C)
  have hsum_pts : (∑ X ∈ hfinS.toFinset.filter (IsRationalPoint k C),
      ((1 : ℤ) - (rationalBranchCount k C X : ℤ))) = 1 := by
    have hratQ : IsRationalPoint k C Q := ((isNonSplitSingularity_iff Q).mp hnsQ).1
    have hratInf : IsRationalPoint k C Qinf := isRationalPoint_pointQInfty hfin hα hdeg β hgen hy
    have haQ : rationalBranchCount k C Q = 0 := rationalBranchCount_eq_zero_of_isNonSplit hnsQ
    have haInf : rationalBranchCount k C Qinf = 1 :=
      rationalBranchCount_pointQInfty hfin hα hdeg β hgen hy
    by_cases hg' : g = 1 ∨ 4 ≤ g
    · have hS : hfinS.toFinset.filter (IsRationalPoint k C) = {Q, Qinf} := by
        ext X; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, hsing, hg', ↓reduceIte,
          Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.elim (fun e ↦ e ▸ hratQ) (fun e ↦ e ▸ hratInf)⟩⟩
      rw [hS, Finset.sum_pair hQneInf, haQ, haInf]; norm_num
    · have hS : hfinS.toFinset.filter (IsRationalPoint k C) = {Q} := by
        ext X; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, hsing, hg', ↓reduceIte,
          Set.mem_singleton_iff, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hratQ⟩⟩
      rw [hS, Finset.sum_singleton, haQ]; norm_num
  rw [hsum_pts] at hpts_norm
  have hpts1 : (C ↘ Spec (.of k)).numberOfRationalPoints k =
      Nat.card {R : Place k F | R.degree = 1} + 1 := by
    dsimp only [C] at hpts_norm ⊢
    rw [← natCard_rationalPlaces_mainCurve hfin hα hdeg β hgen hy]; omega
  refine ⟨hnsQ, hsing, harith, hpts1, ?_⟩
  rw [numberOfRationalPoints_curveNormalization_eq_natCard_rationalPlaces,
    natCard_rationalPlaces_mainCurve, hpts1]

/-- **Theorem 3.3(d)** (`β ∈ k`): exact singular locus, arithmetic genus `g + 2 + δ_{Q_∞}`, and
rational point count `#C(k) = #C̃(k) + 2`. -/
theorem thm_construction_d (hβmem : β ∈ Set.range (algebraMap k k₂)) :
    let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα hdeg β hgen hy
    let C := mainCurve hfin hα hdeg β hgen hy
    let Q := pointQ hfin hα hdeg β hgen hy P
    let Q' := pointQConj hfin hα hdeg β hgen hy P
    let Qinf := pointQInfty hfin hα hdeg β hgen hy
    IsNonSplitSingularity k C Q ∧ IsNonSplitSingularity k C Q' ∧
      singularLocus k C = (if g = 1 ∨ 4 ≤ g then {Q, Q', Qinf} else {Q, Q'}) ∧
      arithmeticGenus k C = g + 2 + singularityDegree k C Qinf ∧
      (C ↘ Spec (.of k)).numberOfRationalPoints k =
        Nat.card {R : Place k F | R.degree = 1} + 2 ∧
      (C ↘ Spec (.of k)).numberOfRationalPoints k =
        ((curveNormalization C) ↘ Spec (.of k)).numberOfRationalPoints k + 2 := by
  classical
  intro _ C Q Q' Qinf
  have hnsQ := isNonSplitSingularity_pointQ hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht
  have hnsQ' := isNonSplitSingularity_pointQConj hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht hβmem
  have hδQ : singularityDegree k C Q = 1 := ((isNonSplitSingularity_iff Q).mp hnsQ).2.1
  have hδQ' : singularityDegree k C Q' = 1 := ((isNonSplitSingularity_iff Q').mp hnsQ').2.1
  have hQneQ' : Q ≠ Q' := pointQ_ne_pointQConj hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht
  have hQneInf : Q ≠ Qinf := pointQ_ne_pointQInfty hfin hα hdeg β hgen hy hP
  have hQ'neInf : Q' ≠ Qinf := pointQConj_ne_pointQInfty hfin hα hdeg β hgen hy hP
  have hpos_iff : 0 < singularityDegree k C Qinf ↔ g = 1 ∨ 4 ≤ g :=
    singularityDegree_pointQInfty_pos_iff hfin hα hdeg β hgen hy hg
  have hsing : singularLocus k C = (if g = 1 ∨ 4 ≤ g then {Q, Q', Qinf} else {Q, Q'}) := by
    ext X; rw [mem_singularLocus_iff]
    obtain ⟨R, rfl⟩ := exists_mainPointOfPlace_eq hfin hα hdeg β hgen hy X
    by_cases hRP : R = P
    · subst hRP; split_ifs <;> simp [Q, hδQ]
    · by_cases hRP' : R = conjugatePlace (odd_of_eq_two_mul_add_one hdeg) hgen hy P
      · subst hRP'; split_ifs <;> simp [Q', hδQ']
      · by_cases hRinf : R = placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy
        · subst hRinf; change 0 < singularityDegree k C Qinf ↔ _
          by_cases hg' : g = 1 ∨ 4 ≤ g <;>
            simp [hg', hpos_iff, Q, Q', Qinf, hQneInf.symm, hQ'neInf.symm]
        · have h0 := (affine_fiber_unique_and_smooth hfin hα hdeg β hgen hy h2 hf R hRinf
            (ord_u_eq_zero_of_ne_places hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα hRinf hRP
              hRP')).2
          have hneQ : mainPointOfPlace hfin hα hdeg β hgen hy R ≠ Q := fun h ↦
            hRP ((mainPointOfPlace_eq_pointQ_iff hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht
              R).mp h)
          have hneQ' : mainPointOfPlace hfin hα hdeg β hgen hy R ≠ Q' := fun h ↦
            hRP' ((mainPointOfPlace_eq_pointQConj_iff hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht
              R).mp h)
          have hneInf : mainPointOfPlace hfin hα hdeg β hgen hy R ≠ Qinf := fun h ↦
            hRinf ((mainPointOfPlace_eq_pointQInfty_iff hfin hα hdeg β hgen hy R).mp h)
          split_ifs <;> simp [C, h0, hneQ, hneQ', hneInf]
  have hfinS := finite_singularLocus (k := k) (X := C)
  have htot : totalSingularityDegree k C = 2 + singularityDegree k C Qinf := by
    rw [totalSingularityDegree_eq_sum]
    by_cases hg' : g = 1 ∨ 4 ≤ g
    · have hS : hfinS.toFinset = {Q, Q', Qinf} := by ext X; simp [hsing, hg']
      rw [hS, Finset.sum_insert (by simp [hQneQ', hQneInf]), Finset.sum_pair hQ'neInf, hδQ, hδQ']
      omega
    · have hS : hfinS.toFinset = {Q, Q'} := by ext X; simp [hsing, hg']
      have h0 : singularityDegree k C Qinf = 0 := Nat.eq_zero_of_not_pos (mt hpos_iff.mp hg')
      rw [hS, Finset.sum_pair hQneQ', hδQ, hδQ', h0]
  have harith : arithmeticGenus k C = g + 2 + singularityDegree k C Qinf := by
    rw [arithmeticGenus_def, geometricGenus_mainCurve hfin hα hdeg β hgen hy h2 hf, htot]; omega
  have hpts_norm := numberOfRationalPoints_eq_normalization_add_finset_sum (k := k) (X := C)
  have hsum_pts : (∑ X ∈ hfinS.toFinset.filter (IsRationalPoint k C),
      ((1 : ℤ) - (rationalBranchCount k C X : ℤ))) = 2 := by
    have hratQ : IsRationalPoint k C Q := ((isNonSplitSingularity_iff Q).mp hnsQ).1
    have hratQ' : IsRationalPoint k C Q' := ((isNonSplitSingularity_iff Q').mp hnsQ').1
    have hratInf : IsRationalPoint k C Qinf := isRationalPoint_pointQInfty hfin hα hdeg β hgen hy
    have haQ : rationalBranchCount k C Q = 0 := rationalBranchCount_eq_zero_of_isNonSplit hnsQ
    have haQ' : rationalBranchCount k C Q' = 0 := rationalBranchCount_eq_zero_of_isNonSplit hnsQ'
    have haInf : rationalBranchCount k C Qinf = 1 :=
      rationalBranchCount_pointQInfty hfin hα hdeg β hgen hy
    by_cases hg' : g = 1 ∨ 4 ≤ g
    · have hS : hfinS.toFinset.filter (IsRationalPoint k C) = {Q, Q', Qinf} := by
        ext X; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, hsing, hg', ↓reduceIte,
          Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
        refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
        rcases h with rfl | rfl | rfl <;> assumption
      rw [hS, Finset.sum_insert (by simp [hQneQ', hQneInf]), Finset.sum_pair hQ'neInf,
        haQ, haQ', haInf]; norm_num
    · have hS : hfinS.toFinset.filter (IsRationalPoint k C) = {Q, Q'} := by
        ext X; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, hsing, hg', ↓reduceIte,
          Set.mem_insert_iff, Set.mem_singleton_iff, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.elim (fun e ↦ e ▸ hratQ) (fun e ↦ e ▸ hratQ')⟩⟩
      rw [hS, Finset.sum_pair hQneQ', haQ, haQ']; norm_num
  rw [hsum_pts] at hpts_norm
  have hpts2 : (C ↘ Spec (.of k)).numberOfRationalPoints k =
      Nat.card {R : Place k F | R.degree = 1} + 2 := by
    dsimp only [C] at hpts_norm ⊢
    rw [← natCard_rationalPlaces_mainCurve hfin hα hdeg β hgen hy]; omega
  refine ⟨hnsQ, hnsQ', hsing, harith, hpts2, ?_⟩
  rw [numberOfRationalPoints_curveNormalization_eq_natCard_rationalPlaces,
    natCard_rationalPlaces_mainCurve, hpts2]

/-- **Theorem 3.3(f) (`2 ≤ g ≤ 3`)**: `mainCurve` attains the Aubry–Perret bound over `k` if and
only if its normalization `C̃` is maximal over `k`. -/
theorem thm_construction_f_le_three (hg2 : 2 ≤ g) (hg3 : g ≤ 3) :
    let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα hdeg β hgen hy
    IsMaximalCurve k (mainCurve hfin hα hdeg β hgen hy) ↔
      IsMaximalCurve k (curveNormalization (mainCurve hfin hα hdeg β hgen hy)) := by
  intro _
  set C := mainCurve hfin hα hdeg β hgen hy
  have hgeom := geometricGenus_mainCurve hfin hα hdeg β hgen hy h2 hf
  have hδ0 := singularityDegree_pointQInfty_eq_zero hfin hα hdeg β hgen hy hg2 hg3
  rw [isMaximalCurve_iff, isMaximalCurve_iff, geometricGenus_curveNormalization,
    arithmeticGenus_curveNormalization, Nat.sub_self, add_zero, hgeom]
  by_cases hβm : β ∈ Set.range (algebraMap k k₂)
  · obtain ⟨_, _, _, harith, _, hpts⟩ :=
      thm_construction_d hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht hβm
    rw [hpts, harith, hδ0]; omega
  · obtain ⟨_, _, harith, _, hpts⟩ :=
      thm_construction_c hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht hβm
    rw [hpts, harith, hδ0]; omega

/-- **Theorem 3.3(f) (`g = 1` or `g ≥ 4`)**: `mainCurve` never attains the Aubry–Perret bound over
`k`; when `C̃` is maximal over `k`, `#C(k) = q + 1 + g ⌊2√q⌋ + (π - g) - δ_{Q_∞}`. -/
theorem thm_construction_f_not_maximal (hg' : g = 1 ∨ 4 ≤ g) :
    let _ : (mainCurve hfin hα hdeg β hgen hy).IsCurveOver k :=
      isCurveOver_mainCurve hfin hα hdeg β hgen hy
    let C := mainCurve hfin hα hdeg β hgen hy
    let Qinf := pointQInfty hfin hα hdeg β hgen hy
    ¬ IsMaximalCurve k C ∧
      (IsMaximalCurve k (curveNormalization C) →
        (C ↘ Spec (.of k)).numberOfRationalPoints k =
          Nat.card k + 1 + g * Nat.floor (2 * Real.sqrt (Nat.card k : ℝ)) +
            (arithmeticGenus k C - g) - singularityDegree k C Qinf) := by
  intro _ C Qinf
  have hgeom := geometricGenus_mainCurve hfin hα hdeg β hgen hy h2 hf
  have hδpos : 0 < singularityDegree k C Qinf :=
    (singularityDegree_pointQInfty_pos_iff hfin hα hdeg β hgen hy hg).mpr hg'
  have hrel : (C ↘ Spec (.of k)).numberOfRationalPoints k + singularityDegree k C Qinf =
      ((curveNormalization C) ↘ Spec (.of k)).numberOfRationalPoints k +
        (arithmeticGenus k C - g) := by
    dsimp only [C, Qinf]
    by_cases hβm : β ∈ Set.range (algebraMap k k₂)
    · obtain ⟨_, _, _, harith, _, hpts⟩ :=
        thm_construction_d hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht hβm
      rw [hpts, harith]; omega
    · obtain ⟨_, _, harith, _, hpts⟩ :=
        thm_construction_c hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht hβm
      rw [hpts, harith]; omega
  refine ⟨fun hmax ↦ ?_, fun hmaxN ↦ ?_⟩
  · have hbound := aubry_perret_bound (k := k) (X := curveNormalization C)
      ⟨(algebraMap k _).injective, fun {a} ↦
        ⟨fun ha ↦ by
          let e := curveNormalizationFunctionFieldEquiv k C
          have hex := isIntegrallyClosedIn_mainCurve hfin hα hdeg β hgen hy
          obtain ⟨c, hc⟩ := hex.isIntegral_iff.mp (ha.map e.toAlgHom)
          exact ⟨c, e.injective ((e.commutes c).trans hc)⟩,
        fun ⟨c, hc⟩ ↦ hc ▸ isIntegral_algebraMap⟩⟩
    rw [geometricGenus_curveNormalization, arithmeticGenus_curveNormalization, Nat.sub_self,
      add_zero, hgeom] at hbound
    rw [isMaximalCurve_iff, hgeom] at hmax; omega
  · rw [isMaximalCurve_iff, geometricGenus_curveNormalization, arithmeticGenus_curveNormalization,
      Nat.sub_self, add_zero, hgeom] at hmaxN
    omega

/-- **Corollary 4.5 at `Q`**: for the coordinate functions `x`,
`y`, `u = φ(x)` of the hyperelliptic model, `x ∉ 𝒪_{C,Q}`, `y ∈ 𝒪_{C,Q} ↔ β ∈ k`, and
`u ∈ 𝒪_{C,Q}`, with poles only at `P_∞` of orders `2`, `2g + 1`, and `4`. -/
theorem cor_standardfunctions_pointQ :
    let eC := mainCurveFunctionFieldEquiv hfin hα hdeg β hgen hy
    let C := mainCurve hfin hα hdeg β hgen hy
    let Q := pointQ hfin hα hdeg β hgen hy P
    let Pinf := placeInfty (odd_of_eq_two_mul_add_one hdeg) hgen hy
    eC.symm (coordX k F) ∉ localSubring k C Q ∧
      (eC.symm y ∈ localSubring k C Q ↔ β ∈ Set.range (algebraMap k k₂)) ∧
      eC.symm (polyToF k F (minpoly k α)) ∈ localSubring k C Q ∧
      Pinf.ord (coordX k F) = -2 ∧
      Pinf.ord y = -(2 * (g : ℤ) + 1) ∧
      Pinf.ord (polyToF k F (minpoly k α)) = -4 := by
  intro eC C Q Pinf
  have hodd := odd_of_eq_two_mul_add_one hdeg
  have hPdeg := (degree_eq_two_and_fibre_over_minpoly h2 hfin hα hg hf hdeg hβ hfα hgen hy hP).1
  have hPinf := ne_placeInfty_of_restrict_eq_minpoly hfin hodd hgen hy hP
  have hS := stalkSubalgebra_pointQ_eq hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht
  refine ⟨?_, ?_, ?_, ord_placeInfty_coordX hodd hgen hy, ord_placeInfty_y hdeg hgen hy,
    ord_placeInfty_u hfin hα hdeg hgen hy⟩
  · rw [mem_localSubring_mainCurve_iff, AlgEquiv.apply_symm_apply, hS,
      mem_nonSplitNodeSubalgebra_iff]
    rintro ⟨_, hres⟩
    exact residue_coordX_notMem_range hfin hodd hgen hy hα hP hPdeg hres
  · rw [mem_localSubring_mainCurve_iff, AlgEquiv.apply_symm_apply, hS,
      mem_nonSplitNodeSubalgebra_iff]
    exact ⟨fun ⟨_, hres⟩ ↦ (residue_y_mem_range_iff hfin hodd hgen hy hα hP hPdeg ht).mp hres,
      fun hβm ↦ ⟨y_mem_integers_of_ne_placeInfty hodd hgen hy hPinf,
        (residue_y_mem_range_iff hfin hodd hgen hy hα hP hPdeg ht).mpr hβm⟩⟩
  · rw [mem_localSubring_mainCurve_iff, AlgEquiv.apply_symm_apply, hS,
      mem_nonSplitNodeSubalgebra_iff_exists_const]
    exact ⟨0, Or.inr (by
      rw [map_zero, sub_zero, ord_polyToF_minpoly_eq_one hfin hodd hgen hy hP h2 hf hfα]; norm_num)⟩

/-- **Corollary 4.5 at `Q⁻`** (when `β ∈ k`):
`x ∉ 𝒪_{C,Q⁻}`, `y ∈ 𝒪_{C,Q⁻}`, and `u = φ(x) ∈ 𝒪_{C,Q⁻}`. -/
theorem cor_standardfunctions_pointQConj (hβmem : β ∈ Set.range (algebraMap k k₂)) :
    let eC := mainCurveFunctionFieldEquiv hfin hα hdeg β hgen hy
    let C := mainCurve hfin hα hdeg β hgen hy
    let Q' := pointQConj hfin hα hdeg β hgen hy P
    eC.symm (coordX k F) ∉ localSubring k C Q' ∧
      eC.symm y ∈ localSubring k C Q' ∧
      eC.symm (polyToF k F (minpoly k α)) ∈ localSubring k C Q' := by
  intro eC C Q'
  have hodd := odd_of_eq_two_mul_add_one hdeg
  have hPdeg := (degree_eq_two_and_fibre_over_minpoly h2 hfin hα hg hf hdeg hβ hfα hgen hy hP).1
  set P' := conjugatePlace hodd hgen hy P
  have hP'r : P'.restrict k (RatFunc k) =
      Place.adicOfIrreducible (irreducible_minpoly_quad hfin α) := by
    rw [restrict_conjugatePlace, hP]
  have hP'inf := conjugate_ne_placeInfty hfin hodd hgen hy hP
  have hS := stalkSubalgebra_pointQConj_eq hfin hα hdeg β hgen hy hP h2 hg hf hβ hfα ht hβmem
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_localSubring_mainCurve_iff, AlgEquiv.apply_symm_apply, hS,
      mem_nonSplitNodeSubalgebra_iff]
    rintro ⟨_, hres⟩
    exact residue_coordX_conjugate_notMem_range hfin hodd hgen hy hα hP hPdeg hres
  · rw [mem_localSubring_mainCurve_iff, AlgEquiv.apply_symm_apply, hS,
      mem_nonSplitNodeSubalgebra_iff]
    obtain ⟨b, hb⟩ := hβmem
    refine ⟨y_mem_integers_of_ne_placeInfty hodd hgen hy hP'inf, -b, ?_⟩
    set e' := residueFieldEquivConjugate hfin hodd hgen hy hα hP hPdeg
    rw [← residueFieldEquivConjugate_neg_beta hfin hodd hgen hy hα hP hPdeg ht, ← e'.commutes (-b),
      map_neg, hb]
  · rw [mem_localSubring_mainCurve_iff, AlgEquiv.apply_symm_apply, hS,
      mem_nonSplitNodeSubalgebra_iff_exists_const]
    exact ⟨0, Or.inr (by
      rw [map_zero, sub_zero, ord_polyToF_minpoly_eq_one hfin hodd hgen hy hP'r h2 hf hfα]
      norm_num)⟩

end MainTheoremAndCorollary

end Papers.arxiv_2609_22557
