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

public import PaperLib.FieldTheory.FunctionField.SerreBound
public import Papers.arxiv_2609_22557.CurveNormalization

import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import TauCeti.AlgebraicGeometry.Scheme.Place.Basic
import TauCeti.FieldTheory.FunctionField.Place.BoundedDegree
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed

/-!
# Singular Curves over Finite Fields, Non-Split Singularities, and Value Semigroups

This module formalizes Sections 2.1–2.3 of Hilario, Salomão, and Martins (arXiv:2609.22557v3):
the rational point-count identity, the Aubry–Perret bound, maximal singular curves, the
Aubry–Iezzi characterization of maximal singular curves, the local-ring characterization of
non-split singularities, and value semigroups of rational unibranch points.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace TauCeti TauCeti.AlgebraicGeometry

namespace Papers.arxiv_2609_22557

universe u

section PointCountAndMaximality

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

/-- A nonsingular codimension-one point `Q` (`δ_Q = 0`) is unibranch and its unique branch has
degree equal to `deg(Q)`. -/
theorem branches_of_singularityDegree_eq_zero [X.IsCurveOver k] (Q : CodimensionOnePoint X)
    (h0 : singularityDegree k X Q = 0) :
    IsUnibranch k X Q ∧ ∀ P ∈ branches k X Q, P.degree = pointDegree k X Q := by
  have : IsDiscreteValuationRing (X.presheaf.stalk (Q : X)) :=
    (singularityDegree_eq_zero_iff_isDiscreteValuationRing (k := k) Q).mp h0
  have hint_eq : ∀ P ∈ branches k X Q,
      (P.integers : Set X.functionField) = (localSubring k X Q : Set X.functionField) := by
    intro P hP; ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ((mem_branches_iff Q P).mp hP).1 hz⟩
    by_contra hnot
    have hz0 : z ≠ 0 := fun h ↦ hnot (h ▸ (localSubring k X Q).zero_mem)
    obtain ⟨ab, hab⟩ := IsLocalization.surj (nonZeroDivisors (X.presheaf.stalk (Q : X))) z
    obtain ⟨a, b⟩ := ab
    change z * algebraMap (X.presheaf.stalk (Q : X)) X.functionField b.1 =
      algebraMap (X.presheaf.stalk (Q : X)) X.functionField a at hab
    have hb0 : algebraMap (X.presheaf.stalk (Q : X)) X.functionField b.1 ≠ 0 :=
      fun h0 ↦ nonZeroDivisors.ne_zero b.2
        (IsFractionRing.injective (X.presheaf.stalk (Q : X)) X.functionField (h0.trans (map_zero
          _).symm))
    have hinv : z⁻¹ ∈ localSubring k X Q := by
      obtain ⟨c, hca | hcb⟩ := ValuationRing.cond a b.1
      · refine (mem_localSubring_iff Q z⁻¹).mpr ⟨c, mul_left_cancel₀ (mul_ne_zero hz0 hb0) ?_⟩
        calc (z * algebraMap _ X.functionField b.1) *
              algebraMap (X.presheaf.stalk (Q : X)) X.functionField c
            = algebraMap _ X.functionField (a * c) := by rw [hab, map_mul]
          _ = algebraMap _ X.functionField b.1 := by rw [hca]
          _ = (z * algebraMap _ X.functionField b.1) * z⁻¹ := by
              rw [mul_comm z, mul_assoc, mul_inv_cancel₀ hz0, mul_one]
      · have hza : z = algebraMap (X.presheaf.stalk (Q : X)) X.functionField c :=
          mul_right_cancel₀ hb0 (by rw [hab, ← hcb, map_mul, mul_comm])
        exact (hnot ((mem_localSubring_iff Q z).mpr ⟨c, hza.symm⟩)).elim
    have hnu : ¬ IsUnit (⟨z⁻¹, hinv⟩ : localSubring k X Q) := fun ⟨u, hu⟩ ↦ hnot (by
      have hzu_inv : z⁻¹ = (u.1 : X.functionField) := (congrArg Subtype.val hu).symm
      have hzu : z = ((↑u⁻¹ : localSubring k X Q) : X.functionField) :=
        mul_left_cancel₀ (inv_ne_zero hz0)
        (by rw [inv_mul_cancel₀ hz0, hzu_inv]
            exact (congrArg (fun x : localSubring k X Q ↦ (x : X.functionField)) u.mul_inv).symm)
      exact hzu ▸ (↑u⁻¹ : localSubring k X Q).2)
    have h1 : (1 : WithZero (Multiplicative ℤ)) < 1 := calc
      1 = P.valuation (z * z⁻¹) := by rw [mul_inv_cancel₀ hz0, map_one]
      _ = P.valuation z * P.valuation z⁻¹ := map_mul _ _ _
      _ ≤ 1 * P.valuation z⁻¹ := by gcongr; exact P.mem_integers_iff.mp hz
      _ < 1 := by simpa using (((mem_branches_iff Q P).mp hP).2 z⁻¹ hinv).mpr hnu
    exact lt_irrefl 1 h1
  refine ⟨(isUnibranch_def Q).mpr ⟨fun P₁ hP₁ P₂ hP₂ ↦
      Place.integers_injective (SetLike.ext_iff.mpr fun z ↦ by
        rw [← SetLike.mem_coe, hint_eq P₁ hP₁, ← hint_eq P₂ hP₂]; rfl),
      branches_nonempty Q⟩,
    fun P hP ↦ ?_⟩
  let e : X.presheaf.stalk (Q : X) ≃+* P.integers :=
    (stalkEquivLocalSubring k X Q).toRingEquiv.trans (RingEquiv.subringCongr
      (show (localSubring k X Q).toSubring = P.integers.toSubring from
        Subring.ext fun w ↦ Set.ext_iff.mp (hint_eq P hP).symm w))
  have : IsLocalHom e.toRingHom := ⟨fun _ ha ↦ by simpa using e.symm.toRingHom.isUnit_map ha⟩
  let eRes : X.residueField (Q : X) ≃ₐ[k] P.ResidueField :=
    { IsLocalRing.ResidueField.mapEquiv e with
      commutes' := fun c ↦ (IsLocalRing.ResidueField.map_residue e.toRingHom _).trans (congrArg _
        (Subtype.ext (by
          change (stalkEquivLocalSubring k X Q (algebraMap k _ c) : X.functionField) =
            algebraMap k X.functionField c
          rw [coe_stalkEquivLocalSubring,
            ← IsScalarTower.algebraMap_apply k (X.presheaf.stalk (Q : X)) X.functionField]))) }
  rw [P.degree_eq_finrank, pointDegree_def, Scheme.residueDegree_over_eq_finrank]
  exact eRes.symm.toLinearEquiv.finrank_eq

/-- If a branch `P` over `Q` has degree `1`, then `Q` is a `k`-rational point. -/
theorem isRationalPoint_of_mem_branches_of_degree_eq_one [X.IsCurveOver k]
    (Q : CodimensionOnePoint X) (P : Place k X.functionField)
    (hP : P ∈ branches k X Q) (hdeg : P.degree = 1) : IsRationalPoint k X Q := by
  obtain ⟨hle, hdom⟩ := (mem_branches_iff Q P).mp hP
  let φ : X.presheaf.stalk (Q : X) →+* P.integers :=
    { toFun := fun a ↦
        ⟨algebraMap _ X.functionField a, hle ((mem_localSubring_iff Q _).mpr ⟨a, rfl⟩)⟩,
      map_one' := Subtype.ext (map_one _), map_mul' := fun _ _ ↦ Subtype.ext (map_mul _ _ _),
      map_zero' := Subtype.ext (map_zero _), map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _) }
  have : IsLocalHom φ := ⟨fun a ha ↦ by
    have hv : P.valuation (algebraMap (X.presheaf.stalk (Q : X)) X.functionField a) = 1 :=
      P.isUnit_iff_valuation_eq_one.mp ha
    have hz : algebraMap (X.presheaf.stalk (Q : X)) X.functionField a ∈ localSubring k X Q :=
      (mem_localSubring_iff Q _).mpr ⟨a, rfl⟩
    have hu := not_not.mp ((hdom _ hz).not.mp (by rw [hv]; exact lt_irrefl 1))
    have hu' : IsUnit (stalkEquivLocalSubring k X Q a) :=
      (Subtype.ext (coe_stalkEquivLocalSubring Q a).symm :
        (⟨_, hz⟩ : localSubring k X Q) = stalkEquivLocalSubring k X Q a) ▸ hu
    simpa using hu'.map (stalkEquivLocalSubring k X Q).symm.toRingHom⟩
  let ψ : X.residueField (Q : X) →ₐ[k] P.ResidueField :=
    { IsLocalRing.ResidueField.map φ with
      commutes' := fun c ↦ (IsLocalRing.ResidueField.map_residue φ _).trans (congrArg _
        (Subtype.ext (IsScalarTower.algebraMap_apply k (X.presheaf.stalk (Q : X)) X.functionField
          c).symm)) }
  have : Module.Finite k P.ResidueField :=
    P.finiteDimensional_residueField (Scheme.IsCurveOver.isFunctionField (k := k))
  have : Module.Finite k (X.residueField (Q : X)) :=
    FiniteDimensional.of_injective ψ.toLinearMap (RingHom.injective ψ.toRingHom)
  have hle_fin := LinearMap.finrank_le_finrank_of_injective (f :=
    ψ.toLinearMap) (RingHom.injective ψ.toRingHom)
  rw [← P.degree_eq_finrank, hdeg] at hle_fin
  have : 0 < Module.finrank k (X.residueField (Q : X)) := Module.finrank_pos
  rw [isRationalPoint_iff, pointDegree_def, Scheme.residueDegree_over_eq_finrank]; omega

private def branchOfPlace [X.IsCurveOver k] (P : Place k X.functionField) : CodimensionOnePoint X :=
  ⟨curveNormalizationHom X ((normalizationEquivPlace k X).symm P : curveNormalization X),
    coheight_curveNormalizationHom_eq_one (k := k) (X :=
      X) _ ((normalizationEquivPlace k X).symm P).2⟩

private theorem mem_branches_iff_branchOfPlace_eq [X.IsCurveOver k] (Q : CodimensionOnePoint X)
    (P : Place k X.functionField) : P ∈ branches k X Q ↔ branchOfPlace (k := k) P = Q :=
  (mem_branches_iff_curveNormalizationHom_symm Q P).trans
    (Subtype.ext_iff (a1 := branchOfPlace (k := k) P) (a2 := Q)).symm

/-- **Equation (2)**: rational point-count identity relating `#X(k)`
and `#X̃(k)` via a finite sum over rational singular points. -/
theorem numberOfRationalPoints_eq_normalization_add_finset_sum [Finite k] [X.IsCurveOver k] :
    ((X ↘ Spec (.of k)).numberOfRationalPoints k : ℤ) =
      (Nat.card {P : Place k X.functionField | P.degree = 1} : ℤ) +
        ∑ Q ∈ @Finset.filter _ (IsRationalPoint k X) (Classical.decPred _)
          (finite_singularLocus (k := k) (X := X)).toFinset,
          ((1 : ℤ) - (rationalBranchCount k X Q : ℤ)) := by
  classical
  have hfinP : {P : Place k X.functionField | P.degree = 1}.Finite :=
    (Place.finite_setOf_degree_le (Scheme.IsCurveOver.isFunctionField (k := k)) 1).subset fun _ h ↦
      h.le
  have hfinS := finite_singularLocus (k := k) (X := X)
  let U : Finset (CodimensionOnePoint X) :=
    hfinS.toFinset ∪ hfinP.toFinset.image (branchOfPlace (k := k))
  have hcardP : Nat.card {P : Place k X.functionField | P.degree = 1} =
      ∑ Q ∈ U, rationalBranchCount k X Q := by
    have : ∀ Q : U, Finite {P : Place k X.functionField | P ∈ branches k X Q.1 ∧ P.degree = 1} :=
      fun Q ↦ ((branches_finite Q.1).subset fun _ h ↦ (Set.mem_ofPred.mp h).1).to_subtype
    rw [Nat.card_congr (show {P : Place k X.functionField | P.degree = 1} ≃
        Σ Q : U, {P : Place k X.functionField | P ∈ branches k X Q.1 ∧ P.degree = 1} from
      { toFun := fun ⟨P, hP⟩ ↦ ⟨⟨branchOfPlace (k := k) P, Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨P, hfinP.mem_toFinset.mpr hP, rfl⟩)⟩,
          ⟨P, (mem_branches_iff_branchOfPlace_eq _ P).mpr rfl, hP⟩⟩,
        invFun := fun ⟨_, ⟨P, _, hP⟩⟩ ↦ ⟨P, hP⟩, left_inv := fun _ ↦ Subtype.ext rfl,
        right_inv := fun ⟨⟨Q, _⟩, ⟨P, hPQ, _⟩⟩ ↦ by
          have := (mem_branches_iff_branchOfPlace_eq Q P).mp hPQ; subst this; rfl }),
      Nat.card_sigma, ← Finset.sum_coe_sort U (rationalBranchCount k X)]
    exact Finset.sum_congr rfl fun _ _ ↦ (rationalBranchCount_def _).symm
  have hcardQ : Nat.card {Q : CodimensionOnePoint X | IsRationalPoint k X Q} =
      ∑ Q ∈ U, if IsRationalPoint k X Q then 1 else 0 := by
    have hsubU : {Q : CodimensionOnePoint X | IsRationalPoint k X Q} ⊆ (U : Set _) := fun Q hQ ↦ by
      by_cases hsing : Q ∈ singularLocus k X
      · exact Finset.mem_coe.mpr (Finset.mem_union_left _ (hfinS.mem_toFinset.mpr hsing))
      · obtain ⟨huni, hdeg⟩ := branches_of_singularityDegree_eq_zero Q
          (Nat.eq_zero_of_not_pos ((mem_singularLocus_iff Q).not.mp hsing))
        obtain ⟨_, ⟨P, hP⟩⟩ := (isUnibranch_def Q).mp huni
        exact Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨P, hfinP.mem_toFinset.mpr ((hdeg P hP).trans ((isRationalPoint_iff Q).mp hQ)),
            (mem_branches_iff_branchOfPlace_eq Q P).mp hP⟩))
    have : Fintype {Q : CodimensionOnePoint X | IsRationalPoint k X Q} :=
      (U.finite_toSet.subset hsubU).fintype
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card,
      show ({Q : CodimensionOnePoint X | IsRationalPoint k X Q} : Set _).toFinset =
        U.filter (IsRationalPoint k X) by
        ext Q; simp only [Set.mem_toFinset, Set.mem_ofPred, Finset.mem_filter]
        exact ⟨fun h ↦ ⟨hsubU h, h⟩, fun h ↦ h.2⟩, Finset.card_filter]
  have hext : (∑ Q ∈ hfinS.toFinset.filter (IsRationalPoint k X),
    ((1 : ℤ) - (rationalBranchCount k X Q : ℤ))) =
      ∑ Q ∈ U, if Q ∈ hfinS.toFinset.filter (IsRationalPoint k X) then
        (1 : ℤ) - (rationalBranchCount k X Q : ℤ) else 0 := by
    rw [← Finset.sum_filter, show U.filter (· ∈ hfinS.toFinset.filter (IsRationalPoint k X)) =
      hfinS.toFinset.filter (IsRationalPoint k X) by
      ext Q; simp only [Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨((Finset.filter_subset _ _).trans Finset.subset_union_left)
        (Finset.mem_filter.mpr h), h⟩⟩]
  rw [numberOfRationalPoints_eq_natCard_isRationalPoint, hcardQ, hcardP, Nat.cast_sum, Nat.cast_sum,
    hext, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun Q _ ↦ ?_
  by_cases hsing : Q ∈ singularLocus k X
  · have hmemS : Q ∈ hfinS.toFinset := hfinS.mem_toFinset.mpr hsing
    by_cases hrat : IsRationalPoint k X Q
    · simp only [Finset.mem_filter, hmemS, hrat, and_self, ↓reduceIte]; ring
    · have ha0 : rationalBranchCount k X Q = 0 := by
        have hemp : {P : Place k X.functionField | P ∈ branches k X Q ∧ P.degree = 1} = ∅ :=
          Set.eq_empty_of_forall_notMem fun P ⟨hP, hd⟩ ↦
            hrat (isRationalPoint_of_mem_branches_of_degree_eq_one Q P hP hd)
        simp [rationalBranchCount_def, hemp]
      simp only [Finset.mem_filter, hmemS, hrat, and_false, ↓reduceIte, ha0, Nat.cast_zero,
        add_zero]
  · have hmemS : Q ∉ hfinS.toFinset := fun h ↦ hsing (hfinS.mem_toFinset.mp h)
    obtain ⟨huni, hdeg⟩ := branches_of_singularityDegree_eq_zero Q
      (Nat.eq_zero_of_not_pos ((mem_singularLocus_iff Q).not.mp hsing))
    obtain ⟨hsubB, ⟨P₀, hP₀⟩⟩ := (isUnibranch_def Q).mp huni
    by_cases hrat : IsRationalPoint k X Q
    · have ha1 : rationalBranchCount k X Q = 1 := by
        have hsingB : {P : Place k X.functionField | P ∈ branches k X Q ∧ P.degree = 1} = {P₀} :=
          Set.Subset.antisymm (fun _ h ↦ hsubB h.1 hP₀)
            (Set.singleton_subset_iff.mpr
              ⟨hP₀, (hdeg P₀ hP₀).trans ((isRationalPoint_iff Q).mp hrat)⟩)
        simp [rationalBranchCount_def, hsingB]
      simp only [Finset.mem_filter, hmemS, hrat, false_and, ↓reduceIte, ha1, Nat.cast_one, add_zero]
    · have ha0 : rationalBranchCount k X Q = 0 := by
        have hemp : {P : Place k X.functionField | P ∈ branches k X Q ∧ P.degree = 1} = ∅ :=
          Set.eq_empty_of_forall_notMem fun P ⟨hP, hd⟩ ↦
            hrat ((isRationalPoint_iff Q).mpr ((hdeg P hP).symm.trans hd))
        simp [rationalBranchCount_def, hemp]
      simp only [Finset.mem_filter, hmemS, hrat, false_and, ↓reduceIte, ha0, Nat.cast_zero,
        add_zero]

/-- **Equation (2)** (`finsum` form): rational point-count identity. -/
theorem numberOfRationalPoints_eq_normalization_add_sum [Finite k] [X.IsCurveOver k] :
    ((X ↘ Spec (.of k)).numberOfRationalPoints k : ℤ) =
      (Nat.card {P : Place k X.functionField | P.degree = 1} : ℤ) +
        ∑ᶠ Q : {Q : CodimensionOnePoint X | Q ∈ singularLocus k X ∧ IsRationalPoint k X Q},
          ((1 : ℤ) - (rationalBranchCount k X Q.1 : ℤ)) := by
  classical
  rw [numberOfRationalPoints_eq_normalization_add_finset_sum]
  congr 1; symm
  let S := (finite_singularLocus (k := k) (X := X)).toFinset.filter (IsRationalPoint k X)
  let e : {Q : CodimensionOnePoint X | Q ∈ singularLocus k X ∧ IsRationalPoint k X Q} ≃ S :=
    Equiv.subtypeEquivRight fun Q ↦ by
      simp [S, (finite_singularLocus (k := k) (X := X)).mem_toFinset]
  let _ : Fintype {Q : CodimensionOnePoint X | Q ∈ singularLocus k X ∧ IsRationalPoint k X Q} :=
    Fintype.ofEquiv S e.symm
  rw [finsum_eq_sum_of_fintype, ← Equiv.sum_comp e.symm]
  exact (Finset.sum_coe_sort S fun Q ↦ (1 : ℤ) - (rationalBranchCount k X Q : ℤ)).trans rfl

/-- Upper bound `#X(k) ≤ serreBound(q, g) + ∑_Q δ_Q`. -/
theorem numberOfRationalPoints_le_serreBound_add_totalSingularityDegree [Finite k]
    [X.IsCurveOver k] (hex : IsIntegrallyClosedIn k X.functionField) :
    (X ↘ Spec (.of k)).numberOfRationalPoints k ≤
      FunctionField.serreBound (Nat.card k) (geometricGenus k X) + totalSingularityDegree k X := by
  classical
  have hserreZ : (Nat.card {P : Place k X.functionField | P.degree = 1} : ℤ) ≤
      (FunctionField.serreBound (Nat.card k) (geometricGenus k X) : ℤ) := by
    rw [geometricGenus_def]
    exact Nat.cast_le.mpr (FunctionField.natCard_rationalPlaces_le_serreBound
      (Scheme.IsCurveOver.isFunctionField (k := k)) hex)
  have hfinS := finite_singularLocus (k := k) (X := X)
  have hsum_le : (∑ Q ∈ hfinS.toFinset.filter (IsRationalPoint k X),
      ((1 : ℤ) - (rationalBranchCount k X Q : ℤ))) ≤ (totalSingularityDegree k X : ℤ) := by
    rw [totalSingularityDegree_eq_sum, Nat.cast_sum]
    exact (Finset.sum_le_sum fun Q hQ ↦ by
      have : 0 < singularityDegree k X Q :=
        (mem_singularLocus_iff Q).mp (hfinS.mem_toFinset.mp (Finset.mem_filter.mp hQ).1)
      omega).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
        Nat.cast_nonneg _)
  have := numberOfRationalPoints_eq_normalization_add_finset_sum (k := k) (X := X); omega

/-- **Equation (3)**: the Aubry–Perret bound for singular curves over finite
fields. -/
theorem aubry_perret_bound [Finite k] [X.IsCurveOver k]
    (hex : IsIntegrallyClosedIn k X.functionField) :
    (X ↘ Spec (.of k)).numberOfRationalPoints k ≤
      Nat.card k + 1 + geometricGenus k X * Nat.floor (2 * Real.sqrt (Nat.card k : ℝ)) +
        (arithmeticGenus k X - geometricGenus k X) := by
  have h := numberOfRationalPoints_le_serreBound_add_totalSingularityDegree (k := k) (X := X) hex
  rw [FunctionField.serreBound_def] at h; rw [arithmeticGenus_def]; omega

variable (k X) in
/-- **Definition**: a curve `X` over a finite field `k` is maximal if it
attains the Aubry–Perret upper bound. -/
def IsMaximalCurve [IsIntegral X] : Prop :=
  (X ↘ Spec (.of k)).numberOfRationalPoints k =
    Nat.card k + 1 + geometricGenus k X * Nat.floor (2 * Real.sqrt (Nat.card k : ℝ)) +
      (arithmeticGenus k X - geometricGenus k X)

theorem isMaximalCurve_def [IsIntegral X] :
    IsMaximalCurve k X =
      ((X ↘ Spec (.of k)).numberOfRationalPoints k =
        Nat.card k + 1 + geometricGenus k X * Nat.floor (2 * Real.sqrt (Nat.card k : ℝ)) +
          (arithmeticGenus k X - geometricGenus k X)) := by rfl

@[simp]
theorem isMaximalCurve_iff [IsIntegral X] :
    IsMaximalCurve k X ↔
      (X ↘ Spec (.of k)).numberOfRationalPoints k =
        Nat.card k + 1 + geometricGenus k X * Nat.floor (2 * Real.sqrt (Nat.card k : ℝ)) +
          (arithmeticGenus k X - geometricGenus k X) := by rw [isMaximalCurve_def]

variable (k X) in
/-- **Definition**: a singular point `Q` is non-split if `Q` is
`k`-rational, `δ_Q = 1`, `Q` is unibranch, and its unique branch has degree `2`. -/
def IsNonSplitSingularity [X.IsCurveOver k] (Q : CodimensionOnePoint X) : Prop :=
  IsRationalPoint k X Q ∧ singularityDegree k X Q = 1 ∧
    IsUnibranch k X Q ∧ ∀ P ∈ branches k X Q, P.degree = 2

theorem isNonSplitSingularity_def [X.IsCurveOver k] (Q : CodimensionOnePoint X) :
    IsNonSplitSingularity k X Q =
      (IsRationalPoint k X Q ∧ singularityDegree k X Q = 1 ∧
        IsUnibranch k X Q ∧ ∀ P ∈ branches k X Q, P.degree = 2) := by rfl

@[simp]
theorem isNonSplitSingularity_iff [X.IsCurveOver k] (Q : CodimensionOnePoint X) :
    IsNonSplitSingularity k X Q ↔
      IsRationalPoint k X Q ∧ singularityDegree k X Q = 1 ∧
        IsUnibranch k X Q ∧ ∀ P ∈ branches k X Q, P.degree = 2 := by rw [isNonSplitSingularity_def]

private theorem exists_const_residue_of_isRationalPoint [X.IsCurveOver k]
    {Q : CodimensionOnePoint X} (hratQ : IsRationalPoint k X Q) {z : X.functionField}
    (hz : z ∈ localSubring k X Q) :
    ∃ c : k, ∀ (P : Place k X.functionField) (hP : P ∈ branches k X Q),
      IsLocalRing.residue P.integers ⟨z, ((mem_branches_iff Q P).mp hP).1 hz⟩ =
        algebraMap k P.ResidueField c := by
  obtain ⟨a, ha⟩ := (mem_localSubring_iff Q z).mp hz
  have h1 : Module.finrank k (X.residueField (Q : X)) = 1 := by
    simpa [isRationalPoint_iff, pointDegree_def, Scheme.residueDegree_over_eq_finrank] using hratQ
  let c : k :=
    (algEquivOfFinrankEqOne h1).symm (IsLocalRing.residue (X.presheaf.stalk (Q : X)) a)
  have hc : algebraMap k (X.residueField (Q : X)) c =
      IsLocalRing.residue (X.presheaf.stalk (Q : X)) a := by
    rw [← (algEquivOfFinrankEqOne h1).commutes c]
    exact (algEquivOfFinrankEqOne h1).apply_symm_apply _
  have hdiff_stalk : a - algebraMap k (X.presheaf.stalk (Q : X)) c ∈
      IsLocalRing.maximalIdeal (X.presheaf.stalk (Q : X)) := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub,
      show IsLocalRing.residue (X.presheaf.stalk (Q : X)) (algebraMap k _ c) =
        algebraMap k (X.residueField (Q : X)) c from
        IsScalarTower.algebraMap_apply k (X.presheaf.stalk (Q : X)) (X.residueField (Q : X)) c,
      hc, sub_self]
  have hdiff_eq : algebraMap (X.presheaf.stalk (Q : X)) X.functionField (a - algebraMap k _ c) =
      z - algebraMap k X.functionField c := by
    rw [map_sub, ha, ← IsScalarTower.algebraMap_apply k (X.presheaf.stalk (Q : X)) X.functionField]
  have hmem_diff : z - algebraMap k X.functionField c ∈ localSubring k X Q :=
    (mem_localSubring_iff Q _).mpr ⟨a - algebraMap k _ c, hdiff_eq⟩
  have hnu : ¬ IsUnit (⟨z - algebraMap k X.functionField c, hmem_diff⟩ :
      localSubring k X Q) := fun hu ↦ (IsLocalRing.mem_maximalIdeal _).mp hdiff_stalk (by
    have hu' : IsUnit (stalkEquivLocalSubring k X Q (a - algebraMap k _ c)) :=
      (Subtype.ext (hdiff_eq.symm.trans (coe_stalkEquivLocalSubring Q _).symm) :
        (⟨z - algebraMap k X.functionField c, hmem_diff⟩ : localSubring k X Q) =
          stalkEquivLocalSubring k X Q (a - algebraMap k _ c)) ▸ hu
    simpa using hu'.map (stalkEquivLocalSubring k X Q).symm.toRingHom)
  refine ⟨c, fun P hP ↦ ?_⟩
  have hv : P.valuation (z - algebraMap k X.functionField c) < 1 :=
    (((mem_branches_iff Q P).mp hP).2 _ hmem_diff).mpr hnu
  have hres0 : IsLocalRing.residue P.integers
      ⟨z - algebraMap k X.functionField c, P.mem_integers_iff.mpr hv.le⟩ = 0 :=
    P.residue_eq_zero_iff_valuation_lt_one.mpr hv
  rw [show (⟨z - algebraMap k X.functionField c, P.mem_integers_iff.mpr hv.le⟩ : P.integers) =
    ⟨z, ((mem_branches_iff Q P).mp hP).1 hz⟩ - algebraMap k P.integers c from Subtype.ext rfl,
    map_sub, sub_eq_zero] at hres0; exact hres0

/-- **Proposition 2.2**: Aubry–Iezzi characterization of
maximal singular curves over finite fields. -/
theorem isMaximal_normalization_and_isNonSplit_of_isMaximal [Finite k] [X.IsCurveOver k]
    (hex : IsIntegrallyClosedIn k X.functionField) (hmax : IsMaximalCurve k X) :
    IsMaximalCurve k (curveNormalization X) ∧
      ∀ Q ∈ singularLocus k X, IsNonSplitSingularity k X Q := by
  classical
  have hF : IsFunctionField k X.functionField := Scheme.IsCurveOver.isFunctionField (k := k)
  have hserreZ : (Nat.card {P : Place k X.functionField | P.degree = 1} : ℤ) ≤
      (FunctionField.serreBound (Nat.card k) (geometricGenus k X) : ℤ) := by
    rw [geometricGenus_def]
    exact Nat.cast_le.mpr (FunctionField.natCard_rationalPlaces_le_serreBound hF hex)
  have hfinS := finite_singularLocus (k := k) (X := X)
  have heq1 := numberOfRationalPoints_eq_normalization_add_finset_sum (k := k) (X := X)
  have hmax_rew : ((X ↘ Spec (.of k)).numberOfRationalPoints k : ℤ) =
      (FunctionField.serreBound (Nat.card k) (geometricGenus k X) : ℤ) +
        (totalSingularityDegree k X : ℤ) := by
    rw [isMaximalCurve_def, arithmeticGenus_def, ← FunctionField.serreBound_def,
      Nat.add_sub_cancel_left] at hmax; exact_mod_cast hmax
  have hsum_ge : (totalSingularityDegree k X : ℤ) ≤
      ∑ Q ∈ hfinS.toFinset.filter (IsRationalPoint k X),
        ((1 : ℤ) - (rationalBranchCount k X Q : ℤ)) := by omega
  have hsum_le1 : (∑ Q ∈ hfinS.toFinset.filter (IsRationalPoint k X),
      ((1 : ℤ) - (rationalBranchCount k X Q : ℤ))) ≤
      ∑ Q ∈ hfinS.toFinset.filter (IsRationalPoint k X), (singularityDegree k X Q : ℤ) :=
    Finset.sum_le_sum fun Q hQ ↦ by
      have : 0 < singularityDegree k X Q :=
        (mem_singularLocus_iff Q).mp (hfinS.mem_toFinset.mp (Finset.mem_filter.mp hQ).1); omega
  have hsum_le2 : (∑ Q ∈ hfinS.toFinset.filter (IsRationalPoint k X),
    (singularityDegree k X Q : ℤ)) ≤
      (totalSingularityDegree k X : ℤ) := by
    rw [totalSingularityDegree_eq_sum, Nat.cast_sum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
      Nat.cast_nonneg _
  refine ⟨?_, fun Q hQ ↦ ?_⟩
  · rw [isMaximalCurve_iff, numberOfRationalPoints_curveNormalization_eq_natCard_rationalPlaces,
      geometricGenus_curveNormalization, arithmeticGenus_curveNormalization, Nat.sub_self,
      add_zero, ← FunctionField.serreBound_def]; omega
  · have hQpos : 0 < singularityDegree k X Q := (mem_singularLocus_iff Q).mp hQ
    have hQ_in : Q ∈ hfinS.toFinset := hfinS.mem_toFinset.mpr hQ
    have hQ_rat : Q ∈ hfinS.toFinset.filter (IsRationalPoint k X) := by
      by_contra hnot
      have hlt : (∑ R ∈ hfinS.toFinset.filter (IsRationalPoint k X),
        (singularityDegree k X R : ℤ)) <
          (totalSingularityDegree k X : ℤ) := by
        rw [totalSingularityDegree_eq_sum, Nat.cast_sum]
        exact Finset.sum_lt_sum_of_subset (Finset.filter_subset _ _) hQ_in hnot
          (Nat.cast_pos.mpr hQpos) fun _ _ _ ↦ Nat.cast_nonneg _
      exact lt_irrefl _ (hlt.trans_le (hsum_le1.trans' hsum_ge))
    have hterm_eq : (1 : ℤ) - (rationalBranchCount k X Q : ℤ) = (singularityDegree k X Q : ℤ) := by
      by_contra hne
      have hlt : (∑ R ∈ hfinS.toFinset.filter (IsRationalPoint k X),
            ((1 : ℤ) - (rationalBranchCount k X R : ℤ))) <
          ∑ R ∈ hfinS.toFinset.filter (IsRationalPoint k X), (singularityDegree k X R : ℤ) :=
        Finset.sum_lt_sum (fun R hR ↦ by
          have : 0 < singularityDegree k X R :=
            (mem_singularLocus_iff R).mp (hfinS.mem_toFinset.mp (Finset.mem_filter.mp hR).1)
          omega)
          ⟨Q, hQ_rat, by omega⟩
      omega
    have hratQ : IsRationalPoint k X Q := (Finset.mem_filter.mp hQ_rat).2
    have hδQ : singularityDegree k X Q = 1 := by omega
    have haQ : rationalBranchCount k X Q = 0 := by omega
    have hdeg_ge2 : ∀ P ∈ branches k X Q, 2 ≤ P.degree := fun P hP ↦ by
      have := P.one_le_degree_of_isFunctionField hF
      have hne1 : P.degree ≠ 1 := fun hd1 ↦ by
        have : Finite {P : Place k X.functionField | P ∈ branches k X Q ∧ P.degree = 1} :=
          ((branches_finite Q).subset fun _ h ↦ (Set.mem_ofPred.mp h).1).to_subtype
        have : 0 < rationalBranchCount k X Q := by
          rw [rationalBranchCount_def]
          exact Nat.card_pos_iff.mpr ⟨⟨⟨P, hP, hd1⟩⟩, inferInstance⟩
        omega
      omega
    let B := (branches_finite (k := k) Q).toFinset
    let target := ∀ P : B, P.1.ResidueField
    let Ψ : (integralClosureLocal k X Q).toSubmodule →ₗ[k] target :=
      { toFun := fun z P ↦ IsLocalRing.residue P.1.integers
          ⟨z.1, (mem_integralClosureLocal_iff_forall_branches Q z.1).mp z.2 P.1
            ((branches_finite Q).mem_toFinset.mp P.2)⟩,
        map_add' := fun _ _ ↦ by ext P; rfl, map_smul' := fun _ _ ↦ by ext P; rfl }
    have hΨ_surj : Function.Surjective Ψ := fun y ↦ by
      obtain ⟨g, hg, hgy⟩ := Place.exists_forall_residue_eq (P := fun P : B ↦ P.1)
        (fun _ _ h ↦ Subtype.ext h) y
      exact ⟨⟨g, (mem_integralClosureLocal_iff_forall_branches Q g).mpr fun P hP ↦
        hg ⟨P, (branches_finite Q).mem_toFinset.mpr hP⟩⟩, funext hgy⟩
    let M_Q := (localSubring k X Q).toSubmodule.comap (integralClosureLocal k X
      Q).toSubmodule.subtype
    have hmap_le : M_Q.map Ψ ≤ LinearMap.range (Algebra.linearMap k target) := by
      rintro _ ⟨z, hzM, rfl⟩; obtain ⟨c, hc⟩ := exists_const_residue_of_isRationalPoint hratQ hzM
      exact ⟨c, funext fun P ↦ (hc P.1 ((branches_finite Q).mem_toFinset.mp P.2)).symm⟩
    have := finiteDimensional_integralClosureLocal_quot (k := k) Q
    have : ∀ P : B, Module.Finite k P.1.ResidueField := fun P ↦
      P.1.finiteDimensional_residueField hF
    have hdim_target : Module.finrank k target ≤ 2 := by
      let π := (M_Q.map Ψ).mkQ.comp Ψ
      have hfin_q1 : Module.finrank k (target ⧸ M_Q.map Ψ) ≤ 1 := by
        rw [← hδQ, singularityDegree_def]
        exact LinearMap.finrank_le_finrank_of_surjective
          (f := M_Q.liftQ π fun z hz ↦
            (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_map_of_mem hz))
          fun y ↦ let ⟨x, hx⟩ := ((Submodule.mkQ_surjective _).comp hΨ_surj) y; ⟨M_Q.mkQ x, hx⟩
      have hfin_map : Module.finrank k (M_Q.map Ψ) ≤ 1 := (Submodule.finrank_mono hmap_le).trans
        ((LinearMap.finrank_range_le (Algebra.linearMap k target)).trans (by simp))
      have := Submodule.finrank_quotient_add_finrank (M_Q.map Ψ); omega
    rw [Module.finrank_pi_fintype] at hdim_target
    have hsum_deg : 2 * B.card ≤ ∑ P : B, P.1.degree := by
      simpa [Nat.mul_comm] using Finset.sum_le_sum (s := Finset.univ) fun P : B ↦
        fun _ ↦ hdeg_ge2 P.1 ((branches_finite Q).mem_toFinset.mp P.2)
    have hsum_eq : ∑ P : B, Module.finrank k P.1.ResidueField = ∑ P : B, P.1.degree :=
      Finset.sum_congr rfl fun P _ ↦ P.1.degree_eq_finrank.symm
    have hB_pos : 0 < B.card := by
      obtain ⟨P₀, hP₀⟩ := branches_nonempty (k := k) Q
      exact Finset.Nonempty.card_pos ⟨P₀, (branches_finite Q).mem_toFinset.mpr hP₀⟩
    obtain ⟨P₁, hP₁⟩ := Finset.card_eq_one.mp (show B.card = 1 by omega)
    have hP₁_mem : P₁ ∈ branches k X Q :=
      (branches_finite Q).mem_toFinset.mp (show P₁ ∈ B by
        rw [hP₁]; exact Finset.mem_singleton_self P₁)
    have hsubB : (branches k X Q).Subsingleton := fun R₁ hR₁ R₂ hR₂ ↦
      (Finset.mem_singleton.mp (by have :=
        (branches_finite Q).mem_toFinset.mpr hR₁; change R₁ ∈ B at this; rwa [hP₁] at this)).trans
        (Finset.mem_singleton.mp (by have :=
          (branches_finite Q).mem_toFinset.mpr hR₂; change R₂ ∈ B at this; rwa [hP₁] at this)).symm
    refine ⟨hratQ, hδQ, (isUnibranch_def Q).mpr ⟨hsubB, ⟨P₁, hP₁_mem⟩⟩, fun P hP ↦ ?_⟩
    obtain rfl := (hsubB hP hP₁_mem).symm
    have hd1 : P₁.degree = ∑ P : B, P.1.degree := by
      rw [Finset.sum_coe_sort B (fun P : Place k X.functionField ↦ P.degree), hP₁,
        Finset.sum_singleton]
    have := hdeg_ge2 P₁ hP₁_mem; omega

/-- **Remark 2.4**: if every singularity of `X` is non-split, then
`#X(k) = #X̃(k) + |Sing(X)|`. -/
theorem numberOfRationalPoints_of_forall_isNonSplit [Finite k] [X.IsCurveOver k]
    (hns : ∀ Q ∈ singularLocus k X, IsNonSplitSingularity k X Q) :
    (X ↘ Spec (.of k)).numberOfRationalPoints k =
      Nat.card {P : Place k X.functionField | P.degree = 1} + (singularLocus k X).ncard := by
  classical
  have hfinS := finite_singularLocus (k := k) (X := X)
  have heq := numberOfRationalPoints_eq_normalization_add_finset_sum (k := k) (X := X)
  rw [Finset.filter_true_of_mem fun Q hQ ↦ (hns Q (hfinS.mem_toFinset.mp hQ)).1] at heq
  have hsum : (∑ Q ∈ hfinS.toFinset, ((1 : ℤ) - (rationalBranchCount k X Q : ℤ))) =
      ((singularLocus k X).ncard : ℤ) := by
    rw [Finset.sum_congr rfl fun Q hQ ↦ by
        obtain ⟨_, _, _, hdeg2⟩ := hns Q (hfinS.mem_toFinset.mp hQ)
        have hemp : {P : Place k X.functionField | P ∈ branches k X Q ∧ P.degree = 1} = ∅ :=
          Set.eq_empty_of_forall_notMem fun P ⟨hP, hd1⟩ ↦ by have := hdeg2 P hP; omega
        have ha0 : rationalBranchCount k X Q = 0 := by simp [rationalBranchCount_def, hemp]
        rw [ha0], Finset.sum_const, nsmul_eq_mul]
    simp [← Set.ncard_coe_finset]
  rw [hsum] at heq; exact Int.ofNat.inj heq

/-- **Lemma 2.6** (residue form): at a non-split singularity `Q` with
branch `P`, `𝒪_{X,Q}` consists of elements of `𝒪_P` whose residue mod `𝔪_P` lies in `k`. -/
theorem mem_localSubring_iff_residue_mem_range_of_isNonSplit [X.IsCurveOver k]
    (Q : CodimensionOnePoint X) (P : Place k X.functionField)
    (hns : IsNonSplitSingularity k X Q) (hP : P ∈ branches k X Q) (z : X.functionField) :
    z ∈ localSubring k X Q ↔
      ∃ hz : z ∈ P.integers,
        IsLocalRing.residue P.integers ⟨z, hz⟩ ∈ Set.range (algebraMap k P.ResidueField) := by
  obtain ⟨hratQ, hδQ, huni, hdeg2⟩ := hns
  obtain ⟨hsubB, _⟩ := (isUnibranch_def Q).mp huni
  have hic : (integralClosureLocal k X Q : Set X.functionField) =
    (P.integers : Set X.functionField) := by
    rw [integralClosureLocal_eq_iInf_branches]; ext w; simp only [Set.mem_iInter, SetLike.mem_coe]
    exact ⟨fun h ↦ h P hP, fun h P' hP' ↦ hsubB hP' hP ▸ h⟩
  let resLin := (IsScalarTower.toAlgHom k P.integers P.ResidueField).toLinearMap
  let W : Submodule k P.integers :=
    (LinearMap.range (Algebra.linearMap k P.ResidueField)).comap resLin
  let M_R : Submodule k P.integers :=
    { carrier := {x : P.integers | (x : X.functionField) ∈ localSubring k X Q},
      zero_mem' := (localSubring k X Q).zero_mem, add_mem' := fun ha hb ↦
        (localSubring k X Q).add_mem ha hb,
      smul_mem' := fun {c} {_} hx ↦ (localSubring k X Q).smul_mem hx c }
  have hle : M_R ≤ W := fun _ hx ↦ let ⟨c, hc⟩ := exists_const_residue_of_isRationalPoint hratQ hx
    ⟨c, (hc P hP).symm⟩
  have : Module.Finite k P.ResidueField :=
    P.finiteDimensional_residueField (Scheme.IsCurveOver.isFunctionField (k := k))
  have hdim_W : Module.finrank k (P.integers ⧸ W) = 1 := by
    let ψ := (LinearMap.range (Algebra.linearMap k P.ResidueField)).mkQ.comp resLin
    have hker : LinearMap.ker ψ = W := by ext x; simp [ψ, W, resLin, LinearMap.mem_ker,
      Submodule.Quotient.mk_eq_zero]
    have heqv := (Submodule.quotEquivOfEq W (LinearMap.ker ψ) hker.symm).trans
      (ψ.quotKerEquivOfSurjective ((Submodule.mkQ_surjective _).comp
        IsLocalRing.residue_surjective))
    have hadd :=
      Submodule.finrank_quotient_add_finrank (LinearMap.range (Algebra.linearMap k P.ResidueField))
    have hrg1 : Module.finrank k (LinearMap.range (Algebra.linearMap k P.ResidueField)) = 1 := by
      rw [LinearMap.finrank_range_of_inj (RingHom.injective (Algebra.ofId k
        P.ResidueField).toRingHom),
        Module.finrank_self]
    rw [← heqv.finrank_eq, ← P.degree_eq_finrank, hdeg2 P hP] at hadd; omega
  let eIC : (integralClosureLocal k X Q).toSubmodule ≃ₗ[k] P.integers :=
    { toFun := fun w ↦ ⟨w.1, (Set.ext_iff.mp hic w.1).mp w.2⟩,
      invFun := fun w ↦ ⟨w.1, (Set.ext_iff.mp hic w.1).mpr w.2⟩,
      left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ Subtype.ext rfl,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let heqvMR := Submodule.Quotient.equiv
    ((localSubring k X Q).toSubmodule.comap (integralClosureLocal k X Q).toSubmodule.subtype) M_R
    eIC (Submodule.ext fun w ↦ by
      simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype,
        Subalgebra.mem_toSubmodule, LinearEquiv.coe_coe]
      refine ⟨fun ⟨u, hu, huw⟩ ↦ ?_, fun hw ↦ ⟨eIC.symm w, hw, eIC.apply_symm_apply w⟩⟩
      change (w : X.functionField) ∈ localSubring k X Q
      rwa [← congrArg Subtype.val huw])
  have hdim_MR : Module.finrank k (P.integers ⧸ M_R) = 1 := by
    rw [← heqvMR.finrank_eq, ← singularityDegree_def, hδQ]
  have := finiteDimensional_integralClosureLocal_quot (k := k) Q
  have : Module.Finite k (P.integers ⧸ M_R) := Module.Finite.equiv heqvMR
  have hMR_eq_W : M_R = W := by
    have hsub_add := Submodule.finrank_quotient_add_finrank (W.map M_R.mkQ)
    rw [(Submodule.quotientQuotientEquivQuotient M_R W hle).finrank_eq, hdim_W, hdim_MR] at hsub_add
    have hbot : W.map M_R.mkQ = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
    refine le_antisymm hle fun x hxW ↦ (Submodule.Quotient.mk_eq_zero M_R).mp ?_
    simpa using (hbot ▸ Submodule.mem_map_of_mem hxW : M_R.mkQ x ∈ (⊥ : Submodule k (P.integers ⧸
      M_R)))
  exact ⟨fun hz ↦ ⟨((mem_branches_iff Q P).mp hP).1 hz,
      (SetLike.ext_iff.mp hMR_eq_W ⟨z, ((mem_branches_iff Q P).mp hP).1 hz⟩).mp hz⟩,
    fun ⟨hz, hres⟩ ↦ (SetLike.ext_iff.mp hMR_eq_W ⟨z, hz⟩).mpr hres⟩

/-- **Lemma 2.6**: at a non-split singularity `Q` with branch `P`,
`𝒪_{X,Q} = k + 𝔪_P`. -/
theorem localSubring_eq_constants_add_maxIdeal_of_isNonSplit [X.IsCurveOver k]
    (Q : CodimensionOnePoint X) (P : Place k X.functionField)
    (hns : IsNonSplitSingularity k X Q) (hP : P ∈ branches k X Q) (z : X.functionField) :
    z ∈ localSubring k X Q ↔
      ∃ c : k, ∃ m ∈ P.integers, P.valuation m < 1 ∧ z = algebraMap k X.functionField c + m := by
  rw [mem_localSubring_iff_residue_mem_range_of_isNonSplit Q P hns hP z]
  refine ⟨fun ⟨hz, c, hc⟩ ↦ ?_, fun ⟨c, m, hm, hvm, hzm⟩ ↦ ?_⟩
  · have hmP : z - algebraMap k X.functionField c ∈ P.integers :=
    sub_mem hz (P.algebraMap_mem_integers c)
    refine ⟨c, z - algebraMap k X.functionField c, hmP, ?_, by ring⟩
    rw [← P.residue_eq_zero_iff_valuation_lt_one (f := ⟨z - algebraMap k X.functionField c, hmP⟩),
      show (⟨z - algebraMap k X.functionField c, hmP⟩ : P.integers) =
        ⟨z, hz⟩ - algebraMap k P.integers c from Subtype.ext rfl,
      map_sub, ← P.algebraMap_residueField, hc, sub_self]
  · subst hzm; have hsumP := add_mem (P.algebraMap_mem_integers c) hm
    refine ⟨hsumP, c, ?_⟩
    rw [show (⟨algebraMap k X.functionField c + m, hsumP⟩ : P.integers) =
      algebraMap k P.integers c + ⟨m, hm⟩ from Subtype.ext rfl,
      map_add, ← P.algebraMap_residueField, P.residue_eq_zero_iff_valuation_lt_one.mpr hvm,
        add_zero]

end PointCountAndMaximality

section ValueSemigroups

variable {k : Type u} [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]

variable (k X) in
/-- **Definition**: the value semigroup `S_Q =
  {v_P(f) | f ∈ 𝒪_{X,Q} \ {0}}`
at a rational unibranch point `Q`. -/
def valueSemigroup [IsIntegral X] (Q : CodimensionOnePoint X) (P : Place k X.functionField) :
    AddSubmonoid ℕ where
  carrier := {n : ℕ | ∃ f ∈ localSubring k X Q, f ≠ 0 ∧ P.ord f = (n : ℤ)}
  zero_mem' := ⟨1, (localSubring k X Q).one_mem, one_ne_zero, by simp⟩
  add_mem' := fun ⟨f, hfR, hf0, hfn⟩ ⟨g, hgR, hg0, hgm⟩ ↦
    ⟨f * g, (localSubring k X Q).mul_mem hfR hgR, mul_ne_zero hf0 hg0,
      by rw [P.ord_mul hf0 hg0, hfn, hgm, Nat.cast_add]⟩

theorem valueSemigroup_def [IsIntegral X] (Q : CodimensionOnePoint X)
    (P : Place k X.functionField) :
    (valueSemigroup k X Q P : Set ℕ) =
      {n : ℕ | ∃ f ∈ localSubring k X Q, f ≠ 0 ∧ P.ord f = (n : ℤ)} := by rfl

@[simp]
theorem mem_valueSemigroup_iff [IsIntegral X] (Q : CodimensionOnePoint X)
    (P : Place k X.functionField) (n : ℕ) :
    n ∈ valueSemigroup k X Q P ↔ ∃ f ∈ localSubring k X Q, f ≠ 0 ∧ P.ord f = (n : ℤ) := by
  rw [← SetLike.mem_coe, valueSemigroup_def]; rfl

private theorem integralClosureLocal_eq_integers_of_isUnibranch [X.IsCurveOver k]
    (Q : CodimensionOnePoint X) (P : Place k X.functionField)
    (huni : IsUnibranch k X Q) (hP : P ∈ branches k X Q) :
    (integralClosureLocal k X Q : Set X.functionField) = (P.integers : Set X.functionField) := by
  rw [integralClosureLocal_eq_iInf_branches]; ext w; simp only [Set.mem_iInter, SetLike.mem_coe]
  exact ⟨fun h ↦ h P hP, fun h P' hP' ↦ ((isUnibranch_def Q).mp huni).1 hP' hP ▸ h⟩

private theorem exists_conductor_nat_valueSemigroup [X.IsCurveOver k] (Q : CodimensionOnePoint X)
    (P : Place k X.functionField) (huni : IsUnibranch k X Q) (hP : P ∈ branches k X Q) :
    ∃ c₀ : ℕ, ∀ n : ℕ, c₀ ≤ n → n ∈ valueSemigroup k X Q P := by
  obtain ⟨d₀, hd₀R, hd₀0, hcond₀⟩ := exists_conductor_localSubring (k := k) Q
  have hd₀_nn : 0 ≤ P.ord d₀ :=
    P.mem_integers_iff_ord_nonneg.mp (((mem_branches_iff Q P).mp hP).1 hd₀R)
  have hic := integralClosureLocal_eq_integers_of_isUnibranch Q P huni hP
  refine ⟨(P.ord d₀).toNat, fun n hn ↦ ?_⟩
  obtain ⟨w, hw0, hwn⟩ := P.exists_ne_zero_ord_eq ((n - (P.ord d₀).toNat : ℕ) : ℤ)
  refine ⟨d₀ * w, hcond₀ w ((Set.ext_iff.mp hic w).mpr (P.mem_integers_iff_ord_nonneg.mpr (by
    omega))),
    mul_ne_zero hd₀0 hw0, ?_⟩
  rw [P.ord_mul hd₀0 hw0, ← Int.toNat_of_nonneg hd₀_nn, hwn]; omega

/-- At a unibranch point `Q` with branch `P`, `𝒪̃_Q = 𝒪_P` and `S_Q` has finite complement in
`ℕ`. -/
theorem finite_compl_valueSemigroup [X.IsCurveOver k] (Q : CodimensionOnePoint X)
    (P : Place k X.functionField) (huni : IsUnibranch k X Q) (hP : P ∈ branches k X Q) :
    ((valueSemigroup k X Q P : Set ℕ)ᶜ).Finite := by
  obtain ⟨c₀, hlarge⟩ := exists_conductor_nat_valueSemigroup Q P huni hP
  exact (Finset.finite_toSet (Finset.range c₀)).subset fun n hn ↦
    Finset.mem_coe.mpr (Finset.mem_range.mpr (by by_contra h; push Not at h; exact hn (hlarge n h)))

variable (k X) in
/-- **Definition**: `Q` is an ordinary cusp if its value semigroup is
`⟨2, 3⟩ = ℕ \ {1}`. -/
def IsOrdinaryCusp [IsIntegral X] (Q : CodimensionOnePoint X) (P : Place k X.functionField) : Prop
  :=
  valueSemigroup k X Q P = AddSubmonoid.closure {2, 3}

theorem isOrdinaryCusp_def [IsIntegral X] (Q : CodimensionOnePoint X)
    (P : Place k X.functionField) :
    IsOrdinaryCusp k X Q P = (valueSemigroup k X Q P = AddSubmonoid.closure {2, 3}) := by rfl

@[simp]
theorem isOrdinaryCusp_iff [IsIntegral X] (Q : CodimensionOnePoint X)
    (P : Place k X.functionField) :
    IsOrdinaryCusp k X Q P ↔ valueSemigroup k X Q P = AddSubmonoid.closure {2, 3} := by
  rw [isOrdinaryCusp_def]

/-- The set of valuations `v_P(D) = {v_P(z) | z ∈ D \ {0}}` of a subset `D ⊆ k(X)`. -/
def valueSet {F : Type u} [Field F] [Algebra k F] (P : Place k F) (D : Set F) : Set ℤ :=
  {m : ℤ | ∃ z ∈ D, z ≠ 0 ∧ P.ord z = m}

theorem valueSet_def {F : Type u} [Field F] [Algebra k F] (P : Place k F) (D : Set F) :
    valueSet P D = {m : ℤ | ∃ z ∈ D, z ≠ 0 ∧ P.ord z = m} := by rfl

@[simp]
theorem mem_valueSet_iff {F : Type u} [Field F] [Algebra k F] (P : Place k F) (D : Set F) (m : ℤ) :
    m ∈ valueSet P D ↔ ∃ z ∈ D, z ≠ 0 ∧ P.ord z = m := by rw [valueSet_def]; rfl

private theorem exists_const_sub_ord_gt {F : Type u} [Field F] [Algebra k F] (P : Place k F)
    (hdeg : P.degree = 1) {z g : F} (hz0 : z ≠ 0) (hg0 : g ≠ 0) (hord : P.ord z = P.ord g) :
    ∃ c : k, z = algebraMap k F c * g ∨ P.ord z < P.ord (z - algebraMap k F c * g) := by
  have hzfP : z / g ∈ P.integers :=
    P.mem_integers_iff_ord_nonneg.mpr (by rw [P.ord_div hz0 hg0, hord, sub_self])
  let c : k := (P.residueFieldEquivOfDegreeEqOne hdeg).symm
    (IsLocalRing.residue P.integers ⟨z / g, hzfP⟩)
  have hdiffP : z / g - algebraMap k F c ∈ P.integers :=
    sub_mem hzfP (P.algebraMap_mem_integers c)
  have hres0 : IsLocalRing.residue P.integers ⟨z / g - algebraMap k F c, hdiffP⟩ = 0 := by
    rw [show (⟨z / g - algebraMap k F c, hdiffP⟩ : P.integers) =
        ⟨z / g, hzfP⟩ - algebraMap k P.integers c from Subtype.ext rfl, map_sub,
      ← P.algebraMap_residueField, ← P.residueFieldEquivOfDegreeEqOne_apply hdeg c,
      AlgEquiv.apply_symm_apply, sub_self]
  refine ⟨c, ?_⟩
  by_cases h0 : z / g - algebraMap k F c = 0
  · exact Or.inl (by rw [← sub_eq_zero.mp h0, div_mul_cancel₀ _ hg0])
  · right; have hpos : 0 < P.ord (z / g - algebraMap k F c) :=
      (P.residue_eq_zero_iff_ord_pos h0).mp hres0
    rw [show z - algebraMap k F c * g = (z / g - algebraMap k F c) * g by
      rw [sub_mul, div_mul_cancel₀ _ hg0], P.ord_mul h0 hg0]; omega

/-- **Lemma 2.8 (1)**: for any fractional ideal `D_Q ⊇ 𝒪_{X,Q}` at a
rational unibranch point `Q`, `dim_k (D_Q / 𝒪_{X,Q}) = #(v_P(D_Q) \ S_Q)`. -/
theorem finrank_fractionalIdeal_quot_eq_ncard_valueSet_sdiff [X.IsCurveOver k]
    (Q : CodimensionOnePoint X) (P : Place k X.functionField)
    (huni : IsUnibranch k X Q) (hP : P ∈ branches k X Q) (hdeg : P.degree = 1)
    (D : Submodule (localSubring k X Q) X.functionField)
    (hle : (localSubring k X Q).toSubmodule ≤ D.restrictScalars k)
    (hcond : ∃ d ∈ localSubring k X Q, d ≠ 0 ∧ ∀ z ∈ D, d * z ∈ localSubring k X Q) :
    Module.finrank k (D.restrictScalars k ⧸
      (localSubring k X Q).toSubmodule.comap (D.restrictScalars k).subtype) =
      (valueSet P (D : Set X.functionField) \
        ((Nat.cast : ℕ → ℤ) '' (valueSemigroup k X Q P : Set ℕ))).ncard := by
  classical
  obtain ⟨d, hdR, hd0, hcondD⟩ := hcond
  obtain ⟨c₀, hlarge⟩ := exists_conductor_nat_valueSemigroup Q P huni hP
  have hd_nn : 0 ≤ P.ord d :=
    P.mem_integers_iff_ord_nonneg.mp (((mem_branches_iff Q P).mp hP).1 hdR)
  set c := (P.ord d).toNat
  have hc : P.ord d = (c : ℤ) := (Int.toNat_of_nonneg hd_nn).symm
  set G : Set ℤ := valueSet P (D : Set X.functionField) \
    ((Nat.cast : ℕ → ℤ) '' (valueSemigroup k X Q P : Set ℕ))
  have hG_sub : G ⊆ (Finset.Ico (-(c : ℤ)) (c₀ : ℤ) : Set ℤ) := by
    rintro m ⟨⟨z, hzD, hz0, rfl⟩, hnotS⟩; rw [Finset.mem_coe, Finset.mem_Ico]
    have hdz : 0 ≤ P.ord (d * z) :=
      P.mem_integers_iff_ord_nonneg.mp (((mem_branches_iff Q P).mp hP).1 (hcondD z hzD))
    rw [P.ord_mul hd0 hz0, hc] at hdz
    refine ⟨by omega, ?_⟩
    by_contra hge; push Not at hge
    exact hnotS ⟨(P.ord z).toNat, hlarge _ (by omega), Int.toNat_of_nonneg (by omega)⟩
  have hG_fin : G.Finite := (Finset.finite_toSet _).subset hG_sub
  have : Fintype G := hG_fin.fintype
  let M_R := (localSubring k X Q).toSubmodule.comap (D.restrictScalars k).subtype
  choose w hwD hw0 hwm using fun m : G ↦ m.2.1
  let v : G → (D.restrictScalars k ⧸ M_R) := fun m ↦ Submodule.Quotient.mk ⟨w m, hwD m⟩
  have hli : LinearIndependent k v := by
    rw [Fintype.linearIndependent_iff]; intro g hg m; by_contra hgm0
    let s : Finset G := Finset.univ.filter fun i ↦ g i ≠ 0
    have hs_ne : s.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_univ m, hgm0⟩⟩
    let m₀ := s.min' hs_ne; have hm₀ : m₀ ∈ s := Finset.min'_mem s hs_ne
    have hgm₀ : g m₀ ≠ 0 := (Finset.mem_filter.mp hm₀).2
    let y : X.functionField := ∑ i ∈ s, algebraMap k X.functionField (g i) * w i
    have hy_mem : y ∈ localSubring k X Q := by
      have hyD : y ∈ D.restrictScalars k := D.sum_mem fun i _ ↦ D.smul_mem
        ⟨algebraMap k X.functionField (g i), (localSubring k X Q).algebraMap_mem (g i)⟩ (hwD i)
      have hsum : ∑ i : G, g i • v i = M_R.mkQ ⟨y, hyD⟩ := by
        have hsub : ∑ i : G, g i • v i = ∑ i ∈ s, g i • v i :=
          (Finset.sum_subset (Finset.filter_subset _ Finset.univ) fun i _ hi ↦ by
            have hgi0 : g i = 0 := not_not.mp (by simpa [s] using hi); simp [hgi0]).symm
        rw [hsub, show (⟨y, hyD⟩ : D.restrictScalars k) =
            ∑ i ∈ s, (g i) • (⟨w i, hwD i⟩ : D.restrictScalars k) from Subtype.ext (by
              simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, y]
              exact Finset.sum_congr rfl fun i _ ↦ (Algebra.smul_def (g i) (w i)).symm),
          map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ (M_R.mkQ.map_smul (g i) ⟨w i, hwD i⟩).symm
      exact (Submodule.Quotient.mk_eq_zero M_R).mp (hg ▸ hsum).symm
    have halg : ∀ {a : k}, a ≠ 0 → algebraMap k X.functionField a ≠ 0 := fun ha ↦
      map_ne_zero_of_mem_nonZeroDivisors _ (RingHom.injective _) (mem_nonZeroDivisors_of_ne_zero ha)
    have hlt : ∀ i ∈ s, i ≠ m₀ → P.ord (algebraMap k X.functionField (g m₀) * w m₀) <
        P.ord (algebraMap k X.functionField (g i) * w i) := fun i hi hne ↦ by
      rw [P.ord_mul (halg hgm₀) (hw0 m₀), P.ord_mul (halg (Finset.mem_filter.mp hi).2) (hw0 i),
        P.ord_algebraMap, P.ord_algebraMap, zero_add, zero_add, hwm m₀, hwm i]
      exact lt_of_le_of_ne (s.min'_le i hi) fun h ↦ hne (Subtype.ext h.symm)
    have hy0 : y ≠ 0 := P.sum_ne_zero_of_forall_ord_lt hm₀ (mul_ne_zero (halg hgm₀) (hw0 m₀)) hlt
    have hy_ord : P.ord y = m₀.1 := by
      rw [P.ord_sum_eq_of_forall_lt hm₀ (mul_ne_zero (halg hgm₀) (hw0 m₀)) hlt,
        P.ord_mul (halg hgm₀) (hw0 m₀), P.ord_algebraMap, zero_add, hwm m₀]
    have hm₀_nn : 0 ≤ m₀.1 :=
      hy_ord ▸ P.mem_integers_iff_ord_nonneg.mp (((mem_branches_iff Q P).mp hP).1 hy_mem)
    exact m₀.2.2 ⟨m₀.1.toNat, ⟨y, hy_mem, hy0, hy_ord.trans (Int.toNat_of_nonneg hm₀_nn).symm⟩,
      Int.toNat_of_nonneg hm₀_nn⟩
  have hsp : ⊤ ≤ Submodule.span k (Set.range v) := by
    rintro x -; obtain ⟨⟨z, hzD⟩, rfl⟩ := Submodule.mkQ_surjective M_R x
    obtain ⟨d₀, hd₀R, hd₀0, hcond₀⟩ := exists_conductor_localSubring (k := k) Q
    have hd₀_nn : 0 ≤ P.ord d₀ :=
      P.mem_integers_iff_ord_nonneg.mp (((mem_branches_iff Q P).mp hP).1 hd₀R)
    have hic := integralClosureLocal_eq_integers_of_isUnibranch Q P huni hP
    let c₁ : ℕ := c₀ + (P.ord d₀).toNat
    have hlt_step : ∀ {N : ℕ} {a b : ℤ}, (c₁ : ℤ) - a ≤ N → a < c₁ → a < b →
        ((c₁ : ℤ) - b).toNat < N := by
      intro N a b h1 h2 h3; by_cases h : (c₁ : ℤ) ≤ b
      · rw [Int.toNat_of_nonpos (sub_nonpos.mpr h)]; omega
      · have := Int.toNat_of_nonneg (sub_nonneg.mpr (le_of_not_ge h)); omega
    have hstep : ∀ (N : ℕ) (z : X.functionField) (hzD : z ∈ D),
        (z = 0 ∨ (c₁ : ℤ) - P.ord z ≤ (N : ℤ)) →
          Submodule.Quotient.mk (p := M_R) ⟨z, hzD⟩ ∈ Submodule.span k (Set.range v) := by
      intro N; induction N using Nat.strong_induction_on with
      | ind N ih =>
        intro z hzD hbound
        by_cases hz0 : z = 0; · subst hz0; exact Submodule.zero_mem _
        have hN := hbound.resolve_left hz0
        by_cases hge : (c₁ : ℤ) ≤ P.ord z
        · have hzR : z ∈ localSubring k X Q := by
            have := Int.toNat_of_nonneg hd₀_nn
            rw [← mul_div_cancel₀ z hd₀0]
            exact hcond₀ (z / d₀) ((Set.ext_iff.mp hic _).mpr
              (P.mem_integers_iff_ord_nonneg.mpr (by rw [P.ord_div hz0 hd₀0]; omega)))
          rw [(Submodule.Quotient.mk_eq_zero M_R).mpr (show (⟨z,
            hzD⟩ : D.restrictScalars k) ∈ M_R from hzR)]
          exact Submodule.zero_mem _
        push Not at hge
        by_cases hmS : P.ord z ∈ (Nat.cast : ℕ → ℤ) '' (valueSemigroup k X Q P : Set ℕ)
        · obtain ⟨_, ⟨f, hfR, hf0, hfn⟩, hnz⟩ := hmS
          obtain ⟨c_el, hmul | hlt_ord⟩ :=
            exists_const_sub_ord_gt P hdeg hz0 hf0 (hnz.symm.trans hfn.symm)
          · have hzR : z ∈ localSubring k X Q :=
              hmul ▸ (localSubring k X Q).mul_mem ((localSubring k X Q).algebraMap_mem _) hfR
            rw [(Submodule.Quotient.mk_eq_zero M_R).mpr (show (⟨z,
              hzD⟩ : D.restrictScalars k) ∈ M_R from hzR)]
            exact Submodule.zero_mem _
          · let z' := z - algebraMap k X.functionField c_el * f
            have hz'D : z' ∈ D := D.sub_mem hzD (D.smul_mem
              ⟨algebraMap k X.functionField c_el,
                (localSubring k X Q).algebraMap_mem c_el⟩ (hle hfR))
            rw [show Submodule.Quotient.mk (p := M_R) ⟨z, hzD⟩ = Submodule.Quotient.mk ⟨z', hz'D⟩ by
              rw [← sub_eq_zero, ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
              change z - z' ∈ localSubring k X Q
              rw [show z - z' = algebraMap k X.functionField c_el * f by simp [z']]
              exact (localSubring k X Q).mul_mem ((localSubring k X Q).algebraMap_mem _) hfR]
            exact ih _ (hlt_step hN hge hlt_ord) z' hz'D (Or.inr (Int.self_le_toNat _))
        · let mG : G := ⟨P.ord z, ⟨⟨z, hzD, hz0, rfl⟩, hmS⟩⟩
          obtain ⟨c_el, hcase⟩ := exists_const_sub_ord_gt P hdeg hz0 (hw0 mG) (hwm mG).symm
          let z' := z - algebraMap k X.functionField c_el * w mG
          have hz'D : z' ∈ D := D.sub_mem hzD (D.smul_mem
            ⟨algebraMap k X.functionField c_el, (localSubring k X Q).algebraMap_mem c_el⟩ (hwD mG))
          rw [show Submodule.Quotient.mk (p := M_R) ⟨z, hzD⟩ =
              c_el • v mG + Submodule.Quotient.mk ⟨z', hz'D⟩ by
            rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add]
            congr 1
            exact Subtype.ext (by
              change z = algebraMap k X.functionField c_el * w mG + z'
              simp [z'])]
          refine Submodule.add_mem _ (Submodule.smul_mem _ c_el (Submodule.subset_span ⟨mG,
            rfl⟩)) ?_
          rcases hcase with hmul | hlt_ord
          · exact ih 0 (by omega) z' hz'D (Or.inl (sub_eq_zero.mpr hmul))
          · exact ih _ (hlt_step hN hge hlt_ord) z' hz'D (Or.inr (Int.self_le_toNat _))
    exact hstep ((c₁ : ℤ) - P.ord z).toNat z hzD (Or.inr (Int.self_le_toNat _))
  rw [Module.finrank_eq_card_basis (Module.Basis.mk hli hsp),
    Set.ncard_eq_toFinset_card G hG_fin, Set.Finite.card_toFinset]

/-- **Lemma 2.8 (2)**: at a rational unibranch point `Q`, the singularity
degree `δ_Q` equals the number of gaps `#(ℕ \ S_Q)` of the value semigroup `S_Q`. -/
theorem singularityDegree_eq_ncard_gaps [X.IsCurveOver k] (Q : CodimensionOnePoint X)
    (P : Place k X.functionField) (huni : IsUnibranch k X Q) (hP : P ∈ branches k X Q)
    (hdeg : P.degree = 1) :
    singularityDegree k X Q = ((valueSemigroup k X Q P : Set ℕ)ᶜ).ncard := by
  let IC_R : Submodule (localSubring k X Q) X.functionField :=
    (integralClosure (localSubring k X Q) X.functionField).toSubmodule
  have hcond_IC : ∃ d ∈ localSubring k X Q, d ≠ 0 ∧ ∀ z ∈ IC_R, d * z ∈ localSubring k X Q := by
    obtain ⟨d, hdR, hd0, hcond⟩ := exists_conductor_localSubring (k := k) Q
    exact ⟨d, hdR, hd0, fun z hz ↦ hcond z ((mem_integralClosureLocal_iff Q z).mpr hz)⟩
  rw [singularityDegree_def,
    show (integralClosureLocal k X Q).toSubmodule = IC_R.restrictScalars k by
      rw [integralClosureLocal_def]; rfl,
    finrank_fractionalIdeal_quot_eq_ncard_valueSet_sdiff Q P huni hP hdeg
      IC_R (fun z hz ↦ (mem_integralClosureLocal_iff Q z).mp
        (localSubring_le_integralClosureLocal Q hz)) hcond_IC]
  have hic := integralClosureLocal_eq_integers_of_isUnibranch Q P huni hP
  have hvs : valueSet P (IC_R : Set X.functionField) = Set.range (Nat.cast : ℕ → ℤ) := by
    ext m; refine ⟨fun ⟨z, hz, _, hzm⟩ ↦ ⟨m.toNat, Int.toNat_of_nonneg (hzm ▸
      P.mem_integers_iff_ord_nonneg.mp ((Set.ext_iff.mp hic z).mp ((mem_integralClosureLocal_iff Q
        z).mpr hz)))⟩,
      fun ⟨n, hnm⟩ ↦ let ⟨w, hw0, hwn⟩ := P.exists_ne_zero_ord_eq (n : ℤ)
        ⟨w, (mem_integralClosureLocal_iff Q w).mp ((Set.ext_iff.mp hic w).mpr
          (P.mem_integers_iff_ord_nonneg.mpr (by omega))), hw0, hwn.trans hnm⟩⟩
  rw [hvs, show Set.range (Nat.cast : ℕ → ℤ) \
        ((Nat.cast : ℕ → ℤ) '' (valueSemigroup k X Q P : Set ℕ)) =
      (Nat.cast : ℕ → ℤ) '' (valueSemigroup k X Q P : Set ℕ)ᶜ by
    ext m; simp only [Set.mem_sdiff, Set.mem_range, Set.mem_image, Set.mem_compl_iff]
    exact ⟨fun ⟨⟨n, hn⟩, hnot⟩ ↦ ⟨n, fun hS ↦ hnot ⟨n, hS, hn⟩, hn⟩,
      fun ⟨n, hnot, hn⟩ ↦ ⟨⟨n, hn⟩, fun ⟨m', hm', hEq⟩ ↦
        hnot ((Nat.cast_injective (hEq.trans hn.symm)) ▸ hm')⟩⟩,
    Set.ncard_image_of_injective _ Nat.cast_injective]

/-- **Lemma 2.8 (3)** (sharp natural-number form): for `f ∈ k(X) \ {0}` and
`n = max 0 (-v_P(f))`, `n ≤ dim_k ((𝒪_{X,Q} + f 𝒪_{X,Q}) / 𝒪_{X,Q}) ≤ n + δ_Q`. -/
theorem finrank_adjoin_principal_bounds [X.IsCurveOver k] (Q : CodimensionOnePoint X)
    (P : Place k X.functionField) (huni : IsUnibranch k X Q) (hP : P ∈ branches k X Q)
    (hdeg : P.degree = 1) (f : X.functionField) (hf0 : f ≠ 0) :
    let D_f : Submodule (localSubring k X Q) X.functionField :=
      Submodule.span (localSubring k X Q) ({1, f} : Set X.functionField)
    let n : ℕ := (-P.ord f).toNat
    n ≤ Module.finrank k (D_f.restrictScalars k ⧸
        (localSubring k X Q).toSubmodule.comap (D_f.restrictScalars k).subtype) ∧
      Module.finrank k (D_f.restrictScalars k ⧸
        (localSubring k X Q).toSubmodule.comap (D_f.restrictScalars k).subtype) ≤
        n + singularityDegree k X Q := by
  classical
  intro D_f n
  have hle : (localSubring k X Q).toSubmodule ≤ D_f.restrictScalars k := fun z hz ↦ by
    simpa [Algebra.smul_def] using
      D_f.smul_mem (⟨z, hz⟩ : localSubring k X Q) (Submodule.subset_span (Set.mem_insert _ _))
  have hcond : ∃ d ∈ localSubring k X Q, d ≠ 0 ∧ ∀ z ∈ D_f, d * z ∈ localSubring k X Q := by
    have : IsFractionRing (localSubring k X Q) X.functionField := isFractionRing_localSubring Q
    obtain ⟨ad, had⟩ := IsLocalization.surj (nonZeroDivisors (localSubring k X Q)) f
    obtain ⟨a, d⟩ := ad
    have hdf : (d.1 : X.functionField) * f = (a : X.functionField) := (mul_comm _ f).trans had
    refine ⟨d.1, d.1.2, fun h0 ↦ nonZeroDivisors.ne_zero d.2 (Subtype.ext h0), fun z hz ↦
      Submodule.span_induction (R := localSubring k X Q)
        (p := fun w _ ↦ (d.1 : X.functionField) * w ∈ localSubring k X Q)
        (fun w hw ↦ (Set.mem_insert_iff.mp hw).elim (fun h ↦ by simp [h])
          fun h ↦ by rw [Set.mem_singleton_iff.mp h, hdf]; exact a.2)
        (by simp) (fun _ _ _ _ hx hy ↦ by rw [mul_add]; exact (localSubring k X Q).add_mem hx hy)
        (fun r x _ hx ↦ by
          change (d.1 : X.functionField) * ((r : X.functionField) * x) ∈ _
          rw [mul_left_comm]; exact (localSubring k X Q).mul_mem r.2 hx) hz⟩
  rw [finrank_fractionalIdeal_quot_eq_ncard_valueSet_sdiff Q P huni hP hdeg D_f hle hcond,
    singularityDegree_eq_ncard_gaps Q P huni hP hdeg]
  by_cases hord_nn : 0 ≤ P.ord f
  · rw [show n = 0 from Int.toNat_of_nonpos (by omega), zero_add,
      ← Set.ncard_image_of_injective ((valueSemigroup k X Q P : Set ℕ)ᶜ) (Nat.cast_injective (R :=
        ℤ))]
    refine ⟨Nat.zero_le _, Set.ncard_le_ncard (fun m ⟨⟨z, hzD, _, hzm⟩, hnotS⟩ ↦ ?_)
      ((finite_compl_valueSemigroup Q P huni hP).image Nat.cast)⟩
    have hzP : z ∈ P.integers := Submodule.span_induction (R := localSubring k X Q)
      (p := fun w _ ↦ w ∈ P.integers)
      (fun w hw ↦ (Set.mem_insert_iff.mp hw).elim (fun h ↦ h ▸ one_mem _)
        fun h ↦ (Set.mem_singleton_iff.mp h) ▸ P.mem_integers_iff_ord_nonneg.mpr hord_nn)
      (zero_mem _) (fun _ _ _ _ hx hy ↦ add_mem hx hy)
      (fun r _ _ hx ↦ mul_mem (((mem_branches_iff Q P).mp hP).1 r.2) hx) hzD
    have hm0 : 0 ≤ m := hzm ▸ P.mem_integers_iff_ord_nonneg.mp hzP
    exact ⟨m.toNat, fun hmS ↦ hnotS ⟨m.toNat, hmS, Int.toNat_of_nonneg hm0⟩,
      Int.toNat_of_nonneg hm0⟩
  · push Not at hord_nn
    have hn_eq : P.ord f = -(n : ℤ) := by
      have := Int.toNat_of_nonneg (show 0 ≤ -P.ord f by omega)
      omega
    set G := valueSet P (D_f : Set X.functionField) \
      ((Nat.cast : ℕ → ℤ) '' (valueSemigroup k X Q P : Set ℕ))
    have hG_upper : G ⊆ (Finset.Ico (-(n : ℤ)) 0 : Set ℤ) ∪
        ((Nat.cast : ℕ → ℤ) '' (valueSemigroup k X Q P : Set ℕ)ᶜ) := by
      rintro m ⟨⟨z, hzD, hz0, rfl⟩, hnotS⟩
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hzD
      have hval : a • (1 : X.functionField) + b • f = (a : X.functionField) +
        (b : X.functionField) * f := by
        simp [Algebra.smul_def]
      rw [hval] at hz0 hnotS ⊢
      have haP : (a : X.functionField) ∈ P.integers := ((mem_branches_iff Q P).mp hP).1 a.2
      by_cases hb0 : (b : X.functionField) = 0
      · have ha0 : (a : X.functionField) ≠ 0 := fun h ↦ hz0 (by simp [h, hb0])
        have ha_nn : 0 ≤ P.ord (a : X.functionField) := P.mem_integers_iff_ord_nonneg.mp haP
        exact (hnotS ⟨(P.ord (a : X.functionField)).toNat,
          ⟨a.1, a.2, ha0, (Int.toNat_of_nonneg ha_nn).symm⟩,
          by simp [hb0, Int.toNat_of_nonneg ha_nn]⟩).elim
      have hb_nn : 0 ≤ P.ord (b : X.functionField) :=
        P.mem_integers_iff_ord_nonneg.mp (((mem_branches_iff Q P).mp hP).1 b.2)
      by_cases hbn : (n : ℤ) ≤ P.ord (b : X.functionField)
      · right
        have hm0 : 0 ≤ P.ord ((a : X.functionField) + (b : X.functionField) * f) :=
          P.mem_integers_iff_ord_nonneg.mp (add_mem haP (P.mem_integers_iff_ord_nonneg.mpr
            (by rw [P.ord_mul hb0 hf0, hn_eq]; omega)))
        exact ⟨_, fun hmS ↦ hnotS ⟨_, hmS, Int.toNat_of_nonneg hm0⟩, Int.toNat_of_nonneg hm0⟩
      · left; push Not at hbn
        have hord_bf : P.ord ((b : X.functionField) * f) < 0 := by
          rw [P.ord_mul hb0 hf0, hn_eq]; omega
        have hord_eq : P.ord ((a : X.functionField) + (b : X.functionField) * f) =
            P.ord ((b : X.functionField) * f) := by
          by_cases ha0 : (a : X.functionField) = 0; · simp [ha0]
          have ha_nn : 0 ≤ P.ord (a : X.functionField) := P.mem_integers_iff_ord_nonneg.mp haP
          rw [add_comm]
          exact (P.ord_add_eq_min_of_ord_ne (mul_ne_zero hb0 hf0) ha0 (by omega)).trans
            (min_eq_left (by omega))
        rw [Finset.mem_coe, Finset.mem_Ico, hord_eq, P.ord_mul hb0 hf0, hn_eq]
        exact ⟨by omega, by omega⟩
    have hfin_u : ((Finset.Ico (-(n : ℤ)) 0 : Set ℤ) ∪
        ((Nat.cast : ℕ → ℤ) '' (valueSemigroup k X Q P : Set ℕ)ᶜ)).Finite :=
      (Finset.finite_toSet _).union ((finite_compl_valueSemigroup Q P huni hP).image Nat.cast)
    have hub : G.ncard ≤ n + ((valueSemigroup k X Q P : Set ℕ)ᶜ).ncard := by
      calc G.ncard ≤ ((Finset.Ico (-(n : ℤ)) 0 : Set ℤ) ∪
            ((Nat.cast : ℕ → ℤ) '' (valueSemigroup k X Q P : Set ℕ)ᶜ)).ncard :=
          Set.ncard_le_ncard hG_upper hfin_u
        _ ≤ _ := Set.ncard_union_le _ _
        _ = _ := by rw [Set.ncard_coe_finset, Int.card_Ico, sub_neg_eq_add, zero_add,
          Int.toNat_natCast,
            Set.ncard_image_of_injective _ Nat.cast_injective]
    obtain ⟨c₀, hlarge⟩ := exists_conductor_nat_valueSemigroup Q P huni hP
    let A : Finset ℕ := (Finset.range (c₀ + n)).filter (· ∈ valueSemigroup k X Q P)
    let B : Finset ℕ := ((Finset.range c₀).filter (· ∈ valueSemigroup k X Q P)).image (· + n)
    have hA_card : A.card = ((Finset.range c₀).filter (· ∈ valueSemigroup k X Q P)).card + n := by
      have hdisj : Disjoint ((Finset.range c₀).filter (· ∈ valueSemigroup k X Q P))
          ((Finset.Ico c₀ (c₀ + n)).filter (· ∈ valueSemigroup k X Q P)) :=
        Finset.disjoint_left.mpr fun x h1 h2 ↦ by
          rw [Finset.mem_filter, Finset.mem_range] at h1
          rw [Finset.mem_filter, Finset.mem_Ico] at h2; omega
      have hunion : A = ((Finset.range c₀).filter (· ∈ valueSemigroup k X Q P)) ∪
          ((Finset.Ico c₀ (c₀ + n)).filter (· ∈ valueSemigroup k X Q P)) := by
        ext x; simp only [A, Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        exact ⟨fun ⟨h1, h2⟩ ↦ if hx : x < c₀ then Or.inl ⟨hx, h2⟩ else Or.inr ⟨⟨by omega, h1⟩, h2⟩,
          fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩) (fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h2, h3⟩)⟩
      rw [hunion, Finset.card_union_of_disjoint hdisj,
        Finset.filter_eq_self.mpr fun m hm ↦ hlarge m (Finset.mem_Ico.mp hm).1,
        Nat.card_Ico, Nat.add_sub_cancel_left]
    have hn_le_sdiff : n ≤ (A \ B).card := by
      have hB : B.card ≤ ((Finset.range c₀).filter (· ∈ valueSemigroup k X Q P)).card :=
        Finset.card_image_le
      have := Finset.le_card_sdiff B A; omega
    have hmap_sub : ∀ s ∈ A \ B, (s : ℤ) - (n : ℤ) ∈ G := fun s hs ↦ by
      obtain ⟨hsA, hsB⟩ := Finset.mem_sdiff.mp hs
      obtain ⟨hs_rng, ⟨a, haR, ha0, has⟩⟩ := Finset.mem_filter.mp hsA
      rw [Finset.mem_range] at hs_rng
      refine ⟨⟨a * f, D_f.smul_mem ⟨a, haR⟩
        (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton f))),
        mul_ne_zero ha0 hf0, by rw [P.ord_mul ha0 hf0, has, hn_eq]; omega⟩, fun ⟨t, htS, hteq⟩ ↦
        hsB (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr
          ⟨Finset.mem_range.mpr (by omega), htS⟩, by omega⟩)⟩
    refine ⟨hn_le_sdiff.trans (by
      rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _
        (fun (s₁ s₂ : ℕ) (h : (s₁ : ℤ) - (n : ℤ) = (s₂ : ℤ) - (n : ℤ)) ↦ by omega)]
      exact Set.ncard_le_ncard (fun _ ⟨s, hs, hsq⟩ ↦ hsq ▸ hmap_sub s hs) (hfin_u.subset hG_upper)),
        hub⟩

/-- **Lemma 2.8 (3)** (paper `ℤ`-inequality form):
`n - δ_Q ≤ dim_k ((𝒪_{X,Q} + f 𝒪_{X,Q}) / 𝒪_{X,Q}) ≤ n + δ_Q`. -/
theorem finrank_adjoin_principal_bounds_int [X.IsCurveOver k] (Q : CodimensionOnePoint X)
    (P : Place k X.functionField) (huni : IsUnibranch k X Q) (hP : P ∈ branches k X Q)
    (hdeg : P.degree = 1) (f : X.functionField) (hf0 : f ≠ 0) :
    let D_f : Submodule (localSubring k X Q) X.functionField :=
      Submodule.span (localSubring k X Q) ({1, f} : Set X.functionField)
    let n : ℕ := (-P.ord f).toNat
    (n : ℤ) - (singularityDegree k X Q : ℤ) ≤
        (Module.finrank k (D_f.restrictScalars k ⧸
          (localSubring k X Q).toSubmodule.comap (D_f.restrictScalars k).subtype) : ℤ) ∧
      (Module.finrank k (D_f.restrictScalars k ⧸
        (localSubring k X Q).toSubmodule.comap (D_f.restrictScalars k).subtype) : ℤ) ≤
        (n : ℤ) + (singularityDegree k X Q : ℤ) := by
  intro D_f n
  obtain ⟨hlo, hhi⟩ := finrank_adjoin_principal_bounds Q P huni hP hdeg f hf0
  have hlo' : (n : ℤ) ≤ Module.finrank k (D_f.restrictScalars k ⧸
      (localSubring k X Q).toSubmodule.comap (D_f.restrictScalars k).subtype) :=
        Int.ofNat_le.mpr hlo
  have : (0 : ℤ) ≤ singularityDegree k X Q := Nat.cast_nonneg _
  exact ⟨by omega, by exact_mod_cast hhi⟩

end ValueSemigroups

attribute [nolint defsWithUnderscore] IsMaximalCurve IsNonSplitSingularity valueSemigroup
  IsOrdinaryCusp valueSet
end Papers.arxiv_2609_22557
