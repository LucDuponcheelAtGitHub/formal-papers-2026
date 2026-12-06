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

public import Papers.arxiv_2609_22557.PlaneCubicModel

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# The Nodal Plane Cubic Example (Section 2.2, Example 2.5)

This module completes the formalization of Example 2.5 of Hilario, Salomão,
and Martins (arXiv:2609.22557v3) on the projective scheme `planeCubicCurve k ⊂ ℙ²_k`:

* `planeCubic_singularityDegree_eq_zero_of_ne_node`, `planeCubic_singularityDegree_node`,
  `planeCubic_singularLocus`, `planeCubic_arithmeticGenus`: `Sing(C_q) = {Q₀}` where
  `Q₀ = (0 : 0 : 1)` is the unique singular point, with `δ_{Q₀} = 1` and arithmetic genus `π = 1`;
* `planeCubic_isNonSplit_iff`, `planeCubic_isNonSplit_iff_mod_four`: `Q₀` is a non-split node iff
  `-1` is a non-square in `k` (equivalently `q % 4 = 3`);
* `planeCubic_numberOfRationalPoints_of_not_isSquare`,
  `planeCubic_numberOfRationalPoints_of_isSquare`, `planeCubic_isMaximal_iff`: `#C_q(k) = q + 2`
  when `q % 4 = 3`, `#C_q(k) = q` when `q % 4 = 1`, and `C_q` is maximal over `k` iff `q % 4 = 3`.

All results are proved under standard Lean axioms.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial TauCeti TauCeti.AlgebraicGeometry

namespace Papers.arxiv_2609_22557

universe u

section PlaneCubicGeometry

variable {k : Type u} [Field k]

private theorem algebraMap_X_sq_add_one :
    algebraMap k[X] (RatFunc k) (Polynomial.X ^ 2 + 1) = (RatFunc.X ^ 2 + 1 : RatFunc k) := by
  simp [RatFunc.algebraMap_X]

/-- Every point of `C_q` other than `Q₀` is smooth (`δ_Q = 0`). -/
theorem planeCubic_singularityDegree_eq_zero_of_ne_node
    {Q : CodimensionOnePoint (planeCubicCurve k)} (hQ : Q ≠ planeCubicNode k) :
    singularityDegree k (planeCubicCurve k) Q = 0 := by
  obtain ⟨P', hP'⟩ := branches_nonempty (k := k) Q
  let P : Place k (RatFunc k) := Place.map (planeCubicFunctionFieldEquiv k) P'
  have hP'_eq : P' = Place.map (planeCubicFunctionFieldEquiv k).symm P := by
    rw [Place.map_map]; simp
  have hPQ : planeCubicPointOfPlace P = Q :=
    (branches_planeCubicPointOfPlace_iff Q P).mp (hP'_eq ▸ hP')
  have hnot_pos : ¬ 0 < P.ord (RatFunc.X ^ 2 + 1) := fun hpos ↦
    hQ (hPQ.symm.trans (planeCubicPointOfPlace_eq_node_of_ord_pos hpos))
  have huni_p : ∀ p' : CodimensionOnePoint (planeCubicSmooth k),
      toPlaneCubicCurve k (p' : planeCubicSmooth k) = (Q : planeCubicCurve k) →
        p' = (twoChartModel.equivPlace (hF := IsFunctionField.ratFunc k)
          (hx := RatFunc.X_ne_zero (K := k)) (RatFunc.transcendental_X (K := k))).symm P := by
    intro p' hp'
    let eP := twoChartModel.equivPlace (hF := IsFunctionField.ratFunc k)
      (hx := RatFunc.X_ne_zero (K := k)) (RatFunc.transcendental_X (K := k))
    have hP₂Q : planeCubicPointOfPlace (eP p') = Q := Subtype.ext (by
      rw [coe_planeCubicPointOfPlace]; simpa [eP] using hp')
    have hPeq := planeCubicPointOfPlace_injective_away_from_node hnot_pos (hPQ.trans hP₂Q.symm)
    rw [hPeq]; exact (eP.symm_apply_apply p').symm
  rw [singularityDegree_eq_zero_iff]
  refine le_antisymm (localSubring_le_integralClosureLocal Q) fun z hz ↦ ?_
  rw [mem_localSubring_planeCubic_iff]
  have hzP : planeCubicFunctionFieldEquiv k z ∈ P.integers := by
    have hzP' : z ∈ P'.integers := (mem_integralClosureLocal_iff_forall_branches Q z).mp hz P' hP'
    change planeCubicFunctionFieldEquiv k z ∈
      (Place.map (planeCubicFunctionFieldEquiv k) P').integers
    rw [Place.mem_integers_map_iff, AlgEquiv.symm_apply_apply]
    exact hzP'
  by_cases hinf : P = Place.infty k
  · have hPQ_inf : planeCubicPointOfPlace (Place.infty k) = Q := hinf ▸ hPQ
    have hPQ_inf_val := (coe_planeCubicPointOfPlace (Place.infty k)).symm.trans
      (congrArg Subtype.val hPQ_inf)
    have huni_inf : ∀ p' : CodimensionOnePoint (planeCubicSmooth k),
        toPlaneCubicCurve k (p' : planeCubicSmooth k) = (Q : planeCubicCurve k) →
          p' = (twoChartModel.equivPlace (hF := IsFunctionField.ratFunc k)
            (hx := RatFunc.X_ne_zero (K := k))
            (RatFunc.transcendental_X (K := k))).symm (Place.infty k) := hinf ▸ huni_p
    have hzP_inf : planeCubicFunctionFieldEquiv k z ∈ (Place.infty k).integers := hinf ▸ hzP
    have hQ_chart1 : (Q : planeCubicCurve k) ∈
        chartOpenOnImageCurve (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
          (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) 2 1 :=
      (congrArg Subtype.val hPQ_inf) ▸ mem_chartOpen_of_reg (planeCubicTuple_one_ne_zero k)
        (reg_chart1_infty (k := k))
    have hcond := exists_conductor_stalkSubalgebra_of_unibranch (IsFunctionField.ratFunc k)
      (RatFunc.X_ne_zero (K := k)) (RatFunc.transcendental_X (K := k)) (planeCubicTuple k)
      (planeCubicTuple_two_ne_zero k) (planeCubicTuple_one_ne_zero k)
      (planeCubic_birational_chart1 k) hQ_chart1 hPQ_inf_val huni_inf
    have hRP : ∀ r ∈ stalkSubalgebra (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
        (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) 2 (Q : planeCubicCurve k),
        r ∈ (Place.infty k).integers := fun r hr ↦ by
      have hr' : (planeCubicFunctionFieldEquiv k).symm r ∈
          localSubring k (planeCubicCurve k) Q := by
        rw [mem_localSubring_planeCubic_iff, AlgEquiv.apply_symm_apply]; exact hr
      have hrP' : (planeCubicFunctionFieldEquiv k).symm r ∈ P'.integers :=
        ((mem_branches_iff Q P').mp hP').1 hr'
      rw [← hinf]
      change r ∈ (Place.map (planeCubicFunctionFieldEquiv k) P').integers
      rw [Place.mem_integers_map_iff]; exact hrP'
    have hinvX_mem : (RatFunc.X : RatFunc k)⁻¹ ∈ stalkSubalgebra (IsFunctionField.ratFunc k)
        (RatFunc.X_ne_zero (K := k)) (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) 2
        (Q : planeCubicCurve k) := by
      have hsimp : planeCubicTuple k 0 / planeCubicTuple k 1 = (RatFunc.X : RatFunc k)⁻¹ := by
        rw [planeCubicTuple_zero, planeCubicTuple_one]
        have h0 := planeCubicTuple_zero_ne_zero k; rw [planeCubicTuple_zero] at h0
        rw [div_mul_cancel_right₀ h0]
      rw [mem_stalkSubalgebra_iff_exists_div _ _ _ _ (planeCubicTuple_two_ne_zero k)
        (planeCubicTuple_one_ne_zero k) hQ_chart1 hPQ_inf_val]
      exact ⟨(RatFunc.X : RatFunc k)⁻¹, hsimp ▸ div_mem_chartSubalgebra (planeCubicTuple k) 1 0,
        1, one_mem _, one_ne_zero, Place.ord_one _, (div_one _).symm⟩
    have hres_surj : ∀ y : (Place.infty k).ResidueField, ∃ r, ∃ hr : r ∈
        stalkSubalgebra (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
          (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) 2 (Q : planeCubicCurve k),
        IsLocalRing.residue (Place.infty k).integers ⟨r, hRP r hr⟩ = y := fun y ↦ by
      have hdeg1 : (Place.infty k).degree = 1 := Place.degree_infty k
      let c := ((Place.infty k).residueFieldEquivOfDegreeEqOne hdeg1).symm y
      refine ⟨algebraMap k (RatFunc k) c, algebraMap_mem _ c, ?_⟩
      change IsLocalRing.residue (Place.infty k).integers
        (algebraMap k (Place.infty k).integers c) = y
      rw [← (Place.infty k).algebraMap_residueField,
        ← (Place.infty k).residueFieldEquivOfDegreeEqOne_apply hdeg1 c]
      exact AlgEquiv.apply_symm_apply _ y
    exact (eq_integers_of_uniformizer_and_residue_surj (Place.infty k) _ hRP hcond hres_surj
      ⟨(RatFunc.X : RatFunc k)⁻¹, hinvX_mem, Place.ord_infty_inv_X⟩ _).mpr hzP_inf
  · have hP_ord0 : P.ord (RatFunc.X ^ 2 + 1) = 0 :=
      le_antisymm (not_lt.mp hnot_pos) (ord_X_sq_add_one_nonneg hinf)
    have hQ_chart0 : (Q : planeCubicCurve k) ∈
        chartOpenOnImageCurve (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
          (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) 2 0 :=
      (congrArg Subtype.val hPQ) ▸ mem_chartOpen_of_reg (planeCubicTuple_zero_ne_zero k)
        (reg_chart0_of_ord_zero hinf hP_ord0)
    have hX_chart0 : (RatFunc.X : RatFunc k) ∈ chartSubalgebra (k := k) (planeCubicTuple k) 0 := by
      have hsimp : planeCubicTuple k 1 / planeCubicTuple k 0 = (RatFunc.X : RatFunc k) := by
        rw [planeCubicTuple_one, planeCubicTuple_zero]
        have h0 := planeCubicTuple_zero_ne_zero k; rw [planeCubicTuple_zero] at h0
        exact mul_div_cancel_right₀ _ h0
      exact hsimp ▸ div_mem_chartSubalgebra (planeCubicTuple k) 0 0
    have hpoly_chart0 : ∀ p : k[X], algebraMap k[X] (RatFunc k) p ∈
        chartSubalgebra (k := k) (planeCubicTuple k) 0 := fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => rw [map_add]; exact add_mem hp₁ hp₂
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, RatFunc.algebraMap_C,
          RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C]
        exact mul_mem (algebraMap_mem _ a) (pow_mem hX_chart0 n)
    rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with hPinf | ⟨q, hq, hPq⟩
    · exact (hinf hPinf).elim
    have hPQ_q : planeCubicPointOfPlace (Place.adicOfIrreducible hq) = Q := hPq ▸ hPQ
    have hPQ_q_val := (coe_planeCubicPointOfPlace (Place.adicOfIrreducible hq)).symm.trans
      (congrArg Subtype.val hPQ_q)
    have hzP_q : planeCubicFunctionFieldEquiv k z ∈ (Place.adicOfIrreducible hq).integers :=
      hPq ▸ hzP
    rw [mem_stalkSubalgebra_iff_exists_div _ _ _ _ (planeCubicTuple_two_ne_zero k)
      (planeCubicTuple_zero_ne_zero k) hQ_chart0 hPQ_q_val]
    set f := planeCubicFunctionFieldEquiv k z
    have hnum_div : f = algebraMap k[X] (RatFunc k) f.num / algebraMap k[X] (RatFunc k) f.denom :=
      (RatFunc.num_div_denom f).symm
    have hq_ndvd : ¬ q ∣ f.denom := fun hdvd ↦ by
      have hcop := RatFunc.isCoprime_num_denom f
      have hq_ndvd_num : ¬ q ∣ f.num := fun hnum ↦ hq.not_isUnit (hcop.isUnit_of_dvd' hnum hdvd)
      have hnum0 : f.num ≠ 0 := fun h0 ↦ hq_ndvd_num (h0 ▸ dvd_zero q)
      have hden0 : f.denom ≠ 0 := RatFunc.denom_ne_zero f
      have hnn := (Place.adicOfIrreducible hq).mem_integers_iff_ord_nonneg.mp hzP_q
      rw [hnum_div, (Place.adicOfIrreducible hq).ord_div (RatFunc.algebraMap_ne_zero hnum0)
        (RatFunc.algebraMap_ne_zero hden0), Place.ord_adicOfIrreducible_algebraMap hq,
        Place.ord_adicOfIrreducible_algebraMap hq] at hnn
      have hfin_num : FiniteMultiplicity q f.num := .of_not_isUnit hq.not_isUnit hnum0
      have hmult_num : multiplicity q f.num = 0 := (multiplicity_eq_zero hfin_num).mpr hq_ndvd_num
      have hfin_den : FiniteMultiplicity q f.denom := .of_not_isUnit hq.not_isUnit hden0
      have hmult_den : 1 ≤ multiplicity q f.denom := by
        rwa [← hfin_den.pow_dvd_iff_le_multiplicity, pow_one]
      omega
    have hfin_den : FiniteMultiplicity q f.denom :=
      .of_not_isUnit hq.not_isUnit (RatFunc.denom_ne_zero f)
    refine ⟨algebraMap k[X] (RatFunc k) f.num, hpoly_chart0 f.num,
      algebraMap k[X] (RatFunc k) f.denom, hpoly_chart0 f.denom,
      RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f), ?_, hnum_div⟩
    rw [Place.ord_adicOfIrreducible_algebraMap hq, (multiplicity_eq_zero hfin_den).mpr hq_ndvd]; rfl

/-- Elements of `chartSubalgebra (planeCubicTuple k) 2` have constant residue mod `t² + 1`. -/
private theorem chartSubalgebra2_sub_const_ord_pos (a : RatFunc k)
    (ha : a ∈ chartSubalgebra (k := k) (planeCubicTuple k) 2) :
    ∃ c : k, ∀ P : Place k (RatFunc k), 0 < P.ord (RatFunc.X ^ 2 + 1) →
      a - algebraMap k (RatFunc k) c = 0 ∨ 0 < P.ord (a - algebraMap k (RatFunc k) c) := by
  let T : Subalgebra k (RatFunc k) :=
    { carrier := {z : RatFunc k | ∃ c : k, ∀ P : Place k (RatFunc k),
        0 < P.ord (RatFunc.X ^ 2 + 1) →
          z - algebraMap k (RatFunc k) c = 0 ∨ 0 < P.ord (z - algebraMap k (RatFunc k) c)}
      mul_mem' := fun {x₁ x₂} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ * c₂, fun P hP ↦ by
        rw [show x₁ * x₂ - algebraMap k (RatFunc k) (c₁ * c₂) =
            (x₁ - algebraMap k (RatFunc k) c₁) * (x₂ - algebraMap k (RatFunc k) c₂) +
            (x₁ - algebraMap k (RatFunc k) c₁) * algebraMap k (RatFunc k) c₂ +
            (x₂ - algebraMap k (RatFunc k) c₂) * algebraMap k (RatFunc k) c₁ by
              rw [map_mul]; ring]
        exact ord_add_pos_or_zero
          (ord_add_pos_or_zero
            (ord_mul_pos_or_zero (h₁ P hP) ((h₂ P hP).imp_right le_of_lt))
            (ord_mul_pos_or_zero (h₁ P hP) (Or.inr (by rw [P.ord_algebraMap c₂]))))
          (ord_mul_pos_or_zero (h₂ P hP) (Or.inr (by rw [P.ord_algebraMap c₁])))⟩
      one_mem' := ⟨1, fun _ _ ↦ Or.inl (by simp)⟩
      add_mem' := fun {x₁ x₂} ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, fun P hP ↦ by
        rw [show x₁ + x₂ - algebraMap k (RatFunc k) (c₁ + c₂) =
          (x₁ - algebraMap k (RatFunc k) c₁) + (x₂ - algebraMap k (RatFunc k) c₂) by
            rw [map_add]; ring]
        exact ord_add_pos_or_zero (h₁ P hP) (h₂ P hP)⟩
      zero_mem' := ⟨0, fun _ _ ↦ Or.inl (by simp)⟩
      algebraMap_mem' c := ⟨c, fun _ _ ↦ Or.inl (sub_self _)⟩ }
  have hle : chartSubalgebra (k := k) (planeCubicTuple k) 2 ≤ T := by
    rw [chartSubalgebra_def]; refine Algebra.adjoin_le ?_
    rintro _ ⟨j, rfl⟩; refine ⟨0, fun P hP ↦ ?_⟩
    have hX := ord_X_eq_zero_of_ord_X_sq_add_one_pos hP
    have h2ord : P.ord (planeCubicTuple k 2) = 0 := by
      rw [planeCubicTuple_two, Place.ord_neg, Place.ord_pow, hX]; norm_num
    right; simp only [map_zero, sub_zero]
    fin_cases j
    · change 0 < P.ord (planeCubicTuple k 0 / planeCubicTuple k 2)
      rw [P.ord_div (planeCubicTuple_zero_ne_zero k) (planeCubicTuple_two_ne_zero k), h2ord,
        sub_zero, planeCubicTuple_zero]; exact hP
    · change 0 < P.ord (planeCubicTuple k 1 / planeCubicTuple k 2)
      rw [P.ord_div (planeCubicTuple_one_ne_zero k) (planeCubicTuple_two_ne_zero k), h2ord,
        sub_zero, planeCubicTuple_one, P.ord_mul (RatFunc.X_ne_zero (K := k))
          (by simpa [planeCubicTuple_zero] using planeCubicTuple_zero_ne_zero k), hX, zero_add]
      exact hP
  exact hle ha

/-- Elements of `stalkSubalgebra ... Q₀` have equal constant residue at all branches over `Q₀`. -/
private theorem exists_const_residue_of_mem_stalkSubalgebra_node {f : RatFunc k}
    (hf : f ∈ stalkSubalgebra (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
      (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) 2
      (planeCubicNode k : planeCubicCurve k)) :
    ∃ c : k, ∀ P : Place k (RatFunc k), 0 < P.ord (RatFunc.X ^ 2 + 1) →
      f - algebraMap k (RatFunc k) c = 0 ∨ 0 < P.ord (f - algebraMap k (RatFunc k) c) := by
  set P₀ := (exists_place_ord_X_sq_add_one_pos (k := k)).choose
  have hP₀ : 0 < P₀.ord (RatFunc.X ^ 2 + 1) :=
    (exists_place_ord_X_sq_add_one_pos (k := k)).choose_spec
  have hnode_val :=
    (coe_planeCubicPointOfPlace P₀).symm.trans (congrArg Subtype.val (planeCubicNode_def k).symm)
  obtain ⟨a, ha, b, hb, hb0, hb_ord0, hfab⟩ :=
    (mem_stalkSubalgebra_iff_exists_div _ _ _ _ (planeCubicTuple_two_ne_zero k)
      (planeCubicTuple_two_ne_zero k) (planeCubicNode_mem_chart2 (k := k)) hnode_val _).mp hf
  have hb_ord0' : P₀.ord b = 0 := hb_ord0
  obtain ⟨ca, hca⟩ := chartSubalgebra2_sub_const_ord_pos a ha
  obtain ⟨cb, hcb⟩ := chartSubalgebra2_sub_const_ord_pos b hb
  have hcb0 : cb ≠ 0 := fun h0 ↦ by
    rw [h0, map_zero, sub_zero] at hcb
    rcases hcb P₀ hP₀ with hb0' | hpos'; · exact hb0 hb0'
    · omega
  have hcbF0 : algebraMap k (RatFunc k) cb ≠ 0 := fun h0 ↦
    hcb0 ((algebraMap k (RatFunc k)).injective (by simpa using h0))
  refine ⟨ca / cb, fun P hP ↦ ?_⟩
  rw [hfab]
  have hbP0 : P.ord b = 0 := by
    rw [show b = (b - algebraMap k (RatFunc k) cb) + algebraMap k (RatFunc k) cb by ring]
    rcases hcb P hP with h0 | hpos
    · rw [h0, zero_add, P.ord_algebraMap]
    · have hne0 : b - algebraMap k (RatFunc k) cb ≠ 0 := fun h0 ↦ by
        rw [h0, P.ord_zero] at hpos; omega
      rw [P.ord_add_eq_min_of_ord_ne hne0 hcbF0 (by rw [P.ord_algebraMap]; omega), P.ord_algebraMap]
      omega
  rw [show a / b - algebraMap k (RatFunc k) (ca / cb) =
      ((a - algebraMap k (RatFunc k) ca) * algebraMap k (RatFunc k) cb +
        -((b - algebraMap k (RatFunc k) cb) * algebraMap k (RatFunc k) ca)) /
        (b * algebraMap k (RatFunc k) cb) by
      rw [map_div₀, div_sub_div _ _ hb0 hcbF0]; congr 1; ring]
  have h1 := ord_mul_pos_or_zero (hca P hP) (Or.inr (by rw [P.ord_algebraMap cb]))
  have h2' := ord_mul_pos_or_zero (hcb P hP) (Or.inr (by rw [P.ord_algebraMap ca]))
  have h2 : -((b - algebraMap k (RatFunc k) cb) * algebraMap k (RatFunc k) ca) = 0 ∨
      0 < P.ord (-((b - algebraMap k (RatFunc k) cb) * algebraMap k (RatFunc k) ca)) :=
    h2'.imp (fun h ↦ by rw [h, neg_zero]) (fun h ↦ by rwa [Place.ord_neg])
  rcases ord_add_pos_or_zero h1 h2 with hnum0 | hnump
  · exact Or.inl (by rw [hnum0, zero_div])
  · right
    have hnum_ne : (a - algebraMap k (RatFunc k) ca) * algebraMap k (RatFunc k) cb +
        -((b - algebraMap k (RatFunc k) cb) * algebraMap k (RatFunc k) ca) ≠ 0 := fun h0 ↦ by
      rw [h0, P.ord_zero] at hnump; omega
    rw [P.ord_div hnum_ne (mul_ne_zero hb0 hcbF0), P.ord_mul hb0 hcbF0, hbP0,
      P.ord_algebraMap cb, add_zero, sub_zero]
    exact hnump

/-- `Q₀` is a `k`-rational point of `C_q`. -/
theorem planeCubicNode_isRationalPoint :
    IsRationalPoint k (planeCubicCurve k) (planeCubicNode k) := by
  rw [isRationalPoint_iff, pointDegree_def, Scheme.residueDegree_over_eq_finrank]
  have hsurj : Function.Surjective (Algebra.linearMap k
      ((planeCubicCurve k).residueField (planeCubicNode k : _))) := by
    intro y
    obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective
      (R := (planeCubicCurve k).presheaf.stalk (planeCubicNode k : _)) y
    set z : (planeCubicCurve k).functionField :=
      algebraMap ((planeCubicCurve k).presheaf.stalk _) (planeCubicCurve k).functionField s
    have hz_stalk := (mem_localSubring_planeCubic_iff (planeCubicNode k) z).mp
      ((mem_localSubring_iff (planeCubicNode k) z).mpr ⟨s, rfl⟩)
    obtain ⟨c, hc⟩ := exists_const_residue_of_mem_stalkSubalgebra_node hz_stalk
    set P₀ := (exists_place_ord_X_sq_add_one_pos (k := k)).choose
    have hP₀ : 0 < P₀.ord (RatFunc.X ^ 2 + 1) :=
      (exists_place_ord_X_sq_add_one_pos (k := k)).choose_spec
    refine ⟨c, ?_⟩
    change IsLocalRing.residue ((planeCubicCurve k).presheaf.stalk _) (algebraMap k _ c) =
      IsLocalRing.residue ((planeCubicCurve k).presheaf.stalk _) s
    symm; rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff]
    have hdiff_mem : z - algebraMap k (planeCubicCurve k).functionField c ∈
        localSubring k (planeCubicCurve k) (planeCubicNode k) :=
      (mem_localSubring_iff _ _).mpr ⟨s - algebraMap k _ c, by
        rw [map_sub, ← IsScalarTower.algebraMap_apply k _ _]⟩
    have hP₀_br : Place.map (planeCubicFunctionFieldEquiv k).symm P₀ ∈
        branches k (planeCubicCurve k) (planeCubicNode k) :=
      (branches_planeCubicPointOfPlace_iff (planeCubicNode k) P₀).mpr (planeCubicNode_def k).symm
    have hval_lt : (Place.map (planeCubicFunctionFieldEquiv k).symm P₀).valuation
        (z - algebraMap k (planeCubicCurve k).functionField c) < 1 := by
      rw [Place.valuation_map]
      have heq : planeCubicFunctionFieldEquiv k
          (z - algebraMap k (planeCubicCurve k).functionField c) =
          planeCubicFunctionFieldEquiv k z - algebraMap k (RatFunc k) c := by
        rw [map_sub, AlgEquiv.commutes]
      rw [show ((planeCubicFunctionFieldEquiv k).symm.symm : _ → _) =
        planeCubicFunctionFieldEquiv k from rfl, heq]
      rcases hc P₀ hP₀ with h0 | hpos
      · rw [h0, map_zero]; exact zero_lt_one
      · exact (P₀.valuation_lt_one_iff_ord_pos
          (fun h0 ↦ by rw [h0, P₀.ord_zero] at hpos; omega)).mpr hpos
    have hnu := (((mem_branches_iff (planeCubicNode k) _).mp hP₀_br).2 _ hdiff_mem).mp hval_lt
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    intro hu; apply hnu
    have hu' : IsUnit (stalkEquivLocalSubring k (planeCubicCurve k) (planeCubicNode k)
        (s - algebraMap k _ c)) := hu.map (stalkEquivLocalSubring _ _ _).toRingHom
    have heq_sub : stalkEquivLocalSubring k (planeCubicCurve k) (planeCubicNode k)
        (s - algebraMap k _ c) =
        ⟨z - algebraMap k (planeCubicCurve k).functionField c, hdiff_mem⟩ :=
      Subtype.ext (by
        rw [coe_stalkEquivLocalSubring, map_sub, ← IsScalarTower.algebraMap_apply k _ _])
    exact heq_sub ▸ hu'
  have hbij : Function.Bijective (Algebra.linearMap k
      ((planeCubicCurve k).residueField (planeCubicNode k : _))) :=
    ⟨RingHom.injective (algebraMap k _), hsurj⟩
  rw [← (LinearEquiv.ofBijective _ hbij).finrank_eq, Module.finrank_self]

/-- Direct calculation of `stalkSubalgebra` at `Q₀`: every element of `k(t)` lying in all branches
over `Q₀` with equal constant residue in `k` belongs to `stalkSubalgebra ... Q₀`. -/
private theorem mem_stalkSubalgebra_node_of_const_residue (h2 : (2 : k) ≠ 0) (z : RatFunc k)
    (c : k) (hz : ∀ P : Place k (RatFunc k), 0 < P.ord (RatFunc.X ^ 2 + 1) →
      z - algebraMap k (RatFunc k) c = 0 ∨ 0 < P.ord (z - algebraMap k (RatFunc k) c)) :
    z ∈ stalkSubalgebra (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
      (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) 2
      (planeCubicNode k : planeCubicCurve k) := by
  let S := stalkSubalgebra (IsFunctionField.ratFunc k) (RatFunc.X_ne_zero (K := k))
    (RatFunc.transcendental_X (K := k)) (planeCubicTuple k) 2
    (planeCubicNode k : planeCubicCurve k)
  let A := chartSubalgebra (k := k) (planeCubicTuple k) 2
  set w := z - algebraMap k (RatFunc k) c
  suffices hw : w ∈ S from (sub_add_cancel z _ : w + _ = z) ▸ add_mem hw (algebraMap_mem S c)
  by_cases hw0 : w = 0
  · exact hw0 ▸ zero_mem S
  have hdvd_num : (Polynomial.X ^ 2 + 1 : k[X]) ∣ w.num := by
    have hnum0 : w.num ≠ 0 := fun h0 ↦
      hw0 (by rw [← RatFunc.num_div_denom w, h0, map_zero, zero_div])
    have hden0 : w.denom ≠ 0 := RatFunc.denom_ne_zero w
    refine X_sq_add_one_dvd_of_forall_irred h2 fun q hq hqdvd ↦ ?_
    have hord_pos : 0 < (Place.adicOfIrreducible hq).ord (RatFunc.X ^ 2 + 1) := by
      rw [← algebraMap_X_sq_add_one]
      exact (ord_adicOfIrreducible_pos_iff_dvd hq poly_X_sq_add_one_ne_zero).mpr hqdvd
    have hw_pos : 0 < (Place.adicOfIrreducible hq).ord w :=
      (hz (Place.adicOfIrreducible hq) hord_pos).resolve_left hw0
    rw [← RatFunc.num_div_denom w, (Place.adicOfIrreducible hq).ord_div
      (RatFunc.algebraMap_ne_zero hnum0) (RatFunc.algebraMap_ne_zero hden0),
      Place.ord_adicOfIrreducible_algebraMap hq,
      Place.ord_adicOfIrreducible_algebraMap hq] at hw_pos
    have hfin : FiniteMultiplicity q w.num := .of_not_isUnit hq.not_isUnit hnum0
    rw [← pow_one q, hfin.pow_dvd_iff_le_multiplicity]; omega
  have hcop_den : IsCoprime (Polynomial.X ^ 2 + 1 : k[X]) w.denom :=
    (RatFunc.isCoprime_num_denom w).of_isCoprime_of_dvd_left hdvd_num
  have hx0_mem := div_mem_chartSubalgebra (k := k) (planeCubicTuple k) 2 0
  have hy0_mem := div_mem_chartSubalgebra (k := k) (planeCubicTuple k) 2 1
  have ht_sq_mem : (RatFunc.X : RatFunc k) ^ 2 ∈ A := by
    rw [show (RatFunc.X : RatFunc k) ^ 2 = (planeCubicTuple k 1 / planeCubicTuple k 2) ^ 2 +
        (planeCubicTuple k 0 / planeCubicTuple k 2) - 1 by
      rw [planeCubicTuple_zero, planeCubicTuple_one, planeCubicTuple_two]
      field_simp [RatFunc.X_ne_zero (K := k)]; ring]
    exact sub_mem (add_mem (pow_mem hy0_mem 2) hx0_mem) (one_mem A)
  have ht_mul_mem : (RatFunc.X : RatFunc k) * (RatFunc.X ^ 2 + 1) ∈ A := by
    rw [show (RatFunc.X : RatFunc k) * (RatFunc.X ^ 2 + 1) =
        -(RatFunc.X ^ 2) * (planeCubicTuple k 1 / planeCubicTuple k 2) by
      rw [planeCubicTuple_one, planeCubicTuple_two]; field_simp [RatFunc.X_ne_zero (K := k)]]
    exact mul_mem (neg_mem ht_sq_mem) hy0_mem
  have ht2p1_mem : (RatFunc.X ^ 2 + 1 : RatFunc k) ∈ A := add_mem ht_sq_mem (one_mem A)
  have hpoly_mul_mem : ∀ q : k[X],
      algebraMap k[X] (RatFunc k) ((Polynomial.X ^ 2 + 1) * q) ∈ A := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add q₁ q₂ h₁ h₂ => rw [mul_add, map_add]; exact add_mem h₁ h₂
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, RatFunc.algebraMap_C,
        RatFunc.algebraMap_X, ← RatFunc.algebraMap_eq_C, algebraMap_X_sq_add_one]
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · rw [pow_mul]
        exact mul_mem ht2p1_mem (mul_mem (algebraMap_mem A a) (pow_mem ht_sq_mem m))
      · rw [pow_add, pow_one, pow_mul,
          show (RatFunc.X ^ 2 + 1 : RatFunc k) *
              (algebraMap k (RatFunc k) a * (((RatFunc.X : RatFunc k) ^ 2) ^ m * RatFunc.X)) =
            algebraMap k (RatFunc k) a *
              (((RatFunc.X : RatFunc k) * (RatFunc.X ^ 2 + 1)) * ((RatFunc.X : RatFunc k) ^ 2) ^ m)
            by ring]
        exact mul_mem (algebraMap_mem A a) (mul_mem ht_mul_mem (pow_mem ht_sq_mem m))
  obtain ⟨q₀, hq₀⟩ := hdvd_num
  obtain ⟨u, v, huv⟩ := hcop_den
  set P₀ := (exists_place_ord_X_sq_add_one_pos (k := k)).choose
  have hP₀ : 0 < P₀.ord (RatFunc.X ^ 2 + 1) :=
    (exists_place_ord_X_sq_add_one_pos (k := k)).choose_spec
  have hP₀_inf : P₀ ≠ Place.infty k := fun h ↦ by rw [h, ord_infty_X_sq_add_one] at hP₀; omega
  have hv_ne0 : v ≠ 0 := fun hv0 ↦ by
    rw [hv0, zero_mul, add_zero] at huv
    have hu_unit : IsUnit (Polynomial.X ^ 2 + 1 : k[X]) :=
      isUnit_iff_exists_inv.mpr ⟨u, (mul_comm (Polynomial.X ^ 2 + 1) u).trans huv⟩
    have := Polynomial.natDegree_eq_zero_of_isUnit hu_unit
    have := poly_X_sq_add_one_natDegree (k := k); omega
  have hvw_ne0 : algebraMap k[X] (RatFunc k) (v * w.denom) ≠ 0 :=
    RatFunc.algebraMap_ne_zero (mul_ne_zero hv_ne0 (RatFunc.denom_ne_zero w))
  have hvw_eq : algebraMap k[X] (RatFunc k) (v * w.denom) =
      1 - algebraMap k[X] (RatFunc k) ((Polynomial.X ^ 2 + 1) * u) := by
    rw [show v * w.denom = 1 - (Polynomial.X ^ 2 + 1) * u by linear_combination huv,
      map_sub, map_one]
  have hord_vw : P₀.ord (algebraMap k[X] (RatFunc k) (v * w.denom)) = 0 := by
    rw [hvw_eq]
    by_cases hu0 : u = 0; · simp [hu0]
    · have hu_nn : 0 ≤ P₀.ord (algebraMap k[X] (RatFunc k) u) := by
        rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P₀ with hinf' | ⟨q, hq, hPq⟩
        · exact (hP₀_inf hinf').elim
        · rw [hPq, Place.ord_adicOfIrreducible_algebraMap hq]; exact Nat.cast_nonneg _
      have hterm_pos : 0 < P₀.ord (algebraMap k[X] (RatFunc k) ((Polynomial.X ^ 2 + 1) * u)) := by
        rw [map_mul, algebraMap_X_sq_add_one,
          P₀.ord_mul (by simpa [planeCubicTuple_zero] using planeCubicTuple_zero_ne_zero k)
            (RatFunc.algebraMap_ne_zero hu0)]
        omega
      have hterm_ne0 : algebraMap k[X] (RatFunc k) ((Polynomial.X ^ 2 + 1) * u) ≠ 0 := fun h0 ↦ by
        rw [h0, P₀.ord_zero] at hterm_pos; omega
      rw [sub_eq_add_neg, P₀.ord_add_eq_min_of_ord_ne one_ne_zero (neg_ne_zero.mpr hterm_ne0)
        (by rw [Place.ord_one, Place.ord_neg]; omega), Place.ord_one, Place.ord_neg]
      omega
  have hnode_val :=
    (coe_planeCubicPointOfPlace P₀).symm.trans (congrArg Subtype.val (planeCubicNode_def k).symm)
  rw [mem_stalkSubalgebra_iff_exists_div _ _ _ _ (planeCubicTuple_two_ne_zero k)
    (planeCubicTuple_two_ne_zero k) (planeCubicNode_mem_chart2 (k := k)) hnode_val]
  refine ⟨algebraMap k[X] (RatFunc k) (v * w.num), ?_,
    algebraMap k[X] (RatFunc k) (v * w.denom), hvw_eq ▸ sub_mem (one_mem A) (hpoly_mul_mem u),
    hvw_ne0, hord_vw, ?_⟩
  · rw [hq₀, show v * ((Polynomial.X ^ 2 + 1) * q₀) = (Polynomial.X ^ 2 + 1) * (v * q₀) by ring]
    exact hpoly_mul_mem (v * q₀)
  · rw [map_mul, map_mul, mul_div_mul_left _ _ (RatFunc.algebraMap_ne_zero hv_ne0),
      RatFunc.num_div_denom w]

/-- Complete algebraic description of `𝒪_{C_q, Q₀}`: for `char(k) ≠ 2`, `z ∈ 𝒪_{C_q, Q₀}` iff
there exists `c ∈ k` such that `z - c` vanishes at every branch over `Q₀`. -/
private theorem mem_localSubring_node_iff (h2 : (2 : k) ≠ 0)
    (z : (planeCubicCurve k).functionField) :
    z ∈ localSubring k (planeCubicCurve k) (planeCubicNode k) ↔
      ∃ c : k, ∀ P : Place k (RatFunc k), 0 < P.ord (RatFunc.X ^ 2 + 1) →
        planeCubicFunctionFieldEquiv k z - algebraMap k (RatFunc k) c = 0 ∨
          0 < P.ord (planeCubicFunctionFieldEquiv k z - algebraMap k (RatFunc k) c) :=
  (mem_localSubring_planeCubic_iff (planeCubicNode k) z).trans
    ⟨exists_const_residue_of_mem_stalkSubalgebra_node,
      fun ⟨c, hc⟩ ↦ mem_stalkSubalgebra_node_of_const_residue h2 _ c hc⟩

/-- The singularity degree of the ordinary node `Q₀ = (0 : 0 : 1)` is `1` (whether split or
non-split) over any field `k` of characteristic `≠ 2`. -/
theorem planeCubic_singularityDegree_node (h2 : (2 : k) ≠ 0) :
    singularityDegree k (planeCubicCurve k) (planeCubicNode k) = 1 := by
  classical
  let Q₀ := planeCubicNode k
  let e := planeCubicFunctionFieldEquiv k
  have hbr_char : ∀ P : Place k (RatFunc k),
      Place.map e.symm P ∈ branches k (planeCubicCurve k) Q₀ ↔
        0 < P.ord (RatFunc.X ^ 2 + 1) := fun P ↦
    (branches_planeCubicPointOfPlace_iff Q₀ P).trans (planeCubicPointOfPlace_eq_node_iff P)
  have hX_ic : e.symm RatFunc.X ∈ integralClosureLocal k (planeCubicCurve k) Q₀ := by
    rw [mem_integralClosureLocal_iff_forall_branches]
    intro P' hP'
    let P := Place.map e P'
    have hP'_eq : P' = Place.map e.symm P := by rw [Place.map_map]; simp
    have hP_pos : 0 < P.ord (RatFunc.X ^ 2 + 1) := (hbr_char P).mp (hP'_eq ▸ hP')
    rw [hP'_eq, Place.mem_integers_map_iff, show e.symm.symm = e from rfl,
      AlgEquiv.apply_symm_apply, P.mem_integers_iff_ord_nonneg,
      ord_X_eq_zero_of_ord_X_sq_add_one_pos hP_pos]
  let L := (localSubring k (planeCubicCurve k) Q₀).toSubmodule.comap
    (integralClosureLocal k (planeCubicCurve k) Q₀).toSubmodule.subtype
  rw [singularityDegree_def]
  have hspan_top : Submodule.span k ({Submodule.Quotient.mk (p := L) ⟨e.symm RatFunc.X, hX_ic⟩} :
      Set ((integralClosureLocal k (planeCubicCurve k) Q₀).toSubmodule ⧸ L)) = ⊤ := by
    rw [eq_top_iff]; intro q _
    obtain ⟨⟨z, hz⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    set f := e z
    have hf_reg : ∀ P : Place k (RatFunc k), 0 < P.ord (RatFunc.X ^ 2 + 1) → f ∈ P.integers :=
      fun P hP ↦ by
        have hzP :=
          (mem_integralClosureLocal_iff_forall_branches Q₀ z).mp hz _ ((hbr_char P).mpr hP)
        simpa [Place.mem_integers_map_iff, f] using hzP
    have hcop_den : IsCoprime (Polynomial.X ^ 2 + 1 : k[X]) f.denom := by
      have hden0 : f.denom ≠ 0 := RatFunc.denom_ne_zero f
      have hcop_f := RatFunc.isCoprime_num_denom f
      by_contra hncop
      have hgcd_nu : ¬ IsUnit (EuclideanDomain.gcd (Polynomial.X ^ 2 + 1 : k[X]) f.denom) :=
        fun hu ↦ hncop (EuclideanDomain.gcd_isUnit_iff.mp hu)
      have hgcd0 : EuclideanDomain.gcd (Polynomial.X ^ 2 + 1 : k[X]) f.denom ≠ 0 := fun h0 ↦
        hden0 (EuclideanDomain.gcd_eq_zero_iff.mp h0).2
      obtain ⟨q, hq_irr, hq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hgcd_nu hgcd0
      have hq_X2 : q ∣ (Polynomial.X ^ 2 + 1 : k[X]) :=
        hq_dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
      have hq_den : q ∣ f.denom := hq_dvd.trans (EuclideanDomain.gcd_dvd_right _ _)
      have hq_ndvd_num : ¬ q ∣ f.num := fun hnum ↦
        hq_irr.not_isUnit (hcop_f.isUnit_of_dvd' hnum hq_den)
      have hnum0 : f.num ≠ 0 := fun h0 ↦ hq_ndvd_num (h0 ▸ dvd_zero q)
      have hord_X2 : 0 < (Place.adicOfIrreducible hq_irr).ord (RatFunc.X ^ 2 + 1) := by
        rw [← algebraMap_X_sq_add_one]
        exact (ord_adicOfIrreducible_pos_iff_dvd hq_irr poly_X_sq_add_one_ne_zero).mpr hq_X2
      have hnn := (Place.adicOfIrreducible hq_irr).mem_integers_iff_ord_nonneg.mp (hf_reg _ hord_X2)
      rw [← RatFunc.num_div_denom f, (Place.adicOfIrreducible hq_irr).ord_div
        (RatFunc.algebraMap_ne_zero hnum0) (RatFunc.algebraMap_ne_zero hden0),
        Place.ord_adicOfIrreducible_algebraMap hq_irr,
        Place.ord_adicOfIrreducible_algebraMap hq_irr] at hnn
      have hfin_num : FiniteMultiplicity q f.num := .of_not_isUnit hq_irr.not_isUnit hnum0
      have hmult_num : multiplicity q f.num = 0 := (multiplicity_eq_zero hfin_num).mpr hq_ndvd_num
      have hfin_den : FiniteMultiplicity q f.denom := .of_not_isUnit hq_irr.not_isUnit hden0
      have hmult_den : 1 ≤ multiplicity q f.denom := by
        rwa [← hfin_den.pow_dvd_iff_le_multiplicity, pow_one]
      omega
    obtain ⟨u, v, huv⟩ := hcop_den
    let rem : k[X] := (v * f.num) %ₘ (Polynomial.X ^ 2 + 1 : k[X])
    have hmon : (Polynomial.X ^ 2 + 1 : k[X]).Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, poly_X_sq_add_one_natDegree]
      simp [Polynomial.coeff_one]
    have hdeg_rem : rem.natDegree < 2 := by
      have hlt := Polynomial.degree_modByMonic_lt (v * f.num) hmon
      by_cases hr0 : rem = 0; · simp [hr0]
      · have hdeg2 : (Polynomial.X ^ 2 + 1 : k[X]).degree = 2 := by compute_degree!
        rw [hdeg2, Polynomial.degree_eq_natDegree hr0] at hlt; exact_mod_cast hlt
    have hrem_lin : rem =
        Polynomial.C (rem.coeff 0) + Polynomial.C (rem.coeff 1) * Polynomial.X := by
      ext n; rcases n with _ | _ | n
      · simp
      · simp
      · simp [Polynomial.coeff_eq_zero_of_natDegree_lt (show rem.natDegree < n + 2 by omega)]
    have hdvd_rem : (Polynomial.X ^ 2 + 1 : k[X]) ∣ (f.num - f.denom * rem) := by
      have hmod : (Polynomial.X ^ 2 + 1 : k[X]) ∣ (v * f.num - rem) := by
        refine ⟨(v * f.num) /ₘ (Polynomial.X ^ 2 + 1), ?_⟩
        have hdiv := Polynomial.modByMonic_add_div (v * f.num) (Polynomial.X ^ 2 + 1 : k[X])
        linear_combination -hdiv
      have h1 : f.num - f.denom * rem = u * f.num * (Polynomial.X ^ 2 + 1) +
          f.denom * (v * f.num - rem) := by linear_combination -f.num * huv
      rw [h1]; exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hmod _)
    obtain ⟨q₀, hq₀⟩ := hdvd_rem
    have hmem_L : (⟨z, hz⟩ : (integralClosureLocal k (planeCubicCurve k) Q₀).toSubmodule) -
        rem.coeff 1 • ⟨e.symm RatFunc.X, hX_ic⟩ ∈ L := by
      change z - rem.coeff 1 • e.symm RatFunc.X ∈ localSubring k (planeCubicCurve k) Q₀
      rw [mem_localSubring_node_iff h2]
      refine ⟨rem.coeff 0, fun P hP ↦ ?_⟩
      have heval : e (z - rem.coeff 1 • e.symm RatFunc.X) - algebraMap k (RatFunc k) (rem.coeff 0) =
          f - algebraMap k[X] (RatFunc k) rem := by
        conv_rhs => rw [hrem_lin]
        rw [map_sub, map_smul, AlgEquiv.apply_symm_apply, map_add, map_mul,
          RatFunc.algebraMap_C, RatFunc.algebraMap_C, RatFunc.algebraMap_X,
          ← RatFunc.algebraMap_eq_C, Algebra.smul_def]
        ring
      rw [heval, show f - algebraMap k[X] (RatFunc k) rem =
          algebraMap k[X] (RatFunc k) ((Polynomial.X ^ 2 + 1) * q₀) /
            algebraMap k[X] (RatFunc k) f.denom by
          rw [← hq₀, map_sub, map_mul, sub_div, RatFunc.num_div_denom f,
            mul_div_cancel_left₀ _ (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f))]]
      by_cases hq₀0 : q₀ = 0; · exact Or.inl (by simp [hq₀0])
      · right
        have hP_inf : P ≠ Place.infty k := fun h ↦ by rw [h, ord_infty_X_sq_add_one] at hP; omega
        rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
        · exact (hP_inf rfl).elim
        have hq_ndvd_den : ¬ q ∣ f.denom := fun hq_den ↦ by
          have hq_X2 : q ∣ (Polynomial.X ^ 2 + 1 : k[X]) :=
            (ord_adicOfIrreducible_pos_iff_dvd hq poly_X_sq_add_one_ne_zero).mp
              (by rwa [algebraMap_X_sq_add_one])
          exact hq.not_isUnit (IsCoprime.isUnit_of_dvd' ⟨u, v, huv⟩ hq_X2 hq_den)
        have hfin_den : FiniteMultiplicity q f.denom :=
          .of_not_isUnit hq.not_isUnit (RatFunc.denom_ne_zero f)
        have hden_ord : (Place.adicOfIrreducible hq).ord
            (algebraMap k[X] (RatFunc k) f.denom) = 0 := by
          rw [Place.ord_adicOfIrreducible_algebraMap hq,
            (multiplicity_eq_zero hfin_den).mpr hq_ndvd_den]; rfl
        have hq0_nn : 0 ≤ (Place.adicOfIrreducible hq).ord (algebraMap k[X] (RatFunc k) q₀) := by
          rw [Place.ord_adicOfIrreducible_algebraMap hq]; exact Nat.cast_nonneg _
        rw [(Place.adicOfIrreducible hq).ord_div
            (RatFunc.algebraMap_ne_zero (mul_ne_zero poly_X_sq_add_one_ne_zero hq₀0))
            (RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero f)),
          hden_ord, sub_zero, map_mul,
          (Place.adicOfIrreducible hq).ord_mul
            (RatFunc.algebraMap_ne_zero poly_X_sq_add_one_ne_zero)
            (RatFunc.algebraMap_ne_zero hq₀0), algebraMap_X_sq_add_one]
        omega
    have hq_eq : Submodule.Quotient.mk (p := L) ⟨z, hz⟩ =
        rem.coeff 1 • Submodule.Quotient.mk (p := L) ⟨e.symm RatFunc.X, hX_ic⟩ := by
      rw [← sub_eq_zero, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub,
        Submodule.Quotient.mk_eq_zero]
      exact hmem_L
    rw [hq_eq]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hX_not_mem : (⟨e.symm RatFunc.X, hX_ic⟩ :
      (integralClosureLocal k (planeCubicCurve k) Q₀).toSubmodule) ∉ L := by
    intro hmem
    change e.symm RatFunc.X ∈ localSubring k (planeCubicCurve k) Q₀ at hmem
    obtain ⟨c, hc⟩ := (mem_localSubring_node_iff h2 _).mp hmem
    have hlin_ne0 : (Polynomial.X - Polynomial.C c : k[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero c
    have hdvd_lin : (Polynomial.X ^ 2 + 1 : k[X]) ∣ (Polynomial.X - Polynomial.C c) := by
      refine X_sq_add_one_dvd_of_forall_irred h2 fun q hq hqdvd ↦ ?_
      have hord_X2 : 0 < (Place.adicOfIrreducible hq).ord (RatFunc.X ^ 2 + 1) := by
        rw [← algebraMap_X_sq_add_one]
        exact (ord_adicOfIrreducible_pos_iff_dvd hq poly_X_sq_add_one_ne_zero).mpr hqdvd
      have hne_rf : (RatFunc.X - algebraMap k (RatFunc k) c : RatFunc k) ≠ 0 := by
        rw [show (RatFunc.X - algebraMap k (RatFunc k) c : RatFunc k) =
          algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C c) by
            simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]]
        exact RatFunc.algebraMap_ne_zero hlin_ne0
      have hcP := hc (Place.adicOfIrreducible hq) hord_X2
      rw [AlgEquiv.apply_symm_apply] at hcP
      have hpos := hcP.resolve_left hne_rf
      rw [show (RatFunc.X - algebraMap k (RatFunc k) c : RatFunc k) =
          algebraMap k[X] (RatFunc k) (Polynomial.X - Polynomial.C c) by
            simp [RatFunc.algebraMap_X, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]] at hpos
      exact (ord_adicOfIrreducible_pos_iff_dvd hq hlin_ne0).mp hpos
    have hle_deg := Polynomial.natDegree_le_of_dvd hdvd_lin hlin_ne0
    have hd1 : (Polynomial.X - Polynomial.C c : k[X]).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C c
    have hd2 := poly_X_sq_add_one_natDegree (k := k)
    omega
  have hne0 : Submodule.Quotient.mk (p := L) ⟨e.symm RatFunc.X, hX_ic⟩ ≠ 0 := fun h ↦
    hX_not_mem ((Submodule.Quotient.mk_eq_zero L).mp h)
  have hlin : LinearIndependent k
      (fun _ : Unit ↦ Submodule.Quotient.mk (p := L) ⟨e.symm RatFunc.X, hX_ic⟩) :=
    linearIndependent_unique_iff.mpr hne0
  have hspan' : Submodule.span k (Set.range (fun _ : Unit ↦
      Submodule.Quotient.mk (p := L) ⟨e.symm RatFunc.X, hX_ic⟩)) = ⊤ := by
    simpa [Set.range_const] using hspan_top
  rw [← finrank_top, ← hspan', finrank_span_eq_card hlin, Fintype.card_unit]

/-- `Sing(C_q) = {Q₀}` over any field `k` of characteristic `≠ 2`. -/
theorem planeCubic_singularLocus (h2 : (2 : k) ≠ 0) :
    singularLocus k (planeCubicCurve k) = {planeCubicNode k} := by
  ext Q
  simp only [mem_singularLocus_iff, Set.mem_singleton_iff]
  constructor
  · intro hpos; by_contra hne
    rw [planeCubic_singularityDegree_eq_zero_of_ne_node hne] at hpos; omega
  · rintro rfl; rw [planeCubic_singularityDegree_node h2]; omega

/-- The total singularity degree of `C_q` is `1`. -/
theorem planeCubic_totalSingularityDegree (h2 : (2 : k) ≠ 0) :
    totalSingularityDegree k (planeCubicCurve k) = 1 := by
  rw [totalSingularityDegree_eq_sum]
  have htoF : (finite_singularLocus (k := k) (X := planeCubicCurve k)).toFinset =
      {planeCubicNode k} := by ext Q; simp [planeCubic_singularLocus h2]
  rw [htoF, Finset.sum_singleton, planeCubic_singularityDegree_node h2]

/-- The arithmetic genus of `C_q` is `1`. -/
theorem planeCubic_arithmeticGenus (h2 : (2 : k) ≠ 0) :
    arithmeticGenus k (planeCubicCurve k) = 1 := by
  rw [arithmeticGenus_def, geometricGenus_planeCubicCurve, planeCubic_totalSingularityDegree h2]

/-- `Q₀` is a non-split singularity of `C_q` if and only if `-1` is not a square in `k`. -/
theorem planeCubic_isNonSplit_iff (h2 : (2 : k) ≠ 0) :
    IsNonSplitSingularity k (planeCubicCurve k) (planeCubicNode k) ↔ ¬ IsSquare (-1 : k) := by
  let Q₀ := planeCubicNode k
  let e := planeCubicFunctionFieldEquiv k
  have hbr_char : ∀ P : Place k (RatFunc k),
      Place.map e.symm P ∈ branches k (planeCubicCurve k) Q₀ ↔
        0 < P.ord (RatFunc.X ^ 2 + 1) := fun P ↦
    (branches_planeCubicPointOfPlace_iff Q₀ P).trans (planeCubicPointOfPlace_eq_node_iff P)
  rw [isNonSplitSingularity_iff]
  constructor
  · rintro ⟨_, _, _, hdeg2⟩ ⟨r, hr⟩
    have hfac := X_sq_add_one_eq_mul_of_sq hr
    have hirr : Irreducible (Polynomial.X - Polynomial.C r : k[X]) :=
      Polynomial.irreducible_X_sub_C r
    let P := Place.adicOfIrreducible hirr
    have hord : 0 < P.ord (RatFunc.X ^ 2 + 1) := by
      rw [← algebraMap_X_sq_add_one]
      exact (ord_adicOfIrreducible_pos_iff_dvd hirr poly_X_sq_add_one_ne_zero).mpr
        (hfac ▸ dvd_mul_right _ _)
    have hd2 := hdeg2 _ ((hbr_char P).mpr hord)
    have hd1 : (Place.map e.symm P).degree = 1 := by
      rw [Place.degree_map, Place.degree_adicOfIrreducible hirr, Polynomial.natDegree_X_sub_C]
    omega
  · intro hns
    have hirr : Irreducible (Polynomial.X ^ 2 + 1 : k[X]) := irreducible_X_sq_add_one_iff.mpr hns
    let P₀ := Place.adicOfIrreducible hirr
    have hP₀_pos : 0 < P₀.ord (RatFunc.X ^ 2 + 1) := by
      rw [← algebraMap_X_sq_add_one]
      exact (ord_adicOfIrreducible_pos_iff_dvd hirr poly_X_sq_add_one_ne_zero).mpr dvd_rfl
    have hP₀_br : Place.map e.symm P₀ ∈ branches k (planeCubicCurve k) Q₀ :=
      (hbr_char P₀).mpr hP₀_pos
    have huniq : ∀ P : Place k (RatFunc k), 0 < P.ord (RatFunc.X ^ 2 + 1) → P = P₀ := by
      intro P hpos
      have hinf : P ≠ Place.infty k := fun h ↦ by rw [h, ord_infty_X_sq_add_one] at hpos; omega
      rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with rfl | ⟨q, hq, rfl⟩
      · exact (hinf rfl).elim
      have hdvd : q ∣ (Polynomial.X ^ 2 + 1 : k[X]) :=
        (ord_adicOfIrreducible_pos_iff_dvd hq poly_X_sq_add_one_ne_zero).mp
          (by rwa [algebraMap_X_sq_add_one])
      exact (Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq hirr).mpr
        (associated_of_irreducible_dvd hq hirr hdvd)
    have hbr_eq : ∀ R ∈ branches k (planeCubicCurve k) Q₀, R = Place.map e.symm P₀ := by
      intro R hR
      let P := Place.map e R
      have hR_eq : R = Place.map e.symm P := by rw [Place.map_map]; simp
      rw [hR_eq, huniq P ((hbr_char P).mp (hR_eq ▸ hR))]
    refine ⟨planeCubicNode_isRationalPoint, planeCubic_singularityDegree_node h2, ?_, fun R hR ↦ ?_⟩
    · rw [isUnibranch_def]
      exact ⟨fun R₁ hR₁ R₂ hR₂ ↦ (hbr_eq R₁ hR₁).trans (hbr_eq R₂ hR₂).symm, ⟨_, hP₀_br⟩⟩
    · rw [hbr_eq R hR, Place.degree_map, Place.degree_adicOfIrreducible hirr,
        poly_X_sq_add_one_natDegree]

/-- Over a finite field `k` of odd cardinality, `(2 : k) ≠ 0`. -/
private theorem two_ne_zero_of_odd_card [Finite k] (hodd : Odd (Nat.card k)) : (2 : k) ≠ 0 := by
  intro h2
  have hchar : ringChar k = 2 := by
    have hdvd : ringChar k ∣ 2 := ringChar.dvd (by simpa using h2)
    have hne1 : ringChar k ≠ 1 := fun h1 ↦ by
      have h0 : ((1 : ℕ) : k) = 0 := (ringChar.spec k 1).mpr (h1 ▸ dvd_rfl)
      simp at h0
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
    · exact (hne1 h1).elim
    · exact h2'
  have : Fintype k := Fintype.ofFinite k
  have : CharP k 2 := hchar ▸ ringChar.charP k
  obtain ⟨n, _, hcard⟩ := FiniteField.card k 2
  rw [Nat.card_eq_fintype_card, hcard] at hodd
  have hev : Even (2 ^ (n : ℕ)) := even_iff_two_dvd.mpr (dvd_pow_self 2 (PNat.ne_zero n))
  exact (Nat.not_odd_iff_even.mpr hev) hodd

/-- Over a finite field `k`, the number of rational places of `k(t)` is `Nat.card k + 1`. -/
private theorem natCard_rationalPlaces_planeCubic [Finite k] :
    Nat.card {P : Place k (planeCubicCurve k).functionField | P.degree = 1} = Nat.card k + 1 := by
  let e := planeCubicFunctionFieldEquiv k
  have h1 : Nat.card {P : Place k (planeCubicCurve k).functionField | P.degree = 1} =
      Nat.card {P : Place k (RatFunc k) | P.degree = 1} :=
    Nat.card_congr
      { toFun := fun P ↦ ⟨Place.map e P.1, by
          change (Place.map e P.1).degree = 1; rw [Place.degree_map]; exact P.2⟩
        invFun := fun P ↦ ⟨Place.map e.symm P.1, by
          change (Place.map e.symm P.1).degree = 1; rw [Place.degree_map]; exact P.2⟩
        left_inv := fun P ↦ Subtype.ext (by dsimp only; rw [Place.map_map]; simp)
        right_inv := fun P ↦ Subtype.ext (by dsimp only; rw [Place.map_map]; simp) }
  rw [h1]
  have : Fintype k := Fintype.ofFinite k
  have h2 : Nat.card {P : Place k (RatFunc k) | P.degree = 1} = Nat.card (Option k) :=
    Nat.card_congr (Place.ratFuncDegreeOneEquiv k).symm
  rw [h2, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]

/-- **Example 2.5** (non-split case): over a finite field `k` of odd cardinality
`q` with `¬ IsSquare (-1)` (i.e. `q % 4 = 3`), `#C_q(k) = q + 2`. -/
theorem planeCubic_numberOfRationalPoints_of_not_isSquare [Finite k] (hodd : Odd (Nat.card k))
    (hns : ¬ IsSquare (-1 : k)) :
    (planeCubicCurve k ↘ Spec (.of k)).numberOfRationalPoints k = Nat.card k + 2 := by
  have h2 : (2 : k) ≠ 0 := two_ne_zero_of_odd_card hodd
  have hall : ∀ Q ∈ singularLocus k (planeCubicCurve k),
      IsNonSplitSingularity k (planeCubicCurve k) Q := fun Q hQ ↦ by
    rw [planeCubic_singularLocus h2, Set.mem_singleton_iff] at hQ
    exact hQ ▸ (planeCubic_isNonSplit_iff h2).mpr hns
  rw [numberOfRationalPoints_of_forall_isNonSplit hall, natCard_rationalPlaces_planeCubic,
    planeCubic_singularLocus h2, Set.ncard_singleton]

/-- **Example 2.5** (split case): over a finite field `k` of odd cardinality
`q` with `IsSquare (-1)` (i.e. `q % 4 = 1`), `#C_q(k) = q`. -/
theorem planeCubic_numberOfRationalPoints_of_isSquare [Finite k] (hodd : Odd (Nat.card k))
    (hsq : IsSquare (-1 : k)) :
    (planeCubicCurve k ↘ Spec (.of k)).numberOfRationalPoints k = Nat.card k := by
  classical
  have h2 : (2 : k) ≠ 0 := two_ne_zero_of_odd_card hodd
  obtain ⟨r, hr⟩ := hsq
  have hne_r : r ≠ -r := fun heq ↦ by
    have hr0 : r = 0 :=
      (mul_eq_zero.mp (show (2 : k) * r = 0 by linear_combination heq)).resolve_left h2
    rw [hr0, mul_zero] at hr; exact neg_ne_zero.mpr one_ne_zero hr
  have hfac := X_sq_add_one_eq_mul_of_sq hr
  have hirr2 : Irreducible (Polynomial.X + Polynomial.C r : k[X]) := by
    simpa [sub_neg_eq_add] using Polynomial.irreducible_X_sub_C (-r)
  let e := planeCubicFunctionFieldEquiv k
  let P₁ := Place.adicOfIrreducible (Polynomial.irreducible_X_sub_C r)
  let P₂ := Place.adicOfIrreducible hirr2
  have hP₁_ne_P₂ : P₁ ≠ P₂ := fun hEq ↦ by
    obtain ⟨u, hu⟩ := (Place.adicOfIrreducible_eq_adicOfIrreducible_iff _ _).mp hEq
    have h0 := congrArg (fun p : k[X] ↦ p.eval r) hu
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
      sub_self, zero_mul, Polynomial.eval_add] at h0
    exact hne_r (by linear_combination -h0)
  have hrat_set : {P : Place k (planeCubicCurve k).functionField |
      P ∈ branches k (planeCubicCurve k) (planeCubicNode k) ∧ P.degree = 1} =
      {Place.map e.symm P₁, Place.map e.symm P₂} := by
    have hbr_char : ∀ P : Place k (RatFunc k),
        Place.map e.symm P ∈ branches k (planeCubicCurve k) (planeCubicNode k) ↔
          0 < P.ord (RatFunc.X ^ 2 + 1) := fun P ↦
      (branches_planeCubicPointOfPlace_iff (planeCubicNode k) P).trans
        (planeCubicPointOfPlace_eq_node_iff P)
    ext R; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hR_br, _⟩
      let P := Place.map e R
      have hR_eq : R = Place.map e.symm P := by rw [Place.map_map]; simp
      have hpos : 0 < P.ord (RatFunc.X ^ 2 + 1) := (hbr_char P).mp (hR_eq ▸ hR_br)
      have hinf : P ≠ Place.infty k := fun h ↦ by rw [h, ord_infty_X_sq_add_one] at hpos; omega
      rcases Place.eq_infty_or_exists_eq_adicOfIrreducible P with hPinf | ⟨q, hq, hPq⟩
      · exact (hinf hPinf).elim
      rw [hPq] at hpos
      have hdvd : q ∣ (Polynomial.X ^ 2 + 1 : k[X]) :=
        (ord_adicOfIrreducible_pos_iff_dvd hq poly_X_sq_add_one_ne_zero).mp
          (by rwa [algebraMap_X_sq_add_one])
      rw [hfac] at hdvd
      rcases hq.prime.dvd_or_dvd hdvd with hd1 | hd2
      · left; rw [hR_eq, hPq]
        congr 1; exact (Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq _).mpr
          (associated_of_irreducible_dvd hq (Polynomial.irreducible_X_sub_C r) hd1)
      · right; rw [hR_eq, hPq]
        congr 1; exact (Place.adicOfIrreducible_eq_adicOfIrreducible_iff hq _).mpr
          (associated_of_irreducible_dvd hq hirr2 hd2)
    · rintro (rfl | rfl)
      · refine ⟨(hbr_char P₁).mpr ?_, by
          rw [Place.degree_map, Place.degree_adicOfIrreducible, Polynomial.natDegree_X_sub_C]⟩
        rw [← algebraMap_X_sq_add_one]
        exact (ord_adicOfIrreducible_pos_iff_dvd _ poly_X_sq_add_one_ne_zero).mpr
          (hfac ▸ dvd_mul_right _ _)
      · refine ⟨(hbr_char P₂).mpr ?_, by
          rw [Place.degree_map, Place.degree_adicOfIrreducible]; simp⟩
        rw [← algebraMap_X_sq_add_one]
        exact (ord_adicOfIrreducible_pos_iff_dvd _ poly_X_sq_add_one_ne_zero).mpr
          (hfac ▸ dvd_mul_left _ _)
  have haQ0 : rationalBranchCount k (planeCubicCurve k) (planeCubicNode k) = 2 := by
    rw [rationalBranchCount_def, hrat_set]
    have hne' : Place.map e.symm P₁ ≠ Place.map e.symm P₂ := fun h ↦ hP₁_ne_P₂ (by
      have h1 := congrArg (Place.map e) h
      rw [Place.map_map, Place.map_map] at h1; simpa using h1)
    rw [Nat.card_coe_set_eq, Set.ncard_pair hne']
  have heq :=
    numberOfRationalPoints_eq_normalization_add_finset_sum (k := k) (X := planeCubicCurve k)
  have hfilt : (finite_singularLocus (k := k) (X := planeCubicCurve k)).toFinset.filter
      (IsRationalPoint k (planeCubicCurve k)) = {planeCubicNode k} := by
    ext Q; simp only [Finset.mem_filter, Set.Finite.mem_toFinset, planeCubic_singularLocus h2,
      Set.mem_singleton_iff, Finset.mem_singleton]
    exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h ▸ planeCubicNode_isRationalPoint⟩⟩
  rw [hfilt, Finset.sum_singleton, haQ0, natCard_rationalPlaces_planeCubic] at heq
  omega

/-- Over a finite field `k` of odd cardinality `q`, `-1` is a non-square in `k` iff `q % 4 = 3`. -/
theorem not_isSquare_neg_one_iff_mod_four [Finite k] (hodd : Odd (Nat.card k)) :
    ¬ IsSquare (-1 : k) ↔ Nat.card k % 4 = 3 := by
  have : Fintype k := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card] at hodd ⊢
  rw [FiniteField.isSquare_neg_one_iff]
  have hne2 : Fintype.card k % 4 ≠ 0 ∧ Fintype.card k % 4 ≠ 2 := by
    rcases hodd with ⟨m, hm⟩; omega
  omega

/-- **Example 2.5**: over a finite field `k` of odd cardinality `q`, the node
`Q₀` of `C_q` is non-split if and only if `q % 4 = 3`. -/
theorem planeCubic_isNonSplit_iff_mod_four [Finite k] (hodd : Odd (Nat.card k)) :
    IsNonSplitSingularity k (planeCubicCurve k) (planeCubicNode k) ↔ Nat.card k % 4 = 3 :=
  (planeCubic_isNonSplit_iff (two_ne_zero_of_odd_card hodd)).trans
    (not_isSquare_neg_one_iff_mod_four hodd)

/-- **Example 2.5**: over a finite field `k` of odd cardinality `q`, the nodal
plane cubic `C_q : (x² + y²) z + x y² = 0 ⊂ ℙ²` is maximal if and only if `q % 4 = 3`. -/
theorem planeCubic_isMaximal_iff [Finite k] (hodd : Odd (Nat.card k)) :
    IsMaximalCurve k (planeCubicCurve k) ↔ Nat.card k % 4 = 3 := by
  have h2 : (2 : k) ≠ 0 := two_ne_zero_of_odd_card hodd
  rw [isMaximalCurve_iff, geometricGenus_planeCubicCurve, planeCubic_arithmeticGenus h2,
    zero_mul, add_zero, Nat.sub_zero, ← not_isSquare_neg_one_iff_mod_four hodd]
  by_cases hns : ¬ IsSquare (-1 : k)
  · rw [planeCubic_numberOfRationalPoints_of_not_isSquare hodd hns]
    exact ⟨fun _ ↦ hns, fun _ ↦ by omega⟩
  · rw [planeCubic_numberOfRationalPoints_of_isSquare hodd (not_not.mp hns)]
    exact ⟨fun h ↦ by omega, fun h ↦ absurd h hns⟩

end PlaneCubicGeometry

end Papers.arxiv_2609_22557
