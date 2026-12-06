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
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2609_22557.HyperellipticSetup

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.Adjoin.PowerBasis
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.RationalPoint
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.Kummer.Extension

/-!
# Concrete Finite-Field Hyperelliptic Models, Rational Point Counts, and Interpolation Data

Concrete function-field constructor `HyperellipticFF`, general rational-place bijection and point
count formula `natCard_rationalPlaces_oddModel`, and explicit finite-field models, point counts,
interpolation polynomials, and non-existence results for the curves of Sections 3.5 and 4.4 of
Hilario, Salomão, and Martins (arXiv:2609.22557v3), together with a genus-four curve over `𝔽_3`,
all proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2609_22557

open Polynomial TauCeti
open scoped IntermediateField

universe u

/-! ### Section 1: Concrete Hyperelliptic Function Field Constructor and Rational Place Count -/

/-- Defining polynomial `Y² - f(x) ∈ (RatFunc k)[Y]` of an affine model `y² = f(x)`. -/
noncomputable def hyperellipticPoly {k : Type*} [Field k] (f : k[X]) : (RatFunc k)[X] :=
  X ^ 2 - C (algebraMap k[X] (RatFunc k) f)
theorem hyperellipticPoly_def {k : Type*} [Field k] (f : k[X]) :
    hyperellipticPoly f = X ^ 2 - C (algebraMap k[X] (RatFunc k) f) := by rfl
/-- For any polynomial `f ∈ k[X]` of odd degree, `Y² - f(x)` is irreducible over `RatFunc k`. -/
theorem irreducible_hyperellipticPoly {k : Type*} [Field k] {f : k[X]}
    (hodd : Odd f.natDegree) : Irreducible (hyperellipticPoly f) := by
  rw [hyperellipticPoly_def]
  refine (Place.infty k).valuation.X_pow_sub_C_irreducible_of_gcd_ord_eq_one two_ne_zero ?_
  rw [Place.ord_valuation, Place.ord_infty, RatFunc.intDegree_polynomial, Int.gcd_neg,
    Int.gcd_natCast_natCast]; exact hodd.coprime_two_left.gcd_eq_one
instance instFactIrreducibleHyperellipticPoly {k : Type*} [Field k] (f : k[X])
    [h : Fact (Odd f.natDegree)] : Fact (Irreducible (hyperellipticPoly f)) :=
  ⟨irreducible_hyperellipticPoly h.out⟩
/-- Concrete function field `F = k(x)[y] / (y² - f(x))` of an odd-degree hyperelliptic curve. -/
noncomputable abbrev HyperellipticFF {k : Type u} [Field k] (f : k[X]) : Type u :=
  AdjoinRoot (hyperellipticPoly f)
/-- The canonical coordinate `y = √f(x)` in `HyperellipticFF f`. -/
noncomputable def hyperellipticY {k : Type u} [Field k] (f : k[X]) : HyperellipticFF f :=
  AdjoinRoot.root (hyperellipticPoly f)
theorem hyperellipticY_def {k : Type u} [Field k] (f : k[X]) :
    hyperellipticY f = AdjoinRoot.root (hyperellipticPoly f) := by rfl
@[simp] theorem hyperellipticY_sq {k : Type u} [Field k] (f : k[X]) :
    hyperellipticY f ^ 2 =
      algebraMap (RatFunc k) (HyperellipticFF f) (algebraMap k[X] (RatFunc k) f) := by
  rw [hyperellipticY_def]; have h := AdjoinRoot.eval₂_root (hyperellipticPoly f)
  rw [hyperellipticPoly_def, eval₂_sub, eval₂_X_pow, eval₂_C, ← AdjoinRoot.algebraMap_eq,
    ← hyperellipticPoly_def] at h; exact sub_eq_zero.mp h
theorem adjoin_hyperellipticY {k : Type u} [Field k] (f : k[X])
    [Fact (Irreducible (hyperellipticPoly f))] : (RatFunc k)⟮hyperellipticY f⟯ = ⊤ :=
  hyperellipticY_def f ▸ IntermediateField.adjoin_root_eq_top (hyperellipticPoly f)
instance instFiniteDimensionalHyperellipticFF {k : Type u} [Field k] (f : k[X])
    [h : Fact (Odd f.natDegree)] : FiniteDimensional (RatFunc k) (HyperellipticFF f) :=
  finiteDimensional_of_oddModel h.out (adjoin_hyperellipticY f) (hyperellipticY_sq f)
theorem finrank_ratFunc_hyperellipticFF {k : Type u} [Field k] (f : k[X])
    [h : Fact (Odd f.natDegree)] : Module.finrank (RatFunc k) (HyperellipticFF f) = 2 :=
  finrank_ratFunc_eq_two_of_oddModel h.out (adjoin_hyperellipticY f) (hyperellipticY_sq f)
theorem isFunctionField_hyperellipticFF {k : Type u} [Field k] (f : k[X])
    [h : Fact (Odd f.natDegree)] : IsFunctionField k (HyperellipticFF f) :=
  isFunctionField_of_oddModel h.out (adjoin_hyperellipticY f) (hyperellipticY_sq f)
theorem isIntegrallyClosedIn_hyperellipticFF {k : Type u} [Field k] (f : k[X])
    [h : Fact (Odd f.natDegree)] : IsIntegrallyClosedIn k (HyperellipticFF f) :=
  isIntegrallyClosedIn_of_oddModel h.out (adjoin_hyperellipticY f) (hyperellipticY_sq f)
theorem genus_hyperellipticFF {k : Type u} [Field k] {g : ℕ} {f : k[X]}
    (h2 : (2 : k) ≠ 0) (hf : Squarefree f) (hdeg : f.natDegree = 2 * g + 1)
    [Fact (Odd f.natDegree)] : genus k (HyperellipticFF f) = g :=
  genus_eq_of_oddModel hdeg (adjoin_hyperellipticY f) (hyperellipticY_sq f) h2 hf

section RationalPlaces
variable {k F : Type*} [Field k] [Field F] [Algebra (RatFunc k) F] [Algebra k F]
  [IsScalarTower k (RatFunc k) F]

private theorem coordX_sub_algebraMap_eq (a : k) : coordX k F - algebraMap k F a =
    algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) (X - C a)) := by
  rw [← polyToF_eq_algebraMap, map_sub, polyToF_X, polyToF_C]
private theorem ne_placeInfty_of_restrict_adic {f : k[X]} (hodd : Odd f.natDegree) {y : F}
    (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    [FiniteDimensional (RatFunc k) F] {P : Place k F}
    {a : k} (hP : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C a)) :
    P ≠ placeInfty hodd hgen hy := fun hEq ↦ by
  rw [hEq, restrict_placeInfty hodd hgen hy] at hP
  exact Place.adicOfIrreducible_ne_infty _ hP.symm

/-- Every affine solution `(a, b) ∈ k × k` of `b² = f(a)` on a squarefree odd-degree model
away from characteristic `2` determines a unique place `P` over `x = a` with `0 < v_P(y - b)`,
and this place has degree `1`. -/
theorem existsUnique_place_over_X_sub_C (h2 : (2 : k) ≠ 0) {f : k[X]} (hf : Squarefree f)
    (hodd : Odd f.natDegree) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    {a b : k} (hab : b ^ 2 = f.eval a) :
    have : FiniteDimensional (RatFunc k) F := finiteDimensional_of_oddModel hodd hgen hy
    (∃! P : Place k F,
      P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C a) ∧
        0 < P.ord (y - algebraMap k F b)) ∧
    ∀ P : Place k F, P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C a) →
      0 < P.ord (y - algebraMap k F b) → P.degree = 1 := by
  classical
  have : FiniteDimensional (RatFunc k) F := finiteDimensional_of_oddModel hodd hgen hy
  have hpos (R : Place k F) :
      1 ≤ Place.ramificationIdx (RatFunc k) R * Place.relativeDegree k (RatFunc k) R :=
    Nat.mul_pos (Place.ramificationIdx_pos _ R) (Place.one_le_relativeDegree _ _ R)
  set q₀ := Place.adicOfIrreducible (irreducible_X_sub_C a)
  by_cases hb : b = 0
  · subst hb; have hdvd : X - C a ∣ f := dvd_iff_isRoot.mpr (by simpa using hab.symm)
    obtain ⟨P₀, hP₀⟩ := Place.restrict_surjective_of_finiteDimensional (IsFunctionField.ratFunc k)
      (isFunctionField_of_oddModel hodd hgen hy) q₀
    replace hP₀ : P₀.restrict k (RatFunc k) = q₀ := hP₀
    have hfibre (Q : Place k F) (hQ : Q.restrict k (RatFunc k) = q₀) :
        Place.ramificationIdx (RatFunc k) Q = 2 ∧
          Place.relativeDegree k (RatFunc k) Q = 1 ∧ Q.ord y = 1 := by
      have hsq := congrArg Q.ord hy
      rw [Place.ord_pow, Place.ord_algebraMap_restrict k (RatFunc k), hQ,
        Place.ord_adicOfIrreducible_algebraMap_of_squarefree (irreducible_X_sub_C a) hf,
        ite_eq_left_iff.mpr (fun h ↦ absurd hdvd h), mul_one] at hsq
      have hsum := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank k (RatFunc k) q₀ {Q}
        (fun R hR ↦ (Finset.mem_singleton.mp hR) ▸ hQ)
      rw [Finset.sum_singleton, finrank_ratFunc_eq_two_of_oddModel hodd hgen hy] at hsum
      have he1 : 1 ≤ Place.ramificationIdx (RatFunc k) Q := Place.ramificationIdx_pos _ Q
      have hf1 : 1 ≤ Place.relativeDegree k (RatFunc k) Q := Place.one_le_relativeDegree _ _ Q
      have he_le : Place.ramificationIdx (RatFunc k) Q ≤ 2 := by nlinarith
      push_cast at hsq; have he2 : Place.ramificationIdx (RatFunc k) Q = 2 := by omega
      exact ⟨he2, by nlinarith, by omega⟩
    have hdeg_of (Q : Place k F) (hQ : Q.restrict k (RatFunc k) = q₀) : Q.degree = 1 := by
      rw [Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k), hQ,
        Place.degree_adicOfIrreducible_X_sub_C, (hfibre Q hQ).2.1, mul_one]
    refine ⟨⟨P₀, ⟨hP₀, by simp [(hfibre P₀ hP₀).2.2]⟩, fun Q ⟨hQ, _⟩ ↦ ?_⟩,
      fun Q hQ _ ↦ hdeg_of Q hQ⟩
    by_contra hne
    have hsum2 := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank k (RatFunc k) q₀
      {Q, P₀} fun R hR ↦ by
        rcases Finset.mem_insert.mp hR with rfl | hR' <;>
          [exact hQ; exact (Finset.mem_singleton.mp hR') ▸ hP₀]
    rw [Finset.sum_pair hne, (hfibre Q hQ).1, (hfibre P₀ hP₀).1, (hfibre Q hQ).2.1,
      (hfibre P₀ hP₀).2.1, finrank_ratFunc_eq_two_of_oddModel hodd hgen hy] at hsum2; omega
  · obtain ⟨P, hP, hPdeg, -, -, hPord⟩ :=
      Place.exists_ord_sub_pos_of_sq_eq h2 hf hodd.pos hgen hy hb hab
    set P' := conjugatePlace hodd hgen hy P
    have hy_mem := y_mem_integers_of_ne_placeInfty hodd hgen hy
      (ne_placeInfty_of_restrict_adic hodd hgen hy hP)
    have hsum_nn : 0 ≤ P.ord (y + algebraMap k F b) :=
      P.mem_integers_iff_ord_nonneg.mp (add_mem hy_mem (P.algebraMap_mem_integers b))
    have hdiff : (y + algebraMap k F b) + -(y - algebraMap k F b) = algebraMap k F (2 * b) := by
      rw [map_mul, map_ofNat]; ring
    have hmin := P.min_ord_le_ord_add (hdiff ▸ (_root_.map_ne_zero _).mpr (mul_ne_zero h2 hb))
    rw [Place.ord_neg, hdiff, P.ord_algebraMap] at hmin
    have hP'_ord : P'.ord (y - algebraMap k F b) = 0 := by
      rw [ord_conjugatePlace, map_sub, hyperellipticInvolution_y,
        IsScalarTower.algebraMap_apply k (RatFunc k) F,
        hyperellipticInvolution_algebraMap_ratFunc,
        ← IsScalarTower.algebraMap_apply k (RatFunc k) F,
        show -y - algebraMap k F b = -(y + algebraMap k F b) by ring, Place.ord_neg]; omega
    have hne : P ≠ P' := fun hEq ↦ by rw [← hEq] at hP'_ord; omega
    have hP'r : P'.restrict k (RatFunc k) = q₀ := by rw [restrict_conjugatePlace, hP]
    have huniq (Q : Place k F) (hQ : Q.restrict k (RatFunc k) = q₀)
        (hQord : 0 < Q.ord (y - algebraMap k F b)) : Q = P := by
      by_contra hQP; have hQP' : Q ≠ P' := fun hEq ↦ by rw [hEq, hP'_ord] at hQord; omega
      have hsum3 := Place.sum_ramificationIdx_mul_relativeDegree_le_finrank k (RatFunc k) q₀
        {Q, P, P'} fun R hR ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hR
          rcases hR with rfl | rfl | rfl <;> assumption
      rw [Finset.sum_insert (by simp [hQP, hQP']), Finset.sum_pair hne,
        finrank_ratFunc_eq_two_of_oddModel hodd hgen hy] at hsum3
      have := hpos Q; have := hpos P; have := hpos P'; omega
    exact ⟨⟨P, ⟨hP, hPord⟩, fun Q ⟨hQ, hQord⟩ ↦ huniq Q hQ hQord⟩,
      fun Q hQ hQord ↦ (huniq Q hQ hQord) ▸ hPdeg⟩

omit [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F] in
private theorem residue_symm_eq_iff_ord_pos {P : Place k F} (hP : P.degree = 1) {z : F}
    (hz : z ∈ P.integers) {c : k} (hzne : z - algebraMap k F c ≠ 0) :
    (P.residueFieldEquivOfDegreeEqOne hP).symm (IsLocalRing.residue P.integers ⟨z, hz⟩) = c ↔
      0 < P.ord (z - algebraMap k F c) := by
  set e := (P.residueFieldEquivOfDegreeEqOne hP).symm
  have hcoe : ((⟨z, hz⟩ - algebraMap k P.integers c : P.integers) : F) =
      z - algebraMap k F c := by rw [AddSubgroupClass.coe_sub, Place.coe_algebraMap_constants]
  rw [← hcoe, ← P.residue_eq_zero_iff_ord_pos (hcoe ▸ hzne), map_sub,
    ← Place.algebraMap_residueField, sub_eq_zero, ← e.symm.commutes c,
    Algebra.algebraMap_self, RingHom.id_apply]
  exact ⟨fun h ↦ by rw [← h, AlgEquiv.symm_apply_apply],
    fun h ↦ by rw [h, AlgEquiv.apply_symm_apply]⟩
private noncomputable def affineCoordsOfDegreeOnePlace {f : k[X]} {y : F}
    (hodd : Odd f.natDegree) (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    {P : Place k F} (hP : P.degree = 1) (hne : P ≠ placeInfty hodd hgen hy) :
    {p : k × k // p.2 ^ 2 = f.eval p.1} := by
  let e := (P.residueFieldEquivOfDegreeEqOne hP).symm
  let x_int : P.integers := ⟨coordX k F, coordX_mem_integers_of_ne_placeInfty hodd hgen hy hne⟩
  let y_int : P.integers := ⟨y, y_mem_integers_of_ne_placeInfty hodd hgen hy hne⟩
  refine ⟨(e (IsLocalRing.residue P.integers x_int),
    e (IsLocalRing.residue P.integers y_int)), ?_⟩
  have hsq_int : y_int ^ 2 = aeval x_int f := Subtype.ext (by
    change y ^ 2 = ((aeval x_int f : P.integers) : F)
    rw [Place.coe_aeval_integers, ← polyToF_apply, polyToF_eq_algebraMap, hy])
  rw [← map_pow, ← map_pow, hsq_int, Place.residue_aeval]
  exact (aeval_algHom_apply e.toAlgHom _ f).symm
private theorem affineCoordsOfDegreeOnePlace_spec {f : k[X]} {y : F}
    (hodd : Odd f.natDegree) (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f))
    {P : Place k F} (hP : P.degree = 1) (hne : P ≠ placeInfty hodd hgen hy) :
    have : FiniteDimensional (RatFunc k) F := finiteDimensional_of_oddModel hodd hgen hy
    let p := affineCoordsOfDegreeOnePlace hodd hgen hy hP hne
    P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C p.1.1) ∧
      0 < P.ord (y - algebraMap k F p.1.2) := by
  have : FiniteDimensional (RatFunc k) F := finiteDimensional_of_oddModel hodd hgen hy
  have hx_mem := coordX_mem_integers_of_ne_placeInfty hodd hgen hy hne
  have hy_mem := y_mem_integers_of_ne_placeInfty hodd hgen hy hne
  set p := affineCoordsOfDegreeOnePlace hodd hgen hy hP hne
  have hx_ord : 0 < P.ord (coordX k F - algebraMap k F p.1.1) :=
    (residue_symm_eq_iff_ord_pos hP hx_mem (by
      rw [coordX_sub_algebraMap_eq, ← polyToF_eq_algebraMap]
      exact polyToF_ne_zero (X_sub_C_ne_zero _))).mp rfl
  have hQdeg : (P.restrict k (RatFunc k)).degree = 1 :=
    le_antisymm ((P.degree_restrict_le k (RatFunc k)).trans_eq hP)
      ((P.restrict k (RatFunc k)).one_le_degree_of_isFunctionField (IsFunctionField.ratFunc k))
  refine ⟨?_, (residue_symm_eq_iff_ord_pos hP hy_mem fun h0 ↦ ?_).mp rfl⟩
  · rcases Place.eq_infty_or_exists_eq_adicOfIrreducible_X_sub_C hQdeg with hinf | ⟨a', ha'⟩
    · exact absurd (eq_placeInfty_of_restrict_eq_infty hodd hgen hy P hinf) hne
    · rw [coordX_sub_algebraMap_eq,
        Place.ord_algebraMap_eq_of_restrict_eq (irreducible_X_sub_C a') ha'] at hx_ord
      have hdvd : X - C a' ∣ X - C p.1.1 := by
        by_contra hnd; simp [multiplicity_eq_zero_of_not_dvd hnd] at hx_ord
      have hroot := dvd_iff_isRoot.mp hdvd
      rw [IsRoot.def, eval_sub, eval_X, eval_C, sub_eq_zero] at hroot; rw [ha', hroot]
  · have hinf_ord := congrArg (placeInfty hodd hgen hy).ord (sub_eq_zero.mp h0)
    rw [Place.ord_algebraMap] at hinf_ord; have hsq := congrArg (placeInfty hodd hgen hy).ord hy
    rw [Place.ord_pow, hinf_ord, mul_zero, ← polyToF_eq_algebraMap,
      ord_placeInfty_polyToF hodd hgen hy] at hsq; have := hodd.pos; omega

/-- Bijection between degree-`1` places of an odd-degree squarefree hyperelliptic model
`y² = f(x)` (away from characteristic `2`) and `Option {p : k × k // p.2 ^ 2 = f.eval p.1}`,
sending `P_∞` to `none` and each affine rational place `P` to `(x(P), y(P))`. -/
noncomputable def degreeOnePlaceEquivOptionAffinePoint (h2 : (2 : k) ≠ 0) {f : k[X]}
    (hf : Squarefree f) (hodd : Odd f.natDegree) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    {P : Place k F // P.degree = 1} ≃ Option {p : k × k // p.2 ^ 2 = f.eval p.1} := by
  classical
  have : FiniteDimensional (RatFunc k) F := finiteDimensional_of_oddModel hodd hgen hy
  refine
    { toFun := fun ⟨P, hP⟩ ↦ if hne : P = placeInfty hodd hgen hy then none
        else some (affineCoordsOfDegreeOnePlace hodd hgen hy hP hne)
      invFun := fun
        | none => ⟨placeInfty hodd hgen hy, degree_placeInfty hodd hgen hy⟩
        | some p => let ex := existsUnique_place_over_X_sub_C h2 hf hodd hgen hy p.2
          ⟨ex.1.choose, ex.2 ex.1.choose ex.1.choose_spec.1.1 ex.1.choose_spec.1.2⟩
      left_inv := fun ⟨P, hP⟩ ↦ by
        by_cases hne : P = placeInfty hodd hgen hy
        · subst hne; simp
        · simp only [hne, ↓reduceDIte]; apply Subtype.ext
          let p := affineCoordsOfDegreeOnePlace hodd hgen hy hP hne
          exact ((existsUnique_place_over_X_sub_C h2 hf hodd hgen hy p.2).1.choose_spec.2 P
            (affineCoordsOfDegreeOnePlace_spec hodd hgen hy hP hne)).symm
      right_inv := fun
        | none => by simp
        | some p => by
          dsimp only; set a := p.1.1; set b := p.1.2
          set ex := existsUnique_place_over_X_sub_C h2 hf hodd hgen hy p.2; set P := ex.1.choose
          have hPr : P.restrict k (RatFunc k) =
              Place.adicOfIrreducible (irreducible_X_sub_C a) := ex.1.choose_spec.1.1
          have hPy : 0 < P.ord (y - algebraMap k F b) := ex.1.choose_spec.1.2
          have hPdeg : P.degree = 1 := ex.2 P hPr hPy
          have hne := ne_placeInfty_of_restrict_adic hodd hgen hy hPr
          rw [dite_eq_right_of_eq_false (eq_false hne)]
          have hcoord {z : F} (hz : z ∈ P.integers) {c : k}
              (hord : 0 < P.ord (z - algebraMap k F c)) :=
            (residue_symm_eq_iff_ord_pos hPdeg hz fun h0 ↦
              lt_irrefl (0 : ℤ) (by rwa [h0, Place.ord_zero] at hord)).mpr hord
          congr 1; apply Subtype.ext; apply Prod.ext
          · refine hcoord (coordX_mem_integers_of_ne_placeInfty hodd hgen hy hne) ?_
            rw [coordX_sub_algebraMap_eq]
            exact Place.ord_algebraMap_pos_of_restrict_eq (irreducible_X_sub_C a) hPr
              (X_sub_C_ne_zero a) dvd_rfl
          · exact hcoord (y_mem_integers_of_ne_placeInfty hodd hgen hy hne) hPy }

/-- Rational place count formula for an odd-degree squarefree hyperelliptic model `y² = f(x)` over
a finite field `k` of odd characteristic:
`N₁(F / k) = 1 + #{(x₀, y₀) ∈ k × k | y₀² = f(x₀)}`. -/
theorem natCard_rationalPlaces_oddModel [Finite k] (h2 : (2 : k) ≠ 0) {f : k[X]}
    (hf : Squarefree f) (hodd : Odd f.natDegree) {y : F} (hgen : (RatFunc k)⟮y⟯ = ⊤)
    (hy : y ^ 2 = algebraMap (RatFunc k) F (algebraMap k[X] (RatFunc k) f)) :
    Nat.card {P : Place k F | P.degree = 1} =
      1 + Nat.card {p : k × k | p.2 ^ 2 = f.eval p.1} := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  change Nat.card {P : Place k F // P.degree = 1} =
    1 + Nat.card {p : k × k // p.2 ^ 2 = f.eval p.1}
  rw [Nat.card_congr (degreeOnePlaceEquivOptionAffinePoint h2 hf hodd hgen hy),
    Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card, add_comm]
end RationalPlaces

/-! ### Section 2: Finite-Field Extensions, Quadratic Irreducibility, and Point-Count Helpers -/
section FiniteFieldHelpers
private noncomputable def sqCountWeight {k : Type*} [Field k] (c : k) : ℕ :=
  have := Classical.decEq k; have := Classical.decPred (@IsSquare k _)
  if c = 0 then 1 else if IsSquare c then 2 else 0
private theorem sqCountWeight_zero {k : Type*} [Field k] : sqCountWeight (0 : k) = 1 := by
  simp [sqCountWeight]
private theorem sqCountWeight_of_sq {k : Type*} [Field k] {c r : k} (hr : r ≠ 0)
    (hc : c = r ^ 2) : sqCountWeight c = 2 := by
  classical
  simp [sqCountWeight, hc ▸ pow_ne_zero 2 hr, show IsSquare c from ⟨r, by rw [← sq, hc]⟩]
private theorem not_isSquare_of_pow_eq_neg_one {K : Type*} [Field K] [Finite K]
    (h2 : (2 : K) ≠ 0) {m : ℕ} (hm : 2 * m + 1 = Nat.card K) {c : K} (hc : c ^ m = -1) :
    ¬ IsSquare c := by
  let _ : Fintype K := Fintype.ofFinite K; rw [Nat.card_eq_fintype_card] at hm; rintro ⟨r, rfl⟩
  have hm0 : m ≠ 0 := fun h0 ↦ by have := Fintype.one_lt_card (α := K); omega
  have hr0 : r ≠ 0 := fun h0 ↦
    one_ne_zero (neg_eq_zero.mp (by rw [h0, zero_mul, zero_pow hm0] at hc; exact hc.symm))
  have hpow : r ^ Fintype.card K = -r := by
    rw [← hm, pow_add, pow_one, pow_mul, sq, hc, neg_one_mul]
  rw [FiniteField.pow_card] at hpow; exact mul_ne_zero h2 hr0 (by linear_combination hpow)
private theorem sqCountWeight_of_pow_eq_neg_one {k : Type*} [Field k] [Finite k]
    (h2 : (2 : k) ≠ 0) {m : ℕ} (hm : 2 * m + 1 = Nat.card k) {c : k} (hc : c ^ m = -1) :
    sqCountWeight c = 0 := by
  classical
  have hnsq := not_isSquare_of_pow_eq_neg_one h2 hm hc
  simp [sqCountWeight, show c ≠ 0 from fun h0 ↦ hnsq ⟨0, by simp [h0]⟩, hnsq]
private theorem natCard_sq_eq {k : Type*} [Field k] [Finite k] (h2 : (2 : k) ≠ 0) (c : k) :
    Nat.card {y : k // y ^ 2 = c} = sqCountWeight c := by
  classical
  let _ : Fintype k := Fintype.ofFinite k
  rw [Nat.card_eq_fintype_card]; dsimp [sqCountWeight]; split_ifs with hc hs
  · subst hc; exact Fintype.card_eq_one_iff.mpr
      ⟨⟨0, by simp⟩, fun ⟨y, hy⟩ ↦ Subtype.ext (sq_eq_zero_iff.mp hy)⟩
  · rcases hs with ⟨r, rfl⟩; have hr0 : r ≠ 0 := fun h0 ↦ hc (by simp [h0])
    have hset : (Finset.univ.filter fun y : k ↦ y ^ 2 = r * r) = {r, -r} := by
      ext y; simp [← sq, sq_eq_sq_iff_eq_or_eq_neg]
    rw [Fintype.card_subtype, hset,
      Finset.card_pair fun h ↦ mul_ne_zero h2 hr0 (by linear_combination h)]
  · exact Fintype.card_eq_zero_iff.mpr ⟨fun ⟨y, hy⟩ ↦ hs ⟨y, by rw [← sq, hy]⟩⟩
private theorem natCard_affineSolutions_eq_sum {k : Type*} [Field k] [Fintype k]
    (h2 : (2 : k) ≠ 0) (f : k[X]) :
    Nat.card {p : k × k | p.2 ^ 2 = f.eval p.1} = ∑ x : k, sqCountWeight (f.eval x) := by
  classical
  let e : {p : k × k | p.2 ^ 2 = f.eval p.1} ≃ (x : k) × {y : k // y ^ 2 = f.eval x} :=
    ⟨fun ⟨p, hp⟩ ↦ ⟨p.1, ⟨p.2, hp⟩⟩, fun ⟨x, ⟨y, hy⟩⟩ ↦ ⟨(x, y), hy⟩,
      fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
  exact Finset.sum_congr rfl fun x _ ↦ by rw [← Nat.card_eq_fintype_card, natCard_sq_eq h2]
private theorem natDegree_C_mul_X_add_C_le {R : Type*} [Ring R] [Nontrivial R] (b c : R) :
    (C b * X + C c).natDegree ≤ 1 :=
  (natDegree_add_le _ _).trans (max_le ((natDegree_C_mul_le b X).trans natDegree_X.le) (by simp))
private theorem natDegree_X_sq_add_C_mul_X_add_C {R : Type*} [Ring R] [Nontrivial R] (b c : R) :
    (X ^ 2 + C b * X + C c).natDegree = 2 := by
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt
    (lt_of_le_of_lt (natDegree_C_mul_X_add_C_le b c) (by simp)), natDegree_X_pow]
private theorem natDegree_X_sq_sub_C_mul_X_add_C {R : Type*} [Ring R] [Nontrivial R] (b c : R) :
    (X ^ 2 - C b * X + C c).natDegree = 2 := by
  simpa [sub_eq_add_neg] using natDegree_X_sq_add_C_mul_X_add_C (-b) c
private theorem natDegree_pos_of_ne_zero_of_not_isUnit {K : Type*} [Field K] {g : K[X]}
    (hg0 : g ≠ 0) (hgu : ¬ IsUnit g) : 0 < g.natDegree :=
  Nat.pos_of_ne_zero fun h0 ↦ hgu (Polynomial.isUnit_iff.mpr ⟨g.coeff 0,
    isUnit_iff_ne_zero.mpr fun hc0 ↦ hg0 (by rw [eq_C_of_natDegree_eq_zero h0, hc0, map_zero]),
    (eq_C_of_natDegree_eq_zero h0).symm⟩)
private theorem exists_root_of_natDegree_eq_one {K : Type*} [Field K] {g : K[X]}
    (hg1 : g.natDegree = 1) : ∃ r : K, g.eval r = 0 := by
  have hg0 : g ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hg1; omega
  have hc1 : g.coeff 1 ≠ 0 := by rw [← hg1, ← leadingCoeff]; exact leadingCoeff_ne_zero.mpr hg0
  refine ⟨-g.coeff 0 / g.coeff 1, ?_⟩
  have hev := congrArg (eval (-g.coeff 0 / g.coeff 1)) (eq_X_add_C_of_natDegree_le_one hg1.le)
  rw [hev, eval_add, eval_mul, eval_C, eval_X, eval_C, mul_div_cancel₀ _ hc1, neg_add_cancel]
private theorem irreducible_quad_of_disc_not_isSquare {K : Type*} [Field K]
    {b c : K} (hdisc : ¬ IsSquare (b ^ 2 - 4 * c)) : Irreducible (X ^ 2 + C b * X + C c) := by
  set p : K[X] := X ^ 2 + C b * X + C c
  have hp_deg : p.natDegree = 2 := natDegree_X_sq_add_C_mul_X_add_C b c
  have hp0 : p ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hp_deg; omega
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun g q hgq ↦ ?_⟩
  by_contra hnu; push Not at hnu
  have hg0 : g ≠ 0 := fun h0 ↦ hp0 (by rw [hgq, h0, zero_mul])
  have hq0 : q ≠ 0 := fun h0 ↦ hp0 (by rw [hgq, h0, mul_zero])
  have := natDegree_pos_of_ne_zero_of_not_isUnit hg0 hnu.1
  have := natDegree_pos_of_ne_zero_of_not_isUnit hq0 hnu.2
  have hsum := (congrArg natDegree hgq).trans (natDegree_mul hg0 hq0)
  obtain ⟨r, hgr⟩ := exists_root_of_natDegree_eq_one (g := g) (by omega)
  have hpr : r ^ 2 + b * r + c = 0 := by simpa [p, hgr] using congrArg (eval r) hgq
  exact hdisc ⟨2 * r + b, by linear_combination -4 * hpr⟩
private theorem irreducible_of_eq_quad {K : Type*} [Field K] {p : K[X]} {b c : K}
    (hp : p = X ^ 2 + C b * X + C c) (hdisc : ¬ IsSquare (b ^ 2 - 4 * c)) : Irreducible p :=
  hp ▸ irreducible_quad_of_disc_not_isSquare hdisc
private theorem aeval_adjoinRoot_root {K : Type*} [CommRing K] (p : K[X]) :
    aeval (AdjoinRoot.root p) p = 0 := by
  rw [aeval_def, AdjoinRoot.algebraMap_eq]; exact AdjoinRoot.eval₂_root p
private theorem aeval_eq_zero_of_eq_root {K : Type*} [CommRing K] {p q : K[X]} {x : AdjoinRoot p}
    (hx : x = AdjoinRoot.root p) (hp : p = q) : aeval x q = 0 :=
  hx ▸ hp ▸ aeval_adjoinRoot_root p
private theorem adjoinRoot_finrank {K : Type*} [Field K] {p : K[X]} [hp : Fact (Irreducible p)] :
    Module.finrank K (AdjoinRoot p) = p.natDegree :=
  (AdjoinRoot.powerBasis hp.out.ne_zero).finrank.trans (AdjoinRoot.powerBasis_dim hp.out.ne_zero)
private theorem finrank_adjoinRoot_eq {K : Type*} [Field K] {p q : K[X]} [Fact (Irreducible p)]
    {d : ℕ} (hp : p = q) (hd : q.natDegree = d) : Module.finrank K (AdjoinRoot p) = d := by
  rw [adjoinRoot_finrank, hp, hd]
private theorem adjoinRoot_finite {K : Type*} [Field K] [Finite K] {p : K[X]}
    [hp : Fact (Irreducible p)] : Finite (AdjoinRoot p) := by
  have : FiniteDimensional K (AdjoinRoot p) := (AdjoinRoot.powerBasis hp.out.ne_zero).finite
  exact Module.finite_of_finite K
private theorem adjoinRoot_natCard {K : Type*} [Field K] [Finite K] {p : K[X]}
    [hp : Fact (Irreducible p)] {d : ℕ} (hfin : Module.finrank K (AdjoinRoot p) = d) :
    Nat.card (AdjoinRoot p) = Nat.card K ^ d := by
  have : FiniteDimensional K (AdjoinRoot p) := (AdjoinRoot.powerBasis hp.out.ne_zero).finite
  have : Finite (AdjoinRoot p) := adjoinRoot_finite
  let _ : Fintype K := Fintype.ofFinite K; let _ : Fintype (AdjoinRoot p) := Fintype.ofFinite _
  rw [@Nat.card_eq_fintype_card (AdjoinRoot p), @Nat.card_eq_fintype_card K,
    Module.card_eq_pow_finrank (K := K), hfin]
private theorem card_adjoinRoot_zmod {n d m : ℕ} [Fact (Nat.Prime n)] {p : (ZMod n)[X]}
    [Fact (Irreducible p)] (hfin : Module.finrank (ZMod n) (AdjoinRoot p) = d) (hm : n ^ d = m) :
    Nat.card (AdjoinRoot p) = m := by rw [adjoinRoot_natCard hfin, Nat.card_zmod, hm]
private theorem adjoinRoot_linear_mem_range_iff {K : Type*} [Field K] {p : K[X]}
    [hp : Fact (Irreducible p)] (hfin : Module.finrank K (AdjoinRoot p) = 2) (c₁ c₀ : K) :
    algebraMap K (AdjoinRoot p) c₁ * AdjoinRoot.root p + algebraMap K (AdjoinRoot p) c₀ ∈
      Set.range (algebraMap K (AdjoinRoot p)) ↔ c₁ = 0 := by
  refine ⟨fun ⟨d, hd⟩ ↦ ?_, fun h0 ↦ ⟨c₀, by simp [h0]⟩⟩
  by_contra hc1; let r : K := (d - c₀) / c₁
  have hroot : AdjoinRoot.root p = algebraMap K (AdjoinRoot p) r := by
    have hc1' : algebraMap K (AdjoinRoot p) c₁ ≠ 0 := (_root_.map_ne_zero _).mpr hc1
    rw [show r = (d - c₀) / c₁ from rfl, map_div₀, map_sub, eq_div_iff hc1']; linear_combination -hd
  have hev := aeval_adjoinRoot_root p; rw [hroot, aeval_algebraMap_apply] at hev
  obtain ⟨q, hq⟩ := dvd_iff_isRoot.mpr
    ((algebraMap K (AdjoinRoot p)).injective (hev.trans (map_zero _).symm))
  have hqu := (hp.out.isUnit_or_isUnit hq).resolve_left (not_isUnit_X_sub_C r)
  have hdeg' := congrArg natDegree hq
  rw [← adjoinRoot_finrank, hfin, natDegree_mul (X_sub_C_ne_zero r) hqu.ne_zero,
    natDegree_X_sub_C, natDegree_eq_zero_of_isUnit hqu] at hdeg'; omega
private theorem adjoinRoot_root_notMem_range {K : Type*} [Field K] {p : K[X]}
    [Fact (Irreducible p)] (hfin : Module.finrank K (AdjoinRoot p) = 2) :
    AdjoinRoot.root p ∉ Set.range (algebraMap K (AdjoinRoot p)) := by
  simpa using (adjoinRoot_linear_mem_range_iff hfin 1 0).not.mpr one_ne_zero
private theorem squarefree_X_pow_add_one {K : Type*} [Field K] (n : ℕ) (hn0 : n ≠ 0)
    (hn : (n : K) ≠ 0) : Squarefree (X ^ n + 1 : K[X]) := by
  refine Separable.squarefree ⟨1, -C (n : K)⁻¹ * X, ?_⟩
  simp only [derivative_add, derivative_X_pow, derivative_one, add_zero]
  have hmul : X * X ^ (n - 1) = (X ^ n : K[X]) := by
    rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hn0)]
  calc 1 * (X ^ n + 1) + (-C (n : K)⁻¹ * X) * (C (n : K) * X ^ (n - 1))
      = X ^ n + 1 - (C (n : K)⁻¹ * C (n : K)) * (X * X ^ (n - 1)) := by ring
    _ = 1 := by rw [← C_mul, inv_mul_cancel₀ hn, map_one, hmul]; ring
private theorem quadInterpolation_eq {k k₂ : Type*} [Field k] [Finite k] [Field k₂]
    [Algebra k k₂] (hfin : Module.finrank k k₂ = 2) {α : k₂}
    (hα : α ∉ Set.range (algebraMap k k₂)) {σ η : k} {φ₀ lam h f : k[X]} {β : k₂}
    (hβ0 : β ≠ 0) (hφ₀ : φ₀ = X ^ 2 - C σ * X + C η)
    (hφ_eval : aeval α (X ^ 2 - C σ * X + C η) = 0)
    (hlam_deg : lam.natDegree ≤ 1) (hlam_eval : aeval α lam = β)
    (hprod : (X ^ 2 - C σ * X + C η) * h = f - lam ^ 2) :
    β ^ 2 = aeval α f ∧ aeval α f ≠ 0 ∧ minpoly k α = φ₀ ∧
      quadTrace hfin α = σ ∧ quadNorm hfin α = η ∧
      interpPoly hfin hα β = lam ∧ quotientPoly hfin hα f β = h := by
  have : FiniteDimensional k k₂ := Module.finite_of_finrank_pos (by omega)
  set φ : k[X] := X ^ 2 - C σ * X + C η
  have hβ : β ^ 2 = aeval α f := by
    have hev := congrArg (aeval α) hprod
    rw [map_mul, hφ_eval, zero_mul, map_sub, map_pow, hlam_eval] at hev
    exact (sub_eq_zero.mp hev.symm).symm
  have hφ_deg : φ.natDegree = 2 := natDegree_X_sq_sub_C_mul_X_add_C σ η
  have hφ_monic : φ.Monic := by rw [Monic, leadingCoeff, hφ_deg]; simp [φ]
  have hmin : minpoly k α = φ := (eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (Algebra.IsIntegral.isIntegral α)) hφ_monic (minpoly.dvd k α hφ_eval)
    (hφ_deg.trans (natDegree_minpoly_quad hfin hα).symm).le).symm
  have hquad := (minpoly_eq_quad hfin hα).symm.trans hmin
  have hη : quadNorm hfin α = η := by simpa [φ] using congrArg (fun p : k[X] ↦ p.coeff 0) hquad
  have hσ : quadTrace hfin α = σ := by
    have hc1 := congrArg (fun p : k[X] ↦ p.coeff 1) hquad
    simp only [φ, coeff_add, coeff_sub, coeff_X_pow, coeff_C_mul, coeff_X_one, coeff_C_succ,
      mul_one, add_zero] at hc1; linear_combination -hc1
  have hlam : interpPoly hfin hα β = lam :=
    (eq_interpPoly_of_aeval_eq hfin hα β hlam_deg hlam_eval).symm
  have hquot : quotientPoly hfin hα f β = h :=
    mul_left_cancel₀ hφ_monic.ne_zero (by
      have hmul := minpoly_mul_quotientPoly hfin hα hβ; rwa [hmin, hlam, ← hprod] at hmul)
  exact ⟨hβ, hβ ▸ pow_ne_zero 2 hβ0, hmin.trans hφ₀.symm, hσ, hη, hlam, hquot⟩
private theorem orderOf_eq_of_pow_eq_one {G : Type*} [Monoid G] {x : G} {n a b : ℕ}
    (hn : 0 < n) (h1 : x ^ n = 1) (ha : x ^ a ≠ 1) (hb : x ^ b ≠ 1)
    (hdiv : ∀ d : Fin (n + 1), n % d.1 = 0 → d.1 = n ∨ a % d.1 = 0 ∨ b % d.1 = 0) :
    orderOf x = n := by
  have hdn : orderOf x ∣ n := orderOf_dvd_of_pow_eq_one h1
  rcases hdiv ⟨orderOf x, Nat.lt_succ_of_le (Nat.le_of_dvd hn hdn)⟩
      (Nat.mod_eq_zero_of_dvd hdn) with h | h | h <;>
    [exact h; exact absurd (orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_of_mod_eq_zero h)) ha;
      exact absurd (orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_of_mod_eq_zero h)) hb]
private theorem sum_univ_eq_add_sum_fin_of_orderOf {K : Type*} [Field K] [Fintype K]
    {n : ℕ} {ζ : K} (hζ0 : ζ ≠ 0) (hcard : Fintype.card K = n + 1)
    (hord : orderOf ζ = n) (g : K → ℕ) :
    ∑ x : K, g x = g 0 + ∑ i : Fin n, g (ζ ^ (i : ℕ)) := by
  classical
  let φ : Option (Fin n) → K := fun o ↦ match o with | none => 0 | some i => ζ ^ (i : ℕ)
  have hinj : Function.Injective φ := fun x y hxy ↦ by
    rcases x with _ | i <;> rcases y with _ | j <;>
      [rfl; exact absurd hxy.symm (pow_ne_zero _ hζ0); exact absurd hxy (pow_ne_zero _ hζ0);
        exact congrArg some (Fin.ext (pow_injOn_Iio_orderOf (hord ▸ i.2) (hord ▸ j.2) hxy))]
  have hbij : Function.Bijective φ :=
    ⟨hinj, (Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hinj, by rw [Fintype.card_option, Fintype.card_fin, hcard]⟩ |>.2⟩
  rw [← Equiv.sum_comp (Equiv.ofBijective φ hbij), Fintype.sum_option]; rfl
private theorem pow_mul_eq_pow_mod {K : Type*} [Monoid K] {d r : ℕ} {ζ : K}
    (h1 : ζ ^ (d * r) = 1) (i : ℕ) : (ζ ^ i) ^ d = (ζ ^ d) ^ (i % r) := by
  rw [show (ζ ^ i) ^ d = ζ ^ (d * (r * (i / r) + i % r)) by
    rw [← pow_mul, mul_comm, Nat.div_add_mod]]
  rw [mul_add, pow_add, ← mul_assoc, pow_mul ζ (d * r), h1, one_pow, one_mul, pow_mul]
private theorem sum_sqCountWeight_pow_add_one {K : Type*} [Field K] [Fintype K]
    {d r : ℕ} (hd : d ≠ 0) (hr : 0 < r) {ζ : K} (hζ0 : ζ ≠ 0)
    (hcard : Fintype.card K = d * r + 1) (hord : orderOf ζ = d * r) (w : Fin r → ℕ)
    (hw : ∀ j : Fin r, sqCountWeight ((ζ ^ d) ^ (j : ℕ) + 1) = w j) :
    ∑ x : K, sqCountWeight (x ^ d + 1) =
      2 + ∑ i : Fin (d * r), w ⟨(i : ℕ) % r, Nat.mod_lt _ hr⟩ := by
  have h1 : ζ ^ (d * r) = 1 := by rw [← hord, pow_orderOf_eq_one]
  rw [sum_univ_eq_add_sum_fin_of_orderOf hζ0 hcard hord (fun x ↦ sqCountWeight (x ^ d + 1))]
  have hg0 : sqCountWeight ((0 : K) ^ d + 1) = 2 := by
    rw [zero_pow hd, zero_add]; exact sqCountWeight_of_sq one_ne_zero (one_pow 2).symm
  rw [hg0]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [pow_mul_eq_pow_mod h1, hw ⟨(i : ℕ) % r, Nat.mod_lt _ hr⟩]
end FiniteFieldHelpers

/-! ### Section 3: Genus-Two and Genus-Four Models over `𝔽_3` -/
section ZModThreeModels
private theorem two_ne_zero_zmod3 : (2 : ZMod 3) ≠ 0 := by decide
private theorem not_isSquare_two_zmod3 : ¬ IsSquare (2 : ZMod 3) := by
  rintro ⟨r, hr⟩; fin_cases r <;> revert hr <;> decide
private theorem p3_0 : (3 : (ZMod 3)[X]) = 0 := by
  rw [← C_ofNat, (by decide : (3 : ZMod 3) = 0), map_zero]
private theorem natCard_rationalPlaces_zmod3_of_eval_eq_one {f : (ZMod 3)[X]}
    (hf : Squarefree f) [hodd : Fact (Odd f.natDegree)] (hev : ∀ x : ZMod 3, f.eval x = 1) :
    Nat.card {P : Place (ZMod 3) (HyperellipticFF f) | P.degree = 1} = 7 := by
  rw [natCard_rationalPlaces_oddModel two_ne_zero_zmod3 hf hodd.out (adjoin_hyperellipticY f)
      (hyperellipticY_sq f), natCard_affineSolutions_eq_sum two_ne_zero_zmod3 f]
  have hw (x : ZMod 3) : sqCountWeight (f.eval x) = 2 :=
    sqCountWeight_of_sq (r := 1) one_ne_zero (by rw [hev x, one_pow])
  simp [hw]
/-- Defining polynomial `X² + 1 ∈ 𝔽_3[X]` of `𝔽_9` for the trigonal and genus-four models. -/
noncomputable def polyF9Trig : (ZMod 3)[X] := X ^ 2 + 1
theorem polyF9_trig_def : polyF9Trig = X ^ 2 + 1 := by rfl
theorem irreducible_polyF9_trig : Irreducible polyF9Trig :=
  irreducible_of_eq_quad (by rw [polyF9_trig_def]; simp)
    ((by decide : (0 : ZMod 3) ^ 2 - 4 * 1 = 2) ▸ not_isSquare_two_zmod3)
instance instFactIrreduciblePolyF9Trig : Fact (Irreducible polyF9Trig) := ⟨irreducible_polyF9_trig⟩
/-- Quadratic extension `𝔽_9 = 𝔽_3[α] / (α² + 1)`. -/
noncomputable abbrev F9Trig : Type := AdjoinRoot polyF9Trig
instance instFiniteF9Trig : Finite F9Trig := adjoinRoot_finite
/-- Canonical generator `α` of `F9Trig` satisfying `α² = -1`. -/
noncomputable def αF3trig : F9Trig := AdjoinRoot.root polyF9Trig
theorem α_F3trig_def : (αF3trig : F9Trig) = AdjoinRoot.root polyF9Trig := by rfl
@[simp] theorem α_F3trig_sq : (αF3trig : F9Trig) ^ 2 = -1 := by
  have h := aeval_eq_zero_of_eq_root α_F3trig_def polyF9_trig_def
  rw [map_add, map_pow, aeval_X, map_one] at h; linear_combination h
theorem finrank_F9_trig : Module.finrank (ZMod 3) F9Trig = 2 :=
  finrank_adjoinRoot_eq polyF9_trig_def (by compute_degree!)
theorem natCard_F9_trig : Nat.card F9Trig = 9 := card_adjoinRoot_zmod finrank_F9_trig rfl
theorem α_F3trig_notMem_range : αF3trig ∉ Set.range (algebraMap (ZMod 3) F9Trig) :=
  α_F3trig_def ▸ adjoinRoot_root_notMem_range finrank_F9_trig
/-- Defining polynomial `f(X) = X⁵ - X + 1 ∈ 𝔽_3[X]` of the trigonal two-node genus-two curve. -/
noncomputable def fF3trig : (ZMod 3)[X] := X ^ 5 - X + 1
theorem f_F3trig_def : fF3trig = X ^ 5 - X + 1 := by rfl
@[simp] theorem natDegree_f_F3trig : fF3trig.natDegree = 5 := by rw [f_F3trig_def]; compute_degree!
instance instFactOddNatDegreeFF3Trig : Fact (Odd fF3trig.natDegree) := ⟨⟨2, natDegree_f_F3trig⟩⟩
theorem squarefree_f_F3trig : Squarefree fF3trig :=
  Separable.squarefree ⟨X ^ 3 - X ^ 2 + X - 1, X ^ 4 - X ^ 3 + X ^ 2 - X + 1, by
    rw [f_F3trig_def]; simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_X,
      derivative_one, C_eq_natCast, add_zero]; norm_num only
    linear_combination (X ^ 4 - X ^ 3 + X ^ 2 - X + 1) * (2 * X ^ 4 - 1) * p3_0⟩
theorem genus_f_F3trig : genus (ZMod 3) (HyperellipticFF fF3trig) = 2 :=
  genus_hyperellipticFF two_ne_zero_zmod3 squarefree_f_F3trig natDegree_f_F3trig
/-- The `y`-coordinate `β = 1 ∈ 𝔽_3 ⊂ F9Trig` over `αF3trig` on `y² = X⁵ - X + 1`. -/
noncomputable def βF3trig : F9Trig := 1
theorem β_F3trig_def : (βF3trig : F9Trig) = 1 := by rfl
theorem β_F3trig_mem_range : βF3trig ∈ Set.range (algebraMap (ZMod 3) F9Trig) := ⟨1, map_one _⟩
theorem interpolation_f_F3trig :
    βF3trig ^ 2 = aeval αF3trig fF3trig ∧ aeval αF3trig fF3trig ≠ 0 ∧
      minpoly (ZMod 3) αF3trig = polyF9Trig ∧ quadTrace finrank_F9_trig αF3trig = 0 ∧
      quadNorm finrank_F9_trig αF3trig = 1 ∧
      interpPoly finrank_F9_trig α_F3trig_notMem_range βF3trig = 1 ∧
      quotientPoly finrank_F9_trig α_F3trig_notMem_range fF3trig βF3trig = X ^ 3 - X := by
  refine quadInterpolation_eq finrank_F9_trig α_F3trig_notMem_range
    (by rw [β_F3trig_def]; exact one_ne_zero) (by simp [polyF9_trig_def])
    (by simp [α_F3trig_sq]) (by simp) (by rw [β_F3trig_def, map_one]) ?_
  rw [f_F3trig_def]; simp only [map_zero, zero_mul, sub_zero, map_one]; ring
theorem natCard_rationalPlaces_f_F3trig :
    Nat.card {P : Place (ZMod 3) (HyperellipticFF fF3trig) | P.degree = 1} = 7 :=
  natCard_rationalPlaces_zmod3_of_eval_eq_one squarefree_f_F3trig fun x ↦ by
    rw [f_F3trig_def]; simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one]
    fin_cases x <;> decide
/-- Defining polynomial `X² - X - 1 ∈ 𝔽_3[X]` of `𝔽_9` for the tetragonal genus-two model. -/
noncomputable def polyF9Tet : (ZMod 3)[X] := X ^ 2 - X - 1
theorem polyF9_tet_def : polyF9Tet = X ^ 2 - X - 1 := by rfl
theorem irreducible_polyF9_tet : Irreducible polyF9Tet :=
  irreducible_of_eq_quad (by rw [polyF9_tet_def]; simp [sub_eq_add_neg, add_assoc])
    ((by decide : (-1 : ZMod 3) ^ 2 - 4 * (-1) = 2) ▸ not_isSquare_two_zmod3)
instance instFactIrreduciblePolyF9Tet : Fact (Irreducible polyF9Tet) := ⟨irreducible_polyF9_tet⟩
/-- Quadratic extension `𝔽_9 = 𝔽_3[α] / (α² - α - 1)`. -/
noncomputable abbrev F9Tet : Type := AdjoinRoot polyF9Tet
instance instFiniteF9Tet : Finite F9Tet := adjoinRoot_finite
/-- Canonical generator `α` of `F9Tet` satisfying `α² = α + 1`. -/
noncomputable def αF3tet : F9Tet := AdjoinRoot.root polyF9Tet
theorem α_F3tet_def : (αF3tet : F9Tet) = AdjoinRoot.root polyF9Tet := by rfl
@[simp] theorem α_F3tet_sq : (αF3tet : F9Tet) ^ 2 = αF3tet + 1 := by
  have h := aeval_eq_zero_of_eq_root α_F3tet_def polyF9_tet_def
  rw [map_sub, map_sub, map_pow, aeval_X, map_one] at h; linear_combination h
theorem finrank_F9_tet : Module.finrank (ZMod 3) F9Tet = 2 :=
  finrank_adjoinRoot_eq polyF9_tet_def (by compute_degree!)
theorem natCard_F9_tet : Nat.card F9Tet = 9 := card_adjoinRoot_zmod finrank_F9_tet rfl
theorem α_F3tet_notMem_range : αF3tet ∉ Set.range (algebraMap (ZMod 3) F9Tet) :=
  α_F3tet_def ▸ adjoinRoot_root_notMem_range finrank_F9_tet
/-- Defining polynomial `f(X) = X⁵ - X³ - 1 ∈ 𝔽_3[X]` of the tetragonal genus-two curve. -/
noncomputable def fF3tet : (ZMod 3)[X] := X ^ 5 - X ^ 3 - 1
theorem f_F3tet_def : fF3tet = X ^ 5 - X ^ 3 - 1 := by rfl
@[simp] theorem natDegree_f_F3tet : fF3tet.natDegree = 5 := by rw [f_F3tet_def]; compute_degree!
instance instFactOddNatDegreeFF3Tet : Fact (Odd fF3tet.natDegree) := ⟨⟨2, natDegree_f_F3tet⟩⟩
theorem squarefree_f_F3tet : Squarefree fF3tet :=
  Separable.squarefree ⟨X ^ 3 - 1, X ^ 4 - X ^ 2 - X, by
    rw [f_F3tet_def]; simp only [derivative_sub, derivative_X_pow, derivative_one, C_eq_natCast,
      sub_zero]; norm_num only
    linear_combination (X ^ 4 - X ^ 2 - X) * (2 * X ^ 4 - X ^ 2) * p3_0⟩
theorem genus_f_F3tet : genus (ZMod 3) (HyperellipticFF fF3tet) = 2 :=
  genus_hyperellipticFF two_ne_zero_zmod3 squarefree_f_F3tet natDegree_f_F3tet
/-- The `y`-coordinate `β = 1 ∈ 𝔽_3 ⊂ F9Tet` over `αF3tet` on `y² = X⁵ - X³ - 1`. -/
noncomputable def βF3tet : F9Tet := 1
theorem β_F3tet_def : (βF3tet : F9Tet) = 1 := by rfl
theorem β_F3tet_mem_range : βF3tet ∈ Set.range (algebraMap (ZMod 3) F9Tet) := ⟨1, map_one _⟩
theorem interpolation_f_F3tet :
    βF3tet ^ 2 = aeval αF3tet fF3tet ∧ aeval αF3tet fF3tet ≠ 0 ∧
      minpoly (ZMod 3) αF3tet = polyF9Tet ∧ quadTrace finrank_F9_tet αF3tet = 1 ∧
      quadNorm finrank_F9_tet αF3tet = -1 ∧
      interpPoly finrank_F9_tet α_F3tet_notMem_range βF3tet = 1 ∧
      quotientPoly finrank_F9_tet α_F3tet_notMem_range fF3tet βF3tet =
        X ^ 3 + X ^ 2 + X - 1 := by
  refine quadInterpolation_eq finrank_F9_tet α_F3tet_notMem_range
    (by rw [β_F3tet_def]; exact one_ne_zero) (by simp [polyF9_tet_def, sub_eq_add_neg, add_assoc])
    (by simp [α_F3tet_sq]) (by simp) (by rw [β_F3tet_def, map_one]) ?_
  rw [f_F3tet_def]; simp only [map_one, map_neg]; linear_combination -(X ^ 2 - 1) * p3_0
theorem rationalPlaces_f_F3tet_eq_singleton :
    {P : Place (ZMod 3) (HyperellipticFF fF3tet) | P.degree = 1} =
      {placeInfty instFactOddNatDegreeFF3Tet.out (adjoin_hyperellipticY fF3tet)
        (hyperellipticY_sq fF3tet)} := by
  ext P; simp only [Set.mem_singleton_iff]; change P.degree = 1 ↔ _
  refine ⟨fun hP ↦ ?_, fun hEq ↦ hEq ▸ degree_placeInfty _ _ _⟩
  by_contra hne; let p := affineCoordsOfDegreeOnePlace instFactOddNatDegreeFF3Tet.out
    (adjoin_hyperellipticY fF3tet) (hyperellipticY_sq fF3tet) hP hne
  have hev (x : ZMod 3) : fF3tet.eval x = 2 := by
    rw [f_F3tet_def]; simp only [eval_sub, eval_pow, eval_X, eval_one]; fin_cases x <;> decide
  exact not_isSquare_two_zmod3 ⟨p.1.2, by rw [← sq, p.2, hev p.1.1]⟩
theorem natCard_rationalPlaces_f_F3tet :
    Nat.card {P : Place (ZMod 3) (HyperellipticFF fF3tet) | P.degree = 1} = 1 := by
  rw [rationalPlaces_f_F3tet_eq_singleton, Nat.card_unique]
/-- Defining polynomial `f(X) = X⁹ - X + 1 ∈ 𝔽_3[X]` of the genus-four witness curve. -/
noncomputable def fG4 : (ZMod 3)[X] := X ^ 9 - X + 1
theorem f_g4_def : fG4 = X ^ 9 - X + 1 := by rfl
@[simp] theorem natDegree_f_g4 : fG4.natDegree = 9 := by rw [f_g4_def]; compute_degree!
instance instFactOddNatDegreeFG4 : Fact (Odd fG4.natDegree) := ⟨⟨4, natDegree_f_g4⟩⟩
theorem squarefree_f_g4 : Squarefree fG4 :=
  Separable.squarefree ⟨0, -1, by
    rw [f_g4_def]; simp only [derivative_add, derivative_sub, derivative_X_pow, derivative_X,
      derivative_one, C_eq_natCast, zero_mul, zero_add, add_zero]; norm_num only
    linear_combination -3 * X ^ 8 * p3_0⟩
theorem genus_f_g4 : genus (ZMod 3) (HyperellipticFF fG4) = 4 :=
  genus_hyperellipticFF two_ne_zero_zmod3 squarefree_f_g4 natDegree_f_g4
/-- The `y`-coordinate `β = 1 ∈ 𝔽_3 ⊂ F9Trig` over `αF3trig` on `y² = X⁹ - X + 1`. -/
noncomputable def βG4 : F9Trig := 1
theorem β_g4_def : (βG4 : F9Trig) = 1 := by rfl
theorem β_g4_mem_range : βG4 ∈ Set.range (algebraMap (ZMod 3) F9Trig) := ⟨1, map_one _⟩
theorem interpolation_f_g4 :
    βG4 ^ 2 = aeval αF3trig fG4 ∧ aeval αF3trig fG4 ≠ 0 ∧
      minpoly (ZMod 3) αF3trig = polyF9Trig ∧ quadTrace finrank_F9_trig αF3trig = 0 ∧
      quadNorm finrank_F9_trig αF3trig = 1 ∧
      interpPoly finrank_F9_trig α_F3trig_notMem_range βG4 = 1 ∧
      quotientPoly finrank_F9_trig α_F3trig_notMem_range fG4 βG4 =
        X ^ 7 - X ^ 5 + X ^ 3 - X := by
  refine quadInterpolation_eq finrank_F9_trig α_F3trig_notMem_range
    (by rw [β_g4_def]; exact one_ne_zero) (by simp [polyF9_trig_def])
    (by simp [α_F3trig_sq]) (by simp) (by rw [β_g4_def, map_one]) ?_
  rw [f_g4_def]; simp only [map_zero, zero_mul, sub_zero, map_one]; ring
theorem natCard_rationalPlaces_f_g4 :
    Nat.card {P : Place (ZMod 3) (HyperellipticFF fG4) | P.degree = 1} = 7 :=
  natCard_rationalPlaces_zmod3_of_eval_eq_one squarefree_f_g4 fun x ↦ by
    rw [f_g4_def]; simp only [eval_add, eval_sub, eval_pow, eval_X, eval_one]
    fin_cases x <;> decide
end ZModThreeModels

/-! ### Section 4: Maximal Elliptic Curve `y² = x³ + 1` over `𝔽_25` -/

section F25EllipticModel
scoped instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
private theorem two_ne_zero_zmod5 : (2 : ZMod 5) ≠ 0 := by decide
private theorem not_isSquare_two_zmod5 : ¬ IsSquare (2 : ZMod 5) := by
  rintro ⟨r, hr⟩; fin_cases r <;> revert hr <;> decide
/-- Defining polynomial `X² + X + 1 ∈ 𝔽_5[X]` of `𝔽_25`. -/
noncomputable def polyF25 : (ZMod 5)[X] := X ^ 2 + X + 1
theorem polyF25_def : polyF25 = X ^ 2 + X + 1 := by rfl
theorem irreducible_polyF25 : Irreducible polyF25 :=
  irreducible_of_eq_quad (by rw [polyF25_def]; simp)
    ((by decide : (1 : ZMod 5) ^ 2 - 4 * 1 = 2) ▸ not_isSquare_two_zmod5)
instance instFactIrreduciblePolyF25 : Fact (Irreducible polyF25) := ⟨irreducible_polyF25⟩
/-- Ground field `𝔽_25 = 𝔽_5[a] / (a² + a + 1)`. -/
noncomputable abbrev F25 : Type := AdjoinRoot polyF25
instance instFiniteF25 : Finite F25 := adjoinRoot_finite
/-- Canonical generator `a` of `𝔽_25` satisfying `a² + a + 1 = 0`. -/
noncomputable def a25 : F25 := AdjoinRoot.root polyF25
theorem a25_def : a25 = AdjoinRoot.root polyF25 := by rfl
@[simp] theorem a25_sq : a25 ^ 2 = -a25 - 1 := by
  have h := aeval_eq_zero_of_eq_root a25_def polyF25_def
  rw [map_add, map_add, map_pow, aeval_X, map_one] at h; linear_combination h
theorem a25_cube : a25 ^ 3 = 1 := by linear_combination (a25 - 1) * a25_sq
private theorem f5_0 : (5 : F25) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 5) F25) 5, (by decide : (5 : ZMod 5) = 0), map_zero]
theorem two_ne_zero_F25 : (2 : F25) ≠ 0 := by
  rw [← map_ofNat (algebraMap (ZMod 5) F25) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero_zmod5
theorem finrank_F25 : Module.finrank (ZMod 5) F25 = 2 :=
  finrank_adjoinRoot_eq polyF25_def (by compute_degree!)
theorem natCard_F25 : Nat.card F25 = 25 := card_adjoinRoot_zmod finrank_F25 rfl
/-- Non-square element `n = 1 + 2a ∈ 𝔽_25`. -/
noncomputable def n25 : F25 := 1 + 2 * a25
theorem n25_def : n25 = 1 + 2 * a25 := by rfl
theorem n25_sq : n25 ^ 2 = 2 := by
  linear_combination (n25 + 1 + 2 * a25) * n25_def + 4 * a25_sq - f5_0
theorem n25_pow_four : n25 ^ 4 = -1 := by linear_combination (n25 ^ 2 + 2) * n25_sq + f5_0
theorem n25_pow_eight : n25 ^ 8 = 1 := by linear_combination (n25 ^ 4 - 1) * n25_pow_four
theorem n25_ne_zero : n25 ≠ 0 := fun h0 ↦
  two_ne_zero_F25 (by rw [← n25_sq, h0, zero_pow two_ne_zero])
theorem not_isSquare_n25 : ¬ IsSquare n25 :=
  not_isSquare_of_pow_eq_neg_one two_ne_zero_F25 (m := 12) (by rw [natCard_F25])
    (by linear_combination (n25 ^ 8 - n25 ^ 4 + 1) * n25_pow_four)
/-- Defining polynomial `X² - n ∈ 𝔽_25[X]` of `𝔽_625`. -/
noncomputable def polyF625 : F25[X] := X ^ 2 - C n25
theorem polyF625_def : polyF625 = X ^ 2 - C n25 := by rfl
theorem irreducible_polyF625 : Irreducible polyF625 := by
  refine irreducible_of_eq_quad (b := 0) (c := -n25)
    (by rw [polyF625_def]; simp [sub_eq_add_neg])
    (not_isSquare_of_pow_eq_neg_one two_ne_zero_F25 (m := 12) (by rw [natCard_F25]) ?_)
  rw [show (0 : F25) ^ 2 - 4 * (-n25) = -n25 by linear_combination n25 * f5_0]
  linear_combination (n25 ^ 8 - n25 ^ 4 + 1) * n25_pow_four
instance instFactIrreduciblePolyF625 : Fact (Irreducible polyF625) := ⟨irreducible_polyF625⟩
/-- Quadratic extension `𝔽_625 = 𝔽_25[b] / (b² - n)`. -/
noncomputable abbrev F625 : Type := AdjoinRoot polyF625
instance instFiniteF625 : Finite F625 := adjoinRoot_finite
/-- Canonical generator `b` of `𝔽_625` satisfying `b² = n`. -/
noncomputable def b625 : F625 := AdjoinRoot.root polyF625
theorem b625_def : b625 = AdjoinRoot.root polyF625 := by rfl
@[simp] theorem b625_sq : b625 ^ 2 = algebraMap F25 F625 n25 := by
  have h := aeval_eq_zero_of_eq_root b625_def polyF625_def
  rw [map_sub, map_pow, aeval_X, aeval_C] at h; exact sub_eq_zero.mp h
theorem finrank_F625 : Module.finrank F25 F625 = 2 :=
  finrank_adjoinRoot_eq polyF625_def (by compute_degree!)
theorem natCard_F625 : Nat.card F625 = 625 := by
  rw [adjoinRoot_natCard finrank_F625, natCard_F25]; rfl
/-- Defining polynomial `f(X) = X³ + 1 ∈ 𝔽_25[X]` of the maximal elliptic curve over `𝔽_25`. -/
noncomputable def fG1max : F25[X] := X ^ 3 + 1
theorem f_g1max_def : fG1max = X ^ 3 + 1 := by rfl
@[simp] theorem natDegree_f_g1max : fG1max.natDegree = 3 := by rw [f_g1max_def]; compute_degree!
instance instFactOddNatDegreeFG1Max : Fact (Odd fG1max.natDegree) := ⟨⟨1, natDegree_f_g1max⟩⟩
theorem squarefree_f_g1max : Squarefree fG1max := by
  rw [f_g1max_def]; refine squarefree_X_pow_add_one 3 (by decide) ?_
  rw [Nat.cast_ofNat, ← map_ofNat (algebraMap (ZMod 5) F25) 3]
  exact (_root_.map_ne_zero _).mpr (by decide)
theorem genus_f_g1max : genus F25 (HyperellipticFF fG1max) = 1 :=
  genus_hyperellipticFF two_ne_zero_F25 squarefree_f_g1max natDegree_f_g1max
/-- Quadratic `x`-coordinate `α = n b ∈ 𝔽_625 \ 𝔽_25` on `y² = X³ + 1`. -/
noncomputable def αG1max : F625 := algebraMap F25 F625 n25 * b625
theorem α_g1max_def : αG1max = algebraMap F25 F625 n25 * b625 := by rfl
theorem α_g1max_notMem_range : αG1max ∉ Set.range (algebraMap F25 F625) := by
  rw [α_g1max_def, b625_def]
  simpa using (adjoinRoot_linear_mem_range_iff finrank_F625 n25 0).not.mpr n25_ne_zero
theorem α_g1max_sq : αG1max ^ 2 = algebraMap F25 F625 (-(a25 + 3)) := by
  have hn3 : n25 ^ 3 = -(a25 + 3) := by
    linear_combination n25 * n25_sq + 2 * n25_def + (a25 + 1) * f5_0
  rw [α_g1max_def, mul_pow, b625_sq, ← map_pow, ← map_mul, ← pow_succ, hn3]
/-- Minimal polynomial `X² + (a + 3) ∈ 𝔽_25[X]` of `αG1max`. -/
noncomputable def φG1max : F25[X] := X ^ 2 + C (a25 + 3)
theorem φ_g1max_def : φG1max = X ^ 2 + C (a25 + 3) := by rfl
/-- Linear interpolation polynomial `λ(X) = (4a + 1) X + a ∈ 𝔽_25[X]` for `βG1max`. -/
noncomputable def lamG1max : F25[X] := C (4 * a25 + 1) * X + C a25
theorem lam_g1max_def : lamG1max = C (4 * a25 + 1) * X + C a25 := by rfl
/-- Quotient polynomial `h(X) = X + 3a ∈ 𝔽_25[X]` satisfying `f - λ² = φ h`. -/
noncomputable def hG1max : F25[X] := X + C (3 * a25)
theorem h_g1max_def : hG1max = X + C (3 * a25) := by rfl
/-- Quadratic `y`-coordinate `β = (4a + 1) α + a ∈ 𝔽_625 \ 𝔽_25` on `y² = X³ + 1`. -/
noncomputable def βG1max : F625 :=
  algebraMap F25 F625 (4 * a25 + 1) * αG1max + algebraMap F25 F625 a25
theorem β_g1max_def :
    βG1max = algebraMap F25 F625 (4 * a25 + 1) * αG1max + algebraMap F25 F625 a25 := by rfl
theorem β_g1max_notMem_range : βG1max ∉ Set.range (algebraMap F25 F625) := by
  have h4a1 : 4 * a25 + 1 ≠ 0 := fun h0 ↦
    two_ne_zero_F25 (by linear_combination -((a25 + 2) * h0) + 4 * a25_sq + a25 * f5_0)
  rw [show βG1max = algebraMap F25 F625 ((4 * a25 + 1) * n25) * AdjoinRoot.root polyF625 +
      algebraMap F25 F625 a25 by rw [β_g1max_def, α_g1max_def, b625_def, map_mul, mul_assoc]]
  exact (adjoinRoot_linear_mem_range_iff finrank_F625 _ a25).not.mpr
    (mul_ne_zero h4a1 n25_ne_zero)
theorem β_g1max_ne_zero : βG1max ≠ 0 := fun h0 ↦
  β_g1max_notMem_range ⟨0, (map_zero _).trans h0.symm⟩

theorem interpolation_f_g1max :
    βG1max ^ 2 = aeval αG1max fG1max ∧ aeval αG1max fG1max ≠ 0 ∧
      minpoly F25 αG1max = φG1max ∧ quadTrace finrank_F625 αG1max = 0 ∧
      quadNorm finrank_F625 αG1max = a25 + 3 ∧
      interpPoly finrank_F625 α_g1max_notMem_range βG1max = lamG1max ∧
      quotientPoly finrank_F625 α_g1max_notMem_range fG1max βG1max = hG1max := by
  have hc2 : (4 * a25 + 1) ^ 2 = -(3 * a25) := by
    linear_combination 16 * a25_sq - (a25 + 3) * f5_0
  have hc1 : 2 * (4 * a25 + 1) * a25 = -(a25 + 3) := by
    linear_combination 8 * a25_sq - (a25 + 1) * f5_0
  have hc0 : (a25 + 3) * (3 * a25) = 1 - a25 ^ 2 := by
    linear_combination 4 * a25_sq + (a25 - 1) * f5_0
  refine quadInterpolation_eq finrank_F625 α_g1max_notMem_range β_g1max_ne_zero
    (by simp [φ_g1max_def]) (by simp [α_g1max_sq])
    (by rw [lam_g1max_def]; exact natDegree_C_mul_X_add_C_le _ _)
    (by rw [lam_g1max_def, β_g1max_def]; simp) ?_
  rw [h_g1max_def, f_g1max_def, lam_g1max_def]
  calc (X ^ 2 - C (0 : F25) * X + C (a25 + 3)) * (X + C (3 * a25))
      = X ^ 3 + C (3 * a25) * X ^ 2 + C (a25 + 3) * X + C ((a25 + 3) * (3 * a25)) := by
        simp only [map_zero, C_mul]; ring
    _ = X ^ 3 + C (-((4 * a25 + 1) ^ 2)) * X ^ 2 + C (-(2 * (4 * a25 + 1) * a25)) * X +
          C (1 - a25 ^ 2) := by rw [hc2, hc1, hc0, neg_neg, neg_neg]
    _ = _ := by simp only [C_neg, C_sub, C_pow, C_mul, C_1, C_ofNat]; ring

theorem natCard_rationalPlaces_f_g1max :
    Nat.card {P : Place F25 (HyperellipticFF fG1max) | P.degree = 1} = 36 := by
  classical
  let _ : Fintype F25 := Fintype.ofFinite F25
  rw [natCard_rationalPlaces_oddModel two_ne_zero_F25 squarefree_f_g1max
      instFactOddNatDegreeFG1Max.out (adjoin_hyperellipticY fG1max) (hyperellipticY_sq fG1max),
    natCard_affineSolutions_eq_sum two_ne_zero_F25 fG1max]
  have hev (x : F25) : fG1max.eval x = x ^ 3 + 1 := by simp [f_g1max_def]
  simp_rw [hev]
  have ha0 : a25 ≠ 0 := fun h0 ↦ by
    have h := a25_cube; rw [h0, zero_pow (by decide)] at h; exact zero_ne_one h
  set a := a25; set n := n25; let ζ : F25 := a * n ^ 3
  have ha2 := a25_sq; have ha3 := a25_cube; have h50 := f5_0
  have hn2 := n25_sq; have hn4 := n25_pow_four; have hn8 := n25_pow_eight
  have hζ0 : ζ ≠ 0 := mul_ne_zero ha0 (pow_ne_zero 3 n25_ne_zero)
  have hζ3 : ζ ^ 3 = n := by dsimp [ζ]; linear_combination n ^ 9 * ha3 + n * hn8
  have hζ24 : ζ ^ 24 = 1 := by rw [show ζ ^ 24 = (ζ ^ 3) ^ 8 by ring, hζ3, hn8]
  have hζ12 : ζ ^ 12 ≠ 1 := fun h ↦ two_ne_zero_F25 (by
    rw [show ζ ^ 12 = (ζ ^ 3) ^ 4 by ring, hζ3, hn4] at h; linear_combination -h)
  have hζ8 : ζ ^ 8 ≠ 1 := fun h ↦ one_ne_zero (α := F25) (by
    have h8 : ζ ^ 8 = -a - 1 := by
      dsimp [ζ]; linear_combination (a ^ 3 + 1) * a ^ 2 * n ^ 24 * ha3 +
        a ^ 2 * (n ^ 16 + n ^ 8 + 1) * hn8 + ha2
    rw [h8] at h; linear_combination 2 * (a - 1) * h + 2 * ha2 - h50)
  have hord : orderOf ζ = 3 * 8 := orderOf_eq_of_pow_eq_one (by decide) hζ24 hζ12 hζ8 (by decide)
  have hcard : Fintype.card F25 = 3 * 8 + 1 := by rw [← Nat.card_eq_fintype_card, natCard_F25]
  let w : Fin 8 → ℕ := ![2, 2, 2, 0, 1, 2, 2, 0]
  have hw (j : Fin 8) : sqCountWeight ((ζ ^ 3) ^ (j : ℕ) + 1) = w j := by
    rw [hζ3]; fin_cases j
    · exact sqCountWeight_of_sq n25_ne_zero (by rw [pow_zero, hn2]; norm_num)
    · refine sqCountWeight_of_sq (mul_ne_zero (mul_ne_zero two_ne_zero_F25 ha0) n25_ne_zero) ?_
      rw [pow_one]; linear_combination n25_def - 4 * a ^ 2 * hn2 - 8 * ha2 + (2 * a + 2) * h50
    · exact sqCountWeight_of_sq (mul_ne_zero two_ne_zero_F25 n25_ne_zero)
        (by dsimp only; linear_combination -3 * hn2 - h50)
    · refine sqCountWeight_of_pow_eq_neg_one two_ne_zero_F25 (m := 12) (by rw [natCard_F25]) ?_
      rw [show n ^ 3 + 1 = a * n by
        linear_combination n * hn2 + (2 - a) * n25_def - 2 * ha2 + (a + 1) * h50]
      linear_combination (a ^ 9 + a ^ 6 + a ^ 3 + 1) * n ^ 12 * ha3 + (n ^ 8 - n ^ 4 + 1) * hn4
    · rw [show n ^ 4 + 1 = 0 by linear_combination hn4, sqCountWeight_zero]; rfl
    · refine sqCountWeight_of_sq
        (mul_ne_zero (mul_ne_zero two_ne_zero_F25 (pow_ne_zero 2 ha0)) n25_ne_zero) ?_
      dsimp only
      linear_combination n * hn4 - n25_def - 4 * a ^ 4 * hn2 - 8 * a * ha3 - 2 * a * h50
    · exact sqCountWeight_of_sq two_ne_zero_F25
        (by dsimp only; linear_combination n ^ 2 * hn4 - hn2 - h50)
    · refine sqCountWeight_of_pow_eq_neg_one two_ne_zero_F25 (m := 12) (by rw [natCard_F25]) ?_
      rw [show n ^ 7 + 1 = -a ^ 2 * n by linear_combination n ^ 3 * hn4 - n * hn2 +
        (a ^ 2 - 2) * n25_def + 2 * ha3 + ha2 - a * h50]
      linear_combination (a ^ 21 + a ^ 18 + a ^ 15 + a ^ 12 + a ^ 9 + a ^ 6 + a ^ 3 + 1) *
        n ^ 12 * ha3 + (n ^ 8 - n ^ 4 + 1) * hn4
  rw [sum_sqCountWeight_pow_add_one (by decide) (by decide) hζ0 hcard hord w hw,
    (by decide : (∑ i : Fin (3 * 8), w ⟨(i : ℕ) % 8, Nat.mod_lt _ (by decide)⟩) = 33)]
theorem f_g1max_attains_serreBound :
    Nat.card {P : Place F25 (HyperellipticFF fG1max) | P.degree = 1} =
      FunctionField.serreBound (Nat.card F25) (genus F25 (HyperellipticFF fG1max)) := by
  rw [natCard_rationalPlaces_f_g1max, natCard_F25, genus_f_g1max,
    show (25 : ℕ) = 5 ^ 2 by rfl, FunctionField.serreBound_sq]; rfl

/-- Direct proof that over `𝔽_25`, the maximal elliptic curve `y² = x³ + 1` admits no quadratic
point `(α, b)` with `α ∈ k₂ \ 𝔽_25` and `b ∈ 𝔽_25` (`α^72 = 1` vs `gcd(72, 624) = 24`). -/
theorem no_rational_beta_f_g1max_quad {k₂ : Type*} [Field k₂] [Algebra F25 k₂]
    (hfin : Module.finrank F25 k₂ = 2) (α : k₂) (hα : α ∉ Set.range (algebraMap F25 k₂))
    (b : F25) : aeval α fG1max ≠ algebraMap F25 k₂ (b ^ 2) := by
  intro heq; rw [f_g1max_def, map_add, map_pow, aeval_X, map_one] at heq
  have hc : α ^ 3 = algebraMap F25 k₂ (b ^ 2 - 1) := by
    rw [map_sub, map_one]; linear_combination heq
  by_cases hc0 : b ^ 2 - 1 = 0
  · rw [hc0, map_zero] at hc
    exact hα ⟨0, (map_zero _).trans ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp hc).symm⟩
  · let _ : Fintype F25 := Fintype.ofFinite F25
    have hpow := FiniteField.pow_card (b ^ 2 - 1)
    rw [show Fintype.card F25 = 24 + 1 by rw [← Nat.card_eq_fintype_card, natCard_F25],
      pow_succ] at hpow
    have hc24 : (b ^ 2 - 1) ^ 24 = 1 := mul_right_cancel₀ hc0 (hpow.trans (one_mul _).symm)
    have hα72 : α ^ 72 = 1 := by
      rw [show α ^ 72 = (α ^ 3) ^ 24 by ring, hc, ← map_pow, hc24, map_one]
    have hα0 : α ≠ 0 := fun h0 ↦ by rw [h0, zero_pow (by decide)] at hα72; exact zero_ne_one hα72
    have hα625 : α ^ 625 = α := by
      have hsq := pow_card_sq_eq_self hfin α; rwa [natCard_F25, ← pow_mul] at hsq
    have hα624 : α ^ 624 = 1 := mul_right_cancel₀ hα0 (by rw [← pow_succ, hα625, one_mul])
    have hα24 : α ^ 24 = 1 := by
      calc α ^ 24 = α ^ 24 * α ^ 624 := by rw [hα624, mul_one]
        _ = (α ^ 72) ^ 9 := by ring
        _ = 1 := by rw [hα72, one_pow]
    exact hα ((pow_card_eq_self_iff α).mp (by
      rw [natCard_F25, show (25 : ℕ) = 24 + 1 by rfl, pow_succ, hα24, one_mul]))
/-- Specialization to `𝔽_625`: no `α ∈ 𝔽_625 \ 𝔽_25` and `b ∈ 𝔽_25` satisfy `α³ + 1 = b²`. -/
theorem no_rational_beta_f_g1max :
    ¬ ∃ (α : F625) (b : F25),
      α ∉ Set.range (algebraMap F25 F625) ∧ α ^ 3 + 1 = algebraMap F25 F625 (b ^ 2) := by
  rintro ⟨α, b, hα, heq⟩
  exact no_rational_beta_f_g1max_quad finrank_F625 α hα b (by simpa [f_g1max_def] using heq)

end F25EllipticModel

/-! ### Section 5: Maximal Genus-Two Curve `y² = x⁵ + 1` over `𝔽_81` -/

section F81GenusTwoModel

/-- Defining polynomial `X⁴ - X³ - 1 ∈ 𝔽_3[X]` of `𝔽_81`. -/
noncomputable def polyF81 : (ZMod 3)[X] := X ^ 4 - X ^ 3 - 1
theorem polyF81_def : polyF81 = X ^ 4 - X ^ 3 - 1 := by rfl
theorem irreducible_polyF81 : Irreducible polyF81 := by
  have hp_deg : polyF81.natDegree = 4 := by rw [polyF81_def]; compute_degree!
  have hp0 : polyF81 ≠ 0 := fun h0 ↦ by rw [h0, natDegree_zero] at hp_deg; omega
  have hno_root (c : ZMod 3) : polyF81.eval c ≠ 0 := by
    rw [polyF81_def]; simp only [eval_sub, eval_pow, eval_X, eval_one]; fin_cases c <;> decide
  have hnot_deg1 (r : (ZMod 3)[X]) (hr : r ∣ polyF81) (hr1 : r.natDegree = 1) : False := by
    rcases hr with ⟨s, hrs⟩; obtain ⟨c, hrc⟩ := exists_root_of_natDegree_eq_one hr1
    exact hno_root c (by rw [hrs, eval_mul, hrc, zero_mul])
  have heq2 {p : (ZMod 3)[X]} (hd : p.natDegree ≤ 2) :
      p = C (p.coeff 2) * X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := by
    ext (_ | _ | _ | n) <;> [simp; simp; simp;
      (rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp)]
  refine ⟨fun hu ↦ by have := natDegree_eq_zero_of_isUnit hu; omega, fun g q hgq ↦ ?_⟩
  by_contra hnu; push Not at hnu
  have hg0 : g ≠ 0 := fun h0 ↦ hp0 (by rw [hgq, h0, zero_mul])
  have hq0 : q ≠ 0 := fun h0 ↦ hp0 (by rw [hgq, h0, mul_zero])
  have hg_pos := natDegree_pos_of_ne_zero_of_not_isUnit hg0 hnu.1
  have hq_pos := natDegree_pos_of_ne_zero_of_not_isUnit hq0 hnu.2
  have hsum_deg : 4 = g.natDegree + q.natDegree :=
    hp_deg.symm.trans ((congrArg natDegree hgq).trans (natDegree_mul hg0 hq0))
  have hg_ne1 : g.natDegree ≠ 1 := hnot_deg1 g ⟨q, hgq⟩
  have hq_ne1 : q.natDegree ≠ 1 := hnot_deg1 q ⟨g, hgq.trans (mul_comm _ _)⟩
  have hg2 : g.natDegree = 2 := by omega
  have hq2 : q.natDegree = 2 := by omega
  set u := g.coeff 2; set a := g.coeff 1; set b := g.coeff 0
  set v := q.coeff 2; set c := q.coeff 1; set d := q.coeff 0
  have hexp : C (u * v) * X ^ 4 + C (u * c + v * a) * X ^ 3 + C (u * d + a * c + v * b) * X ^ 2 +
      C (a * d + b * c) * X + C (b * d) = C 1 * X ^ 4 - C 1 * X ^ 3 - C 1 := by
    rw [C_1, one_mul, one_mul, ← polyF81_def, hgq, heq2 hg2.le, heq2 hq2.le]
    simp only [C_add, C_mul]; ring
  have hcf (k : ℕ) := congrArg (fun p ↦ p.coeff k) hexp
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C] at hcf
  have huv : u * v = 1 := by simpa using hcf 4
  have hc0 : b * d = -1 := by simpa using hcf 0
  have hc1 : a * d + b * c = 0 := by simpa using hcf 1
  have hc2 : u * d + a * c + v * b = 0 := by simpa using hcf 2
  have hc3 : u * c + v * a = -1 := by simpa using hcf 3
  have hv : v = u := (by decide : ∀ x y : ZMod 3, x * y = 1 → y = x) u v huv
  rw [hv] at huv hc2 hc3
  exact (by decide : ∀ s : Bool, ∀ x y z w : ZMod 3,
      ¬ (y * w = -1 ∧ x * w + y * z = 0 ∧
        (if s then 1 else -1) * w + x * z + (if s then 1 else -1) * y = 0 ∧
        (if s then 1 else -1) * z + (if s then 1 else -1) * x = -1))
    (u == 1) a b c d (by
      have hu1 : (if (u == 1) then (1 : ZMod 3) else -1) = u :=
        (by decide : ∀ x : ZMod 3, x * x = 1 → (if (x == 1) then 1 else -1) = x) u huv
      rw [hu1]; exact ⟨hc0, hc1, hc2, hc3⟩)
instance instFactIrreduciblePolyF81 : Fact (Irreducible polyF81) := ⟨irreducible_polyF81⟩
/-- Ground field `𝔽_81 = 𝔽_3[θ] / (θ⁴ - θ³ - 1)`. -/
noncomputable abbrev F81 : Type := AdjoinRoot polyF81
instance instFiniteF81 : Finite F81 := adjoinRoot_finite
/-- Canonical generator `θ` of `𝔽_81` satisfying `θ⁴ = θ³ + 1`. -/
noncomputable def θ81 : F81 := AdjoinRoot.root polyF81
theorem θ81_def : (θ81 : F81) = AdjoinRoot.root polyF81 := by rfl
@[simp] theorem θ81_pow_four : (θ81 : F81) ^ 4 = θ81 ^ 3 + 1 := by
  have h := aeval_eq_zero_of_eq_root θ81_def polyF81_def
  rw [map_sub, map_sub, map_pow, map_pow, aeval_X, map_one] at h; linear_combination h
private theorem f3_0 : (3 : F81) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 3) F81) 3, (by decide : (3 : ZMod 3) = 0), map_zero]
theorem two_ne_zero_F81 : (2 : F81) ≠ 0 := by
  rw [← map_ofNat (algebraMap (ZMod 3) F81) 2]; exact (_root_.map_ne_zero _).mpr two_ne_zero_zmod3
theorem finrank_F81 : Module.finrank (ZMod 3) F81 = 4 :=
  finrank_adjoinRoot_eq polyF81_def (by compute_degree!)
theorem natCard_F81 : Nat.card F81 = 81 := card_adjoinRoot_zmod finrank_F81 rfl
private theorem θ81_pow_reductions :
    θ81 ^ 5 = θ81 ^ 3 + θ81 + 1 ∧ θ81 ^ 10 = -θ81 ^ 3 - θ81 ^ 2 + 1 ∧
      θ81 ^ 16 = -θ81 ^ 2 + θ81 - 1 ∧ θ81 ^ 20 = -θ81 ^ 3 - θ81 ^ 2 - 1 ∧
      θ81 ^ 25 = θ81 ^ 2 - 1 ∧ θ81 ^ 30 = θ81 ^ 3 + θ81 ^ 2 ∧ θ81 ^ 40 = -1 ∧
      θ81 ^ 50 = θ81 ^ 3 + θ81 ^ 2 - 1 ∧ θ81 ^ 51 = -θ81 ^ 3 - θ81 + 1 ∧
      θ81 ^ 68 = -θ81 - 1 ∧ θ81 ^ 70 = -θ81 ^ 3 - θ81 ^ 2 := by
  set t := θ81; have h4 := θ81_pow_four; have h3_0 := f3_0
  have h5 : t ^ 5 = t ^ 3 + t + 1 := by linear_combination (t + 1) * h4
  have h6 : t ^ 6 = t ^ 3 + t ^ 2 + t + 1 := by linear_combination t * h5 + h4
  have h8 : t ^ 8 = t ^ 2 + t - 1 := by
    linear_combination (t ^ 4 + t ^ 3 + 1) * h4 + h6 + (t ^ 3 + 1) * h3_0
  have h10 : t ^ 10 = -t ^ 3 - t ^ 2 + 1 := by linear_combination t ^ 2 * h8 + h4 + t ^ 3 * h3_0
  have h16 : t ^ 16 = -t ^ 2 + t - 1 := by
    linear_combination (t ^ 8 + t ^ 2 + t - 1) * h8 + h4 + (t ^ 3 - t + 1) * h3_0
  have h20 : t ^ 20 = -t ^ 3 - t ^ 2 - 1 := by
    linear_combination t ^ 16 * h4 + (t ^ 3 + 1) * h16 - h5 + h4
  have h25 : t ^ 25 = t ^ 2 - 1 := by
    linear_combination t ^ 20 * h5 + (t ^ 3 + t + 1) * h20 - h6 - h5 - h4 -
      (2 * t ^ 3 + t ^ 2 + t + 1) * h3_0
  have h30 : t ^ 30 = t ^ 3 + t ^ 2 := by
    linear_combination t ^ 20 * h10 + (-t ^ 3 - t ^ 2 + 1) * h20 + h6 + 2 * h5 + h4 +
      (t ^ 3 + t + 1) * h3_0
  have h40 : t ^ 40 = -1 := by
    linear_combination (t ^ 20 - t ^ 3 - t ^ 2 - 1) * h20 + h6 + 2 * h5 + h4 +
      (2 * t ^ 3 + t ^ 2 + t + 2) * h3_0
  have h50 : t ^ 50 = t ^ 3 + t ^ 2 - 1 := by linear_combination t ^ 10 * h40 - h10
  have h51 : t ^ 51 = -t ^ 3 - t + 1 := by linear_combination t * h50 + h4 + t ^ 3 * h3_0
  have h68 : t ^ 68 = -t - 1 := by
    linear_combination t ^ 28 * h40 - t ^ 8 * h20 + (t ^ 3 + t ^ 2 + 1) * h8 + h5 + 2 * h4 +
      (t ^ 3 + t + 1) * h3_0
  have h70 : t ^ 70 = -t ^ 3 - t ^ 2 := by linear_combination t ^ 30 * h40 - h30
  exact ⟨h5, h10, h16, h20, h25, h30, h40, h50, h51, h68, h70⟩
theorem θ81_pow_forty : (θ81 : F81) ^ 40 = -1 := θ81_pow_reductions.2.2.2.2.2.2.1
theorem θ81_pow_eighty : (θ81 : F81) ^ 80 = 1 := by
  linear_combination (θ81 ^ 40 - 1) * θ81_pow_forty
theorem θ81_ne_zero : (θ81 : F81) ≠ 0 := fun h0 ↦ by
  have := θ81_pow_eighty; rw [h0, zero_pow (by decide)] at this; exact zero_ne_one this
/-- Defining polynomial `f(X) = X⁵ + 1 ∈ 𝔽_81[X]` of the maximal genus-two curve over `𝔽_81`. -/
noncomputable def fG2max : F81[X] := X ^ 5 + 1
theorem f_g2max_def : fG2max = X ^ 5 + 1 := by rfl
@[simp] theorem natDegree_f_g2max : fG2max.natDegree = 5 := by rw [f_g2max_def]; compute_degree!
instance instFactOddNatDegreeFG2Max : Fact (Odd fG2max.natDegree) := ⟨⟨2, natDegree_f_g2max⟩⟩
theorem squarefree_f_g2max : Squarefree fG2max := by
  rw [f_g2max_def]; refine squarefree_X_pow_add_one 5 (by decide) ?_
  rw [show ((5 : ℕ) : F81) = 2 by push_cast; linear_combination f3_0]; exact two_ne_zero_F81
theorem genus_f_g2max : genus F81 (HyperellipticFF fG2max) = 2 :=
  genus_hyperellipticFF two_ne_zero_F81 squarefree_f_g2max natDegree_f_g2max
/-- Irreducible quadratic polynomial `X² - θ^68 X + θ^30 ∈ 𝔽_81[X]` defining `𝔽_6561`. -/
noncomputable def φG2max : F81[X] := X ^ 2 - C (θ81 ^ 68) * X + C (θ81 ^ 30)
theorem φ_g2max_def : (φG2max : F81[X]) = X ^ 2 - C (θ81 ^ 68) * X + C (θ81 ^ 30) := by rfl
theorem irreducible_φ_g2max : Irreducible φG2max := by
  obtain ⟨-, -, -, -, -, h30, h40, -, h51, h68, -⟩ := θ81_pow_reductions
  refine irreducible_of_eq_quad (b := -(θ81 ^ 68)) (c := θ81 ^ 30)
    (by rw [φ_g2max_def]; simp [sub_eq_add_neg])
    (not_isSquare_of_pow_eq_neg_one two_ne_zero_F81 (m := 40) (by rw [natCard_F81]) ?_)
  have hd : (-(θ81 ^ 68)) ^ 2 - 4 * θ81 ^ 30 = θ81 ^ 51 := by
    linear_combination (θ81 ^ 68 - θ81 - 1) * h68 - 4 * h30 - h51 -
      (θ81 ^ 3 + θ81 ^ 2 - θ81) * f3_0
  rw [hd, show (θ81 ^ 51) ^ 40 = (θ81 ^ 40) ^ 51 by ring, h40]; norm_num
instance instFactIrreduciblePhiG2Max : Fact (Irreducible φG2max) := ⟨irreducible_φ_g2max⟩
/-- Quadratic extension `𝔽_6561 = 𝔽_81[α] / (φG2max(α))`. -/
noncomputable abbrev F6561 : Type := AdjoinRoot φG2max
instance instFiniteF6561 : Finite F6561 := adjoinRoot_finite
/-- Canonical generator `α ∈ 𝔽_6561 \ 𝔽_81` with minimal polynomial `φG2max`. -/
noncomputable def αG2max : F6561 := AdjoinRoot.root φG2max
theorem α_g2max_def : (αG2max : F6561) = AdjoinRoot.root φG2max := by rfl
theorem finrank_F6561 : Module.finrank F81 F6561 = 2 :=
  finrank_adjoinRoot_eq φ_g2max_def (natDegree_X_sq_sub_C_mul_X_add_C _ _)
theorem natCard_F6561 : Nat.card F6561 = 6561 := by
  rw [adjoinRoot_natCard finrank_F6561, natCard_F81]; rfl
theorem α_g2max_notMem_range : αG2max ∉ Set.range (algebraMap F81 F6561) :=
  α_g2max_def ▸ adjoinRoot_root_notMem_range finrank_F6561
/-- Linear interpolation polynomial `λ(X) = θ^50 X + θ^70 ∈ 𝔽_81[X]` for `βG2max`. -/
noncomputable def lamG2max : F81[X] := C (θ81 ^ 50) * X + C (θ81 ^ 70)
theorem lam_g2max_def : lamG2max = C (θ81 ^ 50) * X + C (θ81 ^ 70) := by rfl
/-- Quotient polynomial `h(X) = X³ + θ^68 X² + θ^51 X + θ^40 ∈ 𝔽_81[X]` with `f - λ² = φ h`. -/
noncomputable def hG2max : F81[X] :=
  X ^ 3 + C (θ81 ^ 68) * X ^ 2 + C (θ81 ^ 51) * X + C (θ81 ^ 40)
theorem h_g2max_def :
    hG2max = X ^ 3 + C (θ81 ^ 68) * X ^ 2 + C (θ81 ^ 51) * X + C (θ81 ^ 40) := by rfl
/-- Quadratic `y`-coordinate `β = θ^50 α + θ^70 ∈ 𝔽_6561 \ 𝔽_81` on `y² = X⁵ + 1`. -/
noncomputable def βG2max : F6561 := aeval αG2max lamG2max
theorem β_g2max_def : βG2max = aeval αG2max lamG2max := by rfl
theorem β_g2max_notMem_range : βG2max ∉ Set.range (algebraMap F81 F6561) := by
  rw [show βG2max = algebraMap F81 F6561 (θ81 ^ 50) * AdjoinRoot.root φG2max +
      algebraMap F81 F6561 (θ81 ^ 70) by simp [β_g2max_def, lam_g2max_def, α_g2max_def]]
  exact (adjoinRoot_linear_mem_range_iff finrank_F6561 _ _).not.mpr (pow_ne_zero 50 θ81_ne_zero)
theorem β_g2max_ne_zero : βG2max ≠ 0 := fun h0 ↦
  β_g2max_notMem_range ⟨0, (map_zero _).trans h0.symm⟩

theorem interpolation_f_g2max :
    βG2max ^ 2 = aeval αG2max fG2max ∧ aeval αG2max fG2max ≠ 0 ∧
      minpoly F81 αG2max = φG2max ∧ quadTrace finrank_F6561 αG2max = θ81 ^ 68 ∧
      quadNorm finrank_F6561 αG2max = θ81 ^ 30 ∧
      interpPoly finrank_F6561 α_g2max_notMem_range βG2max = lamG2max ∧
      quotientPoly finrank_F6561 α_g2max_notMem_range fG2max βG2max = hG2max := by
  set t := θ81; obtain ⟨-, -, -, h20, -, h30, h40, -, h51, h68, -⟩ := θ81_pow_reductions
  have h80 := θ81_pow_eighty
  have hc3 : t ^ 51 - (t ^ 68) ^ 2 + t ^ 30 = 0 := by
    linear_combination h51 - (t ^ 68 - t - 1) * h68 + h30 - t * f3_0
  have hc2 : t ^ 40 - t ^ 68 * t ^ 51 + t ^ 30 * t ^ 68 = -(t ^ 50) ^ 2 := by
    linear_combination h40 - t ^ 51 * h68 + (t + 1) * h51 + t ^ 30 * h68 - (t + 1) * h30 -
      2 * θ81_pow_four + t ^ 20 * h80 + h20 - (2 * t ^ 3 + t ^ 2 + 1) * f3_0
  have hc1 : -t ^ 68 * t ^ 40 + t ^ 30 * t ^ 51 = -(2 * t ^ 50 * t ^ 70) := by
    linear_combination -t ^ 68 * h40 + h68 + t * h80 + 2 * (t ^ 40 * h80 + h40) - f3_0
  have hc0 : t ^ 30 * t ^ 40 = 1 - (t ^ 70) ^ 2 := by
    linear_combination t ^ 30 * h40 - h30 + t ^ 60 * h80 + t ^ 20 * h40 - h20
  refine quadInterpolation_eq finrank_F6561 α_g2max_notMem_range β_g2max_ne_zero φ_g2max_def
    (by rw [← φ_g2max_def, α_g2max_def]; exact aeval_adjoinRoot_root φG2max)
    (by rw [lam_g2max_def]; exact natDegree_C_mul_X_add_C_le _ _) β_g2max_def.symm ?_
  rw [h_g2max_def, f_g2max_def, lam_g2max_def]
  calc (X ^ 2 - C (t ^ 68) * X + C (t ^ 30)) *
          (X ^ 3 + C (t ^ 68) * X ^ 2 + C (t ^ 51) * X + C (t ^ 40))
      = X ^ 5 + C (t ^ 51 - (t ^ 68) ^ 2 + t ^ 30) * X ^ 3 +
          C (t ^ 40 - t ^ 68 * t ^ 51 + t ^ 30 * t ^ 68) * X ^ 2 +
          C (-t ^ 68 * t ^ 40 + t ^ 30 * t ^ 51) * X + C (t ^ 30 * t ^ 40) := by
        simp only [C_add, C_sub, C_neg, C_mul, C_pow]; ring
    _ = X ^ 5 + C 0 * X ^ 3 + C (-((t ^ 50) ^ 2)) * X ^ 2 + C (-(2 * t ^ 50 * t ^ 70)) * X +
          C (1 - (t ^ 70) ^ 2) := by rw [hc3, hc2, hc1, hc0]
    _ = _ := by simp only [map_zero, C_neg, C_sub, C_pow, C_mul, C_1, C_ofNat]; ring

theorem natCard_rationalPlaces_f_g2max :
    Nat.card {P : Place F81 (HyperellipticFF fG2max) | P.degree = 1} = 118 := by
  classical
  let _ : Fintype F81 := Fintype.ofFinite F81
  set t := θ81; obtain ⟨h5, h10, h16, h20, h25, h30, h40, h50, h51, -, h70⟩ := θ81_pow_reductions
  rw [natCard_rationalPlaces_oddModel two_ne_zero_F81 squarefree_f_g2max
      instFactOddNatDegreeFG2Max.out (adjoin_hyperellipticY fG2max) (hyperellipticY_sq fG2max),
    natCard_affineSolutions_eq_sum two_ne_zero_F81 fG2max]
  have hev (x : F81) : fG2max.eval x = x ^ 5 + 1 := by simp [f_g2max_def]
  simp_rw [hev]
  have hθ40_ne : t ^ 40 ≠ 1 := fun h ↦ two_ne_zero_F81 (by rw [h40] at h; linear_combination -h)
  have hθ16_ne : t ^ 16 ≠ 1 := fun h ↦ mul_ne_zero two_ne_zero_F81 θ81_ne_zero
    (by rw [h16] at h; linear_combination -(t ^ 2 - 2) * h - θ81_pow_four + f3_0)
  have hord : orderOf t = 5 * 16 :=
    orderOf_eq_of_pow_eq_one (by decide) θ81_pow_eighty hθ40_ne hθ16_ne (by decide)
  have hcard81 : Fintype.card F81 = 5 * 16 + 1 := by rw [← Nat.card_eq_fintype_card, natCard_F81]
  have hfrob (v : F81) : sqCountWeight (v ^ 3 + 1) = sqCountWeight (v + 1) := by
    rw [show v ^ 3 + 1 = (v + 1) ^ 3 by linear_combination -(v ^ 2 + v) * f3_0]
    have h0_iff : (v + 1) ^ 3 = 0 ↔ v + 1 = 0 := pow_eq_zero_iff (by decide)
    have hsq_iff : IsSquare ((v + 1) ^ 3) ↔ IsSquare (v + 1) :=
      ⟨fun ⟨r, hr⟩ ↦ ⟨r ^ 27, by
        rw [← FiniteField.pow_card (v + 1),
          show Fintype.card F81 = 3 * 27 by rw [← Nat.card_eq_fintype_card, natCard_F81],
          pow_mul, hr, mul_pow]⟩, fun ⟨r, hr⟩ ↦ ⟨r ^ 3, by rw [hr]; ring⟩⟩
    by_cases hz : v + 1 = 0 <;> by_cases hs : IsSquare (v + 1) <;>
      simp [sqCountWeight, hz, h0_iff, hs, hsq_iff]
  set u : F81 := t ^ 5
  have hu16 : u ^ 16 = 1 := by
    dsimp [u]; rw [show (t ^ 5) ^ 16 = t ^ 80 by ring]; exact θ81_pow_eighty
  have hfrob_mod (k : ℕ) :
      sqCountWeight (u ^ ((3 * k) % 16) + 1) = sqCountWeight (u ^ k + 1) := by
    have hk := pow_mul_eq_pow_mod (d := 1) (r := 16) (by simpa using hu16) (3 * k)
    simp only [pow_one] at hk; rw [← hk, mul_comm 3 k, pow_mul, hfrob]
  have hj0 := sqCountWeight_of_sq (c := u ^ 0 + 1) (pow_ne_zero 20 θ81_ne_zero)
    (by rw [pow_zero]; linear_combination -h40 + f3_0)
  have hj1 : sqCountWeight (u ^ 1 + 1) = 0 :=
    sqCountWeight_of_pow_eq_neg_one two_ne_zero_F81 (m := 40) (by rw [natCard_F81]) (by
      rw [show u ^ 1 + 1 = t ^ 11 by dsimp [u]; linear_combination h5 + t ^ 11 * θ81_pow_eighty -
        t ^ 51 * h40 + h51 + f3_0, show (t ^ 11) ^ 40 = (t ^ 40) ^ 11 by ring, h40]; norm_num)
  have hj2 := sqCountWeight_of_sq (c := u ^ 2 + 1) (pow_ne_zero 10 θ81_ne_zero)
    (by dsimp [u]; linear_combination h10 - h20 + f3_0)
  have hj4 := sqCountWeight_of_sq (c := u ^ 4 + 1) (pow_ne_zero 35 θ81_ne_zero)
    (by dsimp [u]; linear_combination h20 - h70)
  have hj5 := sqCountWeight_of_sq (c := u ^ 5 + 1) θ81_ne_zero
    (by dsimp [u]; linear_combination h25)
  have hj8 : sqCountWeight (u ^ 8 + 1) = 1 := by
    rw [show u ^ 8 + 1 = 0 by dsimp [u]; linear_combination h40, sqCountWeight_zero]
  have hj10 := sqCountWeight_of_sq (c := u ^ 10 + 1) (pow_ne_zero 15 θ81_ne_zero)
    (by dsimp [u]; linear_combination h50 - h30)
  have hj3 := (hfrob_mod 1).trans hj1; have hj9 := (hfrob_mod 3).trans hj3
  have hj15 := (hfrob_mod 5).trans hj5; have hj13 := (hfrob_mod 15).trans hj15
  let w : Fin 16 → ℕ := ![2, 0, 2, 0, 2, 2, 2, 2, 1, 0, 2, 0, 2, 2, 2, 2]
  have hw (j : Fin 16) : sqCountWeight (u ^ (j : ℕ) + 1) = w j := by
    fin_cases j
    exacts [hj0, hj1, hj2, hj3, hj4, hj5, (hfrob_mod 2).trans hj2, (hfrob_mod 13).trans hj13,
      hj8, hj9, hj10, (hfrob_mod 9).trans hj9, (hfrob_mod 4).trans hj4, hj13,
      (hfrob_mod 10).trans hj10, hj15]
  rw [sum_sqCountWeight_pow_add_one (by decide) (by decide) θ81_ne_zero hcard81 hord w hw,
    (by decide : (∑ i : Fin (5 * 16), w ⟨(i : ℕ) % 16, Nat.mod_lt _ (by decide)⟩) = 115)]
theorem f_g2max_attains_serreBound :
    Nat.card {P : Place F81 (HyperellipticFF fG2max) | P.degree = 1} =
      FunctionField.serreBound (Nat.card F81) (genus F81 (HyperellipticFF fG2max)) := by
  rw [natCard_rationalPlaces_f_g2max, natCard_F81, genus_f_g2max,
    show (81 : ℕ) = 9 ^ 2 by rfl, FunctionField.serreBound_sq]; rfl

end F81GenusTwoModel

attribute [nolint defsWithUnderscore] hyperellipticPoly HyperellipticFF hyperellipticY
  degreeOnePlaceEquivOptionAffinePoint polyF9Trig F9Trig αF3trig fF3trig βF3trig polyF9Tet F9Tet
  αF3tet fF3tet βF3tet fG4 βG4 polyF25 F25 a25 n25 polyF625 F625 b625 fG1max αG1max φG1max
  lamG1max hG1max βG1max polyF81 F81 θ81 fG2max φG2max F6561 αG2max lamG2max hG2max βG2max
end Papers.arxiv_2609_22557
