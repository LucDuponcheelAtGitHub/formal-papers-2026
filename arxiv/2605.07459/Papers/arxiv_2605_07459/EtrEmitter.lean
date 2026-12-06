module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Krishnendu Chatterjee, Alipasha
   Montaseri, Ali Shafiee, "On the Complexity of Discounted Robust MDPs with $L_p$ Uncertainty
   Sets", arXiv:2605.07459, https://arxiv.org/abs/2605.07459. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07459.LpGadget
public import CslibFrontier.Logics.RealArithmetic.Encoding

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import Mathlib.Data.List.GetD

/-!
# Polynomial-Time Instance Validator and $\exists\mathbb{R}$ Token-Stream Emitter

This module implements the computational half of Appendix C.3 (`appendix/appendix_theorem3.tex`,
lines 360–466) of `arXiv:2605.07459`:

* `ratListSumEqOne` and `checkIsValid`: polynomial-time structural validator deciding
  `DiscRMCLpInstance.IsValid` with exact rational row-sum verification via denominator products.
* `numETRVariables`, `emitValidFormulaTokens`, and `discRMCLpToETR`: polynomial-time constructor
  emitting the integer-polynomial ETR prefix-token stream for the combined Bellman + KKT system `Σ`
  and threshold inequality `v*(s_0) ≥ λ`.
* `computableInPolyTime_discRMCLpToETR`: multi-tape Turing machine polynomial-time certificate for
  `discRMCLpToETR p γ`.
-/

public section

namespace Papers.arxiv_2605_07459

open Cslib.Logic.RealArithmetic Finset Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Polynomial-Time Rational Row-Sum and Instance-Validity Verifier (`checkIsValid`) -/

private def ratListDenomProd (l : List ℚ) : ℤ :=
  (l.map fun q ↦ (q.den : ℤ)).prod

private def ratListScaledSum (l : List ℚ) (D : ℤ) : ℤ :=
  (l.map fun q ↦ q.num * ((D.natAbs / q.den : ℕ) : ℤ)).sum

/-- Exact polynomial-time check whether a list of rationals sums to `1`, clearing denominators via
the integer product of denominators. -/
def ratListSumEqOne (l : List ℚ) : Bool :=
  let D := ratListDenomProd l
  decide (ratListScaledSum l D = D)

private lemma ratListDenomProd_pos (l : List ℚ) : 0 < ratListDenomProd l := by
  unfold ratListDenomProd
  induction l with
  | nil => simp
  | cons q rest ih =>
    simp only [List.map_cons, List.prod_cons]
    exact mul_pos (Nat.cast_pos.mpr q.den_pos) ih

private lemma ratListScaledSum_cast_eq (l : List ℚ) (D : ℤ) (hD : 0 ≤ D)
    (hdvd : ∀ q ∈ l, (q.den : ℤ) ∣ D) :
    (ratListScaledSum l D : ℚ) = l.sum * (D : ℚ) := by
  unfold ratListScaledSum
  induction l with
  | nil => simp
  | cons q rest ih =>
    simp only [List.map_cons, List.sum_cons, Int.cast_add]
    have hq_dvd : (q.den : ℤ) ∣ D := hdvd q (List.mem_cons_self ..)
    have hnat_dvd : q.den ∣ D.natAbs := by
      have habs := Int.natAbs_dvd_natAbs.mpr hq_dvd
      simpa only [Int.natAbs_natCast] using habs
    have hmul_nat : (D.natAbs / q.den) * q.den = D.natAbs := Nat.div_mul_cancel hnat_dvd
    have hD_cast : ((D.natAbs : ℤ) : ℚ) = (D : ℚ) := by
      rw [Int.natAbs_of_nonneg hD]
    have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_pos.ne'
    have hterm : (((q.num * ((D.natAbs / q.den : ℕ) : ℤ) : ℤ) : ℚ)) = q * (D : ℚ) := by
      have hdiv_mul : (((D.natAbs / q.den : ℕ) : ℚ)) * (q.den : ℚ) = (D : ℚ) := by
        rw [← Nat.cast_mul, hmul_nat, ← Int.cast_natCast, hD_cast]
      calc
        (((q.num * ((D.natAbs / q.den : ℕ) : ℤ) : ℤ) : ℚ))
          = (q.num : ℚ) * (((D.natAbs / q.den : ℕ) : ℚ)) := by
              rw [Int.cast_mul, Int.cast_natCast]
        _ = ((q.num : ℚ) / (q.den : ℚ)) * ((((D.natAbs / q.den : ℕ) : ℚ)) * (q.den : ℚ)) := by
            field_simp [hden_ne]
        _ = q * (D : ℚ) := by rw [Rat.num_div_den q, hdiv_mul]
    rw [hterm, ih (fun r hr ↦ hdvd r (List.mem_cons_of_mem _ hr)), add_mul]

/-- Exact equivalence between `ratListSumEqOne l = true` and `l.sum = 1`. -/
theorem ratListSumEqOne_eq_true_iff (l : List ℚ) : ratListSumEqOne l = true ↔ l.sum = 1 := by
  unfold ratListSumEqOne
  dsimp only
  set D := ratListDenomProd l
  have hD_pos : 0 < D := ratListDenomProd_pos l
  have hD_q_ne : (D : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hD_pos.ne'
  have hdvd : ∀ q ∈ l, (q.den : ℤ) ∣ D := fun q hq ↦
    List.dvd_prod (List.mem_map_of_mem (f := fun r : ℚ ↦ (r.den : ℤ)) hq)
  have hcast := ratListScaledSum_cast_eq l D hD_pos.le hdvd
  rw [decide_eq_true_eq]
  constructor
  · intro heq
    have hq_eq : (ratListScaledSum l D : ℚ) = 1 * (D : ℚ) := by rw [heq, one_mul]
    rw [hcast] at hq_eq
    exact mul_right_cancel₀ hD_q_ne hq_eq
  · intro hsum1
    have hq_eq : (ratListScaledSum l D : ℚ) = (D : ℚ) := by rw [hcast, hsum1, one_mul]
    exact_mod_cast hq_eq

/-- Polynomial-time Turing machine certificate for `ratListSumEqOne`. -/
theorem computableInPolyTime_ratListSumEqOne :
    ComputableInPolyTime ratListSumEqOne (encList encRat) encBool := by
  have hD : ComputableInPolyTime ratListDenomProd (encList encRat) encIntBin :=
    intBin_prod.comp
      (mapWith ((intBin_natCast.comp rat_den).comp (snd encBool encRat)) (const true) id')
  have hterms : ComputableInPolyTime
      (fun l : List ℚ ↦ l.map fun q ↦ q.num * (((ratListDenomProd l).natAbs / q.den : ℕ) : ℤ))
      (encList encRat) (encList encIntBin) := by
    refine mapWithInput id' ?_
    have hl := fst (encList encRat) encRat
    have hq := snd (encList encRat) encRat
    exact intBin_mul' (rat_num.comp hq)
      (intBin_natCast.comp (binary_div' (intBin_natAbs.comp (hD.comp hl)) (rat_den.comp hq)))
  exact (intBin_sum.comp hterms).decide_eq' hD

/-- Polynomial-time structural validity check for `DiscRMCLpInstance`. -/
def checkIsValid (x : DiscRMCLpInstance) : Bool :=
  let N := x.costs.length
  decide (0 < x.numStates) &&
    decide (N = x.numStates) &&
    decide (x.succs.length = N) &&
    decide (x.nominal.length = N) &&
    decide (x.radii.length = N) &&
    decide (x.queryState < x.numStates) &&
    ((List.range N).all fun s ↦ (x.succs.getD s []).all fun t ↦ decide (t < x.numStates)) &&
    ((List.range N).all fun s ↦ decide ((x.nominal.getD s []).length = N)) &&
    ((List.range N).all fun s ↦
      (List.range N).all fun t ↦ decide (0 ≤ (x.nominal.getD s []).getD t 0)) &&
    ((List.range N).all fun s ↦
      (List.range N).all fun t ↦
        ((x.succs.getD s []).any fun u ↦ decide (u = t)) ||
          decide ((x.nominal.getD s []).getD t 0 = 0)) &&
    ((List.range N).all fun s ↦
      ratListSumEqOne ((List.range N).map fun t ↦ (x.nominal.getD s []).getD t 0)) &&
    ((List.range N).all fun s ↦ decide (0 ≤ x.radii.getD s 0))

/-- Exact equivalence between `checkIsValid x = true` and `x.IsValid`. -/
theorem checkIsValid_eq_true_iff (x : DiscRMCLpInstance) :
    checkIsValid x = true ↔ x.IsValid := by
  unfold checkIsValid
  dsimp only
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range, decide_eq_true_eq, ratListSumEqOne_eq_true_iff]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩
    refine
      { numStates_pos := h1
        costs_len := h2
        succs_len := h3.trans h2
        nominal_len := h4.trans h2
        radii_len := h5.trans h2
        query_lt := h6
        succ_lt := fun s hs t ht ↦ h7 s (h2.symm ▸ hs) t ht
        nominal_row_len := fun s hs ↦ (h8 s (h2.symm ▸ hs)).trans h2
        nominal_nonneg := fun s hs t ht ↦ h9 s (h2.symm ▸ hs) t (h2.symm ▸ ht)
        nominal_supp := fun s hs t ht hnot ↦ by
          rcases h10 s (h2.symm ▸ hs) t (h2.symm ▸ ht) with ⟨u, hu, rfl⟩ | h0
          · exact False.elim (hnot hu)
          · exact h0
        nominal_sum := fun s hs ↦ by
          have hs' := h11 s (h2.symm ▸ hs)
          rwa [h2] at hs'
        radii_nonneg := fun s hs ↦ h12 s (h2.symm ▸ hs) }
  · intro hv
    have hN : x.costs.length = x.numStates := hv.costs_len
    refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv.numStates_pos, hN⟩, hv.succs_len.trans hN.symm⟩,
      hv.nominal_len.trans hN.symm⟩, hv.radii_len.trans hN.symm⟩, hv.query_lt⟩, ?_⟩, ?_⟩, ?_⟩,
      ?_⟩, ?_⟩, ?_⟩
    · intro s hs t ht; exact hv.succ_lt s (hN ▸ hs) t ht
    · intro s hs; exact (hv.nominal_row_len s (hN ▸ hs)).trans hN.symm
    · intro s hs t ht; exact hv.nominal_nonneg s (hN ▸ hs) t (hN ▸ ht)
    · intro s hs t ht
      by_cases hmem : t ∈ x.succs.getD s []
      · exact Or.inl ⟨t, hmem, rfl⟩
      · exact Or.inr (hv.nominal_supp s (hN ▸ hs) t (hN ▸ ht) hmem)
    · intro s hs
      rw [hN]
      exact hv.nominal_sum s (hN ▸ hs)
    · intro s hs; exact hv.radii_nonneg s (hN ▸ hs)

private lemma poly_range {γ : Type} {encIn : γ ↪ List Bool} {f : γ → ℕ}
    (hf : ComputableInPolyTime f encIn encUnary) :
    ComputableInPolyTime (fun x ↦ List.range (f x)) encIn (encList encUnary) :=
  range.comp hf

private lemma poly_costsLen :
    ComputableInPolyTime (fun x : DiscRMCLpInstance ↦ x.costs.length) encDiscRMCLp encUnary :=
  (length_list encRat).comp (encDiscRMCLp_costs_polyTime id')

private lemma poly_costsLen1 :
    ComputableInPolyTime (fun p : DiscRMCLpInstance × ℕ ↦ p.1.costs.length)
      (encPair encDiscRMCLp encUnary) encUnary :=
  poly_costsLen.comp (fst encDiscRMCLp encUnary)

private lemma poly_succRow1 :
    ComputableInPolyTime (fun p : DiscRMCLpInstance × ℕ ↦ p.1.succs.getD p.2 [])
      (encPair encDiscRMCLp encUnary) (encList encNat) :=
  listGetDWithInput ((encDiscRMCLp_succs_polyTime id').comp (fst encDiscRMCLp encUnary))
    (snd encDiscRMCLp encUnary) []

private lemma poly_nomRow1 :
    ComputableInPolyTime (fun p : DiscRMCLpInstance × ℕ ↦ p.1.nominal.getD p.2 [])
      (encPair encDiscRMCLp encUnary) (encList encRat) :=
  listGetDWithInput ((encDiscRMCLp_nominal_polyTime id').comp (fst encDiscRMCLp encUnary))
    (snd encDiscRMCLp encUnary) []

private lemma poly_nomEntry2 :
    ComputableInPolyTime
      (fun q : (DiscRMCLpInstance × ℕ) × ℕ ↦ (q.1.1.nominal.getD q.1.2 []).getD q.2 0)
      (encPair (encPair encDiscRMCLp encUnary) encUnary) encRat :=
  listGetDWithInput (poly_nomRow1.comp (fst (encPair encDiscRMCLp encUnary) encUnary))
    (snd (encPair encDiscRMCLp encUnary) encUnary) 0

private lemma poly_memSucc2 :
    ComputableInPolyTime
      (fun q : (DiscRMCLpInstance × ℕ) × ℕ ↦
        (q.1.1.succs.getD q.1.2 []).any fun u ↦ decide (u = q.2))
      (encPair (encPair encDiscRMCLp encUnary) encUnary) encBool :=
  anyWith
    ((snd (encPair (encPair encDiscRMCLp encUnary) encUnary) encNat).decide_eq'
      (unary_to_binary.comp (fst (encPair (encPair encDiscRMCLp encUnary) encUnary) encNat).snd'))
    id'
    (poly_succRow1.comp (fst (encPair encDiscRMCLp encUnary) encUnary))

private lemma poly_check1 :
    ComputableInPolyTime (fun x : DiscRMCLpInstance ↦ decide (0 < x.numStates))
      encDiscRMCLp encBool :=
  binary_pos.comp (encDiscRMCLp_numStates_polyTime id')

private lemma poly_check2 :
    ComputableInPolyTime (fun x : DiscRMCLpInstance ↦ decide (x.costs.length = x.numStates))
      encDiscRMCLp encBool :=
  (unary_to_binary.comp poly_costsLen).decide_eq' (encDiscRMCLp_numStates_polyTime id')

private lemma poly_check3 :
    ComputableInPolyTime (fun x : DiscRMCLpInstance ↦ decide (x.succs.length = x.costs.length))
      encDiscRMCLp encBool :=
  ((length_list (encList encNat)).comp (encDiscRMCLp_succs_polyTime id')).decide_eq' poly_costsLen

private lemma poly_check4 :
    ComputableInPolyTime (fun x : DiscRMCLpInstance ↦ decide (x.nominal.length = x.costs.length))
      encDiscRMCLp encBool :=
  ((length_list (encList encRat)).comp (encDiscRMCLp_nominal_polyTime id')).decide_eq' poly_costsLen

private lemma poly_check5 :
    ComputableInPolyTime (fun x : DiscRMCLpInstance ↦ decide (x.radii.length = x.costs.length))
      encDiscRMCLp encBool :=
  ((length_list encRat).comp (encDiscRMCLp_radii_polyTime id')).decide_eq' poly_costsLen

private lemma poly_check6 :
    ComputableInPolyTime (fun x : DiscRMCLpInstance ↦ decide (x.queryState < x.numStates))
      encDiscRMCLp encBool :=
  binary_lt' (encDiscRMCLp_queryState_polyTime id') (encDiscRMCLp_numStates_polyTime id')

private lemma poly_check7 :
    ComputableInPolyTime
      (fun x : DiscRMCLpInstance ↦
        (List.range x.costs.length).all fun s ↦
          (x.succs.getD s []).all fun t ↦ decide (t < x.numStates))
      encDiscRMCLp encBool :=
  allWith
    (allWith
      (binary_lt' (snd (encPair encDiscRMCLp encUnary) encNat)
        ((encDiscRMCLp_numStates_polyTime id').comp
          (fst (encPair encDiscRMCLp encUnary) encNat).fst'))
      id' poly_succRow1)
    id' (poly_range poly_costsLen)

private lemma poly_check8 :
    ComputableInPolyTime
      (fun x : DiscRMCLpInstance ↦
        (List.range x.costs.length).all fun s ↦
          decide ((x.nominal.getD s []).length = x.costs.length))
      encDiscRMCLp encBool :=
  allWith (((length_list encRat).comp poly_nomRow1).decide_eq' poly_costsLen1) id'
    (poly_range poly_costsLen)

private lemma poly_check9 :
    ComputableInPolyTime
      (fun x : DiscRMCLpInstance ↦
        (List.range x.costs.length).all fun s ↦
          (List.range x.costs.length).all fun t ↦ decide (0 ≤ (x.nominal.getD s []).getD t 0))
      encDiscRMCLp encBool :=
  allWith (allWith (rat_le' (const 0) poly_nomEntry2) id' (poly_range poly_costsLen1)) id'
    (poly_range poly_costsLen)

private lemma poly_check10 :
    ComputableInPolyTime
      (fun x : DiscRMCLpInstance ↦
        (List.range x.costs.length).all fun s ↦
          (List.range x.costs.length).all fun t ↦
            ((x.succs.getD s []).any fun u ↦ decide (u = t)) ||
              decide ((x.nominal.getD s []).getD t 0 = 0))
      encDiscRMCLp encBool :=
  allWith
    (allWith (bool_or' poly_memSucc2 (rat_isZero' poly_nomEntry2)) id' (poly_range poly_costsLen1))
    id' (poly_range poly_costsLen)

private lemma poly_check11 :
    ComputableInPolyTime
      (fun x : DiscRMCLpInstance ↦
        (List.range x.costs.length).all fun s ↦
          ratListSumEqOne ((List.range x.costs.length).map fun t ↦ (x.nominal.getD s []).getD t 0))
      encDiscRMCLp encBool :=
  allWith
    (computableInPolyTime_ratListSumEqOne.comp
      (mapWith poly_nomEntry2 id' (poly_range poly_costsLen1)))
    id' (poly_range poly_costsLen)

private lemma poly_check12 :
    ComputableInPolyTime
      (fun x : DiscRMCLpInstance ↦
        (List.range x.costs.length).all fun s ↦ decide (0 ≤ x.radii.getD s 0))
      encDiscRMCLp encBool :=
  allWith
    (rat_le' (const 0)
      (listGetDWithInput
        ((encDiscRMCLp_radii_polyTime id').comp (fst encDiscRMCLp encUnary))
        (snd encDiscRMCLp encUnary) 0))
    id' (poly_range poly_costsLen)

/-- Polynomial-time Turing machine certificate for `checkIsValid`. -/
theorem computableInPolyTime_checkIsValid :
    ComputableInPolyTime checkIsValid encDiscRMCLp encBool := by
  unfold checkIsValid
  exact bool_and'
    (bool_and'
      (bool_and'
        (bool_and'
          (bool_and'
            (bool_and'
              (bool_and'
                (bool_and'
                  (bool_and'
                    (bool_and' (bool_and' poly_check1 poly_check2) poly_check3)
                    poly_check4)
                  poly_check5)
                poly_check6)
              poly_check7)
            poly_check8)
          poly_check9)
        poly_check10)
      poly_check11)
    poly_check12

/-! ### Prefix Token Stream Combinators and Polynomial-Time Certificates -/

/-- Prefix token tag for binary addition in `TermToken`. -/
@[expose] def tagAdd : TermToken := .inr (.inr (.inl ()))

/-- Prefix token tag for binary multiplication in `TermToken`. -/
@[expose] def tagMul : TermToken := .inr (.inr (.inr ()))

/-- Single-token integer constant stream in `List TermToken`. -/
@[expose] def tokConst (z : ℤ) : List TermToken := [.inl z]

/-- Single-token variable stream in `List TermToken`. -/
@[expose] def tokVar (v : ℕ) : List TermToken := [.inr (.inl v)]

/-- Prefix token stream for the sum of two encoded terms. -/
@[expose] def tokAdd (a b : List TermToken) : List TermToken := tagAdd :: (a ++ b)

/-- Prefix token stream for the product of two encoded terms. -/
@[expose] def tokMul (a b : List TermToken) : List TermToken := tagMul :: (a ++ b)

/-- Prefix token stream for arithmetic negation `-a = (-1) * a`. -/
@[expose] def tokNeg (a : List TermToken) : List TermToken := tokMul (tokConst (-1)) a

/-- Prefix token stream for subtraction `a - b = a + (-b)`. -/
@[expose] def tokSub (a b : List TermToken) : List TermToken := tokAdd a (tokNeg b)

/-- Prefix token stream for a right-associated sum of encoded terms. -/
@[expose] def tokSum (ts : List (List TermToken)) : List TermToken :=
  (ts.flatMap fun t ↦ tagAdd :: t) ++ [.inl 0]

/-- Prefix token stream for the `k`-th monomial power `a ^ k`. -/
@[expose] def tokPow : ℕ → List TermToken → List TermToken
  | 0, _ => [.inl 1]
  | k + 1, a => tokMul a (tokPow k a)

/-- Prefix token tag for `Formula.false` in `FormulaToken`. -/
@[expose] def tagFalse : FormulaToken := .inl ()

/-- Prefix token tag for `Formula.not` in `FormulaToken`. -/
@[expose] def tagNot : FormulaToken := .inr (.inr (.inr (.inl ())))

/-- Prefix token tag for `Formula.and` in `FormulaToken`. -/
@[expose] def tagAnd : FormulaToken := .inr (.inr (.inr (.inr (.inl ()))))

/-- Prefix token stream for the atomic equality `t = 0`. -/
@[expose] def tokEqZero (t : List TermToken) : List FormulaToken :=
  [.inr (.inl (encList encTermToken t))]

/-- Prefix token stream for the atomic strict inequality `t < 0`. -/
@[expose] def tokLtZero (t : List TermToken) : List FormulaToken :=
  [.inr (.inr (.inl (encList encTermToken t)))]

/-- Prefix token stream for the non-strict inequality `t ≤ 0` (`¬(-t < 0)`). -/
@[expose] def tokLeZero (t : List TermToken) : List FormulaToken :=
  tagNot :: tokLtZero (tokNeg t)

/-- Prefix token stream for a right-associated conjunction of encoded formulas. -/
@[expose] def tokConjList (φs : List (List FormulaToken)) : List FormulaToken :=
  (φs.flatMap fun φ ↦ tagAnd :: φ) ++ [tagNot, tagFalse]

/-- Empty `tokSum` evaluates to `tokConst 0`. -/
theorem tokSum_nil : tokSum [] = tokConst 0 := rfl

/-- Step equation `tokSum (a :: as) = tokAdd a (tokSum as)`. -/
theorem tokSum_cons (a : List TermToken) (as : List (List TermToken)) :
    tokSum (a :: as) = tokAdd a (tokSum as) := by
  simp [tokSum, tokAdd, List.append_assoc]

/-- Zero-th monomial power `tokPow 0 a = tokConst 1`. -/
theorem tokPow_zero (a : List TermToken) : tokPow 0 a = tokConst 1 := rfl

/-- Successor monomial power `tokPow (k + 1) a = tokMul a (tokPow k a)`. -/
theorem tokPow_succ (k : ℕ) (a : List TermToken) :
    tokPow (k + 1) a = tokMul a (tokPow k a) := rfl

/-- Empty conjunction `tokConjList [] = tagNot :: [tagFalse]`. -/
theorem tokConjList_nil : tokConjList [] = tagNot :: [tagFalse] := rfl

/-- Step equation `tokConjList (φ :: φs) = tagAnd :: (φ ++ tokConjList φs)`. -/
theorem tokConjList_cons (φ : List FormulaToken) (φs : List (List FormulaToken)) :
    tokConjList (φ :: φs) = tagAnd :: (φ ++ tokConjList φs) := by
  simp [tokConjList, List.append_assoc]

/-- Encoding `tokConst z` equals `encTerm n (.const z)`. -/
theorem encList_tokConst (n : ℕ) (z : ℤ) :
    encList encTermToken (tokConst z) = encTerm n (.const z) := by
  simp [tokConst, encTermToken, encTermTokenEncoding]

/-- Encoding `tokVar i.1` equals `encTerm n (.var i)`. -/
theorem encList_tokVar {n : ℕ} (i : Fin n) :
    encList encTermToken (tokVar i.1) = encTerm n (.var i) := by
  simp [tokVar, encTermToken, encTermTokenEncoding, EncodingPolicy.BinaryIntUnaryFin.fin]

/-- Encoding `tokAdd a b` equals `encTerm n (.add ta tb)` when `a, b` encode `ta, tb`. -/
theorem encList_tokAdd {n : ℕ} {a b : List TermToken} {ta tb : Term n}
    (ha : encList encTermToken a = encTerm n ta)
    (hb : encList encTermToken b = encTerm n tb) :
    encList encTermToken (tokAdd a b) = encTerm n (.add ta tb) := by
  simp only [tokAdd, encList_cons, encList_append, ha, hb, encTerm_add_apply, List.append_nil]
  rfl

/-- Encoding `tokMul a b` equals `encTerm n (.mul ta tb)` when `a, b` encode `ta, tb`. -/
theorem encList_tokMul {n : ℕ} {a b : List TermToken} {ta tb : Term n}
    (ha : encList encTermToken a = encTerm n ta)
    (hb : encList encTermToken b = encTerm n tb) :
    encList encTermToken (tokMul a b) = encTerm n (.mul ta tb) := by
  simp only [tokMul, encList_cons, encList_append, ha, hb, encTerm_mul_apply, List.append_nil]
  rfl

/-- Encoding `[tagFalse]` equals `encFormula n Formula.false`. -/
theorem encList_tagFalse (n : ℕ) :
    encList encFormulaToken [tagFalse] = encFormula n Formula.false := by
  simp [tagFalse, encFormulaToken, encFormulaTokenEncoding]

/-- Encoding `tokEqZero t` equals `encFormula n (.eqZero tt)` when `t` encodes `tt`. -/
theorem encList_tokEqZero {n : ℕ} {t : List TermToken} {tt : Term n}
    (ht : encList encTermToken t = encTerm n tt) :
    encList encFormulaToken (tokEqZero t) = encFormula n (.eqZero tt) := by
  simp only [tokEqZero, ht, encList_cons, encList_nil, encFormula_eqZero_apply]
  rfl

/-- Encoding `tokLtZero t` equals `encFormula n (.ltZero tt)` when `t` encodes `tt`. -/
theorem encList_tokLtZero {n : ℕ} {t : List TermToken} {tt : Term n}
    (ht : encList encTermToken t = encTerm n tt) :
    encList encFormulaToken (tokLtZero t) = encFormula n (.ltZero tt) := by
  simp only [tokLtZero, ht, encList_cons, encList_nil, encFormula_ltZero_apply]
  rfl

/-- Encoding `tagNot :: p` equals `encFormula n (.not fp)` when `p` encodes `fp`. -/
theorem encList_tagNot {n : ℕ} {p : List FormulaToken} {fp : Formula n}
    (hp : encList encFormulaToken p = encFormula n fp) :
    encList encFormulaToken (tagNot :: p) = encFormula n (.not fp) := by
  simp only [encList_cons, hp, encFormula_not_apply, List.append_nil]
  rfl

/-- Encoding `tagAnd :: (p ++ q)` equals `encFormula n (.and fp fq)`. -/
theorem encList_tagAnd {n : ℕ} {p q : List FormulaToken} {fp fq : Formula n}
    (hp : encList encFormulaToken p = encFormula n fp)
    (hq : encList encFormulaToken q = encFormula n fq) :
    encList encFormulaToken (tagAnd :: (p ++ q)) = encFormula n (.and fp fq) := by
  simp only [encList_cons, encList_append, hp, hq, encFormula_and_apply, List.append_nil]
  rfl

private lemma poly_tokConst {α : Type} {enc : α ↪ List Bool} {f : α → ℤ}
    (hf : ComputableInPolyTime f enc encIntBin) :
    ComputableInPolyTime (fun x ↦ tokConst (f x)) enc (encList encTermToken) :=
  ((sumInl encIntBin _).comp hf).cons' (const [])

private lemma poly_tokVar {α : Type} {enc : α ↪ List Bool} {f : α → ℕ}
    (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun x ↦ tokVar (f x)) enc (encList encTermToken) :=
  ((sumInr encIntBin _).comp ((sumInl encUnary _).comp hf)).cons' (const [])

private lemma poly_tokAdd {α : Type} {enc : α ↪ List Bool} {a b : α → List TermToken}
    (ha : ComputableInPolyTime a enc (encList encTermToken))
    (hb : ComputableInPolyTime b enc (encList encTermToken)) :
    ComputableInPolyTime (fun x ↦ tokAdd (a x) (b x)) enc (encList encTermToken) :=
  (const tagAdd).cons' (listAppend' ha hb)

private lemma poly_tokMul {α : Type} {enc : α ↪ List Bool} {a b : α → List TermToken}
    (ha : ComputableInPolyTime a enc (encList encTermToken))
    (hb : ComputableInPolyTime b enc (encList encTermToken)) :
    ComputableInPolyTime (fun x ↦ tokMul (a x) (b x)) enc (encList encTermToken) :=
  (const tagMul).cons' (listAppend' ha hb)

private lemma poly_tokNeg {α : Type} {enc : α ↪ List Bool} {a : α → List TermToken}
    (ha : ComputableInPolyTime a enc (encList encTermToken)) :
    ComputableInPolyTime (fun x ↦ tokNeg (a x)) enc (encList encTermToken) :=
  poly_tokMul (const (tokConst (-1))) ha

private lemma poly_tokSub {α : Type} {enc : α ↪ List Bool} {a b : α → List TermToken}
    (ha : ComputableInPolyTime a enc (encList encTermToken))
    (hb : ComputableInPolyTime b enc (encList encTermToken)) :
    ComputableInPolyTime (fun x ↦ tokSub (a x) (b x)) enc (encList encTermToken) :=
  poly_tokAdd ha (poly_tokNeg hb)

private lemma poly_tokPow (k : ℕ) {α : Type} {enc : α ↪ List Bool} {a : α → List TermToken}
    (ha : ComputableInPolyTime a enc (encList encTermToken)) :
    ComputableInPolyTime (fun x ↦ tokPow k (a x)) enc (encList encTermToken) := by
  induction k with
  | zero => exact const (tokConst 1)
  | succ m ih => exact poly_tokMul ha ih

private lemma poly_tokSum {α : Type} {enc : α ↪ List Bool} {ts : α → List (List TermToken)}
    (hts : ComputableInPolyTime ts enc (encList (encList encTermToken))) :
    ComputableInPolyTime (fun x ↦ tokSum (ts x)) enc (encList encTermToken) :=
  listAppend'
    (flatMapWithInput hts
      ((const tagAdd).cons' (snd enc (encList encTermToken))))
    (const (tokConst 0))

private lemma poly_encTermList {α : Type} {enc : α ↪ List Bool} {t : α → List TermToken}
    (ht : ComputableInPolyTime t enc (encList encTermToken)) :
    ComputableInPolyTime (fun x ↦ encList encTermToken (t x)) enc encBits :=
  (of_eq (f := encList encTermToken) (encIn := encList encTermToken) (encOut := encBits)
    fun _ ↦ rfl).comp ht

private lemma poly_tokEqZero {α : Type} {enc : α ↪ List Bool} {t : α → List TermToken}
    (ht : ComputableInPolyTime t enc (encList encTermToken)) :
    ComputableInPolyTime (fun x ↦ tokEqZero (t x)) enc (encList encFormulaToken) :=
  ((sumInr encUnit _).comp ((sumInl encBits _).comp (poly_encTermList ht))).cons' (const [])

private lemma poly_tokLtZero {α : Type} {enc : α ↪ List Bool} {t : α → List TermToken}
    (ht : ComputableInPolyTime t enc (encList encTermToken)) :
    ComputableInPolyTime (fun x ↦ tokLtZero (t x)) enc (encList encFormulaToken) :=
  ((sumInr encUnit _).comp
    ((sumInr encBits _).comp ((sumInl encBits _).comp (poly_encTermList ht)))).cons' (const [])

private lemma poly_tokLeZero {α : Type} {enc : α ↪ List Bool} {t : α → List TermToken}
    (ht : ComputableInPolyTime t enc (encList encTermToken)) :
    ComputableInPolyTime (fun x ↦ tokLeZero (t x)) enc (encList encFormulaToken) :=
  (const tagNot).cons' (poly_tokLtZero (poly_tokNeg ht))

private lemma poly_tokConjList {α : Type} {enc : α ↪ List Bool}
    {φs : α → List (List FormulaToken)}
    (hφs : ComputableInPolyTime φs enc (encList (encList encFormulaToken))) :
    ComputableInPolyTime (fun x ↦ tokConjList (φs x)) enc (encList encFormulaToken) :=
  listAppend'
    (flatMapWithInput hφs
      ((const tagAnd).cons' (snd enc (encList encFormulaToken))))
    (const [tagNot, tagFalse])

/-! ### Variable Layout and `discRMCLpToETR` Emitter -/

/-- Total number of existential real variables used for an `N`-state $L_p$ RMC (`3 N + 5 N^2 + 1`):
`v` (`N`), `τ` (`N^2`), `y` (`N^2`), `muNn` (`N^2`), `muUp` (`N^2`), `muLo` (`N^2`),
`muLp` (`N`), `nu` (`N`), plus `+ 1` sentinel ensuring positive dimension for all `N : ℕ`. -/
@[expose]
def numETRVariables (N : ℕ) : ℕ :=
  3 * N + 5 * (N * N) + 1

/-- Variable index for state value `v_s` (`0 ≤ s < N`). -/
@[expose] def idxV (_N s : ℕ) : ℕ := s

/-- Variable index for transition probability `τ_{s, t}` (`0 ≤ s, t < N`). -/
@[expose] def idxTau (N s t : ℕ) : ℕ := N + (s * N + t)

/-- Variable index for auxiliary distance bound `y_{s, t}` (`0 ≤ s, t < N`). -/
@[expose] def idxY (N s t : ℕ) : ℕ := N + N * N + (s * N + t)

/-- Variable index for KKT nonnegativity multiplier `μ^{\mathrm{nn}}_{s, t}`. -/
@[expose] def idxMuNn (N s t : ℕ) : ℕ := N + 2 * (N * N) + (s * N + t)

/-- Variable index for KKT upper-deviation multiplier `μ^{\mathrm{up}}_{s, t}`. -/
@[expose] def idxMuUp (N s t : ℕ) : ℕ := N + 3 * (N * N) + (s * N + t)

/-- Variable index for KKT lower-deviation multiplier `μ^{\mathrm{lo}}_{s, t}`. -/
@[expose] def idxMuLo (N s t : ℕ) : ℕ := N + 4 * (N * N) + (s * N + t)

/-- Variable index for KKT $L_p$-radius multiplier `μ^{\mathrm{lp}}_s`. -/
@[expose] def idxMuLp (N s : ℕ) : ℕ := N + 5 * (N * N) + s

/-- Variable index for KKT simplex-sum multiplier `ν_s`. -/
@[expose] def idxNu (N s : ℕ) : ℕ := 2 * N + 5 * (N * N) + s

lemma pair_lt_sq {N s t : ℕ} (hs : s < N) (ht : t < N) : s * N + t < N * N := by
  have hm : (s + 1) * N ≤ N * N := Nat.mul_le_mul_right N hs
  rw [Nat.add_mul, Nat.one_mul] at hm
  omega

lemma idxV_lt {N s : ℕ} (hs : s < N) : idxV N s < numETRVariables N := by
  unfold idxV numETRVariables; omega

lemma idxTau_lt {N s t : ℕ} (hs : s < N) (ht : t < N) :
    idxTau N s t < numETRVariables N := by
  have := pair_lt_sq hs ht; unfold idxTau numETRVariables; omega

lemma idxY_lt {N s t : ℕ} (hs : s < N) (ht : t < N) :
    idxY N s t < numETRVariables N := by
  have := pair_lt_sq hs ht; unfold idxY numETRVariables; omega

lemma idxMuNn_lt {N s t : ℕ} (hs : s < N) (ht : t < N) :
    idxMuNn N s t < numETRVariables N := by
  have := pair_lt_sq hs ht; unfold idxMuNn numETRVariables; omega

lemma idxMuUp_lt {N s t : ℕ} (hs : s < N) (ht : t < N) :
    idxMuUp N s t < numETRVariables N := by
  have := pair_lt_sq hs ht; unfold idxMuUp numETRVariables; omega

lemma idxMuLo_lt {N s t : ℕ} (hs : s < N) (ht : t < N) :
    idxMuLo N s t < numETRVariables N := by
  have := pair_lt_sq hs ht; unfold idxMuLo numETRVariables; omega

lemma idxMuLp_lt {N s : ℕ} (hs : s < N) : idxMuLp N s < numETRVariables N := by
  unfold idxMuLp numETRVariables; omega

lemma idxNu_lt {N s : ℕ} (hs : s < N) : idxNu N s < numETRVariables N := by
  unfold idxNu numETRVariables; omega

lemma min_query_lt (N q : ℕ) : min N q < numETRVariables N := by
  have : min N q ≤ N := Nat.min_le_left N q
  unfold numETRVariables; omega

/-- Explicit arithmetic formula for `idxV`. -/
theorem idxV_eq (N s : ℕ) : idxV N s = s := rfl

/-- Explicit arithmetic formula for `idxTau`. -/
theorem idxTau_eq (N s t : ℕ) : idxTau N s t = N + (s * N + t) := rfl

/-- Explicit arithmetic formula for `idxY`. -/
theorem idxY_eq (N s t : ℕ) : idxY N s t = N + N * N + (s * N + t) := rfl

/-- Explicit arithmetic formula for `idxMuNn`. -/
theorem idxMuNn_eq (N s t : ℕ) : idxMuNn N s t = N + 2 * (N * N) + (s * N + t) := rfl

/-- Explicit arithmetic formula for `idxMuUp`. -/
theorem idxMuUp_eq (N s t : ℕ) : idxMuUp N s t = N + 3 * (N * N) + (s * N + t) := rfl

/-- Explicit arithmetic formula for `idxMuLo`. -/
theorem idxMuLo_eq (N s t : ℕ) : idxMuLo N s t = N + 4 * (N * N) + (s * N + t) := rfl

/-- Explicit arithmetic formula for `idxMuLp`. -/
theorem idxMuLp_eq (N s : ℕ) : idxMuLp N s = N + 5 * (N * N) + s := rfl

/-- Explicit arithmetic formula for `idxNu`. -/
theorem idxNu_eq (N s : ℕ) : idxNu N s = 2 * N + 5 * (N * N) + s := rfl

/-- Deduplicated sorted list of successor indices `< N` of state `s`. -/
@[expose]
def succRange (x : DiscRMCLpInstance) (N s : ℕ) : List ℕ :=
  (List.range N).filter fun t ↦ (x.succs.getD s []).any fun u ↦ decide (u = t)

/-- Deduplicated sorted list of non-successor indices `< N` of state `s`. -/
@[expose]
def nonSuccRange (x : DiscRMCLpInstance) (N s : ℕ) : List ℕ :=
  (List.range N).filter fun t ↦ !((x.succs.getD s []).any fun u ↦ decide (u = t))

/-- Sum over `(List.range N).map g` equals `∑ i : Fin N, g i.1`. -/
theorem sum_list_range_eq_fin (N : ℕ) (g : ℕ → ℝ) :
    ((List.range N).map g).sum = ∑ i : Fin N, g i.1 := by
  rw [Fin.sum_univ_eq_sum_range g N]
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, ih]

private lemma sum_filter_map_eq (l : List ℕ) (pred : ℕ → Bool) (g : ℕ → ℝ) :
    ((l.filter pred).map g).sum = (l.map fun t ↦ if pred t then g t else 0).sum := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    split_ifs <;> simp [ih]

/-- Every element of `succRange x N s` is `< N`. -/
theorem lt_of_mem_succRange {x : DiscRMCLpInstance} {N s t : ℕ}
    (ht : t ∈ succRange x N s) : t < N :=
  List.mem_range.mp (List.mem_of_mem_filter ht)

/-- Every element of `nonSuccRange x N s` is `< N`. -/
theorem lt_of_mem_nonSuccRange {x : DiscRMCLpInstance} {N s t : ℕ}
    (ht : t ∈ nonSuccRange x N s) : t < N :=
  List.mem_range.mp (List.mem_of_mem_filter ht)

/-- Summing `g` over `succRange x x.costs.length s.1` equals summing over `x.succFinset s`. -/
theorem sum_succRange_eq_succFinset (x : DiscRMCLpInstance) (hx : x.IsValid)
    (s : Fin x.numStates) (g : ℕ → ℝ) :
    ((succRange x x.costs.length s.1).map g).sum = ∑ t ∈ x.succFinset s, g t.1 := by
  unfold succRange
  rw [hx.costs_len, sum_filter_map_eq, sum_list_range_eq_fin,
    x.sum_succFinset_eq_sum_ite s (fun t ↦ g t.1)]
  refine sum_congr rfl fun t _ ↦ ?_
  simp [List.any_eq_true]

/-- Membership in `succRange` matches `x.succFinset s`. -/
theorem mem_succRange_iff (x : DiscRMCLpInstance) (hx : x.IsValid)
    (s t : Fin x.numStates) :
    t.1 ∈ succRange x x.costs.length s.1 ↔ t ∈ x.succFinset s := by
  unfold succRange
  rw [hx.costs_len, x.mem_succFinset_iff]
  simp [List.mem_filter, List.mem_range, t.2, List.any_eq_true]

private lemma mem_filter_not_iff {α : Type*} {l : List α} (pred : α → Bool) {a : α}
    (ha : a ∈ l) :
    a ∈ l.filter (fun u ↦ !pred u) ↔ a ∉ l.filter pred := by
  simp [List.mem_filter, ha]

/-- Membership in `nonSuccRange` matches non-membership in `x.succFinset s`. -/
theorem mem_nonSuccRange_iff (x : DiscRMCLpInstance) (hx : x.IsValid)
    (s t : Fin x.numStates) :
    t.1 ∈ nonSuccRange x x.costs.length s.1 ↔ t ∉ x.succFinset s := by
  rw [nonSuccRange, mem_filter_not_iff _ (List.mem_range.mpr (hx.costs_len.symm ▸ t.2)),
    ← succRange, mem_succRange_iff x hx s t]

/-- Untyped ETR formula token stream for a valid `DiscRMCLpInstance` (`appendix_theorem3.tex`,
lines 394–466). -/
@[expose]
def emitValidFormulaTokens (p : ℕ) (γ : ℚ) (x : DiscRMCLpInstance) : List FormulaToken :=
  let N := x.costs.length
  let bellmanList : List (List FormulaToken) :=
    (List.range N).map fun s ↦
      let c_s := x.costs.getD s 0
      let sumTerm := tokSum ((List.range N).map fun t ↦
        tokMul (tokVar (idxTau N s t)) (tokVar (idxV N t)))
      let lhs := tokSub
        (tokSub (tokMul (tokConst ((c_s.den * γ.den : ℕ) : ℤ)) (tokVar (idxV N s)))
          (tokConst (c_s.num * (γ.den : ℤ))))
        (tokMul (tokConst ((c_s.den : ℤ) * γ.num)) sumTerm)
      tokEqZero lhs
  let kktList : List (List FormulaToken) :=
    (List.range N).flatMap fun s ↦
      let δ_s := x.radii.getD s 0
      let row_s := x.nominal.getD s []
      let succL := succRange x N s
      let nonSuccL := nonSuccRange x N s
      if decide (δ_s = 0) then
        (List.range N).map fun t ↦
          let pHat := row_s.getD t 0
          tokEqZero (tokSub (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxTau N s t)))
            (tokConst pHat.num))
      else
        let cSum1 := [tokEqZero (tokSub (tokSum (succL.map fun t ↦ tokVar (idxTau N s t)))
          (tokConst 1))]
        let cSupp := nonSuccL.map fun t ↦ tokEqZero (tokVar (idxTau N s t))
        let cNn := (List.range N).map fun t ↦ tokLeZero (tokNeg (tokVar (idxTau N s t)))
        let cUp := (List.range N).map fun t ↦
          let pHat := row_s.getD t 0
          tokLeZero (tokSub
            (tokSub (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxTau N s t)))
              (tokConst pHat.num))
            (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxY N s t))))
        let cLo := (List.range N).map fun t ↦
          let pHat := row_s.getD t 0
          tokLeZero (tokSub
            (tokSub (tokConst pHat.num)
              (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxTau N s t))))
            (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxY N s t))))
        let lpDiff := tokSub
          (tokMul (tokConst ((δ_s.den : ℤ) ^ p))
            (tokSum (succL.map fun t ↦ tokPow p (tokVar (idxY N s t)))))
          (tokConst (δ_s.num ^ p))
        let cLp := [tokLeZero lpDiff]
        let dSign := (succL.flatMap fun t ↦
          [tokLeZero (tokNeg (tokVar (idxMuNn N s t))),
           tokLeZero (tokNeg (tokVar (idxMuUp N s t))),
           tokLeZero (tokNeg (tokVar (idxMuLo N s t)))]) ++
          [tokLeZero (tokNeg (tokVar (idxMuLp N s)))]
        let csList := (succL.flatMap fun t ↦
          let pHat := row_s.getD t 0
          let upTerm := tokSub
            (tokSub (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxTau N s t)))
              (tokConst pHat.num))
            (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxY N s t)))
          let loTerm := tokSub
            (tokSub (tokConst pHat.num)
              (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxTau N s t))))
            (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxY N s t)))
          [tokEqZero (tokMul (tokVar (idxMuNn N s t)) (tokNeg (tokVar (idxTau N s t)))),
           tokEqZero (tokMul (tokVar (idxMuUp N s t)) upTerm),
           tokEqZero (tokMul (tokVar (idxMuLo N s t)) loTerm)]) ++
          [tokEqZero (tokMul (tokVar (idxMuLp N s)) lpDiff)]
        let statList := succL.flatMap fun t ↦
          let stTau := tokAdd
            (tokSub
              (tokAdd
                (tokSub (tokNeg (tokVar (idxV N t))) (tokVar (idxMuNn N s t)))
                (tokVar (idxMuUp N s t)))
              (tokVar (idxMuLo N s t)))
            (tokVar (idxNu N s))
          let stY := tokAdd
            (tokSub (tokNeg (tokVar (idxMuUp N s t))) (tokVar (idxMuLo N s t)))
            (tokMul (tokMul (tokVar (idxMuLp N s)) (tokConst (p : ℤ)))
              (tokPow (p - 1) (tokVar (idxY N s t))))
          [tokEqZero stTau, tokEqZero stY]
        cSum1 ++ cSupp ++ cNn ++ cUp ++ cLo ++ cLp ++ dSign ++ csList ++ statList
  let threshForm : List FormulaToken :=
    tokLeZero (tokSub (tokConst x.threshold.num)
      (tokMul (tokConst (x.threshold.den : ℤ)) (tokVar (idxV N (min N x.queryState)))))
  tokConjList (bellmanList ++ kktList ++ [threshForm])

/-- Full polynomial-time many-one reduction from `DiscRMCLp p γ` to `Cslib.Complexity.ETR`. -/
@[expose]
def discRMCLpToETR (p : ℕ) (γ : ℚ) (x : DiscRMCLpInstance) : List Bool :=
  encList encFormulaToken
    (if checkIsValid x then emitValidFormulaTokens p γ x else [tagFalse])

/-- Explicit formula expansion of `emitValidFormulaTokens`. -/
theorem emitValidFormulaTokens_eq (p : ℕ) (γ : ℚ) (x : DiscRMCLpInstance) :
    emitValidFormulaTokens p γ x =
      let N := x.costs.length
      let bellmanList : List (List FormulaToken) :=
        (List.range N).map fun s ↦
          let c_s := x.costs.getD s 0
          let sumTerm := tokSum ((List.range N).map fun t ↦
            tokMul (tokVar (idxTau N s t)) (tokVar (idxV N t)))
          let lhs := tokSub
            (tokSub (tokMul (tokConst ((c_s.den * γ.den : ℕ) : ℤ)) (tokVar (idxV N s)))
              (tokConst (c_s.num * (γ.den : ℤ))))
            (tokMul (tokConst ((c_s.den : ℤ) * γ.num)) sumTerm)
          tokEqZero lhs
      let kktList : List (List FormulaToken) :=
        (List.range N).flatMap fun s ↦
          let δ_s := x.radii.getD s 0
          let row_s := x.nominal.getD s []
          let succL := succRange x N s
          let nonSuccL := nonSuccRange x N s
          if decide (δ_s = 0) then
            (List.range N).map fun t ↦
              let pHat := row_s.getD t 0
              tokEqZero (tokSub (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxTau N s t)))
                (tokConst pHat.num))
          else
            let cSum1 := [tokEqZero (tokSub (tokSum (succL.map fun t ↦ tokVar (idxTau N s t)))
              (tokConst 1))]
            let cSupp := nonSuccL.map fun t ↦ tokEqZero (tokVar (idxTau N s t))
            let cNn := (List.range N).map fun t ↦ tokLeZero (tokNeg (tokVar (idxTau N s t)))
            let cUp := (List.range N).map fun t ↦
              let pHat := row_s.getD t 0
              tokLeZero (tokSub
                (tokSub (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxTau N s t)))
                  (tokConst pHat.num))
                (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxY N s t))))
            let cLo := (List.range N).map fun t ↦
              let pHat := row_s.getD t 0
              tokLeZero (tokSub
                (tokSub (tokConst pHat.num)
                  (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxTau N s t))))
                (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxY N s t))))
            let lpDiff := tokSub
              (tokMul (tokConst ((δ_s.den : ℤ) ^ p))
                (tokSum (succL.map fun t ↦ tokPow p (tokVar (idxY N s t)))))
              (tokConst (δ_s.num ^ p))
            let cLp := [tokLeZero lpDiff]
            let dSign := (succL.flatMap fun t ↦
              [tokLeZero (tokNeg (tokVar (idxMuNn N s t))),
               tokLeZero (tokNeg (tokVar (idxMuUp N s t))),
               tokLeZero (tokNeg (tokVar (idxMuLo N s t)))]) ++
              [tokLeZero (tokNeg (tokVar (idxMuLp N s)))]
            let csList := (succL.flatMap fun t ↦
              let pHat := row_s.getD t 0
              let upTerm := tokSub
                (tokSub (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxTau N s t)))
                  (tokConst pHat.num))
                (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxY N s t)))
              let loTerm := tokSub
                (tokSub (tokConst pHat.num)
                  (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxTau N s t))))
                (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxY N s t)))
              [tokEqZero (tokMul (tokVar (idxMuNn N s t)) (tokNeg (tokVar (idxTau N s t)))),
               tokEqZero (tokMul (tokVar (idxMuUp N s t)) upTerm),
               tokEqZero (tokMul (tokVar (idxMuLo N s t)) loTerm)]) ++
              [tokEqZero (tokMul (tokVar (idxMuLp N s)) lpDiff)]
            let statList := succL.flatMap fun t ↦
              let stTau := tokAdd
                (tokSub
                  (tokAdd
                    (tokSub (tokNeg (tokVar (idxV N t))) (tokVar (idxMuNn N s t)))
                    (tokVar (idxMuUp N s t)))
                  (tokVar (idxMuLo N s t)))
                (tokVar (idxNu N s))
              let stY := tokAdd
                (tokSub (tokNeg (tokVar (idxMuUp N s t))) (tokVar (idxMuLo N s t)))
                (tokMul (tokMul (tokVar (idxMuLp N s)) (tokConst (p : ℤ)))
                  (tokPow (p - 1) (tokVar (idxY N s t))))
              [tokEqZero stTau, tokEqZero stY]
            cSum1 ++ cSupp ++ cNn ++ cUp ++ cLo ++ cLp ++ dSign ++ csList ++ statList
      let threshForm : List FormulaToken :=
        tokLeZero (tokSub (tokConst x.threshold.num)
          (tokMul (tokConst (x.threshold.den : ℤ)) (tokVar (idxV N (min N x.queryState)))))
      tokConjList (bellmanList ++ kktList ++ [threshForm]) :=
  rfl

/-- Output of `discRMCLpToETR` on a structurally valid instance. -/
theorem discRMCLpToETR_of_checkIsValid_true (p : ℕ) (γ : ℚ) {x : DiscRMCLpInstance}
    (h : checkIsValid x = true) :
    discRMCLpToETR p γ x = encList encFormulaToken (emitValidFormulaTokens p γ x) := by
  simp [discRMCLpToETR, h]

/-- Output of `discRMCLpToETR` on a structurally invalid instance. -/
theorem discRMCLpToETR_of_checkIsValid_false (p : ℕ) (γ : ℚ) {x : DiscRMCLpInstance}
    (h : ¬checkIsValid x = true) :
    discRMCLpToETR p γ x = encList encFormulaToken [tagFalse] := by
  simp [discRMCLpToETR, h]

private lemma poly_costsLen2 :
    ComputableInPolyTime (fun q : (DiscRMCLpInstance × ℕ) × ℕ ↦ q.1.1.costs.length)
      (encPair (encPair encDiscRMCLp encUnary) encUnary) encUnary :=
  poly_costsLen1.comp (fst (encPair encDiscRMCLp encUnary) encUnary)

private lemma poly_pairIdx2 :
    ComputableInPolyTime
      (fun q : (DiscRMCLpInstance × ℕ) × ℕ ↦ q.1.2 * q.1.1.costs.length + q.2)
      (encPair (encPair encDiscRMCLp encUnary) encUnary) encUnary :=
  unary_add'
    (unary_mul' ((snd encDiscRMCLp encUnary).comp (fst (encPair encDiscRMCLp encUnary) encUnary))
      poly_costsLen2)
    (snd (encPair encDiscRMCLp encUnary) encUnary)

private lemma poly_varV1 :
    ComputableInPolyTime (fun r : DiscRMCLpInstance × ℕ ↦ tokVar (idxV r.1.costs.length r.2))
      (encPair encDiscRMCLp encUnary) (encList encTermToken) :=
  poly_tokVar (snd encDiscRMCLp encUnary)

private lemma poly_varV2 :
    ComputableInPolyTime
      (fun q : (DiscRMCLpInstance × ℕ) × ℕ ↦ tokVar (idxV q.1.1.costs.length q.2))
      (encPair (encPair encDiscRMCLp encUnary) encUnary) (encList encTermToken) :=
  poly_tokVar (snd (encPair encDiscRMCLp encUnary) encUnary)

private lemma poly_varTau2 :
    ComputableInPolyTime
      (fun q : (DiscRMCLpInstance × ℕ) × ℕ ↦ tokVar (idxTau q.1.1.costs.length q.1.2 q.2))
      (encPair (encPair encDiscRMCLp encUnary) encUnary) (encList encTermToken) :=
  poly_tokVar (unary_add' poly_costsLen2 poly_pairIdx2)

private lemma poly_varY2 :
    ComputableInPolyTime
      (fun q : (DiscRMCLpInstance × ℕ) × ℕ ↦ tokVar (idxY q.1.1.costs.length q.1.2 q.2))
      (encPair (encPair encDiscRMCLp encUnary) encUnary) (encList encTermToken) :=
  poly_tokVar (unary_add' (unary_add' poly_costsLen2 (unary_mul' poly_costsLen2 poly_costsLen2))
    poly_pairIdx2)

private lemma poly_varMuNn2 :
    ComputableInPolyTime
      (fun q : (DiscRMCLpInstance × ℕ) × ℕ ↦ tokVar (idxMuNn q.1.1.costs.length q.1.2 q.2))
      (encPair (encPair encDiscRMCLp encUnary) encUnary) (encList encTermToken) :=
  poly_tokVar
    (unary_add'
      (unary_add' poly_costsLen2 (unary_mul' (const 2) (unary_mul' poly_costsLen2 poly_costsLen2)))
      poly_pairIdx2)

private lemma poly_varMuUp2 :
    ComputableInPolyTime
      (fun q : (DiscRMCLpInstance × ℕ) × ℕ ↦ tokVar (idxMuUp q.1.1.costs.length q.1.2 q.2))
      (encPair (encPair encDiscRMCLp encUnary) encUnary) (encList encTermToken) :=
  poly_tokVar
    (unary_add'
      (unary_add' poly_costsLen2 (unary_mul' (const 3) (unary_mul' poly_costsLen2 poly_costsLen2)))
      poly_pairIdx2)

private lemma poly_varMuLo2 :
    ComputableInPolyTime
      (fun q : (DiscRMCLpInstance × ℕ) × ℕ ↦ tokVar (idxMuLo q.1.1.costs.length q.1.2 q.2))
      (encPair (encPair encDiscRMCLp encUnary) encUnary) (encList encTermToken) :=
  poly_tokVar
    (unary_add'
      (unary_add' poly_costsLen2 (unary_mul' (const 4) (unary_mul' poly_costsLen2 poly_costsLen2)))
      poly_pairIdx2)

private lemma poly_varMuLp1 :
    ComputableInPolyTime (fun r : DiscRMCLpInstance × ℕ ↦ tokVar (idxMuLp r.1.costs.length r.2))
      (encPair encDiscRMCLp encUnary) (encList encTermToken) :=
  poly_tokVar
    (unary_add'
      (unary_add' poly_costsLen1 (unary_mul' (const 5) (unary_mul' poly_costsLen1 poly_costsLen1)))
      (snd encDiscRMCLp encUnary))

private lemma poly_varMuLp2 :
    ComputableInPolyTime
      (fun q : (DiscRMCLpInstance × ℕ) × ℕ ↦ tokVar (idxMuLp q.1.1.costs.length q.1.2))
      (encPair (encPair encDiscRMCLp encUnary) encUnary) (encList encTermToken) :=
  poly_varMuLp1.comp (fst (encPair encDiscRMCLp encUnary) encUnary)

private lemma poly_varNu1 :
    ComputableInPolyTime (fun r : DiscRMCLpInstance × ℕ ↦ tokVar (idxNu r.1.costs.length r.2))
      (encPair encDiscRMCLp encUnary) (encList encTermToken) :=
  poly_tokVar
    (unary_add'
      (unary_add' (unary_mul' (const 2) poly_costsLen1)
        (unary_mul' (const 5) (unary_mul' poly_costsLen1 poly_costsLen1)))
      (snd encDiscRMCLp encUnary))

private lemma poly_varNu2 :
    ComputableInPolyTime
      (fun q : (DiscRMCLpInstance × ℕ) × ℕ ↦ tokVar (idxNu q.1.1.costs.length q.1.2))
      (encPair (encPair encDiscRMCLp encUnary) encUnary) (encList encTermToken) :=
  poly_varNu1.comp (fst (encPair encDiscRMCLp encUnary) encUnary)

private lemma poly_succRange1 :
    ComputableInPolyTime (fun r : DiscRMCLpInstance × ℕ ↦ succRange r.1 r.1.costs.length r.2)
      (encPair encDiscRMCLp encUnary) (encList encUnary) :=
  filterWith poly_memSucc2 id' (poly_range poly_costsLen1)

private lemma poly_nonSuccRange1 :
    ComputableInPolyTime (fun r : DiscRMCLpInstance × ℕ ↦ nonSuccRange r.1 r.1.costs.length r.2)
      (encPair encDiscRMCLp encUnary) (encList encUnary) :=
  filterWith (bool_not.comp poly_memSucc2) id' (poly_range poly_costsLen1)

private lemma poly_cost1 :
    ComputableInPolyTime (fun r : DiscRMCLpInstance × ℕ ↦ r.1.costs.getD r.2 0)
      (encPair encDiscRMCLp encUnary) encRat :=
  listGetDWithInput ((encDiscRMCLp_costs_polyTime id').comp (fst encDiscRMCLp encUnary))
    (snd encDiscRMCLp encUnary) 0

private lemma poly_rad1 :
    ComputableInPolyTime (fun r : DiscRMCLpInstance × ℕ ↦ r.1.radii.getD r.2 0)
      (encPair encDiscRMCLp encUnary) encRat :=
  listGetDWithInput ((encDiscRMCLp_radii_polyTime id').comp (fst encDiscRMCLp encUnary))
    (snd encDiscRMCLp encUnary) 0

private lemma poly_bellmanList (γ : ℚ) :
    ComputableInPolyTime
      (fun x : DiscRMCLpInstance ↦
        let N := x.costs.length
        (List.range N).map fun s ↦
          let c_s := x.costs.getD s 0
          let sumTerm := tokSum ((List.range N).map fun t ↦
            tokMul (tokVar (idxTau N s t)) (tokVar (idxV N t)))
          let lhs := tokSub
            (tokSub (tokMul (tokConst ((c_s.den * γ.den : ℕ) : ℤ)) (tokVar (idxV N s)))
              (tokConst (c_s.num * (γ.den : ℤ))))
            (tokMul (tokConst ((c_s.den : ℤ) * γ.num)) sumTerm)
          tokEqZero lhs)
      encDiscRMCLp (encList (encList encFormulaToken)) := by
  have hsum1 := poly_tokSum (mapWith (poly_tokMul poly_varTau2 poly_varV2) id'
    (poly_range poly_costsLen1))
  have hc1 := poly_tokConst
    (intBin_natCast.comp (binary_mul' (rat_den.comp poly_cost1) (const γ.den)))
  have hc2 := poly_tokConst (intBin_mul' (rat_num.comp poly_cost1) (const (γ.den : ℤ)))
  have hc3 := poly_tokConst
    (intBin_mul' (intBin_natCast.comp (rat_den.comp poly_cost1)) (const γ.num))
  exact mapWith
    (poly_tokEqZero (poly_tokSub (poly_tokSub (poly_tokMul hc1 poly_varV1) hc2)
      (poly_tokMul hc3 hsum1)))
    id' (poly_range poly_costsLen)

private lemma poly_pDen2 :
    ComputableInPolyTime
      (fun q : (DiscRMCLpInstance × ℕ) × ℕ ↦
        tokConst (((q.1.1.nominal.getD q.1.2 []).getD q.2 0).den : ℤ))
      (encPair (encPair encDiscRMCLp encUnary) encUnary) (encList encTermToken) :=
  poly_tokConst (intBin_natCast.comp (rat_den.comp poly_nomEntry2))

private lemma poly_pNum2 :
    ComputableInPolyTime
      (fun q : (DiscRMCLpInstance × ℕ) × ℕ ↦
        tokConst ((q.1.1.nominal.getD q.1.2 []).getD q.2 0).num)
      (encPair (encPair encDiscRMCLp encUnary) encUnary) (encList encTermToken) :=
  poly_tokConst (rat_num.comp poly_nomEntry2)

private lemma poly_upTerm2 :
    ComputableInPolyTime
      (fun q : (DiscRMCLpInstance × ℕ) × ℕ ↦
        let pHat := (q.1.1.nominal.getD q.1.2 []).getD q.2 0
        tokSub
          (tokSub (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxTau q.1.1.costs.length q.1.2 q.2)))
            (tokConst pHat.num))
          (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxY q.1.1.costs.length q.1.2 q.2))))
      (encPair (encPair encDiscRMCLp encUnary) encUnary) (encList encTermToken) :=
  poly_tokSub (poly_tokSub (poly_tokMul poly_pDen2 poly_varTau2) poly_pNum2)
    (poly_tokMul poly_pDen2 poly_varY2)

private lemma poly_loTerm2 :
    ComputableInPolyTime
      (fun q : (DiscRMCLpInstance × ℕ) × ℕ ↦
        let pHat := (q.1.1.nominal.getD q.1.2 []).getD q.2 0
        tokSub
          (tokSub (tokConst pHat.num)
            (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxTau q.1.1.costs.length q.1.2 q.2))))
          (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxY q.1.1.costs.length q.1.2 q.2))))
      (encPair (encPair encDiscRMCLp encUnary) encUnary) (encList encTermToken) :=
  poly_tokSub (poly_tokSub poly_pNum2 (poly_tokMul poly_pDen2 poly_varTau2))
    (poly_tokMul poly_pDen2 poly_varY2)

private lemma poly_lpDiff1 (p : ℕ) :
    ComputableInPolyTime
      (fun r : DiscRMCLpInstance × ℕ ↦
        let δ_s := r.1.radii.getD r.2 0
        tokSub
          (tokMul (tokConst ((δ_s.den : ℤ) ^ p))
            (tokSum ((succRange r.1 r.1.costs.length r.2).map fun t ↦
              tokPow p (tokVar (idxY r.1.costs.length r.2 t)))))
          (tokConst (δ_s.num ^ p)))
      (encPair encDiscRMCLp encUnary) (encList encTermToken) :=
  poly_tokSub
    (poly_tokMul
      (poly_tokConst (intBin_pow' (intBin_natCast.comp (rat_den.comp poly_rad1)) (const p)))
      (poly_tokSum (mapWith (poly_tokPow p poly_varY2) id' poly_succRange1)))
    (poly_tokConst (intBin_pow' (rat_num.comp poly_rad1) (const p)))

private lemma poly_kktZero1 :
    ComputableInPolyTime
      (fun r : DiscRMCLpInstance × ℕ ↦
        (List.range r.1.costs.length).map fun t ↦
          let pHat := (r.1.nominal.getD r.2 []).getD t 0
          tokEqZero (tokSub (tokMul (tokConst (pHat.den : ℤ))
            (tokVar (idxTau r.1.costs.length r.2 t))) (tokConst pHat.num)))
      (encPair encDiscRMCLp encUnary) (encList (encList encFormulaToken)) :=
  mapWith (poly_tokEqZero (poly_tokSub (poly_tokMul poly_pDen2 poly_varTau2) poly_pNum2)) id'
    (poly_range poly_costsLen1)

private lemma poly_cSum1 :
    ComputableInPolyTime
      (fun r : DiscRMCLpInstance × ℕ ↦
        [tokEqZero (tokSub
          (tokSum ((succRange r.1 r.1.costs.length r.2).map fun t ↦
            tokVar (idxTau r.1.costs.length r.2 t)))
          (tokConst 1))])
      (encPair encDiscRMCLp encUnary) (encList (encList encFormulaToken)) :=
  (poly_tokEqZero
    (poly_tokSub (poly_tokSum (mapWith poly_varTau2 id' poly_succRange1))
      (const (tokConst 1)))).cons' (const [])

private lemma poly_cSupp :
    ComputableInPolyTime
      (fun r : DiscRMCLpInstance × ℕ ↦
        (nonSuccRange r.1 r.1.costs.length r.2).map fun t ↦
          tokEqZero (tokVar (idxTau r.1.costs.length r.2 t)))
      (encPair encDiscRMCLp encUnary) (encList (encList encFormulaToken)) :=
  mapWith (poly_tokEqZero poly_varTau2) id' poly_nonSuccRange1

private lemma poly_cNn :
    ComputableInPolyTime
      (fun r : DiscRMCLpInstance × ℕ ↦
        (List.range r.1.costs.length).map fun t ↦
          tokLeZero (tokNeg (tokVar (idxTau r.1.costs.length r.2 t))))
      (encPair encDiscRMCLp encUnary) (encList (encList encFormulaToken)) :=
  mapWith (poly_tokLeZero (poly_tokNeg poly_varTau2)) id' (poly_range poly_costsLen1)

private lemma poly_cUp :
    ComputableInPolyTime
      (fun r : DiscRMCLpInstance × ℕ ↦
        (List.range r.1.costs.length).map fun t ↦
          let pHat := (r.1.nominal.getD r.2 []).getD t 0
          tokLeZero (tokSub
            (tokSub (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxTau r.1.costs.length r.2 t)))
              (tokConst pHat.num))
            (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxY r.1.costs.length r.2 t)))))
      (encPair encDiscRMCLp encUnary) (encList (encList encFormulaToken)) :=
  mapWith (poly_tokLeZero poly_upTerm2) id' (poly_range poly_costsLen1)

private lemma poly_cLo :
    ComputableInPolyTime
      (fun r : DiscRMCLpInstance × ℕ ↦
        (List.range r.1.costs.length).map fun t ↦
          let pHat := (r.1.nominal.getD r.2 []).getD t 0
          tokLeZero (tokSub
            (tokSub (tokConst pHat.num)
              (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxTau r.1.costs.length r.2 t))))
            (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxY r.1.costs.length r.2 t)))))
      (encPair encDiscRMCLp encUnary) (encList (encList encFormulaToken)) :=
  mapWith (poly_tokLeZero poly_loTerm2) id' (poly_range poly_costsLen1)

private lemma poly_cLp (p : ℕ) :
    ComputableInPolyTime
      (fun r : DiscRMCLpInstance × ℕ ↦
        let δ_s := r.1.radii.getD r.2 0
        [tokLeZero (tokSub
          (tokMul (tokConst ((δ_s.den : ℤ) ^ p))
            (tokSum ((succRange r.1 r.1.costs.length r.2).map fun t ↦
              tokPow p (tokVar (idxY r.1.costs.length r.2 t)))))
          (tokConst (δ_s.num ^ p)))])
      (encPair encDiscRMCLp encUnary) (encList (encList encFormulaToken)) :=
  (poly_tokLeZero (poly_lpDiff1 p)).cons' (const [])

private lemma poly_dSign :
    ComputableInPolyTime
      (fun r : DiscRMCLpInstance × ℕ ↦
        ((succRange r.1 r.1.costs.length r.2).flatMap fun t ↦
          [tokLeZero (tokNeg (tokVar (idxMuNn r.1.costs.length r.2 t))),
           tokLeZero (tokNeg (tokVar (idxMuUp r.1.costs.length r.2 t))),
           tokLeZero (tokNeg (tokVar (idxMuLo r.1.costs.length r.2 t)))]) ++
          [tokLeZero (tokNeg (tokVar (idxMuLp r.1.costs.length r.2)))])
      (encPair encDiscRMCLp encUnary) (encList (encList encFormulaToken)) :=
  listAppend'
    (flatMapWith
      ((poly_tokLeZero (poly_tokNeg poly_varMuNn2)).cons'
        ((poly_tokLeZero (poly_tokNeg poly_varMuUp2)).cons'
          ((poly_tokLeZero (poly_tokNeg poly_varMuLo2)).cons' (const []))))
      id' poly_succRange1)
    ((poly_tokLeZero (poly_tokNeg poly_varMuLp1)).cons' (const []))

private lemma poly_csList (p : ℕ) :
    ComputableInPolyTime
      (fun r : DiscRMCLpInstance × ℕ ↦
        let δ_s := r.1.radii.getD r.2 0
        let lpDiff := tokSub
          (tokMul (tokConst ((δ_s.den : ℤ) ^ p))
            (tokSum ((succRange r.1 r.1.costs.length r.2).map fun t ↦
              tokPow p (tokVar (idxY r.1.costs.length r.2 t)))))
          (tokConst (δ_s.num ^ p))
        ((succRange r.1 r.1.costs.length r.2).flatMap fun t ↦
          let pHat := (r.1.nominal.getD r.2 []).getD t 0
          let upTerm := tokSub
            (tokSub (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxTau r.1.costs.length r.2 t)))
              (tokConst pHat.num))
            (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxY r.1.costs.length r.2 t)))
          let loTerm := tokSub
            (tokSub (tokConst pHat.num)
              (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxTau r.1.costs.length r.2 t))))
            (tokMul (tokConst (pHat.den : ℤ)) (tokVar (idxY r.1.costs.length r.2 t)))
          [tokEqZero (tokMul (tokVar (idxMuNn r.1.costs.length r.2 t))
             (tokNeg (tokVar (idxTau r.1.costs.length r.2 t)))),
           tokEqZero (tokMul (tokVar (idxMuUp r.1.costs.length r.2 t)) upTerm),
           tokEqZero (tokMul (tokVar (idxMuLo r.1.costs.length r.2 t)) loTerm)]) ++
          [tokEqZero (tokMul (tokVar (idxMuLp r.1.costs.length r.2)) lpDiff)])
      (encPair encDiscRMCLp encUnary) (encList (encList encFormulaToken)) :=
  listAppend'
    (flatMapWith
      ((poly_tokEqZero (poly_tokMul poly_varMuNn2 (poly_tokNeg poly_varTau2))).cons'
        ((poly_tokEqZero (poly_tokMul poly_varMuUp2 poly_upTerm2)).cons'
          ((poly_tokEqZero (poly_tokMul poly_varMuLo2 poly_loTerm2)).cons' (const []))))
      id' poly_succRange1)
    ((poly_tokEqZero (poly_tokMul poly_varMuLp1 (poly_lpDiff1 p))).cons' (const []))

private lemma poly_statList (p : ℕ) :
    ComputableInPolyTime
      (fun r : DiscRMCLpInstance × ℕ ↦
        (succRange r.1 r.1.costs.length r.2).flatMap fun t ↦
          let stTau := tokAdd
            (tokSub
              (tokAdd
                (tokSub (tokNeg (tokVar (idxV r.1.costs.length t)))
                  (tokVar (idxMuNn r.1.costs.length r.2 t)))
                (tokVar (idxMuUp r.1.costs.length r.2 t)))
              (tokVar (idxMuLo r.1.costs.length r.2 t)))
            (tokVar (idxNu r.1.costs.length r.2))
          let stY := tokAdd
            (tokSub (tokNeg (tokVar (idxMuUp r.1.costs.length r.2 t)))
              (tokVar (idxMuLo r.1.costs.length r.2 t)))
            (tokMul (tokMul (tokVar (idxMuLp r.1.costs.length r.2)) (tokConst (p : ℤ)))
              (tokPow (p - 1) (tokVar (idxY r.1.costs.length r.2 t))))
          [tokEqZero stTau, tokEqZero stY])
      (encPair encDiscRMCLp encUnary) (encList (encList encFormulaToken)) :=
  flatMapWith
    ((poly_tokEqZero
      (poly_tokAdd
        (poly_tokSub
          (poly_tokAdd (poly_tokSub (poly_tokNeg poly_varV2) poly_varMuNn2) poly_varMuUp2)
          poly_varMuLo2)
        poly_varNu2)).cons'
      ((poly_tokEqZero
        (poly_tokAdd (poly_tokSub (poly_tokNeg poly_varMuUp2) poly_varMuLo2)
          (poly_tokMul (poly_tokMul poly_varMuLp2 (const (tokConst (p : ℤ))))
            (poly_tokPow (p - 1) poly_varY2)))).cons' (const [])))
    id' poly_succRange1

private lemma poly_threshForm :
    ComputableInPolyTime
      (fun x : DiscRMCLpInstance ↦
        tokLeZero (tokSub (tokConst x.threshold.num)
          (tokMul (tokConst (x.threshold.den : ℤ))
            (tokVar (idxV x.costs.length (min x.costs.length x.queryState))))))
      encDiscRMCLp (encList encFormulaToken) :=
  poly_tokLeZero
    (poly_tokSub (poly_tokConst (rat_num.comp (encDiscRMCLp_threshold_polyTime id')))
      (poly_tokMul
        (poly_tokConst (intBin_natCast.comp (rat_den.comp (encDiscRMCLp_threshold_polyTime id'))))
        (poly_tokVar (binary_min_unary' poly_costsLen (encDiscRMCLp_queryState_polyTime id')))))

private lemma poly_emitValidFormulaTokens (p : ℕ) (γ : ℚ) :
    ComputableInPolyTime (emitValidFormulaTokens p γ) encDiscRMCLp (encList encFormulaToken) := by
  unfold emitValidFormulaTokens
  exact poly_tokConjList
    (listAppend'
      (listAppend' (poly_bellmanList γ)
        (flatMapWith
          ((rat_isZero' poly_rad1).ite' poly_kktZero1
            (listAppend'
              (listAppend'
                (listAppend'
                  (listAppend'
                    (listAppend'
                      (listAppend'
                        (listAppend' (listAppend' poly_cSum1 poly_cSupp) poly_cNn)
                        poly_cUp)
                      poly_cLo)
                    (poly_cLp p))
                  poly_dSign)
                (poly_csList p))
              (poly_statList p)))
          id' (poly_range poly_costsLen)))
      (poly_threshForm.cons' (const [])))

/-- Polynomial-time Turing machine certificate for `discRMCLpToETR p γ`. -/
theorem computableInPolyTime_discRMCLpToETR (p : ℕ) (γ : ℚ) :
    ComputableInPolyTime (discRMCLpToETR p γ) encDiscRMCLp encBits := by
  unfold discRMCLpToETR
  exact (of_eq (f := encList encFormulaToken) (encIn := encList encFormulaToken) (encOut := encBits)
    fun _ ↦ rfl).comp
    (computableInPolyTime_checkIsValid.ite (poly_emitValidFormulaTokens p γ) (const [tagFalse]))

end Papers.arxiv_2605_07459
