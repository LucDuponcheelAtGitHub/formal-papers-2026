module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aris Filos-Ratsikas, Yiannis
   Giannakopoulos, Alexandros Hollender, Charalampos Kokkalis, "Efficient Equilibrium
   Computation in Symmetric First-Price Auctions", arXiv:2603.24317,
   https://arxiv.org/abs/2603.24317. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_24317.CCFPAWhiteBox

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Rat.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.2: Exact Polynomial-Time Equilibrium for Explicit Piecewise-Polynomial Priors

This module formalizes Section 3.2 (`sec:CCFPA-explicit`, Theorem 3.4) and Appendix B.2
(`app:ccfpa-poly-time-explicit-missing`) of Filos-Ratsikas, Giannakopoulos, Hollender, and Kokkalis
(`arXiv:2603.24317`):

* **Polynomial-time rational polynomial algebra**: `evalPolyRat`, `polyMulRat`, `polyPowRat`,
  `polyIntegralZero`, and `polySubRat`, with common-denominator bit-length bounds on multi-tape
  Turing machines.
* **Theorem 3.4 (`th:ccfpa-poly-time-explicit`)**: for a piecewise-polynomial CDF over rational
  breakpoints and rational coefficients of degree at most `d`, both:
  1. the succinct piecewise rational representation `(numCoeffs, denCoeffs)` of `β*` of numerator
     degree `≤ (n - 1) * d + 1` and denominator degree `≤ (n - 1) * d`
     (`ccfpaExplicitRationalRepr`),
     and
  2. exact rational evaluation `β*(x) ∈ ℚ` (`ccfpaExplicitEval`)
  are computable in deterministic polynomial time (`Turing.MultiTapeTM.ComputableInPolyTime`) in
  `n` (unary) and the binary encoding of the auction and `x`.
-/

public section

open MeasureTheory PaperLib PaperLib.FirstPriceAuction ProbabilityTheory Set
open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace Papers.arxiv_2603_24317

private lemma list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, List.getElem?_eq_getElem hi]

private lemma list_sum_map_range {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ((List.range m).map f).sum = ∑ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, ih, Finset.sum_range_succ]

/-- Evaluate a rational coefficient list `p = [c_0, ..., c_d]` at `x : ℚ` as
`∑_{ℓ} p[ℓ] * x ^ ℓ`. -/
def evalPolyRat (p : List ℚ) (x : ℚ) : ℚ :=
  ratListSum (p.zipIdx.map fun q ↦ q.1 * x ^ q.2)

private lemma evalPolyRat_eq_evalPolyCoeffs (p : List ℚ) (x : ℚ) :
    evalPolyRat p x = evalPolyCoeffs p x := by
  have haux : ∀ (u : List ℚ) (k : ℕ),
      ((List.zipIdx u k).map fun q ↦ q.1 * x ^ q.2).sum = x ^ k * evalPolyCoeffs u x := by
    intro u
    induction u with
    | nil => intro _; simp
    | cons c cs ih =>
      intro k
      rw [List.zipIdx_cons, List.map_cons, List.sum_cons, ih (k + 1), evalPolyCoeffs_cons,
        Rat.cast_id, pow_succ]
      ring
  rw [evalPolyRat, ratListSum_eq_sum, haux p 0, pow_zero, one_mul]

private lemma cast_evalPolyCoeffs_real (p : List ℚ) (x : ℚ) :
    ((evalPolyCoeffs p x : ℚ) : ℝ) = evalPolyCoeffs p (x : ℝ) := by
  induction p with
  | nil => simp
  | cons c cs ih =>
    simp only [evalPolyCoeffs_cons, Rat.cast_id, Rat.cast_add, Rat.cast_mul, ih]

private lemma intervalIntegral_evalPolyCoeffs (p : List ℚ) (a b : ℝ) :
    ∫ t in a..b, evalPolyCoeffs p t =
      evalPolyCoeffs ((0 : ℚ) :: (p.zipIdx.map fun q ↦ q.1 / ((q.2 + 1 : ℕ) : ℚ))) b -
        evalPolyCoeffs ((0 : ℚ) :: (p.zipIdx.map fun q ↦ q.1 / ((q.2 + 1 : ℕ) : ℚ))) a := by
  have hpoly_sum : ∀ (q : List ℚ) (t : ℝ),
      evalPolyCoeffs q t = ∑ i ∈ Finset.range q.length, (q.getD i 0 : ℝ) * t ^ i := by
    intro q
    induction q with
    | nil => intro t; simp
    | cons c cs ih =>
      intro t
      rw [evalPolyCoeffs_cons, ih t, List.length_cons, Finset.sum_range_succ',
        Finset.mul_sum]
      simp only [pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ, add_comm (c : ℝ)]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [pow_succ']; ring
  have hint_sum : ∀ (m : ℕ),
      IntervalIntegrable (fun t ↦ ∑ i ∈ Finset.range m, (p.getD i 0 : ℝ) * t ^ i) volume a b := by
    intro m; induction m with
    | zero => simp
    | succ m ihm =>
      simpa only [Finset.sum_range_succ] using
        ihm.add (((continuous_pow m).const_mul _).intervalIntegrable a b)
  have hsum_int : ∀ (m : ℕ),
      (∫ t in a..b, ∑ i ∈ Finset.range m, (p.getD i 0 : ℝ) * t ^ i) =
        ∑ i ∈ Finset.range m, ∫ t in a..b, (p.getD i 0 : ℝ) * t ^ i := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      simp_rw [Finset.sum_range_succ]
      rw [intervalIntegral.integral_add (hint_sum m)
        (((continuous_pow m).const_mul _).intervalIntegrable a b), ih]
  simp_rw [hpoly_sum]
  rw [hsum_int p.length]
  have hint_term : ∀ i ∈ Finset.range p.length,
      (∫ t in a..b, (p.getD i 0 : ℝ) * t ^ i) =
        ((p.getD i 0 / ((i + 1 : ℕ) : ℚ) : ℚ) : ℝ) * b ^ (i + 1) -
          ((p.getD i 0 / ((i + 1 : ℕ) : ℚ) : ℚ) : ℝ) * a ^ (i + 1) := by
    intro i _
    rw [intervalIntegral.integral_const_mul, integral_pow]
    push_cast
    ring
  rw [Finset.sum_congr rfl hint_term, Finset.sum_sub_distrib]
  set q := (0 : ℚ) :: (p.zipIdx.map fun r ↦ r.1 / ((r.2 + 1 : ℕ) : ℚ))
  have hq_len : q.length = p.length + 1 := by simp [q]
  have hq_eval : ∀ x : ℝ, ∑ i ∈ Finset.range q.length, (q.getD i 0 : ℝ) * x ^ i =
      ∑ i ∈ Finset.range p.length,
        ((p.getD i 0 / ((i + 1 : ℕ) : ℚ) : ℚ) : ℝ) * x ^ (i + 1) := by
    intro x
    rw [hq_len, Finset.sum_range_succ']
    simp only [q, List.getD_cons_zero, Rat.cast_zero, zero_mul, add_zero, List.getD_cons_succ]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlt : i < p.length := Finset.mem_range.mp hi
    have hlt_z : i < (p.zipIdx.map fun r ↦ r.1 / ((r.2 + 1 : ℕ) : ℚ)).length := by simp [hlt]
    rw [list_getD_eq_getElem _ _ hlt_z, List.getElem_map, List.getElem_zipIdx, zero_add,
      list_getD_eq_getElem _ _ hlt]
  rw [hq_eval b, hq_eval a]

/-- Polynomial multiplication of rational coefficient lists (`polyMulRat p q`). -/
def polyMulRat (p q : List ℚ) : List ℚ :=
  if p.isEmpty || q.isEmpty then []
  else
    (List.range (p.length + q.length - 1)).map fun ℓ ↦
      ratListSum (p.zipIdx.map fun ci ↦
        if decide (ci.2 ≤ ℓ ∧ ℓ - ci.2 < q.length) then
          ci.1 * q.getD (ℓ - ci.2) 0
        else 0)

private lemma evalPolyCoeffs_polyMulRat (p q : List ℚ) (x : ℚ) :
    evalPolyCoeffs (polyMulRat p q) x = evalPolyCoeffs p x * evalPolyCoeffs q x := by
  have hsum_fn : ∀ (r : List ℚ) (t : ℚ),
      evalPolyCoeffs r t = ∑ i ∈ Finset.range r.length, r.getD i 0 * t ^ i := by
    intro r
    induction r with
    | nil => intro t; simp
    | cons c cs ih =>
      intro t
      rw [evalPolyCoeffs_cons, Rat.cast_id, ih t, List.length_cons, Finset.sum_range_succ',
        Finset.mul_sum]
      simp only [pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ, add_comm c]
      congr 1
      refine Finset.sum_congr rfl fun (i : ℕ) _ ↦ ?_
      rw [pow_succ']; ring
  by_cases hp : p = []
  · subst hp; simp [polyMulRat]
  · by_cases hq : q = []
    · subst hq; simp [polyMulRat]
    · have hp_pos : 0 < p.length := List.length_pos_iff.mpr hp
      have hq_pos : 0 < q.length := List.length_pos_iff.mpr hq
      have hempty : (p.isEmpty || q.isEmpty) = false := by
        simp [hp, hq]
      rw [hsum_fn, hsum_fn, hsum_fn]
      simp only [polyMulRat, hempty, Bool.false_eq_true, ↓reduceIte, List.length_map,
        List.length_range]
      set N := p.length + q.length - 1
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum]
      have hprod_sum :
          (∑ i ∈ Finset.range p.length, ∑ j ∈ Finset.range q.length,
            p.getD i 0 * x ^ i * (q.getD j 0 * x ^ j)) =
          ∑ ℓ ∈ Finset.range N,
            (∑ i ∈ Finset.range p.length,
              if i ≤ ℓ ∧ ℓ - i < q.length then p.getD i 0 * q.getD (ℓ - i) 0 else 0) * x ^ ℓ := by
        rw [← Finset.sum_product']
        have hmaps : ∀ ij ∈ Finset.range p.length ×ˢ Finset.range q.length,
            ij.1 + ij.2 ∈ Finset.range N := by
          rintro ⟨i, j⟩ hij
          simp only [Finset.mem_product, Finset.mem_range] at hij ⊢
          omega
        rw [← Finset.sum_fiberwise_of_maps_to hmaps]
        refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
        rw [Finset.sum_mul]
        simp only [ite_mul, zero_mul, Finset.sum_ite, Finset.sum_const_zero, add_zero]
        refine Finset.sum_bij (fun ij _ ↦ ij.1) ?_ ?_ ?_ ?_
        · rintro ⟨i, j⟩ hij
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij ⊢
          exact ⟨hij.1.1, by omega, by omega⟩
        · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ (rfl : i₁ = i₂)
          simp only [Finset.mem_filter] at h₁ h₂
          ext; · rfl
          · omega
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_range] at hi
          exact ⟨(i, ℓ - i), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr hi.1, Finset.mem_range.mpr hi.2.2⟩,
              Nat.add_sub_of_le hi.2.1⟩, rfl⟩
        · rintro ⟨i, j⟩ hij
          simp only [Finset.mem_filter] at hij
          have hj_eq : ℓ - i = j := by omega
          have hsum_ij : i + j = ℓ := hij.2
          rw [hj_eq, ← hsum_ij, pow_add]
          ring
      rw [hprod_sum]
      refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
      congr 1
      have hlt : ℓ < N := Finset.mem_range.mp hℓ
      let coeffFn (k : ℕ) : ℚ :=
        ratListSum (p.zipIdx.map fun ci ↦
          if decide (ci.2 ≤ k ∧ k - ci.2 < q.length) then ci.1 * q.getD (k - ci.2) 0 else 0)
      have hlt_map : ℓ < ((List.range N).map coeffFn).length := by simp [hlt]
      rw [list_getD_eq_getElem _ _ hlt_map, List.getElem_map, List.getElem_range]
      dsimp only [coeffFn]
      rw [ratListSum_eq_sum]
      have hzip_eq : (p.zipIdx.map fun ci ↦
            if decide (ci.2 ≤ ℓ ∧ ℓ - ci.2 < q.length) then
              ci.1 * q.getD (ℓ - ci.2) 0
            else 0) =
          (List.range p.length).map fun i ↦
            if i ≤ ℓ ∧ ℓ - i < q.length then p.getD i 0 * q.getD (ℓ - i) 0 else 0 := by
        refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
        simp only [List.getElem_map, List.getElem_zipIdx, zero_add, List.getElem_range]
        have hi_lt : i < p.length := by simpa using hi2
        rw [list_getD_eq_getElem _ _ hi_lt]
        by_cases hcond : i ≤ ℓ ∧ ℓ - i < q.length <;> simp [hcond]
      rw [hzip_eq, list_sum_map_range]

/-- `polyMulRat` is computable in polynomial time on framed rational coefficient lists. -/
@[fun_prop]
theorem computableInPolyTime_polyMulRat :
    ComputableInPolyTime (fun pq : List ℚ × List ℚ ↦ polyMulRat pq.1 pq.2)
      (encPair (encList encRat) (encList encRat)) (encList encRat) := by
  let encIn := encPair (encList encRat) (encList encRat)
  have hp : ComputableInPolyTime Prod.fst encIn (encList encRat) := fst _ _
  have hq : ComputableInPolyTime Prod.snd encIn (encList encRat) := snd _ _
  have hempty : ComputableInPolyTime
      (fun pq : List ℚ × List ℚ ↦ pq.1.isEmpty || pq.2.isEmpty) encIn encBool := by
    have h1 := (listIsEmpty' encRat).comp' hp
    have h2 := (listIsEmpty' encRat).comp' hq
    exact (h1.ite' (const true) h2).of_enc_eq fun pq ↦ by
      cases pq.1.isEmpty <;> simp
  have hN : ComputableInPolyTime
      (fun pq : List ℚ × List ℚ ↦ pq.1.length + pq.2.length - 1) encIn encUnary :=
    unary_sub' (unary_add' ((length_list encRat).comp' hp) ((length_list encRat).comp' hq))
      (const 1)
  let enc1 := encPair encIn encUnary
  have hp1 : ComputableInPolyTime (fun x : (List ℚ × List ℚ) × ℕ ↦ x.1.1)
      enc1 (encList encRat) := hp.comp' (fst encIn encUnary)
  have hq1 : ComputableInPolyTime (fun x : (List ℚ × List ℚ) × ℕ ↦ x.1.2)
      enc1 (encList encRat) := hq.comp' (fst encIn encUnary)
  have hℓ1 : ComputableInPolyTime Prod.snd enc1 encUnary := snd _ _
  have hzip : ComputableInPolyTime (fun x : (List ℚ × List ℚ) × ℕ ↦ x.1.1.zipIdx)
      enc1 (encList (encPair encRat encUnary)) :=
    (zipIdx encRat).comp' hp1
  let enc2 := encPair enc1 (encPair encRat encUnary)
  have hℓ2 := hℓ1.comp' (fst enc1 (encPair encRat encUnary))
  have hq2 := hq1.comp' (fst enc1 (encPair encRat encUnary))
  have hci_val : ComputableInPolyTime (fun y : ((List ℚ × List ℚ) × ℕ) × (ℚ × ℕ) ↦ y.2.1)
      enc2 encRat := (snd _ _).fst'
  have hci_idx : ComputableInPolyTime (fun y : ((List ℚ × List ℚ) × ℕ) × (ℚ × ℕ) ↦ y.2.2)
      enc2 encUnary := (snd _ _).snd'
  have hdiff_idx := unary_sub' hℓ2 hci_idx
  have hqlen2 := (length_list encRat).comp' hq2
  have hcond : ComputableInPolyTime
      (fun y : ((List ℚ × List ℚ) × ℕ) × (ℚ × ℕ) ↦
        decide (y.2.2 ≤ y.1.2 ∧ y.1.2 - y.2.2 < y.1.1.2.length)) enc2 encBool := by
    have hc1 := unary_le' hci_idx hℓ2
    have hc2 := unary_lt.comp' (hdiff_idx.prod hqlen2)
    refine (hc1.ite' hc2 (const false)).of_enc_eq fun y ↦ ?_
    by_cases h : y.2.2 ≤ y.1.2 <;> simp [h]
  have hq_get : ComputableInPolyTime
      (fun y : ((List ℚ × List ℚ) × ℕ) × (ℚ × ℕ) ↦ y.1.1.2.getD (y.1.2 - y.2.2) 0)
      enc2 encRat :=
    listGetD_binary (0 : ℚ) hq2 (unary_to_binary.comp' hdiff_idx)
  have hprod_term := hcond.ite' (rat_mul' hci_val hq_get) (const 0)
  have hinner := computableInPolyTime_ratListSum.comp'
    (mapWithInput
      (f := fun (x : (List ℚ × List ℚ) × ℕ) (ci : ℚ × ℕ) ↦
        if decide (ci.2 ≤ x.2 ∧ x.2 - ci.2 < x.1.2.length) then
          ci.1 * x.1.2.getD (x.2 - ci.2) 0
        else 0)
      hzip hprod_term)
  have houter := mapWithInput
    (f := fun (pq : List ℚ × List ℚ) (ℓ : ℕ) ↦
      ratListSum (pq.1.zipIdx.map fun ci ↦
        if decide (ci.2 ≤ ℓ ∧ ℓ - ci.2 < pq.2.length) then
          ci.1 * pq.2.getD (ℓ - ci.2) 0
        else 0))
    (range.comp' hN) hinner
  exact hempty.ite' (const []) houter

/-- Raise a rational coefficient list `a` to unary power `m` (`polyPowRat a m`). -/
def polyPowRat (a : List ℚ) (m : ℕ) : List ℚ :=
  (fun acc ↦ polyMulRat acc a)^[m] [1]

private lemma length_polyMulRat_le (p q : List ℚ) :
    (polyMulRat p q).length ≤ p.length + q.length := by
  dsimp [polyMulRat]
  split_ifs
  · simp
  · simp

/-- Raising a rational polynomial `a` to unary power `m` is computable in polynomial time. -/
theorem computableInPolyTime_polyPowRat :
    ComputableInPolyTime (fun am : List ℚ × ℕ ↦ polyPowRat am.1 am.2)
      (encPair (encList encRat) encUnary) (encList encRat) := by
  let In := List ℚ × ℕ
  let encIn := encPair (encList encRat) encUnary
  have ha : ComputableInPolyTime Prod.fst encIn (encList encRat) := fst _ _
  have hm : ComputableInPolyTime Prod.snd encIn encUnary := snd _ _
  have hstep : ComputableInPolyTime (fun p : List ℚ × List ℚ ↦ polyMulRat p.2 p.1)
      (encPair (encList encRat) (encList encRat)) (encList encRat) :=
    computableInPolyTime_polyMulRat.comp' ((snd _ _).prod (fst _ _))
  let D (am : In) : ℕ := (am.1.map Rat.den).prod
  let M (am : In) : ℕ := Max.max 1 ((am.1.map fun q ↦ q.num.natAbs).foldr Max.max 0)
  let d1 (am : In) : ℕ := am.1.length + 1
  have hD_pos : ∀ am : In, 1 ≤ D am := fun am ↦
    List.one_le_prod_of_one_le fun d hd ↦ by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hd; exact q.pos
  let B (am : In) : ℕ := (encList encRat am.1).length + 1
  let size (am : In) : ℕ :=
    (am.2 * d1 am + 1) * (2 * (9 * (am.2 + 1) * B am + 6) + 1)
  have hd1_poly : PolyBounded (fun am : In ↦ (encIn am).length) d1 :=
    (((length_list encRat).comp ha).polyBounded).add (.const 1)
  have hB_poly : PolyBounded (fun am : In ↦ (encIn am).length) B :=
    ha.polyBounded_length.add (.const 1)
  have hsize_poly : PolyBounded (fun am : In ↦ (encIn am).length) size :=
    ((hm.polyBounded.mul hd1_poly).add (.const 1)).mul
      (((PolyBounded.const 2).mul
        ((((PolyBounded.const 9).mul (hm.polyBounded.add (.const 1))).mul hB_poly).add
          (.const 6))).add (.const 1))
  refine (iterateWith_spec (step := fun (a acc : List ℚ) ↦ polyMulRat acc a)
    ha hm (const [(1 : ℚ)]) hstep
    (fun am i acc ↦
      acc.length ≤ i * am.1.length + 1 ∧
      ∀ c ∈ acc, ∃ z : ℤ, c = (z : ℚ) / ((D am ^ i : ℕ) : ℚ) ∧
        z.natAbs ≤ (d1 am * M am * D am) ^ i)
    (fun am ↦ ⟨by simp, fun c hc ↦ by
      rw [List.mem_singleton.mp hc]
      exact ⟨1, by simp, by simp⟩⟩)
    (fun am i acc _ ⟨hlen_acc, hbd_acc⟩ ↦ ?_)
    hsize_poly
    (fun am i acc hi ⟨hlen_acc, hbd_acc⟩ ↦ ?_)).1
  · refine ⟨?_, fun c hc ↦ ?_⟩
    · calc (polyMulRat acc am.1).length
          ≤ acc.length + am.1.length := length_polyMulRat_le acc am.1
        _ ≤ (i * am.1.length + 1) + am.1.length := Nat.add_le_add_right hlen_acc _
        _ = (i + 1) * am.1.length + 1 := by ring
    · dsimp [polyMulRat] at hc
      split_ifs at hc with hemp
      · cases hc
      · obtain ⟨ℓ, -, rfl⟩ := List.mem_map.mp hc
        rw [ratListSum_eq_sum]
        have hterm_rep : ∀ ci ∈ acc.zipIdx,
            ∃ w : ℤ,
              (if decide (ci.2 ≤ ℓ ∧ ℓ - ci.2 < am.1.length) then
                ci.1 * am.1.getD (ℓ - ci.2) 0 else 0) =
                (w : ℚ) / ((D am ^ (i + 1) : ℕ) : ℚ) ∧
              (ci.2 ≤ ℓ ∧ ℓ - ci.2 < am.1.length →
                w.natAbs ≤ (d1 am * M am * D am) ^ i * (M am * D am)) ∧
              (¬(ci.2 ≤ ℓ ∧ ℓ - ci.2 < am.1.length) → w = 0) := by
          intro ci hci
          by_cases hcond : ci.2 ≤ ℓ ∧ ℓ - ci.2 < am.1.length
          · obtain ⟨idx, hidx_lt, hci_eq⟩ := List.getElem_of_mem hci
            have hidx_acc : idx < acc.length := by simpa using hidx_lt
            have hci_fst : ci.1 = acc[idx] := by simpa using (congrArg Prod.fst hci_eq).symm
            have hci_mem : ci.1 ∈ acc := hci_fst ▸ List.getElem_mem hidx_acc
            obtain ⟨z1, hz1_eq, hz1_bd⟩ := hbd_acc ci.1 hci_mem
            let q := am.1[ℓ - ci.2]'hcond.2
            have hq_mem : q ∈ am.1 := List.getElem_mem hcond.2
            obtain ⟨k, hk⟩ : q.den ∣ D am := List.dvd_prod (List.mem_map_of_mem hq_mem)
            have hD1 : 1 ≤ D am := hD_pos am
            have hk_ne : k ≠ 0 := fun hk0 ↦ by rw [hk0, mul_zero] at hk; omega
            have hq_eq : q = ((q.num * (k : ℤ)) : ℚ) / (D am : ℚ) := by
              have hk_q : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk_ne
              rw [hk]; push_cast; rw [mul_div_mul_right _ _ hk_q, Rat.num_div_den]
            have hqn : q.num.natAbs ≤ M am :=
              (mem_le_foldr_max_nat
                (List.mem_map_of_mem (f := fun q : ℚ ↦ q.num.natAbs) hq_mem)).trans
                (le_max_right 1 _)
            have hk_le : k ≤ D am := by rw [hk]; exact Nat.le_mul_of_pos_left k q.pos
            refine ⟨z1 * (q.num * (k : ℤ)), ?_, fun _ ↦ ?_, fun hn ↦ False.elim (hn hcond)⟩
            · simp only [decide_eq_true_eq.mpr hcond, ↓reduceIte, list_getD_eq_getElem _ _ hcond.2]
              change ci.1 * q = _
              rw [hz1_eq]; nth_rw 1 [hq_eq]; rw [pow_succ]; push_cast; rw [div_mul_div_comm]
            · rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast]
              exact Nat.mul_le_mul hz1_bd (Nat.mul_le_mul hqn hk_le)
          · exact ⟨0, by simp [hcond], fun hc ↦ False.elim (hcond hc), fun _ ↦ rfl⟩
        have hcount_le :
            (acc.zipIdx.countP fun ci ↦ decide (ci.2 ≤ ℓ ∧ ℓ - ci.2 < am.1.length)) ≤ d1 am := by
          have hmap_snd : (acc.zipIdx.map Prod.snd) = List.range acc.length :=
            List.ext_getElem (by simp) fun k _ _ ↦ by simp
          have hzip_eq : (acc.zipIdx.countP fun ci ↦ decide (ci.2 ≤ ℓ ∧ ℓ - ci.2 < am.1.length)) =
              ((List.range acc.length).countP fun idx ↦ decide (idx ≤ ℓ ∧
                ℓ - idx < am.1.length)) := by
            rw [← hmap_snd, List.countP_map]; rfl
          rw [hzip_eq, List.countP_eq_length_filter]
          let filt := (List.range acc.length).filter fun idx ↦ decide (idx ≤ ℓ ∧
            ℓ - idx < am.1.length)
          have hnodup : filt.Nodup := List.Nodup.filter _ List.nodup_range
          rw [← List.toFinset_card_of_nodup hnodup]
          have hinj : Finset.card filt.toFinset ≤ (Finset.range am.1.length).card := by
            refine Finset.card_le_card_of_injOn (fun idx ↦ ℓ - idx) (fun idx hidx ↦ ?_)
              (fun a ha b hb hab ↦ ?_)
            · have hmem := List.mem_filter.mp (List.mem_toFinset.mp hidx)
              exact Finset.mem_range.mpr (decide_eq_true_eq.mp hmem.2).2
            · have ha' := (decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp ha)).2).1
              have hb' := (decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_toFinset.mp hb)).2).1
              dsimp only at hab; omega
          rw [Finset.card_range] at hinj; dsimp [d1]; omega
        have hsum_clean : ∀ (L : List (ℚ × ℕ)),
            (∀ ci ∈ L, ci ∈ acc.zipIdx) →
            ∃ W : ℤ,
              (L.map fun ci ↦
                if decide (ci.2 ≤ ℓ ∧ ℓ - ci.2 < am.1.length) then
                  ci.1 * am.1.getD (ℓ - ci.2) 0 else 0).sum =
                (W : ℚ) / ((D am ^ (i + 1) : ℕ) : ℚ) ∧
              W.natAbs ≤
                (L.countP fun ci ↦ decide (ci.2 ≤ ℓ ∧ ℓ - ci.2 < am.1.length)) *
                  ((d1 am * M am * D am) ^ i * (M am * D am)) := by
          intro L
          induction L with
          | nil => intro _; exact ⟨0, by simp, by simp⟩
          | cons ci L ih =>
            intro hsub
            obtain ⟨W', hW'_eq, hW'_bd⟩ := ih fun x hx ↦ hsub x (List.mem_cons_of_mem _ hx)
            obtain ⟨w, hw_eq, hw_bd, hw_0⟩ := hterm_rep ci (hsub ci (List.mem_cons_self ..))
            refine ⟨w + W', ?_, ?_⟩
            · rw [List.map_cons, List.sum_cons, hw_eq, hW'_eq, ← add_div]; push_cast; ring
            · by_cases hcond : ci.2 ≤ ℓ ∧ ℓ - ci.2 < am.1.length
              · simp only [List.countP_cons, decide_eq_true_eq.mpr hcond, ↓reduceIte]
                calc (w + W').natAbs
                    ≤ w.natAbs + W'.natAbs := Int.natAbs_add_le _ _
                  _ ≤ (d1 am * M am * D am) ^ i * (M am * D am) +
                        (L.countP fun x ↦ decide (x.2 ≤ ℓ ∧ ℓ - x.2 < am.1.length)) *
                          ((d1 am * M am * D am) ^ i * (M am * D am)) :=
                      Nat.add_le_add (hw_bd hcond) hW'_bd
                  _ = _ := by ring
              · simp only [List.countP_cons, decide_eq_false_iff_not.mpr hcond, Bool.false_eq_true,
                  ↓reduceIte, hw_0 hcond, zero_add]
                exact hW'_bd
        obtain ⟨W, hW_eq, hW_bd⟩ := hsum_clean acc.zipIdx fun _ h ↦ h
        refine ⟨W, hW_eq, ?_⟩
        calc W.natAbs
            ≤ d1 am * ((d1 am * M am * D am) ^ i * (M am * D am)) :=
              hW_bd.trans (Nat.mul_le_mul_right _ hcount_le)
          _ = (d1 am * M am * D am) ^ (i + 1) := by rw [pow_succ]; ring
  · have hD1 : 1 ≤ D am := hD_pos am
    have hD_le : D am ≤ 2 ^ B am :=
      (prod_den_le_two_pow_encList_rat am.1).trans
        (Nat.pow_le_pow_right (by omega) (by dsimp [B]; omega))
    have hM_le : M am ≤ 2 ^ B am := by
      refine max_le Nat.one_le_two_pow (foldr_max_le_all fun m hm ↦ ?_)
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
      have hlen := SizedListEncoding.length_elem_le (encA := encRat) (encL :=
        encList encRat) am.1 q hq
      exact (natAbs_num_lt_two_pow_length_encRat q).le.trans
        (Nat.pow_le_pow_right (by omega) (hlen.trans (by dsimp [B]; omega)))
    have hd1_le : d1 am ≤ 2 ^ B am := by
      have hlen := SizedListEncoding.length_le (encA := encRat) (encL := encList encRat) am.1
      have : d1 am ≤ B am := by dsimp [d1, B]; omega
      exact this.trans Nat.lt_two_pow_self.le
    have hbase_le : d1 am * M am * D am ≤ 2 ^ (3 * B am) := by
      calc d1 am * M am * D am
          ≤ 2 ^ B am * 2 ^ B am * 2 ^ B am := Nat.mul_le_mul (Nat.mul_le_mul hd1_le hM_le) hD_le
        _ = 2 ^ (3 * B am) := by rw [← pow_add, ← pow_add]; congr 1; omega
    have helem : ∀ c ∈ acc, (encRat c).length ≤ 9 * (am.2 + 1) * B am + 6 := by
      intro c hc
      obtain ⟨z, hcz, hzb⟩ := hbd_acc c hc
      have hz_pow : z.natAbs ≤ 2 ^ (3 * (am.2 + 1) * B am) := by
        calc z.natAbs
            ≤ (d1 am * M am * D am) ^ i := hzb
          _ ≤ (2 ^ (3 * B am)) ^ (am.2 + 1) :=
              (Nat.pow_le_pow_left hbase_le i).trans
                (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega))
          _ = 2 ^ (3 * (am.2 + 1) * B am) := by rw [← pow_mul]; congr 1; ring
      have hden_pow : D am ^ i ≤ 2 ^ (3 * (am.2 + 1) * B am) := by
        calc D am ^ i
            ≤ (2 ^ B am) ^ (am.2 + 1) :=
              (Nat.pow_le_pow_left hD_le i).trans
                (Nat.pow_le_pow_right (Nat.two_pow_pos _) (by omega))
          _ = 2 ^ (B am * (am.2 + 1)) := (pow_mul 2 _ _).symm
          _ ≤ 2 ^ (3 * (am.2 + 1) * B am) := Nat.pow_le_pow_right (by omega) (by nlinarith)
      have hdiv : c = Rat.divInt z ((D am ^ i : ℕ) : ℤ) := by
        rw [hcz, Rat.divInt_eq_div, Int.cast_natCast]
      have hden_ne : ((D am ^ i : ℕ) : ℤ) ≠ 0 := by
        exact_mod_cast (pow_pos (by omega : 0 < D am) i).ne'
      have hnum_c : c.num.natAbs ≤ 2 ^ (3 * (am.2 + 1) * B am) := by
        rw [hdiv]; exact (Rat.natAbs_num_divInt_le z _ hden_ne).trans hz_pow
      have hden_c : c.den ≤ 2 ^ (3 * (am.2 + 1) * B am) := by
        rw [hdiv]; exact (Rat.den_divInt_le z _ hden_ne).trans (by simpa using hden_pow)
      have hsize_p : (2 ^ (3 * (am.2 + 1) * B am)).size ≤ 3 * (am.2 + 1) * B am + 1 :=
        Nat.size_le.mpr (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
      have hlen_c := length_encRat_le c hnum_c hden_c
      have hmul3 : 3 * (3 * (am.2 + 1) * B am) = 9 * (am.2 + 1) * B am := by ring
      omega
    rw [length_encList]
    calc (acc.map fun c ↦ 2 * (encRat c).length + 1).sum
        ≤ acc.length * (2 * (9 * (am.2 + 1) * B am + 6) + 1) := by
          simpa only [List.length_map, smul_eq_mul] using
            List.sum_le_length_nsmul (acc.map fun c ↦ 2 * (encRat c).length + 1)
              (2 * (9 * (am.2 + 1) * B am + 6) + 1) fun m hm ↦ by
                obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hm
                exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (helem c hc)) 1
      _ ≤ size am := by
          rw [show size am = (am.2 * (am.1.length + 1) + 1) *
            (2 * (9 * (am.2 + 1) * B am + 6) + 1) from rfl]
          refine Nat.mul_le_mul_right _ ?_
          calc acc.length ≤ i * am.1.length + 1 := hlen_acc
            _ ≤ am.2 * (am.1.length + 1) + 1 :=
                Nat.add_le_add_right (Nat.mul_le_mul hi (Nat.le_succ _)) 1

/-- Formal antiderivative vanishing at `0`: maps `[b_0, ..., b_D]` to `[0, b_0/1, b_1/2, ...]`. -/
def polyIntegralZero (b : List ℚ) : List ℚ :=
  (0 : ℚ) :: (b.zipIdx.map fun q ↦ q.1 / ((q.2 + 1 : ℕ) : ℚ))

/-- Coefficientwise subtraction of two rational polynomials `polySubRat p q`. -/
def polySubRat (p q : List ℚ) : List ℚ :=
  (List.range (Max.max p.length q.length)).map fun i ↦ p.getD i 0 - q.getD i 0

/-- Succinct piecewise rational representation of `β*` on each interval `[v_j, v_{j+1}]`
(`Theorem 3.4` footnote, `arxiv-FPA.tex:734` & `1474–1483`): returns the list of pairs
`(numCoeffs_j, denCoeffs_j)` of numerator degree `≤ (n - 1) * d + 1` and denominator degree
`≤ (n - 1) * d`. -/
def ccfpaExplicitRationalRepr (n : ℕ) (pts : List ℚ) (pieces : List (List ℚ)) :
    List (List ℚ × List ℚ) :=
  let bList : List (List ℚ) := pieces.map fun a ↦ polyPowRat a (n - 1)
  let BList : List (List ℚ) := bList.map polyIntegralZero
  (List.range pieces.length).map fun j ↦
    let bj := bList.getD j []
    let Bj := BList.getD j []
    let prefixInt : ℚ :=
      ratListSum ((List.range j).map fun r ↦
        let Br := BList.getD r []
        evalPolyRat Br (pts.getD (r + 1) 0) - evalPolyRat Br (pts.getD r 0))
    let cj0 : ℚ := prefixInt - evalPolyRat Bj (pts.getD j 0)
    let cj : List ℚ := cj0 :: Bj.tail
    let numj : List ℚ := polySubRat ((0 : ℚ) :: bj) cj
    (numj, bj)

/-- Exact rational evaluator for `β*(x)` on an explicit piecewise-polynomial CDF (`Theorem 3.4`,
`th:ccfpa-poly-time-explicit`). -/
def ccfpaExplicitEval (n : ℕ) (pts : List ℚ) (pieces : List (List ℚ)) (x : ℚ) : ℚ :=
  let reprs := ccfpaExplicitRationalRepr n pts pieces
  let idxOpt := (List.range pieces.length).find? fun j ↦
    decide (pts.getD j 0 ≤ x ∧ x ≤ pts.getD (j + 1) 0)
  match idxOpt with
  | none => x
  | some j =>
      let pair := reprs.getD j ([], [])
      let den := evalPolyRat pair.2 x
      if decide (den ≤ 0) then x else evalPolyRat pair.1 x / den

private lemma pts_mem_Icc {k d : ℕ} (P : PiecewisePolyCDF k d) (m : Fin (k + 2)) :
    (P.pts m : ℝ) ∈ Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [← Rat.cast_zero, ← P.pts_zero]
    exact Rat.cast_le.mpr (P.pts_strictMono.monotone (Fin.zero_le m))
  · rw [← Rat.cast_one, ← P.pts_last]
    exact Rat.cast_le.mpr (P.pts_strictMono.monotone (Fin.le_last m))

private lemma piecewisePolyCDF_raw_eq {k d : ℕ} (P : PiecewisePolyCDF k d)
    (j : Fin (k + 1)) {x : ℝ} (hx_seg : x ∈ Icc (P.pts j.castSucc : ℝ) (P.pts j.succ : ℝ)) :
    (if x ≤ 0 then (0 : ℝ) else if 1 ≤ x then 1
      else if h : ∃ i : Fin (k + 1), x ∈ Icc (P.pts i.castSucc : ℝ) (P.pts i.succ : ℝ) then
        evalPolyCoeffs (P.coeffs (Classical.choose h)) x else 0) =
      evalPolyCoeffs (P.coeffs j) x := by
  have hagree : ∀ (j₁ j₂ : Fin (k + 1)) (z : ℝ),
      z ∈ Icc (P.pts j₁.castSucc : ℝ) (P.pts j₁.succ : ℝ) →
      z ∈ Icc (P.pts j₂.castSucc : ℝ) (P.pts j₂.succ : ℝ) →
      evalPolyCoeffs (P.coeffs j₁) z = evalPolyCoeffs (P.coeffs j₂) z := by
    intro j₁ j₂ z h1 h2
    wlog hle : j₁ ≤ j₂ generalizing j₁ j₂
    · exact (this j₂ j₁ h2 h1 (le_of_not_ge hle)).symm
    rcases eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hpts_le : (P.pts j₁.succ : ℝ) ≤ (P.pts j₂.castSucc : ℝ) :=
        Rat.cast_le.mpr (P.pts_strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt))
      have hzeq : z = (P.pts j₁.succ : ℝ) := le_antisymm h1.2 (hpts_le.trans h2.1)
      have hpts_eq : P.pts j₁.succ = P.pts j₂.castSucc :=
        Rat.cast_injective (le_antisymm hpts_le (h2.1.trans (hzeq ▸ le_rfl)))
      have hj_val : j₂.val = j₁.val + 1 := by
        have := congrArg Fin.val (P.pts_strictMono.injective hpts_eq); dsimp at this; omega
      let j₀ : Fin k := ⟨j₁.val, by have := j₂.is_lt; omega⟩
      have hj₁_eq : j₁ = j₀.castSucc := rfl
      have hj₂_eq : j₂ = j₀.succ := Fin.ext hj_val
      rw [hzeq, hj₁_eq, hj₂_eq]
      simpa [cast_evalPolyCoeffs_real] using congrArg (Rat.cast : ℚ → ℝ) (P.continuous_at_knots j₀)
  have hx0 : 0 ≤ x := (pts_mem_Icc P j.castSucc).1.trans hx_seg.1
  have hx1 : x ≤ 1 := hx_seg.2.trans (pts_mem_Icc P j.succ).2
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp only [le_rfl, ↓reduceIte]
    have hj0 : j = 0 := by
      by_contra hne
      have : (0 : ℝ) < (P.pts j.castSucc : ℝ) := by
        rw [← Rat.cast_zero, ← P.pts_zero, Rat.cast_lt]
        exact P.pts_strictMono (Fin.pos_iff_ne_zero.mpr (Fin.castSucc_ne_zero_iff.mpr hne))
      linarith [hx_seg.1]
    subst hj0
    simpa [cast_evalPolyCoeffs_real] using (congrArg (Rat.cast : ℚ → ℝ) P.eval_zero).symm
  · rcases eq_or_lt_of_le hx1 with rfl | hx_lt1
    · simp only [not_le.mpr zero_lt_one, le_rfl, ↓reduceIte]
      have hjl : j = Fin.last k := by
        by_contra hne
        have hlt_l : j.succ < Fin.last (k + 1) := by
          have := j.is_lt; rw [Fin.lt_def]; simp [Fin.ext_iff] at hne ⊢; omega
        have : (P.pts j.succ : ℝ) < 1 := by
          have h1 : (1 : ℝ) = (P.pts (Fin.last (k + 1)) : ℝ) := by simp [P.pts_last]
          rw [h1, Rat.cast_lt]; exact P.pts_strictMono hlt_l
        linarith [hx_seg.2]
      subst hjl
      simpa [cast_evalPolyCoeffs_real] using (congrArg (Rat.cast : ℚ → ℝ) P.eval_one).symm
    · have hex : ∃ i : Fin (k + 1), x ∈ Icc (P.pts i.castSucc : ℝ) (P.pts i.succ : ℝ) :=
        ⟨j, hx_seg⟩
      simp only [not_le.mpr hx_pos, not_le.mpr hx_lt1, ↓reduceIte, hex, ↓reduceDIte]
      exact hagree _ j x (Classical.choose_spec hex) hx_seg

private lemma exists_piece_of_mem_Icc {k d : ℕ} (P : PiecewisePolyCDF k d)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    ∃ j : Fin (k + 1), x ∈ Icc (P.pts j.castSucc : ℝ) (P.pts j.succ : ℝ) := by
  classical
  let S_m : Finset (Fin (k + 2)) := Finset.univ.filter fun m : Fin (k + 2) ↦ x ≤ (P.pts m : ℝ)
  have hS_ne : S_m.Nonempty :=
    ⟨Fin.last (k + 1), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa [P.pts_last] using hx.2⟩⟩
  let m₀ : Fin (k + 2) := S_m.min' hS_ne
  have hm₀_le : x ≤ (P.pts m₀ : ℝ) := (Finset.mem_filter.mp (Finset.min'_mem S_m hS_ne)).2
  rcases eq_or_ne m₀ 0 with hm0 | hne
  · rw [hm0] at hm₀_le
    exact ⟨0, by simpa [P.pts_zero] using hx.1,
      hm₀_le.trans (Rat.cast_le.mpr (P.pts_strictMono.monotone (Fin.zero_le _)))⟩
  · obtain ⟨j, hj_eq⟩ := Fin.eq_succ_of_ne_zero hne
    rw [hj_eq] at hm₀_le
    refine ⟨j, ?_, hm₀_le⟩
    by_contra hlt
    have hmem : j.castSucc ∈ S_m := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_ge hlt⟩
    exact (hj_eq ▸ Fin.castSucc_lt_succ).not_ge (S_m.min'_le j.castSucc hmem)

/-- Continuous CDF induced by a valid `PiecewisePolyCDF k d`. -/
noncomputable def PiecewisePolyCDF.toContinuousCDF {k d : ℕ} (P : PiecewisePolyCDF k d) :
    ContinuousCDF where
  toFun x :=
    if x ≤ 0 then 0
    else if 1 ≤ x then 1
    else
      if h : ∃ j : Fin (k + 1), x ∈ Icc (P.pts j.castSucc : ℝ) (P.pts j.succ : ℝ) then
        evalPolyCoeffs (P.coeffs (Classical.choose h)) x
      else 0
  zero_eq := by simp
  one_eq := by simp
  mono := by
    have hchain : ∀ (m : ℕ) (hm : m ≤ k) (r : ℕ) (_ : r ≤ m),
        evalPolyCoeffs (P.coeffs ⟨r, by omega⟩) (P.pts ⟨r + 1, by omega⟩ : ℝ) ≤
          evalPolyCoeffs (P.coeffs ⟨m, by omega⟩) (P.pts ⟨m + 1, by omega⟩ : ℝ) := by
      intro m hm; induction m with
      | zero =>
        intro r hr
        have hr0 : r = 0 := by omega
        subst hr0; exact le_rfl
      | succ m ih =>
        intro r hr
        rcases eq_or_lt_of_le hr with rfl | _
        · exact le_rfl
        · have hprev := ih (by omega) r (by omega)
          let j₀ : Fin k := ⟨m, hm⟩
          have hknot := congrArg (Rat.cast : ℚ → ℝ) (P.continuous_at_knots j₀)
          simp only [cast_evalPolyCoeffs_real] at hknot
          have hle_pt : (P.pts j₀.succ.castSucc : ℝ) ≤ (P.pts j₀.succ.succ : ℝ) :=
            Rat.cast_le.mpr (P.pts_strictMono.monotone (Fin.castSucc_lt_succ (i := j₀.succ)).le)
          exact hprev.trans (hknot.trans_le
            (P.mono_pieces j₀.succ ⟨le_rfl, hle_pt⟩ ⟨hle_pt, le_rfl⟩ hle_pt))
    intro x hx y hy hxy
    obtain ⟨i, hxi⟩ := exists_piece_of_mem_Icc P hx
    obtain ⟨j, hyj⟩ := exists_piece_of_mem_Icc P hy
    dsimp only
    rw [piecewisePolyCDF_raw_eq P i hxi, piecewisePolyCDF_raw_eq P j hyj]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hx_end : evalPolyCoeffs (P.coeffs i) x ≤
          evalPolyCoeffs (P.coeffs i) (P.pts i.succ : ℝ) :=
        P.mono_pieces i hxi
          ⟨Rat.cast_le.mpr (P.pts_strictMono.monotone Fin.castSucc_lt_succ.le), le_rfl⟩ hxi.2
      let j_prev : Fin k := ⟨j.val - 1, by omega⟩
      have hmid : evalPolyCoeffs (P.coeffs i) (P.pts i.succ : ℝ) ≤
          evalPolyCoeffs (P.coeffs j_prev.castSucc) (P.pts j_prev.castSucc.succ : ℝ) := by
        have hraw := hchain (j.val - 1) (by omega) i.val (by omega)
        have hi1 : (⟨i.val, by omega⟩ : Fin (k + 1)) = i := Fin.ext rfl
        have hi2 : (⟨i.val + 1, by omega⟩ : Fin (k + 2)) = i.succ := Fin.ext rfl
        rwa [hi1, hi2] at hraw
      have hknot := congrArg (Rat.cast : ℚ → ℝ) (P.continuous_at_knots j_prev)
      simp only [cast_evalPolyCoeffs_real] at hknot
      have hj_eq : j_prev.succ = j := by ext; simp [j_prev]; omega
      have hj_pts : j_prev.castSucc.succ = j.castSucc := by ext; simp [j_prev]; omega
      have hy_start : evalPolyCoeffs (P.coeffs j) (P.pts j.castSucc : ℝ) ≤
          evalPolyCoeffs (P.coeffs j) y :=
        P.mono_pieces j
          ⟨le_rfl, Rat.cast_le.mpr (P.pts_strictMono.monotone Fin.castSucc_lt_succ.le)⟩ hyj hyj.1
      calc evalPolyCoeffs (P.coeffs i) x
          ≤ evalPolyCoeffs (P.coeffs i) (P.pts i.succ : ℝ) := hx_end
        _ ≤ evalPolyCoeffs (P.coeffs j_prev.castSucc) (P.pts j_prev.castSucc.succ : ℝ) := hmid
        _ = evalPolyCoeffs (P.coeffs j) (P.pts j.castSucc : ℝ) := by rw [hknot, hj_eq, hj_pts]
        _ ≤ evalPolyCoeffs (P.coeffs j) y := hy_start
    · exact P.mono_pieces i hxi hyj hxy
    · have hpts_le : (P.pts j.succ : ℝ) ≤ (P.pts i.castSucc : ℝ) :=
        Rat.cast_le.mpr (P.pts_strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hji))
      obtain rfl : x = y := le_antisymm hxy (hyj.2.trans (hpts_le.trans hxi.1))
      exact ((piecewisePolyCDF_raw_eq P i hxi).symm.trans (piecewisePolyCDF_raw_eq P j hyj)).le
  cont := by
    have hpoly_cont : ∀ q : List ℚ, Continuous (fun x : ℝ ↦ evalPolyCoeffs q x) := fun q ↦ by
      induction q with
      | nil => simp only [evalPolyCoeffs_nil]; exact continuous_const
      | cons c cs ih =>
        simp only [evalPolyCoeffs_cons]; exact continuous_const.add (continuous_id.mul ih)
    intro x _
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    classical
    have hδ_per_j : ∀ j : Fin (k + 1), ∃ δ > 0,
        ∀ y ∈ Icc (P.pts j.castSucc : ℝ) (P.pts j.succ : ℝ), dist y x < δ →
          dist (evalPolyCoeffs (P.coeffs j) y)
            (if x ≤ 0 then 0 else if 1 ≤ x then 1
              else if h : ∃ i : Fin (k + 1), x ∈ Icc (P.pts i.castSucc : ℝ) (P.pts i.succ : ℝ) then
                evalPolyCoeffs (P.coeffs (Classical.choose h)) x else 0) < ε := by
      intro j
      by_cases hxj : x ∈ Icc (P.pts j.castSucc : ℝ) (P.pts j.succ : ℝ)
      · rw [piecewisePolyCDF_raw_eq P j hxj]
        obtain ⟨δ, hδ, hcont_j⟩ :=
          Metric.continuousAt_iff.mp (hpoly_cont (P.coeffs j)).continuousAt ε hε
        exact ⟨δ, hδ, fun y _ hd ↦ hcont_j hd⟩
      · rcases lt_or_ge x (P.pts j.castSucc : ℝ) with hlt | hge
        · refine ⟨(P.pts j.castSucc : ℝ) - x, sub_pos.mpr hlt, fun y hy hd ↦ ?_⟩
          rw [Real.dist_eq, abs_of_nonneg (by linarith [hy.1])] at hd; linarith [hy.1]
        · have hgt : (P.pts j.succ : ℝ) < x := lt_of_not_ge fun hle ↦ hxj ⟨hge, hle⟩
          refine ⟨x - (P.pts j.succ : ℝ), sub_pos.mpr hgt, fun y hy hd ↦ ?_⟩
          rw [Real.dist_eq, abs_of_nonpos (by linarith [hy.2])] at hd; linarith [hy.2]
    let δ_fn (j : Fin (k + 1)) : ℝ := Classical.choose (hδ_per_j j)
    let δ := Finset.univ.inf' Finset.univ_nonempty δ_fn
    have hδ_min_pos : 0 < δ :=
      (Finset.lt_inf'_iff _).mpr fun j _ ↦ (Classical.choose_spec (hδ_per_j j)).1
    refine ⟨δ, hδ_min_pos, fun y hy hd ↦ ?_⟩
    obtain ⟨j, hyj⟩ := exists_piece_of_mem_Icc P hy
    rw [piecewisePolyCDF_raw_eq P j hyj]
    exact (Classical.choose_spec (hδ_per_j j)).2 y hyj
      (hd.trans_le (Finset.inf'_le δ_fn (Finset.mem_univ j)))

/-- On each interval `[pts j.castSucc, pts j.succ]`, `P.toContinuousCDF` agrees with
`evalPolyCoeffs (P.coeffs j)`. -/
theorem PiecewisePolyCDF.toContinuousCDF_eq_on_piece {k d : ℕ} (P : PiecewisePolyCDF k d)
    (j : Fin (k + 1)) {x : ℝ} (hx : x ∈ Icc (P.pts j.castSucc : ℝ) (P.pts j.succ : ℝ)) :
    P.toContinuousCDF x = evalPolyCoeffs (P.coeffs j) x :=
  piecewisePolyCDF_raw_eq P j hx

/-- Input tuple `((n, pts), pieces), x` for Theorem 3.4 (`th:ccfpa-poly-time-explicit`). -/
abbrev ExplicitCCFPAInput : Type :=
  ((ℕ × List ℚ) × List (List ℚ)) × ℚ

/-- Multi-tape Turing machine encoding of `ExplicitCCFPAInput`. -/
abbrev encExplicitCCFPAInput : ExplicitCCFPAInput ↪ List Bool :=
  encPair (encPair (encPair encUnary (encList encRat)) (encList (encList encRat))) encRat

private lemma computableInPolyTime_evalPolyRat :
    ComputableInPolyTime (fun px : List ℚ × ℚ ↦ evalPolyRat px.1 px.2)
      (encPair (encList encRat) encRat) encRat := by
  have hzip : ComputableInPolyTime (fun px : List ℚ × ℚ ↦ px.1.zipIdx)
      (encPair (encList encRat) encRat) (encList (encPair encRat encUnary)) :=
    (zipIdx encRat).comp' (fst _ _)
  have hterm : ComputableInPolyTime
      (fun y : (List ℚ × ℚ) × (ℚ × ℕ) ↦ y.2.1 * y.1.2 ^ y.2.2)
      (encPair (encPair (encList encRat) encRat) (encPair encRat encUnary)) encRat :=
    rat_mul' ((snd _ _).fst') (rat_pow' ((fst _ _).snd') ((snd _ _).snd'))
  exact computableInPolyTime_ratListSum.comp'
    (mapWithInput (f := fun (px : List ℚ × ℚ) (q : ℚ × ℕ) ↦ q.1 * px.2 ^ q.2) hzip hterm)

theorem computableInPolyTime_ccfpaExplicitRationalRepr :
    ComputableInPolyTime
      (fun inp : (ℕ × List ℚ) × List (List ℚ) ↦
        ccfpaExplicitRationalRepr inp.1.1 inp.1.2 inp.2)
      (encPair (encPair encUnary (encList encRat)) (encList (encList encRat)))
      (encList (encPair (encList encRat) (encList encRat))) := by
  have hpolyInt : ComputableInPolyTime polyIntegralZero (encList encRat) (encList encRat) := by
    have hzip : ComputableInPolyTime (fun b : List ℚ ↦ b.zipIdx)
        (encList encRat) (encList (encPair encRat encUnary)) := zipIdx encRat
    have hdiv_term : ComputableInPolyTime
        (fun y : List ℚ × (ℚ × ℕ) ↦ y.2.1 / ((y.2.2 + 1 : ℕ) : ℚ))
        (encPair (encList encRat) (encPair encRat encUnary)) encRat :=
      rat_div' ((snd _ _).fst')
        (rat_natCast.comp' (unary_to_binary.comp' (unary_add' ((snd _ _).snd') (const 1))))
    exact cons' (const 0)
      (mapWithInput (f := fun (_ : List ℚ) (q : ℚ × ℕ) ↦ q.1 / ((q.2 + 1 : ℕ) : ℚ)) hzip hdiv_term)
  have hpolySub : ComputableInPolyTime (fun pq : List ℚ × List ℚ ↦ polySubRat pq.1 pq.2)
      (encPair (encList encRat) (encList encRat)) (encList encRat) := by
    have hmax_len : ComputableInPolyTime
        (fun pq : List ℚ × List ℚ ↦ Max.max pq.1.length pq.2.length)
        (encPair (encList encRat) (encList encRat)) encUnary :=
      unary_max.comp' (((length_list encRat).comp' (fst _ _)).prod
        ((length_list encRat).comp' (snd _ _)))
    have hsub_i : ComputableInPolyTime
        (fun y : (List ℚ × List ℚ) × ℕ ↦ y.1.1.getD y.2 0 - y.1.2.getD y.2 0)
        (encPair (encPair (encList encRat) (encList encRat)) encUnary) encRat :=
      rat_sub'
        (listGetD_binary 0 ((fst _ _).fst') (unary_to_binary.comp' (snd _ _)))
        (listGetD_binary 0 ((fst _ _).snd') (unary_to_binary.comp' (snd _ _)))
    exact mapWithInput (f := fun (pq : List ℚ × List ℚ) (i : ℕ) ↦ pq.1.getD i 0 - pq.2.getD i 0)
      (range.comp' hmax_len) hsub_i
  let encReprIn := encPair (encPair encUnary (encList encRat)) (encList (encList encRat))
  have hn_r : ComputableInPolyTime
      (fun inp : (ℕ × List ℚ) × List (List ℚ) ↦ inp.1.1 - 1) encReprIn encUnary :=
    unary_sub' ((fst _ _).fst') (const 1)
  have hpts_r : ComputableInPolyTime
      (fun inp : (ℕ × List ℚ) × List (List ℚ) ↦ inp.1.2) encReprIn (encList encRat) :=
    (fst _ _).snd'
  have hpieces_r : ComputableInPolyTime
      (fun inp : (ℕ × List ℚ) × List (List ℚ) ↦ inp.2)
      encReprIn (encList (encList encRat)) := snd _ _
  have hbList : ComputableInPolyTime
      (fun inp : (ℕ × List ℚ) × List (List ℚ) ↦
        inp.2.map fun a ↦ polyPowRat a (inp.1.1 - 1))
      encReprIn (encList (encList encRat)) :=
    mapWithInput
      (f := fun (inp : (ℕ × List ℚ) × List (List ℚ)) (a : List ℚ) ↦ polyPowRat a (inp.1.1 - 1))
      hpieces_r
      (computableInPolyTime_polyPowRat.comp' ((snd _ _).prod (hn_r.comp' (fst _ _))))
  have hBList : ComputableInPolyTime
      (fun inp : (ℕ × List ℚ) × List (List ℚ) ↦
        (inp.2.map fun a ↦ polyPowRat a (inp.1.1 - 1)).map polyIntegralZero)
      encReprIn (encList (encList encRat)) :=
    mapWith (hpolyInt.comp' (snd encBool (encList encRat))) (const false) hbList
  have hplen : ComputableInPolyTime
      (fun inp : (ℕ × List ℚ) × List (List ℚ) ↦ inp.2.length) encReprIn encUnary :=
    (length_list (encList encRat)).comp' hpieces_r
  let encJ := encPair encReprIn encUnary
  let encJR := encPair encJ encUnary
  have hbj_j := listGetD_binary (encA := encList encRat) ([] : List ℚ)
    (hbList.comp' (fst encReprIn encUnary))
    (unary_to_binary.comp' (snd encReprIn encUnary))
  have hBj_j := listGetD_binary (encA := encList encRat) ([] : List ℚ)
    (hBList.comp' (fst encReprIn encUnary))
    (unary_to_binary.comp' (snd encReprIn encUnary))
  have hvj_j := listGetD_binary (encA := encRat) (0 : ℚ)
    (hpts_r.comp' (fst encReprIn encUnary))
    (unary_to_binary.comp' (snd encReprIn encUnary))
  have hBr_jr := listGetD_binary (encA := encList encRat) ([] : List ℚ) (encIn := encJR)
    ((hBList.comp' (fst encReprIn encUnary)).comp' (fst encJ encUnary))
    (unary_to_binary.comp' (snd encJ encUnary))
  have hvr_jr := listGetD_binary (encA := encRat) (0 : ℚ) (encIn := encJR)
    ((hpts_r.comp' (fst encReprIn encUnary)).comp' (fst encJ encUnary))
    (unary_to_binary.comp' (snd encJ encUnary))
  have hvr1_jr := listGetD_binary (encA := encRat) (0 : ℚ) (encIn := encJR)
    ((hpts_r.comp' (fst encReprIn encUnary)).comp' (fst encJ encUnary))
    (unary_to_binary.comp' (unary_add' (snd encJ encUnary) (const 1)))
  have hpref_term := rat_sub'
    (computableInPolyTime_evalPolyRat.comp' (hBr_jr.prod hvr1_jr))
    (computableInPolyTime_evalPolyRat.comp' (hBr_jr.prod hvr_jr))
  have hpref_sum := computableInPolyTime_ratListSum.comp'
    (mapWithInput
      (f := fun (jr : ((ℕ × List ℚ) × List (List ℚ)) × ℕ) (r : ℕ) ↦
        let Br := ((jr.1.2.map fun a ↦ polyPowRat a (jr.1.1.1 - 1)).map polyIntegralZero).getD
          r []
        evalPolyRat Br (jr.1.1.2.getD (r + 1) 0) - evalPolyRat Br (jr.1.1.2.getD r 0))
      (range.comp' (snd encReprIn encUnary)) hpref_term)
  have hcj0 := rat_sub' hpref_sum (computableInPolyTime_evalPolyRat.comp' (hBj_j.prod hvj_j))
  have hcj := cons' hcj0 ((listTail encRat).comp' hBj_j)
  have hnumj := hpolySub.comp' ((cons' (const 0) hbj_j).prod hcj)
  exact mapWithInput
    (f := fun (inp : (ℕ × List ℚ) × List (List ℚ)) (j : ℕ) ↦
      let bList := inp.2.map fun a ↦ polyPowRat a (inp.1.1 - 1)
      let BList := bList.map polyIntegralZero
      let bj := bList.getD j []
      let Bj := BList.getD j []
      let prefixInt := ratListSum ((List.range j).map fun r ↦
        let Br := BList.getD r []
        evalPolyRat Br (inp.1.2.getD (r + 1) 0) - evalPolyRat Br (inp.1.2.getD r 0))
      let cj0 := prefixInt - evalPolyRat Bj (inp.1.2.getD j 0)
      let cj := cj0 :: Bj.tail
      (polySubRat ((0 : ℚ) :: bj) cj, bj))
    (range.comp' hplen) (hnumj.prod hbj_j)

theorem computableInPolyTime_ccfpaExplicitEval :
    ComputableInPolyTime
      (fun inp : ExplicitCCFPAInput ↦ ccfpaExplicitEval inp.1.1.1 inp.1.1.2 inp.1.2 inp.2)
      encExplicitCCFPAInput encRat := by
  let encReprIn := encPair (encPair encUnary (encList encRat)) (encList (encList encRat))
  have hrepr_e := computableInPolyTime_ccfpaExplicitRationalRepr.comp' (fst encReprIn encRat)
  have hpts_e : ComputableInPolyTime (fun inp : ExplicitCCFPAInput ↦ inp.1.1.2)
      encExplicitCCFPAInput (encList encRat) := ((fst _ _).fst').snd'
  have hplen_e : ComputableInPolyTime (fun inp : ExplicitCCFPAInput ↦ inp.1.2.length)
      encExplicitCCFPAInput encUnary := (length_list (encList encRat)).comp' ((fst _ _).snd')
  have hx_e : ComputableInPolyTime Prod.snd encExplicitCCFPAInput encRat := snd _ _
  have hfind : ComputableInPolyTime
      (fun inp : ExplicitCCFPAInput ↦
        (List.range inp.1.2.length).find? fun j ↦
          decide (inp.1.1.2.getD j 0 ≤ inp.2 ∧ inp.2 ≤ inp.1.1.2.getD (j + 1) 0))
      encExplicitCCFPAInput (encOption encUnary) := by
    refine findWithInput (range.comp' hplen_e) ?_
    have hv_lo := listGetD_binary (encA := encRat) (0 : ℚ)
      (hpts_e.comp' (fst encExplicitCCFPAInput encUnary))
      (unary_to_binary.comp' (snd encExplicitCCFPAInput encUnary))
    have hv_hi := listGetD_binary (encA := encRat) (0 : ℚ)
      (hpts_e.comp' (fst encExplicitCCFPAInput encUnary))
      (unary_to_binary.comp' (unary_add' (snd encExplicitCCFPAInput encUnary) (const 1)))
    have hx_f := hx_e.comp' (fst encExplicitCCFPAInput encUnary)
    have hc1 := rat_le' hv_lo hx_f
    have hc2 := rat_le' hx_f hv_hi
    exact (hc1.ite' hc2 (const false)).of_enc_eq fun _ ↦ by simp
  have hpair_opt := listGetD_binary (encA := encPair (encList encRat) (encList encRat))
    (([] : List ℚ), ([] : List ℚ))
    (hrepr_e.comp' (fst encExplicitCCFPAInput encUnary))
    (unary_to_binary.comp' (snd encExplicitCCFPAInput encUnary))
  have hx_opt := hx_e.comp' (fst encExplicitCCFPAInput encUnary)
  have hden_opt := computableInPolyTime_evalPolyRat.comp' (hpair_opt.snd'.prod hx_opt)
  have hnum_opt := computableInPolyTime_evalPolyRat.comp' (hpair_opt.fst'.prod hx_opt)
  have hsome_branch := (rat_le' hden_opt (const 0)).ite' hx_opt (rat_div' hnum_opt hden_opt)
  exact (optionElimWithInput
    (body := fun (inp : ExplicitCCFPAInput) (j : ℕ) ↦
      let pair := (ccfpaExplicitRationalRepr inp.1.1.1 inp.1.1.2 inp.1.2).getD j ([], [])
      let den := evalPolyRat pair.2 inp.2
      if decide (den ≤ 0) then inp.2 else evalPolyRat pair.1 inp.2 / den)
    hfind hx_e (hsome_branch.of_enc_eq fun _ ↦ congrArg encRat rfl)).of_enc_eq fun inp ↦ by
    congr 1
    dsimp only [ccfpaExplicitEval]
    rcases (List.range inp.1.2.length).find? _ <;> rfl

/-- **Theorem 3.4 (`th:ccfpa-poly-time-explicit`, `arxiv-FPA.tex:727`)**:
1. Both the succinct piecewise rational representation `ccfpaExplicitRationalRepr` (numerator
   polynomials of degree `≤ (n - 1) * d + 1` and denominator polynomials of degree `≤ (n - 1) * d`)
   and exact point evaluation `ccfpaExplicitEval` are computable in deterministic polynomial time
   (`ComputableInPolyTime`) on multi-tape Turing machines.
2. For every `n ≥ 2`, every explicit piecewise-polynomial prior `P : PiecewisePolyCDF k d`, every
   piece `j : Fin (k + 1)`, and every `x ∈ [P.pts j.castSucc, P.pts j.succ]`:
   - `ccfpaExplicitRationalRepr` produces `(num_j, den_j)` with `num_j.length ≤ (n - 1) * d + 2`,
     `den_j.length ≤ (n - 1) * d + 1`, `evalPolyCoeffs den_j x = (cdf μ x) ^ (n - 1)`, and (for
     `supportInf μ < x`) `canonicalStrategy n μ x = evalPolyCoeffs num_j x / evalPolyCoeffs den_j
     x`;
   - for every rational `x_q : ℚ` with `(x_q : ℝ) ∈ [0, 1]`, `ccfpaExplicitEval` outputs the exact
     rational equilibrium bid `canonicalStrategy n P.toContinuousCDF.measure (x_q : ℝ)`. -/
theorem ccfpa_explicit_polyTime :
    ComputableInPolyTime
      (fun inp : (ℕ × List ℚ) × List (List ℚ) ↦
        ccfpaExplicitRationalRepr inp.1.1 inp.1.2 inp.2)
      (encPair (encPair encUnary (encList encRat)) (encList (encList encRat)))
      (encList (encPair (encList encRat) (encList encRat))) ∧
    ComputableInPolyTime
      (fun inp : ExplicitCCFPAInput ↦
        ccfpaExplicitEval inp.1.1.1 inp.1.1.2 inp.1.2 inp.2)
      encExplicitCCFPAInput encRat ∧
    ∀ {n k d : ℕ}, 2 ≤ n → ∀ (P : PiecewisePolyCDF k d),
      let μ := P.toContinuousCDF.measure
      let reprs := ccfpaExplicitRationalRepr n (List.ofFn P.pts) (List.ofFn P.coeffs)
      (∀ j : Fin (k + 1),
        let pair := reprs.getD j.val ([], [])
        pair.1.length ≤ (n - 1) * d + 2 ∧
        pair.2.length ≤ (n - 1) * d + 1 ∧
        ∀ x ∈ Icc (P.pts j.castSucc : ℝ) (P.pts j.succ : ℝ),
          evalPolyCoeffs pair.2 x = (cdf μ x) ^ (n - 1) ∧
          (supportInf μ < x →
            canonicalStrategy n μ x = evalPolyCoeffs pair.1 x / evalPolyCoeffs pair.2 x)) ∧
      (∀ x_q : ℚ, (x_q : ℝ) ∈ Icc (0 : ℝ) 1 →
        ((ccfpaExplicitEval n (List.ofFn P.pts) (List.ofFn P.coeffs) x_q : ℚ) : ℝ) =
          canonicalStrategy n μ (x_q : ℝ)) := by
  refine ⟨computableInPolyTime_ccfpaExplicitRationalRepr, computableInPolyTime_ccfpaExplicitEval,
    fun {n k d} hn P ↦ ?_⟩
  intro μ reprs
  have hpts_get : ∀ i : ℕ, (hi : i < k + 2) → (List.ofFn P.pts).getD i 0 = P.pts ⟨i, hi⟩ := by
    intro i hi
    have hlt : i < (List.ofFn P.pts).length := by simp [hi]
    rw [list_getD_eq_getElem _ _ hlt, List.getElem_ofFn]
  have hpow_len : ∀ (a : List ℚ) (m : ℕ), a.length ≤ d + 1 →
      (polyPowRat a m).length ≤ m * d + 1 := by
    intro a m ha
    induction m with
    | zero => simp [polyPowRat]
    | succ m ih =>
      rw [polyPowRat, Function.iterate_succ_apply']
      have hmul : ∀ p q : List ℚ, p ≠ [] → q ≠ [] →
          (polyMulRat p q).length = p.length + q.length - 1 := by
        intro p q hp hq
        have : (p.isEmpty || q.isEmpty) = false := by simp [hp, hq]
        simp [polyMulRat, this]
      by_cases ha0 : a = []
      · subst ha0; simp [polyMulRat]
      · by_cases hp0 : polyPowRat a m = []
        · rw [← polyPowRat, hp0]; simp [polyMulRat]
        · rw [← polyPowRat, hmul _ a hp0 ha0]
          have hp_pos : 1 ≤ (polyPowRat a m).length := List.length_pos_iff.mpr hp0
          have ha_pos : 1 ≤ a.length := List.length_pos_iff.mpr ha0
          have : (m + 1) * d + 1 = m * d + 1 + d := by ring
          omega
  have hpiece_props : ∀ j : Fin (k + 1),
      let pair := reprs.getD j.val ([], [])
      pair.1.length ≤ (n - 1) * d + 2 ∧
      pair.2.length ≤ (n - 1) * d + 1 ∧
      ∀ x ∈ Icc (P.pts j.castSucc : ℝ) (P.pts j.succ : ℝ),
        evalPolyCoeffs pair.2 x = (cdf μ x) ^ (n - 1) ∧
        (∫ t in (0 : ℝ)..x, (cdf μ t) ^ (n - 1)) =
          evalPolyCoeffs ((0 : ℚ) :: pair.2) x - evalPolyCoeffs pair.1 x := by
    intro j
    have hj_lt : j.val <
        (ccfpaExplicitRationalRepr n (List.ofFn P.pts) (List.ofFn P.coeffs)).length := by
      simp only [ccfpaExplicitRationalRepr, List.length_map, List.length_range, List.length_ofFn]
      exact j.is_lt
    set bList := (List.ofFn P.coeffs).map fun a ↦ polyPowRat a (n - 1)
    set BList := bList.map polyIntegralZero
    have hpair_eq : reprs.getD j.val ([], []) =
        (polySubRat ((0 : ℚ) :: bList.getD j.val [])
          ((ratListSum ((List.range j.val).map fun r ↦
              evalPolyRat (BList.getD r []) ((List.ofFn P.pts).getD (r + 1) 0) -
                evalPolyRat (BList.getD r []) ((List.ofFn P.pts).getD r 0)) -
            evalPolyRat (BList.getD j.val []) ((List.ofFn P.pts).getD j.val 0)) ::
            (BList.getD j.val []).tail),
         bList.getD j.val []) := by
      dsimp [reprs]
      rw [list_getD_eq_getElem _ _ hj_lt]
      simp only [ccfpaExplicitRationalRepr, List.getElem_map, List.getElem_range, bList, BList]
    rw [hpair_eq]
    have hbj_eq : ∀ i : Fin (k + 1), bList.getD i.val [] = polyPowRat (P.coeffs i) (n - 1) := by
      intro i
      have hi_lt : i.val < bList.length := by
        simp only [bList, List.length_map, List.length_ofFn]
        exact i.is_lt
      rw [list_getD_eq_getElem _ _ hi_lt]
      simp only [bList, List.getElem_map, List.getElem_ofFn, Fin.eta]
    have hBj_eq : ∀ i : Fin (k + 1),
        BList.getD i.val [] = polyIntegralZero (polyPowRat (P.coeffs i) (n - 1)) := by
      intro i
      have hi_lt : i.val < BList.length := by
        simp only [BList, bList, List.length_map, List.length_ofFn]
        exact i.is_lt
      rw [list_getD_eq_getElem _ _ hi_lt]
      simp only [BList, bList, List.getElem_map, List.getElem_ofFn, Fin.eta]
    have hbj_len : (bList.getD j.val []).length ≤ (n - 1) * d + 1 := by
      rw [hbj_eq j]
      exact hpow_len (P.coeffs j) (n - 1) (P.coeffs_len j)
    have hBj_len : (BList.getD j.val []).length ≤ (n - 1) * d + 2 := by
      rw [hBj_eq j]
      simp only [polyIntegralZero, List.length_cons, List.length_map, List.length_zipIdx]
      have := hpow_len (P.coeffs j) (n - 1) (P.coeffs_len j)
      omega
    have hnum_len : ∀ c0 : ℚ,
        (polySubRat ((0 : ℚ) :: bList.getD j.val [])
          (c0 :: (BList.getD j.val []).tail)).length ≤ (n - 1) * d + 2 := fun _ ↦ by
      simp only [polySubRat, List.length_map, List.length_range, List.length_cons, List.length_tail]
      omega
    refine ⟨hnum_len _, hbj_len, fun x hx ↦ ?_⟩
    have hpiece_pow : ∀ (i : Fin (k + 1)) (t : ℝ),
        t ∈ Icc (P.pts i.castSucc : ℝ) (P.pts i.succ : ℝ) →
        (cdf μ t) ^ (n - 1) = evalPolyCoeffs (polyPowRat (P.coeffs i) (n - 1)) t := by
      intro i t ht
      have ht01 : t ∈ Icc (0 : ℝ) 1 :=
        ⟨(pts_mem_Icc P i.castSucc).1.trans ht.1, ht.2.trans (pts_mem_Icc P i.succ).2⟩
      rw [P.toContinuousCDF.cdf_eq ht01, P.toContinuousCDF_eq_on_piece i ht]
      have hmul_r : ∀ (p q : List ℚ),
          evalPolyCoeffs (polyMulRat p q) t = evalPolyCoeffs p t * evalPolyCoeffs q t := by
        intro p q
        have hsum_r : ∀ (r : List ℚ),
            evalPolyCoeffs r t = ∑ idx ∈ Finset.range r.length, (r.getD idx 0 : ℝ) * t ^ idx := by
          intro r; induction r with
          | nil => simp
          | cons c cs ih =>
            rw [evalPolyCoeffs_cons, ih, List.length_cons, Finset.sum_range_succ',
              Finset.mul_sum]
            simp only [pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ,
              add_comm (c : ℝ)]
            congr 1; refine Finset.sum_congr rfl fun idx _ ↦ by rw [pow_succ']; ring
        by_cases hp : p = []
        · subst hp; simp [polyMulRat]
        · by_cases hq : q = []
          · subst hq; simp [polyMulRat]
          · have hempty : (p.isEmpty || q.isEmpty) = false := by simp [hp, hq]
            rw [hsum_r, hsum_r, hsum_r]
            simp only [polyMulRat, hempty, Bool.false_eq_true, ↓reduceIte, List.length_map,
              List.length_range]
            set N := p.length + q.length - 1
            rw [Finset.sum_mul]
            simp_rw [Finset.mul_sum]
            rw [← Finset.sum_product']
            have hmaps : ∀ ij ∈ Finset.range p.length ×ˢ Finset.range q.length,
                ij.1 + ij.2 ∈ Finset.range N := by
              rintro ⟨i₁, i₂⟩ hij
              simp only [Finset.mem_product, Finset.mem_range] at hij ⊢
              have := List.length_pos_iff.mpr hp
              have := List.length_pos_iff.mpr hq
              omega
            rw [← Finset.sum_fiberwise_of_maps_to hmaps]
            refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
            have hlt : ℓ < N := Finset.mem_range.mp hℓ
            let coeffFn (k : ℕ) : ℚ :=
              ratListSum (p.zipIdx.map fun ci ↦
                if decide (ci.2 ≤ k ∧ k - ci.2 < q.length) then ci.1 * q.getD (k - ci.2) 0 else 0)
            have hlt_m : ℓ < ((List.range N).map coeffFn).length := by simp [hlt]
            rw [list_getD_eq_getElem _ _ hlt_m, List.getElem_map, List.getElem_range]
            dsimp only [coeffFn]
            have hzip_map : (p.zipIdx.map fun ci ↦
                  if decide (ci.2 ≤ ℓ ∧ ℓ - ci.2 < q.length) then
                    ci.1 * q.getD (ℓ - ci.2) 0 else 0) =
                (List.range p.length).map fun idx ↦
                  if idx ≤ ℓ ∧ ℓ - idx < q.length then
                    p.getD idx 0 * q.getD (ℓ - idx) 0 else 0 := by
              refine List.ext_getElem (by simp) fun idx h1 h2 ↦ ?_
              have hidx : idx < p.length := by simpa using h2
              simp only [List.getElem_map, List.getElem_zipIdx, zero_add, List.getElem_range,
                list_getD_eq_getElem _ _ hidx]
              by_cases hc : idx ≤ ℓ ∧ ℓ - idx < q.length <;> simp [hc]
            rw [hzip_map, ratListSum_eq_finset_sum, Finset.sum_mul]
            have hpush : ∀ idx ∈ Finset.range p.length,
                (((if idx ≤ ℓ ∧ ℓ - idx < q.length then
                  p.getD idx 0 * q.getD (ℓ - idx) 0 else 0 : ℚ) : ℝ)) * t ^ ℓ =
                if idx ≤ ℓ ∧ ℓ - idx < q.length then
                  (p.getD idx 0 : ℝ) * t ^ idx * ((q.getD (ℓ - idx) 0 : ℝ) * t ^ (ℓ - idx))
                else 0 := by
              intro idx _
              by_cases hc : idx ≤ ℓ ∧ ℓ - idx < q.length
              · simp only [hc, and_self, ↓reduceIte, Rat.cast_mul]
                have hpow_add : t ^ ℓ = t ^ idx * t ^ (ℓ - idx) := by
                  rw [← pow_add, Nat.add_sub_of_le hc.1]
                rw [hpow_add]; ring
              · simp [hc]
            rw [Finset.sum_congr rfl hpush, Finset.sum_ite, Finset.sum_const_zero, add_zero]
            refine Finset.sum_bij (fun idx _ ↦ (idx, ℓ - idx)) ?_ ?_ ?_ ?_
            · intro idx hidx
              simp only [Finset.mem_filter, Finset.mem_range] at hidx
              exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
                ⟨Finset.mem_range.mpr hidx.1, Finset.mem_range.mpr hidx.2.2⟩,
                Nat.add_sub_of_le hidx.2.1⟩
            · intro a _ b _ hab
              exact congrArg Prod.fst hab
            · rintro ⟨i₁, i₂⟩ hij
              simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hij
              exact ⟨i₁, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hij.1.1, by omega, by omega⟩,
                Prod.ext rfl (by omega)⟩
            · intros; rfl
      have hpow_r : ∀ m : ℕ,
          evalPolyCoeffs (polyPowRat (P.coeffs i) m) t = (evalPolyCoeffs (P.coeffs i) t) ^ m := by
        intro m; induction m with
        | zero => simp [polyPowRat]
        | succ m ih =>
          rw [polyPowRat, Function.iterate_succ_apply', hmul_r, ← polyPowRat, ih, pow_succ]
      exact (hpow_r (n - 1)).symm
    refine ⟨by rw [hbj_eq j, hpiece_pow j x hx], ?_⟩
    have hsub_real : ∀ (p q : List ℚ),
        evalPolyCoeffs (polySubRat p q) x = evalPolyCoeffs p x - evalPolyCoeffs q x := by
      intro p q
      have hsum_fn : ∀ (r : List ℚ) (N : ℕ), r.length ≤ N →
          evalPolyCoeffs r x = ∑ i ∈ Finset.range N, (r.getD i 0 : ℝ) * x ^ i := by
        intro r; induction r with
        | nil => intro N _; simp
        | cons c cs ih =>
          intro N hN
          rcases N with _ | M
          · simp at hN
          · rw [evalPolyCoeffs_cons, ih M (by simp only [List.length_cons] at hN; omega),
              Finset.sum_range_succ', Finset.mul_sum]
            simp only [pow_zero, mul_one, List.getD_cons_zero, List.getD_cons_succ,
              add_comm (c : ℝ)]
            congr 1; refine Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ']; ring
      set N := Max.max p.length q.length
      rw [hsum_fn p N (le_max_left _ _), hsum_fn q N (le_max_right _ _),
        hsum_fn (polySubRat p q) N (by simp [polySubRat, N]), ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hlt : i < N := Finset.mem_range.mp hi
      have hlt_s : i < (polySubRat p q).length := by simp [polySubRat, N, hlt]
      rw [list_getD_eq_getElem _ _ hlt_s]
      simp only [polySubRat, List.getElem_map, List.getElem_range, Rat.cast_sub]
      ring
    rw [hsub_real, sub_sub_cancel]
    have hint_f : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ (cdf μ t) ^ (n - 1)) volume a b :=
      fun a b ↦ (Monotone.intervalIntegrable fun u v huv ↦
        pow_le_pow_left₀ (cdf_nonneg μ u) (monotone_cdf μ huv) (n - 1))
    let pt_clamped (r : ℕ) : Fin (k + 2) := ⟨min r (k + 1), by omega⟩
    have hsplit_j : (∫ t in (0 : ℝ)..x, (cdf μ t) ^ (n - 1)) =
        (∑ r ∈ Finset.range j.val,
          ∫ t in (P.pts (pt_clamped r) : ℝ)..(P.pts (pt_clamped (r + 1)) : ℝ),
            (cdf μ t) ^ (n - 1)) +
        ∫ t in (P.pts j.castSucc : ℝ)..x, (cdf μ t) ^ (n - 1) := by
      have hp0 : (0 : ℝ) = (P.pts (pt_clamped 0) : ℝ) := by
        have : pt_clamped 0 = 0 := Fin.ext rfl
        simp [this, P.pts_zero]
      rw [hp0]
      have hsum_adj := intervalIntegral.sum_integral_adjacent_intervals
        (a := fun r ↦ (P.pts (pt_clamped r) : ℝ)) (n := j.val)
        fun r _ ↦ hint_f _ _
      rw [hsum_adj]
      have hj_min : pt_clamped j.val = j.castSucc :=
        Fin.ext (min_eq_left (by have := j.is_lt; omega))
      rw [hj_min]
      exact (intervalIntegral.integral_add_adjacent_intervals (hint_f _ _) (hint_f _ _)).symm
    rw [hsplit_j]
    have hseg_int : ∀ (i : Fin (k + 1)) (y : ℝ),
        y ∈ Icc (P.pts i.castSucc : ℝ) (P.pts i.succ : ℝ) →
        (∫ t in (P.pts i.castSucc : ℝ)..y, (cdf μ t) ^ (n - 1)) =
          evalPolyCoeffs (BList.getD i.val []) y -
            evalPolyCoeffs (BList.getD i.val []) (P.pts i.castSucc : ℝ) := by
      intro i y hy
      have hcongr_int : ∫ t in (P.pts i.castSucc : ℝ)..y, (cdf μ t) ^ (n - 1) =
          ∫ t in (P.pts i.castSucc : ℝ)..y, evalPolyCoeffs (polyPowRat (P.coeffs i) (n - 1)) t := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hy.1] at ht
        exact hpiece_pow i t ⟨ht.1, ht.2.trans hy.2⟩
      rw [hcongr_int, intervalIntegral_evalPolyCoeffs, hBj_eq i, polyIntegralZero]
    have hlast_int := hseg_int j x hx
    have : j.val < k + 1 := j.is_lt
    have hpref_eq : (∑ r ∈ Finset.range j.val,
        ∫ t in (P.pts (pt_clamped r) : ℝ)..(P.pts (pt_clamped (r + 1)) : ℝ),
          (cdf μ t) ^ (n - 1)) =
        ((ratListSum ((List.range j.val).map fun r ↦
          evalPolyRat (BList.getD r []) ((List.ofFn P.pts).getD (r + 1) 0) -
            evalPolyRat (BList.getD r []) ((List.ofFn P.pts).getD r 0)) : ℚ) : ℝ) := by
      rw [ratListSum_eq_finset_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hlt : r < j.val := Finset.mem_range.mp hr
      let ir : Fin (k + 1) := ⟨r, by omega⟩
      have hpt0 : pt_clamped r = ir.castSucc := Fin.ext (min_eq_left (by omega))
      have hpt1 : pt_clamped (r + 1) = ir.succ := Fin.ext (min_eq_left (by omega))
      rw [hpt0, hpt1]
      have hir := hseg_int ir (P.pts ir.succ : ℝ)
        ⟨Rat.cast_le.mpr (P.pts_strictMono.monotone Fin.castSucc_lt_succ.le), le_rfl⟩
      rw [hpts_get (r + 1) (by omega), hpts_get r (by omega), Rat.cast_sub,
        evalPolyRat_eq_evalPolyCoeffs, evalPolyRat_eq_evalPolyCoeffs,
        cast_evalPolyCoeffs_real, cast_evalPolyCoeffs_real]
      exact hir
    rw [hpref_eq, hlast_int]
    have hBj_head : BList.getD j.val [] = (0 : ℚ) :: (BList.getD j.val []).tail := by
      rw [hBj_eq j, polyIntegralZero]; rfl
    have hBj_zero_head : evalPolyCoeffs (BList.getD j.val []) x =
        x * evalPolyCoeffs (BList.getD j.val []).tail x := by
      conv_lhs => rw [hBj_head]
      simp
    have hj_pts_eq : (List.ofFn P.pts).getD j.val 0 = P.pts j.castSucc :=
      hpts_get j.val (by omega)
    rw [evalPolyCoeffs_cons, ← hBj_zero_head, hj_pts_eq,
      Rat.cast_sub, evalPolyRat_eq_evalPolyCoeffs, cast_evalPolyCoeffs_real]
    ring
  refine ⟨fun j ↦ ?_, fun x_q hx_q ↦ ?_⟩
  · obtain ⟨hlen1, hlen2, hpt⟩ := hpiece_props j
    refine ⟨hlen1, hlen2, fun x hx ↦ ?_⟩
    obtain ⟨hden_eq, hint_eq⟩ := hpt x hx
    refine ⟨hden_eq, fun hx_gt ↦ ?_⟩
    have hx0 : 0 ≤ x := (supportInf_nonneg P.toContinuousCDF.support_subset).trans hx_gt.le
    have hid := cdf_pow_mul_sub_canonicalStrategy hn P.toContinuousCDF.support_subset hx0
    have hpos : 0 < evalPolyCoeffs (reprs.getD j.val ([], [])).2 x := by
      rw [hden_eq]
      exact pow_pos (cdf_pos_of_supportInf_lt P.toContinuousCDF.support_subset hx_gt) _
    have hx_mul : evalPolyCoeffs ((0 : ℚ) :: (reprs.getD j.val ([], [])).2) x =
        x * evalPolyCoeffs (reprs.getD j.val ([], [])).2 x := by
      simp
    rw [← hden_eq, hint_eq, hx_mul] at hid
    apply mul_left_cancel₀ hpos.ne'
    rw [mul_div_cancel₀ _ hpos.ne']
    linarith
  · dsimp [ccfpaExplicitEval]
    have hex_j : ∃ j ∈ List.range (List.ofFn P.coeffs).length,
        decide ((List.ofFn P.pts).getD j 0 ≤ x_q ∧
          x_q ≤ (List.ofFn P.pts).getD (j + 1) 0) = true := by
      classical
      have hx0 : (0 : ℚ) ≤ x_q := Rat.cast_nonneg.mp hx_q.1
      have hx1 : x_q ≤ 1 := by exact_mod_cast hx_q.2
      let S_m : Finset (Fin (k + 2)) :=
        Finset.univ.filter fun m : Fin (k + 2) ↦ x_q ≤ P.pts m
      have hS_ne : S_m.Nonempty :=
        ⟨Fin.last (k + 1), Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, by simpa [P.pts_last] using hx1⟩⟩
      let m₀ : Fin (k + 2) := S_m.min' hS_ne
      have hm₀_le : x_q ≤ P.pts m₀ := (Finset.mem_filter.mp (Finset.min'_mem S_m hS_ne)).2
      rcases eq_or_ne m₀ 0 with hm0 | hne
      · refine ⟨0, by simp, decide_eq_true_eq.mpr ⟨?_, ?_⟩⟩
        · rw [hpts_get 0 (by omega), show (⟨0, _⟩ : Fin (k + 2)) = 0 from rfl, P.pts_zero]
          exact hx0
        · rw [hm0] at hm₀_le; rw [hpts_get 1 (by omega)]
          exact hm₀_le.trans (P.pts_strictMono.monotone (Fin.zero_le _))
      · obtain ⟨j, hj_eq⟩ := Fin.eq_succ_of_ne_zero hne
        rw [hj_eq] at hm₀_le
        refine ⟨j.val, by simp [j.is_lt], decide_eq_true_eq.mpr ⟨?_, ?_⟩⟩
        · rw [hpts_get j.val (by omega)]; change P.pts j.castSucc ≤ x_q
          by_contra hlt
          have hmem : j.castSucc ∈ S_m :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (not_le.mp hlt).le⟩
          exact (hj_eq ▸ Fin.castSucc_lt_succ).not_ge (S_m.min'_le j.castSucc hmem)
        · rw [hpts_get (j.val + 1) (by omega)]; exact hm₀_le
    obtain ⟨j₀, hj₀_some⟩ : ∃ j₀,
        ((List.range (List.ofFn P.coeffs).length).find? fun j ↦
          decide ((List.ofFn P.pts).getD j 0 ≤ x_q ∧
            x_q ≤ (List.ofFn P.pts).getD (j + 1) 0)) = some j₀ :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex_j)
    rw [hj₀_some]
    have hj₀_mem := List.mem_of_find?_eq_some hj₀_some
    have hj₀_lt : j₀ < k + 1 := by simpa using List.mem_range.mp hj₀_mem
    have hj₀_true := List.find?_some hj₀_some
    have hj₀_cond := decide_eq_true_eq.mp hj₀_true
    rw [hpts_get j₀ (by omega), hpts_get (j₀ + 1) (by omega)] at hj₀_cond
    let jFin : Fin (k + 1) := ⟨j₀, hj₀_lt⟩
    have hx_seg : (x_q : ℝ) ∈ Icc (P.pts jFin.castSucc : ℝ) (P.pts jFin.succ : ℝ) :=
      ⟨Rat.cast_le.mpr hj₀_cond.1, Rat.cast_le.mpr hj₀_cond.2⟩
    obtain ⟨_, _, hpt⟩ := hpiece_props jFin
    obtain ⟨hden_eq, hint_eq⟩ := hpt (x_q : ℝ) hx_seg
    set pair := reprs.getD j₀ ([], [])
    change ((if decide (evalPolyRat pair.2 x_q ≤ 0) then x_q
      else evalPolyRat pair.1 x_q / evalPolyRat pair.2 x_q : ℚ) : ℝ) =
      canonicalStrategy n μ (x_q : ℝ)
    have hden_cast : ((evalPolyRat pair.2 x_q : ℚ) : ℝ) = (cdf μ (x_q : ℝ)) ^ (n - 1) := by
      rw [evalPolyRat_eq_evalPolyCoeffs, cast_evalPolyCoeffs_real]; exact hden_eq
    rcases le_or_gt (x_q : ℝ) (supportInf μ) with hle_vinf | hgt_vinf
    · have hcdf0 : cdf μ (x_q : ℝ) = 0 :=
        cdf_eq_zero_of_le_supportInf P.toContinuousCDF.support_subset hle_vinf
      have hden0 : evalPolyRat pair.2 x_q ≤ 0 := by
        rw [← Rat.cast_le (K := ℝ), hden_cast, hcdf0, zero_pow (by omega : n - 1 ≠ 0),
          Rat.cast_zero]
      split_ifs with hdec
      · exact (canonicalStrategy_of_le_supportInf n μ hle_vinf).symm
      · exact False.elim (hdec (decide_eq_true_eq.mpr hden0))
    · have hcdf_pos : 0 < (cdf μ (x_q : ℝ)) ^ (n - 1) :=
        pow_pos (cdf_pos_of_supportInf_lt P.toContinuousCDF.support_subset hgt_vinf) _
      have hden_pos : ¬(evalPolyRat pair.2 x_q ≤ 0) := by
        rw [← Rat.cast_le (K := ℝ), hden_cast, Rat.cast_zero]; exact not_le.mpr hcdf_pos
      split_ifs with hdec
      · exact False.elim (hden_pos (decide_eq_true_eq.mp hdec))
      · rw [Rat.cast_div, evalPolyRat_eq_evalPolyCoeffs, evalPolyRat_eq_evalPolyCoeffs,
          cast_evalPolyCoeffs_real, cast_evalPolyCoeffs_real]
        have hid := cdf_pow_mul_sub_canonicalStrategy hn P.toContinuousCDF.support_subset hx_q.1
        have hx_mul : evalPolyCoeffs ((0 : ℚ) :: pair.2) (x_q : ℝ) =
            (x_q : ℝ) * evalPolyCoeffs pair.2 (x_q : ℝ) := by simp
        rw [← hden_eq, hint_eq, hx_mul] at hid
        have hp2_pos : 0 < evalPolyCoeffs pair.2 (x_q : ℝ) := by rwa [hden_eq]
        apply mul_left_cancel₀ hp2_pos.ne'; rw [mul_div_cancel₀ _ hp2_pos.ne']; linarith

-- Non-vacuity witness for Theorem 3.4 on a 2-piece piecewise-quadratic CDF (`n = 3, k = 1, d = 2`).
theorem ccfpa_explicit_nonvacuous :
    ∃ P : PiecewisePolyCDF 1 2,
      ((ccfpaExplicitEval 3 (List.ofFn P.pts) (List.ofFn P.coeffs) (1 / 2) : ℚ) : ℝ) =
        canonicalStrategy 3 P.toContinuousCDF.measure (1 / 2 : ℝ) := by
  let P : PiecewisePolyCDF 1 2 :=
    { pts := ![0, 1 / 2, 1], coeffs := ![[0, 0, 1], [-1 / 2, 3 / 2, 0]]
      pts_zero := rfl, pts_last := rfl
      pts_strictMono := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp at hij ⊢; norm_num
      coeffs_len := fun j ↦ by fin_cases j <;> decide
      continuous_at_knots := fun j ↦ by fin_cases j; simp; norm_num
      eval_zero := by simp
      eval_one := by simp [Fin.last]; norm_num
      mono_pieces := fun j x hx y hy hxy ↦ by
        fin_cases j
        · simp at hx hy ⊢; nlinarith [hx.1]
        · simp at hx hy ⊢; linarith }
  exact ⟨P, by simpa using
    (ccfpa_explicit_polyTime.2.2 (n := 3) (by omega) P).2 (1 / 2 : ℚ) (by norm_num)⟩

end Papers.arxiv_2603_24317
