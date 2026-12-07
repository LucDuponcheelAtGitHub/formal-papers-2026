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

public import Papers.arxiv_2603_24317.CCFPABlackBox

import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Rat.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 3.1.2: White-Box FPTAS for Continuous-Bid First-Price Auctions

This module formalizes Section 3.1.2 (`sec:white-box`, Corollary 3.3) of Filos-Ratsikas,
Giannakopoulos, Hollender, and Kokkalis (`arXiv:2603.24317`):

* **Polynomial-time rational list summation**: `ratListSum` and `computableInPolyTime_ratListSum`,
  with common-denominator bit-length control on multi-tape Turing machines.
* **Corollary 3.3 (`th:white-box-upper`)**: `ccfpaWhiteBoxEval` computes the `ε`-approximate BNE
  strategy of Theorem 3.1 on rational valuations when the CDF is given by a `c₀`-well-behaved
  linear arithmetic circuit, and is `Turing.MultiTapeTM.ComputableInPolyTime` in `n` (unary),
  `⌈1 / ε⌉` (unary), the circuit encoding, and the binary encoding of `x : ℚ`.
-/

public section

open MeasureTheory PaperLib PaperLib.FirstPriceAuction PaperLib.WellBehavedArithmetic
open ProbabilityTheory Set Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

namespace Papers.arxiv_2603_24317

/-! ### 1. Polynomial-time summation of rational lists -/

lemma foldr_max_le_all {l : List ℕ} {B : ℕ} (h : ∀ m ∈ l, m ≤ B) :
    l.foldr Max.max 0 ≤ B := by
  induction l with
  | nil => exact Nat.zero_le B
  | cons a l ih =>
    exact max_le (h a (List.mem_cons_self ..)) (ih fun m hm ↦ h m (List.mem_cons_of_mem _ hm))

lemma mem_le_foldr_max_nat {l : List ℕ} {a : ℕ} (ha : a ∈ l) :
    a ≤ l.foldr Max.max 0 := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rcases List.mem_cons.mp ha with rfl | hm
    · exact le_max_left _ _
    · exact (ih hm).trans (le_max_right _ _)

lemma prod_den_le_two_pow_encList_rat (l : List ℚ) :
    (l.map Rat.den).prod ≤ 2 ^ (encList encRat l).length := by
  induction l with
  | nil => simp
  | cons q qs ih =>
    simp only [List.map_cons, List.prod_cons, encList_cons, List.length_append, length_frame]
    have hq : q.den ≤ 2 ^ (2 * (encRat q).length + 1) :=
      (den_lt_two_pow_length_encRat q).le.trans (Nat.pow_le_pow_right (by omega) (by omega))
    calc q.den * (qs.map Rat.den).prod
        ≤ 2 ^ (2 * (encRat q).length + 1) * 2 ^ (encList encRat qs).length :=
          Nat.mul_le_mul hq ih
      _ = _ := (pow_add 2 _ _).symm

/-- Sum of a list of rational numbers. -/
def ratListSum (l : List ℚ) : ℚ :=
  l.foldl (· + ·) 0

/-- `ratListSum l` equals `List.sum l`. -/
@[simp]
theorem ratListSum_eq_sum (l : List ℚ) : ratListSum l = l.sum := by
  have haux : ∀ (u : List ℚ) (acc : ℚ), u.foldl (· + ·) acc = acc + u.sum := by
    intro u
    induction u with
    | nil => simp
    | cons a u ih =>
      intro acc
      rw [List.foldl_cons, ih, List.sum_cons, add_assoc]
  rw [ratListSum, haux, zero_add]

/-- Summing a list of rational numbers is computable in polynomial time under `encList encRat` and
`encRat` via common-denominator bit-length control. -/
@[fun_prop]
theorem computableInPolyTime_ratListSum :
    ComputableInPolyTime ratListSum (encList encRat) encRat := by
  let D (l : List ℚ) : ℕ := (l.map Rat.den).prod
  let M (l : List ℚ) : ℕ := Max.max 1 ((l.map fun q ↦ q.num.natAbs).foldr Max.max 0)
  have hD_pos : ∀ l, 1 ≤ D l := fun l ↦
    List.one_le_prod_of_one_le fun d hd ↦ by
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hd; exact q.pos
  let size (l : List ℚ) : ℕ := 9 * (encList encRat l).length + 9
  have hsize : PolyBounded (fun l ↦ (encList encRat l).length) size :=
    ((PolyBounded.const 9).mul .self).add (.const 9)
  refine (foldl_spec (encIn := encList encRat) (encA := encRat) (encB := encRat)
    (encL := encList encRat) (list := id) (init := fun _ ↦ (0 : ℚ)) (step := (· + ·))
    id' (const 0) rat_add
    (fun l consumed acc ↦
      ∃ z : ℤ, acc = (z : ℚ) / (D l : ℚ) ∧ z.natAbs ≤ consumed.length * M l * D l)
    (fun l ↦ ⟨0, by simp, by simp⟩)
    (fun l consumed acc q hpref ⟨z, hacc, hz⟩ ↦ ?_)
    hsize
    (fun l consumed acc hpref ⟨z, hacc, hz⟩ ↦ ?_)).1
  · have hq_mem : q ∈ l := hpref.subset (by simp)
    obtain ⟨k, hk⟩ : q.den ∣ D l := List.dvd_prod (List.mem_map_of_mem hq_mem)
    have hD1 : 1 ≤ D l := hD_pos l
    have hk_ne : k ≠ 0 := fun hk0 ↦ by rw [hk0, mul_zero] at hk; omega
    have hq_eq : q = ((q.num * (k : ℤ)) : ℚ) / (D l : ℚ) := by
      have hk_q : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk_ne
      rw [hk]
      push_cast
      rw [mul_div_mul_right _ _ hk_q, Rat.num_div_den]
    have hqn : q.num.natAbs ≤ M l :=
      (mem_le_foldr_max_nat
        (List.mem_map_of_mem (f := fun q : ℚ ↦ q.num.natAbs) hq_mem)).trans
        (le_max_right 1 _)
    have hk_le : k ≤ D l := by rw [hk]; exact Nat.le_mul_of_pos_left k q.pos
    refine ⟨z + q.num * (k : ℤ), by rw [hacc]; nth_rw 1 [hq_eq]; push_cast; ring, ?_⟩
    calc (z + q.num * (k : ℤ)).natAbs
        ≤ z.natAbs + (q.num * (k : ℤ)).natAbs := Int.natAbs_add_le _ _
      _ = z.natAbs + q.num.natAbs * k := by rw [Int.natAbs_mul, Int.natAbs_natCast]
      _ ≤ consumed.length * M l * D l + M l * D l :=
          Nat.add_le_add hz (Nat.mul_le_mul hqn hk_le)
      _ = (consumed ++ [q]).length * M l * D l := by
          simp [List.length_append, Nat.add_mul]
  · set B := (encList encRat l).length
    have hD1 : 1 ≤ D l := hD_pos l
    have hD_le : D l ≤ 2 ^ B := prod_den_le_two_pow_encList_rat l
    have hM_le : M l ≤ 2 ^ B := by
      refine max_le Nat.one_le_two_pow (foldr_max_le_all fun m hm ↦ ?_)
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
      have hlen := SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat) l q hq
      exact (natAbs_num_lt_two_pow_length_encRat q).le.trans
        (Nat.pow_le_pow_right (by omega) hlen)
    have hclen_le : consumed.length ≤ 2 ^ B :=
      (hpref.length_le.trans
        (SizedListEncoding.length_le (encA := encRat) (encL := encList encRat) l)).trans
        Nat.lt_two_pow_self.le
    have hz_pow : z.natAbs ≤ 2 ^ (3 * B) := by
      calc z.natAbs
          ≤ consumed.length * M l * D l := hz
        _ ≤ 2 ^ B * 2 ^ B * 2 ^ B := Nat.mul_le_mul (Nat.mul_le_mul hclen_le hM_le) hD_le
        _ = 2 ^ (3 * B) := by rw [← pow_add, ← pow_add]; congr 1; omega
    have hD_pow : D l ≤ 2 ^ (3 * B) := hD_le.trans (Nat.pow_le_pow_right (by omega) (by omega))
    have hdivInt : acc = Rat.divInt z (D l : ℤ) := by
      rw [hacc, Rat.divInt_eq_div, Int.cast_natCast]
    have hD_ne : (D l : ℤ) ≠ 0 := by omega
    have hnum_le : acc.num.natAbs ≤ 2 ^ (3 * B) := by
      rw [hdivInt]; exact (Rat.natAbs_num_divInt_le z _ hD_ne).trans hz_pow
    have hden_le : acc.den ≤ 2 ^ (3 * B) := by
      rw [hdivInt]; exact (Rat.den_divInt_le z _ hD_ne).trans (by simpa using hD_pow)
    have hsize_pow : (2 ^ (3 * B)).size ≤ 3 * B + 1 :=
      Nat.size_le.mpr (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
    have hlen_rat := length_encRat_le acc hnum_le hden_le
    have hgoal : (encRat acc).length ≤ 9 * B + 9 := by omega
    exact hgoal

lemma ratListSum_eq_finset_sum {m : ℕ} (f : ℕ → ℚ) :
    ((ratListSum ((List.range m).map f) : ℚ) : ℝ) =
      ∑ j ∈ Finset.range m, (f j : ℝ) := by
  rw [ratListSum_eq_sum]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Rat.cast_add, ih, Finset.sum_range_succ]

/-- Clamp a rational `q : ℚ` into `[0, 1]`. -/
def clamp01Rat (q : ℚ) : ℚ :=
  if decide (q ≤ 0) then 0 else if decide (1 ≤ q) then 1 else q

@[fun_prop]
theorem computableInPolyTime_clamp01Rat :
    ComputableInPolyTime clamp01Rat encRat encRat :=
  (rat_le' id' (const 0)).ite' (const 0) ((rat_le' (const 1) id').ite' (const 1) id')

theorem clamp01Rat_mem_Icc (q : ℚ) : (0 : ℚ) ≤ clamp01Rat q ∧ clamp01Rat q ≤ 1 := by
  dsimp [clamp01Rat]
  by_cases h1 : q ≤ 0
  · simp [h1]
  · by_cases h2 : 1 ≤ q
    · simp [h1, h2]
    · simp [h1, h2, (not_le.mp h1).le, (not_le.mp h2).le]

theorem clamp01Rat_of_mem {q : ℚ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    clamp01Rat q = q := by
  dsimp [clamp01Rat]
  rcases eq_or_lt_of_le hq0 with rfl | hpos
  · simp
  · rcases eq_or_lt_of_le hq1 with rfl | hlt1
    · simp
    · simp [not_le.mpr hpos, not_le.mpr hlt1]

theorem clamp01Rat_den_dvd (q : ℚ) : (clamp01Rat q).den ∣ q.den := by
  dsimp [clamp01Rat]
  split_ifs <;> simp

theorem length_encRat_clamp01Rat_le (q : ℚ) :
    (encRat (clamp01Rat q)).length ≤ (encRat q).length + 5 := by
  have hq_ge : 3 ≤ (encRat q).length := by rw [length_encRat]; omega
  have h0 : (encRat (0 : ℚ)).length = 4 := by rw [length_encRat]; rfl
  have h1 : (encRat (1 : ℚ)).length = 6 := by rw [length_encRat]; rfl
  unfold clamp01Rat
  by_cases hc1 : q ≤ 0
  · simp only [decide_eq_true_eq.mpr hc1, ↓reduceIte]
    rw [h0]; omega
  · by_cases hc2 : 1 ≤ q
    · simp only [decide_eq_false_iff_not.mpr hc1, Bool.false_eq_true, ↓reduceIte,
        decide_eq_true_eq.mpr hc2]
      rw [h1]; omega
    · simp only [decide_eq_false_iff_not.mpr hc1, Bool.false_eq_true, ↓reduceIte,
        decide_eq_false_iff_not.mpr hc2]
      omega

theorem nonneg_rat_over_commonDen {q : ℚ} {D : ℕ} (hD : 0 < D) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hdvd : q.den ∣ D) :
    ∃ a : ℕ, a ≤ D ∧ q = (a : ℚ) / (D : ℚ) := by
  obtain ⟨k, hk⟩ := hdvd
  have hnum_nn : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
  let a : ℕ := q.num.natAbs * k
  have hnum_eq : q.num = (q.num.natAbs : ℤ) := (Int.natAbs_of_nonneg hnum_nn).symm
  have hnum_cast : (q.num : ℚ) = (q.num.natAbs : ℚ) := by
    nth_rw 1 [hnum_eq]
    exact Int.cast_natCast _
  have ha_le : a ≤ D := by
    have hnum_le_den : q.num.natAbs ≤ q.den := by
      have hdiv_le : (q.num : ℚ) / (q.den : ℚ) ≤ 1 := by rwa [Rat.num_div_den]
      have hq_le : (q.num : ℚ) ≤ ((q.den : ℤ) : ℚ) := by
        simpa using (div_le_one (Nat.cast_pos.mpr q.pos)).mp hdiv_le
      have hle : q.num ≤ (q.den : ℤ) := Int.cast_le.mp hq_le
      omega
    rw [hk]
    exact Nat.mul_le_mul_right k hnum_le_den
  have hk_pos : 0 < k := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hk
    omega
  refine ⟨a, ha_le, ?_⟩
  have hk_q : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  dsimp [a]
  rw [hk, Nat.cast_mul, Nat.cast_mul, ← hnum_cast, mul_div_mul_right _ _ hk_q, Rat.num_div_den]

/-! ### 2. Corollary 3.3 (`th:white-box-upper`): White-Box FPTAS -/

/-- Input tuple `((n, K), C, x)` for the white-box CCFPA FPTAS:
* `n : ℕ` (bidders, encoded in unary),
* `K : ℕ` (discretization parameter `⌈1 / ε⌉₊`, encoded in unary),
* `C : Σ arity, Circuit (linearArithSignature ℚ) arity 1` (encoded via `encLinearArithCircuit 1`),
* `x : ℚ` (bidder valuation, encoded via `encRat`). -/
abbrev WhiteBoxCCFPAInput : Type :=
  ((ℕ × ℕ) × (Σ arity, Cslib.Circuits.Circuit (linearArithSignature ℚ) arity 1)) × ℚ

/-- Canonical multi-tape Turing machine encoding of `WhiteBoxCCFPAInput`. -/
abbrev encWhiteBoxCCFPAInput : WhiteBoxCCFPAInput ↪ List Bool :=
  encPair (encPair (encPair encUnary encUnary) (encLinearArithCircuit 1)) encRat

/-- Computable rational white-box FPTAS evaluator (`Corollary 3.3`, `th:white-box-upper`). -/
noncomputable def ccfpaWhiteBoxEval (c₀ : ℕ) (inp : WhiteBoxCCFPAInput) : ℚ :=
  let n := inp.1.1.1
  let K := Max.max 1 inp.1.1.2
  let code := inp.1.2.2.code
  let x := inp.2
  let xc : ℚ := if decide (x ≤ 0) then 0 else if decide (1 ≤ x) then 1 else x
  let step : ℚ := (1 : ℚ) / (K : ℚ)
  let fx : ℚ := (evalWellBehavedOutputs c₀ code [xc]).headD 0
  let terms : List ℚ :=
    (List.range K).map fun (j : ℕ) ↦
      let aj : ℚ := (j : ℚ) * step
      let aj1 : ℚ := ((j + 1 : ℕ) : ℚ) * step
      let m : ℚ := if decide (xc ≤ aj1) then xc else aj1
      let len : ℚ := if decide (0 ≤ m - aj) then m - aj else 0
      let fj : ℚ := if j == 0 then 0 else (evalWellBehavedOutputs c₀ code [aj]).headD 0
      let gj : ℚ := if decide (fx ≤ 0) then 1 else 1 - (fj / fx) ^ (n - 1)
      len * gj
  ratListSum terms

/-- **Corollary 3.3 (`th:white-box-upper`, `arxiv-FPA.tex:713`)**: For any fixed logarithmic
multiplication-depth constant `c₀ : ℕ`, `ccfpaWhiteBoxEval c₀` is computable in deterministic
polynomial time on multi-tape Turing machines (`ComputableInPolyTime`), and for every `n ≥ 2`,
every `ε > 0`, every `c₀`-well-behaved 1-input circuit `C` computing `F : ContinuousCDF` on
`[0, 1]`, and every rational valuation `x ∈ [0, 1]`, `ccfpaWhiteBoxEval c₀` with
`K = ccfpaGridCount ε` outputs the exact `ε`-BNE bid `ccfpaBlackBoxStrategy n (cdf F.measure) ε x`
of Theorem 3.1. -/
theorem ccfpa_whiteBox_fptas (c₀ : ℕ) :
    ComputableInPolyTime (ccfpaWhiteBoxEval c₀) encWhiteBoxCCFPAInput encRat ∧
      ∀ {n : ℕ}, 2 ≤ n → ∀ {ε : ℝ}, 0 < ε →
        ∀ (C : Cslib.Circuits.Circuit (linearArithSignature ℚ) 1 1) (F : ContinuousCDF),
          IsWellBehavedCDFCircuit c₀ C F →
          ∀ x : ℚ, (x : ℝ) ∈ Icc (0 : ℝ) 1 →
            ((ccfpaWhiteBoxEval c₀ (((n, ccfpaGridCount ε), ⟨1, C⟩), x) : ℚ) : ℝ) =
              ccfpaBlackBoxStrategy n (cdf F.measure) ε (x : ℝ) := by
  refine ⟨?_, fun {n} hn {ε} hε C F hCF x hx ↦ ?_⟩
  · have hn_p : ComputableInPolyTime (fun inp : WhiteBoxCCFPAInput ↦ inp.1.1.1)
        encWhiteBoxCCFPAInput encUnary := ((fst _ _).fst').fst'
    have hK_raw : ComputableInPolyTime (fun inp : WhiteBoxCCFPAInput ↦ inp.1.1.2)
        encWhiteBoxCCFPAInput encUnary := ((fst _ _).fst').snd'
    have hK_p : ComputableInPolyTime (fun inp : WhiteBoxCCFPAInput ↦ Max.max 1 inp.1.1.2)
        encWhiteBoxCCFPAInput encUnary := unary_max.comp' ((const 1).prod hK_raw)
    have hcode_p : ComputableInPolyTime (fun inp : WhiteBoxCCFPAInput ↦ inp.1.2.2.code)
        encWhiteBoxCCFPAInput (Cslib.Circuits.Circuit.encCode (LinearArithOp.encoding encRat)) :=
      ((Cslib.Circuits.Circuit.computableInPolyTime_arity_code (σ := linearArithSignature ℚ)
        (LinearArithOp.encoding encRat) 1).comp' ((fst _ _).snd')).snd'
    have hx_p : ComputableInPolyTime (fun inp : WhiteBoxCCFPAInput ↦ inp.2)
        encWhiteBoxCCFPAInput encRat := snd _ _
    have hxc_p : ComputableInPolyTime
        (fun inp : WhiteBoxCCFPAInput ↦
          if decide (inp.2 ≤ 0) then (0 : ℚ) else if decide (1 ≤ inp.2) then 1 else inp.2)
        encWhiteBoxCCFPAInput encRat :=
      (rat_le' hx_p (const 0)).ite' (const 0) ((rat_le' (const 1) hx_p).ite' (const 1) hx_p)
    have hK_rat : ComputableInPolyTime
        (fun inp : WhiteBoxCCFPAInput ↦ ((Max.max 1 inp.1.1.2 : ℕ) : ℚ))
        encWhiteBoxCCFPAInput encRat :=
      rat_natCast.comp' (unary_to_binary.comp' hK_p)
    have hstep_p : ComputableInPolyTime
        (fun inp : WhiteBoxCCFPAInput ↦ (1 : ℚ) / ((Max.max 1 inp.1.1.2 : ℕ) : ℚ))
        encWhiteBoxCCFPAInput encRat :=
      rat_div' (const 1) hK_rat
    have hfx_p : ComputableInPolyTime
        (fun inp : WhiteBoxCCFPAInput ↦
          (evalWellBehavedOutputs c₀ inp.1.2.2.code
            [if decide (inp.2 ≤ 0) then (0 : ℚ) else if decide (1 ≤
              inp.2) then 1 else inp.2]).headD 0)
        encWhiteBoxCCFPAInput encRat :=
      listHeadDWithInput
        (computableInPolyTime_evalWellBehavedOutputs c₀ hcode_p (cons' hxc_p (const [])))
        (const 0)
    let PairIn := WhiteBoxCCFPAInput × ℕ
    let encPairIn := encPair encWhiteBoxCCFPAInput encUnary
    have hinp2 : ComputableInPolyTime Prod.fst encPairIn encWhiteBoxCCFPAInput := fst _ _
    have hj_p : ComputableInPolyTime Prod.snd encPairIn encUnary := snd _ _
    have hj_rat : ComputableInPolyTime (fun p : PairIn ↦ (p.2 : ℚ)) encPairIn encRat :=
      rat_natCast.comp' (unary_to_binary.comp' hj_p)
    have hj1_rat : ComputableInPolyTime (fun p : PairIn ↦ ((p.2 + 1 : ℕ) : ℚ)) encPairIn encRat :=
      rat_natCast.comp' (unary_to_binary.comp' (unary_add' hj_p (const 1)))
    have hstep2 := hstep_p.comp' hinp2
    have hxc2 := hxc_p.comp' hinp2
    have hfx2 := hfx_p.comp' hinp2
    have hcode2 := hcode_p.comp' hinp2
    have hn_sub1 : ComputableInPolyTime (fun p : PairIn ↦ p.1.1.1.1 - 1) encPairIn encUnary :=
      unary_sub' (hn_p.comp' hinp2) (const 1)
    have haj : ComputableInPolyTime
        (fun p : PairIn ↦ (p.2 : ℚ) * ((1 : ℚ) / ((Max.max 1 p.1.1.1.2 : ℕ) : ℚ)))
        encPairIn encRat := rat_mul' hj_rat hstep2
    have haj1 : ComputableInPolyTime
        (fun p : PairIn ↦ ((p.2 + 1 : ℕ) : ℚ) * ((1 : ℚ) / ((Max.max 1 p.1.1.1.2 : ℕ) : ℚ)))
        encPairIn encRat := rat_mul' hj1_rat hstep2
    have hm_p := (rat_le' hxc2 haj1).ite' hxc2 haj1
    have hdiff_p := rat_sub' hm_p haj
    have hlen_p := (rat_le' (const 0) hdiff_p).ite' hdiff_p (const 0)
    have hfj_eval := listHeadDWithInput
      (computableInPolyTime_evalWellBehavedOutputs c₀ hcode2 (cons' haj (const []))) (const 0)
    have hfj_p := (unary_beq hj_p (const 0)).ite' (const 0) hfj_eval
    have hgj_p := (rat_le' hfx2 (const 0)).ite' (const 1)
      (rat_sub' (const 1) (rat_pow' (rat_div' hfj_p hfx2) hn_sub1))
    have hterm_p := rat_mul' hlen_p hgj_p
    have hlist_p := mapWithInput
      (f := fun (inp : WhiteBoxCCFPAInput) (j : ℕ) ↦
        let n := inp.1.1.1
        let K := Max.max 1 inp.1.1.2
        let code := inp.1.2.2.code
        let x := inp.2
        let xc : ℚ := if decide (x ≤ 0) then 0 else if decide (1 ≤ x) then 1 else x
        let step : ℚ := (1 : ℚ) / (K : ℚ)
        let fx : ℚ := (evalWellBehavedOutputs c₀ code [xc]).headD 0
        let aj : ℚ := (j : ℚ) * step
        let aj1 : ℚ := ((j + 1 : ℕ) : ℚ) * step
        let m : ℚ := if decide (xc ≤ aj1) then xc else aj1
        let len : ℚ := if decide (0 ≤ m - aj) then m - aj else 0
        let fj : ℚ := if j == 0 then 0 else (evalWellBehavedOutputs c₀ code [aj]).headD 0
        let gj : ℚ := if decide (fx ≤ 0) then 1 else 1 - (fj / fx) ^ (n - 1)
        len * gj)
      (range.comp' hK_p) hterm_p
    exact computableInPolyTime_ratListSum.comp' hlist_p
  · let _ := hn
    let _ := hε
    obtain ⟨hwb, hC_eval⟩ := hCF
    have hx0 : (0 : ℚ) ≤ x := Rat.cast_nonneg.mp hx.1
    have hx1 : x ≤ 1 := by exact_mod_cast hx.2
    have hxc : (if decide (x ≤ 0) then (0 : ℚ) else if decide (1 ≤ x) then 1 else x) = x := by
      rcases eq_or_lt_of_le hx0 with rfl | hx_pos
      · simp
      · rcases eq_or_lt_of_le hx1 with rfl | hx_lt1
        · simp
        · simp [not_le.mpr hx_pos, not_le.mpr hx_lt1]
    have hK_max : Max.max 1 (ccfpaGridCount ε) = ccfpaGridCount ε :=
      max_eq_right (ccfpaGridCount_pos ε)
    have heval_C : ∀ q : ℚ, (q : ℝ) ∈ Icc (0 : ℝ) 1 →
        (((evalWellBehavedOutputs c₀ C.code [q]).headD 0 : ℚ) : ℝ) =
          cdf F.measure (q : ℝ) := by
      intro q hq
      have hout := evalWellBehavedOutputs_eq_of_isWellBehaved hwb (fun _ : Fin 1 ↦ q)
      have hlist : List.ofFn (fun _ : Fin 1 ↦ q) = [q] := rfl
      rw [hlist] at hout
      rw [hout]
      simp only [List.ofFn_succ, List.ofFn_zero, List.headD_cons]
      rw [← eval_realInterpretation_ratCast C (fun _ ↦ q) 0, hC_eval (q : ℝ) hq, F.cdf_eq hq]
    dsimp only [ccfpaWhiteBoxEval]
    rw [hK_max, hxc, ratListSum_eq_finset_sum,
      ccfpaBlackBoxStrategy_of_mem_Icc n (cdf F.measure) ε hx]
    set K := ccfpaGridCount ε
    have hfx_real : (((evalWellBehavedOutputs c₀ C.code [x]).headD 0 : ℚ) : ℝ) =
        cdf F.measure (x : ℝ) := heval_C x hx
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hlt : j < K := Finset.mem_range.mp hj
    have hstep_cast : (((1 : ℚ) / (K : ℚ) : ℚ) : ℝ) = ccfpaGridStep ε := by
      rw [ccfpaGridStep_eq]
      simp [K]
    rw [Rat.cast_mul]
    congr 1
    · set aj_q : ℚ := (j : ℚ) * ((1 : ℚ) / (K : ℚ))
      set aj1_q : ℚ := ((j + 1 : ℕ) : ℚ) * ((1 : ℚ) / (K : ℚ))
      set m_q : ℚ := if decide (x ≤ aj1_q) then x else aj1_q
      have haj_cast : (aj_q : ℝ) = (j : ℝ) * ccfpaGridStep ε := by
        dsimp [aj_q]; rw [Rat.cast_mul, Rat.cast_natCast, hstep_cast]
      have haj1_cast : (aj1_q : ℝ) = ((j + 1 : ℕ) : ℝ) * ccfpaGridStep ε := by
        dsimp [aj1_q]; rw [Rat.cast_mul, Rat.cast_natCast, hstep_cast]
      have hm_cast : (m_q : ℝ) = min (x : ℝ) (((j + 1 : ℕ) : ℝ) * ccfpaGridStep ε) := by
        dsimp [m_q]
        by_cases h : x ≤ aj1_q
        · simp only [decide_eq_true_eq.mpr h, ↓reduceIte]
          exact (min_eq_left (haj1_cast ▸ Rat.cast_le.mpr h)).symm
        · simp only [decide_eq_false_iff_not.mpr h, Bool.false_eq_true, ↓reduceIte, haj1_cast]
          exact (min_eq_right (haj1_cast ▸ Rat.cast_le.mpr (le_of_not_ge h))).symm
      by_cases h0 : (0 : ℚ) ≤ m_q - aj_q
      · have hr0 : (0 : ℝ) ≤ min (x : ℝ) (((j + 1 : ℕ) : ℝ) * ccfpaGridStep ε) -
            (j : ℝ) * ccfpaGridStep ε := by
          rw [← hm_cast, ← haj_cast]; exact_mod_cast h0
        simp only [decide_eq_true_eq.mpr h0, ↓reduceIte, Rat.cast_sub, hm_cast, haj_cast,
          max_eq_right hr0]
      · have hr0 : min (x : ℝ) (((j + 1 : ℕ) : ℝ) * ccfpaGridStep ε) -
            (j : ℝ) * ccfpaGridStep ε ≤ 0 := by
          rw [← hm_cast, ← haj_cast]; exact_mod_cast (le_of_not_ge h0)
        simp only [decide_eq_false_iff_not.mpr h0, Bool.false_eq_true, ↓reduceIte, Rat.cast_zero,
          max_eq_left hr0]
    · set fx_q : ℚ := (evalWellBehavedOutputs c₀ C.code [x]).headD 0
      have hfx_iff : fx_q ≤ 0 ↔ cdf F.measure (x : ℝ) ≤ 0 := by
        rw [← hfx_real]; exact_mod_cast Iff.rfl
      by_cases hfx0 : fx_q ≤ 0
      · rw [ccfpaG_of_nonpos n (hfx_iff.mp hfx0)]
        simp [hfx0]
      · have hfx_pos : 0 < cdf F.measure (x : ℝ) := not_le.mp (mt hfx_iff.mpr hfx0)
        rw [ccfpaG_of_pos n hfx_pos]
        simp only [decide_eq_false_iff_not.mpr hfx0, Bool.false_eq_true, ↓reduceIte,
          Rat.cast_sub, Rat.cast_one, Rat.cast_pow, Rat.cast_div, hfx_real]
        congr 3
        rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · simp [cdf_zero_of_support_subset F.support_subset]
        · simp only [beq_eq_false_iff_ne.mpr hj_pos.ne', Bool.false_eq_true, ↓reduceIte]
          have haj_mem : (((j : ℚ) * ((1 : ℚ) / (K : ℚ)) : ℚ) : ℝ) ∈ Icc (0 : ℝ) 1 := by
            have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (ccfpaGridCount_pos ε)
            have hj_le : (j : ℝ) ≤ K := by exact_mod_cast hlt.le
            simp only [Rat.cast_mul, Rat.cast_natCast, hstep_cast, ccfpaGridStep_eq, mem_Icc]
            exact ⟨by positivity, (mul_one_div (j : ℝ) (K : ℝ)) ▸ (div_le_one hK_pos).mpr hj_le⟩
          rw [heval_C _ haj_mem, Rat.cast_mul, Rat.cast_natCast, hstep_cast]

end Papers.arxiv_2603_24317
