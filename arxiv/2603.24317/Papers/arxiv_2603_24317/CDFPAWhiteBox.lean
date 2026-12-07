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
public import Papers.arxiv_2603_24317.CDFPABlackBox

import CslibFrontier.Computability.Circuit.Encoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Foundations.Data.Nat.BinarySize
import CslibFrontier.Foundations.Data.Rat.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 (Part 3): White-Box Polynomial-Time Algorithm and Complete Theorem 4.1

This module formalizes the white-box polynomial-time Turing machine algorithm (`cdfpaWhiteBoxEval`)
and the complete statement of **Theorem 4.1** (`arxiv-FPA.tex:745`) across both the black-box
adaptive query model (`Cslib.OracleComp`) and the white-box well-behaved circuit model
(`Turing.MultiTapeTM.ComputableInPolyTime`) of Filos-Ratsikas, Giannakopoulos, Hollender, and
Kokkalis (`arXiv:2603.24317`):

* **Polynomial-time rational subroutines**: `clamp01Rat`, `evalPerturbedCDFRat`, `cdfWinProbRat`,
  `bisectInnerRat`, `compStratRat`, `cdfpaOuterRat`, and `cdfpaWhiteBoxEval`, certified as
  `Turing.MultiTapeTM.ComputableInPolyTime` in `n` (unary) and the binary encodings of the rational
  bids `B`, Lipschitz constant `L : ℚ`, accuracy parameter `ε : ℚ` (genuine FPAS in `log(1/ε)`), and
  well-behaved circuit `C`.
* **Theorem 4.1 (`cdfpa_whiteBox_main`, `cdfpa_main_theorem`)**: combines the black-box
  `poly(n, m, log L, log(1/ε), log(1/α))` adaptive query bound and the white-box deterministic
  polynomial-time Turing machine bound, producing a monotone, no-overbidding `ε`-approximate
  symmetric BNE.
* **Intended-domain joint non-vacuity (`cdfpa_main_nonvacuous`)**: concrete 2-bidder, 2-bid
  (`B = {0, 1/2}`) symmetric first-price auction under a quadratic well-behaved circuit CDF.
-/

public section

open MeasureTheory PaperLib PaperLib.FirstPriceAuction PaperLib.WellBehavedArithmetic
open ProbabilityTheory Set Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime
open scoped NNReal

namespace Papers.arxiv_2603_24317

/-! ### 1. Rational subroutines and bit-length invariants -/

private lemma list_getD_eq_getElem {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, List.getElem?_eq_getElem hi]

private lemma prod_den_pos (l : List ℚ) : 0 < (l.map Rat.den).prod :=
  Nat.zero_lt_one.trans_le <| List.one_le_prod_of_one_le fun d hd ↦ by
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hd
    exact q.pos

private lemma length_encRat_le_of_mem_Icc_dvd {s : ℚ} {D E : ℕ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hD_pos : 0 < D) (hdvd : s.den ∣ D) (hD_le : D ≤ 2 ^ E) :
    (encRat s).length ≤ 9 * E + 6 := by
  have hden_le : s.den ≤ 2 ^ E := (Nat.le_of_dvd hD_pos hdvd).trans hD_le
  have hnum_le : s.num.natAbs ≤ 2 ^ E := by
    have hdiv_le : (s.num : ℚ) / (s.den : ℚ) ≤ 1 := by rwa [Rat.num_div_den]
    have hle_den : s.num ≤ s.den :=
      Int.cast_le.mp (by simpa using (div_le_one (Nat.cast_pos.mpr s.pos)).mp hdiv_le)
    have hnn : 0 ≤ s.num := Rat.num_nonneg.mpr hs0
    exact (show s.num.natAbs ≤ s.den by omega).trans hden_le
  have hsize_p : (2 ^ E).size ≤ E + 1 :=
    Nat.size_le.mpr (Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self _))
  have hlen := length_encRat_le s hnum_le hden_le
  omega

private lemma length_encRat_div_nat_le {u D E : ℕ} {q : ℚ}
    (hu : u ≤ D) (hD_pos : 0 < D) (hD_le : D ≤ 2 ^ E) (hq : q = (u : ℚ) / (D : ℚ)) :
    (encRat q).length ≤ 9 * E + 6 := by
  have hdiv : q = Rat.divInt (u : ℤ) (D : ℤ) := by
    rw [hq, Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast]
  refine length_encRat_le_of_mem_Icc_dvd (hq ▸ by positivity)
    (hq ▸ (div_le_one (Nat.cast_pos.mpr hD_pos)).mpr (by exact_mod_cast hu)) hD_pos ?_ hD_le
  rw [hdiv]
  exact Int.ofNat_dvd.mp (Rat.den_dvd (u : ℤ) (D : ℤ))

/-- Evaluate the `δ₀`-perturbed circuit CDF `δ₀ * clamp01(x) + (1 - δ₀) * C(clamp01(x))` on `ℚ`. -/
noncomputable def evalPerturbedCDFRat (c₀ : ℕ) (code : List (LinearArithOp ℚ × List ℕ) × List ℕ)
    (δ₀ x : ℚ) : ℚ :=
  let xc := clamp01Rat x
  δ₀ * xc + (1 - δ₀) * (evalWellBehavedOutputs c₀ code [xc]).headD 0

/-- Evaluate `cdfWinProb n F' x y` on rationals using `evalPerturbedCDFRat`. -/
noncomputable def cdfWinProbRat (c₀ : ℕ) (code : List (LinearArithOp ℚ × List ℕ) × List ℕ)
    (δ₀ : ℚ) (n : ℕ) (x y : ℚ) : ℚ :=
  let fx := evalPerturbedCDFRat c₀ code δ₀ x
  let fy := evalPerturbedCDFRat c₀ code δ₀ y
  (1 / (n : ℚ)) * ratListSum ((List.range n).map fun j ↦ fx ^ j * fy ^ (n - 1 - j))

private lemma computableInPolyTime_cdfWinProbRat (c₀ : ℕ) {α : Type} {encIn : α ↪ List Bool}
    {code : α → List (LinearArithOp ℚ × List ℕ) × List ℕ} {δ₀ : α → ℚ} {n : α → ℕ} {x y : α → ℚ}
    (hcode : ComputableInPolyTime code encIn
      (Cslib.Circuits.Circuit.encCode (LinearArithOp.encoding encRat)))
    (hδ₀ : ComputableInPolyTime δ₀ encIn encRat) (hn : ComputableInPolyTime n encIn encUnary)
    (hx : ComputableInPolyTime x encIn encRat) (hy : ComputableInPolyTime y encIn encRat) :
    ComputableInPolyTime (fun a ↦ cdfWinProbRat c₀ (code a) (δ₀ a) (n a) (x a) (y a))
      encIn encRat := by
  have heval_pt : ∀ {z : α → ℚ}, ComputableInPolyTime z encIn encRat →
      ComputableInPolyTime (fun a ↦ evalPerturbedCDFRat c₀ (code a) (δ₀ a) (z a))
        encIn encRat := fun {z} hz ↦ by
    have hzc := computableInPolyTime_clamp01Rat.comp' hz
    have hraw := listHeadDWithInput
      (computableInPolyTime_evalWellBehavedOutputs c₀ hcode (cons' hzc (const []))) (const 0)
    exact rat_add' (rat_mul' hδ₀ hzc) (rat_mul' (rat_sub' (const 1) hδ₀) hraw)
  have hfx := heval_pt hx; have hfy := heval_pt hy
  have hfx2 := hfx.comp' (fst encIn encUnary)
  have hfy2 := hfy.comp' (fst encIn encUnary)
  have hn2 := hn.comp' (fst encIn encUnary)
  have hj2 : ComputableInPolyTime Prod.snd (encPair encIn encUnary) encUnary := snd _ _
  have hexp2 := unary_sub' (unary_sub' hn2 (const 1)) hj2
  have hterm := rat_mul' (rat_pow' hfx2 hj2) (rat_pow' hfy2 hexp2)
  have hsum := computableInPolyTime_ratListSum.comp'
    (mapWithInput
      (f := fun (a : α) (j : ℕ) ↦
        evalPerturbedCDFRat c₀ (code a) (δ₀ a) (x a) ^ j *
          evalPerturbedCDFRat c₀ (code a) (δ₀ a) (y a) ^ (n a - 1 - j))
      (range.comp' hn) hterm)
  exact rat_mul' (rat_div' (const 1) (rat_natCast.comp' (unary_to_binary.comp' hn))) hsum

private lemma cast_cdfWinProbRat {c₀ n : ℕ}
    {C : Cslib.Circuits.Circuit (linearArithSignature ℚ) 1 1} {F : ContinuousCDF}
    (hCF : IsWellBehavedCDFCircuit c₀ C F) {δ₀_q : ℚ}
    (hδ0 : 0 < (δ₀_q : ℝ)) (hδ1 : (δ₀_q : ℝ) < 1) (x y : ℚ) :
    ((cdfWinProbRat c₀ C.code δ₀_q n x y : ℚ) : ℝ) =
      cdfWinProb n (perturbedStronglyIncCDF F hδ0 hδ1)
        (clamp01Rat x : ℝ) (clamp01Rat y : ℝ) := by
  obtain ⟨hwb, hC_eval⟩ := hCF
  have hpert : ∀ z : ℚ,
      ((evalPerturbedCDFRat c₀ C.code δ₀_q z : ℚ) : ℝ) =
        perturbedStronglyIncCDF F hδ0 hδ1 (clamp01Rat z : ℝ) := fun z ↦ by
    set zc := clamp01Rat z
    have hzc_01 : (zc : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by exact_mod_cast (clamp01Rat_mem_Icc z).1, by exact_mod_cast (clamp01Rat_mem_Icc z).2⟩
    have hout := evalWellBehavedOutputs_eq_of_isWellBehaved hwb (fun _ : Fin 1 ↦ zc)
    have hlist : List.ofFn (fun _ : Fin 1 ↦ zc) = [zc] := rfl
    rw [hlist] at hout
    have hraw : (((evalWellBehavedOutputs c₀ C.code [zc]).headD 0 : ℚ) : ℝ) = F (zc : ℝ) := by
      rw [hout]
      simp only [List.ofFn_succ, List.ofFn_zero, List.headD_cons]
      rw [← eval_realInterpretation_ratCast C (fun _ ↦ zc) 0, hC_eval (zc : ℝ) hzc_01]
    dsimp [evalPerturbedCDFRat]
    rw [perturbedStronglyIncCDF_apply, congrArg Subtype.val (projIcc_of_mem zero_le_one hzc_01)]
    push_cast
    rw [hraw]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [cdfWinProbRat, cdfWinProb_zero]
  · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    apply mul_left_cancel₀ hn0
    rw [mul_cdfWinProb hn]
    dsimp [cdfWinProbRat]
    rw [Rat.cast_mul, ratListSum_eq_finset_sum, ← mul_assoc]
    have hcancel : (n : ℝ) * (((1 : ℚ) / (n : ℚ) : ℚ) : ℝ) = 1 := by
      push_cast
      exact mul_one_div_cancel hn0
    rw [hcancel, one_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    push_cast
    rw [hpert x, hpert y]

/-- Single rational inner bisection step. -/
noncomputable def bisectInnerStepRat (c₀ : ℕ) (code : List (LinearArithOp ℚ × List ℕ) × List ℕ)
    (δ₀ : ℚ) (n : ℕ) (b_lo s_hi U_hi : ℚ) (lh : ℚ × ℚ) : ℚ × ℚ :=
  let mid := (lh.1 + lh.2) / 2
  if decide ((s_hi - b_lo) * cdfWinProbRat c₀ code δ₀ n mid s_hi ≤ U_hi) then
    (mid, lh.2)
  else
    (lh.1, mid)

/-- `T_in` steps of rational inner bisection on
`[clamp01 b_lo, max (clamp01 b_lo) (clamp01 s_hi)]`. -/
noncomputable def bisectInnerRat (c₀ : ℕ) (code : List (LinearArithOp ℚ × List ℕ) × List ℕ)
    (δ₀ : ℚ) (n : ℕ) (b_lo s_hi U_hi : ℚ) (T_in : ℕ) : ℚ :=
  let lo₀ := clamp01Rat b_lo
  let hi_raw := clamp01Rat s_hi
  let hi₀ := if decide (hi_raw ≤ lo₀) then lo₀ else hi_raw
  let lh := (bisectInnerStepRat c₀ code δ₀ n lo₀ hi₀ U_hi)^[T_in] (lo₀, hi₀)
  (lh.1 + lh.2) / 2

private lemma bisectInnerRat_spec_and_poly (c₀ : ℕ) :
    let Par := (((List (LinearArithOp ℚ × List ℕ) × List ℕ) × ℚ) × ℕ) × ((ℚ × ℚ) × ℚ)
    let encPar := encPair
      (encPair (encPair (Cslib.Circuits.Circuit.encCode (LinearArithOp.encoding encRat)) encRat)
        encUnary)
      (encPair (encPair encRat encRat) encRat)
    ComputableInPolyTime
      (fun p : Par × ℕ ↦
        bisectInnerRat c₀ p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2.1.1 p.1.2.1.2 p.1.2.2 p.2)
      (encPair encPar encUnary) encRat ∧
    ∀ (code : List (LinearArithOp ℚ × List ℕ) × List ℕ) (δ₀ : ℚ) (n : ℕ)
      (b_lo s_hi U_hi : ℚ) (T_in : ℕ),
      let out := bisectInnerRat c₀ code δ₀ n b_lo s_hi U_hi T_in
      0 ≤ out ∧ out ≤ 1 ∧ out.den ∣ b_lo.den * s_hi.den * 2 ^ (T_in + 1) := by
  intro Par encPar
  let In := Par × ℕ
  let encIn := encPair encPar encUnary
  have hpar_in : ComputableInPolyTime Prod.fst encIn encPar := fst _ _
  have hTin : ComputableInPolyTime Prod.snd encIn encUnary := snd _ _
  have hblo_in : ComputableInPolyTime (fun x : In ↦ x.1.2.1.1) encIn encRat :=
    ((hpar_in.snd').fst').fst'
  have hshi_in : ComputableInPolyTime (fun x : In ↦ x.1.2.1.2) encIn encRat :=
    ((hpar_in.snd').fst').snd'
  have hU_in : ComputableInPolyTime (fun x : In ↦ x.1.2.2) encIn encRat :=
    (hpar_in.snd').snd'
  have hlo0_in : ComputableInPolyTime (fun x : In ↦ clamp01Rat x.1.2.1.1) encIn encRat :=
    computableInPolyTime_clamp01Rat.comp' hblo_in
  have hhi_raw_in : ComputableInPolyTime (fun x : In ↦ clamp01Rat x.1.2.1.2) encIn encRat :=
    computableInPolyTime_clamp01Rat.comp' hshi_in
  have hhi0_in : ComputableInPolyTime
      (fun x : In ↦
        if decide (clamp01Rat x.1.2.1.2 ≤ clamp01Rat x.1.2.1.1) then clamp01Rat x.1.2.1.1
        else clamp01Rat x.1.2.1.2) encIn encRat :=
    (rat_le' hhi_raw_in hlo0_in).ite' hlo0_in hhi_raw_in
  have hpar_clamped : ComputableInPolyTime
      (fun x : In ↦
        (x.1.1, ((clamp01Rat x.1.2.1.1,
          if decide (clamp01Rat x.1.2.1.2 ≤ clamp01Rat x.1.2.1.1) then clamp01Rat x.1.2.1.1
          else clamp01Rat x.1.2.1.2), x.1.2.2))) encIn encPar :=
    (hpar_in.fst').prod ((hlo0_in.prod hhi0_in).prod hU_in)
  have hstep_poly : ComputableInPolyTime
      (fun q : Par × (ℚ × ℚ) ↦
        bisectInnerStepRat c₀ q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2.1.1 q.1.2.1.2 q.1.2.2 q.2)
      (encPair encPar (encPair encRat encRat)) (encPair encRat encRat) := by
    let StepIn := Par × (ℚ × ℚ)
    let encStepIn := encPair encPar (encPair encRat encRat)
    have hcode_s : ComputableInPolyTime (fun q : StepIn ↦ q.1.1.1.1) encStepIn _ :=
      (((fst _ _).fst').fst').fst'
    have hδ_s : ComputableInPolyTime (fun q : StepIn ↦ q.1.1.1.2) encStepIn encRat :=
      (((fst _ _).fst').fst').snd'
    have hn_s : ComputableInPolyTime (fun q : StepIn ↦ q.1.1.2) encStepIn encUnary :=
      ((fst _ _).fst').snd'
    have hblo_s : ComputableInPolyTime (fun q : StepIn ↦ q.1.2.1.1) encStepIn encRat :=
      (((fst _ _).snd').fst').fst'
    have hshi_s : ComputableInPolyTime (fun q : StepIn ↦ q.1.2.1.2) encStepIn encRat :=
      (((fst _ _).snd').fst').snd'
    have hU_s : ComputableInPolyTime (fun q : StepIn ↦ q.1.2.2) encStepIn encRat :=
      ((fst _ _).snd').snd'
    have hlo_s : ComputableInPolyTime (fun q : StepIn ↦ q.2.1) encStepIn encRat :=
      (snd _ _).fst'
    have hhi_s : ComputableInPolyTime (fun q : StepIn ↦ q.2.2) encStepIn encRat :=
      (snd _ _).snd'
    have hmid_s := rat_div' (rat_add' hlo_s hhi_s) (const 2)
    have hw_s := computableInPolyTime_cdfWinProbRat c₀ hcode_s hδ_s hn_s hmid_s hshi_s
    have hcond_s := rat_le' (rat_mul' (rat_sub' hshi_s hblo_s) hw_s) hU_s
    exact hcond_s.ite' (hmid_s.prod hhi_s) (hlo_s.prod hmid_s)
  let D_bs (x : In) : ℕ := x.1.2.1.1.den * x.1.2.1.2.den
  let E_bs (x : In) : ℕ := (encRat x.1.2.1.1).length + (encRat x.1.2.1.2).length + x.2 + 2
  let size (x : In) : ℕ := 36 * E_bs x + 30
  have hE_poly : PolyBounded (fun x : In ↦ (encIn x).length) E_bs :=
    ((hblo_in.polyBounded_length.add hshi_in.polyBounded_length).add
      hTin.polyBounded).add (.const 2)
  have hsize_poly : PolyBounded (fun x : In ↦ (encIn x).length) size :=
    ((PolyBounded.const 36).mul hE_poly).add (.const 30)
  have hiter := iterateWith_spec
    (step := fun (p : Par) (lh : ℚ × ℚ) ↦
      bisectInnerStepRat c₀ p.1.1.1 p.1.1.2 p.1.2 p.2.1.1 p.2.1.2 p.2.2 lh)
    hpar_clamped hTin (hlo0_in.prod hhi0_in) hstep_poly
    (fun x t lh ↦
      ∃ a b : ℕ, a ≤ b ∧ b ≤ D_bs x * 2 ^ t ∧
        lh.1 = (a : ℚ) / ((D_bs x * 2 ^ t : ℕ) : ℚ) ∧
        lh.2 = (b : ℚ) / ((D_bs x * 2 ^ t : ℕ) : ℚ))
    (fun x ↦ ?_)
    (fun x t lh _ ⟨a, b, hab, hbD, h1, h2⟩ ↦ ?_)
    hsize_poly
    (fun x t lh ht ⟨a, b, hab, hbD, h1, h2⟩ ↦ ?_)
  · refine ⟨?_, fun code δ₀ n b_lo s_hi U_hi T_in ↦ ?_⟩
    · have hpair := hiter.1
      exact rat_div' (rat_add' hpair.fst' hpair.snd') (const 2)
    · let x : In := ((((code, δ₀), n), ((b_lo, s_hi), U_hi)), T_in)
      obtain ⟨a, b, hab, hbD, h1, h2⟩ := hiter.2 x
      dsimp [bisectInnerRat]
      change 0 ≤ (((bisectInnerStepRat c₀ _ _ _ _ _ _)^[T_in] _).1 +
          ((bisectInnerStepRat c₀ _ _ _ _ _ _)^[T_in] _).2) / 2 ∧ _
      rw [h1, h2]
      set D_fin : ℕ := D_bs x * 2 ^ (T_in + 1)
      have hD_pos : 0 < D_bs x := Nat.mul_pos b_lo.pos s_hi.pos
      have : 0 < D_fin := Nat.mul_pos hD_pos (Nat.two_pow_pos _)
      have hmid_eq : (((a : ℚ) / ((D_bs x * 2 ^ T_in : ℕ) : ℚ)) +
          ((b : ℚ) / ((D_bs x * 2 ^ T_in : ℕ) : ℚ))) / 2 =
          ((a + b : ℕ) : ℚ) / (D_fin : ℚ) := by
        dsimp [D_fin]
        rw [pow_succ]
        push_cast
        ring
      rw [hmid_eq]
      have hbD' : b ≤ D_bs x * 2 ^ T_in := hbD
      have hDf : D_fin = 2 * (D_bs x * 2 ^ T_in) := by dsimp [D_fin]; rw [pow_succ]; ring
      have hab_le : a + b ≤ D_fin := by omega
      refine ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hab_le), ?_⟩
      have hdivInt : (((a + b : ℕ) : ℚ) / (D_fin : ℚ)) =
        Rat.divInt ((a + b : ℕ) : ℤ) (D_fin : ℤ) := by
        rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast]
      rw [hdivInt]
      exact Int.ofNat_dvd.mp (Rat.den_dvd ((a + b : ℕ) : ℤ) (D_fin : ℤ))
  · set lo₀ := clamp01Rat x.1.2.1.1
    set hi_raw := clamp01Rat x.1.2.1.2
    set hi₀ := if decide (hi_raw ≤ lo₀) then lo₀ else hi_raw
    have hlo_01 := clamp01Rat_mem_Icc x.1.2.1.1
    have hhi_raw_01 := clamp01Rat_mem_Icc x.1.2.1.2
    have hlo_dvd : lo₀.den ∣ D_bs x := dvd_mul_of_dvd_left (clamp01Rat_den_dvd _) _
    have hhi_dvd : hi₀.den ∣ D_bs x := by
      dsimp [hi₀]
      split_ifs
      · exact hlo_dvd
      · exact dvd_mul_of_dvd_right (clamp01Rat_den_dvd _) _
    have hhi_01 : 0 ≤ hi₀ ∧ hi₀ ≤ 1 := by
      dsimp [hi₀]; split_ifs <;> [exact hlo_01; exact hhi_raw_01]
    have hle_lh : lo₀ ≤ hi₀ := by
      by_cases h : hi_raw ≤ lo₀ <;> simp [hi₀, h, le_of_not_ge]
    have hD_bs_pos : 0 < D_bs x := Nat.mul_pos x.1.2.1.1.pos x.1.2.1.2.pos
    obtain ⟨a, haD, ha_eq⟩ := nonneg_rat_over_commonDen hD_bs_pos hlo_01.1 hlo_01.2 hlo_dvd
    obtain ⟨b, hbD, hb_eq⟩ := nonneg_rat_over_commonDen hD_bs_pos hhi_01.1 hhi_01.2 hhi_dvd
    have hD_pos : (0 : ℚ) < D_bs x := Nat.cast_pos.mpr hD_bs_pos
    have hab : a ≤ b := by
      dsimp only [lo₀] at hle_lh
      rw [ha_eq, hb_eq, div_le_div_iff_of_pos_right hD_pos] at hle_lh
      exact_mod_cast hle_lh
    exact ⟨a, b, hab, by simpa using hbD, by simpa using ha_eq, by simpa using hb_eq⟩
  · dsimp only [bisectInnerStepRat]
    have hD_succ : D_bs x * 2 ^ (t + 1) = 2 * (D_bs x * 2 ^ t) := by rw [pow_succ]; ring
    have hmid_eq : (lh.1 + lh.2) / 2 = ((a + b : ℕ) : ℚ) / ((D_bs x * 2 ^ (t + 1) : ℕ) : ℚ) := by
      rw [h1, h2, pow_succ]; push_cast; ring
    have hlo_eq : lh.1 = ((2 * a : ℕ) : ℚ) / ((D_bs x * 2 ^ (t + 1) : ℕ) : ℚ) := by
      rw [h1, pow_succ]; push_cast; ring
    have hhi_eq : lh.2 = ((2 * b : ℕ) : ℚ) / ((D_bs x * 2 ^ (t + 1) : ℕ) : ℚ) := by
      rw [h2, pow_succ]; push_cast; ring
    generalize (if decide (clamp01Rat x.1.2.1.2 ≤ clamp01Rat x.1.2.1.1) = true then
      clamp01Rat x.1.2.1.1 else clamp01Rat x.1.2.1.2) = hi₀
    split_ifs
    · exact ⟨a + b, 2 * b, by omega, by omega, hmid_eq, hhi_eq⟩
    · exact ⟨2 * a, a + b, by omega, by omega, hlo_eq, hmid_eq⟩
  · have hD_le : D_bs x * 2 ^ t ≤ 2 ^ E_bs x := by
      have h1_lt := den_lt_two_pow_length_encRat x.1.2.1.1
      have h2_lt := den_lt_two_pow_length_encRat x.1.2.1.2
      calc D_bs x * 2 ^ t
          ≤ 2 ^ (encRat x.1.2.1.1).length * 2 ^ (encRat x.1.2.1.2).length * 2 ^ x.2 :=
            Nat.mul_le_mul (Nat.mul_le_mul h1_lt.le h2_lt.le)
              (Nat.pow_le_pow_right (by omega) ht)
        _ = 2 ^ ((encRat x.1.2.1.1).length + (encRat x.1.2.1.2).length + x.2) := by
            rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ E_bs x := Nat.pow_le_pow_right (by omega) (by dsimp [E_bs]; omega)
    have hD_pos : 0 < D_bs x * 2 ^ t :=
      Nat.mul_pos (Nat.mul_pos x.1.2.1.1.pos x.1.2.1.2.pos) (Nat.two_pow_pos t)
    have hl1 := length_encRat_div_nat_le (hab.trans hbD) hD_pos hD_le h1
    have hl2 := length_encRat_div_nat_le hbD hD_pos hD_le h2
    simp only [length_encPair]
    rw [show size x = 36 * E_bs x + 30 from rfl]
    omega

/-- Single rational backward step of `compStratRat`. -/
noncomputable def compStratStepRat (c₀ : ℕ) (code : List (LinearArithOp ℚ × List ℕ) × List ℕ)
    (δ₀ : ℚ) (n T_in : ℕ) (st : List ℚ × (ℚ × ℚ)) (b_i : ℚ) : List ℚ × (ℚ × ℚ) :=
  let acc_s := st.1
  let s_next := st.2.1
  let U_next := st.2.2
  let b_c := clamp01Rat b_i
  if decide ((s_next - b_c) * cdfWinProbRat c₀ code δ₀ n s_next s_next ≤ U_next) then
    (s_next :: acc_s, (s_next, U_next))
  else if decide (U_next ≤ (s_next - b_c) * cdfWinProbRat c₀ code δ₀ n b_c s_next) then
    (b_c :: acc_s, (b_c, 0))
  else
    let s_i := bisectInnerRat c₀ code δ₀ n b_c s_next U_next T_in
    let U_i := clamp01Rat ((s_i - b_c) * cdfWinProbRat c₀ code δ₀ n s_i s_next)
    (s_i :: acc_s, (s_i, U_i))

/-- Rational `compStrat` subroutine returning `[s_0, s_1, ..., s_m]`. -/
noncomputable def compStratRat (c₀ : ℕ) (code : List (LinearArithOp ℚ × List ℕ) × List ℕ)
    (δ₀ : ℚ) (n : ℕ) (bids_rev : List ℚ) (T_in : ℕ) (U_top : ℚ) : List ℚ :=
  (bids_rev.foldl (compStratStepRat c₀ code δ₀ n T_in) ([1], (1, clamp01Rat U_top))).1

private lemma compStratRat_spec_and_poly (c₀ : ℕ) :
    let Par := (((List (LinearArithOp ℚ × List ℕ) × List ℕ) × ℚ) × ℕ) × ℕ
    let encPar := encPair
      (encPair (encPair (Cslib.Circuits.Circuit.encCode (LinearArithOp.encoding encRat)) encRat)
        encUnary)
      encUnary
    let In := (Par × List ℚ) × ℚ
    let encIn := encPair (encPair encPar (encList encRat)) encRat
    ComputableInPolyTime
      (fun x : In ↦
        compStratRat c₀ x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2 x.1.2 x.1.1.2 x.2)
      encIn (encList encRat) ∧
    ∀ (code : List (LinearArithOp ℚ × List ℕ) × List ℕ) (δ₀ : ℚ) (n : ℕ)
      (bids_rev : List ℚ) (T_in : ℕ) (U_top : ℚ),
      let out := compStratRat c₀ code δ₀ n bids_rev T_in U_top
      out.length = bids_rev.length + 1 ∧
      ∀ s ∈ out, 0 ≤ s ∧ s ≤ 1 ∧
        s.den ∣ (bids_rev.map Rat.den).prod * 2 ^ (bids_rev.length * (T_in + 1)) := by
  intro Par encPar In encIn
  let UIn := (((List (LinearArithOp ℚ × List ℕ) × List ℕ) × ℚ) × ℕ) × ((ℚ × ℚ) × ℚ)
  let encUIn := encPair
    (encPair (encPair (Cslib.Circuits.Circuit.encCode (LinearArithOp.encoding encRat)) encRat)
      encUnary)
    (encPair (encPair encRat encRat) encRat)
  let computeU (u : UIn) : ℚ :=
    clamp01Rat ((u.2.1.2 - clamp01Rat u.2.1.1) *
      cdfWinProbRat c₀ u.1.1.1 u.1.1.2 u.1.2 u.2.1.2 u.2.2)
  have hcomputeU_poly : ComputableInPolyTime computeU encUIn encRat := by
    have hcode_u : ComputableInPolyTime (fun u : UIn ↦ u.1.1.1) encUIn _ :=
      (((fst _ _).fst').fst')
    have hδ_u : ComputableInPolyTime (fun u : UIn ↦ u.1.1.2) encUIn encRat :=
      (((fst _ _).fst').snd')
    have hn_u : ComputableInPolyTime (fun u : UIn ↦ u.1.2) encUIn encUnary :=
      ((fst _ _).snd')
    have hb_u : ComputableInPolyTime (fun u : UIn ↦ clamp01Rat u.2.1.1) encUIn encRat :=
      computableInPolyTime_clamp01Rat.comp' (((snd _ _).fst').fst')
    have hs1_u : ComputableInPolyTime (fun u : UIn ↦ u.2.1.2) encUIn encRat :=
      (((snd _ _).fst').snd')
    have hs2_u : ComputableInPolyTime (fun u : UIn ↦ u.2.2) encUIn encRat :=
      ((snd _ _).snd')
    exact computableInPolyTime_clamp01Rat.comp'
      (rat_mul' (rat_sub' hs1_u hb_u)
        (computableInPolyTime_cdfWinProbRat c₀ hcode_u hδ_u hn_u hs1_u hs2_u))
  obtain ⟨cU, dU, hU_bound⟩ := hcomputeU_poly.polyBounded_length.exists_le
  let St := List ℚ × (ℚ × ℚ)
  let encSt := encPair (encList encRat) (encPair encRat encRat)
  have hstep_poly : ComputableInPolyTime
      (fun q : (Par × St) × ℚ ↦
        compStratStepRat c₀ q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair encPar encSt) encRat) encSt := by
    let StepQ := (Par × St) × ℚ
    let encStepQ := encPair (encPair encPar encSt) encRat
    have hcode_q : ComputableInPolyTime (fun q : StepQ ↦ q.1.1.1.1.1) encStepQ _ :=
      (((((fst _ _).fst').fst').fst').fst')
    have hδ_q : ComputableInPolyTime (fun q : StepQ ↦ q.1.1.1.1.2) encStepQ encRat :=
      (((((fst _ _).fst').fst').fst').snd')
    have hn_q : ComputableInPolyTime (fun q : StepQ ↦ q.1.1.1.2) encStepQ encUnary :=
      ((((fst _ _).fst').fst').snd')
    have hTin_q : ComputableInPolyTime (fun q : StepQ ↦ q.1.1.2) encStepQ encUnary :=
      (((fst _ _).fst').snd')
    have hacc_q : ComputableInPolyTime (fun q : StepQ ↦ q.1.2.1) encStepQ (encList encRat) :=
      (((fst _ _).snd').fst')
    have hsnext_q : ComputableInPolyTime (fun q : StepQ ↦ q.1.2.2.1) encStepQ encRat :=
      ((((fst _ _).snd').snd').fst')
    have hUnext_q : ComputableInPolyTime (fun q : StepQ ↦ q.1.2.2.2) encStepQ encRat :=
      ((((fst _ _).snd').snd').snd')
    have hbc_q : ComputableInPolyTime (fun q : StepQ ↦ clamp01Rat q.2) encStepQ encRat :=
      computableInPolyTime_clamp01Rat.comp' (snd _ _)
    have hw_top := computableInPolyTime_cdfWinProbRat c₀ hcode_q hδ_q hn_q hsnext_q hsnext_q
    have hw_bot := computableInPolyTime_cdfWinProbRat c₀ hcode_q hδ_q hn_q hbc_q hsnext_q
    have hc1 := rat_le' (rat_mul' (rat_sub' hsnext_q hbc_q) hw_top) hUnext_q
    have hc2 := rat_le' hUnext_q (rat_mul' (rat_sub' hsnext_q hbc_q) hw_bot)
    have hbis_in :=
      (((hcode_q.prod hδ_q).prod hn_q).prod ((hbc_q.prod hsnext_q).prod hUnext_q)).prod hTin_q
    let s_i_fn (q : StepQ) : ℚ :=
      bisectInnerRat c₀ q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 (clamp01Rat q.2)
        q.1.2.2.1 q.1.2.2.2 q.1.1.2
    have hsi_q : ComputableInPolyTime s_i_fn encStepQ encRat :=
      ((bisectInnerRat_spec_and_poly c₀).1.comp' hbis_in).of_enc_eq fun q ↦ by congr 2
    have hUi_q : ComputableInPolyTime
        (fun q : StepQ ↦ clamp01Rat ((s_i_fn q - clamp01Rat q.2) *
          cdfWinProbRat c₀ q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 (s_i_fn q) q.1.2.2.1))
        encStepQ encRat :=
      (hcomputeU_poly.comp'
        (((hcode_q.prod hδ_q).prod hn_q).prod (((snd _ _).prod hsi_q).prod hsnext_q))).of_enc_eq
        fun q ↦ by congr 2
    have hbr1 := (cons' hsnext_q hacc_q).prod (hsnext_q.prod hUnext_q)
    have hbr2 := (cons' hbc_q hacc_q).prod (hbc_q.prod (const (encOut := encRat) (0 : ℚ)))
    have hbr3 := (cons' hsi_q hacc_q).prod (hsi_q.prod hUi_q)
    exact (hc1.ite' hbr1 (hc2.ite' hbr2 hbr3)).of_enc_eq fun _ ↦ rfl
  have hpar_in : ComputableInPolyTime (fun x : In ↦ x.1.1) encIn encPar := (fst _ _).fst'
  have hbids_in : ComputableInPolyTime (fun x : In ↦ x.1.2) encIn (encList encRat) :=
    (fst _ _).snd'
  have hUtop_in : ComputableInPolyTime Prod.snd encIn encRat := snd _ _
  have hinit_in : ComputableInPolyTime (fun x : In ↦ ([(1 : ℚ)], ((1 : ℚ), clamp01Rat x.2)))
      encIn encSt :=
    (const [(1 : ℚ)]).prod ((const (1 : ℚ)).prod (computableInPolyTime_clamp01Rat.comp' hUtop_in))
  let E_jump (x : In) : ℕ :=
    (encList encRat x.1.2).length + x.1.2.length * (x.1.1.2 + 1) + 2
  let B_jump (x : In) : ℕ := 9 * E_jump x + 6
  let U_in_len (x : In) : ℕ :=
    2 * (encPar x.1.1).length + 8 * B_jump x + 8 * (encList encRat x.1.2).length + 30
  let B_U (x : In) : ℕ :=
    (encRat x.2).length + 10 + cU * (U_in_len x + 1) ^ dU
  let size (x : In) : ℕ :=
    2 * ((x.1.2.length + 1) * (2 * B_jump x + 1)) + 4 * B_jump x + 4 * B_U x + 30
  have hblen_poly : PolyBounded (fun x : In ↦ (encIn x).length) (fun x : In ↦ x.1.2.length) :=
    ((length_list encRat).comp' hbids_in).polyBounded
  have hTin_poly : PolyBounded (fun x : In ↦ (encIn x).length) (fun x : In ↦ x.1.1.2) :=
    (hpar_in.snd').polyBounded
  have hEjump_poly : PolyBounded (fun x : In ↦ (encIn x).length) E_jump :=
    (hbids_in.polyBounded_length.add (hblen_poly.mul (hTin_poly.add (.const 1)))).add (.const 2)
  have hBjump_poly : PolyBounded (fun x : In ↦ (encIn x).length) B_jump :=
    ((PolyBounded.const 9).mul hEjump_poly).add (.const 6)
  have hUin_poly : PolyBounded (fun x : In ↦ (encIn x).length) U_in_len :=
    ((((PolyBounded.const 2).mul hpar_in.polyBounded_length).add
      ((PolyBounded.const 8).mul hBjump_poly)).add
      ((PolyBounded.const 8).mul hbids_in.polyBounded_length)).add (.const 30)
  have hBU_poly : PolyBounded (fun x : In ↦ (encIn x).length) B_U :=
    (hUtop_in.polyBounded_length.add (.const 10)).add
      ((PolyBounded.const cU).mul ((hUin_poly.add (.const 1)).pow dU))
  have hsize_poly : PolyBounded (fun x : In ↦ (encIn x).length) size :=
    (((((PolyBounded.const 2).mul
      ((hblen_poly.add (.const 1)).mul
        (((PolyBounded.const 2).mul hBjump_poly).add (.const 1)))).add
      ((PolyBounded.const 4).mul hBjump_poly)).add
      ((PolyBounded.const 4).mul hBU_poly)).add (.const 30))
  have hfold := foldlWith_spec
    (step := fun (p : Par) (st : St) (b_i : ℚ) ↦
      compStratStepRat c₀ p.1.1.1 p.1.1.2 p.1.2 p.2 st b_i)
    hpar_in hbids_in hinit_in hstep_poly
    (fun x consumed st ↦
      st.1.length = consumed.length + 1 ∧
      st.2.1 ∈ st.1 ∧
      (∀ s ∈ st.1, 0 ≤ s ∧ s ≤ 1 ∧
        s.den ∣ (consumed.map Rat.den).prod * 2 ^ (consumed.length * (x.1.1.2 + 1))) ∧
      (st.2.2 = clamp01Rat x.2 ∨ st.2.2 = 0 ∨
        ∃ b_p ∈ consumed, ∃ s₁ ∈ st.1, ∃ s₂ ∈ st.1,
          st.2.2 = computeU (x.1.1.1, ((b_p, s₁), s₂))))
    (fun x ↦ ⟨by simp, by simp, fun s hs ↦ by
      rw [List.mem_singleton.mp hs]; exact ⟨zero_le_one, le_rfl, by simp⟩, Or.inl rfl⟩)
    (fun x consumed st b_i _ ⟨hlen_s, hscurr_mem, hs_dvd, hU_inv⟩ ↦ ?_)
    hsize_poly
    (fun x consumed st hpref ⟨hlen_s, hscurr_mem, hs_dvd, hU_inv⟩ ↦ ?_)
  · refine ⟨hfold.1.fst', fun code δ₀ n bids_rev T_in U_top ↦ ?_⟩
    let x : In := (((((code, δ₀), n), T_in), bids_rev), U_top)
    obtain ⟨hlen, _, hdvd, -⟩ := hfold.2 x
    exact ⟨hlen, hdvd⟩
  · have hdvd_mono : ∀ s : ℚ,
        s.den ∣ (consumed.map Rat.den).prod * 2 ^ (consumed.length * (x.1.1.2 + 1)) →
        s.den ∣ ((consumed ++ [b_i]).map Rat.den).prod *
          2 ^ ((consumed ++ [b_i]).length * (x.1.1.2 + 1)) := fun s hd ↦ by
      simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        List.length_append, List.length_singleton, Nat.add_mul, one_mul]
      rw [pow_add 2 (consumed.length * (x.1.1.2 + 1)) (x.1.1.2 + 1)]
      have hfac : (consumed.map Rat.den).prod * b_i.den *
          (2 ^ (consumed.length * (x.1.1.2 + 1)) * 2 ^ (x.1.1.2 + 1)) =
          ((consumed.map Rat.den).prod * 2 ^ (consumed.length * (x.1.1.2 + 1))) *
            (b_i.den * 2 ^ (x.1.1.2 + 1)) := by ring
      rw [hfac]
      exact dvd_mul_of_dvd_left hd _
    have hU_lift : ∀ s_new : ℚ,
        st.2.2 = clamp01Rat x.2 ∨ st.2.2 = 0 ∨
          (∃ b_p ∈ consumed ++ [b_i], ∃ s₁ ∈ s_new :: st.1, ∃ s₂ ∈ s_new :: st.1,
            st.2.2 = computeU (x.1.1.1, ((b_p, s₁), s₂))) := fun s_new ↦ by
      rcases hU_inv with h | h | ⟨b_p, hb_p, s₁, hs₁, s₂, hs₂, heq⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨b_p, List.mem_append_left _ hb_p,
          s₁, List.mem_cons_of_mem _ hs₁, s₂, List.mem_cons_of_mem _ hs₂, heq⟩)
    dsimp only [compStratStepRat]
    split_ifs
    · refine ⟨by simp [hlen_s], List.mem_cons_self .., fun s hs ↦ ?_, hU_lift st.2.1⟩
      rcases List.mem_cons.mp hs with rfl | hm
      · obtain ⟨h0, h1, hd⟩ := hs_dvd st.2.1 hscurr_mem
        exact ⟨h0, h1, hdvd_mono st.2.1 hd⟩
      · obtain ⟨h0, h1, hd⟩ := hs_dvd s hm
        exact ⟨h0, h1, hdvd_mono s hd⟩
    · refine ⟨by simp [hlen_s], List.mem_cons_self .., fun s hs ↦ ?_, Or.inr (Or.inl rfl)⟩
      rcases List.mem_cons.mp hs with rfl | hm
      · obtain ⟨h0, h1⟩ := clamp01Rat_mem_Icc b_i
        refine ⟨h0, h1, ?_⟩
        simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (clamp01Rat_den_dvd b_i) _) _
      · obtain ⟨h0, h1, hd⟩ := hs_dvd s hm
        exact ⟨h0, h1, hdvd_mono s hd⟩
    · set b_c := clamp01Rat b_i
      obtain ⟨hsi0, hsi1, hsi_dvd⟩ := (bisectInnerRat_spec_and_poly c₀).2
        x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2 b_c st.2.1 st.2.2 x.1.1.2
      set s_i := bisectInnerRat c₀ x.1.1.1.1.1 x.1.1.1.1.2 x.1.1.1.2 b_c st.2.1 st.2.2 x.1.1.2
      have hsi_dvd_full : s_i.den ∣ ((consumed ++ [b_i]).map Rat.den).prod *
          2 ^ ((consumed ++ [b_i]).length * (x.1.1.2 + 1)) := by
        obtain ⟨_, _, hsc_dvd⟩ := hs_dvd st.2.1 hscurr_mem
        have hbc_dvd : b_c.den ∣ b_i.den := clamp01Rat_den_dvd b_i
        have hprod_dvd : b_c.den * st.2.1.den * 2 ^ (x.1.1.2 + 1) ∣
            ((consumed ++ [b_i]).map Rat.den).prod *
              2 ^ ((consumed ++ [b_i]).length * (x.1.1.2 + 1)) := by
          simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
            List.length_append, List.length_singleton, Nat.add_mul, one_mul]
          rw [pow_add 2 (consumed.length * (x.1.1.2 + 1)) (x.1.1.2 + 1)]
          have hrhs : (consumed.map Rat.den).prod * b_i.den *
              (2 ^ (consumed.length * (x.1.1.2 + 1)) * 2 ^ (x.1.1.2 + 1)) =
              b_i.den * ((consumed.map Rat.den).prod * 2 ^ (consumed.length * (x.1.1.2 + 1))) *
                2 ^ (x.1.1.2 + 1) := by ring
          rw [hrhs]
          exact Nat.mul_dvd_mul (Nat.mul_dvd_mul hbc_dvd hsc_dvd) (dvd_refl _)
        exact dvd_trans hsi_dvd hprod_dvd
      refine ⟨by simp [hlen_s], List.mem_cons_self .., fun s hs ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hs with rfl | hm
        · exact ⟨hsi0, hsi1, hsi_dvd_full⟩
        · obtain ⟨h0, h1, hd⟩ := hs_dvd s hm
          exact ⟨h0, h1, hdvd_mono s hd⟩
      · exact Or.inr (Or.inr ⟨b_i, by simp, s_i, List.mem_cons_self ..,
          st.2.1, List.mem_cons_of_mem _ hscurr_mem, rfl⟩)
  · have hcons_le : consumed.length ≤ x.1.2.length := hpref.length_le
    have hD_le : (consumed.map Rat.den).prod * 2 ^ (consumed.length * (x.1.1.2 + 1)) ≤
        2 ^ E_jump x := by
      have hp_sub : (consumed.map Rat.den).prod ≤ (x.1.2.map Rat.den).prod := by
        obtain ⟨rest, hrest⟩ := hpref
        rw [← hrest, List.map_append, List.prod_append]
        exact Nat.le_mul_of_pos_right _ (prod_den_pos rest)
      calc (consumed.map Rat.den).prod * 2 ^ (consumed.length * (x.1.1.2 + 1))
          ≤ 2 ^ (encList encRat x.1.2).length * 2 ^ (x.1.2.length * (x.1.1.2 + 1)) :=
            Nat.mul_le_mul (hp_sub.trans (prod_den_le_two_pow_encList_rat x.1.2))
              (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ hcons_le))
        _ = 2 ^ ((encList encRat x.1.2).length + x.1.2.length * (x.1.1.2 + 1)) :=
            (pow_add 2 _ _).symm
        _ ≤ 2 ^ E_jump x := Nat.pow_le_pow_right (by omega) (by dsimp [E_jump]; omega)
    have hs_len : ∀ s ∈ st.1, (encRat s).length ≤ B_jump x := fun s hs ↦ by
      obtain ⟨hs0, hs1, hdvd⟩ := hs_dvd s hs
      exact length_encRat_le_of_mem_Icc_dvd hs0 hs1
        (Nat.mul_pos (prod_den_pos consumed) (Nat.two_pow_pos _)) hdvd hD_le
    have hU_len : (encRat st.2.2).length ≤ B_U x := by
      rcases hU_inv with h1 | h0 | ⟨b_p, hb_p, s₁, hs₁, s₂, hs₂, heq⟩
      · rw [h1]
        have := length_encRat_clamp01Rat_le x.2
        rw [show B_U x = (encRat x.2).length + 10 + cU * (U_in_len x + 1) ^ dU from rfl]
        omega
      · rw [h0]
        have : (encRat (0 : ℚ)).length = 4 := by rw [length_encRat]; rfl
        rw [show B_U x = (encRat x.2).length + 10 + cU * (U_in_len x + 1) ^ dU from rfl]
        omega
      · rw [heq]
        let u : UIn := (x.1.1.1, ((b_p, s₁), s₂))
        have hbp_len : (encRat b_p).length ≤ (encList encRat x.1.2).length :=
          SizedListEncoding.length_elem_le (encA := encRat) (encL := encList encRat)
            x.1.2 b_p (hpref.subset hb_p)
        have hs1_len := hs_len s₁ hs₁
        have hs2_len := hs_len s₂ hs₂
        set encP1 := encPair (encPair
          (Cslib.Circuits.Circuit.encCode (LinearArithOp.encoding encRat)) encRat) encUnary
        have hpar1_len : (encP1 x.1.1.1).length ≤ (encPar x.1.1).length := by
          change (encP1 x.1.1.1).length ≤ (encPair encP1 encUnary x.1.1).length
          generalize encP1 = f
          rw [length_encPair]
          omega
        have hu_len_le : (encUIn u).length ≤ U_in_len x := by
          change (encPair encP1 (encPair (encPair encRat encRat) encRat)
            (x.1.1.1, ((b_p, s₁), s₂))).length ≤ U_in_len x
          generalize encP1 = f at hpar1_len ⊢
          rw [length_encPair, length_encPair, length_encPair]
          dsimp only
          rw [show U_in_len x = 2 * (encPar x.1.1).length + 8 * B_jump x +
            8 * (encList encRat x.1.2).length + 30 from rfl]
          omega
        have hu_bd : (encRat (computeU (x.1.1.1, ((b_p, s₁), s₂)))).length ≤
            cU * (U_in_len x + 1) ^ dU :=
          (hU_bound u).trans (Nat.mul_le_mul_left cU (Nat.pow_le_pow_left (by omega) dU))
        rw [show B_U x = (encRat x.2).length + 10 + cU * (U_in_len x + 1) ^ dU from rfl]
        omega
    have hlist_len : (encList encRat st.1).length ≤ (x.1.2.length + 1) * (2 * B_jump x + 1) := by
      rw [length_encList]
      calc (st.1.map fun s ↦ 2 * (encRat s).length + 1).sum
          ≤ st.1.length * (2 * B_jump x + 1) := by
            have hsum := List.sum_le_length_nsmul
              (st.1.map fun s ↦ 2 * (encRat s).length + 1) (2 * B_jump x + 1) fun m hm ↦ by
                obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
                exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hs_len s hs)) 1
            rwa [List.length_map, nsmul_eq_mul] at hsum
        _ ≤ (x.1.2.length + 1) * (2 * B_jump x + 1) := by
            rw [hlen_s]
            exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hcons_le 1)
    have hscurr_len := hs_len st.2.1 hscurr_mem
    dsimp only [encSt]
    rw [length_encPair, length_encPair]
    rw [show size x = 2 * ((x.1.2.length + 1) * (2 * B_jump x + 1)) +
      4 * B_jump x + 4 * B_U x + 30 from rfl]
    omega

/-- Single rational outer binary search step (`Algorithm 1`, lines 6–14). -/
noncomputable def cdfpaOuterStepRat (c₀ : ℕ) (code : List (LinearArithOp ℚ × List ℕ) × List ℕ)
    (δ₀ : ℚ) (n : ℕ) (bids_rev : List ℚ) (T_in : ℕ)
    (st : (ℚ × ℚ) × List ℚ) : (ℚ × ℚ) × List ℚ :=
  let U_mid := (st.1.1 + st.1.2) / 2
  let s_mid := compStratRat c₀ code δ₀ n bids_rev T_in U_mid
  if decide (s_mid.headD 0 = 0) then
    ((U_mid, st.1.2), st.2)
  else
    ((st.1.1, U_mid), s_mid)

/-- Rational outer binary search returning `[0, s^r_1, ..., s^r_m]`. -/
noncomputable def cdfpaOuterRat (c₀ : ℕ) (code : List (LinearArithOp ℚ × List ℕ) × List ℕ)
    (δ₀ : ℚ) (n : ℕ) (bids_rev : List ℚ) (T_in T_out : ℕ) : List ℚ :=
  let s_init := compStratRat c₀ code δ₀ n bids_rev T_in 1
  let st := (cdfpaOuterStepRat c₀ code δ₀ n bids_rev T_in)^[T_out] ((0, 1), s_init)
  (0 : ℚ) :: st.2.tail

/-- Input tuple `((((n, bids), L_q), ε_q), C)` for the white-box CDFPA algorithm of **Theorem 4.1**:
* `n : ℕ` (bidders, encoded in unary `encUnary`),
* `bids : List ℚ` (discrete bids `0 = b_0 < ... < b_{m₁} < 1`, encoded in binary `encList encRat`),
* `L_q : ℚ` (Lipschitz constant `L ≥ 1`, encoded in binary `encRat`),
* `ε_q : ℚ` (equilibrium precision `ε > 0`, encoded in binary `encRat`),
* `C : Σ arity,
  Circuit (linearArithSignature ℚ) arity 1` (encoded via `encLinearArithCircuit 1`). -/
abbrev WhiteBoxCDFPAInput : Type :=
  (((ℕ × List ℚ) × ℚ) × ℚ) × (Σ arity, Cslib.Circuits.Circuit (linearArithSignature ℚ) arity 1)

/-- Canonical multi-tape Turing machine encoding of `WhiteBoxCDFPAInput`. -/
abbrev encWhiteBoxCDFPAInput : WhiteBoxCDFPAInput ↪ List Bool :=
  encPair (encPair (encPair (encPair encUnary (encList encRat)) encRat) encRat)
    (encLinearArithCircuit 1)

/-- Complete White-Box polynomial-time rational algorithm for **Theorem 4.1**
(`arxiv-FPA.tex:745`). -/
noncomputable def cdfpaWhiteBoxEval (c₀ : ℕ) (inp : WhiteBoxCDFPAInput) : List ℚ :=
  let n := inp.1.1.1.1
  let bids := inp.1.1.1.2
  let L_q := inp.1.1.2
  let ε_q := inp.1.2
  let code := inp.2.2.code
  if decide (1 ≤ ε_q) || decide (n < 2) || bids.isEmpty then
    (0 : ℚ) :: List.replicate bids.length 1
  else
    let δ₀ : ℚ := ε_q / (3 * (n : ℚ))
    let m : ℕ := bids.length
    let E_L : ℕ := (encRat L_q).length + 1
    let E_δ : ℕ := (encRat δ₀).length + 1
    let E_α : ℕ := (encList encRat bids).length + 1
    let T_out : ℕ := m * (7 + 3 * n + 4 * E_L + 5 * n * E_δ + 3 * n * E_α)
    let T_in : ℕ := T_out + n + E_L + 1
    cdfpaOuterRat c₀ code δ₀ n bids.reverse T_in T_out

/-! ### 2. Polynomial-Time Turing Machine Certificate for `cdfpaWhiteBoxEval` -/

theorem computableInPolyTime_cdfpaWhiteBoxEval (c₀ : ℕ) :
    ComputableInPolyTime (cdfpaWhiteBoxEval c₀) encWhiteBoxCDFPAInput (encList encRat) := by
  have hn : ComputableInPolyTime (fun inp : WhiteBoxCDFPAInput ↦ inp.1.1.1.1)
      encWhiteBoxCDFPAInput encUnary := ((((fst _ _).fst').fst').fst')
  have hbids : ComputableInPolyTime (fun inp : WhiteBoxCDFPAInput ↦ inp.1.1.1.2)
      encWhiteBoxCDFPAInput (encList encRat) := ((((fst _ _).fst').fst').snd')
  have hLq : ComputableInPolyTime (fun inp : WhiteBoxCDFPAInput ↦ inp.1.1.2)
      encWhiteBoxCDFPAInput encRat := (((fst _ _).fst').snd')
  have hεq : ComputableInPolyTime (fun inp : WhiteBoxCDFPAInput ↦ inp.1.2)
      encWhiteBoxCDFPAInput encRat := ((fst _ _).snd')
  have hcode : ComputableInPolyTime (fun inp : WhiteBoxCDFPAInput ↦ inp.2.2.code)
      encWhiteBoxCDFPAInput (Cslib.Circuits.Circuit.encCode (LinearArithOp.encoding encRat)) :=
    ((Cslib.Circuits.Circuit.computableInPolyTime_arity_code (σ := linearArithSignature ℚ)
      (LinearArithOp.encoding encRat) 1).comp' (snd _ _)).snd'
  have hm : ComputableInPolyTime (fun inp : WhiteBoxCDFPAInput ↦ inp.1.1.1.2.length)
      encWhiteBoxCDFPAInput encUnary := (length_list encRat).comp' hbids
  have htriv : ComputableInPolyTime
      (fun inp : WhiteBoxCDFPAInput ↦ (0 : ℚ) :: List.replicate inp.1.1.1.2.length 1)
      encWhiteBoxCDFPAInput (encList encRat) := by
    have hrep : ComputableInPolyTime
        (fun inp : WhiteBoxCDFPAInput ↦ List.replicate inp.1.1.1.2.length (1 : ℚ))
        encWhiteBoxCDFPAInput (encList encRat) :=
      (mapWith (const (encIn := encPair encBool encUnary) (1 : ℚ))
        (const false) (range.comp' hm)).of_enc_eq fun inp ↦ by
          congr 1
          exact List.ext_getElem (by simp) fun i _ _ ↦ by simp
    exact cons' (const 0) hrep
  have hcond_triv : ComputableInPolyTime
      (fun inp : WhiteBoxCDFPAInput ↦
        decide (1 ≤ inp.1.2) || decide (inp.1.1.1.1 < 2) || inp.1.1.1.2.isEmpty)
      encWhiteBoxCDFPAInput encBool := by
    have hc1 := rat_le' (const 1) hεq
    have hc2 := unary_lt.comp' (hn.prod (const 2))
    have hc3 := (listIsEmpty' encRat).comp' hbids
    exact bool_or' (bool_or' hc1 hc2) hc3
  let wbDelta0 (inp : WhiteBoxCDFPAInput) : ℚ := inp.1.2 / (3 * (inp.1.1.1.1 : ℚ))
  let wbTout (inp : WhiteBoxCDFPAInput) : ℕ :=
    let n := inp.1.1.1.1
    inp.1.1.1.2.length * (7 + 3 * n + 4 * ((encRat inp.1.1.2).length + 1) +
      5 * n * ((encRat (wbDelta0 inp)).length + 1) +
      3 * n * ((encList encRat inp.1.1.1.2).length + 1))
  let wbTin (inp : WhiteBoxCDFPAInput) : ℕ :=
    wbTout inp + inp.1.1.1.1 + ((encRat inp.1.1.2).length + 1) + 1
  have hδ₀ : ComputableInPolyTime wbDelta0 encWhiteBoxCDFPAInput encRat :=
    rat_div' hεq (rat_mul' (const 3) (rat_natCast.comp' (unary_to_binary.comp' hn)))
  have hEL : ComputableInPolyTime
      (fun inp : WhiteBoxCDFPAInput ↦ (encRat inp.1.1.2).length + 1)
      encWhiteBoxCDFPAInput encUnary :=
    unary_add' ((encoding_length encRat).comp' hLq) (const 1)
  have hEδ : ComputableInPolyTime
      (fun inp : WhiteBoxCDFPAInput ↦ (encRat (wbDelta0 inp)).length + 1)
      encWhiteBoxCDFPAInput encUnary :=
    unary_add' ((encoding_length encRat).comp' hδ₀) (const 1)
  have hEα : ComputableInPolyTime
      (fun inp : WhiteBoxCDFPAInput ↦ (encList encRat inp.1.1.1.2).length + 1)
      encWhiteBoxCDFPAInput encUnary :=
    unary_add' ((encoding_length (encList encRat)).comp' hbids) (const 1)
  have hTout : ComputableInPolyTime wbTout encWhiteBoxCDFPAInput encUnary :=
    unary_mul' hm
      (unary_add'
        (unary_add'
          (unary_add'
            (unary_add' (const 7) (unary_mul' (const 3) hn))
            (unary_mul' (const 4) hEL))
          (unary_mul' (unary_mul' (const 5) hn) hEδ))
        (unary_mul' (unary_mul' (const 3) hn) hEα))
  have hTin : ComputableInPolyTime wbTin encWhiteBoxCDFPAInput encUnary :=
    unary_add' (unary_add' (unary_add' hTout hn) hEL) (const 1)
  have hbids_rev : ComputableInPolyTime
      (fun inp : WhiteBoxCDFPAInput ↦ inp.1.1.1.2.reverse)
      encWhiteBoxCDFPAInput (encList encRat) :=
    (listReverse encRat).comp' hbids
  let OPar := ((((List (LinearArithOp ℚ × List ℕ) × List ℕ) × ℚ) × ℕ) × ℕ) × List ℚ
  let encOPar := encPair
    (encPair
      (encPair (encPair (Cslib.Circuits.Circuit.encCode (LinearArithOp.encoding encRat)) encRat)
        encUnary)
      encUnary)
    (encList encRat)
  let OSt := (ℚ × ℚ) × List ℚ
  let encOSt := encPair (encPair encRat encRat) (encList encRat)
  have hopar_in : ComputableInPolyTime
      (fun inp : WhiteBoxCDFPAInput ↦
        ((((inp.2.2.code, wbDelta0 inp), inp.1.1.1.1), wbTin inp), inp.1.1.1.2.reverse))
      encWhiteBoxCDFPAInput encOPar :=
    ((((hcode.prod hδ₀).prod hn).prod hTin).prod hbids_rev)
  obtain ⟨hcomp_poly, hcomp_spec⟩ := compStratRat_spec_and_poly c₀
  have hs_init : ComputableInPolyTime
      (fun inp : WhiteBoxCDFPAInput ↦
        compStratRat c₀ inp.2.2.code (wbDelta0 inp) inp.1.1.1.1 inp.1.1.1.2.reverse (wbTin inp) 1)
      encWhiteBoxCDFPAInput (encList encRat) :=
    (hcomp_poly.comp' (hopar_in.prod (const 1))).of_enc_eq fun inp ↦ by congr 2
  have ho_init := ((const (encIn := encWhiteBoxCDFPAInput) (encOut := encRat) (0 : ℚ)).prod
    (const (encOut := encRat) (1 : ℚ))).prod hs_init
  have ho_step : ComputableInPolyTime
      (fun q : OPar × OSt ↦
        cdfpaOuterStepRat c₀ q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.2 q.1.1.2 q.2)
      (encPair encOPar encOSt) encOSt := by
    let StepO := OPar × OSt
    let encStepO := encPair encOPar encOSt
    have hop_s : ComputableInPolyTime Prod.fst encStepO encOPar := fst _ _
    have hUlo_s : ComputableInPolyTime (fun q : StepO ↦ q.2.1.1) encStepO encRat :=
      (((snd _ _).fst').fst')
    have hUhi_s : ComputableInPolyTime (fun q : StepO ↦ q.2.1.2) encStepO encRat :=
      (((snd _ _).fst').snd')
    have hsr_s : ComputableInPolyTime (fun q : StepO ↦ q.2.2) encStepO (encList encRat) :=
      ((snd _ _).snd')
    have hUmid_s := rat_div' (rat_add' hUlo_s hUhi_s) (const 2)
    have hsmid_s : ComputableInPolyTime
        (fun q : StepO ↦ compStratRat c₀ q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.2 q.1.1.2
          ((q.2.1.1 + q.2.1.2) / 2)) encStepO (encList encRat) :=
      (hcomp_poly.comp' (hop_s.prod hUmid_s)).of_enc_eq fun q ↦ by congr 2
    have hhead0 := rat_isZero.comp' (listHeadDWithInput hsmid_s (const 0))
    exact (hhead0.ite'
      ((hUmid_s.prod hUhi_s).prod hsr_s)
      ((hUlo_s.prod hUmid_s).prod hsmid_s)).of_enc_eq fun _ ↦ rfl
  let E_s (inp : WhiteBoxCDFPAInput) : ℕ :=
    (encList encRat inp.1.1.1.2.reverse).length +
      inp.1.1.1.2.length * (wbTin inp + 1) + 2
  let B_s (inp : WhiteBoxCDFPAInput) : ℕ := 9 * E_s inp + 6
  let size_out (inp : WhiteBoxCDFPAInput) : ℕ :=
    72 * wbTin inp + 2 * ((inp.1.1.1.2.length + 1) * (2 * B_s inp + 1)) + 60
  have hEs_poly : PolyBounded (fun inp ↦ (encWhiteBoxCDFPAInput inp).length) E_s :=
    (hbids_rev.polyBounded_length.add (hm.polyBounded.mul (hTin.polyBounded.add (.const 1)))).add
      (.const 2)
  have hBs_poly : PolyBounded (fun inp ↦ (encWhiteBoxCDFPAInput inp).length) B_s :=
    ((PolyBounded.const 9).mul hEs_poly).add (.const 6)
  have hsize_out_poly : PolyBounded (fun inp ↦ (encWhiteBoxCDFPAInput inp).length) size_out :=
    (((PolyBounded.const 72).mul hTin.polyBounded).add
      ((PolyBounded.const 2).mul
        ((hm.polyBounded.add (.const 1)).mul
          (((PolyBounded.const 2).mul hBs_poly).add (.const 1))))).add (.const 60)
  have houter_iter := iterateWith_spec
    (step := fun (p : OPar) (st : OSt) ↦
      cdfpaOuterStepRat c₀ p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.2 p.1.2 st)
    hopar_in hTout ho_init ho_step
    (fun inp t st ↦
      (∃ a b : ℕ, a ≤ b ∧ b ≤ 2 ^ t ∧
        st.1.1 = (a : ℚ) / ((2 ^ t : ℕ) : ℚ) ∧ st.1.2 = (b : ℚ) / ((2 ^ t : ℕ) : ℚ)) ∧
      st.2.length = inp.1.1.1.2.reverse.length + 1 ∧
      ∀ s ∈ st.2, 0 ≤ s ∧ s ≤ 1 ∧
        s.den ∣ (inp.1.1.1.2.reverse.map Rat.den).prod *
          2 ^ (inp.1.1.1.2.reverse.length * (wbTin inp + 1)))
    (fun inp ↦ ⟨⟨0, 1, by omega, by simp, by simp, by simp⟩,
      hcomp_spec inp.2.2.code (wbDelta0 inp) inp.1.1.1.1 inp.1.1.1.2.reverse (wbTin inp) 1⟩)
    (fun inp t st _ ⟨⟨a, b, hab, hb2, h1, h2⟩, hlen_sr, hdvd_sr⟩ ↦ ?_)
    hsize_out_poly
    (fun inp t st ht ⟨⟨a, b, hab, hb2, h1, h2⟩, hlen_sr, hdvd_sr⟩ ↦ ?_)
  · have hiter_clean : ComputableInPolyTime
        (fun inp : WhiteBoxCDFPAInput ↦
          (cdfpaOuterStepRat c₀ inp.2.2.code (wbDelta0 inp) inp.1.1.1.1
            inp.1.1.1.2.reverse (wbTin inp))^[wbTout inp]
            ((0, 1), compStratRat c₀ inp.2.2.code (wbDelta0 inp) inp.1.1.1.1
              inp.1.1.1.2.reverse (wbTin inp) 1))
        encWhiteBoxCDFPAInput encOSt :=
      houter_iter.1.of_enc_eq fun _ ↦ by congr 1
    have htail := (listTail encRat).comp' hiter_clean.snd'
    have hmain := cons' (const 0) htail
    exact (hcond_triv.ite' htriv hmain).of_enc_eq fun _ ↦ by congr 1
  · dsimp only [cdfpaOuterStepRat]
    have : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ]; ring
    have hmid_eq : (st.1.1 + st.1.2) / 2 = ((a + b : ℕ) : ℚ) / ((2 ^ (t + 1) : ℕ) : ℚ) := by
      rw [h1, h2, pow_succ]; push_cast; ring
    have hlo_eq : st.1.1 = ((2 * a : ℕ) : ℚ) / ((2 ^ (t + 1) : ℕ) : ℚ) := by
      rw [h1, pow_succ]; push_cast; ring
    have hhi_eq : st.1.2 = ((2 * b : ℕ) : ℚ) / ((2 ^ (t + 1) : ℕ) : ℚ) := by
      rw [h2, pow_succ]; push_cast; ring
    split_ifs
    · exact ⟨⟨a + b, 2 * b, by omega, by omega, hmid_eq, hhi_eq⟩, hlen_sr, hdvd_sr⟩
    · exact ⟨⟨2 * a, a + b, by omega, by omega, hlo_eq, hmid_eq⟩,
        hcomp_spec _ _ _ _ _ _⟩
  · have ht_le : t ≤ wbTin inp := ht.trans (by dsimp [wbTin]; omega)
    have hpow_le : 2 ^ t ≤ 2 ^ wbTin inp := Nat.pow_le_pow_right (by omega) ht_le
    have hU1 := length_encRat_div_nat_le (hab.trans hb2) (Nat.two_pow_pos t) hpow_le h1
    have hU2 := length_encRat_div_nat_le hb2 (Nat.two_pow_pos t) hpow_le h2
    have hD_le : (inp.1.1.1.2.reverse.map Rat.den).prod *
        2 ^ (inp.1.1.1.2.reverse.length * (wbTin inp + 1)) ≤ 2 ^ E_s inp := by
      calc (inp.1.1.1.2.reverse.map Rat.den).prod *
            2 ^ (inp.1.1.1.2.reverse.length * (wbTin inp + 1))
          ≤ 2 ^ (encList encRat inp.1.1.1.2.reverse).length *
              2 ^ (inp.1.1.1.2.length * (wbTin inp + 1)) := by
            rw [List.length_reverse]
            exact Nat.mul_le_mul (prod_den_le_two_pow_encList_rat _) le_rfl
        _ = 2 ^ ((encList encRat inp.1.1.1.2.reverse).length +
              inp.1.1.1.2.length * (wbTin inp + 1)) := (pow_add 2 _ _).symm
        _ ≤ 2 ^ E_s inp := Nat.pow_le_pow_right (by omega) (by dsimp [E_s]; omega)
    have hs_len : ∀ s ∈ st.2, (encRat s).length ≤ B_s inp := fun s hs ↦ by
      obtain ⟨hs0, hs1, hdvd⟩ := hdvd_sr s hs
      exact length_encRat_le_of_mem_Icc_dvd hs0 hs1
        (Nat.mul_pos (prod_den_pos _) (Nat.two_pow_pos _)) hdvd hD_le
    have hlist_len : (encList encRat st.2).length ≤
        (inp.1.1.1.2.length + 1) * (2 * B_s inp + 1) := by
      rw [length_encList]
      calc (st.2.map fun s ↦ 2 * (encRat s).length + 1).sum
          ≤ st.2.length * (2 * B_s inp + 1) := by
            have hsum := List.sum_le_length_nsmul
              (st.2.map fun s ↦ 2 * (encRat s).length + 1) (2 * B_s inp + 1) fun m hm ↦ by
                obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hm
                exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (hs_len s hs)) 1
            rwa [List.length_map, nsmul_eq_mul] at hsum
        _ = (inp.1.1.1.2.length + 1) * (2 * B_s inp + 1) := by
            rw [hlen_sr, List.length_reverse]
    rw [length_encPair, length_encPair]
    rw [show size_out inp = 72 * wbTin inp +
      2 * ((inp.1.1.1.2.length + 1) * (2 * B_s inp + 1)) + 60 from rfl]
    omega

/-! ### 3. Semantic Correctness of `cdfpaWhiteBoxEval` and Complete Theorem 4.1 -/

private lemma cast_compStratStepRat {c₀ n T_in : ℕ}
    {C : Cslib.Circuits.Circuit (linearArithSignature ℚ) 1 1} {F : ContinuousCDF}
    (hCF : IsWellBehavedCDFCircuit c₀ C F) {δ₀_q : ℚ}
    (hδ0 : 0 < (δ₀_q : ℝ)) (hδ1 : (δ₀_q : ℝ) < 1) {L' : ℝ≥0}
    (hF'_lip : LipschitzOnWith L' (perturbedStronglyIncCDF F hδ0 hδ1) (Icc (0 : ℝ) 1))
    {s_next U_next b_i : ℚ} (hb0 : 0 ≤ b_i) (hbs : b_i ≤ s_next) (hs1 : s_next ≤ 1)
    (_ : 0 ≤ U_next) (_ : U_next ≤ 1) (acc : List ℚ) :
    let res := compStratStepRat c₀ C.code δ₀_q n T_in (acc, (s_next, U_next)) b_i
    res.1 = res.2.1 :: acc ∧
      ((res.2.1 : ℝ), (res.2.2 : ℝ)) =
        compStratStep n (perturbedStronglyIncCDF F hδ0 hδ1) T_in
          ((s_next : ℝ), (U_next : ℝ)) (b_i : ℝ) := by
  let F' := perturbedStronglyIncCDF F hδ0 hδ1
  have hbis_cast : ∀ (b_lo s_hi U_hi : ℚ), 0 ≤ b_lo → b_lo ≤ s_hi → s_hi ≤ 1 →
      ((bisectInnerRat c₀ C.code δ₀_q n b_lo s_hi U_hi T_in : ℚ) : ℝ) =
        bisectInner n F' (b_lo : ℝ) (s_hi : ℝ) (U_hi : ℝ) T_in := by
    intro b_lo s_hi U_hi hblo0 hblos hshi1
    have hlo0 : clamp01Rat b_lo = b_lo := clamp01Rat_of_mem hblo0 (hblos.trans hshi1)
    have hhi_r : clamp01Rat s_hi = s_hi := clamp01Rat_of_mem (hblo0.trans hblos) hshi1
    dsimp [bisectInnerRat]
    rw [bisectInner_eq, hlo0, hhi_r]
    by_cases heq_bs : s_hi ≤ b_lo
    · have h_eq : s_hi = b_lo := le_antisymm heq_bs hblos
      rw [h_eq]
      simp only [le_rfl, decide_true, ↓reduceIte]
      have hconst_r : ∀ t, (bisectInnerStepRat c₀ C.code δ₀_q n b_lo b_lo U_hi)^[t] (b_lo, b_lo) =
          (b_lo, b_lo) := fun t ↦ by
        induction t with
        | zero => rfl
        | succ t ih => rw [Function.iterate_succ_apply', ih, bisectInnerStepRat]; norm_num
      have hconst_f : ∀ t, (bisectInnerStep n F' (b_lo : ℝ) (b_lo : ℝ) (U_hi : ℝ))^[t]
          ((b_lo : ℝ), (b_lo : ℝ)) = ((b_lo : ℝ), (b_lo : ℝ)) := fun t ↦ by
        induction t with
        | zero => rfl
        | succ t ih =>
          rw [Function.iterate_succ_apply', ih]
          have hmid : ((b_lo : ℝ) + (b_lo : ℝ)) / 2 = (b_lo : ℝ) := by ring
          by_cases hle : ((b_lo : ℝ) - (b_lo : ℝ)) *
              cdfWinProb n F' (((b_lo : ℝ) + (b_lo : ℝ)) / 2) (b_lo : ℝ) ≤ (U_hi : ℝ)
          · rw [bisectInnerStep_of_le hle, hmid]
          · rw [bisectInnerStep_of_not_le hle, hmid]
      rw [hconst_r, hconst_f]; push_cast; ring
    · simp only [heq_bs, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hloop_eq : ∀ t : ℕ,
          let lh := (bisectInnerStepRat c₀ C.code δ₀_q n b_lo s_hi U_hi)^[t] (b_lo, s_hi)
          b_lo ≤ lh.1 ∧ lh.1 ≤ lh.2 ∧ lh.2 ≤ s_hi ∧
            ((lh.1 : ℝ), (lh.2 : ℝ)) =
              (bisectInnerStep n F' (b_lo : ℝ) (s_hi : ℝ) (U_hi : ℝ))^[t]
                ((b_lo : ℝ), (s_hi : ℝ)) := by
        intro t; induction t with
        | zero => exact ⟨le_rfl, hblos, le_rfl, rfl⟩
        | succ t ih =>
          obtain ⟨h1, h12, h2, hpair⟩ := ih
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← hpair]
          set lh := (bisectInnerStepRat c₀ C.code δ₀_q n b_lo s_hi U_hi)^[t] (b_lo, s_hi)
          set mid := (lh.1 + lh.2) / 2
          have hmid0 : 0 ≤ mid := by dsimp [mid]; linarith
          have hmid1 : mid ≤ 1 := by dsimp [mid]; linarith
          have hwin_eq : (((s_hi - b_lo) * cdfWinProbRat c₀ C.code δ₀_q n mid s_hi : ℚ) : ℝ) =
              ((s_hi : ℝ) - (b_lo : ℝ)) * cdfWinProb n F' (mid : ℝ) (s_hi : ℝ) := by
            rw [Rat.cast_mul, Rat.cast_sub, cast_cdfWinProbRat hCF hδ0 hδ1 mid s_hi,
              clamp01Rat_of_mem hmid0 hmid1, clamp01Rat_of_mem (hblo0.trans hblos) hshi1]
          have hiff : ((s_hi - b_lo) * cdfWinProbRat c₀ C.code δ₀_q n mid s_hi ≤ U_hi) ↔
              (((s_hi : ℝ) - (b_lo : ℝ)) * cdfWinProb n F' (mid : ℝ) (s_hi : ℝ) ≤ (U_hi : ℝ)) := by
            rw [← hwin_eq, Rat.cast_le]
          have hmid_cast : (mid : ℝ) = ((lh.1 : ℝ) + (lh.2 : ℝ)) / 2 := by
            dsimp [mid]; push_cast; rfl
          dsimp only [bisectInnerStepRat]
          rw [show (lh.1 + lh.2) / 2 = mid from rfl]
          by_cases hc : (s_hi - b_lo) * cdfWinProbRat c₀ C.code δ₀_q n mid s_hi ≤ U_hi
          · have hcr : ((s_hi : ℝ) - (b_lo : ℝ)) *
                cdfWinProb n F' (((lh.1 : ℝ) + (lh.2 : ℝ)) / 2) (s_hi : ℝ) ≤ (U_hi : ℝ) := by
              rw [← hmid_cast]; exact hiff.mp hc
            simp only [decide_eq_true_eq.mpr hc, ↓reduceIte]
            rw [bisectInnerStep_of_le hcr, ← hmid_cast]
            exact ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith, h2, rfl⟩
          · have hcr : ¬(((s_hi : ℝ) - (b_lo : ℝ)) *
                cdfWinProb n F' (((lh.1 : ℝ) + (lh.2 : ℝ)) / 2) (s_hi : ℝ) ≤ (U_hi : ℝ)) := by
              rw [← hmid_cast]; exact mt hiff.mpr hc
            simp only [decide_eq_false_iff_not.mpr hc, Bool.false_eq_true, ↓reduceIte]
            rw [bisectInnerStep_of_not_le hcr, ← hmid_cast]
            exact ⟨h1, by dsimp [mid]; linarith, by dsimp [mid]; linarith, rfl⟩
      obtain ⟨_, _, _, hpair⟩ := hloop_eq T_in
      push_cast; rw [← hpair]
  have hbc : clamp01Rat b_i = b_i := clamp01Rat_of_mem hb0 (hbs.trans hs1)
  have hw_top_cast : (((s_next - b_i) * cdfWinProbRat c₀ C.code δ₀_q n s_next s_next : ℚ) : ℝ) =
      ((s_next : ℝ) - (b_i : ℝ)) * cdfWinProb n F' (s_next : ℝ) (s_next : ℝ) := by
    rw [Rat.cast_mul, Rat.cast_sub, cast_cdfWinProbRat hCF hδ0 hδ1 s_next s_next,
      clamp01Rat_of_mem (hb0.trans hbs) hs1]
  have hw_bot_cast : (((s_next - b_i) * cdfWinProbRat c₀ C.code δ₀_q n b_i s_next : ℚ) : ℝ) =
      ((s_next : ℝ) - (b_i : ℝ)) * cdfWinProb n F' (b_i : ℝ) (s_next : ℝ) := by
    rw [Rat.cast_mul, Rat.cast_sub, cast_cdfWinProbRat hCF hδ0 hδ1 b_i s_next,
      clamp01Rat_of_mem hb0 (hbs.trans hs1), clamp01Rat_of_mem (hb0.trans hbs) hs1]
  dsimp only [compStratStepRat]
  rw [hbc]
  by_cases hc1 : (s_next - b_i) * cdfWinProbRat c₀ C.code δ₀_q n s_next s_next ≤ U_next
  · have hc1_r : ((s_next : ℝ) - (b_i : ℝ)) * cdfWinProb n F' (s_next : ℝ) (s_next : ℝ) ≤
        (U_next : ℝ) := by rw [← hw_top_cast]; exact_mod_cast hc1
    rw [compStratStep_of_le hc1_r]; simp [hc1]
  · have hc1_r : ¬(((s_next : ℝ) - (b_i : ℝ)) * cdfWinProb n F' (s_next : ℝ) (s_next : ℝ) ≤
        (U_next : ℝ)) := by rw [← hw_top_cast]; exact_mod_cast hc1
    by_cases hc2 : U_next ≤ (s_next - b_i) * cdfWinProbRat c₀ C.code δ₀_q n b_i s_next
    · have hc2_r : (U_next : ℝ) ≤
          ((s_next : ℝ) - (b_i : ℝ)) * cdfWinProb n F' (b_i : ℝ) (s_next : ℝ) := by
        rw [← hw_bot_cast]; exact_mod_cast hc2
      rw [compStratStep_of_not_le_of_le hc1_r hc2_r]; simp [hc1, hc2]
    · have hc2_r : ¬((U_next : ℝ) ≤
          ((s_next : ℝ) - (b_i : ℝ)) * cdfWinProb n F' (b_i : ℝ) (s_next : ℝ)) := by
        rw [← hw_bot_cast]; exact_mod_cast hc2
      rw [compStratStep_of_not_le_of_not_le hc1_r hc2_r]
      simp only [decide_eq_false_iff_not.mpr hc1, decide_eq_false_iff_not.mpr hc2,
        Bool.false_eq_true, ↓reduceIte]
      set s_i := bisectInnerRat c₀ C.code δ₀_q n b_i s_next U_next T_in
      have hsi_cast := hbis_cast b_i s_next U_next hb0 hbs hs1
      have hsi_01 : 0 ≤ s_i ∧ s_i ≤ 1 := by
        obtain ⟨h0, h1, -⟩ := (bisectInnerRat_spec_and_poly c₀).2
          C.code δ₀_q n b_i s_next U_next T_in
        exact ⟨h0, h1⟩
      have hUi_raw_cast :
          (((s_i - b_i) * cdfWinProbRat c₀ C.code δ₀_q n s_i s_next : ℚ) : ℝ) =
            ((s_i : ℝ) - (b_i : ℝ)) * cdfWinProb n F' (s_i : ℝ) (s_next : ℝ) := by
        rw [Rat.cast_mul, Rat.cast_sub, cast_cdfWinProbRat hCF hδ0 hδ1 s_i s_next,
          clamp01Rat_of_mem hsi_01.1 hsi_01.2, clamp01Rat_of_mem (hb0.trans hbs) hs1]
      have hbs_strict : (b_i : ℝ) < (s_next : ℝ) := by
        by_contra hle
        obtain rfl : s_next = b_i :=
          Rat.cast_injective (le_antisymm (not_lt.mp hle) (by exact_mod_cast hbs))
        exact hc2 (le_of_not_ge hc1)
      obtain ⟨hsi_mem_r, -⟩ := bisectInner_spec F' hF'_lip (by exact_mod_cast hb0) hbs_strict
        (by exact_mod_cast hs1) (not_le.mp hc2_r) (not_le.mp hc1_r) T_in
      rw [← hsi_cast] at hsi_mem_r
      have hUi_01_r : ((s_i : ℝ) - (b_i : ℝ)) * cdfWinProb n F' (s_i : ℝ) (s_next : ℝ) ∈
          Icc (0 : ℝ) 1 := by
        have hs1_01 : (s_next : ℝ) ∈ Icc (0 : ℝ) 1 :=
          ⟨by exact_mod_cast (hb0.trans hbs), by exact_mod_cast hs1⟩
        have hsi_01_r : (s_i : ℝ) ∈ Icc (0 : ℝ) 1 :=
          ⟨by exact_mod_cast hsi_01.1, by exact_mod_cast hsi_01.2⟩
        have hw_nn := cdfWinProb_nonneg n (F'.mem_Icc hsi_01_r).1 (F'.mem_Icc hs1_01).1
        have hw_le1 := cdfWinProb_le_one n (F'.mem_Icc hsi_01_r).1 (F'.mem_Icc hsi_01_r).2
          (F'.mem_Icc hs1_01).1 (F'.mem_Icc hs1_01).2
        have hb0_r : (0 : ℝ) ≤ (b_i : ℝ) := by exact_mod_cast hb0
        exact ⟨mul_nonneg (sub_pos.mpr hsi_mem_r.1).le hw_nn,
          (mul_le_mul (by linarith [hsi_01_r.2, hb0_r]) hw_le1 hw_nn zero_le_one).trans
            (by norm_num)⟩
      have hUi_01_q : 0 ≤ (s_i - b_i) * cdfWinProbRat c₀ C.code δ₀_q n s_i s_next ∧
          (s_i - b_i) * cdfWinProbRat c₀ C.code δ₀_q n s_i s_next ≤ 1 := by
        rw [← Rat.cast_nonneg (K := ℝ), ← Rat.cast_le (K := ℝ), Rat.cast_one, hUi_raw_cast]
        exact hUi_01_r
      refine ⟨trivial, Prod.ext hsi_cast ?_⟩
      rw [clamp01Rat_of_mem hUi_01_q.1 hUi_01_q.2, hUi_raw_cast, hsi_cast]

/-- **Theorem 4.1, White-Box Model (`arxiv-FPA.tex:745`)**: For any fixed multiplication-depth
constant `c₀ : ℕ`, `cdfpaWhiteBoxEval c₀` is computable in deterministic polynomial time on
multi-tape Turing machines (`ComputableInPolyTime`), and for every `n ≥ 2`, rational discrete
bidding space `B_q : RationalDiscreteBids m₁`, `c₀`-well-behaved circuit `C` computing an
`L`-Lipschitz (`L = (L_q : ℝ) ≥ 1`) `ContinuousCDF` `F`, and rational accuracy `ε_q > 0`,
`cdfpaWhiteBoxEval c₀` outputs `m₁ + 2` rational jump points defining a monotone, no-overbidding
`(ε_q : ℝ)`-approximate symmetric BNE under `F.measure`. -/
theorem cdfpa_whiteBox_main (c₀ : ℕ) :
    ComputableInPolyTime (cdfpaWhiteBoxEval c₀) encWhiteBoxCDFPAInput (encList encRat) ∧
      ∀ {n m₁ : ℕ}, 2 ≤ n → ∀ (B_q : RationalDiscreteBids m₁)
        (C : Cslib.Circuits.Circuit (linearArithSignature ℚ) 1 1) (F : ContinuousCDF)
        {L_q ε_q : ℚ}, 0 < L_q → 0 < ε_q →
        IsWellBehavedCDFCircuit c₀ C F →
        LipschitzOnWith (Real.toNNReal (L_q : ℝ)) F (Icc (0 : ℝ) 1) →
        let out := cdfpaWhiteBoxEval c₀ ((((n, List.ofFn B_q.bids), L_q), ε_q), ⟨1, C⟩)
        let s : Fin (m₁ + 2) → ℝ := fun i ↦ (out.getD i.val 0 : ℝ)
        out.length = m₁ + 2 ∧
          ∃ (hs0 : s 0 = 0) (hsl : s (Fin.last (m₁ + 1)) = 1) (hsm : Monotone s),
            IsMonotoneNoOverbiddingApproxBNE n F.measure B_q.toDiscreteBids.bidSet (ε_q : ℝ)
              (B_q.toDiscreteBids.toJumpStrategy s hs0 hsl hsm).eval := by
  refine ⟨computableInPolyTime_cdfpaWhiteBoxEval c₀,
    fun {n m₁} hn B_q C F {L_q ε_q} hLq_pos hεq_pos hCF hF_lip ↦ ?_⟩
  intro out s
  let B := B_q.toDiscreteBids
  set L : ℝ≥0 := Real.toNNReal (L_q : ℝ)
  have hL_coe : (L : ℝ) = (L_q : ℝ) := Real.coe_toNNReal _ (by exact_mod_cast hLq_pos.le)
  have hL1 : 1 ≤ (L : ℝ) := one_le_of_lipschitz_continuousCDF F hF_lip
  have hε_pos : (0 : ℝ) < (ε_q : ℝ) := by exact_mod_cast hεq_pos
  by_cases hε1_q : 1 ≤ ε_q
  · have hout_triv : out = (0 : ℚ) :: List.replicate (m₁ + 1) 1 := by
      have hcond_true :
          (decide (1 ≤ ε_q) || decide (n < 2) || (List.ofFn B_q.bids).isEmpty) = true := by
        simp [hε1_q]
      dsimp only [out, cdfpaWhiteBoxEval]
      simp only [hcond_true, ↓reduceIte, List.length_ofFn]
    have hs_eq : s = B.trivialJumpStrategy.jumps := by
      ext i
      change ((out.getD i.val 0 : ℚ) : ℝ) = _
      rw [hout_triv, B.jumps_trivialJumpStrategy]
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp
      · have hj_lt : j.val < (List.replicate (m₁ + 1) (1 : ℚ)).length := by simp [j.is_lt]
        rw [Fin.val_succ, List.getD_cons_succ, list_getD_eq_getElem _ _ hj_lt,
          List.getElem_replicate]
        simp [Fin.succ_ne_zero]
    refine ⟨by rw [hout_triv]; simp, ?_⟩
    rw [hs_eq]
    refine ⟨B.trivialJumpStrategy.jumps_zero, B.trivialJumpStrategy.jumps_last,
      B.trivialJumpStrategy.jumps_mono, ?_⟩
    rw [B.toJumpStrategy_jumps_trivialJumpStrategy]
    exact cdfpa_trivial_bne_of_one_le (n := n) (by omega) F.support_subset B
      (by exact_mod_cast hε1_q)
  · have hε_lt1_q : ε_q < 1 := not_le.mp hε1_q
    have hε_lt1 : (ε_q : ℝ) < 1 := by exact_mod_cast hε_lt1_q
    have hcond_false :
        (decide (1 ≤ ε_q) || decide (n < 2) || (List.ofFn B_q.bids).isEmpty) = false := by
      simp [hε1_q, show ¬(n < 2) by omega]
    set δ₀_q : ℚ := ε_q / (3 * (n : ℚ))
    set δ₀ : ℝ := (ε_q : ℝ) / (3 * (n : ℝ))
    have hδ₀_cast : (δ₀_q : ℝ) = δ₀ := by dsimp [δ₀_q, δ₀]; push_cast; rfl
    have hδ0 : 0 < δ₀ := by dsimp [δ₀]; positivity
    have hδ1 : δ₀ < 1 := by
      dsimp [δ₀]
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_lt_one (by positivity)]; linarith
    let F' := perturbedStronglyIncCDF F hδ0 hδ1
    obtain ⟨_, hF'_lip, hF'_strong, htransfer⟩ :=
      cdfpa_wlog_strongly_increasing (m₁ := m₁) hn F hF_lip hε_pos hε_lt1
    set bids_list := List.ofFn B_q.bids
    set E_L : ℕ := (encRat L_q).length + 1
    set E_δ : ℕ := (encRat δ₀_q).length + 1
    set E_α : ℕ := (encList encRat bids_list).length + 1
    set T_out : ℕ := (m₁ + 1) * (7 + 3 * n + 4 * E_L + 5 * n * E_δ + 3 * n * E_α)
    set T_in : ℕ := T_out + n + E_L + 1
    -- 1. Prove `1 / 2 ^ T_out ≤ cdfpaDelta` and `n * L / 2 ^ T_in ≤ cdfpaDelta`:
    have hstep_bds : 1 / (2 : ℝ) ^ T_out ≤ cdfpaDelta n (m₁ + 1) L δ₀ B.minGap ∧
        (n : ℝ) * (L : ℝ) / (2 : ℝ) ^ T_in ≤ cdfpaDelta n (m₁ + 1) L δ₀ B.minGap := by
      have hn_pow : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
      have hL_pow : (L : ℝ) ≤ (2 : ℝ) ^ E_L := by
        rw [hL_coe]
        have h1 : (L_q : ℝ) ≤ (L_q.num.natAbs : ℝ) := by
          calc (L_q : ℝ) = (L_q.num : ℝ) / (L_q.den : ℝ) := by
                exact_mod_cast (Rat.num_div_den L_q).symm
            _ ≤ (L_q.num : ℝ) / 1 := div_le_div_of_nonneg_left
                (by exact_mod_cast Rat.num_nonneg.mpr hLq_pos.le) zero_lt_one
                (by exact_mod_cast L_q.pos)
            _ = (L_q.num : ℝ) := div_one _
            _ ≤ (L_q.num.natAbs : ℝ) := by
                rw [← Int.cast_natCast]
                exact Int.cast_le.mpr (by omega)
        have h2 : (L_q.num.natAbs : ℝ) ≤ (2 : ℝ) ^ E_L := by
          exact_mod_cast (natAbs_num_lt_two_pow_length_encRat L_q).le.trans
            (Nat.pow_le_pow_right (by omega) (by dsimp [E_L]; omega))
        exact h1.trans h2
      have hδ_pow : 1 / δ₀ ≤ (2 : ℝ) ^ E_δ := by
        have hδq_pos : 0 < δ₀_q := by dsimp [δ₀_q]; positivity
        have hnum_ge1 : (1 : ℝ) ≤ (δ₀_q.num : ℝ) := by
          exact_mod_cast Int.add_one_le_iff.mpr (Rat.num_pos.mpr hδq_pos)
        calc 1 / δ₀ = 1 / (δ₀_q : ℝ) := by rw [hδ₀_cast]
          _ = (δ₀_q.den : ℝ) / (δ₀_q.num : ℝ) := by
              have : (δ₀_q : ℝ) = (δ₀_q.num : ℝ) / (δ₀_q.den : ℝ) := by
                exact_mod_cast (Rat.num_div_den δ₀_q).symm
              rw [this, one_div_div]
          _ ≤ (δ₀_q.den : ℝ) / 1 :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) zero_lt_one hnum_ge1
          _ = (δ₀_q.den : ℝ) := div_one _
          _ ≤ (2 : ℝ) ^ E_δ := by
              exact_mod_cast (den_lt_two_pow_length_encRat δ₀_q).le.trans
                (Nat.pow_le_pow_right (by omega) (by dsimp [E_δ]; omega))
      have hα_pow : 1 / B.minGap ≤ (2 : ℝ) ^ E_α := by
        set D_b : ℕ := (bids_list.map Rat.den).prod
        have hDb_pos : 1 ≤ D_b := List.one_le_prod_of_one_le fun d hd ↦ by
          obtain ⟨q, -, rfl⟩ := List.mem_map.mp hd; exact q.pos
        have hDb_le_gap : (1 : ℝ) / (D_b : ℝ) ≤ B.minGap := B_q.inv_prod_den_le_minGap
        calc 1 / B.minGap ≤ 1 / (1 / (D_b : ℝ)) :=
              one_div_le_one_div_of_le (by positivity) hDb_le_gap
          _ = (D_b : ℝ) := one_div_one_div _
          _ ≤ (2 : ℝ) ^ E_α := by
              exact_mod_cast (prod_den_le_two_pow_encList_rat bids_list).trans
                (Nat.pow_le_pow_right (by omega) (by dsimp [E_α]; omega))
      exact cdfpaSteps_bounds_of_pow hn hL1 hδ0 B.minGap_pos hn_pow hL_pow hδ_pow hα_pow
    -- 2. Exact cast agreement between `compStratRat` and `compStratJumps n F' B T_in`:
    have hF'_eq : perturbedStronglyIncCDF F (show 0 < (δ₀_q : ℝ) by rwa [hδ₀_cast])
        (show (δ₀_q : ℝ) < 1 by rwa [hδ₀_cast]) = F' := by
      ext x; simp [F', perturbedStronglyIncCDF_apply, hδ₀_cast]
    have hstep_cast : ∀ (s_next U_next b_i : ℚ),
        0 ≤ b_i → b_i ≤ s_next → s_next ≤ 1 → 0 ≤ U_next → U_next ≤ 1 →
        ∀ acc : List ℚ,
          let res := compStratStepRat c₀ C.code δ₀_q n T_in (acc, (s_next, U_next)) b_i
          res.1 = res.2.1 :: acc ∧
          ((res.2.1 : ℝ), (res.2.2 : ℝ)) =
            compStratStep n F' T_in ((s_next : ℝ), (U_next : ℝ)) (b_i : ℝ) := by
      intro s_next U_next b_i hb0 hbs hs1 hU0 hU1 acc
      have h := cast_compStratStepRat (n := n) (T_in := T_in) hCF
        (by rwa [hδ₀_cast]) (by rwa [hδ₀_cast]) (by rwa [hF'_eq]) hb0 hbs hs1 hU0 hU1 acc
      rwa [hF'_eq] at h
    -- Induction on `k ≤ m₁ + 1` matching `compStratRat` with `compStratState`:
    have hcomp_cast : ∀ (U_top : ℚ), 0 ≤ U_top → U_top ≤ 1 →
        let out := compStratRat c₀ C.code δ₀_q n bids_list.reverse T_in U_top
        out.length = m₁ + 2 ∧
        ∀ i : Fin (m₁ + 2), ((out.getD i.val 0 : ℚ) : ℝ) =
          compStratJumps n F' B T_in (U_top : ℝ) i := by
      intro U_top hU0 hU1
      have hrev_len : bids_list.reverse.length = m₁ + 1 := by simp [bids_list]
      have hrev_elem : ∀ k : ℕ, (hk : k < m₁ + 1) →
          bids_list.reverse[k]'(by omega) = B_q.bids ⟨m₁ - k, by omega⟩ := fun k hk ↦ by
        simp only [bids_list, List.getElem_reverse, List.length_ofFn, List.getElem_ofFn]
        exact congrArg B_q.bids (Fin.ext rfl)
      have hU_mem_r : (U_top : ℝ) ∈ Icc (0 : ℝ) 1 :=
        ⟨by exact_mod_cast hU0, by exact_mod_cast hU1⟩
      have hprefix : ∀ k : ℕ, (hk : k ≤ m₁ + 1) →
          let st := (bids_list.reverse.take k).foldl
            (compStratStepRat c₀ C.code δ₀_q n T_in) ([1], (1, clamp01Rat U_top))
          st.1.length = k + 1 ∧
          ((st.2.1 : ℝ), (st.2.2 : ℝ)) = compStratState n F' B T_in (U_top : ℝ) k ∧
          ∀ idx : ℕ, idx < k + 1 →
            ((st.1.getD idx 0 : ℚ) : ℝ) =
              (compStratState n F' B T_in (U_top : ℝ) (k - idx)).1 := by
        intro k; induction k with
        | zero =>
          intro _
          simp only [List.take_zero, List.foldl_nil, clamp01Rat_of_mem hU0 hU1, compStratState_zero]
          refine ⟨rfl, by simp, fun idx hidx ↦ ?_⟩
          have : idx = 0 := by omega
          subst this; simp
        | succ k ih =>
          intro hk
          have hk_lt : k < bids_list.reverse.length := by omega
          obtain ⟨hlen_p, hst_p, hvec_p⟩ := ih (by omega)
          rw [List.take_succ_eq_append_getElem hk_lt, List.foldl_append, List.foldl_cons,
            List.foldl_nil, hrev_elem k (by omega)]
          set prev := (bids_list.reverse.take k).foldl
            (compStratStepRat c₀ C.code δ₀_q n T_in) ([1], (1, clamp01Rat U_top))
          let i : Fin (m₁ + 1) := ⟨m₁ - k, by omega⟩
          have hinv_prev := (compStrat_invariants n F' B T_in hU_mem_r).1 i.succ
          have hidx_s : m₁ + 1 - i.succ.val = k := by dsimp [i]; omega
          rw [compStratJumps_apply, compStratUtils_apply, hidx_s,
            ← congrArg Prod.fst hst_p, ← congrArg Prod.snd hst_p] at hinv_prev
          dsimp only at hinv_prev
          have hbi0 : 0 ≤ B_q.bids i :=
            B_q.bids_zero ▸ B_q.bids_strictMono.monotone (Fin.zero_le i)
          have hbi_le_s : B_q.bids i ≤ prev.2.1 := by
            have hlt : (B_q.bids i : ℝ) < (prev.2.1 : ℝ) := by
              rw [← B_q.bids_toDiscreteBids i]
              exact (B.extBid_castSucc i ▸ B.extBid_strictMono Fin.castSucc_lt_succ).trans_le
                hinv_prev.1
            exact_mod_cast hlt.le
          have hs_le1 : prev.2.1 ≤ 1 := by exact_mod_cast hinv_prev.2.1
          have hUp0 : 0 ≤ prev.2.2 := by exact_mod_cast hinv_prev.2.2.1
          have hUp1 : prev.2.2 ≤ 1 := by exact_mod_cast hinv_prev.2.2.2
          obtain ⟨hcons, hstep_eq⟩ :=
            hstep_cast prev.2.1 prev.2.2 (B_q.bids i) hbi0 hbi_le_s hs_le1 hUp0 hUp1 prev.1
          have hk_le : k ≤ m₁ := by omega
          have hstate_succ : compStratState n F' B T_in (U_top : ℝ) (k + 1) =
              compStratStep n F' T_in ((prev.2.1 : ℝ), (prev.2.2 : ℝ)) (B_q.bids i : ℝ) := by
            rw [compStratState_succ_of_le n F' B T_in (U_top : ℝ) hk_le, ← hst_p]
            exact congrArg _ (B_q.bids_toDiscreteBids i)
          refine ⟨by rw [hcons, List.length_cons, hlen_p], hstep_eq.trans hstate_succ.symm,
            fun idx hidx ↦ ?_⟩
          rw [hcons]
          rcases Nat.eq_zero_or_pos idx with rfl | hidx_pos
          · simp only [List.getD_cons_zero, Nat.sub_zero]
            exact congrArg Prod.fst (hstep_eq.trans hstate_succ.symm)
          · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hidx_pos.ne'
            simp only [List.getD_cons_succ, Nat.succ_sub_succ_eq_sub]
            exact hvec_p j (by omega)
      obtain ⟨hlen_f, _, hvec_f⟩ := hprefix (m₁ + 1) le_rfl
      have htake_all : bids_list.reverse.take (m₁ + 1) = bids_list.reverse :=
        List.take_of_length_le (by omega)
      dsimp [compStratRat]
      rw [← htake_all]
      exact ⟨hlen_f, fun i ↦ by rw [compStratJumps_apply]; exact hvec_f i.val i.is_lt⟩
    -- 3. Induction on `t ≤ T_out` matching `cdfpaOuterStepRat` with `cdfpaOuterState`:
    have houter_cast : ∀ t : ℕ,
        let st_q := (cdfpaOuterStepRat c₀ C.code δ₀_q n bids_list.reverse T_in)^[t]
          ((0, 1), compStratRat c₀ C.code δ₀_q n bids_list.reverse T_in 1)
        let st_r := cdfpaOuterState n F' B T_in t
        0 ≤ st_q.1.1 ∧ st_q.1.1 ≤ st_q.1.2 ∧ st_q.1.2 ≤ 1 ∧
          (st_q.1.1 : ℝ) = st_r.1 ∧ (st_q.1.2 : ℝ) = st_r.2.1 ∧
          st_q.2.length = m₁ + 2 ∧
          ∀ i : Fin (m₁ + 2), ((st_q.2.getD i.val 0 : ℚ) : ℝ) = st_r.2.2 i := by
      intro t; induction t with
      | zero =>
        obtain ⟨hlen1, hvec1⟩ := hcomp_cast 1 zero_le_one le_rfl
        dsimp only
        rw [cdfpaOuterState_zero]
        exact ⟨le_rfl, zero_le_one, le_rfl, Rat.cast_zero, Rat.cast_one, hlen1,
          fun i ↦ by simpa using hvec1 i⟩
      | succ t ih =>
        obtain ⟨hlo0, hle_lh, hhi1, hlo_c, hhi_c, hlen_sr, hvec_sr⟩ := ih
        dsimp only
        rw [Function.iterate_succ_apply', cdfpaOuterState_succ]
        set prev_q := (cdfpaOuterStepRat c₀ C.code δ₀_q n bids_list.reverse T_in)^[t]
          ((0, 1), compStratRat c₀ C.code δ₀_q n bids_list.reverse T_in 1)
        set U_mid_q := (prev_q.1.1 + prev_q.1.2) / 2
        have hUmid0 : 0 ≤ U_mid_q := by dsimp [U_mid_q]; linarith
        have hUmid1 : U_mid_q ≤ 1 := by dsimp [U_mid_q]; linarith
        have hUmid_c : (U_mid_q : ℝ) =
            ((cdfpaOuterState n F' B T_in t).1 + (cdfpaOuterState n F' B T_in t).2.1) / 2 := by
          dsimp [U_mid_q]; push_cast; rw [hlo_c, hhi_c]
        obtain ⟨hlen_mid, hvec_mid⟩ := hcomp_cast U_mid_q hUmid0 hUmid1
        set s_mid_q := compStratRat c₀ C.code δ₀_q n bids_list.reverse T_in U_mid_q
        have hhead_eq : s_mid_q.headD 0 = s_mid_q.getD 0 0 := by
          rcases s_mid_q with _ | ⟨hd, tl⟩
          · simp at hlen_mid
          · rfl
        have hs0_cast : ((s_mid_q.headD 0 : ℚ) : ℝ) =
            compStratJumps n F' B T_in (U_mid_q : ℝ) 0 := by
          rw [hhead_eq]; exact hvec_mid 0
        have hzero_iff : (s_mid_q.headD 0 = 0) ↔
            (compStratJumps n F' B T_in
              (((cdfpaOuterState n F' B T_in t).1 + (cdfpaOuterState n F' B T_in t).2.1) / 2) 0 =
                0) := by
          simp only [← hUmid_c, ← hs0_cast, Rat.cast_eq_zero]
        dsimp only [cdfpaOuterStepRat]
        rw [show (prev_q.1.1 + prev_q.1.2) / 2 = U_mid_q from rfl,
          show compStratRat c₀ C.code δ₀_q n bids_list.reverse T_in U_mid_q = s_mid_q from rfl]
        by_cases hz : s_mid_q.headD 0 = 0
        · rw [cdfpaOuterStep_of_eq_zero (hzero_iff.mp hz)]
          simp only [decide_eq_true_eq.mpr hz, ↓reduceIte]
          exact ⟨hUmid0, by dsimp [U_mid_q]; linarith, hhi1, hUmid_c, hhi_c, hlen_sr, hvec_sr⟩
        · rw [cdfpaOuterStep_of_ne_zero (mt hzero_iff.mpr hz)]
          simp only [decide_eq_false_iff_not.mpr hz, Bool.false_eq_true, ↓reduceIte]
          exact ⟨hlo0, by dsimp [U_mid_q]; linarith, hUmid1, hlo_c, hUmid_c, hlen_mid,
            fun i ↦ by rw [← hUmid_c]; exact hvec_mid i⟩
    -- 4. Put everything together!
    obtain ⟨_, _, _, _, _, hlen_fin, hvec_fin⟩ := houter_cast T_out
    have hout_eq : out = cdfpaOuterRat c₀ C.code δ₀_q n bids_list.reverse T_in T_out := by
      dsimp only [out, cdfpaWhiteBoxEval]
      rw [hcond_false]
      simp [bids_list, δ₀_q, E_L, E_δ, E_α, T_out, T_in]
    set st_fin := (cdfpaOuterStepRat c₀ C.code δ₀_q n bids_list.reverse T_in)^[T_out]
      ((0, 1), compStratRat c₀ C.code δ₀_q n bids_list.reverse T_in 1)
    have hout_len : (cdfpaOuterRat c₀ C.code δ₀_q n bids_list.reverse T_in T_out).length =
        m₁ + 2 := by
      dsimp [cdfpaOuterRat]
      change (0 :: st_fin.2.tail).length = m₁ + 2
      rw [List.length_cons, List.length_tail, hlen_fin]
      omega
    have hs_vec_eq : s = cdfpaOuterJumps n F' B T_in T_out := by
      ext i
      change ((out.getD i.val 0 : ℚ) : ℝ) = _
      rw [hout_eq, cdfpaOuterJumps_eq_ite]
      dsimp [cdfpaOuterRat]
      change (((0 :: st_fin.2.tail).getD i.val 0 : ℚ) : ℝ) = _
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
      · simp
      · simp only [Fin.succ_ne_zero, ↓reduceIte, Fin.val_succ, List.getD_cons_succ]
        rcases hst2 : st_fin.2 with _ | ⟨hd, tl⟩
        · rw [hst2] at hlen_fin; simp at hlen_fin
        · have hget : (hd :: tl).tail.getD j.val 0 = st_fin.2.getD j.succ.val 0 := by
            rw [hst2]; rfl
          rw [hget]
          exact hvec_fin j.succ
    obtain ⟨hs0, hsl, hsm, hbne_F'⟩ :=
      cdfpa_outer_correct hn F' hF'_lip hδ0 hδ1.le hF'_strong B hstep_bds.1 hstep_bds.2
    refine ⟨by rw [hout_eq]; exact hout_len, ?_⟩
    rw [hs_vec_eq]
    refine ⟨hs0, hsl, hsm, ?_⟩
    let S_out := B.toJumpStrategy (cdfpaOuterJumps n F' B T_in T_out) hs0 hsl hsm
    have hbne_F : IsSymmetricApproxBNE n F.measure B.bidSet (ε_q : ℝ) S_out.eval := by
      have h := htransfer S_out (by rw [B.bidSet_toJumpStrategy]; exact hbne_F'.1)
      rwa [B.bidSet_toJumpStrategy] at h
    exact ⟨hbne_F, hbne_F'.2.1, hbne_F'.2.2⟩

/-- **Theorem 4.1 (`arxiv-FPA.tex:745`, Complete Combined Statement)**:
1. **Black-Box Model**: For every `n ≥ 2`, `B : DiscreteBids m₁` (`m = m₁ + 1`, `α = B.minGap`),
   `L`-Lipschitz `ContinuousCDF` `F`, and `ε > 0`, `cdfpaBlackBoxOracleProg n B L ε` makes at most
   `cdfpaBlackBoxQueryBound n (m₁ + 1) L ε B.minGap = poly(n, m, log L, log(1/ε), log(1/α))`
   adaptive CDF value queries and outputs a monotone, no-overbidding `ε`-BNE.
2. **White-Box Model**: For any fixed multiplication-depth constant `c₀ : ℕ`, `cdfpaWhiteBoxEval c₀`
   is computable in deterministic polynomial time (`ComputableInPolyTime`) in `n` (unary) and the
   binary encoding of `(B_q, L_q, ε_q, C)`, and outputs rational jump points defining a monotone,
   no-overbidding `ε_q`-BNE whenever `C` is a `c₀`-well-behaved circuit computing `F`. -/
theorem cdfpa_main_theorem (c₀ : ℕ) :
    (∀ {n m₁ : ℕ}, 2 ≤ n → ∀ (B : DiscreteBids m₁) (F : ContinuousCDF) {L : ℝ≥0},
      LipschitzOnWith L F (Icc (0 : ℝ) 1) → ∀ {ε : ℝ}, 0 < ε →
        let prog := cdfpaBlackBoxOracleProg n B L ε
        let s := runCDFOracle F prog
        prog.IsQueryBounded (cdfpaBlackBoxQueryBound n (m₁ + 1) L ε B.minGap) ∧
          ∃ (hs0 : s 0 = 0) (hsl : s (Fin.last (m₁ + 1)) = 1) (hsm : Monotone s),
            IsMonotoneNoOverbiddingApproxBNE n F.measure B.bidSet ε
              (B.toJumpStrategy s hs0 hsl hsm).eval) ∧
    (ComputableInPolyTime (cdfpaWhiteBoxEval c₀) encWhiteBoxCDFPAInput (encList encRat) ∧
      ∀ {n m₁ : ℕ}, 2 ≤ n → ∀ (B_q : RationalDiscreteBids m₁)
        (C : Cslib.Circuits.Circuit (linearArithSignature ℚ) 1 1) (F : ContinuousCDF)
        {L_q ε_q : ℚ}, 0 < L_q → 0 < ε_q →
        IsWellBehavedCDFCircuit c₀ C F →
        LipschitzOnWith (Real.toNNReal (L_q : ℝ)) F (Icc (0 : ℝ) 1) →
        let out := cdfpaWhiteBoxEval c₀ ((((n, List.ofFn B_q.bids), L_q), ε_q), ⟨1, C⟩)
        let s : Fin (m₁ + 2) → ℝ := fun i ↦ (out.getD i.val 0 : ℝ)
        out.length = m₁ + 2 ∧
          ∃ (hs0 : s 0 = 0) (hsl : s (Fin.last (m₁ + 1)) = 1) (hsm : Monotone s),
            IsMonotoneNoOverbiddingApproxBNE n F.measure B_q.toDiscreteBids.bidSet (ε_q : ℝ)
              (B_q.toDiscreteBids.toJumpStrategy s hs0 hsl hsm).eval) :=
  ⟨fun {_ _} hn B F {_} hF_lip {_} hε ↦ cdfpa_blackBox_main hn B F hF_lip hε,
    cdfpa_whiteBox_main c₀⟩

-- Intended-domain joint non-vacuity check for Theorem 4.1 (`n = 2`, `m = 2` bids `{0, 1/2}`,
-- quadratic circuit CDF `F(x) = x ^ 2` with `L = 2`, `ε = 1 / 4`).
theorem cdfpa_main_nonvacuous :
    ∃ (B_q : RationalDiscreteBids 1)
      (C : Cslib.Circuits.Circuit (linearArithSignature ℚ) 1 1) (F : ContinuousCDF),
      IsWellBehavedCDFCircuit 1 C F ∧
      LipschitzOnWith (Real.toNNReal (2 : ℝ)) F (Icc (0 : ℝ) 1) ∧
      let out := cdfpaWhiteBoxEval 1 ((((2, List.ofFn B_q.bids), (2 : ℚ)), (1 / 4 : ℚ)), ⟨1, C⟩)
      let s : Fin 3 → ℝ := fun i ↦ (out.getD i.val 0 : ℝ)
      ∃ (hs0 : s 0 = 0) (hsl : s (Fin.last 2) = 1) (hsm : Monotone s),
        IsMonotoneNoOverbiddingApproxBNE 2 F.measure B_q.toDiscreteBids.bidSet (1 / 4 : ℝ)
          (B_q.toDiscreteBids.toJumpStrategy s hs0 hsl hsm).eval := by
  let B_q : RationalDiscreteBids 1 :=
    { bids := ![0, (1 / 2 : ℚ)], bids_zero := rfl, bids_last_lt_one := by norm_num [Fin.last]
      bids_strictMono := fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢ }
  let p0 : Cslib.Circuits.Program (linearArithSignature ℚ) 1 0 := .empty
  let p1 := p0.gate ⟨.bin .mul, ![Cslib.Circuits.Wire.input 0, Cslib.Circuits.Wire.input 0]⟩
  let C : Cslib.Circuits.Circuit (linearArithSignature ℚ) 1 1 := ⟨p1, ![Cslib.Circuits.Wire.gate 0]⟩
  let F : ContinuousCDF :=
    { toFun := fun x ↦ x ^ 2, zero_eq := by norm_num, one_eq := by norm_num
      mono := fun x hx _ _ hxy ↦ pow_le_pow_left₀ hx.1 hxy 2
      cont := (continuous_pow 2).continuousOn }
  have hwb : IsWellBehaved 1 C := by
    apply isWellBehaved_of_mulDepth_le
    have hd1 : p1.depthsWith LinearArithOp.mulCost (Fin.last 0) = 1 := by
      rw [Cslib.Circuits.Program.depthsWith_gate_last]
      simp [Cslib.Circuits.Line.depthWith, Fin.foldl_succ]
    have hm : mulDepth C = 1 := by
      rw [mulDepth_eq_depthWith]
      dsimp only [C, Cslib.Circuits.Circuit.depthWith, Fin.foldl_succ, Fin.foldl_zero,
        Cslib.Circuits.Program.wireDepthsWith]
      exact congrArg (Max.max 0) hd1
    have hs : C.size = 1 := rfl
    rw [hm, hs]; omega
  have hCF : IsWellBehavedCDFCircuit 1 C F := ⟨hwb, fun x _ ↦ by
    have he1 : p1.eval realInterpretation (fun _ : Fin 1 ↦ x) (Fin.last 0) = x ^ 2 := by
      rw [Cslib.Circuits.Program.eval_gate_last]
      simp [Cslib.Circuits.Line.eval, sq]
    rw [eval_eq_program_trace]
    exact he1⟩
  have hlip : LipschitzOnWith (Real.toNNReal (2 : ℝ)) F (Icc (0 : ℝ) 1) := by
    have hpow := lipschitzOnWith_pow_real (D := Icc (0 : ℝ) 1) (L₁ := 1) (M₁ := 1)
      LipschitzWith.id.lipschitzOnWith (fun x hx ↦ by dsimp; rw [abs_of_nonneg hx.1]; exact hx.2)
      (k := 2) (by decide)
    have hconst : ((2 : ℕ) : ℝ≥0) * (1 : ℝ≥0) ^ (2 - 1) * 1 = Real.toNNReal (2 : ℝ) := by
      ext; norm_num
    simpa [F, hconst] using hpow
  refine ⟨B_q, C, F, hCF, hlip, ?_⟩
  simpa using ((cdfpa_whiteBox_main 1).2 (n := 2) (by omega) B_q C F (L_q := 2) (ε_q := 1 / 4)
    (by norm_num) (by norm_num) hCF hlip).2

end Papers.arxiv_2603_24317
