module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yanyi Liu and Rafael Pass, "One-Way Functions
   and Boundary Hardness of Randomized Time-Bounded Kolmogorov Complexity", lipics-itcs-2026-97,
   DOI: https://doi.org/10.4230/LIPIcs.ITCS.2026.97. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2026_97.Defs
import CslibFrontier.Computability.Complexity.Classes.BPP.Derandomization
import CslibFrontier.Computability.Complexity.HardnessEncoding.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Probabilistic.CoinTape
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Probability.PMF.Bool
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Derandomization of `PromiseBPP` and Multi-Bit PPT Decoders under `E ⊄ ioSIZE[2^{ε n}]`

This module provides the two derandomization primitives used in Theorems 4.6 and 5.2:

* `PromiseBPP_subset_PromiseP_of_E_not_subset_ioSIZE`: under `E_not_subset_ioSIZE`, every promise
  problem in `PromiseBPP enc` lies in `PromiseP enc`, directly combining
  `Cslib.Complexity.PromiseBPP_subset_PromiseP_of_isAverageCaseHard` with the Sudan–Trevisan–Vadhan
  hardness encoding in `Cslib.HardnessEncoding`.
* `exists_derandomized_decoder_of_E_not_subset_ioSIZE`: under `E_not_subset_ioSIZE`, any uniform
  strict PPT algorithm `Dec : List Bool → ProbComp (List Bool)` can be derandomized into a
  deterministic polynomial-time algorithm `Dec' : List Bool → List Bool` such that whenever
  `Pr[Dec(y) = x] ≥ 2 / 3`, we have `Dec'(y) = x`. The reduction decides the output length and
  each output bit via two `PromiseBPP` promise problems on `(y, i)` and applies
  `PromiseBPP_subset_PromiseP_of_E_not_subset_ioSIZE`.
-/

public section

namespace Papers.lipics_itcs_2026_97

open Filter Turing.MultiTapeTM Cslib Cslib.Complexity Cslib.Probability Cslib.HardnessEncoding
open scoped ENNReal

/-- Under `E_not_subset_ioSIZE`, every promise problem in `PromiseBPP enc` lies in `PromiseP enc`,
for every encoding `enc : α ↪ List Bool`. -/
theorem PromiseBPP_subset_PromiseP_of_E_not_subset_ioSIZE (hE : E_not_subset_ioSIZE)
    {α : Type} (enc : α ↪ List Bool) : PromiseBPP enc ⊆ PromiseP enc := by
  obtain ⟨L, hL, ε, hε, hard⟩ := hE
  exact PromiseBPP_subset_PromiseP_of_isAverageCaseHard
    (HardnessEncoding.encodedLanguage_mem_E hL (blockFactor ε))
    (c := hardnessDivisor ε) (by unfold hardnessDivisor; positivity)
    (by simpa only [slice_encodedLanguage] using eventually_isAverageCaseHard_encodedSlice hε hard)
    enc

private theorem map_true_add_not_eq_one {α : Type*} (μ : PMF α) (f : α → Bool) :
    ((μ.map f) true).toReal + ((μ.map (fun a => !f a)) true).toReal = 1 := by
  have hnot : (μ.map (fun a => !f a)) true = (μ.map f) false := by
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun a => ?_
    cases f a <;> simp
  rw [hnot, PMF.toReal_false_eq_one_sub]
  ring

private theorem le_map_true_of_point {α : Type*} (μ : PMF α) {x : α} {f : α → Bool}
    (hf : f x = true) : (μ x).toReal ≤ ((μ.map f) true).toReal := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [PMF.map_apply]
  exact le_trans (by simp [hf]) (le_tsum _ x)

/-- **Multi-bit PPT derandomization under `E ⊄ ioSIZE[2^{ε n}]`**: given any uniform strict PPT
algorithm `Dec : List Bool → ProbComp (List Bool)`, there exists a deterministic polynomial-time
algorithm `Dec' : List Bool → List Bool` that outputs `x` on every input `y` satisfying
`Pr[Dec(y) = x] ≥ 2 / 3`. -/
theorem exists_derandomized_decoder_of_E_not_subset_ioSIZE
    (hE : E_not_subset_ioSIZE)
    {Dec : List Bool → ProbComp (List Bool)}
    (hDec : IsPPTOn encBits encBits Dec) :
    ∃ Dec' : List Bool → List Bool,
      ComputableInPolyTime Dec' encBits encBits ∧
      ∀ (y x : List Bool), (2 : ℝ) / 3 ≤ ((ProbComp.eval (Dec y)) x).toReal → Dec' y = x := by
  -- Step 1: Extract a polynomial upper bound `pOut` on output lengths in the support of `Dec y`.
  obtain ⟨c, d, evalDec, hevalDec, hlaw⟩ := IsPPTOn.exists_seeded_evaluator hDec
  obtain ⟨tEval, sEval, ⟨dEval, hdEval⟩, _, hmEval⟩ := hevalDec
  rw [Filter.EventuallyLE, Filter.eventually_atTop] at hdEval
  obtain ⟨N₀, hN₀⟩ := hdEval
  let M₀ : ℕ := (Finset.range N₀).sup tEval
  let pEval : Polynomial ℕ := Polynomial.X ^ dEval + Polynomial.C M₀
  have hpEval : ∀ m, tEval m ≤ pEval.eval m := by
    intro m
    by_cases hm : N₀ ≤ m
    · calc tEval m ≤ m ^ dEval := hN₀ m hm
        _ ≤ m ^ dEval + M₀ := Nat.le_add_right _ _
        _ = pEval.eval m := by simp [pEval]
    · have hmem : m ∈ Finset.range N₀ := Finset.mem_range.mpr (by omega)
      calc tEval m ≤ M₀ := Finset.le_sup (f := tEval) hmem
        _ ≤ m ^ dEval + M₀ := Nat.le_add_left _ _
        _ = pEval.eval m := by simp [pEval]
  let pIn : Polynomial ℕ :=
    Polynomial.C 2 * Polynomial.X + Polynomial.C 1 + Polynomial.C c * (Polynomial.X + 1) ^ d
  let pOut : Polynomial ℕ := pEval.comp pIn
  have hlen_bound : ∀ (y x : List Bool), x ∈ (ProbComp.eval (Dec y)).support →
      x.length ≤ pOut.eval y.length := by
    intro y x hx
    rw [hlaw y, PMF.mem_support_map_iff] at hx
    obtain ⟨r, hr_mem, hr_eq⟩ := hx
    have hr_len : r.length = c * (y.length + 1) ^ d :=
      BitString.length_of_mem_support_uniformList hr_mem
    have hpair_len : (encPair encBits encBits (y, r)).length = pIn.eval y.length := by
      simp [encPair_apply, length_frame, hr_len, pIn]
    have hle1 : (evalDec y r).length ≤ tEval (encPair encBits encBits (y, r)).length := by
      simpa using hmEval.length_le (y, r)
    have hle2 : tEval (pIn.eval y.length) ≤ pEval.eval (pIn.eval y.length) := hpEval _
    rw [← hr_eq]
    calc (evalDec y r).length
        ≤ tEval (encPair encBits encBits (y, r)).length := hle1
      _ = tEval (pIn.eval y.length) := by rw [hpair_len]
      _ ≤ pEval.eval (pIn.eval y.length) := hle2
      _ = pOut.eval y.length := by simp [pOut, Polynomial.eval_comp]
  -- Step 2: Define the `PromiseBPP` length-test problem `PLen` on `(y, i)`.
  let lenPred : (List Bool × ℕ) × List Bool → Bool := fun p => decide (p.1.2 < p.2.length)
  let PLen : PromiseProblem (List Bool × ℕ) :=
    { yes := {p | (2 : ℝ) / 3 ≤
        (((ProbComp.eval (Dec p.1)).map fun x => decide (p.2 < x.length)) true).toReal}
      no := {p | (2 : ℝ) / 3 ≤
        (((ProbComp.eval (Dec p.1)).map fun x => !decide (p.2 < x.length)) true).toReal}
      disjoint := Set.disjoint_left.mpr fun p hy hn => by
        simp only [Set.mem_ofPred_eq] at hy hn
        have hsum := map_true_add_not_eq_one (ProbComp.eval (Dec p.1))
          (fun x => decide (p.2 < x.length))
        linarith }
  have hLenPred : ComputableInPolyTime lenPred
      (encPair (encPair encBits encUnary) encBits) encBool := by
    have h1 : ComputableInPolyTime (fun p : (List Bool × ℕ) × List Bool => p.1.2)
        (encPair (encPair encBits encUnary) encBits) encUnary :=
      (ComputableInPolyTime.snd encBits encUnary).comp
        (ComputableInPolyTime.fst (encPair encBits encUnary) encBits)
    have h2 : ComputableInPolyTime (fun p : (List Bool × ℕ) × List Bool => p.2.length)
        (encPair (encPair encBits encUnary) encBits) encUnary :=
      ComputableInPolyTime.length_bits.comp
        (ComputableInPolyTime.snd (encPair encBits encUnary) encBits)
    exact ComputableInPolyTime.unary_lt' h1 h2
  have hMLen_ppt : IsPPTOn (encPair encBits encUnary) encBool
      (fun p : List Bool × ℕ => (fun x => decide (p.2 < x.length)) <$> Dec p.1) :=
    (hDec.preprocess (ComputableInPolyTime.fst encBits encUnary)).map_with hLenPred
  have hPLen_BPP : PLen ∈ PromiseBPP (encPair encBits encUnary) :=
    mem_PromiseBPP_iff_exists_isPPTOn.mpr ⟨_, hMLen_ppt,
      fun p hp => by
        rw [ProbComp.eval_map]
        exact hp,
      fun p hp => by
        rw [ProbComp.eval_map, ProbComp.eval_map, PMF.map_comp]
        exact hp⟩
  -- Step 3: Define the `PromiseBPP` bit-test problem `PBit` on `(y, i)`.
  let bitPred : (List Bool × ℕ) × List Bool → Bool := fun p => p.2.getD p.1.2 false
  let PBit : PromiseProblem (List Bool × ℕ) :=
    { yes := {p | (2 : ℝ) / 3 ≤
        (((ProbComp.eval (Dec p.1)).map fun x => x.getD p.2 false) true).toReal}
      no := {p | (2 : ℝ) / 3 ≤
        (((ProbComp.eval (Dec p.1)).map fun x => !(x.getD p.2 false)) true).toReal}
      disjoint := Set.disjoint_left.mpr fun p hy hn => by
        simp only [Set.mem_ofPred_eq] at hy hn
        have hsum := map_true_add_not_eq_one (ProbComp.eval (Dec p.1))
          (fun x => x.getD p.2 false)
        linarith }
  have hBitPred : ComputableInPolyTime bitPred
      (encPair (encPair encBits encUnary) encBits) encBool := by
    have hlist : ComputableInPolyTime (fun p : (List Bool × ℕ) × List Bool => p.2)
        (encPair (encPair encBits encUnary) encBits) encBits :=
      ComputableInPolyTime.snd (encPair encBits encUnary) encBits
    have hidx : ComputableInPolyTime (fun p : (List Bool × ℕ) × List Bool => p.1.2)
        (encPair (encPair encBits encUnary) encBits) encUnary :=
      (ComputableInPolyTime.snd encBits encUnary).comp
        (ComputableInPolyTime.fst (encPair encBits encUnary) encBits)
    exact ComputableInPolyTime.bitsGetDWithInput hlist hidx false
  have hMBit_ppt : IsPPTOn (encPair encBits encUnary) encBool
      (fun p : List Bool × ℕ => (fun x => x.getD p.2 false) <$> Dec p.1) :=
    (hDec.preprocess (ComputableInPolyTime.fst encBits encUnary)).map_with hBitPred
  have hPBit_BPP : PBit ∈ PromiseBPP (encPair encBits encUnary) :=
    mem_PromiseBPP_iff_exists_isPPTOn.mpr ⟨_, hMBit_ppt,
      fun p hp => by
        rw [ProbComp.eval_map]
        exact hp,
      fun p hp => by
        rw [ProbComp.eval_map, ProbComp.eval_map, PMF.map_comp]
        exact hp⟩
  -- Step 4: Derandomize both promise problems into deterministic poly-time deciders.
  obtain ⟨fLen, hfLen, hsolLen⟩ := mem_PromiseP_iff.mp
    (PromiseBPP_subset_PromiseP_of_E_not_subset_ioSIZE hE (encPair encBits encUnary) hPLen_BPP)
  obtain ⟨fBit, hfBit, hsolBit⟩ := mem_PromiseP_iff.mp
    (PromiseBPP_subset_PromiseP_of_E_not_subset_ioSIZE hE (encPair encBits encUnary) hPBit_BPP)
  -- Step 5: Assemble deterministic polynomial-time `Dec'`.
  let lenDet : List Bool → ℕ :=
    fun y => ((List.range (pOut.eval y.length + 1)).find? fun i => !fLen (y, i)).getD 0
  let Dec' : List Bool → List Bool :=
    fun y => (List.range (lenDet y)).map fun i => fBit (y, i)
  have hlenDet_poly : ComputableInPolyTime lenDet encBits encUnary := by
    have hbound : ComputableInPolyTime (fun y : List Bool => pOut.eval y.length + 1)
        encBits encUnary := by
      have hy : ComputableInPolyTime (fun y : List Bool => y.length) encBits encUnary :=
        ComputableInPolyTime.length_bits
      have hp : ComputableInPolyTime (fun n => pOut.eval n + 1) encUnary encUnary := by
        fun_prop
      exact hp.comp hy
    have hrange : ComputableInPolyTime
        (fun y : List Bool => List.range (pOut.eval y.length + 1))
        encBits (encList encUnary) :=
      ComputableInPolyTime.range.comp hbound
    have htest : ComputableInPolyTime (fun p : List Bool × ℕ => !fLen p)
        (encPair encBits encUnary) encBool := by
      fun_prop
    have hfind : ComputableInPolyTime
        (fun y : List Bool => (List.range (pOut.eval y.length + 1)).find? fun i => !fLen (y, i))
        encBits (encOption encUnary) :=
      ComputableInPolyTime.findWithInput hrange htest
    exact (ComputableInPolyTime.optionGetD encUnary).comp (hfind.prod (.const 0))
  have hDec'_poly : ComputableInPolyTime Dec' encBits encBits := by
    have hrange : ComputableInPolyTime (fun y : List Bool => List.range (lenDet y))
        encBits (encList encUnary) :=
      ComputableInPolyTime.range.comp hlenDet_poly
    have hmap : ComputableInPolyTime Dec' encBits (encList encBool) :=
      ComputableInPolyTime.mapWithInput hrange hfBit
    exact (bits_encList_polyTime encBool).2.comp hmap
  -- Step 6: Prove correctness whenever `Pr[Dec y = x] ≥ 2 / 3`.
  refine ⟨Dec', hDec'_poly, fun y x hprob => ?_⟩
  have hx_supp : x ∈ (ProbComp.eval (Dec y)).support := by
    rw [PMF.mem_support_iff]
    intro h0
    rw [h0, ENNReal.toReal_zero] at hprob
    linarith
  have hx_len : x.length ≤ pOut.eval y.length := hlen_bound y x hx_supp
  have hfLen_lt : ∀ i < x.length, fLen (y, i) = true := by
    intro i hi
    refine hsolLen.1 (y, i) ?_
    exact hprob.trans (le_map_true_of_point (ProbComp.eval (Dec y)) (by simp [hi]))
  have hfLen_eq : fLen (y, x.length) = false := by
    refine hsolLen.2 (y, x.length) ?_
    exact hprob.trans (le_map_true_of_point (ProbComp.eval (Dec y)) (by simp))
  have hfind_eq : ((List.range (pOut.eval y.length + 1)).find? fun i => !fLen (y, i)) =
      some x.length := by
    rw [List.find?_eq_some_iff_getElem]
    refine ⟨by simp [hfLen_eq], x.length, by simp; omega, by simp, fun j hj => ?_⟩
    simp only [List.getElem_range]
    simp [hfLen_lt j hj]
  have hlenDet_eq : lenDet y = x.length := by
    simp [lenDet, hfind_eq]
  have hfBit_eq : ∀ (i : ℕ) (hi : i < x.length), fBit (y, i) = x[i] := by
    intro i hi
    cases hb : x[i]
    · refine hsolBit.2 (y, i) ?_
      refine hprob.trans (le_map_true_of_point (ProbComp.eval (Dec y)) ?_)
      simp [List.getD_eq_getElem?_getD, hi, hb]
    · refine hsolBit.1 (y, i) ?_
      refine hprob.trans (le_map_true_of_point (ProbComp.eval (Dec y)) ?_)
      simp [List.getD_eq_getElem?_getD, hi, hb]
  refine List.ext_getElem ?_ ?_
  · simp [Dec', hlenDet_eq]
  · intro i h1 h2
    simp only [Dec', hlenDet_eq, List.getElem_map, List.getElem_range]
    exact hfBit_eq i h2

end Papers.lipics_itcs_2026_97
