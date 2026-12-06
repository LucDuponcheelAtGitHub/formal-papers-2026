module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Ben Daniel, "Constant-Probability
   Witness Isolation Implies $\mathrm{NP}\subseteq\mathrm{P/poly}$", arXiv:2609.29302,
   https://arxiv.org/abs/2609.29302. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_29302.TagRestrictions

import CslibFrontier.Computability.Circuit.Boolean.EncodingSize
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Encoding.Combinators
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Foundations.Data.Nat.Bits
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounded-Coin Sharpness, Disjoint-Region Laws, and the Regional Floor (`§4`)

This module completes Section 4 of Sebastian Ben Daniel,
*"Constant-Probability Witness Isolation Implies $\mathrm{NP}\subseteq\mathrm{P/poly}$"*
(`arXiv:2609.29302`), together with joint non-vacuity witnesses:

1. **Corollary 4.2 (`cor:tagsharpness` — Bounded-coin sharpness & disjoint-region law)**:
   - Exact 3-fair-coin `PruningTransformation` attaining `1 / 2` on every one-NO and all-YES gadget
     of `pointsAndLinesF2Sq` (`cor_tagsharpness_iii_exact`).
   - Bounded-fair-coin `PruningTransformation`s approaching the non-dyadic thresholds in (i) and
     (ii) to within any inverse-polynomial `δ(L) > 0` (`cor_tagsharpness_bounded_coins_i`,
     `cor_tagsharpness_bounded_coins_ii`).
   - Disjoint-region sharpness law (`disjoint_region_sharpness_law`, `§4`, p. 11).
2. **Lemma 4.3 (`lem:regionalfloor` — A floor for regional counting)**: For every `F : RegionFamily`
   with `F.sMax < F.d`, `c(ℱ) ≥ 1 / (4 (s_max + 1))` and `ρ(ℱ) ≥ 1 / (4 (s_max + 2))`.
3. **Joint Non-Vacuity Witness (`nonvacuity_pruning_and_tagged_gadget`)**: Concrete multi-variable
   circuits and pools jointly inhabiting `RegionFamily`, `IsOneNoPool`, `taggedGadget`, and
   `PruningTransformation`.
-/

public section

namespace Papers.arxiv_2609_29302

open Cslib Cslib.Circuits Turing.MultiTapeTM ComputableInPolyTime PaperLib
open scoped BigOperators

/-! ### 1. Exact 3-Coin and Bounded-Coin Sharpness (`Corollary 4.2`, `cor:tagsharpness`) -/

/-- **Corollary 4.2(iii) (`cor:tagsharpness`, exact 3-fair-coin sampler & `PruningTransformation`
on `𝔽_2^2`)**: One branch coin (`ρ 0`) and two tag-selection coins (`ρ 1, ρ 2`) implement the
`(1/2) * Unif(1-subsets) + (1/2) * Unif(3-subsets)` law **exactly**, attaining isolation
probability `1 / 2` on every canonical one-NO and all-YES gadget of `pointsAndLinesF2Sq`. -/
@[expose]
def f2SqThreeCoinSampler : TagTruthTableSampler where
  d _ := 2
  seedLen _ := 3
  sampler _ :=
    Circuit.pi fun idx : Fin 4 =>
      let bits := natToFixedBits 2 idx.val
      let b0 := bits.getD 0 false
      let b1 := bits.getD 1 false
      let match0 := if b0 then wireCircuit1 (1 : Fin 3) else notCircuit1 (wireCircuit1 (1 : Fin 3))
      let match1 := if b1 then wireCircuit1 (2 : Fin 3) else notCircuit1 (wireCircuit1 (2 : Fin 3))
      let isSel := andCircuit1 match0 match1
      xorOpCircuit.comp ((wireCircuit1 (0 : Fin 3)).append isSel)
  poly_two_pow_d := .const 4
  poly_seedLen := .const 3
  poly_size := by
    refine PolynomiallyBounded.mono_of_le (g := fun _ => 64) (.const 64) fun L => ?_
    rw [size_circuit_pi]
    calc ∑ idx : Fin 4, _ ≤ ∑ _idx : Fin 4, 16 := by
          refine Finset.sum_le_sum fun idx _ => ?_
          simp only [Circuit.size_comp, Circuit.size_append, size_wireCircuit1, size_andCircuit1]
          have hxor : xorOpCircuit.size ≤ 5 := size_xorOpCircuit.le
          have hm0 : (if (natToFixedBits 2 idx.val).getD 0 false then wireCircuit1 (1 : Fin 3)
              else notCircuit1 (wireCircuit1 (1 : Fin 3))).size ≤ 1 := by split_ifs <;> simp
          have hm1 : (if (natToFixedBits 2 idx.val).getD 1 false then wireCircuit1 (2 : Fin 3)
              else notCircuit1 (wireCircuit1 (2 : Fin 3))).size ≤ 1 := by split_ifs <;> simp
          omega
      _ = 64 := by simp

/-- **Corollary 4.2(iii) (`cor:tagsharpness`, exact bounded-fair-coin theorem)**: There exists a
`3`-coin `PruningTransformation` attaining isolation probability **exactly `1 / 2`** on every
padded canonical one-NO gadget and every padded canonical all-YES gadget of
`pointsAndLinesF2Sq`. -/
theorem cor_tagsharpness_iii_exact :
    ∃ I : PruningTransformation,
      (∀ L, I.seedLen L = 3) ∧
      (∀ (ℓ L : ℕ) (members : Fin pointsAndLinesF2Sq.m → CircuitDesc)
         (j : Fin pointsAndLinesF2Sq.m),
         members j ∈ NoAt ℓ → (∀ i, i ≠ j → members i ∈ YesAt ℓ) →
         (taggedGadgetOfTuple pointsAndLinesF2Sq ℓ members).descLength ≤ L →
        I.isolationProb ((taggedGadgetOfTuple pointsAndLinesF2Sq ℓ members).padTo L) = 1 / 2) ∧
      (∀ (ℓ L : ℕ) (members : Fin pointsAndLinesF2Sq.m → CircuitDesc),
         (∀ i, members i ∈ YesAt ℓ) →
         (taggedGadgetOfTuple pointsAndLinesF2Sq ℓ members).descLength ≤ L →
        I.isolationProb ((taggedGadgetOfTuple pointsAndLinesF2Sq ℓ members).padTo L) = 1 / 2) := by
  classical
  obtain ⟨I, hseed, hone_no, hall_yes⟩ := prop_tagrestrictions f2SqThreeCoinSampler
  let selF2 (ρ : BitString 3) : Fin 2 → ZMod 2 :=
    BinaryAffine.bitVecAddEquivF2 2 (fun u : Fin 2 => ρ ⟨u.val + 1, by omega⟩)
  have hsamp_eq : ∀ (L : ℕ) (ρ : BitString 3),
      f2SqThreeCoinSampler.sampledTagSet L ρ =
        if ρ 0 then Finset.univ.erase (selF2 ρ) else {selF2 ρ} := by
    intro L ρ
    ext tF2
    refine (TagTruthTableSampler.mem_sampledTagSet
      (S := f2SqThreeCoinSampler) (L := L) (ρ := ρ) (tF2 := tF2)).trans ?_
    dsimp only [f2SqThreeCoinSampler]
    let v : Fin 2 → ZMod 2 := tF2
    change ((Circuit.pi _).eval Boolean.interpretation ρ
      (tagBitIndex ((BinaryAffine.bitVecAddEquivF2 2).symm v)) = true) ↔
      v ∈ if ρ 0 then Finset.univ.erase (selF2 ρ) else {selF2 ρ}
    rw [congrFun (Circuit.eval_pi _ ρ) _]
    simp only [Circuit.eval_comp, Circuit.eval_append]
    have hxor_eval : ∀ (u w : Fin 1 → Bool),
        xorOpCircuit.eval Boolean.interpretation (Fin.append u w) 0 = (u 0 ^^ w 0) :=
      fun u w => congrFun (eval_xorOpCircuit u w) 0
    rw [hxor_eval]
    simp only [eval_wireCircuit1, eval_andCircuit1]
    set t := (BinaryAffine.bitVecAddEquivF2 2).symm v
    have hbits_t : natToFixedBits 2 (tagBitIndex t).val = [t 0, t 1] := by
      have h := natToFixedBits_ofBits (List.ofFn t)
      simp only [List.length_ofFn] at h
      rw [show List.ofFn t = [t 0, t 1] by
        rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]; rfl] at h
      simpa using h
    rw [hbits_t]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    let m0 := if t 0 then wireCircuit1 (1 : Fin 3) else notCircuit1 (wireCircuit1 (1 : Fin 3))
    have hmatch0 : m0.eval Boolean.interpretation ρ 0 = (ρ 1 == t 0) := by
      dsimp only [m0]; cases t 0 <;> simp
    let m1 := if t 1 then wireCircuit1 (2 : Fin 3) else notCircuit1 (wireCircuit1 (2 : Fin 3))
    have hmatch1 : m1.eval Boolean.interpretation ρ 0 = (ρ 2 == t 1) := by
      dsimp only [m1]; cases t 1 <;> simp
    change (ρ 0 ^^ (m0.eval Boolean.interpretation ρ 0 &&
      m1.eval Boolean.interpretation ρ 0)) = true ↔ _
    rw [hmatch0, hmatch1]
    have heq_sel : ((ρ 1 == t 0) && (ρ 2 == t 1)) = decide (v = selF2 ρ) := by
      have ht_iff : v = selF2 ρ ↔ t = fun u : Fin 2 => ρ ⟨u.val + 1, by omega⟩ := by
        dsimp only [t, selF2]
        exact ⟨fun h => by rw [h, (BinaryAffine.bitVecAddEquivF2 _).symm_apply_apply],
          fun h => by simpa using congrArg (BinaryAffine.bitVecAddEquivF2 2) h⟩
      rw [Bool.eq_iff_iff, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, decide_eq_true_eq, ht_iff]
      exact ⟨fun ⟨h1, h2⟩ => funext fun u => by fin_cases u; exacts [h1.symm, h2.symm],
        fun hfn => ⟨(congrFun hfn 0).symm, (congrFun hfn 1).symm⟩⟩
    rw [heq_sel]
    by_cases hb0 : ρ 0 = true
    · simp only [hb0, ↓reduceIte, Finset.mem_erase, Finset.mem_univ, and_true]
      by_cases hts : v = selF2 ρ <;> simp [hts]
    · have hf0 : ρ 0 = false := Bool.eq_false_iff.mpr hb0
      simp only [hf0, Bool.false_eq_true, ↓reduceIte, Finset.mem_singleton]
      by_cases hts : v = selF2 ρ <;> simp [hts]
  let seedEquiv : BitString 3 ≃ Bool × (Fin 2 → ZMod 2) :=
    { toFun := fun ρ => (ρ 0, selF2 ρ)
      invFun := fun p i =>
        if i.val = 0 then p.1
        else if i.val = 1 then (BinaryAffine.bitVecAddEquivF2 2).symm p.2 0
        else (BinaryAffine.bitVecAddEquivF2 2).symm p.2 1
      left_inv := fun ρ => by
        funext i
        dsimp only [selF2]
        rw [(BinaryAffine.bitVecAddEquivF2 _).symm_apply_apply]
        fin_cases i <;> rfl
      right_inv := fun ⟨b, v⟩ => by
        refine Prod.ext rfl ?_
        have hv : (fun u : Fin 2 =>
            if u.val + 1 = 0 then b
            else if u.val + 1 = 1 then (BinaryAffine.bitVecAddEquivF2 2).symm v 0
            else (BinaryAffine.bitVecAddEquivF2 2).symm v 1) =
            (BinaryAffine.bitVecAddEquivF2 2).symm v := by
          funext u; fin_cases u <;> rfl
        change BinaryAffine.bitVecAddEquivF2 2 _ = v
        rw [hv, (BinaryAffine.bitVecAddEquivF2 _).apply_symm_apply] }
  refine ⟨I, hseed, ?_, ?_⟩
  · intro ℓ L members j hno hyes hpad
    let K : Finset (Fin 2 → ZMod 2) := pointsAndLinesF2Sq.regionFinset j
    have hfilt_eq :
        ((Finset.univ : Finset (BitString (f2SqThreeCoinSampler.seedLen L))).filter fun ρ =>
          ((f2SqThreeCoinSampler.sampledTagSet L ρ).map
            (castTagEmb (rfl : f2SqThreeCoinSampler.d L = pointsAndLinesF2Sq.d)) ∩
            pointsAndLinesF2Sq.regionFinset j).card = 1) =
        ((Finset.univ : Finset (BitString 3)).filter fun ρ : BitString 3 =>
          ((if ρ 0 then Finset.univ.erase (selF2 ρ) else {selF2 ρ}) ∩ K).card = 1) := by
      refine Finset.filter_congr fun (ρ : BitString 3) _ => ?_
      have h1 : (f2SqThreeCoinSampler.sampledTagSet L ρ).map
          (castTagEmb (rfl : f2SqThreeCoinSampler.d L = pointsAndLinesF2Sq.d)) =
          (if ρ 0 then Finset.univ.erase (selF2 ρ) else {selF2 ρ} : Finset (Fin 2 → ZMod 2)) :=
        (map_castTagEmb_rfl (f2SqThreeCoinSampler.sampledTagSet L ρ)).trans (hsamp_eq L ρ)
      exact iff_of_eq (congrArg (fun S : Finset (Fin 2 → ZMod 2) => (S ∩ K).card = 1) h1)
    refine (hone_no pointsAndLinesF2Sq ℓ L rfl members j hno hyes hpad).trans
      ((congrArg (fun S : Finset (BitString 3) => (S.card : ℝ) / (2 : ℝ) ^ 3) hfilt_eq).trans ?_)
    have hcard4 : ((Finset.univ : Finset (BitString 3)).filter fun ρ : BitString 3 =>
        ((if ρ 0 then Finset.univ.erase (selF2 ρ) else {selF2 ρ}) ∩ K).card = 1).card = 4 := by
      have hdims := prop_pointsandlines_params.2.1 j
      have hbij_p : ((Finset.univ : Finset (BitString 3)).filter fun ρ : BitString 3 =>
          ((if ρ 0 then Finset.univ.erase (selF2 ρ) else {selF2 ρ}) ∩ K).card = 1).card =
          ((Finset.univ : Finset (Bool × (Fin 2 → ZMod 2))).filter fun p =>
            ((if p.1 then Finset.univ.erase p.2 else {p.2}) ∩ K).card = 1).card := by
        refine Finset.card_bij (fun ρ _ => seedEquiv ρ) ?_ ?_ ?_
        · intro ρ hρ
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hρ).2⟩
        · intro ρ₁ _ ρ₂ _ h
          exact seedEquiv.injective h
        · intro p hp
          refine ⟨seedEquiv.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            seedEquiv.apply_symm_apply p⟩
          have h1 : (seedEquiv.symm p) 0 = p.1 := rfl
          have h2 : selF2 (seedEquiv.symm p) = p.2 :=
            congrArg Prod.snd (seedEquiv.apply_symm_apply p)
          rw [h1, h2]
          exact (Finset.mem_filter.mp hp).2
      rw [hbij_p]
      have hsplit_b : ((Finset.univ : Finset (Bool × (Fin 2 → ZMod 2))).filter fun p =>
          ((if p.1 then Finset.univ.erase p.2 else {p.2}) ∩ K).card = 1).card =
          ((Finset.univ : Finset (Fin 2 → ZMod 2)).filter fun v => ({v} ∩ K).card = 1).card +
          ((Finset.univ : Finset (Fin 2 → ZMod 2)).filter
            fun v => (Finset.univ.erase v ∩ K).card = 1).card := by
        simp only [Finset.card_filter]
        rw [← Finset.univ_product_univ, Finset.sum_product, Fintype.sum_bool]
        simp only [↓reduceIte, Bool.false_eq_true]
        exact add_comm _ _
      rw [hsplit_b]
      have hterm1 : ((Finset.univ : Finset (Fin 2 → ZMod 2)).filter
          fun v => ({v} ∩ K).card = 1).card = K.card := by
        have heq : ((Finset.univ : Finset (Fin 2 → ZMod 2)).filter
            fun v => ({v} ∩ K).card = 1) = K := by
          ext v; by_cases hv : v ∈ K <;> simp [hv]
        rw [heq]
      have herase_int : ∀ v : Fin 2 → ZMod 2, Finset.univ.erase v ∩ K = K.erase v := by
        intro v; ext x; simp
      simp_rw [herase_int]
      rw [hterm1]
      rcases hdims with hd0 | hd1
      · have hK1 : K.card = 1 :=
          (pointsAndLinesF2Sq.card_regionFinset j).trans (by rw [hd0]; rfl)
        rw [hK1]
        obtain ⟨p, hp⟩ := Finset.card_eq_one.mp hK1
        have heq : ((Finset.univ : Finset (Fin 2 → ZMod 2)).filter
            fun v => (K.erase v).card = 1) = Finset.univ.erase p := by
          ext v; rw [hp]; by_cases hvp : v = p <;> simp [hvp]
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_univ,
          Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
        rfl
      · have hK2 : K.card = 2 :=
          (pointsAndLinesF2Sq.card_regionFinset j).trans (by rw [hd1]; rfl)
        rw [hK2]
        have heq : ((Finset.univ : Finset (Fin 2 → ZMod 2)).filter
            fun v => (K.erase v).card = 1) = K := by
          ext v
          by_cases hv : v ∈ K
          · simp [Finset.card_erase_of_mem hv, hK2, hv]
          · simp [hK2, hv]
        rw [heq, hK2]
    exact (congrArg (fun c : ℕ => (c : ℝ) / (2 : ℝ) ^ 3) hcard4).trans (by norm_num)
  · intro ℓ L members hyes hpad
    have hfilt_eq :
        ((Finset.univ : Finset (BitString (f2SqThreeCoinSampler.seedLen L))).filter fun ρ =>
          (f2SqThreeCoinSampler.sampledTagSet L ρ).card = 1) =
        ((Finset.univ : Finset (BitString 3)).filter fun ρ : BitString 3 =>
          (if ρ 0 then Finset.univ.erase (selF2 ρ) else {selF2 ρ}).card = 1) :=
      Finset.filter_congr fun (ρ : BitString 3) _ =>
        iff_of_eq (congrArg (fun S : Finset (Fin 2 → ZMod 2) => S.card = 1) (hsamp_eq L ρ))
    refine (hall_yes pointsAndLinesF2Sq ℓ L rfl members hyes hpad).trans
      ((congrArg (fun S : Finset (BitString 3) => (S.card : ℝ) / (2 : ℝ) ^ 3) hfilt_eq).trans ?_)
    have hcard_branch : ∀ ρ : BitString 3,
        ((if ρ 0 then Finset.univ.erase (selF2 ρ) else {selF2 ρ}).card = 1) ↔ ρ 0 = false := by
      intro ρ
      by_cases hb : ρ 0 = true
      · simp only [hb, ↓reduceIte]
        have hc3 : (Finset.univ.erase (selF2 ρ)).card = 3 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fun,
            ZMod.card 2, Fintype.card_fin]
          rfl
        simp [hc3]
      · have hf : ρ 0 = false := Bool.eq_false_iff.mpr hb
        simp [hf]
    simp_rw [hcard_branch]
    have hcard4 : ((Finset.univ : Finset (BitString 3)).filter fun ρ => ρ 0 = false).card = 4 := by
      refine Finset.card_bij (fun ρ _ => selF2 ρ)
        (fun _ _ => Finset.mem_univ _)
        (fun ρ₁ h₁ ρ₂ h₂ heq => by
          have hb₁ := (Finset.mem_filter.mp h₁).2
          have hb₂ := (Finset.mem_filter.mp h₂).2
          exact seedEquiv.injective (Prod.ext (hb₁.trans hb₂.symm) heq))
        (fun v _ => ⟨seedEquiv.symm (false, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          congrArg Prod.fst (seedEquiv.apply_symm_apply (false, v))⟩,
          congrArg Prod.snd (seedEquiv.apply_symm_apply (false, v))⟩)
      |>.trans (by simp [ZMod.card 2])
    rw [hcard4]
    norm_num

private theorem list_sum_take_le : ∀ (l : List ℕ) (n : ℕ), (l.take n).sum ≤ l.sum
  | [], _ => by simp
  | _, 0 => by simp
  | a :: as, n + 1 => by simp [Nat.add_le_add_left (list_sum_take_le as n) a]

/-- **General bounded-fair-coin approximation for fixed-`d` ideal subset laws (`Corollary 4.2`
finite-coin model)**: For any fixed `d ≥ 1`, any ideal distribution `μ` on
`Finset (Fin d → ZMod 2)`, and any positive inverse-polynomially bounded-below accuracy `δ(L) > 0`,
there exists a bounded-fair-coin `PruningTransformation` `I` attaining isolation probability at
least `idealRegionSuccess F μ j - δ(L)` on every one-NO gadget and `idealAllYesSuccess μ - δ(L)` on
every all-YES gadget of any region family `F` with `F.d = d`. -/
theorem exists_bounded_coin_pruning_of_ideal_law {d : ℕ} (hd : 1 ≤ d)
    (μ : Finset (Fin d → ZMod 2) → ℝ)
    (hμ0 : ∀ T, 0 ≤ μ T) (hμ1 : (∑ T : Finset (Fin d → ZMod 2), μ T) = 1)
    {δ : ℕ → ℝ} (hδ_pos : ∀ L, 0 < δ L) (hδ_inv : IsEventuallyInvPolyBoundedBelow δ) :
    ∃ I : PruningTransformation,
      (∀ (F : RegionFamily) (ℓ L : ℕ) (hFd : F.d = d)
         (members : Fin F.m → CircuitDesc) (j : Fin F.m),
         members j ∈ NoAt ℓ → (∀ i, i ≠ j → members i ∈ YesAt ℓ) →
         (taggedGadgetOfTuple F ℓ members).descLength ≤ L →
        idealRegionSuccess F (fun T => μ (T.map (castTagEmb hFd))) j - δ L ≤
          I.isolationProb ((taggedGadgetOfTuple F ℓ members).padTo L)) ∧
      (∀ (F : RegionFamily) (ℓ L : ℕ), F.d = d →
         ∀ (members : Fin F.m → CircuitDesc), (∀ i, members i ∈ YesAt ℓ) →
         (taggedGadgetOfTuple F ℓ members).descLength ≤ L →
        idealAllYesSuccess μ - δ L ≤
          I.isolationProb ((taggedGadgetOfTuple F ℓ members).padTo L)) := by
  classical
  let allSets : List (Finset (Fin d → ZMod 2)) :=
    (Finset.univ : Finset (Finset (Fin d → ZMod 2))).toList
  set K := allSets.length
  have hK_eq : K = 2 ^ (2 ^ d) := by
    dsimp only [K, allSets]
    rw [Finset.length_toList, Finset.card_univ, Fintype.card_finset, Fintype.card_fun,
      ZMod.card 2, Fintype.card_fin]
  have _hK_pos : 1 ≤ K := by rw [hK_eq]; exact Nat.one_le_pow _ 2 (by decide)
  let seedLen (L : ℕ) : ℕ := Nat.log 2 (Nat.ceil ((K : ℝ) / δ L)) + 1
  obtain ⟨q_δ, L₀_δ, hδ_ge⟩ := hδ_inv
  have hseed_poly : PolynomiallyBounded seedLen := by
    let initMax : ℕ := (Finset.range L₀_δ).sup seedLen
    refine PolynomiallyBounded.mono_of_le
      (g := fun L => initMax + K * (L + 1) ^ q_δ + 4)
      (by fun_prop) fun L => ?_
    by_cases hlt : L < L₀_δ
    · exact (Finset.le_sup (f := seedLen) (Finset.mem_range.mpr hlt)).trans
        ((Nat.le_add_right initMax _).trans (Nat.le_add_right _ 4))
    · have hge := hδ_ge L (Nat.le_of_not_lt hlt)
      have hdiv : (K : ℝ) / δ L ≤ ((K * (L + 1) ^ q_δ : ℕ) : ℝ) := by
        rw [div_le_iff₀ (hδ_pos L)]
        have hm := mul_le_mul_of_nonneg_left hge
          (by positivity : (0 : ℝ) ≤ ((K * (L + 1) ^ q_δ : ℕ) : ℝ))
        refine le_trans ?_ hm
        push_cast
        field_simp
        exact le_rfl
      have hceil : Nat.ceil ((K : ℝ) / δ L) ≤ K * (L + 1) ^ q_δ := Nat.ceil_le.mpr hdiv
      have hlog : Nat.log 2 (Nat.ceil ((K : ℝ) / δ L)) ≤ K * (L + 1) ^ q_δ :=
        (Nat.log_mono_right hceil).trans (by
          rcases Nat.eq_zero_or_pos (K * (L + 1) ^ q_δ) with h0 | hp
          · simp [h0]
          · exact (Nat.log_lt_self 2 (by omega)).le)
      dsimp only [seedLen]
      omega
  let bucketCount (L k : ℕ) : ℕ :=
    if hk : k < K then Nat.floor (((2 : ℝ) ^ seedLen L) * μ (allSets[k]'hk)) else 0
  let cumCount (L i : ℕ) : ℕ := ((List.range i).map (bucketCount L)).sum
  have hcum_le : ∀ L : ℕ, cumCount L K ≤ 2 ^ seedLen L := by
    intro L
    have hsum_real : ((cumCount L K : ℕ) : ℝ) ≤ (2 : ℝ) ^ seedLen L := by
      dsimp only [cumCount]
      rw [← List.sum_toFinset _ List.nodup_range]
      have hto : (List.range K).toFinset = Finset.range K := by ext; simp
      rw [hto, Nat.cast_sum]
      calc ∑ k ∈ Finset.range K, ((bucketCount L k : ℕ) : ℝ)
          ≤ ∑ k ∈ Finset.range K, ((2 : ℝ) ^ seedLen L) *
              (if hk : k < K then μ (allSets[k]'hk) else 0) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hlt : k < K := Finset.mem_range.mp hk
            dsimp only [bucketCount]
            rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hlt)]
            exact Nat.floor_le (mul_nonneg (by positivity) (hμ0 _))
        _ = ((2 : ℝ) ^ seedLen L) *
              ∑ k ∈ Finset.range K, (if hk : k < K then μ (allSets[k]'hk) else 0) :=
            (Finset.mul_sum _ _ _).symm
        _ = ((2 : ℝ) ^ seedLen L) * 1 := by
            congr 1
            rw [← hμ1]
            refine Finset.sum_bij (fun k hk => allSets[k]'(Finset.mem_range.mp hk))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ heq =>
                (List.Nodup.getElem_inj_iff (Finset.nodup_toList _)).mp heq)
              (fun T _ => by
                obtain ⟨k, hk, hget⟩ := List.getElem_of_mem (Finset.mem_toList.mpr
                  (Finset.mem_univ T))
                exact ⟨k, Finset.mem_range.mpr hk, hget⟩)
              (fun k hk => dite_eq_left_of_eq_true (eq_true (Finset.mem_range.mp hk)))
        _ = (2 : ℝ) ^ seedLen L := mul_one _
    exact_mod_cast hsum_real
  let BucketEntry := (ℕ × ℕ) × List Bool
  let encBucketList : List BucketEntry ↪ List Bool :=
    encList (encPair (encPair encNat encNat) encBits)
  let bucketListDec : Decoder encBucketList :=
    .list (.pair (.pair .nat .nat) .bits)
  let ttOfSet (T : Finset (Fin d → ZMod 2)) : List Bool :=
    (List.finRange (2 ^ d)).map fun idx =>
      decide (BinaryAffine.bitVecAddEquivF2 d (BitString.ofList d (natToFixedBits d idx.val)) ∈ T)
  let sampAdv (L : ℕ) : List Bool :=
    encBucketList ((List.range K).map fun k =>
      ((cumCount L k, cumCount L (k + 1)),
        if hk : k < K then ttOfSet (allSets[k]'hk) else List.replicate (2 ^ d) false))
  have hsampAdv_poly : PolynomiallyBounded fun L => (sampAdv L).length := by
    refine PolynomiallyBounded.mono_of_le
      (g := fun L => K * (2 * (8 * (seedLen L + 2) + 2 * (2 ^ d) + 16) + 1))
      (by fun_prop) fun L => ?_
    dsimp only [sampAdv, encBucketList]
    refine (length_encList_le _ _ (b := 8 * (seedLen L + 2) + 2 * (2 ^ d) + 16) ?_).trans
      (by simp)
    intro entry hentry
    obtain ⟨k, hk_mem, rfl⟩ := List.mem_map.mp hentry
    have hk_lt : k < K := List.mem_range.mp hk_mem
    have hc1_le : cumCount L k ≤ 2 ^ seedLen L := by
      have hsub : cumCount L k ≤ cumCount L K := by
        dsimp only [cumCount]
        have htake : List.range k = (List.range K).take k := by
          rw [List.take_range]; simp [hk_lt.le]
        rw [htake, List.map_take]
        exact list_sum_take_le _ _
      exact hsub.trans (hcum_le L)
    have hc2_le : cumCount L (k + 1) ≤ 2 ^ seedLen L := by
      have hsub : cumCount L (k + 1) ≤ cumCount L K := by
        dsimp only [cumCount]
        have htake : List.range (k + 1) = (List.range K).take (k + 1) := by
          rw [List.take_range]; simp [hk_lt]
        rw [htake, List.map_take]
        exact list_sum_take_le _ _
      exact hsub.trans (hcum_le L)
    have hnat1 : (encNat (cumCount L k)).length ≤ seedLen L + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le.mpr (hc1_le.trans_lt
        (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self (seedLen L))))
    have hnat2 : (encNat (cumCount L (k + 1))).length ≤ seedLen L + 1 := by
      rw [encNat_apply, Nat.size_eq_bits_len]
      exact Nat.size_le.mpr (hc2_le.trans_lt
        (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self (seedLen L))))
    rw [length_encPair]
    dsimp only
    rw [length_encPair, encBits_apply]
    dsimp only
    rw [dite_eq_left_of_eq_true (eq_true hk_lt)]
    simp only [ttOfSet, List.length_map, List.length_finRange]; omega
  let evalSamplerRaw (advWord rhoWord : List Bool) : List Bool :=
    let buckets := bucketListDec.decode advWord
    let rVal := ofBits rhoWord
    let hit := buckets.filter fun b => decide (b.1.1 ≤ rVal ∧ rVal < b.1.2)
    match hit with
    | [] => List.replicate (2 ^ d) false
    | b :: _ => b.2
  have hevalSamp_poly : ComputableInPolyTime
      (fun p : List Bool × List Bool => evalSamplerRaw p.1 p.2)
      (encPair encBits encBits) encBits := by
    have hbuckets := bucketListDec.computableInPolyTime.comp (fst encBits encBits)
    have hrVal := bitsToNat.comp (snd encBits encBits)
    have hhit : ComputableInPolyTime
        (fun p : List Bool × List Bool =>
          let rV := ofBits p.2
          (bucketListDec.decode p.1).filter fun b => decide (b.1.1 ≤ rV ∧ rV < b.1.2))
        (encPair encBits encBits) encBucketList := by
      refine filterWithInput hbuckets ?_
      let hq := id' (encIn := encPair (encPair encBits encBits)
        (encPair (encPair encNat encNat) encBits))
      have hb_lo := hq.snd'.fst'.fst'
      have hb_hi := hq.snd'.fst'.snd'
      have hr_in := hrVal.comp hq.fst'
      have hge_lo : ComputableInPolyTime
          (fun q : (List Bool × List Bool) × BucketEntry => decide (q.2.1.1 ≤ ofBits q.1.2))
          (encPair (encPair encBits encBits)
            (encPair (encPair encNat encNat) encBits)) encBool :=
        binary_le' hb_lo hr_in
      have hlt_hi := binary_lt' hr_in hb_hi
      exact (bool_and' hge_lo hlt_hi).of_enc_eq fun _ => by simp
    let encBE : BucketEntry ↪ List Bool := encPair (encPair encNat encNat) encBits
    have hget0 := ((headD (encA := encBE) (encL := encList encBE)
      ((0, 0), List.replicate (2 ^ d) false)).comp hhit).snd'
    refine hget0.of_enc_eq fun p => ?_
    dsimp only [evalSamplerRaw, Function.comp_apply]
    set fl := (bucketListDec.decode p.1).filter
      fun b => decide (b.1.1 ≤ ofBits p.2 ∧ ofBits p.2 < b.1.2)
    rcases fl with _ | ⟨b, bs⟩ <;> rfl
  let sampBitFn : (List Bool × ℕ) × List Bool → Bool := fun q =>
    (evalSamplerRaw q.1.1 q.2).getD q.1.2 false
  have hsampBit_poly : ComputableInPolyTime sampBitFn
      (encPair (encPair encBits encUnary) encBits) encBool := by
    let hq := id' (encIn := encPair (encPair encBits encUnary) encBits)
    exact bitsGetDWithInput (hevalSamp_poly.comp (hq.fst'.fst'.prod hq.snd'))
      hq.fst'.snd' false
  obtain ⟨C_raw, hCraw_size, hCraw_eval⟩ := exists_multiOutput_circuit_of_polyTime_advice
    (seedLen := seedLen) (outLen := fun _ => 2 ^ d) hseed_poly (.const (2 ^ d))
    sampAdv hsampAdv_poly hsampBit_poly
  have hofBits_trail_false : ∀ (l : List Bool) (n : ℕ),
      ofBits (l ++ List.replicate n false) = ofBits l := by
    intro l n
    change (l ++ List.replicate n false).foldr Nat.bit 0 = l.foldr Nat.bit 0
    rw [List.foldr_append]
    have hrep0 : (List.replicate n false).foldr Nat.bit 0 = 0 := by
      induction n with
      | zero => rfl
      | succ n ih => simp [List.replicate_succ, ih, Nat.bit_val]
    rw [hrep0]
  let samplerClean (L : ℕ) : Circuit Boolean.signature (seedLen L) (2 ^ d) :=
    (C_raw L).comp (Boolean.substituteCircuit
      (Boolean.appendInputs (fun _ : Fin L => false) ∘
        Fin.cast (Nat.add_comm L (seedLen L))))
  have hsamplerClean_size : PolynomiallyBounded fun L => (samplerClean L).size :=
    PolynomiallyBounded.mono_of_le (g := fun L => (C_raw L).size + 2) (by fun_prop) fun L => by
      dsimp only [samplerClean]
      rw [Circuit.size_comp, Boolean.size_substituteCircuit]
      omega
  let S_clean : TagTruthTableSampler :=
    { d := fun _ => d
      seedLen := seedLen
      sampler := samplerClean
      poly_two_pow_d := .const (2 ^ d)
      poly_seedLen := hseed_poly
      poly_size := hsamplerClean_size }
  have hsamp_bucket : ∀ (L : ℕ) (ρ : BitString (seedLen L)) (k : ℕ) (hk : k < K),
      cumCount L k ≤ ofBits (List.ofFn ρ) →
      ofBits (List.ofFn ρ) < cumCount L (k + 1) →
      S_clean.sampledTagSet L ρ = allSets[k]'hk := by
    intro L ρ k hk hlo hhi
    have heval_idx : ∀ idx : Fin (2 ^ d),
        (samplerClean L).eval Boolean.interpretation ρ idx =
          (ttOfSet (allSets[k]'hk)).getD idx.val false := by
      intro idx
      dsimp only [samplerClean]
      rw [Circuit.eval_comp, Boolean.eval_substituteCircuit]
      have hsub_eq : Boolean.substitute
          (Boolean.appendInputs (fun _ : Fin L => false) ∘
            Fin.cast (Nat.add_comm L (seedLen L))) ρ =
          Fin.append ρ (fun _ : Fin L => false) ∘ Fin.cast (Nat.add_comm L (seedLen L)) := by
        change (Boolean.substitute (Boolean.appendInputs fun _ : Fin L => false) ρ) ∘
          Fin.cast (Nat.add_comm L (seedLen L)) = _
        rw [Boolean.substitute_appendInputs]
      rw [hsub_eq, hCraw_eval L _ idx]
      dsimp only [sampBitFn, evalSamplerRaw]
      have hz_ofBits : ofBits (List.ofFn
          (Fin.append ρ (fun _ : Fin L => false) ∘ Fin.cast (Nat.add_comm L (seedLen L)))) =
          ofBits (List.ofFn ρ) := by
        have hlist_eq : List.ofFn
            (Fin.append ρ (fun _ : Fin L => false) ∘ Fin.cast (Nat.add_comm L (seedLen L))) =
            List.ofFn ρ ++ List.replicate L false := by
          refine List.ext_getElem (by simp; omega) fun j hj₁ _ => ?_
          simp only [List.length_ofFn] at hj₁
          rw [List.getElem_ofFn]
          by_cases hjs : j < seedLen L
          · rw [List.getElem_append_left (by rw [List.length_ofFn]; exact hjs), List.getElem_ofFn]
            have hfin : (Fin.cast (Nat.add_comm L (seedLen L)) ⟨j, hj₁⟩) =
                Fin.castAdd L ⟨j, hjs⟩ := Fin.ext rfl
            dsimp only [Function.comp_apply]
            rw [hfin, Fin.append_left]
          · have hj_ge : seedLen L ≤ j := Nat.le_of_not_lt hjs
            rw [List.getElem_append_right (by rw [List.length_ofFn]; exact hj_ge),
              List.getElem_replicate]
            have hfin : (Fin.cast (Nat.add_comm L (seedLen L)) ⟨j, hj₁⟩) =
                Fin.natAdd (seedLen L) ⟨j - seedLen L, by omega⟩ :=
              Fin.ext (by simp [hj_ge])
            dsimp only [Function.comp_apply]
            rw [hfin, Fin.append_right]
        rw [hlist_eq, hofBits_trail_false]
      rw [bucketListDec.decode_enc, hz_ofBits]
      have hdisj_buckets : ∀ k' ∈ List.range K,
          (cumCount L k' ≤ ofBits (List.ofFn ρ) ∧ ofBits (List.ofFn ρ) < cumCount L (k' + 1)) ↔
            k' = k := by
        intro k' _
        constructor
        · rintro ⟨hlo', hhi'⟩
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hmon : cumCount L (k' + 1) ≤ cumCount L k := by
              dsimp only [cumCount]
              have ht : List.range (k' + 1) = (List.range k).take (k' + 1) := by
                rw [List.take_range]; simp [hlt]
              rw [ht, List.map_take]
              exact list_sum_take_le _ _
            omega
          · have hmon : cumCount L (k + 1) ≤ cumCount L k' := by
              dsimp only [cumCount]
              have ht : List.range (k + 1) = (List.range k').take (k + 1) := by
                rw [List.take_range]; simp [hgt]
              rw [ht, List.map_take]
              exact list_sum_take_le _ _
            omega
        · rintro rfl
          exact ⟨hlo, hhi⟩
      have hfilt_eq : (((List.range K).map fun k' =>
          ((cumCount L k', cumCount L (k' + 1)),
            if hk' : k' < K then ttOfSet (allSets[k']'hk') else List.replicate (2 ^ d) false)
          ).filter fun b =>
            decide (b.1.1 ≤ ofBits (List.ofFn ρ) ∧ ofBits (List.ofFn ρ) < b.1.2)) =
          [((cumCount L k, cumCount L (k + 1)), ttOfSet (allSets[k]'hk))] := by
        rw [List.filter_map]
        have hpred : ((fun b : BucketEntry =>
            decide (b.1.1 ≤ ofBits (List.ofFn ρ) ∧ ofBits (List.ofFn ρ) < b.1.2)) ∘
            fun k' => ((cumCount L k', cumCount L (k' + 1)),
              if hk' : k' < K then ttOfSet (allSets[k']'hk') else List.replicate (2 ^ d) false)) =
            fun k' => decide (cumCount L k' ≤ ofBits (List.ofFn ρ) ∧
              ofBits (List.ofFn ρ) < cumCount L (k' + 1)) := rfl
        rw [hpred]
        have hrange_filt : ((List.range K).filter fun k' =>
            decide (cumCount L k' ≤ ofBits (List.ofFn ρ) ∧
              ofBits (List.ofFn ρ) < cumCount L (k' + 1))) = [k] := by
          have hcongr : List.filter (fun k' =>
              decide (cumCount L k' ≤ ofBits (List.ofFn ρ) ∧
                ofBits (List.ofFn ρ) < cumCount L (k' + 1))) (List.range K) =
              List.filter (fun k' => decide (k' = k)) (List.range K) :=
            List.filter_congr fun k' hk' => by
              simp only [decide_eq_decide]
              exact hdisj_buckets k' hk'
          rw [hcongr]
          have hsplit_r : List.range K = List.range k ++ (k :: (List.range (K - k - 1)).map
              (· + (k + 1))) := by
            refine List.ext_getElem (by simp; omega) fun j hj₁ _ => ?_
            simp only [List.length_range] at hj₁
            rw [List.getElem_range]
            by_cases hjk : j < k
            · rw [List.getElem_append_left (by simpa using hjk), List.getElem_range]
            · have hge : k ≤ j := Nat.le_of_not_lt hjk
              rw [List.getElem_append_right (by simpa using hge)]
              simp only [List.length_range]
              rcases eq_or_lt_of_le hge with rfl | hgt
              · simp
              · obtain ⟨m, hm⟩ : ∃ m, j - k = m + 1 := ⟨j - k - 1, by omega⟩
                simp only [hm, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
                omega
          rw [hsplit_r, List.filter_append, List.filter_cons_of_pos (by simp)]
          have h1 : (List.range k).filter (fun k' => decide (k' = k)) = [] :=
            List.filter_eq_nil_iff.mpr fun k' hk' => by simp [ne_of_lt (List.mem_range.mp hk')]
          have h2 : ((List.range (K - k - 1)).map (· + (k + 1))).filter
              (fun k' => decide (k' = k)) = [] :=
            List.filter_eq_nil_iff.mpr fun k' hk' => by
              obtain ⟨_, _, rfl⟩ := List.mem_map.mp hk'
              simp only [decide_eq_true_eq]; omega
          rw [h1, h2]
          rfl
        rw [hrange_filt, List.map_singleton, dite_eq_left_of_eq_true (eq_true hk)]
      rw [hfilt_eq]
    ext tF2
    rw [TagTruthTableSampler.mem_sampledTagSet, heval_idx]
    dsimp only [ttOfSet]
    set idx := tagBitIndex ((BinaryAffine.bitVecAddEquivF2 d).symm tF2)
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [idx.isLt]),
      Option.getD_some, List.getElem_map, List.getElem_finRange, decide_eq_true_eq]
    dsimp only [Fin.cast]
    have hround : BitString.ofList d (natToFixedBits d idx.val) =
        (BinaryAffine.bitVecAddEquivF2 d).symm tF2 := by
      have hfn : natToFixedBits d idx.val =
          List.ofFn ((BinaryAffine.bitVecAddEquivF2 d).symm tF2) := by
        simpa [idx] using
          natToFixedBits_ofBits (List.ofFn ((BinaryAffine.bitVecAddEquivF2 d).symm tF2))
      rw [hfn, BitString.ofList_ofFn]
    rw [hround, (BinaryAffine.bitVecAddEquivF2 _).apply_symm_apply]
  have hprob_ge : ∀ (L : ℕ) (Q : Finset (Fin d → ZMod 2) → Prop) [DecidablePred Q],
      (∑ T : Finset (Fin d → ZMod 2), if Q T then μ T else 0) - δ L ≤
        (((Finset.univ : Finset (BitString (seedLen L))).filter fun ρ =>
          Q (S_clean.sampledTagSet L ρ)).card : ℝ) / (2 : ℝ) ^ (seedLen L) := by
    intro L Q _
    let GoodK := (Finset.range K).filter fun k =>
      if hk : k < K then Q (allSets[k]'hk) else False
    let GoodPairs := GoodK.sigma fun k => Finset.range (bucketCount L k)
    let toSeed (p : Σ _k : ℕ, ℕ) : BitString (seedLen L) :=
      BitString.ofList (seedLen L) (natToFixedBits (seedLen L) (cumCount L p.1 + p.2))
    have hval_lt_M : ∀ p ∈ GoodPairs, cumCount L p.1 + p.2 < 2 ^ seedLen L := by
      rintro ⟨k, off⟩ hp
      obtain ⟨hkG, hoff⟩ := Finset.mem_sigma.mp hp
      have hk_lt : k < K := Finset.mem_range.mp (Finset.mem_filter.mp hkG).1
      have hoff_lt : off < bucketCount L k := Finset.mem_range.mp hoff
      have hsucc : cumCount L (k + 1) = cumCount L k + bucketCount L k := by
        dsimp only [cumCount]
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
      have hle_K : cumCount L (k + 1) ≤ cumCount L K := by
        dsimp only [cumCount]
        have ht : List.range (k + 1) = (List.range K).take (k + 1) := by
          rw [List.take_range]; simp [hk_lt]
        rw [ht, List.map_take]
        exact list_sum_take_le _ _
      have := hcum_le L
      dsimp only
      omega
    have hofBits_toSeed : ∀ p ∈ GoodPairs, ofBits (List.ofFn (toSeed p)) =
      cumCount L p.1 + p.2 := by
      intro p hp
      have hofn : List.ofFn (toSeed p) =
          natToFixedBits (seedLen L) (cumCount L p.1 + p.2) := by
        dsimp only [toSeed]
        have hlen_eq : ∀ n m : ℕ,
            (List.ofFn (BitString.ofList n (natToFixedBits n m))).length =
              (natToFixedBits n m).length := fun n m => by simp
        refine List.ext_getElem (hlen_eq _ _) fun i hi₁ _ => ?_
        simp only [List.length_ofFn] at hi₁
        have hlen_ub : i < (natToFixedBits (seedLen L) (cumCount L p.1 + p.2)).length :=
          (hlen_eq (seedLen L) (cumCount L p.1 + p.2)) ▸
            (by rw [List.length_ofFn]; exact hi₁)
        rw [List.getElem_ofFn]
        dsimp only [BitString.ofList]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_ub, Option.getD_some]
      rw [hofn]
      exact ofBits_natToFixedBits (seedLen L) _ (hval_lt_M p hp)
    have hmaps_good : ∀ p ∈ GoodPairs,
        toSeed p ∈ (Finset.univ : Finset (BitString (seedLen L))).filter
          fun ρ => Q (S_clean.sampledTagSet L ρ) := by
      rintro ⟨k, off⟩ hp
      obtain ⟨hkG, hoff⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hk_r, hQk⟩ := Finset.mem_filter.mp hkG
      have hk_lt : k < K := Finset.mem_range.mp hk_r
      rw [dite_eq_left_of_eq_true (eq_true hk_lt)] at hQk
      have hoff_lt : off < bucketCount L k := Finset.mem_range.mp hoff
      have hsucc : cumCount L (k + 1) = cumCount L k + bucketCount L k := by
        dsimp only [cumCount]
        rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
      have hob := hofBits_toSeed ⟨k, off⟩ hp
      dsimp only at hob
      have hsamp := hsamp_bucket L (toSeed ⟨k, off⟩) k hk_lt (by omega) (by omega)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsamp ▸ hQk⟩
    have hinj_good : Set.InjOn toSeed GoodPairs := by
      rintro ⟨k₁, off₁⟩ hp₁ ⟨k₂, off₂⟩ hp₂ heq
      have hv := (hofBits_toSeed ⟨k₁, off₁⟩ hp₁).symm.trans
        (congrArg (fun ρ => ofBits (List.ofFn ρ)) heq |>.trans (hofBits_toSeed ⟨k₂, off₂⟩ hp₂))
      dsimp only at hv
      have hoff₁ : off₁ < bucketCount L k₁ := Finset.mem_range.mp (Finset.mem_sigma.mp hp₁).2
      have hoff₂ : off₂ < bucketCount L k₂ := Finset.mem_range.mp (Finset.mem_sigma.mp hp₂).2
      have hk_eq : k₁ = k₂ := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 : cumCount L (k₁ + 1) = cumCount L k₁ + bucketCount L k₁ := by
            dsimp only [cumCount]
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton]
          have h2 : cumCount L (k₁ + 1) ≤ cumCount L k₂ := by
            dsimp only [cumCount]
            have ht : List.range (k₁ + 1) = (List.range k₂).take (k₁ + 1) := by
              rw [List.take_range]; simp [hlt]
            rw [ht, List.map_take]; exact list_sum_take_le _ _
          omega
        · have h1 : cumCount L (k₂ + 1) = cumCount L k₂ + bucketCount L k₂ := by
            dsimp only [cumCount]
            rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
              List.sum_singleton]
          have h2 : cumCount L (k₂ + 1) ≤ cumCount L k₁ := by
            dsimp only [cumCount]
            have ht : List.range (k₂ + 1) = (List.range k₁).take (k₂ + 1) := by
              rw [List.take_range]; simp [hgt]
            rw [ht, List.map_take]; exact list_sum_take_le _ _
          omega
      subst hk_eq
      have hv' : cumCount L k₁ + off₁ = cumCount L k₁ + off₂ := hv
      exact Sigma.ext rfl (heq_of_eq (Nat.add_left_cancel hv'))
    have hcard_ge : GoodPairs.card ≤
        ((Finset.univ : Finset (BitString (seedLen L))).filter
          fun ρ => Q (S_clean.sampledTagSet L ρ)).card := by
      rw [← Finset.card_image_of_injOn hinj_good]
      exact Finset.card_le_card (Finset.image_subset_iff.mpr hmaps_good)
    have hgp_sum : GoodPairs.card = ∑ k ∈ GoodK, bucketCount L k := by
      simp [GoodPairs, Finset.card_sigma]
    have hreal_ge : ((2 : ℝ) ^ seedLen L) *
        (∑ T : Finset (Fin d → ZMod 2), if Q T then μ T else 0) - (K : ℝ) ≤
        (GoodPairs.card : ℝ) := by
      rw [hgp_sum, Nat.cast_sum]
      have hsum_Q : (∑ T : Finset (Fin d → ZMod 2), if Q T then μ T else 0) =
          ∑ k ∈ GoodK, if hk : k < K then μ (allSets[k]'hk) else 0 := by
        rw [← Finset.sum_filter]
        refine Finset.sum_bij (fun T _ => allSets.idxOf T)
          (fun T hT => by
            have hQT := (Finset.mem_filter.mp hT).2
            have hmem : T ∈ allSets := Finset.mem_toList.mpr (Finset.mem_univ T)
            have hlt : allSets.idxOf T < K := List.idxOf_lt_length_iff.mpr hmem
            refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, ?_⟩
            rw [dite_eq_left_of_eq_true (eq_true hlt), List.getElem_idxOf hlt]
            exact hQT)
          (fun T₁ _ T₂ _ heq => by
            have h1 : allSets.idxOf T₁ < K :=
              List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ T₁))
            have h2 : allSets.idxOf T₂ < K :=
              List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ T₂))
            rw [← List.getElem_idxOf h1, ← List.getElem_idxOf h2]
            simp [heq])
          (fun k hk => by
            obtain ⟨hkr, hQk⟩ := Finset.mem_filter.mp hk
            have hlt : k < K := Finset.mem_range.mp hkr
            rw [dite_eq_left_of_eq_true (eq_true hlt)] at hQk
            refine ⟨allSets[k]'hlt, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQk⟩, ?_⟩
            exact List.Nodup.idxOf_getElem (Finset.nodup_toList _) k hlt)
          (fun T _ => by
            have hlt : allSets.idxOf T < K :=
              List.idxOf_lt_length_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ T))
            rw [dite_eq_left_of_eq_true (eq_true hlt), List.getElem_idxOf hlt])
      rw [hsum_Q, Finset.mul_sum]
      have hper_k : ∀ k ∈ GoodK,
          ((2 : ℝ) ^ seedLen L) * (if hk : k < K then μ (allSets[k]'hk) else 0) - 1 ≤
            (bucketCount L k : ℝ) := by
        intro k hk
        have hlt : k < K := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        dsimp only [bucketCount]
        rw [dite_eq_left_of_eq_true (eq_true hlt), dite_eq_left_of_eq_true (eq_true hlt)]
        linarith [Nat.lt_floor_add_one (((2 : ℝ) ^ seedLen L) * μ (allSets[k]'hlt))]
      have hsum_sub := Finset.sum_le_sum hper_k
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum_sub
      have hGK_le : (GoodK.card : ℝ) ≤ (K : ℝ) := by
        exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range K)
      linarith
    have herr_le : (K : ℝ) / (2 : ℝ) ^ seedLen L ≤ δ L := by
      rw [div_le_iff₀ (by positivity)]
      have hpow_gt : Nat.ceil ((K : ℝ) / δ L) < 2 ^ seedLen L :=
        Nat.lt_pow_succ_log_self (by decide) _
      have hreal_gt : (K : ℝ) / δ L ≤ (2 : ℝ) ^ seedLen L :=
        (Nat.le_ceil _).trans (by exact_mod_cast hpow_gt.le)
      rwa [div_le_iff₀ (hδ_pos L), mul_comm] at hreal_gt
    rw [le_div_iff₀ (by positivity)]
    have hcard_R : (GoodPairs.card : ℝ) ≤
        (((Finset.univ : Finset (BitString (seedLen L))).filter
          fun ρ => Q (S_clean.sampledTagSet L ρ)).card : ℝ) := by exact_mod_cast hcard_ge
    have hmul_δ : (K : ℝ) ≤ δ L * (2 : ℝ) ^ seedLen L := by
      rwa [div_le_iff₀ (by positivity)] at herr_le
    linarith
  obtain ⟨I, _, hone_no, hall_yes⟩ := prop_tagrestrictions S_clean
  refine ⟨I, ?_, ?_⟩
  · intro F ℓ L hFd members j hno hyes hpad
    rw [hone_no F ℓ L hFd.symm members j hno hyes hpad]
    subst hFd
    simp_rw [map_castTagEmb_rfl]
    rw [idealRegionSuccess_eq_sum]
    exact hprob_ge L (fun T => (T ∩ F.regionFinset j).card = 1)
  · intro F ℓ L hFd members hyes hpad
    rw [hall_yes F ℓ L hFd.symm members hyes hpad, idealAllYesSuccess_eq_sum]
    exact hprob_ge L (fun T => T.card = 1)

/-- **Corollary 4.2(i) (`cor:tagsharpness`, bounded-fair-coin implementation)**: For `d ≥ 2`
(`N = 2 ^ d`) and any positive inverse-polynomially bounded-below `δ(L) > 0`, there exists a
bounded-fair-coin `PruningTransformation` attaining isolation probability at least `ρ_N - δ(L)` on
every canonical one-NO and all-YES gadget of `allLinesFamily d hd`. -/
theorem cor_tagsharpness_bounded_coins_i {d : ℕ} (hd : 2 ≤ d)
    {δ : ℕ → ℝ} (hδ_pos : ∀ L, 0 < δ L) (hδ_inv : IsEventuallyInvPolyBoundedBelow δ) :
    let F := allLinesFamily d hd
    let N : ℝ := (2 : ℝ) ^ d
    let ρN : ℝ := N ^ 2 / (3 * N ^ 2 - 6 * N + 4)
    ∃ I : PruningTransformation,
      (∀ (ℓ L : ℕ) (members : Fin F.m → CircuitDesc) (j : Fin F.m),
         members j ∈ NoAt ℓ → (∀ i, i ≠ j → members i ∈ YesAt ℓ) →
         (taggedGadgetOfTuple F ℓ members).descLength ≤ L →
        ρN - δ L ≤ I.isolationProb ((taggedGadgetOfTuple F ℓ members).padTo L)) ∧
      (∀ (ℓ L : ℕ) (members : Fin F.m → CircuitDesc), (∀ i, members i ∈ YesAt ℓ) →
         (taggedGadgetOfTuple F ℓ members).descLength ≤ L →
        ρN - δ L ≤ I.isolationProb ((taggedGadgetOfTuple F ℓ members).padTo L)) := by
  intro F N ρN
  obtain ⟨hμ0, hμ1, hall_eq, hreg_eq⟩ := cor_tagsharpness_ideal_i hd
  refine (fun {μ : Finset (Fin d → ZMod 2) → ℝ} (hμ0 : ∀ T, 0 ≤ μ T)
      (hμ1 : (∑ T, μ T) = 1) (hall_eq : idealAllYesSuccess μ = ρN)
      (hreg_eq : ∀ j : Fin F.m, idealRegionSuccess F μ j = ρN) => ?_) hμ0 hμ1 hall_eq hreg_eq
  obtain ⟨I, hone, hall⟩ := exists_bounded_coin_pruning_of_ideal_law (by omega : 1 ≤ d)
    μ hμ0 hμ1 hδ_pos hδ_inv
  refine ⟨I, fun ℓ L members j hno hyes hpad => ?_, fun ℓ L members hyes hpad => ?_⟩
  · have h := hone F ℓ L rfl members j hno hyes hpad
    have hcongr : idealRegionSuccess F (fun T => μ (T.map (castTagEmb (rfl : F.d = d)))) j =
        idealRegionSuccess F μ j :=
      congrArg (fun fn => idealRegionSuccess F fn j)
        (funext fun T => congrArg μ (map_castTagEmb_rfl T))
    linarith [h, hcongr, hreg_eq j]
  · have h := hall F ℓ L rfl members hyes hpad
    rwa [hall_eq] at h

/-- **Corollary 4.2(ii) (`cor:tagsharpness`, bounded-fair-coin implementation)**: For any positive
inverse-polynomially bounded-below `δ(L) > 0`, there exists a bounded-fair-coin
`PruningTransformation` attaining isolation probability at least `3 / 5 - δ(L)` on every canonical
one-NO gadget of `pointsAndLinesF2Sq`. -/
theorem cor_tagsharpness_bounded_coins_ii
    {δ : ℕ → ℝ} (hδ_pos : ∀ L, 0 < δ L) (hδ_inv : IsEventuallyInvPolyBoundedBelow δ) :
    let F := pointsAndLinesF2Sq
    ∃ I : PruningTransformation,
      ∀ (ℓ L : ℕ) (members : Fin F.m → CircuitDesc) (j : Fin F.m),
        members j ∈ NoAt ℓ → (∀ i, i ≠ j → members i ∈ YesAt ℓ) →
        (taggedGadgetOfTuple F ℓ members).descLength ≤ L →
        3 / 5 - δ L ≤ I.isolationProb ((taggedGadgetOfTuple F ℓ members).padTo L) := by
  intro F
  obtain ⟨hμ0, hμ1, hreg_eq⟩ := cor_tagsharpness_ideal_ii
  refine (fun {μ : Finset (Fin 2 → ZMod 2) → ℝ} (hμ0 : ∀ T, 0 ≤ μ T)
      (hμ1 : (∑ T, μ T) = 1) (hreg_eq : ∀ j : Fin F.m, idealRegionSuccess F μ j = 3 / 5) => ?_)
    hμ0 hμ1 hreg_eq
  obtain ⟨I, hone, -⟩ := exists_bounded_coin_pruning_of_ideal_law (by decide : 1 ≤ 2)
    μ hμ0 hμ1 hδ_pos hδ_inv
  refine ⟨I, fun ℓ L members j hno hyes hpad => ?_⟩
  have h := hone F ℓ L rfl members j hno hyes hpad
  have hcongr : idealRegionSuccess F (fun T => μ (T.map (castTagEmb (rfl : F.d = 2)))) j =
      idealRegionSuccess F μ j :=
    congrArg (fun fn => idealRegionSuccess F fn j)
      (funext fun T => congrArg μ (map_castTagEmb_rfl T))
  linarith [h, hcongr, hreg_eq j]

/-- **Disjoint-region sharpness law (`§4`, p. 11)**: For `m ≥ 2` pairwise disjoint nonempty regions
with chosen representatives `z_i ∈ K_i`, retaining a uniform singleton `{z_i}` with probability `s`
and the full `m`-point transversal `{z_1, …, z_m}` with probability `1 - s` gives global singleton
probability `s`, regional singleton probability `1 - s + s / m` for every `j`, and exact equality
`1 - s + s / m = s` at `s = m / (2 m - 1)`. -/
theorem disjoint_region_sharpness_law (F : RegionFamily) (hm2 : 2 ≤ F.m)
    (hdisj : Pairwise fun i j : Fin F.m => Disjoint (F.regionFinset i) (F.regionFinset j))
    (z : Fin F.m → (Fin F.d → ZMod 2)) (hz : ∀ i, z i ∈ F.regionFinset i)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    let fullSet : Finset (Fin F.d → ZMod 2) := Finset.univ.image z
    let μ : Finset (Fin F.d → ZMod 2) → ℝ := fun T =>
      if T = fullSet then 1 - s
      else if ∃ i : Fin F.m, T = {z i} then s / (F.m : ℝ)
      else 0
    (∀ T, 0 ≤ μ T) ∧
    (∑ T : Finset (Fin F.d → ZMod 2), μ T) = 1 ∧
    idealAllYesSuccess μ = s ∧
    (∀ j : Fin F.m, idealRegionSuccess F μ j = 1 - s + s / (F.m : ℝ)) ∧
    (s = (F.m : ℝ) / (2 * (F.m : ℝ) - 1) → 1 - s + s / (F.m : ℝ) = s) := by
  classical
  intro fullSet μ
  have hm_pos : (0 : ℝ) < F.m := Nat.cast_pos.mpr (by omega)
  have hz_inj : Function.Injective z := by
    intro i j hij
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) (hz i) (hij ▸ hz j)
  have hfull_card : fullSet.card = F.m := by
    rw [Finset.card_image_of_injective _ hz_inj, Finset.card_univ, Fintype.card_fin]
  have hfull_not_single : ∀ i : Fin F.m, fullSet ≠ {z i} := by
    intro i h
    have := congrArg Finset.card h
    rw [hfull_card, Finset.card_singleton] at this
    omega
  let singSets : Finset (Finset (Fin F.d → ZMod 2)) :=
    Finset.univ.image fun i : Fin F.m => ({z i} : Finset _)
  have hsing_card : singSets.card = F.m := by
    rw [Finset.card_image_of_injective _ (fun i j h => hz_inj (Finset.singleton_injective h)),
      Finset.card_univ, Fintype.card_fin]
  have hfull_notMem_sing : fullSet ∉ singSets := by
    rw [Finset.mem_image]
    rintro ⟨i, _, h⟩
    exact hfull_not_single i h.symm
  have hμ0 : ∀ T, 0 ≤ μ T := fun T => by
    dsimp only [μ]; split_ifs <;> first | linarith | positivity
  have hsplit : ∀ P : Finset (Fin F.d → ZMod 2) → Prop, ∀ [DecidablePred P],
      (∑ T : Finset (Fin F.d → ZMod 2), if P T then μ T else 0) =
        (if P fullSet then 1 - s else 0) +
          ((singSets.filter P).card : ℝ) * (s / (F.m : ℝ)) := by
    intro P _
    rw [← Finset.sum_subset (Finset.subset_univ (insert fullSet singSets)) (fun T _ hnot => by
      simp only [Finset.mem_insert, singSets, Finset.mem_image, Finset.mem_univ, true_and,
        not_or] at hnot
      have h2 : ¬ ∃ i, T = {z i} := fun ⟨i, hi⟩ => hnot.2 ⟨i, hi.symm⟩
      simp [μ, hnot.1, h2]), Finset.sum_insert hfull_notMem_sing]
    congr 1
    · simp [μ]
    · have hc : ∀ T ∈ singSets, (if P T then μ T else 0) =
          if P T then s / (F.m : ℝ) else 0 := by
        intro T hT
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hT
        have hne_f : ({z i} : Finset _) ≠ fullSet := (hfull_not_single i).symm
        simp [μ, hne_f]
      rw [Finset.sum_congr rfl hc, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hμ1 : (∑ T : Finset (Fin F.d → ZMod 2), μ T) = 1 := by
    have h := hsplit (fun _ => True)
    simp only [↓reduceIte, Finset.filter_true, hsing_card] at h
    rw [h, mul_div_cancel₀ _ (ne_of_gt hm_pos)]
    ring
  have hall_yes : idealAllYesSuccess μ = s := by
    have hfull_ne1 : fullSet.card ≠ 1 := by omega
    rw [idealAllYesSuccess_eq_sum, hsplit (fun T => T.card = 1)]
    simp only [hfull_ne1, ↓reduceIte, zero_add]
    have hsing_all : singSets.filter (fun T => T.card = 1) = singSets :=
      Finset.filter_true_of_mem fun T hT => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hT
        exact Finset.card_singleton _
    rw [hsing_all, hsing_card, mul_div_cancel₀ _ (ne_of_gt hm_pos)]
  refine ⟨hμ0, hμ1, hall_yes, fun j => ?_, fun hs_eq => ?_⟩
  · rw [idealRegionSuccess_eq_sum, hsplit (fun T => (T ∩ F.regionFinset j).card = 1)]
    have hfull_hit : (fullSet ∩ F.regionFinset j).card = 1 := by
      refine Finset.card_eq_one.mpr ⟨z j, ?_⟩
      ext x
      simp only [fullSet, Finset.mem_inter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨i, rfl⟩, hxj⟩
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj (fun h => hne (congrArg z h))) (hz i) hxj
      · rintro rfl
        exact ⟨⟨j, rfl⟩, hz j⟩
    have hsing_hit : (singSets.filter fun T => (T ∩ F.regionFinset j).card = 1) = {{z j}} := by
      ext T
      simp only [singSets, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
        Finset.mem_singleton]
      constructor
      · rintro ⟨⟨i, rfl⟩, hc⟩
        by_cases hij : i = j
        · rw [hij]
        · exfalso
          have hnot : z i ∉ F.regionFinset j := Finset.disjoint_left.mp (hdisj hij) (hz i)
          simp [hnot] at hc
      · rintro rfl
        exact ⟨⟨j, rfl⟩, by simp [hz j]⟩
    simp only [hfull_hit, ↓reduceIte, hsing_hit, Finset.card_singleton, Nat.cast_one, one_mul]
  · rw [hs_eq]
    set D : ℝ := 2 * (F.m : ℝ) - 1 with hD_def
    have hm_ne : (F.m : ℝ) ≠ 0 := ne_of_gt hm_pos
    have hD_ne : D ≠ 0 := by
      rw [hD_def]
      have : (2 : ℝ) ≤ F.m := by exact_mod_cast hm2
      linarith
    field_simp
    rw [hD_def]
    ring

/-! ### 2. A Floor for Regional Counting (`Lemma 4.3`, `lem:regionalfloor`) -/

/-- **Lemma 4.3 (`lem:regionalfloor` — A floor for regional counting)**: For every region family
`F : RegionFamily` with `F.sMax < F.d`,
`1 / (4 * (F.sMax + 1)) ≤ F.c` and `1 / (4 * (F.sMax + 2)) ≤ F.symmetricThreshold`. -/
theorem lem_regionalfloor (F : RegionFamily) (hs : F.sMax < F.d) :
    (1 : ℝ) / (4 * ((F.sMax : ℝ) + 1)) ≤ F.c ∧
    (1 : ℝ) / (4 * ((F.sMax : ℝ) + 2)) ≤ F.symmetricThreshold := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  let kerFlat {r : ℕ} (A : Matrix (Fin r) (Fin F.d) (ZMod 2)) : Finset (Fin F.d → ZMod 2) :=
    Finset.univ.filter fun x => A.mulVec x = 0
  have hinter_eq : ∀ {r : ℕ} (A : Matrix (Fin r) (Fin F.d) (ZMod 2)) (j : Fin F.m),
      kerFlat A ∩ F.regionFinset j =
        (BinaryAffine.affineFinset (F.subspace j)).filter fun x => A.mulVec x = 0 := by
    intro r A j
    ext x
    simp [kerFlat, and_comm]
  have hpart1 : (1 : ℝ) / (4 * ((F.sMax : ℝ) + 1)) ≤ F.c := by
    let E₁ : ℝ := (1 / ((F.sMax : ℝ) + 1)) * ∑ i : Fin (F.sMax + 1),
      (1 / (2 : ℝ) ^ (i.val * F.d)) *
        ∑ A : Matrix (Fin i.val) (Fin F.d) (ZMod 2), F.singletonFreq (kerFlat A)
    have hE₁_le : E₁ ≤ F.c := by
      dsimp only [E₁]
      have hinner : ∀ i : Fin (F.sMax + 1),
          (1 / (2 : ℝ) ^ (i.val * F.d)) *
            (∑ A : Matrix (Fin i.val) (Fin F.d) (ZMod 2), F.singletonFreq (kerFlat A)) ≤ F.c := by
        intro i
        have hcardM : ((Finset.univ : Finset (Matrix (Fin i.val) (Fin F.d) (ZMod 2))).card : ℝ) =
            (2 : ℝ) ^ (i.val * F.d) := by
          rw [Finset.card_univ]
          change ((Fintype.card (Fin i.val → Fin F.d → ZMod 2) : ℕ) : ℝ) = _
          rw [Fintype.card_fun, Fintype.card_fun, ZMod.card 2, Fintype.card_fin, Fintype.card_fin,
            ← pow_mul, mul_comm, Nat.cast_pow, Nat.cast_ofNat]
        calc (1 / (2 : ℝ) ^ (i.val * F.d)) *
              ∑ A : Matrix (Fin i.val) (Fin F.d) (ZMod 2), F.singletonFreq (kerFlat A)
            ≤ (1 / (2 : ℝ) ^ (i.val * F.d)) *
                ∑ _A : Matrix (Fin i.val) (Fin F.d) (ZMod 2), F.c :=
              mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum fun A _ => F.singletonFreq_le_c (kerFlat A)) (by positivity)
          _ = F.c := by
              rw [Finset.sum_const, nsmul_eq_mul, hcardM]
              field_simp
      calc (1 / ((F.sMax : ℝ) + 1)) * ∑ i : Fin (F.sMax + 1), _
          ≤ (1 / ((F.sMax : ℝ) + 1)) * ∑ _i : Fin (F.sMax + 1), F.c :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hinner i) (by positivity)
        _ = F.c := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
              Nat.cast_one]
            field_simp
    have hE₁_ge : (1 : ℝ) / (4 * ((F.sMax : ℝ) + 1)) ≤ E₁ := by
      have hfreq_expand : ∀ T : Finset (Fin F.d → ZMod 2),
          F.singletonFreq T = (1 / (F.m : ℝ)) *
            ∑ j : Fin F.m, if (T ∩ F.regionFinset j).card = 1 then (1 : ℝ) else 0 := by
        intro T
        rw [F.singletonFreq_eq_card_div, Finset.card_filter, Nat.cast_sum, one_div_mul_eq_div]
        congr 1
        exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
      have hE₁_clean : E₁ = (1 / (F.m : ℝ)) * ∑ j : Fin F.m,
          (1 / ((F.sMax : ℝ) + 1)) * ∑ i : Fin (F.sMax + 1),
            (((Finset.univ : Finset (Matrix (Fin i.val) (Fin F.d) (ZMod 2))).filter fun A =>
              ((BinaryAffine.affineFinset (F.subspace j)).filter fun x =>
                A.mulVec x = 0).card = 1).card : ℝ) /
              (2 : ℝ) ^ (i.val * F.d) := by
        dsimp only [E₁]
        have hinner_i : ∀ i : Fin (F.sMax + 1),
            (1 / (2 : ℝ) ^ (i.val * F.d)) *
              (∑ A : Matrix (Fin i.val) (Fin F.d) (ZMod 2), F.singletonFreq (kerFlat A)) =
            (1 / (F.m : ℝ)) * ∑ j : Fin F.m,
              (((Finset.univ : Finset (Matrix (Fin i.val) (Fin F.d) (ZMod 2))).filter fun A =>
                ((BinaryAffine.affineFinset (F.subspace j)).filter fun x =>
                  A.mulVec x = 0).card = 1).card : ℝ) /
                (2 : ℝ) ^ (i.val * F.d) := by
          intro i
          simp_rw [hfreq_expand, ← Finset.mul_sum]
          rw [Finset.sum_comm]
          calc (1 / (2 : ℝ) ^ (i.val * F.d)) * ((1 / (F.m : ℝ)) *
                ∑ j : Fin F.m, ∑ A : Matrix (Fin i.val) (Fin F.d) (ZMod 2),
                  if (kerFlat A ∩ F.regionFinset j).card = 1 then (1 : ℝ) else 0)
              = (1 / (F.m : ℝ)) * ∑ j : Fin F.m,
                  (∑ A : Matrix (Fin i.val) (Fin F.d) (ZMod 2),
                    if (kerFlat A ∩ F.regionFinset j).card = 1 then (1 : ℝ) else 0) /
                    (2 : ℝ) ^ (i.val * F.d) := by
                rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by ring
            _ = _ := by
                congr 1
                refine Finset.sum_congr rfl fun j _ => ?_
                simp_rw [hinter_eq]
                rw [Finset.card_filter, Nat.cast_sum]
                congr 1
                exact Finset.sum_congr rfl fun A _ => by split_ifs <;> simp
        simp_rw [hinner_i, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      rw [hE₁_clean]
      have hper_j : ∀ j : Fin F.m,
          (1 : ℝ) / (4 * ((F.sMax : ℝ) + 1)) ≤
            (1 / ((F.sMax : ℝ) + 1)) * ∑ i : Fin (F.sMax + 1),
              (((Finset.univ : Finset (Matrix (Fin i.val) (Fin F.d) (ZMod 2))).filter fun A =>
                ((BinaryAffine.affineFinset (F.subspace j)).filter fun x =>
                  A.mulVec x = 0).card = 1).card : ℝ) /
                (2 : ℝ) ^ (i.val * F.d) :=
        fun j => BinaryAffine.inv_four_mul_succ_le_avg_prob_zeroHash
          (F.subspace j) (F.nonempty_subspace j) (F.dim_le_sMax j)
      have hm_pos : (0 : ℝ) < F.m := Nat.cast_pos.mpr F.one_le_m
      calc (1 : ℝ) / (4 * ((F.sMax : ℝ) + 1))
          = (1 / (F.m : ℝ)) * ∑ _j : Fin F.m, ((1 : ℝ) / (4 * ((F.sMax : ℝ) + 1))) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [ne_of_gt hm_pos]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hper_j j) (by positivity)
    exact hE₁_ge.trans hE₁_le
  refine ⟨hpart1, ?_⟩
  set q : ℝ := (1 : ℝ) / (4 * ((F.sMax : ℝ) + 2))
  have _hq_pos : 0 < q := by dsimp only [q]; positivity
  let fInd (T : Finset (Fin F.d → ZMod 2)) : ℝ := if T.card = 1 then 1 else 0
  have ⟨avg, havg_const, havg_mono, havg_aff, havg_freq_ge, ha_ge_q⟩ :
      ∃ avg : (Finset (Fin F.d → ZMod 2) → ℝ) → ℝ,
        (∀ val : ℝ, avg (fun _ => val) = val) ∧
        (∀ fn₁ fn₂ : Finset (Fin F.d → ZMod 2) → ℝ, (∀ T, fn₁ T ≤ fn₂ T) → avg fn₁ ≤ avg fn₂) ∧
        (∀ (c₁ c₂ : ℝ) (fn : Finset (Fin F.d → ZMod 2) → ℝ),
          avg (fun T => c₁ + c₂ * fn T) = c₁ + c₂ * avg fn) ∧
        q ≤ avg F.singletonFreq ∧
        q ≤ avg fInd := by
    let codimChoice (k : Fin (F.sMax + 2)) : ℕ := if k.val ≤ F.sMax then k.val else F.d
    let avg (fn : Finset (Fin F.d → ZMod 2) → ℝ) : ℝ :=
      (1 / ((F.sMax : ℝ) + 2)) * ∑ k : Fin (F.sMax + 2),
        (1 / (2 : ℝ) ^ (codimChoice k * F.d)) *
          ∑ A : Matrix (Fin (codimChoice k)) (Fin F.d) (ZMod 2), fn (kerFlat A)
    have hcard_mat : ∀ k : Fin (F.sMax + 2),
        ((Finset.univ : Finset (Matrix (Fin (codimChoice k)) (Fin F.d) (ZMod 2))).card : ℝ) =
          (2 : ℝ) ^ (codimChoice k * F.d) := by
      intro k
      rw [Finset.card_univ]
      change ((Fintype.card (Fin (codimChoice k) → Fin F.d → ZMod 2) : ℕ) : ℝ) = _
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card 2, Fintype.card_fin, Fintype.card_fin,
        ← pow_mul, mul_comm, Nat.cast_pow, Nat.cast_ofNat]
    refine ⟨avg, ?_, ?_, ?_, ?_, ?_⟩
    · intro val
      dsimp only [avg]
      have hinner : ∀ k : Fin (F.sMax + 2),
          (1 / (2 : ℝ) ^ (codimChoice k * F.d)) *
            (∑ _A : Matrix (Fin (codimChoice k)) (Fin F.d) (ZMod 2), val) = val := by
        intro k
        rw [Finset.sum_const, nsmul_eq_mul, hcard_mat k]
        field_simp
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_add, Nat.cast_ofNat]
      field_simp
    · intro fn₁ fn₂ hle
      dsimp only [avg]
      exact mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun A _ => hle (kerFlat A)) (by positivity))
        (by positivity)
    · intro c₁ c₂ fn
      dsimp only [avg]
      have hinner : ∀ k : Fin (F.sMax + 2),
          (1 / (2 : ℝ) ^ (codimChoice k * F.d)) *
            (∑ A : Matrix (Fin (codimChoice k)) (Fin F.d) (ZMod 2),
              (c₁ + c₂ * fn (kerFlat A))) =
          c₁ + c₂ * ((1 / (2 : ℝ) ^ (codimChoice k * F.d)) *
            ∑ A : Matrix (Fin (codimChoice k)) (Fin F.d) (ZMod 2), fn (kerFlat A)) := by
        intro k
        rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, hcard_mat k, ← Finset.mul_sum]
        field_simp
      simp_rw [hinner]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat, ← Finset.mul_sum]
      field_simp
    · dsimp only [avg]
      have hinner_k : ∀ k : Fin (F.sMax + 2),
          (1 / (2 : ℝ) ^ (codimChoice k * F.d)) *
            (∑ A : Matrix (Fin (codimChoice k)) (Fin F.d) (ZMod 2), F.singletonFreq (kerFlat A)) =
          (1 / (F.m : ℝ)) * ∑ j : Fin F.m,
            (((Finset.univ : Finset (Matrix (Fin (codimChoice k)) (Fin F.d) (ZMod 2))).filter
              fun A => ((BinaryAffine.affineFinset (F.subspace j)).filter fun x =>
                A.mulVec x = 0).card = 1).card : ℝ) /
              (2 : ℝ) ^ (codimChoice k * F.d) := by
        intro k
        have hfe : ∀ T : Finset (Fin F.d → ZMod 2),
            F.singletonFreq T = (1 / (F.m : ℝ)) *
              ∑ j : Fin F.m, if (T ∩ F.regionFinset j).card = 1 then (1 : ℝ) else 0 := by
          intro T
          rw [F.singletonFreq_eq_card_div, Finset.card_filter, Nat.cast_sum, one_div_mul_eq_div]
          congr 1; exact Finset.sum_congr rfl fun _ _ => by split_ifs <;> simp
        simp_rw [hfe, ← Finset.mul_sum]
        rw [Finset.sum_comm]
        calc (1 / (2 : ℝ) ^ (codimChoice k * F.d)) * ((1 / (F.m : ℝ)) *
              ∑ j : Fin F.m, ∑ A : Matrix (Fin (codimChoice k)) (Fin F.d) (ZMod 2),
                if (kerFlat A ∩ F.regionFinset j).card = 1 then (1 : ℝ) else 0)
            = (1 / (F.m : ℝ)) * ∑ j : Fin F.m,
                (∑ A : Matrix (Fin (codimChoice k)) (Fin F.d) (ZMod 2),
                  if (kerFlat A ∩ F.regionFinset j).card = 1 then (1 : ℝ) else 0) /
                  (2 : ℝ) ^ (codimChoice k * F.d) := by
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by ring
          _ = _ := by
              congr 1
              refine Finset.sum_congr rfl fun j _ => ?_
              simp_rw [hinter_eq]
              rw [Finset.card_filter, Nat.cast_sum]
              congr 1
              exact Finset.sum_congr rfl fun A _ => by split_ifs <;> simp
      simp_rw [hinner_k, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hper_j : ∀ j : Fin F.m,
          (1 / 4 : ℝ) ≤ ∑ k : Fin (F.sMax + 2),
            (((Finset.univ : Finset (Matrix (Fin (codimChoice k)) (Fin F.d) (ZMod 2))).filter
              fun A => ((BinaryAffine.affineFinset (F.subspace j)).filter fun x =>
                A.mulVec x = 0).card = 1).card : ℝ) /
              (2 : ℝ) ^ (codimChoice k * F.d) := by
        intro j
        have hk₀_eq : codimChoice ⟨F.dim j, Nat.lt_of_le_of_lt (F.dim_le_sMax j) (by omega)⟩ =
            F.dim j := by
          dsimp only [codimChoice]
          simp [F.dim_le_sMax j]
        refine le_trans ?_ (Finset.single_le_sum
          (f := fun k : Fin (F.sMax + 2) =>
            (((Finset.univ : Finset (Matrix (Fin (codimChoice k)) (Fin F.d) (ZMod 2))).filter
              fun A => ((BinaryAffine.affineFinset (F.subspace j)).filter fun x =>
                A.mulVec x = 0).card = 1).card : ℝ) /
              (2 : ℝ) ^ (codimChoice k * F.d))
          (fun _ _ => div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by norm_num) _))
          (Finset.mem_univ ⟨F.dim j, Nat.lt_of_le_of_lt (F.dim_le_sMax j) (by omega)⟩))
        exact BinaryAffine.quarter_le_prob_affine_inter_ker_eq_one
          (F.subspace j) (F.nonempty_subspace j) hk₀_eq.symm
      have hm_pos : (0 : ℝ) < F.m := Nat.cast_pos.mpr F.one_le_m
      calc q = (1 / ((F.sMax : ℝ) + 2)) * ((1 / (F.m : ℝ)) * ∑ _j : Fin F.m, (1 / 4 : ℝ)) := by
              dsimp only [q]
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [ne_of_gt hm_pos]
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hper_j j) (by positivity))
            (by positivity)
    · dsimp only [avg, fInd]
      let k_top : Fin (F.sMax + 2) := ⟨F.sMax + 1, by omega⟩
      have hktop_eq : codimChoice k_top = F.d := by
        dsimp only [codimChoice, k_top]
        split_ifs with hle
        · omega
        · rfl
      have htop_dim : Module.finrank (ZMod 2)
          (⊤ : AffineSubspace (ZMod 2) (Fin F.d → ZMod 2)).direction = codimChoice k_top := by
        rw [hktop_eq, AffineSubspace.direction_top, finrank_top,
          Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      have hq4 := BinaryAffine.quarter_le_prob_affine_inter_ker_eq_one
        (⊤ : AffineSubspace (ZMod 2) (Fin F.d → ZMod 2)) ⟨0, trivial⟩ htop_dim
      have hterm_top : (1 / 4 : ℝ) ≤
          (1 / (2 : ℝ) ^ (codimChoice k_top * F.d)) *
            ∑ A : Matrix (Fin (codimChoice k_top)) (Fin F.d) (ZMod 2),
              if (kerFlat A).card = 1 then (1 : ℝ) else 0 := by
        refine hq4.trans_eq ?_
        rw [one_div_mul_eq_div]
        congr 1
        rw [Finset.card_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun A _ => ?_
        have htop_mem : ((BinaryAffine.affineFinset (⊤ : AffineSubspace _ _)).filter
            fun x : Fin F.d → ZMod 2 => A.mulVec x = 0) = kerFlat A := by
          ext x; simp [kerFlat]
        rw [htop_mem]
        split_ifs <;> simp
      let termTop (k : Fin (F.sMax + 2)) : ℝ :=
        (1 / (2 : ℝ) ^ (codimChoice k * F.d)) *
          ∑ A : Matrix (Fin (codimChoice k)) (Fin F.d) (ZMod 2),
            if (kerFlat A).card = 1 then (1 : ℝ) else 0
      calc q = (1 / ((F.sMax : ℝ) + 2)) * (1 / 4) := by dsimp only [q]; field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left
            (hterm_top.trans (Finset.single_le_sum (f := termTop)
              (fun _ _ => by
                dsimp only [termTop]
                exact mul_nonneg (by positivity)
                  (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num))
              (Finset.mem_univ k_top)))
            (by positivity)
  let a : ℝ := avg fInd
  have ha_bounds : q ≤ a ∧ a ≤ 1 :=
    ⟨ha_ge_q, (havg_mono fInd (fun _ => 1) fun T => by
      dsimp only [fInd]; split_ifs <;> norm_num).trans_eq (havg_const 1)⟩
  have havg_le_aff : avg F.singletonFreq ≤ a * F.g + (1 - a) * F.c' := by
    have hpt : ∀ T : Finset (Fin F.d → ZMod 2),
        F.singletonFreq T ≤ F.c' + (F.g - F.c') * fInd T := by
      intro T
      dsimp only [fInd]
      rcases eq_or_ne T.card 1 with h1 | hne
      · obtain ⟨t₀, ht₀⟩ := Finset.card_eq_one.mp h1
        simp only [h1, ↓reduceIte]
        rw [ht₀]
        linarith [F.singletonFreq_singleton_le_g t₀]
      · simp only [hne, ↓reduceIte]
        linarith [F.singletonFreq_le_c'_of_card_ne_one hne]
    calc avg F.singletonFreq
        ≤ avg (fun T => F.c' + (F.g - F.c') * fInd T) := havg_mono _ _ hpt
      _ = F.c' + (F.g - F.c') * a := havg_aff F.c' (F.g - F.c') fInd
      _ = a * F.g + (1 - a) * F.c' := by ring
  have _hc'_pos : 0 < F.c' := by
    let j₀ : Fin F.m := ⟨0, F.one_le_m⟩
    obtain ⟨x_in, hx_in⟩ := F.nonempty_subspace j₀
    have hlt_univ : (F.regionFinset j₀).card < (Finset.univ : Finset (Fin F.d → ZMod 2)).card := by
      rw [F.card_regionFinset j₀, Finset.card_univ, Fintype.card_fun, ZMod.card 2, Fintype.card_fin]
      exact Nat.pow_lt_pow_right (by decide) ((F.dim_le_sMax j₀).trans_lt hs)
    obtain ⟨x_out, _, hx_out⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    have hx_in_fin : x_in ∈ F.regionFinset j₀ := F.mem_regionFinset.mpr hx_in
    have hne_io : x_in ≠ x_out := fun h => hx_out (h ▸ hx_in_fin)
    let Tp : Finset (Fin F.d → ZMod 2) := {x_in, x_out}
    have hTp_ne1 : Tp.card ≠ 1 := by rw [Finset.card_pair hne_io]; decide
    have hinter_one : (Tp ∩ F.regionFinset j₀).card = 1 := by
      have heq : Tp ∩ F.regionFinset j₀ = {x_in} := by
        ext z
        simp only [Tp, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · exact fun ⟨h1, h2⟩ => h1.resolve_right fun h => hx_out (h ▸ h2)
        · rintro rfl; exact ⟨.inl rfl, hx_in_fin⟩
      rw [heq, Finset.card_singleton]
    have hpos_freq : 0 < F.singletonFreq Tp := by
      rw [F.singletonFreq_eq_card_div]
      have hm_pos : (0 : ℝ) < F.m := Nat.cast_pos.mpr F.one_le_m
      refine div_pos ?_ hm_pos
      exact Nat.cast_pos.mpr (Finset.card_pos.mpr
        ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hinter_one⟩⟩)
    exact hpos_freq.trans_le (F.singletonFreq_le_c'_of_card_ne_one hTp_ne1)
  have hden_pos : 0 < 1 + F.c' - F.g := by
    linarith [F.g_bounds.2]
  by_contra! hlt_sym
  rw [F.symmetricThreshold_eq_max] at hlt_sym
  have hg_lt_q : F.g < q := (le_max_left _ _).trans_lt hlt_sym
  have hrat_lt_q : F.c' / (1 + F.c' - F.g) < q := (le_max_right _ _).trans_lt hlt_sym
  have hc'_lt : F.c' < q * (1 + F.c' - F.g) := (div_lt_iff₀ hden_pos).mp hrat_lt_q
  have hq_aff_lt : q * F.g + (1 - q) * F.c' < q := by linarith
  have ha_aff_lt : a * F.g + (1 - a) * F.c' < q := by
    rcases le_or_gt F.g F.c' with hgc | hcg
    · have : a * F.g + (1 - a) * F.c' ≤ q * F.g + (1 - q) * F.c' := by
        nlinarith [ha_bounds.1]
      exact this.trans_lt hq_aff_lt
    · have : a * F.g + (1 - a) * F.c' ≤ F.g := by nlinarith [ha_bounds.2]
      exact this.trans_lt hg_lt_q
  linarith [havg_freq_ge.trans havg_le_aff]

/-! ### 3. Joint Non-Vacuity Witnesses (`docs/CHECKLIST.md`) -/

/-- **Unconditional Joint Non-Vacuity Witness**: Exhibits 9 distinct multi-variable `YesAt ℓ₀`
circuits, 1 multi-variable `NoAt ℓ₀` circuit, a 10-element `IsOneNoPool` for `pointsAndLinesF2Sq`
(`d = 2, m = 10`), its compiled `taggedGadget` (an affine circuit), and the 3-fair-coin
`PruningTransformation` of Corollary 4.2(iii) achieving exact isolation probability `1 / 2 > 0` on
that padded gadget. -/
theorem nonvacuity_pruning_and_tagged_gadget :
    ∃ (F : RegionFamily) (ℓ₀ L₀ : ℕ) (Q : Finset CircuitDesc) (hQ : Q.card = F.m)
      (I : PruningTransformation),
      2 ≤ F.d ∧
      10 ≤ F.m ∧
      IsOneNoPool F ℓ₀ Q ∧
      IsAffineCircuit ((taggedGadget F ℓ₀ Q hQ).padTo L₀) ∧
      I.seedLen L₀ = 3 ∧
      I.isolationProb ((taggedGadget F ℓ₀ Q hQ).padTo L₀) = 1 / 2 := by
  classical
  set F := pointsAndLinesF2Sq
  have hm10 : F.m = 10 := prop_pointsandlines_params.1
  let baseYes (k : Fin 9) : CircuitDesc :=
    ⟨4, pointIndicatorCircuit 4 (natToFixedBits 4 k.val), []⟩
  let baseNo : CircuitDesc := ⟨4, constCircuit1 4 false, []⟩
  let ℓ₀ : ℕ := max baseNo.descLength ((Finset.univ : Finset (Fin 9)).sup fun k =>
    (baseYes k).descLength)
  let padYes (k : Fin 9) : CircuitDesc := (baseYes k).padTo ℓ₀
  let padNo : CircuitDesc := baseNo.padTo ℓ₀
  have hyes_mem : ∀ k : Fin 9, padYes k ∈ YesAt ℓ₀ := by
    intro k
    rw [mem_YesAt]
    refine ⟨CircuitDesc.descLength_padTo
      ((Finset.le_sup (f := fun k : Fin 9 => (baseYes k).descLength) (Finset.mem_univ k)).trans
      (le_max_right _ _)), ?_⟩
    rw [CircuitDesc.solSet_padTo]
    refine Finset.card_eq_one.mpr ⟨BitString.ofList 4 (natToFixedBits 4 k.val), ?_⟩
    ext x
    rw [CircuitDesc.mem_solSet, Finset.mem_singleton]
    exact eval_pointIndicatorCircuit_eq_true_iff 4 _ x
  have hno_mem : padNo ∈ NoAt ℓ₀ := by
    rw [mem_NoAt]
    refine ⟨CircuitDesc.descLength_padTo (le_max_left _ _), ?_⟩
    rw [CircuitDesc.solSet_padTo]
    exact Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun x hx => by
      rw [CircuitDesc.mem_solSet] at hx
      dsimp only [baseNo] at hx
      rw [CircuitDesc.eval_mk, eval_constCircuit1] at hx
      exact Bool.noConfusion hx)
  have hpadYes_inj : Function.Injective padYes := by
    intro k₁ k₂ heq
    let x₁ : BitString 4 := BitString.ofList 4 (natToFixedBits 4 k₁.val)
    let eval4 (E : CircuitDesc) : Bool :=
      if h : E.arity = 4 then E.eval (x₁ ∘ Fin.cast h) else false
    have hev : (padYes k₁).eval x₁ = (padYes k₂).eval x₁ := by
      have h := congrArg eval4 heq
      dsimp [eval4, padYes, baseYes] at h
      exact h
    have h1 : (padYes k₁).eval x₁ = true :=
      (eval_pointIndicatorCircuit_eq_true_iff 4 _ x₁).mpr rfl
    rw [h1] at hev
    have hx_eq := (eval_pointIndicatorCircuit_eq_true_iff 4 _ x₁).mp hev.symm
    have hofn : natToFixedBits 4 k₁.val = natToFixedBits 4 k₂.val := by
      refine List.ext_getElem (by simp) fun i hi₁ _ => ?_
      have hi4 : i < 4 := by simpa using hi₁
      have hlen1 : i < (natToFixedBits 4 k₁.val).length := by simp [hi4]
      have hlen2 : i < (natToFixedBits 4 k₂.val).length := by simp [hi4]
      have hbit := congrFun hx_eq ⟨i, hi4⟩
      dsimp only [x₁, BitString.ofList] at hbit
      rwa [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hlen1, List.getElem?_eq_getElem hlen2,
        Option.getD_some, Option.getD_some] at hbit
    have hk_eq : k₁.val = k₂.val := by
      have h16_1 : k₁.val < 2 ^ 4 := by omega
      have h16_2 : k₂.val < 2 ^ 4 := by omega
      rw [← ofBits_natToFixedBits 4 k₁.val h16_1, ← ofBits_natToFixedBits 4 k₂.val h16_2, hofn]
    exact Fin.ext hk_eq
  let X : Finset CircuitDesc := Finset.univ.image padYes
  have hX_yes : X ⊆ YesAt ℓ₀ := by
    intro E hE
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hE
    exact hyes_mem k
  have hX_card : X.card = F.m - 1 := by
    rw [Finset.card_image_of_injective _ hpadYes_inj, Finset.card_univ, Fintype.card_fin, hm10]
  have hno_notMem_X : padNo ∉ X := by
    intro hmem
    have h1 := (mem_YesAt.mp (hX_yes hmem)).2
    have h0 := (mem_NoAt.mp hno_mem).2
    omega
  let Q : Finset CircuitDesc := insert padNo X
  have hQ_card : Q.card = F.m := by
    rw [Finset.card_insert_of_notMem hno_notMem_X, hX_card, hm10]
  have hone : IsOneNoPool F ℓ₀ Q := ⟨X, padNo, hX_yes, hX_card, hno_mem, rfl⟩
  let L₀ := (taggedGadget F ℓ₀ Q hQ_card).descLength
  obtain ⟨I, hseed, hone_prob, -⟩ := cor_tagsharpness_iii_exact
  set Q_list := Q.sort (· ≤ ·)
  have hno_list : padNo ∈ Q_list := (Finset.mem_sort _).mpr (Finset.mem_insert_self padNo X)
  let members : Fin F.m → CircuitDesc := fun i =>
    Q_list[i.val]'(i.isLt.trans_eq ((Finset.length_sort _).trans hQ_card).symm)
  let j : Fin F.m := ⟨Q_list.idxOf padNo,
    (List.idxOf_lt_length_iff.mpr hno_list).trans_eq ((Finset.length_sort _).trans hQ_card)⟩
  have hj_eq : members j = padNo := List.getElem_idxOf _
  have hij_yes : ∀ i : Fin F.m, i ≠ j → members i ∈ YesAt ℓ₀ := by
    intro i hij
    have hmem_Q : members i ∈ Q :=
      (Finset.mem_sort (α := CircuitDesc) (· ≤ ·)).mp (List.getElem_mem _)
    rcases Finset.mem_insert.mp hmem_Q with heq | hmX
    · exfalso
      apply hij
      apply Fin.ext
      change i.val = Q_list.idxOf padNo
      dsimp only [members] at heq
      rw [← heq]
      exact (List.Nodup.idxOf_getElem (Finset.sort_nodup Q (· ≤ ·)) i.val _).symm
    · exact hX_yes hmX
  let w : Fin F.m → BitString ℓ₀ := fun i =>
    if h : i = j then 0 else normWitness (members i) (hij_yes i h)
  have haff_dim := (lem_tagsets_one_no_tuple F members j (hj_eq ▸ hno_mem) hij_yes w
    (fun i hi => dite_eq_right_of_eq_false (eq_false hi))).2
  refine ⟨F, ℓ₀, L₀, Q, hQ_card, I, le_rfl, by omega, hone, ?_, hseed L₀, ?_⟩
  · rw [isAffineCircuit_padTo]
    exact haff_dim.isAffineCircuit
  · exact hone_prob ℓ₀ L₀ members j (hj_eq ▸ hno_mem) hij_yes le_rfl

end Papers.arxiv_2609_29302
