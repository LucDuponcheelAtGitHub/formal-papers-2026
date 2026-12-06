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

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Data.List.GetD

/-!
# Theorem 3 (Item 1): Polynomial-Time Certificate and $p$-ROOT-SUM Hardness

This module proves that `pqRootSumToDiscRMCLp` is computable in polynomial time on multi-tape
Turing machines (`ComputableInPolyTime`) and establishes Item 1 of Theorem 3
(`results.tex`; `appendix/appendix_theorem3.tex`, lines 300–333):
for every integer `p > 1` and constant discount factor `γ ∈ (0, 1)`, `DiscRMCLp p γ` is
`$p$-ROOT-SUM`-hard.
-/

public section

namespace Papers.arxiv_2605_07459

open Cslib.Complexity Finset Matrix PaperLib PaperLib.MarkovDecision Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Polynomial-Time Turing Machine Certificate for `pqRootSumToDiscRMCLp` -/

/-- Polynomial-time Turing machine certificate for `pqRootSumToDiscRMCLp p γ` (`p ≥ 1`). -/
theorem computableInPolyTime_pqRootSumToDiscRMCLp {p : ℕ} (hp : 1 ≤ p) (γ : ℚ) :
    ComputableInPolyTime (pqRootSumToDiscRMCLp p γ) encRootSum encDiscRMCLp := by
  have hpos : ComputableInPolyTime
      (fun x : RootSumInstance ↦ x.numbers.filter fun a ↦ decide (0 < a))
      encRootSum (encList encNat) :=
    filterWith (binary_pos.comp (snd encBool encNat)) (const true)
      (encRootSum_numbers_polyTime id')
  have hn : ComputableInPolyTime
      (fun x : RootSumInstance ↦ (x.numbers.filter fun a ↦ decide (0 < a)).length)
      encRootSum encUnary :=
    (length_list encNat).comp hpos
  have hscale : ComputableInPolyTime (fun a : ℕ ↦ 2 ^ (p - 1) * a) encNat encNat :=
    binary_mul' (const (2 ^ (p - 1))) id'
  have hgp_len : ComputableInPolyTime
      (fun a : ℕ ↦ (greedyPowers p (2 ^ (p - 1) * a)).length) encNat encUnary :=
    (length_list encNat).comp ((lem_greedy_powers hp).1.comp hscale)
  have hlen_list : ComputableInPolyTime
      (fun x : RootSumInstance ↦
        (x.numbers.filter fun a ↦ decide (0 < a)).map
          fun a ↦ (greedyPowers p (2 ^ (p - 1) * a)).length)
      encRootSum (encList encUnary) :=
    mapWith (hgp_len.comp (snd encBool encNat)) (const true) hpos
  have hM : ComputableInPolyTime
      (fun x : RootSumInstance ↦
        gadgetMStar p (x.numbers.filter fun a ↦ decide (0 < a)))
      encRootSum encUnary := by
    have hfold : ComputableInPolyTime (fun l : List ℕ ↦ l.foldl max 1)
        (encList encUnary) encUnary :=
      foldl' id' (const 1) unary_max
        (B := fun l ↦ (encList encUnary l).length + 1)
        (PolyBounded.self.add (PolyBounded.const 1))
        (fun l idx _ ↦ by
          simp only [encUnary_apply, List.length_replicate]
          have hbound : ∀ (t : List ℕ) (acc : ℕ),
              acc ≤ (encList encUnary l).length + 1 →
              (∀ y ∈ t, y ≤ (encList encUnary l).length) →
              t.foldl max acc ≤ (encList encUnary l).length + 1 := by
            intro t
            induction t with
            | nil => intro acc hacc _; exact hacc
            | cons c rest ihr =>
              intro acc hacc hall
              refine ihr (max acc c) (max_le hacc ?_)
                (fun y hy ↦ hall y (List.mem_cons_of_mem _ hy))
              exact (hall c (List.mem_cons_self ..)).trans (Nat.le_succ _)
          refine hbound (l.take idx) 1 (by omega) fun y hy ↦ ?_
          have hym : y ∈ l := List.mem_of_mem_take hy
          have hle := length_le_encList_of_mem encUnary hym
          simpa [encUnary_apply] using hle)
    exact hfold.comp hlen_list
  have h2nM : ComputableInPolyTime
      (fun x : RootSumInstance ↦
        2 * (x.numbers.filter fun a ↦ decide (0 < a)).length *
          gadgetMStar p (x.numbers.filter fun a ↦ decide (0 < a)))
      encRootSum encUnary :=
    unary_mul' (unary_mul' (const 2) hn) hM
  have hN_unary : ComputableInPolyTime
      (fun x : RootSumInstance ↦
        1 + (x.numbers.filter fun a ↦ decide (0 < a)).length +
          2 * (x.numbers.filter fun a ↦ decide (0 < a)).length *
            gadgetMStar p (x.numbers.filter fun a ↦ decide (0 < a)))
      encRootSum encUnary :=
    unary_add' (unary_add' (const 1) hn) h2nM
  have hN_bin : ComputableInPolyTime
      (fun x : RootSumInstance ↦ (buildGadgetInstance p γ
        (x.numbers.filter fun a ↦ decide (0 < a)) x.threshold).numStates)
      encRootSum encNat :=
    unary_to_binary.comp hN_unary
  -- Costs of `buildGadgetInstance`
  have hpos_i : ComputableInPolyTime
      (fun q : (RootSumInstance × ℕ) × ℕ ↦
        (q.1.1.numbers.filter fun a ↦ decide (0 < a)).getD q.1.2 0)
      (encPair (encPair encRootSum encUnary) encUnary) encNat :=
    listGetDWithInput
      (hpos.comp (fst (encPair encRootSum encUnary) encUnary).fst')
      (fst (encPair encRootSum encUnary) encUnary).snd' 0
  have hpadded_u : ComputableInPolyTime
      (fun q : (RootSumInstance × ℕ) × ℕ ↦
        paddedGreedyEntry p
          ((q.1.1.numbers.filter fun a ↦ decide (0 < a)).getD q.1.2 0) q.2)
      (encPair (encPair encRootSum encUnary) encUnary) encNat :=
    listGetDWithInput (((lem_greedy_powers hp).1.comp hscale).comp hpos_i)
      (snd (encPair encRootSum encUnary) encUnary) 0
  have hc_val : ComputableInPolyTime
      (fun q : (RootSumInstance × ℕ) × ℕ ↦
        (1 - γ) * ((paddedGreedyEntry p
          ((q.1.1.numbers.filter fun a ↦ decide (0 < a)).getD q.1.2 0) q.2 : ℚ) ^ (p - 1)))
      (encPair (encPair encRootSum encUnary) encUnary) encRat :=
    rat_mul' (const (1 - γ)) (rat_pow' (rat_natCast.comp hpadded_u) (const (p - 1)))
  have hpair_c : ComputableInPolyTime
      (fun q : (RootSumInstance × ℕ) × ℕ ↦
        let c : ℚ := (1 - γ) * ((paddedGreedyEntry p
          ((q.1.1.numbers.filter fun a ↦ decide (0 < a)).getD q.1.2 0) q.2 : ℚ) ^ (p - 1))
        [c, -c])
      (encPair (encPair encRootSum encUnary) encUnary) (encList encRat) :=
    hc_val.cons' ((rat_neg' hc_val).cons' (const []))
  have hcosts_inner : ComputableInPolyTime
      (fun r : RootSumInstance × ℕ ↦
        (List.range (gadgetMStar p (r.1.numbers.filter fun a ↦ decide (0 < a)))).flatMap fun k ↦
          let c : ℚ := (1 - γ) * ((paddedGreedyEntry p
            ((r.1.numbers.filter fun a ↦ decide (0 < a)).getD r.2 0) k : ℚ) ^ (p - 1))
          [c, -c])
      (encPair encRootSum encUnary) (encList encRat) :=
    flatMapWithInput (range.comp (hM.comp (fst encRootSum encUnary))) hpair_c
  have hcosts : ComputableInPolyTime
      (fun x : RootSumInstance ↦
        (buildGadgetInstance p γ
          (x.numbers.filter fun a ↦ decide (0 < a)) x.threshold).costs)
      encRootSum (encList encRat) :=
    listAppend'
      (listAppend' (const [0]) (replicate hn (const (0 : ℚ))))
      (flatMapWithInput (range.comp hn) hcosts_inner)
  -- Successor lists of `buildGadgetInstance`
  have hsucc0 : ComputableInPolyTime
      (fun x : RootSumInstance ↦
        [(List.range (x.numbers.filter fun a ↦ decide (0 < a)).length).map (1 + ·)])
      encRootSum (encList (encList encNat)) :=
    (mapWithInput (range.comp hn)
      (unary_to_binary.comp (unary_add' (const 1) (snd encRootSum encUnary)))).cons' (const [])
  have hsucc_tr : ComputableInPolyTime
      (fun x : RootSumInstance ↦
        let n := (x.numbers.filter fun a ↦ decide (0 < a)).length
        let M := gadgetMStar p (x.numbers.filter fun a ↦ decide (0 < a))
        (List.range n).map fun i ↦
          (List.range (2 * M)).map fun j ↦ 1 + n + 2 * i * M + j)
      encRootSum (encList (encList encNat)) := by
    refine mapWithInput (range.comp hn) ?_
    refine mapWithInput (range.comp (unary_mul' (const 2) (hM.comp (fst encRootSum encUnary)))) ?_
    have hn' := hn.comp (fst (encPair encRootSum encUnary) encUnary).fst'
    have hM' := hM.comp (fst (encPair encRootSum encUnary) encUnary).fst'
    have hi' := (fst (encPair encRootSum encUnary) encUnary).snd'
    have hj' := snd (encPair encRootSum encUnary) encUnary
    have hidx_u := unary_add'
      (unary_add' (unary_add' (const 1) hn') (unary_mul' (unary_mul' (const 2) hi') hM')) hj'
    exact unary_to_binary.comp hidx_u
  have hsucc_abs : ComputableInPolyTime
      (fun x : RootSumInstance ↦
        let n := (x.numbers.filter fun a ↦ decide (0 < a)).length
        let M := gadgetMStar p (x.numbers.filter fun a ↦ decide (0 < a))
        (List.range (2 * n * M)).map fun r ↦ [1 + n + r])
      encRootSum (encList (encList encNat)) := by
    refine mapWithInput (range.comp h2nM) ?_
    exact (unary_to_binary.comp
      (unary_add' (unary_add' (const 1) (hn.comp (fst encRootSum encUnary)))
        (snd encRootSum encUnary))).cons' (const [])
  have hsuccs : ComputableInPolyTime
      (fun x : RootSumInstance ↦
        (buildGadgetInstance p γ
          (x.numbers.filter fun a ↦ decide (0 < a)) x.threshold).succs)
      encRootSum (encList (encList encNat)) :=
    listAppend' (listAppend' hsucc0 hsucc_tr) hsucc_abs
  -- Nominal rows of `buildGadgetInstance`
  have h1_div_n : ComputableInPolyTime
      (fun x : RootSumInstance ↦
        (1 : ℚ) / (((x.numbers.filter fun a ↦ decide (0 < a)).length : ℕ) : ℚ))
      encRootSum encRat :=
    rat_div' (const 1) (rat_natCast.comp (unary_to_binary.comp hn))
  have h1_div_2M : ComputableInPolyTime
      (fun x : RootSumInstance ↦
        (1 : ℚ) / (2 * ((gadgetMStar p (x.numbers.filter fun a ↦ decide (0 < a)) : ℕ) : ℚ)))
      encRootSum encRat :=
    rat_div' (const 1) (rat_mul' (const 2) (rat_natCast.comp (unary_to_binary.comp hM)))
  have hrow0 : ComputableInPolyTime
      (fun x : RootSumInstance ↦
        let n := (x.numbers.filter fun a ↦ decide (0 < a)).length
        let M := gadgetMStar p (x.numbers.filter fun a ↦ decide (0 < a))
        [(List.range (1 + n + 2 * n * M)).map fun t ↦
          if decide (1 ≤ t ∧ t < 1 + n) then (1 : ℚ) / (n : ℚ) else 0])
      encRootSum (encList (encList encRat)) := by
    refine (mapWithInput (range.comp hN_unary) ?_).cons' (const [])
    have hn' := hn.comp (fst encRootSum encUnary)
    have ht' := snd encRootSum encUnary
    have hcond := bool_and.comp
      ((unary_le' (const 1) ht').prod (unary_lt' ht' (unary_add' (const 1) hn')))
    have hcond' : ComputableInPolyTime
        (fun r : RootSumInstance × ℕ ↦
          decide (1 ≤ r.2 ∧ r.2 < 1 + (r.1.numbers.filter fun a ↦ decide (0 < a)).length))
        (encPair encRootSum encUnary) encBool :=
      hcond.of_enc_eq fun _ ↦ congrArg encBool (by simp)
    exact hcond'.ite' (h1_div_n.comp (fst encRootSum encUnary)) (const 0)
  have hrows_tr : ComputableInPolyTime
      (fun x : RootSumInstance ↦
        let n := (x.numbers.filter fun a ↦ decide (0 < a)).length
        let M := gadgetMStar p (x.numbers.filter fun a ↦ decide (0 < a))
        (List.range n).map fun i ↦
          (List.range (1 + n + 2 * n * M)).map fun t ↦
            if decide (1 + n + 2 * i * M ≤ t ∧ t < 1 + n + 2 * (i + 1) * M) then
              (1 : ℚ) / (2 * (M : ℚ))
            else 0)
      encRootSum (encList (encList encRat)) := by
    refine mapWithInput (range.comp hn) ?_
    refine mapWithInput (range.comp (hN_unary.comp (fst encRootSum encUnary))) ?_
    have hn' := hn.comp (fst (encPair encRootSum encUnary) encUnary).fst'
    have hM' := hM.comp (fst (encPair encRootSum encUnary) encUnary).fst'
    have hi' := (fst (encPair encRootSum encUnary) encUnary).snd'
    have ht' := snd (encPair encRootSum encUnary) encUnary
    have hlo := unary_add' (unary_add' (const 1) hn')
      (unary_mul' (unary_mul' (const 2) hi') hM')
    have hhi := unary_add' (unary_add' (const 1) hn')
      (unary_mul' (unary_mul' (const 2) (unary_add' hi' (const 1))) hM')
    have hcond := bool_and.comp ((unary_le' hlo ht').prod (unary_lt' ht' hhi))
    have hcond' : ComputableInPolyTime
        (fun q : (RootSumInstance × ℕ) × ℕ ↦
          decide
            (1 + (q.1.1.numbers.filter fun a ↦ decide (0 < a)).length +
                2 * q.1.2 * gadgetMStar p (q.1.1.numbers.filter fun a ↦ decide (0 < a)) ≤ q.2 ∧
              q.2 < 1 + (q.1.1.numbers.filter fun a ↦ decide (0 < a)).length +
                2 * (q.1.2 + 1) * gadgetMStar p (q.1.1.numbers.filter fun a ↦ decide (0 < a))))
        (encPair (encPair encRootSum encUnary) encUnary) encBool :=
      hcond.of_enc_eq fun _ ↦ congrArg encBool (by simp)
    exact hcond'.ite'
      (h1_div_2M.comp (fst (encPair encRootSum encUnary) encUnary).fst') (const 0)
  have hrows_abs : ComputableInPolyTime
      (fun x : RootSumInstance ↦
        let n := (x.numbers.filter fun a ↦ decide (0 < a)).length
        let M := gadgetMStar p (x.numbers.filter fun a ↦ decide (0 < a))
        (List.range (2 * n * M)).map fun r ↦
          (List.range (1 + n + 2 * n * M)).map fun t ↦
            if decide (t = 1 + n + r) then (1 : ℚ) else 0)
      encRootSum (encList (encList encRat)) := by
    refine mapWithInput (range.comp h2nM) ?_
    refine mapWithInput (range.comp (hN_unary.comp (fst encRootSum encUnary))) ?_
    have hn' := hn.comp (fst (encPair encRootSum encUnary) encUnary).fst'
    have hr' := (fst (encPair encRootSum encUnary) encUnary).snd'
    have ht' := snd (encPair encRootSum encUnary) encUnary
    have htarget := unary_add' (unary_add' (const 1) hn') hr'
    have heq_b : ComputableInPolyTime
        (fun q : (RootSumInstance × ℕ) × ℕ ↦
          decide (q.2 = 1 + (q.1.1.numbers.filter fun a ↦ decide (0 < a)).length + q.1.2))
        (encPair (encPair encRootSum encUnary) encUnary) encBool :=
      ht'.decide_eq' htarget
    exact heq_b.ite' (const 1) (const 0)
  have hnominal : ComputableInPolyTime
      (fun x : RootSumInstance ↦
        (buildGadgetInstance p γ
          (x.numbers.filter fun a ↦ decide (0 < a)) x.threshold).nominal)
      encRootSum (encList (encList encRat)) :=
    listAppend' (listAppend' hrow0 hrows_tr) hrows_abs
  have hradii : ComputableInPolyTime
      (fun x : RootSumInstance ↦
        (buildGadgetInstance p γ
          (x.numbers.filter fun a ↦ decide (0 < a)) x.threshold).radii)
      encRootSum (encList encRat) :=
    listAppend'
      (listAppend' (const [0]) (replicate hn h1_div_2M))
      (replicate h2nM (const 0))
  have hthresh : ComputableInPolyTime
      (fun x : RootSumInstance ↦
        (buildGadgetInstance p γ
          (x.numbers.filter fun a ↦ decide (0 < a)) x.threshold).threshold)
      encRootSum encRat := by
    have hK : ComputableInPolyTime
        (fun x : RootSumInstance ↦ ((2 ^ (p - 1) * x.threshold : ℕ) : ℚ))
        encRootSum encRat :=
      rat_natCast.comp (binary_mul' (const (2 ^ (p - 1))) (encRootSum_threshold_polyTime id'))
    exact rat_div'
      (rat_mul' (rat_mul' (const (γ ^ 2)) h1_div_2M) hK)
      (rat_natCast.comp (unary_to_binary.comp hn))
  have hbuild : ComputableInPolyTime
      (fun x : RootSumInstance ↦
        buildGadgetInstance p γ (x.numbers.filter fun a ↦ decide (0 < a)) x.threshold)
      encRootSum encDiscRMCLp :=
    encDiscRMCLp_mk_polyTime hN_bin hcosts hsuccs hnominal hradii (const 0) hthresh
  have hempty : ComputableInPolyTime
      (fun x : RootSumInstance ↦ emptyGadgetInstance x.threshold)
      encRootSum encDiscRMCLp :=
    encDiscRMCLp_mk_polyTime (const 1) (const [0]) (const [[0]]) (const [[1]]) (const [0])
      (const 0) (rat_natCast.comp (encRootSum_threshold_polyTime id'))
  exact ((listIsEmpty' encNat).comp hpos).ite hempty hbuild

/-! ### Reduction Correctness and Theorem 3 (Item 1: `$p$-ROOT-SUM`-Hardness) -/

/-- Correctness of `pqRootSumToDiscRMCLp` (`appendix_theorem3.tex`, lines 300–333):
for `p > 1` and `γ ∈ (0, 1)`, `x ∈ PQRootSum p (p - 1)` iff
`pqRootSumToDiscRMCLp p γ x ∈ DiscRMCLp p γ`. -/
theorem pqRootSumToDiscRMCLp_mem_iff {p : ℕ} (hp : 1 < p) {γ : ℚ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (x : RootSumInstance) :
    x ∈ PQRootSum p (p - 1) ↔ pqRootSumToDiscRMCLp p γ x ∈ DiscRMCLp p γ := by
  have hγ₀_r : (0 : ℝ) < (γ : ℝ) := by exact_mod_cast hγ₀
  have hγ₁_r : (γ : ℝ) < 1 := by exact_mod_cast hγ₁
  have hp_pos : (0 : ℝ) < (p : ℝ) := by positivity
  have hpm1_cast : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by rw [Nat.cast_sub hp.le]; simp
  have hexp_ne : (((p - 1 : ℕ) : ℝ) / (p : ℝ)) ≠ 0 := by
    rw [hpm1_cast]
    have : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp
    exact div_ne_zero (by linarith) hp_pos.ne'
  rw [mem_PQRootSum_iff, ← realPowListSum_filter_pos hexp_ne x.numbers]
  set pos := x.numbers.filter fun a ↦ decide (0 < a)
  by_cases hemp : pos = []
  · rw [pqRootSumToDiscRMCLp_of_filter_eq_nil p γ hemp, hemp, realPowListSum_nil,
      mem_DiscRMCLp_iff]
    have hv : (emptyGadgetInstance x.threshold).IsValid := emptyGadgetInstance_isValid x.threshold
    constructor
    · intro hle
      refine ⟨hv, hγ₀_r.le, hγ₁_r, ?_⟩
      rw [emptyGadgetInstance_optimalValue_zero hp.le x.threshold hv hγ₀_r.le hγ₁_r,
        emptyGadgetInstance_threshold, Rat.cast_natCast]
      exact hle
    · rintro ⟨hv', hγ₀', hγ₁', hle⟩
      rwa [emptyGadgetInstance_optimalValue_zero hp.le x.threshold hv' hγ₀' hγ₁',
        emptyGadgetInstance_threshold, Rat.cast_natCast] at hle
  · rw [pqRootSumToDiscRMCLp_of_filter_ne_nil p γ hemp, mem_DiscRMCLp_iff]
    have hv := buildGadgetInstance_isValid p γ hemp x.threshold
    set G := buildGadgetInstance p γ pos x.threshold
    set M_rmc := G.toRMC p hv
    have hn_pos : 0 < pos.length := List.length_pos_iff.mpr hemp
    set M := gadgetMStar p pos
    have hM_pos : 0 < M := one_le_gadgetMStar p pos
    set δ : ℝ := (1 : ℝ) / (2 * (M : ℝ))
    have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
    have hv_s0 : M_rmc.optimalValue hγ₀_r.le hγ₁_r ⟨0, hv.query_lt⟩ =
        ((γ : ℝ) ^ 2 * δ / (pos.length : ℝ)) *
          ∑ i : Fin pos.length,
            (((2 ^ p * pos[i.1] : ℕ) : ℝ)) ^ (((p : ℝ) - 1) / (p : ℝ)) := by
      have hfp := congr_fun (M_rmc.toRobustMarkovChain.bellmanOp_optimalValue hγ₀_r.le hγ₁_r)
        ⟨0, hv.query_lt⟩
      change M_rmc.cost ⟨0, hv.query_lt⟩ +
        (γ : ℝ) * worstCaseExpect (M_rmc.uncertainty ⟨0, hv.query_lt⟩)
          (M_rmc.optimalValue hγ₀_r.le hγ₁_r) =
        M_rmc.optimalValue hγ₀_r.le hγ₁_r ⟨0, hv.query_lt⟩ at hfp
      have hcost0 : M_rmc.cost ⟨0, hv.query_lt⟩ = 0 := by
        have hc : M_rmc.cost ⟨0, hv.query_lt⟩ = ((G.costs.getD 0 0 : ℚ) : ℝ) := rfl
        rw [hc, (gadget_costs_getD p γ pos x.threshold).1, Rat.cast_zero]
      have hrad0 : G.realRadius ⟨0, hv.query_lt⟩ = 0 := by
        rw [G.realRadius_eq_ratCast, (gadget_radii_getD p γ pos x.threshold).1, Rat.cast_zero]
      obtain ⟨μ_max, hμ_mem, hμ_eq, -⟩ := exists_mem_worstCaseExpect
        (M_rmc.uncertainty_compact ⟨0, hv.query_lt⟩)
        (M_rmc.uncertainty_nonempty ⟨0, hv.query_lt⟩) (M_rmc.optimalValue hγ₀_r.le hγ₁_r)
      have hμ_eq_nom : ∀ t, μ_max t = G.realNominal ⟨0, hv.query_lt⟩ t := by
        rw [G.toRMC_uncertainty_eq hp.le hv ⟨0, hv.query_lt⟩,
          mem_lpBallSet_iff_sum_pow_le hp.le (le_of_eq hrad0.symm), hrad0,
          zero_pow (by omega)] at hμ_mem
        intro t
        by_cases ht : t ∈ G.succFinset ⟨0, hv.query_lt⟩
        · have hs0 := (sum_eq_zero_iff_of_nonneg fun u _ ↦ pow_nonneg (abs_nonneg _) p).mp
            (le_antisymm hμ_mem.2 (sum_nonneg fun u _ ↦ pow_nonneg (abs_nonneg _) p)) t ht
          exact sub_eq_zero.mp (abs_eq_zero.mp (eq_zero_of_pow_eq_zero hs0))
        · rw [hμ_mem.1.2 t ht, (G.realNominal_mem_simplexOnSucc hv ⟨0, hv.query_lt⟩).2 t ht]
      have hdot0 : μ_max ⬝ᵥ M_rmc.optimalValue hγ₀_r.le hγ₁_r =
          (1 / (pos.length : ℝ)) *
            ∑ i : Fin pos.length,
              M_rmc.optimalValue hγ₀_r.le hγ₁_r (gadgetTrans p γ pos x.threshold i) := by
        change ∑ t : Fin G.numStates, μ_max t * M_rmc.optimalValue hγ₀_r.le hγ₁_r t = _
        simp_rw [hμ_eq_nom]
        let trEmb : Fin pos.length ↪ Fin G.numStates :=
          ⟨fun i ↦ gadgetTrans p γ pos x.threshold i, fun a b h ↦ by
            have hv' := congr_arg Fin.val h
            rw [gadgetTrans_val, gadgetTrans_val] at hv'
            exact Fin.ext (by omega)⟩
        have hnom0 : ∀ t : Fin G.numStates,
            G.realNominal ⟨0, hv.query_lt⟩ t =
              if t ∈ univ.map trEmb then 1 / (pos.length : ℝ) else 0 := by
          intro t
          rw [G.realNominal_eq_ratCast, (gadget_nominal_getD p γ pos x.threshold).1,
            List.getD_eq_getElem _ 0 (by simp only [List.length_map, List.length_range]; exact t.2),
            List.getElem_map, List.getElem_range]
          have htrEmb_val : ∀ i : Fin pos.length, (trEmb i).1 = 1 + i.1 :=
            fun i ↦ gadgetTrans_val p γ pos x.threshold i
          have hmem_tr : t ∈ univ.map trEmb ↔ 1 ≤ t.1 ∧ t.1 < 1 + pos.length := by
            rw [mem_map]
            constructor
            · rintro ⟨i, -, rfl⟩
              rw [htrEmb_val i]
              exact ⟨by omega, by have := i.2; omega⟩
            · rintro ⟨h1, h2⟩
              refine ⟨⟨t.1 - 1, by omega⟩, mem_univ _, ?_⟩
              ext
              rw [htrEmb_val]
              dsimp only
              omega
          by_cases hm : t ∈ univ.map trEmb
          · have hcond := hmem_tr.mp hm
            rw [ite_eq_left hm, ite_eq_left (decide_eq_true hcond)]
            push_cast; rfl
          · have hcond := mt hmem_tr.mpr hm
            rw [ite_eq_right hm, ite_eq_right (by simpa using hcond)]
            exact Rat.cast_zero
        simp_rw [hnom0, ite_mul, zero_mul]
        rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_map, ← mul_sum]
        rfl
      have htr_val : ∀ i : Fin pos.length,
          M_rmc.optimalValue hγ₀_r.le hγ₁_r (gadgetTrans p γ pos x.threshold i) =
            (γ : ℝ) * δ * (((2 ^ p * pos[i.1] : ℕ) : ℝ)) ^ (((p : ℝ) - 1) / (p : ℝ)) := by
        intro i
        rw [lem_holder_lp hp (hγ₀ := hγ₀_r.le) hγ₁_r hemp x.threshold i,
          lem_reward_norm_q hp (hγ₀ := hγ₀_r.le) hγ₁_r hemp x.threshold i]
      rw [hcost0, zero_add, ← hμ_eq, hdot0] at hfp
      simp_rw [htr_val, ← mul_sum] at hfp
      rw [← hfp]
      ring
    have hsum_scale :
        ∑ i : Fin pos.length, (((2 ^ p * pos[i.1] : ℕ) : ℝ)) ^ (((p : ℝ) - 1) / (p : ℝ)) =
          ((2 : ℝ) ^ (p - 1)) * realPowListSum (((p - 1 : ℕ) : ℝ) / (p : ℝ)) pos := by
      have h2p_rpow : ((2 ^ p : ℕ) : ℝ) ^ (((p : ℝ) - 1) / (p : ℝ)) = (2 : ℝ) ^ (p - 1) := by
        rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 p,
          ← Real.rpow_mul (by norm_num), mul_div_cancel₀ _ hp_pos.ne', ← hpm1_cast,
          Real.rpow_natCast]
      have hterm : ∀ i : Fin pos.length,
          (((2 ^ p * pos[i.1] : ℕ) : ℝ)) ^ (((p : ℝ) - 1) / (p : ℝ)) =
            ((2 : ℝ) ^ (p - 1)) * (pos[i.1] : ℝ) ^ (((p - 1 : ℕ) : ℝ) / (p : ℝ)) := by
        intro i
        rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), h2p_rpow, hpm1_cast]
      simp_rw [hterm, ← mul_sum]
      congr 1
      have hlist_sum : ∀ l : List ℕ,
          ∑ i : Fin l.length, (l[i.1] : ℝ) ^ (((p - 1 : ℕ) : ℝ) / (p : ℝ)) =
            realPowListSum (((p - 1 : ℕ) : ℝ) / (p : ℝ)) l := by
        intro l
        induction l with
        | nil => simp [realPowListSum_nil]
        | cons a t ih =>
          dsimp only [List.length_cons]
          rw [Fin.sum_univ_succ, realPowListSum_cons]
          simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
          rw [ih]
      exact hlist_sum pos
    have hthresh_eq : (G.threshold : ℝ) =
        ((γ : ℝ) ^ 2 * δ / (pos.length : ℝ)) * (((2 : ℝ) ^ (p - 1)) * (x.threshold : ℝ)) := by
      rw [buildGadgetInstance_threshold]
      dsimp only [δ, M]
      push_cast
      ring
    have hpos_fac : 0 < ((γ : ℝ) ^ 2 * δ / (pos.length : ℝ)) * ((2 : ℝ) ^ (p - 1)) := by
      positivity
    constructor
    · intro hle
      refine ⟨hv, hγ₀_r.le, hγ₁_r, ?_⟩
      change (G.threshold : ℝ) ≤ M_rmc.optimalValue hγ₀_r.le hγ₁_r ⟨0, hv.query_lt⟩
      rw [hv_s0, hsum_scale, hthresh_eq]
      have hm := mul_le_mul_of_nonneg_left hle hpos_fac.le
      linarith
    · rintro ⟨hv', hγ₀', hγ₁', hle⟩
      have hq_eq : (⟨G.queryState, hv'.query_lt⟩ : Fin G.numStates) = ⟨0, hv.query_lt⟩ := rfl
      have heq_opt : (G.toRMC p hv').optimalValue hγ₀' hγ₁' ⟨G.queryState, hv'.query_lt⟩ =
          M_rmc.optimalValue hγ₀_r.le hγ₁_r ⟨0, hv.query_lt⟩ := by
        rw [hq_eq]
      rw [heq_opt, hv_s0, hsum_scale, hthresh_eq] at hle
      have hle' :
          (((γ : ℝ) ^ 2 * δ / (pos.length : ℝ)) * ((2 : ℝ) ^ (p - 1))) * (x.threshold : ℝ) ≤
          (((γ : ℝ) ^ 2 * δ / (pos.length : ℝ)) * ((2 : ℝ) ^ (p - 1))) *
            realPowListSum (((p - 1 : ℕ) : ℝ) / (p : ℝ)) pos := by linarith
      exact le_of_mul_le_mul_left hle' hpos_fac

/-- Polynomial-time many-one reduction from `PRootSum p` to `DiscRMCLp p γ`
(`p > 1`, `γ ∈ (0, 1)`). -/
theorem polyTimeReducible_PRootSum_DiscRMCLp {p : ℕ} (hp : 1 < p) {γ : ℚ}
    (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    PolyTimeReducible encRootSum encDiscRMCLp (PRootSum p) (DiscRMCLp p γ) := by
  have hcop : Nat.Coprime p (p - 1) := by
    have hsub : p = (p - 1) + 1 := by omega
    rw [hsub]
    exact (Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (p - 1))).symm
  have h1 : PolyTimeReducible encRootSum encRootSum (PRootSum p) (PQRootSum p (p - 1)) :=
    (lem_p_pq_complexity hp.le (by omega : 1 ≤ p - 1) hcop).1
  have h2 : PolyTimeReducible encRootSum encDiscRMCLp (PQRootSum p (p - 1)) (DiscRMCLp p γ) :=
    ⟨pqRootSumToDiscRMCLp p γ, computableInPolyTime_pqRootSumToDiscRMCLp hp.le γ,
      pqRootSumToDiscRMCLp_mem_iff hp hγ₀ hγ₁⟩
  exact h1.trans h2

/-- **Theorem 3, Item 1 (`thm:lp-comp-class` — `$p$-ROOT-SUM`-hardness)**
(`results.tex`, lines 146–151; `appendix_theorem3.tex`, lines 300–333):
for every integer `p > 1` and constant discount factor `γ ∈ (0, 1)`, the decision version of
Problem `DiscRMC` with $L_p$ uncertainty sets (`DiscRMCLp p γ`) is `$p$-ROOT-SUM`-hard. -/
theorem thm_lp_comp_class_hard {p : ℕ} (hp : 1 < p) {γ : ℚ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) :
    PolyTimeHard (@PRootSumClass p) encDiscRMCLp (DiscRMCLp p γ) := by
  intro α enc L hL
  exact hL.trans (polyTimeReducible_PRootSum_DiscRMCLp hp hγ₀ hγ₁)

end Papers.arxiv_2605_07459
