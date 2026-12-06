module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Dépernet, Engel Lefaucheux,
   "Execution-Time Opacity in (Controllable) Timed Automata is Hard", arXiv:2610.15478,
   https://arxiv.org/abs/2610.15478, DOI: https://doi.org/10.4204/EPTCS.454.7. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_15478.ComplexityUtils
public import Papers.arxiv_2610_15478.RegExpSq
import Cslib.Computability.Machines.Turing.MultiTape.ConfigBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2610_15478.TMHistory

/-!
# EXPSPACE-Hardness of Regular Expression Non-Universality with Squaring

This module proves the Stockmeyer–Meyer (1973) `EXPSPACE`-hardness theorem for non-universality of
compact DNF regular expressions with binary-encoded fixed-length wildcards:

- `regExpDNFNonUniversal_EXPSPACEHard`: `EXPSPACEHard encRegExpDNF RegExpDNFNonUniversal`.

It builds on the broadcasted-summary TM history encoding and local-window transition semantics in
`Papers.arxiv_2610_15478.TMHistory`.
-/

open Cslib Cslib.Complexity Turing Turing.MultiTapeTM

public section

namespace Papers.arxiv_2610_15478

/-! ### Part 1: Soundness and Completeness of `invalidHistRegex` -/

/-- **Core correctness theorem**: `invalidHistRegex tm eCell c1 c2 k0 input` is non-universal iff
`tm` halts on `input` with output `[true]` (assuming `tm` decides `input` in space
`c1 * 2 ^ (n ^ k0) + c2`). -/
private theorem invalidHistRegex_nonUniversal_iff {k F : ℕ} {State : Type} [DecidableEq State]
    (tm : MultiTapeTM k Bool State) (eCell : TMCell k State ≃ Fin F)
    (c1 c2 k0 : ℕ) (input : List Bool) {tBound : ℕ} {b : Bool}
    (hcomp : tm.ComputesInTimeAndSpace input [b] tBound (c1 * 2 ^ (input.length ^ k0) + c2)) :
    invalidHistRegex tm eCell c1 c2 k0 input ∈ RegExpDNFNonUniversal ↔ b = true := by
  set S := 2 ^ histExp c1 c2 k0 input.length
  set L := 2 * S
  have hSp : (c1 * 2 ^ (input.length ^ k0) + c2) + 1 < S :=
    space_lt_two_pow_histExp c1 c2 k0 input.length
  have hIn : input.length + 2 < S := input_add_two_lt_two_pow_histExp c1 c2 k0 input.length
  have hS_ge : 2 ≤ S := by omega
  have hL_ge : 4 ≤ L := by omega
  have hhead_all : ∀ r : ℕ, ∀ i : Fin k,
      ((tm.runFrom (tm.initCfg input) r).workTapePos i).natAbs + 1 < S := by
    intro r i
    let p := MultiTapeNTM.ComputationPath.ofDeterministic tm input r
    have hfit := p.storage_fitsIn
    have hsp : p.space ≤ c1 * 2 ^ (input.length ^ k0) + c2 := hcomp.2.2 p
    have hle1 : (p.last.workTapePos i).natAbs ≤ p.spaceUsedByTape i := hfit.1 i
    have hle2 : p.spaceUsedByTape i ≤ p.space :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hlast : p.last = tm.runFrom (tm.initCfg input) r := rfl
    rw [hlast] at hle1
    omega
  constructor
  · -- (→) A word `w ∉ L(invalidHistRegex)` encodes a valid accepting history, so `b = true`.
    rintro ⟨w, hw_al, hw_nm⟩
    change ∀ b ∈ w, b < F + 1 at hw_al
    have hnoB : ∀ B ∈ (invalidHistRegex tm eCell c1 c2 k0 input).branches,
        ¬ branchMatches (F + 1) B w := fun B hB hm ↦ hw_nm ⟨B, hB, hm⟩
    have hnoFmt : ∀ B ∈ fmtBranches L, ¬ branchMatches (F + 1) B w :=
      fun B hB ↦ hnoB B (by simp [invalidHistRegex_def, S, L, hB])
    have hnoInit : ∀ B ∈ initBranches tm eCell S input, ¬ branchMatches (F + 1) B w :=
      fun B hB ↦ hnoB B (by simp [invalidHistRegex_def, S, hB])
    have hnoCell : ∀ B ∈ badCellBranches eCell, ¬ branchMatches (F + 1) B w :=
      fun B hB ↦ hnoB B (by simp [invalidHistRegex_def, hB])
    have hnoAdj : ∀ B ∈ badAdjBranches eCell, ¬ branchMatches (F + 1) B w :=
      fun B hB ↦ hnoB B (by simp [invalidHistRegex_def, hB])
    have hnoFin : ∀ B ∈ badFinalBranches eCell, ¬ branchMatches (F + 1) B w :=
      fun B hB ↦ hnoB B (by simp [invalidHistRegex_def, hB])
    have hnoStep : ∀ B ∈ badStepBranches tm eCell L, ¬ branchMatches (F + 1) B w :=
      fun B hB ↦ hnoB B (by simp [invalidHistRegex_def, S, L, hB])
    obtain ⟨R, hw_len, hw_zero⟩ := format_blocks_of_no_fmt (by omega) (by omega) hw_al hnoFmt
    have hrow_lt : ∀ r ≤ R, ∀ j < L, r * (L + 1) + 1 + j < w.length := by
      intro r hr j hj
      have hle : r * (L + 1) + (L + 1) ≤ (R + 1) * (L + 1) := by
        rw [← Nat.add_one_mul]; exact Nat.mul_le_mul_right _ (by omega)
      omega
    have hcell_ne0 : ∀ (r : ℕ) (hr : r ≤ R) (j : ℕ) (hj : j < L),
        w[r * (L + 1) + 1 + j]'(hrow_lt r hr j hj) ≠ 0 := by
      intro r hr j hj h0
      have hdvd : (L + 1) ∣ r * (L + 1) + 1 + j := (hw_zero _ (hrow_lt r hr j hj)).mp h0
      have hdvd' : (L + 1) ∣ 1 + j := by
        have h1 : (L + 1) ∣ r * (L + 1) := dvd_mul_left (L + 1) r
        have h2 : r * (L + 1) + 1 + j = r * (L + 1) + (1 + j) := by omega
        rw [h2] at hdvd; exact (Nat.dvd_add_right h1).mp hdvd
      have hle := Nat.le_of_dvd (by omega) hdvd'
      omega
    let cellAt (r : ℕ) (hr : r ≤ R) (j : Fin L) : TMCell k State :=
      eCell.symm ⟨w[r * (L + 1) + 1 + j.val]'(hrow_lt r hr j.val j.isLt) - 1, by
        have hlt := hw_al _ (List.getElem_mem (hrow_lt r hr j.val j.isLt))
        have hne := hcell_ne0 r hr j.val j.isLt
        omega⟩
    have hcellCode : ∀ r (hr : r ≤ R) (j : Fin L),
        cellCode eCell (cellAt r hr j) =
          w[r * (L + 1) + 1 + j.val]'(hrow_lt r hr j.val j.isLt) := by
      intro r hr j
      have hne := hcell_ne0 r hr j.val j.isLt
      simp [cellAt, cellCode_def]; omega
    have hcons : ∀ r (hr : r ≤ R) (j : Fin L), (cellAt r hr j).consistent = true := by
      intro r hr j
      by_contra hne
      have hf : (cellAt r hr j).consistent = false := Bool.eq_false_iff.mpr hne
      let i : Fin F := eCell (cellAt r hr j)
      have hmem : [.anyStar, .char (1 + i.val), .anyStar] ∈ badCellBranches eCell := by
        simp only [badCellBranches_def, List.mem_filterMap, List.mem_finRange, true_and]
        exact ⟨i, by simp [i, hf]⟩
      apply hnoCell _ hmem
      rw [branchMatches_star_char_star hw_al (by omega)]
      exact ⟨r * (L + 1) + 1 + j.val, hrow_lt r hr j.val j.isLt, (hcellCode r hr j).symm⟩
    have hsum_adj : ∀ r (hr : r ≤ R) (j : ℕ) (hj : j + 1 < L),
        (cellAt r hr ⟨j, by omega⟩).summary = (cellAt r hr ⟨j + 1, hj⟩).summary := by
      intro r hr j hj
      by_contra hne
      let i₁ : Fin F := eCell (cellAt r hr ⟨j, by omega⟩)
      let i₂ : Fin F := eCell (cellAt r hr ⟨j + 1, hj⟩)
      have hmem : [.anyStar, .char (1 + i₁.val), .char (1 + i₂.val), .anyStar] ∈
          badAdjBranches eCell := by
        simp only [badAdjBranches_def, List.mem_flatMap, List.mem_filterMap, List.mem_finRange,
          true_and]
        exact ⟨i₁, i₂, by simp [i₁, i₂, hne]⟩
      apply hnoAdj _ hmem
      rw [branchMatches_star_char2_star hw_al (by omega) (by omega)]
      exact ⟨r * (L + 1) + 1 + j, by have := hrow_lt r hr (j + 1) hj; omega,
        by simpa [i₁, cellCode_def] using (hcellCode r hr ⟨j, by omega⟩).symm,
        by simpa [Nat.add_assoc, i₂, cellCode_def] using (hcellCode r hr ⟨j + 1, hj⟩).symm⟩
    have hsum_row : ∀ r (hr : r ≤ R) (j₁ j₂ : Fin L),
        (cellAt r hr j₁).summary = (cellAt r hr j₂).summary := by
      have h0 : ∀ r (hr : r ≤ R) (j : ℕ) (hj : j < L),
          (cellAt r hr ⟨j, hj⟩).summary = (cellAt r hr ⟨0, by omega⟩).summary := by
        intro r hr j
        induction j with
        | zero => intro _; rfl
        | succ j ih =>
          intro hj
          exact (hsum_adj r hr j hj).symm.trans (ih (by omega))
      intro r hr j₁ j₂
      exact (h0 r hr j₁.val j₁.isLt).trans (h0 r hr j₂.val j₂.isLt).symm
    have hrow0 : ∀ j : Fin L, cellAt 0 (Nat.zero_le R) j = cfgCell S (tm.initCfg input) j.val := by
      intro j
      have hj_w : 1 + j.val < w.length := by simpa using hrow_lt 0 (Nat.zero_le R) j.val j.isLt
      apply cellCode_inj eCell
      rw [hcellCode 0 (Nat.zero_le R) j, cfgCell_init_eq tm input hIn j.val]
      simp only [zero_mul, zero_add]
      by_cases hj0 : j.val = 0
      · rw [dite_eq_left hj0]
        by_contra hne
        have hmem : [.anyPow 1, .notChar (cellCode eCell (initCellLeft tm input.head?)),
            .anyStar] ∈ initBranches tm eCell S input := by simp [initBranches_def]
        apply hnoInit _ hmem
        rw [branchMatches_prefix_notChar_star hw_al]
        exact ⟨by omega, by simpa [hj0] using hne⟩
      · rw [dite_eq_right hj0]
        by_cases hle : j.val ≤ input.length
        · rw [dite_eq_left hle]
          by_contra hne
          let idx := j.val - 1
          have hidx_lt : idx < input.length := by omega
          have hgetD : input.getD idx false = input[idx] := by
            simp [List.getD_eq_getElem?_getD, hidx_lt]
          have hdec : decide (idx = 0) = decide (j.val = 1) := by
            by_cases h1 : j.val = 1 <;> simp [idx, h1, show j.val - 1 = 0 ↔ j.val = 1 by omega]
          have hmem : [.anyPow (idx + 2),
              .notChar (cellCode eCell (initCellInside tm input.head?
                (input.getD idx false) (decide (idx = 0)))), .anyStar] ∈
              initBranches tm eCell S input := by
            simp only [initBranches_def, List.mem_append, List.mem_map, List.mem_range]
            exact Or.inr ⟨idx, hidx_lt, rfl⟩
          apply hnoInit _ hmem
          rw [branchMatches_prefix_notChar_star hw_al]
          refine ⟨by omega, ?_⟩
          rw [hgetD, hdec]
          simpa [idx, show j.val - 1 + 2 = 1 + j.val by omega] using hne
        · rw [dite_eq_right hle]
          by_cases hR : j.val = input.length + 1
          · rw [ite_eq_left hR]
            by_contra hne
            have hmem : [.anyPow (input.length + 2),
                .notChar (cellCode eCell (initCellRight tm input.head?)), .anyStar] ∈
                initBranches tm eCell S input := by simp [initBranches_def]
            apply hnoInit _ hmem
            rw [branchMatches_prefix_notChar_star hw_al]
            exact ⟨by omega, by
              simpa [hR, show 1 + (input.length + 1) = input.length + 2 by omega] using hne⟩
          · rw [ite_eq_right hR]
            by_cases hjS : j.val = S
            · rw [ite_eq_left hjS]
              by_contra hne
              have hmem : [.anyPow (S + 1),
                  .notChar (cellCode eCell (initCellOrigin tm input.head?)), .anyStar] ∈
                  initBranches tm eCell S input := by simp [initBranches_def]
              apply hnoInit _ hmem
              rw [branchMatches_prefix_notChar_star hw_al]
              exact ⟨by omega, by simpa [hjS, Nat.add_comm 1 S] using hne⟩
            · rw [ite_eq_right hjS]
              by_contra hne
              by_cases hjltS : j.val < S
              · have hmem : [.anyPow (input.length + 3), .anyLt (S - (input.length + 2)),
                    .notChar (cellCode eCell (initCellBlank tm input.head?)), .anyStar] ∈
                    initBranches tm eCell S input := by simp [initBranches_def]
                apply hnoInit _ hmem
                rw [branchMatches_range_notChar_star hw_al]
                exact ⟨j.val - (input.length + 2), by omega, by omega, by
                  simpa [show input.length + 3 + (j.val - (input.length + 2)) = 1 + j.val by omega]
                    using hne⟩
              · have hmem : [.anyPow (S + 2), .anyLt (S - 1),
                    .notChar (cellCode eCell (initCellBlank tm input.head?)), .anyStar] ∈
                    initBranches tm eCell S input := by simp [initBranches_def]
                apply hnoInit _ hmem
                rw [branchMatches_range_notChar_star hw_al]
                exact ⟨j.val - (S + 1), by omega, by omega, by
                  simpa [show S + 2 + (j.val - (S + 1)) = 1 + j.val by omega] using hne⟩
    have hrow : ∀ r (hr : r ≤ R) (j : Fin L),
        cellAt r hr j = cfgCell S (tm.runFrom (tm.initCfg input) r) j.val := by
      intro r
      induction r with
      | zero => intro _ j; exact hrow0 j
      | succ r ih =>
        intro hr j
        have hr' : r ≤ R := by omega
        have hstep_r : ∀ j' : Fin L,
            validLocalStep tm
              (if j'.val = 0 then none
                else some (cfgCell S (tm.runFrom (tm.initCfg input) r) (j'.val - 1)))
              (cfgCell S (tm.runFrom (tm.initCfg input) r) j'.val)
              (if j'.val + 1 < L then
                some (cfgCell S (tm.runFrom (tm.initCfg input) r) (j'.val + 1)) else none)
              (cellAt (r + 1) hr j') = true := by
          intro j'
          by_contra hne
          have hfv : validLocalStep tm
              (if j'.val = 0 then none
                else some (cfgCell S (tm.runFrom (tm.initCfg input) r) (j'.val - 1)))
              (cfgCell S (tm.runFrom (tm.initCfg input) r) j'.val)
              (if j'.val + 1 < L then
                some (cfgCell S (tm.runFrom (tm.initCfg input) r) (j'.val + 1)) else none)
              (cellAt (r + 1) hr j') = false := Bool.eq_false_iff.mpr hne
          let p := r * (L + 1) + j'.val
          have hmul_r : (r + 1) * (L + 1) = r * (L + 1) + L + 1 := by ring
          have hnext_lt := hrow_lt (r + 1) hr j'.val j'.isLt
          have hp3 : p + (L - 1) + 3 < w.length := by dsimp only [p]; omega
          let aL := w[p]'(by omega)
          let aM := w[p + 1]'(by omega)
          let aR := w[p + 2]'(by omega)
          let aM' := w[p + (L - 1) + 3]'hp3
          have haM : aM = cellCode eCell (cfgCell S (tm.runFrom (tm.initCfg input) r) j'.val) := by
            dsimp only [aM]; rw [← ih hr' j', hcellCode r hr' j']; congr 1; dsimp only [p]; omega
          have haM' : aM' = cellCode eCell (cellAt (r + 1) hr j') := by
            dsimp only [aM']; rw [hcellCode (r + 1) hr j']; congr 1; dsimp only [p]; omega
          have haL : decodeOptCell eCell aL =
              if j'.val = 0 then none
              else some (cfgCell S (tm.runFrom (tm.initCfg input) r) (j'.val - 1)) := by
            by_cases hj0 : j'.val = 0
            · have hz : aL = 0 := (hw_zero p (by omega)).mpr ⟨r, by simp [p, hj0, Nat.mul_comm]⟩
              simp [hj0, hz, decodeOptCell_zero]
            · rw [ite_eq_right hj0]
              have hcode : aL =
                  cellCode eCell (cfgCell S (tm.runFrom (tm.initCfg input) r) (j'.val - 1)) := by
                dsimp only [aL]
                rw [← ih hr' ⟨j'.val - 1, by omega⟩, hcellCode r hr' ⟨j'.val - 1, by omega⟩]
                congr 1; dsimp only [p]; omega
              rw [hcode, decodeOptCell_cellCode]
          have haR : decodeOptCell eCell aR =
              if j'.val + 1 < L then
                some (cfgCell S (tm.runFrom (tm.initCfg input) r) (j'.val + 1))
              else none := by
            by_cases hjR : j'.val + 1 < L
            · rw [ite_eq_left hjR]
              have hcode : aR =
                  cellCode eCell (cfgCell S (tm.runFrom (tm.initCfg input) r) (j'.val + 1)) := by
                dsimp only [aR]
                rw [← ih hr' ⟨j'.val + 1, hjR⟩, hcellCode r hr' ⟨j'.val + 1, hjR⟩]
                congr 1; dsimp only [p]; omega
              rw [hcode, decodeOptCell_cellCode]
            · have hz : aR = 0 := (hw_zero (p + 2) (by omega)).mpr
                ⟨r + 1, by dsimp [p]; nlinarith [j'.isLt]⟩
              simp [hjR, hz, decodeOptCell_zero]
          have hq_mem : (aL, aM, aR, aM') ∈ badStepQuads tm eCell := by
            simp only [badStepQuads_def, List.mem_flatMap, List.mem_filterMap, List.mem_range,
              List.mem_finRange, true_and]
            refine ⟨aL, hw_al _ (List.getElem_mem _),
              eCell (cfgCell S (tm.runFrom (tm.initCfg input) r) j'.val),
              aR, hw_al _ (List.getElem_mem _),
              eCell (cellAt (r + 1) hr j'), ?_⟩
            simp only [Equiv.symm_apply_apply, haL, haR, hfv, ↓reduceIte, Option.some.injEq,
              Prod.mk.injEq, true_and]
            exact ⟨haM.symm, haM'.symm⟩
          have hmem : [.anyStar, .char aL, .char aM, .char aR, .anyPow (L - 1), .char aM',
              .anyStar] ∈ badStepBranches tm eCell L :=
            List.mem_map.mpr ⟨(aL, aM, aR, aM'), hq_mem, rfl⟩
          apply hnoStep _ hmem
          rw [branchMatches_stepQuad hw_al (hw_al _ (List.getElem_mem _))
            (hw_al _ (List.getElem_mem _)) (hw_al _ (List.getElem_mem _))
            (hw_al _ (List.getElem_mem _))]
          exact ⟨p, hp3, rfl, rfl, rfl, rfl⟩
        have huniq := validLocalStep_unique_row tm (by omega)
          (tm.runFrom (tm.initCfg input) r) (hhead_all r) (cellAt (r + 1) hr)
          (hcons (r + 1) hr) (hsum_row (r + 1) hr) hstep_r j
        have hrf : tm.runFrom (tm.initCfg input) (r + 1) =
            tm.step (tm.runFrom (tm.initCfg input) r) := Function.iterate_succ_apply' _ _ _
        rw [hrf]
        exact huniq
    have hfin_cell := hrow R le_rfl ⟨L - 1, by omega⟩
    have hacc : (cellAt R le_rfl ⟨L - 1, by omega⟩).summary.state = none ∧
        (cellAt R le_rfl ⟨L - 1, by omega⟩).summary.out = .gotTrue := by
      by_contra hna
      let i : Fin F := eCell (cellAt R le_rfl ⟨L - 1, by omega⟩)
      have hmem : [.anyStar, .char (1 + i.val), .char 0] ∈ badFinalBranches eCell := by
        simp only [badFinalBranches_def, List.mem_filterMap, List.mem_finRange, true_and]
        exact ⟨i, by simp [i, hna]⟩
      apply hnoFin _ hmem
      rw [branchMatches_star_char2_end hw_al (by omega) (by omega)]
      have hmul : (R + 1) * (L + 1) = R * (L + 1) + L + 1 := by ring
      refine ⟨by omega, ?_, ?_⟩
      · have hidx : w.length - 2 = R * (L + 1) + 1 + (L - 1) := by omega
        simpa [hidx, i, cellCode_def] using (hcellCode R le_rfl ⟨L - 1, by omega⟩).symm
      · exact (hw_zero (w.length - 1) (by omega)).mpr ⟨R + 1, by rw [Nat.mul_comm]; omega⟩
    rw [hfin_cell] at hacc
    have hhaltR : (tm.runFrom (tm.initCfg input) R).state = none := hacc.1
    have houtR : (tm.runFrom (tm.initCfg input) R).output = [true] :=
      (OutView.ofList_eq_gotTrue_iff _).mp hacc.2
    obtain ⟨t', ht'_halt, ht'_out⟩ := hcomp.1
    have hcfg_eq : tm.runFrom (tm.initCfg input) R = tm.runFrom (tm.initCfg input) t' := by
      rcases le_total R t' with hle | hle
      · exact (tm.runFrom_eq_of_halt (tm.initCfg input) hle hhaltR).symm
      · exact tm.runFrom_eq_of_halt (tm.initCfg input) hle ht'_halt
    have hlist : [true] = [b] := houtR.symm.trans ((congrArg Cfg.output hcfg_eq).trans ht'_out)
    exact (List.cons.inj hlist).1.symm
  · -- (←) If `b = true`, the actual computation history `historyWord` avoids `invalidHistRegex`.
    rintro rfl
    obtain ⟨R, hR_halt, hR_out⟩ := hcomp.1
    let w := historyWord tm eCell S input R
    have hw_len : w.length = (R + 1) * (L + 1) + 1 := historyWord_length tm eCell S input R
    have hw_get : ∀ p (hp : p < w.length), w[p] =
        if p = (R + 1) * (L + 1) then 0
        else if p % (L + 1) = 0 then 0
        else cellCode eCell
          (cfgCell S (tm.runFrom (tm.initCfg input) (p / (L + 1))) (p % (L + 1) - 1)) :=
      fun p hp ↦ historyWord_getElem tm eCell S input R hp
    have hw_al : ∀ c ∈ w, c < F + 1 := by
      intro c hc
      obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hc
      rw [hw_get p hp]
      split_ifs
      · omega
      · omega
      · exact cellCode_lt eCell _
    refine ⟨w, hw_al, ?_⟩
    rintro ⟨B, hB, hm⟩
    change branchMatches (F + 1) B w at hm
    simp only [invalidHistRegex_def, List.mem_append] at hB
    rcases hB with ((((hB | hB) | hB) | hB) | hB) | hB
    · -- `fmtBranches`
      simp only [fmtBranches_def, List.mem_cons, List.not_mem_nil, or_false] at hB
      rcases hB with rfl | rfl | rfl | rfl | rfl
      · rcases hm with ⟨u, v, heq, ⟨hu, _⟩, hv⟩
        simp only [branchMatches_def] at hv; subst hv
        have := congrArg List.length heq; simp at this; nlinarith
      · rcases hm with ⟨u, v, heq, ⟨c, _, hne, rfl⟩, _⟩
        have h0 : w[0]'(by omega) = c := by simp [heq]
        have hz : w[0]'(by omega) = 0 := by
          rw [hw_get 0 (by omega)]; simp
        exact hne (h0.symm.trans hz)
      · rcases hm with ⟨u, v, heq, _, x, y, rfl, ⟨c, _, hne, rfl⟩, hy⟩
        simp only [branchMatches_def] at hy; subst hy
        have hlast : w[w.length - 1]'(by omega) = c := by
          have h1 : ∀ n (hn : n = u.length), w[n]'(by rw [heq]; simp [hn]) = c := by
            intro n hn; subst hn; simp [heq]
          exact h1 (w.length - 1) (by simp [heq])
        have hz : w[w.length - 1]'(by omega) = 0 := by
          rw [hw_get (w.length - 1) (by omega)]; simp [hw_len]
        exact hne (hlast.symm.trans hz)
      · rcases hm with ⟨u, v, heq, _, x1, v1, rfl, ⟨_, rfl⟩, m, v2, rfl, ⟨hmL, _⟩,
          x2, y, rfl, ⟨_, rfl⟩, _⟩
        have hi : u.length < w.length := by simp [heq]
        have hj : u.length + 1 + m.length < w.length := by simp [heq]; omega
        have hwi : w[u.length]'hi = 0 := by simp [heq]
        have hwj : w[u.length + 1 + m.length]'hj = 0 := by
          have hcat : u ++ ([0] ++ (m ++ ([0] ++ y))) = (u ++ [0] ++ m) ++ (0 :: y) := by
            simp [List.append_assoc]
          have hidx : u.length + 1 + m.length = (u ++ [0] ++ m).length := by simp; omega
          have heq' : w = (u ++ [0] ++ m) ++ (0 :: y) := heq.trans hcat
          have h1 : ∀ n (hn : n = (u ++ [0] ++ m).length), w[n]'(by rw [heq']; simp [hn]) = 0 := by
            intro n hn; subst hn; simp [heq']
          exact h1 (u.length + 1 + m.length) hidx
        have hmod_i : u.length % (L + 1) = 0 := by
          rw [hw_get _ hi] at hwi
          by_cases h1 : u.length = (R + 1) * (L + 1)
          · rw [h1]; exact Nat.mul_mod_left (R + 1) (L + 1)
          · rw [ite_eq_right h1] at hwi
            by_cases h2 : u.length % (L + 1) = 0
            · exact h2
            · rw [ite_eq_right h2] at hwi; exact (cellCode_ne_zero eCell _ hwi).elim
        have hmod_j : (u.length + 1 + m.length) % (L + 1) = 0 := by
          rw [hw_get _ hj] at hwj
          by_cases h1 : u.length + 1 + m.length = (R + 1) * (L + 1)
          · rw [h1]; exact Nat.mul_mod_left (R + 1) (L + 1)
          · rw [ite_eq_right h1] at hwj
            by_cases h2 : (u.length + 1 + m.length) % (L + 1) = 0
            · exact h2
            · rw [ite_eq_right h2] at hwj; exact (cellCode_ne_zero eCell _ hwj).elim
        have : (1 + m.length) % (L + 1) = 0 := by
          have hadd := Nat.add_mod u.length (1 + m.length) (L + 1)
          rw [show u.length + (1 + m.length) = u.length + 1 + m.length by omega,
            hmod_i, hmod_j] at hadd
          simpa using hadd.symm
        rw [Nat.mod_eq_of_lt (by omega)] at this; omega
      · rcases hm with ⟨u, v, heq, _, x1, v1, rfl, ⟨_, rfl⟩, m, v2, rfl, ⟨hmL, _⟩,
          x2, y, rfl, ⟨c, _, hne, rfl⟩, _⟩
        have hi : u.length < w.length := by simp [heq]
        have hj : u.length + (L + 1) < w.length := by simp [heq, hmL]; omega
        have hwi : w[u.length]'hi = 0 := by simp [heq]
        have hwj : w[u.length + (L + 1)]'hj = c := by
          have hcat : u ++ ([0] ++ (m ++ ([c] ++ y))) = (u ++ [0] ++ m) ++ (c :: y) := by
            simp [List.append_assoc]
          have hidx : u.length + (L + 1) = (u ++ [0] ++ m).length := by simp [hmL]; omega
          have heq' : w = (u ++ [0] ++ m) ++ (c :: y) := heq.trans hcat
          have h1 : ∀ n (hn : n = (u ++ [0] ++ m).length), w[n]'(by rw [heq']; simp [hn]) = c := by
            intro n hn; subst hn; simp [heq']
          exact h1 (u.length + (L + 1)) hidx
        have hmod_i : u.length % (L + 1) = 0 := by
          rw [hw_get _ hi] at hwi
          by_cases h1 : u.length = (R + 1) * (L + 1)
          · rw [h1]; exact Nat.mul_mod_left (R + 1) (L + 1)
          · rw [ite_eq_right h1] at hwi
            by_cases h2 : u.length % (L + 1) = 0
            · exact h2
            · rw [ite_eq_right h2] at hwi; exact (cellCode_ne_zero eCell _ hwi).elim
        have hmod_j : (u.length + (L + 1)) % (L + 1) = 0 := by
          rw [Nat.add_mod_right, hmod_i]
        have hz : w[u.length + (L + 1)]'hj = 0 := by
          rw [hw_get _ hj]
          by_cases h1 : u.length + (L + 1) = (R + 1) * (L + 1)
          · simp [h1]
          · simp [h1, hmod_j]
        exact hne (hwj.symm.trans hz)
    · -- `initBranches`
      have hmul0 : L + 1 ≤ (R + 1) * (L + 1) := Nat.le_mul_of_pos_left _ (by omega)
      have hw_row0 : ∀ (j : ℕ) (hj : j < L),
          w[1 + j]'(by rw [hw_len]; omega) = cellCode eCell (cfgCell S (tm.initCfg input) j) := by
        intro j hj
        rw [hw_get (1 + j) (by rw [hw_len]; omega)]
        have hne1 : 1 + j ≠ (R + 1) * (L + 1) := by omega
        have hmod : (1 + j) % (L + 1) = 1 + j := Nat.mod_eq_of_lt (by omega)
        have hdiv : (1 + j) / (L + 1) = 0 := Nat.div_eq_of_lt (by omega)
        have h0 : tm.runFrom (tm.initCfg input) 0 = tm.initCfg input := rfl
        simp only [hne1, ↓reduceIte, hmod, Nat.add_eq_zero_iff, one_ne_zero, false_and, hdiv,
          Nat.add_sub_cancel_left]
        rw [h0]
      change B ∈ initBranches tm eCell S input at hB
      simp only [initBranches_def, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_range] at hB
      rcases hB with (rfl | rfl | rfl | rfl | rfl) | ⟨i, hi, rfl⟩
      · rw [branchMatches_prefix_notChar_star hw_al] at hm
        rcases hm with ⟨_, hne⟩
        have h := hw_row0 0 (by omega)
        rw [cfgCell_init_eq tm input hIn 0, dite_eq_left rfl] at h
        exact hne h
      · rw [branchMatches_prefix_notChar_star hw_al] at hm
        rcases hm with ⟨_, hne⟩
        have h := hw_row0 (input.length + 1) (by omega)
        rw [cfgCell_init_eq tm input hIn (input.length + 1), dite_eq_right (by omega),
          dite_eq_right (by omega), ite_eq_left rfl] at h
        exact hne (by convert h using 2; omega)
      · rw [branchMatches_range_notChar_star hw_al] at hm
        rcases hm with ⟨r, hr, _, hne⟩
        have h := hw_row0 (input.length + 2 + r) (by omega)
        rw [cfgCell_init_eq tm input hIn (input.length + 2 + r), dite_eq_right (by omega),
          dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at h
        exact hne (by convert h using 2; omega)
      · rw [branchMatches_prefix_notChar_star hw_al] at hm
        rcases hm with ⟨_, hne⟩
        have h := hw_row0 S (by omega)
        rw [cfgCell_init_eq tm input hIn S, dite_eq_right (by omega), dite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left rfl] at h
        exact hne (by convert h using 2; omega)
      · rw [branchMatches_range_notChar_star hw_al] at hm
        rcases hm with ⟨r, hr, _, hne⟩
        have h := hw_row0 (S + 1 + r) (by omega)
        rw [cfgCell_init_eq tm input hIn (S + 1 + r), dite_eq_right (by omega),
          dite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)] at h
        exact hne (by convert h using 2; omega)
      · rw [branchMatches_prefix_notChar_star hw_al] at hm
        rcases hm with ⟨_, hne⟩
        have h := hw_row0 (i + 1) (by omega)
        rw [cfgCell_init_eq tm input hIn (i + 1), dite_eq_right (by omega),
          dite_eq_left (by omega)] at h
        have hgetD : input.getD i false = input[i] := by simp [List.getD_eq_getElem?_getD, hi]
        rw [hgetD] at hne
        have hdec : decide (i = 0) = decide (i + 1 = 1) := by
          by_cases h0 : i = 0 <;> simp [h0]
        rw [hdec] at hne
        simp only [Nat.add_sub_cancel] at h
        exact hne (by convert h using 2; omega)
    · -- `badCellBranches`
      simp only [badCellBranches_def, List.mem_filterMap, List.mem_finRange, true_and] at hB
      rcases hB with ⟨i, hi⟩
      by_cases hcons : (eCell.symm i).consistent = false
      · rw [ite_eq_left hcons] at hi
        simp only [Option.some.injEq] at hi; subst hi
        rw [branchMatches_star_char_star hw_al (by omega)] at hm
        rcases hm with ⟨p, hp, hwp⟩
        rw [hw_get p hp] at hwp
        by_cases h1 : p = (R + 1) * (L + 1)
        · rw [ite_eq_left h1] at hwp; omega
        · rw [ite_eq_right h1] at hwp
          by_cases h2 : p % (L + 1) = 0
          · rw [ite_eq_left h2] at hwp; omega
          · rw [ite_eq_right h2] at hwp
            have heq : cfgCell S (tm.runFrom (tm.initCfg input) (p / (L + 1))) (p % (L + 1) - 1) =
                eCell.symm i := cellCode_inj eCell (by simpa [cellCode_def] using hwp)
            have := cfgCell_consistent S (tm.runFrom (tm.initCfg input) (p / (L + 1)))
              (p % (L + 1) - 1)
            rw [heq, hcons] at this; cases this
      · rw [ite_eq_right hcons] at hi; cases hi
    · -- `badAdjBranches`
      simp only [badAdjBranches_def, List.mem_flatMap, List.mem_filterMap, List.mem_finRange,
        true_and] at hB
      rcases hB with ⟨i₁, i₂, hi⟩
      by_cases hne : (eCell.symm i₁).summary ≠ (eCell.symm i₂).summary
      · rw [ite_eq_left (decide_eq_true hne)] at hi
        simp only [Option.some.injEq] at hi; subst hi
        rw [branchMatches_star_char2_star hw_al (by omega) (by omega)] at hm
        rcases hm with ⟨p, hp, hp1, hp2⟩
        rw [hw_get p (by omega)] at hp1
        rw [hw_get (p + 1) hp] at hp2
        by_cases h1a : p = (R + 1) * (L + 1)
        · rw [ite_eq_left h1a] at hp1; omega
        · rw [ite_eq_right h1a] at hp1
          by_cases h1b : p % (L + 1) = 0
          · rw [ite_eq_left h1b] at hp1; omega
          · rw [ite_eq_right h1b] at hp1
            by_cases h2a : p + 1 = (R + 1) * (L + 1)
            · rw [ite_eq_left h2a] at hp2; omega
            · rw [ite_eq_right h2a] at hp2
              by_cases h2b : (p + 1) % (L + 1) = 0
              · rw [ite_eq_left h2b] at hp2; omega
              · rw [ite_eq_right h2b] at hp2
                have hdiv : (p + 1) / (L + 1) = p / (L + 1) := by
                  have hlt : p % (L + 1) + 1 < L + 1 := by
                    have := Nat.mod_lt p (by omega : 0 < L + 1)
                    by_contra hge
                    have hpeq : p % (L + 1) = L := by omega
                    have : (p + 1) % (L + 1) = 0 := by rw [Nat.add_mod, hpeq]; simp
                    exact h2b this
                  have hq := Nat.div_add_mod p (L + 1)
                  have hq' := Nat.div_add_mod (p + 1) (L + 1)
                  have hm' : (p + 1) % (L + 1) = p % (L + 1) + 1 := by
                    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < L + 1),
                      Nat.mod_eq_of_lt hlt]
                  have hmulEq : (L + 1) * ((p + 1) / (L + 1)) = (L + 1) * (p / (L + 1)) := by omega
                  exact Nat.eq_of_mul_eq_mul_left (by omega) hmulEq
                have hc1 : cfgCell S (tm.runFrom (tm.initCfg input) (p / (L + 1)))
                    (p % (L + 1) - 1) = eCell.symm i₁ :=
                  cellCode_inj eCell (by simpa [cellCode_def] using hp1)
                have hc2 : cfgCell S (tm.runFrom (tm.initCfg input) ((p + 1) / (L + 1)))
                    ((p + 1) % (L + 1) - 1) = eCell.symm i₂ :=
                  cellCode_inj eCell (by simpa [cellCode_def] using hp2)
                rw [← hc1, ← hc2, hdiv] at hne
                exact hne rfl
      · rw [ite_eq_right (by simp [hne])] at hi; cases hi
    · -- `badFinalBranches`
      simp only [badFinalBranches_def, List.mem_filterMap, List.mem_finRange, true_and] at hB
      rcases hB with ⟨i, hi⟩
      by_cases hna : ¬ ((eCell.symm i).summary.state = none ∧
          (eCell.symm i).summary.out = .gotTrue)
      · rw [ite_eq_left (decide_eq_true hna)] at hi
        simp only [Option.some.injEq] at hi; subst hi
        rw [branchMatches_star_char2_end hw_al (by omega) (by omega)] at hm
        rcases hm with ⟨_, hpen, _⟩
        rw [hw_get (w.length - 2) (by omega)] at hpen
        have hmulR : (R + 1) * (L + 1) = R * (L + 1) + L + 1 := by ring
        have hidx : w.length - 2 = R * (L + 1) + L := by omega
        have hne1 : w.length - 2 ≠ (R + 1) * (L + 1) := by omega
        have hmod : (w.length - 2) % (L + 1) = L := by
          rw [hidx, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod,
            Nat.mod_eq_of_lt (by omega)]
        have hdiv : (w.length - 2) / (L + 1) = R := by
          have hq := Nat.div_add_mod (w.length - 2) (L + 1)
          rw [hmod] at hq
          have hmulEq : (L + 1) * ((w.length - 2) / (L + 1)) = (L + 1) * R := by
            rw [Nat.mul_comm R (L + 1)] at hidx; omega
          exact Nat.eq_of_mul_eq_mul_left (by omega) hmulEq
        rw [ite_eq_right hne1, ite_eq_right (by omega), hdiv, hmod] at hpen
        have hc : cfgCell S (tm.runFrom (tm.initCfg input) R) (L - 1) = eCell.symm i :=
          cellCode_inj eCell (by simpa [cellCode_def] using hpen)
        apply hna
        rw [← hc]
        exact ⟨hR_halt, (OutView.ofList_eq_gotTrue_iff _).mpr hR_out⟩
      · rw [ite_eq_right (by simp [hna])] at hi; cases hi
    · -- `badStepBranches`
      simp only [badStepBranches_def, List.mem_map] at hB
      rcases hB with ⟨⟨aL, aM, aR, aM'⟩, hq, rfl⟩
      simp only [badStepQuads_def, List.mem_flatMap, List.mem_filterMap, List.mem_range,
        List.mem_finRange, true_and] at hq
      rcases hq with ⟨aL', haL', iM, aR', haR', iM', hq_if⟩
      by_cases hbad : validLocalStep tm (decodeOptCell eCell aL') (eCell.symm iM)
          (decodeOptCell eCell aR') (eCell.symm iM') = false
      · rw [ite_eq_left hbad] at hq_if
        simp only [Option.some.injEq, Prod.mk.injEq] at hq_if
        rcases hq_if with ⟨rfl, rfl, rfl, rfl⟩
        dsimp only at hm
        rw [branchMatches_stepQuad hw_al haL' (by omega) haR' (by omega)] at hm
        rcases hm with ⟨p, hp3, hpL, hpM, hpR, hpM'⟩
        rw [hw_get (p + 1) (by omega)] at hpM
        rw [hw_get (p + (L - 1) + 3) hp3] at hpM'
        by_cases hMa : p + 1 = (R + 1) * (L + 1)
        · rw [ite_eq_left hMa] at hpM; omega
        · rw [ite_eq_right hMa] at hpM
          by_cases hMb : (p + 1) % (L + 1) = 0
          · rw [ite_eq_left hMb] at hpM; omega
          · rw [ite_eq_right hMb] at hpM
            by_cases hM'a : p + (L - 1) + 3 = (R + 1) * (L + 1)
            · rw [ite_eq_left hM'a] at hpM'; omega
            · rw [ite_eq_right hM'a] at hpM'
              by_cases hM'b : (p + (L - 1) + 3) % (L + 1) = 0
              · rw [ite_eq_left hM'b] at hpM'; omega
              · rw [ite_eq_right hM'b] at hpM'
                let r := (p + 1) / (L + 1)
                let j := (p + 1) % (L + 1) - 1
                have hj_lt : j < L := by
                  have := Nat.mod_lt (p + 1) (by omega : 0 < L + 1); omega
                have hp1_eq : p + 1 = r * (L + 1) + 1 + j := by
                  have hq := Nat.div_add_mod (p + 1) (L + 1)
                  have hpos : 1 ≤ (p + 1) % (L + 1) := Nat.pos_of_ne_zero hMb
                  rw [Nat.mul_comm (L + 1) _] at hq
                  dsimp only [r, j]; omega
                have hstep_idx : p + (L - 1) + 3 = (r + 1) * (L + 1) + 1 + j := by
                  have hmul : (r + 1) * (L + 1) = r * (L + 1) + L + 1 := by ring
                  omega
                have hdiv' : (p + (L - 1) + 3) / (L + 1) = r + 1 := by
                  rw [hstep_idx,
                    show (r + 1) * (L + 1) + 1 + j = (1 + j) + (r + 1) * (L + 1) by omega,
                    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
                have hmod' : (p + (L - 1) + 3) % (L + 1) = 1 + j := by
                  rw [hstep_idx,
                    show (r + 1) * (L + 1) + 1 + j = (1 + j) + (r + 1) * (L + 1) by omega,
                    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                have hcM : eCell.symm iM = cfgCell S (tm.runFrom (tm.initCfg input) r) j :=
                  (cellCode_inj eCell (by rw [hpM]; simp [cellCode_def])).symm
                have hcM' : eCell.symm iM' =
                    cfgCell S (tm.step (tm.runFrom (tm.initCfg input) r)) j := by
                  have h1 : cfgCell S (tm.runFrom (tm.initCfg input) ((p + (L - 1) + 3) / (L + 1)))
                      ((p + (L - 1) + 3) % (L + 1) - 1) = eCell.symm iM' :=
                    cellCode_inj eCell (by rw [hpM']; simp [cellCode_def])
                  rw [hdiv', hmod', Nat.add_sub_cancel_left] at h1
                  have hrf : tm.runFrom (tm.initCfg input) (r + 1) =
                      tm.step (tm.runFrom (tm.initCfg input) r) :=
                    Function.iterate_succ_apply' _ _ _
                  rw [hrf] at h1
                  exact h1.symm
                have hcL : decodeOptCell eCell aL' =
                    if j = 0 then none
                    else some (cfgCell S (tm.runFrom (tm.initCfg input) r) (j - 1)) := by
                  rw [← hpL, hw_get p (by omega)]
                  by_cases hj0 : j = 0
                  · have hp_eq : p = r * (L + 1) := by omega
                    have hmod0 : p % (L + 1) = 0 := by
                      rw [hp_eq]; exact Nat.mul_mod_left r (L + 1)
                    by_cases h1 : p = (R + 1) * (L + 1)
                    · simp [hj0, h1, decodeOptCell_zero]
                    · simp [hj0, h1, hmod0, decodeOptCell_zero]
                  · have hne1 : p ≠ (R + 1) * (L + 1) := by omega
                    have hp_eq : p = j + r * (L + 1) := by omega
                    have hmodp : p % (L + 1) = j := by
                      rw [hp_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                    have hdivp : p / (L + 1) = r := by
                      rw [hp_eq, Nat.add_mul_div_right _ _ (by omega),
                        Nat.div_eq_of_lt (by omega), zero_add]
                    simp [hj0, hne1, hmodp, hdivp, decodeOptCell_cellCode]
                have hcR : decodeOptCell eCell aR' =
                    if j + 1 < L then some (cfgCell S (tm.runFrom (tm.initCfg input) r) (j + 1))
                    else none := by
                  rw [← hpR, hw_get (p + 2) (by omega)]
                  by_cases hjR : j + 1 < L
                  · have hne1 : p + 2 ≠ (R + 1) * (L + 1) := by omega
                    have hp_eq : p + 2 = (j + 2) + r * (L + 1) := by omega
                    have hmodp : (p + 2) % (L + 1) = j + 2 := by
                      rw [hp_eq, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
                    have hdivp : (p + 2) / (L + 1) = r := by
                      rw [hp_eq, Nat.add_mul_div_right _ _ (by omega),
                        Nat.div_eq_of_lt (by omega), zero_add]
                    simp [hjR, hne1, hmodp, hdivp, decodeOptCell_cellCode]
                  · have hmul : (r + 1) * (L + 1) = r * (L + 1) + L + 1 := by ring
                    have hp_eq : p + 2 = (r + 1) * (L + 1) := by omega
                    have hmod0 : (p + 2) % (L + 1) = 0 := by
                      rw [hp_eq]; exact Nat.mul_mod_left (r + 1) (L + 1)
                    by_cases h1 : p + 2 = (R + 1) * (L + 1)
                    · simp [hjR, h1, decodeOptCell_zero]
                    · simp [hjR, h1, hmod0, decodeOptCell_zero]
                have hgood := validLocalStep_cfgCell tm (by omega)
                  (tm.runFrom (tm.initCfg input) r) (hhead_all r) hj_lt
                rw [hcL, hcM, hcR, hcM', hgood] at hbad
                cases hbad
      · rw [ite_eq_right hbad] at hq_if; cases hq_if

/-! ### Part 2: Polynomial-Time Computability and `EXPSPACE`-Hardness Theorem -/

/-- Convert a unary-encoded natural number to binary in polynomial time. -/
private lemma pt_unaryToBinary : ComputableInPolyTime (fun n : ℕ ↦ n) encUnary encNat := by
  have h1 : ComputableInPolyTime (fun n : ℕ ↦ (List.range n).map (fun _ ↦ (1 : ℕ)))
      encUnary (encList encNat) :=
    (ComputableInPolyTime.map (ComputableInPolyTime.const 1)).comp ComputableInPolyTime.range
  have hsum : ComputableInPolyTime (fun n : ℕ ↦ ((List.range n).map (fun _ ↦ (1 : ℕ))).sum)
      encUnary encNat :=
    ComputableInPolyTime.binary_sum.comp h1
  refine hsum.of_enc_eq fun n ↦ congrArg encNat ?_
  simp

/-- Polynomial-time computability of a 3-way case split on `input.head? : Option Bool` for fixed
constants `(cNone, cFalse, cTrue)`. -/
private lemma pt_headCase {β : Type} {encB : β ↪ List Bool} (cNone cFalse cTrue : β) :
    ComputableInPolyTime (fun input : List Bool ↦
      match input.head? with
      | none => cNone
      | some false => cFalse
      | some true => cTrue) encBits encB := by
  have hlen : ComputableInPolyTime (fun input : List Bool ↦ input.length) encBits encUnary :=
    ComputableInPolyTime.length_bits
  have hisNil : ComputableInPolyTime (fun input : List Bool ↦ decide (input.length = 0))
      encBits encBool :=
    ComputableInPolyTime.decide_eq' hlen (ComputableInPolyTime.const 0)
  have hbit0 : ComputableInPolyTime (fun input : List Bool ↦ input.getD 0 false)
      encBits encBool :=
    ComputableInPolyTime.bitsGetDWithInput ComputableInPolyTime.id' (ComputableInPolyTime.const 0)
      false
  have hsome := ComputableInPolyTime.ite hbit0
    (ComputableInPolyTime.const (encIn := encBits) (encOut := encB) cTrue)
    (ComputableInPolyTime.const (encIn := encBits) (encOut := encB) cFalse)
  have hall := ComputableInPolyTime.ite hisNil
    (ComputableInPolyTime.const (encIn := encBits) (encOut := encB) cNone) hsome
  refine hall.of_enc_eq fun input ↦ congrArg encB ?_
  cases input with
  | nil => simp
  | cons b bs => cases b <;> simp

private lemma pt_list2 {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f₁ f₂ : α → β} (h₁ : ComputableInPolyTime f₁ encA encB)
    (h₂ : ComputableInPolyTime f₂ encA encB) :
    ComputableInPolyTime (fun a ↦ [f₁ a, f₂ a]) encA (encList encB) :=
  (ComputableInPolyTime.cons encB).comp (h₁.prod
    ((ComputableInPolyTime.cons encB).comp (h₂.prod (ComputableInPolyTime.const []))))

private lemma pt_list3 {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f₁ f₂ f₃ : α → β} (h₁ : ComputableInPolyTime f₁ encA encB)
    (h₂ : ComputableInPolyTime f₂ encA encB) (h₃ : ComputableInPolyTime f₃ encA encB) :
    ComputableInPolyTime (fun a ↦ [f₁ a, f₂ a, f₃ a]) encA (encList encB) :=
  (ComputableInPolyTime.cons encB).comp (h₁.prod (pt_list2 h₂ h₃))

private lemma pt_list4 {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f₁ f₂ f₃ f₄ : α → β} (h₁ : ComputableInPolyTime f₁ encA encB)
    (h₂ : ComputableInPolyTime f₂ encA encB) (h₃ : ComputableInPolyTime f₃ encA encB)
    (h₄ : ComputableInPolyTime f₄ encA encB) :
    ComputableInPolyTime (fun a ↦ [f₁ a, f₂ a, f₃ a, f₄ a]) encA (encList encB) :=
  (ComputableInPolyTime.cons encB).comp (h₁.prod (pt_list3 h₂ h₃ h₄))

private lemma pt_list5 {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f₁ f₂ f₃ f₄ f₅ : α → β} (h₁ : ComputableInPolyTime f₁ encA encB)
    (h₂ : ComputableInPolyTime f₂ encA encB) (h₃ : ComputableInPolyTime f₃ encA encB)
    (h₄ : ComputableInPolyTime f₄ encA encB) (h₅ : ComputableInPolyTime f₅ encA encB) :
    ComputableInPolyTime (fun a ↦ [f₁ a, f₂ a, f₃ a, f₄ a, f₅ a]) encA (encList encB) :=
  (ComputableInPolyTime.cons encB).comp (h₁.prod (pt_list4 h₂ h₃ h₄ h₅))

private lemma pt_append {α β : Type} {encA : α ↪ List Bool} {encB : β ↪ List Bool}
    {f g : α → List β} (hf : ComputableInPolyTime f encA (encList encB))
    (hg : ComputableInPolyTime g encA (encList encB)) :
    ComputableInPolyTime (fun a ↦ f a ++ g a) encA (encList encB) :=
  (ComputableInPolyTime.listAppend encB).comp (hf.prod hg)

/-- `invalidHistRegex tm eCell c1 c2 k0` is computable in polynomial time in `input : List Bool`. -/
private theorem computableInPolyTime_invalidHistRegex {k F : ℕ} {State : Type} [DecidableEq State]
    (tm : MultiTapeTM k Bool State) (eCell : TMCell k State ≃ Fin F)
    (c1 c2 k0 : ℕ) :
    ComputableInPolyTime (invalidHistRegex tm eCell c1 c2 k0) encBits encRegExpDNF := by
  have hlen : ComputableInPolyTime (fun input : List Bool ↦ input.length) encBits encUnary :=
    ComputableInPolyTime.length_bits
  have hM : ComputableInPolyTime (fun input : List Bool ↦ histExp c1 c2 k0 input.length)
      encBits encUnary := by
    have hpow : ∀ m : ℕ, ComputableInPolyTime (fun input : List Bool ↦ input.length ^ m)
        encBits encUnary := by
      intro m
      induction m with
      | zero => simpa using (ComputableInPolyTime.const (encIn := encBits) (encOut := encUnary) 1)
      | succ m ih =>
        have := ComputableInPolyTime.unary_mul.comp (ih.prod hlen)
        exact this.of_enc_eq fun input ↦ congrArg encUnary (pow_succ input.length m).symm
    have hadd1 := ComputableInPolyTime.unary_add.comp ((hpow k0).prod hlen)
    exact ComputableInPolyTime.unary_add.comp
      (hadd1.prod (ComputableInPolyTime.const (c1 + c2 + 3)))
  have hS : ComputableInPolyTime (fun input : List Bool ↦ 2 ^ histExp c1 c2 k0 input.length)
      encBits encNat :=
    ComputableInPolyTime.binary_two_pow.comp hM
  have hL : ComputableInPolyTime (fun input : List Bool ↦ 2 * 2 ^ histExp c1 c2 k0 input.length)
      encBits encNat :=
    (ComputableInPolyTime.binary_add' hS hS).of_enc_eq fun _ ↦ congrArg encNat (by ring)
  have hLm1 : ComputableInPolyTime
      (fun input : List Bool ↦ 2 * 2 ^ histExp c1 c2 k0 input.length - 1) encBits encNat :=
    ComputableInPolyTime.binary_sub' hL (ComputableInPolyTime.const 1)
  have hfmt : ComputableInPolyTime
      (fun input : List Bool ↦ fmtBranches (2 * 2 ^ histExp c1 c2 k0 input.length))
      encBits encRegexBranchList := by
    have hb4 : ComputableInPolyTime
        (fun input : List Bool ↦
          [.anyStar, .char 0, .anyLt (2 * 2 ^ histExp c1 c2 k0 input.length), .char 0, .anyStar])
        encBits encRegexBranch :=
      pt_list5 (ComputableInPolyTime.const RegexTerm.anyStar)
        (ComputableInPolyTime.const (RegexTerm.char 0))
        (computableInPolyTime_regexTerm_anyLt hL)
        (ComputableInPolyTime.const (RegexTerm.char 0))
        (ComputableInPolyTime.const RegexTerm.anyStar)
    have hb5 : ComputableInPolyTime
        (fun input : List Bool ↦
          [.anyStar, .char 0, .anyPow (2 * 2 ^ histExp c1 c2 k0 input.length), .notChar 0,
            .anyStar])
        encBits encRegexBranch :=
      pt_list5 (ComputableInPolyTime.const RegexTerm.anyStar)
        (ComputableInPolyTime.const (RegexTerm.char 0))
        (computableInPolyTime_regexTerm_anyPow hL)
        (ComputableInPolyTime.const (RegexTerm.notChar 0))
        (ComputableInPolyTime.const RegexTerm.anyStar)
    exact pt_list5
      (ComputableInPolyTime.const ([RegexTerm.anyLt 2] : List RegexTerm))
      (ComputableInPolyTime.const ([RegexTerm.notChar 0, RegexTerm.anyStar] : List RegexTerm))
      (ComputableInPolyTime.const ([RegexTerm.anyStar, RegexTerm.notChar 0] : List RegexTerm))
      hb4 hb5
  have hinit : ComputableInPolyTime
      (fun input : List Bool ↦ initBranches tm eCell (2 ^ histExp c1 c2 k0 input.length) input)
      encBits encRegexBranchList := by
    have hcLeft : ComputableInPolyTime
        (fun input : List Bool ↦ cellCode eCell (initCellLeft tm input.head?)) encBits encUnary :=
      (pt_headCase (encB := encUnary)
        (cellCode eCell (initCellLeft tm none))
        (cellCode eCell (initCellLeft tm (some false)))
        (cellCode eCell (initCellLeft tm (some true)))).of_enc_eq fun input ↦ by
          cases input with
          | nil => rfl
          | cons b _ => cases b <;> rfl
    have hcRight : ComputableInPolyTime
        (fun input : List Bool ↦ cellCode eCell (initCellRight tm input.head?)) encBits encUnary :=
      (pt_headCase (encB := encUnary)
        (cellCode eCell (initCellRight tm none))
        (cellCode eCell (initCellRight tm (some false)))
        (cellCode eCell (initCellRight tm (some true)))).of_enc_eq fun input ↦ by
          cases input with
          | nil => rfl
          | cons b _ => cases b <;> rfl
    have hcOrigin : ComputableInPolyTime
        (fun input : List Bool ↦ cellCode eCell (initCellOrigin tm input.head?)) encBits encUnary :=
      (pt_headCase (encB := encUnary)
        (cellCode eCell (initCellOrigin tm none))
        (cellCode eCell (initCellOrigin tm (some false)))
        (cellCode eCell (initCellOrigin tm (some true)))).of_enc_eq fun input ↦ by
          cases input with
          | nil => rfl
          | cons b _ => cases b <;> rfl
    have hcBlank : ComputableInPolyTime
        (fun input : List Bool ↦ cellCode eCell (initCellBlank tm input.head?)) encBits encUnary :=
      (pt_headCase (encB := encUnary)
        (cellCode eCell (initCellBlank tm none))
        (cellCode eCell (initCellBlank tm (some false)))
        (cellCode eCell (initCellBlank tm (some true)))).of_enc_eq fun input ↦ by
          cases input with
          | nil => rfl
          | cons b _ => cases b <;> rfl
    have hnBin : ComputableInPolyTime (fun input : List Bool ↦ input.length) encBits encNat :=
      pt_unaryToBinary.comp hlen
    have hn2Bin : ComputableInPolyTime (fun input : List Bool ↦ input.length + 2) encBits encNat :=
      ComputableInPolyTime.binary_add' hnBin (ComputableInPolyTime.const 2)
    have hn3Bin : ComputableInPolyTime (fun input : List Bool ↦ input.length + 3) encBits encNat :=
      ComputableInPolyTime.binary_add' hnBin (ComputableInPolyTime.const 3)
    have hSsub : ComputableInPolyTime
        (fun input : List Bool ↦ 2 ^ histExp c1 c2 k0 input.length - (input.length + 2))
        encBits encNat :=
      ComputableInPolyTime.binary_sub' hS hn2Bin
    have hS1 : ComputableInPolyTime
        (fun input : List Bool ↦ 2 ^ histExp c1 c2 k0 input.length + 1) encBits encNat :=
      ComputableInPolyTime.binary_add' hS (ComputableInPolyTime.const 1)
    have hS2 : ComputableInPolyTime
        (fun input : List Bool ↦ 2 ^ histExp c1 c2 k0 input.length + 2) encBits encNat :=
      ComputableInPolyTime.binary_add' hS (ComputableInPolyTime.const 2)
    have hSm1 : ComputableInPolyTime
        (fun input : List Bool ↦ 2 ^ histExp c1 c2 k0 input.length - 1) encBits encNat :=
      ComputableInPolyTime.binary_sub' hS (ComputableInPolyTime.const 1)
    have hfixed : ComputableInPolyTime
        (fun input : List Bool ↦
          [ [.anyPow 1, .notChar (cellCode eCell (initCellLeft tm input.head?)), .anyStar],
            [.anyPow (input.length + 2), .notChar (cellCode eCell (initCellRight tm input.head?)),
              .anyStar],
            [.anyPow (input.length + 3),
              .anyLt (2 ^ histExp c1 c2 k0 input.length - (input.length + 2)),
              .notChar (cellCode eCell (initCellBlank tm input.head?)), .anyStar],
            [.anyPow (2 ^ histExp c1 c2 k0 input.length + 1),
              .notChar (cellCode eCell (initCellOrigin tm input.head?)), .anyStar],
            [.anyPow (2 ^ histExp c1 c2 k0 input.length + 2),
              .anyLt (2 ^ histExp c1 c2 k0 input.length - 1),
              .notChar (cellCode eCell (initCellBlank tm input.head?)), .anyStar] ])
        encBits encRegexBranchList :=
      pt_list5
        (pt_list3 (ComputableInPolyTime.const (RegexTerm.anyPow 1))
          (computableInPolyTime_regexTerm_notChar hcLeft)
          (ComputableInPolyTime.const RegexTerm.anyStar))
        (pt_list3 (computableInPolyTime_regexTerm_anyPow hn2Bin)
          (computableInPolyTime_regexTerm_notChar hcRight)
          (ComputableInPolyTime.const RegexTerm.anyStar))
        (pt_list4 (computableInPolyTime_regexTerm_anyPow hn3Bin)
          (computableInPolyTime_regexTerm_anyLt hSsub)
          (computableInPolyTime_regexTerm_notChar hcBlank)
          (ComputableInPolyTime.const RegexTerm.anyStar))
        (pt_list3 (computableInPolyTime_regexTerm_anyPow hS1)
          (computableInPolyTime_regexTerm_notChar hcOrigin)
          (ComputableInPolyTime.const RegexTerm.anyStar))
        (pt_list4 (computableInPolyTime_regexTerm_anyPow hS2)
          (computableInPolyTime_regexTerm_anyLt hSm1)
          (computableInPolyTime_regexTerm_notChar hcBlank)
          (ComputableInPolyTime.const RegexTerm.anyStar))
    have hinside : ComputableInPolyTime
        (fun input : List Bool ↦
          (List.range input.length).map fun i ↦
            [.anyPow (i + 2),
             .notChar (cellCode eCell (initCellInside tm input.head? (input.getD i false)
               (decide (i = 0)))),
             .anyStar])
        encBits encRegexBranchList := by
      have hrange : ComputableInPolyTime (fun input : List Bool ↦ List.range input.length)
          encBits (encList encUnary) :=
        ComputableInPolyTime.range.comp hlen
      have hfst := ComputableInPolyTime.fst encBits encUnary
      have hsnd := ComputableInPolyTime.snd encBits encUnary
      have hi2Bin : ComputableInPolyTime (fun p : List Bool × ℕ ↦ p.2 + 2)
          (encPair encBits encUnary) encNat :=
        ComputableInPolyTime.binary_add' (pt_unaryToBinary.comp hsnd) (ComputableInPolyTime.const 2)
      have hbit : ComputableInPolyTime (fun p : List Bool × ℕ ↦ p.1.getD p.2 false)
          (encPair encBits encUnary) encBool :=
        ComputableInPolyTime.bitsGetDWithInput hfst hsnd false
      have his0 : ComputableInPolyTime (fun p : List Bool × ℕ ↦ decide (p.2 = 0))
          (encPair encBits encUnary) encBool :=
        ComputableInPolyTime.decide_eq' hsnd (ComputableInPolyTime.const 0)
      have hcode_of (b isFirst : Bool) : ComputableInPolyTime
          (fun p : List Bool × ℕ ↦
            cellCode eCell (initCellInside tm p.1.head? b isFirst))
          (encPair encBits encUnary) encUnary :=
        ((pt_headCase (encB := encUnary)
          (cellCode eCell (initCellInside tm none b isFirst))
          (cellCode eCell (initCellInside tm (some false) b isFirst))
          (cellCode eCell (initCellInside tm (some true) b isFirst))).comp hfst).of_enc_eq
          fun ⟨l, _⟩ ↦ by cases l with | nil => rfl | cons x _ => cases x <;> rfl
      have hcode : ComputableInPolyTime
          (fun p : List Bool × ℕ ↦
            cellCode eCell (initCellInside tm p.1.head? (p.1.getD p.2 false) (decide (p.2 = 0))))
          (encPair encBits encUnary) encUnary := by
        have hT := ComputableInPolyTime.ite his0 (hcode_of true true) (hcode_of true false)
        have hF := ComputableInPolyTime.ite his0 (hcode_of false true) (hcode_of false false)
        refine (ComputableInPolyTime.ite hbit hT hF).of_enc_eq fun p ↦ congrArg encUnary ?_
        cases p.1.getD p.2 false <;> cases decide (p.2 = 0) <;> rfl
      have hstepIn := pt_list3 (computableInPolyTime_regexTerm_anyPow hi2Bin)
        (computableInPolyTime_regexTerm_notChar hcode)
        (ComputableInPolyTime.const RegexTerm.anyStar)
      exact ComputableInPolyTime.mapWith hstepIn ComputableInPolyTime.id' hrange
    exact pt_append hfixed hinside
  have hstep : ComputableInPolyTime
      (fun input : List Bool ↦
        badStepBranches tm eCell (2 * 2 ^ histExp c1 c2 k0 input.length))
      encBits encRegexBranchList := by
    refine ComputableInPolyTime.mapConst (badStepQuads tm eCell) fun q _ ↦ ?_
    exact (ComputableInPolyTime.cons encRegexTerm).comp
      ((ComputableInPolyTime.const RegexTerm.anyStar).prod
        ((ComputableInPolyTime.cons encRegexTerm).comp
          ((ComputableInPolyTime.const (RegexTerm.char q.1)).prod
            (pt_list5 (ComputableInPolyTime.const (RegexTerm.char q.2.1))
              (ComputableInPolyTime.const (RegexTerm.char q.2.2.1))
              (computableInPolyTime_regexTerm_anyPow hLm1)
              (ComputableInPolyTime.const (RegexTerm.char q.2.2.2))
              (ComputableInPolyTime.const RegexTerm.anyStar)))))
  have hall : ComputableInPolyTime
      (fun input : List Bool ↦ (invalidHistRegex tm eCell c1 c2 k0 input).branches)
      encBits encRegexBranchList :=
    pt_append
      (pt_append
        (pt_append
          (pt_append (pt_append hfmt hinit) (ComputableInPolyTime.const (badCellBranches eCell)))
          (ComputableInPolyTime.const (badAdjBranches eCell)))
        (ComputableInPolyTime.const (badFinalBranches eCell)))
      hstep
  have hnum : ComputableInPolyTime (fun _ : List Bool ↦ F + 1) encBits encUnary :=
    ComputableInPolyTime.const (F + 1)
  change ComputableInPolyTime
    (fun input ↦ RegExpDNF.mk (F + 1) (invalidHistRegex tm eCell c1 c2 k0 input).branches)
    encBits encRegExpDNF
  fun_prop

/-- **Stockmeyer–Meyer (1973)**: non-universality of DNF regular expressions with binary-encoded
fixed-length wildcards (`RegExpDNFNonUniversal`) is `EXPSPACE`-hard. -/
theorem regExpDNFNonUniversal_EXPSPACEHard :
    EXPSPACEHard encRegExpDNF RegExpDNFNonUniversal := by
  classical
  intro α encA A hA
  obtain ⟨k0, hk0⟩ := mem_EXPSPACE_iff.mp hA
  obtain ⟨c1, c2, tBound, hdec⟩ := mem_DSPACE_iff.mp hk0
  obtain ⟨k, State, hFinState, tm, htm⟩ := hdec
  have : Fintype State := Fintype.ofFinite State
  let F := Fintype.card (TMCell k State)
  let eCell : TMCell k State ≃ Fin F := Fintype.equivFin (TMCell k State)
  refine ⟨fun a ↦ invalidHistRegex tm eCell c1 c2 k0 (encA a), ?_, ?_⟩
  · have hpt := computableInPolyTime_invalidHistRegex tm eCell c1 c2 k0
    have henc : ComputableInPolyTime (fun a : α ↦ encA a) encA encBits :=
      ComputableInPolyTime.id'.of_enc_eq fun _ ↦ rfl
    exact (hpt.comp henc).of_enc_eq fun _ ↦ rfl
  · intro a
    have hcomp := htm a
    have hiff := invalidHistRegex_nonUniversal_iff tm eCell c1 c2 k0 (encA a) hcomp
    rw [hiff]
    exact MultiTapeTM.indicator_eq_iff.mp rfl a

end Papers.arxiv_2610_15478
