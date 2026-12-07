module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Ciccarelli, Fabio Furini, "A tight
   1/3-approximation algorithm and fully polynomial-time approximation schemes for the Colored
   Knapsack Problem", arXiv:2609.17713 (v1), https://arxiv.org/abs/2609.17713v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Papers.arxiv_2609_17713.Defs
public import Papers.arxiv_2609_17713.Structure
public import Papers.arxiv_2609_17713.LPApprox
public import Papers.arxiv_2609_17713.LPApproxExec
public import Papers.arxiv_2609_17713.SecondDP
public import Papers.arxiv_2609_17713.SecondFPTAS
public import Papers.arxiv_2609_17713.SecondFPTASComplexity
public import Papers.arxiv_2609_17713.SecondFPTASExec
public import Papers.arxiv_2609_17713.SecondFPTASExecInnerProofs
public import Papers.arxiv_2609_17713.SecondFPTASExecProofs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Papers.arxiv_2609_17713.StepModel
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correctness and Complexity Analysis for `secondFPTASExec` and `secondFPTASFullExec`

This module proves feasibility, the $(1 - \varepsilon)\mathrm{OPT}$ approximation guarantee,
explicit execution step bounds ($O(n^2 \Pi)$ inner, $O(n^3 \Pi^2)$ outer,
$O(n^5 / \varepsilon^2)$ nonnegative profits, $O(n^7 / \varepsilon^2)$ general integer profits),
and `Cslib.CostIsBigO` bounds over actual execution steps for both `ColoredKnapsack.secondFPTASExec`
and the end-to-end computable `ℚ` implementation `ColoredKnapsack.secondFPTASFullExec` of
Algorithm 6.2 (Proposition 6.2 and Theorem 6.3, `manuscript.tex:1025-1137`), together with joint
non-vacuity witnesses on `runningExample`.
-/

public section

namespace Papers.arxiv_2609_17713

open Finset

namespace ColoredKnapsack

variable {n m : ℕ} (I : ColoredKnapsack n m)

private lemma secondFPTASExec_setup_val [NeZero n] (LB : ℤ) (ε : ℝ) :
    (profitWindowSetupTimed I.profit
      (fun allNonneg pmax ↦
        (if allNonneg then 0 else ⌊-(n : ℝ) * (pmax : ℝ) / I.scaleFactor LB ε⌋,
         if allNonneg then ⌈((3 * LB : ℤ) : ℝ) / I.scaleFactor LB ε⌉
         else ⌈(((3 * LB : ℤ) + (n : ℤ) * pmax : ℤ) : ℝ) / I.scaleFactor LB ε⌉))
      (fun pi ↦ ⌊(pi : ℝ) / I.scaleFactor LB ε⌋)).val =
      (I.secondFPTASScaledProfit LB ε, I.zMin LB ε, I.zMax LB ε) := by
  obtain ⟨b, pmax, hb, hle, ⟨imax, himax⟩, hval⟩ := profitWindowSetupTimed_spec I.profit
    (fun allNonneg pmax ↦
      (if allNonneg then 0 else ⌊-(n : ℝ) * (pmax : ℝ) / I.scaleFactor LB ε⌋,
       if allNonneg then ⌈((3 * LB : ℤ) : ℝ) / I.scaleFactor LB ε⌉
       else ⌈(((3 * LB : ℤ) + (n : ℤ) * pmax : ℤ) : ℝ) / I.scaleFactor LB ε⌉))
    (fun pi ↦ ⌊(pi : ℝ) / I.scaleFactor LB ε⌋)
  have hpmax : pmax = I.pMax :=
    le_antisymm (himax ▸ I.profit_le_pMax imax) (Finset.sup'_le _ _ fun i _ ↦ hle i)
  subst hpmax
  rw [hval]
  have hscaled : (fun i : Fin n ↦ ⌊(I.profit i : ℝ) / I.scaleFactor LB ε⌋) =
      I.secondFPTASScaledProfit LB ε := rfl
  refine Prod.ext hscaled (Prod.ext ?_ ?_)
  · by_cases hall : ∀ i : Fin n, 0 ≤ I.profit i
    · have hbt : b = true := hb.mpr hall
      simp [hbt, I.zMin_def, hall]
    · have hbf : b = false := Bool.eq_false_iff.mpr (mt hb.mp hall)
      simp [hbf, I.zMin_def, hall]
  · by_cases hall : ∀ i : Fin n, 0 ≤ I.profit i
    · have hbt : b = true := hb.mpr hall
      simp [hbt, I.zMax_def, hall]
    · have hbf : b = false := Bool.eq_false_iff.mpr (mt hb.mp hall)
      simp [hbf, I.zMax_def, hall]

theorem secondFPTASExec_val_eq [NeZero n] (LB : ℤ) (ε : ℝ) :
    (I.secondFPTASExec LB ε).val =
      (I.secondFPTASCore (I.secondFPTASScaledProfit LB ε) (I.zMin LB ε) (I.zMax LB ε)).val := by
  rw [I.secondFPTASExec_def, Timed.bind_val, I.secondFPTASExec_setup_val LB ε]

theorem secondFPTASExec_steps_le_setup_add [NeZero n] (LB : ℤ) (ε : ℝ) :
    (I.secondFPTASExec LB ε).steps ≤
      (5 * n + 2) +
        (I.secondFPTASCore (I.secondFPTASScaledProfit LB ε) (I.zMin LB ε) (I.zMax LB ε)).steps := by
  rw [I.secondFPTASExec_def, Timed.bind_steps, I.secondFPTASExec_setup_val LB ε]
  dsimp only
  exact Nat.add_le_add_right (profitWindowSetupTimed_steps_le _ _ _) _

theorem secondFPTASExec_steps_ge_core [NeZero n] (LB : ℤ) (ε : ℝ) :
    (I.secondFPTASCore (I.secondFPTASScaledProfit LB ε) (I.zMin LB ε) (I.zMax LB ε)).steps ≤
      (I.secondFPTASExec LB ε).steps := by
  rw [I.secondFPTASExec_def, Timed.bind_steps, I.secondFPTASExec_setup_val LB ε]
  dsimp only
  omega

/-! ### Feasibility and $(1 - \varepsilon)\mathrm{OPT}$ Approximation Guarantee -/

/-- Every solution returned by `secondFPTASCore` is feasible for `I`. -/
theorem secondFPTASCore_isFeasible (pHat : Fin n → ℤ) (zMin zMax : ℤ) :
    I.IsFeasible (I.secondFPTASCore pHat zMin zMax).val.sol := by
  let width := Int.toNat (zMax - zMin + 1)
  have hwidth : width = Int.toNat (zMax - zMin + 1) := rfl
  let grp := I.groupByColorTimed
  have hgrp := I.groupByColorTimed_spec
  let built := I.buildAllBuckets pHat zMin zMax width grp.val
  have hbuilt := I.buildAllBuckets_spec pHat zMin zMax hwidth grp.val
    hgrp.1 hgrp.2.1 hgrp.2.2.1 hgrp.2.2.2.1
  let dpHist := I.outerDPBuild zMin zMax width built.val
  have hdp := I.outerDPBuild_spec (pHat := pHat) (zMin := zMin) (zMax := zMax)
    hwidth built.val (fun b hb ↦ by
      obtain ⟨h1, h2, h3, h4, _, h5, h6⟩ := hbuilt.2.1 b hb
      exact ⟨h1, h2, h3, h4, h5, h6⟩) hbuilt.2.2
  have hcore_sol :
      (I.secondFPTASCore pHat zMin zMax).val.sol =
        (match (match dpHist.val with
          | [] => Timed.pure none
          | stN :: _ => I.outerTermScan width stN).val with
        | none => Timed.pure (∅ : Finset (Fin n))
        | some (t, d, r) => outerBacktrack pHat zMin width built.val dpHist.val t d r).val := by
    rw [secondFPTASCore_def]
    rfl
  rw [hcore_sol]
  rcases hdp with ⟨hsnd, stN, hhead, _⟩
  cases hhist_eq : dpHist.val with
  | nil =>
      rw [hhist_eq] at hhead
      cases hhead
  | cons st0 restH =>
      rw [hhist_eq] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      dsimp only
      have hscan := I.outerTermScan_spec st0
      cases hscan_eq : (I.outerTermScan width st0).val with
      | none =>
          simp only [Timed.pure_val]
          exact I.isFeasible_empty
      | some td =>
          rcases td with ⟨t, d, r⟩
          obtain ⟨ht, hd, hr, hcf, hcap⟩ := hscan.1 t d r hscan_eq
          have hfin : (st0.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 < ⊤ :=
            lt_of_le_of_lt hcap (WithTop.coe_lt_top I.capacity)
          have hsnd' : I.OuterHistSound pHat zMin zMax width built.val (st0 :: restH) := by
            rw [← hhist_eq]
            exact hsnd
          have hbt := I.outerBacktrack_sound hsnd' st0 rfl t d r ht hd hr hfin
          have hwt : I.totalWeight
              (outerBacktrack pHat zMin width built.val (st0 :: restH) t d r).val ≤
              I.capacity :=
            WithTop.coe_le_coe.mp (by rw [hbt.2.2.2]; exact hcap)
          have hcol : I.IsColorFeasible
              (outerBacktrack pHat zMin width built.val (st0 :: restH) t d r).val := by
            rw [isColorFeasible_iff]
            have h1 := hbt.1
            have h2 := hbt.2.1
            rw [h1, h2]
            exact hcf
          exact ⟨hwt, hcol⟩

/-- Executable Algorithm 6.2 always returns a feasible $\mathrm{ColKP}$ solution. -/
theorem secondFPTASExec_isFeasible [NeZero n] (LB : ℤ) (ε : ℝ) :
    I.IsFeasible (I.secondFPTASExec LB ε).val.sol := by
  rw [I.secondFPTASExec_val_eq]
  exact I.secondFPTASCore_isFeasible (I.secondFPTASScaledProfit LB ε) (I.zMin LB ε) (I.zMax LB ε)

private theorem secondFPTASCore_profit_ge (pHat : Fin n → ℤ) (zMin zMax : ℤ)
    {Sstar : Finset (Fin n)} (hfeas : I.IsFeasible Sstar)
    (hwin : ∀ U ⊆ Sstar, zMin ≤ (I.withProfit pHat).totalProfit U ∧
      (I.withProfit pHat).totalProfit U ≤ zMax) :
    (I.withProfit pHat).totalProfit Sstar ≤
      (I.withProfit pHat).totalProfit (I.secondFPTASCore pHat zMin zMax).val.sol := by
  let width := Int.toNat (zMax - zMin + 1)
  have hwidth : width = Int.toNat (zMax - zMin + 1) := rfl
  let grp := I.groupByColorTimed
  have hgrp := I.groupByColorTimed_spec
  let built := I.buildAllBuckets pHat zMin zMax width grp.val
  have hbuilt := I.buildAllBuckets_spec pHat zMin zMax hwidth grp.val
    hgrp.1 hgrp.2.1 hgrp.2.2.1 hgrp.2.2.2.1
  let dpHist := I.outerDPBuild zMin zMax width built.val
  have hdp := I.outerDPBuild_spec (pHat := pHat) (zMin := zMin) (zMax := zMax)
    hwidth built.val (fun b hb ↦ by
      obtain ⟨h1, h2, h3, h4, _, h5, h6⟩ := hbuilt.2.1 b hb
      exact ⟨h1, h2, h3, h4, h5, h6⟩) hbuilt.2.2
  have hcov : ∀ x : Fin n, ∃ b ∈ built.val, x ∈ b.items := by
    intro x
    have hx_fl : x ∈ grp.val.flatten := hgrp.2.2.2.2.1.mem_iff.mpr (List.mem_finRange x)
    obtain ⟨l, hl, hxl⟩ := List.mem_flatten.mp hx_fl
    rw [← hbuilt.1] at hl
    obtain ⟨b, hb, hbl⟩ := List.mem_map.mp hl
    exact ⟨b, hb, by rwa [hbl]⟩
  rcases hdp with ⟨hsnd, stN, hhead, hcomp⟩
  have hcore_sol :
      (I.secondFPTASCore pHat zMin zMax).val.sol =
        (match (match dpHist.val with
          | [] => Timed.pure none
          | st0 :: _ => I.outerTermScan width st0).val with
        | none => Timed.pure (∅ : Finset (Fin n))
        | some (t, d, r) => outerBacktrack pHat zMin width built.val dpHist.val t d r).val := by
    rw [secondFPTASCore_def]
    rfl
  rw [hcore_sol]
  cases hhist_eq : dpHist.val with
  | nil =>
      rw [hhist_eq] at hhead
      cases hhead
  | cons st0 restH =>
      rw [hhist_eq] at hhead
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      dsimp only
      obtain ⟨ht_s, hd_s, hr_s, htab_s⟩ :=
        hcomp Sstar (fun x _ ↦ hcov x) hfeas.1 hwin
      have hcap_s :
          (st0.get (outerIdx n width Sstar.card (I.maxColorCount Sstar)
            (Int.toNat ((I.withProfit pHat).totalProfit Sstar - zMin)))
            (outerIdx_lt ht_s hd_s hr_s)).1 ≤ (I.capacity : WithTop ℤ) :=
        le_trans htab_s (WithTop.coe_le_coe.mpr hfeas.1)
      have hcf_s : 2 * I.maxColorCount Sstar ≤ Sstar.card + 1 :=
        I.isColorFeasible_iff.mp hfeas.2
      have hscan := I.outerTermScan_spec st0
      obtain ⟨tB, dB, rB, hscan_eq, hr_le⟩ :=
        hscan.2 Sstar.card (I.maxColorCount Sstar) _ ht_s hd_s hr_s hcf_s hcap_s
      rw [hscan_eq]
      obtain ⟨htB, hdB, hrB, _, hcapB⟩ := hscan.1 tB dB rB hscan_eq
      have hfinB : (st0.get (outerIdx n width tB dB rB) (outerIdx_lt htB hdB hrB)).1 < ⊤ :=
        lt_of_le_of_lt hcapB (WithTop.coe_lt_top I.capacity)
      have hsnd' : I.OuterHistSound pHat zMin zMax width built.val (st0 :: restH) := by
        rw [← hhist_eq]
        exact hsnd
      have hbt := I.outerBacktrack_sound hsnd' st0 rfl tB dB rB htB hdB hrB hfinB
      dsimp only at hbt
      have hprofB : (I.withProfit pHat).totalProfit
          (outerBacktrack pHat zMin width built.val (st0 :: restH) tB dB rB).val =
          zMin + (rB : ℤ) := hbt.2.2.1
      rw [hprofB]
      have hwin_S := hwin Sstar (Finset.Subset.refl Sstar)
      have hz_eq : zMin + (Int.toNat ((I.withProfit pHat).totalProfit Sstar - zMin) : ℤ) =
          (I.withProfit pHat).totalProfit Sstar := by
        have := hwin_S.1
        omega
      omega

/-- **Proposition 6.2 (executable)**: for every $\varepsilon \in (0, 1)$, `secondFPTASExec`
returns a feasible solution with profit at least $(1 - \varepsilon)\mathrm{OPT}$. -/
theorem secondFPTASExec_approx_guarantee [NeZero n] {LB : ℤ} {ε : ℝ}
    (hrange : I.HasBoundedProfitRange)
    (hLB_lo : I.pMax ≤ LB) (hLB_hi : LB ≤ I.opt) (hUB : I.opt ≤ 3 * LB)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (1 - ε) * (I.opt : ℝ) ≤ (I.totalProfit (I.secondFPTASExec LB ε).val.sol : ℝ) := by
  have hLB_pos : 0 < LB := lt_of_lt_of_le hrange.1 hLB_lo
  have hlam : 0 < I.scaleFactor LB ε := I.scaleFactor_pos hLB_pos hε_pos
  obtain ⟨Sstar, hopt⟩ := I.exists_isOptimal
  have hwin : ∀ U ⊆ Sstar, I.zMin LB ε ≤
      (I.withProfit (I.secondFPTASScaledProfit LB ε)).totalProfit U ∧
      (I.withProfit (I.secondFPTASScaledProfit LB ε)).totalProfit U ≤ I.zMax LB ε :=
    fun U hU ↦
      I.secondFPTASScaledProfit_subset_opt_in_window hrange hLB_lo hLB_hi hUB hε_pos hε_lt hopt hU
  let I' := I.withProfit (I.secondFPTASScaledProfit LB ε)
  have hscaled_dom : (I'.totalProfit Sstar : ℝ) ≤
      (I'.totalProfit (I.secondFPTASExec LB ε).val.sol : ℝ) := by
    rw [I.secondFPTASExec_val_eq]
    exact_mod_cast I.secondFPTASCore_profit_ge (I.secondFPTASScaledProfit LB ε)
      (I.zMin LB ε) (I.zMax LB ε) hopt.1 hwin
  have h1 :=
    (I.scaleFactor_mul_secondFPTASScaledProfit_bounds hLB_pos hε_pos
      (I.secondFPTASExec LB ε).val.sol).1
  have h2 := (I.scaleFactor_mul_secondFPTASScaledProfit_bounds hLB_pos hε_pos Sstar).2
  have hcard_le : (Sstar.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by simpa using Finset.card_le_univ Sstar : Sstar.card ≤ n)
  have hSstar_lam : (Sstar.card : ℝ) * I.scaleFactor LB ε ≤ ε * (LB : ℝ) := by
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    calc (Sstar.card : ℝ) * I.scaleFactor LB ε
        ≤ (n : ℝ) * I.scaleFactor LB ε :=
          mul_le_mul_of_nonneg_right hcard_le (le_of_lt hlam)
      _ = ε * (LB : ℝ) := by
          rw [scaleFactor_def]
          field_simp [ne_of_gt hn]
  have hopt_cast : (I.totalProfit Sstar : ℝ) = (I.opt : ℝ) := by exact_mod_cast hopt.2
  have hLB_cast : (LB : ℝ) ≤ (I.opt : ℝ) := by exact_mod_cast hLB_hi
  nlinarith

/-- **Proposition 6.2 (executable) with $\mathrm{LB} = \textsc{LP-Round}$**:
instantiating `secondFPTASExec` with `I.lpLowerBound` returns a feasible solution. -/
theorem secondFPTASExec_lpLowerBound_isFeasible [NeZero n]
    {ε : ℝ} :
    I.IsFeasible (I.secondFPTASExec I.lpLowerBound ε).val.sol :=
  I.secondFPTASExec_isFeasible I.lpLowerBound ε

/-- **Proposition 6.2 (executable) approximation guarantee with
$\mathrm{LB} = p(\textsc{LP-Round})$**: instantiating `secondFPTASExec` with `I.lpLowerBound`
yields a feasible solution with profit at least $(1 - \varepsilon)\mathrm{OPT}$. -/
theorem secondFPTASExec_lpLowerBound_approx_guarantee [NeZero n]
    (hw : ∀ i : Fin n, I.weight i ≤ I.capacity) (hrange : I.HasBoundedProfitRange)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (1 - ε) * (I.opt : ℝ) ≤
      (I.totalProfit (I.secondFPTASExec I.lpLowerBound ε).val.sol : ℝ) :=
  I.secondFPTASExec_approx_guarantee hrange I.pMax_le_lpLowerBound
    (I.lpLowerBound_le_opt hw)
    (by rw [← lpUpperBound_eq]; exact I.opt_le_lpUpperBound) hε_pos hε_lt

/-! ### Execution Step Bounds and `Cslib.CostIsBigO` (Theorem 6.3) -/

private lemma sum_sq_le_sq_sum_list {α : Type*} (f : α → ℕ) :
    ∀ l : List α, (l.map (fun a ↦ (f a) ^ 2)).sum ≤ (l.map f).sum ^ 2
  | [] => by simp
  | a :: l => by
      have ih := sum_sq_le_sq_sum_list f l
      simp only [List.map_cons, List.sum_cons]
      have hsq : (f a + (l.map f).sum) ^ 2 =
          (f a) ^ 2 + 2 * f a * (l.map f).sum + (l.map f).sum ^ 2 := by ring
      calc (f a) ^ 2 + (l.map (fun x ↦ (f x) ^ 2)).sum
          ≤ (f a) ^ 2 + (l.map f).sum ^ 2 := Nat.add_le_add_left ih _
        _ ≤ (f a) ^ 2 + 2 * f a * (l.map f).sum + (l.map f).sum ^ 2 := by omega
        _ = (f a + (l.map f).sum) ^ 2 := hsq.symm

private lemma list_sum_map_le {α : Type*} {f g : α → ℕ} :
    ∀ {l : List α}, (∀ a ∈ l, f a ≤ g a) → (l.map f).sum ≤ (l.map g).sum
  | [], _ => by simp
  | a :: l, h => by
      simp only [List.map_cons, List.sum_cons]
      exact Nat.add_le_add (h a (List.Mem.head _))
        (list_sum_map_le fun x hx ↦ h x (List.mem_cons_of_mem a hx))

private lemma sum_const_add_mul {α : Type*} (A B : ℕ) (f : α → ℕ) :
    ∀ l : List α, (l.map (fun a ↦ A + f a * B)).sum = l.length * A + (l.map f).sum * B
  | [] => by simp
  | _ :: l => by
      have ih := sum_const_add_mul A B f l
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [ih]
      ring

private theorem secondFPTASCore_inner_steps_le [NeZero n] (pHat : Fin n → ℤ) (zMin zMax : ℤ) :
    (I.secondFPTASCore pHat zMin zMax).val.innerSteps ≤
      54 * n ^ 2 * max (Int.toNat (zMax - zMin + 1)) 1 := by
  let width := Int.toNat (zMax - zMin + 1)
  let W := max width 1
  have hW_pos : 1 ≤ W := le_max_right width 1
  have hw_le : width ≤ W := le_max_left width 1
  have hn_pos : 1 ≤ n := NeZero.one_le
  have hgrp_spec := I.groupByColorTimed_spec
  have hgrp_steps := I.groupByColorTimed_steps_le
  have hgrp_bd : (I.groupByColorTimed).steps ≤ 6 * n ^ 2 := by
    have : 2 ≤ 2 * n := by omega
    have : n ≤ n ^ 2 := Nat.le_self_pow (by decide) n
    nlinarith
  have hbuilt_steps :=
    I.buildAllBuckets_steps_le pHat zMin zMax width I.groupByColorTimed.val
  have hterm_le : ∀ b ∈ I.groupByColorTimed.val,
      (b.length + 1) * (b.length + 1) * (8 * width + 1) +
        (b.length + 1) * (3 * width + 2) + 2 ≤ 48 * b.length ^ 2 * W := by
    intro b hb
    have hb_ne : b ≠ [] := hgrp_spec.1 b hb
    have hb_pos : 1 ≤ b.length := List.length_pos_of_ne_nil hb_ne
    have h1 : b.length + 1 ≤ 2 * b.length := by omega
    have hsq : (b.length + 1) * (b.length + 1) ≤ 4 * b.length ^ 2 := by nlinarith
    have h2 : 8 * width + 1 ≤ 9 * W := by omega
    have h3 : 3 * width + 2 ≤ 5 * W := by omega
    have hlin : b.length ≤ b.length ^ 2 := Nat.le_self_pow (by decide) b.length
    have h1_le : 1 ≤ b.length ^ 2 * W :=
      Nat.succ_le_of_lt (Nat.mul_pos (by nlinarith) hW_pos)
    calc (b.length + 1) * (b.length + 1) * (8 * width + 1) +
            (b.length + 1) * (3 * width + 2) + 2
        ≤ (4 * b.length ^ 2) * (9 * W) + (2 * b.length) * (5 * W) + 2 := by
            gcongr
      _ ≤ 36 * b.length ^ 2 * W + 10 * b.length ^ 2 * W + 2 * (b.length ^ 2 * W) := by
            have h10 : (2 * b.length) * (5 * W) ≤ 10 * b.length ^ 2 * W := by
              calc (2 * b.length) * (5 * W) = 10 * b.length * W := by ring
                _ ≤ 10 * b.length ^ 2 * W := by gcongr
            nlinarith
      _ = 48 * b.length ^ 2 * W := by ring
  have hmap_le :
      (I.groupByColorTimed.val.map (fun b ↦
          (b.length + 1) * (b.length + 1) * (8 * width + 1) +
            (b.length + 1) * (3 * width + 2) + 2)).sum ≤
        (I.groupByColorTimed.val.map (fun b ↦ 48 * b.length ^ 2 * W)).sum :=
    list_sum_map_le hterm_le
  have hsum_sq :
      (I.groupByColorTimed.val.map (fun b ↦ 48 * b.length ^ 2 * W)).sum ≤
        48 * n ^ 2 * W := by
    have hfac :
        (I.groupByColorTimed.val.map (fun b ↦ 48 * b.length ^ 2 * W)).sum =
          48 * W * (I.groupByColorTimed.val.map (fun b ↦ b.length ^ 2)).sum := by
      induction I.groupByColorTimed.val with
      | nil => simp
      | cons a l ih =>
          simp only [List.map_cons, List.sum_cons] at ih ⊢
          rw [ih]
          ring
    have hsq := sum_sq_le_sq_sum_list List.length I.groupByColorTimed.val
    rw [hgrp_spec.2.2.2.2.2.1] at hsq
    rw [hfac]
    calc 48 * W * (I.groupByColorTimed.val.map (fun b ↦ b.length ^ 2)).sum
        ≤ 48 * W * n ^ 2 := Nat.mul_le_mul_left _ hsq
      _ = 48 * n ^ 2 * W := by ring
  have hbuilt_bd : (I.buildAllBuckets pHat zMin zMax width I.groupByColorTimed.val).steps ≤
      48 * n ^ 2 * W := le_trans hbuilt_steps (le_trans hmap_le hsum_sq)
  have hinner_eq :
      (I.secondFPTASCore pHat zMin zMax).val.innerSteps =
        I.groupByColorTimed.steps +
          (I.buildAllBuckets pHat zMin zMax width I.groupByColorTimed.val).steps := rfl
  rw [hinner_eq]
  have h6 : 6 * n ^ 2 ≤ 6 * n ^ 2 * W := by nlinarith
  calc I.groupByColorTimed.steps +
          (I.buildAllBuckets pHat zMin zMax width I.groupByColorTimed.val).steps
      ≤ 6 * n ^ 2 + 48 * n ^ 2 * W := Nat.add_le_add hgrp_bd hbuilt_bd
    _ ≤ 6 * n ^ 2 * W + 48 * n ^ 2 * W := Nat.add_le_add_right h6 _
    _ = 54 * n ^ 2 * W := by ring

private theorem secondFPTASCore_outer_steps_le [NeZero n] (pHat : Fin n → ℤ) (zMin zMax : ℤ) :
    (I.secondFPTASCore pHat zMin zMax).val.outerSteps ≤
      115 * n ^ 3 * (max (Int.toNat (zMax - zMin + 1)) 1) ^ 2 := by
  let width := Int.toNat (zMax - zMin + 1)
  have hwidth : width = Int.toNat (zMax - zMin + 1) := rfl
  let W := max width 1
  have hW_pos : 1 ≤ W := le_max_right width 1
  have hw_le : width ≤ W := le_max_left width 1
  have hn_pos : 1 ≤ n := NeZero.one_le
  have hW_sq : W ≤ W ^ 2 := Nat.le_self_pow (by decide) W
  have hn_cu : n ^ 2 ≤ n ^ 3 := by
    calc n ^ 2 = n ^ 2 * 1 := by ring
      _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn_pos
      _ = n ^ 3 := by ring
  have hn1_sq : (n + 1) * (n + 1) ≤ 4 * n ^ 2 := by nlinarith
  have hgrp_spec := I.groupByColorTimed_spec
  let bs := (I.buildAllBuckets pHat zMin zMax width I.groupByColorTimed.val).val
  have hbuilt := I.buildAllBuckets_spec pHat zMin zMax hwidth I.groupByColorTimed.val
    hgrp_spec.1 hgrp_spec.2.1 hgrp_spec.2.2.1 hgrp_spec.2.2.2.1
  have hbs_len : bs.length ≤ n := by
    have : bs.length = (bs.map SecondBucket.items).length := by simp
    rw [this, hbuilt.1]
    exact hgrp_spec.2.2.2.2.2.2
  have hbs_items_sum : (bs.map (fun b ↦ b.items.length)).sum = n := by
    have hmap : bs.map (fun b ↦ b.items.length) =
        (bs.map SecondBucket.items).map List.length := by
      simp [List.map_map, Function.comp_def]
    rw [hmap, hbuilt.1]
    exact hgrp_spec.2.2.2.2.2.1
  have hbs_tr_sum : (bs.map (fun b ↦ b.triples.length)).sum ≤ 2 * n * W := by
    have hle1 : (bs.map (fun b ↦ b.triples.length)).sum ≤
        (bs.map (fun b ↦ (b.items.length + 1) * width)).sum := by
      refine list_sum_map_le fun b hb ↦ ?_
      exact (hbuilt.2.1 b hb).2.2.2.2.1
    have hsum_add : (bs.map (fun b ↦ (b.items.length + 1) * width)).sum =
        ((bs.map (fun b ↦ b.items.length)).sum + bs.length) * width := by
      clear hle1
      induction bs with
      | nil => simp
      | cons a l ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
          rw [ih]
          ring
    rw [hsum_add, hbs_items_sum] at hle1
    calc (bs.map (fun b ↦ b.triples.length)).sum
        ≤ (n + bs.length) * width := hle1
      _ ≤ (2 * n) * W := Nat.mul_le_mul (by omega) hw_le
      _ = 2 * n * W := by ring
  let dpHist := I.outerDPBuild zMin zMax width bs
  have hdp_steps := I.outerDPBuild_steps_le zMin zMax width bs
  have hdp_sum_eq :
      (bs.map (fun b ↦ (n + 1) * (n + 1) * (5 * width + 3) +
          b.triples.length * ((n + 1) * (n + 1) * (4 * width + 2) + 1))).sum =
        bs.length * ((n + 1) * (n + 1) * (5 * width + 3)) +
          (bs.map (fun b ↦ b.triples.length)).sum *
            ((n + 1) * (n + 1) * (4 * width + 2) + 1) :=
    sum_const_add_mul ((n + 1) * (n + 1) * (5 * width + 3))
      ((n + 1) * (n + 1) * (4 * width + 2) + 1) (fun b ↦ b.triples.length) bs
  have hdp_bd : dpHist.steps ≤ 88 * n ^ 3 * W ^ 2 := by
    have h0 : (n + 1) * (n + 1) * width + 2 ≤ 6 * n ^ 3 * W ^ 2 := by
      have ha : (n + 1) * (n + 1) * width ≤ (4 * n ^ 2) * W := Nat.mul_le_mul hn1_sq hw_le
      have hb : 4 * n ^ 2 * W ≤ 4 * n ^ 3 * W ^ 2 := by gcongr
      have hc : 1 ≤ n ^ 3 * W ^ 2 :=
        Nat.succ_le_of_lt (Nat.mul_pos (by nlinarith) (by nlinarith))
      calc (n + 1) * (n + 1) * width + 2
          ≤ 4 * n ^ 3 * W ^ 2 + 2 := Nat.add_le_add_right (le_trans ha hb) 2
        _ ≤ 4 * n ^ 3 * W ^ 2 + 2 * (n ^ 3 * W ^ 2) := by
            exact Nat.add_le_add_left (by nlinarith) _
        _ = 6 * n ^ 3 * W ^ 2 := by ring
    have h1 : bs.length * ((n + 1) * (n + 1) * (5 * width + 3)) ≤ 32 * n ^ 3 * W ^ 2 := by
      have ha : (n + 1) * (n + 1) * (5 * width + 3) ≤ (4 * n ^ 2) * (8 * W) :=
        Nat.mul_le_mul hn1_sq (by omega)
      have hb : bs.length * ((n + 1) * (n + 1) * (5 * width + 3)) ≤
          n * ((4 * n ^ 2) * (8 * W)) := Nat.mul_le_mul hbs_len ha
      calc bs.length * ((n + 1) * (n + 1) * (5 * width + 3))
          ≤ n * ((4 * n ^ 2) * (8 * W)) := hb
        _ = 32 * n ^ 3 * W := by ring
        _ ≤ 32 * n ^ 3 * W ^ 2 := by gcongr
    have h2 : (bs.map (fun b ↦ b.triples.length)).sum *
        ((n + 1) * (n + 1) * (4 * width + 2) + 1) ≤ 50 * n ^ 3 * W ^ 2 := by
      have ha : (n + 1) * (n + 1) * (4 * width + 2) + 1 ≤ 25 * n ^ 2 * W := by
        have hmul : (n + 1) * (n + 1) * (4 * width + 2) ≤ (4 * n ^ 2) * (6 * W) :=
          Nat.mul_le_mul hn1_sq (by omega)
        have hone : 1 ≤ n ^ 2 * W := Nat.succ_le_of_lt (Nat.mul_pos (by nlinarith) hW_pos)
        calc (n + 1) * (n + 1) * (4 * width + 2) + 1
            ≤ 24 * n ^ 2 * W + n ^ 2 * W := Nat.add_le_add (by nlinarith) hone
          _ = 25 * n ^ 2 * W := by ring
      calc (bs.map (fun b ↦ b.triples.length)).sum *
              ((n + 1) * (n + 1) * (4 * width + 2) + 1)
          ≤ (2 * n * W) * (25 * n ^ 2 * W) := Nat.mul_le_mul hbs_tr_sum ha
        _ = 50 * n ^ 3 * W ^ 2 := by ring
    rw [hdp_sum_eq] at hdp_steps
    calc dpHist.steps
        ≤ ((n + 1) * (n + 1) * width + 2) +
            (bs.length * ((n + 1) * (n + 1) * (5 * width + 3)) +
              (bs.map (fun b ↦ b.triples.length)).sum *
                ((n + 1) * (n + 1) * (4 * width + 2) + 1)) := hdp_steps
      _ ≤ 6 * n ^ 3 * W ^ 2 + (32 * n ^ 3 * W ^ 2 + 50 * n ^ 3 * W ^ 2) :=
          Nat.add_le_add h0 (Nat.add_le_add h1 h2)
      _ = 88 * n ^ 3 * W ^ 2 := by ring
  let scanRes :=
    match dpHist.val with
    | [] => Timed.pure none
    | stN :: _ => I.outerTermScan width stN
  have hscan_bd : scanRes.steps ≤ 20 * n ^ 3 * W ^ 2 := by
    cases hhist : dpHist.val with
    | nil => simp [scanRes, hhist]
    | cons stN rest =>
        dsimp only [scanRes]
        rw [hhist]
        have hs := I.outerTermScan_steps_le width stN
        have hm : (n + 1) * (n + 1) * (3 * width + 2) ≤ (4 * n ^ 2) * (5 * W) :=
          Nat.mul_le_mul hn1_sq (by omega)
        calc (I.outerTermScan width stN).steps
            ≤ (n + 1) * (n + 1) * (3 * width + 2) := hs
          _ ≤ 20 * n ^ 2 * W := le_trans hm (le_of_eq (by ring))
          _ ≤ 20 * n ^ 3 * W ^ 2 := by gcongr
  let btRes :=
    match scanRes.val with
    | none => Timed.pure (∅ : Finset (Fin n))
    | some (t, d, r) => outerBacktrack pHat zMin width bs dpHist.val t d r
  have hbt_bd : btRes.steps ≤ 7 * n ^ 3 * W ^ 2 := by
    cases hsc : scanRes.val with
    | none => simp [btRes, hsc]
    | some td =>
        rcases td with ⟨t, d, r⟩
        dsimp only [btRes]
        rw [hsc]
        have hb := outerBacktrack_steps_le pHat zMin width bs dpHist.val t d r
        have hsum_add : (bs.map (fun b ↦ 3 * b.items.length + 3)).sum =
            3 * (bs.map (fun b ↦ b.items.length)).sum + 3 * bs.length := by
          induction bs with
          | nil => simp
          | cons a l ih =>
              simp only [List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
              rw [ih]
              ring
        rw [hsum_add, hbs_items_sum] at hb
        have h1 : 1 ≤ n ^ 3 * W ^ 2 :=
          Nat.succ_le_of_lt (Nat.mul_pos (Nat.pow_pos hn_pos) (Nat.pow_pos hW_pos))
        have hn3 : n ≤ n ^ 3 * W ^ 2 := by
          have hn13 : n ≤ n ^ 3 := by
            calc n = n * 1 := by ring
              _ ≤ n * n ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_pos hn_pos)
              _ = n ^ 3 := by ring
          calc n ≤ n ^ 3 := hn13
            _ = n ^ 3 * 1 := by ring
            _ ≤ n ^ 3 * W ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_pos hW_pos)
        calc (outerBacktrack pHat zMin width bs dpHist.val t d r).steps
            ≤ 3 * n + 3 * bs.length + 1 := hb
          _ ≤ 3 * n + 3 * n + 1 :=
              Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 3 hbs_len) (3 * n)) 1
          _ = 6 * n + 1 := by ring
          _ ≤ 6 * (n ^ 3 * W ^ 2) + n ^ 3 * W ^ 2 :=
              Nat.add_le_add (Nat.mul_le_mul_left 6 hn3) h1
          _ = 7 * n ^ 3 * W ^ 2 := by ring
  have houter_eq :
      (I.secondFPTASCore pHat zMin zMax).val.outerSteps =
        dpHist.steps + scanRes.steps + btRes.steps := rfl
  rw [houter_eq]
  calc dpHist.steps + scanRes.steps + btRes.steps
      ≤ 88 * n ^ 3 * W ^ 2 + 20 * n ^ 3 * W ^ 2 + 7 * n ^ 3 * W ^ 2 :=
        Nat.add_le_add (Nat.add_le_add hdp_bd hscan_bd) hbt_bd
    _ = 115 * n ^ 3 * W ^ 2 := by ring

/-- Explicit execution-step bound $169 \, n^3 \max(\Pi, 1)^2$ across all phases of
`secondFPTASCore`. -/
theorem secondFPTASCore_steps_le [NeZero n] (pHat : Fin n → ℤ) (zMin zMax : ℤ) :
    (I.secondFPTASCore pHat zMin zMax).steps ≤
      169 * n ^ 3 * (max (Int.toNat (zMax - zMin + 1)) 1) ^ 2 := by
  have h1 := I.secondFPTASCore_inner_steps_le pHat zMin zMax
  have h2 := I.secondFPTASCore_outer_steps_le pHat zMin zMax
  have hsteps_eq : (I.secondFPTASCore pHat zMin zMax).steps =
      (I.secondFPTASCore pHat zMin zMax).val.innerSteps +
        (I.secondFPTASCore pHat zMin zMax).val.outerSteps := rfl
  let W := max (Int.toNat (zMax - zMin + 1)) 1
  have hn_pos : 1 ≤ n := NeZero.one_le
  have hW_pos : 1 ≤ W := le_max_right _ 1
  have hW_sq : W ≤ W ^ 2 := Nat.le_self_pow (by decide) W
  have hn_cu : n ^ 2 ≤ n ^ 3 := by
    calc n ^ 2 = n ^ 2 * 1 := by ring
      _ ≤ n ^ 2 * n := Nat.mul_le_mul_left _ hn_pos
      _ = n ^ 3 := by ring
  have hinner_cu : 54 * n ^ 2 * W ≤ 54 * n ^ 3 * W ^ 2 := by gcongr
  rw [hsteps_eq]
  calc (I.secondFPTASCore pHat zMin zMax).val.innerSteps +
          (I.secondFPTASCore pHat zMin zMax).val.outerSteps
      ≤ 54 * n ^ 2 * W + 115 * n ^ 3 * W ^ 2 := Nat.add_le_add h1 h2
    _ ≤ 54 * n ^ 3 * W ^ 2 + 115 * n ^ 3 * W ^ 2 := Nat.add_le_add_right hinner_cu _
    _ = 169 * n ^ 3 * W ^ 2 := by ring

private theorem profitLevels_eq_width [NeZero n] (LB : ℤ) (ε : ℝ) :
    I.profitLevels LB ε = Int.toNat (I.zMax LB ε - I.zMin LB ε + 1) := by
  rw [profitLevels_def, Int.card_Icc]
  congr 1
  omega

/-- **Theorem 6.3, inner phase `Cslib.CostIsBigO` bound over actual execution steps**:
Phase 1 (color-sorting & grouping) and Phase 2 (all bucket inner DPs + triple extraction) execute
in $O(n^2 \Pi)$ steps. -/
theorem secondFPTASExec_inner_work_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 2 * (p.2 : ℝ))
      (fun inp : SecondFPTASInnerInput ↦
        (inp.n,
          let _ : NeZero inp.n := ⟨Nat.pos_iff_ne_zero.mp inp.hn⟩;
          inp.inst.profitLevels inp.LB inp.ε))
      (fun inp ↦
        let _ : NeZero inp.n := ⟨Nat.pos_iff_ne_zero.mp inp.hn⟩;
        (inp.inst.secondFPTASExec inp.LB inp.ε).val.innerSteps) := by
  refine ⟨fun p : ℕ × ℕ ↦ 54 * (p.1 : ℝ) ^ 2 * max (p.2 : ℝ) 1, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    dsimp only
    have h1 : (p.1 : ℝ) ≤ (q.1 : ℝ) := Nat.cast_le.mpr hpq.1
    have h2 : max (p.2 : ℝ) 1 ≤ max (q.2 : ℝ) 1 :=
      max_le_max (Nat.cast_le.mpr hpq.2) (le_refl 1)
    gcongr
  · intro p; positivity
  · rw [Asymptotics.isBigO_iff]
    refine ⟨54, Filter.eventually_atTop.mpr ⟨(0, 1), fun p hp ↦ ?_⟩⟩
    have hp2 : (1 : ℝ) ≤ (p.2 : ℝ) := Nat.one_le_cast.mpr hp.2
    have hmax : max (p.2 : ℝ) 1 = (p.2 : ℝ) := max_eq_left hp2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hmax]
    linarith
  · intro inp
    rcases inp with ⟨n', m', I', LB', ε', hn'⟩
    let _ : NeZero n' := ⟨Nat.pos_iff_ne_zero.mp hn'⟩
    dsimp only
    have hle := I'.secondFPTASCore_inner_steps_le
      (I'.secondFPTASScaledProfit LB' ε') (I'.zMin LB' ε') (I'.zMax LB' ε')
    rw [← I'.profitLevels_eq_width LB' ε'] at hle
    rw [I'.secondFPTASExec_val_eq LB' ε']
    have hcast :
        ((I'.secondFPTASCore (I'.secondFPTASScaledProfit LB' ε')
            (I'.zMin LB' ε') (I'.zMax LB' ε')).val.innerSteps : ℝ) ≤
          54 * (n' : ℝ) ^ 2 * ((max (I'.profitLevels LB' ε') 1 : ℕ) : ℝ) := by
      exact_mod_cast hle
    simpa [Nat.cast_max] using hcast

/-- **Theorem 6.3, outer phase `Cslib.CostIsBigO` bound over actual execution steps**:
Phase 3 (outer DP table build, terminal scan, and two-level backtracking) executes in
$O(n^3 \Pi^2)$ steps. -/
theorem secondFPTASExec_outer_work_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 3 * (p.2 : ℝ) ^ 2)
      (fun inp : SecondFPTASOuterInput ↦
        (inp.n,
          let _ : NeZero inp.n := ⟨Nat.pos_iff_ne_zero.mp inp.hn⟩;
          inp.inst.profitLevels inp.LB inp.ε))
      (fun inp ↦
        let _ : NeZero inp.n := ⟨Nat.pos_iff_ne_zero.mp inp.hn⟩;
        (inp.inst.secondFPTASExec inp.LB inp.ε).val.outerSteps) := by
  refine ⟨fun p : ℕ × ℕ ↦ 115 * (p.1 : ℝ) ^ 3 * (max (p.2 : ℝ) 1) ^ 2,
    ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    dsimp only
    have h1 : (p.1 : ℝ) ≤ (q.1 : ℝ) := Nat.cast_le.mpr hpq.1
    have h2 : max (p.2 : ℝ) 1 ≤ max (q.2 : ℝ) 1 :=
      max_le_max (Nat.cast_le.mpr hpq.2) (le_refl 1)
    gcongr
  · intro p; positivity
  · rw [Asymptotics.isBigO_iff]
    refine ⟨115, Filter.eventually_atTop.mpr ⟨(0, 1), fun p hp ↦ ?_⟩⟩
    have hp2 : (1 : ℝ) ≤ (p.2 : ℝ) := Nat.one_le_cast.mpr hp.2
    have hmax : max (p.2 : ℝ) 1 = (p.2 : ℝ) := max_eq_left hp2
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), hmax]
    linarith
  · intro inp
    rcases inp with ⟨n', m', I', LB', ε', hn', _⟩
    let _ : NeZero n' := ⟨Nat.pos_iff_ne_zero.mp hn'⟩
    dsimp only
    have hle := I'.secondFPTASCore_outer_steps_le
      (I'.secondFPTASScaledProfit LB' ε') (I'.zMin LB' ε') (I'.zMax LB' ε')
    rw [← I'.profitLevels_eq_width LB' ε'] at hle
    rw [I'.secondFPTASExec_val_eq LB' ε']
    have hcast :
        ((I'.secondFPTASCore (I'.secondFPTASScaledProfit LB' ε')
            (I'.zMin LB' ε') (I'.zMax LB' ε')).val.outerSteps : ℝ) ≤
          115 * (n' : ℝ) ^ 3 * ((max (I'.profitLevels LB' ε') 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast hle
    simpa [Nat.cast_max] using hcast

private lemma secondFPTASExec_steps_le_core_bound [NeZero n]
    {LB : ℤ} {ε : ℝ} (hLB : 0 < LB) (hp_nonneg : 0 ≤ I.pMax)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (I.secondFPTASExec LB ε).steps ≤
      166 * n ^ 3 * (max (I.profitLevels LB ε) 1) ^ 2 := by
  let pHat := I.secondFPTASScaledProfit LB ε
  let zMin := I.zMin LB ε
  let zMax := I.zMax LB ε
  let W := max (I.profitLevels LB ε) 1
  have hW_eq : W = max (Int.toNat (zMax - zMin + 1)) 1 := by
    dsimp only [W, zMin, zMax]
    rw [← I.profitLevels_eq_width LB ε]
  have h1 := I.secondFPTASCore_inner_steps_le pHat zMin zMax
  have h2 := I.secondFPTASCore_outer_steps_le pHat zMin zMax
  rw [← hW_eq] at h1 h2
  have hsteps_eq : (I.secondFPTASCore pHat zMin zMax).steps =
      (I.secondFPTASCore pHat zMin zMax).val.innerSteps +
        (I.secondFPTASCore pHat zMin zMax).val.outerSteps := rfl
  have hsetup := I.secondFPTASExec_steps_le_setup_add LB ε
  have htot : (I.secondFPTASExec LB ε).steps ≤
      54 * n ^ 2 * W + 115 * n ^ 3 * W ^ 2 + (5 * n + 2) := by
    have hc : (I.secondFPTASCore (I.secondFPTASScaledProfit LB ε)
        (I.zMin LB ε) (I.zMax LB ε)).steps ≤ 54 * n ^ 2 * W + 115 * n ^ 3 * W ^ 2 := by
      change (I.secondFPTASCore pHat zMin zMax).steps ≤ _
      rw [hsteps_eq]
      exact Nat.add_le_add h1 h2
    calc (I.secondFPTASExec LB ε).steps
        ≤ 5 * n + 2 + (I.secondFPTASCore (I.secondFPTASScaledProfit LB ε)
            (I.zMin LB ε) (I.zMax LB ε)).steps := hsetup
      _ ≤ 5 * n + 2 + (54 * n ^ 2 * W + 115 * n ^ 3 * W ^ 2) := Nat.add_le_add_left hc _
      _ = 54 * n ^ 2 * W + 115 * n ^ 3 * W ^ 2 + (5 * n + 2) := Nat.add_comm _ _
  by_cases hn1 : n = 1
  · have hzMin_le : I.zMin LB ε ≤ 0 := by
      rw [I.zMin_def]
      split_ifs
      · exact le_rfl
      · have hden : 0 ≤ I.scaleFactor LB ε := le_of_lt (I.scaleFactor_pos hLB hε_pos)
        have hpR : (0 : ℝ) ≤ (I.pMax : ℝ) := by exact_mod_cast hp_nonneg
        have hnum : -(n : ℝ) * (I.pMax : ℝ) ≤ 0 := by nlinarith
        exact Int.floor_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden)
    have hzMax_ge : 4 ≤ I.zMax LB ε := by
      have hscale : I.scaleFactor LB ε = ε * (LB : ℝ) := by
        rw [scaleFactor_def, hn1]; simp
      have hLB_R : (0 : ℝ) < (LB : ℝ) := Int.cast_pos.mpr hLB
      have h3lt : (3 : ℝ) < (3 * (LB : ℝ)) / I.scaleFactor LB ε := by
        rw [hscale, lt_div_iff₀ (mul_pos hε_pos hLB_R)]
        nlinarith
      have hz3 : (3 : ℤ) < I.zMax LB ε := by
        rw [I.zMax_def]
        split_ifs
        · rw [Int.lt_ceil]
          push_cast
          exact h3lt
        · rw [Int.lt_ceil]
          push_cast
          have hpR : (0 : ℝ) ≤ (I.pMax : ℝ) := by exact_mod_cast hp_nonneg
          have hnum : 3 * (LB : ℝ) ≤ 3 * (LB : ℝ) + (n : ℝ) * (I.pMax : ℝ) := by nlinarith
          exact lt_of_lt_of_le h3lt
            (div_le_div_of_nonneg_right hnum (le_of_lt (I.scaleFactor_pos hLB hε_pos)))
      omega
    have hW_ge5 : 5 ≤ W := by
      have hpi : I.profitLevels LB ε = Int.toNat (I.zMax LB ε - I.zMin LB ε + 1) :=
        I.profitLevels_eq_width LB ε
      have h5_pi : 5 ≤ I.profitLevels LB ε := by omega
      exact le_trans h5_pi (le_max_left _ _)
    have h54 : 54 * W ≤ 11 * W ^ 2 := by nlinarith only [hW_ge5]
    have h7 : 7 ≤ W ^ 2 := by nlinarith only [hW_ge5]
    calc (I.secondFPTASExec LB ε).steps
        ≤ 54 * n ^ 2 * W + 115 * n ^ 3 * W ^ 2 + (5 * n + 2) := htot
      _ = 54 * W + 115 * W ^ 2 + 7 := by rw [hn1]; ring
      _ ≤ 11 * W ^ 2 + 115 * W ^ 2 + W ^ 2 := by omega
      _ ≤ 166 * W ^ 2 := by omega
      _ = 166 * n ^ 3 * W ^ 2 := by rw [hn1]; ring
  · have hn_pos : 1 ≤ n := NeZero.one_le
    have hn2 : 2 ≤ n := by omega
    have hW_pos : 1 ≤ W := le_max_right _ 1
    have h54 : 54 * n ^ 2 * W ≤ 27 * n ^ 3 * W ^ 2 := by
      have h2w : 2 * W ≤ n * W ^ 2 := by nlinarith only [hn2, hW_pos]
      calc 54 * n ^ 2 * W = 27 * n ^ 2 * (2 * W) := by ring
        _ ≤ 27 * n ^ 2 * (n * W ^ 2) := Nat.mul_le_mul_left _ h2w
        _ = 27 * n ^ 3 * W ^ 2 := by ring
    have h5n : 5 * n + 2 ≤ 2 * n ^ 3 * W ^ 2 := by
      have h1_w : 1 ≤ W ^ 2 := by nlinarith only [hW_pos]
      have hn_sq : 2 * n ≤ n ^ 2 := by nlinarith only [hn2]
      have hn_cu : 4 * n ≤ n ^ 3 := by nlinarith only [hn2, hn_sq]
      have h12 : 5 * n + 2 ≤ 2 * n ^ 3 := by linarith
      calc 5 * n + 2 ≤ 2 * n ^ 3 := h12
        _ = (2 * n ^ 3) * 1 := by ring
        _ ≤ (2 * n ^ 3) * W ^ 2 := Nat.mul_le_mul_left _ h1_w
        _ = 2 * n ^ 3 * W ^ 2 := by ring
    calc (I.secondFPTASExec LB ε).steps
        ≤ 54 * n ^ 2 * W + 115 * n ^ 3 * W ^ 2 + (5 * n + 2) := htot
      _ ≤ 27 * n ^ 3 * W ^ 2 + 115 * n ^ 3 * W ^ 2 + 2 * n ^ 3 * W ^ 2 :=
          Nat.add_le_add (Nat.add_le_add h54 le_rfl) h5n
      _ = 144 * n ^ 3 * W ^ 2 := by ring
      _ ≤ 166 * n ^ 3 * W ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

/-- **Theorem 6.3 (executable, nonnegative profits)**:
`secondFPTASExec` executes in at most $4150 \, n^5 / \varepsilon^2$ elementary steps across all
phases. -/
theorem secondFPTASExec_steps_le_nonneg [NeZero n]
    {LB : ℤ} {ε : ℝ} (hLB : 0 < LB) (hε_pos : 0 < ε) (hε_lt : ε < 1)
    (hnonneg : ∀ i : Fin n, 0 ≤ I.profit i) :
    ((I.secondFPTASExec LB ε).steps : ℝ) ≤ 4150 * (n : ℝ) ^ 5 / ε ^ 2 := by
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hp_nonneg : 0 ≤ I.pMax := le_trans (hnonneg ⟨0, NeZero.pos n⟩) (I.profit_le_pMax _)
  have hpi : (I.profitLevels LB ε : ℝ) ≤ 5 * (n : ℝ) / ε :=
    I.secondFPTAS_profitLevels_nonneg_le hLB hε_pos hε_lt hnonneg
  have h1_le : (1 : ℝ) ≤ 5 * (n : ℝ) / ε := by
    rw [le_div_iff₀ hε_pos]
    nlinarith
  have hW : max (I.profitLevels LB ε : ℝ) 1 ≤ 5 * (n : ℝ) / ε := max_le hpi h1_le
  have hW_sq : (max (I.profitLevels LB ε : ℝ) 1) ^ 2 ≤ (5 * (n : ℝ) / ε) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hW 2
  have hcore : ((I.secondFPTASExec LB ε).steps : ℝ) ≤
      166 * (n : ℝ) ^ 3 * (max (I.profitLevels LB ε : ℝ) 1) ^ 2 := by
    have hcast : ((I.secondFPTASExec LB ε).steps : ℝ) ≤
        166 * (n : ℝ) ^ 3 * ((max (I.profitLevels LB ε) 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast I.secondFPTASExec_steps_le_core_bound hLB hp_nonneg hε_pos hε_lt
    simpa [Nat.cast_max] using hcast
  calc
    ((I.secondFPTASExec LB ε).steps : ℝ)
        ≤ 166 * (n : ℝ) ^ 3 * (max (I.profitLevels LB ε : ℝ) 1) ^ 2 := hcore
    _ ≤ 166 * (n : ℝ) ^ 3 * (5 * (n : ℝ) / ε) ^ 2 :=
        mul_le_mul_of_nonneg_left hW_sq (by positivity)
    _ = 4150 * (n : ℝ) ^ 5 / ε ^ 2 := by ring

/-- **Theorem 6.3 (executable, arbitrary integer profits)**:
for arbitrary integer profits satisfying Eq. (2.3) and $p_{\max} \le \mathrm{LB}$,
`secondFPTASExec` executes in at most $10624 \, n^7 / \varepsilon^2$ elementary steps across all
phases. -/
theorem secondFPTASExec_steps_le_general [NeZero n]
    (hrange : I.HasBoundedProfitRange) {LB : ℤ} {ε : ℝ}
    (hLB : I.pMax ≤ LB) (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    ((I.secondFPTASExec LB ε).steps : ℝ) ≤ 10624 * (n : ℝ) ^ 7 / ε ^ 2 := by
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hp_nonneg : 0 ≤ I.pMax := le_of_lt hrange.1
  have hLB_pos : 0 < LB := lt_of_lt_of_le hrange.1 hLB
  have hpi : (I.profitLevels LB ε : ℝ) ≤ 8 * (n : ℝ) ^ 2 / ε :=
    I.secondFPTAS_profitLevels_general_le hrange hLB hε_pos hε_lt
  have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
  have h1_le : (1 : ℝ) ≤ 8 * (n : ℝ) ^ 2 / ε := by
    rw [le_div_iff₀ hε_pos]
    nlinarith
  have hW : max (I.profitLevels LB ε : ℝ) 1 ≤ 8 * (n : ℝ) ^ 2 / ε := max_le hpi h1_le
  have hW_sq : (max (I.profitLevels LB ε : ℝ) 1) ^ 2 ≤ (8 * (n : ℝ) ^ 2 / ε) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hW 2
  have hcore : ((I.secondFPTASExec LB ε).steps : ℝ) ≤
      166 * (n : ℝ) ^ 3 * (max (I.profitLevels LB ε : ℝ) 1) ^ 2 := by
    have hcast : ((I.secondFPTASExec LB ε).steps : ℝ) ≤
        166 * (n : ℝ) ^ 3 * ((max (I.profitLevels LB ε) 1 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast I.secondFPTASExec_steps_le_core_bound hLB_pos hp_nonneg hε_pos hε_lt
    simpa [Nat.cast_max] using hcast
  calc
    ((I.secondFPTASExec LB ε).steps : ℝ)
        ≤ 166 * (n : ℝ) ^ 3 * (max (I.profitLevels LB ε : ℝ) 1) ^ 2 := hcore
    _ ≤ 166 * (n : ℝ) ^ 3 * (8 * (n : ℝ) ^ 2 / ε) ^ 2 :=
        mul_le_mul_of_nonneg_left hW_sq (by positivity)
    _ = 10624 * (n : ℝ) ^ 7 / ε ^ 2 := by ring

/-- **Theorem 6.3, formal $O(n^5 / \varepsilon^2)$ `Cslib.CostIsBigO` bound over execution steps
(nonnegative profits)** of `secondFPTASExec`. -/
theorem secondFPTASExec_work_nonneg_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 5 * (p.2 : ℝ) ^ 2)
      (fun inp : SecondFPTASNonnegInput ↦ (inp.n, Nat.ceil (1 / inp.ε)))
      (fun inp ↦
        let _ : NeZero inp.n := ⟨Nat.pos_iff_ne_zero.mp inp.hn⟩;
        (inp.inst.secondFPTASExec inp.LB inp.ε).steps) := by
  refine ⟨fun p : ℕ × ℕ ↦ 4150 * (p.1 : ℝ) ^ 5 * (p.2 : ℝ) ^ 2, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    dsimp only
    have h1 : (p.1 : ℝ) ≤ (q.1 : ℝ) := Nat.cast_le.mpr hpq.1
    have h2 : (p.2 : ℝ) ≤ (q.2 : ℝ) := Nat.cast_le.mpr hpq.2
    gcongr
  · intro p; positivity
  · simpa only [mul_assoc] using
      (Asymptotics.isBigO_refl (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 5 * (p.2 : ℝ) ^ 2)
        Filter.atTop).const_mul_left 4150
  · intro inp
    rcases inp with ⟨n', m', I', LB', ε', hn', _, hnonneg, hLB, hε_pos, hε_lt⟩
    let _ : NeZero n' := ⟨Nat.pos_iff_ne_zero.mp hn'⟩
    dsimp only
    have hwork := I'.secondFPTASExec_steps_le_nonneg hLB hε_pos hε_lt hnonneg
    have hceil : 1 / ε' ≤ (Nat.ceil (1 / ε') : ℝ) := Nat.le_ceil (1 / ε')
    have hsq : 1 / ε' ^ 2 ≤ (Nat.ceil (1 / ε') : ℝ) ^ 2 := by
      have h1 : (1 / ε') ^ 2 ≤ (Nat.ceil (1 / ε') : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hceil 2
      simpa [div_pow] using h1
    calc ((I'.secondFPTASExec LB' ε').steps : ℝ)
        ≤ 4150 * (n' : ℝ) ^ 5 / ε' ^ 2 := hwork
      _ = 4150 * (n' : ℝ) ^ 5 * (1 / ε' ^ 2) := by ring
      _ ≤ 4150 * (n' : ℝ) ^ 5 * (Nat.ceil (1 / ε') : ℝ) ^ 2 := by gcongr

/-- **Theorem 6.3, formal $O(n^7 / \varepsilon^2)$ `Cslib.CostIsBigO` bound over execution steps
(arbitrary integer profits)** of `secondFPTASExec`. -/
theorem secondFPTASExec_work_general_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 7 * (p.2 : ℝ) ^ 2)
      (fun inp : SecondFPTASGeneralInput ↦ (inp.n, Nat.ceil (1 / inp.ε)))
      (fun inp ↦
        let _ : NeZero inp.n := ⟨Nat.pos_iff_ne_zero.mp inp.hn⟩;
        (inp.inst.secondFPTASExec inp.LB inp.ε).steps) := by
  refine ⟨fun p : ℕ × ℕ ↦ 10624 * (p.1 : ℝ) ^ 7 * (p.2 : ℝ) ^ 2, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    dsimp only
    have h1 : (p.1 : ℝ) ≤ (q.1 : ℝ) := Nat.cast_le.mpr hpq.1
    have h2 : (p.2 : ℝ) ≤ (q.2 : ℝ) := Nat.cast_le.mpr hpq.2
    gcongr
  · intro p; positivity
  · simpa only [mul_assoc] using
      (Asymptotics.isBigO_refl (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 7 * (p.2 : ℝ) ^ 2)
        Filter.atTop).const_mul_left 10624
  · intro inp
    rcases inp with ⟨n', m', I', LB', ε', hn', _, hgen, hε_pos, hε_lt⟩
    let _ : NeZero n' := ⟨Nat.pos_iff_ne_zero.mp hn'⟩
    dsimp only
    obtain ⟨hrange, hLB⟩ := hgen inferInstance
    have hwork := I'.secondFPTASExec_steps_le_general hrange hLB hε_pos hε_lt
    have hceil : 1 / ε' ≤ (Nat.ceil (1 / ε') : ℝ) := Nat.le_ceil (1 / ε')
    have hsq : 1 / ε' ^ 2 ≤ (Nat.ceil (1 / ε') : ℝ) ^ 2 := by
      have h1 : (1 / ε') ^ 2 ≤ (Nat.ceil (1 / ε') : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hceil 2
      simpa [div_pow] using h1
    calc ((I'.secondFPTASExec LB' ε').steps : ℝ)
        ≤ 10624 * (n' : ℝ) ^ 7 / ε' ^ 2 := hwork
      _ = 10624 * (n' : ℝ) ^ 7 * (1 / ε' ^ 2) := by ring
      _ ≤ 10624 * (n' : ℝ) ^ 7 * (Nat.ceil (1 / ε') : ℝ) ^ 2 := by gcongr

/-! ### End-to-End Computable Algorithm 6.2 (`secondFPTASFullExec`) -/

/-- Valid input bundle for end-to-end computable Algorithm 6.2 with nonnegative profits. -/
structure SecondFPTASFullNonnegInput where
  /-- Number of items $n \ge 1$. -/
  n : ℕ
  /-- Number of colors $m$. -/
  m : ℕ
  /-- Colored knapsack instance. -/
  inst : ColoredKnapsack n m
  /-- Rational accuracy parameter $\varepsilon \in (0, 1)$. -/
  ε : ℚ
  /-- Nonempty item set $n \ge 1$. -/
  hn : 1 ≤ n
  /-- Item weights bounded by capacity $w_i \le b$. -/
  hw : ∀ i : Fin n, inst.weight i ≤ inst.capacity
  /-- Nonnegativity of all item profits. -/
  hnonneg : ∀ i : Fin n, 0 ≤ inst.profit i
  /-- Positive maximum profit $0 < p_{\max}$. -/
  hpMax : ∃ i : Fin n, 0 < inst.profit i
  /-- Positivity of $\varepsilon$. -/
  hε_pos : 0 < ε
  /-- Upper bound $\varepsilon < 1$. -/
  hε_lt : ε < 1

/-- Valid input bundle for end-to-end computable Algorithm 6.2 with arbitrary integer profits. -/
structure SecondFPTASFullGeneralInput where
  /-- Number of items $n \ge 1$. -/
  n : ℕ
  /-- Number of colors $m$. -/
  m : ℕ
  /-- Colored knapsack instance. -/
  inst : ColoredKnapsack n m
  /-- Rational accuracy parameter $\varepsilon \in (0, 1)$. -/
  ε : ℚ
  /-- Nonempty item set $n \ge 1$. -/
  hn : 1 ≤ n
  /-- Item weights bounded by capacity $w_i \le b$. -/
  hw : ∀ i : Fin n, inst.weight i ≤ inst.capacity
  /-- Bounded profit range Eq. (2.3). -/
  hrange :
    let _ : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
    inst.HasBoundedProfitRange
  /-- Positivity of $\varepsilon$. -/
  hε_pos : 0 < ε
  /-- Upper bound $\varepsilon < 1$. -/
  hε_lt : ε < 1

/-- Computable rational scaling factor $\lambda = \varepsilon \cdot \mathrm{LB} / n$. -/
@[expose] def secondFPTASScaleFactorQ (n : ℕ) (LB : ℤ) (ε : ℚ) : ℚ :=
  ε * (LB : ℚ) / (n : ℚ)

/-- Computable rational profit-window endpoint helper `[zMin, zMax]` for `secondFPTASFullExec`. -/
@[expose] def secondFPTASMkWindowQ (LB : ℤ) (ε : ℚ) (allNonneg : Bool) (pmax : ℤ) :
    ℤ × ℤ :=
  let lam := secondFPTASScaleFactorQ n LB ε
  (if allNonneg then 0 else ⌊-(n : ℚ) * (pmax : ℚ) / lam⌋,
   if allNonneg then ⌈((3 * LB : ℤ) : ℚ) / lam⌉
   else ⌈(((3 * LB : ℤ) + (n : ℤ) * pmax : ℤ) : ℚ) / lam⌉)

/-- End-to-end computable step-counted implementation of Algorithm 6.2 taking only `(I, ε : ℚ)`:
runs the $O(n)$ LP solver and rounding pass (`lpLowerBoundExec`) to obtain $\mathrm{LB}$,
executes $O(n)$ profit-window and scaling setup (`profitWindowSetupTimed`), and runs
`secondFPTASCore`. -/
@[expose] def secondFPTASFullExec [NeZero n] (ε : ℚ) : Timed (SecondFPTASExecOutput n) :=
  I.lpLowerBoundExec.bind fun LB ↦
    if 0 < LB ∧ 0 < ε then
      (profitWindowSetupTimed I.profit (secondFPTASMkWindowQ (n := n) LB ε)
        (fun pi ↦ ⌊(pi : ℚ) / secondFPTASScaleFactorQ n LB ε⌋)).bind fun res ↦
          I.secondFPTASCore res.1 res.2.1 res.2.2
    else
      Timed.pure ⟨∅, 0, 0⟩

theorem secondFPTASFullExec_def [NeZero n] (ε : ℚ) :
    I.secondFPTASFullExec ε =
      I.lpLowerBoundExec.bind fun LB ↦
        if 0 < LB ∧ 0 < ε then
          (profitWindowSetupTimed I.profit (secondFPTASMkWindowQ (n := n) LB ε)
            (fun pi ↦ ⌊(pi : ℚ) / secondFPTASScaleFactorQ n LB ε⌋)).bind fun res ↦
              I.secondFPTASCore res.1 res.2.1 res.2.2
        else
          Timed.pure ⟨∅, 0, 0⟩ := rfl

private lemma rat_floor_eq_real_floor' (q : ℚ) : ⌊(q : ℝ)⌋ = ⌊q⌋ :=
  Int.floor_eq_iff.mpr ⟨by exact_mod_cast Int.floor_le q, by exact_mod_cast Int.lt_floor_add_one q⟩

private lemma rat_ceil_eq_real_ceil' (q : ℚ) : ⌈(q : ℝ)⌉ = ⌈q⌉ :=
  Int.ceil_eq_iff.mpr
    ⟨sub_lt_iff_lt_add.mpr (by exact_mod_cast Int.ceil_lt_add_one q),
     by exact_mod_cast Int.le_ceil q⟩

private lemma secondFPTASFullExec_eq_secondFPTASExec [NeZero n] {ε : ℚ}
    (hLB : 0 < I.lpLowerBoundExec.val) (hε : 0 < ε) :
    (I.secondFPTASFullExec ε).val =
      (I.secondFPTASExec I.lpLowerBoundExec.val (ε : ℝ)).val ∧
    (I.secondFPTASFullExec ε).steps =
      I.lpLowerBoundExec.steps +
        (I.secondFPTASExec I.lpLowerBoundExec.val (ε : ℝ)).steps := by
  have hsetup :
      profitWindowSetupTimed I.profit
          (secondFPTASMkWindowQ (n := n) I.lpLowerBoundExec.val ε)
          (fun pi ↦ ⌊(pi : ℚ) / secondFPTASScaleFactorQ n I.lpLowerBoundExec.val ε⌋) =
        profitWindowSetupTimed I.profit
          (fun allNonneg pmax ↦
            (if allNonneg then 0
             else ⌊-(n : ℝ) * (pmax : ℝ) / I.scaleFactor I.lpLowerBoundExec.val (ε : ℝ)⌋,
             if allNonneg then
               ⌈((3 * I.lpLowerBoundExec.val : ℤ) : ℝ) /
                 I.scaleFactor I.lpLowerBoundExec.val (ε : ℝ)⌉
             else
               ⌈(((3 * I.lpLowerBoundExec.val : ℤ) + (n : ℤ) * pmax : ℤ) : ℝ) /
                 I.scaleFactor I.lpLowerBoundExec.val (ε : ℝ)⌉))
          (fun pi ↦ ⌊(pi : ℝ) / I.scaleFactor I.lpLowerBoundExec.val (ε : ℝ)⌋) := by
    have hlam : ((secondFPTASScaleFactorQ n I.lpLowerBoundExec.val ε : ℚ) : ℝ) =
        I.scaleFactor I.lpLowerBoundExec.val (ε : ℝ) := by
      rw [secondFPTASScaleFactorQ, scaleFactor_def]
      push_cast
      rfl
    have h1 :
        secondFPTASMkWindowQ (n := n) I.lpLowerBoundExec.val ε =
          fun allNonneg pmax ↦
            (if allNonneg then 0
             else ⌊-(n : ℝ) * (pmax : ℝ) / I.scaleFactor I.lpLowerBoundExec.val (ε : ℝ)⌋,
             if allNonneg then
               ⌈((3 * I.lpLowerBoundExec.val : ℤ) : ℝ) /
                 I.scaleFactor I.lpLowerBoundExec.val (ε : ℝ)⌉
             else
               ⌈(((3 * I.lpLowerBoundExec.val : ℤ) + (n : ℤ) * pmax : ℤ) : ℝ) /
                 I.scaleFactor I.lpLowerBoundExec.val (ε : ℝ)⌉) := by
      funext allNonneg pmax
      dsimp only [secondFPTASMkWindowQ]
      refine Prod.ext ?_ ?_
      · cases allNonneg
        · simp only [Bool.false_eq_true, ↓reduceIte, ← rat_floor_eq_real_floor', ← hlam]
          push_cast; rfl
        · rfl
      · cases allNonneg
        · simp only [Bool.false_eq_true, ↓reduceIte, ← rat_ceil_eq_real_ceil', ← hlam]
          push_cast; rfl
        · simp only [↓reduceIte, ← rat_ceil_eq_real_ceil', ← hlam]
          push_cast; rfl
    have h2 :
        (fun pi : ℤ ↦ ⌊(pi : ℚ) / secondFPTASScaleFactorQ n I.lpLowerBoundExec.val ε⌋) =
          (fun pi : ℤ ↦ ⌊(pi : ℝ) / I.scaleFactor I.lpLowerBoundExec.val (ε : ℝ)⌋) := by
      funext pi
      rw [← rat_floor_eq_real_floor', ← hlam]
      push_cast; rfl
    rw [h1, h2]
  rw [I.secondFPTASFullExec_def, I.secondFPTASExec_def]
  simp only [Timed.bind_val, Timed.bind_steps, hLB, hε, and_self, ↓reduceIte]
  rw [hsetup]
  exact ⟨rfl, rfl⟩

/-- End-to-end computable Algorithm 6.2 always returns a feasible $\mathrm{ColKP}$ solution. -/
theorem secondFPTASFullExec_isFeasible [NeZero n] (ε : ℚ) :
    I.IsFeasible (I.secondFPTASFullExec ε).val.sol := by
  rw [I.secondFPTASFullExec_def, Timed.bind_val]
  split_ifs
  · simp only [Timed.bind_val]
    exact I.secondFPTASCore_isFeasible _ _ _
  · exact I.isFeasible_empty

/-- **Proposition 6.2 (end-to-end computable)**: for every $\varepsilon \in (0, 1) \cap \mathbb{Q}$,
`secondFPTASFullExec` computes $\mathrm{LB}$ via `lpLowerBoundExec` and returns a feasible solution
with profit at least $(1 - \varepsilon)\mathrm{OPT}$. -/
theorem secondFPTASFullExec_approx_guarantee [NeZero n]
    (hw : ∀ i : Fin n, I.weight i ≤ I.capacity) (hrange : I.HasBoundedProfitRange)
    {ε : ℚ} (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (1 - (ε : ℝ)) * (I.opt : ℝ) ≤ (I.totalProfit (I.secondFPTASFullExec ε).val.sol : ℝ) := by
  have hLB_lo : I.pMax ≤ I.lpLowerBoundExec.val := I.pMax_le_lpLowerBoundExec
  have hLB_pos : 0 < I.lpLowerBoundExec.val := lt_of_lt_of_le hrange.1 hLB_lo
  have heq := (I.secondFPTASFullExec_eq_secondFPTASExec hLB_pos hε_pos).1
  rw [heq]
  exact I.secondFPTASExec_approx_guarantee hrange hLB_lo (I.lpLowerBoundExec_le_opt hw)
    I.opt_le_three_mul_lpLowerBoundExec (by exact_mod_cast hε_pos) (by exact_mod_cast hε_lt)

/-- **Theorem 6.3 (end-to-end computable, nonnegative profits)**: `secondFPTASFullExec` executes
in at most $3400016325 \, n^5 / \varepsilon^2$ elementary steps across all phases including the
$O(n)$ LP solver, `lpRoundPostExecQ`, profit-window setup, inner/outer DP, and two-level
backtracking. -/
theorem secondFPTASFullExec_steps_le_nonneg [NeZero n]
    (hnonneg : ∀ i : Fin n, 0 ≤ I.profit i) (hp_pos : 0 < I.pMax)
    {ε : ℚ} (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    ((I.secondFPTASFullExec ε).steps : ℝ) ≤ 3400016325 * (n : ℝ) ^ 5 / (ε : ℝ) ^ 2 := by
  have hLB_pos : 0 < I.lpLowerBoundExec.val := lt_of_lt_of_le hp_pos I.pMax_le_lpLowerBoundExec
  have heq := (I.secondFPTASFullExec_eq_secondFPTASExec hLB_pos hε_pos).2
  have h1 : ((I.lpLowerBoundExec).steps : ℝ) ≤ 1700012048 * (n : ℝ) + 1700000127 := by
    exact_mod_cast I.lpLowerBoundExec_steps_le
  have hεR_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε_pos
  have hεR_lt : (ε : ℝ) < 1 := by exact_mod_cast hε_lt
  have h2 := I.secondFPTASExec_steps_le_nonneg hLB_pos hεR_pos hεR_lt hnonneg
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hε2_pos : (0 : ℝ) < (ε : ℝ) ^ 2 := sq_pos_of_pos hεR_pos
  have hε2_lt : (ε : ℝ) ^ 2 < 1 := by nlinarith
  have hn5_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ hn_pos
  have hn4_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn_pos
  have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 5 / (ε : ℝ) ^ 2 := by
    rw [le_div_iff₀ hε2_pos]
    have hn_n5 : (n : ℝ) ≤ (n : ℝ) ^ 5 := by
      calc (n : ℝ) = (n : ℝ) * 1 := by ring
        _ ≤ (n : ℝ) * (n : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hn4_ge1 (by positivity)
        _ = (n : ℝ) ^ 5 := by ring
    nlinarith
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ 5 / (ε : ℝ) ^ 2 := by
    rw [le_div_iff₀ hε2_pos]
    nlinarith
  calc ((I.secondFPTASFullExec ε).steps : ℝ)
      = ((I.lpLowerBoundExec).steps : ℝ) +
          ((I.secondFPTASExec I.lpLowerBoundExec.val (ε : ℝ)).steps : ℝ) := by
        rw [heq, Nat.cast_add]
    _ ≤ (1700012048 * (n : ℝ) + 1700000127) + 4150 * (n : ℝ) ^ 5 / (ε : ℝ) ^ 2 :=
        add_le_add h1 h2
    _ ≤ (1700012048 * ((n : ℝ) ^ 5 / (ε : ℝ) ^ 2) +
          1700000127 * ((n : ℝ) ^ 5 / (ε : ℝ) ^ 2)) +
          4150 * (n : ℝ) ^ 5 / (ε : ℝ) ^ 2 :=
        add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left hn_le (by norm_num))
            (le_mul_of_one_le_right (by norm_num) h1_le))
          le_rfl
    _ = 3400016325 * (n : ℝ) ^ 5 / (ε : ℝ) ^ 2 := by ring

/-- **Theorem 6.3 (end-to-end computable, arbitrary integer profits)**: `secondFPTASFullExec`
executes in at most $3400022799 \, n^7 / \varepsilon^2$ elementary steps across all phases. -/
theorem secondFPTASFullExec_steps_le_general [NeZero n]
    (hrange : I.HasBoundedProfitRange) {ε : ℚ} (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    ((I.secondFPTASFullExec ε).steps : ℝ) ≤ 3400022799 * (n : ℝ) ^ 7 / (ε : ℝ) ^ 2 := by
  have hLB_lo : I.pMax ≤ I.lpLowerBoundExec.val := I.pMax_le_lpLowerBoundExec
  have hLB_pos : 0 < I.lpLowerBoundExec.val := lt_of_lt_of_le hrange.1 hLB_lo
  have heq := (I.secondFPTASFullExec_eq_secondFPTASExec hLB_pos hε_pos).2
  have h1 : ((I.lpLowerBoundExec).steps : ℝ) ≤ 1700012048 * (n : ℝ) + 1700000127 := by
    exact_mod_cast I.lpLowerBoundExec_steps_le
  have hεR_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε_pos
  have hεR_lt : (ε : ℝ) < 1 := by exact_mod_cast hε_lt
  have h2 := I.secondFPTASExec_steps_le_general hrange hLB_lo hεR_pos hεR_lt
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hε2_pos : (0 : ℝ) < (ε : ℝ) ^ 2 := sq_pos_of_pos hεR_pos
  have hε2_lt : (ε : ℝ) ^ 2 < 1 := by nlinarith
  have hn7_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 7 := one_le_pow₀ hn_pos
  have hn6_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ hn_pos
  have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 7 / (ε : ℝ) ^ 2 := by
    rw [le_div_iff₀ hε2_pos]
    have hn_n7 : (n : ℝ) ≤ (n : ℝ) ^ 7 := by
      calc (n : ℝ) = (n : ℝ) * 1 := by ring
        _ ≤ (n : ℝ) * (n : ℝ) ^ 6 := mul_le_mul_of_nonneg_left hn6_ge1 (by positivity)
        _ = (n : ℝ) ^ 7 := by ring
    nlinarith
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ 7 / (ε : ℝ) ^ 2 := by
    rw [le_div_iff₀ hε2_pos]
    nlinarith
  calc ((I.secondFPTASFullExec ε).steps : ℝ)
      = ((I.lpLowerBoundExec).steps : ℝ) +
          ((I.secondFPTASExec I.lpLowerBoundExec.val (ε : ℝ)).steps : ℝ) := by
        rw [heq, Nat.cast_add]
    _ ≤ (1700012048 * (n : ℝ) + 1700000127) + 10624 * (n : ℝ) ^ 7 / (ε : ℝ) ^ 2 :=
        add_le_add h1 h2
    _ ≤ (1700012048 * ((n : ℝ) ^ 7 / (ε : ℝ) ^ 2) +
          1700000127 * ((n : ℝ) ^ 7 / (ε : ℝ) ^ 2)) +
          10624 * (n : ℝ) ^ 7 / (ε : ℝ) ^ 2 :=
        add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left hn_le (by norm_num))
            (le_mul_of_one_le_right (by norm_num) h1_le))
          le_rfl
    _ = 3400022799 * (n : ℝ) ^ 7 / (ε : ℝ) ^ 2 := by ring

/-- **Theorem 6.3, formal $O(n^5 / \varepsilon^2)$ `Cslib.CostIsBigO` bound over execution steps
(nonnegative profits)** of the end-to-end computable `secondFPTASFullExec`. -/
theorem secondFPTASFullExec_work_nonneg_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 5 * (p.2 : ℝ) ^ 2)
      (fun inp : SecondFPTASFullNonnegInput ↦ (inp.n, Nat.ceil (1 / (inp.ε : ℝ))))
      (fun inp ↦
        let _ : NeZero inp.n := ⟨Nat.pos_iff_ne_zero.mp inp.hn⟩
        (inp.inst.secondFPTASFullExec inp.ε).steps) := by
  refine ⟨fun p : ℕ × ℕ ↦ 3400016325 * (p.1 : ℝ) ^ 5 * (p.2 : ℝ) ^ 2, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    dsimp only
    have h1 : (p.1 : ℝ) ≤ (q.1 : ℝ) := Nat.cast_le.mpr hpq.1
    have h2 : (p.2 : ℝ) ≤ (q.2 : ℝ) := Nat.cast_le.mpr hpq.2
    gcongr
  · intro p; positivity
  · simpa only [mul_assoc] using
      (Asymptotics.isBigO_refl (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 5 * (p.2 : ℝ) ^ 2)
        Filter.atTop).const_mul_left 3400016325
  · intro inp
    rcases inp with ⟨n', m', I', ε', hn', _, hnonneg, ⟨i0, hi0⟩, hε_pos, hε_lt⟩
    let _ : NeZero n' := ⟨Nat.pos_iff_ne_zero.mp hn'⟩
    dsimp only
    have hp_pos : 0 < I'.pMax := lt_of_lt_of_le hi0 (I'.profit_le_pMax i0)
    have hwork := I'.secondFPTASFullExec_steps_le_nonneg hnonneg hp_pos hε_pos hε_lt
    have hceil : 1 / (ε' : ℝ) ≤ (Nat.ceil (1 / (ε' : ℝ)) : ℝ) := Nat.le_ceil (1 / (ε' : ℝ))
    have hsq : 1 / (ε' : ℝ) ^ 2 ≤ (Nat.ceil (1 / (ε' : ℝ)) : ℝ) ^ 2 := by
      have h1 : (1 / (ε' : ℝ)) ^ 2 ≤ (Nat.ceil (1 / (ε' : ℝ)) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hceil 2
      simpa [div_pow] using h1
    calc ((I'.secondFPTASFullExec ε').steps : ℝ)
        ≤ 3400016325 * (n' : ℝ) ^ 5 / (ε' : ℝ) ^ 2 := hwork
      _ = 3400016325 * (n' : ℝ) ^ 5 * (1 / (ε' : ℝ) ^ 2) := by ring
      _ ≤ 3400016325 * (n' : ℝ) ^ 5 * (Nat.ceil (1 / (ε' : ℝ)) : ℝ) ^ 2 := by gcongr

/-- **Theorem 6.3, formal $O(n^7 / \varepsilon^2)$ `Cslib.CostIsBigO` bound over execution steps
(arbitrary integer profits)** of the end-to-end computable `secondFPTASFullExec`. -/
theorem secondFPTASFullExec_work_general_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 7 * (p.2 : ℝ) ^ 2)
      (fun inp : SecondFPTASFullGeneralInput ↦ (inp.n, Nat.ceil (1 / (inp.ε : ℝ))))
      (fun inp ↦
        let _ : NeZero inp.n := ⟨Nat.pos_iff_ne_zero.mp inp.hn⟩
        (inp.inst.secondFPTASFullExec inp.ε).steps) := by
  refine ⟨fun p : ℕ × ℕ ↦ 3400022799 * (p.1 : ℝ) ^ 7 * (p.2 : ℝ) ^ 2, ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    dsimp only
    have h1 : (p.1 : ℝ) ≤ (q.1 : ℝ) := Nat.cast_le.mpr hpq.1
    have h2 : (p.2 : ℝ) ≤ (q.2 : ℝ) := Nat.cast_le.mpr hpq.2
    gcongr
  · intro p; positivity
  · simpa only [mul_assoc] using
      (Asymptotics.isBigO_refl (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 7 * (p.2 : ℝ) ^ 2)
        Filter.atTop).const_mul_left 3400022799
  · intro inp
    rcases inp with ⟨n', m', I', ε', hn', _, hrange, hε_pos, hε_lt⟩
    let _ : NeZero n' := ⟨Nat.pos_iff_ne_zero.mp hn'⟩
    dsimp only
    have hwork := I'.secondFPTASFullExec_steps_le_general hrange hε_pos hε_lt
    have hceil : 1 / (ε' : ℝ) ≤ (Nat.ceil (1 / (ε' : ℝ)) : ℝ) := Nat.le_ceil (1 / (ε' : ℝ))
    have hsq : 1 / (ε' : ℝ) ^ 2 ≤ (Nat.ceil (1 / (ε' : ℝ)) : ℝ) ^ 2 := by
      have h1 : (1 / (ε' : ℝ)) ^ 2 ≤ (Nat.ceil (1 / (ε' : ℝ)) : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hceil 2
      simpa [div_pow] using h1
    calc ((I'.secondFPTASFullExec ε').steps : ℝ)
        ≤ 3400022799 * (n' : ℝ) ^ 7 / (ε' : ℝ) ^ 2 := hwork
      _ = 3400022799 * (n' : ℝ) ^ 7 * (1 / (ε' : ℝ) ^ 2) := by ring
      _ ≤ 3400022799 * (n' : ℝ) ^ 7 * (Nat.ceil (1 / (ε' : ℝ)) : ℝ) ^ 2 := by gcongr

end ColoredKnapsack

/-! ### Worked Non-Vacuity Witness on Example 1.1 -/

private theorem runningExample_hasBoundedProfitRange_second :
    runningExample.HasBoundedProfitRange := by
  rw [ColoredKnapsack.hasBoundedProfitRange_iff]
  have hp : runningExample.pMax = 12 := by decide
  rw [hp]
  refine ⟨by omega, ?_⟩
  decide

/-- Non-vacuity witness for `secondFPTASExec` on `runningExample` with `LB = 12`, `ε = 1 / 2`:
returns a feasible solution of profit at least `17 / 2` with a positive step count bounded by
`4150 * 5 ^ 5 / (1 / 2) ^ 2`. -/
theorem runningExample_secondFPTASExec_half :
    runningExample.IsFeasible (runningExample.secondFPTASExec 12 (1 / 2)).val.sol ∧
    (17 / 2 : ℝ) ≤
      (runningExample.totalProfit (runningExample.secondFPTASExec 12 (1 / 2)).val.sol : ℝ) ∧
    0 < (runningExample.secondFPTASExec 12 (1 / 2)).steps ∧
    ((runningExample.secondFPTASExec 12 (1 / 2)).steps : ℝ) ≤
      4150 * (5 : ℝ) ^ 5 / (1 / 2) ^ 2 := by
  have hp : runningExample.pMax = 12 := by decide
  have hopt : runningExample.opt = 17 := runningExample_isOptimal_star.2.2.2
  have hguar := runningExample.secondFPTASExec_approx_guarantee (LB := 12) (ε := 1 / 2)
    runningExample_hasBoundedProfitRange_second
    (by rw [hp]) (by omega) (by omega)
    (by norm_num) (by norm_num)
  rw [hopt] at hguar
  have hall : ∀ i : Fin 5, 0 ≤ runningExample.profit i := by decide
  have hsteps := runningExample.secondFPTASExec_steps_le_nonneg (LB := 12) (ε := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) hall
  have hpos : 0 < (runningExample.secondFPTASExec 12 (1 / 2)).steps := by
    have hge := runningExample.secondFPTASExec_steps_ge_core 12 (1 / 2)
    rw [ColoredKnapsack.secondFPTASCore_def] at hge
    dsimp only at hge
    have hgrp_pos : 0 < runningExample.groupByColorTimed.steps := by
      rw [ColoredKnapsack.groupByColorTimed_def]
      simp only [Timed.tick_steps, Timed.bind_steps]
      omega
    omega
  refine ⟨runningExample.secondFPTASExec_isFeasible 12 (1 / 2), ?_, hpos, hsteps⟩
  linarith

/-- Non-vacuity witness for the end-to-end computable `secondFPTASFullExec` on `runningExample`
with `ε = 1 / 2`: computes `LB = 12` internally via `lpLowerBoundExec` and returns a feasible
solution of profit at least `17 / 2` in positively many steps bounded by
`3400016325 * 5 ^ 5 / (1 / 2) ^ 2`. -/
theorem runningExample_secondFPTASFullExec_half :
    runningExample.IsFeasible (runningExample.secondFPTASFullExec (1 / 2)).val.sol ∧
    (17 / 2 : ℝ) ≤
      (runningExample.totalProfit (runningExample.secondFPTASFullExec (1 / 2)).val.sol : ℝ) ∧
    0 < (runningExample.secondFPTASFullExec (1 / 2)).steps ∧
    ((runningExample.secondFPTASFullExec (1 / 2)).steps : ℝ) ≤
      3400016325 * (5 : ℝ) ^ 5 / (1 / 2) ^ 2 := by
  have hp : runningExample.pMax = 12 := by decide
  have hopt : runningExample.opt = 17 := runningExample_isOptimal_star.2.2.2
  have hguar := runningExample.secondFPTASFullExec_approx_guarantee
    (by decide) runningExample_hasBoundedProfitRange_second (ε := 1 / 2)
    (by norm_num) (by norm_num)
  rw [hopt] at hguar
  have hall : ∀ i : Fin 5, 0 ≤ runningExample.profit i := by decide
  have hsteps := runningExample.secondFPTASFullExec_steps_le_nonneg
    hall (by rw [hp]; norm_num) (ε := 1 / 2) (by norm_num) (by norm_num)
  have hpos : 0 < (runningExample.secondFPTASFullExec (1 / 2)).steps := by
    have hlb : 0 < runningExample.lpLowerBoundExec.val := by
      rw [ColoredKnapsack.runningExample_lpRoundExec.2.2.1]; norm_num
    have heq :=
      (runningExample.secondFPTASFullExec_eq_secondFPTASExec (ε := 1 / 2) hlb (by norm_num)).2
    have hexec_pos :
        0 < (runningExample.secondFPTASExec runningExample.lpLowerBoundExec.val
          ((1 / 2 : ℚ) : ℝ)).steps := by
      have hge := runningExample.secondFPTASExec_steps_ge_core runningExample.lpLowerBoundExec.val
        ((1 / 2 : ℚ) : ℝ)
      rw [ColoredKnapsack.secondFPTASCore_def] at hge
      dsimp only at hge
      have hgrp_pos : 0 < runningExample.groupByColorTimed.steps := by
        rw [ColoredKnapsack.groupByColorTimed_def]
        simp only [Timed.tick_steps, Timed.bind_steps]
        omega
      omega
    omega
  refine ⟨runningExample.secondFPTASFullExec_isFeasible (1 / 2), ?_, hpos, ?_⟩
  · norm_num at hguar ⊢
    linarith
  · norm_num at hsteps ⊢
    exact hsteps

end Papers.arxiv_2609_17713
