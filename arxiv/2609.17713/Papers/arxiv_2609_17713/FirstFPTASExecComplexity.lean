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
public import Papers.arxiv_2609_17713.FirstDP
public import Papers.arxiv_2609_17713.FirstFPTAS
public import Papers.arxiv_2609_17713.FirstFPTASComplexity
public import Papers.arxiv_2609_17713.FirstFPTASExec
public import Papers.arxiv_2609_17713.FirstFPTASExecProofs

import Mathlib.Algebra.BigOperators.Fin
import Papers.arxiv_2609_17713.StepModel
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Correctness and Complexity Analysis for `firstFPTASExec` and `firstFPTASFullExec`

This module proves feasibility, the $(1 - \varepsilon)\mathrm{OPT}$ approximation guarantee,
explicit execution step bounds, and `Cslib.CostIsBigO` bounds ($O(n^5 / \varepsilon)$ for
nonnegative profits and $O(n^6 / \varepsilon)$ for general integer profits) for both
`ColoredKnapsack.firstFPTASExec` and the end-to-end computable `ℚ` implementation
`ColoredKnapsack.firstFPTASFullExec` (Proposition 5.1 and Theorem 5.2, `manuscript.tex:736-880`),
together with non-vacuity witnesses on `runningExample`.

## Main declarations

- `ColoredKnapsack.firstFPTASCore_isFeasible`, `ColoredKnapsack.firstFPTASExec_isFeasible`,
  `ColoredKnapsack.firstFPTASExec_approx_guarantee`,
  `ColoredKnapsack.firstFPTASExec_lpLowerBound_approx_guarantee`: feasibility and
  $(1 - \varepsilon)\mathrm{OPT}$ approximation guarantee of `firstFPTASExec`.
- `ColoredKnapsack.firstFPTASCore_steps_le`,
  `ColoredKnapsack.firstFPTASExec_steps_le_nonneg`,
  `ColoredKnapsack.firstFPTASExec_steps_le_general`,
  `ColoredKnapsack.firstFPTASExec_work_nonneg_costIsBigO`,
  `ColoredKnapsack.firstFPTASExec_work_general_costIsBigO`: explicit and `Cslib.CostIsBigO`
  bounds on actual execution steps.
- `ColoredKnapsack.firstFPTASFullExec`, `ColoredKnapsack.firstFPTASFullExec_isFeasible`,
  `ColoredKnapsack.firstFPTASFullExec_approx_guarantee`,
  `ColoredKnapsack.firstFPTASFullExec_work_nonneg_costIsBigO`,
  `ColoredKnapsack.firstFPTASFullExec_work_general_costIsBigO`: end-to-end computable
  Algorithm 5.1 combining `lpLowerBoundExec`, `profitWindowSetupTimed`, and `firstFPTASCore`.
- `runningExample_fptasExec_half`, `runningExample_fptasFullExec_half`: concrete witnesses on
  `runningExample` with $\varepsilon = 1/2$.
-/

public section

namespace Papers.arxiv_2609_17713

open Finset

namespace ColoredKnapsack

variable {n m : ℕ} (I : ColoredKnapsack n m)

/-! ### Feasibility and $(1 - \varepsilon)\mathrm{OPT}$ Approximation Guarantee -/

private lemma list_cons_of_head_eq_some {α : Type*} {l : List α} {a : α}
    (h : l.head? = some a) : ∃ rest, l = a :: rest := by
  cases l with
  | nil => cases h
  | cons b rest =>
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨rest, rfl⟩

/-- Every solution returned by `firstFPTASCore` is feasible for `I`. -/
theorem firstFPTASCore_isFeasible [NeZero n] (pHat : Fin n → ℤ) (zMin zMax : ℤ) :
    I.IsFeasible (I.firstFPTASCore pHat zMin zMax).val := by
  let width := Int.toNat (zMax - zMin + 1)
  obtain ⟨σ, hord, hmono, _⟩ := I.sortColorArrayTimed_spec
  let ord := I.sortColorArrayTimed.val
  have hblk_spec := I.computeBlockSizeTimed_spec ord hord hmono
  let blockSize := (I.computeBlockSizeTimed ord).val
  have hblk_le : ∀ (j : ℕ) (hj : j < n), blockSize.get j hj ≤ n := by
    intro j hj
    rw [hblk_spec.1 j hj]
    simpa using Finset.card_le_univ (I.colorClass (I.color (ord.get j hj)))
  obtain ⟨hsndN, ⟨stN, hheadN, _⟩, _⟩ :=
    I.firstFPTASExecDP_steps_le (width := width) pHat zMin zMax rfl ord blockSize hblk_le
  let st0 := (firstFPTASStage0 n width I.capacity zMin zMax).val
  let hist :=
    (stepRange 0 n 1 (I.firstFPTASPushStage pHat zMin zMax ord blockSize width) [st0]).val
  obtain ⟨restH, hhist_eq⟩ := list_cons_of_head_eq_some hheadN
  rw [I.firstFPTASCore_def]
  simp only [Timed.bind_val]
  change I.IsFeasible
    (match hist with
    | [] => Timed.pure (∅ : Finset (Fin n))
    | stN :: _ =>
        (I.firstFPTASTermScan width stN).bind fun bestOpt ↦
          match bestOpt with
          | none => Timed.pure ∅ |>.tick 1
          | some (t, d, a, r) =>
              (firstFPTASBacktrackList pHat zMin zMax ord width hist n t d a r).bind
                listToFinsetTimed).val
  have hm :
      (match hist with
      | [] => Timed.pure (∅ : Finset (Fin n))
      | stN :: _ =>
          (I.firstFPTASTermScan width stN).bind fun bestOpt ↦
            match bestOpt with
            | none => Timed.pure ∅ |>.tick 1
            | some (t, d, a, r) =>
                (firstFPTASBacktrackList pHat zMin zMax ord width hist n t d a r).bind
                  listToFinsetTimed).val =
      match (I.firstFPTASTermScan width stN).val with
      | none => ∅
      | some (t, d, a, r) =>
          (firstFPTASBacktrackList pHat zMin zMax ord width hist n t d a r).val.toFinset := by
    have hhist_eq' : hist = stN :: restH := hhist_eq
    conv_lhs => rw [hhist_eq']
    dsimp only [Timed.bind_val]
    rw [← hhist_eq']
    cases (I.firstFPTASTermScan width stN).val with
    | none => rfl
    | some q => simp only [Timed.bind_val, listToFinsetTimed_val]
  rw [hm]
  rcases hbest : (I.firstFPTASTermScan width stN).val with _ | ⟨t, d, a, r⟩
  · exact I.isFeasible_empty
  · obtain ⟨ht, hd, ha, hr, hcf, hcap⟩ :=
      (I.firstFPTASTermScan_spec stN).1 t d a r hbest
    have hfin : (stN.table.get (firstIdx n stN.aMax width t d a r)
        (firstIdx_lt ht hd ha hr)).1 < ⊤ :=
      lt_of_le_of_lt hcap (WithTop.coe_lt_top I.capacity)
    have hhist_eq' : hist = stN :: restH := hhist_eq
    have hbkt := backtrack_histSound I σ hord hmono hsndN
      (by change hist.head? = some stN; rw [hhist_eq']; rfl) t d a r ht hd ha hr hfin
    obtain ⟨_, _, hstate, hwt⟩ := hbkt
    rw [mem_firstDPStates_iff] at hstate
    let L := (firstFPTASBacktrackList pHat zMin zMax ord width hist n t d a r).val
    have hwt_le : I.totalWeight L.toFinset ≤ I.capacity := by
      exact_mod_cast le_trans hwt hcap
    have hcf_img : (I.permute σ).IsColorFeasible (L.toFinset.image σ.symm) := by
      rw [isColorFeasible_iff]
      rw [show (I.permute σ).maxColorCount (L.toFinset.image σ.symm) = d by
        simpa [withProfit_maxColorCount] using hstate.2.2.1, hstate.2.1]
      exact hcf
    have hcf_orig : I.IsColorFeasible L.toFinset := by
      have hperm_eq : L.toFinset = (L.toFinset.image σ.symm).image σ := by
        ext x
        simp only [Finset.mem_image]
        constructor
        · intro hx; exact ⟨σ.symm x, ⟨x, hx, rfl⟩, σ.apply_symm_apply x⟩
        · rintro ⟨y, ⟨x, hx, rfl⟩, rfl⟩; simpa using hx
      rw [hperm_eq]
      exact (I.permute_isColorFeasible_iff σ _).mp hcf_img
    exact ⟨hwt_le, hcf_orig⟩

/-- Executable Algorithm 5.1 always returns a feasible $\mathrm{ColKP}$ solution. -/
theorem firstFPTASExec_isFeasible [NeZero n] (LB : ℤ) (ε : ℝ) :
    I.IsFeasible (I.firstFPTASExec LB ε).val := by
  rw [I.firstFPTASExec_val_eq]
  exact I.firstFPTASCore_isFeasible (I.scaledProfits LB ε) (I.fptasZMin LB ε) (I.fptasZMax LB ε)

private theorem scaledTotalProfit_bounds' {LB : ℤ} {ε : ℝ}
    (hlam : 0 < fptasScaleFactor n LB ε) (S : Finset (Fin n)) :
    fptasScaleFactor n LB ε * ((I.scaledInstance LB ε).totalProfit S : ℝ) ≤
      (I.totalProfit S : ℝ) ∧
    (I.totalProfit S : ℝ) ≤
      fptasScaleFactor n LB ε * ((I.scaledInstance LB ε).totalProfit S : ℝ) +
        (S.card : ℝ) * fptasScaleFactor n LB ε := by
  have hitem : ∀ i : Fin n,
      fptasScaleFactor n LB ε * (I.scaledProfit LB ε i : ℝ) ≤ (I.profit i : ℝ) ∧
      (I.profit i : ℝ) ≤
        fptasScaleFactor n LB ε * (I.scaledProfit LB ε i : ℝ) + fptasScaleFactor n LB ε := by
    intro i
    have hfl1 : (I.scaledProfit LB ε i : ℝ) ≤ (I.profit i : ℝ) / fptasScaleFactor n LB ε :=
      Int.floor_le _
    have hfl2 :
        (I.profit i : ℝ) / fptasScaleFactor n LB ε < (I.scaledProfit LB ε i : ℝ) + 1 :=
      Int.lt_floor_add_one _
    refine ⟨(le_div_iff₀ hlam).mp hfl1 |> fun h ↦ by linarith,
      (div_lt_iff₀ hlam).mp hfl2 |> fun h ↦ by linarith⟩
  have hprof_scaled : ((I.scaledInstance LB ε).totalProfit S : ℝ) =
      ∑ i ∈ S, (I.scaledProfit LB ε i : ℝ) := by
    rw [totalProfit_def, scaledInstance_def, Int.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [withProfit_profit, scaledProfits_apply]
  have hprof_orig : (I.totalProfit S : ℝ) = ∑ i ∈ S, (I.profit i : ℝ) := by
    rw [totalProfit_def, Int.cast_sum]
  rw [hprof_scaled, hprof_orig, Finset.mul_sum]
  constructor
  · exact Finset.sum_le_sum fun i _ ↦ (hitem i).1
  · calc
      ∑ i ∈ S, (I.profit i : ℝ) ≤
          ∑ i ∈ S, (fptasScaleFactor n LB ε * (I.scaledProfit LB ε i : ℝ) +
            fptasScaleFactor n LB ε) :=
        Finset.sum_le_sum fun i _ ↦ (hitem i).2
      _ = (∑ i ∈ S, fptasScaleFactor n LB ε * (I.scaledProfit LB ε i : ℝ)) +
            (S.card : ℝ) * fptasScaleFactor n LB ε := by
        rw [Finset.sum_add_distrib]; simp

private theorem permute_isOptimal_image {Sstar : Finset (Fin n)} (σ : Fin n ≃ Fin n)
    (hopt : I.IsOptimal Sstar) :
    (I.permute σ).IsOptimal (Sstar.image σ.symm) := by
  have himg : (Sstar.image σ.symm).image σ = Sstar := by ext x; simp
  refine ⟨?_, ?_⟩
  · exact (I.permute_isFeasible_iff σ (Sstar.image σ.symm)).mpr (by rw [himg]; exact hopt.1)
  · rw [I.permute_totalProfit, himg, hopt.2, I.permute_opt]

private theorem optimal_prefix_in_window_perm [NeZero n] (σ : Fin n ≃ Fin n)
    (hprof : I.HasBoundedProfitRange) {LB : ℤ} {ε : ℝ}
    (hLB_lo : I.pMax ≤ LB) (hLB_hi : LB ≤ I.opt) (hUB : I.opt ≤ fptasUB LB)
    (hε_pos : 0 < ε) (hε_lt : ε < 1)
    {Sstar : Finset (Fin n)} (hSstar : I.IsOptimal Sstar) :
    let Iσ := I.permute σ
    let S' := Sstar.image σ.symm
    ∀ k ≤ n,
      let Sk := S'.filter fun j ↦ j.val < k
      I.fptasZMin LB ε ≤ (Iσ.withProfit (I.scaledProfits LB ε ∘ σ)).totalProfit Sk ∧
      (Iσ.withProfit (I.scaledProfits LB ε ∘ σ)).totalProfit Sk ≤ I.fptasZMax LB ε := by
  intro Iσ S' k _
  dsimp only
  let Sk := S'.filter fun j ↦ j.val < k
  have hp_pos : 0 < I.pMax := hprof.1
  have hLB_pos : 0 < LB := lt_of_lt_of_le hp_pos hLB_lo
  have hlam : 0 < fptasScaleFactor n LB ε := fptasScaleFactor_pos hLB_pos hε_pos
  have hlam_lt : fptasScaleFactor n LB ε < (I.pMax : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hLB_real : (0 : ℝ) < (LB : ℝ) := Int.cast_pos.mpr hLB_pos
    have hp_real : (0 : ℝ) < (I.pMax : ℝ) := Int.cast_pos.mpr hp_pos
    have hopt_le_np : I.opt ≤ (n : ℤ) * I.pMax := by
      rw [← hSstar.2, totalProfit_def]
      calc
        ∑ i ∈ Sstar, I.profit i ≤ ∑ _i ∈ Sstar, I.pMax :=
          Finset.sum_le_sum fun i _ ↦ I.profit_le_pMax i
        _ = (Sstar.card : ℤ) * I.pMax := by simp
        _ ≤ (n : ℤ) * I.pMax :=
          mul_le_mul_of_nonneg_right
            (Int.ofNat_le.mpr (by simpa using Finset.card_le_univ Sstar)) (le_of_lt hp_pos)
    have hmul : ε * (LB : ℝ) < (n : ℝ) * (I.pMax : ℝ) := by
      have h1 : ε * (LB : ℝ) < 1 * (LB : ℝ) := mul_lt_mul_of_pos_right hε_lt hLB_real
      have h2 : (LB : ℝ) ≤ (I.opt : ℝ) := Int.cast_le.mpr hLB_hi
      have h3 : (I.opt : ℝ) ≤ (n : ℝ) * (I.pMax : ℝ) := by exact_mod_cast hopt_le_np
      linarith
    rw [fptasScaleFactor_def, div_lt_iff₀ hn_pos]
    linarith
  have hR_gt : 1 < (I.pMax : ℝ) / fptasScaleFactor n LB ε := (one_lt_div hlam).mpr hlam_lt
  have hscaled_rel : ∀ T : Finset (Fin n),
      (Iσ.withProfit (I.scaledProfits LB ε ∘ σ)).totalProfit T =
        (I.scaledInstance LB ε).totalProfit (T.image σ) := by
    intro T
    rw [totalProfit_def, totalProfit_def, Finset.sum_image (fun _ _ _ _ h ↦ σ.injective h)]
    apply Finset.sum_congr rfl
    intro j _
    rw [I.scaledInstance_def, withProfit_profit, withProfit_profit]
    rfl
  have hS'_img : S'.image σ = Sstar := by
    ext x; simp [S']
  by_cases hall_nonneg : ∀ i : Fin n, 0 ≤ I.profit i
  · have hzmin : I.fptasZMin LB ε = 0 := I.fptasZMin_of_forall_nonneg hall_nonneg
    have hzmax : I.fptasZMax LB ε = ⌈(fptasUB LB : ℝ) / fptasScaleFactor n LB ε⌉ :=
      I.fptasZMax_of_forall_nonneg hall_nonneg
    have hscaled_nonneg : ∀ i : Fin n, 0 ≤ I.scaledProfit LB ε i := fun i ↦
      Int.floor_nonneg.mpr (div_nonneg (by exact_mod_cast hall_nonneg i) (le_of_lt hlam))
    rw [hzmin, hzmax, hscaled_rel Sk]
    refine ⟨?_, ?_⟩
    · rw [totalProfit_def]
      exact Finset.sum_nonneg fun i _ ↦ hscaled_nonneg i
    · have hsub_le : (I.scaledInstance LB ε).totalProfit (Sk.image σ) ≤
          (I.scaledInstance LB ε).totalProfit Sstar := by
        rw [totalProfit_def, totalProfit_def]
        have hsub : Sk.image σ ⊆ Sstar := by
          rw [← hS'_img]
          exact Finset.image_subset_image (Finset.filter_subset _ S')
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hscaled_nonneg i
      have h1 :
          fptasScaleFactor n LB ε * ((I.scaledInstance LB ε).totalProfit (Sk.image σ) : ℝ) ≤
          fptasScaleFactor n LB ε * ((I.scaledInstance LB ε).totalProfit Sstar : ℝ) :=
        mul_le_mul_of_nonneg_left (Int.cast_le.mpr hsub_le) (le_of_lt hlam)
      have h2 := (I.scaledTotalProfit_bounds' hlam Sstar).1
      rw [hSstar.2] at h2
      have h3 : (I.opt : ℝ) ≤ (fptasUB LB : ℝ) := Int.cast_le.mpr hUB
      have hdiv : ((I.scaledInstance LB ε).totalProfit (Sk.image σ) : ℝ) ≤
          (fptasUB LB : ℝ) / fptasScaleFactor n LB ε := by
        rw [le_div_iff₀ hlam]
        linarith
      exact Int.cast_le.mp (le_trans hdiv (Int.le_ceil _))
  · have hzmin : I.fptasZMin LB ε =
        ⌊-(n : ℝ) * (I.pMax : ℝ) / fptasScaleFactor n LB ε⌋ :=
      I.fptasZMin_of_not_forall_nonneg hall_nonneg
    have hzmax : I.fptasZMax LB ε =
        ⌈((fptasUB LB : ℝ) + (n : ℝ) * (I.pMax : ℝ)) / fptasScaleFactor n LB ε⌉ :=
      I.fptasZMax_of_not_forall_nonneg hall_nonneg
    rw [hzmin, hzmax, hscaled_rel Sk]
    let Skσ := Sk.image σ
    have hSkσ_sub : Skσ ⊆ Sstar := by
      rw [← hS'_img]
      exact Finset.image_subset_image (Finset.filter_subset _ S')
    let N := Sstar.filter fun j ↦ I.profit j < 0
    have hnonneg_rest : ∀ j ∉ N, j ∈ Sstar → 0 ≤ I.scaledProfit LB ε j := by
      intro j hjN hjS
      have hjp : 0 ≤ I.profit j := by
        by_contra hlt; push Not at hlt
        exact hjN (Finset.mem_filter.mpr ⟨hjS, hlt⟩)
      exact Int.floor_nonneg.mpr (div_nonneg (by exact_mod_cast hjp) (le_of_lt hlam))
    refine ⟨?_, ?_⟩
    · rw [Int.floor_le_iff]
      rcases N.eq_empty_or_nonempty with hN_empty | hN_ne
      · have hSk_nonneg : 0 ≤ (I.scaledInstance LB ε).totalProfit Skσ := by
          rw [totalProfit_def]
          apply Finset.sum_nonneg
          intro j hj
          exact hnonneg_rest j (by simp [hN_empty]) (hSkσ_sub hj)
        have hneg_lt : -(n : ℝ) * (I.pMax : ℝ) / fptasScaleFactor n LB ε < 0 :=
          div_neg_of_neg_of_pos (by
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
            have hp_real : (0 : ℝ) < (I.pMax : ℝ) := Int.cast_pos.mpr hp_pos
            nlinarith) hlam
        have h0 : (0 : ℝ) ≤ ((I.scaledInstance LB ε).totalProfit Skσ : ℝ) := by
          exact_mod_cast hSk_nonneg
        linarith
      · obtain ⟨i0, hi0N⟩ := hN_ne
        have hi0_mem := Finset.mem_filter.mp hi0N
        have hN_card := (IsOptimal.neg_profit_card_le I hSstar hi0_mem.1 hi0_mem.2).2
        have hN_card_real : 2 * (N.card : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hN_card
        let R := (I.pMax : ℝ) / fptasScaleFactor n LB ε
        have hitem_neg : ∀ j ∈ N, -(R + 1) < (I.scaledProfit LB ε j : ℝ) := by
          intro j hj
          have hjp_real : -(I.pMax : ℝ) < (I.profit j : ℝ) := by exact_mod_cast (hprof.2 j).1
          have hdiv : -R < (I.profit j : ℝ) / fptasScaleFactor n LB ε := by
            dsimp only [R]; rw [← neg_div]; exact div_lt_div_of_pos_right hjp_real hlam
          have hfl := Int.sub_one_lt_floor ((I.profit j : ℝ) / fptasScaleFactor n LB ε)
          change (I.profit j : ℝ) / fptasScaleFactor n LB ε - 1 <
            (I.scaledProfit LB ε j : ℝ) at hfl
          linarith
        have hsum_ge :
            ∑ j ∈ Skσ ∩ N, (I.scaledProfit LB ε j : ℝ) ≤
              ((I.scaledInstance LB ε).totalProfit Skσ : ℝ) := by
          have hprof_eq : ((I.scaledInstance LB ε).totalProfit Skσ : ℝ) =
              ∑ j ∈ Skσ, (I.scaledProfit LB ε j : ℝ) := by
            rw [totalProfit_def, scaledInstance_def, Int.cast_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [withProfit_profit, scaledProfits_apply]
          rw [hprof_eq]
          apply Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_left
          intro j hjSk hjNotIn
          exact_mod_cast hnonneg_rest j (fun h ↦ hjNotIn (Finset.mem_inter.mpr ⟨hjSk, h⟩))
            (hSkσ_sub hjSk)
        have hsub_N : Skσ ∩ N ⊆ N := Finset.inter_subset_right
        have hcard_le : ((Skσ ∩ N).card : ℝ) ≤ (N.card : ℝ) :=
          Nat.cast_le.mpr (Finset.card_le_card hsub_N)
        have hR_pos : 0 < R := by linarith
        have hsum_N :
            -(N.card : ℝ) * (R + 1) ≤ ∑ j ∈ Skσ ∩ N, (I.scaledProfit LB ε j : ℝ) := by
          calc
            -(N.card : ℝ) * (R + 1) ≤ -((Skσ ∩ N).card : ℝ) * (R + 1) := by nlinarith
            _ = ∑ _ ∈ Skσ ∩ N, -(R + 1) := by simp [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ ∑ j ∈ Skσ ∩ N, (I.scaledProfit LB ε j : ℝ) :=
              Finset.sum_le_sum fun j hj ↦ le_of_lt (hitem_neg j (hsub_N hj))
        have hkey : -(n : ℝ) * R < -(N.card : ℝ) * (R + 1) := by
          have hR_le : R + 1 < 2 * R := by linarith
          have hN_nonneg : (0 : ℝ) ≤ (N.card : ℝ) := Nat.cast_nonneg _
          nlinarith
        have hneg_eq : -(n : ℝ) * (I.pMax : ℝ) / fptasScaleFactor n LB ε = -(n : ℝ) * R := by
          dsimp only [R]; ring
        linarith
    · have horig_le : (I.totalProfit Skσ : ℝ) ≤ ∑ j ∈ Sstar \ N, (I.profit j : ℝ) := by
        have hprof_eq : (I.totalProfit Skσ : ℝ) = ∑ j ∈ Skσ, (I.profit j : ℝ) := by
          rw [totalProfit_def, Int.cast_sum]
        rw [hprof_eq]
        have hsplit : ∑ j ∈ Skσ, (I.profit j : ℝ) =
            (∑ j ∈ Skσ \ N, (I.profit j : ℝ)) +
              (∑ j ∈ Skσ ∩ N, (I.profit j : ℝ)) := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter Skσ N), Finset.sdiff_union_inter]
        rw [hsplit]
        have hneg_part : ∑ j ∈ Skσ ∩ N, (I.profit j : ℝ) ≤ 0 := by
          apply Finset.sum_nonpos
          intro j hj
          have hlt : I.profit j < 0 := (Finset.mem_filter.mp (Finset.mem_inter.mp hj).2).2
          exact le_of_lt (by exact_mod_cast hlt)
        have hpos_part :
            ∑ j ∈ Skσ \ N, (I.profit j : ℝ) ≤ ∑ j ∈ Sstar \ N, (I.profit j : ℝ) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.sdiff_subset_sdiff hSkσ_sub (Finset.Subset.refl N))
          intro j hjSdiff _
          have hj := Finset.mem_sdiff.mp hjSdiff
          have hjp : 0 ≤ I.profit j := by
            by_contra hlt; push Not at hlt
            exact hj.2 (Finset.mem_filter.mpr ⟨hj.1, hlt⟩)
          exact_mod_cast hjp
        linarith
      have hSstar_split : (I.opt : ℝ) =
          (∑ j ∈ Sstar \ N, (I.profit j : ℝ)) + ∑ j ∈ N, (I.profit j : ℝ) := by
        rw [← hSstar.2, totalProfit_def, Int.cast_sum]
        have hunion : (Sstar \ N) ∪ N = Sstar :=
          Finset.sdiff_union_of_subset (Finset.filter_subset _ Sstar)
        conv_lhs => rw [← hunion]
        rw [Finset.sum_union Finset.sdiff_disjoint]
      have hN_sum : -(n : ℝ) * (I.pMax : ℝ) ≤ ∑ j ∈ N, (I.profit j : ℝ) := by
        have hN_card_le : (N.card : ℝ) ≤ (n : ℝ) :=
          Nat.cast_le.mpr (le_trans (Finset.card_le_card (Finset.filter_subset _ Sstar))
            (by simpa using Finset.card_le_univ Sstar))
        have hp_real : (0 : ℝ) < (I.pMax : ℝ) := Int.cast_pos.mpr hp_pos
        calc
          -(n : ℝ) * (I.pMax : ℝ) ≤ -(N.card : ℝ) * (I.pMax : ℝ) := by nlinarith
          _ = ∑ _ ∈ N, -(I.pMax : ℝ) := by simp
          _ ≤ ∑ j ∈ N, (I.profit j : ℝ) :=
            Finset.sum_le_sum fun j _ ↦ le_of_lt (by exact_mod_cast (hprof.2 j).1)
      have hUB_real : (I.opt : ℝ) ≤ (fptasUB LB : ℝ) := Int.cast_le.mpr hUB
      have h1 := (I.scaledTotalProfit_bounds' hlam Skσ).1
      have hdiv : ((I.scaledInstance LB ε).totalProfit Skσ : ℝ) ≤
          ((fptasUB LB : ℝ) + (n : ℝ) * (I.pMax : ℝ)) / fptasScaleFactor n LB ε := by
        rw [le_div_iff₀ hlam]
        linarith
      exact Int.cast_le.mp (le_trans hdiv (Int.le_ceil _))

/-- **Proposition 5.1 — approximation guarantee for executable Algorithm 5.1**:
for every $\varepsilon \in (0, 1)$, `firstFPTASExec` returns a feasible solution with profit
at least $(1 - \varepsilon)\mathrm{OPT}$. -/
theorem firstFPTASExec_approx_guarantee [NeZero n]
    (hprof : I.HasBoundedProfitRange) {LB : ℤ} {ε : ℝ}
    (hLB_lo : I.pMax ≤ LB) (hLB_hi : LB ≤ I.opt) (hUB : I.opt ≤ fptasUB LB)
    (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (1 - ε) * (I.opt : ℝ) ≤ (I.totalProfit (I.firstFPTASExec LB ε).val : ℝ) := by
  have hp_pos : 0 < I.pMax := hprof.1
  have hLB_pos : 0 < LB := lt_of_lt_of_le hp_pos hLB_lo
  have hlam : 0 < fptasScaleFactor n LB ε := fptasScaleFactor_pos hLB_pos hε_pos
  obtain ⟨Sstar, hSstar⟩ := I.exists_isOptimal
  obtain ⟨σ, hord, hmono, _⟩ := I.sortColorArrayTimed_spec
  let ord := I.sortColorArrayTimed.val
  have hblk_spec := I.computeBlockSizeTimed_spec ord hord hmono
  let blockSize := (I.computeBlockSizeTimed ord).val
  let pHat := I.scaledProfits LB ε
  let zMin := I.fptasZMin LB ε
  let zMax := I.fptasZMax LB ε
  let width := Int.toNat (zMax - zMin + 1)
  let S' := Sstar.image σ.symm
  have hS'_wt : (I.permute σ).totalWeight S' ≤ I.capacity := by
    have hopt_σ := I.permute_isOptimal_image σ hSstar
    exact hopt_σ.1.1
  have hwin := I.optimal_prefix_in_window_perm σ hprof hLB_lo hLB_hi hUB hε_pos hε_lt hSstar
  obtain ⟨hsndN, stN, hheadN, _, ht_S, hd_S, ha_S, hr_S, htab_S⟩ :=
    I.firstFPTASExecDP_spec pHat zMin zMax σ ord blockSize hord hmono hblk_spec.1
      S' hS'_wt hwin rfl
  let dS := (I.permute σ).maxColorCount S'
  let zS := ((I.permute σ).withProfit (pHat ∘ σ)).totalProfit S'
  let rS := Int.toNat (zS - zMin)
  have hcf_S : 2 * dS ≤ S'.card + 1 := by
    have hopt_σ := I.permute_isOptimal_image σ hSstar
    simpa [dS, isColorFeasible_iff] using hopt_σ.1.2
  have hcap_S :
      (stN.table.get (firstIdx n stN.aMax width S'.card dS
          ((I.permute σ).currentColorCount n S') rS)
        (firstIdx_lt ht_S hd_S ha_S hr_S)).1 ≤ (I.capacity : WithTop ℤ) :=
    le_trans htab_S (by exact_mod_cast hS'_wt)
  have hscan := I.firstFPTASTermScan_spec stN
  obtain ⟨tB, dB, aB, rB, hbest, hrS_le⟩ :=
    hscan.2 S'.card dS ((I.permute σ).currentColorCount n S') rS
      ht_S hd_S ha_S hr_S hcf_S hcap_S
  obtain ⟨htB, hdB, haB, hrB, _, hcapB⟩ := hscan.1 tB dB aB rB hbest
  have hfinB : (stN.table.get (firstIdx n stN.aMax width tB dB aB rB)
      (firstIdx_lt htB hdB haB hrB)).1 < ⊤ :=
    lt_of_le_of_lt hcapB (WithTop.coe_lt_top I.capacity)
  let st0 := (firstFPTASStage0 n width I.capacity zMin zMax).val
  let hist :=
    (stepRange 0 n 1 (I.firstFPTASPushStage pHat zMin zMax ord blockSize width) [st0]).val
  obtain ⟨restH, hhist_eq⟩ := list_cons_of_head_eq_some hheadN
  have hhist_eq' : hist = stN :: restH := hhist_eq
  have hbkt := backtrack_histSound I σ hord hmono hsndN
    (by change hist.head? = some stN; rw [hhist_eq']; rfl) tB dB aB rB htB hdB haB hrB hfinB
  obtain ⟨_, _, hstateB, _⟩ := hbkt
  rw [mem_firstDPStates_iff] at hstateB
  let L := (firstFPTASBacktrackList pHat zMin zMax ord width hist n tB dB aB rB).val
  let Ssol := L.toFinset
  have hsol_eq : (I.firstFPTASExec LB ε).val = Ssol := by
    rw [I.firstFPTASExec_val_eq, I.firstFPTASCore_def]
    simp only [Timed.bind_val]
    have hm :
        (match hist with
        | [] => Timed.pure (∅ : Finset (Fin n))
        | stN :: _ =>
            (I.firstFPTASTermScan width stN).bind fun bestOpt ↦
              match bestOpt with
              | none => Timed.pure ∅ |>.tick 1
              | some (t, d, a, r) =>
                  (firstFPTASBacktrackList pHat zMin zMax ord width hist n t d a r).bind
                    listToFinsetTimed).val = Ssol := by
      have hm0 :
          (match hist with
          | [] => Timed.pure (∅ : Finset (Fin n))
          | stN :: _ =>
              (I.firstFPTASTermScan width stN).bind fun bestOpt ↦
                match bestOpt with
                | none => Timed.pure ∅ |>.tick 1
                | some (t, d, a, r) =>
                    (firstFPTASBacktrackList pHat zMin zMax ord width hist n t d a r).bind
                      listToFinsetTimed).val =
          match (I.firstFPTASTermScan width stN).val with
          | none => ∅
          | some (t, d, a, r) =>
              (firstFPTASBacktrackList pHat zMin zMax ord width hist n t d a r).val.toFinset := by
        conv_lhs => rw [hhist_eq']
        dsimp only [Timed.bind_val]
        rw [← hhist_eq']
        cases (I.firstFPTASTermScan width stN).val with
        | none => rfl
        | some q => simp only [Timed.bind_val, listToFinsetTimed_val]
      rw [hm0, hbest]
    exact hm
  have hscaled_sol : (I.scaledInstance LB ε).totalProfit Ssol = zMin + (rB : ℤ) := by
    have h1 : ((I.permute σ).withProfit (pHat ∘ σ)).totalProfit (Ssol.image σ.symm) =
        zMin + (rB : ℤ) := hstateB.2.2.2.2
    have h2 : ((I.permute σ).withProfit (pHat ∘ σ)).totalProfit (Ssol.image σ.symm) =
        (I.scaledInstance LB ε).totalProfit Ssol := by
      rw [totalProfit_def, totalProfit_def,
        Finset.sum_image (fun _ _ _ _ h ↦ σ.symm.injective h)]
      apply Finset.sum_congr rfl
      intro x _
      rw [I.scaledInstance_def, withProfit_profit, withProfit_profit]
      simp only [Function.comp_apply, σ.apply_symm_apply, pHat]
    linarith
  have hscaled_Sstar : (I.scaledInstance LB ε).totalProfit Sstar = zMin + (rS : ℤ) := by
    have hwin_n := hwin n (le_refl n)
    have hSn : (S'.filter fun j : Fin n ↦ j.val < n) = S' := by ext j; simp
    dsimp only at hwin_n
    rw [hSn] at hwin_n
    have hzS_eq : zS = (I.scaledInstance LB ε).totalProfit Sstar := by
      dsimp only [zS]
      rw [totalProfit_def, totalProfit_def,
        Finset.sum_image (fun _ _ _ _ h ↦ σ.symm.injective h)]
      apply Finset.sum_congr rfl
      intro x _
      rw [I.scaledInstance_def, withProfit_profit, withProfit_profit]
      simp only [Function.comp_apply, σ.apply_symm_apply, pHat]
    have hz_lo : zMin ≤ zS := hwin_n.1
    dsimp only [rS]
    rw [← hzS_eq]
    omega
  have hscaled_le :
      (I.scaledInstance LB ε).totalProfit Sstar ≤
        (I.scaledInstance LB ε).totalProfit Ssol := by
    rw [hscaled_Sstar, hscaled_sol]
    omega
  have hbd_sol := (I.scaledTotalProfit_bounds' hlam Ssol).1
  have hbd_opt := (I.scaledTotalProfit_bounds' hlam Sstar).2
  rw [hSstar.2] at hbd_opt
  have hcard_le : (Sstar.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (by simpa using Finset.card_le_univ Sstar)
  have hlam_S : (Sstar.card : ℝ) * fptasScaleFactor n LB ε ≤ ε * (LB : ℝ) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    calc
      (Sstar.card : ℝ) * fptasScaleFactor n LB ε ≤ (n : ℝ) * fptasScaleFactor n LB ε :=
        mul_le_mul_of_nonneg_right hcard_le (le_of_lt hlam)
      _ = ε * (LB : ℝ) := by
        rw [fptasScaleFactor_def]
        field_simp
  have hε_LB : ε * (LB : ℝ) ≤ ε * (I.opt : ℝ) := by
    have h1 : (LB : ℝ) ≤ (I.opt : ℝ) := Int.cast_le.mpr hLB_hi
    nlinarith
  have hscaled_real :
      fptasScaleFactor n LB ε * ((I.scaledInstance LB ε).totalProfit Sstar : ℝ) ≤
        fptasScaleFactor n LB ε * ((I.scaledInstance LB ε).totalProfit Ssol : ℝ) :=
    mul_le_mul_of_nonneg_left (Int.cast_le.mpr hscaled_le) (le_of_lt hlam)
  rw [hsol_eq]
  linarith

/-- **Proposition 5.1 with $\mathrm{LB} = p(\textsc{LP-Round})$ for `firstFPTASExec`**:
instantiating `firstFPTASExec` with `I.lpLowerBound` returns a feasible solution with profit at
least $(1 - \varepsilon)\mathrm{OPT}$. -/
theorem firstFPTASExec_lpLowerBound_approx_guarantee [NeZero n]
    (hw : ∀ i : Fin n, I.weight i ≤ I.capacity) (hprof : I.HasBoundedProfitRange)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (1 - ε) * (I.opt : ℝ) ≤ (I.totalProfit (I.firstFPTASExec I.lpLowerBound ε).val : ℝ) :=
  I.firstFPTASExec_approx_guarantee hprof I.pMax_le_lpLowerBound
    (I.lpLowerBound_le_opt hw)
    (by rw [fptasUB_def, ← lpUpperBound_eq]; exact I.opt_le_lpUpperBound)
    hε_pos hε_lt

/-! ### Step-Count Complexity Bounds (Theorem 5.2 over Actual Execution Steps) -/

private theorem sum_blockSize_add_one_le (σ : Fin n ≃ Fin n)
    (ord : SizedArray (Fin n) n) (blockSize : SizedArray ℕ n)
    (hord : ∀ k : Fin n, ord.get k.val k.isLt = σ k)
    (hblk : ∀ (j : ℕ) (hj : j < n),
      blockSize.get j hj = (I.colorClass (I.color (ord.get j hj))).card) :
    (∑ j ∈ Finset.range n,
      if hj : j < n then blockSize.get j hj + 1 else 0) ≤ 2 * n ^ 2 := by
  have h1 :
      (∑ j ∈ Finset.range n,
        if hj : j < n then blockSize.get j hj + 1 else 0) =
      ∑ idx : Fin n, ((I.colorClass (I.color idx)).card + 1) := by
    have hrange :
        (∑ j ∈ Finset.range n,
          if hj : j < n then blockSize.get j hj + 1 else 0) =
        ∑ k : Fin n, (blockSize.get k.val k.isLt + 1) := by
      rw [← Fin.sum_univ_eq_sum_range (fun j ↦
        if hj : j < n then blockSize.get j hj + 1 else 0)]
      apply Finset.sum_congr rfl
      intro k _
      simp [k.isLt]
    rw [hrange]
    refine Fintype.sum_equiv σ _ _ fun k ↦ ?_
    rw [hblk k.val k.isLt, hord k]
  rw [h1]
  have hgroup :
      ∑ idx : Fin n, ((I.colorClass (I.color idx)).card + 1) =
        ∑ c : Fin m, (I.colorClass c).card * ((I.colorClass c).card + 1) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (Fin m))) (g := I.color) (fun _ _ ↦ Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro c _
    have hfib : (Finset.univ.filter fun idx : Fin n ↦ I.color idx = c) = I.colorClass c := rfl
    rw [hfib]
    have hcon :
        ∑ x ∈ I.colorClass c, ((I.colorClass (I.color x)).card + 1) =
          ∑ _x ∈ I.colorClass c, ((I.colorClass c).card + 1) := by
      apply Finset.sum_congr rfl
      intro x hx
      have hxc : I.color x = c := (Finset.mem_filter.mp hx).2
      rw [hxc]
    rw [hcon, Finset.sum_const, smul_eq_mul]
  rw [hgroup]
  have hcard_sum : ∑ c : Fin m, (I.colorClass c).card = n := by
    have h :
        ∑ c : Fin m, (I.colorClass c).card =
          (Finset.univ.filter
            fun i : Fin n ↦ I.color i ∈ (Finset.univ : Finset (Fin m))).card :=
      Finset.sum_card_fiberwise_eq_card_filter (s := (Finset.univ : Finset (Fin n)))
        (t := (Finset.univ : Finset (Fin m))) I.color
    simpa only [Finset.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin] using h
  have hsq_le : ∑ c : Fin m, (I.colorClass c).card ^ 2 ≤ n ^ 2 := by
    have hs : ∀ s : Finset (Fin m), ∀ f : Fin m → ℕ,
        ∑ c ∈ s, f c ^ 2 ≤ (∑ c ∈ s, f c) ^ 2 := by
      intro s f
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          have : 0 ≤ f a * ∑ c ∈ s, f c := Nat.zero_le _
          nlinarith
    have h0 := hs Finset.univ (fun c ↦ (I.colorClass c).card)
    rw [hcard_sum] at h0
    exact h0
  have hexp :
      ∑ c : Fin m, (I.colorClass c).card * ((I.colorClass c).card + 1) =
        (∑ c : Fin m, (I.colorClass c).card ^ 2) + ∑ c : Fin m, (I.colorClass c).card := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro c _
    ring
  rw [hexp, hcard_sum]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp only [Nat.zero_pow (by decide : 0 < 2), Nat.mul_zero, Nat.le_zero] at hsq_le ⊢
    exact hsq_le
  · have hn_sq : n ≤ n ^ 2 := by nlinarith
    omega

private theorem firstFPTASCore_steps_add_setup_le [NeZero n] (pHat : Fin n → ℤ) (zMin zMax : ℤ) :
    (I.firstFPTASCore pHat zMin zMax).steps + (5 * n + 2) ≤
      (120 * Int.toNat (zMax - zMin + 1) + 96) * n ^ 4 := by
  let width := Int.toNat (zMax - zMin + 1)
  obtain ⟨σ, hord, hmono, hsort_steps⟩ := I.sortColorArrayTimed_spec
  let ord := I.sortColorArrayTimed.val
  have hblk_spec := I.computeBlockSizeTimed_spec ord hord hmono
  let blockSize := (I.computeBlockSizeTimed ord).val
  have hblk_le : ∀ (j : ℕ) (hj : j < n), blockSize.get j hj ≤ n := by
    intro j hj
    rw [hblk_spec.1 j hj]
    simpa using Finset.card_le_univ (I.colorClass (I.color (ord.get j hj)))
  obtain ⟨_, ⟨stN, hheadN, hstN_a⟩, hdp_steps⟩ :=
    I.firstFPTASExecDP_steps_le (width := width) pHat zMin zMax rfl ord blockSize hblk_le
  have hsum_blk := I.sum_blockSize_add_one_le σ ord blockSize hord hblk_spec.1
  have hn_pos : 1 ≤ n := NeZero.pos n
  have hn1_sq : (n + 1) * (n + 1) ≤ 4 * n ^ 2 := by nlinarith
  have hn2_n4 : n ^ 2 ≤ n ^ 4 := by
    have : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ hn_pos
    nlinarith
  have hn3_n4 : n ^ 3 ≤ n ^ 4 := by
    have : 1 ≤ n ^ 3 := Nat.one_le_pow _ _ hn_pos
    nlinarith
  have hst0_steps : (firstFPTASStage0 n width I.capacity zMin zMax).steps ≤
      4 * n ^ 2 * width + 2 := by
    have h0 := firstFPTASStage0_steps_le n width I.capacity zMin zMax
    nlinarith
  let st0 := (firstFPTASStage0 n width I.capacity zMin zMax).val
  let hist :=
    (stepRange 0 n 1 (I.firstFPTASPushStage pHat zMin zMax ord blockSize width) [st0]).val
  obtain ⟨restH, hhist_eq⟩ := list_cons_of_head_eq_some hheadN
  have hterm_steps : (I.firstFPTASTermScan width stN).steps ≤
      (24 * width + 24) * n ^ 4 := by
    have ht := I.firstFPTASTermScan_steps_le width stN
    have hst_bd : stN.aMax + 1 ≤ 2 * n := by omega
    have ha : (n + 1) * (n + 1) * (stN.aMax + 1) ≤ 8 * n ^ 3 := by
      calc
        (n + 1) * (n + 1) * (stN.aMax + 1) ≤ (4 * n ^ 2) * (2 * n) :=
          Nat.mul_le_mul hn1_sq hst_bd
        _ = 8 * n ^ 3 := by ring
    calc
      (I.firstFPTASTermScan width stN).steps
          ≤ (n + 1) * (n + 1) * (stN.aMax + 1) * (3 * width + 3) := ht
      _ ≤ 8 * n ^ 3 * (3 * width + 3) := Nat.mul_le_mul_right _ ha
      _ = (24 * width + 24) * n ^ 3 := by ring
      _ ≤ (24 * width + 24) * n ^ 4 := Nat.mul_le_mul_left _ hn3_n4
  have htail_steps :
      (match (I.firstFPTASTermScan width stN).val with
      | none => Timed.pure (∅ : Finset (Fin n)) |>.tick 1
      | some (t, d, a, r) =>
          (firstFPTASBacktrackList pHat zMin zMax ord width (stN :: restH) n t d a r).bind
            listToFinsetTimed).steps ≤ 5 * n + 1 := by
    rcases (I.firstFPTASTermScan width stN).val with _ | ⟨t, d, a, r⟩
    · simp only [Timed.tick_steps, Timed.pure_steps]; omega
    · simp only [Timed.bind_steps]
      have h1 := firstFPTASBacktrackList_steps_le pHat zMin zMax ord width (stN :: restH) n t d a r
      have h2 := listToFinsetTimed_steps_le
        (firstFPTASBacktrackList pHat zMin zMax ord width (stN :: restH) n t d a r).val
      have h3 := firstFPTASBacktrackList_length_le pHat zMin zMax ord width (stN :: restH) n t d a r
      omega
  rw [I.firstFPTASCore_def]
  simp only [Timed.bind_steps]
  have hcore_eq :
      (match hist with
      | [] => Timed.pure (∅ : Finset (Fin n))
      | stN :: _ =>
          (I.firstFPTASTermScan width stN).bind fun bestOpt ↦
            match bestOpt with
            | none => Timed.pure ∅ |>.tick 1
            | some (t, d, a, r) =>
                (firstFPTASBacktrackList pHat zMin zMax ord width hist n t d a r).bind
                  listToFinsetTimed).steps =
      (I.firstFPTASTermScan width stN).steps +
      (match (I.firstFPTASTermScan width stN).val with
      | none => Timed.pure (∅ : Finset (Fin n)) |>.tick 1
      | some (t, d, a, r) =>
          (firstFPTASBacktrackList pHat zMin zMax ord width (stN :: restH) n t d a r).bind
            listToFinsetTimed).steps := by
    have hhist_eq' : hist = stN :: restH := hhist_eq
    rw [hhist_eq']
    dsimp only
    rfl
  change I.sortColorArrayTimed.steps +
      ((I.computeBlockSizeTimed ord).steps +
        ((firstFPTASStage0 n width I.capacity zMin zMax).steps +
          ((stepRange 0 n 1 (I.firstFPTASPushStage pHat zMin zMax ord blockSize width)
              [st0]).steps +
            (match hist with
            | [] => Timed.pure (∅ : Finset (Fin n))
            | stN :: _ =>
                (I.firstFPTASTermScan width stN).bind fun bestOpt ↦
                  match bestOpt with
                  | none => Timed.pure ∅ |>.tick 1
                  | some (t, d, a, r) =>
                      (firstFPTASBacktrackList pHat zMin zMax ord width hist n t d a r).bind
                        listToFinsetTimed).steps))) + (5 * n + 2) ≤
    (120 * width + 96) * n ^ 4
  rw [hcore_eq]
  by_cases hn1 : n = 1
  · have hsr_eq :
        stepRange 0 n 1 (I.firstFPTASPushStage pHat zMin zMax ord blockSize width) [st0] =
          stepRange 0 1 1 (I.firstFPTASPushStage pHat zMin zMax ord blockSize width) [st0] :=
      congr_arg (fun k ↦
        stepRange 0 k 1 (I.firstFPTASPushStage pHat zMin zMax ord blockSize width) [st0]) hn1
    have hstep_n1 :
        (stepRange 0 n 1 (I.firstFPTASPushStage pHat zMin zMax ord blockSize width)
          [st0]).steps =
          (I.firstFPTASPushStage pHat zMin zMax ord blockSize width 0 [st0]).steps + 1 := by
      rw [hsr_eq, stepRange_succ, Timed.tick_steps, Timed.bind_steps, stepRange_zero,
        Timed.pure_steps]
    have hpush0 := I.firstFPTASPushStage_steps_le pHat zMin zMax rfl ord blockSize
      (by omega : 0 < n) (I.firstFPTASStage0_sound pHat zMin zMax ord blockSize width)
    have hst0_a : st0.aMax = 0 := by
      have hs0 := I.firstFPTASStage0_sound pHat zMin zMax ord blockSize width
      cases hs0 with
      | zero _ ha0 _ => exact ha0
    have hblk0 : blockSize.get 0 (by omega) ≤ 1 := by
      have := hblk_le 0 (by omega); omega
    have hpush0_bd :
        (I.firstFPTASPushStage pHat zMin zMax ord blockSize width 0 [st0]).steps ≤
          36 * width + 22 := by
      have hn1_sq' : n + 1 = 1 + 1 := by rw [hn1]
      have hsub : (n + 1) * (n + 1) * (width + 1) * (blockSize.get 0 (by omega) + 1) +
          (n + 1) * (n + 1) * (7 * width + 3) * (st0.aMax + 1) + 2 ≤
          (1 + 1) * (1 + 1) * (width + 1) * (1 + 1) +
          (1 + 1) * (1 + 1) * (7 * width + 3) * (0 + 1) + 2 := by
        rw [hst0_a, hn1_sq']
        gcongr
      dsimp only [width, st0] at hsub
      exact le_trans hpush0 (le_trans hsub (by omega))
    have hsort1 : I.sortColorArrayTimed.steps ≤ 6 := le_trans hsort_steps (by rw [hn1])
    have hblk1 : (I.computeBlockSizeTimed ord).steps ≤ 13 := le_trans hblk_spec.2 (by rw [hn1])
    have hst01 : (firstFPTASStage0 n width I.capacity zMin zMax).steps ≤ 4 * width + 2 :=
      le_trans hst0_steps (by rw [hn1]; simp)
    have hterm1 : (I.firstFPTASTermScan width stN).steps ≤ 24 * width + 24 :=
      le_trans hterm_steps (by rw [hn1]; simp)
    have htail1 :
        (match (I.firstFPTASTermScan width stN).val with
        | none => Timed.pure (∅ : Finset (Fin n)) |>.tick 1
        | some (t, d, a, r) =>
            (firstFPTASBacktrackList pHat zMin zMax ord width (stN :: restH) n t d a r).bind
              listToFinsetTimed).steps ≤ 6 :=
      le_trans htail_steps (by rw [hn1])
    have hrhs : (120 * width + 96) * n ^ 4 = 120 * width + 96 := by rw [hn1]; ring
    omega
  · have hn2 : 2 ≤ n := by omega
    have hdp_steps' :
        (stepRange 0 n 1 (I.firstFPTASPushStage pHat zMin zMax ord blockSize width)
          [st0]).steps ≤ (50 * width + 26) * n ^ 4 + 3 * n := by
      have ht1 : (n + 1) * (n + 1) * (width + 1) *
          (∑ j ∈ Finset.range n, if hj : j < n then blockSize.get j hj + 1 else 0) ≤
          8 * (width + 1) * n ^ 4 := by
        have ha : (n + 1) * (n + 1) * (width + 1) ≤ 4 * n ^ 2 * (width + 1) := by nlinarith
        have hb : 4 * n ^ 2 * (width + 1) *
            (∑ j ∈ Finset.range n, if hj : j < n then blockSize.get j hj + 1 else 0) ≤
            4 * n ^ 2 * (width + 1) * (2 * n ^ 2) :=
          Nat.mul_le_mul_left _ hsum_blk
        calc
          _ ≤ 4 * n ^ 2 * (width + 1) *
              (∑ j ∈ Finset.range n, if hj : j < n then blockSize.get j hj + 1 else 0) :=
            Nat.mul_le_mul_right _ ha
          _ ≤ 4 * n ^ 2 * (width + 1) * (2 * n ^ 2) := hb
          _ = 8 * (width + 1) * n ^ 4 := by ring
      have ht2 : (n + 1) * (n + 1) * (7 * width + 3) *
          (1 + ∑ j ∈ Finset.range n, if hj : j < n then blockSize.get j hj + 1 else 0) ≤
          (42 * width + 18) * n ^ 4 := by
        have ha4 : 4 * ((n + 1) * (n + 1)) ≤ 9 * n ^ 2 := by nlinarith only [hn2]
        have hsum4 : 4 * (1 + ∑ j ∈ Finset.range n,
            (if hj : j < n then blockSize.get j hj + 1 else 0)) ≤ 9 * n ^ 2 := by
          have : 4 ≤ n ^ 2 := by nlinarith only [hn2]
          omega
        have h16 : 16 * ((n + 1) * (n + 1) *
            (1 + ∑ j ∈ Finset.range n, if hj : j < n then blockSize.get j hj + 1 else 0)) ≤
            16 * (6 * n ^ 4) := by
          calc
            16 * ((n + 1) * (n + 1) *
                (1 + ∑ j ∈ Finset.range n, if hj : j < n then blockSize.get j hj + 1 else 0))
                = (4 * ((n + 1) * (n + 1))) *
                  (4 * (1 + ∑ j ∈ Finset.range n,
                    if hj : j < n then blockSize.get j hj + 1 else 0)) := by ring
            _ ≤ (9 * n ^ 2) * (9 * n ^ 2) := Nat.mul_le_mul ha4 hsum4
            _ = 81 * n ^ 4 := by ring
            _ ≤ 16 * (6 * n ^ 4) := by omega
        have h6 : (n + 1) * (n + 1) *
            (1 + ∑ j ∈ Finset.range n, if hj : j < n then blockSize.get j hj + 1 else 0) ≤
            6 * n ^ 4 := by omega
        calc
          (n + 1) * (n + 1) * (7 * width + 3) *
              (1 + ∑ j ∈ Finset.range n, if hj : j < n then blockSize.get j hj + 1 else 0)
              = (7 * width + 3) * ((n + 1) * (n + 1) *
                  (1 + ∑ j ∈ Finset.range n,
                    if hj : j < n then blockSize.get j hj + 1 else 0)) := by ring
          _ ≤ (7 * width + 3) * (6 * n ^ 4) := Nat.mul_le_mul_left _ h6
          _ = (42 * width + 18) * n ^ 4 := by ring
      have h8 : 8 * (width + 1) * n ^ 4 + (42 * width + 18) * n ^ 4 =
          (50 * width + 26) * n ^ 4 := by ring
      exact le_trans hdp_steps
        (Nat.add_le_add_right (le_trans (Nat.add_le_add ht1 ht2) (le_of_eq h8)) _)
    have hsort_bd : n * (n + 1) + 3 * n + 1 ≤ 6 * n ^ 2 := by nlinarith only [hn2]
    have hblk_bd : (I.computeBlockSizeTimed ord).steps ≤ 11 * n + 2 := hblk_spec.2
    have hsum_rem : 6 * n ^ 2 + (11 * n + 2) + (4 * n ^ 2 * width + 2) + 3 * n + (5 * n + 1) +
        (5 * n + 2) ≤ 5 * n ^ 4 + width * n ^ 4 := by
      have hn2_sq : 4 ≤ n ^ 2 := by nlinarith only [hn2]
      have hn4_ge : 4 * n ^ 2 ≤ n ^ 4 := by nlinarith only [hn2_sq]
      have hn_sq2 : 2 * n ≤ n ^ 2 := by nlinarith only [hn2]
      have h20 : 6 * n ^ 2 + 24 * n + 7 ≤ 20 * n ^ 2 := by linarith only [hn2_sq, hn_sq2]
      have h20_n4 : 20 * n ^ 2 ≤ 5 * n ^ 4 := by nlinarith only [hn4_ge]
      have hw4 : 4 * width * n ^ 2 ≤ width * n ^ 4 := by
        calc 4 * width * n ^ 2 = width * (4 * n ^ 2) := by ring
          _ ≤ width * n ^ 4 := Nat.mul_le_mul_left _ hn4_ge
      calc 6 * n ^ 2 + (11 * n + 2) + (4 * n ^ 2 * width + 2) + 3 * n + (5 * n + 1) +
            (5 * n + 2)
          = (6 * n ^ 2 + 24 * n + 7) + 4 * width * n ^ 2 := by ring
        _ ≤ 5 * n ^ 4 + width * n ^ 4 := Nat.add_le_add (le_trans h20 h20_n4) hw4
    have hmul_expand :
        (50 * width + 26) * n ^ 4 + (24 * width + 24) * n ^ 4 + (5 * n ^ 4 + width * n ^ 4) ≤
          (120 * width + 96) * n ^ 4 := by
      have h75 : (50 * width + 26) * n ^ 4 + (24 * width + 24) * n ^ 4 +
          (5 * n ^ 4 + width * n ^ 4) = (75 * width + 55) * n ^ 4 := by ring
      rw [h75]
      exact Nat.mul_le_mul_right _ (by omega)
    have h1 : I.sortColorArrayTimed.steps ≤ 6 * n ^ 2 := le_trans hsort_steps hsort_bd
    have hstep_sum :=
      Nat.add_le_add
        (Nat.add_le_add h1
          (Nat.add_le_add hblk_bd
            (Nat.add_le_add hst0_steps
              (Nat.add_le_add hdp_steps'
                (Nat.add_le_add hterm_steps htail_steps)))))
        (le_refl (5 * n + 2))
    refine le_trans hstep_sum ?_
    calc 6 * n ^ 2 + ((11 * n + 2) + ((4 * n ^ 2 * width + 2) +
            (((50 * width + 26) * n ^ 4 + 3 * n) +
              ((24 * width + 24) * n ^ 4 + (5 * n + 1))))) + (5 * n + 2)
        = (50 * width + 26) * n ^ 4 + (24 * width + 24) * n ^ 4 +
            (6 * n ^ 2 + (11 * n + 2) + (4 * n ^ 2 * width + 2) + 3 * n + (5 * n + 1) +
              (5 * n + 2)) := by ring
      _ ≤ (50 * width + 26) * n ^ 4 + (24 * width + 24) * n ^ 4 +
            (5 * n ^ 4 + width * n ^ 4) := Nat.add_le_add_left hsum_rem _
      _ ≤ (120 * width + 96) * n ^ 4 := hmul_expand

/-- Explicit $O(n^4 \cdot \mathrm{width})$ total execution step bound for `firstFPTASCore`
across all phases (sorting, block-size scan, stage-0 initialization, bottom-up DP loops,
terminal scan, $O(n)$ backtracking, and `listToFinsetTimed`). -/
theorem firstFPTASCore_steps_le [NeZero n] (pHat : Fin n → ℤ) (zMin zMax : ℤ) :
    (I.firstFPTASCore pHat zMin zMax).steps ≤
      (120 * Int.toNat (zMax - zMin + 1) + 96) * n ^ 4 :=
  le_trans (Nat.le_add_right _ _) (I.firstFPTASCore_steps_add_setup_le pHat zMin zMax)

/-- **Theorem 5.2 (executable, nonnegative profits)**:
`firstFPTASExec` executes in at most $696 \, n^5 / \varepsilon$ elementary steps across all
phases. -/
theorem firstFPTASExec_steps_le_nonneg [NeZero n]
    (hnonneg : ∀ i : Fin n, 0 ≤ I.profit i) {LB : ℤ} {ε : ℝ}
    (hLB : 0 < LB) (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    ((I.firstFPTASExec LB ε).steps : ℝ) ≤ 696 * (n : ℝ) ^ 5 / ε := by
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hpi : (I.fptasProfitLevels LB ε : ℝ) ≤ 3 * (n : ℝ) / ε + 2 :=
    I.firstFPTAS_profitLevels_nonneg_le hnonneg hLB hε_pos
  have hpi_sim : (I.fptasProfitLevels LB ε : ℝ) ≤ 5 * (n : ℝ) / ε := by
    have heq : 3 * (n : ℝ) / ε + 2 = (3 * (n : ℝ) + 2 * ε) / ε := by field_simp
    have hle : 3 * (n : ℝ) / ε + 2 ≤ 5 * (n : ℝ) / ε := by
      rw [heq]
      exact div_le_div_of_nonneg_right (by nlinarith) (le_of_lt hε_pos)
    exact le_trans hpi hle
  have hcore : ((I.firstFPTASExec LB ε).steps : ℝ) ≤
      (120 * (I.fptasProfitLevels LB ε : ℝ) + 96) * (n : ℝ) ^ 4 := by
    have hstep : (I.firstFPTASExec LB ε).steps ≤
        (120 * Int.toNat (I.fptasZMax LB ε - I.fptasZMin LB ε + 1) + 96) * n ^ 4 :=
      le_trans (I.firstFPTASExec_steps_le_setup_add LB ε)
        (Nat.add_comm _ _ ▸ I.firstFPTASCore_steps_add_setup_le
          (I.scaledProfits LB ε) (I.fptasZMin LB ε) (I.fptasZMax LB ε))
    exact_mod_cast hstep
  have h96 : (96 : ℝ) * (n : ℝ) ^ 4 ≤ 96 * (n : ℝ) ^ 5 / ε := by
    have heq : (96 : ℝ) * (n : ℝ) ^ 4 = (96 * (n : ℝ) ^ 4 * ε) / ε := by field_simp
    rw [heq]
    exact div_le_div_of_nonneg_right (by nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ n) 4])
      (le_of_lt hε_pos)
  calc
    ((I.firstFPTASExec LB ε).steps : ℝ)
        ≤ (120 * (I.fptasProfitLevels LB ε : ℝ) + 96) * (n : ℝ) ^ 4 := hcore
    _ ≤ (120 * (5 * (n : ℝ) / ε) + 96) * (n : ℝ) ^ 4 := by
        gcongr
    _ = 600 * (n : ℝ) ^ 5 / ε + 96 * (n : ℝ) ^ 4 := by ring
    _ ≤ 600 * (n : ℝ) ^ 5 / ε + 96 * (n : ℝ) ^ 5 / ε := by linarith
    _ = 696 * (n : ℝ) ^ 5 / ε := by ring

/-- **Theorem 5.2 (executable, arbitrary integer profits)**:
for arbitrary integer profits with $0 \le p_{\max} \le \mathrm{LB}$ and $\varepsilon \in (0, 1)$,
`firstFPTASExec` executes in at most $1056 \, n^6 / \varepsilon$ elementary steps across all
phases. -/
theorem firstFPTASExec_steps_le_general [NeZero n]
    (hp_nonneg : 0 ≤ I.pMax) {LB : ℤ} {ε : ℝ}
    (hLB_lo : I.pMax ≤ LB) (hLB : 0 < LB) (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    ((I.firstFPTASExec LB ε).steps : ℝ) ≤ 1056 * (n : ℝ) ^ 6 / ε := by
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hpi : (I.fptasProfitLevels LB ε : ℝ) ≤ 5 * (n : ℝ) ^ 2 / ε + 3 :=
    I.firstFPTAS_profitLevels_general_bigO_le hp_nonneg hLB_lo hLB hε_pos
  have hpi_sim : (I.fptasProfitLevels LB ε : ℝ) ≤ 8 * (n : ℝ) ^ 2 / ε := by
    have heq : 5 * (n : ℝ) ^ 2 / ε + 3 = (5 * (n : ℝ) ^ 2 + 3 * ε) / ε := by field_simp
    have hle : 5 * (n : ℝ) ^ 2 / ε + 3 ≤ 8 * (n : ℝ) ^ 2 / ε := by
      rw [heq]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (n : ℝ)]) (le_of_lt hε_pos)
    exact le_trans hpi hle
  have hcore : ((I.firstFPTASExec LB ε).steps : ℝ) ≤
      (120 * (I.fptasProfitLevels LB ε : ℝ) + 96) * (n : ℝ) ^ 4 := by
    have hstep : (I.firstFPTASExec LB ε).steps ≤
        (120 * Int.toNat (I.fptasZMax LB ε - I.fptasZMin LB ε + 1) + 96) * n ^ 4 :=
      le_trans (I.firstFPTASExec_steps_le_setup_add LB ε)
        (Nat.add_comm _ _ ▸ I.firstFPTASCore_steps_add_setup_le
          (I.scaledProfits LB ε) (I.fptasZMin LB ε) (I.fptasZMax LB ε))
    exact_mod_cast hstep
  have h96 : (96 : ℝ) * (n : ℝ) ^ 4 ≤ 96 * (n : ℝ) ^ 6 / ε := by
    have heq : (96 : ℝ) * (n : ℝ) ^ 4 = (96 * (n : ℝ) ^ 4 * ε) / ε := by field_simp
    rw [heq]
    have hn_sq : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    have hn46 : (n : ℝ) ^ 4 ≤ (n : ℝ) ^ 6 := by
      calc
        (n : ℝ) ^ 4 = (n : ℝ) ^ 4 * 1 := by ring
        _ ≤ (n : ℝ) ^ 4 * (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hn_sq (pow_nonneg (by positivity : (0 : ℝ) ≤ n) 4)
        _ = (n : ℝ) ^ 6 := by ring
    exact div_le_div_of_nonneg_right
      (by nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ n) 4]) (le_of_lt hε_pos)
  calc
    ((I.firstFPTASExec LB ε).steps : ℝ)
        ≤ (120 * (I.fptasProfitLevels LB ε : ℝ) + 96) * (n : ℝ) ^ 4 := hcore
    _ ≤ (120 * (8 * (n : ℝ) ^ 2 / ε) + 96) * (n : ℝ) ^ 4 := by
        gcongr
    _ = 960 * (n : ℝ) ^ 6 / ε + 96 * (n : ℝ) ^ 4 := by ring
    _ ≤ 960 * (n : ℝ) ^ 6 / ε + 96 * (n : ℝ) ^ 6 / ε := by linarith
    _ = 1056 * (n : ℝ) ^ 6 / ε := by ring

/-- **Theorem 5.2, formal $O(n^5 / \varepsilon)$ `Cslib.CostIsBigO` bound over execution steps
(nonnegative profits)** of `firstFPTASExec`. -/
theorem firstFPTASExec_work_nonneg_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 5 * (p.2 : ℝ))
      (fun inp : FirstFPTASNonnegInput ↦ (inp.n, Nat.ceil (1 / inp.ε)))
      (fun inp ↦
        let _ : NeZero inp.n := ⟨Nat.pos_iff_ne_zero.mp inp.hn⟩
        (inp.inst.firstFPTASExec inp.LB inp.ε).steps) := by
  refine ⟨fun p : ℕ × ℕ ↦ 696 * (p.1 : ℝ) ^ 5 * (p.2 : ℝ), ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    dsimp only
    have h1 : (p.1 : ℝ) ≤ (q.1 : ℝ) := Nat.cast_le.mpr hpq.1
    have h2 : (p.2 : ℝ) ≤ (q.2 : ℝ) := Nat.cast_le.mpr hpq.2
    gcongr
  · intro p; positivity
  · have hEq :
        (fun p : ℕ × ℕ ↦ 696 * (p.1 : ℝ) ^ 5 * (p.2 : ℝ)) =
          fun p : ℕ × ℕ ↦ 696 * ((p.1 : ℝ) ^ 5 * (p.2 : ℝ)) := by
      funext p; ring
    rw [hEq]
    exact (Asymptotics.isBigO_refl _ Filter.atTop).const_mul_left 696
  · intro inp
    rcases inp with ⟨n, m, I, LB, ε, hn, hnonneg, hLB, hε_pos, hε_lt⟩
    let _ : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
    dsimp only
    have hbound := I.firstFPTASExec_steps_le_nonneg hnonneg hLB hε_pos hε_lt
    have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil (1 / ε)
    calc
      ((I.firstFPTASExec LB ε).steps : ℝ) ≤ 696 * (n : ℝ) ^ 5 / ε := hbound
      _ = 696 * (n : ℝ) ^ 5 * (1 / ε) := by ring
      _ ≤ 696 * (n : ℝ) ^ 5 * (Nat.ceil (1 / ε) : ℝ) := by gcongr

/-- **Theorem 5.2, formal $O(n^6 / \varepsilon)$ `Cslib.CostIsBigO` bound over execution steps
(arbitrary integer profits)** of `firstFPTASExec`. -/
theorem firstFPTASExec_work_general_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 6 * (p.2 : ℝ))
      (fun inp : FirstFPTASGeneralInput ↦ (inp.n, Nat.ceil (1 / inp.ε)))
      (fun inp ↦
        let _ : NeZero inp.n := ⟨Nat.pos_iff_ne_zero.mp inp.hn⟩
        (inp.inst.firstFPTASExec inp.LB inp.ε).steps) := by
  refine ⟨fun p : ℕ × ℕ ↦ 1056 * (p.1 : ℝ) ^ 6 * (p.2 : ℝ), ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    dsimp only
    have h1 : (p.1 : ℝ) ≤ (q.1 : ℝ) := Nat.cast_le.mpr hpq.1
    have h2 : (p.2 : ℝ) ≤ (q.2 : ℝ) := Nat.cast_le.mpr hpq.2
    gcongr
  · intro p; positivity
  · have hEq :
        (fun p : ℕ × ℕ ↦ 1056 * (p.1 : ℝ) ^ 6 * (p.2 : ℝ)) =
          fun p : ℕ × ℕ ↦ 1056 * ((p.1 : ℝ) ^ 6 * (p.2 : ℝ)) := by
      funext p; ring
    rw [hEq]
    exact (Asymptotics.isBigO_refl _ Filter.atTop).const_mul_left 1056
  · intro inp
    rcases inp with ⟨n, m, I, LB, ε, hn, hrange, hLB, hε_pos, hε_lt⟩
    let _ : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
    obtain ⟨hp_nonneg, hLB_lo⟩ := hrange inferInstance
    dsimp only
    have hbound := I.firstFPTASExec_steps_le_general hp_nonneg hLB_lo hLB hε_pos hε_lt
    have hceil : 1 / ε ≤ (Nat.ceil (1 / ε) : ℝ) := Nat.le_ceil (1 / ε)
    calc
      ((I.firstFPTASExec LB ε).steps : ℝ) ≤ 1056 * (n : ℝ) ^ 6 / ε := hbound
      _ = 1056 * (n : ℝ) ^ 6 * (1 / ε) := by ring
      _ ≤ 1056 * (n : ℝ) ^ 6 * (Nat.ceil (1 / ε) : ℝ) := by gcongr

/-! ### End-to-End Computable Algorithm 5.1 (`firstFPTASFullExec`) -/

/-- Valid input bundle for end-to-end computable Algorithm 5.1 with nonnegative profits. -/
structure FirstFPTASFullNonnegInput where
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

/-- Valid input bundle for end-to-end computable Algorithm 5.1 with arbitrary integer profits. -/
structure FirstFPTASFullGeneralInput where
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
@[expose] def fptasScaleFactorQ (n : ℕ) (LB : ℤ) (ε : ℚ) : ℚ :=
  ε * (LB : ℚ) / (n : ℚ)

/-- Computable rational profit-window endpoint helper `[zMin, zMax]` for `firstFPTASFullExec`. -/
@[expose] def firstFPTASMkWindowQ (LB : ℤ) (ε : ℚ) (allNonneg : Bool) (pmax : ℤ) :
    ℤ × ℤ :=
  let lam := fptasScaleFactorQ n LB ε
  (if allNonneg then 0 else ⌊-(n : ℚ) * (pmax : ℚ) / lam⌋,
   if allNonneg then ⌈(fptasUB LB : ℚ) / lam⌉
   else ⌈((fptasUB LB : ℚ) + (n : ℚ) * (pmax : ℚ)) / lam⌉)

/-- End-to-end computable step-counted implementation of Algorithm 5.1 taking only `(I, ε : ℚ)`:
runs the $O(n)$ LP solver and rounding pass (`lpLowerBoundExec`) to obtain $\mathrm{LB}$,
executes $O(n)$ profit-window and scaling setup (`profitWindowSetupTimed`), and runs
`firstFPTASCore`. -/
@[expose] def firstFPTASFullExec [NeZero n] (ε : ℚ) : Timed (Finset (Fin n)) :=
  I.lpLowerBoundExec.bind fun LB ↦
    if 0 < LB ∧ 0 < ε then
      (profitWindowSetupTimed I.profit (firstFPTASMkWindowQ (n := n) LB ε)
        (fun pi ↦ ⌊(pi : ℚ) / fptasScaleFactorQ n LB ε⌋)).bind fun res ↦
          I.firstFPTASCore res.1 res.2.1 res.2.2
    else
      Timed.pure ∅

theorem firstFPTASFullExec_def [NeZero n] (ε : ℚ) :
    I.firstFPTASFullExec ε =
      I.lpLowerBoundExec.bind fun LB ↦
        if 0 < LB ∧ 0 < ε then
          (profitWindowSetupTimed I.profit (firstFPTASMkWindowQ (n := n) LB ε)
            (fun pi ↦ ⌊(pi : ℚ) / fptasScaleFactorQ n LB ε⌋)).bind fun res ↦
              I.firstFPTASCore res.1 res.2.1 res.2.2
        else
          Timed.pure ∅ := rfl

private lemma rat_floor_eq_real_floor (q : ℚ) : ⌊(q : ℝ)⌋ = ⌊q⌋ :=
  Int.floor_eq_iff.mpr ⟨by exact_mod_cast Int.floor_le q, by exact_mod_cast Int.lt_floor_add_one q⟩

private lemma rat_ceil_eq_real_ceil (q : ℚ) : ⌈(q : ℝ)⌉ = ⌈q⌉ :=
  Int.ceil_eq_iff.mpr
    ⟨sub_lt_iff_lt_add.mpr (by exact_mod_cast Int.ceil_lt_add_one q),
     by exact_mod_cast Int.le_ceil q⟩

private lemma firstFPTASFullExec_eq_firstFPTASExec [NeZero n] {ε : ℚ}
    (hLB : 0 < I.lpLowerBoundExec.val) (hε : 0 < ε) :
    (I.firstFPTASFullExec ε).val =
      (I.firstFPTASExec I.lpLowerBoundExec.val (ε : ℝ)).val ∧
    (I.firstFPTASFullExec ε).steps =
      I.lpLowerBoundExec.steps +
        (I.firstFPTASExec I.lpLowerBoundExec.val (ε : ℝ)).steps := by
  have hsetup :
      profitWindowSetupTimed I.profit
          (firstFPTASMkWindowQ (n := n) I.lpLowerBoundExec.val ε)
          (fun pi ↦ ⌊(pi : ℚ) / fptasScaleFactorQ n I.lpLowerBoundExec.val ε⌋) =
        profitWindowSetupTimed I.profit
          (firstFPTASMkWindowℝ (n := n) I.lpLowerBoundExec.val (ε : ℝ))
          (fun pi ↦ ⌊(pi : ℝ) / fptasScaleFactor n I.lpLowerBoundExec.val (ε : ℝ)⌋) := by
    have hlam : ((fptasScaleFactorQ n I.lpLowerBoundExec.val ε : ℚ) : ℝ) =
        fptasScaleFactor n I.lpLowerBoundExec.val (ε : ℝ) := by
      rw [fptasScaleFactorQ, fptasScaleFactor_def]
      push_cast
      rfl
    have h1 : firstFPTASMkWindowQ (n := n) I.lpLowerBoundExec.val ε =
        firstFPTASMkWindowℝ (n := n) I.lpLowerBoundExec.val (ε : ℝ) := by
      funext allNonneg pmax
      unfold firstFPTASMkWindowQ
      rw [firstFPTASMkWindowℝ_def]
      refine Prod.ext ?_ ?_
      · cases allNonneg
        · simp only [Bool.false_eq_true, ↓reduceIte, ← rat_floor_eq_real_floor, ← hlam]
          push_cast; rfl
        · rfl
      · cases allNonneg
        · simp only [Bool.false_eq_true, ↓reduceIte, ← rat_ceil_eq_real_ceil, ← hlam]
          push_cast; rfl
        · simp only [↓reduceIte, ← rat_ceil_eq_real_ceil, ← hlam]
          push_cast; rfl
    have h2 : (fun pi : ℤ ↦ ⌊(pi : ℚ) / fptasScaleFactorQ n I.lpLowerBoundExec.val ε⌋) =
        (fun pi : ℤ ↦ ⌊(pi : ℝ) / fptasScaleFactor n I.lpLowerBoundExec.val (ε : ℝ)⌋) := by
      funext pi
      rw [← rat_floor_eq_real_floor, ← hlam]
      push_cast; rfl
    rw [h1, h2]
  rw [I.firstFPTASFullExec_def, I.firstFPTASExec_def]
  simp only [Timed.bind_val, Timed.bind_steps, hLB, hε, and_self, ↓reduceIte]
  rw [hsetup]
  exact ⟨rfl, rfl⟩

/-- End-to-end computable Algorithm 5.1 always returns a feasible $\mathrm{ColKP}$ solution. -/
theorem firstFPTASFullExec_isFeasible [NeZero n] (ε : ℚ) :
    I.IsFeasible (I.firstFPTASFullExec ε).val := by
  rw [I.firstFPTASFullExec_def, Timed.bind_val]
  split_ifs
  · simp only [Timed.bind_val]
    exact I.firstFPTASCore_isFeasible _ _ _
  · exact I.isFeasible_empty

/-- **Proposition 5.1 (end-to-end computable)**: for every $\varepsilon \in (0, 1) \cap \mathbb{Q}$,
`firstFPTASFullExec` computes $\mathrm{LB}$ via `lpLowerBoundExec` and returns a feasible solution
with profit at least $(1 - \varepsilon)\mathrm{OPT}$. -/
theorem firstFPTASFullExec_approx_guarantee [NeZero n]
    (hw : ∀ i : Fin n, I.weight i ≤ I.capacity) (hprof : I.HasBoundedProfitRange)
    {ε : ℚ} (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    (1 - (ε : ℝ)) * (I.opt : ℝ) ≤ (I.totalProfit (I.firstFPTASFullExec ε).val : ℝ) := by
  have hLB_lo : I.pMax ≤ I.lpLowerBoundExec.val := I.pMax_le_lpLowerBoundExec
  have hLB_pos : 0 < I.lpLowerBoundExec.val := lt_of_lt_of_le hprof.1 hLB_lo
  have heq := (I.firstFPTASFullExec_eq_firstFPTASExec hLB_pos hε_pos).1
  rw [heq]
  exact I.firstFPTASExec_approx_guarantee hprof hLB_lo (I.lpLowerBoundExec_le_opt hw)
    (by rw [fptasUB_def]; exact I.opt_le_three_mul_lpLowerBoundExec)
    (by exact_mod_cast hε_pos) (by exact_mod_cast hε_lt)

/-- **Theorem 5.2 (end-to-end computable, nonnegative profits)**: `firstFPTASFullExec` executes
in at most $3400012871 \, n^5 / \varepsilon$ elementary steps across all phases including the
$O(n)$ LP solver, `lpRoundPostExecQ`, profit-window setup, DP, backtracking, and
`listToFinsetTimed`. -/
theorem firstFPTASFullExec_steps_le_nonneg [NeZero n]
    (hnonneg : ∀ i : Fin n, 0 ≤ I.profit i) (hp_pos : 0 < I.pMax)
    {ε : ℚ} (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    ((I.firstFPTASFullExec ε).steps : ℝ) ≤ 3400012871 * (n : ℝ) ^ 5 / (ε : ℝ) := by
  have hLB_pos : 0 < I.lpLowerBoundExec.val := lt_of_lt_of_le hp_pos I.pMax_le_lpLowerBoundExec
  have heq := (I.firstFPTASFullExec_eq_firstFPTASExec hLB_pos hε_pos).2
  have h1 : ((I.lpLowerBoundExec).steps : ℝ) ≤ 1700012048 * (n : ℝ) + 1700000127 := by
    exact_mod_cast I.lpLowerBoundExec_steps_le
  have hεR_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε_pos
  have hεR_lt : (ε : ℝ) < 1 := by exact_mod_cast hε_lt
  have h2 := I.firstFPTASExec_steps_le_nonneg hnonneg hLB_pos hεR_pos hεR_lt
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hn5_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ hn_pos
  have hn4_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 4 := one_le_pow₀ hn_pos
  have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 5 / (ε : ℝ) := by
    rw [le_div_iff₀ hεR_pos]
    have hn_n5 : (n : ℝ) ≤ (n : ℝ) ^ 5 := by
      calc (n : ℝ) = (n : ℝ) * 1 := by ring
        _ ≤ (n : ℝ) * (n : ℝ) ^ 4 := mul_le_mul_of_nonneg_left hn4_ge1 (by positivity)
        _ = (n : ℝ) ^ 5 := by ring
    nlinarith
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ 5 / (ε : ℝ) := by
    rw [le_div_iff₀ hεR_pos]
    nlinarith
  calc ((I.firstFPTASFullExec ε).steps : ℝ)
      = ((I.lpLowerBoundExec).steps : ℝ) +
          ((I.firstFPTASExec I.lpLowerBoundExec.val (ε : ℝ)).steps : ℝ) := by
        rw [heq, Nat.cast_add]
    _ ≤ (1700012048 * (n : ℝ) + 1700000127) + 696 * (n : ℝ) ^ 5 / (ε : ℝ) :=
        add_le_add h1 h2
    _ ≤ (1700012048 * ((n : ℝ) ^ 5 / (ε : ℝ)) + 1700000127 * ((n : ℝ) ^ 5 / (ε : ℝ))) +
          696 * (n : ℝ) ^ 5 / (ε : ℝ) :=
        add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left hn_le (by norm_num))
            (le_mul_of_one_le_right (by norm_num) h1_le))
          le_rfl
    _ = 3400012871 * (n : ℝ) ^ 5 / (ε : ℝ) := by ring

/-- **Theorem 5.2 (end-to-end computable, arbitrary integer profits)**: `firstFPTASFullExec`
executes in at most $3400013231 \, n^6 / \varepsilon$ elementary steps across all phases. -/
theorem firstFPTASFullExec_steps_le_general [NeZero n]
    (hprof : I.HasBoundedProfitRange) {ε : ℚ} (hε_pos : 0 < ε) (hε_lt : ε < 1) :
    ((I.firstFPTASFullExec ε).steps : ℝ) ≤ 3400013231 * (n : ℝ) ^ 6 / (ε : ℝ) := by
  have hLB_lo : I.pMax ≤ I.lpLowerBoundExec.val := I.pMax_le_lpLowerBoundExec
  have hLB_pos : 0 < I.lpLowerBoundExec.val := lt_of_lt_of_le hprof.1 hLB_lo
  have hp_nonneg : 0 ≤ I.pMax := le_of_lt hprof.1
  have heq := (I.firstFPTASFullExec_eq_firstFPTASExec hLB_pos hε_pos).2
  have h1 : ((I.lpLowerBoundExec).steps : ℝ) ≤ 1700012048 * (n : ℝ) + 1700000127 := by
    exact_mod_cast I.lpLowerBoundExec_steps_le
  have hεR_pos : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε_pos
  have hεR_lt : (ε : ℝ) < 1 := by exact_mod_cast hε_lt
  have h2 := I.firstFPTASExec_steps_le_general hp_nonneg hLB_lo hLB_pos hεR_pos hεR_lt
  have hn_pos : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hn6_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 6 := one_le_pow₀ hn_pos
  have hn5_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ 5 := one_le_pow₀ hn_pos
  have hn_le : (n : ℝ) ≤ (n : ℝ) ^ 6 / (ε : ℝ) := by
    rw [le_div_iff₀ hεR_pos]
    have hn_n6 : (n : ℝ) ≤ (n : ℝ) ^ 6 := by
      calc (n : ℝ) = (n : ℝ) * 1 := by ring
        _ ≤ (n : ℝ) * (n : ℝ) ^ 5 := mul_le_mul_of_nonneg_left hn5_ge1 (by positivity)
        _ = (n : ℝ) ^ 6 := by ring
    nlinarith
  have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ 6 / (ε : ℝ) := by
    rw [le_div_iff₀ hεR_pos]
    nlinarith
  calc ((I.firstFPTASFullExec ε).steps : ℝ)
      = ((I.lpLowerBoundExec).steps : ℝ) +
          ((I.firstFPTASExec I.lpLowerBoundExec.val (ε : ℝ)).steps : ℝ) := by
        rw [heq, Nat.cast_add]
    _ ≤ (1700012048 * (n : ℝ) + 1700000127) + 1056 * (n : ℝ) ^ 6 / (ε : ℝ) :=
        add_le_add h1 h2
    _ ≤ (1700012048 * ((n : ℝ) ^ 6 / (ε : ℝ)) + 1700000127 * ((n : ℝ) ^ 6 / (ε : ℝ))) +
          1056 * (n : ℝ) ^ 6 / (ε : ℝ) :=
        add_le_add
          (add_le_add (mul_le_mul_of_nonneg_left hn_le (by norm_num))
            (le_mul_of_one_le_right (by norm_num) h1_le))
          le_rfl
    _ = 3400013231 * (n : ℝ) ^ 6 / (ε : ℝ) := by ring

/-- **Theorem 5.2, formal $O(n^5 / \varepsilon)$ `Cslib.CostIsBigO` bound over execution steps
(nonnegative profits)** of the end-to-end computable `firstFPTASFullExec`. -/
theorem firstFPTASFullExec_work_nonneg_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 5 * (p.2 : ℝ))
      (fun inp : FirstFPTASFullNonnegInput ↦ (inp.n, Nat.ceil (1 / (inp.ε : ℝ))))
      (fun inp ↦
        let _ : NeZero inp.n := ⟨Nat.pos_iff_ne_zero.mp inp.hn⟩
        (inp.inst.firstFPTASFullExec inp.ε).steps) := by
  refine ⟨fun p : ℕ × ℕ ↦ 3400012871 * (p.1 : ℝ) ^ 5 * (p.2 : ℝ), ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    dsimp only
    have h1 : (p.1 : ℝ) ≤ (q.1 : ℝ) := Nat.cast_le.mpr hpq.1
    have h2 : (p.2 : ℝ) ≤ (q.2 : ℝ) := Nat.cast_le.mpr hpq.2
    gcongr
  · intro p; positivity
  · simpa only [mul_assoc] using
      (Asymptotics.isBigO_refl (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 5 * (p.2 : ℝ))
        Filter.atTop).const_mul_left 3400012871
  · intro inp
    rcases inp with ⟨n, m, I, ε, hn, _, hnonneg, ⟨i0, hi0⟩, hε_pos, hε_lt⟩
    let _ : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
    dsimp only
    have hp_pos : 0 < I.pMax := lt_of_lt_of_le hi0 (I.profit_le_pMax i0)
    have hbound := I.firstFPTASFullExec_steps_le_nonneg hnonneg hp_pos hε_pos hε_lt
    have hceil : 1 / (ε : ℝ) ≤ (Nat.ceil (1 / (ε : ℝ)) : ℝ) := Nat.le_ceil (1 / (ε : ℝ))
    calc
      ((I.firstFPTASFullExec ε).steps : ℝ) ≤ 3400012871 * (n : ℝ) ^ 5 / (ε : ℝ) := hbound
      _ = 3400012871 * (n : ℝ) ^ 5 * (1 / (ε : ℝ)) := by ring
      _ ≤ 3400012871 * (n : ℝ) ^ 5 * (Nat.ceil (1 / (ε : ℝ)) : ℝ) := by gcongr

/-- **Theorem 5.2, formal $O(n^6 / \varepsilon)$ `Cslib.CostIsBigO` bound over execution steps
(arbitrary integer profits)** of the end-to-end computable `firstFPTASFullExec`. -/
theorem firstFPTASFullExec_work_general_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 6 * (p.2 : ℝ))
      (fun inp : FirstFPTASFullGeneralInput ↦ (inp.n, Nat.ceil (1 / (inp.ε : ℝ))))
      (fun inp ↦
        let _ : NeZero inp.n := ⟨Nat.pos_iff_ne_zero.mp inp.hn⟩
        (inp.inst.firstFPTASFullExec inp.ε).steps) := by
  refine ⟨fun p : ℕ × ℕ ↦ 3400013231 * (p.1 : ℝ) ^ 6 * (p.2 : ℝ), ?_, ?_, ?_, ?_⟩
  · intro p q hpq
    dsimp only
    have h1 : (p.1 : ℝ) ≤ (q.1 : ℝ) := Nat.cast_le.mpr hpq.1
    have h2 : (p.2 : ℝ) ≤ (q.2 : ℝ) := Nat.cast_le.mpr hpq.2
    gcongr
  · intro p; positivity
  · simpa only [mul_assoc] using
      (Asymptotics.isBigO_refl (fun p : ℕ × ℕ ↦ (p.1 : ℝ) ^ 6 * (p.2 : ℝ))
        Filter.atTop).const_mul_left 3400013231
  · intro inp
    rcases inp with ⟨n, m, I, ε, hn, _, hrange, hε_pos, hε_lt⟩
    let _ : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
    dsimp only
    have hbound := I.firstFPTASFullExec_steps_le_general hrange hε_pos hε_lt
    have hceil : 1 / (ε : ℝ) ≤ (Nat.ceil (1 / (ε : ℝ)) : ℝ) := Nat.le_ceil (1 / (ε : ℝ))
    calc
      ((I.firstFPTASFullExec ε).steps : ℝ) ≤ 3400013231 * (n : ℝ) ^ 6 / (ε : ℝ) := hbound
      _ = 3400013231 * (n : ℝ) ^ 6 * (1 / (ε : ℝ)) := by ring
      _ ≤ 3400013231 * (n : ℝ) ^ 6 * (Nat.ceil (1 / (ε : ℝ)) : ℝ) := by gcongr

end ColoredKnapsack

/-! ### Worked Non-Vacuity Witness on Example 1.1 -/

private theorem runningExample_hasBoundedProfitRange' :
    runningExample.HasBoundedProfitRange := by
  rw [ColoredKnapsack.hasBoundedProfitRange_iff]
  have hp : runningExample.pMax = 12 := by decide
  rw [hp]
  refine ⟨by omega, ?_⟩
  decide

/-- Non-vacuity witness for `firstFPTASExec` on `runningExample` with `LB = 12`, `ε = 1 / 2`:
returns a feasible solution of profit at least `17 / 2` with a positive step count bounded by
`696 * 5 ^ 5 / (1 / 2)`. -/
theorem runningExample_fptasExec_half :
    runningExample.IsFeasible (runningExample.firstFPTASExec 12 (1 / 2)).val ∧
    (17 / 2 : ℝ) ≤
      (runningExample.totalProfit (runningExample.firstFPTASExec 12 (1 / 2)).val : ℝ) ∧
    0 < (runningExample.firstFPTASExec 12 (1 / 2)).steps ∧
    ((runningExample.firstFPTASExec 12 (1 / 2)).steps : ℝ) ≤ 696 * (5 : ℝ) ^ 5 / (1 / 2) := by
  have hp : runningExample.pMax = 12 := by decide
  have hopt : runningExample.opt = 17 := runningExample_isOptimal_star.2.2.2
  have hguar := runningExample.firstFPTASExec_approx_guarantee (LB := 12) (ε := 1 / 2)
    runningExample_hasBoundedProfitRange'
    (by rw [hp]) (by omega) (by rw [ColoredKnapsack.fptasUB_def]; omega)
    (by norm_num) (by norm_num)
  rw [hopt] at hguar
  have hall : ∀ i : Fin 5, 0 ≤ runningExample.profit i := by decide
  have hsteps := runningExample.firstFPTASExec_steps_le_nonneg (LB := 12) (ε := 1 / 2)
    hall (by norm_num) (by norm_num) (by norm_num)
  have hpos : 0 < (runningExample.firstFPTASExec 12 (1 / 2)).steps := by
    have hge := runningExample.firstFPTASExec_steps_ge_core 12 (1 / 2)
    rw [ColoredKnapsack.firstFPTASCore_def] at hge
    simp only [Timed.bind_steps] at hge
    have hsort_pos : 0 < runningExample.sortColorArrayTimed.steps := by
      rw [ColoredKnapsack.sortColorArrayTimed_def]
      simp only [Timed.bind_steps, SizedArray.mkTimed_steps]
      omega
    omega
  refine ⟨runningExample.firstFPTASExec_isFeasible 12 (1 / 2), ?_, hpos, hsteps⟩
  linarith

/-- Non-vacuity witness for the end-to-end computable `firstFPTASFullExec` on `runningExample`
with `ε = 1 / 2`: computes `LB = 12` internally via `lpLowerBoundExec` and returns a feasible
solution of profit at least `17 / 2` in positively many steps bounded by
`3400012871 * 5 ^ 5 / (1 / 2)`. -/
theorem runningExample_fptasFullExec_half :
    runningExample.IsFeasible (runningExample.firstFPTASFullExec (1 / 2)).val ∧
    (17 / 2 : ℝ) ≤
      (runningExample.totalProfit (runningExample.firstFPTASFullExec (1 / 2)).val : ℝ) ∧
    0 < (runningExample.firstFPTASFullExec (1 / 2)).steps ∧
    ((runningExample.firstFPTASFullExec (1 / 2)).steps : ℝ) ≤
      3400012871 * (5 : ℝ) ^ 5 / (1 / 2) := by
  have hp : runningExample.pMax = 12 := by decide
  have hopt : runningExample.opt = 17 := runningExample_isOptimal_star.2.2.2
  have hguar := runningExample.firstFPTASFullExec_approx_guarantee
    (by decide) runningExample_hasBoundedProfitRange' (ε := 1 / 2)
    (by norm_num) (by norm_num)
  rw [hopt] at hguar
  have hall : ∀ i : Fin 5, 0 ≤ runningExample.profit i := by decide
  have hsteps := runningExample.firstFPTASFullExec_steps_le_nonneg
    hall (by rw [hp]; norm_num) (ε := 1 / 2) (by norm_num) (by norm_num)
  have hpos : 0 < (runningExample.firstFPTASFullExec (1 / 2)).steps := by
    have hlb : 0 < runningExample.lpLowerBoundExec.val := by
      rw [ColoredKnapsack.runningExample_lpRoundExec.2.2.1]; norm_num
    have heq :=
      (runningExample.firstFPTASFullExec_eq_firstFPTASExec (ε := 1 / 2) hlb (by norm_num)).2
    have hexec_pos :
        0 < (runningExample.firstFPTASExec runningExample.lpLowerBoundExec.val
          ((1 / 2 : ℚ) : ℝ)).steps := by
      have hge := runningExample.firstFPTASExec_steps_ge_core runningExample.lpLowerBoundExec.val
        ((1 / 2 : ℚ) : ℝ)
      rw [ColoredKnapsack.firstFPTASCore_def] at hge
      simp only [Timed.bind_steps] at hge
      have hsort_pos : 0 < runningExample.sortColorArrayTimed.steps := by
        rw [ColoredKnapsack.sortColorArrayTimed_def]
        simp only [Timed.bind_steps, SizedArray.mkTimed_steps]
        omega
      omega
    omega
  refine ⟨runningExample.firstFPTASFullExec_isFeasible (1 / 2), ?_, hpos, ?_⟩
  · norm_num at hguar ⊢
    linarith
  · norm_num at hsteps ⊢
    exact hsteps

end Papers.arxiv_2609_17713
