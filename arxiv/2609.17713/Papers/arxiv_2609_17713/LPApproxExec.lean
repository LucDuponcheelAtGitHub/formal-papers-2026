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

public import Papers.arxiv_2609_17713.Defs
public import Papers.arxiv_2609_17713.Structure
public import Papers.arxiv_2609_17713.LPRounding
public import Papers.arxiv_2609_17713.LPApprox
public import Papers.arxiv_2609_17713.LPPrimalRecon
public import Papers.arxiv_2609_17713.StepModel
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Executable Step-Counted Algorithm 3.1 (`lpRoundExec` and `lpRoundPostExec`)

This module provides an executable, step-counted post-LP rounding and repair implementation
`ColoredKnapsack.lpRoundPostExec` (and computable `ℚ` variant `lpRoundPostExecQ`) as well as the
end-to-end computable $O(n)$ implementation `ColoredKnapsack.lpRoundExec` and lower-bound routine
`ColoredKnapsack.lpLowerBoundExec` for Algorithm 3.1 (`manuscript.tex:427-566`), combining the
$O(n)$ LP solver `lpSolveTimed` (`LPPrimalRecon.lean`) with `boyerMooreThresholdTimed` to run in
$O(n)$ elementary steps independent of the number of colors $m$.

## Main declarations

- `ColoredKnapsack.lpRoundPostExec`, `ColoredKnapsack.lpRoundPostExecQ`: $O(n)$ step-counted
  post-LP rounding, Boyer–Moore violation detection, repair, step-counted `listToFinsetTimed`,
  and singleton comparison.
- `ColoredKnapsack.lpRoundExec`, `ColoredKnapsack.lpLowerBoundExec`: end-to-end computable $O(n)$
  implementation of Algorithm 3.1 combining `lpSolveTimed`, `lpRoundPostExecQ`, and
  `finsetSumStepTimed`.
- `ColoredKnapsack.lpRoundPostExec_profit_eq_lpRound`, `ColoredKnapsack.lpRoundPostExec_isFeasible`,
  `ColoredKnapsack.lpRoundPostExec_profit_ge_third_lpObj`,
  `ColoredKnapsack.lpRoundPostExec_profit_ge_third_opt`: feasibility and $1/3$-approximation
  guarantees matching Theorem 3.1.
- `ColoredKnapsack.lpRoundExec_isFeasible`, `ColoredKnapsack.lpRoundExec_profit_ge_third_opt`,
  `ColoredKnapsack.lpRoundExec_steps_le`, `ColoredKnapsack.lpRoundExec_costIsBigO`,
  `ColoredKnapsack.pMax_le_lpLowerBoundExec`, `ColoredKnapsack.lpLowerBoundExec_le_opt`,
  `ColoredKnapsack.opt_le_three_mul_lpLowerBoundExec`: end-to-end Theorem 3.1 and Eq. (3.6)
  guarantees for `lpRoundExec` and `lpLowerBoundExec`.
- `ColoredKnapsack.lpRoundPostExec_steps_le`, `ColoredKnapsack.lpRoundPostExec_costIsBigO`:
  explicit $16n + 4$ step bound and `Cslib.CostIsBigO` bound over actual execution steps.
-/

public section

namespace Papers.arxiv_2609_17713

open Finset

namespace ColoredKnapsack

variable {n m : ℕ} (I : ColoredKnapsack n m)

/-- Scan step `j` of `lpRoundPostExec`: collects `S₀ = {i : x i = 1}`, accumulates `p(S₀)`,
and tracks a maximum-profit item `r` in 3 elementary steps. -/
@[expose] noncomputable def lpRoundScanStep (x : Fin n → ℝ) (j : ℕ)
    (st : List (Fin n) × ℤ × Option (Fin n)) :
    Timed (List (Fin n) × ℤ × Option (Fin n)) := by
  classical
  exact
    if hj : j < n then
      let i : Fin n := ⟨j, hj⟩
      let s1 := if x i = 1 then i :: st.1 else st.1
      let sum1 := if x i = 1 then st.2.1 + I.profit i else st.2.1
      let r1 := match st.2.2 with
        | none => some i
        | some r => if I.profit r < I.profit i then some i else some r
      ⟨(s1, sum1, r1), 3⟩
    else
      ⟨st, 3⟩

/-- Repair scan step of `lpRoundPostExec`: tracks a minimum-profit item of color `cNat`
within `S₀` in 2 elementary steps. -/
@[expose] def lpRoundMinColorStep (cNat : ℕ) (i : Fin n) (best : Option (Fin n)) :
    Timed (Option (Fin n)) :=
  if (I.color i).val = cNat then
    match best with
    | none => ⟨some i, 2⟩
    | some b => if I.profit i < I.profit b then ⟨some i, 2⟩ else ⟨some b, 2⟩
  else
    ⟨best, 2⟩

/-- Item-removal step of `lpRoundPostExec`: filters out item `j` from `S₀` in 1 elementary
step. -/
@[expose] def lpRoundEraseStep (j i : Fin n) (acc : List (Fin n)) : Timed (List (Fin n)) :=
  if i = j then ⟨acc, 1⟩ else ⟨i :: acc, 1⟩

/-- Comparison step of `lpRoundPostExec`: returns `{r}` if `rOpt = some r` improves on
`candProf`, otherwise returns `cand`, charging 2 elementary steps. -/
@[expose] def lpRoundChooseBest {n : ℕ} (I : ColoredKnapsack n m)
    (cand : Finset (Fin n)) (candProf : ℤ) (rOpt : Option (Fin n)) : Timed (Finset (Fin n)) :=
  match rOpt with
  | none => Timed.pure cand |>.tick 2
  | some r =>
      if candProf < I.profit r then Timed.pure {r} |>.tick 2
      else Timed.pure cand |>.tick 2

theorem lpRoundChooseBest_steps {n : ℕ} (I : ColoredKnapsack n m)
    (cand : Finset (Fin n)) (candProf : ℤ) (rOpt : Option (Fin n)) :
    (lpRoundChooseBest I cand candProf rOpt).steps = 2 := by
  unfold lpRoundChooseBest
  cases rOpt with
  | none => rfl
  | some r =>
      dsimp only
      by_cases hlt : candProf < I.profit r <;> simp [hlt]

/-- Executable, step-counted post-LP rounding and repair pass of Algorithm 3.1:
scans the `n` items to form `S₀` and find `r ∈ arg max p_i`, runs the $O(n)$ Boyer–Moore
color-feasibility detector `boyerMooreThresholdTimed` (independent of `m`), repairs `S₀` by
removing a minimum-profit item of the violating dominant color if one exists, and returns the
better of `S_rep` and `{r}`. -/
@[expose] noncomputable def lpRoundPostExec (x : Fin n → ℝ) : Timed (Finset (Fin n)) :=
  (stepRange 0 n 1 (I.lpRoundScanStep x) ([], 0, none)).bind fun scanRes ↦
    let s0List := scanRes.1
    let s0Prof := scanRes.2.1
    let rOpt := scanRes.2.2
    (boyerMooreThresholdTimed s0List (fun i ↦ (I.color i).val)).bind fun violOpt ↦
      match violOpt with
      | none =>
          (listToFinsetTimed s0List).bind fun s0Fin ↦
            lpRoundChooseBest I s0Fin s0Prof rOpt
      | some cNat =>
          (stepFoldl s0List 1 (I.lpRoundMinColorStep cNat) none).bind fun jOpt ↦
            match jOpt with
            | none => (listToFinsetTimed s0List).tick 2
            | some j =>
                (stepFoldl s0List 1 (lpRoundEraseStep j) []).bind fun repList ↦
                  (listToFinsetTimed repList).bind fun repFin ↦
                    lpRoundChooseBest I repFin (s0Prof - I.profit j) rOpt

/-- Computable `ℚ` scan step `j` of `lpRoundPostExecQ`: collects `S₀ = {i : x i = 1}`,
accumulates `p(S₀)`, and tracks a maximum-profit item `r` in 3 elementary steps. -/
@[expose] def lpRoundScanStepQ (x : SizedArray ℚ n) (j : ℕ)
    (st : List (Fin n) × ℤ × Option (Fin n)) :
    Timed (List (Fin n) × ℤ × Option (Fin n)) :=
  if hj : j < n then
    let i : Fin n := ⟨j, hj⟩
    let s1 := if x.get j hj = 1 then i :: st.1 else st.1
    let sum1 := if x.get j hj = 1 then st.2.1 + I.profit i else st.2.1
    let r1 := match st.2.2 with
      | none => some i
      | some r => if I.profit r < I.profit i then some i else some r
    ⟨(s1, sum1, r1), 3⟩
  else
    ⟨st, 3⟩

/-- Computable `ℚ` post-LP rounding and repair pass of Algorithm 3.1 operating directly on a
`SizedArray ℚ n` output of `lpSolveTimed`. -/
@[expose] def lpRoundPostExecQ (x : SizedArray ℚ n) : Timed (Finset (Fin n)) :=
  (stepRange 0 n 1 (I.lpRoundScanStepQ x) ([], 0, none)).bind fun scanRes ↦
    let s0List := scanRes.1
    let s0Prof := scanRes.2.1
    let rOpt := scanRes.2.2
    (boyerMooreThresholdTimed s0List (fun i ↦ (I.color i).val)).bind fun violOpt ↦
      match violOpt with
      | none =>
          (listToFinsetTimed s0List).bind fun s0Fin ↦
            lpRoundChooseBest I s0Fin s0Prof rOpt
      | some cNat =>
          (stepFoldl s0List 1 (I.lpRoundMinColorStep cNat) none).bind fun jOpt ↦
            match jOpt with
            | none => (listToFinsetTimed s0List).tick 2
            | some j =>
                (stepFoldl s0List 1 (lpRoundEraseStep j) []).bind fun repList ↦
                  (listToFinsetTimed repList).bind fun repFin ↦
                    lpRoundChooseBest I repFin (s0Prof - I.profit j) rOpt

private lemma lpRoundScanStep_spec (x : Fin n → ℝ) :
    let res := (stepRange 0 n 1 (I.lpRoundScanStep x) ([], 0, none)).val
    res.1.Nodup ∧
      (∀ i : Fin n, i ∈ res.1 ↔ x i = 1) ∧
      res.2.1 = I.totalProfit res.1.toFinset ∧
      (res.2.2 = none ↔ n = 0) ∧
      (∀ r : Fin n, res.2.2 = some r → ∀ i : Fin n, I.profit i ≤ I.profit r) := by
  classical
  let P : ℕ → List (Fin n) × ℤ × Option (Fin n) → Prop := fun j st ↦
    st.1.Nodup ∧
    (∀ i : Fin n, i ∈ st.1 ↔ i.val < j ∧ x i = 1) ∧
    st.2.1 = I.totalProfit st.1.toFinset ∧
    (st.2.2 = none ↔ j = 0) ∧
    (∀ r : Fin n, st.2.2 = some r →
      r.val < j ∧ ∀ i : Fin n, i.val < j → I.profit i ≤ I.profit r)
  have h0 : P 0 ([], 0, none) := by
    refine ⟨List.nodup_nil, ?_, ?_, ?_, ?_⟩
    · intro i; simp
    · simp [totalProfit_def]
    · simp
    · intro r hr; simp at hr
  have hspec := (stepRange_const_spec P 1 3 (I.lpRoundScanStep x) n 0 ([], 0, none) h0
    fun j st _ hj hPj ↦ by
      have hj_n : j < n := by omega
      rcases hPj with ⟨hnodup, hmem, hsum, hnone, hrmax⟩
      refine ⟨?_, ?_⟩
      · simp only [lpRoundScanStep, hj_n, ↓reduceDIte]
        set idx : Fin n := ⟨j, hj_n⟩
        have hidx_not : idx ∉ st.1 := by
          intro hIn; exact absurd ((hmem idx).mp hIn).1 (Nat.lt_irrefl j)
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · by_cases hx : x idx = 1 <;> simp [hx, hnodup, hidx_not]
        · intro i
          by_cases hx : x idx = 1
          · simp only [hx, ↓reduceIte, List.mem_cons]
            constructor
            · rintro (rfl | hi)
              · exact ⟨Nat.lt_succ_self j, hx⟩
              · have hi' := (hmem i).mp hi
                exact ⟨Nat.lt_succ_of_lt hi'.1, hi'.2⟩
            · rintro ⟨hlt, hxi⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
              · exact Or.inr ((hmem i).mpr ⟨hlt', hxi⟩)
              · left; ext; exact heq
          · simp only [hx, ↓reduceIte]
            constructor
            · intro hi
              have hi' := (hmem i).mp hi
              exact ⟨Nat.lt_succ_of_lt hi'.1, hi'.2⟩
            · rintro ⟨hlt, hxi⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | heq
              · exact (hmem i).mpr ⟨hlt', hxi⟩
              · have hieq : i = idx := Fin.ext heq
                exact False.elim (hx (hieq ▸ hxi))
        · by_cases hx : x idx = 1
          · simp only [hx, ↓reduceIte, List.toFinset_cons]
            rw [I.totalProfit_insert (by simpa using hidx_not), hsum, add_comm]
          · simp only [hx, ↓reduceIte]
            exact hsum
        · constructor
          · intro hr
            cases hr0 : st.2.2 with
            | none => simp [hr0] at hr
            | some r =>
              simp only [hr0] at hr
              split_ifs at hr
          · intro hsucc; omega
        · intro r hr
          cases hr0 : st.2.2 with
          | none =>
            have hj0 : j = 0 := hnone.mp hr0
            simp only [hr0] at hr
            have hr_eq : idx = r := Option.some.inj hr
            subst hr_eq
            refine ⟨Nat.lt_succ_self j, fun i hi ↦ ?_⟩
            have hij : i = idx := Fin.ext (by simp [idx]; omega)
            subst hij; exact le_rfl
          | some r0 =>
            have hr0_spec := hrmax r0 hr0
            simp only [hr0] at hr
            split_ifs at hr with hlt_p
            · have hr_eq : idx = r := Option.some.inj hr
              subst hr_eq
              refine ⟨Nat.lt_succ_self j, fun i hi ↦ ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | heq
              · exact le_trans (hr0_spec.2 i hi') (le_of_lt hlt_p)
              · have hieq : i = idx := Fin.ext heq
                subst hieq; exact le_rfl
            · have hr_eq : r0 = r := Option.some.inj hr
              subst hr_eq
              refine ⟨Nat.lt_succ_of_lt hr0_spec.1, fun i hi ↦ ?_⟩
              rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi' | heq
              · exact hr0_spec.2 i hi'
              · have hieq : i = idx := Fin.ext heq
                subst hieq; exact not_lt.mp hlt_p
      · unfold lpRoundScanStep; dsimp only; split_ifs <;> rfl).1
  simp only [Nat.zero_add] at hspec
  refine ⟨hspec.1, ?_, hspec.2.2.1, hspec.2.2.2.1, ?_⟩
  · intro i; simpa [i.isLt] using hspec.2.1 i
  · intro r hr i; exact (hspec.2.2.2.2 r hr).2 i i.isLt

private lemma lpRoundMinColorStep_spec (cNat : ℕ) (L : List (Fin n)) :
    let res := (stepFoldl L 1 (I.lpRoundMinColorStep cNat) none).val
    (res = none ↔ ∀ i ∈ L, (I.color i).val ≠ cNat) ∧
      (∀ j : Fin n, res = some j →
        j ∈ L ∧ (I.color j).val = cNat ∧
          ∀ i ∈ L, (I.color i).val = cNat → I.profit j ≤ I.profit i) := by
  let P : List (Fin n) → Option (Fin n) → Prop := fun pref best ↦
    (best = none ↔ ∀ i ∈ pref, (I.color i).val ≠ cNat) ∧
    (∀ j : Fin n, best = some j →
      j ∈ pref ∧ (I.color j).val = cNat ∧
        ∀ i ∈ pref, (I.color i).val = cNat → I.profit j ≤ I.profit i)
  have h0 : P [] none :=
    ⟨⟨fun _ i h ↦ (by cases h), fun _ ↦ rfl⟩, fun _ h ↦ by simp at h⟩
  exact (stepFoldl_prefix_spec P 1 (I.lpRoundMinColorStep cNat) 2 L none h0
    fun pref x s _ ⟨hnone, hsome⟩ ↦ by
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · unfold lpRoundMinColorStep
        by_cases hxc : (I.color x).val = cNat
        · simp only [hxc, ↓reduceIte]
          cases hs : s with
          | none =>
            exact ⟨fun h ↦ by simp at h, fun hall ↦ False.elim (hall x (by simp) hxc)⟩
          | some b =>
            dsimp only
            split_ifs
            · exact ⟨fun h ↦ by simp at h, fun hall ↦ False.elim (hall x (by simp) hxc)⟩
            · exact ⟨fun h ↦ by simp at h, fun hall ↦ False.elim (hall x (by simp) hxc)⟩
        · simp only [hxc, ↓reduceIte]
          constructor
          · intro hs i hi
            rcases List.mem_append.mp hi with hi' | hi'
            · exact hnone.mp hs i hi'
            · simp only [List.mem_singleton] at hi'; subst hi'; exact hxc
          · intro hall
            exact hnone.mpr fun i hi ↦ hall i (List.mem_append_left _ hi)
      · intro j hj
        unfold lpRoundMinColorStep at hj
        by_cases hxc : (I.color x).val = cNat
        · simp only [hxc, ↓reduceIte] at hj
          cases hs : s with
          | none =>
            simp only [hs] at hj
            have hj_eq : x = j := Option.some.inj hj
            subst hj_eq
            refine ⟨by simp, hxc, fun i hi hic ↦ ?_⟩
            rcases List.mem_append.mp hi with hi' | hi'
            · exact False.elim (hnone.mp hs i hi' hic)
            · simp only [List.mem_singleton] at hi'; subst hi'; exact le_rfl
          | some b =>
            have hb := hsome b hs
            simp only [hs] at hj
            split_ifs at hj with hlt
            · have hj_eq : x = j := Option.some.inj hj
              subst hj_eq
              refine ⟨by simp, hxc, fun i hi hic ↦ ?_⟩
              rcases List.mem_append.mp hi with hi' | hi'
              · exact le_trans (le_of_lt hlt) (hb.2.2 i hi' hic)
              · simp only [List.mem_singleton] at hi'; subst hi'; exact le_rfl
            · have hj_eq : b = j := Option.some.inj hj
              subst hj_eq
              refine ⟨List.mem_append_left _ hb.1, hb.2.1, fun i hi hic ↦ ?_⟩
              rcases List.mem_append.mp hi with hi' | hi'
              · exact hb.2.2 i hi' hic
              · simp only [List.mem_singleton] at hi'; subst hi'; exact not_lt.mp hlt
        · simp only [hxc, ↓reduceIte] at hj
          have hj' := hsome j hj
          refine ⟨List.mem_append_left _ hj'.1, hj'.2.1, fun i hi hic ↦ ?_⟩
          rcases List.mem_append.mp hi with hi' | hi'
          · exact hj'.2.2 i hi' hic
          · simp only [List.mem_singleton] at hi'; subst hi'; exact False.elim (hxc hic)
      · unfold lpRoundMinColorStep
        split_ifs
        · cases s with
          | none => rfl
          | some b => dsimp only; split_ifs <;> rfl
        · rfl).1

private lemma lpRoundEraseStep_spec (j : Fin n) (L : List (Fin n)) :
    (stepFoldl L 1 (lpRoundEraseStep j) []).val.toFinset = L.toFinset.erase j ∧
      (stepFoldl L 1 (lpRoundEraseStep j) []).val.length ≤ L.length := by
  let P : List (Fin n) → List (Fin n) → Prop := fun pref acc ↦
    (∀ i : Fin n, i ∈ acc ↔ i ∈ pref ∧ i ≠ j) ∧ acc.length ≤ pref.length
  have h0 : P [] [] := ⟨fun i ↦ by simp, le_rfl⟩
  have hres := (stepFoldl_prefix_spec P 1 (lpRoundEraseStep j) 1 L [] h0
    fun pref x acc _ hP ↦ by
      refine ⟨⟨fun i ↦ ?_, ?_⟩, by unfold lpRoundEraseStep; split_ifs <;> rfl⟩
      · unfold lpRoundEraseStep
        by_cases hxj : x = j
        · simp only [hxj, ↓reduceIte, List.mem_append, List.mem_singleton]
          constructor
          · intro hi; exact ⟨Or.inl ((hP.1 i).mp hi).1, ((hP.1 i).mp hi).2⟩
          · rintro ⟨hi | rfl, hij⟩
            · exact (hP.1 i).mpr ⟨hi, hij⟩
            · exact False.elim (hij rfl)
        · simp only [hxj, ↓reduceIte, List.mem_cons, List.mem_append, List.mem_nil_iff, or_false]
          constructor
          · rintro (rfl | hi)
            · exact ⟨Or.inr rfl, hxj⟩
            · exact ⟨Or.inl ((hP.1 i).mp hi).1, ((hP.1 i).mp hi).2⟩
          · rintro ⟨hi | rfl, hij⟩
            · exact Or.inr ((hP.1 i).mpr ⟨hi, hij⟩)
            · exact Or.inl rfl
      · unfold lpRoundEraseStep
        by_cases hxj : x = j
        · simp only [hxj, ↓reduceIte, List.length_append, List.length_singleton]
          exact le_trans hP.2 (Nat.le_succ _)
        · simp only [hxj, ↓reduceIte, List.length_cons, List.length_append]
          exact Nat.succ_le_succ hP.2).1
  refine ⟨?_, hres.2⟩
  ext i
  simp [Finset.mem_erase, List.mem_toFinset, hres.1 i, and_comm]

private lemma list_countP_color_eq_colorCount {L : List (Fin n)} (hnodup : L.Nodup) (c : Fin m) :
    L.countP (fun i ↦ (I.color i).val = c.val) = I.colorCount L.toFinset c := by
  rw [colorCount_def]
  have hfilter :
      (L.filter (fun i ↦ decide ((I.color i).val = c.val))).toFinset =
        L.toFinset ∩ I.colorClass c := by
    ext i
    simp [Finset.mem_inter, List.mem_toFinset, mem_colorClass_iff, Fin.ext_iff]
  rw [List.countP_eq_length_filter, ← hfilter]
  exact (List.toFinset_card_of_nodup (hnodup.filter _)).symm

private lemma isDominantColor_of_strict_majority {S : Finset (Fin n)} {c : Fin m}
    (hmaj : S.card + 1 < 2 * I.colorCount S c) :
    I.IsDominantColor S c := by
  rw [isDominantColor_iff]
  have hle : I.colorCount S c ≤ I.maxColorCount S := I.colorCount_le_maxColorCount S c
  have hle_S : I.colorCount S c ≤ S.card := by
    rw [colorCount_def]; exact Finset.card_le_card Finset.inter_subset_left
  have hlt : I.maxColorCount S ≤ I.colorCount S c := by
    by_contra hgt
    push Not at hgt
    obtain ⟨c', hc'⟩ := I.exists_colorCount_eq_maxColorCount_of_nonempty
      (show S.Nonempty from Finset.card_pos.mp (by omega))
    have hne : c' ≠ c := by rintro rfl; omega
    have hdisj : Disjoint (S ∩ I.colorClass c) (S ∩ I.colorClass c') := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      simp only [Finset.mem_inter, mem_colorClass_iff] at hi1 hi2
      exact hne (hi2.2.symm.trans hi1.2)
    have hunion : (S ∩ I.colorClass c) ∪ (S ∩ I.colorClass c') ⊆ S :=
      Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left
    have hcard := Finset.card_le_card hunion
    rw [Finset.card_union_of_disjoint hdisj, ← colorCount_def, ← colorCount_def, hc'] at hcard
    omega
  exact le_antisymm hle hlt

private lemma isDominantColor_unique_of_not_isColorFeasible {S : Finset (Fin n)}
    (hncf : ¬ I.IsColorFeasible S) {c₁ c₂ : Fin m}
    (h1 : I.IsDominantColor S c₁) (h2 : I.IsDominantColor S c₂) : c₁ = c₂ := by
  by_contra hne
  rw [isColorFeasible_iff] at hncf
  rw [isDominantColor_iff] at h1 h2
  have hdisj : Disjoint (S ∩ I.colorClass c₁) (S ∩ I.colorClass c₂) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    simp only [Finset.mem_inter, mem_colorClass_iff] at hi1 hi2
    exact hne (hi1.2.symm.trans hi2.2)
  have hcard := Finset.card_le_card (Finset.union_subset
    (Finset.inter_subset_left (s₁ := S) (s₂ := I.colorClass c₁))
    (Finset.inter_subset_left (s₁ := S) (s₂ := I.colorClass c₂)))
  rw [Finset.card_union_of_disjoint hdisj, ← colorCount_def, ← colorCount_def, h1, h2] at hcard
  omega

private lemma lpRoundPostExec_rep_spec (x : Fin n → ℝ) :
    let S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = 1
    let scanRes := (stepRange 0 n 1 (I.lpRoundScanStep x) ([], 0, none)).val
    let violOpt := (boyerMooreThresholdTimed scanRes.1 (fun i ↦ (I.color i).val)).val
    (violOpt = none →
      I.IsColorFeasible S₀ ∧
        I.lpRoundRep x = S₀) ∧
    (∀ cNat : ℕ, violOpt = some cNat →
      ∃ c : Fin m, ∃ j : Fin n,
        c.val = cNat ∧
        ¬ I.IsColorFeasible S₀ ∧
        I.IsDominantColor S₀ c ∧
        (stepFoldl scanRes.1 1 (I.lpRoundMinColorStep cNat) none).val = some j ∧
        j ∈ S₀ ∩ I.colorClass c ∧
        (∀ j' ∈ S₀ ∩ I.colorClass c, I.profit j ≤ I.profit j') ∧
        I.totalProfit (S₀.erase j) = I.totalProfit (I.lpRoundRep x)) := by
  classical
  have hscan := lpRoundScanStep_spec I x
  set S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = 1
  set scanRes := (stepRange 0 n 1 (I.lpRoundScanStep x) ([], 0, none)).val
  have hS₀_eq : scanRes.1.toFinset = S₀ := by
    ext i; simp [List.mem_toFinset, hscan.2.1 i, S₀]
  have hlen_eq : scanRes.1.length = S₀.card := by
    rw [← hS₀_eq]; exact (List.toFinset_card_of_nodup hscan.1).symm
  constructor
  · intro hnone
    have hcf : I.IsColorFeasible S₀ := by
      rw [isColorFeasible_iff, two_mul_maxColorCount_le_iff]
      intro c
      have hnot := (boyerMooreThresholdTimed_eq_some_iff scanRes.1
        (fun i ↦ (I.color i).val) c.val).not.mp (by rw [hnone]; simp)
      rw [hlen_eq, list_countP_color_eq_colorCount I hscan.1 c, hS₀_eq] at hnot
      omega
    exact ⟨hcf, lpRoundRep_eq_of_isColorFeasible I hcf⟩
  · intro cNat hsome
    have hmajNat := (boyerMooreThresholdTimed_eq_some_iff scanRes.1
      (fun i ↦ (I.color i).val) cNat).mp hsome
    have hpos_cnt : 0 < scanRes.1.countP (fun i ↦ (I.color i).val = cNat) := by omega
    rw [List.countP_pos_iff] at hpos_cnt
    obtain ⟨i0, hi0_mem, hi0_col⟩ := hpos_cnt
    have hi0_col' : (I.color i0).val = cNat := by simpa using hi0_col
    set c : Fin m := I.color i0
    have hmin_spec := lpRoundMinColorStep_spec I cNat scanRes.1
    have hnot_none :
        (stepFoldl scanRes.1 1 (I.lpRoundMinColorStep cNat) none).val ≠ none := by
      intro hnone
      exact hmin_spec.1.mp hnone i0 hi0_mem hi0_col'
    cases hbest : (stepFoldl scanRes.1 1 (I.lpRoundMinColorStep cNat) none).val with
    | none => exact False.elim (hnot_none hbest)
    | some j =>
      have hj_spec := hmin_spec.2 j hbest
      have hjS₀ : j ∈ S₀ := by rw [← hS₀_eq, List.mem_toFinset]; exact hj_spec.1
      have hjc : I.color j = c := Fin.ext (hj_spec.2.1.trans hi0_col'.symm)
      have hmaj : S₀.card + 1 < 2 * I.colorCount S₀ c := by
        rw [← hlen_eq, ← hS₀_eq, ← list_countP_color_eq_colorCount I hscan.1 c]
        simpa [c, hi0_col'] using hmajNat
      have hncf : ¬ I.IsColorFeasible S₀ := by
        rw [isColorFeasible_iff]
        have hle := I.colorCount_le_maxColorCount S₀ c
        omega
      have hc_dom : I.IsDominantColor S₀ c := isDominantColor_of_strict_majority I hmaj
      obtain ⟨c1, j1, hc1_dom, hj1_mem, hj1_min, hrep_eq⟩ :=
        exists_erase_of_not_isColorFeasible I hncf
      have hc1_eq : c1 = c :=
        isDominantColor_unique_of_not_isColorFeasible I hncf hc1_dom hc_dom
      subst hc1_eq
      have hj_mem : j ∈ S₀ ∩ I.colorClass c :=
        Finset.mem_inter.mpr ⟨hjS₀, I.mem_colorClass_iff.mpr hjc⟩
      have hmin_all : ∀ j' ∈ S₀ ∩ I.colorClass c, I.profit j ≤ I.profit j' := by
        intro j' hj'
        have hj'S₀ : j' ∈ scanRes.1 := by
          rw [← List.mem_toFinset, hS₀_eq]; exact (Finset.mem_inter.mp hj').1
        have hj'c : (I.color j').val = cNat := by
          rw [← hi0_col']
          exact congrArg Fin.val (I.mem_colorClass_iff.mp (Finset.mem_inter.mp hj').2)
        exact hj_spec.2.2 j' hj'S₀ hj'c
      have hp_eq : I.profit j = I.profit j1 :=
        le_antisymm (hmin_all j1 hj1_mem) (hj1_min j hj_mem)
      have hprof_eq : I.totalProfit (S₀.erase j) = I.totalProfit (I.lpRoundRep x) := by
        rw [hrep_eq, I.totalProfit_erase hjS₀,
          I.totalProfit_erase (Finset.mem_inter.mp hj1_mem).1, hp_eq]
      exact ⟨c, j, hi0_col', hncf, hc_dom, rfl, hj_mem, hmin_all, hprof_eq⟩

private lemma lpRoundPostExec_val_none (x : Fin n → ℝ)
    (hviol : (boyerMooreThresholdTimed
      (stepRange 0 n 1 (I.lpRoundScanStep x) ([], 0, none)).val.1
      (fun i ↦ (I.color i).val)).val = none) :
    let scanRes := (stepRange 0 n 1 (I.lpRoundScanStep x) ([], 0, none)).val
    (I.lpRoundPostExec x).val =
      (lpRoundChooseBest I scanRes.1.toFinset scanRes.2.1 scanRes.2.2).val := by
  unfold lpRoundPostExec
  simp only [Timed.bind_val, hviol, listToFinsetTimed_val]

private lemma lpRoundPostExec_val_some (x : Fin n → ℝ) (cNat : ℕ)
    (hviol : (boyerMooreThresholdTimed
      (stepRange 0 n 1 (I.lpRoundScanStep x) ([], 0, none)).val.1
      (fun i ↦ (I.color i).val)).val = some cNat)
    {j : Fin n}
    (hbest : (stepFoldl
      (stepRange 0 n 1 (I.lpRoundScanStep x) ([], 0, none)).val.1 1
      (I.lpRoundMinColorStep cNat) none).val = some j) :
    let scanRes := (stepRange 0 n 1 (I.lpRoundScanStep x) ([], 0, none)).val
    let repList := (stepFoldl scanRes.1 1 (lpRoundEraseStep j) []).val
    (I.lpRoundPostExec x).val =
      (lpRoundChooseBest I repList.toFinset (scanRes.2.1 - I.profit j) scanRes.2.2).val := by
  unfold lpRoundPostExec
  simp only [Timed.bind_val, hviol, hbest, listToFinsetTimed_val]

/-- The executable post-LP rounding pass `lpRoundPostExec` achieves the exact same profit as
`lpRound` on every LP vector `x`. -/
theorem lpRoundPostExec_profit_eq_lpRound (x : Fin n → ℝ) :
    I.totalProfit (I.lpRoundPostExec x).val = I.totalProfit (I.lpRound x) := by
  classical
  have hscan := lpRoundScanStep_spec I x
  have hrep := lpRoundPostExec_rep_spec I x
  set S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = 1
  set scanRes := (stepRange 0 n 1 (I.lpRoundScanStep x) ([], 0, none)).val
  have hS₀_eq : scanRes.1.toFinset = S₀ := by
    ext i; simp [List.mem_toFinset, hscan.2.1 i, S₀]
  have chooseBest_eq (cand : Finset (Fin n)) (candProf : ℤ)
      (hcp : candProf = I.totalProfit cand)
      (hrep_prof : I.totalProfit cand = I.totalProfit (I.lpRoundRep x)) :
      I.totalProfit (lpRoundChooseBest I cand candProf scanRes.2.2).val =
        I.totalProfit (I.lpRound x) := by
    unfold lpRoundChooseBest
    cases hr : scanRes.2.2 with
    | none =>
      have hn0 : n = 0 := hscan.2.2.2.1.mp hr
      simp [hrep_prof, I.lpRound_eq_lpRoundRep_of_zero hn0]
    | some r =>
      have hn_pos : 0 < n := by
        by_contra h0
        have hn0 : n = 0 := by omega
        exact absurd (hscan.2.2.2.1.mpr hn0) (by rw [hr]; simp)
      let hnz : NeZero n := ⟨Nat.ne_of_gt hn_pos⟩
      have hr_max : ∀ i : Fin n, I.profit i ≤ I.profit r := hscan.2.2.2.2 r hr
      obtain ⟨i₀, hi₀⟩ := @ColoredKnapsack.exists_profit_eq_pMax n m I hnz
      have hr_eq_pMax : I.profit r = @ColoredKnapsack.pMax n m I hnz :=
        le_antisymm (@ColoredKnapsack.profit_le_pMax n m I hnz r) (hi₀ ▸ hr_max i₀)
      have hge_rep := I.lpRound_profit_ge_lpRoundRep x
      have hge_r : I.profit r ≤ I.totalProfit (I.lpRound x) := by
        rw [hr_eq_pMax]; exact @ColoredKnapsack.pMax_le_lpRound_profit n m I hnz x
      have hle_max :
          I.totalProfit (I.lpRound x) ≤ max (I.totalProfit (I.lpRoundRep x)) (I.profit r) := by
        rcases I.lpRound_eq_lpRoundRep_or_singleton x with heq | ⟨r₀, heq⟩
        · rw [heq]; exact le_max_left _ _
        · rw [heq, totalProfit_singleton]; exact le_trans (hr_max r₀) (le_max_right _ _)
      have hlp_eq :
          I.totalProfit (I.lpRound x) = max (I.totalProfit (I.lpRoundRep x)) (I.profit r) :=
        le_antisymm hle_max (max_le hge_rep hge_r)
      dsimp only
      rw [hlp_eq, hcp, hrep_prof]
      split_ifs with hlt
      · simp only [Timed.tick_val, Timed.pure_val, totalProfit_singleton]
        exact (max_eq_right (le_of_lt hlt)).symm
      · simp only [Timed.tick_val, Timed.pure_val]
        rw [hrep_prof]
        exact (max_eq_left (not_lt.mp hlt)).symm
  cases hviol : (boyerMooreThresholdTimed scanRes.1 (fun i ↦ (I.color i).val)).val with
  | none =>
    have hnone := hrep.1 hviol
    rw [I.lpRoundPostExec_val_none x hviol]
    exact chooseBest_eq scanRes.1.toFinset scanRes.2.1 hscan.2.2.1
      (by rw [hS₀_eq, hnone.2])
  | some cNat =>
    obtain ⟨c, j, _, _, _, hbest, hj_mem, _, hprof_eq⟩ := hrep.2 cNat hviol
    rw [I.lpRoundPostExec_val_some x cNat hviol hbest]
    have hjS₀ : j ∈ S₀ := (Finset.mem_inter.mp hj_mem).1
    have herase :
        (stepFoldl scanRes.1 1 (lpRoundEraseStep j) []).val.toFinset = S₀.erase j := by
      rw [(lpRoundEraseStep_spec j scanRes.1).1, hS₀_eq]
    have hrepProf : scanRes.2.1 - I.profit j = I.totalProfit (S₀.erase j) := by
      rw [hscan.2.2.1, hS₀_eq, I.totalProfit_erase hjS₀]
    exact chooseBest_eq _ (scanRes.2.1 - I.profit j) (by rw [herase, hrepProf])
      (by rw [herase, hprof_eq])

/-- Theorem 3.1 (executable feasibility): when $w_i \le b$ for all $i \in \mathcal{I}$ and $x$
is a basic LP-feasible solution, `lpRoundPostExec` returns a feasible $\mathrm{ColKP}$ solution. -/
theorem lpRoundPostExec_isFeasible (hw : ∀ i : Fin n, I.weight i ≤ I.capacity)
    {x : Fin n → ℝ} (hx : I.IsBasicLPFeasible x) :
    I.IsFeasible (I.lpRoundPostExec x).val := by
  classical
  have hscan := lpRoundScanStep_spec I x
  have hrep := lpRoundPostExec_rep_spec I x
  set S₀ : Finset (Fin n) := Finset.univ.filter fun i ↦ x i = 1
  set scanRes := (stepRange 0 n 1 (I.lpRoundScanStep x) ([], 0, none)).val
  have hS₀_eq : scanRes.1.toFinset = S₀ := by
    ext i; simp [List.mem_toFinset, hscan.2.1 i, S₀]
  have hw_lp : I.totalWeight S₀ ≤ I.capacity := by
    have hw_real : (I.totalWeight S₀ : ℝ) ≤ (I.capacity : ℝ) := by
      calc (I.totalWeight S₀ : ℝ)
          = ∑ i ∈ S₀, (I.weight i : ℝ) * x i := by
            rw [totalWeight_def, Int.cast_sum]
            exact Finset.sum_congr rfl fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2, mul_one]
        _ ≤ ∑ i : Fin n, (I.weight i : ℝ) * x i :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S₀) fun i _ _ ↦
              mul_nonneg (by exact_mod_cast le_of_lt (I.weight_pos i)) (hx.1.1 i).1
        _ = I.lpWeight x := (I.lpWeight_def x).symm
        _ ≤ (I.capacity : ℝ) := hx.1.2.1
    exact Int.cast_le.mp hw_real
  have chooseBest_feas (cand : Finset (Fin n)) (candProf : ℤ)
      (hfeas : I.IsFeasible cand) :
      I.IsFeasible (lpRoundChooseBest I cand candProf scanRes.2.2).val := by
    unfold lpRoundChooseBest
    cases scanRes.2.2 with
    | none => exact hfeas
    | some r =>
      dsimp only
      split_ifs
      · exact I.isFeasible_singleton (hw r)
      · exact hfeas
  cases hviol : (boyerMooreThresholdTimed scanRes.1 (fun i ↦ (I.color i).val)).val with
  | none =>
    have hnone := hrep.1 hviol
    rw [I.lpRoundPostExec_val_none x hviol]
    exact chooseBest_feas scanRes.1.toFinset scanRes.2.1
      (by rw [hS₀_eq]; exact ⟨hw_lp, hnone.1⟩)
  | some cNat =>
    obtain ⟨c, j, _, hncf, hc_dom, hbest, hj_mem, _, _⟩ := hrep.2 cNat hviol
    rw [I.lpRoundPostExec_val_some x cNat hviol hbest]
    have hjS₀ : j ∈ S₀ := (Finset.mem_inter.mp hj_mem).1
    have hjc : I.color j = c := I.mem_colorClass_iff.mp (Finset.mem_inter.mp hj_mem).2
    have hcf_erase : I.IsColorFeasible (S₀.erase j) := by
      have htight_c : I.colorCount S₀ c = (S₀ \ I.colorClass c).card + 2 :=
        roundSet_tight_of_not_isColorFeasible I hx hncf hc_dom
      have hsplit := I.card_sdiff_colorClass S₀ c
      have hcard_rep : (S₀.erase j).card + 1 = S₀.card := Finset.card_erase_add_one hjS₀
      have hdrop_c : I.colorCount (S₀.erase j) c + 1 = I.colorCount S₀ c := by
        simpa [hjc] using I.colorCount_erase_of_eq hjS₀
      rw [isColorFeasible_iff, two_mul_maxColorCount_le_iff]; intro h
      by_cases hhc : h = c
      · subst h; omega
      · have hkeep : I.colorCount (S₀.erase j) h = I.colorCount S₀ h :=
          I.colorCount_erase_of_ne (by rw [hjc]; exact Ne.symm hhc)
        have hsub : S₀ ∩ I.colorClass h ⊆ S₀ \ I.colorClass c := by
          intro i hi; simp only [Finset.mem_inter, Finset.mem_sdiff, mem_colorClass_iff] at hi ⊢
          exact ⟨hi.1, fun hic ↦ hhc (hi.2.symm.trans hic)⟩
        have hle_h : I.colorCount S₀ h ≤ (S₀ \ I.colorClass c).card := by
          rw [colorCount_def]; exact Finset.card_le_card hsub
        omega
    have hw_erase : I.totalWeight (S₀.erase j) ≤ I.capacity :=
      le_trans (I.totalWeight_mono (Finset.erase_subset j S₀)) hw_lp
    have herase :
        (stepFoldl scanRes.1 1 (lpRoundEraseStep j) []).val.toFinset = S₀.erase j := by
      rw [(lpRoundEraseStep_spec j scanRes.1).1, hS₀_eq]
    exact chooseBest_feas _ (scanRes.2.1 - I.profit j)
      (by rw [herase]; exact ⟨hw_erase, hcf_erase⟩)

/-- Theorem 3.1 (executable $1/3$-approximation relative to $z_{\mathrm{LP}}$). -/
theorem lpRoundPostExec_profit_ge_third_lpObj {x : Fin n → ℝ}
    (hopt : I.IsOptimalLPSolution x) (hbasic : I.IsBasicLPFeasible x) :
    (1 / 3 : ℝ) * I.lpObj x ≤ (I.totalProfit (I.lpRoundPostExec x).val : ℝ) := by
  rw [I.lpRoundPostExec_profit_eq_lpRound x]
  exact I.lpRound_profit_ge_third_lpObj hopt hbasic

/-- Theorem 3.1 (executable $1/3$-approximation relative to $\mathrm{OPT}$). -/
theorem lpRoundPostExec_profit_ge_third_opt {x : Fin n → ℝ}
    (hopt : I.IsOptimalLPSolution x) (hbasic : I.IsBasicLPFeasible x) :
    (1 / 3 : ℝ) * (I.opt : ℝ) ≤ (I.totalProfit (I.lpRoundPostExec x).val : ℝ) := by
  rw [I.lpRoundPostExec_profit_eq_lpRound x]
  exact I.lpRound_profit_ge_third_opt hopt hbasic

/-- Theorem 3.1 ($O(n)$ actual execution step bound): `lpRoundPostExec` executes at most
$16 n + 4$ steps across item scanning, Boyer–Moore color-violation detection, repair,
`listToFinsetTimed`, and comparison, independent of $m$. -/
theorem lpRoundPostExec_steps_le (x : Fin n → ℝ) :
    (I.lpRoundPostExec x).steps ≤ 16 * n + 4 := by
  classical
  have hscan := lpRoundScanStep_spec I x
  set scanRes := (stepRange 0 n 1 (I.lpRoundScanStep x) ([], 0, none)).val
  have hS₀_len : scanRes.1.length ≤ n := by
    have hsub : scanRes.1.toFinset ⊆ Finset.univ := Finset.subset_univ _
    have hcard : scanRes.1.toFinset.card ≤ n := by simpa using Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup hscan.1] at hcard
    exact hcard
  have hscan_steps :
      (stepRange 0 n 1 (I.lpRoundScanStep x) ([], 0, none)).steps ≤ n * (3 + 1) :=
    (stepRange_const_spec (fun _ _ ↦ True) 1 3 (I.lpRoundScanStep x) n 0 ([], 0, none) trivial
      fun _ _ _ _ _ ↦ ⟨trivial, by unfold lpRoundScanStep; dsimp only; split_ifs <;> rfl⟩).2
  have hbm_steps :
      (boyerMooreThresholdTimed scanRes.1 (fun i ↦ (I.color i).val)).steps ≤
        5 * scanRes.1.length + 1 :=
    boyerMooreThresholdTimed_steps_le _ _
  have hs0_fin_steps : (listToFinsetTimed scanRes.1).steps ≤ 2 * scanRes.1.length + 1 :=
    listToFinsetTimed_steps_le _
  unfold lpRoundPostExec
  simp only [Timed.bind_steps]
  change (stepRange 0 n 1 (I.lpRoundScanStep x) ([], 0, none)).steps +
      ((boyerMooreThresholdTimed scanRes.1 (fun i ↦ (I.color i).val)).steps +
        (match (boyerMooreThresholdTimed scanRes.1 (fun i ↦ (I.color i).val)).val with
          | none =>
              (listToFinsetTimed scanRes.1).bind fun s0Fin ↦
                lpRoundChooseBest I s0Fin scanRes.2.1 scanRes.2.2
          | some cNat =>
              (stepFoldl scanRes.1 1 (I.lpRoundMinColorStep cNat) none).bind fun jOpt ↦
                match jOpt with
                | none => (listToFinsetTimed scanRes.1).tick 2
                | some j =>
                    (stepFoldl scanRes.1 1 (lpRoundEraseStep j) []).bind fun repList ↦
                      (listToFinsetTimed repList).bind fun repFin ↦
                        lpRoundChooseBest I repFin (scanRes.2.1 - I.profit j)
                          scanRes.2.2).steps) ≤
    16 * n + 4
  cases hviol : (boyerMooreThresholdTimed scanRes.1 (fun i ↦ (I.color i).val)).val with
  | none =>
    simp only [Timed.bind_steps, lpRoundChooseBest_steps]
    omega
  | some cNat =>
    have hmin_steps :
        (stepFoldl scanRes.1 1 (I.lpRoundMinColorStep cNat) none).steps ≤
          scanRes.1.length * (2 + 1) :=
      (stepFoldl_prefix_spec (fun _ _ ↦ True) 1 (I.lpRoundMinColorStep cNat) 2 scanRes.1 none
        trivial fun _ _ s _ _ ↦ ⟨trivial, by
          unfold lpRoundMinColorStep
          split_ifs
          · cases s with
            | none => rfl
            | some b => dsimp only; split_ifs <;> rfl
          · rfl⟩).2
    simp only [Timed.bind_steps]
    cases hbest : (stepFoldl scanRes.1 1 (I.lpRoundMinColorStep cNat) none).val with
    | none =>
      simp only [Timed.tick_steps]
      omega
    | some j =>
      have herase_steps :
          (stepFoldl scanRes.1 1 (lpRoundEraseStep j) []).steps ≤
            scanRes.1.length * (1 + 1) :=
        (stepFoldl_prefix_spec (fun _ _ ↦ True) 1 (lpRoundEraseStep j) 1 scanRes.1 []
          trivial fun _ _ _ _ _ ↦ ⟨trivial, by unfold lpRoundEraseStep; split_ifs <;> rfl⟩).2
      have hrep_len := (lpRoundEraseStep_spec j scanRes.1).2
      have hrep_fin_steps :
          (listToFinsetTimed (stepFoldl scanRes.1 1 (lpRoundEraseStep j) []).val).steps ≤
            2 * (stepFoldl scanRes.1 1 (lpRoundEraseStep j) []).val.length + 1 :=
        listToFinsetTimed_steps_le _
      simp only [Timed.bind_steps, lpRoundChooseBest_steps]
      omega

/-- Theorem 3.1 ($O(n)$ actual execution time): the step count
`(inp.inst.lpRoundPostExec inp.x).steps` of the executable post-LP rounding and repair algorithm
is `Cslib.CostIsBigO` in `n` along `Filter.atTop`. -/
theorem lpRoundPostExec_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun inp : LPRoundInput ↦ inp.n)
      (fun inp ↦ (inp.inst.lpRoundPostExec inp.x).steps) :=
  Cslib.CostIsBigO.of_le_add_mul 4 16 fun inp ↦
    (inp.inst.lpRoundPostExec_steps_le inp.x).trans_eq (Nat.add_comm _ _)

/-- Witness check on `runningExample` (`n = 5`, `m = 2`) with optimal basic LP solution
`runningExampleLPStar`: `lpRoundPostExec` produces total profit `12` (`p({4})`) in at most
`16 * 5 + 4 = 84` steps. -/
theorem runningExample_lpRoundPostExec :
    runningExample.IsFeasible (runningExample.lpRoundPostExec runningExampleLPStar).val ∧
      runningExample.totalProfit (runningExample.lpRoundPostExec runningExampleLPStar).val = 12 ∧
      (runningExample.lpRoundPostExec runningExampleLPStar).steps ≤ 84 := by
  have hbasic := runningExampleLPStar_isOptimal_basic.2
  have hfeas := runningExample.lpRoundPostExec_isFeasible (by decide) hbasic
  have hprof := runningExample.lpRoundPostExec_profit_eq_lpRound runningExampleLPStar
  rw [runningExample_lpRound.2.2.1] at hprof
  have h12 : runningExample.totalProfit {4} = 12 := by decide
  rw [h12] at hprof
  have hsteps := runningExample.lpRoundPostExec_steps_le runningExampleLPStar
  exact ⟨hfeas, hprof, by omega⟩

private lemma lpRoundScanStepQ_eq (x : SizedArray ℚ n) (j : ℕ)
    (st : List (Fin n) × ℤ × Option (Fin n)) :
    I.lpRoundScanStepQ x j st = I.lpRoundScanStep (fun i ↦ (x.get i.val i.isLt : ℝ)) j st := by
  classical
  unfold lpRoundScanStepQ lpRoundScanStep
  dsimp only
  by_cases hj : j < n
  · simp only [hj, ↓reduceDIte]
    have hxR : ((x.get j hj : ℚ) : ℝ) = 1 ↔ x.get j hj = 1 := by exact_mod_cast Iff.rfl
    split_ifs with h1 h2 h2
    · rfl
    · exact False.elim (h2 (hxR.mpr h1))
    · exact False.elim (h1 (hxR.mp h2))
    · rfl
  · simp only [hj, ↓reduceDIte]

/-- Exact Timed equality between the computable `ℚ` pass `lpRoundPostExecQ` and `lpRoundPostExec`
evaluated at the real cast of `x`. -/
theorem lpRoundPostExecQ_eq_lpRoundPostExec (x : SizedArray ℚ n) :
    I.lpRoundPostExecQ x = I.lpRoundPostExec (fun i ↦ (x.get i.val i.isLt : ℝ)) := by
  have hstep :
      stepRange 0 n 1 (I.lpRoundScanStepQ x) ([], 0, none) =
        stepRange 0 n 1 (I.lpRoundScanStep (fun i ↦ (x.get i.val i.isLt : ℝ))) ([], 0, none) := by
    congr 1; funext j st; exact I.lpRoundScanStepQ_eq x j st
  unfold lpRoundPostExecQ lpRoundPostExec
  rw [hstep]

theorem lpRoundPostExecQ_isFeasible (hw : ∀ i : Fin n, I.weight i ≤ I.capacity)
    {x : SizedArray ℚ n} (hx : I.IsBasicLPFeasible (fun i ↦ (x.get i.val i.isLt : ℝ))) :
    I.IsFeasible (I.lpRoundPostExecQ x).val := by
  rw [I.lpRoundPostExecQ_eq_lpRoundPostExec x]
  exact I.lpRoundPostExec_isFeasible hw hx

theorem lpRoundPostExecQ_profit_eq_lpRound (x : SizedArray ℚ n) :
    I.totalProfit (I.lpRoundPostExecQ x).val =
      I.totalProfit (I.lpRound (fun i ↦ (x.get i.val i.isLt : ℝ))) := by
  rw [I.lpRoundPostExecQ_eq_lpRoundPostExec x]
  exact I.lpRoundPostExec_profit_eq_lpRound _

theorem lpRoundPostExecQ_profit_ge_third_lpObj {x : SizedArray ℚ n}
    (hopt : I.IsOptimalLPSolution (fun i ↦ (x.get i.val i.isLt : ℝ)))
    (hbasic : I.IsBasicLPFeasible (fun i ↦ (x.get i.val i.isLt : ℝ))) :
    (1 / 3 : ℝ) * I.lpObj (fun i ↦ (x.get i.val i.isLt : ℝ)) ≤
      (I.totalProfit (I.lpRoundPostExecQ x).val : ℝ) := by
  rw [I.lpRoundPostExecQ_eq_lpRoundPostExec x]
  exact I.lpRoundPostExec_profit_ge_third_lpObj hopt hbasic

theorem lpRoundPostExecQ_profit_ge_third_opt {x : SizedArray ℚ n}
    (hopt : I.IsOptimalLPSolution (fun i ↦ (x.get i.val i.isLt : ℝ)))
    (hbasic : I.IsBasicLPFeasible (fun i ↦ (x.get i.val i.isLt : ℝ))) :
    (1 / 3 : ℝ) * (I.opt : ℝ) ≤ (I.totalProfit (I.lpRoundPostExecQ x).val : ℝ) := by
  rw [I.lpRoundPostExecQ_eq_lpRoundPostExec x]
  exact I.lpRoundPostExec_profit_ge_third_opt hopt hbasic

theorem lpRoundPostExecQ_steps_le (x : SizedArray ℚ n) :
    (I.lpRoundPostExecQ x).steps ≤ 16 * n + 4 := by
  rw [I.lpRoundPostExecQ_eq_lpRoundPostExec x]
  exact I.lpRoundPostExec_steps_le _

/-! ### End-to-End Computable $O(n)$ Algorithm 3.1 (`lpRoundExec` & `lpLowerBoundExec`) -/

/-- End-to-end computable $O(n)$ implementation of Algorithm 3.1 ($\textsc{LP-Round}$): solves
$\mathrm{LP_{Col}}$ in $O(n)$ steps independent of `m` via `lpSolveTimed`, then runs the $O(n)$
post-LP rounding and repair pass `lpRoundPostExecQ`. -/
@[expose] def lpRoundExec : Timed (Finset (Fin n)) :=
  I.lpSolveTimed.bind fun x ↦ I.lpRoundPostExecQ x

/-- End-to-end computable $O(n)$ computation of the lower bound $\mathrm{LB} = p(\hat{S})$
(Eq. (3.6)): executes `lpRoundExec` and sums item profits in $2n$ steps via
`finsetSumStepTimed`. -/
@[expose] def lpLowerBoundExec : Timed ℤ :=
  I.lpRoundExec.bind fun S ↦ finsetSumStepTimed I.profit S

theorem lpRoundExec_isFeasible (hw : ∀ i : Fin n, I.weight i ≤ I.capacity) :
    I.IsFeasible I.lpRoundExec.val := by
  unfold lpRoundExec
  rw [Timed.bind_val]
  exact I.lpRoundPostExecQ_isFeasible hw I.lpSolveTimed_spec.2

theorem lpRoundExec_profit_ge_third_lpRelaxationOpt :
    (1 / 3 : ℝ) * I.lpRelaxationOpt ≤ (I.totalProfit I.lpRoundExec.val : ℝ) := by
  unfold lpRoundExec
  rw [Timed.bind_val]
  have hspec := I.lpSolveTimed_spec
  rw [← hspec.1.lpObj_eq_lpRelaxationOpt]
  exact I.lpRoundPostExecQ_profit_ge_third_lpObj hspec.1 hspec.2

theorem lpRoundExec_profit_ge_third_opt :
    (1 / 3 : ℝ) * (I.opt : ℝ) ≤ (I.totalProfit I.lpRoundExec.val : ℝ) := by
  unfold lpRoundExec
  rw [Timed.bind_val]
  have hspec := I.lpSolveTimed_spec
  exact I.lpRoundPostExecQ_profit_ge_third_opt hspec.1 hspec.2

theorem lpRoundExec_steps_le :
    I.lpRoundExec.steps ≤ 1700012046 * n + 1700000127 := by
  unfold lpRoundExec
  rw [Timed.bind_steps]
  have h1 := I.lpSolveTimed_steps_le
  have h2 := I.lpRoundPostExecQ_steps_le I.lpSolveTimed.val
  omega

theorem lpRoundExec_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun p : Σ n m : ℕ, ColoredKnapsack n m ↦ p.1)
      (fun p ↦ p.2.2.lpRoundExec.steps) :=
  Cslib.CostIsBigO.of_le_add_mul 1700000127 1700012046 fun p ↦
    p.2.2.lpRoundExec_steps_le.trans_eq (Nat.add_comm _ _)

theorem lpLowerBoundExec_val_eq :
    I.lpLowerBoundExec.val = I.totalProfit I.lpRoundExec.val := by
  unfold lpLowerBoundExec
  rw [Timed.bind_val, finsetSumStepTimed_val, totalProfit_def]

theorem lpLowerBoundExec_steps_le :
    I.lpLowerBoundExec.steps ≤ 1700012048 * n + 1700000127 := by
  unfold lpLowerBoundExec
  rw [Timed.bind_steps]
  have h1 := I.lpRoundExec_steps_le
  have h2 := finsetSumStepTimed_steps_le I.profit I.lpRoundExec.val
  omega

theorem lpLowerBoundExec_costIsBigO :
    Cslib.CostIsBigO Filter.atTop (fun n : ℕ ↦ (n : ℝ))
      (fun p : Σ n m : ℕ, ColoredKnapsack n m ↦ p.1)
      (fun p ↦ p.2.2.lpLowerBoundExec.steps) :=
  Cslib.CostIsBigO.of_le_add_mul 1700000127 1700012048 fun p ↦
    p.2.2.lpLowerBoundExec_steps_le.trans_eq (Nat.add_comm _ _)

theorem pMax_le_lpLowerBoundExec [NeZero n] : I.pMax ≤ I.lpLowerBoundExec.val := by
  rw [I.lpLowerBoundExec_val_eq]
  unfold lpRoundExec
  rw [Timed.bind_val, I.lpRoundPostExecQ_profit_eq_lpRound]
  exact I.pMax_le_lpRound_profit _

theorem lpLowerBoundExec_le_opt (hw : ∀ i : Fin n, I.weight i ≤ I.capacity) :
    I.lpLowerBoundExec.val ≤ I.opt := by
  rw [I.lpLowerBoundExec_val_eq]
  exact I.totalProfit_le_opt (I.lpRoundExec_isFeasible hw)

theorem opt_le_three_mul_lpLowerBoundExec :
    I.opt ≤ 3 * I.lpLowerBoundExec.val := by
  have hreal : (I.opt : ℝ) ≤ ((3 * I.lpLowerBoundExec.val : ℤ) : ℝ) := by
    rw [Int.cast_mul, Int.cast_ofNat, I.lpLowerBoundExec_val_eq]
    linarith [I.lpRoundExec_profit_ge_third_opt]
  exact Int.cast_le.mp hreal

/-- End-to-end computable witness on `runningExample` (`n = 5`, `m = 2`): `lpRoundExec` returns
a feasible solution of profit `12` and `lpLowerBoundExec` returns `12`, both in $O(n)$ steps. -/
theorem runningExample_lpRoundExec :
    runningExample.IsFeasible runningExample.lpRoundExec.val ∧
      runningExample.totalProfit runningExample.lpRoundExec.val = 12 ∧
      runningExample.lpLowerBoundExec.val = 12 ∧
      runningExample.lpRoundExec.steps ≤ 1700012046 * 5 + 1700000127 ∧
      runningExample.lpLowerBoundExec.steps ≤ 1700012048 * 5 + 1700000127 := by
  have hfeas := runningExample.lpRoundExec_isFeasible (by decide)
  have hspec := runningExample.lpSolveTimed_spec
  have hobj_rel := hspec.1.lpObj_eq_lpRelaxationOpt
  rw [runningExample_lpRound.2.1] at hobj_rel
  have huniq :
      (fun i : Fin 5 ↦ (runningExample.lpSolveTimed.val.get i.val i.isLt : ℝ)) =
        runningExampleLPStar := by
    have hopt := hspec.1
    have hw_y := hopt.1.2.1
    have hc0_y := hopt.1.2.2 0
    have hy0 : (0 : ℝ) ≤ (runningExample.lpSolveTimed.val.get 0 (by decide) : ℝ) :=
      (hopt.1.1 0).1
    have hy1 : (runningExample.lpSolveTimed.val.get 1 (by decide) : ℝ) ≤ 1 := (hopt.1.1 1).2
    have hy2 : (runningExample.lpSolveTimed.val.get 2 (by decide) : ℝ) ≤ 1 := (hopt.1.1 2).2
    have hobj_sum :
        runningExample.lpObj (fun i : Fin 5 ↦
          (runningExample.lpSolveTimed.val.get i.val i.isLt : ℝ)) = 59 / 3 := hobj_rel
    simp only [lpObj_def, lpWeight_def, lpColorSlack_eq_sum_ite, Fin.sum_univ_five]
      at hobj_sum hw_y hc0_y
    have hc_cap : runningExample.capacity = 9 := by decide
    have hw0 : runningExample.weight 0 = 3 := by decide
    have hw1 : runningExample.weight 1 = 1 := by decide
    have hw2 : runningExample.weight 2 = 5 := by decide
    have hw3 : runningExample.weight 3 = 1 := by decide
    have hw4 : runningExample.weight 4 = 7 := by decide
    have hp0 : runningExample.profit 0 = 4 := by decide
    have hp1 : runningExample.profit 1 = 4 := by decide
    have hp2 : runningExample.profit 2 = 11 := by decide
    have hp3 : runningExample.profit 3 = 1 := by decide
    have hp4 : runningExample.profit 4 = 12 := by decide
    have hcol0 : runningExample.color 0 = 0 := by decide
    have hcol1 : runningExample.color 1 = 0 := by decide
    have hcol2 : runningExample.color 2 = 0 := by decide
    have hcol3 : runningExample.color 3 = 1 := by decide
    have hcol4 : runningExample.color 4 = 1 := by decide
    rw [hc_cap, hw0, hw1, hw2, hw3, hw4] at hw_y
    rw [hp0, hp1, hp2, hp3, hp4] at hobj_sum
    rw [hcol0, hcol1, hcol2, hcol3, hcol4] at hc0_y
    norm_num at hw_y hobj_sum hc0_y
    have h0 : (runningExample.lpSolveTimed.val.get 0 (by decide) : ℝ) = 0 := by linarith
    have h1 : (runningExample.lpSolveTimed.val.get 1 (by decide) : ℝ) = 1 := by linarith
    have h2 : (runningExample.lpSolveTimed.val.get 2 (by decide) : ℝ) = 1 := by linarith
    have h3 : (runningExample.lpSolveTimed.val.get 3 (by decide) : ℝ) = 2 / 3 := by linarith
    have h4 : (runningExample.lpSolveTimed.val.get 4 (by decide) : ℝ) = 1 / 3 := by linarith
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
  have hprof : runningExample.totalProfit runningExample.lpRoundExec.val = 12 := by
    unfold lpRoundExec
    rw [Timed.bind_val, lpRoundPostExecQ_eq_lpRoundPostExec, huniq]
    exact runningExample_lpRoundPostExec.2.1
  have hlb : runningExample.lpLowerBoundExec.val = 12 := by
    rw [runningExample.lpLowerBoundExec_val_eq, hprof]
  exact ⟨hfeas, hprof, hlb, runningExample.lpRoundExec_steps_le,
    runningExample.lpLowerBoundExec_steps_le⟩

end ColoredKnapsack

end Papers.arxiv_2609_17713
