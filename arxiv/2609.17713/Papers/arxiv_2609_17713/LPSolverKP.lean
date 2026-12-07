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
public import Papers.arxiv_2609_17713.LPRounding
public import Papers.arxiv_2609_17713.StepModel
public import Papers.arxiv_2609_17713.LinearSelect

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Time 1D Knapsack LP Solver

This module provides `ColoredKnapsack.solveKPLPTimed`, an $O(n)$ computable solver for the
single-constraint fractional knapsack LP $\mathrm{LP_{KP}}$ via deterministic BFPRT
median-of-medians halving on profit-to-weight ratios `p_i / w_i`, returning a feasible vector
`x : SizedArray ℚ n` with at most one fractional variable together with a dual threshold `uKP ≥ 0`
certifying optimality, plus `isBasicLPFeasible_of_card_frac_le_one`.
-/

public section

namespace Papers.arxiv_2609_17713

open Finset

namespace ColoredKnapsack

variable {n m : ℕ} (I : ColoredKnapsack n m)

/-! ### $O(n)$ 1D Fractional Knapsack LP Solver (`solveKPLPTimed`) -/

/-- Sum of item weights over a list of `(item, ratio)` pairs. -/
@[expose] def sumWeightList : List (Fin n × ℚ) → ℤ
  | [] => 0
  | p :: ps => I.weight p.1 + sumWeightList ps

theorem sumWeightList_append (l₁ l₂ : List (Fin n × ℚ)) :
    I.sumWeightList (l₁ ++ l₂) = I.sumWeightList l₁ + I.sumWeightList l₂ := by
  induction l₁ with
  | nil => simp [sumWeightList]
  | cons p ps ih => simp [sumWeightList, ih, add_assoc]

theorem sumWeightList_perm {l₁ l₂ : List (Fin n × ℚ)} (hp : l₁.Perm l₂) :
    I.sumWeightList l₁ = I.sumWeightList l₂ := by
  induction hp with
  | nil => rfl
  | cons _ _ ih => simp [sumWeightList, ih]
  | swap a b _ => simp [sumWeightList]; ring
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem sumWeightList_nonneg (l : List (Fin n × ℚ)) : 0 ≤ I.sumWeightList l := by
  induction l with
  | nil => simp [sumWeightList]
  | cons p ps ih =>
      simp only [sumWeightList]
      exact add_nonneg (le_of_lt (I.weight_pos p.1)) ih

theorem sumWeightList_pos_of_ne_nil {l : List (Fin n × ℚ)} (hne : l ≠ []) :
    0 < I.sumWeightList l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons p ps =>
      simp only [sumWeightList]
      exact add_pos_of_pos_of_nonneg (I.weight_pos p.1) (I.sumWeightList_nonneg ps)

/-- Step-counted sum of item weights in `l.length` steps. -/
@[expose] def sumWeightTimed : List (Fin n × ℚ) → Timed ℤ
  | [] => Timed.pure 0
  | p :: ps => ((sumWeightTimed ps).map fun w ↦ I.weight p.1 + w).tick 1

theorem sumWeightTimed_spec (l : List (Fin n × ℚ)) :
    (I.sumWeightTimed l).val = I.sumWeightList l ∧
    (I.sumWeightTimed l).steps = l.length := by
  induction l with
  | nil => simp [sumWeightTimed, sumWeightList]
  | cons p ps ih =>
      simp only [sumWeightTimed, Timed.tick_val, Timed.map_val, Timed.tick_steps,
        Timed.map_steps, sumWeightList, List.length_cons]
      exact ⟨congrArg (I.weight p.1 + ·) ih.1, congrArg (· + 1) ih.2⟩

/-- Body step for `kpCollectPosTimed`. -/
@[expose] def kpCollectBody (j : ℕ) (acc : List (Fin n × ℚ) × ℤ) :
    Timed (List (Fin n × ℚ) × ℤ) :=
  if hj : j < n then
    let i : Fin n := ⟨j, hj⟩
    if 0 < I.profit i then
      Timed.pure ((i, (I.profit i : ℚ) / (I.weight i : ℚ)) :: acc.1,
        acc.2 + I.weight i) |>.tick 1
    else Timed.pure acc |>.tick 1
  else Timed.pure acc

/-- Collect all positive-profit items `(i, p_i / w_i)` and their total weight in `2 * n` steps. -/
@[expose] def kpCollectPosTimed : Timed (List (Fin n × ℚ) × ℤ) :=
  stepRange 0 n 1 I.kpCollectBody ([], 0)

theorem kpCollectPosTimed_steps_le : I.kpCollectPosTimed.steps ≤ 2 * n := by
  unfold kpCollectPosTimed
  have hs := (stepRange_const_spec (fun _ _ ↦ True) 1 1 I.kpCollectBody n 0 ([], 0) trivial
    fun j s _ hjn _ ↦ by
      refine ⟨trivial, ?_⟩
      unfold kpCollectBody
      have hj : j < n := by omega
      simp only [hj, ↓reduceDIte]
      split_ifs <;> simp).2
  omega

theorem kpCollectPosTimed_spec :
    let res := I.kpCollectPosTimed.val
    res.1.Nodup ∧
    (∀ p ∈ res.1, 0 < I.profit p.1 ∧ p.2 = (I.profit p.1 : ℚ) / (I.weight p.1 : ℚ)) ∧
    (∀ i : Fin n, 0 < I.profit i → (i, (I.profit i : ℚ) / (I.weight i : ℚ)) ∈ res.1) ∧
    res.2 = I.sumWeightList res.1 := by
  let P : ℕ → List (Fin n × ℚ) × ℤ → Prop := fun k res ↦
    res.1.Nodup ∧
    (∀ p ∈ res.1, p.1.val < k ∧ 0 < I.profit p.1 ∧
      p.2 = (I.profit p.1 : ℚ) / (I.weight p.1 : ℚ)) ∧
    (∀ j : ℕ, j < k → ∀ (hj : j < n),
      0 < I.profit ⟨j, hj⟩ →
      (⟨j, hj⟩, (I.profit ⟨j, hj⟩ : ℚ) / (I.weight ⟨j, hj⟩ : ℚ)) ∈ res.1) ∧
    res.2 = I.sumWeightList res.1
  have hspec := (stepRange_const_spec P 1 1 I.kpCollectBody n 0 ([], 0)
    ⟨List.nodup_nil, fun _ h ↦ by simp at h, fun _ h ↦ by omega, rfl⟩ ?_).1
  · rw [zero_add] at hspec
    unfold kpCollectPosTimed
    refine ⟨hspec.1, fun p hp ↦ (hspec.2.1 p hp).2, fun i hi ↦ ?_, hspec.2.2.2⟩
    simpa using hspec.2.2.1 i.val i.isLt i.isLt hi
  · intro j s _ hjn hs
    have hj : j < n := by omega
    refine ⟨?_, by
      unfold kpCollectBody
      simp only [hj, ↓reduceDIte]
      split_ifs <;> simp⟩
    dsimp only [P] at hs ⊢
    unfold kpCollectBody
    by_cases hp : 0 < I.profit ⟨j, hj⟩
    · simp only [hj, ↓reduceDIte, hp, ↓reduceIte, Timed.tick_val, Timed.pure_val,
        List.nodup_cons, List.mem_cons, sumWeightList]
      refine ⟨⟨fun hm ↦ by have h := (hs.2.1 _ hm).1; dsimp only at h; omega, hs.1⟩, ?_, ?_, ?_⟩
      · rintro p (rfl | hp')
        · exact ⟨Nat.lt_succ_self j, hp, rfl⟩
        · have h1 := hs.2.1 p hp'; exact ⟨Nat.lt_succ_of_lt h1.1, h1.2⟩
      · intro j' hj' hj'n hp'
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
        · exact Or.inr (hs.2.2.1 j' hlt hj'n hp')
        · exact Or.inl rfl
      · rw [hs.2.2.2, add_comm]
    · simp only [hj, ↓reduceDIte, hp, ↓reduceIte, Timed.tick_val, Timed.pure_val]
      refine ⟨hs.1, fun p hpm ↦ ?_, fun j' hj' hj'n hp' ↦ ?_, hs.2.2.2⟩
      · have h1 := hs.2.1 p hpm; exact ⟨Nat.lt_succ_of_lt h1.1, h1.2⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hj' with hlt | rfl
        · exact hs.2.2.1 j' hlt hj'n hp'
        · exact absurd hp' hp

private lemma countP_lt_add_eq (l : List (Fin n × ℚ)) (v : ℚ) :
    l.countP (fun x ↦ decide (x.2 < v)) + l.countP (fun x ↦ decide (x.2 = v)) =
      l.countP (fun x ↦ decide (x.2 ≤ v)) := by
  induction l with
  | nil => simp
  | cons a as iha =>
      simp only [List.countP_cons]
      by_cases h1 : a.2 < v
      · have h2 : a.2 ≠ v := ne_of_lt h1
        have h3 : a.2 ≤ v := le_of_lt h1
        simp [h1, h2, h3]; omega
      · by_cases h2 : a.2 = v
        · simp [h2]; omega
        · have h3 : ¬ a.2 ≤ v := fun h ↦ absurd (lt_of_le_of_ne h h2) h1
          simp [h1, h2, h3]; omega

private lemma kp_partition_halves (cand : List (Fin n × ℚ)) (dflt : Fin n × ℚ)
    (hpos : 0 < cand.length) :
    let piv := (bfprtSelectTimed Prod.snd dflt cand (cand.length / 2)).val.2
    let part := partition3Timed Prod.snd piv cand
    part.val.1.length ≤ cand.length / 2 ∧
    part.val.2.2.length ≤ cand.length / 2 ∧
    part.val.1.length < cand.length ∧
    part.val.2.2.length < cand.length := by
  have hhalf : cand.length / 2 < cand.length := Nat.div_lt_self hpos (by decide)
  set pivPair := (bfprtSelectTimed Prod.snd dflt cand (cand.length / 2)).val
  have hrank := bfprtSelectTimed_rank Prod.snd dflt hhalf
  have hp := partition3Timed_spec Prod.snd pivPair.2 cand
  set ltL := (partition3Timed Prod.snd pivPair.2 cand).val.1
  set eqL := (partition3Timed Prod.snd pivPair.2 cand).val.2.1
  set gtL := (partition3Timed Prod.snd pivPair.2 cand).val.2.2
  have hp1 : ltL.length = cand.countP (fun x ↦ decide (x.2 < pivPair.2)) := by
    simpa [ltL] using hp.2.1
  have hp2 : eqL.length = cand.countP (fun x ↦ decide (x.2 = pivPair.2)) := by
    simpa [eqL] using hp.2.2.1
  have hsum : ltL.length + eqL.length + gtL.length = cand.length := by
    have := hp.1.length_eq
    simp only [List.length_append] at this
    simpa [ltL, eqL, gtL] using this
  have heq_pos : 1 ≤ eqL.length := by
    have hmem : pivPair ∈ cand := bfprtSelectTimed_mem Prod.snd dflt hhalf
    have hmem' : pivPair ∈ ltL ++ (eqL ++ gtL) := by
      have hsub := hp.1.symm.subset hmem
      dsimp only [ltL, eqL, gtL]
      simpa [List.append_assoc] using hsub
    simp only [List.mem_append] at hmem'
    rcases hmem' with h | h | h
    · exact absurd (hp.2.2.2.2.1 pivPair h) (lt_irrefl _)
    · exact List.length_pos_of_mem h
    · exact absurd (hp.2.2.2.2.2.2 pivPair h) (lt_irrefl _)
  have hrank1 : cand.countP (fun x ↦ decide (x.2 < pivPair.2)) ≤ cand.length / 2 := hrank.1
  have hrank2 : cand.length / 2 < cand.countP (fun x ↦ decide (x.2 ≤ pivPair.2)) := hrank.2
  have hlt_half : ltL.length ≤ cand.length / 2 := by rw [hp1]; exact hrank1
  have hgt_half : gtL.length ≤ cand.length / 2 := by
    have hsum_le := countP_lt_add_eq cand pivPair.2
    rw [← hp1, ← hp2] at hsum_le
    omega
  have hlt_out : ltL.length < cand.length := by omega
  have hgt_out : gtL.length < cand.length := by omega
  exact ⟨hlt_half, hgt_half, hlt_out, hgt_out⟩

/-- Linear-time $O(|cand|)$ halving search for the Dantzig critical ratio `ρ*` of fractional
knapsack over candidate `(item, ratio)` pairs. -/
@[expose] def kpSearchRatioTimed (dflt : Fin n × ℚ) (capLeft : ℤ)
    (cand : List (Fin n × ℚ)) : Timed ℚ :=
  if h0 : cand.length = 0 then
    Timed.pure 0 |>.tick 1
  else
    let piv := (bfprtSelectTimed Prod.snd dflt cand (cand.length / 2)).val.2
    let part := partition3Timed Prod.snd piv cand
    let ltL := part.val.1
    let eqL := part.val.2.1
    let gtL := part.val.2.2
    (bfprtSelectTimed Prod.snd dflt cand (cand.length / 2)).bind fun _ ↦
      (partition3Timed Prod.snd piv cand).bind fun _ ↦
        (I.sumWeightTimed gtL).bind fun wGt ↦
          (I.sumWeightTimed eqL).bind fun wEq ↦
            if wGt ≤ capLeft ∧ capLeft ≤ wGt + wEq then
              Timed.pure piv |>.tick 1
            else if capLeft < wGt then
              if _hgt : gtL.length < cand.length then
                kpSearchRatioTimed dflt capLeft gtL
              else Timed.pure piv |>.tick 1
            else
              if _hlt : ltL.length < cand.length then
                kpSearchRatioTimed dflt (capLeft - wGt - wEq) ltL
              else Timed.pure piv |>.tick 1
termination_by cand.length

theorem kpSearchRatioTimed_steps_le (dflt : Fin n × ℚ) :
    ∀ (m : ℕ) (capLeft : ℤ) (cand : List (Fin n × ℚ)), cand.length = m →
      (I.kpSearchRatioTimed dflt capLeft cand).steps ≤ 2010 * cand.length + 5 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro capLeft cand hlen
    subst hlen
    by_cases h0 : cand.length = 0
    · rw [kpSearchRatioTimed]; simp [h0]
    · have hpos : 0 < cand.length := Nat.pos_of_ne_zero h0
      obtain ⟨hlt_half, hgt_half, hlt_lt, hgt_lt⟩ := kp_partition_halves cand dflt hpos
      let pivSel := bfprtSelectTimed Prod.snd dflt cand (cand.length / 2)
      let piv := pivSel.val.2
      let part := partition3Timed Prod.snd piv cand
      have hpiv_steps : pivSel.steps ≤ 1000 * cand.length + 1 :=
        bfprtSelectTimed_steps_le Prod.snd dflt cand (cand.length / 2)
      have hpart_steps : part.steps = cand.length := partition3Timed_steps Prod.snd piv cand
      have hw1 : (I.sumWeightTimed part.val.2.2).steps = part.val.2.2.length :=
        (I.sumWeightTimed_spec _).2
      have hw2 : (I.sumWeightTimed part.val.2.1).steps = part.val.2.1.length :=
        (I.sumWeightTimed_spec _).2
      have hsum_len : part.val.1.length + part.val.2.1.length + part.val.2.2.length =
          cand.length := by
        have := (partition3Timed_spec Prod.snd piv cand).1.length_eq
        simp only [List.length_append] at this; omega
      dsimp only [part, piv, pivSel] at hpiv_steps hpart_steps hw1 hw2 hsum_len
      rw [kpSearchRatioTimed]
      simp only [h0, ↓reduceDIte, Timed.bind_steps]
      split_ifs
      · simp only [Timed.tick_steps, Timed.pure_steps]; omega
      · have ih_gt := ih _ hgt_lt capLeft
          (partition3Timed Prod.snd
            (bfprtSelectTimed Prod.snd dflt cand (cand.length / 2)).val.2 cand).val.2.2 rfl
        omega
      · have ih_lt := ih _ hlt_lt
          (capLeft - (I.sumWeightTimed (partition3Timed Prod.snd
            (bfprtSelectTimed Prod.snd dflt cand (cand.length / 2)).val.2 cand).val.2.2).val -
            (I.sumWeightTimed (partition3Timed Prod.snd
              (bfprtSelectTimed Prod.snd dflt cand (cand.length / 2)).val.2 cand).val.2.1).val)
          (partition3Timed Prod.snd
            (bfprtSelectTimed Prod.snd dflt cand (cand.length / 2)).val.2 cand).val.1 rfl
        omega

/-- Full-list invariant predicate for `kpSearchRatioTimed`. -/
private def KPSearchCand (allPos : List (Fin n × ℚ)) (lo : ℚ) (hi : Option ℚ) :
    List (Fin n × ℚ) :=
  allPos.filter fun p ↦
    decide (lo < p.2) && (match hi with | none => true | some u => decide (p.2 < u))

private def KPSearchAbove (allPos : List (Fin n × ℚ)) (hi : Option ℚ) :
    List (Fin n × ℚ) :=
  allPos.filter fun p ↦ match hi with | none => false | some u => decide (u ≤ p.2)

private lemma perm_filter_disjoint_append {α : Type*} (P₁ P₂ P : α → Bool) :
    ∀ l : List α,
      (∀ a ∈ l, !(P₁ a && P₂ a)) →
      (∀ a ∈ l, (P₁ a || P₂ a) = P a) →
      (l.filter P).Perm (l.filter P₁ ++ l.filter P₂)
  | [], _, _ => by simp
  | a :: as, hdisj, hor => by
      have ih := perm_filter_disjoint_append P₁ P₂ P as
        (fun x hx ↦ hdisj x (by simp [hx])) (fun x hx ↦ hor x (by simp [hx]))
      have hd := hdisj a (by simp)
      have ho := hor a (by simp)
      simp only [List.filter_cons]
      by_cases h1 : P₁ a = true <;> by_cases h2 : P₂ a = true
      · simp only [h1, h2, Bool.true_and, Bool.not_true] at hd
        exact absurd hd Bool.false_ne_true
      · have h2f : P₂ a = false := Bool.eq_false_iff.mpr h2
        simp only [h1, h2f, Bool.true_or] at ho
        simp only [h1, h2f, ← ho, Bool.false_eq_true, ↓reduceIte, List.cons_append]
        exact List.Perm.cons a ih
      · have h1f : P₁ a = false := Bool.eq_false_iff.mpr h1
        simp only [h1f, h2, Bool.false_or] at ho
        simp only [h1f, h2, ← ho, Bool.false_eq_true, ↓reduceIte]
        exact List.Perm.trans (List.Perm.cons a ih) List.perm_middle.symm
      · have h1f : P₁ a = false := Bool.eq_false_iff.mpr h1
        have h2f : P₂ a = false := Bool.eq_false_iff.mpr h2
        simp only [h1f, h2f, Bool.false_or] at ho
        simp only [h1f, h2f, ← ho, Bool.false_eq_true, ↓reduceIte]
        exact ih

private lemma kp_split_gt (allPos : List (Fin n × ℚ)) (lo piv : ℚ) (hi : Option ℚ)
    (hlp : lo < piv) (hph : ∀ u, hi = some u → piv < u) :
    (allPos.filter fun p ↦ decide (piv < p.2)).Perm
      (KPSearchAbove allPos hi ++
        ((KPSearchCand allPos lo hi).filter fun p ↦ decide (piv < p.2))) := by
  unfold KPSearchAbove KPSearchCand
  rw [List.filter_filter]
  apply perm_filter_disjoint_append
  · intro p _; cases hi with
    | none => simp
    | some u =>
        by_cases hpu : p.2 < u <;> simp [hpu, not_le_of_gt]
  · intro p _; cases hi with
    | none =>
        by_cases h1 : piv < p.2
        · simp [h1, lt_trans hlp h1]
        · simp [h1]
    | some u =>
        have hpu := hph u rfl
        by_cases h1 : u ≤ p.2
        · have h2 : piv < p.2 := lt_of_lt_of_le hpu h1
          simp [h1, h2]
        · have h1' : p.2 < u := lt_of_not_ge h1
          by_cases h2 : piv < p.2
          · simp [h1, h1', h2, lt_trans hlp h2]
          · simp [h1, h2]

private lemma kp_split_ge (allPos : List (Fin n × ℚ)) (lo piv : ℚ) (hi : Option ℚ)
    (hlp : lo < piv) (hph : ∀ u, hi = some u → piv < u) :
    (allPos.filter fun p ↦ decide (piv ≤ p.2)).Perm
      ((allPos.filter fun p ↦ decide (piv < p.2)) ++
        ((KPSearchCand allPos lo hi).filter fun p ↦ decide (p.2 = piv))) := by
  unfold KPSearchCand
  rw [List.filter_filter]
  apply perm_filter_disjoint_append
  · intro p _; by_cases h1 : piv < p.2 <;> simp [h1, ne_of_gt]
  · intro p _; cases hi with
    | none =>
        rcases lt_trichotomy p.2 piv with hlt | heq | hgt
        · simp [not_lt_of_gt hlt, ne_of_lt hlt, not_le_of_gt hlt]
        · subst heq; simp [hlp]
        · simp [hgt, le_of_lt hgt]
    | some u =>
        have hpu := hph u rfl
        rcases lt_trichotomy p.2 piv with hlt | heq | hgt
        · simp [not_lt_of_gt hlt, ne_of_lt hlt, not_le_of_gt hlt]
        · subst heq; simp [hlp, hpu]
        · simp [hgt, le_of_lt hgt]

private lemma kp_cand_gt (allPos : List (Fin n × ℚ)) (lo piv : ℚ) (hi : Option ℚ)
    (hlp : lo < piv) :
    ((KPSearchCand allPos lo hi).filter fun p ↦ decide (piv < p.2)) =
      KPSearchCand allPos piv hi := by
  unfold KPSearchCand
  rw [List.filter_filter]
  apply List.filter_congr
  intro p _
  by_cases h1 : piv < p.2
  · cases hi <;> simp [h1, lt_trans hlp h1]
  · cases hi <;> simp [h1]

private lemma kp_cand_lt (allPos : List (Fin n × ℚ)) (lo piv : ℚ) (hi : Option ℚ)
    (hph : ∀ u, hi = some u → piv < u) :
    ((KPSearchCand allPos lo hi).filter fun p ↦ decide (p.2 < piv)) =
      KPSearchCand allPos lo (some piv) := by
  unfold KPSearchCand
  rw [List.filter_filter]
  apply List.filter_congr
  intro p _
  cases hi with
  | none => by_cases h1 : p.2 < piv <;> simp [h1]
  | some u =>
      have hpu := hph u rfl
      by_cases h1 : p.2 < piv
      · simp [h1, lt_trans h1 hpu]
      · simp [h1]

private theorem kpSearchRatioTimed_spec (dflt : Fin n × ℚ) (allPos : List (Fin n × ℚ)) :
    ∀ (m : ℕ) (lo : ℚ) (hi : Option ℚ) (capLeft : ℤ) (cand : List (Fin n × ℚ)),
      cand.length = m →
      0 ≤ lo →
      (∀ u, hi = some u → lo < u) →
      cand.Perm (KPSearchCand allPos lo hi) →
      capLeft + I.sumWeightList (KPSearchAbove allPos hi) = I.capacity →
      0 < capLeft →
      capLeft < I.sumWeightList cand →
      let ρ := (I.kpSearchRatioTimed dflt capLeft cand).val
      0 < ρ ∧
      I.sumWeightList (allPos.filter fun p ↦ decide (ρ < p.2)) ≤ I.capacity ∧
      I.capacity ≤ I.sumWeightList (allPos.filter fun p ↦ decide (ρ ≤ p.2)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro lo hi capLeft cand hlen hlo hlu hcand hcap hpos_cap hlt_cand
    subst hlen
    have hne : cand ≠ [] := by
      intro hnil; rw [hnil] at hlt_cand; simp [sumWeightList] at hlt_cand; omega
    have hpos_len : 0 < cand.length := List.length_pos_of_ne_nil hne
    have hhalf : cand.length / 2 < cand.length := Nat.div_lt_self hpos_len (by decide)
    obtain ⟨_, _, hlt_lt, hgt_lt⟩ := kp_partition_halves cand dflt hpos_len
    set pivPair := (bfprtSelectTimed Prod.snd dflt cand (cand.length / 2)).val
    set piv := pivPair.2
    have hpiv_mem : pivPair ∈ cand := bfprtSelectTimed_mem Prod.snd dflt hhalf
    have hpiv_in : pivPair ∈ KPSearchCand allPos lo hi := hcand.subset hpiv_mem
    have hpiv_bnd : lo < piv ∧ ∀ u, hi = some u → piv < u := by
      unfold KPSearchCand at hpiv_in
      rw [List.mem_filter] at hpiv_in
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpiv_in
      refine ⟨hpiv_in.2.1, fun u hu ↦ ?_⟩
      simpa [hu] using hpiv_in.2.2
    have hpiv_pos : 0 < piv := lt_of_le_of_lt hlo hpiv_bnd.1
    have hp := partition3Timed_spec Prod.snd piv cand
    set ltL := (partition3Timed Prod.snd piv cand).val.1
    set eqL := (partition3Timed Prod.snd piv cand).val.2.1
    set gtL := (partition3Timed Prod.snd piv cand).val.2.2
    have hw_gt := (I.sumWeightTimed_spec gtL).1
    have hw_eq := (I.sumWeightTimed_spec eqL).1
    have hsum_w : I.sumWeightList ltL + I.sumWeightList eqL + I.sumWeightList gtL =
        I.sumWeightList cand := by
      rw [← I.sumWeightList_append, ← I.sumWeightList_append]
      exact I.sumWeightList_perm hp.1
    have hgt_filt : gtL.Perm (cand.filter fun p ↦ decide (piv < p.2)) := by
      have hf := hp.1.symm.filter (fun p ↦ decide (piv < p.2))
      rw [List.filter_append, List.filter_append] at hf
      have h1 : ltL.filter (fun p ↦ decide (piv < p.2)) = [] :=
        List.filter_eq_nil_iff.mpr fun p hm ↦ by simp [le_of_lt (hp.2.2.2.2.1 p hm)]
      have h2 : eqL.filter (fun p ↦ decide (piv < p.2)) = [] :=
        List.filter_eq_nil_iff.mpr fun p hm ↦ by simp [hp.2.2.2.2.2.1 p hm]
      have h3 : gtL.filter (fun p ↦ decide (piv < p.2)) = gtL :=
        List.filter_eq_self.mpr fun p hm ↦ by simp [hp.2.2.2.2.2.2 p hm]
      dsimp only [ltL, eqL, gtL] at h1 h2 h3 ⊢
      simpa [h1, h2, h3] using hf.symm
    have heq_filt : eqL.Perm (cand.filter fun p ↦ decide (p.2 = piv)) := by
      have hf := hp.1.symm.filter (fun p ↦ decide (p.2 = piv))
      rw [List.filter_append, List.filter_append] at hf
      have h1 : ltL.filter (fun p ↦ decide (p.2 = piv)) = [] :=
        List.filter_eq_nil_iff.mpr fun p hm ↦ by simp [ne_of_lt (hp.2.2.2.2.1 p hm)]
      have h2 : eqL.filter (fun p ↦ decide (p.2 = piv)) = eqL :=
        List.filter_eq_self.mpr fun p hm ↦ by simp [hp.2.2.2.2.2.1 p hm]
      have h3 : gtL.filter (fun p ↦ decide (p.2 = piv)) = [] :=
        List.filter_eq_nil_iff.mpr fun p hm ↦ by simp [ne_of_gt (hp.2.2.2.2.2.2 p hm)]
      dsimp only [ltL, eqL, gtL] at h1 h2 h3 ⊢
      simpa [h1, h2, h3] using hf.symm
    have hlt_filt : ltL.Perm (cand.filter fun p ↦ decide (p.2 < piv)) := by
      have hf := hp.1.symm.filter (fun p ↦ decide (p.2 < piv))
      rw [List.filter_append, List.filter_append] at hf
      have h1 : ltL.filter (fun p ↦ decide (p.2 < piv)) = ltL :=
        List.filter_eq_self.mpr fun p hm ↦ by simp [hp.2.2.2.2.1 p hm]
      have h2 : eqL.filter (fun p ↦ decide (p.2 < piv)) = [] :=
        List.filter_eq_nil_iff.mpr fun p hm ↦ by simp [hp.2.2.2.2.2.1 p hm]
      have h3 : gtL.filter (fun p ↦ decide (p.2 < piv)) = [] :=
        List.filter_eq_nil_iff.mpr fun p hm ↦ by simp [le_of_lt (hp.2.2.2.2.2.2 p hm)]
      dsimp only [ltL, eqL, gtL] at h1 h2 h3 ⊢
      simpa [h1, h2, h3] using hf.symm
    have hperm_above_gt :=
      kp_split_gt allPos lo piv hi hpiv_bnd.1 hpiv_bnd.2
    have hperm_ge :=
      kp_split_ge allPos lo piv hi hpiv_bnd.1 hpiv_bnd.2
    have hw_split_gt :
        I.sumWeightList (allPos.filter fun p ↦ decide (piv < p.2)) =
          I.sumWeightList (KPSearchAbove allPos hi) + I.sumWeightList gtL := by
      rw [I.sumWeightList_perm hperm_above_gt, I.sumWeightList_append]
      congr 1
      exact I.sumWeightList_perm (hcand.filter _).symm |>.trans (I.sumWeightList_perm hgt_filt.symm)
    have hw_split_ge :
        I.sumWeightList (allPos.filter fun p ↦ decide (piv ≤ p.2)) =
          I.sumWeightList (allPos.filter fun p ↦ decide (piv < p.2)) + I.sumWeightList eqL := by
      rw [I.sumWeightList_perm hperm_ge, I.sumWeightList_append]
      congr 1
      exact I.sumWeightList_perm (hcand.filter _).symm |>.trans (I.sumWeightList_perm heq_filt.symm)
    have hgt_raw : (partition3Timed Prod.snd
        (bfprtSelectTimed Prod.snd dflt cand (cand.length / 2)).val.2 cand).val.2.2.length <
        cand.length := hgt_lt
    have hlt_raw : (partition3Timed Prod.snd
        (bfprtSelectTimed Prod.snd dflt cand (cand.length / 2)).val.2 cand).val.1.length <
        cand.length := hlt_lt
    have hne_len : cand.length ≠ 0 := Nat.ne_of_gt hpos_len
    rw [kpSearchRatioTimed]
    simp only [hne_len, ↓reduceDIte, Timed.bind_val]
    rw [hw_gt, hw_eq]
    by_cases hstop :
        I.sumWeightList gtL ≤ capLeft ∧ capLeft ≤ I.sumWeightList gtL + I.sumWeightList eqL
    · simp only [hstop, and_self, ↓reduceIte, Timed.tick_val, Timed.pure_val]
      dsimp only [piv, pivPair] at hpiv_pos hw_split_gt hw_split_ge
      refine ⟨hpiv_pos, by omega, by omega⟩
    · by_cases hgo_gt : capLeft < I.sumWeightList gtL
      · simp only [hstop, hgo_gt, ↓reduceIte, hgt_raw, ↓reduceDIte]
        apply ih gtL.length hgt_lt piv hi capLeft gtL rfl (le_of_lt hpiv_pos)
          (fun u hu ↦ hpiv_bnd.2 u hu) ?_ hcap hpos_cap hgo_gt
        rw [← kp_cand_gt allPos lo piv hi hpiv_bnd.1]
        exact hgt_filt.trans (hcand.filter _)
      · have hgo_lt : I.sumWeightList gtL + I.sumWeightList eqL < capLeft := by
          have := not_and_or.mp hstop
          rcases this with h1 | h2
          · exact absurd (le_of_not_gt hgo_gt) h1
          · exact lt_of_not_ge h2
        simp only [hstop, hgo_gt, ↓reduceIte, hlt_raw, ↓reduceDIte]
        apply ih ltL.length hlt_lt lo (some piv)
          (capLeft - I.sumWeightList gtL - I.sumWeightList eqL) ltL rfl hlo
          (fun u hu ↦ by injection hu with h; subst h; exact hpiv_bnd.1) ?_ ?_ (by omega) (by omega)
        · rw [← kp_cand_lt allPos lo piv hi hpiv_bnd.2]
          exact hlt_filt.trans (hcand.filter _)
        · have habove : KPSearchAbove allPos (some piv) =
              allPos.filter fun p ↦ decide (piv ≤ p.2) := rfl
          rw [habove, hw_split_ge, hw_split_gt]
          omega

/-- First fill pass of `solveKPLPTimed`: sets `x_j = 1` for items strictly above the threshold
ratio `uKP` and deducts their weights from `capRem` in `2 * n` steps. -/
@[expose] def kpFillStrictStep (uKP : ℚ) (j : ℕ)
    (st : SizedArray ℚ n × ℤ) : Timed (SizedArray ℚ n × ℤ) :=
  if hj : j < n then
    let i : Fin n := ⟨j, hj⟩
    if uKP * (I.weight i : ℚ) < (I.profit i : ℚ) then
      (st.1.writeSA j hj 1).map fun arr ↦ (arr, st.2 - I.weight i)
    else
      Timed.pure st |>.tick 1
  else Timed.pure st

/-- Second fill pass of `solveKPLPTimed`: greedily packs items at exact threshold ratio
`p_j = uKP * w_j` (breaking at most one item fractionally) in `2 * n` steps. -/
@[expose] def kpFillTieStep (uKP : ℚ) (j : ℕ)
    (st : SizedArray ℚ n × ℤ) : Timed (SizedArray ℚ n × ℤ) :=
  if hj : j < n then
    let i : Fin n := ⟨j, hj⟩
    if (I.profit i : ℚ) = uKP * (I.weight i : ℚ) ∧ 0 < st.2 then
      if I.weight i ≤ st.2 then
        (st.1.writeSA j hj 1).map fun arr ↦ (arr, st.2 - I.weight i)
      else
        (st.1.writeSA j hj ((st.2 : ℚ) / (I.weight i : ℚ))).map fun arr ↦ (arr, 0)
    else
      Timed.pure st |>.tick 1
  else Timed.pure st

/-- All-positive fill step when total positive-profit weight does not exceed capacity (`2 * n`
steps). -/
@[expose] def kpFillAllPosStep (j : ℕ) (arr : SizedArray ℚ n) : Timed (SizedArray ℚ n) :=
  if hj : j < n then
    let i : Fin n := ⟨j, hj⟩
    if 0 < I.profit i then arr.writeSA j hj 1
    else Timed.pure arr |>.tick 1
  else Timed.pure arr

/-- Linear-time $O(n)$ computable solver for the 1D fractional knapsack LP $\mathrm{LP_{KP}}$,
returning `(xKP, uKP)` where `xKP : SizedArray ℚ n` has at most one fractional entry and
`uKP ≥ 0` is an optimal dual threshold. -/
@[expose] def solveKPLPTimed : Timed (SizedArray ℚ n × ℚ) :=
  I.kpCollectPosTimed.bind fun (allPos, wPos) ↦
    (SizedArray.mkTimed n (0 : ℚ)).bind fun x0 ↦
      if wPos ≤ I.capacity then
        (stepRange 0 n 1 I.kpFillAllPosStep x0).map fun x ↦ (x, 0)
      else
        match allPos with
        | [] => Timed.pure (x0, 0)
        | p₀ :: _ =>
            (I.kpSearchRatioTimed p₀ I.capacity allPos).bind fun uKP ↦
              (stepRange 0 n 1 (I.kpFillStrictStep uKP) (x0, I.capacity)).bind fun (x1, cap1) ↦
                (stepRange 0 n 1 (I.kpFillTieStep uKP) (x1, cap1)).map fun (x2, _) ↦
                  (x2, uKP)

private lemma nodup_fst_of_val_eq {α β : Type*} {l : List (α × β)} (hnd : l.Nodup)
    (f : α → β) (hf : ∀ p ∈ l, p.2 = f p.1) : (l.map Prod.fst).Nodup := by
  rw [List.nodup_iff_injective_getElem]
  intro a b hab
  have ha : a.val < l.length := by simpa using a.isLt
  have hb : b.val < l.length := by simpa using b.isLt
  have hfst : l[a.val].1 = l[b.val].1 := by simpa using hab
  let ia : Fin l.length := ⟨a.val, ha⟩
  let ib : Fin l.length := ⟨b.val, hb⟩
  have h1 : l[ia].2 = f l[ia].1 := hf _ (List.getElem_mem _)
  have h2 : l[ib].2 = f l[ib].1 := hf _ (List.getElem_mem _)
  have hfst' : l[ia].1 = l[ib].1 := hfst
  have hpair : l[ia] = l[ib] := Prod.ext hfst' (by rw [h1, h2, hfst'])
  have hinj := (List.nodup_iff_injective_getElem.mp hnd) hpair
  exact Fin.ext (congrArg (Fin.val : Fin l.length → ℕ) hinj)

theorem solveKPLPTimed_steps_le : I.solveKPLPTimed.steps ≤ 2020 * n + 20 := by
  unfold solveKPLPTimed
  have hc := I.kpCollectPosTimed_steps_le
  have hcs := I.kpCollectPosTimed_spec
  rcases hcv : I.kpCollectPosTimed.val with ⟨allPos, wPos⟩
  rw [hcv] at hcs
  have hlen : allPos.length ≤ n := by
    have hmap : (allPos.map Prod.fst).Nodup :=
      nodup_fst_of_val_eq hcs.1 (fun i ↦ (I.profit i : ℚ) / (I.weight i : ℚ))
        (fun p hp ↦ (hcs.2.1 p hp).2)
    simpa [List.length_map] using hmap.length_le_card
  have hmk := SizedArray.mkTimed_steps n (0 : ℚ)
  simp only [Timed.bind_steps, hcv]
  split_ifs
  · have hf := (stepRange_const_spec (fun _ _ ↦ True) 1 2 I.kpFillAllPosStep n 0
      (SizedArray.mkTimed n (0 : ℚ)).val trivial fun j s _ hjn _ ↦ by
        refine ⟨trivial, ?_⟩
        unfold kpFillAllPosStep
        have hj : j < n := by omega
        simp only [hj, ↓reduceDIte]
        split_ifs <;> simp [SizedArray.writeSA_steps]).2
    simp only [Timed.map_steps]; omega
  · cases hpos : allPos with
    | nil => simp only [Timed.pure_steps]; omega
    | cons p₀ ps =>
        have hs := I.kpSearchRatioTimed_steps_le p₀ allPos.length I.capacity allPos rfl
        let u := (I.kpSearchRatioTimed p₀ I.capacity (p₀ :: ps)).val
        have hf1 := (stepRange_const_spec (fun _ _ ↦ True) 1 2
          (I.kpFillStrictStep u) n 0
          ((SizedArray.mkTimed n (0 : ℚ)).val, I.capacity) trivial fun j s _ hjn _ ↦ by
            refine ⟨trivial, ?_⟩
            unfold kpFillStrictStep
            have hj : j < n := by omega
            simp only [hj, ↓reduceDIte]
            split_ifs <;> simp [SizedArray.writeSA_steps]).2
        have hf2 := (stepRange_const_spec (fun _ _ ↦ True) 1 2
          (I.kpFillTieStep u) n 0
          ((stepRange 0 n 1 (I.kpFillStrictStep u)
            ((SizedArray.mkTimed n (0 : ℚ)).val, I.capacity)).val.1,
           (stepRange 0 n 1 (I.kpFillStrictStep u)
            ((SizedArray.mkTimed n (0 : ℚ)).val, I.capacity)).val.2)
          trivial fun j s _ hjn _ ↦ by
            refine ⟨trivial, ?_⟩
            unfold kpFillTieStep
            have hj : j < n := by omega
            simp only [hj, ↓reduceDIte]
            split_ifs <;> simp [SizedArray.writeSA_steps]).2
        dsimp only [u] at hf1 hf2
        rw [hpos] at hlen
        simp only [Timed.bind_steps, Timed.map_steps, hpos] at hs hf1 hf2 ⊢
        omega

private lemma sumWeightList_eq_sum_toFinset (l : List (Fin n × ℚ)) (hnd : (l.map Prod.fst).Nodup) :
    I.sumWeightList l = ∑ i ∈ (l.map Prod.fst).toFinset, I.weight i := by
  induction l with
  | nil => simp [sumWeightList]
  | cons p ps ih =>
      simp only [List.map_cons, List.nodup_cons] at hnd
      have hnot : p.1 ∉ (ps.map Prod.fst).toFinset := by simpa using hnd.1
      rw [sumWeightList, List.map_cons, List.toFinset_cons, Finset.sum_insert hnot, ih hnd.2]

private lemma sumWeightList_filter_eq_sum (allPos : List (Fin n × ℚ))
    (hnd : allPos.Nodup)
    (hall : ∀ p ∈ allPos, 0 < I.profit p.1 ∧ p.2 = (I.profit p.1 : ℚ) / (I.weight p.1 : ℚ))
    (hmem : ∀ i : Fin n, 0 < I.profit i → (i, (I.profit i : ℚ) / (I.weight i : ℚ)) ∈ allPos)
    (P : ℚ → Bool) :
    ∀ {Q : Fin n → Prop} [DecidablePred Q],
      (∀ i : Fin n, Q i ↔ (0 < I.profit i ∧ P ((I.profit i : ℚ) / (I.weight i : ℚ)) = true)) →
      I.sumWeightList (allPos.filter fun p ↦ P p.2) =
        ∑ i ∈ Finset.univ.filter Q, I.weight i := by
  intro Q _ hQ
  have hfilt_nd : ((allPos.filter fun p ↦ P p.2).map Prod.fst).Nodup :=
    nodup_fst_of_val_eq (hnd.filter _) (fun i ↦ (I.profit i : ℚ) / (I.weight i : ℚ))
      fun p hp ↦ (hall p (List.mem_of_mem_filter hp)).2
  rw [I.sumWeightList_eq_sum_toFinset _ hfilt_nd]
  congr 1
  ext i
  simp only [List.mem_toFinset, List.mem_map, List.mem_filter, Finset.mem_filter,
    Finset.mem_univ, true_and, hQ]
  constructor
  · rintro ⟨p, ⟨hp, hP⟩, rfl⟩
    obtain ⟨hpos, hrat⟩ := hall p hp
    exact ⟨hpos, by rwa [← hrat]⟩
  · rintro ⟨hpos, hP⟩
    exact ⟨(i, (I.profit i : ℚ) / (I.weight i : ℚ)), ⟨hmem i hpos, hP⟩, rfl⟩

private lemma kpFillAllPosStep_spec (x0 : SizedArray ℚ n)
    (hx0 : ∀ i : Fin n, x0.get i.val i.isLt = 0) :
    ∀ i : Fin n,
      (stepRange 0 n 1 I.kpFillAllPosStep x0).val.get i.val i.isLt =
        if 0 < I.profit i then 1 else 0 := by
  let P : ℕ → SizedArray ℚ n → Prop := fun k arr ↦
    ∀ i : Fin n, arr.get i.val i.isLt =
      if i.val < k then (if 0 < I.profit i then 1 else 0) else 0
  have hspec := (stepRange_const_spec P 1 2 I.kpFillAllPosStep n 0 x0
    (fun i ↦ by simp [hx0 i]) ?_).1
  · rw [zero_add] at hspec
    intro i; simpa [i.isLt] using hspec i
  · intro j arr _ hjn harr
    have hj : j < n := by omega
    refine ⟨?_, by
      unfold kpFillAllPosStep
      simp only [hj, ↓reduceDIte]
      split_ifs <;> simp [SizedArray.writeSA_steps]⟩
    dsimp only [P] at harr ⊢
    unfold kpFillAllPosStep
    simp only [hj, ↓reduceDIte]
    by_cases hp : 0 < I.profit ⟨j, hj⟩
    · simp only [hp, ↓reduceIte, SizedArray.writeSA_val]
      intro i
      by_cases hij : i.val = j
      · have hi_eq : i = ⟨j, hj⟩ := Fin.ext hij
        subst hi_eq
        rw [SizedArray.get_set_self]
        simp [hp]
      · rw [SizedArray.get_set_ne _ hj i.isLt hij, harr i]
        have hlt_iff : i.val < j + 1 ↔ i.val < j := by omega
        simp [hlt_iff]
    · simp only [hp, ↓reduceIte, Timed.tick_val, Timed.pure_val]
      intro i
      rw [harr i]
      by_cases hij : i.val = j
      · have hi_eq : i = ⟨j, hj⟩ := Fin.ext hij
        subst hi_eq
        simp [hp]
      · have hlt_iff : i.val < j + 1 ↔ i.val < j := by omega
        simp [hlt_iff]

private lemma kpFillStrictStep_spec (uKP : ℚ) (x0 : SizedArray ℚ n)
    (hx0 : ∀ i : Fin n, x0.get i.val i.isLt = 0) :
    let res := (stepRange 0 n 1 (I.kpFillStrictStep uKP) (x0, I.capacity)).val
    (∀ i : Fin n, res.1.get i.val i.isLt =
      if uKP * (I.weight i : ℚ) < (I.profit i : ℚ) then 1 else 0) ∧
    res.2 + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
      uKP * (I.weight i : ℚ) < (I.profit i : ℚ)), I.weight i = I.capacity := by
  let P : ℕ → SizedArray ℚ n × ℤ → Prop := fun k st ↦
    (∀ i : Fin n, st.1.get i.val i.isLt =
      if i.val < k then (if uKP * (I.weight i : ℚ) < (I.profit i : ℚ) then 1 else 0) else 0) ∧
    st.2 + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
      i.val < k ∧ uKP * (I.weight i : ℚ) < (I.profit i : ℚ)), I.weight i = I.capacity
  have h0 : P 0 (x0, I.capacity) := by
    refine ⟨fun i ↦ by simp [hx0 i], ?_⟩
    simp
  have hspec := (stepRange_const_spec P 1 2 (I.kpFillStrictStep uKP) n 0 (x0, I.capacity) h0 ?_).1
  · rw [zero_add] at hspec
    refine ⟨fun i ↦ by simpa [i.isLt] using hspec.1 i, ?_⟩
    have huniv : (Finset.univ.filter fun i : Fin n ↦
        i.val < n ∧ uKP * (I.weight i : ℚ) < (I.profit i : ℚ)) =
        Finset.univ.filter (fun i : Fin n ↦ uKP * (I.weight i : ℚ) < (I.profit i : ℚ)) := by
      ext i; simp
    rw [← huniv]
    exact hspec.2
  · intro j st _ hjn hst
    have hj : j < n := by omega
    refine ⟨?_, by
      unfold kpFillStrictStep
      simp only [hj, ↓reduceDIte]
      split_ifs <;> simp [SizedArray.writeSA_steps]⟩
    dsimp only [P] at hst ⊢
    unfold kpFillStrictStep
    simp only [hj, ↓reduceDIte]
    have hfilt_split :
        (Finset.univ.filter fun i : Fin n ↦
          i.val < j + 1 ∧ uKP * (I.weight i : ℚ) < (I.profit i : ℚ)) =
        (if uKP * (I.weight ⟨j, hj⟩ : ℚ) < (I.profit ⟨j, hj⟩ : ℚ) then {⟨j, hj⟩} else ∅) ∪
          (Finset.univ.filter fun i : Fin n ↦
            i.val < j ∧ uKP * (I.weight i : ℚ) < (I.profit i : ℚ)) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hc : uKP * (I.weight ⟨j, hj⟩ : ℚ) < (I.profit ⟨j, hj⟩ : ℚ) <;>
        simp only [hc, ↓reduceIte, Finset.mem_singleton, Finset.notMem_empty, false_or]
      · constructor
        · intro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt | heq
          · exact Or.inr ⟨hlt, h2⟩
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Nat.lt_succ_self j, hc⟩
          · exact ⟨Nat.lt_succ_of_lt h1, h2⟩
      · constructor
        · intro ⟨h1, h2⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt | heq
          · exact ⟨hlt, h2⟩
          · have : i = ⟨j, hj⟩ := Fin.ext heq
            subst this; exact absurd h2 hc
        · intro ⟨h1, h2⟩
          exact ⟨Nat.lt_succ_of_lt h1, h2⟩
    by_cases hc : uKP * (I.weight ⟨j, hj⟩ : ℚ) < (I.profit ⟨j, hj⟩ : ℚ)
    · simp only [hc, ↓reduceIte, Timed.map_val, SizedArray.writeSA_val]
      refine ⟨fun i ↦ ?_, ?_⟩
      · by_cases hij : i.val = j
        · have hi_eq : i = ⟨j, hj⟩ := Fin.ext hij
          subst hi_eq; rw [SizedArray.get_set_self]; simp [hc]
        · rw [SizedArray.get_set_ne _ hj i.isLt hij, hst.1 i]
          have hlt_iff : i.val < j + 1 ↔ i.val < j := by omega
          simp [hlt_iff]
      · have hnot : (⟨j, hj⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n ↦
            i.val < j ∧ uKP * (I.weight i : ℚ) < (I.profit i : ℚ)) := by simp
        rw [hfilt_split]
        simp only [hc, ↓reduceIte, Finset.singleton_union, Finset.sum_insert hnot]
        linarith [hst.2]
    · simp only [hc, ↓reduceIte, Timed.tick_val, Timed.pure_val]
      refine ⟨fun i ↦ ?_, ?_⟩
      · rw [hst.1 i]
        by_cases hij : i.val = j
        · have hi_eq : i = ⟨j, hj⟩ := Fin.ext hij
          subst hi_eq; simp [hc]
        · have hlt_iff : i.val < j + 1 ↔ i.val < j := by omega
          simp [hlt_iff]
      · rw [hfilt_split]
        simp only [hc, ↓reduceIte, Finset.empty_union]
        exact hst.2

private lemma kpFillTieStep_spec (uKP : ℚ) (x1 : SizedArray ℚ n) (cap1 : ℤ)
    (hx1 : ∀ i : Fin n, x1.get i.val i.isLt =
      if uKP * (I.weight i : ℚ) < (I.profit i : ℚ) then 1 else 0)
    (hcap_eq : cap1 + ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
      uKP * (I.weight i : ℚ) < (I.profit i : ℚ)), I.weight i = I.capacity)
    (hcap_nonneg : 0 ≤ cap1)
    (hcap_le : cap1 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
      (I.profit i : ℚ) = uKP * (I.weight i : ℚ)), I.weight i) :
    let x := (stepRange 0 n 1 (I.kpFillTieStep uKP) (x1, cap1)).val.1
    (∀ i : Fin n, 0 ≤ x.get i.val i.isLt ∧ x.get i.val i.isLt ≤ 1) ∧
    (∀ i : Fin n, uKP * (I.weight i : ℚ) < (I.profit i : ℚ) → x.get i.val i.isLt = 1) ∧
    (∀ i : Fin n, (I.profit i : ℚ) < uKP * (I.weight i : ℚ) → x.get i.val i.isLt = 0) ∧
    (∑ i : Fin n, (I.weight i : ℚ) * x.get i.val i.isLt = (I.capacity : ℚ)) ∧
    (Finset.univ.filter fun i : Fin n ↦
      0 < x.get i.val i.isLt ∧ x.get i.val i.isLt < 1).card ≤ 1 := by
  let P : ℕ → SizedArray ℚ n × ℤ → Prop := fun k st ↦
    0 ≤ st.2 ∧
    (∀ i : Fin n,
      if uKP * (I.weight i : ℚ) < (I.profit i : ℚ) then st.1.get i.val i.isLt = 1
      else if (I.profit i : ℚ) < uKP * (I.weight i : ℚ) then st.1.get i.val i.isLt = 0
      else 0 ≤ st.1.get i.val i.isLt ∧ st.1.get i.val i.isLt ≤ 1 ∧
        (k ≤ i.val → st.1.get i.val i.isLt = 0)) ∧
    ((st.2 : ℚ) + ∑ i : Fin n, (I.weight i : ℚ) * st.1.get i.val i.isLt = (I.capacity : ℚ)) ∧
    (Finset.univ.filter fun i : Fin n ↦
      i.val < k ∧ 0 < st.1.get i.val i.isLt ∧ st.1.get i.val i.isLt < 1).card ≤
      (if st.2 = 0 then 1 else 0) ∧
    st.2 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
      k ≤ i.val ∧ (I.profit i : ℚ) = uKP * (I.weight i : ℚ)), I.weight i
  have h0 : P 0 (x1, cap1) := by
    refine ⟨hcap_nonneg, fun i ↦ ?_, ?_, ?_, ?_⟩
    · rw [hx1 i]
      split_ifs <;> simp
    · have hsum_x1 : (∑ i : Fin n, (I.weight i : ℚ) * x1.get i.val i.isLt) =
          ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
            uKP * (I.weight i : ℚ) < (I.profit i : ℚ)), I.weight i : ℤ) : ℚ) := by
        simp_rw [hx1, mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Int.cast_sum]
      rw [hsum_x1]
      exact_mod_cast hcap_eq
    · have hzero : (Finset.univ.filter fun i : Fin n ↦
          i.val < 0 ∧ 0 < x1.get i.val i.isLt ∧ x1.get i.val i.isLt < 1) = ∅ := by
        ext i; simp
      rw [hzero, Finset.card_empty]
      exact Nat.zero_le _
    · simpa using hcap_le
  have hspec := (stepRange_const_spec P 1 2 (I.kpFillTieStep uKP) n 0 (x1, cap1) h0 ?_).1
  · rw [zero_add] at hspec
    have hrem_zero : (stepRange 0 n 1 (I.kpFillTieStep uKP) (x1, cap1)).val.2 = 0 := by
      have hle0 := hspec.2.2.2.2
      have hmt : (Finset.univ.filter fun i : Fin n ↦
          n ≤ i.val ∧ (I.profit i : ℚ) = uKP * (I.weight i : ℚ)) = ∅ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]; intro hni; exact absurd hni (not_le_of_gt i.isLt)
      rw [hmt, Finset.sum_empty] at hle0
      exact le_antisymm hle0 hspec.1
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_, fun i hi ↦ ?_, ?_, ?_⟩
    · have hpi := hspec.2.1 i
      by_cases hgt : uKP * (I.weight i : ℚ) < (I.profit i : ℚ)
      · simp only [hgt, ↓reduceIte] at hpi; rw [hpi]; exact ⟨zero_le_one, le_rfl⟩
      · by_cases hlt : (I.profit i : ℚ) < uKP * (I.weight i : ℚ)
        · simp only [hgt, ↓reduceIte, hlt] at hpi; rw [hpi]; exact ⟨le_rfl, zero_le_one⟩
        · simp only [hgt, ↓reduceIte, hlt] at hpi; exact ⟨hpi.1, hpi.2.1⟩
    · have hpi := hspec.2.1 i; simp only [hi, ↓reduceIte] at hpi; exact hpi
    · have hpi := hspec.2.1 i
      have hnot : ¬ uKP * (I.weight i : ℚ) < (I.profit i : ℚ) := not_lt_of_gt hi
      simp only [hnot, ↓reduceIte, hi] at hpi; exact hpi
    · have hsum := hspec.2.2.1
      rw [hrem_zero, Int.cast_zero, zero_add] at hsum
      exact hsum
    · have hcard := hspec.2.2.2.1
      simp only [hrem_zero, ↓reduceIte] at hcard
      have huniv : (Finset.univ.filter fun i : Fin n ↦
          0 < (stepRange 0 n 1 (I.kpFillTieStep uKP) (x1, cap1)).val.1.get i.val i.isLt ∧
          (stepRange 0 n 1 (I.kpFillTieStep uKP) (x1, cap1)).val.1.get i.val i.isLt < 1) =
          Finset.univ.filter fun i : Fin n ↦
          i.val < n ∧
          0 < (stepRange 0 n 1 (I.kpFillTieStep uKP) (x1, cap1)).val.1.get i.val i.isLt ∧
          (stepRange 0 n 1 (I.kpFillTieStep uKP)
            (x1, cap1)).val.1.get i.val i.isLt < 1 := by
        ext i; simp
      rwa [huniv]
  · intro j st _ hjn hst
    have hj : j < n := by omega
    refine ⟨?_, by
      unfold kpFillTieStep
      simp only [hj, ↓reduceDIte]
      split_ifs <;> simp [SizedArray.writeSA_steps]⟩
    dsimp only [P] at hst ⊢
    unfold kpFillTieStep
    simp only [hj, ↓reduceDIte]
    have htail_split :
        (Finset.univ.filter fun i : Fin n ↦
          j ≤ i.val ∧ (I.profit i : ℚ) = uKP * (I.weight i : ℚ)) =
        (if (I.profit ⟨j, hj⟩ : ℚ) = uKP * (I.weight ⟨j, hj⟩ : ℚ) then {⟨j, hj⟩} else ∅) ∪
          (Finset.univ.filter fun i : Fin n ↦
            j + 1 ≤ i.val ∧ (I.profit i : ℚ) = uKP * (I.weight i : ℚ)) := by
      ext i
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hc : (I.profit ⟨j, hj⟩ : ℚ) = uKP * (I.weight ⟨j, hj⟩ : ℚ) <;>
        simp only [hc, ↓reduceIte, Finset.mem_singleton, Finset.notMem_empty, false_or]
      · constructor
        · rintro ⟨h1, h2⟩
          rcases eq_or_lt_of_le h1 with heq | hlt
          · exact Or.inl (Fin.ext heq.symm)
          · exact Or.inr ⟨hlt, h2⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨le_rfl, hc⟩
          · exact ⟨Nat.le_of_succ_le h1, h2⟩
      · constructor
        · rintro ⟨h1, h2⟩
          rcases eq_or_lt_of_le h1 with heq | hlt
          · have hi_eq : i = ⟨j, hj⟩ := Fin.ext heq.symm
            subst hi_eq; exact absurd h2 hc
          · exact ⟨hlt, h2⟩
        · intro ⟨h1, h2⟩
          exact ⟨Nat.le_of_succ_le h1, h2⟩
    by_cases hcond : (I.profit ⟨j, hj⟩ : ℚ) = uKP * (I.weight ⟨j, hj⟩ : ℚ) ∧ 0 < st.2
    · have hnot_gt : ¬ uKP * (I.weight ⟨j, hj⟩ : ℚ) < (I.profit ⟨j, hj⟩ : ℚ) := by
        linarith [hcond.1]
      have hnot_lt : ¬ (I.profit ⟨j, hj⟩ : ℚ) < uKP * (I.weight ⟨j, hj⟩ : ℚ) := by
        linarith [hcond.1]
      have hst_j0 : st.1.get j hj = 0 := by
        have hpj := hst.2.1 ⟨j, hj⟩
        simp only [hnot_gt, ↓reduceIte, hnot_lt] at hpj
        exact hpj.2.2 le_rfl
      have hst_empty : (Finset.univ.filter fun i : Fin n ↦
          i.val < j ∧ 0 < st.1.get i.val i.isLt ∧ st.1.get i.val i.isLt < 1).card = 0 := by
        have h := hst.2.2.2.1
        have hne0 : st.2 ≠ 0 := ne_of_gt hcond.2
        simp only [hne0, ↓reduceIte] at h
        omega
      by_cases hw : I.weight ⟨j, hj⟩ ≤ st.2
      · simp only [hcond, and_self, ↓reduceIte, hw, Timed.map_val, SizedArray.writeSA_val]
        refine ⟨by omega, fun i ↦ ?_, ?_, ?_, ?_⟩
        · by_cases hij : i.val = j
          · have hi_eq : i = ⟨j, hj⟩ := Fin.ext hij
            subst hi_eq
            simp only [hnot_gt, ↓reduceIte, hnot_lt, SizedArray.get_set_self]
            exact ⟨zero_le_one, le_rfl, fun h ↦ absurd h (by omega)⟩
          · rw [SizedArray.get_set_ne _ hj i.isLt hij]
            have hi := hst.2.1 i
            by_cases h1 : uKP * (I.weight i : ℚ) < (I.profit i : ℚ)
            · simp only [h1, ↓reduceIte] at hi ⊢; exact hi
            · by_cases h2 : (I.profit i : ℚ) < uKP * (I.weight i : ℚ)
              · simp only [h1, ↓reduceIte, h2] at hi ⊢; exact hi
              · simp only [h1, ↓reduceIte, h2] at hi ⊢
                exact ⟨hi.1, hi.2.1, fun h ↦ hi.2.2 (by omega)⟩
        · have hsum_eq :
              (∑ i : Fin n, (I.weight i : ℚ) * (st.1.set j hj 1).get i.val i.isLt) =
              (∑ i : Fin n, (I.weight i : ℚ) * st.1.get i.val i.isLt) + (I.weight ⟨j, hj⟩ : ℚ) := by
            have hadd : (⟨j, hj⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
            rw [← Finset.add_sum_erase Finset.univ _ hadd,
              ← Finset.add_sum_erase Finset.univ (fun i ↦ (I.weight i : ℚ) * st.1.get i.val i.isLt)
                hadd]
            have hrest :
                ∑ i ∈ Finset.univ.erase ⟨j, hj⟩,
                  (I.weight i : ℚ) * (st.1.set j hj 1).get i.val i.isLt =
                ∑ i ∈ Finset.univ.erase ⟨j, hj⟩, (I.weight i : ℚ) * st.1.get i.val i.isLt := by
              apply Finset.sum_congr rfl
              intro i hi
              have hne : i.val ≠ j := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
              rw [SizedArray.get_set_ne _ hj i.isLt hne]
            rw [hrest, SizedArray.get_set_self, mul_one, hst_j0, mul_zero, zero_add]
            ring
          rw [hsum_eq, Int.cast_sub]
          linarith [hst.2.2.1]
        · have hsub : (Finset.univ.filter fun i : Fin n ↦
              i.val < j + 1 ∧ 0 < (st.1.set j hj 1).get i.val i.isLt ∧
              (st.1.set j hj 1).get i.val i.isLt < 1) =
            (Finset.univ.filter fun i : Fin n ↦
              i.val < j ∧ 0 < st.1.get i.val i.isLt ∧ st.1.get i.val i.isLt < 1) := by
            ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hij : i.val = j
            · have hi_eq : i = ⟨j, hj⟩ := Fin.ext hij
              subst hi_eq; rw [SizedArray.get_set_self]; simp
            · rw [SizedArray.get_set_ne _ hj i.isLt hij]
              constructor
              · intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
              · intro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
          rw [hsub, hst_empty]
          exact Nat.zero_le _
        · have hnot : (⟨j, hj⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n ↦
              j + 1 ≤ i.val ∧ (I.profit i : ℚ) = uKP * (I.weight i : ℚ)) := by simp
          have hle := hst.2.2.2.2
          rw [htail_split] at hle
          simp only [hcond.1, ↓reduceIte, Finset.singleton_union, Finset.sum_insert hnot] at hle
          linarith
      · simp only [hcond, and_self, ↓reduceIte, hw, Timed.map_val, SizedArray.writeSA_val]
        have hw_pos : (0 : ℚ) < (I.weight ⟨j, hj⟩ : ℚ) := by
          exact_mod_cast I.weight_pos ⟨j, hj⟩
        have hfrac_pos : 0 < (st.2 : ℚ) / (I.weight ⟨j, hj⟩ : ℚ) :=
          div_pos (by exact_mod_cast hcond.2) hw_pos
        have hfrac_lt : (st.2 : ℚ) / (I.weight ⟨j, hj⟩ : ℚ) < 1 :=
          (div_lt_one hw_pos).mpr (by exact_mod_cast lt_of_not_ge hw)
        refine ⟨le_rfl, fun i ↦ ?_, ?_, ?_, ?_⟩
        · by_cases hij : i.val = j
          · have hi_eq : i = ⟨j, hj⟩ := Fin.ext hij
            subst hi_eq
            simp only [hnot_gt, ↓reduceIte, hnot_lt, SizedArray.get_set_self]
            exact ⟨le_of_lt hfrac_pos, le_of_lt hfrac_lt, fun h ↦ absurd h (by omega)⟩
          · rw [SizedArray.get_set_ne _ hj i.isLt hij]
            have hi := hst.2.1 i
            by_cases h1 : uKP * (I.weight i : ℚ) < (I.profit i : ℚ)
            · simp only [h1, ↓reduceIte] at hi ⊢; exact hi
            · by_cases h2 : (I.profit i : ℚ) < uKP * (I.weight i : ℚ)
              · simp only [h1, ↓reduceIte, h2] at hi ⊢; exact hi
              · simp only [h1, ↓reduceIte, h2] at hi ⊢
                exact ⟨hi.1, hi.2.1, fun h ↦ hi.2.2 (by omega)⟩
        · have hsum_eq :
              (∑ i : Fin n, (I.weight i : ℚ) *
                (st.1.set j hj ((st.2 : ℚ) / (I.weight ⟨j, hj⟩ : ℚ))).get i.val i.isLt) =
              (∑ i : Fin n, (I.weight i : ℚ) * st.1.get i.val i.isLt) + (st.2 : ℚ) := by
            have hadd : (⟨j, hj⟩ : Fin n) ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
            rw [← Finset.add_sum_erase Finset.univ _ hadd,
              ← Finset.add_sum_erase Finset.univ (fun i ↦ (I.weight i : ℚ) * st.1.get i.val i.isLt)
                hadd]
            have hrest :
                ∑ i ∈ Finset.univ.erase ⟨j, hj⟩, (I.weight i : ℚ) *
                  (st.1.set j hj ((st.2 : ℚ) / (I.weight ⟨j, hj⟩ : ℚ))).get i.val i.isLt =
                ∑ i ∈ Finset.univ.erase ⟨j, hj⟩, (I.weight i : ℚ) * st.1.get i.val i.isLt := by
              apply Finset.sum_congr rfl
              intro i hi
              have hne : i.val ≠ j := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
              rw [SizedArray.get_set_ne _ hj i.isLt hne]
            rw [hrest, SizedArray.get_set_self, mul_div_cancel₀ _ (ne_of_gt hw_pos),
              hst_j0, mul_zero, zero_add]
            ring
          rw [hsum_eq, Int.cast_zero, zero_add]
          linarith [hst.2.2.1]
        · have hsub : (Finset.univ.filter fun i : Fin n ↦
              i.val < j + 1 ∧ 0 < (st.1.set j hj
                ((st.2 : ℚ) / (I.weight ⟨j, hj⟩ : ℚ))).get i.val i.isLt ∧
              (st.1.set j hj
                ((st.2 : ℚ) / (I.weight ⟨j, hj⟩ : ℚ))).get i.val i.isLt < 1) ⊆
            {⟨j, hj⟩} ∪ (Finset.univ.filter fun i : Fin n ↦
              i.val < j ∧ 0 < st.1.get i.val i.isLt ∧ st.1.get i.val i.isLt < 1) := by
            intro i hi
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
              Finset.mem_singleton] at hi ⊢
            by_cases hij : i.val = j
            · exact Or.inl (Fin.ext hij)
            · rw [SizedArray.get_set_ne _ hj i.isLt hij] at hi
              exact Or.inr ⟨by omega, hi.2⟩
          calc (Finset.univ.filter _).card
              ≤ ({⟨j, hj⟩} ∪ Finset.univ.filter (fun i : Fin n ↦
                  i.val < j ∧ 0 < st.1.get i.val i.isLt ∧ st.1.get i.val i.isLt < 1)).card :=
                Finset.card_le_card hsub
            _ ≤ 1 + (Finset.univ.filter fun i : Fin n ↦
                  i.val < j ∧ 0 < st.1.get i.val i.isLt ∧ st.1.get i.val i.isLt < 1).card :=
                le_trans (Finset.card_union_le _ _) (by simp)
            _ = 1 := by rw [hst_empty]
        · exact Finset.sum_nonneg fun i _ ↦ le_of_lt (I.weight_pos i)
    · simp only [hcond, ↓reduceIte, Timed.tick_val, Timed.pure_val]
      refine ⟨hst.1, fun i ↦ ?_, hst.2.2.1, ?_, ?_⟩
      · have hi := hst.2.1 i
        by_cases h1 : uKP * (I.weight i : ℚ) < (I.profit i : ℚ)
        · simp only [h1, ↓reduceIte] at hi ⊢; exact hi
        · by_cases h2 : (I.profit i : ℚ) < uKP * (I.weight i : ℚ)
          · simp only [h1, ↓reduceIte, h2] at hi ⊢; exact hi
          · simp only [h1, ↓reduceIte, h2] at hi ⊢
            exact ⟨hi.1, hi.2.1, fun h ↦ hi.2.2 (by omega)⟩
      · have hsub : (Finset.univ.filter fun i : Fin n ↦
            i.val < j + 1 ∧ 0 < st.1.get i.val i.isLt ∧ st.1.get i.val i.isLt < 1) ⊆
          (Finset.univ.filter fun i : Fin n ↦
            i.val < j ∧ 0 < st.1.get i.val i.isLt ∧ st.1.get i.val i.isLt < 1) := by
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi.1 with hlt | heq
          · exact ⟨hlt, hi.2⟩
          · have hi_eq : i = ⟨j, hj⟩ := Fin.ext heq
            subst hi_eq
            exfalso
            have hj_prop := hst.2.1 ⟨j, hj⟩
            by_cases h1 : uKP * (I.weight ⟨j, hj⟩ : ℚ) < (I.profit ⟨j, hj⟩ : ℚ)
            · simp only [h1, ↓reduceIte] at hj_prop; linarith [hi.2.2]
            · by_cases h2 : (I.profit ⟨j, hj⟩ : ℚ) < uKP * (I.weight ⟨j, hj⟩ : ℚ)
              · simp only [h1, ↓reduceIte, h2] at hj_prop; linarith [hi.2.1]
              · simp only [h1, ↓reduceIte, h2] at hj_prop; linarith [hj_prop.2.2 le_rfl, hi.2.1]
        exact le_trans (Finset.card_le_card hsub) hst.2.2.2.1
      · rcases eq_or_lt_of_le hst.1 with hzero | hpos_rem
        · rw [← hzero]; exact Finset.sum_nonneg fun i _ ↦ le_of_lt (I.weight_pos i)
        · have hnot_tie : (I.profit ⟨j, hj⟩ : ℚ) ≠ uKP * (I.weight ⟨j, hj⟩ : ℚ) := fun heq ↦
            hcond ⟨heq, hpos_rem⟩
          have hle := hst.2.2.2.2
          rw [htail_split] at hle
          simpa only [hnot_tie, ↓reduceIte, Finset.empty_union] using hle

/-- Full specification and $\mathrm{LP_{KP}}$ optimality of `I.solveKPLPTimed`. -/
theorem solveKPLPTimed_spec :
    let res := I.solveKPLPTimed.val
    let xℝ : Fin n → ℝ := fun i ↦ (res.1.get i.val i.isLt : ℝ)
    let uKP := res.2
    0 ≤ uKP ∧
    (∀ i : Fin n, 0 ≤ xℝ i ∧ xℝ i ≤ 1) ∧
    I.lpWeight xℝ ≤ (I.capacity : ℝ) ∧
    (0 < uKP → I.lpWeight xℝ = (I.capacity : ℝ)) ∧
    (∀ i : Fin n, (uKP : ℝ) * (I.weight i : ℝ) < (I.profit i : ℝ) → xℝ i = 1) ∧
    (∀ i : Fin n, (I.profit i : ℝ) < (uKP : ℝ) * (I.weight i : ℝ) → xℝ i = 0) ∧
    (Finset.univ.filter fun i : Fin n ↦ 0 < xℝ i ∧ xℝ i < 1).card ≤ 1 ∧
    (∀ y : Fin n → ℝ, (∀ i : Fin n, 0 ≤ y i ∧ y i ≤ 1) → I.lpWeight y ≤ (I.capacity : ℝ) →
      I.lpObj y ≤ I.lpObj xℝ) := by
  have hcs := I.kpCollectPosTimed_spec
  rcases hcv : I.kpCollectPosTimed.val with ⟨allPos, wPos⟩
  rw [hcv] at hcs
  dsimp only at hcs
  set x0 := (SizedArray.mkTimed n (0 : ℚ)).val
  have hx0 : ∀ i : Fin n, x0.get i.val i.isLt = 0 := fun i ↦
    SizedArray.get_mkTimed n (0 : ℚ) i.val i.isLt
  have hwPos_eq : wPos = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < I.profit i), I.weight i := by
    rw [hcs.2.2.2]
    simpa using I.sumWeightList_filter_eq_sum allPos hcs.1 hcs.2.1 hcs.2.2.1 (fun _ ↦ true)
      (Q := fun i ↦ 0 < I.profit i) (fun i ↦ by simp)
  have lagrange_opt : ∀ (xℝ : Fin n → ℝ) (u : ℝ), 0 ≤ u →
      (∀ i : Fin n, 0 ≤ xℝ i ∧ xℝ i ≤ 1) →
      I.lpWeight xℝ ≤ (I.capacity : ℝ) →
      (0 < u → I.lpWeight xℝ = (I.capacity : ℝ)) →
      (∀ i : Fin n, u * (I.weight i : ℝ) < (I.profit i : ℝ) → xℝ i = 1) →
      (∀ i : Fin n, (I.profit i : ℝ) < u * (I.weight i : ℝ) → xℝ i = 0) →
      ∀ y : Fin n → ℝ, (∀ i : Fin n, 0 ≤ y i ∧ y i ≤ 1) → I.lpWeight y ≤ (I.capacity : ℝ) →
        I.lpObj y ≤ I.lpObj xℝ := by
    intro xℝ u hu hx hxW hslack h1 h0 y hy hyW
    have hterm : ∀ i : Fin n,
        ((I.profit i : ℝ) - u * (I.weight i : ℝ)) * (y i - xℝ i) ≤ 0 := by
      intro i
      rcases lt_trichotomy (I.profit i : ℝ) (u * (I.weight i : ℝ)) with hlt | heq | hgt
      · rw [h0 i hlt, sub_zero]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (hy i).1
      · rw [heq, sub_self, zero_mul]
      · rw [h1 i hgt]
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith [(hy i).2])
    have hsum_le : ∑ i : Fin n, ((I.profit i : ℝ) - u * (I.weight i : ℝ)) * (y i - xℝ i) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ hterm i
    have hu_le : u * (I.lpWeight y - I.lpWeight xℝ) ≤ 0 := by
      rcases eq_or_lt_of_le hu with rfl | hu_pos
      · simp
      · rw [hslack hu_pos]
        exact mul_nonpos_of_nonneg_of_nonpos hu (by linarith)
    have hdiff : I.lpObj y - I.lpObj xℝ =
        (∑ i : Fin n, ((I.profit i : ℝ) - u * (I.weight i : ℝ)) * (y i - xℝ i)) +
          u * (I.lpWeight y - I.lpWeight xℝ) := by
      simp only [lpObj_def, lpWeight_def, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro i _; ring
    linarith
  unfold solveKPLPTimed
  simp only [Timed.bind_val, hcv]
  by_cases hw_le : wPos ≤ I.capacity
  · simp only [hw_le, ↓reduceIte, Timed.map_val]
    have hx := I.kpFillAllPosStep_spec x0 hx0
    set x := (stepRange 0 n 1 I.kpFillAllPosStep x0).val
    let xℝ : Fin n → ℝ := fun i ↦ (x.get i.val i.isLt : ℝ)
    have hx_bnd : ∀ i : Fin n, 0 ≤ xℝ i ∧ xℝ i ≤ 1 := fun i ↦ by
      simp only [xℝ, hx i]; split_ifs <;> norm_num
    have hxW : I.lpWeight xℝ ≤ (I.capacity : ℝ) := by
      have hsum : I.lpWeight xℝ =
          ((∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ 0 < I.profit i), I.weight i : ℤ) : ℝ) := by
        simp only [lpWeight_def, xℝ, hx]
        simp_rw [apply_ite (fun q : ℚ ↦ (q : ℝ)), Rat.cast_one, Rat.cast_zero,
          mul_ite, mul_one, mul_zero, ← Finset.sum_filter, Int.cast_sum]
      rw [hsum, ← hwPos_eq]; exact_mod_cast hw_le
    have h1 : ∀ i : Fin n, (0 : ℝ) * (I.weight i : ℝ) < (I.profit i : ℝ) → xℝ i = 1 := fun i hi ↦ by
      have hpi : 0 < I.profit i := by
        rw [zero_mul] at hi; exact_mod_cast hi
      simp [xℝ, hx i, hpi]
    have h0 : ∀ i : Fin n, (I.profit i : ℝ) < (0 : ℝ) * (I.weight i : ℝ) → xℝ i = 0 := fun i hi ↦ by
      have hpi : ¬ 0 < I.profit i := by
        rw [zero_mul] at hi
        intro h
        exact absurd hi (by linarith [show (0 : ℝ) < I.profit i by exact_mod_cast h])
      simp [xℝ, hx i, hpi]
    have hfrac : (Finset.univ.filter fun i : Fin n ↦ 0 < xℝ i ∧ xℝ i < 1) = ∅ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        xℝ, hx i]
      split_ifs <;> norm_num
    refine ⟨le_rfl, hx_bnd, hxW, fun h ↦ absurd h (lt_irrefl _),
      fun i hi ↦ h1 i (by simpa using hi), fun i hi ↦ h0 i (by simpa using hi),
      by rw [hfrac, Finset.card_empty]; exact zero_le_one,
      lagrange_opt xℝ 0 le_rfl hx_bnd hxW (fun h ↦ absurd h (lt_irrefl _)) h1 h0⟩
  · have hcap_lt : I.capacity < wPos := lt_of_not_ge hw_le
    have hwPos_pos : 0 < I.sumWeightList allPos := by
      have := I.capacity_pos; rw [← hcs.2.2.2]; omega
    cases hall_eq : allPos with
    | nil => rw [hall_eq] at hwPos_pos; simp [sumWeightList] at hwPos_pos
    | cons p₀ ps =>
        simp only [hw_le, ↓reduceIte, Timed.bind_val, Timed.map_val]
        rw [← hall_eq]
        have hcand_perm : allPos.Perm (KPSearchCand allPos 0 none) := by
          unfold KPSearchCand
          rw [List.filter_eq_self.mpr fun p hp ↦ by
            have hp_pos := (hcs.2.1 p hp).1
            have hw_pos := I.weight_pos p.1
            have hrat := (hcs.2.1 p hp).2
            simp only [decide_eq_true_eq, Bool.and_true, hrat]
            exact div_pos (by exact_mod_cast hp_pos) (by exact_mod_cast hw_pos)]
        have habove_mt : KPSearchAbove allPos none = [] := by simp [KPSearchAbove]
        have hsr := I.kpSearchRatioTimed_spec p₀ allPos allPos.length 0 none I.capacity allPos rfl
          le_rfl (fun _ h ↦ by simp at h) hcand_perm
          (by rw [habove_mt]; simp [sumWeightList]) I.capacity_pos
          (by rw [← hcs.2.2.2]; exact hcap_lt)
        set uKP := (I.kpSearchRatioTimed p₀ I.capacity allPos).val
        rcases hsr with ⟨huKP_pos, hw_gt, hw_ge⟩
        have hlt_eq :
            I.sumWeightList (allPos.filter fun p ↦ decide (uKP < p.2)) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
              uKP * (I.weight i : ℚ) < (I.profit i : ℚ)), I.weight i := by
          apply I.sumWeightList_filter_eq_sum allPos hcs.1 hcs.2.1 hcs.2.2.1
            (fun r : ℚ ↦ decide (uKP < r))
          intro i
          have hwi : (0 : ℚ) < (I.weight i : ℚ) := by exact_mod_cast I.weight_pos i
          constructor
          · intro hi
            have hpi : 0 < I.profit i := by
              have h1 : (0 : ℚ) < (I.profit i : ℚ) := lt_trans (mul_pos huKP_pos hwi) hi
              exact_mod_cast h1
            exact ⟨hpi, by simp [(lt_div_iff₀ hwi).mpr hi]⟩
          · rintro ⟨_, hrat⟩
            simp only [decide_eq_true_eq] at hrat
            exact (lt_div_iff₀ hwi).mp hrat
        have hle_eq :
            I.sumWeightList (allPos.filter fun p ↦ decide (uKP ≤ p.2)) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
              uKP * (I.weight i : ℚ) ≤ (I.profit i : ℚ)), I.weight i := by
          apply I.sumWeightList_filter_eq_sum allPos hcs.1 hcs.2.1 hcs.2.2.1
            (fun r : ℚ ↦ decide (uKP ≤ r))
          intro i
          have hwi : (0 : ℚ) < (I.weight i : ℚ) := by exact_mod_cast I.weight_pos i
          constructor
          · intro hi
            have hpi : 0 < I.profit i := by
              have h1 : (0 : ℚ) < (I.profit i : ℚ) := lt_of_lt_of_le (mul_pos huKP_pos hwi) hi
              exact_mod_cast h1
            exact ⟨hpi, by simp [(le_div_iff₀ hwi).mpr hi]⟩
          · rintro ⟨_, hrat⟩
            simp only [decide_eq_true_eq] at hrat
            exact (le_div_iff₀ hwi).mp hrat
        have hsplit_le :
            (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
              uKP * (I.weight i : ℚ) ≤ (I.profit i : ℚ)), I.weight i) =
            (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
              uKP * (I.weight i : ℚ) < (I.profit i : ℚ)), I.weight i) +
            (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
              (I.profit i : ℚ) = uKP * (I.weight i : ℚ)), I.weight i) := by
          rw [← Finset.sum_union]
          · congr 1; ext i
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
            constructor
            · intro h; rcases lt_or_eq_of_le h with hlt | heq
              · exact Or.inl hlt
              · exact Or.inr heq.symm
            · rintro (hlt | heq)
              · exact le_of_lt hlt
              · exact le_of_eq heq.symm
          · rw [Finset.disjoint_left]
            intro i h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            linarith
        have hstrict := I.kpFillStrictStep_spec uKP x0 hx0
        set st1 := (stepRange 0 n 1 (I.kpFillStrictStep uKP) (x0, I.capacity)).val
        have hcap1_nonneg : 0 ≤ st1.2 := by linarith [hstrict.2, hw_gt, hlt_eq]
        have hcap1_le : st1.2 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦
            (I.profit i : ℚ) = uKP * (I.weight i : ℚ)), I.weight i := by
          linarith [hstrict.2, hw_ge, hle_eq, hsplit_le]
        have htie := I.kpFillTieStep_spec uKP st1.1 st1.2 hstrict.1 hstrict.2 hcap1_nonneg hcap1_le
        set x2 := (stepRange 0 n 1 (I.kpFillTieStep uKP) (st1.1, st1.2)).val.1
        let xℝ : Fin n → ℝ := fun i ↦ (x2.get i.val i.isLt : ℝ)
        have hx_bnd : ∀ i : Fin n, 0 ≤ xℝ i ∧ xℝ i ≤ 1 := fun i ↦ by
          dsimp only [xℝ]; exact ⟨by exact_mod_cast (htie.1 i).1, by exact_mod_cast (htie.1 i).2⟩
        have hxW_eq : I.lpWeight xℝ = (I.capacity : ℝ) := by
          have hsum := htie.2.2.2.1
          have hcast : ((∑ i : Fin n, (I.weight i : ℚ) * x2.get i.val i.isLt : ℚ) : ℝ) =
              I.lpWeight xℝ := by
            simp only [lpWeight_def, xℝ]
            clear hsum
            induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
            | empty => simp
            | insert a s ha ih => simp [Finset.sum_insert ha, ih]
          rw [← hcast, hsum]
          norm_cast
        have h1 : ∀ i : Fin n, (uKP : ℝ) * (I.weight i : ℝ) < (I.profit i : ℝ) → xℝ i = 1 :=
          fun i hi ↦ by
            have hq : uKP * (I.weight i : ℚ) < (I.profit i : ℚ) := by exact_mod_cast hi
            simp [xℝ, htie.2.1 i hq]
        have h0 : ∀ i : Fin n, (I.profit i : ℝ) < (uKP : ℝ) * (I.weight i : ℝ) → xℝ i = 0 :=
          fun i hi ↦ by
            have hq : (I.profit i : ℚ) < uKP * (I.weight i : ℚ) := by exact_mod_cast hi
            simp [xℝ, htie.2.2.1 i hq]
        have hfrac : (Finset.univ.filter fun i : Fin n ↦ 0 < xℝ i ∧ xℝ i < 1).card ≤ 1 := by
          convert htie.2.2.2.2 using 2
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, xℝ]
          constructor <;> rintro ⟨h1', h2'⟩ <;> exact ⟨by exact_mod_cast h1', by exact_mod_cast h2'⟩
        exact ⟨le_of_lt huKP_pos, hx_bnd, le_of_eq hxW_eq, fun _ ↦ hxW_eq, h1, h0, hfrac,
          lagrange_opt xℝ (uKP : ℝ) (by exact_mod_cast le_of_lt huKP_pos)
            hx_bnd (le_of_eq hxW_eq) (fun _ ↦ hxW_eq) h1 h0⟩

/-- Whenever `I.solveKPLPTimed` outputs a solution with a fractional variable, the capacity
constraint is tight (`I.lpWeight xℝ = I.capacity`). -/
theorem solveKPLPTimed_frac_one_tight :
    let res := I.solveKPLPTimed.val
    let xℝ : Fin n → ℝ := fun i ↦ (res.1.get i.val i.isLt : ℝ)
    (Finset.univ.filter fun i : Fin n ↦ 0 < xℝ i ∧ xℝ i < 1).card = 1 →
      I.lpWeight xℝ = (I.capacity : ℝ) := by
  dsimp only
  intro hcard
  have hspec := I.solveKPLPTimed_spec
  by_cases hu_pos : 0 < I.solveKPLPTimed.val.2
  · exact hspec.2.2.2.1 hu_pos
  · exfalso
    have hcs := I.kpCollectPosTimed_spec
    rcases hcv : I.kpCollectPosTimed.val with ⟨allPos, wPos⟩
    rw [hcv] at hcs
    dsimp only at hcs
    set x0 := (SizedArray.mkTimed n (0 : ℚ)).val
    have hx0 : ∀ i : Fin n, x0.get i.val i.isLt = 0 := fun i ↦
      SizedArray.get_mkTimed n (0 : ℚ) i.val i.isLt
    unfold solveKPLPTimed at hu_pos hcard
    simp only [Timed.bind_val, hcv] at hu_pos hcard
    by_cases hw_le : wPos ≤ I.capacity
    · simp only [hw_le, ↓reduceIte, Timed.map_val] at hcard
      have hx := I.kpFillAllPosStep_spec x0 hx0
      have hmt : (Finset.univ.filter fun i : Fin n ↦
          0 < ((stepRange 0 n 1 I.kpFillAllPosStep x0).val.get i.val i.isLt : ℝ) ∧
          ((stepRange 0 n 1 I.kpFillAllPosStep x0).val.get i.val i.isLt : ℝ) < 1) = ∅ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
          hx i]
        split_ifs <;> norm_num
      change (Finset.univ.filter fun i : Fin n ↦
          0 < ((stepRange 0 n 1 I.kpFillAllPosStep x0).val.get i.val i.isLt : ℝ) ∧
          ((stepRange 0 n 1 I.kpFillAllPosStep x0).val.get i.val i.isLt : ℝ) < 1).card = 1 at hcard
      rw [hmt, Finset.card_empty] at hcard
      omega
    · have hcap_lt : I.capacity < wPos := lt_of_not_ge hw_le
      have hwPos_pos : 0 < I.sumWeightList allPos := by
        have := I.capacity_pos; rw [← hcs.2.2.2]; omega
      cases hall_eq : allPos with
      | nil => rw [hall_eq] at hwPos_pos; simp [sumWeightList] at hwPos_pos
      | cons p₀ ps =>
          simp only [hw_le, ↓reduceIte] at hu_pos
          rw [hall_eq] at hu_pos
          dsimp only at hu_pos
          simp only [Timed.bind_val, Timed.map_val] at hu_pos
          rw [← hall_eq] at hu_pos
          have hcand_perm : allPos.Perm (KPSearchCand allPos 0 none) := by
            unfold KPSearchCand
            rw [List.filter_eq_self.mpr fun p hp ↦ by
              have hp_pos := (hcs.2.1 p hp).1
              have hw_pos := I.weight_pos p.1
              have hrat := (hcs.2.1 p hp).2
              simp only [decide_eq_true_eq, Bool.and_true, hrat]
              exact div_pos (by exact_mod_cast hp_pos) (by exact_mod_cast hw_pos)]
          have habove_mt : KPSearchAbove allPos none = [] := by simp [KPSearchAbove]
          have hsr := I.kpSearchRatioTimed_spec p₀ allPos allPos.length 0 none I.capacity allPos rfl
            le_rfl (fun _ h ↦ by simp at h) hcand_perm
            (by rw [habove_mt]; simp [sumWeightList]) I.capacity_pos
            (by rw [← hcs.2.2.2]; exact hcap_lt)
          exact hu_pos hsr.1

/-- If an LP-feasible vector `x` satisfies `(univ.filter (0 < x i < 1)).card ≤ 1` and whenever it
has a unique fractional variable `I.lpWeight x = I.capacity`, then `x` is a basic feasible solution
(`IsBasicLPFeasible`) of $\mathrm{LP_{Col}}$. -/
theorem isBasicLPFeasible_of_card_frac_le_one {x : Fin n → ℝ}
    (hfeas : I.IsLPFeasible x)
    (hfrac : (Finset.univ.filter fun i : Fin n ↦ 0 < x i ∧ x i < 1).card ≤ 1)
    (htight : (Finset.univ.filter fun i : Fin n ↦ 0 < x i ∧ x i < 1).card = 1 →
      I.lpWeight x = (I.capacity : ℝ)) :
    I.IsBasicLPFeasible x := by
  refine ⟨hfeas, ?_⟩
  rw [Submodule.eq_top_iff']
  intro y
  let F := Finset.univ.filter fun i : Fin n ↦ 0 < x i ∧ x i < 1
  have hF_le : F.card ≤ 1 := hfrac
  have hint : ∀ i : Fin n, i ∉ F → x i = 0 ∨ x i = 1 := by
    intro i hi
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_lt] at hi
    rcases eq_or_lt_of_le (hfeas.1 i).1 with h0 | hpos
    · exact Or.inl h0.symm
    · exact Or.inr (le_antisymm (hfeas.1 i).2 (hi hpos))
  have hei : ∀ i : Fin n, i ∉ F → Pi.single i (1 : ℝ) ∈ Submodule.span ℝ (I.activeNormalSet x) :=
    fun i hi ↦ Submodule.subset_span (Or.inl ⟨i, hint i hi, rfl⟩)
  by_cases hF : F.card = 0
  · have hmt : F = ∅ := Finset.card_eq_zero.mp hF
    have heq : y = ∑ i : Fin n, y i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    rw [heq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hei i (by simp [hmt]))
  · have hF1 : F.card = 1 := by omega
    obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp hF1
    have hw_active : (fun i : Fin n ↦ (I.weight i : ℝ)) ∈
        Submodule.span ℝ (I.activeNormalSet x) :=
      Submodule.subset_span (Or.inr (Or.inl ⟨htight hF1, rfl⟩))
    have hw_pos : (I.weight i₀ : ℝ) ≠ 0 := by exact_mod_cast (I.weight_pos i₀).ne'
    have hei₀ : Pi.single i₀ (1 : ℝ) ∈ Submodule.span ℝ (I.activeNormalSet x) := by
      have hdecomp : Pi.single i₀ (1 : ℝ) =
          (1 / (I.weight i₀ : ℝ)) •
            ((fun i : Fin n ↦ (I.weight i : ℝ)) -
              ∑ i ∈ Finset.univ.erase i₀, (I.weight i : ℝ) • Pi.single i (1 : ℝ)) := by
        ext j
        simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Finset.sum_apply, Pi.single_apply]
        by_cases hj : j = i₀
        · subst hj
          have hsum0 : ∑ i ∈ Finset.univ.erase j,
              (I.weight i : ℝ) * (if j = i then (1 : ℝ) else 0) = 0 :=
            Finset.sum_eq_zero fun i hi ↦ by
              have hne : j ≠ i := fun h ↦ (Finset.mem_erase.mp hi).1 h.symm
              simp [hne]
          simp only [↓reduceIte, hsum0, sub_zero, one_div_mul_cancel hw_pos]
        · have hmem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
          have hsum_j : ∑ i ∈ Finset.univ.erase i₀,
              (I.weight i : ℝ) * (if j = i then (1 : ℝ) else 0) = (I.weight j : ℝ) := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro i _ hne; simp [hne.symm]
            · intro h; exact absurd hmem h
          simp only [hj, ↓reduceIte, hsum_j, sub_self, mul_zero]
      rw [hdecomp]
      refine Submodule.smul_mem _ _
        (Submodule.sub_mem _ hw_active (Submodule.sum_mem _ fun i hi ↦ ?_))
      have hne : i ∉ F := by rw [hi₀]; simpa using (Finset.mem_erase.mp hi).1
      exact Submodule.smul_mem _ _ (hei i hne)
    have heq : y = ∑ i : Fin n, y i • Pi.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    rw [heq]
    refine Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ ?_
    by_cases hi : i = i₀
    · rw [hi]; exact hei₀
    · exact hei i (by rw [hi₀]; simp [hi])

end ColoredKnapsack

end Papers.arxiv_2609_17713
