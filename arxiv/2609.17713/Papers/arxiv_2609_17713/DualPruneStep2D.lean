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

public import Mathlib.Data.Rat.Cast.Order
public import Papers.arxiv_2609_17713.DualOracles2D

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Single-Step 2D Dual Prune-and-Search Halving (`solveDual2DStepTimed`)

Implements one iteration of Megiddo's deterministic $O(n)$ 2D prune-and-search algorithm,
eliminating at least a $1/16$ fraction of remaining hinge terms per iteration while adding at
most one linear cut to `Region2D`.
-/

public section

namespace Papers.arxiv_2609_17713

open Finset

/-! ### Line Geometry and Term Pruning Helpers -/

/-- Slope `-w / s` of the hinge boundary `v = (-w / s) * u + p / s` for `t = (p, w, s)`. -/
@[expose] def termSlope (t : ℚ × ℚ × ℚ) : ℚ := -t.2.1 / t.2.2

/-- Intercept `p / s` of the hinge boundary `v = (-w / s) * u + p / s` for `t = (p, w, s)`. -/
@[expose] def termIntercept (t : ℚ × ℚ × ℚ) : ℚ := t.1 / t.2.2

theorem term_val_sign_lo {t : ℚ × ℚ × ℚ} (hs : t.2.2 = 1 ∨ t.2.2 = -1) {u v : ℚ}
    (hv : v ≤ termSlope t * u + termIntercept t) :
    max 0 (t.1 - t.2.1 * u - t.2.2 * v) =
      if t.2.2 = 1 then t.1 - t.2.1 * u - t.2.2 * v else 0 := by
  rcases hs with h1 | h1
  · have : termSlope t * u + termIntercept t = t.1 - t.2.1 * u := by
      simp [termSlope, termIntercept, h1]; ring
    rw [this] at hv
    simp only [h1, ↓reduceIte, one_mul]
    exact max_eq_right (by linarith)
  · have : termSlope t * u + termIntercept t = t.2.1 * u - t.1 := by
      simp [termSlope, termIntercept, h1]; ring
    rw [this] at hv
    have hne : t.2.2 ≠ 1 := by rw [h1]; norm_num
    simp only [h1, neg_one_mul, sub_neg_eq_add]
    exact max_eq_left (by linarith)

theorem term_val_sign_hi {t : ℚ × ℚ × ℚ} (hs : t.2.2 = 1 ∨ t.2.2 = -1) {u v : ℚ}
    (hv : termSlope t * u + termIntercept t ≤ v) :
    max 0 (t.1 - t.2.1 * u - t.2.2 * v) =
      if t.2.2 = -1 then t.1 - t.2.1 * u - t.2.2 * v else 0 := by
  rcases hs with h1 | h1
  · have : termSlope t * u + termIntercept t = t.1 - t.2.1 * u := by
      simp [termSlope, termIntercept, h1]; ring
    rw [this] at hv
    have hne : t.2.2 ≠ -1 := by rw [h1]; norm_num
    simp only [h1, one_mul]
    exact max_eq_left (by linarith)
  · have : termSlope t * u + termIntercept t = t.2.1 * u - t.1 := by
      simp [termSlope, termIntercept, h1]; ring
    rw [this] at hv
    simp only [h1, ↓reduceIte, neg_one_mul, sub_neg_eq_add]
    exact max_eq_right (by linarith)

/-- Fold resolved hinge terms satisfying `pred` into `(cConst, cU, cV)` and return the remaining
unresolved terms in `≤ rem.length` steps. -/
@[expose] def pruneTermsTimed (pred : (ℚ × ℚ × ℚ) → Bool) (foldWhenOne : Bool) :
    ℚ → ℚ → ℚ → List (ℚ × ℚ × ℚ) → Timed (ℚ × ℚ × ℚ × List (ℚ × ℚ × ℚ))
  | cc, cu, cv, [] => Timed.pure (cc, cu, cv, [])
  | cc, cu, cv, t :: ts =>
      (pruneTermsTimed pred foldWhenOne cc cu cv ts).bind fun (cc', cu', cv', rem') ↦
        if pred t then
          let active := if foldWhenOne then decide (t.2.2 = 1) else decide (t.2.2 = -1)
          if active then
            Timed.pure (cc' + t.1, cu' - t.2.1, cv' - t.2.2, rem') |>.tick 1
          else
            Timed.pure (cc', cu', cv', rem') |>.tick 1
        else
          Timed.pure (cc', cu', cv', t :: rem') |>.tick 1

private lemma pruneTermsTimed_steps_le (pred : (ℚ × ℚ × ℚ) → Bool) (foldWhenOne : Bool)
    (cc cu cv : ℚ) :
    ∀ rem : List (ℚ × ℚ × ℚ), (pruneTermsTimed pred foldWhenOne cc cu cv rem).steps ≤ rem.length
  | [] => by simp [pruneTermsTimed]
  | t :: ts => by
      have ih := pruneTermsTimed_steps_le pred foldWhenOne cc cu cv ts
      simp only [pruneTermsTimed, Timed.bind_steps, List.length_cons]
      split_ifs <;> simp only [Timed.tick_steps, Timed.pure_steps] <;> omega

private lemma pruneTermsTimed_rem_eq (pred : (ℚ × ℚ × ℚ) → Bool) (foldWhenOne : Bool)
    (cc cu cv : ℚ) :
    ∀ rem : List (ℚ × ℚ × ℚ),
      (pruneTermsTimed pred foldWhenOne cc cu cv rem).val.2.2.2 =
        rem.filter (fun t ↦ !pred t)
  | [] => by simp [pruneTermsTimed]
  | t :: ts => by
      have ih := pruneTermsTimed_rem_eq pred foldWhenOne cc cu cv ts
      simp only [pruneTermsTimed, Timed.bind_val, List.filter_cons]
      by_cases hpt : pred t = true
      · simp only [hpt, ↓reduceIte, Bool.not_true, Bool.false_eq_true]
        split_ifs <;> simpa using ih
      · simp only [hpt, Bool.false_eq_true, ↓reduceIte, Bool.not_false, Timed.tick_val,
          Timed.pure_val]
        simpa using congrArg (t :: ·) ih

private lemma pruneTermsTimed_eval_eq (pred : (ℚ × ℚ × ℚ) → Bool) (foldWhenOne : Bool)
    (cc cu cv u v : ℚ) :
    ∀ rem : List (ℚ × ℚ × ℚ),
      (∀ t ∈ rem, t.2.2 = 1 ∨ t.2.2 = -1) →
      (∀ t ∈ rem, pred t = true →
        if foldWhenOne then v ≤ termSlope t * u + termIntercept t
        else termSlope t * u + termIntercept t ≤ v) →
      let res := (pruneTermsTimed pred foldWhenOne cc cu cv rem).val
      evalObj2D res.1 res.2.1 res.2.2.1 res.2.2.2 u v = evalObj2D cc cu cv rem u v
  | [], _, _ => rfl
  | t :: ts, hsign, hres => by
      have hts := pruneTermsTimed_eval_eq pred foldWhenOne cc cu cv u v ts
        (fun a ha ↦ hsign a (List.mem_cons_of_mem _ ha))
        (fun a ha hp ↦ hres a (List.mem_cons_of_mem _ ha) hp)
      have hst : t.2.2 = 1 ∨ t.2.2 = -1 := hsign t List.mem_cons_self
      simp only [pruneTermsTimed, Timed.bind_val]
      by_cases hpt : pred t = true
      · have hr := hres t List.mem_cons_self hpt
        simp only [hpt, ↓reduceIte]
        cases foldWhenOne
        · simp only [Bool.false_eq_true, ↓reduceIte] at hr ⊢
          have hmax := term_val_sign_hi hst hr
          by_cases hm : t.2.2 = -1
          · simp only [hm, decide_true, ↓reduceIte, Timed.tick_val, Timed.pure_val] at hmax ⊢
            simp only [evalObj2D_def, List.map_cons, List.sum_cons, hm, hmax] at hts ⊢
            linarith
          · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, Timed.tick_val,
              Timed.pure_val] at hmax ⊢
            simp only [evalObj2D_def, List.map_cons, List.sum_cons, hmax] at hts ⊢
            linarith
        · simp only [↓reduceIte] at hr ⊢
          have hmax := term_val_sign_lo hst hr
          by_cases hm : t.2.2 = 1
          · simp only [hm, decide_true, ↓reduceIte, Timed.tick_val, Timed.pure_val] at hmax ⊢
            simp only [evalObj2D_def, List.map_cons, List.sum_cons, hm, hmax] at hts ⊢
            linarith
          · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte, Timed.tick_val,
              Timed.pure_val] at hmax ⊢
            simp only [evalObj2D_def, List.map_cons, List.sum_cons, hmax] at hts ⊢
            linarith
      · simp only [hpt, Bool.false_eq_true, ↓reduceIte, Timed.tick_val, Timed.pure_val]
        simp only [evalObj2D_def, List.map_cons, List.sum_cons] at hts ⊢
        linarith

private lemma countP_le_of_sublist_filter {α : Type*} (p : α → Bool) :
    ∀ {sub l : List α}, List.Sublist sub l → (∀ x ∈ sub, p x = true) → sub.length ≤ l.countP p
  | _, _, List.Sublist.slnil, _ => by simp
  | sub, a :: l, List.Sublist.cons _ h, hall => by
      have ih := countP_le_of_sublist_filter p h hall
      simp only [List.countP_cons]; omega
  | a :: sub, _ :: l, List.Sublist.cons_cons _ h, hall => by
      have ha : p a = true := hall a List.mem_cons_self
      have ih := countP_le_of_sublist_filter p h (fun x hx ↦ hall x (List.mem_cons_of_mem _ hx))
      simp only [List.length_cons, List.countP_cons, ha, ↓reduceIte]
      omega

private lemma filter_not_length {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.filter (fun x ↦ !p x)).length + l.countP p = l.length
  | [] => by simp
  | a :: as => by
      have ih := filter_not_length p as
      simp only [List.filter_cons, List.countP_cons]
      cases hpa : p a <;> simp <;> omega

/-! ### Slope Partitioning and Pair Intersections -/

/-- Partition `rem` against `αStar` into `(ltA, eqA, gtA)` in `rem.length` steps. -/
@[expose] def partitionSlopeTimed (αStar : ℚ) :
    List (ℚ × ℚ × ℚ) → Timed (List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ) × List (ℚ × ℚ × ℚ))
  | [] => Timed.pure ([], [], [])
  | t :: ts =>
      (partitionSlopeTimed αStar ts).bind fun (ltA, eqA, gtA) ↦
        if termSlope t < αStar then Timed.pure (t :: ltA, eqA, gtA) |>.tick 1
        else if αStar < termSlope t then Timed.pure (ltA, eqA, t :: gtA) |>.tick 1
        else Timed.pure (ltA, t :: eqA, gtA) |>.tick 1

private lemma partitionSlopeTimed_steps_le (αStar : ℚ) :
    ∀ rem : List (ℚ × ℚ × ℚ), (partitionSlopeTimed αStar rem).steps ≤ rem.length
  | [] => by simp [partitionSlopeTimed]
  | t :: ts => by
      have ih := partitionSlopeTimed_steps_le αStar ts
      simp only [partitionSlopeTimed, Timed.bind_steps, List.length_cons]
      split_ifs <;> simp only [Timed.tick_steps, Timed.pure_steps] <;> omega

private lemma partitionSlopeTimed_spec (αStar : ℚ) :
    ∀ rem : List (ℚ × ℚ × ℚ),
      let res := (partitionSlopeTimed αStar rem).val
      res.1 = rem.filter (fun t ↦ decide (termSlope t < αStar)) ∧
      res.2.1 = rem.filter (fun t ↦ decide (termSlope t = αStar)) ∧
      res.2.2 = rem.filter (fun t ↦ decide (αStar < termSlope t))
  | [] => by simp [partitionSlopeTimed]
  | t :: ts => by
      have ih := partitionSlopeTimed_spec αStar ts
      simp only [partitionSlopeTimed, Timed.bind_val, List.filter_cons]
      by_cases hlt : termSlope t < αStar
      · have hne : ¬ termSlope t = αStar := ne_of_lt hlt
        have hngt : ¬ αStar < termSlope t := not_lt.mpr (le_of_lt hlt)
        simp [hlt, hne, hngt, ih.1, ih.2.1, ih.2.2]
      · by_cases hgt : αStar < termSlope t
        · have hne : ¬ termSlope t = αStar := ne_of_gt hgt
          simp [hlt, hgt, hne, ih.1, ih.2.1, ih.2.2]
        · have heq : termSlope t = αStar := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
          simp [heq, ih.1, ih.2.1, ih.2.2]

/-- A matched pair `(a, b)` with `termSlope a < αStar < termSlope b` together with its
intersection `(uInt, γInt)` in sheared `(u, v - αStar * u)` coordinates. -/
abbrev Pair2D := (ℚ × ℚ × ℚ) × (ℚ × ℚ × ℚ) × ℚ × ℚ

/-- Zip `ltA` and `gtA` into intersection records `(a, b, uInt, γInt)` in `≤ ltA.length`
steps. -/
@[expose] def zipPairsTimed (αStar : ℚ) :
    List (ℚ × ℚ × ℚ) → List (ℚ × ℚ × ℚ) → Timed (List Pair2D)
  | [], _ => Timed.pure []
  | _, [] => Timed.pure []
  | a :: as, b :: bs =>
      let sa := termSlope a; let ia := termIntercept a
      let sb := termSlope b; let ib := termIntercept b
      let uInt := (ia - ib) / (sb - sa)
      let γInt := sa * uInt + ia - αStar * uInt
      ((zipPairsTimed αStar as bs).map fun rest ↦ (a, b, uInt, γInt) :: rest).tick 1

private lemma zipPairsTimed_steps_le (αStar : ℚ) :
    ∀ as bs : List (ℚ × ℚ × ℚ), (zipPairsTimed αStar as bs).steps ≤ as.length
  | [], _ => by simp [zipPairsTimed]
  | _ :: _, [] => by simp [zipPairsTimed]
  | _ :: as, _ :: bs => by
      have ih := zipPairsTimed_steps_le αStar as bs
      simp only [zipPairsTimed, Timed.tick_steps, Timed.map_steps, List.length_cons]
      omega

private lemma zipPairsTimed_spec (αStar : ℚ) :
    ∀ as bs : List (ℚ × ℚ × ℚ),
      let ps := (zipPairsTimed αStar as bs).val
      ps.length = min as.length bs.length ∧
      List.Sublist (ps.map Prod.fst) as ∧
      List.Sublist (ps.map (fun p ↦ p.2.1)) bs ∧
      ∀ p ∈ ps, p.1 ∈ as ∧ p.2.1 ∈ bs ∧
        ((termSlope p.1 < αStar ∧ αStar < termSlope p.2.1) →
          termSlope p.1 * p.2.2.1 + termIntercept p.1 = αStar * p.2.2.1 + p.2.2.2 ∧
          termSlope p.2.1 * p.2.2.1 + termIntercept p.2.1 = αStar * p.2.2.1 + p.2.2.2)
  | [], _ => by simp [zipPairsTimed]
  | _ :: _, [] => by simp [zipPairsTimed]
  | a :: as, b :: bs => by
      have ih := zipPairsTimed_spec αStar as bs
      simp only [zipPairsTimed, Timed.tick_val, Timed.map_val, List.length_cons, List.map_cons]
      refine ⟨by omega, List.Sublist.cons_cons a ih.2.1, List.Sublist.cons_cons b ih.2.2.1,
        fun p hp ↦ ?_⟩
      rcases List.mem_cons.mp hp with rfl | hmem
      · refine ⟨List.mem_cons_self, List.mem_cons_self, fun ⟨ha, hb⟩ ↦ ?_⟩
        have hne : termSlope b - termSlope a ≠ 0 := sub_ne_zero.mpr (ne_of_gt (lt_trans ha hb))
        constructor
        · ring
        · dsimp only
          field_simp [hne]; ring
      · obtain ⟨h1, h2, h3⟩ := ih.2.2.2 p hmem
        exact ⟨List.mem_cons_of_mem _ h1, List.mem_cons_of_mem _ h2, h3⟩

/-- Step-counted list filter for `Pair2D` in `l.length` steps. -/
@[expose] def filterPairsTimed (pred : Pair2D → Bool) : List Pair2D → Timed (List Pair2D)
  | [] => Timed.pure []
  | p :: ps =>
      (filterPairsTimed pred ps).bind fun rest ↦
        if pred p then Timed.pure (p :: rest) |>.tick 1
        else Timed.pure rest |>.tick 1

private lemma filterPairsTimed_spec (pred : Pair2D → Bool) :
    ∀ l : List Pair2D,
      (filterPairsTimed pred l).steps ≤ l.length ∧
      (filterPairsTimed pred l).val = l.filter pred
  | [] => by simp [filterPairsTimed]
  | p :: ps => by
      have ih := filterPairsTimed_spec pred ps
      simp only [filterPairsTimed, Timed.bind_steps, Timed.bind_val, List.filter_cons,
        List.length_cons]
      by_cases h : pred p = true
      · simp only [h, ↓reduceIte, Timed.tick_steps, Timed.pure_steps, Timed.tick_val,
          Timed.pure_val]
        exact ⟨by omega, congrArg (p :: ·) ih.2⟩
      · simp only [h, Bool.false_eq_true, ↓reduceIte, Timed.tick_steps, Timed.pure_steps,
          Timed.tick_val, Timed.pure_val]
        exact ⟨by omega, ih.2⟩

/-! ### Single-Step Prune-and-Search & Base Cleanup -/

/-- Sentinel `(c, a, b)` term used as fallback element for `bfprtSelectTimed`. -/
@[expose] def dummyTerm : ℚ × ℚ × ℚ := (0, 1, 1)

/-- Sentinel `Pair2D` used as fallback element for `bfprtSelectTimed`. -/
@[expose] def dummyPair : Pair2D := (dummyTerm, dummyTerm, 0, 0)

/-- Execute one Megiddo 2D prune-and-search halving iteration (`16 ≤ rem.length`), returning
`(cConst', cU', cV', R', rem')` with `R'.cutsLo.length + R'.cutsHi.length ≤ R.cutsLo.length +
R.cutsHi.length + 1` and `rem'.length ≤ rem.length - max 1 (rem.length / 16)`. -/
@[expose] def solveDual2DStepTimed (cConst cU cV : ℚ) (R : Region2D)
    (rem : List (ℚ × ℚ × ℚ)) : Timed (ℚ × ℚ × ℚ × Region2D × List (ℚ × ℚ × ℚ)) :=
  (bfprtSelectTimed termSlope dummyTerm rem (rem.length / 2)).bind fun αTerm ↦
    let αStar := termSlope αTerm
    (partitionSlopeTimed αStar rem).bind fun (ltA, eqA, gtA) ↦
      if rem.length ≤ 4 * eqA.length then
        (bfprtSelectTimed termIntercept dummyTerm eqA (eqA.length / 2)).bind fun γTerm ↦
          let γMed := termIntercept γTerm
          (oracleLineTimed cConst cU cV R rem αStar γMed).bind fun vDir ↦
            if vDir then
              (R.addCutHiTimed (αStar, γMed)).bind fun R' ↦
                let pred := fun t : ℚ × ℚ × ℚ ↦
                  decide (termSlope t = αStar ∧ γMed ≤ termIntercept t)
                (pruneTermsTimed pred true cConst cU cV rem).map fun (cc', cu', cv', rem') ↦
                  (cc', cu', cv', R', rem')
            else
              (R.addCutLoTimed (αStar, γMed)).bind fun R' ↦
                let pred := fun t : ℚ × ℚ × ℚ ↦
                  decide (termSlope t = αStar ∧ termIntercept t ≤ γMed)
                (pruneTermsTimed pred false cConst cU cV rem).map fun (cc', cu', cv', rem') ↦
                  (cc', cu', cv', R', rem')
      else
        (zipPairsTimed αStar ltA gtA).bind fun pairs ↦
          (bfprtSelectTimed (fun p : Pair2D ↦ p.2.2.1) dummyPair pairs (pairs.length / 2)).bind
            fun uPair ↦
              let uMed := uPair.2.2.1
              (oracleVertTimed cConst cU cV R rem uMed).bind fun uDir ↦
                if uDir then
                  (R.tightenUHiTimed uMed).bind fun R1 ↦
                    (filterPairsTimed (fun p : Pair2D ↦ decide (uMed ≤ p.2.2.1)) pairs).bind
                      fun keptPairs ↦
                        (bfprtSelectTimed (fun p : Pair2D ↦ p.2.2.2) dummyPair keptPairs
                          (keptPairs.length / 2)).bind fun γPair ↦
                            let γMed := γPair.2.2.2
                            (oracleLineTimed cConst cU cV R1 rem αStar γMed).bind fun vDir ↦
                              if vDir then
                                (R1.addCutHiTimed (αStar, γMed)).bind fun R2 ↦
                                  let pred := fun t : ℚ × ℚ × ℚ ↦
                                    decide (termSlope t ≤ αStar ∧
                                      αStar * uMed + γMed ≤ termSlope t * uMed + termIntercept t)
                                  (pruneTermsTimed pred true cConst cU cV rem).map
                                    fun (cc', cu', cv', rem') ↦ (cc', cu', cv', R2, rem')
                              else
                                (R1.addCutLoTimed (αStar, γMed)).bind fun R2 ↦
                                  let pred := fun t : ℚ × ℚ × ℚ ↦
                                    decide (αStar ≤ termSlope t ∧
                                      termSlope t * uMed + termIntercept t ≤ αStar * uMed + γMed)
                                  (pruneTermsTimed pred false cConst cU cV rem).map
                                    fun (cc', cu', cv', rem') ↦ (cc', cu', cv', R2, rem')
                else
                  (R.tightenULoTimed uMed).bind fun R1 ↦
                    (filterPairsTimed (fun p : Pair2D ↦ decide (p.2.2.1 ≤ uMed)) pairs).bind
                      fun keptPairs ↦
                        (bfprtSelectTimed (fun p : Pair2D ↦ p.2.2.2) dummyPair keptPairs
                          (keptPairs.length / 2)).bind fun γPair ↦
                            let γMed := γPair.2.2.2
                            (oracleLineTimed cConst cU cV R1 rem αStar γMed).bind fun vDir ↦
                              if vDir then
                                (R1.addCutHiTimed (αStar, γMed)).bind fun R2 ↦
                                  let pred := fun t : ℚ × ℚ × ℚ ↦
                                    decide (αStar ≤ termSlope t ∧
                                      αStar * uMed + γMed ≤ termSlope t * uMed + termIntercept t)
                                  (pruneTermsTimed pred true cConst cU cV rem).map
                                    fun (cc', cu', cv', rem') ↦ (cc', cu', cv', R2, rem')
                              else
                                (R1.addCutLoTimed (αStar, γMed)).bind fun R2 ↦
                                  let pred := fun t : ℚ × ℚ × ℚ ↦
                                    decide (termSlope t ≤ αStar ∧
                                      termSlope t * uMed + termIntercept t ≤ αStar * uMed + γMed)
                                  (pruneTermsTimed pred false cConst cU cV rem).map
                                    fun (cc', cu', cv', rem') ↦ (cc', cu', cv', R2, rem')

theorem solveDual2DStepTimed_steps_le (cConst cU cV : ℚ) (R : Region2D)
    (rem : List (ℚ × ℚ × ℚ)) :
    (solveDual2DStepTimed cConst cU cV R rem).steps ≤
      12100 * rem.length + 7 * (R.cutsLo.length + R.cutsHi.length) + 60 := by
  dsimp only [solveDual2DStepTimed]
  simp only [Timed.bind_steps]
  set αStar := termSlope (bfprtSelectTimed termSlope dummyTerm rem (rem.length / 2)).val
  have h1 := bfprtSelectTimed_steps_le termSlope dummyTerm rem (rem.length / 2)
  have hpart := partitionSlopeTimed_steps_le αStar rem
  have hpspec := partitionSlopeTimed_spec αStar rem
  set ltA := (partitionSlopeTimed αStar rem).val.1
  set eqA := (partitionSlopeTimed αStar rem).val.2.1
  set gtA := (partitionSlopeTimed αStar rem).val.2.2
  have hle_lt : ltA.length ≤ rem.length := by
    dsimp only [ltA]; rw [hpspec.1]; exact List.length_filter_le _ _
  have hle_eq : eqA.length ≤ rem.length := by
    dsimp only [eqA]; rw [hpspec.2.1]; exact List.length_filter_le _ _
  have hle_gt : gtA.length ≤ rem.length := by
    dsimp only [gtA]; rw [hpspec.2.2]; exact List.length_filter_le _ _
  by_cases heq_big : rem.length ≤ 4 * eqA.length
  · simp only [heq_big, ↓reduceIte, Timed.bind_steps]
    set γMed := termIntercept (bfprtSelectTimed termIntercept dummyTerm eqA (eqA.length / 2)).val
    have h2 := bfprtSelectTimed_steps_le termIntercept dummyTerm eqA (eqA.length / 2)
    have h3 := oracleLineTimed_steps_le cConst cU cV R rem αStar γMed
    by_cases hv : (oracleLineTimed cConst cU cV R rem αStar γMed).val = true
    · simp only [hv, ↓reduceIte, Timed.bind_steps, Timed.map_steps]
      have h4' : (R.addCutHiTimed (αStar, γMed)).steps ≤ R.cutsLo.length := by
        simp [Region2D.addCutHiTimed_def, tightenWithHiCut_steps_le]
      have h5 := pruneTermsTimed_steps_le
        (fun t ↦ decide (termSlope t = αStar ∧ γMed ≤ termIntercept t)) true cConst cU cV rem
      omega
    · have hvf : (oracleLineTimed cConst cU cV R rem αStar γMed).val = false :=
        Bool.eq_false_of_ne_true hv
      simp only [hvf, Bool.false_eq_true, ↓reduceIte, Timed.bind_steps, Timed.map_steps]
      have h4' : (R.addCutLoTimed (αStar, γMed)).steps ≤ R.cutsHi.length := by
        simp [Region2D.addCutLoTimed_def, tightenWithLoCut_steps_le]
      have h5 := pruneTermsTimed_steps_le
        (fun t ↦ decide (termSlope t = αStar ∧ termIntercept t ≤ γMed)) false cConst cU cV rem
      omega
  · simp only [heq_big, ↓reduceIte, Timed.bind_steps]
    set pairs := (zipPairsTimed αStar ltA gtA).val
    have hz_st := zipPairsTimed_steps_le αStar ltA gtA
    have hz_len := (zipPairsTimed_spec αStar ltA gtA).1
    have hp_len : pairs.length ≤ rem.length := by
      dsimp only [pairs]; rw [hz_len]; omega
    have h2 := bfprtSelectTimed_steps_le (fun p : Pair2D ↦ p.2.2.1) dummyPair pairs
      (pairs.length / 2)
    set uMed := (bfprtSelectTimed (fun p : Pair2D ↦ p.2.2.1) dummyPair pairs
      (pairs.length / 2)).val.2.2.1
    have h3 := oracleVertTimed_steps_le cConst cU cV R rem uMed
    by_cases hu : (oracleVertTimed cConst cU cV R rem uMed).val = true
    · simp only [hu, ↓reduceIte, Timed.bind_steps]
      have h4 : (R.tightenUHiTimed uMed).steps = 1 := by simp [Region2D.tightenUHiTimed_def]
      set R1 := (R.tightenUHiTimed uMed).val
      have hR1_cuts : R1.cutsLo.length + R1.cutsHi.length = R.cutsLo.length + R.cutsHi.length := by
        simp [R1, Region2D.tightenUHiTimed_def]
      have hflt := filterPairsTimed_spec (fun p : Pair2D ↦ decide (uMed ≤ p.2.2.1)) pairs
      set keptPairs := (filterPairsTimed (fun p : Pair2D ↦ decide (uMed ≤ p.2.2.1)) pairs).val
      have hkept_len : keptPairs.length ≤ pairs.length := by
        rw [hflt.2]; exact List.length_filter_le _ _
      have h5 := bfprtSelectTimed_steps_le (fun p : Pair2D ↦ p.2.2.2) dummyPair keptPairs
        (keptPairs.length / 2)
      set γMed := (bfprtSelectTimed (fun p : Pair2D ↦ p.2.2.2) dummyPair keptPairs
        (keptPairs.length / 2)).val.2.2.2
      have h6 := oracleLineTimed_steps_le cConst cU cV R1 rem αStar γMed
      by_cases hv : (oracleLineTimed cConst cU cV R1 rem αStar γMed).val = true
      · simp only [hv, ↓reduceIte, Timed.bind_steps, Timed.map_steps]
        have h7 : (R1.addCutHiTimed (αStar, γMed)).steps ≤ R1.cutsLo.length := by
          simp [Region2D.addCutHiTimed_def, tightenWithHiCut_steps_le]
        have h8 := pruneTermsTimed_steps_le (fun t ↦ decide (termSlope t ≤ αStar ∧
          αStar * uMed + γMed ≤ termSlope t * uMed + termIntercept t)) true cConst cU cV rem
        omega
      · have hvf : (oracleLineTimed cConst cU cV R1 rem αStar γMed).val = false :=
          Bool.eq_false_of_ne_true hv
        simp only [hvf, Bool.false_eq_true, ↓reduceIte, Timed.bind_steps, Timed.map_steps]
        have h7 : (R1.addCutLoTimed (αStar, γMed)).steps ≤ R1.cutsHi.length := by
          simp [Region2D.addCutLoTimed_def, tightenWithLoCut_steps_le]
        have h8 := pruneTermsTimed_steps_le (fun t ↦ decide (αStar ≤ termSlope t ∧
          termSlope t * uMed + termIntercept t ≤ αStar * uMed + γMed)) false cConst cU cV rem
        omega
    · have huf : (oracleVertTimed cConst cU cV R rem uMed).val = false :=
        Bool.eq_false_of_ne_true hu
      simp only [huf, Bool.false_eq_true, ↓reduceIte, Timed.bind_steps]
      have h4 : (R.tightenULoTimed uMed).steps = 1 := by simp [Region2D.tightenULoTimed_def]
      set R1 := (R.tightenULoTimed uMed).val
      have hR1_cuts : R1.cutsLo.length + R1.cutsHi.length = R.cutsLo.length + R.cutsHi.length := by
        simp [R1, Region2D.tightenULoTimed_def]
      have hflt := filterPairsTimed_spec (fun p : Pair2D ↦ decide (p.2.2.1 ≤ uMed)) pairs
      set keptPairs := (filterPairsTimed (fun p : Pair2D ↦ decide (p.2.2.1 ≤ uMed)) pairs).val
      have hkept_len : keptPairs.length ≤ pairs.length := by
        rw [hflt.2]; exact List.length_filter_le _ _
      have h5 := bfprtSelectTimed_steps_le (fun p : Pair2D ↦ p.2.2.2) dummyPair keptPairs
        (keptPairs.length / 2)
      set γMed := (bfprtSelectTimed (fun p : Pair2D ↦ p.2.2.2) dummyPair keptPairs
        (keptPairs.length / 2)).val.2.2.2
      have h6 := oracleLineTimed_steps_le cConst cU cV R1 rem αStar γMed
      by_cases hv : (oracleLineTimed cConst cU cV R1 rem αStar γMed).val = true
      · simp only [hv, ↓reduceIte, Timed.bind_steps, Timed.map_steps]
        have h7 : (R1.addCutHiTimed (αStar, γMed)).steps ≤ R1.cutsLo.length := by
          simp [Region2D.addCutHiTimed_def, tightenWithHiCut_steps_le]
        have h8 := pruneTermsTimed_steps_le (fun t ↦ decide (αStar ≤ termSlope t ∧
          αStar * uMed + γMed ≤ termSlope t * uMed + termIntercept t)) true cConst cU cV rem
        omega
      · have hvf : (oracleLineTimed cConst cU cV R1 rem αStar γMed).val = false :=
          Bool.eq_false_of_ne_true hv
        simp only [hvf, Bool.false_eq_true, ↓reduceIte, Timed.bind_steps, Timed.map_steps]
        have h7 : (R1.addCutLoTimed (αStar, γMed)).steps ≤ R1.cutsHi.length := by
          simp [Region2D.addCutLoTimed_def, tightenWithLoCut_steps_le]
        have h8 := pruneTermsTimed_steps_le (fun t ↦ decide (termSlope t ≤ αStar ∧
          termSlope t * uMed + termIntercept t ≤ αStar * uMed + γMed)) false cConst cU cV rem
        omega

private lemma trichotomy_length (αStar : ℚ) :
    ∀ l : List (ℚ × ℚ × ℚ),
      (l.filter fun t ↦ decide (termSlope t < αStar)).length +
        (l.filter fun t ↦ decide (termSlope t = αStar)).length +
        (l.filter fun t ↦ decide (αStar < termSlope t)).length = l.length
  | [] => rfl
  | t :: ts => by
      have ih := trichotomy_length αStar ts
      simp only [List.filter_cons, List.length_cons]
      rcases lt_trichotomy (termSlope t) αStar with h | h | h
      · have h1 : ¬ termSlope t = αStar := ne_of_lt h
        have h2 : ¬ αStar < termSlope t := not_lt.mpr (le_of_lt h)
        simp [h, h1, h2]; omega
      · simp [h]; omega
      · have h1 : ¬ termSlope t < αStar := not_lt.mpr (le_of_lt h)
        have h2 : ¬ termSlope t = αStar := ne_of_gt h
        simp [h, h1, h2]; omega

private lemma countP_le_add_eq (αStar : ℚ) :
    ∀ l : List (ℚ × ℚ × ℚ),
      l.countP (fun t ↦ decide (termSlope t ≤ αStar)) =
        (l.filter fun t ↦ decide (termSlope t < αStar)).length +
        (l.filter fun t ↦ decide (termSlope t = αStar)).length
  | [] => rfl
  | t :: ts => by
      have ih := countP_le_add_eq αStar ts
      simp only [List.countP_cons, List.filter_cons]
      rcases lt_trichotomy (termSlope t) αStar with h | h | h
      · have hle : termSlope t ≤ αStar := le_of_lt h
        have h1 : ¬ termSlope t = αStar := ne_of_lt h
        simp [h, hle, h1]; omega
      · simp [h]; omega
      · have hnle : ¬ termSlope t ≤ αStar := not_le.mpr h
        have h1 : ¬ termSlope t < αStar := not_lt.mpr (le_of_lt h)
        have h2 : ¬ termSlope t = αStar := ne_of_gt h
        simp only [hnle, h1, h2, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact ih

private lemma length_filter_eq_countP {α : Type*} (p : α → Bool) :
    ∀ l : List α, (l.filter p).length = l.countP p
  | [] => rfl
  | a :: as => by
      have ih := length_filter_eq_countP p as
      simp only [List.filter_cons, List.countP_cons]
      cases p a <;> simp [ih]

theorem solveDual2DStepTimed_spec {cConst cU cV : ℚ} {R : Region2D} (hR : RegionValid R)
    {rem : List (ℚ × ℚ × ℚ)} (hlen : 16 ≤ rem.length)
    (hsign : ∀ t ∈ rem, t.2.2 = 1 ∨ t.2.2 = -1)
    (hbdd : ∃ lb : ℚ, ∀ u v : ℚ, R.InRegion u v → lb ≤ evalObj2D cConst cU cV rem u v) :
    let res := (solveDual2DStepTimed cConst cU cV R rem).val
    let cc' := res.1
    let cu' := res.2.1
    let cv' := res.2.2.1
    let R' := res.2.2.2.1
    let rem' := res.2.2.2.2
    RegionValid R' ∧
    R'.cutsLo.length + R'.cutsHi.length ≤ R.cutsLo.length + R.cutsHi.length + 1 ∧
    rem'.length ≤ rem.length - max 1 (rem.length / 16) ∧
    (∀ t ∈ rem', t.2.2 = 1 ∨ t.2.2 = -1) ∧
    (∀ u v : ℚ, R'.InRegion u v → R.InRegion u v ∧
      evalObj2D cc' cu' cv' rem' u v = evalObj2D cConst cU cV rem u v) ∧
    (∃ lb' : ℚ, ∀ u v : ℚ, R'.InRegion u v → lb' ≤ evalObj2D cc' cu' cv' rem' u v) ∧
    (∀ u v : ℚ, R.InRegion u v → ∃ u' v' : ℚ, R'.InRegion u' v' ∧
      evalObj2D cc' cu' cv' rem' u' v' ≤ evalObj2D cConst cU cV rem u v) := by
  dsimp only [solveDual2DStepTimed]
  simp only [Timed.bind_val]
  set αTerm := (bfprtSelectTimed termSlope dummyTerm rem (rem.length / 2)).val
  set αStar := termSlope αTerm
  have hpspec := partitionSlopeTimed_spec αStar rem
  set ltA := (partitionSlopeTimed αStar rem).val.1
  set eqA := (partitionSlopeTimed αStar rem).val.2.1
  set gtA := (partitionSlopeTimed αStar rem).val.2.2
  have htri : ltA.length + eqA.length + gtA.length = rem.length := by
    dsimp only [ltA, eqA, gtA]
    rw [hpspec.1, hpspec.2.1, hpspec.2.2]; exact trichotomy_length αStar rem
  have hlt_le : ltA.length ≤ rem.length / 2 := by
    have hrank := bfprtSelectTimed_rank termSlope dummyTerm (l := rem) (k := rem.length / 2)
      (by omega)
    dsimp only [ltA]
    rw [hpspec.1, length_filter_eq_countP]
    exact hrank.1
  have hgt_le : gtA.length ≤ rem.length / 2 := by
    have hrank := bfprtSelectTimed_rank termSlope dummyTerm (l := rem) (k := rem.length / 2)
      (by omega)
    have hle := countP_le_add_eq αStar rem
    rw [← hpspec.1, ← hpspec.2.1] at hle
    have : rem.length / 2 < ltA.length + eqA.length := by rw [← hle]; exact hrank.2
    omega
  by_cases heq_big : rem.length ≤ 4 * eqA.length
  · simp only [heq_big, ↓reduceIte, Timed.bind_val]
    have heq_pos : 0 < eqA.length := by omega
    set γTerm := (bfprtSelectTimed termIntercept dummyTerm eqA (eqA.length / 2)).val
    set γMed := termIntercept γTerm
    have hor := oracleLineTimed_spec hR hbdd αStar γMed
    by_cases hv : (oracleLineTimed cConst cU cV R rem αStar γMed).val = true
    · simp only [hv, ↓reduceIte, Timed.bind_val, Timed.map_val]
      obtain ⟨u₀, v₀, hu₀, hvu₀⟩ := hor.1 hv
      have hcut := R.addCutHiTimed_spec hR (αStar, γMed) ⟨u₀, v₀, hu₀, hvu₀⟩
      set R' := (R.addCutHiTimed (αStar, γMed)).val
      let pred := fun t : ℚ × ℚ × ℚ ↦ decide (termSlope t = αStar ∧ γMed ≤ termIntercept t)
      set pr := (pruneTermsTimed pred true cConst cU cV rem).val
      have hpr_rem : pr.2.2.2 = rem.filter (fun t ↦ !pred t) :=
        pruneTermsTimed_rem_eq pred true cConst cU cV rem
      have hR'_cuts : R'.cutsLo.length + R'.cutsHi.length =
          R.cutsLo.length + R.cutsHi.length + 1 := by
        simp [R', Region2D.addCutHiTimed_def, List.length_cons]; omega
      have hmem' : ∀ t ∈ pr.2.2.2, t ∈ rem := by
        intro t ht; rw [hpr_rem] at ht; exact (List.mem_filter.mp ht).1
      have hsub : List.Sublist (eqA.filter (fun t ↦ decide (γMed ≤ termIntercept t))) rem := by
        refine List.Sublist.trans (List.filter_sublist) ?_
        dsimp only [eqA]; rw [hpspec.2.1]; exact List.filter_sublist
      have hpred_sub : ∀ t ∈ eqA.filter (fun t ↦ decide (γMed ≤ termIntercept t)),
          pred t = true := by
        intro t ht
        obtain ⟨ht_eq, ht_ge⟩ := List.mem_filter.mp ht
        dsimp only [eqA] at ht_eq
        rw [hpspec.2.1] at ht_eq
        simp only [pred, decide_eq_true_eq]
        exact ⟨by simpa using (List.mem_filter.mp ht_eq).2, by simpa using ht_ge⟩
      have hcnt_sub := countP_le_of_sublist_filter pred hsub hpred_sub
      have hrank := bfprtSelectTimed_rank termIntercept dummyTerm (l := eqA)
        (k := eqA.length / 2) (by omega)
      have hrank1 : eqA.countP (fun t ↦ decide (termIntercept t < γMed)) ≤ eqA.length / 2 :=
        hrank.1
      have hflt_len : (eqA.filter (fun t ↦ decide (γMed ≤ termIntercept t))).length =
          eqA.length - eqA.countP (fun t ↦ decide (termIntercept t < γMed)) := by
        have h := filter_not_length (fun t ↦ decide (termIntercept t < γMed)) eqA
        have hfl : eqA.filter (fun t ↦ decide (γMed ≤ termIntercept t)) =
            eqA.filter (fun t ↦ !decide (termIntercept t < γMed)) := by
          refine List.filter_congr fun _ _ ↦ Bool.eq_iff_iff.mpr (by simp [not_lt])
        rw [hfl]; omega
      have hbig_cnt : max 1 (rem.length / 16) ≤ rem.countP pred := by
        have : max 1 (rem.length / 16) ≤ eqA.length - eqA.length / 2 := by omega
        omega
      have hlen_rem' : pr.2.2.2.length ≤ rem.length - max 1 (rem.length / 16) := by
        have hfn := filter_not_length pred rem
        rw [hpr_rem]; omega
      have heval : ∀ u v : ℚ, R'.InRegion u v →
          R.InRegion u v ∧ evalObj2D pr.1 pr.2.1 pr.2.2.1 pr.2.2.2 u v =
            evalObj2D cConst cU cV rem u v := by
        intro u v huv
        have huv' := (hcut.2.2 u v).mp huv
        refine ⟨huv'.1, pruneTermsTimed_eval_eq pred true cConst cU cV u v rem hsign ?_⟩
        intro t ht hp
        simp only [pred, decide_eq_true_eq] at hp
        simp only [↓reduceIte, hp.1]
        linarith [huv'.2]
      obtain ⟨lb, hlb⟩ := hbdd
      refine ⟨hcut.1, by omega, hlen_rem', fun t ht ↦ hsign t (hmem' t ht), heval,
        ⟨lb, fun u v huv ↦ by rw [(heval u v huv).2]; exact hlb u v (heval u v huv).1⟩,
        fun u v huv ↦ ?_⟩
      obtain ⟨u', v', huv', hv', hle⟩ := hor.2.2.1 hv u v huv
      have hu'R' : R'.InRegion u' v' := (hcut.2.2 u' v').mpr ⟨huv', hv'⟩
      exact ⟨u', v', hu'R', by rw [(heval u' v' hu'R').2]; exact hle⟩
    · have hv_f : (oracleLineTimed cConst cU cV R rem αStar γMed).val = false :=
        Bool.eq_false_of_ne_true hv
      simp only [hv_f, Bool.false_eq_true, ↓reduceIte, Timed.bind_val, Timed.map_val]
      obtain ⟨u₀, v₀, hu₀, hvu₀⟩ := hor.2.1 hv_f
      have hcut := R.addCutLoTimed_spec hR (αStar, γMed) ⟨u₀, v₀, hu₀, hvu₀⟩
      set R' := (R.addCutLoTimed (αStar, γMed)).val
      let pred := fun t : ℚ × ℚ × ℚ ↦ decide (termSlope t = αStar ∧ termIntercept t ≤ γMed)
      set pr := (pruneTermsTimed pred false cConst cU cV rem).val
      have hpr_rem : pr.2.2.2 = rem.filter (fun t ↦ !pred t) :=
        pruneTermsTimed_rem_eq pred false cConst cU cV rem
      have hR'_cuts : R'.cutsLo.length + R'.cutsHi.length =
          R.cutsLo.length + R.cutsHi.length + 1 := by
        simp [R', Region2D.addCutLoTimed_def, List.length_cons]; omega
      have hmem' : ∀ t ∈ pr.2.2.2, t ∈ rem := by
        intro t ht; rw [hpr_rem] at ht; exact (List.mem_filter.mp ht).1
      have hsub : List.Sublist (eqA.filter (fun t ↦ decide (termIntercept t ≤ γMed))) rem := by
        refine List.Sublist.trans (List.filter_sublist) ?_
        dsimp only [eqA]; rw [hpspec.2.1]; exact List.filter_sublist
      have hpred_sub : ∀ t ∈ eqA.filter (fun t ↦ decide (termIntercept t ≤ γMed)),
          pred t = true := by
        intro t ht
        obtain ⟨ht_eq, ht_le⟩ := List.mem_filter.mp ht
        dsimp only [eqA] at ht_eq
        rw [hpspec.2.1] at ht_eq
        simp only [pred, decide_eq_true_eq]
        exact ⟨by simpa using (List.mem_filter.mp ht_eq).2, by simpa using ht_le⟩
      have hcnt_sub := countP_le_of_sublist_filter pred hsub hpred_sub
      have hrank := bfprtSelectTimed_rank termIntercept dummyTerm (l := eqA)
        (k := eqA.length / 2) (by omega)
      have hflt_len : eqA.length / 2 + 1 ≤
          (eqA.filter (fun t ↦ decide (termIntercept t ≤ γMed))).length := by
        rw [length_filter_eq_countP]; exact hrank.2
      have hbig_cnt : max 1 (rem.length / 16) ≤ rem.countP pred := by omega
      have hlen_rem' : pr.2.2.2.length ≤ rem.length - max 1 (rem.length / 16) := by
        have hfn := filter_not_length pred rem
        rw [hpr_rem]; omega
      have heval : ∀ u v : ℚ, R'.InRegion u v →
          R.InRegion u v ∧ evalObj2D pr.1 pr.2.1 pr.2.2.1 pr.2.2.2 u v =
            evalObj2D cConst cU cV rem u v := by
        intro u v huv
        have huv' := (hcut.2.2 u v).mp huv
        refine ⟨huv'.1, pruneTermsTimed_eval_eq pred false cConst cU cV u v rem hsign ?_⟩
        intro t ht hp
        simp only [pred, decide_eq_true_eq] at hp
        simp only [Bool.false_eq_true, ↓reduceIte, hp.1]
        linarith [huv'.2]
      obtain ⟨lb, hlb⟩ := hbdd
      refine ⟨hcut.1, by omega, hlen_rem', fun t ht ↦ hsign t (hmem' t ht), heval,
        ⟨lb, fun u v huv ↦ by rw [(heval u v huv).2]; exact hlb u v (heval u v huv).1⟩,
        fun u v huv ↦ ?_⟩
      obtain ⟨u', v', huv', hv', hle⟩ := hor.2.2.2 hv_f u v huv
      have hu'R' : R'.InRegion u' v' := (hcut.2.2 u' v').mpr ⟨huv', hv'⟩
      exact ⟨u', v', hu'R', by rw [(heval u' v' hu'R').2]; exact hle⟩
  · simp only [heq_big, ↓reduceIte, Timed.bind_val]
    have hpair_spec := zipPairsTimed_spec αStar ltA gtA
    set pairs := (zipPairsTimed αStar ltA gtA).val
    have hpairs_lb : rem.length + 1 ≤ 4 * pairs.length := by
      have hp_eq : pairs.length = min ltA.length gtA.length := hpair_spec.1
      omega
    have hpairs_pos : 0 < pairs.length := by omega
    set uPair := (bfprtSelectTimed (fun p : Pair2D ↦ p.2.2.1) dummyPair pairs
      (pairs.length / 2)).val
    set uMed := uPair.2.2.1
    have horV := oracleVertTimed_spec hR hbdd uMed
    have hurank := bfprtSelectTimed_rank (fun p : Pair2D ↦ p.2.2.1) dummyPair
      (l := pairs) (k := pairs.length / 2) (by omega)
    by_cases hu : (oracleVertTimed cConst cU cV R rem uMed).val = true
    · simp only [hu, ↓reduceIte, Timed.bind_val]
      obtain ⟨u₀, v₀, hu₀, hle₀⟩ := horV.1 hu
      have hcut1 := R.tightenUHiTimed_spec hR uMed ⟨u₀, v₀, hu₀, hle₀⟩
      set R1 := (R.tightenUHiTimed uMed).val
      have hR1_cuts : R1.cutsLo.length + R1.cutsHi.length = R.cutsLo.length + R.cutsHi.length := by
        simp [R1, Region2D.tightenUHiTimed_def]
      have hbdd1 : ∃ lb' : ℚ, ∀ u v : ℚ, R1.InRegion u v → lb' ≤ evalObj2D cConst cU cV rem u v :=
        ⟨hbdd.choose, fun u v huv ↦ hbdd.choose_spec u v ((hcut1.2.2 u v).mp huv).1⟩
      have hflt := filterPairsTimed_spec (fun p : Pair2D ↦ decide (uMed ≤ p.2.2.1)) pairs
      set keptPairs := (filterPairsTimed (fun p : Pair2D ↦ decide (uMed ≤ p.2.2.1)) pairs).val
      have hkept_len : pairs.length ≤ 2 * keptPairs.length := by
        have hfl : keptPairs = pairs.filter (fun p ↦ !decide (p.2.2.1 < uMed)) := by
          rw [hflt.2]
          exact List.filter_congr fun _ _ ↦ Bool.eq_iff_iff.mpr (by simp [not_lt])
        have hfn := filter_not_length (fun p : Pair2D ↦ decide (p.2.2.1 < uMed)) pairs
        have hur1 : pairs.countP (fun p : Pair2D ↦ decide (p.2.2.1 < uMed)) ≤ pairs.length / 2 :=
          hurank.1
        rw [← hfl] at hfn
        omega
      have hkept_pos : 0 < keptPairs.length := by omega
      set γPair := (bfprtSelectTimed (fun p : Pair2D ↦ p.2.2.2) dummyPair keptPairs
        (keptPairs.length / 2)).val
      set γMed := γPair.2.2.2
      have hγrank := bfprtSelectTimed_rank (fun p : Pair2D ↦ p.2.2.2) dummyPair
        (l := keptPairs) (k := keptPairs.length / 2) (by omega)
      have horL := oracleLineTimed_spec hcut1.1 hbdd1 αStar γMed
      by_cases hv : (oracleLineTimed cConst cU cV R1 rem αStar γMed).val = true
      · simp only [hv, ↓reduceIte, Timed.bind_val, Timed.map_val]
        obtain ⟨u₁, v₁, hu₁, hle₁⟩ := horL.1 hv
        have hcut2 := R1.addCutHiTimed_spec hcut1.1 (αStar, γMed) ⟨u₁, v₁, hu₁, hle₁⟩
        set R2 := (R1.addCutHiTimed (αStar, γMed)).val
        have hR2_cuts : R2.cutsLo.length + R2.cutsHi.length ≤
            R.cutsLo.length + R.cutsHi.length + 1 := by
          simp only [R2, Region2D.addCutHiTimed_def, Timed.map_val, List.length_cons]; omega
        let pred := fun t : ℚ × ℚ × ℚ ↦
          decide (termSlope t ≤ αStar ∧ αStar * uMed + γMed ≤ termSlope t * uMed + termIntercept t)
        set pr := (pruneTermsTimed pred true cConst cU cV rem).val
        have hpr_rem : pr.2.2.2 = rem.filter (fun t ↦ !pred t) :=
          pruneTermsTimed_rem_eq pred true cConst cU cV rem
        have hmem' : ∀ t ∈ pr.2.2.2, t ∈ rem := by
          intro t ht; rw [hpr_rem] at ht; exact (List.mem_filter.mp ht).1
        let winPairs := keptPairs.filter (fun p : Pair2D ↦ decide (γMed ≤ p.2.2.2))
        have hwin_len : keptPairs.length ≤ 2 * winPairs.length := by
          have hfl : winPairs = keptPairs.filter (fun p ↦ !decide (p.2.2.2 < γMed)) := by
            dsimp only [winPairs]
            exact List.filter_congr fun _ _ ↦ Bool.eq_iff_iff.mpr (by simp [not_lt])
          have hfn := filter_not_length (fun p : Pair2D ↦ decide (p.2.2.2 < γMed)) keptPairs
          have hγ1 : keptPairs.countP (fun p : Pair2D ↦ decide (p.2.2.2 < γMed)) ≤
              keptPairs.length / 2 := hγrank.1
          rw [← hfl] at hfn
          omega
        have hwin_sub : List.Sublist (winPairs.map Prod.fst) rem := by
          dsimp only [winPairs]
          refine List.Sublist.trans (List.Sublist.map Prod.fst List.filter_sublist) ?_
          rw [hflt.2]
          refine List.Sublist.trans (List.Sublist.map Prod.fst List.filter_sublist) ?_
          refine List.Sublist.trans hpair_spec.2.1 ?_
          dsimp only [ltA]; rw [hpspec.1]; exact List.filter_sublist
        have hpred_sub : ∀ a ∈ winPairs.map Prod.fst, pred a = true := by
          intro a ha
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
          obtain ⟨hp_kept, hp_γ⟩ := List.mem_filter.mp hp
          rw [hflt.2] at hp_kept
          obtain ⟨hp_pairs, hp_u⟩ := List.mem_filter.mp hp_kept
          obtain ⟨hp_lt, hp_gt, hp_int⟩ := hpair_spec.2.2.2 p hp_pairs
          dsimp only [ltA] at hp_lt; rw [hpspec.1] at hp_lt
          dsimp only [gtA] at hp_gt; rw [hpspec.2.2] at hp_gt
          have hlt_a : termSlope p.1 < αStar := by simpa using (List.mem_filter.mp hp_lt).2
          have hgt_b : αStar < termSlope p.2.1 := by simpa using (List.mem_filter.mp hp_gt).2
          obtain ⟨heq_a, _⟩ := hp_int ⟨hlt_a, hgt_b⟩
          simp only [decide_eq_true_eq] at hp_u hp_γ
          simp only [pred, decide_eq_true_eq]
          refine ⟨le_of_lt hlt_a, ?_⟩
          nlinarith [sub_nonneg.mpr (le_of_lt hlt_a), sub_nonneg.mpr hp_u]
        have hcnt_sub := countP_le_of_sublist_filter pred hwin_sub hpred_sub
        have hbig_cnt : max 1 (rem.length / 16) ≤ rem.countP pred := by
          have : winPairs.length ≤ rem.countP pred := by simpa using hcnt_sub
          omega
        have hlen_rem' : pr.2.2.2.length ≤ rem.length - max 1 (rem.length / 16) := by
          have hfn := filter_not_length pred rem
          rw [hpr_rem]; omega
        have heval : ∀ u v : ℚ, R2.InRegion u v →
            R.InRegion u v ∧ evalObj2D pr.1 pr.2.1 pr.2.2.1 pr.2.2.2 u v =
              evalObj2D cConst cU cV rem u v := by
          intro u v huv
          have huv1 := (hcut2.2.2 u v).mp huv
          have huv0 := (hcut1.2.2 u v).mp huv1.1
          refine ⟨huv0.1, pruneTermsTimed_eval_eq pred true cConst cU cV u v rem hsign ?_⟩
          intro t ht hp
          simp only [pred, decide_eq_true_eq] at hp
          simp only [↓reduceIte]
          have h1 : αStar * u + γMed ≤ termSlope t * u + termIntercept t := by
            nlinarith [sub_nonneg.mpr hp.1, sub_nonneg.mpr huv0.2]
          linarith [huv1.2]
        obtain ⟨lb, hlb⟩ := hbdd
        refine ⟨hcut2.1, hR2_cuts, hlen_rem', fun t ht ↦ hsign t (hmem' t ht), heval,
          ⟨lb, fun u v huv ↦ by rw [(heval u v huv).2]; exact hlb u v (heval u v huv).1⟩,
          fun u v huv ↦ ?_⟩
        obtain ⟨u', v', huv1, hu'1, hle1⟩ := horV.2.2.1 hu u v huv
        have hu'R1 : R1.InRegion u' v' := (hcut1.2.2 u' v').mpr ⟨huv1, hu'1⟩
        obtain ⟨u'', v'', huv2, hv'2, hle2⟩ := horL.2.2.1 hv u' v' hu'R1
        have hu''R2 : R2.InRegion u'' v'' := (hcut2.2.2 u'' v'').mpr ⟨huv2, hv'2⟩
        exact ⟨u'', v'', hu''R2, by rw [(heval u'' v'' hu''R2).2]; exact le_trans hle2 hle1⟩
      · have hv_f : (oracleLineTimed cConst cU cV R1 rem αStar γMed).val = false :=
          Bool.eq_false_of_ne_true hv
        simp only [hv_f, Bool.false_eq_true, ↓reduceIte, Timed.bind_val, Timed.map_val]
        obtain ⟨u₁, v₁, hu₁, hle₁⟩ := horL.2.1 hv_f
        have hcut2 := R1.addCutLoTimed_spec hcut1.1 (αStar, γMed) ⟨u₁, v₁, hu₁, hle₁⟩
        set R2 := (R1.addCutLoTimed (αStar, γMed)).val
        have hR2_cuts : R2.cutsLo.length + R2.cutsHi.length ≤
            R.cutsLo.length + R.cutsHi.length + 1 := by
          simp only [R2, Region2D.addCutLoTimed_def, Timed.map_val, List.length_cons]; omega
        let pred := fun t : ℚ × ℚ × ℚ ↦
          decide (αStar ≤ termSlope t ∧ termSlope t * uMed + termIntercept t ≤ αStar * uMed + γMed)
        set pr := (pruneTermsTimed pred false cConst cU cV rem).val
        have hpr_rem : pr.2.2.2 = rem.filter (fun t ↦ !pred t) :=
          pruneTermsTimed_rem_eq pred false cConst cU cV rem
        have hmem' : ∀ t ∈ pr.2.2.2, t ∈ rem := by
          intro t ht; rw [hpr_rem] at ht; exact (List.mem_filter.mp ht).1
        let winPairs := keptPairs.filter (fun p : Pair2D ↦ decide (p.2.2.2 ≤ γMed))
        have hwin_len : keptPairs.length ≤ 2 * winPairs.length := by
          have h : keptPairs.length / 2 < winPairs.length := by
            dsimp only [winPairs]; rw [length_filter_eq_countP]; exact hγrank.2
          omega
        have hwin_sub : List.Sublist (winPairs.map (fun p ↦ p.2.1)) rem := by
          dsimp only [winPairs]
          refine List.Sublist.trans (List.Sublist.map _ List.filter_sublist) ?_
          rw [hflt.2]
          refine List.Sublist.trans (List.Sublist.map _ List.filter_sublist) ?_
          refine List.Sublist.trans hpair_spec.2.2.1 ?_
          dsimp only [gtA]; rw [hpspec.2.2]; exact List.filter_sublist
        have hpred_sub : ∀ b ∈ winPairs.map (fun p ↦ p.2.1), pred b = true := by
          intro b hb
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
          obtain ⟨hp_kept, hp_γ⟩ := List.mem_filter.mp hp
          rw [hflt.2] at hp_kept
          obtain ⟨hp_pairs, hp_u⟩ := List.mem_filter.mp hp_kept
          obtain ⟨hp_lt, hp_gt, hp_int⟩ := hpair_spec.2.2.2 p hp_pairs
          dsimp only [ltA] at hp_lt; rw [hpspec.1] at hp_lt
          dsimp only [gtA] at hp_gt; rw [hpspec.2.2] at hp_gt
          have hlt_a : termSlope p.1 < αStar := by simpa using (List.mem_filter.mp hp_lt).2
          have hgt_b : αStar < termSlope p.2.1 := by simpa using (List.mem_filter.mp hp_gt).2
          obtain ⟨_, heq_b⟩ := hp_int ⟨hlt_a, hgt_b⟩
          simp only [decide_eq_true_eq] at hp_u hp_γ
          simp only [pred, decide_eq_true_eq]
          refine ⟨le_of_lt hgt_b, ?_⟩
          nlinarith [sub_nonneg.mpr (le_of_lt hgt_b), sub_nonneg.mpr hp_u]
        have hcnt_sub := countP_le_of_sublist_filter pred hwin_sub hpred_sub
        have hbig_cnt : max 1 (rem.length / 16) ≤ rem.countP pred := by
          have : winPairs.length ≤ rem.countP pred := by simpa using hcnt_sub
          omega
        have hlen_rem' : pr.2.2.2.length ≤ rem.length - max 1 (rem.length / 16) := by
          have hfn := filter_not_length pred rem
          rw [hpr_rem]; omega
        have heval : ∀ u v : ℚ, R2.InRegion u v →
            R.InRegion u v ∧ evalObj2D pr.1 pr.2.1 pr.2.2.1 pr.2.2.2 u v =
              evalObj2D cConst cU cV rem u v := by
          intro u v huv
          have huv1 := (hcut2.2.2 u v).mp huv
          have huv0 := (hcut1.2.2 u v).mp huv1.1
          refine ⟨huv0.1, pruneTermsTimed_eval_eq pred false cConst cU cV u v rem hsign ?_⟩
          intro t ht hp
          simp only [pred, decide_eq_true_eq] at hp
          simp only [Bool.false_eq_true, ↓reduceIte]
          have h1 : termSlope t * u + termIntercept t ≤ αStar * u + γMed := by
            nlinarith [sub_nonneg.mpr hp.1, sub_nonneg.mpr huv0.2]
          linarith [huv1.2]
        obtain ⟨lb, hlb⟩ := hbdd
        refine ⟨hcut2.1, hR2_cuts, hlen_rem', fun t ht ↦ hsign t (hmem' t ht), heval,
          ⟨lb, fun u v huv ↦ by rw [(heval u v huv).2]; exact hlb u v (heval u v huv).1⟩,
          fun u v huv ↦ ?_⟩
        obtain ⟨u', v', huv1, hu'1, hle1⟩ := horV.2.2.1 hu u v huv
        have hu'R1 : R1.InRegion u' v' := (hcut1.2.2 u' v').mpr ⟨huv1, hu'1⟩
        obtain ⟨u'', v'', huv2, hv'2, hle2⟩ := horL.2.2.2 hv_f u' v' hu'R1
        have hu''R2 : R2.InRegion u'' v'' := (hcut2.2.2 u'' v'').mpr ⟨huv2, hv'2⟩
        exact ⟨u'', v'', hu''R2, by rw [(heval u'' v'' hu''R2).2]; exact le_trans hle2 hle1⟩
    · have hu_f : (oracleVertTimed cConst cU cV R rem uMed).val = false :=
        Bool.eq_false_of_ne_true hu
      simp only [hu_f, Bool.false_eq_true, ↓reduceIte, Timed.bind_val]
      obtain ⟨u₀, v₀, hu₀, hle₀⟩ := horV.2.1 hu_f
      have hcut1 := R.tightenULoTimed_spec hR uMed ⟨u₀, v₀, hu₀, hle₀⟩
      set R1 := (R.tightenULoTimed uMed).val
      have hR1_cuts : R1.cutsLo.length + R1.cutsHi.length = R.cutsLo.length + R.cutsHi.length := by
        simp [R1, Region2D.tightenULoTimed_def]
      have hbdd1 : ∃ lb' : ℚ, ∀ u v : ℚ, R1.InRegion u v → lb' ≤ evalObj2D cConst cU cV rem u v :=
        ⟨hbdd.choose, fun u v huv ↦ hbdd.choose_spec u v ((hcut1.2.2 u v).mp huv).1⟩
      have hflt := filterPairsTimed_spec (fun p : Pair2D ↦ decide (p.2.2.1 ≤ uMed)) pairs
      set keptPairs := (filterPairsTimed (fun p : Pair2D ↦ decide (p.2.2.1 ≤ uMed)) pairs).val
      have hkept_len : pairs.length ≤ 2 * keptPairs.length := by
        have h : pairs.length / 2 < keptPairs.length := by
          rw [hflt.2, length_filter_eq_countP]; exact hurank.2
        omega
      have hkept_pos : 0 < keptPairs.length := by omega
      set γPair := (bfprtSelectTimed (fun p : Pair2D ↦ p.2.2.2) dummyPair keptPairs
        (keptPairs.length / 2)).val
      set γMed := γPair.2.2.2
      have hγrank := bfprtSelectTimed_rank (fun p : Pair2D ↦ p.2.2.2) dummyPair
        (l := keptPairs) (k := keptPairs.length / 2) (by omega)
      have horL := oracleLineTimed_spec hcut1.1 hbdd1 αStar γMed
      by_cases hv : (oracleLineTimed cConst cU cV R1 rem αStar γMed).val = true
      · simp only [hv, ↓reduceIte, Timed.bind_val, Timed.map_val]
        obtain ⟨u₁, v₁, hu₁, hle₁⟩ := horL.1 hv
        have hcut2 := R1.addCutHiTimed_spec hcut1.1 (αStar, γMed) ⟨u₁, v₁, hu₁, hle₁⟩
        set R2 := (R1.addCutHiTimed (αStar, γMed)).val
        have hR2_cuts : R2.cutsLo.length + R2.cutsHi.length ≤
            R.cutsLo.length + R.cutsHi.length + 1 := by
          simp only [R2, Region2D.addCutHiTimed_def, Timed.map_val, List.length_cons]; omega
        let pred := fun t : ℚ × ℚ × ℚ ↦
          decide (αStar ≤ termSlope t ∧ αStar * uMed + γMed ≤ termSlope t * uMed + termIntercept t)
        set pr := (pruneTermsTimed pred true cConst cU cV rem).val
        have hpr_rem : pr.2.2.2 = rem.filter (fun t ↦ !pred t) :=
          pruneTermsTimed_rem_eq pred true cConst cU cV rem
        have hmem' : ∀ t ∈ pr.2.2.2, t ∈ rem := by
          intro t ht; rw [hpr_rem] at ht; exact (List.mem_filter.mp ht).1
        let winPairs := keptPairs.filter (fun p : Pair2D ↦ decide (γMed ≤ p.2.2.2))
        have hwin_len : keptPairs.length ≤ 2 * winPairs.length := by
          have hfl : winPairs = keptPairs.filter (fun p ↦ !decide (p.2.2.2 < γMed)) := by
            dsimp only [winPairs]
            exact List.filter_congr fun _ _ ↦ Bool.eq_iff_iff.mpr (by simp [not_lt])
          have hfn := filter_not_length (fun p : Pair2D ↦ decide (p.2.2.2 < γMed)) keptPairs
          have hγ1 : keptPairs.countP (fun p : Pair2D ↦ decide (p.2.2.2 < γMed)) ≤
              keptPairs.length / 2 := hγrank.1
          rw [← hfl] at hfn
          omega
        have hwin_sub : List.Sublist (winPairs.map (fun p ↦ p.2.1)) rem := by
          dsimp only [winPairs]
          refine List.Sublist.trans (List.Sublist.map _ List.filter_sublist) ?_
          rw [hflt.2]
          refine List.Sublist.trans (List.Sublist.map _ List.filter_sublist) ?_
          refine List.Sublist.trans hpair_spec.2.2.1 ?_
          dsimp only [gtA]; rw [hpspec.2.2]; exact List.filter_sublist
        have hpred_sub : ∀ b ∈ winPairs.map (fun p ↦ p.2.1), pred b = true := by
          intro b hb
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hb
          obtain ⟨hp_kept, hp_γ⟩ := List.mem_filter.mp hp
          rw [hflt.2] at hp_kept
          obtain ⟨hp_pairs, hp_u⟩ := List.mem_filter.mp hp_kept
          obtain ⟨hp_lt, hp_gt, hp_int⟩ := hpair_spec.2.2.2 p hp_pairs
          dsimp only [ltA] at hp_lt; rw [hpspec.1] at hp_lt
          dsimp only [gtA] at hp_gt; rw [hpspec.2.2] at hp_gt
          have hlt_a : termSlope p.1 < αStar := by simpa using (List.mem_filter.mp hp_lt).2
          have hgt_b : αStar < termSlope p.2.1 := by simpa using (List.mem_filter.mp hp_gt).2
          obtain ⟨_, heq_b⟩ := hp_int ⟨hlt_a, hgt_b⟩
          simp only [decide_eq_true_eq] at hp_u hp_γ
          simp only [pred, decide_eq_true_eq]
          refine ⟨le_of_lt hgt_b, ?_⟩
          nlinarith [sub_nonneg.mpr (le_of_lt hgt_b), sub_nonneg.mpr hp_u]
        have hcnt_sub := countP_le_of_sublist_filter pred hwin_sub hpred_sub
        have hbig_cnt : max 1 (rem.length / 16) ≤ rem.countP pred := by
          have : winPairs.length ≤ rem.countP pred := by simpa using hcnt_sub
          omega
        have hlen_rem' : pr.2.2.2.length ≤ rem.length - max 1 (rem.length / 16) := by
          have hfn := filter_not_length pred rem
          rw [hpr_rem]; omega
        have heval : ∀ u v : ℚ, R2.InRegion u v →
            R.InRegion u v ∧ evalObj2D pr.1 pr.2.1 pr.2.2.1 pr.2.2.2 u v =
              evalObj2D cConst cU cV rem u v := by
          intro u v huv
          have huv1 := (hcut2.2.2 u v).mp huv
          have huv0 := (hcut1.2.2 u v).mp huv1.1
          refine ⟨huv0.1, pruneTermsTimed_eval_eq pred true cConst cU cV u v rem hsign ?_⟩
          intro t ht hp
          simp only [pred, decide_eq_true_eq] at hp
          simp only [↓reduceIte]
          have h1 : αStar * u + γMed ≤ termSlope t * u + termIntercept t := by
            nlinarith [sub_nonneg.mpr hp.1, sub_nonneg.mpr huv0.2]
          linarith [huv1.2]
        obtain ⟨lb, hlb⟩ := hbdd
        refine ⟨hcut2.1, hR2_cuts, hlen_rem', fun t ht ↦ hsign t (hmem' t ht), heval,
          ⟨lb, fun u v huv ↦ by rw [(heval u v huv).2]; exact hlb u v (heval u v huv).1⟩,
          fun u v huv ↦ ?_⟩
        obtain ⟨u', v', huv1, hu'1, hle1⟩ := horV.2.2.2 hu_f u v huv
        have hu'R1 : R1.InRegion u' v' := (hcut1.2.2 u' v').mpr ⟨huv1, hu'1⟩
        obtain ⟨u'', v'', huv2, hv'2, hle2⟩ := horL.2.2.1 hv u' v' hu'R1
        have hu''R2 : R2.InRegion u'' v'' := (hcut2.2.2 u'' v'').mpr ⟨huv2, hv'2⟩
        exact ⟨u'', v'', hu''R2, by rw [(heval u'' v'' hu''R2).2]; exact le_trans hle2 hle1⟩
      · have hv_f : (oracleLineTimed cConst cU cV R1 rem αStar γMed).val = false :=
          Bool.eq_false_of_ne_true hv
        simp only [hv_f, Bool.false_eq_true, ↓reduceIte, Timed.bind_val, Timed.map_val]
        obtain ⟨u₁, v₁, hu₁, hle₁⟩ := horL.2.1 hv_f
        have hcut2 := R1.addCutLoTimed_spec hcut1.1 (αStar, γMed) ⟨u₁, v₁, hu₁, hle₁⟩
        set R2 := (R1.addCutLoTimed (αStar, γMed)).val
        have hR2_cuts : R2.cutsLo.length + R2.cutsHi.length ≤
            R.cutsLo.length + R.cutsHi.length + 1 := by
          simp only [R2, Region2D.addCutLoTimed_def, Timed.map_val, List.length_cons]; omega
        let pred := fun t : ℚ × ℚ × ℚ ↦
          decide (termSlope t ≤ αStar ∧ termSlope t * uMed + termIntercept t ≤ αStar * uMed + γMed)
        set pr := (pruneTermsTimed pred false cConst cU cV rem).val
        have hpr_rem : pr.2.2.2 = rem.filter (fun t ↦ !pred t) :=
          pruneTermsTimed_rem_eq pred false cConst cU cV rem
        have hmem' : ∀ t ∈ pr.2.2.2, t ∈ rem := by
          intro t ht; rw [hpr_rem] at ht; exact (List.mem_filter.mp ht).1
        let winPairs := keptPairs.filter (fun p : Pair2D ↦ decide (p.2.2.2 ≤ γMed))
        have hwin_len : keptPairs.length ≤ 2 * winPairs.length := by
          have h : keptPairs.length / 2 < winPairs.length := by
            dsimp only [winPairs]; rw [length_filter_eq_countP]; exact hγrank.2
          omega
        have hwin_sub : List.Sublist (winPairs.map Prod.fst) rem := by
          dsimp only [winPairs]
          refine List.Sublist.trans (List.Sublist.map Prod.fst List.filter_sublist) ?_
          rw [hflt.2]
          refine List.Sublist.trans (List.Sublist.map Prod.fst List.filter_sublist) ?_
          refine List.Sublist.trans hpair_spec.2.1 ?_
          dsimp only [ltA]; rw [hpspec.1]; exact List.filter_sublist
        have hpred_sub : ∀ a ∈ winPairs.map Prod.fst, pred a = true := by
          intro a ha
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ha
          obtain ⟨hp_kept, hp_γ⟩ := List.mem_filter.mp hp
          rw [hflt.2] at hp_kept
          obtain ⟨hp_pairs, hp_u⟩ := List.mem_filter.mp hp_kept
          obtain ⟨hp_lt, hp_gt, hp_int⟩ := hpair_spec.2.2.2 p hp_pairs
          dsimp only [ltA] at hp_lt; rw [hpspec.1] at hp_lt
          dsimp only [gtA] at hp_gt; rw [hpspec.2.2] at hp_gt
          have hlt_a : termSlope p.1 < αStar := by simpa using (List.mem_filter.mp hp_lt).2
          have hgt_b : αStar < termSlope p.2.1 := by simpa using (List.mem_filter.mp hp_gt).2
          obtain ⟨heq_a, _⟩ := hp_int ⟨hlt_a, hgt_b⟩
          simp only [decide_eq_true_eq] at hp_u hp_γ
          simp only [pred, decide_eq_true_eq]
          refine ⟨le_of_lt hlt_a, ?_⟩
          nlinarith [sub_nonneg.mpr (le_of_lt hlt_a), sub_nonneg.mpr hp_u]
        have hcnt_sub := countP_le_of_sublist_filter pred hwin_sub hpred_sub
        have hbig_cnt : max 1 (rem.length / 16) ≤ rem.countP pred := by
          have : winPairs.length ≤ rem.countP pred := by simpa using hcnt_sub
          omega
        have hlen_rem' : pr.2.2.2.length ≤ rem.length - max 1 (rem.length / 16) := by
          have hfn := filter_not_length pred rem
          rw [hpr_rem]; omega
        have heval : ∀ u v : ℚ, R2.InRegion u v →
            R.InRegion u v ∧ evalObj2D pr.1 pr.2.1 pr.2.2.1 pr.2.2.2 u v =
              evalObj2D cConst cU cV rem u v := by
          intro u v huv
          have huv1 := (hcut2.2.2 u v).mp huv
          have huv0 := (hcut1.2.2 u v).mp huv1.1
          refine ⟨huv0.1, pruneTermsTimed_eval_eq pred false cConst cU cV u v rem hsign ?_⟩
          intro t ht hp
          simp only [pred, decide_eq_true_eq] at hp
          simp only [Bool.false_eq_true, ↓reduceIte]
          have h1 : termSlope t * u + termIntercept t ≤ αStar * u + γMed := by
            nlinarith [sub_nonneg.mpr hp.1, sub_nonneg.mpr huv0.2]
          linarith [huv1.2]
        obtain ⟨lb, hlb⟩ := hbdd
        refine ⟨hcut2.1, hR2_cuts, hlen_rem', fun t ht ↦ hsign t (hmem' t ht), heval,
          ⟨lb, fun u v huv ↦ by rw [(heval u v huv).2]; exact hlb u v (heval u v huv).1⟩,
          fun u v huv ↦ ?_⟩
        obtain ⟨u', v', huv1, hu'1, hle1⟩ := horV.2.2.2 hu_f u v huv
        have hu'R1 : R1.InRegion u' v' := (hcut1.2.2 u' v').mpr ⟨huv1, hu'1⟩
        obtain ⟨u'', v'', huv2, hv'2, hle2⟩ := horL.2.2.2 hv_f u' v' hu'R1
        have hu''R2 : R2.InRegion u'' v'' := (hcut2.2.2 u'' v'').mpr ⟨huv2, hv'2⟩
        exact ⟨u'', v'', hu''R2, by rw [(heval u'' v'' hu''R2).2]; exact le_trans hle2 hle1⟩

end Papers.arxiv_2609_17713
