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

public import Papers.arxiv_2609_17713.DualQ
public import Papers.arxiv_2609_17713.StepModel
public import Papers.arxiv_2609_17713.LinearSelect

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time 1D Convex Piecewise-Linear Minimization on `DualQ`

This module provides `min1DLexTimed`, an $O(|\text{terms}|)$ deterministic minimizer of
$c x + \sum_{(\alpha, \beta)} \max(0, \alpha - \beta x)$ over an interval `[lo, hi]` in `DualQ`
via `bfprtSelectTimed` median-slope pruning.
-/

public section

namespace Papers.arxiv_2609_17713

/-! ### Linear-Time 1D Convex Piecewise-Linear Minimization on `DualQ` -/

/-- Partition breakpoints `bps` around `piv : DualQ` and accumulate weights of `< piv`, `= piv`,
and `> piv` in `O(bps.length)` steps. -/
@[expose] def partitionBpsTimed (piv : DualQ) :
    List (DualQ × ℚ) → Timed (List (DualQ × ℚ) × List (DualQ × ℚ) × List (DualQ × ℚ) × ℚ × ℚ)
  | [] => Timed.pure ([], [], [], 0, 0)
  | p :: ps =>
      (partitionBpsTimed piv ps).bind fun (ltL, eqL, gtL, wL, wE) ↦
        if p.1 < piv then (Timed.pure (p :: ltL, eqL, gtL, wL + p.2, wE)).tick 1
        else if piv < p.1 then (Timed.pure (ltL, eqL, p :: gtL, wL, wE)).tick 1
        else (Timed.pure (ltL, p :: eqL, gtL, wL, wE + p.2)).tick 1

theorem partitionBpsTimed_steps (piv : DualQ) :
    ∀ bps : List (DualQ × ℚ), (partitionBpsTimed piv bps).steps = bps.length
  | [] => by simp [partitionBpsTimed]
  | _ :: ps => by
      have ih := partitionBpsTimed_steps piv ps
      unfold partitionBpsTimed
      simp only [Timed.bind_steps, List.length_cons]
      split_ifs <;> simp only [Timed.tick_steps, Timed.pure_steps] <;> omega

/-- Sum of positive breakpoint weights in `l`. -/
@[expose] def sumW (l : List (DualQ × ℚ)) : ℚ := (l.map Prod.snd).sum

theorem sumW_def (l : List (DualQ × ℚ)) : sumW l = (l.map Prod.snd).sum := rfl

theorem partitionBpsTimed_spec (piv : DualQ) :
    ∀ bps : List (DualQ × ℚ),
      let (ltL, eqL, gtL, wL, wE) := (partitionBpsTimed piv bps).val
      (ltL ++ eqL ++ gtL).Perm bps ∧
      wL = sumW ltL ∧ wE = sumW eqL ∧
      (∀ p ∈ ltL, p.1 < piv) ∧ (∀ p ∈ eqL, p.1 = piv) ∧ (∀ p ∈ gtL, piv < p.1) := by
  intro bps
  induction bps with
  | nil => simp [partitionBpsTimed, sumW]
  | cons p ps ih =>
      unfold partitionBpsTimed
      simp only [Timed.bind_val]
      rcases h : (partitionBpsTimed piv ps).val with ⟨ltL, eqL, gtL, wL, wE⟩
      rw [h] at ih
      rcases ih with ⟨hperm, hwL, hwE, hlt, heq, hgt⟩
      by_cases h1 : p.1 < piv
      · simp only [h1, ↓reduceIte, Timed.tick_val, Timed.pure_val, List.cons_append,
          List.mem_cons]
        refine ⟨hperm.cons p, ?_, hwE, ?_, heq, hgt⟩
        · rw [hwL]; simp only [sumW, List.map_cons, List.sum_cons]; ring
        · rintro q (rfl | hq)
          · exact h1
          · exact hlt q hq
      · by_cases h2 : piv < p.1
        · simp only [h1, h2, ↓reduceIte, Timed.tick_val, Timed.pure_val, List.mem_cons]
          have hp : (ltL ++ eqL ++ p :: gtL).Perm (p :: (ltL ++ eqL ++ gtL)) := by
            simpa [List.append_assoc] using
              List.perm_middle (a := p) (l₁ := ltL ++ eqL) (l₂ := gtL)
          refine ⟨hp.trans (hperm.cons p), hwL, hwE, hlt, heq, ?_⟩
          rintro q (rfl | hq)
          · exact h2
          · exact hgt q hq
        · have heqp : p.1 = piv := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)
          simp only [h1, h2, ↓reduceIte, Timed.tick_val, Timed.pure_val, List.mem_cons]
          have hp : (ltL ++ p :: eqL ++ gtL).Perm (p :: (ltL ++ eqL ++ gtL)) := by
            have h1p : (ltL ++ p :: eqL).Perm (p :: (ltL ++ eqL)) :=
              List.perm_middle (a := p) (l₁ := ltL) (l₂ := eqL)
            simpa only [List.append_assoc, List.cons_append] using h1p.append_right gtL
          refine ⟨hp.trans (hperm.cons p), hwL, ?_, hlt, ?_, hgt⟩
          · rw [hwE]; simp only [sumW, List.map_cons, List.sum_cons]; ring
          · rintro q (rfl | hq)
            · exact heqp
            · exact heq q hq

/-- Recursive halving loop minimizing `sCur • x + ∑ (bp, w) ∈ bps, w • max 0 (x - bp)`
when `sCur < 0 < sCur + sumW bps`. -/
@[expose] def min1DLoopTimed (sCur : ℚ) (bps : List (DualQ × ℚ)) : Timed DualQ :=
  if _he : bps.length = 0 then
    Timed.pure 0
  else
    (bfprtSelectTimed Prod.fst (0, 0) bps (bps.length / 2)).bind fun pivPair ↦
      let piv := pivPair.1
      (partitionBpsTimed piv bps).bind fun (ltL, _, gtL, wL, wE) ↦
        if sCur + wL ≤ 0 then
          if 0 ≤ sCur + wL + wE then
            (Timed.pure piv).tick 1
          else if _hgt : gtL.length < bps.length then
            min1DLoopTimed (sCur + wL + wE) gtL
          else Timed.pure piv
        else
          if _hlt : ltL.length < bps.length then
            min1DLoopTimed sCur ltL
          else Timed.pure piv
termination_by bps.length

private lemma evalBps1D_perm (s0 : ℚ) {l₁ l₂ : List (DualQ × ℚ)} (hp : l₁.Perm l₂) (x : DualQ) :
    evalBps1D s0 l₁ x = evalBps1D s0 l₂ x := by
  simp only [evalBps1D_def]
  congr 1
  exact foldl_add_perm (hp.map _)

private lemma evalBps1D_append (s0 : ℚ) (l₁ l₂ : List (DualQ × ℚ)) (x : DualQ) :
    evalBps1D s0 (l₁ ++ l₂) x =
      evalBps1D s0 l₁ x + (l₂.map fun p ↦ DualQ.scale p.2 (max 0 (x - p.1))).foldl (· + ·) 0 := by
  simp only [evalBps1D_def, List.map_append, foldl_add_append, DualQ.add_assoc]

private lemma sumW_perm {l₁ l₂ : List (DualQ × ℚ)} (hp : l₁.Perm l₂) : sumW l₁ = sumW l₂ := by
  simp only [sumW]
  exact (hp.map Prod.snd).sum_eq

private lemma sumW_append (l₁ l₂ : List (DualQ × ℚ)) : sumW (l₁ ++ l₂) = sumW l₁ + sumW l₂ := by
  simp [sumW]

private lemma sumW_pos_of_nonempty {l : List (DualQ × ℚ)} (hne : l ≠ [])
    (hpos : ∀ p ∈ l, 0 < p.2) : 0 < sumW l := by
  cases l with
  | nil => exact absurd rfl hne
  | cons p ps =>
      simp only [sumW, List.map_cons, List.sum_cons]
      have hp : 0 < p.2 := hpos p (by simp)
      have hps : 0 ≤ (ps.map Prod.snd).sum :=
        List.sum_nonneg (fun q hq ↦ by
          obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
          exact le_of_lt (hpos a (by simp [ha])))
      linarith

private lemma sub_self_add_le_max_zero {a b : DualQ} : a - b ≤ max 0 (a - b) :=
  le_max_right 0 (a - b)

private lemma zero_le_max_zero {a : DualQ} : (0 : DualQ) ≤ max 0 a := le_max_left 0 a

private lemma evalBps1D_ge_of_slope {s0 : ℚ} {bps : List (DualQ × ℚ)}
    (hpos : ∀ p ∈ bps, 0 < p.2) (x₀ : DualQ)
    (hL : s0 + sumW (bps.filter (fun p ↦ decide (p.1 < x₀))) ≤ 0)
    (hR : 0 ≤ s0 + sumW (bps.filter (fun p ↦ decide (p.1 ≤ x₀)))) :
    ∀ x : DualQ, evalBps1D s0 bps x₀ ≤ evalBps1D s0 bps x := by
  intro x
  by_cases hx : x ≤ x₀
  · have hx0 : x - x₀ ≤ 0 := by
      rcases hx with h | ⟨h1, h2⟩
      · exact Or.inl (by simp; linarith)
      · exact Or.inr ⟨by simp [h1], by simp; linarith⟩
    have hdiff_le : ∀ l : List (DualQ × ℚ), (∀ p ∈ l, 0 < p.2) →
        (l.map fun p ↦ DualQ.scale p.2 (max 0 (x₀ - p.1))).foldl (· + ·) 0 +
          DualQ.scale (sumW (l.filter (fun p ↦ decide (p.1 < x₀)))) (x - x₀) ≤
        (l.map fun p ↦ DualQ.scale p.2 (max 0 (x - p.1))).foldl (· + ·) 0 := by
      intro l hl
      induction l with
      | nil => simp [sumW, DualQ.zero_scale, DualQ.add_zero]
      | cons p ps ih =>
          have hp := hl p (by simp)
          have hps := ih (fun q hq ↦ hl q (by simp [hq]))
          simp only [List.map_cons, foldl_add_cons, List.filter_cons]
          by_cases hlt : p.1 < x₀
          · simp only [hlt, decide_true, ↓reduceIte, sumW, List.map_cons, List.sum_cons,
              DualQ.add_scale]
            have h0 : (0 : DualQ) ≤ x₀ - p.1 := by
              rcases hlt with h | ⟨h1, h2⟩
              · exact Or.inl (by simp; linarith)
              · exact Or.inr ⟨by simp [h1], by simp; linarith⟩
            have h1 : DualQ.scale p.2 (max 0 (x₀ - p.1)) + DualQ.scale p.2 (x - x₀) ≤
                DualQ.scale p.2 (max 0 (x - p.1)) := by
              rw [max_eq_right h0, ← DualQ.scale_add]
              have hadd : x₀ - p.1 + (x - x₀) = x - p.1 := by ext <;> simp
              rw [hadd]
              exact DualQ.scale_le_scale_of_nonneg (le_of_lt hp) (le_max_right 0 (x - p.1))
            have hsum := DualQ.add_le_add h1 hps
            have hlhs : DualQ.scale p.2 (max 0 (x₀ - p.1)) + DualQ.scale p.2 (x - x₀) +
                ((ps.map fun p ↦ DualQ.scale p.2 (max 0 (x₀ - p.1))).foldl (· + ·) 0 +
                  DualQ.scale (sumW (ps.filter fun p ↦ decide (p.1 < x₀))) (x - x₀)) =
                DualQ.scale p.2 (max 0 (x₀ - p.1)) +
                  (ps.map fun p ↦ DualQ.scale p.2 (max 0 (x₀ - p.1))).foldl (· + ·) 0 +
                  (DualQ.scale p.2 (x - x₀) +
                    DualQ.scale (sumW (ps.filter fun p ↦ decide (p.1 < x₀))) (x - x₀)) := by
              ext <;> simp <;> ring
            rw [hlhs] at hsum
            exact hsum
          · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hle : x₀ - p.1 ≤ 0 := by
              have := le_of_not_gt hlt
              rcases this with h | ⟨h1, h2⟩
              · exact Or.inl (by simp; linarith)
              · exact Or.inr ⟨by simp [h1], by simp; linarith⟩
            have h1 : DualQ.scale p.2 (max 0 (x₀ - p.1)) ≤
                DualQ.scale p.2 (max 0 (x - p.1)) := by
              rw [max_eq_left hle, DualQ.scale_zero]
              exact DualQ.scale_nonneg_of_nonneg (le_of_lt hp) (le_max_left 0 (x - p.1))
            have hsum := DualQ.add_le_add h1 hps
            have hlhs : DualQ.scale p.2 (max 0 (x₀ - p.1)) +
                ((ps.map fun p ↦ DualQ.scale p.2 (max 0 (x₀ - p.1))).foldl (· + ·) 0 +
                  DualQ.scale (sumW (ps.filter fun p ↦ decide (p.1 < x₀))) (x - x₀)) =
                DualQ.scale p.2 (max 0 (x₀ - p.1)) +
                  (ps.map fun p ↦ DualQ.scale p.2 (max 0 (x₀ - p.1))).foldl (· + ·) 0 +
                  DualQ.scale (sumW (ps.filter fun p ↦ decide (p.1 < x₀))) (x - x₀) := by
              ext <;> simp <;> ring
            rw [hlhs] at hsum
            exact hsum
    have hmain := hdiff_le bps hpos
    have hneg_w : s0 + sumW (bps.filter (fun p ↦ decide (p.1 < x₀))) ≤ 0 := hL
    have hnonneg : (0 : DualQ) ≤
        DualQ.scale (s0 + sumW (bps.filter (fun p ↦ decide (p.1 < x₀)))) (x - x₀) := by
      rcases eq_or_lt_of_le hneg_w with heq0 | hlt0
      · rw [heq0, DualQ.zero_scale]
      · rcases hx0 with h1 | ⟨h1, h2⟩
        · simp only [DualQ.zero_val, DualQ.sub_val] at h1
          exact Or.inl (by simp; nlinarith)
        · simp only [DualQ.zero_val, DualQ.zero_eps, DualQ.sub_val, DualQ.sub_eps] at h1 h2
          exact Or.inr
            ⟨by simp only [DualQ.zero_val, DualQ.scale_val, DualQ.sub_val]; rw [h1]; ring,
             by simp only [DualQ.zero_eps, DualQ.scale_eps, DualQ.sub_eps]; nlinarith⟩
    have hstep1 : evalBps1D s0 bps x₀ ≤
        evalBps1D s0 bps x₀ +
          DualQ.scale (s0 + sumW (bps.filter (fun p ↦ decide (p.1 < x₀)))) (x - x₀) := by
      simpa [DualQ.add_zero] using DualQ.add_le_add_left hnonneg (evalBps1D s0 bps x₀)
    have heq_mid :
        evalBps1D s0 bps x₀ +
            DualQ.scale (s0 + sumW (bps.filter (fun p ↦ decide (p.1 < x₀)))) (x - x₀) =
          DualQ.scale s0 x +
            ((bps.map fun p ↦ DualQ.scale p.2 (max 0 (x₀ - p.1))).foldl (· + ·) 0 +
              DualQ.scale (sumW (bps.filter (fun p ↦ decide (p.1 < x₀)))) (x - x₀)) := by
      simp only [evalBps1D_def]
      ext <;> simp <;> ring
    rw [heq_mid] at hstep1
    exact le_trans hstep1 (DualQ.add_le_add_left hmain (DualQ.scale s0 x))
  · have hx0 : (0 : DualQ) ≤ x - x₀ := by
      have := le_of_not_ge hx
      rcases this with h | ⟨h1, h2⟩
      · exact Or.inl (by simp; linarith)
      · exact Or.inr ⟨by simp [h1], by simp; linarith⟩
    have hdiff_le : ∀ l : List (DualQ × ℚ), (∀ p ∈ l, 0 < p.2) →
        (l.map fun p ↦ DualQ.scale p.2 (max 0 (x₀ - p.1))).foldl (· + ·) 0 +
          DualQ.scale (sumW (l.filter (fun p ↦ decide (p.1 ≤ x₀)))) (x - x₀) ≤
        (l.map fun p ↦ DualQ.scale p.2 (max 0 (x - p.1))).foldl (· + ·) 0 := by
      intro l hl
      induction l with
      | nil => simp [sumW, DualQ.zero_scale, DualQ.add_zero]
      | cons p ps ih =>
          have hp := hl p (by simp)
          have hps := ih (fun q hq ↦ hl q (by simp [hq]))
          simp only [List.map_cons, foldl_add_cons, List.filter_cons]
          by_cases hle : p.1 ≤ x₀
          · simp only [hle, decide_true, ↓reduceIte, sumW, List.map_cons, List.sum_cons,
              DualQ.add_scale]
            have h0 : (0 : DualQ) ≤ x₀ - p.1 := by
              rcases hle with h | ⟨h1, h2⟩
              · exact Or.inl (by simp; linarith)
              · exact Or.inr ⟨by simp [h1], by simp; linarith⟩
            have h1 : DualQ.scale p.2 (max 0 (x₀ - p.1)) + DualQ.scale p.2 (x - x₀) ≤
                DualQ.scale p.2 (max 0 (x - p.1)) := by
              rw [max_eq_right h0, ← DualQ.scale_add]
              have hadd : x₀ - p.1 + (x - x₀) = x - p.1 := by ext <;> simp
              rw [hadd]
              exact DualQ.scale_le_scale_of_nonneg (le_of_lt hp) (le_max_right 0 (x - p.1))
            have hsum := DualQ.add_le_add h1 hps
            have hlhs : DualQ.scale p.2 (max 0 (x₀ - p.1)) + DualQ.scale p.2 (x - x₀) +
                ((ps.map fun p ↦ DualQ.scale p.2 (max 0 (x₀ - p.1))).foldl (· + ·) 0 +
                  DualQ.scale (sumW (ps.filter fun p ↦ decide (p.1 ≤ x₀))) (x - x₀)) =
                DualQ.scale p.2 (max 0 (x₀ - p.1)) +
                  (ps.map fun p ↦ DualQ.scale p.2 (max 0 (x₀ - p.1))).foldl (· + ·) 0 +
                  (DualQ.scale p.2 (x - x₀) +
                    DualQ.scale (sumW (ps.filter fun p ↦ decide (p.1 ≤ x₀))) (x - x₀)) := by
              ext <;> simp <;> ring
            rw [hlhs] at hsum
            exact hsum
          · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
            have hlt : x₀ - p.1 ≤ 0 := by
              have := le_of_lt (lt_of_not_ge hle)
              rcases this with h | ⟨h1, h2⟩
              · exact Or.inl (by simp; linarith)
              · exact Or.inr ⟨by simp [h1], by simp; linarith⟩
            have h1 : DualQ.scale p.2 (max 0 (x₀ - p.1)) ≤
                DualQ.scale p.2 (max 0 (x - p.1)) := by
              rw [max_eq_left hlt, DualQ.scale_zero]
              exact DualQ.scale_nonneg_of_nonneg (le_of_lt hp) (le_max_left 0 (x - p.1))
            have hsum := DualQ.add_le_add h1 hps
            have hlhs : DualQ.scale p.2 (max 0 (x₀ - p.1)) +
                ((ps.map fun p ↦ DualQ.scale p.2 (max 0 (x₀ - p.1))).foldl (· + ·) 0 +
                  DualQ.scale (sumW (ps.filter fun p ↦ decide (p.1 ≤ x₀))) (x - x₀)) =
                DualQ.scale p.2 (max 0 (x₀ - p.1)) +
                  (ps.map fun p ↦ DualQ.scale p.2 (max 0 (x₀ - p.1))).foldl (· + ·) 0 +
                  DualQ.scale (sumW (ps.filter fun p ↦ decide (p.1 ≤ x₀))) (x - x₀) := by
              ext <;> simp <;> ring
            rw [hlhs] at hsum
            exact hsum
    have hmain := hdiff_le bps hpos
    have hnonneg : (0 : DualQ) ≤
        DualQ.scale (s0 + sumW (bps.filter (fun p ↦ decide (p.1 ≤ x₀)))) (x - x₀) :=
      DualQ.scale_nonneg_of_nonneg hR hx0
    have hstep1 : evalBps1D s0 bps x₀ ≤
        evalBps1D s0 bps x₀ +
          DualQ.scale (s0 + sumW (bps.filter (fun p ↦ decide (p.1 ≤ x₀)))) (x - x₀) := by
      simpa [DualQ.add_zero] using DualQ.add_le_add_left hnonneg (evalBps1D s0 bps x₀)
    have heq_mid :
        evalBps1D s0 bps x₀ +
            DualQ.scale (s0 + sumW (bps.filter (fun p ↦ decide (p.1 ≤ x₀)))) (x - x₀) =
          DualQ.scale s0 x +
            ((bps.map fun p ↦ DualQ.scale p.2 (max 0 (x₀ - p.1))).foldl (· + ·) 0 +
              DualQ.scale (sumW (bps.filter (fun p ↦ decide (p.1 ≤ x₀)))) (x - x₀)) := by
      simp only [evalBps1D_def]
      ext <;> simp <;> ring
    rw [heq_mid] at hstep1
    exact le_trans hstep1 (DualQ.add_le_add_left hmain (DualQ.scale s0 x))

private lemma sumW_nonneg {l : List (DualQ × ℚ)} (hpos : ∀ p ∈ l, 0 < p.2) : 0 ≤ sumW l := by
  simp only [sumW]
  exact List.sum_nonneg fun q hq ↦ by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
    exact le_of_lt (hpos p hp)

private lemma filter_perm_eq {α : Type*} {l₁ l₂ : List α} (hp : l₁.Perm l₂) (p : α → Bool) :
    (l₁.filter p).Perm (l₂.filter p) := hp.filter p

theorem min1DLoopTimed_spec :
    ∀ (m : ℕ) (sCur : ℚ) (bps : List (DualQ × ℚ)),
      bps.length = m →
      (bps.length = 0 → (min1DLoopTimed sCur bps).steps ≤ 2010 * bps.length + 5) ∧
      (∀ (_hne : 0 < bps.length),
        (∀ p ∈ bps, 0 < p.2) → sCur < 0 → 0 < sCur + sumW bps →
        let x := (min1DLoopTimed sCur bps).val
        (min1DLoopTimed sCur bps).steps ≤ 2010 * bps.length + 5 ∧
        (∃ p ∈ bps, x = p.1) ∧
        sCur + sumW (bps.filter (fun p ↦ decide (p.1 < x))) ≤ 0 ∧
        0 ≤ sCur + sumW (bps.filter (fun p ↦ decide (p.1 ≤ x)))) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro sCur bps hlen
    subst hlen
    by_cases he : bps.length = 0
    · refine ⟨fun _ ↦ by rw [min1DLoopTimed]; simp [he], fun hne ↦ by omega⟩
    · refine ⟨fun h ↦ absurd h he, fun hpos_len hpos hs0 hstot ↦ ?_⟩
      have hhalf : bps.length / 2 < bps.length := Nat.div_lt_self hpos_len (by decide)
      set pivSel := bfprtSelectTimed Prod.fst (0, 0) bps (bps.length / 2)
      set pivPair := pivSel.val
      set piv := pivPair.1
      have hpiv_mem : pivPair ∈ bps := bfprtSelectTimed_mem Prod.fst (0, 0) hhalf
      have hpiv_rank := bfprtSelectTimed_rank Prod.fst (0, 0) hhalf
      have hpiv_steps : pivSel.steps ≤ 1000 * bps.length + 1 :=
        bfprtSelectTimed_steps_le Prod.fst (0, 0) bps (bps.length / 2)
      set part := partitionBpsTimed piv bps
      set ltL := part.val.1
      set eqL := part.val.2.1
      set gtL := part.val.2.2.1
      set wL := part.val.2.2.2.1
      set wE := part.val.2.2.2.2
      have hpart := partitionBpsTimed_spec piv bps
      change (ltL ++ eqL ++ gtL).Perm bps ∧
        wL = sumW ltL ∧ wE = sumW eqL ∧
        (∀ p ∈ ltL, p.1 < piv) ∧ (∀ p ∈ eqL, p.1 = piv) ∧ (∀ p ∈ gtL, piv < p.1) at hpart
      rcases hpart with ⟨hperm, hwL, hwE, hall_lt, hall_eq, hall_gt⟩
      have hpart_steps : part.steps = bps.length := partitionBpsTimed_steps piv bps
      have hpiv_eq : pivPair ∈ eqL := by
        have hm : pivPair ∈ ltL ∨ pivPair ∈ eqL ∨ pivPair ∈ gtL := by
          simpa [List.mem_append, or_assoc] using hperm.symm.subset hpiv_mem
        rcases hm with h | h | h
        · exact absurd (hall_lt pivPair h) (lt_irrefl _)
        · exact h
        · exact absurd (hall_gt pivPair h) (lt_irrefl _)
      have heq_pos : 1 ≤ eqL.length := List.length_pos_of_mem hpiv_eq
      have hsum_len : ltL.length + eqL.length + gtL.length = bps.length := by
        have := hperm.length_eq; simp only [List.length_append] at this; omega
      have hlt_lt : ltL.length < bps.length := by omega
      have hgt_lt : gtL.length < bps.length := by omega
      have hlt_half : ltL.length ≤ bps.length / 2 := by
        have hcnt_lt : ltL.length = bps.countP (fun p ↦ decide (p.1 < piv)) := by
          rw [← hperm.countP_eq, List.countP_append, List.countP_append,
            List.countP_eq_length.mpr fun p hp ↦ by simp [hall_lt p hp],
            List.countP_eq_zero.mpr fun p hp ↦ by simp [hall_eq p hp],
            List.countP_eq_zero.mpr fun p hp ↦ by simp [le_of_lt (hall_gt p hp)]]
          omega
        exact hcnt_lt ▸ hpiv_rank.1
      have hgt_half : gtL.length ≤ bps.length / 2 := by
        have hcnt_le : ltL.length + eqL.length = bps.countP (fun p ↦ decide (p.1 ≤ piv)) := by
          rw [← hperm.countP_eq, List.countP_append, List.countP_append,
            List.countP_eq_length.mpr fun p hp ↦ by simp [le_of_lt (hall_lt p hp)],
            List.countP_eq_length.mpr fun p hp ↦ by simp [hall_eq p hp],
            List.countP_eq_zero.mpr fun p hp ↦ by simp [hall_gt p hp]]
          omega
        have hr2 : bps.length / 2 < bps.countP (fun x ↦ decide (x.1 ≤ piv)) := hpiv_rank.2
        omega
      have hpos_lt : ∀ p ∈ ltL, 0 < p.2 := fun p hp ↦ hpos p (hperm.subset (by simp [hp]))
      have hpos_eq : ∀ p ∈ eqL, 0 < p.2 := fun p hp ↦ hpos p (hperm.subset (by simp [hp]))
      have hpos_gt : ∀ p ∈ gtL, 0 < p.2 := fun p hp ↦ hpos p (hperm.subset (by simp [hp]))
      have hsumW_eq : sumW bps = wL + wE + sumW gtL := by
        rw [← sumW_perm hperm, sumW_append, sumW_append, hwL, hwE]
      have hfilt_lt_piv : sumW (bps.filter (fun p ↦ decide (p.1 < piv))) = wL := by
        have hp := filter_perm_eq hperm (fun p ↦ decide (p.1 < piv))
        rw [← sumW_perm hp, List.filter_append, List.filter_append,
          List.filter_eq_self.mpr fun p hp ↦ by simp [hall_lt p hp],
          List.filter_eq_nil_iff.mpr fun p hp ↦ by simp [hall_eq p hp],
          List.filter_eq_nil_iff.mpr fun p hp ↦ by simp [le_of_lt (hall_gt p hp)],
          List.append_nil, List.append_nil, hwL]
      have hfilt_le_piv : sumW (bps.filter (fun p ↦ decide (p.1 ≤ piv))) = wL + wE := by
        have hp := filter_perm_eq hperm (fun p ↦ decide (p.1 ≤ piv))
        rw [← sumW_perm hp, List.filter_append, List.filter_append,
          List.filter_eq_self.mpr fun p hp ↦ by simp [le_of_lt (hall_lt p hp)],
          List.filter_eq_self.mpr fun p hp ↦ by simp [hall_eq p hp],
          List.filter_eq_nil_iff.mpr fun p hp ↦ by simp [hall_gt p hp],
          List.append_nil, sumW_append, hwL, hwE]
      by_cases h1 : sCur + wL ≤ 0
      · by_cases h2 : 0 ≤ sCur + wL + wE
        · have hw1' : sCur + (partitionBpsTimed (bfprtSelectTimed Prod.fst (0, 0) bps
              (bps.length / 2)).val.1 bps).val.2.2.2.1 ≤ 0 := h1
          have hw2' : 0 ≤ sCur + (partitionBpsTimed (bfprtSelectTimed Prod.fst (0, 0) bps
              (bps.length / 2)).val.1 bps).val.2.2.2.1 +
              (partitionBpsTimed (bfprtSelectTimed Prod.fst (0, 0) bps
                (bps.length / 2)).val.1 bps).val.2.2.2.2 := h2
          have hval : (min1DLoopTimed sCur bps).val = piv := by
            conv_lhs => rw [min1DLoopTimed]
            simp only [he, ↓reduceDIte, Timed.bind_val, hw1', ↓reduceIte, hw2',
              Timed.tick_val, Timed.pure_val]
            rfl
          have hst : (min1DLoopTimed sCur bps).steps ≤ 2010 * bps.length + 5 := by
            conv_lhs => rw [min1DLoopTimed]
            simp only [he, ↓reduceDIte, Timed.bind_steps, hw1', ↓reduceIte, hw2',
              Timed.tick_steps, Timed.pure_steps]
            change pivSel.steps + (part.steps + 1) ≤ 2010 * bps.length + 5
            omega
          exact ⟨hst, ⟨pivPair, hpiv_mem, hval⟩,
            by rw [hval, hfilt_lt_piv]; exact h1,
            by rw [hval, hfilt_le_piv]; linarith [h2]⟩
        · have hgt_neg : sCur + wL + wE < 0 := lt_of_not_ge h2
          have hgt_pos : 0 < sCur + wL + wE + sumW gtL := by linarith
          have hgt_ne : gtL ≠ [] := by
            intro hnil; rw [hnil] at hgt_pos; simp [sumW] at hgt_pos; linarith
          have ih_gt := (ih gtL.length hgt_lt (sCur + wL + wE) gtL rfl).2
            (List.length_pos_of_ne_nil hgt_ne) hpos_gt hgt_neg hgt_pos
          set x := (min1DLoopTimed (sCur + wL + wE) gtL).val
          have hw1' : sCur + (partitionBpsTimed (bfprtSelectTimed Prod.fst (0, 0) bps
              (bps.length / 2)).val.1 bps).val.2.2.2.1 ≤ 0 := h1
          have hw2' : ¬ 0 ≤ sCur + (partitionBpsTimed (bfprtSelectTimed Prod.fst (0, 0) bps
              (bps.length / 2)).val.1 bps).val.2.2.2.1 +
              (partitionBpsTimed (bfprtSelectTimed Prod.fst (0, 0) bps
                (bps.length / 2)).val.1 bps).val.2.2.2.2 := h2
          have hgt_lt' : (partitionBpsTimed (bfprtSelectTimed Prod.fst (0, 0) bps
              (bps.length / 2)).val.1 bps).val.2.2.1.length < bps.length := hgt_lt
          have hval : (min1DLoopTimed sCur bps).val = x := by
            conv_lhs => rw [min1DLoopTimed]
            simp only [he, ↓reduceDIte, Timed.bind_val, hw1', ↓reduceIte, hw2', hgt_lt']
            rfl
          have hst : (min1DLoopTimed sCur bps).steps ≤ 2010 * bps.length + 5 := by
            conv_lhs => rw [min1DLoopTimed]
            simp only [he, ↓reduceDIte, Timed.bind_steps, hw1', ↓reduceIte, hw2', hgt_lt']
            change pivSel.steps + (part.steps +
              (min1DLoopTimed (sCur + wL + wE) gtL).steps) ≤ 2010 * bps.length + 5
            have := ih_gt.1; omega
          obtain ⟨_, ⟨q, hq_mem, hqx⟩, hqL, hqR⟩ := ih_gt
          have hx_gt : piv < x := by rw [hqx]; exact hall_gt q hq_mem
          have hfilt_x1 : sumW (bps.filter (fun p ↦ decide (p.1 < x))) =
              wL + wE + sumW (gtL.filter (fun p ↦ decide (p.1 < x))) := by
            have hp := filter_perm_eq hperm (fun p ↦ decide (p.1 < x))
            have ha : ltL.filter (fun p ↦ decide (p.1 < x)) = ltL :=
              List.filter_eq_self.mpr fun p hp ↦ by simp [lt_trans (hall_lt p hp) hx_gt]
            have hb : eqL.filter (fun p ↦ decide (p.1 < x)) = eqL :=
              List.filter_eq_self.mpr fun p hp ↦ by simp [hall_eq p hp, hx_gt]
            rw [← sumW_perm hp, List.filter_append, List.filter_append, ha, hb,
              sumW_append, sumW_append, hwL, hwE]
          have hfilt_x2 : sumW (bps.filter (fun p ↦ decide (p.1 ≤ x))) =
              wL + wE + sumW (gtL.filter (fun p ↦ decide (p.1 ≤ x))) := by
            have hp := filter_perm_eq hperm (fun p ↦ decide (p.1 ≤ x))
            have ha : ltL.filter (fun p ↦ decide (p.1 ≤ x)) = ltL :=
              List.filter_eq_self.mpr fun p hp ↦ by simp [le_of_lt (lt_trans (hall_lt p hp) hx_gt)]
            have hb : eqL.filter (fun p ↦ decide (p.1 ≤ x)) = eqL :=
              List.filter_eq_self.mpr fun p hp ↦ by simp [hall_eq p hp, le_of_lt hx_gt]
            rw [← sumW_perm hp, List.filter_append, List.filter_append, ha, hb,
              sumW_append, sumW_append, hwL, hwE]
          exact ⟨hst, ⟨q, hperm.subset (by simp [hq_mem]), hval.trans hqx⟩,
            by rw [hval, hfilt_x1]; linarith, by rw [hval, hfilt_x2]; linarith⟩
      · have hlt_pos : 0 < sCur + wL := lt_of_not_ge h1
        have hlt_ne : ltL ≠ [] := by
          intro hnil; rw [hwL, hnil] at hlt_pos; simp [sumW] at hlt_pos; linarith
        have ih_lt := (ih ltL.length hlt_lt sCur ltL rfl).2
          (List.length_pos_of_ne_nil hlt_ne) hpos_lt hs0 (by rw [← hwL]; exact hlt_pos)
        set x := (min1DLoopTimed sCur ltL).val
        have hw1' : ¬ sCur + (partitionBpsTimed (bfprtSelectTimed Prod.fst (0, 0) bps
            (bps.length / 2)).val.1 bps).val.2.2.2.1 ≤ 0 := h1
        have hlt_lt' : (partitionBpsTimed (bfprtSelectTimed Prod.fst (0, 0) bps
            (bps.length / 2)).val.1 bps).val.1.length < bps.length := hlt_lt
        have hval : (min1DLoopTimed sCur bps).val = x := by
          conv_lhs => rw [min1DLoopTimed]
          simp only [he, ↓reduceDIte, Timed.bind_val, hw1', ↓reduceIte, hlt_lt']
          rfl
        have hst : (min1DLoopTimed sCur bps).steps ≤ 2010 * bps.length + 5 := by
          conv_lhs => rw [min1DLoopTimed]
          simp only [he, ↓reduceDIte, Timed.bind_steps, hw1', ↓reduceIte, hlt_lt']
          change pivSel.steps + (part.steps + (min1DLoopTimed sCur ltL).steps) ≤
            2010 * bps.length + 5
          have := ih_lt.1; omega
        obtain ⟨_, ⟨q, hq_mem, hqx⟩, hqL, hqR⟩ := ih_lt
        have hx_lt : x < piv := by rw [hqx]; exact hall_lt q hq_mem
        have hfilt_x1 : sumW (bps.filter (fun p ↦ decide (p.1 < x))) =
            sumW (ltL.filter (fun p ↦ decide (p.1 < x))) := by
          have hp := filter_perm_eq hperm (fun p ↦ decide (p.1 < x))
          have hb : eqL.filter (fun p ↦ decide (p.1 < x)) = [] :=
            List.filter_eq_nil_iff.mpr fun p hp ↦ by simp [hall_eq p hp, le_of_lt hx_lt]
          have hc : gtL.filter (fun p ↦ decide (p.1 < x)) = [] :=
            List.filter_eq_nil_iff.mpr fun p hp ↦ by simp [le_of_lt (lt_trans hx_lt (hall_gt p hp))]
          rw [← sumW_perm hp, List.filter_append, List.filter_append, hb, hc,
            List.append_nil, List.append_nil]
        have hfilt_x2 : sumW (bps.filter (fun p ↦ decide (p.1 ≤ x))) =
            sumW (ltL.filter (fun p ↦ decide (p.1 ≤ x))) := by
          have hp := filter_perm_eq hperm (fun p ↦ decide (p.1 ≤ x))
          have hb : eqL.filter (fun p ↦ decide (p.1 ≤ x)) = [] :=
            List.filter_eq_nil_iff.mpr fun p hp ↦ by simp [hall_eq p hp, hx_lt]
          have hc : gtL.filter (fun p ↦ decide (p.1 ≤ x)) = [] :=
            List.filter_eq_nil_iff.mpr fun p hp ↦ by simp [lt_trans hx_lt (hall_gt p hp)]
          rw [← sumW_perm hp, List.filter_append, List.filter_append, hb, hc,
            List.append_nil, List.append_nil]
        exact ⟨hst, ⟨q, hperm.subset (by simp [hq_mem]), hval.trans hqx⟩,
          by rw [hval, hfilt_x1]; exact hqL, by rw [hval, hfilt_x2]; exact hqR⟩

/-! ### Endpoint Clipping and Full $O(|\text{terms}|)$ 1D Minimization -/

/-- Partition `bps` into `(leL, gtL)` at `l` (`p.1 ≤ l` vs `l < p.1`), returning
`(gtL, sumW leL)`. -/
@[expose] def clipLoTimed (l : DualQ) : List (DualQ × ℚ) → Timed (List (DualQ × ℚ) × ℚ)
  | [] => Timed.pure ([], 0)
  | p :: ps =>
      (clipLoTimed l ps).bind fun (gtL, wLe) ↦
        if p.1 ≤ l then (Timed.pure (gtL, wLe + p.2)).tick 1
        else (Timed.pure (p :: gtL, wLe)).tick 1

theorem clipLoTimed_steps (l : DualQ) :
    ∀ bps : List (DualQ × ℚ), (clipLoTimed l bps).steps = bps.length
  | [] => by simp [clipLoTimed]
  | _ :: ps => by
      have ih := clipLoTimed_steps l ps
      unfold clipLoTimed
      simp only [Timed.bind_steps, List.length_cons]
      split_ifs <;> simp only [Timed.tick_steps, Timed.pure_steps] <;> omega

theorem clipLoTimed_spec (l : DualQ) :
    ∀ bps : List (DualQ × ℚ),
      let (gtL, wLe) := (clipLoTimed l bps).val
      gtL = bps.filter (fun p ↦ decide (l < p.1)) ∧
      wLe = sumW (bps.filter (fun p ↦ decide (p.1 ≤ l))) := by
  intro bps
  induction bps with
  | nil => simp [clipLoTimed, sumW]
  | cons p ps ih =>
      unfold clipLoTimed
      simp only [Timed.bind_val, List.filter_cons]
      rcases h : (clipLoTimed l ps).val with ⟨gtL, wLe⟩
      rw [h] at ih
      rcases ih with ⟨hgt, hw⟩
      by_cases hp : p.1 ≤ l
      · have hnot : ¬ l < p.1 := not_lt_of_ge hp
        simp only [hp, ↓reduceIte, Timed.tick_val, Timed.pure_val, hnot, decide_false,
          Bool.false_eq_true] at hgt hw ⊢
        refine ⟨hgt, ?_⟩
        simp only [sumW] at hw ⊢
        simp [hw]; ring
      · have hlt : l < p.1 := lt_of_not_ge hp
        simp only [hp, ↓reduceIte, Timed.tick_val, Timed.pure_val, hlt, decide_true]
        exact ⟨by rw [hgt], hw⟩

/-- Partition `bps` into `(ltH, sumW ltH)` at `h` (`p.1 < h`). -/
@[expose] def clipHiTimed (h : DualQ) : List (DualQ × ℚ) → Timed (List (DualQ × ℚ) × ℚ)
  | [] => Timed.pure ([], 0)
  | p :: ps =>
      (clipHiTimed h ps).bind fun (ltH, wLt) ↦
        if p.1 < h then (Timed.pure (p :: ltH, wLt + p.2)).tick 1
        else (Timed.pure (ltH, wLt)).tick 1

theorem clipHiTimed_steps (h : DualQ) :
    ∀ bps : List (DualQ × ℚ), (clipHiTimed h bps).steps = bps.length
  | [] => by simp [clipHiTimed]
  | _ :: ps => by
      have ih := clipHiTimed_steps h ps
      unfold clipHiTimed
      simp only [Timed.bind_steps, List.length_cons]
      split_ifs <;> simp only [Timed.tick_steps, Timed.pure_steps] <;> omega

theorem clipHiTimed_spec (h : DualQ) :
    ∀ bps : List (DualQ × ℚ),
      let (ltH, wLt) := (clipHiTimed h bps).val
      ltH = bps.filter (fun p ↦ decide (p.1 < h)) ∧
      wLt = sumW (bps.filter (fun p ↦ decide (p.1 < h))) := by
  intro bps
  induction bps with
  | nil => simp [clipHiTimed, sumW]
  | cons p ps ih =>
      unfold clipHiTimed
      simp only [Timed.bind_val, List.filter_cons]
      rcases heq : (clipHiTimed h ps).val with ⟨ltH, wLt⟩
      rw [heq] at ih
      rcases ih with ⟨hlt, hw⟩
      by_cases hp : p.1 < h
      · simp only [hp, ↓reduceIte, Timed.tick_val, Timed.pure_val, decide_true] at hlt hw ⊢
        refine ⟨by rw [hlt], ?_⟩
        rw [hw]; simp only [sumW, List.map_cons, List.sum_cons]; ring
      · simp only [hp, ↓reduceIte, Timed.tick_val, Timed.pure_val, decide_false,
          Bool.false_eq_true]
        exact ⟨hlt, hw⟩

/-- Sum of weights of `bps` in `bps.length` steps. -/
@[expose] def sumWTimed : List (DualQ × ℚ) → Timed ℚ
  | [] => Timed.pure 0
  | p :: ps => ((sumWTimed ps).map fun w ↦ w + p.2).tick 1

theorem sumWTimed_spec :
    ∀ bps : List (DualQ × ℚ), (sumWTimed bps).val = sumW bps ∧ (sumWTimed bps).steps = bps.length
  | [] => by simp [sumWTimed, sumW]
  | p :: ps => by
      have ih := sumWTimed_spec ps
      simp only [sumWTimed, Timed.tick_val, Timed.map_val, Timed.tick_steps, Timed.map_steps,
        sumW, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      exact ⟨by linarith [ih.1], by omega⟩

/-- Minimum first-component breakpoint in a nonempty list `bps` in `bps.length` steps. -/
@[expose] def minBpTimed (dflt : DualQ) : List (DualQ × ℚ) → Timed DualQ
  | [] => Timed.pure dflt
  | [p] => (Timed.pure p.1).tick 1
  | p :: ps => ((minBpTimed dflt ps).map fun m ↦ min p.1 m).tick 1

theorem minBpTimed_spec (dflt : DualQ) :
    ∀ bps : List (DualQ × ℚ), bps ≠ [] →
      (minBpTimed dflt bps).steps ≤ bps.length ∧
      (∃ p ∈ bps, (minBpTimed dflt bps).val = p.1) ∧
      ∀ p ∈ bps, (minBpTimed dflt bps).val ≤ p.1 := by
  intro bps hne
  induction bps with
  | nil => exact absurd rfl hne
  | cons p ps ih =>
      cases ps with
      | nil =>
          exact ⟨by simp [minBpTimed], ⟨p, by simp, by simp [minBpTimed]⟩, fun q hq ↦ by
            simp only [List.mem_singleton] at hq; subst hq; simp [minBpTimed]⟩
      | cons q rest =>
          have ih' := ih (List.cons_ne_nil q rest)
          have hdef : minBpTimed dflt (p :: q :: rest) =
              ((minBpTimed dflt (q :: rest)).map fun m ↦ min p.1 m).tick 1 := rfl
          rw [hdef]
          simp only [Timed.tick_steps, Timed.map_steps, Timed.tick_val, Timed.map_val,
            List.length_cons]
          refine ⟨Nat.succ_le_succ ih'.1, ?_, ?_⟩
          · rcases le_total p.1 (minBpTimed dflt (q :: rest)).val with hle | hle
            · rw [min_eq_left hle]; exact ⟨p, by simp, rfl⟩
            · rw [min_eq_right hle]
              obtain ⟨r, hr, hreq⟩ := ih'.2.1
              exact ⟨r, List.mem_cons_of_mem p hr, hreq⟩
          · rintro r hr
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact min_le_left _ _
            · exact le_trans (min_le_right _ _) (ih'.2.2 r hr')

/-- Maximum first-component breakpoint in a nonempty list `bps` in `bps.length` steps. -/
@[expose] def maxBpTimed (dflt : DualQ) : List (DualQ × ℚ) → Timed DualQ
  | [] => Timed.pure dflt
  | [p] => (Timed.pure p.1).tick 1
  | p :: ps => ((maxBpTimed dflt ps).map fun m ↦ max p.1 m).tick 1

theorem maxBpTimed_spec (dflt : DualQ) :
    ∀ bps : List (DualQ × ℚ), bps ≠ [] →
      (maxBpTimed dflt bps).steps ≤ bps.length ∧
      (∃ p ∈ bps, (maxBpTimed dflt bps).val = p.1) ∧
      ∀ p ∈ bps, p.1 ≤ (maxBpTimed dflt bps).val := by
  intro bps hne
  induction bps with
  | nil => exact absurd rfl hne
  | cons p ps ih =>
      cases ps with
      | nil =>
          exact ⟨by simp [maxBpTimed], ⟨p, by simp, by simp [maxBpTimed]⟩, fun q hq ↦ by
            simp only [List.mem_singleton] at hq; subst hq; simp [maxBpTimed]⟩
      | cons q rest =>
          have ih' := ih (List.cons_ne_nil q rest)
          have hdef : maxBpTimed dflt (p :: q :: rest) =
              ((maxBpTimed dflt (q :: rest)).map fun m ↦ max p.1 m).tick 1 := rfl
          rw [hdef]
          simp only [Timed.tick_steps, Timed.map_steps, Timed.tick_val, Timed.map_val,
            List.length_cons]
          refine ⟨Nat.succ_le_succ ih'.1, ?_, ?_⟩
          · rcases le_total p.1 (maxBpTimed dflt (q :: rest)).val with hle | hle
            · rw [max_eq_right hle]
              obtain ⟨r, hr, hreq⟩ := ih'.2.1
              exact ⟨r, List.mem_cons_of_mem p hr, hreq⟩
            · rw [max_eq_left hle]; exact ⟨p, by simp, rfl⟩
          · rintro r hr
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact le_max_left _ _
            · exact le_trans (ih'.2.2 r hr') (le_max_right _ _)

/-- Step-counted evaluation of `evalObj1D c terms x` in `2 * terms.length + 1` steps. -/
@[expose] def evalObj1DTimed (c : ℚ) (terms : List (DualQ × ℚ)) (x : DualQ) : Timed DualQ :=
  (stepFoldl terms 1 (fun t acc ↦ Timed.pure (acc + max 0 (t.1 - DualQ.scale t.2 x)) |>.tick 1)
    (DualQ.scale c x)).tick 1

theorem evalObj1DTimed_spec (c : ℚ) (terms : List (DualQ × ℚ)) (x : DualQ) :
    (evalObj1DTimed c terms x).val = evalObj1D c terms x ∧
    (evalObj1DTimed c terms x).steps ≤ 2 * terms.length + 1 := by
  have hfold : ∀ (l : List (DualQ × ℚ)) (init : DualQ),
      (stepFoldl l 1 (fun t acc ↦ Timed.pure (acc + max 0 (t.1 - DualQ.scale t.2 x)) |>.tick 1)
        init).val =
      init + (l.map fun t ↦ max 0 (t.1 - DualQ.scale t.2 x)).foldl (· + ·) 0 := by
    intro l
    induction l with
    | nil => intro init; simp [DualQ.add_zero]
    | cons t ts ih =>
        intro init
        simp only [stepFoldl_cons, Timed.tick_val, Timed.bind_val, Timed.pure_val, ih,
          List.map_cons, foldl_add_cons, DualQ.add_assoc]
  unfold evalObj1DTimed
  have hs := (stepFoldl_prefix_spec (fun _ _ ↦ True) 1
    (fun (t : DualQ × ℚ) (acc : DualQ) ↦
      Timed.pure (acc + max 0 (t.1 - DualQ.scale t.2 x)) |>.tick 1)
    1 terms (DualQ.scale c x) trivial (fun _ _ _ _ _ ↦ ⟨trivial, by simp⟩)).2
  simp only [Timed.tick_val, Timed.tick_steps]
  exact ⟨hfold terms (DualQ.scale c x), by omega⟩

/-- Interval membership predicate on `DualQ` for `[lo, hi]`. -/
@[expose] def InInterval (lo hi : Option DualQ) (x : DualQ) : Prop :=
  (∀ l, lo = some l → l ≤ x) ∧ (∀ h, hi = some h → x ≤ h)

theorem InInterval_def (lo hi : Option DualQ) (x : DualQ) :
    InInterval lo hi x ↔ (∀ l, lo = some l → l ≤ x) ∧ (∀ h, hi = some h → x ≤ h) := by
  cases x; exact Iff.rfl

/-- Stage 2 of `min1DLexTimed` after handling the lower bound `lo` (`s1 < 0` on `bps1`). -/
@[expose] def min1DStage2 (lo hi : Option DualQ) (s1 : ℚ) (bps1 : List (DualQ × ℚ)) :
    Timed DualQ :=
  match hi with
  | some h =>
      (clipHiTimed h bps1).bind fun (ltH, wLt) ↦
        if s1 + wLt ≤ 0 then Timed.pure h
        else min1DLoopTimed s1 ltH
  | none =>
      (sumWTimed bps1).bind fun wTot ↦
        if s1 + wTot ≤ 0 then
          match bps1 with
          | [] => Timed.pure (lo.getD 0)
          | _ => maxBpTimed (lo.getD 0) bps1
        else min1DLoopTimed s1 bps1

/-- Stage 1 of `min1DLexTimed`: handles lower bound `lo` and `0 ≤ s0` when `lo = none`. -/
@[expose] def min1DStage1 (lo hi : Option DualQ) (s0 : ℚ) (bps : List (DualQ × ℚ)) :
    Timed (Option DualQ × ℚ × List (DualQ × ℚ)) :=
  match lo with
  | some l =>
      (clipLoTimed l bps).bind fun (gtL, wLe) ↦
        let s1 := s0 + wLe
        if 0 ≤ s1 then Timed.pure (some l, s1, [])
        else Timed.pure (none, s1, gtL)
  | none =>
      if 0 ≤ s0 then
        match bps with
        | [] => Timed.pure (some (hi.getD 0), 0, [])
        | _ => (minBpTimed 0 bps).map fun m ↦
            let xm := match hi with | some h => min m h | none => m
            (some xm, 0, [])
      else Timed.pure (none, s0, bps)

/-- Linear-time $O(|\text{terms}|)$ minimizer of `evalObj1D c terms` over `[lo, hi]` on `DualQ`,
returning `(x*, val*)` with `x* ∈ [lo, hi]` and `val* = evalObj1D c terms x*`. -/
@[expose] def min1DLexTimed (c : ℚ) (terms : List (DualQ × ℚ)) (lo hi : Option DualQ) :
    Timed (DualQ × DualQ) :=
  (prepTerms1D c terms).bind fun (_, s0, bps) ↦
    (min1DStage1 lo hi s0 bps).bind fun (done1, s1, bps1) ↦
      (match done1 with
      | some xstar => Timed.pure xstar
      | none => min1DStage2 lo hi s1 bps1).bind fun xstar ↦
        (evalObj1DTimed c terms xstar).map fun v ↦ (xstar, v)

private lemma evalBps1D_clipLo (s0 : ℚ) (l : DualQ) (bps : List (DualQ × ℚ))
    (hpos : ∀ p ∈ bps, 0 < p.2) :
    ∀ x : DualQ, l ≤ x →
      ∃ cLo : DualQ, ∀ y : DualQ, l ≤ y →
        evalBps1D s0 bps y =
          cLo + evalBps1D (s0 + sumW (bps.filter (fun p ↦ decide (p.1 ≤ l))))
            (bps.filter (fun p ↦ decide (l < p.1))) y := by
  intro _ _
  induction bps with
  | nil => exact ⟨0, fun y _ ↦ by simp [evalBps1D_def, sumW, DualQ.zero_add]⟩
  | cons p ps ih =>
      have hp := hpos p (by simp)
      obtain ⟨cPs, hcPs⟩ := ih (fun q hq ↦ hpos q (by simp [hq]))
      by_cases hpl : p.1 ≤ l
      · refine ⟨cPs - DualQ.scale p.2 p.1, fun y hy ↦ ?_⟩
        have hpy : p.1 ≤ y := le_trans hpl hy
        have h0 : (0 : DualQ) ≤ y - p.1 := by
          rcases hpy with h | ⟨h1, h2⟩
          · exact Or.inl (by simp; linarith)
          · exact Or.inr ⟨by simp [h1], by simp; linarith⟩
        have hnot : ¬ l < p.1 := not_lt_of_ge hpl
        have hps := hcPs y hy
        simp only [evalBps1D_def, List.map_cons, foldl_add_cons, List.filter_cons, hpl, decide_true,
          ↓reduceIte, hnot, decide_false, Bool.false_eq_true, sumW, List.sum_cons,
          DualQ.add_scale, max_eq_right h0] at hps ⊢
        have h1 := congrArg DualQ.val hps
        have h2 := congrArg DualQ.eps hps
        simp at h1 h2
        ext <;> simp <;> linarith
      · refine ⟨cPs, fun y hy ↦ ?_⟩
        have hlp : l < p.1 := lt_of_not_ge hpl
        have hps := hcPs y hy
        simp only [evalBps1D_def, List.map_cons, foldl_add_cons, List.filter_cons, hpl,
          decide_false, Bool.false_eq_true, ↓reduceIte, hlp, decide_true] at hps ⊢
        have h1 := congrArg DualQ.val hps
        have h2 := congrArg DualQ.eps hps
        simp at h1 h2
        ext <;> simp <;> linarith

private lemma evalBps1D_clipHi (s1 : ℚ) (h : DualQ) (bps : List (DualQ × ℚ))
    (hpos : ∀ p ∈ bps, 0 < p.2) :
    ∀ x : DualQ, x ≤ h →
      evalBps1D s1 bps x = evalBps1D s1 (bps.filter (fun p ↦ decide (p.1 < h))) x := by
  intro x hx
  induction bps with
  | nil => simp [evalBps1D_def]
  | cons p ps ih =>
      have hp := hpos p (by simp)
      have hps := ih (fun q hq ↦ hpos q (by simp [hq]))
      simp only [evalBps1D_def, List.map_cons, foldl_add_cons, List.filter_cons] at hps ⊢
      by_cases hph : p.1 < h
      · simp only [hph, decide_true, ↓reduceIte, List.map_cons, foldl_add_cons]
        have h1 := congrArg DualQ.val hps
        have h2 := congrArg DualQ.eps hps
        simp at h1 h2
        ext <;> simp <;> linarith
      · have hle : x - p.1 ≤ 0 := by
          have hxp : x ≤ p.1 := le_trans hx (le_of_not_gt hph)
          rcases hxp with h1 | ⟨h1, h2⟩
          · exact Or.inl (by simp; linarith)
          · exact Or.inr ⟨by simp [h1], by simp; linarith⟩
        simp only [hph, decide_false, Bool.false_eq_true, ↓reduceIte, max_eq_left hle,
          DualQ.scale_zero, DualQ.zero_add]
        exact hps

private lemma min1D_partition_halves (bps : List (DualQ × ℚ)) (hpos_len : 0 < bps.length) :
    let piv := (bfprtSelectTimed Prod.fst (0, 0) bps (bps.length / 2)).val.1
    let part := partitionBpsTimed piv bps
    part.val.1.length ≤ bps.length / 2 ∧
    part.val.2.2.1.length ≤ bps.length / 2 ∧
    part.val.1.length < bps.length ∧
    part.val.2.2.1.length < bps.length := by
  have hhalf : bps.length / 2 < bps.length := Nat.div_lt_self hpos_len (by decide)
  set pivPair := (bfprtSelectTimed Prod.fst (0, 0) bps (bps.length / 2)).val
  have hpiv_mem : pivPair ∈ bps := bfprtSelectTimed_mem Prod.fst (0, 0) hhalf
  have hpiv_rank := bfprtSelectTimed_rank Prod.fst (0, 0) hhalf
  rcases partitionBpsTimed_spec pivPair.1 bps with ⟨hperm, _, _, hall_lt, hall_eq, hall_gt⟩
  set ltL := (partitionBpsTimed pivPair.1 bps).val.1
  set eqL := (partitionBpsTimed pivPair.1 bps).val.2.1
  set gtL := (partitionBpsTimed pivPair.1 bps).val.2.2.1
  have hpiv_eq : pivPair ∈ eqL := by
    have hmem : pivPair ∈ ltL ∨ pivPair ∈ eqL ∨ pivPair ∈ gtL := by
      simpa [List.mem_append, or_assoc] using hperm.symm.subset hpiv_mem
    rcases hmem with h | h | h
    · exact absurd (hall_lt pivPair h) (lt_irrefl _)
    · exact h
    · exact absurd (hall_gt pivPair h) (lt_irrefl _)
  have heq_pos : 1 ≤ eqL.length := List.length_pos_of_mem hpiv_eq
  have hsum_len : ltL.length + eqL.length + gtL.length = bps.length := by
    have := hperm.length_eq; simp only [List.length_append] at this; omega
  have hlt_half : ltL.length ≤ bps.length / 2 := by
    have hcnt : ltL.length = bps.countP (fun p ↦ decide (p.1 < pivPair.1)) := by
      rw [← hperm.countP_eq, List.countP_append, List.countP_append,
        List.countP_eq_length.mpr (fun p hp ↦ by simp [hall_lt p hp]),
        List.countP_eq_zero.mpr (fun p hp ↦ by simp [hall_eq p hp]),
        List.countP_eq_zero.mpr (fun p hp ↦ by simp [le_of_lt (hall_gt p hp)])]
      omega
    have hr1 : bps.countP (fun x ↦ decide (x.1 < pivPair.1)) ≤ bps.length / 2 := hpiv_rank.1
    omega
  have hgt_half : gtL.length ≤ bps.length / 2 := by
    have hcnt : ltL.length + eqL.length = bps.countP (fun p ↦ decide (p.1 ≤ pivPair.1)) := by
      rw [← hperm.countP_eq, List.countP_append, List.countP_append,
        List.countP_eq_length.mpr (fun p hp ↦ by simp [le_of_lt (hall_lt p hp)]),
        List.countP_eq_length.mpr (fun p hp ↦ by simp [hall_eq p hp]),
        List.countP_eq_zero.mpr (fun p hp ↦ by simp [hall_gt p hp])]
      omega
    have hr2 : bps.length / 2 < bps.countP (fun x ↦ decide (x.1 ≤ pivPair.1)) := hpiv_rank.2
    omega
  have hlt_lt : ltL.length < bps.length := by omega
  have hgt_lt : gtL.length < bps.length := by omega
  exact ⟨hlt_half, hgt_half, hlt_lt, hgt_lt⟩

theorem min1DLoopTimed_steps_le :
    ∀ (m : ℕ) (sCur : ℚ) (bps : List (DualQ × ℚ)), bps.length = m →
      (min1DLoopTimed sCur bps).steps ≤ 2010 * bps.length + 5 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro sCur bps hlen
    subst hlen
    by_cases he : bps.length = 0
    · rw [min1DLoopTimed]; simp [he]
    · have hpos_len : 0 < bps.length := Nat.pos_of_ne_zero he
      obtain ⟨hlt_half, hgt_half, hlt_lt, hgt_lt⟩ := min1D_partition_halves bps hpos_len
      set pivSel := bfprtSelectTimed Prod.fst (0, 0) bps (bps.length / 2)
      set part := partitionBpsTimed pivSel.val.1 bps
      have hpiv_steps : pivSel.steps ≤ 1000 * bps.length + 1 :=
        bfprtSelectTimed_steps_le Prod.fst (0, 0) bps (bps.length / 2)
      have hpart_steps : part.steps = bps.length := partitionBpsTimed_steps pivSel.val.1 bps
      by_cases h1 : sCur + part.val.2.2.2.1 ≤ 0
      · have hw1' : sCur + (partitionBpsTimed (bfprtSelectTimed Prod.fst (0, 0) bps
            (bps.length / 2)).val.1 bps).val.2.2.2.1 ≤ 0 := h1
        by_cases h2 : 0 ≤ sCur + part.val.2.2.2.1 + part.val.2.2.2.2
        · have hw2' : 0 ≤ sCur + (partitionBpsTimed (bfprtSelectTimed Prod.fst (0, 0) bps
              (bps.length / 2)).val.1 bps).val.2.2.2.1 +
              (partitionBpsTimed (bfprtSelectTimed Prod.fst (0, 0) bps
                (bps.length / 2)).val.1 bps).val.2.2.2.2 := h2
          conv_lhs => rw [min1DLoopTimed]
          simp only [he, ↓reduceDIte, Timed.bind_steps, hw1', ↓reduceIte, hw2',
            Timed.tick_steps, Timed.pure_steps]
          change pivSel.steps + (part.steps + 1) ≤ 2010 * bps.length + 5
          omega
        · have hw2' : ¬ 0 ≤ sCur + (partitionBpsTimed (bfprtSelectTimed Prod.fst (0, 0) bps
              (bps.length / 2)).val.1 bps).val.2.2.2.1 +
              (partitionBpsTimed (bfprtSelectTimed Prod.fst (0, 0) bps
                (bps.length / 2)).val.1 bps).val.2.2.2.2 := h2
          have hgt_lt' : (partitionBpsTimed (bfprtSelectTimed Prod.fst (0, 0) bps
              (bps.length / 2)).val.1 bps).val.2.2.1.length < bps.length := hgt_lt
          have ih_gt := ih part.val.2.2.1.length hgt_lt
            (sCur + part.val.2.2.2.1 + part.val.2.2.2.2) part.val.2.2.1 rfl
          conv_lhs => rw [min1DLoopTimed]
          simp only [he, ↓reduceDIte, Timed.bind_steps, hw1', ↓reduceIte, hw2', hgt_lt']
          change pivSel.steps + (part.steps +
            (min1DLoopTimed (sCur + part.val.2.2.2.1 + part.val.2.2.2.2) part.val.2.2.1).steps) ≤
            2010 * bps.length + 5
          omega
      · have hw1' : ¬ sCur + (partitionBpsTimed (bfprtSelectTimed Prod.fst (0, 0) bps
            (bps.length / 2)).val.1 bps).val.2.2.2.1 ≤ 0 := h1
        have hlt_lt' : (partitionBpsTimed (bfprtSelectTimed Prod.fst (0, 0) bps
            (bps.length / 2)).val.1 bps).val.1.length < bps.length := hlt_lt
        have ih_lt := ih part.val.1.length hlt_lt sCur part.val.1 rfl
        conv_lhs => rw [min1DLoopTimed]
        simp only [he, ↓reduceDIte, Timed.bind_steps, hw1', ↓reduceIte, hlt_lt']
        change pivSel.steps + (part.steps + (min1DLoopTimed sCur part.val.1).steps) ≤
          2010 * bps.length + 5
        omega

private lemma min1DStage1_steps (lo hi : Option DualQ) (s0 : ℚ) (bps : List (DualQ × ℚ)) :
    (min1DStage1 lo hi s0 bps).steps ≤ bps.length ∧
    (min1DStage1 lo hi s0 bps).val.2.2.length ≤ bps.length := by
  unfold min1DStage1
  cases lo with
  | some l =>
      have hcl := clipLoTimed_steps l bps
      have hcls := clipLoTimed_spec l bps
      rcases hc : (clipLoTimed l bps).val with ⟨gtL, wLe⟩
      rw [hc] at hcls
      simp only [Timed.bind_steps, Timed.bind_val, hc]
      split_ifs <;> simp only [Timed.pure_steps, Timed.pure_val, List.length_nil]
      · exact ⟨by omega, by omega⟩
      · exact ⟨by omega, by rw [hcls.1]; exact List.length_filter_le _ _⟩
  | none =>
      split_ifs
      · cases bps with
        | nil => simp
        | cons p ps =>
            have hm := (minBpTimed_spec 0 (p :: ps) (List.cons_ne_nil p ps)).1
            simp only [Timed.map_steps, Timed.map_val, List.length_nil]
            exact ⟨hm, by omega⟩
      · simp

private lemma min1DStage2_steps (lo hi : Option DualQ) (s1 : ℚ) (bps1 : List (DualQ × ℚ)) :
    (min1DStage2 lo hi s1 bps1).steps ≤ 2011 * bps1.length + 5 := by
  unfold min1DStage2
  cases hi with
  | some h =>
      have hch := clipHiTimed_steps h bps1
      have hchs := clipHiTimed_spec h bps1
      rcases hchv : (clipHiTimed h bps1).val with ⟨ltH, wLt⟩
      rw [hchv] at hchs
      have hltH_len : ltH.length ≤ bps1.length := by
        rw [hchs.1]; exact List.length_filter_le _ _
      simp only [Timed.bind_steps, hchv]
      split_ifs
      · simp only [Timed.pure_steps]; omega
      · have hl := min1DLoopTimed_steps_le ltH.length s1 ltH rfl; omega
  | none =>
      have hsw := (sumWTimed_spec bps1).2
      simp only [Timed.bind_steps]
      split_ifs
      · cases bps1 with
        | nil => simp only [Timed.pure_steps]; omega
        | cons p ps =>
            have hmax := (maxBpTimed_spec (lo.getD 0) (p :: ps) (List.cons_ne_nil p ps)).1
            dsimp only; omega
      · have hl := min1DLoopTimed_steps_le bps1.length s1 bps1 rfl; omega

theorem min1DLexTimed_steps_le (c : ℚ) (terms : List (DualQ × ℚ)) (lo hi : Option DualQ) :
    (min1DLexTimed c terms lo hi).steps ≤ 2020 * terms.length + 10 := by
  unfold min1DLexTimed
  have hprep := prepTerms1D_steps_le c terms
  have hprep_spec := prepTerms1D_spec c terms
  rcases hpr : (prepTerms1D c terms).val with ⟨const0, s0, bps⟩
  rw [hpr] at hprep_spec
  dsimp only at hprep_spec
  have hlen : bps.length ≤ terms.length := hprep_spec.1
  obtain ⟨h1s, h1len⟩ := min1DStage1_steps lo hi s0 bps
  set res1 := (min1DStage1 lo hi s0 bps).val
  set st2 := match res1.1 with
    | some xstar => Timed.pure xstar
    | none => min1DStage2 lo hi res1.2.1 res1.2.2
  have h2s : st2.steps ≤ 2011 * bps.length + 5 := by
    dsimp only [st2]
    cases res1.1 with
    | some _ => simp
    | none => exact le_trans (min1DStage2_steps lo hi _ _) (by nlinarith [h1len])
  have hev := (evalObj1DTimed_spec c terms st2.val).2
  simp only [Timed.bind_steps, Timed.map_steps, hpr]
  change (prepTerms1D c terms).steps +
    ((min1DStage1 lo hi s0 bps).steps + (st2.steps + (evalObj1DTimed c terms st2.val).steps)) ≤
    2020 * terms.length + 10
  omega

private lemma dualQ_sub_nonneg {a b : DualQ} (h : a ≤ b) : 0 ≤ b - a := by
  rcases h with h1 | ⟨h1, h2⟩
  · exact Or.inl (by simp; linarith)
  · exact Or.inr ⟨by simp [h1], by simp; linarith⟩

private lemma dualQ_scale_nonpos_of_nonpos_of_nonneg {q : ℚ} (hq : q ≤ 0) {a : DualQ}
    (ha : 0 ≤ a) : DualQ.scale q a ≤ 0 := by
  rcases eq_or_lt_of_le hq with rfl | hneg
  · simp [DualQ.zero_scale]
  · rcases ha with h1 | ⟨h1, h2⟩
    · simp only [DualQ.zero_val] at h1
      exact Or.inl (by simp; nlinarith)
    · simp only [DualQ.zero_val, DualQ.zero_eps] at h1 h2
      exact Or.inr ⟨by simp [h1.symm], by simp; nlinarith⟩

private lemma sumW_filter_le_add_gt (l : DualQ) :
    ∀ bps : List (DualQ × ℚ),
      sumW (bps.filter (fun p ↦ decide (p.1 ≤ l))) +
        sumW (bps.filter (fun p ↦ decide (l < p.1))) = sumW bps
  | [] => by simp [sumW]
  | p :: ps => by
      have ih := sumW_filter_le_add_gt l ps
      simp only [List.filter_cons, sumW] at ih ⊢
      by_cases hpl : p.1 ≤ l
      · have hnot : ¬ l < p.1 := not_lt_of_ge hpl
        simp only [hpl, decide_true, ↓reduceIte, hnot, decide_false, Bool.false_eq_true,
          List.map_cons, List.sum_cons]
        linarith
      · have hlt : l < p.1 := lt_of_not_ge hpl
        simp only [hpl, decide_false, Bool.false_eq_true, ↓reduceIte, hlt, decide_true,
          List.map_cons, List.sum_cons]
        linarith

private lemma foldl_bps_nonneg (l : List (DualQ × ℚ)) (hpos : ∀ p ∈ l, 0 < p.2) (x : DualQ) :
    0 ≤ (l.map fun p ↦ DualQ.scale p.2 (max 0 (x - p.1))).foldl (· + ·) 0 := by
  induction l with
  | nil => exact le_rfl
  | cons p ps ih =>
      simp only [List.map_cons, foldl_add_cons]
      simpa [DualQ.zero_add] using DualQ.add_le_add
        (DualQ.scale_nonneg_of_nonneg (le_of_lt (hpos p (by simp))) (le_max_left 0 _))
        (ih (fun q hq ↦ hpos q (by simp [hq])))

private lemma foldl_bps_zero (l : List (DualQ × ℚ)) (x₀ : DualQ) (hle : ∀ p ∈ l, x₀ ≤ p.1) :
    (l.map fun p ↦ DualQ.scale p.2 (max 0 (x₀ - p.1))).foldl (· + ·) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons p ps ih =>
      have hle_p : x₀ - p.1 ≤ 0 := by
        rcases hle p (by simp) with h1 | ⟨h1, h2⟩
        · exact Or.inl (by simp; linarith)
        · exact Or.inr ⟨by simp [h1], by simp; linarith⟩
      simp only [List.map_cons, foldl_add_cons, max_eq_left hle_p, DualQ.scale_zero]
      simpa [DualQ.zero_add] using ih (fun q hq ↦ hle q (by simp [hq]))

private lemma evalBps1D_le_of_all_ge (s1 : ℚ) (hs1 : 0 ≤ s1) (bps : List (DualQ × ℚ))
    (hpos : ∀ p ∈ bps, 0 < p.2) (x₀ : DualQ) (hle : ∀ p ∈ bps, x₀ ≤ p.1)
    {x : DualQ} (hx : x₀ ≤ x) :
    evalBps1D s1 bps x₀ ≤ evalBps1D s1 bps x := by
  have hs : DualQ.scale s1 x₀ ≤ DualQ.scale s1 x := DualQ.scale_le_scale_of_nonneg hs1 hx
  have hzero := foldl_bps_zero bps x₀ hle
  have hnn := foldl_bps_nonneg bps hpos x
  simp only [evalBps1D_def, hzero, DualQ.add_zero]
  simpa [DualQ.add_zero] using DualQ.add_le_add hs hnn

private lemma sum_bps_le_sub (x h : DualQ) :
    ∀ ltH : List (DualQ × ℚ),
      (∀ p ∈ ltH, 0 < p.2) →
      (∀ p ∈ ltH, p.1 ≤ h) →
      (ltH.map fun p ↦ DualQ.scale p.2 (max 0 (h - p.1))).foldl (· + ·) 0 ≤
        DualQ.scale (sumW ltH) (h - x) +
          (ltH.map fun p ↦ DualQ.scale p.2 (max 0 (x - p.1))).foldl (· + ·) 0
  | [], _, _ => by simp [sumW, DualQ.zero_scale, DualQ.add_zero]
  | p :: ps, hpos, hle => by
      have ih := sum_bps_le_sub x h ps (fun q hq ↦ hpos q (by simp [hq]))
        (fun q hq ↦ hle q (by simp [hq]))
      have hp0 : 0 ≤ h - p.1 := dualQ_sub_nonneg (hle p (by simp))
      have hp_eq : max 0 (h - p.1) = h - p.1 := max_eq_right hp0
      have hterm : h - p.1 ≤ (h - x) + max 0 (x - p.1) := by
        have hsplit : h - p.1 = (h - x) + (x - p.1) := by ext <;> simp
        rw [hsplit]
        exact DualQ.add_le_add_left (le_max_right 0 (x - p.1)) (h - x)
      have hsc : DualQ.scale p.2 (h - p.1) ≤
          DualQ.scale p.2 (h - x) + DualQ.scale p.2 (max 0 (x - p.1)) := by
        rw [← DualQ.scale_add]
        exact DualQ.scale_le_scale_of_nonneg (le_of_lt (hpos p (by simp))) hterm
      simp only [List.map_cons, foldl_add_cons, hp_eq, sumW, List.sum_cons, DualQ.add_scale]
      have hsum := DualQ.add_le_add hsc ih
      have heq_rhs :
          DualQ.scale p.2 (h - x) + DualQ.scale p.2 (max 0 (x - p.1)) +
            (DualQ.scale (sumW ps) (h - x) +
              (ps.map fun q ↦ DualQ.scale q.2 (max 0 (x - q.1))).foldl (· + ·) 0) =
          DualQ.scale p.2 (h - x) + DualQ.scale (sumW ps) (h - x) +
            (DualQ.scale p.2 (max 0 (x - p.1)) +
              (ps.map fun q ↦ DualQ.scale q.2 (max 0 (x - q.1))).foldl (· + ·) 0) := by
        ext <;> simp <;> ring
      rwa [heq_rhs] at hsum

private lemma evalBps1D_le_hi (s1 : ℚ) (h : DualQ) (ltH : List (DualQ × ℚ))
    (hpos : ∀ p ∈ ltH, 0 < p.2) (hle : ∀ p ∈ ltH, p.1 ≤ h)
    (hsl : s1 + sumW ltH ≤ 0) {x : DualQ} (hx : x ≤ h) :
    evalBps1D s1 ltH h ≤ evalBps1D s1 ltH x := by
  have hsum := sum_bps_le_sub x h ltH hpos hle
  have h1 := DualQ.add_le_add_left hsum (DualQ.scale s1 h)
  have hnonpos : DualQ.scale (s1 + sumW ltH) (h - x) ≤ 0 :=
    dualQ_scale_nonpos_of_nonpos_of_nonneg hsl (dualQ_sub_nonneg hx)
  have heq_rhs :
      DualQ.scale s1 h + (DualQ.scale (sumW ltH) (h - x) +
        (ltH.map fun p ↦ DualQ.scale p.2 (max 0 (x - p.1))).foldl (· + ·) 0) =
      DualQ.scale (s1 + sumW ltH) (h - x) + evalBps1D s1 ltH x := by
    simp only [evalBps1D_def]
    ext <;> simp <;> ring
  rw [heq_rhs] at h1
  have h2 : DualQ.scale (s1 + sumW ltH) (h - x) + evalBps1D s1 ltH x ≤ evalBps1D s1 ltH x := by
    simpa [DualQ.zero_add] using DualQ.add_le_add hnonpos (le_refl (evalBps1D s1 ltH x))
  exact le_trans h1 h2

private lemma sumW_filter_lt_le_le (m : DualQ) :
    ∀ l : List (DualQ × ℚ), (∀ u ∈ l, 0 < u.2) →
      sumW (l.filter (fun r ↦ decide (r.1 < m))) ≤
        sumW (l.filter (fun r ↦ decide (r.1 ≤ m)))
  | [], _ => by simp [sumW]
  | r :: rs, hr => by
      have ih := sumW_filter_lt_le_le m rs (fun u hu ↦ hr u (by simp [hu]))
      simp only [List.filter_cons, sumW] at ih ⊢
      by_cases hrm : r.1 < m
      · have hrle : r.1 ≤ m := le_of_lt hrm
        simp only [hrm, decide_true, ↓reduceIte, hrle, List.map_cons, List.sum_cons]
        linarith
      · by_cases hrle : r.1 ≤ m
        · simp only [hrm, decide_false, Bool.false_eq_true, ↓reduceIte, hrle, decide_true,
            List.map_cons, List.sum_cons]
          linarith [hr r (by simp)]
        · simp only [hrm, decide_false, Bool.false_eq_true, ↓reduceIte, hrle]
          exact ih

private lemma min1DStage2_spec (lo hi : Option DualQ) (s1 : ℚ) (bps1 : List (DualQ × ℚ))
    (hs1 : s1 < 0) (hpos1 : ∀ p ∈ bps1, 0 < p.2)
    (hgtL : ∀ l, lo = some l → ∀ p ∈ bps1, l < p.1)
    (hcoerc_hi1 : hi = none → 0 ≤ s1 + sumW bps1)
    (hne : ∃ x : DualQ, InInterval lo hi x) :
    let xstar := (min1DStage2 lo hi s1 bps1).val
    InInterval lo hi xstar ∧
    ∀ x : DualQ, InInterval lo hi x → evalBps1D s1 bps1 xstar ≤ evalBps1D s1 bps1 x := by
  unfold min1DStage2
  cases hi with
  | some h =>
      have hchs := clipHiTimed_spec h bps1
      rcases hchv : (clipHiTimed h bps1).val with ⟨ltH, wLt⟩
      rw [hchv] at hchs
      dsimp only at hchs
      have hch_w : wLt = sumW ltH := by rw [hchs.2, hchs.1]
      by_cases hsl : s1 + wLt ≤ 0
      · simp only [Timed.bind_val, hchv, hsl, ↓reduceIte, Timed.pure_val]
        refine ⟨⟨fun l hl ↦ by
          obtain ⟨w, hw1, hw2⟩ := hne
          exact le_trans (hw1 l hl) (hw2 h rfl),
          fun h' hh' ↦ by injection hh' with heq; subst heq; exact le_rfl⟩, ?_⟩
        intro x hx
        have hxh : x ≤ h := hx.2 h rfl
        rw [evalBps1D_clipHi s1 h bps1 hpos1 h le_rfl,
          evalBps1D_clipHi s1 h bps1 hpos1 x hxh, ← hchs.1]
        apply evalBps1D_le_hi s1 h ltH
        · intro p hp; rw [hchs.1] at hp; exact hpos1 p (List.mem_of_mem_filter hp)
        · intro p hp; rw [hchs.1] at hp
          exact le_of_lt (of_decide_eq_true (List.mem_filter.mp hp).2)
        · rw [← hch_w]; exact hsl
        · exact hxh
      · have hsl_pos : 0 < s1 + sumW ltH := by
          have := lt_of_not_ge hsl; rw [← hch_w]; exact this
        have hlt_ne : ltH ≠ [] := by
          intro hnil; rw [hnil] at hsl_pos; simp [sumW] at hsl_pos; linarith
        have hloop := (min1DLoopTimed_spec ltH.length s1 ltH rfl).2
          (List.length_pos_of_ne_nil hlt_ne)
          (fun p hp ↦ by rw [hchs.1] at hp; exact hpos1 p (List.mem_of_mem_filter hp))
          hs1 hsl_pos
        rcases hloop with ⟨_, ⟨q, hq_mem, hqx⟩, hqL, hqR⟩
        have hq_mem' : q ∈ bps1 ∧ q.1 < h := by
          rw [hchs.1, List.mem_filter] at hq_mem
          exact ⟨hq_mem.1, of_decide_eq_true hq_mem.2⟩
        simp only [Timed.bind_val, hchv, hsl, ↓reduceIte]
        set xstar := (min1DLoopTimed s1 ltH).val
        have hxstar_lt : xstar < h := by rw [hqx]; exact hq_mem'.2
        refine ⟨⟨fun l hl ↦ by rw [hqx]; exact le_of_lt (hgtL l hl q hq_mem'.1),
          fun h' hh' ↦ by injection hh' with heq; subst heq; exact le_of_lt hxstar_lt⟩, ?_⟩
        intro x hx
        have hxh : x ≤ h := hx.2 h rfl
        rw [evalBps1D_clipHi s1 h bps1 hpos1 xstar (le_of_lt hxstar_lt),
          evalBps1D_clipHi s1 h bps1 hpos1 x hxh, ← hchs.1]
        exact evalBps1D_ge_of_slope
          (fun p hp ↦ by rw [hchs.1] at hp; exact hpos1 p (List.mem_of_mem_filter hp))
          xstar hqL hqR x
  | none =>
      have hco := hcoerc_hi1 rfl
      have hsw := (sumWTimed_spec bps1).1
      by_cases hsl : s1 + (sumWTimed bps1).val ≤ 0
      · simp only [Timed.bind_val, hsl, ↓reduceIte]
        have hsum_pos : 0 < sumW bps1 := by linarith
        cases hbps : bps1 with
        | nil => rw [hbps] at hsum_pos; simp [sumW] at hsum_pos
        | cons p ps =>
            rw [hbps] at hsw hsl hco
            have hmax := maxBpTimed_spec (lo.getD 0) (p :: ps) (List.cons_ne_nil p ps)
            rcases hmax with ⟨_, ⟨q, hq_mem, hqm⟩, hall_le⟩
            set m := (maxBpTimed (lo.getD 0) (p :: ps)).val
            have hp_pos : ∀ r ∈ p :: ps, 0 < r.2 := fun r hr ↦ hpos1 r (hbps ▸ hr)
            have hf_eq : (p :: ps).filter (fun r ↦ decide (r.1 ≤ m)) = p :: ps :=
              List.filter_eq_self.mpr fun r hr ↦ by simp [hall_le r hr]
            refine ⟨⟨fun l hl ↦ by
              rw [hqm]; exact le_of_lt (hgtL l hl q (hbps ▸ hq_mem)),
              fun _ hh ↦ by simp at hh⟩, fun x _ ↦ ?_⟩
            apply evalBps1D_ge_of_slope hp_pos m
            · have hle_sub := sumW_filter_lt_le_le m (p :: ps) hp_pos
              rw [hf_eq] at hle_sub
              linarith
            · rw [hf_eq]; linarith
      · simp only [Timed.bind_val, hsl, ↓reduceIte]
        have hsl_pos : 0 < s1 + sumW bps1 := by linarith [hsw]
        have hne_bps : bps1 ≠ [] := by
          intro hnil; rw [hnil] at hsl_pos; simp [sumW] at hsl_pos; linarith
        have hloop := (min1DLoopTimed_spec bps1.length s1 bps1 rfl).2
          (List.length_pos_of_ne_nil hne_bps) hpos1 hs1 hsl_pos
        rcases hloop with ⟨_, ⟨q, hq_mem, hqx⟩, hqL, hqR⟩
        set xstar := (min1DLoopTimed s1 bps1).val
        refine ⟨⟨fun l hl ↦ by rw [hqx]; exact le_of_lt (hgtL l hl q hq_mem),
          fun _ hh ↦ by simp at hh⟩, fun x _ ↦ evalBps1D_ge_of_slope hpos1 xstar hqL hqR x⟩

private lemma min1DStage1_zero_slope (hi : Option DualQ) (bps : List (DualQ × ℚ))
    (hpos : ∀ p ∈ bps, 0 < p.2) :
    let res := (min1DStage1 none hi 0 bps).val
    (∀ xstar, res.1 = some xstar →
      InInterval none hi xstar ∧
      ∀ x : DualQ, InInterval none hi x → evalBps1D 0 bps xstar ≤ evalBps1D 0 bps x) ∧
    res.1 ≠ none := by
  unfold min1DStage1
  cases hbps : bps with
  | nil =>
      simp only [le_refl, ↓reduceIte, Timed.pure_val]
      refine ⟨fun xstar hx ↦ ?_, fun h ↦ by simp at h⟩
      injection hx with hxl; subst hxl
      refine ⟨⟨fun _ hl ↦ by simp at hl, fun h hh ↦ by
        simp only [hh, Option.getD_some, le_refl]⟩, fun x _ ↦ ?_⟩
      simp [evalBps1D_def, DualQ.zero_scale]
  | cons p ps =>
      have hm := minBpTimed_spec 0 (p :: ps) (List.cons_ne_nil p ps)
      set m := (minBpTimed 0 (p :: ps)).val
      simp only [le_refl, ↓reduceIte, Timed.map_val]
      refine ⟨fun xstar hx ↦ ?_, fun h ↦ by simp at h⟩
      injection hx with hxl; subst hxl
      have hp_pos : ∀ q ∈ p :: ps, 0 < q.2 := fun q hq ↦ hpos q (hbps ▸ hq)
      cases hi with
      | none =>
          refine ⟨⟨fun _ hl ↦ by simp at hl, fun _ hh ↦ by simp at hh⟩, fun x _ ↦ ?_⟩
          apply evalBps1D_ge_of_slope hp_pos m
          · have hf : (p :: ps).filter (fun q ↦ decide (q.1 < m)) = [] :=
              List.filter_eq_nil_iff.mpr fun q hq ↦ by simp [hm.2.2 q hq]
            rw [hf]; simp [sumW]
          · have hnn := sumW_nonneg (l := (p :: ps).filter fun q ↦ decide (q.1 ≤ m))
              (fun q hq ↦ hp_pos q (List.mem_of_mem_filter hq))
            linarith
      | some h =>
          refine ⟨⟨fun _ hl ↦ by simp at hl, fun h' hh' ↦ by
            injection hh' with hh; subst hh; exact min_le_right m h⟩, fun x _ ↦ ?_⟩
          have hmin_ge : ∀ q ∈ p :: ps, min m h ≤ q.1 := fun q hq ↦
            le_trans (min_le_left m h) (hm.2.2 q hq)
          simp only [evalBps1D_def, DualQ.zero_scale, DualQ.zero_add]
          rw [foldl_bps_zero (p :: ps) (min m h) hmin_ge]
          exact foldl_bps_nonneg (p :: ps) hp_pos x

private lemma min1DStage1_spec (lo hi : Option DualQ) (s0 : ℚ) (bps : List (DualQ × ℚ))
    (hpos : ∀ p ∈ bps, 0 < p.2)
    (hne : ∃ x : DualQ, InInterval lo hi x)
    (hcoerc_lo : lo = none → s0 ≤ 0)
    (hcoerc_hi : hi = none → 0 ≤ s0 + sumW bps) :
    let res := (min1DStage1 lo hi s0 bps).val
    (∀ xstar, res.1 = some xstar →
      InInterval lo hi xstar ∧
      ∀ x : DualQ, InInterval lo hi x → evalBps1D s0 bps xstar ≤ evalBps1D s0 bps x) ∧
    (res.1 = none →
      res.2.1 < 0 ∧
      (∀ p ∈ res.2.2, 0 < p.2) ∧
      (∀ l, lo = some l → ∀ p ∈ res.2.2, l < p.1) ∧
      (hi = none → 0 ≤ res.2.1 + sumW res.2.2) ∧
      (∀ y z, InInterval lo hi y → InInterval lo hi z →
        evalBps1D res.2.1 res.2.2 y ≤ evalBps1D res.2.1 res.2.2 z →
        evalBps1D s0 bps y ≤ evalBps1D s0 bps z)) := by
  cases lo with
  | some l =>
      unfold min1DStage1
      have hcls := clipLoTimed_spec l bps
      rcases hcv : (clipLoTimed l bps).val with ⟨gtL, wLe⟩
      rw [hcv] at hcls
      dsimp only at hcls
      by_cases hs1 : 0 ≤ s0 + wLe
      · simp only [Timed.bind_val, hcv, hs1, ↓reduceIte, Timed.pure_val]
        refine ⟨fun xstar hx ↦ ?_, fun h ↦ by simp at h⟩
        injection hx with hxl; subst hxl
        refine ⟨⟨fun l' hl' ↦ by injection hl' with h; subst h; exact le_rfl,
          fun h' hh' ↦ by
            obtain ⟨w, hw1, hw2⟩ := hne
            exact le_trans (hw1 l rfl) (hw2 h' hh')⟩, fun x hx ↦ ?_⟩
        obtain ⟨cLo, hcLo⟩ := evalBps1D_clipLo s0 l bps hpos l le_rfl
        rw [hcLo l le_rfl, hcLo x (hx.1 l rfl), ← hcls.1, ← hcls.2]
        exact DualQ.add_le_add_left (evalBps1D_le_of_all_ge (s0 + wLe) hs1 gtL
          (fun p hp ↦ by rw [hcls.1] at hp; exact hpos p (List.mem_of_mem_filter hp))
          l (fun p hp ↦ by
            rw [hcls.1] at hp
            exact le_of_lt (of_decide_eq_true (List.mem_filter.mp hp).2))
          (hx.1 l rfl)) cLo
      · simp only [Timed.bind_val, hcv, hs1, ↓reduceIte, Timed.pure_val]
        refine ⟨fun _ h ↦ by simp at h, fun _ ↦ ?_⟩
        refine ⟨lt_of_not_ge hs1,
          fun p hp ↦ by rw [hcls.1] at hp; exact hpos p (List.mem_of_mem_filter hp),
          fun l' hl' p hp ↦ by
            injection hl' with heq; subst heq; rw [hcls.1] at hp
            exact of_decide_eq_true (List.mem_filter.mp hp).2,
          fun hhi ↦ by
            have h0 := hcoerc_hi hhi
            have hsplit := sumW_filter_le_add_gt l bps
            rw [← hcls.2, ← hcls.1] at hsplit
            linarith,
          fun y z hy hz hyz ↦ ?_⟩
        obtain ⟨cLo, hcLo⟩ := evalBps1D_clipLo s0 l bps hpos l le_rfl
        rw [hcLo y (hy.1 l rfl), hcLo z (hz.1 l rfl), ← hcls.1, ← hcls.2]
        exact DualQ.add_le_add_left hyz cLo
  | none =>
      have hs0_le : s0 ≤ 0 := hcoerc_lo rfl
      by_cases hs0_ge : 0 ≤ s0
      · have hs0_eq : s0 = 0 := le_antisymm hs0_le hs0_ge
        subst hs0_eq
        have hz := min1DStage1_zero_slope hi bps hpos
        exact ⟨hz.1, fun h ↦ absurd h hz.2⟩
      · unfold min1DStage1
        simp only [hs0_ge, ↓reduceIte, Timed.pure_val]
        refine ⟨fun _ h ↦ by simp at h, fun _ ↦ ?_⟩
        exact ⟨lt_of_not_ge hs0_ge, hpos, fun _ hl ↦ by simp at hl, hcoerc_hi,
          fun _ _ _ _ h ↦ h⟩

/-- Correctness of `min1DLexTimed`: assuming `[lo, hi]` is nonempty and `evalObj1D c terms`
is bounded below on `[lo, hi]` (slope at `-∞` is `≤ 0` if `lo = none`, and slope at `+∞` is `≥ 0`
if `hi = none`), `(min1DLexTimed c terms lo hi).val` returns `(x*, val*)` attaining the global
minimum of `evalObj1D c terms` over `[lo, hi]`. -/
theorem min1DLexTimed_spec (c : ℚ) (terms : List (DualQ × ℚ)) (lo hi : Option DualQ)
    (hne : ∃ x : DualQ, InInterval lo hi x)
    (hcoerc_lo : lo = none →
      (prepTerms1D c terms).val.2.1 ≤ 0)
    (hcoerc_hi : hi = none →
      0 ≤ (prepTerms1D c terms).val.2.1 + sumW (prepTerms1D c terms).val.2.2) :
    let res := (min1DLexTimed c terms lo hi).val
    InInterval lo hi res.1 ∧
    res.2 = evalObj1D c terms res.1 ∧
    ∀ x : DualQ, InInterval lo hi x → res.2 ≤ evalObj1D c terms x := by
  have hprep_spec := prepTerms1D_spec c terms
  rcases hpr : (prepTerms1D c terms).val with ⟨const0, s0, bps⟩
  rw [hpr] at hprep_spec hcoerc_lo hcoerc_hi
  obtain ⟨_, hpos, heval_obj⟩ := hprep_spec
  dsimp only at hcoerc_lo hcoerc_hi heval_obj
  have hobj_le : ∀ x₀ x : DualQ,
      (evalBps1D s0 bps x₀ ≤ evalBps1D s0 bps x) →
      evalObj1D c terms x₀ ≤ evalObj1D c terms x := by
    intro x₀ x hle; rw [heval_obj x₀, heval_obj x]; exact DualQ.add_le_add_left hle const0
  have hs1 := min1DStage1_spec lo hi s0 bps hpos hne hcoerc_lo hcoerc_hi
  rcases hst1 : (min1DStage1 lo hi s0 bps).val with ⟨done1, s1, bps1⟩
  rw [hst1] at hs1
  dsimp only at hs1
  cases done1 with
  | some xstar =>
      have heq1 : (min1DLexTimed c terms lo hi).val.1 = xstar := by
        unfold min1DLexTimed
        simp only [Timed.bind_val, Timed.map_val, hpr, hst1, Timed.pure_val]
      have heq2 : (min1DLexTimed c terms lo hi).val.2 = evalObj1D c terms xstar := by
        unfold min1DLexTimed
        simp only [Timed.bind_val, Timed.map_val, hpr, hst1, Timed.pure_val]
        exact (evalObj1DTimed_spec c terms xstar).1
      have hx := hs1.1 xstar rfl
      refine ⟨by rw [heq1]; exact hx.1, by rw [heq1, heq2], fun x hxi ↦ ?_⟩
      rw [heq2]
      exact hobj_le _ x (hx.2 x hxi)
  | none =>
      obtain ⟨hs1_neg, hpos1, hgtL, hco1, hred⟩ := hs1.2 rfl
      have hs2 := min1DStage2_spec lo hi s1 bps1 hs1_neg hpos1 hgtL hco1 hne
      have heq1 : (min1DLexTimed c terms lo hi).val.1 =
          (min1DStage2 lo hi s1 bps1).val := by
        unfold min1DLexTimed
        simp only [Timed.bind_val, Timed.map_val, hpr, hst1]
      have heq2 : (min1DLexTimed c terms lo hi).val.2 =
          evalObj1D c terms (min1DStage2 lo hi s1 bps1).val := by
        unfold min1DLexTimed
        simp only [Timed.bind_val, Timed.map_val, hpr, hst1]
        exact (evalObj1DTimed_spec c terms (min1DStage2 lo hi s1 bps1).val).1
      refine ⟨by rw [heq1]; exact hs2.1, by rw [heq1, heq2], fun x hxi ↦ ?_⟩
      rw [heq2]
      exact hobj_le _ x (hred _ x hs2.1 hxi (hs2.2 x hxi))

end Papers.arxiv_2609_17713
