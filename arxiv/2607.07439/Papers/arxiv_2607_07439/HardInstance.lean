module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Konrad, Kheeran K. Naidu, Archie
   Walton, Eric Wang, "On the Assadi Liu Tarjan Auction Algorithm for Bipartite Matching:
   Simplification, Alternative Analysis, and Hard Instance", arXiv:2607.07439,
   https://arxiv.org/abs/2607.07439. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_07439.HardPath

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Sweeps and Quadratic Round Lower Bounds on the Path-Graph Hard Instance

This module completes the formalization of Section 4 (`sec:lb`, `main.tex:466-648`) of Konrad,
Naidu, Walton, and Wang (`arXiv:2607.07439`), building on the path graph and four setup rounds
from `Papers.arxiv_2607_07439.HardPath`.

## Main definitions

* `hardRounds`: exact round count `3 * x ^ 2 - 2 * x + 3` executed before reaching the unique
  maximum matching on the `(6x - 2)`-vertex path graph.

## Main results

* `hardPath_execution_exists`: for every `x ≥ 2`, there exists a valid execution of Algorithm 1
  lasting `hardRounds x = 3x^2 - 2x + 3` rounds where every round `r < hardRounds x` has
  `|M_r| ≤ 3x - 2`, round `hardRounds x` achieves `hardPathMaxMatching x`, and every counter
  satisfies `c_r(b) ≤ 2x`.
* `alt_lower_bound_max_matching`: **Theorem 4** (`lem:lower_max`, `main.tex:628-636`), proving
  that Algorithm 1 requires `Ω(n^2)` rounds (`> n^2 / 12` rounds on `n = 6x - 2` vertices) to
  return a maximum matching.
* `alt_lower_bound_approx`: **Corollary 5** (`main.tex:641-648`), proving that Algorithm 1
  requires `Ω(1 / ε^2)` rounds (`≥ 1 / (8 * ε^2)` rounds for all `0 < ε < 1 / 5`) to return a
  `(1 - ε)`-approximation, both without and with the freezing mechanism (`c(b) ≤ 3 / ε` and
  `c(b) < 3 / ε`).
-/

public section

namespace Papers.arxiv_2607_07439

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Algorithms.Online.BipartiteMatching

section SweepsAndLowerBounds

/-! ### Rightward and Leftward Sweep Segments (`main.tex:472-484`, Figure 2) -/

private theorem sweep_right_from {x : ℕ} (hx : 2 ≤ x) (maxCost : ℕ) :
    ∀ (d : ℕ) (u : Fin (3 * x - 1)) (c : Fin (3 * x - 1) → ℕ)
      (_hu : u.1 + d = 3 * x - 2),
      (∀ hd : 0 < d, c ⟨u.1 + 1, by omega⟩ ≤ c u) →
      (∀ i : Fin (3 * x - 1), u.1 < i.1 → ∀ hi : i.1 < 3 * x - 2,
        c i ≤ c ⟨i.1 + 1, by omega⟩ ∧ c ⟨i.1 + 1, by omega⟩ ≤ c i + 1) →
      (∀ i : Fin (3 * x - 1), i.1 ≤ u.1 → c i ≤ maxCost) →
      (∀ i : Fin (3 * x - 1), u.1 < i.1 → c i + 1 ≤ maxCost) →
      ALTSegment (hardPathGraph x)
        ⟨holeMatching x u, c⟩
        ⟨holeMatching x ⟨3 * x - 2, by omega⟩, fun i ↦ if u.1 < i.1 then c i + 1 else c i⟩
        d (3 * x - 2) maxCost := by
  intro d
  induction d with
  | zero =>
    intro u c hu _ _ hb1 _
    have hu_eq : u = ⟨3 * x - 2, by omega⟩ := Fin.ext (by omega)
    have hfun : (fun i : Fin (3 * x - 1) ↦ if u.1 < i.1 then c i + 1 else c i) = c := by
      funext i
      rw [ite_eq_right (by omega)]
    rw [hfun, hu_eq]
    exact ALTSegment.refl fun i ↦ hb1 i (by omega)
  | succ d ih =>
    intro u c hu hC1 hC2 hb1 hb2
    have hult : u.1 < 3 * x - 2 := by omega
    let u' : Fin (3 * x - 1) := ⟨u.1 + 1, by omega⟩
    let c' : Fin (3 * x - 1) → ℕ := Function.update c u' (c u' + 1)
    have hstep := step_hole_right u hult c (hC1 (Nat.succ_pos d))
    have hcost0 : ∀ i, c i ≤ maxCost := fun i ↦ by
      by_cases hi : i.1 ≤ u.1
      · exact hb1 i hi
      · have := hb2 i (by omega); omega
    have hcost1 : ∀ i, c' i ≤ maxCost := fun i ↦ by
      by_cases hi : i = u'
      · rw [hi]; simp only [c', Function.update_self]
        exact hb2 u' (by dsimp only [u']; omega)
      · simp only [c', Function.update_of_ne hi]
        exact hcost0 i
    have hseg1 : ALTSegment (hardPathGraph x) ⟨holeMatching x u, c⟩ ⟨holeMatching x u', c'⟩
        1 (3 * x - 2) maxCost :=
      ALTSegment.single hstep (le_of_eq (card_holeMatching x u)) hcost0 hcost1
    have hseg2 := ih u' c' (by dsimp only [u']; omega)
      (fun hd ↦ by
        have hnext_ne : (⟨u'.1 + 1, by dsimp only [u']; omega⟩ : Fin (3 * x - 1)) ≠ u' := by
          intro h; have := congrArg Fin.val h; dsimp only [u'] at this; omega
        simp only [c', Function.update_self, Function.update_of_ne hnext_ne]
        exact (hC2 u' (by dsimp only [u']; omega) (by dsimp only [u']; omega)).2)
      (fun i hi hlt ↦ by
        have hne1 : i ≠ u' := fun h ↦ by subst h; omega
        have hne2 : (⟨i.1 + 1, by omega⟩ : Fin (3 * x - 1)) ≠ u' := fun h ↦ by
          have := congrArg Fin.val h; dsimp only [u'] at hi this; omega
        simp only [c', Function.update_of_ne hne1, Function.update_of_ne hne2]
        exact hC2 i (by dsimp only [u'] at hi; omega) hlt)
      (fun i _ ↦ hcost1 i)
      (fun i hi ↦ by
        have hne : i ≠ u' := fun h ↦ by subst h; omega
        simp only [c', Function.update_of_ne hne]
        exact hb2 i (by dsimp only [u'] at hi; omega))
    have hfun : (fun i : Fin (3 * x - 1) ↦ if u'.1 < i.1 then c' i + 1 else c' i) =
        (fun i : Fin (3 * x - 1) ↦ if u.1 < i.1 then c i + 1 else c i) := by
      funext i
      by_cases hi : i = u'
      · rw [hi, ite_eq_right (lt_irrefl _), ite_eq_left (by dsimp only [u']; omega)]
        simp [c']
      · simp only [c', Function.update_of_ne hi]
        have hne : i.1 ≠ u.1 + 1 := fun h ↦ hi (Fin.ext h)
        by_cases hlt : u.1 < i.1
        · rw [ite_eq_left (by dsimp only [u']; omega), ite_eq_left hlt]
        · rw [ite_eq_right (by dsimp only [u']; omega), ite_eq_right hlt]
    rw [hfun] at hseg2
    exact (hseg1.trans hseg2).cast_len (by omega)

private theorem sweep_left_from {x : ℕ} (hx : 2 ≤ x) (maxCost : ℕ) (k : Fin (3 * x - 1)) :
    ∀ (d : ℕ) (u : Fin (3 * x - 1)) (c : Fin (3 * x - 1) → ℕ)
      (_hu : k.1 + d = u.1),
      (∀ i : Fin (3 * x - 1), k.1 < i.1 → ∀ _hi : i.1 < u.1, c i ≤ c ⟨i.1 + 1, by omega⟩) →
      (0 < d → ∀ hu : u.1 < 3 * x - 2, c u < c ⟨u.1 + 1, by omega⟩) →
      (∀ i : Fin (3 * x - 1), (i.1 ≤ k.1 ∨ u.1 < i.1) → c i ≤ maxCost) →
      (∀ i : Fin (3 * x - 1), k.1 < i.1 → i.1 ≤ u.1 → c i + 1 ≤ maxCost) →
      ALTSegment (hardPathGraph x)
        ⟨holeMatching x u, c⟩
        ⟨holeMatching x k, fun i ↦ if k.1 < i.1 ∧ i.1 ≤ u.1 then c i + 1 else c i⟩
        d (3 * x - 2) maxCost := by
  intro d
  induction d with
  | zero =>
    intro u c hu _ _ hb1 _
    have hu_eq : u = k := Fin.ext (by omega)
    have hfun : (fun i : Fin (3 * x - 1) ↦ if k.1 < i.1 ∧ i.1 ≤ u.1 then c i + 1 else c i) =
        c := by
      funext i
      rw [ite_eq_right (by omega)]
    rw [hfun, hu_eq]
    exact ALTSegment.refl fun i ↦ hb1 i (by omega)
  | succ d ih =>
    intro u c hu hMono hTop hb1 hb2
    have hu0 : 0 < u.1 := by omega
    let u' : Fin (3 * x - 1) := ⟨u.1 - 1, by omega⟩
    let c' : Fin (3 * x - 1) → ℕ := Function.update c u (c u + 1)
    have hstep := step_hole_left u hu0 c (hTop (Nat.succ_pos d))
    have hcost0 : ∀ i, c i ≤ maxCost := fun i ↦ by
      by_cases hi : k.1 < i.1 ∧ i.1 ≤ u.1
      · have := hb2 i hi.1 hi.2; omega
      · exact hb1 i (by omega)
    have hcost1 : ∀ i, c' i ≤ maxCost := fun i ↦ by
      by_cases hi : i = u
      · rw [hi]; simp only [c', Function.update_self]
        exact hb2 u (by omega) (le_refl _)
      · simp only [c', Function.update_of_ne hi]
        exact hcost0 i
    have hseg1 : ALTSegment (hardPathGraph x) ⟨holeMatching x u, c⟩ ⟨holeMatching x u', c'⟩
        1 (3 * x - 2) maxCost :=
      ALTSegment.single hstep (le_of_eq (card_holeMatching x u)) hcost0 hcost1
    have hseg2 := ih u' c' (by dsimp only [u']; omega)
      (fun i hi1 hi2 ↦ by
        have hne1 : i ≠ u := fun h ↦ by rw [h] at hi2; dsimp only [u'] at hi2; omega
        have hne2 : (⟨i.1 + 1, by omega⟩ : Fin (3 * x - 1)) ≠ u := fun h ↦ by
          have := congrArg Fin.val h; dsimp only [u'] at hi2 this; omega
        simp only [c', Function.update_of_ne hne1, Function.update_of_ne hne2]
        exact hMono i hi1 (by dsimp only [u'] at hi2; omega))
      (fun hd _ ↦ by
        have hne1 : u' ≠ u := fun h ↦ by
          have := congrArg Fin.val h; dsimp only [u'] at this; omega
        have heq2 : (⟨u'.1 + 1, by omega⟩ : Fin (3 * x - 1)) = u :=
          Fin.ext (by dsimp only [u']; omega)
        rw [heq2]
        simp only [c', Function.update_of_ne hne1, Function.update_self]
        have hm := hMono u' (by dsimp only [u']; omega) (by dsimp only [u']; omega)
        rw [heq2] at hm
        omega)
      (fun i _ ↦ hcost1 i)
      (fun i hi1 hi2 ↦ by
        have hne : i ≠ u := fun h ↦ by rw [h] at hi2; dsimp only [u'] at hi2; omega
        simp only [c', Function.update_of_ne hne]
        exact hb2 i hi1 (by dsimp only [u'] at hi2; omega))
    have hfun : (fun i : Fin (3 * x - 1) ↦ if k.1 < i.1 ∧ i.1 ≤ u'.1 then c' i + 1 else c' i) =
        (fun i : Fin (3 * x - 1) ↦ if k.1 < i.1 ∧ i.1 ≤ u.1 then c i + 1 else c i) := by
      funext i
      by_cases hi : i = u
      · rw [hi, ite_eq_right (by dsimp only [u']; omega), ite_eq_left (by omega)]
        simp [c']
      · simp only [c', Function.update_of_ne hi]
        have hne : i.1 ≠ u.1 := fun h ↦ hi (Fin.ext h)
        by_cases hcond : k.1 < i.1 ∧ i.1 ≤ u.1
        · rw [ite_eq_left (by dsimp only [u']; omega), ite_eq_left hcond]
        · rw [ite_eq_right (by dsimp only [u']; omega), ite_eq_right hcond]
    rw [hfun] at hseg2
    exact (hseg1.trans hseg2).cast_len (by omega)

private theorem sweep_segment {x : ℕ} (hx : 2 ≤ x) (maxCost : ℕ)
    (k : Fin (3 * x - 1)) (hk : k.1 < 3 * x - 2) (c : Fin (3 * x - 1) → ℕ)
    (hC1 : c ⟨k.1 + 1, by omega⟩ ≤ c k)
    (hC2 : ∀ i : Fin (3 * x - 1), k.1 < i.1 → ∀ hi : i.1 < 3 * x - 2,
      c i ≤ c ⟨i.1 + 1, by omega⟩ ∧ c ⟨i.1 + 1, by omega⟩ ≤ c i + 1)
    (hBound1 : ∀ i : Fin (3 * x - 1), i.1 ≤ k.1 → c i ≤ maxCost)
    (hBound2 : ∀ i : Fin (3 * x - 1), k.1 < i.1 → c i + 2 ≤ maxCost) :
    ALTSegment (hardPathGraph x)
      ⟨holeMatching x k, c⟩
      ⟨holeMatching x k, fun i ↦ if k.1 < i.1 then c i + 2 else c i⟩
      (2 * ((3 * x - 2) - k.1)) (3 * x - 2) maxCost := by
  let d := (3 * x - 2) - k.1
  let cMid : Fin (3 * x - 1) → ℕ := fun i ↦ if k.1 < i.1 then c i + 1 else c i
  have hright := sweep_right_from hx maxCost d k c (by omega) (fun _ ↦ hC1) hC2
    hBound1 (fun i hi ↦ by have := hBound2 i hi; omega)
  let top : Fin (3 * x - 1) := ⟨3 * x - 2, by omega⟩
  have hleft := sweep_left_from hx maxCost k d top cMid (by dsimp only [top, d]; omega)
    (fun i hi1 hi2 ↦ by
      dsimp only [cMid]
      rw [ite_eq_left hi1, ite_eq_left (by omega)]
      have h := (hC2 i hi1 (by dsimp only [top] at hi2; omega)).1
      omega)
    (fun _ hu ↦ by dsimp only [top] at hu; omega)
    (fun i hi ↦ by
      dsimp only [cMid]
      rw [ite_eq_right (by dsimp only [top] at hi; omega)]
      exact hBound1 i (by dsimp only [top] at hi; omega))
    (fun i hi1 _ ↦ by
      dsimp only [cMid]
      rw [ite_eq_left hi1]
      exact hBound2 i hi1)
  have hfun : (fun i : Fin (3 * x - 1) ↦
        if k.1 < i.1 ∧ i.1 ≤ top.1 then cMid i + 1 else cMid i) =
      (fun i : Fin (3 * x - 1) ↦ if k.1 < i.1 then c i + 2 else c i) := by
    funext i
    have hle : i.1 ≤ top.1 := by dsimp only [top]; omega
    by_cases hi : k.1 < i.1
    · rw [ite_eq_left ⟨hi, hle⟩, ite_eq_left hi]
      dsimp only [cMid]
      rw [ite_eq_left hi]
    · rw [ite_eq_right (by omega), ite_eq_right hi]
      dsimp only [cMid]
      rw [ite_eq_right hi]
  rw [hfun] at hleft
  exact (hright.trans hleft).cast_len (by omega)

/-! ### Induction Across All `x - 1` Sweeps (`main.tex:624-636`) -/

private structure SweepInv (x q : ℕ) (c : Fin (3 * x - 1) → ℕ) : Prop where
  zero_eq : ∀ i : Fin (3 * x - 1), i.1 = 0 → c i = 0
  low_not2 : ∀ i : Fin (3 * x - 1), 0 < i.1 → i.1 < 3 * q + 2 → i.1 % 3 ≠ 2 → c i = 1
  low_mod2 : ∀ i : Fin (3 * x - 1), i.1 ≤ 3 * q + 2 → i.1 % 3 = 2 → c i = 2
  next_eq : ∀ h : 3 * q + 3 < 3 * x - 1, c ⟨3 * q + 3, h⟩ = 2
  step_c2 : ∀ i : Fin (3 * x - 1), 3 * q + 2 < i.1 → ∀ hi : i.1 < 3 * x - 2,
    c i ≤ c ⟨i.1 + 1, by omega⟩ ∧ c ⟨i.1 + 1, by omega⟩ ≤ c i + 1
  upper : ∀ i : Fin (3 * x - 1), c i ≤ 2 + 2 * (x - 2 - q)

private theorem setupCost_sweepInv {x : ℕ} (hx : 2 ≤ x) :
    SweepInv x (x - 2) (setupCost x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi; rw [setupCost_apply]; simp [hi]
  · intro i hi1 hi2 hmod
    rw [setupCost_apply]
    split_ifs <;> omega
  · intro i hi hmod
    rw [setupCost_apply]
    split_ifs <;> omega
  · intro h
    rw [setupCost_apply]
    dsimp only
    split_ifs <;> omega
  · intro i hi hlt
    have hi_eq : i.1 = 3 * x - 3 := by omega
    rw [setupCost_apply, setupCost_apply]
    dsimp only
    have h1 : i.1 ≠ 0 := by omega
    have h2 : i.1 + 1 ≠ 0 := by omega
    have h3 : i.1 + 1 = 3 * x - 2 := by omega
    rw [ite_eq_right h1, ite_eq_left (Or.inr (Or.inl hi_eq)),
      ite_eq_right h2, ite_eq_left (Or.inr (Or.inr h3))]
    omega
  · intro i
    rw [setupCost_apply]
    split_ifs <;> omega

private theorem sweeps_down_segment {x : ℕ} (hx : 2 ≤ x) :
    ∀ (q : ℕ) (_hq : q ≤ x - 2) (c : Fin (3 * x - 1) → ℕ), SweepInv x q c →
      ∃ cEnd : Fin (3 * x - 1) → ℕ,
        ALTSegment (hardPathGraph x)
          ⟨holeMatching x ⟨3 * q + 2, by omega⟩, c⟩
          ⟨hardPathMaxMatching x, cEnd⟩
          ((q + 1) * (6 * x - 3 * q - 5)) (3 * x - 2) (2 * x) := by
  intro q
  induction q with
  | zero =>
    intro _ c hinv
    let k : Fin (3 * x - 1) := ⟨2, by omega⟩
    have hck : c k = 2 := hinv.low_mod2 k (by dsimp only [k]; omega) rfl
    have hck1 : c ⟨3, by omega⟩ = 2 := hinv.next_eq (by omega)
    have hsw := sweep_segment hx (2 * x) k (by dsimp only [k]; omega) c
      (by
        have heq : (⟨k.1 + 1, by dsimp only [k]; omega⟩ : Fin (3 * x - 1)) = ⟨3, by omega⟩ := rfl
        rw [heq, hck1, hck])
      hinv.step_c2
      (fun i _ ↦ by have := hinv.upper i; omega)
      (fun i _ ↦ by have := hinv.upper i; omega)
    let c1 : Fin (3 * x - 1) → ℕ := fun i ↦ if 2 < i.1 then c i + 2 else c i
    have hc1_le : ∀ i, c1 i ≤ 2 * x := fun i ↦ by
      have := hinv.upper i
      dsimp only [c1]
      split_ifs <;> omega
    have hc1_2 : c1 ⟨2, by omega⟩ = 2 := by
      dsimp only [c1]; rw [ite_eq_right (by omega)]; exact hck
    have hc1_3 : c1 ⟨3, by omega⟩ = 4 := by
      dsimp only [c1]; rw [ite_eq_left (by omega), hck1]
    have hc1_1 : c1 ⟨1, by omega⟩ = 1 := by
      dsimp only [c1]; rw [ite_eq_right (by omega)]
      exact hinv.low_not2 ⟨1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)
        (by dsimp only; omega)
    have hc1_0 : c1 ⟨0, by omega⟩ = 0 := by
      dsimp only [c1]; rw [ite_eq_right (by omega)]
      exact hinv.zero_eq ⟨0, by omega⟩ rfl
    -- Transition step 1: `2 → 1`
    let c2 : Fin (3 * x - 1) → ℕ := Function.update c1 ⟨2, by omega⟩ (c1 ⟨2, by omega⟩ + 1)
    have hst1 := step_hole_left (x := x) ⟨2, by omega⟩ (by dsimp only; omega) c1
      (fun _ ↦ by rw [hc1_2, hc1_3]; omega)
    have hc2_le : ∀ i, c2 i ≤ 2 * x := fun i ↦ by
      by_cases hi : i = ⟨2, by omega⟩
      · rw [hi]; simp only [c2, Function.update_self, hc1_2]; omega
      · simp only [c2, Function.update_of_ne hi]; exact hc1_le i
    have hseg1 := ALTSegment.single hst1 (le_of_eq (card_holeMatching x _)) hc1_le hc2_le
    -- Transition step 2: `1 → 0`
    let c3 : Fin (3 * x - 1) → ℕ := Function.update c2 ⟨1, by omega⟩ (c2 ⟨1, by omega⟩ + 1)
    have hc2_1 : c2 ⟨1, by omega⟩ = 1 := by
      have hne : (⟨1, by omega⟩ : Fin (3 * x - 1)) ≠ ⟨2, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      simp [c2, hne, hc1_1]
    have hc2_2 : c2 ⟨2, by omega⟩ = 3 := by simp [c2, hc1_2]
    have hc2_0 : c2 ⟨0, by omega⟩ = 0 := by
      have hne : (⟨0, by omega⟩ : Fin (3 * x - 1)) ≠ ⟨2, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      simp [c2, hne, hc1_0]
    have hst2 := step_hole_left (x := x) ⟨1, by omega⟩ (by dsimp only; omega) c2
      (fun _ ↦ by rw [hc2_1, hc2_2]; omega)
    have hc3_le : ∀ i, c3 i ≤ 2 * x := fun i ↦ by
      by_cases hi : i = ⟨1, by omega⟩
      · rw [hi]; simp only [c3, Function.update_self, hc2_1]; omega
      · simp only [c3, Function.update_of_ne hi]; exact hc2_le i
    have hseg2 := ALTSegment.single hst2 (le_of_eq (card_holeMatching x _)) hc2_le hc3_le
    -- Transition step 3: `0 → hardPathMaxMatching x`
    let c4 : Fin (3 * x - 1) → ℕ := Function.update c3 ⟨0, by omega⟩ (c3 ⟨0, by omega⟩ + 1)
    have hc3_0 : c3 ⟨0, by omega⟩ = 0 := by
      have hne : (⟨0, by omega⟩ : Fin (3 * x - 1)) ≠ ⟨1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp only at this; omega
      simp [c3, hne, hc2_0]
    have hc3_1 : c3 ⟨1, by omega⟩ = 2 := by simp [c3, hc2_1]
    have hst3 := step_hole_zero_finish hx c3 (by rw [hc3_0, hc3_1]; omega)
    have hc4_le : ∀ i, c4 i ≤ 2 * x := fun i ↦ by
      by_cases hi : i = ⟨0, by omega⟩
      · rw [hi]; simp only [c4, Function.update_self, hc3_0]; omega
      · simp only [c4, Function.update_of_ne hi]; exact hc3_le i
    have hseg3 := ALTSegment.single hst3 (le_of_eq (card_holeMatching x _)) hc3_le hc4_le
    refine ⟨c4, (((hsw.trans hseg1).trans hseg2).trans hseg3).cast_len ?_⟩
    dsimp only [k]
    omega
  | succ q ih =>
    intro hq c hinv
    let k : Fin (3 * x - 1) := ⟨3 * (q + 1) + 2, by omega⟩
    have hck : c k = 2 := hinv.low_mod2 k (by dsimp only [k]; omega) (by dsimp only [k]; omega)
    have hck1 : c ⟨k.1 + 1, by dsimp only [k]; omega⟩ = 2 := hinv.next_eq (by omega)
    have hsw := sweep_segment hx (2 * x) k (by dsimp only [k]; omega) c
      (by omega) hinv.step_c2
      (fun i _ ↦ by have := hinv.upper i; omega)
      (fun i _ ↦ by have := hinv.upper i; omega)
    let c1 : Fin (3 * x - 1) → ℕ := fun i ↦ if k.1 < i.1 then c i + 2 else c i
    have hc1_le : ∀ i, c1 i ≤ 2 * x := fun i ↦ by
      have := hinv.upper i
      dsimp only [c1]; split_ifs <;> omega
    have hc1_k : c1 k = 2 := by dsimp only [c1]; rw [ite_eq_right (lt_irrefl _)]; exact hck
    have hc1_k1 : c1 ⟨k.1 + 1, by dsimp only [k]; omega⟩ = 4 := by
      dsimp only [c1]; rw [ite_eq_left (Nat.lt_succ_self _)]; omega
    have hc1_km1 : c1 ⟨k.1 - 1, by dsimp only [k]; omega⟩ = 1 := by
      dsimp only [c1]; rw [ite_eq_right (by omega)]
      exact hinv.low_not2 ⟨k.1 - 1, by dsimp only [k]; omega⟩
        (by dsimp only [k]; omega) (by dsimp only [k]; omega) (by dsimp only [k]; omega)
    have hc1_km2 : c1 ⟨k.1 - 2, by dsimp only [k]; omega⟩ = 1 := by
      dsimp only [c1]; rw [ite_eq_right (by omega)]
      exact hinv.low_not2 ⟨k.1 - 2, by dsimp only [k]; omega⟩
        (by dsimp only [k]; omega) (by dsimp only [k]; omega) (by dsimp only [k]; omega)
    -- Step 1: `k → k - 1`
    let c2 : Fin (3 * x - 1) → ℕ := Function.update c1 k (c1 k + 1)
    have hst1 := step_hole_left (x := x) k (by dsimp only [k]; omega) c1
      (fun _ ↦ by rw [hc1_k, hc1_k1]; omega)
    have hc2_le : ∀ i, c2 i ≤ 2 * x := fun i ↦ by
      by_cases hi : i = k
      · rw [hi]; simp only [c2, Function.update_self, hc1_k]; omega
      · simp only [c2, Function.update_of_ne hi]; exact hc1_le i
    have hseg1 := ALTSegment.single hst1 (le_of_eq (card_holeMatching x _)) hc1_le hc2_le
    -- Step 2: `k - 1 → k - 2`
    let km1 : Fin (3 * x - 1) := ⟨k.1 - 1, by dsimp only [k]; omega⟩
    let c3 : Fin (3 * x - 1) → ℕ := Function.update c2 km1 (c2 km1 + 1)
    have hkm1_ne_k : km1 ≠ k := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [km1, k] at this; omega
    have hc2_km1 : c2 km1 = 1 := by simp [c2, hkm1_ne_k, km1, hc1_km1]
    have hc2_k : c2 k = 3 := by simp [c2, hc1_k]
    have hst2 := step_hole_left (x := x) km1 (by dsimp only [km1, k]; omega) c2
      (fun _ ↦ by
        have heq : (⟨km1.1 + 1, by dsimp only [km1, k]; omega⟩ : Fin (3 * x - 1)) = k :=
          Fin.ext (by dsimp only [km1, k]; omega)
        rw [heq, hc2_km1, hc2_k]; omega)
    have hc3_le : ∀ i, c3 i ≤ 2 * x := fun i ↦ by
      by_cases hi : i = km1
      · rw [hi]; simp only [c3, Function.update_self, hc2_km1]; omega
      · simp only [c3, Function.update_of_ne hi]; exact hc2_le i
    have hseg2 := ALTSegment.single hst2 (le_of_eq (card_holeMatching x _)) hc2_le hc3_le
    -- Step 3: `k - 2 → k - 3 = 3 * q + 2`
    let km2 : Fin (3 * x - 1) := ⟨k.1 - 2, by dsimp only [k]; omega⟩
    let c4 : Fin (3 * x - 1) → ℕ := Function.update c3 km2 (c3 km2 + 1)
    have hkm2_ne_km1 : km2 ≠ km1 := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [km2, km1, k] at this; omega
    have hkm2_ne_k : km2 ≠ k := fun h ↦ by
      have := congrArg Fin.val h; dsimp only [km2, k] at this; omega
    have hc3_km2 : c3 km2 = 1 := by simp [c3, c2, hkm2_ne_km1, hkm2_ne_k, km2, hc1_km2]
    have hc3_km1 : c3 km1 = 2 := by simp [c3, hc2_km1]
    have hst3 := step_hole_left (x := x) km2 (by dsimp only [km2, k]; omega) c3
      (fun _ ↦ by
        have heq : (⟨km2.1 + 1, by dsimp only [km2, k]; omega⟩ : Fin (3 * x - 1)) = km1 :=
          Fin.ext (by dsimp only [km2, km1, k]; omega)
        rw [heq, hc3_km2, hc3_km1]; omega)
    have hc4_le : ∀ i, c4 i ≤ 2 * x := fun i ↦ by
      by_cases hi : i = km2
      · rw [hi]; simp only [c4, Function.update_self, hc3_km2]; omega
      · simp only [c4, Function.update_of_ne hi]; exact hc3_le i
    have hseg3 := ALTSegment.single hst3 (le_of_eq (card_holeMatching x _)) hc3_le hc4_le
    -- Closed-form evaluation of `c4`
    have hc4_eval : ∀ i : Fin (3 * x - 1),
        c4 i =
          if i.1 = 3 * q + 3 then 2
          else if i.1 = 3 * q + 4 then 2
          else if i.1 = 3 * q + 5 then 3
          else if 3 * q + 5 < i.1 then c i + 2
          else c i := by
      intro i
      by_cases h3 : i.1 = 3 * q + 3
      · have hi : i = km2 := Fin.ext (by dsimp only [km2, k]; omega)
        rw [ite_eq_left h3, hi]
        simp [c4, hc3_km2]
      · have hne2 : i ≠ km2 := fun h ↦ h3 (by rw [h]; dsimp only [km2, k]; omega)
        rw [ite_eq_right h3]
        simp only [c4, Function.update_of_ne hne2]
        by_cases h4 : i.1 = 3 * q + 4
        · have hi : i = km1 := Fin.ext (by dsimp only [km1, k]; omega)
          rw [ite_eq_left h4, hi]
          simp [c3, hc2_km1]
        · have hne1 : i ≠ km1 := fun h ↦ h4 (by rw [h]; dsimp only [km1, k]; omega)
          rw [ite_eq_right h4]
          simp only [c3, Function.update_of_ne hne1]
          by_cases h5 : i.1 = 3 * q + 5
          · have hi : i = k := Fin.ext (by dsimp only [k]; omega)
            rw [ite_eq_left h5, hi]
            simp [c2, hc1_k]
          · have hne0 : i ≠ k := fun h ↦ h5 (by rw [h]; dsimp only [k]; omega)
            rw [ite_eq_right h5]
            simp only [c2, Function.update_of_ne hne0, c1, k]
            by_cases hgt : 3 * q + 5 < i.1
            · rw [ite_eq_left (by omega), ite_eq_left hgt]
            · rw [ite_eq_right (by omega), ite_eq_right hgt]
    -- Verify `SweepInv x q c4`
    have hinv_next : SweepInv x q c4 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro i hi
        rw [hc4_eval i, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        exact hinv.zero_eq i hi
      · intro i hi1 hi2 hmod
        rw [hc4_eval i, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        exact hinv.low_not2 i hi1 (by omega) hmod
      · intro i hi hmod
        rw [hc4_eval i, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega)]
        exact hinv.low_mod2 i (by omega) hmod
      · intro h
        rw [hc4_eval ⟨3 * q + 3, h⟩, ite_eq_left rfl]
      · intro i hi hlt
        rw [hc4_eval i, hc4_eval ⟨i.1 + 1, by omega⟩]
        by_cases h3 : i.1 = 3 * q + 3
        · rw [ite_eq_left h3, ite_eq_right (by dsimp only; omega),
            ite_eq_left (by dsimp only; omega)]
          omega
        · by_cases h4 : i.1 = 3 * q + 4
          · rw [ite_eq_right h3, ite_eq_left h4, ite_eq_right (by dsimp only; omega),
              ite_eq_right (by dsimp only; omega), ite_eq_left (by dsimp only; omega)]
            omega
          · by_cases h5 : i.1 = 3 * q + 5
            · have hc6 : c ⟨i.1 + 1, by omega⟩ = 2 := by
                have heq : (⟨i.1 + 1, by omega⟩ : Fin (3 * x - 1)) =
                    ⟨3 * (q + 1) + 3, by omega⟩ := Fin.ext (by dsimp only; omega)
                rw [heq]
                exact hinv.next_eq (by omega)
              rw [ite_eq_right h3, ite_eq_right h4, ite_eq_left h5,
                ite_eq_right (by dsimp only; omega), ite_eq_right (by dsimp only; omega),
                ite_eq_right (by dsimp only; omega), ite_eq_left (by dsimp only; omega), hc6]
              omega
            · have hgt : 3 * q + 5 < i.1 := by omega
              have hstep := hinv.step_c2 i (by omega) hlt
              rw [ite_eq_right h3, ite_eq_right h4, ite_eq_right h5, ite_eq_left hgt,
                ite_eq_right (by dsimp only; omega), ite_eq_right (by dsimp only; omega),
                ite_eq_right (by dsimp only; omega), ite_eq_left (by dsimp only; omega)]
              omega
      · intro i
        rw [hc4_eval i]
        have hu := hinv.upper i
        split_ifs <;> omega
    have hkm2_prev : (⟨km2.1 - 1, by dsimp only [km2, k]; omega⟩ : Fin (3 * x - 1)) =
        ⟨3 * q + 2, by omega⟩ := Fin.ext (by dsimp only [km2, k]; omega)
    have hseg3' : ALTSegment (hardPathGraph x)
        ⟨holeMatching x km2, c3⟩ ⟨holeMatching x ⟨3 * q + 2, by omega⟩, c4⟩
        1 (3 * x - 2) (2 * x) := hkm2_prev ▸ hseg3
    obtain ⟨cEnd, hrest⟩ := ih (by omega) c4 hinv_next
    refine ⟨cEnd, ((((hsw.trans hseg1).trans hseg2).trans hseg3').trans hrest).cast_len ?_⟩
    dsimp only [k]
    zify [show 3 * (q + 1) + 2 ≤ 3 * x - 2 by omega,
      show 2 ≤ 3 * x by omega,
      show 3 * q ≤ 6 * x by omega,
      show 5 ≤ 6 * x - 3 * q by omega,
      show 3 * (q + 1) ≤ 6 * x by omega,
      show 5 ≤ 6 * x - 3 * (q + 1) by omega]
    ring

/-- The exact number of rounds `3x^2 - 2x + 3` executed by the hard path-graph run before
reaching the unique maximum matching (`4` setup rounds + `x - 1` sweeps + `3(x - 1)` transition
steps). -/
@[expose]
def hardRounds (x : ℕ) : ℕ :=
  3 * x ^ 2 - 2 * x + 3

/-- Full hard-instance execution theorem (`main.tex:263-648`): for every `x ≥ 2`, there exists a
valid execution of Algorithm 1 on `hardPathGraph x` of length `hardRounds x = 3x^2 - 2x + 3`
such that:
1. every matching before round `hardRounds x` has cardinality `≤ 3x - 2` (hence is strictly
   smaller than the unique maximum matching of size `3x - 1`);
2. round `hardRounds x` reaches the unique maximum matching `hardPathMaxMatching x`;
3. every `B`-vertex counter stays `≤ 2x` throughout the entire execution. -/
theorem hardPath_execution_exists {x : ℕ} (hx : 2 ≤ x) :
    ∃ (states : ℕ → ALTState (Fin (3 * x - 1)) (Fin (3 * x - 1)))
      (matchings : ℕ → Finset (Fin (3 * x - 1) × Fin (3 * x - 1))),
      ALTRun (hardPathGraph x) states matchings (hardRounds x) ∧
      (∀ r < hardRounds x, (states r).matching.card ≤ 3 * x - 2) ∧
      (states (hardRounds x)).matching = hardPathMaxMatching x ∧
      (∀ r ≤ hardRounds x, ∀ b, (states r).cost b ≤ 2 * x) := by
  have hsetup := (setup_segment hx).mono_cost (by omega : 2 ≤ 2 * x)
  obtain ⟨cEnd, hdown⟩ := sweeps_down_segment hx (x - 2) (le_refl _) (setupCost x)
    (setupCost_sweepInv hx)
  have hidx : (⟨3 * (x - 2) + 2, by omega⟩ : Fin (3 * x - 1)) = ⟨3 * x - 4, by omega⟩ :=
    Fin.ext (by dsimp only; omega)
  rw [hidx] at hdown
  have hlen : 4 + (x - 2 + 1) * (6 * x - 3 * (x - 2) - 5) = hardRounds x := by
    unfold hardRounds
    zify [show 2 ≤ x by omega,
      show 3 * (x - 2) ≤ 6 * x by omega,
      show 5 ≤ 6 * x - 3 * (x - 2) by omega,
      show 2 * x ≤ 3 * x ^ 2 by nlinarith]
    ring
  have htotal : ALTSegment (hardPathGraph x)
      (initState (Fin (3 * x - 1)) (Fin (3 * x - 1)))
      ⟨hardPathMaxMatching x, cEnd⟩ (hardRounds x) (3 * x - 2) (2 * x) :=
    (hsetup.trans hdown).cast_len hlen
  obtain ⟨states, matchings, h0, hL, hstep, hcard, hcost⟩ := htotal.exists_run
  exact ⟨states, matchings, ⟨h0, hstep⟩, hcard, by rw [hL], hcost⟩

/-! ### Main Lower Bound Theorems (Theorem 4 & Corollary 5) -/

/-- **Theorem 4** (`lem:lower_max`, `main.tex:628-636`): the ALT algorithm requires `Ω(n^2)` rounds
to return a maximum matching on bipartite graphs. Specifically, for every `x ≥ 2`, on the
`(6x - 2)`-vertex bipartite path graph `hardPathGraph x` (isomorphic to
`SimpleGraph.pathGraph (6 * x - 2)`), there exists a valid execution of Algorithm 1 of length
`T = hardRounds x = 3x^2 - 2x + 3` such that `(6x - 2)^2 / 12 < T - 1 < T`, no round `r < T`
produces a maximum matching, and round `T` returns the unique maximum matching. -/
theorem alt_lower_bound_max_matching :
    ∀ x : ℕ, 2 ≤ x →
      let n : ℕ := 6 * x - 2
      let T : ℕ := hardRounds x
      Nonempty (hardPathSimpleGraph x ≃g SimpleGraph.pathGraph n) ∧
        (n : ℝ) ^ 2 / 12 < ((T - 1 : ℕ) : ℝ) ∧
        ∃ (states : ℕ → ALTState (Fin (3 * x - 1)) (Fin (3 * x - 1)))
          (matchings : ℕ → Finset (Fin (3 * x - 1) × Fin (3 * x - 1))),
          ALTRun (hardPathGraph x) states matchings T ∧
          (∀ r < T, ¬ IsMaxMatching (hardPathGraph x) (states r).matching) ∧
          IsMaxMatching (hardPathGraph x) (states T).matching := by
  intro x hx n T
  refine ⟨⟨hardPathSimpleGraphIsoPathGraph x (by omega)⟩, ?_, ?_⟩
  · have hnat : n ^ 2 < 12 * (T - 1) := by
      dsimp only [n, T, hardRounds]
      have hsub : 3 * x ^ 2 - 2 * x + 3 - 1 = 3 * x ^ 2 - 2 * x + 2 := by omega
      rw [hsub]
      zify [show 2 ≤ 6 * x by omega, show 2 * x ≤ 3 * x ^ 2 by nlinarith]
      nlinarith
    have hreal : ((n ^ 2 : ℕ) : ℝ) < ((12 * (T - 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hnat
    push_cast at hreal
    linarith
  · obtain ⟨states, matchings, hrun, hcard, hend, _⟩ := hardPath_execution_exists hx
    refine ⟨states, matchings, hrun, ?_, ?_⟩
    · intro r hr hmax
      have heq := eq_hardPathMaxMatching_of_isMaxMatching hmax
      have hc := hcard r hr
      rw [heq, card_hardPathMaxMatching] at hc
      omega
    · rw [hend]
      exact hardPathMaxMatching_isMaxMatching x

/-- **Corollary 5** (`main.tex:641-648`): the ALT algorithm requires `Ω(1 / ε^2)` rounds to return
a `(1 - ε)`-approximation to a maximum matching, both without and with the freezing mechanism
(`c(b) ≤ 3 / ε` or `c(b) < 3 / ε`).

Specifically, for every `0 < ε < 1 / 5`, choosing `x ≥ 2` with `3x - 1 < 1 / ε ≤ 3x + 2` yields a
`(6x - 2)`-vertex path graph `hardPathGraph x` and a valid execution of length
`T = hardRounds x ≥ 1 / (8 * ε^2) + 1` (valid for unfrozen ALT, frozen ALT with `c(b) ≤ 3 / ε`,
and strictly frozen ALT with `c(b) < 3 / ε`) such that every round `r < T` produces a matching of
cardinality strictly smaller than `(1 - ε) * |OPT|`. -/
theorem alt_lower_bound_approx :
    ∀ ε : ℝ, 0 < ε → ε < 1 / 5 →
      ∃ (x : ℕ) (_ : 2 ≤ x) (T : ℕ),
        Nonempty (hardPathSimpleGraph x ≃g SimpleGraph.pathGraph (6 * x - 2)) ∧
        (1 / 8 : ℝ) * (1 / ε ^ 2) ≤ ((T - 1 : ℕ) : ℝ) ∧
        ∃ (states : ℕ → ALTState (Fin (3 * x - 1)) (Fin (3 * x - 1)))
          (matchings : ℕ → Finset (Fin (3 * x - 1) × Fin (3 * x - 1))),
          ALTRun (hardPathGraph x) states matchings T ∧
          ALTRunFrozen (hardPathGraph x) (3 / ε) states matchings T ∧
          ALTRunFrozenLt (hardPathGraph x) (3 / ε) states matchings T ∧
          ∀ r < T, ∀ OPT : Finset (Fin (3 * x - 1) × Fin (3 * x - 1)),
            IsMaxMatching (hardPathGraph x) OPT →
              ((states r).matching.card : ℝ) < (1 - ε) * (OPT.card : ℝ) := by
  intro ε hε hε5
  have hinv5 : (5 : ℝ) < 1 / ε := (lt_div_iff₀ hε).mpr (by linarith)
  let y : ℝ := (1 / ε + 1) / 3
  have hy2 : (2 : ℝ) < y := by dsimp only [y]; linarith
  let m : ℕ := Nat.ceil y
  have hm3 : 3 ≤ m := by
    have : (2 : ℝ) < (m : ℝ) := lt_of_lt_of_le hy2 (Nat.le_ceil y)
    have : 2 < m := by exact_mod_cast this
    omega
  let x : ℕ := m - 1
  have hx : 2 ≤ x := by omega
  have hx_cast : (x : ℝ) = (m : ℝ) - 1 := by
    dsimp only [x]
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hy_le_m : y ≤ (m : ℝ) := Nat.le_ceil y
  have hm_lt_y1 : (m : ℝ) < y + 1 := Nat.ceil_lt_add_one (by linarith)
  have hlow : (3 * (x : ℝ) - 1) < 1 / ε := by
    dsimp only [y] at hm_lt_y1
    linarith
  have hhigh : 1 / ε ≤ 3 * (x : ℝ) + 2 := by
    dsimp only [y] at hy_le_m
    linarith
  obtain ⟨states, matchings, hrun, hcard, _, hcost⟩ := hardPath_execution_exists hx
  refine ⟨x, hx, hardRounds x, ⟨hardPathSimpleGraphIsoPathGraph x (by omega)⟩, ?_,
    states, matchings, hrun, ?_, ?_, ?_⟩
  · -- Lower bound `(1 / 8) * (1 / ε^2) ≤ T - 1`
    have h4x : 1 / ε ≤ 4 * (x : ℝ) := by
      have hx2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
      linarith
    have hT_ge : 2 * (x : ℝ) ^ 2 ≤ ((hardRounds x - 1 : ℕ) : ℝ) := by
      have hnat : 2 * x ^ 2 ≤ hardRounds x - 1 := by
        unfold hardRounds
        have hsub : 3 * x ^ 2 - 2 * x + 3 - 1 = 3 * x ^ 2 - 2 * x + 2 := by omega
        rw [hsub]
        zify [show 2 * x ≤ 3 * x ^ 2 by nlinarith]
        nlinarith
      exact_mod_cast hnat
    have hsq : (1 / ε) ^ 2 ≤ (4 * (x : ℝ)) ^ 2 := by
      nlinarith [show (0 : ℝ) < 1 / ε by positivity]
    have hinv_sq : (1 / ε ^ 2 : ℝ) = (1 / ε) ^ 2 := by ring
    rw [hinv_sq]
    nlinarith
  · -- Valid under frozen ALT (`c(b) ≤ 3 / ε`)
    refine hrun.toFrozen fun r hr b ↦ ?_
    have hc : ((states r).cost b : ℝ) ≤ 2 * (x : ℝ) := by
      exact_mod_cast hcost r (Nat.le_of_lt hr) b
    have hx2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have h3inv : 1 / ε < 3 / ε := by
      have hpos : (0 : ℝ) < 1 / ε := by positivity
      linarith [show 3 / ε = 3 * (1 / ε) by ring]
    linarith
  · -- Valid under strictly frozen ALT (`c(b) < 3 / ε`)
    refine hrun.toFrozenLt fun r hr b ↦ ?_
    have hc : ((states r).cost b : ℝ) ≤ 2 * (x : ℝ) := by
      exact_mod_cast hcost r (Nat.le_of_lt hr) b
    have hx2 : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    have h3inv : 1 / ε < 3 / ε := by
      have hpos : (0 : ℝ) < 1 / ε := by positivity
      linarith [show 3 / ε = 3 * (1 / ε) by ring]
    linarith
  · -- No round `r < T` achieves a `(1 - ε)`-approximation
    intro r hr OPT hOPT
    have hOPT_eq := eq_hardPathMaxMatching_of_isMaxMatching hOPT
    have hOPT_card : (OPT.card : ℝ) = 3 * (x : ℝ) - 1 := by
      rw [hOPT_eq, card_hardPathMaxMatching, Nat.cast_sub (by omega)]
      push_cast; ring
    have hM_le : ((states r).matching.card : ℝ) ≤ 3 * (x : ℝ) - 2 := by
      have hnat := hcard r hr
      have hcast : ((states r).matching.card : ℝ) ≤ ((3 * x - 2 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hnat
      rw [Nat.cast_sub (by omega)] at hcast
      push_cast at hcast
      exact hcast
    have hε_mul : ε * (3 * (x : ℝ) - 1) < 1 := by
      have := (lt_div_iff₀ hε).mp hlow
      linarith
    rw [hOPT_card]
    linarith

end SweepsAndLowerBounds

attribute [nolint defsWithUnderscore] hardRounds

end Papers.arxiv_2607_07439

end
