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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear-Time Weighted Boyer–Moore Color Violation Detector

This module implements `ColoredKnapsack.weightedBoyerMooreTimed`, an exact $O(n)$ computable
detector (independent of the number of colors `m`) for whether a nonnegative fractional vector
`x : SizedArray ℚ n` violates any color constraint `1 < I.lpColorSlack xℝ c`.
-/

public section

namespace Papers.arxiv_2609_17713

open Finset

namespace ColoredKnapsack

variable {n m : ℕ} (I : ColoredKnapsack n m)

/-- Weighted Boyer–Moore step on item `j` with nonnegative rational weight `x_j`. -/
@[expose] def weightedBMStep (x : SizedArray ℚ n) (j : ℕ)
    (st : Option (Fin m) × ℚ) : Timed (Option (Fin m) × ℚ) :=
  if hj : j < n then
    let i : Fin n := ⟨j, hj⟩
    let w := x.get j hj
    let c := I.color i
    if w = 0 then
      Timed.pure st |>.tick 1
    else
      match st.1 with
      | none => Timed.pure (some c, w) |>.tick 1
      | some cand =>
          if cand = c then
            Timed.pure (some cand, st.2 + w) |>.tick 1
          else if w ≤ st.2 then
            Timed.pure (some cand, st.2 - w) |>.tick 1
          else
            Timed.pure (some c, w - st.2) |>.tick 1
  else Timed.pure st

/-- Exact $O(n)$ weighted Boyer–Moore detector returning `some c` iff color `c` violates the
color constraint `1 < I.lpColorSlack xℝ c`, in at most `10 * n + 2` elementary steps (independent
of `m`). -/
@[expose] def weightedBoyerMooreTimed (x : SizedArray ℚ n) : Timed (Option (Fin m)) :=
  (stepRange 0 n 1 (I.weightedBMStep x) (none, 0)).bind fun (candOpt, _) ↦
    match candOpt with
    | none => Timed.pure none |>.tick 1
    | some c =>
        (stepRange 0 n 1 (fun j acc ↦
          if hj : j < n then
            let w := x.get j hj
            let d := if I.color ⟨j, hj⟩ = c then acc + w else acc - w
            Timed.pure d |>.tick 1
          else Timed.pure acc) (0 : ℚ)).bind fun slack ↦
          if 1 < slack then Timed.pure (some c) |>.tick 1
          else Timed.pure none |>.tick 1

private lemma weightedBMStep_steps_le (x : SizedArray ℚ n) (j : ℕ) (hj : j < n)
    (st : Option (Fin m) × ℚ) : (I.weightedBMStep x j st).steps ≤ 1 := by
  unfold weightedBMStep
  simp only [hj, ↓reduceDIte]
  by_cases hw : x.get j hj = 0
  · simp [hw]
  · simp only [hw, ↓reduceIte]
    cases st.1 with
    | none => simp only [Timed.tick_steps, Timed.pure_steps, le_refl]
    | some cand =>
        by_cases h1 : cand = I.color ⟨j, hj⟩ <;>
          by_cases h2 : x.get j hj ≤ st.2 <;>
          simp [h1, h2]

theorem weightedBoyerMooreTimed_steps_le (x : SizedArray ℚ n) :
    (I.weightedBoyerMooreTimed x).steps ≤ 10 * n + 2 := by
  unfold weightedBoyerMooreTimed
  have hs1 := (stepRange_const_spec (fun _ _ ↦ True) 1 1 (I.weightedBMStep x) n 0 (none, 0)
    trivial fun j st _ hjn _ ↦ ⟨trivial, I.weightedBMStep_steps_le x j (by omega) st⟩).2
  simp only [Timed.bind_steps]
  cases (stepRange 0 n 1 (I.weightedBMStep x) (none, 0)).val.1 with
  | none => simp only [Timed.tick_steps, Timed.pure_steps]; omega
  | some c =>
      let body2 : ℕ → ℚ → Timed ℚ := fun j acc ↦
        if hj : j < n then
          let w := x.get j hj
          let d := if I.color ⟨j, hj⟩ = c then acc + w else acc - w
          Timed.pure d |>.tick 1
        else Timed.pure acc
      have hs2 := (stepRange_const_spec (fun _ _ ↦ True) 1 1 body2 n 0 (0 : ℚ)
        trivial fun j st _ hjn _ ↦ by
          refine ⟨trivial, ?_⟩
          have hj : j < n := by omega
          dsimp only [body2]
          simp [hj]).2
      change (stepRange 0 n 1 (I.weightedBMStep x) (none, 0)).steps +
        ((stepRange 0 n 1 body2 0).steps + _) ≤ 10 * n + 2
      dsimp only
      split_ifs <;> simp only [Timed.tick_steps, Timed.pure_steps] <;> omega

private lemma weightedBM_inv (x : SizedArray ℚ n) (hx : ∀ i : Fin n, 0 ≤ x.get i.val i.isLt) :
    let res := (stepRange 0 n 1 (I.weightedBMStep x) (none, 0)).val
    0 ≤ res.2 ∧
    (res.1 = none → res.2 = 0 ∧ ∀ d : Fin m,
      2 * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ I.color i = d), x.get i.val i.isLt) ≤
        ∑ i : Fin n, x.get i.val i.isLt) ∧
    (∀ c : Fin m, res.1 = some c →
      2 * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ I.color i = c), x.get i.val i.isLt) ≤
        (∑ i : Fin n, x.get i.val i.isLt) + res.2 ∧
      ∀ d : Fin m, d ≠ c →
        2 * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ I.color i = d), x.get i.val i.isLt) ≤
          (∑ i : Fin n, x.get i.val i.isLt) - res.2) := by
  let W : ℕ → Fin m → ℚ := fun k d ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k ∧ I.color i = d), x.get i.val i.isLt
  let S : ℕ → ℚ := fun k ↦
    ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k), x.get i.val i.isLt
  let P : ℕ → Option (Fin m) × ℚ → Prop := fun k st ↦
    0 ≤ st.2 ∧
    (st.1 = none → st.2 = 0 ∧ ∀ d : Fin m, 2 * W k d ≤ S k) ∧
    (∀ c : Fin m, st.1 = some c →
      2 * W k c ≤ S k + st.2 ∧ ∀ d : Fin m, d ≠ c → 2 * W k d ≤ S k - st.2)
  have h0 : P 0 (none, 0) := by
    refine ⟨le_rfl, fun _ ↦ ⟨rfl, fun d ↦ ?_⟩, fun _ h ↦ by simp at h⟩
    simp [W, S]
  have hspec := (stepRange_const_spec P 1 1 (I.weightedBMStep x) n 0 (none, 0) h0 ?_).1
  · rw [zero_add] at hspec
    have hW : ∀ d : Fin m, W n d =
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ I.color i = d), x.get i.val i.isLt := fun d ↦ by
      dsimp only [W]; congr 1; ext i; simp
    have hS : S n = ∑ i : Fin n, x.get i.val i.isLt := by
      dsimp only [S]
      rw [show (Finset.univ.filter fun i : Fin n ↦ i.val < n) = Finset.univ from
        Finset.filter_eq_self.mpr fun i _ ↦ i.isLt]
    dsimp only [P] at hspec
    simp_rw [hW, hS] at hspec
    exact hspec
  · intro j st _ hjn hst
    have hj : j < n := by omega
    refine ⟨?_, I.weightedBMStep_steps_le x j hj st⟩
    dsimp only [P] at hst ⊢
    unfold weightedBMStep
    simp only [hj, ↓reduceDIte]
    set i₀ : Fin n := ⟨j, hj⟩
    set w := x.get j hj
    have hw_nn : 0 ≤ w := hx i₀
    have hS_step : S (j + 1) = S j + w := by
      dsimp only [S]
      have hsplit : (Finset.univ.filter fun i : Fin n ↦ i.val < j + 1) =
          insert i₀ (Finset.univ.filter fun i : Fin n ↦ i.val < j) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h; rcases Nat.lt_succ_iff_lt_or_eq.mp h with h1 | h2
          · exact Or.inr h1
          · exact Or.inl (Fin.ext h2)
        · rintro (rfl | h)
          · exact Nat.lt_succ_self j
          · exact Nat.lt_succ_of_lt h
      have hnot : i₀ ∉ Finset.univ.filter (fun i : Fin n ↦ i.val < j) := by simp [i₀]
      rw [hsplit, Finset.sum_insert hnot, add_comm]
    have hW_step_eq : W (j + 1) (I.color i₀) = W j (I.color i₀) + w := by
      dsimp only [W]
      have hsplit : (Finset.univ.filter fun i : Fin n ↦ i.val < j + 1 ∧ I.color i = I.color i₀) =
          insert i₀ (Finset.univ.filter fun i : Fin n ↦ i.val < j ∧ I.color i = I.color i₀) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩; rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt | heq
          · exact Or.inr ⟨hlt, h2⟩
          · exact Or.inl (Fin.ext heq)
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Nat.lt_succ_self j, rfl⟩
          · exact ⟨Nat.lt_succ_of_lt h1, h2⟩
      have hnot : i₀ ∉ Finset.univ.filter (fun i : Fin n ↦
          i.val < j ∧ I.color i = I.color i₀) := by simp [i₀]
      rw [hsplit, Finset.sum_insert hnot, add_comm]
    have hW_step_ne : ∀ d : Fin m, d ≠ I.color i₀ → W (j + 1) d = W j d := fun d hd ↦ by
      dsimp only [W]
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp h1 with hlt | heq
        · exact ⟨hlt, h2⟩
        · have : i = i₀ := Fin.ext heq; subst this; exact absurd h2 hd.symm
      · rintro ⟨h1, h2⟩; exact ⟨Nat.lt_succ_of_lt h1, h2⟩
    by_cases hw0 : w = 0
    · simp only [hw0, ↓reduceIte, Timed.tick_val, Timed.pure_val]
      refine ⟨hst.1, fun h ↦ ⟨(hst.2.1 h).1, fun d ↦ ?_⟩, fun c hc ↦ ⟨?_, fun d hdc ↦ ?_⟩⟩
      · by_cases hd : d = I.color i₀
        · subst hd; rw [hW_step_eq, hS_step, hw0, add_zero, add_zero]; exact (hst.2.1 h).2 _
        · rw [hW_step_ne d hd, hS_step, hw0, add_zero]; exact (hst.2.1 h).2 d
      · by_cases hc0 : c = I.color i₀
        · subst hc0; rw [hW_step_eq, hS_step, hw0, add_zero, add_zero]; exact (hst.2.2 _ hc).1
        · rw [hW_step_ne c hc0, hS_step, hw0, add_zero]; exact (hst.2.2 _ hc).1
      · by_cases hd0 : d = I.color i₀
        · subst hd0; rw [hW_step_eq, hS_step, hw0, add_zero, add_zero]
          exact (hst.2.2 _ hc).2 _ hdc
        · rw [hW_step_ne d hd0, hS_step, hw0, add_zero]; exact (hst.2.2 _ hc).2 d hdc
    · simp only [hw0, ↓reduceIte]
      cases hst1 : st.1 with
      | none =>
          simp only [Timed.tick_val, Timed.pure_val]
          have hn := hst.2.1 hst1
          refine ⟨hw_nn, fun h ↦ by simp at h, fun c hc ↦ ?_⟩
          injection hc with heq; subst heq
          refine ⟨by rw [hW_step_eq, hS_step]; linarith [hn.2 (I.color i₀)], fun d hd ↦ ?_⟩
          rw [hW_step_ne d hd, hS_step]
          linarith [hn.2 d]
      | some cand =>
          have hcand := hst.2.2 cand hst1
          by_cases hceq : cand = I.color i₀
          · simp only [hceq, ↓reduceIte, Timed.tick_val, Timed.pure_val]
            refine ⟨by linarith [hst.1, hw_nn], fun h ↦ by simp at h, fun c hc ↦ ?_⟩
            injection hc with heq; subst heq
            rw [hceq] at hcand
            refine ⟨by rw [hW_step_eq, hS_step]; linarith [hcand.1], fun d hd ↦ ?_⟩
            rw [hW_step_ne d hd, hS_step]; linarith [hcand.2 d hd]
          · by_cases hwle : w ≤ st.2
            · simp only [hceq, hwle, ↓reduceIte, Timed.tick_val, Timed.pure_val]
              refine ⟨by linarith, fun h ↦ by simp at h, fun c hc ↦ ?_⟩
              injection hc with heq; subst heq
              refine ⟨by rw [hW_step_ne cand hceq, hS_step]; linarith [hcand.1], fun d hd ↦ ?_⟩
              by_cases hd0 : d = I.color i₀
              · subst hd0; rw [hW_step_eq, hS_step]; linarith [hcand.2 (I.color i₀) (Ne.symm hceq)]
              · rw [hW_step_ne d hd0, hS_step]; linarith [hcand.2 d hd]
            · simp only [hceq, hwle, ↓reduceIte, Timed.tick_val, Timed.pure_val]
              refine ⟨by linarith, fun h ↦ by simp at h, fun c hc ↦ ?_⟩
              injection hc with heq; subst heq
              refine ⟨by rw [hW_step_eq, hS_step]; linarith [hcand.2 (I.color i₀) (Ne.symm hceq)],
                fun d hd ↦ ?_⟩
              have hd0 : d ≠ I.color i₀ := hd
              rw [hW_step_ne d hd0, hS_step]
              by_cases hdcand : d = cand
              · subst hdcand; linarith [hcand.1]
              · linarith [hcand.2 d hdcand, hst.1]

/-- Exact characterization of `weightedBoyerMooreTimed` for any nonnegative `x : SizedArray ℚ n`:
returns `some c` if and only if color `c` violates `1 < I.lpColorSlack xℝ c`. -/
theorem weightedBoyerMooreTimed_spec (x : SizedArray ℚ n)
    (hx : ∀ i : Fin n, 0 ≤ x.get i.val i.isLt) :
    let xℝ : Fin n → ℝ := fun i ↦ (x.get i.val i.isLt : ℝ)
    let res := (I.weightedBoyerMooreTimed x).val
    (∀ c : Fin m, res = some c → 1 < I.lpColorSlack xℝ c) ∧
    (∀ c : Fin m, 1 < I.lpColorSlack xℝ c → res = some c) := by
  have hbm := I.weightedBM_inv x hx
  have hrat_sum : ∀ (s : Finset (Fin n)) (f : Fin n → ℚ),
      ((∑ i ∈ s, f i : ℚ) : ℝ) = ∑ i ∈ s, (f i : ℝ) := by
    intro s f
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  set stBM := (stepRange 0 n 1 (I.weightedBMStep x) (none, 0)).val
  have hslack_eq : ∀ c : Fin m,
      ((stepRange 0 n 1 (fun j acc ↦
        if hj : j < n then
          let w := x.get j hj
          let d := if I.color ⟨j, hj⟩ = c then acc + w else acc - w
          Timed.pure d |>.tick 1
        else Timed.pure acc) (0 : ℚ)).val : ℝ) =
      I.lpColorSlack (fun i ↦ (x.get i.val i.isLt : ℝ)) c := by
    intro c
    let body : ℕ → ℚ → Timed ℚ := fun j acc ↦
      if hj : j < n then
        let w := x.get j hj
        let d := if I.color ⟨j, hj⟩ = c then acc + w else acc - w
        Timed.pure d |>.tick 1
      else Timed.pure acc
    let P : ℕ → ℚ → Prop := fun k acc ↦
      acc = ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.val < k),
        (if I.color i = c then x.get i.val i.isLt else -x.get i.val i.isLt)
    have hsp := (stepRange_const_spec P 1 1 body n 0 0 (by simp [P]) ?_).1
    · dsimp only [P] at hsp
      have huniv : (Finset.univ.filter fun i : Fin n ↦ i.val < n) = Finset.univ :=
        Finset.filter_eq_self.mpr fun i _ ↦ i.isLt
      rw [zero_add] at hsp
      rw [hsp, huniv, I.lpColorSlack_eq_sum_ite, hrat_sum]
      apply Finset.sum_congr rfl
      intro i _; split_ifs <;> simp
    · intro j acc _ hjn hacc
      have hj : j < n := by omega
      refine ⟨?_, by dsimp only [body]; simp [hj]⟩
      dsimp only [P, body] at hacc ⊢
      simp only [hj, ↓reduceDIte, Timed.tick_val, Timed.pure_val]
      have hsplit : (Finset.univ.filter fun i : Fin n ↦ i.val < j + 1) =
          insert (⟨j, hj⟩ : Fin n) (Finset.univ.filter fun i : Fin n ↦ i.val < j) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro h; rcases Nat.lt_succ_iff_lt_or_eq.mp h with h1 | h2
          · exact Or.inr h1
          · exact Or.inl (Fin.ext h2)
        · rintro (rfl | h)
          · exact Nat.lt_succ_self j
          · exact Nat.lt_succ_of_lt h
      have hnot : (⟨j, hj⟩ : Fin n) ∉ Finset.univ.filter (fun i : Fin n ↦ i.val < j) := by simp
      rw [hsplit, Finset.sum_insert hnot, hacc]
      split_ifs <;> ring
  have hslack_2W : ∀ (xℝ : Fin n → ℝ) (c : Fin m),
      (∀ i, xℝ i = (x.get i.val i.isLt : ℝ)) →
      1 < I.lpColorSlack xℝ c →
      ∑ i : Fin n, x.get i.val i.isLt <
        2 * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ I.color i = c), x.get i.val i.isLt := by
    intro xℝ c hxr hsl
    have hsplit : (∑ i : Fin n, xℝ i) =
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ I.color i = c), xℝ i) +
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ I.color i ≠ c), xℝ i) :=
      (Finset.sum_filter_add_sum_filter_not Finset.univ (fun i ↦ I.color i = c) xℝ).symm
    have hsl2 : I.lpColorSlack xℝ c =
        2 * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ I.color i = c), xℝ i) -
          ∑ i : Fin n, xℝ i := by
      rw [I.lpColorSlack_def, hsplit]
      have hsub : (∑ i ∈ Finset.univ \ I.colorClass c, xℝ i) =
          ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ I.color i ≠ c), xℝ i := by
        congr 1; ext i; simp [I.mem_colorClass_iff]
      have hc1 : I.colorClass c = Finset.univ.filter (fun i : Fin n ↦ I.color i = c) := rfl
      rw [hsub, hc1]; ring
    have hreal : (∑ i : Fin n, (x.get i.val i.isLt : ℝ)) <
        2 * (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ I.color i = c),
          (x.get i.val i.isLt : ℝ)) := by
      simp_rw [← hxr]; linarith
    have hcastL : ((∑ i : Fin n, x.get i.val i.isLt : ℚ) : ℝ) =
        ∑ i : Fin n, (x.get i.val i.isLt : ℝ) := hrat_sum _ _
    have hcastR : ((2 * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ I.color i = c),
        x.get i.val i.isLt : ℚ) : ℝ) =
        2 * ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ I.color i = c),
          (x.get i.val i.isLt : ℝ) := by
      rw [Rat.cast_mul, Rat.cast_ofNat, hrat_sum]
    rw [← hcastL, ← hcastR] at hreal
    exact_mod_cast hreal
  unfold weightedBoyerMooreTimed
  simp only [Timed.bind_val]
  cases hbm1 : stBM.1 with
  | none =>
      dsimp only [Timed.tick_val, Timed.pure_val]
      refine ⟨fun _ h ↦ by simp at h, fun c hc ↦ ?_⟩
      have h2W := hslack_2W _ c (fun _ ↦ rfl) hc
      linarith [(hbm.2.1 hbm1).2 c]
  | some cand =>
      let slBody : ℕ → ℚ → Timed ℚ := fun j acc ↦
        if hj : j < n then
          let w := x.get j hj
          let d := if I.color ⟨j, hj⟩ = cand then acc + w else acc - w
          Timed.pure d |>.tick 1
        else Timed.pure acc
      let sl := (stepRange 0 n 1 slBody (0 : ℚ)).val
      change (∀ c : Fin m, (if 1 < sl then Timed.pure (some cand) |>.tick 1
        else Timed.pure none |>.tick 1).val = some c →
          1 < I.lpColorSlack (fun i ↦ (x.get i.val i.isLt : ℝ)) c) ∧
        (∀ c : Fin m, 1 < I.lpColorSlack (fun i ↦ (x.get i.val i.isLt : ℝ)) c →
          (if 1 < sl then Timed.pure (some cand) |>.tick 1
            else Timed.pure none |>.tick 1).val = some c)
      by_cases hsl : 1 < sl
      · simp only [hsl, ↓reduceIte, Timed.tick_val, Timed.pure_val]
        refine ⟨fun c hc ↦ ?_, fun c hc ↦ ?_⟩
        · injection hc with heq; subst heq
          rw [← hslack_eq cand]; exact_mod_cast hsl
        · have h2W := hslack_2W _ c (fun _ ↦ rfl) hc
          have hcand_eq : c = cand := by
            by_contra hne
            have hle := (hbm.2.2 cand hbm1).2 c hne
            linarith [hbm.1]
          subst hcand_eq; rfl
      · simp only [hsl, ↓reduceIte, Timed.tick_val, Timed.pure_val]
        refine ⟨fun _ h ↦ by simp at h, fun c hc ↦ ?_⟩
        have h2W := hslack_2W _ c (fun _ ↦ rfl) hc
        have hcand_eq : c = cand := by
          by_contra hne
          have hle := (hbm.2.2 cand hbm1).2 c hne
          linarith [hbm.1]
        subst hcand_eq
        exfalso
        have hsl_r : 1 < (sl : ℝ) := by rw [hslack_eq c]; exact hc
        exact hsl (by exact_mod_cast hsl_r)

end ColoredKnapsack

end Papers.arxiv_2609_17713
