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
public import Papers.arxiv_2609_17713.SecondDP
public import Papers.arxiv_2609_17713.SecondFPTAS
public import Papers.arxiv_2609_17713.SecondFPTASComplexity
public import Papers.arxiv_2609_17713.StepModel

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Executable Step-Counted Array Implementation of the Color-by-Color FPTAS (Algorithm 6.2)

This module provides a memoized, bottom-up `SizedArray`-backed step-counted implementation
`ColoredKnapsack.secondFPTASExec` of Algorithm 6.2 of Ciccarelli and Furini
(`arXiv:2609.17713v1`), covering sorting and grouping into nonempty monochromatic buckets,
item-by-item inner array DP tables with attainable-pair extraction, color-by-color outer array DP
tables, terminal scanning, and explicit outer and inner history backtracking.

## Main declarations

- `SecondFPTASExecOutput`: output record carrying the reconstructed subset `sol` together with
  separate `innerSteps` and `outerSteps` counters.
- `ColoredKnapsack.groupByColorTimed`: phase-1 sorting and monochromatic run splitting into
  nonempty strictly-color-ordered buckets in $O(n^2)$ steps independent of $m$.
- `ColoredKnapsack.secondFPTASCore`, `ColoredKnapsack.secondFPTASExec`: full-phase step-counted
  memoized bottom-up array implementation of Algorithm 6.2.
- `ColoredKnapsack.InnerHistSound`, `ColoredKnapsack.OuterHistSound`,
  `ColoredKnapsack.innerBacktrackBucket_sound`, `ColoredKnapsack.outerBacktrack_sound`: history
  soundness and backtracking correctness invariants.
-/

public section

namespace Papers.arxiv_2609_17713

open Finset

/-- Output of the executable color-by-color FPTAS carrying the selected item subset together with
the inner-DP and outer-DP elementary step counts. -/
@[ext]
structure SecondFPTASExecOutput (n : ℕ) where
  /-- Selected feasible item subset. -/
  sol : Finset (Fin n)
  /-- Elementary steps spent in inner DP tables and attainable-pair extraction. -/
  innerSteps : ℕ
  /-- Elementary steps spent in outer DP tables across color buckets. -/
  outerSteps : ℕ

namespace ColoredKnapsack

variable {n m : ℕ} (I : ColoredKnapsack n m)

/-! ### Flat Array Indexing Helpers -/

private lemma pair_idx_inj {a a' B r r' : ℕ} (hr : r < B) (hr' : r' < B)
    (h : a * B + r = a' * B + r') : a = a' ∧ r = r' := by
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le r) hr
  have hdiv : (a * B + r) / B = (a' * B + r') / B := congrArg (· / B) h
  have hmod : (a * B + r) % B = (a' * B + r') % B := congrArg (· % B) h
  rw [Nat.add_comm (a * B) r, Nat.mul_comm a B, Nat.add_mul_div_left r a hB,
    Nat.div_eq_of_lt hr, Nat.zero_add,
    Nat.add_comm (a' * B) r', Nat.mul_comm a' B, Nat.add_mul_div_left r' a' hB,
    Nat.div_eq_of_lt hr', Nat.zero_add] at hdiv
  rw [Nat.mul_comm a B, Nat.mul_comm a' B, Nat.mul_add_mod, Nat.mod_eq_of_lt hr,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hr'] at hmod
  exact ⟨hdiv, hmod⟩

/-- Flat array index for `(k, r)` in an inner DP table of size `(bLen + 1) × width`. -/
@[expose] def innerIdx (width k r : ℕ) : ℕ :=
  k * width + r

theorem innerIdx_lt {bLen width k r : ℕ} (hk : k ≤ bLen) (hr : r < width) :
    innerIdx width k r < (bLen + 1) * width := by
  unfold innerIdx
  have h1 : k * width + r < (k + 1) * width := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left hr (k * width)
  exact Nat.lt_of_lt_of_le h1 (Nat.mul_le_mul_right width (Nat.succ_le_succ hk))

theorem innerIdx_inj {width k₁ r₁ k₂ r₂ : ℕ} (hr₁ : r₁ < width) (hr₂ : r₂ < width)
    (h : innerIdx width k₁ r₁ = innerIdx width k₂ r₂) :
    k₁ = k₂ ∧ r₁ = r₂ :=
  pair_idx_inj hr₁ hr₂ h

/-- Flat array index for `(t, d, r)` in an outer DP table of size `(n + 1) × (n + 1) × width`. -/
@[expose] def outerIdx (n width t d r : ℕ) : ℕ :=
  (t * (n + 1) + d) * width + r

theorem outerIdx_lt {n width t d r : ℕ} (ht : t ≤ n) (hd : d ≤ n) (hr : r < width) :
    outerIdx n width t d r < (n + 1) * (n + 1) * width := by
  unfold outerIdx
  have htd : t * (n + 1) + d < (n + 1) * (n + 1) := by nlinarith
  nlinarith

theorem outerIdx_inj {n width t₁ d₁ r₁ t₂ d₂ r₂ : ℕ}
    (hd₁ : d₁ ≤ n) (hd₂ : d₂ ≤ n) (hr₁ : r₁ < width) (hr₂ : r₂ < width)
    (h : outerIdx n width t₁ d₁ r₁ = outerIdx n width t₂ d₂ r₂) :
    t₁ = t₂ ∧ d₁ = d₂ ∧ r₁ = r₂ := by
  obtain ⟨htd, hr⟩ := pair_idx_inj hr₁ hr₂ h
  obtain ⟨ht, hd⟩ := pair_idx_inj (Nat.lt_succ_of_le hd₁) (Nat.lt_succ_of_le hd₂) htd
  exact ⟨ht, hd, hr⟩

/-! ### Phase 1: Sorting and Grouping into Nonempty Monochromatic Buckets -/

/-- Step-counted run splitter accumulating nonempty monochromatic buckets in reverse-color order
from a color-sorted item list. -/
@[expose] def splitColorRunsAux :
    List (Fin n) → Option (ℕ × List (Fin n)) → List (List (Fin n)) →
      Timed (List (List (Fin n)))
  | [], none, acc => Timed.pure acc |>.tick 1
  | [], some (_, cur), acc => Timed.pure (cur :: acc) |>.tick 1
  | x :: xs, none, acc =>
      (splitColorRunsAux xs (some ((I.color x).val, [x])) acc).tick 1
  | x :: xs, some (c, cur), acc =>
      if (I.color x).val = c then
        (splitColorRunsAux xs (some (c, x :: cur)) acc).tick 1
      else
        (splitColorRunsAux xs (some ((I.color x).val, [x])) (cur :: acc)).tick 1

theorem splitColorRunsAux_steps_le :
    ∀ (l : List (Fin n)) (cur : Option (ℕ × List (Fin n))) (acc : List (List (Fin n))),
      (I.splitColorRunsAux l cur acc).steps ≤ l.length + 1
  | [], none, acc => by simp [splitColorRunsAux]
  | [], some (_, _), acc => by simp [splitColorRunsAux]
  | x :: xs, none, acc => by
      have ih := splitColorRunsAux_steps_le xs (some ((I.color x).val, [x])) acc
      simp only [splitColorRunsAux, Timed.tick_steps, List.length_cons]
      omega
  | x :: xs, some (c, cur), acc => by
      unfold splitColorRunsAux
      split_ifs
      · have ih := splitColorRunsAux_steps_le xs (some (c, x :: cur)) acc
        simp only [Timed.tick_steps, List.length_cons]
        omega
      · have ih := splitColorRunsAux_steps_le xs (some ((I.color x).val, [x])) (cur :: acc)
        simp only [Timed.tick_steps, List.length_cons]
        omega

private lemma splitColorRunsAux_spec :
    ∀ (l : List (Fin n)) (cur : Option (ℕ × List (Fin n))) (acc : List (List (Fin n))),
      l.Pairwise (fun a b ↦ (I.color a).val ≤ (I.color b).val) →
      (cur = none → acc = []) →
      (∀ p, cur = some p → p.2 ≠ [] ∧ (∀ x ∈ p.2, (I.color x).val = p.1) ∧
        (∀ x ∈ l, p.1 ≤ (I.color x).val) ∧
        (∀ b ∈ acc, ∀ y ∈ b, (I.color y).val < p.1)) →
      (∀ b ∈ acc, b ≠ [] ∧ (∃ c : ℕ, ∀ x ∈ b, (I.color x).val = c)) →
      acc.Pairwise
        (fun b₁ b₂ ↦ ∀ x ∈ b₁, ∀ y ∈ b₂, (I.color y).val < (I.color x).val) →
      let out := (I.splitColorRunsAux l cur acc).val
      (∀ b ∈ out, b ≠ [] ∧ ∃ c : ℕ, ∀ x ∈ b, (I.color x).val = c) ∧
      out.Pairwise
        (fun b₁ b₂ ↦ ∀ x ∈ b₁, ∀ y ∈ b₂, (I.color y).val < (I.color x).val) ∧
      out.flatten.Perm (l ++ (match cur with | none => [] | some p => p.2) ++ acc.flatten)
  | [], none, acc, _, _, _, hacc_ne, hacc_pw => by
      refine ⟨hacc_ne, hacc_pw, ?_⟩
      simp [splitColorRunsAux]
  | [], some (c, cur), acc, _, _, hcur, hacc_ne, hacc_pw => by
      obtain ⟨hne, hcol, _, hlt⟩ := hcur (c, cur) rfl
      refine ⟨?_, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact ⟨hne, c, hcol⟩
        · exact hacc_ne b hb'
      · refine List.pairwise_cons.mpr ⟨?_, hacc_pw⟩
        intro b hb x hx y hy
        rw [hcol x hx]
        exact hlt b hb y hy
      · simp [splitColorRunsAux]
  | x :: xs, none, acc, hpw, hnone, _, hacc_ne, hacc_pw => by
      have hacc_eq : acc = [] := hnone rfl
      subst hacc_eq
      have hpw_cons := List.pairwise_cons.mp hpw
      have ih := splitColorRunsAux_spec xs (some ((I.color x).val, [x])) [] hpw_cons.2
        (fun h ↦ by cases h)
        (fun p hp ↦ by
          injection hp with hp'
          subst hp'
          refine ⟨by simp, fun y hy ↦ by simp_all, hpw_cons.1, fun b hb ↦ by simp at hb⟩)
        (fun b hb ↦ by simp at hb) List.Pairwise.nil
      simp only [splitColorRunsAux, Timed.tick_val]
      refine ⟨ih.1, ih.2.1, ih.2.2.trans ?_⟩
      simp
  | x :: xs, some (c, cur), acc, hpw, _, hcur, hacc_ne, hacc_pw => by
      have hpw_cons := List.pairwise_cons.mp hpw
      obtain ⟨hne, hcol, hle_l, hlt_acc⟩ := hcur (c, cur) rfl
      unfold splitColorRunsAux
      by_cases heq : (I.color x).val = c
      · simp only [heq, ↓reduceIte]
        have ih := splitColorRunsAux_spec xs (some (c, x :: cur)) acc hpw_cons.2
          (fun h ↦ by cases h)
          (fun p hp ↦ by
            injection hp with hp'
            subst hp'
            refine ⟨by simp, fun y hy ↦ ?_,
              fun y hy ↦ hle_l y (List.mem_cons_of_mem x hy), hlt_acc⟩
            rcases List.mem_cons.mp hy with rfl | hy'
            · exact heq
            · exact hcol y hy')
          hacc_ne hacc_pw
        simp only [Timed.tick_val]
        refine ⟨ih.1, ih.2.1, ih.2.2.trans ?_⟩
        simp only [List.append_assoc, List.cons_append]
        exact List.perm_middle
      · simp only [heq, ↓reduceIte]
        have hcx : c < (I.color x).val := by
          have hle := hle_l x (List.mem_cons_self)
          omega
        have hacc_ne' :
            ∀ b ∈ cur :: acc, b ≠ [] ∧ ∃ c' : ℕ, ∀ z ∈ b, (I.color z).val = c' := by
          intro b hb
          rcases List.mem_cons.mp hb with rfl | hb'
          · exact ⟨hne, c, hcol⟩
          · exact hacc_ne b hb'
        have hacc_pw' :
            (cur :: acc).Pairwise
              (fun b₁ b₂ ↦ ∀ z ∈ b₁, ∀ y ∈ b₂,
                (I.color y).val < (I.color z).val) := by
          refine List.pairwise_cons.mpr ⟨?_, hacc_pw⟩
          intro b hb z hz y hy
          rw [hcol z hz]
          exact hlt_acc b hb y hy
        have ih := splitColorRunsAux_spec xs (some ((I.color x).val, [x])) (cur :: acc)
          hpw_cons.2 (fun h ↦ by cases h)
          (fun p hp ↦ by
            injection hp with hp'
            subst hp'
            refine ⟨by simp, fun y hy ↦ by simp_all, hpw_cons.1, fun b hb y hy ↦ ?_⟩
            rcases List.mem_cons.mp hb with rfl | hb'
            · rw [hcol y hy]; exact hcx
            · exact lt_trans (hlt_acc b hb' y hy) hcx)
          hacc_ne' hacc_pw'
        simp only [Timed.tick_val]
        refine ⟨ih.1, ih.2.1, ih.2.2.trans ?_⟩
        simp only [List.flatten_cons, List.append_assoc, List.cons_append, List.nil_append]
        exact List.perm_middle

/-- Phase 1 of Algorithm 6.2: sort item indices by color and partition into nonempty
monochromatic buckets with pairwise distinct colors in $O(n^2)$ steps independent of $m$. -/
@[expose] def groupByColorTimed : Timed (List (List (Fin n))) :=
  ((insertionSortTimed (fun i : Fin n ↦ (I.color i).val) (List.finRange n)).bind fun sorted ↦
    I.splitColorRunsAux sorted none []).tick (n + 1)

theorem groupByColorTimed_def :
    I.groupByColorTimed =
      ((insertionSortTimed (fun i : Fin n ↦ (I.color i).val) (List.finRange n)).bind
        fun sorted ↦ I.splitColorRunsAux sorted none []).tick (n + 1) := rfl

theorem groupByColorTimed_steps_le :
    (I.groupByColorTimed).steps ≤ n * (n + 1) + 2 * n + 2 := by
  unfold groupByColorTimed
  simp only [Timed.tick_steps, Timed.bind_steps]
  have h1 := insertionSortTimed_steps_le (fun i : Fin n ↦ (I.color i).val) (List.finRange n)
  have h2 := I.splitColorRunsAux_steps_le
    (insertionSortTimed (fun i : Fin n ↦ (I.color i).val) (List.finRange n)).val none []
  have hlen1 :
      (insertionSortTimed
        (fun i : Fin n ↦ (I.color i).val) (List.finRange n)).val.length = n := by
    rw [(insertionSortTimed_perm _ _).length_eq, List.length_finRange]
  rw [List.length_finRange] at h1
  rw [hlen1] at h2
  omega

theorem groupByColorTimed_spec :
    let buckets := I.groupByColorTimed.val
    (∀ b ∈ buckets, b ≠ []) ∧
    (∀ b ∈ buckets, b.Nodup) ∧
    (∀ b ∈ buckets, ∃ c : Fin m, ∀ x ∈ b, I.color x = c) ∧
    buckets.Pairwise (fun b₁ b₂ ↦ ∀ x ∈ b₁, ∀ y ∈ b₂, I.color x ≠ I.color y) ∧
    buckets.flatten.Perm (List.finRange n) ∧
    (buckets.map List.length).sum = n ∧
    buckets.length ≤ n := by
  let sorted :=
    (insertionSortTimed (fun i : Fin n ↦ (I.color i).val) (List.finRange n)).val
  have hspec := I.splitColorRunsAux_spec sorted none []
    (insertionSortTimed_pairwise _ _) (fun _ ↦ rfl) (fun p h ↦ by cases h)
    (fun b hb ↦ by simp at hb) List.Pairwise.nil
  have hperm_sorted : sorted.Perm (List.finRange n) := insertionSortTimed_perm _ _
  have hperm : I.groupByColorTimed.val.flatten.Perm (List.finRange n) := by
    simpa [groupByColorTimed] using hspec.2.2.trans (by simpa using hperm_sorted)
  have hnd_flat : I.groupByColorTimed.val.flatten.Nodup :=
    hperm.nodup_iff.mpr (List.nodup_finRange n)
  have hne : ∀ b ∈ I.groupByColorTimed.val, b ≠ [] := by
    intro b hb
    exact (hspec.1 b (by simpa [groupByColorTimed] using hb)).1
  have hnd : ∀ b ∈ I.groupByColorTimed.val, b.Nodup :=
    fun b hb ↦ (List.nodup_flatten.mp hnd_flat).1 b hb
  have hmono : ∀ b ∈ I.groupByColorTimed.val, ∃ c : Fin m, ∀ x ∈ b, I.color x = c := by
    intro b hb
    obtain ⟨hne_b, _, hcol⟩ := hspec.1 b (by simpa [groupByColorTimed] using hb)
    rcases List.exists_mem_of_ne_nil b hne_b with ⟨x0, hx0⟩
    refine ⟨I.color x0, fun x hx ↦ Fin.ext ?_⟩
    rw [hcol x hx, hcol x0 hx0]
  have hpw :
      I.groupByColorTimed.val.Pairwise
        (fun b₁ b₂ ↦ ∀ x ∈ b₁, ∀ y ∈ b₂, I.color x ≠ I.color y) := by
    refine hspec.2.1.imp ?_
    intro b₁ b₂ h x hx y hy heq
    have hlt := h x hx y hy
    rw [heq] at hlt
    exact Nat.lt_irrefl _ hlt
  have hsum : (I.groupByColorTimed.val.map List.length).sum = n := by
    rw [← List.length_flatten, hperm.length_eq, List.length_finRange]
  have hlen : I.groupByColorTimed.val.length ≤ n := by
    have h1 : I.groupByColorTimed.val.length ≤ (I.groupByColorTimed.val.map List.length).sum := by
      suffices ∀ bs : List (List (Fin n)), (∀ b ∈ bs, b ≠ []) →
          bs.length ≤ (bs.map List.length).sum from this I.groupByColorTimed.val hne
      intro bs hbs
      induction bs with
      | nil => simp
      | cons b bs ih =>
          simp only [List.length_cons, List.map_cons, List.sum_cons]
          have hb_pos : 1 ≤ b.length :=
            List.length_pos_of_ne_nil (hbs b (List.Mem.head _))
          have ih' := ih fun b' hb' ↦ hbs b' (List.mem_cons_of_mem b hb')
          omega
    omega
  exact ⟨hne, hnd, hmono, hpw, hperm, hsum, hlen⟩

/-! ### Phase 2: Inner DP, Pair Extraction, and Bucket Backtracking -/

/-- Flat array representation of an inner DP stage over a bucket of length `bLen`. -/
abbrev InnerTbl (bLen width : ℕ) : Type :=
  SizedArray (WithTop ℤ × Option Bool) ((bLen + 1) * width)

/-- Initialize stage 0 of the inner DP for a monochromatic bucket. -/
@[expose] def innerStage0 (bLen width : ℕ) (cap zMin zMax : ℤ) :
    Timed (InnerTbl bLen width) :=
  (SizedArray.mkTimed ((bLen + 1) * width) ((⊤ : WithTop ℤ), (none : Option Bool))).bind
    fun arr ↦
      if h0 : zMin ≤ 0 ∧ 0 ≤ zMax ∧ (0 : ℤ) ≤ cap ∧ Int.toNat (0 - zMin) < width then
        arr.writeSA (innerIdx width 0 (Int.toNat (0 - zMin)))
          (innerIdx_lt (Nat.zero_le bLen) h0.2.2.2) ((0 : ℤ), some false)
      else Timed.pure arr

theorem innerStage0_def (bLen width : ℕ) (cap zMin zMax : ℤ) :
    innerStage0 bLen width cap zMin zMax =
      (SizedArray.mkTimed ((bLen + 1) * width) ((⊤ : WithTop ℤ), (none : Option Bool))).bind
        fun arr ↦
          if h0 :
              zMin ≤ 0 ∧ 0 ≤ zMax ∧ (0 : ℤ) ≤ cap ∧ Int.toNat (0 - zMin) < width then
            arr.writeSA (innerIdx width 0 (Int.toNat (0 - zMin)))
              (innerIdx_lt (Nat.zero_le bLen) h0.2.2.2) ((0 : ℤ), some false)
          else Timed.pure arr := rfl

theorem innerStage0_steps_le (bLen width : ℕ) (cap zMin zMax : ℤ) :
    (innerStage0 bLen width cap zMin zMax).steps ≤ (bLen + 1) * width + 2 := by
  unfold innerStage0
  simp only [Timed.bind_steps, SizedArray.mkTimed_steps]
  split_ifs <;> simp [SizedArray.writeSA_steps]

/-- Forward push transition from one inner DP cell `(k, r)` using `item`. -/
@[expose] def innerPushCell (pHat : Fin n → ℤ) (zMin zMax : ℤ) (bLen width : ℕ)
    (item : Fin n) (kMax k r : ℕ) (prev nxt : InnerTbl bLen width) :
    Timed (InnerTbl bLen width) :=
  if hb : k ≤ kMax ∧ k ≤ bLen ∧ r < width then
    let entry := prev.get (innerIdx width k r) (innerIdx_lt hb.2.1 hb.2.2)
    if hfin : entry.1 < ⊤ then
      let w := entry.1.untop (ne_of_lt hfin)
      let rNoPack :=
        if _hw : w ≤ I.capacity then
          nxt.relaxSA (innerIdx width k r) (innerIdx_lt hb.2.1 hb.2.2) w false
        else Timed.pure nxt
      (rNoPack.bind fun nxt1 ↦
        let k' := k + 1
        let z' := (zMin + (r : ℤ)) + pHat item
        let w' := w + I.weight item
        if hpk : k' ≤ bLen ∧ zMin ≤ z' ∧ z' ≤ zMax ∧ w' ≤ I.capacity ∧
            Int.toNat (z' - zMin) < width then
          nxt1.relaxSA (innerIdx width k' (Int.toNat (z' - zMin)))
            (innerIdx_lt hpk.1 hpk.2.2.2.2) w' true
        else Timed.pure nxt1).tick 2
    else (Timed.pure nxt).tick 1
  else Timed.pure nxt

theorem innerPushCell_def (pHat : Fin n → ℤ) (zMin zMax : ℤ) (bLen width : ℕ)
    (item : Fin n) (kMax k r : ℕ) (prev nxt : InnerTbl bLen width) :
    I.innerPushCell pHat zMin zMax bLen width item kMax k r prev nxt =
      if hb : k ≤ kMax ∧ k ≤ bLen ∧ r < width then
        let entry := prev.get (innerIdx width k r) (innerIdx_lt hb.2.1 hb.2.2)
        if hfin : entry.1 < ⊤ then
          let w := entry.1.untop (ne_of_lt hfin)
          let rNoPack :=
            if _hw : w ≤ I.capacity then
              nxt.relaxSA (innerIdx width k r) (innerIdx_lt hb.2.1 hb.2.2) w false
            else Timed.pure nxt
          (rNoPack.bind fun nxt1 ↦
            let k' := k + 1
            let z' := (zMin + (r : ℤ)) + pHat item
            let w' := w + I.weight item
            if hpk : k' ≤ bLen ∧ zMin ≤ z' ∧ z' ≤ zMax ∧ w' ≤ I.capacity ∧
                Int.toNat (z' - zMin) < width then
              nxt1.relaxSA (innerIdx width k' (Int.toNat (z' - zMin)))
                (innerIdx_lt hpk.1 hpk.2.2.2.2) w' true
            else Timed.pure nxt1).tick 2
        else (Timed.pure nxt).tick 1
      else Timed.pure nxt := rfl

theorem innerPushCell_steps_le (pHat : Fin n → ℤ) (zMin zMax : ℤ) (bLen width : ℕ)
    (item : Fin n) (kMax k r : ℕ) (prev nxt : InnerTbl bLen width) :
    (I.innerPushCell pHat zMin zMax bLen width item kMax k r prev nxt).steps ≤ 6 := by
  unfold innerPushCell
  by_cases hb : k ≤ kMax ∧ k ≤ bLen ∧ r < width
  · rw [dite_eq_left_of_eq_true (eq_true hb)]
    dsimp only
    by_cases hfin : (prev.get (innerIdx width k r) (innerIdx_lt hb.2.1 hb.2.2)).1 < ⊤
    · rw [dite_eq_left_of_eq_true (eq_true hfin), Timed.tick_steps, Timed.bind_steps]
      split_ifs <;> simp [Timed.pure_steps, Timed.pure_val, SizedArray.relaxSA_steps]
    · rw [dite_eq_right_of_eq_false (eq_false hfin)]; simp
  · rw [dite_eq_right_of_eq_false (eq_false hb)]; simp

/-- Advance one item stage of the inner DP, scanning `k ∈ [0, kMax]` and `r ∈ [0, width)`. -/
@[expose] def innerPushStep (pHat : Fin n → ℤ) (zMin zMax : ℤ) (bLen width : ℕ)
    (item : Fin n) (kMax : ℕ) (hist : List (InnerTbl bLen width)) :
    Timed (List (InnerTbl bLen width)) :=
  match hist with
  | [] => Timed.pure []
  | prev :: rest =>
      (SizedArray.mkTimed ((bLen + 1) * width)
          ((⊤ : WithTop ℤ), (none : Option Bool))).bind fun initTbl ↦
        (stepRange 0 (kMax + 1) 1 (fun k nxtK ↦
          stepRange 0 width 1 (fun r nxtR ↦
            I.innerPushCell pHat zMin zMax bLen width item kMax k r prev nxtR) nxtK)
          initTbl).map fun nxt ↦ nxt :: prev :: rest

theorem innerPushStep_steps_le (pHat : Fin n → ℤ) (zMin zMax : ℤ) (bLen width : ℕ)
    (item : Fin n) (kMax : ℕ) (hist : List (InnerTbl bLen width)) :
    (I.innerPushStep pHat zMin zMax bLen width item kMax hist).steps ≤
      (bLen + 1) * width + (kMax + 1) * (width * 7 + 1) + 1 := by
  cases hist with
  | nil => simp [innerPushStep]
  | cons prev rest =>
      unfold innerPushStep
      simp only [Timed.bind_steps, Timed.map_steps, SizedArray.mkTimed_steps]
      let initTbl := (SizedArray.mkTimed ((bLen + 1) * width)
        ((⊤ : WithTop ℤ), (none : Option Bool))).val
      have hloop := (stepRange_const_spec (fun _ _ ↦ True) 1 (width * 7)
        (fun k nxtK ↦ stepRange 0 width 1 (fun r nxtR ↦
          I.innerPushCell pHat zMin zMax bLen width item kMax k r prev nxtR) nxtK)
        (kMax + 1) 0 initTbl trivial
        fun k nxtK _ _ _ ↦ by
          refine ⟨trivial, ?_⟩
          exact (stepRange_const_spec (fun _ _ ↦ True) 1 6
            (fun r nxtR ↦ I.innerPushCell pHat zMin zMax bLen width item kMax k r prev nxtR)
            width 0 nxtK trivial
            fun r nxtR _ _ _ ↦ ⟨trivial,
              I.innerPushCell_steps_le pHat zMin zMax bLen width item kMax k r prev nxtR⟩).2).2
      change _ + (stepRange 0 (kMax + 1) 1 _ initTbl).steps ≤ _
      omega

/-- Build the full inner DP table history over a bucket `items : List (Fin n)`. -/
@[expose] def innerDPBuild (pHat : Fin n → ℤ) (zMin zMax : ℤ) (bLen width : ℕ) :
    List (Fin n) → Timed (List (InnerTbl bLen width))
  | [] => (innerStage0 bLen width I.capacity zMin zMax).map fun st0 ↦ [st0]
  | x :: xs =>
      (innerDPBuild pHat zMin zMax bLen width xs).bind fun hist ↦
        I.innerPushStep pHat zMin zMax bLen width x xs.length hist

theorem innerDPBuild_steps_le (pHat : Fin n → ℤ) (zMin zMax : ℤ) (bLen width : ℕ) :
    ∀ items : List (Fin n),
      (I.innerDPBuild pHat zMin zMax bLen width items).steps ≤
        (items.length + 1) * ((bLen + 1) * width + (items.length + 1) * (width * 7 + 1) + 1) + 1
  | [] => by
      simp only [innerDPBuild, Timed.map_steps, List.length_nil]
      have h0 := innerStage0_steps_le bLen width I.capacity zMin zMax
      nlinarith
  | x :: xs => by
      simp only [innerDPBuild, Timed.bind_steps, List.length_cons]
      have ih := innerDPBuild_steps_le pHat zMin zMax bLen width xs
      have hst := I.innerPushStep_steps_le pHat zMin zMax bLen width x xs.length
        (I.innerDPBuild pHat zMin zMax bLen width xs).val
      nlinarith

/-- Soundness invariant relating one inner DP table to its predecessor table on `item`. -/
@[expose] def InnerStageSound (pHat : Fin n → ℤ) (zMin zMax : ℤ) (bLen width : ℕ)
    (item : Fin n) (prev nxt : InnerTbl bLen width) : Prop :=
  ∀ k r (hk : k ≤ bLen) (hr : r < width),
    let e := nxt.get (innerIdx width k r) (innerIdx_lt hk hr)
    e.1 < ⊤ →
      ∃ w : ℤ, e.1 = (w : WithTop ℤ) ∧ w ≤ I.capacity ∧
        ∃ take : Bool, e.2 = some take ∧
          ((take = false ∧
            (prev.get (innerIdx width k r) (innerIdx_lt hk hr)).1 = (w : WithTop ℤ)) ∨
           (take = true ∧ 1 ≤ k ∧
            let z' := (zMin + (r : ℤ)) - pHat item
            ∃ hz' : zMin ≤ z' ∧ z' ≤ zMax ∧ Int.toNat (z' - zMin) < width,
              ∃ w0 : ℤ,
                (prev.get (innerIdx width (k - 1) (Int.toNat (z' - zMin)))
                  (innerIdx_lt (by omega) hz'.2.2)).1 = (w0 : WithTop ℤ) ∧
                w0 + I.weight item = w))

/-- History soundness for a bucket's inner DP table stack. -/
inductive InnerHistSound (pHat : Fin n → ℤ) (zMin zMax : ℤ) (bLen width : ℕ) :
    List (Fin n) → List (InnerTbl bLen width) → Prop
  | nil (st0 : InnerTbl bLen width)
      (h0 : ∀ k r (hk : k ≤ bLen) (hr : r < width),
        let e := st0.get (innerIdx width k r) (innerIdx_lt hk hr)
        e.1 < ⊤ →
          ∃ w : ℤ, e.1 = (w : WithTop ℤ) ∧ w ≤ I.capacity ∧ k = 0 ∧
            zMin + (r : ℤ) = 0 ∧ w = 0) :
      InnerHistSound pHat zMin zMax bLen width [] [st0]
  | cons {x : Fin n} {xs : List (Fin n)} {prev : InnerTbl bLen width}
      {rest : List (InnerTbl bLen width)}
      (hprev : InnerHistSound pHat zMin zMax bLen width xs (prev :: rest))
      (st : InnerTbl bLen width)
      (hsnd : I.InnerStageSound pHat zMin zMax bLen width x prev st) :
      InnerHistSound pHat zMin zMax bLen width (x :: xs) (st :: prev :: rest)

/-- Backtrack a selected item list from a bucket's inner DP history stack. -/
@[expose] def innerBacktrackBucket (pHat : Fin n → ℤ) (zMin : ℤ) (bLen width : ℕ) :
    List (Fin n) → List (InnerTbl bLen width) → ℕ → ℕ → Timed (List (Fin n))
  | [], _, _, _ => Timed.pure []
  | x :: xs, st :: rest, k, r =>
      if hb : k ≤ bLen ∧ r < width then
        let entry := st.get (innerIdx width k r) (innerIdx_lt hb.1 hb.2)
        match entry.2 with
        | some true =>
            let rPrev := Int.toNat (((zMin + (r : ℤ)) - pHat x) - zMin)
            ((innerBacktrackBucket pHat zMin bLen width xs rest (k - 1) rPrev).map
              fun l ↦ x :: l).tick 1
        | _ => (innerBacktrackBucket pHat zMin bLen width xs rest k r).tick 1
      else Timed.pure []
  | _ :: _, [], _, _ => Timed.pure []

theorem innerBacktrackBucket_steps_le (pHat : Fin n → ℤ) (zMin : ℤ) (bLen width : ℕ) :
    ∀ (items : List (Fin n)) (hist : List (InnerTbl bLen width)) (k r : ℕ),
      (innerBacktrackBucket pHat zMin bLen width items hist k r).steps ≤ items.length + 1
  | [], _, _, _ => by simp [innerBacktrackBucket]
  | _ :: _, [], _, _ => by simp [innerBacktrackBucket]
  | x :: xs, st :: rest, k, r => by
      unfold innerBacktrackBucket
      split_ifs with hb
      · simp only
        rcases (st.get (innerIdx width k r) (innerIdx_lt hb.1 hb.2)).2 with _ | (_ | _)
        · have ih := innerBacktrackBucket_steps_le pHat zMin bLen width xs rest k r
          simp only [Timed.tick_steps, List.length_cons]; omega
        · have ih := innerBacktrackBucket_steps_le pHat zMin bLen width xs rest k r
          simp only [Timed.tick_steps, List.length_cons]; omega
        · have ih := innerBacktrackBucket_steps_le pHat zMin bLen width xs rest (k - 1)
            (Int.toNat (((zMin + (r : ℤ)) - pHat x) - zMin))
          simp only [Timed.tick_steps, Timed.map_steps, List.length_cons]; omega
      · simp

private theorem innerBacktrackBucket_length_le (pHat : Fin n → ℤ) (zMin : ℤ) (bLen width : ℕ) :
    ∀ (items : List (Fin n)) (hist : List (InnerTbl bLen width)) (k r : ℕ),
      (innerBacktrackBucket pHat zMin bLen width items hist k r).val.length ≤ items.length
  | [], _, _, _ => by simp [innerBacktrackBucket]
  | _ :: _, [], _, _ => by simp [innerBacktrackBucket]
  | x :: xs, st :: rest, k, r => by
      unfold innerBacktrackBucket
      split_ifs with hb
      · rcases hbp : (st.get (innerIdx width k r) (innerIdx_lt hb.1 hb.2)).2 with _ | (_ | _)
        · have ih := innerBacktrackBucket_length_le pHat zMin bLen width xs rest k r
          simp only [hbp, Timed.tick_val, List.length_cons] at ih ⊢; omega
        · have ih := innerBacktrackBucket_length_le pHat zMin bLen width xs rest k r
          simp only [hbp, Timed.tick_val, List.length_cons] at ih ⊢; omega
        · have ih := innerBacktrackBucket_length_le pHat zMin bLen width xs rest (k - 1)
            (Int.toNat (((zMin + (r : ℤ)) - pHat x) - zMin))
          simp only [hbp, Timed.tick_val, Timed.map_val, List.length_cons] at ih ⊢; omega
      · simp

theorem innerBacktrackBucket_sound {pHat : Fin n → ℤ} {zMin zMax : ℤ} {bLen width : ℕ} :
    ∀ {items : List (Fin n)} {hist : List (InnerTbl bLen width)},
      items.Nodup →
      I.InnerHistSound pHat zMin zMax bLen width items hist →
      ∀ (st : InnerTbl bLen width),
        hist.head? = some st →
        ∀ (k r : ℕ) (hk : k ≤ bLen) (hr : r < width),
          (st.get (innerIdx width k r) (innerIdx_lt hk hr)).1 < ⊤ →
          let L := (innerBacktrackBucket pHat zMin bLen width items hist k r).val
          L.Nodup ∧ L.toFinset ⊆ items.toFinset ∧ L.length = k ∧
          (I.withProfit pHat).totalProfit L.toFinset = zMin + (r : ℤ) ∧
          ((I.totalWeight L.toFinset : ℤ) : WithTop ℤ) =
            (st.get (innerIdx width k r) (innerIdx_lt hk hr)).1
  | [], [st0], _, InnerHistSound.nil _ h0, st, hhead, k, r, hk, hr, hfin => by
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      obtain ⟨w, hw_eq, _, hk0, hz0, hw0⟩ := h0 k r hk hr hfin
      subst hw0
      simp only [innerBacktrackBucket, Timed.pure_val, List.nodup_nil, List.toFinset_nil,
        Finset.Subset.rfl, List.length_nil, totalProfit_empty, totalWeight_empty, true_and]
      exact ⟨hk0.symm, hz0.symm, hw_eq.symm⟩
  | x :: xs, st :: prev :: rest, hnd, InnerHistSound.cons hprev _ hsnd, st', hhead,
      k, r, hk, hr, hfin => by
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hx_not_mem, hxs_nd⟩
      obtain ⟨w, hw_eq, _, take, htake, hcase⟩ := hsnd k r hk hr hfin
      have hb : k ≤ bLen ∧ r < width := ⟨hk, hr⟩
      unfold innerBacktrackBucket
      rw [dite_eq_left_of_eq_true (eq_true hb)]
      rcases hcase with ⟨rfl, hprev_eq⟩ | ⟨rfl, hk1, hz', w0, hprev_eq, hw_sum⟩
      · simp only [htake, Timed.tick_val]
        have hfin_prev : (prev.get (innerIdx width k r) (innerIdx_lt hk hr)).1 < ⊤ := by
          rw [hprev_eq]; exact WithTop.coe_lt_top w
        have ih := innerBacktrackBucket_sound hxs_nd hprev prev rfl k r hk hr hfin_prev
        refine ⟨ih.1, Finset.Subset.trans ih.2.1 (by intro z hz; simp [hz]), ih.2.2.1,
          ih.2.2.2.1, ?_⟩
        rw [ih.2.2.2.2, hprev_eq, hw_eq]
      · simp only [htake, Timed.tick_val, Timed.map_val]
        have hfin_prev :
            (prev.get (innerIdx width (k - 1) (Int.toNat (((zMin + (r : ℤ)) - pHat x) - zMin)))
              (innerIdx_lt (by omega) hz'.2.2)).1 < ⊤ := by
          rw [hprev_eq]; exact WithTop.coe_lt_top w0
        have ih := innerBacktrackBucket_sound hxs_nd hprev prev rfl
          (k - 1) (Int.toNat (((zMin + (r : ℤ)) - pHat x) - zMin)) (by omega) hz'.2.2 hfin_prev
        let tail := (innerBacktrackBucket pHat zMin bLen width xs (prev :: rest)
          (k - 1) (Int.toNat (((zMin + (r : ℤ)) - pHat x) - zMin))).val
        have hx_not_in : x ∉ tail := by
          intro hmem
          have hmem_fin := ih.2.1 (List.mem_toFinset.mpr hmem)
          exact hx_not_mem (List.mem_toFinset.mp hmem_fin)
        have hnd' : (x :: tail).Nodup := List.nodup_cons.mpr ⟨hx_not_in, ih.1⟩
        have hsub' : (x :: tail).toFinset ⊆ (x :: xs).toFinset := by
          intro z hz
          simp only [List.toFinset_cons, Finset.mem_insert] at hz ⊢
          rcases hz with rfl | hz'
          · exact Or.inl rfl
          · exact Or.inr (ih.2.1 hz')
        have hnot_fin : x ∉ tail.toFinset := by simpa using hx_not_in
        have hprof' : (I.withProfit pHat).totalProfit (x :: tail).toFinset = zMin + (r : ℤ) := by
          rw [List.toFinset_cons, totalProfit_insert _ hnot_fin, ih.2.2.2.1]
          simp only [withProfit_profit]
          have hlo := hz'.1
          omega
        have hwt' : ((I.totalWeight (x :: tail).toFinset : ℤ) : WithTop ℤ) =
            (st.get (innerIdx width k r) (innerIdx_lt hk hr)).1 := by
          rw [List.toFinset_cons, totalWeight_insert _ hnot_fin]
          have hih_w : (I.totalWeight tail.toFinset : WithTop ℤ) = (w0 : WithTop ℤ) := by
            rw [ih.2.2.2.2, hprev_eq]
          have hih_int : I.totalWeight tail.toFinset = w0 := WithTop.coe_eq_coe.mp hih_w
          rw [hih_int, add_comm, hw_sum, ← hw_eq]
        exact ⟨hnd', hsub', by simp [ih.2.2.1]; omega, hprof', hwt'⟩

/-- Inspect one cell `(k, r)` during attainable-pair extraction. -/
@[expose] def extractTriplesStep (bLen width k r : ℕ) (tbl : InnerTbl bLen width)
    (acc : List (ℕ × ℕ × ℤ)) : Timed (List (ℕ × ℕ × ℤ)) :=
  if hb : k ≤ bLen ∧ r < width then
    let entry := tbl.get (innerIdx width k r) (innerIdx_lt hb.1 hb.2)
    if hle : entry.1 ≤ (I.capacity : WithTop ℤ) then
      let w := entry.1.untop (ne_of_lt (lt_of_le_of_lt hle (WithTop.coe_lt_top I.capacity)))
      (Timed.pure ((k, r, w) :: acc)).tick 2
    else (Timed.pure acc).tick 1
  else Timed.pure acc

theorem extractTriplesStep_def (bLen width k r : ℕ) (tbl : InnerTbl bLen width)
    (acc : List (ℕ × ℕ × ℤ)) :
    I.extractTriplesStep bLen width k r tbl acc =
      if hb : k ≤ bLen ∧ r < width then
        let entry := tbl.get (innerIdx width k r) (innerIdx_lt hb.1 hb.2)
        if hle : entry.1 ≤ (I.capacity : WithTop ℤ) then
          let w := entry.1.untop (ne_of_lt (lt_of_le_of_lt hle (WithTop.coe_lt_top I.capacity)))
          (Timed.pure ((k, r, w) :: acc)).tick 2
        else (Timed.pure acc).tick 1
      else Timed.pure acc := rfl

/-- Extract all capacity-feasible `(k, r, w)` triples from a finished bucket inner DP table. -/
@[expose] def extractTriples (bLen width : ℕ) (tbl : InnerTbl bLen width) :
    Timed (List (ℕ × ℕ × ℤ)) :=
  stepRange 0 (bLen + 1) 1 (fun k accK ↦
    stepRange 0 width 1 (fun r accR ↦ I.extractTriplesStep bLen width k r tbl accR) accK) []

theorem extractTriples_steps_le (bLen width : ℕ) (tbl : InnerTbl bLen width) :
    (I.extractTriples bLen width tbl).steps ≤ (bLen + 1) * (3 * width + 1) := by
  unfold extractTriples
  have h := (stepRange_const_spec (fun _ _ ↦ True) 1 (width * (2 + 1))
    (fun k accK ↦ stepRange 0 width 1
      (fun r accR ↦ I.extractTriplesStep bLen width k r tbl accR) accK)
    (bLen + 1) 0 [] trivial
    fun k accK _ _ _ ↦ by
      refine ⟨trivial, ?_⟩
      exact (stepRange_const_spec (fun _ _ ↦ True) 1 2
        (fun r accR ↦ I.extractTriplesStep bLen width k r tbl accR) width 0 accK trivial
        fun r accR _ _ _ ↦ ⟨trivial, by
          unfold extractTriplesStep
          dsimp only
          split_ifs <;> simp⟩).2).2
  nlinarith

theorem extractTriples_len_le (bLen width : ℕ) (tbl : InnerTbl bLen width) :
    (I.extractTriples bLen width tbl).val.length ≤ (bLen + 1) * width := by
  let PK : ℕ → List (ℕ × ℕ × ℤ) → Prop := fun k acc ↦ acc.length ≤ k * width
  have hK := stepRange_const_spec PK 1 (width * 3)
    (fun k accK ↦ stepRange 0 width 1
      (fun r accR ↦ I.extractTriplesStep bLen width k r tbl accR) accK)
    (bLen + 1) 0 [] (by simp [PK])
    fun k accK _ _ hK ↦ by
      let PR : ℕ → List (ℕ × ℕ × ℤ) → Prop :=
        fun r acc ↦ acc.length ≤ k * width + r
      have hR := stepRange_const_spec PR 1 2
        (fun r accR ↦ I.extractTriplesStep bLen width k r tbl accR) width 0 accK
        (by simpa [PR] using hK)
        fun r accR _ _ hR ↦ by
          refine ⟨?_, ?_⟩
          · unfold extractTriplesStep
            dsimp only
            split_ifs <;> simp only [Timed.tick_val, Timed.pure_val, List.length_cons,
              PR] at hR ⊢ <;> omega
          · unfold extractTriplesStep
            dsimp only
            split_ifs <;> simp
      refine ⟨?_, hR.2⟩
      have hR1 : PR (0 + width) _ := hR.1
      dsimp only [PR] at hR1
      dsimp only [PK]
      rw [Nat.add_mul, Nat.one_mul]
      omega
  have hK1 : PK (0 + (bLen + 1)) _ := hK.1
  dsimp only [PK] at hK1
  simpa [extractTriples] using hK1

/-- Processed data for one monochromatic color bucket in Phase 2 of Algorithm 6.2. -/
structure SecondBucket (n width : ℕ) where
  /-- Item indices in this monochromatic bucket. -/
  items : List (Fin n)
  /-- Stack of inner DP array stages for `items` (head is final stage). -/
  hist : List (InnerTbl items.length width)
  /-- Extracted feasible `(k, r, w)` triples from the final inner DP table. -/
  triples : List (ℕ × ℕ × ℤ)

/-- Run the inner DP and triple extraction on a single monochromatic bucket `items`. -/
@[expose] def buildBucketData (pHat : Fin n → ℤ) (zMin zMax : ℤ) (width : ℕ)
    (items : List (Fin n)) : Timed (SecondBucket n width) :=
  (I.innerDPBuild pHat zMin zMax items.length width items).bind fun hist ↦
    match hist with
    | [] => Timed.pure ⟨items, [], []⟩
    | tbl :: _ =>
        (I.extractTriples items.length width tbl).map fun triples ↦
          ⟨items, hist, triples⟩

theorem buildBucketData_def (pHat : Fin n → ℤ) (zMin zMax : ℤ) (width : ℕ)
    (items : List (Fin n)) :
    I.buildBucketData pHat zMin zMax width items =
      (I.innerDPBuild pHat zMin zMax items.length width items).bind fun hist ↦
        match hist with
        | [] => Timed.pure ⟨items, [], []⟩
        | tbl :: _ =>
            (I.extractTriples items.length width tbl).map fun triples ↦
              ⟨items, hist, triples⟩ := rfl

theorem buildBucketData_steps_le (pHat : Fin n → ℤ) (zMin zMax : ℤ) (width : ℕ)
    (items : List (Fin n)) :
    (I.buildBucketData pHat zMin zMax width items).steps ≤
      (items.length + 1) * (items.length + 1) * (8 * width + 1) +
        (items.length + 1) * (3 * width + 2) + 1 := by
  unfold buildBucketData
  simp only [Timed.bind_steps]
  have h1 := I.innerDPBuild_steps_le pHat zMin zMax items.length width items
  have h2 :
      (match (I.innerDPBuild pHat zMin zMax items.length width items).val with
      | [] => Timed.pure (⟨items, [], []⟩ : SecondBucket n width)
      | tbl :: _ =>
          (I.extractTriples items.length width tbl).map fun triples ↦
            ⟨items, (I.innerDPBuild pHat zMin zMax items.length width items).val,
              triples⟩).steps ≤
        (items.length + 1) * (3 * width + 1) := by
    cases (I.innerDPBuild pHat zMin zMax items.length width items).val with
    | nil => simp
    | cons tbl rest =>
        simp only [Timed.map_steps]
        exact I.extractTriples_steps_le items.length width tbl
  have h1' :
      (I.innerDPBuild pHat zMin zMax items.length width items).steps ≤
        (items.length + 1) * (items.length + 1) * (8 * width + 1) + (items.length + 1) + 1 := by
    have hmul :
        (items.length + 1) * width + (items.length + 1) * (width * 7 + 1) + 1 =
          (items.length + 1) * (8 * width + 1) + 1 := by ring
    rw [hmul] at h1
    nlinarith
  nlinarith

/-- Build Phase 2 bucket data for all monochromatic buckets produced by Phase 1. -/
@[expose] def buildAllBuckets (pHat : Fin n → ℤ) (zMin zMax : ℤ) (width : ℕ) :
    List (List (Fin n)) → Timed (List (SecondBucket n width))
  | [] => Timed.pure []
  | b :: bs =>
      (I.buildBucketData pHat zMin zMax width b).bind fun bData ↦
        ((buildAllBuckets pHat zMin zMax width bs).map fun rest ↦ bData :: rest).tick 1

theorem buildAllBuckets_nil (pHat : Fin n → ℤ) (zMin zMax : ℤ) (width : ℕ) :
    I.buildAllBuckets pHat zMin zMax width [] = Timed.pure [] := rfl

theorem buildAllBuckets_cons (pHat : Fin n → ℤ) (zMin zMax : ℤ) (width : ℕ)
    (b : List (Fin n)) (bs : List (List (Fin n))) :
    I.buildAllBuckets pHat zMin zMax width (b :: bs) =
      (I.buildBucketData pHat zMin zMax width b).bind fun bData ↦
        ((I.buildAllBuckets pHat zMin zMax width bs).map fun rest ↦ bData :: rest).tick 1 := rfl

theorem buildAllBuckets_steps_le (pHat : Fin n → ℤ) (zMin zMax : ℤ) (width : ℕ) :
    ∀ bs : List (List (Fin n)),
      (I.buildAllBuckets pHat zMin zMax width bs).steps ≤
        (bs.map (fun b ↦ (b.length + 1) * (b.length + 1) * (8 * width + 1) +
          (b.length + 1) * (3 * width + 2) + 2)).sum
  | [] => by simp [buildAllBuckets]
  | b :: bs => by
      simp only [buildAllBuckets, Timed.bind_steps, Timed.tick_steps, Timed.map_steps,
        List.map_cons, List.sum_cons]
      have h1 := I.buildBucketData_steps_le pHat zMin zMax width b
      have ih := buildAllBuckets_steps_le pHat zMin zMax width bs
      omega

/-! ### Phase 3: Outer DP, Terminal Scan, and Two-Level Backtracking -/

/-- Flat array representation of an outer DP stage over `n` items and `width` profit levels. -/
abbrev OuterTbl (n width : ℕ) : Type :=
  SizedArray (WithTop ℤ × Option (ℕ × ℕ × ℕ × ℤ)) ((n + 1) * (n + 1) * width)

/-- Initialize stage 0 of the outer DP. -/
@[expose] def outerStage0 (n width : ℕ) (cap zMin zMax : ℤ) : Timed (OuterTbl n width) :=
  (SizedArray.mkTimed ((n + 1) * (n + 1) * width)
      ((⊤ : WithTop ℤ), (none : Option (ℕ × ℕ × ℕ × ℤ)))).bind fun arr ↦
    if h0 : zMin ≤ 0 ∧ 0 ≤ zMax ∧ (0 : ℤ) ≤ cap ∧ Int.toNat (0 - zMin) < width then
      arr.writeSA (outerIdx n width 0 0 (Int.toNat (0 - zMin)))
        (outerIdx_lt (Nat.zero_le n) (Nat.zero_le n) h0.2.2.2)
        ((0 : ℤ), some (0, 0, 0, 0))
    else Timed.pure arr

theorem outerStage0_def (n width : ℕ) (cap zMin zMax : ℤ) :
    outerStage0 n width cap zMin zMax =
      (SizedArray.mkTimed ((n + 1) * (n + 1) * width)
          ((⊤ : WithTop ℤ), (none : Option (ℕ × ℕ × ℕ × ℤ)))).bind fun arr ↦
        if h0 :
            zMin ≤ 0 ∧ 0 ≤ zMax ∧ (0 : ℤ) ≤ cap ∧ Int.toNat (0 - zMin) < width then
          arr.writeSA (outerIdx n width 0 0 (Int.toNat (0 - zMin)))
            (outerIdx_lt (Nat.zero_le n) (Nat.zero_le n) h0.2.2.2)
            ((0 : ℤ), some (0, 0, 0, 0))
        else Timed.pure arr := rfl

theorem outerStage0_steps_le (n width : ℕ) (cap zMin zMax : ℤ) :
    (outerStage0 n width cap zMin zMax).steps ≤ (n + 1) * (n + 1) * width + 2 := by
  unfold outerStage0
  simp only [Timed.bind_steps, SizedArray.mkTimed_steps]
  split_ifs <;> simp [SizedArray.writeSA_steps]

/-- Push the `k = 0` skip transition from `(t, d, r)` across one bucket. -/
@[expose] def outerPushSkipCell (width t d r : ℕ) (prev nxt : OuterTbl n width) :
    Timed (OuterTbl n width) :=
  if hb : t ≤ n ∧ d ≤ n ∧ r < width then
    let entry := prev.get (outerIdx n width t d r) (outerIdx_lt hb.1 hb.2.1 hb.2.2)
    if hfin : entry.1 < ⊤ then
      let w := entry.1.untop (ne_of_lt hfin)
      if _hw : w ≤ I.capacity then
        (nxt.relaxSA (outerIdx n width t d r) (outerIdx_lt hb.1 hb.2.1 hb.2.2)
          w (t, d, 0, 0)).tick 1
      else Timed.pure nxt |>.tick 1
    else Timed.pure nxt |>.tick 1
  else Timed.pure nxt

theorem outerPushSkipCell_def (width t d r : ℕ) (prev nxt : OuterTbl n width) :
    I.outerPushSkipCell width t d r prev nxt =
      if hb : t ≤ n ∧ d ≤ n ∧ r < width then
        let entry := prev.get (outerIdx n width t d r) (outerIdx_lt hb.1 hb.2.1 hb.2.2)
        if hfin : entry.1 < ⊤ then
          let w := entry.1.untop (ne_of_lt hfin)
          if _hw : w ≤ I.capacity then
            (nxt.relaxSA (outerIdx n width t d r) (outerIdx_lt hb.1 hb.2.1 hb.2.2)
              w (t, d, 0, 0)).tick 1
          else Timed.pure nxt |>.tick 1
        else Timed.pure nxt |>.tick 1
      else Timed.pure nxt := rfl

theorem outerPushSkipCell_steps_le (width t d r : ℕ) (prev nxt : OuterTbl n width) :
    (I.outerPushSkipCell width t d r prev nxt).steps ≤ 3 := by
  unfold outerPushSkipCell
  split_ifs with hb
  · dsimp only
    split_ifs <;> simp [SizedArray.relaxSA_steps]
  · simp

/-- Push a nonempty bucket triple `(k, rB, wB)` from outer state `(t, d, r)`. -/
@[expose] def outerPushTripleCell (zMin zMax : ℤ) (width k rB : ℕ) (wB : ℤ)
    (t d r : ℕ) (prev nxt : OuterTbl n width) : Timed (OuterTbl n width) :=
  if hb : t ≤ n ∧ d ≤ n ∧ r < width ∧ 0 < k then
    let entry := prev.get (outerIdx n width t d r) (outerIdx_lt hb.1 hb.2.1 hb.2.2.1)
    if hfin : entry.1 < ⊤ then
      let w := entry.1.untop (ne_of_lt hfin)
      let t' := t + k
      let d' := max d k
      let zB := zMin + (rB : ℤ)
      let z' := (zMin + (r : ℤ)) + zB
      let w' := w + wB
      if hpk : t' ≤ n ∧ d' ≤ n ∧ zMin ≤ z' ∧ z' ≤ zMax ∧ w' ≤ I.capacity ∧
          Int.toNat (z' - zMin) < width then
        (nxt.relaxSA (outerIdx n width t' d' (Int.toNat (z' - zMin)))
          (outerIdx_lt hpk.1 hpk.2.1 hpk.2.2.2.2.2) w' (t, d, k, zB)).tick 1
      else Timed.pure nxt |>.tick 1
    else Timed.pure nxt |>.tick 1
  else Timed.pure nxt

theorem outerPushTripleCell_def (zMin zMax : ℤ) (width k rB : ℕ) (wB : ℤ)
    (t d r : ℕ) (prev nxt : OuterTbl n width) :
    I.outerPushTripleCell zMin zMax width k rB wB t d r prev nxt =
      if hb : t ≤ n ∧ d ≤ n ∧ r < width ∧ 0 < k then
        let entry := prev.get (outerIdx n width t d r) (outerIdx_lt hb.1 hb.2.1 hb.2.2.1)
        if hfin : entry.1 < ⊤ then
          let w := entry.1.untop (ne_of_lt hfin)
          let t' := t + k
          let d' := max d k
          let zB := zMin + (rB : ℤ)
          let z' := (zMin + (r : ℤ)) + zB
          let w' := w + wB
          if hpk : t' ≤ n ∧ d' ≤ n ∧ zMin ≤ z' ∧ z' ≤ zMax ∧ w' ≤ I.capacity ∧
              Int.toNat (z' - zMin) < width then
            (nxt.relaxSA (outerIdx n width t' d' (Int.toNat (z' - zMin)))
              (outerIdx_lt hpk.1 hpk.2.1 hpk.2.2.2.2.2) w' (t, d, k, zB)).tick 1
          else Timed.pure nxt |>.tick 1
        else Timed.pure nxt |>.tick 1
      else Timed.pure nxt := rfl

theorem outerPushTripleCell_steps_le (zMin zMax : ℤ) (width k rB : ℕ) (wB : ℤ)
    (t d r : ℕ) (prev nxt : OuterTbl n width) :
    (I.outerPushTripleCell zMin zMax width k rB wB t d r prev nxt).steps ≤ 3 := by
  unfold outerPushTripleCell
  split_ifs with hb
  · dsimp only
    split_ifs <;> simp [SizedArray.relaxSA_steps]
  · simp

/-- Advance the outer DP across one monochromatic bucket `bData`. -/
@[expose] def outerPushBucket (zMin zMax : ℤ) (width : ℕ) (bData : SecondBucket n width)
    (hist : List (OuterTbl n width)) : Timed (List (OuterTbl n width)) :=
  match hist with
  | [] => Timed.pure []
  | prev :: rest =>
      (SizedArray.mkTimed ((n + 1) * (n + 1) * width)
          ((⊤ : WithTop ℤ), (none : Option (ℕ × ℕ × ℕ × ℤ)))).bind fun initTbl ↦
        (stepRange 0 (n + 1) 1 (fun t nxtT ↦
          stepRange 0 (n + 1) 1 (fun d nxtD ↦
            stepRange 0 width 1 (fun r nxtR ↦
              I.outerPushSkipCell width t d r prev nxtR) nxtD) nxtT) initTbl).bind fun tblSkip ↦
          (stepFoldl bData.triples 1 (fun tr acc ↦
            stepRange 0 (n + 1) 1 (fun t nxtT ↦
              stepRange 0 (n + 1) 1 (fun d nxtD ↦
                stepRange 0 width 1 (fun r nxtR ↦
                  I.outerPushTripleCell zMin zMax width tr.1 tr.2.1 tr.2.2 t d r prev nxtR)
                  nxtD) nxtT) acc) tblSkip).map fun nxt ↦ nxt :: prev :: rest

theorem outerPushBucket_steps_le (zMin zMax : ℤ) (width : ℕ) (bData : SecondBucket n width)
    (hist : List (OuterTbl n width)) :
    (I.outerPushBucket zMin zMax width bData hist).steps ≤
      (n + 1) * (n + 1) * (5 * width + 3) +
        bData.triples.length * ((n + 1) * (n + 1) * (4 * width + 2) + 1) := by
  cases hist with
  | nil => simp [outerPushBucket]
  | cons prev rest =>
      unfold outerPushBucket
      simp only [Timed.bind_steps, Timed.map_steps, SizedArray.mkTimed_steps]
      let initTbl := (SizedArray.mkTimed ((n + 1) * (n + 1) * width)
        ((⊤ : WithTop ℤ), (none : Option (ℕ × ℕ × ℕ × ℤ)))).val
      let tblSkip := (stepRange 0 (n + 1) 1 (fun t nxtT ↦
        stepRange 0 (n + 1) 1 (fun d nxtD ↦
          stepRange 0 width 1 (fun r nxtR ↦
            I.outerPushSkipCell width t d r prev nxtR) nxtD) nxtT) initTbl).val
      have hskip := (stepRange_const_spec (fun _ _ ↦ True) 1 ((n + 1) * (width * 4 + 1))
        (fun t nxtT ↦ stepRange 0 (n + 1) 1 (fun d nxtD ↦ stepRange 0 width 1
          (fun r nxtR ↦ I.outerPushSkipCell width t d r prev nxtR) nxtD) nxtT)
        (n + 1) 0 initTbl trivial
        fun t nxtT _ _ _ ↦ by
          refine ⟨trivial, ?_⟩
          exact (stepRange_const_spec (fun _ _ ↦ True) 1 (width * 4)
            (fun d nxtD ↦ stepRange 0 width 1
              (fun r nxtR ↦ I.outerPushSkipCell width t d r prev nxtR) nxtD)
            (n + 1) 0 nxtT trivial
            fun d nxtD _ _ _ ↦ by
              refine ⟨trivial, ?_⟩
              exact (stepRange_const_spec (fun _ _ ↦ True) 1 3
                (fun r nxtR ↦ I.outerPushSkipCell width t d r prev nxtR) width 0 nxtD trivial
                fun r nxtR _ _ _ ↦ ⟨trivial,
                  I.outerPushSkipCell_steps_le width t d r prev nxtR⟩).2).2).2
      have htr := (stepFoldl_prefix_spec (fun _ _ ↦ True) 1
        (fun tr acc ↦ stepRange 0 (n + 1) 1 (fun t nxtT ↦ stepRange 0 (n + 1) 1
          (fun d nxtD ↦ stepRange 0 width 1
            (fun r nxtR ↦
              I.outerPushTripleCell zMin zMax width tr.1 tr.2.1 tr.2.2 t d r prev nxtR)
            nxtD) nxtT) acc)
        ((n + 1) * (n + 1) * (4 * width + 2)) bData.triples tblSkip trivial
        fun _ tr acc _ _ ↦ by
          refine ⟨trivial, ?_⟩
          have hl := (stepRange_const_spec (fun _ _ ↦ True) 1 ((n + 1) * (width * 4 + 1))
            (fun t nxtT ↦ stepRange 0 (n + 1) 1 (fun d nxtD ↦ stepRange 0 width 1
              (fun r nxtR ↦
                I.outerPushTripleCell zMin zMax width tr.1 tr.2.1 tr.2.2 t d r prev nxtR)
              nxtD) nxtT)
            (n + 1) 0 acc trivial
            fun t nxtT _ _ _ ↦ by
              refine ⟨trivial, ?_⟩
              exact (stepRange_const_spec (fun _ _ ↦ True) 1 (width * 4)
                (fun d nxtD ↦ stepRange 0 width 1
                  (fun r nxtR ↦
                    I.outerPushTripleCell zMin zMax width tr.1 tr.2.1 tr.2.2 t d r prev nxtR)
                  nxtD)
                (n + 1) 0 nxtT trivial
                fun d nxtD _ _ _ ↦ by
                  refine ⟨trivial, ?_⟩
                  exact (stepRange_const_spec (fun _ _ ↦ True) 1 3
                    (fun r nxtR ↦
                      I.outerPushTripleCell zMin zMax width tr.1 tr.2.1 tr.2.2 t d r prev nxtR)
                    width 0 nxtD trivial
                    fun r nxtR _ _ _ ↦ ⟨trivial,
                      I.outerPushTripleCell_steps_le zMin zMax width tr.1 tr.2.1 tr.2.2
                        t d r prev nxtR⟩).2).2).2
          have hnn : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
          have hmul : (n + 1) * ((n + 1) * (width * 4 + 1) + 1) =
              (n + 1) * (n + 1) * (4 * width + 1) + (n + 1) := by ring
          nlinarith).2
      have hskip' :
          (stepRange 0 (n + 1) 1 (fun t nxtT ↦ stepRange 0 (n + 1) 1 (fun d nxtD ↦
            stepRange 0 width 1 (fun r nxtR ↦ I.outerPushSkipCell width t d r prev nxtR) nxtD)
            nxtT) initTbl).steps ≤
            (n + 1) * (n + 1) * (4 * width + 2) := by
        have hnn : n + 1 ≤ (n + 1) * (n + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
        have hmul : (n + 1) * ((n + 1) * (width * 4 + 1) + 1) =
            (n + 1) * (n + 1) * (4 * width + 1) + (n + 1) := by ring
        nlinarith
      have h1 : 1 ≤ (n + 1) * (n + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      change ((n + 1) * (n + 1) * width + 1) +
          ((stepRange 0 (n + 1) 1 _ initTbl).steps +
            (stepFoldl bData.triples 1 _ tblSkip).steps) ≤ _
      nlinarith

/-- Build the outer DP table history across all processed color buckets. -/
@[expose] def outerDPBuild (zMin zMax : ℤ) (width : ℕ) :
    List (SecondBucket n width) → Timed (List (OuterTbl n width))
  | [] => (outerStage0 n width I.capacity zMin zMax).map fun st0 ↦ [st0]
  | b :: bs =>
      (outerDPBuild zMin zMax width bs).bind fun hist ↦
        I.outerPushBucket zMin zMax width b hist

theorem outerDPBuild_steps_le (zMin zMax : ℤ) (width : ℕ) :
    ∀ bs : List (SecondBucket n width),
      (I.outerDPBuild zMin zMax width bs).steps ≤
        (n + 1) * (n + 1) * width + 2 +
          (bs.map fun b ↦ (n + 1) * (n + 1) * (5 * width + 3) +
            b.triples.length * ((n + 1) * (n + 1) * (4 * width + 2) + 1)).sum
  | [] => by
      simp only [outerDPBuild, Timed.map_steps, List.map_nil, List.sum_nil, Nat.add_zero]
      exact outerStage0_steps_le n width I.capacity zMin zMax
  | b :: bs => by
      simp only [outerDPBuild, Timed.bind_steps, List.map_cons, List.sum_cons]
      have ih := outerDPBuild_steps_le zMin zMax width bs
      have hpb := I.outerPushBucket_steps_le zMin zMax width b
        (I.outerDPBuild zMin zMax width bs).val
      omega

/-- Check a single terminal outer DP cell `(t, d, r)` for color and capacity feasibility. -/
@[expose] def outerTermStep (width : ℕ) (stN : OuterTbl n width)
    (t d r : ℕ) (best : Option (ℕ × ℕ × ℕ)) : Timed (Option (ℕ × ℕ × ℕ)) :=
  if hb : t ≤ n ∧ d ≤ n ∧ r < width then
    let entry := stN.get (outerIdx n width t d r) (outerIdx_lt hb.1 hb.2.1 hb.2.2)
    if 2 * d ≤ t + 1 ∧ entry.1 ≤ (I.capacity : WithTop ℤ) then
      match best with
      | none => Timed.pure (some (t, d, r)) |>.tick 2
      | some (_, _, br) =>
          if br < r then Timed.pure (some (t, d, r)) |>.tick 2
          else Timed.pure best |>.tick 2
    else Timed.pure best |>.tick 1
  else Timed.pure best

theorem outerTermStep_def {width : ℕ} (stN : OuterTbl n width) (t d r : ℕ)
    (best : Option (ℕ × ℕ × ℕ)) :
    I.outerTermStep width stN t d r best =
      if hb : t ≤ n ∧ d ≤ n ∧ r < width then
        let entry := stN.get (outerIdx n width t d r) (outerIdx_lt hb.1 hb.2.1 hb.2.2)
        if 2 * d ≤ t + 1 ∧ entry.1 ≤ (I.capacity : WithTop ℤ) then
          match best with
          | none => Timed.pure (some (t, d, r)) |>.tick 2
          | some (_, _, br) =>
              if br < r then Timed.pure (some (t, d, r)) |>.tick 2
              else Timed.pure best |>.tick 2
        else Timed.pure best |>.tick 1
      else Timed.pure best := rfl

/-- Scan the terminal outer DP table for the highest feasible profit level `r`. -/
@[expose] def outerTermScan (width : ℕ) (stN : OuterTbl n width) :
    Timed (Option (ℕ × ℕ × ℕ)) :=
  stepRange 0 (n + 1) 1 (fun t bT ↦
    stepRange 0 (n + 1) 1 (fun d bD ↦
      stepRange 0 width 1 (fun r bR ↦ I.outerTermStep width stN t d r bR) bD) bT) none

theorem outerTermScan_steps_le (width : ℕ) (stN : OuterTbl n width) :
    (I.outerTermScan width stN).steps ≤ (n + 1) * (n + 1) * (3 * width + 2) := by
  unfold outerTermScan
  have h := (stepRange_const_spec (fun _ _ ↦ True) 1 ((n + 1) * (width * 3 + 1))
    (fun t bT ↦ stepRange 0 (n + 1) 1 (fun d bD ↦
      stepRange 0 width 1 (fun r bR ↦ I.outerTermStep width stN t d r bR) bD) bT)
    (n + 1) 0 none trivial
    fun t bT _ _ _ ↦ by
      refine ⟨trivial, ?_⟩
      exact (stepRange_const_spec (fun _ _ ↦ True) 1 (width * 3)
        (fun d bD ↦ stepRange 0 width 1
          (fun r bR ↦ I.outerTermStep width stN t d r bR) bD)
        (n + 1) 0 bT trivial
        fun d bD _ _ _ ↦ by
          refine ⟨trivial, ?_⟩
          exact (stepRange_const_spec (fun _ _ ↦ True) 1 2
            (fun r bR ↦ I.outerTermStep width stN t d r bR) width 0 bD trivial
            fun r bR _ _ _ ↦ ⟨trivial, by
              unfold outerTermStep
              dsimp only
              split_ifs with hb hfeas
              · cases bR <;> dsimp only
                · simp
                · split_ifs <;> simp
              · simp
              · simp⟩).2).2).2
  have h1 : 1 ≤ (n + 1) := Nat.succ_pos _
  nlinarith

/-- Soundness invariant relating one outer DP table to the preceding table across `bData`. -/
@[expose] def OuterStageSound (zMin zMax : ℤ) (width : ℕ) (bData : SecondBucket n width)
    (prev nxt : OuterTbl n width) : Prop :=
  ∀ t d r (ht : t ≤ n) (hd : d ≤ n) (hr : r < width),
    let e := nxt.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)
    e.1 < ⊤ →
      ∃ w : ℤ, e.1 = (w : WithTop ℤ) ∧ w ≤ I.capacity ∧
        ∃ tPrev dPrev k : ℕ, ∃ ζB : ℤ, e.2 = some (tPrev, dPrev, k, ζB) ∧
          ∃ (ht0 : tPrev ≤ n) (hd0 : dPrev ≤ n),
            ((k = 0 ∧ tPrev = t ∧ dPrev = d ∧ ζB = 0 ∧
              (prev.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 = (w : WithTop ℤ)) ∨
             (0 < k ∧ ∃ hk_le : k ≤ bData.items.length, tPrev + k = t ∧ max dPrev k = d ∧
              ∃ bHead, bData.hist.head? = some bHead ∧
              ∃ hzB : zMin ≤ ζB ∧ ζB ≤ zMax ∧ Int.toNat (ζB - zMin) < width,
                ∃ (wB : ℤ),
                  (bHead.get (innerIdx width k (Int.toNat (ζB - zMin)))
                    (innerIdx_lt hk_le hzB.2.2)).1 = (wB : WithTop ℤ) ∧
                  wB ≤ I.capacity ∧
                  let zPrev := (zMin + (r : ℤ)) - ζB
                  ∃ hzP : zMin ≤ zPrev ∧ zPrev ≤ zMax ∧ Int.toNat (zPrev - zMin) < width,
                    ∃ wP : ℤ,
                      (prev.get (outerIdx n width tPrev dPrev (Int.toNat (zPrev - zMin)))
                        (outerIdx_lt ht0 hd0 hzP.2.2)).1 = (wP : WithTop ℤ) ∧
                      wP + wB = w))

/-- History soundness for the outer DP table stack across color buckets. -/
inductive OuterHistSound (pHat : Fin n → ℤ) (zMin zMax : ℤ) (width : ℕ) :
    List (SecondBucket n width) → List (OuterTbl n width) → Prop
  | nil (st0 : OuterTbl n width)
      (h0 : ∀ t d r (ht : t ≤ n) (hd : d ≤ n) (hr : r < width),
        let e := st0.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)
        e.1 < ⊤ →
          ∃ w : ℤ, e.1 = (w : WithTop ℤ) ∧ w ≤ I.capacity ∧ t = 0 ∧ d = 0 ∧
            zMin + (r : ℤ) = 0 ∧ w = 0) :
      OuterHistSound pHat zMin zMax width [] [st0]
  | cons {b : SecondBucket n width} {bs : List (SecondBucket n width)}
      {prev : OuterTbl n width} {rest : List (OuterTbl n width)}
      (hprev : OuterHistSound pHat zMin zMax width bs (prev :: rest))
      (hb_nd : b.items.Nodup)
      (hb_inner : I.InnerHistSound pHat zMin zMax b.items.length width b.items b.hist)
      (hb_mono : ∃ c : Fin m, ∀ x ∈ b.items, I.color x = c)
      (hb_disj : ∀ b' ∈ bs, ∀ x ∈ b.items, ∀ y ∈ b'.items, I.color x ≠ I.color y)
      (st : OuterTbl n width)
      (hsnd : I.OuterStageSound zMin zMax width b prev st) :
      OuterHistSound pHat zMin zMax width (b :: bs) (st :: prev :: rest)

/-- Two-level explicit backtracking across outer and inner DP histories. -/
@[expose] def outerBacktrack (pHat : Fin n → ℤ) (zMin : ℤ) (width : ℕ) :
    List (SecondBucket n width) → List (OuterTbl n width) → ℕ → ℕ → ℕ →
      Timed (Finset (Fin n))
  | [], _, _, _, _ => Timed.pure ∅
  | b :: bs, st :: rest, t, d, r =>
      if hb : t ≤ n ∧ d ≤ n ∧ r < width then
        let entry := st.get (outerIdx n width t d r) (outerIdx_lt hb.1 hb.2.1 hb.2.2)
        match entry.2 with
        | none => Timed.pure ∅
        | some (tPrev, dPrev, k, ζB) =>
            if k = 0 then
              (outerBacktrack pHat zMin width bs rest tPrev dPrev r).tick 1
            else
              let rB := Int.toNat (ζB - zMin)
              let rPrev := Int.toNat (((zMin + (r : ℤ)) - ζB) - zMin)
              ((innerBacktrackBucket pHat zMin b.items.length width b.items b.hist k rB).bind
                fun lB ↦
                  (outerBacktrack pHat zMin width bs rest tPrev dPrev rPrev).bind fun sRest ↦
                    listToFinsetUnionTimed lB sRest).tick 1
      else Timed.pure ∅
  | _ :: _, [], _, _, _ => Timed.pure ∅

theorem outerBacktrack_steps_le (pHat : Fin n → ℤ) (zMin : ℤ) (width : ℕ) :
    ∀ (bs : List (SecondBucket n width)) (hist : List (OuterTbl n width)) (t d r : ℕ),
      (outerBacktrack pHat zMin width bs hist t d r).steps ≤
        (bs.map (fun b ↦ 3 * b.items.length + 3)).sum + 1
  | [], _, _, _, _ => by simp [outerBacktrack]
  | _ :: _, [], _, _, _ => by simp [outerBacktrack]
  | b :: bs, st :: rest, t, d, r => by
      unfold outerBacktrack
      split_ifs
      · simp only
        rcases (st.get _ _).2 with _ | ⟨tPrev, dPrev, k, ζB⟩
        · simp
        · by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceIte, Timed.tick_steps, List.map_cons, List.sum_cons]
            have ih := outerBacktrack_steps_le pHat zMin width bs rest tPrev dPrev r
            omega
          · simp only [hk0, ↓reduceIte, Timed.tick_steps, Timed.bind_steps,
              List.map_cons, List.sum_cons]
            have h1 := innerBacktrackBucket_steps_le pHat zMin b.items.length width b.items
              b.hist k (Int.toNat (ζB - zMin))
            have hlen := innerBacktrackBucket_length_le pHat zMin b.items.length width b.items
              b.hist k (Int.toNat (ζB - zMin))
            have h2 := outerBacktrack_steps_le pHat zMin width bs rest tPrev dPrev
              (Int.toNat (((zMin + (r : ℤ)) - ζB) - zMin))
            have h3 := listToFinsetUnionTimed_steps_le
              (innerBacktrackBucket pHat zMin b.items.length width b.items b.hist k
                (Int.toNat (ζB - zMin))).val
              (outerBacktrack pHat zMin width bs rest tPrev dPrev
                (Int.toNat (((zMin + (r : ℤ)) - ζB) - zMin))).val
            omega
      · simp

private theorem innerBacktrackBucket_mem {pHat : Fin n → ℤ} {zMin : ℤ} {bLen width : ℕ} :
    ∀ (items : List (Fin n)) (hist : List (InnerTbl bLen width)) (k r : ℕ) (x : Fin n),
      x ∈ (innerBacktrackBucket pHat zMin bLen width items hist k r).val → x ∈ items
  | [], _, _, _, _, hx => by simp [innerBacktrackBucket] at hx
  | _ :: _, [], _, _, _, hx => by simp [innerBacktrackBucket] at hx
  | y :: ys, st :: rest, k, r, x, hx => by
      unfold innerBacktrackBucket at hx
      split_ifs at hx with hb
      · dsimp only at hx
        rcases hbp : (st.get (innerIdx width k r) (innerIdx_lt hb.1 hb.2)).2 with _ | (_ | _)
        · rw [hbp] at hx; simp only [Timed.tick_val] at hx
          exact List.mem_cons_of_mem y (innerBacktrackBucket_mem ys rest k r x hx)
        · rw [hbp] at hx; simp only [Timed.tick_val] at hx
          exact List.mem_cons_of_mem y (innerBacktrackBucket_mem ys rest k r x hx)
        · rw [hbp] at hx; simp only [Timed.tick_val, Timed.map_val, List.mem_cons] at hx
          rcases hx with rfl | hx'
          · exact List.Mem.head _
          · exact List.mem_cons_of_mem y (innerBacktrackBucket_mem ys rest (k - 1) _ x hx')
      · simp at hx

private theorem outerBacktrack_disj_mem {pHat : Fin n → ℤ} {zMin zMax : ℤ} {width : ℕ} :
    ∀ {bs : List (SecondBucket n width)} {hist : List (OuterTbl n width)},
      I.OuterHistSound pHat zMin zMax width bs hist →
      ∀ (t d r : ℕ) (x : Fin n), x ∈ (outerBacktrack pHat zMin width bs hist t d r).val →
        ∃ b ∈ bs, x ∈ b.items
  | [], [st0], OuterHistSound.nil _ _, t, d, r, x, hx => by
      simp [outerBacktrack] at hx
  | b :: bs, st :: prev :: rest, OuterHistSound.cons hprev _ _ _ _ _ _, t, d, r, x, hx => by
      unfold outerBacktrack at hx
      split_ifs at hx with hb
      · dsimp only at hx
        rcases hopt : (st.get (outerIdx n width t d r) (outerIdx_lt hb.1 hb.2.1 hb.2.2)).2 with
            _ | ⟨tPrev, dPrev, k, ζB⟩
        · rw [hopt] at hx; simp at hx
        · rw [hopt] at hx
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceIte, Timed.tick_val] at hx
            obtain ⟨b', hb', hx'⟩ :=
              outerBacktrack_disj_mem hprev tPrev dPrev r x hx
            exact ⟨b', List.mem_cons_of_mem b hb', hx'⟩
          · simp only [hk0, ↓reduceIte, Timed.tick_val, Timed.bind_val, listToFinsetUnionTimed_val,
              Finset.mem_union] at hx
            rcases hx with hxB | hxR
            · rw [List.mem_toFinset] at hxB
              exact ⟨b, List.Mem.head _, innerBacktrackBucket_mem _ _ _ _ _ hxB⟩
            · obtain ⟨b', hb', hx'⟩ :=
                outerBacktrack_disj_mem hprev tPrev dPrev _ x hxR
              exact ⟨b', List.mem_cons_of_mem b hb', hx'⟩
      · simp at hx

private theorem maxColorCount_union_mono (S₁ S₂ : Finset (Fin n)) (c : Fin m)
    (hc1 : ∀ x ∈ S₁, I.color x = c) (hc2 : ∀ y ∈ S₂, I.color y ≠ c) :
    I.maxColorCount (S₁ ∪ S₂) = max (I.maxColorCount S₂) S₁.card := by
  have hfil_c : (S₁ ∪ S₂) ∩ I.colorClass c = S₁ := by
    ext i; simp only [Finset.mem_inter, Finset.mem_union, mem_colorClass_iff]
    exact ⟨fun ⟨h, hc⟩ ↦ h.elim id fun hi ↦ False.elim (hc2 i hi hc),
      fun hi ↦ ⟨Or.inl hi, hc1 i hi⟩⟩
  apply le_antisymm
  · rw [maxColorCount_le_iff]
    intro c'
    rw [colorCount_def]
    by_cases hcc : c' = c
    · subst hcc; rw [hfil_c]; exact le_max_right _ _
    · have hfil : (S₁ ∪ S₂) ∩ I.colorClass c' = S₂ ∩ I.colorClass c' := by
        ext i; simp only [Finset.mem_inter, Finset.mem_union, mem_colorClass_iff]
        exact ⟨fun ⟨h, hc⟩ ↦ ⟨h.elim (fun hi ↦ False.elim (hcc (hc ▸ hc1 i hi))) id, hc⟩,
          fun ⟨hi, hc⟩ ↦ ⟨Or.inr hi, hc⟩⟩
      rw [hfil, ← colorCount_def]
      exact le_trans (I.colorCount_le_maxColorCount S₂ c') (le_max_left _ _)
  · refine max_le ?_ ?_
    · rw [maxColorCount_le_iff]
      intro c'
      by_cases hcc : c' = c
      · subst hcc
        have h0 : I.colorCount S₂ c' = 0 := by
          rw [colorCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro y hy; rw [Finset.mem_inter, mem_colorClass_iff] at hy; exact hc2 y hy.1 hy.2
        omega
      · have hle : I.colorCount S₂ c' ≤ I.colorCount (S₁ ∪ S₂) c' := by
          rw [colorCount_def, colorCount_def]
          exact Finset.card_le_card
            (Finset.inter_subset_inter Finset.subset_union_right Finset.Subset.rfl)
        exact le_trans hle (I.colorCount_le_maxColorCount _ c')
    · have hcS : I.colorCount (S₁ ∪ S₂) c = S₁.card := by rw [colorCount_def, hfil_c]
      rw [← hcS]
      exact I.colorCount_le_maxColorCount _ c

/-- Soundness of explicit two-level backtracking on any outer DP history satisfying
`OuterHistSound`. -/
theorem outerBacktrack_sound {pHat : Fin n → ℤ} {zMin zMax : ℤ} {width : ℕ} :
    ∀ {bs : List (SecondBucket n width)} {hist : List (OuterTbl n width)},
      I.OuterHistSound pHat zMin zMax width bs hist →
      ∀ (st : OuterTbl n width),
        hist.head? = some st →
        ∀ (t d r : ℕ) (ht : t ≤ n) (hd : d ≤ n) (hr : r < width),
          (st.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 < ⊤ →
          let S := (outerBacktrack pHat zMin width bs hist t d r).val
          S.card = t ∧ I.maxColorCount S = d ∧
          (I.withProfit pHat).totalProfit S = zMin + (r : ℤ) ∧
          ((I.totalWeight S : ℤ) : WithTop ℤ) =
            (st.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1
  | [], [st0], OuterHistSound.nil _ h0, st, hhead, t, d, r, ht, hd, hr, hfin => by
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      obtain ⟨w, hw_eq, _, ht0, hd0, hz0, hw0⟩ := h0 t d r ht hd hr hfin
      subst hw0
      simp only [outerBacktrack, Timed.pure_val, Finset.card_empty, maxColorCount_empty,
        totalProfit_empty, totalWeight_empty]
      exact ⟨ht0.symm, hd0.symm, hz0.symm, hw_eq.symm⟩
  | b :: bs, st :: prev :: rest,
      OuterHistSound.cons hprev hb_nd hb_inner hb_mono hb_disj _ hsnd,
      st', hhead, t, d, r, ht, hd, hr, hfin => by
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      obtain ⟨w, hw_eq, _, tPrev, dPrev, k, ζB, hback_eq, ht0, hd0, hcase⟩ :=
        hsnd t d r ht hd hr hfin
      have hb : t ≤ n ∧ d ≤ n ∧ r < width := ⟨ht, hd, hr⟩
      unfold outerBacktrack
      rw [dite_eq_left_of_eq_true (eq_true hb)]
      dsimp only
      rw [hback_eq]
      rcases hcase with ⟨rfl, ht_eq, hd_eq, _, hprev_eq⟩ |
          ⟨hk_pos, hk_le, ht_sum, hd_max, bHead, hbHead, hzB, wB, hwB_eq, _, hzP, wP,
            hwP_eq, hw_sum⟩
      · simp only [↓reduceIte, Timed.tick_val, ht_eq, hd_eq]
        have hfin_prev : (prev.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 < ⊤ := by
          rw [hprev_eq]; exact WithTop.coe_lt_top w
        have ih := outerBacktrack_sound hprev prev rfl t d r ht hd hr hfin_prev
        refine ⟨ih.1, ih.2.1, ih.2.2.1, ?_⟩
        rw [ih.2.2.2, hprev_eq, hw_eq]
      · have hk0 : k ≠ 0 := by omega
        let zPrev := (zMin + (r : ℤ)) - ζB
        simp only [hk0, ↓reduceIte, Timed.tick_val, Timed.bind_val, listToFinsetUnionTimed_val]
        have hfin_b :
            (bHead.get (innerIdx width k (Int.toNat (ζB - zMin)))
              (innerIdx_lt hk_le hzB.2.2)).1 < ⊤ := by
          rw [hwB_eq]; exact WithTop.coe_lt_top wB
        have hbt_b := I.innerBacktrackBucket_sound hb_nd hb_inner bHead hbHead
          k (Int.toNat (ζB - zMin)) hk_le hzB.2.2 hfin_b
        have hfin_prev :
            (prev.get (outerIdx n width tPrev dPrev (Int.toNat (zPrev - zMin)))
              (outerIdx_lt ht0 hd0 hzP.2.2)).1 < ⊤ := by
          rw [hwP_eq]; exact WithTop.coe_lt_top wP
        have ih := outerBacktrack_sound hprev prev rfl
          tPrev dPrev (Int.toNat (zPrev - zMin)) ht0 hd0 hzP.2.2 hfin_prev
        let Lb := (innerBacktrackBucket pHat zMin b.items.length width b.items b.hist k
          (Int.toNat (ζB - zMin))).val
        let Srest := (outerBacktrack pHat zMin width bs (prev :: rest) tPrev dPrev
          (Int.toNat (((zMin + (r : ℤ)) - ζB) - zMin))).val
        have hSrest_eq : Srest = (outerBacktrack pHat zMin width bs (prev :: rest) tPrev dPrev
            (Int.toNat (zPrev - zMin))).val := rfl
        have hLb_card : Lb.toFinset.card = k := by
          rw [List.toFinset_card_of_nodup hbt_b.1, hbt_b.2.2.1]
        have hLb_ne : Lb.toFinset.Nonempty := by
          rw [← Finset.card_pos, hLb_card]; exact hk_pos
        rcases hb_mono with ⟨c, hc_mono⟩
        have hc1 : ∀ x ∈ Lb.toFinset, I.color x = c := fun x hx ↦
          hc_mono x (List.mem_toFinset.mp (hbt_b.2.1 hx))
        have hc2 : ∀ y ∈ Srest, I.color y ≠ c := by
          intro y hy
          obtain ⟨b', hb', hy'⟩ := I.outerBacktrack_disj_mem hprev tPrev dPrev _ y hy
          obtain ⟨x0, hx0⟩ := hLb_ne
          have hx0_b : x0 ∈ b.items := List.mem_toFinset.mp (hbt_b.2.1 hx0)
          have hne := hb_disj b' hb' x0 hx0_b y hy'
          rw [hc_mono x0 hx0_b] at hne
          exact hne.symm
        have hdisj : Disjoint Lb.toFinset Srest := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          exact (hc2 x hx2) (hc1 x hx1)
        have hcard : (Lb.toFinset ∪ Srest).card = t := by
          rw [Finset.card_union_of_disjoint hdisj, hLb_card, hSrest_eq, ih.1]
          omega
        have hmaxc : I.maxColorCount (Lb.toFinset ∪ Srest) = d := by
          rw [I.maxColorCount_union_mono Lb.toFinset Srest c hc1 hc2, hSrest_eq, ih.2.1, hLb_card,
            hd_max]
        have hprof :
            (I.withProfit pHat).totalProfit (Lb.toFinset ∪ Srest) = zMin + (r : ℤ) := by
          rw [totalProfit_def, Finset.sum_union hdisj, ← totalProfit_def, ← totalProfit_def,
            hbt_b.2.2.2.1, hSrest_eq, ih.2.2.1]
          have h1 : zMin + (Int.toNat (ζB - zMin) : ℤ) = ζB := by
            have := hzB.1; omega
          have h2 : zMin + (Int.toNat (zPrev - zMin) : ℤ) = zPrev := by
            have := hzP.1; omega
          rw [h1, h2]
          dsimp only [zPrev]
          omega
        have hwt : ((I.totalWeight (Lb.toFinset ∪ Srest) : ℤ) : WithTop ℤ) =
            (st.get (outerIdx n width t d r) (outerIdx_lt ht hd hr)).1 := by
          have hwB_int : I.totalWeight Lb.toFinset = wB :=
            WithTop.coe_eq_coe.mp (by rw [hbt_b.2.2.2.2, hwB_eq])
          have hwP_int : I.totalWeight Srest = wP :=
            WithTop.coe_eq_coe.mp (by rw [hSrest_eq, ih.2.2.2, hwP_eq])
          rw [totalWeight_def, Finset.sum_union hdisj, ← totalWeight_def, ← totalWeight_def,
            hwB_int, hwP_int, add_comm wB wP, hw_sum, ← hw_eq]
        exact ⟨hcard, hmaxc, hprof, hwt⟩

/-- Core full-phase step-counted array execution of Algorithm 6.2 on arbitrary scaled profits
`pHat` and DP window `[zMin, zMax]`. -/
@[expose] def secondFPTASCore (pHat : Fin n → ℤ) (zMin zMax : ℤ) :
    Timed (SecondFPTASExecOutput n) :=
  let width := Int.toNat (zMax - zMin + 1)
  let grp := I.groupByColorTimed
  let built := I.buildAllBuckets pHat zMin zMax width grp.val
  let innerSt := grp.steps + built.steps
  let dpHist := I.outerDPBuild zMin zMax width built.val
  let scanRes :=
    match dpHist.val with
    | [] => Timed.pure none
    | stN :: _ => I.outerTermScan width stN
  let btRes :=
    match scanRes.val with
    | none => Timed.pure ∅
    | some (t, d, r) => outerBacktrack pHat zMin width built.val dpHist.val t d r
  let outerSt := dpHist.steps + scanRes.steps + btRes.steps
  ⟨⟨btRes.val, innerSt, outerSt⟩, innerSt + outerSt⟩

theorem secondFPTASCore_def (pHat : Fin n → ℤ) (zMin zMax : ℤ) :
    I.secondFPTASCore pHat zMin zMax =
      let width := Int.toNat (zMax - zMin + 1)
      let grp := I.groupByColorTimed
      let built := I.buildAllBuckets pHat zMin zMax width grp.val
      let innerSt := grp.steps + built.steps
      let dpHist := I.outerDPBuild zMin zMax width built.val
      let scanRes :=
        match dpHist.val with
        | [] => Timed.pure none
        | stN :: _ => I.outerTermScan width stN
      let btRes :=
        match scanRes.val with
        | none => Timed.pure ∅
        | some (t, d, r) => outerBacktrack pHat zMin width built.val dpHist.val t d r
      let outerSt := dpHist.steps + scanRes.steps + btRes.steps
      ⟨⟨btRes.val, innerSt, outerSt⟩, innerSt + outerSt⟩ := rfl

/-- Executable, step-counted memoized array implementation of Algorithm 6.2 (color-by-color
FPTAS) for lower bound `LB` and accuracy parameter `ε`, charging the $O(n)$ profit-window and
scaling setup as well as `listToFinsetUnionTimed` inside `Timed`. -/
@[expose] noncomputable def secondFPTASExec [NeZero n] (LB : ℤ) (ε : ℝ) :
    Timed (SecondFPTASExecOutput n) :=
  (profitWindowSetupTimed I.profit
    (fun allNonneg pmax ↦
      (if allNonneg then 0 else ⌊-(n : ℝ) * (pmax : ℝ) / I.scaleFactor LB ε⌋,
       if allNonneg then ⌈((3 * LB : ℤ) : ℝ) / I.scaleFactor LB ε⌉
       else ⌈(((3 * LB : ℤ) + (n : ℤ) * pmax : ℤ) : ℝ) / I.scaleFactor LB ε⌉))
    (fun pi ↦ ⌊(pi : ℝ) / I.scaleFactor LB ε⌋)).bind fun res ↦
      I.secondFPTASCore res.1 res.2.1 res.2.2

/-- Equational unfolding lemma for `secondFPTASExec`. -/
theorem secondFPTASExec_def [NeZero n] (LB : ℤ) (ε : ℝ) :
    I.secondFPTASExec LB ε =
      (profitWindowSetupTimed I.profit
        (fun allNonneg pmax ↦
          (if allNonneg then 0 else ⌊-(n : ℝ) * (pmax : ℝ) / I.scaleFactor LB ε⌋,
           if allNonneg then ⌈((3 * LB : ℤ) : ℝ) / I.scaleFactor LB ε⌉
           else ⌈(((3 * LB : ℤ) + (n : ℤ) * pmax : ℤ) : ℝ) / I.scaleFactor LB ε⌉))
        (fun pi ↦ ⌊(pi : ℝ) / I.scaleFactor LB ε⌋)).bind fun res ↦
          I.secondFPTASCore res.1 res.2.1 res.2.2 := rfl

end ColoredKnapsack

end Papers.arxiv_2609_17713

