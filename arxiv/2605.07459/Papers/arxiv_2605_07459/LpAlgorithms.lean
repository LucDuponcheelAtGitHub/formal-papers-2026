module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Asadi, Krishnendu Chatterjee, Alipasha
   Montaseri, Ali Shafiee, "On the Complexity of Discounted Robust MDPs with $L_p$ Uncertainty
   Sets", arXiv:2605.07459, https://arxiv.org/abs/2605.07459. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07459.Defs
public import PaperLib.Combinatorics.Additive.BoundedSubsetSums

import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Sort

/-!
# Greedy $L_1$ and $L_\infty$ Policy Improvement Algorithms and Structural Properties

This module formalizes §B.1.1 (`L1.tex`, lines 16–146) and the subset-sum structural encodings
from §B.1.4 (`L1.tex`, lines 401–432) of `arXiv:2605.07459`:

* Descending value enumerations `IsDescendingEnum` of `succ(s)` and discrete summation by parts
  for probability distributions on `succ(s)`.
* Algorithm 3 (`loneMaxDist`): worst-case transition distribution on
  $L_1$ uncertainty balls, cumulative prefix formula `min(1, ∑_{j ≤ i} p̂_{s, s_j} + δ_s / 2)`,
  optimality over `l1BallSet`, Property 1 (`prop_policy_structure`), and bounded-coefficient
  subset-sum representation (`c = 2`).
* Algorithm 4 (`linfMaxDist`): worst-case transition distribution on
  $L_\infty$ uncertainty balls, cumulative prefix formula, optimality over `linfBallSet`,
  Property 2 (`prop_linf_policy_structure`), and
  bounded-coefficient subset-sum representation (`c = 2`).
* Cumulative transition probabilities (`cumulativeProb`) and
  universal prefix dominance (`lemma_big_F_positive_l1`, `lemma_big_F_positive_linf`) for both
  $L_1$ and $L_\infty$ uncertainty sets.
-/

public section

universe u

namespace Papers.arxiv_2605_07459

open Finset PaperLib PaperLib.AdditiveCombinatorics PaperLib.MarkovDecision

/-! ### Descending Successor Enumerations and Summation by Parts -/

/-- An equivalence `e : Fin succ.card ≃ succ` enumerates `succ` in descending order of `v` if
`i ≤ j → v (e j) ≤ v (e i)` (`L1.tex`, lines 27, 79, 129). -/
@[expose]
def IsDescendingEnum {S : Type u} (succ : Finset S) (v : S → ℝ) (e : Fin succ.card ≃ succ) :
    Prop :=
  ∀ i j : Fin succ.card, i ≤ j → v (e j).1 ≤ v (e i).1

/-- Existence of a descending enumeration of any finite successor set `succ` with respect to any
value vector `v : S → ℝ`. -/
theorem exists_descendingEnum {S : Type u} (succ : Finset S) (v : S → ℝ) :
    ∃ e : Fin succ.card ≃ succ, IsDescendingEnum succ v e := by
  classical
  let rel : S → S → Bool := fun a b ↦ decide (v b ≤ v a)
  let L := succ.toList.mergeSort rel
  have hperm : L.Perm succ.toList := List.mergeSort_perm succ.toList rel
  have hlen : L.length = succ.card := by
    rw [hperm.length_eq, Finset.length_toList]
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList succ)
  have hmem : ∀ i : Fin succ.card, L[i.1]'(by omega) ∈ succ := by
    intro i
    have hm : L[i.1]'(by omega) ∈ L := List.getElem_mem _
    exact Finset.mem_toList.mp (hperm.subset hm)
  let toFun : Fin succ.card → succ := fun i ↦ ⟨L[i.1]'(by omega), hmem i⟩
  have hinj : Function.Injective toFun := by
    intro i j hij
    have hval : L[i.1]'(by omega) = L[j.1]'(by omega) := congr_arg Subtype.val hij
    exact Fin.ext ((hnodup.getElem_inj_iff).mp hval)
  have hbij : Function.Bijective toFun :=
    (Fintype.bijective_iff_injective_and_card toFun).mpr
      ⟨hinj, by simp [Fintype.card_coe]⟩
  have hpw : L.Pairwise (fun a b ↦ v b ≤ v a) := by
    have hms := List.pairwise_mergeSort (le := rel)
      (fun a b c hab hbc ↦ by
        simp only [rel, decide_eq_true_eq] at hab hbc ⊢
        exact hbc.trans hab)
      (fun a b ↦ by
        simp only [rel, Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (v b) (v a))
      succ.toList
    exact hms.imp fun h ↦ of_decide_eq_true h
  refine ⟨Equiv.ofBijective toFun hbij, fun i j hij ↦ ?_⟩
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact List.pairwise_iff_getElem.mp hpw i.1 j.1 (by omega) (by omega) hlt

/-- **Definition (`def:cumulative_transition`)** (`L1.tex`, lines 128–135):
given an enumeration `e : Fin succ.card ≃ succ`, the cumulative transition probability up to
index `i : Fin succ.card` is `F(i) = ∑_{j ≤ i} p_{e(j)}`. -/
@[expose]
def cumulativeProb {S : Type u} {succ : Finset S} (e : Fin succ.card ≃ succ) (p : S → ℝ)
    (i : Fin succ.card) : ℝ :=
  ∑ j ∈ univ.filter (· ≤ i), p (e j).1

/-- Prefix sum `∑_{j < r} p_{e(j)}` for `0 ≤ r ≤ succ.card`. -/
@[expose]
def prefixProb {S : Type u} {succ : Finset S} (e : Fin succ.card ≃ succ) (p : S → ℝ) (r : ℕ) :
    ℝ :=
  ∑ j ∈ univ.filter (fun j : Fin succ.card ↦ j.1 < r), p (e j).1

theorem prefixProb_zero {S : Type u} {succ : Finset S} (e : Fin succ.card ≃ succ) (p : S → ℝ) :
    prefixProb e p 0 = 0 := by
  simp [prefixProb]

theorem prefixProb_card {S : Type u} [Fintype S] {succ : Finset S} (e : Fin succ.card ≃ succ)
    {p : S → ℝ} (hp : p ∈ simplexOnSucc succ) :
    prefixProb e p succ.card = 1 := by
  have huniv : univ.filter (fun j : Fin succ.card ↦ j.1 < succ.card) = univ := by
    ext j; simp
  rw [prefixProb, huniv]
  have hbij : ∑ j : Fin succ.card, p (e j).1 = ∑ x : succ, p x.1 :=
    Equiv.sum_comp e fun x : succ ↦ p x.1
  rw [hbij, Finset.sum_coe_sort succ p]
  exact mem_simplexOnSucc_sum hp

theorem prefixProb_succ_eq_cumulativeProb {S : Type u} {succ : Finset S}
    (e : Fin succ.card ≃ succ) (p : S → ℝ) (i : Fin succ.card) :
    prefixProb e p (i.1 + 1) = cumulativeProb e p i := by
  unfold prefixProb cumulativeProb
  congr 1

theorem prefixProb_step {S : Type u} {succ : Finset S} (e : Fin succ.card ≃ succ) (p : S → ℝ)
    (j : Fin succ.card) :
    prefixProb e p (j.1 + 1) - prefixProb e p j.1 = p (e j).1 := by
  have hfilt : univ.filter (fun idx : Fin succ.card ↦ idx.1 < j.1 + 1) =
      insert j (univ.filter (fun idx : Fin succ.card ↦ idx.1 < j.1)) := by
    ext idx
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  have hnotmem : j ∉ univ.filter (fun idx : Fin succ.card ↦ idx.1 < j.1) := by simp
  unfold prefixProb
  rw [hfilt, sum_insert hnotmem]
  ring

private lemma abel_range_identity (m : ℕ) (F B : ℕ → ℝ) :
    ∑ j ∈ range (m + 1), (F (j + 1) - F j) * B j =
      F (m + 1) * B m - F 0 * B 0 + ∑ i ∈ range m, F (i + 1) * (B i - B (i + 1)) := by
  induction m with
  | zero => simp; ring
  | succ m ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    ring

/-- **Summation by parts on `succ`** (`L1.tex`, lines 195–201): for any `p, q ∈ Δ(succ)` and any
enumeration `e : Fin succ.card ≃ succ`,
`p ⬝ᵥ v - q ⬝ᵥ v = ∑_{i < |succ| - 1} (F^p(i) - F^q(i)) (v_{s_i} - v_{s_{i+1}})`. -/
theorem dotProduct_sub_eq_sum_cumulativeProb {S : Type u} [Fintype S] {succ : Finset S}
    (e : Fin succ.card ≃ succ) {p q : S → ℝ} (hp : p ∈ simplexOnSucc succ)
    (hq : q ∈ simplexOnSucc succ) (v : S → ℝ) :
    p ⬝ᵥ v - q ⬝ᵥ v =
      ∑ i : Fin (succ.card - 1),
        (cumulativeProb e p ⟨i.1, by omega⟩ - cumulativeProb e q ⟨i.1, by omega⟩) *
          (v (e ⟨i.1, by omega⟩).1 - v (e ⟨i.1 + 1, by omega⟩).1) := by
  have hdot : p ⬝ᵥ v - q ⬝ᵥ v = ∑ s' ∈ succ, (p s' - q s') * v s' := by
    rw [← sub_dotProduct]
    change ∑ s' : S, (p s' - q s') * v s' = ∑ s' ∈ succ, (p s' - q s') * v s'
    refine (sum_subset (subset_univ succ) fun s' _ hs' ↦ ?_).symm
    rw [hp.2 s' hs', hq.2 s' hs', sub_self, zero_mul]
  rw [hdot, ← Finset.sum_coe_sort succ (fun s' ↦ (p s' - q s') * v s'),
    ← Equiv.sum_comp e (fun x : succ ↦ (p x.1 - q x.1) * v x.1)]
  rcases Nat.eq_zero_or_pos succ.card with h0 | hpos
  · have h1 := mem_simplexOnSucc_sum hp
    rw [Finset.card_eq_zero.mp h0, sum_empty] at h1
    norm_num at h1
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    rw [Nat.succ_eq_add_one] at hm
    let F : ℕ → ℝ := fun r ↦ prefixProb e p r - prefixProb e q r
    let B : ℕ → ℝ := fun r ↦ if hr : r < succ.card then v (e ⟨r, hr⟩).1 else 0
    have hF0 : F 0 = 0 := by simp [F, prefixProb_zero]
    have hFk : F (m + 1) = 0 := by
      dsimp only [F]
      rw [← hm, prefixProb_card e hp, prefixProb_card e hq, sub_self]
    have hlhs : ∑ j : Fin succ.card, (p (e j).1 - q (e j).1) * v (e j).1 =
        ∑ r ∈ range (m + 1), (F (r + 1) - F r) * B r := by
      rw [← Fin.sum_univ_eq_sum_range _ (m + 1)]
      refine Fintype.sum_equiv (finCongr hm) _ _ fun j ↦ ?_
      have hj : j.1 < succ.card := j.2
      have hstep_p := prefixProb_step e p j
      have hstep_q := prefixProb_step e q j
      simp only [F, B, finCongr_apply, Fin.val_cast, hj, ↓reduceDIte]
      have hej : (⟨j.1, hj⟩ : Fin succ.card) = j := Fin.ext rfl
      rw [hej]
      congr 1
      linarith
    rw [hlhs, abel_range_identity m F B, hF0, hFk]
    simp only [zero_mul, sub_zero, zero_add]
    have hm_sub : succ.card - 1 = m := by omega
    rw [← Fin.sum_univ_eq_sum_range _ m]
    refine Fintype.sum_equiv (finCongr hm_sub.symm) _ _ fun i ↦ ?_
    have hi0 : i.1 < succ.card := by omega
    have hi1 : i.1 + 1 < succ.card := by omega
    simp only [F, B, finCongr_apply, Fin.val_cast, hi0, hi1, ↓reduceDIte]
    rw [prefixProb_succ_eq_cumulativeProb e p ⟨i.1, hi0⟩,
      prefixProb_succ_eq_cumulativeProb e q ⟨i.1, hi0⟩]

/-! ### Algorithm 3 (`alg:lone_max`) and Property 1 (`prop:policy_structure`) for $L_1$ -/

/-- Target cumulative distribution of Algorithm 3 (`\label{alg:lone_max}`, `L1.tex`, lines
29–52) along a descending enumeration `e : Fin succ.card ≃ succ`:
`F_L1(0) = 0`, `F_L1(k) = 1`, and `F_L1(r) =
  min(1, prefixProb e pHat r + δ / 2)` for `1 ≤ r < k`. -/
@[expose]
noncomputable def loneTargetPrefix {S : Type u} {succ : Finset S} (e : Fin succ.card ≃ succ)
    (pHat : S → ℝ) (δ : ℝ) (r : ℕ) : ℝ :=
  if r = 0 then 0
  else if r < succ.card then min 1 (prefixProb e pHat r + δ / 2)
  else 1

/-- **Algorithm 3 (`alg:lone_max`)** (`L1.tex`, lines 29–52): worst-case transition distribution
on `l1BallSet succ pHat δ` with respect to a descending enumeration `e` of `succ`. -/
@[expose]
noncomputable def loneMaxDist {S : Type u} [DecidableEq S] {succ : Finset S}
    (e : Fin succ.card ≃ succ) (pHat : S → ℝ) (δ : ℝ) : S → ℝ :=
  fun s' ↦
    if hs' : s' ∈ succ then
      let j := e.symm ⟨s', hs'⟩
      loneTargetPrefix e pHat δ (j.1 + 1) - loneTargetPrefix e pHat δ j.1
    else
      0

theorem loneMaxDist_apply_enum {S : Type u} [DecidableEq S] {succ : Finset S}
    (e : Fin succ.card ≃ succ) (pHat : S → ℝ) (δ : ℝ) (j : Fin succ.card) :
    loneMaxDist e pHat δ (e j).1 =
      loneTargetPrefix e pHat δ (j.1 + 1) - loneTargetPrefix e pHat δ j.1 := by
  simp [loneMaxDist, (e j).2]

theorem prefixProb_loneMaxDist {S : Type u} [DecidableEq S] {succ : Finset S}
    (e : Fin succ.card ≃ succ) (pHat : S → ℝ) (δ : ℝ) {r : ℕ} (hr : r ≤ succ.card) :
    prefixProb e (loneMaxDist e pHat δ) r = loneTargetPrefix e pHat δ r := by
  induction r with
  | zero => simp [prefixProb_zero, loneTargetPrefix]
  | succ r ih =>
    have hr_lt : r < succ.card := Nat.lt_of_succ_le hr
    have hstep := prefixProb_step e (loneMaxDist e pHat δ) ⟨r, hr_lt⟩
    rw [loneMaxDist_apply_enum, ih hr_lt.le] at hstep
    linarith

theorem cumulativeProb_loneMaxDist {S : Type u} [DecidableEq S] [Fintype S] {succ : Finset S}
    (e : Fin succ.card ≃ succ) {pHat : S → ℝ} (hpHat : pHat ∈ simplexOnSucc succ)
    {δ : ℝ} (hδ : 0 ≤ δ) (i : Fin succ.card) :
    cumulativeProb e (loneMaxDist e pHat δ) i = min 1 (cumulativeProb e pHat i + δ / 2) := by
  rw [← prefixProb_succ_eq_cumulativeProb, ← prefixProb_succ_eq_cumulativeProb,
    prefixProb_loneMaxDist e pHat δ i.2]
  unfold loneTargetPrefix
  rw [ite_eq_right (Nat.succ_ne_zero i.1)]
  split_ifs with hlt
  · rfl
  · have hi_eq : i.1 + 1 = succ.card := by omega
    rw [hi_eq, prefixProb_card e hpHat]
    symm
    exact min_eq_left (by linarith)

/-- Feasibility of Algorithm 3's output in `l1BallSet succ pHat δ`. -/
theorem loneMaxDist_mem_l1BallSet {S : Type u} [DecidableEq S] [Fintype S] {succ : Finset S}
    (hsucc : succ.Nonempty) (e : Fin succ.card ≃ succ) {pHat : S → ℝ}
    (hpHat : pHat ∈ simplexOnSucc succ) {δ : ℝ} (hδ : 0 ≤ δ) :
    loneMaxDist e pHat δ ∈ l1BallSet succ pHat δ := by
  have hk_pos : 0 < succ.card := Finset.card_pos.mpr hsucc
  have hstep_bounds : ∀ j : Fin succ.card,
      (j.1 = 0 → loneMaxDist e pHat δ (e j).1 = min 1 (pHat (e j).1 + δ / 2)) ∧
      (0 < j.1 → 0 ≤ loneMaxDist e pHat δ (e j).1 ∧
        loneMaxDist e pHat δ (e j).1 ≤ pHat (e j).1) := by
    intro j
    have hp_step := prefixProb_step e pHat j
    have hp_le1 : prefixProb e pHat (j.1 + 1) ≤ 1 := by
      rw [← prefixProb_card e hpHat]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun idx _ _ ↦ hpHat.1.1 (e idx).1
      intro idx hidx
      simp only [mem_filter, mem_univ, true_and] at hidx ⊢
      exact idx.2
    have hp_j_nonneg : 0 ≤ pHat (e j).1 := hpHat.1.1 (e j).1
    constructor
    · intro hj0
      have hj_zero : j = ⟨0, hk_pos⟩ := Fin.ext hj0
      subst hj_zero
      have hc := cumulativeProb_loneMaxDist e hpHat hδ ⟨0, hk_pos⟩
      have hc_eq : cumulativeProb e (loneMaxDist e pHat δ) ⟨0, hk_pos⟩ =
          loneMaxDist e pHat δ (e ⟨0, hk_pos⟩).1 := by
        have hflt : univ.filter (· ≤ (⟨0, hk_pos⟩ : Fin succ.card)) = {⟨0, hk_pos⟩} := by
          ext idx; simp [Fin.le_def, Fin.ext_iff]
        simp [cumulativeProb, hflt]
      have hp_eq : cumulativeProb e pHat ⟨0, hk_pos⟩ = pHat (e ⟨0, hk_pos⟩).1 := by
        have hflt : univ.filter (· ≤ (⟨0, hk_pos⟩ : Fin succ.card)) = {⟨0, hk_pos⟩} := by
          ext idx; simp [Fin.le_def, Fin.ext_iff]
        simp [cumulativeProb, hflt]
      rw [← hc_eq, hc, hp_eq]
    · intro hj_pos
      rw [loneMaxDist_apply_enum]
      have h1 : loneTargetPrefix e pHat δ (j.1 + 1) =
          min 1 (prefixProb e pHat (j.1 + 1) + δ / 2) := by
        unfold loneTargetPrefix
        rw [ite_eq_right (Nat.succ_ne_zero _)]
        split_ifs with hlt
        · rfl
        · have heq : j.1 + 1 = succ.card := by omega
          rw [heq, prefixProb_card e hpHat]
          exact (min_eq_left (by linarith)).symm
      have h0 : loneTargetPrefix e pHat δ j.1 = min 1 (prefixProb e pHat j.1 + δ / 2) := by
        unfold loneTargetPrefix
        rw [ite_eq_right hj_pos.ne', ite_eq_left j.2]
      rw [h1, h0]
      constructor
      · have hm : min 1 (prefixProb e pHat j.1 + δ / 2) ≤
            min 1 (prefixProb e pHat (j.1 + 1) + δ / 2) :=
          min_le_min_left 1 (by linarith)
        linarith
      · cases le_total 1 (prefixProb e pHat j.1 + δ / 2) with
        | inl hge1 =>
          rw [min_eq_left hge1, min_eq_left (by linarith)]
          linarith
        | inr hle1 =>
          rw [min_eq_right hle1]
          have hm2 : min 1 (prefixProb e pHat (j.1 + 1) + δ / 2) ≤
              prefixProb e pHat (j.1 + 1) + δ / 2 := min_le_right _ _
          linarith
  have hnonneg : ∀ s' : S, 0 ≤ loneMaxDist e pHat δ s' := by
    intro s'
    by_cases hs' : s' ∈ succ
    · let j := e.symm ⟨s', hs'⟩
      have hej : (e j).1 = s' := congr_arg Subtype.val (e.apply_symm_apply ⟨s', hs'⟩)
      rw [← hej]
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · rw [(hstep_bounds j).1 hj0]
        exact le_min zero_le_one (by linarith [hpHat.1.1 (e j).1])
      · exact ((hstep_bounds j).2 hjpos).1
    · simp [loneMaxDist, hs']
  have hsupp : ∀ s' : S, s' ∉ succ → loneMaxDist e pHat δ s' = 0 := by
    intro s' hs'; simp [loneMaxDist, hs']
  have hsum_succ : ∑ s' ∈ succ, loneMaxDist e pHat δ s' = 1 := by
    rw [← Finset.sum_coe_sort succ (loneMaxDist e pHat δ), ← Equiv.sum_comp e]
    have hp := prefixProb_loneMaxDist e pHat δ le_rfl
    have huniv : univ.filter (fun j : Fin succ.card ↦ j.1 < succ.card) = univ := by
      ext j; simp
    rw [prefixProb, huniv] at hp
    simpa [loneTargetPrefix, hk_pos.ne'] using hp
  have hsum_all : ∑ s' : S, loneMaxDist e pHat δ s' = 1 := by
    rw [← hsum_succ]
    exact (sum_subset (subset_univ succ) fun s' _ hs' ↦ hsupp s' hs').symm
  refine ⟨⟨⟨hnonneg, hsum_all⟩, hsupp⟩, ?_⟩
  rw [← Finset.sum_coe_sort succ (fun s' ↦ |loneMaxDist e pHat δ s' - pHat s'|),
    ← Equiv.sum_comp e]
  let j0 : Fin succ.card := ⟨0, hk_pos⟩
  have h0_eq : loneMaxDist e pHat δ (e j0).1 = min 1 (pHat (e j0).1 + δ / 2) :=
    (hstep_bounds j0).1 rfl
  have h0_ge : pHat (e j0).1 ≤ loneMaxDist e pHat δ (e j0).1 := by
    rw [h0_eq]
    exact le_min (hpHat.1.le_one (e j0).1) (by linarith)
  have h0_le : loneMaxDist e pHat δ (e j0).1 - pHat (e j0).1 ≤ δ / 2 := by
    rw [h0_eq]
    have hm : min 1 (pHat (e j0).1 + δ / 2) ≤ pHat (e j0).1 + δ / 2 := min_le_right _ _
    linarith
  have habs_sign : ∀ j : Fin succ.card,
      |loneMaxDist e pHat δ (e j).1 - pHat (e j).1| =
        if j = j0 then loneMaxDist e pHat δ (e j0).1 - pHat (e j0).1
        else pHat (e j).1 - loneMaxDist e pHat δ (e j).1 := by
    intro j
    split_ifs with hj
    · subst hj; exact abs_of_nonneg (sub_nonneg.mpr h0_ge)
    · have hj_pos : 0 < j.1 := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)
      have hle := ((hstep_bounds j).2 hj_pos).2
      rw [abs_sub_comm]
      exact abs_of_nonneg (sub_nonneg.mpr hle)
  simp_rw [habs_sign]
  have hsum_diff : ∑ j : Fin succ.card, (pHat (e j).1 - loneMaxDist e pHat δ (e j).1) = 0 := by
    rw [sum_sub_distrib]
    have h1 : ∑ j : Fin succ.card, pHat (e j).1 = 1 := by
      rw [Equiv.sum_comp e (fun x : succ ↦ pHat x.1), Finset.sum_coe_sort succ pHat]
      exact mem_simplexOnSucc_sum hpHat
    have h2 : ∑ j : Fin succ.card, loneMaxDist e pHat δ (e j).1 = 1 := by
      rw [Equiv.sum_comp e (fun x : succ ↦ loneMaxDist e pHat δ x.1),
        Finset.sum_coe_sort succ (loneMaxDist e pHat δ)]
      exact hsum_succ
    linarith
  have hrewrite : ∀ j : Fin succ.card,
      (if j = j0 then loneMaxDist e pHat δ (e j0).1 - pHat (e j0).1
       else pHat (e j).1 - loneMaxDist e pHat δ (e j).1) =
        (pHat (e j).1 - loneMaxDist e pHat δ (e j).1) +
          if j = j0 then 2 * (loneMaxDist e pHat δ (e j0).1 - pHat (e j0).1) else 0 := by
    intro j
    split_ifs with hj
    · subst hj; ring
    · ring
  simp_rw [hrewrite]
  rw [sum_add_distrib, hsum_diff, zero_add, sum_ite_eq' univ j0]
  simp only [mem_univ, ↓reduceIte]
  linarith

/-- **Lemma (`lemma:big_F_positive` for $L_1$)** (`L1.tex`, lines 139–146):
for every `q ∈ l1BallSet succ pHat δ` and every `i : Fin succ.card`,
`cumulativeProb e q i ≤ cumulativeProb e (loneMaxDist e pHat δ) i`. -/
theorem lemma_big_F_positive_l1 {S : Type u} [DecidableEq S] [Fintype S] {succ : Finset S}
    (e : Fin succ.card ≃ succ) {pHat : S → ℝ} (hpHat : pHat ∈ simplexOnSucc succ)
    {δ : ℝ} (hδ : 0 ≤ δ) {q : S → ℝ} (hq : q ∈ l1BallSet succ pHat δ) (i : Fin succ.card) :
    cumulativeProb e q i ≤ cumulativeProb e (loneMaxDist e pHat δ) i := by
  rw [cumulativeProb_loneMaxDist e hpHat hδ i]
  refine le_min ?_ ?_
  · rw [← mem_simplexOnSucc_sum hq.1, ← Finset.sum_coe_sort succ q, ← Equiv.sum_comp e]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ ↦ hq.1.1.1 (e j).1
  · let P_set := univ.filter (· ≤ i)
    have hsplit_q : ∑ j ∈ P_set, q (e j).1 + ∑ j ∈ P_setᶜ, q (e j).1 = 1 := by
      have htot : ∑ j : Fin succ.card, q (e j).1 = 1 := by
        rw [Equiv.sum_comp e (fun x : succ ↦ q x.1), Finset.sum_coe_sort succ q]
        exact mem_simplexOnSucc_sum hq.1
      linarith [sum_add_sum_compl P_set (fun j : Fin succ.card ↦ q (e j).1)]
    have hsplit_p : ∑ j ∈ P_set, pHat (e j).1 + ∑ j ∈ P_setᶜ, pHat (e j).1 = 1 := by
      have htot : ∑ j : Fin succ.card, pHat (e j).1 = 1 := by
        rw [Equiv.sum_comp e (fun x : succ ↦ pHat x.1), Finset.sum_coe_sort succ pHat]
        exact mem_simplexOnSucc_sum hpHat
      linarith [sum_add_sum_compl P_set (fun j : Fin succ.card ↦ pHat (e j).1)]
    have hl1 : ∑ j : Fin succ.card, |q (e j).1 - pHat (e j).1| ≤ δ := by
      rw [Equiv.sum_comp e (fun x : succ ↦ |q x.1 - pHat x.1|),
        Finset.sum_coe_sort succ (fun s' ↦ |q s' - pHat s'|)]
      exact hq.2
    have hl1_split : ∑ j ∈ P_set, |q (e j).1 - pHat (e j).1| +
        ∑ j ∈ P_setᶜ, |q (e j).1 - pHat (e j).1| ≤ δ := by
      rwa [sum_add_sum_compl]
    have hb1 : ∑ j ∈ P_set, q (e j).1 - ∑ j ∈ P_set, pHat (e j).1 ≤
        ∑ j ∈ P_set, |q (e j).1 - pHat (e j).1| := by
      rw [← sum_sub_distrib]
      exact sum_le_sum fun j _ ↦ le_abs_self _
    have hb2 : ∑ j ∈ P_setᶜ, pHat (e j).1 - ∑ j ∈ P_setᶜ, q (e j).1 ≤
        ∑ j ∈ P_setᶜ, |q (e j).1 - pHat (e j).1| := by
      rw [← sum_sub_distrib]
      refine sum_le_sum fun j _ ↦ ?_
      rw [abs_sub_comm]
      exact le_abs_self _
    change ∑ j ∈ P_set, q (e j).1 ≤ ∑ j ∈ P_set, pHat (e j).1 + δ / 2
    linarith

/-- **Optimality of Algorithm 3 (`alg:lone_max`)**: when `e` enumerates `succ` in descending order
of `v`, `loneMaxDist e pHat δ` maximizes `p ⬝ᵥ v` over `l1BallSet succ pHat δ`. -/
theorem loneMaxDist_maximizes {S : Type u} [DecidableEq S] [Fintype S] {succ : Finset S}
    (hsucc : succ.Nonempty) {v : S → ℝ} {e : Fin succ.card ≃ succ}
    (hdesc : IsDescendingEnum succ v e) {pHat : S → ℝ} (hpHat : pHat ∈ simplexOnSucc succ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    loneMaxDist e pHat δ ∈ l1BallSet succ pHat δ ∧
      loneMaxDist e pHat δ ⬝ᵥ v = worstCaseExpect (l1BallSet succ pHat δ) v := by
  have hmem := loneMaxDist_mem_l1BallSet hsucc e hpHat hδ
  refine ⟨hmem, le_antisymm
    (dotProduct_le_worstCaseExpect (isCompact_l1BallSet succ pHat δ) hmem v) ?_⟩
  refine worstCaseExpect_le_of_forall_le ⟨pHat, pHat_mem_l1BallSet hpHat hδ⟩ fun q hq ↦ ?_
  have hsbp := dotProduct_sub_eq_sum_cumulativeProb e hmem.1 hq.1 v
  have hnonneg : 0 ≤ ∑ i : Fin (succ.card - 1),
      (cumulativeProb e (loneMaxDist e pHat δ) ⟨i.1, by omega⟩ -
        cumulativeProb e q ⟨i.1, by omega⟩) *
        (v (e ⟨i.1, by omega⟩).1 - v (e ⟨i.1 + 1, by omega⟩).1) := by
    refine sum_nonneg fun i _ ↦ mul_nonneg ?_ ?_
    · exact sub_nonneg.mpr (lemma_big_F_positive_l1 e hpHat hδ hq ⟨i.1, by omega⟩)
    · exact sub_nonneg.mpr
        (hdesc ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (Fin.mk_le_mk.mpr (by omega)))
  linarith

/-- Structural predicate of **Property 1 (`prop:policy_structure`)** (`L1.tex`, lines 57–65):
`succ` partitions into four pairwise-disjoint sets `R_p, N_p, Z_p, I_p` with `|R_p| = 1`,
`|I_p| ≤ 1`, and the exact closed-form coordinate equations. -/
@[expose]
def HasL1PolicyStructure {S : Type u} [DecidableEq S] (succ : Finset S) (pHat : S → ℝ) (δ : ℝ)
    (p : S → ℝ) : Prop :=
  ∃ R_p N_p Z_p I_p : Finset S,
    Disjoint R_p N_p ∧ Disjoint R_p Z_p ∧ Disjoint R_p I_p ∧
    Disjoint N_p Z_p ∧ Disjoint N_p I_p ∧ Disjoint Z_p I_p ∧
    R_p ∪ N_p ∪ Z_p ∪ I_p = succ ∧
    R_p.card = 1 ∧
    (∀ s' ∈ R_p, p s' = min (pHat s' + δ / 2) 1) ∧
    (∀ s' ∈ N_p, p s' = pHat s') ∧
    (∀ s' ∈ Z_p, p s' = 0) ∧
    I_p.card ≤ 1 ∧
    (∀ s' ∈ I_p, p s' = pHat s' - δ / 2 + ∑ s'' ∈ Z_p, pHat s'')

private lemma disjoint_map_of_disjoint {α β : Type*} {f : α ↪ β} {s t : Finset α}
    (h : Disjoint s t) : Disjoint (s.map f) (t.map f) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨a, ha, rfl⟩ := mem_map.mp hx1
  obtain ⟨b, hb, hab⟩ := mem_map.mp hx2
  exact Finset.disjoint_left.mp h ha (f.injective hab ▸ hb)

/-- **Property 1 (`prop:policy_structure`)** (`L1.tex`, lines 57–65): every distribution generated
by Algorithm 3 (`loneMaxDist`) satisfies `HasL1PolicyStructure`. -/
theorem prop_policy_structure {S : Type u} [DecidableEq S] [Fintype S] {succ : Finset S}
    (hsucc : succ.Nonempty) (e : Fin succ.card ≃ succ) {pHat : S → ℝ}
    (hpHat : pHat ∈ simplexOnSucc succ) {δ : ℝ} (hδ : 0 ≤ δ) :
    HasL1PolicyStructure succ pHat δ (loneMaxDist e pHat δ) := by
  have hk_pos : 0 < succ.card := Finset.card_pos.mpr hsucc
  let j0 : Fin succ.card := ⟨0, hk_pos⟩
  let mapE : Fin succ.card ↪ S := ⟨fun j ↦ (e j).1, fun a b h ↦ e.injective (Subtype.ext h)⟩
  let rest : Finset (Fin succ.card) := univ.filter (fun j : Fin succ.card ↦ 0 < j.1)
  let zIdx : Finset (Fin succ.card) := rest.filter
    (fun j ↦ 1 ≤ prefixProb e pHat j.1 + δ / 2)
  let nIdx : Finset (Fin succ.card) := rest.filter
    (fun j ↦ prefixProb e pHat j.1 + δ / 2 < 1 ∧ prefixProb e pHat (j.1 + 1) + δ / 2 ≤ 1)
  let iIdx : Finset (Fin succ.card) := rest.filter
    (fun j ↦ prefixProb e pHat j.1 + δ / 2 < 1 ∧ 1 < prefixProb e pHat (j.1 + 1) + δ / 2)
  let R_p := ({j0} : Finset (Fin succ.card)).map mapE
  let N_p := nIdx.map mapE
  let Z_p := zIdx.map mapE
  let I_p := iIdx.map mapE
  have hp_mono : ∀ a b : ℕ, a ≤ b → prefixProb e pHat a ≤ prefixProb e pHat b := by
    intro a b hab
    refine sum_le_sum_of_subset_of_nonneg ?_ fun idx _ _ ↦ hpHat.1.1 (e idx).1
    intro idx hidx
    simp only [mem_filter, mem_univ, true_and] at hidx ⊢
    omega
  have hp_le1 : ∀ r : ℕ, prefixProb e pHat r ≤ 1 := by
    intro r
    rw [← prefixProb_card e hpHat]
    refine sum_le_sum_of_subset_of_nonneg ?_ fun idx _ _ ↦ hpHat.1.1 (e idx).1
    intro idx hidx
    simp only [mem_filter, mem_univ, true_and] at hidx ⊢
    exact idx.2
  have hlt_val : ∀ j ∈ rest,
      loneTargetPrefix e pHat δ (j.1 + 1) = min 1 (prefixProb e pHat (j.1 + 1) + δ / 2) ∧
        loneTargetPrefix e pHat δ j.1 = min 1 (prefixProb e pHat j.1 + δ / 2) := by
    intro j hj
    have hj_pos : 0 < j.1 := (mem_filter.mp hj).2
    constructor
    · unfold loneTargetPrefix
      rw [ite_eq_right (Nat.succ_ne_zero _)]
      split_ifs with hlt
      · rfl
      · have heq : j.1 + 1 = succ.card := by omega
        rw [heq, prefixProb_card e hpHat]
        exact (min_eq_left (by linarith)).symm
    · unfold loneTargetPrefix
      rw [ite_eq_right hj_pos.ne', ite_eq_left j.2]
  have hdisj_RN : Disjoint R_p N_p :=
    disjoint_map_of_disjoint (by simp [nIdx, rest, j0])
  have hdisj_RZ : Disjoint R_p Z_p :=
    disjoint_map_of_disjoint (by simp [zIdx, rest, j0])
  have hdisj_RI : Disjoint R_p I_p :=
    disjoint_map_of_disjoint (by simp [iIdx, rest, j0])
  have hdisj_NZ : Disjoint N_p Z_p := by
    refine disjoint_map_of_disjoint (Finset.disjoint_left.mpr fun j hjn hjz ↦ ?_)
    simp only [nIdx, zIdx, mem_filter] at hjn hjz
    linarith
  have hdisj_NI : Disjoint N_p I_p := by
    refine disjoint_map_of_disjoint (Finset.disjoint_left.mpr fun j hjn hji ↦ ?_)
    simp only [nIdx, iIdx, mem_filter] at hjn hji
    linarith
  have hdisj_ZI : Disjoint Z_p I_p := by
    refine disjoint_map_of_disjoint (Finset.disjoint_left.mpr fun j hjz hji ↦ ?_)
    simp only [zIdx, iIdx, mem_filter] at hjz hji
    linarith
  have hunion : R_p ∪ N_p ∪ Z_p ∪ I_p = succ := by
    have hidx_union : ({j0} : Finset (Fin succ.card)) ∪ nIdx ∪ zIdx ∪ iIdx = univ := by
      ext j
      simp only [mem_union, mem_singleton, nIdx, zIdx, iIdx, rest, mem_filter, mem_univ,
        true_and, iff_true]
      rcases Nat.eq_zero_or_pos j.1 with hj0 | hjpos
      · left; left; left; exact Fin.ext hj0
      · rcases lt_or_ge (prefixProb e pHat j.1 + δ / 2) 1 with hlt1 | hge1
        · rcases le_or_gt (prefixProb e pHat (j.1 + 1) + δ / 2) 1 with hle2 | hgt2
          · left; left; right; exact ⟨hjpos, hlt1, hle2⟩
          · right; exact ⟨hjpos, hlt1, hgt2⟩
        · left; right; exact ⟨hjpos, hge1⟩
    have hmap_union : R_p ∪ N_p ∪ Z_p ∪ I_p =
        (({j0} : Finset (Fin succ.card)) ∪ nIdx ∪ zIdx ∪ iIdx).map mapE := by
      simp [R_p, N_p, Z_p, I_p, map_union]
    rw [hmap_union, hidx_union]
    ext s'
    simp only [mem_map, mem_univ, true_and, mapE]
    constructor
    · rintro ⟨j, rfl⟩; exact (e j).2
    · intro hs'; exact ⟨e.symm ⟨s', hs'⟩, congr_arg Subtype.val (e.apply_symm_apply ⟨s', hs'⟩)⟩
  have hcard_R : R_p.card = 1 := by simp [R_p]
  have hR_val : ∀ s' ∈ R_p, loneMaxDist e pHat δ s' = min (pHat s' + δ / 2) 1 := by
    intro s' hs'
    simp only [R_p, mem_map, mem_singleton] at hs'
    rcases hs' with ⟨_, rfl, rfl⟩
    change loneMaxDist e pHat δ (e j0).1 = min (pHat (e j0).1 + δ / 2) 1
    have hc := cumulativeProb_loneMaxDist e hpHat hδ j0
    have hc_eq : cumulativeProb e (loneMaxDist e pHat δ) j0 = loneMaxDist e pHat δ (e j0).1 := by
      have hflt : univ.filter (· ≤ j0) = {j0} := by
        ext idx; simp [j0, Fin.le_def, Fin.ext_iff]
      simp [cumulativeProb, hflt]
    have hp_eq : cumulativeProb e pHat j0 = pHat (e j0).1 := by
      have hflt : univ.filter (· ≤ j0) = {j0} := by
        ext idx; simp [j0, Fin.le_def, Fin.ext_iff]
      simp [cumulativeProb, hflt]
    rw [← hc_eq, hc, hp_eq, min_comm]
  have hN_val : ∀ s' ∈ N_p, loneMaxDist e pHat δ s' = pHat s' := by
    intro s' hs'
    simp only [N_p, mem_map] at hs'
    rcases hs' with ⟨j, hj, rfl⟩
    simp only [nIdx, mem_filter] at hj
    obtain ⟨hj_rest, hlt1, hle2⟩ := hj
    obtain ⟨ht1, ht0⟩ := hlt_val j hj_rest
    change loneMaxDist e pHat δ (e j).1 = pHat (e j).1
    rw [loneMaxDist_apply_enum, ht1, ht0, min_eq_right hle2, min_eq_right hlt1.le]
    have hp_step := prefixProb_step e pHat j
    linarith
  have hZ_val : ∀ s' ∈ Z_p, loneMaxDist e pHat δ s' = 0 := by
    intro s' hs'
    simp only [Z_p, mem_map] at hs'
    rcases hs' with ⟨j, hj, rfl⟩
    simp only [zIdx, mem_filter] at hj
    obtain ⟨hj_rest, hge1⟩ := hj
    obtain ⟨ht1, ht0⟩ := hlt_val j hj_rest
    have hge2 : 1 ≤ prefixProb e pHat (j.1 + 1) + δ / 2 := by
      linarith [hp_mono j.1 (j.1 + 1) (Nat.le_succ _)]
    change loneMaxDist e pHat δ (e j).1 = 0
    rw [loneMaxDist_apply_enum, ht1, ht0, min_eq_left hge2, min_eq_left hge1, sub_self]
  have hcard_I : I_p.card ≤ 1 := by
    rw [Finset.card_map]
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
    simp only [iIdx, mem_filter] at hj₁ hj₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle := hp_mono (j₁.1 + 1) j₂.1 hlt
      linarith
    · have hle := hp_mono (j₂.1 + 1) j₁.1 hgt
      linarith
  have hI_val : ∀ s' ∈ I_p,
      loneMaxDist e pHat δ s' = pHat s' - δ / 2 + ∑ s'' ∈ Z_p, pHat s'' := by
    intro s' hs'
    simp only [I_p, mem_map] at hs'
    rcases hs' with ⟨j, hj, rfl⟩
    simp only [iIdx, mem_filter] at hj
    obtain ⟨hj_rest, hlt1, hgt2⟩ := hj
    obtain ⟨ht1, ht0⟩ := hlt_val j hj_rest
    have hz_eq : zIdx = univ.filter (fun l : Fin succ.card ↦ j.1 + 1 ≤ l.1) := by
      ext l
      simp only [zIdx, rest, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨_, hge⟩
        by_contra hlt_l
        have hle := hp_mono l.1 j.1 (by omega)
        linarith
      · intro hge_l
        exact ⟨by omega, by linarith [hp_mono (j.1 + 1) l.1 hge_l]⟩
    have hZ_sum : ∑ s'' ∈ Z_p, pHat s'' = 1 - prefixProb e pHat (j.1 + 1) := by
      rw [Finset.sum_map, hz_eq]
      have htot : ∑ l : Fin succ.card, pHat (e l).1 = 1 := by
        rw [Equiv.sum_comp e (fun x : succ ↦ pHat x.1), Finset.sum_coe_sort succ pHat]
        exact mem_simplexOnSucc_sum hpHat
      have hpart := sum_filter_add_sum_filter_not univ
        (fun l : Fin succ.card ↦ l.1 < j.1 + 1) (fun l ↦ pHat (e l).1)
      have hcompl : univ.filter (fun l : Fin succ.card ↦ ¬l.1 < j.1 + 1) =
          univ.filter (fun l : Fin succ.card ↦ j.1 + 1 ≤ l.1) := by
        ext l; simp only [mem_filter, mem_univ, true_and]; omega
      rw [hcompl] at hpart
      change ∑ l ∈ univ.filter (fun l : Fin succ.card ↦ j.1 + 1 ≤ l.1), pHat (e l).1 =
        1 - prefixProb e pHat (j.1 + 1)
      unfold prefixProb
      linarith
    change loneMaxDist e pHat δ (e j).1 = pHat (e j).1 - δ / 2 + ∑ s'' ∈ Z_p, pHat s''
    rw [loneMaxDist_apply_enum, ht1, ht0, min_eq_left hgt2.le, min_eq_right hlt1.le, hZ_sum]
    have hp_step := prefixProb_step e pHat j
    linarith
  exact ⟨R_p, N_p, Z_p, I_p, hdisj_RN, hdisj_RZ, hdisj_RI, hdisj_NZ, hdisj_NI, hdisj_ZI,
    hunion, hcard_R, hR_val, hN_val, hZ_val, hcard_I, hI_val⟩

/-! ### Algorithm 4 (`alg:linf_max`) and Property 2 (`prop:linf_policy_structure`) for $L_\infty$ -/

/-- Upper prefix sum `A_r = ∑_{j < r} min(1, pHat_{e(j)} + δ)` in Algorithm 4 (`L1.tex`,
lines 72–105). -/
@[expose]
def linfHighPrefix {S : Type u} {succ : Finset S} (e : Fin succ.card ≃ succ) (pHat : S → ℝ)
    (δ : ℝ) (r : ℕ) : ℝ :=
  ∑ j ∈ univ.filter (fun j : Fin succ.card ↦ j.1 < r), min 1 (pHat (e j).1 + δ)

/-- Lower-bound complement prefix `B_r = 1 - ∑_{j ≥ r} max(0, pHat_{e(j)} - δ)` in Algorithm 4. -/
@[expose]
def linfLowCompl {S : Type u} {succ : Finset S} (e : Fin succ.card ≃ succ) (pHat : S → ℝ)
    (δ : ℝ) (r : ℕ) : ℝ :=
  1 - ∑ j ∈ univ.filter (fun j : Fin succ.card ↦ r ≤ j.1), max 0 (pHat (e j).1 - δ)

/-- Target cumulative distribution `F_L∞(r) = min(A_r, B_r)` of Algorithm 4. -/
@[expose]
def linfTargetPrefix {S : Type u} {succ : Finset S} (e : Fin succ.card ≃ succ) (pHat : S → ℝ)
    (δ : ℝ) (r : ℕ) : ℝ :=
  min (linfHighPrefix e pHat δ r) (linfLowCompl e pHat δ r)

/-- **Algorithm 4 (`alg:linf_max`)** (`L1.tex`, lines 72–105): worst-case transition distribution
on `linfBallSet succ pHat δ` with respect to a descending enumeration `e` of `succ`. -/
@[expose]
noncomputable def linfMaxDist {S : Type u} [DecidableEq S] {succ : Finset S}
    (e : Fin succ.card ≃ succ) (pHat : S → ℝ) (δ : ℝ) : S → ℝ :=
  fun s' ↦
    if hs' : s' ∈ succ then
      let j := e.symm ⟨s', hs'⟩
      linfTargetPrefix e pHat δ (j.1 + 1) - linfTargetPrefix e pHat δ j.1
    else
      0

theorem linfMaxDist_apply_enum {S : Type u} [DecidableEq S] {succ : Finset S}
    (e : Fin succ.card ≃ succ) (pHat : S → ℝ) (δ : ℝ) (j : Fin succ.card) :
    linfMaxDist e pHat δ (e j).1 =
      linfTargetPrefix e pHat δ (j.1 + 1) - linfTargetPrefix e pHat δ j.1 := by
  simp [linfMaxDist, (e j).2]

private theorem linfHighPrefix_step {S : Type u} {succ : Finset S} (e : Fin succ.card ≃ succ)
    (pHat : S → ℝ) (δ : ℝ) (j : Fin succ.card) :
    linfHighPrefix e pHat δ (j.1 + 1) =
      linfHighPrefix e pHat δ j.1 + min 1 (pHat (e j).1 + δ) := by
  have hfilt : univ.filter (fun idx : Fin succ.card ↦ idx.1 < j.1 + 1) =
      insert j (univ.filter (fun idx : Fin succ.card ↦ idx.1 < j.1)) := by
    ext idx; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  have hnot : j ∉ univ.filter (fun idx : Fin succ.card ↦ idx.1 < j.1) := by simp
  unfold linfHighPrefix
  rw [hfilt, sum_insert hnot]
  ring

private theorem linfLowCompl_step {S : Type u} {succ : Finset S} (e : Fin succ.card ≃ succ)
    (pHat : S → ℝ) (δ : ℝ) (j : Fin succ.card) :
    linfLowCompl e pHat δ (j.1 + 1) =
      linfLowCompl e pHat δ j.1 + max 0 (pHat (e j).1 - δ) := by
  have hfilt : univ.filter (fun idx : Fin succ.card ↦ j.1 ≤ idx.1) =
      insert j (univ.filter (fun idx : Fin succ.card ↦ j.1 + 1 ≤ idx.1)) := by
    ext idx; simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]; omega
  have hnot : j ∉ univ.filter (fun idx : Fin succ.card ↦ j.1 + 1 ≤ idx.1) := by simp
  unfold linfLowCompl
  rw [hfilt, sum_insert hnot]
  ring

private theorem linfTargetPrefix_zero {S : Type u} [Fintype S] {succ : Finset S}
    (e : Fin succ.card ≃ succ) {pHat : S → ℝ} (hpHat : pHat ∈ simplexOnSucc succ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    linfTargetPrefix e pHat δ 0 = 0 := by
  have hA : linfHighPrefix e pHat δ 0 = 0 := by simp [linfHighPrefix]
  have hB : 0 ≤ linfLowCompl e pHat δ 0 := by
    unfold linfLowCompl
    have hsum_le : ∑ j ∈ univ.filter (fun j : Fin succ.card ↦ 0 ≤ j.1), max 0 (pHat (e j).1 - δ) ≤
        ∑ j : Fin succ.card, pHat (e j).1 := by
      refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ le_max_left _ _).trans ?_
      refine sum_le_sum fun j _ ↦ max_le (hpHat.1.1 (e j).1) (by linarith)
    have htot : ∑ j : Fin succ.card, pHat (e j).1 = 1 := by
      rw [Equiv.sum_comp e (fun x : succ ↦ pHat x.1), Finset.sum_coe_sort succ pHat]
      exact mem_simplexOnSucc_sum hpHat
    linarith
  unfold linfTargetPrefix
  rw [hA, min_eq_left hB]

private theorem linfTargetPrefix_card {S : Type u} [Fintype S] {succ : Finset S}
    (e : Fin succ.card ≃ succ) {pHat : S → ℝ} (hpHat : pHat ∈ simplexOnSucc succ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    linfTargetPrefix e pHat δ succ.card = 1 := by
  have hB : linfLowCompl e pHat δ succ.card = 1 := by
    have hemp : univ.filter (fun j : Fin succ.card ↦ succ.card ≤ j.1) = ∅ := by
      ext j; simp [Nat.not_le_of_gt j.2]
    simp [linfLowCompl, hemp]
  have hA : 1 ≤ linfHighPrefix e pHat δ succ.card := by
    have huniv : univ.filter (fun j : Fin succ.card ↦ j.1 < succ.card) = univ := by
      ext j; simp
    unfold linfHighPrefix
    rw [huniv]
    have htot : ∑ j : Fin succ.card, pHat (e j).1 = 1 := by
      rw [Equiv.sum_comp e (fun x : succ ↦ pHat x.1), Finset.sum_coe_sort succ pHat]
      exact mem_simplexOnSucc_sum hpHat
    calc
      1 = ∑ j : Fin succ.card, pHat (e j).1 := htot.symm
      _ ≤ ∑ j : Fin succ.card, min 1 (pHat (e j).1 + δ) :=
        sum_le_sum fun j _ ↦ le_min (hpHat.1.le_one (e j).1) (by linarith)
  unfold linfTargetPrefix
  rw [hB, min_eq_right hA]

theorem prefixProb_linfMaxDist {S : Type u} [DecidableEq S] [Fintype S] {succ : Finset S}
    (e : Fin succ.card ≃ succ) {pHat : S → ℝ} (hpHat : pHat ∈ simplexOnSucc succ)
    {δ : ℝ} (hδ : 0 ≤ δ) {r : ℕ} (hr : r ≤ succ.card) :
    prefixProb e (linfMaxDist e pHat δ) r = linfTargetPrefix e pHat δ r := by
  induction r with
  | zero => rw [prefixProb_zero, linfTargetPrefix_zero e hpHat hδ]
  | succ r ih =>
    have hr_lt : r < succ.card := Nat.lt_of_succ_le hr
    have hstep := prefixProb_step e (linfMaxDist e pHat δ) ⟨r, hr_lt⟩
    rw [linfMaxDist_apply_enum, ih hr_lt.le] at hstep
    linarith

theorem cumulativeProb_linfMaxDist {S : Type u} [DecidableEq S] [Fintype S] {succ : Finset S}
    (e : Fin succ.card ≃ succ) {pHat : S → ℝ} (hpHat : pHat ∈ simplexOnSucc succ)
    {δ : ℝ} (hδ : 0 ≤ δ) (i : Fin succ.card) :
    cumulativeProb e (linfMaxDist e pHat δ) i = linfTargetPrefix e pHat δ (i.1 + 1) := by
  rw [← prefixProb_succ_eq_cumulativeProb, prefixProb_linfMaxDist e hpHat hδ i.2]

/-- Coordinate bounds `max(0, pHat_{e(j)} - δ) ≤ linfMaxDist(e(j)) ≤ min(1, pHat_{e(j)} + δ)`. -/
theorem linfMaxDist_bounds_enum {S : Type u} [DecidableEq S] [Fintype S] {succ : Finset S}
    (e : Fin succ.card ≃ succ) {pHat : S → ℝ} (hpHat : pHat ∈ simplexOnSucc succ)
    {δ : ℝ} (hδ : 0 ≤ δ) (j : Fin succ.card) :
    max 0 (pHat (e j).1 - δ) ≤ linfMaxDist e pHat δ (e j).1 ∧
      linfMaxDist e pHat δ (e j).1 ≤ min 1 (pHat (e j).1 + δ) := by
  rw [linfMaxDist_apply_enum]
  unfold linfTargetPrefix
  rw [linfHighPrefix_step, linfLowCompl_step]
  set A := linfHighPrefix e pHat δ j.1
  set B := linfLowCompl e pHat δ j.1
  set hi := min 1 (pHat (e j).1 + δ)
  set lo := max 0 (pHat (e j).1 - δ)
  have hlo_le_hi : lo ≤ hi := by
    have h1 : lo ≤ pHat (e j).1 := max_le (hpHat.1.1 (e j).1) (by linarith)
    have h2 : pHat (e j).1 ≤ hi := le_min (hpHat.1.le_one (e j).1) (by linarith)
    exact h1.trans h2
  constructor
  · -- `min(A, B) + lo ≤ min(A + hi, B + lo)`
    have h1 : min A B + lo ≤ A + hi := by
      have : min A B ≤ A := min_le_left A B
      linarith
    have h2 : min A B + lo ≤ B + lo := by
      have : min A B ≤ B := min_le_right A B
      linarith
    have hm := le_min h1 h2
    linarith
  · -- `min(A + hi, B + lo) ≤ min(A, B) + hi`
    cases le_total A B with
    | inl hAB =>
      rw [min_eq_left hAB]
      exact sub_le_iff_le_add'.mpr (min_le_left _ _)
    | inr hBA =>
      rw [min_eq_right hBA]
      have hm : min (A + hi) (B + lo) ≤ B + lo := min_le_right _ _
      linarith

/-- Feasibility of Algorithm 4's output in `linfBallSet succ pHat δ`. -/
theorem linfMaxDist_mem_linfBallSet {S : Type u} [DecidableEq S] [Fintype S] {succ : Finset S}
    (e : Fin succ.card ≃ succ) {pHat : S → ℝ} (hpHat : pHat ∈ simplexOnSucc succ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    linfMaxDist e pHat δ ∈ linfBallSet succ pHat δ := by
  have hsupp : ∀ s' : S, s' ∉ succ → linfMaxDist e pHat δ s' = 0 := by
    intro s' hs'; simp [linfMaxDist, hs']
  have hnonneg : ∀ s' : S, 0 ≤ linfMaxDist e pHat δ s' := by
    intro s'
    by_cases hs' : s' ∈ succ
    · let j := e.symm ⟨s', hs'⟩
      have hej : (e j).1 = s' := congr_arg Subtype.val (e.apply_symm_apply ⟨s', hs'⟩)
      rw [← hej]
      exact (le_max_left 0 _).trans (linfMaxDist_bounds_enum e hpHat hδ j).1
    · simp [linfMaxDist, hs']
  have hsum_succ : ∑ s' ∈ succ, linfMaxDist e pHat δ s' = 1 := by
    rw [← Finset.sum_coe_sort succ (linfMaxDist e pHat δ), ← Equiv.sum_comp e]
    have hp := prefixProb_linfMaxDist e hpHat hδ le_rfl
    have huniv : univ.filter (fun j : Fin succ.card ↦ j.1 < succ.card) = univ := by
      ext j; simp
    rw [prefixProb, huniv, linfTargetPrefix_card e hpHat hδ] at hp
    exact hp
  have hsum_all : ∑ s' : S, linfMaxDist e pHat δ s' = 1 := by
    rw [← hsum_succ]
    exact (sum_subset (subset_univ succ) fun s' _ hs' ↦ hsupp s' hs').symm
  refine ⟨⟨⟨hnonneg, hsum_all⟩, hsupp⟩, fun s' hs' ↦ ?_⟩
  let j := e.symm ⟨s', hs'⟩
  have hej : (e j).1 = s' := congr_arg Subtype.val (e.apply_symm_apply ⟨s', hs'⟩)
  rw [← hej]
  obtain ⟨hlo, hhi⟩ := linfMaxDist_bounds_enum e hpHat hδ j
  have h1 : pHat (e j).1 - δ ≤ linfMaxDist e pHat δ (e j).1 := (le_max_right _ _).trans hlo
  have h2 : linfMaxDist e pHat δ (e j).1 ≤ pHat (e j).1 + δ := hhi.trans (min_le_right _ _)
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **Lemma (`lemma:big_F_positive` for $L_\infty$)** (`L1.tex`, lines 139–146):
for every `q ∈ linfBallSet succ pHat δ` and every `i : Fin succ.card`,
`cumulativeProb e q i ≤ cumulativeProb e (linfMaxDist e pHat δ) i`. -/
theorem lemma_big_F_positive_linf {S : Type u} [DecidableEq S] [Fintype S] {succ : Finset S}
    (e : Fin succ.card ≃ succ) {pHat : S → ℝ} (hpHat : pHat ∈ simplexOnSucc succ)
    {δ : ℝ} (hδ : 0 ≤ δ) {q : S → ℝ} (hq : q ∈ linfBallSet succ pHat δ) (i : Fin succ.card) :
    cumulativeProb e q i ≤ cumulativeProb e (linfMaxDist e pHat δ) i := by
  rw [cumulativeProb_linfMaxDist e hpHat hδ i]
  unfold linfTargetPrefix
  have hq_bounds : ∀ j : Fin succ.card,
      max 0 (pHat (e j).1 - δ) ≤ q (e j).1 ∧ q (e j).1 ≤ min 1 (pHat (e j).1 + δ) := by
    intro j
    have habs := abs_sub_le_iff.mp (hq.2 (e j).1 (e j).2)
    refine ⟨max_le (hq.1.1.1 (e j).1) (by linarith),
      le_min (hq.1.1.le_one (e j).1) (by linarith)⟩
  refine le_min ?_ ?_
  · rw [← prefixProb_succ_eq_cumulativeProb]
    unfold prefixProb linfHighPrefix
    exact sum_le_sum fun j _ ↦ (hq_bounds j).2
  · rw [← prefixProb_succ_eq_cumulativeProb]
    have htot : ∑ j : Fin succ.card, q (e j).1 = 1 := by
      rw [Equiv.sum_comp e (fun x : succ ↦ q x.1), Finset.sum_coe_sort succ q]
      exact mem_simplexOnSucc_sum hq.1
    have hpart := sum_filter_add_sum_filter_not univ
      (fun j : Fin succ.card ↦ j.1 < i.1 + 1) (fun j ↦ q (e j).1)
    have hcompl : univ.filter (fun j : Fin succ.card ↦ ¬j.1 < i.1 + 1) =
        univ.filter (fun j : Fin succ.card ↦ i.1 + 1 ≤ j.1) := by
      ext j; simp only [mem_filter, mem_univ, true_and]; omega
    rw [hcompl] at hpart
    have hlow : ∑ j ∈ univ.filter (fun j : Fin succ.card ↦ i.1 + 1 ≤ j.1),
        max 0 (pHat (e j).1 - δ) ≤
        ∑ j ∈ univ.filter (fun j : Fin succ.card ↦ i.1 + 1 ≤ j.1), q (e j).1 :=
      sum_le_sum fun j _ ↦ (hq_bounds j).1
    unfold prefixProb linfLowCompl
    linarith

/-- **Optimality of Algorithm 4 (`alg:linf_max`)**: when `e` enumerates `succ` in descending order
of `v`, `linfMaxDist e pHat δ` maximizes `p ⬝ᵥ v` over `linfBallSet succ pHat δ`. -/
theorem linfMaxDist_maximizes {S : Type u} [DecidableEq S] [Fintype S] {succ : Finset S}
    {v : S → ℝ} {e : Fin succ.card ≃ succ} (hdesc : IsDescendingEnum succ v e)
    {pHat : S → ℝ} (hpHat : pHat ∈ simplexOnSucc succ) {δ : ℝ} (hδ : 0 ≤ δ) :
    linfMaxDist e pHat δ ∈ linfBallSet succ pHat δ ∧
      linfMaxDist e pHat δ ⬝ᵥ v = worstCaseExpect (linfBallSet succ pHat δ) v := by
  have hmem := linfMaxDist_mem_linfBallSet e hpHat hδ
  refine ⟨hmem, le_antisymm
    (dotProduct_le_worstCaseExpect (isCompact_linfBallSet succ pHat δ) hmem v) ?_⟩
  refine worstCaseExpect_le_of_forall_le ⟨pHat, pHat_mem_linfBallSet hpHat hδ⟩ fun q hq ↦ ?_
  have hsbp := dotProduct_sub_eq_sum_cumulativeProb e hmem.1 hq.1 v
  have hnonneg : 0 ≤ ∑ i : Fin (succ.card - 1),
      (cumulativeProb e (linfMaxDist e pHat δ) ⟨i.1, by omega⟩ -
        cumulativeProb e q ⟨i.1, by omega⟩) *
        (v (e ⟨i.1, by omega⟩).1 - v (e ⟨i.1 + 1, by omega⟩).1) := by
    refine sum_nonneg fun i _ ↦ mul_nonneg ?_ ?_
    · exact sub_nonneg.mpr (lemma_big_F_positive_linf e hpHat hδ hq ⟨i.1, by omega⟩)
    · exact sub_nonneg.mpr
        (hdesc ⟨i.1, by omega⟩ ⟨i.1 + 1, by omega⟩ (Fin.mk_le_mk.mpr (by omega)))
  linarith

/-- Structural predicate of **Property 2 (`prop:linf_policy_structure`)** (`L1.tex`,
lines 109–117): `succ` partitions into four pairwise-disjoint sets `R_p, D_p, Z_p, I_p` with
`|I_p| ≤ 1` and the exact boundary/strict-interior coordinate characterizations. -/
@[expose]
def HasLinfPolicyStructure {S : Type u} [DecidableEq S] (succ : Finset S) (pHat : S → ℝ) (δ : ℝ)
    (p : S → ℝ) : Prop :=
  ∃ R_p D_p Z_p I_p : Finset S,
    Disjoint R_p D_p ∧ Disjoint R_p Z_p ∧ Disjoint R_p I_p ∧
    Disjoint D_p Z_p ∧ Disjoint D_p I_p ∧ Disjoint Z_p I_p ∧
    R_p ∪ D_p ∪ Z_p ∪ I_p = succ ∧
    (∀ s' ∈ R_p, p s' = min 1 (pHat s' + δ)) ∧
    (∀ s' ∈ D_p, p s' = pHat s' - δ) ∧
    (∀ s' ∈ Z_p, pHat s' ≤ δ ∧ p s' = 0) ∧
    I_p.card ≤ 1 ∧
    (∀ s' ∈ I_p, pHat s' - δ < p s' ∧ p s' < pHat s' + δ)

/-- **Property 2 (`prop:linf_policy_structure`)** (`L1.tex`, lines 109–117): every distribution
generated by Algorithm 4 (`linfMaxDist`) satisfies `HasLinfPolicyStructure`. -/
theorem prop_linf_policy_structure {S : Type u} [DecidableEq S] [Fintype S] {succ : Finset S}
    (e : Fin succ.card ≃ succ) {pHat : S → ℝ} (hpHat : pHat ∈ simplexOnSucc succ)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    HasLinfPolicyStructure succ pHat δ (linfMaxDist e pHat δ) := by
  let mapE : Fin succ.card ↪ S := ⟨fun j ↦ (e j).1, fun a b h ↦ e.injective (Subtype.ext h)⟩
  let A := linfHighPrefix e pHat δ
  let B := linfLowCompl e pHat δ
  -- `A r - B r` is monotone non-decreasing for `r ≤ succ.card`.
  have hdiff_step : ∀ j : Fin succ.card,
      (A (j.1 + 1) - B (j.1 + 1)) - (A j.1 - B j.1) =
        min 1 (pHat (e j).1 + δ) - max 0 (pHat (e j).1 - δ) := by
    intro j
    dsimp only [A, B]
    rw [linfHighPrefix_step, linfLowCompl_step]
    ring
  have hdiff_mono_step : ∀ j : Fin succ.card, A j.1 - B j.1 ≤ A (j.1 + 1) - B (j.1 + 1) := by
    intro j
    have h1 : max 0 (pHat (e j).1 - δ) ≤ pHat (e j).1 :=
      max_le (hpHat.1.1 (e j).1) (by linarith)
    have h2 : pHat (e j).1 ≤ min 1 (pHat (e j).1 + δ) :=
      le_min (hpHat.1.le_one (e j).1) (by linarith)
    linarith [hdiff_step j]
  have hdiff_mono : ∀ r₁ r₂ : ℕ, r₁ ≤ r₂ → r₂ ≤ succ.card → A r₁ - B r₁ ≤ A r₂ - B r₂ := by
    intro r₁ r₂ hr₁₂ hr₂
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hr₁₂
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : r₁ + k ≤ succ.card := by omega
      have hk_lt : r₁ + k < succ.card := by omega
      exact (ih (by omega) hk_le).trans (hdiff_mono_step ⟨r₁ + k, hk_lt⟩)
  let rIdx : Finset (Fin succ.card) := univ.filter (fun j ↦ A (j.1 + 1) ≤ B (j.1 + 1))
  let dzIdx : Finset (Fin succ.card) := univ.filter
    (fun j ↦ ¬A (j.1 + 1) ≤ B (j.1 + 1) ∧ B j.1 ≤ A j.1)
  let zIdx : Finset (Fin succ.card) := dzIdx.filter (fun j ↦ pHat (e j).1 ≤ δ)
  let dIdx : Finset (Fin succ.card) := dzIdx.filter (fun j ↦ ¬pHat (e j).1 ≤ δ)
  let iIdx : Finset (Fin succ.card) := univ.filter
    (fun j ↦ ¬A (j.1 + 1) ≤ B (j.1 + 1) ∧ ¬B j.1 ≤ A j.1)
  let R_p := rIdx.map mapE
  let D_p := dIdx.map mapE
  let Z_p := zIdx.map mapE
  let I_p := iIdx.map mapE
  have hdisj_RD : Disjoint R_p D_p :=
    disjoint_map_of_disjoint (Finset.disjoint_left.mpr fun j hjr hjd ↦ by
      simp only [rIdx, dIdx, dzIdx, mem_filter] at hjr hjd
      exact hjd.1.2.1 hjr.2)
  have hdisj_RZ : Disjoint R_p Z_p :=
    disjoint_map_of_disjoint (Finset.disjoint_left.mpr fun j hjr hjz ↦ by
      simp only [rIdx, zIdx, dzIdx, mem_filter] at hjr hjz
      exact hjz.1.2.1 hjr.2)
  have hdisj_RI : Disjoint R_p I_p :=
    disjoint_map_of_disjoint (Finset.disjoint_left.mpr fun j hjr hji ↦ by
      simp only [rIdx, iIdx, mem_filter] at hjr hji
      exact hji.2.1 hjr.2)
  have hdisj_DZ : Disjoint D_p Z_p :=
    disjoint_map_of_disjoint (Finset.disjoint_left.mpr fun j hjd hjz ↦ by
      simp only [dIdx, zIdx, mem_filter] at hjd hjz
      exact hjd.2 hjz.2)
  have hdisj_DI : Disjoint D_p I_p :=
    disjoint_map_of_disjoint (Finset.disjoint_left.mpr fun j hjd hji ↦ by
      simp only [dIdx, dzIdx, iIdx, mem_filter] at hjd hji
      exact hji.2.2 hjd.1.2.2)
  have hdisj_ZI : Disjoint Z_p I_p :=
    disjoint_map_of_disjoint (Finset.disjoint_left.mpr fun j hjz hji ↦ by
      simp only [zIdx, dzIdx, iIdx, mem_filter] at hjz hji
      exact hji.2.2 hjz.1.2.2)
  have hunion : R_p ∪ D_p ∪ Z_p ∪ I_p = succ := by
    have hidx_union : rIdx ∪ dIdx ∪ zIdx ∪ iIdx = univ := by
      ext j
      simp only [mem_union, rIdx, dIdx, zIdx, dzIdx, iIdx, mem_filter, mem_univ, true_and,
        iff_true]
      by_cases h1 : A (j.1 + 1) ≤ B (j.1 + 1)
      · left; left; left; exact h1
      · by_cases h2 : B j.1 ≤ A j.1
        · by_cases h3 : pHat (e j).1 ≤ δ
          · left; right; exact ⟨⟨h1, h2⟩, h3⟩
          · left; left; right; exact ⟨⟨h1, h2⟩, h3⟩
        · right; exact ⟨h1, h2⟩
    have hmap_u : R_p ∪ D_p ∪ Z_p ∪ I_p = (rIdx ∪ dIdx ∪ zIdx ∪ iIdx).map mapE := by
      simp [R_p, D_p, Z_p, I_p, map_union]
    rw [hmap_u, hidx_union]
    ext s'
    simp only [mem_map, mem_univ, true_and, mapE]
    exact ⟨fun ⟨j, hs⟩ ↦ hs ▸ (e j).2,
      fun hs' ↦ ⟨e.symm ⟨s', hs'⟩, congr_arg Subtype.val (e.apply_symm_apply ⟨s', hs'⟩)⟩⟩
  have hR_val : ∀ s' ∈ R_p, linfMaxDist e pHat δ s' = min 1 (pHat s' + δ) := by
    intro s' hs'
    simp only [R_p, mem_map] at hs'
    rcases hs' with ⟨j, hj, rfl⟩
    simp only [rIdx, mem_filter, mem_univ, true_and] at hj
    have hj0 : A j.1 ≤ B j.1 := by linarith [hdiff_mono_step j]
    change linfMaxDist e pHat δ (e j).1 = min 1 (pHat (e j).1 + δ)
    rw [linfMaxDist_apply_enum]
    unfold linfTargetPrefix
    rw [min_eq_left hj, min_eq_left hj0]
    have hst := linfHighPrefix_step e pHat δ j
    dsimp only [A] at hj hj0
    linarith
  have hDZ_val : ∀ j ∈ dzIdx, linfMaxDist e pHat δ (e j).1 = max 0 (pHat (e j).1 - δ) := by
    intro j hj
    simp only [dzIdx, mem_filter, mem_univ, true_and] at hj
    have hj1 : B (j.1 + 1) ≤ A (j.1 + 1) := le_of_not_ge hj.1
    rw [linfMaxDist_apply_enum]
    unfold linfTargetPrefix
    rw [min_eq_right hj1, min_eq_right hj.2]
    have hst := linfLowCompl_step e pHat δ j
    dsimp only [B] at hj hj1
    linarith
  have hD_val : ∀ s' ∈ D_p, linfMaxDist e pHat δ s' = pHat s' - δ := by
    intro s' hs'
    simp only [D_p, mem_map] at hs'
    rcases hs' with ⟨j, hj, rfl⟩
    simp only [dIdx, mem_filter] at hj
    change linfMaxDist e pHat δ (e j).1 = pHat (e j).1 - δ
    rw [hDZ_val j hj.1, max_eq_right (by linarith)]
  have hZ_val : ∀ s' ∈ Z_p, pHat s' ≤ δ ∧ linfMaxDist e pHat δ s' = 0 := by
    intro s' hs'
    simp only [Z_p, mem_map] at hs'
    rcases hs' with ⟨j, hj, rfl⟩
    simp only [zIdx, mem_filter] at hj
    refine ⟨hj.2, ?_⟩
    change linfMaxDist e pHat δ (e j).1 = 0
    rw [hDZ_val j hj.1, max_eq_left (by linarith)]
  have hcard_I : I_p.card ≤ 1 := by
    rw [Finset.card_map]
    refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
    simp only [iIdx, mem_filter, mem_univ, true_and] at hj₁ hj₂
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hm := hdiff_mono (j₁.1 + 1) j₂.1 hlt j₂.2.le
      linarith
    · have hm := hdiff_mono (j₂.1 + 1) j₁.1 hgt j₁.2.le
      linarith
  have hI_val : ∀ s' ∈ I_p,
      pHat s' - δ < linfMaxDist e pHat δ s' ∧ linfMaxDist e pHat δ s' < pHat s' + δ := by
    intro s' hs'
    simp only [I_p, mem_map] at hs'
    rcases hs' with ⟨j, hj, rfl⟩
    simp only [iIdx, mem_filter, mem_univ, true_and] at hj
    have hlt0 : A j.1 < B j.1 := not_le.mp hj.2
    have hlt1 : B (j.1 + 1) < A (j.1 + 1) := not_le.mp hj.1
    change pHat (e j).1 - δ < linfMaxDist e pHat δ (e j).1 ∧
      linfMaxDist e pHat δ (e j).1 < pHat (e j).1 + δ
    rw [linfMaxDist_apply_enum]
    unfold linfTargetPrefix
    have hA_step := linfHighPrefix_step e pHat δ j
    have hB_step := linfLowCompl_step e pHat δ j
    dsimp only [A, B] at hlt0 hlt1
    rw [min_eq_right hlt1.le, min_eq_left hlt0.le]
    have hmin_le : min 1 (pHat (e j).1 + δ) ≤ pHat (e j).1 + δ := min_le_right _ _
    have hle_max : pHat (e j).1 - δ ≤ max 0 (pHat (e j).1 - δ) := le_max_right _ _
    constructor <;> linarith
  exact ⟨R_p, D_p, Z_p, I_p, hdisj_RD, hdisj_RZ, hdisj_RI, hdisj_DZ, hdisj_DI, hdisj_ZI,
    hunion, hR_val, hD_val, hZ_val, hcard_I, hI_val⟩

/-! ### Bounded-Coefficient Subset-Sum Encodings of Prefix Gaps (`L1.tex`, lines 401–432) -/

/-- Indexed generator family `(pHat s', δ / 2, 1)` of size `|S| + 2` for $L_1$ cumulative
probability differences (`L1.tex`, line 406). -/
@[expose]
noncomputable def l1GenFamily {S : Type u} (pHat : S → ℝ) (δ : ℝ) : S ⊕ Fin 2 → ℝ
  | .inl s' => pHat s'
  | .inr 0 => δ / 2
  | .inr 1 => 1

/-- Indexed generator family `(pHat s', 1, 1 * δ, …, |S| * δ)` of size `2 |S| + 1` for $L_\infty$
cumulative probability differences (`L1.tex`, line 422). -/
@[expose]
def linfGenFamily {S : Type u} [Fintype S] (pHat : S → ℝ) (δ : ℝ) :
    S ⊕ Fin 1 ⊕ Fin (Fintype.card S) → ℝ
  | .inl s' => pHat s'
  | .inr (.inl _) => 1
  | .inr (.inr m) => ((m.1 + 1 : ℕ) : ℝ) * δ

/-- If `p ∈ Δ(succ)` has coordinate `p r₀ = 1` at some `r₀ ∈ succ`, then `p s' = 0` for all
`s' ≠ r₀`. -/
private lemma eq_zero_of_prob_eq_one {S : Type u} [Fintype S] {p : S → ℝ}
    (hp : IsProbDist p) {r₀ s' : S} (hr₀ : p r₀ = 1) (hne : s' ≠ r₀) : p s' = 0 := by
  classical
  have hle : p r₀ + p s' ≤ ∑ x : S, p x := by
    have hpair : ({r₀, s'} : Finset S).sum p = p r₀ + p s' :=
      Finset.sum_pair hne.symm
    rw [← hpair]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ ↦ hp.1 x
  linarith [hp.2, hp.1 s']

private lemma sum_indicator_int_mul {S : Type u} [DecidableEq S] [Fintype S]
    (U : Finset S) (f : S → ℝ) :
    (∑ x : S, ((if x ∈ U then (1 : ℤ) else 0 : ℤ) : ℝ) * f x) = ∑ x ∈ U, f x := by
  simp [apply_ite (Int.cast (R := ℝ)), ite_mul, sum_ite_mem]

/-- Any subset sum `∑_{s' ∈ T} p s'` (`T ⊆ succ`) of a distribution `p ∈ Δ(succ)` satisfying
`p = pHat` or `HasL1PolicyStructure succ pHat δ p` is a `{-1, 0, 1}`-combination of
`l1GenFamily pHat δ`. -/
theorem exists_unit_coeff_l1GenFamily {S : Type u} [DecidableEq S] [Fintype S]
    {succ T : Finset S} (hT : T ⊆ succ) {pHat p : S → ℝ} (hp : p ∈ simplexOnSucc succ)
    {δ : ℝ} (hstruct : p = pHat ∨ HasL1PolicyStructure succ pHat δ p) :
    ∃ d : S ⊕ Fin 2 → ℤ,
      (∀ x, |d x| ≤ 1) ∧ ∑ s' ∈ T, p s' = ∑ x, (d x : ℝ) * l1GenFamily pHat δ x := by
  rcases hstruct with rfl | ⟨R_p, N_p, Z_p, I_p, hRN, hRZ, hRI, hNZ, hNI, hZI, hunion,
      hcardR, hR, hN, hZ, hcardI, hI⟩
  · refine ⟨Sum.elim (fun s' ↦ if s' ∈ T then 1 else 0) (fun _ ↦ 0), ?_, ?_⟩
    · rintro (s' | i)
      · dsimp only [Sum.elim_inl]; split_ifs <;> norm_num
      · dsimp only [Sum.elim_inr]; norm_num
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, l1GenFamily,
        Int.cast_zero, zero_mul, sum_const_zero, add_zero]
      exact (sum_indicator_int_mul T p).symm
  · obtain ⟨r₀, hr₀_eq⟩ := Finset.card_eq_one.mp hcardR
    have hr₀_in_succ : r₀ ∈ succ := by rw [← hunion]; simp [hr₀_eq]
    by_cases hcap : 1 ≤ pHat r₀ + δ / 2
    · -- `p r₀ = 1`, so `p` is the point mass at `r₀`.
      have hpr₀ : p r₀ = 1 := by
        rw [hR r₀ (by simp [hr₀_eq]), min_eq_right hcap]
      have hsumT : ∑ s' ∈ T, p s' = if r₀ ∈ T then 1 else 0 := by
        by_cases hrT : r₀ ∈ T
        · rw [ite_eq_left hrT, ← add_sum_erase T p hrT, hpr₀]
          have h0 : ∑ x ∈ T.erase r₀, p x = 0 :=
            sum_eq_zero fun x hx ↦ eq_zero_of_prob_eq_one hp.1 hpr₀ (ne_of_mem_erase hx)
          linarith
        · rw [ite_eq_right hrT]
          exact sum_eq_zero fun x hx ↦ eq_zero_of_prob_eq_one hp.1 hpr₀ (fun h ↦ hrT (h ▸ hx))
      refine ⟨Sum.elim (fun _ ↦ 0) (fun k ↦ if k = 1 ∧ r₀ ∈ T then 1 else 0), ?_, ?_⟩
      · rintro (_ | k)
        · dsimp only [Sum.elim_inl]; norm_num
        · dsimp only [Sum.elim_inr]; split_ifs <;> norm_num
      · rw [hsumT]
        simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
          l1GenFamily, Fin.isValue, zero_ne_one, false_and, ↓reduceIte, true_and,
          Int.cast_zero, zero_mul, sum_const_zero, zero_add]
        split_ifs <;> simp
    · -- `p r₀ = pHat r₀ + δ / 2`.
      have hpr₀ : p r₀ = pHat r₀ + δ / 2 := by
        rw [hR r₀ (by simp [hr₀_eq]), min_eq_left (le_of_not_ge hcap)]
      have hpartT : T = (T ∩ R_p) ∪ (T ∩ N_p) ∪ (T ∩ Z_p) ∪ (T ∩ I_p) := by
        ext x
        have hx_u : x ∈ T → x ∈ R_p ∪ N_p ∪ Z_p ∪ I_p := fun hx ↦ hunion ▸ hT hx
        simp only [mem_union] at hx_u
        simp only [mem_union, mem_inter]
        tauto
      have hd_RN : Disjoint (T ∩ R_p) (T ∩ N_p) := hRN.mono inter_subset_right inter_subset_right
      have hd_RZ : Disjoint ((T ∩ R_p) ∪ (T ∩ N_p)) (T ∩ Z_p) :=
        Finset.disjoint_union_left.mpr
          ⟨hRZ.mono inter_subset_right inter_subset_right,
           hNZ.mono inter_subset_right inter_subset_right⟩
      have hd_RI : Disjoint ((T ∩ R_p) ∪ (T ∩ N_p) ∪ (T ∩ Z_p)) (T ∩ I_p) :=
        Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr
            ⟨hRI.mono inter_subset_right inter_subset_right,
             hNI.mono inter_subset_right inter_subset_right⟩,
           hZI.mono inter_subset_right inter_subset_right⟩
      have hsum_split : ∑ s' ∈ T, p s' =
          ∑ s' ∈ T ∩ R_p, p s' + ∑ s' ∈ T ∩ N_p, p s' +
            ∑ s' ∈ T ∩ Z_p, p s' + ∑ s' ∈ T ∩ I_p, p s' := by
        conv_lhs => rw [hpartT]
        rw [sum_union hd_RI, sum_union hd_RZ, sum_union hd_RN]
      have hsum_R : ∑ s' ∈ T ∩ R_p, p s' =
          (∑ s' ∈ T ∩ R_p, pHat s') + (if r₀ ∈ T then 1 else 0) * (δ / 2) := by
        rw [hr₀_eq]
        by_cases hrT : r₀ ∈ T
        · have hi : T ∩ {r₀} = {r₀} := by ext x; simp [hrT]
          rw [hi, ite_eq_left hrT, sum_singleton, sum_singleton, hpr₀]
          ring
        · have hi : T ∩ {r₀} = ∅ := by ext x; simp [hrT]
          rw [hi, ite_eq_right hrT, sum_empty, sum_empty]
          ring
      have hsum_N : ∑ s' ∈ T ∩ N_p, p s' = ∑ s' ∈ T ∩ N_p, pHat s' :=
        sum_congr rfl fun s' hs' ↦ hN s' (mem_inter.mp hs').2
      have hsum_Z : ∑ s' ∈ T ∩ Z_p, p s' = 0 :=
        sum_eq_zero fun s' hs' ↦ hZ s' (mem_inter.mp hs').2
      by_cases hTI : (T ∩ I_p).Nonempty
      · obtain ⟨q₀, hq₀⟩ := hTI
        have hTI_eq : T ∩ I_p = {q₀} := by
          refine Finset.eq_singleton_iff_unique_mem.mpr ⟨hq₀, fun x hx ↦ ?_⟩
          exact Finset.card_le_one.mp hcardI x (mem_inter.mp hx).2 q₀ (mem_inter.mp hq₀).2
        have hsum_I : ∑ s' ∈ T ∩ I_p, p s' =
            pHat q₀ - δ / 2 + ∑ s'' ∈ Z_p, pHat s'' := by
          rw [hTI_eq, sum_singleton]
          exact hI q₀ (mem_inter.mp hq₀).2
        let S_nom : Finset S := (T ∩ R_p) ∪ (T ∩ N_p) ∪ {q₀} ∪ Z_p
        have hq₀_in_I : q₀ ∈ I_p := (mem_inter.mp hq₀).2
        have hd1 : Disjoint ((T ∩ R_p) ∪ (T ∩ N_p)) {q₀} :=
          Finset.disjoint_singleton_right.mpr fun hm ↦ by
            rcases mem_union.mp hm with h1 | h2
            · exact Finset.disjoint_left.mp hRI (mem_inter.mp h1).2 hq₀_in_I
            · exact Finset.disjoint_left.mp hNI (mem_inter.mp h2).2 hq₀_in_I
        have hd2 : Disjoint ((T ∩ R_p) ∪ (T ∩ N_p) ∪ {q₀}) Z_p := by
          refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨?_, ?_⟩, ?_⟩
          · exact hRZ.mono_left inter_subset_right
          · exact hNZ.mono_left inter_subset_right
          · exact Finset.disjoint_singleton_left.mpr
              (Finset.disjoint_right.mp hZI hq₀_in_I)
        have hnom_sum : ∑ s' ∈ S_nom, pHat s' =
            (∑ s' ∈ T ∩ R_p, pHat s') + (∑ s' ∈ T ∩ N_p, pHat s') +
              pHat q₀ + ∑ s'' ∈ Z_p, pHat s'' := by
          dsimp only [S_nom]
          rw [sum_union hd2, sum_union hd1, sum_union hd_RN, sum_singleton]
        let cδ : ℤ := (if r₀ ∈ T then 1 else 0) - 1
        refine ⟨Sum.elim (fun s' ↦ if s' ∈ S_nom then 1 else 0)
            (fun k ↦ if k = 0 then cδ else 0), ?_, ?_⟩
        · rintro (s' | k)
          · dsimp only [Sum.elim_inl]; split_ifs <;> norm_num
          · dsimp only [Sum.elim_inr]
            fin_cases k
            · dsimp only [cδ]; split_ifs <;> norm_num
            · norm_num
        · rw [hsum_split, hsum_R, hsum_N, hsum_Z, hsum_I]
          simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
            l1GenFamily, ↓reduceIte, Fin.isValue, one_ne_zero, Int.cast_zero, zero_mul, add_zero]
          rw [sum_indicator_int_mul S_nom pHat, hnom_sum]
          dsimp only [cδ]
          push_cast
          split_ifs <;> ring
      · rw [Finset.not_nonempty_iff_eq_empty] at hTI
        have hsum_I : ∑ s' ∈ T ∩ I_p, p s' = 0 := by rw [hTI, sum_empty]
        let S_nom : Finset S := (T ∩ R_p) ∪ (T ∩ N_p)
        have hnom_sum : ∑ s' ∈ S_nom, pHat s' =
            (∑ s' ∈ T ∩ R_p, pHat s') + ∑ s' ∈ T ∩ N_p, pHat s' :=
          sum_union hd_RN
        let cδ : ℤ := if r₀ ∈ T then 1 else 0
        refine ⟨Sum.elim (fun s' ↦ if s' ∈ S_nom then 1 else 0)
            (fun k ↦ if k = 0 then cδ else 0), ?_, ?_⟩
        · rintro (s' | k)
          · dsimp only [Sum.elim_inl]; split_ifs <;> norm_num
          · dsimp only [Sum.elim_inr]
            fin_cases k
            · dsimp only [cδ]; split_ifs <;> norm_num
            · norm_num
        · rw [hsum_split, hsum_R, hsum_N, hsum_Z, hsum_I]
          simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Sum.elim_inl, Sum.elim_inr,
            l1GenFamily, ↓reduceIte, Fin.isValue, one_ne_zero, Int.cast_zero, zero_mul, add_zero]
          rw [sum_indicator_int_mul S_nom pHat, hnom_sum]
          dsimp only [cδ]
          split_ifs
          · push_cast; ring
          · simp

/-- Any subset sum `∑_{s' ∈ T} p s'` (`T ⊆ succ`) of a distribution `p ∈ Δ(succ)` satisfying
`p = pHat` or `HasLinfPolicyStructure succ pHat δ p` is a `{-1, 0, 1}`-combination of
`linfGenFamily pHat δ`. -/
theorem exists_unit_coeff_linfGenFamily {S : Type u} [DecidableEq S] [Fintype S]
    {succ T : Finset S} (hT : T ⊆ succ) {pHat p : S → ℝ} (hp : p ∈ simplexOnSucc succ)
    {δ : ℝ} (hstruct : p = pHat ∨ HasLinfPolicyStructure succ pHat δ p) :
    ∃ d : S ⊕ Fin 1 ⊕ Fin (Fintype.card S) → ℤ,
      (∀ x, |d x| ≤ 1) ∧ ∑ s' ∈ T, p s' = ∑ x, (d x : ℝ) * linfGenFamily pHat δ x := by
  rcases hstruct with rfl | ⟨R_p, D_p, Z_p, I_p, hRD, hRZ, hRI, hDZ, hDI, hZI, hunion,
      hR, hD, hZ, hcardI, _⟩
  · refine ⟨Sum.elim (fun s' ↦ if s' ∈ T then 1 else 0) (fun _ ↦ 0), ?_, ?_⟩
    · rintro (s' | (_ | _))
      · dsimp only [Sum.elim_inl]; split_ifs <;> norm_num
      · dsimp only [Sum.elim_inr]; norm_num
      · dsimp only [Sum.elim_inr]; norm_num
    · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, linfGenFamily,
        Int.cast_zero, zero_mul, sum_const_zero, add_zero]
      exact (sum_indicator_int_mul T p).symm
  · -- First handle the degenerate case where some `r₀ ∈ succ` has `p r₀ = 1`.
    by_cases hex1 : ∃ r₀ ∈ succ, p r₀ = 1
    · obtain ⟨r₀, _, hpr₀⟩ := hex1
      have hsumT : ∑ s' ∈ T, p s' = if r₀ ∈ T then 1 else 0 := by
        by_cases hrT : r₀ ∈ T
        · rw [ite_eq_left hrT, ← add_sum_erase T p hrT, hpr₀]
          have h0 : ∑ x ∈ T.erase r₀, p x = 0 :=
            sum_eq_zero fun x hx ↦ eq_zero_of_prob_eq_one hp.1 hpr₀ (ne_of_mem_erase hx)
          linarith
        · rw [ite_eq_right hrT]
          exact sum_eq_zero fun x hx ↦ eq_zero_of_prob_eq_one hp.1 hpr₀ (fun h ↦ hrT (h ▸ hx))
      refine ⟨Sum.elim (fun _ ↦ 0)
          (Sum.elim (fun _ ↦ if r₀ ∈ T then 1 else 0) (fun _ ↦ 0)), ?_, ?_⟩
      · rintro (_ | (_ | _))
        · dsimp only [Sum.elim_inl]; norm_num
        · dsimp only [Sum.elim_inr, Sum.elim_inl]; split_ifs <;> norm_num
        · dsimp only [Sum.elim_inr]; norm_num
      · rw [hsumT]
        simp only [Fintype.sum_sum_type, Fin.sum_univ_one, Sum.elim_inl, Sum.elim_inr,
          linfGenFamily, mul_one, Int.cast_zero, zero_mul, sum_const_zero, zero_add, add_zero]
        split_ifs <;> simp
    · -- No coordinate in `succ` equals `1`, so every `s' ∈ R_p` has `p s' = pHat s' + δ`.
      have hR_no_cap : ∀ s' ∈ R_p, p s' = pHat s' + δ := by
        intro s' hs'
        have hs'_succ : s' ∈ succ := by rw [← hunion]; simp [hs']
        have hne1 : p s' ≠ 1 := fun h1 ↦ hex1 ⟨s', hs'_succ, h1⟩
        have hmin := hR s' hs'
        cases le_or_gt 1 (pHat s' + δ) with
        | inl hge =>
          rw [min_eq_left hge] at hmin
          exact (hne1 hmin).elim
        | inr hlt =>
          rwa [min_eq_right hlt.le] at hmin
      -- Helper for any `U ⊆ succ` disjoint from `I_p` (without using the `1` generator!).
      have hdisj_case : ∀ U : Finset S, U ⊆ succ → Disjoint U I_p →
          ∃ (dS : S → ℤ) (dM : Fin (Fintype.card S) → ℤ),
            (∀ s', |dS s'| ≤ 1) ∧ (∀ m, |dM m| ≤ 1) ∧
              ∑ s' ∈ U, p s' =
                (∑ s' : S, (dS s' : ℝ) * pHat s') +
                  ∑ m : Fin (Fintype.card S), (dM m : ℝ) * (((m.1 + 1 : ℕ) : ℝ) * δ) := by
        intro U hU hUI
        have hUI_emp : U ∩ I_p = ∅ := Finset.disjoint_iff_inter_eq_empty.mp hUI
        have hpartU : U = (U ∩ R_p) ∪ (U ∩ D_p) ∪ (U ∩ Z_p) := by
          ext x
          have hx_u : x ∈ U → x ∈ R_p ∪ D_p ∪ Z_p ∪ I_p := fun hx ↦ hunion ▸ hU hx
          have hx_notI : x ∈ U → x ∉ I_p := fun hx hxI ↦
            Finset.notMem_empty x (hUI_emp ▸ mem_inter.mpr ⟨hx, hxI⟩)
          simp only [mem_union] at hx_u
          simp only [mem_union, mem_inter]
          tauto
        have hd1 : Disjoint (U ∩ R_p) (U ∩ D_p) := hRD.mono inter_subset_right inter_subset_right
        have hd2 : Disjoint ((U ∩ R_p) ∪ (U ∩ D_p)) (U ∩ Z_p) :=
          Finset.disjoint_union_left.mpr
            ⟨hRZ.mono inter_subset_right inter_subset_right,
             hDZ.mono inter_subset_right inter_subset_right⟩
        have hsumU : ∑ s' ∈ U, p s' =
            (∑ s' ∈ (U ∩ R_p) ∪ (U ∩ D_p), pHat s') +
              (((U ∩ R_p).card : ℤ) - ((U ∩ D_p).card : ℤ) : ℝ) * δ := by
          conv_lhs => rw [hpartU]
          rw [sum_union hd2, sum_union hd1, sum_union hd1]
          have hsR : ∑ s' ∈ U ∩ R_p, p s' =
              (∑ s' ∈ U ∩ R_p, pHat s') + ((U ∩ R_p).card : ℝ) * δ := by
            rw [sum_congr rfl fun s' hs' ↦ hR_no_cap s' (mem_inter.mp hs').2, sum_add_distrib,
              sum_const, nsmul_eq_mul]
          have hsD : ∑ s' ∈ U ∩ D_p, p s' =
              (∑ s' ∈ U ∩ D_p, pHat s') - ((U ∩ D_p).card : ℝ) * δ := by
            rw [sum_congr rfl fun s' hs' ↦ hD s' (mem_inter.mp hs').2, sum_sub_distrib,
              sum_const, nsmul_eq_mul]
          have hsZ : ∑ s' ∈ U ∩ Z_p, p s' = 0 :=
            sum_eq_zero fun s' hs' ↦ (hZ s' (mem_inter.mp hs').2).2
          rw [hsR, hsD, hsZ]
          push_cast
          ring
        let S_nom := (U ∩ R_p) ∪ (U ∩ D_p)
        set k : ℤ := ((U ∩ R_p).card : ℤ) - ((U ∩ D_p).card : ℤ)
        have hk_cast : (((U ∩ R_p).card : ℤ) - ((U ∩ D_p).card : ℤ) : ℝ) = (k : ℝ) := by
          dsimp only [k]; push_cast; rfl
        have hk_le : k.natAbs ≤ Fintype.card S := by
          have hr_le : (U ∩ R_p).card ≤ Fintype.card S := Finset.card_le_univ _
          have hd_le : (U ∩ D_p).card ≤ Fintype.card S := Finset.card_le_univ _
          omega
        by_cases hk0 : k = 0
        · refine ⟨fun s' ↦ if s' ∈ S_nom then 1 else 0, fun _ ↦ 0,
            fun s' ↦ by dsimp only; split_ifs <;> norm_num, fun _ ↦ by norm_num, ?_⟩
          rw [hsumU, hk_cast, hk0]
          simp only [Int.cast_zero, zero_mul, add_zero, sum_const_zero]
          exact (sum_indicator_int_mul S_nom pHat).symm
        · have hk_pos : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
          let m₀ : Fin (Fintype.card S) := ⟨k.natAbs - 1, by omega⟩
          let sgn : ℤ := if 0 < k then 1 else -1
          have hsgn_abs : |sgn| ≤ 1 := by dsimp only [sgn]; split_ifs <;> norm_num
          have hsgn_mul : (sgn : ℝ) * ((m₀.1 + 1 : ℕ) : ℝ) = (k : ℝ) := by
            have hm₀ : m₀.1 + 1 = k.natAbs := Nat.sub_add_cancel hk_pos
            rw [hm₀]
            have h_int : sgn * (k.natAbs : ℤ) = k := by
              dsimp only [sgn]
              split_ifs <;> omega
            have h_real := congr_arg (Int.cast (R := ℝ)) h_int
            simpa only [Int.cast_mul, Int.cast_natCast] using h_real
          refine ⟨fun s' ↦ if s' ∈ S_nom then 1 else 0,
            fun m ↦ if m = m₀ then sgn else 0,
            fun s' ↦ by dsimp only; split_ifs <;> norm_num,
            fun m ↦ by
              dsimp only
              split_ifs
              · exact hsgn_abs
              · norm_num, ?_⟩
          rw [hsumU, hk_cast]
          dsimp only
          rw [sum_indicator_int_mul S_nom pHat]
          have h2 : ∑ m : Fin (Fintype.card S),
              ((if m = m₀ then sgn else 0 : ℤ) : ℝ) * (((m.1 + 1 : ℕ) : ℝ) * δ) =
              (k : ℝ) * δ := by
            have hite : ∀ m : Fin (Fintype.card S),
                ((if m = m₀ then sgn else 0 : ℤ) : ℝ) * (((m.1 + 1 : ℕ) : ℝ) * δ) =
                  if m = m₀ then (sgn : ℝ) * (((m.1 + 1 : ℕ) : ℝ) * δ) else 0 := by
              intro m; split_ifs <;> simp
            simp_rw [hite]
            rw [sum_ite_eq' univ m₀, ite_eq_left (mem_univ m₀), ← mul_assoc, hsgn_mul]
          rw [h2]
      by_cases hTI : Disjoint T I_p
      · obtain ⟨dS, dM, hdS, hdM, heq⟩ := hdisj_case T hT hTI
        refine ⟨Sum.elim dS (Sum.elim (fun _ ↦ 0) dM), ?_, ?_⟩
        · rintro (s' | (_ | m))
          · exact hdS s'
          · norm_num
          · exact hdM m
        · rw [heq]
          simp [Fintype.sum_sum_type, linfGenFamily]
      · -- `I_p` has size `≤ 1` and meets `T`, so `I_p ⊆ T` and `succ \ T` is disjoint from `I_p`.
        rw [Finset.not_disjoint_iff] at hTI
        obtain ⟨q₀, hq₀T, hq₀I⟩ := hTI
        have hdisj_compl : Disjoint (succ \ T) I_p := by
          rw [Finset.disjoint_left]
          intro x hx hxI
          have hxeq : x = q₀ := Finset.card_le_one.mp hcardI x hxI q₀ hq₀I
          exact (mem_sdiff.mp hx).2 (hxeq ▸ hq₀T)
        obtain ⟨dS, dM, hdS, hdM, heq_c⟩ := hdisj_case (succ \ T) sdiff_subset hdisj_compl
        have hsum_compl : ∑ s' ∈ T, p s' = 1 - ∑ s' ∈ succ \ T, p s' := by
          have htot := mem_simplexOnSucc_sum hp
          have hpart := sum_sdiff hT (f := p)
          linarith
        refine ⟨Sum.elim (fun s' ↦ -dS s') (Sum.elim (fun _ ↦ 1) (fun m ↦ -dM m)), ?_, ?_⟩
        · rintro (s' | (_ | m))
          · simpa using hdS s'
          · norm_num
          · simpa using hdM m
        · rw [hsum_compl, heq_c]
          simp [Fintype.sum_sum_type, linfGenFamily, neg_mul, sum_neg_distrib]
          ring

/-- Difference of two prefix sums under $L_1$ policy structure belongs to
`boundedCoeffSums 2 (l1GenFamily pHat δ)`. -/
theorem abs_sub_cumulativeProb_mem_l1_boundedCoeffSums {S : Type u} [DecidableEq S] [Fintype S]
    {succ : Finset S} (e : Fin succ.card ≃ succ) {pHat p₁ p₂ : S → ℝ}
    (hp₁ : p₁ ∈ simplexOnSucc succ) (hp₂ : p₂ ∈ simplexOnSucc succ) {δ : ℝ}
    (h₁ : p₁ = pHat ∨ HasL1PolicyStructure succ pHat δ p₁)
    (h₂ : p₂ = pHat ∨ HasL1PolicyStructure succ pHat δ p₂) (i : Fin succ.card) :
    |cumulativeProb e p₁ i - cumulativeProb e p₂ i| ∈
      boundedCoeffSums 2 (l1GenFamily pHat δ) := by
  let mapE : Fin succ.card ↪ S := ⟨fun j ↦ (e j).1, fun a b h ↦ e.injective (Subtype.ext h)⟩
  let T : Finset S := (univ.filter (· ≤ i)).map mapE
  have hT : T ⊆ succ := by
    intro s' hs'
    rcases mem_map.mp hs' with ⟨j, _, rfl⟩
    exact (e j).2
  have hcum : ∀ p : S → ℝ, cumulativeProb e p i = ∑ s' ∈ T, p s' := fun p ↦
    (Finset.sum_map _ mapE p).symm
  rw [hcum p₁, hcum p₂]
  obtain ⟨d₁, hd₁, heq₁⟩ := exists_unit_coeff_l1GenFamily hT hp₁ h₁
  obtain ⟨d₂, hd₂, heq₂⟩ := exists_unit_coeff_l1GenFamily hT hp₂ h₂
  refine ⟨fun x ↦ d₁ x - d₂ x, fun x ↦ ?_, ?_⟩
  · calc
      |d₁ x - d₂ x| ≤ |d₁ x| + |d₂ x| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hd₁ x) (hd₂ x)
      _ = 2 := rfl
  · rw [heq₁, heq₂, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun x _ ↦ ?_
    push_cast
    ring

/-- Difference of two prefix sums under $L_\infty$ policy structure belongs to
`boundedCoeffSums 2 (linfGenFamily pHat δ)`. -/
theorem abs_sub_cumulativeProb_mem_linf_boundedCoeffSums {S : Type u} [DecidableEq S] [Fintype S]
    {succ : Finset S} (e : Fin succ.card ≃ succ) {pHat p₁ p₂ : S → ℝ}
    (hp₁ : p₁ ∈ simplexOnSucc succ) (hp₂ : p₂ ∈ simplexOnSucc succ) {δ : ℝ}
    (h₁ : p₁ = pHat ∨ HasLinfPolicyStructure succ pHat δ p₁)
    (h₂ : p₂ = pHat ∨ HasLinfPolicyStructure succ pHat δ p₂) (i : Fin succ.card) :
    |cumulativeProb e p₁ i - cumulativeProb e p₂ i| ∈
      boundedCoeffSums 2 (linfGenFamily pHat δ) := by
  let mapE : Fin succ.card ↪ S := ⟨fun j ↦ (e j).1, fun a b h ↦ e.injective (Subtype.ext h)⟩
  let T : Finset S := (univ.filter (· ≤ i)).map mapE
  have hT : T ⊆ succ := by
    intro s' hs'
    rcases mem_map.mp hs' with ⟨j, _, rfl⟩
    exact (e j).2
  have hcum : ∀ p : S → ℝ, cumulativeProb e p i = ∑ s' ∈ T, p s' := fun p ↦
    (Finset.sum_map _ mapE p).symm
  rw [hcum p₁, hcum p₂]
  obtain ⟨d₁, hd₁, heq₁⟩ := exists_unit_coeff_linfGenFamily hT hp₁ h₁
  obtain ⟨d₂, hd₂, heq₂⟩ := exists_unit_coeff_linfGenFamily hT hp₂ h₂
  refine ⟨fun x ↦ d₁ x - d₂ x, fun x ↦ ?_, ?_⟩
  · calc
      |d₁ x - d₂ x| ≤ |d₁ x| + |d₂ x| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (hd₁ x) (hd₂ x)
      _ = 2 := rfl
  · rw [heq₁, heq₂, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun x _ ↦ ?_
    push_cast
    ring

end Papers.arxiv_2605_07459
