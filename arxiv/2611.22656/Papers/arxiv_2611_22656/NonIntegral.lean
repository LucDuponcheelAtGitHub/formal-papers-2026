module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esther Notik, "Golomb rulers with real
   marks: the real and integer optima agree up to ten marks", arXiv:2611.22656,
   https://arxiv.org/abs/2611.22656v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2611_22656.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Non-Integral Chamber Optima and Rounding Obstructions (`sec:nonintegral`)

This module formalizes Section 6 of Esther Notik, *Golomb rulers with real marks: the real and
integer optima agree up to ten marks* (`main.tex`,
`arXiv:2611.22656v1`). It constructs the shortest $7$-mark non-integral chamber optimum sharing
an optimal face with an integer Golomb ruler, certifies unique chamber optima at $n = 7$ and
$n = 12$ (from a Singer cut), and establishes the $n = 12$ and $n = 14$ rounding obstructions.

## Main declarations

- **Seven-mark shared optimal face**: `nonIntegralSevenRulerA`, `intSevenRulerA`,
  `nonIntegralSevenRulerA_length`, `intSevenRulerA_length`,
  `same_chamber_nonIntegralSevenRulerA`.
- **Proposition 1 (`prop:seven_marks`)**: `propSevenRuler`, `propSevenRuler_length`,
  `propSevenRuler_unique_shortest_in_chamber`.
- **Proposition 2 (`prop:twelve_marks`)**: `singerCutTwelveInt`, `propTwelveRuler`,
  `propTwelveRuler_length`, `propTwelveRuler_mem_chamber_of_singerCutTwelve`,
  `propTwelveRuler_unique_shortest_in_chamber`.
- **Remark 1 (`rem:rounding`)**: `no_floor_ceil_rounding_propTwelveRuler`,
  `remFourteenRuler`, `remFourteenRuler_length`, `remFourteenRuler_shortest_in_chamber`,
  `no_pm_one_rounding_remFourteenRuler`.

## Source correspondence

- Section 6: `nonIntegralSevenRulerA`, `intSevenRulerA`,
  `same_chamber_nonIntegralSevenRulerA`.
- Proposition 1: `propSevenRuler`,
  `propSevenRuler_unique_shortest_in_chamber`.
- Proposition 2: `singerCutTwelveInt`, `propTwelveRuler`,
  `propTwelveRuler_mem_chamber_of_singerCutTwelve`, `propTwelveRuler_unique_shortest_in_chamber`.
- Remark 1: `no_floor_ceil_rounding_propTwelveRuler`,
  `remFourteenRuler`, `remFourteenRuler_shortest_in_chamber`,
  `no_pm_one_rounding_remFourteenRuler`.

## Formalization Notes

None.
-/

public section

namespace Golomb

open scoped Matrix

/-! ### Private helpers: sorted-difference validation, chamber certificates, and rounding search -/

private def insertBy {α : Type*} (le : α → α → Bool) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertBy le x ys

private def sortBy {α : Type*} (le : α → α → Bool) : List α → List α
  | [] => []
  | x :: xs => insertBy le x (sortBy le xs)

private theorem mem_insertBy {α : Type*} {le : α → α → Bool} {a x : α} :
    ∀ {xs : List α}, a ∈ insertBy le x xs ↔ a = x ∨ a ∈ xs
  | [] => by simp [insertBy]
  | y :: ys => by
    dsimp only [insertBy]
    split_ifs
    · simp
    · simp [mem_insertBy, or_left_comm]

private theorem mem_sortBy {α : Type*} {le : α → α → Bool} {a : α} :
    ∀ {xs : List α}, a ∈ sortBy le xs ↔ a ∈ xs
  | [] => by simp [sortBy]
  | x :: xs => by simp [sortBy, mem_insertBy, mem_sortBy]

private def allPairs (n : ℕ) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i ↦
    ((List.finRange n).filter fun j ↦ decide (i < j)).map fun j ↦ (i, j)

private theorem mem_allPairs {n : ℕ} {i j : Fin n} (hij : i < j) : (i, j) ∈ allPairs n := by
  simp only [allPairs, List.mem_flatMap, List.mem_map, List.mem_filter, List.mem_finRange,
    decide_eq_true_eq, true_and]
  exact ⟨i, j, hij, rfl⟩

private def checkChain {α : Type*} (step : ℕ) (f : α → ℕ) : List α → Bool
  | [] => true
  | [p] => decide (step ≤ f p)
  | p :: q :: rest =>
    decide (step ≤ f p) && decide (f p + step ≤ f q) && checkChain step f (q :: rest)

private theorem head_le_of_checkChain {α : Type*} {step : ℕ} {f : α → ℕ} :
    ∀ {L : List α}, checkChain step f L = true → ∀ p ∈ L, step ≤ f p
  | [], _, p, hp => by simp at hp
  | [a], h, p, hp => by
    simp only [List.mem_singleton] at hp; subst hp
    simpa [checkChain] using h
  | a :: b :: rest, h, p, hp => by
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hp with rfl | hp'
    · exact h.1.1
    · exact head_le_of_checkChain h.2 p hp'

private theorem head_lt_tail_of_checkChain {α : Type*} {step : ℕ} (hstep : 1 ≤ step)
    {f : α → ℕ} (x : α) :
    ∀ {xs : List α}, checkChain step f (x :: xs) = true → ∀ y ∈ xs, f x + step ≤ f y
  | [], _, y, hy => by simp at hy
  | z :: zs, h, y, hy => by
    simp only [checkChain, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact h.1.2
    · have := head_lt_tail_of_checkChain hstep z h.2 y hy'
      omega

private theorem sep_of_checkChain {α : Type*} {step : ℕ} (hstep : 1 ≤ step) {f : α → ℕ}
    {L : List α} (h : checkChain step f L = true) :
    ∀ p ∈ L, ∀ q ∈ L, p ≠ q → f p + step ≤ f q ∨ f q + step ≤ f p := by
  induction L with
  | nil => intro p hp; simp at hp
  | cons x xs ih =>
    intro p hp q hq hpq
    have htail : checkChain step f xs = true := by
      cases xs with
      | nil => rfl
      | cons y ys => simp only [checkChain, Bool.and_eq_true] at h; exact h.2
    rcases List.mem_cons.mp hp with rfl | hp'
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact absurd rfl hpq
      · exact Or.inl (head_lt_tail_of_checkChain hstep p h q hq')
    · rcases List.mem_cons.mp hq with rfl | hq'
      · exact Or.inr (head_lt_tail_of_checkChain hstep q h p hp')
      · exact ih htail p hp' q hq' hpq

private theorem lt_iff_of_checkChain {α : Type*} {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    {f₁ f₂ : α → ℕ} {L : List α}
    (h₁ : checkChain s₁ f₁ L = true) (h₂ : checkChain s₂ f₂ L = true) :
    ∀ p ∈ L, ∀ q ∈ L, f₁ p < f₁ q ↔ f₂ p < f₂ q := by
  induction L with
  | nil => intro p hp; simp at hp
  | cons x xs ih =>
    intro p hp q hq
    have h₁' : checkChain s₁ f₁ xs = true := by
      cases xs with
      | nil => rfl
      | cons y ys => simp only [checkChain, Bool.and_eq_true] at h₁; exact h₁.2
    have h₂' : checkChain s₂ f₂ xs = true := by
      cases xs with
      | nil => rfl
      | cons y ys => simp only [checkChain, Bool.and_eq_true] at h₂; exact h₂.2
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · simp
    · have hA := head_lt_tail_of_checkChain hs₁ p h₁ q hq'
      have hB := head_lt_tail_of_checkChain hs₂ p h₂ q hq'
      omega
    · have hA := head_lt_tail_of_checkChain hs₁ q h₁ p hp'
      have hB := head_lt_tail_of_checkChain hs₂ q h₂ p hp'
      omega
    · exact ih h₁' h₂' p hp' q hq'

private def diffOfNat {n : ℕ} (m : Fin n → ℕ) (p : Fin n × Fin n) : ℕ := m p.2 - m p.1

private def sortedPairsBy {n : ℕ} (m : Fin n → ℕ) : List (Fin n × Fin n) :=
  sortBy (fun p q ↦ decide (diffOfNat m p ≤ diffOfNat m q)) (allPairs n)

private theorem mem_sortedPairsBy {n : ℕ} (m : Fin n → ℕ) {i j : Fin n} (hij : i < j) :
    (i, j) ∈ sortedPairsBy m :=
  mem_sortBy.mpr (mem_allPairs hij)

private theorem halfInt_strictMono {n : ℕ} {marks : Fin n → ℝ} {m : Fin n → ℕ}
    (hm : ∀ i, marks i = (m i : ℝ) / 2)
    (hchain : checkChain 2 (diffOfNat m) (sortedPairsBy m) = true) :
    StrictMono marks := fun i j hij ↦ by
  have h2 : 2 ≤ m j - m i := head_le_of_checkChain hchain (i, j) (mem_sortedPairsBy m hij)
  have hlt : (m i : ℝ) < (m j : ℝ) := Nat.cast_lt.mpr (by omega)
  rw [hm i, hm j]; linarith

private theorem halfInt_diff_ge_one {n : ℕ} {marks : Fin n → ℝ} {m : Fin n → ℕ}
    (hm : ∀ i, marks i = (m i : ℝ) / 2)
    (hchain : checkChain 2 (diffOfNat m) (sortedPairsBy m) = true) :
    ∀ i j : Fin n, i < j → 1 ≤ marks j - marks i := fun i j hij ↦ by
  have h2 : 2 ≤ m j - m i := head_le_of_checkChain hchain (i, j) (mem_sortedPairsBy m hij)
  have hcast : (m i : ℝ) + 2 ≤ (m j : ℝ) := by exact_mod_cast (show m i + 2 ≤ m j by omega)
  rw [hm i, hm j]; linarith

private theorem halfInt_diff_sep {n : ℕ} {marks : Fin n → ℝ} {m : Fin n → ℕ}
    (hm : ∀ i, marks i = (m i : ℝ) / 2)
    (hchain : checkChain 2 (diffOfNat m) (sortedPairsBy m) = true) :
    ∀ i j k l : Fin n, i < j → k < l → (i, j) ≠ (k, l) →
      1 ≤ |(marks j - marks i) - (marks l - marks k)| := fun i j k l hij hkl hne ↦ by
  have h2ij : 2 ≤ m j - m i := head_le_of_checkChain hchain (i, j) (mem_sortedPairsBy m hij)
  have h2kl : 2 ≤ m l - m k := head_le_of_checkChain hchain (k, l) (mem_sortedPairsBy m hkl)
  have hsep := sep_of_checkChain (by decide : 1 ≤ 2) hchain (i, j)
    (mem_sortedPairsBy m hij) (k, l) (mem_sortedPairsBy m hkl) hne
  have hij_le : m i ≤ m j := by omega
  have hkl_le : m k ≤ m l := by omega
  have h2' : (2 : ℝ) ≤ |((m j : ℝ) - (m i : ℝ)) - ((m l : ℝ) - (m k : ℝ))| := by
    rcases hsep with h | h
    · have hc : ((m j - m i : ℕ) : ℝ) + 2 ≤ ((m l - m k : ℕ) : ℝ) := by
        exact_mod_cast (h : m j - m i + 2 ≤ m l - m k)
      rw [Nat.cast_sub hij_le, Nat.cast_sub hkl_le] at hc
      rw [abs_of_nonpos (by linarith)]; linarith
    · have hc : ((m l - m k : ℕ) : ℝ) + 2 ≤ ((m j - m i : ℕ) : ℝ) := by
        exact_mod_cast (h : m l - m k + 2 ≤ m j - m i)
      rw [Nat.cast_sub hij_le, Nat.cast_sub hkl_le] at hc
      rw [abs_of_nonneg (by linarith)]; linarith
  have heq : ((m j : ℝ) / 2 - (m i : ℝ) / 2) - ((m l : ℝ) / 2 - (m k : ℝ) / 2) =
      (((m j : ℝ) - (m i : ℝ)) - ((m l : ℝ) - (m k : ℝ))) / 2 := by ring
  rw [hm i, hm j, hm k, hm l, heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

private theorem int_strictMono {n : ℕ} {m : Fin n → ℕ}
    (hchain : checkChain 1 (diffOfNat m) (sortedPairsBy m) = true) :
    StrictMono m := fun i j hij ↦ by
  have h1 : 1 ≤ m j - m i := head_le_of_checkChain hchain (i, j) (mem_sortedPairsBy m hij)
  omega

private theorem int_diff_inj {n : ℕ} {m : Fin n → ℕ}
    (hchain : checkChain 1 (diffOfNat m) (sortedPairsBy m) = true) :
    ∀ i j k l : Fin n, i < j → k < l → (i, j) ≠ (k, l) → m j - m i ≠ m l - m k :=
  fun i j k l hij hkl hne ↦ by
    have hsep := sep_of_checkChain (by decide : 1 ≤ 1) hchain (i, j)
      (mem_sortedPairsBy m hij) (k, l) (mem_sortedPairsBy m hkl) hne
    dsimp only [diffOfNat] at hsep
    omega

private theorem mem_chamber_of_same_diff_order {n : ℕ}
    (r₁ r₂ : RealSeparatedRuler n) {σ : (Fin (n - 1) → ℤ) → ℤ}
    (hσ : IsValidChamberSign n σ) (hr₁ : r₁.gaps ∈ chamber n σ)
    (hord : ∀ i j k l : Fin n, i < j → k < l → (i, j) ≠ (k, l) →
      (r₁.marks j - r₁.marks i < r₁.marks l - r₁.marks k ↔
        r₂.marks j - r₂.marks i < r₂.marks l - r₂.marks k)) :
    r₂.gaps ∈ chamber n σ := by
  intro e he
  rcases Finset.mem_union.mp he with h1 | h2
  · change e ∈ ((Finset.Icc 0 (n - 1) ×ˢ Finset.Icc 0 (n - 1)).filter fun p ↦ p.1 < p.2).image
      (fun p ↦ intervalIndicator (n - 1) p.1 p.2) at h1
    rw [Finset.mem_image] at h1
    rcases h1 with ⟨⟨i, j⟩, hij_mem, rfl⟩
    have hij_f := Finset.mem_filter.mp hij_mem
    have hij : i < j := hij_f.2
    have hj_le : j ≤ n - 1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hij_f.1).2).2
    have hi_lt : i < n := by omega
    have hj_lt : j < n := by omega
    have hsig : σ (intervalIndicator (n - 1) i j) = 1 :=
      hσ.2.2 ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ hij
    rw [hsig, Int.cast_one, one_mul,
      r₂.sum_indicator_gaps_eq_diff (show (⟨i, hi_lt⟩ : Fin n) ≤ ⟨j, hj_lt⟩ from hij.le)]
    exact r₂.diff_ge_one ⟨i, hi_lt⟩ ⟨j, hj_lt⟩ hij
  · rw [Finset.mem_image] at h2
    rcases h2 with ⟨⟨e₁, e₂⟩, hp, rfl⟩
    have hp_f := Finset.mem_filter.mp hp
    rcases Finset.mem_product.mp hp_f.1 with ⟨hp1, hp2⟩
    change e₁ ∈ ((Finset.Icc 0 (n - 1) ×ˢ Finset.Icc 0 (n - 1)).filter fun p ↦ p.1 < p.2).image
      (fun p ↦ intervalIndicator (n - 1) p.1 p.2) at hp1
    change e₂ ∈ ((Finset.Icc 0 (n - 1) ×ˢ Finset.Icc 0 (n - 1)).filter fun p ↦ p.1 < p.2).image
      (fun p ↦ intervalIndicator (n - 1) p.1 p.2) at hp2
    rw [Finset.mem_image] at hp1 hp2
    rcases hp1 with ⟨⟨i, j⟩, hij_mem, rfl⟩
    rcases hp2 with ⟨⟨k, l⟩, hkl_mem, rfl⟩
    have hij_f := Finset.mem_filter.mp hij_mem
    have hkl_f := Finset.mem_filter.mp hkl_mem
    have hij : i < j := hij_f.2
    have hkl : k < l := hkl_f.2
    have hj_le : j ≤ n - 1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hij_f.1).2).2
    have hl_le : l ≤ n - 1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hkl_f.1).2).2
    have hi_lt : i < n := by omega
    have hj_lt : j < n := by omega
    have hk_lt : k < n := by omega
    have hl_lt : l < n := by omega
    let i' : Fin n := ⟨i, hi_lt⟩
    let j' : Fin n := ⟨j, hj_lt⟩
    let k' : Fin n := ⟨k, hk_lt⟩
    let l' : Fin n := ⟨l, hl_lt⟩
    have hne : (i', j') ≠ (k', l') := by
      intro h; apply hp_f.2
      have hmk := Prod.mk.inj h
      rw [show i = k by simpa using congrArg Fin.val hmk.1,
        show j = l by simpa using congrArg Fin.val hmk.2]
    let v : Fin (n - 1) → ℤ :=
      intervalIndicator (n - 1) i j - intervalIndicator (n - 1) k l
    have hv1 : ∑ t : Fin (n - 1), (v t : ℝ) * r₁.gaps t =
        (r₁.marks j' - r₁.marks i') - (r₁.marks l' - r₁.marks k') := by
      simp_rw [v, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
      rw [r₁.sum_indicator_gaps_eq_diff (show i' ≤ j' from hij.le),
        r₁.sum_indicator_gaps_eq_diff (show k' ≤ l' from hkl.le)]
    have hv2 : ∑ t : Fin (n - 1), (v t : ℝ) * r₂.gaps t =
        (r₂.marks j' - r₂.marks i') - (r₂.marks l' - r₂.marks k') := by
      simp_rw [v, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
      rw [r₂.sum_indicator_gaps_eq_diff (show i' ≤ j' from hij.le),
        r₂.sum_indicator_gaps_eq_diff (show k' ≤ l' from hkl.le)]
    have hch1 := hr₁ (normalizeRel v) he
    have hfeas2 := r₂.isFeasibleGap_gaps.2 (normalizeRel v) he
    have hsgn1 := hσ.2.1 (normalizeRel v) he
    have hlt_iff := hord i' j' k' l' hij hkl hne
    rcases normalizeRel_eq_self_or_neg v with hnorm | hnorm
    · rw [hnorm] at hch1 hfeas2 hsgn1 ⊢
      rw [hv1] at hch1; rw [hv2] at hfeas2 ⊢
      rcases hsgn1 with hs | hs <;> rw [hs] at hch1 ⊢
      · norm_num at hch1
        have hpos : 0 < (r₂.marks j' - r₂.marks i') - (r₂.marks l' - r₂.marks k') := by
          have : ¬ ((r₁.marks j' - r₁.marks i') < (r₁.marks l' - r₁.marks k')) := by linarith
          rw [hlt_iff] at this
          have hne0 : (r₂.marks j' - r₂.marks i') - (r₂.marks l' - r₂.marks k') ≠ 0 := by
            intro hz; rw [hz, abs_zero] at hfeas2; linarith
          rcases lt_or_gt_of_ne hne0 with hl | hg
          · exact absurd (by linarith) this
          · linarith
        rw [abs_of_nonneg hpos.le] at hfeas2; simpa using hfeas2
      · norm_num at hch1
        have hneg : (r₂.marks j' - r₂.marks i') - (r₂.marks l' - r₂.marks k') < 0 := by
          have h1 : r₁.marks j' - r₁.marks i' < r₁.marks l' - r₁.marks k' := by linarith
          rw [hlt_iff] at h1; linarith
        rw [abs_of_neg hneg] at hfeas2; simpa using hfeas2
    · rw [hnorm] at hch1 hfeas2 hsgn1 ⊢
      simp_rw [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib] at hch1 hfeas2 ⊢
      rw [hv1] at hch1; rw [hv2] at hfeas2 ⊢
      rcases hsgn1 with hs | hs <;> rw [hs] at hch1 ⊢
      · norm_num at hch1
        have hneg : (r₂.marks j' - r₂.marks i') - (r₂.marks l' - r₂.marks k') < 0 := by
          have h1 : r₁.marks j' - r₁.marks i' < r₁.marks l' - r₁.marks k' := by linarith
          rw [hlt_iff] at h1; linarith
        rw [abs_neg, abs_of_neg hneg] at hfeas2; simpa using hfeas2
      · norm_num at hch1
        have hpos : 0 < (r₂.marks j' - r₂.marks i') - (r₂.marks l' - r₂.marks k') := by
          have : ¬ ((r₁.marks j' - r₁.marks i') < (r₁.marks l' - r₁.marks k')) := by linarith
          rw [hlt_iff] at this
          have hne0 : (r₂.marks j' - r₂.marks i') - (r₂.marks l' - r₂.marks k') ≠ 0 := by
            intro hz; rw [hz, neg_zero, abs_zero] at hfeas2; linarith
          rcases lt_or_gt_of_ne hne0 with hl | hg
          · exact absurd (by linarith) this
          · linarith
        rw [abs_neg, abs_of_nonneg hpos.le] at hfeas2; simpa using hfeas2

private theorem same_diff_order_of_chains {n : ℕ} {s₁ s₂ : ℕ} (hs₁ : 1 ≤ s₁) (hs₂ : 1 ≤ s₂)
    {m₁ m₂ : Fin n → ℕ}
    (h1 : checkChain s₁ (diffOfNat m₁) (sortedPairsBy m₁) = true)
    (h2 : checkChain s₂ (diffOfNat m₂) (sortedPairsBy m₁) = true) :
    ∀ i j k l : Fin n, i < j → k < l → (i, j) ≠ (k, l) →
      ((m₁ j : ℝ) - (m₁ i : ℝ) < (m₁ l : ℝ) - (m₁ k : ℝ) ↔
        (m₂ j : ℝ) - (m₂ i : ℝ) < (m₂ l : ℝ) - (m₂ k : ℝ)) := by
  intro i j k l hij hkl _
  have hmem1 := mem_sortedPairsBy m₁ hij
  have hmem2 := mem_sortedPairsBy m₁ hkl
  have hiff := lt_iff_of_checkChain hs₁ hs₂ h1 h2 (i, j) hmem1 (k, l) hmem2
  have h1ij : s₁ ≤ m₁ j - m₁ i := head_le_of_checkChain h1 (i, j) hmem1
  have h1kl : s₁ ≤ m₁ l - m₁ k := head_le_of_checkChain h1 (k, l) hmem2
  have h2ij : s₂ ≤ m₂ j - m₂ i := head_le_of_checkChain h2 (i, j) hmem1
  have h2kl : s₂ ≤ m₂ l - m₂ k := head_le_of_checkChain h2 (k, l) hmem2
  have hm1ij : m₁ i ≤ m₁ j := by omega
  have hm1kl : m₁ k ≤ m₁ l := by omega
  have hm2ij : m₂ i ≤ m₂ j := by omega
  have hm2kl : m₂ k ≤ m₂ l := by omega
  have hnat1 : m₁ j - m₁ i < m₁ l - m₁ k ↔ (m₁ j : ℝ) - (m₁ i : ℝ) < (m₁ l : ℝ) - (m₁ k : ℝ) := by
    rw [← Nat.cast_sub hm1ij, ← Nat.cast_sub hm1kl, Nat.cast_lt]
  have hnat2 : m₂ j - m₂ i < m₂ l - m₂ k ↔ (m₂ j : ℝ) - (m₂ i : ℝ) < (m₂ l : ℝ) - (m₂ k : ℝ) := by
    rw [← Nat.cast_sub hm2ij, ← Nat.cast_sub hm2kl, Nat.cast_lt]
  dsimp only [diffOfNat] at hiff
  exact hnat1.symm.trans (hiff.trans hnat2)

private structure ChamberRow (n : ℕ) where
  lo : Option (Fin n × Fin n)
  hi : Fin n × Fin n
  mult : ℕ

private def ChamberRow.vec {n : ℕ} (row : ChamberRow n) : Fin (n - 1) → ℤ :=
  match row.lo with
  | none => intervalIndicator (n - 1) row.hi.1.1 row.hi.2.1
  | some (i, j) =>
    intervalIndicator (n - 1) row.hi.1.1 row.hi.2.1 - intervalIndicator (n - 1) i.1 j.1

private def ChamberRow.validForNat {n : ℕ} (m : Fin n → ℕ) (row : ChamberRow n) : Bool :=
  decide (row.hi.1 < row.hi.2) &&
  match row.lo with
  | none => true
  | some (i, j) =>
    decide (i < j) && decide ((row.hi.1, row.hi.2) ≠ (i, j)) &&
      decide (m j + m row.hi.1 < m i + m row.hi.2)

private theorem one_le_sum_row_of_mem_chamber {n : ℕ}
    {r : RealSeparatedRuler n} {m : Fin n → ℕ} {c : ℝ} (hc : 0 < c)
    (hm : ∀ i : Fin n, r.marks i = (m i : ℝ) / c)
    {σ : (Fin (n - 1) → ℤ) → ℤ} (hσ : IsValidChamberSign n σ)
    (hr : r.gaps ∈ chamber n σ) (row : ChamberRow n)
    (hrow : row.validForNat m = true)
    {g : Fin (n - 1) → ℝ} (hg : g ∈ chamber n σ) :
    1 ≤ ∑ t : Fin (n - 1), (row.vec t : ℝ) * g t := by
  cases hlo : row.lo with
  | none =>
    simp only [ChamberRow.validForNat, hlo, Bool.and_true, decide_eq_true_eq] at hrow
    have hsig := hσ.2.2 row.hi.1 row.hi.2 hrow
    have hch := hg _ (intervalIndicator_mem_relationSet row.hi.1 row.hi.2 hrow)
    rw [hsig, Int.cast_one, one_mul] at hch
    simpa [ChamberRow.vec, hlo] using hch
  | some p =>
    rcases p with ⟨i, j⟩
    simp only [ChamberRow.validForNat, hlo, Bool.and_eq_true, decide_eq_true_eq] at hrow
    rcases hrow with ⟨hhi, ⟨⟨hij, hne⟩, hlt⟩⟩
    let v : Fin (n - 1) → ℤ :=
      intervalIndicator (n - 1) row.hi.1.1 row.hi.2.1 - intervalIndicator (n - 1) i.1 j.1
    let e := normalizeRel v
    have he_mem : e ∈ relationSet n := diff_mem_relationSet row.hi.1 row.hi.2 i j hhi hij hne
    have hv_r : ∑ t : Fin (n - 1), (v t : ℝ) * r.gaps t =
        (r.marks row.hi.2 - r.marks row.hi.1) - (r.marks j - r.marks i) := by
      simp_rw [v, Pi.sub_apply, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
      rw [r.sum_indicator_gaps_eq_diff hhi.le, r.sum_indicator_gaps_eq_diff hij.le]
    have hpos_r : 0 < ∑ t : Fin (n - 1), (v t : ℝ) * r.gaps t := by
      rw [hv_r, hm row.hi.2, hm row.hi.1, hm j, hm i]
      have hcast : (m j : ℝ) + (m row.hi.1 : ℝ) < (m i : ℝ) + (m row.hi.2 : ℝ) := by
        exact_mod_cast hlt
      have heq : ((m row.hi.2 : ℝ) / c - (m row.hi.1 : ℝ) / c) -
          ((m j : ℝ) / c - (m i : ℝ) / c) =
          (((m i : ℝ) + (m row.hi.2 : ℝ)) - ((m j : ℝ) + (m row.hi.1 : ℝ))) / c := by
        field_simp [hc.ne']
        ring
      rw [heq]
      exact div_pos (by linarith) hc
    have hr_ch := hr e he_mem
    have hg_ch := hg e he_mem
    have hsgn := hσ.2.1 e he_mem
    have hvec_eq : row.vec = v := by simp [ChamberRow.vec, hlo, v]
    rw [hvec_eq]
    rcases normalizeRel_eq_self_or_neg v with hnorm | hnorm
    · have hg_ch' : 1 ≤ (σ (normalizeRel v) : ℝ) * ∑ t, (normalizeRel v t : ℝ) * g t := hg_ch
      have hr_ch' : 1 ≤ (σ (normalizeRel v) : ℝ) * ∑ t, (normalizeRel v t : ℝ) * r.gaps t := hr_ch
      rw [hnorm] at hr_ch' hg_ch'
      rcases hsgn with h1 | h1
      · change σ (normalizeRel v) = 1 at h1; rw [hnorm] at h1
        rw [h1, Int.cast_one, one_mul] at hg_ch'; exact hg_ch'
      · change σ (normalizeRel v) = -1 at h1; rw [hnorm] at h1
        rw [h1, Int.cast_neg, Int.cast_one, neg_one_mul] at hr_ch'; linarith
    · have hg_ch' : 1 ≤ (σ (normalizeRel v) : ℝ) * ∑ t, (normalizeRel v t : ℝ) * g t := hg_ch
      have hr_ch' : 1 ≤ (σ (normalizeRel v) : ℝ) * ∑ t, (normalizeRel v t : ℝ) * r.gaps t := hr_ch
      rw [hnorm] at hr_ch' hg_ch'
      simp_rw [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib] at hr_ch' hg_ch'
      rcases hsgn with h1 | h1
      · change σ (normalizeRel v) = 1 at h1; rw [hnorm] at h1
        rw [h1, Int.cast_one, one_mul] at hr_ch'; linarith
      · change σ (normalizeRel v) = -1 at h1; rw [hnorm] at h1
        rw [h1, Int.cast_neg, Int.cast_one, neg_one_mul, neg_neg] at hg_ch'; exact hg_ch'

private def checkCert {n : ℕ} (m : Fin n → ℕ) (scale target : ℕ)
    (rows : List (ChamberRow n)) : Bool :=
  rows.all (ChamberRow.validForNat m) &&
  decide ((rows.map (·.mult)).sum = target * scale) &&
  (List.finRange (n - 1)).all fun t ↦
    decide ((rows.map fun row ↦ (row.mult : ℤ) * row.vec t).sum = (scale : ℤ))

private theorem sum_map_nonneg {α : Type*} (xs : List α) (f : α → ℝ)
    (hnn : ∀ x ∈ xs, 0 ≤ f x) : 0 ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_nonneg (hnn x (List.mem_cons_self ..))
      (ih fun w hw ↦ hnn w (List.mem_cons_of_mem _ hw))

private theorem sum_map_eq_zero_of_nonneg {α : Type*} (xs : List α) (f : α → ℝ)
    (hnn : ∀ x ∈ xs, 0 ≤ f x) (hsum : (xs.map f).sum = 0) :
    ∀ x ∈ xs, f x = 0 := by
  induction xs with
  | nil => intro x hx; simp at hx
  | cons y ys ih =>
    simp only [List.map_cons, List.sum_cons] at hsum
    have hy : 0 ≤ f y := hnn y (List.mem_cons_self ..)
    have hys : 0 ≤ (ys.map f).sum :=
      sum_map_nonneg ys f (fun w hw ↦ hnn w (List.mem_cons_of_mem _ hw))
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx'
    · linarith
    · exact ih (fun w hw ↦ hnn w (List.mem_cons_of_mem _ hw)) (by linarith) x hx'

private theorem sum_map_natCast {α : Type*} (xs : List α) (f : α → ℕ) :
    (xs.map fun x ↦ (f x : ℝ)).sum = ((xs.map f).sum : ℝ) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem sum_map_intCast {α : Type*} (xs : List α) (f : α → ℤ) :
    (xs.map fun x ↦ (f x : ℝ)).sum = ((xs.map f).sum : ℝ) := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]

private theorem sum_map_mul_dot {n : ℕ} (rows : List (ChamberRow n)) (g : Fin (n - 1) → ℝ) :
    (rows.map fun row ↦ (row.mult : ℝ) * ∑ t : Fin (n - 1), (row.vec t : ℝ) * g t).sum =
      ∑ t : Fin (n - 1), ((rows.map fun row ↦ (row.mult : ℝ) * (row.vec t : ℝ)).sum) * g t := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, add_mul, Finset.sum_add_distrib]
    congr 1
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ by ring

private theorem sum_map_cast_eq_scale {n : ℕ} (rows : List (ChamberRow n)) (scale : ℕ)
    (hvt : ∀ t : Fin (n - 1), (rows.map fun row ↦ (row.mult : ℤ) * row.vec t).sum = (scale : ℤ))
    (t : Fin (n - 1)) :
    (rows.map fun row ↦ (row.mult : ℝ) * (row.vec t : ℝ)).sum = (scale : ℝ) := by
  have h1 : (rows.map fun row ↦ (((row.mult : ℤ) * row.vec t : ℤ) : ℝ)).sum =
      ((scale : ℤ) : ℝ) := by
    rw [sum_map_intCast]
    exact_mod_cast hvt t
  simpa using h1

private theorem chamber_lower_bound_of_cert {n : ℕ} (_ : 0 < n)
    {r : RealSeparatedRuler n} {m : Fin n → ℕ} {c : ℝ} (hc : 0 < c)
    (hm : ∀ i : Fin n, r.marks i = (m i : ℝ) / c)
    {σ : (Fin (n - 1) → ℤ) → ℤ} (hσ : IsValidChamberSign n σ)
    (hr : r.gaps ∈ chamber n σ) {scale target : ℕ} (hscale : 0 < scale)
    (rows : List (ChamberRow n)) (hcert : checkCert m scale target rows = true)
    {g : Fin (n - 1) → ℝ} (hg : g ∈ chamber n σ) :
    (target : ℝ) ≤ ∑ t : Fin (n - 1), g t := by
  simp only [checkCert, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨hvalid, hsum_mult⟩, hsum_vec⟩
  have hrow_ge : ∀ row ∈ rows, 1 ≤ ∑ t : Fin (n - 1), (row.vec t : ℝ) * g t :=
    fun row hmem ↦ one_le_sum_row_of_mem_chamber hc hm hσ hr row (hvalid row hmem) hg
  have h1 : (target : ℝ) * (scale : ℝ) ≤
      (rows.map fun row ↦ (row.mult : ℝ) * ∑ t : Fin (n - 1), (row.vec t : ℝ) * g t).sum := by
    have hsum_cast : (target : ℝ) * (scale : ℝ) = (rows.map fun row ↦ (row.mult : ℝ)).sum := by
      rw [sum_map_natCast, ← Nat.cast_mul, ← hsum_mult]
    rw [hsum_cast]
    clear hsum_cast hsum_mult hvalid hsum_vec
    induction rows with
    | nil => simp
    | cons row rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have hle := hrow_ge row (List.mem_cons_self ..)
      have hm_nn : (0 : ℝ) ≤ (row.mult : ℝ) := Nat.cast_nonneg _
      have ih' := ih (fun r' hr' ↦ hrow_ge r' (List.mem_cons_of_mem _ hr'))
      linarith [mul_le_mul_of_nonneg_left hle hm_nn]
  have h2 : (rows.map fun row ↦ (row.mult : ℝ) * ∑ t : Fin (n - 1), (row.vec t : ℝ) * g t).sum =
      (scale : ℝ) * ∑ t : Fin (n - 1), g t := by
    rw [sum_map_mul_dot, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [sum_map_cast_eq_scale rows scale (fun s ↦ hsum_vec s (List.mem_finRange s)) t]
  have hscale_pos : (0 : ℝ) < (scale : ℝ) := Nat.cast_pos.mpr hscale
  nlinarith

private theorem tight_of_cert_eq {n : ℕ} (_ : 0 < n)
    {r : RealSeparatedRuler n} {m : Fin n → ℕ} {c : ℝ} (hc : 0 < c)
    (hm : ∀ i : Fin n, r.marks i = (m i : ℝ) / c)
    {σ : (Fin (n - 1) → ℤ) → ℤ} (hσ : IsValidChamberSign n σ)
    (hr : r.gaps ∈ chamber n σ) {scale target : ℕ}
    (rows : List (ChamberRow n)) (hcert : checkCert m scale target rows = true)
    {g : Fin (n - 1) → ℝ} (hg : g ∈ chamber n σ) (hsum : ∑ t : Fin (n - 1), g t = target) :
    ∀ row ∈ rows, 0 < row.mult → ∑ t : Fin (n - 1), (row.vec t : ℝ) * g t = 1 := by
  simp only [checkCert, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨hvalid, hsum_mult⟩, hsum_vec⟩
  have hrow_ge : ∀ row ∈ rows, 1 ≤ ∑ t : Fin (n - 1), (row.vec t : ℝ) * g t :=
    fun row hmem ↦ one_le_sum_row_of_mem_chamber hc hm hσ hr row (hvalid row hmem) hg
  have hdiff_zero :
      (rows.map fun row ↦
        (row.mult : ℝ) * (∑ t : Fin (n - 1), (row.vec t : ℝ) * g t - 1)).sum = 0 := by
    have hsplit :
        (rows.map fun row ↦
          (row.mult : ℝ) * (∑ t : Fin (n - 1), (row.vec t : ℝ) * g t - 1)).sum =
        (rows.map fun row ↦ (row.mult : ℝ) * ∑ t : Fin (n - 1), (row.vec t : ℝ) * g t).sum -
          (rows.map fun row ↦ (row.mult : ℝ)).sum := by
      clear hvalid hsum_mult hsum_vec hrow_ge
      induction rows with
      | nil => simp
      | cons row rest ih => simp [ih]; ring
    have hA : (rows.map fun row ↦ (row.mult : ℝ) * ∑ t : Fin (n - 1), (row.vec t : ℝ) * g t).sum =
        (scale : ℝ) * (target : ℝ) := by
      rw [sum_map_mul_dot]
      have hsum_eq :
          ∑ t : Fin (n - 1), ((rows.map fun row ↦ (row.mult : ℝ) * (row.vec t : ℝ)).sum) * g t =
          ∑ t : Fin (n - 1), (scale : ℝ) * g t := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [sum_map_cast_eq_scale rows scale (fun s ↦ hsum_vec s (List.mem_finRange s)) t]
      rw [hsum_eq, ← Finset.mul_sum, hsum]
    have hB : (rows.map fun row ↦ (row.mult : ℝ)).sum = (scale : ℝ) * (target : ℝ) := by
      rw [sum_map_natCast, hsum_mult, Nat.cast_mul, mul_comm]
    rw [hsplit, hA, hB, sub_self]
  intro row hmem hpos
  have hzero := sum_map_eq_zero_of_nonneg rows
    (fun r' ↦ (r'.mult : ℝ) * (∑ t : Fin (n - 1), (r'.vec t : ℝ) * g t - 1))
    (fun r' hr' ↦ mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr (hrow_ge r' hr')))
    hdiff_zero row hmem
  rcases mul_eq_zero.mp hzero with hm0 | hsub0
  · have : (0 : ℝ) < (row.mult : ℝ) := Nat.cast_pos.mpr hpos
    linarith
  · linarith

private theorem unique_of_left_inv_two {k : ℕ}
    (A M : Matrix (Fin k) (Fin k) ℤ) (hAM : A * M = (2 : ℤ) • (1 : Matrix (Fin k) (Fin k) ℤ))
    (g g₀ : Fin k → ℝ)
    (hg : ∀ i : Fin k, ∑ t : Fin k, (M i t : ℝ) * g t = 1)
    (hg₀ : ∀ i : Fin k, ∑ t : Fin k, (M i t : ℝ) * g₀ t = 1) :
    g = g₀ := by
  let Aℝ : Matrix (Fin k) (Fin k) ℝ := A.map Int.cast
  let Mℝ : Matrix (Fin k) (Fin k) ℝ := M.map Int.cast
  have hAMℝ : Aℝ * Mℝ = (2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ) := by
    ext i j
    have hij := congrArg (Int.cast : ℤ → ℝ) (congrFun (congrFun hAM i) j)
    simpa [Aℝ, Mℝ, Matrix.mul_apply, Matrix.one_apply] using hij
  have hMg : Mℝ *ᵥ g = Mℝ *ᵥ g₀ := by
    ext i
    simp only [Mℝ, Matrix.mulVec, dotProduct, Matrix.map_apply]
    rw [hg i, hg₀ i]
  have h2g : (2 : ℝ) • g = (2 : ℝ) • g₀ := by
    calc (2 : ℝ) • g
        = ((2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ g := by
            rw [Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = (Aℝ * Mℝ) *ᵥ g := by rw [hAMℝ]
      _ = Aℝ *ᵥ (Mℝ *ᵥ g) := by rw [Matrix.mulVec_mulVec]
      _ = Aℝ *ᵥ (Mℝ *ᵥ g₀) := by rw [hMg]
      _ = (Aℝ * Mℝ) *ᵥ g₀ := by rw [← Matrix.mulVec_mulVec]
      _ = ((2 : ℝ) • (1 : Matrix (Fin k) (Fin k) ℝ)) *ᵥ g₀ := by rw [hAMℝ]
      _ = (2 : ℝ) • g₀ := by rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  ext t
  have := congrFun h2g t
  simp only [Pi.smul_apply, smul_eq_mul] at this
  linarith

private theorem floor_half_nat (m : ℕ) : ⌊(m : ℝ) / 2⌋ = ((m / 2 : ℕ) : ℤ) := by
  rw [Int.floor_eq_iff, Int.cast_natCast]
  have h1 : 2 * (m / 2) ≤ m := Nat.mul_div_le m 2
  have h2 : m < 2 * (m / 2) + 2 := by omega
  have hc1 : (2 : ℝ) * ((m / 2 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast h1
  have hc2 : (m : ℝ) < (2 : ℝ) * ((m / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast h2
  constructor <;> linarith

private theorem ceil_half_nat (m : ℕ) : ⌈(m : ℝ) / 2⌉ = (((m + 1) / 2 : ℕ) : ℤ) := by
  rw [Int.ceil_eq_iff, Int.cast_natCast]
  have h1 : m ≤ 2 * ((m + 1) / 2) := by omega
  have h2 : 2 * ((m + 1) / 2) < m + 2 := by omega
  have hc1 : (m : ℝ) ≤ (2 : ℝ) * (((m + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast h1
  have hc2 : (2 : ℝ) * (((m + 1) / 2 : ℕ) : ℝ) < (m : ℝ) + 2 := by exact_mod_cast h2
  constructor <;> linarith

private def hasUsedDiff (cur used : ℕ) : List ℕ → Bool
  | [] => false
  | m :: ms => used.testBit (cur - m) || hasUsedDiff cur used ms

private theorem hasUsedDiff_eq_false {cur used : ℕ} :
    ∀ {marks : List ℕ}, hasUsedDiff cur used marks = false →
      ∀ m ∈ marks, used.testBit (cur - m) = false
  | [], _, m, hm => by simp at hm
  | a :: as, h, m, hm => by
    simp only [hasUsedDiff, Bool.or_eq_false_iff] at h
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact h.1
    · exact hasUsedDiff_eq_false h.2 m hm'

private def addDiffsMask (cur : ℕ) : List ℕ → ℕ → ℕ
  | [], mask => mask
  | m :: ms, mask => addDiffsMask cur ms (mask ||| (1 <<< (cur - m)))

private theorem testBit_addDiffsMask {cur d : ℕ} (marks : List ℕ) (mask : ℕ)
    (h : (addDiffsMask cur marks mask).testBit d = true) :
    mask.testBit d = true ∨ ∃ m ∈ marks, d = cur - m := by
  induction marks generalizing mask with
  | nil => exact Or.inl h
  | cons a as ih =>
    rcases ih (mask ||| (1 <<< (cur - a))) h with h1 | ⟨m, hm, hd⟩
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with hm1 | hm2
      · exact Or.inl hm1
      · rw [Nat.one_shiftLeft, Nat.testBit_two_pow, decide_eq_true_eq] at hm2
        exact Or.inr ⟨a, List.mem_cons_self .., hm2.symm⟩
    · exact Or.inr ⟨m, List.mem_cons_of_mem _ hm, hd⟩

private def noValidLoop (cur rem : ℕ) (marks : List ℕ) (used : ℕ)
    (cont : List ℕ → ℕ → Bool) : Bool :=
  match rem with
  | 0 => true
  | rem + 1 =>
    let okHere :=
      if hasUsedDiff cur used marks then true
      else cont (cur :: marks) (addDiffsMask cur marks used)
    okHere && noValidLoop (cur + 1) rem marks used cont

private theorem noValidLoop_sound {cur rem x : ℕ} {marks : List ℕ} {used : ℕ}
    {cont : List ℕ → ℕ → Bool}
    (hloop : noValidLoop cur rem marks used cont = true)
    (hlo : cur ≤ x) (hhi : x < cur + rem)
    (hfresh : hasUsedDiff x used marks = false) :
    cont (x :: marks) (addDiffsMask x marks used) = true := by
  induction rem generalizing cur with
  | zero => omega
  | succ rem ih =>
    simp only [noValidLoop, Bool.and_eq_true] at hloop
    rcases eq_or_lt_of_le hlo with rfl | hlt
    · simpa [hfresh] using hloop.1
    · exact ih hloop.2 hlt (by omega)

private def noValidExtension : List (ℕ × ℕ) → List ℕ → ℕ → Bool
  | [], _, _ => false
  | (lo, hi) :: rest, marks, used =>
    let start := match marks.head? with | some m => max lo (m + 1) | none => lo
    if hi < start then true
    else noValidLoop start (hi + 1 - start) marks used (noValidExtension rest)

private theorem noValidExtension_sound {n : ℕ} (r : IntGolombRuler n)
    (bounds : ℕ → ℕ × ℕ)
    (hb : ∀ i : Fin n, (bounds i.1).1 ≤ r.marks i ∧ r.marks i ≤ (bounds i.1).2) :
    ∀ (k : ℕ) (_ : 1 ≤ k) (_ : k ≤ n)
      (marks : List ℕ) (used : ℕ),
        (∀ m ∈ marks, ∃ j : Fin n, j.1 < k ∧ m = r.marks j) →
        marks.head? = some (r.marks ⟨k - 1, by omega⟩) →
        (∀ d : ℕ, used.testBit d = true →
          ∃ i j : Fin n, i < j ∧ j.1 < k ∧ d = r.marks j - r.marks i) →
        noValidExtension ((List.range' k (n - k)).map bounds) marks used = true → False
  | k, hk1, hkn, marks, used, hmarks, hhead, hused, hno => by
    by_cases hkn_eq : k = n
    · subst hkn_eq
      simp [noValidExtension] at hno
    · have hklt : k < n := lt_of_le_of_ne hkn hkn_eq
      have hrange : List.range' k (n - k) = k :: List.range' (k + 1) (n - (k + 1)) := by
        have hsub : n - k = (n - (k + 1)) + 1 := by omega
        rw [hsub, List.range'_succ]
      rw [hrange, List.map_cons] at hno
      simp only [noValidExtension, hhead] at hno
      let x := r.marks ⟨k, hklt⟩
      have hx_bounds : (bounds k).1 ≤ x ∧ x ≤ (bounds k).2 := hb ⟨k, hklt⟩
      have hx_gt : r.marks ⟨k - 1, by omega⟩ + 1 ≤ x :=
        r.strictMono (Fin.mk_lt_mk.mpr (by omega))
      have hstart_le : max (bounds k).1 (r.marks ⟨k - 1, by omega⟩ + 1) ≤ x :=
        max_le hx_bounds.1 hx_gt
      have hle_hi : max (bounds k).1 (r.marks ⟨k - 1, by omega⟩ + 1) ≤ (bounds k).2 :=
        le_trans hstart_le hx_bounds.2
      simp only [not_lt.mpr hle_hi] at hno
      have hfresh : hasUsedDiff x used marks = false := by
        rw [Bool.eq_false_iff]; intro htrue
        by_contra _
        have hfalse : ∃ m ∈ marks, used.testBit (x - m) = true := by
          clear hno hhead hstart_le hle_hi hx_bounds hx_gt hmarks hused
          induction marks with
          | nil => simp [hasUsedDiff] at htrue
          | cons a as ih =>
            simp only [hasUsedDiff, Bool.or_eq_true] at htrue
            rcases htrue with h1 | h2
            · exact ⟨a, List.mem_cons_self .., h1⟩
            · obtain ⟨m, hm, hbit⟩ := ih h2
              exact ⟨m, List.mem_cons_of_mem _ hm, hbit⟩
        rcases hfalse with ⟨m, hm_marks, hbit⟩
        obtain ⟨i₀, hi₀_lt, rfl⟩ := hmarks m hm_marks
        obtain ⟨i₁, j₁, hij₁, hj₁_lt, heq⟩ := hused (x - r.marks i₀) hbit
        have hne : (i₀, ⟨k, hklt⟩) ≠ (i₁, j₁) := fun h ↦ by
          have hk_eq : k = j₁.1 := congrArg (fun p : Fin n × Fin n ↦ p.2.1) h
          omega
        exact r.diff_inj i₀ ⟨k, hklt⟩ i₁ j₁ (Fin.mk_lt_mk.mpr hi₀_lt) hij₁ hne heq
      have hcont := noValidLoop_sound hno hstart_le (by omega) hfresh
      refine noValidExtension_sound r bounds hb (k + 1) (by omega) (by omega)
        (x :: marks) (addDiffsMask x marks used) ?_ rfl ?_ hcont
      · intro m hm
        rcases List.mem_cons.mp hm with rfl | hm'
        · exact ⟨⟨k, hklt⟩, Nat.lt_succ_self _, rfl⟩
        · obtain ⟨j, hj, rfl⟩ := hmarks m hm'
          exact ⟨j, by omega, rfl⟩
      · intro d hd
        rcases testBit_addDiffsMask marks used hd with hd_old | ⟨m, hm_marks, rfl⟩
        · obtain ⟨i₁, j₁, hij₁, hj₁_lt, rfl⟩ := hused d hd_old
          exact ⟨i₁, j₁, hij₁, by omega, rfl⟩
        · obtain ⟨i₀, hi₀_lt, rfl⟩ := hmarks m hm_marks
          exact ⟨i₀, ⟨k, hklt⟩, Fin.mk_lt_mk.mpr hi₀_lt, Nat.lt_succ_self _, rfl⟩

/-! ### Seven-mark non-integral chamber optimum sharing optimal face (`sec:nonintegral`) -/

private def marksSevenNonIntA : Fin 7 → ℕ := ![0, 7, 12, 22, 40, 42, 66]

private theorem marksSevenNonIntA_chain :
    checkChain 2 (diffOfNat marksSevenNonIntA) (sortedPairsBy marksSevenNonIntA) = true := by
  rfl

/-- The shortest $7$-mark non-integral chamber vertex `0, 7/2, 6, 11, 20, 21, 33` of length `33`. -/
noncomputable def nonIntegralSevenRulerA : RealSeparatedRuler 7 where
  marks := ![0, 7 / 2, 6, 11, 20, 21, 33]
  zero_mark _ := rfl
  strictMono := halfInt_strictMono
    (fun i ↦ by fin_cases i <;> norm_num [marksSevenNonIntA]) marksSevenNonIntA_chain
  diff_ge_one := halfInt_diff_ge_one
    (fun i ↦ by fin_cases i <;> norm_num [marksSevenNonIntA]) marksSevenNonIntA_chain
  diff_sep := halfInt_diff_sep
    (fun i ↦ by fin_cases i <;> norm_num [marksSevenNonIntA]) marksSevenNonIntA_chain

private theorem nonIntegralSevenRulerA_marks (i : Fin 7) :
    nonIntegralSevenRulerA.marks i = (marksSevenNonIntA i : ℝ) / 2 := by
  fin_cases i <;> norm_num [nonIntegralSevenRulerA, marksSevenNonIntA]

@[simp]
theorem nonIntegralSevenRulerA_length : nonIntegralSevenRulerA.length = 33 := by
  change nonIntegralSevenRulerA.marks 6 = 33
  rw [nonIntegralSevenRulerA_marks]
  norm_num [marksSevenNonIntA]

private def marksSevenIntA : Fin 7 → ℕ := ![0, 4, 6, 11, 20, 21, 33]

private theorem marksSevenIntA_chain :
    checkChain 1 (diffOfNat marksSevenIntA) (sortedPairsBy marksSevenNonIntA) = true := by
  rfl

private theorem marksSevenIntA_self_chain :
    checkChain 1 (diffOfNat marksSevenIntA) (sortedPairsBy marksSevenIntA) = true := by
  rfl

/-- The integer Golomb ruler `{0, 4, 6, 11, 20, 21, 33}` sharing the optimal chamber face of
`nonIntegralSevenRulerA`. -/
def intSevenRulerA : IntGolombRuler 7 where
  marks := ![0, 4, 6, 11, 20, 21, 33]
  zero_mark _ := rfl
  strictMono := int_strictMono marksSevenIntA_self_chain
  diff_inj := int_diff_inj marksSevenIntA_self_chain

private theorem intSevenRulerA_marks (i : Fin 7) :
    intSevenRulerA.marks i = marksSevenIntA i := by
  fin_cases i <;> rfl

@[simp]
theorem intSevenRulerA_length : intSevenRulerA.length = 33 := by
  change intSevenRulerA.marks 6 = 33
  rw [intSevenRulerA_marks]
  decide

private def certRowsSevenA : List (ChamberRow 7) :=
  [ ⟨none, (4, 5), 12⟩,
    ⟨some (2, 3), (0, 2), 3⟩,
    ⟨some (3, 5), (0, 3), 5⟩,
    ⟨some (0, 3), (5, 6), 7⟩,
    ⟨some (4, 6), (2, 4), 6⟩ ]

private theorem certRowsSevenA_ok : checkCert marksSevenNonIntA 1 33 certRowsSevenA = true := by
  rfl

/-- There exists a unique valid chamber sign `σ` for `7` marks whose chamber contains both
`nonIntegralSevenRulerA` and `intSevenRulerA`, and both rulers minimize the length `33` over
`chamber 7 σ`. -/
theorem same_chamber_nonIntegralSevenRulerA :
    ∃! σ : (Fin 6 → ℤ) → ℤ,
      IsValidChamberSign 7 σ ∧
      nonIntegralSevenRulerA.gaps ∈ chamber 7 σ ∧
      intSevenRulerA.toRealRuler.gaps ∈ chamber 7 σ ∧
      (∀ g ∈ chamber 7 σ, (33 : ℝ) ≤ ∑ t, g t) := by
  obtain ⟨σ, ⟨hσ, hch1⟩, huniq⟩ := existsUnique_chamber_of_ruler nonIntegralSevenRulerA
  have hord := same_diff_order_of_chains (by decide : 1 ≤ 2) (by decide : 1 ≤ 1)
    marksSevenNonIntA_chain marksSevenIntA_chain
  have hch2 : intSevenRulerA.toRealRuler.gaps ∈ chamber 7 σ := by
    refine mem_chamber_of_same_diff_order nonIntegralSevenRulerA intSevenRulerA.toRealRuler
      hσ hch1 fun i j k l hij hkl hne ↦ ?_
    have h12 := hord i j k l hij hkl hne
    have hm2 : ∀ a : Fin 7,
        intSevenRulerA.toRealRuler.marks a = (marksSevenIntA a : ℝ) := fun a ↦
      congrArg (Nat.cast : ℕ → ℝ) (intSevenRulerA_marks a)
    simp only [nonIntegralSevenRulerA_marks, hm2]
    have hdiv : ∀ x y : ℝ, x / 2 < y / 2 ↔ x < y := fun x y ↦ by
      constructor <;> intro h <;> linarith
    rw [← sub_div, ← sub_div, hdiv]
    exact h12
  have hmin : ∀ g ∈ chamber 7 σ, (33 : ℝ) ≤ ∑ t, g t := fun g hg ↦
    chamber_lower_bound_of_cert (by decide : 0 < 7) (by norm_num : (0 : ℝ) < 2)
      nonIntegralSevenRulerA_marks hσ hch1 (by decide : 0 < 1) certRowsSevenA certRowsSevenA_ok hg
  exact ⟨σ, ⟨hσ, hch1, hch2, hmin⟩, fun τ ⟨hτ, hτ1, _⟩ ↦ huniq τ ⟨hτ, hτ1⟩⟩

/-! ### Proposition 1 (`prop:seven_marks`) -/

private def marksPropSeven : Fin 7 → ℕ := ![0, 18, 28, 33, 40, 64, 84]

private theorem marksPropSeven_chain :
    checkChain 2 (diffOfNat marksPropSeven) (sortedPairsBy marksPropSeven) = true := by
  rfl

/-- The half-integral $7$-mark real $1$-separated ruler `(0, 9, 14, 33/2, 20, 32, 42)`. -/
noncomputable def propSevenRuler : RealSeparatedRuler 7 where
  marks := ![0, 9, 14, 33 / 2, 20, 32, 42]
  zero_mark _ := rfl
  strictMono := halfInt_strictMono
    (fun i ↦ by fin_cases i <;> norm_num [marksPropSeven]) marksPropSeven_chain
  diff_ge_one := halfInt_diff_ge_one
    (fun i ↦ by fin_cases i <;> norm_num [marksPropSeven]) marksPropSeven_chain
  diff_sep := halfInt_diff_sep
    (fun i ↦ by fin_cases i <;> norm_num [marksPropSeven]) marksPropSeven_chain

private theorem propSevenRuler_marks (i : Fin 7) :
    propSevenRuler.marks i = (marksPropSeven i : ℝ) / 2 := by
  fin_cases i <;> norm_num [propSevenRuler, marksPropSeven]

@[simp]
theorem propSevenRuler_length : propSevenRuler.length = 42 := by
  change propSevenRuler.marks 6 = 42
  rw [propSevenRuler_marks]
  norm_num [marksPropSeven]

private def certRowsPropSeven : List (ChamberRow 7) :=
  [ ⟨some (2, 3), (3, 4), 8⟩,
    ⟨some (1, 2), (2, 4), 4⟩,
    ⟨some (0, 1), (5, 6), 7⟩,
    ⟨some (5, 6), (1, 4), 6⟩,
    ⟨some (1, 4), (4, 5), 9⟩,
    ⟨some (3, 5), (0, 3), 8⟩ ]

private theorem certRowsPropSeven_ok : checkCert marksPropSeven 1 42 certRowsPropSeven = true := by
  rfl

private def matPropSeven : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i t ↦ (certRowsPropSeven[i.1]' (by simp [certRowsPropSeven])).vec t

private def inv2MatPropSeven : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j ↦
    ![ ![4, 2, 2, 2, 4, 4],
       ![2, 0, 2, 2, 2, 2],
       ![0, 1, 1, 1, 1, 1],
       ![2, 1, 1, 1, 1, 1],
       ![4, 2, 4, 4, 6, 4],
       ![4, 2, 4, 2, 4, 4] ] i j

private theorem inv2MatPropSeven_mul :
    inv2MatPropSeven * matPropSeven = (2 : ℤ) • (1 : Matrix (Fin 6) (Fin 6) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- `propSevenRuler` is the unique shortest point of its chamber, with length `42`. -/
theorem propSevenRuler_unique_shortest_in_chamber :
    ∀ σ : (Fin 6 → ℤ) → ℤ,
      IsValidChamberSign 7 σ → propSevenRuler.gaps ∈ chamber 7 σ →
      ∀ g ∈ chamber 7 σ,
        propSevenRuler.length ≤ ∑ t, g t ∧
          (∑ t, g t = propSevenRuler.length → g = propSevenRuler.gaps) := by
  intro σ hσ hch g hg
  have hge : (42 : ℝ) ≤ ∑ t, g t :=
    chamber_lower_bound_of_cert (by decide : 0 < 7) (by norm_num : (0 : ℝ) < 2)
      propSevenRuler_marks hσ hch (by decide : 0 < 1) certRowsPropSeven certRowsPropSeven_ok hg
  refine ⟨by simpa [propSevenRuler_length] using hge, fun heq ↦ ?_⟩
  rw [propSevenRuler_length] at heq
  have htight := tight_of_cert_eq (by decide : 0 < 7) (by norm_num : (0 : ℝ) < 2)
    propSevenRuler_marks hσ hch certRowsPropSeven certRowsPropSeven_ok hg heq
  have htight₀ := tight_of_cert_eq (by decide : 0 < 7) (by norm_num : (0 : ℝ) < 2)
    propSevenRuler_marks hσ hch certRowsPropSeven certRowsPropSeven_ok hch
    (by rw [propSevenRuler.sum_gaps_eq_length, propSevenRuler_length]; norm_num)
  have hmult : ∀ row ∈ certRowsPropSeven, 0 < row.mult := by decide
  refine unique_of_left_inv_two inv2MatPropSeven matPropSeven inv2MatPropSeven_mul g
    propSevenRuler.gaps (fun i ↦ ?_) (fun i ↦ ?_)
  · exact htight _ (List.getElem_mem _) (hmult _ (List.getElem_mem _))
  · exact htight₀ _ (List.getElem_mem _) (hmult _ (List.getElem_mem _))

/-! ### Proposition 2 (`prop:twelve_marks`) -/

private def marksSingerTwelveInt : Fin 12 → ℕ :=
  ![0, 4, 24, 27, 67, 77, 86, 88, 103, 119, 125, 132]

private def marksPropTwelve : Fin 12 → ℕ :=
  ![0, 8, 44, 50, 123, 141, 157, 161, 188, 217, 228, 242]

private theorem marksSingerTwelveInt_chain :
    checkChain 1 (diffOfNat marksSingerTwelveInt) (sortedPairsBy marksSingerTwelveInt) = true := by
  rfl

private theorem marksPropTwelve_chain_of_singer :
    checkChain 2 (diffOfNat marksPropTwelve) (sortedPairsBy marksSingerTwelveInt) = true := by
  rfl

private theorem marksPropTwelve_chain :
    checkChain 2 (diffOfNat marksPropTwelve) (sortedPairsBy marksPropTwelve) = true := by
  rfl

/-- The $12$-mark Singer-cut integer Golomb ruler
`{0, 4, 24, 27, 67, 77, 86, 88, 103, 119, 125, 132}`. -/
def singerCutTwelveInt : IntGolombRuler 12 where
  marks := ![0, 4, 24, 27, 67, 77, 86, 88, 103, 119, 125, 132]
  zero_mark _ := rfl
  strictMono := int_strictMono marksSingerTwelveInt_chain
  diff_inj := int_diff_inj marksSingerTwelveInt_chain

/-- The half-integral $12$-mark real $1$-separated ruler
`(0, 4, 22, 25, 123/2, 141/2, 157/2, 161/2, 94, 217/2, 114, 121)`. -/
noncomputable def propTwelveRuler : RealSeparatedRuler 12 where
  marks := ![0, 4, 22, 25, 123 / 2, 141 / 2, 157 / 2, 161 / 2, 94, 217 / 2, 114, 121]
  zero_mark _ := rfl
  strictMono := halfInt_strictMono
    (fun i ↦ by fin_cases i <;> norm_num [marksPropTwelve]) marksPropTwelve_chain
  diff_ge_one := halfInt_diff_ge_one
    (fun i ↦ by fin_cases i <;> norm_num [marksPropTwelve]) marksPropTwelve_chain
  diff_sep := halfInt_diff_sep
    (fun i ↦ by fin_cases i <;> norm_num [marksPropTwelve]) marksPropTwelve_chain

private theorem propTwelveRuler_marks (i : Fin 12) :
    propTwelveRuler.marks i = (marksPropTwelve i : ℝ) / 2 := by
  fin_cases i <;> norm_num [propTwelveRuler, marksPropTwelve]

@[simp]
theorem propTwelveRuler_length : propTwelveRuler.length = 121 := by
  change propTwelveRuler.marks 11 = 121
  rw [propTwelveRuler_marks]
  norm_num [marksPropTwelve]

private theorem singerCutTwelveInt_marks (i : Fin 12) :
    singerCutTwelveInt.marks i = marksSingerTwelveInt i := by
  fin_cases i <;> rfl

/-- `propTwelveRuler` lies in the chamber of `singerCutTwelveInt`. -/
theorem propTwelveRuler_mem_chamber_of_singerCutTwelve
    {σ : (Fin 11 → ℤ) → ℤ} (hσ : IsValidChamberSign 12 σ)
    (hX : singerCutTwelveInt.toRealRuler.gaps ∈ chamber 12 σ) :
    propTwelveRuler.gaps ∈ chamber 12 σ := by
  have hord := same_diff_order_of_chains (by decide : 1 ≤ 1) (by decide : 1 ≤ 2)
    marksSingerTwelveInt_chain marksPropTwelve_chain_of_singer
  refine mem_chamber_of_same_diff_order singerCutTwelveInt.toRealRuler propTwelveRuler hσ hX
    fun i j k l hij hkl hne ↦ ?_
  have h12 := hord i j k l hij hkl hne
  have hm1 : ∀ a : Fin 12,
      singerCutTwelveInt.toRealRuler.marks a = (marksSingerTwelveInt a : ℝ) := fun a ↦
    congrArg (Nat.cast : ℕ → ℝ) (singerCutTwelveInt_marks a)
  simp only [hm1, propTwelveRuler_marks]
  have hdiv : ∀ x y : ℝ, x / 2 < y / 2 ↔ x < y := fun x y ↦ by constructor <;> intro h <;> linarith
  rw [← sub_div, ← sub_div, hdiv]
  exact h12

private def certRowsPropTwelve : List (ChamberRow 12) :=
  [ ⟨some (6, 7), (2, 3), 25⟩, ⟨some (2, 3), (0, 1), 1⟩,
    ⟨some (10, 11), (5, 6), 19⟩, ⟨some (5, 6), (4, 5), 11⟩,
    ⟨some (4, 5), (5, 7), 1⟩, ⟨some (9, 11), (7, 8), 1⟩,
    ⟨some (7, 8), (8, 9), 57⟩, ⟨some (8, 9), (6, 8), 59⟩,
    ⟨some (4, 6), (1, 2), 1⟩, ⟨some (1, 2), (4, 7), 1⟩,
    ⟨some (4, 7), (8, 10), 7⟩, ⟨some (8, 10), (1, 3), 1⟩,
    ⟨some (1, 3), (0, 2), 1⟩, ⟨some (8, 11), (7, 9), 1⟩,
    ⟨some (4, 8), (7, 10), 1⟩, ⟨some (6, 10), (3, 4), 25⟩,
    ⟨some (2, 4), (7, 11), 23⟩, ⟨some (6, 11), (5, 10), 1⟩,
    ⟨some (4, 10), (3, 6), 1⟩, ⟨some (3, 7), (2, 6), 1⟩,
    ⟨some (2, 6), (1, 4), 1⟩, ⟨some (1, 4), (2, 7), 1⟩,
    ⟨some (2, 7), (4, 11), 1⟩, ⟨some (3, 10), (1, 8), 1⟩ ]

private theorem certRowsPropTwelve_ok :
    checkCert marksPropTwelve 2 121 certRowsPropTwelve = true := by
  rfl

private def basisIdxTwelve : Fin 11 → ℕ := ![0, 1, 2, 3, 4, 5, 6, 8, 10, 15, 16]

private theorem basisIdxTwelve_lt : ∀ i : Fin 11, basisIdxTwelve i < certRowsPropTwelve.length := by
  decide

private def matPropTwelve : Matrix (Fin 11) (Fin 11) ℤ :=
  Matrix.of fun i t ↦ (certRowsPropTwelve[basisIdxTwelve i]'(basisIdxTwelve_lt i)).vec t

private def inv2MatPropTwelve : Matrix (Fin 11) (Fin 11) ℤ :=
  Matrix.of fun i j ↦
    ![ ![2, 2, 0, 2, 2, 0, 0, 0, 0, 0, 0],
       ![4, 0, 4, 10, 8, 0, 0, 2, 0, 4, 4],
       ![2, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0],
       ![7, 0, 6, 22, 19, 1, -1, 0, 3, 9, 7],
       ![2, 0, 2, 6, 4, 0, 0, 0, 0, 2, 2],
       ![2, 0, 2, 4, 4, 0, 0, 0, 0, 2, 2],
       ![0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 0],
       ![3, 0, 2, 8, 7, 1, -1, 0, 1, 3, 3],
       ![3, 0, 2, 8, 7, 1, 1, 0, 1, 3, 3],
       ![1, 0, 2, 4, 3, -1, -1, 0, 1, 1, 1],
       ![2, 0, 0, 4, 4, 0, 0, 0, 0, 2, 2] ] i j

private theorem inv2MatPropTwelve_mul :
    inv2MatPropTwelve * matPropTwelve = (2 : ℤ) • (1 : Matrix (Fin 11) (Fin 11) ℤ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- `propTwelveRuler` is the unique shortest point of the chamber of `singerCutTwelveInt`,
with length `121`. -/
theorem propTwelveRuler_unique_shortest_in_chamber
    {σ : (Fin 11 → ℤ) → ℤ} (hσ : IsValidChamberSign 12 σ)
    (hX : singerCutTwelveInt.toRealRuler.gaps ∈ chamber 12 σ) :
    ∀ g ∈ chamber 12 σ,
      (121 : ℝ) ≤ ∑ t, g t ∧ (∑ t, g t = 121 → g = propTwelveRuler.gaps) := by
  have hP := propTwelveRuler_mem_chamber_of_singerCutTwelve hσ hX
  intro g hg
  have hge : (121 : ℝ) ≤ ∑ t, g t :=
    chamber_lower_bound_of_cert (by decide : 0 < 12) (by norm_num : (0 : ℝ) < 2)
      propTwelveRuler_marks hσ hP (by decide : 0 < 2) certRowsPropTwelve certRowsPropTwelve_ok hg
  refine ⟨hge, fun heq ↦ ?_⟩
  have htight := tight_of_cert_eq (by decide : 0 < 12) (by norm_num : (0 : ℝ) < 2)
    propTwelveRuler_marks hσ hP certRowsPropTwelve certRowsPropTwelve_ok hg heq
  have htight₀ := tight_of_cert_eq (by decide : 0 < 12) (by norm_num : (0 : ℝ) < 2)
    propTwelveRuler_marks hσ hP certRowsPropTwelve certRowsPropTwelve_ok hP
    (by rw [propTwelveRuler.sum_gaps_eq_length, propTwelveRuler_length]; norm_num)
  have hmult : ∀ row ∈ certRowsPropTwelve, 0 < row.mult := by decide
  refine unique_of_left_inv_two inv2MatPropTwelve matPropTwelve inv2MatPropTwelve_mul g
    propTwelveRuler.gaps (fun i ↦ ?_) (fun i ↦ ?_)
  · exact htight _ (List.getElem_mem _) (hmult _ (List.getElem_mem _))
  · exact htight₀ _ (List.getElem_mem _) (hmult _ (List.getElem_mem _))

/-! ### Remark 1 (`rem:rounding`) -/

private def boundsTwelve (i : ℕ) : ℕ × ℕ :=
  let m := if h : i < 12 then marksPropTwelve ⟨i, h⟩ else 0
  (m / 2, min 121 ((m + 1) / 2))

private theorem noValidTwelve :
    noValidExtension ((List.range' 1 11).map boundsTwelve) [0] 0 = true := by
  rfl

/-- No integer Golomb ruler of length at most `121` lies between the floor and ceiling of every
mark of `propTwelveRuler`. -/
theorem no_floor_ceil_rounding_propTwelveRuler :
    ¬ ∃ x : IntGolombRuler 12,
      x.length ≤ 121 ∧
      ∀ i : Fin 12,
        ⌊propTwelveRuler.marks i⌋ ≤ (x.marks i : ℤ) ∧
          (x.marks i : ℤ) ≤ ⌈propTwelveRuler.marks i⌉ := by
  rintro ⟨x, hlen, hbx⟩
  refine noValidExtension_sound x boundsTwelve (fun i ↦ ?_) 1 (by decide) (by decide)
    [0] 0 ?_ ?_ (by simp) noValidTwelve
  · have hb := hbx i
    rw [propTwelveRuler_marks i, floor_half_nat, ceil_half_nat] at hb
    have hxi : x.marks i ≤ 121 :=
      le_trans (x.strictMono.monotone (Nat.le_sub_one_of_lt i.isLt)) hlen
    have hlo : marksPropTwelve i / 2 ≤ x.marks i := by exact_mod_cast hb.1
    have hhi : x.marks i ≤ (marksPropTwelve i + 1) / 2 := by exact_mod_cast hb.2
    simpa [boundsTwelve, i.isLt] using And.intro hlo (le_min hxi hhi)
  · intro m hm
    rw [List.mem_singleton] at hm
    subst hm
    exact ⟨⟨0, by decide⟩, by decide, (x.zero_mark (by decide)).symm⟩
  · exact congrArg some (x.zero_mark (by decide)).symm

private def marksRemFourteen : Fin 14 → ℕ :=
  ![0, 6, 55, 96, 114, 116, 180, 208, 279, 283, 314, 326, 336, 352]

private theorem marksRemFourteen_chain :
    checkChain 2 (diffOfNat marksRemFourteen) (sortedPairsBy marksRemFourteen) = true := by
  rfl

/-- The half-integral $14$-mark real $1$-separated ruler
`(0, 3, 55/2, 48, 57, 58, 90, 104, 279/2, 283/2, 157, 163, 168, 176)`. -/
noncomputable def remFourteenRuler : RealSeparatedRuler 14 where
  marks := ![0, 3, 55 / 2, 48, 57, 58, 90, 104, 279 / 2, 283 / 2, 157, 163, 168, 176]
  zero_mark _ := rfl
  strictMono := halfInt_strictMono
    (fun i ↦ by fin_cases i <;> norm_num [marksRemFourteen]) marksRemFourteen_chain
  diff_ge_one := halfInt_diff_ge_one
    (fun i ↦ by fin_cases i <;> norm_num [marksRemFourteen]) marksRemFourteen_chain
  diff_sep := halfInt_diff_sep
    (fun i ↦ by fin_cases i <;> norm_num [marksRemFourteen]) marksRemFourteen_chain

private theorem remFourteenRuler_marks (i : Fin 14) :
    remFourteenRuler.marks i = (marksRemFourteen i : ℝ) / 2 := by
  fin_cases i <;> norm_num [remFourteenRuler, marksRemFourteen]

@[simp]
theorem remFourteenRuler_length : remFourteenRuler.length = 176 := by
  change remFourteenRuler.marks 13 = 176
  rw [remFourteenRuler_marks]
  norm_num [marksRemFourteen]

private def certRowsRemFourteen : List (ChamberRow 14) :=
  [ ⟨none, (4, 5), 41⟩, ⟨some (4, 5), (8, 9), 27⟩,
    ⟨some (8, 9), (0, 1), 25⟩, ⟨some (11, 13), (6, 7), 6⟩,
    ⟨some (2, 3), (9, 11), 2⟩, ⟨some (8, 11), (1, 2), 22⟩,
    ⟨some (0, 2), (8, 12), 12⟩, ⟨some (8, 12), (2, 4), 12⟩,
    ⟨some (7, 8), (8, 13), 10⟩, ⟨some (4, 7), (0, 3), 2⟩,
    ⟨some (0, 5), (7, 11), 14⟩, ⟨some (6, 13), (1, 6), 3⟩ ]

private theorem certRowsRemFourteen_ok :
    checkCert marksRemFourteen 1 176 certRowsRemFourteen = true := by
  rfl

/-- `remFourteenRuler` is a shortest point of its chamber, with length `176`. -/
theorem remFourteenRuler_shortest_in_chamber
    {σ : (Fin 13 → ℤ) → ℤ} (hσ : IsValidChamberSign 14 σ)
    (hR : remFourteenRuler.gaps ∈ chamber 14 σ) :
    ∀ g ∈ chamber 14 σ, (176 : ℝ) ≤ ∑ t, g t := by
  intro g hg
  exact chamber_lower_bound_of_cert (by decide : 0 < 14) (by norm_num : (0 : ℝ) < 2)
    remFourteenRuler_marks hσ hR (by decide : 0 < 1) certRowsRemFourteen
    certRowsRemFourteen_ok hg

private def boundsFourteen (i : ℕ) : ℕ × ℕ :=
  let m := if h : i < 14 then marksRemFourteen ⟨i, h⟩ else 0
  (m / 2 - 1, min 176 ((m + 1) / 2 + 1))

private theorem noValidFourteen :
    noValidExtension ((List.range' 1 13).map boundsFourteen) [0] 0 = true := by
  rfl

/-- No integer Golomb ruler of length at most `176` lies within `±1` of the floor and ceiling of
every mark of `remFourteenRuler`. -/
theorem no_pm_one_rounding_remFourteenRuler :
    ¬ ∃ x : IntGolombRuler 14,
      x.length ≤ 176 ∧
      ∀ i : Fin 14,
        ⌊remFourteenRuler.marks i⌋ - 1 ≤ (x.marks i : ℤ) ∧
          (x.marks i : ℤ) ≤ ⌈remFourteenRuler.marks i⌉ + 1 := by
  rintro ⟨x, hlen, hbx⟩
  refine noValidExtension_sound x boundsFourteen (fun i ↦ ?_) 1 (by decide) (by decide)
    [0] 0 ?_ ?_ (by simp) noValidFourteen
  · have hb := hbx i
    rw [remFourteenRuler_marks i, floor_half_nat, ceil_half_nat] at hb
    have hxi : x.marks i ≤ 176 :=
      le_trans (x.strictMono.monotone (Nat.le_sub_one_of_lt i.isLt)) hlen
    have hlo : marksRemFourteen i / 2 - 1 ≤ x.marks i := by
      have : ((marksRemFourteen i / 2 : ℕ) : ℤ) - 1 ≤ (x.marks i : ℤ) := hb.1
      omega
    have hhi : x.marks i ≤ (marksRemFourteen i + 1) / 2 + 1 := by
      have : (x.marks i : ℤ) ≤ ((marksRemFourteen i + 1) / 2 : ℕ) + 1 := hb.2
      omega
    simpa [boundsFourteen, i.isLt] using And.intro hlo (le_min hxi hhi)
  · intro m hm
    rw [List.mem_singleton] at hm
    subst hm
    exact ⟨⟨0, by decide⟩, by decide, (x.zero_mark (by decide)).symm⟩
  · exact congrArg some (x.zero_mark (by decide)).symm

end Golomb
