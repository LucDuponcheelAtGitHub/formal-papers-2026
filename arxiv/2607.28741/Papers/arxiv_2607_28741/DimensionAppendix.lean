module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Run Zheng, Yaoran Yang, Yutong Zhang, Haode
   Yan, Maosheng Xiong, "Counterexamples to Charpin's Conjecture on BCH codes", arXiv:2607.28741
   (v3), https://arxiv.org/abs/2607.28741v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2607_28741.SubTwoConfigs

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic

/-!
# Appendix: Dimension Formula for $\mathcal{C}_{(q,m,\delta)}$ and Table 1 Parameters

This module completes Section VI (Appendix `\label{append}`, Equation (2) `\label{dimeq}`) and
Table 1 of Run Zheng, Yaoran Yang, Yutong Zhang, Haode Yan, and Maosheng Xiong,
*Counterexamples to Charpin's Conjecture on BCH codes* (`arXiv:2607.28741v3`):

1. **Case analysis of $|\mathcal{A}| = N_1 + N_2 + N_3$ by the number $j \in \{1, 2, 3\}$ of
   digits equal to $q - 2$**:
   * `card_validSubTwoSets_one` and `card_nonDefiningSetOfCard_one`: $N_1 = m$.
   * `two_mul_card_validSubTwoSets_two` and `card_nonDefiningSetOfCard_two`:
     $N_2 = m(m - 2u + 1) / 2$.
   * `validDistancePairs`, `three_mul_card_validSubTwoSets_three`, and
     `card_nonDefiningSetOfCard_three`:
     $N_3 = m \bigl(\binom{m - 3u - 1}{2} + 3(s - u + 1)\bigr) / 3$.
2. **Equation (2) and Table 1**:
   * `bchCounterexampleDimFormula` and `finrank_bchCode_mainDelta`:
     $$\dim(\mathcal{C}_{(q,m,\delta)}) = 1 + m + \frac{m(m - 2u + 1)}{2}
       + \frac{m}{3}\left(\binom{m - 3u - 1}{2} + 3(s - u + 1)\right).$$
   * `table1_row_13`, `table1_row_14`, `table1_row_15`, `table1_row_16`, `table1_row_17`, and
     `exists_zmod2_table1_row_13`: verification of all 5 rows of Table 1,
     establishing exact code length, `Module.finrank`, `boseDistance`, `hammingMinDist`, and
     gap $d - d_B$ for any binary field $F$ ($|F| = 2$) together with a concrete $\mathbb{F}_2$
     witness.

## Main declarations

* `Papers.arxiv_2607_28741.card_nonDefiningSetOfCard_one`,
  `Papers.arxiv_2607_28741.card_nonDefiningSetOfCard_two`,
  `Papers.arxiv_2607_28741.card_nonDefiningSetOfCard_three`
* `Papers.arxiv_2607_28741.validDistancePairs`,
  `Papers.arxiv_2607_28741.bchCounterexampleDimFormula`,
  `Papers.arxiv_2607_28741.finrank_bchCode_mainDelta`
* `Papers.arxiv_2607_28741.table1_row_13`, `Papers.arxiv_2607_28741.table1_row_14`,
  `Papers.arxiv_2607_28741.table1_row_15`, `Papers.arxiv_2607_28741.table1_row_16`,
  `Papers.arxiv_2607_28741.table1_row_17`
* `Papers.arxiv_2607_28741.exists_zmod2_table1_row_13`

## Source correspondence

* Section I (Equation (2) `\label{dimeq}`, Table 1 `\label{table1}`) and Section VI Appendix
  (`\label{append}`, Cases 1–3) of `arXiv:2607.28741v3`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_28741

open Finset TauCeti
open scoped BigOperators

/-! ### 1. Case 1 ($j = 1$): $N_1 = m$ -/

/-- Every singleton subset $\{i\} \subseteq \mathrm{Fin}\ m$ is valid for $m \ge 13$, so
$|\mathcal{F}_1| = m$. -/
theorem card_validSubTwoSets_one {m s : ℕ} (hm : 13 ≤ m) :
    #(validSubTwoSets m s 1) = m := by
  have hEq : validSubTwoSets m s 1 =
      Finset.univ.image (fun i : Fin m ↦ ({i} : Finset (Fin m))) := by
    ext S
    simp only [mem_validSubTwoSets, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.card_eq_one]
    constructor
    · rintro ⟨⟨i, rfl⟩, _⟩; exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      refine ⟨⟨i, rfl⟩, isValidSubTwoSet_iff.mpr fun x hx ↦ ?_⟩
      rw [Finset.mem_singleton] at hx; subst x
      refine ⟨fun d hd1 hdu hmem ↦ ?_, fun hiu ↦ ?_⟩
      · rw [Finset.mem_singleton] at hmem
        have := congrArg (cycDist i) hmem
        rw [cycDist_cycShift i (by omega), cycDist_self] at this; omega
      · rw [Finset.mem_singleton] at hiu
        have := congrArg (cycDist i) hiu
        rw [cycDist_cycShift i (by omega), cycDist_self] at this; omega
  rw [hEq, Finset.card_image_of_injective _ Finset.singleton_injective,
    Finset.card_univ, Fintype.card_fin]

/-- **Section VI Appendix, Case 1**: $N_1 = m$. -/
theorem card_nonDefiningSetOfCard_one {q m s : ℕ} (hq : 2 ≤ q) (hm : 13 ≤ m) (hus : m / 4 ≤ s)
    (hst : s < (m - 1) / 3) :
    #(nonDefiningSetOfCard q m s 1) = m := by
  rw [card_nonDefiningSetOfCard_eq_card_validSubTwoSets hq hm hus hst le_rfl (by decide),
    card_validSubTwoSets_one hm]

/-! ### 2. Double-Counting Lemma and Case 2 ($j = 2$): $N_2 = m(m - 2u + 1)/2$ -/

private lemma mul_card_eq_sum_fiber {α : Type*} [Fintype α] [DecidableEq α]
    {F : Finset (Finset α)} {k : ℕ} (hk : ∀ S ∈ F, #S = k) :
    k * #F = ∑ i : α, #(F.filter fun S ↦ i ∈ S) := by
  calc k * #F = ∑ S ∈ F, k := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  _ = ∑ S ∈ F, #S := Finset.sum_congr rfl fun S hS ↦ (hk S hS).symm
  _ = ∑ S ∈ F, ∑ i : α, (if i ∈ S then 1 else 0) := by
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  _ = ∑ i : α, ∑ S ∈ F, (if i ∈ S then 1 else 0) := Finset.sum_comm
  _ = ∑ i : α, #(F.filter fun S ↦ i ∈ S) :=
      Finset.sum_congr rfl fun i _ ↦ (Finset.card_filter _ _).symm

private lemma cycDist_add_mod {m : ℕ} (hm : 1 ≤ m) {i : Fin m} {d₁ d₂ : ℕ}
    (hd₁ : d₁ < m) :
    cycDist (cycShift i d₁) (cycShift i d₂) = (d₂ + m - d₁) % m := by
  have h1 : cycShift (cycShift i d₁) ((d₂ + m - d₁) % m) = cycShift i d₂ := by
    rw [cycShift_add]
    ext; rw [val_cycShift, val_cycShift]
    rw [← add_assoc, Nat.add_mod_mod,
      show (i : ℕ) + d₁ + (d₂ + m - d₁) = ((i : ℕ) + d₂) + m by omega,
      Nat.add_mod_right]
  rw [← h1, cycDist_cycShift _ (Nat.mod_lt _ hm)]

private lemma cycDist_cycShift_self {m : ℕ} (hm : 1 ≤ m) (i : Fin m) {d : ℕ}
    (hd1 : 1 ≤ d) (hd : d < m) :
    cycDist (cycShift i d) i = m - d := by
  have h := cycDist_add_mod hm (i := i) (d₁ := d) (d₂ := 0) hd
  rw [cycShift_zero, zero_add, Nat.mod_eq_of_lt (by omega)] at h
  exact h

private lemma card_validSubTwoSets_two_fiber {m s : ℕ} (hm : 13 ≤ m) (i : Fin m) :
    #((validSubTwoSets m s 2).filter fun S ↦ i ∈ S) = m - 2 * (m / 4) + 1 := by
  set u := m / 4
  have hEq :
      ((validSubTwoSets m s 2).filter fun S ↦ i ∈ S) =
        (Finset.Ico u (m - u + 1)).image (fun d ↦ ({i, cycShift i d} : Finset (Fin m))) := by
    ext S
    simp only [Finset.mem_filter, mem_validSubTwoSets, Finset.mem_image, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hcard2, hvalid⟩, hiS⟩
      rw [isValidSubTwoSet_iff] at hvalid
      have hcard_erase : #(S.erase i) = 1 := by rw [Finset.card_erase_of_mem hiS, hcard2]
      obtain ⟨j, hj_eq⟩ := Finset.card_eq_one.mp hcard_erase
      have hj_mem : j ∈ S.erase i := hj_eq ▸ Finset.mem_singleton_self j
      have hjS : j ∈ S := Finset.mem_of_mem_erase hj_mem
      have hji : j ≠ i := Finset.ne_of_mem_erase hj_mem
      have hS_eq : S = {i, j} := by rw [← Finset.insert_erase hiS, hj_eq]
      have hd_lt : cycDist i j < m := cycDist_lt i j
      have hd_pos : 1 ≤ cycDist i j := by
        by_contra h0
        have hd0 : cycDist i j = 0 := by omega
        have hshift := cycShift_cycDist i j; rw [hd0, cycShift_zero] at hshift
        exact hji hshift.symm
      have hdu : u ≤ cycDist i j := by
        by_contra hlt
        exact (hvalid i hiS).1 (cycDist i j) hd_pos (by omega)
          (by rw [cycShift_cycDist]; exact hjS)
      have hmd_u : u ≤ m - cycDist i j := by
        by_contra hlt
        have hshift_j : cycShift j (m - cycDist i j) = i := by
          have h1 := cycShift_add i (cycDist i j) (m - cycDist i j)
          rw [cycShift_cycDist, show cycDist i j + (m - cycDist i j) = m by omega,
            cycShift_self_length] at h1
          exact h1
        exact (hvalid j hjS).1 (m - cycDist i j) (by omega) (by omega) (hshift_j.symm ▸ hiS)
      refine ⟨cycDist i j, ⟨hdu, by omega⟩, ?_⟩
      rw [cycShift_cycDist, ← hS_eq]
    · rintro ⟨d, ⟨hdu, hdm⟩, rfl⟩
      have hne : i ≠ cycShift i d := fun h ↦ by
        have := congrArg (cycDist i) h
        rw [cycDist_self, cycDist_cycShift i (by omega)] at this; omega
      have hdist_i : ∀ x ∈ ({i, cycShift i d} : Finset (Fin m)),
          cycDist i x = 0 ∨ cycDist i x = d := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx
        · subst x; exact Or.inl (cycDist_self i)
        · subst x; exact Or.inr (cycDist_cycShift i (by omega))
      have hdist_d : ∀ x ∈ ({i, cycShift i d} : Finset (Fin m)),
          cycDist (cycShift i d) x = 0 ∨ cycDist (cycShift i d) x = m - d := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx
        · subst x; exact Or.inr (cycDist_cycShift_self (by omega) i (by omega) (by omega))
        · subst x; exact Or.inl (cycDist_self _)
      refine ⟨⟨?_, isValidSubTwoSet_iff.mpr fun x hx ↦ ?_⟩, Finset.mem_insert_self i _⟩
      · rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with hx | hx
        · subst x
          refine ⟨fun d' hd1' hdu' hmem ↦ ?_, fun hiu r hr1 hrb hmem ↦ ?_⟩
          · have hd := hdist_i _ hmem; rw [cycDist_cycShift i (by omega)] at hd; omega
          · have hiu' := hdist_i _ hiu; rw [cycDist_cycShift i (by omega)] at hiu'
            have hr' := hdist_i _ hmem; rw [cycDist_cycShift i (by omega)] at hr'; omega
        · subst x
          refine ⟨fun d' hd1' hdu' hmem ↦ ?_, fun hiu r hr1 hrb hmem ↦ ?_⟩
          · have hd := hdist_d _ hmem; rw [cycDist_cycShift _ (by omega)] at hd; omega
          · have hiu' := hdist_d _ hiu; rw [cycDist_cycShift _ (by omega)] at hiu'
            have hr' := hdist_d _ hmem; rw [cycDist_cycShift _ (by omega)] at hr'; omega
  rw [hEq, Finset.card_image_of_injOn, Nat.card_Ico]
  · omega
  · intro d₁ hd₁ d₂ hd₂ h
    rw [Finset.mem_coe, Finset.mem_Ico] at hd₁ hd₂
    dsimp at h
    have hmem : cycShift i d₁ ∈ ({i, cycShift i d₂} : Finset (Fin m)) := by
      rw [← h]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · have := congrArg (cycDist i) h1
      rw [cycDist_cycShift i (by omega), cycDist_self] at this; omega
    · have := congrArg (cycDist i) h2
      rw [cycDist_cycShift i (by omega), cycDist_cycShift i (by omega)] at this; exact this

/-- Double-counting identity $2 |\mathcal{F}_2| = m(m - 2u + 1)$ for valid $2$-element subsets
($u = \lfloor m / 4 \rfloor$, $m \ge 13$). -/
theorem two_mul_card_validSubTwoSets_two {m s : ℕ} (hm : 13 ≤ m) :
    2 * #(validSubTwoSets m s 2) = m * (m - 2 * (m / 4) + 1) := by
  rw [mul_card_eq_sum_fiber (fun S hS ↦ (mem_validSubTwoSets.mp hS).1)]
  simp_rw [card_validSubTwoSets_two_fiber hm, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul]

/-- **Section VI Appendix, Case 2**: $N_2 = m(m - 2u + 1) / 2$. -/
theorem card_nonDefiningSetOfCard_two {q m s : ℕ} (hq : 2 ≤ q) (hm : 13 ≤ m) (hus : m / 4 ≤ s)
    (hst : s < (m - 1) / 3) :
    #(nonDefiningSetOfCard q m s 2) = m * (m - 2 * (m / 4) + 1) / 2 := by
  rw [card_nonDefiningSetOfCard_eq_card_validSubTwoSets hq hm hus hst (by decide) (by decide)]
  have h := two_mul_card_validSubTwoSets_two (s := s) hm
  omega

/-! ### 3. Case 3 ($j = 3$): $N_3 = m \bigl(\binom{m - 3u - 1}{2} + 3(s - u + 1)\bigr) / 3$ -/

/-- Valid pairs of clockwise cyclic distances $(d_1, d_2)$ with $1 \le d_1 < d_2 < m$ from a fixed
element $i \in S$ to the other two elements of $S \in \mathcal{F}_3$. -/
def validDistancePairs (m s : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ico 1 m ×ˢ Finset.Ico 1 m).filter fun p ↦
    p.1 < p.2 ∧
    m / 4 ≤ p.1 ∧ m / 4 ≤ p.2 - p.1 ∧ m / 4 ≤ m - p.2 ∧
    (p.1 = m / 4 → m - m / 4 - s - 1 ≤ p.2 - p.1) ∧
    (p.2 - p.1 = m / 4 → m - m / 4 - s - 1 ≤ m - p.2) ∧
    (m - p.2 = m / 4 → m - m / 4 - s - 1 ≤ p.1)

/-- Definitional expansion of `validDistancePairs`. -/
theorem validDistancePairs_def (m s : ℕ) :
    validDistancePairs m s =
      (Finset.Ico 1 m ×ˢ Finset.Ico 1 m).filter fun p ↦
        p.1 < p.2 ∧
        m / 4 ≤ p.1 ∧ m / 4 ≤ p.2 - p.1 ∧ m / 4 ≤ m - p.2 ∧
        (p.1 = m / 4 → m - m / 4 - s - 1 ≤ p.2 - p.1) ∧
        (p.2 - p.1 = m / 4 → m - m / 4 - s - 1 ≤ m - p.2) ∧
        (m - p.2 = m / 4 → m - m / 4 - s - 1 ≤ p.1) := by
  rfl

/-- Membership characterization for `validDistancePairs`. -/
theorem mem_validDistancePairs {m s : ℕ} {p : ℕ × ℕ} :
    p ∈ validDistancePairs m s ↔
      ((1 ≤ p.1 ∧ p.1 < m) ∧ 1 ≤ p.2 ∧ p.2 < m) ∧
      p.1 < p.2 ∧
      m / 4 ≤ p.1 ∧ m / 4 ≤ p.2 - p.1 ∧ m / 4 ≤ m - p.2 ∧
      (p.1 = m / 4 → m - m / 4 - s - 1 ≤ p.2 - p.1) ∧
      (p.2 - p.1 = m / 4 → m - m / 4 - s - 1 ≤ m - p.2) ∧
      (m - p.2 = m / 4 → m - m / 4 - s - 1 ≤ p.1) := by
  simp [validDistancePairs]

private lemma isValidSubTwoSet_triple_iff {m s : ℕ} (hm : 13 ≤ m) (i : Fin m)
    {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₁₂ : d₁ < d₂) (hd₂ : d₂ < m) :
    IsValidSubTwoSet m s ({i, cycShift i d₁, cycShift i d₂} : Finset (Fin m)) ↔
      (d₁, d₂) ∈ validDistancePairs m s := by
  set u := m / 4
  set S : Finset (Fin m) := {i, cycShift i d₁, cycShift i d₂}
  have hdist_i : ∀ x ∈ S, cycDist i x = 0 ∨ cycDist i x = d₁ ∨ cycDist i x = d₂ := by
    intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx
    · subst x; exact Or.inl (cycDist_self i)
    · subst x; exact Or.inr (Or.inl (cycDist_cycShift i (by omega)))
    · subst x; exact Or.inr (Or.inr (cycDist_cycShift i hd₂))
  have hdist_d₁ : ∀ x ∈ S,
      cycDist (cycShift i d₁) x = 0 ∨
      cycDist (cycShift i d₁) x = d₂ - d₁ ∨
      cycDist (cycShift i d₁) x = m - d₁ := by
    intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx
    · subst x; exact Or.inr (Or.inr (cycDist_cycShift_self (by omega) i hd₁ (by omega)))
    · subst x; exact Or.inl (cycDist_self _)
    · subst x; right; left
      rw [cycDist_add_mod (by omega) (by omega),
        show d₂ + m - d₁ = (d₂ - d₁) + m by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  have hdist_d₂ : ∀ x ∈ S,
      cycDist (cycShift i d₂) x = 0 ∨
      cycDist (cycShift i d₂) x = m - d₂ ∨
      cycDist (cycShift i d₂) x = m - d₂ + d₁ := by
    intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx
    · subst x; exact Or.inr (Or.inl (cycDist_cycShift_self (by omega) i (by omega) hd₂))
    · subst x; right; right
      rw [cycDist_add_mod (by omega) hd₂,
        show d₁ + m - d₂ = m - d₂ + d₁ by omega, Nat.mod_eq_of_lt (by omega)]
    · subst x; exact Or.inl (cycDist_self _)
  rw [isValidSubTwoSet_iff, mem_validDistancePairs]
  constructor
  · intro hvalid
    have hiS : i ∈ S := Finset.mem_insert_self i _
    have hd₁S : cycShift i d₁ ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have hd₂S : cycShift i d₂ ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hu1 : u ≤ d₁ := by
      by_contra hlt; exact (hvalid i hiS).1 d₁ hd₁ (by omega) hd₁S
    have hu2 : u ≤ d₂ - d₁ := by
      by_contra hlt
      have hshift : cycShift (cycShift i d₁) (d₂ - d₁) = cycShift i d₂ := by
        rw [cycShift_add, show d₁ + (d₂ - d₁) = d₂ by omega]
      exact (hvalid _ hd₁S).1 (d₂ - d₁) (by omega) (by omega) (hshift.symm ▸ hd₂S)
    have hu3 : u ≤ m - d₂ := by
      by_contra hlt
      have hshift : cycShift (cycShift i d₂) (m - d₂) = i := by
        rw [cycShift_add, show d₂ + (m - d₂) = m by omega, cycShift_self_length]
      exact (hvalid _ hd₂S).1 (m - d₂) (by omega) (by omega) (hshift.symm ▸ hiS)
    refine ⟨⟨⟨hd₁, by omega⟩, ⟨by omega, hd₂⟩⟩, hd₁₂, hu1, hu2, hu3, ?_, ?_, ?_⟩
    · intro h1; by_contra hlt
      have hshift : cycShift i (u + (d₂ - d₁)) = cycShift i d₂ := by
        rw [show u + (d₂ - d₁) = d₂ by omega]
      exact (hvalid i hiS).2 (h1 ▸ hd₁S) (d₂ - d₁) (by omega) (by omega) (hshift.symm ▸ hd₂S)
    · intro h2; by_contra hlt
      have hshift_u : cycShift (cycShift i d₁) u = cycShift i d₂ := by
        rw [cycShift_add, show d₁ + u = d₂ by omega]
      have hshift_r : cycShift (cycShift i d₁) (u + (m - d₂)) = i := by
        rw [cycShift_add, show d₁ + (u + (m - d₂)) = m by omega, cycShift_self_length]
      exact (hvalid _ hd₁S).2 (hshift_u.symm ▸ hd₂S) (m - d₂) (by omega) (by omega)
        (hshift_r.symm ▸ hiS)
    · intro h3; by_contra hlt
      have hshift_u : cycShift (cycShift i d₂) u = i := by
        rw [cycShift_add, show d₂ + u = m by omega, cycShift_self_length]
      have hshift_r : cycShift (cycShift i d₂) (u + d₁) = cycShift i d₁ := by
        rw [cycShift_add, show d₂ + (u + d₁) = m + d₁ by omega, ← cycShift_add,
          cycShift_self_length]
      exact (hvalid _ hd₂S).2 (hshift_u.symm ▸ hiS) d₁ hd₁ (by omega) (hshift_r.symm ▸ hd₁S)
  · rintro ⟨_, _, hu1, hu2, hu3, hb1, hb2, hb3⟩
    intro x hx; simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with hx | hx | hx
    · subst x
      refine ⟨fun d hd1 hdu hmem ↦ ?_, fun hiu r hr1 hrb hmem ↦ ?_⟩
      · have hd := hdist_i _ hmem; rw [cycDist_cycShift i (by omega)] at hd; omega
      · have hiu' := hdist_i _ hiu; rw [cycDist_cycShift i (by omega)] at hiu'
        have hr' := hdist_i _ hmem; rw [cycDist_cycShift i (by omega)] at hr'
        rcases hiu' with h | h | h <;> [omega; (have := hb1 h.symm; omega); omega]
    · subst x
      refine ⟨fun d hd1 hdu hmem ↦ ?_, fun hiu r hr1 hrb hmem ↦ ?_⟩
      · have hd := hdist_d₁ _ hmem; rw [cycDist_cycShift _ (by omega)] at hd; omega
      · have hiu' := hdist_d₁ _ hiu; rw [cycDist_cycShift _ (by omega)] at hiu'
        have hr' := hdist_d₁ _ hmem; rw [cycDist_cycShift _ (by omega)] at hr'
        rcases hiu' with h | h | h <;> [omega; (have := hb2 h.symm; omega); omega]
    · subst x
      refine ⟨fun d hd1 hdu hmem ↦ ?_, fun hiu r hr1 hrb hmem ↦ ?_⟩
      · have hd := hdist_d₂ _ hmem; rw [cycDist_cycShift _ (by omega)] at hd; omega
      · have hiu' := hdist_d₂ _ hiu; rw [cycDist_cycShift _ (by omega)] at hiu'
        have hr' := hdist_d₂ _ hmem; rw [cycDist_cycShift _ (by omega)] at hr'
        rcases hiu' with h | h | h <;> [omega; (have := hb3 h.symm; omega); omega]

private lemma card_validSubTwoSets_three_fiber {m s : ℕ} (hm : 13 ≤ m) (i : Fin m) :
    #((validSubTwoSets m s 3).filter fun S ↦ i ∈ S) = #(validDistancePairs m s) := by
  symm
  refine Finset.card_bij (fun p _ ↦ ({i, cycShift i p.1, cycShift i p.2} : Finset (Fin m)))
    ?_ ?_ ?_
  · intro p hp
    rcases mem_validDistancePairs.mp hp with ⟨⟨⟨hd₁, _⟩, ⟨_, hd₂⟩⟩, hd₁₂, _⟩
    have hne1 : i ≠ cycShift i p.1 := fun h ↦ by
      have := congrArg (cycDist i) h
      rw [cycDist_self, cycDist_cycShift i (by omega)] at this; omega
    have hne2 : i ≠ cycShift i p.2 := fun h ↦ by
      have := congrArg (cycDist i) h
      rw [cycDist_self, cycDist_cycShift i hd₂] at this; omega
    have hne3 : cycShift i p.1 ≠ cycShift i p.2 := fun h ↦ by
      have := congrArg (cycDist i) h
      rw [cycDist_cycShift i (by omega), cycDist_cycShift i hd₂] at this; omega
    simp only [Finset.mem_filter, mem_validSubTwoSets]
    refine ⟨⟨?_, (isValidSubTwoSet_triple_iff hm i hd₁ hd₁₂ hd₂).mpr hp⟩,
      Finset.mem_insert_self i _⟩
    rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]),
      Finset.card_insert_of_notMem (by simp [hne3]), Finset.card_singleton]
  · intro p hp q hq heq
    rcases mem_validDistancePairs.mp hp with ⟨⟨⟨hp₁, _⟩, ⟨_, hp₂⟩⟩, hp₁₂, _⟩
    rcases mem_validDistancePairs.mp hq with ⟨⟨⟨hq₁, _⟩, ⟨_, hq₂⟩⟩, hq₁₂, _⟩
    have hp_ne1 : i ≠ cycShift i p.1 := fun h ↦ by
      have := congrArg (cycDist i) h
      rw [cycDist_self, cycDist_cycShift i (by omega)] at this; omega
    have hp_ne2 : i ≠ cycShift i p.2 := fun h ↦ by
      have := congrArg (cycDist i) h; rw [cycDist_self, cycDist_cycShift i hp₂] at this; omega
    have hq_ne1 : i ≠ cycShift i q.1 := fun h ↦ by
      have := congrArg (cycDist i) h
      rw [cycDist_self, cycDist_cycShift i (by omega)] at this; omega
    have hq_ne2 : i ≠ cycShift i q.2 := fun h ↦ by
      have := congrArg (cycDist i) h; rw [cycDist_self, cycDist_cycShift i hq₂] at this; omega
    have himg : ({p.1, p.2} : Finset ℕ) = {q.1, q.2} := by
      have h1 := congrArg (fun S : Finset (Fin m) ↦ (S.erase i).image (cycDist i)) heq
      rw [Finset.erase_insert (by simp [hp_ne1, hp_ne2]),
        Finset.erase_insert (by simp [hq_ne1, hq_ne2]),
        Finset.image_insert, Finset.image_singleton, Finset.image_insert, Finset.image_singleton,
        cycDist_cycShift i (by omega), cycDist_cycShift i hp₂,
        cycDist_cycShift i (by omega), cycDist_cycShift i hq₂] at h1
      exact h1
    have hp1_mem : p.1 ∈ ({q.1, q.2} : Finset ℕ) := himg ▸ Finset.mem_insert_self _ _
    have hp2_mem : p.2 ∈ ({q.1, q.2} : Finset ℕ) :=
      himg ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hq1_mem : q.1 ∈ ({p.1, p.2} : Finset ℕ) := himg.symm ▸ Finset.mem_insert_self _ _
    have hq2_mem : q.2 ∈ ({p.1, p.2} : Finset ℕ) :=
      himg.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp1_mem hp2_mem hq1_mem hq2_mem
    ext <;> omega
  · intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hS_val, hiS⟩
    rcases mem_validSubTwoSets.mp hS_val with ⟨hcard3, hvalid⟩
    have hcard_erase : #(S.erase i) = 2 := by rw [Finset.card_erase_of_mem hiS, hcard3]
    obtain ⟨j, k, hjk, h_erase⟩ := Finset.card_eq_two.mp hcard_erase
    have hj_mem : j ∈ S.erase i := h_erase ▸ Finset.mem_insert_self j _
    have hk_mem : k ∈ S.erase i :=
      h_erase ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k)
    have hji : j ≠ i := Finset.ne_of_mem_erase hj_mem
    have hki : k ≠ i := Finset.ne_of_mem_erase hk_mem
    have hdj_pos : 1 ≤ cycDist i j := by
      by_contra h0; have hd0 : cycDist i j = 0 := by omega
      have hshift := cycShift_cycDist i j; rw [hd0, cycShift_zero] at hshift
      exact hji hshift.symm
    have hdk_pos : 1 ≤ cycDist i k := by
      by_contra h0; have hd0 : cycDist i k = 0 := by omega
      have hshift := cycShift_cycDist i k; rw [hd0, cycShift_zero] at hshift
      exact hki hshift.symm
    have hdj_ne_dk : cycDist i j ≠ cycDist i k := fun h ↦ by
      have h1 := cycShift_cycDist i j; have h2 := cycShift_cycDist i k
      rw [h] at h1; exact hjk (h1.symm.trans h2)
    have hdj_lt : cycDist i j < m := cycDist_lt i j
    have hdk_lt : cycDist i k < m := cycDist_lt i k
    rcases lt_or_gt_of_ne hdj_ne_dk with hlt | hgt
    · have hS_eq :
          ({i, cycShift i (cycDist i j), cycShift i (cycDist i k)} : Finset (Fin m)) = S := by
        rw [cycShift_cycDist, cycShift_cycDist, ← h_erase, Finset.insert_erase hiS]
      exact ⟨(cycDist i j, cycDist i k),
        (isValidSubTwoSet_triple_iff hm i hdj_pos hlt hdk_lt).mp (hS_eq.symm ▸ hvalid), hS_eq⟩
    · have hpair_swap : ({k, j} : Finset (Fin m)) = {j, k} := Finset.pair_comm k j
      have hS_eq :
          ({i, cycShift i (cycDist i k), cycShift i (cycDist i j)} : Finset (Fin m)) = S := by
        rw [cycShift_cycDist, cycShift_cycDist, hpair_swap, ← h_erase, Finset.insert_erase hiS]
      exact ⟨(cycDist i k, cycDist i j),
        (isValidSubTwoSet_triple_iff hm i hdk_pos hgt hdj_lt).mp (hS_eq.symm ▸ hvalid), hS_eq⟩

private def interiorDistancePairs (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (m - 3 * (m / 4) - 1)).biUnion fun y₂ ↦
    (Finset.range y₂).image fun y₁ ↦ (y₁ + (m / 4 + 1), y₂ + (2 * (m / 4) + 1))

private def boundaryDistancePairs1 (m s : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ico (m - s - 1) (m - m / 4)).image fun d₂ ↦ (m / 4, d₂)

private def boundaryDistancePairs2 (m s : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ico (m / 4 + 1) (s + 2)).image fun d₁ ↦ (d₁, d₁ + m / 4)

private def boundaryDistancePairs3 (m s : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.Ico (m - m / 4 - s - 1) (m - 2 * (m / 4))).image fun d₁ ↦ (d₁, m - m / 4)

private lemma card_interiorDistancePairs (m : ℕ) :
    #(interiorDistancePairs m) = Nat.choose (m - 3 * (m / 4) - 1) 2 := by
  set K := m - 3 * (m / 4) - 1
  rw [interiorDistancePairs, Finset.card_biUnion]
  · have hcongr :
        (∑ y₂ ∈ Finset.range K,
          #((Finset.range y₂).image fun y₁ ↦ (y₁ + (m / 4 + 1), y₂ + (2 * (m / 4) + 1)))) =
        ∑ y₂ ∈ Finset.range K, y₂ := by
      refine Finset.sum_congr rfl fun y₂ _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun a b h ↦ by
        have := congrArg Prod.fst h; dsimp at this; omega), Finset.card_range]
    rw [hcongr, Finset.sum_range_id, Nat.choose_two_right]
  · intro y₂ _ z₂ _ hyz
    rw [Function.onFun, Finset.disjoint_left]
    intro p hp₁ hp₂
    rw [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨y₁, _, rfl⟩
    rcases hp₂ with ⟨z₁, _, hEq⟩
    have := congrArg Prod.snd hEq; dsimp at this; omega

private lemma card_validDistancePairs {m s : ℕ} (hm : 13 ≤ m) (hus : m / 4 ≤ s)
    (hst : s < (m - 1) / 3) :
    #(validDistancePairs m s) =
      Nat.choose (m - 3 * (m / 4) - 1) 2 + 3 * (s - m / 4 + 1) := by
  have hEq :
      validDistancePairs m s =
        ((interiorDistancePairs m ∪ boundaryDistancePairs1 m s) ∪ boundaryDistancePairs2 m s) ∪
          boundaryDistancePairs3 m s := by
    ext ⟨d₁, d₂⟩
    simp only [mem_validDistancePairs, Finset.mem_union, interiorDistancePairs, Finset.mem_biUnion,
      Finset.mem_range, Finset.mem_image, Prod.mk.injEq, boundaryDistancePairs1,
      boundaryDistancePairs2, boundaryDistancePairs3, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨⟨hd₁, hd₁_lt⟩, ⟨hd₂, hd₂_lt⟩⟩, hd₁₂, hu1, hu2, hu3, hb1, hb2, hb3⟩
      rcases eq_or_lt_of_le hu1 with h1 | h1
      · left; left; right
        exact ⟨d₂, ⟨by have := hb1 h1.symm; omega, by omega⟩, h1, rfl⟩
      · rcases eq_or_lt_of_le hu2 with h2 | h2
        · left; right
          exact ⟨d₁, ⟨by omega, by have := hb2 h2.symm; omega⟩, rfl, by omega⟩
        · rcases eq_or_lt_of_le hu3 with h3 | h3
          · right
            exact ⟨d₁, ⟨by have := hb3 h3.symm; omega, by omega⟩, rfl, by omega⟩
          · left; left; left
            refine ⟨d₂ - (2 * (m / 4) + 1), by omega, d₁ - (m / 4 + 1), by omega,
              by omega, by omega⟩
    · rintro (((⟨y₂, hy₂, y₁, hy₁, rfl, rfl⟩ | ⟨x, ⟨hx1, hx2⟩, rfl, rfl⟩) |
        ⟨x, ⟨hx1, hx2⟩, rfl, rfl⟩) | ⟨x, ⟨hx1, hx2⟩, rfl, rfl⟩) <;>
        exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, by omega, by omega, by omega,
          by omega, fun _ ↦ by omega, fun _ ↦ by omega, fun _ ↦ by omega⟩
  have hdisj1 : Disjoint (interiorDistancePairs m) (boundaryDistancePairs1 m s) := by
    rw [Finset.disjoint_left]
    intro ⟨d₁, d₂⟩ h1 h2
    simp only [interiorDistancePairs, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image,
      Prod.mk.injEq] at h1
    simp only [boundaryDistancePairs1, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq] at h2
    rcases h1 with ⟨y₂, _, y₁, _, rfl, rfl⟩; rcases h2 with ⟨x, _, h, _⟩; omega
  have hdisj2 :
      Disjoint (interiorDistancePairs m ∪ boundaryDistancePairs1 m s)
        (boundaryDistancePairs2 m s) := by
    rw [Finset.disjoint_left]
    intro ⟨d₁, d₂⟩ h12 h2
    simp only [boundaryDistancePairs2, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq] at h2
    rcases h2 with ⟨x, ⟨hx1, hx2⟩, rfl, rfl⟩
    simp only [Finset.mem_union, interiorDistancePairs, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image, boundaryDistancePairs1, Finset.mem_Ico, Prod.mk.injEq] at h12
    rcases h12 with ⟨y₂, hy₂, y₁, hy₁, h1, h2⟩ | ⟨y, ⟨hy1, hy2⟩, h1, h2⟩ <;> omega
  have hdisj3 :
      Disjoint
        ((interiorDistancePairs m ∪ boundaryDistancePairs1 m s) ∪ boundaryDistancePairs2 m s)
        (boundaryDistancePairs3 m s) := by
    rw [Finset.disjoint_left]
    intro ⟨d₁, d₂⟩ h123 h3
    simp only [boundaryDistancePairs3, Finset.mem_image, Finset.mem_Ico, Prod.mk.injEq] at h3
    rcases h3 with ⟨x, ⟨hx1, hx2⟩, rfl, rfl⟩
    simp only [Finset.mem_union, interiorDistancePairs, Finset.mem_biUnion, Finset.mem_range,
      Finset.mem_image, boundaryDistancePairs1, boundaryDistancePairs2, Finset.mem_Ico,
      Prod.mk.injEq] at h123
    rcases h123 with (⟨y₂, hy₂, y₁, hy₁, h1, h2⟩ | ⟨y, ⟨hy1, hy2⟩, h1, h2⟩) |
      ⟨y, ⟨hy1, hy2⟩, h1, h2⟩ <;> omega
  have hcard1 : #(boundaryDistancePairs1 m s) = s - m / 4 + 1 := by
    rw [boundaryDistancePairs1, Finset.card_image_of_injective _ (fun a b h ↦
      congrArg Prod.snd h), Nat.card_Ico]; omega
  have hcard2 : #(boundaryDistancePairs2 m s) = s - m / 4 + 1 := by
    rw [boundaryDistancePairs2, Finset.card_image_of_injective _ (fun a b h ↦
      congrArg Prod.fst h), Nat.card_Ico]; omega
  have hcard3 : #(boundaryDistancePairs3 m s) = s - m / 4 + 1 := by
    rw [boundaryDistancePairs3, Finset.card_image_of_injective _ (fun a b h ↦
      congrArg Prod.fst h), Nat.card_Ico]; omega
  rw [hEq, Finset.card_union_of_disjoint hdisj3, Finset.card_union_of_disjoint hdisj2,
    Finset.card_union_of_disjoint hdisj1, card_interiorDistancePairs, hcard1, hcard2, hcard3]
  omega

/-- Double-counting identity
$3 |\mathcal{F}_3| = m \bigl(\binom{m - 3u - 1}{2} + 3(s - u + 1)\bigr)$
for valid $3$-element subsets ($u = \lfloor m / 4 \rfloor$). -/
theorem three_mul_card_validSubTwoSets_three {m s : ℕ} (hm : 13 ≤ m) (hus : m / 4 ≤ s)
    (hst : s < (m - 1) / 3) :
    3 * #(validSubTwoSets m s 3) =
      m * (Nat.choose (m - 3 * (m / 4) - 1) 2 + 3 * (s - m / 4 + 1)) := by
  rw [mul_card_eq_sum_fiber (fun S hS ↦ (mem_validSubTwoSets.mp hS).1)]
  simp_rw [card_validSubTwoSets_three_fiber hm, card_validDistancePairs hm hus hst,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- **Section VI Appendix, Case 3**:
$N_3 = m \bigl(\binom{m - 3u - 1}{2} + 3(s - u + 1)\bigr) / 3$. -/
theorem card_nonDefiningSetOfCard_three {q m s : ℕ} (hq : 2 ≤ q) (hm : 13 ≤ m)
    (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) :
    #(nonDefiningSetOfCard q m s 3) =
      m * (Nat.choose (m - 3 * (m / 4) - 1) 2 + 3 * (s - m / 4 + 1)) / 3 := by
  rw [card_nonDefiningSetOfCard_eq_card_validSubTwoSets hq hm hus hst (by decide) le_rfl]
  have h := three_mul_card_validSubTwoSets_three hm hus hst
  omega

/-! ### 4. Equation (2) and Table 1 -/

/-- Closed-form dimension formula from **Equation (2)**:
$$\dim(\mathcal{C}_{(q,m,\delta)}) = 1 + m + \frac{m(m - 2u + 1)}{2}
  + \frac{m}{3}\left(\binom{m - 3u - 1}{2} + 3(s - u + 1)\right)$$
where $u = \lfloor m / 4 \rfloor$. -/
@[expose]
def bchCounterexampleDimFormula (m s : ℕ) : ℕ :=
  1 + m + m * (m - 2 * (m / 4) + 1) / 2 +
    m * (Nat.choose (m - 3 * (m / 4) - 1) 2 + 3 * (s - m / 4 + 1)) / 3

/-- Definitional expansion of `bchCounterexampleDimFormula`. -/
theorem bchCounterexampleDimFormula_def (m s : ℕ) :
    bchCounterexampleDimFormula m s =
      1 + m + m * (m - 2 * (m / 4) + 1) / 2 +
        m * (Nat.choose (m - 3 * (m / 4) - 1) 2 + 3 * (s - m / 4 + 1)) / 3 := by
  rfl

/-- **Equation (2)** (proved in Section VI Appendix):
The dimension of the counterexample BCH code $\mathcal{C}_{(q,m,\delta)}$ is given by
`bchCounterexampleDimFormula m s`. -/
theorem finrank_bchCode_mainDelta {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E]
    {m s : ℕ} (hm : 13 ≤ m) (hus : m / 4 ≤ s) (hst : s < (m - 1) / 3) {β : E}
    (hβ : IsPrimitiveRoot β (Fintype.card F ^ m - 1)) :
    Module.finrank F (bchCode F m β (mainDelta (Fintype.card F) m s)) =
      bchCounterexampleDimFormula m s := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [finrank_bchCode_mainDelta_eq_one_add_card hm hus hst hβ,
    card_nonDefiningSet_eq_sum hq hm hus hst,
    card_nonDefiningSetOfCard_one hq hm hus hst,
    card_nonDefiningSetOfCard_two hq hm hus hst,
    card_nonDefiningSetOfCard_three hq hm hus hst,
    bchCounterexampleDimFormula_def]
  omega

/-- **Table 1, Row 1 ($m = 13, s = 3$)**:
For any binary field $F$ ($|F| = 2$) and primitive $(2^{13} - 1)$-st root of unity $\beta \in E$,
$n = 8191$, $\dim(\mathcal{C}_{(2,13,\delta)}) = 92$, $d_B(\mathcal{C}_{(2,13,\delta)}) = 3575$,
$d(\mathcal{C}_{(2,13,\delta)}) = 3583$, and $d - d_B = 8$. -/
theorem table1_row_13 {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Algebra F E]
    (hF : Fintype.card F = 2) {β : E} (hβ : IsPrimitiveRoot β (Fintype.card F ^ 13 - 1)) :
    Fintype.card F ^ 13 - 1 = 8191 ∧
    Module.finrank F (bchCode F 13 β (mainDelta (Fintype.card F) 13 3)) = 92 ∧
    boseDistance F 13 β (mainDelta (Fintype.card F) 13 3) = 3575 ∧
    (bchCode F 13 β (mainDelta (Fintype.card F) 13 3) :
      Set (Fin (Fintype.card F ^ 13 - 1) → F)).hammingMinDist = 3583 ∧
    (bchCode F 13 β (mainDelta (Fintype.card F) 13 3) :
      Set (Fin (Fintype.card F ^ 13 - 1) → F)).hammingMinDist -
      boseDistance F 13 β (mainDelta (Fintype.card F) 13 3) = 8 := by
  have hd : (bchCode F 13 β (mainDelta (Fintype.card F) 13 3) :
      Set (Fin (Fintype.card F ^ 13 - 1) → F)).hammingMinDist = 3583 := by
    rw [hammingMinDist_bchCode_mainDelta_of_card_eq_two hF (by decide) (by decide) (by decide) hβ,
      hF]; decide
  have hdB : boseDistance F 13 β (mainDelta (Fintype.card F) 13 3) = 3575 := by
    rw [boseDistance_mainDelta (by decide) (by decide) (by decide) hβ, hF]; decide
  refine ⟨by rw [hF]; decide, ?_, hdB, hd, by rw [hd, hdB]⟩
  rw [finrank_bchCode_mainDelta (by decide) (by decide) (by decide) hβ]; decide

/-- **Table 1, Row 2 ($m = 14, s = 3$)**:
For any binary field $F$ ($|F| = 2$) and primitive $(2^{14} - 1)$-st root of unity $\beta \in E$,
$n = 16383$, $\dim(\mathcal{C}_{(2,14,\delta)}) = 120$, $d_B(\mathcal{C}_{(2,14,\delta)}) = 7159$,
$d(\mathcal{C}_{(2,14,\delta)}) = 7167$, and $d - d_B = 8$. -/
theorem table1_row_14 {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Algebra F E]
    (hF : Fintype.card F = 2) {β : E} (hβ : IsPrimitiveRoot β (Fintype.card F ^ 14 - 1)) :
    Fintype.card F ^ 14 - 1 = 16383 ∧
    Module.finrank F (bchCode F 14 β (mainDelta (Fintype.card F) 14 3)) = 120 ∧
    boseDistance F 14 β (mainDelta (Fintype.card F) 14 3) = 7159 ∧
    (bchCode F 14 β (mainDelta (Fintype.card F) 14 3) :
      Set (Fin (Fintype.card F ^ 14 - 1) → F)).hammingMinDist = 7167 ∧
    (bchCode F 14 β (mainDelta (Fintype.card F) 14 3) :
      Set (Fin (Fintype.card F ^ 14 - 1) → F)).hammingMinDist -
      boseDistance F 14 β (mainDelta (Fintype.card F) 14 3) = 8 := by
  have hd : (bchCode F 14 β (mainDelta (Fintype.card F) 14 3) :
      Set (Fin (Fintype.card F ^ 14 - 1) → F)).hammingMinDist = 7167 := by
    rw [hammingMinDist_bchCode_mainDelta_of_card_eq_two hF (by decide) (by decide) (by decide) hβ,
      hF]; decide
  have hdB : boseDistance F 14 β (mainDelta (Fintype.card F) 14 3) = 7159 := by
    rw [boseDistance_mainDelta (by decide) (by decide) (by decide) hβ, hF]; decide
  refine ⟨by rw [hF]; decide, ?_, hdB, hd, by rw [hd, hdB]⟩
  rw [finrank_bchCode_mainDelta (by decide) (by decide) (by decide) hβ]; decide

/-- **Table 1, Row 3 ($m = 15, s = 3$)**:
For any binary field $F$ ($|F| = 2$) and primitive $(2^{15} - 1)$-st root of unity $\beta \in E$,
$n = 32767$, $\dim(\mathcal{C}_{(2,15,\delta)}) = 156$, $d_B(\mathcal{C}_{(2,15,\delta)}) = 14327$,
$d(\mathcal{C}_{(2,15,\delta)}) = 14335$, and $d - d_B = 8$. -/
theorem table1_row_15 {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Algebra F E]
    (hF : Fintype.card F = 2) {β : E} (hβ : IsPrimitiveRoot β (Fintype.card F ^ 15 - 1)) :
    Fintype.card F ^ 15 - 1 = 32767 ∧
    Module.finrank F (bchCode F 15 β (mainDelta (Fintype.card F) 15 3)) = 156 ∧
    boseDistance F 15 β (mainDelta (Fintype.card F) 15 3) = 14327 ∧
    (bchCode F 15 β (mainDelta (Fintype.card F) 15 3) :
      Set (Fin (Fintype.card F ^ 15 - 1) → F)).hammingMinDist = 14335 ∧
    (bchCode F 15 β (mainDelta (Fintype.card F) 15 3) :
      Set (Fin (Fintype.card F ^ 15 - 1) → F)).hammingMinDist -
      boseDistance F 15 β (mainDelta (Fintype.card F) 15 3) = 8 := by
  have hd : (bchCode F 15 β (mainDelta (Fintype.card F) 15 3) :
      Set (Fin (Fintype.card F ^ 15 - 1) → F)).hammingMinDist = 14335 := by
    rw [hammingMinDist_bchCode_mainDelta_of_card_eq_two hF (by decide) (by decide) (by decide) hβ,
      hF]; decide
  have hdB : boseDistance F 15 β (mainDelta (Fintype.card F) 15 3) = 14327 := by
    rw [boseDistance_mainDelta (by decide) (by decide) (by decide) hβ, hF]; decide
  refine ⟨by rw [hF]; decide, ?_, hdB, hd, by rw [hd, hdB]⟩
  rw [finrank_bchCode_mainDelta (by decide) (by decide) (by decide) hβ]; decide

/-- **Table 1, Row 4 ($m = 16, s = 4$)**:
For any binary field $F$ ($|F| = 2$) and primitive $(2^{16} - 1)$-st root of unity $\beta \in E$,
$n = 65535$, $\dim(\mathcal{C}_{(2,16,\delta)}) = 121$, $d_B(\mathcal{C}_{(2,16,\delta)}) = 30703$,
$d(\mathcal{C}_{(2,16,\delta)}) = 30719$, and $d - d_B = 16$. -/
theorem table1_row_16 {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Algebra F E]
    (hF : Fintype.card F = 2) {β : E} (hβ : IsPrimitiveRoot β (Fintype.card F ^ 16 - 1)) :
    Fintype.card F ^ 16 - 1 = 65535 ∧
    Module.finrank F (bchCode F 16 β (mainDelta (Fintype.card F) 16 4)) = 121 ∧
    boseDistance F 16 β (mainDelta (Fintype.card F) 16 4) = 30703 ∧
    (bchCode F 16 β (mainDelta (Fintype.card F) 16 4) :
      Set (Fin (Fintype.card F ^ 16 - 1) → F)).hammingMinDist = 30719 ∧
    (bchCode F 16 β (mainDelta (Fintype.card F) 16 4) :
      Set (Fin (Fintype.card F ^ 16 - 1) → F)).hammingMinDist -
      boseDistance F 16 β (mainDelta (Fintype.card F) 16 4) = 16 := by
  have hd : (bchCode F 16 β (mainDelta (Fintype.card F) 16 4) :
      Set (Fin (Fintype.card F ^ 16 - 1) → F)).hammingMinDist = 30719 := by
    rw [hammingMinDist_bchCode_mainDelta_of_card_eq_two hF (by decide) (by decide) (by decide) hβ,
      hF]; decide
  have hdB : boseDistance F 16 β (mainDelta (Fintype.card F) 16 4) = 30703 := by
    rw [boseDistance_mainDelta (by decide) (by decide) (by decide) hβ, hF]; decide
  refine ⟨by rw [hF]; decide, ?_, hdB, hd, by rw [hd, hdB]⟩
  rw [finrank_bchCode_mainDelta (by decide) (by decide) (by decide) hβ]; decide

/-- **Table 1, Row 5 ($m = 17, s = 4$)**:
For any binary field $F$ ($|F| = 2$) and primitive $(2^{17} - 1)$-st root of unity $\beta \in E$,
$n = 131071$, $\dim(\mathcal{C}_{(2,17,\delta)}) = 154$, $d_B(\mathcal{C}_{(2,17,\delta)}) = 61423$,
$d(\mathcal{C}_{(2,17,\delta)}) = 61439$, and $d - d_B = 16$. -/
theorem table1_row_17 {F E : Type*} [Field F] [Fintype F] [DecidableEq F] [Field E] [Algebra F E]
    (hF : Fintype.card F = 2) {β : E} (hβ : IsPrimitiveRoot β (Fintype.card F ^ 17 - 1)) :
    Fintype.card F ^ 17 - 1 = 131071 ∧
    Module.finrank F (bchCode F 17 β (mainDelta (Fintype.card F) 17 4)) = 154 ∧
    boseDistance F 17 β (mainDelta (Fintype.card F) 17 4) = 61423 ∧
    (bchCode F 17 β (mainDelta (Fintype.card F) 17 4) :
      Set (Fin (Fintype.card F ^ 17 - 1) → F)).hammingMinDist = 61439 ∧
    (bchCode F 17 β (mainDelta (Fintype.card F) 17 4) :
      Set (Fin (Fintype.card F ^ 17 - 1) → F)).hammingMinDist -
      boseDistance F 17 β (mainDelta (Fintype.card F) 17 4) = 16 := by
  have hd : (bchCode F 17 β (mainDelta (Fintype.card F) 17 4) :
      Set (Fin (Fintype.card F ^ 17 - 1) → F)).hammingMinDist = 61439 := by
    rw [hammingMinDist_bchCode_mainDelta_of_card_eq_two hF (by decide) (by decide) (by decide) hβ,
      hF]; decide
  have hdB : boseDistance F 17 β (mainDelta (Fintype.card F) 17 4) = 61423 := by
    rw [boseDistance_mainDelta (by decide) (by decide) (by decide) hβ, hF]; decide
  refine ⟨by rw [hF]; decide, ?_, hdB, hd, by rw [hd, hdB]⟩
  rw [finrank_bchCode_mainDelta (by decide) (by decide) (by decide) hβ]; decide

/-- Concrete intended-domain existence witness over $\mathbb{F}_2 = \mathrm{ZMod}\ 2$ for the
smallest binary counterexample BCH code in Table 1 ($m = 13$, $n = 8191$, $\dim = 92$,
$d_B = 3575$, $d = 3583$, $d - d_B = 8$). -/
theorem exists_zmod2_table1_row_13 :
    ∃ (E : Type) (_ : Field E) (_ : Algebra (ZMod 2) E) (β : E),
      IsPrimitiveRoot β (Fintype.card (ZMod 2) ^ 13 - 1) ∧
      Module.finrank (ZMod 2) (bchCode (ZMod 2) 13 β 3575) = 92 ∧
      boseDistance (ZMod 2) 13 β 3575 = 3575 ∧
      (bchCode (ZMod 2) 13 β 3575 :
        Set (Fin (Fintype.card (ZMod 2) ^ 13 - 1) → ZMod 2)).hammingMinDist = 3583 := by
  obtain ⟨E, hFE, hAE, β, hβ⟩ := exists_isPrimitiveRoot_pow_sub_one (ZMod 2) (m := 13) (by decide)
  let _ : Field E := hFE; let _ : Algebra (ZMod 2) E := hAE
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hrow := table1_row_13 (F := ZMod 2) hcard hβ
  have hδ : mainDelta (Fintype.card (ZMod 2)) 13 3 = 3575 := by rw [hcard]; decide
  rw [hδ] at hrow
  exact ⟨E, hFE, hAE, β, hβ, hrow.2.1, hrow.2.2.1, hrow.2.2.2.1⟩

end Papers.arxiv_2607_28741
