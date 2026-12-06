module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Lau, Ken Ono, "Modularity of Point
   Counts for the Curves $X^a=Y^b$: New Rogers--Ramanujan Identities", arXiv:2608.05480,
   https://arxiv.org/abs/2608.05480. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2608_05480.MultitableauFiber

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cross-Block Inversions and Left-Hand Supernomial Identity

This module formalizes the remaining part of §3.3 of Kenny Lau and Ken Ono, *"Modularity of Point
Counts for the Curves $X^a = Y^b$: New Rogers–Ramanujan Identities"* (`arXiv:2608.05480v1`) under
standard Lean axioms: cross-block inversions $C^-, C^+$, exponent identities
`\eqref{eq:inv-Eminus}`–`\eqref{eq:inv-Eplus}`, Proposition 3.6 (`\label{prop:left-supernomial}`),
and Remark 3.7 (`\label{rem:normalizer}`).
-/

public section

namespace Papers.arxiv_2608_05480

open scoped Polynomial

/-! ### §3.3 Cross-block inversions $C^-, C^+$, Proposition 3.6, and Remark 3.7 -/

private theorem sum_filter_ne_zero (t : Multiset ℕ) : (t.filter (· ≠ 0)).sum = t.sum := by
  induction t using Multiset.induction_on with
  | empty => simp
  | cons a t ih => by_cases ha : a = 0 <;> simp [ha, ih]

private theorem schillingInv_append {m n : ℕ} (L₁ : Fin m → ℕ) (L₂ : Fin n → ℕ)
    (u₁ : Fin m → ℕ) (u₂ : Fin n → ℕ) :
    SymmetricFunction.schillingInv (Fin.append L₁ L₂) (Fin.append u₁ u₂) =
      SymmetricFunction.schillingInv L₁ u₁ +
        SymmetricFunction.schillingInv L₂ u₂ +
        ∑ i : Fin m, ∑ j : Fin n,
          SymmetricFunction.schillingPairInv (L₁ i) (L₂ j) (u₁ i) (u₂ j) := by
  rw [SymmetricFunction.schillingInv_def, Fin.sum_univ_add]; simp_rw [Fin.sum_univ_add]
  have h11 : (∑ i : Fin m, ∑ i' : Fin m,
      if Fin.castAdd n i < Fin.castAdd n i' then
        SymmetricFunction.schillingPairInv (Fin.append L₁ L₂ (Fin.castAdd n i))
          (Fin.append L₁ L₂ (Fin.castAdd n i')) (Fin.append u₁ u₂ (Fin.castAdd n i))
          (Fin.append u₁ u₂ (Fin.castAdd n i')) else 0) =
      SymmetricFunction.schillingInv L₁ u₁ := by
    rw [SymmetricFunction.schillingInv_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
    rw [Fin.append_left, Fin.append_left, Fin.append_left, Fin.append_left]
    refine ite_congr (propext ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [Fin.lt_def, Fin.lt_def]; simp only [Fin.val_castAdd]
  have h12 : (∑ i : Fin m, ∑ j : Fin n,
      if Fin.castAdd n i < Fin.natAdd m j then
        SymmetricFunction.schillingPairInv (Fin.append L₁ L₂ (Fin.castAdd n i))
          (Fin.append L₁ L₂ (Fin.natAdd m j)) (Fin.append u₁ u₂ (Fin.castAdd n i))
          (Fin.append u₁ u₂ (Fin.natAdd m j)) else 0) =
      ∑ i : Fin m, ∑ j : Fin n,
        SymmetricFunction.schillingPairInv (L₁ i) (L₂ j) (u₁ i) (u₂ j) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      have hlt : Fin.castAdd n i < Fin.natAdd m j := by rw [Fin.lt_def]; simp; omega
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt h,
        Fin.append_left, Fin.append_right, Fin.append_left, Fin.append_right]
  have h21 : (∑ j : Fin n, ∑ i : Fin m,
      if Fin.natAdd m j < Fin.castAdd n i then
        SymmetricFunction.schillingPairInv (Fin.append L₁ L₂ (Fin.natAdd m j))
          (Fin.append L₁ L₂ (Fin.castAdd n i)) (Fin.append u₁ u₂ (Fin.natAdd m j))
          (Fin.append u₁ u₂ (Fin.castAdd n i)) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun i _ ↦ by
      have hnot : ¬ Fin.natAdd m j < Fin.castAdd n i := by rw [Fin.lt_def]; simp; omega
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
  have h22 : (∑ j : Fin n, ∑ j' : Fin n,
      if Fin.natAdd m j < Fin.natAdd m j' then
        SymmetricFunction.schillingPairInv (Fin.append L₁ L₂ (Fin.natAdd m j))
          (Fin.append L₁ L₂ (Fin.natAdd m j')) (Fin.append u₁ u₂ (Fin.natAdd m j))
          (Fin.append u₁ u₂ (Fin.natAdd m j')) else 0) =
      SymmetricFunction.schillingInv L₂ u₂ := by
    rw [SymmetricFunction.schillingInv_def]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
    rw [Fin.append_right, Fin.append_right, Fin.append_right, Fin.append_right]
    refine ite_congr (propext ?_) (fun _ ↦ rfl) (fun _ ↦ rfl)
    rw [Fin.lt_def, Fin.lt_def]; simp only [Fin.val_natAdd, Nat.add_lt_add_iff_left]
  simp only [Finset.sum_add_distrib, h11, h12, h21, h22]; omega

private theorem schillingPairInv_eq_sum_levels {ℓ L₁ L₂ u₁ u₂ : ℕ} (hL₁ : L₁ ≤ ℓ) (hL₂ : L₂ ≤ ℓ)
    (hu₁ : u₁ ≤ L₁) (hu₂ : u₂ ≤ L₂) :
    SymmetricFunction.schillingPairInv L₁ L₂ u₁ u₂ =
      ∑ i : Fin ℓ,
        ((if (i : ℕ) + 1 ≤ L₁ ∧ ¬ (i : ℕ) + 1 ≤ u₁ then 1 else 0) *
            (if (i : ℕ) + 1 ≤ u₂ then 1 else 0) +
          (if (i : ℕ) + 2 ≤ u₁ then 1 else 0) *
            (if (i : ℕ) + 1 ≤ L₂ ∧ ¬ (i : ℕ) + 1 ≤ u₂ then 1 else 0)) := by
  rw [Finset.sum_add_distrib]
  have h1 : (∑ i : Fin ℓ, (if (i : ℕ) + 1 ≤ L₁ ∧ ¬ (i : ℕ) + 1 ≤ u₁ then 1 else 0) *
        (if (i : ℕ) + 1 ≤ u₂ then 1 else 0)) = (Finset.Ico u₁ (min L₁ u₂)).card := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (if k + 1 ≤ L₁ ∧ ¬ k + 1 ≤ u₁ then 1 else 0) *
        (if k + 1 ≤ u₂ then 1 else 0)) ℓ]
    simp_rw [show ∀ k : ℕ, (if k + 1 ≤ L₁ ∧ ¬ k + 1 ≤ u₁ then 1 else 0) *
        (if k + 1 ≤ u₂ then 1 else 0) = if k ∈ Finset.Ico u₁ (min L₁ u₂) then 1 else 0 from
      fun k ↦ by simp only [Finset.mem_Ico]; split_ifs <;> omega]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  have h2 : (∑ i : Fin ℓ, (if (i : ℕ) + 2 ≤ u₁ then 1 else 0) *
        (if (i : ℕ) + 1 ≤ L₂ ∧ ¬ (i : ℕ) + 1 ≤ u₂ then 1 else 0)) =
      (Finset.Ico u₂ (min (u₁ - 1) L₂)).card := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (if k + 2 ≤ u₁ then 1 else 0) *
        (if k + 1 ≤ L₂ ∧ ¬ k + 1 ≤ u₂ then 1 else 0)) ℓ]
    simp_rw [show ∀ k : ℕ, (if k + 2 ≤ u₁ then 1 else 0) *
        (if k + 1 ≤ L₂ ∧ ¬ k + 1 ≤ u₂ then 1 else 0) =
          if k ∈ Finset.Ico u₂ (min (u₁ - 1) L₂) then 1 else 0 from
      fun k ↦ by simp only [Finset.mem_Ico]; split_ifs <;> omega]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
    congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [h1, h2, Nat.card_Ico, Nat.card_Ico, SymmetricFunction.schillingPairInv_def]
  split_ifs <;> omega

private theorem sum_indicator_diff {m : ℕ} {L u : Fin m → ℕ} (hu : ∀ p, u p ≤ L p) (k : ℕ) :
    (∑ p : Fin m, if k ≤ L p ∧ ¬ k ≤ u p then (1 : ℕ) else 0) =
      (Finset.univ.filter fun p ↦ k ≤ L p).card -
        (Finset.univ.filter fun p ↦ k ≤ u p).card := by
  simp_rw [← Finset.card_filter]
  have hsub : (Finset.univ.filter fun p ↦ k ≤ u p) ⊆ Finset.univ.filter fun p ↦ k ≤ L p :=
    fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.trans (hu p)⟩
  rw [← Finset.card_sdiff_of_subset hsub]; congr 1; ext p; simp [Finset.mem_sdiff]

private theorem sum_sum_sum_comm {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α → β → γ → ℕ) :
    (∑ a : α, ∑ b : β, ∑ c : γ, f a b c) = ∑ c : γ, ∑ a : α, ∑ b : β, f a b c :=
  (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm

/-- **Cross-block inversions $C^-$ (`\eqref{eq:cross-minus}`, `main.tex:1349–1352`)**. -/
theorem crossInv_minus {ℓ s : ℕ} {r : Fin ℓ → ℕ} (hr : Antitone r)
    {ua : Fin s → ℕ} (hua : ∀ p, ua p ≤ ℓ)
    {uz : Fin (numBetaRows r) → ℕ} (huz : ∀ p, uz p ≤ betaBlockLen r p) :
    (∑ p₁ : Fin (numBetaRows r), ∑ p₂ : Fin s,
      SymmetricFunction.schillingPairInv (betaBlockLen r p₁) ℓ (uz p₁) (ua p₂)) =
      ∑ i : Fin ℓ,
        ((r i - levelCountBeta uz i) * levelCountS ℓ ua i +
          (if h : (i : ℕ) + 1 < ℓ then levelCountBeta uz ⟨(i : ℕ) + 1, h⟩ else 0) *
            (s - levelCountS ℓ ua i)) := by
  simp_rw [fun p₁ p₂ ↦ schillingPairInv_eq_sum_levels (betaBlockLen_bounds r p₁).2 le_rfl
    (huz p₁) (hua p₂)]
  rw [sum_sum_sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul_sum]
  rw [sum_indicator_diff huz ((i : ℕ) + 1), card_ge_betaBlockLen hr i, levelCountBeta_apply,
    sum_indicator_diff hua ((i : ℕ) + 1), ← Finset.card_filter, levelCountS_apply,
    Finset.filter_true_of_mem fun _ _ ↦ Nat.succ_le_of_lt i.isLt, Finset.card_univ,
    Fintype.card_fin]
  congr 2; rw [← Finset.card_filter]; split_ifs with hlt
  · exact (levelCountBeta_apply uz ⟨(i : ℕ) + 1, hlt⟩).symm
  · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ ↦ by
      have := (huz p).trans (betaBlockLen_bounds r p).2; omega)

/-- **Cross-block inversions $C^+$ (`main.tex:1376–1377`)**. -/
theorem crossInv_plus {ℓ s : ℕ} {r : Fin ℓ → ℕ} (hr : Antitone r)
    {ua : Fin s → ℕ} (hua : ∀ p, ua p ≤ ℓ)
    {uz : Fin (numBetaRows r) → ℕ} (huz : ∀ p, uz p ≤ betaBlockLen r p) :
    (∑ p₁ : Fin s, ∑ p₂ : Fin (numBetaRows r),
      SymmetricFunction.schillingPairInv ℓ (betaBlockLen r p₂) (ua p₁) (uz p₂)) =
      ∑ i : Fin ℓ,
        ((s - levelCountS ℓ ua i) * levelCountBeta uz i +
          (if h : (i : ℕ) + 1 < ℓ then levelCountS ℓ ua ⟨(i : ℕ) + 1, h⟩ else 0) *
            (r i - levelCountBeta uz i)) := by
  simp_rw [fun p₁ p₂ ↦ schillingPairInv_eq_sum_levels le_rfl (betaBlockLen_bounds r p₂).2
    (hua p₁) (huz p₂)]
  rw [sum_sum_sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [Finset.sum_add_distrib, ← Finset.sum_mul_sum]
  rw [sum_indicator_diff hua ((i : ℕ) + 1), sum_indicator_diff huz ((i : ℕ) + 1),
    card_ge_betaBlockLen hr i, ← Finset.card_filter, levelCountBeta_apply, levelCountS_apply,
    Finset.filter_true_of_mem fun _ _ ↦ Nat.succ_le_of_lt i.isLt, Finset.card_univ,
    Fintype.card_fin]
  congr 2; rw [← Finset.card_filter]; split_ifs with hlt
  · exact (levelCountS_apply ℓ ua ⟨(i : ℕ) + 1, hlt⟩).symm
  · exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun p _ ↦ by
      have := hua p; omega)

/-- **Minus exponent identity `\eqref{eq:inv-Eminus}`** (`main.tex:1365–1370`). -/
theorem sub_schillingInv_twoBlockMinus_eq_expMinus {ℓ s : ℕ} {r : Fin ℓ → ℕ} (hr : Antitone r)
    {ua : Fin s → ℕ} (hua : ∀ p, ua p ≤ ℓ)
    {uz : Fin (numBetaRows r) → ℕ} (huz : ∀ p, uz p ≤ betaBlockLen r p) :
    (s : ℤ) * (((∑ p : Fin (numBetaRows r + s), Fin.append uz ua p) : ℕ) : ℤ) -
        (SymmetricFunction.schillingInv (twoBlockLengthsMinus r s) (Fin.append uz ua) : ℤ) =
      ((statJa ℓ ua + statJz r uz : ℕ) : ℤ) +
        expMinus (fun i ↦ (r i : ℤ)) (s : ℤ)
          (fun i ↦ (levelCountS ℓ ua i : ℤ)) (fun i ↦ (levelCountBeta uz i : ℤ)) := by
  rcases admissibleAZ_and_sum_levelCounts hr hua huz with ⟨hadm, hM⟩
  have ha_le (i : Fin ℓ) : levelCountS ℓ ua i ≤ s := by
    rw [levelCountS_apply]; exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin s)
  have hz_le (i : Fin ℓ) : levelCountBeta uz i ≤ r i := ((admissibleAZ_iff.mp hadm).2 i).2
  have hsum : (∑ p : Fin (numBetaRows r + s), Fin.append uz ua p) =
      ∑ i : Fin ℓ, (levelCountS ℓ ua i + levelCountBeta uz i) := by
    rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]; rw [add_comm, hM]
  rw [hsum, twoBlockLengthsMinus_def, schillingInv_append, crossInv_minus hr hua huz]
  have hJa := internal_inv_add_statJa hua; have hJz := internal_inv_add_statJz hr huz
  have htot : SymmetricFunction.schillingInv (betaBlockLen r) uz +
      SymmetricFunction.schillingInv (fun _ : Fin s ↦ ℓ) ua +
      (∑ i : Fin ℓ, ((r i - levelCountBeta uz i) * levelCountS ℓ ua i +
          (if h : (i : ℕ) + 1 < ℓ then levelCountBeta uz ⟨(i : ℕ) + 1, h⟩ else 0) *
            (s - levelCountS ℓ ua i))) + (statJa ℓ ua + statJz r uz) =
      ∑ i : Fin ℓ, (levelCountS ℓ ua i * (s - levelCountS ℓ ua i) +
          levelCountBeta uz i * (r i - levelCountBeta uz i) +
          (r i - levelCountBeta uz i) * levelCountS ℓ ua i +
          (if h : (i : ℕ) + 1 < ℓ then levelCountBeta uz ⟨(i : ℕ) + 1, h⟩ else 0) *
            (s - levelCountS ℓ ua i)) := by
    simp only [Finset.sum_add_distrib]; omega
  have htotZ := congrArg (Nat.cast (R := ℤ)) htot
  push_cast at htotZ ⊢
  have hsub_a : ∀ i : Fin ℓ, ((s - levelCountS ℓ ua i : ℕ) : ℤ) = (s : ℤ) - levelCountS ℓ ua i :=
    fun i ↦ Nat.cast_sub (ha_le i)
  have hsub_z : ∀ i : Fin ℓ, ((r i - levelCountBeta uz i : ℕ) : ℤ) =
      (r i : ℤ) - levelCountBeta uz i := fun i ↦ Nat.cast_sub (hz_le i)
  simp only [hsub_a, hsub_z] at htotZ ⊢
  have hshift : (∑ i : Fin ℓ,
        (((if h : (i : ℕ) + 1 < ℓ then levelCountBeta uz ⟨(i : ℕ) + 1, h⟩ else 0) : ℕ) : ℤ) *
          ((s : ℤ) - (levelCountS ℓ ua i : ℤ))) =
      ∑ j : Fin ℓ, (levelCountBeta uz j : ℤ) *
          ((s : ℤ) - extAPrev (s : ℤ) (fun t ↦ (levelCountS ℓ ua t : ℤ)) j) := by
    cases ℓ with
    | zero => simp
    | succ m =>
      rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ,
        extAPrev_zero _ _ rfl, sub_self, mul_zero, zero_add]
      simp only [Fin.val_last, lt_irrefl, ↓reduceDIte, Nat.cast_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hklt : (k.castSucc : ℕ) + 1 < m + 1 := by
        simp only [Fin.val_castSucc]; exact Nat.succ_lt_succ k.isLt
      rw [extAPrev_of_ne_zero _ _ (by simp), dite_eq_left_of_eq_true (eq_true hklt)]; rfl
  have hZ : (s : ℤ) * (∑ i : Fin ℓ, ((levelCountS ℓ ua i : ℤ) + levelCountBeta uz i)) -
      (∑ i : Fin ℓ, ((levelCountS ℓ ua i : ℤ) * ((s : ℤ) - levelCountS ℓ ua i) +
          (levelCountBeta uz i : ℤ) * ((r i : ℤ) - levelCountBeta uz i) +
          ((r i : ℤ) - levelCountBeta uz i) * levelCountS ℓ ua i +
          (((if h : (i : ℕ) + 1 < ℓ then levelCountBeta uz ⟨(i : ℕ) + 1, h⟩ else 0) : ℕ) : ℤ) *
            ((s : ℤ) - levelCountS ℓ ua i))) =
      expMinus (fun i ↦ (r i : ℤ)) (s : ℤ)
        (fun i ↦ (levelCountS ℓ ua i : ℤ)) (fun i ↦ (levelCountBeta uz i : ℤ)) := by
    rw [expMinus_def, Finset.mul_sum]; simp_rw [Finset.sum_add_distrib]
    rw [hshift]; simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- **Plus exponent identity `\eqref{eq:inv-Eplus}`** (`main.tex:1384–1386`). -/
theorem sub_schillingInv_twoBlockPlus_eq_expPlus {ℓ s : ℕ} {r : Fin ℓ → ℕ} (hr : Antitone r)
    {ua : Fin s → ℕ} (hua : ∀ p, ua p ≤ ℓ)
    {uz : Fin (numBetaRows r) → ℕ} (huz : ∀ p, uz p ≤ betaBlockLen r p) :
    (s : ℤ) * (((∑ p : Fin (s + numBetaRows r), Fin.append ua uz p) : ℕ) : ℤ) -
        (SymmetricFunction.schillingInv (twoBlockLengthsPlus r s) (Fin.append ua uz) : ℤ) =
      ((statJa ℓ ua + statJz r uz : ℕ) : ℤ) +
        expPlus (fun i ↦ (r i : ℤ))
          (fun i ↦ (levelCountS ℓ ua i : ℤ)) (fun i ↦ (levelCountBeta uz i : ℤ)) := by
  rcases admissibleAZ_and_sum_levelCounts hr hua huz with ⟨hadm, hM⟩
  have ha_le (i : Fin ℓ) : levelCountS ℓ ua i ≤ s := by
    rw [levelCountS_apply]; exact (Finset.card_filter_le _ _).trans_eq (Fintype.card_fin s)
  have hz_le (i : Fin ℓ) : levelCountBeta uz i ≤ r i := ((admissibleAZ_iff.mp hadm).2 i).2
  have hnext (i : Fin ℓ) : (((if h : (i : ℕ) + 1 < ℓ then
      levelCountS ℓ ua ⟨(i : ℕ) + 1, h⟩ else 0) : ℕ) : ℤ) =
      extANext (fun t ↦ (levelCountS ℓ ua t : ℤ)) i := by
    rw [extANext_def]; split_ifs <;> rfl
  have hsum : (∑ p : Fin (s + numBetaRows r), Fin.append ua uz p) =
      ∑ i : Fin ℓ, (levelCountS ℓ ua i + levelCountBeta uz i) := by
    rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]; exact hM
  rw [hsum, twoBlockLengthsPlus_def, schillingInv_append, crossInv_plus hr hua huz]
  have hJa := internal_inv_add_statJa hua; have hJz := internal_inv_add_statJz hr huz
  have htot : SymmetricFunction.schillingInv (fun _ : Fin s ↦ ℓ) ua +
      SymmetricFunction.schillingInv (betaBlockLen r) uz +
      (∑ i : Fin ℓ, ((s - levelCountS ℓ ua i) * levelCountBeta uz i +
          (if h : (i : ℕ) + 1 < ℓ then levelCountS ℓ ua ⟨(i : ℕ) + 1, h⟩ else 0) *
            (r i - levelCountBeta uz i))) + (statJa ℓ ua + statJz r uz) =
      ∑ i : Fin ℓ, (levelCountS ℓ ua i * (s - levelCountS ℓ ua i) +
          levelCountBeta uz i * (r i - levelCountBeta uz i) +
          (s - levelCountS ℓ ua i) * levelCountBeta uz i +
          (if h : (i : ℕ) + 1 < ℓ then levelCountS ℓ ua ⟨(i : ℕ) + 1, h⟩ else 0) *
            (r i - levelCountBeta uz i)) := by
    simp only [Finset.sum_add_distrib]; omega
  have htotZ := congrArg (Nat.cast (R := ℤ)) htot
  push_cast at htotZ ⊢
  have hsub_a : ∀ i : Fin ℓ, ((s - levelCountS ℓ ua i : ℕ) : ℤ) = (s : ℤ) - levelCountS ℓ ua i :=
    fun i ↦ Nat.cast_sub (ha_le i)
  have hsub_z : ∀ i : Fin ℓ, ((r i - levelCountBeta uz i : ℕ) : ℤ) =
      (r i : ℤ) - levelCountBeta uz i := fun i ↦ Nat.cast_sub (hz_le i)
  simp only [hsub_a, hsub_z, hnext] at htotZ ⊢
  have hZ : (s : ℤ) * (∑ i : Fin ℓ, ((levelCountS ℓ ua i : ℤ) + levelCountBeta uz i)) -
      (∑ i : Fin ℓ, ((levelCountS ℓ ua i : ℤ) * ((s : ℤ) - levelCountS ℓ ua i) +
          (levelCountBeta uz i : ℤ) * ((r i : ℤ) - levelCountBeta uz i) +
          ((s : ℤ) - levelCountS ℓ ua i) * levelCountBeta uz i +
          extANext (fun t ↦ (levelCountS ℓ ua t : ℤ)) i * ((r i : ℤ) - levelCountBeta uz i))) =
      expPlus (fun i ↦ (r i : ℤ))
        (fun i ↦ (levelCountS ℓ ua i : ℤ)) (fun i ↦ (levelCountBeta uz i : ℤ)) := by
    rw [expPlus_def, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

private theorem schillingMultitableauPoly_eq_modifiedQSupernomial_any_M {d m : ℕ}
    (μ : d.Partition) {L : Fin m → ℕ}
    (hL : (Multiset.map L Finset.univ.val).filter (· ≠ 0) = μ.parts) (M : ℕ) :
    SymmetricFunction.schillingMultitableauPoly L M =
        SymmetricFunction.modifiedQSupernomial (SymmetricFunction.pairContent M (d - M)) μ := by
  by_cases hM : M ≤ d
  · exact (SymmetricFunction.modifiedQSupernomial_pairContent_symm_eq_schillingMultitableauPoly
      μ hM hL).symm
  · have hsumL : ∑ p : Fin m, L p = d := by
      change (Multiset.map L Finset.univ.val).sum = d
      rw [← sum_filter_ne_zero, hL, μ.parts_sum]
    rw [SymmetricFunction.schillingMultitableauPoly_eq_zero_of_sum_lt L (by omega)]
    exact (SymmetricFunction.modifiedQSupernomial_pairContent_eq_zero_of_add_ne μ (by omega)).symm

private theorem eval₂_schillingMultitableauPoly_inv_unit {R : Type*} [CommRing R] (q : Rˣ)
    {m : ℕ} (L : Fin m → ℕ) (s M : ℕ) :
    ((q ^ ((s : ℤ) * (M : ℤ)) : Rˣ) : R) *
        Polynomial.eval₂ (Int.castRingHom R) ((q⁻¹ : Rˣ) : R)
          (SymmetricFunction.schillingMultitableauPoly L M) =
      ∑ u ∈ SymmetricFunction.schillingCountFinset L M,
        ((q ^ ((s : ℤ) * (M : ℤ) - (SymmetricFunction.schillingInv L u : ℤ)) : Rˣ) : R) := by
  rw [SymmetricFunction.schillingMultitableauPoly_eq_sum_schillingCountFinset,
    ← Polynomial.coe_eval₂RingHom, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X_pow]
  have hpow : ((q⁻¹ : Rˣ) : R) ^ SymmetricFunction.schillingInv L u =
      ((q ^ (-(SymmetricFunction.schillingInv L u : ℤ)) : Rˣ) : R) := by
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast q⁻¹ _, inv_zpow', zpow_neg]
  rw [hpow, ← Units.val_mul, ← zpow_add, sub_eq_add_neg]

private theorem sum_append_fiber_unit {R : Type*} [CommRing R] (q : Rˣ)
    {ℓ s M m₁ m₂ : ℕ} {r : Fin ℓ → ℕ}
    {L₁ : Fin m₁ → ℕ} {L₂ : Fin m₂ → ℕ}
    (proj₁ : (Fin m₁ → ℕ) → Fin ℓ → ℕ) (proj₂ : (Fin m₂ → ℕ) → Fin ℓ → ℕ)
    (toAZ : (Fin ℓ → ℕ) × (Fin ℓ → ℕ) → (Fin ℓ → ℕ) × (Fin ℓ → ℕ))
    (htoAZ : ∀ p, toAZ (toAZ p) = p)
    (hlhs : ∀ u₁ u₂, (∀ k, u₁ k ≤ L₁ k) → (∀ k, u₂ k ≤ L₂ k) →
      AdmissibleAZ r s (toAZ (proj₁ u₁, proj₂ u₂)).1 (toAZ (proj₁ u₁, proj₂ u₂)).2 ∧
        (∑ k, u₁ k) + (∑ k, u₂ k) =
          ∑ i : Fin ℓ, ((toAZ (proj₁ u₁, proj₂ u₂)).1 i + (toAZ (proj₁ u₁, proj₂ u₂)).2 i))
    (expAZ : (Fin ℓ → ℕ) → (Fin ℓ → ℕ) → ℤ)
    (hexp : ∀ a z, AdmissibleAZ r s a z →
      ((q ^ expAZ a z : Rˣ) : R) * fermionicWeightB (q : R) r s a z =
        ∑ u₁ ∈ (Fintype.piFinset fun k ↦ Finset.range (L₁ k + 1)).filter
            (fun u₁ ↦ proj₁ u₁ = (toAZ (a, z)).1),
          ∑ u₂ ∈ (Fintype.piFinset fun k ↦ Finset.range (L₂ k + 1)).filter
            (fun u₂ ↦ proj₂ u₂ = (toAZ (a, z)).2),
          ((q ^ ((s : ℤ) * (∑ i : Fin ℓ, (a i + z i) : ℕ) -
              (SymmetricFunction.schillingInv (Fin.append L₁ L₂) (Fin.append u₁ u₂) : ℤ)) :
            Rˣ) : R)) :
    (∑ p ∈ (admissibleAZFinset r s).filter (fun p ↦ ∑ i : Fin ℓ, (p.1 i + p.2 i) = M),
        ((q ^ expAZ p.1 p.2 : Rˣ) : R) * fermionicWeightB (q : R) r s p.1 p.2) =
      ∑ u ∈ SymmetricFunction.schillingCountFinset (Fin.append L₁ L₂) M,
        ((q ^ ((s : ℤ) * (M : ℤ) -
          (SymmetricFunction.schillingInv (Fin.append L₁ L₂) u : ℤ)) : Rˣ) : R) := by
  let ex₁ : (Fin (m₁ + m₂) → ℕ) → Fin m₁ → ℕ := fun u k ↦ u (Fin.castAdd m₂ k)
  let ex₂ : (Fin (m₁ + m₂) → ℕ) → Fin m₂ → ℕ := fun u k ↦ u (Fin.natAdd m₁ k)
  have hex_ap : ∀ u, Fin.append (ex₁ u) (ex₂ u) = u := fun u ↦ funext fun k ↦ by
    obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k <;> simp [ex₁, ex₂]
  have hap_ex : ∀ u₁ u₂, ex₁ (Fin.append u₁ u₂) = u₁ ∧ ex₂ (Fin.append u₁ u₂) = u₂ :=
    fun _ _ ↦ ⟨funext fun _ ↦ Fin.append_left _ _ _, funext fun _ ↦ Fin.append_right _ _ _⟩
  let AM := (admissibleAZFinset r s).filter fun p ↦ ∑ i : Fin ℓ, (p.1 i + p.2 i) = M
  let proj : (Fin (m₁ + m₂) → ℕ) → (Fin ℓ → ℕ) × (Fin ℓ → ℕ) :=
    fun u ↦ toAZ (proj₁ (ex₁ u), proj₂ (ex₂ u))
  have hmaps : ∀ u ∈ SymmetricFunction.schillingCountFinset (Fin.append L₁ L₂) M,
      proj u ∈ AM := fun u hu ↦ by
    rcases SymmetricFunction.mem_schillingCountFinset.mp hu with ⟨huL, huM⟩
    have h1 : ∀ k, ex₁ u k ≤ L₁ k := fun k ↦ by
      have h := huL (Fin.castAdd m₂ k); simpa [ex₁, Fin.append_left] using h
    have h2 : ∀ k, ex₂ u k ≤ L₂ k := fun k ↦ by
      have h := huL (Fin.natAdd m₁ k); simpa [ex₂, Fin.append_right] using h
    rcases hlhs (ex₁ u) (ex₂ u) h1 h2 with ⟨hadm, hsum⟩
    have huM' : (∑ k, ex₁ u k) + (∑ k, ex₂ u k) = M := by
      rw [← huM]
      have hsum_ap : ∑ k : Fin (m₁ + m₂), u k =
          ∑ k : Fin (m₁ + m₂), Fin.append (ex₁ u) (ex₂ u) k := by
        simp only [hex_ap]
      rw [hsum_ap, Fin.sum_univ_add]; simp [Fin.append_left, Fin.append_right]
    exact Finset.mem_filter.mpr ⟨mem_admissibleAZFinset.mpr hadm, by
      change ∑ i, ((toAZ (proj₁ (ex₁ u), proj₂ (ex₂ u))).1 i +
        (toAZ (proj₁ (ex₁ u), proj₂ (ex₂ u))).2 i) = M; omega⟩
  rw [eq_comm, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun ⟨a, z⟩ haz ↦ ?_
  rcases Finset.mem_filter.mp haz with ⟨hadm_mem, hsumM⟩
  have hadm : AdmissibleAZ r s a z := mem_admissibleAZFinset.mp hadm_mem
  rw [eq_comm, hexp a z hadm, ← Finset.sum_product']
  refine Finset.sum_bij (t := (SymmetricFunction.schillingCountFinset (Fin.append L₁ L₂) M).filter
      fun u ↦ proj u = (a, z))
    (fun (p : (Fin m₁ → ℕ) × (Fin m₂ → ℕ)) _ ↦ Fin.append p.1 p.2)
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun u hu ↦ ?_) fun p _ ↦ by
      have hs : ∑ i : Fin ℓ, (a i + z i) = M := hsumM
      rw [hs]
  · rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
    rcases Finset.mem_filter.mp hp1 with ⟨hp1R, hp1A⟩
    rcases Finset.mem_filter.mp hp2 with ⟨hp2R, hp2Z⟩
    have h1 : ∀ k, p.1 k ≤ L₁ k := fun k ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hp1R k))
    have h2 : ∀ k, p.2 k ≤ L₂ k := fun k ↦
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Fintype.mem_piFinset.mp hp2R k))
    have hsum := (hlhs p.1 p.2 h1 h2).2
    have hmk : toAZ (proj₁ p.1, proj₂ p.2) = (a, z) := by
      rw [hp1A, hp2Z, Prod.mk.eta, htoAZ]
    refine Finset.mem_filter.mpr ⟨SymmetricFunction.mem_schillingCountFinset.mpr ⟨fun k ↦ ?_, ?_⟩,
      ?_⟩
    · obtain ⟨i | j, rfl⟩ := finSumFinEquiv.surjective k
      · simpa [Fin.append_left] using h1 i
      · simpa [Fin.append_right] using h2 j
    · rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]
      rw [hsum, hmk]; exact hsumM
    · change toAZ (proj₁ (ex₁ (Fin.append p.1 p.2)), proj₂ (ex₂ (Fin.append p.1 p.2))) = (a, z)
      rw [(hap_ex p.1 p.2).1, (hap_ex p.1 p.2).2, hmk]
  · exact Prod.ext (by rw [← (hap_ex p₁.1 p₁.2).1, ← (hap_ex p₂.1 p₂.2).1, heq])
      (by rw [← (hap_ex p₁.1 p₁.2).2, ← (hap_ex p₂.1 p₂.2).2, heq])
  · rcases Finset.mem_filter.mp hu with ⟨huC, huP⟩
    rcases SymmetricFunction.mem_schillingCountFinset.mp huC with ⟨huL, _⟩
    have hmk : (proj₁ (ex₁ u), proj₂ (ex₂ u)) = toAZ (a, z) := by
      have := congrArg toAZ huP; rwa [show toAZ (proj u) = (proj₁ (ex₁ u), proj₂ (ex₂ u)) from
        htoAZ (proj₁ (ex₁ u), proj₂ (ex₂ u))] at this
    refine ⟨(ex₁ u, ex₂ u), Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (by
            simpa [ex₁, Fin.append_left] using huL (Fin.castAdd m₂ k))), congrArg Prod.fst hmk⟩,
        Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun k ↦ Finset.mem_range.mpr
          (Nat.lt_succ_of_le (by
            simpa [ex₂, Fin.append_right] using huL (Fin.natAdd m₁ k))), congrArg Prod.snd hmk⟩⟩,
      hex_ap u⟩

/-- **Proposition 3.6(a) (`\label{prop:left-supernomial}`, `\eqref{eq:left-supernomial}`)** over
any commutative ring `R` and unit `q : Rˣ`. -/
theorem prop_left_supernomial_unit {R : Type*} [CommRing R] (q : Rˣ) {ℓ s : ℕ}
    {r : Fin ℓ → ℕ} (hr : Antitone r) (M : ℕ) :
    (∑ p ∈ (admissibleAZFinset r s).filter (fun p ↦ ∑ i : Fin ℓ, (p.1 i + p.2 i) = M),
        ((q ^ expMinus (fun i ↦ (r i : ℤ)) (s : ℤ)
            (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ)) : Rˣ) : R) *
          fermionicWeightB (q : R) r s p.1 p.2) =
      ((q ^ ((s : ℤ) * (M : ℤ)) : Rˣ) : R) *
        Polynomial.eval₂ (Int.castRingHom R) ((q⁻¹ : Rˣ) : R)
          (SymmetricFunction.modifiedQSupernomial
            (SymmetricFunction.pairContent M (boundarySize r s - M))
            (boundaryPartition r s)) ∧
    (∑ p ∈ (admissibleAZFinset r s).filter (fun p ↦ ∑ i : Fin ℓ, (p.1 i + p.2 i) = M),
        ((q ^ expPlus (fun i ↦ (r i : ℤ))
            (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ)) : Rˣ) : R) *
          fermionicWeightB (q : R) r s p.1 p.2) =
      ((q ^ ((s : ℤ) * (M : ℤ)) : Rˣ) : R) *
        Polynomial.eval₂ (Int.castRingHom R) ((q⁻¹ : Rˣ) : R)
          (SymmetricFunction.modifiedQSupernomial
            (SymmetricFunction.pairContent M (boundarySize r s - M))
            (boundaryPartition r s)) ∧
    Polynomial.eval₂ (Int.castRingHom R) ((q⁻¹ : Rˣ) : R)
        (SymmetricFunction.modifiedQSupernomial
          (SymmetricFunction.pairContent M (boundarySize r s - M))
          (boundaryPartition r s)) =
      Polynomial.eval₂ (Int.castRingHom R) ((q⁻¹ : Rˣ) : R)
        (SymmetricFunction.modifiedQSupernomial
          (SymmetricFunction.pairContent (boundarySize r s - M) M)
          (boundaryPartition r s)) := by
  have hM_minus := schillingMultitableauPoly_eq_modifiedQSupernomial_any_M
    (boundaryPartition r s) (filter_twoBlockLengthsMinus_eq_parts hr s) M
  have hM_plus := schillingMultitableauPoly_eq_modifiedQSupernomial_any_M
    (boundaryPartition r s) (filter_twoBlockLengthsPlus_eq_parts hr s) M
  refine ⟨?_, ?_, by rw [SymmetricFunction.modifiedQSupernomial_pairContent_comm]⟩
  · rw [← hM_minus, eval₂_schillingMultitableauPoly_inv_unit q (twoBlockLengthsMinus r s) s M,
      twoBlockLengthsMinus_def]
    refine sum_append_fiber_unit q (levelCountBeta (r := r)) (levelCountS ℓ) Prod.swap
      Prod.swap_swap
      (fun uz ua huz hua ↦ by
        rcases admissibleAZ_and_sum_levelCounts hr hua huz with ⟨hadm, hsum⟩
        exact ⟨hadm, by dsimp [Prod.swap]; omega⟩)
      (fun a z ↦ expMinus (fun i ↦ (r i : ℤ)) (s : ℤ) (fun i ↦ (a i : ℤ)) (fun i ↦ (z i : ℤ)))
      (fun a z hadm ↦ by
        rw [← sum_pow_statJa_add_statJz_eq_fermionicWeightB (q : R) hr hadm, Finset.mul_sum,
          Finset.sum_product_right]
        refine Finset.sum_congr rfl fun uz huz ↦ Finset.sum_congr rfl fun ua hua ↦ ?_
        have huz' : ∀ p, uz p ≤ betaBlockLen r p := fun p ↦
          Nat.lt_succ_iff.mp (Finset.mem_range.mp
            (Fintype.mem_piFinset.mp (Finset.mem_filter.mp huz).1 p))
        have hua' : ∀ p, ua p ≤ ℓ := fun p ↦
          Nat.lt_succ_iff.mp (Finset.mem_range.mp
            (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hua).1 p))
        have hexp := sub_schillingInv_twoBlockMinus_eq_expMinus hr hua' huz'
        have ha_eq : levelCountS ℓ ua = a := (Finset.mem_filter.mp hua).2
        have hz_eq : levelCountBeta uz = z := (Finset.mem_filter.mp huz).2
        have hsum_eq : (∑ p : Fin (numBetaRows r + s), Fin.append uz ua p) =
            ∑ i : Fin ℓ, (a i + z i) := by
          rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]
          rw [add_comm, (admissibleAZ_and_sum_levelCounts hr hua' huz').2, ha_eq, hz_eq]
        rw [hsum_eq, ha_eq, hz_eq] at hexp
        rw [← twoBlockLengthsMinus_def, hexp, add_comm (((statJa ℓ ua + statJz r uz : ℕ) : ℤ)),
          zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val])
  · rw [← hM_plus, eval₂_schillingMultitableauPoly_inv_unit q (twoBlockLengthsPlus r s) s M,
      twoBlockLengthsPlus_def]
    refine sum_append_fiber_unit q (levelCountS ℓ) (levelCountBeta (r := r)) id (fun _ ↦ rfl)
      (fun ua uz hua huz ↦ admissibleAZ_and_sum_levelCounts hr hua huz)
      (fun a z ↦ expPlus (fun i ↦ (r i : ℤ)) (fun i ↦ (a i : ℤ)) (fun i ↦ (z i : ℤ)))
      (fun a z hadm ↦ by
        rw [← sum_pow_statJa_add_statJz_eq_fermionicWeightB (q : R) hr hadm, Finset.mul_sum,
          Finset.sum_product]
        refine Finset.sum_congr rfl fun ua hua ↦ Finset.sum_congr rfl fun uz huz ↦ ?_
        have hua' : ∀ p, ua p ≤ ℓ := fun p ↦
          Nat.lt_succ_iff.mp (Finset.mem_range.mp
            (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hua).1 p))
        have huz' : ∀ p, uz p ≤ betaBlockLen r p := fun p ↦
          Nat.lt_succ_iff.mp (Finset.mem_range.mp
            (Fintype.mem_piFinset.mp (Finset.mem_filter.mp huz).1 p))
        have hexp := sub_schillingInv_twoBlockPlus_eq_expPlus hr hua' huz'
        have ha_eq : levelCountS ℓ ua = a := (Finset.mem_filter.mp hua).2
        have hz_eq : levelCountBeta uz = z := (Finset.mem_filter.mp huz).2
        have hsum_eq : (∑ p : Fin (s + numBetaRows r), Fin.append ua uz p) =
            ∑ i : Fin ℓ, (a i + z i) := by
          rw [Fin.sum_univ_add]; simp only [Fin.append_left, Fin.append_right]
          rw [(admissibleAZ_and_sum_levelCounts hr hua' huz').2, ha_eq, hz_eq]
        rw [hsum_eq, ha_eq, hz_eq] at hexp
        rw [← twoBlockLengthsPlus_def, hexp, add_comm (((statJa ℓ ua + statJz r uz : ℕ) : ℤ)),
          zpow_add, Units.val_mul, zpow_natCast, Units.val_pow_eq_pow_val])

/-- **Proposition 3.6(b) (`\eqref{eq:left-coinv}`)** over any commutative ring `R` and unit
`q : Rˣ`. -/
theorem prop_left_coinv_unit {R : Type*} [CommRing R] (q : Rˣ) {ℓ s m : ℕ}
    {r : Fin ℓ → ℕ} {L : Fin m → ℕ}
    (hL : (Multiset.map L Finset.univ.val).filter (· ≠ 0) = (boundaryPartition r s).parts)
    (M : ℕ) :
    ((q ^ ((s : ℤ) * (M : ℤ)) : Rˣ) : R) *
        Polynomial.eval₂ (Int.castRingHom R) ((q⁻¹ : Rˣ) : R)
          (SymmetricFunction.modifiedQSupernomial
            (SymmetricFunction.pairContent M (boundarySize r s - M))
            (boundaryPartition r s)) =
      ((q ^ ((s : ℤ) * (M : ℤ) -
          ((YoungDiagram.ofPartition (boundaryPartition r s)).rowWeight : ℤ)) : Rˣ) : R) *
        (∑ u ∈ SymmetricFunction.schillingCountFinset L M,
          (q : R) ^ SymmetricFunction.schillingCoinv L u) ∧
    (∑ u ∈ SymmetricFunction.schillingCountFinset L M,
        (q : R) ^ SymmetricFunction.schillingCoinv L u) =
      Polynomial.eval₂ (Int.castRingHom R) (q : R)
        (SymmetricFunction.qSupernomial
          (SymmetricFunction.pairContent M (boundarySize r s - M))
          (boundaryPartition r s)) := by
  have hcoinv_poly :
      SymmetricFunction.qSupernomial
          (SymmetricFunction.pairContent M (boundarySize r s - M)) (boundaryPartition r s) =
        ∑ u ∈ SymmetricFunction.schillingCountFinset L M,
          Polynomial.X ^ SymmetricFunction.schillingCoinv L u := by
    by_cases hM : M ≤ boundarySize r s
    · exact SymmetricFunction.qSupernomial_pairContent_eq_sum_coinv (boundaryPartition r s) hM hL
    · have hsumL : ∑ p : Fin m, L p = boundarySize r s := by
        change (Multiset.map L Finset.univ.val).sum = _
        rw [← sum_filter_ne_zero, hL, (boundaryPartition r s).parts_sum]
      have hempty : SymmetricFunction.schillingCountFinset L M = ∅ :=
        Finset.eq_empty_iff_forall_notMem.mpr fun u hu ↦ by
          have := Finset.sum_le_sum fun p (_ : p ∈ Finset.univ) ↦
            (SymmetricFunction.mem_schillingCountFinset.mp hu).1 p
          have := (SymmetricFunction.mem_schillingCountFinset.mp hu).2; omega
      rw [hempty, Finset.sum_empty]
      exact SymmetricFunction.qSupernomial_pairContent_eq_zero_of_add_ne (boundaryPartition r s)
        (by omega)
  have heval_sum : (∑ u ∈ SymmetricFunction.schillingCountFinset L M,
      (q : R) ^ SymmetricFunction.schillingCoinv L u) =
      Polynomial.eval₂ (Int.castRingHom R) (q : R)
        (SymmetricFunction.qSupernomial
          (SymmetricFunction.pairContent M (boundarySize r s - M))
          (boundaryPartition r s)) := by
    rw [hcoinv_poly, ← Polynomial.coe_eval₂RingHom, map_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X_pow]
  refine ⟨?_, heval_sum⟩
  rw [heval_sum, SymmetricFunction.eval₂_qSupernomial_unit R _ _ q,
    show (q : R) ^ (YoungDiagram.ofPartition (boundaryPartition r s)).rowWeight =
      ((q ^ ((YoungDiagram.ofPartition (boundaryPartition r s)).rowWeight : ℤ) : Rˣ) : R) by
        rw [zpow_natCast, Units.val_pow_eq_pow_val],
    ← mul_assoc, ← Units.val_mul, ← zpow_add, sub_add_cancel]

/-- Unit $T^1 \in (\mathbb{Z}[T, T^{-1}])^\times$ for Laurent-polynomial specializations. -/
@[expose] noncomputable def laurentTUnit : (LaurentPolynomial ℤ)ˣ :=
  ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
    by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero],
    by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]⟩

@[simp] theorem val_laurentTUnit :
    ((laurentTUnit : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = LaurentPolynomial.T 1 := rfl

@[simp] theorem val_inv_laurentTUnit :
    (((laurentTUnit⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) =
      LaurentPolynomial.T (-1) := rfl

@[simp] theorem val_zpow_laurentTUnit (e : ℤ) :
    (((laurentTUnit ^ e : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) =
      LaurentPolynomial.T e := by
  cases e with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, Units.val_pow_eq_pow_val, val_laurentTUnit,
      LaurentPolynomial.T_pow, mul_one]
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val, val_inv_laurentTUnit,
      LaurentPolynomial.T_pow]
    congr 1; omega

/-- **Proposition 3.6 in $\mathbb{Z}[q, q^{-1}]$** (`\label{prop:left-supernomial}`,
`\eqref{eq:left-supernomial}`, `\eqref{eq:left-coinv}`). -/
theorem prop_left_supernomial_laurent {ℓ s : ℕ} {r : Fin ℓ → ℕ} (hr : Antitone r) (M : ℕ) :
    (∑ p ∈ (admissibleAZFinset r s).filter (fun p ↦ ∑ i : Fin ℓ, (p.1 i + p.2 i) = M),
        LaurentPolynomial.T (expMinus (fun i ↦ (r i : ℤ)) (s : ℤ)
            (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))) *
          fermionicWeightB (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) r s p.1 p.2) =
      LaurentPolynomial.T ((s : ℤ) * (M : ℤ)) *
        Polynomial.eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) (LaurentPolynomial.T (-1))
          (SymmetricFunction.modifiedQSupernomial
            (SymmetricFunction.pairContent M (boundarySize r s - M))
            (boundaryPartition r s)) ∧
    (∑ p ∈ (admissibleAZFinset r s).filter (fun p ↦ ∑ i : Fin ℓ, (p.1 i + p.2 i) = M),
        LaurentPolynomial.T (expPlus (fun i ↦ (r i : ℤ))
            (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))) *
          fermionicWeightB (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) r s p.1 p.2) =
      LaurentPolynomial.T ((s : ℤ) * (M : ℤ)) *
        Polynomial.eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) (LaurentPolynomial.T (-1))
          (SymmetricFunction.modifiedQSupernomial
            (SymmetricFunction.pairContent M (boundarySize r s - M))
            (boundaryPartition r s)) ∧
    LaurentPolynomial.T ((s : ℤ) * (M : ℤ)) *
        Polynomial.eval₂ (Int.castRingHom (LaurentPolynomial ℤ)) (LaurentPolynomial.T (-1))
          (SymmetricFunction.modifiedQSupernomial
            (SymmetricFunction.pairContent M (boundarySize r s - M))
            (boundaryPartition r s)) =
      LaurentPolynomial.T ((s : ℤ) * (M : ℤ) -
          ((YoungDiagram.ofPartition (boundaryPartition r s)).rowWeight : ℤ)) *
        Polynomial.toLaurent
          (SymmetricFunction.qSupernomial
            (SymmetricFunction.pairContent M (boundarySize r s - M))
            (boundaryPartition r s)) := by
  rcases prop_left_supernomial_unit laurentTUnit hr M with ⟨hminus, hplus, _⟩
  rcases prop_left_coinv_unit laurentTUnit (filter_twoBlockLengthsMinus_eq_parts hr s) M with
    ⟨hcoinv, heval⟩
  simp only [val_zpow_laurentTUnit, val_laurentTUnit, val_inv_laurentTUnit]
    at hminus hplus hcoinv heval
  refine ⟨hminus, hplus, ?_⟩
  rw [hcoinv, heval]; congr 1
  induction SymmetricFunction.qSupernomial
      (SymmetricFunction.pairContent M (boundarySize r s - M)) (boundaryPartition r s)
      using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.eval₂_add, hp, hq]
  | monomial n a => rw [Polynomial.eval₂_monomial, Polynomial.toLaurent_C_mul_T]; simp

/-- **Proposition 3.6 over any field `K` (`q ≠ 0`)**. -/
theorem prop_left_supernomial_field {K : Type*} [Field K] {q : K} (hq : q ≠ 0)
    {ℓ s : ℕ} {r : Fin ℓ → ℕ} (hr : Antitone r) (M : ℕ) :
    (∑ p ∈ (admissibleAZFinset r s).filter (fun p ↦ ∑ i : Fin ℓ, (p.1 i + p.2 i) = M),
        q ^ expMinus (fun i ↦ (r i : ℤ)) (s : ℤ) (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ)) *
          fermionicWeightB q r s p.1 p.2) =
      q ^ ((s : ℤ) * (M : ℤ)) *
        Polynomial.eval₂ (Int.castRingHom K) q⁻¹
          (SymmetricFunction.modifiedQSupernomial
            (SymmetricFunction.pairContent M (boundarySize r s - M))
            (boundaryPartition r s)) ∧
    (∑ p ∈ (admissibleAZFinset r s).filter (fun p ↦ ∑ i : Fin ℓ, (p.1 i + p.2 i) = M),
        q ^ expPlus (fun i ↦ (r i : ℤ)) (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ)) *
          fermionicWeightB q r s p.1 p.2) =
      q ^ ((s : ℤ) * (M : ℤ)) *
        Polynomial.eval₂ (Int.castRingHom K) q⁻¹
          (SymmetricFunction.modifiedQSupernomial
            (SymmetricFunction.pairContent M (boundarySize r s - M))
            (boundaryPartition r s)) ∧
    q ^ ((s : ℤ) * (M : ℤ)) *
        Polynomial.eval₂ (Int.castRingHom K) q⁻¹
          (SymmetricFunction.modifiedQSupernomial
            (SymmetricFunction.pairContent M (boundarySize r s - M))
            (boundaryPartition r s)) =
      q ^ ((s : ℤ) * (M : ℤ) -
          ((YoungDiagram.ofPartition (boundaryPartition r s)).rowWeight : ℤ)) *
        Polynomial.eval₂ (Int.castRingHom K) q
          (SymmetricFunction.qSupernomial
            (SymmetricFunction.pairContent M (boundarySize r s - M))
            (boundaryPartition r s)) := by
  let u : Kˣ := Units.mk0 q hq
  have hu : (u : K) = q := rfl
  have huinv : ((u⁻¹ : Kˣ) : K) = q⁻¹ := rfl
  rcases prop_left_supernomial_unit u hr M with ⟨hminus, hplus, _⟩
  rcases prop_left_coinv_unit u (filter_twoBlockLengthsMinus_eq_parts hr s) M with
    ⟨hcoinv, heval⟩
  rw [heval] at hcoinv
  simp only [Units.val_zpow_eq_zpow_val, hu, huinv] at hminus hplus hcoinv
  exact ⟨hminus, hplus, hcoinv⟩

/-- **Remark 3.7 (`\label{rem:normalizer}`, `main.tex:1430–1444`)**: at $\ell = 1$,
$\boldsymbol{r} = (2)$, $s = 0$, $M = 1$, the fixed-$M$ boundary sum is $1 + q^{-1}$ while
every `qSupernomial` coefficient is nonnegative. -/
theorem rem_normalizer_laurent :
    (∑ p ∈ (admissibleAZFinset ![2] 0).filter (fun p ↦ ∑ i : Fin 1, (p.1 i + p.2 i) = 1),
        LaurentPolynomial.T (expMinus (fun i ↦ ((![2] : Fin 1 → ℕ) i : ℤ)) 0
            (fun i ↦ (p.1 i : ℤ)) (fun i ↦ (p.2 i : ℤ))) *
          fermionicWeightB (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ![2] 0 p.1 p.2) =
      1 + LaurentPolynomial.T (-1) ∧
    ∀ {d : ℕ} (μ : d.Partition) {M : ℕ}, M ≤ d → ∀ (k : ℕ),
      0 ≤ (SymmetricFunction.qSupernomial (SymmetricFunction.pairContent M (d - M)) μ).coeff k := by
  refine ⟨?_, fun {_} μ {_} hM k ↦ SymmetricFunction.coeff_qSupernomial_pairContent_nonneg μ hM k⟩
  have hset : ((admissibleAZFinset ![2] 0).filter
      fun p ↦ ∑ i : Fin 1, (p.1 i + p.2 i) = 1) = {(![0], ![1])} := by
    ext ⟨a, z⟩
    simp only [Finset.mem_filter, mem_admissibleAZFinset, admissibleAZ_iff, Fin.forall_fin_one,
      Fin.val_zero, ↓reduceIte, Nat.lt_irrefl, ↓reduceDIte, Matrix.cons_val_zero, zero_le,
      true_and, Fin.sum_univ_one, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha0, hz0⟩, hsum⟩
      constructor <;> (ext i; fin_cases i; dsimp at *; omega)
    · rintro ⟨rfl, rfl⟩; simp
  rw [hset, Finset.sum_singleton]
  have hexp : expMinus (fun i ↦ ((![2] : Fin 1 → ℕ) i : ℤ)) 0
      (fun i ↦ ((![0] : Fin 1 → ℕ) i : ℤ)) (fun i ↦ ((![1] : Fin 1 → ℕ) i : ℤ)) = -1 := by
    rw [expMinus_def, Fin.sum_univ_one]; simp [extAPrev_def]
  have hB : fermionicWeightB (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) ![2] 0 ![0] ![1] =
      1 + LaurentPolynomial.T 1 := by
    rw [fermionicWeightB_def, Fin.prod_univ_one]
    simp only [Fin.val_zero, ↓reduceIte, Nat.lt_irrefl, ↓reduceDIte, Matrix.cons_val_zero,
      Nat.sub_zero, QAnalogue.qBinom_zero_right, one_mul]
    rw [show (2 : ℕ) = 1 + 1 from rfl, QAnalogue.qBinom_succ_succ, QAnalogue.qBinom_self _ 1,
      QAnalogue.qBinom_zero_right]; simp [add_comm]
  rw [hexp, hB, mul_add, mul_one, ← LaurentPolynomial.T_add, neg_add_cancel,
    LaurentPolynomial.T_zero, add_comm]

end Papers.arxiv_2608_05480
