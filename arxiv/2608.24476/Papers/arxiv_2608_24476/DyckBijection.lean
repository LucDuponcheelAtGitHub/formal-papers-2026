module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Allagan, Shanzhen Gao, Benjamin
   Testart, "Iterating the Lehmer code on inversion sequences: Catalan fixed points and finite
   stabilization", arXiv:2608.24476, https://arxiv.org/abs/2608.24476. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_24476.FixedPoints
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic

import Mathlib.Tactic.FinCases

/-!
# Catalan Enumeration and Explicit Dyck Path Bijection for Fixed Points of $\Theta$

Formalization of Section 4.2 of `arXiv:2608.24476v2`:

1. **Block decomposition and zero-ending fixed points** (`lem:fixed_decomposition`,
   `lem:fixed_ending_zero`): unique block decomposition `fixedPointSplitEquiv` of $FP_{n+1}$
   around the final entry $v = \sigma_n$, together with the bijection `fixedPointAppendZeroEquiv`
   between $FP_n$ and zero-ending elements of $FP_{n+1}$.
2. **Catalan enumeration** (`thm:catalan_enumeration`):
   $|FP_n| = C_n = \frac{1}{n+1}\binom{2n}{n}$.
3. **Explicit recursive Dyck path bijection** (`thm:fixed_dyck_bijection` and Figure 1
   `\label{fig:Dyck_path}`): explicit computable equivalence
   `Papers.arxiv_2608_24476.fixedPointEquivDyckWord` from $FP_n$ onto Dyck words of semilength
   $n$, verified on `(0, 1, 1, 3, 3, 5, 6, 3, 3)`.

## Source correspondence

- `v1.tex`, Section 4.2:
  - `\label{lem:fixed_decomposition}`:
    `Papers.arxiv_2608_24476.fixedJoin`,
    `Papers.arxiv_2608_24476.fixedJoin_mem_invSeqFixedPoints`,
    `Papers.arxiv_2608_24476.fixedSplitLeft`,
    `Papers.arxiv_2608_24476.fixedSplitRight`,
    `Papers.arxiv_2608_24476.fixedPointSplitEquiv`.
  - `\label{lem:fixed_ending_zero}`:
    `Papers.arxiv_2608_24476.appendZero`,
    `Papers.arxiv_2608_24476.initSeq`,
    `Papers.arxiv_2608_24476.fixedPointAppendZeroEquiv`.
  - `\label{thm:catalan_enumeration}`:
    `Papers.arxiv_2608_24476.card_invSeqFixedPoints`,
    `Papers.arxiv_2608_24476.card_invSeqFixedPoints_eq_centralBinom_div`.
  - `\label{thm:fixed_dyck_bijection}` and Figure 1:
    `Papers.arxiv_2608_24476.dyckWordSplitEquiv`,
    `Papers.arxiv_2608_24476.fixedPointEquivDyckWord`,
    `Papers.arxiv_2608_24476.fixedPointEquivDyckWord_zero`,
    `Papers.arxiv_2608_24476.fixedPointEquivDyckWord_succ`,
    `Papers.arxiv_2608_24476.example_fixedPoint_dyck_nine`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24476

open Finset
open Combinatorics
open Combinatorics.InversionSequence

section DecompositionAndCatalan

/-- Combine `α : InversionSequence v.1` and `β : InversionSequence (n - v.1 + 1)` into
`(α, β_0 + v, ..., β_{n-v} + v) : InversionSequence (n + 1)`. -/
@[expose] def fixedJoin {n : ℕ} (v : Fin (n + 1)) (α : InversionSequence v.1)
    (β : InversionSequence (n - v.1 + 1)) : InversionSequence (n + 1) :=
  ofBound
    (fun i : Fin (n + 1) ↦
      if hi : i.1 < v.1 then (α ⟨i.1, hi⟩ : ℕ)
      else v.1 + (β ⟨i.1 - v.1, by omega⟩ : ℕ))
    (fun i ↦ by
      split_ifs with hi
      · exact val_le_coe α ⟨i.1, hi⟩
      · have hβ := val_le_coe β ⟨i.1 - v.1, by omega⟩
        dsimp only at hβ
        omega)

theorem fixedJoin_def {n : ℕ} (v : Fin (n + 1)) (α : InversionSequence v.1)
    (β : InversionSequence (n - v.1 + 1)) :
    fixedJoin v α β =
      ofBound
        (fun i : Fin (n + 1) ↦
          if hi : i.1 < v.1 then (α ⟨i.1, hi⟩ : ℕ)
          else v.1 + (β ⟨i.1 - v.1, by omega⟩ : ℕ))
        (fun i ↦ by
          split_ifs with hi
          · exact val_le_coe α ⟨i.1, hi⟩
          · have hβ := val_le_coe β ⟨i.1 - v.1, by omega⟩
            dsimp only at hβ
            omega) := rfl

@[simp, grind =]
theorem val_fixedJoin_lt {n : ℕ} (v : Fin (n + 1)) (α : InversionSequence v.1)
    (β : InversionSequence (n - v.1 + 1)) {i : Fin (n + 1)} (hi : i.1 < v.1) :
    (fixedJoin v α β i : ℕ) = (α ⟨i.1, hi⟩ : ℕ) := by
  have hi' : i < v := Fin.lt_def.mpr hi
  simp [fixedJoin, hi']

@[simp, grind =]
theorem val_fixedJoin_ge {n : ℕ} (v : Fin (n + 1)) (α : InversionSequence v.1)
    (β : InversionSequence (n - v.1 + 1)) {i : Fin (n + 1)} (hi : v.1 ≤ i.1) :
    (fixedJoin v α β i : ℕ) = v.1 + (β ⟨i.1 - v.1, by omega⟩ : ℕ) := by
  have hi' : ¬ i < v := fun h ↦ absurd (Fin.lt_def.mp h) (not_lt_of_ge hi)
  simp [fixedJoin, hi']

@[simp, grind =]
theorem val_fixedJoin_last {n : ℕ} (v : Fin (n + 1)) (α : InversionSequence v.1)
    (β : InversionSequence (n - v.1 + 1)) :
    (fixedJoin v α β (Fin.last n) : ℕ) = v.1 + (β (Fin.last (n - v.1)) : ℕ) := by
  have hi : v.1 ≤ (Fin.last n).1 := by simp [Nat.le_of_lt_succ v.isLt]
  rw [val_fixedJoin_ge v α β hi]
  rfl

/-- Converse direction of `lem:fixed_decomposition`: combining `α ∈ FP_v` and `β ∈ FP_{n+1-v}`
with `(β (Fin.last _) : ℕ) = 0` yields an element of `FP_{n+1}`. -/
theorem fixedJoin_mem_invSeqFixedPoints {n : ℕ} (v : Fin (n + 1))
    {α : InversionSequence v.1} {β : InversionSequence (n - v.1 + 1)}
    (hα : α ∈ invSeqFixedPoints v.1) (hβ : β ∈ invSeqFixedPoints (n - v.1 + 1)) :
    fixedJoin v α β ∈ invSeqFixedPoints (n + 1) := by
  rw [mem_invSeqFixedPoints_iff_avoids101_and_isValueSaturated, isValueSaturated_iff]
    at hα hβ ⊢
  refine ⟨?_, ?_⟩
  · rw [avoids101_iff]
    intro a b c hab hbc ⟨hac, hbc_lt⟩
    have hab' : a.1 < b.1 := hab
    have hbc' : b.1 < c.1 := hbc
    by_cases ha : a.1 < v.1
    · by_cases hc : c.1 < v.1
      · have hb : b.1 < v.1 := hbc'.trans hc
        rw [val_fixedJoin_lt v α β ha, val_fixedJoin_lt v α β hc] at hac
        rw [val_fixedJoin_lt v α β hb, val_fixedJoin_lt v α β hc] at hbc_lt
        exact (avoids101_iff _).mp hα.1 ⟨a.1, ha⟩ ⟨b.1, hb⟩ ⟨c.1, hc⟩
          (Fin.lt_def.mpr hab') (Fin.lt_def.mpr hbc') ⟨hac, hbc_lt⟩
      · have hvc : v.1 ≤ c.1 := not_lt.mp hc
        rw [val_fixedJoin_lt v α β ha, val_fixedJoin_ge v α β hvc] at hac
        have hα_lt : (α ⟨a.1, ha⟩ : ℕ) < v.1 := (val_le_coe α ⟨a.1, ha⟩).trans_lt ha
        omega
    · have hva : v.1 ≤ a.1 := not_lt.mp ha
      have hvb : v.1 ≤ b.1 := hva.trans hab'.le
      have hvc : v.1 ≤ c.1 := hvb.trans hbc'.le
      rw [val_fixedJoin_ge v α β hva, val_fixedJoin_ge v α β hvc] at hac
      rw [val_fixedJoin_ge v α β hvb, val_fixedJoin_ge v α β hvc] at hbc_lt
      exact (avoids101_iff _).mp hβ.1
        ⟨a.1 - v.1, by omega⟩ ⟨b.1 - v.1, by omega⟩ ⟨c.1 - v.1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; omega)) (Fin.lt_def.mpr (by dsimp only; omega))
        ⟨by omega, by omega⟩
  · intro u ⟨p, hp⟩
    by_cases hpv : p.1 < v.1
    · rw [val_fixedJoin_lt v α β hpv] at hp
      have huv : u.1 < v.1 := by
        have hlt := (val_le_coe α ⟨p.1, hpv⟩).trans_lt hpv
        dsimp only at hlt
        omega
      rw [val_fixedJoin_lt v α β huv]
      exact hα.2 ⟨u.1, huv⟩ ⟨⟨p.1, hpv⟩, hp⟩
    · have hvp : v.1 ≤ p.1 := not_lt.mp hpv
      rw [val_fixedJoin_ge v α β hvp] at hp
      have hvu : v.1 ≤ u.1 := by omega
      rw [val_fixedJoin_ge v α β hvu]
      have hβu := hβ.2 ⟨u.1 - v.1, by omega⟩ ⟨⟨p.1 - v.1, by omega⟩, by dsimp only; omega⟩
      dsimp only at hβu
      omega

/-- Extract the left prefix `(σ_0, ..., σ_{v-1})` of `σ : InversionSequence (n + 1)`. -/
@[expose] def fixedSplitLeft {n : ℕ} (σ : InversionSequence (n + 1)) (v : Fin (n + 1)) :
    InversionSequence v.1 :=
  ofBound (fun i : Fin v.1 ↦ (σ ⟨i.1, i.isLt.trans v.isLt⟩ : ℕ))
    (fun i ↦ val_le_coe σ ⟨i.1, i.isLt.trans v.isLt⟩)

theorem fixedSplitLeft_def {n : ℕ} (σ : InversionSequence (n + 1)) (v : Fin (n + 1)) :
    fixedSplitLeft σ v =
      ofBound (fun i : Fin v.1 ↦ (σ ⟨i.1, i.isLt.trans v.isLt⟩ : ℕ))
        (fun i ↦ val_le_coe σ ⟨i.1, i.isLt.trans v.isLt⟩) := rfl

@[simp, grind =]
theorem val_fixedSplitLeft {n : ℕ} (σ : InversionSequence (n + 1)) (v : Fin (n + 1))
    (i : Fin v.1) :
    (fixedSplitLeft σ v i : ℕ) = (σ ⟨i.1, i.isLt.trans v.isLt⟩ : ℕ) := rfl

/-- Left block of a fixed point belongs to `FP_v`. -/
theorem fixedSplitLeft_mem_invSeqFixedPoints {n : ℕ} {σ : InversionSequence (n + 1)}
    (hσ : σ ∈ invSeqFixedPoints (n + 1)) (v : Fin (n + 1)) :
    fixedSplitLeft σ v ∈ invSeqFixedPoints v.1 := by
  rw [mem_invSeqFixedPoints_iff_avoids101_and_isValueSaturated, isValueSaturated_iff] at hσ ⊢
  refine ⟨?_, ?_⟩
  · rw [avoids101_iff]
    intro a b c hab hbc ⟨hac, hbc_lt⟩
    simp only [val_fixedSplitLeft] at hac hbc_lt
    exact (avoids101_iff _).mp hσ.1
      ⟨a.1, a.isLt.trans v.isLt⟩ ⟨b.1, b.isLt.trans v.isLt⟩ ⟨c.1, c.isLt.trans v.isLt⟩
      hab hbc ⟨hac, hbc_lt⟩
  · intro u ⟨p, hp⟩
    rw [val_fixedSplitLeft] at hp ⊢
    exact hσ.2 ⟨u.1, u.isLt.trans v.isLt⟩ ⟨⟨p.1, p.isLt.trans v.isLt⟩, hp⟩

/-- For `σ ∈ FP_{n+1}` with `v = σ_n`, every entry at position `i ≥ v` is at least `v`. -/
theorem le_of_mem_invSeqFixedPoints_of_last_eq {n : ℕ} {σ : InversionSequence (n + 1)}
    (hσ : σ ∈ invSeqFixedPoints (n + 1)) {i : Fin (n + 1)}
    (hi : (σ (Fin.last n) : ℕ) ≤ i.1) :
    (σ (Fin.last n) : ℕ) ≤ (σ i : ℕ) := by
  rw [mem_invSeqFixedPoints_iff_avoids101_and_isValueSaturated, isValueSaturated_iff] at hσ
  let v : Fin (n + 1) :=
    ⟨(σ (Fin.last n) : ℕ), (val_le_coe σ (Fin.last n)).trans_lt (Fin.last n).2⟩
  have hσv : (σ v : ℕ) = v.1 := hσ.2 v ⟨Fin.last n, rfl⟩
  rcases eq_or_lt_of_le hi with hvi | hvi
  · have : i = v := Fin.ext hvi.symm
    subst this
    exact hσv.ge
  · rcases eq_or_lt_of_le (show i.1 ≤ n from Nat.le_of_lt_succ i.2) with hin | hin
    · have : i = Fin.last n := Fin.ext hin
      subst this
      exact le_rfl
    · by_contra hlt
      have hlt' : (σ i : ℕ) < (σ (Fin.last n) : ℕ) := not_le.mp hlt
      exact (avoids101_iff _).mp hσ.1 v i (Fin.last n)
        (Fin.lt_def.mpr hvi) (Fin.lt_def.mpr hin) ⟨hσv, hlt'⟩

/-- Extract the shifted right block `(σ_v - v, ..., σ_n - v)` of `σ : InversionSequence (n + 1)`
with `v = σ_n`. -/
@[expose] def fixedSplitRight {n : ℕ} (σ : InversionSequence (n + 1)) :
    InversionSequence (n - (σ (Fin.last n) : ℕ) + 1) :=
  let v := (σ (Fin.last n) : ℕ)
  ofBound
    (fun j : Fin (n - v + 1) ↦ (σ ⟨v + j.1, by have := j.isLt; omega⟩ : ℕ) - v)
    (fun j ↦ by
      have hle := val_le_coe σ ⟨v + j.1, by have := j.isLt; omega⟩
      dsimp only at hle
      omega)

theorem fixedSplitRight_def {n : ℕ} (σ : InversionSequence (n + 1)) :
    fixedSplitRight σ =
      let v := (σ (Fin.last n) : ℕ)
      ofBound
        (fun j : Fin (n - v + 1) ↦ (σ ⟨v + j.1, by have := j.isLt; omega⟩ : ℕ) - v)
        (fun j ↦ by
          have hle := val_le_coe σ ⟨v + j.1, by have := j.isLt; omega⟩
          dsimp only at hle
          omega) := rfl

@[simp, grind =]
theorem val_fixedSplitRight {n : ℕ} (σ : InversionSequence (n + 1))
    (j : Fin (n - (σ (Fin.last n) : ℕ) + 1)) :
    (fixedSplitRight σ j : ℕ) =
      (σ ⟨(σ (Fin.last n) : ℕ) + j.1, by have := j.isLt; omega⟩ : ℕ) -
        (σ (Fin.last n) : ℕ) := rfl

/-- The right block of `σ ∈ FP_{n+1}` lies in `FP_{n+1-v}` and ends in `0`. -/
theorem fixedSplitRight_mem_invSeqFixedPoints {n : ℕ} {σ : InversionSequence (n + 1)}
    (hσ : σ ∈ invSeqFixedPoints (n + 1)) :
    fixedSplitRight σ ∈ invSeqFixedPoints (n - (σ (Fin.last n) : ℕ) + 1) ∧
      (fixedSplitRight σ (Fin.last (n - (σ (Fin.last n) : ℕ))) : ℕ) = 0 := by
  have hv_le : (σ (Fin.last n) : ℕ) ≤ n := by simpa using val_le_coe σ (Fin.last n)
  have hge_all : ∀ j : Fin (n - (σ (Fin.last n) : ℕ) + 1),
      (σ (Fin.last n) : ℕ) ≤ (σ ⟨(σ (Fin.last n) : ℕ) + j.1, by have := j.isLt; omega⟩ : ℕ) :=
    fun j ↦ le_of_mem_invSeqFixedPoints_of_last_eq hσ (by dsimp only; omega)
  have hσ_char := (mem_invSeqFixedPoints_iff_avoids101_and_isValueSaturated σ).mp hσ
  have hσ_sat := isValueSaturated_iff.mp hσ_char.2
  refine ⟨(mem_invSeqFixedPoints_iff_avoids101_and_isValueSaturated _).mpr
    ⟨?_, isValueSaturated_iff.mpr ?_⟩, ?_⟩
  · rw [avoids101_iff]
    intro a b c hab hbc ⟨hac, hbc_lt⟩
    simp only [val_fixedSplitRight] at hac hbc_lt
    have ha := hge_all a
    have hb := hge_all b
    have hc := hge_all c
    have hab' : a.1 < b.1 := hab
    have hbc' : b.1 < c.1 := hbc
    exact (avoids101_iff _).mp hσ_char.1
      ⟨(σ (Fin.last n) : ℕ) + a.1, by have := a.isLt; omega⟩
      ⟨(σ (Fin.last n) : ℕ) + b.1, by have := b.isLt; omega⟩
      ⟨(σ (Fin.last n) : ℕ) + c.1, by have := c.isLt; omega⟩
      (Fin.lt_def.mpr (by dsimp only; omega)) (Fin.lt_def.mpr (by dsimp only; omega))
      ⟨by dsimp only; omega, by dsimp only; omega⟩
  · intro w ⟨p, hp⟩
    rw [val_fixedSplitRight] at hp ⊢
    have hp_ge := hge_all p
    have hw_lt : (σ (Fin.last n) : ℕ) + w.1 < n + 1 := by have := w.isLt; omega
    have hp_lt : (σ (Fin.last n) : ℕ) + p.1 < n + 1 := by have := p.isLt; omega
    have hvu := hσ_sat ⟨(σ (Fin.last n) : ℕ) + w.1, hw_lt⟩
      ⟨⟨(σ (Fin.last n) : ℕ) + p.1, hp_lt⟩, by dsimp only; omega⟩
    dsimp only at hvu
    omega
  · rw [val_fixedSplitRight]
    have heq : (⟨(σ (Fin.last n) : ℕ) + (Fin.last (n - (σ (Fin.last n) : ℕ))).1,
        by simp only [Fin.val_last]; omega⟩ : Fin (n + 1)) = Fin.last n := by
      ext
      simp only [Fin.val_last]
      omega
    rw [heq]
    omega

private lemma fixedSigmaPair_eq_of_eq {n : ℕ} {v' v : Fin (n + 1)} (hv : v' = v)
    {L' : {α : InversionSequence v'.1 // α ∈ invSeqFixedPoints v'.1}}
    {R' : {β : InversionSequence (n - v'.1 + 1) //
      β ∈ invSeqFixedPoints (n - v'.1 + 1) ∧ (β (Fin.last (n - v'.1)) : ℕ) = 0}}
    {L : {α : InversionSequence v.1 // α ∈ invSeqFixedPoints v.1}}
    {R : {β : InversionSequence (n - v.1 + 1) //
      β ∈ invSeqFixedPoints (n - v.1 + 1) ∧ (β (Fin.last (n - v.1)) : ℕ) = 0}}
    (hL : ∀ i j, i.1 = j.1 → (L'.1 i : ℕ) = (L.1 j : ℕ))
    (hR : ∀ i j, i.1 = j.1 → (R'.1 i : ℕ) = (R.1 j : ℕ)) :
    (⟨v', L', R'⟩ : Σ w : Fin (n + 1),
      {α : InversionSequence w.1 // α ∈ invSeqFixedPoints w.1} ×
      {β : InversionSequence (n - w.1 + 1) //
        β ∈ invSeqFixedPoints (n - w.1 + 1) ∧ (β (Fin.last (n - w.1)) : ℕ) = 0}) =
      ⟨v, L, R⟩ := by
  subst hv
  congr 1
  exact Prod.ext (Subtype.ext (funext fun i ↦ Fin.ext (hL i i rfl)))
    (Subtype.ext (funext fun i ↦ Fin.ext (hR i i rfl)))

/-- `lem:fixed_decomposition`: explicit decomposition bijection between `FP_{n+1}` and pairs
`(α ∈ FP_v, β ∈ FP_{n+1-v})` with `β` ending in `0`, indexed by `v = σ_n : Fin (n + 1)`. -/
@[expose] def fixedPointSplitEquiv (n : ℕ) :
    {σ : InversionSequence (n + 1) // σ ∈ invSeqFixedPoints (n + 1)} ≃
      Σ v : Fin (n + 1),
        {α : InversionSequence v.1 // α ∈ invSeqFixedPoints v.1} ×
        {β : InversionSequence (n - v.1 + 1) //
          β ∈ invSeqFixedPoints (n - v.1 + 1) ∧ (β (Fin.last (n - v.1)) : ℕ) = 0} where
  toFun σ :=
    let v : Fin (n + 1) :=
      ⟨(σ.1 (Fin.last n) : ℕ), (val_le_coe σ.1 (Fin.last n)).trans_lt (Fin.last n).2⟩
    ⟨v,
      ⟨fixedSplitLeft σ.1 v, fixedSplitLeft_mem_invSeqFixedPoints σ.2 v⟩,
      ⟨fixedSplitRight σ.1, fixedSplitRight_mem_invSeqFixedPoints σ.2⟩⟩
  invFun p :=
    ⟨fixedJoin p.1 p.2.1.1 p.2.2.1, fixedJoin_mem_invSeqFixedPoints p.1 p.2.1.2 p.2.2.2.1⟩
  left_inv σ := Subtype.ext <| funext fun i ↦ Fin.ext <| by
    let v : Fin (n + 1) :=
      ⟨(σ.1 (Fin.last n) : ℕ), (val_le_coe σ.1 (Fin.last n)).trans_lt (Fin.last n).2⟩
    change (fixedJoin v (fixedSplitLeft σ.1 v) (fixedSplitRight σ.1) i : ℕ) = (σ.1 i : ℕ)
    by_cases hi : i.1 < v.1
    · rw [val_fixedJoin_lt v _ _ hi, val_fixedSplitLeft]
    · have hge : v.1 ≤ i.1 := not_lt.mp hi
      rw [val_fixedJoin_ge v _ _ hge, val_fixedSplitRight]
      have hge' : (σ.1 (Fin.last n) : ℕ) ≤ i.1 := hge
      have hge_val := le_of_mem_invSeqFixedPoints_of_last_eq σ.2 hge'
      have hidx :
          (⟨(σ.1 (Fin.last n) : ℕ) +
              (⟨i.1 - v.1, by dsimp only [v] at hge ⊢; omega⟩ :
                Fin (n - (σ.1 (Fin.last n) : ℕ) + 1)).1,
            by dsimp only [v] at hge ⊢; omega⟩ : Fin (n + 1)) = i :=
        Fin.ext (by dsimp only [v] at hge ⊢; omega)
      have hcongr := congrArg (fun x : Fin (n + 1) ↦ (σ.1 x : ℕ)) hidx
      dsimp only [v] at hcongr ⊢
      omega
  right_inv p := by
    rcases p with ⟨v, ⟨α, hα⟩, ⟨β, hβ, hβ0⟩⟩
    let τ := fixedJoin v α β
    have hτ_last : (τ (Fin.last n) : ℕ) = v.1 := by
      dsimp only [τ]
      rw [val_fixedJoin_last, hβ0, add_zero]
    have hv :
        (⟨(τ (Fin.last n) : ℕ),
          (val_le_coe τ (Fin.last n)).trans_lt (Fin.last n).2⟩ : Fin (n + 1)) = v :=
      Fin.ext hτ_last
    refine fixedSigmaPair_eq_of_eq hv (fun i j hij ↦ ?_) (fun i j hij ↦ ?_)
    · change (fixedSplitLeft τ _ i : ℕ) = (α j : ℕ)
      rw [val_fixedSplitLeft]
      have hi : i.1 < v.1 := by rw [hij]; exact j.isLt
      change (τ ⟨i.1, _⟩ : ℕ) = (α j : ℕ)
      rw [show (τ ⟨i.1, _⟩ : ℕ) = (fixedJoin v α β ⟨i.1, _⟩ : ℕ) from rfl,
        val_fixedJoin_lt v α β hi]
      exact congrArg (fun x : Fin v.1 ↦ (α x : ℕ)) (Fin.ext hij)
    · change (fixedSplitRight τ i : ℕ) = (β j : ℕ)
      rw [val_fixedSplitRight]
      have heq1 : (τ (Fin.last n) : ℕ) + i.1 = v.1 + j.1 := by
        rw [hij]
        exact congrArg (· + j.1) hτ_last
      have hidx :
          (⟨(τ (Fin.last n) : ℕ) + i.1, by have := i.isLt; omega⟩ : Fin (n + 1)) =
            ⟨v.1 + j.1, by have := j.isLt; omega⟩ := Fin.ext heq1
      have hval := congrArg (fun x : Fin (n + 1) ↦ (τ x : ℕ)) hidx
      dsimp only at hval
      have hsub :
          (τ ⟨v.1 + j.1, by have := j.isLt; omega⟩ : ℕ) - (τ (Fin.last n) : ℕ) =
            (τ ⟨v.1 + j.1, by have := j.isLt; omega⟩ : ℕ) - v.1 :=
        congrArg (_ - ·) hτ_last
      rw [hval, hsub, show τ = fixedJoin v α β from rfl,
        val_fixedJoin_ge v α β (Nat.le_add_right v.1 j.1)]
      have hind : (⟨v.1 + j.1 - v.1, by have := j.isLt; omega⟩ : Fin (n - v.1 + 1)) = j :=
        Fin.ext (by dsimp only; omega)
      rw [hind]
      omega

/-- Append a trailing `0` to an inversion sequence `ρ : InversionSequence n`. -/
@[expose] def appendZero {n : ℕ} (ρ : InversionSequence n) : InversionSequence (n + 1) :=
  ofBound (fun i : Fin (n + 1) ↦ if hi : i.1 < n then (ρ ⟨i.1, hi⟩ : ℕ) else 0)
    (fun i ↦ by
      split_ifs with hi
      · exact val_le_coe ρ ⟨i.1, hi⟩
      · exact Nat.zero_le _)

theorem appendZero_def {n : ℕ} (ρ : InversionSequence n) :
    appendZero ρ =
      ofBound (fun i : Fin (n + 1) ↦ if hi : i.1 < n then (ρ ⟨i.1, hi⟩ : ℕ) else 0)
        (fun i ↦ by
          split_ifs with hi
          · exact val_le_coe ρ ⟨i.1, hi⟩
          · exact Nat.zero_le _) := rfl

@[simp, grind =]
theorem val_appendZero_lt {n : ℕ} (ρ : InversionSequence n) {i : Fin (n + 1)} (hi : i.1 < n) :
    (appendZero ρ i : ℕ) = (ρ ⟨i.1, hi⟩ : ℕ) := by
  simp [appendZero, hi]

@[simp, grind =]
theorem val_appendZero_last {n : ℕ} (ρ : InversionSequence n) :
    (appendZero ρ (Fin.last n) : ℕ) = 0 := by
  simp [appendZero]

/-- Drop the final entry of `σ : InversionSequence (n + 1)`. -/
@[expose] def initSeq {n : ℕ} (σ : InversionSequence (n + 1)) : InversionSequence n :=
  ofBound (fun i : Fin n ↦ (σ i.castSucc : ℕ)) (fun i ↦ val_le_coe σ i.castSucc)

theorem initSeq_def {n : ℕ} (σ : InversionSequence (n + 1)) :
    initSeq σ =
      ofBound (fun i : Fin n ↦ (σ i.castSucc : ℕ)) (fun i ↦ val_le_coe σ i.castSucc) := rfl

@[simp, grind =]
theorem val_initSeq {n : ℕ} (σ : InversionSequence (n + 1)) (i : Fin n) :
    (initSeq σ i : ℕ) = (σ i.castSucc : ℕ) := rfl

theorem appendZero_mem_invSeqFixedPoints {n : ℕ} {ρ : InversionSequence n}
    (hρ : ρ ∈ invSeqFixedPoints n) :
    appendZero ρ ∈ invSeqFixedPoints (n + 1) ∧ (appendZero ρ (Fin.last n) : ℕ) = 0 := by
  rw [mem_invSeqFixedPoints_iff_avoids101_and_isValueSaturated, isValueSaturated_iff] at hρ ⊢
  refine ⟨⟨?_, ?_⟩, val_appendZero_last ρ⟩
  · rw [avoids101_iff]
    intro a b c hab hbc ⟨hac, hbc_lt⟩
    have hc_lt : c.1 < n := by
      by_contra hge
      have hclast : c = Fin.last n := by
        ext
        simp only [Fin.val_last]
        have := c.isLt
        omega
      subst hclast
      rw [val_appendZero_last] at hbc_lt
      omega
    have hab' : a.1 < b.1 := hab
    have hbc' : b.1 < c.1 := hbc
    have ha_lt : a.1 < n := (hab'.trans hbc').trans hc_lt
    have hb_lt : b.1 < n := hbc'.trans hc_lt
    rw [val_appendZero_lt ρ ha_lt, val_appendZero_lt ρ hc_lt] at hac
    rw [val_appendZero_lt ρ hb_lt, val_appendZero_lt ρ hc_lt] at hbc_lt
    exact (avoids101_iff _).mp hρ.1 ⟨a.1, ha_lt⟩ ⟨b.1, hb_lt⟩ ⟨c.1, hc_lt⟩
      hab hbc ⟨hac, hbc_lt⟩
  · intro v ⟨p, hp⟩
    by_cases hv : v.1 = 0
    · have hv0 : v = 0 := Fin.ext hv
      subst hv0
      have h0 := val_zero (appendZero ρ) (Nat.succ_pos n)
      exact h0.trans hv.symm
    · have hp_lt : p.1 < n := by
        by_contra hge
        have hplast : p = Fin.last n := by
          ext
          simp only [Fin.val_last]
          have := p.isLt
          omega
        subst hplast
        rw [val_appendZero_last] at hp
        exact hv hp.symm
      rw [val_appendZero_lt ρ hp_lt] at hp
      have hv_lt : v.1 < n := by
        have hlt := (val_le_coe ρ ⟨p.1, hp_lt⟩).trans_lt hp_lt
        dsimp only at hlt
        omega
      rw [val_appendZero_lt ρ hv_lt]
      exact hρ.2 ⟨v.1, hv_lt⟩ ⟨⟨p.1, hp_lt⟩, hp⟩

theorem initSeq_mem_invSeqFixedPoints {n : ℕ} {σ : InversionSequence (n + 1)}
    (hσ : σ ∈ invSeqFixedPoints (n + 1)) :
    initSeq σ ∈ invSeqFixedPoints n := by
  rw [mem_invSeqFixedPoints_iff_avoids101_and_isValueSaturated, isValueSaturated_iff] at hσ ⊢
  refine ⟨?_, ?_⟩
  · rw [avoids101_iff]
    intro a b c hab hbc ⟨hac, hbc_lt⟩
    simp only [val_initSeq] at hac hbc_lt
    exact (avoids101_iff _).mp hσ.1 a.castSucc b.castSucc c.castSucc hab hbc ⟨hac, hbc_lt⟩
  · intro v ⟨p, hp⟩
    rw [val_initSeq] at hp ⊢
    exact hσ.2 v.castSucc ⟨p.castSucc, hp⟩

/-- `lem:fixed_ending_zero`: `ρ ↦ (ρ, 0)` is a bijection from `FP_n` onto zero-ending elements
of `FP_{n+1}`. -/
@[expose] def fixedPointAppendZeroEquiv (n : ℕ) :
    {ρ : InversionSequence n // ρ ∈ invSeqFixedPoints n} ≃
      {σ : InversionSequence (n + 1) //
        σ ∈ invSeqFixedPoints (n + 1) ∧ (σ (Fin.last n) : ℕ) = 0} where
  toFun ρ := ⟨appendZero ρ.1, appendZero_mem_invSeqFixedPoints ρ.2⟩
  invFun σ := ⟨initSeq σ.1, initSeq_mem_invSeqFixedPoints σ.2.1⟩
  left_inv ρ := Subtype.ext <| funext fun i ↦ Fin.ext <| by
    rw [val_initSeq, val_appendZero_lt ρ.1 i.isLt]
    rfl
  right_inv σ := Subtype.ext <| funext fun i ↦ Fin.ext <| by
    by_cases hi : i.1 < n
    · rw [val_appendZero_lt _ hi, val_initSeq]
      exact congrArg (fun x : Fin (n + 1) ↦ (σ.1 x : ℕ)) (Fin.ext rfl)
    · have hilast : i = Fin.last n := by
        ext
        simp only [Fin.val_last]
        have := i.isLt
        omega
      subst hilast
      rw [val_appendZero_last, σ.2.2]

/-- `thm:catalan_enumeration`: $|FP_n| = C_n$ for every $n \ge 0$. -/
theorem card_invSeqFixedPoints (n : ℕ) : (invSeqFixedPoints n).card = catalan n := by
  rw [← Fintype.card_coe]
  induction n using Nat.strongRecOn with
  | ind n ih =>
    cases n with
    | zero =>
      have : Unique {σ : InversionSequence 0 // σ ∈ invSeqFixedPoints 0} :=
        ⟨⟨⟨⊥, mem_invSeqFixedPoints.mpr (funext fun x ↦ Fin.elim0 x)⟩⟩,
          fun _ ↦ Subtype.ext (funext fun x ↦ Fin.elim0 x)⟩
      rw [Fintype.card_unique, catalan_zero]
    | succ m =>
      let e := (fixedPointSplitEquiv m).trans
        (Equiv.sigmaCongrRight fun v : Fin (m + 1) ↦
          Equiv.prodCongr (Equiv.refl _)
            (fixedPointAppendZeroEquiv (m - v.1)).symm)
      rw [Fintype.card_congr e, Fintype.card_sigma, catalan_succ]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Fintype.card_prod, ih v.1 v.isLt, ih (m - v.1) (by omega)]

/-- Binomial-coefficient form of `thm:catalan_enumeration`:
$|FP_n| = \frac{1}{n + 1}\binom{2n}{n}$. -/
theorem card_invSeqFixedPoints_eq_centralBinom_div (n : ℕ) :
    (invSeqFixedPoints n).card = Nat.centralBinom n / (n + 1) := by
  rw [card_invSeqFixedPoints, catalan_eq_centralBinom_div]

end DecompositionAndCatalan

section DyckBijection

private lemma dyck_split_inv {n : ℕ} (v : Fin (n + 1)) (A : {p : DyckWord // p.semilength = v.1})
    (B : {p : DyckWord // p.semilength = n - v.1}) :
    (A.1.nest + B.1).insidePart = A.1 ∧ (A.1.nest + B.1).outsidePart = B.1 := by
  have hne : A.1.nest ≠ 0 := DyckWord.nest_ne_zero
  refine ⟨?_, ?_⟩
  · rw [DyckWord.insidePart_add hne, DyckWord.insidePart_nest]
  · rw [DyckWord.outsidePart_add hne, DyckWord.outsidePart_nest, zero_add]

private lemma dyck_pair_eq_of_eq {n : ℕ} {v' v : Fin (n + 1)} (hv : v' = v)
    {A' : {p : DyckWord // p.semilength = v'.1}}
    {B' : {p : DyckWord // p.semilength = n - v'.1}}
    {A : {p : DyckWord // p.semilength = v.1}}
    {B : {p : DyckWord // p.semilength = n - v.1}}
    (hA : A'.1 = A.1) (hB : B'.1 = B.1) :
    (⟨v', A', B'⟩ : Σ w : Fin (n + 1),
      {p : DyckWord // p.semilength = w.1} × {p : DyckWord // p.semilength = n - w.1}) =
      ⟨v, A, B⟩ := by
  subst hv
  congr 1
  exact Prod.ext (Subtype.ext hA) (Subtype.ext hB)

/-- First-return decomposition equivalence for Dyck words of semilength `n + 1`, sending
`(v, A, B)` to `U A D B` (`A.nest + B`). -/
@[expose] def dyckWordSplitEquiv (n : ℕ) :
    (Σ v : Fin (n + 1),
      {A : DyckWord // A.semilength = v.1} × {B : DyckWord // B.semilength = n - v.1}) ≃
      {P : DyckWord // P.semilength = n + 1} where
  toFun p := ⟨p.2.1.1.nest + p.2.2.1, by
    rw [DyckWord.semilength_add, DyckWord.semilength_nest, p.2.1.2, p.2.2.2]
    have := p.1.isLt
    omega⟩
  invFun P :=
    have hne : P.1 ≠ 0 := fun h0 ↦ by
      have hs := P.2
      rw [h0, DyckWord.semilength_zero] at hs
      omega
    have hsum := DyckWord.semilength_insidePart_add_semilength_outsidePart_add_one hne
    have hlt : P.1.insidePart.semilength < n + 1 := by omega
    ⟨⟨P.1.insidePart.semilength, hlt⟩,
      ⟨P.1.insidePart, rfl⟩,
      ⟨P.1.outsidePart, by dsimp only; omega⟩⟩
  left_inv p := by
    rcases p with ⟨v, ⟨A, hA⟩, ⟨B, hB⟩⟩
    obtain ⟨hin, hout⟩ := dyck_split_inv v ⟨A, hA⟩ ⟨B, hB⟩
    have hv : (⟨(A.nest + B).insidePart.semilength, by
        rw [hin, hA]; exact v.isLt⟩ : Fin (n + 1)) = v :=
      Fin.ext (by dsimp only; rw [hin, hA])
    exact dyck_pair_eq_of_eq hv hin hout
  right_inv P := Subtype.ext <| by
    have hne : P.1 ≠ 0 := fun h0 ↦ by
      have hs := P.2
      rw [h0, DyckWord.semilength_zero] at hs
      omega
    exact DyckWord.nest_insidePart_add_outsidePart hne

/-- `thm:fixed_dyck_bijection`: explicit recursive bijection `Φ : FP_n → 𝒟_n` sending
`∅ ↦ ∅` and `σ ↦ U Φ(α) D Φ(γ)` under the fixed-point block decomposition of
`lem:fixed_decomposition` and `lem:fixed_ending_zero`. -/
@[expose] def fixedPointEquivDyckWord :
    (n : ℕ) →
      {σ : InversionSequence n // σ ∈ invSeqFixedPoints n} ≃
        {p : DyckWord // p.semilength = n}
  | 0 =>
    { toFun := fun _ ↦ ⟨0, rfl⟩
      invFun := fun _ ↦ ⟨⊥, mem_invSeqFixedPoints.mpr (funext fun x ↦ Fin.elim0 x)⟩
      left_inv := fun _ ↦ Subtype.ext (funext fun x ↦ Fin.elim0 x)
      right_inv := fun p ↦ Subtype.ext <| by
        have hlen : p.1.toList.length = 0 := by
          rw [← DyckWord.two_mul_semilength_eq_length, p.2]
        exact (DyckWord.toList_eq_nil.mp (List.eq_nil_of_length_eq_zero hlen)).symm }
  | n + 1 =>
    (fixedPointSplitEquiv n).trans <|
      (Equiv.sigmaCongrRight fun v : Fin (n + 1) ↦
        have hv : v.1 < n + 1 := v.isLt
        have hr : n - v.1 < n + 1 := by omega
        Equiv.prodCongr (fixedPointEquivDyckWord v.1)
          ((fixedPointAppendZeroEquiv (n - v.1)).symm.trans
            (fixedPointEquivDyckWord (n - v.1)))).trans
      (dyckWordSplitEquiv n)
termination_by n => n

@[simp, grind =]
theorem fixedPointEquivDyckWord_zero
    (σ : {σ : InversionSequence 0 // σ ∈ invSeqFixedPoints 0}) :
    (fixedPointEquivDyckWord 0 σ).1 = 0 := by
  rw [fixedPointEquivDyckWord]
  rfl

theorem fixedPointEquivDyckWord_succ (n : ℕ)
    (σ : {σ : InversionSequence (n + 1) // σ ∈ invSeqFixedPoints (n + 1)}) :
    let v : Fin (n + 1) :=
      ⟨(σ.1 (Fin.last n) : ℕ), (val_le_coe σ.1 (Fin.last n)).trans_lt (Fin.last n).2⟩
    let α : {ρ : InversionSequence v.1 // ρ ∈ invSeqFixedPoints v.1} :=
      ⟨fixedSplitLeft σ.1 v, fixedSplitLeft_mem_invSeqFixedPoints σ.2 v⟩
    let γ : {ρ : InversionSequence (n - v.1) // ρ ∈ invSeqFixedPoints (n - v.1)} :=
      ⟨initSeq (fixedSplitRight σ.1),
        initSeq_mem_invSeqFixedPoints (fixedSplitRight_mem_invSeqFixedPoints σ.2).1⟩
    (fixedPointEquivDyckWord (n + 1) σ).1 =
      (fixedPointEquivDyckWord v.1 α).1.nest + (fixedPointEquivDyckWord (n - v.1) γ).1 := by
  rw [fixedPointEquivDyckWord]
  simp only [Equiv.trans_apply, Equiv.sigmaCongrRight_apply, Equiv.prodCongr_apply]
  rfl

private lemma dyckWord_congr_val {n m : ℕ} (hnm : n = m)
    {σ : {ρ : InversionSequence n // ρ ∈ invSeqFixedPoints n}}
    {τ : {ρ : InversionSequence m // ρ ∈ invSeqFixedPoints m}}
    (h : ∀ i : Fin n, (σ.1 i : ℕ) = (τ.1 ⟨i.1, hnm ▸ i.isLt⟩ : ℕ)) :
    (fixedPointEquivDyckWord n σ).1 = (fixedPointEquivDyckWord m τ).1 := by
  subst hnm
  exact congrArg (fun x ↦ (fixedPointEquivDyckWord n x).1)
    (Subtype.ext (funext fun i ↦ Fin.ext (h i)))

private lemma fixedPointEquivDyckWord_succ_eq {m n v0 r : ℕ}
    (hm : m = n + 1) (hr : r = n - v0)
    (σ : {ρ : InversionSequence m // ρ ∈ invSeqFixedPoints m})
    (hv0 : (σ.1 ⟨n, by omega⟩ : ℕ) = v0) (hv0_lt : v0 < n + 1)
    (α : {ρ : InversionSequence v0 // ρ ∈ invSeqFixedPoints v0})
    (hα : ∀ i : Fin v0, (σ.1 ⟨i.1, hm ▸ i.isLt.trans hv0_lt⟩ : ℕ) = (α.1 i : ℕ))
    (γ : {ρ : InversionSequence r // ρ ∈ invSeqFixedPoints r})
    (hγ : ∀ i : Fin r,
      (σ.1 ⟨v0 + i.1, by have := i.isLt; omega⟩ : ℕ) - v0 = (γ.1 i : ℕ)) :
    (fixedPointEquivDyckWord m σ).1 =
      (fixedPointEquivDyckWord v0 α).1.nest + (fixedPointEquivDyckWord r γ).1 := by
  subst hm hr
  have hs := fixedPointEquivDyckWord_succ n σ
  dsimp only at hs
  rw [hs]
  refine congrArg₂ (fun x y : DyckWord ↦ x.nest + y) ?_ ?_
  · refine dyckWord_congr_val hv0 fun i ↦ ?_
    rw [val_fixedSplitLeft]
    exact hα ⟨i.1, hv0 ▸ i.isLt⟩
  · have hv0' : (σ.1 (Fin.last n) : ℕ) = v0 := hv0
    refine dyckWord_congr_val (congrArg (n - ·) hv0') fun i ↦ ?_
    rw [val_initSeq, val_fixedSplitRight]
    have hge : v0 ≤ n := Nat.le_of_lt_succ hv0_lt
    have hbound : (σ.1 (Fin.last n) : ℕ) + i.castSucc.1 < n + 1 := by
      have hi1 : i.1 < n - v0 := by rw [← hv0']; exact i.isLt
      simp only [Fin.val_castSucc]
      omega
    have hbound' : v0 + i.1 < n + 1 := by
      have hi1 : i.1 < n - v0 := by rw [← hv0']; exact i.isLt
      omega
    have heq :
        (⟨(σ.1 (Fin.last n) : ℕ) + i.castSucc.1, hbound⟩ : Fin (n + 1)) =
          ⟨v0 + i.1, hbound'⟩ := by
      ext
      simp only [Fin.val_castSucc]
      exact congrArg (· + i.1) hv0'
    have hval := congrArg (fun x : Fin (n + 1) ↦ (σ.1 x : ℕ)) heq
    have hsub :
        (σ.1 ⟨v0 + i.1, hbound'⟩ : ℕ) - (σ.1 (Fin.last n) : ℕ) =
          (σ.1 ⟨v0 + i.1, hbound'⟩ : ℕ) - v0 :=
      congrArg (_ - ·) hv0'
    rw [hval, hsub]
    exact hγ ⟨i.1, (congrArg (n - ·) hv0') ▸ i.isLt⟩

/-- Figure 1 (`fig:Dyck_path`) verification: the sequence `(0, 1, 1, 3, 3, 5, 6, 3, 3)` lies in
`FP_9`, decomposes at `v = 3` into `α = (0, 1, 1) ∈ FP_3` and `γ = (0, 0, 2, 3, 0) ∈ FP_5`,
and maps under `Φ` to the `18`-step Dyck path `U Φ(0,1,1) D Φ(0,0,2,3,0)`. -/
theorem example_fixedPoint_dyck_nine :
    let σ : InversionSequence 9 :=
      ofBound ![0, 1, 1, 3, 3, 5, 6, 3, 3] (fun i ↦ by fin_cases i <;> decide)
    let α : InversionSequence 3 :=
      ofBound ![0, 1, 1] (fun i ↦ by fin_cases i <;> decide)
    let γ : InversionSequence 5 :=
      ofBound ![0, 0, 2, 3, 0] (fun i ↦ by fin_cases i <;> decide)
    ∃ (hσ : σ ∈ invSeqFixedPoints 9) (hα : α ∈ invSeqFixedPoints 3)
      (hγ : γ ∈ invSeqFixedPoints 5),
      (fixedPointEquivDyckWord 9 ⟨σ, hσ⟩).1 =
        (fixedPointEquivDyckWord 3 ⟨α, hα⟩).1.nest +
          (fixedPointEquivDyckWord 5 ⟨γ, hγ⟩).1 ∧
      (fixedPointEquivDyckWord 9 ⟨σ, hσ⟩).1.toList =
        [.U, .U, .U, .D, .D, .U, .D, .D, .U, .D, .U, .U, .U, .D, .U, .D, .D, .D] := by
  intro σ α γ
  have hσ : σ ∈ invSeqFixedPoints 9 := by
    rw [mem_invSeqFixedPoints]; ext i; rw [val_invSeqTheta]; fin_cases i <;> decide
  have hα : α ∈ invSeqFixedPoints 3 := by
    rw [mem_invSeqFixedPoints]; ext i; rw [val_invSeqTheta]; fin_cases i <;> decide
  have hγ : γ ∈ invSeqFixedPoints 5 := by
    rw [mem_invSeqFixedPoints]; ext i; rw [val_invSeqTheta]; fin_cases i <;> decide
  have htop :
      (fixedPointEquivDyckWord 9 ⟨σ, hσ⟩).1 =
        (fixedPointEquivDyckWord 3 ⟨α, hα⟩).1.nest +
          (fixedPointEquivDyckWord 5 ⟨γ, hγ⟩).1 :=
    fixedPointEquivDyckWord_succ_eq (m := 9) (n := 8) (v0 := 3) (r := 5) rfl rfl
      ⟨σ, hσ⟩ rfl (by decide)
      ⟨α, hα⟩ (fun i ↦ by fin_cases i <;> rfl) ⟨γ, hγ⟩ (fun i ↦ by fin_cases i <;> rfl)
  refine ⟨hσ, hα, hγ, htop, ?_⟩
  let s0 : {ρ : InversionSequence 0 // ρ ∈ invSeqFixedPoints 0} :=
    ⟨⊥, mem_invSeqFixedPoints.mpr (funext fun x ↦ Fin.elim0 x)⟩
  let s1 : InversionSequence 1 := ofBound ![0] (fun i ↦ by fin_cases i; decide)
  have hs1 : s1 ∈ invSeqFixedPoints 1 := by
    rw [mem_invSeqFixedPoints]; ext i; rw [val_invSeqTheta]; fin_cases i; decide
  have hΦ1_word : (fixedPointEquivDyckWord 1 ⟨s1, hs1⟩).1 = (0 : DyckWord).nest + 0 := by
    have h := fixedPointEquivDyckWord_succ_eq (m := 1) (n := 0) (v0 := 0) (r := 0) rfl rfl
      ⟨s1, hs1⟩ rfl (by decide) s0 (fun i ↦ Fin.elim0 i) s0 (fun i ↦ Fin.elim0 i)
    rwa [fixedPointEquivDyckWord_zero] at h
  have hΦ1 : (fixedPointEquivDyckWord 1 ⟨s1, hs1⟩).1.toList = [.U, .D] := by
    rw [hΦ1_word]
    rfl
  have hΦα : (fixedPointEquivDyckWord 3 ⟨α, hα⟩).1.toList = [.U, .U, .D, .D, .U, .D] := by
    have heq := fixedPointEquivDyckWord_succ_eq (m := 3) (n := 2) (v0 := 1) (r := 1) rfl rfl
      ⟨α, hα⟩ rfl (by decide)
      ⟨s1, hs1⟩ (fun i ↦ by fin_cases i; rfl) ⟨s1, hs1⟩ (fun i ↦ by fin_cases i; rfl)
    change (fixedPointEquivDyckWord 3 ⟨α, hα⟩).1.toList = _
    rw [heq]
    change [DyckStep.U] ++ (fixedPointEquivDyckWord 1 ⟨s1, hs1⟩).1.toList ++ [DyckStep.D] ++
        (fixedPointEquivDyckWord 1 ⟨s1, hs1⟩).1.toList = _
    rw [hΦ1]
    rfl
  let g4 : InversionSequence 4 := ofBound ![0, 0, 2, 3] (fun i ↦ by fin_cases i <;> decide)
  let g3 : InversionSequence 3 := ofBound ![0, 0, 2] (fun i ↦ by fin_cases i <;> decide)
  let g2 : InversionSequence 2 := ofBound ![0, 0] (fun i ↦ by fin_cases i <;> decide)
  have hg4 : g4 ∈ invSeqFixedPoints 4 := by
    rw [mem_invSeqFixedPoints]; ext i; rw [val_invSeqTheta]; fin_cases i <;> decide
  have hg3 : g3 ∈ invSeqFixedPoints 3 := by
    rw [mem_invSeqFixedPoints]; ext i; rw [val_invSeqTheta]; fin_cases i <;> decide
  have hg2 : g2 ∈ invSeqFixedPoints 2 := by
    rw [mem_invSeqFixedPoints]; ext i; rw [val_invSeqTheta]; fin_cases i <;> decide
  have hΦg2 : (fixedPointEquivDyckWord 2 ⟨g2, hg2⟩).1.toList = [.U, .D, .U, .D] := by
    have heq := fixedPointEquivDyckWord_succ_eq (m := 2) (n := 1) (v0 := 0) (r := 1) rfl rfl
      ⟨g2, hg2⟩ rfl (by decide)
      s0 (fun i ↦ Fin.elim0 i) ⟨s1, hs1⟩ (fun i ↦ by fin_cases i; rfl)
    rw [fixedPointEquivDyckWord_zero] at heq
    change (fixedPointEquivDyckWord 2 ⟨g2, hg2⟩).1.toList = _
    rw [heq]
    change [DyckStep.U] ++ ([] : List DyckStep) ++ [DyckStep.D] ++
        (fixedPointEquivDyckWord 1 ⟨s1, hs1⟩).1.toList = _
    rw [hΦ1]
    rfl
  have hΦg3 :
      (fixedPointEquivDyckWord 3 ⟨g3, hg3⟩).1.toList = [.U, .U, .D, .U, .D, .D] := by
    have heq := fixedPointEquivDyckWord_succ_eq (m := 3) (n := 2) (v0 := 2) (r := 0) rfl rfl
      ⟨g3, hg3⟩ rfl (by decide)
      ⟨g2, hg2⟩ (fun i ↦ by fin_cases i <;> rfl) s0 (fun i ↦ Fin.elim0 i)
    rw [fixedPointEquivDyckWord_zero, add_zero] at heq
    change (fixedPointEquivDyckWord 3 ⟨g3, hg3⟩).1.toList = _
    rw [heq]
    change [DyckStep.U] ++ (fixedPointEquivDyckWord 2 ⟨g2, hg2⟩).1.toList ++ [DyckStep.D] = _
    rw [hΦg2]
    rfl
  have hΦg4 : (fixedPointEquivDyckWord 4 ⟨g4, hg4⟩).1.toList =
      [.U, .U, .U, .D, .U, .D, .D, .D] := by
    have heq := fixedPointEquivDyckWord_succ_eq (m := 4) (n := 3) (v0 := 3) (r := 0) rfl rfl
      ⟨g4, hg4⟩ rfl (by decide)
      ⟨g3, hg3⟩ (fun i ↦ by fin_cases i <;> rfl) s0 (fun i ↦ Fin.elim0 i)
    rw [fixedPointEquivDyckWord_zero, add_zero] at heq
    change (fixedPointEquivDyckWord 4 ⟨g4, hg4⟩).1.toList = _
    rw [heq]
    change [DyckStep.U] ++ (fixedPointEquivDyckWord 3 ⟨g3, hg3⟩).1.toList ++ [DyckStep.D] = _
    rw [hΦg3]
    rfl
  have hΦγ : (fixedPointEquivDyckWord 5 ⟨γ, hγ⟩).1.toList =
      [.U, .D, .U, .U, .U, .D, .U, .D, .D, .D] := by
    have heq := fixedPointEquivDyckWord_succ_eq (m := 5) (n := 4) (v0 := 0) (r := 4) rfl rfl
      ⟨γ, hγ⟩ rfl (by decide)
      s0 (fun i ↦ Fin.elim0 i) ⟨g4, hg4⟩ (fun i ↦ by fin_cases i <;> rfl)
    rw [fixedPointEquivDyckWord_zero] at heq
    change (fixedPointEquivDyckWord 5 ⟨γ, hγ⟩).1.toList = _
    rw [heq]
    change [DyckStep.U] ++ ([] : List DyckStep) ++ [DyckStep.D] ++
        (fixedPointEquivDyckWord 4 ⟨g4, hg4⟩).1.toList = _
    rw [hΦg4]
    rfl
  change (fixedPointEquivDyckWord 9 ⟨σ, hσ⟩).1.toList = _
  rw [htop]
  change [DyckStep.U] ++ (fixedPointEquivDyckWord 3 ⟨α, hα⟩).1.toList ++ [DyckStep.D] ++
      (fixedPointEquivDyckWord 5 ⟨γ, hγ⟩).1.toList = _
  rw [hΦα, hΦγ]
  rfl

end DyckBijection

end Papers.arxiv_2608_24476
