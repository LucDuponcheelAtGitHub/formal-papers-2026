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

public import Papers.arxiv_2608_24476.StabilizationBounds

import Mathlib.Tactic.FinCases

/-!
# Fixed Points of $\Theta$: Preimage Fiber and Value-Saturation Characterization

Formalization of Section 4.1 of `arXiv:2608.24476v2`:

1. **Saturated entries and preimage characterization**: saturated coordinates
   `Papers.arxiv_2608_24476.IsSaturatedAt`, the leftmost-maximum to rightmost-saturated
   correspondence (`prop:image_leftmax_saturated`), order-type characterization of fibers
   $\Theta(\sigma) = \Theta(\sigma')$ (`prop:preimage_characterization`), and the fixed-image
   criterion (`corol:fixed_preimage`).
2. **Characterization of $FP_n$** (`thm:fixed_point_characterization`): $\sigma \in FP_n$ if and
   only if $\sigma$ avoids `101` and every value $v$ appearing in $\sigma$ satisfies
   $\sigma_v = v$ (in `0`-based indexing).

## Source correspondence

- `v1.tex`, Section 4.1:
  - Definition of saturated entry: `Papers.arxiv_2608_24476.IsSaturatedAt`.
  - `\label{prop:image_leftmax_saturated}`:
    `Papers.arxiv_2608_24476.IsLeftmostMax`,
    `Papers.arxiv_2608_24476.existsUnique_isLeftmostMax`,
    `Papers.arxiv_2608_24476.IsRightmostSaturated`,
    `Papers.arxiv_2608_24476.isRightmostSaturated_lehmerTheta_of_isLeftmostMax`.
  - `\label{prop:preimage_characterization}`:
    `Papers.arxiv_2608_24476.lehmerTheta_eq_iff_forall_lt_iff`,
    `Papers.arxiv_2608_24476.lehmerThetaInt_eq_iff_forall_lt_iff`.
  - `\label{corol:fixed_preimage}`:
    `Papers.arxiv_2608_24476.lehmerTheta_mem_invSeqFixedPoints_iff`,
    `Papers.arxiv_2608_24476.isThetaFixed_lehmerThetaInt_iff`.
  - `\label{thm:fixed_point_characterization}`:
    `Papers.arxiv_2608_24476.IsValueSaturated`,
    `Papers.arxiv_2608_24476.mem_invSeqFixedPoints_iff_avoids101_and_isValueSaturated`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24476

open Finset
open Combinatorics
open Combinatorics.InversionSequence

section SaturatedAndPreimages

/-- An entry `σ i` of an inversion sequence `σ : InversionSequence n` is saturated if
`(σ i : ℕ) = (i : ℕ)`. -/
def IsSaturatedAt {n : ℕ} (σ : InversionSequence n) (i : Fin n) : Prop :=
  (σ i : ℕ) = (i : ℕ)

theorem isSaturatedAt_def {n : ℕ} (σ : InversionSequence n) (i : Fin n) :
    IsSaturatedAt σ i = ((σ i : ℕ) = (i : ℕ)) := by rfl

@[simp, grind =]
theorem isSaturatedAt_iff {n : ℕ} {σ : InversionSequence n} {i : Fin n} :
    IsSaturatedAt σ i ↔ (σ i : ℕ) = (i : ℕ) := Iff.rfl

instance instDecidableIsSaturatedAt {n : ℕ} (σ : InversionSequence n) (i : Fin n) :
    Decidable (IsSaturatedAt σ i) :=
  inferInstanceAs (Decidable ((σ i : ℕ) = (i : ℕ)))

/-- Index `p` is the rightmost saturated entry of `τ : InversionSequence n`. -/
def IsRightmostSaturated {n : ℕ} (τ : InversionSequence n) (p : Fin n) : Prop :=
  IsSaturatedAt τ p ∧ ∀ j : Fin n, p < j → ¬ IsSaturatedAt τ j

theorem isRightmostSaturated_def {n : ℕ} (τ : InversionSequence n) (p : Fin n) :
    IsRightmostSaturated τ p =
      (IsSaturatedAt τ p ∧ ∀ j : Fin n, p < j → ¬ IsSaturatedAt τ j) := by rfl

@[simp, grind =]
theorem isRightmostSaturated_iff {n : ℕ} {τ : InversionSequence n} {p : Fin n} :
    IsRightmostSaturated τ p ↔
      IsSaturatedAt τ p ∧ ∀ j : Fin n, p < j → ¬ IsSaturatedAt τ j :=
  Iff.rfl

/-- Uniqueness of the rightmost saturated entry. -/
theorem IsRightmostSaturated.unique {n : ℕ} {τ : InversionSequence n} {p q : Fin n}
    (hp : IsRightmostSaturated τ p) (hq : IsRightmostSaturated τ q) : p = q := by
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · exact absurd hq.1 (hp.2 q hlt)
  · rfl
  · exact absurd hp.1 (hq.2 p hgt)

/-- Index `p` is the leftmost maximum of `σ : Fin n → α`. -/
def IsLeftmostMax {n : ℕ} {α : Type*} [LT α] [LE α] (σ : Fin n → α) (p : Fin n) : Prop :=
  (∀ i : Fin n, i < p → σ i < σ p) ∧ ∀ j : Fin n, σ j ≤ σ p

theorem isLeftmostMax_def {n : ℕ} {α : Type*} [LT α] [LE α] (σ : Fin n → α) (p : Fin n) :
    IsLeftmostMax σ p =
      ((∀ i : Fin n, i < p → σ i < σ p) ∧ ∀ j : Fin n, σ j ≤ σ p) := by rfl

@[simp, grind =]
theorem isLeftmostMax_iff {n : ℕ} {α : Type*} [LT α] [LE α] {σ : Fin n → α} {p : Fin n} :
    IsLeftmostMax σ p ↔
      (∀ i : Fin n, i < p → σ i < σ p) ∧ ∀ j : Fin n, σ j ≤ σ p := Iff.rfl

/-- Uniqueness of the leftmost maximum. -/
theorem IsLeftmostMax.unique {n : ℕ} {α : Type*} [Preorder α] {σ : Fin n → α} {p q : Fin n}
    (hp : IsLeftmostMax σ p) (hq : IsLeftmostMax σ q) : p = q := by
  rcases lt_trichotomy p q with hlt | rfl | hgt
  · exact absurd (hq.1 p hlt) (not_lt_of_ge (hp.2 q))
  · rfl
  · exact absurd (hp.1 q hgt) (not_lt_of_ge (hq.2 p))

/-- Every nonempty finite sequence `σ : Fin (n + 1) → α` over a linear order has a unique
leftmost maximum position. -/
theorem existsUnique_isLeftmostMax {n : ℕ} {α : Type*} [LinearOrder α]
    (σ : Fin (n + 1) → α) :
    ∃! p : Fin (n + 1), IsLeftmostMax σ p := by
  let M : α := Finset.univ.sup' Finset.univ_nonempty σ
  let S : Finset (Fin (n + 1)) := Finset.univ.filter fun i ↦ σ i = M
  have hS : S.Nonempty := by
    obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty σ
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk.symm⟩⟩
  let p := S.min' hS
  have hp_mem : σ p = M := (Finset.mem_filter.mp (S.min'_mem hS)).2
  refine ⟨p, ⟨fun i hi ↦ ?_, fun j ↦ ?_⟩, fun q hq ↦ ?_⟩
  · have hle : σ i ≤ σ p := hp_mem ▸ Finset.le_sup' σ (Finset.mem_univ i)
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq.trans hp_mem⟩
    exact absurd (S.min'_le i hiS) (not_le_of_gt hi)
  · exact hp_mem ▸ Finset.le_sup' σ (Finset.mem_univ j)
  · exact IsLeftmostMax.unique hq ⟨fun i hi ↦ by
      have hle : σ i ≤ σ p := hp_mem ▸ Finset.le_sup' σ (Finset.mem_univ i)
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq.trans hp_mem⟩
      exact absurd (S.min'_le i hiS) (not_le_of_gt hi),
      fun j ↦ hp_mem ▸ Finset.le_sup' σ (Finset.mem_univ j)⟩

/-- `prop:image_leftmax_saturated`: if `p` is the position of the leftmost maximum of a nonempty
sequence `σ : Fin (n + 1) → α`, then `p` is the position of the rightmost saturated entry of
`lehmerTheta σ`. -/
theorem isRightmostSaturated_lehmerTheta_of_isLeftmostMax {n : ℕ} {α : Type*} [LinearOrder α]
    [DecidableRel ((· < ·) : α → α → Prop)] {σ : Fin (n + 1) → α} {p : Fin (n + 1)}
    (hp : IsLeftmostMax σ p) :
    IsRightmostSaturated (lehmerTheta σ) p := by
  refine ⟨?_, fun j hj hsat ↦ ?_⟩
  · rw [isSaturatedAt_iff, val_lehmerTheta]
    have hset : (Finset.univ.filter fun i : Fin (n + 1) ↦ i < p ∧ σ i < σ p) =
        Finset.univ.filter fun i : Fin (n + 1) ↦ (i : ℕ) < (p : ℕ) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      exact ⟨fun h ↦ h.1, fun hi ↦ ⟨hi, hp.1 i hi⟩⟩
    rw [hset, Fin.card_filter_val_lt]
    exact Nat.min_eq_right p.2.le
  · rw [isSaturatedAt_iff, val_lehmerTheta] at hsat
    have hsub : (Finset.univ.filter fun i : Fin (n + 1) ↦ i < j ∧ σ i < σ j) ⊆
        (Finset.univ.filter fun i : Fin (n + 1) ↦ (i : ℕ) < (j : ℕ)).erase p := by
      intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi.1⟩⟩
      rintro rfl
      exact absurd hi.2 (not_lt_of_ge (hp.2 j))
    have hp_mem : p ∈ Finset.univ.filter fun i : Fin (n + 1) ↦ (i : ℕ) < (j : ℕ) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, hj⟩
    have hcard : (Finset.univ.filter fun i : Fin (n + 1) ↦ (i : ℕ) < (j : ℕ)).card = j.1 := by
      rw [Fin.card_filter_val_lt]
      exact Nat.min_eq_right j.2.le
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hp_mem, hcard, hsat] at hle
    have hj_pos : 1 ≤ (j : ℕ) := lt_of_le_of_lt (Nat.zero_le _) hj
    omega

private lemma lehmerTheta_succAbove_of_isLeftmostMax {n : ℕ} {α : Type*} [LinearOrder α]
    [DecidableRel ((· < ·) : α → α → Prop)] {σ : Fin (n + 1) → α} {p : Fin (n + 1)}
    (hp : IsLeftmostMax σ p) (j : Fin n) :
    (lehmerTheta (σ ∘ p.succAbove) j : ℕ) = (lehmerTheta σ (p.succAbove j) : ℕ) := by
  rw [val_lehmerTheta, val_lehmerTheta]
  refine Finset.card_bij (fun i _ ↦ p.succAbove i) (fun i hi ↦ ?_)
    (fun _ _ _ _ h ↦ p.succAbove_right_injective h) (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hi ⊢
    exact ⟨Fin.succAbove_lt_succAbove_iff.mpr hi.1, hi.2⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    have hne : k ≠ p := by
      intro hkp
      rw [hkp] at hk
      exact absurd hk.2 (not_lt_of_ge (hp.2 (p.succAbove j)))
    obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hne
    refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i,
      Fin.succAbove_lt_succAbove_iff.mp hk.1, hk.2⟩, rfl⟩

/-- `prop:preimage_characterization`: two sequences `σ : Fin n → α` and `σ' : Fin n → β` over
linear orders satisfy `lehmerTheta σ = lehmerTheta σ'` if and only if they have the same strictly
increasing pairs `p < q`. -/
theorem lehmerTheta_eq_iff_forall_lt_iff {n : ℕ} {α β : Type*} [LinearOrder α] [LinearOrder β]
    [DecidableRel ((· < ·) : α → α → Prop)] [DecidableRel ((· < ·) : β → β → Prop)]
    (σ : Fin n → α) (σ' : Fin n → β) :
    lehmerTheta σ = lehmerTheta σ' ↔
      ∀ p q : Fin n, p < q → (σ p < σ q ↔ σ' p < σ' q) := by
  constructor
  · induction n with
    | zero =>
      intro _ p
      exact Fin.elim0 p
    | succ m ih =>
      intro h p q hpq
      obtain ⟨r, hr, -⟩ := existsUnique_isLeftmostMax σ
      obtain ⟨r', hr', -⟩ := existsUnique_isLeftmostMax σ'
      have hsr := isRightmostSaturated_lehmerTheta_of_isLeftmostMax hr
      have hsr' := isRightmostSaturated_lehmerTheta_of_isLeftmostMax hr'
      rw [h] at hsr
      have hr_eq : r = r' := IsRightmostSaturated.unique hsr hsr'
      subst hr_eq
      have hsub : lehmerTheta (σ ∘ r.succAbove) = lehmerTheta (σ' ∘ r.succAbove) := by
        ext j
        rw [lehmerTheta_succAbove_of_isLeftmostMax hr j,
          lehmerTheta_succAbove_of_isLeftmostMax hr' j, h]
      have hrec := ih (σ ∘ r.succAbove) (σ' ∘ r.succAbove) hsub
      by_cases hpr : p = r
      · subst hpr
        simp [not_lt_of_ge (hr.2 q), not_lt_of_ge (hr'.2 q)]
      · by_cases hqr : q = r
        · subst hqr
          simp [hr.1 p hpq, hr'.1 p hpq]
        · obtain ⟨p₀, rfl⟩ := Fin.exists_succAbove_eq hpr
          obtain ⟨q₀, rfl⟩ := Fin.exists_succAbove_eq hqr
          exact hrec p₀ q₀ (Fin.succAbove_lt_succAbove_iff.mp hpq)
  · intro h
    ext q
    rw [val_lehmerTheta, val_lehmerTheta]
    congr 2
    ext p
    simp only [and_congr_right_iff]
    exact h p q

/-- Integer-sequence form of `prop:preimage_characterization`. -/
theorem lehmerThetaInt_eq_iff_forall_lt_iff {n : ℕ} (σ σ' : Fin n → ℤ) :
    lehmerThetaInt σ = lehmerThetaInt σ' ↔
      ∀ p q : Fin n, p < q → (σ p < σ q ↔ σ' p < σ' q) := by
  rw [← lehmerTheta_eq_iff_forall_lt_iff σ σ']
  constructor
  · intro h
    ext i
    exact Int.ofNat.inj (congrFun h i)
  · intro h
    funext i
    rw [lehmerThetaInt_apply, lehmerThetaInt_apply, h]

/-- `corol:fixed_preimage` (on `invSeqFixedPoints n`): `lehmerTheta σ` is fixed by $\Theta$ if
and only if `σ` and `lehmerTheta σ` have the same strictly increasing pairs. -/
theorem lehmerTheta_mem_invSeqFixedPoints_iff {n : ℕ} {α : Type*} [LinearOrder α]
    [DecidableRel ((· < ·) : α → α → Prop)] (σ : Fin n → α) :
    lehmerTheta σ ∈ invSeqFixedPoints n ↔
      ∀ p q : Fin n, p < q →
        (σ p < σ q ↔ (lehmerTheta σ p : ℕ) < (lehmerTheta σ q : ℕ)) := by
  rw [mem_invSeqFixedPoints, invSeqTheta_def, eq_comm]
  exact lehmerTheta_eq_iff_forall_lt_iff σ (fun i ↦ (lehmerTheta σ i : ℕ))

/-- `corol:fixed_preimage` (on `lehmerThetaInt`): `IsThetaFixed (lehmerThetaInt σ)` if and only if
`σ` and `lehmerThetaInt σ` have the same strictly increasing pairs. -/
theorem isThetaFixed_lehmerThetaInt_iff {n : ℕ} (σ : Fin n → ℤ) :
    IsThetaFixed (lehmerThetaInt σ) ↔
      ∀ p q : Fin n, p < q → (σ p < σ q ↔ lehmerThetaInt σ p < lehmerThetaInt σ q) := by
  rw [isThetaFixed_def, eq_comm, lehmerThetaInt_eq_iff_forall_lt_iff]

end SaturatedAndPreimages

section FixedPointCharacterization

/-- Saturation condition (ii) of `thm:fixed_point_characterization`: whenever a value `v` appears
in `σ`, one has `σ v = v` (in `0`-based indexing, corresponding to `\sigma_{v+1} = v` in
`1`-based indexing). -/
def IsValueSaturated {n : ℕ} (σ : InversionSequence n) : Prop :=
  ∀ v : Fin n, (∃ p : Fin n, (σ p : ℕ) = v.1) → (σ v : ℕ) = v.1

theorem isValueSaturated_def {n : ℕ} (σ : InversionSequence n) :
    IsValueSaturated σ =
      (∀ v : Fin n, (∃ p : Fin n, (σ p : ℕ) = v.1) → (σ v : ℕ) = v.1) := by rfl

@[simp, grind =]
theorem isValueSaturated_iff {n : ℕ} {σ : InversionSequence n} :
    IsValueSaturated σ ↔ ∀ v : Fin n, (∃ p : Fin n, (σ p : ℕ) = v.1) → (σ v : ℕ) = v.1 :=
  Iff.rfl

instance instDecidableIsValueSaturated {n : ℕ} (σ : InversionSequence n) :
    Decidable (IsValueSaturated σ) :=
  inferInstanceAs
    (Decidable (∀ v : Fin n, (∃ p : Fin n, (σ p : ℕ) = v.1) → (σ v : ℕ) = v.1))

/-- `thm:fixed_point_characterization`: `σ ∈ FP_n` if and only if `σ` avoids `101` and
satisfies `IsValueSaturated σ`. -/
theorem mem_invSeqFixedPoints_iff_avoids101_and_isValueSaturated {n : ℕ}
    (σ : InversionSequence n) :
    σ ∈ invSeqFixedPoints n ↔ Avoids101 (fun i ↦ (σ i : ℕ)) ∧ IsValueSaturated σ := by
  rw [mem_invSeqFixedPoints, avoids101_iff, isValueSaturated_iff]
  constructor
  · intro hfix
    refine ⟨fun a b c hab hbc ⟨hac, hbc_lt⟩ ↦ ?_, fun v ⟨p, hp⟩ ↦ ?_⟩
    · have hsub : (Finset.univ.filter fun j : Fin n ↦ j < a ∧ (σ j : ℕ) < (σ a : ℕ)) ⊂
          Finset.univ.filter fun j : Fin n ↦ j < c ∧ (σ j : ℕ) < (σ c : ℕ) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨hj.1.trans (hab.trans hbc), hac ▸ hj.2⟩
        · have hb : b ∈ Finset.univ.filter fun j : Fin n ↦ j < c ∧ (σ j : ℕ) < (σ c : ℕ) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ b, hbc, hbc_lt⟩
          rw [← heq] at hb
          exact absurd (Finset.mem_filter.mp hb).2.1 (not_lt_of_gt hab)
      have hcard : (invSeqTheta σ a : ℕ) < (invSeqTheta σ c : ℕ) := by
        rw [val_invSeqTheta, val_invSeqTheta]
        exact Finset.card_lt_card hsub
      rw [hfix] at hcard
      exact absurd hcard (by omega)
    · have hτp : (invSeqTheta σ p : ℕ) = v.1 := by rw [hfix, hp]
      rw [val_invSeqTheta] at hτp
      let S : Finset (Fin n) := Finset.univ.filter fun r : Fin n ↦ (r : ℕ) < v.1
      have hSsub :
          S ⊆ Finset.univ.filter fun r : Fin n ↦ r < p ∧ (σ r : ℕ) < (σ p : ℕ) := by
        intro r hr
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        have hσp : (σ p : ℕ) ≤ p.1 := val_le_coe σ p
        have hσr : (σ r : ℕ) ≤ r.1 := val_le_coe σ r
        exact ⟨Fin.lt_def.mpr (by omega), by omega⟩
      have hScard : S.card = v.1 := by
        rw [show S = Finset.univ.filter (fun r : Fin n ↦ (r : ℕ) < v.1) from rfl,
          Fin.card_filter_val_lt]
        exact Nat.min_eq_right v.2.le
      have hSeq : S = Finset.univ.filter fun r : Fin n ↦ r < p ∧ (σ r : ℕ) < (σ p : ℕ) :=
        Finset.eq_of_subset_of_card_le hSsub (by rw [hScard, hτp])
      have hvp : v ≤ p := by
        change v.1 ≤ p.1
        rw [← hp]
        exact val_le_coe σ p
      rcases eq_or_lt_of_le hvp with rfl | hlt
      · exact hp
      · have hv_not : v ∉ S := by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
          exact le_rfl
        rw [hSeq] at hv_not
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, hlt, true_and, hp,
          not_lt] at hv_not
        have hle := val_le_coe σ v
        omega
  · rintro ⟨hav, hsat⟩
    ext p
    have hp_le : (σ p : ℕ) ≤ p.1 := val_le_coe σ p
    let v : Fin n := ⟨(σ p : ℕ), hp_le.trans_lt p.2⟩
    have hσv : (σ v : ℕ) = v.1 := hsat v ⟨p, rfl⟩
    have hset : (Finset.univ.filter fun r : Fin n ↦ r < p ∧ (σ r : ℕ) < (σ p : ℕ)) =
        Finset.univ.filter fun r : Fin n ↦ (r : ℕ) < v.1 := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
      constructor
      · rintro ⟨hrp, hlt⟩
        by_contra hge
        have hr_ge : v.1 ≤ r.1 := not_lt.mp hge
        rcases eq_or_lt_of_le hr_ge with hrv | hv_lt
        · have hreq : r = v := Fin.ext hrv.symm
          subst hreq
          change (σ v : ℕ) < v.1 at hlt
          omega
        · exact hav v r p (Fin.lt_def.mpr hv_lt) (Fin.lt_def.mpr hrp) ⟨hσv, hlt⟩
      · intro hrv
        have hσr : (σ r : ℕ) ≤ r.1 := val_le_coe σ r
        exact ⟨by dsimp [v] at hrv; omega, by dsimp [v] at hrv ⊢; omega⟩
    rw [val_invSeqTheta, hset, Fin.card_filter_val_lt]
    exact Nat.min_eq_right v.2.le

end FixedPointCharacterization

end Papers.arxiv_2608_24476
