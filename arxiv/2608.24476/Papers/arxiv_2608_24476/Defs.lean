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

public import PaperLib.Combinatorics.ParkingFunction.InversionSequence
public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Lehmer Operator, Pattern Avoidance (`101` and `201`), and Stabilization Levels

Preliminaries and Section 2 results for `arXiv:2608.24476v2`:

1. **Patterns `101` and `201`**: predicates `Contains101`, `Avoids101`, `Contains201`, and
   `Avoids201` on finite ordered sequences `Fin n → α`, with computable decidability and
   equivalence to `Equiv.Perm.AvoidsPattern PatternPerm.perm312` (together with unconditional
   `101`-avoidance for permutations).
2. **The left-rank Lehmer operator $\Theta$**: `lehmerTheta` mapping any sequence `Fin n → α` into
   `Combinatorics.InversionSequence n`, its integer-valued lift `lehmerThetaInt`, and its
   restriction `invSeqTheta` to inversion sequences; order-preservation for $\le$ and $<$; and
   bijectivity `Equiv.Perm (Fin n) ≃ Combinatorics.InversionSequence n`.
3. **Fixed points and stabilization levels**: $FP_n$ (`invSeqFixedPoints`), $S_{n,k}$
   (`permStabilizeSet`), and $I_{n,k}$ (`invSeqStabilizeSet`), nested inclusions, the bijection
   identity $\Theta(S_{n,k+1}) = I_{n,k}$, and the paper's concrete examples
   `(4, 8, 1, 3, 5, 4)` and `(2, 0, 1, 2)`.

## Source correspondence

- `v1.tex`, Section 2 (Preliminaries):
  - Definitions of $S_n$, $I_n$, $101$-avoidance, $201$-avoidance, $\Theta$, $FP_n$, $S_{n,k}$,
    $I_{n,k}$.
  - Example `(4, 8, 1, 3, 5, 4)`: `Papers.arxiv_2608_24476.example_lehmerTheta_six`.
  - `\label{prop:theta_basic}`: `Papers.arxiv_2608_24476.lehmerTheta_mem_inversionSequence`,
    `Papers.arxiv_2608_24476.bijective_lehmerTheta`,
    `Papers.arxiv_2608_24476.lehmerThetaEquivInversionSequence`.
  - Section 2 stabilization inclusions and image identity:
    `Papers.arxiv_2608_24476.permStabilizeSet_subset_succ`,
    `Papers.arxiv_2608_24476.invSeqStabilizeSet_subset_succ`,
    `Papers.arxiv_2608_24476.image_lehmerTheta_permStabilizeSet_succ`,
    `Papers.arxiv_2608_24476.card_permStabilizeSet_succ`.
  - `\label{prop:order_preserving}`: `Papers.arxiv_2608_24476.lehmerTheta_le_of_le`,
    `Papers.arxiv_2608_24476.lehmerTheta_lt_of_lt`.
  - Counterexample `(2, 0, 1, 2)`:
    `Papers.arxiv_2608_24476.counterexample_lehmerTheta_order_four`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_24476

open Finset
open Combinatorics

section Patterns101And201

variable {n : ℕ} {α : Type*}

/-- A sequence `σ : Fin n → α` contains the pattern `101` if there exist indices `a < b < c` with
`σ a = σ c` and `σ b < σ c`. -/
@[expose] def Contains101 [LT α] (σ : Fin n → α) : Prop :=
  ∃ a b c : Fin n, a < b ∧ b < c ∧ σ a = σ c ∧ σ b < σ c

/-- A sequence `σ : Fin n → α` avoids the pattern `101` if it has no `101` occurrence. -/
@[expose] def Avoids101 [LT α] (σ : Fin n → α) : Prop :=
  ¬ Contains101 σ

/-- A sequence `σ : Fin n → α` contains the pattern `201` if there exist indices `a < b < c` with
`σ c < σ a` and `σ b < σ c`. -/
@[expose] def Contains201 [LT α] (σ : Fin n → α) : Prop :=
  ∃ a b c : Fin n, a < b ∧ b < c ∧ σ c < σ a ∧ σ b < σ c

/-- A sequence `σ : Fin n → α` avoids the pattern `201` if it has no `201` occurrence. -/
@[expose] def Avoids201 [LT α] (σ : Fin n → α) : Prop :=
  ¬ Contains201 σ

theorem contains101_def [LT α] (σ : Fin n → α) :
    Contains101 σ ↔ ∃ a b c : Fin n, a < b ∧ b < c ∧ σ a = σ c ∧ σ b < σ c := Iff.rfl

theorem avoids101_def [LT α] (σ : Fin n → α) :
    Avoids101 σ ↔ ¬ Contains101 σ := Iff.rfl

theorem contains201_def [LT α] (σ : Fin n → α) :
    Contains201 σ ↔ ∃ a b c : Fin n, a < b ∧ b < c ∧ σ c < σ a ∧ σ b < σ c := Iff.rfl

theorem avoids201_def [LT α] (σ : Fin n → α) :
    Avoids201 σ ↔ ¬ Contains201 σ := Iff.rfl

@[simp, grind =] theorem avoids101_iff [LT α] (σ : Fin n → α) :
    Avoids101 σ ↔ ∀ a b c : Fin n, a < b → b < c → ¬ (σ a = σ c ∧ σ b < σ c) := by
  simp only [avoids101_def, contains101_def, not_exists, not_and]

@[simp, grind =] theorem avoids201_iff [LT α] (σ : Fin n → α) :
    Avoids201 σ ↔ ∀ a b c : Fin n, a < b → b < c → ¬ (σ c < σ a ∧ σ b < σ c) := by
  simp only [avoids201_def, contains201_def, not_exists, not_and]

/-- Combined characterization of avoiding both `101` and `201`: no `a < b < c` satisfies
`σ b < σ c ≤ σ a`. -/
theorem avoids101_and_avoids201_iff [LinearOrder α] (σ : Fin n → α) :
    (Avoids101 σ ∧ Avoids201 σ) ↔
      ∀ a b c : Fin n, a < b → b < c → ¬ (σ b < σ c ∧ σ c ≤ σ a) := by
  rw [avoids101_iff, avoids201_iff]
  constructor
  · rintro ⟨h1, h2⟩ a b c hab hbc ⟨hbc_val, hca_val⟩
    rcases eq_or_lt_of_le hca_val with hca_eq | hca_lt
    · exact h1 a b c hab hbc ⟨hca_eq.symm, hbc_val⟩
    · exact h2 a b c hab hbc ⟨hca_lt, hbc_val⟩
  · intro h
    refine ⟨fun a b c hab hbc ⟨hac, hbc_val⟩ ↦ h a b c hab hbc ⟨hbc_val, hac.ge⟩,
      fun a b c hab hbc ⟨hca, hbc_val⟩ ↦ h a b c hab hbc ⟨hbc_val, hca.le⟩⟩

/-- Computable decidability of `Contains101`. -/
instance instDecidableContains101 [LT α] [DecidableEq α] [DecidableLT α]
    (σ : Fin n → α) : Decidable (Contains101 σ) :=
  inferInstanceAs (Decidable (∃ a b c : Fin n, a < b ∧ b < c ∧ σ a = σ c ∧ σ b < σ c))

/-- Computable decidability of `Avoids101`. -/
instance instDecidableAvoids101 [LT α] [DecidableEq α] [DecidableLT α]
    (σ : Fin n → α) : Decidable (Avoids101 σ) :=
  inferInstanceAs (Decidable (¬ Contains101 σ))

/-- Computable decidability of `Contains201`. -/
instance instDecidableContains201 [LT α] [DecidableLT α] (σ : Fin n → α) :
    Decidable (Contains201 σ) :=
  inferInstanceAs (Decidable (∃ a b c : Fin n, a < b ∧ b < c ∧ σ c < σ a ∧ σ b < σ c))

/-- Computable decidability of `Avoids201`. -/
instance instDecidableAvoids201 [LT α] [DecidableLT α] (σ : Fin n → α) :
    Decidable (Avoids201 σ) :=
  inferInstanceAs (Decidable (¬ Contains201 σ))

/-- Order-isomorphic sequences share identical `101`-avoidance. -/
theorem avoids101_of_injective_comp [LT α] {β : Type*} [LT β]
    {σ : Fin n → α} {f : α → β} (hf_inj : Function.Injective f)
    (hf_lt : ∀ x y, x < y ↔ f x < f y) :
    Avoids101 (f ∘ σ) ↔ Avoids101 σ := by
  simp only [avoids101_iff, Function.comp_apply, hf_inj.eq_iff, ← hf_lt]

/-- Order-isomorphic sequences share identical `201`-avoidance. -/
theorem avoids201_of_strictMono_comp [LT α] {β : Type*} [LT β]
    {σ : Fin n → α} {f : α → β} (hf_lt : ∀ x y, x < y ↔ f x < f y) :
    Avoids201 (f ∘ σ) ↔ Avoids201 σ := by
  simp only [avoids201_iff, Function.comp_apply, ← hf_lt]

end Patterns101And201

section LehmerTheta

variable {n : ℕ}

/-- Every coordinate of `lehmerTheta` is strictly bounded above by `i.1 + 1`. -/
theorem card_filter_lt_lt_le {α : Type*} [LT α]
    [DecidableRel ((· < ·) : α → α → Prop)] (σ : Fin n → α) (i : Fin n) :
    #{j : Fin n | j < i ∧ σ j < σ i} < i.1 + 1 := by
  have hsub : (Finset.univ.filter fun j : Fin n ↦ j < i ∧ σ j < σ i) ⊆
      Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (i : ℕ) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hj.1
  have hcard : #(Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (i : ℕ)) = i.1 := by
    rw [Fin.card_filter_val_lt]
    exact Nat.min_eq_right i.2.le
  exact Nat.lt_succ_of_le ((Finset.card_le_card hsub).trans_eq hcard)

/-- The left-rank Lehmer operator $\Theta$, mapping a sequence `σ : Fin n → α` into
`InversionSequence n` via $\Theta(\sigma)_i = \#\{j < i : \sigma_j < \sigma_i\}$. -/
@[expose] def lehmerTheta {α : Type*} [LT α] [DecidableRel ((· < ·) : α → α → Prop)]
    (σ : Fin n → α) : InversionSequence n :=
  fun i ↦ ⟨#{j : Fin n | j < i ∧ σ j < σ i}, card_filter_lt_lt_le σ i⟩

theorem lehmerTheta_def {α : Type*} [LT α] [DecidableRel ((· < ·) : α → α → Prop)]
    (σ : Fin n → α) :
    lehmerTheta σ = fun i ↦ ⟨#{j : Fin n | j < i ∧ σ j < σ i}, card_filter_lt_lt_le σ i⟩ := rfl

@[simp, grind =]
theorem val_lehmerTheta {α : Type*} [LT α] [DecidableRel ((· < ·) : α → α → Prop)]
    (σ : Fin n → α) (i : Fin n) :
    (lehmerTheta σ i : ℕ) = #{j : Fin n | j < i ∧ σ j < σ i} := rfl

/-- The integer-valued Lehmer operator $\Theta : (\mathrm{Fin}\,n \to \mathbb{Z}) \to
(\mathrm{Fin}\,n \to \mathbb{Z})$. -/
@[expose] def lehmerThetaInt (σ : Fin n → ℤ) : Fin n → ℤ :=
  fun i ↦ (lehmerTheta σ i : ℤ)

theorem lehmerThetaInt_def (σ : Fin n → ℤ) :
    lehmerThetaInt σ = fun i ↦ (lehmerTheta σ i : ℤ) := rfl

@[simp, grind =]
theorem lehmerThetaInt_apply (σ : Fin n → ℤ) (i : Fin n) :
    lehmerThetaInt σ i = (lehmerTheta σ i : ℤ) := rfl

/-- The restriction of $\Theta$ to `InversionSequence n`. -/
@[expose] def invSeqTheta (σ : InversionSequence n) : InversionSequence n :=
  lehmerTheta (fun i ↦ (σ i : ℕ))

theorem invSeqTheta_def (σ : InversionSequence n) :
    invSeqTheta σ = lehmerTheta (fun i ↦ (σ i : ℕ)) := rfl

@[simp, grind =]
theorem val_invSeqTheta (σ : InversionSequence n) (i : Fin n) :
    (invSeqTheta σ i : ℕ) = #{j : Fin n | j < i ∧ (σ j : ℕ) < (σ i : ℕ)} := rfl

/-- `lehmerTheta` is invariant under strictly order-preserving postcomposition. -/
theorem lehmerTheta_comp_of_lt_iff {α β : Type*} [LT α] [LT β]
    [DecidableRel ((· < ·) : α → α → Prop)] [DecidableRel ((· < ·) : β → β → Prop)]
    {σ : Fin n → α} {f : α → β} (hf : ∀ x y, x < y ↔ f x < f y) :
    lehmerTheta (f ∘ σ) = lehmerTheta σ := by
  ext i
  rw [val_lehmerTheta, val_lehmerTheta]
  congr 2
  ext j
  simp [hf]

/-- On an inversion sequence, `lehmerTheta` agrees with `invSeqTheta` after casting to `ℤ`. -/
theorem lehmerTheta_coe_int (σ : InversionSequence n) :
    lehmerTheta (fun i ↦ (σ i : ℤ)) = invSeqTheta σ := by
  rw [invSeqTheta_def]
  exact lehmerTheta_comp_of_lt_iff (f := fun k : ℕ ↦ (k : ℤ)) (fun _ _ ↦ Int.ofNat_lt.symm)

/-- On an inversion sequence `σ`, iterating `lehmerThetaInt` agrees with iterating `invSeqTheta`. -/
theorem lehmerThetaInt_iterate_coe (σ : InversionSequence n) (k : ℕ) :
    lehmerThetaInt^[k] (fun i ↦ (σ i : ℤ)) = fun i ↦ (invSeqTheta^[k] σ i : ℤ) := by
  induction k generalizing σ with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hstep : lehmerThetaInt (fun i ↦ (σ i : ℤ)) = fun i ↦ (invSeqTheta σ i : ℤ) := by
      funext i
      rw [lehmerThetaInt_apply, lehmerTheta_coe_int]
    rw [hstep]
    exact ih (invSeqTheta σ)

/-- Every `σ : Fin n → ℤ` has `lehmerThetaInt σ` bounded as an inversion sequence
(`0 ≤ Θ(σ)_i < i + 1`). -/
theorem lehmerTheta_mem_inversionSequence (σ : Fin n → ℤ) :
    ∃ τ : InversionSequence n, ∀ i : Fin n, lehmerThetaInt σ i = (τ i : ℤ) :=
  ⟨lehmerTheta σ, fun _ ↦ rfl⟩

/-- Order-preservation property of $\Theta$ (`prop:order_preserving`): for `p < q`,
`σ p ≤ σ q → Θ(σ)_p ≤ Θ(σ)_q`. -/
theorem lehmerTheta_le_of_le {α : Type*} [Preorder α]
    [DecidableRel ((· < ·) : α → α → Prop)] {σ : Fin n → α} {p q : Fin n}
    (hpq : p < q) (hle : σ p ≤ σ q) :
    (lehmerTheta σ p : ℕ) ≤ (lehmerTheta σ q : ℕ) := by
  rw [val_lehmerTheta, val_lehmerTheta]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  exact ⟨hi.1.trans hpq, lt_of_lt_of_le hi.2 hle⟩

/-- Strict order-preservation property of $\Theta$ (`prop:order_preserving`): for `p < q`,
`σ p < σ q → Θ(σ)_p < Θ(σ)_q`. -/
theorem lehmerTheta_lt_of_lt {α : Type*} [Preorder α]
    [DecidableRel ((· < ·) : α → α → Prop)] {σ : Fin n → α} {p q : Fin n}
    (hpq : p < q) (hlt : σ p < σ q) :
    (lehmerTheta σ p : ℕ) < (lehmerTheta σ q : ℕ) := by
  rw [val_lehmerTheta, val_lehmerTheta]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun i hi ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact ⟨hi.1.trans hpq, hi.2.trans hlt⟩
  · have hp : p ∈ Finset.univ.filter fun i : Fin n ↦ i < q ∧ σ i < σ q :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ p, hpq, hlt⟩
    rw [← heq] at hp
    exact lt_irrefl p (Finset.mem_filter.mp hp).2.1

/-- `invSeqTheta` preserves weak left-to-right inequalities. -/
theorem invSeqTheta_le_of_le {σ : InversionSequence n} {p q : Fin n}
    (hpq : p < q) (hle : (σ p : ℕ) ≤ (σ q : ℕ)) :
    (invSeqTheta σ p : ℕ) ≤ (invSeqTheta σ q : ℕ) :=
  lehmerTheta_le_of_le hpq hle

/-- `invSeqTheta` preserves strict left-to-right inequalities. -/
theorem invSeqTheta_lt_of_lt {σ : InversionSequence n} {p q : Fin n}
    (hpq : p < q) (hlt : (σ p : ℕ) < (σ q : ℕ)) :
    (invSeqTheta σ p : ℕ) < (invSeqTheta σ q : ℕ) :=
  lehmerTheta_lt_of_lt hpq hlt

end LehmerTheta

section PermutationRestriction

/-- Every permutation avoids `101` since its entries are pairwise distinct. -/
theorem perm_avoids101 {n : ℕ} (ω : Equiv.Perm (Fin n)) : Avoids101 ω := by
  rw [avoids101_iff]
  intro a b c hab hbc ⟨hac, _⟩
  exact (hab.trans hbc).ne (ω.injective hac)

/-- For a permutation `ω : Equiv.Perm (Fin n)`, `201`-avoidance (in `0`-based values) coincides
with `ω.AvoidsPattern PatternPerm.perm312` (in `1`-based pattern notation). -/
theorem perm_avoids201_iff_avoidsPattern_perm312 {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    Avoids201 ω ↔ ω.AvoidsPattern PatternPerm.perm312 := by
  rw [avoids201_iff, Equiv.Perm.avoidsPattern_perm312_iff]
  simp only [and_comm]

private lemma injective_lehmerTheta (n : ℕ) :
    Function.Injective (fun ω : Equiv.Perm (Fin n) ↦ lehmerTheta ω) := by
  intro σ τ hst
  suffices ∀ d : ℕ, ∀ k : Fin n, n - 1 - k.1 ≤ d → σ k = τ k by
    ext k
    exact congrArg Fin.val (this n k (by omega))
  intro d
  induction d with
  | zero =>
    intro k hk
    have hk_last : ∀ m : Fin n, m ≤ k := fun m ↦ Fin.le_def.mpr (by have := m.isLt; omega)
    have hcnt (ρ : Equiv.Perm (Fin n)) :
        #{m : Fin n | m < k ∧ ρ m < ρ k} = (ρ k).1 := by
      have hset : (Finset.univ.filter fun m : Fin n ↦ m < k ∧ ρ m < ρ k) =
          Finset.univ.filter fun m : Fin n ↦ ρ m < ρ k := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨fun h ↦ h.2, fun h ↦ ⟨lt_of_le_of_ne (hk_last m) ?_, h⟩⟩
        rintro rfl
        exact lt_irrefl _ h
      rw [hset]
      have himg : (Finset.univ.filter fun m : Fin n ↦ ρ m < ρ k).image ρ =
          Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (ρ k : ℕ) := by
        ext j
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
        exact ⟨by rintro ⟨m, hm, rfl⟩; exact hm,
          fun hj ↦ ⟨ρ.symm j, by simpa using hj, ρ.apply_symm_apply j⟩⟩
      rw [← Finset.card_image_of_injective _ ρ.injective, himg, Fin.card_filter_val_lt]
      exact Nat.min_eq_right (ρ k).2.le
    have hval := congrArg (fun ρ : InversionSequence n ↦ (ρ k).1) hst
    rw [val_lehmerTheta, val_lehmerTheta, hcnt σ, hcnt τ] at hval
    exact Fin.ext hval
  | succ d ih =>
    intro k hk
    have hgt : ∀ m : Fin n, k < m → σ m = τ m := fun m hm ↦ ih m (by
      change k.1 < m.1 at hm
      omega)
    let S : Finset (Fin n) := Finset.univ.filter fun j ↦ ∀ m : Fin n, k < m → σ m ≠ j
    have hσmem : σ k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m hm heq ↦
      (ne_of_gt hm) (σ.injective heq)⟩
    have hτmem : τ k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun m hm heq ↦
      (ne_of_gt hm) (τ.injective ((hgt m hm).symm.trans heq))⟩
    have hcnt (ρ : Equiv.Perm (Fin n)) (hρgt : ∀ m : Fin n, k < m → ρ m = σ m) :
        #{m : Fin n | m < k ∧ ρ m < ρ k} = #{j ∈ S | j < ρ k} := by
      have himg : (Finset.univ.filter fun m : Fin n ↦ m < k ∧ ρ m < ρ k).image ρ =
          S.filter fun j ↦ j < ρ k := by
        ext j
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, S]
        constructor
        · rintro ⟨m, ⟨hmk, hlt⟩, rfl⟩
          refine ⟨fun r hr heq ↦ ?_, hlt⟩
          have hr' : ρ r = ρ m := (hρgt r hr).trans heq
          have : r = m := ρ.injective hr'
          subst this
          exact (lt_trans hmk hr).false
        · rintro ⟨hS, hlt⟩
          refine ⟨ρ.symm j, ⟨?_, by simpa using hlt⟩, ρ.apply_symm_apply j⟩
          rcases lt_trichotomy (ρ.symm j) k with hlt' | heq' | hgt'
          · exact hlt'
          · exfalso
            have : j = ρ k := by rw [← heq', ρ.apply_symm_apply]
            exact lt_irrefl _ (this ▸ hlt)
          · exfalso
            exact hS (ρ.symm j) hgt' ((hρgt _ hgt').symm.trans (ρ.apply_symm_apply j))
      rw [← Finset.card_image_of_injective _ ρ.injective, himg]
    have hval := congrArg (fun ρ : InversionSequence n ↦ (ρ k).1) hst
    rw [val_lehmerTheta, val_lehmerTheta, hcnt σ (fun _ _ ↦ rfl),
      hcnt τ (fun m hm ↦ (hgt m hm).symm)] at hval
    rcases lt_trichotomy (σ k) (τ k) with hlt | heq | hgt'
    · exfalso
      have hss : (S.filter fun j ↦ j < σ k) ⊂ (S.filter fun j ↦ j < τ k) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_filter] at hj ⊢
          exact ⟨hj.1, hj.2.trans hlt⟩
        · have hmem : σ k ∈ S.filter fun j ↦ j < τ k := Finset.mem_filter.mpr ⟨hσmem, hlt⟩
          rw [← heq] at hmem
          exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
      exact (Finset.card_lt_card hss).ne hval
    · exact heq
    · exfalso
      have hss : (S.filter fun j ↦ j < τ k) ⊂ (S.filter fun j ↦ j < σ k) := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨fun j hj ↦ ?_, fun heq ↦ ?_⟩
        · simp only [Finset.mem_filter] at hj ⊢
          exact ⟨hj.1, hj.2.trans hgt'⟩
        · have hmem : τ k ∈ S.filter fun j ↦ j < σ k := Finset.mem_filter.mpr ⟨hτmem, hgt'⟩
          rw [← heq] at hmem
          exact lt_irrefl _ (Finset.mem_filter.mp hmem).2
      exact (Finset.card_lt_card hss).ne hval.symm

/-- `lehmerTheta : Equiv.Perm (Fin n) → InversionSequence n` is bijective (`prop:theta_basic`). -/
theorem bijective_lehmerTheta (n : ℕ) :
    Function.Bijective (fun ω : Equiv.Perm (Fin n) ↦ lehmerTheta ω) := by
  have hcard : Fintype.card (Equiv.Perm (Fin n)) = Fintype.card (InversionSequence n) := by
    rw [Fintype.card_perm, Fintype.card_fin, InversionSequence.card]
  exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨injective_lehmerTheta n, hcard⟩

/-- Restriction of $\Theta$ to `Equiv.Perm (Fin n)` as an explicit equivalence onto
`Combinatorics.InversionSequence n` (`prop:theta_basic`). -/
noncomputable def lehmerThetaEquivInversionSequence (n : ℕ) :
    Equiv.Perm (Fin n) ≃ InversionSequence n :=
  Equiv.ofBijective (fun ω : Equiv.Perm (Fin n) ↦ lehmerTheta ω) (bijective_lehmerTheta n)

@[simp, grind =]
theorem lehmerThetaEquivInversionSequence_apply {n : ℕ} (ω : Equiv.Perm (Fin n)) :
    lehmerThetaEquivInversionSequence n ω = lehmerTheta ω :=
  Equiv.ofBijective_apply _ (bijective_lehmerTheta n) ω

end PermutationRestriction

section StabilizationSets

/-- Predicate stating that an integer sequence `σ : Fin n → ℤ` is a fixed point of $\Theta$. -/
@[expose] def IsThetaFixed {n : ℕ} (σ : Fin n → ℤ) : Prop :=
  lehmerThetaInt σ = σ

theorem isThetaFixed_def {n : ℕ} (σ : Fin n → ℤ) :
    IsThetaFixed σ ↔ lehmerThetaInt σ = σ := Iff.rfl

/-- Computable decidability of `IsThetaFixed`. -/
instance instDecidableIsThetaFixed {n : ℕ} (σ : Fin n → ℤ) :
    Decidable (IsThetaFixed σ) :=
  inferInstanceAs (Decidable (lehmerThetaInt σ = σ))

/-- The finset $FP_n = \{\sigma \in I_n : \Theta(\sigma) = \sigma\}$ of fixed points of $\Theta$
in `InversionSequence n`. -/
@[expose] def invSeqFixedPoints (n : ℕ) : Finset (InversionSequence n) :=
  Finset.univ.filter fun σ ↦ invSeqTheta σ = σ

theorem invSeqFixedPoints_def (n : ℕ) :
    invSeqFixedPoints n = Finset.univ.filter (fun σ : InversionSequence n ↦ invSeqTheta σ = σ) :=
  rfl

@[simp, grind =]
theorem mem_invSeqFixedPoints {n : ℕ} {σ : InversionSequence n} :
    σ ∈ invSeqFixedPoints n ↔ invSeqTheta σ = σ := by
  simp [invSeqFixedPoints]

/-- An integer sequence is fixed by `lehmerThetaInt` if and only if it is the integer cast of an
element of `invSeqFixedPoints n`. -/
theorem isThetaFixed_iff_exists_mem_invSeqFixedPoints {n : ℕ} (σ : Fin n → ℤ) :
    IsThetaFixed σ ↔ ∃ τ ∈ invSeqFixedPoints n, ∀ i : Fin n, σ i = (τ i : ℤ) := by
  constructor
  · intro h
    refine ⟨lehmerTheta σ, mem_invSeqFixedPoints.mpr ?_, fun i ↦ ?_⟩
    · have heq : (fun i ↦ (lehmerTheta σ i : ℤ)) = σ := funext fun i ↦ congrFun h i
      rw [invSeqTheta_def]
      rw [← lehmerTheta_comp_of_lt_iff (f := fun k : ℕ ↦ (k : ℤ))
        (fun _ _ ↦ Int.ofNat_lt.symm)]
      congr 1
    · exact (congrFun h i).symm
  · rintro ⟨τ, hτ, hcast⟩
    have hσ : σ = fun i ↦ (τ i : ℤ) := funext hcast
    subst hσ
    funext i
    rw [lehmerThetaInt_apply, lehmerTheta_coe_int, mem_invSeqFixedPoints.mp hτ]

/-- The finset $S_{n,k} = \{\pi \in S_n : \Theta^k(\pi) \in FP_n\}$. -/
@[expose] def permStabilizeSet (n k : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun ω ↦ IsThetaFixed (lehmerThetaInt^[k] (fun i ↦ (ω i : ℤ)))

theorem permStabilizeSet_def (n k : ℕ) :
    permStabilizeSet n k =
      Finset.univ.filter (fun ω : Equiv.Perm (Fin n) ↦
        IsThetaFixed (lehmerThetaInt^[k] (fun i ↦ (ω i : ℤ)))) := rfl

@[simp, grind =]
theorem mem_permStabilizeSet {n k : ℕ} {ω : Equiv.Perm (Fin n)} :
    ω ∈ permStabilizeSet n k ↔ IsThetaFixed (lehmerThetaInt^[k] (fun i ↦ (ω i : ℤ))) := by
  simp [permStabilizeSet]

/-- The finset $I_{n,k} = \{\sigma \in I_n : \Theta^k(\sigma) \in FP_n\}$. -/
@[expose] def invSeqStabilizeSet (n k : ℕ) : Finset (InversionSequence n) :=
  Finset.univ.filter fun σ ↦ invSeqTheta^[k] σ ∈ invSeqFixedPoints n

theorem invSeqStabilizeSet_def (n k : ℕ) :
    invSeqStabilizeSet n k =
      Finset.univ.filter (fun σ : InversionSequence n ↦
        invSeqTheta^[k] σ ∈ invSeqFixedPoints n) := rfl

@[simp, grind =]
theorem mem_invSeqStabilizeSet {n k : ℕ} {σ : InversionSequence n} :
    σ ∈ invSeqStabilizeSet n k ↔ invSeqTheta^[k] σ ∈ invSeqFixedPoints n := by
  simp [invSeqStabilizeSet]

@[simp, grind =]
theorem invSeqStabilizeSet_zero (n : ℕ) : invSeqStabilizeSet n 0 = invSeqFixedPoints n := by
  ext σ
  simp

/-- At `k = 0`, the only permutation in `permStabilizeSet n 0` is the identity permutation `1`. -/
theorem mem_permStabilizeSet_zero_iff {n : ℕ} {ω : Equiv.Perm (Fin n)} :
    ω ∈ permStabilizeSet n 0 ↔ ω = 1 := by
  rw [mem_permStabilizeSet, Function.iterate_zero, id_eq,
    isThetaFixed_iff_exists_mem_invSeqFixedPoints]
  constructor
  · rintro ⟨τ, _, hτ⟩
    have hle : ∀ i : Fin n, (ω i : ℕ) ≤ (i : ℕ) := fun i ↦ by
      have hi := hτ i
      have hτle := InversionSequence.val_le_coe τ i
      omega
    have hmono : StrictMono ω := by
      by_contra hnot
      have hsum : ∑ i : Fin n, (ω i : ℕ) = ∑ i : Fin n, (i : ℕ) :=
        Equiv.sum_comp ω (fun x : Fin n ↦ (x : ℕ))
      have heq_all : ∀ i : Fin n, (ω i : ℕ) = (i : ℕ) := by
        intro i
        by_contra hne
        have hlt_i : (ω i : ℕ) < (i : ℕ) := lt_of_le_of_ne (hle i) hne
        have hsum_lt : ∑ j : Fin n, (ω j : ℕ) < ∑ j : Fin n, (j : ℕ) :=
          Finset.sum_lt_sum (fun j _ ↦ hle j) ⟨i, Finset.mem_univ i, hlt_i⟩
        omega
      exact hnot fun a b hab ↦ Fin.lt_def.mpr (by rw [heq_all a, heq_all b]; exact hab)
    ext i
    exact congrArg Fin.val (congrFun hmono.eq_id i)
  · rintro rfl
    refine ⟨InversionSequence.ofBound (fun i ↦ i.1) (fun _ ↦ le_rfl),
      mem_invSeqFixedPoints.mpr ?_, fun i ↦ ?_⟩
    · ext i
      rw [val_invSeqTheta, InversionSequence.val_ofBound]
      have hset : (Finset.univ.filter fun j : Fin n ↦ j < i ∧
          (InversionSequence.ofBound (fun k : Fin n ↦ k.1) (fun _ ↦ le_rfl) j : ℕ) < i.1) =
          Finset.univ.filter fun j : Fin n ↦ (j : ℕ) < (i : ℕ) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, InversionSequence.val_ofBound,
          Fin.lt_def, and_self]
      rw [hset, Fin.card_filter_val_lt]
      exact Nat.min_eq_right i.2.le
    · simp

@[simp, grind =]
theorem permStabilizeSet_zero (n : ℕ) : permStabilizeSet n 0 = {1} := by
  ext ω
  simp only [Finset.mem_singleton, mem_permStabilizeSet_zero_iff]

/-- For `k ≥ 1`, `ω ∈ S_{n, k+1}` if and only if `Θ(ω) ∈ I_{n, k}`. -/
theorem mem_permStabilizeSet_succ_iff {n k : ℕ} {ω : Equiv.Perm (Fin n)} :
    ω ∈ permStabilizeSet n (k + 1) ↔ lehmerTheta ω ∈ invSeqStabilizeSet n k := by
  rw [mem_permStabilizeSet, mem_invSeqStabilizeSet, Function.iterate_succ_apply]
  have h0 : lehmerThetaInt (fun i ↦ (ω i : ℤ)) = fun i ↦ (lehmerTheta ω i : ℤ) := by
    funext i
    rw [lehmerThetaInt_apply]
    have hlt := lehmerTheta_comp_of_lt_iff (σ := fun j ↦ (ω j : ℕ))
      (f := fun m : ℕ ↦ (m : ℤ)) (fun _ _ ↦ Int.ofNat_lt.symm)
    have hnat := lehmerTheta_comp_of_lt_iff (σ := ω) (f := Fin.val) (fun _ _ ↦ Iff.rfl)
    exact congrArg (fun τ : InversionSequence n ↦ (τ i : ℤ)) (hlt.trans hnat)
  rw [h0, lehmerThetaInt_iterate_coe, isThetaFixed_iff_exists_mem_invSeqFixedPoints]
  constructor
  · rintro ⟨τ, hτ, heq⟩
    have hinv : invSeqTheta^[k] (lehmerTheta ω) = τ :=
      funext fun i ↦ Fin.ext (Int.ofNat.inj (heq i))
    rwa [hinv]
  · intro h
    exact ⟨invSeqTheta^[k] (lehmerTheta ω), h, fun _ ↦ rfl⟩

/-- Monotonicity $I_{n,k} \subseteq I_{n,k+1}$. -/
theorem invSeqStabilizeSet_subset_succ (n k : ℕ) :
    invSeqStabilizeSet n k ⊆ invSeqStabilizeSet n (k + 1) := by
  intro σ hσ
  rw [mem_invSeqStabilizeSet] at hσ ⊢
  rw [Function.iterate_succ_apply', mem_invSeqFixedPoints.mp hσ]
  exact hσ

/-- Monotonicity $S_{n,k} \subseteq S_{n,k+1}$. -/
theorem permStabilizeSet_subset_succ (n k : ℕ) :
    permStabilizeSet n k ⊆ permStabilizeSet n (k + 1) := by
  intro ω hω
  rw [mem_permStabilizeSet] at hω ⊢
  rw [Function.iterate_succ_apply', hω]
  exact hω

/-- Monotonicity $I_{n,k} \subseteq I_{n,m}$ for `k ≤ m`. -/
theorem invSeqStabilizeSet_subset_of_le {n k m : ℕ} (hkm : k ≤ m) :
    invSeqStabilizeSet n k ⊆ invSeqStabilizeSet n m := by
  induction hkm with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (invSeqStabilizeSet_subset_succ n _)

/-- Monotonicity $S_{n,k} \subseteq S_{n,m}$ for `k ≤ m`. -/
theorem permStabilizeSet_subset_of_le {n k m : ℕ} (hkm : k ≤ m) :
    permStabilizeSet n k ⊆ permStabilizeSet n m := by
  induction hkm with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (permStabilizeSet_subset_succ n _)

/-- For `k ≥ 1`, $\Theta(S_{n,k}) = I_{n,k-1}$ (Section 2). -/
theorem image_lehmerTheta_permStabilizeSet_succ (n k : ℕ) :
    (permStabilizeSet n (k + 1)).image
        (fun ω : Equiv.Perm (Fin n) ↦ lehmerTheta ω) =
      invSeqStabilizeSet n k := by
  ext σ
  simp only [Finset.mem_image, mem_permStabilizeSet_succ_iff]
  constructor
  · rintro ⟨ω, hω, rfl⟩
    exact hω
  · intro hσ
    obtain ⟨ω, rfl⟩ := (bijective_lehmerTheta n).surjective σ
    exact ⟨ω, hσ, rfl⟩

/-- Consequently $|S_{n,k+1}| = |I_{n,k}|$ for all `n, k : ℕ`. -/
theorem card_permStabilizeSet_succ (n k : ℕ) :
    (permStabilizeSet n (k + 1)).card = (invSeqStabilizeSet n k).card := by
  rw [← image_lehmerTheta_permStabilizeSet_succ n k,
    Finset.card_image_of_injective _ (bijective_lehmerTheta n).injective]

end StabilizationSets

section Examples

/-- Section 2 example: for $\sigma = (4, 8, 1, 3, 5, 4)$, $\Theta(\sigma) = (0, 1, 0, 1, 3, 2)$. -/
theorem example_lehmerTheta_six :
    (fun i : Fin 6 ↦ lehmerThetaInt ![4, 8, 1, 3, 5, 4] i) = ![0, 1, 0, 1, 3, 2] := by
  decide

/-- Section 2 counterexample: $\sigma = (2, 0, 1, 2)$ has $\Theta(\sigma) = (0, 0, 1, 2)$, so
$\sigma_0 > \sigma_2$ and $\sigma_0 = \sigma_3$, yet $\Theta(\sigma)_0 < \Theta(\sigma)_2$ and
$\Theta(\sigma)_0 < \Theta(\sigma)_3$. -/
theorem counterexample_lehmerTheta_order_four :
    let σ : Fin 4 → ℤ := ![2, 0, 1, 2]
    let τ := lehmerThetaInt σ
    τ = ![0, 0, 1, 2] ∧
      σ 2 < σ 0 ∧ τ 0 < τ 2 ∧
      σ 0 = σ 3 ∧ τ 0 < τ 3 := by
  decide

end Examples

end Papers.arxiv_2608_24476
