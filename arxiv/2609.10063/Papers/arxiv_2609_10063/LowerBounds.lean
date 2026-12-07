module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aksel Eruysal, S. Kaan Gürbüzer,
   "Asymptotic Bounds for Irredundant Covers of Square Grids by 2 x 2 Cards", arXiv:2609.10063
   (v2), https://arxiv.org/abs/2609.10063v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_10063.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Normed.Field.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Parity and Protected Period-Four Lower Bounds

This module formalizes Section 4 of Aksel Eruysal and S. Kaan Gürbüzer, *"Asymptotic Bounds for
Irredundant Covers of Square Grids by `2 × 2` Cards"* (`arXiv:2609.10063v2`), under standard Lean
axioms: the product parity cover giving `F(m) ≥ ⌈m / 2⌉^2`, the infinite period-four staircase
pattern on `ℤ × ℤ`, and the protected period-four staircase cover with boundary repairs proving
`F(m) ≥ m^2 / 2 - 2 m + 3` for `m ≥ 6` and `liminf_{m → ∞} F(m) / m^2 ≥ 1 / 2`.

## Main declarations

- Parity cover and bounds: `parityCoords`, `parityCover`, `isIrredundantCover_parityCover`,
  `ceil_half_sq_le_maxIrredundantCard`, `quarter_sq_le_maxIrredundantCard`,
  `ceil_half_sq_sub_quarter_sq_isBigO`.
- Infinite period-four staircase: `IsStaircaseCorner`, `infiniteStaircaseCards`,
  `ncard_infiniteStaircaseCards_containing_eq_one_or_three`,
  `exists_privateSquare_infiniteStaircaseCards`.
- Protected period-four cover and asymptotic density: `protectedCore`, `staircaseCoreCards`,
  `boundaryRepairCards`, `protectedStaircaseCover`, `isIrredundantCover_protectedStaircaseCover`,
  `card_staircaseCoreCards`, `half_sq_sub_two_mul_add_three_le_maxIrredundantCard`,
  `half_sq_sub_two_mul_le_maxIrredundantCard`, `half_le_liminf_maxIrredundantCard_div_sq`.

## Source correspondence

- `arXiv:2609.10063v2`, Section 4: Theorem 4.1 (lines 982–1014), Lemma 4.2
  `\label{lem:infinite-staircase}` (lines 1016–1054), Theorem 4.3
  `\label{thm:staircase-lower-bound}` (lines 1056–1202).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_10063

open Finset

/-! ### One-dimensional and product parity covers -/

/-- The coordinate set `A_m = {a ∈ {1, …, m - 1} : a ≡ 1 (mod 2) or a = m - 1}`. -/
def parityCoords (m : ℕ) : Finset ℤ :=
  (Finset.Icc (1 : ℤ) ((m : ℤ) - 1)).filter fun a ↦ a % 2 = 1 ∨ a = (m : ℤ) - 1
/-- Definitional equation for `parityCoords`. -/
theorem parityCoords_def (m : ℕ) :
    parityCoords m =
      (Finset.Icc (1 : ℤ) ((m : ℤ) - 1)).filter fun a ↦ a % 2 = 1 ∨ a = (m : ℤ) - 1 := by rfl
/-- Membership characterization for `parityCoords`. -/
@[simp] theorem mem_parityCoords {m : ℕ} {a : ℤ} :
    a ∈ parityCoords m ↔ (1 ≤ a ∧ a ≤ (m : ℤ) - 1) ∧ (a % 2 = 1 ∨ a = (m : ℤ) - 1) := by
  simp [parityCoords]

private theorem int_ceil_half (m : ℕ) : Int.ceil ((m : ℝ) / 2) = (((m + 1) / 2 : ℕ) : ℤ) := by
  set q : ℕ := (m + 1) / 2
  rw [Int.ceil_eq_iff, Int.cast_natCast]
  have h₁ : (m : ℝ) ≤ 2 * (q : ℝ) := by exact_mod_cast (show m ≤ 2 * q by omega)
  have h₂ : 2 * (q : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (show 2 * q ≤ m + 1 by omega)
  constructor <;> linarith

private theorem exists_mem_parityCoords_cover {m : ℕ} (hm : 2 ≤ m) {x : ℤ}
    (hx : 1 ≤ x ∧ x ≤ (m : ℤ)) : ∃ a ∈ parityCoords m, x = a ∨ x = a + 1 := by
  by_cases hxm : x = (m : ℤ)
  · exact ⟨(m : ℤ) - 1, mem_parityCoords.mpr (by omega), by omega⟩
  · by_cases hodd : x % 2 = 1
    · exact ⟨x, mem_parityCoords.mpr (by omega), Or.inl rfl⟩
    · exact ⟨x - 1, mem_parityCoords.mpr (by omega), by omega⟩

private def privateCoord (m : ℕ) (a : ℤ) : ℤ := if a % 2 = 1 then a else (m : ℤ)

private theorem privateCoord_spec {m : ℕ} {a : ℤ} (ha : a ∈ parityCoords m) :
    (1 ≤ privateCoord m a ∧ privateCoord m a ≤ (m : ℤ)) ∧
      (privateCoord m a = a ∨ privateCoord m a = a + 1) ∧
      ∀ a' ∈ parityCoords m, (privateCoord m a = a' ∨ privateCoord m a = a' + 1) → a' = a := by
  rw [mem_parityCoords] at ha; unfold privateCoord; split_ifs with hodd
  · refine ⟨⟨by omega, by omega⟩, Or.inl rfl, fun a' ha' _ ↦ ?_⟩
    rw [mem_parityCoords] at ha'; omega
  · refine ⟨⟨by omega, le_rfl⟩, Or.inr (by omega), fun a' ha' _ ↦ ?_⟩
    rw [mem_parityCoords] at ha'; omega

/-- Cardinality of `A_m` in terms of integer division for `m ≥ 2`. -/
theorem card_parityCoords {m : ℕ} (hm : 2 ≤ m) : (parityCoords m).card = (m + 1) / 2 := by
  have heq : parityCoords m =
      (Finset.range ((m + 1) / 2)).image fun k : ℕ ↦ min (2 * (k : ℤ) + 1) ((m : ℤ) - 1) := by
    ext a; simp only [mem_parityCoords, mem_image, mem_range]
    refine ⟨fun ha ↦ ⟨a.toNat / 2, by omega, ?_⟩, fun ⟨k, hk, hka⟩ ↦ ?_⟩
    · rcases le_total (2 * ((a.toNat / 2 : ℕ) : ℤ) + 1) ((m : ℤ) - 1) with h | h <;>
        [rw [min_eq_left h]; rw [min_eq_right h]] <;> omega
    · subst hka; rcases le_total (2 * (k : ℤ) + 1) ((m : ℤ) - 1) with h | h <;>
        [rw [min_eq_left h]; rw [min_eq_right h]] <;> omega
  rw [heq, card_image_of_injOn, card_range]
  intro k₁ hk₁ k₂ hk₂ hmin
  simp only [Finset.mem_coe, mem_range] at hk₁ hk₂; dsimp only at hmin
  rcases le_total (2 * (k₁ : ℤ) + 1) ((m : ℤ) - 1) with h₁ | h₁ <;>
    rcases le_total (2 * (k₂ : ℤ) + 1) ((m : ℤ) - 1) with h₂ | h₂
  · rw [min_eq_left h₁, min_eq_left h₂] at hmin; omega
  · rw [min_eq_left h₁, min_eq_right h₂] at hmin; omega
  · rw [min_eq_right h₁, min_eq_left h₂] at hmin; omega
  · omega

/-- Cardinality of `A_m` equals `⌈m / 2⌉` for `m ≥ 2`. -/
theorem card_parityCoords_eq_ceil {m : ℕ} (hm : 2 ≤ m) :
    ((parityCoords m).card : ℤ) = Int.ceil ((m : ℝ) / 2) := by
  rw [card_parityCoords hm, int_ceil_half]

/-- The product parity card family `{C_{a,b} : a, b ∈ A_m}` on `G_m`. -/
def parityCover (m : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (parityCoords m ×ˢ parityCoords m).image fun p ↦ cardAt p.1 p.2
/-- Definitional equation for `parityCover`. -/
theorem parityCover_def (m : ℕ) :
    parityCover m = (parityCoords m ×ˢ parityCoords m).image fun p ↦ cardAt p.1 p.2 := by rfl
/-- Membership characterization for `parityCover`. -/
@[simp] theorem mem_parityCover {m : ℕ} {C : Finset (ℤ × ℤ)} :
    C ∈ parityCover m ↔ ∃ a ∈ parityCoords m, ∃ b ∈ parityCoords m, C = cardAt a b := by
  simp only [parityCover, mem_image, mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h.symm⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h.symm⟩⟩

/-- For every `m ≥ 2`, `parityCover m` is an irredundant cover of `G_m`. -/
theorem isIrredundantCover_parityCover {m : ℕ} (hm : 2 ≤ m) :
    IsIrredundantCover m (parityCover m) := by
  rw [isIrredundantCover_def, isConfiguration_def]
  refine ⟨⟨fun C hC ↦ ?_, cardAt 1 1, mem_parityCover.mpr
      ⟨1, mem_parityCoords.mpr (by omega), 1, mem_parityCoords.mpr (by omega), rfl⟩⟩, ?_, ?_⟩
  · rcases mem_parityCover.mp hC with ⟨a, ha, b, hb, rfl⟩
    exact cardAt_mem_allCards.mpr ⟨(mem_parityCoords.mp ha).1, (mem_parityCoords.mp hb).1⟩
  · intro ⟨x, y⟩ hxy; rw [mem_grid] at hxy
    obtain ⟨a, ha, hxa⟩ := exists_mem_parityCoords_cover hm hxy.1
    obtain ⟨b, hb, hyb⟩ := exists_mem_parityCoords_cover hm hxy.2
    exact coverMult_pos_iff.mpr ⟨cardAt a b, mem_parityCover.mpr ⟨a, ha, b, hb, rfl⟩,
      mem_cardAt.mpr ⟨hxa, hyb⟩⟩
  · intro C hC
    rcases mem_parityCover.mp hC with ⟨a, ha, b, hb, rfl⟩
    obtain ⟨_, hta, huniq_a⟩ := privateCoord_spec ha
    obtain ⟨_, htb, huniq_b⟩ := privateCoord_spec hb
    refine ⟨(privateCoord m a, privateCoord m b),
      isPrivateSquare_iff_unique.mpr ⟨hC, mem_cardAt.mpr ⟨hta, htb⟩, fun D hD hxD ↦ ?_⟩⟩
    rcases mem_parityCover.mp hD with ⟨a', ha', b', hb', rfl⟩
    rw [mem_cardAt] at hxD; rw [huniq_a a' ha' hxD.1, huniq_b b' hb' hxD.2]

/-- Exact cardinality of `parityCover m` for `m ≥ 2`. -/
theorem card_parityCover {m : ℕ} (hm : 2 ≤ m) : (parityCover m).card = ((m + 1) / 2) ^ 2 := by
  rw [parityCover, card_image_of_injective, card_product, card_parityCoords hm, sq]
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; obtain ⟨rfl, rfl⟩ := cardAt_injective h; rfl

/-- For `m ≥ 2`, the family `irredundantCovers m` of irredundant covers of `G_m` is nonempty. -/
theorem irredundantCovers_nonempty {m : ℕ} (hm : 2 ≤ m) : (irredundantCovers m).Nonempty :=
  ⟨parityCover m, mem_irredundantCovers.mpr (isIrredundantCover_parityCover hm)⟩

/-- For `m ≥ 2`, `maxIrredundantCard m` is the greatest irredundant cover size on `G_m`. -/
theorem isGreatest_maxIrredundantCard {m : ℕ} (hm : 2 ≤ m) :
    IsGreatest {k : ℕ | ∃ U, IsIrredundantCover m U ∧ U.card = k} (maxIrredundantCard m) :=
  ⟨exists_irredundantCover_card_eq_maxIrredundantCard (irredundantCovers_nonempty hm),
    fun _ ⟨_, hU, h⟩ ↦ h ▸ card_le_maxIrredundantCard hU⟩

/-- Parity lower bound: `⌈m / 2⌉^2 ≤ F(m)` for every `m ≥ 2`. -/
theorem ceil_half_sq_le_maxIrredundantCard {m : ℕ} (hm : 2 ≤ m) :
    (Int.ceil ((m : ℝ) / 2)) ^ 2 ≤ (maxIrredundantCard m : ℤ) := by
  have hle := card_le_maxIrredundantCard (isIrredundantCover_parityCover hm)
  rw [card_parityCover hm] at hle; rw [int_ceil_half]; exact_mod_cast hle

/-- Quadratic parity lower bound: `m^2 / 4 ≤ F(m)` for every `m ≥ 2`. -/
theorem quarter_sq_le_maxIrredundantCard {m : ℕ} (hm : 2 ≤ m) :
    (1 / 4 : ℝ) * (m : ℝ) ^ 2 ≤ (maxIrredundantCard m : ℝ) := by
  have hceil : (m : ℝ) / 2 ≤ (Int.ceil ((m : ℝ) / 2) : ℝ) := Int.le_ceil _
  have hm0 : (0 : ℝ) ≤ (m : ℝ) / 2 := by positivity
  have hF : (Int.ceil ((m : ℝ) / 2) : ℝ) ^ 2 ≤ (maxIrredundantCard m : ℝ) := by
    exact_mod_cast ceil_half_sq_le_maxIrredundantCard hm
  nlinarith

/-- The difference `⌈m / 2⌉^2 - m^2 / 4` has linear order `O(m)` as `m → ∞`. -/
theorem ceil_half_sq_sub_quarter_sq_isBigO :
    (fun m : ℕ ↦ (Int.ceil ((m : ℝ) / 2) : ℝ) ^ 2 - (1 / 4 : ℝ) * (m : ℝ) ^ 2) =O[Filter.atTop]
      (fun m : ℕ ↦ (m : ℝ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.mpr ⟨1, fun m hm ↦ ?_⟩⟩
  have hlo : (m : ℝ) / 2 ≤ (Int.ceil ((m : ℝ) / 2) : ℝ) := Int.le_ceil _
  have hhi : (Int.ceil ((m : ℝ) / 2) : ℝ) ≤ (m : ℝ) / 2 + 1 := (Int.ceil_lt_add_one _).le
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by nlinarith),
    abs_of_nonneg (by linarith)]
  nlinarith

/-! ### The infinite period-four staircase pattern -/

/-- Upper-left corner condition `b - a ≡ 0` or `3 (mod 4)` for the infinite staircase pattern. -/
def IsStaircaseCorner (a b : ℤ) : Prop := (b - a) % 4 = 0 ∨ (b - a) % 4 = 3
/-- Definitional iff for `IsStaircaseCorner`. -/
theorem isStaircaseCorner_def (a b : ℤ) :
    IsStaircaseCorner a b ↔ (b - a) % 4 = 0 ∨ (b - a) % 4 = 3 := by rfl
/-- Simp characterization of `IsStaircaseCorner`. -/
@[simp] theorem isStaircaseCorner_iff {a b : ℤ} :
    IsStaircaseCorner a b ↔ (b - a) % 4 = 0 ∨ (b - a) % 4 = 3 := by rfl

/-- The infinite family of `2 × 2` cards `C_{a,b}` on `ℤ × ℤ` with `IsStaircaseCorner a b`. -/
def infiniteStaircaseCards : Set (Finset (ℤ × ℤ)) :=
  {C | ∃ a b : ℤ, IsStaircaseCorner a b ∧ C = cardAt a b}
/-- Definitional equation for `infiniteStaircaseCards`. -/
theorem infiniteStaircaseCards_def :
    infiniteStaircaseCards = {C | ∃ a b : ℤ, IsStaircaseCorner a b ∧ C = cardAt a b} := by rfl
/-- Membership characterization for `infiniteStaircaseCards`. -/
@[simp] theorem mem_infiniteStaircaseCards {C : Finset (ℤ × ℤ)} :
    C ∈ infiniteStaircaseCards ↔ ∃ a b : ℤ, IsStaircaseCorner a b ∧ C = cardAt a b := by rfl
/-- A card `cardAt a b` belongs to `infiniteStaircaseCards` iff `IsStaircaseCorner a b`. -/
theorem cardAt_mem_infiniteStaircaseCards {a b : ℤ} :
    cardAt a b ∈ infiniteStaircaseCards ↔ IsStaircaseCorner a b := by
  simp only [mem_infiniteStaircaseCards, eq_comm (a := cardAt a b), cardAt_eq_cardAt_iff]
  exact ⟨fun ⟨_, _, h, rfl, rfl⟩ ↦ h, fun h ↦ ⟨a, b, h, rfl, rfl⟩⟩

private theorem mem_infiniteStaircaseCards_and_mem_iff {C : Finset (ℤ × ℤ)} {x : ℤ × ℤ} :
    (C ∈ infiniteStaircaseCards ∧ x ∈ C) ↔
      ∃ a b : ℤ, ((b - a) % 4 = 0 ∨ (b - a) % 4 = 3) ∧
        (a = x.1 - 1 ∨ a = x.1) ∧ (b = x.2 - 1 ∨ b = x.2) ∧ C = cardAt a b := by
  refine ⟨fun ⟨⟨a, b, hc, hC⟩, hx⟩ ↦ ?_, fun ⟨a, b, hc, _, _, hC⟩ ↦ hC ▸
    ⟨cardAt_mem_infiniteStaircaseCards.mpr hc, mem_cardAt.mpr ⟨by omega, by omega⟩⟩⟩
  subst hC; rw [mem_cardAt] at hx; rw [isStaircaseCorner_iff] at hc
  exact ⟨a, b, hc, by omega, by omega, rfl⟩

private theorem infiniteStaircaseCards_containing_mod_one {x : ℤ × ℤ} (hd : (x.2 - x.1) % 4 = 1) :
    {C ∈ infiniteStaircaseCards | x ∈ C} = {cardAt x.1 (x.2 - 1)} := by
  ext C
  simp only [Set.mem_ofPred_eq, mem_infiniteStaircaseCards_and_mem_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, _, ha, hb, hC⟩ ↦ by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      omega, fun hC ↦ ⟨x.1, x.2 - 1, by omega, Or.inr rfl, Or.inl rfl, hC⟩⟩

private theorem infiniteStaircaseCards_containing_mod_two {x : ℤ × ℤ} (hd : (x.2 - x.1) % 4 = 2) :
    {C ∈ infiniteStaircaseCards | x ∈ C} = {cardAt (x.1 - 1) x.2} := by
  ext C
  simp only [Set.mem_ofPred_eq, mem_infiniteStaircaseCards_and_mem_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, _, ha, hb, hC⟩ ↦ by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      omega, fun hC ↦ ⟨x.1 - 1, x.2, by omega, Or.inl rfl, Or.inr rfl, hC⟩⟩

/-- Every square in `ℤ × ℤ` is covered either once or three times by `infiniteStaircaseCards`. -/
theorem ncard_infiniteStaircaseCards_containing_eq_one_or_three (x : ℤ × ℤ) :
    {C ∈ infiniteStaircaseCards | x ∈ C}.ncard = 1 ∨
      {C ∈ infiniteStaircaseCards | x ∈ C}.ncard = 3 := by
  rcases (show (x.2 - x.1) % 4 = 0 ∨ (x.2 - x.1) % 4 = 1 ∨
      (x.2 - x.1) % 4 = 2 ∨ (x.2 - x.1) % 4 = 3 by omega) with h0 | h1 | h2 | h3
  · right
    have heq : {C ∈ infiniteStaircaseCards | x ∈ C} =
        ↑({cardAt (x.1 - 1) (x.2 - 1), cardAt x.1 (x.2 - 1), cardAt x.1 x.2} :
          Finset (Finset (ℤ × ℤ))) := by
      ext C; simp only [Set.mem_ofPred_eq, mem_infiniteStaircaseCards_and_mem_iff, coe_insert,
        coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with ⟨_, _, _, rfl | rfl, rfl | rfl, rfl⟩ <;> first | omega | simp
      · rcases h with rfl | rfl | rfl <;> refine ⟨_, _, by omega, ?_, ?_, rfl⟩ <;> simp
    rw [heq, Set.ncard_coe_finset, card_insert_of_notMem, card_insert_of_notMem,
      card_singleton] <;> (simp only [mem_insert, mem_singleton, cardAt_eq_cardAt_iff]; omega)
  · left; rw [infiniteStaircaseCards_containing_mod_one h1, Set.ncard_singleton]
  · left; rw [infiniteStaircaseCards_containing_mod_two h2, Set.ncard_singleton]
  · right
    have heq : {C ∈ infiniteStaircaseCards | x ∈ C} =
        ↑({cardAt (x.1 - 1) (x.2 - 1), cardAt (x.1 - 1) x.2, cardAt x.1 x.2} :
          Finset (Finset (ℤ × ℤ))) := by
      ext C; simp only [Set.mem_ofPred_eq, mem_infiniteStaircaseCards_and_mem_iff, coe_insert,
        coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · rcases h with ⟨_, _, _, rfl | rfl, rfl | rfl, rfl⟩ <;> first | omega | simp
      · rcases h with rfl | rfl | rfl <;> refine ⟨_, _, by omega, ?_, ?_, rfl⟩ <;> simp
    rw [heq, Set.ncard_coe_finset, card_insert_of_notMem, card_insert_of_notMem,
      card_singleton] <;> (simp only [mem_insert, mem_singleton, cardAt_eq_cardAt_iff]; omega)

/-- Every card in `infiniteStaircaseCards` has a private square in the infinite periodic
configuration, witnessed by `(a, b + 1)` when `b - a ≡ 0 (mod 4)` and `(a + 1, b)` when
`b - a ≡ 3 (mod 4)`. -/
theorem exists_privateSquare_infiniteStaircaseCards {C : Finset (ℤ × ℤ)}
    (hC : C ∈ infiniteStaircaseCards) :
    ∃ x ∈ C, {D ∈ infiniteStaircaseCards | x ∈ D} = {C} := by
  rcases hC with ⟨a, b, h0 | h3, rfl⟩
  · exact ⟨(a, b + 1), by simp, by
      simpa using infiniteStaircaseCards_containing_mod_one (x := (a, b + 1)) (by omega)⟩
  · exact ⟨(a + 1, b), by simp, by
      simpa using infiniteStaircaseCards_containing_mod_two (x := (a + 1, b)) (by omega)⟩

/-! ### The protected period-four staircase construction -/

/-- The protected core `Q = {3, …, m - 2} × {3, …, m - 2}` inside `G_m`. -/
def protectedCore (m : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Icc 3 ((m : ℤ) - 2) ×ˢ Finset.Icc 3 ((m : ℤ) - 2)
/-- Definitional equation for `protectedCore`. -/
theorem protectedCore_def (m : ℕ) :
    protectedCore m = Finset.Icc 3 ((m : ℤ) - 2) ×ˢ Finset.Icc 3 ((m : ℤ) - 2) := by rfl
/-- Membership characterization for `protectedCore`. -/
@[simp] theorem mem_protectedCore {m : ℕ} {x : ℤ × ℤ} :
    x ∈ protectedCore m ↔ (3 ≤ x.1 ∧ x.1 ≤ (m : ℤ) - 2) ∧ (3 ≤ x.2 ∧ x.2 ≤ (m : ℤ) - 2) := by
  simp [protectedCore]

/-- The retained staircase family `𝒫` of staircase cards whose explicit private square lies in
`protectedCore m`. -/
def staircaseCoreCards (m : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (((protectedCore m).filter fun x ↦ (x.2 - x.1) % 4 = 1).image fun x ↦ cardAt x.1 (x.2 - 1)) ∪
    (((protectedCore m).filter fun x ↦ (x.2 - x.1) % 4 = 2).image fun x ↦ cardAt (x.1 - 1) x.2)
/-- Definitional equation for `staircaseCoreCards`. -/
theorem staircaseCoreCards_def (m : ℕ) :
    staircaseCoreCards m =
      (((protectedCore m).filter fun x ↦ (x.2 - x.1) % 4 = 1).image
          fun x ↦ cardAt x.1 (x.2 - 1)) ∪
        (((protectedCore m).filter fun x ↦ (x.2 - x.1) % 4 = 2).image
          fun x ↦ cardAt (x.1 - 1) x.2) := by rfl
/-- Membership characterization for `staircaseCoreCards`. -/
@[simp] theorem mem_staircaseCoreCards {m : ℕ} {C : Finset (ℤ × ℤ)} :
    C ∈ staircaseCoreCards m ↔
      (∃ x ∈ protectedCore m, (x.2 - x.1) % 4 = 1 ∧ C = cardAt x.1 (x.2 - 1)) ∨
        (∃ x ∈ protectedCore m, (x.2 - x.1) % 4 = 2 ∧ C = cardAt (x.1 - 1) x.2) := by
  simp only [staircaseCoreCards, mem_union, mem_image, mem_filter]
  exact ⟨fun h ↦ h.imp (fun ⟨x, ⟨hx, h1⟩, hc⟩ ↦ ⟨x, hx, h1, hc.symm⟩)
      (fun ⟨x, ⟨hx, h2⟩, hc⟩ ↦ ⟨x, hx, h2, hc.symm⟩),
    fun h ↦ h.imp (fun ⟨x, hx, h1, hc⟩ ↦ ⟨x, ⟨hx, h1⟩, hc.symm⟩)
      (fun ⟨x, hx, h2, hc⟩ ↦ ⟨x, ⟨hx, h2⟩, hc.symm⟩)⟩

/-- Rectangular parity repair cards covering the top strip `T = {1, 2} × {1, …, m}`. -/
def topRepairCards (m : ℕ) : Finset (Finset (ℤ × ℤ)) := (parityCoords m).image fun b ↦ cardAt 1 b
/-- Definitional equation for `topRepairCards`. -/
theorem topRepairCards_def (m : ℕ) :
    topRepairCards m = (parityCoords m).image fun b ↦ cardAt 1 b := by rfl
/-- Membership characterization for `topRepairCards`. -/
@[simp] theorem mem_topRepairCards {m : ℕ} {C : Finset (ℤ × ℤ)} :
    C ∈ topRepairCards m ↔ ∃ b ∈ parityCoords m, C = cardAt 1 b := by
  simp [topRepairCards, eq_comm]

/-- Rectangular parity repair cards covering the bottom strip `B = {m - 1, m} × {1, …, m}`. -/
def bottomRepairCards (m : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (parityCoords m).image fun b ↦ cardAt ((m : ℤ) - 1) b
/-- Definitional equation for `bottomRepairCards`. -/
theorem bottomRepairCards_def (m : ℕ) :
    bottomRepairCards m = (parityCoords m).image fun b ↦ cardAt ((m : ℤ) - 1) b := by rfl
/-- Membership characterization for `bottomRepairCards`. -/
@[simp] theorem mem_bottomRepairCards {m : ℕ} {C : Finset (ℤ × ℤ)} :
    C ∈ bottomRepairCards m ↔ ∃ b ∈ parityCoords m, C = cardAt ((m : ℤ) - 1) b := by
  simp [bottomRepairCards, eq_comm]

/-- Rectangular parity repair cards covering the left strip `L = {3, …, m - 2} × {1, 2}`. -/
def leftRepairCards (m : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (parityCoords (m - 4)).image fun a ↦ cardAt (a + 2) 1
/-- Definitional equation for `leftRepairCards`. -/
theorem leftRepairCards_def (m : ℕ) :
    leftRepairCards m = (parityCoords (m - 4)).image fun a ↦ cardAt (a + 2) 1 := by rfl
/-- Membership characterization for `leftRepairCards`. -/
@[simp] theorem mem_leftRepairCards {m : ℕ} {C : Finset (ℤ × ℤ)} :
    C ∈ leftRepairCards m ↔ ∃ a ∈ parityCoords (m - 4), C = cardAt (a + 2) 1 := by
  simp [leftRepairCards, eq_comm]

/-- Rectangular parity repair cards covering the right strip `R = {3, …, m - 2} × {m - 1, m}`. -/
def rightRepairCards (m : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  (parityCoords (m - 4)).image fun a ↦ cardAt (a + 2) ((m : ℤ) - 1)
/-- Definitional equation for `rightRepairCards`. -/
theorem rightRepairCards_def (m : ℕ) :
    rightRepairCards m = (parityCoords (m - 4)).image fun a ↦ cardAt (a + 2) ((m : ℤ) - 1) := by
  rfl
/-- Membership characterization for `rightRepairCards`. -/
@[simp] theorem mem_rightRepairCards {m : ℕ} {C : Finset (ℤ × ℤ)} :
    C ∈ rightRepairCards m ↔
      ∃ a ∈ parityCoords (m - 4), C = cardAt (a + 2) ((m : ℤ) - 1) := by
  simp [rightRepairCards, eq_comm]

/-- The combined boundary repair family `ℛ` on the four strips `T, B, L, R` around `Q`. -/
def boundaryRepairCards (m : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  topRepairCards m ∪ bottomRepairCards m ∪ leftRepairCards m ∪ rightRepairCards m
/-- Definitional equation for `boundaryRepairCards`. -/
theorem boundaryRepairCards_def (m : ℕ) :
    boundaryRepairCards m =
      topRepairCards m ∪ bottomRepairCards m ∪ leftRepairCards m ∪ rightRepairCards m := by rfl
/-- Membership characterization for `boundaryRepairCards`. -/
@[simp] theorem mem_boundaryRepairCards {m : ℕ} {C : Finset (ℤ × ℤ)} :
    C ∈ boundaryRepairCards m ↔
      C ∈ topRepairCards m ∨ C ∈ bottomRepairCards m ∨
        C ∈ leftRepairCards m ∨ C ∈ rightRepairCards m := by
  simp only [boundaryRepairCards, mem_union]; tauto

/-- The protected period-four staircase cover `𝒰 = 𝒫 ∪ ℛ` of `G_m`. -/
def protectedStaircaseCover (m : ℕ) : Finset (Finset (ℤ × ℤ)) :=
  staircaseCoreCards m ∪ boundaryRepairCards m
/-- Definitional equation for `protectedStaircaseCover`. -/
theorem protectedStaircaseCover_def (m : ℕ) :
    protectedStaircaseCover m = staircaseCoreCards m ∪ boundaryRepairCards m := by rfl
/-- Membership characterization for `protectedStaircaseCover`. -/
@[simp] theorem mem_protectedStaircaseCover {m : ℕ} {C : Finset (ℤ × ℤ)} :
    C ∈ protectedStaircaseCover m ↔ C ∈ staircaseCoreCards m ∨ C ∈ boundaryRepairCards m := by
  simp [protectedStaircaseCover]

/-! ### Covering and irredundancy of the protected period-four cover -/

private theorem staircaseCoreCards_props {m : ℕ} {C : Finset (ℤ × ℤ)}
    (hC : C ∈ staircaseCoreCards m) :
    C ∈ allCards m ∧ C ∈ infiniteStaircaseCards ∧ C ⊆ interiorGrid m ∧
      ∃ x ∈ protectedCore m, x ∈ C ∧ {D ∈ infiniteStaircaseCards | x ∈ D} = {C} := by
  rcases mem_staircaseCoreCards.mp hC with ⟨x, hxQ, h1, rfl⟩ | ⟨x, hxQ, h2, rfl⟩
  · rw [mem_protectedCore] at hxQ
    exact ⟨cardAt_mem_allCards.mpr ⟨by omega, by omega⟩,
      cardAt_mem_infiniteStaircaseCards.mpr (Or.inl (by omega)),
      fun y hy ↦ by rw [mem_cardAt] at hy; rw [mem_interiorGrid_iff_Icc]; omega, x,
      mem_protectedCore.mpr hxQ, mem_cardAt.mpr ⟨Or.inl rfl, Or.inr (by omega)⟩,
      infiniteStaircaseCards_containing_mod_one h1⟩
  · rw [mem_protectedCore] at hxQ
    exact ⟨cardAt_mem_allCards.mpr ⟨by omega, by omega⟩,
      cardAt_mem_infiniteStaircaseCards.mpr (Or.inr (by omega)),
      fun y hy ↦ by rw [mem_cardAt] at hy; rw [mem_interiorGrid_iff_Icc]; omega, x,
      mem_protectedCore.mpr hxQ, mem_cardAt.mpr ⟨Or.inr (by omega), Or.inl rfl⟩,
      infiniteStaircaseCards_containing_mod_two h2⟩

private theorem exists_mem_staircaseCoreCards_of_mem_protectedCore {m : ℕ} (hm : 6 ≤ m)
    {x : ℤ × ℤ} (hx : x ∈ protectedCore m) : ∃ C ∈ staircaseCoreCards m, x ∈ C := by
  have hx' := mem_protectedCore.mp hx
  rcases (show (x.2 - x.1) % 4 = 0 ∨ (x.2 - x.1) % 4 = 1 ∨
      (x.2 - x.1) % 4 = 2 ∨ (x.2 - x.1) % 4 = 3 by omega) with h0 | h1 | h2 | h3
  · by_cases htop : 4 ≤ x.1
    · exact ⟨cardAt (x.1 - 1) (x.2 - 1), mem_staircaseCoreCards.mpr (Or.inl ⟨(x.1 - 1, x.2),
        mem_protectedCore.mpr ⟨by omega, hx'.2⟩, by omega, rfl⟩), mem_cardAt.mpr (by omega)⟩
    · by_cases hright : x.2 ≤ (m : ℤ) - 3
      · exact ⟨cardAt x.1 x.2, mem_staircaseCoreCards.mpr (Or.inl ⟨(x.1, x.2 + 1),
          mem_protectedCore.mpr ⟨hx'.1, by omega⟩, by omega, by simp⟩), mem_cardAt.mpr (by omega)⟩
      · exact ⟨cardAt x.1 (x.2 - 1), mem_staircaseCoreCards.mpr (Or.inr ⟨(x.1 + 1, x.2 - 1),
          mem_protectedCore.mpr ⟨by omega, by omega⟩, by omega, by simp⟩),
          mem_cardAt.mpr (by omega)⟩
  · exact ⟨cardAt x.1 (x.2 - 1), mem_staircaseCoreCards.mpr (Or.inl ⟨x, hx, h1, rfl⟩),
      mem_cardAt.mpr ⟨Or.inl rfl, Or.inr (by omega)⟩⟩
  · exact ⟨cardAt (x.1 - 1) x.2, mem_staircaseCoreCards.mpr (Or.inr ⟨x, hx, h2, rfl⟩),
      mem_cardAt.mpr ⟨Or.inr (by omega), Or.inl rfl⟩⟩
  · by_cases hleft : 4 ≤ x.2
    · exact ⟨cardAt (x.1 - 1) (x.2 - 1), mem_staircaseCoreCards.mpr (Or.inr ⟨(x.1, x.2 - 1),
        mem_protectedCore.mpr ⟨hx'.1, by omega⟩, by omega, rfl⟩), mem_cardAt.mpr (by omega)⟩
    · by_cases hbot : x.1 ≤ (m : ℤ) - 3
      · exact ⟨cardAt x.1 x.2, mem_staircaseCoreCards.mpr (Or.inr ⟨(x.1 + 1, x.2),
          mem_protectedCore.mpr ⟨by omega, hx'.2⟩, by omega, by simp⟩), mem_cardAt.mpr (by omega)⟩
      · exact ⟨cardAt (x.1 - 1) x.2, mem_staircaseCoreCards.mpr (Or.inl ⟨(x.1 - 1, x.2 + 1),
          mem_protectedCore.mpr ⟨by omega, by omega⟩, by omega, by simp⟩),
          mem_cardAt.mpr (by omega)⟩

private theorem mem_boundaryRepairCards_cases {m : ℕ} {C : Finset (ℤ × ℤ)}
    (hC : C ∈ boundaryRepairCards m) :
    (∃ b ∈ parityCoords m, C = cardAt 1 b) ∨
      (∃ b ∈ parityCoords m, C = cardAt ((m : ℤ) - 1) b) ∨
      (∃ a ∈ parityCoords (m - 4), C = cardAt (a + 2) 1) ∨
      (∃ a ∈ parityCoords (m - 4), C = cardAt (a + 2) ((m : ℤ) - 1)) := by
  simpa only [mem_boundaryRepairCards, mem_topRepairCards, mem_bottomRepairCards,
    mem_leftRepairCards, mem_rightRepairCards] using hC

private theorem not_mem_protectedCore_of_mem_boundaryRepairCards {m : ℕ}
    {C : Finset (ℤ × ℤ)} (hC : C ∈ boundaryRepairCards m) {x : ℤ × ℤ} (hx : x ∈ C) :
    x ∉ protectedCore m := by
  rw [mem_protectedCore]
  rcases mem_boundaryRepairCards_cases hC with
      ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
    (rw [mem_cardAt] at hx; (try rw [mem_parityCoords] at ha); omega)

private theorem disjoint_staircaseCoreCards_boundaryRepairCards (m : ℕ) :
    Disjoint (staircaseCoreCards m) (boundaryRepairCards m) :=
  disjoint_left.mpr fun _ hCP hCR ↦
    let ⟨_, _, _, _, hxQ, hxC, _⟩ := staircaseCoreCards_props hCP
    not_mem_protectedCore_of_mem_boundaryRepairCards hCR hxC hxQ

private theorem exists_mem_boundaryRepairCards_of_not_mem_protectedCore {m : ℕ} (hm : 6 ≤ m)
    {x : ℤ × ℤ} (hgrid : x ∈ grid m) (hnQ : x ∉ protectedCore m) :
    ∃ C ∈ boundaryRepairCards m, x ∈ C := by
  rw [mem_grid] at hgrid; rw [mem_protectedCore] at hnQ
  by_cases htop : x.1 ≤ 2
  · obtain ⟨b, hb, hxb⟩ := exists_mem_parityCoords_cover (by omega : 2 ≤ m) hgrid.2
    exact ⟨cardAt 1 b, mem_boundaryRepairCards.mpr (Or.inl (mem_topRepairCards.mpr ⟨b, hb, rfl⟩)),
      mem_cardAt.mpr ⟨by omega, hxb⟩⟩
  · by_cases hbot : (m : ℤ) - 1 ≤ x.1
    · obtain ⟨b, hb, hxb⟩ := exists_mem_parityCoords_cover (by omega : 2 ≤ m) hgrid.2
      exact ⟨cardAt ((m : ℤ) - 1) b,
        mem_boundaryRepairCards.mpr (Or.inr (Or.inl (mem_bottomRepairCards.mpr ⟨b, hb, rfl⟩))),
        mem_cardAt.mpr ⟨by omega, hxb⟩⟩
    · obtain ⟨a, ha, hxa⟩ := exists_mem_parityCoords_cover (by omega : 2 ≤ m - 4)
        (show 1 ≤ x.1 - 2 ∧ x.1 - 2 ≤ ((m - 4 : ℕ) : ℤ) by omega)
      by_cases hleft : x.2 ≤ 2
      · exact ⟨cardAt (a + 2) 1, mem_boundaryRepairCards.mpr
          (Or.inr (Or.inr (Or.inl (mem_leftRepairCards.mpr ⟨a, ha, rfl⟩)))),
          mem_cardAt.mpr ⟨by omega, by omega⟩⟩
      · exact ⟨cardAt (a + 2) ((m : ℤ) - 1), mem_boundaryRepairCards.mpr
          (Or.inr (Or.inr (Or.inr (mem_rightRepairCards.mpr ⟨a, ha, rfl⟩)))),
          mem_cardAt.mpr ⟨by omega, by omega⟩⟩

private theorem exists_boundary_private_of_mem_boundaryRepairCards {m : ℕ} (hm : 6 ≤ m)
    {C : Finset (ℤ × ℤ)} (hCR : C ∈ boundaryRepairCards m) :
    ∃ x ∈ C, x ∉ interiorGrid m ∧ ∀ D ∈ boundaryRepairCards m, x ∈ D → D = C := by
  rcases mem_boundaryRepairCards_cases hCR with
      ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
  · obtain ⟨_, htb, huniqb⟩ := privateCoord_spec hb
    refine ⟨(1, privateCoord m b), mem_cardAt.mpr ⟨Or.inl rfl, htb⟩,
      by rw [mem_interiorGrid_iff_Icc]; omega, fun D hDR hxD ↦ ?_⟩
    rcases mem_boundaryRepairCards_cases hDR with
        ⟨b', hb', rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, ha', rfl⟩ | ⟨_, ha', rfl⟩ <;>
      · rw [mem_cardAt] at hxD; try rw [mem_parityCoords] at ha'
        first | rw [huniqb b' hb' hxD.2] | omega
  · obtain ⟨_, htb, huniqb⟩ := privateCoord_spec hb
    refine ⟨((m : ℤ), privateCoord m b), mem_cardAt.mpr ⟨Or.inr (by omega), htb⟩,
      by rw [mem_interiorGrid_iff_Icc]; omega, fun D hDR hxD ↦ ?_⟩
    rcases mem_boundaryRepairCards_cases hDR with
        ⟨_, _, rfl⟩ | ⟨b', hb', rfl⟩ | ⟨_, ha', rfl⟩ | ⟨_, ha', rfl⟩ <;>
      · rw [mem_cardAt] at hxD; try rw [mem_parityCoords] at ha'
        first | rw [huniqb b' hb' hxD.2] | omega
  · obtain ⟨_, _, huniqa⟩ := privateCoord_spec ha
    refine ⟨(privateCoord (m - 4) a + 2, 1), mem_cardAt.mpr ⟨by omega, Or.inl rfl⟩,
      by rw [mem_interiorGrid_iff_Icc]; omega, fun D hDR hxD ↦ ?_⟩
    rcases mem_boundaryRepairCards_cases hDR with
        ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨a', ha', rfl⟩ | ⟨_, _, rfl⟩ <;>
      (rw [mem_cardAt] at hxD; first | rw [huniqa a' ha' (by omega)] | omega)
  · obtain ⟨_, _, huniqa⟩ := privateCoord_spec ha
    refine ⟨(privateCoord (m - 4) a + 2, (m : ℤ)), mem_cardAt.mpr ⟨by omega, Or.inr (by omega)⟩,
      by rw [mem_interiorGrid_iff_Icc]; omega, fun D hDR hxD ↦ ?_⟩
    rcases mem_boundaryRepairCards_cases hDR with
        ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨a', ha', rfl⟩ <;>
      (rw [mem_cardAt] at hxD; first | rw [huniqa a' ha' (by omega)] | omega)

/-- For every `m ≥ 6`, `protectedStaircaseCover m` is an irredundant cover of `G_m`. -/
theorem isIrredundantCover_protectedStaircaseCover {m : ℕ} (hm : 6 ≤ m) :
    IsIrredundantCover m (protectedStaircaseCover m) := by
  rw [isIrredundantCover_def, isConfiguration_def]
  refine ⟨⟨fun C hC ↦ ?_, cardAt 1 1, mem_protectedStaircaseCover.mpr (Or.inr
      (mem_boundaryRepairCards.mpr (Or.inl (mem_topRepairCards.mpr
        ⟨1, mem_parityCoords.mpr (by omega), rfl⟩))))⟩, fun x hx ↦ ?_, fun C hCU ↦ ?_⟩
  · rcases mem_protectedStaircaseCover.mp hC with hCP | hCR
    · exact (staircaseCoreCards_props hCP).1
    · rcases mem_boundaryRepairCards_cases hCR with
          ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩ | ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;>
        · first | rw [mem_parityCoords] at hb | rw [mem_parityCoords] at ha
          exact cardAt_mem_allCards.mpr ⟨by omega, by omega⟩
  · by_cases hxQ : x ∈ protectedCore m
    · obtain ⟨C, hC, hxC⟩ := exists_mem_staircaseCoreCards_of_mem_protectedCore hm hxQ
      exact coverMult_pos_iff.mpr ⟨C, mem_protectedStaircaseCover.mpr (Or.inl hC), hxC⟩
    · obtain ⟨C, hC, hxC⟩ := exists_mem_boundaryRepairCards_of_not_mem_protectedCore hm hx hxQ
      exact coverMult_pos_iff.mpr ⟨C, mem_protectedStaircaseCover.mpr (Or.inr hC), hxC⟩
  · rcases mem_protectedStaircaseCover.mp hCU with hCP | hCR
    · obtain ⟨_, _, _, x, hxQ, hxC, huniq⟩ := staircaseCoreCards_props hCP
      refine ⟨x, isPrivateSquare_iff_unique.mpr ⟨hCU, hxC, fun D hDU hxD ↦ ?_⟩⟩
      rcases mem_protectedStaircaseCover.mp hDU with hDP | hDR
      · have hmem : D ∈ {E ∈ infiniteStaircaseCards | x ∈ E} :=
          ⟨(staircaseCoreCards_props hDP).2.1, hxD⟩
        rwa [huniq, Set.mem_singleton_iff] at hmem
      · exact False.elim (not_mem_protectedCore_of_mem_boundaryRepairCards hDR hxD hxQ)
    · obtain ⟨x, hxC, hxni, huniqR⟩ := exists_boundary_private_of_mem_boundaryRepairCards hm hCR
      refine ⟨x, isPrivateSquare_iff_unique.mpr ⟨hCU, hxC, fun D hDU hxD ↦ ?_⟩⟩
      rcases mem_protectedStaircaseCover.mp hDU with hDP | hDR
      · exact False.elim (hxni ((staircaseCoreCards_props hDP).2.2.1 hxD))
      · exact huniqR D hDR hxD

/-! ### Exact counting of core staircase and boundary repair cards -/

private def modFourClass (n t : ℕ) : Finset ℤ :=
  (Finset.Icc (1 : ℤ) (n : ℤ)).filter fun i ↦ i % 4 = (t : ℤ)

private theorem card_modFourClass (n : ℕ) {t : ℕ} (ht : t < 4) :
    (modFourClass n t).card = n / 4 + if t = 0 then 0 else if t ≤ n % 4 then 1 else 0 := by
  induction n with
  | zero =>
    rw [show modFourClass 0 t = ∅ by ext i; simp [modFourClass], card_empty]; split_ifs <;> omega
  | succ n ih =>
    have hins : Finset.Icc (1 : ℤ) ((n + 1 : ℕ) : ℤ) =
        insert ((n : ℤ) + 1) (Finset.Icc (1 : ℤ) (n : ℤ)) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    have hnotmem : ((n : ℤ) + 1) ∉ Finset.Icc (1 : ℤ) (n : ℤ) := by simp only [mem_Icc]; omega
    unfold modFourClass at ih ⊢; rw [hins, filter_insert]
    by_cases hmod : ((n : ℤ) + 1) % 4 = (t : ℤ) <;> simp only [hmod, ↓reduceIte]
    · rw [card_insert_of_notMem (fun h ↦ hnotmem (mem_filter.mp h).1), ih]; split_ifs <;> omega
    · rw [ih]; split_ifs <;> omega

private theorem card_staircase_pairs (n : ℕ) :
    ((Finset.Icc (1 : ℤ) (n : ℤ) ×ˢ Finset.Icc (1 : ℤ) (n : ℤ)).filter
        fun x ↦ (x.2 - x.1) % 4 = 1 ∨ (x.2 - x.1) % 4 = 2).card =
      if n % 4 = 0 then n ^ 2 / 2 else if n % 4 = 2 then n ^ 2 / 2 - 1 else (n ^ 2 - 1) / 2 := by
  have hpart : ((Finset.Icc (1 : ℤ) (n : ℤ) ×ˢ Finset.Icc (1 : ℤ) (n : ℤ)).filter
        fun x ↦ (x.2 - x.1) % 4 = 1 ∨ (x.2 - x.1) % 4 = 2) =
      (Finset.range 4).biUnion fun t : ℕ ↦
        modFourClass n t ×ˢ (modFourClass n ((t + 1) % 4) ∪ modFourClass n ((t + 2) % 4)) := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_product, mem_biUnion, mem_range, mem_union, modFourClass]
    refine ⟨fun ⟨⟨hi, hj⟩, hd⟩ ↦ ⟨(i % 4).toNat, by omega, ⟨hi, by omega⟩, ?_⟩,
      fun ⟨_, _, ⟨hi, _⟩, h⟩ ↦ ?_⟩
    · rcases hd with _ | _ <;> [exact Or.inl ⟨hj, by omega⟩; exact Or.inr ⟨hj, by omega⟩]
    · rcases h with ⟨hj, _⟩ | ⟨hj, _⟩ <;> exact ⟨⟨hi, hj⟩, by omega⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range 4)) (fun t : ℕ ↦
      modFourClass n t ×ˢ (modFourClass n ((t + 1) % 4) ∪ modFourClass n ((t + 2) % 4))) := by
    intro t₁ ht₁ t₂ ht₂ _; rw [Function.onFun, disjoint_left]; intro ⟨_, _⟩ h₁ h₂
    simp only [Finset.mem_coe, mem_range] at ht₁ ht₂
    simp only [mem_product, modFourClass, mem_filter] at h₁ h₂; omega
  have hterm : ∀ t ∈ Finset.range 4,
      (modFourClass n t ×ˢ
          (modFourClass n ((t + 1) % 4) ∪ modFourClass n ((t + 2) % 4))).card =
        (modFourClass n t).card *
          ((modFourClass n ((t + 1) % 4)).card + (modFourClass n ((t + 2) % 4)).card) := by
    intro t _; rw [card_product, card_union_of_disjoint]; rw [disjoint_left]
    intro _ hj1 hj2; simp only [modFourClass, mem_filter] at hj1 hj2; omega
  rw [hpart, card_biUnion hdisj, sum_congr rfl hterm]
  simp only [sum_range_succ, sum_range_zero, zero_add]
  rw [card_modFourClass n (by omega : 0 < 4), card_modFourClass n (by omega : 1 < 4),
    card_modFourClass n (by omega : 2 < 4), card_modFourClass n (by omega : 3 < 4)]
  set q := n / 4; have hqr : n = 4 * q + n % 4 := (Nat.div_add_mod n 4).symm
  rcases (show n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 by omega) with
      hr0 | hr1 | hr2 | hr3
  · simp only [hr0]; norm_num; rw [hr0, add_zero] at hqr
    rw [show n ^ 2 = 2 * (8 * q ^ 2) by rw [hqr]; ring,
      show q * (q + q) + q * (q + q) + q * (q + q) + q * (q + q) = 8 * q ^ 2 by ring]; omega
  · simp only [hr1]; norm_num; rw [hr1] at hqr
    have hsq : n ^ 2 = 2 * (8 * q ^ 2 + 4 * q) + 1 := by rw [hqr]; ring
    rw [show q * (q + 1 + q) + (q + 1) * (q + q) + q * (q + q) + q * (q + (q + 1)) =
      8 * q ^ 2 + 4 * q by ring]; omega
  · simp only [hr2]; norm_num; rw [hr2] at hqr
    rw [show n ^ 2 = 2 * (8 * q ^ 2 + 8 * q + 2) by rw [hqr]; ring,
      show q * (q + 1 + (q + 1)) + (q + 1) * (q + 1 + q) + (q + 1) * (q + q) +
        q * (q + (q + 1)) = 8 * q ^ 2 + 8 * q + 1 by ring]; omega
  · simp only [hr3]; norm_num; rw [hr3] at hqr
    have hsq : n ^ 2 = 2 * (8 * q ^ 2 + 12 * q + 4) + 1 := by rw [hqr]; ring
    rw [show q * (q + 1 + (q + 1)) + (q + 1) * (q + 1 + (q + 1)) +
      (q + 1) * (q + 1 + q) + (q + 1) * (q + (q + 1)) = 8 * q ^ 2 + 12 * q + 4 by ring]; omega

/-- Exact residue-class cardinality of the retained core staircase family `𝒫` in terms of
`n = m - 4` modulo `4`. -/
theorem card_staircaseCoreCards {m : ℕ} (hm : 6 ≤ m) :
    (staircaseCoreCards m).card =
      if (m - 4) % 4 = 0 then (m - 4) ^ 2 / 2
      else if (m - 4) % 4 = 2 then (m - 4) ^ 2 / 2 - 1
      else ((m - 4) ^ 2 - 1) / 2 := by
  rw [staircaseCoreCards, card_union_of_disjoint, card_image_of_injective,
    card_image_of_injective]
  · have hdisj : Disjoint ((protectedCore m).filter fun x ↦ (x.2 - x.1) % 4 = 1)
        ((protectedCore m).filter fun x ↦ (x.2 - x.1) % 4 = 2) := by
      rw [disjoint_left]; intro x hx1 hx2; rw [mem_filter] at hx1 hx2; omega
    rw [← card_union_of_disjoint hdisj, ← filter_or]
    have hshift : ((protectedCore m).filter
          fun x ↦ (x.2 - x.1) % 4 = 1 ∨ (x.2 - x.1) % 4 = 2) =
        (((Finset.Icc (1 : ℤ) ((m - 4 : ℕ) : ℤ) ×ˢ Finset.Icc (1 : ℤ) ((m - 4 : ℕ) : ℤ)).filter
          fun x ↦ (x.2 - x.1) % 4 = 1 ∨ (x.2 - x.1) % 4 = 2).image
          fun x ↦ (x.1 + 2, x.2 + 2)) := by
      ext ⟨i, j⟩
      simp only [mem_filter, mem_protectedCore, mem_image, mem_product, mem_Icc, Prod.exists,
        Prod.mk.injEq]
      exact ⟨fun ⟨⟨_, _⟩, _⟩ ↦ ⟨i - 2, j - 2, ⟨⟨by omega, by omega⟩, by omega⟩,
          by omega, by omega⟩, fun ⟨a, b, ⟨⟨_, _⟩, _⟩, _, _⟩ ↦ ⟨⟨by omega, by omega⟩, by omega⟩⟩
    rw [hshift, card_image_of_injective, card_staircase_pairs]
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; simp only [Prod.mk.injEq] at h; ext <;> omega
  · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; obtain ⟨_, _⟩ := cardAt_injective h; ext <;> omega
  · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h; obtain ⟨_, _⟩ := cardAt_injective h; ext <;> omega
  · rw [disjoint_left]; intro C h₁ h₂; simp only [mem_image, mem_filter, Prod.exists] at h₁ h₂
    rcases h₁ with ⟨i₁, j₁, ⟨_, _⟩, rfl⟩; rcases h₂ with ⟨i₂, j₂, ⟨_, _⟩, heq⟩
    rw [cardAt_eq_cardAt_iff] at heq; omega

/-- Quadratic lower bound `m^2 / 2 - 4 m + 7 ≤ |𝒫|` on the retained core staircase family for
`m ≥ 6`. -/
theorem half_sq_sub_four_mul_add_seven_le_card_staircaseCoreCards {m : ℕ} (hm : 6 ≤ m) :
    (1 / 2 : ℝ) * (m : ℝ) ^ 2 - 4 * (m : ℝ) + 7 ≤ ((staircaseCoreCards m).card : ℝ) := by
  have hcard := card_staircaseCoreCards hm
  set n := m - 4; set k := n / 2
  have hn4 : 4 ≤ n ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ n) 2
  have heven : n % 4 = 2 → n ^ 2 % 2 = 0 := fun _ ↦ by
    have : n ^ 2 = 2 * (2 * k ^ 2) := by rw [show n = 2 * k by omega]; ring
    omega
  have hreal : (n : ℝ) ^ 2 ≤ 2 * ((staircaseCoreCards m).card : ℝ) + 2 := by
    exact_mod_cast (show n ^ 2 ≤ 2 * (staircaseCoreCards m).card + 2 by
      rw [hcard]; split_ifs <;> omega)
  have hnm : (n : ℝ) + 4 = (m : ℝ) := by exact_mod_cast (show n + 4 = m by omega)
  nlinarith

private theorem card_boundaryRepairCards_nat {m : ℕ} (hm : 6 ≤ m) :
    (boundaryRepairCards m).card =
      2 * (parityCoords m).card + 2 * (parityCoords (m - 4)).card := by
  have hd12 : Disjoint (topRepairCards m) (bottomRepairCards m) := by
    simp only [disjoint_left, mem_topRepairCards, mem_bottomRepairCards]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, heq⟩; rw [cardAt_eq_cardAt_iff] at heq; omega
  have hd123 : Disjoint (topRepairCards m ∪ bottomRepairCards m) (leftRepairCards m) := by
    simp only [disjoint_left, mem_union, mem_topRepairCards, mem_bottomRepairCards,
      mem_leftRepairCards, mem_parityCoords]
    rintro _ (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) ⟨_, _, heq⟩ <;> (rw [cardAt_eq_cardAt_iff] at heq; omega)
  have hd1234 : Disjoint (topRepairCards m ∪ bottomRepairCards m ∪ leftRepairCards m)
      (rightRepairCards m) := by
    simp only [disjoint_left, mem_union, mem_topRepairCards, mem_bottomRepairCards,
      mem_leftRepairCards, mem_rightRepairCards, mem_parityCoords]
    rintro _ ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, rfl⟩) ⟨_, _, heq⟩ <;>
      (rw [cardAt_eq_cardAt_iff] at heq; omega)
  rw [boundaryRepairCards_def, card_union_of_disjoint hd1234, card_union_of_disjoint hd123,
    card_union_of_disjoint hd12, topRepairCards_def, bottomRepairCards_def, leftRepairCards_def,
    rightRepairCards_def, card_image_of_injective _ fun _ _ h ↦ (cardAt_injective h).2,
    card_image_of_injective _ fun _ _ h ↦ (cardAt_injective h).2,
    card_image_of_injective _ fun _ _ h ↦ by have := (cardAt_injective h).1; omega,
    card_image_of_injective _ fun _ _ h ↦ by have := (cardAt_injective h).1; omega]
  omega

/-- Exact cardinality `|ℛ| = 2 ⌈m / 2⌉ + 2 ⌈(m - 4) / 2⌉` of the boundary repair family for
`m ≥ 6`. -/
theorem card_boundaryRepairCards_eq {m : ℕ} (hm : 6 ≤ m) :
    ((boundaryRepairCards m).card : ℤ) =
      2 * Int.ceil ((m : ℝ) / 2) + 2 * Int.ceil (((m : ℝ) - 4) / 2) := by
  have hm4 : (m : ℝ) - 4 = ((m - 4 : ℕ) : ℝ) := by
    have : ((m - 4 : ℕ) : ℝ) + 4 = (m : ℝ) := by exact_mod_cast (show (m - 4) + 4 = m by omega)
    linarith
  rw [card_boundaryRepairCards_nat hm, hm4, ← card_parityCoords_eq_ceil (by omega : 2 ≤ m),
    ← card_parityCoords_eq_ceil (by omega : 2 ≤ m - 4)]
  push_cast; ring

/-- Linear lower bound `2 m - 4 ≤ |ℛ|` on the boundary repair family for `m ≥ 6`. -/
theorem card_boundaryRepairCards {m : ℕ} (hm : 6 ≤ m) :
    2 * m - 4 ≤ (boundaryRepairCards m).card := by
  rw [card_boundaryRepairCards_nat hm, card_parityCoords (by omega), card_parityCoords (by omega)]
  omega

/-! ### Protected period-four lower bounds on `F(m)` -/

/-- Protected period-four lower bound: for every `m ≥ 6`, `m^2 / 2 - 2 m + 3 ≤ F(m)`. -/
theorem half_sq_sub_two_mul_add_three_le_maxIrredundantCard {m : ℕ} (hm : 6 ≤ m) :
    (1 / 2 : ℝ) * (m : ℝ) ^ 2 - 2 * (m : ℝ) + 3 ≤ (maxIrredundantCard m : ℝ) := by
  have hmax : ((protectedStaircaseCover m).card : ℝ) ≤ (maxIrredundantCard m : ℝ) := by
    exact_mod_cast card_le_maxIrredundantCard (isIrredundantCover_protectedStaircaseCover hm)
  rw [protectedStaircaseCover_def,
    card_union_of_disjoint (disjoint_staircaseCoreCards_boundaryRepairCards m),
    Nat.cast_add] at hmax
  have hP := half_sq_sub_four_mul_add_seven_le_card_staircaseCoreCards hm
  have hcast : ((2 * m - 4 : ℕ) : ℝ) ≤ ((boundaryRepairCards m).card : ℝ) := by
    exact_mod_cast card_boundaryRepairCards hm
  have hsub : ((2 * m - 4 : ℕ) : ℝ) + 4 = ((2 * m : ℕ) : ℝ) := by
    exact_mod_cast (show (2 * m - 4) + 4 = 2 * m by omega)
  push_cast at hsub; linarith

/-- Uniform quadratic lower bound: for every `m ≥ 2`, `m^2 / 2 - 2 m ≤ F(m)`. -/
theorem half_sq_sub_two_mul_le_maxIrredundantCard {m : ℕ} (hm : 2 ≤ m) :
    (1 / 2 : ℝ) * (m : ℝ) ^ 2 - 2 * (m : ℝ) ≤ (maxIrredundantCard m : ℝ) := by
  by_cases hm6 : 6 ≤ m
  · linarith [half_sq_sub_two_mul_add_three_le_maxIrredundantCard hm6]
  · have hpar : ((((m + 1) / 2) ^ 2 : ℕ) : ℝ) ≤ (maxIrredundantCard m : ℝ) := by
      exact_mod_cast (card_parityCover hm ▸
        card_le_maxIrredundantCard (isIrredundantCover_parityCover hm))
    exact (by interval_cases m <;> norm_num :
      (1 / 2 : ℝ) * (m : ℝ) ^ 2 - 2 * (m : ℝ) ≤ ((((m + 1) / 2) ^ 2 : ℕ) : ℝ)).trans hpar

/-- Asymptotic density lower bound: `1 / 2 ≤ liminf_{m → ∞} F(m) / m^2`. -/
theorem half_le_liminf_maxIrredundantCard_div_sq :
    (1 / 2 : ℝ) ≤
      Filter.liminf (fun m : ℕ ↦ (maxIrredundantCard m : ℝ) / (m : ℝ) ^ 2) Filter.atTop := by
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun m : ℕ ↦ (maxIrredundantCard m : ℝ) / (m : ℝ) ^ 2) := by
    refine Filter.IsCoboundedUnder.of_frequently_le (a := 1)
      ((Filter.Eventually.of_forall fun m : ℕ ↦ ?_).frequently)
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · exact (div_le_one (by positivity : (0 : ℝ) < (m : ℝ) ^ 2)).mpr
        (by exact_mod_cast maxIrredundantCard_le_sq m)
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ Filter.le_liminf_of_le hcobdd ?_
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / (1 / 2 - c))
  refine Filter.eventually_atTop.mpr ⟨max 2 N, fun m hm ↦ ?_⟩
  have hpos : (0 : ℝ) < 1 / 2 - c := sub_pos.mpr hc
  have hm_gt : 2 / (1 / 2 - c) < (m : ℝ) := hN.trans_le (by exact_mod_cast le_of_max_le_right hm)
  have h2m : 2 < (m : ℝ) * (1 / 2 - c) := (div_lt_iff₀ hpos).mp hm_gt
  have hlow := half_sq_sub_two_mul_le_maxIrredundantCard (le_of_max_le_left hm)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by
    have : 2 ≤ m := le_of_max_le_left hm; positivity
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) ^ 2)]
  nlinarith

end Papers.arxiv_2609_10063
