module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhidan Li, Kuan Yang, "Rapid Mixing for
   Sampling Colorings of Random Graphs up to Tree Uniqueness Threshold", arXiv:2610.25391,
   https://arxiv.org/abs/2610.25391v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_25391.ColoringCore
public import Papers.arxiv_2610_25391.CouplingSpectral

import Papers.arxiv_2610_25391.RefinedTreeSSM
import Papers.arxiv_2610_25391.TreeSSMDefs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Wasserstein-1 Coupling Helpers and List-Coloring Conditioning Bridges

Metric properties, gluing triangle inequality, maximal coupling, mixture bounds, isometric
invariance, and conditioning / `FeasibleListInstance.pin` bridges for `wassersteinOne` in
`arXiv:2610.25391v2`.

All declarations reside in `namespace Papers.arxiv_2610_25391`.
-/

public section

namespace Papers.arxiv_2610_25391

open scoped BigOperators
open Finset ProbabilityTheory SimpleGraph

/-! ### Metric and Coupling Helpers for `wassersteinOne` -/

section WassersteinCouplings

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

omit [DecidableEq V] in
lemma hammingDist_self (x : V → Fin q) : hammingDist x x = 0 := by simp [hammingDist_def]

omit [DecidableEq V] in
lemma hammingDist_comm (x y : V → Fin q) : hammingDist x y = hammingDist y x := by
  simp only [hammingDist_def]; congr 1; ext v; simp [ne_comm]

omit [DecidableEq V] in
lemma hammingDist_triangle (x y z : V → Fin q) :
    hammingDist x z ≤ hammingDist x y + hammingDist y z := by
  classical
  simp only [hammingDist_def]
  refine (card_le_card fun v hv ↦ ?_).trans (card_union_le _ _)
  simp only [mem_filter, mem_univ, true_and, mem_union] at hv ⊢
  exact if hxy : x v = y v then Or.inr fun hyz ↦ hv (hxy.trans hyz) else Or.inl hxy

omit [DecidableEq V] in
lemma hammingDist_le_card (x y : V → Fin q) : hammingDist x y ≤ Fintype.card V := by
  rw [hammingDist_def]; exact (card_filter_le _ _).trans_eq card_univ

lemma isCoupling_prod {μ ν : (V → Fin q) → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    IsCoupling μ ν (fun p ↦ μ p.1 * ν p.2) :=
  (isCoupling_def _ _ _).mpr ⟨fun p ↦ mul_nonneg (hμ.nonneg p.1) (hν.nonneg p.2),
    fun x ↦ by dsimp only; rw [← mul_sum, hν.sum_eq_one, mul_one],
    fun y ↦ by dsimp only; rw [← sum_mul, hμ.sum_eq_one, one_mul]⟩

lemma wassersteinOne_bddBelow (μ ν : (V → Fin q) → ℝ) :
    BddBelow {r : ℝ | ∃ γ, IsCoupling μ ν γ ∧
      r = ∑ p : (V → Fin q) × (V → Fin q), γ p * (hammingDist p.1 p.2 : ℝ)} := by
  refine ⟨0, ?_⟩; rintro _ ⟨γ, hγ, rfl⟩; rw [isCoupling_def] at hγ
  exact sum_nonneg fun p _ ↦ mul_nonneg (hγ.1 p) (Nat.cast_nonneg _)

lemma wassersteinOne_le_of_isCoupling {μ ν : (V → Fin q) → ℝ}
    {γ : (V → Fin q) × (V → Fin q) → ℝ} (hγ : IsCoupling μ ν γ) :
    wassersteinOne μ ν ≤ ∑ p : (V → Fin q) × (V → Fin q), γ p * (hammingDist p.1 p.2 : ℝ) := by
  rw [wassersteinOne_def]; exact csInf_le (wassersteinOne_bddBelow μ ν) ⟨γ, hγ, rfl⟩

lemma exists_isCoupling_lt_add {μ ν : (V → Fin q) → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ γ, IsCoupling μ ν γ ∧
      ∑ p : (V → Fin q) × (V → Fin q), γ p * (hammingDist p.1 p.2 : ℝ) <
        wassersteinOne μ ν + ε := by
  have hne : {r : ℝ | ∃ γ, IsCoupling μ ν γ ∧
      r = ∑ p : (V → Fin q) × (V → Fin q), γ p * (hammingDist p.1 p.2 : ℝ)}.Nonempty :=
    ⟨_, _, isCoupling_prod hμ hν, rfl⟩
  rw [wassersteinOne_def]
  obtain ⟨r, ⟨γ, hγ, rfl⟩, hr⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
  exact ⟨γ, hγ, hr⟩

lemma wassersteinOne_nonneg (μ ν : (V → Fin q) → ℝ) : 0 ≤ wassersteinOne μ ν := by
  rw [wassersteinOne_def]; refine Real.sInf_nonneg ?_; rintro _ ⟨γ, hγ, rfl⟩
  rw [isCoupling_def] at hγ; exact sum_nonneg fun p _ ↦ mul_nonneg (hγ.1 p) (Nat.cast_nonneg _)

lemma wassersteinOne_self {μ : (V → Fin q) → ℝ} (hμ : IsProbDist μ) :
    wassersteinOne μ μ = 0 := by
  refine le_antisymm ?_ (wassersteinOne_nonneg μ μ)
  let γ : (V → Fin q) × (V → Fin q) → ℝ := fun p ↦ if p.1 = p.2 then μ p.1 else 0
  have hγ : IsCoupling μ μ γ := (isCoupling_def _ _ _).mpr
    ⟨fun p ↦ by dsimp only [γ]; split_ifs; exacts [hμ.nonneg p.1, le_rfl],
      fun x ↦ by simp [γ],
      fun y ↦ by
        dsimp only [γ]; rw [sum_eq_single y]
        · simp
        · intro b _ hne; simp [hne]
        · intro hy; exact absurd (mem_univ y) hy⟩
  refine (wassersteinOne_le_of_isCoupling hγ).trans_eq (sum_eq_zero fun p _ ↦ ?_)
  dsimp only [γ]; split_ifs with h
  · rw [h, hammingDist_self, Nat.cast_zero, mul_zero]
  · rw [zero_mul]

lemma wassersteinOne_comm (μ ν : (V → Fin q) → ℝ) :
    wassersteinOne μ ν = wassersteinOne ν μ := by
  have hdir : ∀ (a b : (V → Fin q) → ℝ) (r : ℝ),
      (∃ γ, IsCoupling a b γ ∧
        r = ∑ p : (V → Fin q) × (V → Fin q), γ p * (hammingDist p.1 p.2 : ℝ)) →
      (∃ γ, IsCoupling b a γ ∧
        r = ∑ p : (V → Fin q) × (V → Fin q), γ p * (hammingDist p.1 p.2 : ℝ)) := by
    rintro a b r ⟨γ, hγ, rfl⟩; rw [isCoupling_def] at hγ
    refine ⟨fun p ↦ γ (p.2, p.1),
      (isCoupling_def _ _ _).mpr ⟨fun p ↦ hγ.1 (p.2, p.1), hγ.2.2, hγ.2.1⟩, ?_⟩
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, sum_comm]
    exact sum_congr rfl fun y _ ↦ sum_congr rfl fun x _ ↦ by rw [hammingDist_comm]
  rw [wassersteinOne_def, wassersteinOne_def]; congr 1
  exact Set.ext fun r ↦ ⟨hdir μ ν r, hdir ν μ r⟩

lemma wassersteinOne_triangle {μ ν ρ : (V → Fin q) → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) (hρ : IsProbDist ρ) :
    wassersteinOne μ ρ ≤ wassersteinOne μ ν + wassersteinOne ν ρ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨γ₁₂, hγ₁₂, hcost₁₂⟩ := exists_isCoupling_lt_add hμ hν (half_pos hε)
  obtain ⟨γ₂₃, hγ₂₃, hcost₂₃⟩ := exists_isCoupling_lt_add hν hρ (half_pos hε)
  rw [isCoupling_def] at hγ₁₂ hγ₂₃
  let f (x y z : V → Fin q) : ℝ := if ν y = 0 then 0 else γ₁₂ (x, y) * γ₂₃ (y, z) / ν y
  let γ : (V → Fin q) × (V → Fin q) → ℝ := fun p ↦ ∑ y, f p.1 y p.2
  have hz₁₂ : ∀ x y, ν y = 0 → γ₁₂ (x, y) = 0 := fun x y hy ↦
    (sum_eq_zero_iff_of_nonneg fun x' _ ↦ hγ₁₂.1 (x', y)).mp ((hγ₁₂.2.2 y).trans hy) x (mem_univ x)
  have hz₂₃ : ∀ y z, ν y = 0 → γ₂₃ (y, z) = 0 := fun y z hy ↦
    (sum_eq_zero_iff_of_nonneg fun z' _ ↦ hγ₂₃.1 (y, z')).mp ((hγ₂₃.2.1 y).trans hy) z (mem_univ z)
  have hf_nn : ∀ x y z, 0 ≤ f x y z := fun x y z ↦ by
    dsimp only [f]; split_ifs
    exacts [le_rfl, div_nonneg (mul_nonneg (hγ₁₂.1 (x, y)) (hγ₂₃.1 (y, z))) (hν.nonneg y)]
  have hf_z : ∀ x y, ∑ z, f x y z = γ₁₂ (x, y) := fun x y ↦ by
    dsimp only [f]; by_cases hy : ν y = 0
    · simp [hy, hz₁₂ x y hy]
    · simp only [hy, ↓reduceIte, ← sum_div, ← mul_sum, hγ₂₃.2.1 y, mul_div_cancel_right₀ _ hy]
  have hf_x : ∀ y z, ∑ x, f x y z = γ₂₃ (y, z) := fun y z ↦ by
    dsimp only [f]; by_cases hy : ν y = 0
    · simp [hy, hz₂₃ y z hy]
    · simp only [hy, ↓reduceIte, ← sum_div, ← sum_mul, hγ₁₂.2.2 y, mul_comm (ν y),
        mul_div_cancel_right₀ _ hy]
  have hγ : IsCoupling μ ρ γ := (isCoupling_def _ _ _).mpr
    ⟨fun p ↦ sum_nonneg fun y _ ↦ hf_nn p.1 y p.2,
      fun x ↦ by dsimp only [γ]; rw [sum_comm]; simp_rw [hf_z]; exact hγ₁₂.2.1 x,
      fun z ↦ by dsimp only [γ]; rw [sum_comm]; simp_rw [hf_x]; exact hγ₂₃.2.2 z⟩
  have hcost : ∑ p : (V → Fin q) × (V → Fin q), γ p * (hammingDist p.1 p.2 : ℝ) ≤
      (∑ p : (V → Fin q) × (V → Fin q), γ₁₂ p * (hammingDist p.1 p.2 : ℝ)) +
        ∑ p : (V → Fin q) × (V → Fin q), γ₂₃ p * (hammingDist p.1 p.2 : ℝ) := by
    rw [Fintype.sum_prod_type]
    have hpt (x z : V → Fin q) : γ (x, z) * (hammingDist x z : ℝ) ≤
        ∑ y, (f x y z * (hammingDist x y : ℝ) + f x y z * (hammingDist y z : ℝ)) := by
      dsimp only [γ]; rw [sum_mul]; refine sum_le_sum fun y _ ↦ ?_; rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hammingDist_triangle x y z) (hf_nn x y z)
    calc ∑ x, ∑ z, γ (x, z) * (hammingDist x z : ℝ)
        ≤ ∑ x, ∑ z, ∑ y, (f x y z * (hammingDist x y : ℝ) + f x y z * (hammingDist y z : ℝ)) :=
          sum_le_sum fun x _ ↦ sum_le_sum fun z _ ↦ hpt x z
      _ = (∑ x, ∑ y, (∑ z, f x y z) * (hammingDist x y : ℝ)) +
            (∑ z, ∑ y, (∑ x, f x y z) * (hammingDist y z : ℝ)) := by
          simp_rw [sum_add_distrib]; congr 1
          · refine sum_congr rfl fun x _ ↦ ?_; rw [sum_comm]
            exact sum_congr rfl fun y _ ↦ (sum_mul ..).symm
          · rw [sum_comm]; refine sum_congr rfl fun z _ ↦ ?_; rw [sum_comm]
            exact sum_congr rfl fun y _ ↦ (sum_mul ..).symm
      _ = (∑ p : (V → Fin q) × (V → Fin q), γ₁₂ p * (hammingDist p.1 p.2 : ℝ)) +
            ∑ p : (V → Fin q) × (V → Fin q), γ₂₃ p * (hammingDist p.1 p.2 : ℝ) := by
          simp_rw [hf_z, hf_x, Fintype.sum_prod_type]; conv_lhs => rhs; rw [sum_comm]
  exact (wassersteinOne_le_of_isCoupling hγ).trans (hcost.trans (by linarith))

lemma wassersteinOne_le_card_of_agree_outside {μ ν : (V → Fin q) → ℝ}
    (hμ : IsProbDist μ) {γ : (V → Fin q) × (V → Fin q) → ℝ} (hγ : IsCoupling μ ν γ)
    (B : Finset V) (hagree : ∀ x y, 0 < γ (x, y) → ∀ z ∉ B, x z = y z) :
    wassersteinOne μ ν ≤ (B.card : ℝ) := by
  rw [isCoupling_def] at hγ
  have hsum_γ : ∑ p : (V → Fin q) × (V → Fin q), γ p = 1 := by
    rw [Fintype.sum_prod_type]; simp_rw [hγ.2.1]; exact hμ.sum_eq_one
  refine (wassersteinOne_le_of_isCoupling hγ).trans ?_
  calc ∑ p : (V → Fin q) × (V → Fin q), γ p * (hammingDist p.1 p.2 : ℝ)
      ≤ ∑ p : (V → Fin q) × (V → Fin q), γ p * (B.card : ℝ) := sum_le_sum fun p _ ↦ by
        rcases eq_or_lt_of_le (hγ.1 p) with hp0 | hppos
        · simp [← hp0]
        · refine mul_le_mul_of_nonneg_left ?_ hppos.le
          exact_mod_cast card_le_card fun v hv ↦ by_contra fun hvB ↦ by
            simp only [mem_filter, mem_univ, true_and] at hv
            exact hv (hagree p.1 p.2 hppos v hvB)
    _ = (B.card : ℝ) := by rw [← sum_mul, hsum_γ, one_mul]

lemma wassersteinOne_le_card {μ ν : (V → Fin q) → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν) :
    wassersteinOne μ ν ≤ (Fintype.card V : ℝ) :=
  (wassersteinOne_le_card_of_agree_outside hμ (isCoupling_prod hμ hν) univ
    fun _ _ _ _ hz ↦ absurd (mem_univ _) hz).trans_eq (by simp)

lemma wassersteinOne_le_card_of_pinMass_compl_eq {μ ν : (V → Fin q) → ℝ}
    (hμ : IsProbDist μ) (hν : IsProbDist ν) (B : Finset V)
    (hcompl : ∀ z : ↥Bᶜ → Fin q, pinMass μ Bᶜ z = pinMass ν Bᶜ z) :
    wassersteinOne μ ν ≤ (B.card : ℝ) := by
  let proj (x : V → Fin q) : ↥Bᶜ → Fin q := fun w ↦ x w.1
  let γ : (V → Fin q) × (V → Fin q) → ℝ := fun p ↦
    if ∀ w ∉ B, p.1 w = p.2 w then
      if pinMass μ Bᶜ (proj p.1) = 0 then 0 else μ p.1 * ν p.2 / pinMass μ Bᶜ (proj p.1)
    else 0
  have hproj_eq : ∀ x y : V → Fin q, (∀ w ∉ B, x w = y w) → proj x = proj y := fun _ _ h ↦
    funext fun w ↦ h w.1 (mem_compl.mp w.2)
  have hγ : IsCoupling μ ν γ := (isCoupling_def _ _ _).mpr ⟨fun p ↦ by
    dsimp only [γ]; split_ifs
    exacts [le_rfl, div_nonneg (mul_nonneg (hμ.nonneg p.1) (hν.nonneg p.2))
      (pinMass_nonneg hμ.nonneg Bᶜ _), le_rfl],
    fun x ↦ by
      by_cases hx0 : pinMass μ Bᶜ (proj x) = 0
      · rw [eq_zero_of_pinMass_eq_zero hμ.nonneg hx0 fun _ ↦ rfl]
        exact sum_eq_zero fun y _ ↦ by dsimp only [γ]; split_ifs <;> simp
      · have hsum_y : ∑ y, (if ∀ w ∉ B, x w = y w then ν y else 0) = pinMass μ Bᶜ (proj x) := by
          rw [hcompl (proj x), pinMass_def, sum_filter]
          exact sum_congr rfl fun y _ ↦ by simp only [show (∀ w ∉ B, x w = y w) ↔
            ∀ w : ↥Bᶜ, y w.1 = proj x w from ⟨fun h w ↦ (h w.1 (mem_compl.mp w.2)).symm,
              fun h w hw ↦ (h ⟨w, mem_compl.mpr hw⟩).symm⟩]
        calc ∑ y, γ (x, y)
            = (μ x / pinMass μ Bᶜ (proj x)) *
                ∑ y, (if ∀ w ∉ B, x w = y w then ν y else 0) := by
              rw [mul_sum]; refine sum_congr rfl fun y _ ↦ ?_; dsimp only [γ]
              by_cases hxy : ∀ w ∉ B, x w = y w
              · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxy h),
                  ite_eq_left_iff.mpr (fun h ↦ absurd hxy h),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h hx0), div_eq_mul_inv]
                ring
              · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxy),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h hxy), mul_zero]
          _ = μ x := by rw [hsum_y, div_mul_cancel₀ _ hx0],
    fun y ↦ by
      by_cases hy0 : pinMass μ Bᶜ (proj y) = 0
      · rw [eq_zero_of_pinMass_eq_zero hν.nonneg ((hcompl (proj y)).symm.trans hy0) fun _ ↦ rfl]
        exact sum_eq_zero fun x _ ↦ by
          dsimp only [γ]; by_cases hxy : ∀ w ∉ B, x w = y w
          · have hx0 : pinMass μ Bᶜ (proj x) = 0 := (hproj_eq x y hxy) ▸ hy0
            rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxy h),
              ite_eq_left_iff.mpr (fun h ↦ absurd hx0 h)]
          · exact ite_eq_right_iff.mpr fun h ↦ absurd h hxy
      · have hsum_x : ∑ x, (if ∀ w ∉ B, x w = y w then μ x else 0) = pinMass μ Bᶜ (proj y) := by
          rw [pinMass_def, sum_filter]
          exact sum_congr rfl fun x _ ↦ by simp only [show (∀ w ∉ B, x w = y w) ↔
            ∀ w : ↥Bᶜ, x w.1 = proj y w from ⟨fun h w ↦ h w.1 (mem_compl.mp w.2),
              fun h w hw ↦ h ⟨w, mem_compl.mpr hw⟩⟩]
        calc ∑ x, γ (x, y)
            = (ν y / pinMass μ Bᶜ (proj y)) *
                ∑ x, (if ∀ w ∉ B, x w = y w then μ x else 0) := by
              rw [mul_sum]; refine sum_congr rfl fun x _ ↦ ?_; dsimp only [γ]
              by_cases hxy : ∀ w ∉ B, x w = y w
              · have hx0 : pinMass μ Bᶜ (proj x) ≠ 0 := fun h ↦ hy0 ((hproj_eq x y hxy) ▸ h)
                rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxy h),
                  ite_eq_left_iff.mpr (fun h ↦ absurd hxy h),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h hx0),
                  hproj_eq x y hxy, div_eq_mul_inv]
                ring
              · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hxy),
                  ite_eq_right_iff.mpr (fun h ↦ absurd h hxy), mul_zero]
          _ = ν y := by rw [hsum_x, div_mul_cancel₀ _ hy0]⟩
  refine wassersteinOne_le_card_of_agree_outside hμ hγ B fun x y hpos w hw ↦ by_contra fun hne ↦ ?_
  have h0 : γ (x, y) = 0 := by
    dsimp only [γ]; exact ite_eq_right_iff.mpr fun h ↦ absurd (h w hw) hne
  linarith

private lemma sum_max_sub_zero_eq_tvDistVec {α : Type*} [Fintype α] {p₁ p₂ : α → ℝ}
    (hp₁ : ∑ a, p₁ a = 1) (hp₂ : ∑ a, p₂ a = 1) :
    ∑ a, max (p₁ a - p₂ a) 0 = tvDistVec p₁ p₂ := by
  have hpt (a : α) : |p₁ a - p₂ a| = 2 * max (p₁ a - p₂ a) 0 - (p₁ a - p₂ a) := by
    rcases le_total (p₁ a - p₂ a) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h]; ring
    · rw [abs_of_nonneg h, max_eq_left h]; ring
  rw [tvDistVec_apply]
  have hsum : ∑ a : α, |p₁ a - p₂ a| = 2 * ∑ a : α, max (p₁ a - p₂ a) 0 := by
    calc ∑ a : α, |p₁ a - p₂ a|
        = ∑ a : α, (2 * max (p₁ a - p₂ a) 0 - (p₁ a - p₂ a)) := sum_congr rfl fun a _ ↦ hpt a
      _ = 2 * ∑ a : α, max (p₁ a - p₂ a) 0 - (∑ a : α, p₁ a - ∑ a : α, p₂ a) := by
          rw [sum_sub_distrib, ← mul_sum, sum_sub_distrib]
      _ = 2 * ∑ a : α, max (p₁ a - p₂ a) 0 := by rw [hp₁, hp₂]; ring
  linarith

lemma exists_maximal_coupling {α : Type*} [Fintype α] [DecidableEq α] {p₁ p₂ : α → ℝ}
    (hp₁ : IsProbDist p₁) (hp₂ : IsProbDist p₂) :
    ∃ ω : α × α → ℝ, (∀ z, 0 ≤ ω z) ∧ (∀ a, ∑ b, ω (a, b) = p₁ a) ∧
      (∀ b, ∑ a, ω (a, b) = p₂ b) ∧
      (∑ z : α × α, if z.1 ≠ z.2 then ω z else 0) = tvDistVec p₁ p₂ := by
  let m (a : α) : ℝ := min (p₁ a) (p₂ a)
  let r₁ (a : α) : ℝ := p₁ a - m a
  let r₂ (b : α) : ℝ := p₂ b - m b
  let t : ℝ := tvDistVec p₁ p₂
  have hr₁_nn (a : α) : 0 ≤ r₁ a := sub_nonneg.mpr (min_le_left _ _)
  have hr₂_nn (b : α) : 0 ≤ r₂ b := sub_nonneg.mpr (min_le_right _ _)
  have hr₁_eq (a : α) : r₁ a = max (p₁ a - p₂ a) 0 := by
    dsimp only [r₁, m]; rcases le_total (p₁ a) (p₂ a) with h | h
    · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
    · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  have hr₂_eq (b : α) : r₂ b = max (p₂ b - p₁ b) 0 := by
    dsimp only [r₂, m]; rcases le_total (p₂ b) (p₁ b) with h | h
    · rw [min_eq_right h, sub_self, max_eq_right (sub_nonpos.mpr h)]
    · rw [min_eq_left h, max_eq_left (sub_nonneg.mpr h)]
  have hsum_r₁ : ∑ a, r₁ a = t := by
    simp_rw [hr₁_eq]; exact sum_max_sub_zero_eq_tvDistVec hp₁.sum_eq_one hp₂.sum_eq_one
  have hsum_r₂ : ∑ b, r₂ b = t := by
    simp_rw [hr₂_eq]
    exact (sum_max_sub_zero_eq_tvDistVec hp₂.sum_eq_one hp₁.sum_eq_one).trans (tvDistVec_comm p₂ p₁)
  let ω (z : α × α) : ℝ :=
    (if z.1 = z.2 then m z.1 else 0) + if t = 0 then 0 else r₁ z.1 * r₂ z.2 / t
  refine ⟨ω, fun z ↦ add_nonneg (by split_ifs <;> [exact le_min (hp₁.nonneg _) (hp₂.nonneg _);
      exact le_rfl])
    (by split_ifs; exacts [le_rfl,
      div_nonneg (mul_nonneg (hr₁_nn z.1) (hr₂_nn z.2)) (tvDistVec_nonneg p₁ p₂)]),
    fun a ↦ ?_, fun b ↦ ?_, ?_⟩
  · dsimp only [ω]; rw [sum_add_distrib, sum_ite_eq]; simp only [mem_univ, ↓reduceIte]
    by_cases ht : t = 0
    · have hr₁_0 := (sum_eq_zero_iff_of_nonneg fun x _ ↦ hr₁_nn x).mp (hsum_r₁.trans ht) a
        (mem_univ a)
      simp [ht]; linarith [show p₁ a - m a = 0 from hr₁_0]
    · simp only [ht, ↓reduceIte, ← sum_div, ← mul_sum, hsum_r₂, mul_div_cancel_right₀ _ ht]
      dsimp only [r₁]; ring
  · dsimp only [ω]; rw [sum_add_distrib, sum_ite_eq']; simp only [mem_univ, ↓reduceIte]
    by_cases ht : t = 0
    · have hr₂_0 := (sum_eq_zero_iff_of_nonneg fun x _ ↦ hr₂_nn x).mp (hsum_r₂.trans ht) b
        (mem_univ b)
      simp [ht]; linarith [show p₂ b - m b = 0 from hr₂_0]
    · simp only [ht, ↓reduceIte, ← sum_div, ← sum_mul, hsum_r₁, mul_comm t,
        mul_div_cancel_right₀ _ ht]
      dsimp only [r₂]; ring
  · have hpt (z : α × α) :
        (if z.1 ≠ z.2 then ω z else 0) = if t = 0 then 0 else r₁ z.1 * r₂ z.2 / t := by
      dsimp only [ω]; by_cases hne : z.1 = z.2
      · have hdiag : r₁ z.2 * r₂ z.2 = 0 := by
          dsimp only [r₁, r₂, m]; rcases le_total (p₁ z.2) (p₂ z.2) with h | h
          · simp [min_eq_left h]
          · simp [min_eq_right h]
        simp [hne, hdiag]
      · simp [hne]
    simp_rw [hpt]
    by_cases ht : t = 0
    · simp [ht, t]
    · rw [Fintype.sum_prod_type]
      calc ∑ a, ∑ b, (if t = 0 then 0 else r₁ a * r₂ b / t)
          = (∑ a, r₁ a * (∑ b, r₂ b)) / t := by simp only [ht, ↓reduceIte, ← sum_div, ← mul_sum]
        _ = (∑ a, r₁ a) * t / t := by rw [hsum_r₂, ← sum_mul]
        _ = t := by rw [hsum_r₁, mul_div_cancel_right₀ _ ht]

lemma wassersteinOne_mixture_le {α : Type*} [Fintype α] {p₁ p₂ : α → ℝ} {ω : α × α → ℝ}
    (hω_nn : ∀ z, 0 ≤ ω z) (hω_l : ∀ a, ∑ b, ω (a, b) = p₁ a)
    (hω_r : ∀ b, ∑ a, ω (a, b) = p₂ b)
    {μ_f ν_f : α → (V → Fin q) → ℝ}
    (hμ_f : ∀ a, 0 < p₁ a → IsProbDist (μ_f a)) (hν_f : ∀ b, 0 < p₂ b → IsProbDist (ν_f b))
    {μ ν : (V → Fin q) → ℝ}
    (hμ_eq : ∀ x, μ x = ∑ a, p₁ a * μ_f a x) (hν_eq : ∀ y, ν y = ∑ b, p₂ b * ν_f b y)
    {M : α × α → ℝ} (hM : ∀ a b, 0 < ω (a, b) → wassersteinOne (μ_f a) (ν_f b) ≤ M (a, b)) :
    wassersteinOne μ ν ≤ ∑ z : α × α, ω z * M z := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let W_tot : ℝ := ∑ z : α × α, ω z
  have hW_nn : 0 ≤ W_tot := sum_nonneg fun z _ ↦ hω_nn z
  let ε' : ℝ := ε / (W_tot + 1)
  have hε' : 0 < ε' := div_pos hε (by linarith)
  have hex : ∀ z : α × α, ∃ γ_z : (V → Fin q) × (V → Fin q) → ℝ,
      0 < ω z → IsCoupling (μ_f z.1) (ν_f z.2) γ_z ∧
        ∑ p : (V → Fin q) × (V → Fin q), γ_z p * (hammingDist p.1 p.2 : ℝ) ≤ M z + ε' := fun z ↦ by
    by_cases hz : 0 < ω z
    · have hp₁ := lt_of_lt_of_le hz
        ((single_le_sum (fun b _ ↦ hω_nn (z.1, b)) (mem_univ z.2)).trans_eq (hω_l z.1))
      have hp₂ := lt_of_lt_of_le hz
        ((single_le_sum (fun a _ ↦ hω_nn (a, z.2)) (mem_univ z.1)).trans_eq (hω_r z.2))
      obtain ⟨γ_z, hγ_z, hcost⟩ := exists_isCoupling_lt_add (hμ_f z.1 hp₁) (hν_f z.2 hp₂) hε'
      exact ⟨γ_z, fun _ ↦ ⟨hγ_z, by linarith [hM z.1 z.2 hz]⟩⟩
    · exact ⟨0, fun h ↦ absurd h hz⟩
  choose γ_z hγ_z using hex
  let γ (p : (V → Fin q) × (V → Fin q)) : ℝ := ∑ z : α × α, ω z * γ_z z p
  have hγ : IsCoupling μ ν γ := (isCoupling_def _ _ _).mpr ⟨fun p ↦ sum_nonneg fun z _ ↦ by
      rcases eq_or_lt_of_le (hω_nn z) with hz0 | hzpos
      · simp [← hz0]
      · exact mul_nonneg hzpos.le (((isCoupling_def _ _ _).mp (hγ_z z hzpos).1).1 p),
    fun x ↦ by
      dsimp only [γ]; rw [sum_comm, Fintype.sum_prod_type]
      calc ∑ a, ∑ b, ∑ y, ω (a, b) * γ_z (a, b) (x, y)
          = ∑ a, ∑ b, ω (a, b) * μ_f a x := sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by
              rw [← mul_sum]; rcases eq_or_lt_of_le (hω_nn (a, b)) with hz0 | hzpos
              · simp [← hz0]
              · rw [((isCoupling_def _ _ _).mp (hγ_z (a, b) hzpos).1).2.1 x]
        _ = μ x := by simp_rw [← sum_mul, hω_l, ← hμ_eq],
    fun y ↦ by
      dsimp only [γ]; rw [sum_comm, Fintype.sum_prod_type, sum_comm]
      calc ∑ b, ∑ a, ∑ x, ω (a, b) * γ_z (a, b) (x, y)
          = ∑ b, ∑ a, ω (a, b) * ν_f b y := sum_congr rfl fun b _ ↦ sum_congr rfl fun a _ ↦ by
              rw [← mul_sum]; rcases eq_or_lt_of_le (hω_nn (a, b)) with hz0 | hzpos
              · simp [← hz0]
              · rw [((isCoupling_def _ _ _).mp (hγ_z (a, b) hzpos).1).2.2 y]
        _ = ν y := by simp_rw [← sum_mul, hω_r, ← hν_eq]⟩
  refine (wassersteinOne_le_of_isCoupling hγ).trans ?_
  calc ∑ p : (V → Fin q) × (V → Fin q), γ p * (hammingDist p.1 p.2 : ℝ)
      = ∑ z : α × α, ω z *
          ∑ p : (V → Fin q) × (V → Fin q), γ_z z p * (hammingDist p.1 p.2 : ℝ) := by
        dsimp only [γ]; simp_rw [sum_mul]; rw [sum_comm]
        exact sum_congr rfl fun z _ ↦ by rw [mul_sum]; exact sum_congr rfl fun p _ ↦ by ring
    _ ≤ ∑ z : α × α, ω z * (M z + ε') := sum_le_sum fun z _ ↦ by
        rcases eq_or_lt_of_le (hω_nn z) with hz0 | hzpos
        · simp [← hz0]
        · exact mul_le_mul_of_nonneg_left (hγ_z z hzpos).2 hzpos.le
    _ = (∑ z : α × α, ω z * M z) + W_tot * ε' := by
        simp_rw [mul_add, sum_add_distrib, ← sum_mul]; rfl
    _ ≤ (∑ z : α × α, ω z * M z) + ε := by
        gcongr; rw [show W_tot * ε' = (W_tot / (W_tot + 1)) * ε by dsimp only [ε']; ring]
        exact mul_le_of_le_one_left hε.le ((div_le_one (by linarith)).mpr (by linarith))

private lemma sum_embed_eq_sum {α β : Type*} [Fintype α] [Fintype β]
    (ι : α → β) (hι : Function.Injective ι) {f : β → ℝ} (hf : ∀ y ∉ Set.range ι, f y = 0) :
    ∑ y : β, f y = ∑ x : α, f (ι x) := by
  classical
  rw [← sum_subset (subset_univ (univ.image ι)) fun y _ hy ↦
      hf y fun ⟨x, hx⟩ ↦ hy (mem_image.mpr ⟨x, mem_univ x, hx⟩),
    sum_image fun _ _ _ _ h ↦ hι h]

private lemma isProbDist_of_embed {α β : Type*} [Fintype α] [Fintype β]
    (ι : α → β) (hι : Function.Injective ι) {μ' : α → ℝ} (hμ' : IsProbDist μ') {μ : β → ℝ}
    (hμ_eq : ∀ x', μ (ι x') = μ' x') (hμ_zero : ∀ y ∉ Set.range ι, μ y = 0) :
    IsProbDist μ := by
  refine ⟨fun y ↦ ?_, (sum_embed_eq_sum ι hι hμ_zero).trans ?_⟩
  · by_cases hy : y ∈ Set.range ι
    · obtain ⟨x', rfl⟩ := hy; exact hμ_eq x' ▸ hμ'.nonneg x'
    · rw [hμ_zero y hy]
  · exact (sum_congr rfl fun x' _ ↦ hμ_eq x').trans hμ'.sum_eq_one

private lemma embed_coupling_cost_eq {W' W : Type*} [Fintype W'] [Fintype W] [DecidableEq W']
    [DecidableEq W] {q : ℕ} (ι : (W' → Fin q) → (W → Fin q)) (hι_inj : Function.Injective ι)
    (hι_dist : ∀ x y : W' → Fin q, hammingDist (ι x) (ι y) = hammingDist x y)
    {γ : (W → Fin q) × (W → Fin q) → ℝ}
    (hz₁ : ∀ y₁ y₂, y₁ ∉ Set.range ι → γ (y₁, y₂) = 0)
    (hz₂ : ∀ y₁ y₂, y₂ ∉ Set.range ι → γ (y₁, y₂) = 0) :
    ∑ p : (W → Fin q) × (W → Fin q), γ p * (hammingDist p.1 p.2 : ℝ) =
      ∑ p : (W' → Fin q) × (W' → Fin q), γ (ι p.1, ι p.2) * (hammingDist p.1 p.2 : ℝ) := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type,
    sum_embed_eq_sum ι hι_inj fun y₁ hy₁ ↦ sum_eq_zero fun y₂ _ ↦ by rw [hz₁ y₁ y₂ hy₁, zero_mul]]
  refine sum_congr rfl fun x₁ _ ↦ ?_
  rw [sum_embed_eq_sum ι hι_inj fun y₂ hy₂ ↦ by rw [hz₂ (ι x₁) y₂ hy₂, zero_mul]]
  exact sum_congr rfl fun x₂ _ ↦ by rw [hι_dist]

lemma wassersteinOne_eq_of_isometric_embed {W' W : Type*} [Fintype W'] [Fintype W]
    [DecidableEq W'] [DecidableEq W] {q : ℕ}
    (ι : (W' → Fin q) → (W → Fin q)) (hι_inj : Function.Injective ι)
    (hι_dist : ∀ x y : W' → Fin q, hammingDist (ι x) (ι y) = hammingDist x y)
    {μ' ν' : (W' → Fin q) → ℝ} (hμ' : IsProbDist μ') (hν' : IsProbDist ν')
    {μ ν : (W → Fin q) → ℝ}
    (hμ_eq : ∀ x', μ (ι x') = μ' x') (hμ_zero : ∀ y, y ∉ Set.range ι → μ y = 0)
    (hν_eq : ∀ x', ν (ι x') = ν' x') (hν_zero : ∀ y, y ∉ Set.range ι → ν y = 0) :
    wassersteinOne μ ν = wassersteinOne μ' ν' := by
  classical
  have hμ := isProbDist_of_embed ι hι_inj hμ' hμ_eq hμ_zero
  have hν := isProbDist_of_embed ι hι_inj hν' hν_eq hν_zero
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  · obtain ⟨γ', hγ', hcost'⟩ := exists_isCoupling_lt_add hμ' hν' hε
    rw [isCoupling_def] at hγ'
    let γ : (W → Fin q) × (W → Fin q) → ℝ := fun p ↦
      if h₁ : ∃ x₁, ι x₁ = p.1 then
        if h₂ : ∃ x₂, ι x₂ = p.2 then γ' (h₁.choose, h₂.choose) else 0
      else 0
    have hγ_apply (x₁ x₂ : W' → Fin q) : γ (ι x₁, ι x₂) = γ' (x₁, x₂) := by
      have h₁ : ∃ x, ι x = ι x₁ := ⟨x₁, rfl⟩
      have h₂ : ∃ x, ι x = ι x₂ := ⟨x₂, rfl⟩
      dsimp only [γ]; simp only [h₁, h₂, ↓reduceDIte, hι_inj h₁.choose_spec, hι_inj h₂.choose_spec]
    have hz₁ : ∀ y₁ y₂, y₁ ∉ Set.range ι → γ (y₁, y₂) = 0 := fun y₁ _ hy₁ ↦ by
      dsimp only [γ]; simp [show ¬∃ x, ι x = y₁ from fun h ↦ hy₁ h]
    have hz₂ : ∀ y₁ y₂, y₂ ∉ Set.range ι → γ (y₁, y₂) = 0 := fun _ y₂ hy₂ ↦ by
      dsimp only [γ]; split_ifs with h₁ h₂
      exacts [absurd h₂ hy₂, rfl, rfl]
    have hγ : IsCoupling μ ν γ := (isCoupling_def _ _ _).mpr ⟨fun p ↦ by
        dsimp only [γ]; split_ifs; exacts [hγ'.1 _, le_rfl, le_rfl],
      fun y₁ ↦ by
        by_cases hy₁ : y₁ ∈ Set.range ι
        · obtain ⟨x₁, rfl⟩ := hy₁
          rw [sum_embed_eq_sum ι hι_inj fun y₂ hy₂ ↦ hz₂ (ι x₁) y₂ hy₂]
          simp_rw [hγ_apply]; rw [hγ'.2.1 x₁, hμ_eq x₁]
        · rw [hμ_zero y₁ hy₁]; exact sum_eq_zero fun y₂ _ ↦ hz₁ y₁ y₂ hy₁,
      fun y₂ ↦ by
        by_cases hy₂ : y₂ ∈ Set.range ι
        · obtain ⟨x₂, rfl⟩ := hy₂
          rw [sum_embed_eq_sum ι hι_inj fun y₁ hy₁ ↦ hz₁ y₁ (ι x₂) hy₁]
          simp_rw [hγ_apply]; rw [hγ'.2.2 x₂, hν_eq x₂]
        · rw [hν_zero y₂ hy₂]; exact sum_eq_zero fun y₁ _ ↦ hz₂ y₁ y₂ hy₂⟩
    have hcost_eq := (embed_coupling_cost_eq ι hι_inj hι_dist hz₁ hz₂).trans
      (sum_congr rfl fun p _ ↦ by rw [hγ_apply])
    exact (wassersteinOne_le_of_isCoupling hγ).trans (hcost_eq ▸ hcost'.le)
  · obtain ⟨γ, hγ, hcost⟩ := exists_isCoupling_lt_add hμ hν hε
    rw [isCoupling_def] at hγ
    have hz₁ : ∀ y₁ y₂, y₁ ∉ Set.range ι → γ (y₁, y₂) = 0 := fun y₁ y₂ hy₁ ↦
      (sum_eq_zero_iff_of_nonneg fun z _ ↦ hγ.1 (y₁, z)).mp
        ((hγ.2.1 y₁).trans (hμ_zero y₁ hy₁)) y₂ (mem_univ y₂)
    have hz₂ : ∀ y₁ y₂, y₂ ∉ Set.range ι → γ (y₁, y₂) = 0 := fun y₁ y₂ hy₂ ↦
      (sum_eq_zero_iff_of_nonneg fun z _ ↦ hγ.1 (z, y₂)).mp
        ((hγ.2.2 y₂).trans (hν_zero y₂ hy₂)) y₁ (mem_univ y₁)
    let γ' : (W' → Fin q) × (W' → Fin q) → ℝ := fun p ↦ γ (ι p.1, ι p.2)
    have hγ' : IsCoupling μ' ν' γ' := (isCoupling_def _ _ _).mpr
      ⟨fun p ↦ hγ.1 (ι p.1, ι p.2),
        fun x₁ ↦ by
          dsimp only [γ']
          rw [← sum_embed_eq_sum ι hι_inj fun y₂ hy₂ ↦ hz₂ (ι x₁) y₂ hy₂, hγ.2.1 (ι x₁), hμ_eq x₁],
        fun x₂ ↦ by
          dsimp only [γ']
          rw [← sum_embed_eq_sum ι hι_inj fun y₁ hy₁ ↦ hz₁ y₁ (ι x₂) hy₁, hγ.2.2 (ι x₂), hν_eq x₂]⟩
    have hcost_eq := (embed_coupling_cost_eq ι hι_inj hι_dist hz₁ hz₂).symm
    exact (wassersteinOne_le_of_isCoupling hγ').trans (hcost_eq ▸ hcost.le)

end WassersteinCouplings

/-! ### Conditional Spin Distributions and `FeasibleListInstance` Conditioning Bridges -/

section ConditioningBridges

variable {W : Type*} [Fintype W] [DecidableEq W] {q : ℕ}

lemma isProbDist_uniformListColoringDist (H : SimpleGraph W) [DecidableRel H.Adj]
    (L : W → Finset (Fin q)) (hne : (properListColorings H L).Nonempty) :
    IsProbDist (uniformListColoringDist H L) :=
  ⟨uniformListColoringDist_nonneg H L, sum_uniformListColoringDist hne⟩

lemma pinMass_uniformListColoringDist_eq (H : SimpleGraph W) [DecidableRel H.Adj]
    (L : W → Finset (Fin q)) (Λ : Finset W) (π : Λ → Fin q) :
    pinMass (uniformListColoringDist H L) Λ π =
      ((pinExtensions H L Λ π).card : ℝ) / ((properListColorings H L).card : ℝ) := by
  rw [pinMass_def, pinExtensions_eq_filter, sum_filter]
  have hterm (x : W → Fin q) :
      (if ∀ v : Λ, x v.1 = π v then uniformListColoringDist H L x else 0) =
        if x ∈ (properListColorings H L).filter (fun f ↦ ∀ v : Λ, f v.1 = π v) then
          ((properListColorings H L).card : ℝ)⁻¹ else 0 := by
    by_cases hp : x ∈ properListColorings H L <;> by_cases hπ : ∀ v : Λ, x v.1 = π v
    · have hm : x ∈ (properListColorings H L).filter (fun f ↦ ∀ v : Λ, f v.1 = π v) :=
        mem_filter.mpr ⟨hp, hπ⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hπ h), ite_eq_left_iff.mpr (fun h ↦ absurd hm h),
        uniformListColoringDist_of_mem hp]
    · have hm : x ∉ (properListColorings H L).filter (fun f ↦ ∀ v : Λ, f v.1 = π v) :=
        fun h ↦ hπ (mem_filter.mp h).2
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hπ), ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    · have hm : x ∉ (properListColorings H L).filter (fun f ↦ ∀ v : Λ, f v.1 = π v) :=
        fun h ↦ hp (mem_filter.mp h).1
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hπ h), ite_eq_right_iff.mpr (fun h ↦ absurd h hm),
        uniformListColoringDist_of_notMem hp]
    · have hm : x ∉ (properListColorings H L).filter (fun f ↦ ∀ v : Λ, f v.1 = π v) :=
        fun h ↦ hp (mem_filter.mp h).1
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hπ), ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
  simp_rw [hterm, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, div_eq_mul_inv]

lemma pinMass_uniformListColoringDist_pos_iff (H : SimpleGraph W) [DecidableRel H.Adj]
    (L : W → Finset (Fin q)) (hne : (properListColorings H L).Nonempty)
    (Λ : Finset W) (π : Λ → Fin q) :
    0 < pinMass (uniformListColoringDist H L) Λ π ↔ IsFeasiblePinning H L Λ π := by
  rw [pinMass_uniformListColoringDist_eq H L, isFeasiblePinning_iff_nonempty_pinExtensions]
  have hden : (0 : ℝ) < ((properListColorings H L).card : ℝ) :=
    Nat.cast_pos.mpr (card_pos.mpr hne)
  rw [div_pos_iff_of_pos_right hden, Nat.cast_pos, card_pos]

lemma condSpinDist_uniformListColoringDist_eq (H : SimpleGraph W) [DecidableRel H.Adj]
    (L : W → Finset (Fin q)) (hne : (properListColorings H L).Nonempty)
    {Λ : Finset W} {π : Λ → Fin q} (_hπ : IsFeasiblePinning H L Λ π) (x : W → Fin q) :
    condSpinDist (uniformListColoringDist H L) Λ π x =
      if x ∈ pinExtensions H L Λ π then ((pinExtensions H L Λ π).card : ℝ)⁻¹ else 0 := by
  rw [condSpinDist_def, pinMass_uniformListColoringDist_eq H L]; dsimp only
  have hden_pos : ((properListColorings H L).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr (card_pos.mpr hne)).ne'
  by_cases hx : x ∈ pinExtensions H L Λ π
  · have hx' := (mem_filter.mp (pinExtensions_eq_filter H L Λ π ▸ hx))
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx'.2 h), ite_eq_left_iff.mpr (fun h ↦ absurd hx h),
      uniformListColoringDist_of_mem hx'.1, div_div_eq_mul_div, inv_mul_cancel₀ hden_pos, one_div]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
    by_cases hπx : ∀ v : Λ, x v.1 = π v
    · have hnp : x ∉ properListColorings H L := fun h ↦
        hx (pinExtensions_eq_filter H L Λ π ▸ mem_filter.mpr ⟨h, hπx⟩)
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hπx h),
        uniformListColoringDist_of_notMem hnp, zero_div]
    · exact ite_eq_right_iff.mpr fun h ↦ absurd h hπx

lemma isProbDist_condSpinDist_uniformListColoringDist (H : SimpleGraph W) [DecidableRel H.Adj]
    (L : W → Finset (Fin q)) (hne : (properListColorings H L).Nonempty)
    {Λ : Finset W} {π : Λ → Fin q} (hπ : IsFeasiblePinning H L Λ π) :
    IsProbDist (condSpinDist (uniformListColoringDist H L) Λ π) :=
  isProbDist_condSpinDist (isProbDist_uniformListColoringDist H L hne)
    ((pinMass_uniformListColoringDist_pos_iff H L hne Λ π).mpr hπ)

lemma singleSiteMarginal_condSpinDist_uniformListColoringDist (H : SimpleGraph W)
    [DecidableRel H.Adj] (L : W → Finset (Fin q)) (hne : (properListColorings H L).Nonempty)
    {Λ : Finset W} {π : Λ → Fin q} (hπ : IsFeasiblePinning H L Λ π) (u : W) (c : Fin q) :
    singleSiteMarginal (condSpinDist (uniformListColoringDist H L) Λ π) u c =
      listColoringMarginal H L Λ π u c := by
  rw [singleSiteMarginal_def, listColoringMarginal_eq_div, sum_filter]
  have hterm (x : W → Fin q) :
      (if x u = c then condSpinDist (uniformListColoringDist H L) Λ π x else 0) =
        if x ∈ (pinExtensions H L Λ π).filter (fun f ↦ f u = c) then
          ((pinExtensions H L Λ π).card : ℝ)⁻¹ else 0 := by
    rw [condSpinDist_uniformListColoringDist_eq H L hne hπ]
    by_cases h1 : x ∈ pinExtensions H L Λ π <;> by_cases h2 : x u = c <;> simp [h1, h2]
  simp_rw [hterm, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, div_eq_mul_inv]

lemma singleSiteMarginal_uniformListColoringDist_pos_iff (H : SimpleGraph W)
    [DecidableRel H.Adj] (L : W → Finset (Fin q)) (hne : (properListColorings H L).Nonempty)
    (v : W) (c : Fin q) :
    0 < singleSiteMarginal (uniformListColoringDist H L) v c ↔
      ∃ f ∈ properListColorings H L, f v = c := by
  rw [← pinMass_singleton, pinMass_uniformListColoringDist_pos_iff H L hne]
  exact ⟨fun ⟨f, hf, hfv⟩ ↦ ⟨f, mem_properListColorings.mpr hf, hfv ⟨v, mem_singleton_self v⟩⟩,
    fun ⟨f, hf, hfv⟩ ↦
      ⟨f, mem_properListColorings.mp hf, fun u ↦ by rw [mem_singleton.mp u.2, hfv]⟩⟩

lemma pinMass_congr (μ : (W → Fin q) → ℝ) {Λ₁ Λ₂ : Finset W} (π₁ : Λ₁ → Fin q) (π₂ : Λ₂ → Fin q)
    (h12 : ∀ z : Λ₁, ∃ hz : z.1 ∈ Λ₂, π₁ z = π₂ ⟨z.1, hz⟩)
    (h21 : ∀ z : Λ₂, ∃ hz : z.1 ∈ Λ₁, π₂ z = π₁ ⟨z.1, hz⟩) :
    pinMass μ Λ₁ π₁ = pinMass μ Λ₂ π₂ := by
  rw [pinMass_def, pinMass_def]; refine sum_congr ?_ fun _ _ ↦ rfl
  ext x; simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h z ↦ let ⟨hz, heq⟩ := h21 z; (h ⟨z.1, hz⟩).trans heq.symm,
    fun h z ↦ let ⟨hz, heq⟩ := h12 z; (h ⟨z.1, hz⟩).trans heq.symm⟩

lemma condSpinDist_congr (μ : (W → Fin q) → ℝ) {Λ₁ Λ₂ : Finset W} (π₁ : Λ₁ → Fin q)
    (π₂ : Λ₂ → Fin q)
    (h12 : ∀ z : Λ₁, ∃ hz : z.1 ∈ Λ₂, π₁ z = π₂ ⟨z.1, hz⟩)
    (h21 : ∀ z : Λ₂, ∃ hz : z.1 ∈ Λ₁, π₂ z = π₁ ⟨z.1, hz⟩) :
    condSpinDist μ Λ₁ π₁ = condSpinDist μ Λ₂ π₂ := by
  ext x; rw [condSpinDist_def, condSpinDist_def, pinMass_congr μ π₁ π₂ h12 h21]
  have hiff : (∀ z : Λ₁, x z.1 = π₁ z) ↔ (∀ z : Λ₂, x z.1 = π₂ z) :=
    ⟨fun h z ↦ let ⟨hz, heq⟩ := h21 z; (h ⟨z.1, hz⟩).trans heq.symm,
      fun h z ↦ let ⟨hz, heq⟩ := h12 z; (h ⟨z.1, hz⟩).trans heq.symm⟩
  simp only [hiff]

omit [Fintype W] in
private lemma forall_insertPin_iff
    {Λ : Finset W} {τ : Λ → Fin q} {u : W} (hu : u ∉ Λ) (c : Fin q) (x : W → Fin q) :
    (∀ w : ↥(insert u Λ), x w.1 = insertPin Λ τ u c w) ↔
      (∀ w : Λ, x w.1 = τ w) ∧ x u = c := by
  refine ⟨fun h ↦ ⟨fun w ↦ ?_, by simpa using h ⟨u, mem_insert_self u Λ⟩⟩, fun ⟨hΛ, hxu⟩ w ↦ ?_⟩
  · have hne : w.1 ≠ u := fun heq ↦ hu (heq ▸ w.2)
    simpa [insertPin_apply_ne _ _ _ _ (mem_insert_of_mem w.2) hne] using
      h ⟨w.1, mem_insert_of_mem w.2⟩
  · by_cases hw : w.1 = u
    · have hsub : w = ⟨u, mem_insert_self u Λ⟩ := Subtype.ext hw
      rw [hsub]; simp [insertPin_apply_self, hxu]
    · rw [insertPin_apply_ne _ _ _ _ w.2 hw]
      exact hΛ ⟨w.1, (mem_insert.mp w.2).resolve_left hw⟩

lemma pinMass_insertPin_eq {μ : (W → Fin q) → ℝ} (hμ : ∀ x, 0 ≤ μ x) {Λ : Finset W}
    {τ : Λ → Fin q} {u : W} (hu : u ∉ Λ) (c : Fin q) :
    pinMass μ (insert u Λ) (insertPin Λ τ u c) =
      pinMass μ Λ τ * singleSiteMarginal (condSpinDist μ Λ τ) u c := by
  by_cases hτ0 : pinMass μ Λ τ = 0
  · have h0 : pinMass μ (insert u Λ) (insertPin Λ τ u c) = 0 := by
      rw [pinMass_def, sum_filter]
      exact sum_eq_zero fun x _ ↦ by
        split_ifs with h
        exacts [eq_zero_of_pinMass_eq_zero hμ hτ0 ((forall_insertPin_iff hu c x).mp h).1, rfl]
    rw [h0, hτ0, zero_mul]
  · rw [pinMass_def, singleSiteMarginal_def, mul_sum, sum_filter, sum_filter]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [condSpinDist_def]; simp only [forall_insertPin_iff hu c x]
    by_cases h1 : ∀ w : Λ, x w.1 = τ w <;> by_cases h2 : x u = c
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h1, h2⟩ h),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), ite_eq_left_iff.mpr (fun h ↦ absurd h1 h)]
      exact (mul_div_cancel₀ _ hτ0).symm
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 h2),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 h1),
        ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h1)]
      exact (mul_zero _).symm
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 h1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h h2)]

lemma condSpinDist_condSpinDist_singleton_eq_insertPin {μ : (W → Fin q) → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) {Λ : Finset W} {τ : Λ → Fin q} (hτ : 0 < pinMass μ Λ τ)
    {u : W} (hu : u ∉ Λ) (c : Fin q)
    (hc : 0 < singleSiteMarginal (condSpinDist μ Λ τ) u c) :
    0 < pinMass μ (insert u Λ) (insertPin Λ τ u c) ∧
      condSpinDist (condSpinDist μ Λ τ) {u} (fun _ ↦ c) =
        condSpinDist μ (insert u Λ) (insertPin Λ τ u c) := by
  have hmass := pinMass_insertPin_eq (τ := τ) hμ hu c
  refine ⟨hmass ▸ mul_pos hτ hc, funext fun x ↦ ?_⟩
  have hsingle : (∀ w : ({u} : Finset W), x w.1 = c) ↔ x u = c :=
    ⟨fun h ↦ h ⟨u, mem_singleton_self u⟩, fun h w ↦ by rw [mem_singleton.mp w.2, h]⟩
  rw [condSpinDist_def (condSpinDist μ Λ τ), pinMass_singleton, condSpinDist_def μ (insert u Λ)]
  dsimp only
  rw [show (if ∀ w : ({u} : Finset W), x w.1 = c then _ else 0) =
      if x u = c then condSpinDist μ Λ τ x / singleSiteMarginal (condSpinDist μ Λ τ) u c else 0
    from by simp only [hsingle]]
  rw [show (if ∀ w : ↥(insert u Λ), x w.1 = insertPin Λ τ u c w then _ else 0) =
      if (∀ w : Λ, x w.1 = τ w) ∧ x u = c then μ x / pinMass μ (insert u Λ) (insertPin Λ τ u c)
      else 0
    from by simp only [forall_insertPin_iff hu c x]]
  conv_lhs => arg 2; arg 1; rw [condSpinDist_def]
  dsimp only
  by_cases h1 : ∀ w : Λ, x w.1 = τ w <;> by_cases h2 : x u = c
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨h1, h2⟩ h), hmass, div_div, mul_comm (pinMass μ Λ τ)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.2 h2)]
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h2 h), ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 h1), zero_div]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h2),
      ite_eq_right_iff.mpr (fun h ↦ absurd h.1 h1)]

lemma condSpinDist_decomp_insertPin {μ : (W → Fin q) → ℝ} (hμ : IsProbDist μ)
    {Λ : Finset W} {τ : Λ → Fin q} (hτ : 0 < pinMass μ Λ τ) {u : W} (hu : u ∉ Λ)
    (x : W → Fin q) :
    condSpinDist μ Λ τ x =
      ∑ c : Fin q, singleSiteMarginal (condSpinDist μ Λ τ) u c *
        condSpinDist μ (insert u Λ) (insertPin Λ τ u c) x := by
  let ν := condSpinDist μ Λ τ
  have hν : IsProbDist ν := isProbDist_condSpinDist hμ hτ
  have hterm (c : Fin q) :
      singleSiteMarginal ν u c * condSpinDist μ (insert u Λ) (insertPin Λ τ u c) x =
        if x u = c then ν x else 0 := by
    by_cases hc0 : singleSiteMarginal ν u c = 0
    · rw [hc0, zero_mul]; symm; split_ifs with hxu
      · rw [singleSiteMarginal_def] at hc0
        exact (sum_eq_zero_iff_of_nonneg fun y _ ↦ hν.nonneg y).mp hc0 x
          (mem_filter.mpr ⟨mem_univ x, hxu⟩)
      · rfl
    · have hcpos := lt_of_le_of_ne ((isProbDist_singleSiteMarginal hν u).nonneg c) (Ne.symm hc0)
      obtain ⟨_, heq⟩ := condSpinDist_condSpinDist_singleton_eq_insertPin hμ.nonneg hτ hu c hcpos
      rw [← heq, condSpinDist_def, pinMass_singleton]; dsimp only
      have hsingle : (∀ w : ({u} : Finset W), x w.1 = c) ↔ x u = c :=
        ⟨fun h ↦ h ⟨u, mem_singleton_self u⟩, fun h w ↦ by rw [mem_singleton.mp w.2, h]⟩
      by_cases hxu : x u = c
      · change singleSiteMarginal ν u c *
          (if ∀ w : ({u} : Finset W), x w.1 = c then ν x / singleSiteMarginal ν u c else 0) = _
        rw [ite_eq_left_iff.mpr fun h ↦ absurd (hsingle.mpr hxu) h,
          ite_eq_left_iff.mpr fun h ↦ absurd hxu h, mul_div_cancel₀ _ hc0]
      · simp [hxu]
  change ν x = ∑ c : Fin q, singleSiteMarginal ν u c *
    condSpinDist μ (insert u Λ) (insertPin Λ τ u c) x
  simp_rw [hterm]
  rw [Finset.sum_eq_single (x u) (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne)
    (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]

end ConditioningBridges

end Papers.arxiv_2610_25391
