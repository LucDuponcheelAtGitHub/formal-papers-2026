module

public import PaperLib.Combinatorics.BooleanFunction.SpreadThreshold
public import PaperLib.Combinatorics.BooleanFunction.ParkPham
public import PaperLib.Combinatorics.SetFamily.SpreadApproximation
public import PaperLib.Combinatorics.SetFamily.KupavskiiZakharov
public import PaperLib.Combinatorics.SetFamily.MaximalIntersecting
public import PaperLib.Combinatorics.SetFamily.Shifting
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.ExponentialBounds

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Inozemtsev, Andrey Kupavskii,
   "Frankl's diversity theorem for permutations", arXiv:2602.11796,
   https://arxiv.org/abs/2602.11796. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Stoeckl's Spread Lemma, Homogeneous Subfamilies, and `(r, q)`-Spreadness

Formalization of the spread-method tools from Section 1 and Section 3 of Inozemtsev and
Kupavskii ("Frankl's diversity theorem for permutations"):

1. **Stoeckl's spread lemma** (`stoeckl_spread_lemma`).
2. **Homogeneous subfamilies** (`IsHomogeneous`, `exists_maximal_isHomogeneous`).
3. **`(r, q)`-spread families** (`IsRQSpread`, `isRQSpread_perfectMatchingGraphs`).
4. **Frankl–Kupavskii–Zakharov diversity wrapper and `Fin 7` counterexample** (`thmfrdiv_card_le`,
   `thmfrdiv_card_le_nat`, `thmfrdiv_equality_counterexample_fin_seven`).
-/

public section

namespace Papers.arxiv_2602_11796

open scoped Finset

/-! ### 1. Stoeckl's Spread Lemma -/

section StoecklSpreadLemma

open BooleanFunction
open Finset (Icc Icc_eq_empty mem_Icc mem_filter mem_sdiff mem_union mem_union_left
  mem_union_right mem_product mem_image mem_insert mem_erase mem_powerset mem_univ mem_coe
  sum_le_sum sum_congr sum_filter sum_product sum_insert sum_const sum_const_zero sum_eq_zero
  sum_mul mul_sum sum_comm sum_add_distrib sum_sub_distrib sum_fiberwise_of_maps_to)

private lemma log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num

private lemma log_le_sub_four {R : ℝ} (hR : 4 < R) :
    Real.log R ≤ 2 * Real.log 2 + R / 4 - 1 := by
  have h := Real.log_le_sub_one_of_pos (show 0 < R / 4 by linarith)
  rw [Real.log_div (by linarith) (by norm_num), log_four_eq] at h; linarith

private lemma exp_log_div_sub_one_lt {R : ℝ} (hR : 4 < R) :
    Real.exp (Real.log R / (R - 1)) < 8 / 5 := by
  have hdiv : Real.log R / (R - 1) ≤ Real.log 4 / 3 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num), log_four_eq]
    nlinarith [log_le_sub_four hR, Real.log_two_gt_d9]
  refine lt_of_pow_lt_pow_left₀ 3 (by norm_num) ((pow_le_pow_left₀ (Real.exp_pos _).le
    (Real.exp_le_exp.mpr hdiv) 3).trans_lt ?_)
  rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_div_cancel₀ _ (by norm_num),
    Real.exp_log (by norm_num)]; norm_num

private lemma sum_Icc_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (a b : ℕ) :
    ∑ s ∈ Icc a b, x ^ s ≤ x ^ a / (1 - x) := by
  rw [show Icc a b = Finset.Ico a (b + 1) by ext; simp only [mem_Icc, Finset.mem_Ico]; omega,
    Finset.sum_Ico_eq_sum_range]; simp_rw [pow_add, ← mul_sum]
  rw [le_div_iff₀ (sub_pos.mpr hx1), mul_assoc]
  exact mul_le_of_le_one_right (pow_nonneg hx0 a)
    (by linarith [geom_sum_mul x (b + 1 - a), pow_nonneg hx0 (b + 1 - a)])

private lemma sum_Icc_two_sub_quarter_le (K : ℕ) :
    ∑ j ∈ Icc 2 K, ((2 : ℝ) ^ j - 1) * (4⁻¹ : ℝ) ^ (j - 1) ≤ 7 / 4 := by
  by_cases hK : K < 2
  · rw [Icc_eq_empty (by omega), Finset.sum_empty]; norm_num
  · rw [show Icc 2 K = insert 2 (Icc 3 K) by ext; simp only [mem_Icc, mem_insert]; omega,
      sum_insert (by simp)]
    have htail : ∑ j ∈ Icc 3 K, ((2 : ℝ) ^ j - 1) * (4⁻¹ : ℝ) ^ (j - 1) ≤
        4 * ∑ j ∈ Icc 3 K, (2⁻¹ : ℝ) ^ j := by
      rw [mul_sum]; refine sum_le_sum fun j hj ↦ ?_
      cases j with
      | zero => simp only [mem_Icc] at hj; omega
      | succ m =>
        refine (mul_le_mul_of_nonneg_right (sub_le_self _ zero_le_one) (by positivity)).trans_eq ?_
        rw [Nat.add_sub_cancel, pow_succ, pow_succ (2⁻¹ : ℝ), mul_right_comm _ 2, ← mul_pow]
        norm_num; ring
    have := htail.trans (mul_le_mul_of_nonneg_left
      (sum_Icc_pow_le (by norm_num) (by norm_num) 3 K) (by norm_num))
    norm_num at this ⊢; linarith

private lemma stoeckl_single_sum_bound {K : ℕ} {R : ℝ} (hR : 4 < R) {w : ℕ → ℝ}
    (hw1 : ∑ j ∈ Icc 1 K, w j = 1) :
    (∑ j ∈ Icc 1 K, ∑ s ∈ Icc 1 j, min (w j) (((2 : ℝ) ^ j - 1) * R⁻¹ ^ s)) ≤
      (2 * Real.log 2 / Real.log R) * ∑ j ∈ Icc 1 K, (j : ℝ) * w j := by
  have hK : 1 ≤ K := by by_contra! h; rw [show K = 0 by omega] at hw1; simp at hw1
  set b : ℝ := 2 * Real.log 2 / Real.log R
  have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith)
  have hb_pos : 0 < b := div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) hlogR_pos
  have hb_lt : b < 1 := (div_lt_one hlogR_pos).mpr (log_four_eq ▸ Real.log_lt_log (by norm_num) hR)
  have hRHS_eq : b * ∑ j ∈ Icc 1 K, (j : ℝ) * w j =
      b + ∑ j ∈ Icc 1 K, b * ((j : ℝ) - 1) * w j := by
    simp_rw [mul_assoc, ← mul_sum, sub_mul, one_mul, sum_sub_distrib, hw1]; ring
  have hj_bound : ∀ j ∈ Icc 2 K,
      (∑ s ∈ Icc 1 j, min (w j) (((2 : ℝ) ^ j - 1) * R⁻¹ ^ s)) - b * ((j : ℝ) - 1) * w j ≤
        ((2 : ℝ) ^ j - 1) * (4⁻¹ : ℝ) ^ (j - 1) * (8 / 5 / (Real.exp 1 * Real.log R)) := by
    intro j hj; have hj2 : 2 ≤ j := (mem_Icc.mp hj).1
    have hj2R : (2 : ℝ) ≤ j := by exact_mod_cast hj2
    set c : ℝ := b * ((j : ℝ) - 1); set k₀ : ℕ := Nat.floor c; set θ : ℝ := c - (k₀ : ℝ)
    have hc0 : 0 ≤ c := mul_nonneg hb_pos.le (by linarith)
    have hθ0 : 0 ≤ θ := sub_nonneg.mpr (Nat.floor_le hc0)
    have hθ1 : θ < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one c)
    have hk₀_lt : k₀ < j := (Nat.floor_lt hc0).mpr
      ((mul_lt_of_lt_one_left (by linarith) hb_lt).trans (by linarith))
    set a : ℕ → ℝ := fun s ↦ ((2 : ℝ) ^ j - 1) * R⁻¹ ^ s
    have h2j_nn : (0 : ℝ) ≤ (2 : ℝ) ^ j - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
    have hsum_le : (∑ s ∈ Icc 1 j, min (w j) (a s)) - c * w j ≤
        ((2 : ℝ) ^ j - 1) * (R⁻¹ ^ k₀ * ((1 - θ) * R⁻¹ + R⁻¹ ^ 2 / (1 - R⁻¹))) := by
      rw [show Icc 1 j = insert (k₀ + 1) (Icc 1 k₀ ∪ Icc (k₀ + 2) j) by
          ext; simp only [mem_Icc, mem_insert, mem_union]; omega,
        sum_insert (by simp only [mem_union, mem_Icc]; omega), Finset.sum_union
          (Finset.disjoint_left.mpr fun _ h1 h2 ↦ by simp only [mem_Icc] at h1 h2; omega)]
      have hs1 : ∑ s ∈ Icc 1 k₀, min (w j) (a s) ≤ (k₀ : ℝ) * w j :=
        (sum_le_sum fun _ _ ↦ min_le_left _ _).trans_eq (by rw [sum_const, Nat.card_Icc]; simp)
      have hs2 : min (w j) (a (k₀ + 1)) ≤ θ * w j + (1 - θ) * a (k₀ + 1) := by
        nlinarith [min_le_left (w j) (a (k₀ + 1)), min_le_right (w j) (a (k₀ + 1))]
      have hs3 : ∑ s ∈ Icc (k₀ + 2) j, min (w j) (a s) ≤
          ((2 : ℝ) ^ j - 1) * (R⁻¹ ^ (k₀ + 2) / (1 - R⁻¹)) :=
        (sum_le_sum fun _ _ ↦ min_le_right _ _).trans <| by
          rw [← mul_sum]; exact mul_le_mul_of_nonneg_left
            (sum_Icc_pow_le (by positivity) (inv_lt_one_of_one_lt₀ (by linarith)) _ _) h2j_nn
      have h3 : (1 - θ) * a (k₀ + 1) + ((2 : ℝ) ^ j - 1) * (R⁻¹ ^ (k₀ + 2) / (1 - R⁻¹)) =
          ((2 : ℝ) ^ j - 1) * (R⁻¹ ^ k₀ * ((1 - θ) * R⁻¹ + R⁻¹ ^ 2 / (1 - R⁻¹))) := by
        dsimp only [a]; rw [pow_succ, pow_add]; ring
      linarith [hs1, hs2, hs3, h3, show c = (k₀ : ℝ) + θ by dsimp only [θ]; ring]
    set u : ℝ := (1 - θ) + 1 / (R - 1)
    have hfactor : R⁻¹ ^ k₀ * ((1 - θ) * R⁻¹ + R⁻¹ ^ 2 / (1 - R⁻¹)) = (4⁻¹ : ℝ) ^ (j - 1) *
        ((u * Real.exp (-u * Real.log R)) * Real.exp (Real.log R / (R - 1))) := by
      rw [show (1 - θ) * R⁻¹ + R⁻¹ ^ 2 / (1 - R⁻¹) = u * R⁻¹ by
          dsimp only [u]; field_simp [show R ≠ 0 by linarith, show R - 1 ≠ 0 by linarith],
        show (4⁻¹ : ℝ) = Real.exp (-Real.log 4) by rw [Real.exp_neg, Real.exp_log (by norm_num)],
        show R⁻¹ = Real.exp (-Real.log R) by rw [Real.exp_neg, Real.exp_log (by linarith)],
        ← Real.exp_nat_mul, ← Real.exp_nat_mul, mul_left_comm _ u, mul_assoc u,
        mul_left_comm (Real.exp _) u, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
      congr 2; dsimp only [u, θ, c, b]
      rw [Nat.cast_sub (by omega), Nat.cast_one, log_four_eq]; field_simp; ring
    have hu_bound : u * Real.exp (-u * Real.log R) ≤ 1 / (Real.exp 1 * Real.log R) := by
      have h2 := mul_le_mul_of_nonneg_right (show u * Real.log R ≤ Real.exp (u * Real.log R - 1) by
        linarith [Real.add_one_le_exp (u * Real.log R - 1)]) (Real.exp_pos (-u * Real.log R)).le
      rw [← Real.exp_add, show u * Real.log R - 1 + -u * Real.log R = -1 by ring, Real.exp_neg,
        le_div_iff₀ (mul_pos (Real.exp_pos 1) hlogR_pos)] at *
      exact ((mul_le_mul_of_nonneg_right h2 (Real.exp_pos 1).le).trans_eq
        (inv_mul_cancel₀ (Real.exp_pos 1).ne')).trans_eq' (by ring)
    refine hsum_le.trans ?_; rw [hfactor, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul hu_bound (exp_log_div_sub_one_lt hR).le
      (Real.exp_pos _).le (by positivity)).trans_eq (by ring)) (mul_nonneg h2j_nn (by positivity))
  have hconst_le : 1 / R + (7 / 4 : ℝ) * (8 / 5 / (Real.exp 1 * Real.log R)) ≤ b := by
    have h1 : Real.log R / R ≤ Real.log 2 / 2 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]
      nlinarith [log_le_sub_four hR, Real.log_two_gt_d9]
    have h2 : 14 / (5 * Real.exp 1) ≤ 3 * Real.log 2 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.exp_one_gt_d9, Real.log_two_gt_d9]
    dsimp only [b]; rw [le_div_iff₀ hlogR_pos]
    have h3 : (1 / R + (7 / 4 : ℝ) * (8 / 5 / (Real.exp 1 * Real.log R))) * Real.log R =
        Real.log R / R + 14 / (5 * Real.exp 1) := by
      field_simp [show R ≠ 0 by linarith, hlogR_pos.ne', (Real.exp_pos 1).ne']; ring
    linarith
  rw [hRHS_eq, ← sub_le_iff_le_add, ← sum_sub_distrib,
    show Icc 1 K = insert 1 (Icc 2 K) by ext; simp only [mem_Icc, mem_insert]; omega,
    sum_insert (by simp)]
  have h1 : (∑ s ∈ Icc 1 1, min (w 1) (((2 : ℝ) ^ 1 - 1) * R⁻¹ ^ s)) -
      b * ((1 : ℝ) - 1) * w 1 ≤ 1 / R := by
    simp only [Finset.Icc_self, Finset.sum_singleton, pow_one, sub_self, mul_zero, zero_mul,
      sub_zero, one_div]; exact (min_le_right _ _).trans_eq (by ring)
  have h2 := ((sum_le_sum hj_bound).trans_eq (sum_mul _ _ _).symm).trans
    (mul_le_mul_of_nonneg_right (sum_Icc_two_sub_quarter_le K) (by positivity))
  linarith

private noncomputable def bestChoice {X : Type*} [DecidableEq X]
    (H : Finset (Finset X)) (Y W : Finset X) : Finset X :=
  let C := H.filter (fun S ↦ S ⊆ Y ∪ W ∧ #S ≤ #Y)
  if h : C.Nonempty then (Finset.exists_min_image C (fun S ↦ #(S \ W)) h).choose else Y

private lemma bestChoice_spec {X : Type*} [DecidableEq X]
    {H : Finset (Finset X)} {Y : Finset X} (hY : Y ∈ H) (W : Finset X) :
    bestChoice H Y W ∈ H ∧ bestChoice H Y W ⊆ Y ∪ W ∧ #(bestChoice H Y W) ≤ #Y ∧
      bestChoice H Y W \ W ⊆ Y ∧
      ∀ S ∈ H, S ⊆ Y ∪ W → #S ≤ #Y → #(bestChoice H Y W \ W) ≤ #(S \ W) := by
  have hC : (H.filter fun S ↦ S ⊆ Y ∪ W ∧ #S ≤ #Y).Nonempty :=
    ⟨Y, mem_filter.mpr ⟨hY, Finset.subset_union_left, le_rfl⟩⟩
  have hspec := (Finset.exists_min_image _ (fun S ↦ #(S \ W)) hC).choose_spec
  have hCeq : bestChoice H Y W = (Finset.exists_min_image _ (fun S ↦ #(S \ W)) hC).choose := by
    dsimp only [bestChoice]; rw [dite_eq_left_of_eq_true (eq_true hC)]
  obtain ⟨hH, hsub, hcard⟩ := mem_filter.mp (hCeq ▸ hspec.1)
  exact ⟨hH, hsub, hcard, fun _ hx ↦ (mem_union.mp (hsub (mem_sdiff.mp hx).1)).resolve_right
    (mem_sdiff.mp hx).2, fun S h1 h2 h3 ↦ hCeq ▸ hspec.2 S (mem_filter.mpr ⟨h1, h2, h3⟩)⟩

private noncomputable def minCanon {X : Type*} [DecidableEq X]
    (H : Finset (Finset X)) (Z : Finset X) : Finset X :=
  let F := H.filter (· ⊆ Z)
  if h : F.Nonempty then (Finset.exists_min_image F Finset.card h).choose else ∅

private lemma minCanon_spec {X : Type*} [DecidableEq X]
    {H : Finset (Finset X)} {Z : Finset X} (hZ : (H.filter (· ⊆ Z)).Nonempty) :
    minCanon H Z ∈ H ∧ minCanon H Z ⊆ Z ∧ ∀ S ∈ H, S ⊆ Z → #(minCanon H Z) ≤ #S := by
  have hspec := (Finset.exists_min_image (H.filter (· ⊆ Z)) Finset.card hZ).choose_spec
  have hMeq : minCanon H Z = (Finset.exists_min_image (H.filter (· ⊆ Z)) Finset.card hZ).choose :=
    by dsimp only [minCanon]; rw [dite_eq_left_of_eq_true (eq_true hZ)]
  obtain ⟨hH, hsub⟩ := mem_filter.mp (hMeq ▸ hspec.1)
  exact ⟨hH, hsub, fun S hSH hSsub ↦ hMeq ▸ hspec.2 S (mem_filter.mpr ⟨hSH, hSsub⟩)⟩

private lemma pBiasedWeight_mul_pow_le_union {X : Type*} [Fintype X] [DecidableEq X]
    {q δ : ℝ} (hq : 0 < q) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) {W T : Finset X} (hDisj : Disjoint W T) :
    pBiasedWeight δ W * q ^ #T ≤ pBiasedWeight δ (W ∪ T) * (q / δ) ^ #T := by
  have hLeUniv : #(W ∪ T) ≤ Fintype.card X := Finset.card_le_univ _
  have hSub : Fintype.card X - #W = (Fintype.card X - #(W ∪ T)) + #T := by
    rw [Finset.card_union_of_disjoint hDisj] at hLeUniv ⊢; omega
  rw [show pBiasedWeight δ W * q ^ #T = pBiasedWeight δ (W ∪ T) * (1 - δ) ^ #T * (q / δ) ^ #T by
    rw [pBiasedWeight_def, pBiasedWeight_def, hSub, Finset.card_union_of_disjoint hDisj,
      pow_add, pow_add, show q ^ #T = δ ^ #T * (q / δ) ^ #T by
        rw [← mul_pow, mul_div_cancel₀ q hδ.1.ne']]; ring]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_one₀ (sub_nonneg.mpr hδ.2) (by linarith [hδ.1]))
    (pBiasedWeight_nonneg ⟨hδ.1.le, hδ.2⟩ _))
    (pow_nonneg (div_nonneg hq.le hδ.1.le) _)).trans_eq (by ring)

private lemma stoeckl_single_term_bound {X : Type*} [Fintype X] [DecidableEq X]
    {r δ : ℝ} (hr : 0 < r) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (hrδ : 4 < r * δ)
    {μ : Finset X → ℝ} (hμ0 : ∀ A, 0 ≤ μ A)
    (hμsp : ∀ S : Finset X, ∑ A : Finset X with S ⊆ A, μ A ≤ r⁻¹ ^ #S)
    (H : Finset (Finset X)) {j s : ℕ} (hs1 : 1 ≤ s) :
    (∑ W : Finset X, pBiasedWeight δ W *
        ∑ Y ∈ H with #Y = j ∧ s ≤ #(bestChoice H Y W \ W), μ Y) ≤
      min (∑ Y ∈ H with #Y = j, μ Y) (((2 : ℝ) ^ j - 1) * (r * δ)⁻¹ ^ s) := by
  classical
  refine le_min ((sum_le_sum fun W _ ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum_of_subset_of_nonneg (fun Y hY ↦ mem_filter.mpr
      ⟨(mem_filter.mp hY).1, (mem_filter.mp hY).2.1⟩) fun _ _ _ ↦ hμ0 _)
    (pBiasedWeight_nonneg ⟨hδ.1.le, hδ.2⟩ W)).trans_eq
    (by rw [← sum_mul, sum_pBiasedWeight_eq_one, one_mul])) ?_
  let P : Finset (Finset X × Finset X) := (Finset.univ ×ˢ Finset.univ).filter fun p ↦
    Disjoint p.1 p.2 ∧ s ≤ #p.2 ∧ #(minCanon H (p.1 ∪ p.2)) ≤ j ∧ p.2 ⊆ minCanon H (p.1 ∪ p.2)
  have hY_to_P : ∀ W Y, Y ∈ H.filter (fun Y ↦ #Y = j ∧ s ≤ #(bestChoice H Y W \ W)) →
      (W, bestChoice H Y W \ W) ∈ P := fun W Y hY ↦ by
    obtain ⟨hYH, hYj, hYs⟩ := mem_filter.mp hY; have hB := bestChoice_spec hYH W
    have hBsub : bestChoice H Y W ⊆ W ∪ (bestChoice H Y W \ W) := fun x hx ↦
      if hxW : x ∈ W then mem_union_left _ hxW else mem_union_right _ (mem_sdiff.mpr ⟨hx, hxW⟩)
    have hM := minCanon_spec (Z := W ∪ (bestChoice H Y W \ W)) ⟨_, mem_filter.mpr ⟨hB.1, hBsub⟩⟩
    have hMc : #(minCanon H (W ∪ (bestChoice H Y W \ W))) ≤ j :=
      hYj ▸ (hM.2.2 _ hB.1 hBsub).trans hB.2.2.1
    have hMeq : minCanon H (W ∪ (bestChoice H Y W \ W)) \ W = bestChoice H Y W \ W :=
      Finset.eq_of_subset_of_card_le (fun x hx ↦ (mem_union.mp
        (hM.2.1 (mem_sdiff.mp hx).1)).resolve_left (mem_sdiff.mp hx).2) (hB.2.2.2.2 _ hM.1
        (hM.2.1.trans (Finset.union_subset Finset.subset_union_right
          (hB.2.2.2.1.trans Finset.subset_union_left))) (hYj.symm ▸ hMc))
    rw [mem_filter]; refine ⟨mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
      disjoint_sdiff_self_right, hYs, hMc, ?_⟩
    nth_rw 1 [← hMeq]; exact Finset.sdiff_subset
  have hW_le : ∀ W : Finset X, (∑ Y ∈ H with #Y = j ∧ s ≤ #(bestChoice H Y W \ W), μ Y) ≤
      ∑ T : Finset X with (W, T) ∈ P, r⁻¹ ^ #T := fun W ↦ by
    rw [← sum_fiberwise_of_maps_to (t := Finset.univ.filter fun T ↦ (W, T) ∈ P)
      (g := fun Y ↦ bestChoice H Y W \ W)
      (fun Y hY ↦ mem_filter.mpr ⟨mem_univ _, hY_to_P W Y hY⟩) μ]
    exact sum_le_sum fun T _ ↦ (Finset.sum_le_sum_of_subset_of_nonneg (fun Y hY ↦ mem_filter.mpr
      ⟨mem_univ _, (mem_filter.mp hY).2 ▸
        (bestChoice_spec (mem_filter.mp (mem_filter.mp hY).1).1 W).2.2.2.1⟩)
      fun _ _ _ ↦ hμ0 _).trans (hμsp T)
  have hx1 : (r * δ)⁻¹ ≤ 1 := by rw [inv_le_one_iff₀]; right; linarith
  calc _ ≤ ∑ W : Finset X, pBiasedWeight δ W * ∑ T : Finset X with (W, T) ∈ P, r⁻¹ ^ #T :=
        sum_le_sum fun W _ ↦ mul_le_mul_of_nonneg_left (hW_le W)
          (pBiasedWeight_nonneg ⟨hδ.1.le, hδ.2⟩ W)
    _ = ∑ p ∈ P, pBiasedWeight δ p.1 * r⁻¹ ^ #p.2 := by
        simp_rw [mul_sum, sum_filter]; rw [← Finset.sum_product', Finset.univ_product_univ,
          ← sum_filter]; exact sum_congr (by ext p; simp) fun _ _ ↦ rfl
    _ ≤ ∑ p ∈ P, pBiasedWeight δ (p.1 ∪ p.2) * (r * δ)⁻¹ ^ s := sum_le_sum fun p hp ↦ by
        obtain ⟨_, hDisj, hsT, _⟩ := mem_filter.mp hp
        have h1w := pBiasedWeight_mul_pow_le_union (inv_pos.mpr hr) hδ hDisj
        rw [show r⁻¹ / δ = (r * δ)⁻¹ by rw [div_eq_mul_inv, mul_inv, mul_comm]] at h1w
        exact h1w.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) hx1 hsT)
          (pBiasedWeight_nonneg ⟨hδ.1.le, hδ.2⟩ _))
    _ = ∑ Z : Finset X, ∑ p ∈ P with p.1 ∪ p.2 = Z,
          pBiasedWeight δ (p.1 ∪ p.2) * (r * δ)⁻¹ ^ s :=
        (sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _) _).symm
    _ ≤ ∑ Z : Finset X, pBiasedWeight δ Z * (((2 : ℝ) ^ j - 1) * (r * δ)⁻¹ ^ s) :=
        sum_le_sum fun Z _ ↦ by
          let Pz := P.filter (fun p ↦ p.1 ∪ p.2 = Z)
          have hPz_card : (#Pz : ℝ) ≤ (2 : ℝ) ^ j - 1 := by
            by_cases hPz : Pz.Nonempty
            · obtain ⟨p₀, hp₀⟩ := hPz
              have hMcard : #(minCanon H Z) ≤ j :=
                (mem_filter.mp hp₀).2 ▸ (mem_filter.mp (mem_filter.mp hp₀).1).2.2.2.1
              have hle1 : #Pz ≤ #((minCanon H Z).powerset.erase ∅) :=
                (Finset.card_le_card (t := ((minCanon H Z).powerset.erase ∅).image
                  fun T ↦ (Z \ T, T)) fun p hp ↦ by
                  obtain ⟨hpP, hpU⟩ := mem_filter.mp hp
                  obtain ⟨_, hDisj, hsT, _, hTs⟩ := mem_filter.mp hpP
                  exact mem_image.mpr ⟨p.2, mem_erase.mpr ⟨fun hE ↦ by
                    rw [hE, Finset.card_empty] at hsT; omega, mem_powerset.mpr (hpU ▸ hTs)⟩,
                    Prod.ext (hpU ▸ Finset.union_sdiff_cancel_right hDisj) rfl⟩).trans
                  Finset.card_image_le
              rw [Finset.card_erase_of_mem (mem_powerset.mpr (Finset.empty_subset _)),
                Finset.card_powerset] at hle1
              have hN : #Pz ≤ 2 ^ j - 1 := hle1.trans
                (Nat.sub_le_sub_right (Nat.pow_le_pow_right Nat.zero_lt_two hMcard) 1)
              simpa [Nat.cast_sub Nat.one_le_two_pow] using (Nat.cast_le (α := ℝ)).mpr hN
            · rw [Finset.not_nonempty_iff_eq_empty.mp hPz, Finset.card_empty, Nat.cast_zero]
              exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))
          change ∑ p ∈ Pz, _ ≤ _
          rw [sum_congr rfl fun p hp ↦ by rw [(mem_filter.mp hp).2], sum_const, nsmul_eq_mul]
          exact (mul_le_mul_of_nonneg_right hPz_card (mul_nonneg
            (pBiasedWeight_nonneg ⟨hδ.1.le, hδ.2⟩ Z) (by positivity))).trans_eq (by ring)
    _ = ((2 : ℝ) ^ j - 1) * (r * δ)⁻¹ ^ s := by rw [← sum_mul, sum_pBiasedWeight_eq_one, one_mul]

private lemma stoeckl_single_step_contraction {X : Type*} [Fintype X] [DecidableEq X]
    {r δ : ℝ} (hr : 0 < r) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (hrδ : 4 < r * δ)
    {μ : Finset X → ℝ} (hμ0 : ∀ A, 0 ≤ μ A) (hμ1 : ∑ A : Finset X, μ A = 1)
    (hμsp : ∀ S : Finset X, ∑ A : Finset X with S ⊆ A, μ A ≤ r⁻¹ ^ #S) :
    let H : Finset (Finset X) := Finset.univ.filter fun Y : Finset X ↦ 0 < μ Y
    ∑ W : Finset X, pBiasedWeight δ W * ∑ Y ∈ H, μ Y * (#(bestChoice H Y W \ W) : ℝ) ≤
      (2 * Real.log 2 / Real.log (r * δ)) * ∑ Y : Finset X, μ Y * (#Y : ℝ) := by
  classical
  intro H
  have hsupp : ∀ f : Finset X → ℝ, (∀ Y, μ Y = 0 → f Y = 0) →
      ∑ Y, f Y = ∑ Y ∈ H, f Y := fun f hf ↦ by
    rw [sum_filter]; exact sum_congr rfl fun Y _ ↦ by
      split_ifs with h <;> [rfl; exact hf Y (le_antisymm (not_lt.mp h) (hμ0 Y))]
  have hH_sum : ∑ Y ∈ H, μ Y = 1 := hμ1 ▸ (hsupp μ fun _ h ↦ h).symm
  by_cases hEmpty : (∅ : Finset X) ∈ H
  · rw [sum_eq_zero fun W _ ↦ by rw [sum_eq_zero fun Y hY ↦ by
      have := (bestChoice_spec hY W).2.2.2.2 ∅ hEmpty (Finset.empty_subset _) (Nat.zero_le _)
      simp only [Finset.empty_sdiff, Finset.card_empty, Nat.le_zero] at this
      rw [this, Nat.cast_zero, mul_zero], mul_zero]]
    exact mul_nonneg (div_nonneg (by positivity) (Real.log_pos (by linarith)).le)
      (Finset.sum_nonneg fun Y _ ↦ mul_nonneg (hμ0 Y) (Nat.cast_nonneg _))
  · set K : ℕ := Fintype.card X; set w : ℕ → ℝ := fun j ↦ ∑ Y ∈ H with #Y = j, μ Y
    have hY_range : ∀ Y ∈ H, #Y ∈ Icc 1 K := fun Y hY ↦ mem_Icc.mpr
      ⟨Nat.one_le_iff_ne_zero.mpr (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr
        fun h ↦ hEmpty (h ▸ hY))), Finset.card_le_univ Y⟩
    have hw1 : ∑ j ∈ Icc 1 K, w j = 1 := (sum_fiberwise_of_maps_to hY_range μ).symm ▸ hH_sum
    have hRHS_w : ∑ Y : Finset X, μ Y * (#Y : ℝ) = ∑ j ∈ Icc 1 K, (j : ℝ) * w j := by
      rw [hsupp _ fun Y h ↦ by simp [h],
        ← sum_fiberwise_of_maps_to hY_range (fun Y ↦ μ Y * (#Y : ℝ))]
      exact sum_congr rfl fun _ _ ↦ by
        rw [mul_sum]; exact sum_congr rfl fun Y hY ↦ by rw [(mem_filter.mp hY).2, mul_comm]
    have hW_id : ∀ W : Finset X, ∑ Y ∈ H, μ Y * (#(bestChoice H Y W \ W) : ℝ) =
        ∑ j ∈ Icc 1 K, ∑ s ∈ Icc 1 j,
          ∑ Y ∈ H with #Y = j ∧ s ≤ #(bestChoice H Y W \ W), μ Y := fun W ↦ by
      rw [← sum_fiberwise_of_maps_to hY_range (fun Y ↦ μ Y * (#(bestChoice H Y W \ W) : ℝ))]
      refine sum_congr rfl fun j _ ↦ ?_
      have hY_sub : ∀ Y ∈ H.filter (·.card = j), μ Y * (#(bestChoice H Y W \ W) : ℝ) =
          ∑ s ∈ Icc 1 j, if s ≤ #(bestChoice H Y W \ W) then μ Y else 0 := fun Y hY ↦ by
        have hcard := (mem_filter.mp hY).2 ▸
          Finset.card_le_card (bestChoice_spec (mem_filter.mp hY).1 W).2.2.2.1
        rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
          show (Icc 1 j).filter (· ≤ #(bestChoice H Y W \ W)) = Icc 1 #(bestChoice H Y W \ W)
            by ext; simp only [mem_filter, mem_Icc]; omega, Nat.card_Icc]; simp [mul_comm]
      rw [sum_congr rfl hY_sub, sum_comm]
      exact sum_congr rfl fun _ _ ↦ by rw [← sum_filter, Finset.filter_filter]
    simp_rw [hW_id]; conv_lhs => arg 2; ext W; rw [mul_sum]
    rw [sum_comm, hRHS_w]
    refine (sum_le_sum fun j _ ↦ ?_).trans (stoeckl_single_sum_bound hrδ hw1)
    conv_lhs => arg 2; ext W; rw [mul_sum]
    rw [sum_comm]
    exact sum_le_sum fun s hs ↦ stoeckl_single_term_bound hr hδ hrδ hμ0 hμsp H (mem_Icc.mp hs).1

private lemma stoeckl_pushforward_measure {X : Type*} [Fintype X] [DecidableEq X]
    {r : ℝ} (hr : 0 < r) {𝒰 : Set (Finset X)} (h𝒰 : IsUpperSet 𝒰) {μ : Finset X → ℝ}
    (hμ : IsSpreadMeasure r⁻¹ 𝒰 μ) (W : Finset X) :
    let H : Finset (Finset X) := Finset.univ.filter fun Y : Finset X ↦ 0 < μ Y
    let μ' : Finset X → ℝ := fun B ↦ ∑ Y ∈ H with bestChoice H Y W \ W = B, μ Y
    IsSpreadMeasure r⁻¹ {A : Finset X | W ∪ A ∈ 𝒰} μ' ∧
      ∑ B : Finset X, μ' B * (#B : ℝ) = ∑ Y ∈ H, μ Y * (#(bestChoice H Y W \ W) : ℝ) := by
  classical
  intro H μ'
  refine ⟨⟨inv_nonneg.mpr hr.le, fun B ↦ Finset.sum_nonneg fun Y _ ↦ hμ.2.1 Y, ?_, ?_, ?_⟩, ?_⟩
  · intro B hB; refine sum_eq_zero fun Y hY ↦ ?_
    obtain ⟨hYH, hTeq⟩ := mem_filter.mp hY
    have hBpos : 0 < μ (bestChoice H Y W) := (mem_filter.mp (bestChoice_spec hYH W).1).2
    have hB𝒰 : bestChoice H Y W ∈ 𝒰 :=
      by_contra fun hnot ↦ by rw [hμ.2.2.1 _ hnot] at hBpos; exact lt_irrefl 0 hBpos
    exact absurd (h𝒰 (fun x hx ↦ by
      rw [← hTeq]
      exact if hxW : x ∈ W then mem_union_left _ hxW
        else mem_union_right _ (mem_sdiff.mpr ⟨hx, hxW⟩)) hB𝒰) hB
  · refine (sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _) μ).trans ?_
    rw [← hμ.2.2.2.1, sum_filter]; exact sum_congr rfl fun Y _ ↦ by
      split_ifs with h <;> [rfl; exact (le_antisymm (not_lt.mp h) (hμ.2.1 Y)).symm]
  · intro S
    have hid : (∑ B : Finset X with S ⊆ B, μ' B) =
        ∑ Y ∈ H with S ⊆ bestChoice H Y W \ W, μ Y := by
      rw [← sum_fiberwise_of_maps_to (s := H.filter (fun Y ↦ S ⊆ bestChoice H Y W \ W))
        (t := Finset.univ.filter (S ⊆ ·)) (g := fun Y ↦ bestChoice H Y W \ W)
        (fun Y hY ↦ mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hY).2⟩) μ]
      exact sum_congr rfl fun B hB ↦ sum_congr (by ext Y; simp only [mem_filter]; exact
        ⟨fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.symm ▸ (mem_filter.mp hB).2⟩, h3⟩, fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩⟩)
        fun _ _ ↦ rfl
    exact hid ▸ (Finset.sum_le_sum_of_subset_of_nonneg (fun Y hY ↦ mem_filter.mpr ⟨mem_univ _,
      (mem_filter.mp hY).2.trans (bestChoice_spec (mem_filter.mp hY).1 W).2.2.2.1⟩)
      fun Y _ _ ↦ hμ.2.1 Y).trans (hμ.2.2.2.2 S)
  · rw [show ∑ B : Finset X, μ' B * (#B : ℝ) = ∑ B : Finset X,
        ∑ Y ∈ H with bestChoice H Y W \ W = B, μ Y * (#(bestChoice H Y W \ W) : ℝ) from
      sum_congr rfl fun B _ ↦ by
        rw [sum_mul]; exact sum_congr rfl fun Y hY ↦ by rw [(mem_filter.mp hY).2]]
    exact sum_fiberwise_of_maps_to (fun _ _ ↦ mem_univ _) _

private lemma stoeckl_measure_ind {X : Type*} [Fintype X] [DecidableEq X]
    {r δ : ℝ} (hr : 0 < r) (hδ : δ ∈ Set.Ioc (0 : ℝ) 1) (hrδ : 4 < r * δ) :
    ∀ (m : ℕ) (𝒰 : Set (Finset X)), IsUpperSet 𝒰 →
      ∀ μ : Finset X → ℝ, IsSpreadMeasure r⁻¹ 𝒰 μ →
        1 - pBiasedMeasure (1 - (1 - δ) ^ m) 𝒰 ≤
          (2 * Real.log 2 / Real.log (r * δ)) ^ m * ∑ Y : Finset X, μ Y * (#Y : ℝ)
  | 0, 𝒰, _, μ, hμ => by
    classical
    simp only [pow_zero, sub_self, one_mul, pBiasedMeasure_zero]
    split_ifs with hE
    · rw [sub_self]; exact Finset.sum_nonneg fun Y _ ↦ mul_nonneg (hμ.2.1 Y) (Nat.cast_nonneg _)
    · rw [sub_zero, ← hμ.2.2.2.1]; refine sum_le_sum fun Y _ ↦ ?_
      rcases eq_or_ne Y ∅ with rfl | hY
      · simp [hμ.2.2.1 ∅ hE]
      · exact le_mul_of_one_le_right (hμ.2.1 Y) (Nat.one_le_cast.mpr
          (Finset.nonempty_iff_ne_empty.mpr hY).card_pos)
  | m + 1, 𝒰, h𝒰, μ, hμ => by
    classical
    set b : ℝ := 2 * Real.log 2 / Real.log (r * δ); set pₘ : ℝ := 1 - (1 - δ) ^ m
    have hb_nn : 0 ≤ b := div_nonneg (by positivity) (Real.log_pos (by linarith)).le
    rw [show 1 - (1 - δ) ^ (m + 1) = δ + pₘ - δ * pₘ by dsimp only [pₘ]; rw [pow_succ]; ring,
      pBiasedMeasure_union_coupling δ pₘ 𝒰, show 1 - ∑ W : Finset X, pBiasedWeight δ W *
        pBiasedMeasure pₘ {A : Finset X | W ∪ A ∈ 𝒰} = ∑ W : Finset X, pBiasedWeight δ W *
          (1 - pBiasedMeasure pₘ {A : Finset X | W ∪ A ∈ 𝒰}) by
        conv_lhs => rw [← sum_pBiasedWeight_eq_one (X := X) δ, ← sum_sub_distrib]
        exact sum_congr rfl fun _ _ ↦ by ring]
    let H : Finset (Finset X) := Finset.univ.filter fun Y : Finset X ↦ 0 < μ Y
    calc _ ≤ ∑ W : Finset X, pBiasedWeight δ W *
            (b ^ m * ∑ Y ∈ H, μ Y * (#(bestChoice H Y W \ W) : ℝ)) := sum_le_sum fun W _ ↦
          mul_le_mul_of_nonneg_left (by
            obtain ⟨hμ'_sp, hsum_eq⟩ := stoeckl_pushforward_measure hr h𝒰 hμ W
            exact (stoeckl_measure_ind hr hδ hrδ m {A : Finset X | W ∪ A ∈ 𝒰}
              (fun _ _ hAB hA ↦ h𝒰 (Finset.union_subset_union_right hAB) hA) _
              hμ'_sp).trans_eq (by rw [hsum_eq])) (pBiasedWeight_nonneg ⟨hδ.1.le, hδ.2⟩ W)
      _ = b ^ m * ∑ W : Finset X, pBiasedWeight δ W *
            ∑ Y ∈ H, μ Y * (#(bestChoice H Y W \ W) : ℝ) := by
          rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      _ ≤ b ^ m * (b * ∑ Y : Finset X, μ Y * (#Y : ℝ)) := mul_le_mul_of_nonneg_left
          (stoeckl_single_step_contraction hr hδ hrδ hμ.2.1 hμ.2.2.2.1 hμ.2.2.2.2)
          (pow_nonneg hb_nn m)
      _ = b ^ (m + 1) * ∑ Y : Finset X, μ Y * (#Y : ℝ) := by rw [pow_succ']; ring

/-- **Stoeckl's spread lemma**: if a finite `r`-spread family `ℱ` has
all sets of size at most `k ≥ 1`, and `m ≥ 1`, `δ > 0` satisfy `m * δ ≤ 1` and `1 < r * δ`, then
an `(m * δ)`-random subset contains a member of `ℱ` with probability at least
`1 - (2 / Real.logb 2 (r * δ)) ^ m * k`. -/
theorem stoeckl_spread_lemma {X : Type*} [Fintype X] [DecidableEq X]
    {k m : ℕ} {r δ : ℝ} {ℱ : Finset (Finset X)}
    (hk : 1 ≤ k) (hm : 1 ≤ m) (hδ : 0 < δ) (hmδ : (m : ℝ) * δ ≤ 1) (hrδ : 1 < r * δ)
    (hℱ_sp : ℱ.IsRSpread r) (hℱ_bd : ∀ F ∈ ℱ, #F ≤ k) :
    1 - (2 / Real.logb 2 (r * δ)) ^ m * (k : ℝ) ≤
      pBiasedMeasure ((m : ℝ) * δ) {W : Finset X | ∃ F ∈ ℱ, F ⊆ W} := by
  have hmδ_Icc : (m : ℝ) * δ ∈ Set.Icc (0 : ℝ) 1 := ⟨by positivity, hmδ⟩
  by_cases hr4 : r * δ ≤ 4
  · have hlog_le : Real.logb 2 (r * δ) ≤ 2 := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by norm_num))]
      exact (Real.log_le_log (by linarith) hr4).trans_eq log_four_eq
    have hlog_pos : 0 < Real.logb 2 (r * δ) :=
      div_pos (Real.log_pos hrδ) (Real.log_pos (by norm_num))
    have hpow := one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ ((one_le_div hlog_pos).mpr hlog_le) (n := m)) (Nat.one_le_cast.mpr hk)
    linarith [pBiasedMeasure_nonneg hmδ_Icc {W : Finset X | ∃ F ∈ ℱ, F ⊆ W}]
  · push Not at hr4
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hδ_le : δ ≤ 1 := by nlinarith
    have hr_pos : 0 < r := hℱ_sp.1
    have hμ := ((Finset.isRSpread_iff_isSpreadFamily hr_pos).mp hℱ_sp).isSpreadMeasure_uniform
    set μ : Finset X → ℝ := fun A ↦ if A ∈ ℱ then (1 : ℝ) / (#ℱ : ℝ) else 0
    have hUp : IsUpperSet ({W : Finset X | ∃ F ∈ ℱ, F ⊆ W} : Set (Finset X)) :=
      fun _ _ hSub ⟨F, hF, hFW⟩ ↦ ⟨F, hF, hFW.trans hSub⟩
    rw [show upperClosureFamily ℱ = {W : Finset X | ∃ F ∈ ℱ, F ⊆ W} by
      ext; simp [mem_upperClosureFamily_iff]] at hμ
    have hInd := stoeckl_measure_ind hr_pos ⟨hδ, hδ_le⟩ hr4 m _ hUp μ hμ
    have hY_sum : ∑ Y : Finset X, μ Y * (#Y : ℝ) ≤ k :=
      (sum_le_sum fun Y _ ↦ by
        by_cases hY : Y ∈ ℱ
        · exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hℱ_bd Y hY)) (hμ.2.1 Y)
        · simp [μ, hY]).trans_eq (by rw [← sum_mul, hμ.2.2.2.1, one_mul])
    have hb_nn : 0 ≤ 2 * Real.log 2 / Real.log (r * δ) :=
      div_nonneg (by positivity) (Real.log_pos (by linarith)).le
    have hp_le : 1 - (1 - δ) ^ m ≤ m * δ := by
      have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -δ by linarith) m
      rw [← sub_eq_add_neg] at h1; linarith
    have hMono := monotoneOn_pBiasedMeasure hUp ⟨sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hδ_le)
      (by linarith)), sub_le_self 1 (pow_nonneg (sub_nonneg.mpr hδ_le) m)⟩ hmδ_Icc hp_le
    rw [show 2 / Real.logb 2 (r * δ) = 2 * Real.log 2 / Real.log (r * δ) by
      rw [Real.logb, div_div_eq_mul_div]]
    linarith [hInd.trans (mul_le_mul_of_nonneg_left hY_sum (pow_nonneg hb_nn m))]

end StoecklSpreadLemma

/-! ### 2. Homogeneous Subfamilies and Observation 3 -/

section Homogeneous

open Finset (mem_biUnion mem_filter mem_linkAt mem_powerset card_linkAt starAt_empty
  card_starAt_linkAt_of_disjoint)

/-- A subfamily `ℱ` of `𝒜` is `(𝒜, τ)`-homogeneous (`τ > 1`) if `ℱ` and `𝒜` are nonempty and
`#(ℱ.linkAt S) / #ℱ ≤ τ ^ #S * (#(𝒜.linkAt S) / #𝒜)` for every `S`. -/
@[nolint defsWithUnderscore]
def IsHomogeneous {α : Type*} [DecidableEq α] (𝒜 : Finset (Finset α)) (τ : ℝ)
    (ℱ : Finset (Finset α)) : Prop :=
  ℱ ⊆ 𝒜 ∧ 1 < τ ∧ ℱ.Nonempty ∧ 𝒜.Nonempty ∧
    ∀ S : Finset α, (#(ℱ.linkAt S) : ℝ) / (#ℱ : ℝ) ≤ τ ^ #S * ((#(𝒜.linkAt S) : ℝ) / (#𝒜 : ℝ))

/-- Definitional unfolding of `IsHomogeneous`. -/
theorem isHomogeneous_def {α : Type*} [DecidableEq α] (𝒜 : Finset (Finset α)) (τ : ℝ)
    (ℱ : Finset (Finset α)) :
    IsHomogeneous 𝒜 τ ℱ = (ℱ ⊆ 𝒜 ∧ 1 < τ ∧ ℱ.Nonempty ∧ 𝒜.Nonempty ∧ ∀ S : Finset α,
      (#(ℱ.linkAt S) : ℝ) / (#ℱ : ℝ) ≤ τ ^ #S * ((#(𝒜.linkAt S) : ℝ) / (#𝒜 : ℝ))) := by rfl

/-- Characterization of `IsHomogeneous`. -/
@[grind =] theorem isHomogeneous_iff {α : Type*} [DecidableEq α]
    {𝒜 : Finset (Finset α)} {τ : ℝ} {ℱ : Finset (Finset α)} :
    IsHomogeneous 𝒜 τ ℱ ↔ ℱ ⊆ 𝒜 ∧ 1 < τ ∧ ℱ.Nonempty ∧ 𝒜.Nonempty ∧ ∀ S : Finset α,
      (#(ℱ.linkAt S) : ℝ) / (#ℱ : ℝ) ≤ τ ^ #S * ((#(𝒜.linkAt S) : ℝ) / (#𝒜 : ℝ)) := by
  rw [isHomogeneous_def]

/-- **Observation 3**: given `ℱ ⊆ 𝒜`, `ℱ.Nonempty`, and `τ > 1`, choosing a
maximum-cardinality `X` satisfying `τ ^ #X * (#(𝒜.linkAt X) / #𝒜) * #ℱ ≤ #(ℱ.linkAt X)` yields an
`(𝒜.linkAt X, τ)`-homogeneous link `ℱ.linkAt X`. -/
theorem exists_maximal_isHomogeneous {α : Type*} [DecidableEq α]
    {𝒜 ℱ : Finset (Finset α)} {τ : ℝ} (hsub : ℱ ⊆ 𝒜) (hne : ℱ.Nonempty) (hτ : 1 < τ) :
    ∃ X : Finset α,
      τ ^ #X * ((#(𝒜.linkAt X) : ℝ) / (#𝒜 : ℝ)) * (#ℱ : ℝ) ≤ (#(ℱ.linkAt X) : ℝ) ∧
        IsHomogeneous (𝒜.linkAt X) τ (ℱ.linkAt X) := by
  have h𝒜pos : (0 : ℝ) < (#𝒜 : ℝ) := Nat.cast_pos.mpr (hne.mono hsub).card_pos
  let cand := (ℱ.biUnion Finset.powerset).filter fun X ↦
    τ ^ #X * ((#(𝒜.linkAt X) : ℝ) / (#𝒜 : ℝ)) * (#ℱ : ℝ) ≤ (#(ℱ.linkAt X) : ℝ)
  have h0_mem : ∅ ∈ cand := let ⟨A, hA⟩ := hne; mem_filter.mpr ⟨mem_biUnion.mpr
    ⟨A, hA, mem_powerset.mpr (Finset.empty_subset A)⟩,
    by simp [card_linkAt, starAt_empty, div_self h𝒜pos.ne']⟩
  obtain ⟨X, hXmem, hXmax⟩ := Finset.exists_max_image cand Finset.card ⟨∅, h0_mem⟩
  obtain ⟨hXpow, hXineq⟩ := mem_filter.mp hXmem; obtain ⟨A₀, _, hXA₀⟩ := mem_biUnion.mp hXpow
  have hℱXne : (ℱ.linkAt X).Nonempty := ⟨A₀ \ X, mem_linkAt.mpr
    ⟨disjoint_sdiff_self_left, by rwa [Finset.sdiff_union_of_subset (mem_powerset.mp hXA₀)]⟩⟩
  have hsubX : ℱ.linkAt X ⊆ 𝒜.linkAt X := fun _ hP ↦
    let ⟨hd, hm⟩ := mem_linkAt.mp hP; mem_linkAt.mpr ⟨hd, hsub hm⟩
  have h𝒜Xne : (𝒜.linkAt X).Nonempty := hℱXne.mono hsubX
  have hℱXpos : (0 : ℝ) < (#(ℱ.linkAt X) : ℝ) := Nat.cast_pos.mpr hℱXne.card_pos
  have h𝒜Xpos : (0 : ℝ) < (#(𝒜.linkAt X) : ℝ) := Nat.cast_pos.mpr h𝒜Xne.card_pos
  refine ⟨X, hXineq, hsubX, hτ, hℱXne, h𝒜Xne, fun S ↦ ?_⟩
  by_cases hXSne : ((ℱ.linkAt X).linkAt S).Nonempty
  · obtain ⟨P, hP⟩ := hXSne; obtain ⟨_, hPSX⟩ := mem_linkAt.mp hP
    obtain ⟨hPXS, hmem⟩ := mem_linkAt.mp hPSX
    have hdisjSX : Disjoint S X := hPXS.mono_left Finset.subset_union_right
    by_cases hS0 : S = ∅
    · subst hS0; rw [card_linkAt] at hℱXpos h𝒜Xpos
      simp [card_linkAt, starAt_empty, div_self hℱXpos.ne', div_self h𝒜Xpos.ne']
    · have hSpos : 0 < #S := (Finset.nonempty_iff_ne_empty.mpr hS0).card_pos
      have hcard_XS : #(X ∪ S) = #X + #S := Finset.card_union_of_disjoint hdisjSX.symm
      have hlt_XS : (#(ℱ.linkAt (X ∪ S)) : ℝ) <
          τ ^ #(X ∪ S) * ((#(𝒜.linkAt (X ∪ S)) : ℝ) / (#𝒜 : ℝ)) * (#ℱ : ℝ) := by
        by_contra! hge
        have := hXmax (X ∪ S) (mem_filter.mpr ⟨mem_biUnion.mpr ⟨(P ∪ S) ∪ X, hmem, mem_powerset.mpr
          (Finset.union_subset Finset.subset_union_right
            (Finset.subset_union_right.trans Finset.subset_union_left))⟩, hge⟩); omega
      rw [card_linkAt, card_starAt_linkAt_of_disjoint ℱ hdisjSX.symm, ← card_linkAt ℱ (X ∪ S),
        card_linkAt (𝒜.linkAt X), card_starAt_linkAt_of_disjoint 𝒜 hdisjSX.symm,
        ← card_linkAt 𝒜 (X ∪ S)]
      have hmul : (#(ℱ.linkAt (X ∪ S)) : ℝ) * (#(𝒜.linkAt X) : ℝ) ≤
          τ ^ #S * (#(𝒜.linkAt (X ∪ S)) : ℝ) * (#(ℱ.linkAt X) : ℝ) :=
        ((mul_le_mul_of_nonneg_right hlt_XS.le h𝒜Xpos.le).trans_eq
          (by rw [hcard_XS, pow_add]; ring)).trans
          (mul_le_mul_of_nonneg_left hXineq (by positivity))
      rw [← mul_div_assoc, le_div_iff₀ h𝒜Xpos, div_mul_eq_mul_div, div_le_iff₀ hℱXpos]; linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hXSne, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity

end Homogeneous

/-! ### 3. `(r, q)`-Spreadness and Perfect Matching Graphs -/

section RQSpread

open BooleanFunction

/-- A family `𝒜` is `(r, q)`-spread (`r ≥ 1`) if every nonempty link `𝒜.linkAt S` with `#S ≤ q`
is `r`-spread. -/
@[nolint defsWithUnderscore]
def IsRQSpread {α : Type*} [DecidableEq α] (r : ℝ) (q : ℕ) (𝒜 : Finset (Finset α)) : Prop :=
  1 ≤ r ∧ ∀ S : Finset α, #S ≤ q → (𝒜.linkAt S).Nonempty → (𝒜.linkAt S).IsRSpread r

/-- Definitional unfolding of `IsRQSpread`. -/
theorem isRQSpread_def {α : Type*} [DecidableEq α] (r : ℝ) (q : ℕ) (𝒜 : Finset (Finset α)) :
    IsRQSpread r q 𝒜 = (1 ≤ r ∧ ∀ S : Finset α, #S ≤ q → (𝒜.linkAt S).Nonempty →
      (𝒜.linkAt S).IsRSpread r) := by rfl

/-- Characterization of `IsRQSpread`. -/
@[grind =] theorem isRQSpread_iff {α : Type*} [DecidableEq α] {r : ℝ} {q : ℕ}
    {𝒜 : Finset (Finset α)} :
    IsRQSpread r q 𝒜 ↔ 1 ≤ r ∧ ∀ S : Finset α, #S ≤ q → (𝒜.linkAt S).Nonempty →
      (𝒜.linkAt S).IsRSpread r := by rw [isRQSpread_def]

open Equiv.Perm Finset in
private lemma card_starAt_perfectMatchingGraphs_eq (n : ℕ) (U : Finset (Fin n × Fin n))
    (hne : ((perfectMatchingGraphs n).starAt U).Nonempty) :
    #((perfectMatchingGraphs n).starAt U) = (n - #U).factorial ∧ #U ≤ n := by
  classical
  obtain ⟨_, hA₀⟩ := hne; obtain ⟨hA₀Mem, hUA₀⟩ := mem_starAt.mp hA₀
  obtain ⟨σ₀, rfl⟩ := mem_perfectMatchingGraphs_iff.mp hA₀Mem
  let D : Finset (Fin n) := U.image Prod.fst
  have hDCard : #D = #U := card_image_of_injOn fun x hx y hy hEq ↦ Prod.ext hEq
    (by rw [← mem_permGraph_iff.mp (hUA₀ hx), ← mem_permGraph_iff.mp (hUA₀ hy), hEq])
  let ψ : Equiv.Perm {i : Fin n // i ∉ D} → Finset (Fin n × Fin n) :=
    fun π ↦ permGraph n (σ₀ * ofSubtype π)
  have hstar_eq : (perfectMatchingGraphs n).starAt U = univ.image ψ := by
    ext A; simp only [mem_starAt, mem_perfectMatchingGraphs_iff, mem_image, mem_univ, true_and]
    refine ⟨?_, fun ⟨π, hπ⟩ ↦ ⟨⟨_, hπ⟩, fun x hxU ↦ hπ ▸ by
      rw [mem_permGraph_iff, mul_apply, ofSubtype_apply_of_not_mem (p := (· ∉ D)) _
        (not_not.mpr (mem_image_of_mem _ hxU))]
      exact mem_permGraph_iff.mp (hUA₀ hxU)⟩⟩
    rintro ⟨⟨σ, rfl⟩, hUσ⟩; set τ : Equiv.Perm (Fin n) := σ₀⁻¹ * σ
    have hτD : ∀ i ∈ D, τ i = i := fun i hiD ↦ by
      obtain ⟨x, hxU, rfl⟩ := mem_image.mp hiD
      simp [τ, mul_apply, mem_permGraph_iff.mp (hUσ hxU), ← mem_permGraph_iff.mp (hUA₀ hxU)]
    refine ⟨subtypePerm τ fun i ↦ not_congr
      ⟨fun h ↦ by have h1 := hτD (τ i) h; rwa [τ.injective h1] at h, fun h ↦ by rwa [hτD i h]⟩, ?_⟩
    dsimp only [ψ]; congr 1; refine Equiv.ext fun i ↦ ?_; rw [mul_apply]
    by_cases hi : i ∈ D
    · rw [ofSubtype_apply_of_not_mem (p := (· ∉ D)) _ (not_not.mpr hi)]
      simpa [τ, mul_apply] using (congrArg σ₀ (hτD i hi)).symm
    · rw [ofSubtype_apply_coe (p := (· ∉ D)) _ ⟨i, hi⟩]; simp [τ, mul_apply]
  exact ⟨by rw [hstar_eq, card_image_of_injective _ fun _ _ h ↦
      ofSubtype_injective (mul_left_cancel (permGraph_injective n h)), card_univ,
    Fintype.card_perm, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hDCard],
    hDCard ▸ (card_le_univ D).trans_eq (Fintype.card_fin n)⟩

private lemma falling_factorial_ge_div_exp {m d : ℕ} (hm : 1 ≤ m) (hd : d ≤ m) :
    ((m : ℝ) / Real.exp 1) ^ d * ((m - d).factorial : ℝ) ≤ (m.factorial : ℝ) := by
  let F : ℕ := m.descFactorial d
  have hF_eq : m.factorial = (m - d).factorial * F := (Nat.factorial_mul_descFactorial hd).symm
  have hfac_pow : ∀ k : ℕ, k.factorial ≤ k ^ k := fun k ↦ by
    induction k with | zero => simp | succ k ih =>
      rw [Nat.factorial_succ, pow_succ']
      exact Nat.mul_le_mul_left _ (ih.trans (Nat.pow_le_pow_left (Nat.le_succ k) k))
  have hNat : m.factorial ^ d ≤ F ^ m := by
    rw [hF_eq, mul_pow, ← Nat.sub_add_cancel hd, pow_add _ (m - d) d, Nat.sub_add_cancel hd]
    exact Nat.mul_le_mul_right _ (((Nat.pow_le_pow_left (hfac_pow (m - d)) d).trans_eq
      (by rw [← pow_mul, mul_comm (m - d) d, pow_mul])).trans (Nat.pow_le_pow_left
      ((Nat.pow_le_pow_left (by omega : m - d ≤ m + 1 - d) d).trans
        (Nat.pow_sub_le_descFactorial m d)) _))
  have hexp_bound : (m : ℝ) ^ m / Real.exp 1 ^ m ≤ (m.factorial : ℝ) := by
    rw [div_le_iff₀ (pow_pos (Real.exp_pos 1) m), mul_comm,
      ← div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos m)), ← Real.exp_nat_mul, mul_one]
    exact (Finset.single_le_sum (f := fun j : ℕ ↦ (m : ℝ) ^ j / (j.factorial : ℝ))
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self m))).trans
      (Real.sum_le_exp_of_nonneg (Nat.cast_nonneg m) (m + 1))
  have hpow_m : (((m : ℝ) / Real.exp 1) ^ d) ^ m ≤ (F : ℝ) ^ m := by
    rw [show (((m : ℝ) / Real.exp 1) ^ d) ^ m = ((m : ℝ) ^ m / Real.exp 1 ^ m) ^ d by
      simp only [div_pow, ← pow_mul, mul_comm d m]]
    exact (pow_le_pow_left₀ (by positivity) hexp_bound d).trans (by exact_mod_cast hNat)
  exact (mul_le_mul_of_nonneg_right (le_of_pow_le_pow_left₀ (by omega) (Nat.cast_nonneg F)
    hpow_m) (Nat.cast_nonneg _)).trans_eq (by rw [mul_comm]; exact_mod_cast hF_eq.symm)

open Finset in
/-- For `n ≥ 16`, the `n!` bipartite perfect matching graphs form an `(n/4, ⌊n/4⌋)`-spread
family (`diversity.tex:456-458`). -/
theorem isRQSpread_perfectMatchingGraphs {n : ℕ} (hn : 16 ≤ n) :
    IsRQSpread ((n : ℝ) / 4) (n / 4) (perfectMatchingGraphs n) := by
  set 𝒜 := perfectMatchingGraphs n
  have hnR : (16 : ℝ) ≤ n := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < n / 4 := by linarith
  refine ⟨by linarith, fun S hS hne ↦ ⟨hn_pos, hne, fun T ↦ ?_⟩⟩
  by_cases hTne : ((𝒜.linkAt S).starAt T).Nonempty
  · obtain ⟨P, hP⟩ := hTne; obtain ⟨hPS, hTP⟩ := mem_starAt.mp hP
    obtain ⟨hPS_disj, hPS_mem⟩ := mem_linkAt.mp hPS
    have hST_disj : Disjoint S T := hPS_disj.symm.mono_right hTP
    obtain ⟨hcardS, hS_le_n⟩ := card_starAt_perfectMatchingGraphs_eq n S (let ⟨Q, hQ⟩ := hne
      ⟨Q ∪ S, mem_starAt.mpr ⟨(mem_linkAt.mp hQ).2, subset_union_right⟩⟩)
    obtain ⟨hcardST, hST_le_n⟩ := card_starAt_perfectMatchingGraphs_eq n (S ∪ T) ⟨P ∪ S,
      mem_starAt.mpr ⟨hPS_mem, union_subset subset_union_right (hTP.trans subset_union_left)⟩⟩
    rw [card_linkAt, hcardS, card_starAt_linkAt_of_disjoint 𝒜 hST_disj, hcardST,
      card_union_of_disjoint hST_disj]
    rw [card_union_of_disjoint hST_disj] at hST_le_n
    set m : ℕ := n - #S; set d : ℕ := #T; rw [show n - (#S + #T) = m - d by omega]
    have hSn : (#S : ℝ) ≤ (n : ℝ) / 4 := by
      have : ((n / 4 : ℕ) : ℝ) * 4 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 4
      linarith [(by exact_mod_cast hS : (#S : ℝ) ≤ ((n / 4 : ℕ) : ℝ))]
    have hm_ge : (n : ℝ) / 4 ≤ (m : ℝ) / Real.exp 1 := by
      rw [le_div_iff₀ (Real.exp_pos 1), Nat.cast_sub hS_le_n]; nlinarith [Real.exp_one_lt_three]
    have hmul := (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hn_pos.le hm_ge d)
      (Nat.cast_nonneg _)).trans (falling_factorial_ge_div_exp (by omega) (by omega))
    rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hn_pos d)]; linarith
  · rw [not_nonempty_iff_eq_empty.mp hTne, card_empty, Nat.cast_zero]; positivity

end RQSpread

/-! ### 4. Frankl–Kupavskii–Zakharov Diversity Wrapper and `Fin 7` Counterexample -/

section FranklDiversityWrapper

/-- **Frankl–Kupavskii–Zakharov diversity theorem** (Theorem 1 inequality, `diversity.tex:115-119`):
for `2 * m < Fintype.card α` and real `3 ≤ k ≤ m`, any `m`-uniform intersecting family `ℱ` with
`ℱ.diversity ≥ Ring.choose (Fintype.card α - k - 1) (Fintype.card α - m - 1)` satisfies
`#ℱ ≤ (Fintype.card α - 1).choose (m - 1) + Ring.choose (Fintype.card α - k - 1)
(Fintype.card α - m - 1) - Ring.choose (Fintype.card α - k - 1) (m - 1)`. -/
theorem thmfrdiv_card_le {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (h2m : 2 * m < Fintype.card α) {k : ℝ} (hk3 : 3 ≤ k) (hkm : k ≤ m)
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized m)
    (hinter : (ℱ : Set (Finset α)).Intersecting)
    (hdiv : Ring.choose ((Fintype.card α : ℝ) - k - 1) (Fintype.card α - m - 1) ≤
      (ℱ.diversity : ℝ)) :
    (#ℱ : ℝ) ≤ ((Fintype.card α - 1).choose (m - 1) : ℝ) +
      Ring.choose ((Fintype.card α : ℝ) - k - 1) (Fintype.card α - m - 1) -
      Ring.choose ((Fintype.card α : ℝ) - k - 1) (m - 1) :=
  Finset.card_le_of_diversity_ge h2m hk3 hkm hsz hinter hdiv

/-- Integer-threshold form of `thmfrdiv_card_le`. -/
theorem thmfrdiv_card_le_nat {α : Type*} [Fintype α] [DecidableEq α] {m k : ℕ}
    (hk3 : 3 ≤ k) (hkm : k ≤ m) (h2m : 2 * m < Fintype.card α)
    {ℱ : Finset (Finset α)} (hsz : (ℱ : Set (Finset α)).Sized m)
    (hinter : (ℱ : Set (Finset α)).Intersecting)
    (hdiv : (Fintype.card α - k - 1).choose (Fintype.card α - m - 1) ≤ ℱ.diversity) :
    #ℱ ≤ (Fintype.card α - 1).choose (m - 1) +
      (Fintype.card α - k - 1).choose (Fintype.card α - m - 1) -
      (Fintype.card α - k - 1).choose (m - 1) :=
  Finset.card_le_of_diversity_ge_nat hk3 hkm h2m hsz hinter hdiv

open Finset in
/-- On `Fin 7` with `m = 3` and `k = 3`, the family `{F ∈ [7]^(3) | 2 ≤ |F ∩ {0, 1, 2}|}` is
`3`-uniform, intersecting, has diversity `4 ≥ (7 - 3 - 1).choose (7 - 3 - 1) = 1`, attains the
equality `#ℱ = 13 = 6.choose 2 + 3.choose 3 - 3.choose 2`, and is not isomorphic to the
Hilton–Milner family `Finset.hiltonMilnerFamily 0 {1, 2, 3}` (with maximum `1`-degree `9 ≠ 12`). -/
theorem thmfrdiv_equality_counterexample_fin_seven :
    let ℱ : Finset (Finset (Fin 7)) :=
      ((univ : Finset (Fin 7)).powersetCard 3).filter fun F ↦ 2 ≤ #(F ∩ ({0, 1, 2} : Finset _));
    #ℱ = 13 ∧ ℱ.diversity = 4 ∧ (7 - 3 - 1).choose (7 - 3 - 1) ≤ ℱ.diversity ∧
      (ℱ : Set (Finset (Fin 7))).Sized 3 ∧ (ℱ : Set (Finset (Fin 7))).Intersecting ∧
      #ℱ = (7 - 1).choose (3 - 1) + (7 - 3 - 1).choose (7 - 3 - 1) -
        (7 - 3 - 1).choose (3 - 1) ∧
      ¬ FamilyIsomorphic ℱ (hiltonMilnerFamily (0 : Fin 7) {1, 2, 3}) := by
  let T : Finset (Fin 7) := {0, 1, 2}; let U : Finset (Fin 7) := {3, 4, 5, 6}
  let ℱ : Finset (Finset (Fin 7)) :=
    ((univ : Finset (Fin 7)).powersetCard 3).filter fun F ↦ 2 ≤ #(F ∩ T)
  have ⟨hT3, hU4, hTU_disj, hTU_univ, h0T⟩ :
      #T = 3 ∧ #U = 4 ∧ Disjoint T U ∧ (∀ z : Fin 7, z ∈ T ∨ z ∈ U) ∧ (0 : Fin 7) ∈ T := by
    decide
  let φ : Fin 7 × Fin 7 → Finset (Fin 7) := fun p ↦ insert p.2 (T.erase p.1)
  have hnot : ∀ {y}, y ∈ U → y ∉ T := fun hy ↦ disjoint_right.mp hTU_disj hy
  have hyn : ∀ {x y}, y ∈ U → y ∉ T.erase x := fun hy h ↦ hnot hy (mem_of_mem_erase h)
  have hφ_inj : Set.InjOn φ ↑(T ×ˢ U) := fun p₁ h₁ p₂ h₂ hEq ↦ by
    obtain ⟨hx₁, hy₁⟩ := mem_product.mp (mem_coe.mp h₁)
    obtain ⟨_, hy₂⟩ := mem_product.mp (mem_coe.mp h₂)
    have hyEq := (mem_insert.mp (show p₁.2 ∈ φ p₂ from
      hEq ▸ mem_insert_self _ _)).resolve_right fun h ↦ hnot hy₁ (erase_subset _ _ h)
    have her := congrArg (·.erase p₁.2) hEq
    rw [erase_insert (hyn hy₁), hyEq, erase_insert (hyn hy₂)] at her
    exact Prod.ext (by_contra fun h ↦ (her ▸ notMem_erase p₁.1 T) (mem_erase.mpr ⟨h, hx₁⟩)) hyEq
  have hℱ_eq : ℱ = insert T ((T ×ˢ U).image φ) := by
    ext F; simp only [ℱ, mem_filter, mem_powersetCard, subset_univ, true_and, mem_insert,
      mem_image, mem_product]
    refine ⟨fun ⟨hF3, hFT2⟩ ↦ ?_, ?_⟩
    · by_cases hTF : T ⊆ F
      · exact Or.inl (eq_of_subset_of_card_le hTF (by omega)).symm
      · obtain ⟨x, hxT, hxnF⟩ := Finset.not_subset.mp hTF
        have hFT_er : F ∩ T = T.erase x := eq_of_subset_of_card_le (fun z hz ↦ mem_erase.mpr
          ⟨fun h ↦ hxnF (h ▸ (mem_inter.mp hz).1), (mem_inter.mp hz).2⟩)
          (by rw [card_erase_of_mem hxT, hT3]; omega)
        obtain ⟨y, hyEq⟩ := card_eq_one.mp (show #(F \ T) = 1 by
          have := card_sdiff_add_card_inter F T; rw [hFT_er, card_erase_of_mem hxT, hT3] at this
          omega)
        exact Or.inr ⟨(x, y), ⟨hxT, (hTU_univ y).resolve_left
          (mem_sdiff.mp (hyEq ▸ mem_singleton_self y)).2⟩, by
          dsimp only [φ]; rw [← hFT_er, ← singleton_union, ← hyEq, sdiff_union_inter]⟩
    · rintro (rfl | ⟨⟨x, y⟩, ⟨hxT, hyU⟩, rfl⟩)
      · exact ⟨hT3, by rw [inter_self, hT3]; decide⟩
      · exact ⟨by dsimp only [φ]; rw [card_insert_of_notMem (hyn hyU), card_erase_of_mem hxT, hT3],
          (card_le_card fun z hz ↦ mem_inter.mpr ⟨mem_insert_of_mem hz, mem_of_mem_erase hz⟩
            ).trans_eq' (by dsimp only [φ]; rw [card_erase_of_mem hxT, hT3])⟩
  have hmemF : ∀ {F}, F ∈ ℱ → F = T ∨ ∃ x ∈ T, ∃ y ∈ U, F = φ (x, y) := fun hF ↦
    (mem_insert.mp (hℱ_eq ▸ hF)).elim Or.inl fun h ↦ by
      obtain ⟨⟨x, y⟩, hxy, rfl⟩ := mem_image.mp h
      exact Or.inr ⟨x, (mem_product.mp hxy).1, y, (mem_product.mp hxy).2, rfl⟩
  have hcard : #ℱ = 13 := by
    have hT_not : T ∉ (T ×ˢ U).image φ := fun h ↦ let ⟨⟨x, y⟩, hxy, hEq⟩ := mem_image.mp h
      hnot (mem_product.mp hxy).2 (hEq ▸ mem_insert_self y (T.erase x))
    rw [hℱ_eq, card_insert_of_notMem hT_not, card_image_of_injOn hφ_inj, card_product, hT3, hU4]
  have hsz : (ℱ : Set (Finset (Fin 7))).Sized 3 := fun F hF ↦
    (mem_powersetCard.mp (mem_filter.mp (mem_coe.mp hF)).1).2
  have hinter : (ℱ : Set (Finset (Fin 7))).Intersecting := fun F₁ hF₁ F₂ hF₂ hdisj ↦ by
    have hU := card_le_card (union_subset (inter_subset_right : F₁ ∩ T ⊆ T)
      (inter_subset_right : F₂ ∩ T ⊆ T))
    rw [card_union_of_disjoint (hdisj.mono inter_subset_left inter_subset_left), hT3] at hU
    linarith [(mem_filter.mp (mem_coe.mp hF₁)).2, (mem_filter.mp (mem_coe.mp hF₂)).2]
  have hmaxℱ : ℱ.maxDegreeAt 1 = 9 := by
    refine le_antisymm (maxDegreeAt_le_iff.mpr fun X hX ↦ ?_) ?_
    · obtain ⟨z, rfl⟩ := card_eq_one.mp hX
      by_cases hzT : z ∈ T
      · refine (card_le_card (t := insert T (((T.erase z) ×ˢ U).image φ)) fun F hF ↦ ?_).trans
          ((card_insert_le _ _).trans <| Nat.succ_le_succ <| card_image_le.trans
            (by rw [card_product, card_erase_of_mem hzT, hT3, hU4]))
        rcases hmemF (mem_starAt.mp hF).1 with rfl | ⟨x, hxT, y, hyU, rfl⟩
        · exact mem_insert_self _ _
        · have hzx := (mem_insert.mp (singleton_subset_iff.mp (mem_starAt.mp hF).2)).resolve_left
            fun h ↦ hnot hyU (show (x, y).2 ∈ T from h ▸ hzT)
          exact mem_insert_of_mem (mem_image_of_mem _ (mem_product.mpr
            ⟨mem_erase.mpr ⟨(mem_erase.mp hzx).1.symm, hxT⟩, hyU⟩))
      · refine (card_le_card (t := T.image (fun x ↦ φ (x, z))) fun F hF ↦ ?_).trans
          (card_image_le.trans (by omega))
        rcases hmemF (mem_starAt.mp hF).1 with rfl | ⟨x, hxT, y, hyU, rfl⟩
        · exact absurd (singleton_subset_iff.mp (mem_starAt.mp hF).2) hzT
        · obtain rfl : z = y := (mem_insert.mp (singleton_subset_iff.mp
            (mem_starAt.mp hF).2)).resolve_right fun h ↦ hzT (erase_subset _ _ h)
          exact mem_image_of_mem _ hxT
    · have hcov : ℱ ⊆ ℱ.starAt {0} ∪ U.image (fun y ↦ φ (0, y)) := fun F hF ↦ by
        by_cases h0F : (0 : Fin 7) ∈ F
        · exact mem_union_left _ (mem_starAt.mpr ⟨hF, singleton_subset_iff.mpr h0F⟩)
        · rcases hmemF hF with rfl | ⟨x, _, y, hyU, rfl⟩
          · exact absurd h0T h0F
          · obtain rfl : x = 0 := by_contra fun h ↦
              h0F (mem_insert_of_mem (mem_erase.mpr ⟨Ne.symm h, h0T⟩))
            exact mem_union_right _ (mem_image_of_mem _ hyU)
      have := (card_le_card hcov).trans (card_union_le _ _)
      have := (card_image_le (s := U) (f := fun y ↦ φ (0, y))).trans hU4.le
      have := card_starAt_le_maxDegreeAt ℱ (card_singleton (0 : Fin 7)); omega
  have hdiv : ℱ.diversity = 4 := by rw [diversity_def, hcard, hmaxℱ]
  have hnotIso : ¬ FamilyIsomorphic ℱ (hiltonMilnerFamily (0 : Fin 7) {1, 2, 3}) := fun hiso ↦ by
    let E : Finset (Fin 7) := {1, 2, 3}; let ℋ := hiltonMilnerFamily (0 : Fin 7) E
    have ⟨hE3, h0E⟩ : #E = 3 ∧ (0 : Fin 7) ∉ E := by decide
    have hsub : ℋ.erase E ⊆ ℋ.starAt {0} := fun A hA ↦
      (mem_hiltonMilnerFamily.mp (mem_erase.mp hA).2).elim
        (fun h ↦ absurd h (mem_erase.mp hA).1)
        fun ⟨_, h0A, _⟩ ↦ mem_starAt.mpr ⟨(mem_erase.mp hA).2, singleton_subset_iff.mpr h0A⟩
    have h12 := (card_le_card hsub).trans
      (card_starAt_le_maxDegreeAt ℋ (card_singleton (0 : Fin 7)))
    rw [card_erase_of_mem (self_mem_hiltonMilnerFamily 0 E), card_hiltonMilnerFamily
      (by omega : 1 ≤ #E) h0E, hE3, Fintype.card_fin, ← hiso.maxDegreeAt_one_eq, hmaxℱ] at h12
    exact absurd h12 (by decide)
  exact ⟨hcard, hdiv, by rw [hdiv]; decide, hsz, hinter, hcard.trans (by decide), hnotIso⟩

end FranklDiversityWrapper

end Papers.arxiv_2602_11796
