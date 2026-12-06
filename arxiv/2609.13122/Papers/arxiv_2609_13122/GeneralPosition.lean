module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: André Hisatsuga, Griffin Johnston, Rafael
   Miyazaki, "A base-$8$ upper bound for planar peeling sequences", arXiv:2609.13122,
   https://arxiv.org/abs/2609.13122. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13122.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Position, Outer-to-Inner Block Ordering, and Property (P1)

Establishes planar general position for $S_n$, $S_n^-[a]$, and $S_n^+[a]$, the outer-to-inner
block ordering $v_1^{(i)}, \dots, v_{n_i}^{(i)}$, and Property `(P1)` governing extreme points
before the stopping time for `arXiv:2609.13122` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_13122.isInGeneralPositionSet_flatSet`,
  `Papers.arxiv_2609_13122.isInGeneralPositionSet_leftTrunc`,
  `Papers.arxiv_2609_13122.isInGeneralPositionSet_rightTrunc`.
* `Papers.arxiv_2609_13122.blockOuterList`, `Papers.arxiv_2609_13122.blockOuterTrunc`,
  `Papers.arxiv_2609_13122.rayBlockEquiv_norm_lt`,
  `Papers.arxiv_2609_13122.blockAffineEquiv_norm_lt`,
  `Papers.arxiv_2609_13122.pairwise_norm_gt_blockOuterList`.
* `Papers.arxiv_2609_13122.currentOutermost`, `Papers.arxiv_2609_13122.blockOuterState`,
  `Papers.arxiv_2609_13122.extremePoints_convexHull_of_three_active_blocks`,
  `Papers.arxiv_2609_13122.extremePoints_blockOuterState`,
  `Papers.arxiv_2609_13122.erase_blockOuterState_outermost`.

## Source correspondence

Corresponds to `PeelingBase8UpperBound.tex`
(`\label{sec:construction}`, `arXiv:2609.13122`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_13122

local notation "Pt" => EuclideanSpace ℝ (Fin 2)

open PaperLib

/-! ### 1. Planar general position of `flatSet`, `leftTrunc`, and `rightTrunc` -/

private def fin3Select {α : Type*} (a b c : α) : Fin 3 → α | 0 => a | 1 => b | 2 => c
@[simp] private lemma fin3Select_zero {α : Type*} (a b c : α) : fin3Select a b c 0 = a := rfl
@[simp] private lemma fin3Select_one {α : Type*} (a b c : α) : fin3Select a b c 1 = b := rfl
@[simp] private lemma fin3Select_two {α : Type*} (a b c : α) : fin3Select a b c 2 = c := rfl
private def cross2D (a b c : Pt) : ℝ := (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)
private lemma orientationDet_eq_cross2D (p : Fin 3 → Pt) :
    EuclideanSpace.orientationDet p = cross2D (p 0) (p 1) (p 2) := by
  rw [EuclideanSpace.orientationDet_eq_det_sub, Matrix.det_fin_two]; rfl
private lemma cross2D_swap23 (a b c) : cross2D a c b = -cross2D a b c := by simp [cross2D]; ring
private lemma cross2D_swap12 (a b c) : cross2D b a c = -cross2D a b c := by simp [cross2D]; ring
private lemma cross2D_cycle (a b c) : cross2D b c a = cross2D a b c := by simp [cross2D]; ring
private lemma isInGeneralPositionSet_fin_two_of_det_ne_zero {P : Finset Pt}
    (h : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, a ≠ b → a ≠ c → b ≠ c → cross2D a b c ≠ 0) :
    EuclideanSpace.IsInGeneralPositionSet P := by
  rw [EuclideanSpace.isInGeneralPositionSet_iff]; intro s hs hscard
  rcases (by omega : s.card ≤ 1 ∨ s.card = 2 ∨ s.card = 3) with h1 | h2 | h3
  · have : Subsingleton s := Fintype.card_le_one_iff_subsingleton.mp (by simpa using h1)
    exact affineIndependent_of_subsingleton ℝ _
  · let e : Fin 2 ≃ s := (Fintype.equivFinOfCardEq (by simpa using h2)).symm
    rw [← affineIndependent_equiv e, affineIndependent_iff_linearIndependent_vsub ℝ _ 0]
    have : Unique {i : Fin 2 // i ≠ 0} :=
      ⟨⟨1, by decide⟩, fun ⟨i, hi⟩ ↦ by fin_cases i; exacts [absurd rfl hi, rfl]⟩
    exact linearIndependent_unique_iff.mpr <| sub_ne_zero.mpr fun heq ↦
      (default : {i : Fin 2 // i ≠ 0}).2 (e.injective (Subtype.ext heq))
  · let e : Fin 3 ≃ s := (Fintype.equivFinOfCardEq (by simpa using h3)).symm
    rw [← affineIndependent_equiv e,
      ← EuclideanSpace.orientationDet_ne_zero_iff_affineIndependent, orientationDet_eq_cross2D]
    have hne : ∀ i j : Fin 3, i ≠ j → (e i : Pt) ≠ (e j : Pt) := fun i j hij heq ↦
      hij (e.injective (Subtype.ext heq))
    exact h _ (hs (e 0).2) _ (hs (e 1).2) _ (hs (e 2).2)
      (hne 0 1 (by decide)) (hne 0 2 (by decide)) (hne 1 2 (by decide))
private lemma cross2D_ne_zero_of_isInGeneralPositionSet {P : Finset Pt}
    (hP : EuclideanSpace.IsInGeneralPositionSet P) {a b c : Pt}
    (ha : a ∈ P) (hb : b ∈ P) (hc : c ∈ P) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cross2D a b c ≠ 0 := by
  let f : Fin 3 → P := fin3Select ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
  have hf : Function.Injective f := fun i j hij ↦ by
    have hv : (f i : Pt) = (f j : Pt) := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;>
      first | rfl | exact absurd hv hab | exact absurd hv hac | exact absurd hv hab.symm |
        exact absurd hv hbc | exact absurd hv hac.symm | exact absurd hv hbc.symm
  rw [EuclideanSpace.isInGeneralPositionSet_def] at hP
  simpa [orientationDet_eq_cross2D, f] using
    EuclideanSpace.orientationDet_ne_zero_iff_affineIndependent.mpr
      ((hP.comp_injective hf).affineIndependent_of_card_le (by simp))
private lemma sqrt_three_bounds :
    (173 / 100 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 174 / 100 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hnn : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  exact ⟨by nlinarith, by nlinarith⟩
private lemma abs_rayScale_thinScale_sub_le {S : Finset Pt} {p q : Pt}
    (hp : p ∈ S) (hq : q ∈ S) (hne : q 0 ≠ p 0) :
    |rayScale S * thinScale S * (q 1 - p 1)| ≤ (1 / 100) * |rayScale S * (q 0 - p 0)| := by
  have hthin := thinScale_mul_abs_sub_snd_le hq hp hne; have hrs := (rayScale_pos S).le
  calc |rayScale S * thinScale S * (q 1 - p 1)|
      = rayScale S * (thinScale S * |q 1 - p 1|) := by
        rw [show rayScale S * thinScale S * (q 1 - p 1) =
            rayScale S * (thinScale S * (q 1 - p 1)) by ring,
          abs_mul, abs_mul, abs_of_nonneg hrs, abs_of_nonneg (thinScale_pos S).le]
    _ ≤ rayScale S * ((1 / 100) * |q 0 - p 0|) := mul_le_mul_of_nonneg_left hthin hrs
    _ = (1 / 100) * |rayScale S * (q 0 - p 0)| := by rw [abs_mul, abs_of_nonneg hrs]; ring

private noncomputable def preBlockSet (n : ℕ) (i : Fin 3) : Finset Pt :=
  (flatSet (blockSize n i)).map (rayBlockEquiv (flatSet (blockSize n i)) i).toEquiv.toEmbedding
private noncomputable def preFlatSet (n : ℕ) : Finset Pt := Finset.univ.biUnion (preBlockSet n)
private lemma mem_preBlockSet_iff {n : ℕ} {i : Fin 3} {q : Pt} :
    q ∈ preBlockSet n i ↔
      ∃ p ∈ flatSet (blockSize n i), rayBlockEquiv (flatSet (blockSize n i)) i p = q := by
  rw [preBlockSet, Finset.mem_map]; rfl
private lemma flatSet_eq_map_preFlatSet {n : ℕ} (hn : 4 ≤ n) :
    flatSet n = (preFlatSet n).map flattenEquiv.toEquiv.toEmbedding := by
  ext x; rw [flatSet_of_four_le hn]
  simp only [preFlatSet, preBlockSet, blockSet_def, blockAffineEquiv_def, Finset.mem_biUnion,
    Finset.mem_univ, true_and, Finset.mem_map, Equiv.toEmbedding_apply, AffineEquiv.coe_toEquiv,
    AffineEquiv.trans_apply]
  exact ⟨fun ⟨i, p, hp, hxp⟩ ↦ ⟨_, ⟨i, p, hp, rfl⟩, hxp⟩,
    fun ⟨_, ⟨i, p, hp, rfl⟩, hxp⟩ ↦ ⟨i, p, hp, hxp⟩⟩
private lemma preBlockSet_zero_bounds {n : ℕ} {q : Pt} (hq : q ∈ preBlockSet n 0) :
    (-202 / 100 : ℝ) ≤ q 0 ∧ q 0 ≤ -198 / 100 ∧ (344 / 100 : ℝ) ≤ q 1 ∧ q 1 ≤ 350 / 100 := by
  obtain ⟨p, hp, rfl⟩ := mem_preBlockSet_iff.mp hq; obtain ⟨_, _⟩ := sqrt_three_bounds
  have := abs_le.mp (abs_rayScale_mul_le hp 0); have := abs_le.mp (abs_rayScale_thinScale_mul_le hp)
  simp only [rayBlockEquiv_apply, anchorDist_zero, rayDir_zero, rayNormal_zero, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
private lemma preBlockSet_one_bounds {n : ℕ} {q : Pt} (hq : q ∈ preBlockSet n 1) :
    (-102 / 100 : ℝ) ≤ q 0 ∧ q 0 ≤ -98 / 100 ∧ (-176 / 100 : ℝ) ≤ q 1 ∧ q 1 ≤ -171 / 100 := by
  obtain ⟨p, hp, rfl⟩ := mem_preBlockSet_iff.mp hq; obtain ⟨_, _⟩ := sqrt_three_bounds
  have := abs_le.mp (abs_rayScale_mul_le hp 0); have := abs_le.mp (abs_rayScale_thinScale_mul_le hp)
  simp only [rayBlockEquiv_apply, anchorDist_one, rayDir_one, rayNormal_one, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
private lemma preBlockSet_two_bounds {n : ℕ} {q : Pt} (hq : q ∈ preBlockSet n 2) :
    (198 / 100 : ℝ) ≤ q 0 ∧ q 0 ≤ 202 / 100 ∧ (-2 / 100 : ℝ) ≤ q 1 ∧ q 1 ≤ 2 / 100 := by
  obtain ⟨p, hp, rfl⟩ := mem_preBlockSet_iff.mp hq
  have := abs_le.mp (abs_rayScale_mul_le hp 0); have := abs_le.mp (abs_rayScale_thinScale_mul_le hp)
  simp only [rayBlockEquiv_apply, anchorDist_two, rayDir_two, rayNormal_two, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩
private lemma cross2D_gt_fifteen_of_three_blocks {n : ℕ} {a b c : Pt}
    (ha : a ∈ preBlockSet n 0) (hb : b ∈ preBlockSet n 1) (hc : c ∈ preBlockSet n 2) :
    15 < cross2D a b c := by
  rcases preBlockSet_zero_bounds ha, preBlockSet_one_bounds hb, preBlockSet_two_bounds hc with
    ⟨⟨_, _, _, _⟩, ⟨_, _, _, _⟩, _, _, _, _⟩
  clear ha hb hc; simp only [cross2D]; nlinarith
private lemma cross2D_ne_zero_of_three_blocks {n : ℕ} {a b c : Pt}
    (ha : a ∈ preBlockSet n 0) (hb : b ∈ preBlockSet n 1) (hc : c ∈ preBlockSet n 2) :
    cross2D a b c ≠ 0 :=
  (lt_trans (by norm_num) (cross2D_gt_fifteen_of_three_blocks ha hb hc)).ne'

private lemma rayDir_cross_bounds {n : ℕ} {i j : Fin 3} (hij : i ≠ j)
    {a c : Pt} (ha : a ∈ preBlockSet n i) (hc : c ∈ preBlockSet n j) :
    1 ≤ |rayDir i 0 * (c 1 - a 1) - rayDir i 1 * (c 0 - a 0)| ∧
      |rayNormal i 0 * (c 1 - a 1) - rayNormal i 1 * (c 0 - a 0)| ≤ 20 := by
  obtain ⟨_, _⟩ := sqrt_three_bounds
  fin_cases i <;> fin_cases j <;> simp at hij <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, rayDir_zero, rayDir_one, rayDir_two,
      rayNormal_zero, rayNormal_one, rayNormal_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at ha hc ⊢
  · rcases preBlockSet_zero_bounds ha, preBlockSet_one_bounds hc with ⟨⟨_, _, _, _⟩, _, _, _, _⟩
    clear ha hc; exact ⟨le_abs.mpr (Or.inl (by nlinarith)), abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
  · rcases preBlockSet_zero_bounds ha, preBlockSet_two_bounds hc with ⟨⟨_, _, _, _⟩, _, _, _, _⟩
    clear ha hc; exact ⟨le_abs.mpr (Or.inr (by nlinarith)), abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
  · rcases preBlockSet_one_bounds ha, preBlockSet_zero_bounds hc with ⟨⟨_, _, _, _⟩, _, _, _, _⟩
    clear ha hc; exact ⟨le_abs.mpr (Or.inr (by nlinarith)), abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
  · rcases preBlockSet_one_bounds ha, preBlockSet_two_bounds hc with ⟨⟨_, _, _, _⟩, _, _, _, _⟩
    clear ha hc; exact ⟨le_abs.mpr (Or.inl (by nlinarith)), abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩
  · rcases preBlockSet_two_bounds ha, preBlockSet_zero_bounds hc with ⟨⟨_, _, _, _⟩, _, _, _, _⟩
    clear ha hc; exact ⟨le_abs.mpr (Or.inl (by linarith)), abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · rcases preBlockSet_two_bounds ha, preBlockSet_one_bounds hc with ⟨⟨_, _, _, _⟩, _, _, _, _⟩
    clear ha hc; exact ⟨le_abs.mpr (Or.inr (by linarith)), abs_le.mpr ⟨by linarith, by linarith⟩⟩

private lemma cross2D_ne_zero_of_two_in_block {n : ℕ} {i j : Fin 3} (hij : i ≠ j)
    {a b c : Pt} (ha : a ∈ preBlockSet n i) (hb : b ∈ preBlockSet n i) (hab : a ≠ b)
    (hc : c ∈ preBlockSet n j) : cross2D a b c ≠ 0 := by
  let S := flatSet (blockSize n i)
  obtain ⟨p, hp, rfl⟩ := mem_preBlockSet_iff.mp ha; obtain ⟨q, hq, rfl⟩ := mem_preBlockSet_iff.mp hb
  have hpq0 : q 0 ≠ p 0 := fun heq ↦
    hab (congrArg _ (injOn_coord0_flatSet (blockSize n i) hp hq heq.symm))
  let dx : ℝ := rayScale S * (q 0 - p 0); let dy : ℝ := rayScale S * thinScale S * (q 1 - p 1)
  have hdx_pos : 0 < |dx| := abs_pos.mpr (mul_ne_zero (rayScale_pos S).ne' (sub_ne_zero.mpr hpq0))
  have hdy_le : |dy| ≤ (1 / 100) * |dx| := abs_rayScale_thinScale_sub_le hp hq hpq0
  let M : ℝ := rayDir i 0 * (c 1 - (rayBlockEquiv S i p) 1) -
    rayDir i 1 * (c 0 - (rayBlockEquiv S i p) 0)
  let E : ℝ := rayNormal i 0 * (c 1 - (rayBlockEquiv S i p) 1) -
    rayNormal i 1 * (c 0 - (rayBlockEquiv S i p) 0)
  obtain ⟨hM, hE⟩ := rayDir_cross_bounds hij ha hc
  have hcross : cross2D (rayBlockEquiv S i p) (rayBlockEquiv S i q) c = dx * M + dy * E := by
    simp only [cross2D, M, E, dx, dy, rayBlockEquiv_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]; ring
  rw [hcross]; intro hzero
  have h1 : |dx| * |M| = |dy| * |E| := by
    rw [← abs_mul, ← abs_mul, show dx * M = -(dy * E) by linarith, abs_neg]
  have h2 := le_mul_of_one_le_right hdx_pos.le hM
  have h3 := mul_le_mul hdy_le hE (abs_nonneg _) (by positivity)
  linarith

/-- For every `n : ℕ`, the recursive configuration `flatSet n` is in general position in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem isInGeneralPositionSet_flatSet (n : ℕ) :
    EuclideanSpace.IsInGeneralPositionSet (flatSet n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases lt_or_ge n 4 with hn4 | hn4
    · refine isInGeneralPositionSet_fin_two_of_det_ne_zero fun a ha b hb c hc hab hac hbc ↦ ?_
      interval_cases n
      · simp at ha
      · rw [flatSet_one] at ha hb; simp_all
      · rw [flatSet_two] at ha hb hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
          first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
      · rw [flatSet_three] at ha hb hc
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
          rcases hc with rfl | rfl | rfl <;>
          first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc |
            norm_num [cross2D]
    · rw [flatSet_eq_map_preFlatSet hn4, EuclideanSpace.isInGeneralPositionSet_map_affineEquiv_iff]
      refine isInGeneralPositionSet_fin_two_of_det_ne_zero fun a ha b hb c hc hab hac hbc ↦ ?_
      simp only [preFlatSet, Finset.mem_biUnion, Finset.mem_univ, true_and] at ha hb hc
      obtain ⟨ia, ha⟩ := ha; obtain ⟨ib, hb⟩ := hb; obtain ⟨ic, hc⟩ := hc
      by_cases hab_i : ia = ib
      · subst hab_i; by_cases hbc_i : ia = ic
        · subst hbc_i; exact cross2D_ne_zero_of_isInGeneralPositionSet
            ((EuclideanSpace.isInGeneralPositionSet_map_affineEquiv_iff _ _).mpr
              (ih _ (blockSize_lt hn4 ia))) ha hb hc hab hac hbc
        · exact cross2D_ne_zero_of_two_in_block hbc_i ha hb hab hc
      · by_cases hac_i : ia = ic
        · subst hac_i; rw [← neg_ne_zero, ← cross2D_swap23]
          exact cross2D_ne_zero_of_two_in_block hab_i ha hc hac hb
        · by_cases hbc_i : ib = ic
          · subst hbc_i; rw [← cross2D_cycle a b c]
            exact cross2D_ne_zero_of_two_in_block (Ne.symm hab_i) hb hc hbc ha
          · fin_cases ia <;> fin_cases ib <;> fin_cases ic <;> simp at hab_i hac_i hbc_i <;>
              simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at ha hb hc
            · exact cross2D_ne_zero_of_three_blocks ha hb hc
            · rw [← neg_ne_zero, ← cross2D_swap23]; exact cross2D_ne_zero_of_three_blocks ha hc hb
            · rw [← neg_ne_zero, ← cross2D_swap12]; exact cross2D_ne_zero_of_three_blocks hb ha hc
            · rw [cross2D_cycle c a b]; exact cross2D_ne_zero_of_three_blocks hc ha hb
            · rw [← cross2D_cycle a b c]; exact cross2D_ne_zero_of_three_blocks hb hc ha
            · rw [← cross2D_cycle a b c, ← neg_ne_zero, ← cross2D_swap12]
              exact cross2D_ne_zero_of_three_blocks hc hb ha

/-- Every left truncation `leftTrunc n a` is in general position in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isInGeneralPositionSet_leftTrunc (n a : ℕ) :
    EuclideanSpace.IsInGeneralPositionSet (leftTrunc n a) :=
  (isInGeneralPositionSet_flatSet n).subset (leftTrunc_subset n a)
/-- Every right truncation `rightTrunc n a` is in general position in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isInGeneralPositionSet_rightTrunc (n a : ℕ) :
    EuclideanSpace.IsInGeneralPositionSet (rightTrunc n a) :=
  (isInGeneralPositionSet_flatSet n).subset (rightTrunc_subset n a)

/-! ### 2. Outer-to-inner block ordering $v_1^{(i)}, \dots, v_{n_i}^{(i)}$ -/

/-- Outer-to-inner enumeration $v_1^{(i)}, \dots, v_{n_i}^{(i)}$ of `blockSet n i`. -/
noncomputable def blockOuterList (n : ℕ) (i : Fin 3) : List Pt :=
  ((flatOrderedList (blockSize n i)).reverse).map (blockAffineEquiv n i)
theorem blockOuterList_def (n : ℕ) (i : Fin 3) :
    blockOuterList n i =
      ((flatOrderedList (blockSize n i)).reverse).map (blockAffineEquiv n i) := by
  rfl
/-- `blockOuterList n i` is duplicate-free. -/
theorem blockOuterList_nodup (n : ℕ) (i : Fin 3) : (blockOuterList n i).Nodup := by
  rw [blockOuterList_def]
  exact (List.nodup_map_iff (blockAffineEquiv n i).injective).mpr
    (List.nodup_reverse.mpr (flatOrderedList_nodup (blockSize n i)))
@[simp] theorem length_blockOuterList (n : ℕ) (i : Fin 3) :
    (blockOuterList n i).length = blockSize n i := by simp [blockOuterList_def]
@[simp] theorem mem_blockOuterList_iff {n : ℕ} {i : Fin 3} {v : Pt} :
    v ∈ blockOuterList n i ↔ v ∈ blockSet n i := by
  rw [blockOuterList_def, List.mem_map, mem_blockSet_iff]
  simp only [List.mem_reverse, mem_flatOrderedList_iff]
@[simp] theorem toFinset_blockOuterList [DecidableEq Pt] (n : ℕ) (i : Fin 3) :
    (blockOuterList n i).toFinset = blockSet n i := by ext v; simp

private lemma norm_sq_pt (v : Pt) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
    Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma norm_lt_iff_norm_sq_lt {u v : Pt} : ‖u‖ < ‖v‖ ↔ ‖u‖ ^ 2 < ‖v‖ ^ 2 := by
  rw [sq_lt_sq, abs_of_nonneg (norm_nonneg u), abs_of_nonneg (norm_nonneg v)]
private lemma rayDir_orthonormal (i : Fin 3) :
    rayDir i 0 ^ 2 + rayDir i 1 ^ 2 = 1 ∧ rayNormal i 0 ^ 2 + rayNormal i 1 ^ 2 = 1 ∧
      rayDir i 0 * rayNormal i 0 + rayDir i 1 * rayNormal i 1 = 0 := by
  have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  fin_cases i
  · simp only [Fin.zero_eta, rayDir_zero, rayNormal_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one]; exact ⟨by nlinarith, by nlinarith, by ring⟩
  · simp only [Fin.mk_one, rayDir_one, rayNormal_one, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact ⟨by nlinarith, by nlinarith, by ring⟩
  · simp

/-- Along ray `i`, `rayBlockEquiv` strictly increases Euclidean norm with first coordinate. -/
theorem rayBlockEquiv_norm_lt {n : ℕ} {i : Fin 3} {p q : Pt}
    (hp : p ∈ flatSet (blockSize n i)) (hq : q ∈ flatSet (blockSize n i)) (hpq : p 0 < q 0) :
    ‖rayBlockEquiv (flatSet (blockSize n i)) i p‖ <
      ‖rayBlockEquiv (flatSet (blockSize n i)) i q‖ := by
  let S := flatSet (blockSize n i); rw [norm_lt_iff_norm_sq_lt, norm_sq_pt, norm_sq_pt]
  obtain ⟨hd, hn_sq, hdn⟩ := rayDir_orthonormal i
  have hnorm_eq : ∀ x : Pt, (rayBlockEquiv S i x) 0 ^ 2 + (rayBlockEquiv S i x) 1 ^ 2 =
      (anchorDist i + rayScale S * x 0) ^ 2 + (rayScale S * thinScale S * x 1) ^ 2 := fun x ↦ by
    simp only [rayBlockEquiv_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (anchorDist i + rayScale S * x 0) ^ 2 * hd +
      (rayScale S * thinScale S * x 1) ^ 2 * hn_sq +
      2 * (anchorDist i + rayScale S * x 0) * (rayScale S * thinScale S * x 1) * hdn
  rw [hnorm_eq p, hnorm_eq q]
  have hanc : (2 : ℝ) ≤ anchorDist i := by fin_cases i <;> simp; norm_num
  have hp0 := abs_le.mp (abs_rayScale_mul_le hp 0); have hq0 := abs_le.mp (abs_rayScale_mul_le hq 0)
  have hp1 := abs_le.mp (abs_rayScale_thinScale_mul_le hp)
  have hq1 := abs_le.mp (abs_rayScale_thinScale_mul_le hq)
  have hpos : 0 < rayScale S * (q 0 - p 0) := mul_pos (rayScale_pos S) (sub_pos.mpr hpq)
  have hdy : |rayScale S * thinScale S * (q 1 - p 1)| ≤
      (1 / 100) * (rayScale S * (q 0 - p 0)) := by
    rw [← abs_of_pos hpos]; exact abs_rayScale_thinScale_sub_le hp hq hpq.ne'
  have hprod : |(rayScale S * thinScale S * (q 1 - p 1)) *
      (rayScale S * thinScale S * (q 1 + p 1))| ≤
      ((1 / 100) * (rayScale S * (q 0 - p 0))) * (2 / 10000) := by
    rw [abs_mul]
    exact mul_le_mul hdy (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _) (by positivity)
  have hmain : (rayScale S * (q 0 - p 0)) * (398 / 100) ≤
      (rayScale S * (q 0 - p 0)) * (2 * anchorDist i + rayScale S * q 0 + rayScale S * p 0) :=
    mul_le_mul_of_nonneg_left (by linarith) hpos.le
  nlinarith [(abs_le.mp hprod).1]

private lemma sq_lt_sq_of_flat {x0 x1 y0 y1 d : ℝ} (hd : 0 < d)
    (hx : (9 / 10) * d ≤ y0 ^ 2 - x0 ^ 2) (hyd : |y1 - x1| ≤ (2 / 100) * d)
    (hys : |y1 + x1| ≤ 1 / 10) : x0 ^ 2 + x1 ^ 2 < y0 ^ 2 + y1 ^ 2 := by
  have hy_sq : |y1 ^ 2 - x1 ^ 2| ≤ ((2 / 100) * d) * (1 / 10) := by
    rw [show y1 ^ 2 - x1 ^ 2 = (y1 - x1) * (y1 + x1) by ring, abs_mul]
    exact mul_le_mul hyd hys (abs_nonneg _) (by positivity)
  linarith [(abs_le.mp hy_sq).1]

/-- After global flattening, `blockAffineEquiv n i` strictly increases Euclidean norm with first
coordinate on `flatSet (blockSize n i)`. -/
theorem blockAffineEquiv_norm_lt {n : ℕ} {i : Fin 3} {p q : Pt}
    (hp : p ∈ flatSet (blockSize n i)) (hq : q ∈ flatSet (blockSize n i)) (hpq : p 0 < q 0) :
    ‖blockAffineEquiv n i p‖ < ‖blockAffineEquiv n i q‖ := by
  rw [norm_lt_iff_norm_sq_lt, norm_sq_pt, norm_sq_pt]
  have hp_pre : rayBlockEquiv (flatSet (blockSize n i)) i p ∈ preBlockSet n i :=
    mem_preBlockSet_iff.mpr ⟨p, hp, rfl⟩
  have hq_pre : rayBlockEquiv (flatSet (blockSize n i)) i q ∈ preBlockSet n i :=
    mem_preBlockSet_iff.mpr ⟨q, hq, rfl⟩
  have hpos : 0 < rayScale (flatSet (blockSize n i)) * (q 0 - p 0) :=
    mul_pos (rayScale_pos _) (sub_pos.mpr hpq)
  have hdy : |rayScale (flatSet (blockSize n i)) * thinScale (flatSet (blockSize n i)) *
      (q 1 - p 1)| ≤ (1 / 100) * (rayScale (flatSet (blockSize n i)) * (q 0 - p 0)) := by
    rw [← abs_of_pos hpos]; exact abs_rayScale_thinScale_sub_le hp hq hpq.ne'
  obtain ⟨hdyl, hdyu⟩ := abs_le.mp hdy; obtain ⟨hs1, hs2⟩ := sqrt_three_bounds
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hp hq hp_pre hq_pre hpos hdyl hdyu ⊢
  · let S := flatSet (blockSize n 0)
    rcases preBlockSet_zero_bounds hp_pre, preBlockSet_zero_bounds hq_pre with
      ⟨⟨_, _, _, _⟩, _, _, _, _⟩; clear hp hq hp_pre hq_pre hdy
    have hdx : (rayBlockEquiv S 0 q) 0 - (rayBlockEquiv S 0 p) 0 ≤
        -(48 / 100) * (rayScale S * (q 0 - p 0)) := by
      simp only [S, rayBlockEquiv_apply, anchorDist_zero, rayDir_zero, rayNormal_zero,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; nlinarith
    refine sq_lt_sq_of_flat hpos (by simp only [blockAffineEquiv_apply_zero, S] at hdx ⊢; nlinarith)
      ?_ (by simp only [blockAffineEquiv_apply_one]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
    simp only [blockAffineEquiv_apply_one, rayBlockEquiv_apply, anchorDist_zero, rayDir_zero,
      rayNormal_zero, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero]; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · let S := flatSet (blockSize n 1)
    rcases preBlockSet_one_bounds hp_pre, preBlockSet_one_bounds hq_pre with
      ⟨⟨_, _, _, _⟩, _, _, _, _⟩; clear hp hq hp_pre hq_pre hdy
    have hdx : (rayBlockEquiv S 1 q) 0 - (rayBlockEquiv S 1 p) 0 ≤
        -(48 / 100) * (rayScale S * (q 0 - p 0)) := by
      simp only [S, rayBlockEquiv_apply, anchorDist_one, rayDir_one, rayNormal_one,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; nlinarith
    refine sq_lt_sq_of_flat hpos (by simp only [blockAffineEquiv_apply_zero, S] at hdx ⊢; nlinarith)
      ?_ (by simp only [blockAffineEquiv_apply_one]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
    simp only [blockAffineEquiv_apply_one, rayBlockEquiv_apply, anchorDist_one, rayDir_one,
      rayNormal_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero]; exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  · let S := flatSet (blockSize n 2)
    rcases preBlockSet_two_bounds hp_pre, preBlockSet_two_bounds hq_pre with
      ⟨⟨_, _, _, _⟩, _, _, _, _⟩; clear hp hq hp_pre hq_pre hdy
    have hdx : (rayBlockEquiv S 2 q) 0 - (rayBlockEquiv S 2 p) 0 = rayScale S * (q 0 - p 0) := by
      simp only [S, rayBlockEquiv_apply, anchorDist_two, rayDir_two, rayNormal_two,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero]; ring
    refine sq_lt_sq_of_flat hpos (by simp only [blockAffineEquiv_apply_zero, S] at hdx ⊢; nlinarith)
      ?_ (by simp only [blockAffineEquiv_apply_one]; exact abs_le.mpr ⟨by linarith, by linarith⟩)
    simp only [blockAffineEquiv_apply_one, rayBlockEquiv_apply, anchorDist_two, rayDir_two,
      rayNormal_two, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_one,
      Matrix.cons_val_zero]; exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Euclidean norms strictly decrease along `blockOuterList n i`. -/
theorem pairwise_norm_gt_blockOuterList (n : ℕ) (i : Fin 3) :
    (blockOuterList n i).Pairwise (fun u v ↦ ‖v‖ < ‖u‖) := by
  rw [blockOuterList_def, List.pairwise_map, List.pairwise_reverse]
  have hpw := pairwise_coord0_lt_flatOrderedList (blockSize n i)
  rw [List.pairwise_iff_forall_sublist] at hpw ⊢; intro q p hsub
  exact blockAffineEquiv_norm_lt (mem_flatOrderedList_iff.mp (hsub.subset (by simp)))
    (mem_flatOrderedList_iff.mp (hsub.subset (by simp))) (hpw hsub)

/-- Subset of `blockSet n i` obtained by deleting its `k` outermost points. -/
noncomputable def blockOuterTrunc (n : ℕ) (i : Fin 3) (k : ℕ) : Finset Pt :=
  (rightTrunc (blockSize n i) k).map (blockAffineEquiv n i).toEquiv.toEmbedding
theorem blockOuterTrunc_def (n : ℕ) (i : Fin 3) (k : ℕ) :
    blockOuterTrunc n i k =
      (rightTrunc (blockSize n i) k).map (blockAffineEquiv n i).toEquiv.toEmbedding := by rfl
@[simp] theorem blockOuterTrunc_zero (n : ℕ) (i : Fin 3) :
    blockOuterTrunc n i 0 = blockSet n i := by
  rw [blockOuterTrunc_def, rightTrunc_zero, ← blockSet_def]
/-- Whenever `blockSize n i ≤ k`, all points of `blockSet n i` have been deleted. -/
theorem blockOuterTrunc_eq_of_le {n : ℕ} {i : Fin 3} {k : ℕ} (hk : blockSize n i ≤ k) :
    blockOuterTrunc n i k = ∅ := by
  apply Finset.card_eq_zero.mp; rw [blockOuterTrunc_def, Finset.card_map, card_rightTrunc]; omega
@[simp] theorem blockOuterTrunc_self (n : ℕ) (i : Fin 3) :
    blockOuterTrunc n i (blockSize n i) = ∅ := blockOuterTrunc_eq_of_le le_rfl
/-- Every outer truncation `blockOuterTrunc n i k` is contained in `blockSet n i`. -/
theorem blockOuterTrunc_subset_blockSet (n : ℕ) (i : Fin 3) (k : ℕ) :
    blockOuterTrunc n i k ⊆ blockSet n i := by
  rw [blockOuterTrunc_def, blockSet_def]
  exact Finset.map_subset_map.mpr (rightTrunc_subset (blockSize n i) k)
@[simp] theorem card_blockOuterTrunc (n : ℕ) (i : Fin 3) (k : ℕ) :
    (blockOuterTrunc n i k).card = blockSize n i - k := by
  rw [blockOuterTrunc_def, Finset.card_map, card_rightTrunc]
private lemma mem_rightTrunc_iff (m k : ℕ) (p : Pt) :
    p ∈ rightTrunc m k ↔ p ∈ (flatOrderedList m).reverse.drop k := by
  classical rw [rightTrunc_def, List.mem_toFinset]
/-- Dropping the first `k` elements of `blockOuterList n i` yields `blockOuterTrunc n i k`. -/
theorem toFinset_drop_blockOuterList [DecidableEq Pt] (n : ℕ) (i : Fin 3) (k : ℕ) :
    ((blockOuterList n i).drop k).toFinset = blockOuterTrunc n i k := by
  ext v; rw [List.mem_toFinset, blockOuterList_def, ← List.map_drop, List.mem_map,
    blockOuterTrunc_def, Finset.mem_map]
  simp only [Equiv.toEmbedding_apply, AffineEquiv.coe_toEquiv, mem_rightTrunc_iff]
/-- Peeling number bound `peelingNumber (blockOuterTrunc n i k) ≤ truncPeelingMax`. -/
theorem peelingNumber_blockOuterTrunc_le (n : ℕ) (i : Fin 3) (k : ℕ) :
    Convex.peelingNumber (blockOuterTrunc n i k) ≤ truncPeelingMax (blockSize n i) k := by
  rw [blockOuterTrunc_def, Convex.peelingNumber_map_affineEquiv]
  exact peelingNumber_rightTrunc_le_truncPeelingMax (blockSize n i) k

/-! ### 3. Property (P1) and one-step outer peeling transition -/

private lemma norm_ne_of_mem_blockSet {n : ℕ} {i : Fin 3} {u v : Pt}
    (hu : u ∈ blockSet n i) (hv : v ∈ blockSet n i) (huv : u ≠ v) : ‖u‖ ≠ ‖v‖ := by
  obtain ⟨p, hp, rfl⟩ := mem_blockSet_iff.mp hu; obtain ⟨q, hq, rfl⟩ := mem_blockSet_iff.mp hv
  have hpq0 : p 0 ≠ q 0 := fun heq ↦
    huv (congrArg _ (injOn_coord0_flatSet (blockSize n i) hp hq heq))
  rcases lt_or_gt_of_ne hpq0 with hlt | hgt
  exacts [(blockAffineEquiv_norm_lt hp hq hlt).ne, (blockAffineEquiv_norm_lt hq hp hgt).ne']

/-- Every nonempty surviving subset `Q ∩ blockSet n i` has a unique Euclidean-norm maximizer. -/
theorem existsUnique_norm_gt_inter_blockSet {n : ℕ} {i : Fin 3} {Q : Finset Pt}
    (h : (Q ∩ blockSet n i).Nonempty) :
    ∃! a, a ∈ Q ∩ blockSet n i ∧ ∀ v ∈ Q ∩ blockSet n i, v ≠ a → ‖v‖ < ‖a‖ := by
  obtain ⟨a, ha_mem, ha_max⟩ := Finset.exists_max_image (Q ∩ blockSet n i) (fun v : Pt ↦ ‖v‖) h
  refine ⟨a, ⟨ha_mem, fun v hv hne ↦ lt_of_le_of_ne (ha_max v hv)
    (norm_ne_of_mem_blockSet (Finset.mem_of_mem_inter_right hv)
      (Finset.mem_of_mem_inter_right ha_mem) hne)⟩, ?_⟩
  rintro b ⟨hb_mem, hb_strict⟩; by_contra hba
  exact lt_asymm (hb_strict a ha_mem (Ne.symm hba)) (lt_of_le_of_ne (ha_max b hb_mem)
    (norm_ne_of_mem_blockSet (Finset.mem_of_mem_inter_right hb_mem)
      (Finset.mem_of_mem_inter_right ha_mem) hba))

/-- Current outermost point of an active block `Q ∩ blockSet n i`. -/
noncomputable def currentOutermost {n : ℕ} {i : Fin 3} {Q : Finset Pt}
    (h : (Q ∩ blockSet n i).Nonempty) : Pt := (existsUnique_norm_gt_inter_blockSet h).choose
theorem currentOutermost_def {n : ℕ} {i : Fin 3} {Q : Finset Pt}
    (h : (Q ∩ blockSet n i).Nonempty) :
    currentOutermost h = (existsUnique_norm_gt_inter_blockSet h).choose := by rfl
/-- `currentOutermost h` belongs to `Q ∩ blockSet n i`. -/
theorem currentOutermost_mem {n : ℕ} {i : Fin 3} {Q : Finset Pt}
    (h : (Q ∩ blockSet n i).Nonempty) : currentOutermost h ∈ Q ∩ blockSet n i :=
  (existsUnique_norm_gt_inter_blockSet h).choose_spec.1.1
/-- Other points in `Q ∩ blockSet n i` have strictly smaller norm than `currentOutermost h`. -/
theorem norm_lt_currentOutermost {n : ℕ} {i : Fin 3} {Q : Finset Pt}
    (h : (Q ∩ blockSet n i).Nonempty) :
    ∀ v ∈ Q ∩ blockSet n i, v ≠ currentOutermost h → ‖v‖ < ‖currentOutermost h‖ :=
  (existsUnique_norm_gt_inter_blockSet h).choose_spec.1.2
/-- Uniqueness characterization of `currentOutermost h`. -/
theorem eq_currentOutermost_iff {n : ℕ} {i : Fin 3} {Q : Finset Pt}
    (h : (Q ∩ blockSet n i).Nonempty) {a : Pt} :
    a = currentOutermost h ↔
      a ∈ Q ∩ blockSet n i ∧ ∀ v ∈ Q ∩ blockSet n i, v ≠ a → ‖v‖ < ‖a‖ :=
  ⟨fun ha ↦ ha ▸ ⟨currentOutermost_mem h, norm_lt_currentOutermost h⟩,
    (existsUnique_norm_gt_inter_blockSet h).choose_spec.2 a⟩

private lemma cross2D_barycentric_sum (a b c z : Pt) :
    cross2D z b c + cross2D a z c + cross2D a b z = cross2D a b c := by simp only [cross2D]; ring
private lemma cross2D_barycentric_coord0 (a b c z : Pt) :
    cross2D z b c * a 0 + cross2D a z c * b 0 + cross2D a b z * c 0 =
      cross2D a b c * z 0 := by
  simp only [cross2D]; ring
private lemma cross2D_barycentric_coord1 (a b c z : Pt) :
    cross2D z b c * a 1 + cross2D a z c * b 1 + cross2D a b z * c 1 =
      cross2D a b c * z 1 := by
  simp only [cross2D]; ring

private lemma flattenEquiv_mem_convexHull_of_cross2D_nonneg {a b c z : Pt}
    (hpos : 0 < cross2D a b c) (h0 : 0 ≤ cross2D z b c) (h1 : 0 ≤ cross2D a z c)
    (h2 : 0 ≤ cross2D a b z) : flattenEquiv z ∈
      convexHull ℝ ({flattenEquiv a, flattenEquiv b, flattenEquiv c} : Set Pt) := by
  let Δ := cross2D a b c
  let w : Fin 3 → ℝ := fin3Select (cross2D z b c / Δ) (cross2D a z c / Δ) (cross2D a b z / Δ)
  let u : Fin 3 → Pt := fin3Select (flattenEquiv a) (flattenEquiv b) (flattenEquiv c)
  have hw_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w k := fun k _ ↦ by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, w, fin3Select_zero,
      fin3Select_one, fin3Select_two] <;> positivity
  have hw_sum : ∑ k : Fin 3, w k = 1 := by
    rw [Fin.sum_univ_three]; dsimp only [w, fin3Select_zero, fin3Select_one, fin3Select_two]
    rw [← add_div, ← add_div, cross2D_barycentric_sum, div_self hpos.ne']
  have hu_mem : ∀ k ∈ (Finset.univ : Finset (Fin 3)),
      u k ∈ convexHull ℝ ({flattenEquiv a, flattenEquiv b, flattenEquiv c} : Set Pt) :=
    fun k _ ↦ subset_convexHull ℝ _ (by fin_cases k <;> simp [u])
  have hmem := (convex_convexHull ℝ _).sum_mem hw_nonneg hw_sum hu_mem
  have heq : ∑ k : Fin 3, w k • u k = flattenEquiv z := by
    have hΔ : Δ ≠ 0 := hpos.ne'; ext m; fin_cases m <;> rw [Fin.sum_univ_three]
    · simp only [Fin.zero_eta, w, u, fin3Select_zero, fin3Select_one, fin3Select_two,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, flattenEquiv_apply_zero,
        div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ]
      linear_combination cross2D_barycentric_coord0 a b c z
    · simp only [Fin.mk_one, w, u, fin3Select_zero, fin3Select_one, fin3Select_two,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, flattenEquiv_apply_one,
        div_mul_eq_mul_div, ← add_div, div_eq_iff hΔ]
      linear_combination (1 / 100 : ℝ) * cross2D_barycentric_coord1 a b c z
  rwa [heq] at hmem

private lemma inner_ray_cross2D_nonneg {n : ℕ} {i : Fin 3} {A0 A1 A2 z : Pt}
    (hA0 : A0 ∈ preBlockSet n 0) (hA1 : A1 ∈ preBlockSet n 1) (hA2 : A2 ∈ preBlockSet n 2)
    {c d : ℝ} (cp : 0 < c) (cl : c ≤ 1 / 50) (hd_le : |d| ≤ (1 / 100) * c)
    (hz0 : z 0 = (fin3Select A0 A1 A2 i) 0 - c * rayDir i 0 - d * rayNormal i 0)
    (hz1 : z 1 = (fin3Select A0 A1 A2 i) 1 - c * rayDir i 1 - d * rayNormal i 1) :
    0 ≤ cross2D z A1 A2 ∧ 0 ≤ cross2D A0 z A2 ∧ 0 ≤ cross2D A0 A1 z := by
  have hΔ : 15 < cross2D A0 A1 A2 := cross2D_gt_fifteen_of_three_blocks hA0 hA1 hA2
  have hsum := cross2D_barycentric_sum A0 A1 A2 z; obtain ⟨s1, s2⟩ := sqrt_three_bounds
  obtain ⟨a0, a1, a2, a3⟩ := preBlockSet_zero_bounds hA0
  obtain ⟨b0, b1, b2, b3⟩ := preBlockSet_one_bounds hA1
  obtain ⟨c0, c1, c2, c3⟩ := preBlockSet_two_bounds hA2
  clear hA0 hA1 hA2; obtain ⟨dl, du⟩ := abs_le.mp hd_le; clear hd_le
  fin_cases i
  · simp only [Fin.zero_eta, fin3Select_zero, rayDir_zero, rayNormal_zero, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hz0 hz1
    have u0 : (48 / 100) * c ≤ z 0 - A0 0 := by nlinarith only [hz0, dl, du, s1, s2, cp]
    have u1 : z 0 - A0 0 ≤ (52 / 100) * c := by nlinarith only [hz0, dl, du, s1, s2, cp]
    have u2 : -(88 / 100) * c ≤ z 1 - A0 1 := by nlinarith only [hz1, dl, du, s1, s2, cp]
    have u3 : z 1 - A0 1 ≤ -(85 / 100) * c := by nlinarith only [hz1, dl, du, s1, s2, cp]
    have h1 : 0 ≤ cross2D A0 z A2 ∧ cross2D A0 z A2 ≤ 1 := by
      simp only [cross2D]; constructor <;>
        nlinarith only [u0, u1, u2, u3, a0, a1, a2, a3, c0, c1, c2, c3, cp, cl]
    have h2 : 0 ≤ cross2D A0 A1 z ∧ cross2D A0 A1 z ≤ 1 := by
      simp only [cross2D]; constructor <;>
        nlinarith only [u0, u1, u2, u3, a0, a1, a2, a3, b0, b1, b2, b3, cp, cl]
    exact ⟨by linarith, h1.1, h2.1⟩
  · simp only [Fin.mk_one, fin3Select_one, rayDir_one, rayNormal_one, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hz0 hz1
    have u0 : (48 / 100) * c ≤ z 0 - A1 0 := by nlinarith only [hz0, dl, du, s1, s2, cp]
    have u1 : z 0 - A1 0 ≤ (52 / 100) * c := by nlinarith only [hz0, dl, du, s1, s2, cp]
    have u2 : (85 / 100) * c ≤ z 1 - A1 1 := by nlinarith only [hz1, dl, du, s1, s2, cp]
    have u3 : z 1 - A1 1 ≤ (88 / 100) * c := by nlinarith only [hz1, dl, du, s1, s2, cp]
    have h0 : 0 ≤ cross2D z A1 A2 ∧ cross2D z A1 A2 ≤ 1 := by
      rw [cross2D_swap12 A1 z A2]; simp only [cross2D]; constructor <;>
        nlinarith only [u0, u1, u2, u3, b0, b1, b2, b3, c0, c1, c2, c3, cp, cl]
    have h2 : 0 ≤ cross2D A0 A1 z ∧ cross2D A0 A1 z ≤ 1 := by
      rw [← cross2D_cycle A0 A1 z]; simp only [cross2D]; constructor <;>
        nlinarith only [u0, u1, u2, u3, a0, a1, a2, a3, b0, b1, b2, b3, cp, cl]
    exact ⟨h0.1, by linarith, h2.1⟩
  · simp only [Fin.reduceFinMk, fin3Select_two, rayDir_two, rayNormal_two, Matrix.cons_val_zero,
      Matrix.cons_val_one] at hz0 hz1
    have h0 : 0 ≤ cross2D z A1 A2 ∧ cross2D z A1 A2 ≤ 1 := by
      rw [cross2D_cycle A2 z A1]; simp only [cross2D]; constructor <;>
        nlinarith only [hz0, hz1, dl, du, b0, b1, b2, b3, c0, c1, c2, c3, cp, cl]
    have h1 : 0 ≤ cross2D A0 z A2 ∧ cross2D A0 z A2 ≤ 1 := by
      rw [← cross2D_cycle A0 z A2, cross2D_swap12 A2 z A0]; simp only [cross2D]; constructor <;>
        nlinarith only [hz0, hz1, dl, du, a0, a1, a2, a3, c0, c1, c2, c3, cp, cl]
    exact ⟨h0.1, h1.1, by linarith⟩

/-- **Property `(P1)`**: Whenever `4 ≤ n` and `Q ⊆ flatSet n` meets all three blocks
`blockSet n 0`, `blockSet n 1`, `blockSet n 2`, the extreme points of `convexHull ℝ Q` are
`currentOutermost h0`, `currentOutermost h1`, `currentOutermost h2`. -/
theorem extremePoints_convexHull_of_three_active_blocks {n : ℕ} (hn : 4 ≤ n)
    {Q : Finset Pt} (hQ : Q ⊆ flatSet n) (h0 : (Q ∩ blockSet n 0).Nonempty)
    (h1 : (Q ∩ blockSet n 1).Nonempty) (h2 : (Q ∩ blockSet n 2).Nonempty) :
    (convexHull ℝ (Q : Set Pt)).extremePoints ℝ =
      {currentOutermost h0, currentOutermost h1, currentOutermost h2} := by
  let u := fin3Select (currentOutermost h0) (currentOutermost h1) (currentOutermost h2)
  have hu_b : ∀ i, u i ∈ blockSet n i := fun i ↦ Finset.mem_of_mem_inter_right
    (by fin_cases i; exacts [currentOutermost_mem h0,
      currentOutermost_mem h1, currentOutermost_mem h2])
  let p : Fin 3 → Pt := fun i ↦ (mem_blockSet_iff.mp (hu_b i)).choose
  have hp : ∀ i, p i ∈ flatSet (blockSize n i) := fun i ↦
    (mem_blockSet_iff.mp (hu_b i)).choose_spec.1
  have hu_eq : ∀ i, blockAffineEquiv n i (p i) = u i := fun i ↦
    (mem_blockSet_iff.mp (hu_b i)).choose_spec.2
  let A : Fin 3 → Pt := fun i ↦ rayBlockEquiv (flatSet (blockSize n i)) i (p i)
  have hA : ∀ i, A i ∈ preBlockSet n i := fun i ↦ mem_preBlockSet_iff.mpr ⟨p i, hp i, rfl⟩
  have hf : ∀ i, flattenEquiv (A i) = u i := fun i ↦ by rw [← hu_eq i, blockAffineEquiv_def]; rfl
  let T : Finset Pt := {currentOutermost h0, currentOutermost h1, currentOutermost h2}
  have hT_coe : (T : Set Pt) = {currentOutermost h0, currentOutermost h1, currentOutermost h2} := by
    simp [T]
  have hQ_sub : (Q : Set Pt) ⊆ convexHull ℝ (T : Set Pt) := by
    rw [hT_coe]; intro x hx; have hx_flat : x ∈ flatSet n := hQ hx
    rw [flatSet_of_four_le hn, Finset.mem_biUnion] at hx_flat; obtain ⟨i, -, hxi⟩ := hx_flat
    by_cases hxeq : x = u i
    · exact subset_convexHull ℝ _ (by fin_cases i <;> simp [hxeq, u])
    · have hx_inter : x ∈ Q ∩ blockSet n i := Finset.mem_inter.mpr ⟨hx, hxi⟩
      have hnorm_lt : ‖x‖ < ‖u i‖ := by
        fin_cases i; exacts [norm_lt_currentOutermost h0 x hx_inter hxeq,
          norm_lt_currentOutermost h1 x hx_inter hxeq, norm_lt_currentOutermost h2 x hx_inter hxeq]
      obtain ⟨q, hq, rfl⟩ := mem_blockSet_iff.mp hxi
      have hq_lt : q 0 < (p i) 0 := by
        have hne0 : q 0 ≠ (p i) 0 := fun heq ↦
          hxeq ((injOn_coord0_flatSet (blockSize n i) hq (hp i) heq) ▸ hu_eq i)
        rcases lt_or_gt_of_ne hne0 with hlt | hgt
        exacts [hlt,
          absurd (hu_eq i ▸ blockAffineEquiv_norm_lt (hp i) hq hgt) (not_lt.mpr hnorm_lt.le)]
      let S := flatSet (blockSize n i); let z := rayBlockEquiv S i q
      let c := rayScale S * ((p i) 0 - q 0); let d := rayScale S * thinScale S * ((p i) 1 - q 1)
      have hc_pos : 0 < c := mul_pos (rayScale_pos S) (sub_pos.mpr hq_lt)
      have hc_le : c ≤ 1 / 50 := by
        linarith [(abs_lt.mp (abs_rayScale_mul_lt (hp i) 0)).2,
          (abs_lt.mp (abs_rayScale_mul_lt hq 0)).1,
          show c = rayScale S * (p i) 0 - rayScale S * q 0 by ring]
      have hd_le : |d| ≤ (1 / 100) * c := by
        rw [← abs_of_pos hc_pos]; exact abs_rayScale_thinScale_sub_le hq (hp i) hq_lt.ne'
      have hAi : fin3Select (A 0) (A 1) (A 2) i = A i := by fin_cases i <;> rfl
      have hz_coord : ∀ m : Fin 2,
          z m = (fin3Select (A 0) (A 1) (A 2) i) m - c * rayDir i m - d * rayNormal i m :=
        fun m ↦ by rw [hAi]; simp only [z, A, c, d, rayBlockEquiv_apply, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul]; ring
      obtain ⟨hc0, hc1, hc2⟩ :=
        inner_ray_cross2D_nonneg (hA 0) (hA 1) (hA 2) hc_pos hc_le hd_le (hz_coord 0) (hz_coord 1)
      have hΔ : 0 < cross2D (A 0) (A 1) (A 2) :=
        lt_trans (by norm_num) (cross2D_gt_fifteen_of_three_blocks (hA 0) (hA 1) (hA 2))
      have hfz := flattenEquiv_mem_convexHull_of_cross2D_nonneg hΔ hc0 hc1 hc2
      rw [hf 0, hf 1, hf 2] at hfz
      have hxz : blockAffineEquiv n i q = flattenEquiv z := by rw [blockAffineEquiv_def]; rfl
      rwa [← hxz] at hfz
  have hT_sub_Q : T ⊆ Q := fun v hv ↦ by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at hv; rcases hv with rfl | rfl | rfl
    exacts [Finset.mem_of_mem_inter_left (currentOutermost_mem h0),
      Finset.mem_of_mem_inter_left (currentOutermost_mem h1),
      Finset.mem_of_mem_inter_left (currentOutermost_mem h2)]
  have hconv_eq : convexHull ℝ (Q : Set Pt) = convexHull ℝ (T : Set Pt) :=
    Set.Subset.antisymm (convexHull_min hQ_sub (convex_convexHull ℝ _))
      (convexHull_mono (Finset.coe_subset.mpr hT_sub_Q))
  have hT_card : T.card ≤ 3 := (Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Finset.card_insert_le _ _) 1 |>.trans_eq (by simp))
  have haff := (EuclideanSpace.isInGeneralPositionSet_iff.mp (isInGeneralPositionSet_flatSet n)) T
    (hT_sub_Q.trans hQ) hT_card
  rw [hconv_eq, Convex.extremePoints_convexHull_affineIndependent haff, hT_coe]

/-- Union of the surviving outer-truncated blocks indexed by deletion counts `c : Fin 3 → ℕ`. -/
noncomputable def blockOuterState (n : ℕ) (c : Fin 3 → ℕ) : Finset Pt :=
  Finset.univ.biUnion fun i : Fin 3 ↦ blockOuterTrunc n i (c i)
theorem blockOuterState_def (n : ℕ) (c : Fin 3 → ℕ) :
    blockOuterState n c = Finset.univ.biUnion fun i : Fin 3 ↦ blockOuterTrunc n i (c i) := by rfl
/-- For `4 ≤ n`, every `blockOuterState n c` is a subset of `flatSet n`. -/
theorem blockOuterState_subset_flatSet {n : ℕ} (hn : 4 ≤ n) (c : Fin 3 → ℕ) :
    blockOuterState n c ⊆ flatSet n := by
  rw [blockOuterState_def, flatSet_of_four_le hn]; intro x hx; rw [Finset.mem_biUnion] at hx ⊢
  obtain ⟨i, hi, hxi⟩ := hx; exact ⟨i, hi, blockOuterTrunc_subset_blockSet n i (c i) hxi⟩
/-- Intersecting `blockOuterState n c` with `blockSet n i` recovers `blockOuterTrunc n i (c i)`. -/
theorem blockOuterState_inter_blockSet (n : ℕ) (c : Fin 3 → ℕ) (i : Fin 3) :
    blockOuterState n c ∩ blockSet n i = blockOuterTrunc n i (c i) := by
  ext x; simp only [blockOuterState_def, Finset.mem_inter, Finset.mem_biUnion, Finset.mem_univ,
    true_and]
  refine ⟨fun ⟨⟨j, hxj⟩, hxi⟩ ↦ ?_, fun hx ↦ ⟨⟨i, hx⟩, blockOuterTrunc_subset_blockSet n i _ hx⟩⟩
  by_cases hji : j = i
  · exact hji ▸ hxj
  · exact absurd hxi (Finset.disjoint_left.mp (pairwise_disjoint_blockSet n hji)
      (blockOuterTrunc_subset_blockSet n j (c j) hxj))
@[simp] theorem card_blockOuterState (n : ℕ) (c : Fin 3 → ℕ) :
    (blockOuterState n c).card = ∑ i : Fin 3, (blockSize n i - c i) := by
  rw [blockOuterState_def, Finset.card_biUnion]
  · simp [card_blockOuterTrunc]
  · intro i _ j _ hij; exact Disjoint.mono (blockOuterTrunc_subset_blockSet n i (c i))
      (blockOuterTrunc_subset_blockSet n j (c j)) (pairwise_disjoint_blockSet n hij)
private lemma currentOutermost_blockOuterState {n : ℕ} {c : Fin 3 → ℕ} (i : Fin 3)
    (hci : c i < blockSize n i) (hi : (blockOuterState n c ∩ blockSet n i).Nonempty) :
    currentOutermost hi =
      (blockOuterList n i)[c i]'(by rw [length_blockOuterList]; exact hci) := by
  symm; rw [eq_currentOutermost_iff]
  have hdrop := List.drop_eq_getElem_cons (by rw [length_blockOuterList]; exact hci)
  have hmem_iff : ∀ v : Pt, v ∈ blockOuterState n c ∩ blockSet n i ↔
      v ∈ (blockOuterList n i).drop (c i) := fun v ↦ by
    rw [blockOuterState_inter_blockSet, ← toFinset_drop_blockOuterList, List.mem_toFinset]
  have hpw := List.pairwise_cons.mp (hdrop ▸ (pairwise_norm_gt_blockOuterList n i).drop)
  refine ⟨(hmem_iff _).mpr (by rw [hdrop]; exact List.mem_cons_self), fun v hv hne ↦ ?_⟩
  rcases List.mem_cons.mp (hdrop ▸ (hmem_iff v).mp hv) with rfl | htail
  exacts [absurd rfl hne, hpw.1 v htail]
/-- While `c i < blockSize n i` for all three blocks, the extreme points of `blockOuterState n c`
are precisely `(blockOuterList n i)[c i]` for `i : Fin 3`. -/
theorem extremePoints_blockOuterState {n : ℕ} (hn : 4 ≤ n) {c : Fin 3 → ℕ}
    (hc : ∀ i : Fin 3, c i < blockSize n i) {x : Pt} :
    x ∈ (convexHull ℝ (blockOuterState n c : Set Pt)).extremePoints ℝ ↔
      ∃ i : Fin 3,
        x = (blockOuterList n i)[c i]'(by rw [length_blockOuterList]; exact hc i) := by
  have hne : ∀ i : Fin 3, (blockOuterState n c ∩ blockSet n i).Nonempty := fun i ↦ by
    rw [blockOuterState_inter_blockSet, ← Finset.card_pos, card_blockOuterTrunc]
    have := hc i; omega
  rw [extremePoints_convexHull_of_three_active_blocks hn (blockOuterState_subset_flatSet hn c)
    (hne 0) (hne 1) (hne 2), currentOutermost_blockOuterState 0 (hc 0) (hne 0),
    currentOutermost_blockOuterState 1 (hc 1) (hne 1),
    currentOutermost_blockOuterState 2 (hc 2) (hne 2), Set.mem_insert_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  exact ⟨by rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩],
    by rintro ⟨i, rfl⟩; fin_cases i <;> simp⟩
/-- Erasing the current outermost point of block `j` from `blockOuterState n c` advances `c j` to
`c j + 1`. -/
theorem erase_blockOuterState_outermost [DecidableEq Pt] {n : ℕ} {c : Fin 3 → ℕ}
    (hc : ∀ i : Fin 3, c i < blockSize n i) (j : Fin 3) :
    (blockOuterState n c).erase
        ((blockOuterList n j)[c j]'(by rw [length_blockOuterList]; exact hc j)) =
      blockOuterState n (Function.update c j (c j + 1)) := by
  have hlen : c j < (blockOuterList n j).length := by rw [length_blockOuterList]; exact hc j
  have hdrop := List.drop_eq_getElem_cons hlen
  have hmem_trunc : ∀ i k (x : Pt), x ∈ blockOuterTrunc n i k ↔
      x ∈ (blockOuterList n i).drop k := fun i k x ↦ by
    rw [← toFinset_drop_blockOuterList, List.mem_toFinset]
  ext x
  simp only [Finset.mem_erase, blockOuterState_def, Finset.mem_biUnion, Finset.mem_univ, true_and]
  refine ⟨fun ⟨hne, i, hxi⟩ ↦ ⟨i, ?_⟩, fun ⟨i, hxi⟩ ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij; rw [Function.update_self, hmem_trunc]
      rcases List.mem_cons.mp (hdrop ▸ (hmem_trunc i (c i) x).mp hxi) with rfl | htail
      exacts [absurd rfl hne, htail]
    · rwa [Function.update_of_ne hij]
  · by_cases hij : i = j
    · subst hij; rw [Function.update_self, hmem_trunc] at hxi
      refine ⟨fun hxv ↦ ?_, i, (hmem_trunc i (c i) x).mpr (hdrop ▸ List.mem_cons_of_mem _ hxi)⟩
      exact (List.nodup_cons.mp (hdrop ▸ (blockOuterList_nodup n i).drop)).1 (hxv ▸ hxi)
    · rw [Function.update_of_ne hij] at hxi; refine ⟨fun hxv ↦ ?_, i, hxi⟩
      exact Finset.disjoint_left.mp (pairwise_disjoint_blockSet n hij)
        (hxv ▸ blockOuterTrunc_subset_blockSet n i (c i) hxi)
        (mem_blockOuterList_iff.mp (List.getElem_mem hlen))

end Papers.arxiv_2609_13122
