module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov, "Optimal discrepancy for
   triangles", arXiv:2610.00375, https://arxiv.org/abs/2610.00375. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_00375.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Papers.arxiv_2610_00375.Packing
import Papers.arxiv_2610_00375.Slabs
import TauCeti.Analysis.Calculus.Gradient

/-!
# Dyadic Chaining and Fisher Energy of Halfplane Discrepancy Bodies

This module formalizes the dyadic chaining construction and proves the halfplane Fisher-energy
bound in Section 3 of Gleb Smirnov, *Optimal discrepancy for triangles* (`arXiv:2610.00375`,
`arXiv:2610.00375v2`), proved under standard Lean axioms:

1. **Dyadic net hierarchy and parent maps** (`chainLevels`, `chainScale`, `chainNet`,
   `chainParent`, `chainAncestor`): scales `L = ⌈log₂ n⌉ + 1` and `δ_i = n 2^{-i}`, maximal
   `δ_i`-separated nets `ℱ_i ⊆ indexHalfplaneTraces p` with `#ℱ_i ≤ C₁ 4^i` and
   `ℱ_L = indexHalfplaneTraces p`, parent assignments `p_i : ℱ_i → ℱ_{i-1}` within Hamming
   distance `δ_{i-1}`, and ancestor chains `F_L = H`, `F_{i-1} = p_i(F_i)` ending at `F_0 = ∅`.
2. **Telescoping identity and increment bounds** (`indexIndicatorVec_eq_sum_chainAncestor_sub`,
   `chainIncrements`, `card_chainIncrements_le`, `norm_sq_le_of_mem_chainIncrements`): telescoping
   sum `𝟏_H = ∑_{i=1}^L (𝟏_{F_i} - 𝟏_{F_{i-1}})` and increment estimates `#𝒱_i ≤ C₁ 4^i` and
   `‖v‖₂² ≤ δ_{i-1}` for all `v ∈ 𝒱_i`.
3. **Chaining slab bodies and level-sum estimates** (`chainBody`,
   `chainBody_subset_halfplaneBody`, `isBounded_chainBody_of_injective`, `slabCostProfile`,
   `sum_chainIncrements_slabCostProfile_le`, `exists_smooth_compactSupport_chainBody_le`,
   `chainPeakLevel`, `chainWidth`, `sum_chainWidth_le`, `sum_level_cost_chainWidth_le`): support
   inclusion `K' ⊆ K_b(X)` with `b = ∑_{i=1}^L b_i`, peaked widths `b_i = n^{1/4} 2^{-|i-i_*|/4}`
   satisfying `b = O(n^{1/4})`, and two-regime geometric level-cost bound `O(n)`.
4. **Rescaling and halfplane discrepancy energy** (`halfplaneEnergyConst`,
   `exists_smooth_compactSupport_halfplaneBody_le`, `prop_halfplanes`): dilation
   `ψ_D(z) = (b / D)^{n/2} ψ((b / D) • z)` yielding a smooth compactly supported unit-`L²` test
   function supported in `K_D(X)` with Dirichlet energy at most `C₂ n^{3/2} / D²`.

## Main declarations

* `Papers.arxiv_2610_00375.chainLevels`, `Papers.arxiv_2610_00375.chainScale`,
  `Papers.arxiv_2610_00375.chainNet`, `Papers.arxiv_2610_00375.chainParent`,
  `Papers.arxiv_2610_00375.chainAncestor`
* `Papers.arxiv_2610_00375.indexIndicatorVec_eq_sum_chainAncestor_sub`,
  `Papers.arxiv_2610_00375.chainIncrements`,
  `Papers.arxiv_2610_00375.card_chainIncrements_le`,
  `Papers.arxiv_2610_00375.norm_sq_le_of_mem_chainIncrements`
* `Papers.arxiv_2610_00375.chainBody`,
  `Papers.arxiv_2610_00375.chainBody_subset_halfplaneBody`,
  `Papers.arxiv_2610_00375.isBounded_chainBody_of_injective`
* `Papers.arxiv_2610_00375.slabCostProfile`,
  `Papers.arxiv_2610_00375.sum_chainIncrements_slabCostProfile_le`,
  `Papers.arxiv_2610_00375.exists_smooth_compactSupport_chainBody_le`
* `Papers.arxiv_2610_00375.chainPeakLevel`, `Papers.arxiv_2610_00375.chainWidth`,
  `Papers.arxiv_2610_00375.halfplaneEnergyConst`,
  `Papers.arxiv_2610_00375.exists_smooth_compactSupport_halfplaneBody_le`,
  `Papers.arxiv_2610_00375.prop_halfplanes`

## Source correspondence

Corresponds to Section 3 Part 2 (`main.tex`, lines 419–560,
`arXiv:2610.00375v2`):
* Dyadic nets and parents (`main.tex:419-440`): `chainLevels`, `chainScale`, `chainNet`,
  `card_chainNet_le`, `chainNet_chainLevels`, `chainParent`, `card_symmDiff_chainParent_le`.
* Telescoping identity (, `main.tex:442-453`): `chainAncestor`,
  `indexIndicatorVec_eq_sum_chainAncestor_sub`.
* Increment bounds (, `main.tex:444, 454-458`): `chainIncrements`,
  `card_chainIncrements_le`, `norm_sq_le_of_mem_chainIncrements`.
* Chaining slab support (, `main.tex:472-484`): `chainBody`,
  `chainBody_subset_halfplaneBody`, `isBounded_chainBody_of_injective`.
* Level-sum Fisher estimate (, `main.tex:487-545`): `slabCostProfile`,
  `sum_chainIncrements_slabCostProfile_le`, `exists_smooth_compactSupport_chainBody_le`,
  `chainPeakLevel`, `chainWidth`, `sum_chainWidth_le`, `sum_level_cost_chainWidth_le`.
* Proposition 3.2 (, , `main.tex:459-470`,
  `546-560`): `halfplaneEnergyConst`, `exists_smooth_compactSupport_halfplaneBody_le`,
  `prop_halfplanes`.

## Formalization Notes

None.
-/

public section

open scoped ContDiff RealInnerProductSpace
open MeasureTheory Set

namespace Papers.arxiv_2610_00375

noncomputable section

/-! ### 1. Dyadic Nets, Parent Maps, and Telescoping Increments (`main.tex:419-458`) -/

/-- Number of dyadic chaining levels `L = ⌈log₂ n⌉ + 1`. -/
def chainLevels (n : ℕ) : ℕ := Nat.clog 2 n + 1

lemma chainLevels_def (n : ℕ) : chainLevels n = Nat.clog 2 n + 1 := by rfl

lemma one_le_chainLevels (n : ℕ) : 1 ≤ chainLevels n :=
  Nat.le_add_left 1 (Nat.clog 2 n)

/-- Dyadic Hamming separation threshold `δ_i = n · 2^{-i}` at level `i`. -/
def chainScale (n i : ℕ) : ℝ := (n : ℝ) * (2 : ℝ) ^ (-(i : ℝ))

lemma chainScale_def (n i : ℕ) : chainScale n i = (n : ℝ) * (2 : ℝ) ^ (-(i : ℝ)) := by rfl

@[simp]
lemma chainScale_zero (n : ℕ) : chainScale n 0 = n := by
  simp [chainScale_def]

lemma chainScale_pos {n : ℕ} (hn : 0 < n) (i : ℕ) : 0 < chainScale n i := by
  rw [chainScale_def]
  exact mul_pos (Nat.cast_pos.mpr hn) (Real.rpow_pos_of_pos two_pos _)

lemma chainScale_le_nat (n i : ℕ) : chainScale n i ≤ n := by
  rw [chainScale_def]
  have hpow : (2 : ℝ) ^ (-(i : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr (Nat.cast_nonneg i))
  exact mul_le_of_le_one_right (Nat.cast_nonneg n) hpow

lemma chainScale_pred_eq (n : ℕ) {i : ℕ} (hi : 1 ≤ i) :
    chainScale n (i - 1) = (n : ℝ) * (2 : ℝ) ^ (1 - (i : ℝ)) := by
  rw [chainScale_def]
  congr 2
  rw [Nat.cast_sub hi]
  ring

lemma chainScale_chainLevels_le_half (n : ℕ) :
    chainScale n (chainLevels n) ≤ 1 / 2 := by
  rw [chainScale_def, chainLevels_def]
  have hn_le : (n : ℝ) ≤ (2 : ℝ) ^ (Nat.clog 2 n : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.le_pow_clog (by norm_num : 1 < 2) n
  have hpos : 0 ≤ (2 : ℝ) ^ (-((Nat.clog 2 n + 1 : ℕ) : ℝ)) :=
    (Real.rpow_pos_of_pos two_pos _).le
  calc (n : ℝ) * (2 : ℝ) ^ (-((Nat.clog 2 n + 1 : ℕ) : ℝ))
      ≤ (2 : ℝ) ^ (Nat.clog 2 n : ℝ) * (2 : ℝ) ^ (-((Nat.clog 2 n + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_right hn_le hpos
    _ = (2 : ℝ) ^ ((Nat.clog 2 n : ℝ) + -((Nat.clog 2 n + 1 : ℕ) : ℝ)) :=
        (Real.rpow_add two_pos _ _).symm
    _ = (2 : ℝ) ^ (-1 : ℝ) := by congr 1; push_cast; ring
    _ = 1 / 2 := by norm_num

/-- Absolute packing constant `C₁ > 0` bounding dyadic net and increment cardinalities. -/
def chainPackingConst : ℝ := halfplanePackingConst

lemma chainPackingConst_pos : 0 < chainPackingConst := halfplanePackingConst_pos

lemma one_le_chainPackingConst : 1 ≤ chainPackingConst := one_le_halfplanePackingConst

/-- Level-`i` dyadic net `ℱ_i ⊆ indexHalfplaneTraces p`, equal to `{∅}` at `i = 0` (and when
`n = 0`) and to a maximal `δ_i`-separated subfamily of `indexHalfplaneTraces p` for `i ≥ 1`. -/
def chainNet {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2)) (i : ℕ) :
    Finset (Finset (Fin n)) :=
  if i = 0 then {∅}
  else if hn : 0 < n then
    Classical.choose
      (Finset.exists_subset_isHammingSeparated_forall_exists_card_symmDiff_le
        (indexHalfplaneTraces p) (chainScale_pos hn i))
  else {∅}

@[simp]
lemma chainNet_zero {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    chainNet p 0 = {∅} := by
  simp [chainNet]

lemma chainNet_subset {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2)) (i : ℕ) :
    chainNet p i ⊆ indexHalfplaneTraces p := by
  by_cases hi : i = 0
  · subst hi
    simpa [chainNet_zero] using empty_mem_indexHalfplaneTraces p
  · by_cases hn : 0 < n
    · simpa [chainNet, hi, hn] using (Classical.choose_spec
        (Finset.exists_subset_isHammingSeparated_forall_exists_card_symmDiff_le
          (indexHalfplaneTraces p) (chainScale_pos hn i))).1
    · simpa [chainNet, hi, hn] using empty_mem_indexHalfplaneTraces p

private lemma isHammingSeparated_chainNet {n : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) (i : ℕ) :
    Finset.IsHammingSeparated (chainScale n i) (chainNet p i) := by
  by_cases hi : i = 0
  · subst hi
    simp [chainNet_zero]
  · by_cases hn : 0 < n
    · simpa [chainNet, hi, hn] using (Classical.choose_spec
        (Finset.exists_subset_isHammingSeparated_forall_exists_card_symmDiff_le
          (indexHalfplaneTraces p) (chainScale_pos hn i))).2.1
    · simp [chainNet, hi, hn]

lemma pairwise_symmDiff_chainNet {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2)) (i : ℕ) :
    ∀ A ∈ chainNet p i, ∀ B ∈ chainNet p i, A ≠ B →
      chainScale n i < ((symmDiff A B).card : ℝ) :=
  Finset.isHammingSeparated_iff.mp (isHammingSeparated_chainNet p i)

lemma exists_mem_chainNet_symmDiff_le {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2)) (i : ℕ)
    {G : Finset (Fin n)} (hG : G ∈ indexHalfplaneTraces p) :
    ∃ F ∈ chainNet p i, ((symmDiff G F).card : ℝ) ≤ chainScale n i := by
  by_cases hi : i = 0
  · subst hi
    refine ⟨∅, by simp, ?_⟩
    have hsymm : symmDiff G ∅ = G := by simp
    rw [hsymm, chainScale_zero]
    exact_mod_cast G.card_le_univ.trans_eq (Fintype.card_fin n)
  · by_cases hn : 0 < n
    · simpa [chainNet, hi, hn] using (Classical.choose_spec
        (Finset.exists_subset_isHammingSeparated_forall_exists_card_symmDiff_le
          (indexHalfplaneTraces p) (chainScale_pos hn i))).2.2 G hG
    · obtain rfl : n = 0 := Nat.eq_zero_of_not_pos hn
      obtain rfl : G = ∅ := Finset.eq_empty_of_isEmpty G
      exact ⟨∅, by simp [chainNet, hi], by simp [chainScale_def]⟩

/-- Packing cardinality bound `#ℱ_i ≤ C₁ · 4^i` for every dyadic net level `i`. -/
lemma card_chainNet_le {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2)) (i : ℕ) :
    ((chainNet p i).card : ℝ) ≤ chainPackingConst * (4 : ℝ) ^ i := by
  rw [chainPackingConst]
  have h1le4 : (1 : ℝ) ≤ (4 : ℝ) ^ i := one_le_pow₀ (by norm_num)
  by_cases hi : i = 0
  · subst hi
    simpa [chainNet_zero] using one_le_halfplanePackingConst
  · by_cases hn : 0 < n
    · have hpack := card_le_halfplanePackingConst_index p (chainNet_subset p i)
        (chainScale_pos hn i) (chainScale_le_nat n i) (isHammingSeparated_chainNet p i)
      refine hpack.trans_eq ?_
      congr 1
      have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hdiv : (n : ℝ) / chainScale n i = (2 : ℝ) ^ (i : ℝ) := by
        rw [chainScale_def, div_mul_eq_div_div, div_self hn_ne, one_div,
          ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), neg_neg]
      rw [hdiv, Real.rpow_natCast, ← pow_mul, mul_comm, pow_mul]
      norm_num
    · have hcard : ((chainNet p i).card : ℝ) = 1 := by simp [chainNet, hi, hn]
      rw [hcard]
      nlinarith [one_le_halfplanePackingConst]

/-- At the finest level `L = chainLevels n`, the net `ℱ_L` equals `indexHalfplaneTraces p`. -/
lemma chainNet_chainLevels {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2)) :
    chainNet p (chainLevels n) = indexHalfplaneTraces p := by
  refine Finset.Subset.antisymm (chainNet_subset p _) fun G hG ↦ ?_
  obtain ⟨F, hF, hdist⟩ := exists_mem_chainNet_symmDiff_le p (chainLevels n) hG
  have hle : ((symmDiff G F).card : ℝ) ≤ 1 / 2 :=
    hdist.trans (chainScale_chainLevels_le_half n)
  have hlt1 : (symmDiff G F).card < 1 := by
    by_contra hge
    have h1 : (1 : ℝ) ≤ ((symmDiff G F).card : ℝ) := by exact_mod_cast not_lt.mp hge
    linarith
  exact (symmDiff_eq_bot.mp (Finset.card_eq_zero.mp (Nat.lt_one_iff.mp hlt1))) ▸ hF

/-- Parent map assigning to each `F ∈ indexHalfplaneTraces p` a representative in
`chainNet p (i - 1)` within Hamming distance `δ_{i-1}`. -/
def chainParent {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2)) (i : ℕ)
    (F : Finset (Fin n)) : Finset (Fin n) :=
  if hF : F ∈ indexHalfplaneTraces p then
    Classical.choose (exists_mem_chainNet_symmDiff_le p (i - 1) hF)
  else ∅

lemma chainParent_mem_chainNet {n : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin 2)} (i : ℕ)
    {F : Finset (Fin n)} (hF : F ∈ indexHalfplaneTraces p) :
    chainParent p i F ∈ chainNet p (i - 1) := by
  simpa [chainParent, hF] using (Classical.choose_spec
    (exists_mem_chainNet_symmDiff_le p (i - 1) hF)).1

lemma card_symmDiff_chainParent_le {n : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin 2)} (i : ℕ)
    {F : Finset (Fin n)} (hF : F ∈ indexHalfplaneTraces p) :
    ((symmDiff F (chainParent p i F)).card : ℝ) ≤ chainScale n (i - 1) := by
  simpa [chainParent, hF] using (Classical.choose_spec
    (exists_mem_chainNet_symmDiff_le p (i - 1) hF)).2

private def chainDescend {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (H : Finset (Fin n)) : ℕ → Finset (Fin n)
  | 0 => H
  | k + 1 => chainParent p (chainLevels n - k) (chainDescend p H k)

private lemma chainDescend_mem_chainNet {n : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin 2)}
    {H : Finset (Fin n)} (hH : H ∈ indexHalfplaneTraces p) :
    ∀ {k : ℕ}, k ≤ chainLevels n → chainDescend p H k ∈ chainNet p (chainLevels n - k)
  | 0, _ => by simpa [chainDescend, chainNet_chainLevels] using hH
  | k + 1, hk => by
      have hmem := chainDescend_mem_chainNet hH (Nat.le_of_succ_le hk)
      have hpar := chainParent_mem_chainNet (chainLevels n - k)
        (chainNet_subset p (chainLevels n - k) hmem)
      have hidx : chainLevels n - k - 1 = chainLevels n - (k + 1) := by omega
      simpa [chainDescend, hidx] using hpar

/-- Ancestor trace `F_i ∈ ℱ_i` of `H` at level `i ≤ L`, defined recursively downward from
`F_L = H` via `F_{i-1} = p_i(F_i)`. -/
def chainAncestor {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (H : Finset (Fin n)) (i : ℕ) : Finset (Fin n) :=
  chainDescend p H (chainLevels n - i)

@[simp]
lemma chainAncestor_chainLevels {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (H : Finset (Fin n)) :
    chainAncestor p H (chainLevels n) = H := by
  simp [chainAncestor, chainDescend]

lemma chainAncestor_pred {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2))
    (H : Finset (Fin n)) {i : ℕ} (hi1 : 1 ≤ i) (hiL : i ≤ chainLevels n) :
    chainAncestor p H (i - 1) = chainParent p i (chainAncestor p H i) := by
  have h1 : chainLevels n - (i - 1) = (chainLevels n - i) + 1 := by omega
  have h2 : chainLevels n - (chainLevels n - i) = i := by omega
  simp only [chainAncestor, h1, chainDescend, h2]

lemma chainAncestor_mem_chainNet {n : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin 2)}
    {H : Finset (Fin n)} (hH : H ∈ indexHalfplaneTraces p) {i : ℕ} (hi : i ≤ chainLevels n) :
    chainAncestor p H i ∈ chainNet p i := by
  have h2 : chainLevels n - (chainLevels n - i) = i := by omega
  simpa [chainAncestor, h2] using chainDescend_mem_chainNet hH (Nat.sub_le (chainLevels n) i)

lemma chainAncestor_zero {n : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin 2)}
    {H : Finset (Fin n)} (hH : H ∈ indexHalfplaneTraces p) :
    chainAncestor p H 0 = ∅ := by
  simpa [chainNet_zero] using chainAncestor_mem_chainNet hH (Nat.zero_le (chainLevels n))

private lemma sum_Icc_sub_pred {E : Type*} [AddCommGroup E] (f : ℕ → E) :
    ∀ m : ℕ, ∑ i ∈ Finset.Icc 1 m, (f i - f (i - 1)) = f m - f 0
  | 0 => by simp
  | m + 1 => by
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), sum_Icc_sub_pred f m]
      simp [sub_add_sub_cancel]

/-- Telescoping decomposition `𝟏_H = ∑_{i=1}^L (𝟏_{F_i} - 𝟏_{F_{i-1}})` of any halfplane trace
indicator vector along its dyadic ancestor chain. -/
theorem indexIndicatorVec_eq_sum_chainAncestor_sub {n : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) {H : Finset (Fin n)}
    (hH : H ∈ indexHalfplaneTraces p) :
    indexIndicatorVec H =
      ∑ i ∈ Finset.Icc 1 (chainLevels n),
        (indexIndicatorVec (chainAncestor p H i) -
          indexIndicatorVec (chainAncestor p H (i - 1))) := by
  rw [sum_Icc_sub_pred (fun i ↦ indexIndicatorVec (chainAncestor p H i)) (chainLevels n),
    chainAncestor_chainLevels, chainAncestor_zero hH, indexIndicatorVec_empty, sub_zero]

/-- Nonzero increment vectors `𝒱_i = {𝟏_F - 𝟏_{p_i(F)} : F ∈ ℱ_i} \ {0}` at level `i`. -/
def chainIncrements {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2)) (i : ℕ) :
    Finset (EuclideanSpace ℝ (Fin n)) := by
  classical
  exact ((chainNet p i).image fun F ↦
    indexIndicatorVec F - indexIndicatorVec (chainParent p i F)).erase 0

lemma ne_zero_of_mem_chainIncrements {n : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin 2)} {i : ℕ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ chainIncrements p i) :
    v ≠ 0 := by
  classical
  exact Finset.ne_of_mem_erase hv

lemma chainAncestor_sub_eq_zero_or_mem_chainIncrements {n : ℕ}
    {p : Fin n → EuclideanSpace ℝ (Fin 2)} {H : Finset (Fin n)}
    (hH : H ∈ indexHalfplaneTraces p) {i : ℕ} (hi1 : 1 ≤ i) (hiL : i ≤ chainLevels n) :
    indexIndicatorVec (chainAncestor p H i) - indexIndicatorVec (chainAncestor p H (i - 1)) = 0 ∨
      indexIndicatorVec (chainAncestor p H i) - indexIndicatorVec (chainAncestor p H (i - 1)) ∈
        chainIncrements p i := by
  classical
  by_cases h0 :
      indexIndicatorVec (chainAncestor p H i) - indexIndicatorVec (chainAncestor p H (i - 1)) = 0
  · exact Or.inl h0
  · refine Or.inr (Finset.mem_erase.mpr ⟨h0, Finset.mem_image.mpr ?_⟩)
    exact ⟨chainAncestor p H i, chainAncestor_mem_chainNet hH hiL,
      by rw [chainAncestor_pred p H hi1 hiL]⟩

/-- Increment cardinality bound `#𝒱_i ≤ C₁ · 4^i`. -/
theorem card_chainIncrements_le {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2)) (i : ℕ) :
    ((chainIncrements p i).card : ℝ) ≤ chainPackingConst * (4 : ℝ) ^ i := by
  classical
  have hle : (chainIncrements p i).card ≤ (chainNet p i).card :=
    Finset.card_erase_le.trans Finset.card_image_le
  exact (Nat.cast_le.mpr hle).trans (card_chainNet_le p i)

/-- Squared Euclidean norm bound `‖v‖₂² ≤ δ_{i-1}` for every increment `v ∈ 𝒱_i`. -/
theorem norm_sq_le_of_mem_chainIncrements {n : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin 2)} {i : ℕ}
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∈ chainIncrements p i) :
    ‖v‖ ^ 2 ≤ chainScale n (i - 1) := by
  classical
  simp only [chainIncrements, Finset.mem_erase, Finset.mem_image] at hv
  rcases hv with ⟨_, F, hF_net, rfl⟩
  rw [norm_indexIndicatorVec_sub_sq]
  exact card_symmDiff_chainParent_le i (chainNet_subset p i hF_net)

/-! ### 2. Chaining Slab Body and Level-Sum Fisher Estimate (`main.tex:472-495`) -/

/-- The chaining slab intersection body
`K' = {z ∈ ℝⁿ | ∀ i ∈ [1, L], ∀ v ∈ 𝒱_i, |⟪v, z⟫| ≤ b_i}`. -/
def chainBody {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2)) (bLevel : ℕ → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∀ i ∈ Finset.Icc 1 (chainLevels n), ∀ v ∈ chainIncrements p i, |⟪v, z⟫| ≤ bLevel i}

lemma chainBody_def {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2)) (bLevel : ℕ → ℝ) :
    chainBody p bLevel =
      {z | ∀ i ∈ Finset.Icc 1 (chainLevels n), ∀ v ∈ chainIncrements p i, |⟪v, z⟫| ≤ bLevel i} :=
  by rfl

@[simp]
lemma mem_chainBody_iff {n : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin 2)} {bLevel : ℕ → ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ chainBody p bLevel ↔
      ∀ i ∈ Finset.Icc 1 (chainLevels n), ∀ v ∈ chainIncrements p i, |⟪v, z⟫| ≤ bLevel i := by rfl

/-- Chaining support inclusion `K' ⊆ K_b(X)` with `b = ∑_{i=1}^L b_i`. -/
theorem chainBody_subset_halfplaneBody {n : ℕ} (p : Fin n → EuclideanSpace ℝ (Fin 2))
    {bLevel : ℕ → ℝ} (hb : ∀ i ∈ Finset.Icc 1 (chainLevels n), 0 ≤ bLevel i) :
    chainBody p bLevel ⊆ halfplaneBody p (∑ i ∈ Finset.Icc 1 (chainLevels n), bLevel i) := by
  classical
  intro z hz
  rw [mem_halfplaneBody_iff]
  intro F hF
  let H : Finset (Fin n) := Finset.univ.filter fun k : Fin n ↦ p k ∈ F
  have hH : H ∈ indexHalfplaneTraces p := filter_mem_indexHalfplaneTraces hF
  rw [indicatorVec_eq_indexIndicatorVec p F,
    show (Finset.univ.filter fun k : Fin n ↦ p k ∈ F) = H from rfl,
    indexIndicatorVec_eq_sum_chainAncestor_sub p hH, sum_inner]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
  rcases Finset.mem_Icc.mp hi with ⟨hi1, hiL⟩
  rcases chainAncestor_sub_eq_zero_or_mem_chainIncrements hH hi1 hiL with h0 | hmem
  · rw [h0, inner_zero_left, abs_zero]; exact hb i hi
  · exact (mem_chainBody_iff.mp hz) i hi _ hmem

/-- When `p` is injective, the chaining slab body `K'` is bounded in `ℝⁿ`. -/
lemma isBounded_chainBody_of_injective {n : ℕ} {p : Fin n → EuclideanSpace ℝ (Fin 2)}
    (hp : Function.Injective p) {bLevel : ℕ → ℝ}
    (hb : ∀ i ∈ Finset.Icc 1 (chainLevels n), 0 ≤ bLevel i) :
    Bornology.IsBounded (chainBody p bLevel) :=
  (isBounded_halfplaneBody_of_injective hp _).subset (chainBody_subset_halfplaneBody p hb)

/-- Single-slab Fisher cost profile `c(w) = (1 / w) exp(-w / 32)`. -/
def slabCostProfile (w : ℝ) : ℝ := 1 / w * Real.exp (-w / 32)

lemma slabCostProfile_def : slabCostProfile = fun w : ℝ ↦ 1 / w * Real.exp (-w / 32) := by rfl

@[simp]
lemma slabCostProfile_apply (w : ℝ) : slabCostProfile w = 1 / w * Real.exp (-w / 32) := by rfl

lemma slabCostProfile_nonneg {w : ℝ} (hw : 0 ≤ w) : 0 ≤ slabCostProfile w := by
  rw [slabCostProfile_apply]
  exact mul_nonneg (one_div_nonneg.mpr hw) (Real.exp_pos _).le

lemma antitoneOn_slabCostProfile : AntitoneOn slabCostProfile (Set.Ioi 0) := by
  intro w₁ hw₁ w₂ hw₂ hle
  rw [Set.mem_Ioi] at hw₁ hw₂
  rw [slabCostProfile_apply, slabCostProfile_apply]
  exact mul_le_mul (one_div_le_one_div_of_le hw₁ hle)
    (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (one_div_nonneg.mpr hw₁.le)

/-- Increment double-sum Fisher cost bound in terms of the level sum
`C₁ ∑_{i=1}^L 4^i c(b_i² / δ_{i-1})`. -/
theorem sum_chainIncrements_slabCostProfile_le {n : ℕ} (hn : 0 < n)
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) {bLevel : ℕ → ℝ}
    (hb : ∀ i ∈ Finset.Icc 1 (chainLevels n), 0 < bLevel i) :
    ∑ i ∈ Finset.Icc 1 (chainLevels n), ∑ v ∈ chainIncrements p i,
      slabCostProfile ((bLevel i / ‖v‖) ^ 2) ≤
      chainPackingConst * ∑ i ∈ Finset.Icc 1 (chainLevels n),
        (4 : ℝ) ^ i * slabCostProfile ((bLevel i) ^ 2 / chainScale n (i - 1)) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hbi : 0 < bLevel i := hb i hi
  have hscale : 0 < chainScale n (i - 1) := chainScale_pos hn (i - 1)
  have hterm : ∀ v ∈ chainIncrements p i,
      slabCostProfile ((bLevel i / ‖v‖) ^ 2) ≤
        slabCostProfile ((bLevel i) ^ 2 / chainScale n (i - 1)) := by
    intro v hv
    have hv_sq_pos : 0 < ‖v‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr (ne_zero_of_mem_chainIncrements hv))
    have hw₁_pos : 0 < (bLevel i) ^ 2 / chainScale n (i - 1) := by positivity
    have hw_le : (bLevel i) ^ 2 / chainScale n (i - 1) ≤ (bLevel i / ‖v‖) ^ 2 := by
      rw [div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hv_sq_pos
        (norm_sq_le_of_mem_chainIncrements hv)
    exact antitoneOn_slabCostProfile (Set.mem_Ioi.mpr hw₁_pos)
      (Set.mem_Ioi.mpr (lt_of_lt_of_le hw₁_pos hw_le)) hw_le
  calc ∑ v ∈ chainIncrements p i, slabCostProfile ((bLevel i / ‖v‖) ^ 2)
      ≤ ∑ _v ∈ chainIncrements p i, slabCostProfile ((bLevel i) ^ 2 / chainScale n (i - 1)) :=
        Finset.sum_le_sum hterm
    _ = ((chainIncrements p i).card : ℝ) *
          slabCostProfile ((bLevel i) ^ 2 / chainScale n (i - 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (chainPackingConst * (4 : ℝ) ^ i) *
          slabCostProfile ((bLevel i) ^ 2 / chainScale n (i - 1)) :=
        mul_le_mul_of_nonneg_right (card_chainIncrements_le p i)
          (slabCostProfile_nonneg (by positivity))
    _ = chainPackingConst *
          ((4 : ℝ) ^ i * slabCostProfile ((bLevel i) ^ 2 / chainScale n (i - 1))) := by ring

/-- Explicit Fisher localization constant `C > 0` for slab intersections. -/
def chainSlabConst : ℝ := slabFisherConst

lemma chainSlabConst_pos : 0 < chainSlabConst := slabFisherConst_pos

private lemma exists_smooth_compactSupport_fintype_slab_le {ι : Type*} [Fintype ι] {n : ℕ}
    {v : ι → EuclideanSpace ℝ (Fin n)} {r : ι → ℝ}
    (hv : ∀ j, ‖v j‖ = 1) (hr : ∀ j, 0 < r j)
    (hK : Bornology.IsBounded {z : EuclideanSpace ℝ (Fin n) | ∀ j : ι, |⟪v j, z⟫| ≤ r j}) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∫ z, ψ z ^ 2 = 1) ∧
      tsupport ψ ⊆ {z : EuclideanSpace ℝ (Fin n) | ∀ j : ι, |⟪v j, z⟫| ≤ r j} ∧
      gradEnergy ψ ≤ (n : ℝ) / 4 + chainSlabConst * ∑ j : ι, slabCostProfile ((r j) ^ 2) := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hbody : slabBody (v ∘ e) (r ∘ e) =
      {z : EuclideanSpace ℝ (Fin n) | ∀ j : ι, |⟪v j, z⟫| ≤ r j} := by
    ext z
    simp only [mem_slabBody_iff, Function.comp_apply, Set.mem_ofPred_eq]
    exact ⟨fun h j ↦ by simpa using h (e.symm j), fun h k ↦ h (e k)⟩
  obtain ⟨ψ, hψ1, hψ2, hψ3, hψ4, hψ5⟩ := exists_smooth_compactSupport_slabBody_le
    (v := v ∘ e) (r := r ∘ e) (fun k ↦ hv (e k)) (fun k ↦ hr (e k)) (hbody.symm ▸ hK)
  refine ⟨ψ, hψ1, hψ2, hψ3, hbody ▸ hψ4, hψ5.trans_eq ?_⟩
  rw [chainSlabConst]
  congr 2
  simp only [slabCostProfile_apply, Function.comp_apply]
  exact Equiv.sum_comp e fun j ↦ 1 / (r j) ^ 2 * Real.exp (-(r j) ^ 2 / 32)

private lemma abs_inner_unit_le_div_iff {n : ℕ} {w z : EuclideanSpace ℝ (Fin n)} {b : ℝ}
    (hw : w ≠ 0) :
    |⟪‖w‖⁻¹ • w, z⟫| ≤ b / ‖w‖ ↔ |⟪w, z⟫| ≤ b := by
  have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
  rw [inner_smul_left, RCLike.conj_to_real, abs_mul, abs_of_pos (inv_pos.mpr hwn),
    inv_mul_eq_div, div_le_div_iff_of_pos_right hwn]

private lemma sum_sigma_slabCostProfile {n : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) (bLevel : ℕ → ℝ) :
    (∑ q : (Finset.Icc 1 (chainLevels n)).sigma (chainIncrements p),
      slabCostProfile ((bLevel q.1.1 / ‖q.1.2‖) ^ 2)) =
    ∑ i ∈ Finset.Icc 1 (chainLevels n), ∑ w ∈ chainIncrements p i,
      slabCostProfile ((bLevel i / ‖w‖) ^ 2) := by
  let S := (Finset.Icc 1 (chainLevels n)).sigma (chainIncrements p)
  change ∑ q ∈ S.attach, slabCostProfile ((bLevel q.1.1 / ‖q.1.2‖) ^ 2) = _
  rw [Finset.sum_attach S (fun x ↦ slabCostProfile ((bLevel x.1 / ‖x.2‖) ^ 2))]
  exact Finset.sum_sigma (Finset.Icc 1 (chainLevels n)) (chainIncrements p)
    fun x ↦ slabCostProfile ((bLevel x.1 / ‖x.2‖) ^ 2)

/-- Level-sum Fisher energy bound on a bounded chaining slab body `K'`. -/
theorem exists_smooth_compactSupport_chainBody_le {n : ℕ} (hn : 0 < n)
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) {bLevel : ℕ → ℝ}
    (hb : ∀ i ∈ Finset.Icc 1 (chainLevels n), 0 < bLevel i)
    (hK : Bornology.IsBounded (chainBody p bLevel)) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∫ z, ψ z ^ 2 = 1) ∧
      tsupport ψ ⊆ chainBody p bLevel ∧
      gradEnergy ψ ≤ (n : ℝ) / 4 +
        chainSlabConst * chainPackingConst *
          ∑ i ∈ Finset.Icc 1 (chainLevels n),
            (4 : ℝ) ^ i * slabCostProfile ((bLevel i) ^ 2 / chainScale n (i - 1)) := by
  classical
  let S := (Finset.Icc 1 (chainLevels n)).sigma (chainIncrements p)
  let v : S → EuclideanSpace ℝ (Fin n) := fun q ↦ ‖q.1.2‖⁻¹ • q.1.2
  let r : S → ℝ := fun q ↦ bLevel q.1.1 / ‖q.1.2‖
  have hv_pos : ∀ q : S, 0 < ‖q.1.2‖ := fun q ↦
    norm_pos_iff.mpr (ne_zero_of_mem_chainIncrements (Finset.mem_sigma.mp q.2).2)
  have hv_unit : ∀ q : S, ‖v q‖ = 1 := fun q ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hv_pos q)),
      inv_mul_cancel₀ (hv_pos q).ne']
  have hr_pos : ∀ q : S, 0 < r q := fun q ↦
    div_pos (hb q.1.1 (Finset.mem_sigma.mp q.2).1) (hv_pos q)
  have hset_eq : {z : EuclideanSpace ℝ (Fin n) | ∀ q : S, |⟪v q, z⟫| ≤ r q} =
      chainBody p bLevel := by
    ext z; simp only [Set.mem_ofPred_eq, mem_chainBody_iff]; constructor
    · intro hz i hi w hw
      exact (abs_inner_unit_le_div_iff (ne_zero_of_mem_chainIncrements hw)).mp
        (hz ⟨⟨i, w⟩, Finset.mem_sigma.mpr ⟨hi, hw⟩⟩)
    · rintro hz ⟨⟨i, w⟩, hmem⟩
      rcases Finset.mem_sigma.mp hmem with ⟨hi, hw⟩
      exact (abs_inner_unit_le_div_iff (ne_zero_of_mem_chainIncrements hw)).mpr (hz i hi w hw)
  obtain ⟨ψ, hψ1, hψ2, hψ3, hψ4, hψ5⟩ :=
    exists_smooth_compactSupport_fintype_slab_le hv_unit hr_pos (hset_eq.symm ▸ hK)
  refine ⟨ψ, hψ1, hψ2, hψ3, hset_eq ▸ hψ4, hψ5.trans ?_⟩
  rw [sum_sigma_slabCostProfile p bLevel, mul_assoc]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (sum_chainIncrements_slabCostProfile_le hn p hb) chainSlabConst_pos.le)

private lemma exists_smooth_compactSupport_chainBody_unconditional {n : ℕ} (hn : 0 < n)
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) {bLevel : ℕ → ℝ}
    (hb : ∀ i ∈ Finset.Icc 1 (chainLevels n), 0 < bLevel i) :
    ∃ ψ : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ (∫ z, ψ z ^ 2 = 1) ∧
      tsupport ψ ⊆ chainBody p bLevel ∧
      gradEnergy ψ ≤ (n : ℝ) / 4 +
        chainSlabConst * ((n : ℝ) + chainPackingConst *
          ∑ i ∈ Finset.Icc 1 (chainLevels n),
            (4 : ℝ) ^ i * slabCostProfile ((bLevel i) ^ 2 / chainScale n (i - 1))) := by
  classical
  let S := (Finset.Icc 1 (chainLevels n)).sigma (chainIncrements p)
  let bCoord : ℝ := (n : ℝ) ^ (1 / 4 : ℝ)
  have hbCoord_pos : 0 < bCoord := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _
  let v : S ⊕ Fin n → EuclideanSpace ℝ (Fin n) := Sum.elim
    (fun q ↦ ‖q.1.2‖⁻¹ • q.1.2) (fun j ↦ EuclideanSpace.single j (1 : ℝ))
  let r : S ⊕ Fin n → ℝ := Sum.elim (fun q ↦ bLevel q.1.1 / ‖q.1.2‖) (fun _ ↦ bCoord)
  have hv_pos : ∀ q : S, 0 < ‖q.1.2‖ := fun q ↦
    norm_pos_iff.mpr (ne_zero_of_mem_chainIncrements (Finset.mem_sigma.mp q.2).2)
  have hv_unit : ∀ idx : S ⊕ Fin n, ‖v idx‖ = 1 := by
    rintro (q | j)
    · simp only [v, Sum.elim_inl, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hv_pos q)), inv_mul_cancel₀ (hv_pos q).ne']
    · simp [v, PiLp.norm_single]
  have hr_pos : ∀ idx : S ⊕ Fin n, 0 < r idx := by
    rintro (q | _)
    · exact div_pos (hb q.1.1 (Finset.mem_sigma.mp q.2).1) (hv_pos q)
    · exact hbCoord_pos
  have hsub_chain : {z : EuclideanSpace ℝ (Fin n) | ∀ idx : S ⊕ Fin n, |⟪v idx, z⟫| ≤ r idx} ⊆
      chainBody p bLevel := by
    intro z hz
    rw [mem_chainBody_iff]
    intro i hi w hw
    exact (abs_inner_unit_le_div_iff (ne_zero_of_mem_chainIncrements hw)).mp
      (hz (Sum.inl ⟨⟨i, w⟩, Finset.mem_sigma.mpr ⟨hi, hw⟩⟩))
  have hbounded : Bornology.IsBounded
      {z : EuclideanSpace ℝ (Fin n) | ∀ idx : S ⊕ Fin n, |⟪v idx, z⟫| ≤ r idx} := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))).mpr
      ⟨Real.sqrt n * bCoord, fun z hz ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖z‖ ^ 2 ≤ (Real.sqrt n * bCoord) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin n, ‖z j‖ ^ 2
          ≤ ∑ _j : Fin n, bCoord ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            have hj := hz (Sum.inr j)
            simp only [v, r, Sum.elim_inr, EuclideanSpace.inner_single_left, one_mul,
              RCLike.conj_to_real] at hj
            rw [Real.norm_eq_abs]
            exact sq_le_sq.mpr (by rw [abs_abs, abs_of_pos hbCoord_pos]; exact hj)
        _ = (Real.sqrt n) ^ 2 * bCoord ^ 2 := by simp [Real.sq_sqrt (Nat.cast_nonneg n)]
        _ = (Real.sqrt n * bCoord) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (by positivity)
  obtain ⟨ψ, hψ1, hψ2, hψ3, hψ4, hψ5⟩ :=
    exists_smooth_compactSupport_fintype_slab_le hv_unit hr_pos hbounded
  refine ⟨ψ, hψ1, hψ2, hψ3, hψ4.trans hsub_chain, hψ5.trans ?_⟩
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ chainSlabConst_pos.le)
  rw [Fintype.sum_sum_type, add_comm]
  refine add_le_add ?_ ?_
  · have hcost_le : slabCostProfile (bCoord ^ 2) ≤ 1 := by
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h1le : (1 : ℝ) ≤ bCoord ^ 2 := one_le_pow₀ (Real.one_le_rpow hn1 (by norm_num))
      have hd : 1 / bCoord ^ 2 ≤ 1 := div_le_one_of_le₀ h1le (by positivity)
      have he : Real.exp (-bCoord ^ 2 / 32) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith [sq_nonneg bCoord])
      rw [slabCostProfile_apply]
      calc 1 / bCoord ^ 2 * Real.exp (-bCoord ^ 2 / 32)
          ≤ 1 * 1 := mul_le_mul hd he (Real.exp_pos _).le zero_le_one
        _ = 1 := mul_one 1
    calc ∑ j : Fin n, slabCostProfile ((r (Sum.inr j)) ^ 2)
        ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hcost_le
      _ = (n : ℝ) := by simp
  · change (∑ q : S, slabCostProfile ((bLevel q.1.1 / ‖q.1.2‖) ^ 2)) ≤ _
    rw [sum_sigma_slabCostProfile p bLevel]
    exact sum_chainIncrements_slabCostProfile_le hn p hb

/-! ### 3. Peaked Width Choice and Two-Regime Geometric Level-Cost Bound (`main.tex:496-545`) -/

private lemma exists_sqrt_le_two_pow (n : ℕ) : ∃ k : ℕ, Real.sqrt n ≤ (2 : ℝ) ^ k := by
  refine ⟨n, ?_⟩
  have hn2 : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num)
  have hsq : (Real.sqrt n) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
    rw [Real.sq_sqrt (Nat.cast_nonneg n)]; nlinarith
  exact le_of_sq_le_sq hsq (by positivity)

/-- Peak dyadic level `i_*` chosen minimal with `√n ≤ 2^{i_*}`, so `√n ≤ 2^{i_*} < 2 √n`
whenever `n ≥ 1`. -/
def chainPeakLevel (n : ℕ) : ℕ := by
  classical
  exact Nat.find (exists_sqrt_le_two_pow n)

lemma sqrt_le_two_pow_chainPeakLevel (n : ℕ) :
    Real.sqrt n ≤ (2 : ℝ) ^ chainPeakLevel n := by
  classical
  exact Nat.find_spec (exists_sqrt_le_two_pow n)

lemma two_pow_chainPeakLevel_lt_two_mul_sqrt {n : ℕ} (hn : 0 < n) :
    (2 : ℝ) ^ chainPeakLevel n < 2 * Real.sqrt n := by
  classical
  rcases hk : chainPeakLevel n with _ | m
  · have h1 : (1 : ℝ) ≤ Real.sqrt n := Real.one_le_sqrt.mpr (by exact_mod_cast hn)
    simp only [pow_zero]; linarith
  · have hm_lt : m < chainPeakLevel n := by omega
    have hlt : (2 : ℝ) ^ m < Real.sqrt n :=
      not_le.mp (Nat.find_min (exists_sqrt_le_two_pow n) hm_lt)
    rw [pow_succ']; linarith

/-- Peaked level width `b_i = n^{1/4} · 2^{-|i - i_*| / 4}`. -/
def chainWidth (n i : ℕ) : ℝ :=
  (n : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-|(i : ℝ) - (chainPeakLevel n : ℝ)| / 4)

lemma chainWidth_def (n i : ℕ) :
    chainWidth n i =
      (n : ℝ) ^ (1 / 4 : ℝ) * (2 : ℝ) ^ (-|(i : ℝ) - (chainPeakLevel n : ℝ)| / 4) := by rfl

lemma chainWidth_pos {n : ℕ} (hn : 0 < n) (i : ℕ) : 0 < chainWidth n i := by
  rw [chainWidth_def]
  exact mul_pos (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hn) _) (Real.rpow_pos_of_pos two_pos _)

private lemma sum_geom_le_of_lt_one {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (N : ℕ) :
    ∑ m ∈ Finset.range N, r ^ m ≤ 1 / (1 - r) := by
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  have heq : (1 - r) * ∑ m ∈ Finset.range N, r ^ m = 1 - r ^ N := by
    linear_combination -(geom_sum_mul r N)
  rw [le_div_iff₀ hpos, mul_comm, heq]
  linarith [pow_nonneg hr0 N]

private lemma sum_filter_le_geom {L i₀ : ℕ} {r C : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
    {f : ℕ → ℝ} (hbd : ∀ i ∈ Finset.Icc 1 L, i ≤ i₀ → f i ≤ C * r ^ (i₀ - i)) :
    ∑ i ∈ (Finset.Icc 1 L).filter (fun i ↦ i ≤ i₀), f i ≤ C / (1 - r) := by
  let φ : ℕ → ℕ := fun i ↦ i₀ - i
  have hinj : Set.InjOn φ ↑((Finset.Icc 1 L).filter (fun i ↦ i ≤ i₀)) := by
    intro a ha b hb hab
    have ha_le := (Finset.mem_filter.mp ha).2
    have hb_le := (Finset.mem_filter.mp hb).2
    dsimp [φ] at hab; omega
  have hsub : ((Finset.Icc 1 L).filter (fun i ↦ i ≤ i₀)).image φ ⊆ Finset.range (i₀ + 1) := by
    intro m hm; rcases Finset.mem_image.mp hm with ⟨i, _, rfl⟩
    exact Finset.mem_range.mpr (by dsimp [φ]; omega)
  calc ∑ i ∈ (Finset.Icc 1 L).filter (fun i ↦ i ≤ i₀), f i
      ≤ ∑ i ∈ (Finset.Icc 1 L).filter (fun i ↦ i ≤ i₀), C * r ^ (φ i) :=
        Finset.sum_le_sum fun i hi ↦ hbd i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2
    _ = C * ∑ m ∈ ((Finset.Icc 1 L).filter (fun i ↦ i ≤ i₀)).image φ, r ^ m := by
        rw [← Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ C * ∑ m ∈ Finset.range (i₀ + 1), r ^ m :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr0 _) hC
    _ ≤ C * (1 / (1 - r)) := mul_le_mul_of_nonneg_left (sum_geom_le_of_lt_one hr0 hr1 _) hC
    _ = C / (1 - r) := mul_one_div C (1 - r)

private lemma sum_filter_gt_geom {L i₀ : ℕ} {r C : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (hC : 0 ≤ C)
    {f : ℕ → ℝ} (hbd : ∀ i ∈ Finset.Icc 1 L, i₀ < i → f i ≤ C * r ^ (i - i₀)) :
    ∑ i ∈ (Finset.Icc 1 L).filter (fun i ↦ ¬ i ≤ i₀), f i ≤ C / (1 - r) := by
  let φ : ℕ → ℕ := fun i ↦ i - i₀
  have hinj : Set.InjOn φ ↑((Finset.Icc 1 L).filter (fun i ↦ ¬ i ≤ i₀)) := by
    intro a ha b hb hab
    have ha_gt := not_le.mp (Finset.mem_filter.mp ha).2
    have hb_gt := not_le.mp (Finset.mem_filter.mp hb).2
    dsimp [φ] at hab; omega
  have hsub : ((Finset.Icc 1 L).filter (fun i ↦ ¬ i ≤ i₀)).image φ ⊆ Finset.range (L + 1) := by
    intro m hm; rcases Finset.mem_image.mp hm with ⟨i, hi, rfl⟩
    have hiL := (Finset.mem_Icc.mp (Finset.mem_filter.mp hi).1).2
    exact Finset.mem_range.mpr (by dsimp [φ]; omega)
  calc ∑ i ∈ (Finset.Icc 1 L).filter (fun i ↦ ¬ i ≤ i₀), f i
      ≤ ∑ i ∈ (Finset.Icc 1 L).filter (fun i ↦ ¬ i ≤ i₀), C * r ^ (φ i) :=
        Finset.sum_le_sum fun i hi ↦
          hbd i (Finset.mem_filter.mp hi).1 (not_le.mp (Finset.mem_filter.mp hi).2)
    _ = C * ∑ m ∈ ((Finset.Icc 1 L).filter (fun i ↦ ¬ i ≤ i₀)).image φ, r ^ m := by
        rw [← Finset.mul_sum, Finset.sum_image hinj]
    _ ≤ C * ∑ m ∈ Finset.range (L + 1), r ^ m :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hr0 _) hC
    _ ≤ C * (1 / (1 - r)) := mul_le_mul_of_nonneg_left (sum_geom_le_of_lt_one hr0 hr1 _) hC
    _ = C / (1 - r) := mul_one_div C (1 - r)

/-- Explicit constant `2 / (1 - 2^{-1/4})` bounding `∑_{i=1}^L b_i / n^{1/4}`. -/
def chainWidthSumConst : ℝ := 2 / (1 - (2 : ℝ) ^ (-1 / 4 : ℝ))

lemma chainWidthSumConst_def : chainWidthSumConst = 2 / (1 - (2 : ℝ) ^ (-1 / 4 : ℝ)) := by rfl

lemma two_lt_chainWidthSumConst : 2 < chainWidthSumConst := by
  rw [chainWidthSumConst_def]
  have hr_pos : 0 < (2 : ℝ) ^ (-1 / 4 : ℝ) := Real.rpow_pos_of_pos two_pos _
  have hr_lt : (2 : ℝ) ^ (-1 / 4 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  rw [lt_div_iff₀ (sub_pos.mpr hr_lt)]
  linarith

/-- Total chaining width bound `∑_{i=1}^L b_i ≤ C_b · n^{1/4}`. -/
theorem sum_chainWidth_le (n : ℕ) :
    ∑ i ∈ Finset.Icc 1 (chainLevels n), chainWidth n i ≤
      chainWidthSumConst * (n : ℝ) ^ (1 / 4 : ℝ) := by
  classical
  simp_rw [chainWidth_def, ← Finset.mul_sum]
  rw [mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  let i₀ := chainPeakLevel n
  let r : ℝ := (2 : ℝ) ^ (-1 / 4 : ℝ)
  have hr0 : 0 ≤ r := (Real.rpow_pos_of_pos two_pos _).le
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (chainLevels n)) (fun i ↦ i ≤ i₀)]
  have h1 := sum_filter_le_geom (L := chainLevels n) (i₀ := i₀) hr0 hr1 zero_le_one
    (f := fun i ↦ (2 : ℝ) ^ (-|(i : ℝ) - (i₀ : ℝ)| / 4)) fun i _ hi_le ↦ by
      have habs : |(i : ℝ) - (i₀ : ℝ)| = ((i₀ - i : ℕ) : ℝ) := by
        rw [Nat.cast_sub hi_le, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi_le))]
      rw [one_mul, habs, ← Real.rpow_natCast r, ← Real.rpow_mul two_pos.le]
      exact le_of_eq (by congr 1; ring)
  have h2 := sum_filter_gt_geom (L := chainLevels n) (i₀ := i₀) hr0 hr1 zero_le_one
    (f := fun i ↦ (2 : ℝ) ^ (-|(i : ℝ) - (i₀ : ℝ)| / 4)) fun i _ hi_gt ↦ by
      have habs : |(i : ℝ) - (i₀ : ℝ)| = ((i - i₀ : ℕ) : ℝ) := by
        rw [Nat.cast_sub hi_gt.le, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hi_gt.le))]
      rw [one_mul, habs, ← Real.rpow_natCast r, ← Real.rpow_mul two_pos.le]
      exact le_of_eq (by congr 1; ring)
  rw [chainWidthSumConst_def]
  calc _ ≤ 1 / (1 - r) + 1 / (1 - r) := add_le_add h1 h2
    _ = 2 / (1 - r) := by ring

/-- Explicit constant bounding `(1 / n) ∑_{i=1}^L 4^i c(b_i² / δ_{i-1})`. -/
def chainLevelSumConst : ℝ :=
  4 * ((2 + 48 * 64 ^ 4) / (1 - (2 : ℝ) ^ (-1 / 2 : ℝ)))

lemma chainLevelSumConst_def :
    chainLevelSumConst = 4 * ((2 + 48 * 64 ^ 4) / (1 - (2 : ℝ) ^ (-1 / 2 : ℝ))) := by rfl

lemma chainLevelSumConst_pos : 0 < chainLevelSumConst := by
  rw [chainLevelSumConst_def]
  have hr_lt : (2 : ℝ) ^ (-1 / 2 : ℝ) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hden : 0 < 1 - (2 : ℝ) ^ (-1 / 2 : ℝ) := sub_pos.mpr hr_lt
  positivity

private lemma level_cost_single_le {n : ℕ} (hn : 0 < n) {i : ℕ}
    (hi : i ∈ Finset.Icc 1 (chainLevels n)) :
    (4 : ℝ) ^ i * slabCostProfile ((chainWidth n i) ^ 2 / chainScale n (i - 1)) ≤
      4 * (n : ℝ) * ((4 : ℝ) ^ ((i : ℝ) - (chainPeakLevel n : ℝ)) *
        slabCostProfile ((2 : ℝ) ^
          (((i : ℝ) - (chainPeakLevel n : ℝ)) -
            |(i : ℝ) - (chainPeakLevel n : ℝ)| / 2 - 1))) := by
  rcases Finset.mem_Icc.mp hi with ⟨hi1, _⟩
  set i₀ := chainPeakLevel n
  set j : ℝ := (i : ℝ) - (i₀ : ℝ)
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  have h4i_le : (4 : ℝ) ^ i ≤ 4 * (n : ℝ) * (4 : ℝ) ^ j := by
    have hpow_lt := two_pow_chainPeakLevel_lt_two_mul_sqrt hn
    have hsq : ((2 : ℝ) ^ i₀) ^ 2 ≤ (2 * Real.sqrt n) ^ 2 :=
      sq_le_sq' (by linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) i₀]) hpow_lt.le
    have h4i₀ : (4 : ℝ) ^ (i₀ : ℝ) ≤ 4 * (n : ℝ) := by
      rw [Real.rpow_natCast]
      calc (4 : ℝ) ^ i₀ = ((2 : ℝ) ^ i₀) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        _ ≤ (2 * Real.sqrt n) ^ 2 := hsq
        _ = 4 * (n : ℝ) := by rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]; ring
    calc (4 : ℝ) ^ i = (4 : ℝ) ^ (j + (i₀ : ℝ)) := by
          rw [← Real.rpow_natCast]; congr 1; dsimp [j]; ring
      _ = (4 : ℝ) ^ j * (4 : ℝ) ^ (i₀ : ℝ) := Real.rpow_add (by norm_num) j _
      _ ≤ (4 : ℝ) ^ j * (4 * (n : ℝ)) :=
          mul_le_mul_of_nonneg_left h4i₀ (Real.rpow_pos_of_pos (by norm_num) j).le
      _ = 4 * (n : ℝ) * (4 : ℝ) ^ j := by ring
  have hbi_sq : (chainWidth n i) ^ 2 = Real.sqrt n * (2 : ℝ) ^ (-|j| / 2) := by
    rw [chainWidth_def, mul_pow]
    congr 1
    · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    · rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul two_pos.le]
      congr 1; dsimp [j]; ring
  have hscale_le : chainScale n (i - 1) ≤ 2 * Real.sqrt n * (2 : ℝ) ^ (-j) := by
    rw [chainScale_pred_eq n hi1]
    have h1mc : (2 : ℝ) ^ (1 - (i : ℝ)) = 2 * (2 : ℝ) ^ (-(i₀ : ℝ)) * (2 : ℝ) ^ (-j) := by
      rw [show (1 - (i : ℝ)) = 1 + (-(i₀ : ℝ) + -j) by dsimp [j]; ring,
        Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one, mul_assoc]
    have hsqrt_le : (n : ℝ) * (2 : ℝ) ^ (-(i₀ : ℝ)) ≤ Real.sqrt n := by
      have hp : Real.sqrt n ≤ (2 : ℝ) ^ (i₀ : ℝ) := by
        rw [Real.rpow_natCast]; exact sqrt_le_two_pow_chainPeakLevel n
      rw [Real.rpow_neg two_pos.le, ← div_eq_mul_inv,
        div_le_iff₀ (Real.rpow_pos_of_pos two_pos _)]
      calc (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (Nat.cast_nonneg n)).symm
        _ ≤ Real.sqrt n * (2 : ℝ) ^ (i₀ : ℝ) := mul_le_mul_of_nonneg_left hp hsqrt_pos.le
    rw [h1mc]
    calc (n : ℝ) * (2 * (2 : ℝ) ^ (-(i₀ : ℝ)) * (2 : ℝ) ^ (-j))
        = 2 * ((n : ℝ) * (2 : ℝ) ^ (-(i₀ : ℝ))) * (2 : ℝ) ^ (-j) := by ring
      _ ≤ 2 * Real.sqrt n * (2 : ℝ) ^ (-j) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_le two_pos.le)
            (Real.rpow_pos_of_pos two_pos _).le
  have hquot_ge : (2 : ℝ) ^ (j - |j| / 2 - 1) ≤ (chainWidth n i) ^ 2 / chainScale n (i - 1) := by
    have hrew : (2 : ℝ) ^ (j - |j| / 2 - 1) =
        (Real.sqrt n * (2 : ℝ) ^ (-|j| / 2)) / (2 * Real.sqrt n * (2 : ℝ) ^ (-j)) := by
      have hne : Real.sqrt n ≠ 0 := hsqrt_pos.ne'
      rw [show j - |j| / 2 - 1 = (-|j| / 2 + -1) - (-j) by ring,
        Real.rpow_sub two_pos, Real.rpow_add two_pos,
        show (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 by norm_num]
      field_simp [hne]
    rw [hrew, hbi_sq]
    exact div_le_div_of_nonneg_left (by positivity) (chainScale_pos hn (i - 1)) hscale_le
  have hw₁_pos : 0 < (2 : ℝ) ^ (j - |j| / 2 - 1) := Real.rpow_pos_of_pos two_pos _
  have hw₂_pos : 0 < (chainWidth n i) ^ 2 / chainScale n (i - 1) :=
    lt_of_lt_of_le hw₁_pos hquot_ge
  calc (4 : ℝ) ^ i * slabCostProfile ((chainWidth n i) ^ 2 / chainScale n (i - 1))
      ≤ (4 * (n : ℝ) * (4 : ℝ) ^ j) * slabCostProfile ((2 : ℝ) ^ (j - |j| / 2 - 1)) :=
        mul_le_mul h4i_le (antitoneOn_slabCostProfile hw₁_pos hw₂_pos hquot_ge)
          (slabCostProfile_nonneg hw₂_pos.le) (by positivity)
    _ = 4 * (n : ℝ) * ((4 : ℝ) ^ j * slabCostProfile ((2 : ℝ) ^ (j - |j| / 2 - 1))) := by ring

private lemma level_cost_neg_term_le (m : ℕ) :
    (4 : ℝ) ^ (-(m : ℝ)) *
      slabCostProfile ((2 : ℝ) ^ (-(m : ℝ) - |-(m : ℝ)| / 2 - 1)) ≤
      2 * ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ m := by
  have habs : |-(m : ℝ)| = (m : ℝ) := by rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg m)]
  set w : ℝ := (2 : ℝ) ^ (-(m : ℝ) - |-(m : ℝ)| / 2 - 1)
  have hw_pos : 0 < w := Real.rpow_pos_of_pos two_pos _
  have hcost : slabCostProfile w ≤ 1 / w := by
    rw [slabCostProfile_apply]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr (by linarith))
  have hprod : (4 : ℝ) ^ (-(m : ℝ)) * (1 / w) = 2 * ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ m := by
    have h4 : (4 : ℝ) ^ (-(m : ℝ)) = (2 : ℝ) ^ (-2 * (m : ℝ)) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
      congr 1; ring
    have hw_inv : 1 / w = 2 * (2 : ℝ) ^ (3 * (m : ℝ) / 2) := by
      dsimp [w]
      rw [habs, one_div, ← Real.rpow_neg two_pos.le,
        show -(-(m : ℝ) - (m : ℝ) / 2 - 1) = 1 + 3 * (m : ℝ) / 2 by ring,
        Real.rpow_add two_pos, Real.rpow_one]
    rw [h4, hw_inv, ← mul_assoc, mul_comm ((2 : ℝ) ^ (-2 * (m : ℝ))) 2, mul_assoc,
      ← Real.rpow_add two_pos, ← Real.rpow_natCast ((2 : ℝ) ^ (-1 / 2 : ℝ)) m,
      ← Real.rpow_mul two_pos.le]
    congr 2; ring
  calc (4 : ℝ) ^ (-(m : ℝ)) * slabCostProfile w
      ≤ (4 : ℝ) ^ (-(m : ℝ)) * (1 / w) :=
        mul_le_mul_of_nonneg_left hcost (Real.rpow_pos_of_pos (by norm_num) _).le
    _ = 2 * ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ m := hprod

private lemma level_cost_pos_term_le (m : ℕ) :
    (4 : ℝ) ^ (m : ℝ) *
      slabCostProfile ((2 : ℝ) ^ ((m : ℝ) - |(m : ℝ)| / 2 - 1)) ≤
      (48 * 64 ^ 4) * ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ m := by
  have habs : |(m : ℝ)| = (m : ℝ) := abs_of_nonneg (Nat.cast_nonneg m)
  set x : ℝ := (2 : ℝ) ^ ((m : ℝ) / 2) / 64
  have hx_pos : 0 < x := div_pos (Real.rpow_pos_of_pos two_pos _) (by norm_num)
  have hx4_le : x ^ 4 / 24 ≤ Real.exp x := by
    have hsum := Real.sum_le_exp_of_nonneg hx_pos.le 5
    have hmem : (4 : ℕ) ∈ Finset.range 5 := by simp
    have hterm : x ^ 4 / (Nat.factorial 4 : ℝ) ≤
        ∑ k ∈ Finset.range 5, x ^ k / (Nat.factorial k : ℝ) :=
      Finset.single_le_sum (f := fun k : ℕ ↦ x ^ k / (Nat.factorial k : ℝ))
        (fun k _ ↦ by positivity) hmem
    have hfac : (Nat.factorial 4 : ℝ) = 24 := by norm_num [Nat.factorial]
    exact (hfac ▸ hterm).trans hsum
  have hexp_neg : Real.exp (-x) ≤ 24 * 64 ^ 4 * (2 : ℝ) ^ (-2 * (m : ℝ)) := by
    rw [Real.exp_neg]
    refine (inv_anti₀ (by positivity) hx4_le).trans_eq ?_
    have h2m : ((2 : ℝ) ^ ((m : ℝ) / 2)) ^ 4 = (2 : ℝ) ^ (2 * (m : ℝ)) := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((m : ℝ) / 2)) 4, ← Real.rpow_mul two_pos.le]
      congr 1; push_cast; ring
    dsimp [x]
    rw [div_pow, inv_div, div_div_eq_mul_div, h2m, div_eq_mul_inv,
      ← Real.rpow_neg two_pos.le, neg_mul]
  have hw_eq : (2 : ℝ) ^ ((m : ℝ) - |(m : ℝ)| / 2 - 1) = (2 : ℝ) ^ ((m : ℝ) / 2) / 2 := by
    rw [habs, show (m : ℝ) - (m : ℝ) / 2 - 1 = (m : ℝ) / 2 + (-1 : ℝ) by ring,
      Real.rpow_add two_pos]
    norm_num; ring
  have h1w : (4 : ℝ) ^ (m : ℝ) * (1 / ((2 : ℝ) ^ ((m : ℝ) / 2) / 2)) =
      2 * (2 : ℝ) ^ (3 * (m : ℝ) / 2) := by
    have h4 : (4 : ℝ) ^ (m : ℝ) = (2 : ℝ) ^ (2 * (m : ℝ)) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul two_pos.le]
    rw [h4, one_div_div,
      show 2 / (2 : ℝ) ^ ((m : ℝ) / 2) = 2 * (2 : ℝ) ^ (-((m : ℝ) / 2)) by
        rw [Real.rpow_neg two_pos.le, div_eq_mul_inv],
      show (2 : ℝ) ^ (2 * (m : ℝ)) * (2 * (2 : ℝ) ^ (-((m : ℝ) / 2))) =
        2 * ((2 : ℝ) ^ (2 * (m : ℝ)) * (2 : ℝ) ^ (-((m : ℝ) / 2))) by ring,
      ← Real.rpow_add two_pos]
    congr 2; ring
  have hexp_arg : -((2 : ℝ) ^ ((m : ℝ) / 2) / 2) / 32 = -x := by dsimp [x]; ring
  rw [slabCostProfile_apply, hw_eq, hexp_arg, ← mul_assoc, h1w]
  have h2half : (2 : ℝ) ^ (3 * (m : ℝ) / 2) * (2 : ℝ) ^ (-2 * (m : ℝ)) =
      ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ m := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_natCast ((2 : ℝ) ^ (-1 / 2 : ℝ)) m,
      ← Real.rpow_mul two_pos.le]
    congr 1; ring
  calc 2 * (2 : ℝ) ^ (3 * (m : ℝ) / 2) * Real.exp (-x)
      ≤ 2 * (2 : ℝ) ^ (3 * (m : ℝ) / 2) * (24 * 64 ^ 4 * (2 : ℝ) ^ (-2 * (m : ℝ))) :=
        mul_le_mul_of_nonneg_left hexp_neg (by positivity)
    _ = (48 * 64 ^ 4) * ((2 : ℝ) ^ (3 * (m : ℝ) / 2) * (2 : ℝ) ^ (-2 * (m : ℝ))) := by ring
    _ = (48 * 64 ^ 4) * ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ m := by rw [h2half]

/-- Two-regime geometric level-cost bound
`∑_{i=1}^L 4^i c(b_i² / δ_{i-1}) ≤ C_level · n`. -/
theorem sum_level_cost_chainWidth_le {n : ℕ} (hn : 0 < n) :
    ∑ i ∈ Finset.Icc 1 (chainLevels n),
      (4 : ℝ) ^ i * slabCostProfile ((chainWidth n i) ^ 2 / chainScale n (i - 1)) ≤
      chainLevelSumConst * (n : ℝ) := by
  classical
  let i₀ := chainPeakLevel n
  let q : ℝ := (2 : ℝ) ^ (-1 / 2 : ℝ)
  have hq0 : 0 ≤ q := (Real.rpow_pos_of_pos two_pos _).le
  have hq1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  let g : ℝ → ℝ := fun j ↦ (4 : ℝ) ^ j * slabCostProfile ((2 : ℝ) ^ (j - |j| / 2 - 1))
  have hstep1 : ∑ i ∈ Finset.Icc 1 (chainLevels n),
      (4 : ℝ) ^ i * slabCostProfile ((chainWidth n i) ^ 2 / chainScale n (i - 1)) ≤
      4 * (n : ℝ) * ∑ i ∈ Finset.Icc 1 (chainLevels n), g ((i : ℝ) - (i₀ : ℝ)) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i hi ↦ level_cost_single_le hn hi
  refine hstep1.trans ?_
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 (chainLevels n)) (fun i ↦ i ≤ i₀)]
  have hneg := sum_filter_le_geom (L := chainLevels n) (i₀ := i₀) (C := 2) hq0 hq1 two_pos.le
    (f := fun i ↦ g ((i : ℝ) - (i₀ : ℝ))) fun i _ hi_le ↦ by
      have hj : (i : ℝ) - (i₀ : ℝ) = -((i₀ - i : ℕ) : ℝ) := by rw [Nat.cast_sub hi_le]; ring
      simpa [g, q, hj] using level_cost_neg_term_le (i₀ - i)
  have hpos := sum_filter_gt_geom (L := chainLevels n) (i₀ := i₀) (C := 48 * 64 ^ 4)
    hq0 hq1 (by positivity)
    (f := fun i ↦ g ((i : ℝ) - (i₀ : ℝ))) fun i _ hi_gt ↦ by
      have hj : (i : ℝ) - (i₀ : ℝ) = ((i - i₀ : ℕ) : ℝ) := by rw [Nat.cast_sub hi_gt.le]
      simpa [g, q, hj] using level_cost_pos_term_le (i - i₀)
  rw [chainLevelSumConst_def]
  calc 4 * (n : ℝ) * (_ + _)
      ≤ 4 * (n : ℝ) * (2 / (1 - q) + (48 * 64 ^ 4) / (1 - q)) :=
        mul_le_mul_of_nonneg_left (add_le_add hneg hpos) (by positivity)
    _ = 4 * ((2 + 48 * 64 ^ 4) / (1 - q)) * (n : ℝ) := by ring

/-! ### 4. Scaling and Halfplane Discrepancy Body Energy (`main.tex:459-470`, `546-560`) -/

private lemma exists_smooth_compactSupport_rescale {n : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) {b D : ℝ} (hb : 0 < b) (hD : 0 < D)
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hsupp : HasCompactSupport ψ)
    (hint : ∫ z, ψ z ^ 2 = 1) (htsupp : tsupport ψ ⊆ halfplaneBody p b) :
    ∃ ψ_D : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ ψ_D ∧ HasCompactSupport ψ_D ∧ (∫ z, ψ_D z ^ 2 = 1) ∧
      tsupport ψ_D ⊆ halfplaneBody p D ∧
      gradEnergy ψ_D = (b / D) ^ 2 * gradEnergy ψ := by
  set s : ℝ := b / D
  have hs : 0 < s := div_pos hb hD
  set c : ℝ := s ^ ((n : ℝ) / 2)
  have hc : 0 < c := Real.rpow_pos_of_pos hs _
  have hc_sq : c ^ 2 = s ^ n := by
    dsimp [c]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hs.le]
    push_cast
    rw [div_mul_cancel₀ _ two_ne_zero, Real.rpow_natCast]
  let ψ_D : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ c * ψ (s • z)
  have hsmul_smooth : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin n) ↦ s • z) :=
    contDiff_id.const_smul s
  have hψD_smooth : ContDiff ℝ ∞ ψ_D := contDiff_const.mul (hψ.comp hsmul_smooth)
  have htsupp_sub : tsupport ψ_D ⊆ {z | s • z ∈ tsupport ψ} := by
    refine closure_minimal ?_ ((isClosed_tsupport ψ).preimage (continuous_id.const_smul s))
    intro z hz
    rw [Function.mem_support] at hz
    exact subset_tsupport ψ (Function.mem_support.mpr fun h0 ↦ hz (by simp [ψ_D, h0]))
  have hψD_compact : HasCompactSupport ψ_D := by
    refine IsCompact.of_isClosed_subset
      (hsupp.image (continuous_id.const_smul s⁻¹))
      (isClosed_tsupport ψ_D) fun z hz ↦ ⟨s • z, htsupp_sub hz, inv_smul_smul₀ hs.ne' z⟩
  have hψD_body : tsupport ψ_D ⊆ halfplaneBody p D := by
    intro z hz
    have hsz := htsupp (htsupp_sub hz)
    rw [mem_halfplaneBody_iff] at hsz ⊢
    intro F hF
    have hF_le := hsz F hF
    rw [inner_smul_right, abs_mul, abs_of_pos hs] at hF_le
    exact le_of_mul_le_mul_left (hF_le.trans_eq (div_mul_cancel₀ b hD.ne').symm) hs
  have hψD_int : ∫ z, ψ_D z ^ 2 = 1 := by
    have hrew : (fun z ↦ ψ_D z ^ 2) = fun z ↦ s ^ n * (ψ (s • z)) ^ 2 := by
      ext z; dsimp [ψ_D]; rw [mul_pow, hc_sq]
    rw [hrew, integral_const_mul,
      volume.integral_comp_smul_of_nonneg (fun z ↦ ψ z ^ 2) s (hR := hs.le),
      finrank_euclideanSpace_fin, smul_eq_mul, hint, mul_one,
      mul_inv_cancel₀ (pow_ne_zero n hs.ne')]
  have hψD_energy : gradEnergy ψ_D = s ^ 2 * gradEnergy ψ := by
    rw [gradEnergy_def, gradEnergy_def]
    have hgrad_sq : ∀ z, ‖gradient ψ_D z‖ ^ 2 = s ^ n * s ^ 2 * ‖gradient ψ (s • z)‖ ^ 2 := by
      intro z
      have hd_ψ : DifferentiableAt ℝ ψ (s • z) :=
        (hψ.differentiable (by simp)).differentiableAt
      have hd_all : HasFDerivAt ψ_D
          (c • ((fderiv ℝ ψ (s • z)).comp (s • ContinuousLinearMap.id ℝ _))) z :=
        (hd_ψ.hasFDerivAt.comp z ((hasFDerivAt_id z).const_smul s)).const_mul c
      have hclm : c • ((fderiv ℝ ψ (s • z)).comp (s • ContinuousLinearMap.id ℝ _)) =
          (c * s) • fderiv ℝ ψ (s • z) := by
        ext v
        simp only [smul_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, map_smul, smul_eq_mul]
        ring
      rw [TauCeti.norm_gradient_eq_norm_fderiv, TauCeti.norm_gradient_eq_norm_fderiv,
        hd_all.fderiv, hclm, norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hc hs),
        mul_pow, mul_pow, hc_sq]
    simp_rw [hgrad_sq, integral_const_mul,
      volume.integral_comp_smul_of_nonneg (fun z ↦ ‖gradient ψ z‖ ^ 2) s (hR := hs.le),
      finrank_euclideanSpace_fin, smul_eq_mul]
    have hsn : s ^ n ≠ 0 := pow_ne_zero n hs.ne'
    field_simp [hsn]
  exact ⟨ψ_D, hψD_smooth, hψD_compact, hψD_int, hψD_body, hψD_energy⟩

/-- Explicit absolute constant `C₂ > 0` in the halfplane Fisher-energy bound. -/
def halfplaneEnergyConst : ℝ :=
  chainWidthSumConst ^ 2 *
    (1 / 4 + chainSlabConst * (1 + chainPackingConst * chainLevelSumConst))

lemma one_le_halfplaneEnergyConst : 1 ≤ halfplaneEnergyConst := by
  rw [halfplaneEnergyConst]
  have hcw : 2 < chainWidthSumConst := two_lt_chainWidthSumConst
  have hsq : 4 < chainWidthSumConst ^ 2 := by nlinarith
  have hextra : 0 < chainSlabConst * (1 + chainPackingConst * chainLevelSumConst) :=
    mul_pos chainSlabConst_pos
      (add_pos zero_lt_one (mul_pos chainPackingConst_pos chainLevelSumConst_pos))
  nlinarith

lemma halfplaneEnergyConst_pos : 0 < halfplaneEnergyConst :=
  lt_of_lt_of_le zero_lt_one one_le_halfplaneEnergyConst

/-- Explicit-constant Fisher-energy bound for halfplane discrepancy bodies: for every planar point
family `p : Fin n → ℝ²` and `D > 0`, there exists `ψ_D ∈ C_c^∞(ℝⁿ)` supported in `K_D(X)` with
`∫ ψ_D² = 1` and `gradEnergy ψ_D ≤ halfplaneEnergyConst * n^{3/2} / D²`. -/
theorem exists_smooth_compactSupport_halfplaneBody_le {n : ℕ}
    (p : Fin n → EuclideanSpace ℝ (Fin 2)) {D : ℝ} (hD : 0 < D) :
    ∃ ψ_D : EuclideanSpace ℝ (Fin n) → ℝ,
      ContDiff ℝ ∞ ψ_D ∧ HasCompactSupport ψ_D ∧ (∫ z, ψ_D z ^ 2 = 1) ∧
      tsupport ψ_D ⊆ halfplaneBody p D ∧
      gradEnergy ψ_D ≤ halfplaneEnergyConst * (n : ℝ) ^ (3 / 2 : ℝ) / D ^ 2 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · let ψ₀ : EuclideanSpace ℝ (Fin 0) → ℝ := fun _ ↦ 1
    have hsub : tsupport ψ₀ ⊆ halfplaneBody p D := by
      intro z _; rw [mem_halfplaneBody_iff]; intro F _
      rw [Subsingleton.elim z 0, inner_zero_right, abs_zero]; exact hD.le
    have hint : ∫ z, ψ₀ z ^ 2 = 1 := by
      have heq : (fun z : EuclideanSpace ℝ (Fin 0) ↦ ψ₀ z ^ 2) =
          fun z ↦ (gaussianSqrtDensity 0 z) ^ 2 := by
        ext z; rw [Subsingleton.elim z 0, gaussianSqrtDensity_apply]; simp [ψ₀]
      rw [heq]; exact integral_gaussianSqrtDensity_sq 0
    have henergy :
        gradEnergy ψ₀ ≤ halfplaneEnergyConst * ((0 : ℕ) : ℝ) ^ (3 / 2 : ℝ) / D ^ 2 := by
      have hg0 : gradEnergy ψ₀ = 0 := by
        rw [gradEnergy_def]
        have hz : ∀ z : EuclideanSpace ℝ (Fin 0), ‖gradient ψ₀ z‖ ^ 2 = 0 := by
          intro z; rw [TauCeti.norm_gradient_eq_norm_fderiv]; simp [ψ₀]
        simp_rw [hz]; exact integral_zero _ _
      rw [hg0]
      have hpos_c : 0 ≤ halfplaneEnergyConst := halfplaneEnergyConst_pos.le
      positivity
    exact ⟨ψ₀, contDiff_const, HasCompactSupport.of_compactSpace ψ₀, hint, hsub, henergy⟩
  · obtain ⟨ψ, hψ_smooth, hψ_compact, hψ_int, hψ_sub, hψ_energy⟩ :=
      exists_smooth_compactSupport_chainBody_unconditional hn p
        (fun i _ ↦ chainWidth_pos hn i)
    set b : ℝ := ∑ i ∈ Finset.Icc 1 (chainLevels n), chainWidth n i
    have hb_pos : 0 < b :=
      Finset.sum_pos (fun i _ ↦ chainWidth_pos hn i)
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, one_le_chainLevels n⟩⟩
    have hb_le : b ≤ chainWidthSumConst * (n : ℝ) ^ (1 / 4 : ℝ) := sum_chainWidth_le n
    have htsupp_b : tsupport ψ ⊆ halfplaneBody p b :=
      hψ_sub.trans (chainBody_subset_halfplaneBody p fun i _ ↦ (chainWidth_pos hn i).le)
    obtain ⟨ψ_D, h1, h2, h3, h4, h5⟩ :=
      exists_smooth_compactSupport_rescale p hb_pos hD hψ_smooth hψ_compact hψ_int htsupp_b
    refine ⟨ψ_D, h1, h2, h3, h4, ?_⟩
    have hE_le : gradEnergy ψ ≤
        (1 / 4 + chainSlabConst * (1 + chainPackingConst * chainLevelSumConst)) * (n : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left
        (add_le_add (le_refl (n : ℝ))
          (mul_le_mul_of_nonneg_left (sum_level_cost_chainWidth_le hn) chainPackingConst_pos.le))
        chainSlabConst_pos.le
      linarith [hψ_energy]
    have hbsq_le : b ^ 2 ≤ chainWidthSumConst ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      refine (sq_le_sq' (by linarith [hb_pos]) hb_le).trans_eq ?_
      rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (1 / 4 : ℝ)) 2,
        ← Real.rpow_mul (Nat.cast_nonneg n)]
      norm_num
    have hn_rpow : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) = (n : ℝ) ^ (3 / 2 : ℝ) := by
      have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
      calc (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ)
          = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (n : ℝ) ^ (1 / 2 + 1 : ℝ) := (Real.rpow_add hn_pos _ _).symm
        _ = (n : ℝ) ^ (3 / 2 : ℝ) := by norm_num
    rw [h5, div_pow, div_mul_eq_mul_div, halfplaneEnergyConst]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg D)
    calc b ^ 2 * gradEnergy ψ
        ≤ (chainWidthSumConst ^ 2 * (n : ℝ) ^ (1 / 2 : ℝ)) *
            ((1 / 4 + chainSlabConst * (1 + chainPackingConst * chainLevelSumConst)) *
              (n : ℝ)) :=
          mul_le_mul hbsq_le hE_le (gradEnergy_nonneg ψ) (by positivity)
      _ = chainWidthSumConst ^ 2 *
            (1 / 4 + chainSlabConst * (1 + chainPackingConst * chainLevelSumConst)) *
            ((n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ)) := by ring
      _ = chainWidthSumConst ^ 2 *
            (1 / 4 + chainSlabConst * (1 + chainPackingConst * chainLevelSumConst)) *
            (n : ℝ) ^ (3 / 2 : ℝ) := by rw [hn_rpow]

/-- Halfplane discrepancy body energy theorem: there exists an absolute constant `C₂ > 0` such
that for every `n`, every planar point family `p : Fin n → ℝ²`, and every `D > 0`, there exists
a smooth compactly supported function `ψ_D` on `ℝⁿ` satisfying `∫ ψ_D² = 1`,
`tsupport ψ_D ⊆ K_D(X)`, and `ℰ(ψ_D) ≤ C₂ * n^{3/2} / D²`. -/
theorem prop_halfplanes :
    ∃ C₂ > 0, ∀ (n : ℕ) (p : Fin n → EuclideanSpace ℝ (Fin 2)) (D : ℝ), 0 < D →
      ∃ ψ_D : EuclideanSpace ℝ (Fin n) → ℝ,
        ContDiff ℝ ∞ ψ_D ∧ HasCompactSupport ψ_D ∧ (∫ z, ψ_D z ^ 2 = 1) ∧
        tsupport ψ_D ⊆ halfplaneBody p D ∧
        gradEnergy ψ_D ≤ C₂ * (n : ℝ) ^ (3 / 2 : ℝ) / D ^ 2 :=
  ⟨halfplaneEnergyConst, halfplaneEnergyConst_pos, fun _ p _ hD ↦
    exists_smooth_compactSupport_halfplaneBody_le p hD⟩

end

end Papers.arxiv_2610_00375
