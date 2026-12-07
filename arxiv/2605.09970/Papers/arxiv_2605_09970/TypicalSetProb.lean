module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Pham, Hoang Ta, "A Fast Hierarchical
   Splitting Approach for Non-Adaptive Learning of Random Hypergraphs", arXiv:2605.09970 (v2),
   https://arxiv.org/abs/2605.09970. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.RandomHypergraph.Binomial
public import Papers.arxiv_2605_09970.LevelHypergraph
public import Papers.arxiv_2605_09970.TypicalEnvelopes

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finite-Sample Concentration Bounds for Typical Hypergraph Sets

This module proves finite-sample probabilistic concentration inequalities on
`TauCeti.UniformHypergraph.binomialRandomMeasure 3 (Fin (3 ^ L)) q` for every structural parameter
in Definition 1 (`\label{eq:definition-typical-set}`) of Pham and Ta (arXiv:2605.09970v2),
following Appendix B (`\label{sec:appendix_lemm_typical}`):

1. **Expectation and Chernoff bounds for hyperedge counts and defective blocks/pairs**:
   two-sided Chernoff bounds on `#H.edges` (`prob_not_card_edges_bounds`) and power-form
   multiplicative Chernoff bounds on `nu1` (`prob_not_nu1_bound`) and `nu2Upper`
   (`prob_not_nu2Upper_bound`).
2. **Maximum-degree Chernoff and union bounds**:
   power-form multiplicative Chernoff bounds combined with union bounds over blocks and block pairs
   for `deg11Upper` (`prob_not_deg11Upper_bound`), `deg12Upper` (`prob_not_deg12Upper_bound`), and
   `deg21Upper` (`prob_not_deg21Upper_bound`).
3. **Crossing-edge and combined strong-typicality bounds**:
   regime-split Chernoff / Markov bounds for `levelEdgeUpper` (`prob_not_levelEdgeUpper_bound`)
   and the combined union bound `prob_not_isStrongUpperTypical_le` across all levels
   `minLevel mBar ≤ ℓ ≤ L`.

## Main declarations

- `Papers.«arxiv-2605.09970».expectedEdges`: expected hyperedge count `q * n.choose 3`.
- `Papers.«arxiv-2605.09970».prob_not_card_edges_bounds`: two-sided Chernoff bound on `#H.edges`.
- `Papers.«arxiv-2605.09970».prob_not_nu1_bound`,
  `Papers.«arxiv-2605.09970».prob_not_nu2Upper_bound`: defective-block and defective-pair bounds.
- `Papers.«arxiv-2605.09970».prob_not_deg11Upper_bound`,
  `Papers.«arxiv-2605.09970».prob_not_deg12Upper_bound`,
  `Papers.«arxiv-2605.09970».prob_not_deg21Upper_bound`: maximum-degree bounds.
- `Papers.«arxiv-2605.09970».prob_not_levelEdgeUpper_bound`: level-`ℓ` crossing-edge bound.
- `Papers.«arxiv-2605.09970».prob_not_isStrongUpperTypical_le`: combined finite-sample failure
  bound for `IsStrongUpperTypical`.

## Source correspondence

- `appendix.tex`:
  - Section B (`\label{sec:appendix_lemm_typical}`): all declarations in this module.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.UniformHypergraph
open scoped ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2605_09970

/-! ### 1. Combinatorial expectation inequalities for Appendix A -/

section ArithmeticBounds

private lemma six_mul_choose_three : ∀ n : ℕ, 6 * n.choose 3 = n * (n - 1) * (n - 2)
  | 0 => by simp
  | 1 => by decide
  | 2 => by simp
  | m + 3 => by
      have h2 : 2 * (m + 2).choose 2 = (m + 2) * (m + 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 2)).two_dvd
      have hrec : (m + 3).choose 3 = (m + 2).choose 2 + (m + 2).choose 3 :=
        Nat.choose_succ_succ (m + 2) 2
      have ih := six_mul_choose_three (m + 2)
      have hsub1 : m + 3 - 1 = m + 2 := rfl
      have hsub2 : m + 3 - 2 = m + 1 := rfl
      have hsub1' : m + 2 - 1 = m + 1 := rfl
      have hsub2' : m + 2 - 2 = m := rfl
      rw [hsub1, hsub2, hrec]
      rw [hsub1', hsub2'] at ih
      calc 6 * ((m + 2).choose 2 + (m + 2).choose 3)
          = 3 * (2 * (m + 2).choose 2) + 6 * (m + 2).choose 3 := by ring
        _ = 3 * ((m + 2) * (m + 1)) + (m + 2) * (m + 1) * m := by rw [h2, ih]
        _ = (m + 3) * (m + 2) * (m + 1) := by ring

private lemma choose_three_pow_le {g s : ℕ} (hg : 1 ≤ g) :
    g ^ 3 * s.choose 3 ≤ (g * s).choose 3 := by
  suffices h6 : 6 * (g ^ 3 * s.choose 3) ≤ 6 * (g * s).choose 3 by omega
  calc 6 * (g ^ 3 * s.choose 3)
      = g ^ 3 * (6 * s.choose 3) := by ring
    _ = g ^ 3 * (s * (s - 1) * (s - 2)) := by rw [six_mul_choose_three]
    _ = (g * s) * (g * (s - 1)) * (g * (s - 2)) := by ring
    _ ≤ (g * s) * (g * s - 1) * (g * s - 2) := by
        have ha : g * (s - 1) ≤ g * s - 1 := by
          rw [Nat.mul_sub_left_distrib, mul_one]
          exact Nat.sub_le_sub_left hg (g * s)
        have hb : g * (s - 2) ≤ g * s - 2 := by
          rw [Nat.mul_sub_left_distrib]
          exact Nat.sub_le_sub_left (by omega) (g * s)
        exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
    _ = 6 * (g * s).choose 3 := (six_mul_choose_three (g * s)).symm

private lemma nu2_cand_nat_le {g s : ℕ} (hg : 3 ≤ g) (hs : 1 ≤ s) :
    g * (g.choose 2 * (s ^ 2 * (s - 1))) ≤ 3 * (g * s).choose 3 := by
  by_cases hs2 : s < 2
  · have : s = 1 := by omega
    subst this
    simp
  · push Not at hs2
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 3 := ⟨g - 3, by omega⟩
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
    have h1 : 2 * (g' + 3).choose 2 = (g' + 3) * (g' + 2) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (g' + 3)).two_dvd
    suffices h6 : 6 * ((g' + 3) * ((g' + 3).choose 2 * ((s' + 2) ^ 2 * (s' + 2 - 1)))) ≤
        6 * (3 * ((g' + 3) * (s' + 2)).choose 3) by omega
    have hprod : (g' + 3) * (s' + 2) = g' * s' + 2 * g' + 3 * s' + 6 := by ring
    have ha : (g' + 3) * (s' + 1) ≤ (g' + 3) * (s' + 2) - 1 := by
      have h1' : (g' + 3) * (s' + 1) = g' * s' + g' + 3 * s' + 3 := by ring
      rw [hprod, h1']; omega
    have hb : (g' + 2) * (s' + 2) ≤ (g' + 3) * (s' + 2) - 2 := by
      have h1' : (g' + 2) * (s' + 2) = g' * s' + 2 * g' + 2 * s' + 4 := by ring
      rw [hprod, h1']; omega
    have hssub : s' + 2 - 1 = s' + 1 := rfl
    calc 6 * ((g' + 3) * ((g' + 3).choose 2 * ((s' + 2) ^ 2 * (s' + 2 - 1))))
        = 3 * (g' + 3) * (2 * (g' + 3).choose 2) * (s' + 2) ^ 2 * (s' + 1) := by
          rw [hssub]; ring
      _ = 3 * (g' + 3) * ((g' + 3) * (g' + 2)) * (s' + 2) ^ 2 * (s' + 1) := by rw [h1]
      _ = 3 * ((g' + 3) * (s' + 2)) * (((g' + 3) * (s' + 1)) * ((g' + 2) * (s' + 2))) := by ring
      _ ≤ 3 * ((g' + 3) * (s' + 2)) *
            (((g' + 3) * (s' + 2) - 1) * ((g' + 3) * (s' + 2) - 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul ha hb)
      _ = 3 * (((g' + 3) * (s' + 2)) *
            ((g' + 3) * (s' + 2) - 1) * ((g' + 3) * (s' + 2) - 2)) := by ring
      _ = 6 * (3 * ((g' + 3) * (s' + 2)).choose 3) := by
          rw [← six_mul_choose_three ((g' + 3) * (s' + 2))]; ring

private lemma deg11_cand_nat_le {g s : ℕ} (hg : 3 ≤ g) (hs : 1 ≤ s) :
    g ^ 2 * ((g - 1) * (s ^ 2 * (s - 1))) ≤ 6 * (g * s).choose 3 := by
  by_cases hs2 : s < 2
  · have : s = 1 := by omega
    subst this
    simp
  · push Not at hs2
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 3 := ⟨g - 3, by omega⟩
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 2 := ⟨s - 2, by omega⟩
    rw [six_mul_choose_three]
    have hprod : (g' + 3) * (s' + 2) = g' * s' + 2 * g' + 3 * s' + 6 := by ring
    have ha : (g' + 3 - 1) * (s' + 2) ≤ (g' + 3) * (s' + 2) - 2 := by
      have h1' : (g' + 3 - 1) * (s' + 2) = g' * s' + 2 * g' + 2 * s' + 4 := by
        change (g' + 2) * (s' + 2) = _; ring
      rw [hprod, h1']; omega
    have hb : (g' + 3) * (s' + 2 - 1) ≤ (g' + 3) * (s' + 2) - 1 := by
      have h1' : (g' + 3) * (s' + 2 - 1) = g' * s' + g' + 3 * s' + 3 := by
        change (g' + 3) * (s' + 1) = _; ring
      rw [hprod, h1']; omega
    calc (g' + 3) ^ 2 * ((g' + 3 - 1) * ((s' + 2) ^ 2 * (s' + 2 - 1)))
        = ((g' + 3) * (s' + 2)) * ((g' + 3 - 1) * (s' + 2)) * ((g' + 3) * (s' + 2 - 1)) := by ring
      _ ≤ ((g' + 3) * (s' + 2)) * ((g' + 3) * (s' + 2) - 2) * ((g' + 3) * (s' + 2) - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb
      _ = ((g' + 3) * (s' + 2)) * ((g' + 3) * (s' + 2) - 1) * ((g' + 3) * (s' + 2) - 2) := by ring

private lemma deg12_cand_nat_le {g s : ℕ} (hg : 3 ≤ g) (hs : 1 ≤ s) :
    g * ((g - 1).choose 2 * s ^ 3) ≤ 3 * (g * s).choose 3 := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 3 := ⟨g - 3, by omega⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have h1 : 2 * (g' + 3 - 1).choose 2 = (g' + 2) * (g' + 1) := by
    rw [Nat.choose_two_right]
    have hsub1 : g' + 3 - 1 = g' + 2 := rfl
    have hsub2 : g' + 2 - 1 = g' + 1 := rfl
    rw [hsub1, hsub2]
    exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (g' + 2)).two_dvd
  suffices h6 : 6 * ((g' + 3) * ((g' + 3 - 1).choose 2 * (s' + 1) ^ 3)) ≤
      6 * (3 * ((g' + 3) * (s' + 1)).choose 3) by omega
  have hprod : (g' + 3) * (s' + 1) = g' * s' + g' + 3 * s' + 3 := by ring
  have ha : (g' + 2) * (s' + 1) ≤ (g' + 3) * (s' + 1) - 1 := by
    have h1' : (g' + 2) * (s' + 1) = g' * s' + g' + 2 * s' + 2 := by ring
    rw [hprod, h1']; omega
  have hb : (g' + 1) * (s' + 1) ≤ (g' + 3) * (s' + 1) - 2 := by
    have h1' : (g' + 1) * (s' + 1) = g' * s' + g' + s' + 1 := by ring
    rw [hprod, h1']; omega
  calc 6 * ((g' + 3) * ((g' + 3 - 1).choose 2 * (s' + 1) ^ 3))
      = 3 * ((g' + 3) * (2 * (g' + 3 - 1).choose 2) * (s' + 1) ^ 3) := by ring
    _ = 3 * ((g' + 3) * ((g' + 2) * (g' + 1)) * (s' + 1) ^ 3) := by rw [h1]
    _ = 3 * (((g' + 3) * (s' + 1)) * ((g' + 2) * (s' + 1)) * ((g' + 1) * (s' + 1))) := by ring
    _ ≤ 3 * (((g' + 3) * (s' + 1)) *
          ((g' + 3) * (s' + 1) - 1) * ((g' + 3) * (s' + 1) - 2)) :=
        Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.mul_le_mul_left _ ha) hb)
    _ = 6 * (3 * ((g' + 3) * (s' + 1)).choose 3) := by
        rw [← six_mul_choose_three ((g' + 3) * (s' + 1))]; ring

private lemma deg21_cand_nat_le {g s : ℕ} (hg : 3 ≤ g) (hs : 1 ≤ s) (hN13 : 13 ≤ g * s) :
    12 * (g ^ 2 * ((g - 2) * s ^ 3)) ≤ 78 * (g * s).choose 3 := by
  obtain ⟨g', rfl⟩ : ∃ g', g = g' + 3 := ⟨g - 3, by omega⟩
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hprod : (g' + 3) * (s' + 1) = g' * s' + g' + 3 * s' + 3 := by ring
  have ha : (g' + 3 - 2) * (s' + 1) ≤ (g' + 3) * (s' + 1) - 2 := by
    have h1' : (g' + 3 - 2) * (s' + 1) = g' * s' + g' + s' + 1 := by
      change (g' + 1) * (s' + 1) = _; ring
    rw [hprod, h1']; omega
  have hb : 12 * ((g' + 3) * (s' + 1)) ≤ 13 * ((g' + 3) * (s' + 1) - 1) := by omega
  calc 12 * ((g' + 3) ^ 2 * ((g' + 3 - 2) * (s' + 1) ^ 3))
      = (12 * ((g' + 3) * (s' + 1))) * ((g' + 3) * (s' + 1)) * ((g' + 3 - 2) * (s' + 1)) := by
        ring
    _ ≤ (13 * ((g' + 3) * (s' + 1) - 1)) * ((g' + 3) * (s' + 1)) *
          ((g' + 3) * (s' + 1) - 2) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ hb) ha
    _ = 13 * (((g' + 3) * (s' + 1)) *
          ((g' + 3) * (s' + 1) - 1) * ((g' + 3) * (s' + 1) - 2)) := by ring
    _ = 78 * ((g' + 3) * (s' + 1)).choose 3 := by
        rw [← six_mul_choose_three ((g' + 3) * (s' + 1))]; ring

private lemma cube_le_choose_three {n : ℕ} (hn : 6 ≤ n) :
    n ^ 3 ≤ 12 * n.choose 3 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 6 := ⟨n - 6, by omega⟩
  suffices h : (k + 6) ^ 3 ≤ 2 * (6 * (k + 6).choose 3) by omega
  rw [six_mul_choose_three]
  have h1 : k + 6 - 1 = k + 5 := rfl
  have h2 : k + 6 - 2 = k + 4 := rfl
  rw [h1, h2]
  have heq : 2 * ((k + 6) * (k + 5) * (k + 4)) =
      (k + 6) ^ 3 + (k ^ 3 + 12 * k ^ 2 + 40 * k + 24) := by ring
  omega

private lemma choose_three_le_cube {n : ℕ} :
    6 * n.choose 3 ≤ n ^ 3 := by
  rw [six_mul_choose_three]
  exact (Nat.mul_le_mul (Nat.mul_le_mul_left n (Nat.sub_le n 1)) (Nat.sub_le n 2)).trans_eq
    (by ring)

private lemma pow_split_level {L ℓ : ℕ} (hℓL : ℓ ≤ L) :
    3 ^ ℓ * 3 ^ (L - ℓ) = 3 ^ L := by
  rw [← Nat.pow_add, Nat.add_sub_of_le hℓL]

private lemma three_le_pow_of_minLevel {mBar : ℝ} (hm_pos : 0 < mBar)
    (hm2 : 2 ≤ mBar ^ ((1 : ℝ) / 3)) {ℓ : ℕ} (hmin : minLevel mBar ≤ ℓ) : 3 ≤ 3 ^ ℓ := by
  have hpow : (2 : ℝ) ≤ (3 : ℝ) ^ ℓ :=
    hm2.trans ((rpow_one_third_le_three_pow_minLevel hm_pos).trans
      (pow_le_pow_right₀ (by norm_num) hmin))
  have hℓ1 : 1 ≤ ℓ := Nat.pos_of_ne_zero fun h0 ↦ by
    subst h0
    norm_num at hpow
  exact Nat.pow_le_pow_right (by decide : 1 ≤ 3) hℓ1

private lemma mBar_div_pow_sq_le {mBar : ℝ} (hm_pos : 0 < mBar) {ℓ : ℕ}
    (hmin : minLevel mBar ≤ ℓ) :
    mBar / ((3 ^ ℓ : ℕ) : ℝ) ^ 2 ≤ mBar ^ ((1 : ℝ) / 3) := by
  have hg_pos : (0 : ℝ) < ((3 ^ ℓ : ℕ) : ℝ) := by positivity
  have hg_ge : mBar ^ ((1 : ℝ) / 3) ≤ ((3 ^ ℓ : ℕ) : ℝ) := by
    simpa using (rpow_one_third_le_three_pow_minLevel hm_pos).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hmin)
  have hsq : (mBar ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) ≤ ((3 ^ ℓ : ℕ) : ℝ) ^ 2 :=
    pow_le_pow_left₀ (Real.rpow_nonneg hm_pos.le _) hg_ge 2
  have hfac : mBar = mBar ^ ((1 : ℝ) / 3) * (mBar ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le, ← Real.rpow_add hm_pos]
    norm_num
  rw [div_le_iff₀ (sq_pos_of_pos hg_pos)]
  calc mBar = mBar ^ ((1 : ℝ) / 3) * (mBar ^ ((1 : ℝ) / 3)) ^ (2 : ℕ) := hfac
    _ ≤ mBar ^ ((1 : ℝ) / 3) * ((3 ^ ℓ : ℕ) : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hm_pos.le _)

private lemma mBar_div_pow_le {mBar : ℝ} (hm_pos : 0 < mBar) {ℓ : ℕ}
    (hmin : minLevel mBar ≤ ℓ) :
    mBar / ((3 ^ ℓ : ℕ) : ℝ) ≤ mBar ^ ((2 : ℝ) / 3) := by
  have hg_pos : (0 : ℝ) < ((3 ^ ℓ : ℕ) : ℝ) := by positivity
  have hg_ge : mBar ^ ((1 : ℝ) / 3) ≤ ((3 ^ ℓ : ℕ) : ℝ) := by
    simpa using (rpow_one_third_le_three_pow_minLevel hm_pos).trans
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hmin)
  have hprod : mBar ^ ((2 : ℝ) / 3) * mBar ^ ((1 : ℝ) / 3) = mBar := by
    rw [← Real.rpow_add hm_pos]
    norm_num
  rw [div_le_iff₀ hg_pos]
  calc mBar = mBar ^ ((2 : ℝ) / 3) * mBar ^ ((1 : ℝ) / 3) := hprod.symm
    _ ≤ mBar ^ ((2 : ℝ) / 3) * ((3 ^ ℓ : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hg_ge (Real.rpow_nonneg hm_pos.le _)

end ArithmeticBounds

/-! ### 2. Finite-sample concentration bounds on `binomialRandomMeasure` -/

section FiniteSampleBounds

/-- Expected number of hyperedges `mBar = q * n.choose 3` for `n` vertices and edge prob `q`. -/
def expectedEdges (n : ℕ) (q : unitInterval) : ℝ :=
  (q : ℝ) * (n.choose 3 : ℝ)

lemma expectedEdges_def (n : ℕ) (q : unitInterval) :
    expectedEdges n q = (q : ℝ) * (n.choose 3 : ℝ) := rfl

lemma expectedEdges_nonneg (n : ℕ) (q : unitInterval) : 0 ≤ expectedEdges n q :=
  mul_nonneg (unitInterval.nonneg q) (Nat.cast_nonneg _)

private lemma measurable_card_edges_inter {r : ℕ} {V : Type*} [DecidableEq V]
    (S : Finset (Finset V)) :
    Measurable (fun H : UniformHypergraph r V ↦ #(H.edges ∩ S)) := by
  have heq : (fun H : UniformHypergraph r V ↦ #(H.edges ∩ S)) =
      fun H ↦ ∑ e ∈ S, if e ∈ H.edges then (1 : ℕ) else 0 := by
    ext H
    have hfilt : H.edges ∩ S = S.filter (fun e ↦ e ∈ H.edges) := by
      ext e; simp [and_comm]
    rw [hfilt, Finset.card_filter]
  rw [heq]
  exact Finset.measurable_sum S fun e _ ↦
    Measurable.ite (measurableSet_setOfPred.mpr (measurable_mem_edges e))
      measurable_const measurable_const

private lemma integrable_card_edges_inter {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : unitInterval) (S : Finset (Finset V)) :
    Integrable (fun H : UniformHypergraph r V ↦ (#(H.edges ∩ S) : ℝ))
      (binomialRandomMeasure r V p) := by
  refine Integrable.of_bound
    ((Measurable.of_discrete.comp (measurable_card_edges_inter S)).aestronglyMeasurable) (#S : ℝ)
    (Eventually.of_forall fun H ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (Finset.card_le_card Finset.inter_subset_right)

lemma prob_not_card_edges_bounds (n : ℕ) (q : unitInterval) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (binomialRandomMeasure 3 (Fin n) q).real
      {H : UniformHypergraph 3 (Fin n) |
        ¬ ((1 - ε) * expectedEdges n q ≤ (#H.edges : ℝ) ∧
          (#H.edges : ℝ) ≤ (1 + ε) * expectedEdges n q)} ≤
      Real.exp (-expectedEdges n q * ε ^ 2 / 2) +
        Real.exp (-expectedEdges n q * ε ^ 2 / 3) := by
  let P := binomialRandomMeasure 3 (Fin n) q
  let mBar := expectedEdges n q
  have hlaw : HasLaw (fun H : UniformHypergraph 3 (Fin n) ↦ #H.edges)
      (ProbabilityTheory.binomial (n.choose 3) q) P := by
    simpa [Fintype.card_fin] using hasLaw_card_edges_binomialRandomMeasure 3 (Fin n) q
  have hsub : {H : UniformHypergraph 3 (Fin n) |
      ¬ ((1 - ε) * mBar ≤ (#H.edges : ℝ) ∧ (#H.edges : ℝ) ≤ (1 + ε) * mBar)} ⊆
      {H | (#H.edges : ℝ) ≤ (1 - ε) * mBar} ∪ {H | (1 + ε) * mBar ≤ (#H.edges : ℝ)} := by
    intro H hH
    simp only [Set.mem_ofPred_eq, not_and_or, not_le] at hH
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    rcases hH with hlow | hhi
    · exact Or.inl hlow.le
    · exact Or.inr hhi.le
  have h1 := measureReal_le_one_sub_mul_le_exp_of_hasLaw_binomial hlaw hε0.le
  have h2 := measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial hlaw hε0.le hε1
  have hm_eq : (q : ℝ) * ((n.choose 3 : ℕ) : ℝ) = mBar := rfl
  rw [hm_eq] at h1 h2
  exact (measureReal_mono hsub).trans ((measureReal_union_le _ _).trans (add_le_add h1 h2))

private lemma one_sub_pow_le_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    1 - (1 - q) ^ n ≤ q * n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1
      have hpow_le : (1 - q) ^ n ≤ 1 := pow_le_one₀ h1q (by linarith)
      calc 1 - (1 - q) ^ (n + 1)
          = (1 - (1 - q) ^ n) + q * (1 - q) ^ n := by ring
        _ ≤ q * n + q * 1 := add_le_add ih (mul_le_mul_of_nonneg_left hpow_le hq0)
        _ = q * ((n + 1 : ℕ) : ℝ) := by push_cast; ring

private lemma nu1_ind_setup (L ℓ : ℕ) (hℓL : ℓ ≤ L) (q : unitInterval) :
    let S : Fin (3 ^ ℓ) → Finset (Finset (Fin (3 ^ L))) :=
      fun u ↦ (blockSet L ℓ u).powersetCard 3
    let Z : Fin (3 ^ ℓ) → UniformHypergraph 3 (Fin (3 ^ L)) → ℝ :=
      fun u H ↦ if 1 ≤ #(H.edges ∩ S u) then 1 else 0
    (∀ H, (nu1 H ℓ : ℝ) = ∑ u : Fin (3 ^ ℓ), Z u H) ∧
    (∀ u, Measurable (Z u)) ∧
    (∀ u, ∀ H, Z u H ∈ Set.Icc (0 : ℝ) 1) ∧
    iIndepFun Z (binomialRandomMeasure 3 (Fin (3 ^ L)) q) ∧
    (∑ u : Fin (3 ^ ℓ), ∫ H, Z u H ∂(binomialRandomMeasure 3 (Fin (3 ^ L)) q) ≤
      expectedEdges (3 ^ L) q / ((3 ^ ℓ : ℕ) : ℝ) ^ 2) := by
  classical
  intro S Z
  let P := binomialRandomMeasure 3 (Fin (3 ^ L)) q
  have hZ_eq : ∀ H : UniformHypergraph 3 (Fin (3 ^ L)),
      (nu1 H ℓ : ℝ) = ∑ u : Fin (3 ^ ℓ), Z u H := by
    intro H
    rw [nu1_def]
    have hiff : ∀ u : Fin (3 ^ ℓ), IsDefectiveBlock H ℓ u ↔ 1 ≤ #(H.edges ∩ S u) := by
      intro u
      rw [isDefectiveBlock_def, Finset.one_le_card]
      refine ⟨fun ⟨e, heH, hesub⟩ ↦ ⟨e, Finset.mem_inter.mpr
        ⟨heH, Finset.mem_powersetCard.mpr ⟨hesub, H.edge_card e heH⟩⟩⟩,
        fun ⟨e, he⟩ ↦ ⟨e, (Finset.mem_inter.mp he).1,
          (Finset.mem_powersetCard.mp (Finset.mem_inter.mp he).2).1⟩⟩
    have hcard_eq : #(Finset.univ.filter (fun i : Fin (3 ^ ℓ) ↦ IsDefectiveBlock H ℓ i)) =
        #(Finset.univ.filter (fun i : Fin (3 ^ ℓ) ↦ 1 ≤ #(H.edges ∩ S i))) := by
      congr 1
      exact Finset.filter_congr fun u _ ↦ hiff u
    rw [hcard_eq, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    dsimp only [Z]
    split_ifs <;> simp
  have hZ_meas : ∀ u : Fin (3 ^ ℓ), Measurable (Z u) := fun u ↦
    (Measurable.of_discrete (f := fun k : ℕ ↦ if 1 ≤ k then (1 : ℝ) else 0)).comp
      (measurable_card_edges_inter (S u))
  have hZ_01 : ∀ u : Fin (3 ^ ℓ), ∀ H, Z u H ∈ Set.Icc (0 : ℝ) 1 := fun u H ↦ by
    dsimp only [Z]
    split_ifs <;> simp
  have hS_disj : Pairwise (Function.onFun Disjoint S) := fun u₁ u₂ hu ↦ by
    rw [Function.onFun, Finset.disjoint_left]
    intro e he₁ he₂
    obtain ⟨hsub₁, hcard₁⟩ := Finset.mem_powersetCard.mp he₁
    obtain ⟨hsub₂, _⟩ := Finset.mem_powersetCard.mp he₂
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < #e)
    exact Finset.disjoint_left.mp (disjoint_blockSet L ℓ hu) (hsub₁ hv) (hsub₂ hv)
  have hZ_indep : iIndepFun Z P := by
    have hind := iIndepFun_edges_inter_binomialRandomMeasure (r := 3) q hS_disj
    exact hind.comp (fun _ E ↦ if 1 ≤ #E then (1 : ℝ) else 0) (fun _ ↦ .of_discrete)
  have hS_card3 : ∀ u : Fin (3 ^ ℓ), ∀ e ∈ S u, e.card = 3 := fun u e he ↦
    (Finset.mem_powersetCard.mp he).2
  have hlaw : ∀ u : Fin (3 ^ ℓ),
      HasLaw (fun H : UniformHypergraph 3 (Fin (3 ^ L)) ↦ #(H.edges ∩ S u))
        (ProbabilityTheory.binomial #(S u) q) P := fun u ↦
    hasLaw_card_edges_inter_binomialRandomMeasure q (hS_card3 u)
  have hint_u : ∀ u : Fin (3 ^ ℓ),
      ∫ H, Z u H ∂P ≤ expectedEdges (3 ^ L) q / ((3 ^ ℓ : ℕ) : ℝ) ^ 3 := fun u ↦ by
    have hZ_ind : Z u = Set.indicator {H : UniformHypergraph 3 (Fin (3 ^ L)) |
        1 ≤ #(H.edges ∩ S u)} (fun _ ↦ (1 : ℝ)) := by
      ext H
      simp [Z, Set.indicator]
    have hmeas0 : MeasurableSet {H : UniformHypergraph 3 (Fin (3 ^ L)) | #(H.edges ∩ S u) = 0} :=
      (measurable_card_edges_inter (S u)) (measurableSet_singleton 0)
    have hcompl : {H : UniformHypergraph 3 (Fin (3 ^ L)) | 1 ≤ #(H.edges ∩ S u)} =
        {H : UniformHypergraph 3 (Fin (3 ^ L)) | #(H.edges ∩ S u) = 0}ᶜ := by
      ext H
      simp [Finset.nonempty_iff_ne_empty]
    have hmeas1 : MeasurableSet {H : UniformHypergraph 3 (Fin (3 ^ L)) | 1 ≤ #(H.edges ∩ S u)} :=
      hcompl ▸ hmeas0.compl
    have hset0 : ({x : ℕ | x = 0} : Set ℕ) = {0} := by ext x; simp
    rw [hZ_ind, integral_indicator_const (1 : ℝ) hmeas1, smul_eq_mul, mul_one,
      hcompl, probReal_compl_eq_one_sub hmeas0,
      (hlaw u).measureReal_eq (measurableSet_singleton 0),
      measureReal_def, hset0, ProbabilityTheory.binomial_singleton]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, tsub_zero, one_mul,
      ENNReal.toReal_ofReal (pow_nonneg (unitInterval.one_sub_nonneg q) _)]
    have hbern := one_sub_pow_le_mul (unitInterval.nonneg q) (unitInterval.le_one q) #(S u)
    have hScard : #(S u) = (3 ^ (L - ℓ)).choose 3 := by
      rw [Finset.card_powersetCard, card_blockSet hℓL u]
    have hnat_le : (3 ^ ℓ) ^ 3 * #(S u) ≤ (3 ^ L).choose 3 := by
      rw [hScard]
      calc (3 ^ ℓ) ^ 3 * (3 ^ (L - ℓ)).choose 3
          ≤ (3 ^ ℓ * 3 ^ (L - ℓ)).choose 3 := choose_three_pow_le (Nat.one_le_pow ℓ 3 (by decide))
        _ = (3 ^ L).choose 3 := by rw [pow_split_level hℓL]
    have hreal_le : ((3 ^ ℓ : ℕ) : ℝ) ^ 3 * (#(S u) : ℝ) ≤ ((3 ^ L).choose 3 : ℝ) := by
      exact_mod_cast hnat_le
    have hg3_pos : (0 : ℝ) < ((3 ^ ℓ : ℕ) : ℝ) ^ 3 := by positivity
    rw [le_div_iff₀ hg3_pos]
    calc (1 - (1 - (q : ℝ)) ^ #(S u)) * ((3 ^ ℓ : ℕ) : ℝ) ^ 3
        ≤ ((q : ℝ) * (#(S u) : ℝ)) * ((3 ^ ℓ : ℕ) : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hbern hg3_pos.le
      _ = (q : ℝ) * (((3 ^ ℓ : ℕ) : ℝ) ^ 3 * (#(S u) : ℝ)) := by ring
      _ ≤ (q : ℝ) * ((3 ^ L).choose 3 : ℝ) :=
          mul_le_mul_of_nonneg_left hreal_le (unitInterval.nonneg q)
      _ = expectedEdges (3 ^ L) q := rfl
  have hsum_le : ∑ u : Fin (3 ^ ℓ), ∫ H, Z u H ∂P ≤
      expectedEdges (3 ^ L) q / ((3 ^ ℓ : ℕ) : ℝ) ^ 2 := by
    have hg_pos : (0 : ℝ) < ((3 ^ ℓ : ℕ) : ℝ) := by positivity
    calc ∑ u : Fin (3 ^ ℓ), ∫ H, Z u H ∂P
        ≤ ∑ _u : Fin (3 ^ ℓ), (expectedEdges (3 ^ L) q / ((3 ^ ℓ : ℕ) : ℝ) ^ 3) :=
          Finset.sum_le_sum fun u _ ↦ hint_u u
      _ = ((3 ^ ℓ : ℕ) : ℝ) * (expectedEdges (3 ^ L) q / ((3 ^ ℓ : ℕ) : ℝ) ^ 3) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = expectedEdges (3 ^ L) q / ((3 ^ ℓ : ℕ) : ℝ) ^ 2 := by
          field_simp [hg_pos.ne']
  exact ⟨hZ_eq, hZ_meas, hZ_01, hZ_indep, hsum_le⟩

private lemma integral_nu1_le (L ℓ : ℕ) (hℓL : ℓ ≤ L) (q : unitInterval) :
    Integrable (fun H : UniformHypergraph 3 (Fin (3 ^ L)) ↦ (nu1 H ℓ : ℝ))
      (binomialRandomMeasure 3 (Fin (3 ^ L)) q) ∧
    ∫ H, (nu1 H ℓ : ℝ) ∂(binomialRandomMeasure 3 (Fin (3 ^ L)) q) ≤
      expectedEdges (3 ^ L) q / ((3 ^ ℓ : ℕ) : ℝ) ^ 2 := by
  obtain ⟨hZ_eq, hZ_meas, hZ_01, _, hsum⟩ := nu1_ind_setup L ℓ hℓL q
  let P := binomialRandomMeasure 3 (Fin (3 ^ L)) q
  let Z : Fin (3 ^ ℓ) → UniformHypergraph 3 (Fin (3 ^ L)) → ℝ :=
    fun u H ↦ if 1 ≤ #(H.edges ∩ (blockSet L ℓ u).powersetCard 3) then 1 else 0
  have hint_Z : ∀ u : Fin (3 ^ ℓ), Integrable (Z u) P := fun u ↦
    Integrable.of_mem_Icc 0 1 (hZ_meas u).aemeasurable (Eventually.of_forall (hZ_01 u))
  have hint_sum : Integrable (fun H ↦ ∑ u : Fin (3 ^ ℓ), Z u H) P :=
    integrable_finsetSum Finset.univ fun u _ ↦ hint_Z u
  have hfun_eq : (fun H : UniformHypergraph 3 (Fin (3 ^ L)) ↦ (nu1 H ℓ : ℝ)) =
      fun H ↦ ∑ u : Fin (3 ^ ℓ), Z u H := funext hZ_eq
  refine ⟨hfun_eq ▸ hint_sum, ?_⟩
  rw [hfun_eq, integral_finsetSum Finset.univ fun u _ ↦ hint_Z u]
  exact hsum

lemma prob_not_nu1_bound {L ℓ : ℕ} (hℓL : ℓ ≤ L) (θ : ℝ) (q : unitInterval)
    (hm_pos : 0 < expectedEdges (3 ^ L) q) (hmin : minLevel (expectedEdges (3 ^ L) q) ≤ ℓ) :
    (binomialRandomMeasure 3 (Fin (3 ^ L)) q).real
      {H : UniformHypergraph 3 (Fin (3 ^ L)) |
        ¬ ((nu1 H ℓ : ℝ) ≤ nu1Max θ (expectedEdges (3 ^ L) q) ℓ)} ≤
      if θ > (2 : ℝ) / 3 then
        (Real.exp 1 / 3) ^ (3 * expectedEdges (3 ^ L) q / ((3 ^ ℓ : ℕ) : ℝ) ^ 2)
      else
        (Real.exp 1 / 3) ^ (3 * expectedEdges (3 ^ L) q ^ ((1 : ℝ) / 3)) := by
  let P := binomialRandomMeasure 3 (Fin (3 ^ L)) q
  let mBar := expectedEdges (3 ^ L) q
  obtain ⟨hZ_eq, hZ_meas, hZ_01, hZ_indep, hsum⟩ := nu1_ind_setup L ℓ hℓL q
  let Z : Fin (3 ^ ℓ) → UniformHypergraph 3 (Fin (3 ^ L)) → ℝ :=
    fun u H ↦ if 1 ≤ #(H.edges ∩ (blockSet L ℓ u).powersetCard 3) then 1 else 0
  have hev_eq : {H : UniformHypergraph 3 (Fin (3 ^ L)) |
      ¬ ((nu1 H ℓ : ℝ) ≤ nu1Max θ mBar ℓ)} =
      {H | nu1Max θ mBar ℓ < ∑ u : Fin (3 ^ ℓ), Z u H} := by
    ext H
    simp only [Set.mem_ofPred_eq, not_le, hZ_eq H]
    rfl
  rw [hev_eq]
  by_cases hθ : θ > (2 : ℝ) / 3
  · simp only [hθ, ↓reduceIte]
    have hnu1_eq : nu1Max θ mBar ℓ = 3 * mBar / ((3 ^ ℓ : ℕ) : ℝ) ^ 2 := by
      simp [nu1Max_def, hθ]
    rw [hnu1_eq]
    set μ₀ : ℝ := mBar / ((3 ^ ℓ : ℕ) : ℝ) ^ 2
    set t : ℝ := 3 * mBar / ((3 ^ ℓ : ℕ) : ℝ) ^ 2
    have hμ₀_pos : 0 < μ₀ := by positivity
    have hμ₀t : μ₀ ≤ t := by
      have hdiv_pos : 0 < mBar / ((3 ^ ℓ : ℕ) : ℝ) ^ 2 := by positivity
      calc μ₀ = 1 * (mBar / ((3 ^ ℓ : ℕ) : ℝ) ^ 2) := by dsimp only [μ₀]; ring
        _ ≤ 3 * (mBar / ((3 ^ ℓ : ℕ) : ℝ) ^ 2) := by linarith
        _ = t := by dsimp only [t]; ring
    have ht_pos : 0 < t := by positivity
    have hch := hZ_indep.measureReal_sum_gt_le_rpow_of_sum_integral_le
      (fun u _ ↦ (hZ_meas u).aemeasurable)
      (fun u _ ↦ Eventually.of_forall (hZ_01 u))
      hsum hμ₀t ht_pos
    have hbase : Real.exp 1 * μ₀ / t = Real.exp 1 / 3 := by
      have hne : mBar / ((3 ^ ℓ : ℕ) : ℝ) ^ 2 ≠ 0 := by positivity
      calc Real.exp 1 * μ₀ / t
          = (Real.exp 1 / 3) * ((mBar / ((3 ^ ℓ : ℕ) : ℝ) ^ 2) /
              (mBar / ((3 ^ ℓ : ℕ) : ℝ) ^ 2)) := by dsimp only [μ₀, t]; ring
        _ = Real.exp 1 / 3 := by rw [div_self hne, mul_one]
    rwa [hbase] at hch
  · simp only [hθ, ↓reduceIte]
    have hnu1_eq : nu1Max θ mBar ℓ = 3 * mBar ^ ((1 : ℝ) / 3) := by
      simp [nu1Max_def, hθ]
    rw [hnu1_eq]
    set μ₀ : ℝ := mBar ^ ((1 : ℝ) / 3)
    set t : ℝ := 3 * mBar ^ ((1 : ℝ) / 3)
    have hμ₀_pos : 0 < μ₀ := Real.rpow_pos_of_pos hm_pos _
    have hμ₀t : μ₀ ≤ t := by
      have hr_pos : 0 < mBar ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hm_pos _
      dsimp only [μ₀, t]; linarith
    have ht_pos : 0 < t := by positivity
    have hch := hZ_indep.measureReal_sum_gt_le_rpow_of_sum_integral_le
      (fun u _ ↦ (hZ_meas u).aemeasurable)
      (fun u _ ↦ Eventually.of_forall (hZ_01 u))
      (hsum.trans (mBar_div_pow_sq_le hm_pos hmin)) hμ₀t ht_pos
    have hbase : Real.exp 1 * μ₀ / t = Real.exp 1 / 3 := by
      have hr_ne : mBar ^ ((1 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
      dsimp only [μ₀, t]
      field_simp [hr_ne]
    rwa [hbase] at hch

private lemma integral_nu2Upper_le {L ℓ : ℕ} (hℓL : ℓ ≤ L) (hg3 : 3 ≤ 3 ^ ℓ)
    (q : unitInterval) :
    Integrable (fun H : UniformHypergraph 3 (Fin (3 ^ L)) ↦ (nu2Upper H ℓ : ℝ))
      (binomialRandomMeasure 3 (Fin (3 ^ L)) q) ∧
    ∫ H, (nu2Upper H ℓ : ℝ) ∂(binomialRandomMeasure 3 (Fin (3 ^ L)) q) ≤
      3 * expectedEdges (3 ^ L) q / ((3 ^ ℓ : ℕ) : ℝ) := by
  let P := binomialRandomMeasure 3 (Fin (3 ^ L)) q
  let mBar := expectedEdges (3 ^ L) q
  have hS3 : ∀ e ∈ crossTwoCand L ℓ, e.card = 3 := fun _ he ↦
    card_eq_three_of_mem_crossTwoCand he
  have hint := integrable_card_edges_inter (r := 3) q (crossTwoCand L ℓ)
  have heq_int := integral_card_edges_inter_binomialRandomMeasure (r := 3) q hS3
  have hs1 : 1 ≤ 3 ^ (L - ℓ) := Nat.one_le_pow (L - ℓ) 3 (by decide)
  have hnat : 3 ^ ℓ * #(crossTwoCand L ℓ) ≤ 3 * (3 ^ L).choose 3 := by
    have h1 : 3 ^ ℓ * #(crossTwoCand L ℓ) ≤
        3 ^ ℓ * ((3 ^ ℓ).choose 2 * ((3 ^ (L - ℓ)) ^ 2 * (3 ^ (L - ℓ) - 1))) :=
      (Nat.mul_le_mul_left _ (card_crossTwoCand_le hℓL)).trans_eq (by ring)
    exact (h1.trans (nu2_cand_nat_le hg3 hs1)).trans_eq (by rw [pow_split_level hℓL])
  have hreal : ((3 ^ ℓ : ℕ) : ℝ) * (#(crossTwoCand L ℓ) : ℝ) ≤ 3 * ((3 ^ L).choose 3 : ℝ) := by
    exact_mod_cast hnat
  have hg_pos : (0 : ℝ) < ((3 ^ ℓ : ℕ) : ℝ) := by positivity
  refine ⟨hint, ?_⟩
  change ∫ H, (#(H.edges ∩ crossTwoCand L ℓ) : ℝ) ∂P ≤ 3 * mBar / ((3 ^ ℓ : ℕ) : ℝ)
  rw [heq_int, le_div_iff₀ hg_pos]
  calc (q : ℝ) * (#(crossTwoCand L ℓ) : ℝ) * ((3 ^ ℓ : ℕ) : ℝ)
      = (q : ℝ) * (((3 ^ ℓ : ℕ) : ℝ) * (#(crossTwoCand L ℓ) : ℝ)) := by ring
    _ ≤ (q : ℝ) * (3 * ((3 ^ L).choose 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hreal (unitInterval.nonneg q)
    _ = 3 * mBar := by dsimp only [mBar, expectedEdges]; ring

private lemma binomial_chernoff_scaled {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℕ} {n : ℕ} {q : unitInterval}
    (hlaw : HasLaw X (ProbabilityTheory.binomial n q) P)
    {c₁ c₂ x base : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂) (hx : 0 < x)
    (hbase : Real.exp 1 * c₁ / c₂ = base)
    (hmean : (q : ℝ) * (n : ℝ) ≤ c₁ * x) :
    P.real {ω | c₂ * x < (X ω : ℝ)} ≤ base ^ (c₂ * x) := by
  have ht_pos : 0 < c₂ * x := mul_pos (hc₁.trans_le hc₁₂) hx
  have hμ₀t : c₁ * x ≤ c₂ * x := mul_le_mul_of_nonneg_right hc₁₂ hx.le
  have hch := measureReal_gt_le_rpow_of_hasLaw_binomial hlaw hmean hμ₀t ht_pos
  have hbase' : Real.exp 1 * (c₁ * x) / (c₂ * x) = base := by
    have hx_ne : x ≠ 0 := hx.ne'
    calc Real.exp 1 * (c₁ * x) / (c₂ * x)
        = Real.exp 1 * c₁ / c₂ := by field_simp [hx_ne]
      _ = base := hbase
  rwa [hbase'] at hch

lemma prob_not_nu2Upper_bound {L ℓ : ℕ} (hℓL : ℓ ≤ L) (hg3 : 3 ≤ 3 ^ ℓ) (θ : ℝ)
    (q : unitInterval) (hm_pos : 0 < expectedEdges (3 ^ L) q)
    (hmin : minLevel (expectedEdges (3 ^ L) q) ≤ ℓ) :
    (binomialRandomMeasure 3 (Fin (3 ^ L)) q).real
      {H : UniformHypergraph 3 (Fin (3 ^ L)) |
        ¬ ((nu2Upper H ℓ : ℝ) ≤ nu2Max θ (expectedEdges (3 ^ L) q) ℓ)} ≤
      if θ > (2 : ℝ) / 3 then
        (Real.exp 1 / 3) ^ (9 * expectedEdges (3 ^ L) q / ((3 ^ ℓ : ℕ) : ℝ))
      else
        (Real.exp 1 / 3) ^ (9 * expectedEdges (3 ^ L) q ^ ((2 : ℝ) / 3)) := by
  let P := binomialRandomMeasure 3 (Fin (3 ^ L)) q
  let mBar := expectedEdges (3 ^ L) q
  have hS3 : ∀ e ∈ crossTwoCand L ℓ, e.card = 3 := fun _ he ↦
    card_eq_three_of_mem_crossTwoCand he
  have hlaw : HasLaw (fun H : UniformHypergraph 3 (Fin (3 ^ L)) ↦ nu2Upper H ℓ)
      (ProbabilityTheory.binomial #(crossTwoCand L ℓ) q) P :=
    hasLaw_card_edges_inter_binomialRandomMeasure q hS3
  have hs1 : 1 ≤ 3 ^ (L - ℓ) := Nat.one_le_pow (L - ℓ) 3 (by decide)
  have hnat : 3 ^ ℓ * #(crossTwoCand L ℓ) ≤ 3 * (3 ^ L).choose 3 := by
    have h1 : 3 ^ ℓ * #(crossTwoCand L ℓ) ≤
        3 ^ ℓ * ((3 ^ ℓ).choose 2 * ((3 ^ (L - ℓ)) ^ 2 * (3 ^ (L - ℓ) - 1))) :=
      (Nat.mul_le_mul_left _ (card_crossTwoCand_le hℓL)).trans_eq (by ring)
    exact (h1.trans (nu2_cand_nat_le hg3 hs1)).trans_eq (by rw [pow_split_level hℓL])
  have hreal : ((3 ^ ℓ : ℕ) : ℝ) * (#(crossTwoCand L ℓ) : ℝ) ≤ 3 * ((3 ^ L).choose 3 : ℝ) := by
    exact_mod_cast hnat
  have hg_pos : (0 : ℝ) < ((3 ^ ℓ : ℕ) : ℝ) := by positivity
  have hmean : (q : ℝ) * (#(crossTwoCand L ℓ) : ℝ) ≤ 3 * mBar / ((3 ^ ℓ : ℕ) : ℝ) := by
    rw [le_div_iff₀ hg_pos]
    calc (q : ℝ) * (#(crossTwoCand L ℓ) : ℝ) * ((3 ^ ℓ : ℕ) : ℝ)
        = (q : ℝ) * (((3 ^ ℓ : ℕ) : ℝ) * (#(crossTwoCand L ℓ) : ℝ)) := by ring
      _ ≤ (q : ℝ) * (3 * ((3 ^ L).choose 3 : ℝ)) :=
          mul_le_mul_of_nonneg_left hreal (unitInterval.nonneg q)
      _ = 3 * mBar := by dsimp only [mBar, expectedEdges]; ring
  have hev_eq : {H : UniformHypergraph 3 (Fin (3 ^ L)) |
      ¬ ((nu2Upper H ℓ : ℝ) ≤ nu2Max θ mBar ℓ)} =
      {H | nu2Max θ mBar ℓ < (nu2Upper H ℓ : ℝ)} := by
    ext H; simp
  rw [hev_eq]
  by_cases hθ : θ > (2 : ℝ) / 3
  · simp only [hθ, ↓reduceIte]
    have hnu2_eq : nu2Max θ mBar ℓ = 9 * mBar / ((3 ^ ℓ : ℕ) : ℝ) := by
      simp [nu2Max_def, hθ]
    rw [hnu2_eq]
    set μ₀ : ℝ := 3 * mBar / ((3 ^ ℓ : ℕ) : ℝ)
    set t : ℝ := 9 * mBar / ((3 ^ ℓ : ℕ) : ℝ)
    have hμ₀t : μ₀ ≤ t := by
      have hpos : 0 < mBar / ((3 ^ ℓ : ℕ) : ℝ) := div_pos hm_pos hg_pos
      calc μ₀ = 3 * (mBar / ((3 ^ ℓ : ℕ) : ℝ)) := by dsimp only [μ₀]; ring
        _ ≤ 9 * (mBar / ((3 ^ ℓ : ℕ) : ℝ)) := by linarith
        _ = t := by dsimp only [t]; ring
    have ht_pos : 0 < t := by positivity
    have hch := measureReal_gt_le_rpow_of_hasLaw_binomial hlaw hmean hμ₀t ht_pos
    have hbase : Real.exp 1 * μ₀ / t = Real.exp 1 / 3 := by
      have hne : mBar / ((3 ^ ℓ : ℕ) : ℝ) ≠ 0 := by positivity
      calc Real.exp 1 * μ₀ / t
          = (Real.exp 1 / 3) * ((mBar / ((3 ^ ℓ : ℕ) : ℝ)) /
              (mBar / ((3 ^ ℓ : ℕ) : ℝ))) := by dsimp only [μ₀, t]; ring
        _ = Real.exp 1 / 3 := by rw [div_self hne, mul_one]
    rwa [hbase] at hch
  · simp only [hθ, ↓reduceIte]
    have hnu2_eq : nu2Max θ mBar ℓ = 9 * mBar ^ ((2 : ℝ) / 3) := by
      simp [nu2Max_def, hθ]
    rw [hnu2_eq]
    have hmean2 : (q : ℝ) * (#(crossTwoCand L ℓ) : ℝ) ≤ 3 * mBar ^ ((2 : ℝ) / 3) := by
      refine hmean.trans ?_
      calc 3 * mBar / ((3 ^ ℓ : ℕ) : ℝ)
          = 3 * (mBar / ((3 ^ ℓ : ℕ) : ℝ)) := by ring
        _ ≤ 3 * mBar ^ ((2 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left (mBar_div_pow_le hm_pos hmin) (by norm_num)
    exact binomial_chernoff_scaled hlaw (by norm_num : (0 : ℝ) < 3) (by norm_num)
      (Real.rpow_pos_of_pos hm_pos _) (by ring) hmean2

lemma prob_not_deg11Upper_bound {L ℓ : ℕ} (hℓL : ℓ ≤ L) (hg3 : 3 ≤ 3 ^ ℓ)
    (q : unitInterval) (hm_pos : 0 < expectedEdges (3 ^ L) q)
    (hmin : minLevel (expectedEdges (3 ^ L) q) ≤ ℓ) :
    (binomialRandomMeasure 3 (Fin (3 ^ L)) q).real
      {H : UniformHypergraph 3 (Fin (3 ^ L)) |
        ¬ (∀ i : Fin (3 ^ ℓ), (deg11Upper H ℓ i : ℝ) ≤ d11Max (expectedEdges (3 ^ L) q))} ≤
      ((3 ^ ℓ : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (18 * expectedEdges (3 ^ L) q ^ ((1 : ℝ) / 3)) := by
  let P := binomialRandomMeasure 3 (Fin (3 ^ L)) q
  let mBar := expectedEdges (3 ^ L) q
  have hsub : {H : UniformHypergraph 3 (Fin (3 ^ L)) |
      ¬ (∀ i : Fin (3 ^ ℓ), (deg11Upper H ℓ i : ℝ) ≤ d11Max mBar)} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin (3 ^ ℓ))),
        {H | d11Max mBar < (deg11Upper H ℓ i : ℝ)} := by
    intro H hH
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hH
    obtain ⟨i, hi⟩ := hH
    exact Set.mem_biUnion (Finset.mem_univ i) hi
  have hi_bound : ∀ i : Fin (3 ^ ℓ),
      P.real {H | d11Max mBar < (deg11Upper H ℓ i : ℝ)} ≤
        (Real.exp 1 / 3) ^ (18 * mBar ^ ((1 : ℝ) / 3)) := by
    intro i
    have hS3 : ∀ e ∈ cand11 L ℓ i, e.card = 3 := fun _ he ↦ card_eq_three_of_mem_cand11 he
    have hlaw : HasLaw (fun H : UniformHypergraph 3 (Fin (3 ^ L)) ↦ deg11Upper H ℓ i)
        (ProbabilityTheory.binomial #(cand11 L ℓ i) q) P :=
      hasLaw_card_edges_inter_binomialRandomMeasure q hS3
    have hs1 : 1 ≤ 3 ^ (L - ℓ) := Nat.one_le_pow (L - ℓ) 3 (by decide)
    have hnat : (3 ^ ℓ) ^ 2 * #(cand11 L ℓ i) ≤ 6 * (3 ^ L).choose 3 := by
      have h1 : (3 ^ ℓ) ^ 2 * #(cand11 L ℓ i) ≤
          (3 ^ ℓ) ^ 2 * ((3 ^ ℓ - 1) * ((3 ^ (L - ℓ)) ^ 2 * (3 ^ (L - ℓ) - 1))) :=
        (Nat.mul_le_mul_left _ (card_cand11_le hℓL i)).trans_eq (by ring)
      exact (h1.trans (deg11_cand_nat_le hg3 hs1)).trans_eq (by rw [pow_split_level hℓL])
    have hreal : ((3 ^ ℓ : ℕ) : ℝ) ^ 2 * (#(cand11 L ℓ i) : ℝ) ≤
        6 * ((3 ^ L).choose 3 : ℝ) := by
      exact_mod_cast hnat
    have hg2_pos : (0 : ℝ) < ((3 ^ ℓ : ℕ) : ℝ) ^ 2 := by positivity
    have hmean : (q : ℝ) * (#(cand11 L ℓ i) : ℝ) ≤ 6 * mBar ^ ((1 : ℝ) / 3) := by
      have h1 : (q : ℝ) * (#(cand11 L ℓ i) : ℝ) ≤ 6 * mBar / ((3 ^ ℓ : ℕ) : ℝ) ^ 2 := by
        rw [le_div_iff₀ hg2_pos]
        calc (q : ℝ) * (#(cand11 L ℓ i) : ℝ) * ((3 ^ ℓ : ℕ) : ℝ) ^ 2
            = (q : ℝ) * (((3 ^ ℓ : ℕ) : ℝ) ^ 2 * (#(cand11 L ℓ i) : ℝ)) := by ring
          _ ≤ (q : ℝ) * (6 * ((3 ^ L).choose 3 : ℝ)) :=
              mul_le_mul_of_nonneg_left hreal (unitInterval.nonneg q)
          _ = 6 * mBar := by dsimp only [mBar, expectedEdges]; ring
      refine h1.trans ?_
      calc 6 * mBar / ((3 ^ ℓ : ℕ) : ℝ) ^ 2
          = 6 * (mBar / ((3 ^ ℓ : ℕ) : ℝ) ^ 2) := by ring
        _ ≤ 6 * mBar ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left (mBar_div_pow_sq_le hm_pos hmin) (by norm_num)
    rw [d11Max_def]
    exact binomial_chernoff_scaled hlaw (by norm_num : (0 : ℝ) < 6) (by norm_num)
      (Real.rpow_pos_of_pos hm_pos _) (by ring) hmean
  calc P.real {H | ¬ (∀ i : Fin (3 ^ ℓ), (deg11Upper H ℓ i : ℝ) ≤ d11Max mBar)}
      ≤ P.real (⋃ i ∈ (Finset.univ : Finset (Fin (3 ^ ℓ))),
          {H | d11Max mBar < (deg11Upper H ℓ i : ℝ)}) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin (3 ^ ℓ))),
          P.real {H | d11Max mBar < (deg11Upper H ℓ i : ℝ)} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin (3 ^ ℓ))),
          (Real.exp 1 / 3) ^ (18 * mBar ^ ((1 : ℝ) / 3)) :=
        Finset.sum_le_sum fun i _ ↦ hi_bound i
    _ = ((3 ^ ℓ : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (18 * mBar ^ ((1 : ℝ) / 3)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma prob_not_deg12Upper_bound {L ℓ : ℕ} (hℓL : ℓ ≤ L) (hg3 : 3 ≤ 3 ^ ℓ)
    (q : unitInterval) (hm_pos : 0 < expectedEdges (3 ^ L) q)
    (hmin : minLevel (expectedEdges (3 ^ L) q) ≤ ℓ) :
    (binomialRandomMeasure 3 (Fin (3 ^ L)) q).real
      {H : UniformHypergraph 3 (Fin (3 ^ L)) |
        ¬ (∀ i : Fin (3 ^ ℓ), (deg12Upper H ℓ i : ℝ) ≤ d12Max (expectedEdges (3 ^ L) q))} ≤
      ((3 ^ ℓ : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (9 * expectedEdges (3 ^ L) q ^ ((2 : ℝ) / 3)) := by
  let P := binomialRandomMeasure 3 (Fin (3 ^ L)) q
  let mBar := expectedEdges (3 ^ L) q
  have hsub : {H : UniformHypergraph 3 (Fin (3 ^ L)) |
      ¬ (∀ i : Fin (3 ^ ℓ), (deg12Upper H ℓ i : ℝ) ≤ d12Max mBar)} ⊆
      ⋃ i ∈ (Finset.univ : Finset (Fin (3 ^ ℓ))),
        {H | d12Max mBar < (deg12Upper H ℓ i : ℝ)} := by
    intro H hH
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hH
    obtain ⟨i, hi⟩ := hH
    exact Set.mem_biUnion (Finset.mem_univ i) hi
  have hi_bound : ∀ i : Fin (3 ^ ℓ),
      P.real {H | d12Max mBar < (deg12Upper H ℓ i : ℝ)} ≤
        (Real.exp 1 / 3) ^ (9 * mBar ^ ((2 : ℝ) / 3)) := by
    intro i
    have hS3 : ∀ e ∈ cand12 L ℓ i, e.card = 3 := fun _ he ↦ card_eq_three_of_mem_cand12 he
    have hlaw : HasLaw (fun H : UniformHypergraph 3 (Fin (3 ^ L)) ↦ deg12Upper H ℓ i)
        (ProbabilityTheory.binomial #(cand12 L ℓ i) q) P :=
      hasLaw_card_edges_inter_binomialRandomMeasure q hS3
    have hs1 : 1 ≤ 3 ^ (L - ℓ) := Nat.one_le_pow (L - ℓ) 3 (by decide)
    have hnat : 3 ^ ℓ * #(cand12 L ℓ i) ≤ 3 * (3 ^ L).choose 3 := by
      have h1 : 3 ^ ℓ * #(cand12 L ℓ i) ≤
          3 ^ ℓ * ((3 ^ ℓ - 1).choose 2 * (3 ^ (L - ℓ)) ^ 3) :=
        (Nat.mul_le_mul_left _ (card_cand12_le hℓL i)).trans_eq (by ring)
      exact (h1.trans (deg12_cand_nat_le hg3 hs1)).trans_eq (by rw [pow_split_level hℓL])
    have hreal : ((3 ^ ℓ : ℕ) : ℝ) * (#(cand12 L ℓ i) : ℝ) ≤ 3 * ((3 ^ L).choose 3 : ℝ) := by
      exact_mod_cast hnat
    have hg_pos : (0 : ℝ) < ((3 ^ ℓ : ℕ) : ℝ) := by positivity
    have hmean : (q : ℝ) * (#(cand12 L ℓ i) : ℝ) ≤ 3 * mBar ^ ((2 : ℝ) / 3) := by
      have h1 : (q : ℝ) * (#(cand12 L ℓ i) : ℝ) ≤ 3 * mBar / ((3 ^ ℓ : ℕ) : ℝ) := by
        rw [le_div_iff₀ hg_pos]
        calc (q : ℝ) * (#(cand12 L ℓ i) : ℝ) * ((3 ^ ℓ : ℕ) : ℝ)
            = (q : ℝ) * (((3 ^ ℓ : ℕ) : ℝ) * (#(cand12 L ℓ i) : ℝ)) := by ring
          _ ≤ (q : ℝ) * (3 * ((3 ^ L).choose 3 : ℝ)) :=
              mul_le_mul_of_nonneg_left hreal (unitInterval.nonneg q)
          _ = 3 * mBar := by dsimp only [mBar, expectedEdges]; ring
      refine h1.trans ?_
      calc 3 * mBar / ((3 ^ ℓ : ℕ) : ℝ)
          = 3 * (mBar / ((3 ^ ℓ : ℕ) : ℝ)) := by ring
        _ ≤ 3 * mBar ^ ((2 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left (mBar_div_pow_le hm_pos hmin) (by norm_num)
    rw [d12Max_def]
    exact binomial_chernoff_scaled hlaw (by norm_num : (0 : ℝ) < 3) (by norm_num)
      (Real.rpow_pos_of_pos hm_pos _) (by ring) hmean
  calc P.real {H | ¬ (∀ i : Fin (3 ^ ℓ), (deg12Upper H ℓ i : ℝ) ≤ d12Max mBar)}
      ≤ P.real (⋃ i ∈ (Finset.univ : Finset (Fin (3 ^ ℓ))),
          {H | d12Max mBar < (deg12Upper H ℓ i : ℝ)}) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ ∑ i ∈ (Finset.univ : Finset (Fin (3 ^ ℓ))),
          P.real {H | d12Max mBar < (deg12Upper H ℓ i : ℝ)} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _i ∈ (Finset.univ : Finset (Fin (3 ^ ℓ))),
          (Real.exp 1 / 3) ^ (9 * mBar ^ ((2 : ℝ) / 3)) :=
        Finset.sum_le_sum fun i _ ↦ hi_bound i
    _ = ((3 ^ ℓ : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (9 * mBar ^ ((2 : ℝ) / 3)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma prob_not_deg21Upper_bound {L ℓ : ℕ} (hℓL : ℓ ≤ L) (hg3 : 3 ≤ 3 ^ ℓ) (hL3 : 3 ≤ L)
    (q : unitInterval) (hm_pos : 0 < expectedEdges (3 ^ L) q)
    (hmin : minLevel (expectedEdges (3 ^ L) q) ≤ ℓ) :
    (binomialRandomMeasure 3 (Fin (3 ^ L)) q).real
      {H : UniformHypergraph 3 (Fin (3 ^ L)) |
        ¬ (∀ i₁ i₂ : Fin (3 ^ ℓ), i₁ ≠ i₂ →
          (deg21Upper H ℓ i₁ i₂ : ℝ) ≤ d21Max (expectedEdges (3 ^ L) q))} ≤
      (((3 ^ ℓ).choose 2 : ℕ) : ℝ) *
        (13 * Real.exp 1 / 36) ^ (18 * expectedEdges (3 ^ L) q ^ ((1 : ℝ) / 3)) := by
  let P := binomialRandomMeasure 3 (Fin (3 ^ L)) q
  let mBar := expectedEdges (3 ^ L) q
  let pairs := (Finset.univ : Finset (Fin (3 ^ ℓ))).powersetCard 2
  have hex_pair : ∀ Q : Finset (Fin (3 ^ ℓ)), Q ∈ pairs →
      ∃ p : Fin (3 ^ ℓ) × Fin (3 ^ ℓ), p.1 ≠ p.2 ∧ Q = {p.1, p.2} := by
    intro Q hQ
    obtain ⟨i₁, i₂, hi₁₂, hEq⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hQ).2
    exact ⟨(i₁, i₂), hi₁₂, hEq⟩
  let pick : Finset (Fin (3 ^ ℓ)) → Fin (3 ^ ℓ) × Fin (3 ^ ℓ) := fun Q ↦
    if hQ : Q ∈ pairs then (hex_pair Q hQ).choose else (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hpick_spec : ∀ Q (hQ : Q ∈ pairs),
      (pick Q).1 ≠ (pick Q).2 ∧ Q = {(pick Q).1, (pick Q).2} := fun Q hQ ↦ by
    dsimp only [pick]
    rw [dite_eq_left (Finset.mem_coe.mp hQ)]
    exact (hex_pair Q hQ).choose_spec
  have hsub : {H : UniformHypergraph 3 (Fin (3 ^ L)) |
      ¬ (∀ i₁ i₂ : Fin (3 ^ ℓ), i₁ ≠ i₂ → (deg21Upper H ℓ i₁ i₂ : ℝ) ≤ d21Max mBar)} ⊆
      ⋃ Q ∈ pairs, {H | d21Max mBar < (deg21Upper H ℓ (pick Q).1 (pick Q).2 : ℝ)} := by
    intro H hH
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hH
    obtain ⟨i₁, i₂, hi₁₂, hgt⟩ := hH
    have hQ : ({i₁, i₂} : Finset (Fin (3 ^ ℓ))) ∈ pairs :=
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hi₁₂⟩
    refine Set.mem_biUnion hQ ?_
    obtain ⟨_, hEq⟩ := hpick_spec {i₁, i₂} hQ
    have hi₁_mem : i₁ ∈ ({(pick {i₁, i₂}).1, (pick {i₁, i₂}).2} : Finset (Fin (3 ^ ℓ))) :=
      hEq ▸ Finset.mem_insert_self i₁ {i₂}
    have hi₂_mem : i₂ ∈ ({(pick {i₁, i₂}).1, (pick {i₁, i₂}).2} : Finset (Fin (3 ^ ℓ))) :=
      hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self i₂)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi₁_mem hi₂_mem
    rcases hi₁_mem with h1 | h1 <;> rcases hi₂_mem with h2 | h2
    · exact absurd (h1.trans h2.symm) hi₁₂
    · change d21Max mBar < (deg21Upper H ℓ (pick {i₁, i₂}).1 (pick {i₁, i₂}).2 : ℝ)
      rw [← h1, ← h2]; exact hgt
    · change d21Max mBar < (deg21Upper H ℓ (pick {i₁, i₂}).1 (pick {i₁, i₂}).2 : ℝ)
      rw [deg21Upper_comm, ← h1, ← h2]; exact hgt
    · exact absurd (h1.trans h2.symm) hi₁₂
  have hN13 : 13 ≤ 3 ^ ℓ * 3 ^ (L - ℓ) := by
    rw [pow_split_level hℓL]
    exact (by decide : 13 ≤ 3 ^ 3).trans (Nat.pow_le_pow_right (by decide) hL3)
  have hQ_bound : ∀ Q ∈ pairs,
      P.real {H | d21Max mBar < (deg21Upper H ℓ (pick Q).1 (pick Q).2 : ℝ)} ≤
        (13 * Real.exp 1 / 36) ^ (18 * mBar ^ ((1 : ℝ) / 3)) := by
    intro Q hQ
    obtain ⟨hne, _⟩ := hpick_spec Q hQ
    let i₁ := (pick Q).1
    let i₂ := (pick Q).2
    have hS3 : ∀ e ∈ cand21 L ℓ i₁ i₂, e.card = 3 := fun _ he ↦ card_eq_three_of_mem_cand21 he
    have hlaw : HasLaw (fun H : UniformHypergraph 3 (Fin (3 ^ L)) ↦ deg21Upper H ℓ i₁ i₂)
        (ProbabilityTheory.binomial #(cand21 L ℓ i₁ i₂) q) P :=
      hasLaw_card_edges_inter_binomialRandomMeasure q hS3
    have hs1 : 1 ≤ 3 ^ (L - ℓ) := Nat.one_le_pow (L - ℓ) 3 (by decide)
    have hnat : 12 * ((3 ^ ℓ) ^ 2 * #(cand21 L ℓ i₁ i₂)) ≤ 78 * (3 ^ L).choose 3 := by
      have h1 : 12 * ((3 ^ ℓ) ^ 2 * #(cand21 L ℓ i₁ i₂)) ≤
          12 * ((3 ^ ℓ) ^ 2 * ((3 ^ ℓ - 2) * (3 ^ (L - ℓ)) ^ 3)) :=
        (Nat.mul_le_mul_left 12 (Nat.mul_le_mul_left _ (card_cand21_le hℓL hne))).trans_eq
          (by ring)
      exact (h1.trans (deg21_cand_nat_le hg3 hs1 hN13)).trans_eq (by rw [pow_split_level hℓL])
    have hreal : 12 * (((3 ^ ℓ : ℕ) : ℝ) ^ 2 * (#(cand21 L ℓ i₁ i₂) : ℝ)) ≤
        78 * ((3 ^ L).choose 3 : ℝ) := by
      exact_mod_cast hnat
    have hg2_pos : (0 : ℝ) < ((3 ^ ℓ : ℕ) : ℝ) ^ 2 := by positivity
    have hmean : (q : ℝ) * (#(cand21 L ℓ i₁ i₂) : ℝ) ≤ (13 / 2) * mBar ^ ((1 : ℝ) / 3) := by
      have h1 : (q : ℝ) * (#(cand21 L ℓ i₁ i₂) : ℝ) ≤ (13 / 2) * mBar / ((3 ^ ℓ : ℕ) : ℝ) ^ 2 := by
        rw [le_div_iff₀ hg2_pos]
        have h12 : 12 * ((q : ℝ) * (#(cand21 L ℓ i₁ i₂) : ℝ) * ((3 ^ ℓ : ℕ) : ℝ) ^ 2) ≤
            78 * mBar := by
          calc 12 * ((q : ℝ) * (#(cand21 L ℓ i₁ i₂) : ℝ) * ((3 ^ ℓ : ℕ) : ℝ) ^ 2)
              = (q : ℝ) * (12 * (((3 ^ ℓ : ℕ) : ℝ) ^ 2 * (#(cand21 L ℓ i₁ i₂) : ℝ))) := by ring
            _ ≤ (q : ℝ) * (78 * ((3 ^ L).choose 3 : ℝ)) :=
                mul_le_mul_of_nonneg_left hreal (unitInterval.nonneg q)
            _ = 78 * mBar := by dsimp only [mBar, expectedEdges]; ring
        linarith
      refine h1.trans ?_
      calc (13 / 2) * mBar / ((3 ^ ℓ : ℕ) : ℝ) ^ 2
          = (13 / 2) * (mBar / ((3 ^ ℓ : ℕ) : ℝ) ^ 2) := by ring
        _ ≤ (13 / 2) * mBar ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left (mBar_div_pow_sq_le hm_pos hmin) (by norm_num)
    rw [d21Max_def]
    exact binomial_chernoff_scaled hlaw (by norm_num : (0 : ℝ) < 13 / 2) (by norm_num)
      (Real.rpow_pos_of_pos hm_pos _) (by ring) hmean
  have hp_card : (#pairs : ℝ) = (((3 ^ ℓ).choose 2 : ℕ) : ℝ) := by
    dsimp only [pairs]
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  refine (measureReal_mono hsub (measure_ne_top P _)).trans ?_
  refine (measureReal_biUnion_finset_le pairs _).trans ?_
  refine (Finset.sum_le_sum hQ_bound).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul, hp_card]

lemma prob_not_levelEdgeUpper_bound {L ℓ : ℕ} (hℓL : ℓ ≤ L) (hg3 : 3 ≤ 3 ^ ℓ) (θ : ℝ)
    (q : unitInterval) {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hm_pos : 0 < expectedEdges (3 ^ L) q) (hlog_pos : 0 < Real.log (expectedEdges (3 ^ L) q))
    (hmin : minLevel (expectedEdges (3 ^ L) q) ≤ ℓ) :
    (binomialRandomMeasure 3 (Fin (3 ^ L)) q).real
      {H : UniformHypergraph 3 (Fin (3 ^ L)) |
        ¬ (levelEdgeUpper H ℓ ≤ eMax θ (expectedEdges (3 ^ L) q))} ≤
      if θ > (2 : ℝ) / 3 then
        (Real.exp 1 / 3) ^ (3 * expectedEdges (3 ^ L) q / ((3 ^ ℓ : ℕ) : ℝ) ^ 2) +
          (Real.exp 1 / 3) ^ (9 * expectedEdges (3 ^ L) q / ((3 ^ ℓ : ℕ) : ℝ)) +
          Real.exp (-expectedEdges (3 ^ L) q * ε ^ 2 / 3)
      else
        9 / (4 * (Real.log (expectedEdges (3 ^ L) q)) ^ 2) := by
  let P := binomialRandomMeasure 3 (Fin (3 ^ L)) q
  let mBar := expectedEdges (3 ^ L) q
  by_cases hθ : θ > (2 : ℝ) / 3
  · simp only [hθ, ↓reduceIte]
    have hsub : {H : UniformHypergraph 3 (Fin (3 ^ L)) |
        ¬ (levelEdgeUpper H ℓ ≤ eMax θ mBar)} ⊆
        {H | ¬ ((nu1 H ℓ : ℝ) ≤ nu1Max θ mBar ℓ)} ∪
          ({H | ¬ ((nu2Upper H ℓ : ℝ) ≤ nu2Max θ mBar ℓ)} ∪
            {H | (1 + ε) * mBar ≤ (#H.edges : ℝ)}) := by
      intro H hH
      simp only [Set.mem_ofPred_eq, not_le] at hH
      by_contra hnot
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hnot
      push Not at hnot
      obtain ⟨hnu1, hnu2, hM⟩ := hnot
      rw [nu1Max_def] at hnu1; simp only [hθ, ↓reduceIte] at hnu1
      rw [nu2Max_def] at hnu2; simp only [hθ, ↓reduceIte] at hnu2
      have hpow2 : ((3 : ℝ) ^ ℓ) ^ 2 = ((3 ^ ℓ : ℕ) : ℝ) ^ 2 := by norm_cast
      have hpow1 : (3 : ℝ) ^ ℓ = ((3 ^ ℓ : ℕ) : ℝ) := by norm_cast
      rw [hpow2] at hnu1; rw [hpow1] at hnu2
      rw [eMax_def] at hH; simp only [hθ, ↓reduceIte] at hH
      have hg_pos : (0 : ℝ) < ((3 ^ ℓ : ℕ) : ℝ) := by positivity
      have hch2 : (((3 ^ ℓ - 1).choose 2 : ℕ) : ℝ) ≤ ((3 ^ ℓ : ℕ) : ℝ) ^ 2 / 2 := by
        have hnat2 : 2 * (3 ^ ℓ - 1).choose 2 ≤ 3 ^ ℓ * 3 ^ ℓ := by
          rw [Nat.choose_two_right]
          have hdiv := Nat.mul_div_le ((3 ^ ℓ - 1) * (3 ^ ℓ - 1 - 1)) 2
          have hmul : (3 ^ ℓ - 1) * (3 ^ ℓ - 1 - 1) ≤ 3 ^ ℓ * 3 ^ ℓ :=
            Nat.mul_le_mul (Nat.sub_le _ 1) (Nat.sub_le _ 2)
          omega
        have hr2 : (2 : ℝ) * (((3 ^ ℓ - 1).choose 2 : ℕ) : ℝ) ≤
            ((3 ^ ℓ : ℕ) : ℝ) * ((3 ^ ℓ : ℕ) : ℝ) := by
          exact_mod_cast hnat2
        linarith [sq ((3 ^ ℓ : ℕ) : ℝ)]
      have hsub2 : ((3 ^ ℓ - 2 : ℕ) : ℝ) ≤ ((3 ^ ℓ : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le (3 ^ ℓ) 2
      have hterm1 : (((3 ^ ℓ - 1).choose 2 : ℕ) : ℝ) * (nu1 H ℓ : ℝ) ≤ (3 / 2) * mBar := by
        calc (((3 ^ ℓ - 1).choose 2 : ℕ) : ℝ) * (nu1 H ℓ : ℝ)
            ≤ (((3 ^ ℓ : ℕ) : ℝ) ^ 2 / 2) * (3 * mBar / ((3 ^ ℓ : ℕ) : ℝ) ^ 2) :=
              mul_le_mul hch2 hnu1 (Nat.cast_nonneg _) (by positivity)
          _ = (3 / 2) * mBar := by field_simp [hg_pos.ne']
      have hterm2 : ((3 ^ ℓ - 2 : ℕ) : ℝ) * (nu2Upper H ℓ : ℝ) ≤ 9 * mBar := by
        calc ((3 ^ ℓ - 2 : ℕ) : ℝ) * (nu2Upper H ℓ : ℝ)
            ≤ ((3 ^ ℓ : ℕ) : ℝ) * (9 * mBar / ((3 ^ ℓ : ℕ) : ℝ)) :=
              mul_le_mul hsub2 hnu2 (Nat.cast_nonneg _) hg_pos.le
          _ = 9 * mBar := by field_simp [hg_pos.ne']
      have hterm3 : (#H.edges : ℝ) ≤ (3 / 2) * mBar :=
        hM.le.trans (mul_le_mul_of_nonneg_right (by linarith) hm_pos.le)
      have htot : levelEdgeUpper H ℓ ≤ 12 * mBar := by
        rw [levelEdgeUpper_def]
        linarith
      linarith
    have hb1 := prob_not_nu1_bound hℓL θ q hm_pos hmin
    simp only [hθ, ↓reduceIte] at hb1
    have hb2 := prob_not_nu2Upper_bound hℓL hg3 θ q hm_pos hmin
    simp only [hθ, ↓reduceIte] at hb2
    have hlaw : HasLaw (fun H : UniformHypergraph 3 (Fin (3 ^ L)) ↦ #H.edges)
        (ProbabilityTheory.binomial ((3 ^ L).choose 3) q) P := by
      simpa [Fintype.card_fin] using hasLaw_card_edges_binomialRandomMeasure 3 (Fin (3 ^ L)) q
    have hb3 := measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial hlaw hε0.le
      (hε_half.trans (by norm_num))
    have hm_eq : (q : ℝ) * (((3 ^ L).choose 3 : ℕ) : ℝ) = mBar := rfl
    rw [hm_eq] at hb3
    change P.real _ ≤ _ at hb1 hb2
    have hsub' : {H : UniformHypergraph 3 (Fin (3 ^ L)) |
        ¬ (levelEdgeUpper H ℓ ≤ eMax θ mBar)} ⊆
        ({H | ¬ ((nu1 H ℓ : ℝ) ≤ nu1Max θ mBar ℓ)} ∪
          {H | ¬ ((nu2Upper H ℓ : ℝ) ≤ nu2Max θ mBar ℓ)}) ∪
          {H | (1 + ε) * mBar ≤ (#H.edges : ℝ)} := by
      intro H hH
      have hm := hsub hH
      simp only [Set.mem_union] at hm ⊢
      tauto
    dsimp only [mBar] at hsub' hb1 hb2 hb3 ⊢
    exact (measureReal_mono hsub' (measure_ne_top P _)).trans
      ((measureReal_union_le _ _).trans (add_le_add ((measureReal_union_le _ _).trans
        (add_le_add hb1 hb2)) hb3))
  · simp only [hθ, ↓reduceIte]
    obtain ⟨hint1, hE1⟩ := integral_nu1_le L ℓ hℓL q
    obtain ⟨hint2, hE2⟩ := integral_nu2Upper_le hℓL hg3 q
    change Integrable _ P at hint1 hint2
    have hint3 : Integrable (fun H : UniformHypergraph 3 (Fin (3 ^ L)) ↦ (#H.edges : ℝ)) P := by
      have heq : (fun H : UniformHypergraph 3 (Fin (3 ^ L)) ↦ (#H.edges : ℝ)) =
          fun H ↦ (#(H.edges ∩ (Finset.univ : Finset (Fin (3 ^ L))).powersetCard 3) : ℝ) := by
        ext H; congr 2; ext e
        simp only [Finset.mem_inter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
          iff_self_and]
        exact H.edge_card e
      rw [heq]
      exact integrable_card_edges_inter (r := 3) q _
    have hE3 : ∫ H, (#H.edges : ℝ) ∂P = mBar := by
      simpa [Fintype.card_fin, mBar, expectedEdges] using
        integral_card_edges_binomialRandomMeasure 3 (Fin (3 ^ L)) q
    have hintY : Integrable (fun H : UniformHypergraph 3 (Fin (3 ^ L)) ↦ levelEdgeUpper H ℓ) P := by
      simp_rw [levelEdgeUpper_def]
      exact ((hint1.const_mul _).add (hint2.const_mul _)).add hint3
    have hEY : ∫ H, levelEdgeUpper H ℓ ∂P ≤ (9 / 2) * mBar := by
      let f1 : UniformHypergraph 3 (Fin (3 ^ L)) → ℝ :=
        fun H ↦ ((3 ^ ℓ - 1).choose 2 : ℝ) * (nu1 H ℓ : ℝ)
      let f2 : UniformHypergraph 3 (Fin (3 ^ L)) → ℝ :=
        fun H ↦ ((3 ^ ℓ - 2 : ℕ) : ℝ) * (nu2Upper H ℓ : ℝ)
      let f3 : UniformHypergraph 3 (Fin (3 ^ L)) → ℝ := fun H ↦ (#H.edges : ℝ)
      have hf1 : Integrable f1 P := hint1.const_mul _
      have hf2 : Integrable f2 P := hint2.const_mul _
      have hf3 : Integrable f3 P := hint3
      have hf12 : Integrable (fun H ↦ f1 H + f2 H) P := hf1.add hf2
      have h_eq : (fun H ↦ levelEdgeUpper H ℓ) = fun H ↦ (f1 H + f2 H) + f3 H := rfl
      rw [h_eq, integral_add hf12 hf3, integral_add hf1 hf2]
      dsimp only [f1, f2, f3]
      rw [integral_const_mul, integral_const_mul, hE3]
      have hg_pos : (0 : ℝ) < ((3 ^ ℓ : ℕ) : ℝ) := by positivity
      have hch2 : (((3 ^ ℓ - 1).choose 2 : ℕ) : ℝ) ≤ ((3 ^ ℓ : ℕ) : ℝ) ^ 2 / 2 := by
        have hnat2 : 2 * (3 ^ ℓ - 1).choose 2 ≤ 3 ^ ℓ * 3 ^ ℓ := by
          rw [Nat.choose_two_right]
          have hdiv := Nat.mul_div_le ((3 ^ ℓ - 1) * (3 ^ ℓ - 1 - 1)) 2
          have hmul : (3 ^ ℓ - 1) * (3 ^ ℓ - 1 - 1) ≤ 3 ^ ℓ * 3 ^ ℓ :=
            Nat.mul_le_mul (Nat.sub_le _ 1) (Nat.sub_le _ 2)
          omega
        have hr2 : (2 : ℝ) * (((3 ^ ℓ - 1).choose 2 : ℕ) : ℝ) ≤
            ((3 ^ ℓ : ℕ) : ℝ) * ((3 ^ ℓ : ℕ) : ℝ) := by
          exact_mod_cast hnat2
        linarith [sq ((3 ^ ℓ : ℕ) : ℝ)]
      have hsub2 : ((3 ^ ℓ - 2 : ℕ) : ℝ) ≤ ((3 ^ ℓ : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le (3 ^ ℓ) 2
      have h1 : (((3 ^ ℓ - 1).choose 2 : ℕ) : ℝ) * ∫ H, (nu1 H ℓ : ℝ) ∂P ≤ (1 / 2) * mBar := by
        calc (((3 ^ ℓ - 1).choose 2 : ℕ) : ℝ) * ∫ H, (nu1 H ℓ : ℝ) ∂P
            ≤ (((3 ^ ℓ : ℕ) : ℝ) ^ 2 / 2) * (mBar / ((3 ^ ℓ : ℕ) : ℝ) ^ 2) :=
              mul_le_mul hch2 hE1
                (integral_nonneg fun H ↦ Nat.cast_nonneg _) (by positivity)
          _ = (1 / 2) * mBar := by field_simp [hg_pos.ne']
      have h2 : ((3 ^ ℓ - 2 : ℕ) : ℝ) * ∫ H, (nu2Upper H ℓ : ℝ) ∂P ≤ 3 * mBar := by
        calc ((3 ^ ℓ - 2 : ℕ) : ℝ) * ∫ H, (nu2Upper H ℓ : ℝ) ∂P
            ≤ ((3 ^ ℓ : ℕ) : ℝ) * (3 * mBar / ((3 ^ ℓ : ℕ) : ℝ)) :=
              mul_le_mul hsub2 hE2
                (integral_nonneg fun H ↦ Nat.cast_nonneg _) hg_pos.le
          _ = 3 * mBar := by field_simp [hg_pos.ne']
      linarith
    have hY_nn : 0 ≤ᵐ[P] fun H : UniformHypergraph 3 (Fin (3 ^ L)) ↦ levelEdgeUpper H ℓ :=
      Eventually.of_forall fun H ↦ by
        dsimp only
        rw [levelEdgeUpper_def]
        positivity
    have heMax_eq : eMax θ mBar = 2 * mBar * (Real.log mBar) ^ 2 := by
      simp [eMax_def, hθ]
    have hthr_pos : 0 < 2 * mBar * (Real.log mBar) ^ 2 := by positivity
    have hsub : {H : UniformHypergraph 3 (Fin (3 ^ L)) |
        ¬ (levelEdgeUpper H ℓ ≤ eMax θ mBar)} ⊆
        {H | 2 * mBar * (Real.log mBar) ^ 2 ≤ levelEdgeUpper H ℓ} := by
      intro H hH
      simp only [Set.mem_ofPred_eq, not_le, heMax_eq] at hH ⊢
      exact hH.le
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hY_nn hintY (2 * mBar * (Real.log mBar) ^ 2)
    have hdiv : P.real {H | 2 * mBar * (Real.log mBar) ^ 2 ≤ levelEdgeUpper H ℓ} ≤
        9 / (4 * (Real.log mBar) ^ 2) := by
      have hm_ne : mBar ≠ 0 := hm_pos.ne'
      rw [le_div_iff₀ (by positivity)]
      calc P.real {H | 2 * mBar * (Real.log mBar) ^ 2 ≤ levelEdgeUpper H ℓ} *
            (4 * (Real.log mBar) ^ 2)
          = (2 * mBar * (Real.log mBar) ^ 2 *
              P.real {H | 2 * mBar * (Real.log mBar) ^ 2 ≤ levelEdgeUpper H ℓ}) *
              (2 / mBar) := by field_simp [hm_ne]; ring
        _ ≤ ((9 / 2) * mBar) * (2 / mBar) :=
            mul_le_mul_of_nonneg_right (hmarkov.trans hEY) (by positivity)
        _ = 9 := by field_simp [hm_ne]
    exact (measureReal_mono hsub).trans hdiv

/-- Combined finite-sample failure bound for `IsStrongUpperTypical θ mBar ε` on `Fin (3 ^ L)`
when `3 ≤ L`, `8 ≤ mBar`, and `0 < ε ≤ 1 / 2`. -/
lemma prob_not_isStrongUpperTypical_le {L : ℕ} (hL3 : 3 ≤ L) (θ : ℝ) (q : unitInterval)
    {ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2)
    (hm8 : 8 ≤ expectedEdges (3 ^ L) q) :
    let mBar := expectedEdges (3 ^ L) q
    (binomialRandomMeasure 3 (Fin (3 ^ L)) q).real
      {H : UniformHypergraph 3 (Fin (3 ^ L)) | ¬ IsStrongUpperTypical θ mBar ε H} ≤
      Real.exp (-mBar * ε ^ 2 / 3) +
      ((L + 1 : ℕ) : ℝ) * (
        (if θ > (2 : ℝ) / 3 then
          2 * (Real.exp 1 / 3) ^ (3 * mBar / ((3 ^ L : ℕ) : ℝ) ^ 2) +
          2 * (Real.exp 1 / 3) ^ (9 * mBar / ((3 ^ L : ℕ) : ℝ)) +
          Real.exp (-mBar * ε ^ 2 / 3)
        else
          9 / (4 * (Real.log mBar) ^ 2) +
          (Real.exp 1 / 3) ^ (3 * mBar ^ ((1 : ℝ) / 3)) +
          (Real.exp 1 / 3) ^ (9 * mBar ^ ((2 : ℝ) / 3))) +
        ((3 ^ L : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (18 * mBar ^ ((1 : ℝ) / 3)) +
        ((3 ^ L : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (9 * mBar ^ ((2 : ℝ) / 3)) +
        (((3 ^ L).choose 2 : ℕ) : ℝ) *
          (13 * Real.exp 1 / 36) ^ (18 * mBar ^ ((1 : ℝ) / 3))) := by
  intro mBar
  let P := binomialRandomMeasure 3 (Fin (3 ^ L)) q
  have hm_pos : 0 < mBar := by linarith
  have hm2 : 2 ≤ mBar ^ ((1 : ℝ) / 3) := by
    have h8_eq : (2 : ℝ) = (8 : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    exact h8_eq.trans_le (Real.rpow_le_rpow (by norm_num) hm8 (by norm_num))
  have hlog_pos : 0 < Real.log mBar := Real.log_pos (by linarith)
  let lvls := Finset.Icc (minLevel mBar) L
  have hsub : {H : UniformHypergraph 3 (Fin (3 ^ L)) | ¬ IsStrongUpperTypical θ mBar ε H} ⊆
      {H | (1 + ε) * mBar ≤ (#H.edges : ℝ)} ∪
      ⋃ ℓ ∈ lvls,
        ({H | ¬ (levelEdgeUpper H ℓ ≤ eMax θ mBar)} ∪
         {H | ¬ ((nu1 H ℓ : ℝ) ≤ nu1Max θ mBar ℓ)} ∪
         {H | ¬ ((nu2Upper H ℓ : ℝ) ≤ nu2Max θ mBar ℓ)} ∪
         {H | ¬ (∀ i : Fin (3 ^ ℓ), (deg11Upper H ℓ i : ℝ) ≤ d11Max mBar)} ∪
         {H | ¬ (∀ i : Fin (3 ^ ℓ), (deg12Upper H ℓ i : ℝ) ≤ d12Max mBar)} ∪
         {H | ¬ (∀ i₁ i₂ : Fin (3 ^ ℓ), i₁ ≠ i₂ →
           (deg21Upper H ℓ i₁ i₂ : ℝ) ≤ d21Max mBar)}) := by
    intro H hH
    rw [Set.mem_ofPred_eq, isStrongUpperTypical_def] at hH
    simp only [not_and_or, not_forall, not_le] at hH
    rcases hH with hM | ⟨ℓ, hmin, hℓL, hrest⟩
    · exact Or.inl (Set.mem_ofPred_eq.mpr hM.le)
    · refine Or.inr (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hmin, hℓL⟩) ?_)
      simp only [Set.mem_union, Set.mem_ofPred_eq, not_forall, not_le] at hrest ⊢
      rcases hrest with h1 | h2 | h3 | h4 | h5 | h6
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h1))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h2))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h3)))
      · exact Or.inl (Or.inl (Or.inr h4))
      · exact Or.inl (Or.inr h5)
      · exact Or.inr h6
  have hlaw_M : HasLaw (fun H : UniformHypergraph 3 (Fin (3 ^ L)) ↦ #H.edges)
      (ProbabilityTheory.binomial ((3 ^ L).choose 3) q) P := by
    simpa [Fintype.card_fin] using hasLaw_card_edges_binomialRandomMeasure 3 (Fin (3 ^ L)) q
  have hM_bound : P.real {H | (1 + ε) * mBar ≤ (#H.edges : ℝ)} ≤
      Real.exp (-mBar * ε ^ 2 / 3) := by
    simpa [mBar, expectedEdges] using
      measureReal_ge_one_add_mul_le_exp_div_three_of_hasLaw_binomial hlaw_M hε0.le
        (hε_half.trans (by norm_num))
  have hlvl_bound : ∀ ℓ ∈ lvls,
      P.real ({H | ¬ (levelEdgeUpper H ℓ ≤ eMax θ mBar)} ∪
        {H | ¬ ((nu1 H ℓ : ℝ) ≤ nu1Max θ mBar ℓ)} ∪
        {H | ¬ ((nu2Upper H ℓ : ℝ) ≤ nu2Max θ mBar ℓ)} ∪
        {H | ¬ (∀ i : Fin (3 ^ ℓ), (deg11Upper H ℓ i : ℝ) ≤ d11Max mBar)} ∪
        {H | ¬ (∀ i : Fin (3 ^ ℓ), (deg12Upper H ℓ i : ℝ) ≤ d12Max mBar)} ∪
        {H | ¬ (∀ i₁ i₂ : Fin (3 ^ ℓ), i₁ ≠ i₂ →
          (deg21Upper H ℓ i₁ i₂ : ℝ) ≤ d21Max mBar)}) ≤
      (if θ > (2 : ℝ) / 3 then
        2 * (Real.exp 1 / 3) ^ (3 * mBar / ((3 ^ L : ℕ) : ℝ) ^ 2) +
        2 * (Real.exp 1 / 3) ^ (9 * mBar / ((3 ^ L : ℕ) : ℝ)) +
        Real.exp (-mBar * ε ^ 2 / 3)
      else
        9 / (4 * (Real.log mBar) ^ 2) +
        (Real.exp 1 / 3) ^ (3 * mBar ^ ((1 : ℝ) / 3)) +
        (Real.exp 1 / 3) ^ (9 * mBar ^ ((2 : ℝ) / 3))) +
      ((3 ^ L : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (18 * mBar ^ ((1 : ℝ) / 3)) +
      ((3 ^ L : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (9 * mBar ^ ((2 : ℝ) / 3)) +
      (((3 ^ L).choose 2 : ℕ) : ℝ) *
        (13 * Real.exp 1 / 36) ^ (18 * mBar ^ ((1 : ℝ) / 3)) := by
    intro ℓ hℓ
    obtain ⟨hmin, hℓL⟩ := Finset.mem_Icc.mp hℓ
    have hg3 : 3 ≤ 3 ^ ℓ := three_le_pow_of_minLevel hm_pos hm2 hmin
    have hE := prob_not_levelEdgeUpper_bound hℓL hg3 θ q hε0 hε_half hm_pos hlog_pos hmin
    have h1 := prob_not_nu1_bound hℓL θ q hm_pos hmin
    have h2 := prob_not_nu2Upper_bound hℓL hg3 θ q hm_pos hmin
    have hd11 := prob_not_deg11Upper_bound hℓL hg3 q hm_pos hmin
    have hd12 := prob_not_deg12Upper_bound hℓL hg3 q hm_pos hmin
    have hd21 := prob_not_deg21Upper_bound hℓL hg3 hL3 q hm_pos hmin
    have hg_le_N : ((3 ^ ℓ : ℕ) : ℝ) ≤ ((3 ^ L : ℕ) : ℝ) := by
      exact_mod_cast Nat.pow_le_pow_right (by decide) hℓL
    have hg2_le_N2 : (((3 ^ ℓ).choose 2 : ℕ) : ℝ) ≤ (((3 ^ L).choose 2 : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose 2 (Nat.pow_le_pow_right (by decide) hℓL)
    have h_union : P.real ({H | ¬ (levelEdgeUpper H ℓ ≤ eMax θ mBar)} ∪
        {H | ¬ ((nu1 H ℓ : ℝ) ≤ nu1Max θ mBar ℓ)} ∪
        {H | ¬ ((nu2Upper H ℓ : ℝ) ≤ nu2Max θ mBar ℓ)} ∪
        {H | ¬ (∀ i : Fin (3 ^ ℓ), (deg11Upper H ℓ i : ℝ) ≤ d11Max mBar)} ∪
        {H | ¬ (∀ i : Fin (3 ^ ℓ), (deg12Upper H ℓ i : ℝ) ≤ d12Max mBar)} ∪
        {H | ¬ (∀ i₁ i₂ : Fin (3 ^ ℓ), i₁ ≠ i₂ →
          (deg21Upper H ℓ i₁ i₂ : ℝ) ≤ d21Max mBar)}) ≤
        P.real {H | ¬ (levelEdgeUpper H ℓ ≤ eMax θ mBar)} +
        P.real {H | ¬ ((nu1 H ℓ : ℝ) ≤ nu1Max θ mBar ℓ)} +
        P.real {H | ¬ ((nu2Upper H ℓ : ℝ) ≤ nu2Max θ mBar ℓ)} +
        P.real {H | ¬ (∀ i : Fin (3 ^ ℓ), (deg11Upper H ℓ i : ℝ) ≤ d11Max mBar)} +
        P.real {H | ¬ (∀ i : Fin (3 ^ ℓ), (deg12Upper H ℓ i : ℝ) ≤ d12Max mBar)} +
        P.real {H | ¬ (∀ i₁ i₂ : Fin (3 ^ ℓ), i₁ ≠ i₂ →
          (deg21Upper H ℓ i₁ i₂ : ℝ) ≤ d21Max mBar)} := by
      have u1 := measureReal_union_le (μ := P)
        ({H : UniformHypergraph 3 (Fin (3 ^ L)) | ¬ (levelEdgeUpper H ℓ ≤ eMax θ mBar)} ∪
         {H | ¬ ((nu1 H ℓ : ℝ) ≤ nu1Max θ mBar ℓ)} ∪
         {H | ¬ ((nu2Upper H ℓ : ℝ) ≤ nu2Max θ mBar ℓ)} ∪
         {H | ¬ (∀ i : Fin (3 ^ ℓ), (deg11Upper H ℓ i : ℝ) ≤ d11Max mBar)} ∪
         {H | ¬ (∀ i : Fin (3 ^ ℓ), (deg12Upper H ℓ i : ℝ) ≤ d12Max mBar)})
        {H | ¬ (∀ i₁ i₂ : Fin (3 ^ ℓ), i₁ ≠ i₂ →
          (deg21Upper H ℓ i₁ i₂ : ℝ) ≤ d21Max mBar)}
      have u2 := measureReal_union_le (μ := P)
        ({H : UniformHypergraph 3 (Fin (3 ^ L)) | ¬ (levelEdgeUpper H ℓ ≤ eMax θ mBar)} ∪
         {H | ¬ ((nu1 H ℓ : ℝ) ≤ nu1Max θ mBar ℓ)} ∪
         {H | ¬ ((nu2Upper H ℓ : ℝ) ≤ nu2Max θ mBar ℓ)} ∪
         {H | ¬ (∀ i : Fin (3 ^ ℓ), (deg11Upper H ℓ i : ℝ) ≤ d11Max mBar)})
        {H | ¬ (∀ i : Fin (3 ^ ℓ), (deg12Upper H ℓ i : ℝ) ≤ d12Max mBar)}
      have u3 := measureReal_union_le (μ := P)
        ({H : UniformHypergraph 3 (Fin (3 ^ L)) | ¬ (levelEdgeUpper H ℓ ≤ eMax θ mBar)} ∪
         {H | ¬ ((nu1 H ℓ : ℝ) ≤ nu1Max θ mBar ℓ)} ∪
         {H | ¬ ((nu2Upper H ℓ : ℝ) ≤ nu2Max θ mBar ℓ)})
        {H | ¬ (∀ i : Fin (3 ^ ℓ), (deg11Upper H ℓ i : ℝ) ≤ d11Max mBar)}
      have u4 := measureReal_union_le (μ := P)
        ({H : UniformHypergraph 3 (Fin (3 ^ L)) | ¬ (levelEdgeUpper H ℓ ≤ eMax θ mBar)} ∪
         {H | ¬ ((nu1 H ℓ : ℝ) ≤ nu1Max θ mBar ℓ)})
        {H | ¬ ((nu2Upper H ℓ : ℝ) ≤ nu2Max θ mBar ℓ)}
      have u5 := measureReal_union_le (μ := P)
        {H : UniformHypergraph 3 (Fin (3 ^ L)) | ¬ (levelEdgeUpper H ℓ ≤ eMax θ mBar)}
        {H | ¬ ((nu1 H ℓ : ℝ) ≤ nu1Max θ mBar ℓ)}
      linarith
    have hd11' : ((3 ^ ℓ : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (18 * mBar ^ ((1 : ℝ) / 3)) ≤
        ((3 ^ L : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (18 * mBar ^ ((1 : ℝ) / 3)) :=
      mul_le_mul_of_nonneg_right hg_le_N (Real.rpow_nonneg (by positivity) _)
    have hd12' : ((3 ^ ℓ : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (9 * mBar ^ ((2 : ℝ) / 3)) ≤
        ((3 ^ L : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (9 * mBar ^ ((2 : ℝ) / 3)) :=
      mul_le_mul_of_nonneg_right hg_le_N (Real.rpow_nonneg (by positivity) _)
    have hd21' : (((3 ^ ℓ).choose 2 : ℕ) : ℝ) *
        (13 * Real.exp 1 / 36) ^ (18 * mBar ^ ((1 : ℝ) / 3)) ≤
        (((3 ^ L).choose 2 : ℕ) : ℝ) *
        (13 * Real.exp 1 / 36) ^ (18 * mBar ^ ((1 : ℝ) / 3)) :=
      mul_le_mul_of_nonneg_right hg2_le_N2 (Real.rpow_nonneg (by positivity) _)
    have hbase_le : Real.exp 1 / 3 ≤ 1 := by
      have := Real.exp_one_lt_three.le
      linarith
    by_cases hθ : θ > (2 : ℝ) / 3
    · simp only [hθ, ↓reduceIte] at hE h1 h2 ⊢
      have hg2_pos : (0 : ℝ) < ((3 ^ ℓ : ℕ) : ℝ) ^ 2 := by positivity
      have hN2_pos : (0 : ℝ) < ((3 ^ L : ℕ) : ℝ) ^ 2 := by positivity
      have hg_pos : (0 : ℝ) < ((3 ^ ℓ : ℕ) : ℝ) := by positivity
      have hN_pos : (0 : ℝ) < ((3 ^ L : ℕ) : ℝ) := by positivity
      have h_exp1 : (Real.exp 1 / 3) ^ (3 * mBar / ((3 ^ ℓ : ℕ) : ℝ) ^ 2) ≤
          (Real.exp 1 / 3) ^ (3 * mBar / ((3 ^ L : ℕ) : ℝ) ^ 2) :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) hbase_le
          (div_le_div_of_nonneg_left (by positivity) hg2_pos (sq_le_sq.mpr
            (by rw [abs_of_pos hg_pos, abs_of_pos hN_pos]; exact hg_le_N)))
      have h_exp2 : (Real.exp 1 / 3) ^ (9 * mBar / ((3 ^ ℓ : ℕ) : ℝ)) ≤
          (Real.exp 1 / 3) ^ (9 * mBar / ((3 ^ L : ℕ) : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_ge (by positivity) hbase_le
          (div_le_div_of_nonneg_left (by positivity) hg_pos hg_le_N)
      have hsum_top : P.real {H | ¬ (levelEdgeUpper H ℓ ≤ eMax θ mBar)} +
          P.real {H | ¬ ((nu1 H ℓ : ℝ) ≤ nu1Max θ mBar ℓ)} +
          P.real {H | ¬ ((nu2Upper H ℓ : ℝ) ≤ nu2Max θ mBar ℓ)} ≤
          2 * (Real.exp 1 / 3) ^ (3 * mBar / ((3 ^ L : ℕ) : ℝ) ^ 2) +
          2 * (Real.exp 1 / 3) ^ (9 * mBar / ((3 ^ L : ℕ) : ℝ)) +
          Real.exp (-mBar * ε ^ 2 / 3) := by
        linarith
      linarith [hd11.trans hd11', hd12.trans hd12', hd21.trans hd21']
    · simp only [hθ, ↓reduceIte] at hE h1 h2 ⊢
      linarith [hd11.trans hd11', hd12.trans hd12', hd21.trans hd21']
  have hcard_lvls : (#lvls : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by
    have hsub_range : lvls ⊆ Finset.range (L + 1) := fun ℓ hℓ ↦
      Finset.mem_range.mpr (by have := (Finset.mem_Icc.mp hℓ).2; omega)
    exact_mod_cast (Finset.card_le_card hsub_range).trans_eq (Finset.card_range (L + 1))
  set B_lvl : ℝ :=
    (if θ > (2 : ℝ) / 3 then
      2 * (Real.exp 1 / 3) ^ (3 * mBar / ((3 ^ L : ℕ) : ℝ) ^ 2) +
      2 * (Real.exp 1 / 3) ^ (9 * mBar / ((3 ^ L : ℕ) : ℝ)) +
      Real.exp (-mBar * ε ^ 2 / 3)
    else
      9 / (4 * (Real.log mBar) ^ 2) +
      (Real.exp 1 / 3) ^ (3 * mBar ^ ((1 : ℝ) / 3)) +
      (Real.exp 1 / 3) ^ (9 * mBar ^ ((2 : ℝ) / 3))) +
    ((3 ^ L : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (18 * mBar ^ ((1 : ℝ) / 3)) +
    ((3 ^ L : ℕ) : ℝ) * (Real.exp 1 / 3) ^ (9 * mBar ^ ((2 : ℝ) / 3)) +
    (((3 ^ L).choose 2 : ℕ) : ℝ) *
      (13 * Real.exp 1 / 36) ^ (18 * mBar ^ ((1 : ℝ) / 3))
  have hB_nn : 0 ≤ B_lvl := by
    dsimp only [B_lvl]
    split_ifs <;> positivity
  calc P.real {H | ¬ IsStrongUpperTypical θ mBar ε H}
      ≤ P.real ({H | (1 + ε) * mBar ≤ (#H.edges : ℝ)} ∪
          ⋃ ℓ ∈ lvls, _) := measureReal_mono hsub (measure_ne_top P _)
    _ ≤ P.real {H | (1 + ε) * mBar ≤ (#H.edges : ℝ)} +
          P.real (⋃ ℓ ∈ lvls, _) := measureReal_union_le _ _
    _ ≤ Real.exp (-mBar * ε ^ 2 / 3) + ∑ ℓ ∈ lvls, P.real _ :=
        add_le_add hM_bound (measureReal_biUnion_finset_le _ _)
    _ ≤ Real.exp (-mBar * ε ^ 2 / 3) + ∑ _ℓ ∈ lvls, B_lvl :=
        add_le_add le_rfl (Finset.sum_le_sum hlvl_bound)
    _ = Real.exp (-mBar * ε ^ 2 / 3) + (#lvls : ℝ) * B_lvl := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.exp (-mBar * ε ^ 2 / 3) + ((L + 1 : ℕ) : ℝ) * B_lvl :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hcard_lvls hB_nn)

end FiniteSampleBounds

end Papers.arxiv_2605_09970
