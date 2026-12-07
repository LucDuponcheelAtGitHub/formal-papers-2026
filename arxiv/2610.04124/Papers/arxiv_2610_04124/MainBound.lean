module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ioannis Kakatelis, "An upper bound on the
   proper hat guessing number of graphs", arXiv:2610.04124v2, https://arxiv.org/abs/2610.04124.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_04124.AuxiliaryGraph
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Main Upper Bound and Linear Corollaries for the Proper Hat Guessing Number

Formalizes the remainder of Section 3, Theorem 1.1 (`main.tex:117–120`), Corollary 1.3
(`main.tex:137–140`), and the $\gamma/\zeta$ bound (`main.tex:141, 384–386`) from
Ioannis Kakatelis, *An upper bound on the proper hat guessing number of graphs*
(`arXiv:2610.04124v2`, 2026-10-06), `main.tex`:

- Weighted degree lower bound `Papers.arxiv_2610_04124.sum_X_two_le_ge` and
  `Papers.arxiv_2610_04124.weightedXSum_ge_sumX_add`.
- Denominator upper bound `Papers.arxiv_2610_04124.sumX_le_card_X1_div`.
- Key rational-parameter inequality `Papers.arxiv_2610_04124.card_div_card_sub_maxDegree_ge_min`.
- Main upper bound `Papers.arxiv_2610_04124.properHatGuessingNumber_le`.
- Linear upper bound `Papers.arxiv_2610_04124.properHatGuessingNumber_le_linear`,
  `Papers.arxiv_2610_04124.properHatGuessingNumber_le_two_sub_zeta`,
  and `Papers.arxiv_2610_04124.exists_zeta_properHatGuessingNumber_le`.
- Sharpness checks on `K₂` and `K₃` and a non-complete joint-hypothesis witness on `K₃ ⊔ K₁`.

## Formalization Notes

In `main.tex`, Lemma 3.5 (`main.tex:240–242`) omits `SimpleGraph.HatStrategy.AvoidsNeighbors`
and the non-zero denominator guard `2 < k`, and Theorem 1.1 (`main.tex:117–120`) together with its
proof has negative radicand `2n² + 2nΔ - 10n + 9 = -3` when `(n, Δ) ∈ {(2, 0), (3, 0)}`, where
real square root is undefined. Consequently, `Papers.arxiv_2610_04124.properHatGuessingNumber_le`
explicitly assumes `0 ≤ 2n² + 2nΔ - 10n + 9`, while on `(⊥ : SimpleGraph (Fin 2))` and
`(⊥ : SimpleGraph (Fin 3))` the exact value is `1` (`SimpleGraph.properHatGuessingNumber_bot`).
See `Papers.arxiv_2610_04124.Errata`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2610_04124

section QuantitativeBounds

variable {V : Type*} [Fintype V]

/-- **Divided upper/lower edge inequality**: under a proper winning neighbor-avoiding strategy
with `2 < k`, `|X₁| * (n - 1 - Δ) / (k - 2) ≤ ∑_{i=2}^n i |Xᵢ|`. -/
theorem sum_X_two_le_ge {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {S : G.HatStrategy (Fin k)} [DecidableRel (auxGraph G S).Adj]
    (hS : S.IsProperWinning) (havoid : S.AvoidsNeighbors) (hk : 2 < k) :
    (#(X1 G S) : ℝ) * ((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) / ((k : ℝ) - 2) ≤
      ∑ i ∈ Finset.Icc 2 (Fintype.card V), (i : ℝ) * (#(X G S i) : ℝ) := by
  classical
  have hbounds := edgeFinset_auxGraph_bounds hS havoid
  have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (2 : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hk
    linarith
  have hrhs :
      ∑ i ∈ Finset.Icc 2 (Fintype.card V),
          (i : ℝ) * ((k : ℝ) - 2) * (#(X G S i) : ℝ) =
        ((k : ℝ) - 2) * ∑ i ∈ Finset.Icc 2 (Fintype.card V), (i : ℝ) * (#(X G S i) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hchain :
      ((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) * (#(X1 G S) : ℝ) ≤
        ((k : ℝ) - 2) * ∑ i ∈ Finset.Icc 2 (Fintype.card V), (i : ℝ) * (#(X G S i) : ℝ) :=
    hbounds.1.trans (hbounds.2.trans_eq hrhs)
  rw [div_le_iff₀ hk2_pos]
  linarith

/-- **Weighted `X`-sum lower bound**: under a proper winning neighbor-avoiding strategy with
`2 < k`, `∑_{i=1}^n i |Xᵢ| ≥ ∑_{i=1}^n |Xᵢ| + (1/2) * |X₁| * (n - 1 - Δ) / (k - 2)`. -/
theorem weightedXSum_ge_sumX_add {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {S : G.HatStrategy (Fin k)} [DecidableRel (auxGraph G S).Adj]
    (hS : S.IsProperWinning) (havoid : S.AvoidsNeighbors) (hk : 2 < k) :
    (∑ i ∈ Finset.Icc 1 (Fintype.card V), (#(X G S i) : ℝ)) +
        (1 / 2 : ℝ) * (#(X1 G S) : ℝ) *
          (((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) / ((k : ℝ) - 2)) ≤
      ∑ i ∈ Finset.Icc 1 (Fintype.card V), (i : ℝ) * (#(X G S i) : ℝ) := by
  have hneV : Nonempty V := hS.nonempty
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hIcc : Finset.Icc 1 (Fintype.card V) = insert 1 (Finset.Icc 2 (Fintype.card V)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 (Fintype.card V) := by
    simp only [Finset.mem_Icc]
    omega
  have hsplit_W :
      ∑ i ∈ Finset.Icc 1 (Fintype.card V), (i : ℝ) * (#(X G S i) : ℝ) =
        (#(X G S 1) : ℝ) +
          ∑ i ∈ Finset.Icc 2 (Fintype.card V), (i : ℝ) * (#(X G S i) : ℝ) := by
    rw [hIcc, Finset.sum_insert hnot]
    simp
  have hsplit_A :
      ∑ i ∈ Finset.Icc 1 (Fintype.card V), (#(X G S i) : ℝ) =
        (#(X G S 1) : ℝ) +
          ∑ i ∈ Finset.Icc 2 (Fintype.card V), (#(X G S i) : ℝ) := by
    rw [hIcc, Finset.sum_insert hnot]
  have htail :
      (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 2 (Fintype.card V), (i : ℝ) * (#(X G S i) : ℝ) ≤
        ∑ i ∈ Finset.Icc 2 (Fintype.card V), ((i : ℝ) - 1) * (#(X G S i) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi2 : (2 : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hi).1
    have hX_nn : (0 : ℝ) ≤ (#(X G S i) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hdiff :
      ∑ i ∈ Finset.Icc 2 (Fintype.card V), (i : ℝ) * (#(X G S i) : ℝ) -
          ∑ i ∈ Finset.Icc 2 (Fintype.card V), (#(X G S i) : ℝ) =
        ∑ i ∈ Finset.Icc 2 (Fintype.card V), ((i : ℝ) - 1) * (#(X G S i) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hdiv := sum_X_two_le_ge hS havoid hk
  have hdiv' :
      (1 / 2 : ℝ) * (#(X1 G S) : ℝ) *
          (((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) / ((k : ℝ) - 2)) ≤
        (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 2 (Fintype.card V), (i : ℝ) * (#(X G S i) : ℝ) := by
    calc (1 / 2 : ℝ) * (#(X1 G S) : ℝ) *
          (((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) / ((k : ℝ) - 2))
        = (1 / 2 : ℝ) * ((#(X1 G S) : ℝ) *
            ((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) / ((k : ℝ) - 2)) := by ring
      _ ≤ (1 / 2 : ℝ) * ∑ i ∈ Finset.Icc 2 (Fintype.card V), (i : ℝ) * (#(X G S i) : ℝ) :=
          mul_le_mul_of_nonneg_left hdiv (by norm_num)
  linarith

/-- **Denominator upper bound**: if `S.IsProperWinning`, `G.maxDegree < k`, and
`n / (k - Δ) < 2`, then `∑_{i=1}^n |Xᵢ| ≤ |X₁| / (2 - n / (k - Δ))`. -/
theorem sumX_le_card_X1_div (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    {S : G.HatStrategy (Fin k)} [DecidableRel (auxGraph G S).Adj]
    (hS : S.IsProperWinning) (hk : G.maxDegree < k)
    (hlt : (Fintype.card V : ℝ) / ((k : ℝ) - (G.maxDegree : ℝ)) < 2) :
    ∑ i ∈ Finset.Icc 1 (Fintype.card V), (#(X G S i) : ℝ) ≤
      (#(X1 G S) : ℝ) / (2 - (Fintype.card V : ℝ) / ((k : ℝ) - (G.maxDegree : ℝ))) := by
  have hneV : Nonempty V := hS.nonempty
  have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have hIcc : Finset.Icc 1 (Fintype.card V) = insert 1 (Finset.Icc 2 (Fintype.card V)) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (1 : ℕ) ∉ Finset.Icc 2 (Fintype.card V) := by
    simp only [Finset.mem_Icc]
    omega
  let r : ℝ := (Fintype.card V : ℝ) / ((k : ℝ) - (G.maxDegree : ℝ))
  let A : ℝ := ∑ i ∈ Finset.Icc 1 (Fintype.card V), (#(X G S i) : ℝ)
  let B : ℝ := ∑ i ∈ Finset.Icc 2 (Fintype.card V), (#(X G S i) : ℝ)
  let W : ℝ := ∑ i ∈ Finset.Icc 1 (Fintype.card V), (i : ℝ) * (#(X G S i) : ℝ)
  have hA_pos : 0 < A := by
    dsimp only [A]
    exact_mod_cast pos_sum_card_X_of_lt_two G hS hk hlt
  have hA_split : A = (#(X1 G S) : ℝ) + B := by
    dsimp only [A, B]
    rw [hIcc, Finset.sum_insert hnot, X_one]
  have hW_split :
      W = (#(X1 G S) : ℝ) + ∑ i ∈ Finset.Icc 2 (Fintype.card V), (i : ℝ) * (#(X G S i) : ℝ) := by
    dsimp only [W]
    rw [hIcc, Finset.sum_insert hnot, X_one]
    simp
  have h2B_le : 2 * B ≤ ∑ i ∈ Finset.Icc 2 (Fintype.card V), (i : ℝ) * (#(X G S i) : ℝ) := by
    dsimp only [B]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi2 : (2 : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr (Finset.mem_Icc.mp hi).1
    exact mul_le_mul_of_nonneg_right hi2 (Nat.cast_nonneg _)
  have hratio : W ≤ r * A := by
    have hle := weightedXSum_div_sumX_le G hS hk hlt
    exact (div_le_iff₀ hA_pos).mp hle
  have hlin : (2 - r) * A ≤ (#(X1 G S) : ℝ) := by linarith
  have hden_pos : 0 < 2 - r := by linarith
  exact (le_div_iff₀ hden_pos).mpr (by linarith)

/-- **Key rational-parameter bound**: if `G.HasProperWinningStrategy k`, `G.maxDegree < k`, and
`2 < k`, then `min 2 (1 + (2 - n / (k - Δ)) * ((1/2) * (n - 1 - Δ) / (k - 2))) ≤ n / (k - Δ)`. -/
theorem card_div_card_sub_maxDegree_ge_min (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (h : G.HasProperWinningStrategy k) (hkΔ : G.maxDegree < k) (hk2 : 2 < k) :
    min (2 : ℝ)
        (1 + (2 - (Fintype.card V : ℝ) / ((k : ℝ) - (G.maxDegree : ℝ))) *
          ((1 / 2 : ℝ) * (((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) / ((k : ℝ) - 2)))) ≤
      (Fintype.card V : ℝ) / ((k : ℝ) - (G.maxDegree : ℝ)) := by
  classical
  let r : ℝ := (Fintype.card V : ℝ) / ((k : ℝ) - (G.maxDegree : ℝ))
  by_cases hr2 : 2 ≤ r
  · exact (min_le_left _ _).trans hr2
  · have hlt : r < 2 := lt_of_not_ge hr2
    obtain ⟨_, S₀, hS₀⟩ := h
    obtain ⟨S, hS, havoid⟩ := hS₀.exists_avoidsNeighbors
    have hneV : Nonempty V := hS.nonempty
    let A : ℝ := ∑ i ∈ Finset.Icc 1 (Fintype.card V), (#(X G S i) : ℝ)
    let W : ℝ := ∑ i ∈ Finset.Icc 1 (Fintype.card V), (i : ℝ) * (#(X G S i) : ℝ)
    let E : ℝ := W - A
    have hA_pos : 0 < A := by
      dsimp only [A]
      exact_mod_cast pos_sum_card_X_of_lt_two G hS hkΔ hlt
    have hX1_pos : (0 : ℝ) < (#(X1 G S) : ℝ) := by
      exact_mod_cast pos_card_X1_of_lt_two G hS hkΔ hlt
    have hWA : W ≤ r * A := by
      exact (div_le_iff₀ hA_pos).mp (weightedXSum_div_sumX_le G hS hkΔ hlt)
    have hE_upper : E ≤ (r - 1) * A := by
      dsimp only [E]
      linarith
    have hE_lower :
        (1 / 2 : ℝ) * (#(X1 G S) : ℝ) *
            (((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) / ((k : ℝ) - 2)) ≤ E := by
      dsimp only [E, W, A]
      linarith [weightedXSum_ge_sumX_add hS havoid hk2]
    have hA_upper : (2 - r) * A ≤ (#(X1 G S) : ℝ) := by
      have hden_pos : 0 < 2 - r := by linarith
      have hdiv : A ≤ (#(X1 G S) : ℝ) / (2 - r) := sumX_le_card_X1_div G hS hkΔ hlt
      have hmul : A * (2 - r) ≤ (#(X1 G S) : ℝ) := (le_div_iff₀ hden_pos).mp hdiv
      linarith
    have hr1_nn : 0 ≤ r - 1 := by
      have hV_pos : 1 ≤ Fintype.card V := Fintype.card_pos
      have hmax_le : G.maxDegree ≤ Fintype.card V - 1 :=
        G.maxDegree_le_of_forall_degree_le _ fun v ↦
          Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
      have hnum_nn : (0 : ℝ) ≤ (Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ) := by
        have : (G.maxDegree : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
          have := Nat.cast_le (α := ℝ).mpr hmax_le
          rwa [Nat.cast_sub hV_pos, Nat.cast_one] at this
        linarith
      have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by
        have : (2 : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hk2
        linarith
      have hE_nn : 0 ≤ E :=
        le_trans (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
          (div_nonneg hnum_nn hk2_pos.le)) hE_lower
      have hA_le : A ≤ r * A := by
        have : A ≤ W := by dsimp only [E] at hE_nn; linarith
        exact this.trans hWA
      nlinarith
    have h2r_nn : 0 ≤ 2 - r := by linarith
    have hprod1 : (2 - r) * E * A ≤ (2 - r) * ((r - 1) * A) * A := by
      have h1 : (2 - r) * E ≤ (2 - r) * ((r - 1) * A) :=
        mul_le_mul_of_nonneg_left hE_upper h2r_nn
      exact mul_le_mul_of_nonneg_right h1 hA_pos.le
    have hprod2 : (2 - r) * ((r - 1) * A) * A ≤ (#(X1 G S) : ℝ) * (r - 1) * A := by
      have hcoef_nn : 0 ≤ (r - 1) * A := mul_nonneg hr1_nn hA_pos.le
      calc (2 - r) * ((r - 1) * A) * A
          = ((2 - r) * A) * ((r - 1) * A) := by ring
        _ ≤ (#(X1 G S) : ℝ) * ((r - 1) * A) := mul_le_mul_of_nonneg_right hA_upper hcoef_nn
        _ = (#(X1 G S) : ℝ) * (r - 1) * A := by ring
    have hprod_mid : (2 - r) * E ≤ (#(X1 G S) : ℝ) * (r - 1) := by
      nlinarith [hprod1, hprod2, hA_pos]
    have hlow :
        (2 - r) * ((1 / 2 : ℝ) * (((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) / ((k : ℝ) - 2))) *
            (#(X1 G S) : ℝ) ≤
          (2 - r) * E := by
      calc (2 - r) * ((1 / 2 : ℝ) *
              (((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) / ((k : ℝ) - 2))) *
              (#(X1 G S) : ℝ)
          = (2 - r) * ((1 / 2 : ℝ) * (#(X1 G S) : ℝ) *
              (((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) / ((k : ℝ) - 2))) := by ring
        _ ≤ (2 - r) * E := mul_le_mul_of_nonneg_left hE_lower h2r_nn
    have hcancel :
        (2 - r) * ((1 / 2 : ℝ) *
            (((Fintype.card V : ℝ) - 1 - (G.maxDegree : ℝ)) / ((k : ℝ) - 2))) ≤ r - 1 := by
      nlinarith [hlow, hprod_mid, hX1_pos]
    exact (min_le_right _ _).trans (by linarith)

end QuantitativeBounds

section MainTheoremAndCorollaries

private lemma properHatGuessingNumber_eq_one_of_maxDegree_zero {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hΔ : G.maxDegree = 0) :
    G.properHatGuessingNumber = 1 := by
  have hbot : G = ⊥ := by
    ext u v
    refine ⟨fun hadj ↦ ?_, False.elim⟩
    have hdeg_pos : 0 < G.degree u := by
      rw [← G.card_neighborFinset_eq_degree u]
      exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr hadj⟩
    have hle := G.degree_le_maxDegree u
    omega
  rw [hbot, SimpleGraph.properHatGuessingNumber_bot]

private lemma radicand_ge_one_of_not_isolated_small {n Δ : ℕ} (hn : 1 ≤ n)
    (hcase : ¬ ((n = 2 ∨ n = 3) ∧ Δ = 0)) :
    (1 : ℝ) ≤ 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) * (Δ : ℝ) - 10 * (n : ℝ) + 9 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hΔ0 : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg Δ
  by_cases hn4 : 4 ≤ n
  · have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hquad : (1 : ℝ) ≤ 2 * (n : ℝ) ^ 2 - 10 * (n : ℝ) + 9 := by nlinarith
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ 2 * (n : ℝ) by linarith) hΔ0]
  · have hn_le3 : n ≤ 3 := by omega
    by_cases hn1' : n = 1
    · subst hn1'; norm_num; linarith
    · have hn2 : 2 ≤ n := by omega
      have hΔ1 : 1 ≤ Δ := by
        by_contra h0
        have hΔeq : Δ = 0 := by omega
        exact hcase ⟨by omega, hΔeq⟩
      have hn2r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hΔ1r : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
      have hquad : (1 : ℝ) ≤ 2 * (n : ℝ) ^ 2 - 8 * (n : ℝ) + 9 := by nlinarith
      nlinarith

/-- **Main upper bound**: for any finite graph `G` with `n` vertices
and maximum degree `Δ` satisfying `0 ≤ 2n² + 2nΔ - 10n + 9` (equivalently, all finite graphs
except `(n, Δ) ∈ {(2, 0), (3, 0)}`), `HG_P(G) ≤ 3/2 + Δ + √(2n² + 2nΔ - 10n + 9) / 2`. -/
theorem properHatGuessingNumber_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj]
    (hrad : 0 ≤ 2 * (Fintype.card V : ℝ) ^ 2 +
      2 * (Fintype.card V : ℝ) * (G.maxDegree : ℝ) -
      10 * (Fintype.card V : ℝ) + 9) :
    (G.properHatGuessingNumber : ℝ) ≤
      3 / 2 + (G.maxDegree : ℝ) +
        Real.sqrt (2 * (Fintype.card V : ℝ) ^ 2 +
          2 * (Fintype.card V : ℝ) * (G.maxDegree : ℝ) -
          10 * (Fintype.card V : ℝ) + 9) / 2 := by
  by_cases hV : IsEmpty V
  · have h0 : G.properHatGuessingNumber = 0 := SimpleGraph.properHatGuessingNumber_of_isEmpty G
    have hcard : Fintype.card V = 0 := Fintype.card_eq_zero
    have hΔ0 : G.maxDegree = 0 :=
      Nat.eq_zero_of_le_zero (G.maxDegree_le_of_forall_degree_le _ fun v ↦ isEmptyElim v)
    rw [h0, hcard, hΔ0]
    have hsq9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [hsq9]
  · have hneV : Nonempty V := not_isEmpty_iff.mp hV
    have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos
    set k : ℕ := G.properHatGuessingNumber
    set n : ℕ := Fintype.card V
    set Δ : ℕ := G.maxDegree
    set rad : ℝ := 2 * (n : ℝ) ^ 2 + 2 * (n : ℝ) * (Δ : ℝ) - 10 * (n : ℝ) + 9
    have hk_win : G.HasProperWinningStrategy k :=
      SimpleGraph.hasProperWinningStrategy_iff_pos_le.mpr
        ⟨SimpleGraph.properHatGuessingNumber_pos G, le_rfl⟩
    by_cases hk_le : k ≤ Δ + 2
    · have hiso : ¬ ((n = 2 ∨ n = 3) ∧ Δ = 0) := by
        rintro ⟨hn23, hΔ0⟩
        have hrad_neg : rad = -3 := by
          rcases hn23 with hn2 | hn3
          · dsimp only [rad]; rw [hn2, hΔ0]; norm_num
          · dsimp only [rad]; rw [hn3, hΔ0]; norm_num
        have hrad' : 0 ≤ rad := hrad
        linarith
      have hrad1 : (1 : ℝ) ≤ rad := radicand_ge_one_of_not_isolated_small hn_pos hiso
      have hsqrt1 : (1 : ℝ) ≤ Real.sqrt rad := Real.one_le_sqrt.mpr hrad1
      have hkr : (k : ℝ) ≤ (Δ : ℝ) + 2 := by exact_mod_cast hk_le
      linarith
    · have hk_gt : Δ + 2 < k := lt_of_not_ge hk_le
      have hkΔ : Δ < k := by omega
      have hk2 : 2 < k := by omega
      have hk_minus_Δ_pos : (0 : ℝ) < (k : ℝ) - (Δ : ℝ) := by
        have : (Δ : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hkΔ
        linarith
      have hk_minus_2_pos : (0 : ℝ) < (k : ℝ) - 2 := by
        have : (2 : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hk2
        linarith
      have hmin := card_div_card_sub_maxDegree_ge_min G hk_win hkΔ hk2
      rcases min_le_iff.mp hmin with hge2 | hcase2
      · have hk_le_half : (k : ℝ) ≤ (n : ℝ) / 2 + (Δ : ℝ) := by
          have hmul : 2 * ((k : ℝ) - (Δ : ℝ)) ≤ (n : ℝ) := (le_div_iff₀ hk_minus_Δ_pos).mp hge2
          linarith
        have hk_gt_r : (Δ : ℝ) + 2 < (k : ℝ) := by exact_mod_cast hk_gt
        have hn5 : 5 ≤ n := by
          have : (4 : ℝ) < (n : ℝ) := by linarith
          exact_mod_cast this
        have hsq : ((n : ℝ) - 3) ^ 2 ≤ rad := by
          dsimp only [rad]
          have hsub : rad - ((n : ℝ) - 3) ^ 2 = (n : ℝ) * ((n : ℝ) + 2 * (Δ : ℝ) - 4) := by ring
          have hn5r : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn5
          have hΔ0r : (0 : ℝ) ≤ (Δ : ℝ) := Nat.cast_nonneg Δ
          have hprod : 0 ≤ (n : ℝ) * ((n : ℝ) + 2 * (Δ : ℝ) - 4) := by nlinarith
          linarith
        have hle_sqrt : (n : ℝ) - 3 ≤ Real.sqrt rad := Real.le_sqrt_of_sq_le hsq
        linarith
      · have hden2_pos : 0 < 2 * ((k : ℝ) - (Δ : ℝ)) * ((k : ℝ) - 2) := by positivity
        have hmul :
            (1 + (2 - (n : ℝ) / ((k : ℝ) - (Δ : ℝ))) *
                ((1 / 2 : ℝ) * (((n : ℝ) - 1 - (Δ : ℝ)) / ((k : ℝ) - 2)))) *
                (2 * ((k : ℝ) - (Δ : ℝ)) * ((k : ℝ) - 2)) ≤
              ((n : ℝ) / ((k : ℝ) - (Δ : ℝ))) *
                (2 * ((k : ℝ) - (Δ : ℝ)) * ((k : ℝ) - 2)) :=
          mul_le_mul_of_nonneg_right hcase2 hden2_pos.le
        have hL :
            (1 + (2 - (n : ℝ) / ((k : ℝ) - (Δ : ℝ))) *
                ((1 / 2 : ℝ) * (((n : ℝ) - 1 - (Δ : ℝ)) / ((k : ℝ) - 2)))) *
                (2 * ((k : ℝ) - (Δ : ℝ)) * ((k : ℝ) - 2)) =
              2 * ((k : ℝ) - (Δ : ℝ)) * ((k : ℝ) - 2) +
                (2 * ((k : ℝ) - (Δ : ℝ)) - (n : ℝ)) * ((n : ℝ) - 1 - (Δ : ℝ)) := by
          field_simp [hk_minus_Δ_pos.ne', hk_minus_2_pos.ne']
        have hR :
            ((n : ℝ) / ((k : ℝ) - (Δ : ℝ))) * (2 * ((k : ℝ) - (Δ : ℝ)) * ((k : ℝ) - 2)) =
              2 * (n : ℝ) * ((k : ℝ) - 2) := by
          field_simp [hk_minus_Δ_pos.ne']
        rw [hL, hR] at hmul
        have hid :
            (2 * (k : ℝ) - 2 * (Δ : ℝ) - 3) ^ 2 - rad =
              2 * (2 * ((k : ℝ) - (Δ : ℝ)) * ((k : ℝ) - 2) +
                (2 * ((k : ℝ) - (Δ : ℝ)) - (n : ℝ)) * ((n : ℝ) - 1 - (Δ : ℝ)) -
                2 * (n : ℝ) * ((k : ℝ) - 2)) := by
          dsimp only [rad]
          ring
        have hsq : (2 * (k : ℝ) - 2 * (Δ : ℝ) - 3) ^ 2 ≤ rad := by linarith
        have hle_sqrt := Real.le_sqrt_of_sq_le hsq
        linarith

/-- **Linear upper bound** (`5Δ/4 + 3n/4 + 3/2`): for any finite graph `G` with `n` vertices and
maximum degree `Δ`, `HG_P(G) ≤ 5 * Δ / 4 + 3 * n / 4 + 3 / 2`. -/
theorem properHatGuessingNumber_le_linear {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.properHatGuessingNumber : ℝ) ≤
      5 * (G.maxDegree : ℝ) / 4 + 3 * (Fintype.card V : ℝ) / 4 + 3 / 2 := by
  by_cases hV : IsEmpty V
  · have h0 : G.properHatGuessingNumber = 0 := SimpleGraph.properHatGuessingNumber_of_isEmpty G
    have hcard : Fintype.card V = 0 := Fintype.card_eq_zero
    have hΔ0 : G.maxDegree = 0 :=
      Nat.eq_zero_of_le_zero (G.maxDegree_le_of_forall_degree_le _ fun v ↦ isEmptyElim v)
    rw [h0, hcard, hΔ0]
    norm_num
  · have hneV : Nonempty V := not_isEmpty_iff.mp hV
    have hn_pos : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast Fintype.card_pos
    have hΔ_nn : (0 : ℝ) ≤ (G.maxDegree : ℝ) := Nat.cast_nonneg _
    by_cases hiso : (Fintype.card V = 2 ∨ Fintype.card V = 3) ∧ G.maxDegree = 0
    · have hk1 : G.properHatGuessingNumber = 1 :=
        properHatGuessingNumber_eq_one_of_maxDegree_zero G hiso.2
      have hn2 : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by
        rcases hiso.1 with h2 | h2 <;> norm_num [h2]
      rw [hk1, hiso.2]
      norm_num
      linarith
    · have hrad1 : (1 : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ 2 +
          2 * (Fintype.card V : ℝ) * (G.maxDegree : ℝ) -
          10 * (Fintype.card V : ℝ) + 9 :=
        radicand_ge_one_of_not_isolated_small Fintype.card_pos hiso
      have hmain := properHatGuessingNumber_le G (by linarith)
      have hrad_le :
          2 * (Fintype.card V : ℝ) ^ 2 +
              2 * (Fintype.card V : ℝ) * (G.maxDegree : ℝ) - 10 * (Fintype.card V : ℝ) + 9 ≤
            (2 * (Fintype.card V : ℝ)) * ((Fintype.card V : ℝ) + (G.maxDegree : ℝ)) := by
        nlinarith
      have hsqrt_mono :
          Real.sqrt (2 * (Fintype.card V : ℝ) ^ 2 +
              2 * (Fintype.card V : ℝ) * (G.maxDegree : ℝ) - 10 * (Fintype.card V : ℝ) + 9) ≤
            Real.sqrt ((2 * (Fintype.card V : ℝ)) *
              ((Fintype.card V : ℝ) + (G.maxDegree : ℝ))) :=
        Real.sqrt_le_sqrt hrad_le
      have hamgm :
          Real.sqrt ((2 * (Fintype.card V : ℝ)) * ((Fintype.card V : ℝ) + (G.maxDegree : ℝ))) ≤
            (3 * (Fintype.card V : ℝ) + (G.maxDegree : ℝ)) / 2 := by
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        nlinarith [sq_nonneg ((Fintype.card V : ℝ) - (G.maxDegree : ℝ))]
      linarith

/-- **Sub-`2n` asymptotic bound for bounded relative maximum degree**: for every `γ` and every
`ζ < 5 * γ / 4` (in particular for `γ > 0` and `0 < ζ < 5 * γ / 4`), for all sufficiently large
finite graphs `G` satisfying `Δ(G) ≤ (1 - γ) * n`, we have `HG_P(G) ≤ (2 - ζ) * n`. -/
theorem properHatGuessingNumber_le_two_sub_zeta {γ ζ : ℝ} (hζ_lt : ζ < 5 * γ / 4) :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → (G.maxDegree : ℝ) ≤ (1 - γ) * (Fintype.card V : ℝ) →
        (G.properHatGuessingNumber : ℝ) ≤ (2 - ζ) * (Fintype.card V : ℝ) := by
  have hgap_pos : 0 < 5 * γ / 4 - ζ := sub_pos.mpr hζ_lt
  obtain ⟨N, hN⟩ := exists_nat_gt ((3 / 2 : ℝ) / (5 * γ / 4 - ζ))
  refine ⟨N, fun {V} _ G _ hn hΔ ↦ ?_⟩
  have hlin := properHatGuessingNumber_le_linear G
  have hstep :
      (G.properHatGuessingNumber : ℝ) ≤
        (2 - 5 * γ / 4) * (Fintype.card V : ℝ) + 3 / 2 := by
    have hmul :
        5 * (G.maxDegree : ℝ) / 4 ≤ 5 * ((1 - γ) * (Fintype.card V : ℝ)) / 4 := by linarith
    linarith
  have hNr : (3 / 2 : ℝ) / (5 * γ / 4 - ζ) < (Fintype.card V : ℝ) :=
    hN.trans_le (Nat.cast_le.mpr hn)
  have hbound : (3 / 2 : ℝ) < (5 * γ / 4 - ζ) * (Fintype.card V : ℝ) :=
    (div_lt_iff₀' hgap_pos).mp hNr
  linarith

/-- **Existential `γ/ζ` linear upper bound**: for any `γ > 0`, there exist `ζ > 0` and `N : ℕ`
(depending only on `γ`) such that every graph on `n ≥ N` vertices with `Δ(G) ≤ (1 - γ) * n`
satisfies `HG_P(G) ≤ (2 - ζ) * n`. -/
theorem exists_zeta_properHatGuessingNumber_le {γ : ℝ} (hγ : 0 < γ) :
    ∃ ζ > 0, ∃ N : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      N ≤ Fintype.card V → (G.maxDegree : ℝ) ≤ (1 - γ) * (Fintype.card V : ℝ) →
        (G.properHatGuessingNumber : ℝ) ≤ (2 - ζ) * (Fintype.card V : ℝ) :=
  ⟨γ, hγ, properHatGuessingNumber_le_two_sub_zeta (by linarith)⟩

end MainTheoremAndCorollaries

section WitnessesAndSharpness

/-- The main upper bound is sharp on `K₂`: `HG_P(K₂) = 3` equals the Section 1/3 formula. -/
theorem properHatGuessingNumber_le_eq_on_completeGraph_fin_two :
    ((⊤ : SimpleGraph (Fin 2)).properHatGuessingNumber : ℝ) =
      3 / 2 + ((⊤ : SimpleGraph (Fin 2)).maxDegree : ℝ) +
        Real.sqrt (2 * (Fintype.card (Fin 2) : ℝ) ^ 2 +
          2 * (Fintype.card (Fin 2) : ℝ) * ((⊤ : SimpleGraph (Fin 2)).maxDegree : ℝ) -
          10 * (Fintype.card (Fin 2) : ℝ) + 9) / 2 := by
  have hmax : (⊤ : SimpleGraph (Fin 2)).maxDegree = 1 := by decide
  rw [SimpleGraph.properHatGuessingNumber_completeGraph_fin_two, hmax, Fintype.card_fin]
  norm_num

/-- The main upper bound is sharp on `K₃`: `HG_P(K₃) = 5` equals the Section 1/3 formula. -/
theorem properHatGuessingNumber_le_eq_on_completeGraph_fin_three :
    ((⊤ : SimpleGraph (Fin 3)).properHatGuessingNumber : ℝ) =
      3 / 2 + ((⊤ : SimpleGraph (Fin 3)).maxDegree : ℝ) +
        Real.sqrt (2 * (Fintype.card (Fin 3) : ℝ) ^ 2 +
          2 * (Fintype.card (Fin 3) : ℝ) * ((⊤ : SimpleGraph (Fin 3)).maxDegree : ℝ) -
          10 * (Fintype.card (Fin 3) : ℝ) + 9) / 2 := by
  have hmax : (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 := by decide
  rw [SimpleGraph.properHatGuessingNumber_completeGraph_fin_three, hmax, Fintype.card_fin]
  have hrad : (2 : ℝ) * 3 ^ 2 + 2 * 3 * 2 - 10 * 3 + 9 = 3 ^ 2 := by norm_num
  push_cast
  rw [hrad, Real.sqrt_sq (by norm_num)]
  norm_num

private def trianglePlusIso : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ u.val < 3 ∧ v.val < 3
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private instance : DecidableRel trianglePlusIso.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ u.val < 3 ∧ v.val < 3))

private lemma fin5_triangle_win_and_avoid (a₀ a₁ a₂ : Fin 5)
    (h01 : a₀ ≠ a₁) (h12 : a₁ ≠ a₂) (h20 : a₂ ≠ a₀) :
    (2 * a₁ - a₂ = a₀ ∨ 2 * a₂ - a₀ = a₁ ∨ 2 * a₀ - a₁ = a₂) ∧
      2 * a₁ - a₂ ≠ a₁ ∧ 2 * a₁ - a₂ ≠ a₂ ∧
      2 * a₂ - a₀ ≠ a₂ ∧ 2 * a₂ - a₀ ≠ a₀ ∧
      2 * a₀ - a₁ ≠ a₀ ∧ 2 * a₀ - a₁ ≠ a₁ := by
  revert a₀ a₁ a₂
  decide

private def trianglePlusIsoStrategy : trianglePlusIso.HatStrategy (Fin 5) where
  guess u σ :=
    if h0 : u = 0 then
      2 * σ ⟨1, by simp [trianglePlusIso, h0]⟩ - σ ⟨2, by simp [trianglePlusIso, h0]⟩
    else if h1 : u = 1 then
      2 * σ ⟨2, by simp [trianglePlusIso, h1]⟩ - σ ⟨0, by simp [trianglePlusIso, h1]⟩
    else if h2 : u = 2 then
      2 * σ ⟨0, by simp [trianglePlusIso, h2]⟩ - σ ⟨1, by simp [trianglePlusIso, h2]⟩
    else 0

/-- **Intended-domain joint-hypothesis witness**: the non-complete `4`-vertex graph `K₃ ⊔ K₁`
with `k = 5` colors simultaneously satisfies `maxDegree < k`, `2 < k`, `n / (k - Δ) < 2`,
`S.IsProperWinning`, and `S.AvoidsNeighbors`, inhabiting every intermediate hypothesis of Section 3
on a non-complete graph (`n - 1 - Δ > 0`). -/
theorem exists_noncomplete_joint_section3_witness :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj) (S : G.HatStrategy (Fin 5)),
      G.maxDegree = 2 ∧ 2 < 5 ∧ G.maxDegree < 5 ∧
        (Fintype.card (Fin 4) : ℝ) / ((5 : ℝ) - (G.maxDegree : ℝ)) < 2 ∧
        S.IsProperWinning ∧ S.AvoidsNeighbors ∧
        G.HasProperWinningStrategy 5 := by
  refine ⟨trianglePlusIso, inferInstance, trianglePlusIsoStrategy,
    ?_, by decide, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · have hmax : trianglePlusIso.maxDegree = 2 := by decide
    omega
  · have hmax : trianglePlusIso.maxDegree = 2 := by decide
    rw [hmax, Fintype.card_fin]
    norm_num
  · intro c
    have h01 : c 0 ≠ c 1 := c.valid (by simp [trianglePlusIso])
    have h12 : c 1 ≠ c 2 := c.valid (by simp [trianglePlusIso])
    have h20 : c 2 ≠ c 0 := c.valid (by simp [trianglePlusIso])
    obtain ⟨hwin, _⟩ := fin5_triangle_win_and_avoid (c 0) (c 1) (c 2) h01 h12 h20
    rcases hwin with h0 | h1 | h2
    · exact ⟨0, by simpa [trianglePlusIsoStrategy, SimpleGraph.HatStrategy.eval_mk] using h0⟩
    · exact ⟨1, by simpa [trianglePlusIsoStrategy, SimpleGraph.HatStrategy.eval_mk] using h1⟩
    · exact ⟨2, by simpa [trianglePlusIsoStrategy, SimpleGraph.HatStrategy.eval_mk] using h2⟩
  · intro c u ⟨w, hadj⟩
    have h01 : c 0 ≠ c 1 := c.valid (by simp [trianglePlusIso])
    have h12 : c 1 ≠ c 2 := c.valid (by simp [trianglePlusIso])
    have h20 : c 2 ≠ c 0 := c.valid (by simp [trianglePlusIso])
    obtain ⟨_, h0a, h0b, h1a, h1b, h2a, h2b⟩ :=
      fin5_triangle_win_and_avoid (c 0) (c 1) (c 2) h01 h12 h20
    fin_cases u <;> fin_cases w
    all_goals (try exact absurd hadj (by decide))
    · simpa [trianglePlusIsoStrategy, SimpleGraph.HatStrategy.eval_mk] using h0a
    · simpa [trianglePlusIsoStrategy, SimpleGraph.HatStrategy.eval_mk] using h0b
    · simpa [trianglePlusIsoStrategy, SimpleGraph.HatStrategy.eval_mk] using h1b
    · simpa [trianglePlusIsoStrategy, SimpleGraph.HatStrategy.eval_mk] using h1a
    · simpa [trianglePlusIsoStrategy, SimpleGraph.HatStrategy.eval_mk] using h2a
    · simpa [trianglePlusIsoStrategy, SimpleGraph.HatStrategy.eval_mk] using h2b
  · refine ⟨by decide, trianglePlusIsoStrategy, fun c ↦ ?_⟩
    have h01 : c 0 ≠ c 1 := c.valid (by simp [trianglePlusIso])
    have h12 : c 1 ≠ c 2 := c.valid (by simp [trianglePlusIso])
    have h20 : c 2 ≠ c 0 := c.valid (by simp [trianglePlusIso])
    obtain ⟨hwin, _⟩ := fin5_triangle_win_and_avoid (c 0) (c 1) (c 2) h01 h12 h20
    rcases hwin with h0 | h1 | h2
    · exact ⟨0, by simpa [trianglePlusIsoStrategy, SimpleGraph.HatStrategy.eval_mk] using h0⟩
    · exact ⟨1, by simpa [trianglePlusIsoStrategy, SimpleGraph.HatStrategy.eval_mk] using h1⟩
    · exact ⟨2, by simpa [trianglePlusIsoStrategy, SimpleGraph.HatStrategy.eval_mk] using h2⟩

end WitnessesAndSharpness

end Papers.arxiv_2610_04124
