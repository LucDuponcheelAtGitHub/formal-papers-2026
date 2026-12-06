module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fuwei Xie, "A Linear-Time Residue Bound for
   a One-Dimensional (L,V,W) Block-Cover Problem, and a Sharp Heavy-Base Threshold for its
   Exactness", arXiv:2607.23460, https://arxiv.org/abs/2607.23460. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_23460.Exactness
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sharpness at `(3, 6, 4)`, Shift Invariance, Table 1 Thresholds, and Non-Vacuity Witnesses

This module formalizes Section 5.3 (Proposition 2 and Remark 2), the Table 1 threshold values
(Section 6), and joint-hypothesis non-vacuity witnesses for the main theorems of
`arXiv:2607.23460`.

## Main definitions

* `Papers.arxiv_2607_23460.sharpnessProfile`: the bottleneck profile `(17, 16, 13, 16, 17)`
  for `(L, V, W) = (3, 6, 4)` (Proposition 2, `prop:cx`).

## Main results

* `Papers.arxiv_2607_23460.heavyBaseThreshold_364`,
  `Papers.arxiv_2607_23460.heavyBaseThreshold_table1`: exact threshold values for `(3, 6, 4)`
  and all six parameter triples in Table 1.
* `Papers.arxiv_2607_23460.sharpnessProfile_residueBound`,
  `Papers.arxiv_2607_23460.sharpnessProfile_optCost_ge_two`,
  `Papers.arxiv_2607_23460.sharpnessProfile_optCost_eq_four`,
  `Papers.arxiv_2607_23460.prop_sharpness_364`: Proposition 2 (`prop:cx`), showing `K̂ = 1`
  and `K⋆ = 4` (in particular `K̂ < K⋆`) at `min_c a_c = 13 = B(3, 6, 4) - 1`.
* `Papers.arxiv_2607_23460.classResidueBound_add_const_mul_V`,
  `Papers.arxiv_2607_23460.residueBound_add_const_mul_V`,
  `Papers.arxiv_2607_23460.sharpnessProfile_shift_exact`: Remark 2, showing adding a constant
  multiple of `V` preserves `K̂` and restores exactness once `min_c a_c ≥ B`.
* `Papers.arxiv_2607_23460.exactness_W_le_V_nonvacuous`,
  `Papers.arxiv_2607_23460.exactness_not_dvd_nonvacuous`,
  `Papers.arxiv_2607_23460.exactness_generalHeavyBase_nonvacuous`: non-degenerate witnesses
  jointly inhabiting all hypotheses of the exactness theorems.
-/

public section

namespace Papers.arxiv_2607_23460

/-! ### Threshold values for `(3, 6, 4)` and Table 1 (Definition 1 & Section 6) -/

/-- For `(L, V, W) = (3, 6, 4)`, `B₁(3, 6) = 10`. -/
theorem heavyBaseB1_364 : heavyBaseB1 3 6 = 10 := by
  rw [heavyBaseB1_eq]

/-- For `(L, V, W) = (3, 6, 4)`, `B₂(3, 6, 4) = 4`. -/
theorem heavyBaseB2_364 : heavyBaseB2 3 6 4 = 4 := by
  rw [heavyBaseB2_eq (by omega) (by omega) (by omega), wPeriod_eq_lcm_div]
  decide

/-- For `(L, V, W) = (3, 6, 4)`, `B(3, 6, 4) = 14` (Definition 1). -/
theorem heavyBaseThreshold_364 : heavyBaseThreshold 3 6 4 = 14 := by
  rw [heavyBaseThreshold_eq (by omega) (by omega) (by omega), wPeriod_eq_lcm_div]
  decide

/-- All six heavy-base threshold values reported in Table 1 (`tab:exp`). -/
theorem heavyBaseThreshold_table1 :
    heavyBaseThreshold 3 6 4 = 14 ∧
    heavyBaseThreshold 4 6 4 = 23 ∧
    heavyBaseThreshold 3 5 3 = 17 ∧
    heavyBaseThreshold 2 5 3 = 10 ∧
    heavyBaseThreshold 4 9 6 = 36 ∧
    heavyBaseThreshold 5 4 3 = 21 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [heavyBaseThreshold_eq (by omega) (by omega) (by omega), wPeriod_eq_lcm_div]; decide)

/-! ### Proposition 2 (`prop:cx`, Sharpness at `(3, 6, 4)`) -/

/-- The bottleneck profile `a = (17, 16, 13, 16, 17)` for `(L, V, W) = (3, 6, 4)`
(Proposition 2, `prop:cx`). -/
def sharpnessProfile : Fin 5 → ℕ :=
  ![17, 16, 13, 16, 17]

attribute [nolint defsWithUnderscore] sharpnessProfile

/-- Every entry of `sharpnessProfile` is at least `13 = B(3, 6, 4) - 1`, attained at column `2`. -/
theorem sharpnessProfile_min_eq :
    (∀ c : Fin 5, 13 ≤ sharpnessProfile c) ∧
    sharpnessProfile 2 = 13 ∧
    13 = heavyBaseThreshold 3 6 4 - 1 := by
  refine ⟨fun c ↦ ?_, rfl, ?_⟩
  · fin_cases c <;> decide
  · rw [heavyBaseThreshold_364]

private theorem sharpnessProfile_classSums :
    classSum 3 sharpnessProfile 0 = 33 ∧
    classSum 3 sharpnessProfile 1 = 33 ∧
    classSum 3 sharpnessProfile 2 = 13 := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [classSum_eq_sum]; decide)

/-- Algorithm 1 returns `K̂ = 1` on `sharpnessProfile` for `(3, 6, 4)` (Proposition 2). -/
theorem sharpnessProfile_residueBound :
    residueBound 3 6 4 (by omega) sharpnessProfile = 1 := by
  rw [residueBound_eq_classResidueBound (by omega) (by omega) (by omega)]
  obtain ⟨hS0, hS1, hS2⟩ := sharpnessProfile_classSums
  apply le_antisymm
  · refine le_trans (classResidueBound_le_sum _ (3 : ZMod 6)) ?_
    rw [Fin.sum_univ_three]
    have h0 : minClassWCost 3 6 4 sharpnessProfile 0 3 ≤ 0 := by
      refine minClassWCost_le_of_eq ?_; rw [hS0]; decide
    have h1 : minClassWCost 3 6 4 sharpnessProfile 1 3 ≤ 0 := by
      refine minClassWCost_le_of_eq ?_; rw [hS1]; decide
    have h2 : minClassWCost 3 6 4 sharpnessProfile 2 3 ≤ 1 := by
      refine minClassWCost_le_of_eq ?_; rw [hS2]; decide
    calc minClassWCost 3 6 4 sharpnessProfile 0 3 +
          minClassWCost 3 6 4 sharpnessProfile 1 3 +
          minClassWCost 3 6 4 sharpnessProfile 2 3
        ≤ (0 : ENat) + 0 + 1 := add_le_add (add_le_add h0 h1) h2
      _ = 1 := by decide
  · rw [le_classResidueBound_iff]
    intro τ
    rw [Fin.sum_univ_three]
    have lb_pos : ∀ (r : Fin 3),
        (classSum 3 sharpnessProfile r : ZMod 6) - τ ≠ 0 →
        (1 : ENat) ≤ minClassWCost 3 6 4 sharpnessProfile r τ := by
      intro r hne
      rw [le_minClassWCost_iff]
      intro f hf
      rcases Nat.eq_zero_or_pos f with rfl | hpos
      · simp only [Nat.cast_zero, mul_zero] at hf
        exact absurd hf hne
      · exact Nat.cast_le.2 hpos
    fin_cases τ
    · have h0 : (1 : ENat) ≤ minClassWCost 3 6 4 sharpnessProfile 0 0 :=
        lb_pos 0 (by rw [hS0]; decide)
      exact le_trans h0 (le_trans le_self_add le_self_add)
    · have h0 : (1 : ENat) ≤ minClassWCost 3 6 4 sharpnessProfile 0 1 :=
        lb_pos 0 (by rw [hS0]; decide)
      exact le_trans h0 (le_trans le_self_add le_self_add)
    · have h0 : (1 : ENat) ≤ minClassWCost 3 6 4 sharpnessProfile 0 2 :=
        lb_pos 0 (by rw [hS0]; decide)
      exact le_trans h0 (le_trans le_self_add le_self_add)
    · have h2 : (1 : ENat) ≤ minClassWCost 3 6 4 sharpnessProfile 2 3 :=
        lb_pos 2 (by rw [hS2]; decide)
      exact le_trans h2 le_add_self
    · have h0 : (1 : ENat) ≤ minClassWCost 3 6 4 sharpnessProfile 0 4 :=
        lb_pos 0 (by rw [hS0]; decide)
      exact le_trans h0 (le_trans le_self_add le_self_add)
    · have h0 : (1 : ENat) ≤ minClassWCost 3 6 4 sharpnessProfile 0 5 :=
        lb_pos 0 (by rw [hS0]; decide)
      exact le_trans h0 (le_trans le_self_add le_self_add)

private theorem horizCover_len5_3 (t : Fin 5 → ℕ) :
    horizCover 3 t 0 = t 0 ∧
    horizCover 3 t 1 = t 0 + t 1 ∧
    horizCover 3 t 2 = t 0 + t 1 + t 2 ∧
    horizCover 3 t 3 = t 1 + t 2 ∧
    horizCover 3 t 4 = t 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [horizCover_eq_sum]
    have hf : Finset.univ.filter
        (fun j : Fin 5 ↦
          j.1 + 3 ≤ 5 ∧ j.1 ≤ (0 : Fin 5).1 ∧ (0 : Fin 5).1 < j.1 + 3) = {0} := by
      decide
    rw [hf, Finset.sum_singleton]
  · rw [horizCover_eq_sum]
    have hf : Finset.univ.filter
        (fun j : Fin 5 ↦
          j.1 + 3 ≤ 5 ∧ j.1 ≤ (1 : Fin 5).1 ∧ (1 : Fin 5).1 < j.1 + 3) = {0, 1} := by
      decide
    rw [hf, Finset.sum_pair (by decide)]
  · rw [horizCover_eq_sum]
    have hf : Finset.univ.filter
        (fun j : Fin 5 ↦
          j.1 + 3 ≤ 5 ∧ j.1 ≤ (2 : Fin 5).1 ∧ (2 : Fin 5).1 < j.1 + 3) = {0, 1, 2} := by
      decide
    rw [hf, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
    ring
  · rw [horizCover_eq_sum]
    have hf : Finset.univ.filter
        (fun j : Fin 5 ↦
          j.1 + 3 ≤ 5 ∧ j.1 ≤ (3 : Fin 5).1 ∧ (3 : Fin 5).1 < j.1 + 3) = {1, 2} := by
      decide
    rw [hf, Finset.sum_pair (by decide)]
  · rw [horizCover_eq_sum]
    have hf : Finset.univ.filter
        (fun j : Fin 5 ↦
          j.1 + 3 ≤ 5 ∧ j.1 ≤ (4 : Fin 5).1 ∧ (4 : Fin 5).1 < j.1 + 3) = {2} := by
      decide
    rw [hf, Finset.sum_singleton]

private theorem sharpness_ge_two_arith {t0 t1 t2 s0 s1 s2 s3 s4 f0 f1 f2 f3 f4 : ℕ}
    (h0 : 17 = t0 + 6 * s0 + 4 * f0)
    (h1 : 16 = t0 + t1 + 6 * s1 + 4 * f1)
    (h2 : 13 = t0 + t1 + t2 + 6 * s2 + 4 * f2)
    (h3 : 16 = t1 + t2 + 6 * s3 + 4 * f3)
    (h4 : 17 = t2 + 6 * s4 + 4 * f4) :
    2 ≤ f0 + f1 + f2 + f3 + f4 := by
  by_contra hlt
  have h03 : 33 = (t0 + t1 + t2) + 6 * (s0 + s3) + 4 * (f0 + f3) := by omega
  have h14 : 33 = (t0 + t1 + t2) + 6 * (s1 + s4) + 4 * (f1 + f4) := by omega
  have hf2 : f2 = 1 := by omega
  have hf0 : f0 = 0 := by omega
  have hf4 : f4 = 0 := by omega
  have ht0 : 5 ≤ t0 := by omega
  have ht2 : 5 ≤ t2 := by omega
  omega

/-- Direct bottleneck proof (Proposition 2): no `(3, 6, 4)` block cover of `sharpnessProfile`
uses at most `1` `W`-block, so `K⋆ ≥ 2`. -/
theorem sharpnessProfile_optCost_ge_two :
    (2 : ENat) ≤ optCost 3 6 4 sharpnessProfile := by
  rw [le_optCost_iff]
  intro cov
  change ((2 : ℕ) : ENat) ≤ (cov.wCost : ENat)
  refine Nat.cast_le.2 ?_
  have hcov_sum : cov.wCost = cov.f 0 + cov.f 1 + cov.f 2 + cov.f 3 + cov.f 4 := by
    rw [BlockCover.wCost_eq_sum, Fin.sum_univ_five]
  rw [hcov_sum]
  obtain ⟨hH0, hH1, hH2, hH3, hH4⟩ := horizCover_len5_3 cov.t
  have hc0 := cov.cover 0
  have hc1 := cov.cover 1
  have hc2 := cov.cover 2
  have hc3 := cov.cover 3
  have hc4 := cov.cover 4
  rw [hH0] at hc0; rw [hH1] at hc1; rw [hH2] at hc2; rw [hH3] at hc3; rw [hH4] at hc4
  have ha0 : sharpnessProfile 0 = 17 := rfl
  have ha1 : sharpnessProfile 1 = 16 := rfl
  have ha2 : sharpnessProfile 2 = 13 := rfl
  have ha3 : sharpnessProfile 3 = 16 := rfl
  have ha4 : sharpnessProfile 4 = 17 := rfl
  rw [ha0] at hc0; rw [ha1] at hc1; rw [ha2] at hc2; rw [ha3] at hc3; rw [ha4] at hc4
  exact sharpness_ge_two_arith hc0 hc1 hc2 hc3 hc4

private theorem sharpness_ge_four_arith {x0 x1 x2 s0 s1 s2 s3 s4 f0 f1 f2 f3 f4 : ℕ}
    (hx0 : x0 < 6) (hx1 : x1 < 6) (hx2 : x2 < 6)
    (h0 : 17 = x0 + 6 * s0 + 4 * f0)
    (h1 : 16 = x0 + x1 + 6 * s1 + 4 * f1)
    (h2 : 13 = x0 + x1 + x2 + 6 * s2 + 4 * f2)
    (h3 : 16 = x1 + x2 + 6 * s3 + 4 * f3)
    (h4 : 17 = x2 + 6 * s4 + 4 * f4) :
    4 ≤ f0 + f1 + f2 + f3 + f4 := by
  have hx0_odd : x0 = 1 ∨ x0 = 3 ∨ x0 = 5 := by omega
  have hx1_odd : x1 = 1 ∨ x1 = 3 ∨ x1 = 5 := by omega
  have hx2_odd : x2 = 1 ∨ x2 = 3 ∨ x2 = 5 := by omega
  have hf0_1 : x0 = 1 → 1 ≤ f0 := by omega
  have hf0_3 : x0 = 3 → 2 ≤ f0 := by omega
  have hf4_1 : x2 = 1 → 1 ≤ f4 := by omega
  have hf4_3 : x2 = 3 → 2 ≤ f4 := by omega
  have hf1_6 : x0 + x1 = 6 → 1 ≤ f1 := by omega
  have hf1_2 : x0 + x1 = 2 → 2 ≤ f1 := by omega
  have hf1_8 : x0 + x1 = 8 → 2 ≤ f1 := by omega
  have hf3_6 : x1 + x2 = 6 → 1 ≤ f3 := by omega
  have hf3_2 : x1 + x2 = 2 → 2 ≤ f3 := by omega
  have hf3_8 : x1 + x2 = 8 → 2 ≤ f3 := by omega
  have hsum_le : x0 + x1 + x2 ≤ 13 := by omega
  have hsum_ne11 : x0 + x1 + x2 ≠ 11 := by omega
  have hf2_3 : x0 + x1 + x2 = 3 → 1 ≤ f2 := by omega
  have hf2_5 : x0 + x1 + x2 = 5 → 2 ≤ f2 := by omega
  have hf2_9 : x0 + x1 + x2 = 9 → 1 ≤ f2 := by omega
  clear h0 h1 h2 h3 h4 s0 s1 s2 s3 s4 hx0 hx1 hx2
  rcases hx0_odd with rfl | rfl | rfl <;>
    rcases hx1_odd with rfl | rfl | rfl <;>
    rcases hx2_odd with rfl | rfl | rfl <;>
    omega

/-- Exact optimum for Proposition 2 (line 405): `K⋆ = 4` on `(17, 16, 13, 16, 17)` for
`(3, 6, 4)`. -/
theorem sharpnessProfile_optCost_eq_four :
    optCost 3 6 4 sharpnessProfile = 4 := by
  apply le_antisymm
  · let cov : BlockCover 3 6 4 sharpnessProfile :=
      { t := ![5, 1, 1, 0, 0]
        s := ![2, 1, 1, 1, 2]
        f := ![0, 1, 0, 2, 1]
        t_support := fun c hc ↦ by
          fin_cases c <;> simp_all
        cover := fun c ↦ by
          fin_cases c <;> (rw [horizCover_eq_sum]; decide) }
    have hcost : cov.wCost = 4 := by
      rw [BlockCover.wCost_eq_sum]
      decide
    exact (optCost_le_wCost cov).trans (by rw [hcost]; simp)
  · rw [le_optCost_iff]
    intro cov
    change ((4 : ℕ) : ENat) ≤ (cov.wCost : ENat)
    refine Nat.cast_le.2 ?_
    obtain ⟨cov', ht', hw'⟩ := exists_reduced_blockCover (by omega : 1 ≤ 6) cov
    rw [← hw']
    have hcov_sum : cov'.wCost = cov'.f 0 + cov'.f 1 + cov'.f 2 + cov'.f 3 + cov'.f 4 := by
      rw [BlockCover.wCost_eq_sum, Fin.sum_univ_five]
    rw [hcov_sum]
    obtain ⟨hH0, hH1, hH2, hH3, hH4⟩ := horizCover_len5_3 cov'.t
    have hc0 := cov'.cover 0
    have hc1 := cov'.cover 1
    have hc2 := cov'.cover 2
    have hc3 := cov'.cover 3
    have hc4 := cov'.cover 4
    rw [hH0] at hc0; rw [hH1] at hc1; rw [hH2] at hc2; rw [hH3] at hc3; rw [hH4] at hc4
    have ha0 : sharpnessProfile 0 = 17 := rfl
    have ha1 : sharpnessProfile 1 = 16 := rfl
    have ha2 : sharpnessProfile 2 = 13 := rfl
    have ha3 : sharpnessProfile 3 = 16 := rfl
    have ha4 : sharpnessProfile 4 = 17 := rfl
    rw [ha0] at hc0; rw [ha1] at hc1; rw [ha2] at hc2; rw [ha3] at hc3; rw [ha4] at hc4
    exact sharpness_ge_four_arith (ht' 0) (ht' 1) (ht' 2) hc0 hc1 hc2 hc3 hc4

/-- **Proposition 2 (`prop:cx`, sharp lower value at `(3, 6, 4)`)**:
at `min_c a_c = 13 = B(3, 6, 4) - 1`, Algorithm 1 strictly undercounts: `K̂ < K⋆`. -/
theorem prop_sharpness_364 :
    residueBound 3 6 4 (by omega) sharpnessProfile < optCost 3 6 4 sharpnessProfile := by
  rw [sharpnessProfile_residueBound, sharpnessProfile_optCost_eq_four]
  decide

/-! ### Remark 2 (Adding a Constant Multiple of `V` Preserves `K̂` and Restores Exactness) -/

/-- Adding `k * V` to every entry of a profile leaves `classResidueBound` unchanged
(Remark 2). -/
theorem classResidueBound_add_const_mul_V {L V W n : ℕ} (k : ℕ) (a : Fin n → ℕ) :
    classResidueBound L V W (fun c ↦ a c + k * V) = classResidueBound L V W a := by
  refine classResidueBound_congr fun r τ ↦ minClassWCost_congr_classSum ?_
  rw [classSum_eq_sum, classSum_eq_sum, Finset.sum_add_distrib, Nat.cast_add, Finset.sum_const,
    smul_eq_mul]
  simp

/-- Adding `k * V` to every entry leaves Algorithm 1's output `K̂` unchanged (Remark 2). -/
theorem residueBound_add_const_mul_V {L V W n : ℕ} (hL : 1 ≤ L) (hV : 1 ≤ V) (hn : L ≤ n)
    (k : ℕ) (a : Fin n → ℕ) :
    residueBound L V W hn (fun c ↦ a c + k * V) = residueBound L V W hn a := by
  rw [residueBound_eq_classResidueBound hL hV hn,
    residueBound_eq_classResidueBound hL hV hn]
  exact classResidueBound_add_const_mul_V k a

/-- Remark 2 concrete witness: shifting `sharpnessProfile` upward by `+V = +6` gives
`(23, 22, 19, 22, 23)`, which satisfies `HasHeavyBase 14` and restores exactness
`K̂ = K⋆ = 1`. -/
theorem sharpnessProfile_shift_exact :
    let a' : Fin 5 → ℕ := fun c ↦ sharpnessProfile c + 6
    HasHeavyBase (heavyBaseThreshold 3 6 4) a' ∧
    residueBound 3 6 4 (by omega) a' = optCost 3 6 4 a' ∧
    optCost 3 6 4 a' = 1 := by
  dsimp only
  have hbase : HasHeavyBase (heavyBaseThreshold 3 6 4) (fun c ↦ sharpnessProfile c + 6) := by
    rw [heavyBaseThreshold_364]
    refine hasHeavyBase_of_forall fun c ↦ ?_
    fin_cases c <;> decide
  have hexact :
      residueBound 3 6 4 (by omega) (fun c ↦ sharpnessProfile c + 6) =
        optCost 3 6 4 (fun c ↦ sharpnessProfile c + 6) :=
    exactness_of_W_le_V (by omega) (by omega) (by omega) (by omega) (by omega) hbase
  have hval : residueBound 3 6 4 (by omega) (fun c ↦ sharpnessProfile c + 6) = 1 := by
    have hshift := residueBound_add_const_mul_V (L := 3) (V := 6) (W := 4)
      (by omega) (by omega) (by omega) 1 sharpnessProfile
    simpa [one_mul, sharpnessProfile_residueBound] using hshift
  exact ⟨hbase, hexact, hexact.symm.trans hval⟩

/-! ### Non-Degenerate Joint-Hypothesis Non-Vacuity Witnesses -/

/-- Non-degenerate joint-hypothesis witness for `exactness_of_W_le_V` (length 5, `(3, 6, 4)`,
nontrivial nonzero optimum `K̂ = K⋆ = 1`). -/
theorem exactness_W_le_V_nonvacuous :
    ∃ (L V W n : ℕ) (hn : L ≤ n) (a : Fin n → ℕ),
      2 ≤ L ∧ 1 ≤ V ∧ 1 ≤ W ∧ W ≤ V ∧
      HasHeavyBase (heavyBaseThreshold L V W) a ∧
      residueBound L V W hn a = optCost L V W a ∧
      optCost L V W a = 1 := by
  obtain ⟨hbase, hexact, hval⟩ := sharpnessProfile_shift_exact
  exact ⟨3, 6, 4, 5, by omega, fun c ↦ sharpnessProfile c + 6,
    by omega, by omega, by omega, by omega, hbase, hexact, hval⟩

/-- Non-degenerate joint-hypothesis witness for `exactness_of_not_dvd` with `W > V`
(`(L, V, W) = (3, 5, 7)`, `wPeriod 5 7 = 5`, `¬ 3 ∣ 5`, `B = 29`, `a = ![29, 31, 29]`,
`K̂ = K⋆ = 1`). -/
theorem exactness_not_dvd_nonvacuous :
    ∃ (L V W n : ℕ) (hn : L ≤ n) (a : Fin n → ℕ),
      2 ≤ L ∧ 1 ≤ V ∧ 1 ≤ W ∧ ¬ L ∣ wPeriod V W ∧ V < W ∧
      HasHeavyBase (heavyBaseThreshold L V W) a ∧
      residueBound L V W hn a = optCost L V W a ∧
      optCost L V W a = 1 := by
  have hB : heavyBaseThreshold 3 5 7 = 29 := by
    rw [heavyBaseThreshold_eq (by omega) (by omega) (by omega), wPeriod_eq_lcm_div]
    decide
  have hnd : ¬ 3 ∣ wPeriod 5 7 := by rw [wPeriod_eq_lcm_div]; decide
  have hbase : HasHeavyBase (heavyBaseThreshold 3 5 7) (![29, 31, 29] : Fin 3 → ℕ) := by
    rw [hB]
    refine hasHeavyBase_of_forall fun c ↦ ?_
    fin_cases c <;> decide
  have hexact :
      residueBound 3 5 7 (le_refl 3) (![29, 31, 29] : Fin 3 → ℕ) =
        optCost 3 5 7 (![29, 31, 29] : Fin 3 → ℕ) :=
    exactness_of_not_dvd (by omega) (by omega) (by omega) hnd (le_refl 3) hbase
  have hKhat : residueBound 3 5 7 (le_refl 3) (![29, 31, 29] : Fin 3 → ℕ) = 1 := by
    rw [residueBound_eq_classResidueBound (by omega) (by omega) (le_refl 3)]
    have hS0 : classSum 3 (![29, 31, 29] : Fin 3 → ℕ) 0 = 29 := by rw [classSum_eq_sum]; decide
    have hS1 : classSum 3 (![29, 31, 29] : Fin 3 → ℕ) 1 = 31 := by rw [classSum_eq_sum]; decide
    have hS2 : classSum 3 (![29, 31, 29] : Fin 3 → ℕ) 2 = 29 := by rw [classSum_eq_sum]; decide
    apply le_antisymm
    · refine le_trans (classResidueBound_le_sum _ (4 : ZMod 5)) ?_
      rw [Fin.sum_univ_three]
      have h0 : minClassWCost 3 5 7 (![29, 31, 29] : Fin 3 → ℕ) 0 4 ≤ 0 := by
        refine minClassWCost_le_of_eq ?_; rw [hS0]; decide
      have h1 : minClassWCost 3 5 7 (![29, 31, 29] : Fin 3 → ℕ) 1 4 ≤ 1 := by
        refine minClassWCost_le_of_eq ?_; rw [hS1]; decide
      have h2 : minClassWCost 3 5 7 (![29, 31, 29] : Fin 3 → ℕ) 2 4 ≤ 0 := by
        refine minClassWCost_le_of_eq ?_; rw [hS2]; decide
      calc minClassWCost 3 5 7 ![29, 31, 29] 0 4 +
            minClassWCost 3 5 7 ![29, 31, 29] 1 4 +
            minClassWCost 3 5 7 ![29, 31, 29] 2 4
          ≤ (0 : ENat) + 1 + 0 := add_le_add (add_le_add h0 h1) h2
        _ = 1 := by decide
    · rw [le_classResidueBound_iff]
      intro τ
      rw [Fin.sum_univ_three]
      have lb_pos : ∀ (r : Fin 3),
          (classSum 3 (![29, 31, 29] : Fin 3 → ℕ) r : ZMod 5) - τ ≠ 0 →
          (1 : ENat) ≤ minClassWCost 3 5 7 (![29, 31, 29] : Fin 3 → ℕ) r τ := by
        intro r hne
        rw [le_minClassWCost_iff]
        intro f hf
        rcases Nat.eq_zero_or_pos f with rfl | hpos
        · simp only [Nat.cast_zero, mul_zero] at hf
          exact absurd hf hne
        · exact Nat.cast_le.2 hpos
      fin_cases τ
      · exact le_trans (lb_pos 0 (by rw [hS0]; decide)) (le_trans le_self_add le_self_add)
      · exact le_trans (lb_pos 0 (by rw [hS0]; decide)) (le_trans le_self_add le_self_add)
      · exact le_trans (lb_pos 0 (by rw [hS0]; decide)) (le_trans le_self_add le_self_add)
      · exact le_trans (lb_pos 0 (by rw [hS0]; decide)) (le_trans le_self_add le_self_add)
      · exact le_trans (lb_pos 1 (by rw [hS1]; decide)) (le_trans le_add_self le_self_add)
  exact ⟨3, 5, 7, 3, le_refl 3, ![29, 31, 29],
    by omega, by omega, by omega, hnd, by omega, hbase, hexact, hexact.symm.trans hKhat⟩

/-- Non-degenerate joint-hypothesis witness for `exactness_of_generalHeavyBase` with `W > V`
and `L ∣ wPeriod V W` (`(L, V, W) = (2, 2, 3)`, `B'(2, 2, 3) = 4`, `a = ![5, 4]`,
`K̂ = K⋆ = 1`). -/
theorem exactness_generalHeavyBase_nonvacuous :
    ∃ (L V W n : ℕ) (hn : L ≤ n) (a : Fin n → ℕ),
      2 ≤ L ∧ 1 ≤ V ∧ 1 ≤ W ∧ V < W ∧
      L ∣ wPeriod V W ∧
      HasHeavyBase (generalHeavyBaseThreshold L V W) a ∧
      residueBound L V W hn a = optCost L V W a ∧
      optCost L V W a = 1 := by
  have hB' : generalHeavyBaseThreshold 2 2 3 = 4 := by
    rw [generalHeavyBaseThreshold_eq, wPeriod_eq_lcm_div]
    decide
  have hbase : HasHeavyBase (generalHeavyBaseThreshold 2 2 3) (![5, 4] : Fin 2 → ℕ) := by
    rw [hB']
    refine hasHeavyBase_of_forall fun c ↦ ?_
    fin_cases c <;> decide
  have hexact :
      residueBound 2 2 3 (le_refl 2) (![5, 4] : Fin 2 → ℕ) =
        optCost 2 2 3 (![5, 4] : Fin 2 → ℕ) :=
    exactness_of_generalHeavyBase (by omega) (by omega) (by omega) (le_refl 2) hbase
  have hKhat : residueBound 2 2 3 (le_refl 2) (![5, 4] : Fin 2 → ℕ) = 1 := by
    rw [residueBound_eq_classResidueBound (by omega) (by omega) (le_refl 2)]
    have hS0 : classSum 2 (![5, 4] : Fin 2 → ℕ) 0 = 5 := by rw [classSum_eq_sum]; decide
    have hS1 : classSum 2 (![5, 4] : Fin 2 → ℕ) 1 = 4 := by rw [classSum_eq_sum]; decide
    apply le_antisymm
    · refine le_trans (classResidueBound_le_sum _ (0 : ZMod 2)) ?_
      rw [Fin.sum_univ_two]
      have h0 : minClassWCost 2 2 3 (![5, 4] : Fin 2 → ℕ) 0 0 ≤ 1 := by
        refine minClassWCost_le_of_eq ?_; rw [hS0]; decide
      have h1 : minClassWCost 2 2 3 (![5, 4] : Fin 2 → ℕ) 1 0 ≤ 0 := by
        refine minClassWCost_le_of_eq ?_; rw [hS1]; decide
      exact le_trans (add_le_add h0 h1) (by decide)
    · rw [le_classResidueBound_iff]
      intro τ
      rw [Fin.sum_univ_two]
      fin_cases τ
      · have h0 : (1 : ENat) ≤ minClassWCost 2 2 3 (![5, 4] : Fin 2 → ℕ) 0 0 := by
          rw [le_minClassWCost_iff]
          intro f hf
          rw [hS0] at hf
          rcases Nat.eq_zero_or_pos f with rfl | hpos
          · exfalso; revert hf; decide
          · exact Nat.cast_le.2 hpos
        exact le_trans h0 le_self_add
      · have h1 : (1 : ENat) ≤ minClassWCost 2 2 3 (![5, 4] : Fin 2 → ℕ) 1 1 := by
          rw [le_minClassWCost_iff]
          intro f hf
          rw [hS1] at hf
          rcases Nat.eq_zero_or_pos f with rfl | hpos
          · exfalso; revert hf; decide
          · exact Nat.cast_le.2 hpos
        exact le_trans h1 le_add_self
  exact ⟨2, 2, 3, 2, le_refl 2, ![5, 4],
    by omega, by omega, by omega, by omega, by rw [wPeriod_eq_lcm_div]; decide,
    hbase, hexact, hexact.symm.trans hKhat⟩

end Papers.arxiv_2607_23460
