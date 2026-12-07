module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alicia Cordero, Juan R. Torregrosa,
   "Improving the efficiency of a Hyperpower method for approximating inverse matrices",
   arXiv:2609.04433 (v1), https://arxiv.org/abs/2609.04433v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04433.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Residual Recurrences and Convergence of the CTM Matrix Inversion Scheme

This module proves the residual identities, norm-type accelerator bounds, geometric residual
contraction, and convergence of the CTM matrix inversion iteration to `A⁻¹` for nonsingular
`A ∈ ℂ^{n × n}` from Section 2 of Cordero and Torregrosa,
*Improving the efficiency of a Hyperpower method for approximating inverse matrices*
(`arXiv:2609.04433v1`).

## Main declarations

- `Papers.arxiv_2609_04433.ctmResidual_newtonSchulzStep` and
  `Papers.arxiv_2609_04433.ctmResidual_hyperpowerStep`: residual power laws `R_{k+1} = R_k^2`
  and `R_{k+1} = R_k^p` for Newton–Schulz and `p`-th order Hyperpower methods.
- `Papers.arxiv_2609_04433.ctmPredictorResidual_eq_sq`: predictor residual identity
  `R_k^Y = R_k^2`.
- `Papers.arxiv_2609_04433.ctmAccel_le_norm_sq`: bound `0 ≤ ν_k ≤ N(R_k)²` on the scalar
  norm-type accelerator for any submultiplicative matrix algebra norm `N`.
- `Papers.arxiv_2609_04433.ctmResidual_ctmStep_eq`: exact residual polynomial
  `R_{k+1} = -ν_k R_k^2 + (1 + ν_k) R_k^4`.
- `Papers.arxiv_2609_04433.norm_ctmResidual_ctmStep_le_three`: quartic residual norm bound
  `N(R_{k+1}) ≤ 3 N(R_k)⁴` when `N(R_k) ≤ 1`.
- `Papers.arxiv_2609_04433.norm_ctmResidual_ctmSeq_le` and
  `Papers.arxiv_2609_04433.tendsto_ctmSeq_inv`: geometric contraction
  `N(R_k) ≤ (3 σ³)^k N(R₀)` and convergence `lim_{k → ∞} X_k = A⁻¹` under
  `N(I - A X₀) ≤ σ` with `3 σ³ < 1` (`σ < (1 / 3)^(1 / 3)`).

## Source correspondence

- Section 1 (`ex_article.tex:61-74`): `ctmResidual_newtonSchulzStep`,
  `ctmResidual_hyperpowerStep`, `ctmResidual_hyperpowerSeq`.
- Eq. `(2.1)` (`ex_article.tex:114-116`): `ctmPredictorResidual_eq_sq`.
- Eq. `(2.3)`–`(2.4)` (`ex_article.tex:130-136`): `ctmResidual_ctmStep_factor`,
  `ctmResidual_ctmStep_eq`.
- Eq. `(2.5)` (`ex_article.tex:138-142`): `norm_ctmResidual_ctmStep_le`,
  `norm_ctmResidual_ctmStep_le_three`.
- Theorem 2.1 (`ex_article.tex:108-175`, convergence part): `norm_ctmResidual_ctmSeq_le`,
  `tendsto_algebraNorm_ctmResidual_zero`, `tendsto_ctmResidual_zero`,
  `tendsto_mul_ctmSeq_one`, `tendsto_ctmSeq_inv`.

## Formalization Notes

Theorem 2.1 (`ex_article.tex:108-110`) states `‖I - A X₀‖ ≤ σ < 1` in its statement, while its
proof (`ex_article.tex:144-152`) requires the sharper threshold `3 σ³ < 1` (`σ < (1 / 3)^(1 / 3)`)
so that `M = 3 σ³ < 1` gives geometric contraction; `tendsto_ctmSeq_inv` records this exact
threshold `3 * σ ^ 3 < 1` (see `OrderAndErrata.lean` for a counterexample showing convergence
can fail when `σ < 1` without `3 σ³ < 1`).
-/

public section

namespace Papers.arxiv_2609_04433

section AlgebraicIdentities

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- One step of the Newton–Schulz iteration squares the residual matrix:
`I - A (X (2I - A X)) = (I - A X)²`. -/
theorem ctmResidual_newtonSchulzStep (A X : Matrix n n ℂ) :
    ctmResidual A (newtonSchulzStep A X) = (ctmResidual A X) ^ 2 := by
  rw [ctmResidual_def, newtonSchulzStep_def, ctmResidual_def, sq]
  have h1 : (2 : ℂ) • (1 : Matrix n n ℂ) = 1 + 1 := two_smul ℂ (1 : Matrix n n ℂ)
  rw [h1]
  noncomm_ring

private lemma one_sub_mul_geom_sum {R : Type*} [Ring R] (x : R) (p : ℕ) :
    (1 - x) * ∑ j ∈ Finset.range p, x ^ j = 1 - x ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
    noncomm_ring

/-- One step of the `p`-th order Hyperpower method raises the residual matrix to the `p`-th power:
`I - A X_{k+1} = (I - A X_k)^p`. -/
theorem ctmResidual_hyperpowerStep (A : Matrix n n ℂ) (p : ℕ) (X : Matrix n n ℂ) :
    ctmResidual A (hyperpowerStep A p X) = (ctmResidual A X) ^ p := by
  rw [ctmResidual_def, hyperpowerStep_def, ctmResidual_def]
  have hmul : A * (X * ∑ j ∈ Finset.range p, (1 - A * X) ^ j) =
      (1 - (1 - A * X)) * ∑ j ∈ Finset.range p, (1 - A * X) ^ j := by
    rw [sub_sub_cancel, mul_assoc]
  rw [hmul, one_sub_mul_geom_sum, sub_sub_cancel]

/-- After `k` steps of the `p`-th order Hyperpower method, the residual satisfies
`I - A X_k = (I - A X₀)^(p^k)`. -/
theorem ctmResidual_hyperpowerSeq (A : Matrix n n ℂ) (p : ℕ) (X₀ : Matrix n n ℂ) (k : ℕ) :
    ctmResidual A (hyperpowerSeq A p X₀ k) = (ctmResidual A X₀) ^ (p ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hyperpowerSeq_succ, ctmResidual_hyperpowerStep, ih, ← pow_mul, pow_succ]

/-- Predictor residual identity: `R^Y = I - A Y = (I - A X)² = R²`. -/
theorem ctmPredictorResidual_eq_sq (A X : Matrix n n ℂ) :
    ctmPredictorResidual A X = (ctmResidual A X) ^ 2 := by
  rw [ctmPredictorResidual_def, ctmPredictor_def]
  exact ctmResidual_newtonSchulzStep A X

/-- Factored form of the CTM residual after one step:
`R_{k+1} = R_k^Y (-ν_k I + (1 + ν_k) R_k^Y)`. -/
theorem ctmResidual_ctmStep_factor (N : AlgebraNorm ℂ (Matrix n n ℂ)) (A X : Matrix n n ℂ) :
    ctmResidual A (ctmStep N A X) =
      ctmPredictorResidual A X *
        (-(ctmAccel N A X : ℂ) • (1 : Matrix n n ℂ) +
          (1 + (ctmAccel N A X : ℂ)) • ctmPredictorResidual A X) := by
  rw [ctmResidual_def, ctmStep_def]
  set Y := ctmPredictor A X
  set ν : ℂ := (ctmAccel N A X : ℂ)
  set RY := ctmPredictorResidual A X
  have hAY : A * Y = 1 - RY := by
    have hRY : RY = 1 - A * Y := by rw [← ctmResidual_def, ← ctmPredictorResidual_def]
    rw [hRY, sub_sub_cancel]
  have h1 : A * (Y * ((2 + ν) • (1 : Matrix n n ℂ) - (1 + ν) • (A * Y))) =
      (A * Y) * ((2 + ν) • (1 : Matrix n n ℂ) - (1 + ν) • (A * Y)) := by
    rw [mul_assoc]
  rw [h1, hAY]
  have hs1 : (2 + ν) • (1 : Matrix n n ℂ) = (2 : ℂ) • (1 : Matrix n n ℂ) + ν • 1 :=
    add_smul 2 ν 1
  have hs2 : (1 + ν) • (1 - RY) = (1 : ℂ) • (1 - RY) + ν • (1 - RY) :=
    add_smul 1 ν (1 - RY)
  have hs3 : (2 : ℂ) • (1 : Matrix n n ℂ) = 1 + 1 := two_smul ℂ 1
  have hs4 : (1 + ν) • RY = (1 : ℂ) • RY + ν • RY := add_smul 1 ν RY
  rw [hs1, hs2, hs3, hs4, one_smul, smul_sub]
  noncomm_ring
  module

/-- Exact polynomial expression for the CTM residual after one step:
`R_{k+1} = -ν_k R_k² + (1 + ν_k) R_k⁴`. -/
theorem ctmResidual_ctmStep_eq (N : AlgebraNorm ℂ (Matrix n n ℂ)) (A X : Matrix n n ℂ) :
    ctmResidual A (ctmStep N A X) =
      -(ctmAccel N A X : ℂ) • (ctmResidual A X) ^ 2 +
        (1 + (ctmAccel N A X : ℂ)) • (ctmResidual A X) ^ 4 := by
  rw [ctmResidual_ctmStep_factor, ctmPredictorResidual_eq_sq]
  set R := ctmResidual A X
  set ν : ℂ := (ctmAccel N A X : ℂ)
  have hp4 : R ^ 4 = R ^ 2 * R ^ 2 := by rw [← pow_add]
  have hneg : R ^ 2 * (-ν • (1 : Matrix n n ℂ)) = -(ν • R ^ 2) := by
    rw [neg_smul, mul_neg, mul_smul_comm, mul_one]
  rw [mul_add, hneg, mul_smul_comm, ← hp4, neg_smul]

end AlgebraicIdentities

section NormBoundsAndConvergence

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma algebraNorm_pow_le (N : AlgebraNorm ℂ (Matrix n n ℂ)) (X : Matrix n n ℂ) :
    ∀ {m : ℕ}, 1 ≤ m → N (X ^ m) ≤ N X ^ m
  | 0, hm => by omega
  | 1, _ => by simp
  | m + 2, _ => by
    have ih := algebraNorm_pow_le N X (m := m + 1) (by omega)
    rw [pow_succ, pow_succ]
    exact le_trans (map_mul_le_mul N (X ^ (m + 1)) X)
      (mul_le_mul_of_nonneg_right ih (apply_nonneg N X))

/-- The scalar norm-type accelerator `ν = N(I - A Y)² / N(I - A X)²` is non-negative. -/
theorem ctmAccel_nonneg (N : AlgebraNorm ℂ (Matrix n n ℂ)) (A X : Matrix n n ℂ) :
    0 ≤ ctmAccel N A X := by
  rw [ctmAccel_def]
  positivity

/-- For any submultiplicative matrix algebra norm `N`, `ν = N(R^Y)² / N(R)² ≤ N(R)²`
(including at `R = 0`). -/
theorem ctmAccel_le_norm_sq (N : AlgebraNorm ℂ (Matrix n n ℂ)) (A X : Matrix n n ℂ) :
    ctmAccel N A X ≤ N (ctmResidual A X) ^ 2 := by
  rw [ctmAccel_def]
  set R := ctmResidual A X
  have hRY_norm : N (ctmPredictorResidual A X) ≤ N R ^ 2 := by
    rw [ctmPredictorResidual_eq_sq]
    exact algebraNorm_pow_le N R (by omega)
  have hRY_sq : N (ctmPredictorResidual A X) ^ 2 ≤ (N R ^ 2) ^ 2 := by
    nlinarith [apply_nonneg N (ctmPredictorResidual A X), apply_nonneg N R]
  by_cases hR : N R = 0
  · simp [hR]
  · have hpos : 0 < N R ^ 2 := sq_pos_of_ne_zero hR
    rw [div_le_iff₀ hpos]
    nlinarith

/-- One-step residual norm bound:
`N(R_{k+1}) ≤ (2 + N(R_k)²) N(R_k)⁴`. -/
theorem norm_ctmResidual_ctmStep_le (N : AlgebraNorm ℂ (Matrix n n ℂ)) (A X : Matrix n n ℂ) :
    N (ctmResidual A (ctmStep N A X)) ≤
      (2 + N (ctmResidual A X) ^ 2) * N (ctmResidual A X) ^ 4 := by
  rw [ctmResidual_ctmStep_eq]
  set R := ctmResidual A X
  set ν := ctmAccel N A X
  have hν_nonneg : 0 ≤ ν := ctmAccel_nonneg N A X
  have hν_le : ν ≤ N R ^ 2 := ctmAccel_le_norm_sq N A X
  have hR2 : N (R ^ 2) ≤ N R ^ 2 := algebraNorm_pow_le N R (by omega)
  have hR4 : N (R ^ 4) ≤ N R ^ 4 := algebraNorm_pow_le N R (by omega)
  have hnorm_ν : ‖(ν : ℂ)‖ = ν := by
    rw [Complex.norm_real, Real.norm_of_nonneg hν_nonneg]
  have hnorm_1ν : ‖(1 + (ν : ℂ))‖ = 1 + ν := by
    have hcast : (1 + (ν : ℂ)) = ((1 + ν : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hneg_term : N (-(ν : ℂ) • R ^ 2) = ‖(ν : ℂ)‖ * N (R ^ 2) := by
    rw [neg_smul, map_neg_eq_map, map_smul_eq_mul]
  calc
    N (-(ν : ℂ) • R ^ 2 + (1 + (ν : ℂ)) • R ^ 4)
      ≤ N (-(ν : ℂ) • R ^ 2) + N ((1 + (ν : ℂ)) • R ^ 4) := map_add_le_add N _ _
    _ = ‖(ν : ℂ)‖ * N (R ^ 2) + ‖(1 + (ν : ℂ))‖ * N (R ^ 4) := by
      rw [hneg_term, map_smul_eq_mul]
    _ = ν * N (R ^ 2) + (1 + ν) * N (R ^ 4) := by rw [hnorm_ν, hnorm_1ν]
    _ ≤ N R ^ 2 * N R ^ 2 + (1 + N R ^ 2) * N R ^ 4 := by
      have h1 : ν * N (R ^ 2) ≤ N R ^ 2 * N R ^ 2 := by
        nlinarith [apply_nonneg N (R ^ 2), apply_nonneg N R]
      have h2 : (1 + ν) * N (R ^ 4) ≤ (1 + N R ^ 2) * N R ^ 4 := by
        nlinarith [apply_nonneg N (R ^ 4), apply_nonneg N R]
      linarith
    _ = (2 + N R ^ 2) * N R ^ 4 := by ring

/-- When `N(R_k) ≤ 1`, the residual norm satisfies `N(R_{k+1}) ≤ 3 N(R_k)⁴`. -/
theorem norm_ctmResidual_ctmStep_le_three (N : AlgebraNorm ℂ (Matrix n n ℂ)) (A X : Matrix n n ℂ)
    (hR : N (ctmResidual A X) ≤ 1) :
    N (ctmResidual A (ctmStep N A X)) ≤ 3 * N (ctmResidual A X) ^ 4 := by
  have h1 := norm_ctmResidual_ctmStep_le N A X
  have hsq : N (ctmResidual A X) ^ 2 ≤ 1 := by nlinarith [apply_nonneg N (ctmResidual A X)]
  have h4 : 0 ≤ N (ctmResidual A X) ^ 4 := by positivity
  nlinarith

/-- Equivalence between the contraction threshold `3 σ³ < 1` and `σ < (1 / 3)^(1 / 3)`
for `0 ≤ σ`. -/
theorem three_mul_cube_lt_one_iff {σ : ℝ} (hσ : 0 ≤ σ) :
    3 * σ ^ 3 < 1 ↔ σ < (1 / 3 : ℝ) ^ ((1 : ℝ) / 3) := by
  constructor
  · intro h
    have hcube : σ ^ 3 < 1 / 3 := by linarith
    have hrpow : (σ ^ 3) ^ ((1 : ℝ) / 3) < (1 / 3 : ℝ) ^ ((1 : ℝ) / 3) :=
      Real.rpow_lt_rpow (by positivity) hcube (by norm_num)
    have hleft : (σ ^ 3) ^ ((1 : ℝ) / 3) = σ := by
      rw [← Real.rpow_natCast σ 3, ← Real.rpow_mul hσ]
      norm_num
    rwa [hleft] at hrpow
  · intro h
    have hrpow : σ ^ (3 : ℝ) < ((1 / 3 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℝ) :=
      Real.rpow_lt_rpow hσ h (by norm_num)
    have hleft : σ ^ (3 : ℝ) = σ ^ 3 := Real.rpow_natCast σ 3
    rw [hleft, ← Real.rpow_mul (by norm_num)] at hrpow
    norm_num at hrpow
    linarith

/-- If `3 σ³ < 1`, then `σ < 1`. -/
theorem lt_one_of_three_mul_cube_lt_one {σ : ℝ} (h : 3 * σ ^ 3 < 1) :
    σ < 1 := by
  by_contra hge
  push Not at hge
  have : 1 ≤ σ ^ 3 := one_le_pow₀ hge
  linarith

/-- Every residual along the CTM sequence remains bounded by `σ` when `N(R₀) ≤ σ` and
`3 σ³ < 1`. -/
theorem norm_ctmResidual_ctmSeq_le_sigma (N : AlgebraNorm ℂ (Matrix n n ℂ))
    (A X₀ : Matrix n n ℂ) {σ : ℝ}
    (hR₀ : N (ctmResidual A X₀) ≤ σ) (hσ : 3 * σ ^ 3 < 1) (k : ℕ) :
    N (ctmResidual A (ctmSeq N A X₀ k)) ≤ σ := by
  have hσ_lt_one : σ < 1 := lt_one_of_three_mul_cube_lt_one hσ
  induction k with
  | zero => simpa using hR₀
  | succ k ih =>
    rw [ctmSeq_succ]
    have hle1 : N (ctmResidual A (ctmSeq N A X₀ k)) ≤ 1 := le_trans ih (le_of_lt hσ_lt_one)
    have hstep := norm_ctmResidual_ctmStep_le_three N A (ctmSeq N A X₀ k) hle1
    set r := N (ctmResidual A (ctmSeq N A X₀ k))
    have hr_nonneg : 0 ≤ r := apply_nonneg N _
    have hr4 : r ^ 4 ≤ σ ^ 4 := pow_le_pow_left₀ hr_nonneg ih 4
    have h3σ : 3 * σ ^ 4 ≤ σ := by
      have : 3 * σ ^ 4 = (3 * σ ^ 3) * σ := by ring
      rw [this]
      nlinarith [le_trans (apply_nonneg N _) hR₀]
    linarith

/-- Stepwise linear contraction `N(R_{k+1}) ≤ (3 σ³) N(R_k)` along the CTM sequence. -/
theorem norm_ctmResidual_ctmSeq_succ_le (N : AlgebraNorm ℂ (Matrix n n ℂ))
    (A X₀ : Matrix n n ℂ) {σ : ℝ}
    (hR₀ : N (ctmResidual A X₀) ≤ σ) (hσ : 3 * σ ^ 3 < 1) (k : ℕ) :
    N (ctmResidual A (ctmSeq N A X₀ (k + 1))) ≤
      (3 * σ ^ 3) * N (ctmResidual A (ctmSeq N A X₀ k)) := by
  rw [ctmSeq_succ]
  have hσ_lt_one : σ < 1 := lt_one_of_three_mul_cube_lt_one hσ
  have hk := norm_ctmResidual_ctmSeq_le_sigma N A X₀ hR₀ hσ k
  have hle1 : N (ctmResidual A (ctmSeq N A X₀ k)) ≤ 1 := le_trans hk (le_of_lt hσ_lt_one)
  have hstep := norm_ctmResidual_ctmStep_le_three N A (ctmSeq N A X₀ k) hle1
  set r := N (ctmResidual A (ctmSeq N A X₀ k))
  have hr_nonneg : 0 ≤ r := apply_nonneg N _
  have hr3 : r ^ 3 ≤ σ ^ 3 := pow_le_pow_left₀ hr_nonneg hk 3
  have hr4 : r ^ 4 = r ^ 3 * r := by ring
  rw [hr4] at hstep
  nlinarith

/-- Geometric residual decay `N(R_k) ≤ (3 σ³)^k N(R₀)` for all `k : ℕ`. -/
theorem norm_ctmResidual_ctmSeq_le (N : AlgebraNorm ℂ (Matrix n n ℂ))
    (A X₀ : Matrix n n ℂ) {σ : ℝ}
    (hR₀ : N (ctmResidual A X₀) ≤ σ) (hσ : 3 * σ ^ 3 < 1) (k : ℕ) :
    N (ctmResidual A (ctmSeq N A X₀ k)) ≤ (3 * σ ^ 3) ^ k * N (ctmResidual A X₀) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := norm_ctmResidual_ctmSeq_succ_le N A X₀ hR₀ hσ k
    have hσ_nonneg : 0 ≤ σ := le_trans (apply_nonneg N _) hR₀
    have hM_nonneg : 0 ≤ 3 * σ ^ 3 := by positivity
    calc
      N (ctmResidual A (ctmSeq N A X₀ (k + 1)))
        ≤ (3 * σ ^ 3) * N (ctmResidual A (ctmSeq N A X₀ k)) := hstep
      _ ≤ (3 * σ ^ 3) * ((3 * σ ^ 3) ^ k * N (ctmResidual A X₀)) :=
        mul_le_mul_of_nonneg_left ih hM_nonneg
      _ = (3 * σ ^ 3) ^ (k + 1) * N (ctmResidual A X₀) := by ring

/-- The residual norms `N(R_k)` converge to `0` as `k → ∞` whenever `N(I - A X₀) ≤ σ` and
`3 σ³ < 1`. -/
theorem tendsto_algebraNorm_ctmResidual_zero (N : AlgebraNorm ℂ (Matrix n n ℂ))
    (A X₀ : Matrix n n ℂ) {σ : ℝ}
    (hR₀ : N (ctmResidual A X₀) ≤ σ) (hσ : 3 * σ ^ 3 < 1) :
    Filter.Tendsto (fun k ↦ N (ctmResidual A (ctmSeq N A X₀ k))) Filter.atTop (nhds 0) := by
  have hσ_nonneg : 0 ≤ σ := le_trans (apply_nonneg N _) hR₀
  have hM_nonneg : 0 ≤ 3 * σ ^ 3 := by positivity
  have hgeom : Filter.Tendsto (fun k ↦ (3 * σ ^ 3) ^ k * N (ctmResidual A X₀))
      Filter.atTop (nhds (0 * N (ctmResidual A X₀))) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hM_nonneg hσ).mul_const _
  rw [zero_mul] at hgeom
  exact squeeze_zero (fun k ↦ apply_nonneg N _)
    (fun k ↦ norm_ctmResidual_ctmSeq_le N A X₀ hR₀ hσ k) hgeom

private def NormedMat (n : Type*) := Matrix n n ℂ

private instance {n : Type*} : AddCommGroup (NormedMat n) :=
  inferInstanceAs (AddCommGroup (Matrix n n ℂ))

private instance {n : Type*} : Module ℂ (NormedMat n) :=
  inferInstanceAs (Module ℂ (Matrix n n ℂ))

private def normedMatLinearEquiv (n : Type*) : NormedMat n ≃ₗ[ℂ] Matrix n n ℂ :=
  LinearEquiv.refl ℂ (Matrix n n ℂ)

private lemma tendsto_zero_of_tendsto_algebraNorm_zero (N : AlgebraNorm ℂ (Matrix n n ℂ))
    {u : ℕ → Matrix n n ℂ} (hu : Filter.Tendsto (fun k ↦ N (u k)) Filter.atTop (nhds 0)) :
    Filter.Tendsto u Filter.atTop (nhds 0) := by
  let agn : AddGroupNorm (NormedMat n) :=
    { toFun := fun a ↦ N (normedMatLinearEquiv n a)
      map_zero' := map_zero N
      add_le' := fun a b ↦ map_add_le_add N (normedMatLinearEquiv n a) (normedMatLinearEquiv n b)
      neg' := fun a ↦ map_neg_eq_map N (normedMatLinearEquiv n a)
      eq_zero_of_map_eq_zero' := fun a ha ↦
        (normedMatLinearEquiv n).injective ((map_eq_zero_iff_eq_zero N).mp ha) }
  let instNorm : NormedAddCommGroup (NormedMat n) := agn.toNormedAddCommGroup
  let instSpace : NormedSpace ℂ (NormedMat n) :=
    { norm_smul_le := fun c a ↦ le_of_eq (map_smul_eq_mul N c (normedMatLinearEquiv n a)) }
  have instFin : FiniteDimensional ℂ (NormedMat n) :=
    (normedMatLinearEquiv n).symm.finiteDimensional
  have huN : Filter.Tendsto (fun k ↦ (normedMatLinearEquiv n).symm (u k)) Filter.atTop (nhds 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr hu
  have hcont : Continuous (normedMatLinearEquiv n : NormedMat n →ₗ[ℂ] Matrix n n ℂ) :=
    (normedMatLinearEquiv n : NormedMat n →ₗ[ℂ] Matrix n n ℂ).continuous_of_finiteDimensional
  exact hcont.continuousAt.tendsto.comp huN

/-- The CTM residuals `R_k = I - A X_k` converge to `0` as `k → ∞`. -/
theorem tendsto_ctmResidual_zero (N : AlgebraNorm ℂ (Matrix n n ℂ))
    (A X₀ : Matrix n n ℂ) {σ : ℝ}
    (hR₀ : N (ctmResidual A X₀) ≤ σ) (hσ : 3 * σ ^ 3 < 1) :
    Filter.Tendsto (fun k ↦ ctmResidual A (ctmSeq N A X₀ k)) Filter.atTop (nhds 0) :=
  tendsto_zero_of_tendsto_algebraNorm_zero N
    (tendsto_algebraNorm_ctmResidual_zero N A X₀ hR₀ hσ)

/-- The product `A X_k` converges to the identity matrix `I` as `k → ∞`. -/
theorem tendsto_mul_ctmSeq_one (N : AlgebraNorm ℂ (Matrix n n ℂ))
    (A X₀ : Matrix n n ℂ) {σ : ℝ}
    (hR₀ : N (ctmResidual A X₀) ≤ σ) (hσ : 3 * σ ^ 3 < 1) :
    Filter.Tendsto (fun k ↦ A * ctmSeq N A X₀ k) Filter.atTop (nhds 1) := by
  have hres := tendsto_ctmResidual_zero N A X₀ hR₀ hσ
  have hsub : Filter.Tendsto (fun k ↦ (1 : Matrix n n ℂ) - ctmResidual A (ctmSeq N A X₀ k))
      Filter.atTop (nhds (1 - 0)) := tendsto_const_nhds.sub hres
  rw [sub_zero] at hsub
  refine hsub.congr fun k ↦ ?_
  rw [ctmResidual_def, sub_sub_cancel]

/-- Main convergence theorem (Theorem 2.1, `ex_article.tex:108-110`, convergence part): if
`A ∈ ℂ^{n × n}` is nonsingular (`hu : IsUnit A`) and `N(I - A X₀) ≤ σ` with `3 σ³ < 1`
(`σ < (1 / 3)^(1 / 3)`), then the CTM iterates `X_k` converge to `A⁻¹` as `k → ∞`. -/
theorem tendsto_ctmSeq_inv (N : AlgebraNorm ℂ (Matrix n n ℂ))
    (A : Matrix n n ℂ) (hu : IsUnit A) (X₀ : Matrix n n ℂ) {σ : ℝ}
    (hR₀ : N (ctmResidual A X₀) ≤ σ) (hσ : 3 * σ ^ 3 < 1) :
    Filter.Tendsto (ctmSeq N A X₀) Filter.atTop (nhds (↑hu.unit⁻¹ : Matrix n n ℂ)) := by
  have hres := tendsto_ctmResidual_zero N A X₀ hR₀ hσ
  have hmul_cont : Filter.Tendsto
      (fun k ↦ (↑hu.unit⁻¹ : Matrix n n ℂ) * ctmResidual A (ctmSeq N A X₀ k))
      Filter.atTop (nhds ((↑hu.unit⁻¹ : Matrix n n ℂ) * 0)) :=
    (continuous_const.mul continuous_id).continuousAt.tendsto.comp hres
  rw [mul_zero] at hmul_cont
  have hdiff : Filter.Tendsto
      (fun k ↦ (↑hu.unit⁻¹ : Matrix n n ℂ) -
        (↑hu.unit⁻¹ : Matrix n n ℂ) * ctmResidual A (ctmSeq N A X₀ k))
      Filter.atTop (nhds ((↑hu.unit⁻¹ : Matrix n n ℂ) - 0)) := tendsto_const_nhds.sub hmul_cont
  rw [sub_zero] at hdiff
  refine hdiff.congr fun k ↦ ?_
  have hinvA : (↑hu.unit⁻¹ : Matrix n n ℂ) * A = 1 := by
    calc (↑hu.unit⁻¹ : Matrix n n ℂ) * A
        = (↑hu.unit⁻¹ : Matrix n n ℂ) * (hu.unit : Matrix n n ℂ) := by rw [hu.unit_spec]
      _ = 1 := Units.inv_mul hu.unit
  rw [ctmResidual_def, mul_sub, mul_one, ← mul_assoc, hinvA, one_mul, sub_sub_cancel]

end NormBoundsAndConvergence

end Papers.arxiv_2609_04433
