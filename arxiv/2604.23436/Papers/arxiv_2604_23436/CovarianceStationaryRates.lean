module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Xinchen Du, Sen Na,
   "Inference of Online Newton Methods with Nesterov's Accelerated Sketching", arXiv:2604.23436
   (v2), https://arxiv.org/abs/2604.23436. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23436.CovarianceBiasVarianceRate

import Mathlib.Probability.Independence.Integration

/-!
# Stationary Scalar Variance Bounds and Coordinatewise MSE Rate (Lemma B.11)

This module formalizes the scalar variance rate bounds for Cases 1–3 (`appendix.tex:1742–1778`)
and the coordinatewise second-moment / mean-squared error rate bound (`appendix.tex:1675–1779`)
supporting **Lemma B.11** (`\label{appen:A4:lem3}`) of Wang–Du–Na (`arXiv:2604.23436v2`), proved
under standard Lean axioms.

## Source correspondence

- Appendix B.11 (`appendix.tex`, lines 1742–1778): `variance_case1_scalar_bound`,
  `variance_case23_scalar_bound`.
- Appendix B.11 (`appendix.tex`, lines 1675–1779): `coord_avg_sq_err_bound`.

## Formalization notes

None.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2604_23436

/-! ### 1. Scalar Variance Bounds (Cases 1 and 2/3 of Lemma B.11) -/

section ScalarVarianceBounds

private lemma scalarStepProd_sum_pow_bound {C_φ φ lam : ℝ} (hC : 0 < C_φ) (hφ0 : 0 < φ)
    (hφ1 : φ < 1) (hlam : 0 < lam) (hstep : ∀ l, stepSize C_φ φ l * lam ≤ 1)
    {m p : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) :
    ∃ M > 0, ∀ t : ℕ,
      ∑ k ∈ Finset.range (t + 1),
        (scalarStepProd (stepSize C_φ φ) lam (k + 1) (t + 1)) ^ m *
          (stepSize C_φ φ k) ^ p ≤
        M * (stepSize C_φ φ t) ^ (p - 1) := by
  have hp_r : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  obtain ⟨M, hM_pos, hM⟩ := na_product_sum_bound (p := (p : ℝ)) hC hφ0 hφ1 hlam hm hp_r
  refine ⟨M, hM_pos, fun t ↦ ?_⟩
  have hcast : ((p : ℝ) - 1) = ((p - 1 : ℕ) : ℝ) := by rw [Nat.cast_sub hp, Nat.cast_one]
  have hbd := hM t
  rw [hcast, Real.rpow_natCast] at hbd
  refine (le_of_eq ?_).trans hbd
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.rpow_natCast, scalarStepProd_def, ← Finset.prod_pow]
  congr 1
  refine Finset.prod_congr rfl fun l _ ↦ ?_
  rw [abs_of_nonneg (sub_nonneg.mpr (hstep l))]

/-- **Case 1 scalar variance bound (`\eqref{equ:case1_result}`, `appendix.tex:1744–1747`)**:
for `C_φ > 0`, `φ ∈ (0, 1)`, `lam > 0`, and `∀ l, φ_l * lam ≤ 1`, the Case 1 double sum is
`O(1 / t)` for all `t ≥ 1`. -/
theorem variance_case1_scalar_bound {C_φ φ lam : ℝ} (hC : 0 < C_φ) (hφ0 : 0 < φ)
    (hφ1 : φ < 1) (hlam : 0 < lam) (hstep : ∀ l : ℕ, stepSize C_φ φ l * lam ≤ 1) :
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t →
      (1 / (t : ℝ) ^ 2) *
        ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t,
          (1 / (stepSize C_φ φ m₁ * stepSize C_φ φ m₂)) *
            ∑ k ∈ Finset.range (min m₁ m₂ + 1),
              (scalarStepProd (stepSize C_φ φ) lam (k + 1) (m₁ + 1)) ^ 2 *
                (scalarStepProd (stepSize C_φ φ) lam (k + 1) (m₂ + 1)) ^ 2 *
                (stepSize C_φ φ k) ^ 4 ≤
        C / (t : ℝ) := by
  let a : ℕ → ℝ := stepSize C_φ φ
  obtain ⟨M₁, hM₁, hbd₁⟩ :=
    scalarStepProd_sum_pow_bound hC hφ0 hφ1 hlam hstep (m := 4) (p := 4) (by norm_num) (by norm_num)
  obtain ⟨M₂, hM₂, hbd₂⟩ :=
    scalarStepProd_sum_pow_bound hC hφ0 hφ1 hlam hstep (m := 2) (p := 2) (by norm_num) (by norm_num)
  refine ⟨2 * M₁ * M₂, by positivity, fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  let g : ℕ → ℕ → ℝ := fun m₁ m₂ ↦
    (1 / (a m₁ * a m₂)) *
      ∑ k ∈ Finset.range (min m₁ m₂ + 1),
        (scalarStepProd a lam (k + 1) (m₁ + 1)) ^ 2 *
          (scalarStepProd a lam (k + 1) (m₂ + 1)) ^ 2 * (a k) ^ 4
  have hg_nn : ∀ m₁ m₂, 0 ≤ g m₁ m₂ := fun m₁ m₂ ↦
    mul_nonneg (one_div_nonneg.mpr (mul_nonneg (stepSize_nonneg hC.le m₁)
      (stepSize_nonneg hC.le m₂)))
      (Finset.sum_nonneg fun k _ ↦ by positivity)
  have hg_symm : ∀ m₁ m₂, g m₁ m₂ = g m₂ m₁ := fun m₁ m₂ ↦ by
    dsimp [g]; rw [mul_comm (a m₁) (a m₂), min_comm]
    congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hinner : ∀ m₁, ∑ m₂ ∈ Finset.range (m₁ + 1), g m₁ m₂ ≤ M₁ * M₂ := fun m₁ ↦ by
    have hφm₁ : 0 < a m₁ := stepSize_pos hC m₁
    have hterm : ∀ m₂ ∈ Finset.range (m₁ + 1),
        g m₁ m₂ ≤ (M₁ / a m₁) * ((scalarStepProd a lam (m₂ + 1) (m₁ + 1)) ^ 2 * (a m₂) ^ 2) := by
      intro m₂ hm₂
      have hm₂_le : m₂ ≤ m₁ := Nat.le_of_lt_succ (Finset.mem_range.mp hm₂)
      have hφm₂ : 0 < a m₂ := stepSize_pos hC m₂
      have hsplit_sum : ∑ k ∈ Finset.range (min m₁ m₂ + 1),
            (scalarStepProd a lam (k + 1) (m₁ + 1)) ^ 2 *
              (scalarStepProd a lam (k + 1) (m₂ + 1)) ^ 2 * (a k) ^ 4 =
          (scalarStepProd a lam (m₂ + 1) (m₁ + 1)) ^ 2 *
            ∑ k ∈ Finset.range (m₂ + 1),
              (scalarStepProd a lam (k + 1) (m₂ + 1)) ^ 4 * (a k) ^ 4 := by
        rw [min_eq_right hm₂_le, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k + 1 ≤ m₂ + 1 := Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
        rw [← scalarStepProd_mul_split a lam hk_le (Nat.succ_le_succ hm₂_le)]
        ring
      have h1 := hbd₁ m₂
      change ∑ k ∈ Finset.range (m₂ + 1),
        (scalarStepProd a lam (k + 1) (m₂ + 1)) ^ 4 * (a k) ^ 4 ≤ M₁ * (a m₂) ^ 3 at h1
      dsimp [g]
      rw [hsplit_sum]
      calc (1 / (a m₁ * a m₂)) * ((scalarStepProd a lam (m₂ + 1) (m₁ + 1)) ^ 2 *
              ∑ k ∈ Finset.range (m₂ + 1),
                (scalarStepProd a lam (k + 1) (m₂ + 1)) ^ 4 * (a k) ^ 4)
          ≤ (1 / (a m₁ * a m₂)) * ((scalarStepProd a lam (m₂ + 1) (m₁ + 1)) ^ 2 *
              (M₁ * (a m₂) ^ 3)) := by gcongr
        _ = (M₁ / a m₁) * ((scalarStepProd a lam (m₂ + 1) (m₁ + 1)) ^ 2 * (a m₂) ^ 2) := by
            field_simp [hφm₁.ne', hφm₂.ne']
    have h2 := hbd₂ m₁
    change ∑ k ∈ Finset.range (m₁ + 1),
      (scalarStepProd a lam (k + 1) (m₁ + 1)) ^ 2 * (a k) ^ 2 ≤ M₂ * (a m₁) ^ 1 at h2
    rw [pow_one] at h2
    calc ∑ m₂ ∈ Finset.range (m₁ + 1), g m₁ m₂
        ≤ ∑ m₂ ∈ Finset.range (m₁ + 1),
            (M₁ / a m₁) * ((scalarStepProd a lam (m₂ + 1) (m₁ + 1)) ^ 2 * (a m₂) ^ 2) :=
          Finset.sum_le_sum hterm
      _ = (M₁ / a m₁) * ∑ m₂ ∈ Finset.range (m₁ + 1),
            (scalarStepProd a lam (m₂ + 1) (m₁ + 1)) ^ 2 * (a m₂) ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (M₁ / a m₁) * (M₂ * a m₁) := by gcongr
      _ = M₁ * M₂ := by field_simp [hφm₁.ne']
  have hsymm := sum_sq_symm_le t hg_nn hg_symm
  have htot : ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t, g m₁ m₂ ≤
      2 * ((t : ℝ) * (M₁ * M₂)) := by
    calc ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t, g m₁ m₂
        ≤ 2 * ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range (m₁ + 1), g m₁ m₂ := hsymm
      _ ≤ 2 * ∑ _m₁ ∈ Finset.range t, (M₁ * M₂) := by
          gcongr with m₁ _; exact hinner m₁
      _ = 2 * ((t : ℝ) * (M₁ * M₂)) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  calc (1 / (t : ℝ) ^ 2) * ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t, g m₁ m₂
      ≤ (1 / (t : ℝ) ^ 2) * (2 * ((t : ℝ) * (M₁ * M₂))) := by gcongr
    _ = 2 * M₁ * M₂ / (t : ℝ) := by field_simp [ht_pos.ne']

/-- **Cases 2 and 3 scalar variance bound (`\eqref{equ:case2_result}`, `appendix.tex:1760–1764`)**:
for `C_φ > 0`, `φ ∈ (0, 1)`, `lam > 0`, and `∀ l, φ_l * lam ≤ 1`, the Cases 2/3 double sum is
`O(1 / (t * φ_t))` for all `t ≥ 1`. -/
theorem variance_case23_scalar_bound {C_φ φ lam : ℝ} (hC : 0 < C_φ) (hφ0 : 0 < φ)
    (hφ1 : φ < 1) (hlam : 0 < lam) (hstep : ∀ l : ℕ, stepSize C_φ φ l * lam ≤ 1) :
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t →
      (1 / (t : ℝ) ^ 2) *
        ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t,
          (1 / (stepSize C_φ φ m₁ * stepSize C_φ φ m₂)) *
            (∑ k ∈ Finset.range (min m₁ m₂ + 1),
              scalarStepProd (stepSize C_φ φ) lam (k + 1) (m₁ + 1) *
                scalarStepProd (stepSize C_φ φ) lam (k + 1) (m₂ + 1) *
                (stepSize C_φ φ k) ^ 2) ^ 2 ≤
        C / ((t : ℝ) * stepSize C_φ φ t) := by
  let a : ℕ → ℝ := stepSize C_φ φ
  obtain ⟨M₁, hM₁, hbd₁⟩ :=
    scalarStepProd_sum_pow_bound hC hφ0 hφ1 hlam hstep (m := 2) (p := 2) (by norm_num) (by norm_num)
  obtain ⟨M₂, hM₂, hbd₂⟩ :=
    scalarStepProd_sum_pow_bound hC hφ0 hφ1 hlam hstep (m := 2) (p := 1) (by norm_num) (by norm_num)
  obtain ⟨C_inv, hCinv, hinv⟩ := sum_inv_stepSize_le hC hφ0.le
  refine ⟨2 * M₁ ^ 2 * M₂ * C_inv, by positivity, fun t ht ↦ ?_⟩
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hφt_pos : 0 < a t := stepSize_pos hC t
  let g : ℕ → ℕ → ℝ := fun m₁ m₂ ↦
    (1 / (a m₁ * a m₂)) *
      (∑ k ∈ Finset.range (min m₁ m₂ + 1),
        scalarStepProd a lam (k + 1) (m₁ + 1) *
          scalarStepProd a lam (k + 1) (m₂ + 1) * (a k) ^ 2) ^ 2
  have hg_nn : ∀ m₁ m₂, 0 ≤ g m₁ m₂ := fun m₁ m₂ ↦
    mul_nonneg (one_div_nonneg.mpr (mul_nonneg (stepSize_nonneg hC.le m₁)
      (stepSize_nonneg hC.le m₂))) (sq_nonneg _)
  have hg_symm : ∀ m₁ m₂, g m₁ m₂ = g m₂ m₁ := fun m₁ m₂ ↦ by
    dsimp [g]; rw [mul_comm (a m₁) (a m₂), min_comm]
    congr 2; refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hinner : ∀ m₁, ∑ m₂ ∈ Finset.range (m₁ + 1), g m₁ m₂ ≤ M₁ ^ 2 * M₂ * (1 / a m₁) := by
    intro m₁
    have hφm₁ : 0 < a m₁ := stepSize_pos hC m₁
    have hterm : ∀ m₂ ∈ Finset.range (m₁ + 1),
        g m₁ m₂ ≤ (M₁ ^ 2 / a m₁) * ((scalarStepProd a lam (m₂ + 1) (m₁ + 1)) ^ 2 * a m₂) := by
      intro m₂ hm₂
      have hm₂_le : m₂ ≤ m₁ := Nat.le_of_lt_succ (Finset.mem_range.mp hm₂)
      have hφm₂ : 0 < a m₂ := stepSize_pos hC m₂
      have hsplit_sum : ∑ k ∈ Finset.range (min m₁ m₂ + 1),
            scalarStepProd a lam (k + 1) (m₁ + 1) *
              scalarStepProd a lam (k + 1) (m₂ + 1) * (a k) ^ 2 =
          scalarStepProd a lam (m₂ + 1) (m₁ + 1) *
            ∑ k ∈ Finset.range (m₂ + 1),
              (scalarStepProd a lam (k + 1) (m₂ + 1)) ^ 2 * (a k) ^ 2 := by
        rw [min_eq_right hm₂_le, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk_le : k + 1 ≤ m₂ + 1 := Nat.succ_le_succ (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
        rw [← scalarStepProd_mul_split a lam hk_le (Nat.succ_le_succ hm₂_le)]
        ring
      have h1 := hbd₁ m₂
      change ∑ k ∈ Finset.range (m₂ + 1),
        (scalarStepProd a lam (k + 1) (m₂ + 1)) ^ 2 * (a k) ^ 2 ≤ M₁ * (a m₂) ^ 1 at h1
      rw [pow_one] at h1
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (m₂ + 1),
          (scalarStepProd a lam (k + 1) (m₂ + 1)) ^ 2 * (a k) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ by positivity
      have hsq : (∑ k ∈ Finset.range (m₂ + 1),
            (scalarStepProd a lam (k + 1) (m₂ + 1)) ^ 2 * (a k) ^ 2) ^ 2 ≤
          M₁ ^ 2 * (a m₂) ^ 2 := by
        calc (∑ k ∈ Finset.range (m₂ + 1),
                (scalarStepProd a lam (k + 1) (m₂ + 1)) ^ 2 * (a k) ^ 2) ^ 2
            ≤ (M₁ * a m₂) ^ 2 := (sq_le_sq₀ hsum_nn (by positivity)).mpr h1
          _ = M₁ ^ 2 * (a m₂) ^ 2 := by ring
      dsimp [g]
      rw [hsplit_sum, mul_pow]
      calc (1 / (a m₁ * a m₂)) * ((scalarStepProd a lam (m₂ + 1) (m₁ + 1)) ^ 2 *
              (∑ k ∈ Finset.range (m₂ + 1),
                (scalarStepProd a lam (k + 1) (m₂ + 1)) ^ 2 * (a k) ^ 2) ^ 2)
          ≤ (1 / (a m₁ * a m₂)) * ((scalarStepProd a lam (m₂ + 1) (m₁ + 1)) ^ 2 *
              (M₁ ^ 2 * (a m₂) ^ 2)) := by gcongr
        _ = (M₁ ^ 2 / a m₁) * ((scalarStepProd a lam (m₂ + 1) (m₁ + 1)) ^ 2 * a m₂) := by
            field_simp [hφm₁.ne', hφm₂.ne']
    have h2 := hbd₂ m₁
    change ∑ k ∈ Finset.range (m₁ + 1),
      (scalarStepProd a lam (k + 1) (m₁ + 1)) ^ 2 * (a k) ^ 1 ≤ M₂ * (a m₁) ^ 0 at h2
    simp only [pow_one, pow_zero, mul_one] at h2
    calc ∑ m₂ ∈ Finset.range (m₁ + 1), g m₁ m₂
        ≤ ∑ m₂ ∈ Finset.range (m₁ + 1),
            (M₁ ^ 2 / a m₁) * ((scalarStepProd a lam (m₂ + 1) (m₁ + 1)) ^ 2 * a m₂) :=
          Finset.sum_le_sum hterm
      _ = (M₁ ^ 2 / a m₁) * ∑ m₂ ∈ Finset.range (m₁ + 1),
            (scalarStepProd a lam (m₂ + 1) (m₁ + 1)) ^ 2 * a m₂ :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (M₁ ^ 2 / a m₁) * M₂ := by gcongr
      _ = M₁ ^ 2 * M₂ * (1 / a m₁) := by ring
  have hsymm := sum_sq_symm_le t hg_nn hg_symm
  have hinv_t := hinv t ht
  have htot : ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t, g m₁ m₂ ≤
      2 * (M₁ ^ 2 * M₂ * (C_inv * (t : ℝ) / a t)) := by
    calc ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t, g m₁ m₂
        ≤ 2 * ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range (m₁ + 1), g m₁ m₂ := hsymm
      _ ≤ 2 * ∑ m₁ ∈ Finset.range t, (M₁ ^ 2 * M₂ * (1 / a m₁)) := by
          gcongr with m₁ _; exact hinner m₁
      _ = 2 * (M₁ ^ 2 * M₂ * ∑ m₁ ∈ Finset.range t, (1 / a m₁)) := by
          rw [← Finset.mul_sum]
      _ ≤ 2 * (M₁ ^ 2 * M₂ * (C_inv * (t : ℝ) / a t)) := by gcongr
  calc (1 / (t : ℝ) ^ 2) * ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t, g m₁ m₂
      ≤ (1 / (t : ℝ) ^ 2) * (2 * (M₁ ^ 2 * M₂ * (C_inv * (t : ℝ) / a t))) := by gcongr
    _ = 2 * M₁ ^ 2 * M₂ * C_inv / ((t : ℝ) * a t) := by
        field_simp [ht_pos.ne', hφt_pos.ne']

end ScalarVarianceBounds

/-! ### 2. Coordinatewise Bias-Variance Mean-Squared Error Rate -/

section CoordinateRate

/-- Coordinatewise `L²` convergence rate of the averaged rotated stationary martingale outer-product
entries toward `Xi p q / (eig p + eig q)` at rate `O(1 / (t * φ_t))` (`appendix.tex:1675–1779`).
-/
theorem coord_avg_sq_err_bound {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    {P : Measure[m0] Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℕ m0}
    {C_φ φ lam_m lam_M C_θ4 : ℝ} {eig : Fin d → ℝ} {Xi : Matrix (Fin d) (Fin d) ℝ}
    {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {η : Fin d → ℕ → Ω → ℝ}
    (hC : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ < 1)
    (hlam_pos : 0 < lam_m) (hlam_le : lam_m ≤ lam_M)
    (heig : ∀ p : Fin d, lam_m ≤ eig p ∧ eig p ≤ lam_M)
    (hCθ4_pos : 0 < C_θ4)
    (hθ_ind : ∀ k, Indep (MeasurableSpace.comap (θ k) inferInstance) (ℱ k) P)
    (hθ4 : ∀ k, Integrable (fun ω ↦ ‖θ k ω‖ ^ 4) P ∧ ∫ ω, ‖θ k ω‖ ^ 4 ∂P ≤ C_θ4)
    (hη_meas : ∀ p k, Measurable[ℱ (k + 1)] (η p k))
    (hη_comap : ∀ p k, Measurable[MeasurableSpace.comap (θ k) inferInstance] (η p k))
    (hη_ind : ∀ p k, Indep (MeasurableSpace.comap (η p k) inferInstance) (ℱ k) P)
    (hη_mean : ∀ p k, ∫ ω, η p k ω ∂P = 0)
    (hη_cov : ∀ p q k, ∫ ω, η p k ω * η q k ω ∂P = Xi p q)
    (hη_le : ∀ p k ω, |η p k ω| ≤ ‖θ k ω‖)
    (p q : Fin d) :
    let Q : Fin d → ℕ → Ω → ℝ := fun r m ω ↦
      (1 / Real.sqrt (stepSize C_φ φ m)) *
        ∑ k ∈ Finset.range (m + 1),
          scalarStepProd (stepSize C_φ φ) (eig r) (k + 1) (m + 1) * stepSize C_φ φ k * η r k ω
    (∀ t : ℕ, 1 ≤ t →
      Integrable (fun ω ↦
        ((1 / (t : ℝ)) * ∑ m ∈ Finset.range t, Q p m ω * Q q m ω -
          Xi p q / (eig p + eig q)) ^ 2) P) ∧
    ∃ C > 0, ∀ t : ℕ, 1 ≤ t →
      ∫ ω, ((1 / (t : ℝ)) * ∑ m ∈ Finset.range t, Q p m ω * Q q m ω -
        Xi p q / (eig p + eig q)) ^ 2 ∂P ≤ C / ((t : ℝ) * stepSize C_φ φ t) := by
  intro Q
  have hφ0 : 0 < φ := by linarith
  let a : ℕ → ℝ := stepSize C_φ φ
  let w : Fin d → ℕ → ℕ → ℝ := fun r m k ↦
    scalarStepProd a (eig r) (k + 1) (m + 1) * a k
  have hη_cov0 : ∀ r₁ r₂ k, ∫ ω, η r₁ k ω * η r₂ k ω ∂P = ∫ ω, η r₁ 0 ω * η r₂ 0 ω ∂P :=
    fun r₁ r₂ k ↦ (hη_cov r₁ r₂ k).trans (hη_cov r₁ r₂ 0).symm
  have hη2_int : ∀ r₁ r₂ k₁ k₂, Integrable (fun ω ↦ η r₁ k₁ ω * η r₂ k₂ ω) P := fun r₁ r₂ k₁ k₂ ↦ by
    have hm : Measurable[m0] (fun ω ↦ η r₁ k₁ ω * η r₂ k₂ ω) :=
      ((hη_meas r₁ k₁).mono (ℱ.le (k₁ + 1)) le_rfl).mul
        ((hη_meas r₂ k₂).mono (ℱ.le (k₂ + 1)) le_rfl)
    refine ((integrable_const (2 : ℝ)).add ((hθ4 k₁).1.add (hθ4 k₂).1)).mono'
      hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have h1 := hη_le r₁ k₁ ω; have h2 := hη_le r₂ k₂ ω
    have h3 : |η r₁ k₁ ω| * |η r₂ k₂ ω| ≤ ‖θ k₁ ω‖ ^ 2 + ‖θ k₂ ω‖ ^ 2 := by
      have := mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
      nlinarith [sq_nonneg (‖θ k₁ ω‖ - ‖θ k₂ ω‖), norm_nonneg (θ k₁ ω), norm_nonneg (θ k₂ ω)]
    have h4 : ∀ x : ℝ, x ^ 2 ≤ 1 + x ^ 4 := fun x ↦ by nlinarith [sq_nonneg (x ^ 2 - 1)]
    simp only [Pi.add_apply]; linarith [h4 ‖θ k₁ ω‖, h4 ‖θ k₂ ω‖]
  have hη4_pt : ∀ k₁ k₁' k₂ k₂' ω, |(η p k₁ ω * η q k₁' ω) * (η p k₂ ω * η q k₂' ω)| ≤
      (‖θ k₁ ω‖ ^ 4 + ‖θ k₁' ω‖ ^ 4) + (‖θ k₂ ω‖ ^ 4 + ‖θ k₂' ω‖ ^ 4) := by
    intro k₁ k₁' k₂ k₂' ω
    have hmul4 : |(η p k₁ ω * η q k₁' ω) * (η p k₂ ω * η q k₂' ω)| ≤
        η p k₁ ω ^ 4 + η q k₁' ω ^ 4 + η p k₂ ω ^ 4 + η q k₂' ω ^ 4 := by
      simpa only [mul_assoc] using
        abs_mul4_le_sum_pow_four (η p k₁ ω) (η q k₁' ω) (η p k₂ ω) (η q k₂' ω)
    have hpow : ∀ r k, η r k ω ^ 4 ≤ ‖θ k ω‖ ^ 4 := fun r k ↦ by
      have h := pow_le_pow_left₀ (abs_nonneg _) (hη_le r k ω) 4
      have h4 : |η r k ω| ^ 4 = η r k ω ^ 4 := by
        calc |η r k ω| ^ 4 = (|η r k ω| ^ 2) ^ 2 := by ring
          _ = (η r k ω ^ 2) ^ 2 := by rw [sq_abs]
          _ = η r k ω ^ 4 := by ring
      linarith
    linarith [hpow p k₁, hpow q k₁', hpow p k₂, hpow q k₂']
  have hη4_int : ∀ k₁ k₁' k₂ k₂',
      Integrable (fun ω ↦ (η p k₁ ω * η q k₁' ω) * (η p k₂ ω * η q k₂' ω)) P :=
    fun k₁ k₁' k₂ k₂' ↦ by
      have hm : Measurable[m0] (fun ω ↦ (η p k₁ ω * η q k₁' ω) * (η p k₂ ω * η q k₂' ω)) :=
        (((hη_meas p k₁).mono (ℱ.le (k₁ + 1)) le_rfl).mul
          ((hη_meas q k₁').mono (ℱ.le (k₁' + 1)) le_rfl)).mul
        (((hη_meas p k₂).mono (ℱ.le (k₂ + 1)) le_rfl).mul
          ((hη_meas q k₂').mono (ℱ.le (k₂' + 1)) le_rfl))
      have hdom : Integrable (fun ω ↦
          (‖θ k₁ ω‖ ^ 4 + ‖θ k₁' ω‖ ^ 4) + (‖θ k₂ ω‖ ^ 4 + ‖θ k₂' ω‖ ^ 4)) P :=
        ((hθ4 k₁).1.add (hθ4 k₁').1).add ((hθ4 k₂).1.add (hθ4 k₂').1)
      refine hdom.mono' hm.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs]; exact hη4_pt k₁ k₁' k₂ k₂' ω
  have hη4_abs_le : ∀ k₁ k₁' k₂ k₂',
      |∫ ω, (η p k₁ ω * η q k₁' ω) * (η p k₂ ω * η q k₂' ω) ∂P| ≤ 4 * C_θ4 :=
    fun k₁ k₁' k₂ k₂' ↦ by
      refine (abs_integral_le_integral_abs).trans ?_
      have hdom : Integrable (fun ω ↦
          (‖θ k₁ ω‖ ^ 4 + ‖θ k₁' ω‖ ^ 4) + (‖θ k₂ ω‖ ^ 4 + ‖θ k₂' ω‖ ^ 4)) P :=
        ((hθ4 k₁).1.add (hθ4 k₁').1).add ((hθ4 k₂).1.add (hθ4 k₂').1)
      calc ∫ ω, |(η p k₁ ω * η q k₁' ω) * (η p k₂ ω * η q k₂' ω)| ∂P
          ≤ ∫ ω, ((‖θ k₁ ω‖ ^ 4 + ‖θ k₁' ω‖ ^ 4) + (‖θ k₂ ω‖ ^ 4 + ‖θ k₂' ω‖ ^ 4)) ∂P :=
            integral_mono (hη4_int k₁ k₁' k₂ k₂').abs hdom fun ω ↦ hη4_pt k₁ k₁' k₂ k₂' ω
        _ = ((∫ ω, ‖θ k₁ ω‖ ^ 4 ∂P) + (∫ ω, ‖θ k₁' ω‖ ^ 4 ∂P)) +
            ((∫ ω, ‖θ k₂ ω‖ ^ 4 ∂P) + (∫ ω, ‖θ k₂' ω‖ ^ 4 ∂P)) := by
            have h12 : Integrable (fun ω ↦ ‖θ k₁ ω‖ ^ 4 + ‖θ k₁' ω‖ ^ 4) P :=
              (hθ4 k₁).1.add (hθ4 k₁').1
            have h34 : Integrable (fun ω ↦ ‖θ k₂ ω‖ ^ 4 + ‖θ k₂' ω‖ ^ 4) P :=
              (hθ4 k₂).1.add (hθ4 k₂').1
            rw [integral_add h12 h34,
              integral_add (hθ4 k₁).1 (hθ4 k₁').1, integral_add (hθ4 k₂).1 (hθ4 k₂').1]
        _ ≤ 4 * C_θ4 := by linarith [(hθ4 k₁).2, (hθ4 k₁').2, (hθ4 k₂).2, (hθ4 k₂').2]
  have hQ_prod : ∀ m ω, Q p m ω * Q q m ω =
      (1 / a m) * ∑ k₁ ∈ Finset.range (m + 1), ∑ k₂ ∈ Finset.range (m + 1),
        (w p m k₁ * w q m k₂) * (η p k₁ ω * η q k₂ ω) := fun m ω ↦ by
    dsimp [Q, w]
    have hsq : (1 / Real.sqrt (a m)) * (1 / Real.sqrt (a m)) = 1 / a m := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt (stepSize_nonneg hC.le m)]
    rw [mul_mul_mul_comm, hsq, Finset.sum_mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ by ring
  let Y : ℕ → Ω → ℝ := fun t ω ↦ (1 / (t : ℝ)) * ∑ m ∈ Finset.range t, Q p m ω * Q q m ω
  have hY_int : ∀ t, Integrable (Y t) P := fun t ↦ by
    have heq : Y t = fun ω ↦ (1 / (t : ℝ)) * ∑ m ∈ Finset.range t,
        (1 / a m) * ∑ k₁ ∈ Finset.range (m + 1), ∑ k₂ ∈ Finset.range (m + 1),
          (w p m k₁ * w q m k₂) * (η p k₁ ω * η q k₂ ω) := by
      ext ω; dsimp [Y]; congr 1; exact Finset.sum_congr rfl fun m _ ↦ hQ_prod m ω
    rw [heq]
    exact (integrable_finsetSum _ fun m _ ↦ (integrable_finsetSum _ fun k₁ _ ↦
      integrable_finsetSum _ fun k₂ _ ↦ (hη2_int p q k₁ k₂).const_mul _).const_mul _).const_mul _
  have hY2_exp : ∀ t ω, Y t ω ^ 2 =
      (1 / (t : ℝ) ^ 2) * ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t,
        (1 / (a m₁ * a m₂)) *
          ∑ k₁ ∈ Finset.range (m₁ + 1), ∑ k₁' ∈ Finset.range (m₁ + 1),
            ∑ k₂ ∈ Finset.range (m₂ + 1), ∑ k₂' ∈ Finset.range (m₂ + 1),
              (w p m₁ k₁ * w q m₁ k₁' * w p m₂ k₂ * w q m₂ k₂') *
                ((η p k₁ ω * η q k₁' ω) * (η p k₂ ω * η q k₂' ω)) := fun t ω ↦ by
    dsimp [Y]
    rw [mul_pow, _root_.one_div_pow]
    congr 1
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
    rw [hQ_prod m₁ ω, hQ_prod m₂ ω, mul_mul_mul_comm, one_div_mul_one_div]
    congr 1
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁' _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂' _ ↦ by ring
  have hY2_int : ∀ t, Integrable (fun ω ↦ Y t ω ^ 2) P := fun t ↦ by
    have heq : (fun ω ↦ Y t ω ^ 2) = fun ω ↦
        (1 / (t : ℝ) ^ 2) * ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t,
          (1 / (a m₁ * a m₂)) *
            ∑ k₁ ∈ Finset.range (m₁ + 1), ∑ k₁' ∈ Finset.range (m₁ + 1),
              ∑ k₂ ∈ Finset.range (m₂ + 1), ∑ k₂' ∈ Finset.range (m₂ + 1),
                (w p m₁ k₁ * w q m₁ k₁' * w p m₂ k₂ * w q m₂ k₂') *
                  ((η p k₁ ω * η q k₁' ω) * (η p k₂ ω * η q k₂' ω)) := by
      ext ω; exact hY2_exp t ω
    rw [heq]
    exact (integrable_finsetSum _ fun m₁ _ ↦ integrable_finsetSum _ fun m₂ _ ↦
      (integrable_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₁' _ ↦
        integrable_finsetSum _ fun k₂ _ ↦ integrable_finsetSum _ fun k₂' _ ↦
          (hη4_int k₁ k₁' k₂ k₂').const_mul _).const_mul _).const_mul _
  let c_pq : ℝ := Xi p q / (eig p + eig q)
  have hErr_int : ∀ t : ℕ, 1 ≤ t → Integrable (fun ω ↦ (Y t ω - c_pq) ^ 2) P := fun t _ ↦ by
    have heq : (fun ω ↦ (Y t ω - c_pq) ^ 2) =
        fun ω ↦ (Y t ω ^ 2 - (2 * c_pq) * Y t ω) + c_pq ^ 2 := by ext ω; ring
    rw [heq]
    exact ((hY2_int t).sub ((hY_int t).const_mul _)).add (integrable_const _)
  -- Step A: Mean of `Y t` and Bias² bound
  have hY_mean_raw : ∀ t, ∫ ω, Y t ω ∂P =
      (1 / (t : ℝ)) * ∑ m ∈ Finset.range t,
        (1 / a m) * ∑ k₁ ∈ Finset.range (m + 1), ∑ k₂ ∈ Finset.range (m + 1),
          (w p m k₁ * w q m k₂) * ∫ ω, η p k₁ ω * η q k₂ ω ∂P := fun t ↦ by
    have heq : Y t = fun ω ↦ (1 / (t : ℝ)) * ∑ m ∈ Finset.range t,
        (1 / a m) * ∑ k₁ ∈ Finset.range (m + 1), ∑ k₂ ∈ Finset.range (m + 1),
          (w p m k₁ * w q m k₂) * (η p k₁ ω * η q k₂ ω) := by
      ext ω; dsimp [Y]; congr 1; exact Finset.sum_congr rfl fun m _ ↦ hQ_prod m ω
    rw [heq, integral_const_mul,
      integral_finsetSum _ fun m _ ↦ (integrable_finsetSum _ fun k₁ _ ↦
        integrable_finsetSum _ fun k₂ _ ↦ (hη2_int p q k₁ k₂).const_mul _).const_mul _]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul,
      integral_finsetSum _ fun k₁ _ ↦ integrable_finsetSum _ fun k₂ _ ↦
        (hη2_int p q k₁ k₂).const_mul _]
    congr 1; refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [integral_finsetSum _ fun k₂ _ ↦ (hη2_int p q k₁ k₂).const_mul _]
    refine Finset.sum_congr rfl fun k₂ _ ↦ integral_const_mul _ _
  have hY_mean : ∀ t, ∫ ω, Y t ω ∂P =
      (1 / (t : ℝ)) * ∑ m ∈ Finset.range t,
        (1 / a m) * ∑ k ∈ Finset.range (m + 1),
          scalarStepProd a (eig p) (k + 1) (m + 1) *
            scalarStepProd a (eig q) (k + 1) (m + 1) * (a k) ^ 2 * Xi p q := fun t ↦ by
    rw [hY_mean_raw t]
    congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
    congr 1; refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
    rw [Finset.sum_eq_single k₁ (fun k₂ _ hne ↦ by
      rw [integral_eta_two_eq hη_meas hη_ind hη_mean hη_cov0 p q k₁ k₂]
      simp [hne.symm]) (fun hnot ↦ absurd hk₁ hnot)]
    rw [hη_cov p q k₁]; dsimp [w]; ring
  obtain ⟨C_bias, hCbias, hbias_bd⟩ :=
    bias_prod_avg_sq_bound (Xi_pq := Xi p q) hC hφ1 hφ2
      (hlam_pos.trans_le (heig p).1) (hlam_pos.trans_le (heig q).1)
  -- Step B: Variance bound via `sum_four_cases_decomp`, `abs_scalarStepProd_le_uniform`,
  -- `variance_case1_scalar_bound`, and `variance_case23_scalar_bound`
  let Cov : ℕ → ℕ → ℕ → ℕ → ℝ := fun k₁ k₁' k₂ k₂' ↦
    (∫ ω, (η p k₁ ω * η q k₁' ω) * (η p k₂ ω * η q k₂' ω) ∂P) -
      (∫ ω, η p k₁ ω * η q k₁' ω ∂P) * (∫ ω, η p k₂ ω * η q k₂' ω ∂P)
  have hCov_zero : ∀ k₁ k₁' k₂ k₂',
      ¬ (k₁ = k₁' ∧ k₂ = k₂' ∧ k₁ = k₂) →
      ¬ (k₁ ≠ k₁' ∧ k₁ = k₂ ∧ k₁' = k₂') →
      ¬ (k₁ ≠ k₁' ∧ k₁ = k₂' ∧ k₁' = k₂) → Cov k₁ k₁' k₂ k₂' = 0 := by
    intro k₁ k₁' k₂ k₂' hc1 hc2 hc3
    dsimp [Cov]
    by_cases hpair : k₁ = k₁' ∧ k₂ = k₂'
    · rcases hpair with ⟨rfl, rfl⟩
      have hne : k₁ ≠ k₂ := fun h ↦ hc1 ⟨rfl, rfl, h⟩
      have hfact_pair : ∀ {u v : ℕ}, u < v →
          ∫ ω, (η p u ω * η q u ω) * (η p v ω * η q v ω) ∂P =
            (∫ ω, η p u ω * η q u ω ∂P) * (∫ ω, η p v ω * η q v ω ∂P) := fun {u v} huv ↦ by
        have hX : Measurable[ℱ v] (fun ω ↦ η p u ω * η q u ω) :=
          ((hη_meas p u).mul (hη_meas q u)).mono (ℱ.mono (Nat.succ_le_of_lt huv)) le_rfl
        have hY_cm : Measurable[MeasurableSpace.comap (θ v) inferInstance]
            (fun ω ↦ η p v ω * η q v ω) := (hη_comap p v).mul (hη_comap q v)
        have hY_ind : Indep (MeasurableSpace.comap (fun ω ↦ η p v ω * η q v ω) inferInstance)
            (ℱ v) P := indep_of_indep_of_le_left (hθ_ind v) (measurable_iff_comap_le.mp hY_cm)
        have hind : ProbabilityTheory.IndepFun
            (fun ω ↦ η p u ω * η q u ω) (fun ω ↦ η p v ω * η q v ω) P :=
          indep_of_indep_of_le_left hY_ind.symm (measurable_iff_comap_le.mp hX)
        exact hind.integral_mul_eq_mul_integral
          (hX.mono (ℱ.le v) le_rfl).aestronglyMeasurable
          (((hη_meas p v).mul (hη_meas q v)).mono (ℱ.le (v + 1)) le_rfl).aestronglyMeasurable
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hfact_pair hlt, sub_self]
      · have hcomm : (fun ω ↦ (η p k₁ ω * η q k₁ ω) * (η p k₂ ω * η q k₂ ω)) =
            fun ω ↦ (η p k₂ ω * η q k₂ ω) * (η p k₁ ω * η q k₁ ω) := by ext ω; ring
        rw [hcomm, hfact_pair hgt, mul_comm, sub_self]
    · have h2' : ¬ (k₁ = k₂ ∧ k₁' = k₂') := fun ⟨ha, hb⟩ ↦ by
        by_cases heq : k₁ = k₁'
        · exact hpair ⟨heq, ha.symm.trans (heq.trans hb)⟩
        · exact hc2 ⟨heq, ha, hb⟩
      have h3' : ¬ (k₁ = k₂' ∧ k₁' = k₂) := fun ⟨ha, hb⟩ ↦ by
        by_cases heq : k₁ = k₁'
        · exact hpair ⟨heq, hb.symm.trans (heq.symm.trans ha)⟩
        · exact hc3 ⟨heq, ha, hb⟩
      rw [integral_eta_four_eq_zero hθ_ind hη_meas hη_comap hη_ind hη_mean hη_cov0 p q hpair
          h2' h3',
        integral_eta_two_eq hη_meas hη_ind hη_mean hη_cov0 p q k₁ k₁',
        integral_eta_two_eq hη_meas hη_ind hη_mean hη_cov0 p q k₂ k₂']
      by_cases h1 : k₁ = k₁'
      · have h2 : k₂ ≠ k₂' := fun h ↦ hpair ⟨h1, h⟩
        simp [h1, h2]
      · simp [h1]
  have hCov_c1 : ∀ k, |Cov k k k k| ≤ 4 * C_θ4 := fun k ↦ by
    have hnn : 0 ≤ Cov k k k k := by
      dsimp [Cov]
      have hsq := sq_integral_le_integral_sq (hη2_int p q k k)
        (by simpa only [sq] using hη4_int k k k k)
      have heq : ∫ ω, (η p k ω * η q k ω) ^ 2 ∂P =
          ∫ ω, (η p k ω * η q k ω) * (η p k ω * η q k ω) ∂P := by
        congr 1; ext ω; ring
      rw [heq, sq] at hsq; linarith
    rw [abs_of_nonneg hnn]
    dsimp [Cov]
    have hsq_nn : 0 ≤ (∫ ω, η p k ω * η q k ω ∂P) * (∫ ω, η p k ω * η q k ω ∂P) :=
      mul_self_nonneg _
    linarith [le_abs_self (∫ ω, (η p k ω * η q k ω) * (η p k ω * η q k ω) ∂P),
      hη4_abs_le k k k k]
  have hCov_ne : ∀ {k₁ k₁' k₂ k₂'}, k₁ ≠ k₁' → |Cov k₁ k₁' k₂ k₂'| ≤ 4 * C_θ4 :=
    fun {k₁ k₁' k₂ k₂'} hne ↦ by
      dsimp [Cov]
      rw [integral_eta_two_eq hη_meas hη_ind hη_mean hη_cov0 p q k₁ k₁']
      simp only [hne, ↓reduceIte, zero_mul, sub_zero]
      exact hη4_abs_le k₁ k₁' k₂ k₂'
  obtain ⟨hlam_lo_pos, hstep_lo, C_sp, hCsp_pos, hsp_bd⟩ :=
    abs_scalarStepProd_le_uniform hC hφ0 hlam_pos hlam_le
  set lam_lo := min lam_m (1 / (2 * C_φ))
  have hstep_le1 : ∀ l, a l * lam_lo ≤ 1 := fun l ↦ (hstep_lo l).trans (by norm_num)
  have hw_abs : ∀ r m k, |w r m k| ≤ C_sp * scalarStepProd a lam_lo (k + 1) (m + 1) * a k :=
    fun r m k ↦ by
      dsimp [w]
      rw [abs_mul, abs_of_nonneg (stepSize_nonneg hC.le k)]
      exact mul_le_mul_of_nonneg_right (hsp_bd (eig r) (heig r).1 (heig r).2 (k + 1) (m + 1))
        (stepSize_nonneg hC.le k)
  obtain ⟨C_v1, hCv1, hv1_bd⟩ := variance_case1_scalar_bound hC hφ0 hφ2 hlam_lo_pos hstep_le1
  obtain ⟨C_v23, hCv23, hv23_bd⟩ := variance_case23_scalar_bound hC hφ0 hφ2 hlam_lo_pos hstep_le1
  let K_v : ℝ := 4 * C_θ4 * C_sp ^ 4
  let C_var : ℝ := K_v * (C_v1 * C_φ + 2 * C_v23)
  refine ⟨hErr_int, C_var + C_bias, by positivity, fun t ht ↦ ?_⟩
  -- Bias-variance decomposition of `∫ (Y t - c_pq) ^ 2`
  have hbv : ∫ ω, (Y t ω - c_pq) ^ 2 ∂P =
      ((∫ ω, Y t ω ^ 2 ∂P) - (∫ ω, Y t ω ∂P) ^ 2) + ((∫ ω, Y t ω ∂P) - c_pq) ^ 2 := by
    have heq : (fun ω ↦ (Y t ω - c_pq) ^ 2) =
        fun ω ↦ (Y t ω ^ 2 - (2 * c_pq) * Y t ω) + c_pq ^ 2 := by ext ω; ring
    have hsub_int : Integrable (fun ω ↦ Y t ω ^ 2 - (2 * c_pq) * Y t ω) P :=
      (hY2_int t).sub ((hY_int t).const_mul _)
    rw [heq, integral_add hsub_int (integrable_const _),
      integral_sub (hY2_int t) ((hY_int t).const_mul _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
    ring
  rw [hbv]
  -- Bound the variance term
  have hvar_eq : (∫ ω, Y t ω ^ 2 ∂P) - (∫ ω, Y t ω ∂P) ^ 2 =
      (1 / (t : ℝ) ^ 2) * ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t,
        (1 / (a m₁ * a m₂)) *
          ∑ k₁ ∈ Finset.range (m₁ + 1), ∑ k₁' ∈ Finset.range (m₁ + 1),
            ∑ k₂ ∈ Finset.range (m₂ + 1), ∑ k₂' ∈ Finset.range (m₂ + 1),
              (w p m₁ k₁ * w q m₁ k₁' * w p m₂ k₂ * w q m₂ k₂') * Cov k₁ k₁' k₂ k₂' := by
    have hEY2 : ∫ ω, Y t ω ^ 2 ∂P =
        (1 / (t : ℝ) ^ 2) * ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t,
          (1 / (a m₁ * a m₂)) *
            ∑ k₁ ∈ Finset.range (m₁ + 1), ∑ k₁' ∈ Finset.range (m₁ + 1),
              ∑ k₂ ∈ Finset.range (m₂ + 1), ∑ k₂' ∈ Finset.range (m₂ + 1),
                (w p m₁ k₁ * w q m₁ k₁' * w p m₂ k₂ * w q m₂ k₂') *
                  ∫ ω, (η p k₁ ω * η q k₁' ω) * (η p k₂ ω * η q k₂' ω) ∂P := by
      simp_rw [hY2_exp t]
      rw [integral_const_mul, integral_finsetSum _ fun m₁ _ ↦
        integrable_finsetSum _ fun m₂ _ ↦ (integrable_finsetSum _ fun k₁ _ ↦
          integrable_finsetSum _ fun k₁' _ ↦ integrable_finsetSum _ fun k₂ _ ↦
            integrable_finsetSum _ fun k₂' _ ↦ (hη4_int k₁ k₁' k₂ k₂').const_mul _).const_mul _]
      congr 1; refine Finset.sum_congr rfl fun m₁ _ ↦ ?_
      rw [integral_finsetSum _ fun m₂ _ ↦ (integrable_finsetSum _ fun k₁ _ ↦
        integrable_finsetSum _ fun k₁' _ ↦ integrable_finsetSum _ fun k₂ _ ↦
          integrable_finsetSum _ fun k₂' _ ↦ (hη4_int k₁ k₁' k₂ k₂').const_mul _).const_mul _]
      refine Finset.sum_congr rfl fun m₂ _ ↦ ?_
      rw [integral_const_mul, integral_finsetSum _ fun k₁ _ ↦
        integrable_finsetSum _ fun k₁' _ ↦ integrable_finsetSum _ fun k₂ _ ↦
          integrable_finsetSum _ fun k₂' _ ↦ (hη4_int k₁ k₁' k₂ k₂').const_mul _]
      congr 1; refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [integral_finsetSum _ fun k₁' _ ↦ integrable_finsetSum _ fun k₂ _ ↦
        integrable_finsetSum _ fun k₂' _ ↦ (hη4_int k₁ k₁' k₂ k₂').const_mul _]
      refine Finset.sum_congr rfl fun k₁' _ ↦ ?_
      rw [integral_finsetSum _ fun k₂ _ ↦
        integrable_finsetSum _ fun k₂' _ ↦ (hη4_int k₁ k₁' k₂ k₂').const_mul _]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [integral_finsetSum _ fun k₂' _ ↦ (hη4_int k₁ k₁' k₂ k₂').const_mul _]
      refine Finset.sum_congr rfl fun k₂' _ ↦ integral_const_mul _ _
    have hEY_sq : (∫ ω, Y t ω ∂P) ^ 2 =
        (1 / (t : ℝ) ^ 2) * ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t,
          (1 / (a m₁ * a m₂)) *
            ∑ k₁ ∈ Finset.range (m₁ + 1), ∑ k₁' ∈ Finset.range (m₁ + 1),
              ∑ k₂ ∈ Finset.range (m₂ + 1), ∑ k₂' ∈ Finset.range (m₂ + 1),
                (w p m₁ k₁ * w q m₁ k₁' * w p m₂ k₂ * w q m₂ k₂') *
                  ((∫ ω, η p k₁ ω * η q k₁' ω ∂P) * (∫ ω, η p k₂ ω * η q k₂' ω ∂P)) := by
      rw [hY_mean_raw t, mul_pow, _root_.one_div_pow]
      congr 1
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
      rw [mul_mul_mul_comm, one_div_mul_one_div]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k₁' _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₂' _ ↦ by ring
    rw [hEY2, hEY_sq, ← mul_sub]
    congr 1
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun m₁ _ ↦ Finset.sum_congr rfl fun m₂ _ ↦ ?_
    congr 1
    simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
    rfl
  have hinner_le : ∀ m₁ m₂,
      ∑ k₁ ∈ Finset.range (m₁ + 1), ∑ k₁' ∈ Finset.range (m₁ + 1),
        ∑ k₂ ∈ Finset.range (m₂ + 1), ∑ k₂' ∈ Finset.range (m₂ + 1),
          (w p m₁ k₁ * w q m₁ k₁' * w p m₂ k₂ * w q m₂ k₂') * Cov k₁ k₁' k₂ k₂' ≤
      K_v * (∑ k ∈ Finset.range (min m₁ m₂ + 1),
          (scalarStepProd a lam_lo (k + 1) (m₁ + 1)) ^ 2 *
            (scalarStepProd a lam_lo (k + 1) (m₂ + 1)) ^ 2 * (a k) ^ 4) +
      2 * K_v * (∑ k ∈ Finset.range (min m₁ m₂ + 1),
          scalarStepProd a lam_lo (k + 1) (m₁ + 1) *
            scalarStepProd a lam_lo (k + 1) (m₂ + 1) * (a k) ^ 2) ^ 2 := by
    intro m₁ m₂
    let F_sub : ℕ → ℕ → ℕ → ℕ → ℝ := fun k₁ k₁' k₂ k₂' ↦
      (w p m₁ k₁ * w q m₁ k₁' * w p m₂ k₂ * w q m₂ k₂') * Cov k₁ k₁' k₂ k₂'
    have hdec := sum_four_cases_decomp m₁ m₂ F_sub fun k₁ k₁' k₂ k₂' h1 h2 h3 ↦ by
      dsimp [F_sub]; rw [hCov_zero k₁ k₁' k₂ k₂' h1 h2 h3, mul_zero]
    change _ = _ + _ + _ at hdec
    rw [hdec]
    have hsp_nn : ∀ u v, 0 ≤ scalarStepProd a lam_lo u v := fun u v ↦
      scalarStepProd_nonneg fun l _ ↦ hstep_le1 l
    have hw_bd_nn : ∀ m k, 0 ≤ C_sp * scalarStepProd a lam_lo (k + 1) (m + 1) * a k :=
      fun m k ↦ mul_nonneg (mul_nonneg hCsp_pos.le (hsp_nn _ _)) (stepSize_nonneg hC.le k)
    have hterm_nn : ∀ k, 0 ≤ scalarStepProd a lam_lo (k + 1) (m₁ + 1) *
        scalarStepProd a lam_lo (k + 1) (m₂ + 1) * (a k) ^ 2 := fun k ↦
      mul_nonneg (mul_nonneg (hsp_nn _ _) (hsp_nn _ _)) (sq_nonneg _)
    have hF_bd : ∀ k₁ k₁' k₂ k₂', |Cov k₁ k₁' k₂ k₂'| ≤ 4 * C_θ4 →
        |F_sub k₁ k₁' k₂ k₂'| ≤ K_v *
          (scalarStepProd a lam_lo (k₁ + 1) (m₁ + 1) * a k₁) *
          (scalarStepProd a lam_lo (k₁' + 1) (m₁ + 1) * a k₁') *
          (scalarStepProd a lam_lo (k₂ + 1) (m₂ + 1) * a k₂) *
          (scalarStepProd a lam_lo (k₂' + 1) (m₂ + 1) * a k₂') := by
      intro k₁ k₁' k₂ k₂' hcov
      dsimp [F_sub, K_v]; simp only [abs_mul]
      have h12 := mul_le_mul (hw_abs p m₁ k₁) (hw_abs q m₁ k₁') (abs_nonneg _) (hw_bd_nn _ _)
      have h123 := mul_le_mul h12 (hw_abs p m₂ k₂) (abs_nonneg _)
        (mul_nonneg (hw_bd_nn _ _) (hw_bd_nn _ _))
      have h1234 := mul_le_mul h123 (hw_abs q m₂ k₂') (abs_nonneg _)
        (mul_nonneg (mul_nonneg (hw_bd_nn _ _) (hw_bd_nn _ _)) (hw_bd_nn _ _))
      exact (mul_le_mul h1234 hcov (abs_nonneg _) (mul_nonneg
        (mul_nonneg (mul_nonneg (hw_bd_nn _ _) (hw_bd_nn _ _)) (hw_bd_nn _ _))
        (hw_bd_nn _ _))).trans_eq (by ring)
    have hs1 : ∑ k ∈ Finset.range (min m₁ m₂ + 1), F_sub k k k k ≤
        K_v * ∑ k ∈ Finset.range (min m₁ m₂ + 1),
          (scalarStepProd a lam_lo (k + 1) (m₁ + 1)) ^ 2 *
            (scalarStepProd a lam_lo (k + 1) (m₂ + 1)) ^ 2 * (a k) ^ 4 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun k _ ↦
        (le_abs_self _).trans ((hF_bd k k k k (hCov_c1 k)).trans_eq (by ring))
    have h23_pt : ∀ k₁ k₁', k₁ ≠ k₁' →
        |F_sub k₁ k₁' k₁ k₁'| ≤ K_v *
          (scalarStepProd a lam_lo (k₁ + 1) (m₁ + 1) *
            scalarStepProd a lam_lo (k₁ + 1) (m₂ + 1) * (a k₁) ^ 2) *
          (scalarStepProd a lam_lo (k₁' + 1) (m₁ + 1) *
            scalarStepProd a lam_lo (k₁' + 1) (m₂ + 1) * (a k₁') ^ 2) ∧
        |F_sub k₁ k₁' k₁' k₁| ≤ K_v *
          (scalarStepProd a lam_lo (k₁ + 1) (m₁ + 1) *
            scalarStepProd a lam_lo (k₁ + 1) (m₂ + 1) * (a k₁) ^ 2) *
          (scalarStepProd a lam_lo (k₁' + 1) (m₁ + 1) *
            scalarStepProd a lam_lo (k₁' + 1) (m₂ + 1) * (a k₁') ^ 2) := fun k₁ k₁' hne ↦
      ⟨(hF_bd k₁ k₁' k₁ k₁' (hCov_ne hne)).trans_eq (by ring),
        (hF_bd k₁ k₁' k₁' k₁ (hCov_ne hne)).trans_eq (by ring)⟩
    have hsq_eq : K_v * (∑ k ∈ Finset.range (min m₁ m₂ + 1),
          scalarStepProd a lam_lo (k + 1) (m₁ + 1) *
            scalarStepProd a lam_lo (k + 1) (m₂ + 1) * (a k) ^ 2) ^ 2 =
        ∑ k₁ ∈ Finset.range (min m₁ m₂ + 1), ∑ k₁' ∈ Finset.range (min m₁ m₂ + 1),
          K_v * (scalarStepProd a lam_lo (k₁ + 1) (m₁ + 1) *
              scalarStepProd a lam_lo (k₁ + 1) (m₂ + 1) * (a k₁) ^ 2) *
            (scalarStepProd a lam_lo (k₁' + 1) (m₁ + 1) *
              scalarStepProd a lam_lo (k₁' + 1) (m₂ + 1) * (a k₁') ^ 2) := by
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k₁' _ ↦ by ring
    have hs2 : ∑ k₁ ∈ Finset.range (min m₁ m₂ + 1), ∑ k₁' ∈ Finset.range (min m₁ m₂ + 1),
          (if k₁ ≠ k₁' then F_sub k₁ k₁' k₁ k₁' else 0) ≤
        K_v * (∑ k ∈ Finset.range (min m₁ m₂ + 1),
          scalarStepProd a lam_lo (k + 1) (m₁ + 1) *
            scalarStepProd a lam_lo (k + 1) (m₂ + 1) * (a k) ^ 2) ^ 2 := by
      rw [hsq_eq]
      refine Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun k₁' _ ↦ ?_
      split_ifs with hne
      · exact (le_abs_self _).trans (h23_pt k₁ k₁' hne).1
      · exact mul_nonneg (mul_nonneg (by positivity) (hterm_nn k₁)) (hterm_nn k₁')
    have hs3 : ∑ k₁ ∈ Finset.range (min m₁ m₂ + 1), ∑ k₁' ∈ Finset.range (min m₁ m₂ + 1),
          (if k₁ ≠ k₁' then F_sub k₁ k₁' k₁' k₁ else 0) ≤
        K_v * (∑ k ∈ Finset.range (min m₁ m₂ + 1),
          scalarStepProd a lam_lo (k + 1) (m₁ + 1) *
            scalarStepProd a lam_lo (k + 1) (m₂ + 1) * (a k) ^ 2) ^ 2 := by
      rw [hsq_eq]
      refine Finset.sum_le_sum fun k₁ _ ↦ Finset.sum_le_sum fun k₁' _ ↦ ?_
      split_ifs with hne
      · exact (le_abs_self _).trans (h23_pt k₁ k₁' hne).2
      · exact mul_nonneg (mul_nonneg (by positivity) (hterm_nn k₁)) (hterm_nn k₁')
    linarith
  have hvar_bd : (∫ ω, Y t ω ^ 2 ∂P) - (∫ ω, Y t ω ∂P) ^ 2 ≤
      C_var / ((t : ℝ) * a t) := by
    rw [hvar_eq]
    have h1 : (1 / (t : ℝ) ^ 2) * ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t,
          (1 / (a m₁ * a m₂)) *
            ∑ k₁ ∈ Finset.range (m₁ + 1), ∑ k₁' ∈ Finset.range (m₁ + 1),
              ∑ k₂ ∈ Finset.range (m₂ + 1), ∑ k₂' ∈ Finset.range (m₂ + 1),
                (w p m₁ k₁ * w q m₁ k₁' * w p m₂ k₂ * w q m₂ k₂') * Cov k₁ k₁' k₂ k₂' ≤
        K_v * ((1 / (t : ℝ) ^ 2) * ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t,
          (1 / (a m₁ * a m₂)) * ∑ k ∈ Finset.range (min m₁ m₂ + 1),
            (scalarStepProd a lam_lo (k + 1) (m₁ + 1)) ^ 2 *
              (scalarStepProd a lam_lo (k + 1) (m₂ + 1)) ^ 2 * (a k) ^ 4) +
        (2 * K_v) * ((1 / (t : ℝ) ^ 2) * ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t,
          (1 / (a m₁ * a m₂)) * (∑ k ∈ Finset.range (min m₁ m₂ + 1),
            scalarStepProd a lam_lo (k + 1) (m₁ + 1) *
              scalarStepProd a lam_lo (k + 1) (m₂ + 1) * (a k) ^ 2) ^ 2) := by
      have hsum_le : ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t,
            (1 / (a m₁ * a m₂)) *
              ∑ k₁ ∈ Finset.range (m₁ + 1), ∑ k₁' ∈ Finset.range (m₁ + 1),
                ∑ k₂ ∈ Finset.range (m₂ + 1), ∑ k₂' ∈ Finset.range (m₂ + 1),
                  (w p m₁ k₁ * w q m₁ k₁' * w p m₂ k₂ * w q m₂ k₂') * Cov k₁ k₁' k₂ k₂' ≤
          ∑ m₁ ∈ Finset.range t, ∑ m₂ ∈ Finset.range t,
            ((1 / (a m₁ * a m₂)) * (K_v * ∑ k ∈ Finset.range (min m₁ m₂ + 1),
                (scalarStepProd a lam_lo (k + 1) (m₁ + 1)) ^ 2 *
                  (scalarStepProd a lam_lo (k + 1) (m₂ + 1)) ^ 2 * (a k) ^ 4) +
              (1 / (a m₁ * a m₂)) * (2 * K_v * (∑ k ∈ Finset.range (min m₁ m₂ + 1),
                scalarStepProd a lam_lo (k + 1) (m₁ + 1) *
                  scalarStepProd a lam_lo (k + 1) (m₂ + 1) * (a k) ^ 2) ^ 2)) := by
        refine Finset.sum_le_sum fun m₁ _ ↦ Finset.sum_le_sum fun m₂ _ ↦ ?_
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left (hinner_le m₁ m₂)
          (one_div_nonneg.mpr (mul_nonneg (stepSize_nonneg hC.le m₁) (stepSize_nonneg hC.le m₂)))
      have hmul := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ 1 / (t : ℝ) ^ 2)
      refine hmul.trans_eq ?_
      simp_rw [Finset.sum_add_distrib, mul_add]
      congr 1
      · simp_rw [mul_left_comm (1 / (a _ * a _)) K_v, ← Finset.mul_sum]; ring
      · simp_rw [mul_left_comm (1 / (a _ * a _)) (2 * K_v), ← Finset.mul_sum]; ring
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have hφt_pos : 0 < a t := stepSize_pos hC t
    have hφt_le : a t ≤ C_φ :=
      (stepSize_antitone hC.le hφ0.le (Nat.zero_le t)).trans_eq (by simp [stepSize_def])
    have hv1_t : C_v1 / (t : ℝ) ≤ (C_v1 * C_φ) / ((t : ℝ) * a t) := by
      rw [div_le_div_iff₀ ht_pos (mul_pos ht_pos hφt_pos)]
      have := mul_le_mul_of_nonneg_left hφt_le (mul_nonneg hCv1.le ht_pos.le)
      linarith
    calc _ ≤ K_v * (C_v1 / (t : ℝ)) + (2 * K_v) * (C_v23 / ((t : ℝ) * a t)) :=
            h1.trans (add_le_add (mul_le_mul_of_nonneg_left (hv1_bd t ht) (by positivity))
              (mul_le_mul_of_nonneg_left (hv23_bd t ht) (by positivity)))
      _ ≤ K_v * ((C_v1 * C_φ) / ((t : ℝ) * a t)) + (2 * K_v) * (C_v23 / ((t : ℝ) * a t)) :=
            add_le_add (mul_le_mul_of_nonneg_left hv1_t (by positivity)) le_rfl
      _ = C_var / ((t : ℝ) * a t) := by dsimp [C_var]; ring
  have hbias_t : ((∫ ω, Y t ω ∂P) - c_pq) ^ 2 ≤ C_bias / ((t : ℝ) * a t) := by
    rw [hY_mean t]; exact hbias_bd t ht
  calc ((∫ ω, Y t ω ^ 2 ∂P) - (∫ ω, Y t ω ∂P) ^ 2) + ((∫ ω, Y t ω ∂P) - c_pq) ^ 2
      ≤ C_var / ((t : ℝ) * a t) + C_bias / ((t : ℝ) * a t) := add_le_add hvar_bd hbias_t
    _ = (C_var + C_bias) / ((t : ℝ) * a t) := by ring

end CoordinateRate

end Papers.arxiv_2604_23436
