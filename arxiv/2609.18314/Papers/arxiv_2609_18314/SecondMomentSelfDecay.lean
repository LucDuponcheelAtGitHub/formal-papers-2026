module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gaoxiang Tang, Huanran Chen, and Ziming Liu, "Beyond Quadratic Loss: The Stability Phase
Diagram of Adam", arXiv:2609.18314 (v2), https://arxiv.org/abs/2609.18314v2. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Second-Moment Self-Decay for Superquadratic Power-Law Losses

Formalization of the rescaled decay parameters and Lemma `lem:second-moment-self-decay` from
*Beyond Quadratic Loss: The Stability Phase Diagram of Adam* (`arXiv:2609.18314v2`).

For the one-dimensional superquadratic loss `L(x) = k |x|^n` (`n > 2`, `0 < β₂ < 1`), let
`g_t = k n |x_t|^{n-2} x_t`, `v_{t+1} = β₂ v_t + (1 - β₂) g_{t+1}^2` with `v₀ > 0`,
`q = β₂^{1/[2(n-2)]}`, `x_t = q^t y_t`, and `V_t = β₂^{-t} v_t`. Whenever `|y_t| ≤ M` for all `t`,
the rescaled second moment `V_t` is monotone nondecreasing (`v₀ ≤ V_t`), converges to a finite
limit `V_∞ ≥ v₀ > 0` with geometric tail bound `0 ≤ V_∞ - V_t ≤ C_V (q^2)^{t+1}`, and yields
asymptotic `O(q^{2t})` decay rates for `v_t / (V_∞ β₂^t) - 1`, `g_t^2 / v_t`, and
`v_{t+1} / (β₂ v_t) - 1`.

## Main declarations

- `Papers.arxiv_2609_18314.rescaledDecayScale`,
  `Papers.arxiv_2609_18314.powerLawRightBoundary`,
  `Papers.arxiv_2609_18314.rightBoundaryCoeff`,
  `Papers.arxiv_2609_18314.rightBoundaryCurve`,
  `Papers.arxiv_2609_18314.powerLawGrad`,
  `Papers.arxiv_2609_18314.powerLawCurvature`,
  `Papers.arxiv_2609_18314.powerLawStabilityRatio`.
- `Papers.arxiv_2609_18314.second_moment_self_decay`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.18314v2`):
- `\label{lem:second-moment-self-decay}`: `second_moment_self_decay`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18314

open Asymptotics Filter Topology

/-! ### Rescaled decay parameters and power-law boundary functions -/

/-- Rescaled coordinate decay factor `q = β₂ ^ (1 / (2 * (n - 2)))` for `L(x) = k |x|^n`. -/
noncomputable def rescaledDecayScale (β₂ n : ℝ) : ℝ :=
  β₂ ^ (1 / (2 * (n - 2)))

/-- Definitional unfolding of `Papers.arxiv_2609_18314.rescaledDecayScale`. -/
theorem rescaledDecayScale_def (β₂ n : ℝ) :
    rescaledDecayScale β₂ n = β₂ ^ (1 / (2 * (n - 2))) := by rfl

/-- Right phase-boundary parameter `b = β₁ * β₂ ^ (-(n / (2 * (n - 2))))`. -/
noncomputable def powerLawRightBoundary (β₁ β₂ n : ℝ) : ℝ :=
  β₁ * β₂ ^ (-(n / (2 * (n - 2))))

/-- Definitional unfolding of `Papers.arxiv_2609_18314.powerLawRightBoundary`. -/
theorem powerLawRightBoundary_def (β₁ β₂ n : ℝ) :
    powerLawRightBoundary β₁ β₂ n = β₁ * β₂ ^ (-(n / (2 * (n - 2)))) := by rfl

/-- Leading small-`δ` right-boundary slope `C_R(n) = 2 * (n - 2) / n`. -/
noncomputable def rightBoundaryCoeff (n : ℝ) : ℝ :=
  2 * (n - 2) / n

/-- Definitional unfolding of `Papers.arxiv_2609_18314.rightBoundaryCoeff`. -/
theorem rightBoundaryCoeff_def (n : ℝ) :
    rightBoundaryCoeff n = 2 * (n - 2) / n := by rfl

/-- Exact right phase-boundary curve `γ_R(δ, n) = 1 - (1 - δ) ^ (2 * (n - 2) / n)` in memory-gap
coordinates `(δ, γ) = (1 - β₁, 1 - β₂)`. -/
noncomputable def rightBoundaryCurve (δ n : ℝ) : ℝ :=
  1 - (1 - δ) ^ (2 * (n - 2) / n)

/-- Definitional unfolding of `Papers.arxiv_2609_18314.rightBoundaryCurve`. -/
theorem rightBoundaryCurve_def (δ n : ℝ) :
    rightBoundaryCurve δ n = 1 - (1 - δ) ^ (2 * (n - 2) / n) := by rfl

/-- Gradient `g(x) = k * n * |x| ^ (n - 2) * x` of the symmetric power-law loss `L(x) = k |x|^n`. -/
noncomputable def powerLawGrad (k n x : ℝ) : ℝ :=
  k * n * |x| ^ (n - 2) * x

/-- Definitional unfolding of `Papers.arxiv_2609_18314.powerLawGrad`. -/
theorem powerLawGrad_def (k n x : ℝ) :
    powerLawGrad k n x = k * n * |x| ^ (n - 2) * x := by rfl

/-- Second derivative `L''(x) = k * n * (n - 1) * |x| ^ (n - 2)` of `L(x) = k |x|^n` (`n > 2`). -/
noncomputable def powerLawCurvature (k n x : ℝ) : ℝ :=
  k * n * (n - 1) * |x| ^ (n - 2)

/-- Definitional unfolding of `Papers.arxiv_2609_18314.powerLawCurvature`. -/
theorem powerLawCurvature_def (k n x : ℝ) :
    powerLawCurvature k n x = k * n * (n - 1) * |x| ^ (n - 2) := by rfl

/-- Late-training EoS stability ratio `S = η_eff / η_crit` (with `ε = 0` and no bias correction)
for `L(x) = k |x|^n`. -/
noncomputable def powerLawStabilityRatio (β₁ k n η v x : ℝ) : ℝ :=
  (1 - β₁) * powerLawCurvature k n x * η / (2 * (1 + β₁) * Real.sqrt v)

/-- Definitional unfolding of `Papers.arxiv_2609_18314.powerLawStabilityRatio`. -/
theorem powerLawStabilityRatio_def (β₁ k n η v x : ℝ) :
    powerLawStabilityRatio β₁ k n η v x =
      (1 - β₁) * powerLawCurvature k n x * η / (2 * (1 + β₁) * Real.sqrt v) := by rfl

/-! ### Elementary `rpow` identities -/

/-- Strict positivity of `q = β₂ ^ (1 / (2 * (n - 2)))` for `0 < β₂`. -/
theorem rescaledDecayScale_pos {β₂ : ℝ} (hβ2 : 0 < β₂) (n : ℝ) :
    0 < rescaledDecayScale β₂ n :=
  Real.rpow_pos_of_pos hβ2 _

/-- Strict upper bound `q < 1` for `0 < β₂ < 1` and `2 < n`. -/
theorem rescaledDecayScale_lt_one {β₂ n : ℝ} (hβ2_0 : 0 < β₂) (hβ2_1 : β₂ < 1) (hn : 2 < n) :
    rescaledDecayScale β₂ n < 1 :=
  Real.rpow_lt_one hβ2_0.le hβ2_1 (by positivity)

private lemma rescaledDecayScale_rpow_eq {β₂ n : ℝ} (hβ2 : 0 < β₂) (hn : n ≠ 2) (p : ℝ) :
    (rescaledDecayScale β₂ n) ^ p = β₂ ^ (p / (2 * (n - 2))) := by
  rw [rescaledDecayScale_def, ← Real.rpow_mul hβ2.le]
  congr 1
  have hne : n - 2 ≠ 0 := sub_ne_zero.mpr hn
  field_simp [hne]

/-- Exact identity `q ^ (2 * (n - 2)) = β₂` for `0 < β₂` and `n ≠ 2`. -/
theorem rescaledDecayScale_pow_two_sub {β₂ n : ℝ} (hβ2 : 0 < β₂) (hn : n ≠ 2) :
    (rescaledDecayScale β₂ n) ^ (2 * (n - 2)) = β₂ := by
  rw [rescaledDecayScale_rpow_eq hβ2 hn]
  have hne : 2 * (n - 2) ≠ 0 := mul_ne_zero two_ne_zero (sub_ne_zero.mpr hn)
  rw [div_self hne, Real.rpow_one]

/-- Exact identity `q ^ (n - 2) = β₂ ^ (1 / 2)` for `0 < β₂` and `n ≠ 2`. -/
theorem rescaledDecayScale_pow_sub_two {β₂ n : ℝ} (hβ2 : 0 < β₂) (hn : n ≠ 2) :
    (rescaledDecayScale β₂ n) ^ (n - 2) = β₂ ^ (1 / 2 : ℝ) := by
  rw [rescaledDecayScale_rpow_eq hβ2 hn]
  congr 1
  have hne : n - 2 ≠ 0 := sub_ne_zero.mpr hn
  field_simp [hne]

/-- Exact identity `q ^ (2 * (n - 1)) = β₂ * q ^ 2` for `0 < β₂` and `n ≠ 2`. -/
theorem rescaledDecayScale_pow_two_sub_one {β₂ n : ℝ} (hβ2 : 0 < β₂) (hn : n ≠ 2) :
    (rescaledDecayScale β₂ n) ^ (2 * (n - 1)) = β₂ * (rescaledDecayScale β₂ n) ^ 2 := by
  have hq := rescaledDecayScale_pos hβ2 n
  have hexp : (2 * (n - 1) : ℝ) = 2 * (n - 2) + (2 : ℕ) := by norm_num; ring
  rw [hexp, Real.rpow_add hq, rescaledDecayScale_pow_two_sub hβ2 hn, Real.rpow_natCast]

private lemma powerLawGrad_sq_eq {k n x : ℝ} (hn : 2 < n) :
    (powerLawGrad k n x) ^ 2 = (k * n) ^ 2 * |x| ^ (2 * (n - 1)) := by
  rw [powerLawGrad_def]
  by_cases hx : x = 0
  · subst hx
    have h1 : n - 2 ≠ 0 := by linarith
    have h2 : 2 * (n - 1) ≠ 0 := by linarith
    simp [Real.zero_rpow h1, Real.zero_rpow h2]
  · have habs : 0 < |x| := abs_pos.mpr hx
    have hsq : |x| ^ (n - 2) * |x| ^ (n - 2) = |x| ^ (2 * (n - 2)) := by
      rw [← Real.rpow_add habs]
      congr 1
      ring
    have hx2 : x ^ 2 = |x| ^ (2 : ℝ) := by
      rw [← sq_abs]
      exact (Real.rpow_natCast |x| 2).symm
    have hcomb : |x| ^ (2 * (n - 2)) * |x| ^ (2 : ℝ) = |x| ^ (2 * (n - 1)) := by
      rw [← Real.rpow_add habs]
      congr 1
      ring
    calc (k * n * |x| ^ (n - 2) * x) ^ 2
        = (k * n) ^ 2 * (|x| ^ (n - 2) * |x| ^ (n - 2)) * x ^ 2 := by ring
      _ = (k * n) ^ 2 * |x| ^ (2 * (n - 2)) * |x| ^ (2 : ℝ) := by rw [hsq, hx2]
      _ = (k * n) ^ 2 * (|x| ^ (2 * (n - 2)) * |x| ^ (2 : ℝ)) := by ring
      _ = (k * n) ^ 2 * |x| ^ (2 * (n - 1)) := by rw [hcomb]

/-! ### Second-moment self-decay -/

/-- **Second-Moment Self-Decay**:
Let `g_t = k n |x_t|^{n-2} x_t`, `v_{t+1} = β₂ v_t + (1 - β₂) g_{t+1}^2`, `v₀ > 0`,
`q = β₂^{1/[2(n-2)]}`, `x_t = q^t y_t`, and `V_t = β₂^{-t} v_t`. Whenever `|y_t| ≤ M` for all `t`,
`V_t` is monotone nondecreasing with `v₀ ≤ V_t`, converges to a finite limit `V_∞ ≥ v₀ > 0` with
geometric tail bound `0 ≤ V_∞ - V_t ≤ C_V (q^2)^{t+1}`, and satisfies
`v_t = V_∞ β₂^t [1 + O(q^{2t})]`, `g_t^2 / v_t = O(q^{2t})`, and
`v_{t+1} / (β₂ v_t) = 1 + O(q^{2t})`. -/
theorem second_moment_self_decay
    (β₂ k n v₀ M : ℝ) (x v : ℕ → ℝ)
    (hβ2_0 : 0 < β₂) (hβ2_1 : β₂ < 1) (hn : 2 < n) (hv0 : 0 < v₀)
    (hv_init : v 0 = v₀)
    (hv_rec : ∀ t : ℕ, v (t + 1) = β₂ * v t + (1 - β₂) * (powerLawGrad k n (x (t + 1))) ^ 2)
    (hy_bound : ∀ t : ℕ, |x t / (rescaledDecayScale β₂ n) ^ t| ≤ M) :
    let q := rescaledDecayScale β₂ n
    let V : ℕ → ℝ := fun t ↦ β₂⁻¹ ^ t * v t
    let C_tail : ℝ := (1 - β₂) * (k * n) ^ 2 * |M| ^ (2 * (n - 1)) / (1 - q ^ 2)
    Monotone V ∧
    (∀ t : ℕ, v₀ ≤ V t) ∧
    ∃ V_inf : ℝ,
      v₀ ≤ V_inf ∧
      0 < V_inf ∧
      Tendsto V atTop (𝓝 V_inf) ∧
      (∀ t : ℕ, 0 ≤ V_inf - V t ∧ V_inf - V t ≤ C_tail * (q ^ 2) ^ (t + 1)) ∧
      ((fun t : ℕ ↦ v t / (V_inf * β₂ ^ t) - 1) =O[atTop] (fun t : ℕ ↦ (q ^ 2) ^ t)) ∧
      ((fun t : ℕ ↦ (powerLawGrad k n (x t)) ^ 2 / v t) =O[atTop] (fun t : ℕ ↦ (q ^ 2) ^ t)) ∧
      ((fun t : ℕ ↦ v (t + 1) / (β₂ * v t) - 1) =O[atTop] (fun t : ℕ ↦ (q ^ 2) ^ t)) ∧
      (∀ t : ℕ, 0 ≤ (powerLawGrad k n (x t)) ^ 2 / v t ∧
        (powerLawGrad k n (x t)) ^ 2 / v t ≤
          ((k * n) ^ 2 * |M| ^ (2 * (n - 1)) / v₀) * (q ^ 2) ^ t) ∧
      (∀ t : ℕ, 0 ≤ v (t + 1) / (β₂ * v t) - 1 ∧
        v (t + 1) / (β₂ * v t) - 1 ≤
          ((1 - β₂) * (k * n) ^ 2 * |M| ^ (2 * (n - 1)) / v₀) * (q ^ 2) ^ (t + 1)) := by
  intro q V C_tail
  have hq_pos : 0 < q := rescaledDecayScale_pos hβ2_0 n
  have hq_lt : q < 1 := rescaledDecayScale_lt_one hβ2_0 hβ2_1 hn
  have hq2_nn : 0 ≤ q ^ 2 := sq_nonneg q
  have hq2_lt : q ^ 2 < 1 := by nlinarith
  have h1q2_pos : 0 < 1 - q ^ 2 := sub_pos.mpr hq2_lt
  have h1β2_pos : 0 < 1 - β₂ := sub_pos.mpr hβ2_1
  have hM_nn : 0 ≤ |M| := abs_nonneg M
  let y : ℕ → ℝ := fun t ↦ x t / q ^ t
  have hx_eq : ∀ t : ℕ, x t = q ^ t * y t := fun t ↦ by
    dsimp [y]
    have hqt : q ^ t ≠ 0 := (pow_pos hq_pos t).ne'
    field_simp [hqt]
  have hy_abs : ∀ t : ℕ, |y t| ≤ |M| := fun t ↦ (hy_bound t).trans (le_abs_self M)
  have hgrad_sq : ∀ t : ℕ,
      (powerLawGrad k n (x t)) ^ 2 = (k * n) ^ 2 * β₂ ^ t * (q ^ 2) ^ t * |y t| ^ (2 * (n - 1)) :=
    fun t ↦ by
      rw [powerLawGrad_sq_eq hn, hx_eq t, abs_mul, abs_of_pos (pow_pos hq_pos t),
        Real.mul_rpow (pow_nonneg hq_pos.le t) (abs_nonneg (y t))]
      have hpow_q : (q ^ t) ^ (2 * (n - 1)) = β₂ ^ t * (q ^ 2) ^ t := by
        rw [← Real.rpow_natCast q t, ← Real.rpow_mul hq_pos.le, mul_comm (t : ℝ),
          Real.rpow_mul hq_pos.le, rescaledDecayScale_pow_two_sub_one hβ2_0 hn.ne',
          Real.mul_rpow hβ2_0.le (sq_nonneg q), Real.rpow_natCast, Real.rpow_natCast]
      rw [hpow_q]
      ring
  have hV_diff : ∀ t : ℕ,
      V (t + 1) - V t = (1 - β₂) * (k * n) ^ 2 * (q ^ 2) ^ (t + 1) * |y (t + 1)| ^ (2 * (n - 1)) :=
    fun t ↦ by
      dsimp [V]
      rw [hv_rec t, hgrad_sq (t + 1), pow_succ']
      have hinv : β₂⁻¹ * β₂ = 1 := inv_mul_cancel₀ hβ2_0.ne'
      have hinvt : β₂⁻¹ ^ t * β₂ ^ t = 1 := by
        rw [← mul_pow, hinv, one_pow]
      calc (β₂⁻¹ * β₂⁻¹ ^ t) * (β₂ * v t +
            (1 - β₂) * ((k * n) ^ 2 * (β₂ ^ t * β₂) * (q ^ 2) ^ (t + 1) *
              |y (t + 1)| ^ (2 * (n - 1)))) - β₂⁻¹ ^ t * v t
          = (β₂⁻¹ * β₂) * (β₂⁻¹ ^ t * v t) +
              (1 - β₂) * (k * n) ^ 2 * ((β₂⁻¹ * β₂) * (β₂⁻¹ ^ t * β₂ ^ t)) *
                (q ^ 2) ^ (t + 1) * |y (t + 1)| ^ (2 * (n - 1)) - β₂⁻¹ ^ t * v t := by ring
        _ = (1 - β₂) * (k * n) ^ 2 * (q ^ 2) ^ (t + 1) * |y (t + 1)| ^ (2 * (n - 1)) := by
            rw [hinv, hinvt]; ring
  have hV_diff_nn : ∀ t : ℕ, 0 ≤ V (t + 1) - V t := fun t ↦ by
    rw [hV_diff t]
    exact mul_nonneg (mul_nonneg (mul_nonneg h1β2_pos.le (sq_nonneg _)) (pow_nonneg hq2_nn _))
      (Real.rpow_nonneg (abs_nonneg _) _)
  have hV_mono : Monotone V := monotone_nat_of_le_succ fun t ↦ sub_nonneg.mp (hV_diff_nn t)
  have hV0 : V 0 = v₀ := by simp [V, hv_init]
  have hV_ge : ∀ t : ℕ, v₀ ≤ V t := fun t ↦ hV0 ▸ hV_mono (Nat.zero_le t)
  have hV_pos : ∀ t : ℕ, 0 < V t := fun t ↦ hv0.trans_le (hV_ge t)
  have hv_pos : ∀ t : ℕ, 0 < v t := fun t ↦ by
    have hvt : v t = β₂ ^ t * V t := by
      dsimp [V]
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hβ2_0.ne', one_pow, one_mul]
    rw [hvt]
    exact mul_pos (pow_pos hβ2_0 t) (hV_pos t)
  have hdiff_bound : ∀ t : ℕ,
      V (t + 1) - V t ≤ (1 - β₂) * (k * n) ^ 2 * |M| ^ (2 * (n - 1)) * (q ^ 2) ^ (t + 1) := by
    intro t
    rw [hV_diff t]
    have hrpow : |y (t + 1)| ^ (2 * (n - 1)) ≤ |M| ^ (2 * (n - 1)) :=
      Real.rpow_le_rpow (abs_nonneg _) (hy_abs (t + 1)) (by linarith)
    have hcoeff_nn : 0 ≤ (1 - β₂) * (k * n) ^ 2 * (q ^ 2) ^ (t + 1) :=
      mul_nonneg (mul_nonneg h1β2_pos.le (sq_nonneg _)) (pow_nonneg hq2_nn _)
    calc (1 - β₂) * (k * n) ^ 2 * (q ^ 2) ^ (t + 1) * |y (t + 1)| ^ (2 * (n - 1))
        ≤ (1 - β₂) * (k * n) ^ 2 * (q ^ 2) ^ (t + 1) * |M| ^ (2 * (n - 1)) :=
          mul_le_mul_of_nonneg_left hrpow hcoeff_nn
      _ = (1 - β₂) * (k * n) ^ 2 * |M| ^ (2 * (n - 1)) * (q ^ 2) ^ (t + 1) := by ring
  let d : ℕ → ℝ := fun t ↦ V (t + 1) - V t
  have hd_sum : Summable d := by
    refine Summable.of_nonneg_of_le hV_diff_nn hdiff_bound ?_
    exact (summable_geometric_of_lt_one hq2_nn hq2_lt).comp_injective Nat.succ_injective
      |>.mul_left _
  have hV_tele : ∀ t : ℕ, V t = v₀ + ∑ s ∈ Finset.range t, d s := by
    intro t
    induction t with
    | zero => simp [hV0]
    | succ t ih => rw [Finset.sum_range_succ, ← add_assoc, ← ih]; dsimp [d]; ring
  let V_inf : ℝ := v₀ + ∑' s : ℕ, d s
  have hV_tendsto : Tendsto V atTop (𝓝 V_inf) := by
    have hsum_tend := hd_sum.hasSum.tendsto_sum_nat
    exact (tendsto_const_nhds.add hsum_tend).congr fun t ↦ (hV_tele t).symm
  have hVinf_ge : v₀ ≤ V_inf :=
    le_add_of_nonneg_right (tsum_nonneg hV_diff_nn)
  have hVinf_pos : 0 < V_inf := hv0.trans_le hVinf_ge
  have htail_eq : ∀ t : ℕ, V_inf - V t = ∑' s : ℕ, d (t + s) := by
    intro t
    have hsplit := (hd_sum.sum_add_tsum_nat_add t).symm
    simp_rw [add_comm _ t] at hsplit
    rw [hV_tele t]
    dsimp [V_inf]
    linarith
  have htail_bound : ∀ t : ℕ, 0 ≤ V_inf - V t ∧ V_inf - V t ≤ C_tail * (q ^ 2) ^ (t + 1) := by
    intro t
    refine ⟨sub_nonneg.mpr (hV_mono.ge_of_tendsto hV_tendsto t), ?_⟩
    rw [htail_eq t]
    have hshift_sum : Summable (fun s : ℕ ↦ d (t + s)) :=
      hd_sum.comp_injective (add_right_injective t)
    have hgeom : Summable (fun s : ℕ ↦
        ((1 - β₂) * (k * n) ^ 2 * |M| ^ (2 * (n - 1)) * (q ^ 2) ^ (t + 1)) * (q ^ 2) ^ s) :=
      (summable_geometric_of_lt_one hq2_nn hq2_lt).mul_left _
    have hle_term : ∀ s : ℕ, d (t + s) ≤
        ((1 - β₂) * (k * n) ^ 2 * |M| ^ (2 * (n - 1)) * (q ^ 2) ^ (t + 1)) * (q ^ 2) ^ s := by
      intro s
      have hb := hdiff_bound (t + s)
      have hexp : (q ^ 2) ^ (t + s + 1) = (q ^ 2) ^ (t + 1) * (q ^ 2) ^ s := by
        rw [show t + s + 1 = (t + 1) + s by omega, pow_add]
      rw [hexp] at hb
      linarith
    calc ∑' s : ℕ, d (t + s)
        ≤ ∑' s : ℕ, ((1 - β₂) * (k * n) ^ 2 * |M| ^ (2 * (n - 1)) *
            (q ^ 2) ^ (t + 1)) * (q ^ 2) ^ s :=
          hshift_sum.tsum_le_tsum hle_term hgeom
      _ = ((1 - β₂) * (k * n) ^ 2 * |M| ^ (2 * (n - 1)) * (q ^ 2) ^ (t + 1)) *
            (1 - q ^ 2)⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one hq2_nn hq2_lt]
      _ = C_tail * (q ^ 2) ^ (t + 1) := by
          dsimp [C_tail]; ring
  have hratio_g : ∀ t : ℕ,
      0 ≤ (powerLawGrad k n (x t)) ^ 2 / v t ∧
        (powerLawGrad k n (x t)) ^ 2 / v t ≤
          ((k * n) ^ 2 * |M| ^ (2 * (n - 1)) / v₀) * (q ^ 2) ^ t := by
    intro t
    refine ⟨div_nonneg (sq_nonneg _) (hv_pos t).le, ?_⟩
    have hvt : v t = β₂ ^ t * V t := by
      dsimp [V]
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hβ2_0.ne', one_pow, one_mul]
    rw [hgrad_sq t, hvt]
    have hβt_ne : β₂ ^ t ≠ 0 := (pow_pos hβ2_0 t).ne'
    have hdiv_eq : (k * n) ^ 2 * β₂ ^ t * (q ^ 2) ^ t * |y t| ^ (2 * (n - 1)) / (β₂ ^ t * V t) =
        ((k * n) ^ 2 * |y t| ^ (2 * (n - 1)) / V t) * (q ^ 2) ^ t := by
      field_simp [hβt_ne]
    rw [hdiv_eq]
    have hrpow : |y t| ^ (2 * (n - 1)) ≤ |M| ^ (2 * (n - 1)) :=
      Real.rpow_le_rpow (abs_nonneg _) (hy_abs t) (by linarith)
    have hnum : (k * n) ^ 2 * |y t| ^ (2 * (n - 1)) ≤ (k * n) ^ 2 * |M| ^ (2 * (n - 1)) :=
      mul_le_mul_of_nonneg_left hrpow (sq_nonneg _)
    have hquot : (k * n) ^ 2 * |y t| ^ (2 * (n - 1)) / V t ≤
        (k * n) ^ 2 * |M| ^ (2 * (n - 1)) / v₀ :=
      div_le_div₀ (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg hM_nn _)) hnum hv0 (hV_ge t)
    exact mul_le_mul_of_nonneg_right hquot (pow_nonneg hq2_nn t)
  have hratio_v : ∀ t : ℕ,
      0 ≤ v (t + 1) / (β₂ * v t) - 1 ∧
        v (t + 1) / (β₂ * v t) - 1 ≤
          ((1 - β₂) * (k * n) ^ 2 * |M| ^ (2 * (n - 1)) / v₀) * (q ^ 2) ^ (t + 1) := by
    intro t
    have hvt : v t = β₂ ^ t * V t := by
      dsimp [V]
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hβ2_0.ne', one_pow, one_mul]
    have hvt1 : v (t + 1) = β₂ ^ (t + 1) * V (t + 1) := by
      dsimp [V]
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hβ2_0.ne', one_pow, one_mul]
    have hquot_eq : v (t + 1) / (β₂ * v t) - 1 = (V (t + 1) - V t) / V t := by
      rw [hvt, hvt1, pow_succ']
      have hne1 : β₂ ^ t ≠ 0 := (pow_pos hβ2_0 t).ne'
      have hne2 : V t ≠ 0 := (hV_pos t).ne'
      field_simp [hβ2_0.ne', hne1, hne2]
    rw [hquot_eq]
    refine ⟨div_nonneg (hV_diff_nn t) (hV_pos t).le, ?_⟩
    have hdiv_le : (V (t + 1) - V t) / V t ≤
        ((1 - β₂) * (k * n) ^ 2 * |M| ^ (2 * (n - 1)) * (q ^ 2) ^ (t + 1)) / v₀ :=
      div_le_div₀ (by positivity) (hdiff_bound t) hv0 (hV_ge t)
    exact hdiv_le.trans_eq (by ring)
  have hO1 : (fun t : ℕ ↦ v t / (V_inf * β₂ ^ t) - 1) =O[atTop] (fun t : ℕ ↦ (q ^ 2) ^ t) := by
    refine IsBigO.of_bound (C_tail * q ^ 2 / V_inf) (Eventually.of_forall fun t ↦ ?_)
    have hvt : v t = β₂ ^ t * V t := by
      dsimp [V]
      rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hβ2_0.ne', one_pow, one_mul]
    have hsub : v t / (V_inf * β₂ ^ t) - 1 = -(V_inf - V t) / V_inf := by
      rw [hvt]
      have hne : β₂ ^ t ≠ 0 := (pow_pos hβ2_0 t).ne'
      field_simp [hVinf_pos.ne', hne]
      ring
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hq2_nn t), hsub,
      abs_div, abs_neg, abs_of_pos hVinf_pos, abs_of_nonneg (htail_bound t).1]
    have ht := (htail_bound t).2
    rw [pow_succ (q ^ 2)] at ht
    calc (V_inf - V t) / V_inf
        ≤ (C_tail * ((q ^ 2) ^ t * q ^ 2)) / V_inf :=
          div_le_div_of_nonneg_right ht hVinf_pos.le
      _ = (C_tail * q ^ 2 / V_inf) * (q ^ 2) ^ t := by ring
  have hO2 : (fun t : ℕ ↦ (powerLawGrad k n (x t)) ^ 2 / v t) =O[atTop]
      (fun t : ℕ ↦ (q ^ 2) ^ t) := by
    refine IsBigO.of_bound ((k * n) ^ 2 * |M| ^ (2 * (n - 1)) / v₀)
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hratio_g t).1,
      abs_of_nonneg (pow_nonneg hq2_nn t)]
    exact (hratio_g t).2
  have hO3 : (fun t : ℕ ↦ v (t + 1) / (β₂ * v t) - 1) =O[atTop] (fun t : ℕ ↦ (q ^ 2) ^ t) := by
    refine IsBigO.of_bound ((1 - β₂) * (k * n) ^ 2 * |M| ^ (2 * (n - 1)) / v₀ * q ^ 2)
      (Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hratio_v t).1,
      abs_of_nonneg (pow_nonneg hq2_nn t)]
    have ht := (hratio_v t).2
    rw [pow_succ (q ^ 2)] at ht
    linarith
  exact ⟨hV_mono, hV_ge, V_inf, hVinf_ge, hVinf_pos, hV_tendsto, htail_bound, hO1, hO2, hO3,
    hratio_g, hratio_v⟩

end Papers.arxiv_2609_18314
