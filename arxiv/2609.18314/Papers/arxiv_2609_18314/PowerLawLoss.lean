module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Gaoxiang Tang, Huanran Chen, and Ziming Liu, "Beyond Quadratic Loss: The Stability Phase
Diagram of Adam", arXiv:2609.18314 (v2), https://arxiv.org/abs/2609.18314v2. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2609_18314.OneDimStability
public import Papers.arxiv_2609_18314.SecondMomentSelfDecay

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Symmetric Power-Law Loss Calculus and One-Dimensional EoS Stability Bridge

Formalization of the symmetric superquadratic power-law loss `L(x) = k |x|^n` (`powerLawLoss`),
its everywhere Fréchet/scalar first derivative `deriv (powerLawLoss k n) x = powerLawGrad k n x`
for `1 < n` and second derivative `iteratedDeriv 2 (powerLawLoss k n) x = powerLawCurvature k n x`
for `2 < n` (including at the origin `x = 0`), and the exact bridge between
`powerLawStabilityRatio` and the one-dimensional effective-to-critical learning-rate ratio
`etaEff / etaCrit` from `OneDimStability` in *Beyond Quadratic Loss: The Stability Phase Diagram
of Adam* (`arXiv:2609.18314v2`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2609_18314.powerLawLoss`
- `Papers.arxiv_2609_18314.hasDerivAt_powerLawLoss`,
  `Papers.arxiv_2609_18314.deriv_powerLawLoss_eq`
- `Papers.arxiv_2609_18314.hasDerivAt_powerLawGrad`,
  `Papers.arxiv_2609_18314.deriv_powerLawGrad_eq`,
  `Papers.arxiv_2609_18314.iteratedDeriv_two_powerLawLoss_eq`
- `Papers.arxiv_2609_18314.powerLawStabilityRatio_eq_etaEff_div_etaCrit`,
  `Papers.arxiv_2609_18314.powerLawStabilityRatio_lt_one_iff`,
  `Papers.arxiv_2609_18314.powerLawStabilityRatio_gt_one_iff`

## Source correspondence

Anchored to `main.tex` (`arXiv:2609.18314v2`):
- `\label{cor:adam-stability-1d}`, and
  `\label{proof:right-boundary}`: calculus of `L(x) = k |x|^n` (`g(x) = L'(x)`, `λ(x) = L''(x)`)
  and equivalence between `S_t = η_{eff, t} / η_{crit, t} < 1` and `etaEff < etaCrit`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18314

open Filter Topology

/-- Symmetric power-law model loss `L(x) = k * |x| ^ n` on `ℝ`. -/
noncomputable def powerLawLoss (k n x : ℝ) : ℝ :=
  k * |x| ^ n

/-- Definitional unfolding of `Papers.arxiv_2609_18314.powerLawLoss`. -/
theorem powerLawLoss_def (k n x : ℝ) :
    powerLawLoss k n x = k * |x| ^ n := by rfl

/-- Everywhere differentiability of `powerLawLoss k n` for `1 < n`, with derivative
`powerLawGrad k n x = k * n * |x| ^ (n - 2) * x` (including at `x = 0`). -/
theorem hasDerivAt_powerLawLoss {k n : ℝ} (hn : 1 < n) (x : ℝ) :
    HasDerivAt (powerLawLoss k n) (powerLawGrad k n x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hnx : 0 < -x := neg_pos.mpr hx
    have hpow : HasDerivAt (fun y : ℝ ↦ k * (-y) ^ n)
        (k * (n * (-x) ^ (n - 1) * (-1))) x := by
      have h1 := (Real.hasDerivAt_rpow_const (x := -x) (p := n) (Or.inl hnx.ne')).comp x
        (hasDerivAt_id x).neg
      exact (h1.const_mul k).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hev : (fun y : ℝ ↦ k * (-y) ^ n) =ᶠ[𝓝 x] powerLawLoss k n := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      rw [powerLawLoss_def, abs_of_neg hy]
    have hval : k * (n * (-x) ^ (n - 1) * (-1)) = powerLawGrad k n x := by
      have hexp : (-x) ^ (n - 1) = (-x) ^ (n - 2) * (-x) := by
        rw [show n - 1 = (n - 2) + 1 by ring, Real.rpow_add hnx, Real.rpow_one]
      rw [powerLawGrad_def, abs_of_neg hx, hexp]
      ring
    exact hval ▸ hpow.congr_of_eventuallyEq hev.symm
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hg0 : powerLawGrad k n 0 = 0 := by rw [powerLawGrad_def]; ring
    have hl0 : powerLawLoss k n 0 = 0 := by
      rw [powerLawLoss_def, abs_zero, Real.zero_rpow (by linarith), mul_zero]
    rw [hg0, tendsto_zero_iff_norm_tendsto_zero]
    have hcont : Continuous (fun t : ℝ ↦ |k| * |t| ^ (n - 1)) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
    have htend0 : Tendsto (fun t : ℝ ↦ |k| * |t| ^ (n - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : n - 1 ≠ 0)] using hcont.tendsto 0
    refine (tendsto_nhdsWithin_of_tendsto_nhds htend0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htabs : 0 < |t| := abs_pos.mpr ht
    have hexp : |t| ^ n = |t| ^ (n - 1) * |t| := by
      conv_lhs => rw [show n = (n - 1) + 1 by ring]
      rw [Real.rpow_add htabs, Real.rpow_one]
    change |k| * |t| ^ (n - 1) = ‖t⁻¹ • (powerLawLoss k n (0 + t) - powerLawLoss k n 0)‖
    rw [zero_add, hl0, sub_zero, smul_eq_mul, powerLawLoss_def, Real.norm_eq_abs, abs_mul,
      abs_inv, abs_mul, abs_of_pos (Real.rpow_pos_of_pos htabs n), hexp]
    field_simp [htabs.ne']
  · have hpow : HasDerivAt (fun y : ℝ ↦ k * y ^ n) (k * (n * x ^ (n - 1))) x :=
      (Real.hasDerivAt_rpow_const (x := x) (p := n) (Or.inl hx.ne')).const_mul k
    have hev : (fun y : ℝ ↦ k * y ^ n) =ᶠ[𝓝 x] powerLawLoss k n := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      rw [powerLawLoss_def, abs_of_pos hy]
    have hval : k * (n * x ^ (n - 1)) = powerLawGrad k n x := by
      have hexp : x ^ (n - 1) = x ^ (n - 2) * x := by
        rw [show n - 1 = (n - 2) + 1 by ring, Real.rpow_add hx, Real.rpow_one]
      rw [powerLawGrad_def, abs_of_pos hx, hexp]
      ring
    exact hval ▸ hpow.congr_of_eventuallyEq hev.symm

/-- First derivative formula `deriv (powerLawLoss k n) x = powerLawGrad k n x` for `1 < n`. -/
theorem deriv_powerLawLoss_eq {k n : ℝ} (hn : 1 < n) (x : ℝ) :
    deriv (powerLawLoss k n) x = powerLawGrad k n x :=
  (hasDerivAt_powerLawLoss hn x).deriv

/-- Everywhere differentiability of `powerLawGrad k n` for `2 < n`, with derivative
`powerLawCurvature k n x = k * n * (n - 1) * |x| ^ (n - 2)` (including at `x = 0`). -/
theorem hasDerivAt_powerLawGrad {k n : ℝ} (hn : 2 < n) (x : ℝ) :
    HasDerivAt (powerLawGrad k n) (powerLawCurvature k n x) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · have hnx : 0 < -x := neg_pos.mpr hx
    have hpow : HasDerivAt (fun y : ℝ ↦ -(k * n) * (-y) ^ (n - 1))
        (-(k * n) * ((n - 1) * (-x) ^ (n - 1 - 1) * (-1))) x := by
      have h1 := (Real.hasDerivAt_rpow_const (x := -x) (p := n - 1) (Or.inl hnx.ne')).comp x
        (hasDerivAt_id x).neg
      exact (h1.const_mul (-(k * n))).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)
    have hev : (fun y : ℝ ↦ -(k * n) * (-y) ^ (n - 1)) =ᶠ[𝓝 x] powerLawGrad k n := by
      filter_upwards [Iio_mem_nhds hx] with y hy
      have hny : 0 < -y := neg_pos.mpr hy
      have hexp : (-y) ^ (n - 1) = (-y) ^ (n - 2) * (-y) := by
        rw [show n - 1 = (n - 2) + 1 by ring, Real.rpow_add hny, Real.rpow_one]
      rw [powerLawGrad_def, abs_of_neg hy, hexp]
      ring
    have hval : -(k * n) * ((n - 1) * (-x) ^ (n - 1 - 1) * (-1)) = powerLawCurvature k n x := by
      rw [powerLawCurvature_def, abs_of_neg hx, show n - 1 - 1 = n - 2 by ring]
      ring
    exact hval ▸ hpow.congr_of_eventuallyEq hev.symm
  · rw [hasDerivAt_iff_tendsto_slope_zero]
    have hc0 : powerLawCurvature k n 0 = 0 := by
      rw [powerLawCurvature_def, abs_zero, Real.zero_rpow (by linarith), mul_zero]
    have hg0 : powerLawGrad k n 0 = 0 := by rw [powerLawGrad_def]; ring
    rw [hc0]
    have hcont : Continuous (fun t : ℝ ↦ k * n * |t| ^ (n - 2)) :=
      continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith))
    have htend0 : Tendsto (fun t : ℝ ↦ k * n * |t| ^ (n - 2)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : n - 2 ≠ 0)] using hcont.tendsto 0
    refine (tendsto_nhdsWithin_of_tendsto_nhds htend0).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht_ne : t ≠ 0 := ht
    change k * n * |t| ^ (n - 2) = t⁻¹ • (powerLawGrad k n (0 + t) - powerLawGrad k n 0)
    rw [zero_add, hg0, sub_zero, smul_eq_mul, powerLawGrad_def]
    field_simp [ht_ne]
  · have hpow : HasDerivAt (fun y : ℝ ↦ (k * n) * y ^ (n - 1))
        ((k * n) * ((n - 1) * x ^ (n - 1 - 1))) x :=
      (Real.hasDerivAt_rpow_const (x := x) (p := n - 1) (Or.inl hx.ne')).const_mul (k * n)
    have hev : (fun y : ℝ ↦ (k * n) * y ^ (n - 1)) =ᶠ[𝓝 x] powerLawGrad k n := by
      filter_upwards [Ioi_mem_nhds hx] with y hy
      have hexp : y ^ (n - 1) = y ^ (n - 2) * y := by
        rw [show n - 1 = (n - 2) + 1 by ring, Real.rpow_add hy, Real.rpow_one]
      rw [powerLawGrad_def, abs_of_pos hy, hexp]
      ring
    have hval : (k * n) * ((n - 1) * x ^ (n - 1 - 1)) = powerLawCurvature k n x := by
      rw [powerLawCurvature_def, abs_of_pos hx, show n - 1 - 1 = n - 2 by ring]
      ring
    exact hval ▸ hpow.congr_of_eventuallyEq hev.symm

/-- Derivative of `powerLawGrad k n` equals `powerLawCurvature k n` everywhere for `2 < n`. -/
theorem deriv_powerLawGrad_eq {k n : ℝ} (hn : 2 < n) (x : ℝ) :
    deriv (powerLawGrad k n) x = powerLawCurvature k n x :=
  (hasDerivAt_powerLawGrad hn x).deriv

/-- Second derivative formula
`iteratedDeriv 2 (powerLawLoss k n) x = powerLawCurvature k n x` for `2 < n` (including at
`x = 0`). -/
theorem iteratedDeriv_two_powerLawLoss_eq {k n : ℝ} (hn : 2 < n) (x : ℝ) :
    iteratedDeriv 2 (powerLawLoss k n) x = powerLawCurvature k n x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    funext (deriv_powerLawLoss_eq (k := k) (by linarith)), deriv_powerLawGrad_eq hn]

/-- Exact identity connecting the late-training stability ratio `powerLawStabilityRatio` (`ε = 0`)
to the one-dimensional effective-to-critical learning-rate ratio
`etaEff η v 0 / etaCrit β₁ (iteratedDeriv 2 (powerLawLoss k n) x)` from `OneDimStability`. -/
theorem powerLawStabilityRatio_eq_etaEff_div_etaCrit {n : ℝ} (hn : 2 < n) (β₁ k η v x : ℝ) :
    powerLawStabilityRatio β₁ k n η v x =
      etaEff η v 0 / etaCrit β₁ (iteratedDeriv 2 (powerLawLoss k n) x) := by
  rw [iteratedDeriv_two_powerLawLoss_eq hn, etaEff_def, add_zero, etaCrit_def,
    powerLawStabilityRatio_def, div_div_eq_mul_div, div_mul_eq_mul_div, div_div]
  ring

/-- Equivalence between `powerLawStabilityRatio β₁ k n η v x < 1` and the 1D local stability
inequality `etaEff η v 0 < etaCrit β₁ (iteratedDeriv 2 (powerLawLoss k n) x)` at any `x ≠ 0`. -/
theorem powerLawStabilityRatio_lt_one_iff {β₁ k n η v x : ℝ}
    (hβ1_0 : -1 < β₁) (hβ1_1 : β₁ < 1) (hk : 0 < k) (hn : 2 < n) (hx : x ≠ 0) :
    powerLawStabilityRatio β₁ k n η v x < 1 ↔
      etaEff η v 0 < etaCrit β₁ (iteratedDeriv 2 (powerLawLoss k n) x) := by
  have hcurv_pos : 0 < iteratedDeriv 2 (powerLawLoss k n) x := by
    rw [iteratedDeriv_two_powerLawLoss_eq hn, powerLawCurvature_def]
    exact mul_pos (mul_pos (mul_pos hk (by linarith)) (by linarith))
      (Real.rpow_pos_of_pos (abs_pos.mpr hx) _)
  have hcrit_pos : 0 < etaCrit β₁ (iteratedDeriv 2 (powerLawLoss k n) x) := by
    rw [etaCrit_def]
    exact div_pos (by linarith) (mul_pos (sub_pos.mpr hβ1_1) hcurv_pos)
  rw [powerLawStabilityRatio_eq_etaEff_div_etaCrit hn, div_lt_one hcrit_pos]

/-- Equivalence between `1 < powerLawStabilityRatio β₁ k n η v x` and the 1D EoS instability
inequality `etaCrit β₁ (iteratedDeriv 2 (powerLawLoss k n) x) < etaEff η v 0` at any `x ≠ 0`. -/
theorem powerLawStabilityRatio_gt_one_iff {β₁ k n η v x : ℝ}
    (hβ1_0 : -1 < β₁) (hβ1_1 : β₁ < 1) (hk : 0 < k) (hn : 2 < n) (hx : x ≠ 0) :
    1 < powerLawStabilityRatio β₁ k n η v x ↔
      etaCrit β₁ (iteratedDeriv 2 (powerLawLoss k n) x) < etaEff η v 0 := by
  have hcurv_pos : 0 < iteratedDeriv 2 (powerLawLoss k n) x := by
    rw [iteratedDeriv_two_powerLawLoss_eq hn, powerLawCurvature_def]
    exact mul_pos (mul_pos (mul_pos hk (by linarith)) (by linarith))
      (Real.rpow_pos_of_pos (abs_pos.mpr hx) _)
  have hcrit_pos : 0 < etaCrit β₁ (iteratedDeriv 2 (powerLawLoss k n) x) := by
    rw [etaCrit_def]
    exact div_pos (by linarith) (mul_pos (sub_pos.mpr hβ1_1) hcurv_pos)
  rw [powerLawStabilityRatio_eq_etaEff_div_etaCrit hn, one_lt_div hcrit_pos]

end Papers.arxiv_2609_18314
