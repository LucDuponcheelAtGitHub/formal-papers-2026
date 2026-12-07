module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayanta Barman, Kamalakshya Mahatab,
   "Asymptotic Formula for Multipartitions", arXiv:2607.09159, https://arxiv.org/abs/2607.09159v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_09159.SaddlePointBounds

import Mathlib.Analysis.Real.Pi.Bounds
import Papers.arxiv_2607_09159.EtaMomentBounds
import Papers.arxiv_2607_09159.EtaMoments
import Papers.arxiv_2607_09159.Multipartitions

/-!
# Explicit Asymptotic Expansions of the Saddle Point and Second Eta Moment

This module derives the explicit asymptotic expansions of `y = saddlePoint t N`, its reciprocal
`y⁻¹`, and `Re(μ₂(i y))` in terms of `t` and `M = shiftedWeight t N = N - t / 24`, uniformly across
all integers `0 < t < N` in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2607_09159.saddlePoint_expansion`: explicit asymptotic expansion
  $y = C_1 t / M + \sqrt{t / (24 M)} + C_2 (t / M)^{3/2} + O((t / M)^{5/2})$ with
  $C_1 = -1 / (8\pi)$ and $C_2 = \sqrt{6} / (64\pi^2)$.
* `Papers.arxiv_2607_09159.inv_saddlePoint_expansion`: explicit asymptotic expansion
  $y^{-1} = \sqrt{24 M / t} - 24 C_1 - 24 C_2 \sqrt{t / M} + O(\sqrt{t / M})$.
* `Papers.arxiv_2607_09159.re_mu_two_saddlePoint_asymptotic`: uniform asymptotic
  $\mathrm{Re}(\mu_2(i y)) = \frac{1}{12}\left(1 + O\left(\sqrt{t / N}\right)\right)$.

## Source correspondence

Corresponds to `VERSION-4.tex` (`arXiv:2607.09159`, Section 4,
lines 559–578):
* Equations (4.3)–(4.4):
  `saddlePoint_expansion`, `inv_saddlePoint_expansion`, `re_mu_two_saddlePoint_asymptotic`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Real Topology

namespace Papers.arxiv_2607_09159

/-- Explicit asymptotic expansion of `saddlePoint t N` in powers of `t / M` (`M = N - t / 24`):
$$y = \frac{C_1 t}{M} + \frac{\sqrt{t}}{\sqrt{24 M}} + \frac{C_2 t^{3/2}}{M^{3/2}} +
  O\!\left(\left(\frac{t}{M}\right)^{5/2}\right)$$
with $C_1 = -\frac{1}{8\pi}$ and $C_2 = \frac{\sqrt{6}}{64\pi^2}$, uniformly for `0 < t < N`. -/
theorem saddlePoint_expansion :
    ∃ K > (0 : ℝ), ∀ {t N : ℕ}, 0 < t → t < N →
      let M := shiftedWeight t N
      let C₁ : ℝ := -(1 / (8 * Real.pi))
      let C₂ : ℝ := Real.sqrt 6 / (64 * Real.pi ^ 2)
      |saddlePoint t N - (C₁ * (t : ℝ) / M + Real.sqrt (t : ℝ) / Real.sqrt (24 * M) +
          C₂ * ((t : ℝ) / M) ^ ((3 : ℝ) / 2))| ≤
        K * ((t : ℝ) / M) ^ ((5 : ℝ) / 2) := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro t N ht htN M C₁ C₂
  have hN : 0 < N := ht.trans htN
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hM_pos : 0 < M := shiftedWeight_pos ht htN
  let y : ℝ := saddlePoint t N
  let x : ℝ := (t : ℝ) / M
  have hx_pos : 0 < x := div_pos ht_pos hM_pos
  have hx_lt : x < 24 / 23 := by
    dsimp [x, M]
    rw [div_lt_iff₀ hM_pos]
    linarith [shiftedWeight_gt_mul_t htN]
  have hy_pos : 0 < y := saddlePoint_pos ht hN
  have hquad := saddlePoint_quadratic_eq ht hN
  change y ^ 2 * M + (t : ℝ) * y / (4 * Real.pi) - (t : ℝ) / 24 + (t : ℝ) * saddleTailA1 y = 0
    at hquad
  let u : ℝ := 3 * x / (8 * Real.pi ^ 2) - 24 * saddleTailA1 y
  have hA1 := saddleTailA1_saddlePoint_le ht htN
  have hu_ge : -(1 / 2 : ℝ) ≤ u := by
    have hA1_bound : 24 * saddleTailA1 y ≤ 1 / 2 := by
      have hx3 : x ^ 3 ≤ (24 / 23 : ℝ) ^ 3 := pow_le_pow_left₀ hx_pos.le hx_lt.le 3
      change saddleTailA1 y ≤ (1 / 100000 : ℝ) * x ^ 3 at hA1
      nlinarith
    dsimp [u]
    have hpi_pos : 0 ≤ 3 * x / (8 * Real.pi ^ 2) := by positivity
    linarith
  have hu_le : u ≤ 1 / 4 := by
    have hpi : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have h3x : 3 * x / (8 * Real.pi ^ 2) ≤ 1 / 4 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    dsimp [u]
    linarith [saddleTailA1_nonneg y]
  have hdisc_pos : 0 < 1 + u := by linarith
  have hy_exact : y = C₁ * x + Real.sqrt (x / 24) * Real.sqrt (1 + u) := by
    have hsq : (y - C₁ * x) ^ 2 = (x / 24) * (1 + u) := by
      have h1 : y ^ 2 + 2 * (x / (8 * Real.pi)) * y = x / 24 - x * saddleTailA1 y := by
        have hq := congrArg (· / M) hquad
        dsimp [x]
        field_simp [hM_pos.ne'] at hq ⊢
        linarith
      calc (y - C₁ * x) ^ 2
          = y ^ 2 + 2 * (x / (8 * Real.pi)) * y + (x / (8 * Real.pi)) ^ 2 := by
            dsimp [C₁]; ring
        _ = (x / 24 - x * saddleTailA1 y) + x ^ 2 / (64 * Real.pi ^ 2) := by rw [h1]; ring
        _ = (x / 24) * (1 + (3 * x / (8 * Real.pi ^ 2) - 24 * saddleTailA1 y)) := by
            have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
            field_simp [hpi_ne]; ring
        _ = (x / 24) * (1 + u) := rfl
    have hpos_lhs : 0 ≤ y - C₁ * x := by
      dsimp [C₁]
      have : 0 ≤ (1 / (8 * Real.pi)) * x := by positivity
      linarith
    have hr := (Real.sqrt_eq_iff_eq_sq (by positivity) hpos_lhs).mpr hsq.symm
    rw [Real.sqrt_mul (by positivity)] at hr
    linarith [hr]
  have hsqrt_err : |Real.sqrt (1 + u) - (1 + u / 2)| ≤ u ^ 2 / 3 := by
    have hden : 3 / 4 ≤ Real.sqrt (1 + u) + (1 + u / 2) := by
      linarith [Real.sqrt_nonneg (1 + u)]
    have hdiff : Real.sqrt (1 + u) - (1 + u / 2) =
        -(u ^ 2 / 4) / (Real.sqrt (1 + u) + (1 + u / 2)) := by
      apply eq_div_of_mul_eq (by linarith)
      have hsq : Real.sqrt (1 + u) ^ 2 = 1 + u := Real.sq_sqrt hdisc_pos.le
      linear_combination hsq
    rw [hdiff, abs_div, abs_neg, abs_of_nonneg (by positivity), abs_of_pos (by linarith)]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [sq_nonneg u]
  have h_lead : Real.sqrt (x / 24) = Real.sqrt (t : ℝ) / Real.sqrt (24 * M) := by
    have hxm : x / 24 = (t : ℝ) / (24 * M) := by dsimp [x]; ring
    rw [hxm, Real.sqrt_div ht_pos.le]
  have h_c2 : Real.sqrt (x / 24) * ((3 * x / (8 * Real.pi ^ 2)) / 2) =
      C₂ * x ^ ((3 : ℝ) / 2) := by
    have h1 : Real.sqrt 24 = 2 * Real.sqrt 6 := by
      rw [show (24 : ℝ) = 4 * 6 by norm_num, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
    have hx32 : x ^ ((3 : ℝ) / 2) = Real.sqrt x * x := by
      rw [show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num, Real.rpow_add hx_pos,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
    rw [hx32, Real.sqrt_div hx_pos.le, h1]
    dsimp [C₂]
    have hs6 : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs6, Real.pi_ne_zero]
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  have h_decomp :
      y - (C₁ * (t : ℝ) / M + Real.sqrt (t : ℝ) / Real.sqrt (24 * M) +
          C₂ * x ^ ((3 : ℝ) / 2)) =
        Real.sqrt (x / 24) * (Real.sqrt (1 + u) - (1 + u / 2)) -
          Real.sqrt (x / 24) * (12 * saddleTailA1 y) := by
    have hcx : C₁ * (t : ℝ) / M = C₁ * x := by dsimp [x]; ring
    rw [hcx, ← h_lead, ← h_c2]
    conv_lhs => rw [hy_exact]
    have hu_eq : u = 3 * x / (8 * Real.pi ^ 2) - 24 * saddleTailA1 y := rfl
    rw [hu_eq]
    ring
  have h_x52 : x ^ ((5 : ℝ) / 2) = Real.sqrt x * x ^ 2 := by
    rw [show ((5 : ℝ) / 2) = 1 / 2 + 2 by norm_num, Real.rpow_add hx_pos,
      ← Real.sqrt_eq_rpow, Real.rpow_two]
  have hu_abs : |u| ≤ x / 5 := by
    have hpi : (3 / (8 * Real.pi ^ 2) : ℝ) ≤ 1 / 24 := by
      have : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hA1' : 24 * saddleTailA1 y ≤ x / 100 := by
      have hx2 : x ^ 2 ≤ (24 / 23 : ℝ) ^ 2 := pow_le_pow_left₀ hx_pos.le hx_lt.le 2
      change saddleTailA1 y ≤ (1 / 100000 : ℝ) * x ^ 3 at hA1
      calc 24 * saddleTailA1 y ≤ 24 * ((1 / 100000 : ℝ) * x ^ 3) := by gcongr
        _ = ((24 / 100000 : ℝ) * x ^ 2) * x := by ring
        _ ≤ ((24 / 100000 : ℝ) * (24 / 23 : ℝ) ^ 2) * x := by gcongr
        _ ≤ (1 / 100 : ℝ) * x := mul_le_mul_of_nonneg_right (by norm_num) hx_pos.le
        _ = x / 100 := by ring
    have h3x_le : 3 * x / (8 * Real.pi ^ 2) ≤ x / 24 := by
      rw [show 3 * x / (8 * Real.pi ^ 2) = (3 / (8 * Real.pi ^ 2)) * x by ring]
      exact (mul_le_mul_of_nonneg_right hpi hx_pos.le).trans_eq (by ring)
    have h3x_nn : 0 ≤ 3 * x / (8 * Real.pi ^ 2) := by positivity
    rw [abs_le]
    dsimp [u]
    constructor <;> linarith [saddleTailA1_nonneg y]
  have h1 : |Real.sqrt (x / 24) * (Real.sqrt (1 + u) - (1 + u / 2))| ≤
      (1 / 10 : ℝ) * x ^ ((5 : ℝ) / 2) := by
    rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by positivity)), Real.sqrt_div hx_pos.le, h_x52]
    have hs24 : (1 / Real.sqrt 24 : ℝ) ≤ 1 / 4 := by
      have : 4 ≤ Real.sqrt 24 := Real.le_sqrt_of_sq_le (by norm_num)
      exact one_div_le_one_div_of_le (by norm_num) this
    have hu2 : u ^ 2 / 3 ≤ x ^ 2 / 75 := by
      have hsq : u ^ 2 ≤ (x / 5) ^ 2 := by
        rw [← sq_abs u]
        exact pow_le_pow_left₀ (abs_nonneg _) hu_abs 2
      linarith
    have hsqrt_x : Real.sqrt x / Real.sqrt 24 ≤ Real.sqrt x / 4 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hs24) (Real.sqrt_nonneg x)
    calc (Real.sqrt x / Real.sqrt 24) * |Real.sqrt (1 + u) - (1 + u / 2)|
        ≤ (Real.sqrt x / 4) * (u ^ 2 / 3) :=
          mul_le_mul hsqrt_x hsqrt_err (abs_nonneg _) (by positivity)
      _ ≤ (Real.sqrt x / 4) * (x ^ 2 / 75) := by gcongr
      _ = (1 / 300 : ℝ) * (Real.sqrt x * x ^ 2) := by ring
      _ ≤ (1 / 10 : ℝ) * (Real.sqrt x * x ^ 2) := by
          gcongr; norm_num
  have h2 : |Real.sqrt (x / 24) * (12 * saddleTailA1 y)| ≤
      (1 / 10 : ℝ) * x ^ ((5 : ℝ) / 2) := by
    rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr (by positivity)),
      abs_of_nonneg (by linarith [saddleTailA1_nonneg y]), Real.sqrt_div hx_pos.le, h_x52]
    have hs24 : (1 / Real.sqrt 24 : ℝ) ≤ 1 / 4 := by
      have : 4 ≤ Real.sqrt 24 := Real.le_sqrt_of_sq_le (by norm_num)
      exact one_div_le_one_div_of_le (by norm_num) this
    have hA1'' : 12 * saddleTailA1 y ≤ x ^ 2 / 1000 := by
      change saddleTailA1 y ≤ (1 / 100000 : ℝ) * x ^ 3 at hA1
      have hx_le2 : x ≤ 2 := by linarith
      calc 12 * saddleTailA1 y ≤ 12 * ((1 / 100000 : ℝ) * x ^ 3) := by gcongr
        _ = ((12 / 100000 : ℝ) * x) * x ^ 2 := by ring
        _ ≤ ((12 / 100000 : ℝ) * 2) * x ^ 2 := by gcongr
        _ ≤ (1 / 1000 : ℝ) * x ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg x)
        _ = x ^ 2 / 1000 := by ring
    have hsqrt_x : Real.sqrt x / Real.sqrt 24 ≤ Real.sqrt x / 4 := by
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hs24) (Real.sqrt_nonneg x)
    calc (Real.sqrt x / Real.sqrt 24) * (12 * saddleTailA1 y)
        ≤ (Real.sqrt x / 4) * (x ^ 2 / 1000) :=
          mul_le_mul hsqrt_x hA1'' (by linarith [saddleTailA1_nonneg y]) (by positivity)
      _ = (1 / 4000 : ℝ) * (Real.sqrt x * x ^ 2) := by ring
      _ ≤ (1 / 10 : ℝ) * (Real.sqrt x * x ^ 2) := by
          gcongr; norm_num
  rw [h_decomp]
  calc |Real.sqrt (x / 24) * (Real.sqrt (1 + u) - (1 + u / 2)) -
          Real.sqrt (x / 24) * (12 * saddleTailA1 y)|
      ≤ |Real.sqrt (x / 24) * (Real.sqrt (1 + u) - (1 + u / 2))| +
          |Real.sqrt (x / 24) * (12 * saddleTailA1 y)| := abs_sub _ _
    _ ≤ (1 / 10 : ℝ) * x ^ ((5 : ℝ) / 2) + (1 / 10 : ℝ) * x ^ ((5 : ℝ) / 2) := add_le_add h1 h2
    _ = (1 / 5 : ℝ) * x ^ ((5 : ℝ) / 2) := by ring
    _ ≤ 1 * x ^ ((5 : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right (by norm_num) (Real.rpow_pos_of_pos hx_pos _).le

/-- Explicit asymptotic expansion of the reciprocal `(saddlePoint t N)⁻¹` in powers of `√(t / M)`:
$$y^{-1} = \sqrt{\frac{24 M}{t}} - 24 C_1 - 24 C_2 \sqrt{\frac{t}{M}} +
  O\!\left(\sqrt{\frac{t}{M}}\right)$$
with $C_1 = -\frac{1}{8\pi}$ and $C_2 = \frac{\sqrt{6}}{64\pi^2}$, uniformly for `0 < t < N`. -/
theorem inv_saddlePoint_expansion :
    ∃ K > (0 : ℝ), ∀ {t N : ℕ}, 0 < t → t < N →
      let M := shiftedWeight t N
      let C₁ : ℝ := -(1 / (8 * Real.pi))
      let C₂ : ℝ := Real.sqrt 6 / (64 * Real.pi ^ 2)
      |(saddlePoint t N)⁻¹ -
          (Real.sqrt (24 * M / (t : ℝ)) - 24 * C₁ -
            24 * C₂ * Real.sqrt ((t : ℝ) / M))| ≤
        K * Real.sqrt ((t : ℝ) / M) := by
  obtain ⟨K₀, hK₀, hexp⟩ := saddlePoint_expansion
  refine ⟨60 * K₀ + 24 * (Real.sqrt 6 / (64 * Real.pi ^ 2)) + 10, by positivity, ?_⟩
  intro t N ht htN M C₁ C₂
  have hN : 0 < N := ht.trans htN
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hM_pos : 0 < M := shiftedWeight_pos ht htN
  let y : ℝ := saddlePoint t N
  let y₀ : ℝ := saddleLeading t N
  let x : ℝ := (t : ℝ) / M
  have hx_pos : 0 < x := div_pos ht_pos hM_pos
  have hx_lt : x < 24 / 23 := by
    dsimp [x, M]; rw [div_lt_iff₀ hM_pos]; linarith [shiftedWeight_gt_mul_t htN]
  have hy_pos : 0 < y := saddlePoint_pos ht hN
  have hy₀_pos : 0 < y₀ := saddleLeading_pos ht htN
  have hy_div_lo : (4 / 9 : ℝ) < y / y₀ := (saddlePoint_ratio_bounds ht htN).2.2
  have h_abs := hexp ht htN
  dsimp only at h_abs
  have hy₀_eq : y₀ = Real.sqrt (t : ℝ) / Real.sqrt (24 * M) := by
    dsimp [y₀]
    rw [saddleLeading_def, Real.sqrt_div ht_pos.le]
  have hy₀_inv : y₀⁻¹ = Real.sqrt (24 * M / (t : ℝ)) := by
    rw [hy₀_eq, inv_div, Real.sqrt_div (by positivity)]
  have hy₀_sq : y₀ ^ 2 = x / 24 := by
    dsimp [y₀, x]
    rw [saddleLeading_def, Real.sq_sqrt (by positivity)]
    ring
  have h_id : y⁻¹ - (y₀⁻¹ - 24 * C₁) =
      -((y - (C₁ * x + y₀ + C₂ * x ^ ((3 : ℝ) / 2)) + C₂ * x ^ ((3 : ℝ) / 2)) / (y * y₀)) +
        24 * C₁ * (1 - y₀ / y) := by
    have h24 : 24 * y₀ ^ 2 = x := by rw [hy₀_sq]; ring
    field_simp [hy_pos.ne', hy₀_pos.ne']
    rw [← h24]
    ring
  have hinv_le : (y * y₀)⁻¹ ≤ (9 / 4 : ℝ) * (y₀ ^ 2)⁻¹ := by
    have h1 : (y * y₀)⁻¹ = (y / y₀)⁻¹ * (y₀ ^ 2)⁻¹ := by field_simp [hy_pos.ne', hy₀_pos.ne']
    rw [h1]
    have h2 : (y / y₀)⁻¹ ≤ 9 / 4 := (inv_anti₀ (by norm_num) hy_div_lo.le).trans_eq (by norm_num)
    exact mul_le_mul_of_nonneg_right h2 (by positivity)
  have h52_div : x ^ ((5 : ℝ) / 2) / (y * y₀) ≤ 54 * x ^ ((3 : ℝ) / 2) := by
    rw [div_eq_mul_inv]
    calc x ^ ((5 : ℝ) / 2) * (y * y₀)⁻¹
        ≤ x ^ ((5 : ℝ) / 2) * ((9 / 4 : ℝ) * (y₀ ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_left hinv_le (by positivity)
      _ = 54 * (x ^ ((5 : ℝ) / 2) * x⁻¹) := by rw [hy₀_sq]; ring
      _ = 54 * x ^ ((3 : ℝ) / 2) := by
          congr 1
          rw [show ((5 : ℝ) / 2) = (3 / 2 : ℝ) + 1 by norm_num, Real.rpow_add hx_pos,
            Real.rpow_one]
          field_simp [hx_pos.ne']
  have hx32_eq : x ^ ((3 : ℝ) / 2) = Real.sqrt x * x := by
    rw [show ((3 : ℝ) / 2) = 1 / 2 + 1 by norm_num, Real.rpow_add hx_pos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have h_err1 : |y - (C₁ * x + y₀ + C₂ * x ^ ((3 : ℝ) / 2))| / (y * y₀) ≤
      60 * K₀ * Real.sqrt x := by
    have h_abs' : |y - (C₁ * x + y₀ + C₂ * x ^ ((3 : ℝ) / 2))| ≤ K₀ * x ^ ((5 : ℝ) / 2) := by
      have hcx : C₁ * x = C₁ * (t : ℝ) / M := by dsimp [x]; ring
      rw [hcx, hy₀_eq]
      exact h_abs
    calc |y - (C₁ * x + y₀ + C₂ * x ^ ((3 : ℝ) / 2))| / (y * y₀)
        ≤ (K₀ * x ^ ((5 : ℝ) / 2)) / (y * y₀) := by gcongr
      _ = K₀ * (x ^ ((5 : ℝ) / 2) / (y * y₀)) := by ring
      _ ≤ K₀ * (54 * x ^ ((3 : ℝ) / 2)) := mul_le_mul_of_nonneg_left h52_div hK₀.le
      _ = (K₀ * Real.sqrt x) * (54 * x) := by rw [hx32_eq]; ring
      _ ≤ (K₀ * Real.sqrt x) * 60 := by
          have h54 : 54 * x ≤ 60 := by linarith
          gcongr
      _ = 60 * K₀ * Real.sqrt x := by ring
  have h_err2 : |C₂ * x ^ ((3 : ℝ) / 2)| / (y * y₀) ≤ 6 * Real.sqrt x := by
    have hC2_le : |C₂| ≤ 1 / 40 := by
      dsimp [C₂]
      rw [abs_of_pos (by positivity)]
      have hs6 : Real.sqrt 6 < 5 / 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hpi : 9 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hx32_div : x ^ ((3 : ℝ) / 2) / (y * y₀) ≤ 54 * Real.sqrt x := by
      rw [div_eq_mul_inv]
      calc x ^ ((3 : ℝ) / 2) * (y * y₀)⁻¹
          ≤ x ^ ((3 : ℝ) / 2) * ((9 / 4 : ℝ) * (x / 24)⁻¹) := by
            gcongr; simpa only [hy₀_sq] using hinv_le
        _ = 54 * (x ^ ((3 : ℝ) / 2) * x⁻¹) := by ring
        _ = 54 * Real.sqrt x := by
            congr 1
            rw [hx32_eq]
            field_simp [hx_pos.ne']
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hx_pos _), mul_div_assoc]
    calc |C₂| * (x ^ ((3 : ℝ) / 2) / (y * y₀))
        ≤ (1 / 40 : ℝ) * (54 * Real.sqrt x) :=
          mul_le_mul hC2_le hx32_div (by positivity) (by norm_num)
      _ ≤ 6 * Real.sqrt x := by nlinarith [Real.sqrt_nonneg x]
  have h_err3 : |24 * C₁ * (1 - y₀ / y)| ≤ 2 * Real.sqrt x := by
    have h24C1 : |24 * C₁| ≤ 1 := by
      dsimp [C₁]
      rw [show 24 * -(1 / (8 * Real.pi)) = -(3 / Real.pi) by ring, abs_neg,
        abs_of_pos (by positivity), div_le_one Real.pi_pos]
      linarith [Real.pi_gt_three]
    have hrat := (saddlePoint_ratio_bounds ht htN).2.1
    have hrat0 := (saddlePoint_ratio_bounds ht htN).1
    have hy0_div_abs : |1 - y₀ / y| ≤ (9 / 8 : ℝ) * Real.sqrt x := by
      have heq : 1 - y₀ / y = -((1 - y / y₀) / (y / y₀)) := by
        field_simp [hy_pos.ne', hy₀_pos.ne']; ring
      rw [heq, abs_neg, abs_of_nonneg (div_nonneg hrat0.le (by positivity))]
      calc (1 - y / y₀) / (y / y₀)
          ≤ ((1 / 2 : ℝ) * Real.sqrt x) / (4 / 9 : ℝ) :=
            div_le_div₀ (by positivity) hrat (by norm_num) hy_div_lo.le
        _ = (9 / 8 : ℝ) * Real.sqrt x := by ring
    rw [abs_mul]
    calc |24 * C₁| * |1 - y₀ / y| ≤ 1 * ((9 / 8 : ℝ) * Real.sqrt x) :=
          mul_le_mul h24C1 hy0_div_abs (abs_nonneg _) zero_le_one
      _ ≤ 2 * Real.sqrt x := by linarith [Real.sqrt_nonneg x]
  have h_main : |y⁻¹ - (y₀⁻¹ - 24 * C₁)| ≤ (60 * K₀ + 8) * Real.sqrt x := by
    rw [h_id]
    calc |-((y - (C₁ * x + y₀ + C₂ * x ^ ((3 : ℝ) / 2)) + C₂ * x ^ ((3 : ℝ) / 2)) / (y * y₀)) +
            24 * C₁ * (1 - y₀ / y)|
        ≤ |((y - (C₁ * x + y₀ + C₂ * x ^ ((3 : ℝ) / 2)) + C₂ * x ^ ((3 : ℝ) / 2)) /
              (y * y₀))| + |24 * C₁ * (1 - y₀ / y)| := by
            rw [← abs_neg (_ / _)]; exact abs_add_le _ _
      _ ≤ (|y - (C₁ * x + y₀ + C₂ * x ^ ((3 : ℝ) / 2))| / (y * y₀) +
            |C₂ * x ^ ((3 : ℝ) / 2)| / (y * y₀)) + |24 * C₁ * (1 - y₀ / y)| := by
            gcongr
            rw [abs_div, abs_of_pos (mul_pos hy_pos hy₀_pos), ← add_div]
            exact div_le_div_of_nonneg_right (abs_add_le _ _) (by positivity)
      _ ≤ (60 * K₀ * Real.sqrt x + 6 * Real.sqrt x) + 2 * Real.sqrt x :=
            add_le_add (add_le_add h_err1 h_err2) h_err3
      _ = (60 * K₀ + 8) * Real.sqrt x := by ring
  have h_sub : |y⁻¹ - (y₀⁻¹ - 24 * C₁ - 24 * C₂ * Real.sqrt x)| ≤
      |y⁻¹ - (y₀⁻¹ - 24 * C₁)| + 24 * C₂ * Real.sqrt x := by
    have hrew : y⁻¹ - (y₀⁻¹ - 24 * C₁ - 24 * C₂ * Real.sqrt x) =
        (y⁻¹ - (y₀⁻¹ - 24 * C₁)) + 24 * C₂ * Real.sqrt x := by ring
    have hC2_nn : 0 ≤ 24 * C₂ * Real.sqrt x := by dsimp [C₂]; positivity
    rw [hrew]
    calc |(y⁻¹ - (y₀⁻¹ - 24 * C₁)) + 24 * C₂ * Real.sqrt x|
        ≤ |y⁻¹ - (y₀⁻¹ - 24 * C₁)| + |24 * C₂ * Real.sqrt x| := abs_add_le _ _
      _ = |y⁻¹ - (y₀⁻¹ - 24 * C₁)| + 24 * C₂ * Real.sqrt x := by rw [abs_of_nonneg hC2_nn]
  rw [← hy₀_inv]
  refine h_sub.trans ?_
  calc |y⁻¹ - (y₀⁻¹ - 24 * C₁)| + 24 * C₂ * Real.sqrt x
      ≤ (60 * K₀ + 8) * Real.sqrt x + 24 * C₂ * Real.sqrt x := add_le_add h_main le_rfl
    _ ≤ (60 * K₀ + 24 * C₂ + 10) * Real.sqrt x := by
        nlinarith [Real.sqrt_nonneg x]

/-- Uniform asymptotic for `Re(μ₂(i y))` at `y = saddlePoint t N` for `0 < t < N`:
$$\mu_2(i y) = \frac{1}{12}\left(1 + O\!\left(\sqrt{\frac{t}{N}}\right)\right).$$ -/
theorem re_mu_two_saddlePoint_asymptotic :
    ∃ K > (0 : ℝ), ∀ {t N : ℕ}, 0 < t → t < N →
      |(mu 2 (Complex.I * saddlePoint t N)).re / (1 / 12 : ℝ) - 1| ≤
        K * Real.sqrt ((t : ℝ) / N) := by
  refine ⟨1, zero_lt_one, ?_⟩
  intro t N ht htN
  have hN : 0 < N := ht.trans htN
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
  let y : ℝ := saddlePoint t N
  have hy0 : 0 < y := saddlePoint_pos ht hN
  have hy9 : y ≤ 9 / 50 := (saddlePoint_lt_nine_fiftieths ht htN).le
  have hlo := re_mu_two_ge_one_div_twelve_sub hy0 (hy9.trans (by norm_num))
  have hhi := re_mu_two_lt_one_div_twelve_of_le_nine_fiftieths hy0 hy9
  have hy_lt : y < Real.sqrt ((t : ℝ) / (23 * N)) := by
    have h1 := saddlePoint_lt_saddleLeading ht htN
    rw [saddleLeading_def] at h1
    have hM_pos : 0 < shiftedWeight t N := shiftedWeight_pos ht htN
    have hM := shiftedWeight_gt_mul_N hN htN
    have h2 : (t : ℝ) / (24 * shiftedWeight t N) < (t : ℝ) / (23 * N) :=
      div_lt_div_of_pos_left ht_pos (by positivity) (by linarith)
    exact h1.trans (Real.sqrt_lt_sqrt (div_pos ht_pos (mul_pos (by norm_num) hM_pos)).le h2)
  have habs : |(mu 2 (Complex.I * y)).re / (1 / 12 : ℝ) - 1| ≤ 3 * y / Real.pi := by
    have hdiv_lt : (mu 2 (Complex.I * y)).re / (1 / 12 : ℝ) < 1 := by linarith
    rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hdiv_lt)]
    have h12 : (mu 2 (Complex.I * y)).re / (1 / 12 : ℝ) =
        12 * (mu 2 (Complex.I * y)).re := by ring
    have h3y : 12 * (y / (4 * Real.pi)) = 3 * y / Real.pi := by ring
    linarith
  have hy_le : 3 * y / Real.pi ≤ Real.sqrt ((t : ℝ) / N) := by
    have hs : Real.sqrt ((t : ℝ) / (23 * N)) = Real.sqrt ((t : ℝ) / N) / Real.sqrt 23 := by
      rw [show (t : ℝ) / (23 * N) = ((t : ℝ) / N) / 23 by ring, Real.sqrt_div (by positivity)]
    have hconst : 3 / (Real.pi * Real.sqrt 23) ≤ 1 := by
      have hs23 : 4 ≤ Real.sqrt 23 := Real.le_sqrt_of_sq_le (by norm_num)
      rw [div_le_one (by positivity)]
      nlinarith [Real.pi_gt_three]
    calc 3 * y / Real.pi
        ≤ 3 * (Real.sqrt ((t : ℝ) / N) / Real.sqrt 23) / Real.pi := by
          gcongr; exact hy_lt.le.trans_eq hs
      _ = (3 / (Real.pi * Real.sqrt 23)) * Real.sqrt ((t : ℝ) / N) := by ring
      _ ≤ 1 * Real.sqrt ((t : ℝ) / N) :=
          mul_le_mul_of_nonneg_right hconst (Real.sqrt_nonneg _)
      _ = Real.sqrt ((t : ℝ) / N) := one_mul _
  simpa only [one_mul] using habs.trans hy_le

end Papers.arxiv_2607_09159
