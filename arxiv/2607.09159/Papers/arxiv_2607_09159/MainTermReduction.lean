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
import Papers.arxiv_2607_09159.EtaBounds
import Papers.arxiv_2607_09159.EtaMomentBounds
import Papers.arxiv_2607_09159.EtaMoments
import Papers.arxiv_2607_09159.Multipartitions

/-!
# Saddle-Point Main-Term Factorization and Dedekind Eta Error Decay

This module derives the explicit factorization of the saddle-point approximation from
Theorem 1.1(ii) into the explicit multipartition main term `multipartitionMain t N`, the
sub-exponential factor `exp E₁` with `|E₁| ≤ 10 t^(3/2) / √N`, and the Dedekind eta tail factor
`exp (t * v * exp (-2π / y)) = 1 + O(1 / √(N t))` under `t ≤ C₀ N^(1 - ε)`.

## Main declarations

* `Papers.arxiv_2607_09159.multipartitionMain`,
  `Papers.arxiv_2607_09159.multipartitionMain_def`,
  `Papers.arxiv_2607_09159.multipartitionMain_pos`: explicit main asymptotic term for
  $p_t(N)$ and its positivity for `0 < t < N`.
* `Papers.arxiv_2607_09159.exists_saddle_main_expansion`: exact factorization of the implicit
  saddle-point main term into `multipartitionMain t N * Real.exp E₁ * Real.exp (t * v * ...)`.
* `Papers.arxiv_2607_09159.exists_eta_tail_bound_of_rpow_le`: `O(1 / √(N t))` bound on
  `Real.exp (t * v * Real.exp (-2π / saddlePoint t N)) - 1` when `t ≤ C₀ N ^ (1 - ε)`.

## Source correspondence

Corresponds to `VERSION-4.tex` (`arXiv:2607.09159`, Section 4,
lines 539–546 and lines 579–588):
* Equation (4.1) (`\label{eq-ptN4}`, lines 539–546): `exists_saddle_main_expansion`.
* Estimates for $2\pi M y + \frac{\pi t}{12 y}$ and $E_1(t, y)$ (lines 580–588):
  `exists_saddle_main_expansion`, `exists_eta_tail_bound_of_rpow_le`.

## Formalization Notes

None.
-/

public section

open Filter Set
open scoped Real Topology

namespace Papers.arxiv_2607_09159

/-- Explicit asymptotic main term for $p_t(N)$:
$$\left(\frac{t}{24}\right)^{\frac{t+1}{4}}
  \frac{\exp\!\left(\frac{2\pi}{\sqrt{6}} \sqrt{t} \sqrt{N - \frac{t}{24}}\right)}
       {\sqrt{2}\left(N - \frac{t}{24}\right)^{\frac{t+3}{4}}}.$$ -/
noncomputable def multipartitionMain (t N : ℕ) : ℝ :=
  ((t : ℝ) / 24) ^ (((t : ℝ) + 1) / 4) *
    Real.exp ((2 * Real.pi / Real.sqrt 6) * Real.sqrt t * Real.sqrt (shiftedWeight t N)) /
    (Real.sqrt 2 * (shiftedWeight t N) ^ (((t : ℝ) + 3) / 4))

/-- Definitional unfolding of `multipartitionMain`. -/
theorem multipartitionMain_def (t N : ℕ) :
    multipartitionMain t N =
      ((t : ℝ) / 24) ^ (((t : ℝ) + 1) / 4) *
        Real.exp ((2 * Real.pi / Real.sqrt 6) * Real.sqrt t * Real.sqrt (shiftedWeight t N)) /
        (Real.sqrt 2 * (shiftedWeight t N) ^ (((t : ℝ) + 3) / 4)) := by
  rfl

/-- Positivity of `multipartitionMain t N` whenever `0 < t < N`. -/
theorem multipartitionMain_pos {t N : ℕ} (ht : 0 < t) (htN : t < N) :
    0 < multipartitionMain t N := by
  rw [multipartitionMain_def]
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hM_pos : 0 < shiftedWeight t N := shiftedWeight_pos ht htN
  positivity

private lemma abs_log_le_of_mem_Ioc {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    |Real.log u| ≤ (1 - u) / u := by
  rw [abs_of_nonpos (Real.log_nonpos hu0.le hu1), ← Real.log_inv]
  have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu0)
  have heq : u⁻¹ - 1 = (1 - u) / u := by field_simp [hu0.ne']
  linarith

private lemma saddleLeading_main_prefactor {t N : ℕ} (ht : 0 < t) (htN : t < N) :
    (saddleLeading t N) ^ (((t : ℝ) + 3) / 2) / Real.sqrt ((t : ℝ) / 12) =
      ((t : ℝ) / 24) ^ (((t : ℝ) + 1) / 4) /
        (Real.sqrt 2 * (shiftedWeight t N) ^ (((t : ℝ) + 3) / 4)) := by
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hM_pos : 0 < shiftedWeight t N := shiftedWeight_pos ht htN
  let M : ℝ := shiftedWeight t N
  have hy0 : saddleLeading t N = ((t : ℝ) / 24) ^ (1 / 2 : ℝ) * M ^ (-(1 / 2 : ℝ)) := by
    rw [saddleLeading_def, Real.sqrt_eq_rpow,
      show (t : ℝ) / (24 * M) = ((t : ℝ) / 24) * M⁻¹ by ring,
      Real.mul_rpow (by positivity) (by positivity), Real.inv_rpow hM_pos.le,
      ← Real.rpow_neg hM_pos.le]
  rw [hy0, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hM_pos.le]
  have he1 : (1 / 2 : ℝ) * (((t : ℝ) + 3) / 2) = (((t : ℝ) + 1) / 4) + (1 / 2 : ℝ) := by ring
  have he2 : -(1 / 2 : ℝ) * (((t : ℝ) + 3) / 2) = -(((t : ℝ) + 3) / 4) := by ring
  rw [he1, he2, Real.rpow_add (by positivity), Real.rpow_neg hM_pos.le, ← Real.sqrt_eq_rpow]
  have hsqrt : Real.sqrt ((t : ℝ) / 24) / Real.sqrt ((t : ℝ) / 12) = 1 / Real.sqrt 2 := by
    rw [← Real.sqrt_div (by positivity)]
    have hdiv : ((t : ℝ) / 24) / ((t : ℝ) / 12) = 1 / 2 := by
      field_simp [ht_pos.ne']; norm_num
    rw [hdiv, Real.sqrt_div zero_le_one, Real.sqrt_one]
  calc (((t : ℝ) / 24) ^ (((t : ℝ) + 1) / 4) * Real.sqrt ((t : ℝ) / 24)) *
        (M ^ (((t : ℝ) + 3) / 4))⁻¹ / Real.sqrt ((t : ℝ) / 12)
      = ((t : ℝ) / 24) ^ (((t : ℝ) + 1) / 4) *
          (Real.sqrt ((t : ℝ) / 24) / Real.sqrt ((t : ℝ) / 12)) *
          (M ^ (((t : ℝ) + 3) / 4))⁻¹ := by ring
    _ = ((t : ℝ) / 24) ^ (((t : ℝ) + 1) / 4) * (1 / Real.sqrt 2) *
          (M ^ (((t : ℝ) + 3) / 4))⁻¹ := by rw [hsqrt]
    _ = ((t : ℝ) / 24) ^ (((t : ℝ) + 1) / 4) / (Real.sqrt 2 * M ^ (((t : ℝ) + 3) / 4)) := by
        ring

/-- Exact factorization of the implicit saddle-point main term into `multipartitionMain t N`,
an exponential error `exp E₁` with `|E₁| ≤ 10 * t^(3/2) / √N`, and the Dedekind-eta tail
`exp (t * v * exp (-2π / y))` with `1 < v < 1.01`, valid for all `0 < t < N`. -/
theorem exists_saddle_main_expansion {t N : ℕ} (ht : 0 < t) (htN : t < N) :
    let y : ℝ := saddlePoint t N
    let M : ℝ := shiftedWeight t N
    ∃ v E₁ : ℝ, 1 < v ∧ v < (1.01 : ℝ) ∧
      |E₁| ≤ 10 * ((t : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt N) ∧
      y ^ ((3 : ℝ) / 2) * Real.exp (2 * Real.pi * M * y) * (aCoeff t (Complex.I * y)).re /
        Real.sqrt ((t : ℝ) * (mu 2 (Complex.I * y)).re) =
      multipartitionMain t N * Real.exp E₁ *
        Real.exp ((t : ℝ) * v * Real.exp (-2 * Real.pi / y)) := by
  intro y M
  have hN : 0 < N := ht.trans htN
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hM_pos : 0 < M := shiftedWeight_pos ht htN
  have hy0 : 0 < y := saddlePoint_pos ht hN
  have hy9 : y ≤ 9 / 50 := (saddlePoint_lt_nine_fiftieths ht htN).le
  have hy_sqrt3 : y < Real.sqrt 3 / 2 := by
    have hs3 : (1 : ℝ) < Real.sqrt 3 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    linarith
  obtain ⟨v, hv1, hv2, heta_eq⟩ := exists_eta_imag_small hy0 hy_sqrt3
  have ha_eq : (aCoeff t (Complex.I * y)).re =
      y ^ ((t : ℝ) / 2) * Real.exp (Real.pi * (t : ℝ) / (12 * y)) *
        Real.exp ((t : ℝ) * v * Real.exp (-2 * Real.pi / y)) := by
    rw [aCoeff_mul_I_re t hy0, heta_eq, Complex.ofReal_re, mul_pow, mul_inv]
    have hy_pow : ((y ^ (-(1 / 2 : ℝ))) ^ t)⁻¹ = y ^ ((t : ℝ) / 2) := by
      rw [← Real.rpow_natCast (y ^ (-(1 / 2 : ℝ))) t, ← Real.rpow_mul hy0.le,
        ← Real.rpow_neg hy0.le]
      congr 1; ring
    have hexp_pow :
        ((Real.exp (-Real.pi / (12 * y) - v * Real.exp (-2 * Real.pi / y))) ^ t)⁻¹ =
        Real.exp (Real.pi * (t : ℝ) / (12 * y)) *
          Real.exp ((t : ℝ) * v * Real.exp (-2 * Real.pi / y)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_neg, ← Real.exp_add]
      congr 1; ring
    rw [hy_pow, hexp_pow, ← mul_assoc]
  let y₀ : ℝ := saddleLeading t N
  have hy₀0 : 0 < y₀ := saddleLeading_pos ht htN
  let r : ℝ := y / y₀
  have hr_pos : 0 < r := div_pos hy0 hy₀0
  obtain ⟨hr1, hr_ub, hr_lb⟩ := saddlePoint_ratio_bounds ht htN
  have hM_N : (23 / 24 : ℝ) * (N : ℝ) < M := shiftedWeight_gt_mul_N hN htN
  have hsqrtMN : (Real.sqrt M)⁻¹ ≤ Real.sqrt (24 / 23) * (Real.sqrt N)⁻¹ := by
    have hlt : 1 / Real.sqrt M < Real.sqrt (24 / 23) / Real.sqrt N := by
      rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hM_pos) (Real.sqrt_pos.mpr hN_pos), one_mul,
        ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24 / 23)]
      exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
    calc (Real.sqrt M)⁻¹ = 1 / Real.sqrt M := (one_div _).symm
      _ ≤ Real.sqrt (24 / 23) / Real.sqrt N := hlt.le
      _ = Real.sqrt (24 / 23) * (Real.sqrt N)⁻¹ := div_eq_mul_inv _ _
  have ht32_eq : (t : ℝ) ^ ((3 : ℝ) / 2) = (t : ℝ) * Real.sqrt t := by
    rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add ht_pos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  let Δ₁ : ℝ := 2 * Real.pi * M * y + Real.pi * (t : ℝ) / (12 * y) -
    (2 * Real.pi / Real.sqrt 6) * Real.sqrt t * Real.sqrt M
  have hΔ₁_eq : Δ₁ = (Real.pi / Real.sqrt 6) * Real.sqrt t * Real.sqrt M *
      ((1 - r) ^ 2 / r) := by
    have hs24_eq : Real.sqrt 24 = 2 * Real.sqrt 6 := by
      rw [show (24 : ℝ) = 4 * 6 by norm_num, Real.sqrt_mul (by norm_num),
        show Real.sqrt 4 = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
    have hsM_ne : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
    have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
    have hs6_ne : Real.sqrt 6 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 6)).ne'
    have hM_div : M / Real.sqrt M = Real.sqrt M :=
      div_eq_of_eq_mul hsM_ne (Real.mul_self_sqrt hM_pos.le).symm
    have ht_div : (t : ℝ) / Real.sqrt t = Real.sqrt t :=
      div_eq_of_eq_mul hst_ne (Real.mul_self_sqrt ht_pos.le).symm
    have h6_div : Real.sqrt 6 / 6 = (Real.sqrt 6)⁻¹ :=
      div_eq_of_eq_mul (by norm_num : (6 : ℝ) ≠ 0) (by
        have h6 : Real.sqrt 6 * Real.sqrt 6 = 6 := Real.mul_self_sqrt (by norm_num)
        calc Real.sqrt 6 = (Real.sqrt 6)⁻¹ * (Real.sqrt 6 * Real.sqrt 6) := by
              field_simp [hs6_ne]
          _ = (Real.sqrt 6)⁻¹ * 6 := by rw [h6])
    have hy0_frac : y₀ = Real.sqrt t / (2 * Real.sqrt 6 * Real.sqrt M) := by
      dsimp [y₀, M]
      rw [saddleLeading_def, Real.sqrt_div ht_pos.le,
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 24), hs24_eq]
    have hlead1 : 2 * Real.pi * M * y₀ =
        (Real.pi / Real.sqrt 6) * Real.sqrt t * Real.sqrt M := by
      rw [hy0_frac]
      calc 2 * Real.pi * M * (Real.sqrt t / (2 * Real.sqrt 6 * Real.sqrt M))
          = (Real.pi / Real.sqrt 6) * Real.sqrt t * (M / Real.sqrt M) := by
            field_simp [hs6_ne, hsM_ne]
        _ = (Real.pi / Real.sqrt 6) * Real.sqrt t * Real.sqrt M := by rw [hM_div]
    have hlead2 : Real.pi * (t : ℝ) / (12 * y₀) =
        (Real.pi / Real.sqrt 6) * Real.sqrt t * Real.sqrt M := by
      rw [hy0_frac]
      calc Real.pi * (t : ℝ) / (12 * (Real.sqrt t / (2 * Real.sqrt 6 * Real.sqrt M)))
          = Real.pi * ((t : ℝ) / Real.sqrt t) * (Real.sqrt 6 / 6) * Real.sqrt M := by
            field_simp [hst_ne, hs6_ne, hsM_ne]; ring
        _ = Real.pi * Real.sqrt t * (Real.sqrt 6)⁻¹ * Real.sqrt M := by rw [ht_div, h6_div]
        _ = (Real.pi / Real.sqrt 6) * Real.sqrt t * Real.sqrt M := by ring
    have hy_eq : y = r * y₀ := (div_mul_cancel₀ y hy₀0.ne').symm
    dsimp [Δ₁]
    have hsum : 2 * Real.pi * M * (r * y₀) + Real.pi * (t : ℝ) / (12 * (r * y₀)) =
        (2 * Real.pi * M * y₀) * r + (Real.pi * (t : ℝ) / (12 * y₀)) * r⁻¹ := by
      ring
    rw [hy_eq, hsum, hlead1, hlead2]
    field_simp [hr_pos.ne']
    ring
  have hΔ₁_abs : |Δ₁| ≤ 2 * ((t : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt N) := by
    rw [hΔ₁_eq, abs_of_nonneg (by positivity)]
    have h1r_sq : (1 - r) ^ 2 ≤ (1 / 4 : ℝ) * ((t : ℝ) / M) := by
      have hsq := pow_le_pow_left₀ hr1.le hr_ub 2
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      linarith
    have hfrac : (1 - r) ^ 2 / r ≤ (9 / 16 : ℝ) * ((t : ℝ) / M) := by
      calc (1 - r) ^ 2 / r
          ≤ ((1 / 4 : ℝ) * ((t : ℝ) / M)) / (4 / 9 : ℝ) :=
            div_le_div₀ (by positivity) h1r_sq (by norm_num) hr_lb.le
        _ = (9 / 16 : ℝ) * ((t : ℝ) / M) := by ring
    have hmul_M : Real.sqrt t * Real.sqrt M * ((t : ℝ) / M) =
        (t : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt M := by
      have hsM_ne : Real.sqrt M ≠ 0 := (Real.sqrt_pos.mpr hM_pos).ne'
      have hM_div : Real.sqrt M / M = (Real.sqrt M)⁻¹ :=
        div_eq_of_eq_mul hM_pos.ne' (by
          have hsq := Real.mul_self_sqrt hM_pos.le
          calc Real.sqrt M = (Real.sqrt M)⁻¹ * (Real.sqrt M * Real.sqrt M) := by
                field_simp [hsM_ne]
            _ = (Real.sqrt M)⁻¹ * M := by rw [hsq])
      rw [ht32_eq]
      calc Real.sqrt t * Real.sqrt M * ((t : ℝ) / M)
          = (t : ℝ) * Real.sqrt t * (Real.sqrt M / M) := by ring
        _ = (t : ℝ) * Real.sqrt t * (Real.sqrt M)⁻¹ := by rw [hM_div]
        _ = (t : ℝ) * Real.sqrt t / Real.sqrt M := (div_eq_mul_inv _ _).symm
    have hconst : (Real.pi / Real.sqrt 6) * (9 / 16 : ℝ) * Real.sqrt (24 / 23) ≤ 2 := by
      have hs6 : (24 / 10 : ℝ) < Real.sqrt 6 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hs24 : Real.sqrt (24 / 23) < 11 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      have hpi6 : Real.pi / Real.sqrt 6 ≤ 3.2 / 2.4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [Real.pi_lt_d2]
      calc (Real.pi / Real.sqrt 6) * (9 / 16 : ℝ) * Real.sqrt (24 / 23)
          ≤ (3.2 / 2.4 : ℝ) * (9 / 16 : ℝ) * (11 / 10 : ℝ) := by gcongr
        _ ≤ 2 := by norm_num
    have hpos_pref : 0 ≤ (Real.pi / Real.sqrt 6) * Real.sqrt t * Real.sqrt M := by positivity
    calc (Real.pi / Real.sqrt 6) * Real.sqrt t * Real.sqrt M * ((1 - r) ^ 2 / r)
        ≤ (Real.pi / Real.sqrt 6) * Real.sqrt t * Real.sqrt M *
            ((9 / 16 : ℝ) * ((t : ℝ) / M)) := mul_le_mul_of_nonneg_left hfrac hpos_pref
      _ = (Real.pi / Real.sqrt 6) * (9 / 16 : ℝ) * ((t : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt M) := by
          rw [← hmul_M]; ring
      _ ≤ (Real.pi / Real.sqrt 6) * (9 / 16 : ℝ) *
            (Real.sqrt (24 / 23) * ((t : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt N)) := by
          gcongr
          rw [div_eq_mul_inv, div_eq_mul_inv]
          calc (t : ℝ) ^ ((3 : ℝ) / 2) * (Real.sqrt M)⁻¹
              ≤ (t : ℝ) ^ ((3 : ℝ) / 2) * (Real.sqrt (24 / 23) * (Real.sqrt N)⁻¹) := by
                gcongr
            _ = Real.sqrt (24 / 23) * ((t : ℝ) ^ ((3 : ℝ) / 2) * (Real.sqrt N)⁻¹) := by ring
      _ ≤ 2 * ((t : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt N) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hconst (by positivity)
  let Δ₂ : ℝ := (((t : ℝ) + 3) / 2) * Real.log r
  have hΔ₂_abs : |Δ₂| ≤ 3 * ((t : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt N) := by
    have hr_le1 : r ≤ 1 := by linarith
    have hlog_r : |Real.log r| ≤ (9 / 8 : ℝ) * Real.sqrt ((t : ℝ) / M) := by
      refine (abs_log_le_of_mem_Ioc hr_pos hr_le1).trans ?_
      calc (1 - r) / r ≤ ((1 / 2 : ℝ) * Real.sqrt ((t : ℝ) / M)) / (4 / 9 : ℝ) :=
            div_le_div₀ (by positivity) hr_ub (by norm_num) hr_lb.le
        _ = (9 / 8 : ℝ) * Real.sqrt ((t : ℝ) / M) := by ring
    have ht3 : ((t : ℝ) + 3) / 2 ≤ 2 * (t : ℝ) := by
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      linarith
    have hmul_sqrt : (t : ℝ) * Real.sqrt ((t : ℝ) / M) =
        (t : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt M := by
      rw [ht32_eq, Real.sqrt_div ht_pos.le]; ring
    have hconst : (9 / 4 : ℝ) * Real.sqrt (24 / 23) ≤ 3 := by
      have hs24 : Real.sqrt (24 / 23) < 11 / 10 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    rw [abs_mul, abs_of_pos (by positivity)]
    calc (((t : ℝ) + 3) / 2) * |Real.log r|
        ≤ (2 * (t : ℝ)) * ((9 / 8 : ℝ) * Real.sqrt ((t : ℝ) / M)) :=
          mul_le_mul ht3 hlog_r (abs_nonneg _) (by positivity)
      _ = (9 / 4 : ℝ) * ((t : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt M) := by rw [← hmul_sqrt]; ring
      _ ≤ (9 / 4 : ℝ) * (Real.sqrt (24 / 23) * ((t : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt N)) := by
          gcongr
          rw [div_eq_mul_inv, div_eq_mul_inv]
          calc (t : ℝ) ^ ((3 : ℝ) / 2) * (Real.sqrt M)⁻¹
              ≤ (t : ℝ) ^ ((3 : ℝ) / 2) * (Real.sqrt (24 / 23) * (Real.sqrt N)⁻¹) := by
                gcongr
            _ = Real.sqrt (24 / 23) * ((t : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt N) := by
                rw [div_eq_mul_inv]; ring
      _ ≤ 3 * ((t : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt N) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right hconst (by positivity)
  let m2 : ℝ := (mu 2 (Complex.I * y)).re
  have hm2_ge : 3 / 4 ≤ 12 * m2 := by
    have := re_mu_two_ge_one_div_sixteen_of_le_nine_fiftieths hy0 hy9
    linarith
  have hm2_lt : 12 * m2 < 1 := by
    have := re_mu_two_lt_one_div_twelve_of_le_nine_fiftieths hy0 hy9
    linarith
  let Δ₃ : ℝ := -(1 / 2 : ℝ) * Real.log (12 * m2)
  have hΔ₃_abs : |Δ₃| ≤ 1 * ((t : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt N) := by
    have hlog_m : |Real.log (12 * m2)| ≤ (1 - 12 * m2) / (3 / 4) := by
      refine (abs_log_le_of_mem_Ioc (by linarith) hm2_lt.le).trans ?_
      exact div_le_div_of_nonneg_left (by linarith) (by norm_num) hm2_ge
    have h1m : 1 - 12 * m2 ≤ 3 * y / Real.pi := by
      have hlo := re_mu_two_ge_one_div_twelve_sub hy0 (hy9.trans (by norm_num))
      change 1 / 12 - y / (4 * Real.pi) ≤ m2 at hlo
      have h3y : 12 * (y / (4 * Real.pi)) = 3 * y / Real.pi := by ring
      linarith
    have hy_le : 3 * y / Real.pi ≤ Real.sqrt ((t : ℝ) / N) := by
      have hy_lt : y < Real.sqrt ((t : ℝ) / (23 * N)) := by
        have h1 := saddlePoint_lt_saddleLeading ht htN
        rw [saddleLeading_def] at h1
        have h2 : (t : ℝ) / (24 * M) < (t : ℝ) / (23 * N) :=
          div_lt_div_of_pos_left ht_pos (by positivity) (by linarith)
        exact h1.trans (Real.sqrt_lt_sqrt (div_pos ht_pos (by positivity)).le h2)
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
        _ ≤ Real.sqrt ((t : ℝ) / N) := by nlinarith [Real.sqrt_nonneg ((t : ℝ) / N)]
    have hsqrt_le : Real.sqrt ((t : ℝ) / N) ≤ (t : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt N := by
      rw [Real.sqrt_div ht_pos.le, ht32_eq]
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Real.sqrt_nonneg _) ht1)
        (Real.sqrt_nonneg _)
    dsimp [Δ₃]
    rw [abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |Real.log (12 * m2)|
        ≤ (1 / 2 : ℝ) * ((1 - 12 * m2) / (3 / 4)) := by gcongr
      _ ≤ (1 / 2 : ℝ) * (Real.sqrt ((t : ℝ) / N) / (3 / 4)) := by gcongr; exact h1m.trans hy_le
      _ ≤ 1 * Real.sqrt ((t : ℝ) / N) := by linarith [Real.sqrt_nonneg ((t : ℝ) / N)]
      _ ≤ 1 * ((t : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt N) := by gcongr
  refine ⟨v, Δ₁ + Δ₂ + Δ₃, hv1, hv2, ?_, ?_⟩
  · have hsum_nn : 0 ≤ (t : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt N := by positivity
    calc |Δ₁ + Δ₂ + Δ₃|
        ≤ |Δ₁| + |Δ₂| + |Δ₃| := (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
      _ ≤ 2 * ((t : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt N) +
            3 * ((t : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt N) +
            1 * ((t : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt N) :=
          add_le_add (add_le_add hΔ₁_abs hΔ₂_abs) hΔ₃_abs
      _ ≤ 10 * ((t : ℝ) ^ ((3 : ℝ) / 2) / Real.sqrt N) := by linarith
  · have hy_pow : y ^ ((3 : ℝ) / 2) * y ^ ((t : ℝ) / 2) =
        y₀ ^ (((t : ℝ) + 3) / 2) * Real.exp Δ₂ := by
      rw [← Real.rpow_add hy0, show ((3 : ℝ) / 2) + (t : ℝ) / 2 = ((t : ℝ) + 3) / 2 by ring]
      have hyr : y = y₀ * r := by dsimp [r]; field_simp [hy₀0.ne']
      rw [hyr, Real.mul_rpow hy₀0.le hr_pos.le, Real.rpow_def_of_pos hr_pos]
      congr 2; ring
    have hexp_sadd :
        Real.exp (2 * Real.pi * M * y) * Real.exp (Real.pi * (t : ℝ) / (12 * y)) =
          Real.exp ((2 * Real.pi / Real.sqrt 6) * Real.sqrt t * Real.sqrt M) * Real.exp Δ₁ := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1; dsimp [Δ₁]; ring
    have hm2_inv : (Real.sqrt ((t : ℝ) * m2))⁻¹ =
        (Real.sqrt ((t : ℝ) / 12))⁻¹ * Real.exp Δ₃ := by
      have hm2_pos : 0 < m2 := by linarith
      rw [show (t : ℝ) * m2 = ((t : ℝ) / 12) * (12 * m2) by ring,
        Real.sqrt_mul (by positivity), mul_inv,
        Real.sqrt_eq_rpow (12 * m2), ← Real.rpow_neg (by positivity),
        Real.rpow_def_of_pos (by positivity)]
      congr 2; dsimp [Δ₃]; ring
    rw [ha_eq]
    calc y ^ ((3 : ℝ) / 2) * Real.exp (2 * Real.pi * M * y) *
          (y ^ ((t : ℝ) / 2) * Real.exp (Real.pi * (t : ℝ) / (12 * y)) *
            Real.exp ((t : ℝ) * v * Real.exp (-2 * Real.pi / y))) /
          Real.sqrt ((t : ℝ) * m2)
        = (y ^ ((3 : ℝ) / 2) * y ^ ((t : ℝ) / 2)) *
            (Real.exp (2 * Real.pi * M * y) * Real.exp (Real.pi * (t : ℝ) / (12 * y))) *
            (Real.sqrt ((t : ℝ) * m2))⁻¹ *
            Real.exp ((t : ℝ) * v * Real.exp (-2 * Real.pi / y)) := by
          rw [div_eq_mul_inv]; ring
      _ = (y₀ ^ (((t : ℝ) + 3) / 2) * Real.exp Δ₂) *
            (Real.exp ((2 * Real.pi / Real.sqrt 6) * Real.sqrt t * Real.sqrt M) * Real.exp Δ₁) *
            ((Real.sqrt ((t : ℝ) / 12))⁻¹ * Real.exp Δ₃) *
            Real.exp ((t : ℝ) * v * Real.exp (-2 * Real.pi / y)) := by
          rw [hy_pow, hexp_sadd, hm2_inv]
      _ = ((y₀ ^ (((t : ℝ) + 3) / 2) / Real.sqrt ((t : ℝ) / 12)) *
            Real.exp ((2 * Real.pi / Real.sqrt 6) * Real.sqrt t * Real.sqrt M)) *
            (Real.exp Δ₁ * Real.exp Δ₂ * Real.exp Δ₃) *
            Real.exp ((t : ℝ) * v * Real.exp (-2 * Real.pi / y)) := by
          rw [div_eq_mul_inv]; ring
      _ = multipartitionMain t N * Real.exp (Δ₁ + Δ₂ + Δ₃) *
            Real.exp ((t : ℝ) * v * Real.exp (-2 * Real.pi / y)) := by
          rw [saddleLeading_main_prefactor ht htN, multipartitionMain_def,
            ← Real.exp_add, ← Real.exp_add]
          ring

/-- Decay of the Dedekind eta exponential tail `(t : ℝ) * v * exp (-2π / saddlePoint t N)` under
`t ≤ C₀ * N ^ (1 - ε)` (`ε > 0`, `C₀ > 0`). -/
theorem exists_eta_tail_bound_of_rpow_le {ε C₀ : ℝ} (hε : 0 < ε) (hC₀ : 0 < C₀) :
    ∃ K > (0 : ℝ), ∀ {t N : ℕ}, 0 < t → t < N → (t : ℝ) ≤ C₀ * (N : ℝ) ^ (1 - ε) →
      ∀ {v : ℝ}, 0 ≤ v → v ≤ 1.01 →
        |Real.exp ((t : ℝ) * v * Real.exp (-2 * Real.pi / saddlePoint t N)) - 1| ≤
          K / Real.sqrt ((N : ℝ) * t) := by
  let k : ℕ := Nat.ceil (4 / ε) + 1
  have hk_eps : (4 : ℝ) ≤ (k : ℝ) * ε := by
    have hc : 4 / ε ≤ (Nat.ceil (4 / ε) : ℝ) := Nat.le_ceil _
    have hle : 4 / ε ≤ (k : ℝ) := hc.trans (by exact_mod_cast Nat.le_succ _)
    exact (div_le_iff₀ hε).mp hle
  let K₀ : ℝ := (k.factorial : ℝ) * C₀ ^ ((k : ℝ) / 2) / (30 : ℝ) ^ k
  have hcore : ∀ {t N : ℕ}, 0 < t → t < N → (t : ℝ) ≤ C₀ * (N : ℝ) ^ (1 - ε) →
      (t : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt N * Real.exp (-2 * Real.pi / saddlePoint t N) ≤ K₀ := by
    intro t N ht htN ht_le
    have hN : 0 < N := ht.trans htN
    have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
    have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
    have hM_pos : 0 < shiftedWeight t N := shiftedWeight_pos ht htN
    let y : ℝ := saddlePoint t N
    have hy0 : 0 < y := saddlePoint_pos ht hN
    have hM_N : (23 / 24 : ℝ) * (N : ℝ) < shiftedWeight t N := shiftedWeight_gt_mul_N hN htN
    have hy_lt : y < Real.sqrt ((t : ℝ) / (23 * N)) := by
      have h1 := saddlePoint_lt_saddleLeading ht htN
      rw [saddleLeading_def] at h1
      have h2 : (t : ℝ) / (24 * shiftedWeight t N) < (t : ℝ) / (23 * N) :=
        div_lt_div_of_pos_left ht_pos (by positivity) (by linarith)
      exact h1.trans (Real.sqrt_lt_sqrt (div_pos ht_pos (by positivity)).le h2)
    have h30_le : 30 * Real.sqrt ((N : ℝ) / t) ≤ 2 * Real.pi / y := by
      have hpi23 : 30 ≤ 2 * Real.pi * Real.sqrt 23 := by
        have hs23 : (239 / 50 : ℝ) < Real.sqrt 23 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
        nlinarith [Real.pi_gt_d2]
      have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
      have hsN_ne : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
      have hs23_ne : Real.sqrt 23 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 23)).ne'
      have hy_eq_inv : (Real.sqrt ((t : ℝ) / (23 * N)))⁻¹ =
          Real.sqrt 23 * Real.sqrt ((N : ℝ) / t) := by
        rw [Real.sqrt_div ht_pos.le, Real.sqrt_mul (by norm_num), Real.sqrt_div hN_pos.le]
        field_simp [hst_ne, hsN_ne, hs23_ne]
      calc 30 * Real.sqrt ((N : ℝ) / t)
          ≤ (2 * Real.pi * Real.sqrt 23) * Real.sqrt ((N : ℝ) / t) :=
            mul_le_mul_of_nonneg_right hpi23 (Real.sqrt_nonneg _)
        _ = 2 * Real.pi * (Real.sqrt ((t : ℝ) / (23 * N)))⁻¹ := by rw [hy_eq_inv]; ring
        _ ≤ 2 * Real.pi * y⁻¹ := mul_le_mul_of_nonneg_left (inv_anti₀ hy0 hy_lt.le) (by positivity)
        _ = 2 * Real.pi / y := (div_eq_mul_inv _ _).symm
    have hexp_le : Real.exp (-2 * Real.pi / y) ≤
        (k.factorial : ℝ) / ((30 : ℝ) ^ k * ((N : ℝ) / t) ^ ((k : ℝ) / 2)) := by
      have hpow := Real.pow_div_factorial_le_exp (x := 30 * Real.sqrt ((N : ℝ) / t))
        (by positivity) k
      have hrpow_k : (30 * Real.sqrt ((N : ℝ) / t)) ^ k =
          (30 : ℝ) ^ k * ((N : ℝ) / t) ^ ((k : ℝ) / 2) := by
        rw [mul_pow, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast (((N : ℝ) / t) ^ (1 / 2 : ℝ)) k,
          ← Real.rpow_mul (by positivity), show (1 / 2 : ℝ) * (k : ℝ) = (k : ℝ) / 2 by ring]
      rw [hrpow_k] at hpow
      have h1 : Real.exp (-2 * Real.pi / y) ≤ Real.exp (-(30 * Real.sqrt ((N : ℝ) / t))) := by
        rw [show -2 * Real.pi / y = -(2 * Real.pi / y) by ring]
        exact Real.exp_le_exp.mpr (neg_le_neg h30_le)
      have h2 : Real.exp (-(30 * Real.sqrt ((N : ℝ) / t))) ≤
          (k.factorial : ℝ) / ((30 : ℝ) ^ k * ((N : ℝ) / t) ^ ((k : ℝ) / 2)) := by
        rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
        rw [div_le_iff₀ (by positivity)] at hpow
        linarith
      exact h1.trans h2
    have hNt_ge : (C₀⁻¹ : ℝ) * (N : ℝ) ^ ε ≤ (N : ℝ) / t := by
      have hNε : (N : ℝ) / (C₀ * (N : ℝ) ^ (1 - ε)) = (C₀⁻¹ : ℝ) * (N : ℝ) ^ ε := by
        have hr : (N : ℝ) / (N : ℝ) ^ (1 - ε) = (N : ℝ) ^ ε := by
          calc (N : ℝ) / (N : ℝ) ^ (1 - ε)
              = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 - ε)) := by
                rw [div_eq_mul_inv, Real.rpow_one, Real.rpow_neg hN_pos.le]
            _ = (N : ℝ) ^ ε := by rw [← Real.rpow_add hN_pos]; congr 1; ring
        calc (N : ℝ) / (C₀ * (N : ℝ) ^ (1 - ε))
            = (C₀⁻¹) * ((N : ℝ) / (N : ℝ) ^ (1 - ε)) := by ring
          _ = C₀⁻¹ * (N : ℝ) ^ ε := by rw [hr]
      calc (C₀⁻¹ : ℝ) * (N : ℝ) ^ ε
          = (N : ℝ) / (C₀ * (N : ℝ) ^ (1 - ε)) := hNε.symm
        _ ≤ (N : ℝ) / t := div_le_div_of_nonneg_left hN_pos.le ht_pos ht_le
    have hrpow_ge : C₀ ^ (-((k : ℝ) / 2)) * (N : ℝ) ^ ((k : ℝ) * ε / 2) ≤
        ((N : ℝ) / t) ^ ((k : ℝ) / 2) := by
      have hr1 := Real.rpow_le_rpow (by positivity) hNt_ge (by positivity : 0 ≤ (k : ℝ) / 2)
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.inv_rpow hC₀.le, ← Real.rpow_neg hC₀.le,
        ← Real.rpow_mul hN_pos.le] at hr1
      simpa only [show ε * ((k : ℝ) / 2) = (k : ℝ) * ε / 2 by ring] using hr1
    have hpref_le : (t : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt N ≤ (N : ℝ) ^ (2 : ℝ) := by
      have ht_le_N : (t : ℝ) ≤ (N : ℝ) := by exact_mod_cast htN.le
      have h1 : (t : ℝ) ^ ((3 : ℝ) / 2) ≤ (N : ℝ) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow ht_pos.le ht_le_N (by norm_num)
      have h2 : (N : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt N = (N : ℝ) ^ (2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hN_pos]; norm_num
      calc (t : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt N
          ≤ (N : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt N :=
            mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        _ = (N : ℝ) ^ (2 : ℝ) := h2
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hN_pow : (N : ℝ) ^ (2 : ℝ) ≤ (N : ℝ) ^ ((k : ℝ) * ε / 2) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    calc (t : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt N * Real.exp (-2 * Real.pi / y)
        ≤ (N : ℝ) ^ ((k : ℝ) * ε / 2) *
            ((k.factorial : ℝ) / ((30 : ℝ) ^ k * ((N : ℝ) / t) ^ ((k : ℝ) / 2))) :=
          mul_le_mul (hpref_le.trans hN_pow) hexp_le (Real.exp_pos _).le (by positivity)
      _ ≤ (N : ℝ) ^ ((k : ℝ) * ε / 2) *
            ((k.factorial : ℝ) / ((30 : ℝ) ^ k *
              (C₀ ^ (-((k : ℝ) / 2)) * (N : ℝ) ^ ((k : ℝ) * ε / 2)))) := by
          gcongr
      _ = K₀ := by
          dsimp [K₀]
          have hC : C₀ ^ (-((k : ℝ) / 2)) = (C₀ ^ ((k : ℝ) / 2))⁻¹ :=
            Real.rpow_neg hC₀.le _
          have hNr_ne : (N : ℝ) ^ ((k : ℝ) * ε / 2) ≠ 0 :=
            (Real.rpow_pos_of_pos hN_pos _).ne'
          have hCr_ne : C₀ ^ ((k : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hC₀ _).ne'
          rw [hC]
          field_simp [hNr_ne, hCr_ne]
  let Ncut : ℕ := Nat.ceil ((3 * K₀) ^ 2) + 1
  let S : Set (ℕ × ℕ) := Set.Ico 1 Ncut ×ˢ Set.Ico 1 Ncut
  have hS_fin : S.Finite := (Set.finite_Ico 1 Ncut).prod (Set.finite_Ico 1 Ncut)
  let tailFn : ℕ × ℕ → ℝ := fun p ↦
    |Real.exp ((p.1 : ℝ) * 1.01 * Real.exp (-2 * Real.pi / saddlePoint p.1 p.2)) - 1| *
      Real.sqrt ((p.2 : ℝ) * p.1)
  obtain ⟨B, hB⟩ := (hS_fin.image tailFn).bddAbove
  refine ⟨max (3 * K₀) B + 1, by positivity, ?_⟩
  intro t N ht htN ht_le v hv0 hv1
  have hN : 0 < N := ht.trans htN
  have ht_pos : 0 < (t : ℝ) := by exact_mod_cast ht
  have hN_pos : 0 < (N : ℝ) := by exact_mod_cast hN
  let x : ℝ := (t : ℝ) * v * Real.exp (-2 * Real.pi / saddlePoint t N)
  have hx_nn : 0 ≤ x := by positivity
  have hx_bound : x ≤ 1.01 * K₀ / Real.sqrt ((N : ℝ) * t) := by
    have hc := hcore ht htN ht_le
    have hmul : (t : ℝ) * Real.sqrt ((N : ℝ) * t) = (t : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt N := by
      rw [Real.sqrt_mul hN_pos.le,
        show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add ht_pos,
        Real.rpow_one, ← Real.sqrt_eq_rpow]
      ring
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hN_pos ht_pos))]
    calc x * Real.sqrt ((N : ℝ) * t)
        = v * ((t : ℝ) * Real.sqrt ((N : ℝ) * t) *
            Real.exp (-2 * Real.pi / saddlePoint t N)) := by
          dsimp [x]; ring
      _ = v * ((t : ℝ) ^ ((3 : ℝ) / 2) * Real.sqrt N *
            Real.exp (-2 * Real.pi / saddlePoint t N)) := by
          rw [hmul]
      _ ≤ 1.01 * K₀ := mul_le_mul hv1 hc (by positivity) (by norm_num)
  by_cases hN_large : Ncut ≤ N
  · have hN_sq : (3 * K₀) ^ 2 ≤ (N : ℝ) := by
      have h1 : (3 * K₀) ^ 2 ≤ (Nat.ceil ((3 * K₀) ^ 2) : ℝ) := Nat.le_ceil _
      have h2 : (Nat.ceil ((3 * K₀) ^ 2) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (Nat.le_of_succ_le hN_large)
      linarith
    have hNt_ge : 3 * K₀ ≤ Real.sqrt ((N : ℝ) * t) := by
      have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
      have hle_Nt : (N : ℝ) ≤ (N : ℝ) * t := le_mul_of_one_le_right hN_pos.le ht1
      exact Real.le_sqrt_of_sq_le (hN_sq.trans hle_Nt)
    have hx_half : x ≤ 1 / 2 := by
      refine hx_bound.trans ?_
      rw [div_le_iff₀ (Real.sqrt_pos.mpr (mul_pos hN_pos ht_pos))]
      have hK0_nn : 0 ≤ K₀ := by positivity
      calc 1.01 * K₀ ≤ (1 / 2 : ℝ) * (3 * K₀) := by linarith
        _ ≤ (1 / 2 : ℝ) * Real.sqrt ((N : ℝ) * t) := by gcongr
    have hexp_le : Real.exp x - 1 ≤ 2 * x := by
      have hneg : 1 - x ≤ Real.exp (-x) := Real.one_sub_le_exp_neg x
      have hinv : Real.exp x ≤ (1 - x)⁻¹ := by
        rw [← inv_inv (Real.exp x), ← Real.exp_neg]
        exact inv_anti₀ (by linarith) hneg
      have h1x : (1 - x)⁻¹ - 1 = x / (1 - x) := by
        field_simp [(by linarith : 1 - x ≠ 0)]
        ring
      have h2x : x / (1 - x) ≤ 2 * x := by
        rw [div_le_iff₀ (by linarith)]
        nlinarith
      linarith
    have hexp_nn : 0 ≤ Real.exp x - 1 := sub_nonneg.mpr (Real.one_le_exp hx_nn)
    rw [abs_of_nonneg hexp_nn]
    calc Real.exp x - 1 ≤ 2 * x := hexp_le
      _ ≤ 2 * (1.01 * K₀ / Real.sqrt ((N : ℝ) * t)) :=
          mul_le_mul_of_nonneg_left hx_bound zero_le_two
      _ = (2 * (1.01 * K₀)) / Real.sqrt ((N : ℝ) * t) := by ring
      _ ≤ (3 * K₀) / Real.sqrt ((N : ℝ) * t) := by
          refine div_le_div_of_nonneg_right ?_ (Real.sqrt_nonneg _)
          have hK0_nn : 0 ≤ K₀ := by positivity
          linarith
      _ ≤ (max (3 * K₀) B + 1) / Real.sqrt ((N : ℝ) * t) := by
          gcongr; linarith [le_max_left (3 * K₀) B]
  · push Not at hN_large
    have hmem : (t, N) ∈ S := ⟨⟨ht, htN.trans hN_large⟩, ⟨hN, hN_large⟩⟩
    have hsup : tailFn (t, N) ≤ B := hB (Set.mem_image_of_mem tailFn hmem)
    have hmono : Real.exp x - 1 ≤
        Real.exp ((t : ℝ) * 1.01 * Real.exp (-2 * Real.pi / saddlePoint t N)) - 1 := by
      have hx_le_101 : x ≤ (t : ℝ) * 1.01 * Real.exp (-2 * Real.pi / saddlePoint t N) := by
        dsimp [x]; gcongr
      linarith [Real.exp_le_exp.mpr hx_le_101]
    have hexp_nn : 0 ≤ Real.exp x - 1 := sub_nonneg.mpr (Real.one_le_exp hx_nn)
    have hle_B : |Real.exp x - 1| * Real.sqrt ((N : ℝ) * t) ≤ B := by
      rw [abs_of_nonneg hexp_nn]
      have h101_nn :
          0 ≤ Real.exp ((t : ℝ) * 1.01 * Real.exp (-2 * Real.pi / saddlePoint t N)) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (by positivity))
      calc (Real.exp x - 1) * Real.sqrt ((N : ℝ) * t)
          ≤ (Real.exp ((t : ℝ) * 1.01 * Real.exp (-2 * Real.pi / saddlePoint t N)) - 1) *
              Real.sqrt ((N : ℝ) * t) :=
            mul_le_mul_of_nonneg_right hmono (Real.sqrt_nonneg _)
        _ = tailFn (t, N) := by dsimp [tailFn]; rw [abs_of_nonneg h101_nn]
        _ ≤ B := hsup
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (mul_pos hN_pos ht_pos))]
    calc |Real.exp x - 1| * Real.sqrt ((N : ℝ) * t) ≤ B := hle_B
      _ ≤ (max (3 * K₀) B + 1) := by linarith [le_max_right (3 * K₀) B]

end Papers.arxiv_2607_09159
