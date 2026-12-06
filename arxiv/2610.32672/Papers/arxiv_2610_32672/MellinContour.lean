module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SeungJu Lee, "The Hardy-Littlewood
   asymptotic for prime pairs of fixed even difference from a uniform zeta-ratios conjecture",
   arXiv:2610.32672, https://arxiv.org/abs/2610.32672. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32672.MellinTransforms

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaZeroMoment
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Mellin Inversion with Crossed Zero Residues (`Lemma \ref{lem:contour}`, `(4.5)`--`(4.8)`)

Formalization of `Lemma \ref{lem:contour}` (equations `(4.5)`--`(4.8)`) in Section 4.1
(`\label{sec:mean-square}`) of SeungJu Lee, *The Hardy--Littlewood asymptotic for prime pairs
of fixed even difference from a uniform zeta-ratios conjecture* (`arXiv:2610.32672`).

## Main theorems

- `Papers.«arxiv-2610.32672».dirichletPoly_eq_contourRemainder_add_pole_sub_zero`:
  `Lemma \ref{lem:contour}`, `(4.5)`.
- `Papers.«arxiv-2610.32672».norm_contourRemainderQ_le`,
  `Papers.«arxiv-2610.32672».norm_poleResidueR_le`,
  `Papers.«arxiv-2610.32672».norm_zeroResidueZ_le`: `Lemma \ref{lem:contour}`, `(4.6)`--`(4.8)`.

## Formalization notes

In `norm_zeroResidueZ_le` (equation `(4.8)` of Lemma 4.1), the paper writes `M > 0`, whereas the
real-valued infinite series over crossed zeros `∑_{β > σ_0} x^{β - 1/2} (1 + |t - γ|)^{-M}` can
diverge for `0 < M ≤ 1`; the formalization states and proves `(4.8)` over the sharp real
convergence range `1 < M` (all downstream uses take `M = 8`).
-/

@[expose] public section

open Complex Real Filter Set Finset MeasureTheory Topology
open scoped ArithmeticFunction.vonMangoldt BigOperators Interval

namespace Papers.arxiv_2610_32672

/-! ### `Lemma \ref{lem:contour}` (`(4.5)`--`(4.8)`) -/

private lemma kappa_lt_two' {h : ℕ} (hh : 1 ≤ h) : kappa h < 2 := by
  rw [kappa_def]
  have hh1 : (1 : ℝ) ≤ (h : ℝ) := Nat.one_le_cast.mpr hh
  have : 1 / (25 * (h : ℝ)) ≤ 1 / 25 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  linarith

private lemma log_two_add_abs_add_le (t y : ℝ) :
    Real.log (2 + |t + y|) ≤ (1 / Real.log 2) * Real.log (2 + |t|) * (1 + |y|) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ht2 : (2 : ℝ) ≤ 2 + |t| := by linarith [abs_nonneg t]
  have hlog_t : Real.log 2 ≤ Real.log (2 + |t|) := Real.log_le_log (by norm_num) ht2
  have hprod : 2 + |t + y| ≤ (2 + |t|) * (1 + |y|) := by
    have := abs_add_le t y
    nlinarith [abs_nonneg t, abs_nonneg y]
  have hlog_sum : Real.log (2 + |t + y|) ≤ Real.log (2 + |t|) + Real.log (1 + |y|) :=
    (Real.log_le_log (by positivity) hprod).trans_eq
      (Real.log_mul (by positivity) (by positivity))
  have hlog_y : Real.log (1 + |y|) ≤ |y| := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + |y|)]
  have h1_le : (1 : ℝ) ≤ (1 / Real.log 2) * Real.log (2 + |t|) := by
    rw [one_div_mul_eq_div, one_le_div hlog2]; exact hlog_t
  have hy_le : |y| ≤ (1 / Real.log 2) * Real.log (2 + |t|) * |y| := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h1_le (abs_nonneg y)
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hlog_le : Real.log (2 + |t|) ≤ (1 / Real.log 2) * Real.log (2 + |t|) * 1 := by
    rw [mul_one]
    exact le_mul_of_one_le_left (Real.log_nonneg (by linarith [abs_nonneg t]))
      ((one_le_div hlog2).mpr hlog2_le)
  linarith [show (1 / Real.log 2) * Real.log (2 + |t|) * (1 + |y|) =
      (1 / Real.log 2) * Real.log (2 + |t|) * 1 +
        (1 / Real.log 2) * Real.log (2 + |t|) * |y| by ring]

/-- **`Lemma \ref{lem:contour}`, `(4.6)`**: under `ZetaRatiosHypothesis ϑ ν`,
`‖Q_x(t)‖ ≤ C * x^η * (log(2 + |t|))^2` for all `x ≥ 2` and `t : ℝ`. -/
theorem norm_contourRemainderQ_le {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ) (hϑ_hi : ϑ < thetaStar)
    (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4) (hrat : ZetaRatiosHypothesis ϑ ν)
    {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ t : ℝ,
      ‖contourRemainderQ W x t‖ ≤ C * x ^ eta * (Real.log (2 + |t|)) ^ 2 := by
  have _ := (⟨hϑ_lo, hϑ_hi, hν_lo, hν_hi⟩ : _ ∧ _ ∧ _ ∧ _)
  obtain ⟨C₁, hC₁, hlogd⟩ := exists_norm_logDeriv_riemannZeta_sigma0_le hrat
  obtain ⟨C₂, hC₂, hdec⟩ := mellinTransform_smoothCompact_rpow_decay hh hW eta eta 4
  let C₀ : ℝ := C₁ * (1 / Real.log 2) ^ 2 * C₂ * 2
  let C : ℝ := (2 * Real.pi)⁻¹ * (C₀ * ∫ y : ℝ, (1 + y ^ 2)⁻¹) + 1
  refine ⟨C, by positivity, fun x hx t ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  rw [contourRemainderQ_def, norm_mul, norm_neg, one_div, norm_inv, norm_mul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_I, mul_one,
    show ‖(2 : ℂ)‖ = 2 by norm_num]
  have hpt : ∀ y : ℝ,
      ‖logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
        ((eta : ℂ) + (y : ℂ) * Complex.I)) *
        (x : ℂ) ^ ((eta : ℂ) + (y : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I) * Complex.I‖ ≤
      (C₀ * x ^ eta * (Real.log (2 + |t|)) ^ 2) * (1 + y ^ 2)⁻¹ := by
    intro y
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one]
    have hw_eq : (1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((eta : ℂ) + (y : ℂ) * Complex.I) =
        (sigma0 : ℂ) + ((t + y : ℝ) : ℂ) * Complex.I := by
      rw [sigma0_def]; push_cast; ring
    have hld := hlogd (t + y)
    rw [← hw_eq] at hld
    have hlog_sq : (Real.log (2 + |t + y|)) ^ 2 ≤
        ((1 / Real.log 2) ^ 2 * (Real.log (2 + |t|)) ^ 2) * (1 + |y|) ^ 2 := by
      have hlin := log_two_add_abs_add_le t y
      have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith [abs_nonneg (t + y)])) hlin 2
      exact hsq.trans_eq (by ring)
    have hpow : ‖(x : ℂ) ^ ((eta : ℂ) + (y : ℂ) * Complex.I)‖ = x ^ eta := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos]; simp
    have hmel := hdec ((eta : ℂ) + (y : ℂ) * Complex.I) (by simp) (by simp)
    have him_eta : ((eta : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
    rw [him_eta] at hmel
    have hy_comb : (1 + |y|) ^ 2 * (1 + |y|) ^ (-4 : ℝ) ≤ 2 * (1 + y ^ 2)⁻¹ := by
      have hy1 : 0 < 1 + |y| := by linarith [abs_nonneg y]
      rw [show (1 + |y|) ^ 2 = (1 + |y|) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hy1,
        show (2 : ℝ) + -4 = -2 by norm_num, Real.rpow_neg hy1.le, Real.rpow_two,
        ← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [abs_nonneg y, sq_abs y]
    calc ‖logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
          ((eta : ℂ) + (y : ℂ) * Complex.I))‖ *
          ‖(x : ℂ) ^ ((eta : ℂ) + (y : ℂ) * Complex.I)‖ *
          ‖mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I)‖
        ≤ (C₁ * ((1 / Real.log 2) ^ 2 * (Real.log (2 + |t|)) ^ 2 * (1 + |y|) ^ 2)) *
            x ^ eta * (C₂ * (1 + |y|) ^ (-4 : ℝ)) := by
          refine mul_le_mul (mul_le_mul (hld.trans (mul_le_mul_of_nonneg_left hlog_sq hC₁.le))
            hpow.le (norm_nonneg _) (by positivity)) hmel (norm_nonneg _) (by positivity)
      _ = (C₁ * (1 / Real.log 2) ^ 2 * C₂ * x ^ eta * (Real.log (2 + |t|)) ^ 2) *
            ((1 + |y|) ^ 2 * (1 + |y|) ^ (-4 : ℝ)) := by ring
      _ ≤ (C₁ * (1 / Real.log 2) ^ 2 * C₂ * x ^ eta * (Real.log (2 + |t|)) ^ 2) *
            (2 * (1 + y ^ 2)⁻¹) := by gcongr
      _ = (C₀ * x ^ eta * (Real.log (2 + |t|)) ^ 2) * (1 + y ^ 2)⁻¹ := by
          dsimp only [C₀]; ring
  have hint_le : ‖∫ y : ℝ, logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
        ((eta : ℂ) + (y : ℂ) * Complex.I)) *
        (x : ℂ) ^ ((eta : ℂ) + (y : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I) * Complex.I‖ ≤
      (C₀ * x ^ eta * (Real.log (2 + |t|)) ^ 2) * ∫ y : ℝ, (1 + y ^ 2)⁻¹ := by
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.norm_integral_le_of_norm_le
      (integrable_inv_one_add_sq.const_mul _) (Filter.Eventually.of_forall hpt)
  have hlog_ge : 0 ≤ Real.log (2 + |t|) := Real.log_nonneg (by linarith [abs_nonneg t])
  calc (2 * Real.pi)⁻¹ *
        ‖∫ y : ℝ, logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
          ((eta : ℂ) + (y : ℂ) * Complex.I)) *
          (x : ℂ) ^ ((eta : ℂ) + (y : ℂ) * Complex.I) *
          mellinTransform (fun u ↦ (W u : ℂ)) ((eta : ℂ) + (y : ℂ) * Complex.I) * Complex.I‖
      ≤ (2 * Real.pi)⁻¹ * ((C₀ * x ^ eta * (Real.log (2 + |t|)) ^ 2) *
          ∫ y : ℝ, (1 + y ^ 2)⁻¹) := by gcongr
    _ = ((2 * Real.pi)⁻¹ * (C₀ * ∫ y : ℝ, (1 + y ^ 2)⁻¹)) *
          (x ^ eta * (Real.log (2 + |t|)) ^ 2) := by ring
    _ ≤ C * (x ^ eta * (Real.log (2 + |t|)) ^ 2) := by
          gcongr; dsimp only [C]; linarith
    _ = C * x ^ eta * (Real.log (2 + |t|)) ^ 2 := by ring

/-- **`Lemma \ref{lem:contour}`, `(4.7)`**: for every `M > 0`,
`‖R_x(t)‖ ≤ C * x^{1/2} * (1 + |t|)^{-M}` for all `x ≥ 2` and `t : ℝ`. -/
theorem norm_poleResidueR_le {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W)
    {M : ℝ} (hM : 0 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ t : ℝ,
      ‖poleResidueR W x t‖ ≤ C * x ^ (1 / 2 : ℝ) * (1 + |t|) ^ (-M) := by
  have _ := hM
  obtain ⟨C, hC, hdec⟩ := mellinTransform_smoothCompact_rpow_decay hh hW (1 / 2) (1 / 2) M
  refine ⟨C, hC, fun x hx t ↦ ?_⟩
  rw [poleResidueR_def, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
  have hre : ((1 / 2 : ℂ) - (t : ℂ) * Complex.I).re = 1 / 2 := by simp
  have him : |((1 / 2 : ℂ) - (t : ℂ) * Complex.I).im| = |t| := by simp
  rw [hre]
  have h1 := hdec ((1 / 2 : ℂ) - (t : ℂ) * Complex.I) (by simp) (by simp)
  rw [him] at h1
  calc x ^ (1 / 2 : ℝ) * ‖mellinTransform (fun u ↦ (W u : ℂ)) ((1 / 2 : ℂ) - (t : ℂ) * Complex.I)‖
      ≤ x ^ (1 / 2 : ℝ) * (C * (1 + |t|) ^ (-M)) := by gcongr
    _ = C * x ^ (1 / 2 : ℝ) * (1 + |t|) ^ (-M) := by ring

private lemma summable_zeroResidueZ_majorant {x t M : ℝ} (hx : 2 ≤ x) (hM : 1 < M) :
    Summable fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ sigma0 < ρ.re ∧ ρ.re < 1} ↦
      (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2) * (1 + |t - ρ.1.im|) ^ (-M) := by
  obtain ⟨C₀, hC₀, hcount⟩ := RiemannZeta.exists_zetaZeroCount_zero_le
  let N₀ : ℕ := Nat.ceil (|t| + 2)
  set ε : ℝ := (M - 1) / 2
  have hε : 0 < ε := by dsimp only [ε]; linarith
  have hsum_nat : Summable fun j : ℕ ↦
      (C₀ * ((N₀ : ℝ) + (2 : ℝ) ^ (j + 1)) * Real.log ((N₀ : ℝ) + (2 : ℝ) ^ (j + 1))) *
        x ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (-M) := by
    have hgeom : Summable fun j : ℕ ↦ ((2 : ℝ) ^ (-ε)) ^ j :=
      summable_geometric_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    refine (hgeom.mul_left
      (C₀ * ε⁻¹ * ((N₀ : ℝ) + 2) ^ (1 + ε) * x ^ (1 / 2 : ℝ))).of_nonneg_of_le
      (fun j ↦ by
        have hT2 : (2 : ℝ) ≤ (N₀ : ℝ) + (2 : ℝ) ^ (j + 1) := by
          have : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
            rw [pow_succ']
            have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
            linarith
          linarith [Nat.cast_nonneg (α := ℝ) N₀]
        have hlog_nn : 0 ≤ Real.log ((N₀ : ℝ) + (2 : ℝ) ^ (j + 1)) :=
          Real.log_nonneg (by linarith)
        positivity) fun j ↦ ?_
    set T_j : ℝ := (N₀ : ℝ) + (2 : ℝ) ^ (j + 1)
    have hT_pos : 0 < T_j := by dsimp only [T_j]; positivity
    have h2j_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
    have hT_le : T_j ≤ ((N₀ : ℝ) + 2) * (2 : ℝ) ^ j := by
      dsimp only [T_j]
      rw [pow_succ']
      nlinarith [Nat.cast_nonneg (α := ℝ) N₀]
    have hlog : Real.log T_j ≤ T_j ^ ε / ε := Real.log_le_rpow_div hT_pos.le hε
    have hT_rpow : T_j * T_j ^ ε = T_j ^ (1 + ε) := by
      rw [← Real.rpow_one_add' hT_pos.le (by linarith)]
    have hT_pow_le : T_j ^ (1 + ε) ≤ ((N₀ : ℝ) + 2) ^ (1 + ε) * ((2 : ℝ) ^ j) ^ (1 + ε) := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow hT_pos.le hT_le (by linarith)
    have h2_pow : ((2 : ℝ) ^ j) ^ (1 + ε) * ((2 : ℝ) ^ j) ^ (-M) = ((2 : ℝ) ^ (-ε)) ^ j := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < (2 : ℝ) ^ j)]
      rw [show (1 + ε + -M : ℝ) = -ε by dsimp only [ε]; ring]
      rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num), Real.rpow_natCast]
    calc (C₀ * T_j * Real.log T_j) * x ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (-M)
        ≤ (C₀ * T_j * (T_j ^ ε / ε)) * x ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (-M) := by gcongr
      _ = C₀ * ε⁻¹ * (T_j * T_j ^ ε) * x ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (-M) := by
            rw [div_eq_mul_inv]; ring
      _ = C₀ * ε⁻¹ * T_j ^ (1 + ε) * x ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (-M) := by
            rw [hT_rpow]
      _ ≤ C₀ * ε⁻¹ * (((N₀ : ℝ) + 2) ^ (1 + ε) * ((2 : ℝ) ^ j) ^ (1 + ε)) *
            x ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (-M) := by gcongr
      _ = C₀ * ε⁻¹ * ((N₀ : ℝ) + 2) ^ (1 + ε) * x ^ (1 / 2 : ℝ) *
            (((2 : ℝ) ^ j) ^ (1 + ε) * ((2 : ℝ) ^ j) ^ (-M)) := by ring
      _ = C₀ * ε⁻¹ * ((N₀ : ℝ) + 2) ^ (1 + ε) * x ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ (-ε)) ^ j := by
            rw [h2_pow]
  let bucket : {ρ : ℂ // riemannZeta ρ = 0 ∧ sigma0 < ρ.re ∧ ρ.re < 1} → ℕ :=
    fun ρ ↦ Nat.log 2 (Nat.floor |t - ρ.1.im| + 1)
  have hfin : ∀ (j : ℕ) (F : Finset {ρ : ℂ // riemannZeta ρ = 0 ∧ sigma0 < ρ.re ∧ ρ.re < 1}),
      (∀ ρ ∈ F, bucket ρ = j) →
      ∑ ρ ∈ F, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (-M) ≤
        (C₀ * ((N₀ : ℝ) + (2 : ℝ) ^ (j + 1)) * Real.log ((N₀ : ℝ) + (2 : ℝ) ^ (j + 1))) *
          x ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (-M) := by
    intro j F hF
    let T_j : ℝ := (N₀ : ℝ) + (2 : ℝ) ^ (j + 1)
    rw [← Finset.sum_mul, ← Finset.sum_mul]
    have hsub : F.image Subtype.val ⊆ RiemannZeta.zetaZerosInBox 0 T_j := by
      intro z hz
      obtain ⟨ρ, hρF, rfl⟩ := Finset.mem_image.mp hz
      rw [RiemannZeta.mem_zetaZerosInBox]
      refine ⟨ρ.2.1, ?_, ρ.2.2.2.le, ?_⟩
      · have hs0 : (0 : ℝ) < sigma0 := by rw [sigma0_eq]; norm_num
        linarith [hs0, ρ.2.2.1]
      · have hb := hF ρ hρF
        have hlt_nat : Nat.floor |t - ρ.1.im| + 1 < 2 ^ (j + 1) := by
          rw [← hb]
          exact Nat.lt_pow_succ_log_self (by norm_num) _
        have hlt_real : (Nat.floor |t - ρ.1.im| : ℝ) + 1 < (2 : ℝ) ^ (j + 1) := by
          exact_mod_cast hlt_nat
        have hfl : |t - ρ.1.im| < (2 : ℝ) ^ (j + 1) :=
          (Nat.lt_floor_add_one _).trans hlt_real
        have him : |ρ.1.im| ≤ |t| + |t - ρ.1.im| := by
          have := abs_sub_le 0 t ρ.1.im; simp at this; linarith [abs_sub_comm t ρ.1.im]
        have hN0 : |t| + 2 ≤ (N₀ : ℝ) := Nat.le_ceil _
        dsimp only [T_j]; linarith
    have hord_sum : ∑ ρ ∈ F, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) ≤
        (RiemannZeta.zetaZeroCount 0 T_j : ℝ) := by
      rw [← Nat.cast_sum, Nat.cast_le, ← Finset.sum_image (fun _ _ _ _ h ↦ Subtype.ext h)]
      exact (Finset.sum_le_sum_of_subset hsub).trans_eq rfl
    have hT_ge2 : 2 ≤ T_j := by
      have hN0 : (2 : ℝ) ≤ (N₀ : ℝ) := le_trans (by linarith [abs_nonneg t]) (Nat.le_ceil _)
      dsimp only [T_j]
      linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (j + 1)]
    have hcnt := hcount T_j hT_ge2
    gcongr
    linarith
  refine summable_of_sum_le
    (c := ∑' j : ℕ, (C₀ * ((N₀ : ℝ) + (2 : ℝ) ^ (j + 1)) *
      Real.log ((N₀ : ℝ) + (2 : ℝ) ^ (j + 1))) * x ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (-M))
    (fun _ ↦ by positivity) fun F ↦ ?_
  calc ∑ ρ ∈ F, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2) *
          (1 + |t - ρ.1.im|) ^ (-M)
      ≤ ∑ ρ ∈ F, (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (1 / 2 : ℝ) *
          ((2 : ℝ) ^ (bucket ρ)) ^ (-M) := by
        refine Finset.sum_le_sum fun ρ _ ↦ ?_
        have h2_le_nat : 2 ^ (bucket ρ) ≤ Nat.floor |t - ρ.1.im| + 1 :=
          Nat.pow_log_le_self 2 (Nat.succ_ne_zero _)
        have h2_le : (2 : ℝ) ^ (bucket ρ) ≤ 1 + |t - ρ.1.im| := by
          have h1 : (2 : ℝ) ^ (bucket ρ) ≤ (Nat.floor |t - ρ.1.im| : ℝ) + 1 := by
            exact_mod_cast h2_le_nat
          linarith [Nat.floor_le (abs_nonneg (t - ρ.1.im))]
        have hpow_le : (1 + |t - ρ.1.im|) ^ (-M) ≤ ((2 : ℝ) ^ (bucket ρ)) ^ (-M) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) h2_le (by linarith)
        have hx_le : x ^ (ρ.1.re - 1 / 2) ≤ x ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [ρ.2.2.2])
        exact mul_le_mul (mul_le_mul_of_nonneg_left hx_le (Nat.cast_nonneg _)) hpow_le
          (Real.rpow_nonneg (by positivity) _) (by positivity)
    _ = ∑ j ∈ F.image bucket, ∑ ρ ∈ F.filter (fun ρ ↦ bucket ρ = j),
          (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (-M) := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := bucket) (t := F.image bucket)
          (fun ρ hρ ↦ Finset.mem_image_of_mem bucket hρ)]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun ρ hρ ↦ ?_
        rw [(Finset.mem_filter.mp hρ).2]
    _ ≤ ∑ j ∈ F.image bucket,
          (C₀ * ((N₀ : ℝ) + (2 : ℝ) ^ (j + 1)) * Real.log ((N₀ : ℝ) + (2 : ℝ) ^ (j + 1))) *
            x ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (-M) :=
        Finset.sum_le_sum fun j _ ↦ hfin j _ fun ρ hρ ↦ (Finset.mem_filter.mp hρ).2
    _ ≤ ∑' j : ℕ,
          (C₀ * ((N₀ : ℝ) + (2 : ℝ) ^ (j + 1)) * Real.log ((N₀ : ℝ) + (2 : ℝ) ^ (j + 1))) *
            x ^ (1 / 2 : ℝ) * ((2 : ℝ) ^ j) ^ (-M) :=
        hsum_nat.sum_le_tsum (F.image bucket) fun j _ ↦ by
          have hT2 : (2 : ℝ) ≤ (N₀ : ℝ) + (2 : ℝ) ^ (j + 1) := by
            have : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
              rw [pow_succ']
              have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
              linarith
            linarith [Nat.cast_nonneg (α := ℝ) N₀]
          have hlog_nn : 0 ≤ Real.log ((N₀ : ℝ) + (2 : ℝ) ^ (j + 1)) :=
            Real.log_nonneg (by linarith)
          positivity

/-- **`Lemma \ref{lem:contour}`, `(4.8)`**: for every `M > 1`,
`‖Z_x(t)‖ ≤ C * ∑'_{Re ρ > σ_0} m_ρ x^{Re ρ - 1/2} (1 + |t - Im ρ|)^{-M}` for `x ≥ 2`, `t : ℝ`. -/
theorem norm_zeroResidueZ_le {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W)
    {M : ℝ} (hM : 1 < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x → ∀ t : ℝ,
      ‖zeroResidueZ W x t‖ ≤
        C * ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ sigma0 < ρ.re ∧ ρ.re < 1},
          (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2) *
            (1 + |t - ρ.1.im|) ^ (-M) := by
  obtain ⟨C, hC, hdec⟩ :=
    mellinTransform_smoothCompact_rpow_decay hh hW (sigma0 - 1 / 2) (1 / 2) M
  refine ⟨C, hC, fun x hx t ↦ ?_⟩
  have hsum_M : Summable fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ sigma0 < ρ.re ∧ ρ.re < 1} ↦
      C * ((RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2) *
        (1 + |t - ρ.1.im|) ^ (-M)) :=
    (summable_zeroResidueZ_majorant hx hM).mul_left C
  have hterm_le : ∀ ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ sigma0 < ρ.re ∧ ρ.re < 1},
      ‖(RiemannZeta.zetaZeroOrder ρ.1 : ℂ) * (x : ℂ) ^ (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I)‖ ≤
      C * ((RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2) *
        (1 + |t - ρ.1.im|) ^ (-M)) := by
    intro ρ
    rw [norm_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
    have hre : (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I).re = ρ.1.re - 1 / 2 := by simp
    have him : |(ρ.1 - 1 / 2 - (t : ℂ) * Complex.I).im| = |t - ρ.1.im| := by
      simp [abs_sub_comm]
    rw [hre]
    have h1 := hdec (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I)
      (by linarith [ρ.2.2.1]) (by linarith [ρ.2.2.2])
    rw [him] at h1
    calc (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2) *
          ‖mellinTransform (fun u ↦ (W u : ℂ)) (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I)‖
        ≤ (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2) *
            (C * (1 + |t - ρ.1.im|) ^ (-M)) := by gcongr
      _ = C * ((RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2) *
            (1 + |t - ρ.1.im|) ^ (-M)) := by ring
  have hnorm_sum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hsum_M
  rw [zeroResidueZ_def]
  calc ‖∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ sigma0 < ρ.re ∧ ρ.re < 1},
        (RiemannZeta.zetaZeroOrder ρ.1 : ℂ) * (x : ℂ) ^ (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I) *
          mellinTransform (fun u ↦ (W u : ℂ)) (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I)‖
      ≤ ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ sigma0 < ρ.re ∧ ρ.re < 1},
          ‖(RiemannZeta.zetaZeroOrder ρ.1 : ℂ) * (x : ℂ) ^ (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I) *
            mellinTransform (fun u ↦ (W u : ℂ)) (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I)‖ :=
        norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ sigma0 < ρ.re ∧ ρ.re < 1},
          C * ((RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2) *
            (1 + |t - ρ.1.im|) ^ (-M)) :=
        hnorm_sum.tsum_le_tsum hterm_le hsum_M
    _ = C * ∑' ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ sigma0 < ρ.re ∧ ρ.re < 1},
          (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2) *
            (1 + |t - ρ.1.im|) ^ (-M) := tsum_mul_left

private lemma dirichletPoly_eq_vertical_integral_two {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ}
    (hW : IsSmoothCompactWeight h W) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    dirichletPoly W x t =
      -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
        ∫ y : ℝ, logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
          ((2 : ℂ) + (y : ℂ) * Complex.I)) *
          (x : ℂ) ^ ((2 : ℂ) + (y : ℂ) * Complex.I) *
          mellinTransform (fun u ↦ (W u : ℂ)) ((2 : ℂ) + (y : ℂ) * Complex.I) * Complex.I := by
  let g : ℕ → ℝ → ℂ := fun n y ↦
    (Λ n : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
      (((n : ℝ) / x : ℝ) : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * Complex.I)) *
      mellinTransform (fun u ↦ (W u : ℂ)) ((2 : ℂ) + (y : ℂ) * Complex.I)
  obtain ⟨CW, hCW, hdec⟩ := mellinTransform_smoothCompact_rpow_decay hh hW 2 2 2
  let a_n : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else Λ n * (n : ℝ) ^ (-(5 / 2 : ℝ)) * x ^ (2 : ℝ) * (2 * CW)
  have ha_sum : Summable a_n := by
    have hL := ArithmeticFunction.LSeriesSummable_vonMangoldt
      (by norm_num : (1 : ℝ) < ((5 / 2 : ℝ) : ℂ).re)
    refine ((hL.norm.mul_right (x ^ (2 : ℝ) * (2 * CW))).of_nonneg_of_le
      (fun n ↦ by dsimp only [a_n]; split_ifs <;> positivity) fun n ↦ ?_)
    dsimp only [a_n]; split_ifs with hn
    · subst hn; simp
    · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)),
        ofReal_re, div_eq_mul_inv, Real.rpow_neg (Nat.cast_nonneg n), div_eq_mul_inv]
      linarith
  have hg_pt : ∀ (n : ℕ) (y : ℝ), ‖g n y‖ ≤ a_n n * (1 + y ^ 2)⁻¹ := by
    intro n y; dsimp only [g, a_n]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp only [hn, ↓reduceIte]
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        show (n : ℂ) = ((n : ℝ) : ℂ) by simp,
        Complex.norm_cpow_eq_rpow_re_of_pos hn_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos (div_pos hn_pos hx)]
      have hre1 : (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I).re = -(1 / 2 : ℝ) := by simp
      have hre2 : (-((2 : ℂ) + (y : ℂ) * Complex.I)).re = -2 := by simp
      rw [hre1, hre2, Real.rpow_neg (div_nonneg hn_pos.le hx.le), Real.div_rpow hn_pos.le hx.le,
        inv_div, div_eq_mul_inv]
      have hmel := hdec ((2 : ℂ) + (y : ℂ) * Complex.I) (by simp) (by simp)
      have him2 : ((2 : ℂ) + (y : ℂ) * Complex.I).im = y := by simp
      rw [him2] at hmel
      have hsq : (1 + y ^ 2) * (1 + |y|) ^ (-2 : ℝ) ≤ 2 := by
        rw [Real.rpow_neg (by linarith [abs_nonneg y]), Real.rpow_two, ← div_eq_mul_inv,
          div_le_iff₀ (by positivity)]
        nlinarith [abs_nonneg y, sq_abs y]
      have hmel' : ‖mellinTransform (fun u ↦ (W u : ℂ)) ((2 : ℂ) + (y : ℂ) * Complex.I)‖ ≤
          (2 * CW) * (1 + y ^ 2)⁻¹ :=
        hmel.trans (by
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          nlinarith)
      have hnpow : (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (2 : ℝ))⁻¹ = (n : ℝ) ^ (-(5 / 2 : ℝ)) := by
        rw [← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; congr 1; norm_num
      calc Λ n * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (x ^ (2 : ℝ) * ((n : ℝ) ^ (2 : ℝ))⁻¹) *
            ‖mellinTransform (fun u ↦ (W u : ℂ)) ((2 : ℂ) + (y : ℂ) * Complex.I)‖
          ≤ Λ n * (n : ℝ) ^ (-(1 / 2 : ℝ)) * (x ^ (2 : ℝ) * ((n : ℝ) ^ (2 : ℝ))⁻¹) *
              ((2 * CW) * (1 + y ^ 2)⁻¹) := by gcongr
        _ = (Λ n * ((n : ℝ) ^ (-(1 / 2 : ℝ)) * ((n : ℝ) ^ (2 : ℝ))⁻¹) * x ^ (2 : ℝ) * (2 * CW)) *
              (1 + y ^ 2)⁻¹ := by ring
        _ = (Λ n * (n : ℝ) ^ (-(5 / 2 : ℝ)) * x ^ (2 : ℝ) * (2 * CW)) * (1 + y ^ 2)⁻¹ := by
              rw [hnpow]
  have hg_int : ∀ n : ℕ, Integrable (g n) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · have : g 0 = fun _ ↦ 0 := by ext y; simp [g]
      rw [this]; exact integrable_zero ℝ ℂ volume
    · refine (integrable_inv_one_add_sq.const_mul (a_n n)).mono ?_
        (Filter.Eventually.of_forall fun y ↦ ?_)
      · dsimp only [g]
        refine ((Continuous.mul continuous_const
          ((Continuous.const_cpow (by fun_prop) (Or.inl ?_)))).mul
          ((mellinTransform_smoothCompact_differentiable hh hW).continuous.comp
            (by fun_prop))).aestronglyMeasurable
        exact Complex.ofReal_ne_zero.mpr (div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) hx).ne'
      · rw [Real.norm_of_nonneg (by positivity)]; exact hg_pt n y
  have hnorm_sum : Summable fun n : ℕ ↦ ∫ y : ℝ, ‖g n y‖ := by
    refine (ha_sum.mul_right (∫ y : ℝ, (1 + y ^ 2)⁻¹)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [← MeasureTheory.integral_const_mul]
    exact MeasureTheory.integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
      (integrable_inv_one_add_sq.const_mul (a_n n)) (Filter.Eventually.of_forall (hg_pt n))
  have hswap := hasSum_integral_of_summable_integral_norm hg_int hnorm_sum
  have hdir_sum : HasSum (fun n : ℕ ↦ ∫ y : ℝ, g n y)
      ((2 * (Real.pi : ℂ)) * dirichletPoly W x t) := by
    have hfin : (2 * (Real.pi : ℂ)) * dirichletPoly W x t =
        ∑ n ∈ Finset.Icc 1 (Nat.floor (2 * x)), ∫ y : ℝ, g n y := by
      rw [dirichletPoly_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
      have hinv := mellinTransform_smoothCompact_inversion hh hW 2 ((n : ℝ) / x) (div_pos hn_pos hx)
      have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
      have hinv' : ∫ y : ℝ, (((n : ℝ) / x : ℝ) : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * Complex.I)) *
          mellinTransform (fun u ↦ (W u : ℂ)) ((2 : ℂ) + (y : ℂ) * Complex.I) =
          (2 * (Real.pi : ℂ)) * (W ((n : ℝ) / x) : ℂ) := by
        have h1 := congrArg (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) * z) hinv
        rw [← mul_assoc, one_div, mul_inv_cancel₀ h2pi, one_mul] at h1
        exact h1
      dsimp only [g]
      simp_rw [mul_assoc ((Λ n : ℂ) * _)]
      rw [MeasureTheory.integral_const_mul, hinv']
      ring
    rw [hfin]
    refine hasSum_sum_of_ne_finset_zero fun n hn ↦ ?_
    rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hn
    rcases hn with hn0 | hn_hi
    · have hn0' : n = 0 := by omega
      subst hn0'; simp [g]
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have h2x_lt : 2 * x < (n : ℝ) := by
        by_contra hle; push Not at hle; exact (Nat.le_floor hle).not_gt hn_hi
      have hW0 : W ((n : ℝ) / x) = 0 := by
        by_contra hne
        have hioo := hW.2.2 (subset_tsupport W (Function.mem_support.mpr hne))
        have hgt2 : (2 : ℝ) < (n : ℝ) / x := (lt_div_iff₀ hx).mpr h2x_lt
        linarith [hioo.2, kappa_lt_two' hh]
      have hinv := mellinTransform_smoothCompact_inversion hh hW 2 ((n : ℝ) / x) (div_pos hn_pos hx)
      rw [hW0, Complex.ofReal_zero] at hinv
      have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
      have hint0 : ∫ y : ℝ, (((n : ℝ) / x : ℝ) : ℂ) ^ (-((2 : ℂ) + (y : ℂ) * Complex.I)) *
          mellinTransform (fun u ↦ (W u : ℂ)) ((2 : ℂ) + (y : ℂ) * Complex.I) = 0 := by
        have := congrArg (fun z : ℂ ↦ (2 * (Real.pi : ℂ)) * z) hinv
        rw [← mul_assoc, one_div, mul_inv_cancel₀ h2pi, one_mul, mul_zero] at this
        exact this
      dsimp only [g]
      simp_rw [mul_assoc ((Λ n : ℂ) * _)]
      rw [MeasureTheory.integral_const_mul, hint0, mul_zero]
  have htsum_eq : (∫ y : ℝ, ∑' n : ℕ, g n y) = (2 * (Real.pi : ℂ)) * dirichletPoly W x t :=
    hswap.unique hdir_sum
  have hinner : ∀ y : ℝ, (∑' n : ℕ, g n y) =
      -logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((2 : ℂ) + (y : ℂ) * Complex.I)) *
        (x : ℂ) ^ ((2 : ℂ) + (y : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) ((2 : ℂ) + (y : ℂ) * Complex.I) := by
    intro y
    let s : ℂ := (2 : ℂ) + (y : ℂ) * Complex.I
    let w : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I + s
    have hw_re : 1 < w.re := by simp [w, s]; norm_num
    have hld := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw_re
    rw [neg_div, ← logDeriv_apply] at hld
    have hld' : -LSeries (fun k ↦ (Λ k : ℂ)) w = logDeriv riemannZeta w := by
      rw [hld, neg_neg]
    have hterm : ∀ n : ℕ, g n y =
        (LSeries.term (fun k ↦ (Λ k : ℂ)) w n) * ((x : ℂ) ^ s *
          mellinTransform (fun u ↦ (W u : ℂ)) s) := by
      intro n; dsimp only [g, s]
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]
      · rw [LSeries.term_of_ne_zero hn]
        have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
        have hx0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
        have hn_div : (((n : ℝ) / x : ℝ) : ℂ) ^ (-s) = (n : ℂ) ^ (-s) * (x : ℂ) ^ s := by
          rw [div_eq_mul_inv, Complex.ofReal_mul,
            Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg n) (inv_nonneg.mpr hx.le),
            Complex.ofReal_natCast, Complex.ofReal_inv, Complex.inv_cpow_eq_ite]
          simp [Complex.arg_ofReal_of_nonneg hx.le, Real.pi_ne_zero.symm, Complex.cpow_neg]
        have hnpow : (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (n : ℂ) ^ (-s) =
            ((n : ℂ) ^ w)⁻¹ := by
          rw [← Complex.cpow_add _ _ hn0, ← Complex.cpow_neg]
          congr 1; dsimp only [w]; ring
        rw [hn_div]; dsimp only [w]
        calc (Λ n : ℂ) * (n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) *
              ((n : ℂ) ^ (-s) * (x : ℂ) ^ s) * mellinTransform (fun u ↦ (W u : ℂ)) s
            = (Λ n : ℂ) * ((n : ℂ) ^ (-(1 / 2 : ℂ) - (t : ℂ) * Complex.I) * (n : ℂ) ^ (-s)) *
                ((x : ℂ) ^ s * mellinTransform (fun u ↦ (W u : ℂ)) s) := by ring
          _ = (Λ n : ℂ) / (n : ℂ) ^ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s) *
                ((x : ℂ) ^ s * mellinTransform (fun u ↦ (W u : ℂ)) s) := by
              rw [hnpow, div_eq_mul_inv]
    simp_rw [hterm]
    rw [tsum_mul_right, show (∑' n : ℕ, LSeries.term (fun k ↦ (Λ k : ℂ)) w n) =
      LSeries (fun k ↦ (Λ k : ℂ)) w from rfl, ← hld']
    dsimp only [w, s]; ring
  simp_rw [hinner] at htsum_eq
  have h2pi : (2 * (Real.pi : ℂ)) ≠ 0 := by simp [Real.pi_ne_zero]
  have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  calc dirichletPoly W x t
      = ((2 * (Real.pi : ℂ)) * dirichletPoly W x t) / (2 * (Real.pi : ℂ)) := by
          field_simp [h2pi]
    _ = (∫ y : ℝ, -logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
          ((2 : ℂ) + (y : ℂ) * Complex.I)) * (x : ℂ) ^ ((2 : ℂ) + (y : ℂ) * Complex.I) *
          mellinTransform (fun u ↦ (W u : ℂ)) ((2 : ℂ) + (y : ℂ) * Complex.I)) /
          (2 * (Real.pi : ℂ)) := by rw [htsum_eq]
    _ = -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
          ∫ y : ℝ, logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
            ((2 : ℂ) + (y : ℂ) * Complex.I)) *
            (x : ℂ) ^ ((2 : ℂ) + (y : ℂ) * Complex.I) *
            mellinTransform (fun u ↦ (W u : ℂ)) ((2 : ℂ) + (y : ℂ) * Complex.I) * Complex.I := by
          have hpull : (∫ y : ℝ, -logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
              ((2 : ℂ) + (y : ℂ) * Complex.I)) * (x : ℂ) ^ ((2 : ℂ) + (y : ℂ) * Complex.I) *
              mellinTransform (fun u ↦ (W u : ℂ)) ((2 : ℂ) + (y : ℂ) * Complex.I)) =
            (-(∫ y : ℝ, logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
              ((2 : ℂ) + (y : ℂ) * Complex.I)) * (x : ℂ) ^ ((2 : ℂ) + (y : ℂ) * Complex.I) *
              mellinTransform (fun u ↦ (W u : ℂ)) ((2 : ℂ) + (y : ℂ) * Complex.I) * Complex.I)) *
              Complex.I⁻¹ := by
            have hmul := MeasureTheory.integral_mul_const (μ := volume) Complex.I⁻¹ (fun y : ℝ ↦
              -(logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
                ((2 : ℂ) + (y : ℂ) * Complex.I)) * (x : ℂ) ^ ((2 : ℂ) + (y : ℂ) * Complex.I) *
                mellinTransform (fun u ↦ (W u : ℂ)) ((2 : ℂ) + (y : ℂ) * Complex.I) * Complex.I))
            rw [MeasureTheory.integral_neg] at hmul
            rw [← hmul]; congr 1 with y; field_simp [hI]
          rw [hpull]; field_simp [h2pi, hI]

private lemma analyticAt_slope_of_differentiable {H : ℂ → ℂ} (hH : Differentiable ℂ H) (c : ℂ) :
    ∃ g : ℂ → ℂ, AnalyticAt ℂ g c ∧ ∀ s ≠ c, (H s - H c) * (s - c)⁻¹ = g s := by
  let g : ℂ → ℂ := fun s ↦ if s = c then deriv H c else (H s - H c) * (s - c)⁻¹
  refine ⟨g, ?_, fun s hs ↦ by simp [g, hs]⟩
  refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ c)
    have hev : g =ᶠ[𝓝 s] fun z ↦ (H z - H c) * (z - c)⁻¹ := by
      filter_upwards [isOpen_ne.mem_nhds hs] with z hz; simp [g, hz]
    have hdiff_s : DifferentiableAt ℂ (fun z : ℂ ↦ (H z - H c) * (z - c)⁻¹) s :=
      ((hH s).sub (differentiableAt_const _)).mul
        ((differentiableAt_id.sub (differentiableAt_const _)).inv (sub_ne_zero.mpr hs))
    exact hdiff_s.congr_of_eventuallyEq hev
  · rw [ContinuousAt, show g c = deriv H c by simp [g], Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.tendsto_nhdsWithin_nhds.mp ((hH c).hasDerivAt.tendsto_slope_zero) ε hε
    refine ⟨δ, hδ, fun {s} hs_dist ↦ ?_⟩
    by_cases hsc : s = c
    · subst hsc; simp [g, hε]
    · simp only [g, hsc, ↓reduceIte]
      have hsub_ne : s - c ≠ 0 := sub_ne_zero.mpr hsc
      have hsub_dist : dist (s - c) 0 < δ := by simpa [dist_eq_norm] using hs_dist
      have h1 := hball hsub_ne hsub_dist
      simp only [smul_eq_mul, add_sub_cancel] at h1
      rwa [mul_comm]

private lemma residue_shift_zeta_pole
    {W : ℝ → ℝ} (hW_diff : Differentiable ℂ (mellinTransform (fun u ↦ (W u : ℂ))))
    {x : ℝ} (hx : 0 < x) (t : ℝ) :
    let F : ℂ → ℂ := fun s ↦ -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s) *
      (x : ℂ) ^ s * mellinTransform (fun u ↦ (W u : ℂ)) s
    let s₀ : ℂ := (1 / 2 : ℂ) - (t : ℂ) * Complex.I
    MeromorphicAt F s₀ ∧ 2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue F s₀ =
      poleResidueR W x t := by
  intro F s₀
  let H : ℂ → ℂ := fun s ↦ -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    ((x : ℂ) ^ s * mellinTransform (fun u ↦ (W u : ℂ)) s)
  have hH_diff : Differentiable ℂ H :=
    (differentiable_const _).mul
      ((Differentiable.const_cpow differentiable_id
        (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).mul hW_diff)
  have hH_an : AnalyticAt ℂ H s₀ := hH_diff.analyticAt s₀
  have hw₀ : (1 / 2 : ℂ) + (t : ℂ) * Complex.I + s₀ = 1 := by dsimp only [s₀]; ring
  have han1 : AnalyticAt ℂ riemannZeta₁ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s₀) := by
    rw [hw₀]; exact RiemannZeta.analyticAt_riemannZeta₁ 1
  have hne1 : riemannZeta₁ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s₀) ≠ 0 := by
    rw [hw₀, riemannZeta₁_one]; exact one_ne_zero
  have hev_z1 : ∀ᶠ s in 𝓝 s₀, riemannZeta₁ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s) ≠ 0 := by
    have hcont : Continuous fun s : ℂ ↦ (1 / 2 : ℂ) + (t : ℂ) * Complex.I + s := by fun_prop
    exact (differentiable_riemannZeta₁.continuous.comp hcont).continuousAt.eventually_ne hne1
  have hld_eq :
      (fun s : ℂ ↦ logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s)) =ᶠ[𝓝[≠] s₀]
      fun s : ℂ ↦
        -(s - s₀)⁻¹ + logDeriv riemannZeta₁ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hev_z1] with s
      (hs : s ≠ s₀) (hz1_ne : riemannZeta₁ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s) ≠ 0)
    have hw1 : (1 / 2 : ℂ) + (t : ℂ) * Complex.I + s ≠ 1 := fun h ↦ hs (by
      dsimp only [s₀]; linear_combination h)
    set w : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I + s
    have hw1' : w ≠ 1 := hw1
    have hz1_ne' : riemannZeta₁ w ≠ 0 := hz1_ne
    have hfn : riemannZeta =ᶠ[𝓝 w] fun z : ℂ ↦ (z - 1)⁻¹ * riemannZeta₁ z := by
      filter_upwards [isOpen_ne.mem_nhds hw1'] with z hz; exact riemannZeta_eq_inv_sub_mul hz
    have hd_inv : DifferentiableAt ℂ (fun z : ℂ ↦ (z - 1)⁻¹) w :=
      (differentiableAt_id.sub (differentiableAt_const _)).inv (sub_ne_zero.mpr hw1')
    have hd_z1 : DifferentiableAt ℂ riemannZeta₁ w :=
      differentiable_riemannZeta₁ _
    have hinv_ne : (w - 1)⁻¹ ≠ 0 :=
      inv_ne_zero (sub_ne_zero.mpr hw1')
    have hsub_s₀ : w - 1 = s - s₀ := by
      dsimp only [w, s₀]; ring
    have hder_inv : deriv (fun z : ℂ ↦ (z - 1)⁻¹) w = -1 / (w - 1) ^ 2 :=
      (((hasDerivAt_id w).sub_const 1).inv (sub_ne_zero.mpr hw1')).deriv
    rw [logDeriv_apply, hfn.deriv_eq, hfn.eq_of_nhds,
      deriv_fun_mul hd_inv hd_z1, hder_inv, logDeriv_apply, hsub_s₀]
    rw [hsub_s₀] at hinv_ne
    field_simp [hinv_ne, hz1_ne']
  have hlog_z1 : AnalyticAt ℂ
      (fun s : ℂ ↦ logDeriv riemannZeta₁ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s)) s₀ :=
    (AnalyticAt.logDeriv han1 hne1).comp_of_eq
      (analyticAt_const.add analyticAt_id) rfl
  obtain ⟨g_sl, hg_sl_an, hg_sl_eq⟩ := analyticAt_slope_of_differentiable hH_diff s₀
  have hF_eq : F =ᶠ[𝓝[≠] s₀]
      fun s : ℂ ↦ (-H s₀) * (s - s₀)⁻¹ + (-g_sl s +
        H s * logDeriv riemannZeta₁ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s)) := by
    filter_upwards [self_mem_nhdsWithin, hld_eq] with s (hs : s ≠ s₀) hld
    dsimp only [F, H]; rw [hld, ← hg_sl_eq s hs]; ring
  have hrem_an : AnalyticAt ℂ (fun s : ℂ ↦ -g_sl s +
      H s * logDeriv riemannZeta₁ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s)) s₀ :=
    hg_sl_an.neg.add (hH_an.mul hlog_z1)
  have hmero : MeromorphicAt F s₀ :=
    (((analyticAt_const.meromorphicAt).mul (TauCeti.Contour.meromorphicAt_sub_inv s₀)).add
      hrem_an.meromorphicAt).congr hF_eq.symm
  have hres : TauCeti.Contour.residue F s₀ = -H s₀ := by
    have hres_add :
        TauCeti.Contour.residue
          (fun s : ℂ ↦ (-H s₀) * (s - s₀)⁻¹ + (-g_sl s +
            H s * logDeriv riemannZeta₁ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s))) s₀ =
        TauCeti.Contour.residue (fun s : ℂ ↦ (-H s₀) * (s - s₀)⁻¹) s₀ +
        TauCeti.Contour.residue (fun s : ℂ ↦ -g_sl s +
          H s * logDeriv riemannZeta₁ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s)) s₀ :=
      TauCeti.Contour.residue_add
        ((analyticAt_const (v := -H s₀)).meromorphicAt.mul
          (TauCeti.Contour.meromorphicAt_sub_inv s₀))
        hrem_an.meromorphicAt
    rw [TauCeti.Contour.residue_congr_nhdsNE hF_eq, hres_add,
      TauCeti.Contour.residue_const_mul_sub_inv,
      TauCeti.Contour.residue_eq_zero_of_analyticAt hrem_an, add_zero]
  refine ⟨hmero, ?_⟩
  rw [hres, poleResidueR_def]; dsimp only [H, s₀]
  have h2piI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  field_simp [h2piI]

private lemma residue_shift_zeta_zero {W : ℝ → ℝ}
    (hW_diff : Differentiable ℂ (mellinTransform (fun u ↦ (W u : ℂ))))
    {x : ℝ} (hx : 0 < x) (t : ℝ) {ρ : ℂ} (hζρ : riemannZeta ρ = 0) :
    let F : ℂ → ℂ := fun s ↦ -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s) *
      (x : ℂ) ^ s * mellinTransform (fun u ↦ (W u : ℂ)) s
    let sρ : ℂ := ρ - 1 / 2 - (t : ℂ) * Complex.I
    MeromorphicAt F sρ ∧ 2 * (Real.pi : ℂ) * Complex.I * TauCeti.Contour.residue F sρ =
      -((RiemannZeta.zetaZeroOrder ρ : ℂ) * (x : ℂ) ^ sρ *
        mellinTransform (fun u ↦ (W u : ℂ)) sρ) := by
  intro F sρ
  let H : ℂ → ℂ := fun s ↦ -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    ((x : ℂ) ^ s * mellinTransform (fun u ↦ (W u : ℂ)) s)
  have hH_an : AnalyticAt ℂ H sρ :=
    (analyticAt_const.mul (((Differentiable.const_cpow differentiable_id
      (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).analyticAt sρ).mul
      (hW_diff.analyticAt sρ)))
  have hρ1 : ρ ≠ 1 := by
    rintro rfl; exact riemannZeta_one_ne_zero hζρ
  have hsp : (1 / 2 : ℂ) + (t : ℂ) * Complex.I + sρ = ρ := by dsimp only [sρ]; ring
  have hsp1 : (1 / 2 : ℂ) + (t : ℂ) * Complex.I + sρ ≠ 1 := by rw [hsp]; exact hρ1
  have hshift_an : AnalyticAt ℂ
      (fun s : ℂ ↦ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s)) sρ := by
    have han := differentiableOn_riemannZeta.analyticAt (isOpen_ne.mem_nhds hρ1)
    exact han.comp_of_eq (analyticAt_const.add analyticAt_id) hsp
  have hord :
      meromorphicOrderAt (fun s : ℂ ↦ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s)) sρ =
        ((RiemannZeta.zetaZeroOrder ρ : ℤ) : WithTop ℤ) := by
    obtain ⟨g₁, hg₁_an, hg₁_ne, hg₁_eq⟩ :=
      (meromorphicOrderAt_eq_int_iff (RiemannZeta.analyticAt_riemannZeta₁ ρ).meromorphicAt).mp
        (RiemannZeta.meromorphicOrderAt_riemannZeta₁_eq ρ)
    let g₂ : ℂ → ℂ := fun s ↦ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s - 1)⁻¹ *
      g₁ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s)
    have hg₂_an : AnalyticAt ℂ g₂ sρ :=
      (((analyticAt_const.add analyticAt_id).sub analyticAt_const).inv (sub_ne_zero.mpr hsp1)).mul
        (hg₁_an.comp_of_eq (analyticAt_const.add analyticAt_id) hsp)
    have hg₂_ne : g₂ sρ ≠ 0 := by
      dsimp only [g₂]; rw [hsp]
      exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hρ1)) hg₁_ne
    refine (meromorphicOrderAt_eq_int_iff hshift_an.meromorphicAt).mpr ⟨g₂, hg₂_an, hg₂_ne, ?_⟩
    have hcont_shift : ContinuousAt (fun s : ℂ ↦ (1 / 2 : ℂ) + (t : ℂ) * Complex.I + s) sρ :=
      (continuous_const.add continuous_id).continuousAt
    have hnhds1 : ∀ᶠ s in 𝓝 sρ, (1 / 2 : ℂ) + (t : ℂ) * Complex.I + s ≠ 1 :=
      hcont_shift.eventually_ne (by rw [hsp]; exact hρ1)
    have htend_ne : Tendsto (fun s : ℂ ↦ (1 / 2 : ℂ) + (t : ℂ) * Complex.I + s)
        (𝓝[≠] sρ) (𝓝[≠] ρ) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by have ht := hcont_shift.tendsto.mono_left (nhdsWithin_le_nhds (s := {sρ}ᶜ))
            rwa [hsp] at ht, by
          filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ sρ)
            (h_eq : (1 / 2 : ℂ) + (t : ℂ) * Complex.I + s = ρ)
          apply hs; dsimp only [sρ]; linear_combination h_eq⟩
    have hg₁_pull : ∀ᶠ s in 𝓝[≠] sρ,
        riemannZeta₁ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s) =
          (((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s) - ρ) ^
            (RiemannZeta.zetaZeroOrder ρ : ℤ) •
            g₁ ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s) :=
      htend_ne.eventually hg₁_eq
    filter_upwards [nhdsWithin_le_nhds hnhds1, hg₁_pull] with s hs1 hgs
    rw [riemannZeta_eq_inv_sub_mul hs1, hgs, smul_eq_mul, smul_eq_mul]
    have hsub_eq : (1 / 2 : ℂ) + (t : ℂ) * Complex.I + s - ρ = s - sρ := by
      dsimp only [sρ]; ring
    rw [hsub_eq]; dsimp only [g₂]; ring
  obtain ⟨g, hg_an, hg_ne, hgerm⟩ :=
    TauCeti.Contour.logDeriv_eventuallyEq_principalPart hshift_an.meromorphicAt hord
  have hlog_comp :
      (fun s : ℂ ↦ logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s)) =
      logDeriv (fun s : ℂ ↦ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s)) := by
    ext s
    have hder : deriv (fun z : ℂ ↦ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + z)) s =
        deriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s) := by
      have hc : (fun z : ℂ ↦ riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + z)) =
          fun z ↦ riemannZeta (((1 / 2 : ℂ) + (t : ℂ) * Complex.I) + z) := by
        ext z; ring_nf
      rw [hc, deriv_comp_const_add]
    rw [logDeriv_apply, logDeriv_apply, hder]
  have hlogg_an := AnalyticAt.logDeriv hg_an hg_ne
  have hH_diff : Differentiable ℂ H :=
    (differentiable_const _).mul
      ((Differentiable.const_cpow differentiable_id
        (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))).mul hW_diff)
  obtain ⟨g_sl, hg_sl_an, hg_sl_eq⟩ := analyticAt_slope_of_differentiable hH_diff sρ
  have hF_eq : F =ᶠ[𝓝[≠] sρ]
      fun s : ℂ ↦ ((RiemannZeta.zetaZeroOrder ρ : ℂ) * H sρ) * (s - sρ)⁻¹ +
        (((RiemannZeta.zetaZeroOrder ρ : ℂ) * g_sl s) + H s * logDeriv g s) := by
    filter_upwards [self_mem_nhdsWithin, hgerm] with s (hs : s ≠ sρ) hgm
    dsimp only [F, H]; rw [congrFun hlog_comp s, hgm, ← hg_sl_eq s hs]; push_cast; ring
  have hrem_an : AnalyticAt ℂ
      (fun s : ℂ ↦ ((RiemannZeta.zetaZeroOrder ρ : ℂ) * g_sl s) + H s * logDeriv g s) sρ :=
    ((analyticAt_const (v := (RiemannZeta.zetaZeroOrder ρ : ℂ))).mul hg_sl_an).add
      (hH_an.mul hlogg_an)
  have hmero : MeromorphicAt F sρ :=
    (((analyticAt_const.meromorphicAt).mul (TauCeti.Contour.meromorphicAt_sub_inv sρ)).add
      hrem_an.meromorphicAt).congr hF_eq.symm
  have hres : TauCeti.Contour.residue F sρ = (RiemannZeta.zetaZeroOrder ρ : ℂ) * H sρ := by
    have hres_add :
        TauCeti.Contour.residue
          (fun s : ℂ ↦ ((RiemannZeta.zetaZeroOrder ρ : ℂ) * H sρ) * (s - sρ)⁻¹ +
            (((RiemannZeta.zetaZeroOrder ρ : ℂ) * g_sl s) + H s * logDeriv g s)) sρ =
        TauCeti.Contour.residue
          (fun s : ℂ ↦ ((RiemannZeta.zetaZeroOrder ρ : ℂ) * H sρ) * (s - sρ)⁻¹) sρ +
        TauCeti.Contour.residue
          (fun s : ℂ ↦ ((RiemannZeta.zetaZeroOrder ρ : ℂ) * g_sl s) + H s * logDeriv g s) sρ :=
      TauCeti.Contour.residue_add
        ((analyticAt_const (v := (RiemannZeta.zetaZeroOrder ρ : ℂ) * H sρ)).meromorphicAt.mul
          (TauCeti.Contour.meromorphicAt_sub_inv sρ))
        hrem_an.meromorphicAt
    rw [TauCeti.Contour.residue_congr_nhdsNE hF_eq, hres_add,
      TauCeti.Contour.residue_const_mul_sub_inv,
      TauCeti.Contour.residue_eq_zero_of_analyticAt hrem_an, add_zero]
  refine ⟨hmero, ?_⟩
  rw [hres]; dsimp only [H]
  have h2piI : 2 * (Real.pi : ℂ) * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  field_simp [h2piI]

private lemma contour_rect_approx {ϑ ν : ℝ} (hrat : ZetaRatiosHypothesis ϑ ν)
    {h : ℕ} (hh : 1 ≤ h) {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W)
    {x : ℝ} (hx : 0 < x) (t : ℝ) {Ch CW : ℝ} (hCh : 0 < Ch) (hCW : 0 < CW)
    (hhoriz : ∀ T : ℝ, 2 ≤ T → ∃ T' : ℝ, T ≤ T' ∧ T' ≤ T + 1 ∧
      (∀ ρ : ℂ, riemannZeta ρ = 0 → |ρ.im| ≠ T') ∧
      ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ 3 →
        ‖logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * Complex.I)‖ ≤ Ch * (Real.log T) ^ 2 ∧
        ‖logDeriv riemannZeta ((σ : ℂ) - (T' : ℂ) * Complex.I)‖ ≤ Ch * (Real.log T) ^ 2)
    (hdecW : ∀ s : ℂ, (3 / 64 : ℝ) ≤ s.re → s.re ≤ 3 →
      ‖mellinTransform (fun u ↦ (W u : ℂ)) s‖ ≤ CW * (1 + |s.im|) ^ (-4 : ℝ))
    (k : ℕ) :
    let F : ℂ → ℂ := fun s ↦ -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
      logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s) *
      (x : ℂ) ^ s * mellinTransform (fun u ↦ (W u : ℂ)) s
    let zTerm : {ρ : ℂ // riemannZeta ρ = 0 ∧ sigma0 < ρ.re ∧ ρ.re < 1} → ℂ := fun ρ ↦
      (RiemannZeta.zetaZeroOrder ρ.1 : ℂ) * (x : ℂ) ^ (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I) *
        mellinTransform (fun u ↦ (W u : ℂ)) (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I)
    ∃ y_bot y_top : ℝ, (k : ℝ) + 4 ≤ y_bot ∧ (k : ℝ) + 4 ≤ y_top ∧
      ∃ Z_box : Finset {ρ : ℂ // riemannZeta ρ = 0 ∧ sigma0 < ρ.re ∧ ρ.re < 1},
        (∀ ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ sigma0 < ρ.re ∧ ρ.re < 1},
          |ρ.1.im| ≤ |t| + (k : ℝ) + 3 → ρ ∈ Z_box) ∧
        ‖(Complex.I * (∫ y in (-y_bot)..y_top, F ((2 : ℂ) + (y : ℂ) * Complex.I)) -
            Complex.I * (∫ y in (-y_bot)..y_top, F ((eta : ℂ) + (y : ℂ) * Complex.I))) -
          (poleResidueR W x t - ∑ ρ ∈ Z_box, zTerm ρ)‖ ≤
          2 * (2 - eta) * (2 * Real.pi)⁻¹ * Ch * (Real.log (|t| + (k : ℝ) + 5)) ^ 2 *
            max (x ^ eta) (x ^ (2 : ℝ)) * CW * ((k : ℝ) + 4) ^ (-4 : ℝ) := by
  intro F zTerm
  have hW_diff := mellinTransform_smoothCompact_differentiable hh hW
  let Mk : ℝ := |t| + (k : ℝ) + 4
  obtain ⟨T_top, hTt_lo, hTt_hi, hTt_nz, hTt_bd⟩ := hhoriz Mk
    (by linarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) k])
  obtain ⟨T_bot, hTb_lo, hTb_hi, hTb_nz, hTb_bd⟩ := hhoriz Mk
    (by linarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) k])
  let y_top : ℝ := T_top - t
  let y_bot : ℝ := T_bot + t
  have hy_top_ge : (k : ℝ) + 4 ≤ y_top := by
    have := le_abs_self t; dsimp only [y_top, Mk] at hTt_lo ⊢; linarith
  have hy_bot_ge : (k : ℝ) + 4 ≤ y_bot := by
    have := neg_abs_le t; dsimp only [y_bot, Mk] at hTb_lo ⊢; linarith
  let Z_box : Finset {ρ : ℂ // riemannZeta ρ = 0 ∧ sigma0 < ρ.re ∧ ρ.re < 1} :=
    ((RiemannZeta.zetaZerosInBox sigma0 (|t| + (k : ℝ) + 6)).filter
      fun ρ ↦ sigma0 < ρ.re ∧ ρ.re < 1 ∧ -y_bot < ρ.im - t ∧ ρ.im - t < y_top).subtype
      (fun ρ ↦ riemannZeta ρ = 0 ∧ sigma0 < ρ.re ∧ ρ.re < 1)
  refine ⟨y_bot, y_top, hy_bot_ge, hy_top_ge, Z_box, ?_, ?_⟩
  · intro ρ hρim
    refine Finset.mem_subtype.mpr (Finset.mem_filter.mpr ⟨?_, ρ.2.2.1, ρ.2.2.2, ?_, ?_⟩)
    · rw [RiemannZeta.mem_zetaZerosInBox]
      exact ⟨ρ.2.1, ρ.2.2.1.le, ρ.2.2.2.le, by linarith⟩
    · have h1 := neg_abs_le ρ.1.im; have h2 := le_abs_self t
      dsimp only [y_bot, Mk] at hTb_lo ⊢; linarith
    · have h1 := le_abs_self ρ.1.im; have h2 := neg_abs_le t
      dsimp only [y_top, Mk] at hTt_lo ⊢; linarith
  · let z_bl : ℂ := (eta : ℂ) + ((-y_bot : ℝ) : ℂ) * Complex.I
    let w_tr : ℂ := (2 : ℂ) + (y_top : ℂ) * Complex.I
    let γ := Complex.rectBoundary z_bl w_tr
    let s₀ : ℂ := (1 / 2 : ℂ) - (t : ℂ) * Complex.I
    let S_sing : Finset ℂ :=
      insert s₀ (Z_box.image fun ρ ↦ ρ.1 - 1 / 2 - (t : ℂ) * Complex.I)
    let Z_near : Finset ℂ := (RiemannZeta.zetaZerosInBox sigma0 (|t| + (k : ℝ) + 7)).filter
      fun ρ ↦ ¬ (-y_bot < ρ.im - t ∧ ρ.im - t < y_top)
    have hZ_near_pos : ∀ ρ ∈ Z_near, 0 < min |ρ.im - t - y_top| |ρ.im - t + y_bot| := by
      intro ρ hρ
      obtain ⟨hζ, _, _, _⟩ := RiemannZeta.mem_zetaZerosInBox.mp (Finset.filter_subset _ _ hρ)
      have hne_top : ρ.im - t ≠ y_top := fun heq ↦ hTt_nz ρ hζ (by
        have : ρ.im = T_top := by dsimp only [y_top] at heq; linarith
        rw [this, abs_of_pos (by linarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) k])])
      have hne_bot : ρ.im - t ≠ -y_bot := fun heq ↦ hTb_nz ρ hζ (by
        have : ρ.im = -T_bot := by dsimp only [y_bot] at heq; linarith
        rw [this, abs_neg, abs_of_pos (by linarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) k])])
      exact lt_min (abs_pos.mpr (sub_ne_zero.mpr hne_top))
        (abs_pos.mpr (by intro h0; apply hne_bot; linear_combination h0))
    let S_dists : Finset ℝ :=
      insert (1 / 2 : ℝ) (Z_near.image fun ρ ↦ min |ρ.im - t - y_top| |ρ.im - t + y_bot|)
    let δ_im : ℝ := S_dists.inf' (Finset.insert_nonempty _ _) id
    have hδ_pos : 0 < δ_im := by
      dsimp only [δ_im]
      rw [Finset.lt_inf'_iff]
      intro d hd
      rcases Finset.mem_insert.mp hd with rfl | hd_img
      · norm_num
      · obtain ⟨ρ, hρ, rfl⟩ := Finset.mem_image.mp hd_img
        exact hZ_near_pos ρ hρ
    have hδ_le_half : δ_im ≤ 1 / 2 := Finset.inf'_le id (Finset.mem_insert_self _ _)
    have hδ_le_mem : ∀ ρ ∈ Z_near, δ_im ≤ min |ρ.im - t - y_top| |ρ.im - t + y_bot| :=
      fun ρ hρ ↦ Finset.inf'_le id (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hρ))
    let U : Set ℂ := {s : ℂ | (3 / 64 : ℝ) < s.re ∧ s.re < 3 ∧
      -y_bot - δ_im < s.im ∧ s.im < y_top + δ_im}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_re).and
        ((isOpen_lt Complex.continuous_re continuous_const).and
          ((isOpen_lt continuous_const Complex.continuous_im).and
            (isOpen_lt Complex.continuous_im continuous_const)))
    have hRect_sub : Complex.Rectangle z_bl w_tr ⊆ U := fun s hs ↦ by
      rw [Complex.Rectangle, Complex.mem_reProdIm, show z_bl.re = eta by simp [z_bl],
        show w_tr.re = 2 by simp [w_tr], show z_bl.im = -y_bot by simp [z_bl],
        show w_tr.im = y_top by simp [w_tr], Set.uIcc_of_le (by rw [eta_def]; norm_num),
        Set.uIcc_of_le (by linarith)] at hs
      rw [eta_def] at hs
      exact ⟨by linarith [hs.1.1], by linarith [hs.1.2],
        by linarith [hs.2.1], by linarith [hs.2.2]⟩
    have hF_diff : DifferentiableOn ℂ F (U \ (S_sing : Set ℂ)) := fun s ⟨hsU, hsS⟩ ↦ by
      have hw1 : (1 / 2 : ℂ) + (t : ℂ) * Complex.I + s ≠ 1 := fun h1 ↦ hsS
        (Finset.mem_coe.mpr (Finset.mem_insert.mpr
          (Or.inl (by dsimp only [s₀]; linear_combination h1))))
      have hw_ne0 : riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s) ≠ 0 := by
        intro hζ0
        let ρ : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I + s
        have hρ_re : sigma0 < ρ.re := by
          by_cases hre_hi : ρ.re ≤ 37 / 64
          · exfalso
            have hre_lo : (35 / 64 : ℝ) ≤ ρ.re := by
              have hre_eq : ρ.re = 1 / 2 + s.re := by simp [ρ]
              linarith [hsU.1]
            exact riemannZeta_ne_zero_of_ratios hrat hre_lo hre_hi hζ0
          · push Not at hre_hi; rw [sigma0_def, eta_def]; linarith
        have hρ_lt1 : ρ.re < 1 := by
          by_contra h1; push Not at h1; exact riemannZeta_ne_zero_of_one_le_re h1 hζ0
        have hρ_im : |ρ.im| ≤ |t| + (k : ℝ) + 7 := by
          have him_eq : ρ.im = t + s.im := by simp [ρ]
          have h1 := le_abs_self t; have h2 := neg_abs_le t
          rw [him_eq, abs_le]
          dsimp only [y_top, y_bot, Mk] at hsU hTt_hi hTb_hi
          constructor <;> linarith [hsU.2.2.1, hsU.2.2.2]
        have hρ_box : ρ ∈ RiemannZeta.zetaZerosInBox sigma0 (|t| + (k : ℝ) + 7) :=
          RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ0, hρ_re.le, hρ_lt1.le, hρ_im⟩
        have hs_im_eq : ρ.im - t = s.im := by simp [ρ]
        by_cases h_in : -y_bot < ρ.im - t ∧ ρ.im - t < y_top
        · have hρ_im6 : |ρ.im| ≤ |t| + (k : ℝ) + 6 := by
            have h1 := le_abs_self t; have h2 := neg_abs_le t
            rw [abs_le]; dsimp only [y_top, y_bot, Mk] at h_in hTt_hi hTb_hi
            constructor <;> linarith [h_in.1, h_in.2]
          have hmemZ : (⟨ρ, hζ0, hρ_re, hρ_lt1⟩ :
              {ρ : ℂ // riemannZeta ρ = 0 ∧ sigma0 < ρ.re ∧ ρ.re < 1}) ∈ Z_box :=
            Finset.mem_subtype.mpr (Finset.mem_filter.mpr
              ⟨RiemannZeta.mem_zetaZerosInBox.mpr ⟨hζ0, hρ_re.le, hρ_lt1.le, hρ_im6⟩,
                hρ_re, hρ_lt1, h_in.1, h_in.2⟩)
          apply hsS; rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_image]
          exact Or.inr ⟨⟨ρ, hζ0, hρ_re, hρ_lt1⟩, hmemZ, by dsimp only [ρ]; ring⟩
        · have hmem_near : ρ ∈ Z_near := Finset.mem_filter.mpr ⟨hρ_box, h_in⟩
          have hmin := hδ_le_mem ρ hmem_near
          rw [hs_im_eq] at h_in hmin
          rw [not_and_or, not_lt, not_lt] at h_in
          rcases h_in with hlo | hhi
          · have h1 := (le_min_iff.mp hmin).2
            rw [abs_of_nonpos (by linarith)] at h1; linarith [hsU.2.2.1]
          · have h1 := (le_min_iff.mp hmin).1
            rw [abs_of_nonneg (by linarith)] at h1; linarith [hsU.2.2.2]
      dsimp only [F]
      refine (((differentiableAt_const _).mul
        (((differentiableOn_riemannZeta.deriv isOpen_ne).differentiableAt
          (isOpen_ne.mem_nhds hw1) |>.comp s
            ((differentiableAt_const _).add differentiableAt_id)).div
          ((differentiableAt_riemannZeta hw1).comp s
            ((differentiableAt_const _).add differentiableAt_id)) hw_ne0)).mul
        ((Differentiable.const_cpow differentiable_id
          (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))) s)).mul
        (hW_diff s) |>.differentiableWithinAt
    have hfront_off : ∀ s ∈ frontier (Complex.Rectangle z_bl w_tr), s ∉ (S_sing : Set ℂ) := by
      intro s hs hmem
      rw [Complex.frontier_rectangle, show z_bl.re = eta by simp [z_bl],
        show w_tr.re = 2 by simp [w_tr], show z_bl.im = -y_bot by simp [z_bl],
        show w_tr.im = y_top by simp [w_tr], Set.uIcc_of_le (by rw [eta_def]; norm_num),
        Set.uIcc_of_le (by linarith)] at hs
      rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_image] at hmem
      rcases hmem with rfl | ⟨ρ, hρZ, rfl⟩
      · simp only [s₀, Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.mem_Icc, sub_re, div_ofNat_re, one_re, mul_re,
          ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, sub_zero,
          sub_im, div_ofNat_im, one_im, mul_im, add_zero] at hs
        rw [eta_def] at hs
        rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith
      · obtain ⟨_, hρ_re, hρ_lt1, hρ_lo, hρ_hi⟩ :=
          Finset.mem_filter.mp (Finset.mem_subtype.mp hρZ)
        simp only [Set.mem_union, Complex.mem_reProdIm, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.mem_Icc, sub_re, div_ofNat_re, one_re, mul_re,
          ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, sub_zero,
          sub_im, div_ofNat_im, one_im, mul_im, add_zero] at hs
        rw [eta_def] at hs
        rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> linarith [sigma0_def, eta_def]
    have hres_thm := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hF_diff
      (fun s hs _ ↦ by
        rw [Finset.mem_insert, Finset.mem_image] at hs
        rcases hs with rfl | ⟨ρ, _, rfl⟩
        · exact (residue_shift_zeta_pole hW_diff hx t).1
        · exact (residue_shift_zeta_zero hW_diff hx t ρ.2.1).1)
      (Complex.isPiecewiseC1On_rectBoundary z_bl w_tr)
      (fun s _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle s)) (by simp)
      (fun s _ ↦ hfront_off _ (Complex.rectBoundary_mem_frontier s))
      (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
    have hw_s₀ : TauCeti.Contour.windingNumber γ 0 4 s₀ = 1 :=
      TauCeti.Contour.windingNumber_rectBoundary_eq_one
        ⟨⟨by simp [z_bl, s₀, eta_def]; norm_num, by simp [w_tr, s₀]; norm_num⟩,
         ⟨by simp [z_bl, s₀]; linarith, by simp [w_tr, s₀]; linarith⟩⟩
    have hw_z : ∀ ρ ∈ Z_box,
        TauCeti.Contour.windingNumber γ 0 4 (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I) = 1 := by
      intro ρ hρZ
      obtain ⟨_, hρ_re, hρ_lt1, hρ_lo, hρ_hi⟩ :=
        Finset.mem_filter.mp (Finset.mem_subtype.mp hρZ)
      exact TauCeti.Contour.windingNumber_rectBoundary_eq_one
        ⟨⟨by simp [z_bl, eta_def]; norm_num; linarith [sigma0_def, eta_def],
          by simp [w_tr]; linarith⟩,
         ⟨by simp [z_bl]; linarith, by simp [w_tr]; linarith⟩⟩
    have hsum_res : 2 * (Real.pi : ℂ) * Complex.I *
        ∑ s ∈ S_sing, TauCeti.Contour.windingNumber γ 0 4 s * TauCeti.Contour.residue F s =
        poleResidueR W x t - ∑ ρ ∈ Z_box, zTerm ρ := by
      have hs₀_not : s₀ ∉ Z_box.image fun ρ ↦ ρ.1 - 1 / 2 - (t : ℂ) * Complex.I := by
        rw [Finset.mem_image]; rintro ⟨ρ, _, heq⟩
        have h1 := congrArg Complex.re heq
        simp only [s₀, sub_re, div_ofNat_re, one_re, mul_re, ofReal_re, I_re, mul_zero,
          ofReal_im, I_im, mul_one, sub_self, sub_zero] at h1
        linarith [ρ.2.2.2]
      have hinj : Set.InjOn (fun ρ : {ρ : ℂ // riemannZeta ρ = 0 ∧ sigma0 < ρ.re ∧ ρ.re < 1} ↦
          ρ.1 - 1 / 2 - (t : ℂ) * Complex.I) (Z_box : Set _) := by
        intro ρ₁ _ ρ₂ _ heq; ext; linear_combination heq
      dsimp only [S_sing]
      rw [Finset.sum_insert hs₀_not, hw_s₀, one_mul, Finset.sum_image hinj,
        mul_add, (residue_shift_zeta_pole hW_diff hx t).2, Finset.mul_sum,
        sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1; refine Finset.sum_congr rfl fun ρ hρZ ↦ ?_
      rw [hw_z ρ hρZ, one_mul, (residue_shift_zeta_zero hW_diff hx t ρ.2.1).2]
    have hrect_int := Complex.integral_rectBoundary (hF_diff.continuousOn.mono fun s hs ↦
      ⟨hRect_sub ((Complex.isClosed_rectangle z_bl w_tr).frontier_subset hs), hfront_off s hs⟩)
    change _ = 2 * (Real.pi : ℂ) * Complex.I * ∑ s ∈ S_sing,
      TauCeti.Contour.windingNumber γ 0 4 s * TauCeti.Contour.residue F s at hres_thm
    simp only [z_bl, w_tr, smul_eq_mul] at hres_thm hrect_int
    norm_num at hres_thm hrect_int
    rw [hrect_int, hsum_res] at hres_thm
    have hhoriz_bd : ∀ (y_h T_h : ℝ), (k : ℝ) + 4 ≤ |y_h| → 2 ≤ T_h →
        T_h ≤ |t| + (k : ℝ) + 5 →
        (∀ x_r : ℝ, (9 / 16 : ℝ) ≤ x_r → x_r ≤ 5 / 2 →
          ‖logDeriv riemannZeta ((x_r : ℂ) + ((t + y_h : ℝ) : ℂ) * Complex.I)‖ ≤
            Ch * (Real.log T_h) ^ 2) →
        ‖∫ u in eta..(2 : ℝ), F ((u : ℂ) + (y_h : ℂ) * Complex.I)‖ ≤
          (2 - eta) * (2 * Real.pi)⁻¹ * Ch * (Real.log (|t| + (k : ℝ) + 5)) ^ 2 *
            max (x ^ eta) (x ^ (2 : ℝ)) * CW * ((k : ℝ) + 4) ^ (-4 : ℝ) := by
      intro y_h T_h hy_ge hTh2 hTh_hi hld
      have heta_le2 : eta ≤ 2 := by rw [eta_def]; norm_num
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (C := (2 * Real.pi)⁻¹ * Ch * (Real.log (|t| + (k : ℝ) + 5)) ^ 2 *
          max (x ^ eta) (x ^ (2 : ℝ)) * CW * ((k : ℝ) + 4) ^ (-4 : ℝ)) fun u hu ↦ ?_).trans_eq
        (by rw [abs_of_nonneg (sub_nonneg.mpr heta_le2)]; ring)
      rw [Set.uIoc_of_le heta_le2] at hu
      have hu_lo : eta ≤ u := hu.1.le
      have hu_hi : u ≤ 2 := hu.2
      have hw_eq : (1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((u : ℂ) + (y_h : ℂ) * Complex.I) =
          (((1 / 2 + u : ℝ) : ℂ) + ((t + y_h : ℝ) : ℂ) * Complex.I) := by push_cast; ring
      dsimp only [F]; rw [norm_mul, norm_mul, norm_mul, norm_neg, one_div, norm_inv, norm_mul,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_I,
        mul_one, show ‖(2 : ℂ)‖ = 2 by norm_num,
        Complex.norm_cpow_eq_rpow_re_of_pos hx, hw_eq]
      have hre_s : ((u : ℂ) + (y_h : ℂ) * Complex.I).re = u := by simp
      have him_s : |((u : ℂ) + (y_h : ℂ) * Complex.I).im| = |y_h| := by simp
      rw [hre_s]
      have hld_u := hld (1 / 2 + u) (by rw [eta_def] at hu_lo; linarith) (by linarith)
      have hlog_le : (Real.log T_h) ^ 2 ≤ (Real.log (|t| + (k : ℝ) + 5)) ^ 2 :=
        pow_le_pow_left₀ (Real.log_nonneg (by linarith))
          (Real.log_le_log (by linarith) hTh_hi) 2
      have hx_u : x ^ u ≤ max (x ^ eta) (x ^ (2 : ℝ)) := by
        rcases le_or_gt 1 x with hx1 | hx1
        · exact (Real.rpow_le_rpow_of_exponent_le hx1 hu_hi).trans (le_max_right _ _)
        · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le hu_lo).trans (le_max_left _ _)
      have hmel := hdecW ((u : ℂ) + (y_h : ℂ) * Complex.I)
        (by simp [eta_def] at hu_lo ⊢; linarith) (by simp; linarith)
      rw [him_s] at hmel
      have hy_pow : (1 + |y_h|) ^ (-4 : ℝ) ≤ ((k : ℝ) + 4) ^ (-4 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
      have hmel' : ‖mellinTransform (fun v ↦ (W v : ℂ)) ((u : ℂ) + (y_h : ℂ) * Complex.I)‖ ≤
          CW * ((k : ℝ) + 4) ^ (-4 : ℝ) := hmel.trans (by gcongr)
      have hld_bd : ‖logDeriv riemannZeta
          (((1 / 2 + u : ℝ) : ℂ) + ((t + y_h : ℝ) : ℂ) * Complex.I)‖ ≤
          Ch * (Real.log (|t| + (k : ℝ) + 5)) ^ 2 := hld_u.trans (by gcongr)
      calc (2 * Real.pi)⁻¹ *
            ‖logDeriv riemannZeta
              (((1 / 2 + u : ℝ) : ℂ) + ((t + y_h : ℝ) : ℂ) * Complex.I)‖ *
            x ^ u * ‖mellinTransform (fun v ↦ (W v : ℂ)) ((u : ℂ) + (y_h : ℂ) * Complex.I)‖
          ≤ (2 * Real.pi)⁻¹ * (Ch * (Real.log (|t| + (k : ℝ) + 5)) ^ 2) *
              max (x ^ eta) (x ^ (2 : ℝ)) * (CW * ((k : ℝ) + 4) ^ (-4 : ℝ)) :=
            mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_left hld_bd (by positivity))
                hx_u (Real.rpow_nonneg hx.le _) (by positivity))
              hmel' (norm_nonneg _) (by positivity)
        _ = (2 * Real.pi)⁻¹ * Ch * (Real.log (|t| + (k : ℝ) + 5)) ^ 2 *
              max (x ^ eta) (x ^ (2 : ℝ)) * CW * ((k : ℝ) + 4) ^ (-4 : ℝ) := by ring
    have htop_bd := hhoriz_bd y_top T_top
      (by rw [abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])]; exact hy_top_ge)
      (by dsimp only [Mk] at hTt_lo; linarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) k])
      (by dsimp only [Mk] at hTt_hi; linarith)
      (fun x_r hxlo hxhi ↦ by
        have hty : t + y_top = T_top := by dsimp only [y_top]; ring
        have hlog_nn : 0 ≤ Real.log Mk :=
          Real.log_nonneg (by dsimp only [Mk]; linarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) k])
        rw [hty]; exact (hTt_bd x_r (by linarith) (by linarith)).1.trans (by gcongr))
    have hbot_bd := hhoriz_bd (-y_bot) T_bot
      (by rw [abs_neg, abs_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])]; exact hy_bot_ge)
      (by dsimp only [Mk] at hTb_lo; linarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) k])
      (by dsimp only [Mk] at hTb_hi; linarith)
      (fun x_r hxlo hxhi ↦ by
        have hty : ((x_r : ℂ) + ((t + -y_bot : ℝ) : ℂ) * Complex.I) =
            (x_r : ℂ) - (T_bot : ℂ) * Complex.I := by
          dsimp only [y_bot]; push_cast; ring
        have hlog_nn : 0 ≤ Real.log Mk :=
          Real.log_nonneg (by dsimp only [Mk]; linarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) k])
        rw [hty]; exact (hTb_bd x_r (by linarith) (by linarith)).2.trans (by gcongr))
    have hdiff_eq : (Complex.I * (∫ y in (-y_bot)..y_top, F ((2 : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-y_bot)..y_top, F ((eta : ℂ) + (y : ℂ) * Complex.I))) -
        (poleResidueR W x t - ∑ ρ ∈ Z_box, zTerm ρ) =
        (∫ u in eta..(2 : ℝ), F ((u : ℂ) + (y_top : ℂ) * Complex.I)) -
          (∫ u in eta..(2 : ℝ), F ((u : ℂ) + ((-y_bot : ℝ) : ℂ) * Complex.I)) := by
      have h1 : (∫ u in eta..(2 : ℝ), F ((u : ℂ) + ((-y_bot : ℝ) : ℂ) * Complex.I)) -
          (∫ u in eta..(2 : ℝ), F ((u : ℂ) + (y_top : ℂ) * Complex.I)) +
          Complex.I * (∫ y in (-y_bot)..y_top, F ((2 : ℂ) + (y : ℂ) * Complex.I)) -
          Complex.I * (∫ y in (-y_bot)..y_top, F ((eta : ℂ) + (y : ℂ) * Complex.I)) =
          poleResidueR W x t - ∑ ρ ∈ Z_box, zTerm ρ := by
        simpa only [smul_eq_mul, Complex.ofReal_ofNat, Complex.ofReal_neg, neg_mul] using hres_thm
      linear_combination h1
    rw [hdiff_eq]
    have htri := norm_sub_le (∫ u in eta..(2 : ℝ), F ((u : ℂ) + (y_top : ℂ) * Complex.I))
      (∫ u in eta..(2 : ℝ), F ((u : ℂ) + ((-y_bot : ℝ) : ℂ) * Complex.I))
    linarith

/-- **`Lemma \ref{lem:contour}`, `(4.5)`**: shifting the Mellin contour from `Re s = 2` to
`Re s = η` yields `P_x(t) = Q_x(t) + R_x(t) - Z_x(t)` for all `x > 0` and `t : ℝ`. -/
theorem dirichletPoly_eq_contourRemainder_add_pole_sub_zero {ϑ ν : ℝ} (hϑ_lo : 1 / 2 ≤ ϑ)
    (hϑ_hi : ϑ < thetaStar) (hν_lo : 0 < ν) (hν_hi : ν ≤ 1 / 4)
    (hrat : ZetaRatiosHypothesis ϑ ν) {h : ℕ} (hh : 1 ≤ h)
    {W : ℝ → ℝ} (hW : IsSmoothCompactWeight h W) {x : ℝ} (hx : 0 < x) (t : ℝ) :
    dirichletPoly W x t = contourRemainderQ W x t + poleResidueR W x t - zeroResidueZ W x t := by
  have _ := (⟨hϑ_lo, hϑ_hi, hν_lo, hν_hi⟩ : _ ∧ _ ∧ _ ∧ _)
  let F : ℂ → ℂ := fun s ↦ -(1 / (2 * (Real.pi : ℂ) * Complex.I)) *
    logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + s) *
    (x : ℂ) ^ s * mellinTransform (fun u ↦ (W u : ℂ)) s
  have hW_diff := mellinTransform_smoothCompact_differentiable hh hW
  obtain ⟨Ch, hCh, hhoriz⟩ := RiemannZeta.exists_good_height_and_logDeriv_bound
  obtain ⟨CW, hCW, hdecW⟩ := mellinTransform_smoothCompact_rpow_decay hh hW (3 / 64) 3 4
  have hF_int_line : ∀ u : ℝ, (3 / 64 : ℝ) ≤ u → u ≤ 3 → ((1 / 2 : ℝ) + u) ≠ 1 →
      (∀ y : ℝ, riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
        ((u : ℂ) + (y : ℂ) * Complex.I)) ≠ 0) →
      (∃ C₁ > 0, ∀ y : ℝ, ‖logDeriv riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I +
        ((u : ℂ) + (y : ℂ) * Complex.I))‖ ≤ C₁ * (1 + |y|) ^ 2) →
      Integrable fun y : ℝ ↦ F ((u : ℂ) + (y : ℂ) * Complex.I) := by
    intro u hu_lo hu_hi hu_ne1 hne ⟨C₁, hC₁, hld⟩
    have hcont : Continuous fun y : ℝ ↦ F ((u : ℂ) + (y : ℂ) * Complex.I) := by
      dsimp only [F]
      refine (((continuous_const.mul ?_).mul ?_).mul ?_)
      · refine ContinuousOn.comp_continuous (s := {w : ℂ | w ≠ 1 ∧ riemannZeta w ≠ 0})
          (fun w hw ↦ (((differentiableOn_riemannZeta.deriv isOpen_ne).differentiableAt
            (isOpen_ne.mem_nhds hw.1)).div (differentiableAt_riemannZeta hw.1)
              hw.2).continuousAt.continuousWithinAt)
          (by fun_prop) fun y ↦
            ⟨fun h ↦ hu_ne1 (by have := congrArg Complex.re h; simp at this; linarith), hne y⟩
      · exact Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hx.ne'))
      · exact hW_diff.continuous.comp (by fun_prop)
    refine (integrable_inv_one_add_sq.const_mul
      (2 * (2 * Real.pi)⁻¹ * C₁ * max (x ^ (3 / 64 : ℝ)) (x ^ (3 : ℝ)) * CW)).mono
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    dsimp only [F]; rw [norm_mul, norm_mul, norm_mul, norm_neg, one_div, norm_inv, norm_mul,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), Complex.norm_I, mul_one,
      show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have hre_s : ((u : ℂ) + (y : ℂ) * Complex.I).re = u := by simp
    have him_s : |((u : ℂ) + (y : ℂ) * Complex.I).im| = |y| := by simp
    rw [hre_s]
    have hx_bd : x ^ u ≤ max (x ^ (3 / 64 : ℝ)) (x ^ (3 : ℝ)) := by
      rcases le_or_gt 1 x with hx1 | hx1
      · exact (Real.rpow_le_rpow_of_exponent_le hx1 hu_hi).trans (le_max_right _ _)
      · exact (Real.rpow_le_rpow_of_exponent_ge hx hx1.le hu_lo).trans (le_max_left _ _)
    have hmel := hdecW ((u : ℂ) + (y : ℂ) * Complex.I)
      (by simp; linarith) (by simp; linarith)
    rw [him_s] at hmel
    have hy_sq : (1 + y ^ 2) * ((1 + |y|) ^ 2 * (1 + |y|) ^ (-4 : ℝ)) ≤ 2 := by
      have hy1 : 0 < 1 + |y| := by linarith [abs_nonneg y]
      rw [show (1 + |y|) ^ 2 = (1 + |y|) ^ (2 : ℝ) by norm_cast, ← Real.rpow_add hy1,
        show (2 : ℝ) + -4 = -2 by norm_num, Real.rpow_neg hy1.le, Real.rpow_two,
        ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
      nlinarith [abs_nonneg y, sq_abs y]
    have hprod1 : (2 * Real.pi)⁻¹ *
        ‖logDeriv riemannZeta
          ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((u : ℂ) + (y : ℂ) * Complex.I))‖ *
        x ^ u ≤ (2 * Real.pi)⁻¹ * (C₁ * (1 + |y|) ^ 2) * max (x ^ (3 / 64 : ℝ)) (x ^ (3 : ℝ)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left (hld y) (by positivity))
        hx_bd (Real.rpow_nonneg hx.le _) (by positivity)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    calc (2 * Real.pi)⁻¹ *
          ‖logDeriv riemannZeta
            ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((u : ℂ) + (y : ℂ) * Complex.I))‖ *
          x ^ u * ‖mellinTransform (fun u ↦ (W u : ℂ)) ((u : ℂ) + (y : ℂ) * Complex.I)‖ *
          (1 + y ^ 2)
        ≤ (((2 * Real.pi)⁻¹ * (C₁ * (1 + |y|) ^ 2) * max (x ^ (3 / 64 : ℝ)) (x ^ (3 : ℝ))) *
            (CW * (1 + |y|) ^ (-4 : ℝ))) * (1 + y ^ 2) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul hprod1 hmel (norm_nonneg _) (by positivity)) (by positivity)
      _ = ((2 * Real.pi)⁻¹ * C₁ * max (x ^ (3 / 64 : ℝ)) (x ^ (3 : ℝ)) * CW) *
            ((1 + y ^ 2) * ((1 + |y|) ^ 2 * (1 + |y|) ^ (-4 : ℝ))) := by ring
      _ ≤ ((2 * Real.pi)⁻¹ * C₁ * max (x ^ (3 / 64 : ℝ)) (x ^ (3 : ℝ)) * CW) * 2 := by gcongr
      _ = 2 * (2 * Real.pi)⁻¹ * C₁ * max (x ^ (3 / 64 : ℝ)) (x ^ (3 : ℝ)) * CW := by ring
  have hInt2 : Integrable fun y : ℝ ↦ F ((2 : ℂ) + (y : ℂ) * Complex.I) := by
    let C_zeta52 : ℝ := ∑' i : ℕ, ‖LSeries.term (fun n ↦ (Λ n : ℂ)) ((5 / 2 : ℝ) : ℂ) i‖
    have hC_zeta52_nn : 0 ≤ C_zeta52 := tsum_nonneg fun _ ↦ norm_nonneg _
    refine hF_int_line 2 (by norm_num) (by norm_num) (by norm_num)
      (fun y ↦ ?_) ⟨C_zeta52 + 1, by positivity, fun y ↦ ?_⟩
    · exact riemannZeta_ne_zero_of_one_le_re (by simp; norm_num)
    · have hw_re :
          1 < ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((2 : ℂ) + (y : ℂ) * Complex.I)).re := by
        simp; norm_num
      have hld := ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw_re
      rw [neg_div, ← logDeriv_apply] at hld
      have hld' : logDeriv riemannZeta
          ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((2 : ℂ) + (y : ℂ) * Complex.I)) =
          -LSeries (fun n ↦ (Λ n : ℂ))
            ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((2 : ℂ) + (y : ℂ) * Complex.I)) := by
        rw [hld, neg_neg]
      rw [Complex.ofReal_ofNat, hld', norm_neg]
      have hL := ArithmeticFunction.LSeriesSummable_vonMangoldt
        (by norm_num : (1 : ℝ) < ((5 / 2 : ℝ) : ℂ).re)
      have hbd : ‖LSeries (fun n ↦ (Λ n : ℂ))
          ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((2 : ℂ) + (y : ℂ) * Complex.I))‖ ≤ C_zeta52 :=
        (norm_tsum_le_tsum_norm (ArithmeticFunction.LSeriesSummable_vonMangoldt hw_re).norm).trans
          ((ArithmeticFunction.LSeriesSummable_vonMangoldt hw_re).norm.tsum_le_tsum
            (fun n ↦ ?_) hL.norm)
      · have hy_sq1 : 1 ≤ (1 + |y|) ^ 2 := by nlinarith [abs_nonneg y]
        nlinarith
      · rcases eq_or_ne n 0 with rfl | hn; · simp
        simp only [LSeries.norm_term_eq, hn, ↓reduceIte]
        have hre_w : ((1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((2 : ℂ) + (y : ℂ) * Complex.I)).re =
            5 / 2 := by simp; norm_num
        rw [hre_w]; simp
  have hInt_eta : Integrable fun y : ℝ ↦ F ((eta : ℂ) + (y : ℂ) * Complex.I) := by
    obtain ⟨C₁, hC₁, hlogd⟩ := exists_norm_logDeriv_riemannZeta_sigma0_le hrat
    refine hF_int_line eta (by rw [eta_def]; norm_num) (by rw [eta_def]; norm_num)
      (by rw [eta_def]; norm_num)
      (fun y ↦ riemannZeta_ne_zero_of_ratios hrat
        (by rw [eta_def]; simp; norm_num) (by rw [eta_def]; simp; norm_num))
      ⟨C₁ * (1 / Real.log 2) ^ 2 * (Real.log (2 + |t|)) ^ 2 + 1, by positivity, fun y ↦ ?_⟩
    have hw_eq : (1 / 2 : ℂ) + (t : ℂ) * Complex.I + ((eta : ℂ) + (y : ℂ) * Complex.I) =
        (sigma0 : ℂ) + ((t + y : ℝ) : ℂ) * Complex.I := by
      rw [sigma0_def]; push_cast; ring
    rw [hw_eq]
    have h1 := hlogd (t + y)
    have hlog_sq : (Real.log (2 + |t + y|)) ^ 2 ≤
        ((1 / Real.log 2) ^ 2 * (Real.log (2 + |t|)) ^ 2) * (1 + |y|) ^ 2 := by
      have hlin := log_two_add_abs_add_le t y
      have hsq := pow_le_pow_left₀ (Real.log_nonneg (by linarith [abs_nonneg (t + y)])) hlin 2
      exact hsq.trans_eq (by ring)
    have h1y : (1 : ℝ) ≤ (1 + |y|) ^ 2 := by nlinarith [abs_nonneg y]
    calc ‖logDeriv riemannZeta ((sigma0 : ℂ) + ((t + y : ℝ) : ℂ) * Complex.I)‖
        ≤ C₁ * (Real.log (2 + |t + y|)) ^ 2 := h1
      _ ≤ C₁ * (((1 / Real.log 2) ^ 2 * (Real.log (2 + |t|)) ^ 2) * (1 + |y|) ^ 2) := by gcongr
      _ ≤ (C₁ * (1 / Real.log 2) ^ 2 * (Real.log (2 + |t|)) ^ 2 + 1) * (1 + |y|) ^ 2 := by
          nlinarith
  let zTerm : {ρ : ℂ // riemannZeta ρ = 0 ∧ sigma0 < ρ.re ∧ ρ.re < 1} → ℂ := fun ρ ↦
    (RiemannZeta.zetaZeroOrder ρ.1 : ℂ) * (x : ℂ) ^ (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I) *
      mellinTransform (fun u ↦ (W u : ℂ)) (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I)
  have hzTerm_sum : Summable zTerm := by
    obtain ⟨CZ, hCZ, hdecZ⟩ :=
      mellinTransform_smoothCompact_rpow_decay hh hW (sigma0 - 1 / 2) (1 / 2) 3
    refine ((summable_zeroResidueZ_majorant (x := max x 2) (t := t) (M := 3)
      (le_max_right x 2) (by norm_num)).mul_left CZ).of_norm_bounded fun ρ ↦ ?_
    dsimp only [zTerm]; rw [norm_mul, norm_mul, Complex.norm_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hx]
    have hre : (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I).re = ρ.1.re - 1 / 2 := by simp
    have him : |(ρ.1 - 1 / 2 - (t : ℂ) * Complex.I).im| = |t - ρ.1.im| := by simp [abs_sub_comm]
    rw [hre]
    have hre_nn : 0 ≤ ρ.1.re - 1 / 2 := by linarith [ρ.2.2.1, sigma0_def, eta_def]
    have hx_le : x ^ (ρ.1.re - 1 / 2) ≤ (max x 2) ^ (ρ.1.re - 1 / 2) :=
      Real.rpow_le_rpow hx.le (le_max_left x 2) hre_nn
    have h1 := hdecZ (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I)
      (by linarith [ρ.2.2.1, sigma0_def]) (by linarith [ρ.2.2.2])
    rw [him] at h1
    calc (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * x ^ (ρ.1.re - 1 / 2) *
          ‖mellinTransform (fun u ↦ (W u : ℂ)) (ρ.1 - 1 / 2 - (t : ℂ) * Complex.I)‖
        ≤ (RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * (max x 2) ^ (ρ.1.re - 1 / 2) *
            (CZ * (1 + |t - ρ.1.im|) ^ (-3 : ℝ)) := by gcongr
      _ = CZ * ((RiemannZeta.zetaZeroOrder ρ.1 : ℝ) * (max x 2) ^ (ρ.1.re - 1 / 2) *
            (1 + |t - ρ.1.im|) ^ (-3 : ℝ)) := by ring
  choose y_bot y_top hy_bot_ge hy_top_ge Z_box hZ_cov hrect_bd using
    fun k ↦ contour_rect_approx hrat hh hW hx t hCh hCW hhoriz hdecW k
  have hy_top_tendsto : Tendsto y_top atTop atTop :=
    tendsto_atTop_mono (fun k ↦ hy_top_ge k)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hy_bot_tendsto : Tendsto (fun k : ℕ ↦ -y_bot k) atTop atBot :=
    tendsto_neg_atTop_atBot.comp (tendsto_atTop_mono (fun k ↦ hy_bot_ge k)
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hLHS_tendsto : Tendsto (fun k : ℕ ↦
      Complex.I * (∫ y in (-y_bot k)..y_top k, F ((2 : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-y_bot k)..y_top k, F ((eta : ℂ) + (y : ℂ) * Complex.I))) atTop
      (𝓝 (Complex.I * (∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y : ℝ, F ((eta : ℂ) + (y : ℂ) * Complex.I)))) :=
    ((MeasureTheory.intervalIntegral_tendsto_integral hInt2 hy_bot_tendsto hy_top_tendsto).const_mul
      Complex.I).sub
      ((MeasureTheory.intervalIntegral_tendsto_integral
        hInt_eta hy_bot_tendsto hy_top_tendsto).const_mul Complex.I)
  have hZ_tendsto : Tendsto (fun k : ℕ ↦ ∑ ρ ∈ Z_box k, zTerm ρ) atTop (𝓝 (∑' ρ, zTerm ρ)) := by
    have hhas : Tendsto
        (fun s : Finset {ρ : ℂ // riemannZeta ρ = 0 ∧ sigma0 < ρ.re ∧ ρ.re < 1} ↦
          ∑ ρ ∈ s, zTerm ρ) atTop (𝓝 (∑' ρ, zTerm ρ)) := hzTerm_sum.hasSum
    rw [Metric.tendsto_atTop] at hhas ⊢
    intro ε hε
    obtain ⟨F₀, hF₀⟩ := hhas ε hε
    let K₀ : ℕ := Nat.ceil (∑ ρ ∈ F₀, |ρ.1.im|)
    refine ⟨K₀, fun k hk ↦ hF₀ (Z_box k) fun ρ hρ ↦ hZ_cov k ρ (by
      have h1 : |ρ.1.im| ≤ ∑ ρ' ∈ F₀, |ρ'.1.im| :=
        Finset.single_le_sum
          (f := fun ρ' : {ρ : ℂ // riemannZeta ρ = 0 ∧ sigma0 < ρ.re ∧ ρ.re < 1} ↦ |ρ'.1.im|)
          (fun _ _ ↦ abs_nonneg _) hρ
      have h2 : ∑ ρ' ∈ F₀, |ρ'.1.im| ≤ (K₀ : ℝ) := Nat.le_ceil _
      have h3 : (K₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
      linarith [abs_nonneg t])⟩
  have hRHS_tendsto : Tendsto (fun k : ℕ ↦ poleResidueR W x t - ∑ ρ ∈ Z_box k, zTerm ρ) atTop
      (𝓝 (poleResidueR W x t - ∑' ρ, zTerm ρ)) :=
    tendsto_const_nhds.sub hZ_tendsto
  have herr_zero : Tendsto (fun k : ℕ ↦
      2 * (2 - eta) * (2 * Real.pi)⁻¹ * Ch * (Real.log (|t| + (k : ℝ) + 5)) ^ 2 *
        max (x ^ eta) (x ^ (2 : ℝ)) * CW * ((k : ℝ) + 4) ^ (-4 : ℝ)) atTop (𝓝 0) := by
    let C_err : ℝ := 2 * (2 - eta) * (2 * Real.pi)⁻¹ * Ch * max (x ^ eta) (x ^ (2 : ℝ)) * CW
    have hdom : ∀ k : ℕ, ‖2 * (2 - eta) * (2 * Real.pi)⁻¹ * Ch *
        (Real.log (|t| + (k : ℝ) + 5)) ^ 2 * max (x ^ eta) (x ^ (2 : ℝ)) * CW *
        ((k : ℝ) + 4) ^ (-4 : ℝ)‖ ≤ (C_err * 4 * (|t| + 5)) * ((k : ℝ) + 4) ^ (-3 : ℝ) := by
      intro k
      have hk4 : (4 : ℝ) ≤ (k : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have hk_pos : 0 < (k : ℝ) + 4 := by linarith
      have hlog_le : (Real.log (|t| + (k : ℝ) + 5)) ^ 2 ≤ 4 * (|t| + 5) * ((k : ℝ) + 4) := by
        have h1 : |t| + (k : ℝ) + 5 ≤ (|t| + 5) * ((k : ℝ) + 4) := by
          nlinarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) k]
        have h2 := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ |t| + (k : ℝ) + 5)
          (by norm_num : (0 : ℝ) < 1 / 2)
        rw [div_eq_mul_inv, show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num] at h2
        have h2' : Real.log (|t| + (k : ℝ) + 5) ≤
            2 * ((|t| + 5) * ((k : ℝ) + 4)) ^ (1 / 2 : ℝ) := by
          have hrp := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
          linarith
        have h3 := pow_le_pow_left₀
          (Real.log_nonneg (by linarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) k])) h2' 2
        rw [mul_pow, ← Real.rpow_natCast (((|t| + 5) * ((k : ℝ) + 4)) ^ (1 / 2 : ℝ)) 2,
          ← Real.rpow_mul (by positivity)] at h3
        norm_num at h3
        exact h3.trans (by nlinarith [abs_nonneg t, Nat.cast_nonneg (α := ℝ) k])
      have hC_nn : 0 ≤ C_err := by dsimp only [C_err]; rw [eta_def]; positivity
      have hterm_nn : 0 ≤ 2 * (2 - eta) * (2 * Real.pi)⁻¹ * Ch *
          (Real.log (|t| + (k : ℝ) + 5)) ^ 2 * max (x ^ eta) (x ^ (2 : ℝ)) * CW *
          ((k : ℝ) + 4) ^ (-4 : ℝ) := by
        rw [eta_def]
        exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg
          (by norm_num) (by positivity)) (by positivity)) (sq_nonneg _))
          (le_max_of_le_left (Real.rpow_nonneg hx.le _))) hCW.le)
          (Real.rpow_nonneg hk_pos.le _)
      rw [Real.norm_of_nonneg hterm_nn]
      have hpow_comb : ((k : ℝ) + 4) * ((k : ℝ) + 4) ^ (-4 : ℝ) = ((k : ℝ) + 4) ^ (-3 : ℝ) := by
        calc ((k : ℝ) + 4) * ((k : ℝ) + 4) ^ (-4 : ℝ)
            = ((k : ℝ) + 4) ^ (1 : ℝ) * ((k : ℝ) + 4) ^ (-4 : ℝ) := by rw [Real.rpow_one]
          _ = ((k : ℝ) + 4) ^ ((1 : ℝ) + -4) := by rw [Real.rpow_add hk_pos]
          _ = ((k : ℝ) + 4) ^ (-3 : ℝ) := by norm_num
      calc 2 * (2 - eta) * (2 * Real.pi)⁻¹ * Ch * (Real.log (|t| + (k : ℝ) + 5)) ^ 2 *
            max (x ^ eta) (x ^ (2 : ℝ)) * CW * ((k : ℝ) + 4) ^ (-4 : ℝ)
          = C_err * (Real.log (|t| + (k : ℝ) + 5)) ^ 2 * ((k : ℝ) + 4) ^ (-4 : ℝ) := by
              dsimp only [C_err]; ring
        _ ≤ C_err * (4 * (|t| + 5) * ((k : ℝ) + 4)) * ((k : ℝ) + 4) ^ (-4 : ℝ) := by gcongr
        _ = (C_err * 4 * (|t| + 5)) * (((k : ℝ) + 4) * ((k : ℝ) + 4) ^ (-4 : ℝ)) := by ring
        _ = (C_err * 4 * (|t| + 5)) * ((k : ℝ) + 4) ^ (-3 : ℝ) := by rw [hpow_comb]
    refine squeeze_zero_norm hdom ?_
    have hpow_lim : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 4) ^ (-3 : ℝ)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 3)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using hpow_lim.const_mul (C_err * 4 * (|t| + 5))
  have hdiff_tendsto : Tendsto (fun k : ℕ ↦
      (Complex.I * (∫ y in (-y_bot k)..y_top k, F ((2 : ℂ) + (y : ℂ) * Complex.I)) -
        Complex.I * (∫ y in (-y_bot k)..y_top k, F ((eta : ℂ) + (y : ℂ) * Complex.I))) -
      (poleResidueR W x t - ∑ ρ ∈ Z_box k, zTerm ρ)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun k ↦ hrect_bd k) herr_zero
  have hlim_eq : (Complex.I * (∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I * (∫ y : ℝ, F ((eta : ℂ) + (y : ℂ) * Complex.I))) -
      (poleResidueR W x t - ∑' ρ, zTerm ρ) = 0 :=
    tendsto_nhds_unique (hLHS_tendsto.sub hRHS_tendsto) hdiff_tendsto
  have hF2_eq : Complex.I * (∫ y : ℝ, F ((2 : ℂ) + (y : ℂ) * Complex.I)) =
      dirichletPoly W x t := by
    rw [dirichletPoly_eq_vertical_integral_two hh hW hx t, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_const_mul]
    congr 1; funext y; dsimp only [F]; ring
  have hFeta_eq : Complex.I * (∫ y : ℝ, F ((eta : ℂ) + (y : ℂ) * Complex.I)) =
      contourRemainderQ W x t := by
    rw [contourRemainderQ_def, ← MeasureTheory.integral_const_mul,
      ← MeasureTheory.integral_const_mul]
    congr 1; funext y; dsimp only [F]; ring
  have hZ_eq : zeroResidueZ W x t = ∑' ρ, zTerm ρ := rfl
  rw [← hF2_eq, ← hFeta_eq, hZ_eq]
  linear_combination hlim_eq

end Papers.arxiv_2610_32672
