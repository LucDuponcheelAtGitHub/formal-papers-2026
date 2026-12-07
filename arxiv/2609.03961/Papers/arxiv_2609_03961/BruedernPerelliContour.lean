module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, Alexandru Zaharescu, Dirk
   Zeindler, "On the exponential sum over squarefree integers", arXiv:2609.03961v1,
   https://arxiv.org/abs/2609.03961. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.RiemannHypothesis.Generalized
public import Mathlib.NumberTheory.DirichletCharacter.GaussSum
public import Mathlib.NumberTheory.LSeries.Dirichlet
public import Papers.arxiv_2609_03961.BruedernPerelliDefs

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Papers.arxiv_2609_03961.BruedernPerelliCahenMellin
import Papers.arxiv_2609_03961.BruedernPerelliMeanSquare
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.DirichletCharacter.LFunction.ChangeLevel

/-!
# Shifted Cahen–Mellin Contour Formula and Farey-Center Character Decomposition

This module shifts the complex Cahen–Mellin integral from $\mathrm{Re}(s) = 2$ to
$\mathrm{Re}(s) = \frac{1}{4} + \delta$ conditional on `GeneralizedRiemannHypothesis` under
standard Lean axioms, deriving the Dirichlet character contour formula for `abelSqfreeExpSum`.

## Main declarations

- `Papers.arxiv_2609_03961.shiftedCharIntegral` (`shiftedCharIntegral_def`)
- `Papers.arxiv_2609_03961.integrable_shiftedCharIntegral_integrand`
- `Papers.arxiv_2609_03961.abelSqfreeExpSum_sub_approx_eq_sum_shiftedCharIntegral`

## Source correspondence

Section 6 (Equations (6.1) and (6.3)) of `arXiv:2609.03961v1`.

## Formalization Notes

None.
-/

public section

open Complex Filter MeasureTheory Set
open scoped ArithmeticFunction.Moebius BigOperators Real Topology

namespace Papers.arxiv_2609_03961

section ContourShift

private lemma norm_LFunction_le_poly_on_strip {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    ∃ C B : ℝ, 0 < C ∧ 1 ≤ B ∧ ∀ s : ℂ, 1 / 4 ≤ s.re → s.re ≤ 2 → 1 ≤ |s.im| →
      ‖χ.LFunction s‖ ≤ C * (1 + |s.im|) ^ B := by
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (NeZero.pos q)
  have hc_pos : (0 : ℝ) < χ.conductor := Nat.cast_pos.mpr (NeZero.pos χ.conductor)
  obtain ⟨A_cl, hAcl, hcl⟩ := DirichletCharacter.exists_norm_LFunction_changeLevel_le_rpow
    (by norm_num : (0 : ℝ) < 1 / 4) one_pos
  have hch_aux : ∀ s : ℂ, 1 / 4 ≤ s.re → 1 ≤ |s.im| →
      ‖χ.LFunction s‖ ≤ A_cl * (q : ℝ) * ‖χ.primitiveCharacter.LFunction s‖ := fun s hlo him ↦ by
    have hs1 : s ≠ 1 := fun h ↦ by rw [h, one_im, abs_zero] at him; linarith
    have h := (hcl χ.conductor q χ.primitiveCharacter χ.conductor_dvd_level s hlo (Or.inr hs1)).1
    rwa [χ.changeLevel_primitiveCharacter, Real.rpow_one] at h
  by_cases hχ1 : χ.primitiveCharacter = 1
  · obtain ⟨C_z, A_z, hCz, _, hzeta⟩ := RiemannZeta.exists_norm_riemannZeta_le_on_strip (1 / 4) 2
    set B : ℝ := max 1 A_z
    refine ⟨A_cl * (q : ℝ) * C_z, B, by positivity, le_max_left _ _, fun s hs_lo hs_hi him ↦ ?_⟩
    have hq0_eq : χ.conductor = 1 := by
      rw [← (DirichletCharacter.isPrimitive_def _).mp χ.primitiveCharacter_isPrimitive,
        DirichletCharacter.eq_one_iff_conductor_eq_one.mp hχ1]
    have hL_eq : χ.primitiveCharacter.LFunction s = riemannZeta s := by
      have : ∀ (m : ℕ) [NeZero m], m = 1 → ∀ (ψ : DirichletCharacter ℂ m),
          ψ.LFunction s = riemannZeta s := fun m _ hm ψ ↦ by
        subst hm; exact congrFun ψ.LFunction_modOne_eq s
      exact this χ.conductor hq0_eq χ.primitiveCharacter
    have hpow : (1 + |s.im|) ^ A_z ≤ (1 + |s.im|) ^ B :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (le_max_right 1 A_z)
    have hch := hch_aux s hs_lo him; rw [hL_eq] at hch
    calc ‖χ.LFunction s‖
        ≤ A_cl * (q : ℝ) * (C_z * (1 + |s.im|) ^ B) :=
          hch.trans (by gcongr; exact (hzeta s hs_lo hs_hi him).trans (by gcongr))
      _ = A_cl * (q : ℝ) * C_z * (1 + |s.im|) ^ B := by ring
  · obtain ⟨C_d, A_d, B_d, hCd, _, hBd, hdir⟩ :=
      DirichletCharacter.exists_norm_LFunction_le_on_strip (1 / 4) 2
    have hca_pos : 0 < (χ.conductor : ℝ) ^ A_d := Real.rpow_pos_of_pos hc_pos A_d
    have h4b_pos : 0 < (4 : ℝ) ^ B_d := Real.rpow_pos_of_pos (by norm_num) B_d
    refine ⟨A_cl * (q : ℝ) * (C_d * (χ.conductor : ℝ) ^ A_d * 4 ^ B_d), B_d,
      by positivity, hBd, fun s hs_lo hs_hi him ↦ ?_⟩
    have him4 : (|s.im| + 4) ^ B_d ≤ 4 ^ B_d * (1 + |s.im|) ^ B_d := by
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (by linarith)
    have hprim := hdir χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hχ1 s hs_lo hs_hi
    calc ‖χ.LFunction s‖
        ≤ A_cl * (q : ℝ) * (C_d * (χ.conductor : ℝ) ^ A_d * (4 ^ B_d * (1 + |s.im|) ^ B_d)) :=
          (hch_aux s hs_lo him).trans (by gcongr; exact hprim.trans (by gcongr))
      _ = A_cl * (q : ℝ) * (C_d * (χ.conductor : ℝ) ^ A_d * 4 ^ B_d) * (1 + |s.im|) ^ B_d := by ring

private lemma tendsto_horiz_abelContourIntegrand_zero (hGRH : GeneralizedRiemannHypothesis)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) {z : ℂ} (hz : 0 < z.re)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) (sgn : ℝ) (hsgn : |sgn| = 1) :
    Tendsto (fun T : ℝ ↦ ∫ x : ℝ in (1 / 4 + δ)..2,
        abelContourIntegrand χ z ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)) atTop (𝓝 0) := by
  obtain ⟨hz0, hz_arg⟩ := re_pos_iff_ne_zero_and_abs_arg_lt_pi_div_two.mp hz
  set σ : ℝ := 1 / 4 + δ with hσ_def
  set η : ℝ := Real.pi / 2 - |z.arg| with hη_def
  have hη : 0 < η := sub_pos.mpr hz_arg
  obtain ⟨_, c₂, _, hc₂, hst⟩ := RiemannZeta.exists_stirling_bounds_on_strip (B := 2) (by norm_num)
  obtain ⟨C₁, B, hC₁, _, hL_bd⟩ := norm_LFunction_le_poly_on_strip χ
  obtain ⟨C₂, hC₂, hinv_bd⟩ := norm_invSqLFunction_le_poly_on_horiz hGRH χ hδ0 hδ4
  set R_z : ℝ := max (‖z‖ ^ (-σ)) (‖z‖ ^ (-2 : ℝ))
  have hRz_pos : 0 < R_z := lt_max_of_lt_left (Real.rpow_pos_of_pos (norm_pos_iff.mpr hz0) _)
  set m : ℕ := ⌈B⌉₊ + 3
  set K : ℝ := 2 * R_z * c₂ * C₁ * C₂ * (2 : ℝ) ^ m * (η⁻¹) ^ m
  have hlim : Tendsto (fun T : ℝ ↦ K * ((η * T) ^ m * Real.exp (-(η * T)))) atTop (𝓝 0) := by
    simpa [mul_zero] using ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
      (tendsto_id.const_mul_atTop hη)).const_mul K
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT1
  set M_T : ℝ := R_z * c₂ * C₁ * C₂ * (1 + T) ^ m * Real.exp (-η * T)
  have hpt : ∀ x ∈ Set.uIoc σ 2,
      ‖abelContourIntegrand χ z ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖ ≤ M_T := by
    intro x hx; rw [Set.uIoc_of_le (by linarith)] at hx
    set s : ℂ := (x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I
    have hs_re : s.re = x := by simp [s]
    have hs_im : |s.im| = T := by
      simp only [s, add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one, add_zero,
        zero_add, abs_mul, hsgn, one_mul, abs_of_pos (zero_lt_one.trans_le hT1)]
    have hz_bd : ‖z ^ (-s)‖ ≤ R_z * Real.exp (|z.arg| * T) := by
      dsimp [s]; rw [norm_cpow_neg_vertical hz0 x (sgn * T)]
      have h1 : ‖z‖ ^ (-x) ≤ R_z := by
        have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        rcases le_total 0 (Real.log ‖z‖) with hl | hl <;> rw [Real.rpow_def_of_pos hnz (-x)]
        · exact ((Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (neg_le_neg hx.1.le) hl)).trans_eq
            (Real.rpow_def_of_pos hnz (-σ)).symm).trans (le_max_left _ _)
        · exact ((Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (neg_le_neg hx.2) hl)).trans_eq
            (Real.rpow_def_of_pos hnz (-2)).symm).trans (le_max_right _ _)
      have h2 : sgn * T * z.arg ≤ |z.arg| * T := (le_abs_self _).trans_eq
        (by rw [abs_mul, abs_mul, hsgn, abs_of_pos (zero_lt_one.trans_le hT1)]; ring)
      exact mul_le_mul h1 (Real.exp_le_exp.mpr h2) (Real.exp_pos _).le hRz_pos.le
    have hG_bd : ‖Complex.Gamma s‖ ≤ c₂ * (1 + T) ^ (2 : ℝ) * Real.exp (-Real.pi * T / 2) := by
      have hG := (hst s (by rw [hs_re]; linarith [hx.1]) (by rw [hs_re]; exact hx.2)).2
      rw [hs_re, hs_im] at hG
      exact hG.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith [hx.2])) hc₂.le)
        (Real.exp_pos _).le)
    have hL : ‖χ.LFunction s‖ ≤ C₁ * (1 + T) ^ B := by
      simpa [hs_im] using hL_bd s (by rw [hs_re]; linarith [hx.1]) (hs_re ▸ hx.2) (hs_im ▸ hT1)
    have hinv : ‖invSqLFunction χ s‖ ≤ C₂ * (1 + T) := by
      simpa [hs_im] using hinv_bd s (by rw [hs_re]; linarith [hx.1]) (hs_re ▸ hx.2) (hs_im ▸ hT1)
    have hpow_comb : (1 + T) ^ (2 : ℝ) * (1 + T) ^ B * (1 + T) ≤ (1 + T) ^ m := by
      have h1T : 0 < 1 + T := by linarith
      rw [← Real.rpow_add h1T, ← Real.rpow_add_one h1T.ne',
        show 2 + B + 1 = B + 3 by ring, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith)
        (by dsimp [m]; push_cast; linarith [Nat.le_ceil B])
    rw [abelContourIntegrand_def, norm_mul, norm_mul, norm_mul]
    calc ‖z ^ (-s)‖ * ‖Complex.Gamma s‖ * (‖χ.LFunction s‖ * ‖invSqLFunction χ s‖)
        ≤ R_z * c₂ * C₁ * C₂ * ((1 + T) ^ (2 : ℝ) * (1 + T) ^ B * (1 + T)) *
            (Real.exp (|z.arg| * T) * Real.exp (-Real.pi * T / 2)) :=
          (mul_le_mul (mul_le_mul hz_bd hG_bd (norm_nonneg _) (by positivity))
            (mul_le_mul hL hinv (norm_nonneg _) (by positivity))
            (by positivity) (by positivity)).trans_eq (by ring)
      _ ≤ R_z * c₂ * C₁ * C₂ * (1 + T) ^ m *
            (Real.exp (|z.arg| * T) * Real.exp (-Real.pi * T / 2)) := by gcongr
      _ = M_T := by dsimp [M_T]; rw [← Real.exp_add]; congr 2; rw [hη_def]; ring
  have h1T_pow : (1 + T) ^ m ≤ (2 : ℝ) ^ m * (η⁻¹) ^ m * (η * T) ^ m :=
    (pow_le_pow_left₀ (by positivity) (by linarith : 1 + T ≤ 2 * T) m).trans_eq
      (by rw [show 2 * T = 2 * η⁻¹ * (η * T) by field_simp [hη.ne'], mul_pow, mul_pow])
  calc ‖∫ x : ℝ in σ..2, abelContourIntegrand χ z ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * Complex.I)‖
      ≤ M_T * |2 - σ| := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    _ ≤ M_T * 2 := by gcongr; rw [abs_of_pos (by linarith)]; linarith
    _ = 2 * R_z * c₂ * C₁ * C₂ * (1 + T) ^ m * Real.exp (-η * T) := by dsimp [M_T]; ring
    _ ≤ 2 * R_z * c₂ * C₁ * C₂ * ((2 : ℝ) ^ m * (η⁻¹) ^ m * (η * T) ^ m) * Real.exp (-η * T) := by
        gcongr
    _ = K * ((η * T) ^ m * Real.exp (-(η * T))) := by
        dsimp [K]; rw [show -(η * T) = -η * T by ring]; ring

/-- Shifted vertical-line contour integral attached to $d \mid q$ and $\psi \pmod d$. -/
noncomputable def shiftedCharIntegral {q : ℕ} [NeZero q] (d : q.divisors)
    (ψ : DirichletCharacter ℂ d.1) (σ N β : ℝ) : ℂ :=
  (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
    ((((q / d.1 : ℕ) : ℂ) * ((1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ))) ^
        (-((σ : ℂ) + (t : ℂ) * Complex.I))) *
      Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) *
      ((DirichletCharacter.changeLevel (Nat.mem_divisors.mp d.2).1 ψ).LFunction
          ((σ : ℂ) + (t : ℂ) * Complex.I) /
        (((DirichletCharacter.changeLevel (Nat.mem_divisors.mp d.2).1 ψ) ^ 2).LFunction
          (2 * ((σ : ℂ) + (t : ℂ) * Complex.I))))

/-- Definitional equality for `shiftedCharIntegral`. -/
theorem shiftedCharIntegral_def {q : ℕ} [NeZero q] (d : q.divisors)
    (ψ : DirichletCharacter ℂ d.1) (σ N β : ℝ) :
    shiftedCharIntegral d ψ σ N β =
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
        ((((q / d.1 : ℕ) : ℂ) * ((1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ))) ^
            (-((σ : ℂ) + (t : ℂ) * Complex.I))) *
          Complex.Gamma ((σ : ℂ) + (t : ℂ) * Complex.I) *
          ((DirichletCharacter.changeLevel (Nat.mem_divisors.mp d.2).1 ψ).LFunction
              ((σ : ℂ) + (t : ℂ) * Complex.I) /
            (((DirichletCharacter.changeLevel (Nat.mem_divisors.mp d.2).1 ψ) ^ 2).LFunction
              (2 * ((σ : ℂ) + (t : ℂ) * Complex.I)))) := by rfl

private lemma re_div_sub_two_pi_mul_I_pos {q : ℕ} [NeZero q] (d : q.divisors)
    {N : ℝ} (hN : 0 < N) (β : ℝ) :
    0 < ((((q / d.1 : ℕ) : ℂ) * ((1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ)))).re := by
  have hg : 0 < q / d.1 := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) (Nat.mem_divisors.mp d.2).1)
    (Nat.pos_of_mem_divisors d.2)
  rw [← Complex.ofReal_natCast, show (1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ) =
    ((1 / N : ℝ) : ℂ) - ((2 * Real.pi * β : ℝ) : ℂ) * Complex.I by push_cast; ring]
  simp only [mul_re, ofReal_re, ofReal_im, sub_re, I_re, mul_zero, I_im, mul_one, sub_self,
    sub_zero, zero_mul]
  positivity

/-- Vertical-line integrability of the `shiftedCharIntegral` integrand at $\frac{1}{4} + \delta$. -/
theorem integrable_shiftedCharIntegral_integrand (hGRH : GeneralizedRiemannHypothesis)
    {q : ℕ} [NeZero q] (d : q.divisors) (ψ : DirichletCharacter ℂ d.1)
    {N : ℝ} (hN : 0 < N) (β : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    Integrable fun t : ℝ ↦
      ((((q / d.1 : ℕ) : ℂ) * ((1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ))) ^
          (-((((1 / 4 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)))) *
        Complex.Gamma (((1 / 4 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) *
        ((DirichletCharacter.changeLevel (Nat.mem_divisors.mp d.2).1 ψ).LFunction
            (((1 / 4 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) /
          (((DirichletCharacter.changeLevel (Nat.mem_divisors.mp d.2).1 ψ) ^ 2).LFunction
            (2 * (((1 / 4 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I)))) := by
  refine (integrable_abelContourIntegrand_sigma hGRH
    (DirichletCharacter.changeLevel (Nat.mem_divisors.mp d.2).1 ψ)
    (re_div_sub_two_pi_mul_I_pos d hN β) hδ0 hδ4).congr (Eventually.of_forall fun t ↦ ?_)
  have hs_ne : (((1 / 4 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 1 / 2 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  exact abelContourIntegrand_eq_div _ _ hs_ne

private lemma tsum_moebius_sq_mul_changeLevel_cexp_eq (hGRH : GeneralizedRiemannHypothesis)
    {q : ℕ} [NeZero q] (d : q.divisors) (ψ : DirichletCharacter ℂ d.1)
    {z : ℂ} (hz : 0 < z.re) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    (∑' m : ℕ, (μ m : ℂ) ^ 2 * (DirichletCharacter.changeLevel (Nat.mem_divisors.mp d.2).1 ψ) m *
        Complex.exp (-(m : ℂ) * z)) =
      (if ψ.conductor = 1 then z⁻¹ * (6 / (Real.pi : ℂ) ^ 2) *
          ((∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) + 1) : ℝ) : ℝ) : ℂ) else 0) +
      (2 * Real.pi : ℂ)⁻¹ * ∫ t : ℝ,
        abelContourIntegrand (DirichletCharacter.changeLevel (Nat.mem_divisors.mp d.2).1 ψ) z
          (((1 / 4 + δ : ℝ) : ℂ) + (t : ℂ) * Complex.I) := by
  classical
  simp_rw [← DirichletCharacter.eq_one_iff_conductor_eq_one (χ := ψ)]
  have hdq : d.1 ∣ q := (Nat.mem_divisors.mp d.2).1
  set χ : DirichletCharacter ℂ q := DirichletCharacter.changeLevel hdq ψ
  set σ : ℝ := 1 / 4 + δ with hσ_def
  obtain ⟨hz0, _⟩ := re_pos_iff_ne_zero_and_abs_arg_lt_pi_div_two.mp hz
  set Res : ℂ := if ψ = 1 then z⁻¹ * (6 / (Real.pi : ℂ) ^ 2) *
      ((∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) + 1) : ℝ) : ℝ) : ℂ) else 0
  let U : Set ℂ := {s : ℂ | 1 / 4 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let S : Finset ℂ := if ψ = 1 then {1} else ∅
  have hDiff_US : DifferentiableOn ℂ (abelContourIntegrand χ z) (U \ (↑S : Set ℂ)) := fun s hs ↦ by
    by_cases hψ1 : ψ = 1
    · exact (differentiableAt_abelContourIntegrand hGRH χ hz0 hs.1
        (.inl (by simpa [S, hψ1] using hs.2))).differentiableWithinAt
    · have hχ1 : χ ≠ 1 := fun h ↦ hψ1 ((DirichletCharacter.changeLevel_eq_one_iff hdq).mp h)
      exact (differentiableAt_abelContourIntegrand hGRH χ hz0 hs.1
        (.inr hχ1)).differentiableWithinAt
  have hMero : ∀ s ∈ S, s ∈ U → MeromorphicAt (abelContourIntegrand χ z) s := fun s hsS _ ↦ by
    by_cases hψ1 : ψ = 1
    · simp only [S, hψ1, ↓reduceIte, Finset.mem_singleton] at hsS; subst hsS
      rw [show χ = 1 by simp [χ, hψ1]]; exact meromorphicAt_abelContourIntegrand_one hGRH hz0
    · simp [S, hψ1] at hsS
  let V (c T : ℝ) : ℂ := ∫ y : ℝ in (-T)..T, abelContourIntegrand χ z ((c : ℂ) + (y : ℂ) * I)
  let H (sgn T : ℝ) : ℂ :=
    ∫ x : ℝ in σ..2, abelContourIntegrand χ z ((x : ℂ) + ((sgn * T : ℝ) : ℂ) * I)
  have hRect_id : ∀ T : ℝ, 1 ≤ T → (2 * (Real.pi : ℂ))⁻¹ * V 2 T =
      Res + (2 * (Real.pi : ℂ))⁻¹ * V σ T -
        (2 * (Real.pi : ℂ) * I)⁻¹ * (H (-1) T - H 1 T) := fun T hT1 ↦ by
    set zR : ℂ := (σ : ℂ) + ((-T : ℝ) : ℂ) * I
    set wR : ℂ := ((2 : ℝ) : ℂ) + (T : ℂ) * I
    have hzR_re : zR.re = σ := by simp [zR]
    have hzR_im : zR.im = -T := by simp [zR]
    have hwR_re : wR.re = 2 := by simp [wR]
    have hwR_im : wR.im = T := by simp [wR]
    have hRectU : zR.Rectangle wR ⊆ U := fun p hp ↦ by
      have hp_re := hp.1; rw [hzR_re, hwR_re, Set.uIcc_of_le (by linarith)] at hp_re
      change 1 / 4 < p.re; linarith [hp_re.1]
    have hFr_disj : ∀ p ∈ frontier (zR.Rectangle wR), p ∉ (↑S : Set ℂ) := fun p hp hpS ↦ by
      by_cases hψ1 : ψ = 1
      · simp only [S, hψ1, ↓reduceIte, Finset.coe_singleton, Set.mem_singleton_iff] at hpS
        subst hpS; rw [Complex.frontier_rectangle, hzR_re, hzR_im, hwR_re, hwR_im] at hp
        rcases hp with ⟨_, him⟩ | ⟨hre, _⟩
        · rcases (by simpa using him : (0 : ℝ) = -T ∨ (0 : ℝ) = T) with h | h <;> linarith
        · rcases (by simpa using hre : (1 : ℝ) = σ ∨ (1 : ℝ) = 2) with h | h <;> linarith
      · simp [S, hψ1] at hpS
    have hCont_fr : ContinuousOn (abelContourIntegrand χ z) (frontier (zR.Rectangle wR)) :=
      hDiff_US.continuousOn.mono fun p hp ↦
        ⟨hRectU ((Complex.isClosed_rectangle zR wR).frontier_subset hp), hFr_disj p hp⟩
    have hRes_thm := TauCeti.Contour.classicalResidueTheorem_nullHomologous hU_open hDiff_US hMero
      (Complex.isPiecewiseC1On_rectBoundary zR wR)
      (fun t _ ↦ hRectU (Complex.rectBoundary_mem_rectangle t))
      ((Complex.rectBoundary_zero zR wR).trans (Complex.rectBoundary_four zR wR).symm)
      (fun t _ ↦ hFr_disj _ (Complex.rectBoundary_mem_frontier t))
      (TauCeti.Contour.isNullHomologous_rectBoundary hRectU)
    have hSum_res : (∑ s ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary zR wR) 0 4 s *
        TauCeti.Contour.residue (abelContourIntegrand χ z) s) = Res := by
      by_cases hψ1 : ψ = 1
      · simp only [S, Res, hψ1, ↓reduceIte, Finset.sum_singleton]
        have hwind : TauCeti.Contour.windingNumber (Complex.rectBoundary zR wR) 0 4 1 = 1 :=
          TauCeti.Contour.windingNumber_rectBoundary_eq_one
            ⟨by simp [hzR_re, hwR_re]; linarith, by simp [hzR_im, hwR_im]; linarith⟩
        have hcongr_nhds : abelContourIntegrand χ z =ᶠ[𝓝[≠] (1 : ℂ)]
            fun s ↦ (z⁻¹) ^ s * Complex.Gamma s *
              ((DirichletCharacter.changeLevel hdq ψ).LFunction s /
                ((DirichletCharacter.changeLevel hdq ψ) ^ 2).LFunction (2 * s)) := by
          filter_upwards [nhdsWithin_le_nhds ((isOpen_lt continuous_const
            Complex.continuous_re).mem_nhds (by simp; norm_num : (3 / 4 : ℝ) < (1 : ℂ).re))]
            with s hs34
          have hs_ne : s ≠ 1 / 2 := fun h ↦ by
            have := congrArg Complex.re h; simp at this; linarith [show 3 / 4 < s.re from hs34]
          rw [abelContourIntegrand_eq_div χ z hs_ne, inv_cpow_eq_cpow_neg_of_re_pos hz s]
        rw [hwind, one_mul, TauCeti.Contour.residue_congr_nhdsNE hcongr_nhds,
          residue_abel_integrand_at_one hdq (inv_ne_zero hz0) ψ hψ1]
      · simp [S, Res, hψ1]
    rw [Complex.integral_rectBoundary hCont_fr, hSum_res] at hRes_thm
    dsimp only [V, H]
    simp only [hzR_re, hzR_im, hwR_re, hwR_im, smul_eq_mul, neg_one_mul, one_mul] at hRes_thm ⊢
    set H_bot := ∫ x : ℝ in σ..2, abelContourIntegrand χ z ((x : ℂ) + ((-T : ℝ) : ℂ) * I)
    set H_top := ∫ x : ℝ in σ..2, abelContourIntegrand χ z ((x : ℂ) + (T : ℂ) * I)
    set V2 := ∫ y : ℝ in (-T)..T, abelContourIntegrand χ z (((2 : ℝ) : ℂ) + (y : ℂ) * I)
    set VS := ∫ y : ℝ in (-T)..T, abelContourIntegrand χ z ((σ : ℂ) + (y : ℂ) * I)
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
    linear_combination hRes_thm
  have hVert2_lim := (MeasureTheory.intervalIntegral_tendsto_integral
    (integrable_abelContourIntegrand_two hGRH χ hz)
    tendsto_neg_atTop_atBot tendsto_id).const_mul (2 * (Real.pi : ℂ))⁻¹
  have hVertS_lim := (MeasureTheory.intervalIntegral_tendsto_integral
    (integrable_abelContourIntegrand_sigma hGRH χ hz hδ0 hδ4)
    tendsto_neg_atTop_atBot tendsto_id).const_mul (2 * (Real.pi : ℂ))⁻¹
  have hH_sub := (tendsto_horiz_abelContourIntegrand_zero hGRH χ hz hδ0 hδ4 (-1) (by norm_num)).sub
    (tendsto_horiz_abelContourIntegrand_zero hGRH χ hz hδ0 hδ4 1 (by norm_num))
  have hRHS_lim : Tendsto (fun T : ℝ ↦
      Res + (2 * (Real.pi : ℂ))⁻¹ * V σ T - (2 * (Real.pi : ℂ) * I)⁻¹ * (H (-1) T - H 1 T))
      atTop (𝓝 (Res + (2 * (Real.pi : ℂ))⁻¹ *
        ∫ t : ℝ, abelContourIntegrand χ z ((σ : ℂ) + (t : ℂ) * I))) := by
    have h0 := ((tendsto_const_nhds (x := Res)).add hVertS_lim).sub
      (hH_sub.const_mul (2 * (Real.pi : ℂ) * I)⁻¹)
    rwa [sub_zero, mul_zero, sub_zero] at h0
  have hEq_int := tendsto_nhds_unique hVert2_lim
    (hRHS_lim.congr' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT using
      (hRect_id T hT).symm))
  rw [tsum_moebius_sq_mul_dirichlet_cexp_eq_integral_two χ hz]
  refine (congrArg ((2 * Real.pi : ℂ)⁻¹ * ·)
    (integral_congr_ae (Eventually.of_forall fun t ↦ ?_))).trans hEq_int
  have hs_ne : ((2 : ℝ) : ℂ) + (t : ℂ) * I ≠ 1 / 2 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; norm_num at this
  simpa using (abelContourIntegrand_eq_div χ z hs_ne).symm

end ContourShift

section FareyCharacterFormula

private lemma isUnit_zmod_of_isCoprime_dvd {d q : ℕ} (hdq : d ∣ q) {a : ℤ}
    (ha : IsCoprime a (q : ℤ)) : IsUnit (a : ZMod d) := by
  obtain ⟨k, rfl⟩ := hdq; push_cast at ha; obtain ⟨u, v, huv⟩ := ha.of_mul_right_left
  exact isUnit_iff_exists_inv.mpr ⟨(u : ZMod d),
    by simpa [mul_comm] using congrArg (Int.cast (R := ZMod d)) huv⟩

private lemma ite_coprime_stdExp_eq_sum_dirichlet {q : ℕ} (d : q.divisors) {a : ℤ}
    (ha : IsCoprime a (q : ℤ)) (m : ℕ) :
    (if m.Coprime q then CircleMethod.stdExp ((a : ℝ) * (m : ℝ) / (d.1 : ℝ)) else 0) =
      ((d.1.totient : ℝ) : ℂ)⁻¹ * ∑ ψ : DirichletCharacter ℂ d.1,
        ψ (a : ZMod d.1) * gaussSum ψ⁻¹ ZMod.stdAddChar *
          (DirichletCharacter.changeLevel (Nat.mem_divisors.mp d.2).1 ψ) m := by
  have hdq : d.1 ∣ q := (Nat.mem_divisors.mp d.2).1
  by_cases hm : m.Coprime q
  · rw [ite_eq_left hm]
    have hm_int : IsCoprime (m : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hm
    set u : ZMod d.1 := (a : ZMod d.1) * (m : ZMod d.1)
    have hu : IsUnit u := (isUnit_zmod_of_isCoprime_dvd hdq ha).mul
      ((ZMod.isUnit_iff_coprime m d.1).mpr (hm.coprime_dvd_right hdq))
    have hsum_ψ : (∑ ψ : DirichletCharacter ℂ d.1,
          ψ (a : ZMod d.1) * gaussSum ψ⁻¹ ZMod.stdAddChar *
            (DirichletCharacter.changeLevel hdq ψ) m) =
        ∑ x : ZMod d.1, ZMod.stdAddChar x * ∑ ψ : DirichletCharacter ℂ d.1, ψ⁻¹ x * ψ u := by
      have hterm : ∀ ψ : DirichletCharacter ℂ d.1, ψ (a : ZMod d.1) * gaussSum ψ⁻¹ ZMod.stdAddChar *
            (DirichletCharacter.changeLevel hdq ψ) m =
          ∑ x : ZMod d.1, ZMod.stdAddChar x * (ψ⁻¹ x * ψ u) := fun ψ ↦ by
        have hcl : (DirichletCharacter.changeLevel hdq ψ) (m : ZMod q) = ψ (m : ZMod d.1) := by
          simpa using DirichletCharacter.changeLevel_eq_cast_of_dvd' ψ hdq hm_int
        rw [hcl, show ψ (a : ZMod d.1) * gaussSum ψ⁻¹ ZMod.stdAddChar * ψ (m : ZMod d.1) =
            gaussSum ψ⁻¹ ZMod.stdAddChar * (ψ (a : ZMod d.1) * ψ (m : ZMod d.1)) by ring,
          ← map_mul ψ, gaussSum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ by dsimp [u]; ring
      simp_rw [hterm]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
    have horth : ∀ x : ZMod d.1, (∑ ψ : DirichletCharacter ℂ d.1, ψ⁻¹ x * ψ u) =
        if x = u then (d.1.totient : ℂ) else 0 := fun x ↦ by
      by_cases hx : IsUnit x
      · have hrinv : Ring.inverse x = x⁻¹ := by
          rw [Ring.inverse_of_isUnit hx, ZMod.inv_eq_of_mul_eq_one d.1 x _ hx.mul_val_inv]
        rw [Finset.sum_congr rfl fun ψ _ ↦ by rw [MulChar.inv_apply, hrinv],
          DirichletCharacter.sum_char_inv_mul_char_eq ℂ hx u]
      · simp [MulChar.map_nonunit _ hx, show x ≠ u from fun h ↦ hx (h ▸ hu)]
    rw [hsum_ψ]; simp_rw [horth, mul_ite, mul_zero]
    have htot_ne : ((d.1.totient : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.totient_pos.mpr (NeZero.pos d.1)).ne'
    simp only [Finset.sum_ite_eq' Finset.univ u, Finset.mem_univ, ↓reduceIte]
    rw [show (d.1.totient : ℂ) = ((d.1.totient : ℝ) : ℂ) by norm_cast,
      mul_comm (ZMod.stdAddChar u), ← mul_assoc, inv_mul_cancel₀ htot_ne, one_mul,
      show u = ((a * (m : ℤ) : ℤ) : ZMod d.1) by simp [u],
      ZMod.stdAddChar_apply, ZMod.toCircle_intCast, CircleMethod.stdExp_def]
    congr 1; push_cast; ring
  · rw [ite_eq_right hm]
    simp [MulChar.map_nonunit _ (by rwa [ZMod.isUnit_iff_coprime] : ¬ IsUnit (m : ZMod q))]

private lemma abelPiece_mul_eq {q : ℕ} [NeZero q] (d : q.divisors) (a : ℤ)
    {N : ℝ} (hN : 0 < N) (β : ℝ) (m : ℕ) :
    (if q / Nat.gcd ((q / d.1) * m) q = d.1 then
        (Real.exp (-(((q / d.1) * m : ℕ) : ℝ) / N) : ℂ) * ((μ ((q / d.1) * m) : ℂ) ^ 2) *
          CircleMethod.stdExp (((a : ℝ) / q + β) * ((q / d.1) * m : ℕ)) else 0) =
      (μ (q / d.1) : ℂ) ^ 2 * (μ m : ℂ) ^ 2 *
        (if m.Coprime q then CircleMethod.stdExp ((a : ℝ) * (m : ℝ) / (d.1 : ℝ)) else 0) *
        Complex.exp (-(m : ℂ) *
          (((q / d.1 : ℕ) : ℂ) * ((1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ)))) := by
  have hdq : d.1 ∣ q := (Nat.mem_divisors.mp d.2).1
  have hd_pos : 0 < d.1 := Nat.pos_of_mem_divisors d.2
  set g : ℕ := q / d.1
  have hg_pos : 0 < g := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hdq) hd_pos
  have hgd : g * d.1 = q := Nat.div_mul_cancel hdq
  have hdiv_eq : q / Nat.gcd (g * m) q = d.1 / Nat.gcd m d.1 := by
    conv_lhs => rw [← hgd]; rw [Nat.gcd_mul_left, Nat.mul_div_mul_left d.1 _ hg_pos]
  by_cases hmq : m.Coprime q
  · obtain ⟨hmg, hmd⟩ := Nat.coprime_mul_iff_right.mp (hgd ▸ hmq)
    rw [ite_eq_left (by rw [hdiv_eq, hmd, Nat.div_one]), ite_eq_left hmq,
      ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmg.symm, Int.cast_mul,
      mul_pow]
    have hphase : ((a : ℝ) / q + β) * ((g * m : ℕ) : ℝ) =
        (a : ℝ) * (m : ℝ) / (d.1 : ℝ) + β * (g : ℝ) * (m : ℝ) := by
      rw [show (q : ℝ) = (g : ℝ) * (d.1 : ℝ) by exact_mod_cast hgd.symm, Nat.cast_mul]
      field_simp [Nat.cast_ne_zero.mpr hg_pos.ne', Nat.cast_ne_zero.mpr hd_pos.ne']
    rw [hphase, CircleMethod.stdExp_add, CircleMethod.stdExp_def (β * (g : ℝ) * (m : ℝ)),
      Complex.ofReal_exp]
    have hexp : Complex.exp ((-((g * m : ℕ) : ℝ) / N : ℝ) : ℂ) *
        Complex.exp (2 * (Real.pi : ℂ) * I * ((β * (g : ℝ) * (m : ℝ) : ℝ) : ℂ)) =
        Complex.exp (-(m : ℂ) * ((g : ℂ) * ((1 / (N : ℂ)) - 2 * Real.pi * I * (β : ℂ)))) := by
      rw [← Complex.exp_add]; congr 1; push_cast
      field_simp [Complex.ofReal_ne_zero.mpr hN.ne']; ring
    linear_combination ((μ g : ℂ) ^ 2 * (μ m : ℂ) ^ 2 *
      CircleMethod.stdExp ((a : ℝ) * (m : ℝ) / (d.1 : ℝ))) * hexp
  · rw [ite_eq_right hmq, mul_zero, zero_mul]
    by_cases hmd : m.Coprime d.1
    · have hmg : ¬ m.Coprime g := fun hg ↦ hmq (hgd ▸ Nat.coprime_mul_iff_right.mpr ⟨hg, hmd⟩)
      obtain ⟨p, hp, hpm, hpg⟩ := Nat.Prime.not_coprime_iff_dvd.mp hmg
      have hnsq : ¬ Squarefree (g * m) := fun hs ↦
        hp.ne_one (Nat.isUnit_iff.mp (hs p (mul_dvd_mul hpg hpm)))
      simp [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq]
    · have := Nat.gcd_pos_of_pos_right m hd_pos; have : m.gcd d.1 ≠ 1 := hmd
      rw [ite_eq_right (by rw [hdiv_eq]; exact (Nat.div_lt_self hd_pos (by omega)).ne)]

/-- Shifted Cahen–Mellin character representation for the Farey-arc discrepancy at coprime $a / q$
for $0 < \delta < \frac{1}{4}$ under `GeneralizedRiemannHypothesis`. -/
theorem abelSqfreeExpSum_sub_approx_eq_sum_shiftedCharIntegral
    (hGRH : GeneralizedRiemannHypothesis) {q : ℕ} [NeZero q] {a : ℤ} (ha : IsCoprime a (q : ℤ))
    {N : ℝ} (hN : 0 < N) (β : ℝ) {δ : ℝ} (hδ0 : 0 < δ) (hδ4 : δ < 1 / 4) :
    abelSqfreeExpSum ((a : ℝ) / q + β) N -
        ((6 / Real.pi ^ 2 : ℝ) : ℂ) * (bpMultG q : ℂ) *
          ((1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ))⁻¹ =
      ∑ d ∈ q.divisors.attach,
        (((μ (q / d.1) : ℝ) ^ 2 / (d.1.totient : ℝ) : ℝ) : ℂ) *
          ∑ ψ : DirichletCharacter ℂ d.1,
            ψ (a : ZMod d.1) * gaussSum ψ⁻¹ ZMod.stdAddChar *
              shiftedCharIntegral d ψ (1 / 4 + δ) N β := by
  classical
  set α : ℝ := (a : ℝ) / q + β
  set w : ℂ := (1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ)
  let term (n : ℕ) : ℂ :=
    (Real.exp (-(n : ℝ) / N) : ℂ) * (μ n : ℂ) ^ 2 * CircleMethod.stdExp (α * n)
  let piece (d : q.divisors) (n : ℕ) : ℂ := if q / n.gcd q = d.1 then term n else 0
  have hpiece_sum : ∀ d ∈ q.divisors.attach, Summable (piece d) := fun d _ ↦
    (summable_abelSqfreeExpSum_term α hN).norm.of_norm_bounded (f := piece d) fun n ↦ by
      dsimp [piece]; split_ifs; exacts [le_rfl, by rw [norm_zero]; exact norm_nonneg _]
  have hpart : ∀ n : ℕ, term n = ∑ d ∈ q.divisors.attach, piece d n := fun n ↦ by
    let d₀ : q.divisors := ⟨q / n.gcd q,
      Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.gcd_dvd_right n q), NeZero.ne q⟩⟩
    simp_rw [show ∀ d : q.divisors, piece d n = if d = d₀ then term n else 0 from fun d ↦ by
      simp [piece, d₀, Subtype.ext_iff, eq_comm (a := q / n.gcd q)]]
    rw [Finset.sum_ite_eq' q.divisors.attach d₀ (fun _ ↦ term n)]; simp
  have hab_split : abelSqfreeExpSum α N = ∑ d ∈ q.divisors.attach, ∑' n : ℕ, piece d n := by
    rw [abelSqfreeExpSum_def, ite_eq_left hN]; change (∑' n : ℕ, term n) = _
    simp_rw [hpart]; exact Summable.tsum_finsetSum hpiece_sum
  set E_prod : ℂ := ((∏ p ∈ q.primeFactors, ((p : ℝ) / ((p : ℝ) + 1) : ℝ) : ℝ) : ℂ)
  have hd_eval : ∀ d : q.divisors, (∑' n : ℕ, piece d n) =
      (((μ (q / d.1) : ℝ) ^ 2 / ((q / d.1 : ℕ) : ℝ) *
        ((μ d.1 : ℝ) / (d.1.totient : ℝ)) : ℝ) : ℂ) * ((6 / Real.pi ^ 2 : ℝ) : ℂ) * E_prod * w⁻¹ +
      (((μ (q / d.1) : ℝ) ^ 2 / (d.1.totient : ℝ) : ℝ) : ℂ) * ∑ ψ : DirichletCharacter ℂ d.1,
        ψ (a : ZMod d.1) * gaussSum ψ⁻¹ ZMod.stdAddChar *
          shiftedCharIntegral d ψ (1 / 4 + δ) N β := fun d ↦ by
    have hdq : d.1 ∣ q := (Nat.mem_divisors.mp d.2).1
    have hd_pos : 0 < d.1 := Nat.pos_of_mem_divisors d.2
    set g : ℕ := q / d.1
    have hg_pos : 0 < g := Nat.div_pos (Nat.le_of_dvd (NeZero.pos q) hdq) hd_pos
    have hgd : g * d.1 = q := Nat.div_mul_cancel hdq
    have hsupp : Function.support (piece d) ⊆ Set.range (fun m : ℕ ↦ g * m) := fun n hn ↦ by
      have hdiv : q / n.gcd q = d.1 := by
        by_contra hne; exact Function.mem_support.mp hn (by dsimp [piece]; rw [ite_eq_right hne])
      have hgcd_eq : n.gcd q = g := mul_right_cancel₀ hd_pos.ne'
        ((hdiv ▸ Nat.mul_div_cancel' (Nat.gcd_dvd_right n q)).trans hgd.symm)
      obtain ⟨m, hm⟩ := hgcd_eq ▸ Nat.gcd_dvd_left n q; exact ⟨m, hm.symm⟩
    rw [← (mul_right_injective₀ hg_pos.ne').tsum_eq hsupp]
    set z_d : ℂ := (g : ℂ) * w
    have hz_re : 0 < z_d.re := re_div_sub_two_pi_mul_I_pos d hN β
    have hsum_m : ∀ ψ : DirichletCharacter ℂ d.1, Summable fun m : ℕ ↦ (μ m : ℂ) ^ 2 *
        (DirichletCharacter.changeLevel hdq ψ) m * Complex.exp (-(m : ℂ) * z_d) := fun ψ ↦ by
      refine (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hz_re))).of_norm_bounded fun m ↦ ?_
      have hmu : ‖(μ m : ℂ)‖ ≤ 1 := by
        simpa using (Int.cast_le (R := ℝ)).mpr (ArithmeticFunction.abs_moebius_le_one (n := m))
      have h1 : ‖(μ m : ℂ)‖ ^ 2 * ‖(DirichletCharacter.changeLevel hdq ψ) m‖ ≤ 1 :=
        (mul_le_mul (by nlinarith [norm_nonneg (μ m : ℂ)])
          ((DirichletCharacter.changeLevel hdq ψ).norm_le_one m) (norm_nonneg _)
          zero_le_one).trans (by norm_num)
      have hre_m : (-(m : ℂ) * z_d).re = -(m : ℝ) * z_d.re := by simp [← Complex.ofReal_natCast]
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp, hre_m,
        show Real.exp (-z_d.re) ^ m = Real.exp (-(m : ℝ) * z_d.re) by
          rw [← Real.exp_nat_mul]; congr 1; ring]
      exact mul_le_of_le_one_left (Real.exp_pos _).le h1
    have hpt : ∀ m : ℕ, piece d (g * m) = (((μ g : ℝ) ^ 2 / (d.1.totient : ℝ) : ℝ) : ℂ) *
        ∑ ψ : DirichletCharacter ℂ d.1, (ψ (a : ZMod d.1) * gaussSum ψ⁻¹ ZMod.stdAddChar) *
          ((μ m : ℂ) ^ 2 * (DirichletCharacter.changeLevel hdq ψ) m *
            Complex.exp (-(m : ℂ) * z_d)) := fun m ↦ by
      dsimp only [piece, term, α]
      rw [abelPiece_mul_eq d a hN β m, ite_coprime_stdExp_eq_sum_dirichlet d ha m,
        show (((μ g : ℝ) ^ 2 / (d.1.totient : ℝ) : ℝ) : ℂ) =
          (μ g : ℂ) ^ 2 * ((d.1.totient : ℝ) : ℂ)⁻¹ by push_cast; ring,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun ψ _ ↦ by dsimp [g, z_d]; ring
    simp_rw [hpt]
    rw [tsum_mul_left, Summable.tsum_finsetSum (fun ψ _ ↦ (hsum_m ψ).mul_left _)]
    have hψ_shift : ∀ ψ : DirichletCharacter ℂ d.1,
        (∑' m : ℕ, (ψ (a : ZMod d.1) * gaussSum ψ⁻¹ ZMod.stdAddChar) *
            ((μ m : ℂ) ^ 2 * (DirichletCharacter.changeLevel hdq ψ) m *
              Complex.exp (-(m : ℂ) * z_d))) =
          (if ψ = 1 then (μ d.1 : ℂ) * (z_d⁻¹ * ((6 / Real.pi ^ 2 : ℝ) : ℂ) * E_prod) else 0) +
          ψ (a : ZMod d.1) * gaussSum ψ⁻¹ ZMod.stdAddChar *
            shiftedCharIntegral d ψ (1 / 4 + δ) N β := fun ψ ↦ by
      have hint : (2 * Real.pi : ℂ)⁻¹ * (∫ t : ℝ,
          abelContourIntegrand (DirichletCharacter.changeLevel hdq ψ) z_d
            (((1 / 4 + δ : ℝ) : ℂ) + (t : ℂ) * I)) =
          shiftedCharIntegral d ψ (1 / 4 + δ) N β := by
        rw [shiftedCharIntegral_def]; congr 1
        refine integral_congr_ae (Eventually.of_forall fun t ↦ abelContourIntegrand_eq_div _ _ ?_)
        intro h; have := congrArg Complex.re h; simp at this; linarith
      rw [tsum_mul_left, tsum_moebius_sq_mul_changeLevel_cexp_eq hGRH d ψ hz_re hδ0 hδ4,
        hint, mul_add]
      congr 1; by_cases hψ1 : ψ = 1
      · subst hψ1
        simp only [DirichletCharacter.eq_one_iff_conductor_eq_one.mp rfl, ↓reduceIte,
          MulChar.one_apply (isUnit_zmod_of_isCoprime_dvd hdq ha), one_mul, inv_one,
          DirichletCharacter.gaussSum_one_stdAddChar]
        dsimp only [E_prod]; push_cast; rfl
      · simp [hψ1, mt DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hψ1]
    simp_rw [hψ_shift]; rw [Finset.sum_add_distrib, mul_add]; congr 1
    simp only [Finset.sum_ite_eq' Finset.univ (1 : DirichletCharacter ℂ d.1), Finset.mem_univ,
      ↓reduceIte, show z_d⁻¹ = ((g : ℂ))⁻¹ * w⁻¹ by dsimp [z_d]; rw [mul_inv]]
    push_cast; ring
  simp_rw [hd_eval] at hab_split; rw [Finset.sum_add_distrib] at hab_split
  let rTerm : ℕ → ℝ := fun g ↦ ((μ g : ℝ) ^ 2 / (g : ℝ)) *
    ((μ (q / g) : ℝ) / ((q / g).totient : ℝ)) * ∏ p ∈ q.primeFactors, (p : ℝ) / ((p : ℝ) + 1)
  have hres_sum : (∑ d ∈ q.divisors.attach,
        (((μ (q / d.1) : ℝ) ^ 2 / ((q / d.1 : ℕ) : ℝ) *
          ((μ d.1 : ℝ) / (d.1.totient : ℝ)) : ℝ) : ℂ) *
            ((6 / Real.pi ^ 2 : ℝ) : ℂ) * E_prod * w⁻¹) =
      ((6 / Real.pi ^ 2 : ℝ) : ℂ) * (bpMultG q : ℂ) * w⁻¹ := by
    have hbij : ∑ d ∈ q.divisors, rTerm (q / d) = ∑ g ∈ q.divisors, rTerm g :=
      Finset.sum_bij (fun d _ ↦ q / d)
        (fun _ hd ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hd).1,
          NeZero.ne q⟩)
        (fun d₁ hd₁ d₂ hd₂ h ↦ by
          simpa [Nat.div_div_self (Nat.mem_divisors.mp hd₁).1 (NeZero.ne q),
            Nat.div_div_self (Nat.mem_divisors.mp hd₂).1 (NeZero.ne q)] using congrArg (q / ·) h)
        (fun g hg ↦ ⟨q / g, Nat.mem_divisors.mpr
          ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp hg).1, NeZero.ne q⟩,
          Nat.div_div_self (Nat.mem_divisors.mp hg).1 (NeZero.ne q)⟩)
        (fun _ _ ↦ rfl)
    rw [Finset.sum_attach q.divisors (fun x ↦
      (((μ (q / x) : ℝ) ^ 2 / ((q / x : ℕ) : ℝ) * ((μ x : ℝ) / (x.totient : ℝ)) : ℝ) : ℂ) *
        ((6 / Real.pi ^ 2 : ℝ) : ℂ) * E_prod * w⁻¹),
      ← sum_divisors_moebius_sq_mul_moebius_div_totient_mul_prod_primeFactors q]
    change _ = ((6 / Real.pi ^ 2 : ℝ) : ℂ) * (((∑ g ∈ q.divisors, rTerm g) : ℝ) : ℂ) * w⁻¹
    rw [← hbij]; dsimp only [E_prod, rTerm]; push_cast; rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d hd ↦ by
      rw [Nat.div_div_self (Nat.mem_divisors.mp hd).1 (NeZero.ne q)]; ring
  rw [hres_sum] at hab_split
  linear_combination hab_split

end FareyCharacterFormula

end Papers.arxiv_2609_03961
