module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaétan Leclerc, Mostafa Sabri, Tuomas
   Sahlsten, "Arbitrarily Fast Quantum Dispersion in Long-Range Crystals", arXiv:2608.27326,
   https://arxiv.org/abs/2608.27326v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.HadamardLacunary
public import Mathlib.Analysis.Analytic.Basic
public import Papers.arxiv_2608_27326.C1AlphaVanDerCorput
public import Papers.arxiv_2608_27326.CrystalFloquet
public import Papers.arxiv_2608_27326.FixedLacunarityDolgopyat
public import Papers.arxiv_2608_27326.LargeLacunarityDolgopyat
public import Papers.arxiv_2608_27326.MonotoneSobolevObstructions
public import TauCeti.Analysis.Bochner.CharFun.Inversion

import PaperLib.Analysis.Fourier.LacunaryLevelSet
import PaperLib.Analysis.Fourier.MeasureFourierDecay
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Headline Theorems, Local Time, and Spectral/Transport Properties

Formalization of the headline theorems and Section 1.4 spectral/transport results of
Leclerc–Sabri–Sahlsten, *Arbitrarily Fast Quantum Dispersion in Long-Range Crystals*, under
standard Lean axioms:

- `weierstrassFun_nonconstant`: non-constancy of `weierstrassFun φ μ lam` for non-constant `φ`.
- `main_part1`, `main_theorem`: Theorem 1.2 (`thm:main`), combining the non-analytic fixed-`λ`
  Dolgopyat regime (`main_part1_of_not_analytic`) with the analytic regime
  (`poly_oscIntegral_of_periodic_analytic`) for part (1), and large-`λ` decay (`main_part2`).
- `main_crystal_arbitrarily_fast_dispersion`: Theorem 1.1 (`thm:maincrystal`), arbitrarily fast
  polynomial dispersion `‖e^{-it H_w}‖_{ℓ¹ → ℓ∞} ≲_N |t|^{-N}` for Weierstrass crystals
  `w_{±λ^j} = 2^{-j}`.
- `localTime_exists_contDiff`, `localTime_cos_weierstrass`, `localTime_sin_weierstrass`:
  Corollary 1.3 (`cor:localtime`), existence and `C^k` smoothness of the occupation density
  (local time) of `W_{μ,λ}` for large `λ`.
- `theorem_1_6`: Theorem 1.6 combining lacunary and analytic/locally-finite dispersion.
- `weierstrassCrystal_purePointSubspace_eq_bot`,
  `weierstrassCrystal_purelyAC_of_lam_mul_lt_one`,
  `weierstrassCrystal_purelyAC_of_large_lacunarity`,
  `weierstrassCrystal_inW12_iff`: Section 1.4 (`sec:transpec`) spectral and transport results.
-/

public section
noncomputable section

open MeasureTheory Filter Set Topology
open scoped ENNReal

namespace Papers.arxiv_2608_27326

private lemma norm_integral_exp_I_mul_ofReal_le_one (f : ℝ → ℝ) :
    ‖∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I * (f θ : ℂ))‖ ≤ 1 := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ)) fun θ _ ↦
    ?_).trans_eq (by simp)
  rw [Complex.norm_exp_I_mul_ofReal]

private lemma bddAbove_fourier_exp_I (f : ℝ → ℝ) :
    BddAbove (Set.range fun m : ℤ ↦ ‖∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) *
        Complex.exp (Complex.I * (f θ : ℂ))‖) := by
  refine ⟨1, ?_⟩; rintro _ ⟨m, rfl⟩
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ)) fun θ _ ↦
    ?_).trans_eq (by simp)
  rw [norm_mul,
    show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (θ : ℂ) =
      Complex.I * ((2 * Real.pi * (m : ℝ) * θ : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_exp_I_mul_ofReal]

/-! ### 1. Theorem 1.2 (`thm:main`): Unconditional $C^\alpha$ van der Corput lemma -/

/-- For a continuous `1`-periodic non-constant profile `φ` and `0 < μ < 1`, `λ ≥ 2`, the
Weierstrass function `W_{μ,λ}^{(φ)}` is non-constant on `ℝ`. -/
theorem weierstrassFun_nonconstant {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ_per : Function.Periodic φ 1) (hφ_nc : ∃ x y : ℝ, φ x ≠ φ y)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) {lam : ℕ} (hlam : 2 ≤ lam) :
    ∃ x y : ℝ, weierstrassFun φ μ lam x ≠ weierstrassFun φ μ lam y := by
  by_contra hconst
  push Not at hconst
  obtain ⟨x, y, hxy⟩ := hφ_nc
  have hauto_x := weierstrassFun_autosimilar hφ_cont hφ_per
    (by rw [abs_of_pos hμ0]; exact hμ1) lam x
  have hauto_y := weierstrassFun_autosimilar hφ_cont hφ_per
    (by rw [abs_of_pos hμ0]; exact hμ1) lam y
  have h1 : weierstrassFun φ μ lam x = weierstrassFun φ μ lam y := hconst x y
  have h2 : weierstrassFun φ μ lam ((lam : ℝ) * x) = weierstrassFun φ μ lam ((lam : ℝ) * y) :=
    hconst _ _
  have hlam2 : 2 ≤ lam := hlam
  rw [h1, h2] at hauto_x
  exact hxy (by linarith)

/-- **Theorem 1.2(1) (`thm:main` part 1, `CCrystals.tex:129-137`)**: unconditional uniform
polynomial Fourier decay of `W_{μ,λ}^{(φ)}` for every `0 < μ < 1` and integer `λ ≥ 2`,
regardless of whether `W_{μ,λ}^{(φ)}` is real-analytic or not. -/
theorem main_part1 {φ : ℝ → ℝ} (hφ_anal : AnalyticOnNhd ℝ φ Set.univ)
    (hφ_per : Function.Periodic φ 1) (hφ_nc : ∃ x y : ℝ, φ x ≠ φ y)
    {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1) {lam : ℕ} (hlam : 2 ≤ lam) :
    ∃ β > (0 : ℝ), ∃ C > (0 : ℝ), ∀ t : ℝ, 1 ≤ |t| →
      ⨆ m : ℤ, ‖∫ θ in (0 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) *
          Complex.exp (Complex.I * (t * weierstrassFun φ μ lam θ : ℂ))‖ ≤ C * |t| ^ (-β) := by
  by_cases hW_anal : AnalyticOnNhd ℝ (weierstrassFun φ μ lam) Set.univ
  · have hW_per := weierstrassFun_periodic hφ_per μ lam
    have hW_nc := weierstrassFun_nonconstant hφ_anal.continuous hφ_per hφ_nc hμ0 hμ1 hlam
    obtain ⟨C, hC0, σ, hσ0, hosc⟩ := poly_oscIntegral_of_periodic_analytic hW_anal hW_per hW_nc
    refine ⟨σ, hσ0, max (C * (2 * Real.pi) ^ σ) ((2 * Real.pi) ^ σ), by positivity,
      fun t ht ↦ ciSup_le fun m ↦ ?_⟩
    by_cases hbig : 2 * Real.pi ≤ |t|
    · have hξ1 : 1 ≤ |t / (2 * Real.pi)| := by
        rw [abs_div, abs_of_pos Real.two_pi_pos, one_le_div Real.two_pi_pos]; exact hbig
      have hbdd : BddAbove (Set.range fun r : ℝ ↦ ‖∫ θ in (0 : ℝ)..1,
          Complex.exp (2 * Real.pi * Complex.I *
            (((t / (2 * Real.pi)) * weierstrassFun φ μ lam θ - r * θ : ℝ) : ℂ))‖) := by
        refine ⟨1, ?_⟩; rintro _ ⟨r, rfl⟩
        have hrew : (∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I *
            (((t / (2 * Real.pi)) * weierstrassFun φ μ lam θ - r * θ : ℝ) : ℂ))) =
            ∫ θ in (0 : ℝ)..1, Complex.exp (Complex.I *
              ((2 * Real.pi * ((t / (2 * Real.pi)) *
                weierstrassFun φ μ lam θ - r * θ) : ℝ) : ℂ)) := by
          refine intervalIntegral.integral_congr fun θ _ ↦ congrArg Complex.exp ?_
          push_cast; ring
        dsimp only; rw [hrew]; exact norm_integral_exp_I_mul_ofReal_le_one _
      have heq : (∫ θ in (0 : ℝ)..1,
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * (t * weierstrassFun φ μ lam θ : ℂ))) =
          ∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I *
            (((t / (2 * Real.pi)) * weierstrassFun φ μ lam θ - (-(m : ℝ)) * θ : ℝ) : ℂ)) := by
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [← Complex.exp_add]; congr 1
        have hpi : (2 * (Real.pi : ℂ)) ≠ 0 :=
          mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
        push_cast; field_simp [hpi]; ring
      calc ‖∫ θ in (0 : ℝ)..1,
              Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) *
                Complex.exp (Complex.I * (t * weierstrassFun φ μ lam θ : ℂ))‖
          = ‖∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I *
              (((t / (2 * Real.pi)) * weierstrassFun φ μ lam θ - (-(m : ℝ)) * θ : ℝ) : ℂ))‖ :=
            by rw [heq]
        _ ≤ ⨆ r : ℝ, ‖∫ θ in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I *
              (((t / (2 * Real.pi)) * weierstrassFun φ μ lam θ - r * θ : ℝ) : ℂ))‖ :=
            le_ciSup hbdd (-(m : ℝ))
        _ ≤ C * |t / (2 * Real.pi)| ^ (-σ) := hosc (t / (2 * Real.pi)) hξ1
        _ = C * (2 * Real.pi) ^ σ * |t| ^ (-σ) := by
            rw [abs_div, abs_of_pos Real.two_pi_pos,
              Real.div_rpow (abs_nonneg t) Real.two_pi_pos.le,
              Real.rpow_neg Real.two_pi_pos.le, div_inv_eq_mul]; ring
        _ ≤ max (C * (2 * Real.pi) ^ σ) ((2 * Real.pi) ^ σ) * |t| ^ (-σ) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg (abs_nonneg t) _)
    · push Not at hbig
      have hnorm1 : ‖∫ θ in (0 : ℝ)..1,
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * (t * weierstrassFun φ μ lam θ : ℂ))‖ ≤ 1 := by
        refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ)) fun θ _ ↦
          ?_).trans_eq (by simp)
        rw [norm_mul,
          show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) * (θ : ℂ) =
            Complex.I * ((2 * Real.pi * (m : ℝ) * θ : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_exp_I_mul_ofReal, one_mul, ← Complex.ofReal_mul,
          Complex.norm_exp_I_mul_ofReal]
      have h1 : 1 ≤ (2 * Real.pi) ^ σ * |t| ^ (-σ) := by
        rw [Real.rpow_neg (abs_nonneg t), ← div_eq_mul_inv,
          one_le_div (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) σ)]
        exact Real.rpow_le_rpow (abs_nonneg t) hbig.le hσ0.le
      exact hnorm1.trans (h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
        (Real.rpow_nonneg (abs_nonneg t) _)))
  · exact main_part1_of_not_analytic hφ_anal hφ_per hμ0 hμ1 hlam hW_anal

/-- **Theorem 1.2 (`thm:main`, `CCrystals.tex:126-149`)**: full two-part $C^\alpha$ van der Corput
lemma for Weierstrass phases `W_{μ,λ}^{(φ)}`. -/
theorem main_theorem {φ : ℝ → ℝ} (hφ_anal : AnalyticOnNhd ℝ φ Set.univ)
    (hφ_per : Function.Periodic φ 1) (hφ_nc : ∃ x y : ℝ, φ x ≠ φ y) :
    (∀ {μ : ℝ}, 0 < μ → μ < 1 → ∀ {lam : ℕ}, 2 ≤ lam →
      ∃ β > (0 : ℝ), ∃ C > (0 : ℝ), ∀ t : ℝ, 1 ≤ |t| →
        ⨆ m : ℤ, ‖∫ θ in (0 : ℝ)..1,
          Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * (t * weierstrassFun φ μ lam θ : ℂ))‖ ≤ C * |t| ^ (-β)) ∧
    (∃ c > (0 : ℝ), ∀ {μ : ℝ}, 0 < μ → μ < 1 →
      ∃ lam_star ≥ (2 : ℝ), ∀ {lam : ℕ}, lam_star ≤ (lam : ℝ) →
        ∃ C > (0 : ℝ), ∀ t : ℝ, 1 ≤ |t| →
          ⨆ m : ℤ, ‖∫ θ in (0 : ℝ)..1,
            Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) *
              Complex.exp (Complex.I * (t * weierstrassFun φ μ lam θ : ℂ))‖ ≤
            C * |t| ^ (-(c * (Real.log (lam : ℝ) / |Real.log μ|)))) :=
  ⟨@fun _μ hμ0 hμ1 _lam hlam ↦ main_part1 hφ_anal hφ_per hφ_nc hμ0 hμ1 hlam,
    main_part2 hφ_anal hφ_per hφ_nc⟩

/-! ### 2. Theorem 1.1 (`thm:maincrystal`): Arbitrarily fast polynomial dispersion -/

private lemma cos_profile_analytic :
    AnalyticOnNhd ℝ (fun θ : ℝ ↦ 2 * Real.cos (2 * Real.pi * θ)) Set.univ := by
  intro θ _
  exact analyticAt_const.mul ((Real.analyticAt_cos).comp (analyticAt_const.mul analyticAt_id))

private lemma cos_profile_periodic :
    Function.Periodic (fun θ : ℝ ↦ 2 * Real.cos (2 * Real.pi * θ)) 1 := by
  intro θ; simp [mul_add, Real.cos_add_two_pi]

private lemma cos_profile_nonconst :
    ∃ x y : ℝ, 2 * Real.cos (2 * Real.pi * x) ≠ 2 * Real.cos (2 * Real.pi * y) :=
  ⟨0, 1 / 2, by
    rw [mul_zero, Real.cos_zero, show (2 : ℝ) * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
    norm_num⟩

/-- **Theorem 1.1 (`thm:maincrystal`, `CCrystals.tex:74-80`)**: for every `N : ℕ`, there exists
`λ_N ≥ 2` such that for every integer `λ ≥ λ_N`, the Weierstrass crystal `H_w` with weights
`w(±λ^j) = 2^{-j}` (`j ≥ 0`) exhibits polynomial dispersion `‖e^{-it H_w}‖_{ℓ¹ → ℓ∞} ≤ C |t|^{-N}`
for all `|t| ≥ 1`. -/
theorem main_crystal_arbitrarily_fast_dispersion (N : ℕ) :
    ∃ lam_N : ℕ, 2 ≤ lam_N ∧ ∀ (lam : ℕ) (hlam : 2 ≤ lam), lam_N ≤ lam →
      ∃ C > (0 : ℝ), ∀ t : ℝ, 1 ≤ |t| →
        ‖expOpL1ToLinfty
          (weierstrassCrystalWeights (1 / 2) (by norm_num) (by norm_num) lam hlam) t‖ ≤
          C * |t| ^ (-(N : ℝ)) := by
  obtain ⟨c, hc, hpart2⟩ :=
    main_part2 cos_profile_analytic cos_profile_periodic cos_profile_nonconst
  obtain ⟨lam_star, _hlam_star_ge2, hbd⟩ := hpart2 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  let thresh : ℝ := max lam_star (Real.exp ((N : ℝ) * |Real.log (1 / 2 : ℝ)| / c))
  refine ⟨max 2 (Nat.ceil thresh), le_max_left _ _, fun lam hlam hlam_ge ↦ ?_⟩
  have hceil : thresh ≤ (lam : ℝ) :=
    (Nat.le_ceil thresh).trans (Nat.cast_le.mpr ((le_max_right 2 (Nat.ceil thresh)).trans hlam_ge))
  have hlam_star_le : lam_star ≤ (lam : ℝ) := (le_max_left _ _).trans hceil
  have hexp_le : Real.exp ((N : ℝ) * |Real.log (1 / 2 : ℝ)| / c) ≤ (lam : ℝ) :=
    (le_max_right _ _).trans hceil
  obtain ⟨C, hC0, hosc⟩ := hbd hlam_star_le
  have hlog_pos : 0 < |Real.log (1 / 2 : ℝ)| :=
    abs_pos.mpr (Real.log_neg (by norm_num) (by norm_num)).ne
  have hN_le_exp : (N : ℝ) ≤ c * (Real.log (lam : ℝ) / |Real.log (1 / 2 : ℝ)|) := by
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp, div_le_iff₀ hc, ← le_div_iff₀ hlog_pos] at hlog
    calc (N : ℝ) ≤ Real.log (lam : ℝ) * c / |Real.log (1 / 2 : ℝ)| := hlog
      _ = c * (Real.log (lam : ℝ) / |Real.log (1 / 2 : ℝ)|) := by ring
  refine ⟨C, hC0, fun t ht ↦ ?_⟩
  rw [opNorm_expOpL1ToLinfty_eq_iSup_pos]
  have heq_osc : (⨆ m : ℤ, ‖∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) *
          (floquetFun (weierstrassCrystalWeights (1 / 2) (by norm_num) (by norm_num) lam hlam) θ :
            ℂ))‖) =
      (⨆ m : ℤ, ‖∫ θ in (0 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) *
          Complex.exp (Complex.I * ((t : ℂ) *
            (weierstrassFun (fun θ ↦ 2 * Real.cos (2 * Real.pi * θ)) (1 / 2) lam θ : ℂ)))‖) := by
    refine iSup_congr fun m ↦ congrArg norm <| intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [floquetFun_weierstrassCrystalWeights, mul_assoc (Complex.I)]
  rw [heq_osc]
  exact (hosc t ht).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg hN_le_exp)) hC0.le)

/-! ### 3. Corollary 1.3 (`cor:localtime`): $C^k$ local time of Weierstrass functions -/

/-- **Corollary 1.3 (`cor:localtime`, `CCrystals.tex:158-160`)**: for any non-constant
real-analytic `1`-periodic profile `φ`, there exists `c > 0` (independent of `μ`) such that for
every `0 < μ < 1`, there exists `λ_* ≥ 2` such that for every `k : ℕ` and integer
`λ ≥ max λ_* (exp ((k + 1) |ln μ| / c))`, the occupation measure `(W_{μ,λ})_* dθ` on `[0, 1]` is
absolutely continuous with respect to Lebesgue measure with a `C^k` occupation density
(local time). -/
theorem localTime_exists_contDiff {φ : ℝ → ℝ} (hφ_anal : AnalyticOnNhd ℝ φ Set.univ)
    (hφ_per : Function.Periodic φ 1) (hφ_nc : ∃ x y : ℝ, φ x ≠ φ y) :
    ∃ c > (0 : ℝ), ∀ {μ : ℝ}, 0 < μ → μ < 1 →
      ∃ lam_star ≥ (2 : ℝ), ∀ (k : ℕ) {lam : ℕ}, 2 ≤ lam →
        max lam_star (Real.exp (((k : ℝ) + 1) * |Real.log μ| / c)) ≤ (lam : ℝ) →
        let ν : Measure ℝ :=
          (volume.restrict (Set.Icc (0 : ℝ) 1)).map (weierstrassFun φ μ lam)
        ContDiff ℝ k ν.charFunDensity ∧
          ν = volume.withDensity (fun x ↦ ENNReal.ofReal (ν.charFunDensity x)) ∧
          ν ≪ volume := by
  obtain ⟨c, hc, hstrict⟩ := main_part2_strict hφ_anal hφ_per hφ_nc
  refine ⟨c, hc, fun {μ} hμ0 hμ1 ↦ ?_⟩
  obtain ⟨lam_star, hlam_star, hbd⟩ := hstrict hμ0 hμ1
  refine ⟨lam_star, hlam_star, fun k {lam} _ hlam_ge ↦ ?_⟩
  have hlam_star_le : lam_star ≤ (lam : ℝ) := (le_max_left _ _).trans hlam_ge
  have hexp_le : Real.exp (((k : ℝ) + 1) * |Real.log μ| / c) ≤ (lam : ℝ) :=
    (le_max_right _ _).trans hlam_ge
  obtain ⟨C, _hC0, β, hβ_strict, hosc⟩ := hbd hlam_star_le
  have hlog_pos : 0 < |Real.log μ| := abs_pos.mpr (Real.log_neg hμ0 hμ1).ne
  have hk_lt_β : (k : ℝ) + 1 < β := by
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rw [Real.log_exp, div_le_iff₀ hc, ← le_div_iff₀ hlog_pos] at hlog
    have hle : (k : ℝ) + 1 ≤ c * (Real.log (lam : ℝ) / |Real.log μ|) := by
      calc (k : ℝ) + 1 ≤ Real.log (lam : ℝ) * c / |Real.log μ| := hlog
        _ = c * (Real.log (lam : ℝ) / |Real.log μ|) := by ring
    exact hle.trans_lt hβ_strict
  have hW_cont : Continuous (weierstrassFun φ μ lam) :=
    weierstrassFun_continuous hφ_anal.continuous hφ_per (by rw [abs_of_pos hμ0]; exact hμ1) lam
  have : IsFiniteMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  refine MeasureTheory.Measure.eq_withDensity_contDiff_map_of_rpow_decay
    (ν := volume.restrict (Set.Icc (0 : ℝ) 1)) hW_cont.aemeasurable hk_lt_β
    (C := C) (T := 1) fun t ht ↦ ?_
  have hbdd : BddAbove (Set.range fun m : ℤ ↦ ‖∫ θ in (0 : ℝ)..1,
      Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) *
        Complex.exp (Complex.I * (t * weierstrassFun φ μ lam θ : ℂ))‖) := by
    simpa only [Complex.ofReal_mul] using
      bddAbove_fourier_exp_I (fun θ ↦ t * weierstrassFun φ μ lam θ)
  have hm0 := (le_ciSup hbdd (0 : ℤ)).trans (hosc t ht)
  have heq : (∫ θ : ℝ, Complex.exp (Complex.I * (t : ℂ) * (weierstrassFun φ μ lam θ : ℂ))
      ∂volume.restrict (Set.Icc (0 : ℝ) 1)) =
      ∫ θ in (0 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I * ((0 : ℤ) : ℂ) * (θ : ℂ)) *
          Complex.exp (Complex.I * (t * weierstrassFun φ μ lam θ : ℂ)) := by
    rw [intervalIntegral.integral_of_le zero_le_one, MeasureTheory.integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    simp [mul_assoc]
  rwa [heq]

/-- Classical cosine Weierstrass specialization of Corollary 1.3 (`cor:localtime`). -/
theorem localTime_cos_weierstrass :
    ∃ c > (0 : ℝ), ∀ {μ : ℝ}, 0 < μ → μ < 1 →
      ∃ lam_star ≥ (2 : ℝ), ∀ (k : ℕ) {lam : ℕ}, 2 ≤ lam →
        max lam_star (Real.exp (((k : ℝ) + 1) * |Real.log μ| / c)) ≤ (lam : ℝ) →
        let ν : Measure ℝ := (volume.restrict (Set.Icc (0 : ℝ) 1)).map
          (weierstrassFun (fun θ ↦ Real.cos (2 * Real.pi * θ)) μ lam)
        ContDiff ℝ k ν.charFunDensity ∧
          ν = volume.withDensity (fun x ↦ ENNReal.ofReal (ν.charFunDensity x)) ∧
          ν ≪ volume :=
  localTime_exists_contDiff (φ := fun θ ↦ Real.cos (2 * Real.pi * θ))
    (fun _ _ ↦ Real.analyticAt_cos.comp (analyticAt_const.mul analyticAt_id))
    (fun θ ↦ by dsimp only; rw [mul_add, mul_one, Real.cos_add_two_pi])
    ⟨0, 1 / 2, by
      rw [mul_zero, Real.cos_zero, show (2 : ℝ) * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
      norm_num⟩

/-- Classical sine Weierstrass specialization of Corollary 1.3 (`cor:localtime`). -/
theorem localTime_sin_weierstrass :
    ∃ c > (0 : ℝ), ∀ {μ : ℝ}, 0 < μ → μ < 1 →
      ∃ lam_star ≥ (2 : ℝ), ∀ (k : ℕ) {lam : ℕ}, 2 ≤ lam →
        max lam_star (Real.exp (((k : ℝ) + 1) * |Real.log μ| / c)) ≤ (lam : ℝ) →
        let ν : Measure ℝ := (volume.restrict (Set.Icc (0 : ℝ) 1)).map
          (weierstrassFun (fun θ ↦ Real.sin (2 * Real.pi * θ)) μ lam)
        ContDiff ℝ k ν.charFunDensity ∧
          ν = volume.withDensity (fun x ↦ ENNReal.ofReal (ν.charFunDensity x)) ∧
          ν ≪ volume :=
  localTime_exists_contDiff (φ := fun θ ↦ Real.sin (2 * Real.pi * θ))
    (fun _ _ ↦ Real.analyticAt_sin.comp (analyticAt_const.mul analyticAt_id))
    (fun θ ↦ by dsimp only; rw [mul_add, mul_one, Real.sin_add_two_pi])
    ⟨0, 1 / 4, by
      rw [mul_zero, Real.sin_zero, show (2 : ℝ) * Real.pi * (1 / 4) = Real.pi / 2 by ring,
        Real.sin_pi_div_two]
      norm_num⟩

/-! ### 4. Theorem 1.6 (`thm:1.6`): Lacunary, locally finite, and exponentially decaying crystals -/

/-- **Theorem 1.6 (`thm:1.6`, `CCrystals.tex:185-187`)**:
(i) Every non-trivial Hadamard-lacunary crystal with `∑_j μ_j λ_j < ∞` is dispersive.
(ii) Every non-constant locally finite crystal and every non-constant exponentially decaying
crystal exhibits polynomial dispersion `|t|^{-β}` for some `β ∈ (0, 1/2]`. -/
theorem theorem_1_6 :
    (∀ {q : ℝ} {n : ℕ → ℕ} (hn : AddCircle.IsHadamardLacunary q n)
      (μ : ℕ → ℝ) (hμ0 : ∀ j, 0 ≤ μ j) (hnc : ∃ j, 0 < μ j)
      (hsum : Summable (fun j ↦ μ j * (n j : ℝ))),
      let hμ_sum : Summable μ := hsum.of_nonneg_of_le hμ0 fun j ↦
        le_mul_of_one_le_right (hμ0 j) (by exact_mod_cast hn.one_le j)
      Tendsto (fun t : ℝ ↦
        ‖expOpL1ToLinfty (lacunaryCrystalWeights n hn.strictMono hn.one_le_zero μ hμ0 hμ_sum)
          t‖) (cocompact ℝ) (𝓝 0)) ∧
    (∀ W : CrystalWeights, W.IsLocallyFinite → W.IsNonConstant →
      ∃ C > (0 : ℝ), ∃ β ∈ Set.Ioc (0 : ℝ) (1 / 2),
        ∀ t : ℝ, 1 ≤ |t| → ‖expOpL1ToLinfty W t‖ ≤ C * |t| ^ (-β)) ∧
    (∀ W : CrystalWeights, W.HasExpDecay → W.IsNonConstant →
      ∃ C > (0 : ℝ), ∃ β ∈ Set.Ioc (0 : ℝ) (1 / 2),
        ∀ t : ℝ, 1 ≤ |t| → ‖expOpL1ToLinfty W t‖ ≤ C * |t| ^ (-β)) := by
  refine ⟨fun hn μ hμ0 hnc hsum ↦ lacunaryCrystal_dispersive hn μ hμ0 hnc hsum, ?_, ?_⟩
  · intro W hlf hnc
    obtain ⟨C, hC, σ, hσ, hbd⟩ := poly_dispersion_of_locallyFinite W hlf hnc
    refine ⟨C, hC, min σ (1 / 2), ⟨lt_min hσ (by norm_num), min_le_right _ _⟩, fun t ht ↦ ?_⟩
    exact (hbd t ht).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg (min_le_left _ _))) hC.le)
  · intro W hexp hnc
    obtain ⟨C, hC, σ, hσ, hbd⟩ := poly_dispersion_of_hasExpDecay W hexp hnc
    refine ⟨C, hC, min σ (1 / 2), ⟨lt_min hσ (by norm_num), min_le_right _ _⟩, fun t ht ↦ ?_⟩
    exact (hbd t ht).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le ht (neg_le_neg (min_le_left _ _))) hC.le)

/-! ### 5. Section 1.4 (`sec:transpec`): Spectrum and transport of Weierstrass crystals -/

/-- **Section 1.4 (`sec:transpec`, `CCrystals.tex:194-195`)**: every Weierstrass crystal
(`0 < μ < 1`, `λ ≥ 2`) has no point spectrum (`purePointSubspace = ⊥`). -/
theorem weierstrassCrystal_purePointSubspace_eq_bot {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {lam : ℕ} (hlam : 2 ≤ lam) :
    ((crystalOp (weierstrassCrystalWeights μ hμ0.le hμ1 lam hlam)).realSpectralPVM
      (isSelfAdjoint_crystalOp _)).purePointSubspace = ⊥ := by
  let W := weierstrassCrystalWeights μ hμ0.le hμ1 lam hlam
  refine purePointSubspace_eq_bot_of_spectralMeasure_null W fun y ↦ ?_
  rw [spectralMeasure_eq_map,
    Measure.map_apply (floquetFun_continuous W).measurable (measurableSet_singleton y),
    Measure.restrict_apply ((floquetFun_continuous W).measurable (measurableSet_singleton y))]
  have hpre : (floquetFun W) ⁻¹' {y} ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 ∩ {θ : ℝ |
      (∑' j : ℕ, μ ^ j * Real.cos (2 * Real.pi * ((lam ^ j : ℕ) : ℝ) * θ)) = y / 2} := by
    ext θ; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
      Set.mem_ofPred_eq, and_comm]
    refine and_congr_right fun _ ↦ ?_
    rw [floquetFun_weierstrassCrystalWeights, weierstrassFun_apply]
    have hmul2 : ∑' j : ℕ, μ ^ j * (2 * Real.cos (2 * Real.pi * (((lam ^ j : ℕ) : ℝ) * θ))) =
        2 * ∑' j : ℕ, μ ^ j * Real.cos (2 * Real.pi * ((lam ^ j : ℕ) : ℝ) * θ) := by
      rw [← tsum_mul_left]
      exact tsum_congr fun j ↦ by
        rw [mul_left_comm (μ ^ j), ← mul_assoc (2 * Real.pi)]
    rw [hmul2]
    constructor <;> intro h <;> linarith
  rw [hpre]
  exact AddCircle.volume_levelSet_geometric_cos_eq_zero lam hlam μ hμ0.ne'
    (by rw [abs_of_pos hμ0]; exact hμ1) (y / 2)

/-- **Section 1.4 (`sec:transpec`, `CCrystals.tex:196`)**: when `0 < μ` and `λ μ < 1`, the
Floquet function of the Weierstrass crystal is `C¹` with a lacunary derivative that vanishes on
a null set, so the spectrum of `H_w` is purely absolutely continuous. -/
theorem weierstrassCrystal_purelyAC_of_lam_mul_lt_one {μ : ℝ} (hμ0 : 0 < μ)
    {lam : ℕ} (hlam : 2 ≤ lam) (hlm : (lam : ℝ) * μ < 1) :
    let W := weierstrassCrystalWeights μ hμ0.le (by
      have : (1 : ℝ) ≤ lam := by exact_mod_cast (by omega : 1 ≤ lam)
      nlinarith) lam hlam
    spectralMeasure W ≪ volume ∧
      ((crystalOp W).realSpectralPVM (isSelfAdjoint_crystalOp W)).IsPurelyAbsolutelyContinuousOn
        Set.univ := by
  have hμ1 : μ < 1 := by
    have : (1 : ℝ) ≤ lam := by exact_mod_cast (by omega : 1 ≤ lam)
    nlinarith
  intro W
  let h := floquetFun W
  let g : ℕ → ℝ → ℝ := fun j θ ↦ 2 * μ ^ j * Real.cos (2 * Real.pi * ((lam ^ j : ℕ) : ℝ) * θ)
  let g' : ℕ → ℝ → ℝ := fun j θ ↦
    -(4 * Real.pi * (μ * (lam : ℝ)) ^ j) * Real.sin (2 * Real.pi * ((lam ^ j : ℕ) : ℝ) * θ)
  let u : ℕ → ℝ := fun j ↦ 4 * Real.pi * (μ * (lam : ℝ)) ^ j
  have hmul_nn : 0 ≤ μ * (lam : ℝ) := mul_nonneg hμ0.le (Nat.cast_nonneg _)
  have hmul_lt : μ * (lam : ℝ) < 1 := by linarith
  have hu : Summable u := (summable_geometric_of_lt_one hmul_nn hmul_lt).mul_left (4 * Real.pi)
  have hfloq_eq : h = fun θ ↦ ∑' j : ℕ, g j θ := by
    funext θ; dsimp only [h, W, g]
    rw [floquetFun_weierstrassCrystalWeights, weierstrassFun_apply]
    exact tsum_congr fun j ↦ by
      rw [show 2 * Real.pi * (((lam ^ j : ℕ) : ℝ) * θ) =
        2 * Real.pi * ((lam ^ j : ℕ) : ℝ) * θ by ring]
      ring
  have hg_deriv (j : ℕ) (θ : ℝ) : HasDerivAt (g j) (g' j θ) θ := by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.pi * ((lam ^ j : ℕ) : ℝ) * x)
        (2 * Real.pi * ((lam ^ j : ℕ) : ℝ)) θ := by
      simpa using (hasDerivAt_id θ).const_mul (2 * Real.pi * ((lam ^ j : ℕ) : ℝ))
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.cos (2 * Real.pi * ((lam ^ j : ℕ) : ℝ) * x))
        (-Real.sin (2 * Real.pi * ((lam ^ j : ℕ) : ℝ) * θ) *
          (2 * Real.pi * ((lam ^ j : ℕ) : ℝ))) θ := h1.cos
    convert h2.const_mul (2 * μ ^ j) using 1
    dsimp only [g']; push_cast; rw [mul_pow]; ring
  have hg'_cont (j : ℕ) : Continuous (g' j) := by dsimp only [g']; fun_prop
  have hg_bound (j : ℕ) (θ : ℝ) : ‖g' j θ‖ ≤ u j := by
    dsimp only [g', u]
    rw [Real.norm_eq_abs, abs_mul, abs_neg,
      abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hmul_nn j))]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
  have hg_sum0 : Summable (fun j ↦ g j 0) := by
    dsimp only [g]; simp only [mul_zero, Real.cos_zero, mul_one]
    exact (summable_geometric_of_lt_one hμ0.le hμ1).mul_left 2
  have hderiv_eq : ∀ θ : ℝ, HasDerivAt h (∑' j : ℕ, g' j θ) θ := fun θ ↦ by
    rw [hfloq_eq]
    exact hasDerivAt_tsum hu (fun j x ↦ hg_deriv j x) hg_bound hg_sum0 θ
  have hcont_deriv : Continuous (deriv h) := by
    have heq : deriv h = fun θ ↦ ∑' j : ℕ, g' j θ := funext fun θ ↦ (hderiv_eq θ).deriv
    rw [heq]
    exact continuous_tsum hg'_cont hu fun j θ ↦ hg_bound j θ
  have hnull_zero : volume (Set.Icc (0 : ℝ) 1 ∩ {θ : ℝ | deriv h θ = 0}) = 0 := by
    have ha : Summable (fun _ : ℕ ↦ |(0 : ℝ)|) := by simp
    have hb : Summable (fun j : ℕ ↦ |-(4 * Real.pi * (μ * (lam : ℝ)) ^ j)|) :=
      hu.congr fun j ↦ by
        dsimp only [u]; rw [abs_neg,
          abs_of_nonneg (mul_nonneg (by positivity) (pow_nonneg hmul_nn j))]
    have hnc : ∃ j : ℕ, (0 : ℝ) ≠ 0 ∨ -(4 * Real.pi * (μ * (lam : ℝ)) ^ j) ≠ 0 :=
      ⟨0, Or.inr (by simp [Real.pi_ne_zero])⟩
    have hzero := AddCircle.volume_levelSet_eq_zero_of_isHadamardLacunary
      (AddCircle.isHadamardLacunary_pow hlam) 0 (fun _ ↦ 0)
      (fun j ↦ -(4 * Real.pi * (μ * (lam : ℝ)) ^ j)) ha hb hnc 0
    convert hzero using 2
    ext θ; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, zero_add, zero_mul]
    refine and_congr_right fun _ ↦ ?_
    rw [(hderiv_eq θ).deriv]
  have hac : spectralMeasure W ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun E _ hE ↦ ?_
    let E₁ : Set ℝ := toMeasurable volume E
    have hE₁_meas : MeasurableSet E₁ := measurableSet_toMeasurable volume E
    have hE₁_vol : volume E₁ = 0 := (measure_toMeasurable E).trans hE
    refine bot_unique ((measure_mono (subset_toMeasurable volume E)).trans_eq ?_)
    rw [spectralMeasure_eq_map, Measure.map_apply (floquetFun_continuous W).measurable hE₁_meas,
      Measure.restrict_apply ((floquetFun_continuous W).measurable hE₁_meas)]
    let Q : Set (ℚ × ℚ) := {pq | (pq.1 : ℝ) < pq.2 ∧
      ((∀ x ∈ Set.Icc (pq.1 : ℝ) pq.2, 0 < deriv h x) ∨
        (∀ x ∈ Set.Icc (pq.1 : ℝ) pq.2, deriv h x < 0))}
    have hcov : h ⁻¹' E₁ ∩ Set.Icc (0 : ℝ) 1 ⊆
        (Set.Icc (0 : ℝ) 1 ∩ {θ : ℝ | deriv h θ = 0}) ∪
          ⋃ pq ∈ Q, Set.Icc (pq.1 : ℝ) pq.2 ∩ h ⁻¹' E₁ := by
      rintro θ ⟨hθE, hθ01⟩
      by_cases hd0 : deriv h θ = 0
      · exact Or.inl ⟨hθ01, hd0⟩
      · refine Or.inr ?_
        have hd_nhds := hcont_deriv.continuousAt (x := θ)
        have hsign : ∀ᶠ x in 𝓝 θ,
            (0 < deriv h θ → 0 < deriv h x) ∧ (deriv h θ < 0 → deriv h x < 0) := by
          rcases lt_or_gt_of_ne hd0 with hn | hp
          · filter_upwards [hd_nhds.preimage_mem_nhds (Iio_mem_nhds hn)] with x hx
            exact ⟨fun hp' ↦ absurd hp' (not_lt.mpr hn.le), fun _ ↦ hx⟩
          · filter_upwards [hd_nhds.preimage_mem_nhds (Ioi_mem_nhds hp)] with x hx
            exact ⟨fun _ ↦ hx, fun hn' ↦ absurd hn' (not_lt.mpr hp.le)⟩
        obtain ⟨a, b, hab, hsub_ab⟩ := hsign.exists_Ioo_subset
        obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn hab.1
        obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hab.2
        have hIcc_ab : Set.Icc (p : ℝ) q ⊆ Set.Ioo a b := fun x hx ↦
          ⟨hp1.trans_le hx.1, hx.2.trans_lt hq2⟩
        have hpq_Q : (p, q) ∈ Q := by
          refine ⟨hp2.trans hq1, ?_⟩
          rcases lt_or_gt_of_ne hd0 with hn | hp
          · exact Or.inr fun x hx ↦ (hsub_ab (hIcc_ab hx)).2 hn
          · exact Or.inl fun x hx ↦ (hsub_ab (hIcc_ab hx)).1 hp
        exact Set.mem_biUnion hpq_Q ⟨⟨hp2.le, hq1.le⟩, hθE⟩
    have hnull_pq : ∀ pq ∈ Q, volume (Set.Icc (pq.1 : ℝ) pq.2 ∩ h ⁻¹' E₁) = 0 := by
      rintro ⟨p, q⟩ ⟨_, hsign⟩
      let s := Set.Icc (p : ℝ) q ∩ h ⁻¹' E₁
      have hs_meas : MeasurableSet s :=
        measurableSet_Icc.inter ((floquetFun_continuous W).measurable hE₁_meas)
      have hs_im : volume (h '' s) = 0 :=
        bot_unique <| (measure_mono (Set.image_subset_iff.mpr fun _ (hx : _ ∈ s) ↦ hx.2)).trans_eq
          hE₁_vol
      have hdiff_s : ∀ x ∈ s, HasDerivWithinAt h (deriv h x) s x := fun x _ ↦
        ((hderiv_eq x).deriv ▸ hderiv_eq x).hasDerivWithinAt
      have hdiff_Icc : DifferentiableOn ℝ h (interior (Set.Icc (p : ℝ) q)) :=
        fun x _ ↦ (hderiv_eq x).differentiableAt.differentiableWithinAt
      rcases hsign with hpos | hneg
      · have hmono : MonotoneOn h s :=
          (monotoneOn_of_deriv_nonneg (convex_Icc _ _) (floquetFun_continuous W).continuousOn
            hdiff_Icc fun x hx ↦ (hpos x (interior_subset hx)).le).mono Set.inter_subset_left
        have hlint :=
          MeasureTheory.lintegral_deriv_eq_volume_image_of_monotoneOn hs_meas hdiff_s hmono
        rw [hs_im, lintegral_eq_zero_iff' (by fun_prop :
          Measurable fun x ↦ ENNReal.ofReal (deriv h x)).aemeasurable] at hlint
        rw [← Measure.restrict_apply_self volume s]
        exact bot_unique <| (measure_mono fun x (hx : x ∈ s) ↦
          (ENNReal.ofReal_pos.mpr (hpos x hx.1)).ne').trans_eq (ae_iff.mp hlint)
      · have hanti : AntitoneOn h s :=
          (antitoneOn_of_deriv_nonpos (convex_Icc _ _) (floquetFun_continuous W).continuousOn
            hdiff_Icc fun x hx ↦ (hneg x (interior_subset hx)).le).mono Set.inter_subset_left
        have hlint :=
          MeasureTheory.lintegral_deriv_eq_volume_image_of_antitoneOn hs_meas hdiff_s hanti
        rw [hs_im, lintegral_eq_zero_iff' (by fun_prop :
          Measurable fun x ↦ ENNReal.ofReal (-deriv h x)).aemeasurable] at hlint
        rw [← Measure.restrict_apply_self volume s]
        exact bot_unique <| (measure_mono fun x (hx : x ∈ s) ↦
          (ENNReal.ofReal_pos.mpr (neg_pos.mpr (hneg x hx.1))).ne').trans_eq (ae_iff.mp hlint)
    exact bot_unique <| (measure_mono hcov).trans_eq (by
      rw [measure_union_null hnull_zero
        ((measure_biUnion_null_iff (Set.to_countable Q)).mpr hnull_pq)]; rfl)
  exact ⟨hac, isPurelyAbsolutelyContinuousOn_of_spectralMeasure_ac W MeasurableSet.univ (by
    simpa using hac)⟩

/-- **Section 1.4 (`sec:transpec`, `CCrystals.tex:197`)**: for `0 < μ < 1`, once `λ` is large
enough that the Dolgopyat exponent exceeds `1`, the spectral measure of `weierstrassCrystalWeights`
is absolutely continuous (`spectralMeasure W ≪ volume`) and the spectrum is purely absolutely
continuous. -/
theorem weierstrassCrystal_purelyAC_of_large_lacunarity :
    ∃ c > (0 : ℝ), ∀ {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1),
      ∃ lam_star ≥ (2 : ℝ), ∀ {lam : ℕ} (hlam : 2 ≤ lam), lam_star ≤ (lam : ℝ) →
        ∀ {ε : ℝ}, 0 < ε → 1 ≤ (lam : ℝ) * μ ^ ((1 + ε) / c) →
        let W := weierstrassCrystalWeights μ hμ0.le hμ1 lam hlam
        spectralMeasure W ≪ volume ∧
          ((crystalOp W).realSpectralPVM
            (isSelfAdjoint_crystalOp W)).IsPurelyAbsolutelyContinuousOn Set.univ := by
  obtain ⟨c, hc, hpart2⟩ :=
    main_part2 cos_profile_analytic cos_profile_periodic cos_profile_nonconst
  refine ⟨c, hc, fun {μ} hμ0 hμ1 ↦ ?_⟩
  obtain ⟨lam_star, hlam_star, hbd⟩ := hpart2 hμ0 hμ1
  refine ⟨lam_star, hlam_star, fun {lam} hlam hlam_ge {ε} hε hreg ↦ ?_⟩
  intro W
  obtain ⟨C, _hC0, hosc⟩ := hbd hlam_ge
  have hlogμ_neg : Real.log μ < 0 := Real.log_neg hμ0 hμ1
  have hβ_gt1 : 1 < c * (Real.log (lam : ℝ) / |Real.log μ|) := by
    have hlam0 : (0 : ℝ) < lam := by exact_mod_cast (by omega : 0 < lam)
    have hpow_pos : 0 < μ ^ ((1 + ε) / c) := Real.rpow_pos_of_pos hμ0 _
    have hlog_ge : 0 ≤ Real.log (lam : ℝ) + ((1 + ε) / c) * Real.log μ := by
      have h1 := Real.log_le_log (by positivity) hreg
      rw [Real.log_one, Real.log_mul hlam0.ne' hpow_pos.ne', Real.log_rpow hμ0] at h1
      exact h1
    rw [abs_of_neg hlogμ_neg]
    have hneg : 0 < -Real.log μ := neg_pos.mpr hlogμ_neg
    have hsub : (1 + ε) * (-Real.log μ) ≤ Real.log (lam : ℝ) * c := by
      have h2 := mul_le_mul_of_nonneg_right hlog_ge hc.le
      rw [zero_mul, add_mul, mul_right_comm ((1 + ε) / c), div_mul_cancel₀ _ hc.ne'] at h2
      linarith
    have hmul : 1 + ε ≤ c * (Real.log (lam : ℝ) / (-Real.log μ)) := by
      rw [← mul_div_assoc, le_div_iff₀ hneg]
      linarith
    linarith
  have : IsProbabilityMeasure (spectralMeasure W) := isProbabilityMeasure_spectralMeasure W
  have hac : spectralMeasure W ≪ volume := by
    refine MeasureTheory.Measure.absolutelyContinuous_of_charFun_rpow_decay hβ_gt1
      (C := C) (T := 1) fun t ht ↦ ?_
    have hcf := charFun_spectralMeasure_neg W (-t); rw [neg_neg] at hcf
    rw [hcf, schrodingerEvolution_matrix_entry]
    have hbdd : BddAbove (Set.range fun m : ℤ ↦ ‖∫ θ in (0 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (θ : ℂ)) *
          Complex.exp (Complex.I * ((t : ℂ) *
            (weierstrassFun (fun θ ↦ 2 * Real.cos (2 * Real.pi * θ)) μ lam θ : ℂ)))‖) := by
      simpa only [Complex.ofReal_mul] using bddAbove_fourier_exp_I
        (fun θ ↦ t * weierstrassFun (fun θ ↦ 2 * Real.cos (2 * Real.pi * θ)) μ lam θ)
    have h0 := (le_ciSup hbdd (0 : ℤ)).trans (hosc t ht)
    have heq : (∫ θ in (0 : ℝ)..1,
        Complex.exp (2 * Real.pi * Complex.I * (((0 : ℤ) - (0 : ℤ) : ℤ) : ℂ) * (θ : ℂ)) *
          Complex.exp (-(Complex.I * ((-t : ℝ) : ℂ) * (floquetFun W θ : ℂ)))) =
        (∫ θ in (0 : ℝ)..1,
          Complex.exp (2 * Real.pi * Complex.I * ((0 : ℤ) : ℂ) * (θ : ℂ)) *
            Complex.exp (Complex.I * ((t : ℂ) * (weierstrassFun
              (fun θ ↦ 2 * Real.cos (2 * Real.pi * θ)) μ lam θ : ℂ)))) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      rw [floquetFun_weierstrassCrystalWeights, sub_self, Complex.ofReal_neg, mul_neg, neg_mul,
        neg_neg, mul_assoc Complex.I]
    rw [heq]; exact h0
  exact ⟨hac, isPurelyAbsolutelyContinuousOn_of_spectralMeasure_ac W MeasurableSet.univ (by
    simpa using hac)⟩

/-- **Section 1.4 (`sec:transpec`, `CCrystals.tex:204-208`)**: for `0 < μ < 1` and `λ ≥ 2`, the
Floquet function of the Weierstrass crystal belongs to `W^{1,2}(𝕋)` if and only if `λ μ < 1`. -/
theorem weierstrassCrystal_inW12_iff {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    {lam : ℕ} (hlam : 2 ≤ lam) :
    (weierstrassCrystalWeights μ hμ0.le hμ1 lam hlam).InW12 ↔ (lam : ℝ) * μ < 1 := by
  classical
  let W := weierstrassCrystalWeights μ hμ0.le hμ1 lam hlam
  rw [CrystalWeights.inW12_iff]
  let f : ℕ → ℤ := fun j ↦ (lam ^ j : ℤ)
  let g : ℕ → ℤ := fun j ↦ -(lam ^ j : ℤ)
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    have hij' : lam ^ i = lam ^ j := Int.ofNat.inj hij
    exact (strictMono_nat_of_lt_succ fun k ↦ by
      have : 0 < lam ^ k := Nat.pow_pos (by omega)
      rw [pow_succ]; nlinarith).injective hij'
  have hg_inj : Function.Injective g := fun i j hij ↦ hf_inj (neg_inj.mp hij)
  have hsupp : ∀ k : ℤ, k ∉ Set.range f ∪ Set.range g → ((k : ℝ) * W.w k) ^ 2 = 0 := by
    intro k hk
    have hnot : k.natAbs ∉ Set.range (fun j : ℕ ↦ lam ^ j) := by
      rintro ⟨j, hj⟩
      dsimp only at hj
      apply hk
      rcases Int.natAbs_eq k with h | h
      · exact Or.inl ⟨j, by dsimp [f]; rw [h]; exact_mod_cast hj⟩
      · exact Or.inr ⟨j, by
          dsimp [g]; rw [h]
          exact congrArg Neg.neg (by exact_mod_cast hj : ((lam ^ j : ℕ) : ℤ) = (k.natAbs : ℤ))⟩
    rw [weierstrassCrystalWeights_apply_of_notMem _ _ _ _ _ hnot, mul_zero, zero_pow two_ne_zero]
  have hterm_f (j : ℕ) : ((f j : ℝ) * W.w (f j)) ^ 2 = ((lam : ℝ) * μ) ^ (2 * j) := by
    dsimp only [f, W]
    rw [weierstrassCrystalWeights_apply_pow, Int.cast_pow, Int.cast_natCast, mul_pow,
      ← pow_mul, ← pow_mul, mul_pow]
    ring
  have hterm_g (j : ℕ) : ((g j : ℝ) * W.w (g j)) ^ 2 = ((lam : ℝ) * μ) ^ (2 * j) := by
    dsimp only [g, W]
    rw [weierstrassCrystalWeights_apply_neg_pow, Int.cast_neg, Int.cast_pow, Int.cast_natCast,
      neg_mul, neg_sq, mul_pow, ← pow_mul, ← pow_mul, mul_pow]
    ring
  have hgeom_iff : Summable (fun j : ℕ ↦ ((lam : ℝ) * μ) ^ (2 * j)) ↔ (lam : ℝ) * μ < 1 := by
    have hsq : ∀ j : ℕ, ((lam : ℝ) * μ) ^ (2 * j) = (((lam : ℝ) * μ) ^ 2) ^ j := fun j ↦ by
      rw [← pow_mul, mul_comm 2 j]
    simp_rw [hsq]
    rw [summable_geometric_iff_norm_lt_one, Real.norm_of_nonneg (sq_nonneg _),
      sq_lt_one_iff_abs_lt_one, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hμ0.le)]
  constructor
  · intro hsum
    have hsub := (hsum.comp_injective hf_inj).congr fun j ↦ hterm_f j
    exact hgeom_iff.mp hsub
  · intro hlt
    have hs1 : Summable (fun j : ℕ ↦ ((f j : ℝ) * W.w (f j)) ^ 2) := by
      simp_rw [hterm_f]; exact hgeom_iff.mpr hlt
    have hs2 : Summable (fun j : ℕ ↦ ((g j : ℝ) * W.w (g j)) ^ 2) := by
      simp_rw [hterm_g]; exact hgeom_iff.mpr hlt
    let Fpos : ℤ → ℝ := Function.extend f (fun j ↦ ((f j : ℝ) * W.w (f j)) ^ 2) (fun _ ↦ 0)
    let Fneg : ℤ → ℝ := Function.extend g (fun j ↦ ((g j : ℝ) * W.w (g j)) ^ 2) (fun _ ↦ 0)
    have hFp : Summable Fpos := (hf_inj.summable_iff (f := Fpos) fun k hk ↦
      Function.extend_apply' _ _ k hk).mp
      (hs1.congr fun j ↦ (hf_inj.extend_apply (fun j ↦ ((f j : ℝ) * W.w (f j)) ^ 2)
        (fun _ ↦ 0) j).symm)
    have hFn : Summable Fneg := (hg_inj.summable_iff (f := Fneg) fun k hk ↦
      Function.extend_apply' _ _ k hk).mp
      (hs2.congr fun j ↦ (hg_inj.extend_apply (fun j ↦ ((g j : ℝ) * W.w (g j)) ^ 2)
        (fun _ ↦ 0) j).symm)
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hFp.add hFn)
    dsimp only [Fpos, Fneg]
    have hFp_nn : 0 ≤ Function.extend f (fun j ↦ ((f j : ℝ) * W.w (f j)) ^ 2) (fun _ ↦ 0) k := by
      by_cases hkf : k ∈ Set.range f
      · obtain ⟨j, rfl⟩ := hkf; rw [hf_inj.extend_apply]; exact sq_nonneg _
      · rw [Function.extend_apply' _ _ k hkf]
    have hFn_nn : 0 ≤ Function.extend g (fun j ↦ ((g j : ℝ) * W.w (g j)) ^ 2) (fun _ ↦ 0) k := by
      by_cases hkg : k ∈ Set.range g
      · obtain ⟨j, rfl⟩ := hkg; rw [hg_inj.extend_apply]; exact sq_nonneg _
      · rw [Function.extend_apply' _ _ k hkg]
    by_cases hkf : k ∈ Set.range f
    · obtain ⟨j, rfl⟩ := hkf
      rw [hf_inj.extend_apply]
      linarith [hFn_nn]
    · by_cases hkg : k ∈ Set.range g
      · obtain ⟨j, rfl⟩ := hkg
        rw [hg_inj.extend_apply]
        linarith [hFp_nn]
      · rw [hsupp k (fun hk ↦ hk.elim hkf hkg)]
        exact add_nonneg hFp_nn hFn_nn

end Papers.arxiv_2608_27326

