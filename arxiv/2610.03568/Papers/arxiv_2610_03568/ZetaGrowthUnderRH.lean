module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Manzur, Waleed Noor, "A Hardy-space
   operator acting on $\zeta$-zeros", arXiv:2610.03568, https://arxiv.org/abs/2610.03568v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import TauCeti.NumberTheory.LFunctions.Zeros.Completion.RiemannZeta.Basic

import PaperLib.Analysis.Complex.KelloggWarschawski.BoundaryLift
import PaperLib.Analysis.Complex.ThreeCircles
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Vertical
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.RosserZetaLog
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBlaschke
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaGrowthBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaPartialFraction
import PaperLib.NumberTheory.RiemannHypothesis.Generalized
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Conditional Growth and Ratio Bounds for $\zeta(s)$ and $1/\zeta(s)$ under RH

This module establishes the classical Littlewood–Lindelöf bounds on $\zeta(s)$ and $1/\zeta(s)$ in
the half-plane $\mathrm{Re}\,s > 1/2$ assuming `RiemannHypothesis`, together with the uniform
critical-line ratio bound $\|\zeta(1/2 + i y) / \zeta(1/2 + \delta + i y)\| \ll (|y| + 2)^{1/16}$
($0 < \delta \le 1/8$), used in `NymanBeurlingDensity.lean` for Noor's forward density theorem:

* `invZeta` and `exists_norm_invZeta_le`: polynomial bound on $1/\zeta(s)$ via
  Borel–Carathéodory;
* `exists_norm_invZeta_subpoly`: sub-polynomial bound
  $\ll_\delta (|\mathrm{Im}\,z| + 6)^{1/16}$ on $1/\zeta(z)$ for $\mathrm{Re}\,z \ge 1/2 + \delta$
  via Hadamard's Three-Circles Theorem applied to $\log \zeta$;
* `norm_zetaEntireCompletion_le_of_riemannHypothesis` and
  `exists_norm_riemannZeta_div_shift_le_of_riemannHypothesis`: monotonicity of $|\xi(\sigma + i y)|$
  for $\sigma \ge 1/2$ under RH and the resulting uniform critical-line ratio bound.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2610_03568

/-- Totalized reciprocal of the Riemann zeta function (`0` at the pole `z = 1`). -/
def invZeta (z : ℂ) : ℂ := if z = 1 then 0 else (riemannZeta z)⁻¹

/-- Value of `invZeta` at the pole `z = 1`. -/
@[simp]
theorem invZeta_one : invZeta 1 = 0 := by simp [invZeta]

/-- Outside the pole `z = 1`, `invZeta z` equals `(riemannZeta z)⁻¹`. -/
@[simp]
theorem invZeta_of_ne_one {z : ℂ} (hz : z ≠ 1) : invZeta z = (riemannZeta z)⁻¹ := by
  simp [invZeta, hz]

private lemma invZeta_eq_sub_div_riemannZeta₁ (hRH : RiemannHypothesis) {z : ℂ}
    (hz : 1 / 2 < z.re) : invZeta z = (z - 1) / riemannZeta₁ z := by
  rcases eq_or_ne z 1 with rfl | hz1
  · simp [invZeta]
  · have h1 : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1]; field_simp [sub_ne_zero.mpr hz1]
    simp only [invZeta, hz1, ↓reduceIte, h1]
    field_simp [sub_ne_zero.mpr hz1, riemannZeta_ne_zero_of_half_lt_re hRH hz hz1]

/-- `invZeta` is complex-differentiable on `{z : ℂ | 1 / 2 < z.re}` under `RiemannHypothesis`. -/
theorem differentiableOn_invZeta (hRH : RiemannHypothesis) :
    DifferentiableOn ℂ invZeta {z : ℂ | 1 / 2 < z.re} := by
  refine ((differentiable_id.sub (differentiable_const 1)).differentiableOn.div
    differentiable_riemannZeta₁.differentiableOn fun z hz ↦ ?_).congr
      (fun z hz ↦ invZeta_eq_sub_div_riemannZeta₁ hRH hz)
  rcases eq_or_ne z 1 with rfl | hz1
  · simp [riemannZeta₁_one]
  · have h1 : riemannZeta₁ z = (z - 1) * riemannZeta z := by
      rw [riemannZeta_eq_inv_sub_mul hz1]; field_simp [sub_ne_zero.mpr hz1]
    rw [h1]; exact mul_ne_zero (sub_ne_zero.mpr hz1) (riemannZeta_ne_zero_of_half_lt_re hRH hz hz1)

/-- Polynomial bound for `invZeta` on $1/2 + \delta/2 \le \mathrm{Re}\,z \le 3$ under RH. -/
theorem exists_norm_invZeta_le (hRH : RiemannHypothesis) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 / 2 + δ / 2 ≤ z.re → z.re ≤ 3 →
      ‖invZeta z‖ ≤ C * (|z.im| + 5) ^ ⌈12 / δ⌉₊ := by
  have hcomp : IsCompact (closedBall (2 : ℂ) 4 ∩ {z : ℂ | 1 / 2 + δ / 2 ≤ z.re}) :=
    (isCompact_closedBall (2 : ℂ) 4).inter_right
      (isClosed_le continuous_const Complex.continuous_re)
  obtain ⟨C₀, hC₀⟩ := hcomp.exists_bound_of_continuousOn
    ((differentiableOn_invZeta hRH).continuousOn.mono fun z hz ↦ by
      have : 1 / 2 + δ / 2 ≤ z.re := hz.2; change 1 / 2 < z.re; linarith)
  let K : ℕ := ⌈12 / δ⌉₊
  let C : ℝ := max 1 (max C₀ (3 * (6 : ℝ) ^ K))
  refine ⟨C, by positivity, fun z hz1 hz2 ↦ ?_⟩
  by_cases him2 : |z.im| ≤ 2
  · have hmem : z ∈ closedBall (2 : ℂ) 4 ∩ {z : ℂ | 1 / 2 + δ / 2 ≤ z.re} := by
      refine ⟨?_, hz1⟩; rw [mem_closedBall, Complex.dist_eq]
      have hre2 : |z.re - 2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc ‖z - 2‖ ≤ |(z - 2).re| + |(z - 2).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = |z.re - 2| + |z.im| := by simp
        _ ≤ 4 := by linarith
    calc ‖invZeta z‖ ≤ C₀ := hC₀ z hmem
      _ ≤ C := le_max_of_le_right (le_max_left _ _)
      _ ≤ C * (|z.im| + 5) ^ K :=
            le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith [abs_nonneg z.im]))
  push Not at him2
  let t : ℝ := z.im
  let w₀ : ℂ := (2 : ℂ) + (t : ℂ) * I
  let R : ℝ := 3 / 2 - δ / 4
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hR_le : R ≤ 3 / 2 := by dsimp [R]; linarith
  let φ : ℂ → ℂ := fun ζ ↦ w₀ + (R : ℂ) * ζ
  let Φ : ℂ → ℂ := fun ζ ↦ riemannZeta (φ ζ)
  have hφ_mem : ∀ ζ ∈ closedBall (0 : ℂ) 1, 1 / 2 + δ / 4 ≤ (φ ζ).re ∧ φ ζ ≠ 1 := by
    intro ζ hζ; rw [mem_closedBall, dist_zero_right] at hζ
    have hRζ : ‖(R : ℂ) * ζ‖ ≤ R := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]; nlinarith
    have h1 : -R ≤ ((R : ℂ) * ζ).re :=
      (neg_le_neg ((Complex.abs_re_le_norm _).trans hRζ)).trans (neg_abs_le _)
    have hre : 1 / 2 + δ / 4 ≤ (φ ζ).re := by
      dsimp [φ, w₀]; rw [mul_I_re, ofReal_im, neg_zero, add_zero]
      linarith [show R = 3 / 2 - δ / 4 from rfl]
    refine ⟨hre, fun h1' ↦ ?_⟩
    have him0 : (φ ζ).im = 0 := by rw [h1']; simp
    have h2 : |((R : ℂ) * ζ).im| ≤ R := (Complex.abs_im_le_norm _).trans hRζ
    dsimp [φ, w₀] at him0; rw [mul_I_im, ofReal_re, zero_add] at him0
    have h3 : |t| ≤ R := by
      have : t = -((R : ℂ) * ζ).im := by linarith
      rw [this, abs_neg]; exact h2
    linarith
  have hΦ_diff : DifferentiableOn ℂ Φ (closedBall (0 : ℂ) 1) := fun ζ hζ ↦
    ((differentiableAt_riemannZeta (hφ_mem ζ hζ).2).comp ζ
      (by fun_prop : Differentiable ℂ φ).differentiableAt).differentiableWithinAt
  obtain ⟨L, _, hLd, hLexp⟩ := Complex.exists_log_closedBall
    hΦ_diff.continuousOn (hΦ_diff.mono ball_subset_closedBall)
    (fun ζ hζ ↦ riemannZeta_ne_zero_of_half_lt_re hRH
      (by linarith [(hφ_mem ζ hζ).1]) (hφ_mem ζ hζ).2)
  let g : ℂ → ℂ := fun ζ ↦ L ζ - L 0
  have hΦ0_norm : (1 / 3 : ℝ) ≤ ‖Φ 0‖ :=
    (ExplicitPrimeAbundancy.third_le_re_riemannZeta_of_two_le_re
      (by simp [φ, w₀] : 2 ≤ (φ 0).re)).trans (Complex.re_le_norm _)
  let M : ℝ := Real.log (6 * (|t| + 5))
  have hM_pos : 0 < M := Real.log_pos (by linarith)
  have hg_re : ∀ ζ ∈ ball (0 : ℂ) 1, (g ζ).re ≤ M := by
    intro ζ hζ; obtain ⟨_, hne1⟩ := hφ_mem ζ (ball_subset_closedBall hζ)
    have hζ_norm : ‖ζ‖ ≤ 1 := by simpa using ball_subset_closedBall hζ
    have hRζ : ‖(R : ℂ) * ζ‖ ≤ R := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]; nlinarith
    have hw1 : (1 / 2 : ℝ) ≤ ‖φ ζ - 1‖ := by
      have h2 : |((R : ℂ) * ζ).im| ≤ R := (Complex.abs_im_le_norm _).trans hRζ
      have habs : 1 / 2 ≤ |t + ((R : ℂ) * ζ).im| := by
        have := abs_sub_abs_le_abs_sub t (-((R : ℂ) * ζ).im)
        rw [abs_neg, sub_neg_eq_add] at this; linarith
      have him_eq : (φ ζ - 1).im = t + ((R : ℂ) * ζ).im := by
        dsimp [φ, w₀]; rw [mul_I_im, ofReal_re]; ring
      rw [← him_eq] at habs; exact habs.trans (Complex.abs_im_le_norm _)
    have hw2 : ‖φ ζ‖ ≤ |t| + 4 := by
      calc ‖w₀ + (R : ℂ) * ζ‖ ≤ ‖w₀‖ + ‖(R : ℂ) * ζ‖ := norm_add_le _ _
        _ ≤ (|w₀.re| + |w₀.im|) + R := by gcongr; exact Complex.norm_le_abs_re_add_abs_im _
        _ ≤ |t| + 4 := by simp [w₀]; linarith
    have hw1_inv : ‖φ ζ - 1‖⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hbound_w : ‖Φ ζ‖ ≤ 2 * (|t| + 5) := by
      calc ‖riemannZeta (φ ζ)‖ ≤ ‖φ ζ - 1‖⁻¹ + ‖φ ζ‖ / (φ ζ).re :=
            ExplicitPrimeAbundancy.norm_riemannZeta_le_of_re_pos (by linarith) hne1
        _ ≤ 2 + (|t| + 4) / (1 / 2) := by gcongr; linarith
        _ = 2 * (|t| + 5) := by ring
    have hexp_eq : Real.exp (g ζ).re * ‖Φ 0‖ = ‖Φ ζ‖ := by
      rw [← Complex.norm_exp, ← hLexp 0 (mem_closedBall_self zero_le_one),
        ← norm_mul, ← Complex.exp_add, show g ζ + L 0 = L ζ by ring,
        hLexp ζ (ball_subset_closedBall hζ)]
    simpa [M] using Real.log_le_log (Real.exp_pos _)
      (by nlinarith : Real.exp (g ζ).re ≤ 6 * (|t| + 5))
  let ζ₀ : ℂ := (z - w₀) / (R : ℂ)
  have hζ₀_norm : ‖ζ₀‖ ≤ 1 - δ / (4 * R) := by
    have hzw : z - w₀ = ((z.re - 2 : ℝ) : ℂ) := by apply Complex.ext <;> simp [w₀, t]
    have habs_re : |z.re - 2| ≤ R - δ / 4 :=
      abs_le.mpr ⟨by dsimp [R]; linarith, by dsimp [R]; linarith⟩
    have hmul_eq : (1 - δ / (4 * R)) * R = R - δ / 4 := by field_simp [hR_pos.ne']
    rw [norm_div, hzw, Complex.norm_real, Real.norm_eq_abs, Complex.norm_real,
      Real.norm_of_nonneg hR_pos.le, div_le_iff₀ hR_pos]
    linarith
  have hζ₀_ball : ζ₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right]; linarith [show 0 < δ / (4 * R) by positivity]
  have hgζ₀ : ‖g ζ₀‖ ≤ (12 / δ) * M := by
    have hden : δ / (4 * R) ≤ 1 - ‖ζ₀‖ := by linarith
    have hζ₀_le1 : ‖ζ₀‖ ≤ 1 := by linarith [show 0 < δ / (4 * R) by positivity]
    have hbc := Complex.borelCaratheodory_zero hM_pos (hLd.sub (differentiableOn_const _))
      (fun ζ hζ ↦ hg_re ζ hζ) zero_lt_one hζ₀_ball (by simp)
    calc ‖g ζ₀‖ ≤ 2 * M * ‖ζ₀‖ / (1 - ‖ζ₀‖) := hbc
      _ ≤ 2 * M * 1 / (δ / (4 * R)) := by gcongr
      _ = 8 * R / δ * M := by field_simp [hδ0.ne', hR_pos.ne']; ring
      _ ≤ (12 / δ) * M := by gcongr; linarith
  have hφζ₀ : φ ζ₀ = z := by
    have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    dsimp [φ, ζ₀]; field_simp [hRne]; ring
  have hexp_g : ‖Φ ζ₀‖ = Real.exp (g ζ₀).re * ‖Φ 0‖ := by
    rw [← Complex.norm_exp, ← hLexp 0 (mem_closedBall_self zero_le_one),
      ← norm_mul, ← Complex.exp_add, show g ζ₀ + L 0 = L ζ₀ by ring,
      hLexp ζ₀ (ball_subset_closedBall hζ₀_ball)]
  have hz_ne1 : z ≠ 1 := fun h ↦ by simp [h] at him2; linarith
  simp only [invZeta, hz_ne1, ↓reduceIte, norm_inv]
  have hlow : (3 * Real.exp ((12 / δ) * M))⁻¹ ≤ ‖riemannZeta z‖ := by
    have h1 : -(12 / δ * M) ≤ (g ζ₀).re :=
      (neg_le_neg ((Complex.abs_re_le_norm _).trans hgζ₀)).trans (neg_abs_le _)
    have h2 : Real.exp (-(12 / δ * M)) ≤ Real.exp (g ζ₀).re := Real.exp_le_exp.mpr h1
    rw [Real.exp_neg] at h2
    calc (3 * Real.exp ((12 / δ) * M))⁻¹ = (Real.exp ((12 / δ) * M))⁻¹ * (1 / 3) := by ring
      _ ≤ Real.exp (g ζ₀).re * ‖Φ 0‖ := by gcongr
      _ = ‖riemannZeta z‖ := by rw [← hexp_g]; simp [Φ, hφζ₀]
  have hC3 : 3 * (6 : ℝ) ^ K ≤ C := le_max_of_le_right (le_max_right _ _)
  calc ‖riemannZeta z‖⁻¹ ≤ 3 * Real.exp ((12 / δ) * M) := by
        simpa using inv_anti₀ (by positivity) hlow
    _ = 3 * (6 * (|t| + 5)) ^ (12 / δ) := by
        rw [Real.rpow_def_of_pos (by positivity), mul_comm (12 / δ)]
    _ ≤ 3 * (6 * (|t| + 5)) ^ (K : ℝ) := by
        gcongr
        · linarith
        · exact Nat.le_ceil _
    _ = 3 * (6 : ℝ) ^ K * (|z.im| + 5) ^ K := by rw [Real.rpow_natCast, mul_pow]; ring
    _ ≤ C * (|z.im| + 5) ^ K := by gcongr

private lemma subpoly_rpow_le_linear {B θ u : ℝ} (hB : 0 ≤ B) (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hu : 0 ≤ u) :
    B * u ^ θ ≤ (1 / 16 : ℝ) * u + B * (16 * B + 1) ^ (θ / (1 - θ)) := by
  let M₀ : ℝ := (16 * B + 1) ^ (1 / (1 - θ))
  by_cases hum : u ≤ M₀
  · have hpow : u ^ θ ≤ (16 * B + 1) ^ (θ / (1 - θ)) := by
      calc u ^ θ ≤ M₀ ^ θ := Real.rpow_le_rpow hu hum hθ0.le
        _ = (16 * B + 1) ^ (θ / (1 - θ)) := by
            dsimp [M₀]; rw [← Real.rpow_mul (by positivity)]; congr 1; ring
    have hmul : B * u ^ θ ≤ B * (16 * B + 1) ^ (θ / (1 - θ)) := by gcongr
    linarith
  · push Not at hum
    have hu_pos : 0 < u := lt_of_le_of_lt (Real.rpow_nonneg (by positivity) _) hum
    have h1θ : 0 < 1 - θ := by linarith
    have hpow : 16 * B + 1 < u ^ (1 - θ) := by
      calc 16 * B + 1 = M₀ ^ (1 - θ) := by
            dsimp [M₀]
            rw [← Real.rpow_mul (by positivity), one_div_mul_cancel h1θ.ne', Real.rpow_one]
        _ < u ^ (1 - θ) := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) hum h1θ
    have hsplit : u = u ^ θ * u ^ (1 - θ) := by
      rw [← Real.rpow_add hu_pos, add_sub_cancel, Real.rpow_one]
    have hB_lt : B < (1 / 16 : ℝ) * u ^ (1 - θ) := by linarith
    have hmul : B * u ^ θ ≤ ((1 / 16 : ℝ) * u ^ (1 - θ)) * u ^ θ := by
      gcongr
    have hrhs : ((1 / 16 : ℝ) * u ^ (1 - θ)) * u ^ θ = (1 / 16 : ℝ) * u := by
      calc ((1 / 16 : ℝ) * u ^ (1 - θ)) * u ^ θ = (1 / 16 : ℝ) * (u ^ θ * u ^ (1 - θ)) := by ring
        _ = (1 / 16 : ℝ) * u := by rw [← hsplit]
    have hpos_term : 0 ≤ B * (16 * B + 1) ^ (θ / (1 - θ)) := by positivity
    linarith

private lemma log_sub_log_eq_const_of_exp_eq {L Φ : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hLc : ContinuousOn L (closedBall (0 : ℂ) r))
    (hΦc : ContinuousOn Φ (closedBall (0 : ℂ) r))
    (hLexp : ∀ ζ ∈ closedBall (0 : ℂ) r, Complex.exp (L ζ) = Φ ζ)
    (hΦ_slit : ∀ ζ ∈ closedBall (0 : ℂ) r, Φ ζ ∈ Complex.slitPlane) :
    ∀ ζ ∈ closedBall (0 : ℂ) r, L ζ - Complex.log (Φ ζ) = L 0 - Complex.log (Φ 0) := by
  let S : Set ℂ := closedBall (0 : ℂ) r
  let H : S → ℂ := fun x ↦ (L x.1 - Complex.log (Φ x.1)) / ((2 * Real.pi : ℂ) * I)
  have hH_cont : Continuous H := by
    have hclog : ContinuousOn (fun ζ ↦ Complex.log (Φ ζ)) S := fun ζ hζ ↦
      (Complex.differentiableAt_log (hΦ_slit ζ hζ)).continuousAt.comp_continuousWithinAt
        (hΦc ζ hζ)
    exact ((hLc.sub hclog).div_const _).domRestrict
  have hH_int : ∀ x : S, ∃ n : ℤ, H x = (n : ℂ) := by
    intro x
    have hexp : Complex.exp (L x.1) = Complex.exp (Complex.log (Φ x.1)) := by
      rw [hLexp x.1 x.2, Complex.exp_log (Complex.slitPlane_ne_zero (hΦ_slit x.1 x.2))]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    refine ⟨n, ?_⟩
    dsimp [H]; rw [hn, add_sub_cancel_left]
    have h2pi : ((2 * Real.pi : ℂ) * I) ≠ 0 :=
      mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') Complex.I_ne_zero
    field_simp [h2pi]
  choose q hq using hH_int
  have hq_cont : Continuous q := by
    rw [continuous_def]
    intro s _
    have hpre : q ⁻¹' s = ⋃ n ∈ s, H ⁻¹' Metric.ball (n : ℂ) (1 / 2) := by
      ext x
      simp only [Set.mem_preimage, Set.mem_iUnion, Metric.mem_ball, hq x, Complex.dist_eq]
      refine ⟨fun hxs ↦ ⟨q x, hxs, by simp⟩, ?_⟩
      rintro ⟨n, hns, hlt⟩
      rw [show (q x : ℂ) - (n : ℂ) = ((q x - n : ℤ) : ℂ) by push_cast; ring,
        Complex.norm_intCast] at hlt
      have habs_int : |q x - n| < 1 := by
        exact_mod_cast (hlt.trans (by norm_num : (1 / 2 : ℝ) < 1))
      have hsub_lt := abs_lt.mp habs_int
      have : q x = n := by omega
      rwa [this]
    rw [hpre]
    exact isOpen_biUnion fun n _ ↦ hH_cont.isOpen_preimage _ Metric.isOpen_ball
  classical
  let q' : ℂ → ℤ := fun w ↦ if hw : w ∈ S then q ⟨w, hw⟩ else 0
  have hq'_on : ContinuousOn q' S :=
    continuousOn_iff_continuous_domRestrict.mpr (by
      convert hq_cont using 1; ext x; simp [q'])
  have hS_conn : IsPreconnected S := (convex_closedBall (0 : ℂ) r).isPreconnected
  intro ζ hζ
  have h0S : (0 : ℂ) ∈ S := mem_closedBall_self hr.le
  have hq'_eq : q' ζ = q' 0 := hS_conn.constant hq'_on hζ h0S
  have hq_eq : q ⟨ζ, hζ⟩ = q ⟨0, h0S⟩ := by
    have h1 : q' ζ = q ⟨ζ, hζ⟩ := by dsimp [q']; split_ifs; all_goals rfl
    have h2 : q' 0 = q ⟨0, h0S⟩ := by dsimp [q']; split_ifs; rfl
    exact h1.symm.trans (hq'_eq.trans h2)
  have hH_eq : H ⟨ζ, hζ⟩ = H ⟨0, h0S⟩ := by rw [hq ⟨ζ, hζ⟩, hq ⟨0, h0S⟩, hq_eq]
  have h2pi : ((2 * Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast Real.two_pi_pos.ne') Complex.I_ne_zero
  exact div_left_inj₀ h2pi |>.mp hH_eq

private lemma exists_log_riemannZeta_shifted_bound (hRH : RiemannHypothesis) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) {t : ℝ} (ht8 : 8 < |t|) :
    ∃ L : ℂ → ℂ, ContinuousOn L (closedBall (0 : ℂ) 1) ∧
      DifferentiableOn ℂ L (ball (0 : ℂ) 1) ∧
      (∀ ζ ∈ closedBall (0 : ℂ) 1,
        Complex.exp (L ζ) =
          riemannZeta ((21 : ℂ) + (t : ℂ) * I + ((21 - (1 / 2 + δ / 2) : ℝ) : ℂ) * ζ)) ∧
      (∀ ζ ∈ ball (0 : ℂ) 1, (L ζ - L 0).re ≤ Real.log (6 * (|t| + 43))) := by
  let R_out : ℝ := 21 - (1 / 2 + δ / 2)
  let w₀ : ℂ := (21 : ℂ) + (t : ℂ) * I
  let φ : ℂ → ℂ := fun ζ ↦ w₀ + (R_out : ℂ) * ζ
  let Φ : ℂ → ℂ := fun ζ ↦ riemannZeta (φ ζ)
  have hR_pos : 0 < R_out := by dsimp [R_out]; linarith only [hδ1]
  have hR_le21 : R_out ≤ 21 := by dsimp [R_out]; linarith only [hδ0]
  have hφ_mem : ∀ ζ ∈ closedBall (0 : ℂ) 1, 1 / 2 + δ / 2 ≤ (φ ζ).re ∧ φ ζ ≠ 1 := by
    intro ζ hζ; rw [mem_closedBall, dist_zero_right] at hζ
    have hRζ : ‖(R_out : ℂ) * ζ‖ ≤ R_out := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]; nlinarith
    have h1 : -R_out ≤ ((R_out : ℂ) * ζ).re :=
      (neg_le_neg ((Complex.abs_re_le_norm _).trans hRζ)).trans (neg_abs_le _)
    have hre : 1 / 2 + δ / 2 ≤ (φ ζ).re := by
      dsimp [φ, w₀, R_out] at h1 ⊢; rw [mul_I_re, ofReal_im, neg_zero, add_zero]; linarith only [h1]
    refine ⟨hre, fun h1' ↦ ?_⟩
    have hRζ_eq : (R_out : ℂ) * ζ = (-20 : ℂ) - (t : ℂ) * I := by
      dsimp [φ, w₀] at h1'; linear_combination h1'
    have hns := Complex.normSq_apply ((R_out : ℂ) * ζ)
    rw [Complex.normSq_eq_norm_sq, hRζ_eq] at hns
    simp only [sub_re, neg_re, re_ofNat, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_self, sub_zero, sub_im, neg_im, im_ofNat, neg_zero, mul_im,
      zero_sub] at hns
    rw [hRζ_eq] at hRζ
    have hns_le : ‖(-20 : ℂ) - (t : ℂ) * I‖ ^ 2 ≤ R_out ^ 2 := by
      nlinarith [norm_nonneg ((-20 : ℂ) - (t : ℂ) * I)]
    have hsq_t : 64 < t ^ 2 := by nlinarith [sq_abs t]
    have hR_lt21 : R_out < 21 := by dsimp [R_out]; linarith only [hδ0]
    nlinarith
  have hΦ_diff : DifferentiableOn ℂ Φ (closedBall (0 : ℂ) 1) := fun ζ hζ ↦
    ((differentiableAt_riemannZeta (hφ_mem ζ hζ).2).comp ζ
      (by fun_prop : Differentiable ℂ φ).differentiableAt).differentiableWithinAt
  obtain ⟨L, hLc, hLd, hLexp⟩ := Complex.exists_log_closedBall
    hΦ_diff.continuousOn (hΦ_diff.mono ball_subset_closedBall)
    (fun ζ hζ ↦ riemannZeta_ne_zero_of_half_lt_re hRH
      (by have h := (hφ_mem ζ hζ).1; linarith only [h, hδ0]) (hφ_mem ζ hζ).2)
  have hφ0_re : (2 : ℝ) ≤ (φ 0).re := by dsimp [φ, w₀]; simp; norm_num
  have hΦ0_low : (1 / 3 : ℝ) ≤ ‖Φ 0‖ :=
    (ExplicitPrimeAbundancy.third_le_re_riemannZeta_of_two_le_re hφ0_re).trans
      (Complex.re_le_norm _)
  refine ⟨L, hLc, hLd, hLexp, fun ζ hζ ↦ ?_⟩
  obtain ⟨_, hne1⟩ := hφ_mem ζ (ball_subset_closedBall hζ)
  have hζ_norm : ‖ζ‖ ≤ 1 := by simpa using ball_subset_closedBall hζ
  have hRζ : ‖(R_out : ℂ) * ζ‖ ≤ R_out := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]; nlinarith
  have hw1 : (1 / 2 : ℝ) ≤ ‖φ ζ - 1‖ := by
    by_cases him_small : |((R_out : ℂ) * ζ).im| ≤ 7
    · have habs : 1 / 2 ≤ |t + ((R_out : ℂ) * ζ).im| := by
        have := abs_sub_abs_le_abs_sub t (-((R_out : ℂ) * ζ).im)
        rw [abs_neg, sub_neg_eq_add] at this; linarith only [this, ht8, him_small]
      have him_eq : (φ ζ - 1).im = t + ((R_out : ℂ) * ζ).im := by
        dsimp [φ, w₀]; rw [mul_I_im, ofReal_re]; ring
      rw [← him_eq] at habs; exact habs.trans (Complex.abs_im_le_norm _)
    · push Not at him_small
      have hre_sq : ((R_out : ℂ) * ζ).re ^ 2 + ((R_out : ℂ) * ζ).im ^ 2 ≤ R_out ^ 2 := by
        have hns := Complex.normSq_apply ((R_out : ℂ) * ζ)
        rw [Complex.normSq_eq_norm_sq, ← sq, ← sq] at hns
        nlinarith [norm_nonneg ((R_out : ℂ) * ζ)]
      have hre_abs : |((R_out : ℂ) * ζ).re| ≤ R_out - 1 := by
        have hR1 : 1 ≤ R_out := by dsimp [R_out]; linarith only [hδ1]
        have hsq_le : ((R_out : ℂ) * ζ).re ^ 2 ≤ (R_out - 1) ^ 2 := by
          nlinarith [sq_abs ((R_out : ℂ) * ζ).im]
        nlinarith [sq_abs ((R_out : ℂ) * ζ).re, abs_nonneg ((R_out : ℂ) * ζ).re]
      have hre_ge : 1 / 2 ≤ (φ ζ - 1).re := by
        have h1 := (neg_le_neg hre_abs).trans (neg_abs_le ((R_out : ℂ) * ζ).re)
        dsimp [φ, w₀, R_out] at h1 ⊢; rw [mul_I_re, ofReal_im, neg_zero, add_zero]
        linarith only [h1, hδ0]
      exact hre_ge.trans (Complex.re_le_norm _)
  have hw2 : ‖φ ζ‖ ≤ |t| + 42 := by
    have hw₀_re : |w₀.re| = 21 := by simp [w₀]
    have hw₀_im : |w₀.im| = |t| := by simp [w₀]
    calc ‖w₀ + (R_out : ℂ) * ζ‖ ≤ ‖w₀‖ + ‖(R_out : ℂ) * ζ‖ := norm_add_le _ _
      _ ≤ (|w₀.re| + |w₀.im|) + R_out := add_le_add (Complex.norm_le_abs_re_add_abs_im _) hRζ
      _ ≤ |t| + 42 := by rw [hw₀_re, hw₀_im]; linarith only [hR_le21]
  have hw1_inv : ‖φ ζ - 1‖⁻¹ ≤ 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith only [hw1])
  have hφ_re : 1 / 2 ≤ (φ ζ).re := by
    have h := (hφ_mem ζ (ball_subset_closedBall hζ)).1
    linarith only [h, hδ0]
  have hφ_re_pos : 0 < (φ ζ).re := lt_of_lt_of_le (by norm_num) hφ_re
  have hbound_w : ‖Φ ζ‖ ≤ 2 * (|t| + 43) := by
    have hdiv1 : ‖φ ζ‖ / (φ ζ).re ≤ ‖φ ζ‖ / (1 / 2) :=
      div_le_div_of_nonneg_left (norm_nonneg _) (by norm_num) hφ_re
    have hdiv2 : ‖φ ζ‖ / (1 / 2) ≤ (|t| + 42) / (1 / 2) :=
      div_le_div_of_nonneg_right hw2 (by norm_num)
    calc ‖riemannZeta (φ ζ)‖ ≤ ‖φ ζ - 1‖⁻¹ + ‖φ ζ‖ / (φ ζ).re :=
          ExplicitPrimeAbundancy.norm_riemannZeta_le_of_re_pos hφ_re_pos hne1
      _ ≤ 2 + (|t| + 42) / (1 / 2) := add_le_add hw1_inv (hdiv1.trans hdiv2)
      _ = 2 * (|t| + 43) := by ring
  have hexp_eq : Real.exp (L ζ - L 0).re * ‖Φ 0‖ = ‖Φ ζ‖ := by
    rw [← Complex.norm_exp, ← hLexp 0 (mem_closedBall_self zero_le_one),
      ← norm_mul, ← Complex.exp_add, show (L ζ - L 0) + L 0 = L ζ by ring,
      hLexp ζ (ball_subset_closedBall hζ)]
  have hexp_le : Real.exp (L ζ - L 0).re ≤ 6 * (|t| + 43) := by
    have h3 : Real.exp (L ζ - L 0).re * (1 / 3) ≤ 2 * (|t| + 43) := by
      calc Real.exp (L ζ - L 0).re * (1 / 3) ≤ Real.exp (L ζ - L 0).re * ‖Φ 0‖ :=
            mul_le_mul_of_nonneg_left hΦ0_low (Real.exp_pos _).le
        _ = ‖Φ ζ‖ := hexp_eq
        _ ≤ 2 * (|t| + 43) := hbound_w
    calc Real.exp (L ζ - L 0).re = (Real.exp (L ζ - L 0).re * (1 / 3)) * 3 := by ring
      _ ≤ (2 * (|t| + 43)) * 3 := mul_le_mul_of_nonneg_right h3 (by norm_num)
      _ = 6 * (|t| + 43) := by ring
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp_le

private lemma three_circles_zeta_log_bound {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    {t : ℝ} {z : ℂ} (hz1 : 1 / 2 + δ ≤ z.re) (hz2 : z.re ≤ 3) (hzt : z.im = t)
    {L : ℂ → ℂ} (hLc : ContinuousOn L (closedBall (0 : ℂ) 1))
    (hLd : DifferentiableOn ℂ L (ball (0 : ℂ) 1))
    (hLexp : ∀ ζ ∈ closedBall (0 : ℂ) 1,
      Complex.exp (L ζ) =
        riemannZeta ((21 : ℂ) + (t : ℂ) * I + ((21 - (1 / 2 + δ / 2) : ℝ) : ℂ) * ζ))
    (hg_re : ∀ ζ ∈ ball (0 : ℂ) 1, (L ζ - L 0).re ≤ Real.log (6 * (|t| + 43))) :
    let r₁ : ℝ := 18
    let r₂ : ℝ := 21 - (1 / 2 + 3 * δ / 4)
    let r_max : ℝ := 21 - (1 / 2 + δ)
    let R_out : ℝ := 21 - (1 / 2 + δ / 2)
    let θ₀ : ℝ := Complex.annulusExponent r₁ r₂ r_max
    let A₁ : ℝ := 2 * (Real.log 3 + Real.pi)
    let B : ℝ := max 1 A₁ * ((168 / δ) ^ θ₀)
    let C_exp : ℝ := B * (16 * B + 1) ^ (θ₀ / (1 - θ₀))
    ‖L ((z - ((21 : ℂ) + (t : ℂ) * I)) / (R_out : ℂ)) - L 0‖ ≤
      (1 / 16 : ℝ) * Real.log (6 * (|t| + 43)) + C_exp := by
  intro r₁ r₂ r_max R_out θ₀ A₁ B C_exp
  have hr₁_lt : r₁ < r_max := by dsimp [r₁, r_max]; linarith only [hδ1]
  have hrmax_lt : r_max < r₂ := by dsimp [r_max, r₂]; linarith only [hδ0]
  have hr₂_lt : r₂ < R_out := by dsimp [r₂, R_out]; linarith only [hδ0]
  have hR_pos : 0 < R_out := by dsimp [R_out]; linarith only [hδ1]
  have hθ₀_mem : θ₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    Complex.annulusExponent_mem_Ioo (by dsimp [r₁]; norm_num) ⟨hr₁_lt, hrmax_lt⟩
  have hA₁_pos : 0 < A₁ := by
    have : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have : 0 < Real.pi := Real.pi_pos
    dsimp [A₁]; linarith only [‹0 < Real.log 3›, ‹0 < Real.pi›]
  have hB_pos : 0 < B := by dsimp [B]; positivity
  let w₀ : ℂ := (21 : ℂ) + (t : ℂ) * I
  let φ : ℂ → ℂ := fun ζ ↦ w₀ + (R_out : ℂ) * ζ
  let Φ : ℂ → ℂ := fun ζ ↦ riemannZeta (φ ζ)
  let g : ℂ → ℂ := fun ζ ↦ L ζ - L 0
  let M : ℝ := Real.log (6 * (|t| + 43))
  have hM_ge1 : 1 ≤ M := by
    have hexp1 : Real.exp 1 ≤ 6 * (|t| + 43) := by
      have := Real.exp_one_lt_d9; linarith only [this, abs_nonneg t]
    simpa [M] using Real.log_le_log (Real.exp_pos 1) hexp1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hΦ_diff : DifferentiableOn ℂ Φ (closedBall (0 : ℂ) (r₁ / R_out)) := by
    intro ζ hζ
    rw [mem_closedBall, dist_zero_right, le_div_iff₀ hR_pos] at hζ
    have hRζ : ‖(R_out : ℂ) * ζ‖ ≤ r₁ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, mul_comm]; exact hζ
    have hre : 2 ≤ (φ ζ).re := by
      have h1 : -r₁ ≤ ((R_out : ℂ) * ζ).re :=
        (neg_le_neg ((Complex.abs_re_le_norm _).trans hRζ)).trans (neg_abs_le _)
      dsimp [φ, w₀, r₁] at h1 ⊢; rw [mul_I_re, ofReal_im, neg_zero, add_zero]; linarith only [h1]
    have hne1 : φ ζ ≠ 1 := fun h ↦ by
      have : (φ ζ).re = 1 := by simp [h]
      linarith only [hre, this]
    exact ((differentiableAt_riemannZeta hne1).comp ζ
      (by fun_prop : Differentiable ℂ φ).differentiableAt).differentiableWithinAt
  have hS_sub : closedBall (0 : ℂ) (r₁ / R_out) ⊆ closedBall (0 : ℂ) 1 :=
    closedBall_subset_closedBall
      ((div_le_one hR_pos).mpr (by linarith only [hr₁_lt, hrmax_lt, hr₂_lt]))
  have hS_slit : ∀ ζ ∈ closedBall (0 : ℂ) (r₁ / R_out), Φ ζ ∈ Complex.slitPlane := by
    intro ζ hζ
    rw [mem_closedBall, dist_zero_right, le_div_iff₀ hR_pos] at hζ
    have hRζ : ‖(R_out : ℂ) * ζ‖ ≤ r₁ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, mul_comm]; exact hζ
    have hre : 2 ≤ (φ ζ).re := by
      have h1 : -r₁ ≤ ((R_out : ℂ) * ζ).re :=
        (neg_le_neg ((Complex.abs_re_le_norm _).trans hRζ)).trans (neg_abs_le _)
      dsimp [φ, w₀, r₁] at h1 ⊢; rw [mul_I_re, ofReal_im, neg_zero, add_zero]; linarith only [h1]
    exact Or.inl (lt_of_lt_of_le (by norm_num)
      (ExplicitPrimeAbundancy.third_le_re_riemannZeta_of_two_le_re hre))
  have hlog_inner : ∀ ζ ∈ closedBall (0 : ℂ) (r₁ / R_out),
      L ζ - Complex.log (Φ ζ) = L 0 - Complex.log (Φ 0) :=
    log_sub_log_eq_const_of_exp_eq (div_pos (by dsimp [r₁]; norm_num) hR_pos)
      (hLc.mono hS_sub) hΦ_diff.continuousOn
      (fun ζ hζ ↦ hLexp ζ (hS_sub hζ)) hS_slit
  have hg_inner : ∀ ζ ∈ sphere (0 : ℂ) (r₁ / R_out), ‖g ζ‖ ≤ A₁ := by
    intro ζ hζ
    have hζS : ζ ∈ closedBall (0 : ℂ) (r₁ / R_out) := sphere_subset_closedBall hζ
    have h0S : (0 : ℂ) ∈ closedBall (0 : ℂ) (r₁ / R_out) :=
      mem_closedBall_self (div_nonneg (by dsimp [r₁]; norm_num) hR_pos.le)
    have heq : g ζ = Complex.log (Φ ζ) - Complex.log (Φ 0) :=
      sub_eq_sub_iff_sub_eq_sub.mpr (hlog_inner ζ hζS)
    have hlog_bd : ∀ u ∈ closedBall (0 : ℂ) (r₁ / R_out),
        ‖Complex.log (Φ u)‖ ≤ Real.log 3 + Real.pi := by
      intro u hu
      rw [mem_closedBall, dist_zero_right, le_div_iff₀ hR_pos] at hu
      have hRu : ‖(R_out : ℂ) * u‖ ≤ r₁ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le, mul_comm]; exact hu
      have hre : 2 ≤ (φ u).re := by
        have h1 : -r₁ ≤ ((R_out : ℂ) * u).re :=
          (neg_le_neg ((Complex.abs_re_le_norm _).trans hRu)).trans (neg_abs_le _)
        dsimp [φ, w₀, r₁] at h1 ⊢; rw [mul_I_re, ofReal_im, neg_zero, add_zero]; linarith only [h1]
      have hlow : (1 / 3 : ℝ) ≤ ‖Φ u‖ :=
        (ExplicitPrimeAbundancy.third_le_re_riemannZeta_of_two_le_re hre).trans
          (Complex.re_le_norm _)
      have hhi : ‖Φ u‖ ≤ 2 := ExplicitPrimeAbundancy.norm_riemannZeta_le_two_of_two_le_re hre
      have habs_log : |Real.log ‖Φ u‖| ≤ Real.log 3 := by
        rw [abs_le]; constructor
        · have := Real.log_le_log (by norm_num : (0 : ℝ) < 1 / 3) hlow
          rwa [one_div, Real.log_inv] at this
        · exact (Real.log_le_log (lt_of_lt_of_le (by norm_num) hlow) hhi).trans
            (Real.log_le_log (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≤ 3))
      calc ‖Complex.log (Φ u)‖ ≤ |Real.log ‖Φ u‖| + |(Φ u).arg| := by
            have := Complex.norm_le_abs_re_add_abs_im (Complex.log (Φ u))
            simpa [Complex.log_re, Complex.log_im] using this
        _ ≤ Real.log 3 + Real.pi := add_le_add habs_log (Complex.abs_arg_le_pi _)
    rw [heq]; calc ‖Complex.log (Φ ζ) - Complex.log (Φ 0)‖
        ≤ ‖Complex.log (Φ ζ)‖ + ‖Complex.log (Φ 0)‖ := norm_sub_le _ _
      _ ≤ (Real.log 3 + Real.pi) + (Real.log 3 + Real.pi) :=
          add_le_add (hlog_bd ζ hζS) (hlog_bd 0 h0S)
      _ = A₁ := by dsimp [A₁]; ring
  have hg_outer : ∀ ζ ∈ sphere (0 : ℂ) (r₂ / R_out), ‖g ζ‖ ≤ (168 / δ) * M := by
    intro ζ hζ
    have hnorm : ‖ζ‖ = r₂ / R_out := by simpa using hζ
    have hlt1 : ‖ζ‖ < 1 := by rw [hnorm, div_lt_one hR_pos]; exact hr₂_lt
    have h4R_pos : 0 < 4 * R_out := mul_pos (by norm_num) hR_pos
    have hden : δ / (4 * R_out) ≤ 1 - ‖ζ‖ := by
      rw [hnorm, le_sub_iff_add_le, div_add_div _ _ h4R_pos.ne' hR_pos.ne',
        div_le_one (mul_pos h4R_pos hR_pos)]
      dsimp [r₂, R_out]; linarith only [hδ0, hR_pos]
    have hbc := Complex.borelCaratheodory_zero hM_pos (hLd.sub (differentiableOn_const _))
      (fun w hw ↦ hg_re w hw) zero_lt_one (mem_ball_zero_iff.mpr hlt1) (by simp)
    have h2M_nn : 0 ≤ 2 * M := mul_nonneg (by norm_num) hM_pos.le
    calc ‖g ζ‖ ≤ 2 * M * ‖ζ‖ / (1 - ‖ζ‖) := hbc
      _ ≤ 2 * M * 1 / (δ / (4 * R_out)) :=
          div_le_div₀ (mul_nonneg h2M_nn zero_le_one) (mul_le_mul_of_nonneg_left hlt1.le h2M_nn)
            (div_pos hδ0 h4R_pos) hden
      _ = 8 * R_out / δ * M := by field_simp [hδ0.ne', hR_pos.ne']; ring
      _ ≤ (168 / δ) * M :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by dsimp [R_out]; linarith only [hδ0]) hδ0.le) hM_pos.le
  let ζ₀ : ℂ := (z - w₀) / (R_out : ℂ)
  have hζ₀_norm : ‖ζ₀‖ = (21 - z.re) / R_out := by
    have hzw : z - w₀ = ((21 - z.re : ℝ) : ℂ) * (-1 : ℂ) := by
      apply Complex.ext <;> simp [w₀, hzt]
    rw [norm_div, hzw, norm_mul, norm_neg, norm_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith only [hz2]), Complex.norm_real,
      Real.norm_of_nonneg hR_pos.le]
  have hann_mem : ζ₀ ∈ Complex.closedAnnulusAt (0 : ℂ) (r₁ / R_out) (r₂ / R_out) := by
    rw [Complex.mem_closedAnnulusAt, sub_zero, hζ₀_norm]
    exact ⟨div_le_div_of_nonneg_right (by dsimp [r₁]; linarith only [hz2]) hR_pos.le,
      div_le_div_of_nonneg_right (by dsimp [r₂]; linarith only [hz1, hδ0]) hR_pos.le⟩
  have h3c := Complex.norm_le_rpow_annulusExponent
    (div_pos (by dsimp [r₁]; norm_num) hR_pos)
    (div_lt_div_of_pos_right (hr₁_lt.trans hrmax_lt) hR_pos)
    ((hLc.sub continuousOn_const).mono (fun ζ hζ ↦ by
      rw [Complex.mem_closedAnnulusAt, sub_zero] at hζ
      exact mem_closedBall_zero_iff.mpr (hζ.2.trans ((div_le_one hR_pos).mpr hr₂_lt.le))))
    ((hLd.sub (differentiableOn_const _)).mono (fun ζ hζ ↦ by
      have hcl := Complex.openAnnulusAt_subset_closedAnnulusAt (0 : ℂ) (r₁ / R_out) (r₂ / R_out) hζ
      rw [Complex.mem_closedAnnulusAt, sub_zero] at hcl
      exact mem_ball_zero_iff.mpr (lt_of_le_of_lt hcl.2 ((div_lt_one hR_pos).mpr hr₂_lt))))
    hg_inner hg_outer hann_mem
  have hexp_eq : Complex.annulusExponent (r₁ / R_out) (r₂ / R_out) ‖ζ₀ - 0‖ =
      Complex.annulusExponent r₁ r₂ (21 - z.re) := by
    rw [sub_zero, hζ₀_norm, Complex.annulusExponent_def, Complex.annulusExponent_def,
      div_div_div_cancel_right₀ hR_pos.ne', div_div_div_cancel_right₀ hR_pos.ne']
  rw [hexp_eq] at h3c
  let θ : ℝ := Complex.annulusExponent r₁ r₂ (21 - z.re)
  have hθ_mem : θ ∈ Set.Icc (0 : ℝ) 1 :=
    Complex.annulusExponent_mem_Icc (by dsimp [r₁]; norm_num) (hr₁_lt.trans hrmax_lt)
      ⟨by dsimp [r₁]; linarith only [hz2], by dsimp [r₂]; linarith only [hz1, hδ0]⟩
  have hθ_le : θ ≤ θ₀ := by
    dsimp [θ, θ₀]
    rw [Complex.annulusExponent_def, Complex.annulusExponent_def]
    have hden_pos : 0 < Real.log (r₂ / r₁) :=
      Real.log_pos ((one_lt_div (by dsimp [r₁]; norm_num)).mpr (hr₁_lt.trans hrmax_lt))
    have hr1_pos : (0 : ℝ) < r₁ := by dsimp [r₁]; norm_num
    refine div_le_div_of_nonneg_right
      (Real.log_le_log (div_pos (by linarith only [hz2]) hr1_pos)
        (div_le_div_of_nonneg_right (by dsimp [r_max]; linarith only [hz1]) hr1_pos.le))
      hden_pos.le
  have hM_pow : M ^ θ ≤ M ^ θ₀ := Real.rpow_le_rpow_of_exponent_le hM_ge1 hθ_le
  have hA₁_nonneg : 0 ≤ A₁ := hA₁_pos.le
  have h1 : A₁ ^ (1 - θ) ≤ max 1 A₁ := by
    calc A₁ ^ (1 - θ) ≤ (max 1 A₁) ^ (1 - θ) :=
          Real.rpow_le_rpow hA₁_nonneg (le_max_right 1 A₁) (by linarith only [hθ_mem.2])
      _ ≤ (max 1 A₁) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (le_max_left 1 A₁) (by linarith only [hθ_mem.1])
      _ = max 1 A₁ := Real.rpow_one _
  have h168 : (1 : ℝ) ≤ 168 / δ := by rw [le_div_iff₀ hδ0]; linarith only [hδ1]
  have h168_nonneg : (0 : ℝ) ≤ 168 / δ := zero_le_one.trans h168
  have h2 : ((168 / δ) * M) ^ θ ≤ ((168 / δ) ^ θ₀) * M ^ θ₀ := by
    rw [Real.mul_rpow h168_nonneg hM_pos.le]
    exact mul_le_mul
      (Real.rpow_le_rpow_of_exponent_le h168 hθ_le)
      hM_pow (Real.rpow_nonneg hM_pos.le _) (Real.rpow_nonneg h168_nonneg _)
  calc ‖g ζ₀‖ ≤ A₁ ^ (1 - θ) * ((168 / δ) * M) ^ θ := h3c
    _ ≤ max 1 A₁ * (((168 / δ) ^ θ₀) * M ^ θ₀) :=
        mul_le_mul h1 h2 (Real.rpow_nonneg (mul_nonneg h168_nonneg hM_pos.le) _)
          (zero_le_one.trans (le_max_left 1 A₁))
    _ = B * M ^ θ₀ := by dsimp [B]; ring
    _ ≤ (1 / 16 : ℝ) * M + C_exp := by
        dsimp [C_exp]; exact subpoly_rpow_le_linear hB_pos.le hθ₀_mem.1 hθ₀_mem.2 hM_pos.le

private lemma exists_norm_riemannZeta_and_inv_subpoly_large_im (hRH : RiemannHypothesis) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 / 2 + δ ≤ z.re → z.re ≤ 3 → 8 < |z.im| →
      ‖invZeta z‖ ≤ C * (|z.im| + 6) ^ (1 / 16 : ℝ) ∧
        ‖riemannZeta z‖ ≤ C * (|z.im| + 6) ^ (1 / 16 : ℝ) := by
  let r₁ : ℝ := 18
  let r₂ : ℝ := 21 - (1 / 2 + 3 * δ / 4)
  let r_max : ℝ := 21 - (1 / 2 + δ)
  let R_out : ℝ := 21 - (1 / 2 + δ / 2)
  let θ₀ : ℝ := Complex.annulusExponent r₁ r₂ r_max
  let A₁ : ℝ := 2 * (Real.log 3 + Real.pi)
  let B : ℝ := max 1 A₁ * ((168 / δ) ^ θ₀)
  let C_exp : ℝ := B * (16 * B + 1) ^ (θ₀ / (1 - θ₀))
  let C : ℝ := max 1 (6 * Real.exp C_exp * (6 : ℝ) ^ (1 / 16 : ℝ))
  have hC_pos : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC_pos, fun z hz1 hz2 him8 ↦ ?_⟩
  let t : ℝ := z.im
  obtain ⟨L, hLc, hLd, hLexp, hg_re⟩ := exists_log_riemannZeta_shifted_bound hRH hδ0 hδ1 him8
  let w₀ : ℂ := (21 : ℂ) + (t : ℂ) * I
  let φ : ℂ → ℂ := fun ζ ↦ w₀ + (R_out : ℂ) * ζ
  let Φ : ℂ → ℂ := fun ζ ↦ riemannZeta (φ ζ)
  let M : ℝ := Real.log (6 * (|t| + 43))
  let ζ₀ : ℂ := (z - w₀) / (R_out : ℂ)
  have hR_pos : 0 < R_out := by dsimp [R_out]; linarith only [hδ1]
  have hφ0_re : (2 : ℝ) ≤ (φ 0).re := by dsimp [φ, w₀]; simp; norm_num
  have hΦ0_low : (1 / 3 : ℝ) ≤ ‖Φ 0‖ :=
    (ExplicitPrimeAbundancy.third_le_re_riemannZeta_of_two_le_re hφ0_re).trans
      (Complex.re_le_norm _)
  have hΦ0_hi : ‖Φ 0‖ ≤ 2 :=
    ExplicitPrimeAbundancy.norm_riemannZeta_le_two_of_two_le_re hφ0_re
  have hgζ₀_bd : ‖L ζ₀ - L 0‖ ≤ (1 / 16 : ℝ) * M + C_exp :=
    three_circles_zeta_log_bound hδ0 hδ1 hz1 hz2 rfl hLc hLd hLexp hg_re
  have hφζ₀ : φ ζ₀ = z := by
    have hRne : (R_out : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    dsimp [φ, ζ₀]; field_simp [hRne]; ring
  have hexp_g : ‖Φ ζ₀‖ = Real.exp (L ζ₀ - L 0).re * ‖Φ 0‖ := by
    have hζ₀_lt : ‖ζ₀‖ < 1 := by
      have hzw : z - w₀ = ((21 - z.re : ℝ) : ℂ) * (-1 : ℂ) := by
        apply Complex.ext <;> simp [w₀, t]
      have hn : ‖ζ₀‖ = (21 - z.re) / R_out := by
        dsimp [ζ₀]
        rw [norm_div, hzw, norm_mul, norm_neg, norm_one, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith only [hz2]), Complex.norm_real,
          Real.norm_of_nonneg hR_pos.le]
      rw [hn, div_lt_one hR_pos]; dsimp [R_out]; linarith only [hz1, hδ0]
    have hL0 : Complex.exp (L 0) = Φ 0 := hLexp 0 (mem_closedBall_self zero_le_one)
    have hLζ₀ : Complex.exp (L ζ₀) = Φ ζ₀ :=
      hLexp ζ₀ (ball_subset_closedBall (mem_ball_zero_iff.mpr hζ₀_lt))
    rw [← Complex.norm_exp, ← hL0, ← norm_mul, ← Complex.exp_add,
      show (L ζ₀ - L 0) + L 0 = L ζ₀ by ring, hLζ₀]
  have hexp_up : Real.exp ((1 / 16 : ℝ) * M + C_exp) =
      Real.exp C_exp * (6 : ℝ) ^ (1 / 16 : ℝ) * (|z.im| + 43) ^ (1 / 16 : ℝ) := by
    have h6t : 0 < 6 * (|t| + 43) := by linarith only [abs_nonneg t]
    have ht43 : 0 ≤ |t| + 43 := by linarith only [abs_nonneg t]
    rw [Real.exp_add, mul_comm (1 / 16 : ℝ) M, ← Real.rpow_def_of_pos h6t,
      Real.mul_rpow (by norm_num) ht43]
    dsimp [t]; ring
  have h43 : (|z.im| + 43) ^ (1 / 16 : ℝ) ≤
      (8 : ℝ) ^ (1 / 16 : ℝ) * (|z.im| + 6) ^ (1 / 16 : ℝ) := by
    have hz6 : 0 ≤ |z.im| + 6 := by linarith only [abs_nonneg z.im]
    have hz43 : 0 ≤ |z.im| + 43 := by linarith only [abs_nonneg z.im]
    have hlin : |z.im| + 43 ≤ 8 * (|z.im| + 6) := by linarith only [abs_nonneg z.im]
    rw [← Real.mul_rpow (by norm_num) hz6]
    exact Real.rpow_le_rpow hz43 hlin (by norm_num)
  have h8_le : (8 : ℝ) ^ (1 / 16 : ℝ) ≤ 2 := by
    calc (8 : ℝ) ^ (1 / 16 : ℝ) ≤ ((2 : ℝ) ^ (16 : ℝ)) ^ (1 / 16 : ℝ) :=
          Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
      _ = 2 := by rw [← Real.rpow_mul (by norm_num)]; norm_num
  have hz_ne1 : z ≠ 1 := fun h ↦ by simp [h] at him8; norm_num at him8
  have hC_ge : 6 * Real.exp C_exp * (6 : ℝ) ^ (1 / 16 : ℝ) ≤ C := by
    dsimp [C]; exact le_max_right _ _
  have h6_pow_pos : 0 < (6 : ℝ) ^ (1 / 16 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hCexp_pos : 0 < Real.exp C_exp := Real.exp_pos _
  have hz6_pow_nonneg : 0 ≤ (|z.im| + 6) ^ (1 / 16 : ℝ) :=
    Real.rpow_nonneg (by linarith only [abs_nonneg z.im]) _
  refine ⟨?_, ?_⟩
  · simp only [invZeta, hz_ne1, ↓reduceIte, norm_inv]
    have hlow : (3 * Real.exp ((1 / 16 : ℝ) * M + C_exp))⁻¹ ≤ ‖riemannZeta z‖ := by
      have h1 : -((1 / 16 : ℝ) * M + C_exp) ≤ (L ζ₀ - L 0).re :=
        (neg_le_neg ((Complex.abs_re_le_norm _).trans hgζ₀_bd)).trans (neg_abs_le _)
      have h2 := Real.exp_le_exp.mpr h1
      rw [Real.exp_neg] at h2
      calc (3 * Real.exp ((1 / 16 : ℝ) * M + C_exp))⁻¹
          = (Real.exp ((1 / 16 : ℝ) * M + C_exp))⁻¹ * (1 / 3) := by ring
        _ ≤ Real.exp (L ζ₀ - L 0).re * ‖Φ 0‖ :=
            mul_le_mul h2 hΦ0_low (by norm_num) (Real.exp_pos _).le
        _ = ‖riemannZeta z‖ := by rw [← hexp_g]; simp [Φ, hφζ₀]
    have h3exp_pos : 0 < 3 * Real.exp ((1 / 16 : ℝ) * M + C_exp) :=
      mul_pos (by norm_num) (Real.exp_pos _)
    have h43_2 : (|z.im| + 43) ^ (1 / 16 : ℝ) ≤ 2 * (|z.im| + 6) ^ (1 / 16 : ℝ) :=
      h43.trans (mul_le_mul_of_nonneg_right h8_le hz6_pow_nonneg)
    have h3C6_nonneg : 0 ≤ 3 * Real.exp C_exp * (6 : ℝ) ^ (1 / 16 : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) hCexp_pos.le) h6_pow_pos.le
    calc ‖riemannZeta z‖⁻¹ ≤ 3 * Real.exp ((1 / 16 : ℝ) * M + C_exp) :=
          inv_le_of_inv_le₀ h3exp_pos hlow
      _ = 3 * Real.exp C_exp * (6 : ℝ) ^ (1 / 16 : ℝ) * (|z.im| + 43) ^ (1 / 16 : ℝ) := by
          rw [hexp_up]; ring
      _ ≤ 3 * Real.exp C_exp * (6 : ℝ) ^ (1 / 16 : ℝ) *
            (2 * (|z.im| + 6) ^ (1 / 16 : ℝ)) :=
          mul_le_mul_of_nonneg_left h43_2 h3C6_nonneg
      _ = (6 * Real.exp C_exp * (6 : ℝ) ^ (1 / 16 : ℝ)) * (|z.im| + 6) ^ (1 / 16 : ℝ) := by ring
      _ ≤ C * (|z.im| + 6) ^ (1 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_right hC_ge hz6_pow_nonneg
  · have h43_2 : (|z.im| + 43) ^ (1 / 16 : ℝ) ≤ 2 * (|z.im| + 6) ^ (1 / 16 : ℝ) :=
      h43.trans (mul_le_mul_of_nonneg_right h8_le hz6_pow_nonneg)
    have h2C6_nonneg : 0 ≤ 2 * Real.exp C_exp * (6 : ℝ) ^ (1 / 16 : ℝ) :=
      mul_nonneg (mul_nonneg (by norm_num) hCexp_pos.le) h6_pow_pos.le
    have h46_le : 4 * Real.exp C_exp * (6 : ℝ) ^ (1 / 16 : ℝ) ≤
        6 * Real.exp C_exp * (6 : ℝ) ^ (1 / 16 : ℝ) := by
      have hpos : 0 ≤ Real.exp C_exp * (6 : ℝ) ^ (1 / 16 : ℝ) :=
        mul_nonneg hCexp_pos.le h6_pow_pos.le
      linarith only [hpos]
    calc ‖riemannZeta z‖ = Real.exp (L ζ₀ - L 0).re * ‖Φ 0‖ := by
          have : Φ ζ₀ = riemannZeta z := by simp [Φ, hφζ₀]
          rw [← this, hexp_g]
      _ ≤ Real.exp ((1 / 16 : ℝ) * M + C_exp) * 2 :=
          mul_le_mul (Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans hgζ₀_bd))
            hΦ0_hi (norm_nonneg _) (Real.exp_pos _).le
      _ = 2 * Real.exp C_exp * (6 : ℝ) ^ (1 / 16 : ℝ) * (|z.im| + 43) ^ (1 / 16 : ℝ) := by
          rw [hexp_up]; ring
      _ ≤ 2 * Real.exp C_exp * (6 : ℝ) ^ (1 / 16 : ℝ) *
            (2 * (|z.im| + 6) ^ (1 / 16 : ℝ)) :=
          mul_le_mul_of_nonneg_left h43_2 h2C6_nonneg
      _ = (4 * Real.exp C_exp * (6 : ℝ) ^ (1 / 16 : ℝ)) * (|z.im| + 6) ^ (1 / 16 : ℝ) := by ring
      _ ≤ (6 * Real.exp C_exp * (6 : ℝ) ^ (1 / 16 : ℝ)) * (|z.im| + 6) ^ (1 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_right h46_le hz6_pow_nonneg
      _ ≤ C * (|z.im| + 6) ^ (1 / 16 : ℝ) :=
          mul_le_mul_of_nonneg_right hC_ge hz6_pow_nonneg

private lemma exists_norm_riemannZeta_and_inv_subpoly (hRH : RiemannHypothesis) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 / 2 + δ ≤ z.re → z.re ≤ 3 → 1 / 8 ≤ ‖z - 1‖ →
      ‖invZeta z‖ ≤ C * (|z.im| + 6) ^ (1 / 16 : ℝ) ∧
        ‖riemannZeta z‖ ≤ C * (|z.im| + 6) ^ (1 / 16 : ℝ) := by
  let S_comp : Set ℂ :=
    closedBall (2 : ℂ) 10 ∩ ({z : ℂ | 1 / 2 + δ ≤ z.re} ∩ {z : ℂ | 1 / 8 ≤ ‖z - 1‖})
  have hcomp : IsCompact S_comp :=
    (isCompact_closedBall (2 : ℂ) 10).inter_right
      ((isClosed_le continuous_const Complex.continuous_re).inter
        (isClosed_le continuous_const (continuous_id.sub continuous_const).norm))
  obtain ⟨C₁, hC₁⟩ := hcomp.exists_bound_of_continuousOn
    ((differentiableOn_invZeta hRH).continuousOn.mono fun z hz ↦ by
      have : 1 / 2 + δ ≤ z.re := hz.2.1; change 1 / 2 < z.re; linarith)
  obtain ⟨C₂, hC₂⟩ := hcomp.exists_bound_of_continuousOn
    (fun z hz ↦ (differentiableAt_riemannZeta (fun h1 ↦ by
      have : 1 / 8 ≤ ‖z - 1‖ := hz.2.2
      simp [h1] at this; linarith)).continuousAt.continuousWithinAt)
  obtain ⟨C₃, hC₃, hlarge⟩ := exists_norm_riemannZeta_and_inv_subpoly_large_im hRH hδ0 hδ1
  let C : ℝ := max 1 (max (max C₁ C₂) C₃)
  refine ⟨C, by positivity, fun z hz1 hz2 hz_pole ↦ ?_⟩
  by_cases him8 : |z.im| ≤ 8
  · have hmem : z ∈ S_comp := by
      refine ⟨?_, ⟨hz1, hz_pole⟩⟩; rw [mem_closedBall, Complex.dist_eq]
      have hre2 : |z.re - 2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc ‖z - 2‖ ≤ |(z - 2).re| + |(z - 2).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = |z.re - 2| + |z.im| := by simp
        _ ≤ 10 := by linarith
    have hp1 : (1 : ℝ) ≤ (|z.im| + 6) ^ (1 / 16 : ℝ) :=
      Real.one_le_rpow (by linarith [abs_nonneg z.im]) (by norm_num)
    refine ⟨?_, ?_⟩
    · calc ‖invZeta z‖ ≤ C₁ := hC₁ z hmem
        _ ≤ C := le_max_of_le_right (le_max_of_le_left (le_max_left _ _))
        _ ≤ C * (|z.im| + 6) ^ (1 / 16 : ℝ) := le_mul_of_one_le_right (by positivity) hp1
    · calc ‖riemannZeta z‖ ≤ C₂ := hC₂ z hmem
        _ ≤ C := le_max_of_le_right (le_max_of_le_left (le_max_right _ _))
        _ ≤ C * (|z.im| + 6) ^ (1 / 16 : ℝ) := le_mul_of_one_le_right (by positivity) hp1
  · push Not at him8
    obtain ⟨h1, h2⟩ := hlarge z hz1 hz2 him8
    have hC₃_le : C₃ ≤ C := le_max_of_le_right (le_max_right _ _)
    exact ⟨h1.trans (by gcongr), h2.trans (by gcongr)⟩

/-- Littlewood sub-polynomial bound for `invZeta` on $\mathrm{Re}\,z \ge 1/2 + \delta$ under RH. -/
theorem exists_norm_invZeta_subpoly (hRH : RiemannHypothesis) {δ : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : ℂ, 1 / 2 + δ ≤ z.re → z.re ≤ 3 →
      ‖invZeta z‖ ≤ C * (|z.im| + 6) ^ (1 / 16 : ℝ) := by
  have hcomp : IsCompact (closedBall (2 : ℂ) 4 ∩ {z : ℂ | 1 / 2 + δ ≤ z.re}) :=
    (isCompact_closedBall (2 : ℂ) 4).inter_right
      (isClosed_le continuous_const Complex.continuous_re)
  obtain ⟨C₀, hC₀⟩ := hcomp.exists_bound_of_continuousOn
    ((differentiableOn_invZeta hRH).continuousOn.mono fun z hz ↦ by
      have : 1 / 2 + δ ≤ z.re := hz.2; change 1 / 2 < z.re; linarith)
  obtain ⟨C₁, hC₁, h⟩ := exists_norm_riemannZeta_and_inv_subpoly hRH hδ0 hδ1
  refine ⟨max 1 (max C₀ C₁), by positivity, fun z hz1 hz2 ↦ ?_⟩
  by_cases him2 : |z.im| ≤ 2
  · have hmem : z ∈ closedBall (2 : ℂ) 4 ∩ {z : ℂ | 1 / 2 + δ ≤ z.re} := by
      refine ⟨?_, hz1⟩; rw [mem_closedBall, Complex.dist_eq]
      have hre2 : |z.re - 2| ≤ 2 := abs_le.mpr ⟨by linarith, by linarith⟩
      calc ‖z - 2‖ ≤ |(z - 2).re| + |(z - 2).im| := Complex.norm_le_abs_re_add_abs_im _
        _ = |z.re - 2| + |z.im| := by simp
        _ ≤ 4 := by linarith
    have hp1 : (1 : ℝ) ≤ (|z.im| + 6) ^ (1 / 16 : ℝ) :=
      Real.one_le_rpow (by linarith [abs_nonneg z.im]) (by norm_num)
    calc ‖invZeta z‖ ≤ C₀ := hC₀ z hmem
      _ ≤ max 1 (max C₀ C₁) := le_max_of_le_right (le_max_left _ _)
      _ ≤ max 1 (max C₀ C₁) * (|z.im| + 6) ^ (1 / 16 : ℝ) :=
            le_mul_of_one_le_right (by positivity) hp1
  · push Not at him2
    have hz_pole : 1 / 8 ≤ ‖z - 1‖ := by
      have him : |z.im| ≤ ‖z - 1‖ := by simpa using Complex.abs_im_le_norm (z - 1)
      linarith
    calc ‖invZeta z‖ ≤ C₁ * (|z.im| + 6) ^ (1 / 16 : ℝ) := (h z hz1 hz2 hz_pole).1
      _ ≤ max 1 (max C₀ C₁) * (|z.im| + 6) ^ (1 / 16 : ℝ) := by
            gcongr; exact le_max_of_le_right (le_max_right _ _)

/-- Under RH, $|\xi(1/2 + i y)| \le |\xi(1/2 + \delta + i y)|$ for all $\delta \ge 0$ and
$y \in \mathbb{R}$. -/
theorem norm_zetaEntireCompletion_le_of_riemannHypothesis (hRH : RiemannHypothesis)
    {δ : ℝ} (hδ : 0 ≤ δ) (y : ℝ) :
    ‖TauCeti.LFunctions.zetaEntireCompletion (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      ‖TauCeti.LFunctions.zetaEntireCompletion (((1 / 2 + δ : ℝ) : ℂ) + (y : ℂ) * I)‖ := by
  let ξ := TauCeti.LFunctions.zetaEntireCompletion
  let line : ℝ → ℂ := fun σ ↦ (σ : ℂ) + (y : ℂ) * I
  have hline_re : ∀ x : ℝ, (line x).re = x := fun x ↦ by
    dsimp [line]
    simp only [ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self, add_zero]
  let F : ℝ → ℝ := fun σ ↦ ‖ξ (line σ)‖ ^ 2
  have hne_right : ∀ σ : ℝ, 1 / 2 < σ → ξ (line σ) ≠ 0 := by
    intro σ hσ h0
    obtain ⟨_, hlt1, hζ0⟩ := ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero h0
    have h1 : line σ ≠ 1 := fun h ↦ by
      rw [h, one_re] at hlt1
      linarith
    have htriv : ¬∃ n : ℕ, line σ = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩
      have hre := congrArg Complex.re hn
      rw [hline_re] at hre
      simp only [neg_mul, neg_re, mul_re, re_ofNat, add_re, natCast_re, one_re, im_ofNat,
        add_im, natCast_im, one_im, add_zero, mul_zero, sub_zero] at hre
      linarith [(Nat.cast_nonneg (α := ℝ) n)]
    have hre := hRH (line σ) hζ0 htriv h1
    rw [hline_re] at hre
    linarith
  have hF_cont : ContinuousOn F (Set.Ici (1 / 2 : ℝ)) :=
    ((TauCeti.LFunctions.differentiable_zetaEntireCompletion.continuous.comp
      (by fun_prop : Continuous line)).norm.pow 2).continuousOn
  have hF_deriv : ∀ σ ∈ interior (Set.Ici (1 / 2 : ℝ)),
      HasDerivAt F (2 * RCLike.re ⟪ξ (line σ),
        deriv ξ (line σ)⟫_ℂ) σ := by
    intro σ hσ
    rw [interior_Ici] at hσ
    have hline : HasDerivAt line 1 σ := by
      simpa [line] using ((hasDerivAt_id σ).ofReal_comp.add_const ((y : ℂ) * I))
    have hcomp : HasDerivAt (fun t : ℝ ↦ ξ (line t)) (deriv ξ (line σ)) σ := by
      have h1 := HasDerivAt.comp σ
        TauCeti.LFunctions.differentiable_zetaEntireCompletion.differentiableAt.hasDerivAt hline
      rw [mul_one] at h1
      exact h1
    exact HasDerivAt.norm_sq hcomp
  have hF_diff : DifferentiableOn ℝ F (interior (Set.Ici (1 / 2 : ℝ))) := fun σ hσ ↦
    (hF_deriv σ hσ).differentiableAt.differentiableWithinAt
  have hF_nonneg : ∀ σ ∈ interior (Set.Ici (1 / 2 : ℝ)), 0 ≤ deriv F σ := by
    intro σ hσ
    rw [(hF_deriv σ hσ).deriv]
    rw [interior_Ici, Set.mem_Ioi] at hσ
    have hξ_ne : ξ (line σ) ≠ 0 := hne_right σ hσ
    have hlogd : deriv ξ (line σ) = ξ (line σ) * logDeriv ξ (line σ) := by
      rw [logDeriv_apply]; field_simp [hξ_ne]
    have hinner : RCLike.re ⟪ξ (line σ), ξ (line σ) * logDeriv ξ (line σ)⟫_ℂ =
        ‖ξ (line σ)‖ ^ 2 * (logDeriv ξ (line σ)).re := by
      simp only [RCLike.re_to_complex, RCLike.inner_apply, Complex.mul_re, Complex.mul_im,
        Complex.conj_re, Complex.conj_im, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    rw [hlogd, hinner]
    refine mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) ?_)
    rw [Nat.ExplicitPrimeAbundancy.logDeriv_zetaEntireCompletion_eq hξ_ne, Complex.mul_re]
    have hhalf_im : ((1 / 2 : ℂ)).im = 0 := by norm_num
    rw [hhalf_im, zero_mul, sub_zero]
    refine mul_nonneg (by norm_num) ?_
    have hsumm : Summable fun ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport ↦
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℂ) *
          ((line σ - (ρ : ℂ))⁻¹ + (line σ - (1 - (ρ : ℂ)))⁻¹) := by
      let s : ℂ := line σ
      have hs_re : s.re = σ := hline_re σ
      have hσ_pos : 0 < σ - 1 / 2 := by linarith
      let K : ℝ := ‖2 * s - 1‖ * max (((2 * (‖s‖ + 1)) / (σ - 1 / 2)) ^ 2) 4
      refine Summable.of_norm_bounded
        (Nat.ExplicitPrimeAbundancy.summable_zetaZeroMult_div_norm_sq.mul_left K) fun ρ ↦ ?_
      have hξρ : ξ (ρ : ℂ) = 0 :=
        Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp ρ.2
      have hstrip := ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero hξρ
      have hρ1 : (ρ : ℂ) ≠ 1 := fun h ↦ by simp [h] at hstrip
      have hρtriv : ¬∃ n : ℕ, (ρ : ℂ) = -2 * ((n : ℂ) + 1) := by
        rintro ⟨n, hn⟩
        have := congrArg Complex.re hn
        simp at this; linarith [hstrip.1, (Nat.cast_nonneg (α := ℝ) n)]
      have hρ_re : (ρ : ℂ).re = 1 / 2 := hRH (ρ : ℂ) hstrip.2.2 hρtriv hρ1
      have hρ_ne0 : (ρ : ℂ) ≠ 0 := fun h ↦ by simp [h] at hstrip
      have hsub1_re : (s - (ρ : ℂ)).re = σ - 1 / 2 := by rw [sub_re, hs_re, hρ_re]
      have hsub2_re : (s - (1 - (ρ : ℂ))).re = σ - 1 / 2 := by
        rw [sub_re, sub_re, one_re, hs_re, hρ_re]; ring
      have hsub1_ne : s - (ρ : ℂ) ≠ 0 := fun h ↦ by
        have hre := congrArg Complex.re h; rw [hsub1_re, zero_re] at hre; linarith
      have hsub2_ne : s - (1 - (ρ : ℂ)) ≠ 0 := fun h ↦ by
        have hre := congrArg Complex.re h; rw [hsub2_re, zero_re] at hre; linarith
      have hadd_inv : (s - (ρ : ℂ))⁻¹ + (s - (1 - (ρ : ℂ)))⁻¹ =
          (2 * s - 1) / ((s - (ρ : ℂ)) * (s - (1 - (ρ : ℂ)))) := by
        field_simp [hsub1_ne, hsub2_ne]; ring
      have hlow1 : σ - 1 / 2 ≤ ‖s - (ρ : ℂ)‖ := hsub1_re ▸ Complex.re_le_norm _
      have hlow2 : σ - 1 / 2 ≤ ‖s - (1 - (ρ : ℂ))‖ := hsub2_re ▸ Complex.re_le_norm _
      have hinv_prod : ‖(s - (ρ : ℂ)) * (s - (1 - (ρ : ℂ)))‖⁻¹ ≤
          max (((2 * (‖s‖ + 1)) / (σ - 1 / 2)) ^ 2) 4 / ‖(ρ : ℂ)‖ ^ 2 := by
        have hρ_sq_pos : 0 < ‖(ρ : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hρ_ne0)
        rcases le_or_gt ‖(ρ : ℂ)‖ (2 * (‖s‖ + 1)) with hsmall | hbig
        · have hprod_pos : 0 < ‖(s - (ρ : ℂ)) * (s - (1 - (ρ : ℂ)))‖ := by
            rw [norm_mul]; positivity
          have h1 : ‖(s - (ρ : ℂ)) * (s - (1 - (ρ : ℂ)))‖⁻¹ ≤ ((σ - 1 / 2) ^ 2)⁻¹ := by
            rw [inv_le_inv₀ hprod_pos (sq_pos_of_pos hσ_pos), norm_mul]; nlinarith
          have h2 : ‖(ρ : ℂ)‖ ^ 2 ≤ (2 * (‖s‖ + 1)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hsmall 2
          calc ‖(s - (ρ : ℂ)) * (s - (1 - (ρ : ℂ)))‖⁻¹
              ≤ ((σ - 1 / 2) ^ 2)⁻¹ := h1
            _ ≤ ((2 * (‖s‖ + 1)) / (σ - 1 / 2)) ^ 2 / ‖(ρ : ℂ)‖ ^ 2 := by
                rw [le_div_iff₀ hρ_sq_pos, div_pow]
                calc ((σ - 1 / 2) ^ 2)⁻¹ * ‖(ρ : ℂ)‖ ^ 2
                    ≤ ((σ - 1 / 2) ^ 2)⁻¹ * (2 * (‖s‖ + 1)) ^ 2 := by gcongr
                  _ = (2 * (‖s‖ + 1)) ^ 2 / (σ - 1 / 2) ^ 2 := by ring
            _ ≤ max (((2 * (‖s‖ + 1)) / (σ - 1 / 2)) ^ 2) 4 / ‖(ρ : ℂ)‖ ^ 2 := by
                gcongr; exact le_max_left _ _
        · have hb1 : ‖(ρ : ℂ)‖ / 2 ≤ ‖s - (ρ : ℂ)‖ := by
            have htri := norm_sub_norm_le (ρ : ℂ) s
            rw [norm_sub_rev] at htri; linarith [norm_nonneg s]
          have hb2 : ‖(ρ : ℂ)‖ / 2 ≤ ‖s - (1 - (ρ : ℂ))‖ := by
            have htri := norm_sub_norm_le (ρ : ℂ) (1 - s)
            have heq : (ρ : ℂ) - (1 - s) = s - (1 - (ρ : ℂ)) := by ring
            have h1s : ‖1 - s‖ ≤ ‖s‖ + 1 :=
              (norm_sub_le (1 : ℂ) s).trans (by simp [add_comm])
            rw [heq] at htri; linarith
          have hge : (1 / 4 : ℝ) * ‖(ρ : ℂ)‖ ^ 2 ≤ ‖(s - (ρ : ℂ)) * (s - (1 - (ρ : ℂ)))‖ := by
            rw [norm_mul]; nlinarith [norm_nonneg (ρ : ℂ)]
          calc ‖(s - (ρ : ℂ)) * (s - (1 - (ρ : ℂ)))‖⁻¹
              ≤ ((1 / 4 : ℝ) * ‖(ρ : ℂ)‖ ^ 2)⁻¹ :=
                inv_anti₀ (by positivity) hge
            _ = 4 / ‖(ρ : ℂ)‖ ^ 2 := by ring
            _ ≤ max (((2 * (‖s‖ + 1)) / (σ - 1 / 2)) ^ 2) 4 / ‖(ρ : ℂ)‖ ^ 2 := by
                gcongr; exact le_max_right _ _
      rw [hadd_inv, norm_mul, Complex.norm_natCast, norm_div, div_eq_mul_inv]
      calc (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
            (‖2 * s - 1‖ * ‖(s - (ρ : ℂ)) * (s - (1 - (ρ : ℂ)))‖⁻¹)
          ≤ (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
              (‖2 * s - 1‖ * (max (((2 * (‖s‖ + 1)) / (σ - 1 / 2)) ^ 2) 4 / ‖(ρ : ℂ)‖ ^ 2)) := by
            gcongr
        _ = K * ((Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) / ‖(ρ : ℂ)‖ ^ 2) := by
            dsimp [K]; ring
    rw [Complex.re_tsum hsumm]
    refine tsum_nonneg fun ρ ↦ ?_
    have hξρ : ξ (ρ : ℂ) = 0 := Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp ρ.2
    have hstrip := ExplicitPrimeAbundancy.zero_strip_of_zetaEntireCompletion_eq_zero hξρ
    have hρ1 : (ρ : ℂ) ≠ 1 := fun h ↦ by simp [h] at hstrip
    have hρtriv : ¬∃ n : ℕ, (ρ : ℂ) = -2 * ((n : ℂ) + 1) := by
      rintro ⟨n, hn⟩
      have := congrArg Complex.re hn
      simp at this; linarith [hstrip.1, (Nat.cast_nonneg (α := ℝ) n)]
    have hρ_re : (ρ : ℂ).re = 1 / 2 := hRH (ρ : ℂ) hstrip.2.2 hρtriv hρ1
    rw [Complex.mul_re, Complex.natCast_im, zero_mul, sub_zero, Complex.add_re,
      Complex.inv_re, Complex.inv_re]
    refine mul_nonneg (Nat.cast_nonneg _) (add_nonneg ?_ ?_)
    · refine div_nonneg ?_ (Complex.normSq_nonneg _)
      rw [sub_re, hline_re, hρ_re]; linarith
    · refine div_nonneg ?_ (Complex.normSq_nonneg _)
      rw [sub_re, sub_re, one_re, hline_re, hρ_re]; linarith
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (1 / 2 : ℝ)) hF_cont hF_diff hF_nonneg
  have hsq : F (1 / 2) ≤ F (1 / 2 + δ) :=
    hmono (by simp : (1 / 2 : ℝ) ∈ Set.Ici (1 / 2)) (by simp [hδ]) (by linarith)
  dsimp [F] at hsq
  nlinarith [norm_nonneg (ξ (line (1 / 2))), norm_nonneg (ξ (line (1 / 2 + δ)))]

private lemma exists_norm_Gamma_le_on_strip (a b : ℝ) :
    ∃ C > 0, ∃ T ≥ 1, ∀ s : ℂ, s.re ∈ Set.Icc a b → T ≤ |s.im| →
      ‖Complex.Gamma s‖ ≤ C * |s.im| ^ (s.re - 1 / 2) * Real.exp (-(Real.pi / 2) * |s.im|) := by
  obtain ⟨C₀, T₀, hS⟩ := TauCeti.exists_abs_log_norm_Gamma_vertical_sub_le a b
  refine ⟨Real.exp 1 * Real.sqrt (2 * Real.pi), by positivity, max 1 (max T₀ |C₀|),
    le_max_left _ _, fun s hs ht ↦ ?_⟩
  have hT₀ : T₀ ≤ |s.im| := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have hC₀ : |C₀| ≤ |s.im| := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have ht_pos : 0 < |s.im| := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans ht)
  have hΓ_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero fun m hm ↦ by
    have him := congrArg Complex.im hm
    simp only [neg_im, natCast_im, neg_zero] at him
    exact (abs_pos.mp ht_pos) him
  have hlog := (abs_le.mp (hS s hs hT₀)).2
  have hdiv : C₀ / |s.im| ≤ 1 := by
    rw [div_le_one ht_pos]
    exact (le_abs_self C₀).trans hC₀
  have hlog_le : Real.log ‖Complex.Gamma s‖ ≤
      1 + Real.log (2 * Real.pi) / 2 + (s.re - 1 / 2) * Real.log |s.im| +
        (-(Real.pi / 2) * |s.im|) := by linarith
  have hsqrt : Real.exp (Real.log (2 * Real.pi) / 2) = Real.sqrt (2 * Real.pi) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
    congr 1; ring
  calc ‖Complex.Gamma s‖
      = Real.exp (Real.log ‖Complex.Gamma s‖) := (Real.exp_log (norm_pos_iff.mpr hΓ_ne)).symm
    _ ≤ Real.exp (1 + Real.log (2 * Real.pi) / 2 + (s.re - 1 / 2) * Real.log |s.im| +
          (-(Real.pi / 2) * |s.im|)) := Real.exp_le_exp.mpr hlog_le
    _ = (Real.exp 1 * Real.exp (Real.log (2 * Real.pi) / 2)) *
          Real.exp ((s.re - 1 / 2) * Real.log |s.im|) * Real.exp (-(Real.pi / 2) * |s.im|) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_add]
    _ = Real.exp 1 * Real.sqrt (2 * Real.pi) * |s.im| ^ (s.re - 1 / 2) *
          Real.exp (-(Real.pi / 2) * |s.im|) := by
        rw [hsqrt, Real.rpow_def_of_pos ht_pos, mul_comm (Real.log |s.im|)]

private lemma exists_norm_Gamma_ge_on_line (σ : ℝ) :
    ∃ T ≥ 1, ∀ t : ℝ, T ≤ |t| →
      Real.sqrt (Real.pi / 2) * |t| ^ (σ - 1 / 2) * Real.exp (-(Real.pi / 2) * |t|) ≤
        ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ := by
  obtain ⟨C₀, T₀, hS⟩ := TauCeti.exists_abs_log_norm_Gamma_vertical_sub_le σ σ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨max 1 (max T₀ (|C₀| / Real.log 2)), le_max_left _ _, fun t ht ↦ ?_⟩
  have hT₀ : T₀ ≤ |t| := (le_max_left _ _).trans ((le_max_right _ _).trans ht)
  have hC₀ : |C₀| / Real.log 2 ≤ |t| := (le_max_right _ _).trans ((le_max_right _ _).trans ht)
  have ht_pos : 0 < |t| := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans ht)
  let s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hΓ_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero fun m hm ↦ by
    have him := congrArg Complex.im hm
    rw [hs_im] at him
    simp only [neg_im, natCast_im, neg_zero] at him
    exact (abs_pos.mp ht_pos) him
  have hlog := (abs_le.mp (hS s (by rw [hs_re]; exact Set.left_mem_Icc.mpr le_rfl)
    (by rwa [hs_im]))).1
  rw [hs_re, hs_im] at hlog
  have hdiv : C₀ / |t| ≤ Real.log 2 := by
    rw [div_le_iff₀ ht_pos]
    have h1 : |C₀| ≤ Real.log 2 * |t| := by
      rwa [div_le_iff₀ hlog2_pos, mul_comm] at hC₀
    exact (le_abs_self C₀).trans h1
  have hlog_ge : (Real.log (2 * Real.pi) / 2 - Real.log 2) +
      (σ - 1 / 2) * Real.log |t| + (-(Real.pi / 2) * |t|) ≤ Real.log ‖Complex.Gamma s‖ := by
    linarith
  have hsqrt : Real.exp (Real.log (2 * Real.pi) / 2 - Real.log 2) = Real.sqrt (Real.pi / 2) := by
    rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    have h1 : Real.exp (Real.log (2 * Real.pi) / 2) = Real.sqrt (2 * Real.pi) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
      congr 1; ring
    rw [h1]
    have hsq : (Real.sqrt (2 * Real.pi) / 2) ^ 2 = Real.pi / 2 := by
      rw [div_pow, Real.sq_sqrt (by positivity)]; ring
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ Real.sqrt (2 * Real.pi) / 2), hsq]
  calc Real.sqrt (Real.pi / 2) * |t| ^ (σ - 1 / 2) * Real.exp (-(Real.pi / 2) * |t|)
      = Real.exp (Real.log (2 * Real.pi) / 2 - Real.log 2) *
          Real.exp ((σ - 1 / 2) * Real.log |t|) * Real.exp (-(Real.pi / 2) * |t|) := by
        rw [hsqrt, Real.rpow_def_of_pos ht_pos, mul_comm (Real.log |t|)]
    _ = Real.exp ((Real.log (2 * Real.pi) / 2 - Real.log 2) +
          (σ - 1 / 2) * Real.log |t| + (-(Real.pi / 2) * |t|)) := by
        rw [Real.exp_add, Real.exp_add]
    _ ≤ Real.exp (Real.log ‖Complex.Gamma s‖) := Real.exp_le_exp.mpr hlog_ge
    _ = ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ := Real.exp_log (norm_pos_iff.mpr hΓ_ne)

/-- Under RH, the critical-line ratio $\|\zeta(1/2 + i y) / \zeta(1/2 + \delta + i y)\|$ is
uniformly bounded by $C (|y| + 2)^{1/16}$ for all $0 < \delta \le 1/8$ and $y \in \mathbb{R}$. -/
theorem exists_norm_riemannZeta_div_shift_le_of_riemannHypothesis (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 8 → ∀ y : ℝ,
      ‖riemannZeta (((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I) /
        riemannZeta (((1 / 2 + δ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ C * (|y| + 2) ^ (1 / 16 : ℝ) := by
  obtain ⟨C_hi, hC_hi, T₁, hT₁, hΓ_hi⟩ :=
    exists_norm_Gamma_le_on_strip (1 / 4 : ℝ) (5 / 16 : ℝ)
  obtain ⟨T₂, hT₂, hΓ_lo⟩ := exists_norm_Gamma_ge_on_line (1 / 4 : ℝ)
  let T₀ : ℝ := max T₁ T₂
  have hT₀_ge1 : 1 ≤ T₀ := le_trans hT₁ (le_max_left T₁ T₂)
  let box : Set (ℝ × ℝ) := Set.Icc (1 / 4 : ℝ) (5 / 16 : ℝ) ×ˢ Set.Icc (-T₀) T₀
  have hΓ_cont_pos : ContinuousOn Complex.Gamma {z : ℂ | ∀ k : ℕ, z ≠ -(k : ℂ)} := fun z hz ↦
    (Complex.differentiableAt_Gamma z hz).continuousAt.continuousWithinAt
  have hbox_cont : ContinuousOn (fun p : ℝ × ℝ ↦ Complex.Gamma ((p.1 : ℂ) + (p.2 : ℂ) * I)) box :=
    hΓ_cont_pos.comp
      ((Complex.continuous_ofReal.comp continuous_fst).add
        ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
      fun p hp k hk ↦ by
        have hre := congrArg Complex.re hk
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        simp at hre; linarith [hp.1.1]
  obtain ⟨M_top, hM_top⟩ :=
    (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hbox_cont
  have hbot_cont : ContinuousOn (fun t : ℝ ↦ ‖Complex.Gamma (((1 / 4 : ℝ) : ℂ) + (t : ℂ) * I)‖)
      (Set.Icc (-T₀) T₀) :=
    ContinuousOn.norm (hΓ_cont_pos.comp
      (continuous_const.add
        ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)).continuousOn
      fun t _ k hk ↦ by
        have hre := congrArg Complex.re hk
        have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        simp at hre; linarith)
  obtain ⟨t_min, ht_min, hm_bot⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, by simp; linarith⟩ hbot_cont
  let m_bot : ℝ := ‖Complex.Gamma (((1 / 4 : ℝ) : ℂ) + (t_min : ℂ) * I)‖
  have hm_bot_pos : 0 < m_bot := norm_pos_iff.mpr
    (Complex.Gamma_ne_zero_of_re_pos (by simp))
  let C_Γ : ℝ := max (C_hi / Real.sqrt (Real.pi / 2)) (max 1 M_top / m_bot)
  have hC_Γ_pos : 0 < C_Γ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨9 * C_Γ, by positivity, fun {δ} hδ0 hδ1 y ↦ ?_⟩
  let s₀ : ℂ := ((1 / 2 : ℝ) : ℂ) + (y : ℂ) * I
  let s₁ : ℂ := ((1 / 2 + δ : ℝ) : ℂ) + (y : ℂ) * I
  have hs₀_1 : s₀ ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [s₀] at this
  have hs₁_1 : s₁ ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [s₁] at this; linarith
  have hs₀_even : ∀ n : ℕ, s₀ ≠ -(2 * n) := fun n h ↦ by
    have := congrArg Complex.re h; simp [s₀] at this; linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have hs₁_even : ∀ n : ℕ, s₁ ≠ -(2 * n) := fun n h ↦ by
    have := congrArg Complex.re h; simp [s₁] at this; linarith [(Nat.cast_nonneg (α := ℝ) n)]
  have hs₀_ne : s₀ ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s₀] at this
  have hs₁_ne : s₁ ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [s₁] at this; linarith
  have hs₀_sub1 : s₀ - 1 ≠ 0 := sub_ne_zero.mpr hs₀_1
  have hs₁_sub1 : s₁ - 1 ≠ 0 := sub_ne_zero.mpr hs₁_1
  have hΓR₀ : Complex.Gammaℝ s₀ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s₀])
  have hΓR₁ : Complex.Gammaℝ s₁ ≠ 0 := Complex.Gammaℝ_ne_zero_of_re_pos (by simp [s₁]; linarith)
  have hζ₁_ne : riemannZeta s₁ ≠ 0 :=
    riemannZeta_ne_zero_of_half_lt_re hRH (by simp [s₁]; linarith) hs₁_1
  have hξ₀ := Complex.zetaEntireCompletion_eq_mul_riemannZeta hs₀_even hs₀_1
  have hξ₁ := Complex.zetaEntireCompletion_eq_mul_riemannZeta hs₁_even hs₁_1
  have hξ₁_ne : TauCeti.LFunctions.zetaEntireCompletion s₁ ≠ 0 := by
    rw [hξ₁]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs₁_ne hs₁_sub1) hΓR₁) hζ₁_ne
  have hΓ₀_ne : Complex.Gamma (s₀ / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [s₀])
  have hΓ₁_ne : Complex.Gamma (s₁ / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp [s₁]; linarith)
  have hratio_eq : riemannZeta s₀ / riemannZeta s₁ =
      (TauCeti.LFunctions.zetaEntireCompletion s₀ / TauCeti.LFunctions.zetaEntireCompletion s₁) *
      ((s₁ * (s₁ - 1)) / (s₀ * (s₀ - 1))) *
      ((Real.pi : ℂ) ^ (-s₁ / 2) / (Real.pi : ℂ) ^ (-s₀ / 2)) *
      (Complex.Gamma (s₁ / 2) / Complex.Gamma (s₀ / 2)) := by
    have hΓR₀_eq : Complex.Gammaℝ s₀ = (Real.pi : ℂ) ^ (-s₀ / 2) * Complex.Gamma (s₀ / 2) :=
      Complex.Gammaℝ_def s₀
    have hΓR₁_eq : Complex.Gammaℝ s₁ = (Real.pi : ℂ) ^ (-s₁ / 2) * Complex.Gamma (s₁ / 2) :=
      Complex.Gammaℝ_def s₁
    have hπ₀ : (Real.pi : ℂ) ^ (-s₀ / 2) ≠ 0 := by
      rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')]
      exact Complex.exp_ne_zero _
    rw [hξ₀, hξ₁, hΓR₀_eq, hΓR₁_eq]
    field_simp [hs₀_ne, hs₁_ne, hs₀_sub1, hs₁_sub1, hζ₁_ne, hΓ₀_ne, hΓ₁_ne, hπ₀]
  have hξ_bound : ‖TauCeti.LFunctions.zetaEntireCompletion s₀ /
      TauCeti.LFunctions.zetaEntireCompletion s₁‖ ≤ 1 := by
    rw [norm_div, div_le_one (norm_pos_iff.mpr hξ₁_ne)]
    exact norm_zetaEntireCompletion_le_of_riemannHypothesis hRH hδ0.le y
  have hpoly_bound : ‖(s₁ * (s₁ - 1)) / (s₀ * (s₀ - 1))‖ ≤ 9 := by
    have hs₁_up : ‖s₁‖ ≤ |y| + 1 := by
      calc ‖s₁‖ ≤ ‖((1 / 2 + δ : ℝ) : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
        _ = |1 / 2 + δ| + |y| := by rw [Complex.norm_real, norm_mul, Complex.norm_real,
            Complex.norm_I, mul_one]; rfl
        _ ≤ |y| + 1 := by rw [abs_of_pos (by linarith)]; linarith
    have hs₁_sub_up : ‖s₁ - 1‖ ≤ |y| + 1 := by
      have heq : s₁ - 1 = ((δ - 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I := by dsimp [s₁]; push_cast; ring
      rw [heq]
      calc ‖((δ - 1 / 2 : ℝ) : ℂ) + (y : ℂ) * I‖
          ≤ ‖((δ - 1 / 2 : ℝ) : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
        _ = |δ - 1 / 2| + |y| := by rw [Complex.norm_real, norm_mul, Complex.norm_real,
            Complex.norm_I, mul_one]; rfl
        _ ≤ |y| + 1 := by rw [abs_of_neg (by linarith)]; linarith
    have hs₀_lo : (|y| + 1) / 3 ≤ ‖s₀‖ := by
      have hre : (1 / 2 : ℝ) ≤ ‖s₀‖ := by
        simpa [s₀] using Complex.abs_re_le_norm s₀
      have him : |y| ≤ ‖s₀‖ := by
        simpa [s₀] using Complex.abs_im_le_norm s₀
      linarith
    have hs₀_sub_lo : (|y| + 1) / 3 ≤ ‖s₀ - 1‖ := by
      have heq : s₀ - 1 = ((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I := by dsimp [s₀]; push_cast; ring
      have hre : (1 / 2 : ℝ) ≤ ‖s₀ - 1‖ := by
        rw [heq]
        have h1 := Complex.abs_re_le_norm (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
        simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
          add_zero] at h1
        rw [abs_of_neg (by norm_num : (-1 / 2 : ℝ) < 0)] at h1
        linarith
      have him : |y| ≤ ‖s₀ - 1‖ := by
        rw [heq]; simpa using Complex.abs_im_le_norm (((-1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)
      linarith
    rw [norm_div, norm_mul, norm_mul, div_le_iff₀ (mul_pos (norm_pos_iff.mpr hs₀_ne)
      (norm_pos_iff.mpr hs₀_sub1))]
    have hy_nonneg : 0 ≤ (|y| + 1) / 3 := by positivity
    calc ‖s₁‖ * ‖s₁ - 1‖ ≤ (|y| + 1) * (|y| + 1) := by gcongr
      _ = 9 * (((|y| + 1) / 3) * ((|y| + 1) / 3)) := by ring
      _ ≤ 9 * (‖s₀‖ * ‖s₀ - 1‖) := by gcongr
  have hpi_bound : ‖(Real.pi : ℂ) ^ (-s₁ / 2) / (Real.pi : ℂ) ^ (-s₀ / 2)‖ ≤ 1 := by
    rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos,
      div_le_one (Real.rpow_pos_of_pos Real.pi_pos _)]
    refine Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) ?_
    simp [s₀, s₁]; linarith
  have hΓ_bound : ‖Complex.Gamma (s₁ / 2) / Complex.Gamma (s₀ / 2)‖ ≤
      C_Γ * (|y| + 2) ^ (1 / 16 : ℝ) := by
    rw [norm_div]
    have hs₀_div : s₀ / 2 = ((1 / 4 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I := by
      dsimp [s₀]; push_cast; ring
    have hs₁_div : s₁ / 2 = ((1 / 4 + δ / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I := by
      dsimp [s₁]; push_cast; ring
    have hy2_le : |y| + 2 ≥ 1 := by linarith [abs_nonneg y]
    have hp_ge1 : (1 : ℝ) ≤ (|y| + 2) ^ (1 / 16 : ℝ) :=
      Real.one_le_rpow hy2_le (by norm_num)
    rcases le_or_gt T₀ |y / 2| with hbig | hsmall
    · have hT₁_le : T₁ ≤ |(s₁ / 2).im| := by
        rw [hs₁_div]
        simp only [add_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im, mul_one, zero_add,
          add_zero]
        exact (le_max_left T₁ T₂).trans hbig
      have hre_mem : (s₁ / 2).re ∈ Set.Icc (1 / 4 : ℝ) (5 / 16 : ℝ) := by
        rw [hs₁_div]; simp; constructor <;> linarith
      have hhi := hΓ_hi (s₁ / 2) hre_mem hT₁_le
      have hlo := hΓ_lo (y / 2) ((le_max_right T₁ T₂).trans hbig)
      rw [hs₁_div] at hhi
      rw [hs₀_div, hs₁_div]
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add] at hhi
      have hy_half_ge1 : 1 ≤ |y / 2| := hT₀_ge1.trans hbig
      have hy_half_pos : 0 < |y / 2| := by linarith
      have hexp_pos : 0 < Real.exp (-(Real.pi / 2) * |y / 2|) := Real.exp_pos _
      have hrpow_id : |y / 2| ^ (1 / 4 + δ / 2 - 1 / 2) =
          |y / 2| ^ (δ / 2) * |y / 2| ^ ((1 / 4 : ℝ) - 1 / 2) := by
        rw [← Real.rpow_add hy_half_pos]; congr 1; ring
      have hrpow_le : |y / 2| ^ (δ / 2) ≤ (|y| + 2) ^ (1 / 16 : ℝ) := by
        calc |y / 2| ^ (δ / 2) ≤ |y / 2| ^ (1 / 16 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hy_half_ge1 (by linarith)
          _ ≤ (|y| + 2) ^ (1 / 16 : ℝ) :=
              Real.rpow_le_rpow (abs_nonneg _) (by
                rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
                linarith [abs_nonneg y]) (by norm_num)
      have hden_pos : 0 < Real.sqrt (Real.pi / 2) * |y / 2| ^ ((1 / 4 : ℝ) - 1 / 2) *
          Real.exp (-(Real.pi / 2) * |y / 2|) := by positivity
      calc ‖Complex.Gamma (((1 / 4 + δ / 2 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I)‖ /
            ‖Complex.Gamma (((1 / 4 : ℝ) : ℂ) + ((y / 2 : ℝ) : ℂ) * I)‖
          ≤ (C_hi * |y / 2| ^ (1 / 4 + δ / 2 - 1 / 2) * Real.exp (-(Real.pi / 2) * |y / 2|)) /
              (Real.sqrt (Real.pi / 2) * |y / 2| ^ ((1 / 4 : ℝ) - 1 / 2) *
                Real.exp (-(Real.pi / 2) * |y / 2|)) :=
            div_le_div₀ (by positivity) hhi hden_pos hlo
        _ = (C_hi / Real.sqrt (Real.pi / 2)) * |y / 2| ^ (δ / 2) := by
            rw [hrpow_id]
            have hr1 : |y / 2| ^ ((1 / 4 : ℝ) - 1 / 2) ≠ 0 :=
              (Real.rpow_pos_of_pos hy_half_pos _).ne'
            have hr2 : Real.sqrt (Real.pi / 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
            field_simp [hr1, hr2, hexp_pos.ne']
        _ ≤ C_Γ * (|y| + 2) ^ (1 / 16 : ℝ) := by
            gcongr; exact le_max_left _ _
    · have hy2_mem : y / 2 ∈ Set.Icc (-T₀) T₀ := abs_le.mp hsmall.le
      have hp_mem : (1 / 4 + δ / 2, y / 2) ∈ box :=
        ⟨⟨by linarith, by linarith⟩, hy2_mem⟩
      have htop : ‖Complex.Gamma (s₁ / 2)‖ ≤ max 1 M_top := by
        rw [hs₁_div]; exact (hM_top _ hp_mem).trans (le_max_right 1 M_top)
      have hbot : m_bot ≤ ‖Complex.Gamma (s₀ / 2)‖ := by
        rw [hs₀_div]; exact hm_bot hy2_mem
      calc ‖Complex.Gamma (s₁ / 2)‖ / ‖Complex.Gamma (s₀ / 2)‖
          ≤ max 1 M_top / m_bot := div_le_div₀ (by positivity) htop hm_bot_pos hbot
        _ ≤ C_Γ * 1 := by rw [mul_one]; exact le_max_right _ _
        _ ≤ C_Γ * (|y| + 2) ^ (1 / 16 : ℝ) := by gcongr
  rw [hratio_eq, norm_mul, norm_mul, norm_mul]
  calc ‖TauCeti.LFunctions.zetaEntireCompletion s₀ /
          TauCeti.LFunctions.zetaEntireCompletion s₁‖ *
        ‖(s₁ * (s₁ - 1)) / (s₀ * (s₀ - 1))‖ *
        ‖(Real.pi : ℂ) ^ (-s₁ / 2) / (Real.pi : ℂ) ^ (-s₀ / 2)‖ *
        ‖Complex.Gamma (s₁ / 2) / Complex.Gamma (s₀ / 2)‖
      ≤ 1 * 9 * 1 * (C_Γ * (|y| + 2) ^ (1 / 16 : ℝ)) := by gcongr
    _ = 9 * C_Γ * (|y| + 2) ^ (1 / 16 : ℝ) := by ring

end Papers.arxiv_2610_03568

end
