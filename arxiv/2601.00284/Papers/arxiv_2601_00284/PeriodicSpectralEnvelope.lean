module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neda Mohammadi, Soham Sarkar, Piotr
   Kokoszka, "Deep learning estimation of the spectral density of functional time series on
   large domains", arXiv:2601.00284 (v1), https://arxiv.org/abs/2601.00284. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Smooth Periodic Lower Envelopes and Uniform Trigonometric Approximation

This module constructs smooth ($C^\infty$) $2\pi$-periodic nonnegative lower spectral envelopes
used in the proof of Proposition 2 to ensure that spectral-filter weight
functions vanish smoothly near spectral zeros and retain absolutely summable Fourier coefficients,
along with uniform (and parity-preserving real-coefficient) trigonometric polynomial approximation
on $\mathbb{R} / 2\pi\mathbb{Z}$.

## Main declarations

* `exists_periodic_c2_lower_envelope`: constructs a $C^\infty$ $2\pi$-periodic lower envelope
  $0 \le P \le \lambda$ vanishing whenever $\lambda(\theta) \le \eta/2$, preserving even
  symmetry $\lambda(-\theta) = \lambda(\theta)$, and satisfying
  $\int_{-\pi}^\pi (\lambda(\theta) - P(\theta)) \, d\theta < \delta$.
* `summable_integral_exp_mul_of_smooth_periodic`: $O(|h|^{-2})$ decay and absolute summability
  of the Fourier coefficients of $C^\infty$ $2\pi$-periodic functions.
* `exists_uniform_trigPoly_approx_periodic`: uniform trigonometric polynomial approximation of
  continuous $2\pi$-periodic functions, with real coefficients when even.

## Source correspondence

* `spectral_NN.tex` (Proposition C.1, lines 1591–1708;
  Appendix C spectral-filter regularity infrastructure).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_00284

open MeasureTheory Complex Filter
open scoped Topology BigOperators Convolution

private theorem neg_pi_le_pi_pe : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
private theorem two_pi_pos_pe : (0 : ℝ) < 2 * Real.pi := mul_pos two_pos Real.pi_pos
private theorem two_pi_ne_zero_c_pe : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
  exact_mod_cast two_pi_pos_pe.ne'

private theorem exists_uniform_modulus_periodic {f : ℝ → ℝ} (hf_cont : Continuous f)
    (hf_per : Function.Periodic f (2 * Real.pi)) {η : ℝ} (hη : 0 < η) :
    ∃ r : ℝ, 0 < r ∧ r ≤ Real.pi ∧
      ∀ θ φ : ℝ, |θ - φ| < r → |f θ - f φ| < η := by
  have hc : IsCompact (Set.Icc (-2 * Real.pi) (2 * Real.pi)) := isCompact_Icc
  obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
    (hc.uniformContinuousOn_of_continuous hf_cont.continuousOn) η hη
  refine ⟨min δ Real.pi, lt_min hδ Real.pi_pos, min_le_right _ _, fun θ φ hlt ↦ ?_⟩
  let k : ℤ := Int.floor ((θ + Real.pi) / (2 * Real.pi))
  let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  let φ' : ℝ := φ - (k : ℝ) * (2 * Real.pi)
  have hk_lo : (k : ℝ) ≤ (θ + Real.pi) / (2 * Real.pi) := Int.floor_le _
  have hk_hi : (θ + Real.pi) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hθ'_lo : -Real.pi ≤ θ' := by
    have h1 := (le_div_iff₀ two_pi_pos_pe).mp hk_lo; dsimp only [θ']; linarith
  have hθ'_hi : θ' < Real.pi := by
    have h1 := (div_lt_iff₀ two_pi_pos_pe).mp hk_hi; dsimp only [θ']; linarith
  have hθ'_mem : θ' ∈ Set.Icc (-2 * Real.pi) (2 * Real.pi) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hdiff : |θ' - φ'| < min δ Real.pi := by
    simpa only [θ', φ', sub_sub_sub_cancel_right] using hlt
  have hφ'_mem : φ' ∈ Set.Icc (-2 * Real.pi) (2 * Real.pi) := by
    obtain ⟨ha, hb⟩ := abs_lt.mp (hdiff.trans_le (min_le_right _ _))
    exact ⟨by linarith, by linarith⟩
  have hfθ : f θ = f θ' := by
    rw [show θ = θ' + (k : ℝ) * (2 * Real.pi) by dsimp only [θ']; ring,
      hf_per.int_mul k θ']
  have hfφ : f φ = f φ' := by
    rw [show φ = φ' + (k : ℝ) * (2 * Real.pi) by dsimp only [φ']; ring,
      hf_per.int_mul k φ']
  rw [hfθ, hfφ, ← Real.dist_eq]
  exact huc θ' hθ'_mem φ' hφ'_mem
    (by rw [Real.dist_eq]; exact hdiff.trans_le (min_le_left _ _))

/-- Smooth $2\pi$-periodic lower envelope of a nonnegative continuous $2\pi$-periodic density
`lam`: constructs $P \in C^\infty$, $2\pi$-periodic, with $0 \le P \le \lambda$, $P = 0$ on
$\{\lambda \le \eta/2\}$, $\int_{-\pi}^\pi (\lambda - P) < \delta$, and even parity whenever
`lam` is even. -/
theorem exists_periodic_c2_lower_envelope {lam : ℝ → ℝ} (hcont : Continuous lam)
    (hper : Function.Periodic lam (2 * Real.pi)) (hnn : ∀ θ, 0 ≤ lam θ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (P : ℝ → ℝ) (η : ℝ), 0 < η ∧ ContDiff ℝ (⊤ : ℕ∞) P ∧
      Function.Periodic P (2 * Real.pi) ∧ (∀ θ, 0 ≤ P θ) ∧ (∀ θ, P θ ≤ lam θ) ∧
      (∀ θ, lam θ ≤ η / 2 → P θ = 0) ∧
      (∀ θ, lam θ - P θ ≤ 3 * η / 2) ∧
      (∫ θ in (-Real.pi)..Real.pi, (lam θ - P θ)) < δ ∧
      ((∀ θ, lam (-θ) = lam θ) → ∀ θ, P (-θ) = P θ) := by
  let η : ℝ := δ / (4 * Real.pi + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨r, hr_pos, -, hmod⟩ := exists_uniform_modulus_periodic hcont hper (half_pos hη)
  let f₁ : ℝ → ℝ := fun θ ↦ max (lam θ - η) 0
  have hf₁_cont : Continuous f₁ := by dsimp [f₁]; fun_prop
  have hf₁_per : Function.Periodic f₁ (2 * Real.pi) := fun θ ↦ by simp [f₁, hper θ]
  have hf₁_nn (θ : ℝ) : 0 ≤ f₁ θ := le_max_right _ _
  have hf₁_bdd : ∃ B : ℝ, ∀ θ : ℝ, ‖f₁ θ‖ ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hf₁_cont.continuousOn (s := Set.Icc (-Real.pi) Real.pi))
    refine ⟨B, fun θ ↦ ?_⟩
    let k : ℤ := Int.floor ((θ + Real.pi) / (2 * Real.pi))
    let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have h1 := (le_div_iff₀ two_pi_pos_pe).mp (Int.floor_le ((θ + Real.pi) / (2 * Real.pi)))
    have h2 := (div_lt_iff₀ two_pi_pos_pe).mp
      (Int.lt_floor_add_one ((θ + Real.pi) / (2 * Real.pi)))
    have hmem : θ' ∈ Set.Icc (-Real.pi) Real.pi :=
      ⟨by dsimp only [θ']; linarith, by dsimp only [θ']; linarith⟩
    rw [show θ = θ' + (k : ℝ) * (2 * Real.pi) by dsimp only [θ']; ring,
      hf₁_per.int_mul k θ']
    exact hB θ' hmem
  obtain ⟨B, hf₁_bd⟩ := hf₁_bdd
  let bmp : ContDiffBump (0 : ℝ) := ⟨r / 2, r, half_pos hr_pos, half_lt_self hr_pos⟩
  let P : ℝ → ℝ := (bmp.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, (volume : Measure ℝ)] f₁
  have hP_eq (θ : ℝ) : P θ = ∫ t, bmp.normed volume t * f₁ (θ - t) :=
    MeasureTheory.convolution_lsmul
  have hP_smooth : ContDiff ℝ (⊤ : ℕ∞) P :=
    bmp.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      bmp.contDiff_normed hf₁_cont.locallyIntegrable
  have hP_per : Function.Periodic P (2 * Real.pi) := fun θ ↦ by
    rw [hP_eq, hP_eq]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only
      rw [show θ + 2 * Real.pi - t = (θ - t) + 2 * Real.pi by ring, hf₁_per (θ - t)])
  have hP_nn (θ : ℝ) : 0 ≤ P θ := by
    rw [hP_eq]; exact integral_nonneg fun t ↦ mul_nonneg (bmp.nonneg_normed t) (hf₁_nn _)
  have hint_P (θ : ℝ) : Integrable (fun t ↦ bmp.normed volume t * f₁ (θ - t)) volume :=
    ((bmp.integrable_normed (μ := volume)).bdd_mul
      (hf₁_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (Eventually.of_forall fun t ↦ hf₁_bd (θ - t))).congr
      (Eventually.of_forall fun t ↦ mul_comm _ _)
  have hP_le (θ : ℝ) : P θ ≤ lam θ := by
    rw [hP_eq]
    have hconst : ∫ t, bmp.normed volume t * lam θ = lam θ := by
      rw [integral_mul_const, bmp.integral_normed, one_mul]
    rw [← hconst]
    refine integral_mono (hint_P θ) (bmp.integrable_normed.mul_const (lam θ)) fun t ↦ ?_
    by_cases ht : t ∈ Metric.ball (0 : ℝ) r
    · have htr : |θ - (θ - t)| < r := by
        rw [sub_sub_cancel]
        simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
      have hdiff := (abs_lt.mp (hmod θ (θ - t) htr)).1
      have hmax : f₁ (θ - t) ≤ lam θ := max_le (by linarith) (hnn θ)
      exact mul_le_mul_of_nonneg_left hmax (bmp.nonneg_normed t)
    · have hz : bmp.normed volume t = 0 :=
        Function.notMem_support.mp (by rwa [bmp.support_normed_eq])
      simp [hz]
  have hP_zero (θ : ℝ) (hle : lam θ ≤ η / 2) : P θ = 0 := by
    rw [hP_eq]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : t ∈ Metric.ball (0 : ℝ) r
    · have htr : |θ - (θ - t)| < r := by
        rw [sub_sub_cancel]
        simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
      have hdiff := (abs_lt.mp (hmod θ (θ - t) htr)).1
      have hf0 : f₁ (θ - t) = 0 := max_eq_right (by linarith)
      simp [hf0]
    · have hz : bmp.normed volume t = 0 :=
        Function.notMem_support.mp (by rwa [bmp.support_normed_eq])
      simp [hz]
  have hP_err (θ : ℝ) : lam θ - P θ ≤ 3 * η / 2 := by
    have hdist : dist (P θ) (f₁ θ) ≤ η / 2 := by
      refine ContDiffBump.dist_normed_convolution_le hf₁_cont.aestronglyMeasurable fun x hx ↦ ?_
      have htr : |x - θ| < r := by
        simpa only [Metric.mem_ball, Real.dist_eq] using hx
      have hm := (hmod x θ htr).le
      rw [Real.dist_eq]
      dsimp only [f₁]
      rcases le_total (lam x - η) 0 with hx0 | hx0 <;>
        rcases le_total (lam θ - η) 0 with hθ0 | hθ0
      · rw [max_eq_right hx0, max_eq_right hθ0, sub_self, abs_zero]; linarith
      · rw [max_eq_right hx0, max_eq_left hθ0, zero_sub, abs_neg, abs_of_nonneg hθ0]
        linarith [(abs_le.mp hm).1]
      · rw [max_eq_left hx0, max_eq_right hθ0, sub_zero, abs_of_nonneg hx0]
        linarith [(abs_le.mp hm).2]
      · rw [max_eq_left hx0, max_eq_left hθ0,
          show (lam x - η) - (lam θ - η) = lam x - lam θ by ring]
        exact hm
    have hfP : f₁ θ - P θ ≤ η / 2 := by
      have := (Real.dist_eq (P θ) (f₁ θ) ▸ hdist)
      linarith [(abs_le.mp this).1]
    have hlam_f : lam θ - f₁ θ ≤ η := by
      have : lam θ - η ≤ f₁ θ := le_max_left _ _
      linarith
    linarith
  have hint_err : (∫ θ in (-Real.pi)..Real.pi, (lam θ - P θ)) < δ := by
    have hint_f : IntervalIntegrable (fun θ ↦ lam θ - P θ) volume (-Real.pi) Real.pi :=
      ((hcont.sub hP_smooth.continuous).intervalIntegrable _ _)
    have hmono := intervalIntegral.integral_mono_on neg_pi_le_pi_pe hint_f intervalIntegrable_const
      fun θ _ ↦ hP_err θ
    rw [intervalIntegral.integral_const, smul_eq_mul,
      show Real.pi - -Real.pi = 2 * Real.pi by ring] at hmono
    refine hmono.trans_lt ?_
    rw [show 2 * Real.pi * (3 * η / 2) = 3 * Real.pi * η by ring]
    dsimp only [η]
    calc 3 * Real.pi * (δ / (4 * Real.pi + 1)) = (3 * Real.pi / (4 * Real.pi + 1)) * δ := by ring
      _ < 1 * δ := mul_lt_mul_of_pos_right ((div_lt_one (by positivity)).mpr
          (by linarith [Real.pi_pos])) hδ
      _ = δ := one_mul δ
  refine ⟨P, η, hη, hP_smooth, hP_per, hP_nn, hP_le, hP_zero, hP_err, hint_err, fun hev θ ↦ ?_⟩
  rw [hP_eq (-θ), hP_eq θ,
    ← MeasureTheory.integral_neg_eq_self (fun t ↦ bmp.normed volume t * f₁ (θ - t)) volume]
  refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [bmp.normed_neg t, show f₁ (-θ - t) = f₁ (θ - -t) by
    dsimp only [f₁]
    rw [show -θ - t = -(θ - -t) by ring, hev (θ - -t)]]

/-- Any $C^\infty$ $2\pi$-periodic real function has absolutely summable Fourier moments
$\sum_{h \in \mathbb{Z}} \left\|\int_{-\pi}^\pi e^{\mi h \theta} P(\theta)\, d\theta\right\|$. -/
theorem summable_integral_exp_mul_of_smooth_periodic {P : ℝ → ℝ}
    (hP_smooth : ContDiff ℝ (⊤ : ℕ∞) P) (hP_per : Function.Periodic P (2 * Real.pi)) :
    Summable fun h : ℤ ↦
      ‖∫ θ in (-Real.pi)..Real.pi, Complex.exp ((h : ℂ) * (θ : ℂ) * Complex.I) * (P θ : ℂ)‖ := by
  have : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos_pe⟩
  have hab : -Real.pi < -Real.pi + 2 * Real.pi := lt_add_of_pos_right (-Real.pi) two_pi_pos_pe
  have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  let Pℂ : ℝ → ℂ := fun θ ↦ (P θ : ℂ)
  have hPℂ_smooth : ContDiff ℝ 2 Pℂ :=
    (Complex.ofRealCLM.contDiff).comp (hP_smooth.of_le (WithTop.coe_le_coe.mpr le_top))
  have hPℂ_per : Function.Periodic Pℂ (2 * Real.pi) := fun θ ↦ by simp [Pℂ, hP_per θ]
  have hcont2 : Continuous (iteratedDeriv 2 Pℂ) := hPℂ_smooth.continuous_iteratedDeriv' 2
  obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont2.continuousOn (s := Set.Icc (-Real.pi) Real.pi))
  have hM₂_nn : 0 ≤ M₂ := (norm_nonneg _).trans
    (hM₂ 0 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩)
  have hfc (n : ℤ) : ‖fourierCoeffOn hab Pℂ n‖ ≤
      if n = 0 then ‖fourierCoeffOn hab Pℂ 0‖ else M₂ / (n.natAbs : ℝ) ^ 2 := by
    by_cases hn : n = 0
    · subst hn; simp
    · simp only [hn, ↓reduceIte]
      have hid := TauCeti.fourierCoeffOn_iteratedDeriv (T := 2 * Real.pi) hPℂ_smooth hPℂ_per
        (-Real.pi) n (j := 2) le_rfl
      have hscale : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) / (2 * Real.pi : ℝ)) ^ 2 =
          -((n : ℂ) ^ 2) := by
        have hpi0 : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast two_pi_pos_pe.ne'
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
        field_simp [hpi0]
        rw [Complex.I_sq]
      have hnorm_n : ‖-((n : ℂ) ^ 2)‖ = (n.natAbs : ℝ) ^ 2 := by
        rw [norm_neg, norm_pow, Complex.norm_intCast,
          show |(n : ℝ)| = (n.natAbs : ℝ) by
            rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]]
      have hn_pos : (0 : ℝ) < (n.natAbs : ℝ) ^ 2 := by
        have : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hn
        positivity
      have hbd2 : ‖fourierCoeffOn hab (iteratedDeriv 2 Pℂ) n‖ ≤ M₂ :=
        TauCeti.norm_fourierCoeffOn_le hab (fun x hx ↦ hM₂ x
          ⟨hx.1.le, by rw [hpi] at hx; exact hx.2⟩) n
      have hnorm_id := congrArg norm hid
      rw [norm_mul, hscale, hnorm_n] at hnorm_id
      exact (le_div_iff₀ hn_pos).mpr (by rw [mul_comm, ← hnorm_id]; exact hbd2)
  have hsum_dom : Summable fun n : ℤ ↦
      if n = 0 then ‖fourierCoeffOn hab Pℂ 0‖ else M₂ / (n.natAbs : ℝ) ^ 2 := by
    have hnat : Summable fun n : ℕ ↦ M₂ / (n : ℝ) ^ 2 := by
      simpa only [div_eq_mul_inv] using (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left M₂
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · refine hnat.congr_atTop ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : (n : ℤ) ≠ 0 := by omega
      simp only [hn0, ↓reduceIte, Int.natAbs_natCast]
    · refine hnat.congr_atTop ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hn0 : -(n : ℤ) ≠ 0 := by omega
      simp only [hn0, ↓reduceIte, Int.natAbs_neg, Int.natAbs_natCast]
  have hsum_fc : Summable fun n : ℤ ↦ ‖fourierCoeffOn hab Pℂ n‖ :=
    hsum_dom.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hfc
  have heq (h : ℤ) : ∫ θ in (-Real.pi)..Real.pi,
      Complex.exp ((h : ℂ) * (θ : ℂ) * Complex.I) * (P θ : ℂ) =
      ((2 * Real.pi : ℝ) : ℂ) * fourierCoeffOn hab Pℂ (-h) := by
    rw [fourierCoeffOn_eq_integral Pℂ (-h) hab, hpi,
      show Real.pi - -Real.pi = 2 * Real.pi by ring,
      one_div, Complex.real_smul, Complex.ofReal_inv, ← mul_assoc,
      mul_inv_cancel₀ two_pi_ne_zero_c_pe, one_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [smul_eq_mul, fourier_coe_apply]
    congr 1; push_cast; field_simp [two_pi_ne_zero_c_pe]
  refine (((Equiv.neg ℤ).summable_iff.mpr hsum_fc).mul_left (2 * Real.pi)).congr fun h ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply]
  rw [heq h, norm_mul, Complex.norm_real, Real.norm_of_nonneg two_pi_pos_pe.le]

/-- Uniform trigonometric polynomial approximation for any continuous $2\pi$-periodic real
function, yielding real coefficients whenever the target is even (`∀ θ, w (-θ) = w θ`). -/
theorem exists_uniform_trigPoly_approx_periodic {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_per : Function.Periodic w (2 * Real.pi)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (s : Finset ℤ) (a : ℤ → ℂ),
      ((∀ θ, w (-θ) = w θ) → ∀ j, star (a j) = a j) ∧
      ∀ θ : ℝ, ‖(w θ : ℂ) - ∑ j ∈ s, a j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I)‖ < ε := by
  classical
  have : Fact (0 < 2 * Real.pi) := ⟨two_pi_pos_pe⟩
  have hpi : -Real.pi + 2 * Real.pi = Real.pi := by ring
  let W : C(AddCircle (2 * Real.pi), ℂ) := ⟨AddCircle.liftIoc (2 * Real.pi) (-Real.pi)
    (fun x ↦ (w x : ℂ)), AddCircle.liftIoc_continuous
      (congrArg Complex.ofReal (hw_per (-Real.pi)).symm)
      (by rw [hpi]; exact (Complex.continuous_ofReal.comp hw_cont).continuousOn)⟩
  have hW_eq (θ : ℝ) : W (θ : AddCircle (2 * Real.pi)) = (w θ : ℂ) := by
    let k : ℤ := Int.floor ((θ + Real.pi) / (2 * Real.pi))
    let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have h1 := (le_div_iff₀ two_pi_pos_pe).mp (Int.floor_le ((θ + Real.pi) / (2 * Real.pi)))
    have h2 := (div_lt_iff₀ two_pi_pos_pe).mp
      (Int.lt_floor_add_one ((θ + Real.pi) / (2 * Real.pi)))
    have hθ'_lo : -Real.pi ≤ θ' := by dsimp only [θ']; linarith
    have hθ'_hi : θ' < Real.pi := by dsimp only [θ']; linarith
    have hcoe : (θ : AddCircle (2 * Real.pi)) = (θ' : AddCircle (2 * Real.pi)) := by
      have hz : θ = θ' + (k : ℤ) • (2 * Real.pi) := by dsimp only [θ', zsmul_eq_mul]; ring
      rw [hz, QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul, AddCircle.coe_period,
        smul_zero, add_zero]
    have hwθ : w θ = w θ' := by
      rw [show θ = θ' + (k : ℝ) * (2 * Real.pi) by dsimp only [θ']; ring,
        hw_per.int_mul k θ']
    rw [hcoe, hwθ]
    rcases eq_or_ne θ' (-Real.pi) with hneg | hne
    · rw [hneg, show ((-Real.pi : ℝ) : AddCircle (2 * Real.pi)) =
          (Real.pi : AddCircle (2 * Real.pi)) by
        rw [← AddCircle.coe_add_period (2 * Real.pi) (-Real.pi), hpi]]
      change AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (fun x ↦ (w x : ℂ)) _ = _
      rw [AddCircle.liftIoc_coe_apply ⟨by linarith [Real.pi_pos], by rw [hpi]⟩]
      conv_lhs => rw [← hpi]
      exact congrArg Complex.ofReal (hw_per (-Real.pi))
    · change AddCircle.liftIoc (2 * Real.pi) (-Real.pi) (fun x ↦ (w x : ℂ)) _ = _
      exact AddCircle.liftIoc_coe_apply
        ⟨lt_of_le_of_ne hθ'_lo hne.symm, by rw [hpi]; exact hθ'_hi.le⟩
  have hdense := span_fourier_closure_eq_top (T := 2 * Real.pi)
  have hmem : W ∈
      (Submodule.span ℂ (Set.range (@fourier (2 * Real.pi)))).topologicalClosure := by
    rw [hdense]; trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
  obtain ⟨T, hT_span, hT_dist⟩ := hmem ε hε
  rw [dist_comm, dist_eq_norm, norm_sub_rev] at hT_dist
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hT_span
  let s₀ : Finset ℤ := c.support
  have hT_pt (θ : ℝ) : T (θ : AddCircle (2 * Real.pi)) =
      ∑ j ∈ s₀, (c j : ℂ) * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) := by
    rw [← hc]
    simp only [Finsupp.sum, ContinuousMap.coe_sum, ContinuousMap.coe_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, s₀]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fourier_coe_apply]; congr 2; push_cast; field_simp [two_pi_ne_zero_c_pe]
  by_cases hev : ∀ θ, w (-θ) = w θ
  · let s : Finset ℤ := s₀ ∪ s₀.image Neg.neg
    let a₀ : ℤ → ℂ := fun j ↦ if j ∈ s₀ then c j else 0
    let a : ℤ → ℂ := fun j ↦ (((a₀ j + a₀ (-j)).re / 2 : ℝ) : ℂ)
    have hs_neg (j : ℤ) (hj : j ∈ s) : -j ∈ s := by
      rcases Finset.mem_union.mp hj with hj₀ | hj₀
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj₀)
      · obtain ⟨k, hk, hkj⟩ := Finset.mem_image.mp hj₀
        change -k = j at hkj
        exact Finset.mem_union_left _ (by rw [← hkj, neg_neg]; exact hk)
    have hT_s (θ : ℝ) : T (θ : AddCircle (2 * Real.pi)) =
        ∑ j ∈ s, a₀ j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) := by
      calc T (θ : AddCircle (2 * Real.pi))
          = ∑ j ∈ s₀, c j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) := hT_pt θ
        _ = ∑ j ∈ s₀, a₀ j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) :=
            Finset.sum_congr rfl fun j hj ↦ by
              dsimp only [a₀]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hj h]
        _ = ∑ j ∈ s, a₀ j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) :=
            Finset.sum_subset Finset.subset_union_left fun j _ hj ↦ by dsimp only [a₀]; simp [hj]
    have hT_neg (θ : ℝ) : T ((-θ : ℝ) : AddCircle (2 * Real.pi)) =
        ∑ j ∈ s, a₀ (-j) * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [hT_s (-θ)]
      refine (Finset.sum_bij (fun j _ ↦ -j) hs_neg (fun _ _ _ _ h ↦ neg_inj.mp h)
        (fun j hj ↦ ⟨-j, hs_neg j hj, by ring⟩) fun j _ ↦ ?_).symm
      congr 2; push_cast; ring
    have hT_star (θ : ℝ) : star (T (θ : AddCircle (2 * Real.pi))) =
        ∑ j ∈ s, star (a₀ (-j)) * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [hT_s θ, star_sum]
      refine (Finset.sum_bij (fun j _ ↦ -j) hs_neg (fun _ _ _ _ h ↦ neg_inj.mp h)
        (fun j hj ↦ ⟨-j, hs_neg j hj, by ring⟩) fun j _ ↦ ?_).symm
      rw [star_mul', RCLike.star_def, ← Complex.exp_conj]
      congr 2; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.ofReal_intCast]
      push_cast; ring
    have hT_star_neg (θ : ℝ) : star (T ((-θ : ℝ) : AddCircle (2 * Real.pi))) =
        ∑ j ∈ s, star (a₀ j) * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) := by
      rw [hT_neg θ, star_sum]
      refine (Finset.sum_bij (fun j _ ↦ -j) hs_neg (fun _ _ _ _ h ↦ neg_inj.mp h)
        (fun j hj ↦ ⟨-j, hs_neg j hj, by ring⟩) fun j _ ↦ ?_).symm
      rw [neg_neg, star_mul', RCLike.star_def, ← Complex.exp_conj]
      congr 2; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.ofReal_intCast]
      push_cast; ring
    refine ⟨s, a, fun _ j ↦ by simp [a], fun θ ↦ ?_⟩
    let fS : ℝ → ℂ := fun φ ↦ T (φ : AddCircle (2 * Real.pi))
    let wS : ℝ → ℂ := fun φ ↦ W (φ : AddCircle (2 * Real.pi))
    have hsum_eq : (∑ j ∈ s, a j * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I)) =
        (fS θ + fS (-θ) + star (fS θ) + star (fS (-θ))) / 4 := by
      dsimp only [fS]
      rw [hT_star θ, hT_star_neg θ, hT_s θ, hT_neg θ, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← add_mul, ← add_mul, ← add_mul,
        show a j = (a₀ j + a₀ (-j) + star (a₀ (-j)) + star (a₀ j)) / 4 from by
          apply Complex.ext
          · simp [a]; ring
          · simp [a],
        div_mul_eq_mul_div]
    have hw_symm : (w θ : ℂ) = (wS θ + wS (-θ) + star (wS θ) + star (wS (-θ))) / 4 := by
      dsimp only [wS]
      rw [hW_eq θ, hW_eq (-θ), hev θ, RCLike.star_def, Complex.conj_ofReal]; ring
    have hpt (φ : ℝ) : ‖wS φ - fS φ‖ < ε :=
      (ContinuousMap.norm_coe_le_norm (W - T) (φ : AddCircle (2 * Real.pi))).trans_lt hT_dist
    rw [hsum_eq, hw_symm]
    have hnum : (wS θ + wS (-θ) + star (wS θ) + star (wS (-θ))) / 4 -
        (fS θ + fS (-θ) + star (fS θ) + star (fS (-θ))) / 4 =
        ((wS θ - fS θ) + (wS (-θ) - fS (-θ)) +
          star (wS θ - fS θ) + star (wS (-θ) - fS (-θ))) / 4 := by
      simp only [star_sub]; ring
    rw [hnum, norm_div, Complex.norm_ofNat]
    have h4 : ‖(wS θ - fS θ) + (wS (-θ) - fS (-θ)) +
        star (wS θ - fS θ) + star (wS (-θ) - fS (-θ))‖ < 4 * ε := by
      have h1 := hpt θ; have h2 := hpt (-θ)
      calc _ ≤ ‖(wS θ - fS θ) + (wS (-θ) - fS (-θ)) + star (wS θ - fS θ)‖ +
              ‖star (wS (-θ) - fS (-θ))‖ := norm_add_le _ _
        _ ≤ ‖(wS θ - fS θ) + (wS (-θ) - fS (-θ))‖ +
              ‖star (wS θ - fS θ)‖ + ‖star (wS (-θ) - fS (-θ))‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ (‖wS θ - fS θ‖ + ‖wS (-θ) - fS (-θ)‖) +
              ‖wS θ - fS θ‖ + ‖wS (-θ) - fS (-θ)‖ := by
            rw [norm_star, norm_star]; gcongr; exact norm_add_le _ _
        _ < 4 * ε := by linarith
    linarith
  · refine ⟨s₀, fun j ↦ c j, fun h ↦ absurd h hev, fun θ ↦ ?_⟩
    rw [← hW_eq θ, ← hT_pt θ]
    exact (ContinuousMap.norm_coe_le_norm (W - T) (θ : AddCircle (2 * Real.pi))).trans_lt hT_dist

end Papers.arxiv_2601_00284
