module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oleg Alekseev, "Spectral Structure of the
   Mixed Hessian of the Dispersionless Toda $τ$-Function", arXiv:2603.23424 (v2),
   https://arxiv.org/abs/2603.23424. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_23424.SignedMomentMeasure
public import Mathlib.Analysis.Analytic.Uniqueness

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Slit-Plane Analytic Continuation and Continued Scalar Gram Weights

Formalizes the slit-plane analytic continuation `\label{cor:Gp-continuation}` of $\mathcal G_p$,
Schwarz reflection, the slit-plane Stieltjes continuation `raneyStieltjes` of $U^p$ and its
multiplicative convolution identity, and the continued scalar Gram weights
`\label{def:continued-weights}` (`\eqref{eq:sigma-tilde}`) in Section `\ref{sec:regime-2}` of
`arXiv:2603.23424v2`.

## Main declarations

* Slit domains: `cutSlitPlane`, `gpSlitPlane`, `raneySlitPlane`, `isOpen_gpSlitPlane`,
  `starConvex_gpSlitPlane`, `isConnected_gpSlitPlane`, `ball_subset_gpSlitPlane`.
* Analytic continuation of $\mathcal G_p$: `gpCont`, `analyticOnNhd_gpCont`,
  `gpCont_eq_gpPowerSeries`, `gp_analytic_continuation_unique`, `gpCont_conj`.
* Slit-plane Raney Stieltjes continuation: `raneyStieltjes`, `analyticOnNhd_raneyStieltjes`,
  `raneyStieltjes_eq_UFunc_pow`, `raneyStieltjes_functional_eq`,
  `gpCont_eq_integral_raneyStieltjes`.
* Continued scalar Gram weights: `gramWeightCont`, `analyticOnNhd_gramWeightCont`,
  `gramWeightCont_eq_gramWeight`, `gramWeightCont_conj`.

## Source correspondence

* Section `\ref{sec:regime-2}` (`sections/regime-ii.tex` of `arXiv:2603.23424v2`):
  `\label{cor:Gp-continuation}`, `\label{def:continued-weights}` (`\eqref{eq:sigma-tilde}`).

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_23424

/-! ### 1. Cut-Slit Domains in `ℂ` -/

section CutSlitDomains

/-- Complex plane slit along the real half-line `[c, ∞)`:
`cutSlitPlane c := {z : ℂ | ∀ x : ℝ, c ≤ x → z ≠ (x : ℂ)}`. -/
def cutSlitPlane (c : ℝ) : Set ℂ :=
  {z : ℂ | ∀ x : ℝ, c ≤ x → z ≠ (x : ℂ)}

theorem cutSlitPlane_def (c : ℝ) :
    cutSlitPlane c = {z : ℂ | ∀ x : ℝ, c ≤ x → z ≠ (x : ℂ)} := by rfl

@[simp] theorem mem_cutSlitPlane_iff {c : ℝ} {z : ℂ} :
    z ∈ cutSlitPlane c ↔ z.im ≠ 0 ∨ z.re < c := by
  rw [cutSlitPlane_def]
  change (∀ x : ℝ, c ≤ x → z ≠ (x : ℂ)) ↔ z.im ≠ 0 ∨ z.re < c
  constructor
  · intro hz
    by_contra hnot
    push Not at hnot
    exact hz z.re hnot.2 (Complex.ext rfl (by simpa using hnot.1))
  · intro h x hx hzx
    subst hzx
    rcases h with him | hre
    · exact him (Complex.ofReal_im x)
    · exact (hx.not_gt (by simpa using hre)).elim

/-- Slit plane $\mathbb{C} \setminus [\zeta_c^2, \infty)$ for $\mathcal G_p$
(`\label{cor:Gp-continuation}`). -/
noncomputable def gpSlitPlane (s : ℕ) : Set ℂ :=
  cutSlitPlane (zetaC s ^ 2)

theorem gpSlitPlane_def (s : ℕ) : gpSlitPlane s = cutSlitPlane (zetaC s ^ 2) := by rfl

theorem gpSlitPlane_eq_setOf (s : ℕ) :
    gpSlitPlane s = {u : ℂ | ∀ x : ℝ, zetaC s ^ 2 ≤ x → u ≠ (x : ℂ)} := by rfl

@[simp] theorem mem_gpSlitPlane_iff {s : ℕ} {u : ℂ} :
    u ∈ gpSlitPlane s ↔ u.im ≠ 0 ∨ u.re < zetaC s ^ 2 :=
  mem_cutSlitPlane_iff

/-- Slit plane $\mathbb{C} \setminus [\zeta_c, \infty)$ for the Raney generating function $U$. -/
noncomputable def raneySlitPlane (s : ℕ) : Set ℂ :=
  cutSlitPlane (zetaC s)

theorem raneySlitPlane_def (s : ℕ) : raneySlitPlane s = cutSlitPlane (zetaC s) := by rfl

@[simp] theorem mem_raneySlitPlane_iff {s : ℕ} {w : ℂ} :
    w ∈ raneySlitPlane s ↔ w.im ≠ 0 ∨ w.re < zetaC s :=
  mem_cutSlitPlane_iff

/-- Openness of `cutSlitPlane c`. -/
theorem isOpen_cutSlitPlane (c : ℝ) : IsOpen (cutSlitPlane c) := by
  have hEq : cutSlitPlane c = {z : ℂ | z.im ≠ 0} ∪ {z : ℂ | z.re < c} := by
    ext z; simp [mem_cutSlitPlane_iff]
  rw [hEq]
  exact (isOpen_ne.preimage Complex.continuous_im).union
    (isOpen_lt Complex.continuous_re continuous_const)

/-- Openness of `gpSlitPlane s`. -/
theorem isOpen_gpSlitPlane (s : ℕ) : IsOpen (gpSlitPlane s) :=
  isOpen_cutSlitPlane _

/-- Openness of `raneySlitPlane s`. -/
theorem isOpen_raneySlitPlane (s : ℕ) : IsOpen (raneySlitPlane s) :=
  isOpen_cutSlitPlane _

/-- For `0 < c`, `cutSlitPlane c` is star-convex with respect to `0`. -/
theorem starConvex_cutSlitPlane {c : ℝ} (hc : 0 < c) : StarConvex ℝ (0 : ℂ) (cutSlitPlane c) := by
  intro z hz a b ha hb hab
  simp only [smul_zero, zero_add]
  have hb_le : b ≤ 1 := by linarith
  rw [mem_cutSlitPlane_iff] at hz ⊢
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · simp [hc]
  · rcases hz with him | hre
    · left
      rw [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero]
      exact mul_ne_zero hb_pos.ne' him
    · right
      rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero]
      by_cases hre0 : z.re ≤ 0
      · exact (mul_nonpos_of_nonneg_of_nonpos hb_pos.le hre0).trans_lt hc
      · push Not at hre0
        exact (mul_le_of_le_one_left hre0.le hb_le).trans_lt hre

/-- Connectedness of `cutSlitPlane c` for `0 < c`. -/
theorem isConnected_cutSlitPlane {c : ℝ} (hc : 0 < c) : IsConnected (cutSlitPlane c) :=
  ((starConvex_cutSlitPlane hc).isPathConnected (mem_cutSlitPlane_iff.mpr (Or.inr hc))).isConnected

/-- Star-convexity of `gpSlitPlane s` at `0` for `2 ≤ s`. -/
theorem starConvex_gpSlitPlane {s : ℕ} (hs : 2 ≤ s) : StarConvex ℝ (0 : ℂ) (gpSlitPlane s) :=
  starConvex_cutSlitPlane (pow_pos (zetaC_pos hs) 2)

/-- Connectedness of `gpSlitPlane s` for `2 ≤ s`. -/
theorem isConnected_gpSlitPlane {s : ℕ} (hs : 2 ≤ s) : IsConnected (gpSlitPlane s) :=
  isConnected_cutSlitPlane (pow_pos (zetaC_pos hs) 2)

/-- Connectedness of `raneySlitPlane s` for `2 ≤ s`. -/
theorem isConnected_raneySlitPlane {s : ℕ} (hs : 2 ≤ s) : IsConnected (raneySlitPlane s) :=
  isConnected_cutSlitPlane (zetaC_pos hs)

/-- Inclusion of `Metric.ball 0 c` into `cutSlitPlane c`. -/
theorem ball_subset_cutSlitPlane (c : ℝ) : Metric.ball (0 : ℂ) c ⊆ cutSlitPlane c := by
  intro z hz
  rw [Metric.mem_ball, dist_zero_right] at hz
  exact mem_cutSlitPlane_iff.mpr (Or.inr ((Complex.re_le_norm z).trans_lt hz))

/-- Inclusion of the convergence disk `Metric.ball 0 (zetaC s ^ 2)` into `gpSlitPlane s`. -/
theorem ball_subset_gpSlitPlane (s : ℕ) :
    Metric.ball (0 : ℂ) (zetaC s ^ 2) ⊆ gpSlitPlane s :=
  ball_subset_cutSlitPlane _

/-- Inclusion of `Metric.ball 0 (zetaC s)` into `raneySlitPlane s`. -/
theorem ball_subset_raneySlitPlane (s : ℕ) :
    Metric.ball (0 : ℂ) (zetaC s) ⊆ raneySlitPlane s :=
  ball_subset_cutSlitPlane _

/-- Conjugation invariance of `cutSlitPlane c`. -/
theorem conj_mem_cutSlitPlane_iff {c : ℝ} {z : ℂ} :
    starRingEnd ℂ z ∈ cutSlitPlane c ↔ z ∈ cutSlitPlane c := by
  simp [mem_cutSlitPlane_iff]

/-- Conjugation invariance of `gpSlitPlane s`. -/
theorem conj_mem_gpSlitPlane_iff {s : ℕ} {u : ℂ} :
    starRingEnd ℂ u ∈ gpSlitPlane s ↔ u ∈ gpSlitPlane s :=
  conj_mem_cutSlitPlane_iff

/-- Nonvanishing of the Cauchy–Stieltjes denominator `1 - z * t` for `z ∈ cutSlitPlane R⁻¹` and
`t ∈ [0, R]`. -/
theorem one_sub_mul_ne_zero_of_mem_cutSlitPlane {R : ℝ} {z : ℂ}
    (hz : z ∈ cutSlitPlane R⁻¹) {t : ℝ} (ht : t ∈ Set.Icc 0 R) :
    1 - z * (t : ℂ) ≠ 0 := by
  intro h0
  have ht_ne : t ≠ 0 := by
    rintro rfl; norm_num at h0
  have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht_ne)
  have hz_eq : z = ((t⁻¹ : ℝ) : ℂ) := by
    have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht_ne
    have hmul : z * (t : ℂ) = 1 := (sub_eq_zero.mp h0).symm
    calc z = z * (t : ℂ) * (t : ℂ)⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ htC, mul_one]
      _ = ((t⁻¹ : ℝ) : ℂ) := by rw [hmul, one_mul, Complex.ofReal_inv]
  have hge : R⁻¹ ≤ t⁻¹ := inv_anti₀ ht_pos ht.2
  exact hz (t⁻¹) hge hz_eq

/-- Multiplication by `x ∈ (0, τ_s)` maps `gpSlitPlane s` into `raneySlitPlane s`. -/
theorem mul_ofReal_mem_raneySlitPlane {s : ℕ} (hs : 2 ≤ s) {u : ℂ} (hu : u ∈ gpSlitPlane s)
    {x : ℝ} (hx : x ∈ Set.Ioo 0 (tauS s)) :
    u * (x : ℂ) ∈ raneySlitPlane s := by
  intro r hr hux
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  have hu_eq : u = ((r / x : ℝ) : ℂ) := by
    calc u = u * (x : ℂ) / (x : ℂ) := (mul_div_cancel_right₀ u hxC).symm
      _ = ((r / x : ℝ) : ℂ) := by rw [hux, Complex.ofReal_div]
  have hzc_pos := zetaC_pos hs
  have hx_lt : x < (zetaC s)⁻¹ := tauS_eq_inv_zetaC s ▸ hx.2
  have hge : zetaC s ^ 2 ≤ r / x := by
    calc zetaC s ^ 2 = zetaC s / (zetaC s)⁻¹ := by rw [div_inv_eq_mul, sq]
      _ ≤ zetaC s / x := div_le_div_of_nonneg_left hzc_pos.le hx.1 hx_lt.le
      _ ≤ r / x := div_le_div_of_nonneg_right hr hx.1.le
  exact hu (r / x) hge hu_eq

end CutSlitDomains

/-! ### 2. Compact-Support Stieltjes Transform Engine -/

section StieltjesDensityEngine

private noncomputable def stieltjesDensityIntegral (f : ℝ → ℝ) (z : ℂ) : ℂ :=
  ∫ t : ℝ, (f t : ℂ) / (1 - z * (t : ℂ))

/-- Positive uniform lower bound on `‖1 - z₀ * t‖` over `t ∈ [0, R]` when `z₀ ∈ cutSlitPlane R⁻¹`.
-/
theorem exists_lower_bound_norm_one_sub {R : ℝ} (hR : 0 < R) {z₀ : ℂ}
    (hz₀ : z₀ ∈ cutSlitPlane R⁻¹) :
    ∃ m > 0, ∀ t ∈ Set.Icc 0 R, m ≤ ‖1 - z₀ * (t : ℂ)‖ := by
  have hne : (Set.Icc (0 : ℝ) R).Nonempty := ⟨0, le_rfl, hR.le⟩
  have hcont : ContinuousOn (fun t : ℝ ↦ ‖1 - z₀ * (t : ℂ)‖) (Set.Icc 0 R) :=
    (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).norm.continuousOn
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn hne hcont
  refine ⟨‖1 - z₀ * (t₀ : ℂ)‖, norm_pos_iff.mpr
    (one_sub_mul_ne_zero_of_mem_cutSlitPlane hz₀ ht₀), fun t ht ↦ hmin ht⟩

private lemma hasFPowerSeriesOnBall_stieltjesDensityIntegral {f : ℝ → ℝ} {R : ℝ}
    (hf_int : Integrable f) (hf_supp : ∀ t ∉ Set.Icc 0 R, f t = 0) (hR : 0 < R)
    {z₀ : ℂ} (hz₀ : z₀ ∈ cutSlitPlane R⁻¹) :
    ∃ (p : FormalMultilinearSeries ℂ ℂ ℂ) (r : ℝ≥0∞),
      HasFPowerSeriesOnBall (stieltjesDensityIntegral f) p z₀ r := by
  obtain ⟨m, hm_pos, hm_bd⟩ := exists_lower_bound_norm_one_sub hR hz₀
  let r_real : ℝ := m / (2 * R)
  have hr_pos : 0 < r_real := div_pos hm_pos (by positivity)
  let c : ℕ → ℂ := fun k ↦ ∫ t : ℝ, (f t : ℂ) * (t : ℂ) ^ k / (1 - z₀ * (t : ℂ)) ^ (k + 1)
  have hf_meas : AEStronglyMeasurable (fun t : ℝ ↦ (f t : ℂ)) volume :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hf_int.aestronglyMeasurable
  have hc_bd : ∀ k : ℕ, ‖c k‖ ≤ (∫ t : ℝ, ‖f t‖) * (R ^ k / m ^ (k + 1)) := fun k ↦ by
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
      (hf_int.norm.mul_const (R ^ k / m ^ (k + 1))) (ae_of_all _ fun t ↦ ?_)).trans_eq
      (integral_mul_const _ _)
    dsimp only
    by_cases ht : t ∈ Set.Icc 0 R
    · rw [norm_div, norm_mul, Complex.norm_real, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg ht.1, norm_pow]
      have hm_t := hm_bd t ht
      calc ‖f t‖ * t ^ k / ‖1 - z₀ * (t : ℂ)‖ ^ (k + 1)
          ≤ ‖f t‖ * R ^ k / m ^ (k + 1) :=
            div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 k) (norm_nonneg _))
              (pow_pos hm_pos _) (pow_le_pow_left₀ hm_pos.le hm_t _)
        _ = ‖f t‖ * (R ^ k / m ^ (k + 1)) := mul_div_assoc _ _ _
    · simp [hf_supp t ht]
  let p := FormalMultilinearSeries.ofScalars ℂ c
  have hrad : ENNReal.ofReal r_real ≤ p.radius := by
    let r₀ : ℝ≥0 := ⟨r_real, hr_pos.le⟩
    rw [ENNReal.ofReal_eq_coe_nnreal hr_pos.le]
    refine FormalMultilinearSeries.le_radius_of_bound p ((∫ t : ℝ, ‖f t‖) / m) fun k ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    calc ‖c k‖ * (r₀ : ℝ) ^ k
        ≤ (∫ t : ℝ, ‖f t‖) * (R ^ k / m ^ (k + 1)) * r_real ^ k :=
          mul_le_mul_of_nonneg_right (hc_bd k) (by positivity)
      _ = ((∫ t : ℝ, ‖f t‖) / m) * ((R * R⁻¹) ^ k * (1 / 2 : ℝ) ^ k) := by
          dsimp [r₀, r_real]
          rw [pow_succ m k, mul_pow]
          field_simp [hm_pos.ne', hR.ne']
          ring
      _ = ((∫ t : ℝ, ‖f t‖) / m) * (1 / 2 : ℝ) ^ k := by
          rw [mul_inv_cancel₀ hR.ne', one_pow, one_mul]
      _ ≤ (∫ t : ℝ, ‖f t‖) / m :=
          mul_le_of_le_one_right (div_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) hm_pos.le)
            (pow_le_one₀ (by positivity) (by norm_num))
  refine ⟨p, ENNReal.ofReal r_real, ⟨hrad, ENNReal.ofReal_pos.mpr hr_pos, fun {w} hw ↦ ?_⟩⟩
  rw [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right] at hw
  let F : ℕ → ℝ → ℂ := fun k t ↦
    ((f t : ℂ) * (t : ℂ) ^ k / (1 - z₀ * (t : ℂ)) ^ (k + 1)) * w ^ k
  have hF_meas : ∀ k : ℕ, AEStronglyMeasurable (F k) volume := fun k ↦ by
    have hcont_den : ContinuousOn (fun t : ℝ ↦ (1 - z₀ * (t : ℂ)) ^ (k + 1)) (Set.Icc 0 R) :=
      ((continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).pow
        (k + 1)).continuousOn
    have hinv : ContinuousOn (fun t : ℝ ↦ ((1 - z₀ * (t : ℂ)) ^ (k + 1))⁻¹) (Set.Icc 0 R) :=
      hcont_den.inv₀ fun t ht ↦ pow_ne_zero _ (one_sub_mul_ne_zero_of_mem_cutSlitPlane hz₀ ht)
    have hmeas_piece : Measurable (Set.piecewise (Set.Icc 0 R)
        (fun t : ℝ ↦ (t : ℂ) ^ k * ((1 - z₀ * (t : ℂ)) ^ (k + 1))⁻¹ * w ^ k) 0) :=
      (((Complex.continuous_ofReal.pow k).continuousOn.mul hinv).mul
        continuousOn_const).measurable_piecewise continuousOn_const measurableSet_Icc
    refine (hf_meas.mul hmeas_piece.aestronglyMeasurable).congr (ae_of_all _ fun t ↦ ?_)
    dsimp only [Pi.mul_apply, F]
    by_cases ht : t ∈ Set.Icc 0 R
    · rw [Set.piecewise_eq_of_mem _ _ _ ht, div_eq_mul_inv]; ring
    · rw [Set.piecewise_eq_of_notMem _ _ _ ht, hf_supp t ht]; simp
  let bound : ℕ → ℝ → ℝ := fun k t ↦ (‖f t‖ / m) * (1 / 2 : ℝ) ^ k
  have hF_le : ∀ k : ℕ, ∀ᵐ t : ℝ ∂volume, ‖F k t‖ ≤ bound k t := fun k ↦
    ae_of_all _ fun t ↦ by
      by_cases ht : t ∈ Set.Icc 0 R
      · have hm_t := hm_bd t ht
        have hratio : t * ‖w‖ / ‖1 - z₀ * (t : ℂ)‖ ≤ 1 / 2 := by
          calc t * ‖w‖ / ‖1 - z₀ * (t : ℂ)‖
              ≤ R * r_real / m := div_le_div₀ (by positivity)
                (mul_le_mul ht.2 hw.le (norm_nonneg w) hR.le) hm_pos hm_t
            _ = 1 / 2 := by dsimp [r_real]; field_simp [hm_pos.ne', hR.ne']
        have hratio_nn : 0 ≤ t * ‖w‖ / ‖1 - z₀ * (t : ℂ)‖ :=
          div_nonneg (mul_nonneg ht.1 (norm_nonneg w)) (norm_nonneg _)
        rw [norm_mul, norm_div, norm_mul, Complex.norm_real, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg ht.1, norm_pow, norm_pow]
        calc ‖f t‖ * t ^ k / ‖1 - z₀ * (t : ℂ)‖ ^ (k + 1) * ‖w‖ ^ k
            = (‖f t‖ / ‖1 - z₀ * (t : ℂ)‖) * (t * ‖w‖ / ‖1 - z₀ * (t : ℂ)‖) ^ k := by
              rw [pow_succ ‖1 - z₀ * (t : ℂ)‖ k, div_pow, mul_pow]; ring
          _ ≤ (‖f t‖ / m) * (1 / 2 : ℝ) ^ k := mul_le_mul
              (div_le_div_of_nonneg_left (norm_nonneg _) hm_pos hm_t)
              (pow_le_pow_left₀ hratio_nn hratio k)
              (pow_nonneg (by positivity) k)
              (div_nonneg (norm_nonneg _) hm_pos.le)
      · dsimp [F, bound]; rw [hf_supp t ht]; simp
  have hsum_bd : ∀ᵐ t : ℝ ∂volume, Summable fun k : ℕ ↦ bound k t :=
    ae_of_all _ fun t ↦ summable_geometric_two.mul_left (‖f t‖ / m)
  have hint_bd : Integrable (fun t : ℝ ↦ ∑' k : ℕ, bound k t) volume :=
    (hf_int.norm.const_mul (2 / m)).congr (ae_of_all _ fun t ↦ by
      dsimp [bound]; rw [tsum_mul_left, tsum_geometric_two]; ring)
  have hpt : ∀ᵐ t : ℝ ∂volume,
      HasSum (fun k : ℕ ↦ F k t) ((f t : ℂ) / (1 - (z₀ + w) * (t : ℂ))) :=
    ae_of_all _ fun t ↦ by
      by_cases ht : t ∈ Set.Icc 0 R
      · let d : ℂ := 1 - z₀ * (t : ℂ)
        have hd_ne : d ≠ 0 := one_sub_mul_ne_zero_of_mem_cutSlitPlane hz₀ ht
        let q : ℂ := w * (t : ℂ) / d
        have hq_norm : ‖q‖ < 1 := by
          rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          calc ‖w‖ * t / ‖d‖ ≤ r_real * R / m := div_le_div₀ (by positivity)
                (mul_le_mul hw.le ht.2 ht.1 hr_pos.le) hm_pos (hm_bd t ht)
            _ = 1 / 2 := by dsimp [r_real]; field_simp [hm_pos.ne', hR.ne']
            _ < 1 := by norm_num
        have hden_eq : d * (1 - q) = 1 - (z₀ + w) * (t : ℂ) := by
          calc d * (1 - q) = d - w * (t : ℂ) := by
                rw [mul_sub, mul_one, mul_div_cancel₀ _ hd_ne]
            _ = 1 - (z₀ + w) * (t : ℂ) := by dsimp [d]; ring
        have hval : ((f t : ℂ) / d) * (1 - q)⁻¹ = (f t : ℂ) / (1 - (z₀ + w) * (t : ℂ)) := by
          rw [div_eq_mul_inv, mul_assoc, ← mul_inv, hden_eq, ← div_eq_mul_inv]
        rw [← hval]
        exact ((hasSum_geometric_of_norm_lt_one hq_norm).mul_left ((f t : ℂ) / d)).congr_fun
          fun k ↦ by
            symm
            calc ((f t : ℂ) / d) * q ^ k
                = ((f t : ℂ) / d) * ((w ^ k * (t : ℂ) ^ k) / d ^ k) := by
                  dsimp [q]; rw [div_pow, mul_pow]
              _ = ((f t : ℂ) * (t : ℂ) ^ k / d ^ (k + 1)) * w ^ k := by
                  rw [div_mul_div_comm, pow_succ' d k]; ring
      · simp [F, hf_supp t ht]
  have hdom := hasSum_integral_of_dominated_convergence bound hF_meas hF_le hsum_bd hint_bd hpt
  exact hdom.congr_fun fun k ↦ by
    dsimp [p, c, F]
    rw [FormalMultilinearSeries.ofScalars_apply_eq, integral_mul_const, smul_eq_mul, mul_comm]

private lemma analyticOnNhd_stieltjesDensityIntegral {f : ℝ → ℝ} {R : ℝ}
    (hf_int : Integrable f) (hf_supp : ∀ t ∉ Set.Icc 0 R, f t = 0) (hR : 0 < R) :
    AnalyticOnNhd ℂ (stieltjesDensityIntegral f) (cutSlitPlane R⁻¹) := fun z₀ hz₀ ↦ by
  obtain ⟨p, r, hp⟩ := hasFPowerSeriesOnBall_stieltjesDensityIntegral hf_int hf_supp hR hz₀
  exact hp.analyticAt

private lemma hasSum_stieltjesDensityIntegral_of_norm_lt {f : ℝ → ℝ} {R : ℝ}
    (hf_int : Integrable f) (hf_supp : ∀ t ∉ Set.Icc 0 R, f t = 0) (hR : 0 < R)
    {z : ℂ} (hz : ‖z‖ < R⁻¹) :
    HasSum (fun n : ℕ ↦ ((∫ t : ℝ, t ^ n * f t : ℝ) : ℂ) * z ^ n)
      (stieltjesDensityIntegral f z) := by
  let F : ℕ → ℝ → ℂ := fun n t ↦ ((t ^ n * f t : ℝ) : ℂ) * z ^ n
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) volume := fun n ↦
    ((Complex.continuous_ofReal.comp_aestronglyMeasurable
      ((continuous_pow n).aestronglyMeasurable.mul
        hf_int.aestronglyMeasurable)).mul_const (z ^ n))
  let q : ℝ := ‖z‖ * R
  have hq_lt : q < 1 := (mul_lt_mul_of_pos_right hz hR).trans_eq (inv_mul_cancel₀ hR.ne')
  have hq_nn : 0 ≤ q := mul_nonneg (norm_nonneg z) hR.le
  let bound : ℕ → ℝ → ℝ := fun n t ↦ ‖f t‖ * q ^ n
  have hF_le : ∀ n : ℕ, ∀ᵐ t : ℝ ∂volume, ‖F n t‖ ≤ bound n t := fun n ↦
    ae_of_all _ fun t ↦ by
      by_cases ht : t ∈ Set.Icc 0 R
      · rw [norm_mul, Complex.norm_real, norm_mul, Real.norm_of_nonneg (pow_nonneg ht.1 n),
          norm_pow]
        calc t ^ n * ‖f t‖ * ‖z‖ ^ n = ‖f t‖ * (‖z‖ * t) ^ n := by rw [mul_pow]; ring
          _ ≤ ‖f t‖ * q ^ n := mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (mul_nonneg (norm_nonneg z) ht.1)
                (mul_le_mul_of_nonneg_left ht.2 (norm_nonneg z)) n)
              (norm_nonneg _)
      · dsimp [F, bound]; rw [hf_supp t ht]; simp
  have hsum_bd : ∀ᵐ t : ℝ ∂volume, Summable fun n : ℕ ↦ bound n t :=
    ae_of_all _ fun t ↦ (summable_geometric_of_lt_one hq_nn hq_lt).mul_left ‖f t‖
  have hint_bd : Integrable (fun t : ℝ ↦ ∑' n : ℕ, bound n t) volume :=
    (hf_int.norm.const_mul (1 - q)⁻¹).congr (ae_of_all _ fun t ↦ by
      dsimp [bound]; rw [tsum_mul_left, tsum_geometric_of_lt_one hq_nn hq_lt]; ring)
  have hpt : ∀ᵐ t : ℝ ∂volume, HasSum (fun n : ℕ ↦ F n t) ((f t : ℂ) / (1 - z * (t : ℂ))) :=
    ae_of_all _ fun t ↦ by
      by_cases ht : t ∈ Set.Icc 0 R
      · have hzt : ‖z * (t : ℂ)‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact (mul_le_mul_of_nonneg_left ht.2 (norm_nonneg z)).trans_lt hq_lt
        rw [div_eq_mul_inv]
        exact ((hasSum_geometric_of_norm_lt_one hzt).mul_left (f t : ℂ)).congr_fun fun n ↦ by
          dsimp [F]; push_cast; rw [mul_pow]; ring
      · simp [F, hf_supp t ht]
  have hdom := hasSum_integral_of_dominated_convergence bound hF_meas hF_le hsum_bd hint_bd hpt
  exact hdom.congr_fun fun n ↦ by
    dsimp [F]
    rw [integral_mul_const]
    exact congrArg (· * z ^ n) integral_ofReal.symm

private lemma stieltjesDensityIntegral_conj (f : ℝ → ℝ) (z : ℂ) :
    stieltjesDensityIntegral f (starRingEnd ℂ z) =
      starRingEnd ℂ (stieltjesDensityIntegral f z) := by
  rw [stieltjesDensityIntegral, stieltjesDensityIntegral, ← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp

end StieltjesDensityEngine

/-! ### 3. Analytic Continuation `gpCont` of $\mathcal G_p$ and `raneyStieltjes` of $U^p$ -/

section AnalyticContinuation

/-- Canonical single-valued holomorphic continuation of $\mathcal G_p$ to the slit plane
$\mathbb{C} \setminus [\zeta_c^2, \infty)$ (`\label{cor:Gp-continuation}`), defined via the
Cauchy–Stieltjes integral against `gpSpectralDensity s p`. -/
noncomputable def gpCont (s p : ℕ) (u : ℂ) : ℂ :=
  ∫ t : ℝ, (gpSpectralDensity s p t : ℂ) / (1 - u * (t : ℂ))

theorem gpCont_def (s p : ℕ) (u : ℂ) :
    gpCont s p u = ∫ t : ℝ, (gpSpectralDensity s p t : ℂ) / (1 - u * (t : ℂ)) := by rfl

/-- Set-integral representation of `gpCont s p u` over `(0, τ_s ^ 2)`. -/
theorem gpCont_eq_setIntegral_Ioo (s p : ℕ) (u : ℂ) :
    gpCont s p u =
      ∫ t in Set.Ioo 0 (tauS s ^ 2), (gpSpectralDensity s p t : ℂ) / (1 - u * (t : ℂ)) := by
  rw [gpCont_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
    simp [gpSpectralDensity_eq_zero_of_not_mem s p ht]]

/-- Set-integral representation of `gpCont s p u` over `[0, τ_s ^ 2]`. -/
theorem gpCont_eq_setIntegral_Icc (s p : ℕ) (u : ℂ) :
    gpCont s p u =
      ∫ t in Set.Icc 0 (tauS s ^ 2), (gpSpectralDensity s p t : ℂ) / (1 - u * (t : ℂ)) := by
  rw [gpCont_def, ← setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ by
    simp [gpSpectralDensity_eq_zero_of_not_mem s p fun h ↦ ht (Set.Ioo_subset_Icc_self h)]]

@[simp] theorem gpCont_zero {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    gpCont s p 0 = 1 := by
  rw [gpCont_def]
  have hEq : (fun t : ℝ ↦ (gpSpectralDensity s p t : ℂ) / (1 - 0 * (t : ℂ))) =
      fun t : ℝ ↦ (gpSpectralDensity s p t : ℂ) := by
    ext t; simp
  rw [hEq, integral_complex_ofReal, integral_gpSpectralDensity hs hp, Complex.ofReal_one]

/-- **Holomorphicity on the slit plane (`\label{cor:Gp-continuation}`):**
`gpCont s p` is complex-analytic on a neighborhood of every point of `gpSlitPlane s`. -/
theorem analyticOnNhd_gpCont {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    AnalyticOnNhd ℂ (gpCont s p) (gpSlitPlane s) := by
  have hEq : gpSlitPlane s = cutSlitPlane (tauS s ^ 2)⁻¹ := by
    rw [gpSlitPlane_def, tauS_sq_eq_inv_zetaC_sq, inv_inv]
  rw [hEq]
  exact analyticOnNhd_stieltjesDensityIntegral (integrable_gpSpectralDensity hs hp)
    (fun t ht ↦ gpSpectralDensity_eq_zero_of_not_mem s p fun h ↦ ht (Set.Ioo_subset_Icc_self h))
    (pow_pos (tauS_pos hs) 2)

/-- Agreement of `gpCont s p` with the power series `gpPowerSeries s p` on the disk of convergence
`‖u‖ < zetaC s ^ 2` (`\label{cor:Gp-continuation}`). -/
theorem gpCont_eq_gpPowerSeries {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {u : ℂ}
    (hu : ‖u‖ < zetaC s ^ 2) :
    gpCont s p u = gpPowerSeries s p u := by
  have hu' : ‖u‖ < (tauS s ^ 2)⁻¹ := by rwa [tauS_sq_eq_inv_zetaC_sq, inv_inv]
  have hsum := hasSum_stieltjesDensityIntegral_of_norm_lt (integrable_gpSpectralDensity hs hp)
    (fun t ht ↦ gpSpectralDensity_eq_zero_of_not_mem s p fun h ↦ ht (Set.Ioo_subset_Icc_self h))
    (pow_pos (tauS_pos hs) 2) hu'
  have hser := (summable_gpPowerSeries_of_norm_lt hs hp hu).hasSum
  rw [gpCont_def, gpPowerSeries_def]
  exact (hsum.congr_fun fun n ↦ by
    rw [integral_pow_mul_gpSpectralDensity hs hp n]; push_cast; rfl).unique hser

/-- **Corollary (`\label{cor:Gp-continuation}`, single-valued analytic continuation):**
`gpCont s p` is holomorphic on `gpSlitPlane s`, agrees with `gpPowerSeries s p` on
`Metric.ball 0 (zetaC s ^ 2)`, and is the unique holomorphic extension of `gpPowerSeries s p`
to `gpSlitPlane s`. -/
theorem gp_analytic_continuation_unique {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    AnalyticOnNhd ℂ (gpCont s p) (gpSlitPlane s) ∧
      Set.EqOn (gpCont s p) (gpPowerSeries s p) (Metric.ball (0 : ℂ) (zetaC s ^ 2)) ∧
      ∀ G : ℂ → ℂ, AnalyticOnNhd ℂ G (gpSlitPlane s) →
        Set.EqOn G (gpPowerSeries s p) (Metric.ball (0 : ℂ) (zetaC s ^ 2)) →
        Set.EqOn G (gpCont s p) (gpSlitPlane s) := by
  have han := analyticOnNhd_gpCont hs hp
  have heq_ball : Set.EqOn (gpCont s p) (gpPowerSeries s p) (Metric.ball (0 : ℂ) (zetaC s ^ 2)) :=
    fun u hu ↦ gpCont_eq_gpPowerSeries hs hp (by simpa [Metric.mem_ball, dist_zero_right] using hu)
  refine ⟨han, heq_ball, fun G hG hG_ball ↦ ?_⟩
  have h0_mem : (0 : ℂ) ∈ gpSlitPlane s :=
    mem_gpSlitPlane_iff.mpr (Or.inr (pow_pos (zetaC_pos hs) 2))
  have hball_nhd : Metric.ball (0 : ℂ) (zetaC s ^ 2) ∈ 𝓝 (0 : ℂ) :=
    Metric.ball_mem_nhds 0 (pow_pos (zetaC_pos hs) 2)
  have hev : G =ᶠ[𝓝 (0 : ℂ)] gpCont s p :=
    eventually_of_mem hball_nhd fun u hu ↦ (hG_ball hu).trans (heq_ball hu).symm
  exact hG.eqOn_of_preconnected_of_eventuallyEq han (isConnected_gpSlitPlane hs).isPreconnected
    h0_mem hev

/-- Schwarz reflection symmetry $\mathcal G_p(\bar{u}) = \overline{\mathcal G_p(u)}$. -/
theorem gpCont_conj (s p : ℕ) (u : ℂ) :
    gpCont s p (starRingEnd ℂ u) = starRingEnd ℂ (gpCont s p u) :=
  stieltjesDensityIntegral_conj (gpSpectralDensity s p) u

/-- Slit-plane Cauchy–Stieltjes continuation of $U(w)^p$ on $\mathbb{C} \setminus [\zeta_c, \infty)$
for $p \ge 1$. -/
noncomputable def raneyStieltjes (s p : ℕ) (w : ℂ) : ℂ :=
  ∫ x : ℝ, (raneyDensity s p x : ℂ) / (1 - w * (x : ℂ))

theorem raneyStieltjes_def (s p : ℕ) (w : ℂ) :
    raneyStieltjes s p w = ∫ x : ℝ, (raneyDensity s p x : ℂ) / (1 - w * (x : ℂ)) := by rfl

/-- Holomorphicity of `raneyStieltjes s p` on `raneySlitPlane s`. -/
theorem analyticOnNhd_raneyStieltjes {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    AnalyticOnNhd ℂ (raneyStieltjes s p) (raneySlitPlane s) := by
  have hEq : raneySlitPlane s = cutSlitPlane (tauS s)⁻¹ := by
    rw [raneySlitPlane_def, tauS_eq_inv_zetaC, inv_inv]
  rw [hEq]
  exact analyticOnNhd_stieltjesDensityIntegral (integrable_raneyDensity hs hp)
    (fun x hx ↦ raneyDensity_eq_zero_of_not_mem s p fun h ↦ hx (Set.Ioo_subset_Icc_self h))
    (tauS_pos hs)

/-- Agreement of `raneyStieltjes s p w` with `(UFunc s w) ^ p` on `‖w‖ < zetaC s`. -/
theorem raneyStieltjes_eq_UFunc_pow {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {w : ℂ}
    (hw : ‖w‖ < zetaC s) :
    raneyStieltjes s p w = UFunc s w ^ p := by
  have hw' : ‖w‖ < (tauS s)⁻¹ := by rwa [tauS_eq_inv_zetaC, inv_inv]
  have hsum := hasSum_stieltjesDensityIntegral_of_norm_lt (integrable_raneyDensity hs hp)
    (fun x hx ↦ raneyDensity_eq_zero_of_not_mem s p fun h ↦ hx (Set.Ioo_subset_Icc_self h))
    (tauS_pos hs) hw'
  have hU := UFunc_zpow_hasSum hs (p : ℤ) hw
  rw [zpow_natCast] at hU
  exact (hsum.congr_fun fun n ↦ by
    rw [integral_pow_mul_raneyDensity hs hp n]; push_cast; rfl).unique hU

/-- Functional equation and power law for `raneyStieltjes` across the entire slit plane
`raneySlitPlane s`: `U = 1 + w U^s` and `raneyStieltjes s p w = (raneyStieltjes s 1 w)^p`. -/
theorem raneyStieltjes_functional_eq {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {w : ℂ}
    (hw : w ∈ raneySlitPlane s) :
    raneyStieltjes s 1 w = 1 + w * (raneyStieltjes s 1 w) ^ s ∧
      raneyStieltjes s p w = (raneyStieltjes s 1 w) ^ p := by
  have han1 := analyticOnNhd_raneyStieltjes hs le_rfl
  have hanp := analyticOnNhd_raneyStieltjes hs hp
  have h0_mem : (0 : ℂ) ∈ raneySlitPlane s := mem_raneySlitPlane_iff.mpr (Or.inr (zetaC_pos hs))
  have hball_nhd : Metric.ball (0 : ℂ) (zetaC s) ∈ 𝓝 (0 : ℂ) :=
    Metric.ball_mem_nhds 0 (zetaC_pos hs)
  have h1 : raneyStieltjes s 1 w = 1 + w * (raneyStieltjes s 1 w) ^ s := by
    have hrhs : AnalyticOnNhd ℂ (fun z : ℂ ↦ 1 + z * (raneyStieltjes s 1 z) ^ s)
        (raneySlitPlane s) := fun z hz ↦
      analyticAt_const.add (analyticAt_id.mul ((han1 z hz).pow s))
    have hev : raneyStieltjes s 1 =ᶠ[𝓝 (0 : ℂ)] fun z ↦ 1 + z * (raneyStieltjes s 1 z) ^ s :=
      eventually_of_mem hball_nhd fun z hz ↦ by
        dsimp only
        have hzn : ‖z‖ < zetaC s := by simpa [Metric.mem_ball, dist_zero_right] using hz
        rw [raneyStieltjes_eq_UFunc_pow hs le_rfl hzn, pow_one]
        exact UFunc_functional_eq hs hzn
    exact han1.eqOn_of_preconnected_of_eventuallyEq hrhs
      (isConnected_raneySlitPlane hs).isPreconnected h0_mem hev hw
  have hp_eq : raneyStieltjes s p w = (raneyStieltjes s 1 w) ^ p := by
    have hrhs : AnalyticOnNhd ℂ (fun z : ℂ ↦ (raneyStieltjes s 1 z) ^ p) (raneySlitPlane s) :=
      fun z hz ↦ (han1 z hz).pow p
    have hev : raneyStieltjes s p =ᶠ[𝓝 (0 : ℂ)] fun z ↦ (raneyStieltjes s 1 z) ^ p :=
      eventually_of_mem hball_nhd fun z hz ↦ by
        dsimp only
        have hzn : ‖z‖ < zetaC s := by simpa [Metric.mem_ball, dist_zero_right] using hz
        rw [raneyStieltjes_eq_UFunc_pow hs hp hzn, raneyStieltjes_eq_UFunc_pow hs le_rfl hzn,
          pow_one]
    exact hanp.eqOn_of_preconnected_of_eventuallyEq hrhs
      (isConnected_raneySlitPlane hs).isPreconnected h0_mem hev hw
  exact ⟨h1, hp_eq⟩

/-- Multiplicative convolution factorization of `gpCont` on `gpSlitPlane s`:
$\mathcal G_p(u) = \int_{\mathbb{R}} \omega_{s,p}(x) I_{s,p}(u x)\,dx$. -/
theorem gpCont_eq_integral_raneyStieltjes {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {u : ℂ}
    (hu : u ∈ gpSlitPlane s) :
    gpCont s p u = ∫ x : ℝ, (raneyDensity s p x : ℂ) * raneyStieltjes s p (u * (x : ℂ)) := by
  have hu' : u ∈ cutSlitPlane (tauS s ^ 2)⁻¹ := by
    rwa [tauS_sq_eq_inv_zetaC_sq, inv_inv]
  obtain ⟨m, hm_pos, hm_bd⟩ := exists_lower_bound_norm_one_sub (pow_pos (tauS_pos hs) 2) hu'
  let g : ℝ → ℂ := Set.piecewise (Set.Icc 0 (tauS s ^ 2)) (fun t : ℝ ↦ (1 - u * (t : ℂ))⁻¹) 0
  have hg_cont : ContinuousOn (fun t : ℝ ↦ (1 - u * (t : ℂ))⁻¹) (Set.Icc 0 (tauS s ^ 2)) :=
    (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).continuousOn.inv₀
      fun t ht ↦ one_sub_mul_ne_zero_of_mem_cutSlitPlane hu' ht
  have hg_meas : AEStronglyMeasurable g volume :=
    (hg_cont.measurable_piecewise continuousOn_const measurableSet_Icc).aestronglyMeasurable
  have hg_bd : ∃ C, ∀ t ∈ Set.Icc 0 (tauS s ^ 2), ‖g t‖ ≤ C :=
    ⟨m⁻¹, fun t ht ↦ by
      dsimp only [g]
      rw [Set.piecewise_eq_of_mem _ _ _ ht, norm_inv]
      exact inv_anti₀ hm_pos (hm_bd t ht)⟩
  have hfub := integral_mul_gpSpectralDensity_eq_double_integral hs hp hg_meas hg_bd
  have hlhs : gpCont s p u = ∫ t : ℝ, g t * (gpSpectralDensity s p t : ℂ) := by
    rw [gpCont_def]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    by_cases ht : t ∈ Set.Icc 0 (tauS s ^ 2)
    · simp only [g, Set.piecewise_eq_of_mem _ _ _ ht, div_eq_mul_inv, mul_comm]
    · simp [gpSpectralDensity_eq_zero_of_not_mem s p fun h ↦ ht (Set.Ioo_subset_Icc_self h)]
  rw [hlhs, hfub]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  by_cases hx : x ∈ Set.Ioo 0 (tauS s)
  · congr 1
    rw [raneyStieltjes_def]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    dsimp only
    by_cases hy : y ∈ Set.Ioo 0 (tauS s)
    · have hxy : x * y ∈ Set.Icc 0 (tauS s ^ 2) :=
        ⟨mul_nonneg hx.1.le hy.1.le, by nlinarith [hx.2, hy.2, hx.1, hy.1]⟩
      simp only [g, Set.piecewise_eq_of_mem _ _ _ hxy, div_eq_mul_inv, Complex.ofReal_mul]
      ring
    · simp [raneyDensity_eq_zero_of_not_mem s p hy]
  · simp [raneyDensity_eq_zero_of_not_mem s p hx]

end AnalyticContinuation

/-! ### 4. Continued Scalar Gram Weights (`\label{def:continued-weights}`) -/

section ContinuedGramWeights

/-- **Continued scalar Gram weight (`\label{def:continued-weights}`, `\eqref{eq:sigma-tilde}`):**
$\sigma_p^{\mathrm{cont}}(u) := \frac{1}{p}\bigl(p + s u \frac{d}{du}\bigr)^2 \mathcal G_p(u)$
on the slit plane $\mathbb{C} \setminus [\zeta_c^2, \infty)$. -/
noncomputable def gramWeightCont (s p : ℕ) (u : ℂ) : ℂ :=
  (1 / (p : ℂ)) * ((eulerOp s p)^[2] (gpCont s p) u)

theorem gramWeightCont_def (s p : ℕ) (u : ℂ) :
    gramWeightCont s p u = (1 / (p : ℂ)) * ((eulerOp s p)^[2] (gpCont s p) u) := by rfl

private lemma analyticOnNhd_eulerOp (s p : ℕ) {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (eulerOp s p f) U := fun u hu ↦ by
  have hEq : eulerOp s p f = fun z : ℂ ↦ (p : ℂ) * f z + (s : ℂ) * z * deriv f z := by
    ext z; exact eulerOp_def s p f z
  rw [hEq]
  exact (analyticAt_const.mul (hf u hu)).add
    ((analyticAt_const.mul analyticAt_id).mul (hf u hu).deriv)

/-- Holomorphicity of `gramWeightCont s p` on `gpSlitPlane s`
(`\label{def:continued-weights}`). -/
theorem analyticOnNhd_gramWeightCont {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    AnalyticOnNhd ℂ (gramWeightCont s p) (gpSlitPlane s) := fun u hu ↦ by
  have h2 := analyticOnNhd_eulerOp s p (analyticOnNhd_eulerOp s p (analyticOnNhd_gpCont hs hp)) u hu
  exact analyticAt_const.mul h2

private lemma eulerOp_congr_of_eventuallyEq (s p : ℕ) {f g : ℂ → ℂ} {u : ℂ}
    (h : f =ᶠ[𝓝 u] g) :
    eulerOp s p f =ᶠ[𝓝 u] eulerOp s p g := by
  obtain ⟨V, hV_mem, hV_eq⟩ := eventually_iff_exists_mem.mp h
  obtain ⟨W, hW_sub, hW_open, huW⟩ := mem_nhds_iff.mp hV_mem
  refine eventually_of_mem (hW_open.mem_nhds huW) fun z hz ↦ ?_
  have hz_eq : f =ᶠ[𝓝 z] g :=
    eventually_of_mem (hW_open.mem_nhds hz) fun w hw ↦ hV_eq w (hW_sub hw)
  rw [eulerOp_def, eulerOp_def, hV_eq z (hW_sub hz), hz_eq.deriv_eq]

/-- **Agreement of `gramWeightCont` with `gramWeight` in the subcritical disk
(`\label{def:continued-weights}`):** for `|ζ| < zetaC s`,
$\sigma_p^{\mathrm{cont}}(\zeta^2) = \sigma_p(\zeta)$. -/
theorem gramWeightCont_eq_gramWeight {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {ζ : ℝ}
    (hζ : |ζ| < zetaC s) :
    gramWeightCont s p ((ζ : ℂ) ^ 2) = (gramWeight s p ζ : ℂ) := by
  have hu : ‖(ζ : ℂ) ^ 2‖ < zetaC s ^ 2 := by
    simpa using pow_lt_pow_left₀ (n := 2) hζ (abs_nonneg ζ) (by norm_num)
  have hball : Metric.ball (0 : ℂ) (zetaC s ^ 2) ∈ 𝓝 ((ζ : ℂ) ^ 2) :=
    Metric.isOpen_ball.mem_nhds (by simpa [Metric.mem_ball, dist_zero_right] using hu)
  have hev0 : gpCont s p =ᶠ[𝓝 ((ζ : ℂ) ^ 2)] gpPowerSeries s p :=
    eventually_of_mem hball fun w hw ↦
      gpCont_eq_gpPowerSeries hs hp (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  have hev2 := eulerOp_congr_of_eventuallyEq s p (eulerOp_congr_of_eventuallyEq s p hev0)
  rw [gramWeightCont_def, gramWeight_eq_eulerOp_sq hs hp hζ]
  exact congrArg ((1 / (p : ℂ)) * ·) hev2.eq_of_nhds

private lemma deriv_conj_symm {f : ℂ → ℂ} {U : Set ℂ}
    (hf : DifferentiableOn ℂ f U) (hU_open : IsOpen U)
    (hconj : ∀ w ∈ U, f (starRingEnd ℂ w) = starRingEnd ℂ (f w))
    {u : ℂ} (hu : u ∈ U) :
    deriv f (starRingEnd ℂ u) = starRingEnd ℂ (deriv f u) := by
  have hf_u : HasDerivAt f (deriv f u) u :=
    (hf.differentiableAt (hU_open.mem_nhds hu)).hasDerivAt
  have hsl : Tendsto (fun t : ℂ ↦ t⁻¹ • (f (u + t) - f u)) (𝓝[≠] 0) (𝓝 (deriv f u)) :=
    hasDerivAt_iff_tendsto_slope_zero.mp hf_u
  have hconj_nhds : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using (Complex.continuous_conj.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t ht ↦ mt (congrArg (starRingEnd ℂ)) (by simpa using ht)⟩
  have hcomp : Tendsto
      (fun t : ℂ ↦ starRingEnd ℂ ((starRingEnd ℂ t)⁻¹ • (f (u + starRingEnd ℂ t) - f u)))
      (𝓝[≠] (0 : ℂ)) (𝓝 (starRingEnd ℂ (deriv f u))) :=
    (Complex.continuous_conj.tendsto _).comp (hsl.comp hconj_nhds)
  have hmem : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), u + starRingEnd ℂ t ∈ U :=
    ((continuousAt_const.add Complex.continuous_conj.continuousAt).eventually
      (hU_open.mem_nhds (by simpa using hu))).filter_mono nhdsWithin_le_nhds
  have hd_cu : HasDerivAt f (starRingEnd ℂ (deriv f u)) (starRingEnd ℂ u) := by
    refine hasDerivAt_iff_tendsto_slope_zero.mpr (hcomp.congr' (hmem.mono fun t ht ↦ ?_))
    dsimp only [smul_eq_mul]
    rw [map_mul, map_inv₀, map_sub, Complex.conj_conj, ← hconj _ ht, ← hconj u hu, map_add,
      Complex.conj_conj]
  exact hd_cu.deriv

private lemma eulerOp_conj_symm (s p : ℕ) {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) (hU_open : IsOpen U)
    (hconj : ∀ w ∈ U, f (starRingEnd ℂ w) = starRingEnd ℂ (f w)) :
    ∀ u ∈ U, eulerOp s p f (starRingEnd ℂ u) = starRingEnd ℂ (eulerOp s p f u) := fun u hu ↦ by
  rw [eulerOp_def, eulerOp_def, hconj u hu, deriv_conj_symm hf.differentiableOn hU_open hconj hu]
  simp

/-- Schwarz reflection symmetry of `gramWeightCont` on `gpSlitPlane s`:
$\sigma_p^{\mathrm{cont}}(\bar{u}) = \overline{\sigma_p^{\mathrm{cont}}(u)}$. -/
theorem gramWeightCont_conj {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {u : ℂ}
    (hu : u ∈ gpSlitPlane s) :
    gramWeightCont s p (starRingEnd ℂ u) = starRingEnd ℂ (gramWeightCont s p u) := by
  have hU_open := isOpen_gpSlitPlane s
  have hc1 := eulerOp_conj_symm s p (analyticOnNhd_gpCont hs hp) hU_open
    (fun w _ ↦ gpCont_conj s p w)
  have hc2 := eulerOp_conj_symm s p (analyticOnNhd_eulerOp s p (analyticOnNhd_gpCont hs hp))
    hU_open hc1 u hu
  rw [gramWeightCont_def, gramWeightCont_def]
  change (1 / (p : ℂ)) * eulerOp s p (eulerOp s p (gpCont s p)) (starRingEnd ℂ u) =
    starRingEnd ℂ ((1 / (p : ℂ)) * eulerOp s p (eulerOp s p (gpCont s p)) u)
  rw [hc2]
  simp

end ContinuedGramWeights

end Papers.arxiv_2603_23424
