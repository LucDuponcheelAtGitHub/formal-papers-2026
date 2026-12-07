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

public import Papers.arxiv_2603_23424.CutBoundaryValues

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Resonant Branch-Point Expansion, Edge Density, and Divergence Mechanism

Formalizes the local resonant expansion `\label{thm:resonant-expansion}`
(`\eqref{eq:resonant-expansion}`), closed-form logarithmic coefficient `\label{prop:B1-closed}`
(`\eqref{eq:B1-closed}`), rational-over-$\pi$ corollary `\label{cor:B1-rational}`, Gram-weight
logarithmic divergence mechanism `\label{cor:divergence-mechanism}`, discontinuity density
`\label{def:discontinuity}` (`\eqref{eq:rho-def}`), and nonvanishing edge density
`\label{thm:edge-density}` (`\eqref{eq:rho-edge}`) in Section `\ref{sec:regime-2}` and Appendix
`\ref{app:B1}` of `arXiv:2603.23424v2`.

## Main declarations

* `Papers.«arxiv-2603.23424».edgeLogCoeff`,
  `Papers.«arxiv-2603.23424».edgeLogCoeff_eq_neg_half_gpAsympConst`,
  `Papers.«arxiv-2603.23424».edgeLogCoeff_neg`.
* `Papers.«arxiv-2603.23424».thm_resonant_expansion`, `Papers.«arxiv-2603.23424».prop_B1_closed`,
  `Papers.«arxiv-2603.23424».gpCont_sub_asymp_li3_contDiffOn`,
  `Papers.«arxiv-2603.23424».gramWeightCont_resonant_decomp`,
  `Papers.«arxiv-2603.23424».cor_divergence_mechanism`.
* `Papers.«arxiv-2603.23424».rhoDiscontinuityLiteral`,
  `Papers.«arxiv-2603.23424».rhoDiscontinuity`, `Papers.«arxiv-2603.23424».rhoEdgeVal`,
  `Papers.«arxiv-2603.23424».rho_edge_erratum_counterexample`,
  `Papers.«arxiv-2603.23424».thm_edge_density`, `Papers.«arxiv-2603.23424».cor_B1_rational`.

## Source correspondence

* Section `\ref{sec:regime-2}` (`sections/regime-ii.tex` of `arXiv:2603.23424v2`):
  `\label{thm:resonant-expansion}` (`\eqref{eq:resonant-expansion}`),
  `\label{cor:divergence-mechanism}`, `\label{def:discontinuity}` (`\eqref{eq:rho-def}`),
  `\label{thm:edge-density}` (`\eqref{eq:rho-edge}`).
* Appendix `\ref{app:B1}` (`appendices/app-log-coefficient.tex`):
  `\label{prop:B1-closed}` (`\eqref{eq:B1-closed}`), `\label{cor:B1-rational}`.

## Formalization notes

* `\label{def:discontinuity}` and `\label{thm:edge-density}` (`sections/regime-ii.tex:520-599`):
  `\eqref{eq:rho-def}` defines
  $\rho_p(u) := -\frac{1}{2\pi i}\mathrm{Disc}\,\sigma_p^{\mathrm{cont}}(u)$ while the proof uses
  $\mathrm{Disc}\,\log(1 - u/\zeta_c^2) = +2\pi i$. On the principal branch `Complex.log`,
  $\mathrm{Disc}\,\log(1 - u/\zeta_c^2) = -2\pi i$, so `rhoDiscontinuityLiteral` tends to
  `+(2 s^2 / p) edgeLogCoeff s p < 0` (`rho_edge_erratum_counterexample`, e.g. `-4 / π` at
  `s = 2, p = 1`). Under the repaired resolvent sign (`rhoDiscontinuity`), `thm_edge_density` holds
  with positive limit `-(2 s^2 / p) edgeLogCoeff s p > 0`, matching `\eqref{eq:rho-edge}`,
  `\eqref{eq:perron}`, and Figure `\ref{fig:gp-rho}`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2603_23424

/-! ### 1. Branch-Point Logarithmic Coefficient and Local Slit Helpers -/

section BranchPointCoeffAndHelpers

/-- Closed-form logarithmic coefficient at the branch point (`\label{prop:B1-closed}`,
`\eqref{eq:B1-closed}`):
$B(\zeta_c^2) = -\frac{p^2}{4\pi}\frac{s^{2p-1}}{(s-1)^{2p+1}}$. -/
noncomputable def edgeLogCoeff (s p : ℕ) : ℝ :=
  -((p : ℝ) ^ 2 / (4 * Real.pi)) * ((s : ℝ) ^ (2 * p - 1) / (((s : ℝ) - 1) ^ (2 * p + 1)))

theorem edgeLogCoeff_def (s p : ℕ) :
    edgeLogCoeff s p =
      -((p : ℝ) ^ 2 / (4 * Real.pi)) *
        ((s : ℝ) ^ (2 * p - 1) / (((s : ℝ) - 1) ^ (2 * p + 1))) := by rfl

/-- Relation `edgeLogCoeff s p = -(1 / 2) * gpAsympConst s p`
(`appendices/app-log-coefficient.tex`). -/
theorem edgeLogCoeff_eq_neg_half_gpAsympConst (s p : ℕ) :
    edgeLogCoeff s p = -(1 / 2) * gpAsympConst s p := by
  rw [edgeLogCoeff_def, gpAsympConst_def]
  ring

/-- Strict negativity `B(\zeta_c^2) < 0` for `2 ≤ s` and `1 ≤ p`
(`\label{thm:resonant-expansion}`, `\label{prop:B1-closed}`). -/
theorem edgeLogCoeff_neg {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) : edgeLogCoeff s p < 0 := by
  rw [edgeLogCoeff_eq_neg_half_gpAsympConst]
  linarith [gpAsympConst_pos hs hp]

/-- The scaled coordinate `1 - u / ζ_c^2` lies in `Complex.slitPlane` if and only if
`u ∈ gpSlitPlane s`. -/
theorem mem_slitPlane_one_sub_div_zetaC_sq_iff {s : ℕ} (hs : 2 ≤ s) {u : ℂ} :
    1 - u / ((zetaC s ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane ↔ u ∈ gpSlitPlane s := by
  have hzc2 : 0 < zetaC s ^ 2 := pow_pos (zetaC_pos hs) 2
  rw [Complex.mem_slitPlane_iff, mem_gpSlitPlane_iff]
  have hre : (1 - u / ((zetaC s ^ 2 : ℝ) : ℂ)).re = 1 - u.re / zetaC s ^ 2 := by
    rw [Complex.sub_re, Complex.one_re, Complex.div_ofReal_re]
  have him : (1 - u / ((zetaC s ^ 2 : ℝ) : ℂ)).im = -(u.im / zetaC s ^ 2) := by
    rw [Complex.sub_im, Complex.one_im, Complex.div_ofReal_im, zero_sub]
  rw [hre, him, neg_ne_zero, div_ne_zero_iff]
  constructor
  · rintro (hpos | ⟨hne, _⟩)
    · right
      exact (div_lt_one hzc2).mp (by linarith)
    · left
      exact hne
  · rintro (him_ne | hlt)
    · right
      exact ⟨him_ne, hzc2.ne'⟩
    · left
      have := (div_lt_one hzc2).mpr hlt
      linarith

private lemma analyticOnNhd_log_slitPlane : AnalyticOnNhd ℂ Complex.log Complex.slitPlane :=
  DifferentiableOn.analyticOnNhd
    (fun _ hw ↦
      (Complex.hasStrictDerivAt_log hw).hasDerivAt.differentiableAt.differentiableWithinAt)
    Complex.isOpen_slitPlane

private lemma complex_arg_pos_of_im_pos_local {w : ℂ} (hw : 0 < w.im) : 0 < w.arg := by
  have hw_ne : w ≠ 0 := fun h0 ↦ hw.ne' (by simp [h0])
  have hsin_pos : 0 < Real.sin w.arg := by
    rw [Complex.sin_arg]
    exact div_pos hw (norm_pos_iff.mpr hw_ne)
  by_contra hle
  rw [not_lt] at hle
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hle)
    (by linarith [Complex.neg_pi_lt_arg w])
  rw [Real.sin_neg] at hsin_nn
  linarith

private lemma complex_arg_neg_of_im_neg_local {w : ℂ} (hw : w.im < 0) : w.arg < 0 := by
  have hw_ne : w ≠ 0 := fun h0 ↦ hw.ne (by simp [h0])
  have hsin_neg : Real.sin w.arg < 0 := by
    rw [Complex.sin_arg]
    exact div_neg_of_neg_of_pos hw (norm_pos_iff.mpr hw_ne)
  by_contra hnn
  rw [not_lt] at hnn
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hnn (Complex.arg_le_pi w)
  linarith

private lemma complex_log_neg_of_im_pos_local {w : ℂ} (hw : 0 < w.im) :
    Complex.log (-w) = Complex.log w - Real.pi * Complex.I := by
  have hw_ne : w ≠ 0 := fun h0 ↦ hw.ne' (by simp [h0])
  let z : ℂ := Complex.log w - Real.pi * Complex.I
  have hexp : Complex.exp z = -w := by
    dsimp only [z]
    rw [Complex.exp_sub, Complex.exp_log hw_ne, Complex.exp_pi_mul_I]
    ring
  have harg_pos : 0 < w.arg := complex_arg_pos_of_im_pos_local hw
  have him_gt : -Real.pi < z.im := by
    simp only [z, Complex.sub_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    linarith [Complex.neg_pi_lt_arg w]
  have him_le : z.im ≤ Real.pi := by
    simp only [z, Complex.sub_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    linarith [Complex.arg_le_pi w, Real.pi_pos]
  rw [← hexp, Complex.log_exp him_gt him_le]

private lemma complex_log_neg_of_im_neg_local {w : ℂ} (hw : w.im < 0) :
    Complex.log (-w) = Complex.log w + Real.pi * Complex.I := by
  have hw_ne : w ≠ 0 := fun h0 ↦ hw.ne (by simp [h0])
  let z : ℂ := Complex.log w + Real.pi * Complex.I
  have hexp : Complex.exp z = -w := by
    dsimp only [z]
    rw [Complex.exp_add, Complex.exp_log hw_ne, Complex.exp_pi_mul_I, mul_neg_one]
  have harg_neg : w.arg < 0 := complex_arg_neg_of_im_neg_local hw
  have him_gt : -Real.pi < z.im := by
    simp only [z, Complex.add_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    linarith [Complex.neg_pi_lt_arg w, Real.pi_pos]
  have him_le : z.im ≤ Real.pi := by
    simp only [z, Complex.add_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    linarith
  rw [← hexp, Complex.log_exp him_gt him_le]

private lemma deriv_conj_symm_ball {f : ℂ → ℂ} {c : ℝ} {r : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (c : ℂ) r))
    (hconj : ∀ u ∈ Metric.ball (c : ℂ) r, f (starRingEnd ℂ u) = starRingEnd ℂ (f u))
    {u : ℂ} (hu : u ∈ Metric.ball (c : ℂ) r) :
    deriv f (starRingEnd ℂ u) = starRingEnd ℂ (deriv f u) := by
  have hU_open : IsOpen (Metric.ball (c : ℂ) r) := Metric.isOpen_ball
  have hf_u : HasDerivAt f (deriv f u) u :=
    (hf.differentiableOn.differentiableAt (hU_open.mem_nhds hu)).hasDerivAt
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
  have hcu : starRingEnd ℂ u ∈ Metric.ball (c : ℂ) r := by
    have hc : starRingEnd ℂ (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
    rw [Metric.mem_ball, ← hc, Complex.dist_conj_conj]
    exact hu
  have hmem : ∀ᶠ t : ℂ in 𝓝[≠] (0 : ℂ), u + starRingEnd ℂ t ∈ Metric.ball (c : ℂ) r :=
    ((continuousAt_const.add Complex.continuous_conj.continuousAt).eventually
      (hU_open.mem_nhds (by simpa using hu))).filter_mono nhdsWithin_le_nhds
  have hd_cu : HasDerivAt f (starRingEnd ℂ (deriv f u)) (starRingEnd ℂ u) := by
    refine hasDerivAt_iff_tendsto_slope_zero.mpr (hcomp.congr' (hmem.mono fun t ht ↦ ?_))
    dsimp only [smul_eq_mul]
    rw [map_mul, map_inv₀, map_sub, Complex.conj_conj, ← hconj _ ht, ← hconj u hu, map_add,
      Complex.conj_conj]
  exact hd_cu.deriv

private lemma ball_ofReal_conj_symm {c r : ℝ} {u : ℂ} (hu : u ∈ Metric.ball (c : ℂ) r) :
    starRingEnd ℂ u ∈ Metric.ball (c : ℂ) r := by
  have hc : starRingEnd ℂ (c : ℂ) = (c : ℂ) := Complex.conj_ofReal c
  rw [Metric.mem_ball, ← hc, Complex.dist_conj_conj]
  exact hu

private lemma tendsto_add_mul_I_gt {u₀ : ℝ} :
    Tendsto (fun ε : ℝ ↦ (u₀ : ℂ) + (ε : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 (u₀ : ℂ)) := by
  have hc : ContinuousAt (fun ε : ℝ ↦ (u₀ : ℂ) + (ε : ℂ) * Complex.I) 0 :=
    continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
  have h0 : (u₀ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = (u₀ : ℂ) := by simp
  exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds

private lemma tendsto_sub_mul_I_gt {u₀ : ℝ} :
    Tendsto (fun ε : ℝ ↦ (u₀ : ℂ) - (ε : ℂ) * Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 (u₀ : ℂ)) := by
  have hc : ContinuousAt (fun ε : ℝ ↦ (u₀ : ℂ) - (ε : ℂ) * Complex.I) 0 :=
    continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
  have h0 : (u₀ : ℂ) - ((0 : ℝ) : ℂ) * Complex.I = (u₀ : ℂ) := by simp
  exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds

private lemma tendsto_log_one_sub_div_upper {s : ℕ} (hs : 2 ≤ s) {u₀ : ℝ}
    (hu₀ : zetaC s ^ 2 < u₀) :
    Tendsto (fun ε : ℝ ↦
      Complex.log (1 - ((u₀ : ℂ) + (ε : ℂ) * Complex.I) / ((zetaC s ^ 2 : ℝ) : ℂ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((Real.log (u₀ / zetaC s ^ 2 - 1) : ℂ) - (Real.pi : ℂ) * Complex.I)) := by
  have hzc2 : 0 < zetaC s ^ 2 := pow_pos (zetaC_pos hs) 2
  have hw0 : 0 < u₀ / zetaC s ^ 2 - 1 := sub_pos.mpr ((one_lt_div hzc2).mpr hu₀)
  have hneg : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      Complex.log (1 - ((u₀ : ℂ) + (ε : ℂ) * Complex.I) / ((zetaC s ^ 2 : ℝ) : ℂ)) =
        Complex.log (((u₀ / zetaC s ^ 2 - 1 : ℝ) : ℂ) +
          ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I) - (Real.pi : ℂ) * Complex.I := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have him : 0 < (((u₀ / zetaC s ^ 2 - 1 : ℝ) : ℂ) +
        ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I).im := by
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
      exact div_pos hε hzc2
    have hid : 1 - ((u₀ : ℂ) + (ε : ℂ) * Complex.I) / ((zetaC s ^ 2 : ℝ) : ℂ) =
        -(((u₀ / zetaC s ^ 2 - 1 : ℝ) : ℂ) + ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hid, complex_log_neg_of_im_pos_local him]
  have hslit : ((u₀ / zetaC s ^ 2 - 1 : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [Complex.ofReal_re]; exact hw0))
  have hcont_in : Tendsto (fun ε : ℝ ↦
      ((u₀ / zetaC s ^ 2 - 1 : ℝ) : ℂ) + ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I)
      (𝓝[>] (0 : ℝ)) (𝓝 ((u₀ / zetaC s ^ 2 - 1 : ℝ) : ℂ)) := by
    have hc : ContinuousAt (fun ε : ℝ ↦
        ((u₀ / zetaC s ^ 2 - 1 : ℝ) : ℂ) + ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I) 0 :=
      continuousAt_const.add
        ((Complex.continuous_ofReal.comp (continuous_id.div_const _)).continuousAt.mul
          continuousAt_const)
    have h0 : ((u₀ / zetaC s ^ 2 - 1 : ℝ) : ℂ) +
        (((0 : ℝ) / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I = ((u₀ / zetaC s ^ 2 - 1 : ℝ) : ℂ) := by
      simp
    exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
  have hlog_t : Tendsto (fun ε : ℝ ↦
      Complex.log (((u₀ / zetaC s ^ 2 - 1 : ℝ) : ℂ) + ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I) -
        (Real.pi : ℂ) * Complex.I)
      (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.log ((u₀ / zetaC s ^ 2 - 1 : ℝ) : ℂ) - (Real.pi : ℂ) * Complex.I)) :=
    (((Complex.hasDerivAt_log hslit).differentiableAt.continuousAt.tendsto).comp
      hcont_in).sub_const _
  rw [← Complex.ofReal_log hw0.le] at hlog_t
  exact hlog_t.congr' (hneg.mono fun _ h ↦ h.symm)

private lemma tendsto_log_one_sub_div_lower {s : ℕ} (hs : 2 ≤ s) {u₀ : ℝ}
    (hu₀ : zetaC s ^ 2 < u₀) :
    Tendsto (fun ε : ℝ ↦
      Complex.log (1 - ((u₀ : ℂ) - (ε : ℂ) * Complex.I) / ((zetaC s ^ 2 : ℝ) : ℂ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 ((Real.log (u₀ / zetaC s ^ 2 - 1) : ℂ) + (Real.pi : ℂ) * Complex.I)) := by
  have hzc2 : 0 < zetaC s ^ 2 := pow_pos (zetaC_pos hs) 2
  have hw0 : 0 < u₀ / zetaC s ^ 2 - 1 := sub_pos.mpr ((one_lt_div hzc2).mpr hu₀)
  have hneg : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      Complex.log (1 - ((u₀ : ℂ) - (ε : ℂ) * Complex.I) / ((zetaC s ^ 2 : ℝ) : ℂ)) =
        Complex.log (((u₀ / zetaC s ^ 2 - 1 : ℝ) : ℂ) -
          ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I) + (Real.pi : ℂ) * Complex.I := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have him : (((u₀ / zetaC s ^ 2 - 1 : ℝ) : ℂ) -
        ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I).im < 0 := by
      simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.I_re, mul_zero, add_zero, zero_sub, neg_lt_zero]
      exact div_pos hε hzc2
    have hid : 1 - ((u₀ : ℂ) - (ε : ℂ) * Complex.I) / ((zetaC s ^ 2 : ℝ) : ℂ) =
        -(((u₀ / zetaC s ^ 2 - 1 : ℝ) : ℂ) - ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [hid, complex_log_neg_of_im_neg_local him]
  have hslit : ((u₀ / zetaC s ^ 2 - 1 : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by rw [Complex.ofReal_re]; exact hw0))
  have hcont_in : Tendsto (fun ε : ℝ ↦
      ((u₀ / zetaC s ^ 2 - 1 : ℝ) : ℂ) - ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I)
      (𝓝[>] (0 : ℝ)) (𝓝 ((u₀ / zetaC s ^ 2 - 1 : ℝ) : ℂ)) := by
    have hc : ContinuousAt (fun ε : ℝ ↦
        ((u₀ / zetaC s ^ 2 - 1 : ℝ) : ℂ) - ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I) 0 :=
      continuousAt_const.sub
        ((Complex.continuous_ofReal.comp (continuous_id.div_const _)).continuousAt.mul
          continuousAt_const)
    have h0 : ((u₀ / zetaC s ^ 2 - 1 : ℝ) : ℂ) -
        (((0 : ℝ) / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I = ((u₀ / zetaC s ^ 2 - 1 : ℝ) : ℂ) := by
      simp
    exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
  have hlog_t : Tendsto (fun ε : ℝ ↦
      Complex.log (((u₀ / zetaC s ^ 2 - 1 : ℝ) : ℂ) - ((ε / zetaC s ^ 2 : ℝ) : ℂ) * Complex.I) +
        (Real.pi : ℂ) * Complex.I)
      (𝓝[>] (0 : ℝ))
      (𝓝 (Complex.log ((u₀ / zetaC s ^ 2 - 1 : ℝ) : ℂ) + (Real.pi : ℂ) * Complex.I)) :=
    (((Complex.hasDerivAt_log hslit).differentiableAt.continuousAt.tendsto).comp
      hcont_in).add_const _
  rw [← Complex.ofReal_log hw0.le] at hlog_t
  exact hlog_t.congr' (hneg.mono fun _ h ↦ h.symm)

end BranchPointCoeffAndHelpers

/-! ### 2. Resonant Expansion (`\label{thm:resonant-expansion}`) and `B(\zeta_c^2)`
(`\label{prop:B1-closed}`) -/

section ResonantExpansionAndB1

/-- **Theorem (`\label{thm:resonant-expansion}`, `\eqref{eq:resonant-expansion}`):**
for `2 ≤ s` and `1 ≤ p`, there exist `r > 0` and Schwarz-symmetric analytic
functions `A, B` on `Metric.ball (ζ_c ^ 2 : ℂ) r` such that identically on
`Metric.ball (ζ_c ^ 2 : ℂ) r ∩ gpSlitPlane s`,
$\mathcal G_p(u) = A(u) + B(u)\,(1 - u / \zeta_c^2)^2 \log(1 - u / \zeta_c^2)$,
with $B(\zeta_c^2) = \text{edgeLogCoeff } s\, p < 0$. -/
theorem thm_resonant_expansion {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    ∃ (r : ℝ) (A B : ℂ → ℂ), 0 < r ∧
      AnalyticOnNhd ℂ A (Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r) ∧
      AnalyticOnNhd ℂ B (Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r) ∧
      (∀ u ∈ Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r,
        A (starRingEnd ℂ u) = starRingEnd ℂ (A u) ∧
        B (starRingEnd ℂ u) = starRingEnd ℂ (B u)) ∧
      (∀ u ∈ Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r ∩ gpSlitPlane s,
        gpCont s p u =
          A u + B u * (1 - u / ((zetaC s ^ 2 : ℝ) : ℂ)) ^ 2 *
            Complex.log (1 - u / ((zetaC s ^ 2 : ℝ) : ℂ))) ∧
      B ((zetaC s ^ 2 : ℝ) : ℂ) = (edgeLogCoeff s p : ℂ) ∧
      edgeLogCoeff s p < 0 := by
  let b : ℝ := tauS s ^ 2
  have hb_pos : 0 < b := pow_pos (tauS_pos hs) 2
  let a : ℝ := b / 2
  have ha_pos : 0 < a := half_pos hb_pos
  have ha_lt_b : a < b := half_lt_self hb_pos
  obtain ⟨W, Ψ, D_slope, hW_open, hW_sub, _, hΨ_ana, hD_ana, hΨ_symm, hD_symm, hΨ_tau, _,
      hdecomp⟩ :=
    exists_gpCont_dslope_decomp hs hp ⟨ha_pos, ha_lt_b⟩
  let z₀ : ℂ := ((zetaC s ^ 2 : ℝ) : ℂ)
  have hb_eq : b = (zetaC s ^ 2)⁻¹ := tauS_sq_eq_inv_zetaC_sq s
  have hzc2_pos : 0 < zetaC s ^ 2 := pow_pos (zetaC_pos hs) 2
  let Ω₁ : Set ℂ := {u : ℂ | 0 < u.re}
  let Ω₂ : Set ℂ := Ω₁ ∩ (fun u : ℂ ↦ u⁻¹) ⁻¹' W
  let Ω₃ : Set ℂ := {u : ℂ | 0 < (1 - u * (a : ℂ)).re}
  let Ω : Set ℂ := Ω₂ ∩ Ω₃
  have hΩ_open : IsOpen Ω := by
    have h1 : IsOpen Ω₁ := isOpen_lt continuous_const Complex.continuous_re
    have hinv_cont : ContinuousOn (fun u : ℂ ↦ u⁻¹) Ω₁ :=
      continuousOn_id.inv₀ fun u (hu : u ∈ Ω₁) h0 ↦ by
        dsimp only [Ω₁, Set.mem_ofPred_eq] at hu
        subst h0
        exact hu.ne' rfl
    have h2 : IsOpen Ω₂ := hinv_cont.isOpen_inter_preimage h1 hW_open
    have h3 : IsOpen Ω₃ :=
      isOpen_lt continuous_const (Complex.continuous_re.comp
        (continuous_const.sub (continuous_id.mul continuous_const)))
    exact h2.inter h3
  have hz₀_mem : z₀ ∈ Ω := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · dsimp only [Ω₁, Set.mem_ofPred_eq, z₀]; rw [Complex.ofReal_re]; exact hzc2_pos
    · change z₀⁻¹ ∈ W
      rw [show z₀⁻¹ = (b : ℂ) by dsimp [z₀]; rw [hb_eq, Complex.ofReal_inv]]
      exact hW_sub ⟨b, ⟨ha_lt_b.le, le_rfl⟩, rfl⟩
    · dsimp only [Ω₃, Set.mem_ofPred_eq, z₀]
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.ofReal_re]
      have hzc_ne : zetaC s ≠ 0 := (zetaC_pos hs).ne'
      have : zetaC s ^ 2 * a = 1 / 2 := by
        dsimp [a]; rw [hb_eq]; field_simp [hzc_ne]
      linarith
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ_open z₀ hz₀_mem
  let ball₀ : Set ℂ := Metric.ball z₀ r
  have hB_open : IsOpen ball₀ := Metric.isOpen_ball
  have hB_ne_zero : ∀ u ∈ ball₀, u ≠ 0 := fun u hu h0 ↦ by
    have hre := (hr_sub hu).1.1
    dsimp only [Ω₁, Set.mem_ofPred_eq] at hre
    subst h0
    exact hre.ne' rfl
  have hB_cut0a : ∀ u ∈ ball₀, ∀ t ∈ Set.Icc 0 a, 1 - u * (t : ℂ) ≠ 0 := by
    intro u hu t ht h0
    have h1a : 0 < 1 - u.re * a := by
      have := (hr_sub hu).2
      simpa [Ω₃] using this
    have hre := congrArg Complex.re h0
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.zero_re] at hre
    rcases le_or_gt u.re 0 with hur | hur
    · nlinarith [ht.1]
    · have : u.re * t ≤ u.re * a := mul_le_mul_of_nonneg_left ht.2 hur.le
      linarith
  let I_left : ℂ → ℂ := fun u ↦
    ∫ t in Set.Ioo 0 a, (gpSpectralDensity s p t : ℂ) / (1 - u * (t : ℂ))
  have hI_left_ana : AnalyticOnNhd ℂ I_left ball₀ :=
    analyticOnNhd_setIntegral_stieltjes_Ioo hB_open ha_pos.le
      ((integrable_gpSpectralDensity hs hp).integrableOn) hB_cut0a
  let A : ℂ → ℂ := fun u ↦
    I_left u - u⁻¹ * D_slope u⁻¹ +
      ((b : ℂ) - u⁻¹) ^ 2 * Ψ u⁻¹ * u⁻¹ * Complex.log (1 - u * (a : ℂ))
  let B : ℂ → ℂ := fun u ↦ -(u⁻¹ ^ 3) * Ψ u⁻¹
  have hA_ana : AnalyticOnNhd ℂ A ball₀ := fun u hu ↦ by
    have huΩ := hr_sub hu
    have hu0 := hB_ne_zero u hu
    have hinv : AnalyticAt ℂ (fun w : ℂ ↦ w⁻¹) u := analyticAt_inv hu0
    have hD_u : AnalyticAt ℂ (fun w : ℂ ↦ D_slope w⁻¹) u := (hD_ana u⁻¹ huΩ.1.2).comp hinv
    have hΨ_u : AnalyticAt ℂ (fun w : ℂ ↦ Ψ w⁻¹) u := (hΨ_ana u⁻¹ huΩ.1.2).comp hinv
    have hlin : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w * (a : ℂ)) u :=
      analyticAt_const.sub (analyticAt_id.mul analyticAt_const)
    have hlog1 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.log (1 - w * (a : ℂ))) u :=
      AnalyticAt.comp (f := fun w : ℂ ↦ 1 - w * (a : ℂ))
        (analyticOnNhd_log_slitPlane _ (Complex.mem_slitPlane_iff.mpr (Or.inl huΩ.2))) hlin
    have hpre : AnalyticAt ℂ (fun w : ℂ ↦ ((b : ℂ) - w⁻¹) ^ 2 * Ψ w⁻¹ * w⁻¹) u :=
      (((analyticAt_const.sub hinv).pow 2).mul hΨ_u).mul hinv
    exact ((hI_left_ana u hu).sub (hinv.mul hD_u)).add (hpre.mul hlog1)
  have hB_ana : AnalyticOnNhd ℂ B ball₀ := fun u hu ↦ by
    have hu0 := hB_ne_zero u hu
    have hinv : AnalyticAt ℂ (fun w : ℂ ↦ w⁻¹) u := analyticAt_inv hu0
    exact (hinv.pow 3).neg.mul ((hΨ_ana u⁻¹ (hr_sub hu).1.2).comp hinv)
  have hsymm : ∀ u ∈ ball₀,
      A (starRingEnd ℂ u) = starRingEnd ℂ (A u) ∧
      B (starRingEnd ℂ u) = starRingEnd ℂ (B u) := by
    intro u hu
    have huΩ := hr_sub hu
    have hI_conj : I_left (starRingEnd ℂ u) = starRingEnd ℂ (I_left u) := by
      dsimp only [I_left]
      rw [← integral_conj]
      refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
      rw [map_div₀, Complex.conj_ofReal, map_sub, map_one, map_mul, Complex.conj_ofReal]
    have hslit1a : 1 - u * (a : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl huΩ.2)
    have hlog_conj : Complex.log (1 - starRingEnd ℂ u * (a : ℂ)) =
        starRingEnd ℂ (Complex.log (1 - u * (a : ℂ))) := by
      rw [show 1 - starRingEnd ℂ u * (a : ℂ) = starRingEnd ℂ (1 - u * (a : ℂ)) by
        rw [map_sub, map_one, map_mul, Complex.conj_ofReal]]
      exact Complex.log_conj _ (Complex.slitPlane_arg_ne_pi hslit1a)
    have hD_c := hD_symm u⁻¹ huΩ.1.2
    have hΨ_c := hΨ_symm u⁻¹ huΩ.1.2
    constructor
    · dsimp only [A]
      rw [hI_conj, hlog_conj, ← map_inv₀ (starRingEnd ℂ) u, hD_c, hΨ_c]
      simp only [map_add, map_sub, map_mul, map_pow, map_inv₀, Complex.conj_ofReal]
    · dsimp only [B]
      rw [← map_inv₀ (starRingEnd ℂ) u, hΨ_c]
      simp only [map_neg, map_mul, map_pow, map_inv₀]
  have hdecomp_ball : ∀ u ∈ ball₀ ∩ gpSlitPlane s,
      gpCont s p u =
        A u + B u * (1 - u / z₀) ^ 2 * Complex.log (1 - u / z₀) := by
    intro u ⟨hu, hslit⟩
    have hu0 := hB_ne_zero u hu
    have huinv := (hr_sub hu).1.2
    rw [hdecomp u hslit hu0 huinv]
    have hτ2 : ((tauS s ^ 2 : ℝ) : ℂ) = (b : ℂ) := rfl
    have hz₀_ne : z₀ ≠ 0 := Complex.ofReal_ne_zero.mpr hzc2_pos.ne'
    have hb_z₀ : (b : ℂ) = z₀⁻¹ := by
      dsimp only [b, z₀]; rw [tauS_sq_eq_inv_zetaC_sq, Complex.ofReal_inv]
    have hw_eq : (b : ℂ) - u⁻¹ = -(u⁻¹) * (1 - u / z₀) := by
      rw [hb_z₀]
      field_simp [hu0, hz₀_ne]
      ring
    dsimp only [A, B]
    rw [hτ2]
    have hmul_b : u * (b : ℂ) = u / z₀ := by rw [hb_z₀, div_eq_mul_inv]
    rw [hmul_b, hw_eq]
    ring
  have hB_val : B z₀ = (edgeLogCoeff s p : ℂ) := by
    dsimp only [B]
    have hinv_z₀ : z₀⁻¹ = ((tauS s ^ 2 : ℝ) : ℂ) := by
      dsimp only [z₀]; rw [← Complex.ofReal_inv, ← tauS_sq_eq_inv_zetaC_sq]
    rw [hinv_z₀, hΨ_tau]
    have hτ_ne : (tauS s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (tauS_pos hs).ne'
    rw [edgeLogCoeff_eq_neg_half_gpAsympConst]
    push_cast
    field_simp [hτ_ne]
  exact ⟨r, A, B, hr_pos, hA_ana, hB_ana, hsymm, hdecomp_ball, hB_val, edgeLogCoeff_neg hs hp⟩

/-- **Branch-cut jump of `\eqref{eq:resonant-expansion}`:** for any analytic `A, B` on
`Metric.ball (ζ_c^2 : ℂ) r` satisfying `\eqref{eq:resonant-expansion}` on `ball ∩ gpSlitPlane s`,
and every `u₀ ∈ (ζ_c^2, ζ_c^2 + r)`,
$\mathrm{Disc}\,\mathcal G_p(u_0) = -2\pi i B(u_0) (1 - u_0/\zeta_c^2)^2$. -/
theorem gpDisc_eq_of_resonant_expansion {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p)
    {r : ℝ} {A B : ℂ → ℂ} (_hr : 0 < r)
    (hA : AnalyticOnNhd ℂ A (Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r))
    (hB : AnalyticOnNhd ℂ B (Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r))
    (heq : ∀ u ∈ Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r ∩ gpSlitPlane s,
      gpCont s p u =
        A u + B u * (1 - u / ((zetaC s ^ 2 : ℝ) : ℂ)) ^ 2 *
          Complex.log (1 - u / ((zetaC s ^ 2 : ℝ) : ℂ)))
    {u₀ : ℝ} (hu₀ : u₀ ∈ Set.Ioo (zetaC s ^ 2) (zetaC s ^ 2 + r)) :
    gpDisc s p u₀ =
      -2 * (Real.pi : ℂ) * Complex.I * B (u₀ : ℂ) *
        (1 - (u₀ : ℂ) / ((zetaC s ^ 2 : ℝ) : ℂ)) ^ 2 := by
  have hu₀_mem : (u₀ : ℂ) ∈ Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hu₀.1)]
    linarith [hu₀.2]
  have hlat := tendsto_lateral_cut_limits hs hp hu₀.1
  have hgp_up : Tendsto (fun ε : ℝ ↦ gpCont s p ((u₀ : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (gpUpperVal s p u₀)) := hlat.2.2.1
  have hgp_lo : Tendsto (fun ε : ℝ ↦ gpCont s p ((u₀ : ℂ) - (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (gpLowerVal s p u₀)) := hlat.2.2.2.1
  have hA_cont : ContinuousAt A (u₀ : ℂ) := (hA (u₀ : ℂ) hu₀_mem).continuousAt
  have hB_cont : ContinuousAt B (u₀ : ℂ) := (hB (u₀ : ℂ) hu₀_mem).continuousAt
  have hw_up : Tendsto (fun ε : ℝ ↦
      (1 - ((u₀ : ℂ) + (ε : ℂ) * Complex.I) / ((zetaC s ^ 2 : ℝ) : ℂ)) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 - (u₀ : ℂ) / ((zetaC s ^ 2 : ℝ) : ℂ)) ^ 2)) :=
    ((continuousAt_const.sub (continuousAt_id.div_const _)).pow 2).tendsto.comp
      tendsto_add_mul_I_gt
  have hw_lo : Tendsto (fun ε : ℝ ↦
      (1 - ((u₀ : ℂ) - (ε : ℂ) * Complex.I) / ((zetaC s ^ 2 : ℝ) : ℂ)) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 ((1 - (u₀ : ℂ) / ((zetaC s ^ 2 : ℝ) : ℂ)) ^ 2)) :=
    ((continuousAt_const.sub (continuousAt_id.div_const _)).pow 2).tendsto.comp
      tendsto_sub_mul_I_gt
  have hlog_up := tendsto_log_one_sub_div_upper hs hu₀.1
  have hlog_lo := tendsto_log_one_sub_div_lower hs hu₀.1
  let L0 : ℂ := (Real.log (u₀ / zetaC s ^ 2 - 1) : ℂ)
  let Vp : ℂ := A (u₀ : ℂ) + B (u₀ : ℂ) * (1 - (u₀ : ℂ) / ((zetaC s ^ 2 : ℝ) : ℂ)) ^ 2 *
    (L0 - (Real.pi : ℂ) * Complex.I)
  let Vm : ℂ := A (u₀ : ℂ) + B (u₀ : ℂ) * (1 - (u₀ : ℂ) / ((zetaC s ^ 2 : ℝ) : ℂ)) ^ 2 *
    (L0 + (Real.pi : ℂ) * Complex.I)
  have hball_nhd : Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r ∈ 𝓝 (u₀ : ℂ) :=
    Metric.isOpen_ball.mem_nhds hu₀_mem
  have hev_up_eq : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      gpCont s p ((u₀ : ℂ) + (ε : ℂ) * Complex.I) =
        A ((u₀ : ℂ) + (ε : ℂ) * Complex.I) +
          B ((u₀ : ℂ) + (ε : ℂ) * Complex.I) *
            (1 - ((u₀ : ℂ) + (ε : ℂ) * Complex.I) / ((zetaC s ^ 2 : ℝ) : ℂ)) ^ 2 *
            Complex.log (1 - ((u₀ : ℂ) + (ε : ℂ) * Complex.I) / ((zetaC s ^ 2 : ℝ) : ℂ)) := by
    filter_upwards [tendsto_add_mul_I_gt.eventually hball_nhd, self_mem_nhdsWithin]
      with ε hball hε
    exact heq _ ⟨hball, mem_gpSlitPlane_iff.mpr (Or.inl (by simpa using hε.ne'))⟩
  have hev_lo_eq : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      gpCont s p ((u₀ : ℂ) - (ε : ℂ) * Complex.I) =
        A ((u₀ : ℂ) - (ε : ℂ) * Complex.I) +
          B ((u₀ : ℂ) - (ε : ℂ) * Complex.I) *
            (1 - ((u₀ : ℂ) - (ε : ℂ) * Complex.I) / ((zetaC s ^ 2 : ℝ) : ℂ)) ^ 2 *
            Complex.log (1 - ((u₀ : ℂ) - (ε : ℂ) * Complex.I) / ((zetaC s ^ 2 : ℝ) : ℂ)) := by
    filter_upwards [tendsto_sub_mul_I_gt.eventually hball_nhd, self_mem_nhdsWithin]
      with ε hball hε
    exact heq _ ⟨hball, mem_gpSlitPlane_iff.mpr (Or.inl (by simpa using hε.ne'))⟩
  have hVp : Tendsto (fun ε : ℝ ↦ gpCont s p ((u₀ : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 Vp) :=
    (((hA_cont.tendsto.comp tendsto_add_mul_I_gt).add
      (((hB_cont.tendsto.comp tendsto_add_mul_I_gt).mul hw_up).mul hlog_up))).congr'
      (hev_up_eq.mono fun _ h ↦ h.symm)
  have hVm : Tendsto (fun ε : ℝ ↦ gpCont s p ((u₀ : ℂ) - (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 Vm) :=
    (((hA_cont.tendsto.comp tendsto_sub_mul_I_gt).add
      (((hB_cont.tendsto.comp tendsto_sub_mul_I_gt).mul hw_lo).mul hlog_lo))).congr'
      (hev_lo_eq.mono fun _ h ↦ h.symm)
  rw [gpDisc_def, tendsto_nhds_unique hgp_up hVp, tendsto_nhds_unique hgp_lo hVm]
  dsimp only [Vp, Vm]
  ring

/-- **Proposition (`\label{prop:B1-closed}`, `\eqref{eq:B1-closed}`, Explicit value and uniqueness
of $B(\zeta_c^2)$):** for all `2 ≤ s` and `1 ≤ p`, *any* functions `A, B` analytic in a
neighborhood of `ζ_c ^ 2` satisfying `\eqref{eq:resonant-expansion}` satisfy
$B(\zeta_c^2) = -\frac{p^2}{4\pi}\frac{s^{2p-1}}{(s-1)^{2p+1}} < 0$. -/
theorem prop_B1_closed {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    (∀ (r : ℝ) (A B : ℂ → ℂ), 0 < r →
      AnalyticOnNhd ℂ A (Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r) →
      AnalyticOnNhd ℂ B (Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r) →
      (∀ u ∈ Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r ∩ gpSlitPlane s,
        gpCont s p u =
          A u + B u * (1 - u / ((zetaC s ^ 2 : ℝ) : ℂ)) ^ 2 *
            Complex.log (1 - u / ((zetaC s ^ 2 : ℝ) : ℂ))) →
      B ((zetaC s ^ 2 : ℝ) : ℂ) = (edgeLogCoeff s p : ℂ)) ∧
      edgeLogCoeff s p =
        -((p : ℝ) ^ 2 / (4 * Real.pi)) *
          ((s : ℝ) ^ (2 * p - 1) / (((s : ℝ) - 1) ^ (2 * p + 1))) ∧
      edgeLogCoeff s p < 0 := by
  refine ⟨fun r A B hr hA hB heq ↦ ?_, edgeLogCoeff_def s p, edgeLogCoeff_neg hs hp⟩
  obtain ⟨r₀, A₀, B₀, hr₀, hA₀, hB₀, _, heq₀, hB₀_val, _⟩ := thm_resonant_expansion hs hp
  have hzc2_pos : 0 < zetaC s ^ 2 := pow_pos (zetaC_pos hs) 2
  have hzc2C : ((zetaC s ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hzc2_pos.ne'
  let δ : ℝ := min r r₀
  have hδ : 0 < δ := lt_min hr hr₀
  have heq_on : ∀ u ∈ Set.Ioo (zetaC s ^ 2) (zetaC s ^ 2 + δ), B (u : ℂ) = B₀ (u : ℂ) := by
    intro u hu
    have hu1 : u ∈ Set.Ioo (zetaC s ^ 2) (zetaC s ^ 2 + r) :=
      ⟨hu.1, by linarith [hu.2, min_le_left r r₀]⟩
    have hu2 : u ∈ Set.Ioo (zetaC s ^ 2) (zetaC s ^ 2 + r₀) :=
      ⟨hu.1, by linarith [hu.2, min_le_right r r₀]⟩
    have hd1 := gpDisc_eq_of_resonant_expansion hs hp hr hA hB heq hu1
    have hd2 := gpDisc_eq_of_resonant_expansion hs hp hr₀ hA₀ hB₀ heq₀ hu2
    have hdiff_ne : 1 - (u : ℂ) / ((zetaC s ^ 2 : ℝ) : ℂ) ≠ 0 := by
      intro h0
      have hre := congrArg Complex.re h0
      rw [Complex.sub_re, Complex.one_re, Complex.div_ofReal_re, Complex.ofReal_re,
        Complex.zero_re] at hre
      have : 1 < u / zetaC s ^ 2 := (one_lt_div hzc2_pos).mpr hu.1
      linarith
    have hfac_ne : -2 * (Real.pi : ℂ) * Complex.I ≠ 0 := by
      simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero, Complex.I_ne_zero]
    have hpow_ne : (1 - (u : ℂ) / ((zetaC s ^ 2 : ℝ) : ℂ)) ^ 2 ≠ 0 := pow_ne_zero 2 hdiff_ne
    have hprod_eq : (-2 * (Real.pi : ℂ) * Complex.I) * B (u : ℂ) *
        (1 - (u : ℂ) / ((zetaC s ^ 2 : ℝ) : ℂ)) ^ 2 =
        (-2 * (Real.pi : ℂ) * Complex.I) * B₀ (u : ℂ) *
        (1 - (u : ℂ) / ((zetaC s ^ 2 : ℝ) : ℂ)) ^ 2 := by
      linear_combination hd2 - hd1
    exact mul_left_cancel₀ hfac_ne (mul_right_cancel₀ hpow_ne hprod_eq)
  have ht_ofReal : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] (zetaC s ^ 2)) (𝓝 ((zetaC s ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hB_lim : Tendsto (fun u : ℝ ↦ B (u : ℂ)) (𝓝[>] (zetaC s ^ 2))
      (𝓝 (B ((zetaC s ^ 2 : ℝ) : ℂ))) :=
    (hB _ (Metric.mem_ball_self hr)).continuousAt.tendsto.comp ht_ofReal
  have hB₀_lim : Tendsto (fun u : ℝ ↦ B₀ (u : ℂ)) (𝓝[>] (zetaC s ^ 2))
      (𝓝 (B₀ ((zetaC s ^ 2 : ℝ) : ℂ))) :=
    (hB₀ _ (Metric.mem_ball_self hr₀)).continuousAt.tendsto.comp ht_ofReal
  have hB₀_lim' : Tendsto (fun u : ℝ ↦ B (u : ℂ)) (𝓝[>] (zetaC s ^ 2))
      (𝓝 (B₀ ((zetaC s ^ 2 : ℝ) : ℂ))) :=
    hB₀_lim.congr'
      (eventually_of_mem (Ioo_mem_nhdsGT (lt_add_of_pos_right (zetaC s ^ 2) hδ))
        fun _ hu ↦ (heq_on _ hu).symm)
  exact (tendsto_nhds_unique hB_lim hB₀_lim').trans hB₀_val

/-- **Appendix `\ref{app:B1}` `Li_3` $C^2([0,1])$ remainder decomposition:** on `[0, 1)`,
$\mathcal G_p(\zeta_c^2 \xi) = C_{s,p}\,\mathrm{Li}_3(\xi) + H(\xi)$ where `H = gpLogRemainder s p`
belongs to `ContDiffOn ℝ 2 _ (Set.Icc 0 1)` (`contDiffOn_gpLogRemainder`), and
`edgeLogCoeff s p = -(1 / 2) * gpAsympConst s p`. -/
theorem gpCont_sub_asymp_li3_contDiffOn {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    ContDiffOn ℝ 2 (fun t : ℝ ↦ gpLogRemainder s p (t : ℂ)) (Set.Icc 0 1) ∧
      (∀ ξ ∈ Set.Ico (0 : ℝ) 1,
        gpCont s p (((zetaC s ^ 2 : ℝ) : ℂ) * (ξ : ℂ)) =
          (gpAsympConst s p : ℂ) * ∑' m : ℕ, ((m + 1 : ℂ) ^ 3)⁻¹ * (ξ : ℂ) ^ (m + 1) +
            gpLogRemainder s p (ξ : ℂ)) ∧
      edgeLogCoeff s p = -(1 / 2) * gpAsympConst s p := by
  refine ⟨contDiffOn_gpLogRemainder hs hp, fun ξ hξ ↦ ?_, edgeLogCoeff_eq_neg_half_gpAsympConst s p⟩
  have hzc2 : 0 < zetaC s ^ 2 := pow_pos (zetaC_pos hs) 2
  have hnorm : ‖((zetaC s ^ 2 : ℝ) : ℂ) * (ξ : ℂ)‖ < zetaC s ^ 2 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hzc2.le,
      Real.norm_of_nonneg hξ.1]
    exact mul_lt_of_lt_one_right hzc2 hξ.2
  rw [gpCont_eq_gpPowerSeries hs hp hnorm, gpLogRemainder_def]
  ring

end ResonantExpansionAndB1

/-! ### 3. Euler-Operator Differentiation (`gramWeightCont_resonant_decomp`) and Divergence
Mechanism (`\label{cor:divergence-mechanism}`) -/

section DivergenceMechanism

private lemma eulerOp_congr_nhds_re (s p : ℕ) {f g : ℂ → ℂ} {u : ℂ} (h : f =ᶠ[𝓝 u] g) :
    eulerOp s p f =ᶠ[𝓝 u] eulerOp s p g := by
  obtain ⟨V, hV_mem, hV_eq⟩ := eventually_iff_exists_mem.mp h
  obtain ⟨W, hW_sub, hW_open, huW⟩ := mem_nhds_iff.mp hV_mem
  refine eventually_of_mem (hW_open.mem_nhds huW) fun z hz ↦ ?_
  have hz_eq : f =ᶠ[𝓝 z] g :=
    eventually_of_mem (hW_open.mem_nhds hz) fun w hw ↦ hV_eq w (hW_sub hw)
  rw [eulerOp_def, eulerOp_def, hV_eq z (hW_sub hz), hz_eq.deriv_eq]

private lemma analyticOnNhd_eulerOp_re (s p : ℕ) {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (eulerOp s p f) U := fun u hu ↦ by
  have hEq : eulerOp s p f = fun z : ℂ ↦ (p : ℂ) * f z + (s : ℂ) * z * deriv f z := by
    ext z; exact eulerOp_def s p f z
  rw [hEq]
  exact (analyticAt_const.mul (hf u hu)).add
    ((analyticAt_const.mul analyticAt_id).mul (hf u hu).deriv)

private lemma eulerOp_conj_symm_ball (s p : ℕ) {f : ℂ → ℂ} {c r : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball (c : ℂ) r))
    (hconj : ∀ u ∈ Metric.ball (c : ℂ) r, f (starRingEnd ℂ u) = starRingEnd ℂ (f u)) :
    ∀ u ∈ Metric.ball (c : ℂ) r,
      eulerOp s p f (starRingEnd ℂ u) = starRingEnd ℂ (eulerOp s p f u) := fun u hu ↦ by
  rw [eulerOp_def, eulerOp_def, hconj u hu, deriv_conj_symm_ball hf hconj hu]
  simp

private lemma hasDerivAt_log_one_sub_div {s : ℕ} (hs : 2 ≤ s) {u : ℂ} (hu : u ∈ gpSlitPlane s) :
    HasDerivAt (fun x : ℂ ↦ Complex.log (1 - x / ((zetaC s ^ 2 : ℝ) : ℂ)))
      (-(((zetaC s ^ 2 : ℝ) : ℂ)⁻¹) / (1 - u / ((zetaC s ^ 2 : ℝ) : ℂ))) u := by
  have hslit : 1 - u / ((zetaC s ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane :=
    (mem_slitPlane_one_sub_div_zetaC_sq_iff hs).mpr hu
  have hlin : HasDerivAt (fun x : ℂ ↦ 1 - x / ((zetaC s ^ 2 : ℝ) : ℂ))
      (-(((zetaC s ^ 2 : ℝ) : ℂ)⁻¹)) u := by
    have h1 := ((hasDerivAt_id' u).div_const ((zetaC s ^ 2 : ℝ) : ℂ)).const_sub 1
    simpa [one_div] using h1
  have hlog := ((Complex.hasStrictDerivAt_log hslit).hasDerivAt.comp u hlin)
  refine hlog.congr_deriv ?_
  ring

private lemma hasDerivAt_w_sq_mul_log {s : ℕ} (hs : 2 ≤ s) {u : ℂ} (hu : u ∈ gpSlitPlane s) :
    HasDerivAt (fun x : ℂ ↦
        (1 - x / ((zetaC s ^ 2 : ℝ) : ℂ)) ^ 2 *
          Complex.log (1 - x / ((zetaC s ^ 2 : ℝ) : ℂ)))
      (-2 * ((zetaC s ^ 2 : ℝ) : ℂ)⁻¹ * (1 - u / ((zetaC s ^ 2 : ℝ) : ℂ)) *
          Complex.log (1 - u / ((zetaC s ^ 2 : ℝ) : ℂ)) -
        ((zetaC s ^ 2 : ℝ) : ℂ)⁻¹ * (1 - u / ((zetaC s ^ 2 : ℝ) : ℂ))) u := by
  let z₀ : ℂ := ((zetaC s ^ 2 : ℝ) : ℂ)
  have hw_ne : 1 - u / z₀ ≠ 0 :=
    Complex.slitPlane_ne_zero ((mem_slitPlane_one_sub_div_zetaC_sq_iff hs).mpr hu)
  have hw_d : HasDerivAt (fun x : ℂ ↦ 1 - x / z₀) (-z₀⁻¹) u := by
    have h1 := ((hasDerivAt_id' u).div_const z₀).const_sub 1
    simpa [one_div] using h1
  have hw2_d : HasDerivAt (fun x : ℂ ↦ (1 - x / z₀) ^ 2) (2 * (1 - u / z₀) ^ 1 * (-z₀⁻¹)) u :=
    hw_d.pow 2
  have hlog_d := hasDerivAt_log_one_sub_div hs hu
  refine (hw2_d.mul hlog_d).congr_deriv ?_
  dsimp only [z₀]
  field_simp [hw_ne]
  ring

private lemma hasDerivAt_w_mul_log {s : ℕ} (hs : 2 ≤ s) {u : ℂ} (hu : u ∈ gpSlitPlane s) :
    HasDerivAt (fun x : ℂ ↦
        (1 - x / ((zetaC s ^ 2 : ℝ) : ℂ)) * Complex.log (1 - x / ((zetaC s ^ 2 : ℝ) : ℂ)))
      (-(((zetaC s ^ 2 : ℝ) : ℂ)⁻¹ * Complex.log (1 - u / ((zetaC s ^ 2 : ℝ) : ℂ))) -
        ((zetaC s ^ 2 : ℝ) : ℂ)⁻¹) u := by
  let z₀ : ℂ := ((zetaC s ^ 2 : ℝ) : ℂ)
  have hw_ne : 1 - u / z₀ ≠ 0 :=
    Complex.slitPlane_ne_zero ((mem_slitPlane_one_sub_div_zetaC_sq_iff hs).mpr hu)
  have hw_d : HasDerivAt (fun x : ℂ ↦ 1 - x / z₀) (-z₀⁻¹) u := by
    have h1 := ((hasDerivAt_id' u).div_const z₀).const_sub 1
    simpa [one_div] using h1
  have hlog_d := hasDerivAt_log_one_sub_div hs hu
  refine (hw_d.mul hlog_d).congr_deriv ?_
  calc (-z₀⁻¹) * Complex.log (1 - u / z₀) + (1 - u / z₀) * (-(z₀⁻¹) / (1 - u / z₀))
      = (-z₀⁻¹) * Complex.log (1 - u / z₀) + -(z₀⁻¹) := by
          congr 1; rw [mul_comm, div_mul_cancel₀ _ hw_ne]
    _ = -(z₀⁻¹ * Complex.log (1 - u / z₀)) - z₀⁻¹ := by ring

/-- **Exact resonant expansion of `gramWeightCont s p` near `ζ_c ^ 2`:** applying the Euler
operator twice to `thm_resonant_expansion` removes the `(1 - u / ζ_c ^ 2)^2` factor and yields
$\sigma_p^{\mathrm{cont}}(u) = \widetilde A(u) + \frac{E_B(u)}{p}\log(1 - u/\zeta_c^2)$
with `A_tilde, E_B` analytic and Schwarz-symmetric on `Metric.ball (ζ_c^2 : ℂ) r` and
`E_B (ζ_c^2) = 2 s^2 edgeLogCoeff s p`. -/
theorem gramWeightCont_resonant_decomp {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    ∃ (r : ℝ) (A_tilde E_B : ℂ → ℂ), 0 < r ∧
      AnalyticOnNhd ℂ A_tilde (Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r) ∧
      AnalyticOnNhd ℂ E_B (Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r) ∧
      (∀ u ∈ Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r,
        A_tilde (starRingEnd ℂ u) = starRingEnd ℂ (A_tilde u) ∧
        E_B (starRingEnd ℂ u) = starRingEnd ℂ (E_B u)) ∧
      (∀ u ∈ Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r ∩ gpSlitPlane s,
        gramWeightCont s p u =
          A_tilde u + (E_B u / (p : ℂ)) * Complex.log (1 - u / ((zetaC s ^ 2 : ℝ) : ℂ))) ∧
      E_B ((zetaC s ^ 2 : ℝ) : ℂ) = 2 * (s : ℂ) ^ 2 * (edgeLogCoeff s p : ℂ) := by
  obtain ⟨r, A, B, hr, hA_ana, hB_ana, hAB_symm, hgp_eq, hB_val, _⟩ :=
    thm_resonant_expansion hs hp
  let z₀ : ℂ := ((zetaC s ^ 2 : ℝ) : ℂ)
  let ball₀ : Set ℂ := Metric.ball z₀ r
  let w : ℂ → ℂ := fun u ↦ 1 - u / z₀
  let L : ℂ → ℂ := fun u ↦ Complex.log (1 - u / z₀)
  let B₁ : ℂ → ℂ := fun u ↦
    (p : ℂ) * B u * w u + (s : ℂ) * u * deriv B u * w u - 2 * (s : ℂ) * u * z₀⁻¹ * B u
  let R₁ : ℂ → ℂ := fun u ↦ -((s : ℂ) * u * z₀⁻¹ * B u * w u)
  let A₁ : ℂ → ℂ := fun u ↦ eulerOp s p A u + R₁ u
  let B₂ : ℂ → ℂ := fun u ↦
    (p : ℂ) * B₁ u * w u + (s : ℂ) * u * deriv B₁ u * w u - (s : ℂ) * u * z₀⁻¹ * B₁ u
  let A_tilde : ℂ → ℂ := fun u ↦ (1 / (p : ℂ)) * (eulerOp s p A₁ u - (s : ℂ) * u * z₀⁻¹ * B₁ u)
  have hw_ana : AnalyticOnNhd ℂ w ball₀ := fun u _ ↦
    analyticAt_const.sub (analyticAt_id.div analyticAt_const (by
      dsimp [z₀]; exact Complex.ofReal_ne_zero.mpr (pow_pos (zetaC_pos hs) 2).ne'))
  have hB₁_ana : AnalyticOnNhd ℂ B₁ ball₀ := fun u hu ↦
    (((analyticAt_const.mul (hB_ana u hu)).mul (hw_ana u hu)).add
      (((analyticAt_const.mul analyticAt_id).mul (hB_ana.deriv u hu)).mul (hw_ana u hu))).sub
      (((analyticAt_const.mul analyticAt_id).mul analyticAt_const).mul (hB_ana u hu))
  have hR₁_ana : AnalyticOnNhd ℂ R₁ ball₀ := fun u hu ↦
    ((((analyticAt_const.mul analyticAt_id).mul analyticAt_const).mul (hB_ana u hu)).mul
      (hw_ana u hu)).neg
  have hA₁_ana : AnalyticOnNhd ℂ A₁ ball₀ := fun u hu ↦
    (analyticOnNhd_eulerOp_re s p hA_ana u hu).add (hR₁_ana u hu)
  have hB₂_ana : AnalyticOnNhd ℂ B₂ ball₀ := fun u hu ↦
    (((analyticAt_const.mul (hB₁_ana u hu)).mul (hw_ana u hu)).add
      (((analyticAt_const.mul analyticAt_id).mul (hB₁_ana.deriv u hu)).mul (hw_ana u hu))).sub
      (((analyticAt_const.mul analyticAt_id).mul analyticAt_const).mul (hB₁_ana u hu))
  have hAtilde_ana : AnalyticOnNhd ℂ A_tilde ball₀ := fun u hu ↦
    analyticAt_const.mul ((analyticOnNhd_eulerOp_re s p hA₁_ana u hu).sub
      (((analyticAt_const.mul analyticAt_id).mul analyticAt_const).mul (hB₁_ana u hu)))
  have hw_conj : ∀ u, w (starRingEnd ℂ u) = starRingEnd ℂ (w u) := fun u ↦ by
    dsimp only [w, z₀]
    rw [map_sub, map_one, map_div₀, Complex.conj_ofReal]
  have hB₁_conj : ∀ u ∈ ball₀, B₁ (starRingEnd ℂ u) = starRingEnd ℂ (B₁ u) := fun u hu ↦ by
    dsimp only [B₁]
    rw [(hAB_symm u hu).2, deriv_conj_symm_ball hB_ana (fun x hx ↦ (hAB_symm x hx).2) hu,
      hw_conj u]
    simp only [map_sub, map_add, map_mul, map_inv₀, map_natCast, map_ofNat, z₀,
      Complex.conj_ofReal]
  have hR₁_conj : ∀ u ∈ ball₀, R₁ (starRingEnd ℂ u) = starRingEnd ℂ (R₁ u) := fun u hu ↦ by
    dsimp only [R₁]
    rw [(hAB_symm u hu).2, hw_conj u]
    simp only [map_neg, map_mul, map_inv₀, map_natCast, z₀, Complex.conj_ofReal]
  have hA₁_conj : ∀ u ∈ ball₀, A₁ (starRingEnd ℂ u) = starRingEnd ℂ (A₁ u) := fun u hu ↦ by
    dsimp only [A₁]
    rw [eulerOp_conj_symm_ball s p hA_ana (fun x hx ↦ (hAB_symm x hx).1) u hu, hR₁_conj u hu,
      map_add]
  have hB₂_conj : ∀ u ∈ ball₀, B₂ (starRingEnd ℂ u) = starRingEnd ℂ (B₂ u) := fun u hu ↦ by
    dsimp only [B₂]
    rw [hB₁_conj u hu, deriv_conj_symm_ball hB₁_ana hB₁_conj hu, hw_conj u]
    simp only [map_sub, map_add, map_mul, map_inv₀, map_natCast, z₀, Complex.conj_ofReal]
  have hAtilde_conj : ∀ u ∈ ball₀, A_tilde (starRingEnd ℂ u) = starRingEnd ℂ (A_tilde u) :=
    fun u hu ↦ by
      dsimp only [A_tilde]
      rw [eulerOp_conj_symm_ball s p hA₁_ana hA₁_conj u hu, hB₁_conj u hu]
      simp only [map_mul, map_div₀, map_one, map_natCast, map_sub, map_inv₀, z₀,
        Complex.conj_ofReal]
  let U : Set ℂ := ball₀ ∩ gpSlitPlane s
  have hU_open : IsOpen U := Metric.isOpen_ball.inter (isOpen_gpSlitPlane s)
  have heuler1 : ∀ u ∈ U, eulerOp s p (gpCont s p) u = A₁ u + B₁ u * w u * L u := by
    intro u hu
    let F₁ : ℂ → ℂ := fun x ↦ A x + B x * w x ^ 2 * L x
    have hloc : gpCont s p =ᶠ[𝓝 u] F₁ :=
      eventually_of_mem (hU_open.mem_nhds hu) fun x hx ↦ hgp_eq x hx
    rw [(eulerOp_congr_nhds_re s p hloc).eq_of_nhds]
    have hdA : HasDerivAt A (deriv A u) u :=
      (hA_ana u hu.1).differentiableAt.hasDerivAt
    have hdB : HasDerivAt B (deriv B u) u :=
      (hB_ana u hu.1).differentiableAt.hasDerivAt
    have hdW2L := hasDerivAt_w_sq_mul_log hs hu.2
    have hdF₁ : HasDerivAt F₁
        (deriv A u +
          (deriv B u * (w u ^ 2 * L u) +
            B u * (-2 * z₀⁻¹ * w u * L u - z₀⁻¹ * w u))) u := by
      have hmul : HasDerivAt (fun x : ℂ ↦ B x * (w x ^ 2 * L x))
          (deriv B u * (w u ^ 2 * L u) +
            B u * (-2 * z₀⁻¹ * w u * L u - z₀⁻¹ * w u)) u := hdB.mul hdW2L
      have hF₁_eq : F₁ = fun x : ℂ ↦ A x + B x * (w x ^ 2 * L x) := by
        ext x; dsimp only [F₁]; ring
      rw [hF₁_eq]
      exact hdA.add hmul
    rw [eulerOp_def, hdF₁.deriv]
    dsimp only [F₁, A₁, R₁, B₁]
    rw [eulerOp_def]
    ring
  have heuler2 : ∀ u ∈ U, (eulerOp s p)^[2] (gpCont s p) u =
      (eulerOp s p A₁ u - (s : ℂ) * u * z₀⁻¹ * B₁ u) + B₂ u * L u := by
    intro u hu
    let F₂ : ℂ → ℂ := fun x ↦ A₁ x + B₁ x * w x * L x
    have hloc : eulerOp s p (gpCont s p) =ᶠ[𝓝 u] F₂ :=
      eventually_of_mem (hU_open.mem_nhds hu) fun x hx ↦ heuler1 x hx
    change eulerOp s p (eulerOp s p (gpCont s p)) u = _
    rw [(eulerOp_congr_nhds_re s p hloc).eq_of_nhds]
    have hdA₁ : HasDerivAt A₁ (deriv A₁ u) u :=
      (hA₁_ana u hu.1).differentiableAt.hasDerivAt
    have hdB₁ : HasDerivAt B₁ (deriv B₁ u) u :=
      (hB₁_ana u hu.1).differentiableAt.hasDerivAt
    have hdWL := hasDerivAt_w_mul_log hs hu.2
    have hdF₂ : HasDerivAt F₂
        (deriv A₁ u +
          (deriv B₁ u * (w u * L u) + B₁ u * (-(z₀⁻¹ * L u) - z₀⁻¹))) u := by
      have hmul : HasDerivAt (fun x : ℂ ↦ B₁ x * (w x * L x))
          (deriv B₁ u * (w u * L u) + B₁ u * (-(z₀⁻¹ * L u) - z₀⁻¹)) u := hdB₁.mul hdWL
      have hF₂_eq : F₂ = fun x : ℂ ↦ A₁ x + B₁ x * (w x * L x) := by
        ext x; dsimp only [F₂]; ring
      rw [hF₂_eq]
      exact hdA₁.add hmul
    rw [eulerOp_def, hdF₂.deriv]
    dsimp only [F₂, B₂]
    rw [eulerOp_def]
    ring
  have hgw_eq : ∀ u ∈ U, gramWeightCont s p u = A_tilde u + (B₂ u / (p : ℂ)) * L u := by
    intro u hu
    rw [gramWeightCont_def, heuler2 u hu]
    dsimp only [A_tilde]
    ring
  have hB₂_val : B₂ z₀ = 2 * (s : ℂ) ^ 2 * (edgeLogCoeff s p : ℂ) := by
    have hz₀_ne : z₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_pos (zetaC_pos hs) 2).ne'
    have hw0 : w z₀ = 0 := by dsimp only [w]; rw [div_self hz₀_ne, sub_self]
    have hzz : z₀ * z₀⁻¹ = 1 := mul_inv_cancel₀ hz₀_ne
    have hB₁_val : B₁ z₀ = -2 * (s : ℂ) * B z₀ := by
      dsimp only [B₁]
      rw [hw0, mul_zero, mul_zero, zero_add, zero_sub,
        show 2 * (s : ℂ) * z₀ * z₀⁻¹ * B z₀ = 2 * (s : ℂ) * (z₀ * z₀⁻¹) * B z₀ by ring,
        hzz, mul_one]
      ring
    dsimp only [B₂]
    rw [hw0, mul_zero, mul_zero, zero_add, zero_sub,
      show (s : ℂ) * z₀ * z₀⁻¹ * B₁ z₀ = (s : ℂ) * (z₀ * z₀⁻¹) * B₁ z₀ by ring,
      hzz, mul_one, hB₁_val, hB_val]
    ring
  exact ⟨r, A_tilde, B₂, hr, hAtilde_ana, hB₂_ana, fun u hu ↦ ⟨hAtilde_conj u hu, hB₂_conj u hu⟩,
    hgw_eq, hB₂_val⟩

/-- **Corollary (`\label{cor:divergence-mechanism}`, Mechanism of Gram-weight divergence):**
as $\zeta \uparrow \zeta_c$, the Gram weight satisfies
$\sigma_p(\zeta) = \widetilde A_p + \frac{2s^2}{p} B(\zeta_c^2) \log(1 - \zeta^2/\zeta_c^2) + o(1)$,
and consequently $\sigma_p(\zeta) \to +\infty$. -/
theorem cor_divergence_mechanism {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    (∃ A_tilde_p : ℝ,
      Tendsto (fun ζ : ℝ ↦
        gramWeight s p ζ -
          (A_tilde_p + (2 * (s : ℝ) ^ 2 / (p : ℝ)) * edgeLogCoeff s p *
            Real.log (1 - ζ ^ 2 / zetaC s ^ 2)))
        (𝓝[<] zetaC s) (𝓝 0)) ∧
      Tendsto (fun ζ : ℝ ↦ gramWeight s p ζ) (𝓝[<] zetaC s) atTop ∧
      edgeLogCoeff s p < 0 := by
  obtain ⟨r, A_tilde, E_B, hr, hA_ana, hE_ana, hsymm, hgw_eq, hE_val⟩ :=
    gramWeightCont_resonant_decomp hs hp
  let z₀ : ℂ := ((zetaC s ^ 2 : ℝ) : ℂ)
  have hzc_pos : 0 < zetaC s := zetaC_pos hs
  have hzc2_pos : 0 < zetaC s ^ 2 := pow_pos hzc_pos 2
  let A_tilde_p : ℝ := (A_tilde z₀).re
  have hA_im : (A_tilde z₀).im = 0 := by
    have hconj := (hsymm z₀ (Metric.mem_ball_self hr)).1
    have hzc_conj : starRingEnd ℂ z₀ = z₀ := Complex.conj_ofReal _
    rw [hzc_conj] at hconj
    exact Complex.conj_eq_iff_im.mp hconj.symm
  have hE_diffAt : DifferentiableAt ℂ E_B z₀ :=
    (hE_ana z₀ (Metric.mem_ball_self hr)).differentiableAt
  obtain ⟨C_B, hC_B⟩ := hE_diffAt.isBigO_sub.bound
  have hev_nhds : ∀ᶠ u : ℂ in 𝓝 z₀, ‖E_B u - E_B z₀‖ ≤ C_B * ‖u - z₀‖ := by
    filter_upwards [hC_B] with u hu
    simpa [sub_self] using hu
  have hball_nhd : Metric.ball z₀ r ∈ 𝓝 z₀ := Metric.ball_mem_nhds z₀ hr
  have hev_ball_z : ∀ᶠ u : ℂ in 𝓝 z₀,
      u ∈ Metric.ball z₀ r ∧ ‖E_B u - E_B z₀‖ ≤ C_B * ‖u - z₀‖ :=
    Filter.inter_mem hball_nhd hev_nhds
  have ht_sq : Tendsto (fun ζ : ℝ ↦ ((ζ ^ 2 : ℝ) : ℂ)) (𝓝[<] zetaC s) (𝓝 z₀) := by
    have hc : Continuous (fun ζ : ℝ ↦ ((ζ ^ 2 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (continuous_pow 2)
    exact (hc.tendsto (zetaC s)).mono_left nhdsWithin_le_nhds
  have hev_ζ : ∀ᶠ ζ : ℝ in 𝓝[<] zetaC s,
      (ζ ∈ Set.Ioo 0 (zetaC s)) ∧
      (((ζ ^ 2 : ℝ) : ℂ) ∈ Metric.ball z₀ r) ∧
      ‖E_B ((ζ ^ 2 : ℝ) : ℂ) - E_B z₀‖ ≤ C_B * ‖((ζ ^ 2 : ℝ) : ℂ) - z₀‖ := by
    have hIoo : Set.Ioo 0 (zetaC s) ∈ 𝓝[<] zetaC s :=
      inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hzc_pos)) self_mem_nhdsWithin
    exact Filter.inter_mem hIoo (ht_sq.eventually hev_ball_z)
  have hw_lim : Tendsto (fun ζ : ℝ ↦ 1 - ζ ^ 2 / zetaC s ^ 2) (𝓝[<] zetaC s) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun ζ : ℝ ↦ 1 - ζ ^ 2 / zetaC s ^ 2) (zetaC s) :=
        continuousAt_const.sub (((continuous_pow 2).continuousAt).div_const _)
      have h0 : 1 - zetaC s ^ 2 / zetaC s ^ 2 = 0 := by rw [div_self hzc2_pos.ne', sub_self]
      exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
    · have hIoo : Set.Ioo 0 (zetaC s) ∈ 𝓝[<] zetaC s :=
        inter_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hzc_pos)) self_mem_nhdsWithin
      filter_upwards [hIoo] with ζ ⟨hζ0, hζ⟩
      have hlt : ζ ^ 2 < zetaC s ^ 2 := pow_lt_pow_left₀ hζ hζ0.le two_ne_zero
      exact sub_pos.mpr ((div_lt_one hzc2_pos).mpr hlt)
  have hA_lim : Tendsto (fun ζ : ℝ ↦ (A_tilde ((ζ ^ 2 : ℝ) : ℂ)).re - A_tilde_p)
      (𝓝[<] zetaC s) (𝓝 0) := by
    have hAt : Tendsto (fun ζ : ℝ ↦ (A_tilde ((ζ ^ 2 : ℝ) : ℂ)).re) (𝓝[<] zetaC s)
        (𝓝 A_tilde_p) :=
      (Complex.continuous_re.tendsto _).comp
        (((hA_ana z₀ (Metric.mem_ball_self hr)).continuousAt.tendsto).comp ht_sq)
    simpa [sub_self] using hAt.sub_const A_tilde_p
  have hwlog_lim : Tendsto
      (fun ζ : ℝ ↦ (1 - ζ ^ 2 / zetaC s ^ 2) * Real.log (1 - ζ ^ 2 / zetaC s ^ 2))
      (𝓝[<] zetaC s) (𝓝 0) := by
    have h0 : Tendsto (fun x : ℝ ↦ x * Real.log x) (𝓝[>] 0) (𝓝 0) := by
      have h1 := _root_.tendsto_log_mul_rpow_nhdsGT_zero one_pos
      refine h1.congr' (eventually_of_mem self_mem_nhdsWithin fun x (hx : 0 < x) ↦ ?_)
      simp [Real.rpow_one, mul_comm]
    exact h0.comp hw_lim
  have hC_nn : 0 ≤ max C_B 0 := le_max_right _ _
  have hrem_lim : Tendsto (fun ζ : ℝ ↦
      ((E_B ((ζ ^ 2 : ℝ) : ℂ)).re / (p : ℝ) -
        (2 * (s : ℝ) ^ 2 / (p : ℝ)) * edgeLogCoeff s p) *
          Real.log (1 - ζ ^ 2 / zetaC s ^ 2))
      (𝓝[<] zetaC s) (𝓝 0) := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hbd_lim : Tendsto (fun ζ : ℝ ↦
        (max C_B 0 * zetaC s ^ 2 / (p : ℝ)) *
          |(1 - ζ ^ 2 / zetaC s ^ 2) * Real.log (1 - ζ ^ 2 / zetaC s ^ 2)|)
        (𝓝[<] zetaC s) (𝓝 0) := by
      simpa using (hwlog_lim.abs.const_mul (max C_B 0 * zetaC s ^ 2 / (p : ℝ)))
    refine squeeze_zero_norm' ?_ hbd_lim
    filter_upwards [hev_ζ] with ζ ⟨⟨hζ0, hζ⟩, hball, hE_bd⟩
    have hw_pos : 0 < 1 - ζ ^ 2 / zetaC s ^ 2 :=
      sub_pos.mpr ((div_lt_one hzc2_pos).mpr (pow_lt_pow_left₀ hζ hζ0.le two_ne_zero))
    have hE_diff : |(E_B ((ζ ^ 2 : ℝ) : ℂ)).re - 2 * (s : ℝ) ^ 2 * edgeLogCoeff s p| ≤
        max C_B 0 * zetaC s ^ 2 * (1 - ζ ^ 2 / zetaC s ^ 2) := by
      have hre_val : (2 * (s : ℂ) ^ 2 * (edgeLogCoeff s p : ℂ)).re =
          2 * (s : ℝ) ^ 2 * edgeLogCoeff s p := by
        rw [show (2 : ℂ) * (s : ℂ) ^ 2 * (edgeLogCoeff s p : ℂ) =
          ((2 * (s : ℝ) ^ 2 * edgeLogCoeff s p : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_re]
      have hre_sub : ((E_B ((ζ ^ 2 : ℝ) : ℂ)).re - 2 * (s : ℝ) ^ 2 * edgeLogCoeff s p) =
          (E_B ((ζ ^ 2 : ℝ) : ℂ) - E_B z₀).re := by
        dsimp only [z₀]
        rw [Complex.sub_re, hE_val, hre_val]
      rw [hre_sub]
      calc |(E_B ((ζ ^ 2 : ℝ) : ℂ) - E_B z₀).re|
          ≤ ‖E_B ((ζ ^ 2 : ℝ) : ℂ) - E_B z₀‖ := Complex.abs_re_le_norm _
        _ ≤ C_B * ‖((ζ ^ 2 : ℝ) : ℂ) - z₀‖ := hE_bd
        _ ≤ max C_B 0 * ‖((ζ ^ 2 : ℝ) : ℂ) - z₀‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ = max C_B 0 * zetaC s ^ 2 * (1 - ζ ^ 2 / zetaC s ^ 2) := by
            have hnorm : ‖((ζ ^ 2 : ℝ) : ℂ) - z₀‖ = zetaC s ^ 2 * (1 - ζ ^ 2 / zetaC s ^ 2) := by
              rw [show ((ζ ^ 2 : ℝ) : ℂ) - z₀ = ((ζ ^ 2 - zetaC s ^ 2 : ℝ) : ℂ) by
                dsimp [z₀]; push_cast; rfl,
                Complex.norm_real, Real.norm_eq_abs,
                abs_of_neg (sub_neg.mpr (pow_lt_pow_left₀ hζ hζ0.le two_ne_zero))]
              field_simp [hzc2_pos.ne']
              ring
            rw [hnorm]; ring
    have hfac : (E_B ((ζ ^ 2 : ℝ) : ℂ)).re / (p : ℝ) -
        (2 * (s : ℝ) ^ 2 / (p : ℝ)) * edgeLogCoeff s p =
        ((E_B ((ζ ^ 2 : ℝ) : ℂ)).re - 2 * (s : ℝ) ^ 2 * edgeLogCoeff s p) / (p : ℝ) := by ring
    rw [Real.norm_eq_abs, abs_mul, hfac, abs_div, abs_of_pos hp_pos, abs_mul,
      abs_of_pos hw_pos]
    calc (|(E_B ((ζ ^ 2 : ℝ) : ℂ)).re - 2 * (s : ℝ) ^ 2 * edgeLogCoeff s p| / (p : ℝ)) *
          |Real.log (1 - ζ ^ 2 / zetaC s ^ 2)|
        ≤ (max C_B 0 * zetaC s ^ 2 * (1 - ζ ^ 2 / zetaC s ^ 2) / (p : ℝ)) *
            |Real.log (1 - ζ ^ 2 / zetaC s ^ 2)| := by gcongr
      _ = (max C_B 0 * zetaC s ^ 2 / (p : ℝ)) *
            ((1 - ζ ^ 2 / zetaC s ^ 2) * |Real.log (1 - ζ ^ 2 / zetaC s ^ 2)|) := by ring
  have hdiff_lim : Tendsto (fun ζ : ℝ ↦
      gramWeight s p ζ -
        (A_tilde_p + (2 * (s : ℝ) ^ 2 / (p : ℝ)) * edgeLogCoeff s p *
          Real.log (1 - ζ ^ 2 / zetaC s ^ 2)))
      (𝓝[<] zetaC s) (𝓝 0) := by
    have hsum_lim := hA_lim.add hrem_lim
    rw [add_zero] at hsum_lim
    refine hsum_lim.congr' ?_
    filter_upwards [hev_ζ] with ζ ⟨⟨hζ0, hζ⟩, hball, _⟩
    have hζ_abs : |ζ| < zetaC s := by rwa [abs_of_pos hζ0]
    have hslit : ((ζ ^ 2 : ℝ) : ℂ) ∈ gpSlitPlane s := by
      rw [mem_gpSlitPlane_iff]
      right
      rw [Complex.ofReal_re]
      exact pow_lt_pow_left₀ hζ hζ0.le two_ne_zero
    have hgw := hgw_eq ((ζ ^ 2 : ℝ) : ℂ) ⟨hball, hslit⟩
    have hgram := gramWeightCont_eq_gramWeight hs hp hζ_abs
    rw [← Complex.ofReal_pow] at hgram
    have hlog_eq : Complex.log (1 - ((ζ ^ 2 : ℝ) : ℂ) / z₀) =
        (Real.log (1 - ζ ^ 2 / zetaC s ^ 2) : ℂ) := by
      have hw_nn : 0 ≤ 1 - ζ ^ 2 / zetaC s ^ 2 :=
        sub_nonneg.mpr ((div_le_one hzc2_pos).mpr (pow_le_pow_left₀ hζ0.le hζ.le 2))
      rw [show 1 - ((ζ ^ 2 : ℝ) : ℂ) / z₀ = ((1 - ζ ^ 2 / zetaC s ^ 2 : ℝ) : ℂ) by
        dsimp only [z₀]; push_cast; rfl, ← Complex.ofReal_log hw_nn]
    have hre_gw : gramWeight s p ζ =
        (A_tilde ((ζ ^ 2 : ℝ) : ℂ)).re +
          ((E_B ((ζ ^ 2 : ℝ) : ℂ)).re / (p : ℝ)) * Real.log (1 - ζ ^ 2 / zetaC s ^ 2) := by
      have hre := congrArg Complex.re (hgram.symm.trans hgw)
      rw [Complex.ofReal_re, Complex.add_re, Complex.mul_re, hlog_eq, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, Complex.div_natCast_re] at hre
      exact hre
    rw [hre_gw]
    ring
  have hlog_bot : Tendsto (fun ζ : ℝ ↦ Real.log (1 - ζ ^ 2 / zetaC s ^ 2))
      (𝓝[<] zetaC s) atBot := Real.tendsto_log_nhdsGT_zero.comp hw_lim
  have hc_neg : (2 * (s : ℝ) ^ 2 / (p : ℝ)) * edgeLogCoeff s p < 0 := by
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
    have hs_pos : (0 : ℝ) < s := by positivity
    exact mul_neg_of_pos_of_neg (by positivity) (edgeLogCoeff_neg hs hp)
  have hmain_top : Tendsto (fun ζ : ℝ ↦
      A_tilde_p + (2 * (s : ℝ) ^ 2 / (p : ℝ)) * edgeLogCoeff s p *
        Real.log (1 - ζ ^ 2 / zetaC s ^ 2))
      (𝓝[<] zetaC s) atTop :=
    tendsto_const_nhds.add_atTop (hlog_bot.const_mul_atBot_of_neg hc_neg)
  have hgw_top : Tendsto (fun ζ : ℝ ↦ gramWeight s p ζ) (𝓝[<] zetaC s) atTop := by
    have hsum := hdiff_lim.add_atTop hmain_top
    refine hsum.congr (fun ζ ↦ ?_)
    ring
  exact ⟨⟨A_tilde_p, hdiff_lim⟩, hgw_top, edgeLogCoeff_neg hs hp⟩

end DivergenceMechanism

/-! ### 4. Discontinuity Density (`\label{def:discontinuity}`), Edge Density
(`\label{thm:edge-density}`), and Rational-Over-$\pi$ (`\label{cor:B1-rational}`) -/

section DiscontinuityAndEdgeDensity

/-- Literal discontinuity density formula `\eqref{eq:rho-def}` in `\label{def:discontinuity}`
(`sections/regime-ii.tex:520-526`):
$\rho_p^{\mathrm{lit}}(u) := -\frac{1}{2\pi i}\,\mathrm{Disc}\,\sigma_p^{\mathrm{cont}}(u)$. -/
noncomputable def rhoDiscontinuityLiteral (s p : ℕ) (u : ℝ) : ℂ :=
  -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * gramWeightDisc s p u

theorem rhoDiscontinuityLiteral_def (s p : ℕ) (u : ℝ) :
    rhoDiscontinuityLiteral s p u =
      -(1 / (2 * (Real.pi : ℂ) * Complex.I)) * gramWeightDisc s p u := by rfl

/-- Repaired real discontinuity density matching the resolvent sign (`+\frac{1}{2\pi i}`):
$\rho_p(u) := \frac{1}{\pi} \Im \sigma_p^{\mathrm{cont}}(u + i0)
= \frac{1}{2\pi i} \mathrm{Disc}\,\sigma_p^{\mathrm{cont}}(u)$. -/
noncomputable def rhoDiscontinuity (s p : ℕ) (u : ℝ) : ℝ :=
  (1 / Real.pi) * (gramWeightUpperVal s p u).im

theorem rhoDiscontinuity_def (s p : ℕ) (u : ℝ) :
    rhoDiscontinuity s p u = (1 / Real.pi) * (gramWeightUpperVal s p u).im := by rfl

/-- On `u > ζ_c^2`, the repaired real `rhoDiscontinuity` agrees identically with
`+(1 / (2πi)) gramWeightDisc s p u`, while `rhoDiscontinuityLiteral` is its exact negative. -/
theorem ofReal_rhoDiscontinuity_eq {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {u : ℝ}
    (hu : zetaC s ^ 2 < u) :
    (rhoDiscontinuity s p u : ℂ) =
        (1 / (2 * (Real.pi : ℂ) * Complex.I)) * gramWeightDisc s p u ∧
      rhoDiscontinuityLiteral s p u = -((rhoDiscontinuity s p u : ℂ)) := by
  have him := gramWeightDisc_eq_two_mul_I_mul_im hs hp hu
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hC : (rhoDiscontinuity s p u : ℂ) =
      (1 / (2 * (Real.pi : ℂ) * Complex.I)) * gramWeightDisc s p u := by
    rw [rhoDiscontinuity_def, him]
    push_cast
    field_simp [two_ne_zero, hpiC, Complex.I_ne_zero]
  have hlit : rhoDiscontinuityLiteral s p u = -((rhoDiscontinuity s p u : ℂ)) := by
    rw [rhoDiscontinuityLiteral_def, hC]
    ring
  exact ⟨hC, hlit⟩

/-- Expected positive edge density value `\eqref{eq:rho-edge}`:
$\rho_p(\zeta_c^2) := -\frac{2s^2}{p} B(\zeta_c^2)
= \frac{p}{2\pi} \frac{s^{2p+1}}{(s-1)^{2p+1}}$. -/
noncomputable def rhoEdgeVal (s p : ℕ) : ℝ :=
  -(2 * (s : ℝ) ^ 2 / (p : ℝ)) * edgeLogCoeff s p

theorem rhoEdgeVal_def (s p : ℕ) :
    rhoEdgeVal s p = -(2 * (s : ℝ) ^ 2 / (p : ℝ)) * edgeLogCoeff s p := by rfl

theorem rhoEdgeVal_pos {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) : 0 < rhoEdgeVal s p := by
  rw [rhoEdgeVal_def]
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hs_pos : (0 : ℝ) < s := by positivity
  have hneg : -(2 * (s : ℝ) ^ 2 / (p : ℝ)) < 0 := neg_lt_zero.mpr (by positivity)
  simpa [neg_mul] using mul_pos_of_neg_of_neg hneg (edgeLogCoeff_neg hs hp)

private lemma tendsto_gramWeight_cut_limits {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    ∃ r > 0, ∃ A_tilde E_B : ℂ → ℂ,
      AnalyticOnNhd ℂ A_tilde (Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r) ∧
      AnalyticOnNhd ℂ E_B (Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r) ∧
      (∀ u ∈ Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r,
        E_B (starRingEnd ℂ u) = starRingEnd ℂ (E_B u)) ∧
      E_B ((zetaC s ^ 2 : ℝ) : ℂ) = 2 * (s : ℂ) ^ 2 * (edgeLogCoeff s p : ℂ) ∧
      (∀ u ∈ Set.Ioo (zetaC s ^ 2) (zetaC s ^ 2 + r),
        gramWeightDisc s p u =
          -2 * (Real.pi : ℂ) * Complex.I * (E_B (u : ℂ) / (p : ℂ))) := by
  obtain ⟨r, A_tilde, E_B, hr, hA_ana, hE_ana, hsymm, hgw_eq, hE_val⟩ :=
    gramWeightCont_resonant_decomp hs hp
  refine ⟨r, hr, A_tilde, E_B, hA_ana, hE_ana, fun u hu ↦ (hsymm u hu).2, hE_val, fun u hu ↦ ?_⟩
  have hu_mem : (u : ℂ) ∈ Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (sub_pos.mpr hu.1)]
    linarith [hu.2]
  have hlat := tendsto_lateral_cut_limits hs hp hu.1
  have hgw_up : Tendsto (fun ε : ℝ ↦ gramWeightCont s p ((u : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (gramWeightUpperVal s p u)) := hlat.2.2.2.2.2.2.2.1
  have hgw_lo : Tendsto (fun ε : ℝ ↦ gramWeightCont s p ((u : ℂ) - (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 (gramWeightLowerVal s p u)) := hlat.2.2.2.2.2.2.2.2.1
  have hA_cont : ContinuousAt A_tilde (u : ℂ) := (hA_ana (u : ℂ) hu_mem).continuousAt
  have hE_cont : ContinuousAt E_B (u : ℂ) := (hE_ana (u : ℂ) hu_mem).continuousAt
  have hlog_up := tendsto_log_one_sub_div_upper hs hu.1
  have hlog_lo := tendsto_log_one_sub_div_lower hs hu.1
  have hball_nhd : Metric.ball ((zetaC s ^ 2 : ℝ) : ℂ) r ∈ 𝓝 (u : ℂ) :=
    Metric.isOpen_ball.mem_nhds hu_mem
  have hev_up : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      gramWeightCont s p ((u : ℂ) + (ε : ℂ) * Complex.I) =
        A_tilde ((u : ℂ) + (ε : ℂ) * Complex.I) +
          (E_B ((u : ℂ) + (ε : ℂ) * Complex.I) / (p : ℂ)) *
            Complex.log (1 - ((u : ℂ) + (ε : ℂ) * Complex.I) / ((zetaC s ^ 2 : ℝ) : ℂ)) := by
    filter_upwards [tendsto_add_mul_I_gt.eventually hball_nhd, self_mem_nhdsWithin]
      with ε hball hε
    exact hgw_eq _ ⟨hball, mem_gpSlitPlane_iff.mpr (Or.inl (by simpa using hε.ne'))⟩
  have hev_lo : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
      gramWeightCont s p ((u : ℂ) - (ε : ℂ) * Complex.I) =
        A_tilde ((u : ℂ) - (ε : ℂ) * Complex.I) +
          (E_B ((u : ℂ) - (ε : ℂ) * Complex.I) / (p : ℂ)) *
            Complex.log (1 - ((u : ℂ) - (ε : ℂ) * Complex.I) / ((zetaC s ^ 2 : ℝ) : ℂ)) := by
    filter_upwards [tendsto_sub_mul_I_gt.eventually hball_nhd, self_mem_nhdsWithin]
      with ε hball hε
    exact hgw_eq _ ⟨hball, mem_gpSlitPlane_iff.mpr (Or.inl (by simpa using hε.ne'))⟩
  let L0 : ℂ := (Real.log (u / zetaC s ^ 2 - 1) : ℂ)
  let Vp : ℂ := A_tilde (u : ℂ) + (E_B (u : ℂ) / (p : ℂ)) * (L0 - (Real.pi : ℂ) * Complex.I)
  let Vm : ℂ := A_tilde (u : ℂ) + (E_B (u : ℂ) / (p : ℂ)) * (L0 + (Real.pi : ℂ) * Complex.I)
  have hVp : Tendsto (fun ε : ℝ ↦ gramWeightCont s p ((u : ℂ) + (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 Vp) :=
    (((hA_cont.tendsto.comp tendsto_add_mul_I_gt).add
      (((hE_cont.tendsto.comp tendsto_add_mul_I_gt).div_const _).mul hlog_up))).congr'
      (hev_up.mono fun _ h ↦ h.symm)
  have hVm : Tendsto (fun ε : ℝ ↦ gramWeightCont s p ((u : ℂ) - (ε : ℂ) * Complex.I))
      (𝓝[>] (0 : ℝ)) (𝓝 Vm) :=
    (((hA_cont.tendsto.comp tendsto_sub_mul_I_gt).add
      (((hE_cont.tendsto.comp tendsto_sub_mul_I_gt).div_const _).mul hlog_lo))).congr'
      (hev_lo.mono fun _ h ↦ h.symm)
  rw [gramWeightDisc_def, tendsto_nhds_unique hgw_up hVp, tendsto_nhds_unique hgw_lo hVm]
  dsimp only [Vp, Vm]
  ring

/-- **Theorem (`\label{thm:edge-density}`, `\eqref{eq:rho-edge}`, Repaired positive edge density):**
for all `2 ≤ s` and `1 ≤ p`, $\lim_{u \downarrow \zeta_c^2} \rho_p(u) =
-\frac{2s^2}{p} B(\zeta_c^2) > 0$. -/
theorem thm_edge_density {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    Tendsto (rhoDiscontinuity s p) (𝓝[>] (zetaC s ^ 2)) (𝓝 (rhoEdgeVal s p)) ∧
      rhoEdgeVal s p = -(2 * (s : ℝ) ^ 2 / (p : ℝ)) * edgeLogCoeff s p ∧
      0 < rhoEdgeVal s p := by
  obtain ⟨r, hr, A_tilde, E_B, _, hE_ana, _, hE_val, hdisc_eq⟩ :=
    tendsto_gramWeight_cut_limits hs hp
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hofReal : Tendsto ((↑) : ℝ → ℂ) (𝓝[>] (zetaC s ^ 2)) (𝓝 ((zetaC s ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hE_lim : Tendsto (fun u : ℝ ↦ -((E_B (u : ℂ)).re / (p : ℝ)))
      (𝓝[>] (zetaC s ^ 2)) (𝓝 (rhoEdgeVal s p)) := by
    have hE_re : Tendsto (fun u : ℝ ↦ (E_B (u : ℂ)).re) (𝓝[>] (zetaC s ^ 2))
        (𝓝 (2 * (s : ℝ) ^ 2 * edgeLogCoeff s p)) := by
      have h1 := (Complex.continuous_re.tendsto _).comp
        ((hE_ana _ (Metric.mem_ball_self hr)).continuousAt.tendsto.comp hofReal)
      have hre_val : (2 * (s : ℂ) ^ 2 * (edgeLogCoeff s p : ℂ)).re =
          2 * (s : ℝ) ^ 2 * edgeLogCoeff s p := by
        rw [show (2 : ℂ) * (s : ℂ) ^ 2 * (edgeLogCoeff s p : ℂ) =
          ((2 * (s : ℝ) ^ 2 * edgeLogCoeff s p : ℝ) : ℂ) by push_cast; rfl,
          Complex.ofReal_re]
      rwa [hE_val, hre_val] at h1
    simpa [rhoEdgeVal_def, neg_div, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      (hE_re.div_const (p : ℝ)).neg
  have hev : ∀ᶠ u : ℝ in 𝓝[>] (zetaC s ^ 2),
      rhoDiscontinuity s p u = -((E_B (u : ℂ)).re / (p : ℝ)) := by
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right (zetaC s ^ 2) hr)] with u hu
    have hC1 := (ofReal_rhoDiscontinuity_eq hs hp hu.1).1
    have hC2 := hdisc_eq u hu
    have hC_eq : (rhoDiscontinuity s p u : ℂ) = -(E_B (u : ℂ) / (p : ℂ)) := by
      rw [hC1, hC2]
      have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [two_ne_zero, hpiC, Complex.I_ne_zero, hpC]
    have hre := congrArg Complex.re hC_eq
    simpa [Complex.ofReal_re, Complex.neg_re, Complex.div_natCast_re] using hre
  exact ⟨hE_lim.congr' (hev.mono fun _ h ↦ h.symm), rhoEdgeVal_def s p, rhoEdgeVal_pos hs hp⟩

/-- **Erratum counterexample for `\label{def:discontinuity}` and `\label{thm:edge-density}`:**
with the literal sign `\eqref{eq:rho-def}` ($\rho_p^{\mathrm{lit}}(u) = -\frac{1}{2\pi i}
\mathrm{Disc}\,\sigma_p^{\mathrm{cont}}(u)$) and the principal branch `Complex.log`,
`rhoDiscontinuityLiteral s p` converges to `-(rhoEdgeVal s p) < 0` as `u ↓ ζ_c^2`; in
particular at `s = 2, p = 1`, `rhoDiscontinuityLiteral 2 1` tends to `-4 / π ≠ 4 / π`. -/
theorem rho_edge_erratum_counterexample :
    (∀ {s p : ℕ}, 2 ≤ s → 1 ≤ p →
      Tendsto (rhoDiscontinuityLiteral s p) (𝓝[>] (zetaC s ^ 2))
        (𝓝 ((-rhoEdgeVal s p : ℝ) : ℂ)) ∧ -rhoEdgeVal s p < 0) ∧
    rhoEdgeVal 2 1 = 4 / Real.pi ∧
    ¬ Tendsto (rhoDiscontinuityLiteral 2 1) (𝓝[>] (zetaC 2 ^ 2))
        (𝓝 ((rhoEdgeVal 2 1 : ℝ) : ℂ)) := by
  have hgen : ∀ {s p : ℕ}, 2 ≤ s → 1 ≤ p →
      Tendsto (rhoDiscontinuityLiteral s p) (𝓝[>] (zetaC s ^ 2))
        (𝓝 ((-rhoEdgeVal s p : ℝ) : ℂ)) ∧ -rhoEdgeVal s p < 0 := by
    intro s p hs hp
    have hthm := (thm_edge_density hs hp).1
    have hneg_t : Tendsto (fun u : ℝ ↦ ((-rhoDiscontinuity s p u : ℝ) : ℂ))
        (𝓝[>] (zetaC s ^ 2)) (𝓝 ((-rhoEdgeVal s p : ℝ) : ℂ)) :=
      (Complex.continuous_ofReal.tendsto _).comp hthm.neg
    refine ⟨hneg_t.congr' ?_, neg_lt_zero.mpr (rhoEdgeVal_pos hs hp)⟩
    filter_upwards [self_mem_nhdsWithin] with u (hu : zetaC s ^ 2 < u)
    rw [(ofReal_rhoDiscontinuity_eq hs hp hu).2]
    push_cast; rfl
  have h21 : rhoEdgeVal 2 1 = 4 / Real.pi := by
    rw [rhoEdgeVal_def, edgeLogCoeff_def]
    norm_num
    ring
  refine ⟨hgen, h21, fun hbad ↦ ?_⟩
  have hgood := (hgen (s := 2) (p := 1) le_rfl le_rfl).1
  have heq := tendsto_nhds_unique hgood hbad
  have hre := congrArg Complex.re heq
  simp only [Complex.ofReal_re] at hre
  have hpos := rhoEdgeVal_pos (s := 2) (p := 1) le_rfl le_rfl
  linarith

/-- **Corollary (`\label{cor:B1-rational}`, Rational-over-$\pi$ structure):**
for all `2 ≤ s` and `1 ≤ p`, $\pi\,B(\zeta_c^2) \in \mathbb{Q}$, $\pi\,B(\zeta_c^2) < 0$,
$\pi\,\rho_p(\zeta_c^2) \in \mathbb{Q}$, and $\pi\,\rho_p(\zeta_c^2) > 0$. -/
theorem cor_B1_rational {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    (∃ q : ℚ, Real.pi * edgeLogCoeff s p = (q : ℝ)) ∧
      Real.pi * edgeLogCoeff s p < 0 ∧
      (∃ q : ℚ, Real.pi * rhoEdgeVal s p = (q : ℝ)) ∧
      0 < Real.pi * rhoEdgeVal s p := by
  let qB : ℚ := -(((p : ℚ) ^ 2 / 4) * ((s : ℚ) ^ (2 * p - 1) / (((s : ℚ) - 1) ^ (2 * p + 1))))
  let qR : ℚ := -(2 * (s : ℚ) ^ 2 / (p : ℚ)) * qB
  have hqB : Real.pi * edgeLogCoeff s p = (qB : ℝ) := by
    rw [edgeLogCoeff_def]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    dsimp only [qB]
    push_cast
    field_simp [hpi]
  have hqR : Real.pi * rhoEdgeVal s p = (qR : ℝ) := by
    rw [rhoEdgeVal_def]
    dsimp only [qR]
    push_cast
    rw [← hqB]
    ring
  exact ⟨⟨qB, hqB⟩, mul_neg_of_pos_of_neg Real.pi_pos (edgeLogCoeff_neg hs hp),
    ⟨qR, hqR⟩, mul_pos Real.pi_pos (rhoEdgeVal_pos hs hp)⟩

end DiscontinuityAndEdgeDensity

end Papers.arxiv_2603_23424
