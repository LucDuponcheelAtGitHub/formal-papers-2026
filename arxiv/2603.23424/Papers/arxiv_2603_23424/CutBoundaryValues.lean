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

public import Papers.arxiv_2603_23424.DensityAnalyticity

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cut Continuation, Lateral Boundary Values, and Stieltjes–Perron Inversion

Formalizes the `dslope`/logarithm decomposition of `gpCont` across `(0, τ_s ^ 2)`, holomorphic
extension of upper and lower branches across interior points `u₀ > ζ_c ^ 2`
(`\label{lem:interior-cut-ordinary}`), existence and finiteness of lateral boundary values of
$\mathcal G_p$ and $\sigma_p^{\mathrm{cont}}$ along the branch cut `(\zeta_c^2, \infty)`, the
branch-cut jump identity `\eqref{eq:mu-jump}` in `\label{prop:stieltjes}`, and Stieltjes–Perron
inversion `\label{thm:spectral-density}` (`\eqref{eq:perron}`) for $1 \le p \le s$ in Sections
`\ref{sec:regime-2}` and `\ref{sec:univalence}` of `arXiv:2603.23424v2`.

## Main declarations

* `Papers.«arxiv-2603.23424».exists_gpCont_dslope_decomp`
* `Papers.«arxiv-2603.23424».lem_interior_cut_ordinary`
* `Papers.«arxiv-2603.23424».gpUpperVal`, `Papers.«arxiv-2603.23424».gpLowerVal`,
  `Papers.«arxiv-2603.23424».gpDisc`
* `Papers.«arxiv-2603.23424».gramWeightUpperVal`,
  `Papers.«arxiv-2603.23424».gramWeightLowerVal`, `Papers.«arxiv-2603.23424».gramWeightDisc`
* `Papers.«arxiv-2603.23424».gpSpectralDensity_eq_jump`
* `Papers.«arxiv-2603.23424».prop_stieltjes`
* `Papers.«arxiv-2603.23424».thm_spectral_density`

## Source correspondence

* Section `\ref{sec:regime-2}` (`sections/regime-ii.tex` of `arXiv:2603.23424v2`):
  `\label{prop:stieltjes}` (`\eqref{eq:mu-jump}`), `\label{thm:spectral-density}`
  (`\eqref{eq:perron}`).
* Section `\ref{sec:univalence}` (`sections/univalence.tex`): `\label{lem:interior-cut-ordinary}`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real Topology

namespace Papers.arxiv_2603_23424

/-! ### 1. Complex Logarithm Branch Jumps and Elementary Stieltjes Integral -/

section LogBranchAndKernel

private lemma complex_arg_pos_of_im_pos {w : ℂ} (hw : 0 < w.im) : 0 < w.arg := by
  have hw_ne : w ≠ 0 := fun h0 ↦ hw.ne' (by simp [h0])
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hsin_pos : 0 < Real.sin w.arg := by
    rw [Complex.sin_arg]
    exact div_pos hw hnorm_pos
  by_contra hle
  rw [not_lt] at hle
  have hneg_nn : 0 ≤ -w.arg := neg_nonneg.mpr hle
  have hneg_le : -w.arg ≤ Real.pi := by linarith [Complex.neg_pi_lt_arg w]
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hneg_nn hneg_le
  rw [Real.sin_neg] at hsin_nn
  linarith

private lemma complex_arg_neg_of_im_neg {w : ℂ} (hw : w.im < 0) : w.arg < 0 := by
  have hw_ne : w ≠ 0 := fun h0 ↦ hw.ne (by simp [h0])
  have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
  have hsin_neg : Real.sin w.arg < 0 := by
    rw [Complex.sin_arg]
    exact div_neg_of_neg_of_pos hw hnorm_pos
  by_contra hnn
  rw [not_lt] at hnn
  have hsin_nn := Real.sin_nonneg_of_nonneg_of_le_pi hnn (Complex.arg_le_pi w)
  linarith

private lemma complex_log_neg_of_im_pos {w : ℂ} (hw : 0 < w.im) :
    Complex.log (-w) = Complex.log w - Real.pi * Complex.I := by
  have hw_ne : w ≠ 0 := fun h0 ↦ hw.ne' (by simp [h0])
  let z : ℂ := Complex.log w - Real.pi * Complex.I
  have hexp : Complex.exp z = -w := by
    dsimp only [z]
    rw [Complex.exp_sub, Complex.exp_log hw_ne, Complex.exp_pi_mul_I]
    ring
  have harg_pos : 0 < w.arg := complex_arg_pos_of_im_pos hw
  have him_gt : -Real.pi < z.im := by
    simp only [z, Complex.sub_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    linarith [Complex.neg_pi_lt_arg w]
  have him_le : z.im ≤ Real.pi := by
    simp only [z, Complex.sub_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    linarith [Complex.arg_le_pi w, Real.pi_pos]
  rw [← hexp, Complex.log_exp him_gt him_le]

private lemma complex_log_neg_of_im_neg {w : ℂ} (hw : w.im < 0) :
    Complex.log (-w) = Complex.log w + Real.pi * Complex.I := by
  have hw_ne : w ≠ 0 := fun h0 ↦ hw.ne (by simp [h0])
  let z : ℂ := Complex.log w + Real.pi * Complex.I
  have hexp : Complex.exp z = -w := by
    dsimp only [z]
    rw [Complex.exp_add, Complex.exp_log hw_ne, Complex.exp_pi_mul_I, mul_neg_one]
  have harg_neg : w.arg < 0 := complex_arg_neg_of_im_neg hw
  have him_gt : -Real.pi < z.im := by
    simp only [z, Complex.add_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    linarith [Complex.neg_pi_lt_arg w, Real.pi_pos]
  have him_le : z.im ≤ Real.pi := by
    simp only [z, Complex.add_im, Complex.log_im, Complex.mul_im, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    linarith
  rw [← hexp, Complex.log_exp him_gt him_le]

private lemma one_sub_mul_mem_slitPlane {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {u : ℂ}
    (hu : u ∈ cutSlitPlane b⁻¹) {t : ℝ} (ht : t ∈ Set.Icc a b) :
    1 - u * (t : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rw [mem_cutSlitPlane_iff] at hu
  rcases hu with him | hre
  · right
    simp only [Complex.sub_im, Complex.one_im, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add, zero_sub, neg_ne_zero]
    exact mul_ne_zero him (ha.trans_le ht.1).ne'
  · left
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    have ht0 : 0 < t := ha.trans_le ht.1
    rcases le_or_gt u.re 0 with hu0 | hu_pos
    · have : u.re * t ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu0 ht0.le
      linarith
    · have hb_pos : 0 < b := ha.trans_le hab
      have h1 : u.re * t ≤ u.re * b := mul_le_mul_of_nonneg_left ht.2 hu_pos.le
      have h2 : u.re * b < 1 := (lt_div_iff₀ hb_pos).mp (by simpa [one_div] using hre)
      linarith

private lemma integral_one_sub_mul_inv {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) {u : ℂ}
    (hu0 : u ≠ 0) (hu : u ∈ cutSlitPlane b⁻¹) :
    ∫ t in Set.Ioo a b, (1 - u * (t : ℂ))⁻¹ =
      -(u⁻¹) * (Complex.log (1 - u * (b : ℂ)) - Complex.log (1 - u * (a : ℂ))) := by
  let F : ℝ → ℂ := fun t ↦ -(u⁻¹) * Complex.log (1 - u * (t : ℂ))
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt F (1 - u * (t : ℂ))⁻¹ t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have hslit : 1 - u * (t : ℂ) ∈ Complex.slitPlane :=
      one_sub_mul_mem_slitPlane ha hab hu ht
    have hlog := (Complex.hasStrictDerivAt_log hslit).hasDerivAt
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 - u * (x : ℂ)) (-u) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) t :=
        (Complex.ofRealCLM.hasDerivAt (x := t)).congr_deriv (by simp)
      simpa using (h1.const_mul u).const_sub 1
    have hcomp := (hlog.comp t hlin).const_mul (-(u⁻¹))
    refine hcomp.congr_deriv ?_
    have hne : 1 - u * (t : ℂ) ≠ 0 := Complex.slitPlane_ne_zero hslit
    field_simp [hu0, hne]
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ (1 - u * (t : ℂ))⁻¹) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    exact (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).continuousOn.inv₀
      fun t ht ↦ Complex.slitPlane_ne_zero (one_sub_mul_mem_slitPlane ha hab hu ht)
  have hint : IntervalIntegrable (fun t : ℝ ↦ (1 - u * (t : ℂ))⁻¹) volume a b :=
    hcont_inv.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo] at hftc
  rw [hftc]
  dsimp only [F]
  ring

end LogBranchAndKernel

/-! ### 2. `dslope`–Logarithm Decomposition of `gpCont` -/

section DSlopeDecomp

private lemma analyticOnNhd_conj_refl_local {f : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hsymm : ∀ z ∈ U, starRingEnd ℂ z ∈ U) (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (fun z ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) U := by
  refine DifferentiableOn.analyticOnNhd (fun z hz ↦ ?_) hU
  have hdf : HasDerivAt f (deriv f (starRingEnd ℂ z)) (starRingEnd ℂ z) :=
    (hf (starRingEnd ℂ z) (hsymm z hz)).differentiableAt.hasDerivAt
  have hsl : Tendsto (fun t : ℂ ↦ t⁻¹ • (f (starRingEnd ℂ z + t) - f (starRingEnd ℂ z)))
      (𝓝[≠] 0) (𝓝 (deriv f (starRingEnd ℂ z))) :=
    hasDerivAt_iff_tendsto_slope_zero.mp hdf
  have hc_nhds : Tendsto (starRingEnd ℂ) (𝓝[≠] (0 : ℂ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa using (Complex.continuous_conj.tendsto (0 : ℂ)).mono_left nhdsWithin_le_nhds,
      eventually_nhdsWithin_of_forall fun t ht ↦ mt (congrArg (starRingEnd ℂ)) (by simpa using ht)⟩
  have hcomp := (Complex.continuous_conj.tendsto _).comp (hsl.comp hc_nhds)
  have hd : HasDerivAt (fun w ↦ starRingEnd ℂ (f (starRingEnd ℂ w)))
      (starRingEnd ℂ (deriv f (starRingEnd ℂ z))) z := by
    refine hasDerivAt_iff_tendsto_slope_zero.mpr (hcomp.congr fun t ↦ ?_)
    dsimp only [Function.comp_apply, smul_eq_mul]
    rw [map_mul, map_inv₀, map_sub, Complex.conj_conj, map_add]
  exact hd.differentiableAt.differentiableWithinAt

private lemma deriv_conj_symm_local {f : ℂ → ℂ} {U : Set ℂ}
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

/-- **Holomorphic `dslope`–logarithm decomposition of `gpCont`** on `[a, τ_s ^ 2]` for every
`a ∈ (0, τ_s ^ 2)`: separates the local cut singularity of `gpCont s p` via a conjugation-invariant
analytic factor `Ψ` and holomorphic `dslope` integral `D_slope`. -/
theorem exists_gpCont_dslope_decomp {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p)
    {a : ℝ} (ha : a ∈ Set.Ioo 0 (tauS s ^ 2)) :
    ∃ (W : Set ℂ) (Ψ D_slope : ℂ → ℂ),
      IsOpen W ∧
      ((↑) : ℝ → ℂ) '' Set.Icc a (tauS s ^ 2) ⊆ W ∧
      (∀ z ∈ W, starRingEnd ℂ z ∈ W) ∧
      AnalyticOnNhd ℂ Ψ W ∧
      AnalyticOnNhd ℂ D_slope W ∧
      (∀ z ∈ W, Ψ (starRingEnd ℂ z) = starRingEnd ℂ (Ψ z)) ∧
      (∀ z ∈ W, D_slope (starRingEnd ℂ z) = starRingEnd ℂ (D_slope z)) ∧
      Ψ ((tauS s ^ 2 : ℝ) : ℂ) = ((gpAsympConst s p / (2 * tauS s ^ 6) : ℝ) : ℂ) ∧
      (∀ t ∈ Set.Ioo a (tauS s ^ 2),
        (gpSpectralDensity s p t : ℂ) = (((tauS s ^ 2 - t : ℝ) : ℂ) ^ 2) * Ψ (t : ℂ)) ∧
      (∀ u ∈ gpSlitPlane s, u ≠ 0 → u⁻¹ ∈ W →
        gpCont s p u =
          (∫ t in Set.Ioo 0 a, (gpSpectralDensity s p t : ℂ) / (1 - u * (t : ℂ))) -
            u⁻¹ * D_slope (u⁻¹) +
            (((tauS s ^ 2 : ℝ) : ℂ) - u⁻¹) ^ 2 * Ψ (u⁻¹) *
              (-(u⁻¹) * (Complex.log (1 - u * ((tauS s ^ 2 : ℝ) : ℂ)) -
                Complex.log (1 - u * (a : ℂ))))) := by
  let b : ℝ := tauS s ^ 2
  obtain ⟨W, Ψ, hW_open, hW_sub, hW_symm, hΨ_ana, hΨ_symm, hΨ_tau, hΨ_eq⟩ :=
    exists_gpSpectralDensity_holomorphic_factor hs hp ha
  let F : ℂ → ℂ := fun z ↦ ((b : ℂ) - z) ^ 2 * Ψ z
  have hF_ana : AnalyticOnNhd ℂ F W := fun z hz ↦
    ((analyticAt_const.sub analyticAt_id).pow 2).mul (hΨ_ana z hz)
  have hF_symm : ∀ z ∈ W, F (starRingEnd ℂ z) = starRingEnd ℂ (F z) := fun z hz ↦ by
    dsimp [F]
    rw [hΨ_symm z hz, map_mul, map_pow, map_sub, Complex.conj_ofReal]
  have hF_real : ∀ t ∈ Set.Ioo a b, (gpSpectralDensity s p t : ℂ) = F (t : ℂ) := fun t ht ↦ by
    rw [hΨ_eq t ht]; dsimp [F, b]; push_cast; rfl
  let D_slope : ℂ → ℂ := fun z ↦ ∫ t in Set.Ioo a b, dslope F z (t : ℂ)
  have hD_ana : AnalyticOnNhd ℂ D_slope W :=
    analyticOnNhd_setIntegral_dslope_Ioo hW_open ha.2.le hW_sub hF_ana
  have hD_symm : ∀ z ∈ W, D_slope (starRingEnd ℂ z) = starRingEnd ℂ (D_slope z) := fun z hz ↦ by
    dsimp [D_slope]
    rw [← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have htW : (t : ℂ) ∈ W := hW_sub ⟨t, Set.Ioo_subset_Icc_self ht, rfl⟩
    by_cases htz : (t : ℂ) = z
    · subst htz
      have hconj_t : starRingEnd ℂ (t : ℂ) = (t : ℂ) := Complex.conj_ofReal t
      have hds := deriv_conj_symm_local hF_ana.differentiableOn hW_open hF_symm hz
      rw [hconj_t] at hds ⊢
      rw [dslope_same, ← hds]
    · have htz_conj : (t : ℂ) ≠ starRingEnd ℂ z := by
        intro heq
        apply htz
        have := congrArg (starRingEnd ℂ) heq
        simpa using this
      rw [dslope_of_ne _ htz_conj, dslope_of_ne _ htz, slope_def_field, slope_def_field]
      rw [map_div₀, map_sub, map_sub, ← hF_symm z hz, ← hF_symm (t : ℂ) htW, Complex.conj_ofReal]
  refine ⟨W, Ψ, D_slope, hW_open, hW_sub, hW_symm, hΨ_ana, hD_ana, hΨ_symm, hD_symm, hΨ_tau,
    hΨ_eq, fun u hu hu0 huinv ↦ ?_⟩
  have hu_cut : u ∈ cutSlitPlane b⁻¹ := by
    rwa [show b⁻¹ = zetaC s ^ 2 by dsimp [b]; rw [tauS_sq_eq_inv_zetaC_sq, inv_inv],
      ← gpSlitPlane_def]
  obtain ⟨m, hm_pos, hm_bd⟩ := exists_lower_bound_norm_one_sub (pow_pos (tauS_pos hs) 2) hu_cut
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ (1 - u * (t : ℂ))⁻¹) (Set.Icc 0 b) :=
    (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).continuousOn.inv₀
      fun t ht ↦ one_sub_mul_ne_zero_of_mem_cutSlitPlane hu_cut ht
  have hint_full : IntegrableOn (fun t : ℝ ↦ (gpSpectralDensity s p t : ℂ) / (1 - u * (t : ℂ)))
      (Set.Ioo 0 b) := by
    have hpiece : Measurable (Set.piecewise (Set.Icc 0 b) (fun t : ℝ ↦ (1 - u * (t : ℂ))⁻¹) 0) :=
      hcont_inv.measurable_piecewise continuousOn_const measurableSet_Icc
    have haesm : AEStronglyMeasurable
        (fun t : ℝ ↦ (gpSpectralDensity s p t : ℂ) / (1 - u * (t : ℂ)))
        (volume.restrict (Set.Ioo 0 b)) := by
      have hmeas_g : AEStronglyMeasurable (fun t : ℝ ↦ (gpSpectralDensity s p t : ℂ))
          (volume.restrict (Set.Ioo 0 b)) :=
        Complex.continuous_ofReal.measurable.comp
          (measurable_gpSpectralDensity hs hp) |>.aestronglyMeasurable.restrict
      exact (hmeas_g.mul hpiece.aestronglyMeasurable.restrict).congr
        ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
          simp only [Pi.mul_apply, Set.piecewise_eq_of_mem _ _ _ (Set.Ioo_subset_Icc_self ht),
            div_eq_mul_inv])
    refine Integrable.mono' (((integrable_gpSpectralDensity hs hp).norm.const_mul m⁻¹).integrableOn)
      haesm ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ ?_)
    rw [norm_div, Complex.norm_real, div_eq_mul_inv, mul_comm]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hm_pos (hm_bd t (Set.Ioo_subset_Icc_self ht)))
      (norm_nonneg _)
  have hunion : Set.Ioo 0 a ∪ Set.Ico a b = Set.Ioo 0 b := Set.Ioo_union_Ico_eq_Ioo ha.1 ha.2.le
  have hdisj : Disjoint (Set.Ioo 0 a) (Set.Ico a b) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ h1.2.not_ge h2.1
  have hint_0a : IntegrableOn (fun t : ℝ ↦ (gpSpectralDensity s p t : ℂ) / (1 - u * (t : ℂ)))
      (Set.Ioo 0 a) := hint_full.mono_set (hunion ▸ Set.subset_union_left)
  have hint_ab_ico : IntegrableOn (fun t : ℝ ↦ (gpSpectralDensity s p t : ℂ) / (1 - u * (t : ℂ)))
      (Set.Ico a b) := hint_full.mono_set (hunion ▸ Set.subset_union_right)
  have hsplit : gpCont s p u =
      (∫ t in Set.Ioo 0 a, (gpSpectralDensity s p t : ℂ) / (1 - u * (t : ℂ))) +
        ∫ t in Set.Ioo a b, (gpSpectralDensity s p t : ℂ) / (1 - u * (t : ℂ)) := by
    rw [gpCont_eq_setIntegral_Ioo]
    change ∫ t in Set.Ioo 0 b, _ = _
    rw [← hunion, setIntegral_union hdisj measurableSet_Ico hint_0a hint_ab_ico,
      integral_Ico_eq_integral_Ioo]
  have hid : ∀ t ∈ Set.Ioo a b,
      (gpSpectralDensity s p t : ℂ) / (1 - u * (t : ℂ)) =
        F u⁻¹ * (1 - u * (t : ℂ))⁻¹ - u⁻¹ * dslope F u⁻¹ (t : ℂ) := fun t ht ↦ by
    have hden : 1 - u * (t : ℂ) ≠ 0 :=
      one_sub_mul_ne_zero_of_mem_cutSlitPlane hu_cut ⟨ha.1.le.trans ht.1.le, ht.2.le⟩
    have hsl := sub_smul_dslope F u⁻¹ (t : ℂ)
    rw [smul_eq_mul] at hsl
    have hFt : F (t : ℂ) = F u⁻¹ + ((t : ℂ) - u⁻¹) * dslope F u⁻¹ (t : ℂ) := by
      linear_combination -hsl
    rw [hF_real t ht, hFt]
    field_simp [hu0, hden]
    ring
  have hint_ker : IntegrableOn (fun t : ℝ ↦ F u⁻¹ * (1 - u * (t : ℂ))⁻¹) (Set.Ioo a b) := by
    have hcont : ContinuousOn (fun t : ℝ ↦ F u⁻¹ * (1 - u * (t : ℂ))⁻¹) (Set.Icc a b) :=
      continuousOn_const.mul (hcont_inv.mono (Set.Icc_subset_Icc ha.1.le le_rfl))
    exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hint_dsl : IntegrableOn (fun t : ℝ ↦ u⁻¹ * dslope F u⁻¹ (t : ℂ)) (Set.Ioo a b) := by
    have hana_d : AnalyticOnNhd ℂ (dslope F u⁻¹) W := hF_ana.dslope u⁻¹
    have hcont : ContinuousOn (fun t : ℝ ↦ u⁻¹ * dslope F u⁻¹ (t : ℂ)) (Set.Icc a b) :=
      continuousOn_const.mul
        ((hana_d.continuousOn).comp Complex.continuous_ofReal.continuousOn fun t ht ↦
          hW_sub ⟨t, ht, rfl⟩)
    exact (hcont.integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  have hright_eq : (∫ t in Set.Ioo a b, (gpSpectralDensity s p t : ℂ) / (1 - u * (t : ℂ))) =
      F u⁻¹ * (∫ t in Set.Ioo a b, (1 - u * (t : ℂ))⁻¹) - u⁻¹ * D_slope u⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioo hid, integral_sub hint_ker hint_dsl,
      integral_const_mul, integral_const_mul]
  rw [hsplit, hright_eq, integral_one_sub_mul_inv ha.1 ha.2.le hu0 hu_cut]
  dsimp only [F]
  ring

end DSlopeDecomp

/-! ### 3. Interior Cut Continuation (`\label{lem:interior-cut-ordinary}`) and Boundary Limits -/

section InteriorCutAndLimits

private lemma eulerOp_congr_nhds (s p : ℕ) {f g : ℂ → ℂ} {u : ℂ} (h : f =ᶠ[𝓝 u] g) :
    eulerOp s p f =ᶠ[𝓝 u] eulerOp s p g := by
  obtain ⟨V, hV_mem, hV_eq⟩ := eventually_iff_exists_mem.mp h
  obtain ⟨W, hW_sub, hW_open, huW⟩ := mem_nhds_iff.mp hV_mem
  refine eventually_of_mem (hW_open.mem_nhds huW) fun z hz ↦ ?_
  have hz_eq : f =ᶠ[𝓝 z] g :=
    eventually_of_mem (hW_open.mem_nhds hz) fun w hw ↦ hV_eq w (hW_sub hw)
  rw [eulerOp_def, eulerOp_def, hV_eq z (hW_sub hz), hz_eq.deriv_eq]

private lemma analyticOnNhd_eulerOp_local (s p : ℕ) {f : ℂ → ℂ} {U : Set ℂ}
    (hf : AnalyticOnNhd ℂ f U) :
    AnalyticOnNhd ℂ (eulerOp s p f) U := fun u hu ↦ by
  have hEq : eulerOp s p f = fun z : ℂ ↦ (p : ℂ) * f z + (s : ℂ) * z * deriv f z := by
    ext z; exact eulerOp_def s p f z
  rw [hEq]
  exact (analyticAt_const.mul (hf u hu)).add
    ((analyticAt_const.mul analyticAt_id).mul (hf u hu).deriv)

/-- **Interior points of the branch cut are ordinary (`\label{lem:interior-cut-ordinary}`):**
for `2 ≤ s`, `1 ≤ p`, and every `u₀ > ζ_c ^ 2`, the upper and lower branches of `gpCont s p`
extend holomorphically to a full disk `Metric.ball (u₀ : ℂ) r` centered at `u₀`, satisfy Schwarz
reflection `Gm (starRingEnd ℂ u) = starRingEnd ℂ (Gp u)`, and satisfy the exact jump identity
`Gp u₀ - Gm u₀ = 2 π i u₀⁻¹ gpSpectralDensity s p u₀⁻¹`. -/
theorem lem_interior_cut_ordinary {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {u₀ : ℝ}
    (hu₀ : zetaC s ^ 2 < u₀) :
    ∃ (r : ℝ) (Gp Gm : ℂ → ℂ), 0 < r ∧
      AnalyticOnNhd ℂ Gp (Metric.ball (u₀ : ℂ) r) ∧
      AnalyticOnNhd ℂ Gm (Metric.ball (u₀ : ℂ) r) ∧
      (∀ u ∈ Metric.ball (u₀ : ℂ) r, 0 < u.im → Gp u = gpCont s p u) ∧
      (∀ u ∈ Metric.ball (u₀ : ℂ) r, u.im < 0 → Gm u = gpCont s p u) ∧
      (∀ u ∈ Metric.ball (u₀ : ℂ) r, Gm (starRingEnd ℂ u) = starRingEnd ℂ (Gp u)) ∧
      Gp (u₀ : ℂ) - Gm (u₀ : ℂ) =
        2 * (Real.pi : ℂ) * Complex.I * (u₀ : ℂ)⁻¹ * (gpSpectralDensity s p u₀⁻¹ : ℂ) := by
  let b : ℝ := tauS s ^ 2
  have hb_eq : b = (zetaC s ^ 2)⁻¹ := tauS_sq_eq_inv_zetaC_sq s
  have hzc2_pos : 0 < zetaC s ^ 2 := pow_pos (zetaC_pos hs) 2
  have hu₀_pos : 0 < u₀ := hzc2_pos.trans hu₀
  let t₀ : ℝ := u₀⁻¹
  have ht₀_pos : 0 < t₀ := inv_pos.mpr hu₀_pos
  have ht₀_lt : t₀ < b := by
    rw [hb_eq]; exact inv_strictAnti₀ hzc2_pos hu₀
  let a : ℝ := t₀ / 2
  have ha_pos : 0 < a := half_pos ht₀_pos
  have ha_lt_t₀ : a < t₀ := half_lt_self ht₀_pos
  have ha_lt_b : a < b := ha_lt_t₀.trans ht₀_lt
  obtain ⟨W, Ψ, D_slope, hW_open, hW_sub, _, hΨ_ana, hD_ana, _, _, _, hΨ_eq, hdecomp⟩ :=
    exists_gpCont_dslope_decomp hs hp ⟨ha_pos, ha_lt_b⟩
  let Ω₁ : Set ℂ := {u : ℂ | 0 < u.re}
  let Ω₂ : Set ℂ := Ω₁ ∩ (fun u : ℂ ↦ u⁻¹) ⁻¹' W
  let Ω₃ : Set ℂ := {u : ℂ | 0 < (1 - u * (a : ℂ)).re}
  let Ω₄ : Set ℂ := {u : ℂ | 0 < (u * (b : ℂ) - 1).re}
  let Ω : Set ℂ := (Ω₂ ∩ Ω₃) ∩ Ω₄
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
    have h4 : IsOpen Ω₄ :=
      isOpen_lt continuous_const (Complex.continuous_re.comp
        ((continuous_id.mul continuous_const).sub continuous_const))
    exact (h2.inter h3).inter h4
  have hu₀_mem : (u₀ : ℂ) ∈ Ω := by
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · dsimp only [Ω₁, Set.mem_ofPred_eq]; simpa using hu₀_pos
    · change ((u₀ : ℂ))⁻¹ ∈ W
      rw [show ((u₀ : ℂ))⁻¹ = (t₀ : ℂ) by simp [t₀]]
      exact hW_sub ⟨t₀, ⟨ha_lt_t₀.le, ht₀_lt.le⟩, rfl⟩
    · dsimp only [Ω₃, Set.mem_ofPred_eq]
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.ofReal_re]
      have : u₀ * a = 1 / 2 := by dsimp [a, t₀]; field_simp [hu₀_pos.ne']
      linarith
    · dsimp only [Ω₄, Set.mem_ofPred_eq]
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.ofReal_re]
      have hb_gt : 1 < u₀ * b := by
        rw [hb_eq, ← div_eq_mul_inv]
        exact (one_lt_div hzc2_pos).mpr hu₀
      linarith
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ_open (u₀ : ℂ) hu₀_mem
  let B : Set ℂ := Metric.ball (u₀ : ℂ) r
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_Ω : ∀ u ∈ B, u ∈ Ω := fun u hu ↦ hr_sub hu
  have hB_ne_zero : ∀ u ∈ B, u ≠ 0 := fun u hu h0 ↦ by
    have hre := (hB_Ω u hu).1.1.1
    dsimp only [Ω₁, Set.mem_ofPred_eq] at hre
    exact hre.ne' (by simp [h0])
  have hB_cut0a : ∀ u ∈ B, ∀ t ∈ Set.Icc 0 a, 1 - u * (t : ℂ) ≠ 0 := by
    intro u hu t ht h0
    have h1a : 0 < 1 - u.re * a := by
      have := (hB_Ω u hu).1.2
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
  have hI_left_ana : AnalyticOnNhd ℂ I_left B :=
    analyticOnNhd_setIntegral_stieltjes_Ioo hB_open ha_pos.le
      ((integrable_gpSpectralDensity hs hp).integrableOn) hB_cut0a
  let F : ℂ → ℂ := fun z ↦ ((b : ℂ) - z) ^ 2 * Ψ z
  let H_mid : ℂ → ℂ := fun u ↦
    I_left u - u⁻¹ * D_slope u⁻¹ +
      F u⁻¹ * (u⁻¹ * (Complex.log (1 - u * (a : ℂ)) - Complex.log (u * (b : ℂ) - 1)))
  let J : ℂ → ℂ := fun u ↦ (Real.pi : ℂ) * Complex.I * u⁻¹ * F u⁻¹
  let Gp : ℂ → ℂ := fun u ↦ H_mid u + J u
  let Gm : ℂ → ℂ := fun u ↦ H_mid u - J u
  have hF_ana : AnalyticOnNhd ℂ F W := fun z hz ↦
    ((analyticAt_const.sub analyticAt_id).pow 2).mul (hΨ_ana z hz)
  have hlog_ana : AnalyticOnNhd ℂ Complex.log Complex.slitPlane :=
    DifferentiableOn.analyticOnNhd
      (fun w hw ↦
        (Complex.hasStrictDerivAt_log hw).hasDerivAt.differentiableAt.differentiableWithinAt)
      Complex.isOpen_slitPlane
  have hH_ana : AnalyticOnNhd ℂ H_mid B := fun u hu ↦ by
    have huΩ := hB_Ω u hu
    have hu0 := hB_ne_zero u hu
    have hinv : AnalyticAt ℂ (fun w : ℂ ↦ w⁻¹) u := analyticAt_inv hu0
    have hD_u : AnalyticAt ℂ (fun w : ℂ ↦ D_slope w⁻¹) u := (hD_ana u⁻¹ huΩ.1.1.2).comp hinv
    have hF_u : AnalyticAt ℂ (fun w : ℂ ↦ F w⁻¹) u := (hF_ana u⁻¹ huΩ.1.1.2).comp hinv
    have hlin1 : AnalyticAt ℂ (fun w : ℂ ↦ 1 - w * (a : ℂ)) u :=
      analyticAt_const.sub (analyticAt_id.mul analyticAt_const)
    have hlog1 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.log (1 - w * (a : ℂ))) u :=
      AnalyticAt.comp (f := fun w : ℂ ↦ 1 - w * (a : ℂ))
        (hlog_ana _ (Complex.mem_slitPlane_iff.mpr (Or.inl huΩ.1.2))) hlin1
    have hlin2 : AnalyticAt ℂ (fun w : ℂ ↦ w * (b : ℂ) - 1) u :=
      (analyticAt_id.mul analyticAt_const).sub analyticAt_const
    have hlog2 : AnalyticAt ℂ (fun w : ℂ ↦ Complex.log (w * (b : ℂ) - 1)) u :=
      AnalyticAt.comp (f := fun w : ℂ ↦ w * (b : ℂ) - 1)
        (hlog_ana _ (Complex.mem_slitPlane_iff.mpr (Or.inl huΩ.2))) hlin2
    exact ((hI_left_ana u hu).sub (hinv.mul hD_u)).add
      (hF_u.mul (hinv.mul (hlog1.sub hlog2)))
  have hJ_ana : AnalyticOnNhd ℂ J B := fun u hu ↦
    (analyticAt_const.mul (analyticAt_inv (hB_ne_zero u hu))).mul
      ((hF_ana u⁻¹ (hB_Ω u hu).1.1.2).comp (analyticAt_inv (hB_ne_zero u hu)))
  have hGp_ana : AnalyticOnNhd ℂ Gp B := fun u hu ↦ (hH_ana u hu).add (hJ_ana u hu)
  have hGm_ana : AnalyticOnNhd ℂ Gm B := fun u hu ↦ (hH_ana u hu).sub (hJ_ana u hu)
  have hGp_eq : ∀ u ∈ B, 0 < u.im → Gp u = gpCont s p u := fun u hu him ↦ by
    have hslit : u ∈ gpSlitPlane s := mem_gpSlitPlane_iff.mpr (Or.inl him.ne')
    have hu0 := hB_ne_zero u hu
    have huΩ := hB_Ω u hu
    have hd := hdecomp u hslit hu0 huΩ.1.1.2
    have hb_pos : 0 < b := pow_pos (tauS_pos hs) 2
    have hsub_im : 0 < (u * (b : ℂ) - 1).im := by
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        zero_add, Complex.one_im, sub_zero]
      exact mul_pos him hb_pos
    have hlog_eq : Complex.log (1 - u * (b : ℂ)) =
        Complex.log (u * (b : ℂ) - 1) - (Real.pi : ℂ) * Complex.I := by
      have hneg : 1 - u * (b : ℂ) = -(u * (b : ℂ) - 1) := by ring
      rw [hneg, complex_log_neg_of_im_pos hsub_im]
    rw [hd]
    dsimp only [Gp, H_mid, J, I_left, F, b] at hlog_eq ⊢
    rw [hlog_eq]
    ring
  have hGm_eq : ∀ u ∈ B, u.im < 0 → Gm u = gpCont s p u := fun u hu him ↦ by
    have hslit : u ∈ gpSlitPlane s := mem_gpSlitPlane_iff.mpr (Or.inl him.ne)
    have hu0 := hB_ne_zero u hu
    have huΩ := hB_Ω u hu
    have hd := hdecomp u hslit hu0 huΩ.1.1.2
    have hb_pos : 0 < b := pow_pos (tauS_pos hs) 2
    have hsub_im : (u * (b : ℂ) - 1).im < 0 := by
      simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        zero_add, Complex.one_im, sub_zero]
      exact mul_neg_of_neg_of_pos him hb_pos
    have hlog_eq : Complex.log (1 - u * (b : ℂ)) =
        Complex.log (u * (b : ℂ) - 1) + (Real.pi : ℂ) * Complex.I := by
      have hneg : 1 - u * (b : ℂ) = -(u * (b : ℂ) - 1) := by ring
      rw [hneg, complex_log_neg_of_im_neg hsub_im]
    rw [hd]
    dsimp only [Gm, H_mid, J, I_left, F, b] at hlog_eq ⊢
    rw [hlog_eq]
    ring
  have hconj_symm : ∀ u ∈ B, Gm (starRingEnd ℂ u) = starRingEnd ℂ (Gp u) := by
    have hB_symm : ∀ u ∈ B, starRingEnd ℂ u ∈ B := fun u hu ↦ by
      dsimp only [B] at hu ⊢
      have hc : starRingEnd ℂ (u₀ : ℂ) = (u₀ : ℂ) := Complex.conj_ofReal u₀
      rw [Metric.mem_ball, ← hc, Complex.dist_conj_conj]
      exact hu
    let G_refl : ℂ → ℂ := fun u ↦ starRingEnd ℂ (Gm (starRingEnd ℂ u))
    have hG_refl_ana : AnalyticOnNhd ℂ G_refl B :=
      analyticOnNhd_conj_refl_local hB_open hB_symm hGm_ana
    let w₀ : ℂ := (u₀ : ℂ) + ((r / 2 : ℝ) : ℂ) * Complex.I
    have hw₀_mem : w₀ ∈ B := by
      dsimp only [B, w₀]
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_of_nonneg (half_pos hr_pos).le]
      exact half_lt_self hr_pos
    have hw₀_im : 0 < w₀.im := by
      simp [w₀, half_pos hr_pos]
    have hnhd_open : IsOpen (B ∩ {u : ℂ | 0 < u.im}) :=
      hB_open.inter (isOpen_lt continuous_const Complex.continuous_im)
    have hev : G_refl =ᶠ[𝓝 w₀] Gp := by
      refine eventually_of_mem (hnhd_open.mem_nhds ⟨hw₀_mem, hw₀_im⟩) fun u hu ↦ ?_
      have hconj_im : (starRingEnd ℂ u).im < 0 := by simpa using hu.2
      dsimp only [G_refl]
      rw [hGm_eq _ (hB_symm u hu.1) hconj_im, gpCont_conj, Complex.conj_conj, hGp_eq u hu.1 hu.2]
    have heqOn : Set.EqOn G_refl Gp B :=
      hG_refl_ana.eqOn_of_preconnected_of_eventuallyEq hGp_ana
        (convex_ball (u₀ : ℂ) r).isPreconnected hw₀_mem hev
    intro u hu
    have h1 := congrArg (starRingEnd ℂ) (heqOn hu)
    simpa [G_refl] using h1
  have hjump : Gp (u₀ : ℂ) - Gm (u₀ : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (u₀ : ℂ)⁻¹ * (gpSpectralDensity s p u₀⁻¹ : ℂ) := by
    have hsub : Gp (u₀ : ℂ) - Gm (u₀ : ℂ) = 2 * J (u₀ : ℂ) := by
      dsimp only [Gp, Gm]; ring
    rw [hsub]
    dsimp only [J, F]
    have ht_mem : t₀ ∈ Set.Ioo a b := ⟨ha_lt_t₀, ht₀_lt⟩
    have hinv_eq : ((u₀ : ℂ))⁻¹ = (t₀ : ℂ) := by simp [t₀]
    rw [hinv_eq]
    have hΨt := hΨ_eq t₀ ht_mem
    have hF_t : (((b : ℂ) - (t₀ : ℂ)) ^ 2) * Ψ (t₀ : ℂ) = (gpSpectralDensity s p t₀ : ℂ) := by
      rw [hΨt]
      dsimp only [b]
      push_cast; rfl
    rw [hF_t]
    ring
  exact ⟨r, Gp, Gm, hr_pos, hGp_ana, hGm_ana, hGp_eq, hGm_eq, hconj_symm, hjump⟩

/-- Canonical upper lateral limit $\mathcal G_p(u + i0)$ along $u + i\varepsilon$ as
$\varepsilon \downarrow 0$. -/
noncomputable def gpUpperVal (s p : ℕ) (u : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ ↦ gpCont s p ((u : ℂ) + (ε : ℂ) * Complex.I)

theorem gpUpperVal_def (s p : ℕ) (u : ℝ) :
    gpUpperVal s p u =
      limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ ↦ gpCont s p ((u : ℂ) + (ε : ℂ) * Complex.I) := by rfl

/-- Canonical lower lateral limit $\mathcal G_p(u - i0)$ along $u - i\varepsilon$ as
$\varepsilon \downarrow 0$. -/
noncomputable def gpLowerVal (s p : ℕ) (u : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ ↦ gpCont s p ((u : ℂ) - (ε : ℂ) * Complex.I)

theorem gpLowerVal_def (s p : ℕ) (u : ℝ) :
    gpLowerVal s p u =
      limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ ↦ gpCont s p ((u : ℂ) - (ε : ℂ) * Complex.I) := by rfl

/-- Branch-cut jump $\mathrm{Disc}\,\mathcal G_p(u) := \mathcal G_p(u + i0) -
\mathcal G_p(u - i0)$. -/
noncomputable def gpDisc (s p : ℕ) (u : ℝ) : ℂ :=
  gpUpperVal s p u - gpLowerVal s p u

theorem gpDisc_def (s p : ℕ) (u : ℝ) :
    gpDisc s p u = gpUpperVal s p u - gpLowerVal s p u := by rfl

/-- Canonical upper lateral limit $\sigma_p^{\mathrm{cont}}(u + i0)$ of the continued Gram weight
along $u + i\varepsilon$ as $\varepsilon \downarrow 0$. -/
noncomputable def gramWeightUpperVal (s p : ℕ) (u : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ ↦ gramWeightCont s p ((u : ℂ) + (ε : ℂ) * Complex.I)

theorem gramWeightUpperVal_def (s p : ℕ) (u : ℝ) :
    gramWeightUpperVal s p u =
      limUnder (𝓝[>] (0 : ℝ))
        fun ε : ℝ ↦ gramWeightCont s p ((u : ℂ) + (ε : ℂ) * Complex.I) := by rfl

/-- Canonical lower lateral limit $\sigma_p^{\mathrm{cont}}(u - i0)$ of the continued Gram weight
along $u - i\varepsilon$ as $\varepsilon \downarrow 0$. -/
noncomputable def gramWeightLowerVal (s p : ℕ) (u : ℝ) : ℂ :=
  limUnder (𝓝[>] (0 : ℝ)) fun ε : ℝ ↦ gramWeightCont s p ((u : ℂ) - (ε : ℂ) * Complex.I)

theorem gramWeightLowerVal_def (s p : ℕ) (u : ℝ) :
    gramWeightLowerVal s p u =
      limUnder (𝓝[>] (0 : ℝ))
        fun ε : ℝ ↦ gramWeightCont s p ((u : ℂ) - (ε : ℂ) * Complex.I) := by rfl

/-- Branch-cut jump $\mathrm{Disc}\,\sigma_p^{\mathrm{cont}}(u) :=
\sigma_p^{\mathrm{cont}}(u + i0) - \sigma_p^{\mathrm{cont}}(u - i0)$. -/
noncomputable def gramWeightDisc (s p : ℕ) (u : ℝ) : ℂ :=
  gramWeightUpperVal s p u - gramWeightLowerVal s p u

theorem gramWeightDisc_def (s p : ℕ) (u : ℝ) :
    gramWeightDisc s p u = gramWeightUpperVal s p u - gramWeightLowerVal s p u := by rfl

private lemma tendsto_add_mul_I_upper (u₀ : ℝ) :
    Tendsto (fun ε : ℝ ↦ (u₀ : ℂ) + (ε : ℂ) * Complex.I) (𝓝[>] (0 : ℝ))
      (𝓝[{u : ℂ | 0 < u.im}] (u₀ : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun ε : ℝ ↦ (u₀ : ℂ) + (ε : ℂ) * Complex.I) 0 :=
      continuousAt_const.add (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have h0 : (u₀ : ℂ) + ((0 : ℝ) : ℂ) * Complex.I = (u₀ : ℂ) := by simp
    exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun ε hε ↦ by simpa using hε

private lemma tendsto_sub_mul_I_lower (u₀ : ℝ) :
    Tendsto (fun ε : ℝ ↦ (u₀ : ℂ) - (ε : ℂ) * Complex.I) (𝓝[>] (0 : ℝ))
      (𝓝[{u : ℂ | u.im < 0}] (u₀ : ℂ)) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have hc : ContinuousAt (fun ε : ℝ ↦ (u₀ : ℂ) - (ε : ℂ) * Complex.I) 0 :=
      continuousAt_const.sub (Complex.continuous_ofReal.continuousAt.mul continuousAt_const)
    have h0 : (u₀ : ℂ) - ((0 : ℝ) : ℂ) * Complex.I = (u₀ : ℂ) := by simp
    exact (h0 ▸ hc.tendsto).mono_left nhdsWithin_le_nhds
  · exact eventually_nhdsWithin_of_forall fun ε hε ↦ by simpa using hε

/-- **Existence and finiteness of lateral limits and derivatives across the cut
(`\label{lem:interior-cut-ordinary}`):** for `u₀ > ζ_c ^ 2`, `gpCont s p` (along with its first two
derivatives) and `gramWeightCont s p` converge from both the upper and lower half-planes to their
canonical lateral values. -/
theorem tendsto_lateral_cut_limits {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {u₀ : ℝ}
    (hu₀ : zetaC s ^ 2 < u₀) :
    Tendsto (gpCont s p) (𝓝[{u : ℂ | 0 < u.im}] (u₀ : ℂ)) (𝓝 (gpUpperVal s p u₀)) ∧
      Tendsto (gpCont s p) (𝓝[{u : ℂ | u.im < 0}] (u₀ : ℂ)) (𝓝 (gpLowerVal s p u₀)) ∧
      Tendsto (fun ε : ℝ ↦ gpCont s p ((u₀ : ℂ) + (ε : ℂ) * Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 (gpUpperVal s p u₀)) ∧
      Tendsto (fun ε : ℝ ↦ gpCont s p ((u₀ : ℂ) - (ε : ℂ) * Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 (gpLowerVal s p u₀)) ∧
      (∃ v₁p v₂p v₁m v₂m : ℂ,
        Tendsto (deriv (gpCont s p)) (𝓝[{u : ℂ | 0 < u.im}] (u₀ : ℂ)) (𝓝 v₁p) ∧
        Tendsto (iteratedDeriv 2 (gpCont s p)) (𝓝[{u : ℂ | 0 < u.im}] (u₀ : ℂ)) (𝓝 v₂p) ∧
        Tendsto (deriv (gpCont s p)) (𝓝[{u : ℂ | u.im < 0}] (u₀ : ℂ)) (𝓝 v₁m) ∧
        Tendsto (iteratedDeriv 2 (gpCont s p)) (𝓝[{u : ℂ | u.im < 0}] (u₀ : ℂ)) (𝓝 v₂m)) ∧
      Tendsto (gramWeightCont s p) (𝓝[{u : ℂ | 0 < u.im}] (u₀ : ℂ))
        (𝓝 (gramWeightUpperVal s p u₀)) ∧
      Tendsto (gramWeightCont s p) (𝓝[{u : ℂ | u.im < 0}] (u₀ : ℂ))
        (𝓝 (gramWeightLowerVal s p u₀)) ∧
      Tendsto (fun ε : ℝ ↦ gramWeightCont s p ((u₀ : ℂ) + (ε : ℂ) * Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 (gramWeightUpperVal s p u₀)) ∧
      Tendsto (fun ε : ℝ ↦ gramWeightCont s p ((u₀ : ℂ) - (ε : ℂ) * Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 (gramWeightLowerVal s p u₀)) ∧
      gpLowerVal s p u₀ = starRingEnd ℂ (gpUpperVal s p u₀) ∧
      gramWeightLowerVal s p u₀ = starRingEnd ℂ (gramWeightUpperVal s p u₀) ∧
      gpDisc s p u₀ =
        2 * (Real.pi : ℂ) * Complex.I * (u₀ : ℂ)⁻¹ * (gpSpectralDensity s p u₀⁻¹ : ℂ) := by
  obtain ⟨r, Gp, Gm, hr_pos, hGp_ana, hGm_ana, hGp_eq, hGm_eq, hconj, hjump⟩ :=
    lem_interior_cut_ordinary hs hp hu₀
  have hGp_nhd : Tendsto (gpCont s p) (𝓝[{u : ℂ | 0 < u.im}] (u₀ : ℂ)) (𝓝 (Gp (u₀ : ℂ))) := by
    have hev : gpCont s p =ᶠ[𝓝[{u : ℂ | 0 < u.im}] (u₀ : ℂ)] Gp :=
      eventually_nhdsWithin_iff.mpr (eventually_of_mem (Metric.ball_mem_nhds _ hr_pos)
        fun u hu him ↦ (hGp_eq u hu him).symm)
    exact ((hGp_ana (u₀ : ℂ) (Metric.mem_ball_self hr_pos)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' hev.symm
  have hGm_nhd : Tendsto (gpCont s p) (𝓝[{u : ℂ | u.im < 0}] (u₀ : ℂ)) (𝓝 (Gm (u₀ : ℂ))) := by
    have hev : gpCont s p =ᶠ[𝓝[{u : ℂ | u.im < 0}] (u₀ : ℂ)] Gm :=
      eventually_nhdsWithin_iff.mpr (eventually_of_mem (Metric.ball_mem_nhds _ hr_pos)
        fun u hu him ↦ (hGm_eq u hu him).symm)
    exact ((hGm_ana (u₀ : ℂ) (Metric.mem_ball_self hr_pos)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' hev.symm
  have hGp_ray := hGp_nhd.comp (tendsto_add_mul_I_upper u₀)
  have hGm_ray := hGm_nhd.comp (tendsto_sub_mul_I_lower u₀)
  have hup_eq : gpUpperVal s p u₀ = Gp (u₀ : ℂ) := by
    rw [gpUpperVal_def]
    exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨Gp (u₀ : ℂ), hGp_ray⟩) hGp_ray
  have hlo_eq : gpLowerVal s p u₀ = Gm (u₀ : ℂ) := by
    rw [gpLowerVal_def]
    exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨Gm (u₀ : ℂ), hGm_ray⟩) hGm_ray
  have hOpen_up : IsOpen (Metric.ball (u₀ : ℂ) r ∩ {u : ℂ | 0 < u.im}) :=
    Metric.isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hOpen_lo : IsOpen (Metric.ball (u₀ : ℂ) r ∩ {u : ℂ | u.im < 0}) :=
    Metric.isOpen_ball.inter (isOpen_lt Complex.continuous_im continuous_const)
  have hderiv_up : Tendsto (deriv (gpCont s p)) (𝓝[{u : ℂ | 0 < u.im}] (u₀ : ℂ))
      (𝓝 (deriv Gp (u₀ : ℂ))) := by
    have hev : deriv (gpCont s p) =ᶠ[𝓝[{u : ℂ | 0 < u.im}] (u₀ : ℂ)] deriv Gp := by
      refine eventually_nhdsWithin_iff.mpr (eventually_of_mem (Metric.ball_mem_nhds _ hr_pos)
        fun u hu him ↦ ?_)
      have hloc : gpCont s p =ᶠ[𝓝 u] Gp :=
        eventually_of_mem (hOpen_up.mem_nhds ⟨hu, him⟩) fun w hw ↦ (hGp_eq w hw.1 hw.2).symm
      exact hloc.deriv_eq
    exact ((hGp_ana (u₀ : ℂ) (Metric.mem_ball_self hr_pos)).deriv.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' hev.symm
  have hderiv2_up : Tendsto (iteratedDeriv 2 (gpCont s p)) (𝓝[{u : ℂ | 0 < u.im}] (u₀ : ℂ))
      (𝓝 (iteratedDeriv 2 Gp (u₀ : ℂ))) := by
    have hev : iteratedDeriv 2 (gpCont s p) =ᶠ[𝓝[{u : ℂ | 0 < u.im}] (u₀ : ℂ)]
        iteratedDeriv 2 Gp := by
      refine eventually_nhdsWithin_iff.mpr (eventually_of_mem (Metric.ball_mem_nhds _ hr_pos)
        fun u hu him ↦ ?_)
      have hloc : gpCont s p =ᶠ[𝓝 u] Gp :=
        eventually_of_mem (hOpen_up.mem_nhds ⟨hu, him⟩) fun w hw ↦ (hGp_eq w hw.1 hw.2).symm
      exact hloc.iteratedDeriv_eq 2
    have hcont2 : ContinuousAt (iteratedDeriv 2 Gp) (u₀ : ℂ) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hGp_ana.deriv.deriv (u₀ : ℂ) (Metric.mem_ball_self hr_pos)).continuousAt
    exact (hcont2.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
  have hderiv_lo : Tendsto (deriv (gpCont s p)) (𝓝[{u : ℂ | u.im < 0}] (u₀ : ℂ))
      (𝓝 (deriv Gm (u₀ : ℂ))) := by
    have hev : deriv (gpCont s p) =ᶠ[𝓝[{u : ℂ | u.im < 0}] (u₀ : ℂ)] deriv Gm := by
      refine eventually_nhdsWithin_iff.mpr (eventually_of_mem (Metric.ball_mem_nhds _ hr_pos)
        fun u hu him ↦ ?_)
      have hloc : gpCont s p =ᶠ[𝓝 u] Gm :=
        eventually_of_mem (hOpen_lo.mem_nhds ⟨hu, him⟩) fun w hw ↦ (hGm_eq w hw.1 hw.2).symm
      exact hloc.deriv_eq
    exact ((hGm_ana (u₀ : ℂ) (Metric.mem_ball_self hr_pos)).deriv.continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' hev.symm
  have hderiv2_lo : Tendsto (iteratedDeriv 2 (gpCont s p)) (𝓝[{u : ℂ | u.im < 0}] (u₀ : ℂ))
      (𝓝 (iteratedDeriv 2 Gm (u₀ : ℂ))) := by
    have hev : iteratedDeriv 2 (gpCont s p) =ᶠ[𝓝[{u : ℂ | u.im < 0}] (u₀ : ℂ)]
        iteratedDeriv 2 Gm := by
      refine eventually_nhdsWithin_iff.mpr (eventually_of_mem (Metric.ball_mem_nhds _ hr_pos)
        fun u hu him ↦ ?_)
      have hloc : gpCont s p =ᶠ[𝓝 u] Gm :=
        eventually_of_mem (hOpen_lo.mem_nhds ⟨hu, him⟩) fun w hw ↦ (hGm_eq w hw.1 hw.2).symm
      exact hloc.iteratedDeriv_eq 2
    have hcont2 : ContinuousAt (iteratedDeriv 2 Gm) (u₀ : ℂ) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hGm_ana.deriv.deriv (u₀ : ℂ) (Metric.mem_ball_self hr_pos)).continuousAt
    exact (hcont2.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm
  let Wp : ℂ → ℂ := fun u ↦ (1 / (p : ℂ)) * ((eulerOp s p)^[2] Gp u)
  let Wm : ℂ → ℂ := fun u ↦ (1 / (p : ℂ)) * ((eulerOp s p)^[2] Gm u)
  have hWp_ana : AnalyticOnNhd ℂ Wp (Metric.ball (u₀ : ℂ) r) := fun u hu ↦
    analyticAt_const.mul
      ((analyticOnNhd_eulerOp_local s p (analyticOnNhd_eulerOp_local s p hGp_ana)) u hu)
  have hWm_ana : AnalyticOnNhd ℂ Wm (Metric.ball (u₀ : ℂ) r) := fun u hu ↦
    analyticAt_const.mul
      ((analyticOnNhd_eulerOp_local s p (analyticOnNhd_eulerOp_local s p hGm_ana)) u hu)
  have hWp_nhd : Tendsto (gramWeightCont s p) (𝓝[{u : ℂ | 0 < u.im}] (u₀ : ℂ))
      (𝓝 (Wp (u₀ : ℂ))) := by
    have hev : gramWeightCont s p =ᶠ[𝓝[{u : ℂ | 0 < u.im}] (u₀ : ℂ)] Wp := by
      refine eventually_nhdsWithin_iff.mpr (eventually_of_mem (Metric.ball_mem_nhds _ hr_pos)
        fun u hu him ↦ ?_)
      have hloc : gpCont s p =ᶠ[𝓝 u] Gp :=
        eventually_of_mem (hOpen_up.mem_nhds ⟨hu, him⟩) fun w hw ↦ (hGp_eq w hw.1 hw.2).symm
      have hloc2 := eulerOp_congr_nhds s p (eulerOp_congr_nhds s p hloc)
      rw [gramWeightCont_def]
      exact congrArg ((1 / (p : ℂ)) * ·) hloc2.eq_of_nhds
    exact ((hWp_ana (u₀ : ℂ) (Metric.mem_ball_self hr_pos)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' hev.symm
  have hWm_nhd : Tendsto (gramWeightCont s p) (𝓝[{u : ℂ | u.im < 0}] (u₀ : ℂ))
      (𝓝 (Wm (u₀ : ℂ))) := by
    have hev : gramWeightCont s p =ᶠ[𝓝[{u : ℂ | u.im < 0}] (u₀ : ℂ)] Wm := by
      refine eventually_nhdsWithin_iff.mpr (eventually_of_mem (Metric.ball_mem_nhds _ hr_pos)
        fun u hu him ↦ ?_)
      have hloc : gpCont s p =ᶠ[𝓝 u] Gm :=
        eventually_of_mem (hOpen_lo.mem_nhds ⟨hu, him⟩) fun w hw ↦ (hGm_eq w hw.1 hw.2).symm
      have hloc2 := eulerOp_congr_nhds s p (eulerOp_congr_nhds s p hloc)
      rw [gramWeightCont_def]
      exact congrArg ((1 / (p : ℂ)) * ·) hloc2.eq_of_nhds
    exact ((hWm_ana (u₀ : ℂ) (Metric.mem_ball_self hr_pos)).continuousAt.tendsto.mono_left
      nhdsWithin_le_nhds).congr' hev.symm
  have hWp_ray := hWp_nhd.comp (tendsto_add_mul_I_upper u₀)
  have hWm_ray := hWm_nhd.comp (tendsto_sub_mul_I_lower u₀)
  have hWup_eq : gramWeightUpperVal s p u₀ = Wp (u₀ : ℂ) := by
    rw [gramWeightUpperVal_def]
    exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨Wp (u₀ : ℂ), hWp_ray⟩) hWp_ray
  have hWlo_eq : gramWeightLowerVal s p u₀ = Wm (u₀ : ℂ) := by
    rw [gramWeightLowerVal_def]
    exact tendsto_nhds_unique (tendsto_nhds_limUnder ⟨Wm (u₀ : ℂ), hWm_ray⟩) hWm_ray
  have hconj_gp : gpLowerVal s p u₀ = starRingEnd ℂ (gpUpperVal s p u₀) := by
    rw [hup_eq, hlo_eq]
    simpa using hconj (u₀ : ℂ) (Metric.mem_ball_self hr_pos)
  have hconj_gw : gramWeightLowerVal s p u₀ = starRingEnd ℂ (gramWeightUpperVal s p u₀) := by
    have hlim_conj : Tendsto (fun ε : ℝ ↦
        starRingEnd ℂ (gramWeightCont s p ((u₀ : ℂ) + (ε : ℂ) * Complex.I)))
        (𝓝[>] (0 : ℝ)) (𝓝 (starRingEnd ℂ (gramWeightUpperVal s p u₀))) :=
      (Complex.continuous_conj.tendsto _).comp (hWup_eq ▸ hWp_ray)
    have hsub_conj : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ),
        gramWeightCont s p ((u₀ : ℂ) - (ε : ℂ) * Complex.I) =
          starRingEnd ℂ (gramWeightCont s p ((u₀ : ℂ) + (ε : ℂ) * Complex.I)) := by
      filter_upwards [eventually_nhdsWithin_of_forall fun ε hε ↦ hε] with ε hε
      have hslit : (u₀ : ℂ) + (ε : ℂ) * Complex.I ∈ gpSlitPlane s :=
        mem_gpSlitPlane_iff.mpr (Or.inl (by simpa using hε.ne'))
      have hconj_pt : starRingEnd ℂ ((u₀ : ℂ) + (ε : ℂ) * Complex.I) =
          (u₀ : ℂ) - (ε : ℂ) * Complex.I := by
        simp [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, sub_eq_add_neg, mul_neg]
      rw [← hconj_pt, gramWeightCont_conj hs hp hslit]
    have hWm_ray' : Tendsto (fun ε : ℝ ↦ gramWeightCont s p ((u₀ : ℂ) - (ε : ℂ) * Complex.I))
        (𝓝[>] (0 : ℝ)) (𝓝 (starRingEnd ℂ (gramWeightUpperVal s p u₀))) :=
      hlim_conj.congr' (hsub_conj.mono fun _ h ↦ h.symm)
    exact tendsto_nhds_unique (hWlo_eq ▸ hWm_ray) hWm_ray'
  have hdisc_gp : gpDisc s p u₀ =
      2 * (Real.pi : ℂ) * Complex.I * (u₀ : ℂ)⁻¹ * (gpSpectralDensity s p u₀⁻¹ : ℂ) := by
    rw [gpDisc_def, hup_eq, hlo_eq, hjump]
  exact ⟨hup_eq ▸ hGp_nhd, hlo_eq ▸ hGm_nhd, hup_eq ▸ hGp_ray, hlo_eq ▸ hGm_ray,
    ⟨deriv Gp (u₀ : ℂ), iteratedDeriv 2 Gp (u₀ : ℂ), deriv Gm (u₀ : ℂ),
      iteratedDeriv 2 Gm (u₀ : ℂ), hderiv_up, hderiv2_up, hderiv_lo, hderiv2_lo⟩,
    hWup_eq ▸ hWp_nhd, hWlo_eq ▸ hWm_nhd, hWup_eq ▸ hWp_ray, hWlo_eq ▸ hWm_ray,
    hconj_gp, hconj_gw, hdisc_gp⟩

end InteriorCutAndLimits

/-! ### 4. Jump Formula (`\label{prop:stieltjes}`) and Stieltjes–Perron Inversion
(`\label{thm:spectral-density}`) -/

section JumpAndPerron

/-- Imaginary-part representation `gpDisc s p u₀ = 2 i Im(gpUpperVal s p u₀)` for `u₀ > ζ_c^2`. -/
theorem gpDisc_eq_two_mul_I_mul_im {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {u₀ : ℝ}
    (hu₀ : zetaC s ^ 2 < u₀) :
    gpDisc s p u₀ = 2 * Complex.I * ((gpUpperVal s p u₀).im : ℂ) := by
  have hconj := (tendsto_lateral_cut_limits hs hp hu₀).2.2.2.2.2.2.2.2.2.1
  rw [gpDisc_def, hconj]
  simpa [mul_comm, mul_assoc] using Complex.sub_conj (gpUpperVal s p u₀)

/-- Imaginary-part representation `gramWeightDisc s p u₀ = 2 i Im(gramWeightUpperVal s p u₀)`
for `u₀ > ζ_c^2`. -/
theorem gramWeightDisc_eq_two_mul_I_mul_im {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {u₀ : ℝ}
    (hu₀ : zetaC s ^ 2 < u₀) :
    gramWeightDisc s p u₀ = 2 * Complex.I * ((gramWeightUpperVal s p u₀).im : ℂ) := by
  have hconj := (tendsto_lateral_cut_limits hs hp hu₀).2.2.2.2.2.2.2.2.2.2.1
  rw [gramWeightDisc_def, hconj]
  simpa [mul_comm, mul_assoc] using Complex.sub_conj (gramWeightUpperVal s p u₀)

/-- **Jump identity at reciprocal spectral point `t⁻¹`** (`\eqref{eq:mu-jump}`):
for `2 ≤ s`, `1 ≤ p`, and `t ∈ (0, (ζ_c ^ 2)⁻¹)`,
`gpDisc s p t⁻¹ = 2 π i t gpSpectralDensity s p t`. -/
theorem gpDisc_inv_eq {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (zetaC s ^ 2)⁻¹) :
    gpDisc s p t⁻¹ = 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (gpSpectralDensity s p t : ℂ) := by
  have hu₀ : zetaC s ^ 2 < t⁻¹ := by
    rw [← inv_inv (zetaC s ^ 2)]; exact inv_strictAnti₀ ht.1 ht.2
  have hd := (tendsto_lateral_cut_limits hs hp hu₀).2.2.2.2.2.2.2.2.2.2.2
  simpa [inv_inv, Complex.ofReal_inv] using hd

/-- **Branch-cut jump density formula (`\label{prop:stieltjes}`, `\eqref{eq:mu-jump}`):**
for `2 ≤ s`, `1 ≤ p`, and `0 < t < (ζ_c ^ 2)⁻¹`,
`gpSpectralDensity s p t = (1 / (2 π i t)) Disc gpCont(1/t) = (1 / (π t)) Im gpUpperVal(1/t)`. -/
theorem gpSpectralDensity_eq_jump {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {t : ℝ}
    (ht : t ∈ Set.Ioo 0 (zetaC s ^ 2)⁻¹) :
    (gpSpectralDensity s p t : ℂ) =
        (1 / (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) * gpDisc s p t⁻¹ ∧
      gpSpectralDensity s p t = (1 / (Real.pi * t)) * (gpUpperVal s p t⁻¹).im := by
  have hu₀ : zetaC s ^ 2 < t⁻¹ := by
    rw [← inv_inv (zetaC s ^ 2)]; exact inv_strictAnti₀ ht.1 ht.2
  have hd := gpDisc_inv_eq hs hp ht
  have him := gpDisc_eq_two_mul_I_mul_im hs hp hu₀
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.1.ne'
  have h2C : (2 : ℂ) ≠ 0 := two_ne_zero
  have hden : 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) ≠ 0 := by
    simp [h2C, hpiC, Complex.I_ne_zero, htC]
  have hC : (gpSpectralDensity s p t : ℂ) =
      (1 / (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) * gpDisc s p t⁻¹ := by
    rw [hd]
    field_simp [hden]
  have hR : gpSpectralDensity s p t = (1 / (Real.pi * t)) * (gpUpperVal s p t⁻¹).im := by
    apply Complex.ofReal_injective
    rw [hC, him]
    push_cast
    field_simp [h2C, hpiC, Complex.I_ne_zero, htC]
  exact ⟨hC, hR⟩

/-- **Proposition (`\label{prop:stieltjes}`, Cauchy–Stieltjes representation for general `p ≥ 1`):**
there exists a finite real signed Borel measure `gpSignedMeasure s p` supported on `[0, ζ_c⁻²]`
with total mass `1` representing `gpCont s p` on `gpSlitPlane s`, absolutely continuous with density
`gpSpectralDensity s p` satisfying the branch-cut jump formula `\eqref{eq:mu-jump}` on
`(0, ζ_c⁻²)`. -/
theorem prop_stieltjes {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) :
    (∀ u ∈ gpSlitPlane s,
      gpCont s p u =
        (∫ t in Set.Icc 0 (zetaC s ^ 2)⁻¹, (1 - u * (t : ℂ))⁻¹
            ∂(gpSignedMeasure s p).toJordanDecomposition.posPart) -
          (∫ t in Set.Icc 0 (zetaC s ^ 2)⁻¹, (1 - u * (t : ℂ))⁻¹
            ∂(gpSignedMeasure s p).toJordanDecomposition.negPart)) ∧
      gpSignedMeasure s p (Set.Icc 0 (zetaC s ^ 2)⁻¹) = 1 ∧
      (∀ E : Set ℝ, MeasurableSet E → Disjoint E (Set.Icc 0 (zetaC s ^ 2)⁻¹) →
        gpSignedMeasure s p E = 0) ∧
      (∀ E : Set ℝ, MeasurableSet E →
        gpSignedMeasure s p E = ∫ t in E, gpSpectralDensity s p t) ∧
      (∀ t ∈ Set.Ioo 0 (zetaC s ^ 2)⁻¹,
        (gpSpectralDensity s p t : ℂ) =
          (1 / (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) * gpDisc s p t⁻¹) := by
  have hτ : (zetaC s ^ 2)⁻¹ = tauS s ^ 2 := (tauS_sq_eq_inv_zetaC_sq s).symm
  refine ⟨fun u hu ↦ gpCont_eq_signedMeasure_stieltjes hs hp hu,
    hτ ▸ gpSignedMeasure_Icc_eq_one hs hp,
    fun E hE hdisj ↦ gpSignedMeasure_of_disjoint_Icc hs hp hE (hτ ▸ hdisj),
    fun E hE ↦ gpSignedMeasure_apply hs hp hE,
    fun t ht ↦ (gpSpectralDensity_eq_jump hs hp ht).1⟩

/-- **Theorem (`\label{thm:spectral-density}`, Stieltjes–Perron inversion for `1 ≤ p ≤ s`):**
in the positive range `1 ≤ p ≤ s`, the representing measure `gpMeasure s p` is a probability measure
supported on `[0, ζ_c⁻²]` matching `gpSignedMeasure s p`, is absolutely continuous with respect to
Lebesgue measure (`≪ volume`) with density `gpSpectralDensity s p`, and satisfies the
Stieltjes–Perron formula `\eqref{eq:perron}` on `(0, ζ_c⁻²)`:
`\varrho_p(t) = (1 / (π t)) Im G_p(1/t + i0) = (1 / (2 π i t)) Disc G_p(1/t)`. -/
theorem thm_spectral_density {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    IsProbabilityMeasure (gpMeasure s p) ∧
      gpMeasure s p (Set.Icc 0 (zetaC s ^ 2)⁻¹)ᶜ = 0 ∧
      gpMeasure s p = volume.withDensity (fun t ↦ ENNReal.ofReal (gpSpectralDensity s p t)) ∧
      gpMeasure s p ≪ volume ∧
      (∀ n : ℕ, ∫ t : ℝ, t ^ n ∂(gpMeasure s p) = (raneyCoeff s (p : ℤ) n : ℝ) ^ 2) ∧
      (∀ t ∈ Set.Ioo 0 (zetaC s ^ 2)⁻¹,
        gpSpectralDensity s p t = (1 / (Real.pi * t)) * (gpUpperVal s p t⁻¹).im ∧
        (gpSpectralDensity s p t : ℂ) =
          (1 / (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) * gpDisc s p t⁻¹) := by
  have hτ : (zetaC s ^ 2)⁻¹ = tauS s ^ 2 := (tauS_sq_eq_inv_zetaC_sq s).symm
  have hprob := isProbabilityMeasure_gpMeasure hs hp1 hps
  refine ⟨hprob, ?_, gpMeasure_def s p, ?_, fun n ↦ ?_, fun t ht ↦ ?_⟩
  · simpa only [hτ, gpProbMeasure_toMeasure] using gpProbMeasure_compl_Icc_eq_zero hs hp1 hps
  · rw [gpMeasure_def]; exact withDensity_absolutelyContinuous _ _
  · simpa only [gpProbMeasure_toMeasure] using integral_pow_gpProbMeasure hs hp1 hps n
  · exact ⟨(gpSpectralDensity_eq_jump hs hp1 ht).2, (gpSpectralDensity_eq_jump hs hp1 ht).1⟩

end JumpAndPerron

end Papers.arxiv_2603_23424
