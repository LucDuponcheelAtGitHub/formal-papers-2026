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

public import Papers.arxiv_2603_23424.SlitContinuation
public import PaperLib.Analysis.Prestarlike.StieltjesClass

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.ProjIcc

/-!
# Cauchy–Stieltjes Representations and Representing Measure Uniqueness

Formalizes the Cauchy–Stieltjes integral identities `\eqref{eq:stieltjes-Gp}` in
`\label{prop:stieltjes}` and `\label{prop:mu-positive}`, `Complex.InUnitStieltjesClass`
membership in the positive range $1 \le p \le s$, and uniqueness of compactly supported Borel
representing measures from their Cauchy–Stieltjes transforms in Section `\ref{sec:regime-2}` of
`arXiv:2603.23424v2`.

## Main declarations

* `Papers.«arxiv-2603.23424».gpCont_eq_signedMeasure_stieltjes`
* `Papers.«arxiv-2603.23424».integrable_stieltjes_gpProbMeasure`
* `Papers.«arxiv-2603.23424».gpCont_eq_gpProbMeasure_stieltjes`
* `Papers.«arxiv-2603.23424».gpCont_eq_unitStieltjesTransform`
* `Papers.«arxiv-2603.23424».inUnitStieltjesClass_gpCont_scaled`
* `Papers.«arxiv-2603.23424».eq_of_stieltjes_eq_on_ball`

## Source correspondence

* Section `\ref{sec:regime-2}` (`sections/regime-ii.tex` of `arXiv:2603.23424v2`):
  `\label{prop:stieltjes}` (`\eqref{eq:stieltjes-Gp}`), `\label{prop:mu-positive}`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2603_23424

/-- **Cauchy–Stieltjes integral formula for general `p ≥ 1` (`\label{prop:stieltjes}`,
`\eqref{eq:stieltjes-Gp}`):** for every `u ∈ gpSlitPlane s`, `gpCont s p u` equals the
integral of `(1 - u t)⁻¹` on `[0, ζ_c⁻²]` against the Jordan decomposition of `gpSignedMeasure s p`.
-/
theorem gpCont_eq_signedMeasure_stieltjes {s p : ℕ} (hs : 2 ≤ s) (hp : 1 ≤ p) {u : ℂ}
    (hu : u ∈ gpSlitPlane s) :
    gpCont s p u =
      (∫ t in Set.Icc 0 (zetaC s ^ 2)⁻¹, (1 - u * (t : ℂ))⁻¹
          ∂(gpSignedMeasure s p).toJordanDecomposition.posPart) -
        (∫ t in Set.Icc 0 (zetaC s ^ 2)⁻¹, (1 - u * (t : ℂ))⁻¹
          ∂(gpSignedMeasure s p).toJordanDecomposition.negPart) := by
  obtain ⟨hpos_eq, hneg_eq⟩ := gpSignedMeasure_toJordanDecomposition_eq hs hp
  have hτ_eq : (zetaC s ^ 2)⁻¹ = tauS s ^ 2 := (tauS_sq_eq_inv_zetaC_sq s).symm
  rw [hτ_eq, hpos_eq, hneg_eq]
  have hmeas_pos : Measurable (fun t : ℝ ↦ ENNReal.ofReal (gpSpectralDensity s p t)) :=
    (measurable_gpSpectralDensity hs hp).ennreal_ofReal
  have hmeas_neg : Measurable (fun t : ℝ ↦ ENNReal.ofReal (-gpSpectralDensity s p t)) :=
    (measurable_gpSpectralDensity hs hp).neg.ennreal_ofReal
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul hmeas_pos
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Icc,
    setIntegral_withDensity_eq_setIntegral_toReal_smul hmeas_neg
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) _ measurableSet_Icc]
  have hu' : u ∈ cutSlitPlane (tauS s ^ 2)⁻¹ := by
    rwa [tauS_sq_eq_inv_zetaC_sq, inv_inv, ← gpSlitPlane_def]
  obtain ⟨m, hm_pos, hm_bd⟩ := exists_lower_bound_norm_one_sub (pow_pos (tauS_pos hs) 2) hu'
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ (1 - u * (t : ℂ))⁻¹) (Set.Icc 0 (tauS s ^ 2)) :=
    (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).continuousOn.inv₀
      fun t ht ↦ one_sub_mul_ne_zero_of_mem_cutSlitPlane hu' ht
  have hint_part : ∀ g : ℝ → ℝ, Measurable g → Integrable g →
      IntegrableOn (fun x : ℝ ↦ (ENNReal.ofReal (g x)).toReal • (1 - u * (x : ℂ))⁻¹)
        (Set.Icc 0 (tauS s ^ 2)) := fun g hg_meas hg ↦ by
    have hpiece : Measurable (Set.piecewise (Set.Icc 0 (tauS s ^ 2))
        (fun x : ℝ ↦ (1 - u * (x : ℂ))⁻¹) 0) :=
      hcont_inv.measurable_piecewise continuousOn_const measurableSet_Icc
    have haesm : AEStronglyMeasurable
        (fun x : ℝ ↦ (ENNReal.ofReal (g x)).toReal • (1 - u * (x : ℂ))⁻¹)
        (volume.restrict (Set.Icc 0 (tauS s ^ 2))) :=
      (((hg_meas.ennreal_ofReal).ennreal_toReal.aestronglyMeasurable.smul
        hpiece.aestronglyMeasurable).restrict).congr
        ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ by
          change (ENNReal.ofReal (g x)).toReal •
            (Set.Icc 0 (tauS s ^ 2)).piecewise (fun x ↦ (1 - u * (x : ℂ))⁻¹) 0 x = _
          rw [Set.piecewise_eq_of_mem _ _ _ hx])
    refine Integrable.mono' ((hg.norm.const_mul m⁻¹).integrableOn) haesm
      ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg ENNReal.toReal_nonneg, norm_inv]
    have hle_g : (ENNReal.ofReal (g x)).toReal ≤ ‖g x‖ := by
      rcases le_or_gt (g x) 0 with hle | hgt
      · simp [ENNReal.ofReal_of_nonpos hle]
      · rw [ENNReal.toReal_ofReal hgt.le, Real.norm_of_nonneg hgt.le]
    exact (mul_le_mul hle_g (inv_anti₀ hm_pos (hm_bd x hx)) (by positivity)
      (norm_nonneg _)).trans_eq (mul_comm _ _)
  have hint1 := hint_part (gpSpectralDensity s p)
    (measurable_gpSpectralDensity hs hp) (integrable_gpSpectralDensity hs hp)
  have hint2 := hint_part (fun x ↦ -gpSpectralDensity s p x)
    (measurable_gpSpectralDensity hs hp).neg (integrable_gpSpectralDensity hs hp).neg
  rw [← integral_sub hint1 hint2, gpCont_eq_setIntegral_Icc]
  refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
  have hdiff : ((ENNReal.ofReal (gpSpectralDensity s p t)).toReal : ℂ) -
      ((ENNReal.ofReal (-gpSpectralDensity s p t)).toReal : ℂ) =
      (gpSpectralDensity s p t : ℂ) := by
    rcases le_or_gt 0 (gpSpectralDensity s p t) with hnn | hneg
    · rw [ENNReal.toReal_ofReal hnn, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr hnn),
        ENNReal.toReal_zero, Complex.ofReal_zero, sub_zero]
    · rw [ENNReal.ofReal_of_nonpos hneg.le, ENNReal.toReal_zero, Complex.ofReal_zero, zero_sub,
        ENNReal.toReal_ofReal (neg_nonneg.mpr hneg.le), Complex.ofReal_neg, neg_neg]
  simp only [Complex.real_smul, ← sub_mul, hdiff, div_eq_mul_inv]

/-- Integrability of the Cauchy–Stieltjes kernel `(1 - u * t)⁻¹` against `gpProbMeasure` for
`u ∈ gpSlitPlane s` (`\label{prop:mu-positive}`). -/
theorem integrable_stieltjes_gpProbMeasure {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s)
    {u : ℂ} (hu : u ∈ gpSlitPlane s) :
    Integrable (fun t : ℝ ↦ (1 - u * (t : ℂ))⁻¹)
      ((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ) := by
  let μ : Measure ℝ := (gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ)
  have hu' : u ∈ cutSlitPlane (tauS s ^ 2)⁻¹ := by
    rwa [tauS_sq_eq_inv_zetaC_sq, inv_inv, ← gpSlitPlane_def]
  obtain ⟨m, hm_pos, hm_bd⟩ := exists_lower_bound_norm_one_sub (pow_pos (tauS_pos hs) 2) hu'
  have hcont_inv : ContinuousOn (fun t : ℝ ↦ (1 - u * (t : ℂ))⁻¹) (Set.Icc 0 (tauS s ^ 2)) :=
    (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal)).continuousOn.inv₀
      fun t ht ↦ one_sub_mul_ne_zero_of_mem_cutSlitPlane hu' ht
  have hpiece : Measurable (Set.piecewise (Set.Icc 0 (tauS s ^ 2))
      (fun x : ℝ ↦ (1 - u * (x : ℂ))⁻¹) 0) :=
    hcont_inv.measurable_piecewise continuousOn_const measurableSet_Icc
  have hae_mem : ∀ᵐ (t : ℝ) ∂μ, t ∈ Set.Icc 0 (tauS s ^ 2) :=
    ae_iff.mpr (by simpa [Set.compl_def, μ] using gpProbMeasure_compl_Icc_eq_zero hs hp1 hps)
  have haesm : AEStronglyMeasurable (fun t : ℝ ↦ (1 - u * (t : ℂ))⁻¹) μ :=
    hpiece.aestronglyMeasurable.congr
      (hae_mem.mono fun t ht ↦ Set.piecewise_eq_of_mem _ _ _ ht)
  exact (integrable_const m⁻¹).mono' haesm
    (hae_mem.mono fun t ht ↦ by rw [norm_inv]; exact inv_anti₀ hm_pos (hm_bd t ht))

/-- **Positive Cauchy–Stieltjes representation (`\label{prop:mu-positive}`):**
for `1 ≤ p ≤ s`, $\mathcal G_p(u) = \int_{\mathbb{R}} \frac{d\nu_p(t)}{1 - u t}$. -/
theorem gpCont_eq_gpProbMeasure_stieltjes {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s)
    (u : ℂ) :
    gpCont s p u =
      ∫ t : ℝ, (1 - u * (t : ℂ))⁻¹
        ∂((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ) := by
  rw [gpProbMeasure_toMeasure, gpMeasure_def,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_gpSpectralDensity hs hp1).ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
    gpCont_def]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (gpSpectralDensity_nonneg hs hp1 hps t),
    Complex.real_smul, div_eq_mul_inv]

/-- Canonical `Complex.unitStieltjesTransform` representation in the positive range `1 ≤ p ≤ s`:
$\mathcal G_p(u) = \int_{[0, 1]} (1 - (u/\zeta_c^2) y)^{-1}\,d\mu_p(y)$. -/
theorem gpCont_eq_unitStieltjesTransform {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s)
    {u : ℂ} (hu : u ∈ gpSlitPlane s) :
    gpCont s p u =
      Complex.unitStieltjesTransform (gpUnitMeasure s p hs hp1 hps)
        (u / ((zetaC s ^ 2 : ℝ) : ℂ)) := by
  let φ : ℝ → unitInterval := fun t ↦ Set.projIcc 0 1 zero_le_one (t * zetaC s ^ 2)
  have hφ_cont : Continuous φ := continuous_projIcc.comp (continuous_id.mul continuous_const)
  let z : ℂ := u / ((zetaC s ^ 2 : ℝ) : ℂ)
  have hz_mem : z ∈ {w : ℂ | w.im ≠ 0 ∨ w.re < 1} := by
    have hc_pos : 0 < zetaC s ^ 2 := pow_pos (zetaC_pos hs) 2
    change z.im ≠ 0 ∨ z.re < 1
    rcases mem_gpSlitPlane_iff.mp hu with him | hre
    · left
      dsimp [z]
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, zero_add]
      exact mul_ne_zero him (inv_ne_zero hc_pos.ne')
    · right
      dsimp [z]
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero, ← div_eq_mul_inv]
      exact (div_lt_one hc_pos).mpr hre
  have hcont_unit : Continuous (fun y : unitInterval ↦ (1 - z * ((y : ℝ) : ℂ))⁻¹) := by
    refine (continuous_const.sub (continuous_const.mul
      (Complex.continuous_ofReal.comp continuous_subtype_val))).inv₀ fun y ↦ ?_
    have hz_slit : z ∈ cutSlitPlane (1 : ℝ)⁻¹ := by
      rw [inv_one]; exact mem_cutSlitPlane_iff.mpr hz_mem
    exact one_sub_mul_ne_zero_of_mem_cutSlitPlane hz_slit y.2
  rw [Complex.unitStieltjesTransform_def, gpUnitMeasure_def,
    integral_map hφ_cont.aemeasurable hcont_unit.aestronglyMeasurable,
    gpCont_eq_gpProbMeasure_stieltjes hs hp1 hps u]
  have hae : ∀ᵐ (t : ℝ) ∂((gpProbMeasure s p hs hp1 hps : ProbabilityMeasure ℝ) : Measure ℝ),
      (1 - u * (t : ℂ))⁻¹ = (1 - z * (((φ t : unitInterval) : ℝ) : ℂ))⁻¹ := by
    rw [ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) (gpProbMeasure_compl_Icc_eq_zero hs hp1 hps)
    by_contra ht_mem
    simp only [Set.mem_compl_iff, not_not] at ht_mem
    have hprod_mem : t * zetaC s ^ 2 ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg ht_mem.1 (sq_nonneg _), ?_⟩
      have := mul_le_mul_of_nonneg_right ht_mem.2 (sq_nonneg (zetaC s))
      rwa [tauS_sq_eq_inv_zetaC_sq, inv_mul_cancel₀ (pow_ne_zero 2 (zetaC_ne_zero hs))] at this
    apply ht
    dsimp [φ, z]
    rw [Set.projIcc_of_mem zero_le_one hprod_mem, Complex.ofReal_mul]
    congr 1; congr 1
    have hc_ne : ((zetaC s ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (zetaC_ne_zero hs))
    field_simp [hc_ne]
  exact integral_congr_ae hae

/-- Rescaled $\mathcal G_p(\zeta_c^2 z)$ belongs to the canonical `Complex.InUnitStieltjesClass`
for `1 ≤ p ≤ s`. -/
theorem inUnitStieltjesClass_gpCont_scaled {s p : ℕ} (hs : 2 ≤ s) (hp1 : 1 ≤ p) (hps : p ≤ s) :
    Complex.InUnitStieltjesClass (fun z : ℂ ↦ gpCont s p (((zetaC s ^ 2 : ℝ) : ℂ) * z)) := by
  refine Complex.inUnitStieltjesClass_iff.mpr ⟨gpUnitMeasure s p hs hp1 hps,
    isProbabilityMeasure_gpUnitMeasure hs hp1 hps, fun z hz ↦ ?_⟩
  have hc_pos : 0 < zetaC s ^ 2 := pow_pos (zetaC_pos hs) 2
  have hc_ne : ((zetaC s ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  have hu_mem : ((zetaC s ^ 2 : ℝ) : ℂ) * z ∈ gpSlitPlane s := by
    rw [mem_gpSlitPlane_iff]
    rcases hz with him | hre
    · left
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      exact mul_ne_zero hc_pos.ne' him
    · right
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact (mul_lt_iff_lt_one_right hc_pos).mpr hre
  dsimp only
  rw [gpCont_eq_unitStieltjesTransform hs hp1 hps hu_mem, mul_div_cancel_left₀ z hc_ne]

/-- **Uniqueness of compactly supported representing measures (`\label{prop:mu-positive}`):**
if two finite Borel measures `μ, ν` supported on `[0, R]` (`R > 0`) have equal Cauchy–Stieltjes
transforms on `Metric.ball 0 R⁻¹`, then `μ = ν`. -/
theorem eq_of_stieltjes_eq_on_ball {R : ℝ} (hR : 0 < R) (μ ν : Measure ℝ)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ_supp : μ (Set.Icc 0 R)ᶜ = 0) (hν_supp : ν (Set.Icc 0 R)ᶜ = 0)
    (heq : ∀ u : ℂ, ‖u‖ < R⁻¹ →
      (∫ t : ℝ, (1 - u * (t : ℂ))⁻¹ ∂μ) = ∫ t : ℝ, (1 - u * (t : ℂ))⁻¹ ∂ν) :
    μ = ν := by
  have hae_of_supp : ∀ (σ : Measure ℝ), σ (Set.Icc 0 R)ᶜ = 0 → ∀ᵐ t : ℝ ∂σ, t ∈ Set.Icc 0 R :=
    fun σ hσ ↦ ae_iff.mpr (by simpa [Set.compl_def] using hσ)
  have hhasSum : ∀ (σ : Measure ℝ) [IsFiniteMeasure σ], σ (Set.Icc 0 R)ᶜ = 0 →
      ∀ u : ℂ, ‖u‖ < R⁻¹ →
        HasSum (fun n : ℕ ↦ ((∫ t : ℝ, t ^ n ∂σ : ℝ) : ℂ) * u ^ n)
          (∫ t : ℝ, (1 - u * (t : ℂ))⁻¹ ∂σ) := by
    intro σ _ hσ u hu
    let F : ℕ → ℝ → ℂ := fun n t ↦ ((t ^ n : ℝ) : ℂ) * u ^ n
    have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) σ := fun n ↦
      ((Complex.continuous_ofReal.comp (continuous_pow n)).mul
        continuous_const).aestronglyMeasurable
    let q : ℝ := ‖u‖ * R
    have hq_lt : q < 1 := (mul_lt_mul_of_pos_right hu hR).trans_eq (inv_mul_cancel₀ hR.ne')
    have hq_nn : 0 ≤ q := mul_nonneg (norm_nonneg u) hR.le
    have hae_mem := hae_of_supp σ hσ
    let bound : ℕ → ℝ → ℝ := fun n _ ↦ q ^ n
    have hF_le : ∀ n : ℕ, ∀ᵐ t : ℝ ∂σ, ‖F n t‖ ≤ bound n t := fun n ↦
      hae_mem.mono fun t ht ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ht.1 n), norm_pow,
          ← mul_pow, mul_comm]
        exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg u) ht.1)
          (mul_le_mul_of_nonneg_left ht.2 (norm_nonneg u)) n
    have hsum_bd : ∀ᵐ t : ℝ ∂σ, Summable fun n : ℕ ↦ bound n t :=
      ae_of_all _ fun _ ↦ summable_geometric_of_lt_one hq_nn hq_lt
    have hint_bd : Integrable (fun t : ℝ ↦ ∑' n : ℕ, bound n t) σ :=
      (integrable_const (1 - q)⁻¹).congr
        (ae_of_all _ fun _ ↦ (tsum_geometric_of_lt_one hq_nn hq_lt).symm)
    have hpt : ∀ᵐ t : ℝ ∂σ, HasSum (fun n : ℕ ↦ F n t) ((1 - u * (t : ℂ))⁻¹) :=
      hae_mem.mono fun t ht ↦ by
        have hut : ‖u * (t : ℂ)‖ < 1 := by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
          exact (mul_le_mul_of_nonneg_left ht.2 (norm_nonneg u)).trans_lt hq_lt
        exact (hasSum_geometric_of_norm_lt_one hut).congr_fun fun n ↦ by
          dsimp [F]; push_cast; rw [mul_pow, mul_comm]
    have hdom := hasSum_integral_of_dominated_convergence bound hF_meas hF_le hsum_bd hint_bd hpt
    exact hdom.congr_fun fun n ↦ by
      dsimp [F]
      rw [integral_mul_const]
      exact congrArg (· * u ^ n) integral_ofReal.symm
  let cμ : ℕ → ℂ := fun n ↦ ((∫ t : ℝ, t ^ n ∂μ : ℝ) : ℂ)
  let cν : ℕ → ℂ := fun n ↦ ((∫ t : ℝ, t ^ n ∂ν : ℝ) : ℂ)
  have hfp_eq : FormalMultilinearSeries.ofScalars ℂ cμ =
      FormalMultilinearSeries.ofScalars ℂ cν := by
    let pμ := FormalMultilinearSeries.ofScalars ℂ cμ
    let pν := FormalMultilinearSeries.ofScalars ℂ cν
    have hrad : ∀ (σ : Measure ℝ) [IsFiniteMeasure σ],
        σ (Set.Icc 0 R)ᶜ = 0 →
        ENNReal.ofReal R⁻¹ ≤
          (FormalMultilinearSeries.ofScalars ℂ
            fun n : ℕ ↦ ((∫ t : ℝ, t ^ n ∂σ : ℝ) : ℂ)).radius := by
      intro σ _ hσ
      refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
      have hr_lt : (r : ℝ) < R⁻¹ :=
        (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.coe_ne_top).mp hr
      refine FormalMultilinearSeries.le_radius_of_bound _ (σ.real Set.univ) fun n ↦ ?_
      rw [FormalMultilinearSeries.ofScalars_norm, Complex.norm_real]
      have hae_mem := hae_of_supp σ hσ
      have hint_pow : Integrable (fun t : ℝ ↦ ‖t ^ n‖) σ :=
        (integrable_const (R ^ n)).mono' ((continuous_pow n).norm.aestronglyMeasurable)
          (hae_mem.mono fun t ht ↦ by
            rw [norm_norm, Real.norm_of_nonneg (pow_nonneg ht.1 n)]
            exact pow_le_pow_left₀ ht.1 ht.2 n)
      have hbd : ‖∫ t : ℝ, t ^ n ∂σ‖ ≤ R ^ n * σ.real Set.univ :=
        (norm_integral_le_integral_norm _).trans
          ((integral_mono_ae hint_pow (integrable_const (R ^ n))
            (hae_mem.mono fun t ht ↦ by
              dsimp only
              rw [Real.norm_of_nonneg (pow_nonneg ht.1 n)]
              exact pow_le_pow_left₀ ht.1 ht.2 n)).trans_eq
            (by rw [integral_const, smul_eq_mul, mul_comm]))
      have hRr_le : R * (r : ℝ) ≤ 1 :=
        (mul_lt_mul_of_pos_left hr_lt hR).le.trans_eq (mul_inv_cancel₀ hR.ne')
      calc ‖∫ t : ℝ, t ^ n ∂σ‖ * (r : ℝ) ^ n
          ≤ R ^ n * σ.real Set.univ * (r : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right hbd (pow_nonneg r.coe_nonneg n)
        _ = σ.real Set.univ * (R * (r : ℝ)) ^ n := by rw [mul_pow]; ring
        _ ≤ σ.real Set.univ := mul_le_of_le_one_right ENNReal.toReal_nonneg
            (pow_le_one₀ (mul_nonneg hR.le r.coe_nonneg) hRr_le)
    have hfμ : HasFPowerSeriesOnBall (fun u : ℂ ↦ ∫ t : ℝ, (1 - u * (t : ℂ))⁻¹ ∂μ) pμ 0
        (ENNReal.ofReal R⁻¹) :=
      ⟨hrad μ hμ_supp, ENNReal.ofReal_pos.mpr (inv_pos.mpr hR), fun {u} hu ↦ by
        rw [zero_add]
        rw [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right] at hu
        exact (hhasSum μ hμ_supp u hu).congr_fun fun n ↦ by
          simp [pμ, cμ, smul_eq_mul, mul_comm]⟩
    have hfν : HasFPowerSeriesOnBall (fun u : ℂ ↦ ∫ t : ℝ, (1 - u * (t : ℂ))⁻¹ ∂ν) pν 0
        (ENNReal.ofReal R⁻¹) :=
      ⟨hrad ν hν_supp, ENNReal.ofReal_pos.mpr (inv_pos.mpr hR), fun {u} hu ↦ by
        rw [zero_add]
        rw [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right] at hu
        exact (hhasSum ν hν_supp u hu).congr_fun fun n ↦ by
          simp [pν, cν, smul_eq_mul, mul_comm]⟩
    have heq_on : Set.EqOn (fun u : ℂ ↦ ∫ t : ℝ, (1 - u * (t : ℂ))⁻¹ ∂μ)
        (fun u : ℂ ↦ ∫ t : ℝ, (1 - u * (t : ℂ))⁻¹ ∂ν)
        (Metric.eball (0 : ℂ) (ENNReal.ofReal R⁻¹)) := fun u hu ↦
      heq u (by simpa [Metric.eball_ofReal, Metric.mem_ball, dist_zero_right] using hu)
    exact ((hfμ.congr heq_on).hasFPowerSeriesAt).eq_formalMultilinearSeries hfν.hasFPowerSeriesAt
  have hmom : ∀ n : ℕ, (∫ t : ℝ, t ^ n ∂μ) = ∫ t : ℝ, t ^ n ∂ν := fun n ↦ by
    have h1 := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ ↦ p n fun _ ↦ (1 : ℂ)) hfp_eq
    simp only [FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one,
      cμ, cν] at h1
    exact Complex.ofReal_injective h1
  let φ : ℝ → unitInterval := fun t ↦ Set.projIcc 0 1 zero_le_one (t * R⁻¹)
  let ψ : unitInterval → ℝ := fun y ↦ (y : ℝ) * R
  have hφ_meas : Measurable φ :=
    (continuous_projIcc.comp (continuous_id.mul continuous_const)).measurable
  have hψ_meas : Measurable ψ := (continuous_subtype_val.mul continuous_const).measurable
  let a : ℕ → ℝ := fun n ↦ (∫ t : ℝ, t ^ n ∂μ) * (R⁻¹) ^ n
  have hrep : ∀ (σ : Measure ℝ) [IsFiniteMeasure σ], σ (Set.Icc 0 R)ᶜ = 0 →
      (∀ n : ℕ, ∫ t : ℝ, t ^ n ∂σ = ∫ t : ℝ, t ^ n ∂μ) →
      TauCeti.RepresentsHausdorffMoment (σ.map φ) a := by
    intro σ _ hσ hσ_mom
    have hfin : IsFiniteMeasure (σ.map φ) :=
      ⟨by rw [Measure.map_apply hφ_meas MeasurableSet.univ]; exact measure_lt_top σ _⟩
    refine TauCeti.representsHausdorffMoment_iff.mpr ⟨hfin, fun n ↦ ?_⟩
    change ∫ y : unitInterval, (y : ℝ) ^ n ∂(σ.map φ) = a n
    rw [integral_map hφ_meas.aemeasurable
      (f := fun y : unitInterval ↦ (y : ℝ) ^ n)
      (continuous_subtype_val.pow n).aestronglyMeasurable]
    have hae : ∀ᵐ (t : ℝ) ∂σ, ((φ t : unitInterval) : ℝ) ^ n = t ^ n * (R⁻¹) ^ n := by
      refine (hae_of_supp σ hσ).mono fun t ht ↦ ?_
      have hmem : t * R⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg ht.1 (inv_nonneg.mpr hR.le),
          (mul_le_mul_of_nonneg_right ht.2 (inv_nonneg.mpr hR.le)).trans_eq
            (mul_inv_cancel₀ hR.ne')⟩
      simp [φ, Set.projIcc_of_mem zero_le_one hmem, mul_pow]
    rw [integral_congr_ae hae, integral_mul_const, hσ_mom n]
  have hmap_eq : μ.map φ = ν.map φ :=
    (hrep μ hμ_supp fun _ ↦ rfl).unique (hrep ν hν_supp fun n ↦ (hmom n).symm)
  have hrecov : ∀ (σ : Measure ℝ), σ (Set.Icc 0 R)ᶜ = 0 → (σ.map φ).map ψ = σ := by
    intro σ hσ
    rw [Measure.map_map hψ_meas hφ_meas]
    have hae : ψ ∘ φ =ᵐ[σ] id := by
      refine (hae_of_supp σ hσ).mono fun t ht ↦ ?_
      have hmem : t * R⁻¹ ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨mul_nonneg ht.1 (inv_nonneg.mpr hR.le),
          (mul_le_mul_of_nonneg_right ht.2 (inv_nonneg.mpr hR.le)).trans_eq
            (mul_inv_cancel₀ hR.ne')⟩
      simp [Function.comp_apply, ψ, φ, Set.projIcc_of_mem zero_le_one hmem,
        inv_mul_cancel_right₀ hR.ne']
    rw [Measure.map_congr hae, Measure.map_id]
  calc μ = (μ.map φ).map ψ := (hrecov μ hμ_supp).symm
    _ = (ν.map φ).map ψ := by rw [hmap_eq]
    _ = ν := hrecov ν hν_supp

end Papers.arxiv_2603_23424
