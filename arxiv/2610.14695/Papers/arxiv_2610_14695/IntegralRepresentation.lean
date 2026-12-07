module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bücker, "The price of a weak shadow
   variable: inference under nonignorable missingness as relevance vanishes", arXiv:2610.14695
   (v3), https://arxiv.org/abs/2610.14695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Tilted
public import Papers.arxiv_2610_14695.TiltDecomposition

import PaperLib.Probability.Moments.Cumulant
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Integral Representation and Tail Dichotomy for the Tilt Functional

This module formalizes Section 3.3, Section 3.4 part 1
(Corollary 3.5), and Appendix C.1 (Appendix Corollary C.1, including
the `Uniform(0, 1)` example) of Michael Bücker's "The price of a weak shadow variable: inference
under nonignorable missingness as relevance vanishes" (`arXiv:2610.14695v3`) under standard Lean
axioms:

- **Tilt ratio, tilted variance, and bridge to `TiltDecomposition`**:
  `tiltRatio`, `tiltedVariance`, `log_tiltRatio_eq_cgf`, `tiltRatio_neg_piZeroWeightedLaw_one`,
  and `tiltedVariance_eq_iteratedDeriv_two_cgf`.
- **Integral representation** (Theorem 3.2, eq. (10)):
  `integral_rep_log_tiltRatio`.
- **Gaussian and variance-sandwich corollaries** (Corollary 3.3, Corollary 3.4):
  `tiltedVariance_gaussianReal`, `log_tiltRatio_gaussianReal`, and `log_tiltRatio_sandwich`.
- **Atom-at-the-supremum dichotomy and power-law tails** (Corollary 3.5,
  Appendix Corollary C.1): `essSup_ereal_eq_of_ae_le_of_atom`,
  `tendsto_log_tiltRatio_atTop_of_atom`, `tendsto_log_tiltRatio_atBot_of_atom`,
  `tendsto_mgf_powerLaw_tail`, and `log_tiltRatio_powerLaw_asymptotic`.
- **Binary and `Uniform(0, 1)` specializations** (Corollary 3.5, Appendix Corollary C.1):
  `hasDerivAt_log_tiltRatio_bernoulli`, `strictMonoOn_log_tiltRatio_bernoulli`,
  `log_tiltRatio_bernoulli_lt`, `log_tiltRatio_bernoulli_exp_rate`, `mgf_uniform01`,
  `log_tiltRatio_uniform01`, and `tendsto_log_tiltRatio_uniform01_sub`.
-/

public section

namespace Papers.arxiv_2610_14695

open Filter Function MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology ProbabilityTheory Interval

/-! ### Tilt ratio, tilted variance, and bridge to `TiltDecomposition` -/

section TiltRatioAndVariance

/-- Moment-generating tilt ratio $\Lambda(T) = E(e^{2TW}) / \{E(e^{TW})\}^2$. -/
@[expose] noncomputable def tiltRatio {Ω : Type*} [MeasurableSpace Ω] (W : Ω → ℝ) (Q : Measure Ω)
    (T : ℝ) : ℝ :=
  mgf W Q (2 * T) / (mgf W Q T) ^ 2

/-- Definitional expansion of `tiltRatio`. -/
theorem tiltRatio_def {Ω : Type*} [MeasurableSpace Ω] (W : Ω → ℝ) (Q : Measure Ω) :
    tiltRatio W Q = fun T ↦ mgf W Q (2 * T) / (mgf W Q T) ^ 2 := rfl

/-- Pointwise formula for `tiltRatio`. -/
@[simp, grind =]
theorem tiltRatio_apply {Ω : Type*} [MeasurableSpace Ω] (W : Ω → ℝ) (Q : Measure Ω) (T : ℝ) :
    tiltRatio W Q T = mgf W Q (2 * T) / (mgf W Q T) ^ 2 := rfl

/-- At `T = 0`, `tiltRatio` equals `1` on any probability space. -/
theorem tiltRatio_zero {Ω : Type*} [MeasurableSpace Ω] (W : Ω → ℝ) (Q : Measure Ω)
    [IsProbabilityMeasure Q] :
    tiltRatio W Q 0 = 1 := by
  simp [tiltRatio_apply]

/-- Negating the tilt parameter `T` negates the random variable `W`. -/
theorem tiltRatio_neg {Ω : Type*} [MeasurableSpace Ω] (W : Ω → ℝ) (Q : Measure Ω) (T : ℝ) :
    tiltRatio W Q (-T) = tiltRatio (-W) Q T := by
  simp only [tiltRatio_apply, mgf_neg, mul_neg]

/-- Congruence of `tiltRatio` under almost-everywhere equality of random variables. -/
theorem tiltRatio_congr_ae {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {W W' : Ω → ℝ}
    (hW : W =ᵐ[Q] W') (T : ℝ) :
    tiltRatio W Q T = tiltRatio W' Q T := by
  simp only [tiltRatio_apply, mgf_congr hW]

/-- `tiltRatio` is preserved by pushing forward along an `AEMeasurable` random variable. -/
theorem tiltRatio_id_map {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {W : Ω → ℝ}
    (hW : AEMeasurable W Q) (T : ℝ) :
    tiltRatio id (Q.map W) T = tiltRatio W Q T := by
  simp only [tiltRatio_apply, mgf_id_map hW]

/-- `tiltRatio` depends only on the law of `W`. -/
theorem tiltRatio_hasLaw {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {W : Ω → ℝ}
    {ν : Measure ℝ} (hW : HasLaw W ν Q) (T : ℝ) :
    tiltRatio W Q T = tiltRatio id ν T := by
  rw [← hW.map_eq, tiltRatio_id_map hW.aemeasurable]

/-- Positivity of `tiltRatio W Q T` when `T` and `2 * T` lie in `integrableExpSet W Q`. -/
theorem tiltRatio_pos {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [hQ : NeZero Q]
    {W : Ω → ℝ} {T : ℝ} (hT : T ∈ integrableExpSet W Q) (h2T : 2 * T ∈ integrableExpSet W Q) :
    0 < tiltRatio W Q T :=
  div_pos (mgf_pos' hQ.out h2T) (sq_pos_of_pos (mgf_pos' hQ.out hT))

/-- Expressing `Real.log (tiltRatio W Q T)` in terms of `cgf W Q`. -/
theorem log_tiltRatio_eq_cgf {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [hQ : NeZero Q]
    {W : Ω → ℝ} {T : ℝ} (hT : T ∈ integrableExpSet W Q) (h2T : 2 * T ∈ integrableExpSet W Q) :
    Real.log (tiltRatio W Q T) = cgf W Q (2 * T) - 2 * cgf W Q T := by
  have h1 : 0 < mgf W Q T := mgf_pos' hQ.out hT
  have h2 : 0 < mgf W Q (2 * T) := mgf_pos' hQ.out h2T
  rw [tiltRatio_apply, Real.log_div h2.ne' (pow_ne_zero 2 h1.ne'), Real.log_pow,
    cgf, cgf, Nat.cast_ofNat]

/-- Bridge between `tiltRatio` on the normalized $\pi_0$-weighted probability law
`piZeroWeightedLaw P π₀` and `tiltFunctional P π₀ w` from `TiltDecomposition`:
because `piZeroWeightedLaw P π₀` has density $\pi_0 / E(\pi_0)$, evaluating `tiltRatio (-w)` at
`T = 1` returns $E(\pi_0) \Lambda(\gamma) = 1 + \chi^2(Q_{-w} \,\|\, Q)$. -/
theorem tiltRatio_neg_piZeroWeightedLaw_one {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {π₀ w : Ω → ℝ} (hπ_meas : AEStronglyMeasurable π₀ P)
    (hπ_ov : propensityOverlap P π₀) (hmom : propensityMoments P π₀ w) :
    tiltRatio (fun ω ↦ -w ω) (piZeroWeightedLaw P π₀) 1 =
      (∫ ω, π₀ ω ∂P) * tiltFunctional P π₀ w := by
  have hp_pos := integral_pos_of_propensityOverlap hπ_meas hπ_ov
  have hA_pos := integral_mul_exp_neg_pos hπ_ov hmom
  have hm1 : mgf (fun ω ↦ -w ω) (piZeroWeightedLaw P π₀) 1 =
      (∫ ω, π₀ ω * exp (-w ω) ∂P) / ∫ ω, π₀ ω ∂P := by
    rw [mgf, integral_piZeroWeightedLaw hπ_meas hπ_ov]
    simp only [one_mul]
  have hm2 : mgf (fun ω ↦ -w ω) (piZeroWeightedLaw P π₀) (2 * 1) =
      (∫ ω, π₀ ω * exp (-2 * w ω) ∂P) / ∫ ω, π₀ ω ∂P := by
    rw [mgf, integral_piZeroWeightedLaw hπ_meas hπ_ov]
    congr 2; ext ω; ring_nf
  rw [tiltRatio_apply, hm1, hm2, tiltFunctional_apply]
  field_simp [hp_pos.ne', hA_pos.ne']

/-- Solving `tiltRatio_neg_piZeroWeightedLaw_one` for `tiltFunctional P π₀ w`. -/
theorem tiltFunctional_eq_div_tiltRatio_neg_piZeroWeightedLaw {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {π₀ w : Ω → ℝ}
    (hπ_meas : AEStronglyMeasurable π₀ P) (hπ_ov : propensityOverlap P π₀)
    (hmom : propensityMoments P π₀ w) :
    tiltFunctional P π₀ w =
      tiltRatio (fun ω ↦ -w ω) (piZeroWeightedLaw P π₀) 1 / ∫ ω, π₀ ω ∂P := by
  have hp_pos := integral_pos_of_propensityOverlap hπ_meas hπ_ov
  rw [tiltRatio_neg_piZeroWeightedLaw_one hπ_meas hπ_ov hmom, mul_div_cancel_left₀ _ hp_pos.ne']

/-- Under the unnormalized $\pi_0$-weighted measure
`P.withDensity (fun ω ↦ ENNReal.ofReal (π₀ ω))`, `tiltRatio (fun ω ↦ -w ω) _ 1` equals
`tiltFunctional P π₀ w` directly. -/
theorem tiltRatio_neg_withDensity_one_eq_tiltFunctional {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {π₀ w : Ω → ℝ}
    (hπ_meas : AEStronglyMeasurable π₀ P) (hπ_ov : propensityOverlap P π₀) :
    tiltRatio (fun ω ↦ -w ω) (P.withDensity (fun ω ↦ ENNReal.ofReal (π₀ ω))) 1 =
      tiltFunctional P π₀ w := by
  have hd_meas : AEMeasurable (fun ω ↦ ENNReal.ofReal (π₀ ω)) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable hπ_meas.aemeasurable
  have hd_lt : ∀ᵐ ω ∂P, ENNReal.ofReal (π₀ ω) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have htoReal : ∀ᵐ ω ∂P, (ENNReal.ofReal (π₀ ω)).toReal = π₀ ω :=
    hπ_ov.mono fun _ hω ↦ ENNReal.toReal_ofReal hω.1.le
  have hm1 : mgf (fun ω ↦ -w ω) (P.withDensity (fun ω ↦ ENNReal.ofReal (π₀ ω))) 1 =
      ∫ ω, π₀ ω * exp (-w ω) ∂P := by
    rw [mgf, integral_withDensity_eq_integral_toReal_smul₀ hd_meas hd_lt]
    refine integral_congr_ae (htoReal.mono fun ω hω ↦ ?_)
    simp only [smul_eq_mul, hω, one_mul]
  have hm2 : mgf (fun ω ↦ -w ω) (P.withDensity (fun ω ↦ ENNReal.ofReal (π₀ ω))) (2 * 1) =
      ∫ ω, π₀ ω * exp (-2 * w ω) ∂P := by
    rw [mgf, integral_withDensity_eq_integral_toReal_smul₀ hd_meas hd_lt]
    refine integral_congr_ae (htoReal.mono fun ω hω ↦ ?_)
    simp only [smul_eq_mul, hω]; ring_nf
  rw [tiltRatio_apply, hm1, hm2, tiltFunctional_apply]

/-- Tilted variance $\mathrm{var}_s(W) = \mathrm{Var}_{Q_s}(W)$, the variance of `W` under
the exponentially tilted measure `Q.tilted (fun ω ↦ s * W ω)`. -/
@[expose] noncomputable def tiltedVariance {Ω : Type*} [MeasurableSpace Ω] (W : Ω → ℝ)
    (Q : Measure Ω) (s : ℝ) : ℝ :=
  Var[W; Q.tilted (fun ω ↦ s * W ω)]

/-- Definitional expansion of `tiltedVariance`. -/
theorem tiltedVariance_def {Ω : Type*} [MeasurableSpace Ω] (W : Ω → ℝ) (Q : Measure Ω) :
    tiltedVariance W Q = fun s ↦ Var[W; Q.tilted (fun ω ↦ s * W ω)] := rfl

/-- Pointwise formula for `tiltedVariance`. -/
@[simp, grind =]
theorem tiltedVariance_apply {Ω : Type*} [MeasurableSpace Ω] (W : Ω → ℝ) (Q : Measure Ω)
    (s : ℝ) :
    tiltedVariance W Q s = Var[W; Q.tilted (fun ω ↦ s * W ω)] := rfl

/-- `tiltedVariance` is always nonnegative. -/
theorem tiltedVariance_nonneg {Ω : Type*} [MeasurableSpace Ω] (W : Ω → ℝ) (Q : Measure Ω)
    (s : ℝ) :
    0 ≤ tiltedVariance W Q s :=
  variance_nonneg W _

/-- At `s = 0` on a probability space, `tiltedVariance W Q 0 = Var[W; Q]`. -/
theorem tiltedVariance_zero {Ω : Type*} [MeasurableSpace Ω] (W : Ω → ℝ) (Q : Measure Ω)
    [IsProbabilityMeasure Q] :
    tiltedVariance W Q 0 = Var[W; Q] := by
  simp only [tiltedVariance_apply, zero_mul, tilted_const]

/-- On `interior (integrableExpSet W Q)`, `tiltedVariance W Q s = K''(s)`. -/
theorem tiltedVariance_eq_iteratedDeriv_two_cgf {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {W : Ω → ℝ} {s : ℝ} (hs : s ∈ interior (integrableExpSet W Q)) :
    tiltedVariance W Q s = iteratedDeriv 2 (cgf W Q) s :=
  variance_tilted_mul hs

/-- `tiltedVariance W Q` is continuous on `interior (integrableExpSet W Q)`. -/
theorem continuousOn_tiltedVariance {Ω : Type*} [MeasurableSpace Ω] (W : Ω → ℝ) (Q : Measure Ω) :
    ContinuousOn (tiltedVariance W Q) (interior (integrableExpSet W Q)) := by
  have hcont : ContinuousOn (iteratedDeriv 2 (cgf W Q)) (interior (integrableExpSet W Q)) := by
    rw [iteratedDeriv_eq_iterate]
    exact (analyticOnNhd_cgf.iterated_deriv 2).continuousOn
  refine hcont.congr fun s hs ↦ ?_
  exact tiltedVariance_eq_iteratedDeriv_two_cgf hs

end TiltRatioAndVariance

/-! ### Integral representation, Gaussian case, and variance sandwich -/

section IntegralRepresentation

/-- **Theorem (Integral representation)** (Theorem 3.2, eq. (10)):
if `[0, 2T]` lies in the interior of `integrableExpSet W Q`, then
$\log \Lambda(T) = \int_0^T (T - s)\{4 \mathrm{var}_{2s}(W) - 2 \mathrm{var}_s(W)\}\,ds$.
-/
theorem integral_rep_log_tiltRatio {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {W : Ω → ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hK : Set.Icc 0 (2 * T) ⊆ interior (integrableExpSet W Q)) :
    Real.log (tiltRatio W Q T) =
      ∫ s in (0 : ℝ)..T,
        (T - s) * (4 * tiltedVariance W Q (2 * s) - 2 * tiltedVariance W Q s) := by
  let f : ℝ → ℝ := fun t ↦ cgf W Q (2 * t) - 2 * cgf W Q t
  let f' : ℝ → ℝ := fun t ↦ 2 * deriv (cgf W Q) (2 * t) - 2 * deriv (cgf W Q) t
  let f'' : ℝ → ℝ := fun t ↦
    4 * iteratedDeriv 2 (cgf W Q) (2 * t) - 2 * iteratedDeriv 2 (cgf W Q) t
  have hmem_one : ∀ t ∈ [[(0 : ℝ), T]], t ∈ interior (integrableExpSet W Q) := fun t ht ↦ by
    rw [Set.uIcc_of_le hT] at ht
    exact hK ⟨ht.1, ht.2.trans (by linarith)⟩
  have hmem_two : ∀ t ∈ [[(0 : ℝ), T]], 2 * t ∈ interior (integrableExpSet W Q) := fun t ht ↦ by
    rw [Set.uIcc_of_le hT] at ht
    exact hK ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmul2 : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ 2 * x) 2 t := fun t ↦ by
    simpa only [mul_one] using (hasDerivAt_id' t).const_mul (2 : ℝ)
  have hf_deriv : ∀ t ∈ [[(0 : ℝ), T]], HasDerivAt f (f' t) t := fun t ht ↦ by
    have hd1 : HasDerivAt (cgf W Q) (deriv (cgf W Q) t) t :=
      (analyticAt_cgf (hmem_one t ht)).differentiableAt.hasDerivAt
    have hd2 : HasDerivAt (cgf W Q) (deriv (cgf W Q) (2 * t)) (2 * t) :=
      (analyticAt_cgf (hmem_two t ht)).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun x ↦ cgf W Q (2 * x)) (deriv (cgf W Q) (2 * t) * 2) t :=
      hd2.comp t (hmul2 t)
    have hsub := hcomp.sub (hd1.const_mul 2)
    convert hsub using 1; ring
  have hf'_deriv : ∀ t ∈ [[(0 : ℝ), T]], HasDerivAt f' (f'' t) t := fun t ht ↦ by
    have hdiff1 : DifferentiableAt ℝ (deriv (cgf W Q)) t := by
      rw [← iteratedDeriv_one]
      have h := (analyticOnNhd_cgf.iterated_deriv 1 t (hmem_one t ht)).differentiableAt
      rwa [← iteratedDeriv_eq_iterate] at h
    have hdiff2 : DifferentiableAt ℝ (deriv (cgf W Q)) (2 * t) := by
      rw [← iteratedDeriv_one]
      have h := (analyticOnNhd_cgf.iterated_deriv 1 (2 * t) (hmem_two t ht)).differentiableAt
      rwa [← iteratedDeriv_eq_iterate] at h
    have hd1 : HasDerivAt (deriv (cgf W Q)) (iteratedDeriv 2 (cgf W Q) t) t := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hdiff1.hasDerivAt
    have hd2 : HasDerivAt (deriv (cgf W Q)) (iteratedDeriv 2 (cgf W Q) (2 * t)) (2 * t) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact hdiff2.hasDerivAt
    have hcomp : HasDerivAt (fun x ↦ deriv (cgf W Q) (2 * x))
        (iteratedDeriv 2 (cgf W Q) (2 * t) * 2) t :=
      hd2.comp t (hmul2 t)
    have hsub := (hcomp.const_mul 2).sub (hd1.const_mul 2)
    convert hsub using 1; ring
  have hf'_cont : ContinuousOn f' [[(0 : ℝ), T]] :=
    fun t ht ↦ (hf'_deriv t ht).continuousAt.continuousWithinAt
  have hf''_cont : ContinuousOn f'' [[(0 : ℝ), T]] := by
    have hcont2 : ContinuousOn (iteratedDeriv 2 (cgf W Q)) (interior (integrableExpSet W Q)) := by
      rw [iteratedDeriv_eq_iterate]
      exact (analyticOnNhd_cgf.iterated_deriv 2).continuousOn
    have hc1 : ContinuousOn (fun t ↦ iteratedDeriv 2 (cgf W Q) t) [[(0 : ℝ), T]] :=
      hcont2.comp continuousOn_id fun t ht ↦ hmem_one t ht
    have hc2 : ContinuousOn (fun t ↦ iteratedDeriv 2 (cgf W Q) (2 * t)) [[(0 : ℝ), T]] :=
      hcont2.comp (continuous_const_mul 2).continuousOn fun t ht ↦ hmem_two t ht
    exact (continuousOn_const.mul hc2).sub (continuousOn_const.mul hc1)
  have hu_deriv : ∀ t ∈ [[(0 : ℝ), T]], HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := fun t _ ↦ by
    have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (0 - 1) t :=
      (hasDerivAt_const t T).sub (hasDerivAt_id' t)
    simpa only [zero_sub] using hsub
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu_deriv hf'_deriv
    intervalIntegrable_const hf''_cont.intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv hf'_cont.intervalIntegrable
  have hf0 : f 0 = 0 := by simp [f]
  have hf'0 : f' 0 = 0 := by simp [f']
  have hT_mem : T ∈ integrableExpSet W Q :=
    interior_subset (hK ⟨hT, by linarith⟩)
  have h2T_mem : 2 * T ∈ integrableExpSet W Q :=
    interior_subset (hK ⟨by linarith, le_rfl⟩)
  have hlog : Real.log (tiltRatio W Q T) = f T := log_tiltRatio_eq_cgf hT_mem h2T_mem
  have hcongr : ∫ s in (0 : ℝ)..T, (T - s) * f'' s =
      ∫ s in (0 : ℝ)..T,
        (T - s) * (4 * tiltedVariance W Q (2 * s) - 2 * tiltedVariance W Q s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [tiltedVariance_eq_iteratedDeriv_two_cgf (hmem_two s hs),
      tiltedVariance_eq_iteratedDeriv_two_cgf (hmem_one s hs)]
  rw [← hcongr, hibp]
  have hneg : ∫ x in (0 : ℝ)..T, (-1 : ℝ) * f' x = -∫ x in (0 : ℝ)..T, f' x := by
    simp only [neg_one_mul, intervalIntegral.integral_neg]
  rw [hneg, hftc, hf0, hf'0, sub_self, zero_mul, sub_zero, mul_zero, sub_zero, sub_neg_eq_add,
    zero_add, sub_zero, hlog]

/-- **Corollary (Gaussian case, tilted variance)** (Corollary 3.3):
if $W \sim \mathcal{N}(\mu, v)$, then $\mathrm{var}_s(W) = v$ for all $s \in \mathbb{R}$. -/
theorem tiltedVariance_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {W : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hW : HasLaw W (gaussianReal μ v) Q) (s : ℝ) :
    tiltedVariance W Q s = (v : ℝ) := by
  have hexp : integrableExpSet W Q = Set.univ := by
    ext t
    simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    have hcont : Continuous (fun x : ℝ ↦ exp (t * x)) :=
      Real.continuous_exp.comp (continuous_const_mul t)
    have hint : Integrable (fun x : ℝ ↦ exp (t * x)) (Q.map W) := by
      rw [hW.map_eq]; exact integrable_exp_mul_gaussianReal t
    exact (integrable_map_measure hcont.aestronglyMeasurable hW.aemeasurable).mp hint
  have hs_mem : s ∈ interior (integrableExpSet W Q) := by rw [hexp, interior_univ]; trivial
  have hcgf : cgf W Q = fun t ↦ μ * t + (v : ℝ) * t ^ 2 / 2 := by
    ext t; exact cgf_gaussianReal hW t
  have hd1 : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ μ * x + (v : ℝ) * x ^ 2 / 2)
      (μ + (v : ℝ) * t) t := fun t ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ μ * x) μ t := by
      simpa only [mul_one] using (hasDerivAt_id' t).const_mul μ
    have h2 : HasDerivAt (fun x : ℝ ↦ (v : ℝ) * x ^ 2 / 2) ((v : ℝ) * t) t := by
      have hp := ((hasDerivAt_pow 2 t).const_mul (v : ℝ)).div_const 2
      convert hp using 1; ring
    exact h1.fun_add h2
  have hderiv : deriv (cgf W Q) = fun t ↦ μ + (v : ℝ) * t := by
    ext t; rw [hcgf]; exact (hd1 t).deriv
  have hd2 : HasDerivAt (fun t : ℝ ↦ μ + (v : ℝ) * t) (v : ℝ) s := by
    have h2 : HasDerivAt (fun t : ℝ ↦ (v : ℝ) * t) (v : ℝ) s := by
      simpa only [mul_one] using (hasDerivAt_id' s).const_mul (v : ℝ)
    simpa only [zero_add] using (hasDerivAt_const s μ).fun_add h2
  rw [tiltedVariance_eq_iteratedDeriv_two_cgf hs_mem, iteratedDeriv_succ, iteratedDeriv_one,
    hderiv, hd2.deriv]

/-- **Corollary (Gaussian case, tilt ratio)** (Corollary 3.3):
if $W \sim \mathcal{N}(\mu, v)$, then $\log \Lambda(T) = v T^2$ for all $T \in \mathbb{R}$. -/
theorem log_tiltRatio_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {W : Ω → ℝ} {μ : ℝ} {v : ℝ≥0} (hW : HasLaw W (gaussianReal μ v) Q) (T : ℝ) :
    Real.log (tiltRatio W Q T) = (v : ℝ) * T ^ 2 := by
  have hm1 : mgf W Q T = exp (μ * T + (v : ℝ) * T ^ 2 / 2) := mgf_gaussianReal hW T
  have hm2 : mgf W Q (2 * T) = exp (μ * (2 * T) + (v : ℝ) * (2 * T) ^ 2 / 2) :=
    mgf_gaussianReal hW (2 * T)
  have hrat : tiltRatio W Q T = exp ((v : ℝ) * T ^ 2) := by
    rw [tiltRatio_apply, hm1, hm2, ← Real.exp_nat_mul, ← Real.exp_sub]
    congr 1; ring
  rw [hrat, Real.log_exp]

/-- **Corollary (Sandwich)** (Corollary 3.4):
if $v_- \le \mathrm{var}_s(W) \le v_+$ for all $s \in [0, 2T]$, then
$(2 v_- - v_+) T^2 \le \log \Lambda(T) \le (2 v_+ - v_-) T^2$. -/
theorem log_tiltRatio_sandwich {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {W : Ω → ℝ} {T v_lo v_hi : ℝ} (hT : 0 ≤ T)
    (hK : Set.Icc 0 (2 * T) ⊆ interior (integrableExpSet W Q))
    (hbdd : ∀ s ∈ Set.Icc 0 (2 * T), v_lo ≤ tiltedVariance W Q s ∧ tiltedVariance W Q s ≤ v_hi) :
    (2 * v_lo - v_hi) * T ^ 2 ≤ Real.log (tiltRatio W Q T) ∧
      Real.log (tiltRatio W Q T) ≤ (2 * v_hi - v_lo) * T ^ 2 := by
  rw [integral_rep_log_tiltRatio hT hK]
  let g : ℝ → ℝ := fun s ↦ (T - s) * (4 * tiltedVariance W Q (2 * s) - 2 * tiltedVariance W Q s)
  have hg_cont : ContinuousOn g (Set.Icc 0 T) := by
    have hc1 : ContinuousOn (tiltedVariance W Q) (Set.Icc 0 T) :=
      (continuousOn_tiltedVariance W Q).mono fun s hs ↦ hK ⟨hs.1, hs.2.trans (by linarith)⟩
    have hc2 : ContinuousOn (fun s ↦ tiltedVariance W Q (2 * s)) (Set.Icc 0 T) :=
      (continuousOn_tiltedVariance W Q).comp (continuous_const_mul 2).continuousOn fun s hs ↦
        hK ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact (continuousOn_const.sub continuousOn_id).mul
      ((continuousOn_const.mul hc2).sub (continuousOn_const.mul hc1))
  have hg_int : IntervalIntegrable g volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    exact hg_cont.integrableOn_Icc
  have hkern : ∫ s in (0 : ℝ)..T, (T - s) = T ^ 2 / 2 := by
    have hd : ∀ s ∈ [[(0 : ℝ), T]], HasDerivAt (fun x : ℝ ↦ -(T - x) ^ 2 / 2) (T - s) s :=
      fun s _ ↦ by
        have hs' : HasDerivAt (fun x : ℝ ↦ T - x) (-1) s := by
          simpa only [zero_sub] using (hasDerivAt_const s T).fun_sub (hasDerivAt_id' s)
        have hp : HasDerivAt (fun x : ℝ ↦ -(T - x) ^ 2 / 2)
            (-(2 * (T - s) ^ 1 * (-1)) / 2) s :=
          (((hs'.pow 2).neg).div_const 2)
        convert hp using 1; ring
    have hint : IntervalIntegrable (fun s : ℝ ↦ T - s) volume 0 T :=
      (continuous_const.sub continuous_id).intervalIntegrable 0 T
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
    ring
  have hlo_int : IntervalIntegrable (fun s ↦ (T - s) * (4 * v_lo - 2 * v_hi)) volume 0 T :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 T
  have hhi_int : IntervalIntegrable (fun s ↦ (T - s) * (4 * v_hi - 2 * v_lo)) volume 0 T :=
    ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 T
  have hlo : ∫ s in (0 : ℝ)..T, (T - s) * (4 * v_lo - 2 * v_hi) ≤ ∫ s in (0 : ℝ)..T, g s := by
    refine intervalIntegral.integral_mono_on hT hlo_int hg_int fun s hs ↦ ?_
    have h1 := hbdd s ⟨hs.1, hs.2.trans (by linarith)⟩
    have h2 := hbdd (2 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hTs : 0 ≤ T - s := sub_nonneg.mpr hs.2
    exact mul_le_mul_of_nonneg_left (by linarith) hTs
  have hhi : ∫ s in (0 : ℝ)..T, g s ≤ ∫ s in (0 : ℝ)..T, (T - s) * (4 * v_hi - 2 * v_lo) := by
    refine intervalIntegral.integral_mono_on hT hg_int hhi_int fun s hs ↦ ?_
    have h1 := hbdd s ⟨hs.1, hs.2.trans (by linarith)⟩
    have h2 := hbdd (2 * s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hTs : 0 ≤ T - s := sub_nonneg.mpr hs.2
    exact mul_le_mul_of_nonneg_left (by linarith) hTs
  rw [intervalIntegral.integral_mul_const, hkern] at hlo hhi
  exact ⟨by linarith, by linarith⟩

end IntegralRepresentation

/-! ### Atom at the essential supremum / infimum -/

section AtomDichotomy

/-- If $W \le M_W$ a.e. and $Q(W = M_W) > 0$, then the `EReal` essential supremum of $W$ is
$M_W$. -/
theorem essSup_ereal_eq_of_ae_le_of_atom {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {W : Ω → ℝ} {M_W : ℝ} (hW_le : ∀ᵐ ω ∂Q, W ω ≤ M_W)
    (hp : 0 < Q.real {ω | W ω = M_W}) :
    essSup (fun ω ↦ (W ω : EReal)) Q = (M_W : EReal) := by
  refine le_antisymm ?_ (le_of_not_gt fun hlt ↦ ?_)
  · exact essSup_le_of_ae_le (M_W : EReal) (hW_le.mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h)
  · have hae : ∀ᵐ ω ∂Q, (W ω : EReal) < (M_W : EReal) := ae_lt_of_essSup_lt hlt
    have hnull : Q {ω | W ω = M_W} = 0 := by
      refine measure_mono_null (fun ω (hω : W ω = M_W) ↦ ?_) (ae_iff.mp hae)
      simp [hω]
    have h0 : Q.real {ω | W ω = M_W} = 0 := by simp [measureReal_def, hnull]
    linarith

/-- Symmetric lower essential-infimum identification: if $m_W \le W$ a.e. and $Q(W = m_W) > 0$,
then the `EReal` essential infimum of $W$ is $m_W$. -/
theorem essInf_ereal_eq_of_ae_ge_of_atom {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {W : Ω → ℝ} {m_W : ℝ} (hW_ge : ∀ᵐ ω ∂Q, m_W ≤ W ω)
    (hp : 0 < Q.real {ω | W ω = m_W}) :
    essInf (fun ω ↦ (W ω : EReal)) Q = (m_W : EReal) := by
  refine le_antisymm (le_of_not_gt fun hlt ↦ ?_) ?_
  · have hae : ∀ᵐ ω ∂Q, (m_W : EReal) < (W ω : EReal) := ae_lt_of_lt_essInf hlt
    have hnull : Q {ω | W ω = m_W} = 0 := by
      refine measure_mono_null (fun ω (hω : W ω = m_W) ↦ ?_) (ae_iff.mp hae)
      simp [hω]
    have h0 : Q.real {ω | W ω = m_W} = 0 := by simp [measureReal_def, hnull]
    linarith
  · exact le_essInf_of_ae_le (m_W : EReal) (hW_ge.mono fun _ h ↦ EReal.coe_le_coe_iff.mpr h)

/-- Asymptotic MGF scaling at an upper atom: if $W \le M_W$ a.e., then
$e^{-t M_W} E[e^{t W}] \to Q(W = M_W)$ as $t \to \infty$. -/
theorem tendsto_exp_neg_mul_mgf_atTop_of_atom {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {W : Ω → ℝ} (hW : AEMeasurable W Q) {M_W : ℝ}
    (hW_le : ∀ᵐ ω ∂Q, W ω ≤ M_W) :
    Tendsto (fun t ↦ exp (-t * M_W) * mgf W Q t) atTop (𝓝 (Q.real {ω | W ω = M_W})) := by
  let W₀ : Ω → ℝ := hW.mk W
  have hW₀ : W =ᵐ[Q] W₀ := hW.ae_eq_mk
  let s₀ : Set Ω := {ω | W₀ ω = M_W}
  have hs₀ : MeasurableSet s₀ := hW.measurable_mk (measurableSet_singleton M_W)
  have hs_ae : {ω | W ω = M_W} =ᵐ[Q] s₀ := by
    filter_upwards [hW₀] with ω hω
    dsimp only [s₀, W₀]; rw [hω]; rfl
  have heq : (fun t ↦ exp (-t * M_W) * mgf W Q t) =
      fun t ↦ ∫ ω, exp (t * (W ω - M_W)) ∂Q := by
    ext t
    rw [mgf, ← integral_const_mul]
    congr 1 with ω
    rw [← Real.exp_add]
    congr 1; ring
  have htend : Tendsto (fun t ↦ ∫ ω, exp (t * (W ω - M_W)) ∂Q) atTop
      (𝓝 (∫ ω, s₀.indicator (fun _ ↦ (1 : ℝ)) ω ∂Q)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
      (integrable_const 1) ?_
    · refine Filter.Eventually.of_forall fun t ↦ ?_
      have hm : Measurable (fun x : ℝ ↦ exp (t * (x - M_W))) :=
        Real.continuous_exp.measurable.comp
          ((measurable_id'.sub_const M_W).const_mul t)
      exact (hm.comp_aemeasurable hW).aestronglyMeasurable
    · refine (eventually_ge_atTop (0 : ℝ)).mono fun t ht ↦ ?_
      filter_upwards [hW_le] with ω hω
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonneg_of_nonpos ht (sub_nonpos.mpr hω)
    · filter_upwards [hW₀, hW_le] with ω hω hle
      by_cases hmem : W₀ ω = M_W
      · have hωs : ω ∈ s₀ := hmem
        simp only [Set.indicator_of_mem hωs, hω, hmem, sub_self, mul_zero, Real.exp_zero,
          tendsto_const_nhds]
      · have hωs : ω ∉ s₀ := hmem
        have hlt : W ω - M_W < 0 := sub_neg.mpr (lt_of_le_of_ne hle (by rwa [hω]))
        simp only [Set.indicator_of_notMem hωs]
        exact Real.tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg hlt)
  have hint_ind : ∫ ω, s₀.indicator (fun _ ↦ (1 : ℝ)) ω ∂Q = Q.real {ω | W ω = M_W} := by
    have h1 : (fun _ : Ω ↦ (1 : ℝ)) = (1 : Ω → ℝ) := rfl
    rw [h1, integral_indicator_one hs₀, measureReal_congr hs_ae]
  rw [hint_ind] at htend
  rwa [heq]

/-- **Corollary (An atom at the essential supremum, upper tail)** (Corollary 3.5,
Appendix Corollary C.1): if $W \le M_W$ a.e. and $p := Q(W = M_W) > 0$, then
$\log \Lambda(T) \to -\log p$ as $T \to \infty$. -/
theorem tendsto_log_tiltRatio_atTop_of_atom {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {W : Ω → ℝ} (hW : AEMeasurable W Q) {M_W : ℝ}
    (hW_le : ∀ᵐ ω ∂Q, W ω ≤ M_W) (hp : 0 < Q.real {ω | W ω = M_W}) :
    Tendsto (fun T ↦ Real.log (tiltRatio W Q T)) atTop
      (𝓝 (-Real.log (Q.real {ω | W ω = M_W}))) := by
  let p := Q.real {ω | W ω = M_W}
  have ht1 : Tendsto (fun T ↦ exp (-T * M_W) * mgf W Q T) atTop (𝓝 p) :=
    tendsto_exp_neg_mul_mgf_atTop_of_atom hW hW_le
  have ht2 : Tendsto (fun T ↦ exp (-(2 * T) * M_W) * mgf W Q (2 * T)) atTop (𝓝 p) :=
    ht1.comp (tendsto_id.const_mul_atTop zero_lt_two)
  have hrat : (fun T ↦ tiltRatio W Q T) =
      fun T ↦ (exp (-(2 * T) * M_W) * mgf W Q (2 * T)) /
        (exp (-T * M_W) * mgf W Q T) ^ 2 := by
    ext T
    rw [tiltRatio_apply]
    have hexp : exp (-(2 * T) * M_W) = (exp (-T * M_W)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; simp only [Nat.cast_ofNat]; ring
    rw [hexp, mul_pow]
    have hpos : exp (-T * M_W) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.exp_pos _).ne'
    field_simp [hpos]
  have ht_rat : Tendsto (fun T ↦ tiltRatio W Q T) atTop (𝓝 p⁻¹) := by
    rw [hrat]
    have hdiv : Tendsto (fun T ↦ (exp (-(2 * T) * M_W) * mgf W Q (2 * T)) /
        (exp (-T * M_W) * mgf W Q T) ^ 2) atTop (𝓝 (p / p ^ 2)) :=
      ht2.div (ht1.pow 2) (pow_ne_zero 2 hp.ne')
    rwa [sq, div_mul_cancel_left₀ hp.ne'] at hdiv
  have hlog := (Real.continuousAt_log (inv_ne_zero hp.ne')).tendsto.comp ht_rat
  simpa only [Function.comp_def, Real.log_inv] using hlog

/-- Essential-supremum formulation of `tendsto_log_tiltRatio_atTop_of_atom`. -/
theorem tendsto_log_tiltRatio_atTop_of_essSup_atom {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {W : Ω → ℝ} (hW : AEMeasurable W Q) {M_W : ℝ}
    (hess : essSup (fun ω ↦ (W ω : EReal)) Q = (M_W : EReal))
    (hp : 0 < Q.real {ω | W ω = M_W}) :
    Tendsto (fun T ↦ Real.log (tiltRatio W Q T)) atTop
      (𝓝 (-Real.log (Q.real {ω | W ω = M_W}))) := by
  have hW_le : ∀ᵐ ω ∂Q, W ω ≤ M_W := by
    filter_upwards [ae_le_essSup (f := fun ω ↦ (W ω : EReal)) (μ := Q)] with ω hω
    rw [hess] at hω
    exact EReal.coe_le_coe_iff.mp hω
  exact tendsto_log_tiltRatio_atTop_of_atom hW hW_le hp

/-- **Corollary (An atom at the essential infimum, lower tail)** (Corollary 3.5,
Appendix Corollary C.1): if $m_W \le W$ a.e. and $p_- := Q(W = m_W) > 0$, then
$\log \Lambda(T) \to -\log p_-$ as $T \to -\infty$. -/
theorem tendsto_log_tiltRatio_atBot_of_atom {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {W : Ω → ℝ} (hW : AEMeasurable W Q) {m_W : ℝ}
    (hW_ge : ∀ᵐ ω ∂Q, m_W ≤ W ω) (hp : 0 < Q.real {ω | W ω = m_W}) :
    Tendsto (fun T ↦ Real.log (tiltRatio W Q T)) atBot
      (𝓝 (-Real.log (Q.real {ω | W ω = m_W}))) := by
  have hneg_le : ∀ᵐ ω ∂Q, (-W) ω ≤ -m_W := hW_ge.mono fun _ h ↦ neg_le_neg h
  have hset : {ω | (-W) ω = -m_W} = {ω | W ω = m_W} := by ext ω; simp
  have hp' : 0 < Q.real {ω | (-W) ω = -m_W} := by rwa [hset]
  have htop := tendsto_log_tiltRatio_atTop_of_atom hW.neg hneg_le hp'
  rw [hset] at htop
  have hcomp := htop.comp tendsto_neg_atBot_atTop
  refine hcomp.congr fun T ↦ ?_
  dsimp only [Function.comp_def]
  rw [← tiltRatio_neg, neg_neg]

/-- Essential-infimum formulation of `tendsto_log_tiltRatio_atBot_of_atom`. -/
theorem tendsto_log_tiltRatio_atBot_of_essInf_atom {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {W : Ω → ℝ} (hW : AEMeasurable W Q) {m_W : ℝ}
    (hess : essInf (fun ω ↦ (W ω : EReal)) Q = (m_W : EReal))
    (hp : 0 < Q.real {ω | W ω = m_W}) :
    Tendsto (fun T ↦ Real.log (tiltRatio W Q T)) atBot
      (𝓝 (-Real.log (Q.real {ω | W ω = m_W}))) := by
  have hW_ge : ∀ᵐ ω ∂Q, m_W ≤ W ω := by
    filter_upwards [ae_essInf_le (f := fun ω ↦ (W ω : EReal)) (μ := Q)] with ω hω
    rw [hess] at hω
    exact EReal.coe_le_coe_iff.mp hω
  exact tendsto_log_tiltRatio_atBot_of_atom hW hW_ge hp

end AtomDichotomy

/-! ### Power-law tail without an atom (Watson asymptotic) -/

section PowerLawTail

private lemma integrable_mul_exp_of_Ici_zero {f : ℝ → ℝ} {M_W t : ℝ} (ht : 0 ≤ t)
    (hf_int : Integrable f volume) (hf_zero : ∀ x ∈ Set.Ici M_W, f x = 0) :
    Integrable (fun x ↦ f x * exp (t * x)) volume := by
  have hmeas : AEStronglyMeasurable (fun x ↦ f x * exp (t * x)) volume :=
    hf_int.aestronglyMeasurable.mul
      (Real.continuous_exp.comp (continuous_const_mul t)).aestronglyMeasurable
  refine (hf_int.norm.const_mul (exp (t * M_W))).mono' hmeas (ae_of_all _ fun x ↦ ?_)
  by_cases hx : M_W ≤ x
  · simp [hf_zero x hx]
  · push Not at hx
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm (exp (t * M_W))]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx.le ht))
      (norm_nonneg _)

private lemma exp_neg_mul_mgf_eq_Ioi {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {W : Ω → ℝ} (hW : AEMeasurable W Q) {f : ℝ → ℝ} {M_W t : ℝ}
    (hmap : Q.map W = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_zero : ∀ x ∈ Set.Ici M_W, f x = 0)
    (hf_int : Integrable f volume) :
    exp (-t * M_W) * mgf W Q t = ∫ u in Set.Ioi (0 : ℝ), f (M_W - u) * exp (-t * u) := by
  have hd_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) volume :=
    ENNReal.measurable_ofReal.comp_aemeasurable hf_int.aestronglyMeasurable.aemeasurable
  have hd_lt : ∀ᵐ x ∂volume, ENNReal.ofReal (f x) < ∞ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  have hmgf : mgf W Q t = ∫ x, f x * exp (t * x) := by
    rw [← mgf_id_map hW, mgf, hmap, integral_withDensity_eq_integral_toReal_smul₀ hd_meas hd_lt]
    congr 1 with x
    rw [smul_eq_mul, ENNReal.toReal_ofReal (hf_nonneg x), id_eq]
  rw [hmgf, ← integral_const_mul]
  have hsub : ∫ x, exp (-t * M_W) * (f x * exp (t * x)) =
      ∫ u, f (M_W - u) * exp (-t * u) := by
    rw [← integral_sub_left_eq_self (fun u ↦ f (M_W - u) * exp (-t * u)) volume M_W]
    congr 1 with x
    rw [sub_sub_cancel, mul_left_comm, ← Real.exp_add]
    congr 2; ring
  rw [hsub]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu ↦ ?_).symm
  have hu' : u ≤ 0 := by simpa only [Set.mem_Ioi, not_lt] using hu
  have hM : M_W ≤ M_W - u := by linarith
  simp [hf_zero (M_W - u) hM]

private lemma integrable_comp_sub_mul_exp {f : ℝ → ℝ} {M_W t : ℝ} (ht : 0 ≤ t)
    (hf_zero : ∀ x ∈ Set.Ici M_W, f x = 0) (hf_int : Integrable f volume) :
    Integrable (fun u ↦ f (M_W - u) * exp (-t * u)) volume := by
  have hh_int : Integrable (fun u ↦ f (M_W - u)) volume := hf_int.comp_sub_left M_W
  have hmeas : AEStronglyMeasurable (fun u ↦ f (M_W - u) * exp (-t * u)) volume :=
    hh_int.aestronglyMeasurable.mul
      (Real.continuous_exp.comp (continuous_const_mul (-t))).aestronglyMeasurable
  refine hh_int.norm.mono' hmeas (ae_of_all _ fun u ↦ ?_)
  by_cases hu : 0 ≤ u
  · rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hu))
  · have hM : M_W ≤ M_W - u := by linarith
    simp [hf_zero (M_W - u) hM]

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {α t : ℝ} (hα : -1 < α) (ht : 1 ≤ t) :
    IntegrableOn (fun u : ℝ ↦ u ^ α * exp (-t * u)) (Set.Ioi 0) volume := by
  have hgam : IntegrableOn (fun u : ℝ ↦ exp (-u) * u ^ α) (Set.Ioi 0) volume := by
    simpa only [add_sub_cancel_right] using
      Real.GammaIntegral_convergent (by linarith : 0 < α + 1)
  have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ u ^ α * exp (-t * u))
      (volume.restrict (Set.Ioi 0)) :=
    (ContinuousOn.aestronglyMeasurable
      (fun u (hu : u ∈ Set.Ioi (0 : ℝ)) ↦
        ((continuousAt_id.rpow_const (Or.inl hu.ne')).mul
          (Real.continuous_exp.comp (continuous_const_mul (-t))).continuousAt).continuousWithinAt)
      measurableSet_Ioi)
  refine hgam.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  have hle : exp (-t * u) ≤ exp (-u) := Real.exp_le_exp.mpr (by nlinarith)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu.le α) (Real.exp_pos _).le), mul_comm]
  exact mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hu.le α)

/-- **Watson's lemma tail asymptotic for the MGF** (Appendix Corollary C.1):
if $W$ has density $f$ supported below $M_W$ with $f(x) / (M_W - x)^\alpha \to c > 0$ as
$x \uparrow M_W$ ($\alpha > -1$), then
$e^{-t M_W} E[e^{tW}] / \{c \Gamma(\alpha + 1) t^{-(\alpha + 1)}\} \to 1$ as $t \to \infty$. -/
theorem tendsto_mgf_powerLaw_tail {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {W : Ω → ℝ} (hW : AEMeasurable W Q) {f : ℝ → ℝ} {M_W α c : ℝ}
    (hα : -1 < α) (hc : 0 < c)
    (hmap : Q.map W = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_zero : ∀ x ∈ Set.Ici M_W, f x = 0)
    (hf_int : Integrable f volume)
    (htend : Tendsto (fun x ↦ f x / (M_W - x) ^ α) (𝓝[<] M_W) (𝓝 c)) :
    Tendsto (fun t ↦ exp (-t * M_W) * mgf W Q t /
      (c * Real.Gamma (α + 1) * t ^ (-(α + 1)))) atTop (𝓝 1) := by
  let h : ℝ → ℝ := fun u ↦ f (M_W - u)
  have hh_int : Integrable h volume := hf_int.comp_sub_left M_W
  have hh_tend : Tendsto (fun u ↦ h u / u ^ α) (𝓝[>] 0) (𝓝 c) := by
    have hmap_tend : Tendsto (fun u : ℝ ↦ M_W - u) (𝓝[>] 0) (𝓝[<] M_W) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun u (hu : 0 < u) ↦ sub_lt_self M_W hu⟩
      have hc0 : ContinuousWithinAt (fun u : ℝ ↦ M_W - u) (Set.Ioi 0) 0 :=
        (continuous_const.sub continuous_id).continuousWithinAt
      simpa only [sub_zero] using hc0.tendsto
    refine (htend.comp hmap_tend).congr' ?_
    filter_upwards [eventually_nhdsWithin_of_forall fun u (hu : 0 < u) ↦ hu] with u hu
    dsimp only [Function.comp_def, h]; rw [sub_sub_cancel]
  have hgam_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have heq_int : ∀ t : ℝ, exp (-t * M_W) * mgf W Q t =
      ∫ u in Set.Ioi (0 : ℝ), h u * exp (-t * u) :=
    fun t ↦ exp_neg_mul_mgf_eq_Ioi hW hmap hf_nonneg hf_zero hf_int
  rw [Metric.tendsto_atTop]
  intro η hη
  let ε : ℝ := min (c / 2) (c * η / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_lt : ε < c := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_le : ε / c ≤ η / 4 := by
    rw [div_le_iff₀ hc]
    exact (min_le_right _ _).trans (by linarith)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_bound⟩ := Metric.tendsto_nhdsWithin_nhds.mp hh_tend ε hε_pos
  let δ : ℝ := δ₀ / 2
  have hδ_pos : 0 < δ := half_pos hδ₀_pos
  have hband : ∀ u ∈ Set.Ioc 0 δ, (c - ε) * u ^ α ≤ h u ∧ h u ≤ (c + ε) * u ^ α := by
    intro u hu
    have hdist : dist u 0 < δ₀ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
      exact hu.2.trans_lt (half_lt_self hδ₀_pos)
    have hclose := hδ₀_bound hu.1 hdist
    rw [Real.dist_eq, abs_lt] at hclose
    have hpow_pos : 0 < u ^ α := Real.rpow_pos_of_pos hu.1 α
    have hc1 : c - ε < h u / u ^ α := by linarith [hclose.1]
    have hc2 : h u / u ^ α < c + ε := by linarith [hclose.2]
    exact ⟨((lt_div_iff₀ hpow_pos).mp hc1).le, ((div_lt_iff₀ hpow_pos).mp hc2).le⟩
  have hdec1 : Tendsto (fun t : ℝ ↦ (∫ u, h u) / (c * Real.Gamma (α + 1)) *
      (t ^ (α + 1) * exp (-δ * t))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (α + 1) δ hδ_pos).const_mul _
  have hdec2 : Tendsto (fun t : ℝ ↦ exp δ * (t ^ (α + 1) * exp (-δ * t))) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (α + 1) δ hδ_pos).const_mul (exp δ)
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hdec1) (η / 4) (by positivity)
  obtain ⟨T₂, hT₂⟩ := (Metric.tendsto_atTop.mp hdec2) (min (1 / 2) (η / 4))
    (lt_min (by positivity) (by positivity))
  refine ⟨max 1 (max T₁ T₂), fun t ht ↦ ?_⟩
  have ht1 : 1 ≤ t := le_trans (le_max_left _ _) ht
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht1
  have hD_pos : 0 < c * Real.Gamma (α + 1) * t ^ (-(α + 1)) := by positivity
  have hJ_full : ∫ u in Set.Ioi (0 : ℝ), u ^ α * exp (-t * u) =
      Real.Gamma (α + 1) * t ^ (-(α + 1)) := by
    have hgam := Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < α + 1) ht_pos
    simp only [add_sub_cancel_right] at hgam
    rw [show (fun u : ℝ ↦ u ^ α * exp (-t * u)) = fun u ↦ u ^ α * exp (-(t * u)) by
      ext u; rw [neg_mul], hgam, one_div, Real.inv_rpow ht_pos.le,
      Real.rpow_neg ht_pos.le, mul_comm]
  have hh_exp_int : Integrable (fun u ↦ h u * exp (-t * u)) volume :=
    integrable_comp_sub_mul_exp ht_pos.le hf_zero hf_int
  have hJ_int : IntegrableOn (fun u ↦ u ^ α * exp (-t * u)) (Set.Ioi 0) volume :=
    integrableOn_rpow_mul_exp_neg_mul_Ioi hα ht1
  have hsplit_h : ∫ u in Set.Ioi (0 : ℝ), h u * exp (-t * u) =
      (∫ u in Set.Ioc 0 δ, h u * exp (-t * u)) + ∫ u in Set.Ioi δ, h u * exp (-t * u) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hδ_pos.le]
    exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      hh_exp_int.integrableOn hh_exp_int.integrableOn
  have hsplit_J : ∫ u in Set.Ioi (0 : ℝ), u ^ α * exp (-t * u) =
      (∫ u in Set.Ioc 0 δ, u ^ α * exp (-t * u)) + ∫ u in Set.Ioi δ, u ^ α * exp (-t * u) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hδ_pos.le]
    exact setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hJ_int.mono_set Set.Ioc_subset_Ioi_self) (hJ_int.mono_set (Set.Ioi_subset_Ioi hδ_pos.le))
  have hI₁_lo : (c - ε) * ∫ u in Set.Ioc 0 δ, u ^ α * exp (-t * u) ≤
      ∫ u in Set.Ioc 0 δ, h u * exp (-t * u) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on ((hJ_int.mono_set Set.Ioc_subset_Ioi_self).const_mul _)
      hh_exp_int.integrableOn measurableSet_Ioc fun u hu ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hband u hu).1 (Real.exp_pos _).le
  have hI₁_hi : ∫ u in Set.Ioc 0 δ, h u * exp (-t * u) ≤
      (c + ε) * ∫ u in Set.Ioc 0 δ, u ^ α * exp (-t * u) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on hh_exp_int.integrableOn
      ((hJ_int.mono_set Set.Ioc_subset_Ioi_self).const_mul _) measurableSet_Ioc fun u hu ↦ ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hband u hu).2 (Real.exp_pos _).le
  have hI₂_nn : 0 ≤ ∫ u in Set.Ioi δ, h u * exp (-t * u) :=
    setIntegral_nonneg measurableSet_Ioi fun u _ ↦
      mul_nonneg (hf_nonneg _) (Real.exp_pos _).le
  have hI₂_hi : ∫ u in Set.Ioi δ, h u * exp (-t * u) ≤ exp (-t * δ) * ∫ u, h u := by
    have hmono1 : ∫ u in Set.Ioi δ, h u * exp (-t * u) ≤
        ∫ u in Set.Ioi δ, exp (-t * δ) * h u := by
      refine setIntegral_mono_on hh_exp_int.integrableOn (hh_int.integrableOn.const_mul _)
        measurableSet_Ioi fun u (hu : δ < u) ↦ ?_
      rw [mul_comm (exp (-t * δ))]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (hf_nonneg _)
    have hmono2 : ∫ u in Set.Ioi δ, h u ≤ ∫ u, h u :=
      setIntegral_le_integral hh_int (ae_of_all _ fun u ↦ hf_nonneg _)
    rw [integral_const_mul] at hmono1
    exact hmono1.trans (mul_le_mul_of_nonneg_left hmono2 (Real.exp_pos _).le)
  have hJ₁_nn : 0 ≤ ∫ u in Set.Ioc 0 δ, u ^ α * exp (-t * u) :=
    setIntegral_nonneg measurableSet_Ioc fun u hu ↦
      mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.exp_pos _).le
  have hJ₂_nn : 0 ≤ ∫ u in Set.Ioi δ, u ^ α * exp (-t * u) :=
    setIntegral_nonneg measurableSet_Ioi fun u (hu : δ < u) ↦
      mul_nonneg (Real.rpow_nonneg (hδ_pos.trans hu).le _) (Real.exp_pos _).le
  have hJ₂_hi : ∫ u in Set.Ioi δ, u ^ α * exp (-t * u) ≤
      exp (-(t - 1) * δ) * Real.Gamma (α + 1) := by
    have hgam_int : IntegrableOn (fun u : ℝ ↦ exp (-u) * u ^ α) (Set.Ioi 0) volume := by
      simpa only [add_sub_cancel_right] using
        Real.GammaIntegral_convergent (by linarith : 0 < α + 1)
    have hmono1 : ∫ u in Set.Ioi δ, u ^ α * exp (-t * u) ≤
        ∫ u in Set.Ioi δ, exp (-(t - 1) * δ) * (exp (-u) * u ^ α) := by
      refine setIntegral_mono_on (hJ_int.mono_set (Set.Ioi_subset_Ioi hδ_pos.le))
        ((hgam_int.mono_set (Set.Ioi_subset_Ioi hδ_pos.le)).const_mul _) measurableSet_Ioi
        fun u (hu : δ < u) ↦ ?_
      have hexp : exp (-t * u) ≤ exp (-(t - 1) * δ) * exp (-u) := by
        rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
      calc u ^ α * exp (-t * u)
          ≤ u ^ α * (exp (-(t - 1) * δ) * exp (-u)) :=
            mul_le_mul_of_nonneg_left hexp (Real.rpow_nonneg (hδ_pos.trans hu).le _)
        _ = exp (-(t - 1) * δ) * (exp (-u) * u ^ α) := by ring
    have hmono2 : ∫ u in Set.Ioi δ, exp (-u) * u ^ α ≤ ∫ u in Set.Ioi 0, exp (-u) * u ^ α :=
      setIntegral_mono_set hgam_int
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦
          mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hu.le _))
        (Eventually.of_forall (Set.Ioi_subset_Ioi hδ_pos.le))
    have hgam_eq : ∫ u in Set.Ioi (0 : ℝ), exp (-u) * u ^ α = Real.Gamma (α + 1) := by
      simpa only [add_sub_cancel_right] using
        (Real.Gamma_eq_integral (by linarith : 0 < α + 1)).symm
    rw [integral_const_mul] at hmono1
    rw [hgam_eq] at hmono2
    exact hmono1.trans (mul_le_mul_of_nonneg_left hmono2 (Real.exp_pos _).le)
  have hpow_eq : (t ^ (-(α + 1)))⁻¹ = t ^ (α + 1) := by
    rw [Real.rpow_neg ht_pos.le, inv_inv]
  have htail_I₂ : (∫ u in Set.Ioi δ, h u * exp (-t * u)) /
      (c * Real.Gamma (α + 1) * t ^ (-(α + 1))) < η / 4 := by
    have hd := hT₁ t (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) ht)
    have hh_int_nn : 0 ≤ ∫ u, h u := integral_nonneg fun u ↦ hf_nonneg _
    have hcoeff_nn : 0 ≤ (∫ u, h u) / (c * Real.Gamma (α + 1)) *
        (t ^ (α + 1) * exp (-δ * t)) := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hcoeff_nn] at hd
    have hle : (∫ u in Set.Ioi δ, h u * exp (-t * u)) /
        (c * Real.Gamma (α + 1) * t ^ (-(α + 1))) ≤
        (∫ u, h u) / (c * Real.Gamma (α + 1)) * (t ^ (α + 1) * exp (-δ * t)) := by
      calc (∫ u in Set.Ioi δ, h u * exp (-t * u)) / (c * Real.Gamma (α + 1) * t ^ (-(α + 1)))
          ≤ (exp (-t * δ) * ∫ u, h u) / (c * Real.Gamma (α + 1) * t ^ (-(α + 1))) :=
            div_le_div_of_nonneg_right hI₂_hi hD_pos.le
        _ = (∫ u, h u) / (c * Real.Gamma (α + 1)) * (t ^ (α + 1) * exp (-δ * t)) := by
            rw [div_eq_mul_inv, mul_inv, mul_inv, hpow_eq, neg_mul, mul_comm t δ]; ring
    exact lt_of_le_of_lt hle hd
  have htail_J₂ : (∫ u in Set.Ioi δ, u ^ α * exp (-t * u)) /
      (Real.Gamma (α + 1) * t ^ (-(α + 1))) < min (1 / 2) (η / 4) := by
    have hd := hT₂ t (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) ht)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hd
    have hJden_pos : 0 < Real.Gamma (α + 1) * t ^ (-(α + 1)) := by positivity
    have hle : (∫ u in Set.Ioi δ, u ^ α * exp (-t * u)) /
        (Real.Gamma (α + 1) * t ^ (-(α + 1))) ≤
        exp δ * (t ^ (α + 1) * exp (-δ * t)) := by
      calc (∫ u in Set.Ioi δ, u ^ α * exp (-t * u)) / (Real.Gamma (α + 1) * t ^ (-(α + 1)))
          ≤ (exp (-(t - 1) * δ) * Real.Gamma (α + 1)) /
              (Real.Gamma (α + 1) * t ^ (-(α + 1))) :=
            div_le_div_of_nonneg_right hJ₂_hi hJden_pos.le
        _ = exp δ * (t ^ (α + 1) * exp (-δ * t)) := by
            have hexp_split : exp (-(t - 1) * δ) = exp δ * exp (-δ * t) := by
              rw [← Real.exp_add]; congr 1; ring
            rw [hexp_split, div_eq_mul_inv, mul_inv, hpow_eq]
            have hg0 : Real.Gamma (α + 1) ≠ 0 := hgam_pos.ne'
            field_simp [hg0]
    exact lt_of_le_of_lt hle hd
  set I₁ := ∫ u in Set.Ioc 0 δ, h u * exp (-t * u)
  set I₂ := ∫ u in Set.Ioi δ, h u * exp (-t * u)
  set J₁ := ∫ u in Set.Ioc 0 δ, u ^ α * exp (-t * u)
  set J₂ := ∫ u in Set.Ioi δ, u ^ α * exp (-t * u)
  set D := c * Real.Gamma (α + 1) * t ^ (-(α + 1))
  have hJ_den : Real.Gamma (α + 1) * t ^ (-(α + 1)) = D / c := by
    dsimp only [D]; field_simp [hc.ne']
  have hJ12 : J₁ + J₂ = D / c := by rw [← hsplit_J, hJ_full, hJ_den]
  have hJ_rat_hi : J₁ / (D / c) ≤ 1 := by
    rw [div_le_one (div_pos hD_pos hc)]
    linarith [hJ₂_nn]
  have hJ_rat_lo : 1 - η / 4 < J₁ / (D / c) := by
    have h1 : J₁ / (D / c) = 1 - J₂ / (D / c) := by
      have hJ12_ne : J₁ + J₂ ≠ 0 := hJ12.symm ▸ (div_pos hD_pos hc).ne'
      rw [← hJ12]; field_simp [hJ12_ne]; ring
    have h2 : J₂ / (D / c) < η / 4 := by
      rw [← hJ_den]
      exact htail_J₂.trans_le (min_le_right _ _)
    linarith
  have hI₁_rat_hi : I₁ / D ≤ (1 + ε / c) * (J₁ / (D / c)) := by
    have hmul : (c + ε) * J₁ / D = (1 + ε / c) * (J₁ / (D / c)) := by
      field_simp [hc.ne', hD_pos.ne']
    rw [← hmul]
    exact div_le_div_of_nonneg_right hI₁_hi hD_pos.le
  have hI₁_rat_lo : (1 - ε / c) * (J₁ / (D / c)) ≤ I₁ / D := by
    have hmul : (c - ε) * J₁ / D = (1 - ε / c) * (J₁ / (D / c)) := by
      field_simp [hc.ne', hD_pos.ne']
    rw [← hmul]
    exact div_le_div_of_nonneg_right hI₁_lo hD_pos.le
  have hupper : (I₁ + I₂) / D < 1 + η := by
    have hI₁_ub : I₁ / D ≤ 1 + η / 4 := by
      have hpos : 0 ≤ 1 + ε / c := by positivity
      calc I₁ / D ≤ (1 + ε / c) * (J₁ / (D / c)) := hI₁_rat_hi
        _ ≤ (1 + ε / c) * 1 := mul_le_mul_of_nonneg_left hJ_rat_hi hpos
        _ ≤ 1 + η / 4 := by linarith
    rw [add_div]
    linarith
  have hlower : 1 - η < (I₁ + I₂) / D := by
    have hprod : 1 - ε / c - (1 - J₁ / (D / c)) ≤ (1 - ε / c) * (J₁ / (D / c)) := by
      have ha : 0 ≤ ε / c := div_nonneg hε_pos.le hc.le
      have hb : 0 ≤ 1 - J₁ / (D / c) := sub_nonneg.mpr hJ_rat_hi
      nlinarith
    have hI₂_nonneg : 0 ≤ I₂ / D := div_nonneg hI₂_nn hD_pos.le
    rw [add_div]
    linarith
  rw [heq_int t, hsplit_h, Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- **Logarithmic power-law asymptotic** (Corollary 3.5, Appendix Corollary C.1):
under the hypotheses of `tendsto_mgf_powerLaw_tail`,
$\log \Lambda(T) - (\alpha + 1)\log(T/2) \to -\log(c\,\Gamma(\alpha + 1))$ as $T \to \infty$. -/
theorem log_tiltRatio_powerLaw_asymptotic {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {W : Ω → ℝ} (hW : AEMeasurable W Q) {f : ℝ → ℝ} {M_W α c : ℝ}
    (hα : -1 < α) (hc : 0 < c)
    (hmap : Q.map W = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_zero : ∀ x ∈ Set.Ici M_W, f x = 0)
    (hf_int : Integrable f volume)
    (htend : Tendsto (fun x ↦ f x / (M_W - x) ^ α) (𝓝[<] M_W) (𝓝 c)) :
    Tendsto (fun T ↦ Real.log (tiltRatio W Q T) - (α + 1) * Real.log (T / 2)) atTop
      (𝓝 (-Real.log (c * Real.Gamma (α + 1)))) := by
  have hgam_pos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hmgf_pos : ∀ t : ℝ, 0 ≤ t → 0 < mgf W Q t := fun t ht ↦ by
    refine mgf_pos ?_
    have hint_map : Integrable (fun x : ℝ ↦ exp (t * x)) (Q.map W) := by
      have hd_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (f x)) volume :=
        ENNReal.measurable_ofReal.comp_aemeasurable hf_int.aestronglyMeasurable.aemeasurable
      have hd_lt : ∀ᵐ x ∂volume, ENNReal.ofReal (f x) < ∞ :=
        Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
      rw [hmap, integrable_withDensity_iff_integrable_smul₀' hd_meas hd_lt]
      refine (integrable_mul_exp_of_Ici_zero ht hf_int hf_zero).congr
        (ae_of_all _ fun x ↦ ?_)
      dsimp only
      rw [smul_eq_mul, ENNReal.toReal_ofReal (hf_nonneg x), mul_comm]
    have hcont : Continuous (fun x : ℝ ↦ exp (t * x)) :=
      Real.continuous_exp.comp (continuous_const_mul t)
    exact (integrable_map_measure hcont.aestronglyMeasurable hW).mp hint_map
  let g : ℝ → ℝ := fun t ↦
    exp (-t * M_W) * mgf W Q t / (c * Real.Gamma (α + 1) * t ^ (-(α + 1)))
  have hg1 : Tendsto g atTop (𝓝 1) :=
    tendsto_mgf_powerLaw_tail hW hα hc hmap hf_nonneg hf_zero hf_int htend
  have hg2 : Tendsto (fun T ↦ g (2 * T)) atTop (𝓝 1) :=
    hg1.comp (tendsto_id.const_mul_atTop zero_lt_two)
  have hgr : Tendsto (fun T ↦ g (2 * T) / (g T) ^ 2) atTop (𝓝 (1 / 1 ^ 2)) :=
    hg2.div (hg1.pow 2) (by norm_num)
  rw [one_pow, div_one] at hgr
  have hlog_gr : Tendsto (fun T ↦ Real.log (g (2 * T) / (g T) ^ 2)) atTop (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hgr
  rw [Real.log_one] at hlog_gr
  have hsub_tend : Tendsto (fun T ↦ -Real.log (c * Real.Gamma (α + 1)) +
      Real.log (g (2 * T) / (g T) ^ 2)) atTop (𝓝 (-Real.log (c * Real.Gamma (α + 1)) + 0)) :=
    tendsto_const_nhds.add hlog_gr
  rw [add_zero] at hsub_tend
  refine hsub_tend.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hT2_pos : 0 < 2 * T := by linarith
  have hD1_pos : 0 < c * Real.Gamma (α + 1) * T ^ (-(α + 1)) := by positivity
  have hD2_pos : 0 < c * Real.Gamma (α + 1) * (2 * T) ^ (-(α + 1)) := by positivity
  have hgT_pos : 0 < g T :=
    div_pos (mul_pos (Real.exp_pos _) (hmgf_pos T hT.le)) hD1_pos
  have hg2T_pos : 0 < g (2 * T) :=
    div_pos (mul_pos (Real.exp_pos _) (hmgf_pos (2 * T) hT2_pos.le)) hD2_pos
  have hpow_rat : (2 * T) ^ (-(α + 1)) / (T ^ (-(α + 1))) ^ 2 = (T / 2) ^ (α + 1) := by
    rw [Real.mul_rpow (by norm_num) hT.le, Real.rpow_neg (by norm_num),
      Real.rpow_neg hT.le, Real.div_rpow hT.le (by norm_num)]
    have h2p : (2 : ℝ) ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two _).ne'
    have hTp : T ^ (α + 1) ≠ 0 := (Real.rpow_pos_of_pos hT _).ne'
    field_simp [h2p, hTp]
  have hrat : tiltRatio W Q T =
      ((T / 2) ^ (α + 1) / (c * Real.Gamma (α + 1))) * (g (2 * T) / (g T) ^ 2) := by
    have hm1 : mgf W Q T =
        exp (T * M_W) * (c * Real.Gamma (α + 1) * T ^ (-(α + 1))) * g T := by
      dsimp only [g]
      field_simp [hD1_pos.ne']
      rw [mul_assoc (mgf W Q T), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hm2 : mgf W Q (2 * T) =
        exp (2 * T * M_W) * (c * Real.Gamma (α + 1) * (2 * T) ^ (-(α + 1))) * g (2 * T) := by
      dsimp only [g]
      field_simp [hD2_pos.ne']
      rw [mul_assoc (mgf W Q (2 * T)), ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hexp_sq : exp (2 * T * M_W) = (exp (T * M_W)) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; simp only [Nat.cast_ofNat]; ring
    rw [tiltRatio_apply, hm1, hm2, hexp_sq]
    have hexp0 : exp (T * M_W) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.exp_pos _).ne'
    have hc0 : c * Real.Gamma (α + 1) ≠ 0 := (mul_pos hc hgam_pos).ne'
    have hT0 : (T ^ (-(α + 1))) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (Real.rpow_pos_of_pos hT (-(α + 1))).ne'
    rw [← hpow_rat]
    field_simp [hexp0, hc0, hT0, hgT_pos.ne']
  have hcG_pos : 0 < c * Real.Gamma (α + 1) := mul_pos hc hgam_pos
  have hTd_pos : 0 < (T / 2) ^ (α + 1) := Real.rpow_pos_of_pos (half_pos hT) _
  rw [hrat, Real.log_mul (div_pos hTd_pos hcG_pos).ne'
      (div_pos hg2T_pos (sq_pos_of_pos hgT_pos)).ne',
    Real.log_div hTd_pos.ne' hcG_pos.ne', Real.log_rpow (half_pos hT)]
  ring

/-- The remainder $\log \Lambda(T) - (\alpha + 1)\log(T/2)$ is bounded ($O(1)$) as
$T \to \infty$ under `log_tiltRatio_powerLaw_asymptotic`. -/
theorem bounded_log_tiltRatio_powerLaw_sub {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {W : Ω → ℝ} (hW : AEMeasurable W Q) {f : ℝ → ℝ} {M_W α c : ℝ}
    (hα : -1 < α) (hc : 0 < c)
    (hmap : Q.map W = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_zero : ∀ x ∈ Set.Ici M_W, f x = 0)
    (hf_int : Integrable f volume)
    (htend : Tendsto (fun x ↦ f x / (M_W - x) ^ α) (𝓝[<] M_W) (𝓝 c)) :
    ∃ C : ℝ, ∀ᶠ T in atTop,
      |Real.log (tiltRatio W Q T) - (α + 1) * Real.log (T / 2)| ≤ C := by
  have hlim := log_tiltRatio_powerLaw_asymptotic hW hα hc hmap hf_nonneg hf_zero hf_int htend
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  refine ⟨|Real.log (c * Real.Gamma (α + 1))| + 1, (eventually_ge_atTop N).mono fun T hT ↦ ?_⟩
  have hdist := hN T hT
  rw [Real.dist_eq, sub_neg_eq_add] at hdist
  have habs := abs_sub_le (Real.log (tiltRatio W Q T) - (α + 1) * Real.log (T / 2))
    (-Real.log (c * Real.Gamma (α + 1))) 0
  simp only [sub_zero, abs_neg, sub_neg_eq_add] at habs
  linarith [habs, hdist]

/-- Divergence $\log \Lambda(T) \to \infty$ as $T \to \infty$ in the no-atom power-law tail
regime (Corollary 3.5, Appendix Corollary C.1). -/
theorem tendsto_log_tiltRatio_powerLaw_atTop {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {W : Ω → ℝ} (hW : AEMeasurable W Q) {f : ℝ → ℝ} {M_W α c : ℝ}
    (hα : -1 < α) (hc : 0 < c)
    (hmap : Q.map W = volume.withDensity (fun x ↦ ENNReal.ofReal (f x)))
    (hf_nonneg : ∀ x, 0 ≤ f x) (hf_zero : ∀ x ∈ Set.Ici M_W, f x = 0)
    (hf_int : Integrable f volume)
    (htend : Tendsto (fun x ↦ f x / (M_W - x) ^ α) (𝓝[<] M_W) (𝓝 c)) :
    Tendsto (fun T ↦ Real.log (tiltRatio W Q T)) atTop atTop := by
  have hlim := log_tiltRatio_powerLaw_asymptotic hW hα hc hmap hf_nonneg hf_zero hf_int htend
  have hlog : Tendsto (fun T : ℝ ↦ (α + 1) * Real.log (T / 2)) atTop atTop := by
    have hhalf : Tendsto (fun T : ℝ ↦ T / 2) atTop atTop :=
      tendsto_id.atTop_div_const zero_lt_two
    exact (Real.tendsto_log_atTop.comp hhalf).const_mul_atTop (by linarith : 0 < α + 1)
  have hsum := hlim.add_atTop hlog
  refine hsum.congr fun T ↦ ?_
  ring

end PowerLawTail

/-! ### Binary `{0, 1}` exponential rate and `Uniform(0, 1)` example -/

section BinaryAndUniform

/-- Tilted success probability $p_t = p e^t / (1 - p + p e^t)$ for a binary $\{0, 1\}$
random variable with $P(W = 1) = p$. -/
@[expose] noncomputable def bernoulliTiltedProb (p t : ℝ) : ℝ :=
  p * exp t / (1 - p + p * exp t)

/-- Definitional expansion of `bernoulliTiltedProb`. -/
theorem bernoulliTiltedProb_def (p : ℝ) :
    bernoulliTiltedProb p = fun t ↦ p * exp t / (1 - p + p * exp t) := rfl

/-- Pointwise formula for `bernoulliTiltedProb`. -/
@[simp, grind =]
theorem bernoulliTiltedProb_apply (p t : ℝ) :
    bernoulliTiltedProb p t = p * exp t / (1 - p + p * exp t) := rfl

/-- When `0 < p` and `p < 1`, `bernoulliTiltedProb p` is strictly increasing on `ℝ`. -/
theorem strictMono_bernoulliTiltedProb {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    StrictMono (bernoulliTiltedProb p) := by
  intro t₁ t₂ ht
  have hd1 : 0 < 1 - p + p * exp t₁ := by nlinarith [Real.exp_pos t₁]
  have hd2 : 0 < 1 - p + p * exp t₂ := by nlinarith [Real.exp_pos t₂]
  have hexp : exp t₁ < exp t₂ := Real.exp_lt_exp.mpr ht
  rw [bernoulliTiltedProb_apply, bernoulliTiltedProb_apply, div_lt_div_iff₀ hd1 hd2]
  have hmul := mul_lt_mul_of_pos_left hexp (mul_pos hp0 (sub_pos.mpr hp1))
  linarith

private lemma binary_indicator_ae {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {W : Ω → ℝ} (hW : AEMeasurable W Q) (hW_bin : ∀ᵐ ω ∂Q, W ω = 0 ∨ W ω = 1) :
    ∃ s₁ : Set Ω, MeasurableSet s₁ ∧ Q.real s₁ = Q.real {ω | W ω = 1} ∧
      ∀ t : ℝ, (fun ω ↦ exp (t * W ω)) =ᵐ[Q]
        fun ω ↦ 1 + (exp t - 1) * s₁.indicator (fun _ ↦ (1 : ℝ)) ω := by
  let W₀ : Ω → ℝ := hW.mk W
  have hW₀ : W =ᵐ[Q] W₀ := hW.ae_eq_mk
  let s₁ : Set Ω := {ω | W₀ ω = 1}
  have hs₁ : MeasurableSet s₁ := hW.measurable_mk (measurableSet_singleton 1)
  have hs_ae : {ω | W ω = 1} =ᵐ[Q] s₁ := by
    filter_upwards [hW₀] with ω hω
    dsimp only [s₁, W₀]; rw [hω]; rfl
  refine ⟨s₁, hs₁, (measureReal_congr hs_ae).symm, fun t ↦ ?_⟩
  filter_upwards [hW₀, hW_bin] with ω hω hbin
  rcases hbin with h0 | h1
  · have hnot : ω ∉ s₁ := by simp only [s₁, Set.mem_ofPred_eq, W₀, ← hω, h0]; norm_num
    simp [h0, hnot]
  · have hmem : ω ∈ s₁ := by simp only [s₁, Set.mem_ofPred_eq, W₀, ← hω, h1]
    simp [h1, hmem]

/-- Moment-generating function of a `{0, 1}`-valued random variable with `p = Q(W = 1)`. -/
theorem mgf_bernoulli {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {W : Ω → ℝ} (hW : AEMeasurable W Q) (hW_bin : ∀ᵐ ω ∂Q, W ω = 0 ∨ W ω = 1) (t : ℝ) :
    mgf W Q t = 1 - Q.real {ω | W ω = 1} + Q.real {ω | W ω = 1} * exp t := by
  obtain ⟨s₁, hs₁, hp_eq, hae⟩ := binary_indicator_ae hW hW_bin
  have hint_ind : Integrable (s₁.indicator (fun _ ↦ (1 : ℝ))) Q :=
    (integrable_indicator_iff hs₁).mpr integrableOn_const
  have hint : Integrable (fun ω ↦ 1 + (exp t - 1) * s₁.indicator (fun _ ↦ (1 : ℝ)) ω) Q :=
    (integrable_const 1).add (hint_ind.const_mul _)
  rw [mgf, integral_congr_ae (hae t),
    integral_add (integrable_const 1) (hint_ind.const_mul _),
    integral_const, probReal_univ, smul_eq_mul, mul_one, integral_const_mul]
  have hind : ∫ ω, s₁.indicator (fun _ ↦ (1 : ℝ)) ω ∂Q = Q.real {ω | W ω = 1} := by
    have h1 : (fun _ : Ω ↦ (1 : ℝ)) = (1 : Ω → ℝ) := rfl
    rw [h1, integral_indicator_one hs₁, hp_eq]
  rw [hind]
  ring

/-- Every `t : ℝ` belongs to `integrableExpSet W Q` for a `{0, 1}`-valued random variable. -/
theorem integrableExpSet_bernoulli {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {W : Ω → ℝ} (hW : AEMeasurable W Q)
    (hW_bin : ∀ᵐ ω ∂Q, W ω = 0 ∨ W ω = 1) :
    integrableExpSet W Q = Set.univ := by
  ext t
  simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
  obtain ⟨s₁, hs₁, _, hae⟩ := binary_indicator_ae hW hW_bin
  have hint_ind : Integrable (s₁.indicator (fun _ ↦ (1 : ℝ))) Q :=
    (integrable_indicator_iff hs₁).mpr integrableOn_const
  exact ((integrable_const 1).add (hint_ind.const_mul _)).congr (hae t).symm

private lemma cgf_bernoulli {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {W : Ω → ℝ} (hW : AEMeasurable W Q) (hW_bin : ∀ᵐ ω ∂Q, W ω = 0 ∨ W ω = 1) (t : ℝ) :
    cgf W Q t = Real.log (1 - Q.real {ω | W ω = 1} + Q.real {ω | W ω = 1} * exp t) := by
  rw [cgf, mgf_bernoulli hW hW_bin t]

private lemma hasDerivAt_cgf_bernoulli {p t : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (fun s ↦ Real.log (1 - p + p * exp s)) (bernoulliTiltedProb p t) t := by
  have hpos : 0 < 1 - p + p * exp t := by nlinarith [Real.exp_pos t]
  have hd_in : HasDerivAt (fun s ↦ 1 - p + p * exp s) (p * exp t) t := by
    have he : HasDerivAt (fun s ↦ p * exp s) (p * exp t) t :=
      (Real.hasDerivAt_exp t).const_mul p
    simpa only [zero_add] using (hasDerivAt_const t (1 - p)).fun_add he
  simpa only [bernoulliTiltedProb_apply] using hd_in.log hpos.ne'

/-- Derivative of $\log \Lambda(T)$ in the binary $\{0, 1\}$ case (Appendix Corollary C.1):
$(\log \Lambda)'(T) = 2 (p_{2T} - p_T)$ where $p_t = p e^t / (1 - p + p e^t)$. -/
theorem hasDerivAt_log_tiltRatio_bernoulli {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {W : Ω → ℝ} (hW : AEMeasurable W Q)
    (hW_bin : ∀ᵐ ω ∂Q, W ω = 0 ∨ W ω = 1)
    (hp0 : 0 < Q.real {ω | W ω = 1}) (hp1 : Q.real {ω | W ω = 1} < 1) (T : ℝ) :
    HasDerivAt (fun S ↦ Real.log (tiltRatio W Q S))
      (2 * (bernoulliTiltedProb (Q.real {ω | W ω = 1}) (2 * T) -
        bernoulliTiltedProb (Q.real {ω | W ω = 1}) T)) T := by
  set p := Q.real {ω | W ω = 1}
  have heq : (fun S ↦ Real.log (tiltRatio W Q S)) =
      fun S ↦ Real.log (1 - p + p * exp (2 * S)) - 2 * Real.log (1 - p + p * exp S) := by
    ext S
    have hexp := integrableExpSet_bernoulli hW hW_bin
    rw [log_tiltRatio_eq_cgf (by rw [hexp]; trivial) (by rw [hexp]; trivial),
      cgf_bernoulli hW hW_bin (2 * S), cgf_bernoulli hW hW_bin S]
  have hd1 : HasDerivAt (fun S ↦ Real.log (1 - p + p * exp S))
      (bernoulliTiltedProb p T) T := hasDerivAt_cgf_bernoulli hp0 hp1
  have hmul2 : HasDerivAt (fun S : ℝ ↦ 2 * S) 2 T := by
    simpa only [mul_one] using (hasDerivAt_id' T).const_mul (2 : ℝ)
  have hd2 : HasDerivAt (fun S ↦ Real.log (1 - p + p * exp (2 * S)))
      (bernoulliTiltedProb p (2 * T) * 2) T :=
    (hasDerivAt_cgf_bernoulli hp0 hp1).comp T hmul2
  rw [heq]
  have hsub := hd2.fun_sub (hd1.const_mul 2)
  convert hsub using 1; ring

/-- Strict monotonicity of $\log \Lambda(T)$ on $[0, \infty)$ in the binary $\{0, 1\}$ case
(Corollary 3.5, Appendix Corollary C.1). -/
theorem strictMonoOn_log_tiltRatio_bernoulli {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {W : Ω → ℝ} (hW : AEMeasurable W Q)
    (hW_bin : ∀ᵐ ω ∂Q, W ω = 0 ∨ W ω = 1)
    (hp0 : 0 < Q.real {ω | W ω = 1}) (hp1 : Q.real {ω | W ω = 1} < 1) :
    StrictMonoOn (fun T ↦ Real.log (tiltRatio W Q T)) (Set.Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · exact fun T _ ↦
      (hasDerivAt_log_tiltRatio_bernoulli hW hW_bin hp0 hp1 T).continuousAt.continuousWithinAt
  · intro T hT
    rw [interior_Ici, Set.mem_Ioi] at hT
    rw [(hasDerivAt_log_tiltRatio_bernoulli hW hW_bin hp0 hp1 T).deriv]
    have hlt : T < 2 * T := by linarith
    have hm := strictMono_bernoulliTiltedProb hp0 hp1 hlt
    linarith

/-- Strict antitonicity of $\log \Lambda(T)$ on $(-\infty, 0]$ in the binary $\{0, 1\}$ case. -/
theorem strictAntiOn_log_tiltRatio_bernoulli {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {W : Ω → ℝ} (hW : AEMeasurable W Q)
    (hW_bin : ∀ᵐ ω ∂Q, W ω = 0 ∨ W ω = 1)
    (hp0 : 0 < Q.real {ω | W ω = 1}) (hp1 : Q.real {ω | W ω = 1} < 1) :
    StrictAntiOn (fun T ↦ Real.log (tiltRatio W Q T)) (Set.Iic 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Iic 0) ?_ ?_
  · exact fun T _ ↦
      (hasDerivAt_log_tiltRatio_bernoulli hW hW_bin hp0 hp1 T).continuousAt.continuousWithinAt
  · intro T hT
    rw [interior_Iic, Set.mem_Iio] at hT
    rw [(hasDerivAt_log_tiltRatio_bernoulli hW hW_bin hp0 hp1 T).deriv]
    have hlt : 2 * T < T := by linarith
    have hm := strictMono_bernoulliTiltedProb hp0 hp1 hlt
    linarith

/-- In the binary $\{0, 1\}$ case with $0 < p < 1$, $\log \Lambda(T) < -\log p$ for all
$T \ge 0$, so the limit $-\log p$ is approached strictly from below (Appendix Corollary C.1). -/
theorem log_tiltRatio_bernoulli_lt {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {W : Ω → ℝ} (hW : AEMeasurable W Q)
    (hW_bin : ∀ᵐ ω ∂Q, W ω = 0 ∨ W ω = 1)
    (hp0 : 0 < Q.real {ω | W ω = 1}) (hp1 : Q.real {ω | W ω = 1} < 1)
    {T : ℝ} (hT : 0 ≤ T) :
    Real.log (tiltRatio W Q T) < -Real.log (Q.real {ω | W ω = 1}) := by
  set p := Q.real {ω | W ω = 1}
  have hexp := integrableExpSet_bernoulli hW hW_bin
  have hpos : 0 < tiltRatio W Q T := tiltRatio_pos (by rw [hexp]; trivial) (by rw [hexp]; trivial)
  have hden : 0 < 1 - p + p * exp T := by nlinarith [Real.exp_pos T]
  have hrat_lt : tiltRatio W Q T < p⁻¹ := by
    rw [tiltRatio_apply, mgf_bernoulli hW hW_bin (2 * T), mgf_bernoulli hW hW_bin T,
      inv_eq_one_div, lt_div_iff₀ hp0]
    rw [div_mul_eq_mul_div, div_lt_one (sq_pos_of_pos hden)]
    have hexp2 : exp (2 * T) = exp T ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1
    have he1 : 1 ≤ exp T := Real.one_le_exp hT
    rw [hexp2]
    have hdiff : (1 - p + p * exp T) ^ 2 - (1 - p + p * exp T ^ 2) * p =
        (1 - p) * (1 + 2 * p * (exp T - 1)) := by ring
    have hpos_diff : 0 < (1 - p) * (1 + 2 * p * (exp T - 1)) :=
      mul_pos (sub_pos.mpr hp1) (by nlinarith)
    change (1 - p + p * exp T ^ 2) * p < (1 - p + p * exp T) ^ 2
    linarith
  rw [← Real.log_inv]
  exact Real.log_lt_log hpos hrat_lt

/-- Exact exponential convergence rate in the binary $\{0, 1\}$ case (Corollary 3.5,
Appendix Corollary C.1):
$(\log \Lambda(T) - (-\log p)) / (-2 p^{-1}(1 - p) e^{-T}) \to 1$ as $T \to \infty$. -/
theorem log_tiltRatio_bernoulli_exp_rate {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {W : Ω → ℝ} (hW : AEMeasurable W Q)
    (hW_bin : ∀ᵐ ω ∂Q, W ω = 0 ∨ W ω = 1)
    (hp0 : 0 < Q.real {ω | W ω = 1}) (hp1 : Q.real {ω | W ω = 1} < 1) :
    Tendsto (fun T ↦ (Real.log (tiltRatio W Q T) - (-Real.log (Q.real {ω | W ω = 1}))) /
      (-2 * (Q.real {ω | W ω = 1})⁻¹ * (1 - Q.real {ω | W ω = 1}) * exp (-T))) atTop (𝓝 1) := by
  set p := Q.real {ω | W ω = 1}
  let c : ℝ := p⁻¹ * (1 - p)
  have hc_pos : 0 < c := mul_pos (inv_pos.mpr hp0) (sub_pos.mpr hp1)
  let g : ℝ → ℝ := fun t ↦ Real.log (1 + c * exp (-t))
  have hcgf_eq : ∀ t : ℝ, cgf W Q t = t + Real.log p + g t := fun t ↦ by
    rw [cgf_bernoulli hW hW_bin t]
    have hfac : 1 - p + p * exp t = (p * exp t) * (1 + c * exp (-t)) := by
      dsimp only [c]
      have hexp : exp t * exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      calc 1 - p + p * exp t
          = p * exp t + p * p⁻¹ * (1 - p) * (exp t * exp (-t)) := by
            rw [mul_inv_cancel₀ hp0.ne', hexp]; ring
        _ = (p * exp t) * (1 + p⁻¹ * (1 - p) * exp (-t)) := by ring
    have hpe_pos : 0 < p * exp t := mul_pos hp0 (Real.exp_pos t)
    have hic_pos : 0 < 1 + c * exp (-t) := by positivity
    rw [hfac, Real.log_mul hpe_pos.ne' hic_pos.ne', Real.log_mul hp0.ne' (Real.exp_pos t).ne',
      Real.log_exp]
    dsimp only [g]; ring
  have hslope : Tendsto (fun u : ℝ ↦ Real.log (1 + u) / u) (𝓝[>] 0) (𝓝 1) := by
    have hd : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) 1 0 := by
      have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 0 := by
        simpa only [zero_add] using (hasDerivAt_const (0 : ℝ) 1).fun_add (hasDerivAt_id' 0)
      simpa only [add_zero, div_one] using h1.log (by norm_num)
    simpa only [zero_add, add_zero, Real.log_one, sub_zero, smul_eq_mul, inv_mul_eq_div] using
      hd.tendsto_slope_zero_right
  have hu1 : Tendsto (fun T : ℝ ↦ c * exp (-T)) atTop (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun T ↦ mul_pos hc_pos (Real.exp_pos (-T))⟩
    simpa only [mul_zero, Function.comp_def] using
      (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul c
  have hu2 : Tendsto (fun T : ℝ ↦ c * exp (-(2 * T))) atTop (𝓝[>] 0) :=
    hu1.comp (tendsto_id.const_mul_atTop zero_lt_two)
  have hq1 : Tendsto (fun T ↦ g T / (c * exp (-T))) atTop (𝓝 1) := hslope.comp hu1
  have hq2 : Tendsto (fun T ↦ g (2 * T) / (c * exp (-(2 * T)))) atTop (𝓝 1) := hslope.comp hu2
  have hexp0 : Tendsto (fun T : ℝ ↦ exp (-T)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hcomb : Tendsto (fun T ↦ g T / (c * exp (-T)) -
      (1 / 2 : ℝ) * exp (-T) * (g (2 * T) / (c * exp (-(2 * T))))) atTop
      (𝓝 (1 - (1 / 2 : ℝ) * 0 * 1)) :=
    hq1.sub ((hexp0.const_mul (1 / 2 : ℝ)).mul hq2)
  rw [mul_zero, zero_mul, sub_zero] at hcomb
  refine hcomb.congr fun T ↦ ?_
  have hexp := integrableExpSet_bernoulli hW hW_bin
  have hdiff : Real.log (tiltRatio W Q T) - (-Real.log p) = g (2 * T) - 2 * g T := by
    rw [log_tiltRatio_eq_cgf (by rw [hexp]; trivial) (by rw [hexp]; trivial),
      hcgf_eq (2 * T), hcgf_eq T]
    ring
  rw [hdiff]
  have hexp_sq : exp (-(2 * T)) = exp (-T) * exp (-T) := by
    rw [← Real.exp_add]; congr 1; ring
  have hne1 : exp (-T) ≠ 0 := (Real.exp_pos _).ne'
  have hne2 : exp (-(2 * T)) ≠ 0 := (Real.exp_pos _).ne'
  have hc0 : c ≠ 0 := hc_pos.ne'
  dsimp only [c] at *
  rw [hexp_sq]
  field_simp [hp0.ne', hne1, hc0]
  ring

/-- The Lebesgue measure restricted to `(0, 1]` is a probability measure (`Uniform(0, 1)`). -/
theorem isProbabilityMeasure_uniform01 :
    IsProbabilityMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
  ⟨by simp⟩

/-- Moment-generating function of `Uniform(0, 1)` (Appendix C.1):
$M(t) = (e^t - 1) / t$ for $t \ne 0$. -/
theorem mgf_uniform01 {t : ℝ} (ht : t ≠ 0) :
    mgf id (volume.restrict (Set.Ioc (0 : ℝ) 1)) t = (exp t - 1) / t := by
  have h1 : (∫ x in Set.Ioc (0 : ℝ) 1, exp (t * x)) = ∫ x in (0 : ℝ)..1, exp (t * x) :=
    (intervalIntegral.integral_of_le zero_le_one).symm
  have hd : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivAt (fun y : ℝ ↦ exp (t * y) / t) (exp (t * x)) x :=
    fun x _ ↦ by
      have hm : HasDerivAt (fun y : ℝ ↦ t * y) t x := by
        simpa only [mul_one] using (hasDerivAt_id' x).const_mul t
      have he : HasDerivAt (fun y : ℝ ↦ exp (t * y)) (exp (t * x) * t) x :=
        (Real.hasDerivAt_exp (t * x)).comp x hm
      have hd' := he.div_const t
      rwa [mul_div_cancel_right₀ _ ht] at hd'
  have hint : IntervalIntegrable (fun x : ℝ ↦ exp (t * x)) volume 0 1 :=
    (Real.continuous_exp.comp (continuous_const_mul t)).intervalIntegrable 0 1
  rw [mgf]
  change (∫ x in Set.Ioc (0 : ℝ) 1, exp (t * x)) = (exp t - 1) / t
  rw [h1, intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint, mul_one, mul_zero,
    Real.exp_zero, sub_div]

/-- Exact tilt ratio of `Uniform(0, 1)` for $T \ne 0$. -/
theorem tiltRatio_uniform01 {T : ℝ} (hT : T ≠ 0) :
    tiltRatio id (volume.restrict (Set.Ioc (0 : ℝ) 1)) T =
      (exp T + 1) * T / (2 * (exp T - 1)) := by
  have h2T : 2 * T ≠ 0 := mul_ne_zero two_ne_zero hT
  have hexp_ne : exp T - 1 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hT (Real.exp_injective (h.trans Real.exp_zero.symm))
  rw [tiltRatio_apply, mgf_uniform01 h2T, mgf_uniform01 hT]
  have hsq : exp (2 * T) - 1 = (exp T - 1) * (exp T + 1) := by
    have h2 : exp (2 * T) = exp T ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1
    rw [h2]; ring
  rw [hsq]
  field_simp [hT, hexp_ne]

/-- Exact logarithmic tilt ratio of `Uniform(0, 1)` (Section 3.4,
Appendix C.1):
$\log \Lambda(T) = \log\{(e^T + 1) T / (2 (e^T - 1))\}$ for $T > 0$. -/
theorem log_tiltRatio_uniform01 {T : ℝ} (hT : 0 < T) :
    Real.log (tiltRatio id (volume.restrict (Set.Ioc (0 : ℝ) 1)) T) =
      Real.log ((exp T + 1) * T / (2 * (exp T - 1))) := by
  rw [tiltRatio_uniform01 hT.ne']

/-- Asymptotic tracking $\log \Lambda(T) - \log(T / 2) \to 0$ as $T \to \infty$ for
`Uniform(0, 1)` (Section 3.4, Appendix C.1). -/
theorem tendsto_log_tiltRatio_uniform01_sub :
    Tendsto (fun T ↦ Real.log (tiltRatio id (volume.restrict (Set.Ioc (0 : ℝ) 1)) T) -
      Real.log (T / 2)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun T : ℝ ↦ (1 + exp (-T)) / (1 - exp (-T))) atTop
      (𝓝 ((1 + 0) / (1 - 0))) := by
    have hexp0 : Tendsto (fun T : ℝ ↦ exp (-T)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    exact (tendsto_const_nhds.add hexp0).div (tendsto_const_nhds.sub hexp0) (by norm_num)
  rw [add_zero, sub_zero, div_one] at hlim
  have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp hlim
  rw [Real.log_one] at hlog
  refine hlog.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have hexp_gt : 1 < exp T := Real.one_lt_exp_iff.mpr hT
  have h1m_pos : 0 < 1 - exp (-T) := by
    have hlt : exp (-T) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hT)
    linarith
  have hrat_pos : 0 < (exp T + 1) * T / (2 * (exp T - 1)) := by
    have he0 : 0 < exp T - 1 := sub_pos.mpr hexp_gt
    positivity
  rw [Function.comp_def, log_tiltRatio_uniform01 hT,
    ← Real.log_div hrat_pos.ne' (half_pos hT).ne']
  dsimp only
  have hinner : (1 + exp (-T)) / (1 - exp (-T)) =
      ((exp T + 1) * T / (2 * (exp T - 1))) / (T / 2) := by
    have hexp_mul : exp T * exp (-T) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have he0 : exp T - 1 ≠ 0 := (sub_pos.mpr hexp_gt).ne'
    have hid : (1 + exp (-T)) * (exp T - 1) = (exp T + 1) * (1 - exp (-T)) := by
      calc (1 + exp (-T)) * (exp T - 1)
          = exp T - 1 + exp T * exp (-T) - exp (-T) := by ring
        _ = exp T + 1 - exp T * exp (-T) - exp (-T) := by rw [hexp_mul]; ring
        _ = (exp T + 1) * (1 - exp (-T)) := by ring
    field_simp [hT.ne', he0, h1m_pos.ne']
    linarith [hid]
  exact congrArg Real.log hinner

/-- Unbounded divergence $\log \Lambda(T) \to \infty$ as $T \to \infty$ for `Uniform(0, 1)`
(Section 3.4, Appendix C.1). -/
theorem tendsto_log_tiltRatio_uniform01_atTop :
    Tendsto (fun T ↦ Real.log (tiltRatio id (volume.restrict (Set.Ioc (0 : ℝ) 1)) T))
      atTop atTop := by
  have hlog : Tendsto (fun T : ℝ ↦ Real.log (T / 2)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const zero_lt_two)
  have hsum := tendsto_log_tiltRatio_uniform01_sub.add_atTop hlog
  refine hsum.congr fun T ↦ ?_
  ring

end BinaryAndUniform

end Papers.arxiv_2610_14695
