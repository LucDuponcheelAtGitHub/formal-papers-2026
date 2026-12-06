module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhi-Gang Wang, Brindha Valson E, R.
   Vijayakumar, "Integral mean estimates for $(\alpha,\beta)$-harmonic functions", arXiv:2603.11449,
   https://arxiv.org/abs/2603.11449. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2603_11449.Operators
public import Papers.arxiv_2603_11449.Preliminaries

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Angular Fourier Coefficients, Radial Hypergeometric Modes, and ODE Uniqueness

This module establishes the converse half of the Klintberg--Olofsson series characterization for
$(\alpha,\beta)$-harmonic functions on the open unit disk $\mathbb{D}$ under standard Lean
axioms: every $(\alpha,\beta)$-harmonic function $u$ has angular Fourier coefficients
$c_m(r) = \frac{1}{2\pi}\int_0^{2\pi} e^{-im\theta} u(re^{i\theta})\,d\theta$ that are $C^2$
and solve the separated radial hypergeometric ordinary differential equation, are proportional on
$(0, 1)$ to the canonical hypergeometric radial modes via Abel's Wronskian identity and Gronwall's
inequality, and satisfy the disk-radius growth bound $|c_m| R^{|m|} \le C(R)$ for all
$R \in (0, 1)$.

## Main declarations

* `angFourierCoeff`, `angFourierCoeff_def`, `contDiffOn_angFourierCoeff`, `angFourierCoeff_ode`:
  angular Fourier modes of a function on circles $|z| = r$, $C^2$ regularity on $(-1, 1)$ and
  $(0, 1)$, and the radial ODE for $(\alpha,\beta)$-harmonic functions.
* `radialModePos`, `radialModeNeg`, `radialModeNeg_eq_radialModePos`, `radialModePos_ode`,
  `radialModeNeg_ode`: canonical positive- and negative-frequency radial hypergeometric modes and
  verification that they solve the corresponding radial ODEs.
* `angFourierCoeff_eq_mul_radialModePos`, `angFourierCoeff_eq_mul_radialModeNeg`: Wronskian
  proportionality near $0$ and global extension on $(0, 1)$ via an elementary Gronwall bound.
* `tendsto_ordinaryHypergeometric_mode_atTop`, `exists_angFourierCoeff_eq_radialMode`:
  asymptotic limit ${}_2F_1(-\alpha, m - \beta; m + 1; r^2) \to (1 - r^2)^\alpha$ as $m \to \infty$
  and the resulting coefficient proportionality and growth theorem for arbitrary
  $(\alpha,\beta)$-harmonic functions.

## Source correspondence

* `Integral_means_2026__3.12_.tex` (Section 4):
  converse direction of Theorem A (`\label{thmB}`, citing Klintberg--Olofsson) via angular Fourier
  separation of variables, the radial hypergeometric ODE, Wronskian uniqueness, and large-$m$
  hypergeometric asymptotics.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_11449

open Complex Filter Finset MeasureTheory Metric Polynomial Set Topology
open scoped ComplexConjugate Interval Nat Real

/-! ### 1. Angular Fourier Coefficients and the Separated Radial ODE -/

section AngularFourier

/-- The $m$-th angular Fourier coefficient of `u` on the circle `|z| = r`:
`(2π)⁻¹ ∫_0^{2π} exp (-i m θ) u (r exp (i θ)) dθ`. -/
noncomputable def angFourierCoeff (u : ℂ → ℂ) (m : ℤ) (r : ℝ) : ℂ :=
  (2 * Real.pi)⁻¹ •
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      Complex.exp (-(m : ℂ) * θ * Complex.I) *
        u ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))

lemma angFourierCoeff_def (u : ℂ → ℂ) (m : ℤ) (r : ℝ) :
    angFourierCoeff u m r =
      (2 * Real.pi)⁻¹ •
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          Complex.exp (-(m : ℂ) * θ * Complex.I) *
            u ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) := rfl

lemma angFourierCoeff_conj (u : ℂ → ℂ) (m : ℤ) (r : ℝ) :
    angFourierCoeff (fun z ↦ star (u z)) (-m) r = star (angFourierCoeff u m r) := by
  rw [angFourierCoeff_def, angFourierCoeff_def, Complex.real_smul, Complex.real_smul,
    star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm (starRingEnd ℂ _),
    ← intervalIntegral.intervalIntegral_conj]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [map_mul, ← Complex.exp_conj]
  simp only [map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal, map_intCast, Int.cast_neg]
  congr 1; congr 1; ring

private noncomputable def circleUnit (θ : ℝ) : ℂ :=
  Complex.exp ((θ : ℂ) * Complex.I)

private noncomputable def circlePt (r θ : ℝ) : ℂ :=
  (r : ℂ) * circleUnit θ

private noncomputable def fourierChar (m : ℤ) (θ : ℝ) : ℂ :=
  Complex.exp (-(m : ℂ) * (θ : ℂ) * Complex.I)

private lemma circleUnit_two_pi : circleUnit (2 * Real.pi) = 1 := by simp [circleUnit]
private lemma circleUnit_zero : circleUnit 0 = 1 := by simp [circleUnit]

private lemma fourierChar_two_pi (m : ℤ) : fourierChar m (2 * Real.pi) = 1 := by
  simp only [fourierChar, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [show -(m : ℂ) * (2 * (Real.pi : ℂ)) * Complex.I =
    (-m : ℤ) * (2 * Real.pi * Complex.I) by push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I (-m)

private lemma fourierChar_zero (m : ℤ) : fourierChar m 0 = 1 := by simp [fourierChar]

private lemma hasDerivAt_circleUnit (θ : ℝ) :
    HasDerivAt circleUnit (Complex.I * circleUnit θ) θ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I θ := by
    simpa using (hasDerivAt_id θ).ofReal_comp.mul_const Complex.I
  change HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
    (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) θ
  convert hlin.cexp using 1
  ring

private lemma hasDerivAt_fourierChar (m : ℤ) (θ : ℝ) :
    HasDerivAt (fourierChar m) (-(m : ℂ) * Complex.I * fourierChar m θ) θ := by
  have hlin : HasDerivAt (fun t : ℝ ↦ -(m : ℂ) * (t : ℂ) * Complex.I)
      (-(m : ℂ) * Complex.I) θ := by
    simpa using ((hasDerivAt_id θ).ofReal_comp.const_mul (-(m : ℂ))).mul_const Complex.I
  change HasDerivAt (fun t : ℝ ↦ Complex.exp (-(m : ℂ) * (t : ℂ) * Complex.I)) _ θ
  convert hlin.cexp using 1
  simp only [fourierChar]; ring

private lemma circlePt_mem_ball {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (θ : ℝ) :
    circlePt r θ ∈ Metric.ball (0 : ℂ) 1 := by
  rw [circlePt, circleUnit, _root_.mem_ball_zero_iff, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, Complex.norm_exp_ofReal_mul_I, mul_one]
  exact abs_lt.mpr hr

private lemma circlePt_mapsTo (s : Set ℝ) :
    Set.MapsTo (fun p : ℝ × ℝ ↦ circlePt p.1 p.2) (Set.Ioo (-1 : ℝ) 1 ×ˢ s)
      (Metric.ball (0 : ℂ) 1) :=
  fun _ hp ↦ circlePt_mem_ball hp.1 _

private lemma contDiff_circleUnit : ContDiff ℝ (2 : ℕ∞) circleUnit :=
  ((Complex.contDiff_exp (𝕜 := ℝ)).comp (Complex.ofRealCLM.contDiff.mul contDiff_const)).of_le
    le_top

private lemma contDiff_circlePt : ContDiff ℝ (2 : ℕ∞) (fun p : ℝ × ℝ ↦ circlePt p.1 p.2) :=
  (Complex.ofRealCLM.contDiff.comp contDiff_fst |>.of_le le_top).mul
    (contDiff_circleUnit.comp contDiff_snd)

private lemma contDiff_fourierChar (m : ℤ) :
    ContDiff ℝ (2 : ℕ∞) (fun p : ℝ × ℝ ↦ fourierChar m p.2) :=
  ((Complex.contDiff_exp (𝕜 := ℝ)).comp
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).mul
      contDiff_const)).of_le le_top

private lemma continuous_circleUnit : Continuous circleUnit := contDiff_circleUnit.continuous

private lemma continuous_fourierChar (m : ℤ) : Continuous (fourierChar m) :=
  Complex.continuous_exp.comp
    ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)

private lemma contDiffOn_deriv_of_contDiffOn_two {f : ℝ → ℂ} {s : Set ℝ} (hs : IsOpen s)
    (hf : ContDiffOn ℝ 2 f s) : ContDiffOn ℝ 1 (deriv f) s := by
  have hfd := (hf.fderiv_of_isOpen hs (m := 1) (by norm_num)).clm_apply
    (contDiffOn_const (c := (1 : ℝ)))
  simpa [fderiv_apply_one_eq_deriv] using hfd

private lemma contDiffOn_angFourierCoeff_Ioo_neg_one_one {u : ℂ → ℂ}
    (hu : ContDiffOn ℝ 2 u (Metric.ball (0 : ℂ) 1)) (m : ℤ) :
    ContDiffOn ℝ 2 (angFourierCoeff u m) (Set.Ioo (-1 : ℝ) 1) := by
  let Φ : ℝ → ℝ → ℂ := fun r θ ↦ fourierChar m θ * u (circlePt r θ)
  have hΦ : ContDiffOn ℝ (2 : ℕ∞) Φ.uncurry
      (Set.Ioo (-1 : ℝ) 1 ×ˢ [[(0 : ℝ), 2 * Real.pi]]) :=
    (contDiff_fourierChar m).contDiffOn.mul
      (hu.comp contDiff_circlePt.contDiffOn (circlePt_mapsTo _))
  have hint : ContDiffOn ℝ (2 : ℕ∞) (fun r ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, Φ r θ)
      (Set.Ioo (-1 : ℝ) 1) :=
    hΦ.parametric_intervalIntegral isOpen_Ioo
  change ContDiffOn ℝ (2 : ℕ∞)
    (fun r ↦ (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, Φ r θ) (Set.Ioo (-1 : ℝ) 1)
  exact hint.const_smul ((2 * Real.pi)⁻¹ : ℝ)

/-- If `u` is `C^2` on the open unit disk, then for every `m : ℤ`, `r ↦ angFourierCoeff u m r`
is `C^2` on `(0, 1)`. -/
theorem contDiffOn_angFourierCoeff {u : ℂ → ℂ} (hu : ContDiffOn ℝ 2 u (Metric.ball (0 : ℂ) 1))
    (m : ℤ) : ContDiffOn ℝ 2 (angFourierCoeff u m) (Set.Ioo (0 : ℝ) 1) :=
  (contDiffOn_angFourierCoeff_Ioo_neg_one_one hu m).mono
    (Set.Ioo_subset_Ioo_left (by norm_num))

private lemma hasDerivAt_intervalIntegral_of_continuousOn
    {F F' : ℝ → ℝ → ℂ} {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1)
    (hF_cont : ContinuousOn F.uncurry (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Icc 0 (2 * Real.pi)))
    (hF'_cont : ContinuousOn F'.uncurry (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Icc 0 (2 * Real.pi)))
    (hderiv : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ F t θ) (F' x θ) x) :
    HasDerivAt (fun x ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, F x θ)
      (∫ θ in (0 : ℝ)..2 * Real.pi, F' r θ) r := by
  let δ : ℝ := min (r + 1) (1 - r) / 2
  have hδ_pos : 0 < δ :=
    div_pos (lt_min (by linarith [hr.1]) (by linarith [hr.2])) two_pos
  have hIcc_sub : Set.Icc (r - δ) (r + δ) ⊆ Set.Ioo (-1 : ℝ) 1 := by
    intro x hx
    have hδ1 : δ ≤ (r + 1) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
    have hδ2 : δ ≤ (1 - r) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
    exact ⟨by linarith [hx.1, hr.1], by linarith [hx.2, hr.2]⟩
  let s : Set ℝ := Set.Ioo (r - δ) (r + δ)
  have hs_nhds : s ∈ 𝓝 r := Ioo_mem_nhds (by linarith) (by linarith)
  have hs_sub : s ⊆ Set.Ioo (-1 : ℝ) 1 := Set.Ioo_subset_Icc_self.trans hIcc_sub
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hF'_cont.mono (Set.prod_mono hIcc_sub Subset.rfl))
  have hm_slice : ∀ {G : ℝ → ℝ → ℂ},
      ContinuousOn G.uncurry (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Icc 0 (2 * Real.pi)) →
      ∀ {x : ℝ}, x ∈ Set.Ioo (-1 : ℝ) 1 →
      AEStronglyMeasurable (G x) (volume.restrict (Ι 0 (2 * Real.pi))) := fun {G} hG {x} hx ↦ by
    rw [Set.uIoc_of_le Real.two_pi_pos.le]
    exact (hG.comp (continuous_const.prodMk continuous_id).continuousOn
      fun t ht ↦ ⟨hx, Set.Ioc_subset_Icc_self ht⟩).aestronglyMeasurable measurableSet_Ioc
  have hF_meas : ∀ᶠ x in 𝓝 r,
      AEStronglyMeasurable (F x) (volume.restrict (Ι 0 (2 * Real.pi))) :=
    eventually_of_mem hs_nhds fun x hx ↦ hm_slice hF_cont (hs_sub hx)
  have hF_int : IntervalIntegrable (F r) volume 0 (2 * Real.pi) :=
    ContinuousOn.intervalIntegrable_of_Icc Real.two_pi_pos.le
      (hF_cont.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦ ⟨hr, ht⟩)
  have h_bound : ∀ᵐ θ ∂volume, θ ∈ Ι 0 (2 * Real.pi) → ∀ x ∈ s, ‖F' x θ‖ ≤ M :=
    ae_of_all _ fun θ hθ x hx ↦ by
      rw [Set.uIoc_of_le Real.two_pi_pos.le] at hθ
      exact hM (x, θ) ⟨Set.Ioo_subset_Icc_self hx, Set.Ioc_subset_Icc_self hθ⟩
  have h_diff : ∀ᵐ θ ∂volume, θ ∈ Ι 0 (2 * Real.pi) →
      ∀ x ∈ s, HasDerivAt (fun t ↦ F t θ) (F' x θ) x :=
    ae_of_all _ fun θ hθ x hx ↦ by
      rw [Set.uIoc_of_le Real.two_pi_pos.le] at hθ
      exact hderiv x (hs_sub hx) θ (Set.Ioc_subset_Icc_self hθ)
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs_nhds hF_meas hF_int
    (hm_slice hF'_cont hr) h_bound intervalIntegrable_const h_diff).2

private lemma hasDerivAt_u_radial {u : ℂ → ℂ} (hu : ContDiffOn ℝ 2 u (Metric.ball (0 : ℂ) 1))
    {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ u (circlePt t θ))
      (fderiv ℝ u (circlePt r θ) (circleUnit θ)) r := by
  have hu_at := hu.contDiffAt (isOpen_ball.mem_nhds (circlePt_mem_ball hr θ))
  have hpt : HasDerivAt (fun t : ℝ ↦ circlePt t θ) (circleUnit θ) r := by
    simpa [circlePt] using (hasDerivAt_id r).ofReal_comp.mul_const (circleUnit θ)
  exact (hu_at.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt r hpt

private lemma hasDerivAt_fderiv_u_radial {u : ℂ → ℂ} (hu : ContDiffOn ℝ 2 u (Metric.ball (0 : ℂ) 1))
    {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ fderiv ℝ u (circlePt t θ) (circleUnit θ))
      (fderiv ℝ (fderiv ℝ u) (circlePt r θ) (circleUnit θ) (circleUnit θ)) r := by
  have hu_at := hu.contDiffAt (isOpen_ball.mem_nhds (circlePt_mem_ball hr θ))
  have hD := (hu_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hpt : HasDerivAt (fun t : ℝ ↦ circlePt t θ) (circleUnit θ) r := by
    simpa [circlePt] using (hasDerivAt_id r).ofReal_comp.mul_const (circleUnit θ)
  exact (hD.hasFDerivAt.comp_hasDerivAt r hpt).clm_apply
    (hasDerivAt_const r (circleUnit θ)) |>.congr_deriv (by simp)

private lemma hasDerivAt_angFourierCoeff {u : ℂ → ℂ}
    (hu : ContDiffOn ℝ 2 u (Metric.ball (0 : ℂ) 1)) (m : ℤ) {r : ℝ}
    (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (angFourierCoeff u m)
      ((2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi,
        fourierChar m θ * fderiv ℝ u (circlePt r θ) (circleUnit θ)) r := by
  let F : ℝ → ℝ → ℂ := fun t θ ↦ fourierChar m θ * u (circlePt t θ)
  let F' : ℝ → ℝ → ℂ := fun t θ ↦ fourierChar m θ * fderiv ℝ u (circlePt t θ) (circleUnit θ)
  have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) (Metric.ball (0 : ℂ) 1) :=
    hu.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)
  have hF_cont : ContinuousOn F.uncurry (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    (contDiff_fourierChar m).continuous.continuousOn.mul
      (hu.continuousOn.comp contDiff_circlePt.continuous.continuousOn (circlePt_mapsTo _))
  have hF'_cont : ContinuousOn F'.uncurry (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    (contDiff_fourierChar m).continuous.continuousOn.mul
      ((hu1.continuousOn.comp contDiff_circlePt.continuous.continuousOn
        (circlePt_mapsTo _)).clm_apply (continuous_circleUnit.comp continuous_snd).continuousOn)
  have hhint := hasDerivAt_intervalIntegral_of_continuousOn hr hF_cont hF'_cont fun x hx θ _ ↦
    (hasDerivAt_u_radial hu hx θ).const_mul (fourierChar m θ)
  change HasDerivAt (fun x ↦ (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, F x θ) _ r
  exact hhint.const_smul ((2 * Real.pi)⁻¹ : ℝ)

private lemma hasDerivAt_deriv_angFourierCoeff {u : ℂ → ℂ}
    (hu : ContDiffOn ℝ 2 u (Metric.ball (0 : ℂ) 1)) (m : ℤ) {r : ℝ}
    (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv (angFourierCoeff u m))
      ((2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi,
        fourierChar m θ *
          fderiv ℝ (fderiv ℝ u) (circlePt r θ) (circleUnit θ) (circleUnit θ)) r := by
  let F : ℝ → ℝ → ℂ := fun t θ ↦ fourierChar m θ * fderiv ℝ u (circlePt t θ) (circleUnit θ)
  let F' : ℝ → ℝ → ℂ := fun t θ ↦
    fourierChar m θ * fderiv ℝ (fderiv ℝ u) (circlePt t θ) (circleUnit θ) (circleUnit θ)
  have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) (Metric.ball (0 : ℂ) 1) :=
    hu.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)
  have hu2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) (Metric.ball (0 : ℂ) 1) :=
    (hu1.fderiv_of_isOpen isOpen_ball (m := 0) (by norm_num)).continuousOn
  have hF_cont : ContinuousOn F.uncurry (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    (contDiff_fourierChar m).continuous.continuousOn.mul
      ((hu1.continuousOn.comp contDiff_circlePt.continuous.continuousOn
        (circlePt_mapsTo _)).clm_apply (continuous_circleUnit.comp continuous_snd).continuousOn)
  have hF'_cont : ContinuousOn F'.uncurry (Set.Ioo (-1 : ℝ) 1 ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    (contDiff_fourierChar m).continuous.continuousOn.mul
      (((hu2.comp contDiff_circlePt.continuous.continuousOn (circlePt_mapsTo _)).clm_apply
        (continuous_circleUnit.comp continuous_snd).continuousOn).clm_apply
        (continuous_circleUnit.comp continuous_snd).continuousOn)
  have hhint := hasDerivAt_intervalIntegral_of_continuousOn hr hF_cont hF'_cont fun x hx θ _ ↦
    (hasDerivAt_fderiv_u_radial hu hx θ).const_mul (fourierChar m θ)
  have hev : deriv (angFourierCoeff u m) =ᶠ[𝓝 r]
      fun x ↦ (2 * Real.pi)⁻¹ • ∫ θ in (0 : ℝ)..2 * Real.pi, F x θ :=
    eventually_of_mem (isOpen_Ioo.mem_nhds hr) fun x hx ↦
      (hasDerivAt_angFourierCoeff hu m hx).deriv
  exact (hhint.const_smul ((2 * Real.pi)⁻¹ : ℝ)).congr_of_eventuallyEq hev

private lemma laplacian_eq_polar {u : ℂ → ℂ} (hu : ContDiffOn ℝ 2 u (Metric.ball (0 : ℂ) 1))
    {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (θ : ℝ) :
    Laplacian.laplacian u (circlePt r θ) =
      fderiv ℝ (fderiv ℝ u) (circlePt r θ) (circleUnit θ) (circleUnit θ) +
        fderiv ℝ (fderiv ℝ u) (circlePt r θ) (Complex.I * circleUnit θ)
          (Complex.I * circleUnit θ) := by
  have hu_at := hu.contDiffAt (isOpen_ball.mem_nhds (circlePt_mem_ball hr θ))
  have hD := (hu_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  let B := fderiv ℝ (fderiv ℝ u) (circlePt r θ)
  have hlap : Laplacian.laplacian u (circlePt r θ) = B 1 1 + B Complex.I Complex.I := by
    rw [TauCeti.laplacian_eq_fderiv_fderiv_apply_one_add_fderiv_fderiv_apply_I hD,
      fderiv_clm_apply hD (differentiableAt_const _),
      fderiv_clm_apply hD (differentiableAt_const _)]
    simp [B]
  rw [hlap]
  have he : circleUnit θ = (Real.cos θ) • (1 : ℂ) + (Real.sin θ) • Complex.I := by
    rw [circleUnit, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.real_smul, Complex.real_smul, mul_one]
  have hie : Complex.I * circleUnit θ = (-Real.sin θ) • (1 : ℂ) + (Real.cos θ) • Complex.I := by
    rw [he]
    simp only [Complex.real_smul, Complex.ofReal_neg, mul_one]
    rw [mul_add, mul_comm Complex.I ((Real.sin θ : ℂ) * Complex.I), mul_assoc, Complex.I_mul_I]
    ring
  change B 1 1 + B Complex.I Complex.I = B (circleUnit θ) (circleUnit θ) +
    B (Complex.I * circleUnit θ) (Complex.I * circleUnit θ)
  rw [hie, he]
  simp only [map_add, map_smul, add_apply, smul_apply]
  simp only [Complex.real_smul, Complex.ofReal_neg]
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  linear_combination (B 1 1 + B Complex.I Complex.I) * (-hcs)

private lemma eulerDiffOp_circle_eq {u : ℂ → ℂ} (hu : ContDiffOn ℝ 2 u (Metric.ball (0 : ℂ) 1))
    {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (θ : ℝ) :
    Complex.I * eulerDiffOp u (circlePt r θ) =
      fderiv ℝ u (circlePt r θ) ((r : ℂ) * (Complex.I * circleUnit θ)) := by
  have hdiff : DifferentiableAt ℝ u (circlePt r θ) :=
    (hu.contDiffAt (isOpen_ball.mem_nhds (circlePt_mem_ball hr θ))).differentiableAt (by norm_num)
  rw [TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv,
    smul_eq_mul, smul_eq_mul, ← wirtingerDz_def, ← wirtingerDbar_def, eulerDiffOp_def]
  have hstar : starRingEnd ℂ ((r : ℂ) * (Complex.I * circleUnit θ)) =
      -Complex.I * star (circlePt r θ) := by
    simp only [circlePt, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.star_def]
    ring
  rw [hstar]
  simp only [circlePt]
  ring

private lemma hasDerivAt_u_angular {u : ℂ → ℂ} (hu : ContDiffOn ℝ 2 u (Metric.ball (0 : ℂ) 1))
    {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ u (circlePt r t))
      (Complex.I * eulerDiffOp u (circlePt r θ)) θ := by
  have hdiff : DifferentiableAt ℝ u (circlePt r θ) :=
    (hu.contDiffAt (isOpen_ball.mem_nhds (circlePt_mem_ball hr θ))).differentiableAt (by norm_num)
  have hcomp : HasDerivAt
      ((fun t : ℝ ↦ u (circlePt r θ * Complex.exp ((t : ℂ) * Complex.I))) ∘ (fun t : ℝ ↦ t - θ))
      ((1 : ℝ) • (Complex.I * eulerDiffOp u (circlePt r θ))) θ :=
    (hasDerivAt_circle_eq_eulerDiffOp hdiff).scomp_of_eq θ
      ((hasDerivAt_id' θ).sub_const θ) (sub_self θ).symm
  rw [one_smul] at hcomp
  refine hcomp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)
  simp only [Function.comp_apply, circlePt, circleUnit, mul_assoc, ← Complex.exp_add,
    Complex.ofReal_sub]
  exact congr_arg u (congr_arg ((r : ℂ) * ·) (congr_arg Complex.exp (by ring)))

private lemma hasDerivAt_u_angular_snd {u : ℂ → ℂ}
    (hu : ContDiffOn ℝ 2 u (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1)
    (θ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.I * eulerDiffOp u (circlePt r t))
      ((r : ℂ) ^ 2 *
        fderiv ℝ (fderiv ℝ u) (circlePt r θ) (Complex.I * circleUnit θ) (Complex.I * circleUnit θ) -
        (r : ℂ) * fderiv ℝ u (circlePt r θ) (circleUnit θ)) θ := by
  rw [show (fun t : ℝ ↦ Complex.I * eulerDiffOp u (circlePt r t)) =
      fun t : ℝ ↦ fderiv ℝ u (circlePt r t) (r • (Complex.I * circleUnit t)) from
    funext fun t ↦ by rw [eulerDiffOp_circle_eq hu hr t, Complex.real_smul] ]
  have hu_at := hu.contDiffAt (isOpen_ball.mem_nhds (circlePt_mem_ball hr θ))
  have hD := (hu_at.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hpt : HasDerivAt (fun t : ℝ ↦ circlePt r t) (r • (Complex.I * circleUnit θ)) θ :=
    ((hasDerivAt_circleUnit θ).const_mul (r : ℂ)).congr_deriv (by rw [Complex.real_smul])
  have hDf := hD.hasFDerivAt.comp_hasDerivAt θ hpt
  dsimp only [Function.comp_def] at hDf
  have hv : HasDerivAt (fun t : ℝ ↦ r • (Complex.I * circleUnit t)) ((-r) • circleUnit θ) θ :=
    (((hasDerivAt_circleUnit θ).const_mul Complex.I).const_smul r).congr_deriv (by
      rw [Complex.real_smul, Complex.real_smul, Complex.ofReal_neg]
      calc (r : ℂ) * (Complex.I * (Complex.I * circleUnit θ))
          = (r : ℂ) * (Complex.I * Complex.I * circleUnit θ) := by ring
        _ = -(r : ℂ) * circleUnit θ := by rw [Complex.I_mul_I]; ring)
  refine (hDf.clm_apply hv).congr_deriv ?_
  simp only [map_smul, smul_apply]
  simp only [Complex.real_smul, Complex.ofReal_neg]
  ring

private lemma ibp_fourier_first {u : ℂ → ℂ} (hu : ContDiffOn ℝ 2 u (Metric.ball (0 : ℂ) 1))
    (m : ℤ) {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
      fourierChar m θ * (Complex.I * eulerDiffOp u (circlePt r θ))) =
      (m : ℂ) * Complex.I * ∫ θ in (0 : ℝ)..2 * Real.pi, fourierChar m θ * u (circlePt r θ) := by
  have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) (Metric.ball (0 : ℂ) 1) :=
    hu.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)
  have hv' : ContinuousOn (fun θ ↦ Complex.I * eulerDiffOp u (circlePt r θ))
      (Set.Icc 0 (2 * Real.pi)) := by
    rw [show (fun θ ↦ Complex.I * eulerDiffOp u (circlePt r θ)) =
        fun θ ↦ fderiv ℝ u (circlePt r θ) ((r : ℂ) * (Complex.I * circleUnit θ)) from
      funext (eulerDiffOp_circle_eq hu hr)]
    exact (hu1.continuousOn.comp (continuous_const.mul continuous_circleUnit).continuousOn
      fun θ _ ↦ circlePt_mem_ball hr θ).clm_apply
      (continuous_const.mul (continuous_const.mul continuous_circleUnit)).continuousOn
  have hχ' : ContinuousOn (fun θ ↦ -(m : ℂ) * Complex.I * fourierChar m θ)
      (Set.Icc 0 (2 * Real.pi)) := continuousOn_const.mul (continuous_fourierChar m).continuousOn
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun θ _ ↦ hasDerivAt_fourierChar m θ) (fun θ _ ↦ hasDerivAt_u_angular hu hr θ)
    (hχ'.intervalIntegrable_of_Icc Real.two_pi_pos.le)
    (hv'.intervalIntegrable_of_Icc Real.two_pi_pos.le)
  have hbd : fourierChar m (2 * Real.pi) * u (circlePt r (2 * Real.pi)) -
      fourierChar m 0 * u (circlePt r 0) = 0 := by
    rw [fourierChar_two_pi, fourierChar_zero, circlePt, circlePt, circleUnit_two_pi,
      circleUnit_zero, sub_self]
  rw [hbd, zero_sub] at hibp
  rw [hibp, show (fun θ : ℝ ↦ -(m : ℂ) * Complex.I * fourierChar m θ * u (circlePt r θ)) =
      fun θ ↦ (-(m : ℂ) * Complex.I) * (fourierChar m θ * u (circlePt r θ)) by ext θ; ring,
    intervalIntegral.integral_const_mul]
  ring

private lemma ibp_fourier_second {u : ℂ → ℂ} (hu : ContDiffOn ℝ 2 u (Metric.ball (0 : ℂ) 1))
    (m : ℤ) {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    (∫ θ in (0 : ℝ)..2 * Real.pi,
      fourierChar m θ * ((r : ℂ) ^ 2 *
        fderiv ℝ (fderiv ℝ u) (circlePt r θ) (Complex.I * circleUnit θ) (Complex.I * circleUnit θ) -
        (r : ℂ) * fderiv ℝ u (circlePt r θ) (circleUnit θ))) =
      -((m : ℂ) ^ 2) * ∫ θ in (0 : ℝ)..2 * Real.pi, fourierChar m θ * u (circlePt r θ) := by
  have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) (Metric.ball (0 : ℂ) 1) :=
    hu.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)
  have hu2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) (Metric.ball (0 : ℂ) 1) :=
    (hu1.fderiv_of_isOpen isOpen_ball (m := 0) (by norm_num)).continuousOn
  have hv'' : ContinuousOn (fun θ ↦ (r : ℂ) ^ 2 *
      fderiv ℝ (fderiv ℝ u) (circlePt r θ) (Complex.I * circleUnit θ) (Complex.I * circleUnit θ) -
      (r : ℂ) * fderiv ℝ u (circlePt r θ) (circleUnit θ)) (Set.Icc 0 (2 * Real.pi)) := by
    have hie : Continuous (fun θ ↦ Complex.I * circleUnit θ) :=
      continuous_const.mul continuous_circleUnit
    refine (continuousOn_const.mul
      (((hu2.comp (continuous_const.mul continuous_circleUnit).continuousOn
        fun θ _ ↦ circlePt_mem_ball hr θ).clm_apply hie.continuousOn).clm_apply
        hie.continuousOn)).sub (continuousOn_const.mul
      ((hu1.continuousOn.comp (continuous_const.mul continuous_circleUnit).continuousOn
        fun θ _ ↦ circlePt_mem_ball hr θ).clm_apply continuous_circleUnit.continuousOn))
  have hχ' : ContinuousOn (fun θ ↦ -(m : ℂ) * Complex.I * fourierChar m θ)
      (Set.Icc 0 (2 * Real.pi)) := continuousOn_const.mul (continuous_fourierChar m).continuousOn
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (fun θ _ ↦ hasDerivAt_fourierChar m θ) (fun θ _ ↦ hasDerivAt_u_angular_snd hu hr θ)
    (hχ'.intervalIntegrable_of_Icc Real.two_pi_pos.le)
    (hv''.intervalIntegrable_of_Icc Real.two_pi_pos.le)
  have hbd : fourierChar m (2 * Real.pi) * (Complex.I * eulerDiffOp u (circlePt r (2 * Real.pi))) -
      fourierChar m 0 * (Complex.I * eulerDiffOp u (circlePt r 0)) = 0 := by
    rw [fourierChar_two_pi, fourierChar_zero, circlePt, circlePt, circleUnit_two_pi,
      circleUnit_zero, sub_self]
  rw [hbd, zero_sub] at hibp
  rw [hibp, show (fun θ : ℝ ↦ -(m : ℂ) * Complex.I * fourierChar m θ *
      (Complex.I * eulerDiffOp u (circlePt r θ))) =
      fun θ ↦ (-(m : ℂ) * Complex.I) *
        (fourierChar m θ * (Complex.I * eulerDiffOp u (circlePt r θ))) by ext θ; ring,
    intervalIntegral.integral_const_mul, ibp_fourier_first hu m hr]
  calc -(-(m : ℂ) * Complex.I * ((m : ℂ) * Complex.I *
        ∫ θ in (0 : ℝ)..2 * Real.pi, fourierChar m θ * u (circlePt r θ)))
      = (m : ℂ) ^ 2 * Complex.I ^ 2 *
          ∫ θ in (0 : ℝ)..2 * Real.pi, fourierChar m θ * u (circlePt r θ) := by ring
    _ = -((m : ℂ) ^ 2) * ∫ θ in (0 : ℝ)..2 * Real.pi, fourierChar m θ * u (circlePt r θ) := by
        rw [Complex.I_sq]; ring

/-- **Separated radial ODE for angular Fourier coefficients**: if `u` is `(α, β)`-harmonic on the
open unit disk, then for every `m : ℤ` and `r ∈ (0, 1)`, `y = angFourierCoeff u m` satisfies
`((1 - r^2) / 4) * (y'' + r⁻¹ y' - (m^2 / r^2) y) + ((α + β)/2) * r * y' +`
`((α - β)/2) * m * y - α β y = 0`. -/
theorem angFourierCoeff_ode {α β : ℂ} {u : ℂ → ℂ} (hu : IsAlphaBetaHarmonic α β u)
    (m : ℤ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ((1 - r ^ 2 : ℝ) : ℂ) / 4 *
      (deriv (deriv (angFourierCoeff u m)) r + (r : ℂ)⁻¹ * deriv (angFourierCoeff u m) r -
        ((m : ℂ) ^ 2 / (r : ℂ) ^ 2) * angFourierCoeff u m r) +
      ((α + β) / 2) * (r : ℂ) * deriv (angFourierCoeff u m) r +
      ((α - β) / 2) * (m : ℂ) * angFourierCoeff u m r -
      α * β * angFourierCoeff u m r = 0 := by
  have hr' : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  have hcd := hu.contDiffOn
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) (Metric.ball (0 : ℂ) 1) :=
    hcd.fderiv_of_isOpen isOpen_ball (m := 1) (by norm_num)
  have hu2 : ContinuousOn (fderiv ℝ (fderiv ℝ u)) (Metric.ball (0 : ℂ) 1) :=
    (hu1.fderiv_of_isOpen isOpen_ball (m := 0) (by norm_num)).continuousOn
  let fU : ℝ → ℂ := fun θ ↦ fourierChar m θ * u (circlePt r θ)
  let fUr : ℝ → ℂ := fun θ ↦ fourierChar m θ * fderiv ℝ u (circlePt r θ) (circleUnit θ)
  let fUrr : ℝ → ℂ := fun θ ↦
    fourierChar m θ * fderiv ℝ (fderiv ℝ u) (circlePt r θ) (circleUnit θ) (circleUnit θ)
  let fUth : ℝ → ℂ := fun θ ↦ fourierChar m θ * (Complex.I * eulerDiffOp u (circlePt r θ))
  let fUthth : ℝ → ℂ := fun θ ↦ fourierChar m θ * ((r : ℂ) ^ 2 *
    fderiv ℝ (fderiv ℝ u) (circlePt r θ) (Complex.I * circleUnit θ) (Complex.I * circleUnit θ) -
    (r : ℂ) * fderiv ℝ u (circlePt r θ) (circleUnit θ))
  have hf_chi : ContinuousOn (fourierChar m) (Set.Icc 0 (2 * Real.pi)) :=
    (continuous_fourierChar m).continuousOn
  have h_pt : ContinuousOn (fun θ ↦ circlePt r θ) (Set.Icc 0 (2 * Real.pi)) :=
    (continuous_const.mul continuous_circleUnit).continuousOn
  have h_mem : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), circlePt r θ ∈ Metric.ball (0 : ℂ) 1 :=
    fun θ _ ↦ circlePt_mem_ball hr' θ
  have hiU : IntervalIntegrable fU volume 0 (2 * Real.pi) :=
    (hf_chi.mul (hcd.continuousOn.comp h_pt h_mem)).intervalIntegrable_of_Icc Real.two_pi_pos.le
  have hiUr : IntervalIntegrable fUr volume 0 (2 * Real.pi) :=
    (hf_chi.mul ((hu1.continuousOn.comp h_pt h_mem).clm_apply
      continuous_circleUnit.continuousOn)).intervalIntegrable_of_Icc Real.two_pi_pos.le
  have hiUrr : IntervalIntegrable fUrr volume 0 (2 * Real.pi) :=
    (hf_chi.mul (((hu2.comp h_pt h_mem).clm_apply continuous_circleUnit.continuousOn).clm_apply
      continuous_circleUnit.continuousOn)).intervalIntegrable_of_Icc Real.two_pi_pos.le
  have hiUth : IntervalIntegrable fUth volume 0 (2 * Real.pi) := by
    rw [show fUth = fun θ ↦ fourierChar m θ *
        fderiv ℝ u (circlePt r θ) ((r : ℂ) * (Complex.I * circleUnit θ)) from
      funext fun θ ↦ congrArg (fourierChar m θ * ·) (eulerDiffOp_circle_eq hcd hr' θ)]
    exact (hf_chi.mul ((hu1.continuousOn.comp h_pt h_mem).clm_apply
      (continuous_const.mul (continuous_const.mul
        continuous_circleUnit)).continuousOn)).intervalIntegrable_of_Icc Real.two_pi_pos.le
  have hiUthth : IntervalIntegrable fUthth volume 0 (2 * Real.pi) := by
    have hie : Continuous (fun θ ↦ Complex.I * circleUnit θ) :=
      continuous_const.mul continuous_circleUnit
    exact (hf_chi.mul ((continuousOn_const.mul
      (((hu2.comp h_pt h_mem).clm_apply hie.continuousOn).clm_apply
        hie.continuousOn)).sub (continuousOn_const.mul
      ((hu1.continuousOn.comp h_pt h_mem).clm_apply
        continuous_circleUnit.continuousOn)))).intervalIntegrable_of_Icc Real.two_pi_pos.le
  set I0 := ∫ θ in (0 : ℝ)..2 * Real.pi, fU θ
  set I1 := ∫ θ in (0 : ℝ)..2 * Real.pi, fUr θ
  set I2 := ∫ θ in (0 : ℝ)..2 * Real.pi, fUrr θ
  set I3 := ∫ θ in (0 : ℝ)..2 * Real.pi, fUth θ
  set I4 := ∫ θ in (0 : ℝ)..2 * Real.pi, fUthth θ
  have hy0 : angFourierCoeff u m r = (2 * Real.pi)⁻¹ • I0 := rfl
  have hy1 : deriv (angFourierCoeff u m) r = (2 * Real.pi)⁻¹ • I1 :=
    (hasDerivAt_angFourierCoeff hcd m hr').deriv
  have hy2 : deriv (deriv (angFourierCoeff u m)) r = (2 * Real.pi)⁻¹ • I2 :=
    (hasDerivAt_deriv_angFourierCoeff hcd m hr').deriv
  have hlin1 : (m : ℂ) * I0 = -Complex.I * I3 := by
    dsimp only [I0, I3, fU, fUth]
    rw [ibp_fourier_first hcd m hr']
    set J := ∫ θ in (0 : ℝ)..2 * Real.pi, fourierChar m θ * u (circlePt r θ)
    calc (m : ℂ) * J = -(Complex.I ^ 2) * ((m : ℂ) * J) := by rw [Complex.I_sq]; ring
      _ = -Complex.I * ((m : ℂ) * Complex.I * J) := by ring
  have hlin2 : -((m : ℂ) ^ 2 * ((r : ℂ) ^ 2)⁻¹) * I0 = ((r : ℂ) ^ 2)⁻¹ * I4 := by
    dsimp only [I0, I4, fU, fUthth]
    rw [← div_eq_mul_inv, ibp_fourier_second hcd m hr', div_eq_mul_inv]; ring
  rw [hy0, hy1, hy2]
  simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat]
  have hcomb :
      ((1 - r ^ 2 : ℝ) : ℂ) / 4 *
        ((2 * (Real.pi : ℂ))⁻¹ * I2 + (r : ℂ)⁻¹ * ((2 * (Real.pi : ℂ))⁻¹ * I1) -
          ((m : ℂ) ^ 2 / (r : ℂ) ^ 2) * ((2 * (Real.pi : ℂ))⁻¹ * I0)) +
        ((α + β) / 2) * (r : ℂ) * ((2 * (Real.pi : ℂ))⁻¹ * I1) +
        ((α - β) / 2) * (m : ℂ) * ((2 * (Real.pi : ℂ))⁻¹ * I0) -
        α * β * ((2 * (Real.pi : ℂ))⁻¹ * I0) =
      (2 * (Real.pi : ℂ))⁻¹ *
        (((1 - r ^ 2 : ℝ) : ℂ) / 4 * (I2 + (r : ℂ)⁻¹ * I1 + ((r : ℂ) ^ 2)⁻¹ * I4) +
          ((α + β) / 2) * (r : ℂ) * I1 + ((α - β) / 2) * (-Complex.I * I3) - α * β * I0) := by
    rw [div_eq_mul_inv]
    linear_combination (2 * (Real.pi : ℂ))⁻¹ * (((1 - r ^ 2 : ℝ) : ℂ) / 4) * hlin2 +
      (2 * (Real.pi : ℂ))⁻¹ * ((α - β) / 2) * hlin1
  rw [hcomb]
  have hint_eq :
      ((1 - r ^ 2 : ℝ) : ℂ) / 4 * (I2 + (r : ℂ)⁻¹ * I1 + ((r : ℂ) ^ 2)⁻¹ * I4) +
        ((α + β) / 2) * (r : ℂ) * I1 + ((α - β) / 2) * (-Complex.I * I3) - α * β * I0 =
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        (((1 - r ^ 2 : ℝ) : ℂ) / 4 * (fUrr θ + (r : ℂ)⁻¹ * fUr θ + ((r : ℂ) ^ 2)⁻¹ * fUthth θ) +
          ((α + β) / 2) * (r : ℂ) * fUr θ + ((α - β) / 2) * (-Complex.I * fUth θ) -
          α * β * fU θ) := by
    simp only [I0, I1, I2, I3, I4]
    have h12 := hiUrr.add (hiUr.const_mul ((r : ℂ)⁻¹))
    have h124 := (h12.add (hiUthth.const_mul (((r : ℂ) ^ 2)⁻¹))).const_mul
      (((1 - r ^ 2 : ℝ) : ℂ) / 4)
    have h124b := h124.add (hiUr.const_mul (((α + β) / 2) * (r : ℂ)))
    have h3 := (hiUth.const_mul (-Complex.I)).const_mul ((α - β) / 2)
    rw [← intervalIntegral.integral_const_mul (((r : ℂ) ^ 2)⁻¹),
      ← intervalIntegral.integral_const_mul ((r : ℂ)⁻¹),
      ← intervalIntegral.integral_add hiUrr (hiUr.const_mul _),
      ← intervalIntegral.integral_add h12 (hiUthth.const_mul _)]
    rw [← intervalIntegral.integral_const_mul (((1 - r ^ 2 : ℝ) : ℂ) / 4),
      ← intervalIntegral.integral_const_mul (((α + β) / 2) * (r : ℂ)),
      ← intervalIntegral.integral_const_mul (-Complex.I),
      ← intervalIntegral.integral_const_mul ((α - β) / 2),
      ← intervalIntegral.integral_const_mul (α * β),
      ← intervalIntegral.integral_add h124 (hiUr.const_mul _),
      ← intervalIntegral.integral_add h124b h3,
      ← intervalIntegral.integral_sub (h124b.add h3) (hiU.const_mul _)]
  rw [hint_eq]
  have hzero : ∀ θ : ℝ,
      ((1 - r ^ 2 : ℝ) : ℂ) / 4 * (fUrr θ + (r : ℂ)⁻¹ * fUr θ + ((r : ℂ) ^ 2)⁻¹ * fUthth θ) +
        ((α + β) / 2) * (r : ℂ) * fUr θ + ((α - β) / 2) * (-Complex.I * fUth θ) -
        α * β * fU θ = 0 := by
    intro θ
    have hz_mem : circlePt r θ ∈ Metric.ball (0 : ℂ) 1 := circlePt_mem_ball hr' θ
    have hdelta := hu.delta_eq_zero hz_mem
    rw [deltaAlphaBeta_eq_laplacian_add (hcd.contDiffAt (isOpen_ball.mem_nhds hz_mem))] at hdelta
    have hnorm : ‖circlePt r θ‖ = r := by
      rw [circlePt, circleUnit, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr.1,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hpolar_lap :
        fderiv ℝ (fderiv ℝ u) (circlePt r θ) (circleUnit θ) (circleUnit θ) +
          (r : ℂ)⁻¹ * fderiv ℝ u (circlePt r θ) (circleUnit θ) +
          ((r : ℂ) ^ 2)⁻¹ * ((r : ℂ) ^ 2 *
            fderiv ℝ (fderiv ℝ u) (circlePt r θ) (Complex.I * circleUnit θ)
              (Complex.I * circleUnit θ) -
            (r : ℂ) * fderiv ℝ u (circlePt r θ) (circleUnit θ)) =
        Laplacian.laplacian u (circlePt r θ) := by
      rw [laplacian_eq_polar hcd hr' θ]; field_simp [hr_ne]; ring
    have hrad_deriv : (r : ℂ) * fderiv ℝ u (circlePt r θ) (circleUnit θ) =
        circlePt r θ * wirtingerDz u (circlePt r θ) +
          star (circlePt r θ) * wirtingerDbar u (circlePt r θ) := by
      rw [TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv,
        smul_eq_mul, smul_eq_mul, ← wirtingerDz_def, ← wirtingerDbar_def]
      simp only [circlePt, star_mul, Complex.star_def, Complex.conj_ofReal]; ring
    have hang_deriv : -Complex.I * (Complex.I * eulerDiffOp u (circlePt r θ)) =
        circlePt r θ * wirtingerDz u (circlePt r θ) -
          star (circlePt r θ) * wirtingerDbar u (circlePt r θ) := by
      calc -Complex.I * (Complex.I * eulerDiffOp u (circlePt r θ))
          = -(Complex.I ^ 2) * eulerDiffOp u (circlePt r θ) := by ring
        _ = _ := by rw [Complex.I_sq]; simp [eulerDiffOp_def]
    dsimp only [fU, fUr, fUrr, fUth, fUthth]
    calc _ = fourierChar m θ *
          (((1 - r ^ 2 : ℝ) : ℂ) / 4 * Laplacian.laplacian u (circlePt r θ) +
            ((α + β) / 2) * (circlePt r θ * wirtingerDz u (circlePt r θ) +
              star (circlePt r θ) * wirtingerDbar u (circlePt r θ)) +
            ((α - β) / 2) * (circlePt r θ * wirtingerDz u (circlePt r θ) -
              star (circlePt r θ) * wirtingerDbar u (circlePt r θ)) -
            α * β * u (circlePt r θ)) := by
          rw [← hpolar_lap, ← hrad_deriv, ← hang_deriv]; ring
      _ = fourierChar m θ * 0 := by
          congr 1; rw [hnorm] at hdelta; convert hdelta using 1; push_cast; ring
      _ = 0 := mul_zero _
  rw [intervalIntegral.integral_congr (fun θ _ ↦ hzero θ), intervalIntegral.integral_zero, mul_zero]

end AngularFourier

/-! ### 2. Radial Hypergeometric Modes and Their Radial ODE -/

section RadialModes

/-- Positive-frequency radial hypergeometric mode for `m : ℕ`:
`r^m * ₂F₁(-α, m - β; m + 1; r^2)`. -/
noncomputable def radialModePos (α β : ℂ) (m : ℕ) (r : ℝ) : ℂ :=
  (r : ℂ) ^ m * ordinaryHypergeometric (-α) ((m : ℂ) - β) ((m : ℂ) + 1) ((r ^ 2 : ℝ) : ℂ)

/-- Negative-frequency radial hypergeometric mode for `m : ℕ`:
`r^m * ₂F₁(-β, m - α; m + 1; r^2)`. -/
noncomputable def radialModeNeg (α β : ℂ) (m : ℕ) (r : ℝ) : ℂ :=
  (r : ℂ) ^ m * ordinaryHypergeometric (-β) ((m : ℂ) - α) ((m : ℂ) + 1) ((r ^ 2 : ℝ) : ℂ)

lemma radialModePos_def (α β : ℂ) (m : ℕ) (r : ℝ) :
    radialModePos α β m r =
      (r : ℂ) ^ m * ordinaryHypergeometric (-α) ((m : ℂ) - β) ((m : ℂ) + 1) ((r ^ 2 : ℝ) : ℂ) :=
  rfl

lemma radialModeNeg_def (α β : ℂ) (m : ℕ) (r : ℝ) :
    radialModeNeg α β m r =
      (r : ℂ) ^ m * ordinaryHypergeometric (-β) ((m : ℂ) - α) ((m : ℂ) + 1) ((r ^ 2 : ℝ) : ℂ) :=
  rfl

lemma radialModeNeg_eq_radialModePos (α β : ℂ) (m : ℕ) (r : ℝ) :
    radialModeNeg α β m r = radialModePos β α m r := rfl

private lemma ascPochhammer_eval_star (n : ℕ) (z : ℂ) :
    star ((ascPochhammer ℂ n).eval z) = (ascPochhammer ℂ n).eval (star z) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_eval, star_mul, ih, star_add, Complex.star_def, map_natCast,
      ascPochhammer_succ_eval, mul_comm]

lemma star_radialModePos (α β : ℂ) (m : ℕ) {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    star (radialModePos (star β) (star α) m r) = radialModeNeg α β m r := by
  rw [radialModePos_def, radialModeNeg_def, star_mul, mul_comm (star _), star_pow,
    Complex.star_def, Complex.conj_ofReal]
  congr 1
  have hr2 : ‖((r ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
    have habs : |r| < 1 := abs_lt.mpr hr
    nlinarith [abs_nonneg r, sq_abs r]
  have hs := (_root_.hasSum_ordinaryHypergeometric (-star β) ((m : ℂ) - star α) ((m : ℂ) + 1)
    hr2).map Complex.conjCLE Complex.continuous_conj
  have hres := hs.unique ((_root_.hasSum_ordinaryHypergeometric (-β) ((m : ℂ) - α) ((m : ℂ) + 1)
    hr2).congr_fun fun n ↦ ?_)
  · simpa [Function.comp_def] using hres
  · simp only [Function.comp_apply, Complex.conjCLE_apply, ordinaryHypergeometricCoefficient,
      ← Complex.star_def, star_mul, star_inv₀, star_pow, star_natCast, ascPochhammer_eval_star]
    simp only [star_sub, star_neg, star_add, star_one, star_natCast, Complex.star_def,
      Complex.conj_ofReal, Complex.conj_conj]
    ring

private lemma radialMode_denom_ne_zero (m n : ℕ) : (((m : ℂ) + 1) + (n : ℂ)) ≠ 0 := by
  norm_cast; omega

private lemma contDiffOn_radialModePos (α β : ℂ) (m : ℕ) :
    ContDiffOn ℝ 2 (radialModePos α β m) (Set.Ioo (-1 : ℝ) 1) := by
  have hpow : ContDiff ℝ 2 (fun r : ℝ ↦ (r : ℂ) ^ m) :=
    (Complex.ofRealCLM.contDiff.of_le le_top).pow m
  have hsq : ContDiff ℝ 2 (fun r : ℝ ↦ ((r ^ 2 : ℝ) : ℂ)) :=
    (Complex.ofRealCLM.contDiff.of_le le_top).comp (contDiff_id.pow 2)
  have hF : ContDiffOn ℝ 2
      (ordinaryHypergeometric (-α) ((m : ℂ) - β) ((m : ℂ) + 1)) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    have ha := (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (-α) ((m : ℂ) - β) ((m : ℂ) + 1)
      z hz).restrictScalars (𝕜 := ℝ)
    exact (ha.contDiffAt.of_le le_top).contDiffWithinAt
  refine hpow.contDiffOn.mul (hF.comp hsq.contDiffOn fun r hr ↦ ?_)
  rw [_root_.mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]
  have habs : |r| < 1 := abs_lt.mpr hr
  nlinarith [abs_nonneg r, sq_abs r]

/-- The positive-frequency radial mode `radialModePos α β m` solves the `+(m : ℤ)` radial ODE
on `(0, 1)`. -/
theorem radialModePos_ode (α β : ℂ) (m : ℕ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ((1 - r ^ 2 : ℝ) : ℂ) / 4 *
      (deriv (deriv (radialModePos α β m)) r + (r : ℂ)⁻¹ * deriv (radialModePos α β m) r -
        (((m : ℤ) : ℂ) ^ 2 / (r : ℂ) ^ 2) * radialModePos α β m r) +
      ((α + β) / 2) * (r : ℂ) * deriv (radialModePos α β m) r +
      ((α - β) / 2) * ((m : ℤ) : ℂ) * radialModePos α β m r -
      α * β * radialModePos α β m r = 0 := by
  let a : ℂ := -α
  let b : ℂ := (m : ℂ) - β
  let c : ℂ := (m : ℂ) + 1
  let f : ℂ → ℂ := ordinaryHypergeometric a b c
  have hc : ∀ n : ℕ, c + (n : ℂ) ≠ 0 := radialMode_denom_ne_zero m
  have hc1 : ∀ n : ℕ, (c + 1) + (n : ℂ) ≠ 0 := fun n ↦ by
    simpa [c, add_assoc] using radialMode_denom_ne_zero (m + 1) n
  have hx_norm : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ‖((t ^ 2 : ℝ) : ℂ)‖ < 1 := fun t ht ↦ by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)]; nlinarith [ht.1, ht.2]
  have hsq_deriv : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ)) (2 * (t : ℂ)) t :=
    fun t ↦ by simpa [Complex.ofReal_pow] using (hasDerivAt_pow 2 (t : ℂ)).comp_ofReal
  have hf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ f ((x ^ 2 : ℝ) : ℂ))
        (2 * (t : ℂ) * deriv f ((t ^ 2 : ℝ) : ℂ)) t := by
    intro t ht
    have hfc := _root_.hasDerivAt_ordinaryHypergeometric a b hc (hx_norm t ht)
    change HasDerivAt (f ∘ fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ)) _ t
    exact (hfc.scomp t (hsq_deriv t)).congr_deriv (by rw [hfc.deriv, smul_eq_mul])
  have hpow_deriv : ∀ t : ℝ, t ≠ 0 →
      HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ m) ((m : ℂ) * (t : ℂ) ^ m * (t : ℂ)⁻¹) t := by
    intro t ht
    have ht_c : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
    convert (hasDerivAt_pow m (t : ℂ)).comp_ofReal using 1
    cases m with
    | zero => simp
    | succ k => simp [pow_succ, mul_assoc, ht_c]
  have hphi_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (radialModePos α β m)
        ((m : ℂ) * (t : ℂ) ^ m * (t : ℂ)⁻¹ * f ((t ^ 2 : ℝ) : ℂ) +
          2 * (t : ℂ) ^ (m + 1) * deriv f ((t ^ 2 : ℝ) : ℂ)) t := by
    intro t ht
    have hm := (hpow_deriv t ht.1.ne').mul (hf_deriv t ht)
    change HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ m * f ((x ^ 2 : ℝ) : ℂ)) _ t
    convert hm using 1
    rw [pow_succ]; ring
  have hf'_deriv : HasDerivAt (fun x : ℝ ↦ deriv f ((x ^ 2 : ℝ) : ℂ))
      (2 * (r : ℂ) * deriv (deriv f) ((r ^ 2 : ℝ) : ℂ)) r := by
    have hev : deriv f =ᶠ[𝓝 ((r ^ 2 : ℝ) : ℂ)]
        fun z ↦ a * b / c * ordinaryHypergeometric (a + 1) (b + 1) (c + 1) z :=
      eventually_of_mem (isOpen_ball.mem_nhds (_root_.mem_ball_zero_iff.mpr (hx_norm r hr)))
        fun z hz ↦ _root_.deriv_ordinaryHypergeometric a b hc (_root_.mem_ball_zero_iff.mp hz)
    have hdfc : HasDerivAt (deriv f)
        (a * b / c * ((a + 1) * (b + 1) / (c + 1) *
          ordinaryHypergeometric (a + 2) (b + 2) (c + 2) ((r ^ 2 : ℝ) : ℂ)))
        ((r ^ 2 : ℝ) : ℂ) := by
      have h0 := (_root_.hasDerivAt_ordinaryHypergeometric (a + 1) (b + 1) hc1
        (hx_norm r hr)).const_mul (a * b / c)
      rw [show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring,
        show c + 1 + 1 = c + 2 by ring] at h0
      exact h0.congr_of_eventuallyEq hev
    change HasDerivAt (deriv f ∘ fun x : ℝ ↦ ((x ^ 2 : ℝ) : ℂ)) _ r
    exact (hdfc.scomp r (hsq_deriv r)).congr_deriv (by rw [hdfc.deriv, smul_eq_mul])
  have hphi_deriv_ev : deriv (radialModePos α β m) =ᶠ[𝓝 r]
      fun t : ℝ ↦ (m : ℂ) * ((t : ℂ) ^ m * (t : ℂ)⁻¹) * f ((t ^ 2 : ℝ) : ℂ) +
        (2 * (t : ℂ) ^ (m + 1)) * deriv f ((t ^ 2 : ℝ) : ℂ) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with t ht
    rw [(hphi_deriv t ht).deriv]; ring
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hterm1 : HasDerivAt (fun t : ℝ ↦ (m : ℂ) * ((t : ℂ) ^ m * (t : ℂ)⁻¹))
      ((m : ℂ) * ((m : ℂ) - 1) * (r : ℂ) ^ m * ((r : ℂ) ^ 2)⁻¹) r := by
    have hinv : HasDerivAt (fun t : ℝ ↦ (t : ℂ)⁻¹) (-((r : ℂ) ^ 2)⁻¹) r := by
      simpa using (hasDerivAt_inv hr_c).comp_ofReal
    convert ((hpow_deriv r hr.1.ne').mul hinv).const_mul (m : ℂ) using 1
    field_simp [hr_c]; ring
  have hterm2 : HasDerivAt (fun t : ℝ ↦ 2 * (t : ℂ) ^ (m + 1))
      (2 * ((m : ℂ) + 1) * (r : ℂ) ^ m) r := by
    convert ((hasDerivAt_pow (m + 1) (r : ℂ)).comp_ofReal).const_mul 2 using 1
    simp [Nat.cast_add, mul_assoc]
  have hphi2 : HasDerivAt (deriv (radialModePos α β m))
      (((m : ℂ) * ((m : ℂ) - 1) * (r : ℂ) ^ m * ((r : ℂ) ^ 2)⁻¹) * f ((r ^ 2 : ℝ) : ℂ) +
        (4 * (m : ℂ) + 2) * (r : ℂ) ^ m * deriv f ((r ^ 2 : ℝ) : ℂ) +
        4 * (r : ℂ) ^ (m + 2) * deriv (deriv f) ((r ^ 2 : ℝ) : ℂ)) r := by
    have hsum := ((hterm1.mul (hf_deriv r hr)).add (hterm2.mul hf'_deriv)).congr_of_eventuallyEq
      hphi_deriv_ev
    convert hsum using 1
    rw [pow_succ (r : ℂ) (m + 1)]
    field_simp [hr_c]; ring
  rw [(hphi_deriv r hr).deriv, hphi2.deriv, radialModePos_def]
  have hode := _root_.ordinaryHypergeometric_ode a b hc (hx_norm r hr)
  change ((r ^ 2 : ℝ) : ℂ) * (1 - ((r ^ 2 : ℝ) : ℂ)) * deriv (deriv f) ((r ^ 2 : ℝ) : ℂ) +
      (c - (a + b + 1) * ((r ^ 2 : ℝ) : ℂ)) * deriv f ((r ^ 2 : ℝ) : ℂ) -
      a * b * f ((r ^ 2 : ℝ) : ℂ) = 0 at hode
  simp only [a, b, c, f, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
    Int.cast_natCast] at hode ⊢
  have hmul := congrArg ((r : ℂ) ^ m * ·) hode
  rw [mul_zero] at hmul
  rw [← hmul, show (r : ℂ) ^ (m + 1) = (r : ℂ) ^ m * (r : ℂ) from pow_succ _ _,
    show (r : ℂ) ^ (m + 2) = (r : ℂ) ^ m * (r : ℂ) ^ 2 from pow_add _ _ _]
  field_simp [hr_c]
  ring

/-- The negative-frequency radial mode `radialModeNeg α β m` solves the `-(m : ℤ)` radial ODE
on `(0, 1)`. -/
theorem radialModeNeg_ode (α β : ℂ) (m : ℕ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ((1 - r ^ 2 : ℝ) : ℂ) / 4 *
      (deriv (deriv (radialModeNeg α β m)) r + (r : ℂ)⁻¹ * deriv (radialModeNeg α β m) r -
        ((-(m : ℤ) : ℂ) ^ 2 / (r : ℂ) ^ 2) * radialModeNeg α β m r) +
      ((α + β) / 2) * (r : ℂ) * deriv (radialModeNeg α β m) r +
      ((α - β) / 2) * (-(m : ℤ) : ℂ) * radialModeNeg α β m r -
      α * β * radialModeNeg α β m r = 0 := by
  have hpos := radialModePos_ode β α m hr
  have hfun : radialModeNeg α β m = radialModePos β α m := rfl
  rw [hfun]
  linear_combination hpos

end RadialModes

/-! ### 3. Wronskian Proportionality and Global ODE Uniqueness -/

section WronskianGronwall

private noncomputable def odeP (α β : ℂ) (r : ℝ) : ℂ :=
  (r : ℂ)⁻¹ + 2 * (α + β) * (r : ℂ) / ((1 - r ^ 2 : ℝ) : ℂ)

private noncomputable def odeQ (α β : ℂ) (m : ℤ) (r : ℝ) : ℂ :=
  -((m : ℂ) ^ 2 / (r : ℂ) ^ 2) +
    4 / ((1 - r ^ 2 : ℝ) : ℂ) * (((α - β) / 2) * (m : ℂ) - α * β)

private lemma ode_normalized {α β : ℂ} {m : ℤ} {y : ℝ → ℂ} {r : ℝ}
    (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hy : ((1 - r ^ 2 : ℝ) : ℂ) / 4 *
        (deriv (deriv y) r + (r : ℂ)⁻¹ * deriv y r -
          ((m : ℂ) ^ 2 / (r : ℂ) ^ 2) * y r) +
        ((α + β) / 2) * (r : ℂ) * deriv y r +
        ((α - β) / 2) * (m : ℂ) * y r - α * β * y r = 0) :
    deriv (deriv y) r + odeP α β r * deriv y r + odeQ α β m r * y r = 0 := by
  have hr_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have h1r2_c : ((1 - r ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by nlinarith [hr.1, hr.2])
  have hy' := congrArg ((4 / ((1 - r ^ 2 : ℝ) : ℂ)) * ·) hy
  rw [mul_zero] at hy'
  rw [← hy']
  dsimp only [odeP, odeQ]
  field_simp [h1r2_c, hr_c]
  ring

private lemma continuousOn_odeP (α β : ℂ) : ContinuousOn (odeP α β) (Set.Ioo (0 : ℝ) 1) := by
  refine ContinuousOn.add
    ((Complex.ofRealCLM.continuous.continuousOn).inv₀
      fun r hr ↦ Complex.ofReal_ne_zero.mpr hr.1.ne') ?_
  exact (continuousOn_const.mul Complex.ofRealCLM.continuous.continuousOn).div
    (Complex.ofRealCLM.continuous.comp (continuous_const.sub (continuous_pow 2))).continuousOn
    fun r (hr : r ∈ Set.Ioo 0 1) ↦ Complex.ofReal_ne_zero.mpr (by nlinarith [hr.1, hr.2])

private lemma continuousOn_odeQ (α β : ℂ) (m : ℤ) :
    ContinuousOn (odeQ α β m) (Set.Ioo (0 : ℝ) 1) := by
  refine ContinuousOn.add ?_ ?_
  · exact (continuousOn_const.div (Complex.ofRealCLM.continuous.pow 2).continuousOn
      fun r (hr : r ∈ Set.Ioo 0 1) ↦ pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hr.1.ne')).neg
  · refine ContinuousOn.mul (continuousOn_const.div ?_ fun r (hr : r ∈ Set.Ioo 0 1) ↦ ?_)
      continuousOn_const
    · exact (Complex.ofRealCLM.continuous.comp
        (continuous_const.sub (continuous_pow 2))).continuousOn
    · exact Complex.ofReal_ne_zero.mpr (by nlinarith [hr.1, hr.2])

private lemma hasDerivAt_intFactor (α β : ℂ) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ (t : ℂ) * ((1 - t ^ 2 : ℝ) : ℂ) ^ (-(α + β)))
      (odeP α β r * ((r : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) ^ (-(α + β)))) r := by
  have hpos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hslit : ((1 - r ^ 2 : ℝ) : ℂ) ∈ Complex.slitPlane :=
    Complex.ofReal_mem_slitPlane.mpr hpos
  have h1r2_ne : ((1 - r ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
  have hbase : HasDerivAt (fun t : ℝ ↦ ((1 - t ^ 2 : ℝ) : ℂ)) (-2 * (r : ℂ)) r := by
    have h := (hasDerivAt_const r (1 : ℂ)).sub ((hasDerivAt_pow 2 (r : ℂ)).comp_ofReal)
    convert h using 1
    · ext t; simp [Complex.ofReal_sub, Complex.ofReal_pow]
    · ring
  have hcpow : HasDerivAt (fun t : ℝ ↦ ((1 - t ^ 2 : ℝ) : ℂ) ^ (-(α + β)))
      (-(α + β) * ((1 - r ^ 2 : ℝ) : ℂ) ^ (-(α + β) - 1) * (-2 * (r : ℂ))) r := by
    change HasDerivAt ((fun w : ℂ ↦ w ^ (-(α + β))) ∘ fun t : ℝ ↦ ((1 - t ^ 2 : ℝ) : ℂ)) _ r
    exact ((Complex.hasStrictDerivAt_cpow_const hslit).hasDerivAt.scomp r hbase).congr_deriv
      (by rw [smul_eq_mul]; ring)
  have hsub : ((1 - r ^ 2 : ℝ) : ℂ) ^ (-(α + β) - 1) =
      ((1 - r ^ 2 : ℝ) : ℂ) ^ (-(α + β)) / ((1 - r ^ 2 : ℝ) : ℂ) := by
    rw [Complex.cpow_sub _ _ h1r2_ne, Complex.cpow_one]
  refine ((hasDerivAt_id' r).ofReal_comp.mul hcpow).congr_deriv ?_
  simp only [Complex.ofReal_one, one_mul, hsub, odeP]
  field_simp [hr_ne, h1r2_ne]

private lemma wronskian_zero_of_contDiffOn {α β : ℂ} {m : ℤ} {y ψ : ℝ → ℂ}
    (hy_cd : ContDiffOn ℝ 2 y (Set.Ioo (-1 : ℝ) 1))
    (hψ_cd : ContDiffOn ℝ 2 ψ (Set.Ioo (-1 : ℝ) 1))
    (hy_ode : ∀ {r : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 →
      ((1 - r ^ 2 : ℝ) : ℂ) / 4 *
        (deriv (deriv y) r + (r : ℂ)⁻¹ * deriv y r - ((m : ℂ) ^ 2 / (r : ℂ) ^ 2) * y r) +
        ((α + β) / 2) * (r : ℂ) * deriv y r + ((α - β) / 2) * (m : ℂ) * y r - α * β * y r = 0)
    (hψ_ode : ∀ {r : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 →
      ((1 - r ^ 2 : ℝ) : ℂ) / 4 *
        (deriv (deriv ψ) r + (r : ℂ)⁻¹ * deriv ψ r - ((m : ℂ) ^ 2 / (r : ℂ) ^ 2) * ψ r) +
        ((α + β) / 2) * (r : ℂ) * deriv ψ r + ((α - β) / 2) * (m : ℂ) * ψ r - α * β * ψ r = 0) :
    ∀ r ∈ Set.Ioo (0 : ℝ) 1, ψ r * deriv y r - deriv ψ r * y r = 0 := by
  let W : ℝ → ℂ := fun r ↦ ψ r * deriv y r - deriv ψ r * y r
  let μ : ℝ → ℂ := fun r ↦ (r : ℂ) * ((1 - r ^ 2 : ℝ) : ℂ) ^ (-(α + β))
  have hy_d1_cd := contDiffOn_deriv_of_contDiffOn_two isOpen_Ioo hy_cd
  have hψ_d1_cd := contDiffOn_deriv_of_contDiffOn_two isOpen_Ioo hψ_cd
  have hμW_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (fun t ↦ μ t * W t) 0 r := by
    intro r hr
    have hr' : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
    have hy1 := ((hy_cd.contDiffAt (isOpen_Ioo.mem_nhds hr')).differentiableAt
      (by norm_num)).hasDerivAt
    have hψ1 := ((hψ_cd.contDiffAt (isOpen_Ioo.mem_nhds hr')).differentiableAt
      (by norm_num)).hasDerivAt
    have hy2 := ((hy_d1_cd.contDiffAt (isOpen_Ioo.mem_nhds hr')).differentiableAt
      one_ne_zero).hasDerivAt
    have hψ2 := ((hψ_d1_cd.contDiffAt (isOpen_Ioo.mem_nhds hr')).differentiableAt
      one_ne_zero).hasDerivAt
    have hW_deriv : HasDerivAt W (ψ r * deriv (deriv y) r - deriv (deriv ψ) r * y r) r := by
      convert (hψ1.mul hy2).sub (hψ2.mul hy1) using 1; ring
    have hW_eq : ψ r * deriv (deriv y) r - deriv (deriv ψ) r * y r = -odeP α β r * W r := by
      dsimp only [W]
      linear_combination ψ r * ode_normalized hr (hy_ode hr) - y r * ode_normalized hr (hψ_ode hr)
    convert (hasDerivAt_intFactor α β hr).mul hW_deriv using 1
    rw [hW_eq]; ring
  obtain ⟨C, hC⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr ↦ (hμW_deriv r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hμW_deriv r hr).deriv)
  have hW_cont0 : ContinuousAt W 0 := by
    have h0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by norm_num, zero_lt_one⟩
    exact (((hψ_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0)).mul
      (hy_d1_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0))).sub
      ((hψ_d1_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0)).mul
      (hy_cd.continuousOn.continuousAt (isOpen_Ioo.mem_nhds h0))))
  have hμ_cont0 : ContinuousAt μ 0 := by
    have h1r2_cont : ContinuousAt (fun t : ℝ ↦ ((1 - t ^ 2 : ℝ) : ℂ)) 0 :=
      (Complex.ofRealCLM.continuous.comp (continuous_const.sub (continuous_pow 2))).continuousAt
    have hcpow_cont : ContinuousAt (fun t : ℝ ↦ ((1 - t ^ 2 : ℝ) : ℂ) ^ (-(α + β))) 0 :=
      ((Complex.hasStrictDerivAt_cpow_const (by simp)).hasDerivAt.continuousAt).comp h1r2_cont
    exact Complex.ofRealCLM.continuous.continuousAt.mul hcpow_cont
  have hlim0 : Tendsto (fun t ↦ μ t * W t) (𝓝[>] 0) (𝓝 0) := by
    have hμ0 : μ 0 = 0 := by simp [μ]
    have hlim0' : Tendsto (fun t ↦ μ t * W t) (𝓝[>] 0) (𝓝 (μ 0 * W 0)) :=
      (hμ_cont0.mul hW_cont0).tendsto.mono_left nhdsWithin_le_nhds
    simpa [hμ0] using hlim0'
  have hlimC : Tendsto (fun t ↦ μ t * W t) (𝓝[>] 0) (𝓝 C) :=
    tendsto_const_nhds.congr' (eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun r hr ↦
      (hC r hr).symm)
  have hC0 : C = 0 := tendsto_nhds_unique hlimC hlim0
  intro r hr
  have hμW0 : μ r * W r = 0 := (hC r hr).trans hC0
  have hμ_ne : μ r ≠ 0 := by
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.1.ne'
    have h1r2_ne : ((1 - r ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (by nlinarith [hr.1, hr.2])
    exact mul_ne_zero hr_ne (Complex.cpow_ne_zero_iff.mpr (Or.inl h1r2_ne))
  exact (mul_eq_zero.mp hμW0).resolve_left hμ_ne

private lemma gronwall_ode_zero {α β : ℂ} {m : ℤ} {h : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (ha_mem : a ∈ Set.Ioo (0 : ℝ) 1) (hb_mem : b ∈ Set.Ioo (0 : ℝ) 1)
    (hh_cd : ContDiffOn ℝ 2 h (Set.Ioo (0 : ℝ) 1))
    (hh_ode : ∀ {r : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 →
      ((1 - r ^ 2 : ℝ) : ℂ) / 4 *
        (deriv (deriv h) r + (r : ℂ)⁻¹ * deriv h r - ((m : ℂ) ^ 2 / (r : ℂ) ^ 2) * h r) +
        ((α + β) / 2) * (r : ℂ) * deriv h r + ((α - β) / 2) * (m : ℂ) * h r - α * β * h r = 0)
    (ha0 : h a = 0) (hda0 : deriv h a = 0) : h b = 0 := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · exact ha0
  have hIcc_sub : Set.Icc a b ⊆ Set.Ioo (0 : ℝ) 1 :=
    fun t ht ↦ ⟨lt_of_lt_of_le ha_mem.1 ht.1, lt_of_le_of_lt ht.2 hb_mem.2⟩
  obtain ⟨MP, hMP⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_odeP α β).mono hIcc_sub)
  obtain ⟨MQ, hMQ⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_odeQ α β m).mono hIcc_sub)
  let MP' : ℝ := max MP 0
  let MQ' : ℝ := max MQ 0
  let K : ℝ := 1 + 2 * MP' + MQ'
  have hh_d1_cd := contDiffOn_deriv_of_contDiffOn_two isOpen_Ioo hh_cd
  let E : ℝ → ℝ := fun t ↦ ‖h t‖ ^ 2 + ‖deriv h t‖ ^ 2
  let G : ℝ → ℝ := fun t ↦ Real.exp (-K * t) * E t
  have hE_deriv : ∀ t ∈ Set.Ioo a b, HasDerivAt E
      (2 * @inner ℝ ℂ _ (h t) (deriv h t) +
        2 * @inner ℝ ℂ _ (deriv h t) (deriv (deriv h) t)) t := by
    intro t ht
    have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := hIcc_sub (Set.Ioo_subset_Icc_self ht)
    have h1 := ((hh_cd.contDiffAt (isOpen_Ioo.mem_nhds ht_oo)).differentiableAt
      (by norm_num)).hasDerivAt
    have h2 := ((hh_d1_cd.contDiffAt (isOpen_Ioo.mem_nhds ht_oo)).differentiableAt
      one_ne_zero).hasDerivAt
    exact h1.norm_sq.add h2.norm_sq
  have hG_cont : ContinuousOn G (Set.Icc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (((hh_cd.continuousOn.mono hIcc_sub).norm.pow 2).add
        ((hh_d1_cd.continuousOn.mono hIcc_sub).norm.pow 2))
  have hG_deriv : ∀ t ∈ interior (Set.Icc a b),
      HasDerivWithinAt G
        (Real.exp (-K * t) * ((2 * @inner ℝ ℂ _ (h t) (deriv h t) +
          2 * @inner ℝ ℂ _ (deriv h t) (deriv (deriv h) t)) - K * E t))
        (interior (Set.Icc a b)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have hexp : HasDerivAt (fun x : ℝ ↦ Real.exp (-K * x)) (-K * Real.exp (-K * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-K)).exp
    convert (hexp.mul (hE_deriv t ht)).hasDerivWithinAt using 1; ring
  have hG_anti : AntitoneOn G (Set.Icc a b) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hG_cont hG_deriv fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have ht_cc : t ∈ Set.Icc a b := Set.Ioo_subset_Icc_self ht
    have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := hIcc_sub ht_cc
    have h_cs1 : 2 * @inner ℝ ℂ _ (h t) (deriv h t) ≤ ‖h t‖ ^ 2 + ‖deriv h t‖ ^ 2 := by
      have h1 := real_inner_le_norm (h t) (deriv h t)
      nlinarith [sq_nonneg (‖h t‖ - ‖deriv h t‖)]
    have h2nd : deriv (deriv h) t = -(odeP α β t * deriv h t + odeQ α β m t * h t) :=
      eq_neg_of_add_eq_zero_left (by linear_combination ode_normalized ht_oo (hh_ode ht_oo))
    have h2nd_norm : ‖deriv (deriv h) t‖ ≤ MP' * ‖deriv h t‖ + MQ' * ‖h t‖ := by
      rw [h2nd, norm_neg]
      calc ‖odeP α β t * deriv h t + odeQ α β m t * h t‖
          ≤ ‖odeP α β t‖ * ‖deriv h t‖ + ‖odeQ α β m t‖ * ‖h t‖ := by
              simpa [norm_mul] using norm_add_le (odeP α β t * deriv h t) (odeQ α β m t * h t)
        _ ≤ MP' * ‖deriv h t‖ + MQ' * ‖h t‖ := by
            gcongr
            · exact (hMP t ht_cc).trans (le_max_left _ _)
            · exact (hMQ t ht_cc).trans (le_max_left _ _)
    have h_cs2 : 2 * @inner ℝ ℂ _ (deriv h t) (deriv (deriv h) t) ≤
        2 * MP' * ‖deriv h t‖ ^ 2 + MQ' * (‖h t‖ ^ 2 + ‖deriv h t‖ ^ 2) := by
      have h1 := real_inner_le_norm (deriv h t) (deriv (deriv h) t)
      have h2 : 2 * ‖deriv h t‖ * ‖deriv (deriv h) t‖ ≤
          2 * ‖deriv h t‖ * (MP' * ‖deriv h t‖ + MQ' * ‖h t‖) := by gcongr
      have h3 : 2 * ‖deriv h t‖ * ‖h t‖ ≤ ‖h t‖ ^ 2 + ‖deriv h t‖ ^ 2 := by
        nlinarith [sq_nonneg (‖h t‖ - ‖deriv h t‖)]
      have hMQ_nn : 0 ≤ MQ' := le_max_right _ _
      nlinarith
    have hle : 2 * @inner ℝ ℂ _ (h t) (deriv h t) +
        2 * @inner ℝ ℂ _ (deriv h t) (deriv (deriv h) t) ≤ K * E t := by
      have hMP_nn : 0 ≤ MP' := le_max_right _ _
      dsimp only [E, K]
      nlinarith [sq_nonneg ‖h t‖, sq_nonneg ‖deriv h t‖]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr hle)
  have hGb_le : G b ≤ G a := hG_anti (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab) hab
  have hGa0 : G a = 0 := by simp [G, E, ha0, hda0]
  rw [hGa0] at hGb_le
  have hEb_nonpos : E b ≤ 0 := by
    by_contra hpos; push Not at hpos; linarith [mul_pos (Real.exp_pos (-K * b)) hpos]
  have hhb_sq : ‖h b‖ ^ 2 ≤ 0 := by
    have : 0 ≤ ‖deriv h b‖ ^ 2 := sq_nonneg _; dsimp only [E] at hEb_nonpos; linarith
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg (h b)])

/-- Every `(α, β)`-harmonic function `u` has positive-frequency angular Fourier coefficients
proportional to `radialModePos α β m` on all of `(0, 1)`. -/
theorem angFourierCoeff_eq_mul_radialModePos {α β : ℂ} {u : ℂ → ℂ}
    (hu : IsAlphaBetaHarmonic α β u) (m : ℕ) :
    ∃ c : ℂ, ∀ {r : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 →
      angFourierCoeff u (m : ℤ) r = c * radialModePos α β m r := by
  let y : ℝ → ℂ := angFourierCoeff u (m : ℤ)
  let ψ : ℝ → ℂ := radialModePos α β m
  let F : ℝ → ℂ := fun r ↦
    ordinaryHypergeometric (-α) ((m : ℂ) - β) ((m : ℂ) + 1) ((r ^ 2 : ℝ) : ℂ)
  have hF0 : F 0 = 1 := by simp [F, ordinaryHypergeometric_zero]
  have hF_cont : ContinuousAt F 0 := by
    have hF_cd : ContDiffOn ℝ 2
        (ordinaryHypergeometric (-α) ((m : ℂ) - β) ((m : ℂ) + 1)) (Metric.ball (0 : ℂ) 1) := by
      intro z hz
      have ha := (TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ (-α) ((m : ℂ) - β) ((m : ℂ) + 1)
        z hz).restrictScalars (𝕜 := ℝ)
      exact (ha.contDiffAt.of_le le_top).contDiffWithinAt
    have hsq : ContinuousAt (fun r : ℝ ↦ ((r ^ 2 : ℝ) : ℂ)) 0 :=
      (Complex.ofRealCLM.continuous.comp (continuous_pow 2)).continuousAt
    exact (hF_cd.continuousOn.continuousAt (isOpen_ball.mem_nhds (by simp))).comp hsq
  have hev_ne : ∀ᶠ r in 𝓝 (0 : ℝ), F r ≠ 0 :=
    hF_cont.eventually_ne (by rw [hF0]; exact one_ne_zero)
  rw [Metric.eventually_nhds_iff] at hev_ne
  obtain ⟨δ, hδ_pos, hδ_ne⟩ := hev_ne
  let r₀ : ℝ := min δ 1
  have hr₀_pos : 0 < r₀ := lt_min hδ_pos zero_lt_one
  have hr₀_le1 : r₀ ≤ 1 := min_le_right δ 1
  have hψ_ne : ∀ r ∈ Set.Ioo (0 : ℝ) r₀, ψ r ≠ 0 := by
    intro r hr
    have hdist : dist r 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr.1]
      exact hr.2.trans_le (min_le_left δ 1)
    exact mul_ne_zero (pow_ne_zero m (Complex.ofReal_ne_zero.mpr hr.1.ne')) (hδ_ne hdist)
  have hy_cd := contDiffOn_angFourierCoeff_Ioo_neg_one_one hu.contDiffOn (m : ℤ)
  have hψ_cd := contDiffOn_radialModePos α β m
  have hW0 := wronskian_zero_of_contDiffOn hy_cd hψ_cd
    (fun {r} hr ↦ angFourierCoeff_ode hu (m : ℤ) hr)
    (fun {r} hr ↦ radialModePos_ode α β m hr)
  have hdiv_deriv : ∀ r ∈ Set.Ioo (0 : ℝ) r₀, HasDerivAt (fun t ↦ y t / ψ t) 0 r := by
    intro r hr
    have hr' : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2.trans_le hr₀_le1⟩
    have hr01 : r ∈ Set.Ioo (0 : ℝ) 1 := ⟨hr.1, hr.2.trans_le hr₀_le1⟩
    have hy_d := ((hy_cd.contDiffAt (isOpen_Ioo.mem_nhds hr')).differentiableAt
      (by norm_num)).hasDerivAt
    have hψ_d := ((hψ_cd.contDiffAt (isOpen_Ioo.mem_nhds hr')).differentiableAt
      (by norm_num)).hasDerivAt
    have hw : ψ r * deriv y r - deriv ψ r * y r = 0 := hW0 r hr01
    have hnum0 : deriv y r * ψ r - y r * deriv ψ r = 0 := by
      dsimp only [y, ψ] at hw ⊢; linear_combination hw
    convert hy_d.div hψ_d (hψ_ne r hr) using 1
    rw [hnum0, zero_div]
  obtain ⟨c, hc⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun r hr ↦ (hdiv_deriv r hr).differentiableAt.differentiableWithinAt)
    (fun r hr ↦ (hdiv_deriv r hr).deriv)
  refine ⟨c, fun {r} hr ↦ ?_⟩
  rcases lt_or_ge r r₀ with hlt | hge
  · have hmem : r ∈ Set.Ioo (0 : ℝ) r₀ := ⟨hr.1, hlt⟩
    exact (div_eq_iff (hψ_ne r hmem)).mp (hc r hmem)
  · let h : ℝ → ℂ := fun t ↦ y t - c * ψ t
    have hh_loc : ∀ t ∈ Set.Ioo (0 : ℝ) r₀, h t = 0 := fun t ht ↦ by
      have hmul : y t = c * ψ t := (div_eq_iff (hψ_ne t ht)).mp (hc t ht)
      simp [h, hmul]
    let a : ℝ := r₀ / 2
    have ha_mem : a ∈ Set.Ioo (0 : ℝ) r₀ := ⟨half_pos hr₀_pos, half_lt_self hr₀_pos⟩
    have ha_mem01 : a ∈ Set.Ioo (0 : ℝ) 1 := ⟨ha_mem.1, ha_mem.2.trans_le hr₀_le1⟩
    have hda0 : deriv h a = 0 := by
      have hev : h =ᶠ[𝓝 a] 0 :=
        eventually_of_mem (isOpen_Ioo.mem_nhds ha_mem) fun t ht ↦ hh_loc t ht
      rw [hev.deriv_eq]; simp
    have hh_cd : ContDiffOn ℝ 2 h (Set.Ioo (0 : ℝ) 1) :=
      (hy_cd.mono (Set.Ioo_subset_Ioo_left (by norm_num))).sub
        (contDiffOn_const.mul (hψ_cd.mono (Set.Ioo_subset_Ioo_left (by norm_num))))
    have hy_d1_cd := contDiffOn_deriv_of_contDiffOn_two isOpen_Ioo hy_cd
    have hψ_d1_cd := contDiffOn_deriv_of_contDiffOn_two isOpen_Ioo hψ_cd
    have hh_ode : ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
        ((1 - t ^ 2 : ℝ) : ℂ) / 4 *
          (deriv (deriv h) t + (t : ℂ)⁻¹ * deriv h t - (((m : ℤ) : ℂ) ^ 2 / (t : ℂ) ^ 2) * h t) +
          ((α + β) / 2) * (t : ℂ) * deriv h t + ((α - β) / 2) * (m : ℤ) * h t -
          α * β * h t = 0 := by
      intro t ht
      have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
      have hd1_ev : ∀ x ∈ Set.Ioo (-1 : ℝ) 1, deriv h x = deriv y x - c * deriv ψ x := fun x hx ↦ by
        exact (deriv_fun_sub ((hy_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt
          (by norm_num)) (((hψ_cd.contDiffAt (isOpen_Ioo.mem_nhds hx)).differentiableAt
          (by norm_num)).const_mul c)).trans (by rw [deriv_const_mul_field])
      have hd2_eq : deriv (deriv h) t = deriv (deriv y) t - c * deriv (deriv ψ) t := by
        have hev : deriv h =ᶠ[𝓝 t] fun x ↦ deriv y x - c * deriv ψ x :=
          eventually_of_mem (isOpen_Ioo.mem_nhds ht') hd1_ev
        rw [hev.deriv_eq, deriv_fun_sub
          ((hy_d1_cd.contDiffAt (isOpen_Ioo.mem_nhds ht')).differentiableAt one_ne_zero)
          (((hψ_d1_cd.contDiffAt (isOpen_Ioo.mem_nhds ht')).differentiableAt
            one_ne_zero).const_mul c), deriv_const_mul_field]
      rw [hd1_ev t ht', hd2_eq]
      dsimp only [h]
      linear_combination angFourierCoeff_ode hu (m : ℤ) ht - c * radialModePos_ode α β m ht
    exact sub_eq_zero.mp (gronwall_ode_zero ((half_lt_self hr₀_pos).le.trans hge) ha_mem01 hr
      hh_cd hh_ode (hh_loc a ha_mem) hda0)

/-- Every `(α, β)`-harmonic function `u` has negative-frequency angular Fourier coefficients
proportional to `radialModeNeg α β m` on all of `(0, 1)`. -/
theorem angFourierCoeff_eq_mul_radialModeNeg {α β : ℂ} {u : ℂ → ℂ}
    (hu : IsAlphaBetaHarmonic α β u) (m : ℕ) :
    ∃ c : ℂ, ∀ {r : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 →
      angFourierCoeff u (-(m : ℤ)) r = c * radialModeNeg α β m r := by
  have hv : IsAlphaBetaHarmonic (star β) (star α) (fun z ↦ star (u z)) :=
    IsAlphaBetaHarmonic.conj.mpr hu
  obtain ⟨d, hd⟩ := angFourierCoeff_eq_mul_radialModePos hv m
  refine ⟨star d, fun {r} hr ↦ ?_⟩
  have h1 := congrArg star (hd hr)
  have hr' : r ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hr.1], hr.2⟩
  rw [star_mul, mul_comm (star _), star_radialModePos α β m hr'] at h1
  have hconj := angFourierCoeff_conj u (-(m : ℤ)) r
  simp only [neg_neg] at hconj
  have h2 := congrArg star hconj
  rw [star_star] at h2
  exact h2.symm.trans h1

end WronskianGronwall

/-! ### 4. Radial Mode Asymptotics and Coefficient Growth -/

section AsymptoticsAndGrowth

private lemma ascPochhammer_eval_nonneg {x : ℝ} (hx : 0 ≤ x) (j : ℕ) :
    0 ≤ (ascPochhammer ℝ j).eval x := by
  induction j with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval]; exact mul_nonneg ih (by positivity)

private lemma norm_ascPochhammer_eval_neg_le (α : ℂ) (j : ℕ) :
    ‖(ascPochhammer ℂ j).eval (-α)‖ ≤ (ascPochhammer ℝ j).eval ‖α‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, norm_mul]
    have h1 : ‖-α + (j : ℂ)‖ ≤ ‖α‖ + (j : ℝ) := by
      calc ‖-α + (j : ℂ)‖ ≤ ‖-α‖ + ‖(j : ℂ)‖ := norm_add_le _ _
        _ = ‖α‖ + (j : ℝ) := by simp
    exact mul_le_mul ih h1 (norm_nonneg _) (ascPochhammer_eval_nonneg (norm_nonneg α) j)

private lemma norm_ascPochhammer_ratio_le (β : ℂ) (m j : ℕ) :
    ‖(ascPochhammer ℂ j).eval ((m : ℂ) - β) / (ascPochhammer ℂ j).eval ((m : ℂ) + 1)‖ ≤
      (ascPochhammer ℝ j).eval (‖β‖ + 2) / (j ! : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      Nat.factorial_succ, Nat.cast_mul, ← div_mul_div_comm, norm_mul]
    have hden_pos : (0 : ℝ) < (m : ℝ) + 1 + (j : ℝ) := by positivity
    have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    have hstep : ‖((m : ℂ) - β + (j : ℂ)) / ((m : ℂ) + 1 + (j : ℂ))‖ ≤
        (‖β‖ + 2 + (j : ℝ)) / ((j : ℝ) + 1) := by
      have hden_eq : ‖(m : ℂ) + 1 + (j : ℂ)‖ = (m : ℝ) + 1 + (j : ℝ) := by
        rw [show (m : ℂ) + 1 + (j : ℂ) = (((m : ℝ) + 1 + (j : ℝ) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
      rw [norm_div, hden_eq]
      have hnum : ‖(m : ℂ) - β + (j : ℂ)‖ ≤ ((m : ℝ) + 1 + (j : ℝ)) + (‖β‖ + 1) := by
        rw [show (m : ℂ) - β + (j : ℂ) = (((m : ℝ) + 1 + (j : ℝ) : ℝ) : ℂ) - (β + 1) by
          push_cast; ring]
        calc ‖(((m : ℝ) + 1 + (j : ℝ) : ℝ) : ℂ) - (β + 1)‖
            ≤ ‖(((m : ℝ) + 1 + (j : ℝ) : ℝ) : ℂ)‖ + ‖β + 1‖ := norm_sub_le _ _
          _ ≤ ((m : ℝ) + 1 + (j : ℝ)) + (‖β‖ + 1) := by
              rw [Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
              gcongr; exact (norm_add_le β 1).trans (by simp)
      have hdiv1 : ‖(m : ℂ) - β + (j : ℂ)‖ / ((m : ℝ) + 1 + (j : ℝ)) ≤
          1 + (‖β‖ + 1) / ((m : ℝ) + 1 + (j : ℝ)) := by
        rw [div_le_iff₀ hden_pos, add_mul, one_mul, div_mul_cancel₀ _ hden_pos.ne']; exact hnum
      have hden_ge : (j : ℝ) + 1 ≤ (m : ℝ) + 1 + (j : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
      calc ‖(m : ℂ) - β + (j : ℂ)‖ / ((m : ℝ) + 1 + (j : ℝ))
          ≤ 1 + (‖β‖ + 1) / ((m : ℝ) + 1 + (j : ℝ)) := hdiv1
        _ ≤ 1 + (‖β‖ + 1) / ((j : ℝ) + 1) := by gcongr
        _ = (‖β‖ + 2 + (j : ℝ)) / ((j : ℝ) + 1) := by field_simp [hj_pos.ne']; ring
    have hrhs_eq : (ascPochhammer ℝ j).eval (‖β‖ + 2) / (j ! : ℝ) *
        ((‖β‖ + 2 + (j : ℝ)) / ((j : ℝ) + 1)) =
        (ascPochhammer ℝ j).eval (‖β‖ + 2) * (‖β‖ + 2 + (j : ℝ)) /
          (((j + 1 : ℕ) : ℝ) * (j ! : ℝ)) := by
      have hne1 : ((j + 1 : ℕ) : ℝ) * (j ! : ℝ) ≠ 0 := by positivity
      have hne2 : (j ! : ℝ) ≠ 0 := by positivity
      have hne3 : (j : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne1, hne2, hne3]
      push_cast; ring
    have hmul := mul_le_mul ih hstep (norm_nonneg _)
      (div_nonneg (ascPochhammer_eval_nonneg (by positivity) j) (Nat.cast_nonneg _))
    rwa [hrhs_eq] at hmul

private lemma tendsto_ascPochhammer_ratio_atTop (β : ℂ) (j : ℕ) :
    Tendsto (fun m : ℕ ↦
      (ascPochhammer ℂ j).eval ((m : ℂ) - β) / (ascPochhammer ℂ j).eval ((m : ℂ) + 1))
      atTop (𝓝 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    simp_rw [ascPochhammer_succ_eval, ← div_mul_div_comm]
    have hstep : Tendsto (fun m : ℕ ↦ ((m : ℂ) - β + (j : ℂ)) / ((m : ℂ) + 1 + (j : ℂ)))
        atTop (𝓝 1) := by
      rw [show (fun m : ℕ ↦ ((m : ℂ) - β + (j : ℂ)) / ((m : ℂ) + 1 + (j : ℂ))) =
          fun m : ℕ ↦ 1 - (β + 1) / ((m : ℂ) + 1 + (j : ℂ)) from funext fun m ↦ by
        have hne : (m : ℂ) + 1 + (j : ℂ) ≠ 0 := by norm_cast; omega
        field_simp [hne]; ring]
      have hdiv0 : Tendsto (fun m : ℕ ↦ (β + 1) / ((m : ℂ) + 1 + (j : ℂ))) atTop (𝓝 0) := by
        have hnorm : (fun m : ℕ ↦ ‖(β + 1) / ((m : ℂ) + 1 + (j : ℂ))‖) =
            fun m : ℕ ↦ ‖β + 1‖ / ((m : ℝ) + 1 + (j : ℝ)) := funext fun m ↦ by
          rw [norm_div, show (m : ℂ) + 1 + (j : ℂ) = (((m : ℝ) + 1 + (j : ℝ) : ℝ) : ℂ) by
            push_cast; ring, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        rw [tendsto_zero_iff_norm_tendsto_zero, hnorm]
        exact tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add
            tendsto_const_nhds)
      simpa using tendsto_const_nhds.sub hdiv0
    simpa using ih.mul hstep

/-- As `m → ∞`, `₂F₁(-α, m - β; m + 1; r^2) → (1 - r^2)^α` for `0 ≤ r < 1`. -/
theorem tendsto_ordinaryHypergeometric_mode_atTop (α β : ℂ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Filter.Tendsto
      (fun m : ℕ ↦
        ordinaryHypergeometric (-α) ((m : ℂ) - β) ((m : ℂ) + 1) ((r ^ 2 : ℝ) : ℂ))
      Filter.atTop (𝓝 (((1 - r ^ 2 : ℝ) : ℂ) ^ α)) := by
  have hr2_lt : r ^ 2 < 1 := by nlinarith
  have hr2_norm : ‖((r ^ 2 : ℝ) : ℂ)‖ < 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]; exact hr2_lt
  have hr2_norm_real : ‖r ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg r)]; exact hr2_lt
  let f : ℕ → ℕ → ℂ := fun m j ↦
    ordinaryHypergeometricCoefficient (-α) ((m : ℂ) - β) ((m : ℂ) + 1) j * ((r ^ 2 : ℝ) : ℂ) ^ j
  let g : ℕ → ℂ := fun j ↦
    (ascPochhammer ℂ j).eval (-α) / (j ! : ℂ) * ((r ^ 2 : ℝ) : ℂ) ^ j
  let bound : ℕ → ℝ := fun j ↦
    ordinaryHypergeometricCoefficient ‖α‖ (‖β‖ + 2) (1 : ℝ) j * (r ^ 2) ^ j
  have hsum_bound : Summable bound :=
    (_root_.hasSum_ordinaryHypergeometric ‖α‖ (‖β‖ + 2) (1 : ℝ) hr2_norm_real).summable
  have h_lim : ∀ j : ℕ, Tendsto (fun m : ℕ ↦ f m j) atTop (𝓝 (g j)) := by
    intro j
    have hrew : ∀ m : ℕ, f m j =
        ((ascPochhammer ℂ j).eval (-α) / (j ! : ℂ) * ((r ^ 2 : ℝ) : ℂ) ^ j) *
          ((ascPochhammer ℂ j).eval ((m : ℂ) - β) / (ascPochhammer ℂ j).eval ((m : ℂ) + 1)) := by
      intro m; simp only [f, ordinaryHypergeometricCoefficient]; ring
    simp_rw [hrew]
    simpa [g] using tendsto_const_nhds.mul (tendsto_ascPochhammer_ratio_atTop β j)
  have h_bound : ∀ᶠ m in atTop, ∀ j : ℕ, ‖f m j‖ ≤ bound j := by
    refine Eventually.of_forall fun m j ↦ ?_
    have hfac_pos : (0 : ℝ) < j ! := Nat.cast_pos.mpr j.factorial_pos
    have hrew_f : ‖f m j‖ =
        (‖(ascPochhammer ℂ j).eval (-α)‖ / (j ! : ℝ)) *
          ‖(ascPochhammer ℂ j).eval ((m : ℂ) - β) / (ascPochhammer ℂ j).eval ((m : ℂ) + 1)‖ *
          (r ^ 2) ^ j := by
      simp only [f, ordinaryHypergeometricCoefficient, norm_mul, norm_pow, norm_inv,
        Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0, norm_div]
      ring
    have hrew_b : bound j =
        ((ascPochhammer ℝ j).eval ‖α‖ / (j ! : ℝ)) *
          ((ascPochhammer ℝ j).eval (‖β‖ + 2) / (j ! : ℝ)) * (r ^ 2) ^ j := by
      simp only [bound, ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]; ring
    rw [hrew_f, hrew_b]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (sq_nonneg r) j)
    exact mul_le_mul
      (div_le_div_of_nonneg_right (norm_ascPochhammer_eval_neg_le α j) hfac_pos.le)
      (norm_ascPochhammer_ratio_le β m j)
      (norm_nonneg _)
      (div_nonneg (ascPochhammer_eval_nonneg (norm_nonneg α) j) hfac_pos.le)
  have ht := tendsto_tsum_of_dominated_convergence hsum_bound h_lim h_bound
  have hg_sum : (∑' j : ℕ, g j) = ((1 - r ^ 2 : ℝ) : ℂ) ^ α := by
    simpa [g, Complex.ofReal_sub, Complex.ofReal_one] using
      (hasSum_one_sub_cpow_neg (-α) hr2_norm).tsum_eq
  rw [hg_sum] at ht
  exact ht.congr fun m ↦
    (_root_.hasSum_ordinaryHypergeometric (-α) ((m : ℂ) - β) ((m : ℂ) + 1) hr2_norm).tsum_eq

private lemma norm_angFourierCoeff_le_of_continuousOn {u : ℂ → ℂ}
    (hu : ContinuousOn u (Metric.ball (0 : ℂ) 1)) {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℤ, ‖angFourierCoeff u m r‖ ≤ M := by
  have hcont : Continuous (fun θ : ℝ ↦ u (circlePt r θ)) :=
    hu.comp_continuous (continuous_const.mul continuous_circleUnit)
      fun θ ↦ circlePt_mem_ball ⟨by linarith [hr.1], hr.2⟩ θ
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hcont.continuousOn : ContinuousOn (fun θ ↦ u (circlePt r θ)) (Set.Icc 0 (2 * Real.pi)))
  refine ⟨max M 0, le_max_right _ _, fun m ↦ ?_⟩
  rw [angFourierCoeff_def, Complex.real_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
  have hbound_int :
      ‖∫ θ in (0 : ℝ)..2 * Real.pi, fourierChar m θ * u (circlePt r θ)‖ ≤
        max M 0 * |2 * Real.pi - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun θ hθ ↦ ?_
    rw [Set.uIoc_of_le Real.two_pi_pos.le] at hθ
    rw [norm_mul, fourierChar, show -(m : ℂ) * (θ : ℂ) * Complex.I =
      (((-(m : ℝ) * θ : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
    exact (hM θ (Set.Ioc_subset_Icc_self hθ)).trans (le_max_left _ _)
  calc (2 * Real.pi)⁻¹ * ‖∫ θ in (0 : ℝ)..2 * Real.pi, fourierChar m θ * u (circlePt r θ)‖
      ≤ (2 * Real.pi)⁻¹ * (max M 0 * |2 * Real.pi - 0|) :=
        mul_le_mul_of_nonneg_left hbound_int (inv_nonneg.mpr Real.two_pi_pos.le)
    _ = max M 0 := by rw [sub_zero, abs_of_pos Real.two_pi_pos]; field_simp [Real.two_pi_pos.ne']

private lemma coeff_growth_from_radial_eq {α β : ℂ} {u : ℂ → ℂ}
    (hu : ContinuousOn u (Metric.ball (0 : ℂ) 1)) (c : ℕ → ℂ)
    (hc : ∀ (m : ℕ) {r : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 →
      angFourierCoeff u (m : ℤ) r = c m * radialModePos α β m r)
    {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ‖c m‖ * r ^ m ≤ C := by
  obtain ⟨M, _, hM⟩ := norm_angFourierCoeff_le_of_continuousOn hu hr
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith [hr.1, hr.2]
  have hL_ne : ((1 - r ^ 2 : ℝ) : ℂ) ^ α ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr h1r2_pos.ne'))
  set L : ℝ := ‖((1 - r ^ 2 : ℝ) : ℂ) ^ α‖
  have hL_pos : 0 < L := norm_pos_iff.mpr hL_ne
  have hlim := tendsto_norm.comp (tendsto_ordinaryHypergeometric_mode_atTop α β hr.1.le hr.2)
  rw [Metric.tendsto_nhds] at hlim
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim (L / 2) (half_pos hL_pos))
  let C_tail : ℝ := 2 * M / L
  let C_head : ℝ := ∑ m ∈ Finset.range N, ‖c m‖ * r ^ m
  refine ⟨max C_tail C_head, le_trans (by positivity) (le_max_left _ _), fun m ↦ ?_⟩
  by_cases hm : N ≤ m
  · have hdist := hN m hm
    dsimp only [Function.comp_def] at hdist
    rw [Real.dist_eq, abs_lt] at hdist
    have hF_ge : L / 2 ≤ ‖ordinaryHypergeometric (-α) ((m : ℂ) - β) ((m : ℂ) + 1)
        ((r ^ 2 : ℝ) : ℂ)‖ := by linarith [hdist.1]
    have hnorm_eq : ‖angFourierCoeff u (m : ℤ) r‖ =
        ‖c m‖ * r ^ m * ‖ordinaryHypergeometric (-α) ((m : ℂ) - β) ((m : ℂ) + 1)
          ((r ^ 2 : ℝ) : ℂ)‖ := by
      rw [hc m hr, radialModePos_def, norm_mul, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hr.1.le, mul_assoc]
    have hle_M : ‖c m‖ * r ^ m * (L / 2) ≤ M := by
      calc ‖c m‖ * r ^ m * (L / 2)
          ≤ ‖c m‖ * r ^ m * ‖ordinaryHypergeometric (-α) ((m : ℂ) - β) ((m : ℂ) + 1)
              ((r ^ 2 : ℝ) : ℂ)‖ :=
            mul_le_mul_of_nonneg_left hF_ge (mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le m))
        _ = ‖angFourierCoeff u (m : ℤ) r‖ := hnorm_eq.symm
        _ ≤ M := hM (m : ℤ)
    have hle_tail : ‖c m‖ * r ^ m ≤ C_tail := by rw [le_div_iff₀ hL_pos]; linarith
    exact hle_tail.trans (le_max_left _ _)
  · push Not at hm
    exact (Finset.single_le_sum (fun k _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le k))
      (Finset.mem_range.mpr hm)).trans (le_max_right _ _)

/-- **Converse radial-mode expansion and growth bound for `(α, β)`-harmonic functions**:
every `(α, β)`-harmonic function `u` on the open unit disk has unique-per-mode complex coefficients
`c : ℤ → ℂ` such that on every concentric circle `|z| = r` (`r ∈ (0, 1)`), the angular Fourier
coefficients of `u` match `c m * radialModePos α β m r` (`m ≥ 0`) and
`c (-m) * radialModeNeg α β m r` (`m ≥ 1`), and `‖c m‖ * r ^ m.natAbs` is uniformly bounded in
`m : ℤ` for every `r ∈ (0, 1)`. -/
theorem exists_angFourierCoeff_eq_radialMode {α β : ℂ} {u : ℂ → ℂ}
    (hu : IsAlphaBetaHarmonic α β u) :
    ∃ c : ℤ → ℂ,
      (∀ r ∈ Set.Ioo (0 : ℝ) 1, ∃ C ≥ 0, ∀ m : ℤ, ‖c m‖ * r ^ m.natAbs ≤ C) ∧
      (∀ (m : ℕ) {r : ℝ}, r ∈ Set.Ioo (0 : ℝ) 1 →
        angFourierCoeff u (m : ℤ) r = c (m : ℤ) * radialModePos α β m r) ∧
      (∀ (m : ℕ) {r : ℝ}, 1 ≤ m → r ∈ Set.Ioo (0 : ℝ) 1 →
        angFourierCoeff u (-(m : ℤ)) r = c (-(m : ℤ)) * radialModeNeg α β m r) := by
  classical
  choose c_pos hc_pos using fun m : ℕ ↦ angFourierCoeff_eq_mul_radialModePos hu m
  choose c_neg hc_neg using fun m : ℕ ↦ angFourierCoeff_eq_mul_radialModeNeg hu m
  let c : ℤ → ℂ := fun m ↦ if 0 ≤ m then c_pos m.natAbs else c_neg m.natAbs
  have hc_pos_val : ∀ m : ℕ, c (m : ℤ) = c_pos m := fun m ↦ by simp [c]
  have hc_neg_val : ∀ m : ℕ, 1 ≤ m → c (-(m : ℤ)) = c_neg m := fun m hm ↦ by
    have hm_ne : m ≠ 0 := by omega
    simp [c, hm_ne]
  refine ⟨c, ?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨C₁, hC₁_nn, hC₁⟩ := coeff_growth_from_radial_eq hu.continuousOn c_pos
      (fun m {t} ht ↦ hc_pos m ht) hr
    have hv : IsAlphaBetaHarmonic (star β) (star α) (fun z ↦ star (u z)) :=
      IsAlphaBetaHarmonic.conj.mpr hu
    have hconj_eq : ∀ m : ℕ, ∀ {t : ℝ}, t ∈ Set.Ioo (0 : ℝ) 1 →
        angFourierCoeff (fun z ↦ star (u z)) (m : ℤ) t =
          star (c_neg m) * radialModePos (star β) (star α) m t := by
      intro m t ht
      have h1 := congrArg star (hc_neg m ht)
      have ht' : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], ht.2⟩
      rw [star_mul, mul_comm (star _), ← star_radialModePos α β m ht', star_star] at h1
      have hconj := angFourierCoeff_conj u (-(m : ℤ)) t
      simp only [neg_neg] at hconj
      exact hconj.trans h1
    obtain ⟨C₂, _, hC₂⟩ := coeff_growth_from_radial_eq hv.continuousOn
      (fun m ↦ star (c_neg m)) hconj_eq hr
    refine ⟨max C₁ C₂, le_trans hC₁_nn (le_max_left _ _), fun m ↦ ?_⟩
    rcases le_or_gt 0 m with hm | hm
    · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      rw [hc_pos_val n, Int.natAbs_natCast]
      exact (hC₁ n).trans (le_max_left _ _)
    · have hm1 : 1 ≤ m.natAbs := by omega
      have hm_eq : m = -(m.natAbs : ℤ) := by omega
      rw [hm_eq, hc_neg_val m.natAbs hm1, Int.natAbs_neg, Int.natAbs_natCast]
      have h2 := hC₂ m.natAbs
      rw [norm_star] at h2
      exact h2.trans (le_max_right _ _)
  · intro m r hr
    rw [hc_pos_val m]
    exact hc_pos m hr
  · intro m r hm hr
    rw [hc_neg_val m hm]
    exact hc_neg m hr

end AsymptoticsAndGrowth

end Papers.arxiv_2603_11449
