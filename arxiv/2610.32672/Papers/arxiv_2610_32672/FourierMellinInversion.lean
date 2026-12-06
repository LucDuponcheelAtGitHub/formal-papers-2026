module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SeungJu Lee, "The Hardy-Littlewood
   asymptotic for prime pairs of fixed even difference from a uniform zeta-ratios conjecture",
   arXiv:2610.32672, https://arxiv.org/abs/2610.32672. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32672.SingularSeriesDirichlet

import PaperLib.Analysis.LaplaceTransform.WienerIkehara.Kernel
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Fourier--Mellin Functional Identity and Pole Cancellation (`§5`, `(5.4)`--`(5.5)`)

Formalization of `Lemma \ref{lem:Fourier-Mellin}` (equations `(5.4)`--`(5.5)`) in Section 5
(`\label{sec:singular}`) of SeungJu Lee, *The Hardy--Littlewood asymptotic for prime pairs of
fixed even difference from a uniform zeta-ratios conjecture* (`arXiv:2610.32672`).

## Main definitions and theorems

- `Papers.«arxiv-2610.32672».fourierMellinPhi`: Mellin transform `Φ(z) = \widetilde{φ}(z)` of
  `φ = \widehat{g}`.
- `Papers.«arxiv-2610.32672».weightMellinG_analyticOnNhd`: analyticity of `G(s)` on `Re s > -2`.
- `Papers.«arxiv-2610.32672».fourierMellinPhi_analyticOnNhd`: analyticity of `Φ(z)` on `Re z > 0`.
- `Papers.«arxiv-2610.32672».fourierMellinPhi_rpow_decay`: rapid vertical decay of `Φ(z)` on
  closed vertical strips in `Re z > 0`.
- `Papers.«arxiv-2610.32672».fourierMellinPhi_one_eq_zero`: `Φ(1) = 0`.
- `Papers.«arxiv-2610.32672».fourierMellinPhi_eq_chi_mul_weightMellinG`: identity `(5.4)`
  `Φ(z) = χ(1 - z) G(1 - z)` on `0 < Re z < 3`.
- `Papers.«arxiv-2610.32672».analyticOnNhd_singularSeriesDirichletCont_mul_fourierMellinPhi`:
  analyticity of `D_𝔖(z) Φ(z)` on `Re z > 0` after filling the removable singularity at `z = 1`.

## Source correspondence

- `prime_pairs_fixed_even_difference.tex`, Section 5
  (`\label{sec:singular}`, `(5.4)`--`(5.5)`, `Lemma \ref{lem:Fourier-Mellin}`).

## Formalization notes

None.
-/

public section

open Complex Real Filter Set Finset MeasureTheory Topology
open scoped BigOperators FourierTransform Interval

namespace Papers.arxiv_2610_32672

/-! ### Definition of `Φ(z)` -/

/-- The Mellin transform `Φ(z) = ∫_0^∞ \widehat{g}(v) v^{z - 1} dv` (`§5`, `(5.4)`). -/
noncomputable def fourierMellinPhi (g : ℝ → ℝ) (z : ℂ) : ℂ :=
  mellinTransform (fun v ↦ fourierTransform (fun u ↦ (g u : ℂ)) v) z

/-- Definitional unfolding of `fourierMellinPhi`. -/
theorem fourierMellinPhi_def (g : ℝ → ℝ) (z : ℂ) :
    fourierMellinPhi g z =
      mellinTransform (fun v ↦ fourierTransform (fun u ↦ (g u : ℂ)) v) z := by
  rfl

/-- Pointwise evaluation of `fourierMellinPhi`. -/
@[simp]
theorem fourierMellinPhi_apply (g : ℝ → ℝ) (z : ℂ) :
    fourierMellinPhi g z =
      mellinTransform (fun v ↦ fourierTransform (fun u ↦ (g u : ℂ)) v) z := by
  rfl

/-! ### Regularity, Parity, Support, and Decay Helpers -/

private lemma timeWeight_props {h : ℕ} {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) :
    ContDiff ℝ (⊤ : ℕ∞) g ∧
    (∀ t : ℝ, g (-t) = g t) ∧
    g 0 = 0 ∧
    (∃ C₀ > 0, ∀ t : ℝ, |g t| ≤ C₀ * t ^ 2) ∧
    (∀ N : ℕ, ∃ C > 0, ∀ t : ℝ, |t| ^ N * |g t| ≤ C) := by
  rcases hg with rfl | rfl
  · exact ⟨timeWeightPlus_contDiff h, timeWeightPlus_even h, timeWeightPlus_zero h,
      abs_timeWeightPlus_le_mul_sq h, timeWeightPlus_rapid_decay h⟩
  · exact ⟨timeWeightMinus_contDiff h, timeWeightMinus_even h, timeWeightMinus_zero h,
      abs_timeWeightMinus_le_mul_sq h, timeWeightMinus_rapid_decay h⟩

private lemma integrable_timeWeight {h : ℕ} {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) : Integrable g := by
  obtain ⟨hcont, _, _, _, hdec⟩ := timeWeight_props hg
  obtain ⟨C, _, hb⟩ := hdec 2
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuous.norm.continuousOn
  let M : ℝ := max (max M₀ C) 1
  refine (integrable_inv_one_add_sq.const_mul (M + C)).mono
    hcont.continuous.aestronglyMeasurable ?_
  filter_upwards with t
  have hpos : 0 < 1 + t ^ 2 := by positivity
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < M + C),
    abs_of_pos (inv_pos.mpr hpos), le_mul_inv_iff₀ hpos,
    show |g t| * (1 + t ^ 2) = |g t| + |t| ^ 2 * |g t| by rw [sq_abs]; ring]
  have hM : |g t| ≤ M := by
    by_cases ht : |t| ≤ 1
    · exact (by simpa [Real.norm_eq_abs] using hM₀ t (abs_le.mp ht) : |g t| ≤ M₀).trans
        ((le_max_left _ _).trans (le_max_left _ _))
    · push Not at ht
      have : 1 ≤ |t| ^ 2 := by nlinarith
      exact ((by nlinarith [abs_nonneg (g t)] : |g t| ≤ |t| ^ 2 * |g t|).trans (hb t)).trans
        ((le_max_right _ _).trans (le_max_left _ _))
  linarith [hb t]

private lemma fourier_timeWeight_props {h : ℕ} {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) :
    let φ : ℝ → ℂ := fun v ↦ fourierTransform (fun u ↦ (g u : ℂ)) v
    ContDiff ℝ (⊤ : ℕ∞) φ ∧
    (∀ v : ℝ, φ (-v) = φ v) ∧
    (∀ v : ℝ, (h : ℝ) + 1 / 2 < |v| → φ v = 0) := by
  intro φ
  have hcont_H : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ ↦ (fourierKernelH v : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp fourierKernelH_contDiff
  have hcont_m : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ ↦ (fourierKernelH (v - (h : ℝ)) : ℂ)) :=
    hcont_H.comp (contDiff_id.sub contDiff_const)
  have hcont_p : ContDiff ℝ (⊤ : ℕ∞) (fun v : ℝ ↦ (fourierKernelH (v + (h : ℝ)) : ℂ)) :=
    hcont_H.comp (contDiff_id.add contDiff_const)
  have hsupp_zero : ∀ v : ℝ, (h : ℝ) + 1 / 2 < |v| →
      fourierKernelH v = 0 ∧ fourierKernelH (v - (h : ℝ)) = 0 ∧
        fourierKernelH (v + (h : ℝ)) = 0 := by
    intro v hv
    have hv1 : 1 / 4 < |v| := by
      have hh0 : (0 : ℝ) ≤ (h : ℝ) := Nat.cast_nonneg h
      linarith
    have hv2 : 1 / 4 < |v - (h : ℝ)| := by
      have htri : |v| ≤ |v - (h : ℝ)| + |(h : ℝ)| := by
        simpa [sub_add_cancel] using abs_add_le (v - (h : ℝ)) (h : ℝ)
      have hh_abs : |(h : ℝ)| = (h : ℝ) := abs_of_nonneg (Nat.cast_nonneg h)
      linarith
    have hv3 : 1 / 4 < |v + (h : ℝ)| := by
      have htri : |v| ≤ |v + (h : ℝ)| + |-(h : ℝ)| := by
        simpa using abs_add_le (v + (h : ℝ)) (-(h : ℝ))
      have hh_abs : |-(h : ℝ)| = (h : ℝ) := by
        rw [abs_neg]; exact abs_of_nonneg (Nat.cast_nonneg h)
      linarith
    exact ⟨fourierKernelH_eq_zero hv1, fourierKernelH_eq_zero hv2, fourierKernelH_eq_zero hv3⟩
  rcases hg with rfl | rfl
  · have hφ : φ = fun v : ℝ ↦ (fourierKernelH v : ℂ) +
        (1 / 2 : ℂ) * (fourierKernelH (v - (h : ℝ)) : ℂ) +
        (1 / 2 : ℂ) * (fourierKernelH (v + (h : ℝ)) : ℂ) := by
      ext v; exact fourierTransform_timeWeightPlus h v
    refine ⟨?_, ?_, ?_⟩
    · rw [hφ]; exact (hcont_H.add (contDiff_const.mul hcont_m)).add (contDiff_const.mul hcont_p)
    · intro v; rw [hφ]; dsimp only
      rw [fourierKernelH_even v,
        show -v - (h : ℝ) = -(v + (h : ℝ)) by ring,
        show -v + (h : ℝ) = -(v - (h : ℝ)) by ring,
        fourierKernelH_even (v + (h : ℝ)), fourierKernelH_even (v - (h : ℝ))]
      ring
    · intro v hv
      obtain ⟨h1, h2, h3⟩ := hsupp_zero v hv
      rw [hφ]; simp [h1, h2, h3]
  · have hφ : φ = fun v : ℝ ↦ (fourierKernelH v : ℂ) -
        (1 / 2 : ℂ) * (fourierKernelH (v - (h : ℝ)) : ℂ) -
        (1 / 2 : ℂ) * (fourierKernelH (v + (h : ℝ)) : ℂ) := by
      ext v; exact fourierTransform_timeWeightMinus h v
    refine ⟨?_, ?_, ?_⟩
    · rw [hφ]; exact (hcont_H.sub (contDiff_const.mul hcont_m)).sub (contDiff_const.mul hcont_p)
    · intro v; rw [hφ]; dsimp only
      rw [fourierKernelH_even v,
        show -v - (h : ℝ) = -(v + (h : ℝ)) by ring,
        show -v + (h : ℝ) = -(v - (h : ℝ)) by ring,
        fourierKernelH_even (v + (h : ℝ)), fourierKernelH_even (v - (h : ℝ))]
      ring
    · intro v hv
      obtain ⟨h1, h2, h3⟩ := hsupp_zero v hv
      rw [hφ]; simp [h1, h2, h3]

private lemma iteratedDeriv_eq_zero_of_eventuallyEq_zero {φ : ℝ → ℂ} {v : ℝ}
    (hφ0 : φ =ᶠ[𝓝 v] 0) (k : ℕ) : iteratedDeriv k φ =ᶠ[𝓝 v] 0 := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using hφ0
  | succ k ih =>
    rw [iteratedDeriv_succ]
    filter_upwards [ih.deriv] with x hx
    simpa using hx

private lemma iteratedDeriv_fourier_timeWeight_eq_zero {h : ℕ} {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) (k : ℕ) {v : ℝ}
    (hv : (h : ℝ) + 1 ≤ |v|) :
    iteratedDeriv k (fun w ↦ fourierTransform (fun u ↦ (g u : ℂ)) w) v = 0 := by
  obtain ⟨_, _, hsupp⟩ := fourier_timeWeight_props hg
  have hopen : IsOpen {w : ℝ | (h : ℝ) + 1 / 2 < |w|} :=
    isOpen_lt continuous_const continuous_abs
  have hmem : v ∈ {w : ℝ | (h : ℝ) + 1 / 2 < |w|} := by
    change (h : ℝ) + 1 / 2 < |v|; linarith
  have hev : (fun w ↦ fourierTransform (fun u ↦ (g u : ℂ)) w) =ᶠ[𝓝 v] 0 := by
    filter_upwards [hopen.mem_nhds hmem] with w hw
    exact hsupp w hw
  exact (iteratedDeriv_eq_zero_of_eventuallyEq_zero hev k).eq_of_nhds

/-! ### Analyticity of `G(s)` and `Φ(z)` -/

private lemma abs_log_le_inv_mul_rpow_neg_of_Ioc {δ : ℝ} (hδ : 0 < δ)
    {v : ℝ} (hv : v ∈ Set.Ioc (0 : ℝ) 1) :
    |Real.log v| ≤ (1 / δ) * v ^ (-δ) := by
  have hlog_nonpos : Real.log v ≤ 0 := Real.log_nonpos hv.1.le hv.2
  rw [abs_of_nonpos hlog_nonpos]
  have hpow_pos : 0 < v ^ (-δ) := Real.rpow_pos_of_pos hv.1 (-δ)
  have hlog_pow : Real.log (v ^ (-δ)) = -δ * Real.log v := Real.log_rpow hv.1 (-δ)
  have hle : Real.log (v ^ (-δ)) ≤ v ^ (-δ) :=
    (Real.log_le_sub_one_of_pos hpow_pos).trans (by linarith)
  rw [hlog_pow] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 1 / δ)
  have heq : (1 / δ) * (-δ * Real.log v) = -Real.log v := by
    field_simp [hδ.ne']
  linarith [heq]

private lemma analyticOnNhd_mellinTransform_of_zero_bound {ψ : ℝ → ℂ} {p : ℝ}
    (hψ_cont : Continuous ψ)
    (hψ0 : ∃ C₀ > 0, ∀ v ∈ Set.Ioc (0 : ℝ) 1, ‖ψ v‖ ≤ C₀ * v ^ p)
    (hψ_inf : ∀ N : ℕ, ∃ C > 0, ∀ v : ℝ, |v| ^ N * ‖ψ v‖ ≤ C) :
    AnalyticOnNhd ℂ (mellinTransform ψ) {s : ℂ | -p < s.re} := by
  have hopen : IsOpen {s : ℂ | -p < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd ?_ hopen
  intro s₀ hs₀
  have hs₀_gt : -p < s₀.re := hs₀
  let a : ℝ := (s₀.re - p) / 2
  let b : ℝ := s₀.re + 1
  have ha_gt : -p < a := by dsimp only [a]; linarith
  have ha_lt : a < s₀.re := by dsimp only [a]; linarith
  have hb_gt : s₀.re < b := by dsimp only [b]; linarith
  let S : Set ℂ := {s : ℂ | a < s.re ∧ s.re < b}
  have hS_open : IsOpen S :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hS_nhds : S ∈ 𝓝 s₀ := hS_open.mem_nhds ⟨ha_lt, hb_gt⟩
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let F : ℂ → ℝ → ℂ := fun s v ↦ ψ v * (v : ℂ) ^ (s - 1)
  let F' : ℂ → ℝ → ℂ := fun s v ↦ ψ v * ((v : ℂ) ^ (s - 1) * Complex.log (v : ℂ))
  have hmeas_F : ∀ s : ℂ, AEStronglyMeasurable (F s) μ := by
    intro s
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine hψ_cont.continuousOn.mul ?_
    exact ContinuousOn.cpow_const continuous_ofReal.continuousOn fun v hv ↦
      Or.inl (by simp only [Complex.ofReal_re]; exact Set.mem_Ioi.mp hv)
  have hmeas_F' : AEStronglyMeasurable (F' s₀) μ := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine hψ_cont.continuousOn.mul (ContinuousOn.mul ?_ ?_)
    · exact ContinuousOn.cpow_const continuous_ofReal.continuousOn fun v hv ↦
        Or.inl (by simp only [Complex.ofReal_re]; exact Set.mem_Ioi.mp hv)
    · exact ContinuousOn.clog continuous_ofReal.continuousOn fun v hv ↦
        Or.inl (by simp only [Complex.ofReal_re]; exact Set.mem_Ioi.mp hv)
  obtain ⟨C₀, hC₀, hb₀⟩ := hψ0
  let N : ℕ := Nat.ceil (max b 0) + 2
  obtain ⟨CN, hCN, hbN⟩ := hψ_inf N
  have hN_gt : b + 1 < (N : ℝ) := by
    have hb_le : b ≤ (Nat.ceil (max b 0) : ℝ) := (le_max_left b 0).trans (Nat.le_ceil _)
    dsimp only [N]; push_cast; linarith
  have hint₀ : Integrable (F s₀) μ := by
    let b₀ : ℝ → ℝ := fun v ↦
      if v ≤ 0 then 0 else if v ≤ 1 then C₀ * v ^ (a + p - 1) else CN * v ^ (b - 1 - (N : ℝ))
    have hb₀_1 : IntegrableOn b₀ (Set.Ioc 0 1) := by
      have hint : IntegrableOn (fun v : ℝ ↦ C₀ * v ^ (a + p - 1)) (Set.Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          ((intervalIntegral.intervalIntegrable_rpow'
            (by linarith : (-1 : ℝ) < a + p - 1)).const_mul C₀)
      refine hint.congr_fun (fun v hv ↦ ?_) measurableSet_Ioc
      dsimp only [b₀]; split_ifs <;> linarith [hv.1, hv.2]
    have hb₀_2 : IntegrableOn b₀ (Set.Ioi 1) := by
      have hint : IntegrableOn (fun v : ℝ ↦ CN * v ^ (b - 1 - (N : ℝ))) (Set.Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : b - 1 - (N : ℝ) < -1)
          zero_lt_one).const_mul CN
      refine hint.congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
      have hv1 : 1 < v := Set.mem_Ioi.mp hv
      dsimp only [b₀]; split_ifs <;> linarith
    have hb₀_int : Integrable b₀ μ := by
      change IntegrableOn b₀ (Set.Ioi 0)
      rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
      exact hb₀_1.union hb₀_2
    refine hb₀_int.mono' (hmeas_F s₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv_pos : 0 < v := Set.mem_Ioi.mp hv
    dsimp only [F, b₀]
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv_pos, sub_re, one_re,
      ite_eq_right_iff.mpr fun hle ↦ absurd hv_pos (not_lt.mpr hle)]
    split_ifs with hv1
    · have hpow : v ^ (s₀.re - 1) ≤ v ^ (a - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hv_pos hv1 (by linarith)
      calc ‖ψ v‖ * v ^ (s₀.re - 1)
          ≤ (C₀ * v ^ p) * v ^ (a - 1) :=
            mul_le_mul (hb₀ v ⟨hv_pos, hv1⟩) hpow (Real.rpow_nonneg hv_pos.le _) (by positivity)
        _ = C₀ * (v ^ p * v ^ (a - 1)) := by ring
        _ = C₀ * v ^ (a + p - 1) := by rw [← Real.rpow_add hv_pos]; congr 1; ring_nf
    · push Not at hv1
      have hfv : ‖ψ v‖ ≤ CN * v ^ (-(N : ℝ)) := by
        have h1 := hbN v; rw [abs_of_pos hv_pos] at h1
        rw [Real.rpow_neg hv_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
          le_div_iff₀ (pow_pos hv_pos N), mul_comm]
        exact h1
      have hpow : v ^ (s₀.re - 1) ≤ v ^ (b - 1) :=
        Real.rpow_le_rpow_of_exponent_le hv1.le (by linarith)
      calc ‖ψ v‖ * v ^ (s₀.re - 1)
          ≤ (CN * v ^ (-(N : ℝ))) * v ^ (b - 1) :=
            mul_le_mul hfv hpow (Real.rpow_nonneg hv_pos.le _) (by positivity)
        _ = CN * (v ^ (-(N : ℝ)) * v ^ (b - 1)) := by ring
        _ = CN * v ^ (b - 1 - (N : ℝ)) := by rw [← Real.rpow_add hv_pos]; congr 1; ring_nf
  let δ : ℝ := (a + p) / 2
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let bound : ℝ → ℝ := fun v ↦
    if v ≤ 0 then 0
    else if v ≤ 1 then (C₀ / δ) * v ^ (a + p - δ - 1)
    else CN * v ^ (b - (N : ℝ))
  have hbound_int : Integrable bound μ := by
    have h1 : IntegrableOn bound (Set.Ioc 0 1) := by
      have hint : IntegrableOn (fun v : ℝ ↦ (C₀ / δ) * v ^ (a + p - δ - 1)) (Set.Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          ((intervalIntegral.intervalIntegrable_rpow'
            (by dsimp only [δ]; linarith : (-1 : ℝ) < a + p - δ - 1)).const_mul (C₀ / δ))
      refine hint.congr_fun (fun v hv ↦ ?_) measurableSet_Ioc
      dsimp only [bound]; split_ifs <;> linarith [hv.1, hv.2]
    have h2 : IntegrableOn bound (Set.Ioi 1) := by
      have hint : IntegrableOn (fun v : ℝ ↦ CN * v ^ (b - (N : ℝ))) (Set.Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : b - (N : ℝ) < -1) zero_lt_one).const_mul CN
      refine hint.congr_fun (fun v hv ↦ ?_) measurableSet_Ioi
      have hv1 : 1 < v := Set.mem_Ioi.mp hv
      dsimp only [bound]; split_ifs <;> linarith
    change IntegrableOn bound (Set.Ioi 0)
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
    exact h1.union h2
  have hderiv_le : ∀ᵐ v ∂μ, ∀ s ∈ S, ‖F' s v‖ ≤ bound v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv s hs
    have hv_pos : 0 < v := Set.mem_Ioi.mp hv
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv_pos, sub_re, one_re,
      ← Complex.ofReal_log hv_pos.le, Complex.norm_real, Real.norm_eq_abs,
      ite_eq_right_iff.mpr fun hle ↦ absurd hv_pos (not_lt.mpr hle)]
    split_ifs with hv1
    · have hlog := abs_log_le_inv_mul_rpow_neg_of_Ioc hδ ⟨hv_pos, hv1⟩
      have hpow : v ^ (s.re - 1) ≤ v ^ (a - 1) :=
        Real.rpow_le_rpow_of_exponent_ge hv_pos hv1 (by linarith [hs.1])
      calc ‖ψ v‖ * (v ^ (s.re - 1) * |Real.log v|)
          ≤ (C₀ * v ^ p) * (v ^ (a - 1) * ((1 / δ) * v ^ (-δ))) :=
            mul_le_mul (hb₀ v ⟨hv_pos, hv1⟩)
              (mul_le_mul hpow hlog (abs_nonneg _) (Real.rpow_nonneg hv_pos.le _))
              (by positivity) (by positivity)
        _ = (C₀ / δ) * (v ^ p * v ^ (a - 1) * v ^ (-δ)) := by ring
        _ = (C₀ / δ) * v ^ (a + p - δ - 1) := by
            rw [← Real.rpow_add hv_pos, ← Real.rpow_add hv_pos]; congr 2; ring
    · push Not at hv1
      have hfv : ‖ψ v‖ ≤ CN * v ^ (-(N : ℝ)) := by
        have h1 := hbN v; rw [abs_of_pos hv_pos] at h1
        rw [Real.rpow_neg hv_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
          le_div_iff₀ (pow_pos hv_pos N), mul_comm]
        exact h1
      have hpow : v ^ (s.re - 1) ≤ v ^ (b - 1) :=
        Real.rpow_le_rpow_of_exponent_le hv1.le (by linarith [hs.2])
      have hlog : |Real.log v| ≤ v := by
        rw [abs_of_nonneg (Real.log_nonneg hv1.le)]
        exact (Real.log_le_sub_one_of_pos hv_pos).trans (by linarith)
      calc ‖ψ v‖ * (v ^ (s.re - 1) * |Real.log v|)
          ≤ (CN * v ^ (-(N : ℝ))) * (v ^ (b - 1) * v) :=
            mul_le_mul hfv
              (mul_le_mul hpow hlog (abs_nonneg _) (Real.rpow_nonneg hv_pos.le _))
              (by positivity) (by positivity)
        _ = CN * (v ^ (-(N : ℝ)) * (v ^ (b - 1) * v ^ (1 : ℝ))) := by
            rw [Real.rpow_one]; ring
        _ = CN * v ^ (b - (N : ℝ)) := by
            rw [← Real.rpow_add hv_pos, ← Real.rpow_add hv_pos]; congr 2; ring
  have hderiv : ∀ᵐ v ∂μ, ∀ s ∈ S, HasDerivAt (fun w : ℂ ↦ F w v) (F' s v) s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv s _
    have hv_ne : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hv).ne'
    have hd := (((hasDerivAt_id s).sub_const (1 : ℂ)).const_cpow (Or.inl hv_ne)).const_mul (ψ v)
    simpa only [F, F', id_eq, mul_one] using hd
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') hS_nhds
    (Eventually.of_forall hmeas_F) hint₀ hmeas_F' hderiv_le hbound_int hderiv).2
  have hfun : (fun s ↦ ∫ v, F s v ∂μ) = mellinTransform ψ := by
    ext s; simp only [mellinTransform_def, F, μ]
  rw [hfun] at hres
  exact hres.differentiableAt.differentiableWithinAt

/-- **`Lemma \ref{lem:Fourier-Mellin}` (analyticity of `G`)**: `weightMellinG g` is analytic on
`{s : ℂ | -2 < s.re}` (`(4.9)`). -/
theorem weightMellinG_analyticOnNhd {h : ℕ} {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) :
    AnalyticOnNhd ℂ (weightMellinG g) {s : ℂ | -2 < s.re} := by
  obtain ⟨hcont, _, _, ⟨C₀, hC₀, hb₀⟩, hdec⟩ := timeWeight_props hg
  have hfn : weightMellinG g = mellinTransform (fun v ↦ (g v : ℂ)) := by
    ext s; exact weightMellinG_def g s
  rw [hfn]
  refine analyticOnNhd_mellinTransform_of_zero_bound (p := 2)
    (Complex.continuous_ofReal.comp hcont.continuous)
    ⟨C₀, hC₀, fun v _ ↦ by simpa using hb₀ v⟩
    (fun N ↦ by simpa using hdec N)

/-- **`Lemma \ref{lem:Fourier-Mellin}` (analyticity of `Φ`)**: `fourierMellinPhi g` is analytic
on `{z : ℂ | 0 < z.re}` (`(5.4)`). -/
theorem fourierMellinPhi_analyticOnNhd {h : ℕ} (_hh : 1 ≤ h) {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) :
    AnalyticOnNhd ℂ (fourierMellinPhi g) {z : ℂ | 0 < z.re} := by
  let φ : ℝ → ℂ := fun v ↦ fourierTransform (fun u ↦ (g u : ℂ)) v
  obtain ⟨hcont, _, hsupp⟩ := fourier_timeWeight_props hg
  let R : ℝ := (h : ℝ) + 1
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := -R) (b := R)).exists_bound_of_continuousOn
    hcont.continuous.continuousOn
  let M : ℝ := max M₀ 1
  have hM_bd : ∀ v : ℝ, ‖φ v‖ ≤ M := fun v ↦ by
    by_cases hv : |v| ≤ R
    · exact (hM₀ v (abs_le.mp hv)).trans (le_max_left M₀ 1)
    · push Not at hv
      have h0 : φ v = 0 := hsupp v (by dsimp only [R] at hv; linarith)
      rw [h0, norm_zero]
      exact (by positivity : (0 : ℝ) ≤ M)
  have hfn : fourierMellinPhi g = mellinTransform φ := by
    ext z; exact fourierMellinPhi_def g z
  rw [hfn]
  simpa only [neg_zero] using analyticOnNhd_mellinTransform_of_zero_bound (p := 0)
    hcont.continuous
    ⟨M, by positivity, fun v _ ↦ by simpa only [Real.rpow_zero, mul_one] using hM_bd v⟩
    fun N ↦ by
    refine ⟨R ^ N * M + 1, by positivity, fun v ↦ ?_⟩
    by_cases hv : |v| ≤ R
    · have h1 : |v| ^ N ≤ R ^ N := pow_le_pow_left₀ (abs_nonneg v) hv N
      calc |v| ^ N * ‖φ v‖ ≤ R ^ N * M := mul_le_mul h1 (hM_bd v) (norm_nonneg _) (by positivity)
        _ ≤ R ^ N * M + 1 := by linarith
    · push Not at hv
      have h0 : φ v = 0 := hsupp v (by dsimp only [R] at hv; linarith)
      dsimp only [φ] at h0
      rw [h0, norm_zero, mul_zero]
      exact (by positivity : (0 : ℝ) ≤ R ^ N * M + 1)

/-! ### Rapid Vertical Decay of `Φ(z)` -/

private lemma fourierPhi_ibp_step {h : ℕ} {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) (k : ℕ) {z : ℂ} (hz : 0 < z.re) :
    let φ : ℝ → ℂ := fun v ↦ fourierTransform (fun u ↦ (g u : ℂ)) v
    (z + (k : ℂ)) *
        ∫ v in Set.Ioi (0 : ℝ), iteratedDeriv k φ v * (v : ℂ) ^ (z + (k : ℂ) - 1) =
      -∫ v in Set.Ioi (0 : ℝ), iteratedDeriv (k + 1) φ v * (v : ℂ) ^ (z + (k : ℂ)) := by
  intro φ
  obtain ⟨hcont, _, _⟩ := fourier_timeWeight_props hg
  let R : ℝ := (h : ℝ) + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  obtain ⟨Mk, hMk⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    (hcont.continuous_iteratedDeriv k (by simp)).continuousOn
  obtain ⟨Mk1, hMk1⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    (hcont.continuous_iteratedDeriv (k + 1) (by simp)).continuousOn
  let M₀ : ℝ := max Mk 1
  let M₁ : ℝ := max Mk1 1
  have hbd_k : ∀ v : ℝ, 0 ≤ v → ‖iteratedDeriv k φ v‖ ≤ M₀ := fun v hv0 ↦ by
    by_cases hvR : v ≤ R
    · exact (hMk v ⟨hv0, hvR⟩).trans (le_max_left Mk 1)
    · push Not at hvR
      have h0 : iteratedDeriv k φ v = 0 := iteratedDeriv_fourier_timeWeight_eq_zero hg k
        (v := v) (by rw [abs_of_nonneg hv0]; exact hvR.le)
      rw [h0, norm_zero]
      exact (by positivity : (0 : ℝ) ≤ M₀)
  have hbd_k1 : ∀ v : ℝ, 0 ≤ v → ‖iteratedDeriv (k + 1) φ v‖ ≤ M₁ := fun v hv0 ↦ by
    by_cases hvR : v ≤ R
    · exact (hMk1 v ⟨hv0, hvR⟩).trans (le_max_left Mk1 1)
    · push Not at hvR
      have h0 : iteratedDeriv (k + 1) φ v = 0 :=
        iteratedDeriv_fourier_timeWeight_eq_zero hg (k + 1)
          (v := v) (by rw [abs_of_nonneg hv0]; exact hvR.le)
      rw [h0, norm_zero]
      exact (by positivity : (0 : ℝ) ≤ M₁)
  have hu : ∀ v ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (iteratedDeriv k φ) (iteratedDeriv (k + 1) φ v) v := fun v _ ↦ by
    rw [iteratedDeriv_succ]
    exact ((hcont.of_le (by simp)).differentiable_iteratedDeriv k
      (Nat.cast_lt.mpr (Nat.lt_succ_self k)) v).hasDerivAt
  have hv : ∀ v ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (z + (k : ℂ)))
        ((z + (k : ℂ)) * (v : ℂ) ^ (z + (k : ℂ) - 1)) v := by
    intro v hv_pos
    have h1 : HasDerivAt (fun w : ℂ ↦ w ^ (z + (k : ℂ)))
        ((z + (k : ℂ)) * (v : ℂ) ^ (z + (k : ℂ) - 1)) (v : ℂ) :=
      (Complex.hasStrictDerivAt_cpow_const (c := z + (k : ℂ))
        (Or.inl (by simp only [Complex.ofReal_re]; exact Set.mem_Ioi.mp hv_pos))).hasDerivAt
    exact h1.comp_ofReal
  have huv' : IntegrableOn
      (fun v : ℝ ↦ iteratedDeriv k φ v * ((z + (k : ℂ)) * (v : ℂ) ^ (z + (k : ℂ) - 1)))
      (Set.Ioi 0) := by
    have haes : AEStronglyMeasurable
        (fun v : ℝ ↦ iteratedDeriv k φ v * ((z + (k : ℂ)) * (v : ℂ) ^ (z + (k : ℂ) - 1)))
        (volume.restrict (Set.Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (hcont.continuous_iteratedDeriv k (by simp)).continuousOn.mul
        (continuousOn_const.mul ?_)
      exact ContinuousOn.cpow_const continuous_ofReal.continuousOn fun v hv ↦
        Or.inl (by simp only [Complex.ofReal_re]; exact Set.mem_Ioi.mp hv)
    have h1 : IntegrableOn
        (fun v : ℝ ↦ iteratedDeriv k φ v * ((z + (k : ℂ)) * (v : ℂ) ^ (z + (k : ℂ) - 1)))
        (Set.Ioc 0 R) := by
      have hdom : IntegrableOn (fun v : ℝ ↦ M₀ * ‖z + (k : ℂ)‖ * v ^ (z.re + (k : ℝ) - 1))
          (Set.Ioc 0 R) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le).mp
          ((intervalIntegral.intervalIntegrable_rpow'
            (by linarith [Nat.cast_nonneg (α := ℝ) k] : (-1 : ℝ) < z.re + (k : ℝ) - 1)).const_mul
            (M₀ * ‖z + (k : ℂ)‖))
      refine hdom.mono' (haes.mono_set Set.Ioc_subset_Ioi_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv.1]
      have hre : (z + (k : ℂ) - 1).re = z.re + (k : ℝ) - 1 := by simp
      rw [hre]
      exact (mul_le_mul_of_nonneg_right (hbd_k v hv.1.le)
        (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hv.1.le _))).trans_eq (by ring)
    have h2 : IntegrableOn
        (fun v : ℝ ↦ iteratedDeriv k φ v * ((z + (k : ℂ)) * (v : ℂ) ^ (z + (k : ℂ) - 1)))
        (Set.Ioi R) := by
      refine (integrableOn_zero (μ := volume) (s := Set.Ioi R)).congr_fun (fun v hv ↦ ?_)
        measurableSet_Ioi
      have hv_pos : 0 ≤ v := (hR_pos.trans hv).le
      have h0 : iteratedDeriv k φ v = 0 := iteratedDeriv_fourier_timeWeight_eq_zero hg k
        (v := v) (by rw [abs_of_nonneg hv_pos]; exact (Set.mem_Ioi.mp hv).le)
      rw [h0, zero_mul]
    exact (Set.Ioc_union_Ioi_eq_Ioi hR_pos.le) ▸ h1.union h2
  have hu'v : IntegrableOn
      (fun v : ℝ ↦ iteratedDeriv (k + 1) φ v * (v : ℂ) ^ (z + (k : ℂ))) (Set.Ioi 0) := by
    have haes : AEStronglyMeasurable
        (fun v : ℝ ↦ iteratedDeriv (k + 1) φ v * (v : ℂ) ^ (z + (k : ℂ)))
        (volume.restrict (Set.Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (hcont.continuous_iteratedDeriv (k + 1) (by simp)).continuousOn.mul ?_
      exact ContinuousOn.cpow_const continuous_ofReal.continuousOn fun v hv ↦
        Or.inl (by simp only [Complex.ofReal_re]; exact Set.mem_Ioi.mp hv)
    have h1 : IntegrableOn
        (fun v : ℝ ↦ iteratedDeriv (k + 1) φ v * (v : ℂ) ^ (z + (k : ℂ))) (Set.Ioc 0 R) := by
      have hdom : IntegrableOn (fun v : ℝ ↦ M₁ * R ^ (z.re + (k : ℝ))) (Set.Ioc 0 R) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      refine hdom.mono' (haes.mono_set Set.Ioc_subset_Ioi_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv.1]
      have hre : (z + (k : ℂ)).re = z.re + (k : ℝ) := by simp
      rw [hre]
      have hpow : v ^ (z.re + (k : ℝ)) ≤ R ^ (z.re + (k : ℝ)) :=
        Real.rpow_le_rpow hv.1.le hv.2 (by positivity)
      exact mul_le_mul (hbd_k1 v hv.1.le) hpow (Real.rpow_nonneg hv.1.le _) (by positivity)
    have h2 : IntegrableOn
        (fun v : ℝ ↦ iteratedDeriv (k + 1) φ v * (v : ℂ) ^ (z + (k : ℂ))) (Set.Ioi R) := by
      refine (integrableOn_zero (μ := volume) (s := Set.Ioi R)).congr_fun (fun v hv ↦ ?_)
        measurableSet_Ioi
      have hv_pos : 0 ≤ v := (hR_pos.trans hv).le
      have h0 : iteratedDeriv (k + 1) φ v = 0 :=
        iteratedDeriv_fourier_timeWeight_eq_zero hg (k + 1)
          (v := v) (by rw [abs_of_nonneg hv_pos]; exact (Set.mem_Ioi.mp hv).le)
      rw [h0, zero_mul]
    exact (Set.Ioc_union_Ioi_eq_Ioi hR_pos.le) ▸ h1.union h2
  have hzero : Tendsto (fun v : ℝ ↦ iteratedDeriv k φ v * (v : ℂ) ^ (z + (k : ℂ))) (𝓝[>] 0)
      (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero_norm' ?_
      (((continuous_rpow_const (by linarith [Nat.cast_nonneg (α := ℝ) k] :
          (0 : ℝ) ≤ z.re + (k : ℝ))).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds).const_mul M₀ |>.trans_eq (by
          rw [zero_rpow
            (by linarith [Nat.cast_nonneg (α := ℝ) k] : z.re + (k : ℝ) ≠ 0), mul_zero]))
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with v hv
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv.1,
      Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hv.1.le _))]
    have hre : (z + (k : ℂ)).re = z.re + (k : ℝ) := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right (hbd_k v hv.1.le) (Real.rpow_nonneg hv.1.le _)
  have hinf : Tendsto (fun v : ℝ ↦ iteratedDeriv k φ v * (v : ℂ) ^ (z + (k : ℂ)))
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop R] with v hv
    have hv0 : 0 ≤ v := hR_pos.le.trans hv
    have h0 : iteratedDeriv k φ v = 0 := iteratedDeriv_fourier_timeWeight_eq_zero hg k
      (v := v) (by rw [abs_of_nonneg hv0]; exact hv)
    simp only [h0, zero_mul]
  have hibp := MeasureTheory.integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv' hu'v hzero hinf
  simp only [sub_self, zero_sub] at hibp
  rw [← MeasureTheory.integral_const_mul]
  have hrew : (∫ v in Set.Ioi (0 : ℝ),
        (z + (k : ℂ)) * (iteratedDeriv k φ v * (v : ℂ) ^ (z + (k : ℂ) - 1))) =
      ∫ v in Set.Ioi (0 : ℝ),
        iteratedDeriv k φ v * ((z + (k : ℂ)) * (v : ℂ) ^ (z + (k : ℂ) - 1)) := by
    congr 1 with v; ring
  rw [hrew, hibp]

private lemma fourierPhi_ibp_iter {h : ℕ} {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) (N : ℕ) {z : ℂ} (hz : 0 < z.re) :
    let φ : ℝ → ℂ := fun v ↦ fourierTransform (fun u ↦ (g u : ℂ)) v
    (∏ k ∈ Finset.range N, (z + (k : ℂ))) * fourierMellinPhi g z =
      (-1 : ℂ) ^ N *
        ∫ v in Set.Ioi (0 : ℝ), iteratedDeriv N φ v * (v : ℂ) ^ (z + (N : ℂ) - 1) := by
  intro φ
  induction N with
  | zero => simp [mellinTransform_def, φ]
  | succ N ih =>
    rw [Finset.prod_range_succ, mul_assoc, mul_left_comm, ih]
    have hstep := fourierPhi_ibp_step hg N hz
    dsimp only at hstep
    rw [show z + ((N + 1 : ℕ) : ℂ) - 1 = z + (N : ℂ) by push_cast; ring]
    calc (z + (N : ℂ)) * ((-1 : ℂ) ^ N *
          ∫ v in Set.Ioi (0 : ℝ), iteratedDeriv N φ v * (v : ℂ) ^ (z + (N : ℂ) - 1))
        = (-1 : ℂ) ^ N * ((z + (N : ℂ)) *
            ∫ v in Set.Ioi (0 : ℝ), iteratedDeriv N φ v * (v : ℂ) ^ (z + (N : ℂ) - 1)) := by
            ring
      _ = (-1 : ℂ) ^ N * (-∫ v in Set.Ioi (0 : ℝ),
            iteratedDeriv (N + 1) φ v * (v : ℂ) ^ (z + (N : ℂ))) := by rw [hstep]
      _ = (-1 : ℂ) ^ (N + 1) * ∫ v in Set.Ioi (0 : ℝ),
            iteratedDeriv (N + 1) φ v * (v : ℂ) ^ (z + (N : ℂ)) := by
            rw [pow_succ]; ring

private lemma fourierMellinPhi_rapid_decay {h : ℕ} {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) {a b : ℝ} (ha : 0 < a) (N : ℕ) :
    ∃ C > 0, ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      |z.im| ^ N * ‖fourierMellinPhi g z‖ ≤ C := by
  let φ : ℝ → ℂ := fun v ↦ fourierTransform (fun u ↦ (g u : ℂ)) v
  obtain ⟨hcont, _, _⟩ := fourier_timeWeight_props hg
  let R : ℝ := (h : ℝ) + 1
  have hR1 : 1 ≤ R := by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) h]
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  obtain ⟨MN₀, hMN₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    (hcont.continuous_iteratedDeriv N (by simp)).continuousOn
  let M : ℝ := max MN₀ 1
  let B₀ : ℝ := ∫ v in Set.Ioc (0 : ℝ) 1, v ^ (a + (N : ℝ) - 1)
  let B₁ : ℝ := (R - 1) * max (R ^ (b + (N : ℝ) - 1)) 1
  have hB₀_nn : 0 ≤ B₀ := MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun v hv ↦
    Real.rpow_nonneg hv.1.le _
  have hB₁_nn : 0 ≤ B₁ := mul_nonneg (by linarith) (le_trans zero_le_one (le_max_right _ _))
  refine ⟨M * (B₀ + B₁) + 1, by positivity, fun z hza hzb ↦ ?_⟩
  have hz_pos : 0 < z.re := lt_of_lt_of_le ha hza
  have hprod_ge : |z.im| ^ N ≤ ‖∏ k ∈ Finset.range N, (z + (k : ℂ))‖ := by
    rw [norm_prod]
    calc |z.im| ^ N = ∏ _k ∈ Finset.range N, |z.im| := by simp
      _ ≤ ∏ k ∈ Finset.range N, ‖z + (k : ℂ)‖ := by
          gcongr with k _
          simpa using Complex.abs_im_le_norm (z + (k : ℂ))
  have hibp := congrArg norm (fourierPhi_ibp_iter hg N hz_pos)
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hibp
  have hint_le :
      ‖∫ v in Set.Ioi (0 : ℝ), iteratedDeriv N φ v * (v : ℂ) ^ (z + (N : ℂ) - 1)‖ ≤
        M * (B₀ + B₁) := by
    let maj : ℝ → ℝ := fun v ↦
      if v ≤ 0 then 0
      else if v ≤ 1 then M * v ^ (a + (N : ℝ) - 1)
      else if v ≤ R then M * max (R ^ (b + (N : ℝ) - 1)) 1
      else 0
    have hmaj1 : IntegrableOn maj (Set.Ioc 0 1) := by
      have hint : IntegrableOn (fun v : ℝ ↦ M * v ^ (a + (N : ℝ) - 1)) (Set.Ioc 0 1) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          ((intervalIntegral.intervalIntegrable_rpow'
            (by linarith [Nat.cast_nonneg (α := ℝ) N] : (-1 : ℝ) < a + (N : ℝ) - 1)).const_mul M)
      refine hint.congr_fun (fun v hv ↦ ?_) measurableSet_Ioc
      dsimp only [maj]; split_ifs <;> linarith [hv.1, hv.2]
    have hmaj2 : IntegrableOn maj (Set.Ioc 1 R) := by
      have hint : IntegrableOn (fun _ : ℝ ↦ M * max (R ^ (b + (N : ℝ) - 1)) 1) (Set.Ioc 1 R) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      refine hint.congr_fun (fun v hv ↦ ?_) measurableSet_Ioc
      dsimp only [maj]; split_ifs <;> linarith [hv.1, hv.2]
    have hmaj3 : IntegrableOn maj (Set.Ioi R) := by
      refine (integrableOn_zero (μ := volume) (s := Set.Ioi R)).congr_fun (fun v hv ↦ ?_)
        measurableSet_Ioi
      have hvR : R < v := Set.mem_Ioi.mp hv
      dsimp only [maj]; split_ifs <;> linarith
    have hmaj_int : IntegrableOn maj (Set.Ioi 0) :=
      (Set.Ioc_union_Ioi_eq_Ioi hR_pos.le) ▸
        ((Set.Ioc_union_Ioc_eq_Ioc zero_le_one hR1) ▸ hmaj1.union hmaj2).union hmaj3
    have haes : AEStronglyMeasurable
        (fun v : ℝ ↦ iteratedDeriv N φ v * (v : ℂ) ^ (z + (N : ℂ) - 1))
        (volume.restrict (Set.Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (hcont.continuous_iteratedDeriv N (by simp)).continuousOn.mul ?_
      exact ContinuousOn.cpow_const continuous_ofReal.continuousOn fun v hv ↦
        Or.inl (by simp only [Complex.ofReal_re]; exact Set.mem_Ioi.mp hv)
    have hdom_pt : ∀ v ∈ Set.Ioi (0 : ℝ),
        ‖iteratedDeriv N φ v * (v : ℂ) ^ (z + (N : ℂ) - 1)‖ ≤ maj v := by
      intro v hv
      have hv_pos : 0 < v := Set.mem_Ioi.mp hv
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv_pos]
      have hre : (z + (N : ℂ) - 1).re = z.re + (N : ℝ) - 1 := by simp
      rw [hre]
      dsimp only [maj]
      rw [ite_eq_right_iff.mpr fun hle ↦ absurd hv_pos (not_lt.mpr hle)]
      split_ifs with hv1 hvR
      · have hφ_bd : ‖iteratedDeriv N φ v‖ ≤ M := (hMN₀ v ⟨hv_pos.le, hv1.trans hR1⟩).trans
          (le_max_left MN₀ 1)
        have hpow : v ^ (z.re + (N : ℝ) - 1) ≤ v ^ (a + (N : ℝ) - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hv_pos hv1 (by linarith)
        exact mul_le_mul hφ_bd hpow (Real.rpow_nonneg hv_pos.le _) (by positivity)
      · push Not at hv1
        have hφ_bd : ‖iteratedDeriv N φ v‖ ≤ M := (hMN₀ v ⟨hv_pos.le, hvR⟩).trans
          (le_max_left MN₀ 1)
        have hpow : v ^ (z.re + (N : ℝ) - 1) ≤ max (R ^ (b + (N : ℝ) - 1)) 1 := by
          rcases le_or_gt 0 (b + (N : ℝ) - 1) with hexp | hexp
          · exact ((Real.rpow_le_rpow_of_exponent_le hv1.le (by linarith)).trans
              (Real.rpow_le_rpow hv_pos.le hvR hexp)).trans (le_max_left _ _)
          · exact ((Real.rpow_le_rpow_of_exponent_le hv1.le (by linarith)).trans
              (Real.rpow_le_one_of_one_le_of_nonpos hv1.le hexp.le)).trans (le_max_right _ _)
        exact mul_le_mul hφ_bd hpow (Real.rpow_nonneg hv_pos.le _) (by positivity)
      · push Not at hvR
        have h0 : iteratedDeriv N φ v = 0 := iteratedDeriv_fourier_timeWeight_eq_zero hg N
          (v := v) (by rw [abs_of_pos hv_pos]; exact hvR.le)
        rw [h0, norm_zero, zero_mul]
    have hdom : ∀ᵐ v ∂(volume.restrict (Set.Ioi 0)),
        ‖iteratedDeriv N φ v * (v : ℂ) ^ (z + (N : ℂ) - 1)‖ ≤ maj v := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact hdom_pt v hv
    have hint_fn : IntegrableOn
        (fun v : ℝ ↦ iteratedDeriv N φ v * (v : ℂ) ^ (z + (N : ℂ) - 1)) (Set.Ioi 0) :=
      hmaj_int.mono' haes hdom
    have hnorm_le := (MeasureTheory.norm_integral_le_integral_norm _).trans
      (MeasureTheory.setIntegral_mono_on hint_fn.norm hmaj_int measurableSet_Ioi hdom_pt)
    have hsplit1 : ∫ v in Set.Ioi (0 : ℝ), maj v =
        (∫ v in Set.Ioc (0 : ℝ) R, maj v) + ∫ v in Set.Ioi R, maj v := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi hR_pos.le]
      exact MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        ((Set.Ioc_union_Ioc_eq_Ioc zero_le_one hR1) ▸ hmaj1.union hmaj2) hmaj3
    have hsplit2 : ∫ v in Set.Ioc (0 : ℝ) R, maj v =
        (∫ v in Set.Ioc (0 : ℝ) 1, maj v) + ∫ v in Set.Ioc 1 R, maj v := by
      rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one hR1]
      exact MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl)
        measurableSet_Ioc hmaj1 hmaj2
    have hi1 : ∫ v in Set.Ioc (0 : ℝ) 1, maj v = M * B₀ := by
      have heq : Set.EqOn maj (fun v : ℝ ↦ M * v ^ (a + (N : ℝ) - 1)) (Set.Ioc 0 1) := by
        intro v hv; dsimp only [maj]; split_ifs <;> linarith [hv.1, hv.2]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc heq,
        MeasureTheory.integral_const_mul]
    have hi2 : ∫ v in Set.Ioc (1 : ℝ) R, maj v = M * B₁ := by
      have heq : Set.EqOn maj (fun _ : ℝ ↦ M * max (R ^ (b + (N : ℝ) - 1)) 1)
          (Set.Ioc 1 R) := by
        intro v hv; dsimp only [maj]; split_ifs <;> linarith [hv.1, hv.2]
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc heq, setIntegral_const,
        Real.volume_real_Ioc_of_le hR1, smul_eq_mul]
      dsimp only [B₁]; ring
    have hi3 : ∫ v in Set.Ioi R, maj v = 0 := by
      have heq : Set.EqOn maj 0 (Set.Ioi R) := by
        intro v hv; have hvR : R < v := Set.mem_Ioi.mp hv
        dsimp only [maj, Pi.zero_apply]; split_ifs <;> linarith
      rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq]; simp
    rw [hsplit1, hsplit2, hi1, hi2, hi3, add_zero, ← mul_add] at hnorm_le
    exact hnorm_le
  calc |z.im| ^ N * ‖fourierMellinPhi g z‖
      ≤ ‖∏ k ∈ Finset.range N, (z + (k : ℂ))‖ * ‖fourierMellinPhi g z‖ :=
        mul_le_mul_of_nonneg_right hprod_ge (norm_nonneg _)
    _ ≤ M * (B₀ + B₁) := by linarith
    _ ≤ M * (B₀ + B₁) + 1 := by linarith

/-- Rapid vertical decay of `fourierMellinPhi g` on closed strips `a ≤ Re z ≤ b` with `0 < a`
(`§5`, `(5.4)`). -/
theorem fourierMellinPhi_rpow_decay {h : ℕ} (_hh : 1 ≤ h) {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) {a b : ℝ} (ha : 0 < a) :
    ∀ M : ℝ, ∃ C > 0, ∀ z : ℂ, a ≤ z.re → z.re ≤ b →
      ‖fourierMellinPhi g z‖ ≤ C * (1 + |z.im|) ^ (-M) := by
  intro M
  let N : ℕ := Nat.ceil (max M 0)
  obtain ⟨C₀, _, hdec₀⟩ := fourierMellinPhi_rapid_decay hg ha (b := b) 0
  obtain ⟨CN, _, hdecN⟩ := fourierMellinPhi_rapid_decay hg ha (b := b) N
  let C : ℝ := (2 : ℝ) ^ N * (C₀ + CN)
  refine ⟨C, by positivity, fun z hza hzb ↦ ?_⟩
  have h1 : (1 + |z.im|) ^ M ≤ (1 + |z.im|) ^ (N : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg z.im])
      ((le_max_left M 0).trans (Nat.le_ceil _))
  have h2 : (1 + |z.im|) ^ (N : ℝ) ≤ (2 : ℝ) ^ N * (1 + |z.im| ^ N) := by
    rw [Real.rpow_natCast]
    rcases le_or_gt |z.im| 1 with him | him
    · have := pow_le_pow_left₀ (by linarith [abs_nonneg z.im]) (by linarith : 1 + |z.im| ≤ 2) N
      nlinarith [pow_nonneg (abs_nonneg z.im) N, pow_pos (by norm_num : (0 : ℝ) < 2) N]
    · have := pow_le_pow_left₀ (by linarith [abs_nonneg z.im])
        (by linarith : 1 + |z.im| ≤ 2 * |z.im|) N
      rw [mul_pow] at this
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) N]
  have h0 := hdec₀ z hza hzb; simp only [pow_zero, one_mul] at h0
  have hN := hdecN z hza hzb
  have hprod_le : (1 + |z.im|) ^ M * ‖fourierMellinPhi g z‖ ≤ C := by
    calc (1 + |z.im|) ^ M * ‖fourierMellinPhi g z‖
        ≤ ((2 : ℝ) ^ N * (1 + |z.im| ^ N)) * ‖fourierMellinPhi g z‖ :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg _)
      _ = (2 : ℝ) ^ N * (‖fourierMellinPhi g z‖ + |z.im| ^ N * ‖fourierMellinPhi g z‖) := by
          ring
      _ ≤ (2 : ℝ) ^ N * (C₀ + CN) := by gcongr
  rw [Real.rpow_neg (by linarith [abs_nonneg z.im]), ← div_eq_mul_inv,
    le_div_iff₀ (Real.rpow_pos_of_pos (by linarith [abs_nonneg z.im]) M), mul_comm]
  exact hprod_le

/-! ### Vanishing at `z = 1` and Functional Identity `(5.4)` -/

private lemma integral_Ioi_eq_half_of_even_cplx {φ : ℝ → ℂ} (hφ_int : Integrable φ)
    (hφ_even : ∀ v : ℝ, φ (-v) = φ v) :
    ∫ v in Set.Ioi (0 : ℝ), φ v = (1 / 2 : ℂ) * ∫ v : ℝ, φ v := by
  have h_split : (∫ v in Set.Iic (0 : ℝ), φ v) + ∫ v in Set.Ioi (0 : ℝ), φ v = ∫ v : ℝ, φ v := by
    simpa [Set.compl_Iic] using integral_add_compl measurableSet_Iic hφ_int
  have h_ic : ∫ v in Set.Iic (0 : ℝ), φ v = ∫ v in Set.Ici (0 : ℝ), φ v := by
    rw [← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Ici,
      ← integral_neg_eq_self ((Set.Iic (0 : ℝ)).indicator φ) volume]
    congr 1 with v
    by_cases hv : 0 ≤ v
    · rw [Set.indicator_of_mem (show -v ∈ Set.Iic (0 : ℝ) by simp; linarith),
        Set.indicator_of_mem (show v ∈ Set.Ici (0 : ℝ) by simp; linarith), hφ_even]
    · rw [Set.indicator_of_notMem (show -v ∉ Set.Iic (0 : ℝ) by simp; linarith),
        Set.indicator_of_notMem (show v ∉ Set.Ici (0 : ℝ) by simp; linarith)]
  rw [h_ic, integral_Ici_eq_integral_Ioi] at h_split
  linear_combination (1 / 2 : ℂ) * h_split

/-- **`Lemma \ref{lem:Fourier-Mellin}`**: `Φ(1) = 0`, cancelling the simple pole of `D_𝔖(z)`
at `z = 1` (`§5`, `(5.4)`--`(5.5)`). -/
theorem fourierMellinPhi_one_eq_zero {h : ℕ} (_hh : 1 ≤ h) {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) :
    fourierMellinPhi g 1 = 0 := by
  let gC : ℝ → ℂ := fun u ↦ (g u : ℂ)
  let φ : ℝ → ℂ := fun v ↦ fourierTransform gC v
  obtain ⟨hg_cont, _, hg0, _, _⟩ := timeWeight_props hg
  obtain ⟨hφ_cont, hφ_even, hφ_supp⟩ := fourier_timeWeight_props hg
  have hgC_cont : Continuous gC := Complex.continuous_ofReal.comp hg_cont.continuous
  have hgC_int : Integrable gC := Complex.ofRealCLM.integrable_comp (integrable_timeWeight hg)
  have hφ_eq_four : φ = 𝓕 gC := by
    ext v
    rw [show φ v = fourierTransform gC v from rfl, fourierTransform_def,
      Real.fourier_real_eq_integral_exp_smul]
    congr 1 with t; rw [smul_eq_mul, mul_comm]; congr 2; push_cast; ring
  let R : ℝ := (h : ℝ) + 1
  have hφ_int : Integrable φ := by
    have hcomp : HasCompactSupport φ := HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -R) (b := R)) fun v hv ↦ by
      by_contra hnot
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      have hgt : R < |v| := by
        rcases hnot with h1 | h2
        · exact lt_abs.mpr (Or.inr (by linarith))
        · exact lt_abs.mpr (Or.inl h2)
      exact hv (hφ_supp v (by dsimp only [R] at hgt; linarith))
    exact hφ_cont.continuous.integrable_of_hasCompactSupport hcomp
  have hinv :=
    congrFun (Continuous.fourierInv_fourier_eq hgC_cont hgC_int (hφ_eq_four ▸ hφ_int)) 0
  rw [← hφ_eq_four, Real.fourierInv_eq_fourier_neg, neg_zero,
    Real.fourier_real_eq_integral_exp_smul] at hinv
  have hint_zero : ∫ v : ℝ, φ v = 0 := by
    simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_smul] at hinv
    simpa [gC, hg0] using hinv
  rw [fourierMellinPhi_def, mellinTransform_def]
  have hrew : (∫ v in Set.Ioi (0 : ℝ), φ v * (v : ℂ) ^ ((1 : ℂ) - 1)) =
      ∫ v in Set.Ioi (0 : ℝ), φ v := by
    congr 1 with v; simp
  rw [hrew, integral_Ioi_eq_half_of_even_cplx hφ_int hφ_even, hint_zero, mul_zero]

private lemma fourierTransform_even_eq_Ioi {h : ℕ} {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) (v : ℝ) :
    fourierTransform (fun u ↦ (g u : ℂ)) v =
      ∫ t in Set.Ioi (0 : ℝ), (g t : ℂ) *
        (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (t : ℂ)) +
         Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (t : ℂ))) := by
  obtain ⟨hg_cont, hg_even, _, _, _⟩ := timeWeight_props hg
  let f : ℝ → ℂ := fun t ↦
    (g t : ℂ) * Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (t : ℂ))
  have hf_int : Integrable f := by
    refine ((Complex.ofRealCLM.integrable_comp (integrable_timeWeight hg)).bdd_mul (c := 1)
      (by fun_prop : Continuous fun t : ℝ ↦
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (t : ℂ))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)).congr
      (Filter.Eventually.of_forall fun t ↦ mul_comm _ _)
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (t : ℂ) =
        ((-2 * Real.pi * v * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have h_split : (∫ t in Set.Iic (0 : ℝ), f t) + ∫ t in Set.Ioi (0 : ℝ), f t = ∫ t : ℝ, f t := by
    simpa [Set.compl_Iic] using integral_add_compl measurableSet_Iic hf_int
  have h_ic : ∫ t in Set.Iic (0 : ℝ), f t = ∫ t in Set.Ioi (0 : ℝ), f (-t) := by
    rw [← integral_Ici_eq_integral_Ioi, ← integral_indicator measurableSet_Iic,
      ← integral_indicator measurableSet_Ici,
      ← integral_neg_eq_self ((Set.Iic (0 : ℝ)).indicator f) volume]
    congr 1 with t
    by_cases ht : 0 ≤ t
    · rw [Set.indicator_of_mem (show -t ∈ Set.Iic (0 : ℝ) by simp; linarith),
        Set.indicator_of_mem (show t ∈ Set.Ici (0 : ℝ) by simp; linarith)]
    · rw [Set.indicator_of_notMem (show -t ∉ Set.Iic (0 : ℝ) by simp; linarith),
        Set.indicator_of_notMem (show t ∉ Set.Ici (0 : ℝ) by simp; linarith)]
  have hf_neg_int : Integrable (fun t ↦ f (-t)) := hf_int.comp_neg
  rw [fourierTransform_def, ← h_split, h_ic,
    ← integral_add hf_neg_int.integrableOn hf_int.integrableOn]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  dsimp only [f]
  rw [hg_even t]
  have he : -2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * ((-t : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (t : ℂ) := by
    push_cast; ring
  rw [he]; ring

private lemma cpow_ofReal_mul_I_add_neg {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ((r : ℂ) * Complex.I) ^ (-z) + (-((r : ℂ) * Complex.I)) ^ (-z) =
      (r : ℂ) ^ (-z) * (2 * Complex.cos ((Real.pi : ℂ) * z / 2)) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hw1_ne : (r : ℂ) * Complex.I ≠ 0 := mul_ne_zero hr_ne Complex.I_ne_zero
  have hw2_ne : -((r : ℂ) * Complex.I) ≠ 0 := neg_ne_zero.mpr hw1_ne
  have harg1 : ((r : ℂ) * Complex.I).arg = Real.pi / 2 := by
    rw [Complex.arg_real_mul Complex.I hr, Complex.arg_I]
  have harg2 : (-((r : ℂ) * Complex.I)).arg = -(Real.pi / 2) := by
    rw [show -((r : ℂ) * Complex.I) = (r : ℂ) * (-Complex.I) by ring,
      Complex.arg_real_mul (-Complex.I) hr, Complex.arg_neg_I]
  have hnorm1 : ‖(r : ℂ) * Complex.I‖ = r := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hr.le]
  have hnorm2 : ‖-((r : ℂ) * Complex.I)‖ = r := by
    rw [norm_neg, hnorm1]
  have hlog1 : Complex.log ((r : ℂ) * Complex.I) =
      (Real.log r : ℂ) + (Real.pi / 2 : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [Complex.log_re, hnorm1]; simp
    · rw [Complex.log_im, harg1]; simp
  have hlog2 : Complex.log (-((r : ℂ) * Complex.I)) =
      (Real.log r : ℂ) - (Real.pi / 2 : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [Complex.log_re, hnorm2]; simp
    · rw [Complex.log_im, harg2]; simp
  rw [Complex.cpow_def_of_ne_zero hw1_ne, Complex.cpow_def_of_ne_zero hw2_ne,
    Complex.cpow_def_of_ne_zero hr_ne, hlog1, hlog2, ← Complex.ofReal_log hr.le]
  have he1 : ((Real.log r : ℂ) + (Real.pi / 2 : ℂ) * Complex.I) * (-z) =
      (Real.log r : ℂ) * (-z) + -((Real.pi : ℂ) * z / 2) * Complex.I := by ring
  have he2 : ((Real.log r : ℂ) - (Real.pi / 2 : ℂ) * Complex.I) * (-z) =
      (Real.log r : ℂ) * (-z) + ((Real.pi : ℂ) * z / 2) * Complex.I := by ring
  rw [he1, he2, Complex.exp_add, Complex.exp_add, Complex.cos.eq_1]
  ring

private lemma fourierMellinPhi_eq_chi_mul_weightMellinG_strip {h : ℕ} {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) {z : ℂ}
    (hz0 : 0 < z.re) (hz1 : z.re < 1) :
    fourierMellinPhi g z = zetaFunctionalFactorOneSub z * weightMellinG g (1 - z) := by
  let φ : ℝ → ℂ := fun v ↦ fourierTransform (fun u ↦ (g u : ℂ)) v
  let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  obtain ⟨hg_cont, _, _, ⟨C₀, hC₀, hb₀⟩, hdec⟩ := timeWeight_props hg
  obtain ⟨hφ_cont, _, hφ_supp⟩ := fourier_timeWeight_props hg
  let R : ℝ := (h : ℝ) + 1
  have hR_pos : 0 < R := by dsimp only [R]; positivity
  have hR1 : 1 ≤ R := by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) h]
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    hφ_cont.continuous.continuousOn
  let M : ℝ := max M₀ 1
  have hφ_bd : ∀ v : ℝ, 0 ≤ v → ‖φ v‖ ≤ M := fun v hv0 ↦ by
    by_cases hvR : v ≤ R
    · exact (hM₀ v ⟨hv0, hvR⟩).trans (le_max_left M₀ 1)
    · push Not at hvR
      have h0 : φ v = 0 := hφ_supp v (by dsimp only [R] at hvR; rw [abs_of_nonneg hv0]; linarith)
      rw [h0, norm_zero]
      exact (by positivity : (0 : ℝ) ≤ M)
  have h_lhs_tendsto : Tendsto
      (fun a : ℝ ↦ ∫ v in Set.Ioi (0 : ℝ),
        φ v * (v : ℂ) ^ (z - 1) * Complex.exp (-(a : ℂ) * (v : ℂ)))
      (𝓝[>] 0) (𝓝 (fourierMellinPhi g z)) := by
    let maj : ℝ → ℝ := fun v ↦
      if v ≤ 0 then 0 else if v ≤ 1 then M * v ^ (z.re - 1) else if v ≤ R then M * v ^ (z.re - 1)
      else 0
    have hmaj_int : Integrable maj μ := by
      have h1 : IntegrableOn maj (Set.Ioc 0 R) := by
        have hint : IntegrableOn (fun v : ℝ ↦ M * v ^ (z.re - 1)) (Set.Ioc 0 R) :=
          (intervalIntegrable_iff_integrableOn_Ioc_of_le hR_pos.le).mp
            ((intervalIntegral.intervalIntegrable_rpow'
              (by linarith : (-1 : ℝ) < z.re - 1)).const_mul M)
        refine hint.congr_fun (fun v hv ↦ ?_) measurableSet_Ioc
        dsimp only [maj]; split_ifs <;> linarith [hv.1, hv.2]
      have h2 : IntegrableOn maj (Set.Ioi R) := by
        refine (integrableOn_zero (μ := volume) (s := Set.Ioi R)).congr_fun (fun v hv ↦ ?_)
          measurableSet_Ioi
        have hvR : R < v := Set.mem_Ioi.mp hv
        dsimp only [maj]; split_ifs <;> linarith
      change IntegrableOn maj (Set.Ioi 0)
      rw [← Set.Ioc_union_Ioi_eq_Ioi hR_pos.le]
      exact h1.union h2
    have hmeas : ∀ᶠ (a : ℝ) in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
        (fun v : ℝ ↦ φ v * (v : ℂ) ^ (z - 1) * Complex.exp (-(a : ℂ) * (v : ℂ))) μ := by
      filter_upwards with a
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (hφ_cont.continuous.continuousOn.mul ?_).mul (by fun_prop)
      exact ContinuousOn.cpow_const continuous_ofReal.continuousOn fun v hv ↦
        Or.inl (by simp only [Complex.ofReal_re]; exact Set.mem_Ioi.mp hv)
    have hbound : ∀ᶠ (a : ℝ) in 𝓝[>] (0 : ℝ), ∀ᵐ v ∂μ,
        ‖φ v * (v : ℂ) ^ (z - 1) * Complex.exp (-(a : ℂ) * (v : ℂ))‖ ≤ maj v := by
      filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      have hv_pos : 0 < v := Set.mem_Ioi.mp hv
      rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv_pos, sub_re, one_re,
        Complex.norm_exp, show (-(a : ℂ) * (v : ℂ)).re = -(a * v) by simp]
      have hexp : Real.exp (-(a * v)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      dsimp only [maj]
      rw [ite_eq_right_iff.mpr fun hle ↦ absurd hv_pos (not_lt.mpr hle)]
      split_ifs with hv1 hvR
      · calc ‖φ v‖ * v ^ (z.re - 1) * Real.exp (-(a * v))
            ≤ M * v ^ (z.re - 1) * 1 := by
              gcongr; exact hφ_bd v hv_pos.le
          _ = M * v ^ (z.re - 1) := by ring
      · calc ‖φ v‖ * v ^ (z.re - 1) * Real.exp (-(a * v))
            ≤ M * v ^ (z.re - 1) * 1 := by
              gcongr; exact hφ_bd v hv_pos.le
          _ = M * v ^ (z.re - 1) := by ring
      · push Not at hvR
        have h0 : φ v = 0 :=
          hφ_supp v (by dsimp only [R] at hvR; rw [abs_of_pos hv_pos]; linarith)
        rw [h0, norm_zero, zero_mul, zero_mul]
    have hlim : ∀ᵐ v ∂μ, Tendsto
        (fun a : ℝ ↦ φ v * (v : ℂ) ^ (z - 1) * Complex.exp (-(a : ℂ) * (v : ℂ)))
        (𝓝[>] 0) (𝓝 (φ v * (v : ℂ) ^ (z - 1))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v _
      have hcont : Continuous (fun a : ℝ ↦
          φ v * (v : ℂ) ^ (z - 1) * Complex.exp (-(a : ℂ) * (v : ℂ))) := by fun_prop
      simpa using ((hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
    rw [fourierMellinPhi_def, mellinTransform_def]
    exact MeasureTheory.tendsto_integral_filter_of_dominated_convergence maj hmeas hbound hmaj_int
      hlim
  have h_swap_id : ∀ a : ℝ, 0 < a →
      (∫ v in Set.Ioi (0 : ℝ), φ v * (v : ℂ) ^ (z - 1) * Complex.exp (-(a : ℂ) * (v : ℂ))) =
        ∫ t in Set.Ioi (0 : ℝ), (g t : ℂ) * Complex.Gamma z *
          (((a : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z) +
           ((a : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z)) := by
    intro a ha
    let F : ℝ → ℝ → ℂ := fun v t ↦ (g t : ℂ) * (v : ℂ) ^ (z - 1) *
      (Complex.exp (-((a : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) * (v : ℂ)) +
       Complex.exp (-((a : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) * (v : ℂ)))
    let F_meas : ℝ × ℝ → ℂ := fun p ↦
      if 0 < p.1 then
        (g p.2 : ℂ) * Complex.exp (Complex.log (p.1 : ℂ) * (z - 1)) *
          (Complex.exp (-((a : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ)) * (p.1 : ℂ)) +
           Complex.exp (-((a : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ)) * (p.1 : ℂ)))
      else 0
    have hF_meas_fn : Measurable F_meas := by
      refine Measurable.ite (measurableSet_lt measurable_const measurable_fst) ?_ measurable_const
      refine ((Complex.continuous_ofReal.comp
        (hg_cont.continuous.comp continuous_snd)).measurable.mul ?_).mul ?_
      · exact (((Complex.continuous_ofReal.comp continuous_fst).measurable.clog).mul
          measurable_const).cexp
      · exact ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (-((a : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ)) *
            (p.1 : ℂ))).measurable).add
          ((by fun_prop : Continuous fun p : ℝ × ℝ ↦
          Complex.exp (-((a : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ)) *
            (p.1 : ℂ))).measurable)
    have hF_ae : Function.uncurry F =ᵐ[μ.prod μ] F_meas := by
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioi)] with p hp
      have hv_pos : 0 < p.1 := Set.mem_Ioi.mp hp
      have hv_ne : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
      rw [Function.uncurry_def]; dsimp only [F, F_meas]
      rw [ite_eq_left_iff.mpr (fun hle ↦ absurd hv_pos hle), Complex.cpow_def_of_ne_zero hv_ne]
    have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ.prod μ) :=
      hF_meas_fn.aestronglyMeasurable.congr hF_ae.symm
    have hv_int : Integrable (fun v : ℝ ↦ 2 * (v ^ (z.re - 1) * Real.exp (-(a * v)))) μ :=
      (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hz0 ha).const_mul 2
    have ht_int : Integrable (fun t : ℝ ↦ |g t|) μ :=
      (integrable_timeWeight hg).norm.integrableOn
    have hF_int : Integrable (Function.uncurry F) (μ.prod μ) := by
      refine (hv_int.mul_prod ht_int).mono hF_meas ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioi)] with p hp
      have hv_pos : 0 < p.1 := Set.mem_Ioi.mp hp
      rw [Function.uncurry_def]; dsimp only [F]
      rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (abs_nonneg _))]
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_cpow_eq_rpow_re_of_pos hv_pos,
        sub_re, one_re]
      have hsum_exp :
          ‖Complex.exp (-((a : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ)) * (p.1 : ℂ)) +
            Complex.exp (-((a : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ)) * (p.1 : ℂ))‖ ≤
            2 * Real.exp (-(a * p.1)) := by
        have h1 :
            ‖Complex.exp
              (-((a : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ)) * (p.1 : ℂ))‖ =
              Real.exp (-(a * p.1)) := by
          rw [Complex.norm_exp]
          congr 1; simp
        have h2 :
            ‖Complex.exp
              (-((a : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ)) * (p.1 : ℂ))‖ =
              Real.exp (-(a * p.1)) := by
          rw [Complex.norm_exp]
          congr 1; simp
        calc ‖_‖ ≤ ‖Complex.exp
              (-((a : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ)) * (p.1 : ℂ))‖ +
              ‖Complex.exp
              (-((a : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (p.2 : ℂ)) * (p.1 : ℂ))‖ :=
                norm_add_le _ _
          _ = 2 * Real.exp (-(a * p.1)) := by rw [h1, h2]; ring
      calc (|g p.2| * p.1 ^ (z.re - 1)) * ‖_‖
          ≤ (|g p.2| * p.1 ^ (z.re - 1)) * (2 * Real.exp (-(a * p.1))) :=
            mul_le_mul_of_nonneg_left hsum_exp (by positivity)
        _ = 2 * (p.1 ^ (z.re - 1) * Real.exp (-(a * p.1))) * |g p.2| := by ring
    have hswap := MeasureTheory.integral_integral_swap hF_int
    have h_lhs : (∫ v in Set.Ioi (0 : ℝ),
          φ v * (v : ℂ) ^ (z - 1) * Complex.exp (-(a : ℂ) * (v : ℂ))) =
        ∫ v in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi (0 : ℝ), F v t := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
      dsimp only [φ]
      rw [fourierTransform_even_eq_Ioi hg v, mul_assoc, ← integral_mul_const]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      dsimp only [F]
      have h1 : Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (t : ℂ)) *
          Complex.exp (-(a : ℂ) * (v : ℂ)) =
          Complex.exp (-((a : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) * (v : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      have h2 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (v : ℂ) * (t : ℂ)) *
          Complex.exp (-(a : ℂ) * (v : ℂ)) =
          Complex.exp (-((a : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) * (v : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; ring
      rw [← h1, ← h2]; ring
    have h_rhs : (∫ t in Set.Ioi (0 : ℝ), ∫ v in Set.Ioi (0 : ℝ), F v t) =
        ∫ t in Set.Ioi (0 : ℝ), (g t : ℂ) * Complex.Gamma z *
          (((a : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z) +
           ((a : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z)) := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      let w₁ : ℂ := (a : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)
      let w₂ : ℂ := (a : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)
      have hw₁_re : 0 < w₁.re := by simp [w₁, ha]
      have hw₂_re : 0 < w₂.re := by simp [w₂, ha]
      have hint_w : ∀ w : ℂ, 0 < w.re →
          Integrable (fun v : ℝ ↦ (v : ℂ) ^ (z - 1) * Complex.exp (-w * (v : ℂ))) μ := by
        intro w hw
        have haes : AEStronglyMeasurable
            (fun v : ℝ ↦ (v : ℂ) ^ (z - 1) * Complex.exp (-w * (v : ℂ))) μ := by
          refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
          refine (ContinuousOn.cpow_const continuous_ofReal.continuousOn fun v hv ↦
            Or.inl (by simp only [Complex.ofReal_re]; exact Set.mem_Ioi.mp hv)).mul
            (by fun_prop)
        refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi hz0 hw).mono' haes ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        have hv_pos : 0 < v := Set.mem_Ioi.mp hv
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hv_pos, sub_re, one_re,
          Complex.norm_exp, show (-w * (v : ℂ)).re = -(w.re * v) by simp]
      have heq_f : (fun v : ℝ ↦ F v t) = fun v : ℝ ↦
          (g t : ℂ) * ((v : ℂ) ^ (z - 1) * Complex.exp (-w₁ * (v : ℂ)) +
            (v : ℂ) ^ (z - 1) * Complex.exp (-w₂ * (v : ℂ))) := by
        ext v; dsimp only [F, w₁, w₂]; ring
      rw [heq_f, MeasureTheory.integral_const_mul,
        MeasureTheory.integral_add (hint_w w₁ hw₁_re) (hint_w w₂ hw₂_re),
        LaplaceTransform.integral_cpow_mul_exp_neg_mul_Ioi_complex hz0 hw₁_re,
        LaplaceTransform.integral_cpow_mul_exp_neg_mul_Ioi_complex hz0 hw₂_re]
      ring
    rw [h_lhs, hswap, h_rhs]
  obtain ⟨C₂, hC₂, hb₂⟩ := hdec 2
  let K : ℝ := 2 * ‖Complex.Gamma z‖ * Real.exp ((Real.pi / 2) * |z.im|) * (2 * Real.pi) ^ (-z.re)
  let maj_t : ℝ → ℝ := fun t ↦
    if t ≤ 0 then 0 else if t ≤ 1 then K * C₀ else K * C₂ * t ^ (-2 : ℝ)
  have hmaj_t_int : Integrable maj_t μ := by
    have h1 : IntegrableOn maj_t (Set.Ioc 0 1) := by
      have hint : IntegrableOn (fun _ : ℝ ↦ K * C₀) (Set.Ioc 0 1) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
      dsimp only [maj_t]; split_ifs <;> linarith [ht.1, ht.2]
    have h2 : IntegrableOn maj_t (Set.Ioi 1) := by
      have hint : IntegrableOn (fun t : ℝ ↦ (K * C₂) * t ^ (-2 : ℝ)) (Set.Ioi 1) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul (K * C₂)
      refine hint.congr_fun (fun t ht ↦ ?_) measurableSet_Ioi
      have ht1 : 1 < t := Set.mem_Ioi.mp ht
      dsimp only [maj_t]; split_ifs <;> linarith
    change IntegrableOn maj_t (Set.Ioi 0)
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ)]
    exact h1.union h2
  have h_rhs_meas : ∀ᶠ (a : ℝ) in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (fun t : ℝ ↦
      (g t : ℂ) * Complex.Gamma z *
        (((a : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z) +
         ((a : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z))) μ := by
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine ((Complex.continuous_ofReal.comp hg_cont.continuous).continuousOn.mul
      continuousOn_const).mul (ContinuousOn.add ?_ ?_)
    · refine ContinuousOn.cpow_const (by fun_prop) fun t _ ↦ Or.inl ?_
      simp [ha]
    · refine ContinuousOn.cpow_const (by fun_prop) fun t _ ↦ Or.inl ?_
      simp [ha]
  have h_rhs_bd : ∀ᶠ (a : ℝ) in 𝓝[>] (0 : ℝ), ∀ᵐ t ∂μ,
      ‖(g t : ℂ) * Complex.Gamma z *
        (((a : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z) +
         ((a : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z))‖ ≤ maj_t t := by
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    have hw_bd : ∀ sgn : ℝ, |sgn| = 1 →
        ‖((a : ℂ) + (sgn : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))) ^ (-z)‖ ≤
          Real.exp ((Real.pi / 2) * |z.im|) * (2 * Real.pi) ^ (-z.re) * t ^ (-z.re) := by
      intro sgn hsgn
      let w : ℂ := (a : ℂ) + (sgn : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (t : ℂ))
      have hw_re : 0 < w.re := by simp [w, ha]
      have hw_arg : |w.arg| ≤ Real.pi / 2 :=
        (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hw_re)).le
      have hexp_bd : Real.exp (-(w.arg * (-z).im)) ≤ Real.exp ((Real.pi / 2) * |z.im|) := by
        refine Real.exp_le_exp.mpr ?_
        rw [Complex.neg_im, mul_neg, neg_neg]
        calc w.arg * z.im ≤ |w.arg * z.im| := le_abs_self _
          _ = |w.arg| * |z.im| := abs_mul _ _
          _ ≤ (Real.pi / 2) * |z.im| := by gcongr
      have hnorm_ge : 2 * Real.pi * t ≤ ‖w‖ := by
        have hsq : (2 * Real.pi * t) ^ 2 ≤ ‖w‖ ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          have hre_w : w.re = a := by simp [w]
          have him_w : w.im = sgn * (2 * Real.pi * t) := by simp [w]
          rw [hre_w, him_w,
            show sgn * (2 * Real.pi * t) * (sgn * (2 * Real.pi * t)) =
              sgn ^ 2 * (2 * Real.pi * t) ^ 2 by ring,
            ← sq_abs sgn, hsgn, one_pow, one_mul]
          nlinarith [sq_nonneg a]
        exact (Real.sqrt_sq (by positivity : 0 ≤ 2 * Real.pi * t)).symm.trans_le
          ((Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (norm_nonneg w)))
      have hrpow_bd : ‖w‖ ^ (-z.re) ≤ (2 * Real.pi * t) ^ (-z.re) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hnorm_ge (by linarith)
      have hcpow := Complex.norm_cpow_le w (-z)
      rw [Complex.neg_re, div_eq_mul_inv, ← Real.exp_neg] at hcpow
      calc ‖w ^ (-z)‖ ≤ ‖w‖ ^ (-z.re) * Real.exp (-(w.arg * (-z).im)) := hcpow
        _ ≤ (2 * Real.pi * t) ^ (-z.re) * Real.exp ((Real.pi / 2) * |z.im|) :=
            mul_le_mul hrpow_bd hexp_bd (Real.exp_pos _).le
              (Real.rpow_nonneg (by positivity) (-z.re))
        _ = Real.exp ((Real.pi / 2) * |z.im|) * (2 * Real.pi) ^ (-z.re) * t ^ (-z.re) := by
            rw [Real.mul_rpow (by positivity) ht_pos.le]; ring
    have h1 := hw_bd 1 (by norm_num)
    have h2 := hw_bd (-1) (by norm_num)
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_neg, neg_mul,
      ← sub_eq_add_neg] at h1 h2
    have hsum_w :
        ‖((a : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z) +
          ((a : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z)‖ ≤
          2 * Real.exp ((Real.pi / 2) * |z.im|) * (2 * Real.pi) ^ (-z.re) * t ^ (-z.re) := by
      calc ‖_‖ ≤ ‖((a : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z)‖ +
            ‖((a : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z)‖ := norm_add_le _ _
        _ ≤ _ := by linarith
    have hbd_gen :
        ‖(g t : ℂ) * Complex.Gamma z *
          (((a : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z) +
           ((a : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z))‖ ≤
          K * (|g t| * t ^ (-z.re)) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      calc |g t| * ‖Complex.Gamma z‖ * ‖_‖
          ≤ |g t| * ‖Complex.Gamma z‖ *
              (2 * Real.exp ((Real.pi / 2) * |z.im|) *
                (2 * Real.pi) ^ (-z.re) * t ^ (-z.re)) := by
            gcongr
        _ = K * (|g t| * t ^ (-z.re)) := by dsimp only [K]; ring
    dsimp only [maj_t]
    rw [ite_eq_right_iff.mpr fun hle ↦ absurd ht_pos (not_lt.mpr hle)]
    split_ifs with ht1
    · have hgt_le : |g t| * t ^ (-z.re) ≤ C₀ := by
        have h1' : |g t| ≤ C₀ * t ^ 2 := hb₀ t
        have h2' : t ^ (2 : ℝ) * t ^ (-z.re) = t ^ (2 - z.re) := by
          rw [← Real.rpow_add ht_pos, ← sub_eq_add_neg]
        have h3' : t ^ (2 - z.re) ≤ 1 := Real.rpow_le_one ht_pos.le ht1 (by linarith)
        calc |g t| * t ^ (-z.re) ≤ (C₀ * t ^ 2) * t ^ (-z.re) :=
              mul_le_mul_of_nonneg_right h1' (Real.rpow_nonneg ht_pos.le _)
          _ = C₀ * (t ^ (2 : ℝ) * t ^ (-z.re)) := by rw [Real.rpow_two]; ring
          _ ≤ C₀ * 1 := by rw [h2']; exact mul_le_mul_of_nonneg_left h3' hC₀.le
          _ = C₀ := mul_one _
      exact hbd_gen.trans (mul_le_mul_of_nonneg_left hgt_le (by positivity))
    · push Not at ht1
      have hgt_le : |g t| * t ^ (-z.re) ≤ C₂ * t ^ (-2 : ℝ) := by
        have hgv : |g t| ≤ C₂ * t ^ (-2 : ℝ) := by
          have h1' := hb₂ t; rw [abs_of_pos ht_pos] at h1'
          rw [Real.rpow_neg ht_pos.le, Real.rpow_two, ← div_eq_mul_inv,
            le_div_iff₀ (pow_pos ht_pos 2), mul_comm]
          exact h1'
        have hpow : t ^ (-z.re) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht1.le (by linarith)
        calc |g t| * t ^ (-z.re) ≤ (C₂ * t ^ (-2 : ℝ)) * 1 :=
              mul_le_mul hgv hpow (Real.rpow_nonneg ht_pos.le _) (by positivity)
          _ = C₂ * t ^ (-2 : ℝ) := mul_one _
      exact hbd_gen.trans (by
        calc K * (|g t| * t ^ (-z.re)) ≤ K * (C₂ * t ^ (-2 : ℝ)) :=
              mul_le_mul_of_nonneg_left hgt_le (by positivity)
          _ = K * C₂ * t ^ (-2 : ℝ) := by ring)
  have h_rhs_lim : ∀ᵐ t ∂μ, Tendsto (fun a : ℝ ↦
      (g t : ℂ) * Complex.Gamma z *
        (((a : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z) +
         ((a : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z)))
      (𝓝[>] 0) (𝓝 (zetaFunctionalFactorOneSub z * ((g t : ℂ) * (t : ℂ) ^ ((1 - z) - 1)))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    let r : ℝ := 2 * Real.pi * t
    have hr_pos : 0 < r := by positivity
    have hslit1 : (r : ℂ) * Complex.I ∈ Complex.slitPlane :=
      Or.inr (by simp [hr_pos.ne'])
    have hslit2 : -((r : ℂ) * Complex.I) ∈ Complex.slitPlane :=
      Or.inr (by simp [hr_pos.ne'])
    have hcont1 : ContinuousAt (fun a : ℝ ↦
        ((a : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z)) 0 := by
      have hlin : Continuous (fun a : ℝ ↦ (a : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) :=
        by fun_prop
      refine hlin.continuousAt.cpow continuousAt_const ?_
      simpa [r, mul_comm, mul_assoc, mul_left_comm] using hslit1
    have hcont2 : ContinuousAt (fun a : ℝ ↦
        ((a : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z)) 0 := by
      have hlin : Continuous (fun a : ℝ ↦ (a : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) :=
        by fun_prop
      refine hlin.continuousAt.cpow continuousAt_const ?_
      simpa [r, mul_comm, mul_assoc, mul_left_comm] using hslit2
    have hlim : Tendsto (fun a : ℝ ↦ (g t : ℂ) * Complex.Gamma z *
        (((a : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z) +
         ((a : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z)))
        (𝓝[>] (0 : ℝ))
        (𝓝 ((g t : ℂ) * Complex.Gamma z *
          (((0 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z) +
           ((0 : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z)))) :=
      tendsto_const_nhds.mul
        ((hcont1.tendsto.mono_left nhdsWithin_le_nhds).add
          (hcont2.tendsto.mono_left nhdsWithin_le_nhds))
    have heq : (g t : ℂ) * Complex.Gamma z *
        (((0 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z) +
         ((0 : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z)) =
        zetaFunctionalFactorOneSub z * ((g t : ℂ) * (t : ℂ) ^ ((1 - z) - 1)) := by
      rw [show (0 : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = (r : ℂ) * Complex.I by
          dsimp only [r]; push_cast; ring,
        show (0 : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) = -((r : ℂ) * Complex.I) by
          dsimp only [r]; push_cast; ring,
        cpow_ofReal_mul_I_add_neg hr_pos z,
        show (r : ℂ) ^ (-z) = ((2 * Real.pi : ℝ) : ℂ) ^ (-z) * (t : ℂ) ^ (-z) by
          dsimp only [r]
          rw [Complex.ofReal_mul]
          exact Complex.mul_cpow_ofReal_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
            ht_pos.le (-z),
        zetaFunctionalFactorOneSub_def]
      rw [show ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) by push_cast; ring,
        show (1 - z : ℂ) - 1 = -z by ring]
      ring
    rw [heq] at hlim; exact hlim
  have h_rhs_tendsto : Tendsto (fun a : ℝ ↦
      ∫ t in Set.Ioi (0 : ℝ), (g t : ℂ) * Complex.Gamma z *
        (((a : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z) +
         ((a : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z)))
      (𝓝[>] 0) (𝓝 (zetaFunctionalFactorOneSub z * weightMellinG g (1 - z))) := by
    have ht := MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      maj_t h_rhs_meas h_rhs_bd hmaj_t_int h_rhs_lim
    rwa [MeasureTheory.integral_const_mul, ← mellinTransform_def, ← weightMellinG_def] at ht
  have h_eq_fn : (fun a : ℝ ↦ ∫ v in Set.Ioi (0 : ℝ),
        φ v * (v : ℂ) ^ (z - 1) * Complex.exp (-(a : ℂ) * (v : ℂ))) =ᶠ[𝓝[>] 0]
      fun a : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), (g t : ℂ) * Complex.Gamma z *
        (((a : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z) +
         ((a : ℂ) - 2 * (Real.pi : ℂ) * Complex.I * (t : ℂ)) ^ (-z)) := by
    filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
    exact h_swap_id a ha
  exact tendsto_nhds_unique h_lhs_tendsto (h_rhs_tendsto.congr' h_eq_fn.symm)

/-- **`Lemma \ref{lem:Fourier-Mellin}` (`(5.4)`)**: for `0 < Re z < 3`,
`Φ(z) = χ(1 - z) G(1 - z)`. -/
theorem fourierMellinPhi_eq_chi_mul_weightMellinG {h : ℕ} (hh : 1 ≤ h) {g : ℝ → ℝ}
    (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) {z : ℂ}
    (hz_pos : 0 < z.re) (hz_lt : z.re < 3) :
    fourierMellinPhi g z = zetaFunctionalFactorOneSub z * weightMellinG g (1 - z) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re ∧ w.re < 3}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const)
  have hU_pre : IsPreconnected U :=
    ((convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 3)).isPreconnected
  have h_lhs_an : AnalyticOnNhd ℂ (fourierMellinPhi g) U :=
    (fourierMellinPhi_analyticOnNhd hh hg).mono fun _ hw ↦ hw.1
  have h_rhs_an : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ zetaFunctionalFactorOneSub w * weightMellinG g (1 - w)) U := by
    intro w hw
    have h2pi_ne : (2 * (Real.pi : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    have hpow_an : AnalyticAt ℂ (fun s : ℂ ↦ (2 * (Real.pi : ℂ)) ^ (-s)) w :=
      (Differentiable.const_cpow differentiable_id.neg (Or.inl h2pi_ne)).analyticAt w
    have hgam_diff : DifferentiableOn ℂ Complex.Gamma {s : ℂ | 0 < s.re} := by
      intro s hs
      refine (Complex.differentiableAt_Gamma s fun m hsm ↦ ?_).differentiableWithinAt
      have hre := congrArg Complex.re hsm
      simp only [Complex.neg_re, Complex.natCast_re] at hre
      have hs0 : 0 < s.re := hs
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hgam_an : AnalyticAt ℂ Complex.Gamma w :=
      (hgam_diff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)) w hw.1
    have hcos_an : AnalyticAt ℂ (fun s : ℂ ↦ Complex.cos ((Real.pi : ℂ) * s / 2)) w :=
      (Complex.differentiable_cos.comp
        ((differentiable_const _ |>.mul differentiable_id).div_const 2)).analyticAt w
    have hchi_an : AnalyticAt ℂ zetaFunctionalFactorOneSub w := by
      have hfn : zetaFunctionalFactorOneSub = fun s : ℂ ↦
          2 * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s *
            Complex.cos ((Real.pi : ℂ) * s / 2) := by
        ext s; exact zetaFunctionalFactorOneSub_def s
      rw [hfn]
      exact (((analyticAt_const.mul hpow_an).mul hgam_an).mul hcos_an)
    have hG_an : AnalyticAt ℂ (fun s : ℂ ↦ weightMellinG g (1 - s)) w :=
      (weightMellinG_analyticOnNhd hg (1 - w)
        (by change -2 < (1 - w).re; simp; linarith [hw.2])).comp
        (analyticAt_const.sub analyticAt_id)
    exact hchi_an.mul hG_an
  have h_half_mem : (1 / 2 : ℂ) ∈ U := by
    change 0 < (1 / 2 : ℂ).re ∧ (1 / 2 : ℂ).re < 3; norm_num
  have h_ev : fourierMellinPhi g =ᶠ[𝓝 (1 / 2 : ℂ)]
      fun w : ℂ ↦ zetaFunctionalFactorOneSub w * weightMellinG g (1 - w) := by
    let V : Set ℂ := {w : ℂ | 0 < w.re ∧ w.re < 1}
    have hV_open : IsOpen V :=
      (isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)
    have hV_mem : (1 / 2 : ℂ) ∈ V := by
      change 0 < (1 / 2 : ℂ).re ∧ (1 / 2 : ℂ).re < 1; norm_num
    filter_upwards [hV_open.mem_nhds hV_mem] with w hw
    exact fourierMellinPhi_eq_chi_mul_weightMellinG_strip hg hw.1 hw.2
  exact h_lhs_an.eqOn_of_preconnected_of_eventuallyEq h_rhs_an hU_pre h_half_mem h_ev
    ⟨hz_pos, hz_lt⟩

/-! ### Pole Cancellation at `z = 1` (`(5.5)`) -/

/-- **`Lemma \ref{lem:Fourier-Mellin}` (`(5.5)`)**: `D_𝔖(z) Φ(z)` extends analytically across
`z = 1` to `{z : ℂ | 0 < z.re}` with value `Φ'(1)` at `z = 1`. -/
theorem analyticOnNhd_singularSeriesDirichletCont_mul_fourierMellinPhi {h : ℕ} (hh : 1 ≤ h)
    {g : ℝ → ℝ} (hg : g = timeWeightPlus h ∨ g = timeWeightMinus h) :
    AnalyticOnNhd ℂ
      (Function.update (fun z ↦ singularSeriesDirichletCont z * fourierMellinPhi g z) 1
        (deriv (fourierMellinPhi g) 1))
      {z : ℂ | 0 < z.re} := by
  let F : ℂ → ℂ := Function.update
    (fun z ↦ singularSeriesDirichletCont z * fourierMellinPhi g z) 1
    (deriv (fourierMellinPhi g) 1)
  let P : ℂ → ℂ := fun z ↦ riemannZeta₁ z * riemannZeta (1 + z) * primePairEulerProduct z
  have hP_an : AnalyticAt ℂ P 1 := by
    have hζ₂_an : AnalyticAt ℂ (fun w : ℂ ↦ riemannZeta (1 + w)) 1 := by
      have h12 : (1 + (1 : ℂ)) ≠ 1 := by norm_num
      exact (differentiableOn_riemannZeta.analyticOnNhd isOpen_ne _ h12).comp_of_eq
        (analyticAt_const.add analyticAt_id) rfl
    have hA_an : AnalyticAt ℂ primePairEulerProduct 1 :=
      (differentiableOn_primePairEulerProduct_halfplane.analyticOnNhd
        (isOpen_lt continuous_const Complex.continuous_re)) 1
        (by change (1 / 16 : ℝ) < (1 : ℂ).re; norm_num)
    exact ((RiemannZeta.analyticAt_riemannZeta₁ 1).mul hζ₂_an).mul hA_an
  have hP_one : P 1 = 1 := by
    have htend : Tendsto (fun z : ℂ ↦ (z - 1) • singularSeriesDirichletCont z) (𝓝[≠] 1)
        (𝓝 (P 1)) := by
      refine (hP_an.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {1}ᶜ))).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z (hz : z ≠ 1)
      simp only [smul_eq_mul, P]
      rw [singularSeriesDirichletCont_def, riemannZeta_eq_inv_sub_mul hz]
      have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
      field_simp [hsub]
    have hres := TauCeti.Contour.residue_eq_of_tendsto_sub_mul
      singularSeriesDirichletCont_residue_one.1 htend
    rw [singularSeriesDirichletCont_residue_one.2.2] at hres
    exact hres.symm
  have hΦ_one : fourierMellinPhi g 1 = 0 := fourierMellinPhi_one_eq_zero hh hg
  have hF_eq : F = fun z : ℂ ↦ P z * dslope (fourierMellinPhi g) 1 z := by
    ext z
    by_cases hz : z = 1
    · subst hz
      simp only [F, Function.update_self, hP_one, one_mul, dslope_same]
    · simp only [F, Function.update_of_ne hz, P]
      rw [singularSeriesDirichletCont_def, riemannZeta_eq_inv_sub_mul hz]
      have hdsl : (z - 1) * dslope (fourierMellinPhi g) 1 z = fourierMellinPhi g z := by
        simpa only [smul_eq_mul, hΦ_one, sub_zero] using sub_smul_dslope (fourierMellinPhi g) 1 z
      have hsub : z - 1 ≠ 0 := sub_ne_zero.mpr hz
      rw [← hdsl]
      field_simp [hsub]
  intro z hz
  by_cases hz1 : z = 1
  · subst hz1
    change AnalyticAt ℂ F 1
    rw [hF_eq]
    have hΦ_an : AnalyticAt ℂ (fourierMellinPhi g) 1 :=
      fourierMellinPhi_analyticOnNhd hh hg 1 (by simp)
    exact hP_an.mul (hΦ_an.dslope 1)
  · have h_prod_an :
        AnalyticAt ℂ (fun w ↦ singularSeriesDirichletCont w * fourierMellinPhi g w) z :=
      (analyticOnNhd_singularSeriesDirichletCont z ⟨hz, hz1⟩).mul
        (fourierMellinPhi_analyticOnNhd hh hg z hz)
    refine h_prod_an.congr ?_
    filter_upwards [isOpen_ne.mem_nhds hz1] with w hw
    exact (Function.update_of_ne hw (deriv (fourierMellinPhi g) 1)
      (fun z ↦ singularSeriesDirichletCont z * fourierMellinPhi g z)).symm

end Papers.arxiv_2610_32672
