module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bo Tan, Zhen Zhang, Qing-Long Zhou, "Metric
   Poissonian Pair Correlation Property Part 1: The Case \(n+\log n\)", arXiv:2610.22836 (v2),
   https://arxiv.org/abs/2610.22836. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_22836.Defs

import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-!
# Mellin Kernel, Inversion Representation, and Non-Stationary Phase Decay

This module formalizes the Mellin kernel $K_X(\alpha, t)$, its logarithmic Fourier representation,
pointwise Mellin inversion, the exact integral representation of the dyadic block exponential sum
$F_{H,J}(\alpha)$, and the two-fold integration-by-parts decay estimate outside the localized
frequency band $\mathcal{T}_X = [\pi a X / 2,\, 64 \pi b X]$ from Subsection 3.2 of Bo Tan, Zhen
Zhang, and Qing-Long Zhou, *Metric Poissonian Pair Correlation Property Part 1: The Case $n + \log
n$* (`arXiv:2610.22836v2`).

## Main declarations

- `Papers.arxiv_2610_22836.mellinKernel`, `Papers.arxiv_2610_22836.mellinKernel_def`: the Mellin
  kernel $K_X(\alpha, t) = \int_0^\infty \psi(x / X)\, e(\alpha x)\, x^{-i t}\, dx / x$.
- `Papers.arxiv_2610_22836.exists_mellin_cutoff`: existence of a smooth cutoff
  $\psi \in C_c^\infty((1/2, 16))$ with $0 \le \psi \le 1$ and $\psi = 1$ on $[1, 8]$.
- `Papers.arxiv_2610_22836.integrable_mellinKernel`: integrability of $t \mapsto K_X(\alpha, t)$.
- `Papers.arxiv_2610_22836.dyadicBlockSum_eq_mellin_integral`: exact Mellin representation of
  `Papers.arxiv_2610_22836.dyadicBlockSum`.
- `Papers.arxiv_2610_22836.exists_norm_mellinKernel_le_outside`: non-stationary phase decay
  $|K_X(\alpha, t)| \ll_{a, b} (X + |t|)^{-2}$ for $t \notin [\pi a X / 2,\, 64 \pi b X]$.

## Source correspondence

- Subsection 3.2, Mellin kernel $K_X(\alpha, t)$ and inversion (`n+logn.tex`, lines 777--800):
  `Papers.arxiv_2610_22836.mellinKernel`, `Papers.arxiv_2610_22836.mellinKernel_def`,
  `Papers.arxiv_2610_22836.exists_mellin_cutoff`,
  `Papers.arxiv_2610_22836.integrable_mellinKernel`,
  `Papers.arxiv_2610_22836.dyadicBlockSum_eq_mellin_integral`.
- Subsection 3.2, non-stationary phase kernel bound (`n+logn.tex`, lines 801--822):
  `Papers.arxiv_2610_22836.exists_norm_mellinKernel_le_outside`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ContDiff ENNReal FourierTransform Topology

namespace Papers.arxiv_2610_22836

/-! ### Mellin kernel and smooth cutoff -/

/-- The Mellin kernel $K_X(\alpha, t) = \int_0^\infty \psi(x/X)\, e(\alpha x)\, x^{-i t}\,
\frac{dx}{x}$. -/
noncomputable def mellinKernel (ψ : ℝ → ℝ) (X α t : ℝ) : ℂ :=
  ∫ x in Set.Ioi (0 : ℝ),
    ((ψ (x / X) : ℂ) * CircleMethod.stdExp (α * x) *
      Complex.exp (-Complex.I * (t : ℂ) * (Real.log x : ℂ)) * ((x⁻¹ : ℝ) : ℂ))

/-- Definitional formula for `Papers.arxiv_2610_22836.mellinKernel`. -/
theorem mellinKernel_def (ψ : ℝ → ℝ) (X α t : ℝ) :
    mellinKernel ψ X α t =
      ∫ x in Set.Ioi (0 : ℝ),
        ((ψ (x / X) : ℂ) * CircleMethod.stdExp (α * x) *
          Complex.exp (-Complex.I * (t : ℂ) * (Real.log x : ℂ)) * ((x⁻¹ : ℝ) : ℂ)) :=
  rfl

/-- Existence of a smooth compactly supported cutoff $\psi \in C_c^\infty((1/2, 16))$ taking values
in $[0, 1]$ and identically $1$ on a neighborhood of $[1, 8]$. -/
theorem exists_mellin_cutoff :
    ∃ ψ : ℝ → ℝ,
      ContDiff ℝ ∞ ψ ∧ Set.range ψ ⊆ Set.Icc 0 1 ∧
        Set.Icc 1 8 ⊆ interior (ψ ⁻¹' {1}) ∧ tsupport ψ ⊆ Set.Ioo (1 / 2) 16 := by
  have hKU : Set.Icc (1 : ℝ) 8 ⊆ Set.Ioo (1 / 2) 16 :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨ψ, hψ_smooth, hψ_range, hψ_one, -, hψ_ts⟩ :=
    (isCompact_Icc (a := (1 : ℝ)) (b := 8)).exists_contDiff_cutoff isOpen_Ioo hKU
  exact ⟨ψ, hψ_smooth, hψ_range, hψ_one, hψ_ts⟩

private lemma mellinCutoff_eq_zero_of_notMem {ψ : ℝ → ℝ}
    (hψ_tsupp : tsupport ψ ⊆ Set.Ioo (1 / 2) 16) {x : ℝ}
    (hx : x ∉ Set.Ioo (1 / 2 : ℝ) 16) : ψ x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h ↦ hx (hψ_tsupp h))

private lemma tsupport_comp_exp_sub {ψ : ℝ → ℝ} (hψ_tsupp : tsupport ψ ⊆ Set.Ioo (1 / 2) 16) :
    tsupport (fun u : ℝ ↦ ψ (Real.exp u)) ⊆ Set.Ioo (Real.log (1 / 2)) (Real.log 16) := by
  intro u hu
  by_contra hnot
  have h_not_mem_ts : Real.exp u ∉ tsupport ψ := by
    intro hts
    have hexp := hψ_tsupp hts
    have hu_mem : u ∈ Set.Ioo (Real.log (1 / 2)) (Real.log 16) := by
      rw [← Real.log_exp u]
      exact ⟨Real.log_lt_log (by norm_num) hexp.1, Real.log_lt_log (Real.exp_pos u) hexp.2⟩
    exact hnot hu_mem
  have hev : (fun v : ℝ ↦ ψ (Real.exp v)) =ᶠ[𝓝 u] 0 :=
    (notMem_tsupport_iff_eventuallyEq.1 h_not_mem_ts).comp_tendsto Real.continuous_exp.continuousAt
  exact notMem_tsupport_iff_eventuallyEq.2 hev hu

private lemma hasCompactSupport_comp_exp {ψ : ℝ → ℝ}
    (hψ_tsupp : tsupport ψ ⊆ Set.Ioo (1 / 2) 16) :
    HasCompactSupport (fun u : ℝ ↦ ψ (Real.exp u)) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_Icc (a := Real.log (1 / 2)) (b := Real.log 16)) fun u hu ↦ ?_
  exact Set.Ioo_subset_Icc_self (tsupport_comp_exp_sub hψ_tsupp (subset_tsupport _ hu))

private lemma mellinLogIntegrand_schwartz {ψ : ℝ → ℝ}
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_tsupp : tsupport ψ ⊆ Set.Ioo (1 / 2) 16) (X α : ℝ) :
    let f : ℝ → ℂ := fun u ↦ (ψ (Real.exp u) : ℂ) * CircleMethod.stdExp (α * X * Real.exp u)
    HasCompactSupport f ∧ ContDiff ℝ (⊤ : ℕ∞) f := by
  intro f
  have hsupp : HasCompactSupport f :=
    ((hasCompactSupport_comp_exp hψ_tsupp).comp_left Complex.ofReal_zero).mul_right
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) f := by
    have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ (ψ (Real.exp u) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (hψ_smooth.comp Real.contDiff_exp)
    have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ CircleMethod.stdExp (α * X * Real.exp u)) := by
      have harg : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ ↦ (2 * Real.pi * Complex.I : ℂ) *
          ((α * X * Real.exp u : ℝ) : ℂ)) :=
        contDiff_const.mul (Complex.ofRealCLM.contDiff.comp
          (contDiff_const.mul Real.contDiff_exp))
      simpa only [CircleMethod.stdExp_def] using harg.cexp
    exact h1.mul h2
  exact ⟨hsupp, hsmooth⟩

private lemma mellinKernel_eq_exp_fourier (ψ : ℝ → ℝ)
    {X : ℝ} (hX : 0 < X) (α t : ℝ) :
    let f : ℝ → ℂ := fun u ↦ (ψ (Real.exp u) : ℂ) * CircleMethod.stdExp (α * X * Real.exp u)
    mellinKernel ψ X α t =
      Complex.exp (-Complex.I * (t : ℂ) * (Real.log X : ℂ)) * 𝓕 f (t / (2 * Real.pi)) := by
  intro f
  rw [mellinKernel_def]
  have hmul :
      ∫ x in Set.Ioi (0 : ℝ),
        ((ψ (x / X) : ℂ) * CircleMethod.stdExp (α * x) *
          Complex.exp (-Complex.I * (t : ℂ) * (Real.log x : ℂ)) * ((x⁻¹ : ℝ) : ℂ)) =
      ∫ y in Set.Ioi (0 : ℝ),
        ((ψ y : ℂ) * CircleMethod.stdExp (α * (X * y)) *
          Complex.exp (-Complex.I * (t : ℂ) * (Real.log (X * y) : ℂ)) * ((y⁻¹ : ℝ) : ℂ)) := by
    have hcomp := MeasureTheory.integral_comp_mul_left_Ioi'
      (fun x : ℝ ↦ (ψ (x / X) : ℂ) * CircleMethod.stdExp (α * x) *
        Complex.exp (-Complex.I * (t : ℂ) * (Real.log x : ℂ)) * ((x⁻¹ : ℝ) : ℂ)) 0 hX
    rw [mul_zero] at hcomp
    rw [← hcomp, ← MeasureTheory.integral_smul]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy_pos : 0 < y := hy
    have hXy : X * y / X = y := by field_simp [hX.ne']
    rw [Complex.real_smul, hXy]
    have hinv : ((X : ℝ) : ℂ) * (((X * y)⁻¹ : ℝ) : ℂ) = ((y⁻¹ : ℝ) : ℂ) := by
      push_cast
      field_simp [hX.ne', hy_pos.ne']
    calc (X : ℂ) * ((ψ y : ℂ) * CircleMethod.stdExp (α * (X * y)) *
          Complex.exp (-Complex.I * (t : ℂ) * (Real.log (X * y) : ℂ)) * (((X * y)⁻¹ : ℝ) : ℂ))
        = (ψ y : ℂ) * CircleMethod.stdExp (α * (X * y)) *
            Complex.exp (-Complex.I * (t : ℂ) * (Real.log (X * y) : ℂ)) *
            ((X : ℂ) * (((X * y)⁻¹ : ℝ) : ℂ)) := by ring
      _ = (ψ y : ℂ) * CircleMethod.stdExp (α * (X * y)) *
            Complex.exp (-Complex.I * (t : ℂ) * (Real.log (X * y) : ℂ)) * ((y⁻¹ : ℝ) : ℂ) := by
          rw [hinv]
  rw [hmul]
  have hexp := MeasureTheory.integral_comp_exp (fun y : ℝ ↦
    (ψ y : ℂ) * CircleMethod.stdExp (α * (X * y)) *
      Complex.exp (-Complex.I * (t : ℂ) * (Real.log (X * y) : ℂ)) * ((y⁻¹ : ℝ) : ℂ))
  rw [← hexp, Real.fourier_real_eq_integral_exp_smul, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  have hu_pos : 0 < Real.exp u := Real.exp_pos u
  rw [Complex.real_smul, smul_eq_mul, Real.log_mul hX.ne' hu_pos.ne', Real.log_exp]
  have hcancel : (Real.exp u : ℂ) * (((Real.exp u)⁻¹ : ℝ) : ℂ) = 1 := by
    push_cast
    exact mul_inv_cancel₀ (Complex.exp_ne_zero _)
  have hphase :
      Complex.exp (-Complex.I * (t : ℂ) * ((Real.log X + u : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (t : ℂ) * (Real.log X : ℂ)) *
          Complex.exp (((-2 * Real.pi * u * (t / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [hpi]
    ring
  calc (Real.exp u : ℂ) * ((ψ (Real.exp u) : ℂ) * CircleMethod.stdExp (α * (X * Real.exp u)) *
        Complex.exp (-Complex.I * (t : ℂ) * ((Real.log X + u : ℝ) : ℂ)) *
        (((Real.exp u)⁻¹ : ℝ) : ℂ))
      = ((Real.exp u : ℂ) * (((Real.exp u)⁻¹ : ℝ) : ℂ)) *
          ((ψ (Real.exp u) : ℂ) * CircleMethod.stdExp (α * X * Real.exp u) *
            Complex.exp (-Complex.I * (t : ℂ) * ((Real.log X + u : ℝ) : ℂ))) := by
          rw [mul_assoc α X (Real.exp u)]; ring
    _ = Complex.exp (-Complex.I * (t : ℂ) * (Real.log X : ℂ)) *
          (Complex.exp (((-2 * Real.pi * u * (t / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) *
            f u) := by
          rw [hcancel, one_mul, hphase]
          dsimp [f]
          ring

/-- Integrability of $t \mapsto K_X(\alpha, t)$ on $\mathbb{R}$ for $X > 0$ when $\psi$ is smooth
and supported in $(1/2, 16)$. -/
theorem integrable_mellinKernel {ψ : ℝ → ℝ}
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_tsupp : tsupport ψ ⊆ Set.Ioo (1 / 2) 16)
    {X : ℝ} (hX : 0 < X) (α : ℝ) :
    MeasureTheory.Integrable (fun t : ℝ ↦ mellinKernel ψ X α t) := by
  let f : ℝ → ℂ := fun u ↦ (ψ (Real.exp u) : ℂ) * CircleMethod.stdExp (α * X * Real.exp u)
  obtain ⟨hf_supp, hf_smooth⟩ := mellinLogIntegrand_schwartz hψ_smooth hψ_tsupp X α
  let S : SchwartzMap ℝ ℂ := hf_supp.toSchwartzMap hf_smooth
  have hS_coe : ⇑S = f := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hF_int : MeasureTheory.Integrable (𝓕 f) := by
    simpa [hS_coe, SchwartzMap.fourier_coe] using (𝓕 S).integrable
  have hF_div : MeasureTheory.Integrable (fun t : ℝ ↦ 𝓕 f (t / (2 * Real.pi))) :=
    hF_int.comp_div (by positivity)
  have h_eq : (fun t : ℝ ↦ mellinKernel ψ X α t) = fun t : ℝ ↦
      Complex.exp (-Complex.I * (t : ℂ) * (Real.log X : ℂ)) * 𝓕 f (t / (2 * Real.pi)) :=
    funext (mellinKernel_eq_exp_fourier ψ hX α)
  rw [h_eq]
  refine hF_div.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
  · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
  · rw [show -Complex.I * (t : ℂ) * (Real.log X : ℂ) =
      ((- (t * Real.log X) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]

private lemma mellin_inversion_pointwise {ψ : ℝ → ℝ}
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_tsupp : tsupport ψ ⊆ Set.Ioo (1 / 2) 16)
    {X : ℝ} (hX : 0 < X) (α : ℝ) {x : ℝ} (hx : 0 < x) :
    (ψ (x / X) : ℂ) * CircleMethod.stdExp (α * x) =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ, mellinKernel ψ X α t * Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ)) := by
  let f : ℝ → ℂ := fun u ↦ (ψ (Real.exp u) : ℂ) * CircleMethod.stdExp (α * X * Real.exp u)
  obtain ⟨hf_supp, hf_smooth⟩ := mellinLogIntegrand_schwartz hψ_smooth hψ_tsupp X α
  let S : SchwartzMap ℝ ℂ := hf_supp.toSchwartzMap hf_smooth
  have hS_coe : ⇑S = f := funext (HasCompactSupport.toSchwartzMap_toFun _ _)
  have hf_int : MeasureTheory.Integrable f := by
    simpa [hS_coe] using S.integrable
  have hFf_int : MeasureTheory.Integrable (𝓕 f) := by
    simpa [hS_coe, SchwartzMap.fourier_coe] using (𝓕 S).integrable
  have hinv := hf_smooth.continuous.fourierInv_fourier_eq hf_int hFf_int
  have h_at := congrFun hinv (Real.log (x / X))
  have h_lhs : f (Real.log (x / X)) = (ψ (x / X) : ℂ) * CircleMethod.stdExp (α * x) := by
    have hpos : 0 < x / X := div_pos hx hX
    dsimp [f]
    rw [Real.exp_log hpos]
    have hmul : α * X * (x / X) = α * x := by field_simp [hX.ne']
    rw [hmul]
  dsimp only [f] at h_lhs
  rw [h_lhs] at h_at
  rw [← h_at, Real.fourierInv_eq_fourier_neg, Real.fourier_real_eq_integral_exp_smul]
  have hcomp :
      ∫ ξ : ℝ,
        Complex.exp (((-2 * Real.pi * ξ * (-Real.log (x / X)) : ℝ) : ℂ) * Complex.I) • 𝓕 f ξ =
        (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
          mellinKernel ψ X α t * Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ)) := by
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have h_rewr :
        (fun ξ : ℝ ↦
          Complex.exp (((-2 * Real.pi * ξ * (-Real.log (x / X)) : ℝ) : ℂ) * Complex.I) • 𝓕 f ξ) =
        fun ξ : ℝ ↦ Complex.exp (((2 * Real.pi * Real.log (x / X) * ξ : ℝ) : ℂ) * Complex.I) *
          𝓕 f ξ := by
      ext ξ
      rw [smul_eq_mul]
      congr 2
      push_cast
      ring
    rw [h_rewr]
    have hsub := MeasureTheory.Measure.integral_comp_div
      (fun ξ : ℝ ↦ Complex.exp (((2 * Real.pi * Real.log (x / X) * ξ : ℝ) : ℂ) * Complex.I) *
        𝓕 f ξ) (2 * Real.pi)
    rw [abs_of_pos h2pi_pos] at hsub
    have hsub' : ∫ ξ : ℝ,
        Complex.exp (((2 * Real.pi * Real.log (x / X) * ξ : ℝ) : ℂ) * Complex.I) * 𝓕 f ξ =
        (1 / (2 * Real.pi) : ℝ) • ∫ t : ℝ,
          Complex.exp (((2 * Real.pi * Real.log (x / X) * (t / (2 * Real.pi)) : ℝ) : ℂ) *
            Complex.I) * 𝓕 f (t / (2 * Real.pi)) := by
      rw [hsub, ← mul_smul, one_div, inv_mul_cancel₀ h2pi_pos.ne', one_smul]
    have h_eq : (1 / (2 * Real.pi) : ℝ) •
        (∫ t : ℝ, Complex.exp (((2 * Real.pi * Real.log (x / X) * (t / (2 * Real.pi)) : ℝ) : ℂ) *
          Complex.I) * 𝓕 f (t / (2 * Real.pi))) =
        (1 / (2 * Real.pi) : ℂ) * ∫ t : ℝ,
          mellinKernel ψ X α t * Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ)) := by
      rw [Complex.real_smul]
      congr 1
      · push_cast; rfl
      · refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [mellinKernel_eq_exp_fourier ψ hX α t, Real.log_div hx.ne' hX.ne']
        have hphase :
            Complex.exp (-Complex.I * (t : ℂ) * (Real.log X : ℂ)) *
              Complex.exp (Complex.I * (t : ℂ) * (Real.log x : ℂ)) =
            Complex.exp (((2 * Real.pi * (Real.log x - Real.log X) *
              (t / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          have hpi : (2 * Real.pi : ℂ) ≠ 0 :=
            mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
          field_simp [hpi]
          ring
        rw [← hphase]
        ring
    exact hsub'.trans h_eq
  exact hcomp

private lemma integrable_finset_sum_mem {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i)) :
    MeasureTheory.Integrable (fun t : ℝ ↦ ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have heq : (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) =
          fun t : ℝ ↦ f a t + ∑ i ∈ s, f i t := by
        ext t; exact Finset.sum_insert ha
      rw [heq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_mem {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℂ) (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i)) :
    ∫ t : ℝ, ∑ i ∈ s, f i t = ∑ i ∈ s, ∫ t : ℝ, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      have heq : (fun t : ℝ ↦ ∑ i ∈ insert a s, f i t) =
          fun t : ℝ ↦ f a t + ∑ i ∈ s, f i t := by
        ext t; exact Finset.sum_insert ha
      rw [heq, Finset.sum_insert ha, MeasureTheory.integral_add
        (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_mem s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Mellin integral representation of the dyadic block exponential sum $F_{H,J}(\alpha)$ for any
smooth cutoff $\psi \in C_c^\infty((1/2, 16))$ equal to $1$ on $[1, 8]$. -/
theorem dyadicBlockSum_eq_mellin_integral {ψ : ℝ → ℝ}
    (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_one : Set.Icc 1 8 ⊆ interior (ψ ⁻¹' {1}))
    (hψ_tsupp : tsupport ψ ⊆ Set.Ioo (1 / 2) 16)
    (g : ℝ → ℝ) {N H J : ℕ} (hH : 1 ≤ H) (hJ : 1 ≤ J) (α : ℝ) :
    dyadicBlockSum g N H J α =
      (1 / (2 * Real.pi) : ℂ) *
        ∫ t : ℝ,
          mellinKernel ψ ((J : ℝ) * (H : ℝ)) α t *
            freqDirichletSum g N J t * gapDirichletSum N H t := by
  set X : ℝ := (J : ℝ) * (H : ℝ)
  have hJ_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr hJ
  have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
  have hX_pos : 0 < X := mul_pos hJ_pos hH_pos
  have hint_kernel : MeasureTheory.Integrable (fun t : ℝ ↦ mellinKernel ψ X α t) :=
    integrable_mellinKernel hψ_smooth hψ_tsupp hX_pos α
  have hint_term : ∀ j ∈ (Finset.Ico J (2 * J)).filter (· ≤ N ^ 2),
      ∀ p ∈ gapBlock N H,
        MeasureTheory.Integrable (fun t : ℝ ↦
          fourierReal g ((j : ℝ) / (N : ℝ)) *
            (mellinKernel ψ X α t *
              Complex.exp (Complex.I * (t : ℂ) *
                (Real.log ((j : ℝ) * gapNAddLog p.2 (p.1 : ℝ)) : ℂ)))) := by
    intro j _ p _
    have h1 : MeasureTheory.Integrable (fun t : ℝ ↦
        Complex.exp (Complex.I * (t : ℂ) *
          (Real.log ((j : ℝ) * gapNAddLog p.2 (p.1 : ℝ)) : ℂ)) *
          mellinKernel ψ X α t) := by
      refine hint_kernel.bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall fun t ↦ ?_)
      · exact (Complex.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
      · rw [show Complex.I * (t : ℂ) * (Real.log ((j : ℝ) * gapNAddLog p.2 (p.1 : ℝ)) : ℂ) =
          ((t * Real.log ((j : ℝ) * gapNAddLog p.2 (p.1 : ℝ)) : ℝ) : ℂ) * Complex.I by
            push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    exact (h1.congr (Filter.Eventually.of_forall fun t ↦ mul_comm _ _)).const_mul _
  rw [dyadicBlockSum_def]
  have h_pt :
      ∑ j ∈ (Finset.Ico J (2 * J)).filter (· ≤ N ^ 2),
        fourierReal g ((j : ℝ) / (N : ℝ)) *
          ∑ p ∈ gapBlock N H, CircleMethod.stdExp (α * (j : ℝ) * gapNAddLog p.2 (p.1 : ℝ)) =
      ∑ j ∈ (Finset.Ico J (2 * J)).filter (· ≤ N ^ 2),
        ∑ p ∈ gapBlock N H,
          (1 / (2 * Real.pi) : ℂ) *
            ∫ t : ℝ, fourierReal g ((j : ℝ) / (N : ℝ)) *
              (mellinKernel ψ X α t *
                Complex.exp (Complex.I * (t : ℂ) *
                  (Real.log ((j : ℝ) * gapNAddLog p.2 (p.1 : ℝ)) : ℂ))) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hj_mem := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hJ hj_mem.1)
    have hgap_Icc := gapNAddLog_mem_Icc_of_mem_gapBlock hp hH
    have hgap_pos : 0 < gapNAddLog p.2 (p.1 : ℝ) := lt_of_lt_of_le hH_pos hgap_Icc.1
    set x : ℝ := (j : ℝ) * gapNAddLog p.2 (p.1 : ℝ)
    have hx_pos : 0 < x := mul_pos hj_pos hgap_pos
    have hx_lo : X ≤ x := by
      dsimp [X, x]
      exact mul_le_mul (Nat.cast_le.mpr hj_mem.1) hgap_Icc.1 hH_pos.le (by positivity)
    have hx_hi : x ≤ 8 * X := by
      have hj_le : (j : ℝ) ≤ 2 * (J : ℝ) := by exact_mod_cast hj_mem.2.le
      calc x = (j : ℝ) * gapNAddLog p.2 (p.1 : ℝ) := rfl
        _ ≤ (2 * (J : ℝ)) * (4 * (H : ℝ)) :=
            mul_le_mul hj_le hgap_Icc.2 hgap_pos.le (by positivity)
        _ = 8 * X := by dsimp [X]; ring
    have hψ_eq_one : ψ (x / X) = 1 :=
      interior_subset (hψ_one ⟨(one_le_div hX_pos).mpr hx_lo, (div_le_iff₀ hX_pos).mpr hx_hi⟩)
    have hinv := mellin_inversion_pointwise hψ_smooth hψ_tsupp hX_pos α hx_pos
    rw [hψ_eq_one, Complex.ofReal_one, one_mul] at hinv
    have hmul_assoc : α * x = α * (j : ℝ) * gapNAddLog p.2 (p.1 : ℝ) := by
      dsimp [x]; ring
    rw [hmul_assoc] at hinv
    rw [hinv, MeasureTheory.integral_const_mul]
    ring
  rw [h_pt]
  simp_rw [← Finset.mul_sum]
  congr 1
  have hsum1 :
      ∑ j ∈ (Finset.Ico J (2 * J)).filter (· ≤ N ^ 2),
        ∑ p ∈ gapBlock N H,
          ∫ t : ℝ, fourierReal g ((j : ℝ) / (N : ℝ)) *
            (mellinKernel ψ X α t *
              Complex.exp (Complex.I * (t : ℂ) *
                (Real.log ((j : ℝ) * gapNAddLog p.2 (p.1 : ℝ)) : ℂ))) =
      ∑ j ∈ (Finset.Ico J (2 * J)).filter (· ≤ N ^ 2),
        ∫ t : ℝ, ∑ p ∈ gapBlock N H,
          fourierReal g ((j : ℝ) / (N : ℝ)) *
            (mellinKernel ψ X α t *
              Complex.exp (Complex.I * (t : ℂ) *
                (Real.log ((j : ℝ) * gapNAddLog p.2 (p.1 : ℝ)) : ℂ))) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact (integral_finset_sum_mem _ _ fun p hp ↦ hint_term j hj p hp).symm
  rw [hsum1]
  have hint_inner : ∀ j ∈ (Finset.Ico J (2 * J)).filter (· ≤ N ^ 2),
      MeasureTheory.Integrable (fun t : ℝ ↦ ∑ p ∈ gapBlock N H,
        fourierReal g ((j : ℝ) / (N : ℝ)) *
          (mellinKernel ψ X α t *
            Complex.exp (Complex.I * (t : ℂ) *
              (Real.log ((j : ℝ) * gapNAddLog p.2 (p.1 : ℝ)) : ℂ)))) := by
    intro j hj
    exact integrable_finset_sum_mem _ _ fun p hp ↦ hint_term j hj p hp
  rw [← integral_finset_sum_mem _ _ hint_inner]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [freqDirichletSum_def, gapDirichletSum_def]
  conv_rhs =>
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ Finset.sum_congr rfl fun p hp ↦ ?_
  have hj_mem := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1
  have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hJ hj_mem.1)
  have hgap_pos : 0 < gapNAddLog p.2 (p.1 : ℝ) :=
    lt_of_lt_of_le hH_pos (gapNAddLog_mem_Icc_of_mem_gapBlock hp hH).1
  rw [Real.log_mul hj_pos.ne' hgap_pos.ne', Complex.ofReal_add]
  have hexp_mul :
      Complex.exp (Complex.I * (t : ℂ) * ((Real.log (j : ℝ) : ℂ) +
        (Real.log (gapNAddLog p.2 (p.1 : ℝ)) : ℂ))) =
      Complex.exp (Complex.I * (t : ℂ) * (Real.log (j : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (t : ℂ) * (Real.log (gapNAddLog p.2 (p.1 : ℝ)) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hexp_mul]
  ring

/-! ### Integration by parts outside the localized frequency window -/

private lemma integral_oscillatory_ibp {L R : ℝ} {φ : ℝ → ℝ} {φ' : ℝ → ℝ} {A A' : ℝ → ℂ}
    (hφ : ∀ u ∈ Set.uIcc L R, HasDerivAt φ (φ' u) u)
    (hφ'_ne : ∀ u ∈ Set.uIcc L R, φ' u ≠ 0)
    (hA : ∀ u ∈ Set.uIcc L R, HasDerivAt A (A' u) u)
    (hAL : A L = 0) (hAR : A R = 0)
    (h_int_lhs : IntervalIntegrable (fun u ↦ A u * Complex.exp (Complex.I * (φ u : ℂ)))
      MeasureTheory.volume L R)
    (h_int_rhs : IntervalIntegrable
      (fun u ↦ ((A' u * (φ' u : ℂ) - A u * ((deriv φ' u : ℝ) : ℂ)) /
        ((φ' u : ℂ) ^ 2)) * Complex.exp (Complex.I * (φ u : ℂ)))
      MeasureTheory.volume L R)
    (hφ'' : ∀ u ∈ Set.uIcc L R, HasDerivAt φ' (deriv φ' u) u) :
    ∫ u in L..R, A u * Complex.exp (Complex.I * (φ u : ℂ)) =
      Complex.I * ∫ u in L..R,
        ((A' u * (φ' u : ℂ) - A u * ((deriv φ' u : ℝ) : ℂ)) / ((φ' u : ℂ) ^ 2)) *
          Complex.exp (Complex.I * (φ u : ℂ)) := by
  let F : ℝ → ℂ := fun u ↦ (A u / (Complex.I * (φ' u : ℂ))) * Complex.exp (Complex.I * (φ u : ℂ))
  have hF_deriv : ∀ u ∈ Set.uIcc L R,
      HasDerivAt F (A u * Complex.exp (Complex.I * (φ u : ℂ)) -
        Complex.I * (((A' u * (φ' u : ℂ) - A u * ((deriv φ' u : ℝ) : ℂ)) / ((φ' u : ℂ) ^ 2)) *
          Complex.exp (Complex.I * (φ u : ℂ)))) u := by
    intro u hu
    have hD_ne : Complex.I * (φ' u : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (hφ'_ne u hu))
    have hD_deriv : HasDerivAt (fun v ↦ Complex.I * (φ' v : ℂ))
        (Complex.I * ((deriv φ' u : ℝ) : ℂ)) u :=
      (hφ'' u hu).ofReal_comp.const_mul Complex.I
    have hQ := (hA u hu).div hD_deriv hD_ne
    have hE : HasDerivAt (fun v ↦ Complex.exp (Complex.I * (φ v : ℂ)))
        ((Complex.I * (φ' u : ℂ)) * Complex.exp (Complex.I * (φ u : ℂ))) u := by
      have h1 := (hφ u hu).ofReal_comp.const_mul Complex.I
      simpa [mul_comm] using h1.cexp
    refine (hQ.mul hE).congr_deriv ?_
    dsimp only [Pi.div_apply]
    have hφ'_c_ne : (φ' u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hφ'_ne u hu)
    field_simp [Complex.I_ne_zero, hφ'_c_ne]
    ring_nf
    rw [Complex.I_sq]
    ring
  have h_ftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (h_int_lhs.sub (h_int_rhs.const_mul Complex.I))
  have hFL : F L = 0 := by simp [F, hAL]
  have FR : F R = 0 := by simp [F, hAR]
  rw [hFL, FR, sub_zero, intervalIntegral.integral_sub h_int_lhs (h_int_rhs.const_mul Complex.I),
    intervalIntegral.integral_const_mul] at h_ftc
  exact sub_eq_zero.mp h_ftc

private lemma phase_deriv_lower_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {X α t u : ℝ} (hX : 0 < X) (hα : α ∈ Set.Icc a b)
    (ht : t ∉ Set.Icc (Real.pi * a * X / 2) (64 * Real.pi * b * X))
    (hu : u ∈ Set.Icc (Real.log (1 / 2)) (Real.log 16)) :
    (1 / 4 : ℝ) * min (Real.pi * a / 2) 1 * (X + |t|) ≤
      |2 * Real.pi * α * X * Real.exp u - t| := by
  have hexp_lo : (1 / 2 : ℝ) ≤ Real.exp u := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
    exact Real.exp_le_exp.mpr hu.1
  have hexp_hi : Real.exp u ≤ 16 := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 16)]
    exact Real.exp_le_exp.mpr hu.2
  have hα_pos : 0 < α := lt_of_lt_of_le ha hα.1
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  have hpi_aX_pos : 0 < Real.pi * a * X := mul_pos (mul_pos Real.pi_pos ha) hX
  have hpi_bX_pos : 0 < Real.pi * b * X := mul_pos (mul_pos Real.pi_pos hb_pos) hX
  have hmain_lo : Real.pi * a * X ≤ 2 * Real.pi * α * X * Real.exp u := by
    have hmul := mul_le_mul hα.1 hexp_lo (by norm_num) hα_pos.le
    calc Real.pi * a * X = (2 * Real.pi * X) * (a * (1 / 2)) := by ring
      _ ≤ (2 * Real.pi * X) * (α * Real.exp u) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = 2 * Real.pi * α * X * Real.exp u := by ring
  have hmain_hi : 2 * Real.pi * α * X * Real.exp u ≤ 32 * Real.pi * b * X := by
    have hmul := mul_le_mul hα.2 hexp_hi (Real.exp_pos u).le hb_pos.le
    calc 2 * Real.pi * α * X * Real.exp u
        = (2 * Real.pi * X) * (α * Real.exp u) := by ring
      _ ≤ (2 * Real.pi * X) * (b * 16) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = 32 * Real.pi * b * X := by ring
  set c : ℝ := min (Real.pi * a / 2) 1
  have hc_pos : 0 < c := lt_min (by positivity) one_pos
  have hc1 : c ≤ Real.pi * a / 2 := min_le_left _ _
  have hc2 : c ≤ 1 := min_le_right _ _
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
  rcases ht with ht_lo | ht_hi
  · have hdiff_pos : 0 < 2 * Real.pi * α * X * Real.exp u - t := by linarith
    rw [abs_of_pos hdiff_pos]
    have h1 : (1 / 2 : ℝ) * c * X ≤ Real.pi * a * X - t := by
      have hcX : c * X ≤ (Real.pi * a / 2) * X := mul_le_mul_of_nonneg_right hc1 hX.le
      linarith
    have h2 : (1 / 2 : ℝ) * c * |t| ≤ Real.pi * a * X - t := by
      have hc_abs : c * |t| ≤ 1 * |t| := mul_le_mul_of_nonneg_right hc2 (abs_nonneg t)
      rcases le_or_gt 0 t with ht0 | ht0
      · rw [abs_of_nonneg ht0] at hc_abs ⊢; linarith
      · rw [abs_of_neg ht0] at hc_abs ⊢; linarith
    calc (1 / 4 : ℝ) * c * (X + |t|)
        = (1 / 2 : ℝ) * ((1 / 2 : ℝ) * c * X) + (1 / 2 : ℝ) * ((1 / 2 : ℝ) * c * |t|) := by ring
      _ ≤ (1 / 2 : ℝ) * (Real.pi * a * X - t) + (1 / 2 : ℝ) * (Real.pi * a * X - t) := by
          linarith
      _ = Real.pi * a * X - t := by ring
      _ ≤ 2 * Real.pi * α * X * Real.exp u - t := by linarith
  · have hdiff_pos : 0 < t - 2 * Real.pi * α * X * Real.exp u := by linarith
    rw [abs_sub_comm, abs_of_pos hdiff_pos]
    have ht_pos : 0 < t := by linarith
    have h_half_t : t / 2 ≤ t - 2 * Real.pi * α * X * Real.exp u := by linarith
    have h_b : 32 * Real.pi * b * X ≤ t - 2 * Real.pi * α * X * Real.exp u := by linarith
    have h_X : (1 / 4 : ℝ) * c * X ≤ (1 / 2 : ℝ) * (t - 2 * Real.pi * α * X * Real.exp u) := by
      have h_a_le_b : Real.pi * a / 2 ≤ 32 * Real.pi * b := by
        have : Real.pi * a ≤ Real.pi * b := mul_le_mul_of_nonneg_left hab Real.pi_pos.le
        linarith
      have h_scale : (Real.pi * a / 2) * X ≤ (32 * Real.pi * b) * X :=
        mul_le_mul_of_nonneg_right h_a_le_b hX.le
      calc (1 / 4 : ℝ) * c * X
          ≤ (1 / 4 : ℝ) * (Real.pi * a / 2) * X := by gcongr
        _ ≤ (1 / 2 : ℝ) * (32 * Real.pi * b * X) := by linarith
        _ ≤ (1 / 2 : ℝ) * (t - 2 * Real.pi * α * X * Real.exp u) := by linarith
    have h_t_term :
        (1 / 4 : ℝ) * c * |t| ≤ (1 / 2 : ℝ) * (t - 2 * Real.pi * α * X * Real.exp u) := by
      rw [abs_of_pos ht_pos]
      calc (1 / 4 : ℝ) * c * t ≤ (1 / 4 : ℝ) * 1 * t := by gcongr
        _ = (1 / 2 : ℝ) * (t / 2) := by ring
        _ ≤ (1 / 2 : ℝ) * (t - 2 * Real.pi * α * X * Real.exp u) := by linarith
    calc (1 / 4 : ℝ) * c * (X + |t|)
        = (1 / 4 : ℝ) * c * X + (1 / 4 : ℝ) * c * |t| := by ring
      _ ≤ (1 / 2 : ℝ) * (t - 2 * Real.pi * α * X * Real.exp u) +
            (1 / 2 : ℝ) * (t - 2 * Real.pi * α * X * Real.exp u) :=
          add_le_add h_X h_t_term
      _ = t - 2 * Real.pi * α * X * Real.exp u := by ring

/-- Non-stationary phase kernel bound: for $0 < a \le b$ and a smooth cutoff $\psi$ supported in
$(1/2, 16)$, there exists $C > 0$ such that for all $X \ge 1$, $\alpha \in [a, b]$, and
$t \notin [\pi a X / 2,\, 64 \pi b X]$,
$$|K_X(\alpha, t)| \le C (X + |t|)^{-2}.$$ -/
theorem exists_norm_mellinKernel_le_outside (a b : ℝ) (ha : 0 < a) (hab : a ≤ b)
    {ψ : ℝ → ℝ} (hψ_smooth : ContDiff ℝ ∞ ψ) (hψ_tsupp : tsupport ψ ⊆ Set.Ioo (1 / 2) 16) :
    ∃ C : ℝ, 0 < C ∧ ∀ {X : ℝ}, 1 ≤ X → ∀ α ∈ Set.Icc a b,
      ∀ t ∉ Set.Icc (Real.pi * a * X / 2) (64 * Real.pi * b * X),
        ‖mellinKernel ψ X α t‖ ≤ C * (X + |t|) ^ (-2 : ℤ) := by
  let L : ℝ := Real.log (1 / 2)
  let R : ℝ := Real.log 16
  have hLR : L ≤ R := Real.log_le_log (by norm_num) (by norm_num)
  have hb_pos : 0 < b := lt_of_lt_of_le ha hab
  let h₀ : ℝ → ℂ := fun u ↦ (ψ (Real.exp u) : ℂ)
  let h₁ : ℝ → ℂ := deriv h₀
  let h₂ : ℝ → ℂ := deriv h₁
  have hh₀_smooth : ContDiff ℝ (⊤ : ℕ∞) h₀ :=
    Complex.ofRealCLM.contDiff.comp (hψ_smooth.comp Real.contDiff_exp)
  have hh₀_cpt : HasCompactSupport h₀ :=
    (hasCompactSupport_comp_exp hψ_tsupp).comp_left Complex.ofReal_zero
  have hh₁_smooth : ContDiff ℝ (⊤ : ℕ∞) h₁ := (contDiff_infty_iff_deriv.mp hh₀_smooth).2
  have hh₂_cont : Continuous h₂ := (contDiff_infty_iff_deriv.mp hh₁_smooth).2.continuous
  have hh₀_ts : tsupport h₀ ⊆ Set.Ioo L R := by
    have hsupp_eq : Function.support h₀ = Function.support (fun v : ℝ ↦ ψ (Real.exp v)) := by
      ext v
      simp [h₀]
    have hts_eq : tsupport h₀ = tsupport (fun v : ℝ ↦ ψ (Real.exp v)) :=
      congrArg closure hsupp_eq
    rw [hts_eq]
    exact tsupport_comp_exp_sub hψ_tsupp
  obtain ⟨M₀, hM₀⟩ := hh₀_smooth.continuous.norm.bddAbove_range_of_hasCompactSupport
    hh₀_cpt.norm
  obtain ⟨M₁, hM₁⟩ := hh₁_smooth.continuous.norm.bddAbove_range_of_hasCompactSupport
    hh₀_cpt.deriv.norm
  obtain ⟨M₂, hM₂⟩ := hh₂_cont.norm.bddAbove_range_of_hasCompactSupport
    hh₀_cpt.deriv.deriv.norm
  let M : ℝ := max 1 (max M₀ (max M₁ M₂))
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM0 : ∀ u, ‖h₀ u‖ ≤ M := fun u ↦
    (hM₀ ⟨u, rfl⟩).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hM1 : ∀ u, ‖h₁ u‖ ≤ M := fun u ↦
    (hM₁ ⟨u, rfl⟩).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hM2 : ∀ u, ‖h₂ u‖ ≤ M := fun u ↦
    (hM₂ ⟨u, rfl⟩).trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hL_not : L ∉ tsupport h₀ := fun h ↦ (hh₀_ts h).1.ne rfl
  have hR_not : R ∉ tsupport h₀ := fun h ↦ (hh₀_ts h).2.ne rfl
  have hh₀_L : h₀ L = 0 := image_eq_zero_of_notMem_tsupport hL_not
  have hh₀_R : h₀ R = 0 := image_eq_zero_of_notMem_tsupport hR_not
  have hh₁_L : h₁ L = 0 := by
    have hev : h₀ =ᶠ[𝓝 L] 0 := notMem_tsupport_iff_eventuallyEq.1 hL_not
    simp [h₁, hev.deriv_eq]
  have hh₁_R : h₁ R = 0 := by
    have hev : h₀ =ᶠ[𝓝 R] 0 := notMem_tsupport_iff_eventuallyEq.1 hR_not
    simp [h₁, hev.deriv_eq]
  have hsupp_Icc : ∀ u ∉ Set.Icc L R, h₀ u = 0 := fun u hu ↦
    image_eq_zero_of_notMem_tsupport (fun h ↦ hu (Set.Ioo_subset_Icc_self (hh₀_ts h)))
  let c : ℝ := (1 / 4 : ℝ) * min (Real.pi * a / 2) 1
  have hc_pos : 0 < c := by
    have : 0 < min (Real.pi * a / 2) 1 := lt_min (by positivity) one_pos
    positivity
  let K_ph : ℝ := 32 * Real.pi * b + 1
  have hK_pos : 0 < K_ph := by positivity
  let C : ℝ := (R - L) * (M * K_ph ^ 2 + 5 * M * K_ph * (32 * Real.pi * b) +
    3 * M * (32 * Real.pi * b) ^ 2) / c ^ 4 + 1
  refine ⟨C, by positivity, fun {X} hX1 α hα t ht ↦ ?_⟩
  have hX : 0 < X := lt_of_lt_of_le zero_lt_one hX1
  have hmellin_eq :
      mellinKernel ψ X α t =
      Complex.exp (-Complex.I * (t : ℂ) * (Real.log X : ℂ)) *
        ∫ u in L..R, h₀ u *
          Complex.exp (Complex.I * (2 * Real.pi * α * X * Real.exp u - t * u : ℝ)) := by
    have hf_eq := mellinKernel_eq_exp_fourier ψ hX α t
    rw [hf_eq]
    congr 1
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hint_eq :
        ∫ u : ℝ,
          Complex.exp (((-2 * Real.pi * u * (t / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I) •
            ((ψ (Real.exp u) : ℂ) * CircleMethod.stdExp (α * X * Real.exp u)) =
        ∫ u : ℝ, h₀ u *
          Complex.exp (Complex.I * (2 * Real.pi * α * X * Real.exp u - t * u : ℝ)) := by
      refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only
      rw [smul_eq_mul, CircleMethod.stdExp_def]
      dsimp [h₀]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2
      push_cast
      have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
        mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      field_simp [h2pi]
      ring
    rw [hint_eq]
    have h_zero : ∀ u ∉ Set.Icc L R,
        h₀ u * Complex.exp (Complex.I * (2 * Real.pi * α * X * Real.exp u - t * u : ℝ)) = 0 := by
      intro u hu
      rw [hsupp_Icc u hu, zero_mul]
    rw [← MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero h_zero,
      intervalIntegral.integral_of_le hLR, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      ← MeasureTheory.integral_Icc_eq_integral_Ioo]
  rw [hmellin_eq, norm_mul, show -Complex.I * (t : ℂ) * (Real.log X : ℂ) =
      ((- (t * Real.log X) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  let φ : ℝ → ℝ := fun u ↦ 2 * Real.pi * α * X * Real.exp u - t * u
  let φ' : ℝ → ℝ := fun u ↦ 2 * Real.pi * α * X * Real.exp u - t
  let φ'' : ℝ → ℝ := fun u ↦ 2 * Real.pi * α * X * Real.exp u
  have hφ_deriv : ∀ u, HasDerivAt φ (φ' u) u := fun u ↦ by
    have h1 := (Real.hasDerivAt_exp u).const_mul (2 * Real.pi * α * X)
    have h2 : HasDerivAt (fun v : ℝ ↦ t * v) t u := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id u).const_mul t
    exact h1.sub h2
  have hφ'_deriv : ∀ u, HasDerivAt φ' (φ'' u) u := fun u ↦ by
    have h1 := (Real.hasDerivAt_exp u).const_mul (2 * Real.pi * α * X)
    simpa [φ', φ''] using h1.sub_const t
  have hφ'_deriv_eq : ∀ u, deriv φ' u = φ'' u := fun u ↦ (hφ'_deriv u).deriv
  have hφ''_deriv : ∀ u, HasDerivAt φ'' (φ'' u) u := fun u ↦ by
    simpa [φ''] using (Real.hasDerivAt_exp u).const_mul (2 * Real.pi * α * X)
  have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
  have hφ'_cont : Continuous φ' := by dsimp [φ']; fun_prop
  have hφ''_cont : Continuous φ'' := by dsimp [φ'']; fun_prop
  have hexp_φ_cont : Continuous (fun u ↦ Complex.exp (Complex.I * (φ u : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hφ_cont))
  have hφ'_lb : ∀ u ∈ Set.uIcc L R, c * (X + |t|) ≤ |φ' u| := by
    intro u hu
    rw [Set.uIcc_of_le hLR] at hu
    exact phase_deriv_lower_bound ha hab hX hα ht hu
  have hφ'_ne : ∀ u ∈ Set.uIcc L R, φ' u ≠ 0 := by
    intro u hu
    have hpos : 0 < c * (X + |t|) := mul_pos hc_pos (by positivity)
    exact abs_pos.mp (lt_of_lt_of_le hpos (hφ'_lb u hu))
  have hS_pos : 0 < X + |t| := by positivity
  have hφ'_ub : ∀ u ∈ Set.uIcc L R, |φ' u| ≤ K_ph * (X + |t|) := by
    intro u hu
    rw [Set.uIcc_of_le hLR] at hu
    have hexp_hi : Real.exp u ≤ 16 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 16)]
      exact Real.exp_le_exp.mpr hu.2
    have hα_pos : 0 ≤ α := le_trans ha.le hα.1
    have hmain : |2 * Real.pi * α * X * Real.exp u| ≤ 32 * Real.pi * b * X := by
      rw [abs_of_nonneg (by positivity)]
      have hmul := mul_le_mul hα.2 hexp_hi (Real.exp_pos u).le hb_pos.le
      calc 2 * Real.pi * α * X * Real.exp u
          = (2 * Real.pi * X) * (α * Real.exp u) := by ring
        _ ≤ (2 * Real.pi * X) * (b * 16) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = 32 * Real.pi * b * X := by ring
    calc |φ' u| = |2 * Real.pi * α * X * Real.exp u - t| := rfl
      _ ≤ |2 * Real.pi * α * X * Real.exp u| + |t| := abs_sub _ _
      _ ≤ 32 * Real.pi * b * X + |t| := by linarith
      _ ≤ (32 * Real.pi * b + 1) * (X + |t|) := by
          have : 0 ≤ 32 * Real.pi * b * |t| + X := by positivity
          linarith
  have hφ''_ub : ∀ u ∈ Set.uIcc L R, |φ'' u| ≤ (32 * Real.pi * b) * (X + |t|) := by
    intro u hu
    rw [Set.uIcc_of_le hLR] at hu
    have hexp_hi : Real.exp u ≤ 16 := by
      rw [← Real.exp_log (by norm_num : (0 : ℝ) < 16)]
      exact Real.exp_le_exp.mpr hu.2
    have hα_pos : 0 ≤ α := le_trans ha.le hα.1
    rw [abs_of_nonneg (by positivity)]
    have hmul := mul_le_mul hα.2 hexp_hi (Real.exp_pos u).le hb_pos.le
    calc 2 * Real.pi * α * X * Real.exp u
        = (2 * Real.pi * X) * (α * Real.exp u) := by ring
      _ ≤ (2 * Real.pi * X) * (b * 16) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = 32 * Real.pi * b * X := by ring
      _ ≤ 32 * Real.pi * b * (X + |t|) := by
          gcongr
          linarith [abs_nonneg t]
  let A₁ : ℝ → ℂ := fun u ↦ (h₁ u * (φ' u : ℂ) - h₀ u * (φ'' u : ℂ)) / ((φ' u : ℂ) ^ 2)
  let A₁' : ℝ → ℂ := fun u ↦
    ((h₂ u * (φ' u : ℂ) - h₀ u * (φ'' u : ℂ)) * ((φ' u : ℂ) ^ 2) -
      (h₁ u * (φ' u : ℂ) - h₀ u * (φ'' u : ℂ)) * (2 * (φ' u : ℂ) * (φ'' u : ℂ))) /
      ((φ' u : ℂ) ^ 4)
  have hA₁_deriv : ∀ u ∈ Set.uIcc L R, HasDerivAt A₁ (A₁' u) u := by
    intro u hu
    have hφ'_c : (φ' u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hφ'_ne u hu)
    have hnum : HasDerivAt (fun v ↦ h₁ v * (φ' v : ℂ) - h₀ v * (φ'' v : ℂ))
        (h₂ u * (φ' u : ℂ) - h₀ u * (φ'' u : ℂ)) u := by
      have hd1 := ((contDiff_infty_iff_deriv.mp hh₁_smooth).1 u).hasDerivAt.mul
        (hφ'_deriv u).ofReal_comp
      have hd0 := ((contDiff_infty_iff_deriv.mp hh₀_smooth).1 u).hasDerivAt.mul
        (hφ''_deriv u).ofReal_comp
      have hd := hd1.sub hd0
      refine hd.congr_deriv ?_
      change deriv h₁ u * (φ' u : ℂ) + h₁ u * (φ'' u : ℂ) -
        (deriv h₀ u * (φ'' u : ℂ) + h₀ u * (φ'' u : ℂ)) =
        h₂ u * (φ' u : ℂ) - h₀ u * (φ'' u : ℂ)
      change h₂ u * (φ' u : ℂ) + h₁ u * (φ'' u : ℂ) -
        (h₁ u * (φ'' u : ℂ) + h₀ u * (φ'' u : ℂ)) =
        h₂ u * (φ' u : ℂ) - h₀ u * (φ'' u : ℂ)
      ring
    have hden : HasDerivAt (fun v ↦ (φ' v : ℂ) ^ 2) (2 * (φ' u : ℂ) * (φ'' u : ℂ)) u := by
      have hsq := ((hφ'_deriv u).ofReal_comp).pow 2
      refine hsq.congr_deriv ?_
      ring
    have hdiv := hnum.div hden (pow_ne_zero 2 hφ'_c)
    refine hdiv.congr_deriv ?_
    dsimp [A₁']
    field_simp [hφ'_c]
  have hA₁_cont : ContinuousOn A₁ (Set.uIcc L R) := fun u hu ↦
    (hA₁_deriv u hu).continuousAt.continuousWithinAt
  have hA₁'_cont : ContinuousOn A₁' (Set.uIcc L R) := by
    refine ContinuousOn.div ?_ ?_ fun u hu ↦
      pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr (hφ'_ne u hu))
    · exact ((hh₂_cont.continuousOn.mul (Complex.continuous_ofReal.comp hφ'_cont).continuousOn).sub
        (hh₀_smooth.continuous.continuousOn.mul
          (Complex.continuous_ofReal.comp hφ''_cont).continuousOn)).mul
        ((Complex.continuous_ofReal.comp hφ'_cont).continuousOn.pow 2) |>.sub
        (((hh₁_smooth.continuous.continuousOn.mul
          (Complex.continuous_ofReal.comp hφ'_cont).continuousOn).sub
          (hh₀_smooth.continuous.continuousOn.mul
            (Complex.continuous_ofReal.comp hφ''_cont).continuousOn)).mul
          ((continuousOn_const.mul (Complex.continuous_ofReal.comp hφ'_cont).continuousOn).mul
            (Complex.continuous_ofReal.comp hφ''_cont).continuousOn))
    · exact (Complex.continuous_ofReal.comp hφ'_cont).continuousOn.pow 4
  have h_int_0 : IntervalIntegrable
      (fun u ↦ h₀ u * Complex.exp (Complex.I * (φ u : ℂ))) MeasureTheory.volume L R :=
    (hh₀_smooth.continuous.mul hexp_φ_cont).intervalIntegrable _ _
  have h_int_1 : IntervalIntegrable
      (fun u ↦ A₁ u * Complex.exp (Complex.I * (φ u : ℂ))) MeasureTheory.volume L R := by
    have hcont : ContinuousOn (fun u ↦ A₁ u * Complex.exp (Complex.I * (φ u : ℂ)))
        (Set.Icc L R) := by
      rw [← Set.uIcc_of_le hLR]
      exact hA₁_cont.mul hexp_φ_cont.continuousOn
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hLR).mpr hcont.integrableOn_Icc
  have h_ibp1 := integral_oscillatory_ibp (fun u _ ↦ hφ_deriv u) hφ'_ne
    (fun u _ ↦ ((contDiff_infty_iff_deriv.mp hh₀_smooth).1 u).hasDerivAt)
    hh₀_L hh₀_R h_int_0
    (by simpa [A₁, hφ'_deriv_eq] using h_int_1) (fun u _ ↦ by
      rw [hφ'_deriv_eq]; exact hφ'_deriv u)
  let A₂ : ℝ → ℂ := fun u ↦ (A₁' u * (φ' u : ℂ) - A₁ u * (φ'' u : ℂ)) / ((φ' u : ℂ) ^ 2)
  have hA₂_cont : ContinuousOn A₂ (Set.uIcc L R) := by
    refine ContinuousOn.div ?_ ?_ fun u hu ↦
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (hφ'_ne u hu))
    · exact (hA₁'_cont.mul (Complex.continuous_ofReal.comp hφ'_cont).continuousOn).sub
        (hA₁_cont.mul (Complex.continuous_ofReal.comp hφ''_cont).continuousOn)
    · exact (Complex.continuous_ofReal.comp hφ'_cont).continuousOn.pow 2
  have h_int_2 : IntervalIntegrable
      (fun u ↦ A₂ u * Complex.exp (Complex.I * (φ u : ℂ))) MeasureTheory.volume L R := by
    have hcont : ContinuousOn (fun u ↦ A₂ u * Complex.exp (Complex.I * (φ u : ℂ)))
        (Set.Icc L R) := by
      rw [← Set.uIcc_of_le hLR]
      exact hA₂_cont.mul hexp_φ_cont.continuousOn
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hLR).mpr
      (hcont.integrableOn_Icc)
  have hA₁L : A₁ L = 0 := by simp [A₁, hh₀_L, hh₁_L]
  have hA₁R : A₁ R = 0 := by simp [A₁, hh₀_R, hh₁_R]
  have h_ibp2 := integral_oscillatory_ibp (fun u _ ↦ hφ_deriv u) hφ'_ne
    hA₁_deriv hA₁L hA₁R h_int_1
    (by simpa [A₂, hφ'_deriv_eq] using h_int_2) (fun u _ ↦ by
      rw [hφ'_deriv_eq]; exact hφ'_deriv u)
  have h_ibp1_A₁ :
      ∫ u in L..R, h₀ u * Complex.exp (Complex.I * (φ u : ℂ)) =
        Complex.I * ∫ u in L..R, A₁ u * Complex.exp (Complex.I * (φ u : ℂ)) := by
    simpa only [A₁, h₁, hφ'_deriv_eq] using h_ibp1
  have h_ibp2_A₂ :
      ∫ u in L..R, A₁ u * Complex.exp (Complex.I * (φ u : ℂ)) =
        Complex.I * ∫ u in L..R, A₂ u * Complex.exp (Complex.I * (φ u : ℂ)) := by
    simpa only [A₂, hφ'_deriv_eq] using h_ibp2
  have hA₂_bd : ∀ u ∈ Set.Icc L R,
      ‖A₂ u * Complex.exp (Complex.I * (φ u : ℂ))‖ ≤
        ((M * K_ph ^ 2 + 5 * M * K_ph * (32 * Real.pi * b) +
          3 * M * (32 * Real.pi * b) ^ 2) / c ^ 4) * (X + |t|) ^ (-2 : ℤ) := by
    intro u hu
    have hu_uIcc : u ∈ Set.uIcc L R := by rwa [Set.uIcc_of_le hLR]
    have h_exp_norm : ‖Complex.exp (Complex.I * (φ u : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [norm_mul, h_exp_norm, mul_one]
    have hφ'_abs_lb : c * (X + |t|) ≤ ‖(φ' u : ℂ)‖ := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hφ'_lb u hu_uIcc
    have hφ'_abs_ub : ‖(φ' u : ℂ)‖ ≤ K_ph * (X + |t|) := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hφ'_ub u hu_uIcc
    have hφ''_abs_ub : ‖(φ'' u : ℂ)‖ ≤ (32 * Real.pi * b) * (X + |t|) := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using hφ''_ub u hu_uIcc
    have hA₁_num : ‖h₁ u * (φ' u : ℂ) - h₀ u * (φ'' u : ℂ)‖ ≤
        (M * K_ph + M * (32 * Real.pi * b)) * (X + |t|) := by
      calc ‖h₁ u * (φ' u : ℂ) - h₀ u * (φ'' u : ℂ)‖
          ≤ ‖h₁ u‖ * ‖(φ' u : ℂ)‖ + ‖h₀ u‖ * ‖(φ'' u : ℂ)‖ := by
            simpa only [norm_mul] using norm_sub_le (h₁ u * (φ' u : ℂ)) (h₀ u * (φ'' u : ℂ))
        _ ≤ M * (K_ph * (X + |t|)) + M * ((32 * Real.pi * b) * (X + |t|)) := by
            gcongr
            · exact hM1 u
            · exact hM0 u
        _ = (M * K_ph + M * (32 * Real.pi * b)) * (X + |t|) := by ring
    have hA₁_bd : ‖A₁ u‖ ≤
        ((M * K_ph + M * (32 * Real.pi * b)) / c ^ 2) * (X + |t|)⁻¹ := by
      dsimp [A₁]
      rw [norm_div, norm_pow]
      have hden_lb : (c * (X + |t|)) ^ 2 ≤ ‖(φ' u : ℂ)‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hφ'_abs_lb 2
      calc ‖h₁ u * (φ' u : ℂ) - h₀ u * (φ'' u : ℂ)‖ / ‖(φ' u : ℂ)‖ ^ 2
          ≤ ((M * K_ph + M * (32 * Real.pi * b)) * (X + |t|)) / (c * (X + |t|)) ^ 2 := by
            gcongr
        _ = ((M * K_ph + M * (32 * Real.pi * b)) / c ^ 2) * (X + |t|)⁻¹ := by
            field_simp [hc_pos.ne', hS_pos.ne']
    have hA₂_num_1 : ‖h₂ u * (φ' u : ℂ) - h₀ u * (φ'' u : ℂ)‖ ≤
        (M * K_ph + M * (32 * Real.pi * b)) * (X + |t|) := by
      calc ‖h₂ u * (φ' u : ℂ) - h₀ u * (φ'' u : ℂ)‖
          ≤ ‖h₂ u‖ * ‖(φ' u : ℂ)‖ + ‖h₀ u‖ * ‖(φ'' u : ℂ)‖ := by
            simpa only [norm_mul] using norm_sub_le (h₂ u * (φ' u : ℂ)) (h₀ u * (φ'' u : ℂ))
        _ ≤ M * (K_ph * (X + |t|)) + M * ((32 * Real.pi * b) * (X + |t|)) := by
            gcongr
            · exact hM2 u
            · exact hM0 u
        _ = (M * K_ph + M * (32 * Real.pi * b)) * (X + |t|) := by ring
    have hφ'_c : (φ' u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hφ'_ne u hu_uIcc)
    have hA₁'_mul_eq : A₁' u * (φ' u : ℂ) =
        ((h₂ u * (φ' u : ℂ) - h₀ u * (φ'' u : ℂ)) * (φ' u : ℂ) -
          (h₁ u * (φ' u : ℂ) - h₀ u * (φ'' u : ℂ)) * (2 * (φ'' u : ℂ))) /
          ((φ' u : ℂ) ^ 2) := by
      dsimp [A₁']
      field_simp [hφ'_c]
    have hA₁'_mul : ‖A₁' u * (φ' u : ℂ)‖ ≤
        (M * K_ph ^ 2 + 3 * M * K_ph * (32 * Real.pi * b) +
          2 * M * (32 * Real.pi * b) ^ 2) / c ^ 2 := by
      rw [hA₁'_mul_eq, norm_div, norm_pow]
      have hden_lb : (c * (X + |t|)) ^ 2 ≤ ‖(φ' u : ℂ)‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hφ'_abs_lb 2
      have hnum_le :
          ‖(h₂ u * (φ' u : ℂ) - h₀ u * (φ'' u : ℂ)) * (φ' u : ℂ) -
            (h₁ u * (φ' u : ℂ) - h₀ u * (φ'' u : ℂ)) * (2 * (φ'' u : ℂ))‖ ≤
          (M * K_ph ^ 2 + 3 * M * K_ph * (32 * Real.pi * b) +
            2 * M * (32 * Real.pi * b) ^ 2) * (X + |t|) ^ 2 := by
        calc ‖(h₂ u * (φ' u : ℂ) - h₀ u * (φ'' u : ℂ)) * (φ' u : ℂ) -
              (h₁ u * (φ' u : ℂ) - h₀ u * (φ'' u : ℂ)) * (2 * (φ'' u : ℂ))‖
            ≤ ‖h₂ u * (φ' u : ℂ) - h₀ u * (φ'' u : ℂ)‖ * ‖(φ' u : ℂ)‖ +
                ‖h₁ u * (φ' u : ℂ) - h₀ u * (φ'' u : ℂ)‖ * ‖2 * (φ'' u : ℂ)‖ :=
              (norm_sub_le _ _).trans (add_le_add (norm_mul _ _).le (norm_mul _ _).le)
          _ ≤ ((M * K_ph + M * (32 * Real.pi * b)) * (X + |t|)) * (K_ph * (X + |t|)) +
                ((M * K_ph + M * (32 * Real.pi * b)) * (X + |t|)) *
                  (2 * ((32 * Real.pi * b) * (X + |t|))) := by
              have h2φ'' : ‖2 * (φ'' u : ℂ)‖ ≤ 2 * ((32 * Real.pi * b) * (X + |t|)) := by
                rw [norm_mul, Complex.norm_ofNat]
                exact mul_le_mul_of_nonneg_left hφ''_abs_ub (by norm_num)
              gcongr
          _ = (M * K_ph ^ 2 + 3 * M * K_ph * (32 * Real.pi * b) +
                2 * M * (32 * Real.pi * b) ^ 2) * (X + |t|) ^ 2 := by ring
      calc ‖(h₂ u * (φ' u : ℂ) - h₀ u * (φ'' u : ℂ)) * (φ' u : ℂ) -
            (h₁ u * (φ' u : ℂ) - h₀ u * (φ'' u : ℂ)) * (2 * (φ'' u : ℂ))‖ /
            ‖(φ' u : ℂ)‖ ^ 2
          ≤ ((M * K_ph ^ 2 + 3 * M * K_ph * (32 * Real.pi * b) +
              2 * M * (32 * Real.pi * b) ^ 2) * (X + |t|) ^ 2) /
              (c * (X + |t|)) ^ 2 := by
            gcongr
        _ = (M * K_ph ^ 2 + 3 * M * K_ph * (32 * Real.pi * b) +
              2 * M * (32 * Real.pi * b) ^ 2) / c ^ 2 := by
            field_simp [hc_pos.ne', hS_pos.ne']
    have hA₁_mul : ‖A₁ u * (φ'' u : ℂ)‖ ≤
        (M * K_ph + M * (32 * Real.pi * b)) * (32 * Real.pi * b) / c ^ 2 := by
      rw [norm_mul]
      calc ‖A₁ u‖ * ‖(φ'' u : ℂ)‖
          ≤ (((M * K_ph + M * (32 * Real.pi * b)) / c ^ 2) * (X + |t|)⁻¹) *
              ((32 * Real.pi * b) * (X + |t|)) := by gcongr
        _ = (M * K_ph + M * (32 * Real.pi * b)) * (32 * Real.pi * b) / c ^ 2 := by
            field_simp [hS_pos.ne']
    have hnum_bd : ‖A₁' u * (φ' u : ℂ) - A₁ u * (φ'' u : ℂ)‖ ≤
        (M * K_ph ^ 2 + 5 * M * K_ph * (32 * Real.pi * b) +
          3 * M * (32 * Real.pi * b) ^ 2) / c ^ 2 := by
      have hextra : 0 ≤ M * K_ph * (32 * Real.pi * b) / c ^ 2 := by positivity
      calc ‖A₁' u * (φ' u : ℂ) - A₁ u * (φ'' u : ℂ)‖
          ≤ ‖A₁' u * (φ' u : ℂ)‖ + ‖A₁ u * (φ'' u : ℂ)‖ := norm_sub_le _ _
        _ ≤ (M * K_ph ^ 2 + 3 * M * K_ph * (32 * Real.pi * b) +
              2 * M * (32 * Real.pi * b) ^ 2) / c ^ 2 +
            (M * K_ph + M * (32 * Real.pi * b)) * (32 * Real.pi * b) / c ^ 2 :=
            add_le_add hA₁'_mul hA₁_mul
        _ = (M * K_ph ^ 2 + 4 * M * K_ph * (32 * Real.pi * b) +
              3 * M * (32 * Real.pi * b) ^ 2) / c ^ 2 := by ring
        _ ≤ (M * K_ph ^ 2 + 5 * M * K_ph * (32 * Real.pi * b) +
              3 * M * (32 * Real.pi * b) ^ 2) / c ^ 2 := by
            have hstep :
                (M * K_ph ^ 2 + 5 * M * K_ph * (32 * Real.pi * b) +
                  3 * M * (32 * Real.pi * b) ^ 2) / c ^ 2 =
                (M * K_ph ^ 2 + 4 * M * K_ph * (32 * Real.pi * b) +
                  3 * M * (32 * Real.pi * b) ^ 2) / c ^ 2 +
                M * K_ph * (32 * Real.pi * b) / c ^ 2 := by ring
            linarith
    dsimp [A₂]
    rw [norm_div, norm_pow]
    have hden_lb : (c * (X + |t|)) ^ 2 ≤ ‖(φ' u : ℂ)‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hφ'_abs_lb 2
    calc ‖A₁' u * (φ' u : ℂ) - A₁ u * (φ'' u : ℂ)‖ / ‖(φ' u : ℂ)‖ ^ 2
        ≤ ((M * K_ph ^ 2 + 5 * M * K_ph * (32 * Real.pi * b) +
            3 * M * (32 * Real.pi * b) ^ 2) / c ^ 2) / (c * (X + |t|)) ^ 2 := by
          gcongr
      _ = ((M * K_ph ^ 2 + 5 * M * K_ph * (32 * Real.pi * b) +
            3 * M * (32 * Real.pi * b) ^ 2) / c ^ 4) * (X + |t|) ^ (-2 : ℤ) := by
          rw [zpow_neg, zpow_ofNat]
          field_simp [hc_pos.ne', hS_pos.ne']
  calc ‖∫ u in L..R, h₀ u * Complex.exp (Complex.I * (φ u : ℂ))‖
      = ‖Complex.I * (Complex.I * ∫ u in L..R, A₂ u * Complex.exp (Complex.I * (φ u : ℂ)))‖ := by
        rw [h_ibp1_A₁, h_ibp2_A₂]
    _ = ‖∫ u in L..R, A₂ u * Complex.exp (Complex.I * (φ u : ℂ))‖ := by
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul]
    _ ≤ ∫ u in L..R, ‖A₂ u * Complex.exp (Complex.I * (φ u : ℂ))‖ :=
        intervalIntegral.norm_integral_le_integral_norm hLR
    _ ≤ ∫ _u in L..R, ((M * K_ph ^ 2 + 5 * M * K_ph * (32 * Real.pi * b) +
          3 * M * (32 * Real.pi * b) ^ 2) / c ^ 4) * (X + |t|) ^ (-2 : ℤ) :=
        intervalIntegral.integral_mono_on hLR
          (h_int_2.norm) intervalIntegrable_const hA₂_bd
    _ ≤ C * (X + |t|) ^ (-2 : ℤ) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        have hz_nn : 0 ≤ (X + |t|) ^ (-2 : ℤ) := by positivity
        dsimp [C]
        calc (R - L) * (((M * K_ph ^ 2 + 5 * M * K_ph * (32 * Real.pi * b) +
              3 * M * (32 * Real.pi * b) ^ 2) / c ^ 4) * (X + |t|) ^ (-2 : ℤ))
            = ((R - L) * (M * K_ph ^ 2 + 5 * M * K_ph * (32 * Real.pi * b) +
                3 * M * (32 * Real.pi * b) ^ 2) / c ^ 4) * (X + |t|) ^ (-2 : ℤ) := by ring
          _ ≤ ((R - L) * (M * K_ph ^ 2 + 5 * M * K_ph * (32 * Real.pi * b) +
                3 * M * (32 * Real.pi * b) ^ 2) / c ^ 4 + 1) * (X + |t|) ^ (-2 : ℤ) :=
              mul_le_mul_of_nonneg_right (by linarith) hz_nn

end Papers.arxiv_2610_22836
