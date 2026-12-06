module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matvei Fedin, Kirill Gubarev, Andrey
   Morozov, "Limits of the inverse scattering problem", arXiv:2608.13105 (v1),
   https://arxiv.org/abs/2608.13105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_13105.Defs
public import PaperLib.Analysis.RadonTransform.FilteredBackprojectionExt
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# X-Ray/Radon Bridge, Launch Geometry, and Infinite-Speed Newtonian Limit

This module formalizes Sections 2, 3, and 3.1 of `arXiv:2608.13105v1` (`Tomography.tex`):
- Equivalence of the 2D unit-disk X-ray transform and vector ray integral with the planar
  Radon transform, and scalar/vector filtered backprojection inversion.
- Launch geometry norms/orthogonality and gauge invariance of conservative forces under adding a
  constant to the potential.
- Newton's equation, dimensionless rescaling on `[0, 1]`, and the infinite-speed asymptotic limit
  of the measured momentum change and vector ray integral.

## Main declarations

- `radonFourierSlice`, `radonFourierSlice_eq_fourierIntegral`, `radon_fourier_slice_inversion`,
  `xrayTransform2D_eq_realRadonTransform`, `infVectorRayIntegral_chord_eq_vecRadonTransform`
- `scalarFilteredBackprojection_radon_inversion`,
  `scalarFilteredBackprojection_radon_inversion_lim`,
  `scalarFilteredBackprojection_radon_inversion_lim_unitDisk`,
  `vecFilteredBackprojection_radon_inversion`
- `norm_launchPoint`, `norm_launchTangent`, `inner_launchPoint_launchTangent`,
  `norm_launchVelocity`, `launchPoint_add_const_potential_grad`, `conservativeForce_add_const`
- `momentumChange_eq_integral_force`, `newton_rescaled_ode`,
  `vectorRayIntegral_eq_inf_plus_error`, `momentumChange_asymptotic`,
  `tendsto_vectorRayIntegral_atTop`, `exists_newton_infinite_speed_witness`
-/

public section

namespace Papers.arxiv_2608_13105

open InnerProductSpace MeasureTheory Filter Topology
open scoped FourierTransform

section XRayAndRadonBridge

private lemma norm_chordPoint_sq' (θ ρ s : ℝ) : ‖chordPoint θ ρ s‖ ^ 2 = ρ ^ 2 + s ^ 2 := by
  rw [chordPoint_apply, norm_add_sq_real, inner_smul_left, inner_smul_right,
    inner_unitNormal_unitTangent, norm_smul, norm_smul, norm_unitNormal, norm_unitTangent,
    RCLike.conj_to_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
  ring

private lemma chordEntry_add_smul_eq (θ ρ t : ℝ) :
    chordEntry θ ρ + t • unitTangent θ = chordPoint θ ρ (t - chordLength ρ / 2) := by
  rw [chordEntry_apply, chordPoint_apply, sub_smul]
  module

private lemma f_chordPoint_zero_outside {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsupp : ∀ x, 1 < ‖x‖ → f x = 0) (θ ρ : ℝ) (hρ : |ρ| ≤ 1)
    {t : ℝ} (ht : t ∉ Set.Icc (0 : ℝ) (chordLength ρ)) :
    f (chordEntry θ ρ + t • unitTangent θ) = 0 := by
  rw [chordEntry_add_smul_eq]
  apply hsupp
  have h1 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [sq_abs ρ, abs_nonneg ρ]
  have hL : 0 ≤ chordLength ρ := by rw [chordLength_apply]; positivity
  have hLsq : (chordLength ρ / 2) ^ 2 = 1 - ρ ^ 2 := by
    rw [chordLength_apply]
    nlinarith [Real.sq_sqrt h1]
  have hcase : t < 0 ∨ chordLength ρ < t := by
    rw [Set.mem_Icc, not_and_or] at ht
    rcases ht with ht0 | htL
    · exact Or.inl (lt_of_not_ge ht0)
    · exact Or.inr (lt_of_not_ge htL)
  have hssq : (chordLength ρ / 2) ^ 2 < (t - chordLength ρ / 2) ^ 2 := by
    rcases hcase with ht0 | htL <;> nlinarith
  have hnorm_sq : 1 < ‖chordPoint θ ρ (t - chordLength ρ / 2)‖ ^ 2 := by
    rw [norm_chordPoint_sq']
    linarith
  nlinarith [norm_nonneg (chordPoint θ ρ (t - chordLength ρ / 2))]

/-- On functions supported in the unit disk, the finite-chord 2D X-ray transform equals the
planar Radon transform (`Tomography.tex:203, 208`). -/
theorem xrayTransform2D_eq_realRadonTransform {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsupp : ∀ x, 1 < ‖x‖ → f x = 0) (θ : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    xrayTransform2D f (chordEntry θ ρ) θ (chordLength ρ) =
      MeasureTheory.realRadonTransform f (MeasureTheory.unitCircleMap θ) ρ := by
  have hL : 0 ≤ chordLength ρ := by rw [chordLength_apply]; positivity
  rw [xrayTransform2D_apply, intervalIntegral.integral_of_le hL,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc,
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero
      (fun t ht ↦ f_chordPoint_zero_outside hsupp θ ρ hρ ht),
    MeasureTheory.realRadonTransform_apply]
  have hcongr : (fun t : ℝ ↦ f (chordEntry θ ρ + t • unitTangent θ)) =
      fun t : ℝ ↦ f (ρ • (MeasureTheory.unitCircleMap θ).1 +
        (t - chordLength ρ / 2) • MeasureTheory.perpUnit2 (MeasureTheory.unitCircleMap θ).1) := by
    ext1 t
    rw [chordEntry_add_smul_eq, chordPoint_apply, unitNormal_apply, unitTangent_apply,
      unitNormal_apply]
  rw [hcongr]
  exact MeasureTheory.integral_sub_right_eq_self
    (fun s : ℝ ↦ f (ρ • (MeasureTheory.unitCircleMap θ).1 +
      s • MeasureTheory.perpUnit2 (MeasureTheory.unitCircleMap θ).1))
    (chordLength ρ / 2)

/-- Componentwise equivalence between `infVectorRayIntegral` along the unit-disk chord and
`vecRadonTransform` (`Tomography.tex:208, 429–431`). -/
theorem infVectorRayIntegral_chord_eq_vecRadonTransform
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hsupp : ∀ x, 1 < ‖x‖ → F x = 0) (θ : ℝ) {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hF : IntervalIntegrable
      (fun t : ℝ ↦ F (chordEntry θ ρ + t • unitTangent θ)) volume 0 (chordLength ρ)) :
    infVectorRayIntegral F (chordEntry θ ρ) (unitTangent θ) (chordLength ρ) =
      vecRadonTransform F (MeasureTheory.unitCircleMap θ) ρ := by
  ext i
  have hcomp :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).intervalIntegral_comp_comm hF
  rw [infVectorRayIntegral_apply, vecRadonTransform_apply]
  change (EuclideanSpace.proj i) (∫ t in (0 : ℝ)..chordLength ρ,
      F (chordEntry θ ρ + t • unitTangent θ)) = _
  rw [← hcomp]
  have hsupp_i : ∀ x, 1 < ‖x‖ → F x i = 0 := fun x hx ↦ by
    have h0 := hsupp x hx
    simp [h0]
  have hL : (∫ t in (0 : ℝ)..chordLength ρ,
      (EuclideanSpace.proj i) (F (chordEntry θ ρ + t • unitTangent θ))) =
      xrayTransform2D (fun x ↦ F x i) (chordEntry θ ρ) θ (chordLength ρ) := by
    rw [xrayTransform2D_apply]
    rfl
  rw [hL, xrayTransform2D_eq_realRadonTransform hsupp_i θ hρ]

/-- Fourier transform along the radial variable $\rho$ of the planar Radon transform
(`Tomography.tex:215`): $S(r, \theta) = \int R f(\rho, \theta) e^{-2\pi i r \rho}\,d\rho$. -/
noncomputable def radonFourierSlice (f : EuclideanSpace ℝ (Fin 2) → ℝ) (r θ : ℝ) : ℂ :=
  ∫ ρ : ℝ, (MeasureTheory.realRadonTransform f (MeasureTheory.unitCircleMap θ) ρ : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I * r * ρ)

theorem radonFourierSlice_def :
    radonFourierSlice = fun (f : EuclideanSpace ℝ (Fin 2) → ℝ) (r θ : ℝ) ↦
      ∫ ρ : ℝ, (MeasureTheory.realRadonTransform f (MeasureTheory.unitCircleMap θ) ρ : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * r * ρ) := by rfl

@[simp, grind =]
theorem radonFourierSlice_apply (f : EuclideanSpace ℝ (Fin 2) → ℝ) (r θ : ℝ) :
    radonFourierSlice f r θ =
      ∫ ρ : ℝ, (MeasureTheory.realRadonTransform f (MeasureTheory.unitCircleMap θ) ρ : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * r * ρ) := by rfl

/-- Identification of `radonFourierSlice` with the unitary 1D Fourier transform of the Radon
sinogram (`Tomography.tex:215`). -/
theorem radonFourierSlice_eq_fourierIntegral (f : EuclideanSpace ℝ (Fin 2) → ℝ) (r θ : ℝ) :
    radonFourierSlice f r θ =
      𝓕 (fun ρ : ℝ ↦
        (MeasureTheory.realRadonTransform f (MeasureTheory.unitCircleMap θ) ρ : ℂ)) r := by
  have h1 : radonFourierSlice f r θ =
      MeasureTheory.angularFourier1D
        (fun ρ : ℝ ↦
          (MeasureTheory.realRadonTransform f (MeasureTheory.unitCircleMap θ) ρ : ℂ))
        (2 * Real.pi * r) := by
    rw [radonFourierSlice_apply, MeasureTheory.angularFourier1D_apply]
    congr 1 with ρ
    congr 2
    push_cast
    ring
  rw [h1, MeasureTheory.angularFourier1D_eq_fourier,
    mul_div_cancel_left₀ r Real.two_pi_pos.ne']

/-- Explicit planar Fourier-slice Radon inversion (`Tomography.tex:219`):
$f(x, y) = \int_0^\pi \int_{\mathbb{R}} |r| S(r, \theta) e^{2\pi i r (x \cos\theta + y \sin\theta)}
\,dr\,d\theta$. -/
theorem radon_fourier_slice_inversion {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf_cont : Continuous f) (hf_int : Integrable f volume)
    (hfF_int : Integrable (𝓕 (fun y ↦ (f y : ℂ))) volume)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (f x : ℂ) = ∫ θ in (0 : ℝ)..Real.pi, ∫ r : ℝ,
      ((|r| : ℝ) : ℂ) * radonFourierSlice f r θ *
        Complex.exp (2 * Real.pi * Complex.I * r *
          ↑(x.ofLp 0 * Real.cos θ + x.ofLp 1 * Real.sin θ)) := by
  have hinv := MeasureTheory.realRadonTransform_fourier_inversion hf_cont hf_int hfF_int x
  refine hinv.trans (intervalIntegral.integral_congr fun θ _ ↦ integral_congr_ae (.of_forall
    fun r ↦ ?_))
  have hin : ⟪x, (MeasureTheory.unitCircleMap θ).1⟫_ℝ =
      x.ofLp 0 * Real.cos θ + x.ofLp 1 * Real.sin θ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [MeasureTheory.unitCircleMap_ofLp_zero, MeasureTheory.unitCircleMap_ofLp_one, mul_comm]
  dsimp only
  rw [radonFourierSlice_eq_fourierIntegral, hin]

/-- Scalar Radon inversion via `scalarFilteredBackprojection` for $f \in C^3_c(\mathbb{R}^2,
\mathbb{R})$ (`Tomography.tex:215–219`). -/
theorem scalarFilteredBackprojection_radon_inversion {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsupp : HasCompactSupport f) (hf : ContDiff ℝ 3 f) (x : EuclideanSpace ℝ (Fin 2)) :
    scalarFilteredBackprojection
        (fun θ ρ ↦ MeasureTheory.realRadonTransform f (MeasureTheory.unitCircleMap θ) ρ) x =
      f x := by
  rw [scalarFilteredBackprojection_apply]
  simpa only [unitNormal_apply] using
    (MeasureTheory.realRadonTransform_filtered_backprojection hsupp hf x).symm

/-- Scalar filtered backprojection inversion in explicit Cauchy principal-value limit form
(`Tomography.tex:219, 433`). -/
theorem scalarFilteredBackprojection_radon_inversion_lim {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hsupp : HasCompactSupport f) (hf : ContDiff ℝ 3 f) (x : EuclideanSpace ℝ (Fin 2)) :
    (2 * Real.pi ^ 2)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        Filter.limUnder (𝓝[>] (0 : ℝ)) (fun δ : ℝ ↦
          ∫ ρ in {ρ : ℝ | δ ≤ |⟪x, unitNormal θ⟫_ℝ - ρ|},
            deriv (MeasureTheory.realRadonTransform f (MeasureTheory.unitCircleMap θ)) ρ /
              (⟪x, unitNormal θ⟫_ℝ - ρ)) =
      f x := by
  simpa only [unitNormal_apply] using
    (MeasureTheory.realRadonTransform_filtered_backprojection_lim hsupp hf x).symm

/-- For $f \in C^3_c(\mathbb{R}^2, \mathbb{R})$ supported in the closed unit disk, the radial
principal-value integral in filtered backprojection restricts to $[-1, 1]$
(`Tomography.tex:433`). -/
theorem scalarFilteredBackprojection_radon_inversion_lim_unitDisk
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hsupp : HasCompactSupport f) (hf : ContDiff ℝ 3 f)
    (hdisk : ∀ y : EuclideanSpace ℝ (Fin 2), 1 < ‖y‖ → f y = 0)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (2 * Real.pi ^ 2)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        Filter.limUnder (𝓝[>] (0 : ℝ)) (fun δ : ℝ ↦
          ∫ ρ in {ρ : ℝ | ρ ∈ Set.Icc (-1 : ℝ) 1 ∧ δ ≤ |⟪x, unitNormal θ⟫_ℝ - ρ|},
            deriv (MeasureTheory.realRadonTransform f (MeasureTheory.unitCircleMap θ)) ρ /
              (⟪x, unitNormal θ⟫_ℝ - ρ)) =
      f x := by
  have hvanish : ∀ θ ρ : ℝ, 1 < |ρ| →
      deriv (MeasureTheory.realRadonTransform f (MeasureTheory.unitCircleMap θ)) ρ = 0 := by
    intro θ ρ hρ
    have hev : (fun s : ℝ ↦ MeasureTheory.realRadonTransform f (MeasureTheory.unitCircleMap θ) s)
        =ᶠ[𝓝 ρ] fun _ ↦ 0 := by
      filter_upwards [isOpen_lt continuous_const continuous_abs |>.mem_nhds hρ] with s hs
      rw [MeasureTheory.realRadonTransform_apply]
      have hzero : (fun t : ℝ ↦
          f (s • (MeasureTheory.unitCircleMap θ).1 +
            t • MeasureTheory.perpUnit2 (MeasureTheory.unitCircleMap θ).1)) = fun _ ↦ 0 := by
        ext1 t
        apply hdisk
        have hpt : s • (MeasureTheory.unitCircleMap θ).1 +
            t • MeasureTheory.perpUnit2 (MeasureTheory.unitCircleMap θ).1 =
            chordPoint θ s t := by
          rw [chordPoint_apply, unitNormal_apply, unitTangent_apply, unitNormal_apply]
        rw [hpt]
        have hsq : 1 < ‖chordPoint θ s t‖ ^ 2 := by
          rw [norm_chordPoint_sq']
          have hs2 : 1 < s ^ 2 := by nlinarith [sq_abs s]
          nlinarith [sq_nonneg t]
        nlinarith [norm_nonneg (chordPoint θ s t)]
      rw [hzero, MeasureTheory.integral_zero]
    exact hev.deriv_eq.trans (deriv_const ρ 0)
  have hlim_eq : ∀ θ δ : ℝ,
      (∫ ρ in {ρ : ℝ | ρ ∈ Set.Icc (-1 : ℝ) 1 ∧ δ ≤ |⟪x, unitNormal θ⟫_ℝ - ρ|},
        deriv (MeasureTheory.realRadonTransform f (MeasureTheory.unitCircleMap θ)) ρ /
          (⟪x, unitNormal θ⟫_ℝ - ρ)) =
      (∫ ρ in {ρ : ℝ | δ ≤ |⟪x, unitNormal θ⟫_ℝ - ρ|},
        deriv (MeasureTheory.realRadonTransform f (MeasureTheory.unitCircleMap θ)) ρ /
          (⟪x, unitNormal θ⟫_ℝ - ρ)) := by
    intro θ δ
    set g : ℝ → ℝ := fun ρ ↦
      deriv (MeasureTheory.realRadonTransform f (MeasureTheory.unitCircleMap θ)) ρ /
        (⟪x, unitNormal θ⟫_ℝ - ρ)
    set S₁ : Set ℝ := {ρ : ℝ | ρ ∈ Set.Icc (-1 : ℝ) 1 ∧ δ ≤ |⟪x, unitNormal θ⟫_ℝ - ρ|}
    set S₂ : Set ℝ := {ρ : ℝ | δ ≤ |⟪x, unitNormal θ⟫_ℝ - ρ|}
    have hS₁ : MeasurableSet S₁ :=
      measurableSet_Icc.inter (measurableSet_le measurable_const
        (continuous_abs.comp (continuous_const.sub continuous_id')).measurable)
    have hS₂ : MeasurableSet S₂ :=
      measurableSet_le measurable_const
        (continuous_abs.comp (continuous_const.sub continuous_id')).measurable
    rw [← MeasureTheory.integral_indicator hS₁, ← MeasureTheory.integral_indicator hS₂]
    congr 1
    ext1 ρ
    by_cases h1 : ρ ∈ S₁
    · have h12 : ρ ∈ S₂ := h1.2
      simp only [Set.indicator_of_mem h1, Set.indicator_of_mem h12]
    · by_cases h2 : ρ ∈ S₂
      · have hnot : ρ ∉ Set.Icc (-1 : ℝ) 1 := fun hmem ↦ h1 ⟨hmem, h2⟩
        have hgt : 1 < |ρ| := by
          rw [Set.mem_Icc, not_and_or] at hnot
          rcases hnot with hl | hr
          · exact lt_of_lt_of_le (by linarith) (neg_le_abs ρ)
          · exact lt_of_lt_of_le (by linarith) (le_abs_self ρ)
        simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem h2,
          hvanish θ ρ hgt, zero_div]
      · simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]
  simp_rw [hlim_eq]
  exact scalarFilteredBackprojection_radon_inversion_lim hsupp hf x

/-- Componentwise vector Radon inversion for $\mathbf{F} \in C^3_c(\mathbb{R}^2, \mathbb{R}^2)$
(`Tomography.tex:433`). -/
theorem vecFilteredBackprojection_radon_inversion
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hsupp : HasCompactSupport F) (hf : ContDiff ℝ 3 F) (x : EuclideanSpace ℝ (Fin 2)) :
    vecFilteredBackprojection
        (fun θ ρ ↦ vecRadonTransform F (MeasureTheory.unitCircleMap θ) ρ) x =
      F x := by
  ext i
  rw [vecFilteredBackprojection_apply]
  have hsupp_i : HasCompactSupport (fun y ↦ F y i) :=
    hsupp.comp_left (g := fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (by simp)
  have hf_i : ContDiff ℝ 3 (fun y ↦ F y i) :=
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp hf
  simpa [vecRadonTransform_apply] using
    scalarFilteredBackprojection_radon_inversion hsupp_i hf_i x

end XRayAndRadonBridge

section LaunchGeometry

/-- The boundary launch point `launchPoint φ` lies on the unit circle (`Tomography.tex:257`). -/
theorem norm_launchPoint (φ : ℝ) : ‖launchPoint φ‖ = 1 := by
  rw [launchPoint_apply, norm_unitNormal]

/-- The boundary launch tangent `launchTangent φ` has unit norm (`Tomography.tex:261`). -/
theorem norm_launchTangent (φ : ℝ) : ‖launchTangent φ‖ = 1 := by
  rw [launchTangent_apply, norm_unitTangent]

/-- The boundary launch point and tangent are orthogonal (`Tomography.tex:257, 261`). -/
theorem inner_launchPoint_launchTangent (φ : ℝ) :
    ⟪launchPoint φ, launchTangent φ⟫_ℝ = 0 := by
  rw [launchPoint_apply, launchTangent_apply, inner_unitNormal_unitTangent]

/-- The initial speed satisfies `‖launchVelocity v₀ φ γ‖ = |v₀|` (`Tomography.tex:268`). -/
theorem norm_launchVelocity (v₀ φ γ : ℝ) : ‖launchVelocity v₀ φ γ‖ = |v₀| := by
  rw [launchVelocity_apply, norm_smul, norm_unitNormal, Real.norm_eq_abs, mul_one]

/-- Adding a constant $C$ to a potential $U$ leaves its gradient invariant
(`Tomography.tex:250`). -/
theorem launchPoint_add_const_potential_grad
    (U : EuclideanSpace ℝ (Fin 2) → ℝ) (C : ℝ) :
    gradient (fun x ↦ U x + C) = gradient U := by
  ext x : 1
  simp only [gradient, fderiv_add_const]

/-- Adding a constant $C$ to a potential $U$ leaves the conservative force $-\nabla U$ invariant
(`Tomography.tex:248–252`). -/
theorem conservativeForce_add_const
    (U : EuclideanSpace ℝ (Fin 2) → ℝ) (C : ℝ) :
    (fun x ↦ -gradient (fun y ↦ U y + C) x) = fun x ↦ -gradient U x := by
  rw [launchPoint_add_const_potential_grad]

end LaunchGeometry

section NewtonAndInfiniteSpeedLimit

/-- Integrated Newton second law: $m (\dot{\mathbf{x}}(T) - \dot{\mathbf{x}}(0)) =
\int_0^T \mathbf{F}(\mathbf{x}(t))\,dt$ (`Tomography.tex:425, 539`). -/
theorem momentumChange_eq_integral_force
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {m T : ℝ} (hm : m ≠ 0)
    (hF_int : IntervalIntegrable (fun t : ℝ ↦ F (x t)) volume 0 T)
    (hnewton : ∀ t ∈ Set.uIcc (0 : ℝ) T,
      HasDerivAt (fun s ↦ deriv x s) (m⁻¹ • F (x t)) t) :
    momentumChange m (deriv x 0) (deriv x T) = ∫ t in (0 : ℝ)..T, F (x t) := by
  have hint : ∫ t in (0 : ℝ)..T, m⁻¹ • F (x t) = deriv x T - deriv x 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hnewton (hF_int.smul m⁻¹)
  rw [momentumChange_apply, ← hint, ← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [smul_smul, mul_inv_cancel₀ hm, one_smul]

/-- Dimensionless rescaling $\chi = t / T$, $\mathbf{y}(\chi) = \mathbf{x}(T \chi)$ transforms
Newton's equation into $m \mathbf{y}''(\chi) = T^2 \mathbf{F}(\mathbf{y}(\chi))$
(`Tomography.tex:452`). -/
theorem newton_rescaled_ode
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x : ℝ → EuclideanSpace ℝ (Fin 2)} {m T χ : ℝ} (hm : m ≠ 0) (hT : T ≠ 0)
    (hx_diff : ∀ᶠ t in 𝓝 (T * χ), DifferentiableAt ℝ x t)
    (hnewton : HasDerivAt (fun s ↦ deriv x s) (m⁻¹ • F (x (T * χ))) (T * χ)) :
    let y : ℝ → EuclideanSpace ℝ (Fin 2) := fun η ↦ x (T * η)
    m • deriv (deriv y) χ = T ^ 2 • F (y χ) := by
  intro y
  have hy_ev : (fun η : ℝ ↦ deriv y η) =ᶠ[𝓝 χ] fun η ↦ T • deriv x (T * η) := by
    have hcont : ContinuousAt (fun η : ℝ ↦ T * η) χ := continuousAt_const.mul continuousAt_id
    filter_upwards [hcont.preimage_mem_nhds hx_diff] with η hη
    have hd : HasDerivAt y (T • deriv x (T * η)) η := by
      simpa only [y, Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
        mul_one] using
        hη.hasDerivAt.hasFDerivAt.comp_hasDerivAt η ((hasDerivAt_id' η).const_mul T)
    exact hd.deriv
  have hd2 : HasDerivAt (fun η : ℝ ↦ T • deriv x (T * η))
      (T • (T • (m⁻¹ • F (x (T * χ))))) χ := by
    refine HasDerivAt.const_smul T ?_
    simpa only [Function.comp_def, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul,
      mul_one] using
      hnewton.hasFDerivAt.comp_hasDerivAt χ ((hasDerivAt_id' χ).const_mul T)
  rw [hy_ev.deriv_eq, hd2.deriv]
  simp only [y, smul_smul]
  congr 1
  field_simp [hm, hT]

private lemma intervalIntegral_comp_const_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : ℝ → E) (c : ℝ) :
    ∫ t in (0 : ℝ)..c, g t = c • ∫ χ in (0 : ℝ)..(1 : ℝ), g (c * χ) := by
  by_cases hc : c = 0
  · subst hc; simp
  · rw [intervalIntegral.integral_comp_mul_left g hc, mul_zero, mul_one, smul_smul,
      mul_inv_cancel₀ hc, one_smul]

/-- Finite-speed vector ray integral equals the infinite-speed ray integral up to $O(v^{-2})$
(`Tomography.tex:425, 429`). -/
theorem vectorRayIntegral_eq_inf_plus_error
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x_in τ : EuclideanSpace ℝ (Fin 2)} {L m v₀ C₁ C₂ K : ℝ}
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ → ℝ}
    (hm : m ≠ 0) (hv₀ : 0 < v₀) (hK : 0 ≤ K)
    (hF_lip : ∀ a b, ‖F a - F b‖ ≤ K * ‖a - b‖)
    (hT_nonneg : ∀ v ≥ v₀, 0 ≤ T v)
    (hx_cont : ∀ v ≥ v₀, ContinuousOn (x v) (Set.Icc 0 (T v)))
    (hnewton : ∀ v ≥ v₀, ∀ t ∈ Set.uIcc (0 : ℝ) (T v),
      HasDerivAt (fun s ↦ deriv (x v) s) (m⁻¹ • F (x v t)) t)
    (hx_bd : ∀ v ≥ v₀, ∀ χ ∈ Set.Icc (0 : ℝ) 1,
      ‖x v (T v * χ) - unperturbedChord x_in τ L χ‖ ≤ C₁ / v ^ 2)
    (hT_bd : ∀ v ≥ v₀, |T v - L / v| ≤ C₂ / v ^ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ≥ v₀,
      ‖vectorRayIntegral m v (deriv (x v) 0) (deriv (x v) (T v)) -
        infVectorRayIntegral F x_in τ L‖ ≤ C / v ^ 2 := by
  have hF_cont : Continuous F := Metric.continuous_iff.mpr fun a ε hε ↦
    ⟨ε / (K + 1), div_pos hε (by linarith), fun b hb ↦
      calc dist (F b) (F a) = ‖F b - F a‖ := dist_eq_norm _ _
        _ ≤ K * ‖b - a‖ := hF_lip b a
        _ = K * dist b a := by rw [dist_eq_norm]
        _ ≤ (K + 1) * dist b a := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (K + 1) * (ε / (K + 1)) := mul_lt_mul_of_pos_left hb (by linarith)
        _ = ε := mul_div_cancel₀ _ (by linarith)⟩
  have hI₀_cont : ContinuousOn (fun χ : ℝ ↦ F (unperturbedChord x_in τ L χ)) (Set.Icc 0 1) := by
    simp only [unperturbedChord_def]
    exact (hF_cont.comp (continuous_const.add ((continuous_const.mul continuous_id').smul
      continuous_const))).continuousOn
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hI₀_cont
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 ⟨le_rfl, zero_le_one⟩)
  have hC₁ : 0 ≤ C₁ := by
    have h0 := hx_bd v₀ le_rfl 0 ⟨le_rfl, zero_le_one⟩
    have hv0sq : 0 < v₀ ^ 2 := sq_pos_of_pos hv₀
    exact nonneg_of_mul_nonneg_left (le_trans (norm_nonneg _) h0 |>.trans_eq (div_eq_mul_inv _ _))
      (inv_pos.mpr hv0sq)
  have hC₂ : 0 ≤ C₂ := by
    have h0 := hT_bd v₀ le_rfl
    have hv0cb : 0 < v₀ ^ 3 := pow_pos hv₀ 3
    exact nonneg_of_mul_nonneg_left (le_trans (abs_nonneg _) h0 |>.trans_eq (div_eq_mul_inv _ _))
      (inv_pos.mpr hv0cb)
  refine ⟨(|L| + C₂ / v₀ ^ 2) * (K * C₁) + C₂ * M, by positivity, fun v hv ↦ ?_⟩
  have hv_pos : 0 < v := lt_of_lt_of_le hv₀ hv
  have hT_v := hT_nonneg v hv
  have hx_cont_v : ContinuousOn (fun t : ℝ ↦ F (x v t)) (Set.uIcc 0 (T v)) := by
    rw [Set.uIcc_of_le hT_v]
    exact hF_cont.comp_continuousOn (hx_cont v hv)
  have hmom := momentumChange_eq_integral_force hm hx_cont_v.intervalIntegrable (hnewton v hv)
  rw [vectorRayIntegral_eq_smul_momentumChange, hmom,
    intervalIntegral_comp_const_mul (fun t ↦ F (x v t)) (T v), smul_smul,
    infVectorRayIntegral_apply]
  have hinf : (∫ s in (0 : ℝ)..L, F (x_in + s • τ)) =
      L • ∫ χ in (0 : ℝ)..(1 : ℝ), F (unperturbedChord x_in τ L χ) := by
    simpa [unperturbedChord_apply] using
      intervalIntegral_comp_const_mul (fun s ↦ F (x_in + s • τ)) L
  rw [hinf]
  set I_v : EuclideanSpace ℝ (Fin 2) := ∫ χ in (0 : ℝ)..(1 : ℝ), F (x v (T v * χ))
  set I₀ : EuclideanSpace ℝ (Fin 2) := ∫ χ in (0 : ℝ)..(1 : ℝ), F (unperturbedChord x_in τ L χ)
  have hsplit : (v * T v) • I_v - L • I₀ = (v * T v) • (I_v - I₀) + (v * T v - L) • I₀ := by
    module
  rw [hsplit]
  have hIv_cont : ContinuousOn (fun χ : ℝ ↦ F (x v (T v * χ))) (Set.Icc 0 1) := by
    refine hF_cont.comp_continuousOn
      ((hx_cont v hv).comp (continuous_const.mul continuous_id').continuousOn
        fun χ hχ ↦ ⟨mul_nonneg hT_v hχ.1, mul_le_of_le_one_right hT_v hχ.2⟩)
  have hI_diff : ‖I_v - I₀‖ ≤ K * C₁ / v ^ 2 := by
    rw [← intervalIntegral.integral_sub
      (ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le zero_le_one]))
      (ContinuousOn.intervalIntegrable (by rwa [Set.uIcc_of_le zero_le_one]))]
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := K * C₁ / v ^ 2) fun χ hχ ↦ by
        rw [Set.uIoc_of_le zero_le_one] at hχ
        have hχ' : χ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hχ
        calc ‖F (x v (T v * χ)) - F (unperturbedChord x_in τ L χ)‖
            ≤ K * ‖x v (T v * χ) - unperturbedChord x_in τ L χ‖ := hF_lip _ _
          _ ≤ K * (C₁ / v ^ 2) := mul_le_mul_of_nonneg_left (hx_bd v hv χ hχ') hK
          _ = K * C₁ / v ^ 2 := by ring
    simpa only [sub_zero, abs_one, mul_one] using hnorm
  have hI₀_norm : ‖I₀‖ ≤ M := by
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (C := M) fun χ hχ ↦ hM χ (Set.Ioc_subset_Icc_self (by rwa [Set.uIoc_of_le zero_le_one] at hχ))
    simpa only [sub_zero, abs_one, mul_one] using hnorm
  have hvT_diff : |v * T v - L| ≤ C₂ / v ^ 2 := by
    have h1 : v * T v - L = v * (T v - L / v) := by field_simp [hv_pos.ne']
    rw [h1, abs_mul, abs_of_pos hv_pos]
    calc v * |T v - L / v|
        ≤ v * (C₂ / v ^ 3) := mul_le_mul_of_nonneg_left (hT_bd v hv) hv_pos.le
      _ = C₂ / v ^ 2 := by field_simp [hv_pos.ne']
  have hvT_abs : |v * T v| ≤ |L| + C₂ / v₀ ^ 2 := by
    have h1 : |v * T v| ≤ |L| + |v * T v - L| := by
      calc |v * T v| = |L + (v * T v - L)| := by ring_nf
        _ ≤ |L| + |v * T v - L| := abs_add_le _ _
    have hdiv : C₂ / v ^ 2 ≤ C₂ / v₀ ^ 2 :=
      div_le_div_of_nonneg_left hC₂ (sq_pos_of_pos hv₀) (sq_le_sq' (by linarith) hv)
    linarith
  calc ‖(v * T v) • (I_v - I₀) + (v * T v - L) • I₀‖
      ≤ ‖(v * T v) • (I_v - I₀)‖ + ‖(v * T v - L) • I₀‖ := norm_add_le _ _
    _ = |v * T v| * ‖I_v - I₀‖ + |v * T v - L| * ‖I₀‖ := by simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ (|L| + C₂ / v₀ ^ 2) * (K * C₁ / v ^ 2) + (C₂ / v ^ 2) * M :=
        add_le_add (mul_le_mul hvT_abs hI_diff (norm_nonneg _) (by positivity))
          (mul_le_mul hvT_diff hI₀_norm (norm_nonneg _) (by positivity))
    _ = ((|L| + C₂ / v₀ ^ 2) * (K * C₁) + C₂ * M) / v ^ 2 := by ring

/-- Momentum change admits the $O(v^{-3})$ expansion $m \Delta \mathbf{v} = v^{-1}
\mathbf{J}_\infty + O(v^{-3})$ (`Tomography.tex:425`). -/
theorem momentumChange_asymptotic
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x_in τ : EuclideanSpace ℝ (Fin 2)} {L m v₀ C₁ C₂ K : ℝ}
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ → ℝ}
    (hm : m ≠ 0) (hv₀ : 0 < v₀) (hK : 0 ≤ K)
    (hF_lip : ∀ a b, ‖F a - F b‖ ≤ K * ‖a - b‖)
    (hT_nonneg : ∀ v ≥ v₀, 0 ≤ T v)
    (hx_cont : ∀ v ≥ v₀, ContinuousOn (x v) (Set.Icc 0 (T v)))
    (hnewton : ∀ v ≥ v₀, ∀ t ∈ Set.uIcc (0 : ℝ) (T v),
      HasDerivAt (fun s ↦ deriv (x v) s) (m⁻¹ • F (x v t)) t)
    (hx_bd : ∀ v ≥ v₀, ∀ χ ∈ Set.Icc (0 : ℝ) 1,
      ‖x v (T v * χ) - unperturbedChord x_in τ L χ‖ ≤ C₁ / v ^ 2)
    (hT_bd : ∀ v ≥ v₀, |T v - L / v| ≤ C₂ / v ^ 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v ≥ v₀,
      ‖momentumChange m (deriv (x v) 0) (deriv (x v) (T v)) -
        v⁻¹ • infVectorRayIntegral F x_in τ L‖ ≤ C / v ^ 3 := by
  obtain ⟨C, hC0, hC⟩ := vectorRayIntegral_eq_inf_plus_error hm hv₀ hK hF_lip hT_nonneg
    hx_cont hnewton hx_bd hT_bd
  refine ⟨C, hC0, fun v hv ↦ ?_⟩
  have hv_pos : 0 < v := lt_of_lt_of_le hv₀ hv
  have hrew : momentumChange m (deriv (x v) 0) (deriv (x v) (T v)) -
      v⁻¹ • infVectorRayIntegral F x_in τ L =
      v⁻¹ • (vectorRayIntegral m v (deriv (x v) 0) (deriv (x v) (T v)) -
        infVectorRayIntegral F x_in τ L) := by
    rw [smul_sub, vectorRayIntegral_eq_smul_momentumChange, smul_smul,
      inv_mul_cancel₀ hv_pos.ne', one_smul]
  rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos)]
  calc v⁻¹ * ‖vectorRayIntegral m v (deriv (x v) 0) (deriv (x v) (T v)) -
        infVectorRayIntegral F x_in τ L‖
      ≤ v⁻¹ * (C / v ^ 2) := mul_le_mul_of_nonneg_left (hC v hv) (inv_pos.mpr hv_pos).le
    _ = C / v ^ 3 := by ring

/-- Infinite-speed limit $\lim_{v \to \infty} m v \Delta \mathbf{v} = \mathbf{J}_\infty(L)$
(`Tomography.tex:429`). -/
theorem tendsto_vectorRayIntegral_atTop
    {F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {x_in τ : EuclideanSpace ℝ (Fin 2)} {L m v₀ C₁ C₂ K : ℝ}
    {x : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ → ℝ}
    (hm : m ≠ 0) (hv₀ : 0 < v₀) (hK : 0 ≤ K)
    (hF_lip : ∀ a b, ‖F a - F b‖ ≤ K * ‖a - b‖)
    (hT_nonneg : ∀ v ≥ v₀, 0 ≤ T v)
    (hx_cont : ∀ v ≥ v₀, ContinuousOn (x v) (Set.Icc 0 (T v)))
    (hnewton : ∀ v ≥ v₀, ∀ t ∈ Set.uIcc (0 : ℝ) (T v),
      HasDerivAt (fun s ↦ deriv (x v) s) (m⁻¹ • F (x v t)) t)
    (hx_bd : ∀ v ≥ v₀, ∀ χ ∈ Set.Icc (0 : ℝ) 1,
      ‖x v (T v * χ) - unperturbedChord x_in τ L χ‖ ≤ C₁ / v ^ 2)
    (hT_bd : ∀ v ≥ v₀, |T v - L / v| ≤ C₂ / v ^ 3) :
    Tendsto (fun v : ℝ ↦ vectorRayIntegral m v (deriv (x v) 0) (deriv (x v) (T v)))
      atTop (𝓝 (infVectorRayIntegral F x_in τ L)) := by
  obtain ⟨C, _, hC⟩ := vectorRayIntegral_eq_inf_plus_error hm hv₀ hK hF_lip hT_nonneg
    hx_cont hnewton hx_bd hT_bd
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_atTop.mpr ⟨v₀, fun v hv ↦ hC v hv⟩) ?_
  have hpow : Tendsto (fun v : ℝ ↦ v ^ 2) atTop atTop := tendsto_pow_atTop (by norm_num)
  simpa using tendsto_const_nhds.div_atTop hpow

/-- Non-vacuity witness for `tendsto_vectorRayIntegral_atTop` using the nonzero constant normal
force $\mathbf{F} \equiv \mathbf{n}(0)$ along a unit-disk diameter chord ($L = 2$). -/
theorem exists_newton_infinite_speed_witness :
    ∃ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (x_in τ : EuclideanSpace ℝ (Fin 2)) (L m v₀ C₁ C₂ K : ℝ)
      (x : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ → ℝ),
      m ≠ 0 ∧ 0 < v₀ ∧ 0 < L ∧ 0 ≤ K ∧
        (∀ p, F p ≠ 0) ∧
        infVectorRayIntegral F x_in τ L ≠ 0 ∧
        (∀ a b, ‖F a - F b‖ ≤ K * ‖a - b‖) ∧
        (∀ v ≥ v₀, 0 < T v ∧ x v 0 = x_in ∧ x v (T v) = x_in + L • τ ∧
          ‖deriv (x v) 0‖ = v) ∧
        (∀ v ≥ v₀, ContinuousOn (x v) (Set.Icc 0 (T v))) ∧
        (∀ v ≥ v₀, ∀ t ∈ Set.uIcc (0 : ℝ) (T v),
          HasDerivAt (fun s ↦ deriv (x v) s) (m⁻¹ • F (x v t)) t) ∧
        (∀ v ≥ v₀, ∀ χ ∈ Set.Icc (0 : ℝ) 1,
          ‖x v (T v * χ) - unperturbedChord x_in τ L χ‖ ≤ C₁ / v ^ 2) ∧
        (∀ v ≥ v₀, |T v - L / v| ≤ C₂ / v ^ 3) ∧
        Tendsto (fun v : ℝ ↦ vectorRayIntegral m v (deriv (x v) 0) (deriv (x v) (T v)))
          atTop (𝓝 (infVectorRayIntegral F x_in τ L)) := by
  let u : ℝ → ℝ := fun v ↦ Real.sqrt (1 - 4 / v ^ 4)
  let T : ℝ → ℝ := fun v ↦ (2 / v) * Real.sqrt (2 / (1 + u v))
  let x : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun v t ↦
    chordEntry 0 0 + ((2 / T v) * t) • unitTangent 0 +
      ((1 / 2 : ℝ) * t * (t - T v)) • unitNormal 0
  have hu_bounds : ∀ v ≥ (3 : ℝ), 0 < u v ∧ u v < 1 ∧ (u v) ^ 2 = 1 - 4 / v ^ 4 := by
    intro v hv
    have hv_pos : 0 < v := by linarith
    have hv2 : (9 : ℝ) ≤ v ^ 2 := by nlinarith
    have hv4 : (81 : ℝ) ≤ v ^ 4 := by nlinarith
    have h4_lt : 4 / v ^ 4 < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    have h1_pos : 0 < 1 - 4 / v ^ 4 := sub_pos.mpr h4_lt
    have hu_pos : 0 < u v := Real.sqrt_pos.mpr h1_pos
    have hu_sq : (u v) ^ 2 = 1 - 4 / v ^ 4 := Real.sq_sqrt h1_pos.le
    have h4_pos : 0 < 4 / v ^ 4 := by positivity
    have hu_sq_lt : (u v) ^ 2 < 1 := by linarith
    have hu_lt : u v < 1 := by nlinarith
    exact ⟨hu_pos, hu_lt, hu_sq⟩
  have hT_props : ∀ v ≥ (3 : ℝ),
      0 < T v ∧ (T v) ^ 2 = 8 / (v ^ 2 * (1 + u v)) ∧ (T v) ^ 2 = 2 * v ^ 2 * (1 - u v) := by
    intro v hv
    obtain ⟨hu_pos, _, hu_sq⟩ := hu_bounds v hv
    have hv_pos : 0 < v := by linarith
    have h1u_pos : 0 < 1 + u v := by linarith
    have h2_pos : 0 < 2 / (1 + u v) := by positivity
    have hT_pos : 0 < T v := by
      dsimp only [T]
      positivity
    have hT_sq1 : (T v) ^ 2 = 8 / (v ^ 2 * (1 + u v)) := by
      dsimp only [T]
      rw [mul_pow, div_pow, Real.sq_sqrt h2_pos.le]
      field_simp
      ring
    have hprod : (1 - u v) * (1 + u v) = 4 / v ^ 4 := by
      calc (1 - u v) * (1 + u v) = 1 - (u v) ^ 2 := by ring
        _ = 4 / v ^ 4 := by rw [hu_sq]; ring
    have hT_sq2 : (T v) ^ 2 = 2 * v ^ 2 * (1 - u v) := by
      rw [hT_sq1, div_eq_iff (by positivity)]
      calc (8 : ℝ) = 2 * v ^ 4 * (4 / v ^ 4) := by field_simp; norm_num
        _ = 2 * v ^ 4 * ((1 - u v) * (1 + u v)) := by rw [hprod]
        _ = 2 * v ^ 2 * (1 - u v) * (v ^ 2 * (1 + u v)) := by ring
    exact ⟨hT_pos, hT_sq1, hT_sq2⟩
  have hx_hasDeriv : ∀ v t : ℝ,
      HasDerivAt (x v) ((2 / T v) • unitTangent 0 + (t - T v / 2) • unitNormal 0) t := by
    intro v t
    have h1 : HasDerivAt (fun s : ℝ ↦ (2 / T v) * s) (2 / T v) t := by
      simpa using (hasDerivAt_id' t).const_mul (2 / T v)
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * s * (s - T v)) (t - T v / 2) t := by
      have hd := ((hasDerivAt_id' t).const_mul (1 / 2 : ℝ)).mul
        ((hasDerivAt_id' t).sub_const (T v))
      convert hd using 1
      ring
    exact ((h1.smul_const (unitTangent 0)).const_add (chordEntry 0 0)).add
      (h2.smul_const (unitNormal 0))
  have hx_deriv : ∀ v : ℝ, deriv (x v) =
      fun t ↦ (2 / T v) • unitTangent 0 + (t - T v / 2) • unitNormal 0 :=
    fun v ↦ funext fun t ↦ (hx_hasDeriv v t).deriv
  have hF_ne : unitNormal 0 ≠ 0 := fun h0 ↦ by
    have hn := congrArg norm h0
    rw [norm_unitNormal, norm_zero] at hn
    norm_num at hn
  have hinf_ne : infVectorRayIntegral (fun _ ↦ unitNormal 0) (chordEntry 0 0) (unitTangent 0) 2
      ≠ 0 := by
    rw [infVectorRayIntegral_apply, intervalIntegral.integral_const, sub_zero]
    exact smul_ne_zero two_ne_zero hF_ne
  have hF_lip : ∀ a b : EuclideanSpace ℝ (Fin 2),
      ‖(fun _ ↦ unitNormal 0) a - (fun _ ↦ unitNormal 0) b‖ ≤ (0 : ℝ) * ‖a - b‖ := by
    intro _ _
    simp
  have hx_bd_goal : ∀ v ≥ (3 : ℝ), 0 < T v ∧ x v 0 = chordEntry 0 0 ∧
      x v (T v) = chordEntry 0 0 + (2 : ℝ) • unitTangent 0 ∧ ‖deriv (x v) 0‖ = v := by
    intro v hv
    obtain ⟨hu_pos, _, _⟩ := hu_bounds v hv
    obtain ⟨hT_pos, hT_sq1, hT_sq2⟩ := hT_props v hv
    have hv_pos : 0 < v := by linarith
    have hx0 : x v 0 = chordEntry 0 0 := by
      dsimp only [x]
      simp
    have hxT : x v (T v) = chordEntry 0 0 + (2 : ℝ) • unitTangent 0 := by
      dsimp only [x]
      have hmul : (2 / T v) * T v = 2 := div_mul_cancel₀ 2 hT_pos.ne'
      rw [hmul, sub_self, mul_zero, zero_smul, add_zero]
    have hnorm_sq : ‖deriv (x v) 0‖ ^ 2 = v ^ 2 := by
      rw [hx_deriv v, norm_add_sq_real, inner_smul_left, inner_smul_right,
        inner_unitTangent_unitNormal, norm_smul, norm_smul, norm_unitTangent, norm_unitNormal,
        RCLike.conj_to_real, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
      have hterm1 : (2 / T v) ^ 2 = v ^ 2 * (1 + u v) / 2 := by
        rw [div_pow, hT_sq1]
        field_simp
        ring
      have hterm2 : (0 - T v / 2) ^ 2 = v ^ 2 * (1 - u v) / 2 := by
        have hsq : (0 - T v / 2) ^ 2 = (T v) ^ 2 / 4 := by ring
        rw [hsq, hT_sq2]
        ring
      rw [hterm1, hterm2]
      ring
    have hnorm : ‖deriv (x v) 0‖ = v := by nlinarith [norm_nonneg (deriv (x v) 0)]
    exact ⟨hT_pos, hx0, hxT, hnorm⟩
  have hx_cont : ∀ v ≥ (3 : ℝ), ContinuousOn (x v) (Set.Icc 0 (T v)) := by
    intro v _
    dsimp only [x]
    fun_prop
  have hnewton : ∀ v ≥ (3 : ℝ), ∀ t ∈ Set.uIcc (0 : ℝ) (T v),
      HasDerivAt (fun s ↦ deriv (x v) s) ((1 : ℝ)⁻¹ • unitNormal 0) t := by
    intro v _ t _
    rw [hx_deriv v, inv_one, one_smul]
    simpa using (((hasDerivAt_id' t).sub_const (T v / 2)).smul_const (unitNormal 0)).const_add
      ((2 / T v) • unitTangent 0)
  have hx_traj : ∀ v ≥ (3 : ℝ), ∀ χ ∈ Set.Icc (0 : ℝ) 1,
      ‖x v (T v * χ) - unperturbedChord (chordEntry 0 0) (unitTangent 0) 2 χ‖ ≤ 4 / v ^ 2 := by
    intro v hv χ hχ
    obtain ⟨hu_pos, _, _⟩ := hu_bounds v hv
    obtain ⟨hT_pos, hT_sq1, _⟩ := hT_props v hv
    have hv_pos : 0 < v := by linarith
    have hT_ne : T v ≠ 0 := hT_pos.ne'
    have hdiff : x v (T v * χ) - unperturbedChord (chordEntry 0 0) (unitTangent 0) 2 χ =
        ((1 / 2 : ℝ) * (T v) ^ 2 * χ * (χ - 1)) • unitNormal 0 := by
      dsimp only [x]
      rw [unperturbedChord_apply]
      have h1 : (2 / T v) * (T v * χ) = 2 * χ := by field_simp
      have h2 : (1 / 2 : ℝ) * (T v * χ) * (T v * χ - T v) =
          (1 / 2 : ℝ) * (T v) ^ 2 * χ * (χ - 1) := by ring
      rw [h1, h2]
      module
    rw [hdiff, norm_smul, norm_unitNormal, mul_one, Real.norm_eq_abs]
    have hchi0 : 0 ≤ χ * (1 - χ) := by nlinarith [hχ.1, hχ.2]
    have hchi1 : χ * (1 - χ) ≤ 1 := by nlinarith [hχ.1, hχ.2]
    have habs : |(1 / 2 : ℝ) * (T v) ^ 2 * χ * (χ - 1)| =
        (1 / 2 : ℝ) * (T v) ^ 2 * (χ * (1 - χ)) := by
      rw [show (1 / 2 : ℝ) * (T v) ^ 2 * χ * (χ - 1) =
        -((1 / 2 : ℝ) * (T v) ^ 2 * (χ * (1 - χ))) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
    have hT_le : (T v) ^ 2 ≤ 8 / v ^ 2 := by
      rw [hT_sq1]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    rw [habs]
    calc (1 / 2 : ℝ) * (T v) ^ 2 * (χ * (1 - χ))
        ≤ (1 / 2 : ℝ) * (8 / v ^ 2) * 1 :=
          mul_le_mul (by linarith) hchi1 hchi0 (by positivity)
      _ = 4 / v ^ 2 := by ring
  have hT_bd : ∀ v ≥ (3 : ℝ), |T v - 2 / v| ≤ 4 / v ^ 3 := by
    intro v hv
    obtain ⟨hu_pos, hu_lt, hu_sq⟩ := hu_bounds v hv
    have hv_pos : 0 < v := by linarith
    have hy_gt : 1 < 2 / (1 + u v) := by
      rw [one_lt_div (by linarith)]
      linarith
    have hy_nonneg : 0 ≤ 2 / (1 + u v) := by positivity
    have hsqrt_pos : 0 < Real.sqrt (2 / (1 + u v)) := Real.sqrt_pos.mpr (by linarith)
    have hsqrt_gt : 1 < Real.sqrt (2 / (1 + u v)) := by
      nlinarith [Real.sq_sqrt hy_nonneg]
    have hsqrt_le : Real.sqrt (2 / (1 + u v)) - 1 ≤ (2 / (1 + u v) - 1) / 2 := by
      nlinarith [Real.sq_sqrt hy_nonneg, sq_nonneg (Real.sqrt (2 / (1 + u v)) - 1)]
    have hy_sub : (2 / (1 + u v) - 1) / 2 = 2 / (v ^ 4 * (1 + u v) ^ 2) := by
      have h1mu : (1 - u v) * (1 + u v) = 4 / v ^ 4 := by
        calc (1 - u v) * (1 + u v) = 1 - (u v) ^ 2 := by ring
          _ = 4 / v ^ 4 := by rw [hu_sq]; ring
      have h1u_ne : 1 + u v ≠ 0 := by linarith
      have hv_ne : v ≠ 0 := hv_pos.ne'
      calc (2 / (1 + u v) - 1) / 2
          = (1 - u v) / (2 * (1 + u v)) := by field_simp; ring
        _ = ((1 - u v) * (1 + u v)) / (2 * (1 + u v) ^ 2) := by field_simp
        _ = (4 / v ^ 4) / (2 * (1 + u v) ^ 2) := by rw [h1mu]
        _ = 2 / (v ^ 4 * (1 + u v) ^ 2) := by field_simp; ring
    have hden_le : v ^ 4 ≤ v ^ 4 * (1 + u v) ^ 2 := by
      have h1u_sq : 1 ≤ (1 + u v) ^ 2 := by nlinarith
      nlinarith [pow_pos hv_pos 4]
    have hsub_le : (2 / (1 + u v) - 1) / 2 ≤ 2 / v ^ 4 := by
      rw [hy_sub]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le
    have hT_sub_eq : T v - 2 / v = (2 / v) * (Real.sqrt (2 / (1 + u v)) - 1) := by
      dsimp only [T]
      ring
    have hT_sub_nonneg : 0 ≤ T v - 2 / v := by
      rw [hT_sub_eq]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr hsqrt_gt.le)
    rw [abs_of_nonneg hT_sub_nonneg, hT_sub_eq]
    have hv3_le : v ^ 3 ≤ v ^ 5 := by
      have hv1 : 1 ≤ v := by linarith
      have hv2 : 1 ≤ v ^ 2 := by nlinarith
      nlinarith [pow_pos hv_pos 3]
    calc (2 / v) * (Real.sqrt (2 / (1 + u v)) - 1)
        ≤ (2 / v) * (2 / v ^ 4) :=
          mul_le_mul_of_nonneg_left (hsqrt_le.trans hsub_le) (by positivity)
      _ = 4 / v ^ 5 := by ring
      _ ≤ 4 / v ^ 3 := div_le_div_of_nonneg_left (by norm_num) (by positivity) hv3_le
  have htend : Tendsto (fun v : ℝ ↦ vectorRayIntegral 1 v (deriv (x v) 0) (deriv (x v) (T v)))
      atTop (𝓝 (infVectorRayIntegral (fun _ ↦ unitNormal 0) (chordEntry 0 0) (unitTangent 0) 2)) :=
    tendsto_vectorRayIntegral_atTop one_ne_zero (by norm_num) le_rfl hF_lip
      (fun v hv ↦ (hx_bd_goal v hv).1.le) hx_cont hnewton hx_traj hT_bd
  exact ⟨fun _ ↦ unitNormal 0, chordEntry 0 0, unitTangent 0, 2, 1, 3, 4, 4, 0, x, T,
    one_ne_zero, by norm_num, by norm_num, le_rfl, fun _ ↦ hF_ne, hinf_ne, hF_lip,
    hx_bd_goal, hx_cont, hnewton, hx_traj, hT_bd, htend⟩

end NewtonAndInfiniteSpeedLimit

end Papers.arxiv_2608_13105
