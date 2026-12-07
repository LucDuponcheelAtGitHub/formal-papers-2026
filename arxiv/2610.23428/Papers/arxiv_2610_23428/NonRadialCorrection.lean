module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mirza Karamehmedović, Faouzi Triki,
   "Accelerated Born series for high-frequency strong scattering by weakly non-radial media",
   arXiv:2610.23428, https://arxiv.org/abs/2610.23428. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_23428.SpectralPerturbation

import PaperLib.Analysis.Fourier.HankelTransform
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.L2Space

/-!
# Vanishing of First-Order Non-Radial Spectral Corrections on Radial Modes

This module proves that for a weakly non-radial medium $q(x) = q_{\mathrm{rad}}(\|x\|) + \eta Q(x)$
($\eta \ne 0$) on $B_R(0) \subset \mathbb{R}^d$ ($d \in \{2, 3\}$), the angular mean of the
perturbation $Q$ vanishes on almost every sphere of radius $r \in (0, R)$, and consequently the
first-order non-radial spectral correction $\mu$ in Eq. (15) vanishes identically on
every purely radial eigenmode $\varphi(x) = \varphi_{\mathrm{rad}}(\|x\|)$, proved in Lean with
standard axioms.

## Main declarations

- **Two-dimensional zero-mean angular perturbation and radial-mode vanishing**:
  `radialPart2D_perturbation_eq_zero`, `ae_radialPart2D_perturbation_eq_zero`,
  `integral_perturbation_mul_radial_sq_2D_eq_zero`,
  `firstOrder_spectral_correction_2D_eq_zero_of_radial`.
- **Three-dimensional zero-mean angular perturbation and radial-mode vanishing**:
  `radialPart3D_perturbation_eq_zero`, `ae_radialPart3D_perturbation_eq_zero`,
  `integral_perturbation_mul_radial_sq_3D_eq_zero`,
  `firstOrder_spectral_correction_3D_eq_zero_of_radial`.

## Source correspondence

- `main.tex` (Section 1, lines 63–70, and Section 2.2 ("Spectral correction"), Eq. (15),
  lines 354–375): zero-mean angular
  perturbation property of $Q = (q - q_{\mathrm{rad}})/\eta$ and resulting vanishing of $\mu$ on
  radial eigenmodes in $d = 2, 3$.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Real Topology

namespace Papers.arxiv_2610_23428

/-! ### Section 1: Two-Dimensional Zero-Mean Perturbation and Radial-Mode Vanishing -/

/-- Zero-mean angular perturbation property in $d = 2$: for a weakly non-radial medium
$q = q_{\mathrm{rad}}(\|x\|) + \eta Q$ with $\eta \ne 0$, the angular average `radialPart2D Q r`
vanishes on every circle of radius $r \in (0, R)$ where $Q(r\cos\theta, r\sin\theta)$ is
interval-integrable. -/
theorem radialPart2D_perturbation_eq_zero {R η : ℝ} {q Q : EuclideanSpace ℝ (Fin 2) → ℝ}
    {qRad : ℝ → ℝ} (hmed : IsWeaklyNonRadialMedium2D R q qRad η Q) (hη : η ≠ 0)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 R)
    (hQ_int : IntervalIntegrable (fun θ ↦ Q (polarPoint r θ)) volume 0 (2 * Real.pi)) :
    radialPart2D Q r = 0 := by
  rw [isWeaklyNonRadialMedium2D_def] at hmed
  obtain ⟨_, _, _, _, _, _, hqRad, hdecomp, _⟩ := hmed
  have h1 : IntervalIntegrable (fun θ ↦ qRad ‖polarPoint r θ‖) volume 0 (2 * Real.pi) :=
    (intervalIntegrable_const (c := qRad r)).congr fun θ _ ↦ by
      rw [norm_polarPoint_of_nonneg hr.1.le]
  have hq_eq : radialPart2D q r = qRad r + η * radialPart2D Q r := by
    have hcongr : radialPart2D q r = radialPart2D (fun x ↦ qRad ‖x‖ + η * Q x) r := by
      rw [radialPart2D_def, radialPart2D_def]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ ↦ hdecomp (polarPoint r θ) ?_
      rw [mem_domainBall_iff, norm_polarPoint_of_nonneg hr.1.le]; exact hr.2
    rw [hcongr, radialPart2D_def,
      intervalIntegral.integral_add h1 (hQ_int.const_mul η),
      intervalIntegral.integral_const_mul, mul_add]
    have hrad_id : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), qRad ‖polarPoint r θ‖ =
        qRad r := by
      rw [← radialPart2D_def (fun x ↦ qRad ‖x‖), radialPart2D_radial qRad hr.1.le]
    rw [hrad_id, radialPart2D_def]; ring
  have hqRad_r : qRad r = radialPart2D q r := hqRad r ⟨hr.1.le, hr.2.le⟩
  exact (mul_eq_zero.mp (by linarith : η * radialPart2D Q r = 0)).resolve_left hη

private theorem polarPoint_eq_polarVec2D' (r θ : ℝ) :
    polarPoint r θ = MeasureTheory.polarVec2D r θ := by
  ext i; fin_cases i <;> simp

private theorem intervalIntegrable_zero_two_pi_of_Ioo_neg_pi_pi {g : ℝ → ℝ}
    (hper : Function.Periodic g (2 * Real.pi))
    (hg : IntegrableOn g (Set.Ioo (-Real.pi) Real.pi) volume) :
    IntervalIntegrable g volume 0 (2 * Real.pi) := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.two_pi_pos.le]
  have h1 : IntegrableOn g (Set.Ioo 0 Real.pi) volume :=
    hg.mono_set (Set.Ioo_subset_Ioo (by linarith [Real.pi_pos]) (le_refl _))
  have h2 : IntegrableOn g (Set.Ioo Real.pi (2 * Real.pi)) volume := by
    have hsub : IntegrableOn g (Set.Ioo (-Real.pi) 0) volume :=
      hg.mono_set (Set.Ioo_subset_Ioo (le_refl _) Real.pi_pos.le)
    have hmp := measurePreserving_add_right volume (-2 * Real.pi)
    have hpre : (fun x : ℝ ↦ x + -2 * Real.pi) ⁻¹' Set.Ioo (-Real.pi) 0 =
        Set.Ioo Real.pi (2 * Real.pi) := by
      ext θ; simp only [Set.mem_preimage, Set.mem_Ioo]; constructor <;> intro h <;> constructor <;>
        linarith
    have hcomp := (hmp.integrableOn_comp_preimage
      (MeasurableEquiv.addRight (-2 * Real.pi)).measurableEmbedding (s := Set.Ioo (-Real.pi) 0)
      (f := g)).mpr hsub
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun θ _ ↦ ?_) measurableSet_Ioo
    dsimp only [Function.comp_def]
    rw [show θ + -2 * Real.pi = θ - 2 * Real.pi by ring, ← hper (θ - 2 * Real.pi),
      sub_add_cancel]
  have hunion : Set.Ioo 0 (2 * Real.pi) =
      Set.Ioo 0 Real.pi ∪ ({Real.pi} ∪ Set.Ioo Real.pi (2 * Real.pi)) := by
    ext θ; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨h0, h2pi⟩
      rcases lt_trichotomy θ Real.pi with hlt | rfl | hgt
      · exact Or.inl ⟨h0, hlt⟩
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨hgt, h2pi⟩)
    · rintro (⟨h0, hlt⟩ | rfl | ⟨hgt, h2pi⟩) <;> constructor <;> linarith [Real.pi_pos]
  have hpi_null : IntegrableOn g {Real.pi} volume :=
    (integrableOn_empty : IntegrableOn g ∅ volume).congr_set_ae
      (ae_eq_empty.mpr (measure_singleton Real.pi))
  rw [hunion]
  exact h1.union (hpi_null.union h2)

/-- Almost-everywhere zero-mean angular perturbation property in $d = 2$: for any weakly
non-radial medium $q = q_{\mathrm{rad}}(\|x\|) + \eta Q$ with $\eta \ne 0$,
`radialPart2D Q r = 0` for Lebesgue-almost every $r \in (0, R)$. -/
theorem ae_radialPart2D_perturbation_eq_zero {R η : ℝ} {q Q : EuclideanSpace ℝ (Fin 2) → ℝ}
    {qRad : ℝ → ℝ} (hmed : IsWeaklyNonRadialMedium2D R q qRad η Q) (hη : η ≠ 0) :
    ∀ᵐ r ∂volume.restrict (Set.Ioo 0 R), radialPart2D Q r = 0 := by
  have hmed' := hmed
  rw [isWeaklyNonRadialMedium2D_def] at hmed'
  obtain ⟨_, _, hQ_top, _, _, _, _, _, _⟩ := hmed'
  have hQ_int_ball : IntegrableOn Q (domainBall 2 R) volume := by
    rw [IntegrableOn, ← measureBall_def]
    exact hQ_top.integrable le_top
  have hQ_ind : Integrable ((domainBall 2 R).indicator Q) volume :=
    hQ_int_ball.integrable_indicator (measurableSet_domainBall 2 R)
  rw [MeasureTheory.integrable_polar_euclideanFinTwo_iff] at hQ_ind
  have hsub_on : IntegrableOn
      (fun p : ℝ × ℝ ↦ p.1 • (domainBall 2 R).indicator Q (MeasureTheory.polarVec2D p.1 p.2))
      (Set.Ioo 0 R ×ˢ Set.Ioo (-Real.pi) Real.pi) volume :=
    hQ_ind.mono_set (Set.prod_mono Set.Ioo_subset_Ioi_self Subset.rfl)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hsub_on
  have hsub : Integrable (fun p : ℝ × ℝ ↦ p.1 * Q (polarPoint p.1 p.2))
      ((volume.restrict (Set.Ioo 0 R)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    refine hsub_on.congr ?_
    have hmem_prod : ∀ᵐ p ∂((volume.restrict (Set.Ioo 0 R)).prod
        (volume.restrict (Set.Ioo (-Real.pi) Real.pi))),
        p.1 ∈ Set.Ioo 0 R :=
      Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioo) |>.mpr
        ((ae_restrict_mem measurableSet_Ioo : ∀ᵐ r ∂volume.restrict (Set.Ioo 0 R),
            r ∈ Set.Ioo 0 R).mono fun r hr ↦ Filter.Eventually.of_forall fun _ ↦ hr)
    filter_upwards [hmem_prod] with p hp
    have hmem : MeasureTheory.polarVec2D p.1 p.2 ∈ domainBall 2 R := by
      rw [mem_domainBall_iff, MeasureTheory.norm_polarVec2D_of_nonneg hp.1.le]
      exact hp.2
    simp only [Set.indicator_of_mem hmem, smul_eq_mul, polarPoint_eq_polarVec2D']
  have hmem_r : ∀ᵐ r ∂volume.restrict (Set.Ioo 0 R), r ∈ Set.Ioo 0 R :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem_r, hsub.prod_right_ae] with r hr hr_int
  have hQ_neg_pi : IntegrableOn (fun θ ↦ Q (polarPoint r θ))
      (Set.Ioo (-Real.pi) Real.pi) volume := by
    rw [IntegrableOn]
    refine (hr_int.const_mul r⁻¹).congr ?_
    refine Filter.Eventually.of_forall fun θ ↦ ?_
    dsimp only; rw [inv_mul_cancel_left₀ hr.1.ne']
  have hper : Function.Periodic (fun θ ↦ Q (polarPoint r θ)) (2 * Real.pi) := fun θ ↦ by
    dsimp only
    congr 1
    rw [polarPoint_def, polarPoint_def]
    ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]
  exact radialPart2D_perturbation_eq_zero hmed hη hr
    (intervalIntegrable_zero_two_pi_of_Ioo_neg_pi_pi hper hQ_neg_pi)

/-- Vanishing of the pairing $\int_{B_R} Q(x) \varphi(x)^2\,dx$ for any radial mode
$\varphi(x) = \varphi_{\mathrm{rad}}(\|x\|)$ when `radialPart2D Q r = 0` for almost every
$r \in (0, R)$. -/
theorem integral_perturbation_mul_radial_sq_2D_eq_zero {R : ℝ} (_hR : 0 < R)
    {Q : EuclideanSpace ℝ (Fin 2) → ℝ} (hQ : MemLp (fun x ↦ (Q x : ℂ)) ⊤ (measureBall 2 R))
    (hQ_mean : ∀ᵐ r ∂volume.restrict (Set.Ioo 0 R), radialPart2D Q r = 0)
    {φ : Lp ℂ 2 (measureBall 2 R)} {φRad : ℝ → ℂ}
    (hφ_rad : ∀ᵐ x ∂measureBall 2 R, φ x = φRad ‖x‖) :
    ∫ x, (Q x : ℂ) * φ x ^ 2 ∂measureBall 2 R = 0 := by
  have hcongr : (∫ x, (Q x : ℂ) * φ x ^ 2 ∂measureBall 2 R) =
      ∫ x, (Q x : ℂ) * (φRad ‖x‖) ^ 2 ∂measureBall 2 R :=
    integral_congr_ae (hφ_rad.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hcongr]
  have hint_ball : IntegrableOn (fun x ↦ (Q x : ℂ) * (φRad ‖x‖) ^ 2) (domainBall 2 R) volume := by
    rw [IntegrableOn, ← measureBall_def]
    refine ((Lp.memLp (mulBoundedCLM (measureBall 2 R) (fun x ↦ (Q x : ℂ)) hQ φ)).integrable_mul
      (Lp.memLp φ)).congr ?_
    filter_upwards [coeFn_mulBoundedCLM (measureBall 2 R) hQ φ, hφ_rad] with x hx1 hx2
    rw [Pi.mul_apply, hx1, hx2]; ring
  rw [measureBall_def, ← integral_indicator (measurableSet_domainBall 2 R)]
  have hint_vol : Integrable ((domainBall 2 R).indicator
      (fun x ↦ (Q x : ℂ) * (φRad ‖x‖) ^ 2)) volume :=
    hint_ball.integrable_indicator (measurableSet_domainBall 2 R)
  rw [MeasureTheory.integral_eq_polar_euclideanFinTwo_zero_two_pi hint_vol]
  have hIoc : (∫ r in Set.Ioi (0 : ℝ),
      r • ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (domainBall 2 R).indicator (fun x ↦ (Q x : ℂ) * (φRad ‖x‖) ^ 2)
          (MeasureTheory.polarVec2D r θ)) =
      ∫ r in Set.Ioc (0 : ℝ) R,
        r • ∫ θ in (0 : ℝ)..(2 * Real.pi),
          (domainBall 2 R).indicator (fun x ↦ (Q x : ℂ) * (φRad ‖x‖) ^ 2)
            (MeasureTheory.polarVec2D r θ) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    by_cases hr0 : 0 < r
    · by_cases hrR : r ≤ R
      · simp [Set.mem_Ioi.mpr hr0, Set.mem_Ioc.mpr ⟨hr0, hrR⟩]
      · have hnot : r ∉ Set.Ioc (0 : ℝ) R := fun h ↦ hrR h.2
        have hzero : (∫ θ in (0 : ℝ)..(2 * Real.pi),
            (domainBall 2 R).indicator (fun x ↦ (Q x : ℂ) * (φRad ‖x‖) ^ 2)
              (MeasureTheory.polarVec2D r θ)) = 0 := by
          have hfn : ∀ θ, (domainBall 2 R).indicator (fun x ↦ (Q x : ℂ) * (φRad ‖x‖) ^ 2)
              (MeasureTheory.polarVec2D r θ) = 0 := fun θ ↦ by
            refine Set.indicator_of_notMem ?_ _
            rw [mem_domainBall_iff, MeasureTheory.norm_polarVec2D_of_nonneg hr0.le]
            exact fun hlt ↦ hrR hlt.le
          simp [hfn]
        have hzero' : r • ∫ θ in (0 : ℝ)..(2 * Real.pi),
            (domainBall 2 R).indicator (fun x ↦ (Q x : ℂ) * (φRad ‖x‖) ^ 2)
              (MeasureTheory.polarVec2D r θ) = 0 := by rw [hzero, smul_zero]
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr0), Set.indicator_of_notMem hnot, hzero']
    · simp [hr0]
  rw [hIoc, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_eq_zero_of_ae_eq_zero ((ae_restrict_iff' measurableSet_Ioo).mp ?_)
  have hmem_r : ∀ᵐ r ∂volume.restrict (Set.Ioo 0 R), r ∈ Set.Ioo 0 R :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem_r, hQ_mean] with r hr hmean
  have hinner : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      (domainBall 2 R).indicator (fun x ↦ (Q x : ℂ) * (φRad ‖x‖) ^ 2)
        (MeasureTheory.polarVec2D r θ)) =
      (φRad r) ^ 2 * Complex.ofReal (2 * Real.pi * radialPart2D Q r) := by
    have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        (domainBall 2 R).indicator (fun x ↦ (Q x : ℂ) * (φRad ‖x‖) ^ 2)
          (MeasureTheory.polarVec2D r θ)) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (φRad r) ^ 2 * (Q (polarPoint r θ) : ℂ) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hmem : MeasureTheory.polarVec2D r θ ∈ domainBall 2 R := by
        rw [mem_domainBall_iff, MeasureTheory.norm_polarVec2D_of_nonneg hr.1.le]; exact hr.2
      rw [Set.indicator_of_mem hmem, MeasureTheory.norm_polarVec2D_of_nonneg hr.1.le,
        polarPoint_eq_polarVec2D']; ring
    rw [h1, intervalIntegral.integral_const_mul, radialPart2D_def, intervalIntegral.integral_ofReal]
    push_cast
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [hpi]
  rw [hinner, hmean]; simp

/-- Vanishing of the first-order spectral correction Eq. (15) on radial modes in
$d = 2$ for a weakly non-radial medium $q = q_{\mathrm{rad}}(\|x\|) + \eta Q$ with $\eta \ne 0$:
since $Q$ has zero angular mean on almost every circle, $\mu = 0$ whenever $\varphi$ is radial
and $\int_{B_R} q_{\mathrm{rad}}(\|x\|)\varphi(x)^2\,dx \ne 0$. -/
theorem firstOrder_spectral_correction_2D_eq_zero_of_radial {k R η : ℝ} (hk : 0 < k) (hR : 0 < R)
    {q Q : EuclideanSpace ℝ (Fin 2) → ℝ} {qRad : ℝ → ℝ}
    (hmed : IsWeaklyNonRadialMedium2D R q qRad η Q) (hη : η ≠ 0)
    {hqRad : MemLp (fun x : EuclideanSpace ℝ (Fin 2) ↦ (qRad ‖x‖ : ℂ)) ⊤ (measureBall 2 R)}
    {hQ : MemLp (fun x ↦ (Q x : ℂ)) ⊤ (measureBall 2 R)}
    {lam μ : ℂ} {φ ψ : Lp ℂ 2 (measureBall 2 R)} {φRad : ℝ → ℂ}
    (hφ : ((k : ℂ) ^ 2 • volumePotential2D k R hk hR (fun x ↦ (qRad ‖x‖ : ℂ)) hqRad) φ =
      lam • φ)
    (hφ_rad : ∀ᵐ x ∂measureBall 2 R, φ x = φRad ‖x‖)
    (habc : SatisfiesFirstOrderPerturbation2D k R hk hR qRad hqRad Q hQ lam μ φ ψ)
    (hden : (∫ x, (qRad ‖x‖ : ℂ) * φ x ^ 2 ∂measureBall 2 R) ≠ 0) :
    μ = 0 := by
  rw [firstOrder_spectral_correction_2D hk hR hφ habc hden,
    integral_perturbation_mul_radial_sq_2D_eq_zero hR hQ
      (ae_radialPart2D_perturbation_eq_zero hmed hη) hφ_rad,
    zero_div, mul_zero]

/-! ### Section 2: Three-Dimensional Spherical Coordinates and Radial-Mode Vanishing -/

private def equivProd3D : EuclideanSpace ℝ (Fin 3) ≃ᵐ (ℝ × ℝ) × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    (TauCeti.finThreeArrow.trans (MeasurableEquiv.prodAssoc).symm)

private theorem volume_preserving_equivProd3D : MeasurePreserving equivProd3D volume volume := by
  have hpa : MeasurePreserving (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ ℝ × ℝ × ℝ).symm
      volume volume := by
    have h := (MeasureTheory.measurePreserving_prodAssoc
      (volume : Measure ℝ) (volume : Measure ℝ) (volume : Measure ℝ)).symm
    rwa [← Measure.volume_eq_prod, ← Measure.volume_eq_prod] at h
  exact (hpa.comp (TauCeti.measurePreserving_finThreeArrow (volume : Measure ℝ))).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3))

private theorem equivProd3D_symm_apply (x₀ x₁ z : ℝ) :
    equivProd3D.symm ((x₀, x₁), z) = WithLp.toLp 2 ![x₀, x₁, z] := by
  ext i; fin_cases i <;>
    simp [equivProd3D, TauCeti.finThreeArrow_symm_apply, MeasurableEquiv.prodAssoc]

private theorem continuous_toLp3_triple {α : Type*} [TopologicalSpace α]
    {f₀ f₁ f₂ : α → ℝ} (hf₀ : Continuous f₀) (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) :
    Continuous (fun x ↦ WithLp.toLp 2 ![f₀ x, f₁ x, f₂ x]) := by
  have hpi : Continuous (fun x ↦ ![f₀ x, f₁ x, f₂ x]) :=
    continuous_pi fun i ↦ by fin_cases i <;> simp [hf₀, hf₁, hf₂]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp hpi

private theorem measurable_toLp3_triple {α : Type*} [MeasurableSpace α]
    {f₀ f₁ f₂ : α → ℝ} (hf₀ : Measurable f₀) (hf₁ : Measurable f₁) (hf₂ : Measurable f₂) :
    Measurable (fun x ↦ WithLp.toLp 2 ![f₀ x, f₁ x, f₂ x]) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦ by fin_cases i <;> simp [hf₀, hf₁, hf₂])

private theorem continuous_sphericalPoint_triple :
    Continuous (fun p : ℝ × (ℝ × ℝ) ↦ sphericalPoint p.1 p.2.1 p.2.2) := by
  rw [show (fun p : ℝ × (ℝ × ℝ) ↦ sphericalPoint p.1 p.2.1 p.2.2) =
      fun p : ℝ × (ℝ × ℝ) ↦ WithLp.toLp 2
        ![p.1 * Real.sin p.2.1 * Real.cos p.2.2,
          p.1 * Real.sin p.2.1 * Real.sin p.2.2, p.1 * Real.cos p.2.1] from
    funext fun p ↦ sphericalPoint_def p.1 p.2.1 p.2.2]
  exact continuous_toLp3_triple (by fun_prop) (by fun_prop) (by fun_prop)

private theorem periodic_sphericalPoint_right (r θ : ℝ) :
    Function.Periodic (sphericalPoint r θ) (2 * Real.pi) := by
  intro φ
  rw [sphericalPoint_def, sphericalPoint_def]
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem lintegral_eq_spherical_euclideanFinThree {f : EuclideanSpace ℝ (Fin 3) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 3), f x =
      ∫⁻ r in Set.Ioi (0 : ℝ),
        ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
          ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi,
            ENNReal.ofReal (r ^ 2 * Real.sin θ) * f (sphericalPoint r θ φ) := by
  let g : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun p ↦ f (equivProd3D.symm p)
  have hg : Measurable g := hf.comp equivProd3D.symm.measurable
  have h1 : (∫⁻ x : EuclideanSpace ℝ (Fin 3), f x) = ∫⁻ q : ℝ × ℝ, ∫⁻ z : ℝ, g (q, z) := by
    rw [← volume_preserving_equivProd3D.symm.lintegral_comp_emb
        equivProd3D.symm.measurableEmbedding,
      Measure.volume_eq_prod, lintegral_prod _ hg.aemeasurable]
  rw [h1, ← lintegral_comp_polarCoord_symm (fun q : ℝ × ℝ ↦ ∫⁻ z : ℝ, g (q, z)),
    polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hm1 : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ ENNReal.ofReal p.1.1 *
      f (WithLp.toLp 2 ![p.1.1 * Real.cos p.1.2, p.1.1 * Real.sin p.1.2, p.2])) :=
    (ENNReal.measurable_ofReal.comp measurable_fst.fst).mul (hf.comp
      (measurable_toLp3_triple (by fun_prop) (by fun_prop) measurable_snd))
  have hstep1 : (∫⁻ p : ℝ × ℝ,
      (ENNReal.ofReal p.1 • ∫⁻ z : ℝ, g (polarCoord.symm p, z))
      ∂(volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi, ∫⁻ z : ℝ,
        ENNReal.ofReal r * f (WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ, z]) := by
    have hm_outer : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 *
        ∫⁻ z : ℝ, g (polarCoord.symm p, z)) :=
      (ENNReal.measurable_ofReal.comp measurable_fst).mul
        (hg.comp ((continuous_polarCoord_symm.measurable.comp measurable_fst).prodMk
          measurable_snd)).lintegral_prod_right'
    simp_rw [smul_eq_mul]
    rw [lintegral_prod _ hm_outer.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
    refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ ?_
    dsimp only
    rw [← lintegral_const_mul' (ENNReal.ofReal r) _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun z ↦ ?_
    dsimp only [g]; rw [polarCoord_symm_apply, equivProd3D_symm_apply]
  rw [hstep1, lintegral_lintegral_swap
    (f := fun r φ : ℝ ↦
      ∫⁻ z : ℝ, ENNReal.ofReal r * f (WithLp.toLp 2 ![r * Real.cos φ, r * Real.sin φ, z]))
    hm1.lintegral_prod_right'.aemeasurable]
  have hswap1 : ∀ φ : ℝ,
      (∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ z : ℝ,
        ENNReal.ofReal ρ * f (WithLp.toLp 2 ![ρ * Real.cos φ, ρ * Real.sin φ, z])) =
      ∫⁻ z : ℝ, ∫⁻ ρ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ρ * f (WithLp.toLp 2 ![ρ * Real.cos φ, ρ * Real.sin φ, z]) := fun φ ↦
    lintegral_lintegral_swap
      (f := fun (ρ z : ℝ) ↦
        ENNReal.ofReal ρ * f (WithLp.toLp 2 ![ρ * Real.cos φ, ρ * Real.sin φ, z]))
      ((ENNReal.measurable_ofReal.comp measurable_fst).mul (hf.comp
        (measurable_toLp3_triple (by fun_prop) (by fun_prop) measurable_snd))).aemeasurable
  simp_rw [hswap1]
  have hinner_φ : ∀ φ : ℝ,
      (∫⁻ z : ℝ, ∫⁻ ρ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ρ * f (WithLp.toLp 2 ![ρ * Real.cos φ, ρ * Real.sin φ, z])) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (r ^ 2 * Real.sin θ) * f (sphericalPoint r θ φ) := by
    intro φ
    let hφ_fn : ℝ × ℝ → ℝ≥0∞ := (Set.univ ×ˢ Set.Ioi (0 : ℝ)).indicator
      (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.2 *
        f (WithLp.toLp 2 ![p.2 * Real.cos φ, p.2 * Real.sin φ, p.1]))
    have hmφ : Measurable hφ_fn :=
      ((ENNReal.measurable_ofReal.comp measurable_snd).mul (hf.comp
        (measurable_toLp3_triple (by fun_prop) (by fun_prop) measurable_fst))).indicator
        (MeasurableSet.univ.prod measurableSet_Ioi)
    have hprod_eq : (∫⁻ z : ℝ, ∫⁻ ρ in Set.Ioi (0 : ℝ),
        ENNReal.ofReal ρ * f (WithLp.toLp 2 ![ρ * Real.cos φ, ρ * Real.sin φ, z])) =
        ∫⁻ p : ℝ × ℝ, hφ_fn p := by
      rw [Measure.volume_eq_prod, lintegral_prod _ hmφ.aemeasurable]
      refine lintegral_congr fun z ↦ ?_
      rw [← lintegral_indicator measurableSet_Ioi]
      refine lintegral_congr fun ρ ↦ ?_
      by_cases hρ : ρ ∈ Set.Ioi (0 : ℝ) <;> simp [hφ_fn, hρ]
    rw [hprod_eq, ← lintegral_comp_polarCoord_symm hφ_fn, polarCoord_target,
      Measure.volume_eq_prod, ← Measure.prod_restrict]
    simp_rw [smul_eq_mul]
    have hre0 : (∫⁻ p : ℝ × ℝ, ENNReal.ofReal p.1 * hφ_fn (polarCoord.symm p)
        ∂(volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) =
        ∫⁻ p : ℝ × ℝ, ENNReal.ofReal p.1 * hφ_fn (polarCoord.symm (p.1, p.2))
          ∂(volume.restrict (Set.Ioi 0)).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi)) := rfl
    have hm_pol0 : Measurable (fun p : ℝ × ℝ ↦
        ENNReal.ofReal p.1 * hφ_fn (polarCoord.symm (p.1, p.2))) :=
      (ENNReal.measurable_ofReal.comp measurable_fst).mul
        (hmφ.comp continuous_polarCoord_symm.measurable)
    rw [hre0, lintegral_prod _ hm_pol0.aemeasurable]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    dsimp only
    have hsplit_Ioo : Set.Ioo (-Real.pi) Real.pi =
        Set.Ioo (-Real.pi) 0 ∪ ({0} ∪ Set.Ioo 0 Real.pi) := by
      ext θ; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1', h2'⟩
        rcases lt_trichotomy θ 0 with hlt | rfl | hgt
        · exact Or.inl ⟨h1', hlt⟩
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hgt, h2'⟩)
      · rintro (⟨h1', h2'⟩ | rfl | ⟨h1', h2'⟩) <;> constructor <;> linarith [Real.pi_pos]
    have hdisj1 : Disjoint (Set.Ioo (-Real.pi) 0) ({0} ∪ Set.Ioo 0 Real.pi) :=
      Set.disjoint_left.mpr fun θ h1' h2' ↦ by
        simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff] at h1' h2'
        rcases h2' with rfl | h2'
        · exact lt_irrefl _ h1'.2
        · linarith [h1'.2, h2'.1]
    have hdisj2 : Disjoint ({0} : Set ℝ) (Set.Ioo 0 Real.pi) :=
      Set.disjoint_singleton_left.mpr fun h ↦ lt_irrefl _ h.1
    rw [hsplit_Ioo,
      Measure.restrict_union hdisj1 ((measurableSet_singleton 0).union measurableSet_Ioo),
      lintegral_add_measure, Measure.restrict_union hdisj2 measurableSet_Ioo,
      lintegral_add_measure, setLIntegral_measure_zero _ _ (measure_singleton 0), zero_add]
    have hneg_zero : (∫⁻ θ in Set.Ioo (-Real.pi) 0,
        ENNReal.ofReal r * hφ_fn (polarCoord.symm (r, θ))) = 0 := by
      refine setLIntegral_eq_zero measurableSet_Ioo fun θ hθ ↦ ?_
      have hsin_neg : Real.sin θ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hθ.2 hθ.1
      have hnot : polarCoord.symm (r, θ) ∉ Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
        simp only [polarCoord_symm_apply, Set.mem_prod, Set.mem_univ, Set.mem_Ioi, true_and, not_lt]
        exact mul_nonpos_of_nonneg_of_nonpos hr.out.le hsin_neg.le
      dsimp only [hφ_fn]
      rw [Set.indicator_of_notMem hnot]
      simp
    rw [hneg_zero, zero_add]
    refine setLIntegral_congr_fun measurableSet_Ioo fun θ hθ ↦ ?_
    have hsin_pos : 0 < Real.sin θ := Real.sin_pos_of_mem_Ioo hθ
    have hmem : polarCoord.symm (r, θ) ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
      simp only [polarCoord_symm_apply, Set.mem_prod, Set.mem_univ, Set.mem_Ioi, true_and]
      exact mul_pos hr hsin_pos
    have hval : hφ_fn (polarCoord.symm (r, θ)) =
        ENNReal.ofReal (r * Real.sin θ) *
          f (WithLp.toLp 2 ![(r * Real.sin θ) * Real.cos φ, (r * Real.sin θ) * Real.sin φ,
            r * Real.cos θ]) := by
      dsimp only [hφ_fn]
      rw [Set.indicator_of_mem hmem, polarCoord_symm_apply]
    rw [hval, ← mul_assoc, ← ENNReal.ofReal_mul hr.out.le]
    refine congrArg₂ (· * ·) (congrArg ENNReal.ofReal (by ring)) (congrArg f ?_)
    rw [sphericalPoint_def]
  simp_rw [hinner_φ]
  have hm2_swap1 : Measurable (fun q : (ℝ × ℝ) × ℝ ↦
      ENNReal.ofReal (q.1.2 ^ 2 * Real.sin q.2) * f (sphericalPoint q.1.2 q.2 q.1.1)) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      (hf.comp (continuous_sphericalPoint_triple.measurable.comp
        (measurable_fst.snd.prodMk (measurable_snd.prodMk measurable_fst.fst))))
  rw [lintegral_lintegral_swap
    (f := fun (φ r : ℝ) ↦
      ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
        ENNReal.ofReal (r ^ 2 * Real.sin θ) * f (sphericalPoint r θ φ))
    hm2_swap1.lintegral_prod_right'.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  have hm2_swap2 : Measurable (fun q : ℝ × ℝ ↦
      ENNReal.ofReal (r ^ 2 * Real.sin q.2) * f (sphericalPoint r q.2 q.1)) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      (hf.comp (continuous_sphericalPoint_triple.measurable.comp
        ((measurable_const (a := r)).prodMk (measurable_snd.prodMk measurable_fst))))
  exact lintegral_lintegral_swap
    (f := fun (φ θ : ℝ) ↦ ENNReal.ofReal (r ^ 2 * Real.sin θ) * f (sphericalPoint r θ φ))
    hm2_swap2.aemeasurable

private theorem integral_eq_spherical_euclideanFinThree {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : EuclideanSpace ℝ (Fin 3) → E} (hf : Integrable f volume) :
    ∫ x : EuclideanSpace ℝ (Fin 3), f x =
      ∫ r in Set.Ioi (0 : ℝ),
        (r ^ 2) • ∫ θ in (0 : ℝ)..Real.pi,
          (Real.sin θ) • ∫ φ in (0 : ℝ)..(2 * Real.pi), f (sphericalPoint r θ φ) := by
  let f₀ := hf.aestronglyMeasurable.mk f
  have hf₀ : StronglyMeasurable f₀ := hf.aestronglyMeasurable.stronglyMeasurable_mk
  have hff₀ : f =ᵐ[volume] f₀ := hf.aestronglyMeasurable.ae_eq_mk
  let N := toMeasurable volume {x | f x ≠ f₀ x}
  have hN_meas : MeasurableSet N := measurableSet_toMeasurable volume _
  have hN_vol : volume N = 0 := by rw [measure_toMeasurable]; exact ae_iff.mp hff₀
  have hN_sub : {x | f x ≠ f₀ x} ⊆ N := subset_toMeasurable volume _
  let μr : Measure ℝ := volume.restrict (Set.Ioi 0)
  let μθ : Measure ℝ := volume.restrict (Set.Ioo 0 Real.pi)
  let μφ : Measure ℝ := volume.restrict (Set.Ioo (-Real.pi) Real.pi)
  let μS : Measure (ℝ × (ℝ × ℝ)) := μr.prod (μθ.prod μφ)
  have hmN : Measurable (fun p : ℝ × (ℝ × ℝ) ↦
      ENNReal.ofReal (p.1 ^ 2 * Real.sin p.2.1) *
        N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sphericalPoint p.1 p.2.1 p.2.2)) :=
    (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
      ((measurable_const.indicator hN_meas).comp continuous_sphericalPoint_triple.measurable)
  have hN_sph : (∫⁻ p, ENNReal.ofReal (p.1 ^ 2 * Real.sin p.2.1) *
      N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sphericalPoint p.1 p.2.1 p.2.2) ∂μS) = 0 := by
    rw [lintegral_prod _ hmN.aemeasurable]
    have hmN' : ∀ r : ℝ, Measurable (fun q : ℝ × ℝ ↦
        ENNReal.ofReal (r ^ 2 * Real.sin q.1) *
          N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sphericalPoint r q.1 q.2)) := fun r ↦
      hmN.comp (measurable_const.prodMk measurable_id)
    simp_rw [lintegral_prod _ (hmN' _).aemeasurable]
    rw [← lintegral_eq_spherical_euclideanFinThree (measurable_const.indicator hN_meas),
      lintegral_indicator hN_meas]; simp [hN_vol]
  have hae_N : ∀ᵐ p ∂μS, sphericalPoint p.1 p.2.1 p.2.2 ∉ N := by
    have h0 := (lintegral_eq_zero_iff hmN).mp hN_sph
    have hmem : ∀ᵐ p ∂μS, p.1 ∈ Set.Ioi (0 : ℝ) ∧ p.2.1 ∈ Set.Ioo (0 : ℝ) Real.pi := by
      have h1 : ∀ᵐ p ∂μS, p.1 ∈ Set.Ioi (0 : ℝ) :=
        Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioi) |>.mpr
          ((ae_restrict_mem measurableSet_Ioi : ∀ᵐ r ∂μr, r ∈ Set.Ioi 0).mono fun r hr ↦
            Filter.Eventually.of_forall fun _ ↦ hr)
      have h2 : ∀ᵐ p ∂μS, p.2.1 ∈ Set.Ioo (0 : ℝ) Real.pi :=
        Measure.ae_prod_iff_ae_ae (measurable_snd.fst measurableSet_Ioo) |>.mpr
          (Filter.Eventually.of_forall fun _ ↦
            Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioo) |>.mpr
              ((ae_restrict_mem measurableSet_Ioo : ∀ᵐ θ ∂μθ, θ ∈ Set.Ioo 0 Real.pi).mono
                fun θ hθ ↦ Filter.Eventually.of_forall fun _ ↦ hθ))
      exact h1.and h2
    filter_upwards [h0, hmem] with p hp ⟨hr, hθ⟩
    have hpos : 0 < p.1 ^ 2 * Real.sin p.2.1 :=
      mul_pos (sq_pos_of_pos hr) (Real.sin_pos_of_mem_Ioo hθ)
    intro hmemN; simp [hmemN, ENNReal.ofReal_eq_zero, not_le.mpr hpos] at hp
  let F : ℝ × (ℝ × ℝ) → E := fun p ↦ (p.1 ^ 2 * Real.sin p.2.1) • f (sphericalPoint p.1 p.2.1 p.2.2)
  let F₀ : ℝ × (ℝ × ℝ) → E :=
    fun p ↦ (p.1 ^ 2 * Real.sin p.2.1) • f₀ (sphericalPoint p.1 p.2.1 p.2.2)
  have hF_ae : F =ᵐ[μS] F₀ := by
    filter_upwards [hae_N] with p hp
    have heq : f (sphericalPoint p.1 p.2.1 p.2.2) = f₀ (sphericalPoint p.1 p.2.1 p.2.2) := by
      by_contra hne; exact hp (hN_sub hne)
    simp [F, F₀, heq]
  have hF_meas : AEStronglyMeasurable F μS :=
    (((by fun_prop : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ p.1 ^ 2 * Real.sin p.2.1)).stronglyMeasurable
      ).smul
      (hf₀.comp_measurable continuous_sphericalPoint_triple.measurable)).aestronglyMeasurable.congr
      hF_ae.symm
  have hF_fin : HasFiniteIntegral F μS := by
    rw [HasFiniteIntegral]
    let M_enorm : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (p.1 ^ 2 * Real.sin p.2.1) * ‖f₀ (sphericalPoint p.1 p.2.1 p.2.2)‖ₑ
    have hm_enorm : Measurable M_enorm :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
        (hf₀.eNorm.comp continuous_sphericalPoint_triple.measurable)
    have hF_enorm_ae : (fun p ↦ ‖F p‖ₑ) =ᵐ[μS] M_enorm := by
      have hmem : ∀ᵐ p ∂μS, p.1 ∈ Set.Ioi (0 : ℝ) ∧ p.2.1 ∈ Set.Ioo (0 : ℝ) Real.pi := by
        have h1 : ∀ᵐ p ∂μS, p.1 ∈ Set.Ioi (0 : ℝ) :=
          Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioi) |>.mpr
            ((ae_restrict_mem measurableSet_Ioi : ∀ᵐ r ∂μr, r ∈ Set.Ioi 0).mono fun r hr ↦
              Filter.Eventually.of_forall fun _ ↦ hr)
        have h2 : ∀ᵐ p ∂μS, p.2.1 ∈ Set.Ioo (0 : ℝ) Real.pi :=
          Measure.ae_prod_iff_ae_ae (measurable_snd.fst measurableSet_Ioo) |>.mpr
            (Filter.Eventually.of_forall fun _ ↦
              Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioo) |>.mpr
                ((ae_restrict_mem measurableSet_Ioo : ∀ᵐ θ ∂μθ, θ ∈ Set.Ioo 0 Real.pi).mono
                  fun θ hθ ↦ Filter.Eventually.of_forall fun _ ↦ hθ))
        exact h1.and h2
      filter_upwards [hae_N, hmem] with p hp ⟨hr, hθ⟩
      have hpos : 0 ≤ p.1 ^ 2 * Real.sin p.2.1 :=
        mul_nonneg (sq_nonneg p.1) (Real.sin_pos_of_mem_Ioo hθ).le
      have heq : f (sphericalPoint p.1 p.2.1 p.2.2) = f₀ (sphericalPoint p.1 p.2.1 p.2.2) := by
        by_contra hne; exact hp (hN_sub hne)
      dsimp only [F, M_enorm]
      rw [heq, eNorm_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg hpos]
    rw [lintegral_congr_ae hF_enorm_ae, lintegral_prod _ hm_enorm.aemeasurable]
    have hm_enorm' : ∀ r : ℝ, Measurable (fun q : ℝ × ℝ ↦ M_enorm (r, q)) := fun r ↦
      hm_enorm.comp (measurable_const.prodMk measurable_id)
    simp_rw [lintegral_prod _ (hm_enorm' _).aemeasurable]
    rw [← lintegral_eq_spherical_euclideanFinThree hf₀.eNorm,
      ← lintegral_congr_ae (hff₀.mono fun x hx ↦ congrArg (‖·‖ₑ) hx)]
    have hfin : (∫⁻ x : EuclideanSpace ℝ (Fin 3), ‖f x‖ₑ) < ⊤ := hf.2
    exact hfin
  have hF_int : Integrable F μS := ⟨hF_meas, hF_fin⟩
  have hboch : (∫ x : EuclideanSpace ℝ (Fin 3), f x) = ∫ p, F p ∂μS := by
    let g : (ℝ × ℝ) × ℝ → E := fun p ↦ f (equivProd3D.symm p)
    have hg : Integrable g (volume.prod volume) := by
      rw [← Measure.volume_eq_prod]
      exact (volume_preserving_equivProd3D.symm.integrable_comp_emb
        equivProd3D.symm.measurableEmbedding).mpr hf
    have h1 : (∫ x : EuclideanSpace ℝ (Fin 3), f x) = ∫ q : ℝ × ℝ, ∫ z : ℝ, g (q, z) := by
      rw [← volume_preserving_equivProd3D.symm.integral_comp
          equivProd3D.symm.measurableEmbedding, Measure.volume_eq_prod, integral_prod _ hg]
    let G₁ : (ℝ × ℝ) × ℝ → E :=
      fun p ↦ p.1.1 • f (WithLp.toLp 2 ![p.1.1 * Real.cos p.1.2, p.1.1 * Real.sin p.1.2, p.2])
    let μ₁ : Measure ((ℝ × ℝ) × ℝ) := (μr.prod μφ).prod volume
    have hG₁_int : Integrable G₁ μ₁ := by
      let G₁₀ : (ℝ × ℝ) × ℝ → E :=
        fun p ↦ p.1.1 • f₀ (WithLp.toLp 2 ![p.1.1 * Real.cos p.1.2, p.1.1 * Real.sin p.1.2, p.2])
      have hmN₁ : Measurable (fun p : (ℝ × ℝ) × ℝ ↦ ENNReal.ofReal p.1.1 *
          N.indicator (fun _ ↦ (1 : ℝ≥0∞))
            (WithLp.toLp 2 ![p.1.1 * Real.cos p.1.2, p.1.1 * Real.sin p.1.2, p.2])) :=
        (ENNReal.measurable_ofReal.comp measurable_fst.fst).mul
          ((measurable_const.indicator hN_meas).comp
            (measurable_toLp3_triple (by fun_prop) (by fun_prop) measurable_snd))
      have hN₁ : (∫⁻ p, ENNReal.ofReal p.1.1 * N.indicator (fun _ ↦ (1 : ℝ≥0∞))
          (WithLp.toLp 2 ![p.1.1 * Real.cos p.1.2, p.1.1 * Real.sin p.1.2, p.2]) ∂μ₁) = 0 := by
        rw [lintegral_prod _ hmN₁.aemeasurable,
          lintegral_prod _ (hmN₁.lintegral_prod_right').aemeasurable]
        have hswapN : (∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi, ∫⁻ z : ℝ,
            ENNReal.ofReal ρ * N.indicator (fun _ ↦ (1 : ℝ≥0∞))
              (WithLp.toLp 2 ![ρ * Real.cos φ, ρ * Real.sin φ, z])) =
            ∫⁻ x : EuclideanSpace ℝ (Fin 3), N.indicator (fun _ ↦ (1 : ℝ≥0∞)) x := by
          rw [← volume_preserving_equivProd3D.symm.lintegral_comp_emb
              equivProd3D.symm.measurableEmbedding, Measure.volume_eq_prod]
          have hre1 : (∫⁻ a : (ℝ × ℝ) × ℝ,
              N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (equivProd3D.symm a) ∂volume.prod volume) =
              ∫⁻ p : (ℝ × ℝ) × ℝ,
                N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (equivProd3D.symm (p.1, p.2))
                ∂volume.prod volume := rfl
          have hm_ind : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
              N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (equivProd3D.symm (p.1, p.2))) :=
            (measurable_const.indicator hN_meas).comp equivProd3D.symm.measurable
          have hm_outer1 : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 *
              ∫⁻ z : ℝ, N.indicator (fun _ ↦ (1 : ℝ≥0∞))
                (equivProd3D.symm (polarCoord.symm p, z))) :=
            (ENNReal.measurable_ofReal.comp measurable_fst).mul
              (hm_ind.comp ((continuous_polarCoord_symm.measurable.comp measurable_fst).prodMk
                measurable_snd)).lintegral_prod_right'
          rw [hre1, lintegral_prod _ hm_ind.aemeasurable,
            ← lintegral_comp_polarCoord_symm (fun q : ℝ × ℝ ↦
              ∫⁻ z : ℝ, N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (equivProd3D.symm (q, z))),
            polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
          simp_rw [smul_eq_mul]
          rw [lintegral_prod _ hm_outer1.aemeasurable]
          refine setLIntegral_congr_fun measurableSet_Ioi fun ρ _ ↦ ?_
          refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ ?_
          dsimp only
          rw [← lintegral_const_mul' (ENNReal.ofReal ρ) _ ENNReal.ofReal_ne_top]
          refine lintegral_congr fun z ↦ ?_
          rw [polarCoord_symm_apply, equivProd3D_symm_apply]
        rw [hswapN, lintegral_indicator hN_meas]; simp [hN_vol]
      have hae₁ : G₁ =ᵐ[μ₁] G₁₀ := by
        have h0 := (lintegral_eq_zero_iff hmN₁).mp hN₁
        have hρpos : ∀ᵐ p ∂μ₁, p.1.1 ∈ Set.Ioi (0 : ℝ) :=
          Measure.ae_prod_iff_ae_ae (measurable_fst.fst measurableSet_Ioi) |>.mpr
            ((Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioi) |>.mpr
              ((ae_restrict_mem measurableSet_Ioi : ∀ᵐ ρ ∂μr, ρ ∈ Set.Ioi 0).mono fun ρ hρ ↦
                Filter.Eventually.of_forall fun _ ↦ hρ)).mono fun _ hq ↦
              Filter.Eventually.of_forall fun _ ↦ hq)
        filter_upwards [h0, hρpos] with p hp hρ
        have heq : f (WithLp.toLp 2 ![p.1.1 * Real.cos p.1.2, p.1.1 * Real.sin p.1.2, p.2]) =
            f₀ (WithLp.toLp 2 ![p.1.1 * Real.cos p.1.2, p.1.1 * Real.sin p.1.2, p.2]) := by
          by_contra hne; have hmemN := hN_sub hne
          simp [hmemN, ENNReal.ofReal_eq_zero, not_le.mpr hρ] at hp
        simp [G₁, G₁₀, heq]
      have hG₁₀_sm : StronglyMeasurable G₁₀ :=
        ((continuous_fst.fst.stronglyMeasurable).smul (hf₀.comp_measurable
          (continuous_toLp3_triple (by fun_prop) (by fun_prop) continuous_snd).measurable))
      have hG₁_meas : AEStronglyMeasurable G₁ μ₁ :=
        hG₁₀_sm.aestronglyMeasurable.congr hae₁.symm
      refine ⟨hG₁_meas, ?_⟩
      rw [HasFiniteIntegral, lintegral_congr_ae (hae₁.mono fun p hp ↦ congrArg (‖·‖ₑ) hp),
        lintegral_prod _ hG₁₀_sm.eNorm.aemeasurable,
        lintegral_prod _ hG₁₀_sm.eNorm.lintegral_prod_right'.aemeasurable]
      have hnorm1 : (∫⁻ ρ in Set.Ioi (0 : ℝ), ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi, ∫⁻ z : ℝ,
          ‖G₁₀ ((ρ, φ), z)‖ₑ) = ∫⁻ x : EuclideanSpace ℝ (Fin 3), ‖f₀ x‖ₑ := by
        rw [← volume_preserving_equivProd3D.symm.lintegral_comp_emb
            equivProd3D.symm.measurableEmbedding, Measure.volume_eq_prod]
        have hre2 : (∫⁻ a : (ℝ × ℝ) × ℝ, ‖f₀ (equivProd3D.symm a)‖ₑ ∂volume.prod volume) =
            ∫⁻ p : (ℝ × ℝ) × ℝ, ‖f₀ (equivProd3D.symm (p.1, p.2))‖ₑ ∂volume.prod volume := rfl
        have hm_f0 : Measurable (fun p : (ℝ × ℝ) × ℝ ↦
            ‖f₀ (equivProd3D.symm (p.1, p.2))‖ₑ) :=
          hf₀.eNorm.comp equivProd3D.symm.measurable
        have hm_outer2 : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal p.1 *
            ∫⁻ z : ℝ, ‖f₀ (equivProd3D.symm (polarCoord.symm p, z))‖ₑ) :=
          (ENNReal.measurable_ofReal.comp measurable_fst).mul
            (hm_f0.comp ((continuous_polarCoord_symm.measurable.comp measurable_fst).prodMk
              measurable_snd)).lintegral_prod_right'
        rw [hre2, lintegral_prod _ hm_f0.aemeasurable,
          ← lintegral_comp_polarCoord_symm (fun q : ℝ × ℝ ↦
            ∫⁻ z : ℝ, ‖f₀ (equivProd3D.symm (q, z))‖ₑ),
          polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
        simp_rw [smul_eq_mul]
        rw [lintegral_prod _ hm_outer2.aemeasurable]
        refine setLIntegral_congr_fun measurableSet_Ioi fun ρ hρ ↦ ?_
        refine setLIntegral_congr_fun measurableSet_Ioo fun φ _ ↦ ?_
        dsimp only
        rw [← lintegral_const_mul' (ENNReal.ofReal ρ) _ ENNReal.ofReal_ne_top]
        refine lintegral_congr fun z ↦ ?_
        dsimp only [G₁₀]
        rw [polarCoord_symm_apply, equivProd3D_symm_apply, eNorm_smul,
          Real.eNorm_eq_ofReal_abs, abs_of_pos hρ]
      rw [hnorm1, ← lintegral_congr_ae (hff₀.mono fun x hx ↦ congrArg (‖·‖ₑ) hx)]
      have hfin : (∫⁻ x : EuclideanSpace ℝ (Fin 3), ‖f x‖ₑ) < ⊤ := hf.2
      exact hfin
    rw [h1, ← integral_comp_polarCoord_symm (fun q : ℝ × ℝ ↦ ∫ z : ℝ, g (q, z)),
      polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hcongr1 : (∫ q : ℝ × ℝ,
        (q.1 • ∫ z : ℝ, g (polarCoord.symm q, z)) ∂(μr.prod μφ)) =
        ∫ q : ℝ × ℝ, (∫ z : ℝ, G₁ (q, z)) ∂(μr.prod μφ) := by
      rw [Measure.prod_restrict]
      refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) fun q _ ↦ ?_
      rw [← integral_smul]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      dsimp only [g, G₁]; rw [polarCoord_symm_apply, equivProd3D_symm_apply]
    rw [hcongr1, ← integral_prod _ hG₁_int]
    let e_G : ((ℝ × ℝ) × ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
      ((MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ)).trans
        MeasurableEquiv.prodAssoc).trans
        ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm)
    have he_G_symm : ∀ p : ℝ × (ℝ × ℝ), e_G.symm p = ((p.2.2, p.1), p.2.1) := fun _ ↦ rfl
    have he_G : MeasurePreserving e_G μ₁ (μφ.prod (volume.prod μr)) :=
      (((MeasureTheory.Measure.measurePreserving_swap (μ := μr) (ν := μφ)).prod
        (MeasurePreserving.id volume)).trans
        (MeasureTheory.measurePreserving_prodAssoc μφ μr volume)).trans
        ((MeasurePreserving.id μφ).prod
          (MeasureTheory.Measure.measurePreserving_swap (μ := μr) (ν := volume)))
    have hG₁_perm : Integrable (fun p : ℝ × (ℝ × ℝ) ↦ G₁ ((p.2.2, p.1), p.2.1))
        (μφ.prod (volume.prod μr)) :=
      (he_G.symm.integrable_comp_emb e_G.symm.measurableEmbedding).mpr hG₁_int
    let e_F : (ℝ × (ℝ × ℝ)) ≃ᵐ ℝ × (ℝ × ℝ) :=
      (MeasurableEquiv.prodComm.trans
        (MeasurableEquiv.prodComm.prodCongr (MeasurableEquiv.refl ℝ))).trans
        (MeasurableEquiv.prodAssoc.trans
          ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.prodComm))
    have he_F_symm : ∀ p : ℝ × (ℝ × ℝ), e_F.symm p = (p.2.1, (p.2.2, p.1)) := fun _ ↦ rfl
    have he_F : MeasurePreserving e_F μS (μφ.prod (μr.prod μθ)) :=
      ((MeasureTheory.Measure.measurePreserving_swap (μ := μr) (ν := μθ.prod μφ)).trans
        ((MeasureTheory.Measure.measurePreserving_swap (μ := μθ) (ν := μφ)).prod
          (MeasurePreserving.id μr))).trans
        ((MeasureTheory.measurePreserving_prodAssoc μφ μθ μr).trans
          ((MeasurePreserving.id μφ).prod
            (MeasureTheory.Measure.measurePreserving_swap (μ := μθ) (ν := μr))))
    have hF_perm : Integrable (fun p : ℝ × (ℝ × ℝ) ↦ F (p.2.1, (p.2.2, p.1)))
        (μφ.prod (μr.prod μθ)) :=
      (he_F.symm.integrable_comp_emb e_F.symm.measurableEmbedding).mpr hF_int
    rw [← he_G.symm.integral_comp e_G.symm.measurableEmbedding,
      ← he_F.symm.integral_comp e_F.symm.measurableEmbedding]
    simp_rw [he_G_symm, he_F_symm]
    rw [integral_prod _ hG₁_perm, integral_prod _ hF_perm]
    refine integral_congr_ae ((hG₁_perm.prod_right_ae.and hF_perm.prod_right_ae).mono
      fun φ ⟨_, _⟩ ↦ ?_)
    dsimp only
    let Hφ : ℝ × ℝ → E := (Set.univ ×ˢ Set.Ioi (0 : ℝ)).indicator
      (fun p : ℝ × ℝ ↦ G₁ ((p.2, φ), p.1))
    have hHφ_prod : (∫ q : ℝ × ℝ, G₁ ((q.2, φ), q.1) ∂(volume.prod μr)) =
        ∫ p : ℝ × ℝ, Hφ p := by
      rw [Measure.volume_eq_prod, integral_indicator (MeasurableSet.univ.prod measurableSet_Ioi),
        ← Measure.prod_restrict, Measure.restrict_univ]
    rw [hHφ_prod, ← integral_comp_polarCoord_symm Hφ, polarCoord_target,
      Measure.volume_eq_prod, ← Measure.prod_restrict]
    let Kφ : ℝ × ℝ → E := (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi).indicator
      (fun q : ℝ × ℝ ↦ F (q.1, (q.2, φ)))
    have hKφ_eq : (fun q : ℝ × ℝ ↦ q.1 • Hφ (polarCoord.symm q)) =ᵐ[μr.prod μφ] Kφ := by
      have hmem_all : ∀ᵐ q ∂(μr.prod μφ),
          q.1 ∈ Set.Ioi (0 : ℝ) ∧ q.2 ∈ Set.Ioo (-Real.pi) Real.pi :=
        (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioi) |>.mpr
          ((ae_restrict_mem measurableSet_Ioi : ∀ᵐ r ∂μr, r ∈ Set.Ioi 0).mono fun r hr ↦
            Filter.Eventually.of_forall fun _ ↦ hr)).and
          (Measure.ae_prod_iff_ae_ae (measurable_snd measurableSet_Ioo) |>.mpr
            (Filter.Eventually.of_forall fun _ ↦
              (ae_restrict_mem measurableSet_Ioo : ∀ᵐ θ ∂μφ, θ ∈ Set.Ioo (-Real.pi) Real.pi)))
      filter_upwards [hmem_all] with q ⟨hr, hθ_all⟩
      by_cases hθ : q.2 ∈ Set.Ioo (0 : ℝ) Real.pi
      · have hqS : q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi := ⟨hr, hθ⟩
        have hmem : polarCoord.symm q ∈ Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
          simp only [polarCoord_symm_apply, Set.mem_prod, Set.mem_univ, Set.mem_Ioi, true_and]
          exact mul_pos hr (Real.sin_pos_of_mem_Ioo hθ)
        dsimp only [Kφ, Hφ, F, G₁]
        rw [Set.indicator_of_mem hqS, Set.indicator_of_mem hmem, polarCoord_symm_apply, smul_smul]
        refine congrArg₂ (· • ·) (by ring) (congrArg f ?_)
        rw [sphericalPoint_def]
      · have hqS : q ∉ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) Real.pi := fun h ↦ hθ h.2
        have hθ_le : q.2 ≤ 0 := not_lt.mp fun hgt ↦ hθ ⟨hgt, hθ_all.2⟩
        have hsin_le : Real.sin q.2 ≤ 0 :=
          Real.sin_nonpos_of_nonpos_of_neg_pi_le hθ_le hθ_all.1.le
        have hnot_mem : polarCoord.symm q ∉ Set.univ ×ˢ Set.Ioi (0 : ℝ) := by
          simp only [polarCoord_symm_apply, Set.mem_prod, Set.mem_univ, Set.mem_Ioi, true_and,
            not_lt]
          exact mul_nonpos_of_nonneg_of_nonpos hr.out.le hsin_le
        dsimp only [Kφ, Hφ]
        rw [Set.indicator_of_notMem hqS, Set.indicator_of_notMem hnot_mem, smul_zero]
    rw [integral_congr_ae hKφ_eq]
    dsimp only [Kφ, μr, μφ, μθ]
    rw [integral_indicator (measurableSet_Ioi.prod measurableSet_Ioo),
      ← Measure.prod_restrict,
      Measure.restrict_restrict measurableSet_Ioi, Set.inter_self,
      Measure.restrict_restrict measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo (by linarith [Real.pi_pos]) le_rfl)]
  rw [hboch, integral_prod _ hF_int]
  refine setIntegral_congr_ae measurableSet_Ioi
    (((ae_restrict_iff' measurableSet_Ioi).mp hF_int.prod_right_ae).mono fun r hr hFr ↦ ?_)
  rw [integral_prod _ (hr hFr)]
  dsimp only [F]
  simp_rw [mul_smul, integral_smul]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have hper_fn : Function.Periodic (fun φ ↦ f (sphericalPoint r θ φ)) (2 * Real.pi) :=
    (periodic_sphericalPoint_right r θ).comp f
  have hadd := hper_fn.intervalIntegral_add_eq (-Real.pi) 0
  rwa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hadd

/-- Zero-mean angular perturbation property in $d = 3$: for a weakly non-radial medium
$q = q_{\mathrm{rad}}(\|x\|) + \eta Q$ with $\eta \ne 0$, the angular average `radialPart3D Q r`
vanishes on every sphere of radius $r \in (0, R)$ where $(\theta, \varphi) \mapsto
Q(r, \theta, \varphi)\sin\theta$ is integrable on $(0, \pi) \times (0, 2\pi)$. -/
theorem radialPart3D_perturbation_eq_zero {R η : ℝ} {q Q : EuclideanSpace ℝ (Fin 3) → ℝ}
    {qRad : ℝ → ℝ} (hmed : IsWeaklyNonRadialMedium3D R q qRad η Q) (hη : η ≠ 0)
    {r : ℝ} (hr : r ∈ Set.Ioo 0 R)
    (hQ_int : IntegrableOn (fun p : ℝ × ℝ ↦ Q (sphericalPoint r p.1 p.2) * Real.sin p.1)
      (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi)) volume) :
    radialPart3D Q r = 0 := by
  rw [isWeaklyNonRadialMedium3D_def] at hmed
  obtain ⟨_, _, _, _, _, _, hqRad, hdecomp, _⟩ := hmed
  have hQ_slice : ∀ᵐ θ ∂volume.restrict (Set.Ioo 0 Real.pi),
      IntegrableOn (fun φ ↦ Q (sphericalPoint r θ φ) * Real.sin θ)
        (Set.Ioo 0 (2 * Real.pi)) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hQ_int
    exact hQ_int.prod_right_ae
  have hq_eq : radialPart3D q r = qRad r + η * radialPart3D Q r := by
    have hcongr : radialPart3D q r = radialPart3D (fun x ↦ qRad ‖x‖ + η * Q x) r := by
      rw [radialPart3D_def, radialPart3D_def]
      congr 1
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      congr 1
      refine intervalIntegral.integral_congr fun φ _ ↦ hdecomp (sphericalPoint r θ φ) ?_
      rw [mem_domainBall_iff, norm_sphericalPoint_of_nonneg hr.1.le]; exact hr.2
    rw [hcongr, radialPart3D_def]
    have h1 : IntervalIntegrable
        (fun θ ↦ (∫ φ in (0 : ℝ)..(2 * Real.pi), qRad ‖sphericalPoint r θ φ‖) * Real.sin θ)
        volume 0 Real.pi := by
      refine (Continuous.intervalIntegrable
        (by fun_prop : Continuous (fun θ : ℝ ↦ (qRad r * (2 * Real.pi)) * Real.sin θ))
        0 Real.pi).congr fun θ _ ↦ ?_
      simp_rw [norm_sphericalPoint_of_nonneg hr.1.le]
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm (2 * Real.pi)]
    have h2 : IntervalIntegrable
        (fun θ ↦ η * ((∫ φ in (0 : ℝ)..(2 * Real.pi), Q (sphericalPoint r θ φ)) * Real.sin θ))
        volume 0 Real.pi := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.pi_pos.le]
      have hint_th : IntegrableOn
          (fun θ ↦ ∫ φ in Set.Ioo 0 (2 * Real.pi), Q (sphericalPoint r θ φ) * Real.sin θ)
          (Set.Ioo 0 Real.pi) volume := by
        have h' := hQ_int
        rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at h'
        exact h'.integral_prod_left
      refine (hint_th.const_mul η).congr
        ((ae_restrict_mem measurableSet_Ioo : ∀ᵐ θ ∂volume.restrict (Set.Ioo 0 Real.pi),
          θ ∈ Set.Ioo 0 Real.pi).mono fun θ _ ↦ ?_)
      dsimp only
      rw [intervalIntegral.integral_of_le Real.two_pi_pos.le, integral_Ioc_eq_integral_Ioo,
        ← integral_mul_const]
    have hinner_eq : ∀ᵐ θ ∂volume.restrict (Set.Ioo 0 Real.pi),
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (qRad ‖sphericalPoint r θ φ‖ + η * Q (sphericalPoint r θ φ))) * Real.sin θ =
        (∫ φ in (0 : ℝ)..(2 * Real.pi), qRad ‖sphericalPoint r θ φ‖) * Real.sin θ +
          η * ((∫ φ in (0 : ℝ)..(2 * Real.pi), Q (sphericalPoint r θ φ)) * Real.sin θ) := by
      filter_upwards [(ae_restrict_mem measurableSet_Ioo :
        ∀ᵐ θ ∂volume.restrict (Set.Ioo 0 Real.pi), θ ∈ Set.Ioo 0 Real.pi), hQ_slice]
        with θ hθ hθ_int
      have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ).ne'
      have hQ_φ : IntervalIntegrable (fun φ ↦ Q (sphericalPoint r θ φ))
          volume 0 (2 * Real.pi) := by
        rw [intervalIntegrable_iff_integrableOn_Ioo_of_le Real.two_pi_pos.le]
        refine (hθ_int.mul_const (Real.sin θ)⁻¹).congr
          (Filter.Eventually.of_forall fun φ ↦ ?_)
        dsimp only; rw [mul_assoc, mul_inv_cancel₀ hsin_ne, mul_one]
      have hrad_φ : IntervalIntegrable (fun φ ↦ qRad ‖sphericalPoint r θ φ‖)
          volume 0 (2 * Real.pi) :=
        intervalIntegrable_const.congr fun φ _ ↦ by rw [norm_sphericalPoint_of_nonneg hr.1.le]
      rw [intervalIntegral.integral_add hrad_φ (hQ_φ.const_mul η),
        intervalIntegral.integral_const_mul]; ring
    rw [intervalIntegral.integral_of_le Real.pi_pos.le, integral_Ioc_eq_integral_Ioo,
      integral_congr_ae hinner_eq, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le Real.pi_pos.le,
      intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul]
    have hrad_id : (4 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..Real.pi,
        (∫ φ in (0 : ℝ)..(2 * Real.pi), qRad ‖sphericalPoint r θ φ‖) * Real.sin θ = qRad r := by
      rw [← radialPart3D_def (fun x ↦ qRad ‖x‖), radialPart3D_radial qRad hr.1.le]
    rw [mul_add, hrad_id, radialPart3D_def]; ring
  have hqRad_r : qRad r = radialPart3D q r := hqRad r ⟨hr.1.le, hr.2.le⟩
  exact (mul_eq_zero.mp (by linarith : η * radialPart3D Q r = 0)).resolve_left hη

/-- Almost-everywhere zero-mean angular perturbation property in $d = 3$: for any weakly
non-radial medium $q = q_{\mathrm{rad}}(\|x\|) + \eta Q$ with $\eta \ne 0$,
`radialPart3D Q r = 0` for Lebesgue-almost every $r \in (0, R)$. -/
theorem ae_radialPart3D_perturbation_eq_zero {R η : ℝ} {q Q : EuclideanSpace ℝ (Fin 3) → ℝ}
    {qRad : ℝ → ℝ} (hmed : IsWeaklyNonRadialMedium3D R q qRad η Q) (hη : η ≠ 0) :
    ∀ᵐ r ∂volume.restrict (Set.Ioo 0 R), radialPart3D Q r = 0 := by
  have hmed' := hmed
  rw [isWeaklyNonRadialMedium3D_def] at hmed'
  obtain ⟨_, _, hQ_top, _, _, _, _, _, _⟩ := hmed'
  have hQ_int_ball : IntegrableOn Q (domainBall 3 R) volume := by
    rw [IntegrableOn, ← measureBall_def]
    exact hQ_top.integrable le_top
  have hQ_ind : Integrable ((domainBall 3 R).indicator Q) volume :=
    hQ_int_ball.integrable_indicator (measurableSet_domainBall 3 R)
  let μr : Measure ℝ := volume.restrict (Set.Ioo 0 R)
  let μθ : Measure ℝ := volume.restrict (Set.Ioo 0 Real.pi)
  let μφ : Measure ℝ := volume.restrict (Set.Ioo (-Real.pi) Real.pi)
  let μS : Measure (ℝ × (ℝ × ℝ)) := μr.prod (μθ.prod μφ)
  let H : ℝ × (ℝ × ℝ) → ℝ := fun p ↦ p.1 ^ 2 * (Q (sphericalPoint p.1 p.2.1 p.2.2) * Real.sin p.2.1)
  have hH_int : Integrable H μS := by
    have hH_meas : AEStronglyMeasurable H μS := by
      have hQ_meas : AEStronglyMeasurable Q (measureBall 3 R) := hQ_top.aestronglyMeasurable
      let Q₀ := hQ_meas.mk Q
      have hQ₀ : StronglyMeasurable Q₀ := hQ_meas.stronglyMeasurable_mk
      have hQQ₀ : Q =ᵐ[measureBall 3 R] Q₀ := hQ_meas.ae_eq_mk
      let N := toMeasurable volume {x ∈ domainBall 3 R | Q x ≠ Q₀ x}
      have hN_meas : MeasurableSet N := measurableSet_toMeasurable volume _
      have hN_vol : volume N = 0 := by
        rw [measure_toMeasurable, show {x | x ∈ domainBall 3 R ∧ Q x ≠ Q₀ x} =
          {x | Q x ≠ Q₀ x} ∩ domainBall 3 R by ext x; simp [and_comm],
          ← Measure.restrict_apply' (measurableSet_domainBall 3 R), ← measureBall_def]
        exact ae_iff.mp hQQ₀
      have hmN : Measurable (fun p : ℝ × (ℝ × ℝ) ↦
          ENNReal.ofReal (p.1 ^ 2 * Real.sin p.2.1) *
            N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sphericalPoint p.1 p.2.1 p.2.2)) :=
        (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
          ((measurable_const.indicator hN_meas).comp continuous_sphericalPoint_triple.measurable)
      have hN_sph : (∫⁻ p, ENNReal.ofReal (p.1 ^ 2 * Real.sin p.2.1) *
          N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sphericalPoint p.1 p.2.1 p.2.2) ∂μS) = 0 := by
        rw [lintegral_prod _ hmN.aemeasurable]
        have hmN' : ∀ r : ℝ, Measurable (fun q : ℝ × ℝ ↦
            ENNReal.ofReal (r ^ 2 * Real.sin q.1) *
              N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sphericalPoint r q.1 q.2)) := fun r ↦
          hmN.comp (measurable_const.prodMk measurable_id)
        simp_rw [lintegral_prod _ (hmN' _).aemeasurable]
        refine le_antisymm ?_ bot_le
        calc (∫⁻ r in Set.Ioo (0 : ℝ) R, ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
                ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi,
                  ENNReal.ofReal (r ^ 2 * Real.sin θ) *
                    N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sphericalPoint r θ φ))
            ≤ ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
                ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi,
                  ENNReal.ofReal (r ^ 2 * Real.sin θ) *
                    N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sphericalPoint r θ φ) :=
              lintegral_mono_set Set.Ioo_subset_Ioi_self
          _ = 0 := by
              rw [← lintegral_eq_spherical_euclideanFinThree (measurable_const.indicator hN_meas),
                lintegral_indicator hN_meas]; simp [hN_vol]
      have hae_N : ∀ᵐ p ∂μS, sphericalPoint p.1 p.2.1 p.2.2 ∉ N := by
        have h0 := (lintegral_eq_zero_iff hmN).mp hN_sph
        have hmem : ∀ᵐ p ∂μS, p.1 ∈ Set.Ioo (0 : ℝ) R ∧ p.2.1 ∈ Set.Ioo (0 : ℝ) Real.pi :=
          (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioo) |>.mpr
            ((ae_restrict_mem measurableSet_Ioo : ∀ᵐ r ∂μr, r ∈ Set.Ioo 0 R).mono fun r hr ↦
              Filter.Eventually.of_forall fun _ ↦ hr)).and
            (Measure.ae_prod_iff_ae_ae (measurable_snd.fst measurableSet_Ioo) |>.mpr
              (Filter.Eventually.of_forall fun _ ↦
                Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioo) |>.mpr
                  ((ae_restrict_mem measurableSet_Ioo : ∀ᵐ θ ∂μθ, θ ∈ Set.Ioo 0 Real.pi).mono
                    fun θ hθ ↦ Filter.Eventually.of_forall fun _ ↦ hθ)))
        filter_upwards [h0, hmem] with p hp ⟨hr, hθ⟩
        have hpos : 0 < p.1 ^ 2 * Real.sin p.2.1 :=
          mul_pos (sq_pos_of_pos hr.1) (Real.sin_pos_of_mem_Ioo hθ)
        intro hmemN; simp [hmemN, ENNReal.ofReal_eq_zero, not_le.mpr hpos] at hp
      have hH_ae : H =ᵐ[μS] fun p : ℝ × (ℝ × ℝ) ↦
          p.1 ^ 2 * (Q₀ (sphericalPoint p.1 p.2.1 p.2.2) * Real.sin p.2.1) := by
        have hmem_r : ∀ᵐ p ∂μS, p.1 ∈ Set.Ioo (0 : ℝ) R :=
          Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioo) |>.mpr
            ((ae_restrict_mem measurableSet_Ioo : ∀ᵐ r ∂μr, r ∈ Set.Ioo 0 R).mono fun r hr ↦
              Filter.Eventually.of_forall fun _ ↦ hr)
        filter_upwards [hae_N, hmem_r] with p hp hr
        have heq : Q (sphericalPoint p.1 p.2.1 p.2.2) = Q₀ (sphericalPoint p.1 p.2.1 p.2.2) := by
          by_contra hne
          apply hp
          apply subset_toMeasurable volume _
          refine ⟨?_, hne⟩
          rw [mem_domainBall_iff, norm_sphericalPoint_of_nonneg hr.1.le]; exact hr.2
        simp [H, heq]
      have hsm : StronglyMeasurable (fun p : ℝ × (ℝ × ℝ) ↦
          p.1 ^ 2 * (Q₀ (sphericalPoint p.1 p.2.1 p.2.2) * Real.sin p.2.1)) :=
        ((by fun_prop : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ p.1 ^ 2)).stronglyMeasurable).mul
          ((hQ₀.comp_measurable continuous_sphericalPoint_triple.measurable).mul
            ((by fun_prop : Continuous (fun p : ℝ × (ℝ × ℝ) ↦ Real.sin p.2.1)).stronglyMeasurable))
      exact hsm.aestronglyMeasurable.congr hH_ae.symm
    refine ⟨hH_meas, ?_⟩
    rw [HasFiniteIntegral]
    let Q₀_ind : EuclideanSpace ℝ (Fin 3) → ℝ :=
      (domainBall 3 R).indicator (hQ_top.aestronglyMeasurable.mk Q)
    have hQ₀_ind_sm : StronglyMeasurable Q₀_ind :=
      hQ_top.aestronglyMeasurable.stronglyMeasurable_mk.indicator (measurableSet_domainBall 3 R)
    have hQ_ind_ae : (domainBall 3 R).indicator Q =ᵐ[volume] Q₀_ind := by
      have hae : ∀ᵐ x ∂volume, x ∈ domainBall 3 R → Q x = hQ_top.aestronglyMeasurable.mk Q x := by
        have hr : ∀ᵐ x ∂volume.restrict (domainBall 3 R),
            Q x = hQ_top.aestronglyMeasurable.mk Q x :=
          (by simpa only [measureBall_def] using hQ_top.aestronglyMeasurable.ae_eq_mk :
            Q =ᵐ[volume.restrict (domainBall 3 R)] hQ_top.aestronglyMeasurable.mk Q)
        rwa [ae_restrict_iff' (measurableSet_domainBall 3 R)] at hr
      filter_upwards [hae] with x hx
      by_cases hxB : x ∈ domainBall 3 R <;> simp [Q₀_ind, hxB, hx]
    let M_enorm : ℝ × (ℝ × ℝ) → ℝ≥0∞ := fun p ↦
      ENNReal.ofReal (p.1 ^ 2 * Real.sin p.2.1) *
        ‖Q₀_ind (sphericalPoint p.1 p.2.1 p.2.2)‖ₑ
    have hm_enorm : Measurable M_enorm :=
      (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
        (hQ₀_ind_sm.eNorm.comp continuous_sphericalPoint_triple.measurable)
    have hH_enorm_ae : (fun p ↦ ‖H p‖ₑ) =ᵐ[μS] M_enorm := by
      let N := toMeasurable volume {x ∈ domainBall 3 R | Q x ≠ hQ_top.aestronglyMeasurable.mk Q x}
      have hN_meas : MeasurableSet N := measurableSet_toMeasurable volume _
      have hN_vol : volume N = 0 := by
        rw [measure_toMeasurable,
          show {x | x ∈ domainBall 3 R ∧ Q x ≠ hQ_top.aestronglyMeasurable.mk Q x} =
            {x | Q x ≠ hQ_top.aestronglyMeasurable.mk Q x} ∩ domainBall 3 R by
            ext x; simp [and_comm],
          ← Measure.restrict_apply' (measurableSet_domainBall 3 R), ← measureBall_def]
        exact ae_iff.mp hQ_top.aestronglyMeasurable.ae_eq_mk
      have hmN : Measurable (fun p : ℝ × (ℝ × ℝ) ↦
          ENNReal.ofReal (p.1 ^ 2 * Real.sin p.2.1) *
            N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sphericalPoint p.1 p.2.1 p.2.2)) :=
        (ENNReal.measurable_ofReal.comp (by fun_prop)).mul
          ((measurable_const.indicator hN_meas).comp continuous_sphericalPoint_triple.measurable)
      have hN_sph : (∫⁻ p, ENNReal.ofReal (p.1 ^ 2 * Real.sin p.2.1) *
          N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sphericalPoint p.1 p.2.1 p.2.2) ∂μS) = 0 := by
        rw [lintegral_prod _ hmN.aemeasurable]
        have hmN' : ∀ r : ℝ, Measurable (fun q : ℝ × ℝ ↦
            ENNReal.ofReal (r ^ 2 * Real.sin q.1) *
              N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sphericalPoint r q.1 q.2)) := fun r ↦
          hmN.comp (measurable_const.prodMk measurable_id)
        simp_rw [lintegral_prod _ (hmN' _).aemeasurable]
        refine le_antisymm ?_ bot_le
        calc (∫⁻ r in Set.Ioo (0 : ℝ) R, ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
                ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi,
                  ENNReal.ofReal (r ^ 2 * Real.sin θ) *
                    N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sphericalPoint r θ φ))
            ≤ ∫⁻ r in Set.Ioi (0 : ℝ), ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
                ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi,
                  ENNReal.ofReal (r ^ 2 * Real.sin θ) *
                    N.indicator (fun _ ↦ (1 : ℝ≥0∞)) (sphericalPoint r θ φ) :=
              lintegral_mono_set Set.Ioo_subset_Ioi_self
          _ = 0 := by
              rw [← lintegral_eq_spherical_euclideanFinThree (measurable_const.indicator hN_meas),
                lintegral_indicator hN_meas]; simp [hN_vol]
      have hae_N := (lintegral_eq_zero_iff hmN).mp hN_sph
      have hmem : ∀ᵐ p ∂μS, p.1 ∈ Set.Ioo (0 : ℝ) R ∧ p.2.1 ∈ Set.Ioo (0 : ℝ) Real.pi :=
        (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioo) |>.mpr
          ((ae_restrict_mem measurableSet_Ioo : ∀ᵐ r ∂μr, r ∈ Set.Ioo 0 R).mono fun r hr ↦
            Filter.Eventually.of_forall fun _ ↦ hr)).and
          (Measure.ae_prod_iff_ae_ae (measurable_snd.fst measurableSet_Ioo) |>.mpr
            (Filter.Eventually.of_forall fun _ ↦
              Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Ioo) |>.mpr
                ((ae_restrict_mem measurableSet_Ioo : ∀ᵐ θ ∂μθ, θ ∈ Set.Ioo 0 Real.pi).mono
                  fun θ hθ ↦ Filter.Eventually.of_forall fun _ ↦ hθ)))
      filter_upwards [hae_N, hmem] with p hp ⟨hr, hθ⟩
      have hpos : 0 < p.1 ^ 2 * Real.sin p.2.1 :=
        mul_pos (sq_pos_of_pos hr.1) (Real.sin_pos_of_mem_Ioo hθ)
      have hnotN : sphericalPoint p.1 p.2.1 p.2.2 ∉ N := by
        intro hmemN; simp [hmemN, ENNReal.ofReal_eq_zero, not_le.mpr hpos] at hp
      have hmemB : sphericalPoint p.1 p.2.1 p.2.2 ∈ domainBall 3 R := by
        rw [mem_domainBall_iff, norm_sphericalPoint_of_nonneg hr.1.le]; exact hr.2
      have heqQ : Q (sphericalPoint p.1 p.2.1 p.2.2) =
          hQ_top.aestronglyMeasurable.mk Q (sphericalPoint p.1 p.2.1 p.2.2) := by
        by_contra hne; exact hnotN (subset_toMeasurable volume _ ⟨hmemB, hne⟩)
      dsimp only [H, M_enorm, Q₀_ind]
      rw [Set.indicator_of_mem hmemB, heqQ, mul_left_comm (p.1 ^ 2), eNorm_mul, mul_comm,
        Real.eNorm_eq_ofReal_abs, abs_of_nonneg hpos.le, mul_comm]
    rw [lintegral_congr_ae hH_enorm_ae, lintegral_prod _ hm_enorm.aemeasurable]
    have hm_enorm' : ∀ r : ℝ, Measurable (fun q : ℝ × ℝ ↦ M_enorm (r, q)) := fun r ↦
      hm_enorm.comp (measurable_const.prodMk measurable_id)
    simp_rw [lintegral_prod _ (hm_enorm' _).aemeasurable]
    have hle : (∫⁻ r in Set.Ioo (0 : ℝ) R, ∫⁻ θ in Set.Ioo (0 : ℝ) Real.pi,
        ∫⁻ φ in Set.Ioo (-Real.pi) Real.pi, M_enorm (r, (θ, φ))) ≤
        ∫⁻ x : EuclideanSpace ℝ (Fin 3), ‖(domainBall 3 R).indicator Q x‖ₑ := by
      rw [lintegral_congr_ae (hQ_ind_ae.mono fun x hx ↦ congrArg (‖·‖ₑ) hx),
        lintegral_eq_spherical_euclideanFinThree hQ₀_ind_sm.eNorm]
      exact lintegral_mono_set Set.Ioo_subset_Ioi_self
    exact lt_of_le_of_lt hle hQ_ind.2
  filter_upwards [(ae_restrict_mem measurableSet_Ioo : ∀ᵐ r ∂μr, r ∈ Set.Ioo 0 R),
    hH_int.prod_right_ae] with r hr hHr
  have hr2_ne : r ^ 2 ≠ 0 := (sq_pos_of_pos hr.1).ne'
  have hneg_pi : IntegrableOn (fun p : ℝ × ℝ ↦ Q (sphericalPoint r p.1 p.2) * Real.sin p.1)
      (Set.Ioo 0 Real.pi ×ˢ Set.Ioo (-Real.pi) Real.pi) volume := by
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict]
    refine (hHr.const_mul (r ^ 2)⁻¹).congr ?_
    refine Filter.Eventually.of_forall fun p ↦ ?_
    dsimp only [H]; exact inv_mul_cancel_left₀ hr2_ne _
  have hQ_int : IntegrableOn (fun p : ℝ × ℝ ↦ Q (sphericalPoint r p.1 p.2) * Real.sin p.1)
      (Set.Ioo 0 Real.pi ×ˢ Set.Ioo 0 (2 * Real.pi)) volume := by
    have hsplit : Set.Ioo (0 : ℝ) (2 * Real.pi) =
        (Set.Ioo 0 Real.pi ∪ {Real.pi}) ∪ Set.Ioo Real.pi (2 * Real.pi) := by
      ext φ; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1', h2'⟩
        rcases lt_trichotomy φ Real.pi with hlt | rfl | hgt
        · exact Or.inl (Or.inl ⟨h1', hlt⟩)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨hgt, h2'⟩
      · rintro ((⟨h1', h2'⟩ | rfl) | ⟨h1', h2'⟩) <;> constructor <;> linarith [Real.pi_pos]
    rw [hsplit, Set.prod_union, Set.prod_union]
    refine ((hneg_pi.mono_set (Set.prod_mono
        (Subset.rfl : Set.Ioo (0 : ℝ) Real.pi ⊆ Set.Ioo 0 Real.pi)
        fun φ (hφ : φ ∈ Set.Ioo 0 Real.pi) ↦
          ⟨by linarith [Real.pi_pos, hφ.1], hφ.2⟩)).union ?_).union ?_
    · refine (integrableOn_empty : IntegrableOn
        (fun p : ℝ × ℝ ↦ Q (sphericalPoint r p.1 p.2) * Real.sin p.1) ∅ volume).congr_set_ae
        (ae_eq_empty.mpr ?_)
      rw [Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, mul_zero]
    · have hsub_neg : IntegrableOn (fun p : ℝ × ℝ ↦ Q (sphericalPoint r p.1 p.2) * Real.sin p.1)
          (Set.Ioo 0 Real.pi ×ˢ Set.Ioo (-Real.pi) 0) volume :=
        hneg_pi.mono_set (Set.prod_mono
          (Subset.rfl : Set.Ioo (0 : ℝ) Real.pi ⊆ Set.Ioo 0 Real.pi) fun φ hφ ↦
          ⟨hφ.1, by linarith [Real.pi_pos, hφ.2]⟩)
      let e : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.refl ℝ).prodCongr
        (MeasurableEquiv.addRight (-2 * Real.pi))
      have he_app : ∀ p : ℝ × ℝ, e p = (p.1, p.2 + -2 * Real.pi) := fun _ ↦ rfl
      have he_mp : MeasurePreserving e volume volume :=
        (MeasurePreserving.id volume).prod (measurePreserving_add_right volume (-2 * Real.pi))
      have hpre : e ⁻¹' (Set.Ioo 0 Real.pi ×ˢ Set.Ioo (-Real.pi) 0) =
          Set.Ioo 0 Real.pi ×ˢ Set.Ioo Real.pi (2 * Real.pi) := by
        ext p
        simp only [Set.mem_preimage, he_app, Set.mem_prod, Set.mem_Ioo]
        constructor <;> rintro ⟨hθ, hφ⟩ <;> exact ⟨hθ, ⟨by linarith, by linarith⟩⟩
      have hcomp := (he_mp.integrableOn_comp_preimage e.measurableEmbedding
        (s := Set.Ioo 0 Real.pi ×ˢ Set.Ioo (-Real.pi) 0)
        (f := fun p : ℝ × ℝ ↦ Q (sphericalPoint r p.1 p.2) * Real.sin p.1)).mpr hsub_neg
      rw [hpre] at hcomp
      refine hcomp.congr_fun (fun p _ ↦ ?_) (measurableSet_Ioo.prod measurableSet_Ioo)
      dsimp only [Function.comp_def]
      rw [he_app]
      dsimp only
      rw [show p.2 + -2 * Real.pi = p.2 - 2 * Real.pi by ring,
        ← periodic_sphericalPoint_right r p.1 (p.2 - 2 * Real.pi), sub_add_cancel]
  exact radialPart3D_perturbation_eq_zero hmed hη hr hQ_int

/-- Vanishing of the pairing $\int_{B_R} Q(x) \varphi(x)^2\,dx$ for any radial mode
$\varphi(x) = \varphi_{\mathrm{rad}}(\|x\|)$ when `radialPart3D Q r = 0` for almost every
$r \in (0, R)$. -/
theorem integral_perturbation_mul_radial_sq_3D_eq_zero {R : ℝ} (_hR : 0 < R)
    {Q : EuclideanSpace ℝ (Fin 3) → ℝ} (hQ : MemLp (fun x ↦ (Q x : ℂ)) ⊤ (measureBall 3 R))
    (hQ_mean : ∀ᵐ r ∂volume.restrict (Set.Ioo 0 R), radialPart3D Q r = 0)
    {φ : Lp ℂ 2 (measureBall 3 R)} {φRad : ℝ → ℂ}
    (hφ_rad : ∀ᵐ x ∂measureBall 3 R, φ x = φRad ‖x‖) :
    ∫ x, (Q x : ℂ) * φ x ^ 2 ∂measureBall 3 R = 0 := by
  have hcongr : (∫ x, (Q x : ℂ) * φ x ^ 2 ∂measureBall 3 R) =
      ∫ x, (Q x : ℂ) * (φRad ‖x‖) ^ 2 ∂measureBall 3 R :=
    integral_congr_ae (hφ_rad.mono fun x hx ↦ by dsimp only; rw [hx])
  rw [hcongr]
  have hint_ball : IntegrableOn (fun x ↦ (Q x : ℂ) * (φRad ‖x‖) ^ 2) (domainBall 3 R) volume := by
    rw [IntegrableOn, ← measureBall_def]
    refine ((Lp.memLp (mulBoundedCLM (measureBall 3 R) (fun x ↦ (Q x : ℂ)) hQ φ)).integrable_mul
      (Lp.memLp φ)).congr ?_
    filter_upwards [coeFn_mulBoundedCLM (measureBall 3 R) hQ φ, hφ_rad] with x hx1 hx2
    rw [Pi.mul_apply, hx1, hx2]; ring
  rw [measureBall_def, ← integral_indicator (measurableSet_domainBall 3 R)]
  have hint_vol : Integrable ((domainBall 3 R).indicator
      (fun x ↦ (Q x : ℂ) * (φRad ‖x‖) ^ 2)) volume :=
    hint_ball.integrable_indicator (measurableSet_domainBall 3 R)
  rw [integral_eq_spherical_euclideanFinThree hint_vol]
  have hIoc : (∫ r in Set.Ioi (0 : ℝ),
      (r ^ 2) • ∫ θ in (0 : ℝ)..Real.pi,
        (Real.sin θ) • ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (domainBall 3 R).indicator (fun x ↦ (Q x : ℂ) * (φRad ‖x‖) ^ 2)
            (sphericalPoint r θ φ)) =
      ∫ r in Set.Ioc (0 : ℝ) R,
        (r ^ 2) • ∫ θ in (0 : ℝ)..Real.pi,
          (Real.sin θ) • ∫ φ in (0 : ℝ)..(2 * Real.pi),
            (domainBall 3 R).indicator (fun x ↦ (Q x : ℂ) * (φRad ‖x‖) ^ 2)
              (sphericalPoint r θ φ) := by
    rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
    refine integral_congr_ae (.of_forall fun r ↦ ?_)
    by_cases hr0 : 0 < r
    · by_cases hrR : r ≤ R
      · simp [Set.mem_Ioi.mpr hr0, Set.mem_Ioc.mpr ⟨hr0, hrR⟩]
      · have hnot : r ∉ Set.Ioc (0 : ℝ) R := fun h ↦ hrR h.2
        have hzero : (∫ θ in (0 : ℝ)..Real.pi,
            (Real.sin θ) • ∫ φ in (0 : ℝ)..(2 * Real.pi),
              (domainBall 3 R).indicator (fun x ↦ (Q x : ℂ) * (φRad ‖x‖) ^ 2)
                (sphericalPoint r θ φ)) = 0 := by
          have hfn : ∀ θ, (Real.sin θ) • ∫ φ in (0 : ℝ)..(2 * Real.pi),
              (domainBall 3 R).indicator (fun x ↦ (Q x : ℂ) * (φRad ‖x‖) ^ 2)
                (sphericalPoint r θ φ) = 0 := fun θ ↦ by
            have hφ0 : ∀ φ, (domainBall 3 R).indicator (fun x ↦ (Q x : ℂ) * (φRad ‖x‖) ^ 2)
                (sphericalPoint r θ φ) = 0 := fun φ ↦ by
              refine Set.indicator_of_notMem ?_ _
              rw [mem_domainBall_iff, norm_sphericalPoint_of_nonneg hr0.le]
              exact fun hlt ↦ hrR hlt.le
            simp [hφ0]
          simp [hfn]
        have hzero' : (r ^ 2) • ∫ θ in (0 : ℝ)..Real.pi,
            (Real.sin θ) • ∫ φ in (0 : ℝ)..(2 * Real.pi),
              (domainBall 3 R).indicator (fun x ↦ (Q x : ℂ) * (φRad ‖x‖) ^ 2)
                (sphericalPoint r θ φ) = 0 := by rw [hzero, smul_zero]
        rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hr0), Set.indicator_of_notMem hnot, hzero']
    · simp [hr0]
  rw [hIoc, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_eq_zero_of_ae_eq_zero ((ae_restrict_iff' measurableSet_Ioo).mp ?_)
  have hmem_r : ∀ᵐ r ∂volume.restrict (Set.Ioo 0 R), r ∈ Set.Ioo 0 R :=
    ae_restrict_mem measurableSet_Ioo
  filter_upwards [hmem_r, hQ_mean] with r hr hmean
  have hinner : (∫ θ in (0 : ℝ)..Real.pi,
      (Real.sin θ) • ∫ φ in (0 : ℝ)..(2 * Real.pi),
        (domainBall 3 R).indicator (fun x ↦ (Q x : ℂ) * (φRad ‖x‖) ^ 2)
          (sphericalPoint r θ φ)) =
      (φRad r) ^ 2 * Complex.ofReal (4 * Real.pi * radialPart3D Q r) := by
    have h1 : (∫ θ in (0 : ℝ)..Real.pi,
        (Real.sin θ) • ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (domainBall 3 R).indicator (fun x ↦ (Q x : ℂ) * (φRad ‖x‖) ^ 2)
            (sphericalPoint r θ φ)) =
        ∫ θ in (0 : ℝ)..Real.pi,
          (φRad r) ^ 2 *
            Complex.ofReal ((∫ φ in (0 : ℝ)..(2 * Real.pi), Q (sphericalPoint r θ φ)) *
              Real.sin θ) := by
      refine intervalIntegral.integral_congr fun θ _ ↦ ?_
      have hφ_int : (∫ φ in (0 : ℝ)..(2 * Real.pi),
          (domainBall 3 R).indicator (fun x ↦ (Q x : ℂ) * (φRad ‖x‖) ^ 2)
            (sphericalPoint r θ φ)) =
          (φRad r) ^ 2 *
            Complex.ofReal (∫ φ in (0 : ℝ)..(2 * Real.pi), Q (sphericalPoint r θ φ)) := by
        have h2 : (∫ φ in (0 : ℝ)..(2 * Real.pi),
            (domainBall 3 R).indicator (fun x ↦ (Q x : ℂ) * (φRad ‖x‖) ^ 2)
              (sphericalPoint r θ φ)) =
            ∫ φ in (0 : ℝ)..(2 * Real.pi), (φRad r) ^ 2 * (Q (sphericalPoint r θ φ) : ℂ) := by
          refine intervalIntegral.integral_congr fun φ _ ↦ ?_
          have hmem : sphericalPoint r θ φ ∈ domainBall 3 R := by
            rw [mem_domainBall_iff, norm_sphericalPoint_of_nonneg hr.1.le]; exact hr.2
          rw [Set.indicator_of_mem hmem, norm_sphericalPoint_of_nonneg hr.1.le]; ring
        rw [h2, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      rw [hφ_int, Complex.real_smul, Complex.ofReal_mul]
      ring
    rw [h1, intervalIntegral.integral_const_mul, radialPart3D_def, intervalIntegral.integral_ofReal]
    push_cast
    have hpi : (4 * (Real.pi : ℂ)) ≠ 0 := mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    field_simp [hpi]
  rw [hinner, hmean]; simp

/-- Vanishing of the first-order spectral correction Eq. (15) on radial modes in
$d = 3$ for a weakly non-radial medium $q = q_{\mathrm{rad}}(\|x\|) + \eta Q$ with $\eta \ne 0$:
since $Q$ has zero spherical mean on almost every sphere, $\mu = 0$ whenever $\varphi$ is radial
and $\int_{B_R} q_{\mathrm{rad}}(\|x\|)\varphi(x)^2\,dx \ne 0$. -/
theorem firstOrder_spectral_correction_3D_eq_zero_of_radial {k R η : ℝ} (hk : 0 < k) (hR : 0 < R)
    {q Q : EuclideanSpace ℝ (Fin 3) → ℝ} {qRad : ℝ → ℝ}
    (hmed : IsWeaklyNonRadialMedium3D R q qRad η Q) (hη : η ≠ 0)
    {hqRad : MemLp (fun x : EuclideanSpace ℝ (Fin 3) ↦ (qRad ‖x‖ : ℂ)) ⊤ (measureBall 3 R)}
    {hQ : MemLp (fun x ↦ (Q x : ℂ)) ⊤ (measureBall 3 R)}
    {lam μ : ℂ} {φ ψ : Lp ℂ 2 (measureBall 3 R)} {φRad : ℝ → ℂ}
    (hφ : ((k : ℂ) ^ 2 • volumePotential3D k R hk hR (fun x ↦ (qRad ‖x‖ : ℂ)) hqRad) φ =
      lam • φ)
    (hφ_rad : ∀ᵐ x ∂measureBall 3 R, φ x = φRad ‖x‖)
    (habc : SatisfiesFirstOrderPerturbation3D k R hk hR qRad hqRad Q hQ lam μ φ ψ)
    (hden : (∫ x, (qRad ‖x‖ : ℂ) * φ x ^ 2 ∂measureBall 3 R) ≠ 0) :
    μ = 0 := by
  rw [firstOrder_spectral_correction_3D hk hR hφ habc hden,
    integral_perturbation_mul_radial_sq_3D_eq_zero hR hQ
      (ae_radialPart3D_perturbation_eq_zero hmed hη) hφ_rad,
    zero_div, mul_zero]

end Papers.arxiv_2610_23428
