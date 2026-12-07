module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Csillag, Rodrigo Schuller, Pedro
   Dall'Antonia, Leonidas Guibas, Luiz Velho, Tiago Novello, "Functional Gradient Descent with
   Adaptive Representations", arXiv:2606.16926, https://arxiv.org/abs/2606.16926v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_16926.RadianceFields

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Closed-Form Functional Gradient of Radiance Field Photometric Loss

This module formalizes Proposition A.3 (Section 4.3 and Appendix A.1.4, `main.tex:969–984`) of
Daniel Csillag, Rodrigo Schuller, Pedro Dall'Antonia, Leonidas Guibas, Luiz Velho, and Tiago
Novello, *Functional Gradient Descent with Adaptive Representations* (`arXiv:2606.16926v1`), under
standard Lean axioms.

## Main declarations

* `antialiasedColorDiff`, `cameraFrustumWeight`, `radianceGradSigmaFun`, `radianceGradColorFun`,
  `radianceGradL2`: antialiased pixel residual $\widetilde{D}_{\sigma, c}(x; i)$, frustum Jacobian
  weight $a_i(x)$, pointwise density and spherical-RKHS color functional gradients, and bundled
  $L^2(\Omega)$ Riesz gradient representative.
* `integrableOn_radianceGradSigmaFun`, `integrableOn_radianceGradColorFun`: Bochner integrability
  of the closed-form functional gradients on $\Omega$.
* `differentiable_radianceLoss`, `fderiv_radianceLoss_eq_integral`, `fderiv_radianceLoss_eq_inner`:
  Fréchet differentiability of `radianceLoss` on `RadianceLInfty Ω HS`, volumetric integral
  representation of the Fréchet derivative, and Hilbert-space Riesz inner-product representation
  in `RadianceL2 Ω HS`.

## Source correspondence

* `main.tex` (`arXiv:2606.16926v1`):
  * Section 4.3 Eq. (10) (`main.tex:519–545`) and Appendix A.1.4 Proposition A.3
    (`main.tex:969–1454`): `antialiasedColorDiff`, `cameraFrustumWeight`, `radianceGradSigmaFun`,
    `radianceGradColorFun`, `radianceGradL2`, `differentiable_radianceLoss`,
    `fderiv_radianceLoss_eq_integral`, `fderiv_radianceLoss_eq_inner`.

## Formalization Notes

Proposition A.3 (`main.tex:969–984`) in `arXiv:2606.16926v1` states Fréchet differentiability of
the photometric loss on $L^2(\Omega)$ assuming only non-empty support of $\widetilde{k}$. Here
Fréchet differentiability and the volumetric integral derivative are proved on `RadianceLInfty Ω HS`
under `Integrable k_tilde volume` and continuous spherical kernel `hKer` (e.g., spherical harmonics,
`main.tex:535`), and the $L^2(\Omega)$ Riesz gradient representation `fderiv_radianceLoss_eq_inner`
is proved under `MemLp k_tilde 2 volume` and `volume Ω ≠ ⊤` (satisfied by any compact
$\Omega \subset \mathbb{R}^3$, `main.tex:961`), with counterexamples on $L^2(\Omega)$ and
$L^1 \setminus L^2$ filters in `RadianceCounterexample`.
-/

public section
noncomputable section

open Asymptotics ContinuousLinearMap Filter Matrix MeasureTheory Real Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2606_16926

/-! ### Closed-form gradient objects -/

section GradientDefs

variable {HS : Type*} [NormedAddCommGroup HS] [InnerProductSpace ℝ HS] [RKHS ℝ HS UnitSphere2 ℝ]

/-- Antialiased color difference $\widetilde{D}_{\sigma, c}(x; i) := \sum_{j=1}^P
(\widetilde{R}_{\sigma, c}(p_{i,j}) - Y_{i,j})\,\widetilde{k}(p(x; i) - p_{i,j}) \in \mathbb{R}^3$
for camera `cam`. -/
def antialiasedColorDiff (Ω : Set Space3) {P : ℕ} (cam : PinholeCamera)
    (k_tilde : PixelPlane → ℝ) (b : RGBVec) (t_near t_far : ℝ)
    (pixels_i : Fin P → PixelPlane) (targets_i : Fin P → RGBVec)
    (σc : RadianceLInfty Ω HS) (x : Space3) : RGBVec :=
  ∑ j : Fin P, k_tilde (cameraPixel cam x - pixels_i j) •
    (antialiasedRenderLInfty Ω cam k_tilde b t_near t_far σc (pixels_i j) - targets_i j)

/-- Definitional unfolding of `antialiasedColorDiff`. -/
theorem antialiasedColorDiff_def (Ω : Set Space3) {P : ℕ} (cam : PinholeCamera)
    (k_tilde : PixelPlane → ℝ) (b : RGBVec) (t_near t_far : ℝ) (pixels_i : Fin P → PixelPlane)
    (targets_i : Fin P → RGBVec) (σc : RadianceLInfty Ω HS) (x : Space3) :
    antialiasedColorDiff Ω cam k_tilde b t_near t_far pixels_i targets_i σc x =
      ∑ j : Fin P, k_tilde (cameraPixel cam x - pixels_i j) •
        (antialiasedRenderLInfty Ω cam k_tilde b t_near t_far σc (pixels_i j) - targets_i j)
    := by rfl

/-- Channel evaluation of `antialiasedColorDiff`. -/
@[simp, grind =]
theorem antialiasedColorDiff_apply (Ω : Set Space3) {P : ℕ} (cam : PinholeCamera)
    (k_tilde : PixelPlane → ℝ) (b : RGBVec) (t_near t_far : ℝ) (pixels_i : Fin P → PixelPlane)
    (targets_i : Fin P → RGBVec) (σc : RadianceLInfty Ω HS) (x : Space3) (k : Fin 3) :
    antialiasedColorDiff Ω cam k_tilde b t_near t_far pixels_i targets_i σc x k =
      ∑ j : Fin P, (antialiasedRenderLInfty Ω cam k_tilde b t_near t_far σc (pixels_i j) k -
        targets_i j k) * k_tilde (cameraPixel cam x - pixels_i j) := by
  rw [antialiasedColorDiff_def Ω cam, piLp_sum_fin_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mul_comm]

/-- Camera frustum Jacobian weight $a_i(x) := \mathbf{1}_{[t_{\mathrm{near}}, t_{\mathrm{far}}]}
(t(x; i)) \cdot \frac{f_i^2}{P\,t(x; i)^2\,\lvert\det A_i\rvert}$. -/
def cameraFrustumWeight (P : ℕ) (cam : PinholeCamera) (t_near t_far : ℝ) (x : Space3) : ℝ :=
  (Set.Icc t_near t_far).indicator
    (fun d ↦ cam.focal ^ 2 / ((P : ℝ) * d ^ 2 * |cam.transform.det|)) (cameraDepth cam x)

/-- Definitional unfolding of `cameraFrustumWeight`. -/
theorem cameraFrustumWeight_def (P : ℕ) (cam : PinholeCamera) (t_near t_far : ℝ) (x : Space3) :
    cameraFrustumWeight P cam t_near t_far x = (Set.Icc t_near t_far).indicator
      (fun d ↦ cam.focal ^ 2 / ((P : ℝ) * d ^ 2 * |cam.transform.det|)) (cameraDepth cam x)
    := by rfl

private lemma cameraFrustumWeight_eq (P : ℕ) (cam : PinholeCamera) (t_near t_far : ℝ) (x : Space3) :
    cameraFrustumWeight P cam t_near t_far x =
      (1 / (P : ℝ)) * (cam.focal ^ 2 / |cam.transform.det|) *
        (Set.Icc t_near t_far).indicator (fun _ ↦ 1 / cameraDepth cam x ^ 2)
          (cameraDepth cam x) := by
  rw [cameraFrustumWeight_def]
  by_cases hx : cameraDepth cam x ∈ Set.Icc t_near t_far
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; simp only [div_eq_mul_inv, mul_inv]; ring
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]

/-- Pointwise density functional gradient $\nabla_\sigma L(\sigma, c)(x)$, extending fields by zero
outside $\Omega$ along rays. -/
def radianceGradSigmaFun (Ω : Set Space3) {N P : ℕ} (cams : Fin N → PinholeCamera)
    (k_tilde : PixelPlane → ℝ) (b : RGBVec) (t_near t_far : ℝ)
    (pixels : Fin N → Fin P → PixelPlane) (targets : Fin N → Fin P → RGBVec)
    (σc : RadianceLInfty Ω HS) (x : Space3) : ℝ :=
  let σ_ext : Space3 → ℝ := Ω.indicator (σc.1 : Space3 → ℝ)
  let c_ext : Space3 → RGBSpherical HS := Ω.indicator (σc.2 : Space3 → RGBSpherical HS)
  (1 / (N : ℝ)) * ∑ i : Fin N, cameraFrustumWeight P (cams i) t_near t_far x * ∑ k : Fin 3,
    antialiasedColorDiff Ω (cams i) k_tilde b t_near t_far (pixels i) (targets i) σc x k *
      (transmittance σ_ext (cameraRay (cams i) (cameraPixel (cams i) x)) t_near
          (cameraDepth (cams i) x) * ((c_ext x k : HS) (cameraUnitDir (cams i) x)) -
        (volumeRender σ_ext c_ext b t_near t_far (cameraRay (cams i) (cameraPixel (cams i) x))
            (cameraUnitDir (cams i) x) k -
          prefixVolumeRender σ_ext c_ext t_near (cameraDepth (cams i) x)
            (cameraRay (cams i) (cameraPixel (cams i) x)) (cameraUnitDir (cams i) x) k))

/-- Definitional unfolding of `radianceGradSigmaFun`. -/
theorem radianceGradSigmaFun_def (Ω : Set Space3) {N P : ℕ} (cams : Fin N → PinholeCamera)
    (k_tilde : PixelPlane → ℝ) (b : RGBVec) (t_near t_far : ℝ)
    (pixels : Fin N → Fin P → PixelPlane) (targets : Fin N → Fin P → RGBVec)
    (σc : RadianceLInfty Ω HS) (x : Space3) :
    radianceGradSigmaFun Ω cams k_tilde b t_near t_far pixels targets σc x =
      let σ_ext : Space3 → ℝ := Ω.indicator (σc.1 : Space3 → ℝ)
      let c_ext : Space3 → RGBSpherical HS := Ω.indicator (σc.2 : Space3 → RGBSpherical HS)
      (1 / (N : ℝ)) * ∑ i : Fin N, cameraFrustumWeight P (cams i) t_near t_far x * ∑ k : Fin 3,
        antialiasedColorDiff Ω (cams i) k_tilde b t_near t_far (pixels i) (targets i) σc x k *
          (transmittance σ_ext (cameraRay (cams i) (cameraPixel (cams i) x)) t_near
              (cameraDepth (cams i) x) * ((c_ext x k : HS) (cameraUnitDir (cams i) x)) -
            (volumeRender σ_ext c_ext b t_near t_far (cameraRay (cams i) (cameraPixel (cams i) x))
                (cameraUnitDir (cams i) x) k -
              prefixVolumeRender σ_ext c_ext t_near (cameraDepth (cams i) x)
                (cameraRay (cams i) (cameraPixel (cams i) x)) (cameraUnitDir (cams i) x) k)) := by
  unfold radianceGradSigmaFun; rfl

/-- Pointwise view-dependent color functional gradient $\nabla_c L(\sigma, c)(x) \in
[\mathcal{H}^{\mathbb{S}}]^3$, extending fields by zero outside $\Omega$ along rays. -/
def radianceGradColorFun (Ω : Set Space3) [CompleteSpace HS] {N P : ℕ}
    (cams : Fin N → PinholeCamera) (k_tilde : PixelPlane → ℝ) (b : RGBVec) (t_near t_far : ℝ)
    (pixels : Fin N → Fin P → PixelPlane) (targets : Fin N → Fin P → RGBVec)
    (σc : RadianceLInfty Ω HS) (x : Space3) : RGBSpherical HS :=
  let σ_ext : Space3 → ℝ := Ω.indicator (σc.1 : Space3 → ℝ)
  WithLp.toLp 2 fun k : Fin 3 ↦ (1 / (N : ℝ)) • ∑ i : Fin N,
    (cameraFrustumWeight P (cams i) t_near t_far x *
      antialiasedColorDiff Ω (cams i) k_tilde b t_near t_far (pixels i) (targets i) σc x k *
      transmittance σ_ext (cameraRay (cams i) (cameraPixel (cams i) x)) t_near
        (cameraDepth (cams i) x) * σ_ext x) • RKHS.kerFun HS (cameraUnitDir (cams i) x) 1

/-- Channel evaluation of `radianceGradColorFun` in `HS`. -/
@[simp, grind =]
theorem radianceGradColorFun_apply (Ω : Set Space3) [CompleteSpace HS] {N P : ℕ}
    (cams : Fin N → PinholeCamera) (k_tilde : PixelPlane → ℝ) (b : RGBVec) (t_near t_far : ℝ)
    (pixels : Fin N → Fin P → PixelPlane) (targets : Fin N → Fin P → RGBVec)
    (σc : RadianceLInfty Ω HS) (x : Space3) (k : Fin 3) :
    radianceGradColorFun Ω cams k_tilde b t_near t_far pixels targets σc x k =
      (1 / (N : ℝ)) • ∑ i : Fin N,
        (cameraFrustumWeight P (cams i) t_near t_far x *
          antialiasedColorDiff Ω (cams i) k_tilde b t_near t_far (pixels i) (targets i) σc x k *
          transmittance (Ω.indicator (σc.1 : Space3 → ℝ))
            (cameraRay (cams i) (cameraPixel (cams i) x)) t_near (cameraDepth (cams i) x) *
          Ω.indicator (σc.1 : Space3 → ℝ) x) • RKHS.kerFun HS (cameraUnitDir (cams i) x) 1 := by
  unfold radianceGradColorFun; rfl

end GradientDefs

/-! ### Auxiliary measurability, Fubini, and Taylor estimates -/

private lemma integrable_sub_right_pixel {k_tilde : PixelPlane → ℝ}
    (hk : Integrable k_tilde volume) (p : PixelPlane) :
    Integrable (fun p' : PixelPlane ↦ k_tilde (p' - p)) volume := by
  simpa only [Function.comp_def, sub_eq_add_neg] using
    (measurePreserving_add_right (volume : Measure PixelPlane) (-p)).integrable_comp_of_integrable
      hk

private lemma abs_exp_sub_one_le {R x : ℝ} (hR : 0 ≤ R) (hx : |x| ≤ R) :
    |Real.exp x - 1| ≤ Real.exp R * |x| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := Real.exp) (f' := Real.exp)
    (s := Set.Icc (-R) R) (C := Real.exp R)
    (fun u _ ↦ (Real.hasDerivAt_exp u).hasDerivWithinAt)
    (fun u hu ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos u)]; exact Real.exp_le_exp.mpr hu.2)
    (convex_Icc (-R) R) ⟨by linarith, hR⟩ (abs_le.mp hx)
  simpa only [Real.exp_zero, sub_zero, Real.norm_eq_abs] using h

private lemma abs_exp_sub_one_sub_le {R x : ℝ} (hR : 0 ≤ R) (hx : |x| ≤ R) :
    |Real.exp x - 1 - x| ≤ Real.exp R * x ^ 2 := by
  let φ : ℝ → ℝ := fun u ↦ Real.exp u - 1 - u
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := φ)
    (f' := fun u ↦ Real.exp u - 1) (s := Set.Icc (-|x|) |x|) (C := Real.exp R * |x|)
    (fun u _ ↦ (((Real.hasDerivAt_exp u).sub_const 1).sub (hasDerivAt_id u)).hasDerivWithinAt)
    (fun u hu ↦ by
      rw [Real.norm_eq_abs]
      exact (abs_exp_sub_one_le hR ((abs_le.mpr hu).trans hx)).trans
        (mul_le_mul_of_nonneg_left (abs_le.mpr hu) (Real.exp_pos R).le))
    (convex_Icc (-|x|) |x|) ⟨neg_nonpos.mpr (abs_nonneg x), abs_nonneg x⟩ (abs_le.mp le_rfl)
  have h0 : φ 0 = 0 := by simp [φ]
  rw [h0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h.trans_eq (by rw [mul_assoc, ← sq_abs]; ring)

private lemma setIntegral_Icc_split {a t b : ℝ} (hat : a ≤ t) (htb : t ≤ b) {f : ℝ → ℝ}
    (hf : IntegrableOn f (Set.Icc a b) volume) :
    (∫ s in Set.Icc a b, f s) - ∫ s in Set.Icc a t, f s = ∫ s in Set.Icc t b, f s := by
  have hf_at := hf.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_right htb))
  have hf_tb := hf.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left hat))
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← Set.Ioc_union_Ioc_eq_Ioc hat htb,
    setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc hf_at hf_tb]; ring

private lemma setIntegral_mul_setIntegral_Icc_swap {a b : ℝ} {F G : ℝ → ℝ}
    (hF : IntegrableOn F (Set.Icc a b) volume) (hG : IntegrableOn G (Set.Icc a b) volume) :
    ∫ t in Set.Icc a b, F t * (∫ s in Set.Icc a t, G s) =
      ∫ t in Set.Icc a b, (∫ s in Set.Icc t b, F s) * G t := by
  let μ : Measure ℝ := volume.restrict (Set.Icc a b)
  let T : Set (ℝ × ℝ) := {ts : ℝ × ℝ | ts.2 ≤ ts.1}
  let H : ℝ × ℝ → ℝ := T.indicator fun ts ↦ F ts.1 * G ts.2
  have hH : Integrable H (μ.prod μ) :=
    (Integrable.mul_prod hF hG).indicator (measurableSet_le measurable_snd measurable_fst)
  have hLHS : ∫ t in Set.Icc a b, F t * (∫ s in Set.Icc a t, G s) = ∫ ts, H ts ∂(μ.prod μ) := by
    rw [integral_prod H hH]; refine setIntegral_congr_fun measurableSet_Icc fun t ht ↦ ?_
    have hSlice : (fun s ↦ H (t, s)) = (Set.Iic t).indicator fun s ↦ F t * G s := by
      ext s; by_cases hst : s ≤ t <;> simp [H, T, hst]
    have hInter : Set.Iic t ∩ Set.Icc a b = Set.Icc a t := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iic]
      exact ⟨fun ⟨hst, ⟨has, _⟩⟩ ↦ ⟨has, hst⟩, fun ⟨has, hst⟩ ↦ ⟨hst, ⟨has, hst.trans ht.2⟩⟩⟩
    rw [hSlice, integral_indicator measurableSet_Iic,
      Measure.restrict_restrict measurableSet_Iic, hInter, integral_const_mul]
  have hRHS : ∫ s in Set.Icc a b, (∫ t in Set.Icc s b, F t) * G s = ∫ ts, H ts ∂(μ.prod μ) := by
    rw [integral_prod_symm H hH]; refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    have hSlice : (fun t ↦ H (t, s)) = (Set.Ici s).indicator fun t ↦ F t * G s := by
      ext t; by_cases hst : s ≤ t <;> simp [H, T, hst]
    have hInter : Set.Ici s ∩ Set.Icc a b = Set.Icc s b := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ici]
      exact ⟨fun ⟨hst, ⟨_, htb⟩⟩ ↦ ⟨hst, htb⟩, fun ⟨hst, htb⟩ ↦ ⟨hst, ⟨hs.1.trans hst, htb⟩⟩⟩
    rw [hSlice, integral_indicator measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici, hInter, integral_mul_const]
  exact hLHS.trans hRHS.symm

private lemma stronglyMeasurable_transmittance_param {α : Type*} [MeasurableSpace α]
    {σ : Space3 → ℝ} (hσ : StronglyMeasurable σ) (γ : α → ℝ → Space3)
    (hγ : Measurable fun as : α × ℝ ↦ γ as.1 as.2) {d : α → ℝ} (hd : Measurable d) (t_near : ℝ) :
    StronglyMeasurable fun a : α ↦ transmittance σ (γ a) t_near (d a) := by
  have hInt := stronglyMeasurable_setIntegral_Icc
    (measurable_const : Measurable fun _ : α ↦ t_near) hd (hσ.comp_measurable hγ)
  simp_rw [transmittance_def]; exact Real.continuous_exp.comp_stronglyMeasurable hInt.neg

private lemma stronglyMeasurable_prefixVolumeRender_param {α HS : Type*} [MeasurableSpace α]
    [NormedAddCommGroup HS] [InnerProductSpace ℝ HS] [CompleteSpace HS] [RKHS ℝ HS UnitSphere2 ℝ]
    (hKer : Continuous (fun q : UnitSphere2 × UnitSphere2 ↦ RKHS.kernel HS q.1 q.2))
    {σ : Space3 → ℝ} {c : Space3 → RGBSpherical HS} (hσ : StronglyMeasurable σ)
    (hc : StronglyMeasurable c) (γ : α → ℝ → Space3)
    (hγ : Measurable fun as : α × ℝ ↦ γ as.1 as.2) {ω : α → UnitSphere2} (hω : Measurable ω)
    {d : α → ℝ} (hd : Measurable d) (t_near : ℝ) (k : Fin 3) :
    StronglyMeasurable fun a : α ↦ prefixVolumeRender σ c t_near (d a) (γ a) (ω a) k := by
  have hT_prod := stronglyMeasurable_transmittance_param hσ (fun as u ↦ γ as.1 u)
    (hγ.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)) measurable_snd t_near
  have hc_eval : StronglyMeasurable fun as : α × ℝ ↦ ((c (γ as.1 as.2) k : HS) (ω as.1)) :=
    (continuous_rkhs_eval HS hKer).comp_stronglyMeasurable
      (((hω.comp measurable_fst).stronglyMeasurable).prodMk
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ HS) k).comp_stronglyMeasurable
          (hc.comp_measurable hγ)))
  simp_rw [prefixVolumeRender_apply]
  exact stronglyMeasurable_setIntegral_Icc (measurable_const : Measurable fun _ : α ↦ t_near) hd
    ((hT_prod.mul (hσ.comp_measurable hγ)).mul hc_eval)

private lemma stronglyMeasurable_ray_eval {HS : Type*} [NormedAddCommGroup HS]
    [InnerProductSpace ℝ HS] [CompleteSpace HS] [RKHS ℝ HS UnitSphere2 ℝ]
    (hKer : Continuous (fun q : UnitSphere2 × UnitSphere2 ↦ RKHS.kernel HS q.1 q.2))
    {c : Space3 → RGBSpherical HS} (hc : StronglyMeasurable c) {γ : ℝ → Space3}
    (hγ : Measurable γ) (ω : UnitSphere2) (k : Fin 3) :
    StronglyMeasurable fun t : ℝ ↦ ((c (γ t) k : HS) ω) :=
  (continuous_rkhs_eval HS hKer).comp_stronglyMeasurable
    (stronglyMeasurable_const.prodMk ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ HS)
      k).comp_stronglyMeasurable (hc.comp_measurable hγ)))

private lemma measurable_cameraRay_pixel (cam : PinholeCamera) :
    Measurable fun xs : Space3 × ℝ ↦ cameraRay cam (cameraPixel cam xs.1) xs.2 :=
  (continuous_cameraRay cam).measurable.comp ((measurable_cameraPixel cam).prodMap measurable_id)

/-! ### Per-pixel channel gradient kernels and closed-form gradient integrability -/

section GradientTheorems

variable {Ω : Set Space3} {HS : Type*} [NormedAddCommGroup HS] [InnerProductSpace ℝ HS]
  [CompleteSpace HS] [RKHS ℝ HS UnitSphere2 ℝ]

omit [CompleteSpace HS] in
private lemma ae_frustum_ray_eq_boundedLpRep (hΩ : MeasurableSet Ω) {cam : PinholeCamera}
    (hf : cam.focal ≠ 0) (hdet : cam.transform.det ≠ 0) {t_near t_far : ℝ} (ht_near : 0 < t_near)
    (b : RGBVec) (σc : RadianceLInfty Ω HS) :
    ∀ᵐ x ∂volume, cameraDepth cam x ∈ Set.Icc t_near t_far →
      transmittance (Ω.indicator (σc.1 : Space3 → ℝ))
          (cameraRay cam (cameraPixel cam x)) t_near (cameraDepth cam x) =
        transmittance (boundedLpRep Ω σc.1)
          (cameraRay cam (cameraPixel cam x)) t_near (cameraDepth cam x) ∧
      volumeRender (Ω.indicator (σc.1 : Space3 → ℝ))
          (Ω.indicator (σc.2 : Space3 → RGBSpherical HS)) b t_near t_far
          (cameraRay cam (cameraPixel cam x)) (cameraUnitDir cam x) =
        volumeRender (boundedLpRep Ω σc.1) (boundedLpRep Ω σc.2) b t_near t_far
          (cameraRay cam (cameraPixel cam x)) (cameraUnitDir cam x) ∧
      prefixVolumeRender (Ω.indicator (σc.1 : Space3 → ℝ))
          (Ω.indicator (σc.2 : Space3 → RGBSpherical HS)) t_near (cameraDepth cam x)
          (cameraRay cam (cameraPixel cam x)) (cameraUnitDir cam x) =
        prefixVolumeRender (boundedLpRep Ω σc.1) (boundedLpRep Ω σc.2)
          t_near (cameraDepth cam x) (cameraRay cam (cameraPixel cam x)) (cameraUnitDir cam x) := by
  have hray_σ := ae_ray_of_ae_space3 hf hdet ht_near (t_far := t_far)
    (boundedLpRep_ae_eq hΩ σc.1).symm
  have hray_c := ae_ray_of_ae_space3 hf hdet ht_near (t_far := t_far)
    (boundedLpRep_ae_eq hΩ σc.2).symm
  have hPix : ∀ᵐ p' ∂volume, ∀ t ∈ Set.Icc t_near t_far, ∀ ω : UnitSphere2,
      transmittance (Ω.indicator (σc.1 : Space3 → ℝ)) (cameraRay cam p') t_near t =
        transmittance (boundedLpRep Ω σc.1) (cameraRay cam p') t_near t ∧
      volumeRender (Ω.indicator (σc.1 : Space3 → ℝ))
          (Ω.indicator (σc.2 : Space3 → RGBSpherical HS)) b t_near t_far (cameraRay cam p') ω =
        volumeRender (boundedLpRep Ω σc.1) (boundedLpRep Ω σc.2) b t_near t_far
          (cameraRay cam p') ω ∧
      prefixVolumeRender (Ω.indicator (σc.1 : Space3 → ℝ))
          (Ω.indicator (σc.2 : Space3 → RGBSpherical HS)) t_near t (cameraRay cam p') ω =
        prefixVolumeRender (boundedLpRep Ω σc.1) (boundedLpRep Ω σc.2) t_near t
          (cameraRay cam p') ω := by
    filter_upwards [hray_σ, hray_c] with p' hpσ hpc t ht ω
    have hT_sub : ∀ u ∈ Set.Icc t_near t_far,
        transmittance (Ω.indicator (σc.1 : Space3 → ℝ)) (cameraRay cam p') t_near u =
          transmittance (boundedLpRep Ω σc.1) (cameraRay cam p') t_near u := fun u hu ↦ by
      rw [transmittance_def, transmittance_def]; congr 2
      exact setIntegral_congr_ae measurableSet_Icc ((ae_restrict_iff' measurableSet_Icc).mp
        (hpσ.filter_mono (ae_mono (Measure.restrict_mono (Set.Icc_subset_Icc_right hu.2) le_rfl))))
    have hPre_sub : ∀ u ∈ Set.Icc t_near t_far,
        prefixVolumeRender (Ω.indicator (σc.1 : Space3 → ℝ))
            (Ω.indicator (σc.2 : Space3 → RGBSpherical HS)) t_near u (cameraRay cam p') ω =
          prefixVolumeRender (boundedLpRep Ω σc.1) (boundedLpRep Ω σc.2) t_near u
            (cameraRay cam p') ω := fun u hu ↦ by
      ext k; simp only [prefixVolumeRender_apply]; refine setIntegral_congr_ae measurableSet_Icc ?_
      have hpσ_u := (ae_restrict_iff' measurableSet_Icc).mp
        (hpσ.filter_mono (ae_mono (Measure.restrict_mono (Set.Icc_subset_Icc_right hu.2) le_rfl)))
      have hpc_u := (ae_restrict_iff' measurableSet_Icc).mp
        (hpc.filter_mono (ae_mono (Measure.restrict_mono (Set.Icc_subset_Icc_right hu.2) le_rfl)))
      filter_upwards [hpσ_u, hpc_u] with s hsσ hsc hsIcc
      rw [hT_sub s ⟨hsIcc.1, hsIcc.2.trans hu.2⟩, hsσ hsIcc, hsc hsIcc]
    have htf : t_near ≤ t_far := ht.1.trans ht.2
    exact ⟨hT_sub t ht, by rw [volumeRender_def, volumeRender_def, hPre_sub t_far ⟨htf, le_rfl⟩,
      hT_sub t_far ⟨htf, le_rfl⟩], hPre_sub t ht⟩
  filter_upwards [ae_frustum_of_ae_pixel hf hdet ht_near (t_far := t_far) hPix] with x hx hxIcc
  exact hx hxIcc (cameraDepth cam x) hxIcc (cameraUnitDir cam x)

private lemma memLp_one_frustum_indicator_kernel {cam : PinholeCamera} (hf : cam.focal ≠ 0)
    (hdet : cam.transform.det ≠ 0) {t_near : ℝ} (t_far : ℝ) (ht_near : 0 < t_near)
    (p_ij : PixelPlane) {k_tilde : PixelPlane → ℝ} (hk : Integrable k_tilde volume) :
    MemLp (fun x : Space3 ↦ (Set.Icc t_near t_far).indicator (fun _ ↦ 1 / cameraDepth cam x ^ 2)
      (cameraDepth cam x) * k_tilde (cameraPixel cam x - p_ij)) 1 volume := by
  rw [memLp_one_iff_integrable]
  have h1 : Integrable (fun pt : PixelPlane × ℝ ↦ (1 : ℝ) * k_tilde (pt.1 - p_ij))
      (volume.prod (volume.restrict (Set.Icc t_near t_far))) := by
    simpa only [mul_comm (1 : ℝ)] using
      (integrable_sub_right_pixel hk p_ij).mul_prod (integrableOn_const (by simp))
  exact ((camera_frustum_integrable_iff hf hdet ht_near p_ij k_tilde (fun _ ↦ 1)).mp h1).congr
    (Eventually.of_forall fun x ↦ by ring)

private lemma memLp_two_frustum_indicator_kernel {cam : PinholeCamera} (hf : cam.focal ≠ 0)
    (hdet : cam.transform.det ≠ 0) {t_near : ℝ} (t_far : ℝ) (ht_near : 0 < t_near)
    (p_ij : PixelPlane) {k_tilde : PixelPlane → ℝ} (hk : Integrable k_tilde volume)
    (hk2 : MemLp k_tilde 2 volume) :
    MemLp (fun x : Space3 ↦ (Set.Icc t_near t_far).indicator (fun _ ↦ 1 / cameraDepth cam x ^ 2)
      (cameraDepth cam x) * k_tilde (cameraPixel cam x - p_ij)) 2 volume := by
  have hMeas := (memLp_one_frustum_indicator_kernel hf hdet t_far ht_near p_ij
    hk).aestronglyMeasurable
  have hSq1 : Integrable (fun pt : PixelPlane × ℝ ↦ (1 : ℝ) * k_tilde (pt.1 - p_ij) ^ 2)
      (volume.prod (volume.restrict (Set.Icc t_near t_far))) := by
    simpa only [mul_comm (1 : ℝ)] using
      (integrable_sub_right_pixel hk2.integrable_sq p_ij).mul_prod (integrableOn_const (by simp))
  have hSq2 := (camera_frustum_integrable_iff hf hdet ht_near p_ij
    (fun q ↦ k_tilde q ^ 2) (fun _ ↦ 1)).mp hSq1
  refine (memLp_two_iff_integrable_sq hMeas).mpr
    ((hSq2.const_mul (1 / t_near ^ 2)).mono' (hMeas.pow 2) (Eventually.of_forall fun x ↦ ?_))
  rw [Real.norm_eq_abs, abs_sq]
  by_cases hx : cameraDepth cam x ∈ Set.Icc t_near t_far
  · rw [Set.indicator_of_mem hx]
    have h_inv : 1 / cameraDepth cam x ^ 2 ≤ 1 / t_near ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos ht_near) (pow_le_pow_left₀ ht_near.le hx.1 2)
    calc _ = (1 / cameraDepth cam x ^ 2) * (1 / cameraDepth cam x ^ 2) *
            k_tilde (cameraPixel cam x - p_ij) ^ 2 := by ring
      _ ≤ (1 / t_near ^ 2) * (1 / cameraDepth cam x ^ 2) *
            k_tilde (cameraPixel cam x - p_ij) ^ 2 := by gcongr
      _ = _ := by ring
  · rw [Set.indicator_of_notMem hx]; simp

private def pixelChannelGradSigma (cam : PinholeCamera) (k_tilde : PixelPlane → ℝ) (b : RGBVec)
    (t_near t_far : ℝ) (p_ij : PixelPlane) (σ₀ : Space3 → ℝ) (c₀ : Space3 → RGBSpherical HS)
    (k : Fin 3) (x : Space3) : ℝ :=
  (cam.focal ^ 2 / |cam.transform.det|) *
    ((Set.Icc t_near t_far).indicator (fun _ ↦ 1 / cameraDepth cam x ^ 2) (cameraDepth cam x) *
      (transmittance σ₀ (cameraRay cam (cameraPixel cam x)) t_near (cameraDepth cam x) *
          ((c₀ x k : HS) (cameraUnitDir cam x)) -
        (volumeRender σ₀ c₀ b t_near t_far
            (cameraRay cam (cameraPixel cam x)) (cameraUnitDir cam x) k -
          prefixVolumeRender σ₀ c₀ t_near (cameraDepth cam x)
            (cameraRay cam (cameraPixel cam x)) (cameraUnitDir cam x) k)) *
      k_tilde (cameraPixel cam x - p_ij))

private def pixelChannelGradColor (cam : PinholeCamera) (k_tilde : PixelPlane → ℝ)
    (t_near t_far : ℝ) (p_ij : PixelPlane) (σ₀ : Space3 → ℝ) (x : Space3) : HS :=
  ((cam.focal ^ 2 / |cam.transform.det|) *
    ((Set.Icc t_near t_far).indicator (fun _ ↦ 1 / cameraDepth cam x ^ 2) (cameraDepth cam x) *
      (transmittance σ₀ (cameraRay cam (cameraPixel cam x)) t_near (cameraDepth cam x) * σ₀ x) *
      k_tilde (cameraPixel cam x - p_ij))) • RKHS.kerFun HS (cameraUnitDir cam x) 1

private lemma memLp_pixelChannelGradSigma (hΩ : MeasurableSet Ω)
    (hKer : Continuous (fun q : UnitSphere2 × UnitSphere2 ↦ RKHS.kernel HS q.1 q.2))
    {cam : PinholeCamera} {k_tilde : PixelPlane → ℝ} (b : RGBVec) {t_near t_far : ℝ}
    (ht_le : t_near ≤ t_far) (p_ij : PixelPlane) (σc : RadianceLInfty Ω HS) (k : Fin 3)
    {p : ℝ≥0∞} (hBase : MemLp (fun x : Space3 ↦
      (Set.Icc t_near t_far).indicator (fun _ ↦ 1 / cameraDepth cam x ^ 2) (cameraDepth cam x) *
        k_tilde (cameraPixel cam x - p_ij)) p volume) :
    MemLp (pixelChannelGradSigma cam k_tilde b t_near t_far p_ij
      (boundedLpRep Ω σc.1) (boundedLpRep Ω σc.2) k) p volume := by
  obtain ⟨M_K, hMK0, hMK⟩ := exists_bound_kerFun HS hKer
  let σ₀ := boundedLpRep Ω σc.1; let c₀ := boundedLpRep Ω σc.2
  have hσ₀_meas := stronglyMeasurable_boundedLpRep hΩ σc.1
  have hc₀_meas := stronglyMeasurable_boundedLpRep hΩ σc.2
  let rayX : Space3 → ℝ → Space3 := fun x s ↦ cameraRay cam (cameraPixel cam x) s
  have hRayX := measurable_cameraRay_pixel cam
  have hc_eval : StronglyMeasurable fun x : Space3 ↦ ((c₀ x k : HS) (cameraUnitDir cam x)) :=
    (continuous_rkhs_eval HS hKer).comp_stronglyMeasurable
      (((measurable_cameraUnitDir cam).stronglyMeasurable).prodMk
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ HS) k).comp_stronglyMeasurable hc₀_meas))
  have hVol_meas : StronglyMeasurable fun x : Space3 ↦
      volumeRender σ₀ c₀ b t_near t_far (rayX x) (cameraUnitDir cam x) k := by
    simp only [volumeRender_apply]
    exact (stronglyMeasurable_prefixVolumeRender_param hKer hσ₀_meas hc₀_meas rayX hRayX
      (measurable_cameraUnitDir cam) (measurable_const : Measurable fun _ : Space3 ↦ t_far)
      t_near k).add ((stronglyMeasurable_transmittance_param hσ₀_meas rayX hRayX
        (measurable_const : Measurable fun _ : Space3 ↦ t_far) t_near).mul_const (b k))
  have hFacMeas : StronglyMeasurable fun x : Space3 ↦
      transmittance σ₀ (rayX x) t_near (cameraDepth cam x) * ((c₀ x k : HS) (cameraUnitDir cam x)) -
      (volumeRender σ₀ c₀ b t_near t_far (rayX x) (cameraUnitDir cam x) k -
        prefixVolumeRender σ₀ c₀ t_near (cameraDepth cam x) (rayX x) (cameraUnitDir cam x) k) :=
    ((stronglyMeasurable_transmittance_param hσ₀_meas rayX hRayX
      (continuous_cameraDepth cam).measurable t_near).mul hc_eval).sub
      (hVol_meas.sub (stronglyMeasurable_prefixVolumeRender_param hKer hσ₀_meas hc₀_meas rayX
        hRayX (measurable_cameraUnitDir cam) (continuous_cameraDepth cam).measurable t_near k))
  let T_max : ℝ := Real.exp (‖σc.1‖ * (t_far - t_near))
  let B : ℝ := T_max * (M_K * ‖σc.2‖) +
    ((T_max * ‖σc.1‖ * (M_K * ‖σc.2‖) * (t_far - t_near) + T_max * |b k|) +
      T_max * ‖σc.1‖ * (M_K * ‖σc.2‖) * (t_far - t_near))
  let C : ℝ := (cam.focal ^ 2 / |cam.transform.det|) * B
  refine (hBase.norm.const_mul C).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
  · refine ((hBase.aestronglyMeasurable.mul hFacMeas.aestronglyMeasurable).const_mul
      (cam.focal ^ 2 / |cam.transform.det|)).congr (Eventually.of_forall fun x ↦ by
        dsimp only [pixelChannelGradSigma, rayX, Pi.mul_apply]; ring)
  · rw [Real.norm_eq_abs, pixelChannelGradSigma]
    by_cases hx : cameraDepth cam x ∈ Set.Icc t_near t_far
    · have hc_nonneg : 0 ≤ cam.focal ^ 2 / |cam.transform.det| := by positivity
      have h1 : |transmittance σ₀ (rayX x) t_near (cameraDepth cam x) *
          ((c₀ x k : HS) (cameraUnitDir cam x))| ≤ T_max * (M_K * ‖σc.2‖) := by
        rw [abs_mul, abs_of_pos (transmittance_pos _ _ _ _)]
        exact mul_le_mul
          (transmittance_le_exp_mul (norm_boundedLpRep_le σc.1) (norm_nonneg _) _ ht_le hx.2)
          ((norm_rkhs_apply_le hMK (c₀ x k) _).trans (mul_le_mul_of_nonneg_left
            ((PiLp.norm_apply_le (c₀ x) k).trans (norm_boundedLpRep_le σc.2 x)) hMK0))
          (abs_nonneg _) (Real.exp_pos _).le
      have hFB : |transmittance σ₀ (rayX x) t_near (cameraDepth cam x) *
            ((c₀ x k : HS) (cameraUnitDir cam x)) -
          (volumeRender σ₀ c₀ b t_near t_far (rayX x) (cameraUnitDir cam x) k -
            prefixVolumeRender σ₀ c₀ t_near (cameraDepth cam x) (rayX x)
              (cameraUnitDir cam x) k)| ≤ B :=
        ((abs_sub _ _).trans (add_le_add le_rfl (abs_sub _ _))).trans
          (add_le_add h1 (add_le_add
            (abs_volumeRender_le hMK0 hMK (norm_nonneg σc.1) (norm_nonneg σc.2)
              (norm_boundedLpRep_le σc.1) (norm_boundedLpRep_le σc.2) b ht_le (rayX x) _ k)
            (abs_prefixVolumeRender_le hMK0 hMK (norm_nonneg σc.1) (norm_nonneg σc.2)
              (norm_boundedLpRep_le σc.1) (norm_boundedLpRep_le σc.2) ht_le hx.2 (rayX x) _ k)))
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hc_nonneg, Real.norm_eq_abs, abs_mul]
      calc _ ≤ (cam.focal ^ 2 / |cam.transform.det|) *
              (|(Set.Icc t_near t_far).indicator (fun _ ↦ 1 / cameraDepth cam x ^ 2)
                  (cameraDepth cam x)| * B * |k_tilde (cameraPixel cam x - p_ij)|) := by gcongr
        _ = _ := by dsimp only [C]; ring
    · rw [Set.indicator_of_notMem hx]; simp

private lemma memLp_pixelChannelGradColor (hΩ : MeasurableSet Ω)
    (hKer : Continuous (fun q : UnitSphere2 × UnitSphere2 ↦ RKHS.kernel HS q.1 q.2))
    {cam : PinholeCamera} {k_tilde : PixelPlane → ℝ}
    {t_near t_far : ℝ} (ht_le : t_near ≤ t_far) (p_ij : PixelPlane)
    (σc : RadianceLInfty Ω HS) {p : ℝ≥0∞}
    (hBase : MemLp (fun x : Space3 ↦
      (Set.Icc t_near t_far).indicator (fun _ ↦ 1 / cameraDepth cam x ^ 2) (cameraDepth cam x) *
        k_tilde (cameraPixel cam x - p_ij)) p volume) :
    MemLp (pixelChannelGradColor (HS := HS) cam k_tilde t_near t_far p_ij
      (boundedLpRep Ω σc.1)) p volume := by
  obtain ⟨M_K, _, hMK⟩ := exists_bound_kerFun HS hKer
  let σ₀ := boundedLpRep Ω σc.1
  have hσ₀_meas := stronglyMeasurable_boundedLpRep hΩ σc.1
  have hT_meas := stronglyMeasurable_transmittance_param hσ₀_meas
    (fun x s ↦ cameraRay cam (cameraPixel cam x) s) (measurable_cameraRay_pixel cam)
    (continuous_cameraDepth cam).measurable t_near
  have hKerVec : StronglyMeasurable fun x : Space3 ↦ RKHS.kerFun HS (cameraUnitDir cam x) 1 :=
    (((RKHS.continuous_kernel_iff_continuous_kerFun HS).mp hKer).clm_apply
      continuous_const).stronglyMeasurable.comp_measurable (measurable_cameraUnitDir cam)
  let T_max : ℝ := Real.exp (‖σc.1‖ * (t_far - t_near))
  let C : ℝ := (cam.focal ^ 2 / |cam.transform.det|) * T_max * ‖σc.1‖ * M_K
  refine (hBase.norm.const_mul C).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
  · refine (((hBase.aestronglyMeasurable.mul (hT_meas.mul hσ₀_meas).aestronglyMeasurable).const_mul
      (cam.focal ^ 2 / |cam.transform.det|)).congr (Eventually.of_forall fun x ↦ by
        dsimp only [Pi.mul_apply]; ring)).smul hKerVec.aestronglyMeasurable
  · rw [pixelChannelGradColor, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hx : cameraDepth cam x ∈ Set.Icc t_near t_far
    · have hc_nonneg : 0 ≤ cam.focal ^ 2 / |cam.transform.det| := by positivity
      have hTd := transmittance_le_exp_mul (norm_boundedLpRep_le σc.1) (norm_nonneg _)
        (cameraRay cam (cameraPixel cam x)) ht_le hx.2
      have hσx : |σ₀ x| ≤ ‖σc.1‖ := norm_boundedLpRep_le σc.1 x
      have hKx : ‖RKHS.kerFun HS (cameraUnitDir cam x) 1‖ ≤ M_K := hMK _
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg hc_nonneg,
        abs_of_pos (transmittance_pos _ _ _ _), abs_mul]
      have hT0 : 0 ≤ T_max := (Real.exp_pos _).le
      calc _ = (cam.focal ^ 2 / |cam.transform.det|) *
              transmittance σ₀ (cameraRay cam (cameraPixel cam x)) t_near (cameraDepth cam x) *
              |σ₀ x| * ‖RKHS.kerFun HS (cameraUnitDir cam x) 1‖ *
              (|(Set.Icc t_near t_far).indicator (fun _ ↦ 1 / cameraDepth cam x ^ 2)
                (cameraDepth cam x)| * |k_tilde (cameraPixel cam x - p_ij)|) := by ring
        _ ≤ C * _ := by dsimp only [C]; gcongr
    · rw [Set.indicator_of_notMem hx]; simp

omit [CompleteSpace HS] in
private lemma radianceGradSigmaFun_ae_eq_sum (hΩ : MeasurableSet Ω) {N P : ℕ}
    {cams : Fin N → PinholeCamera} (hf : ∀ i, (cams i).focal ≠ 0)
    (hdet : ∀ i, ((cams i).transform).det ≠ 0) (k_tilde : PixelPlane → ℝ) (b : RGBVec)
    {t_near : ℝ} (t_far : ℝ) (ht_near : 0 < t_near) (pixels : Fin N → Fin P → PixelPlane)
    (targets : Fin N → Fin P → RGBVec) (σc : RadianceLInfty Ω HS) :
    radianceGradSigmaFun Ω cams k_tilde b t_near t_far pixels targets σc =ᵐ[volume.restrict Ω]
      fun x : Space3 ↦
        (1 / (N : ℝ)) * ∑ i : Fin N, (1 / (P : ℝ)) * ∑ j : Fin P, ∑ k : Fin 3,
          (antialiasedRenderLInfty Ω (cams i) k_tilde b t_near t_far σc (pixels i j) k -
            targets i j k) * pixelChannelGradSigma (cams i) k_tilde b t_near t_far (pixels i j)
              (boundedLpRep Ω σc.1) (boundedLpRep Ω σc.2) k x := by
  have hRays := ae_all_iff.mpr fun i : Fin N ↦ ae_restrict_of_ae (s := Ω)
    (ae_frustum_ray_eq_boundedLpRep hΩ (hf i) (hdet i) ht_near (t_far := t_far) b σc)
  filter_upwards [hRays, boundedLpRep_ae_eq_restrict hΩ σc.2, ae_restrict_mem hΩ]
    with x hxRays hxc hxΩ
  rw [radianceGradSigmaFun_def]; dsimp only; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxd : cameraDepth (cams i) x ∈ Set.Icc t_near t_far
  · obtain ⟨hT_eq, hV_eq, hP_eq⟩ := hxRays i hxd
    have hc_ext : Ω.indicator (σc.2 : Space3 → RGBSpherical HS) x = boundedLpRep Ω σc.2 x := by
      rw [Set.indicator_of_mem hxΩ, hxc]
    rw [cameraFrustumWeight_eq, hT_eq, hV_eq, hP_eq, hc_ext]
    simp_rw [antialiasedColorDiff_apply, pixelChannelGradSigma, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  · have hw0 : cameraFrustumWeight P (cams i) t_near t_far x = 0 := by
      rw [cameraFrustumWeight_def, Set.indicator_of_notMem hxd]
    simp [hw0, pixelChannelGradSigma, Set.indicator_of_notMem hxd]

private lemma radianceGradColorFun_apply_ae_eq_sum (hΩ : MeasurableSet Ω) {N P : ℕ}
    {cams : Fin N → PinholeCamera} (hf : ∀ i, (cams i).focal ≠ 0)
    (hdet : ∀ i, ((cams i).transform).det ≠ 0) (k_tilde : PixelPlane → ℝ) (b : RGBVec)
    {t_near : ℝ} (t_far : ℝ) (ht_near : 0 < t_near) (pixels : Fin N → Fin P → PixelPlane)
    (targets : Fin N → Fin P → RGBVec) (σc : RadianceLInfty Ω HS) (k : Fin 3) :
    (fun x : Space3 ↦ radianceGradColorFun Ω cams k_tilde b t_near t_far pixels targets σc x k)
      =ᵐ[volume.restrict Ω]
      fun x : Space3 ↦
        (1 / (N : ℝ)) • ∑ i : Fin N, (1 / (P : ℝ)) • ∑ j : Fin P,
          (antialiasedRenderLInfty Ω (cams i) k_tilde b t_near t_far σc (pixels i j) k -
            targets i j k) • pixelChannelGradColor (HS := HS) (cams i) k_tilde t_near t_far
              (pixels i j) (boundedLpRep Ω σc.1) x := by
  have hRays := ae_all_iff.mpr fun i : Fin N ↦ ae_restrict_of_ae (s := Ω)
    (ae_frustum_ray_eq_boundedLpRep hΩ (hf i) (hdet i) ht_near (t_far := t_far) b σc)
  filter_upwards [hRays, boundedLpRep_ae_eq_restrict hΩ σc.1, ae_restrict_mem hΩ]
    with x hxRays hxσ hxΩ
  rw [radianceGradColorFun_apply]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hxd : cameraDepth (cams i) x ∈ Set.Icc t_near t_far
  · obtain ⟨hT_eq, _, _⟩ := hxRays i hxd
    have hσ_ext : Ω.indicator (σc.1 : Space3 → ℝ) x = boundedLpRep Ω σc.1 x := by
      rw [Set.indicator_of_mem hxΩ, hxσ]
    rw [cameraFrustumWeight_eq, hT_eq, hσ_ext, antialiasedColorDiff_apply]
    simp_rw [pixelChannelGradColor, Finset.mul_sum, Finset.sum_mul, Finset.sum_smul,
      Finset.smul_sum, smul_smul]
    exact Finset.sum_congr rfl fun j _ ↦ by congr 1; ring
  · have hw0 : cameraFrustumWeight P (cams i) t_near t_far x = 0 := by
      rw [cameraFrustumWeight_def, Set.indicator_of_notMem hxd]
    simp [hw0, pixelChannelGradColor, Set.indicator_of_notMem hxd]

private lemma memLp_radianceGradSigmaFun (hΩ : MeasurableSet Ω)
    (hKer : Continuous (fun q : UnitSphere2 × UnitSphere2 ↦ RKHS.kernel HS q.1 q.2)) {N P : ℕ}
    {cams : Fin N → PinholeCamera} (hf : ∀ i, (cams i).focal ≠ 0)
    (hdet : ∀ i, ((cams i).transform).det ≠ 0) {k_tilde : PixelPlane → ℝ} (b : RGBVec)
    {t_near t_far : ℝ} (ht_near : 0 < t_near) (ht_le : t_near ≤ t_far)
    (pixels : Fin N → Fin P → PixelPlane) (targets : Fin N → Fin P → RGBVec)
    (σc : RadianceLInfty Ω HS) {p : ℝ≥0∞}
    (hBase : ∀ i j, MemLp (fun x : Space3 ↦
      (Set.Icc t_near t_far).indicator (fun _ ↦ 1 / cameraDepth (cams i) x ^ 2)
        (cameraDepth (cams i) x) * k_tilde (cameraPixel (cams i) x - pixels i j)) p volume) :
    MemLp (radianceGradSigmaFun Ω cams k_tilde b t_near t_far pixels targets σc) p
      (volume.restrict Ω) :=
  MemLp.ae_eq (radianceGradSigmaFun_ae_eq_sum hΩ hf hdet k_tilde b t_far ht_near pixels targets
    σc).symm (MemLp.const_mul (memLp_sum_fin Finset.univ fun i _ ↦ MemLp.const_mul
      (memLp_sum_fin Finset.univ fun j _ ↦ memLp_sum_fin Finset.univ fun k _ ↦
        ((memLp_pixelChannelGradSigma hΩ hKer b ht_le (pixels i j) σc k (hBase i j)).restrict
          Ω).const_mul _) _) _)

private lemma memLp_radianceGradColorFun (hΩ : MeasurableSet Ω)
    (hKer : Continuous (fun q : UnitSphere2 × UnitSphere2 ↦ RKHS.kernel HS q.1 q.2)) {N P : ℕ}
    {cams : Fin N → PinholeCamera} (hf : ∀ i, (cams i).focal ≠ 0)
    (hdet : ∀ i, ((cams i).transform).det ≠ 0) {k_tilde : PixelPlane → ℝ} (b : RGBVec)
    {t_near t_far : ℝ} (ht_near : 0 < t_near) (ht_le : t_near ≤ t_far)
    (pixels : Fin N → Fin P → PixelPlane) (targets : Fin N → Fin P → RGBVec)
    (σc : RadianceLInfty Ω HS) {p : ℝ≥0∞}
    (hBase : ∀ i j, MemLp (fun x : Space3 ↦
      (Set.Icc t_near t_far).indicator (fun _ ↦ 1 / cameraDepth (cams i) x ^ 2)
        (cameraDepth (cams i) x) * k_tilde (cameraPixel (cams i) x - pixels i j)) p volume) :
    MemLp (radianceGradColorFun Ω cams k_tilde b t_near t_far pixels targets σc) p
      (volume.restrict Ω) :=
  memLp_piLpThree_of_apply fun k ↦ MemLp.ae_eq
    (radianceGradColorFun_apply_ae_eq_sum hΩ hf hdet k_tilde b t_far ht_near pixels targets σc
      k).symm (MemLp.const_smul (memLp_sum_fin Finset.univ fun i _ ↦ MemLp.const_smul
        (memLp_sum_fin Finset.univ fun j _ ↦
          ((memLp_pixelChannelGradColor hΩ hKer ht_le (pixels i j) σc (hBase i j)).restrict
            Ω).const_smul _) _) _)

/-- `radianceGradSigmaFun` is integrable on `Ω` under `Integrable k_tilde volume`. -/
theorem integrableOn_radianceGradSigmaFun (hΩ : MeasurableSet Ω)
    (hKer : Continuous (fun q : UnitSphere2 × UnitSphere2 ↦ RKHS.kernel HS q.1 q.2)) {N P : ℕ}
    {cams : Fin N → PinholeCamera} (hf : ∀ i, (cams i).focal ≠ 0)
    (hdet : ∀ i, ((cams i).transform).det ≠ 0) {k_tilde : PixelPlane → ℝ}
    (hk : Integrable k_tilde volume) (b : RGBVec) {t_near t_far : ℝ} (ht_near : 0 < t_near)
    (ht_le : t_near ≤ t_far) (pixels : Fin N → Fin P → PixelPlane)
    (targets : Fin N → Fin P → RGBVec) (σc : RadianceLInfty Ω HS) :
    IntegrableOn (radianceGradSigmaFun Ω cams k_tilde b t_near t_far pixels targets σc) Ω volume :=
  memLp_one_iff_integrable.mp (memLp_radianceGradSigmaFun hΩ hKer hf hdet b ht_near ht_le pixels
    targets σc fun i j ↦ memLp_one_frustum_indicator_kernel (hf i) (hdet i) t_far ht_near
      (pixels i j) hk)

/-- `radianceGradColorFun` is integrable on `Ω` under `Integrable k_tilde volume`. -/
theorem integrableOn_radianceGradColorFun (hΩ : MeasurableSet Ω)
    (hKer : Continuous (fun q : UnitSphere2 × UnitSphere2 ↦ RKHS.kernel HS q.1 q.2)) {N P : ℕ}
    {cams : Fin N → PinholeCamera} (hf : ∀ i, (cams i).focal ≠ 0)
    (hdet : ∀ i, ((cams i).transform).det ≠ 0) {k_tilde : PixelPlane → ℝ}
    (hk : Integrable k_tilde volume) (b : RGBVec) {t_near t_far : ℝ} (ht_near : 0 < t_near)
    (ht_le : t_near ≤ t_far) (pixels : Fin N → Fin P → PixelPlane)
    (targets : Fin N → Fin P → RGBVec) (σc : RadianceLInfty Ω HS) :
    IntegrableOn (radianceGradColorFun Ω cams k_tilde b t_near t_far pixels targets σc) Ω volume :=
  memLp_one_iff_integrable.mp (memLp_radianceGradColorFun hΩ hKer hf hdet b ht_near ht_le pixels
    targets σc fun i j ↦ memLp_one_frustum_indicator_kernel (hf i) (hdet i) t_far ht_near
      (pixels i j) hk)

/-- Bundled $L^2(\Omega)$ Riesz gradient representative $\nabla L_{\mathrm{CV}}(\sigma, c) \in
L^2(\Omega \to \mathbb{R}) \times L^2(\Omega \to [\mathcal{H}^{\mathbb{S}}]^3)$ when
`Integrable k_tilde volume` and `MemLp k_tilde 2 volume`. -/
def radianceGradL2 (hΩ : MeasurableSet Ω)
    (hKer : Continuous (fun q : UnitSphere2 × UnitSphere2 ↦ RKHS.kernel HS q.1 q.2)) {N P : ℕ}
    {cams : Fin N → PinholeCamera} (hf : ∀ i, (cams i).focal ≠ 0)
    (hdet : ∀ i, ((cams i).transform).det ≠ 0) {k_tilde : PixelPlane → ℝ}
    (hk : Integrable k_tilde volume) (hk2 : MemLp k_tilde 2 volume) (b : RGBVec)
    {t_near t_far : ℝ} (ht_near : 0 < t_near) (ht_le : t_near ≤ t_far)
    (pixels : Fin N → Fin P → PixelPlane) (targets : Fin N → Fin P → RGBVec)
    (σc : RadianceLInfty Ω HS) : RadianceL2 Ω HS :=
  let hBase := fun i j ↦
    memLp_two_frustum_indicator_kernel (hf i) (hdet i) t_far ht_near (pixels i j) hk hk2
  WithLp.toLp 2
    ((memLp_radianceGradSigmaFun hΩ hKer hf hdet b ht_near ht_le pixels targets σc hBase).toLp _,
     (memLp_radianceGradColorFun hΩ hKer hf hdet b ht_near ht_le pixels targets σc hBase).toLp _)

/-- The density component of `radianceGradL2` agrees a.e. on `Ω` with `radianceGradSigmaFun`. -/
theorem radianceGradL2_fst_ae (hΩ : MeasurableSet Ω)
    (hKer : Continuous (fun q : UnitSphere2 × UnitSphere2 ↦ RKHS.kernel HS q.1 q.2)) {N P : ℕ}
    {cams : Fin N → PinholeCamera} (hf : ∀ i, (cams i).focal ≠ 0)
    (hdet : ∀ i, ((cams i).transform).det ≠ 0) {k_tilde : PixelPlane → ℝ}
    (hk : Integrable k_tilde volume) (hk2 : MemLp k_tilde 2 volume) (b : RGBVec)
    {t_near t_far : ℝ} (ht_near : 0 < t_near) (ht_le : t_near ≤ t_far)
    (pixels : Fin N → Fin P → PixelPlane) (targets : Fin N → Fin P → RGBVec)
    (σc : RadianceLInfty Ω HS) :
    ((WithLp.ofLp (radianceGradL2 hΩ hKer hf hdet hk hk2 b ht_near ht_le pixels targets σc)).1 :
      Space3 → ℝ) =ᵐ[volume.restrict Ω]
      radianceGradSigmaFun Ω cams k_tilde b t_near t_far pixels targets σc :=
  MemLp.coeFn_toLp (memLp_radianceGradSigmaFun hΩ hKer hf hdet b ht_near ht_le pixels targets σc
    fun i j ↦ memLp_two_frustum_indicator_kernel (hf i) (hdet i) t_far ht_near (pixels i j) hk hk2)

/-- The color component of `radianceGradL2` agrees a.e. on `Ω` with `radianceGradColorFun`. -/
theorem radianceGradL2_snd_ae (hΩ : MeasurableSet Ω)
    (hKer : Continuous (fun q : UnitSphere2 × UnitSphere2 ↦ RKHS.kernel HS q.1 q.2)) {N P : ℕ}
    {cams : Fin N → PinholeCamera} (hf : ∀ i, (cams i).focal ≠ 0)
    (hdet : ∀ i, ((cams i).transform).det ≠ 0) {k_tilde : PixelPlane → ℝ}
    (hk : Integrable k_tilde volume) (hk2 : MemLp k_tilde 2 volume) (b : RGBVec)
    {t_near t_far : ℝ} (ht_near : 0 < t_near) (ht_le : t_near ≤ t_far)
    (pixels : Fin N → Fin P → PixelPlane) (targets : Fin N → Fin P → RGBVec)
    (σc : RadianceLInfty Ω HS) :
    ((WithLp.ofLp (radianceGradL2 hΩ hKer hf hdet hk hk2 b ht_near ht_le pixels targets σc)).2 :
      Space3 → RGBSpherical HS) =ᵐ[volume.restrict Ω]
      radianceGradColorFun Ω cams k_tilde b t_near t_far pixels targets σc :=
  MemLp.coeFn_toLp (memLp_radianceGradColorFun hΩ hKer hf hdet b ht_near ht_le pixels targets σc
    fun i j ↦ memLp_two_frustum_indicator_kernel (hf i) (hdet i) t_far ht_near (pixels i j) hk hk2)

/-! ### Fréchet differentiability of `antialiasedRenderLInfty` and `radianceLoss` -/

omit [CompleteSpace HS] [RKHS ℝ HS UnitSphere2 ℝ] in
private lemma integrable_pair_grad_apply (hΩ : MeasurableSet Ω) {gσ : Space3 → ℝ}
    {gc : Space3 → HS} (hgσ : Integrable gσ (volume.restrict Ω))
    (hgc : Integrable gc (volume.restrict Ω)) (v : RadianceLInfty Ω HS) (k : Fin 3) :
    Integrable (fun x : Space3 ↦ gσ x * v.1 x + ⟪gc x, v.2 x k⟫_ℝ) (volume.restrict Ω) := by
  refine Integrable.add ?_ ?_
  · refine (hgσ.norm.mul_const ‖v.1‖).mono'
      (hgσ.aestronglyMeasurable.mul (Lp.aestronglyMeasurable v.1)) ?_
    filter_upwards [boundedLpRep_ae_eq_restrict hΩ v.1] with x hxv
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, ← hxv]
    exact mul_le_mul_of_nonneg_left (norm_boundedLpRep_le v.1 x) (abs_nonneg _)
  · have hv2k : AEStronglyMeasurable (fun x : Space3 ↦ (v.2 x k : HS)) (volume.restrict Ω) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ HS) k).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable v.2)
    refine (hgc.norm.mul_const ‖v.2‖).mono' (hgc.aestronglyMeasurable.inner hv2k) ?_
    filter_upwards [boundedLpRep_ae_eq_restrict hΩ v.2] with x hxv
    rw [← hxv]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((PiLp.norm_apply_le (boundedLpRep Ω v.2 x) k).trans (norm_boundedLpRep_le v.2 x))
      (norm_nonneg _))

private def renderChannelFDerivCLM (hΩ : MeasurableSet Ω)
    (hKer : Continuous (fun q : UnitSphere2 × UnitSphere2 ↦ RKHS.kernel HS q.1 q.2))
    {cam : PinholeCamera} (hf : cam.focal ≠ 0) (hdet : cam.transform.det ≠ 0)
    {k_tilde : PixelPlane → ℝ} (hk : Integrable k_tilde volume) (b : RGBVec)
    {t_near t_far : ℝ} (ht_near : 0 < t_near) (ht_le : t_near ≤ t_far)
    (p_ij : PixelPlane) (σc : RadianceLInfty Ω HS) (k : Fin 3) :
    RadianceLInfty Ω HS →L[ℝ] ℝ :=
  let gσ := pixelChannelGradSigma cam k_tilde b t_near t_far p_ij
    (boundedLpRep Ω σc.1) (boundedLpRep Ω σc.2) k
  let gc := pixelChannelGradColor (HS := HS) cam k_tilde t_near t_far p_ij (boundedLpRep Ω σc.1)
  have hBase := memLp_one_frustum_indicator_kernel hf hdet t_far ht_near p_ij hk
  have hgσ : Integrable gσ (volume.restrict Ω) :=
    (memLp_one_iff_integrable.mp (memLp_pixelChannelGradSigma hΩ hKer b ht_le p_ij σc k
      hBase)).restrict
  have hgc : Integrable gc (volume.restrict Ω) :=
    (memLp_one_iff_integrable.mp (memLp_pixelChannelGradColor hΩ hKer ht_le p_ij σc
      hBase)).restrict
  LinearMap.mkContinuous
    { toFun := fun v ↦ ∫ x in Ω, (gσ x * v.1 x + ⟪gc x, v.2 x k⟫_ℝ)
      map_add' := fun u v ↦ by
        rw [← integral_add (integrable_pair_grad_apply hΩ hgσ hgc u k)
          (integrable_pair_grad_apply hΩ hgσ hgc v k)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u.1 v.1, Lp.coeFn_add u.2 v.2] with x h1 h2
        rw [Prod.fst_add, Prod.snd_add, h1, h2, Pi.add_apply, Pi.add_apply, PiLp.add_apply,
          mul_add, inner_add_right]; ring
      map_smul' := fun r v ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul r v.1, Lp.coeFn_smul r v.2] with x h1 h2
        rw [Prod.smul_fst, Prod.smul_snd, h1, h2, Pi.smul_apply, Pi.smul_apply, PiLp.smul_apply,
          smul_eq_mul, inner_smul_right]; ring }
    ((∫ x in Ω, ‖gσ x‖) + ∫ x in Ω, ‖gc x‖)
    fun v ↦ by
      rw [LinearMap.coe_mk, AddHom.coe_mk]
      have hv1_le : ‖v.1‖ ≤ ‖v‖ := le_max_left ‖v.1‖ ‖v.2‖
      have hv2_le : ‖v.2‖ ≤ ‖v‖ := le_max_right ‖v.1‖ ‖v.2‖
      have hIntDom := (hgσ.norm.mul_const ‖v‖).add (hgc.norm.mul_const ‖v‖)
      calc ‖∫ x in Ω, (gσ x * v.1 x + ⟪gc x, v.2 x k⟫_ℝ)‖
          ≤ ∫ x in Ω, ‖gσ x * v.1 x + ⟪gc x, v.2 x k⟫_ℝ‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ω, (‖gσ x‖ * ‖v‖ + ‖gc x‖ * ‖v‖) := by
            refine integral_mono_ae (integrable_pair_grad_apply hΩ hgσ hgc v k).norm hIntDom ?_
            filter_upwards [boundedLpRep_ae_eq_restrict hΩ v.1,
              boundedLpRep_ae_eq_restrict hΩ v.2] with x hv1 hv2
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_mul, ← hv1]
              exact mul_le_mul_of_nonneg_left
                ((norm_boundedLpRep_le v.1 x).trans hv1_le) (norm_nonneg _)
            · rw [← hv2]
              exact (norm_inner_le_norm (𝕜 := ℝ) (gc x) (boundedLpRep Ω v.2 x k)).trans
                (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (boundedLpRep Ω v.2 x) k).trans
                  ((norm_boundedLpRep_le v.2 x).trans hv2_le)) (norm_nonneg _))
        _ = ((∫ x in Ω, ‖gσ x‖) + ∫ x in Ω, ‖gc x‖) * ‖v‖ := by
            rw [integral_add (hgσ.norm.mul_const ‖v‖) (hgc.norm.mul_const ‖v‖),
              integral_mul_const, integral_mul_const, ← add_mul]

private def rayDerivTerm (σ₀ : Space3 → ℝ) (c₀ : Space3 → RGBSpherical HS) (b : RGBVec)
    (t_near t_far : ℝ) (γ : ℝ → Space3) (ω : UnitSphere2) (k : Fin 3)
    (δσ : Space3 → ℝ) (δc : Space3 → RGBSpherical HS) : ℝ :=
  (∫ t in Set.Icc t_near t_far,
    transmittance σ₀ γ t_near t *
      (- (∫ s in Set.Icc t_near t, δσ (γ s)) * σ₀ (γ t) * ((c₀ (γ t) k : HS) ω) +
        δσ (γ t) * ((c₀ (γ t) k : HS) ω) + σ₀ (γ t) * ((δc (γ t) k : HS) ω))) -
    b k * transmittance σ₀ γ t_near t_far * ∫ s in Set.Icc t_near t_far, δσ (γ s)

private lemma integrableOn_ray_triple
    (hKer : Continuous (fun q : UnitSphere2 × UnitSphere2 ↦ RKHS.kernel HS q.1 q.2))
    {σ α_f : Space3 → ℝ} {c : Space3 → RGBSpherical HS}
    (hσ : StronglyMeasurable σ) (hα : StronglyMeasurable α_f) (hc : StronglyMeasurable c)
    {M_σ M_α M_c : ℝ} (hMσ0 : 0 ≤ M_σ) (hσ_le : ∀ x, |σ x| ≤ M_σ)
    (hα_le : ∀ x, |α_f x| ≤ M_α) (hc_le : ∀ x, ‖c x‖ ≤ M_c)
    {t_near t_far : ℝ} (ht_le : t_near ≤ t_far) {γ : ℝ → Space3} (hγ : Measurable γ)
    (ω : UnitSphere2) (k : Fin 3) :
    IntegrableOn (fun t : ℝ ↦ transmittance σ γ t_near t * α_f (γ t) * ((c (γ t) k : HS) ω))
      (Set.Icc t_near t_far) volume := by
  obtain ⟨M_K, hMK0, hMK⟩ := exists_bound_kerFun HS hKer
  have hT_meas := stronglyMeasurable_transmittance_param hσ (fun _ s ↦ γ s)
    (hγ.comp measurable_snd) measurable_id t_near
  refine integrableOn_Icc_of_bound (M := Real.exp (M_σ * (t_far - t_near)) * M_α * (M_K * M_c))
    ((hT_meas.mul (hα.comp_measurable hγ)).mul (stronglyMeasurable_ray_eval hKer hc hγ ω k))
    fun t ht ↦ ?_
  rw [abs_mul, abs_mul, abs_of_pos (transmittance_pos _ _ _ _)]
  have hTt := transmittance_le_exp_mul hσ_le hMσ0 γ ht_le ht.2
  have hαt := hα_le (γ t)
  have hct : |(c (γ t) k : HS) ω| ≤ M_K * M_c :=
    (norm_rkhs_apply_le hMK (c (γ t) k) ω).trans
      (mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le (c (γ t)) k).trans (hc_le (γ t))) hMK0)
  have hT0 : 0 ≤ Real.exp (M_σ * (t_far - t_near)) := (Real.exp_pos _).le
  have hMα0 : 0 ≤ M_α := (abs_nonneg _).trans hαt; gcongr

private lemma renderChannelFDerivCLM_eq_ray_integral (hΩ : MeasurableSet Ω)
    (hKer : Continuous (fun q : UnitSphere2 × UnitSphere2 ↦ RKHS.kernel HS q.1 q.2))
    {cam : PinholeCamera} (hf : cam.focal ≠ 0) (hdet : cam.transform.det ≠ 0)
    {k_tilde : PixelPlane → ℝ} (hk : Integrable k_tilde volume) (b : RGBVec)
    {t_near t_far : ℝ} (ht_near : 0 < t_near) (ht_le : t_near ≤ t_far)
    (p_ij : PixelPlane) (σc v : RadianceLInfty Ω HS) (k : Fin 3) :
    Integrable (fun p' : PixelPlane ↦
      k_tilde (p' - p_ij) * rayDerivTerm (boundedLpRep Ω σc.1) (boundedLpRep Ω σc.2) b
        t_near t_far (cameraRay cam p') (cameraRayUnitDir cam p') k
        (boundedLpRep Ω v.1) (boundedLpRep Ω v.2)) volume ∧
    renderChannelFDerivCLM hΩ hKer hf hdet hk b ht_near ht_le p_ij σc k v =
      ∫ p' : PixelPlane, k_tilde (p' - p_ij) *
        rayDerivTerm (boundedLpRep Ω σc.1) (boundedLpRep Ω σc.2) b t_near t_far
          (cameraRay cam p') (cameraRayUnitDir cam p') k
          (boundedLpRep Ω v.1) (boundedLpRep Ω v.2) := by
  obtain ⟨M_K, hMK0, hMK⟩ := exists_bound_kerFun HS hKer
  let σ₀ := boundedLpRep Ω σc.1; let c₀ := boundedLpRep Ω σc.2
  let δσ := boundedLpRep Ω v.1; let δc := boundedLpRep Ω v.2
  have hσ₀_meas := stronglyMeasurable_boundedLpRep hΩ σc.1
  have hc₀_meas := stronglyMeasurable_boundedLpRep hΩ σc.2
  have hδσ_meas := stronglyMeasurable_boundedLpRep hΩ v.1
  have hδc_meas := stronglyMeasurable_boundedLpRep hΩ v.2
  let g : Space3 → ℝ := fun x ↦
    (transmittance σ₀ (cameraRay cam (cameraPixel cam x)) t_near (cameraDepth cam x) *
        ((c₀ x k : HS) (cameraUnitDir cam x)) -
      (volumeRender σ₀ c₀ b t_near t_far
          (cameraRay cam (cameraPixel cam x)) (cameraUnitDir cam x) k -
        prefixVolumeRender σ₀ c₀ t_near (cameraDepth cam x)
          (cameraRay cam (cameraPixel cam x)) (cameraUnitDir cam x) k)) * δσ x +
    transmittance σ₀ (cameraRay cam (cameraPixel cam x)) t_near (cameraDepth cam x) *
      σ₀ x * ((δc x k : HS) (cameraUnitDir cam x))
  have hg_prod_int : Integrable
      (fun pt : PixelPlane × ℝ ↦ g (cameraRay cam pt.1 pt.2) * k_tilde (pt.1 - p_ij))
      (volume.prod (volume.restrict (Set.Icc t_near t_far))) := by
    have hBase := memLp_one_frustum_indicator_kernel hf hdet t_far ht_near p_ij hk
    have hgσ := memLp_one_iff_integrable.mp
      (memLp_pixelChannelGradSigma hΩ hKer b ht_le p_ij σc k hBase)
    have hgc := memLp_one_iff_integrable.mp
      (memLp_pixelChannelGradColor (HS := HS) hΩ hKer ht_le p_ij σc hBase)
    have hc_ne : cam.focal ^ 2 / |cam.transform.det| ≠ 0 :=
      div_ne_zero (pow_ne_zero 2 hf) (abs_ne_zero.mpr hdet)
    have h1 : Integrable (fun x : Space3 ↦ (cam.focal ^ 2 / |cam.transform.det|)⁻¹ *
        (pixelChannelGradSigma cam k_tilde b t_near t_far p_ij σ₀ c₀ k x * δσ x +
          ⟪pixelChannelGradColor (HS := HS) cam k_tilde t_near t_far p_ij σ₀ x,
            δc x k⟫_ℝ)) volume := by
      refine Integrable.const_mul (Integrable.add ?_ ?_) _
      · refine (hgσ.norm.mul_const ‖v.1‖).mono'
          (hgσ.aestronglyMeasurable.mul hδσ_meas.aestronglyMeasurable)
          (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (norm_boundedLpRep_le v.1 x) (abs_nonneg _))
      · have hδck : AEStronglyMeasurable (fun x : Space3 ↦ (δc x k : HS)) volume :=
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ HS) k).comp_stronglyMeasurable
            hδc_meas).aestronglyMeasurable
        refine (hgc.norm.mul_const ‖v.2‖).mono' (hgc.aestronglyMeasurable.inner hδck)
          (Eventually.of_forall fun x ↦ (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
            ((PiLp.norm_apply_le (δc x) k).trans (norm_boundedLpRep_le v.2 x)) (norm_nonneg _)))
    refine (camera_frustum_integrable_iff hf hdet ht_near p_ij k_tilde g).mpr
      (h1.congr (Eventually.of_forall fun x ↦ ?_))
    dsimp only [pixelChannelGradSigma, pixelChannelGradColor, g]
    rw [inner_smul_left, RCLike.conj_to_real, inner_kerFun_one_eq_apply]; field_simp [hc_ne]
  have hRayEq : ∀ p' : PixelPlane, ∫ t in Set.Icc t_near t_far, g (cameraRay cam p' t) =
      rayDerivTerm σ₀ c₀ b t_near t_far (cameraRay cam p') (cameraRayUnitDir cam p') k δσ δc := by
    intro p'; let γ := cameraRay cam p'; let ω := cameraRayUnitDir cam p'
    have hγ : Measurable γ :=
      (continuous_cameraRay cam).measurable.comp (measurable_const.prodMk measurable_id)
    let T_max : ℝ := Real.exp (‖σc.1‖ * (t_far - t_near))
    let F : ℝ → ℝ := fun s ↦ transmittance σ₀ γ t_near s * σ₀ (γ s) * ((c₀ (γ s) k : HS) ω)
    let G : ℝ → ℝ := fun s ↦ δσ (γ s)
    let Term1 : ℝ → ℝ := fun t ↦ transmittance σ₀ γ t_near t * δσ (γ t) * ((c₀ (γ t) k : HS) ω)
    let Term2 : ℝ → ℝ := fun t ↦ transmittance σ₀ γ t_near t * σ₀ (γ t) * ((δc (γ t) k : HS) ω)
    have hF_sm : StronglyMeasurable F :=
      ((stronglyMeasurable_transmittance_param hσ₀_meas (fun _ s ↦ γ s) (hγ.comp measurable_snd)
        measurable_id t_near).mul (hσ₀_meas.comp_measurable hγ)).mul
        (stronglyMeasurable_ray_eval hKer hc₀_meas hγ ω k)
    have hG_sm : StronglyMeasurable G := hδσ_meas.comp_measurable hγ
    have hF_bd : ∀ s ∈ Set.Icc t_near t_far, |F s| ≤ T_max * ‖σc.1‖ * (M_K * ‖σc.2‖) := by
      intro s hs; dsimp only [F]; rw [abs_mul, abs_mul, abs_of_pos (transmittance_pos _ _ _ _)]
      have hTs := transmittance_le_exp_mul (norm_boundedLpRep_le σc.1) (norm_nonneg _) γ ht_le hs.2
      have hσs : |σ₀ (γ s)| ≤ ‖σc.1‖ := norm_boundedLpRep_le σc.1 _
      have hcs : |(c₀ (γ s) k : HS) ω| ≤ M_K * ‖σc.2‖ :=
        (norm_rkhs_apply_le hMK (c₀ (γ s) k) ω).trans (mul_le_mul_of_nonneg_left
          ((PiLp.norm_apply_le (c₀ (γ s)) k).trans (norm_boundedLpRep_le σc.2 _)) hMK0)
      have hT0 : 0 ≤ T_max := (Real.exp_pos _).le; gcongr
    have hF_int : IntegrableOn F (Set.Icc t_near t_far) volume :=
      integrableOn_Icc_of_bound hF_sm hF_bd
    have hG_int : IntegrableOn G (Set.Icc t_near t_far) volume :=
      integrableOn_Icc_of_bound hG_sm fun s _ ↦ norm_boundedLpRep_le v.1 (γ s)
    have hTerm1_int : IntegrableOn Term1 (Set.Icc t_near t_far) volume :=
      integrableOn_ray_triple hKer hσ₀_meas hδσ_meas hc₀_meas (norm_nonneg _)
        (norm_boundedLpRep_le σc.1) (norm_boundedLpRep_le v.1) (norm_boundedLpRep_le σc.2)
        ht_le hγ ω k
    have hTerm2_int : IntegrableOn Term2 (Set.Icc t_near t_far) volume :=
      integrableOn_ray_triple hKer hσ₀_meas hσ₀_meas hδc_meas (norm_nonneg _)
        (norm_boundedLpRep_le σc.1) (norm_boundedLpRep_le σc.1) (norm_boundedLpRep_le v.2)
        ht_le hγ ω k
    have hSwap_int : IntegrableOn
        (fun t : ℝ ↦ F t * ∫ s in Set.Icc t_near t, G s) (Set.Icc t_near t_far) volume :=
      integrableOn_Icc_of_bound
        (M := (T_max * ‖σc.1‖ * (M_K * ‖σc.2‖)) * (‖v.1‖ * (t_far - t_near)))
        (hF_sm.mul (stronglyMeasurable_setIntegral_Icc
          (measurable_const : Measurable fun _ : ℝ ↦ t_near) measurable_id
          (hG_sm.comp_measurable measurable_snd))) fun t ht ↦ by
        rw [abs_mul, ← Real.norm_eq_abs (∫ _ in _, _)]
        refine mul_le_mul (hF_bd t ht) ((norm_setIntegral_le_of_norm_le_const (by simp) fun _ _ ↦
          norm_boundedLpRep_le v.1 _).trans (by
            rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1)]
            gcongr; exact ht.2)) (norm_nonneg _) (by positivity)
    have hTail_int : IntegrableOn
        (fun t : ℝ ↦ (∫ s in Set.Icc t t_far, F s) * G t) (Set.Icc t_near t_far) volume :=
      integrableOn_Icc_of_bound
        (M := (T_max * ‖σc.1‖ * (M_K * ‖σc.2‖)) * (t_far - t_near) * ‖v.1‖)
        ((stronglyMeasurable_setIntegral_Icc measurable_id
          (measurable_const : Measurable fun _ : ℝ ↦ t_far)
          (hF_sm.comp_measurable measurable_snd)).mul hG_sm) fun t ht ↦ by
        rw [abs_mul, ← Real.norm_eq_abs (∫ _ in _, _)]
        refine mul_le_mul ((norm_setIntegral_le_of_norm_le_const (by simp) fun s hs ↦ by
          simpa only [Real.norm_eq_abs] using hF_bd s ⟨ht.1.trans hs.1, hs.2⟩).trans (by
            rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.2)]
            have hpos : 0 ≤ T_max * ‖σc.1‖ * (M_K * ‖σc.2‖) := by positivity
            gcongr; exact ht.1)) (norm_boundedLpRep_le v.1 _) (abs_nonneg _)
          (mul_nonneg (by positivity) (sub_nonneg.mpr ht_le))
    have hCongr : ∫ t in Set.Icc t_near t_far, g (γ t) =
        ∫ t in Set.Icc t_near t_far, ((Term1 t + Term2 t) - (∫ s in Set.Icc t t_far, F s) * G t -
            (b k * transmittance σ₀ γ t_near t_far) * G t) :=
      setIntegral_congr_fun measurableSet_Icc fun t ht ↦ by
        have ht_pos : 0 < t := lt_of_lt_of_le ht_near ht.1
        dsimp only [g, Term1, Term2, F, G]
        rw [cameraDepth_cameraRay hdet p' t, cameraPixel_cameraRay hf hdet p' ht_pos.ne',
          cameraUnitDir_cameraRay_eq ht_pos, volumeRender_apply, prefixVolumeRender_apply,
          prefixVolumeRender_apply]
        have hSplit := setIntegral_Icc_split ht.1 ht.2 hF_int
        change (transmittance σ₀ γ t_near t * ((c₀ (γ t) k : HS) ω) -
              ((∫ s in Set.Icc t_near t_far, F s) + transmittance σ₀ γ t_near t_far * b k -
                ∫ s in Set.Icc t_near t, F s)) * δσ (γ t) +
            transmittance σ₀ γ t_near t * σ₀ (γ t) * ((δc (γ t) k : HS) ω) =
          transmittance σ₀ γ t_near t * δσ (γ t) * ((c₀ (γ t) k : HS) ω) +
            transmittance σ₀ γ t_near t * σ₀ (γ t) * ((δc (γ t) k : HS) ω) -
            (∫ s in Set.Icc t t_far, F s) * δσ (γ t) -
            b k * transmittance σ₀ γ t_near t_far * δσ (γ t)
        rw [← hSplit]; ring
    have hSum12 : IntegrableOn (fun t ↦ Term1 t + Term2 t) (Set.Icc t_near t_far) volume :=
      hTerm1_int.add hTerm2_int
    have hSub3 : IntegrableOn (fun t ↦ (Term1 t + Term2 t) - (∫ s in Set.Icc t t_far, F s) * G t)
        (Set.Icc t_near t_far) volume := hSum12.sub hTail_int
    rw [hCongr, integral_sub hSub3 (hG_int.const_mul _), integral_sub hSum12 hTail_int,
      ← setIntegral_mul_setIntegral_Icc_swap hF_int hG_int, integral_const_mul, rayDerivTerm]
    congr 1; rw [← integral_sub hSum12 hSwap_int]
    exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by dsimp only [Term1, Term2, F, G]; ring
  have hPixInt : Integrable (fun p' : PixelPlane ↦ k_tilde (p' - p_ij) *
      rayDerivTerm σ₀ c₀ b t_near t_far (cameraRay cam p') (cameraRayUnitDir cam p') k δσ δc)
      volume :=
    hg_prod_int.integral_prod_left.congr (Eventually.of_forall fun p' ↦ by
      dsimp only; rw [integral_mul_const, hRayEq p', mul_comm])
  refine ⟨hPixInt, ?_⟩
  let gσ := pixelChannelGradSigma cam k_tilde b t_near t_far p_ij σ₀ c₀ k
  let gc := pixelChannelGradColor (HS := HS) cam k_tilde t_near t_far p_ij σ₀
  have h1 : renderChannelFDerivCLM hΩ hKer hf hdet hk b ht_near ht_le p_ij σc k v =
      ∫ x in Ω, (gσ x * δσ x + ⟪gc x, δc x k⟫_ℝ) := by
    change (∫ x in Ω, (gσ x * v.1 x + ⟪gc x, v.2 x k⟫_ℝ)) = _
    refine integral_congr_ae ?_
    filter_upwards [boundedLpRep_ae_eq_restrict hΩ v.1, boundedLpRep_ae_eq_restrict hΩ v.2]
      with x hv1 hv2; rw [← hv1, ← hv2]
  have h2 : ∫ x in Ω, (gσ x * δσ x + ⟪gc x, δc x k⟫_ℝ) =
      ∫ x : Space3, (gσ x * δσ x + ⟪gc x, δc x k⟫_ℝ) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
      dsimp only [δσ, δc]; rw [boundedLpRep_notMem v.1 hx, boundedLpRep_notMem v.2 hx]; simp
  have hLHS : renderChannelFDerivCLM hΩ hKer hf hdet hk b ht_near ht_le p_ij σc k v =
      (cam.focal ^ 2 / |cam.transform.det|) * ∫ x : Space3,
        (Set.Icc t_near t_far).indicator (fun _ ↦ 1 / cameraDepth cam x ^ 2)
          (cameraDepth cam x) * g x * k_tilde (cameraPixel cam x - p_ij) := by
    rw [h1, h2, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    dsimp only [gσ, gc, pixelChannelGradSigma, pixelChannelGradColor, g]
    rw [inner_smul_left, RCLike.conj_to_real, inner_kerFun_one_eq_apply]; ring
  rw [hLHS, ← camera_frustum_integral_eq hf hdet ht_near p_ij k_tilde g hg_prod_int]
  exact integral_congr_ae (Eventually.of_forall fun p' ↦ by dsimp only; rw [hRayEq p', mul_comm])

private lemma antialiasedRender_apply_eq_integral
    (hKer : Continuous (fun q : UnitSphere2 × UnitSphere2 ↦ RKHS.kernel HS q.1 q.2))
    {cam : PinholeCamera} (hdet : cam.transform.det ≠ 0) {k_tilde : PixelPlane → ℝ}
    (hk : Integrable k_tilde volume) (b : RGBVec) {t_near t_far : ℝ} (ht_le : t_near ≤ t_far)
    {σ : Space3 → ℝ} {c : Space3 → RGBSpherical HS} (hσ_meas : StronglyMeasurable σ)
    (hc_meas : StronglyMeasurable c) {M_σ M_c : ℝ} (hMσ0 : 0 ≤ M_σ) (hMc0 : 0 ≤ M_c)
    (hσ_le : ∀ x, |σ x| ≤ M_σ) (hc_le : ∀ x, ‖c x‖ ≤ M_c) (p_ij : PixelPlane) (k : Fin 3) :
    Integrable (fun p' : PixelPlane ↦ k_tilde (p' - p_ij) *
      volumeRender σ c b t_near t_far (cameraRay cam p') (cameraRayUnitDir cam p') k) volume ∧
    antialiasedRender cam k_tilde b t_near t_far σ c p_ij k =
      ∫ p' : PixelPlane, k_tilde (p' - p_ij) *
        volumeRender σ c b t_near t_far (cameraRay cam p') (cameraRayUnitDir cam p') k := by
  obtain ⟨M_K, hMK0, hMK⟩ := exists_bound_kerFun HS hKer
  have hChanInt : ∀ l : Fin 3, Integrable (fun p' : PixelPlane ↦ k_tilde (p' - p_ij) *
      volumeRender σ c b t_near t_far (cameraRay cam p') (cameraRayUnitDir cam p') l) volume := by
    intro l
    have hPreMeas := stronglyMeasurable_prefixVolumeRender_param hKer hσ_meas hc_meas
      (cameraRay cam) (continuous_cameraRay cam).measurable
      (continuous_cameraRayUnitDir hdet).measurable
      (measurable_const : Measurable fun _ : PixelPlane ↦ t_far) t_near l
    have hTMeas := stronglyMeasurable_transmittance_param hσ_meas
      (cameraRay cam) (continuous_cameraRay cam).measurable
      (measurable_const : Measurable fun _ : PixelPlane ↦ t_far) t_near
    have hVolMeas : StronglyMeasurable fun p' : PixelPlane ↦
        volumeRender σ c b t_near t_far (cameraRay cam p') (cameraRayUnitDir cam p') l := by
      simp only [volumeRender_apply]; exact hPreMeas.add (hTMeas.mul_const (b l))
    let B_l : ℝ := Real.exp (M_σ * (t_far - t_near)) * M_σ * (M_K * M_c) * (t_far - t_near) +
      Real.exp (M_σ * (t_far - t_near)) * |b l|
    have hKInt := integrable_sub_right_pixel hk p_ij
    refine (hKInt.norm.mul_const B_l).mono'
      (hKInt.aestronglyMeasurable.mul hVolMeas.aestronglyMeasurable)
      (Eventually.of_forall fun p' ↦ ?_)
    rw [norm_mul, Real.norm_eq_abs (volumeRender _ _ _ _ _ _ _ l)]
    exact mul_le_mul_of_nonneg_left
      (abs_volumeRender_le hMK0 hMK hMσ0 hMc0 hσ_le hc_le b ht_le _ _ l) (norm_nonneg _)
  have hVecInt : Integrable (fun p' : PixelPlane ↦ k_tilde (p' - p_ij) •
      volumeRender σ c b t_near t_far (cameraRay cam p') (cameraRayUnitDir cam p')) volume :=
    memLp_one_iff_integrable.mp (memLp_piLpThree_of_apply fun l ↦ memLp_one_iff_integrable.mpr
      (by simpa only [PiLp.smul_apply, smul_eq_mul] using hChanInt l))
  let proj_k : RGBVec →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) k).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
  exact ⟨hChanInt k, by rw [antialiasedRender_def]; exact (proj_k.integral_comp_comm hVecInt).symm⟩

private lemma hasFDerivAt_of_quad_bound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {L : E →L[ℝ] F} {x : E} {C : ℝ}
    (hC : 0 ≤ C) (hb : ∀ v : E, ‖v‖ ≤ 1 → ‖f (x + v) - f x - L v‖ ≤ C * ‖v‖ ^ 2) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, isLittleO_iff]; intro ε hε
  let δ : ℝ := min 1 (ε / (C + 1))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by linarith))
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ_pos] with v hv
  rw [Metric.mem_ball, dist_zero_right] at hv
  have hv1 : ‖v‖ ≤ 1 := (hv.trans_le (min_le_left _ _)).le
  have hvC : C * ‖v‖ ≤ ε := by
    have hC1_pos : 0 < C + 1 := by linarith
    calc C * ‖v‖ ≤ (C + 1) * ‖v‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg v)
      _ ≤ (C + 1) * (ε / (C + 1)) := mul_le_mul_of_nonneg_left
          (hv.trans_le (min_le_right _ _)).le hC1_pos.le
      _ = ε := mul_div_cancel₀ ε hC1_pos.ne'
  calc ‖f (x + v) - f x - L v‖ ≤ C * ‖v‖ ^ 2 := hb v hv1
    _ = (C * ‖v‖) * ‖v‖ := by ring
    _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right hvC (norm_nonneg v)

private lemma abs_ray_cubic_rem_le {T₀ T_max L_len I_t a₀ a₁ c₀_t c₁_t M_a M_c M_K vn : ℝ}
    (hT₀_pos : 0 < T₀) (hT₀_le : T₀ ≤ T_max) (hT_max : 0 ≤ T_max) (hL0 : 0 ≤ L_len)
    (hM_a : 0 ≤ M_a) (hMK0 : 0 ≤ M_K) (hvn0 : 0 ≤ vn) (hvn1 : vn ≤ 1)
    (hI : |I_t| ≤ L_len * vn) (ha₀ : |a₀| ≤ M_a) (ha₁ : |a₁| ≤ vn)
    (hc₀ : |c₀_t| ≤ M_K * M_c) (hc₁ : |c₁_t| ≤ M_K * vn) :
    |T₀ * Real.exp I_t * (a₀ + a₁) * (c₀_t + c₁_t) - T₀ * a₀ * c₀_t -
        T₀ * (I_t * a₀ * c₀_t + a₁ * c₀_t + a₀ * c₁_t)| ≤
      (T_max * Real.exp L_len * L_len ^ 2 * (M_a + 1) * (M_K * (M_c + 1)) +
        T_max * L_len * (M_K * M_c + M_a * M_K + M_K) + T_max * M_K) * vn ^ 2 := by
  let R_t : ℝ := Real.exp I_t - 1 - I_t
  have hId : T₀ * Real.exp I_t * (a₀ + a₁) * (c₀_t + c₁_t) - T₀ * a₀ * c₀_t -
      T₀ * (I_t * a₀ * c₀_t + a₁ * c₀_t + a₀ * c₁_t) =
      T₀ * R_t * (a₀ + a₁) * (c₀_t + c₁_t) +
        T₀ * I_t * (a₁ * c₀_t + a₀ * c₁_t + a₁ * c₁_t) + T₀ * a₁ * c₁_t := by
    dsimp only [R_t]; ring
  rw [hId]
  have hR_le : |R_t| ≤ Real.exp L_len * L_len ^ 2 * vn ^ 2 := by
    calc |R_t| ≤ Real.exp L_len * I_t ^ 2 :=
          abs_exp_sub_one_sub_le hL0 (hI.trans (mul_le_of_le_one_right hL0 hvn1))
      _ = Real.exp L_len * |I_t| ^ 2 := by rw [sq_abs]
      _ ≤ Real.exp L_len * (L_len * vn) ^ 2 := by gcongr
      _ = Real.exp L_len * L_len ^ 2 * vn ^ 2 := by ring
  have ha_sum : |a₀ + a₁| ≤ M_a + 1 := (abs_add_le _ _).trans (add_le_add ha₀ (ha₁.trans hvn1))
  have hc_sum : |c₀_t + c₁_t| ≤ M_K * (M_c + 1) :=
    ((abs_add_le _ _).trans (add_le_add hc₀ (hc₁.trans
      (mul_le_mul_of_nonneg_left hvn1 hMK0)))).trans_eq (by ring)
  have hPart1 : |T₀ * R_t * (a₀ + a₁) * (c₀_t + c₁_t)| ≤
      T_max * Real.exp L_len * L_len ^ 2 * (M_a + 1) * (M_K * (M_c + 1)) * vn ^ 2 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos hT₀_pos]
    calc T₀ * |R_t| * |a₀ + a₁| * |c₀_t + c₁_t|
        ≤ T_max * (Real.exp L_len * L_len ^ 2 * vn ^ 2) * (M_a + 1) * (M_K * (M_c + 1)) := by
          gcongr
      _ = _ := by ring
  have hMid : |a₁ * c₀_t + a₀ * c₁_t + a₁ * c₁_t| ≤ (M_K * M_c + M_a * M_K + M_K) * vn := by
    have hm1 : |a₁ * c₀_t| ≤ M_K * M_c * vn := by
      rw [abs_mul]; exact (mul_le_mul ha₁ hc₀ (abs_nonneg _) hvn0).trans_eq (by ring)
    have hm2 : |a₀ * c₁_t| ≤ M_a * M_K * vn := by
      rw [abs_mul]; exact (mul_le_mul ha₀ hc₁ (abs_nonneg _) hM_a).trans_eq (by ring)
    have hm3 : |a₁ * c₁_t| ≤ M_K * vn := by
      rw [abs_mul]; exact (mul_le_mul (ha₁.trans hvn1) hc₁ (abs_nonneg _) zero_le_one).trans_eq
        (one_mul _)
    have htri := (abs_add_le (a₁ * c₀_t + a₀ * c₁_t) (a₁ * c₁_t)).trans
      (add_le_add (abs_add_le _ _) le_rfl); linarith
  have hPart2 : |T₀ * I_t * (a₁ * c₀_t + a₀ * c₁_t + a₁ * c₁_t)| ≤
      T_max * L_len * (M_K * M_c + M_a * M_K + M_K) * vn ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hT₀_pos]
    calc T₀ * |I_t| * |a₁ * c₀_t + a₀ * c₁_t + a₁ * c₁_t|
        ≤ T_max * (L_len * vn) * ((M_K * M_c + M_a * M_K + M_K) * vn) := by gcongr
      _ = _ := by ring
  have hPart3 : |T₀ * a₁ * c₁_t| ≤ T_max * M_K * vn ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hT₀_pos]
    calc T₀ * |a₁| * |c₁_t| ≤ T_max * vn * (M_K * vn) := by gcongr
      _ = _ := by ring
  have htri := (abs_add_le
    (T₀ * R_t * (a₀ + a₁) * (c₀_t + c₁_t) + T₀ * I_t * (a₁ * c₀_t + a₀ * c₁_t + a₁ * c₁_t))
    (T₀ * a₁ * c₁_t)).trans (add_le_add (abs_add_le _ _) le_rfl); linarith

private lemma hasFDerivAt_antialiasedRenderLInfty_apply (hΩ : MeasurableSet Ω)
    (hKer : Continuous (fun q : UnitSphere2 × UnitSphere2 ↦ RKHS.kernel HS q.1 q.2))
    {cam : PinholeCamera} (hf : cam.focal ≠ 0) (hdet : cam.transform.det ≠ 0)
    {k_tilde : PixelPlane → ℝ} (hk : Integrable k_tilde volume) (b : RGBVec)
    {t_near t_far : ℝ} (ht_near : 0 < t_near) (ht_le : t_near ≤ t_far)
    (p_ij : PixelPlane) (σc : RadianceLInfty Ω HS) (k : Fin 3) :
    HasFDerivAt (fun w ↦ antialiasedRenderLInfty Ω cam k_tilde b t_near t_far w p_ij k)
      (renderChannelFDerivCLM hΩ hKer hf hdet hk b ht_near ht_le p_ij σc k) σc := by
  obtain ⟨M_K, hMK0, hMK⟩ := exists_bound_kerFun HS hKer
  let σ₀ := boundedLpRep Ω σc.1; let c₀ := boundedLpRep Ω σc.2
  have hσ₀_meas := stronglyMeasurable_boundedLpRep hΩ σc.1
  have hc₀_meas := stronglyMeasurable_boundedLpRep hΩ σc.2
  let L_len : ℝ := t_far - t_near; have hL0 : 0 ≤ L_len := sub_nonneg.mpr ht_le
  let T_max : ℝ := Real.exp (‖σc.1‖ * L_len); have hT0 : 0 ≤ T_max := (Real.exp_pos _).le
  let C_int : ℝ :=
    T_max * Real.exp L_len * L_len ^ 2 * (‖σc.1‖ + 1) * (M_K * (‖σc.2‖ + 1)) +
      T_max * L_len * (M_K * ‖σc.2‖ + ‖σc.1‖ * M_K + M_K) + T_max * M_K
  let C_ray : ℝ := C_int * L_len + T_max * Real.exp L_len * L_len ^ 2 * |b k|
  let K_norm : ℝ := ∫ p' : PixelPlane, ‖k_tilde (p' - p_ij)‖
  refine hasFDerivAt_of_quad_bound (C := K_norm * C_ray)
    (mul_nonneg (integral_nonneg fun _ ↦ norm_nonneg _) (by positivity)) fun v hv1 ↦ ?_
  let δσ := boundedLpRep Ω v.1; let δc := boundedLpRep Ω v.2
  have hδσ_meas := stronglyMeasurable_boundedLpRep hΩ v.1
  have hδc_meas := stronglyMeasurable_boundedLpRep hΩ v.2
  have hv1_le : ‖v.1‖ ≤ ‖v‖ := le_max_left ‖v.1‖ ‖v.2‖
  have hv2_le : ‖v.2‖ ≤ ‖v‖ := le_max_right ‖v.1‖ ‖v.2‖
  have hR_add := antialiasedRenderLInfty_add_eq_boundedLpRep hΩ hf hdet k_tilde b t_far ht_near
    σc v p_ij
  have hR_0 := antialiasedRenderLInfty_eq_boundedLpRep hΩ hf hdet k_tilde b t_far ht_near σc p_ij
  obtain ⟨hPixInt_add, hInt_add⟩ := antialiasedRender_apply_eq_integral hKer hdet hk b ht_le
    (hσ₀_meas.add hδσ_meas) (hc₀_meas.add hδc_meas)
    (add_nonneg (norm_nonneg σc.1) (norm_nonneg v.1))
    (add_nonneg (norm_nonneg σc.2) (norm_nonneg v.2))
    (fun x ↦ (abs_add_le _ _).trans (add_le_add (norm_boundedLpRep_le σc.1 x)
      (norm_boundedLpRep_le v.1 x)))
    (fun x ↦ (norm_add_le _ _).trans (add_le_add (norm_boundedLpRep_le σc.2 x)
      (norm_boundedLpRep_le v.2 x))) p_ij k
  obtain ⟨hPixInt_0, hInt_0⟩ := antialiasedRender_apply_eq_integral hKer hdet hk b ht_le
    hσ₀_meas hc₀_meas (norm_nonneg σc.1) (norm_nonneg σc.2)
    (norm_boundedLpRep_le σc.1) (norm_boundedLpRep_le σc.2) p_ij k
  obtain ⟨hPixInt_lin, hDeriv_eq⟩ := renderChannelFDerivCLM_eq_ray_integral hΩ hKer hf hdet hk b
    ht_near ht_le p_ij σc v k
  have hRayBound : ∀ p' : PixelPlane,
      ‖volumeRender (σ₀ + δσ) (c₀ + δc) b t_near t_far (cameraRay cam p')
            (cameraRayUnitDir cam p') k -
          volumeRender σ₀ c₀ b t_near t_far (cameraRay cam p') (cameraRayUnitDir cam p') k -
          rayDerivTerm σ₀ c₀ b t_near t_far (cameraRay cam p') (cameraRayUnitDir cam p') k
            δσ δc‖ ≤ C_ray * ‖v‖ ^ 2 := by
    intro p'; let γ := cameraRay cam p'; let ω := cameraRayUnitDir cam p'
    have hγ : Measurable γ :=
      (continuous_cameraRay cam).measurable.comp (measurable_const.prodMk measurable_id)
    have hTransMul : ∀ t ∈ Set.Icc t_near t_far, transmittance (σ₀ + δσ) γ t_near t =
        transmittance σ₀ γ t_near t * Real.exp (- ∫ s in Set.Icc t_near t, δσ (γ s)) := by
      intro t _
      have hi0 : IntegrableOn (fun s ↦ σ₀ (γ s)) (Set.Icc t_near t) volume :=
        integrableOn_Icc_of_bound (hσ₀_meas.comp_measurable hγ) fun s _ ↦
          norm_boundedLpRep_le σc.1 (γ s)
      have hi1 : IntegrableOn (fun s ↦ δσ (γ s)) (Set.Icc t_near t) volume :=
        integrableOn_Icc_of_bound (hδσ_meas.comp_measurable hγ) fun s _ ↦
          norm_boundedLpRep_le v.1 (γ s)
      rw [transmittance_def, transmittance_def, ← Real.exp_add]; congr 1
      change - ∫ s in Set.Icc t_near t, (σ₀ (γ s) + δσ (γ s)) = _
      rw [integral_add hi0 hi1]; ring
    have hI_bound : ∀ t ∈ Set.Icc t_near t_far,
        |- ∫ s in Set.Icc t_near t, δσ (γ s)| ≤ L_len * ‖v‖ := fun t ht ↦ by
      rw [abs_neg, ← Real.norm_eq_abs]
      exact (norm_setIntegral_le_of_norm_le_const (by simp) fun s _ ↦
        (norm_boundedLpRep_le v.1 (γ s)).trans hv1_le).trans (by
          rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht.1)]
          rw [mul_comm L_len]; dsimp only [L_len]; gcongr; exact ht.2)
    let fAdd : ℝ → ℝ := fun t ↦
      transmittance (σ₀ + δσ) γ t_near t * (σ₀ + δσ) (γ t) * (((c₀ + δc) (γ t) k : HS) ω)
    let f0 : ℝ → ℝ := fun t ↦ transmittance σ₀ γ t_near t * σ₀ (γ t) * ((c₀ (γ t) k : HS) ω)
    let fLin : ℝ → ℝ := fun t ↦ transmittance σ₀ γ t_near t *
      (- (∫ s in Set.Icc t_near t, δσ (γ s)) * σ₀ (γ t) * ((c₀ (γ t) k : HS) ω) +
        δσ (γ t) * ((c₀ (γ t) k : HS) ω) + σ₀ (γ t) * ((δc (γ t) k : HS) ω))
    have hAddInt : IntegrableOn fAdd (Set.Icc t_near t_far) volume :=
      integrableOn_ray_triple hKer (hσ₀_meas.add hδσ_meas) (hσ₀_meas.add hδσ_meas)
        (hc₀_meas.add hδc_meas) (add_nonneg (norm_nonneg σc.1) (norm_nonneg v.1))
        (fun x ↦ (abs_add_le _ _).trans (add_le_add (norm_boundedLpRep_le σc.1 x)
          (norm_boundedLpRep_le v.1 x)))
        (fun x ↦ (abs_add_le _ _).trans (add_le_add (norm_boundedLpRep_le σc.1 x)
          (norm_boundedLpRep_le v.1 x)))
        (fun x ↦ (norm_add_le _ _).trans (add_le_add (norm_boundedLpRep_le σc.2 x)
          (norm_boundedLpRep_le v.2 x))) ht_le hγ ω k
    have h0Int : IntegrableOn f0 (Set.Icc t_near t_far) volume :=
      integrableOn_ray_triple hKer hσ₀_meas hσ₀_meas hc₀_meas (norm_nonneg σc.1)
        (norm_boundedLpRep_le σc.1) (norm_boundedLpRep_le σc.1) (norm_boundedLpRep_le σc.2)
        ht_le hγ ω k
    have hTerm1_int := integrableOn_ray_triple hKer hσ₀_meas hδσ_meas hc₀_meas (norm_nonneg _)
      (norm_boundedLpRep_le σc.1) (norm_boundedLpRep_le v.1) (norm_boundedLpRep_le σc.2)
      ht_le hγ ω k
    have hTerm2_int := integrableOn_ray_triple hKer hσ₀_meas hσ₀_meas hδc_meas (norm_nonneg _)
      (norm_boundedLpRep_le σc.1) (norm_boundedLpRep_le σc.1) (norm_boundedLpRep_le v.2)
      ht_le hγ ω k
    have hSwap_int : IntegrableOn (fun t : ℝ ↦ transmittance σ₀ γ t_near t *
        (- (∫ s in Set.Icc t_near t, δσ (γ s)) * σ₀ (γ t) * ((c₀ (γ t) k : HS) ω)))
        (Set.Icc t_near t_far) volume := by
      have hF_sm : StronglyMeasurable f0 :=
        ((stronglyMeasurable_transmittance_param hσ₀_meas (fun _ s ↦ γ s)
          (hγ.comp measurable_snd) measurable_id t_near).mul (hσ₀_meas.comp_measurable hγ)).mul
          (stronglyMeasurable_ray_eval hKer hc₀_meas hγ ω k)
      have hI_sm : StronglyMeasurable fun t : ℝ ↦ - ∫ s in Set.Icc t_near t, δσ (γ s) :=
        (stronglyMeasurable_setIntegral_Icc
          (measurable_const : Measurable fun _ : ℝ ↦ t_near) measurable_id
          ((hδσ_meas.comp_measurable hγ).comp_measurable measurable_snd)).neg
      refine (integrableOn_Icc_of_bound (hF_sm.mul hI_sm)
        (M := T_max * ‖σc.1‖ * (M_K * ‖σc.2‖) * (L_len * ‖v‖)) fun t ht ↦ ?_).congr_fun
        (fun t _ ↦ by dsimp only [f0, Pi.mul_apply]; ring) measurableSet_Icc
      dsimp only [f0, Pi.mul_apply]
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (transmittance_pos _ _ _ _)]
      have hTt := transmittance_le_exp_mul (norm_boundedLpRep_le σc.1) (norm_nonneg _) γ ht_le ht.2
      have hσt : |σ₀ (γ t)| ≤ ‖σc.1‖ := norm_boundedLpRep_le σc.1 _
      have hct : |(c₀ (γ t) k : HS) ω| ≤ M_K * ‖σc.2‖ :=
        (norm_rkhs_apply_le hMK (c₀ (γ t) k) ω).trans (mul_le_mul_of_nonneg_left
          ((PiLp.norm_apply_le (c₀ (γ t)) k).trans (norm_boundedLpRep_le σc.2 _)) hMK0)
      have hIt := hI_bound t ht; gcongr
    have hLinInt : IntegrableOn fLin (Set.Icc t_near t_far) volume :=
      ((hSwap_int.add hTerm1_int).add hTerm2_int).congr_fun
        (fun t _ ↦ by dsimp only [fLin, Pi.add_apply]; ring) measurableSet_Icc
    rw [volumeRender_apply, volumeRender_apply, prefixVolumeRender_apply,
      prefixVolumeRender_apply, rayDerivTerm]
    have hSubInt : (∫ t in Set.Icc t_near t_far, (fAdd t - f0 t - fLin t)) =
        (∫ t in Set.Icc t_near t_far, fAdd t) - (∫ t in Set.Icc t_near t_far, f0 t) -
          ∫ t in Set.Icc t_near t_far, fLin t := by
      have hSub1 : IntegrableOn (fun t ↦ fAdd t - f0 t) (Set.Icc t_near t_far) volume :=
        hAddInt.sub h0Int
      rw [integral_sub hSub1 hLinInt, integral_sub hAddInt h0Int]
    let bgRem : ℝ := transmittance (σ₀ + δσ) γ t_near t_far * b k -
      transmittance σ₀ γ t_near t_far * b k +
      b k * transmittance σ₀ γ t_near t_far * ∫ s in Set.Icc t_near t_far, δσ (γ s)
    have hSplit : ((∫ s in Set.Icc t_near t_far, fAdd s) +
          transmittance (σ₀ + δσ) γ t_near t_far * b k) -
        ((∫ s in Set.Icc t_near t_far, f0 s) + transmittance σ₀ γ t_near t_far * b k) -
        ((∫ t in Set.Icc t_near t_far, fLin t) -
          b k * transmittance σ₀ γ t_near t_far * ∫ s in Set.Icc t_near t_far, δσ (γ s)) =
        (∫ t in Set.Icc t_near t_far, (fAdd t - f0 t - fLin t)) + bgRem := by
      dsimp only [bgRem]; linarith
    rw [show ((∫ s in Set.Icc t_near t_far, fAdd s) +
          transmittance (σ₀ + δσ) γ t_near t_far * b k) -
        ((∫ s in Set.Icc t_near t_far, f0 s) + transmittance σ₀ γ t_near t_far * b k) -
        ((∫ t in Set.Icc t_near t_far, fLin t) -
          b k * transmittance σ₀ γ t_near t_far * ∫ s in Set.Icc t_near t_far, δσ (γ s)) =
        (∫ t in Set.Icc t_near t_far, (fAdd t - f0 t - fLin t)) + bgRem from hSplit]
    refine (norm_add_le _ _).trans ?_
    have hBg : ‖bgRem‖ ≤ T_max * Real.exp L_len * L_len ^ 2 * |b k| * ‖v‖ ^ 2 := by
      have htf_mem : t_far ∈ Set.Icc t_near t_far := ⟨ht_le, le_rfl⟩
      let I_far : ℝ := - ∫ s in Set.Icc t_near t_far, δσ (γ s)
      have hAlg : bgRem = transmittance σ₀ γ t_near t_far * (Real.exp I_far - 1 - I_far) * b k := by
        dsimp only [bgRem, I_far]; rw [hTransMul t_far htf_mem]; ring
      rw [hAlg, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (transmittance_pos _ _ _ _)]
      have hT_far := transmittance_le_exp_mul (norm_boundedLpRep_le σc.1) (norm_nonneg _) γ ht_le
        le_rfl
      have hI_le : |I_far| ≤ L_len * ‖v‖ := hI_bound t_far htf_mem
      have hExpRem : |Real.exp I_far - 1 - I_far| ≤ Real.exp L_len * L_len ^ 2 * ‖v‖ ^ 2 := by
        calc |Real.exp I_far - 1 - I_far| ≤ Real.exp L_len * I_far ^ 2 :=
              abs_exp_sub_one_sub_le hL0 (hI_le.trans (mul_le_of_le_one_right hL0 hv1))
          _ = Real.exp L_len * |I_far| ^ 2 := by rw [sq_abs]
          _ ≤ Real.exp L_len * (L_len * ‖v‖) ^ 2 := by gcongr
          _ = _ := by ring
      calc transmittance σ₀ γ t_near t_far * |Real.exp I_far - 1 - I_far| * |b k|
          ≤ T_max * (Real.exp L_len * L_len ^ 2 * ‖v‖ ^ 2) * |b k| := by gcongr
        _ = _ := by ring
    have hPreQuad : ‖∫ t in Set.Icc t_near t_far, (fAdd t - f0 t - fLin t)‖ ≤
        C_int * L_len * ‖v‖ ^ 2 :=
      (norm_setIntegral_le_of_norm_le_const (by simp) fun t ht ↦ by
        dsimp only [fAdd, f0, fLin]; rw [hTransMul t ht]
        have hEvalAdd : (((c₀ + δc) (γ t) k : HS) ω) =
            ((c₀ (γ t) k : HS) ω) + ((δc (γ t) k : HS) ω) := by simp [Pi.add_apply, PiLp.add_apply]
        have hSigmaAdd : (σ₀ + δσ) (γ t) = σ₀ (γ t) + δσ (γ t) := rfl
        rw [hEvalAdd, hSigmaAdd, Real.norm_eq_abs]
        exact abs_ray_cubic_rem_le (transmittance_pos _ _ _ _)
          (transmittance_le_exp_mul (norm_boundedLpRep_le σc.1) (norm_nonneg _) γ ht_le ht.2)
          hT0 hL0 (norm_nonneg σc.1) hMK0 (norm_nonneg v) hv1 (hI_bound t ht)
          (norm_boundedLpRep_le σc.1 _) ((norm_boundedLpRep_le v.1 _).trans hv1_le)
          ((norm_rkhs_apply_le hMK (c₀ (γ t) k) ω).trans (mul_le_mul_of_nonneg_left
            ((PiLp.norm_apply_le (c₀ (γ t)) k).trans (norm_boundedLpRep_le σc.2 _)) hMK0))
          ((norm_rkhs_apply_le hMK (δc (γ t) k) ω).trans (mul_le_mul_of_nonneg_left
            ((PiLp.norm_apply_le (δc (γ t)) k).trans
              ((norm_boundedLpRep_le v.2 _).trans hv2_le)) hMK0))).trans_eq (by
        rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr ht_le)]
        dsimp only [C_int, T_max, L_len]; ring)
    exact (add_le_add hPreQuad hBg).trans_eq (by dsimp only [C_ray]; ring)
  let pAdd : PixelPlane → ℝ := fun p' ↦ k_tilde (p' - p_ij) *
    volumeRender (σ₀ + δσ) (c₀ + δc) b t_near t_far (cameraRay cam p') (cameraRayUnitDir cam p') k
  let p0 : PixelPlane → ℝ := fun p' ↦ k_tilde (p' - p_ij) *
    volumeRender σ₀ c₀ b t_near t_far (cameraRay cam p') (cameraRayUnitDir cam p') k
  let pLin : PixelPlane → ℝ := fun p' ↦ k_tilde (p' - p_ij) *
    rayDerivTerm σ₀ c₀ b t_near t_far (cameraRay cam p') (cameraRayUnitDir cam p') k δσ δc
  have hPSub : Integrable (fun p' ↦ pAdd p' - p0 p') volume := hPixInt_add.sub hPixInt_0
  have hComb : (∫ p', pAdd p') - (∫ p', p0 p') - ∫ p', pLin p' =
      ∫ p', (pAdd p' - p0 p' - pLin p') := by
    rw [← integral_sub (hPixInt_add : Integrable pAdd volume) (hPixInt_0 : Integrable p0 volume),
      ← integral_sub hPSub (hPixInt_lin : Integrable pLin volume)]
  rw [hR_add, hR_0, hInt_add, hInt_0, hDeriv_eq]
  change ‖(∫ p', pAdd p') - (∫ p', p0 p') - ∫ p', pLin p'‖ ≤ _; rw [hComb]
  have hDomInt := (integrable_sub_right_pixel hk p_ij).norm.mul_const (C_ray * ‖v‖ ^ 2)
  calc ‖∫ p' : PixelPlane, (pAdd p' - p0 p' - pLin p')‖
      ≤ ∫ p' : PixelPlane, ‖pAdd p' - p0 p' - pLin p'‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ p' : PixelPlane, ‖k_tilde (p' - p_ij)‖ * (C_ray * ‖v‖ ^ 2) := by
        refine integral_mono_ae ((hPixInt_add.sub hPixInt_0).sub hPixInt_lin).norm hDomInt
          (Eventually.of_forall fun p' ↦ ?_)
        dsimp only
        have hFactor : pAdd p' - p0 p' - pLin p' = k_tilde (p' - p_ij) *
            (volumeRender (σ₀ + δσ) (c₀ + δc) b t_near t_far (cameraRay cam p')
                (cameraRayUnitDir cam p') k -
              volumeRender σ₀ c₀ b t_near t_far (cameraRay cam p') (cameraRayUnitDir cam p') k -
              rayDerivTerm σ₀ c₀ b t_near t_far (cameraRay cam p') (cameraRayUnitDir cam p') k
                δσ δc) := by dsimp only [pAdd, p0, pLin]; ring
        rw [hFactor, norm_mul]; exact mul_le_mul_of_nonneg_left (hRayBound p') (norm_nonneg _)
    _ = K_norm * C_ray * ‖v‖ ^ 2 := by rw [integral_mul_const]; dsimp only [K_norm]; ring

private lemma hasFDerivAt_radianceLoss_clm (hΩ : MeasurableSet Ω)
    (hKer : Continuous (fun q : UnitSphere2 × UnitSphere2 ↦ RKHS.kernel HS q.1 q.2))
    {N P : ℕ} {cams : Fin N → PinholeCamera} (hf : ∀ i, (cams i).focal ≠ 0)
    (hdet : ∀ i, ((cams i).transform).det ≠ 0) {k_tilde : PixelPlane → ℝ}
    (hk : Integrable k_tilde volume) (b : RGBVec) {t_near t_far : ℝ}
    (ht_near : 0 < t_near) (ht_le : t_near ≤ t_far) (pixels : Fin N → Fin P → PixelPlane)
    (targets : Fin N → Fin P → RGBVec) (σc : RadianceLInfty Ω HS) :
    HasFDerivAt (radianceLoss Ω cams k_tilde b t_near t_far pixels targets)
      ((1 / (N : ℝ)) • ∑ i : Fin N, (1 / (P : ℝ)) • ∑ j : Fin P, ∑ k : Fin 3,
        (antialiasedRenderLInfty Ω (cams i) k_tilde b t_near t_far σc (pixels i j) k -
          targets i j k) • renderChannelFDerivCLM hΩ hKer (hf i) (hdet i) hk b ht_near ht_le
            (pixels i j) σc k) σc := by
  have hRewrite : radianceLoss Ω (HS := HS) cams k_tilde b t_near t_far pixels targets =
      fun w ↦ (1 / (N : ℝ)) * ∑ i : Fin N, (1 / (P : ℝ)) * ∑ j : Fin P, ∑ k : Fin 3,
        (1 / 2 : ℝ) *
          ((antialiasedRenderLInfty Ω (cams i) k_tilde b t_near t_far w (pixels i j) k -
              targets i j k) *
            (antialiasedRenderLInfty Ω (cams i) k_tilde b t_near t_far w (pixels i j) k -
              targets i j k)) := by
    ext w; rw [radianceLoss_def (HS := HS)]; congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs, sq]
  rw [hRewrite]
  refine HasFDerivAt.const_mul (HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.const_mul
    (HasFDerivAt.fun_sum fun j _ ↦ HasFDerivAt.fun_sum fun k _ ↦ ?_) (1 / (P : ℝ))) (1 / (N : ℝ))
  have hg := (hasFDerivAt_antialiasedRenderLInfty_apply hΩ hKer (hf i) (hdet i) hk b ht_near
    ht_le (pixels i j) σc k).sub_const (targets i j k)
  let c_s := antialiasedRenderLInfty Ω (cams i) k_tilde b t_near t_far σc (pixels i j) k -
    targets i j k
  let L_s := renderChannelFDerivCLM hΩ hKer (hf i) (hdet i) hk b ht_near ht_le (pixels i j) σc k
  rw [show c_s • L_s = (1 / 2 : ℝ) • (c_s • L_s + c_s • L_s) from ContinuousLinearMap.ext fun v ↦ by
    simp only [smul_apply, add_apply, smul_eq_mul]; ring]
  exact (hg.fun_mul hg).const_mul (1 / 2 : ℝ)

/-- `radianceLoss` is Fréchet differentiable everywhere on `RadianceLInfty Ω HS`. -/
theorem differentiable_radianceLoss (hΩ : MeasurableSet Ω)
    (hKer : Continuous (fun q : UnitSphere2 × UnitSphere2 ↦ RKHS.kernel HS q.1 q.2))
    {N P : ℕ} {cams : Fin N → PinholeCamera} (hf : ∀ i, (cams i).focal ≠ 0)
    (hdet : ∀ i, ((cams i).transform).det ≠ 0) {k_tilde : PixelPlane → ℝ}
    (hk : Integrable k_tilde volume) (b : RGBVec) {t_near t_far : ℝ}
    (ht_near : 0 < t_near) (ht_le : t_near ≤ t_far)
    (pixels : Fin N → Fin P → PixelPlane) (targets : Fin N → Fin P → RGBVec) :
    Differentiable ℝ (radianceLoss Ω (HS := HS) cams k_tilde b t_near t_far pixels targets) :=
  fun σc ↦ (hasFDerivAt_radianceLoss_clm (HS := HS) hΩ hKer hf hdet hk b ht_near ht_le
    pixels targets σc).differentiableAt

/-- Closed-form volumetric integral representation of the Fréchet derivative of `radianceLoss`. -/
theorem fderiv_radianceLoss_eq_integral (hΩ : MeasurableSet Ω)
    (hKer : Continuous (fun q : UnitSphere2 × UnitSphere2 ↦ RKHS.kernel HS q.1 q.2))
    {N P : ℕ} {cams : Fin N → PinholeCamera} (hf : ∀ i, (cams i).focal ≠ 0)
    (hdet : ∀ i, ((cams i).transform).det ≠ 0) {k_tilde : PixelPlane → ℝ}
    (hk : Integrable k_tilde volume) (b : RGBVec) {t_near t_far : ℝ}
    (ht_near : 0 < t_near) (ht_le : t_near ≤ t_far) (pixels : Fin N → Fin P → PixelPlane)
    (targets : Fin N → Fin P → RGBVec) (σc v : RadianceLInfty Ω HS) :
    fderiv ℝ (radianceLoss Ω cams k_tilde b t_near t_far pixels targets) σc v =
      ∫ x in Ω,
        (radianceGradSigmaFun Ω cams k_tilde b t_near t_far pixels targets σc x * v.1 x +
          ⟪radianceGradColorFun Ω cams k_tilde b t_near t_far pixels targets σc x, v.2 x⟫_ℝ) := by
  rw [(hasFDerivAt_radianceLoss_clm hΩ hKer hf hdet hk b ht_near ht_le pixels targets σc).fderiv]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, smul_eq_mul]
  let w_ijk : Fin N → Fin P → Fin 3 → ℝ := fun i j k ↦
    antialiasedRenderLInfty Ω (cams i) k_tilde b t_near t_far σc (pixels i j) k - targets i j k
  let t_ijk : Fin N → Fin P → Fin 3 → Space3 → ℝ := fun i j k x ↦ w_ijk i j k *
    (pixelChannelGradSigma (cams i) k_tilde b t_near t_far (pixels i j)
        (boundedLpRep Ω σc.1) (boundedLpRep Ω σc.2) k x * v.1 x +
      ⟪pixelChannelGradColor (HS := HS) (cams i) k_tilde t_near t_far (pixels i j)
        (boundedLpRep Ω σc.1) x, v.2 x k⟫_ℝ)
  have hPairInt : ∀ i j k, Integrable (t_ijk i j k) (volume.restrict Ω) := fun i j k ↦ by
    have hBase := memLp_one_frustum_indicator_kernel (hf i) (hdet i) t_far ht_near (pixels i j) hk
    exact (integrable_pair_grad_apply hΩ
      (memLp_one_iff_integrable.mp (memLp_pixelChannelGradSigma hΩ hKer b ht_le
        (pixels i j) σc k hBase)).restrict
      (memLp_one_iff_integrable.mp (memLp_pixelChannelGradColor (HS := HS) hΩ hKer ht_le
        (pixels i j) σc hBase)).restrict v k).const_mul _
  have hSumLHS :
      (1 / (N : ℝ)) * ∑ i : Fin N, (1 / (P : ℝ)) * ∑ j : Fin P, ∑ k : Fin 3,
        w_ijk i j k * renderChannelFDerivCLM hΩ hKer (hf i) (hdet i) hk b ht_near ht_le
          (pixels i j) σc k v =
      ∫ x in Ω, (1 / (N : ℝ)) * ∑ i : Fin N, (1 / (P : ℝ)) * ∑ j : Fin P,
        ∑ k : Fin 3, t_ijk i j k x := by
    rw [integral_const_mul]; congr 1
    rw [integral_sum_fin Finset.univ fun i _ ↦ (integrable_sum_fin Finset.univ fun j _ ↦
      integrable_sum_fin Finset.univ fun k _ ↦ hPairInt i j k).const_mul _]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [integral_const_mul]; congr 1
    rw [integral_sum_fin Finset.univ fun j _ ↦
      integrable_sum_fin Finset.univ fun k _ ↦ hPairInt i j k]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_sum_fin Finset.univ fun k _ ↦ hPairInt i j k]
    exact Finset.sum_congr rfl fun k _ ↦ (integral_const_mul _ _).symm
  change (1 / (N : ℝ)) * ∑ i : Fin N, (1 / (P : ℝ)) * ∑ j : Fin P, ∑ k : Fin 3,
      w_ijk i j k * renderChannelFDerivCLM hΩ hKer (hf i) (hdet i) hk b ht_near ht_le
        (pixels i j) σc k v = _
  rw [hSumLHS]; refine integral_congr_ae ?_
  have hc_all := ae_all_iff.mpr fun k : Fin 3 ↦
    radianceGradColorFun_apply_ae_eq_sum hΩ hf hdet k_tilde b t_far ht_near pixels targets σc k
  filter_upwards [radianceGradSigmaFun_ae_eq_sum hΩ hf hdet k_tilde b t_far ht_near
    pixels targets σc, hc_all] with x hxσ hxc
  rw [hxσ, PiLp.inner_apply]
  have hInnerSum : ∑ k : Fin 3,
      ⟪radianceGradColorFun Ω cams k_tilde b t_near t_far pixels targets σc x k, v.2 x k⟫_ℝ =
      ∑ k : Fin 3, (1 / (N : ℝ)) * ∑ i : Fin N, (1 / (P : ℝ)) * ∑ j : Fin P,
        w_ijk i j k * ⟪pixelChannelGradColor (HS := HS) (cams i) k_tilde t_near t_far (pixels i j)
          (boundedLpRep Ω σc.1) x, v.2 x k⟫_ℝ :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [hxc k]; simp only [inner_smul_left, RCLike.conj_to_real, sum_inner]; rfl
  rw [hInnerSum]; dsimp only [t_ijk, w_ijk]
  simp only [mul_add, Finset.mul_sum, Finset.sum_mul, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Finset.sum_congr rfl fun k _ ↦ by ring) ?_
  symm; rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm

/-- Hilbert-space Riesz representation of the Fréchet derivative of `radianceLoss` in
`RadianceL2 Ω HS` when `volume Ω ≠ ⊤` and `MemLp k_tilde 2 volume`. -/
theorem fderiv_radianceLoss_eq_inner (hΩ : MeasurableSet Ω) (hΩ_fin : volume Ω ≠ ⊤)
    (hKer : Continuous (fun q : UnitSphere2 × UnitSphere2 ↦ RKHS.kernel HS q.1 q.2))
    {N P : ℕ} {cams : Fin N → PinholeCamera} (hf : ∀ i, (cams i).focal ≠ 0)
    (hdet : ∀ i, ((cams i).transform).det ≠ 0) {k_tilde : PixelPlane → ℝ}
    (hk : Integrable k_tilde volume) (hk2 : MemLp k_tilde 2 volume) (b : RGBVec)
    {t_near t_far : ℝ} (ht_near : 0 < t_near) (ht_le : t_near ≤ t_far)
    (pixels : Fin N → Fin P → PixelPlane) (targets : Fin N → Fin P → RGBVec)
    (σc v : RadianceLInfty Ω HS) :
    fderiv ℝ (radianceLoss Ω cams k_tilde b t_near t_far pixels targets) σc v =
      ⟪radianceGradL2 hΩ hKer hf hdet hk hk2 b ht_near ht_le pixels targets σc,
        lInftyPairToL2 Ω hΩ_fin v⟫_ℝ := by
  rw [fderiv_radianceLoss_eq_integral hΩ hKer hf hdet hk b ht_near ht_le pixels targets σc v,
    WithLp.prod_inner_apply, L2.inner_def, L2.inner_def,
    ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
  refine integral_congr_ae ?_
  filter_upwards [radianceGradL2_fst_ae hΩ hKer hf hdet hk hk2 b ht_near ht_le pixels targets σc,
    radianceGradL2_snd_ae hΩ hKer hf hdet hk hk2 b ht_near ht_le pixels targets σc,
    lInftyPairToL2_fst_ae Ω hΩ_fin v, lInftyPairToL2_snd_ae Ω hΩ_fin v] with x hg1 hg2 hv1 hv2
  rw [hg1, hg2, hv1, hv2, RCLike.inner_apply, RCLike.conj_to_real, mul_comm]

end GradientTheorems

end Papers.arxiv_2606_16926
