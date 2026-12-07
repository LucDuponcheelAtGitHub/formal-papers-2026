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

public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Papers.arxiv_2606_16926.RadianceGradient

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Counterexamples and Non-Vacuity Witness for Radiance Field Photometric Loss

This module supplements `Papers.arxiv_2606_16926.RadianceFields` and
`Papers.arxiv_2606_16926.RadianceGradient` for Daniel Csillag, Rodrigo Schuller, Pedro
Dall'Antonia, Leonidas Guibas, Luiz Velho, and Tiago Novello, *Functional Gradient Descent with
Adaptive Representations* (`arXiv:2606.16926v1`), under standard Lean axioms.

## Main declarations

* `radianceLossL2`, `radianceLossL2_lInftyPairToL2`: multi-view photometric loss lifted directly to
  `RadianceL2 Ω HS` and its agreement with `radianceLoss` on `lInftyPairToL2 Ω hΩ_fin σc`.
* `sceneBoxΩ₀`, `isCompact_sceneBoxΩ₀`, `ConstSphericalRKHS`,
  `continuous_kernel_constSphericalRKHS`, `pinholeCam₀`, `pinholeCam₀_focal_ne_zero`,
  `pinholeCam₀_det_ne_zero`, `antialiasBump₀`, `integrable_antialiasBump₀`,
  `memLp_two_antialiasBump₀`: concrete compact 3D scene domain, genuine spherical RKHS on
  `UnitSphere2`, non-degenerate pinhole camera, and smooth compactly supported antialiasing filter.
* `not_differentiableAt_radianceLoss_on_l2`: counterexample proving that `radianceLossL2` on
  `RadianceL2 sceneBoxΩ₀ ConstSphericalRKHS` is neither continuous nor Fréchet differentiable at
  `0` (via bounded negative-density cylinders whose $L^2$ norms tend to `0`, whose ray and pixel
  integrands are Bochner-integrable, and whose photometric loss diverges to $+\infty$).
* `not_integrable_antialiasedRender_const_kernel`,
  `not_memLp_two_radianceGradSigmaFun_of_l1_not_l2`: filter-integrability counterexamples showing
  that non-empty support alone does not make the antialiasing convolution integrable on
  `PixelPlane`, and that even for a non-negative compactly supported filter `k ∈ L^1 \setminus L^2`
  (for which `radianceLoss` is Fréchet differentiable on `RadianceLInfty`), the closed-form density
  gradient `radianceGradSigmaFun` at `0` fails to belong to $L^2(\Omega_0)$.
* `radianceLoss_nonvacuous_witness`: joint non-vacuity witness showing that all hypotheses of
  `differentiable_radianceLoss` and `fderiv_radianceLoss_eq_inner` hold simultaneously on
  `(sceneBoxΩ₀, ConstSphericalRKHS)` at `0` with non-zero Fréchet derivative and non-zero
  $L^2(\Omega)$ Riesz gradient.

## Source correspondence

* `main.tex` (`arXiv:2606.16926v1`):
  * Section 4.3 Eq. (10) (`main.tex:519–545`) and Appendix A.1.4 Proposition A.3
    (`main.tex:969–1454`): `radianceLossL2`, `not_differentiableAt_radianceLoss_on_l2`,
    `not_integrable_antialiasedRender_const_kernel`,
    `not_memLp_two_radianceGradSigmaFun_of_l1_not_l2`, `radianceLoss_nonvacuous_witness`.

## Formalization Notes

Documents and proves counterexamples for the unbounded-$L^2(\Omega)$ domain and bare
non-empty-support filter hypotheses in Proposition A.3 (`main.tex:969–984`) of `arXiv:2606.16926v1`
(`not_differentiableAt_radianceLoss_on_l2`, `not_integrable_antialiasedRender_const_kernel`, and
`not_memLp_two_radianceGradSigmaFun_of_l1_not_l2`).
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Real Set TopologicalSpace
open scoped ENNReal InnerProductSpace Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2606_16926

/-! ### Photometric loss on $L^2(\Omega)$ -/

/-- Multi-view photometric reconstruction loss lifted directly to `RadianceL2 Ω HS` by extending
fields by zero outside `Ω`. -/
def radianceLossL2 (Ω : Set Space3) {HS : Type*} [NormedAddCommGroup HS] [InnerProductSpace ℝ HS]
    [RKHS ℝ HS UnitSphere2 ℝ] {N P : ℕ} (cams : Fin N → PinholeCamera)
    (k_tilde : PixelPlane → ℝ) (b : RGBVec) (t_near t_far : ℝ)
    (pixels : Fin N → Fin P → PixelPlane) (targets : Fin N → Fin P → RGBVec)
    (σc : RadianceL2 Ω HS) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, (1 / (P : ℝ)) * ∑ j : Fin P,
    (1 / 2) * ‖antialiasedRender (cams i) k_tilde b t_near t_far
      (Ω.indicator ((WithLp.ofLp σc).1 : Space3 → ℝ))
      (Ω.indicator ((WithLp.ofLp σc).2 : Space3 → RGBSpherical HS)) (pixels i j) -
      targets i j‖ ^ 2

/-- Definitional unfolding of `radianceLossL2`. -/
theorem radianceLossL2_def (Ω : Set Space3) {HS : Type*} [NormedAddCommGroup HS]
    [InnerProductSpace ℝ HS] [RKHS ℝ HS UnitSphere2 ℝ] {N P : ℕ} (cams : Fin N → PinholeCamera)
    (k_tilde : PixelPlane → ℝ) (b : RGBVec) (t_near t_far : ℝ)
    (pixels : Fin N → Fin P → PixelPlane) (targets : Fin N → Fin P → RGBVec)
    (σc : RadianceL2 Ω HS) :
    radianceLossL2 Ω cams k_tilde b t_near t_far pixels targets σc =
      (1 / (N : ℝ)) * ∑ i : Fin N, (1 / (P : ℝ)) * ∑ j : Fin P,
        (1 / 2) * ‖antialiasedRender (cams i) k_tilde b t_near t_far
          (Ω.indicator ((WithLp.ofLp σc).1 : Space3 → ℝ))
          (Ω.indicator ((WithLp.ofLp σc).2 : Space3 → RGBSpherical HS)) (pixels i j) -
          targets i j‖ ^ 2 := by
  unfold radianceLossL2; rfl

/-- `radianceLossL2` agrees with `radianceLoss` on the image of `lInftyPairToL2`. -/
theorem radianceLossL2_lInftyPairToL2 {Ω : Set Space3} (hΩ : MeasurableSet Ω)
    (hΩ_fin : volume Ω ≠ ⊤) {HS : Type*} [NormedAddCommGroup HS] [InnerProductSpace ℝ HS]
    [RKHS ℝ HS UnitSphere2 ℝ] {N P : ℕ} {cams : Fin N → PinholeCamera}
    (hf : ∀ i, (cams i).focal ≠ 0) (hdet : ∀ i, ((cams i).transform).det ≠ 0)
    (k_tilde : PixelPlane → ℝ) (b : RGBVec) {t_near : ℝ} (t_far : ℝ) (ht_near : 0 < t_near)
    (pixels : Fin N → Fin P → PixelPlane) (targets : Fin N → Fin P → RGBVec)
    (σc : RadianceLInfty Ω HS) :
    radianceLossL2 Ω cams k_tilde b t_near t_far pixels targets (lInftyPairToL2 Ω hΩ_fin σc) =
      radianceLoss Ω cams k_tilde b t_near t_far pixels targets σc := by
  rw [radianceLossL2_def, radianceLoss_def]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [antialiasedRenderLInfty_def, antialiasedRender_congr_ae hΩ (hf i) (hdet i) k_tilde b t_far
    ht_near (lInftyPairToL2_fst_ae Ω hΩ_fin σc) (lInftyPairToL2_snd_ae Ω hΩ_fin σc) (pixels i j)]

/-! ### Concrete compact scene, spherical RKHS, pinhole camera, and smooth bump filter -/

/-- Compact 3D scene box $\Omega_0 = [-1, 1] \times [-1, 1] \times [1, 2] \subset \mathbb{R}^3$. -/
def sceneBoxΩ₀ : Set Space3 :=
  {x : Space3 | x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 2 ∈ Set.Icc (1 : ℝ) 2}

/-- `sceneBoxΩ₀` is compact in `Space3`. -/
theorem isCompact_sceneBoxΩ₀ : IsCompact sceneBoxΩ₀ := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toHomeomorph
  have hPre : sceneBoxΩ₀ = e ⁻¹' Set.univ.pi (fun i : Fin 3 ↦ match i with
      | 0 => Set.Icc (-1 : ℝ) 1 | 1 => Set.Icc (-1 : ℝ) 1 | 2 => Set.Icc (1 : ℝ) 2) := by
    ext x; simp only [sceneBoxΩ₀, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]
    constructor
    · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
    · intro h; exact ⟨h 0, h 1, h 2⟩
  rw [hPre]
  refine e.isClosedEmbedding.isCompact_preimage (isCompact_univ_pi fun i ↦ ?_)
  fin_cases i <;> exact isCompact_Icc

/-- `sceneBoxΩ₀` is measurable in `Space3`. -/
theorem measurableSet_sceneBoxΩ₀ : MeasurableSet sceneBoxΩ₀ :=
  isCompact_sceneBoxΩ₀.isClosed.measurableSet

/-- `sceneBoxΩ₀` has finite Lebesgue volume. -/
theorem volume_sceneBoxΩ₀_ne_top : volume sceneBoxΩ₀ ≠ ⊤ :=
  isCompact_sceneBoxΩ₀.measure_lt_top.ne

/-- Concrete non-trivial spherical RKHS on `UnitSphere2` generated by the constant rank-1 kernel
$K(\omega_1, \omega_2) = 1$. -/
abbrev ConstSphericalRKHS : Type :=
  RKHS.OfKernel (RKHS.outerKernel ℝ (fun _ : UnitSphere2 ↦ (1 : ℝ)))

/-- The reproducing kernel of `ConstSphericalRKHS` is jointly continuous on
`UnitSphere2 × UnitSphere2`. -/
theorem continuous_kernel_constSphericalRKHS :
    Continuous (fun q : UnitSphere2 × UnitSphere2 ↦ RKHS.kernel ConstSphericalRKHS q.1 q.2) := by
  have hEq : (fun q : UnitSphere2 × UnitSphere2 ↦ RKHS.kernel ConstSphericalRKHS q.1 q.2) =
      fun _ ↦ ContinuousLinearMap.id ℝ ℝ := by
    funext q
    rw [RKHS.OfKernel.kernel_ofKernel, RKHS.outerKernel_apply]
    ext; simp
  rw [hEq]; exact continuous_const

/-- Non-degenerate pinhole camera at the origin looking along `+z`, with focal length `1` and
extrinsic matrix $\mathrm{diag}(1, 1, -1)$ of determinant `-1`. -/
def pinholeCam₀ : PinholeCamera :=
  ⟨0, Matrix.diagonal ![1, 1, -1], 1⟩

/-- `pinholeCam₀` has nonzero focal length `1`. -/
theorem pinholeCam₀_focal_ne_zero : pinholeCam₀.focal ≠ 0 := by
  simp [pinholeCam₀]

/-- `pinholeCam₀` has invertible extrinsic matrix (`det = -1 ≠ 0`). -/
theorem pinholeCam₀_det_ne_zero : pinholeCam₀.transform.det ≠ 0 := by
  simp [pinholeCam₀, Matrix.det_diagonal, Fin.prod_univ_three]

/-- Coordinate evaluation of `cameraRay pinholeCam₀ p t = (t * p 0, -t * p 1, t)`. -/
theorem cameraRay_pinholeCam₀ (p : PixelPlane) (t : ℝ) :
    cameraRay pinholeCam₀ p t = WithLp.toLp 2 ![t * p 0, -(t * p 1), t] := by
  rw [cameraRay_def]
  ext i
  fin_cases i <;>
    simp [pinholeCam₀, Matrix.mulVec_diagonal, Fin.isValue]

private lemma pinholeCam₀_transform_inv :
    pinholeCam₀.transform⁻¹ = Matrix.diagonal ![1, 1, -1] := by
  rw [Matrix.inv_eq_right_inv]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pinholeCam₀]

/-- Inverse frustum depth for `pinholeCam₀` is simply the $z$-coordinate `x 2`. -/
theorem cameraDepth_pinholeCam₀ (x : Space3) : cameraDepth pinholeCam₀ x = x 2 := by
  rw [cameraDepth_def, pinholeCam₀_transform_inv]
  simp [pinholeCam₀, Matrix.mulVec_diagonal]

/-- Inverse frustum projection for `pinholeCam₀` at `x` with `x 2 ≠ 0`. -/
theorem cameraPixel_pinholeCam₀ (x : Space3) :
    cameraPixel pinholeCam₀ x = WithLp.toLp 2 ![x 0 / x 2, -(x 1 / x 2)] := by
  rw [cameraPixel_def, pinholeCam₀_transform_inv]
  ext i; fin_cases i <;> simp [pinholeCam₀, Matrix.mulVec_diagonal, neg_div]

/-- Smooth compactly supported non-negative antialiasing bump function on `PixelPlane` equal to
`1` on `Metric.closedBall 0 (1/4)` and supported on `Metric.ball 0 (1/2)`. -/
def antialiasBump₀ : ContDiffBump (0 : PixelPlane) :=
  ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩

/-- `antialiasBump₀` is everywhere non-negative. -/
theorem antialiasBump₀_nonneg (p : PixelPlane) : 0 ≤ (antialiasBump₀ : PixelPlane → ℝ) p :=
  antialiasBump₀.nonneg

/-- `antialiasBump₀` has nonempty support (contains `0`). -/
theorem antialiasBump₀_support_nonempty :
    (Function.support (antialiasBump₀ : PixelPlane → ℝ)).Nonempty :=
  ⟨0, by rw [antialiasBump₀.support_eq]; exact Metric.mem_ball_self antialiasBump₀.rOut_pos⟩

/-- `antialiasBump₀` is Bochner integrable on `PixelPlane`. -/
theorem integrable_antialiasBump₀ : Integrable (antialiasBump₀ : PixelPlane → ℝ) volume :=
  antialiasBump₀.continuous.integrable_of_hasCompactSupport antialiasBump₀.hasCompactSupport

/-- `antialiasBump₀` belongs to $L^2(\mathbb{R}^2)$. -/
theorem memLp_two_antialiasBump₀ : MemLp (antialiasBump₀ : PixelPlane → ℝ) 2 volume :=
  antialiasBump₀.continuous.memLp_of_hasCompactSupport antialiasBump₀.hasCompactSupport

/-! ### Auxiliary Euclidean box volume bounds -/

private lemma volume_space3_box {r : ℝ} (hr : 0 ≤ r) :
    volume ({x : Space3 | x 0 ∈ Set.Icc (-r) r ∧ x 1 ∈ Set.Icc (-r) r ∧
        x 2 ∈ Set.Icc (1 : ℝ) 2}) = ENNReal.ofReal ((2 * r) ^ 2) := by
  let e : Space3 ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  let B : Set (Fin 3 → ℝ) := Set.univ.pi (fun i : Fin 3 ↦
    match i with | 0 => Set.Icc (-r) r | 1 => Set.Icc (-r) r | 2 => Set.Icc (1 : ℝ) 2)
  have hPre : {x : Space3 | x 0 ∈ Set.Icc (-r) r ∧ x 1 ∈ Set.Icc (-r) r ∧
      x 2 ∈ Set.Icc (1 : ℝ) 2} = e ⁻¹' B := by
    ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, B, Set.mem_univ_pi]
    constructor
    · rintro ⟨h0, h1, h2⟩ i; fin_cases i <;> assumption
    · intro h; exact ⟨h 0, h 1, h 2⟩
  rw [hPre, hmp.measure_preimage (MeasurableSet.univ_pi fun i ↦ by fin_cases i <;>
    exact measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)) B = _
  rw [Measure.pi_pi, Fin.prod_univ_three]
  simp only [Real.volume_Icc, sub_neg_eq_add]
  rw [show r + r = 2 * r by ring, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one, mul_one,
    ← ENNReal.ofReal_mul (by linarith), sq]

private lemma volume_pixel_square {a : ℝ} (ha : 0 ≤ a) :
    volume ({p : PixelPlane | p 0 ∈ Set.Icc (-a) a ∧ p 1 ∈ Set.Icc (-a) a}) =
      ENNReal.ofReal ((2 * a) ^ 2) := by
  let e : PixelPlane ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  let S : Set (Fin 2 → ℝ) := Set.univ.pi (fun _ : Fin 2 ↦ Set.Icc (-a) a)
  have hPre : {p : PixelPlane | p 0 ∈ Set.Icc (-a) a ∧ p 1 ∈ Set.Icc (-a) a} = e ⁻¹' S := by
    ext p; simp only [Set.mem_ofPred_eq, Set.mem_preimage, S, Set.mem_univ_pi]
    constructor
    · rintro ⟨h0, h1⟩ i; fin_cases i <;> assumption
    · intro h; exact ⟨h 0, h 1⟩
  rw [hPre, hmp.measure_preimage
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) S = _
  rw [Measure.pi_pi, Fin.prod_univ_two, Real.volume_Icc, sub_neg_eq_add,
    show a + a = 2 * a by ring, ← ENNReal.ofReal_mul (by linarith), sq]

private lemma measurableSet_space3_box (r : ℝ) :
    MeasurableSet ({x : Space3 | x 0 ∈ Set.Icc (-r) r ∧ x 1 ∈ Set.Icc (-r) r ∧
      x 2 ∈ Set.Icc (1 : ℝ) 2}) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).measurable measurableSet_Icc).inter
    (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).measurable measurableSet_Icc).inter
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).measurable measurableSet_Icc))

private lemma measurableSet_pixel_square (a : ℝ) :
    MeasurableSet ({p : PixelPlane | p 0 ∈ Set.Icc (-a) a ∧ p 1 ∈ Set.Icc (-a) a}) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable measurableSet_Icc).inter
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable measurableSet_Icc)

/-! ### Counterexample: failure of continuity and Fréchet differentiability on $L^2(\Omega)$ -/

private lemma norm_sq_tendsto_zero_aux :
    Tendsto (fun m : ℕ ↦ 4 * (m : ℝ) ^ 2 * Real.exp (-2 * (m : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ 2 * Real.exp (-x)) atTop (𝓝 0) := by
    simpa [Real.rpow_natCast] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 1 zero_lt_one
  have h2 : Tendsto (fun m : ℕ ↦ (2 * (m : ℝ)) ^ 2 * Real.exp (-(2 * (m : ℝ)))) atTop (𝓝 0) :=
    h1.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num))
  have hEq : (fun m : ℕ ↦ 4 * (m : ℝ) ^ 2 * Real.exp (-2 * (m : ℝ))) =
      fun m : ℕ ↦ (2 * (m : ℝ)) ^ 2 * Real.exp (-(2 * (m : ℝ))) := by
    funext m; ring_nf
  rwa [hEq]

private lemma exp_four_mul_tendsto_atTop :
    Tendsto (fun m : ℕ ↦ (1 / 512 : ℝ) * Real.exp (4 * (m : ℝ))) atTop atTop := by
  have h1 : Tendsto (fun m : ℕ ↦ (4 : ℝ) * (m : ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop (by norm_num)
  exact (Real.tendsto_exp_atTop.comp h1).const_mul_atTop (by norm_num)

private lemma volumeRender_zero_color {HS : Type*} [NormedAddCommGroup HS]
    [InnerProductSpace ℝ HS] [RKHS ℝ HS UnitSphere2 ℝ] (σ : Space3 → ℝ) (b : RGBVec)
    (t_near t_far : ℝ) (γ : ℝ → Space3) (ω : UnitSphere2) :
    volumeRender σ (0 : Space3 → RGBSpherical HS) b t_near t_far γ ω =
      transmittance σ γ t_near t_far • b := by
  ext k
  rw [volumeRender_apply, prefixVolumeRender_apply, PiLp.smul_apply, smul_eq_mul]
  have h0 : ∫ s in Set.Icc t_near t_far,
      transmittance σ γ t_near s * σ (γ s) *
        (((0 : Space3 → RGBSpherical HS) (γ s) k : HS) ω) = 0 := by
    have hzero : (fun s : ℝ ↦ transmittance σ γ t_near s * σ (γ s) *
        (((0 : Space3 → RGBSpherical HS) (γ s) k : HS) ω)) = fun _ ↦ 0 := by
      funext s; simp
    rw [hzero, integral_zero]
  rw [h0, zero_add]

/-- Counterexample demonstrating why the multi-view photometric loss cannot be Fréchet
differentiated on unbounded $L^2(\Omega)$: on the compact box `sceneBoxΩ₀`, genuine spherical RKHS
`ConstSphericalRKHS`, valid pinhole camera `pinholeCam₀`, and smooth compactly supported
non-negative antialiasing filter `antialiasBump₀`, there exists a sequence of bounded fields
`σc_m : RadianceLInfty` whose $L^2$ embeddings converge to `0`, whose ray and pixel integrands are
genuinely Bochner-integrable for every `m`, and along which `radianceLossL2` diverges to $+\infty$.
Consequently `radianceLossL2` is neither continuous nor Fréchet differentiable at `0` in
`RadianceL2`. -/
theorem not_differentiableAt_radianceLoss_on_l2 :
    let cams : Fin 1 → PinholeCamera := fun _ ↦ pinholeCam₀
    let k₀ : PixelPlane → ℝ := (antialiasBump₀ : PixelPlane → ℝ)
    let b₀ : RGBVec := EuclideanSpace.single 0 (1 : ℝ)
    let pixels : Fin 1 → Fin 1 → PixelPlane := fun _ _ ↦ 0
    let targets : Fin 1 → Fin 1 → RGBVec := fun _ _ ↦ 0
    (∃ seq : ℕ → RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS,
      Tendsto (fun m ↦ lInftyPairToL2 sceneBoxΩ₀ volume_sceneBoxΩ₀_ne_top (seq m)) atTop (𝓝 0) ∧
      (∀ m : ℕ,
        (∀ p' : PixelPlane, IntegrableOn
          (fun s : ℝ ↦ boundedLpRep sceneBoxΩ₀ (seq m).1 (cameraRay pinholeCam₀ p' s))
          (Set.Icc (1 : ℝ) 2) volume) ∧
        Integrable (fun p' : PixelPlane ↦ k₀ (p' - 0) • volumeRender
          (boundedLpRep sceneBoxΩ₀ (seq m).1) (boundedLpRep sceneBoxΩ₀ (seq m).2)
          b₀ 1 2 (cameraRay pinholeCam₀ p') (cameraRayUnitDir pinholeCam₀ p')) volume) ∧
      Tendsto (fun m ↦ radianceLossL2 sceneBoxΩ₀ (HS := ConstSphericalRKHS) cams k₀ b₀ 1 2
        pixels targets (lInftyPairToL2 sceneBoxΩ₀ volume_sceneBoxΩ₀_ne_top (seq m))) atTop atTop) ∧
    ¬ ContinuousAt (radianceLossL2 sceneBoxΩ₀ (HS := ConstSphericalRKHS) cams k₀ b₀ 1 2
        pixels targets) 0 ∧
    ¬ DifferentiableAt ℝ (radianceLossL2 sceneBoxΩ₀ (HS := ConstSphericalRKHS) cams k₀ b₀ 1 2
        pixels targets) 0 := by
  intro cams k₀ b₀ pixels targets
  let r : ℕ → ℝ := fun m ↦ (1 / 4 : ℝ) * Real.exp (-(m : ℝ))
  have hr_pos : ∀ m : ℕ, 0 < r m := fun m ↦ by dsimp only [r]; positivity
  have hr_le : ∀ m : ℕ, r m ≤ 1 / 4 := fun m ↦ by
    dsimp only [r]
    have h1 : Real.exp (-(m : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) m])
    linarith
  let C : ℕ → Set Space3 := fun m ↦
    {x : Space3 | x 0 ∈ Set.Icc (-(r m)) (r m) ∧ x 1 ∈ Set.Icc (-(r m)) (r m) ∧
      x 2 ∈ Set.Icc (1 : ℝ) 2}
  have hC_meas : ∀ m : ℕ, MeasurableSet (C m) := fun m ↦ measurableSet_space3_box (r m)
  have hC_sub : ∀ m : ℕ, C m ⊆ sceneBoxΩ₀ := fun m x ⟨h0, h1, h2⟩ ↦
    ⟨⟨by linarith [h0.1, hr_le m], by linarith [h0.2, hr_le m]⟩,
      ⟨by linarith [h1.1, hr_le m], by linarith [h1.2, hr_le m]⟩, h2⟩
  let σ_fn : ℕ → Space3 → ℝ := fun m ↦ (C m).indicator (fun _ ↦ -(4 * (m : ℝ)))
  have hσ_sm : ∀ m : ℕ, StronglyMeasurable (σ_fn m) := fun m ↦
    measurable_const.stronglyMeasurable.indicator (hC_meas m)
  have hσ_bd : ∀ m : ℕ, ∀ x : Space3, |σ_fn m x| ≤ 4 * (m : ℝ) := fun m x ↦ by
    dsimp only [σ_fn]; by_cases hx : x ∈ C m
    · rw [Set.indicator_of_mem hx, abs_neg, abs_of_nonneg (by positivity)]
    · rw [Set.indicator_of_notMem hx, abs_zero]; positivity
  have hσ_memTop : ∀ m : ℕ, MemLp (σ_fn m) ⊤ (volume.restrict sceneBoxΩ₀) := fun m ↦
    memLp_top_of_bound (hσ_sm m).aestronglyMeasurable (4 * (m : ℝ))
      (Eventually.of_forall fun x ↦ by simpa only [Real.norm_eq_abs] using hσ_bd m x)
  let seq : ℕ → RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS :=
    fun m ↦ ((hσ_memTop m).toLp (σ_fn m), 0)
  have hSeq_ae1 : ∀ m : ℕ, ((seq m).1 : Space3 → ℝ) =ᵐ[volume.restrict sceneBoxΩ₀] σ_fn m :=
    fun m ↦ MemLp.coeFn_toLp (hσ_memTop m)
  have hSeq_ae2 : ∀ m : ℕ,
      ((seq m).2 : Space3 → RGBSpherical ConstSphericalRKHS) =ᵐ[volume.restrict sceneBoxΩ₀] 0 :=
    fun _ ↦ Lp.coeFn_zero _ _ _
  have hInd_σ : ∀ m : ℕ, sceneBoxΩ₀.indicator (σ_fn m) = σ_fn m := fun m ↦
    Set.indicator_eq_self.mpr fun x hx ↦
      hC_sub m (Set.support_indicator_subset (s := C m) (f := fun _ ↦ -(4 * (m : ℝ))) hx)
  -- Step 1: L² convergence to 0
  have hTendstoZero :
      Tendsto (fun m ↦ lInftyPairToL2 sceneBoxΩ₀ volume_sceneBoxΩ₀_ne_top (seq m)) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simp_rw [sub_zero]
    have hNormSq : ∀ m : ℕ,
        ‖lInftyPairToL2 sceneBoxΩ₀ volume_sceneBoxΩ₀_ne_top (seq m)‖ ^ 2 =
          4 * (m : ℝ) ^ 2 * Real.exp (-2 * (m : ℝ)) := fun m ↦ by
      rw [WithLp.prod_norm_sq_eq_of_L2]
      have h2zero :
          WithLp.snd (lInftyPairToL2 sceneBoxΩ₀ volume_sceneBoxΩ₀_ne_top (seq m)) = 0 := by
        apply Lp.ext
        filter_upwards [lInftyPairToL2_snd_ae sceneBoxΩ₀ volume_sceneBoxΩ₀_ne_top (seq m),
          hSeq_ae2 m, Lp.coeFn_zero (RGBSpherical ConstSphericalRKHS) 2
            (volume.restrict sceneBoxΩ₀)] with x h1 h2 h3
        exact (h1.trans h2).trans h3.symm
      rw [h2zero, norm_zero, zero_pow (by norm_num), add_zero]
      have hIntEq :
          ‖WithLp.fst (lInftyPairToL2 sceneBoxΩ₀ volume_sceneBoxΩ₀_ne_top (seq m))‖ ^ 2 =
          ∫ x in sceneBoxΩ₀, (σ_fn m x) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [lInftyPairToL2_fst_ae sceneBoxΩ₀ volume_sceneBoxΩ₀_ne_top (seq m),
          hSeq_ae1 m] with x h1 h2
        change ⟪((WithLp.ofLp (lInftyPairToL2 sceneBoxΩ₀ volume_sceneBoxΩ₀_ne_top (seq m))).1 :
          Space3 → ℝ) x,
          ((WithLp.ofLp (lInftyPairToL2 sceneBoxΩ₀ volume_sceneBoxΩ₀_ne_top (seq m))).1 :
            Space3 → ℝ) x⟫_ℝ = _
        rw [h1, h2, RCLike.inner_apply, RCLike.conj_to_real, sq]
      rw [hIntEq]
      have hSqFun :
          (fun x : Space3 ↦ (σ_fn m x) ^ 2) = (C m).indicator (fun _ ↦ (4 * (m : ℝ)) ^ 2) := by
        ext x; dsimp only [σ_fn]; by_cases hx : x ∈ C m
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; ring
        · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; simp
      rw [hSqFun, setIntegral_indicator (hC_meas m), Set.inter_eq_right.mpr (hC_sub m),
        setIntegral_const, smul_eq_mul, Measure.real, volume_space3_box (hr_pos m).le,
        ENNReal.toReal_ofReal (sq_nonneg _)]
      dsimp only [r]
      rw [show (2 * (1 / 4 * Real.exp (-(m : ℝ)))) ^ 2 * (4 * (m : ℝ)) ^ 2 =
        4 * (m : ℝ) ^ 2 * (Real.exp (-(m : ℝ)) * Real.exp (-(m : ℝ))) by ring,
        ← Real.exp_add, show -(m : ℝ) + -(m : ℝ) = -2 * (m : ℝ) by ring]
    have hSqrt := (Real.continuous_sqrt.tendsto 0).comp norm_sq_tendsto_zero_aux
    rw [Real.sqrt_zero] at hSqrt
    refine hSqrt.congr fun m ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← hNormSq m, Real.sqrt_sq (norm_nonneg _)]
  -- Step 2: Genuine ray & pixel integrability for every m
  have hInt : ∀ m : ℕ,
      (∀ p' : PixelPlane, IntegrableOn
        (fun s : ℝ ↦ boundedLpRep sceneBoxΩ₀ (seq m).1 (cameraRay pinholeCam₀ p' s))
        (Set.Icc (1 : ℝ) 2) volume) ∧
      Integrable (fun p' : PixelPlane ↦ k₀ (p' - 0) • volumeRender
        (boundedLpRep sceneBoxΩ₀ (seq m).1) (boundedLpRep sceneBoxΩ₀ (seq m).2)
        b₀ 1 2 (cameraRay pinholeCam₀ p') (cameraRayUnitDir pinholeCam₀ p')) volume := by
    intro m
    refine ⟨fun p' ↦ ?_, ?_⟩
    · exact integrableOn_Icc_of_bound
        ((stronglyMeasurable_boundedLpRep measurableSet_sceneBoxΩ₀ (seq m).1).comp_measurable
          ((continuous_cameraRay pinholeCam₀).measurable.comp
            (measurable_const.prodMk measurable_id)))
        (M := ‖(seq m).1‖) fun s _ ↦ norm_boundedLpRep_le (seq m).1 _
    · obtain ⟨M_K, hMK0, hMK⟩ :=
        exists_bound_kerFun ConstSphericalRKHS continuous_kernel_constSphericalRKHS
      have hsm1 := stronglyMeasurable_boundedLpRep measurableSet_sceneBoxΩ₀ (seq m).1
      have hsm2 := stronglyMeasurable_boundedLpRep measurableSet_sceneBoxΩ₀ (seq m).2
      refine memLp_one_iff_integrable.mp (memLp_piLpThree_of_apply fun k ↦
        memLp_one_iff_integrable.mpr ?_)
      have hT_sm : StronglyMeasurable fun p' : PixelPlane ↦
          transmittance (boundedLpRep sceneBoxΩ₀ (seq m).1) (cameraRay pinholeCam₀ p') 1 2 := by
        simp_rw [transmittance_def]
        exact Real.continuous_exp.comp_stronglyMeasurable
          (stronglyMeasurable_setIntegral_Icc
            (measurable_const : Measurable fun _ : PixelPlane ↦ (1 : ℝ))
            (measurable_const : Measurable fun _ : PixelPlane ↦ (2 : ℝ))
            (hsm1.comp_measurable (continuous_cameraRay pinholeCam₀).measurable)).neg
      have hPre_sm : StronglyMeasurable fun p' : PixelPlane ↦
          prefixVolumeRender (boundedLpRep sceneBoxΩ₀ (seq m).1)
            (boundedLpRep sceneBoxΩ₀ (seq m).2) 1 2
            (cameraRay pinholeCam₀ p') (cameraRayUnitDir pinholeCam₀ p') k := by
        have hT_prod : StronglyMeasurable fun ps : PixelPlane × ℝ ↦
            transmittance (boundedLpRep sceneBoxΩ₀ (seq m).1)
              (cameraRay pinholeCam₀ ps.1) 1 ps.2 := by
          simp_rw [transmittance_def]
          exact Real.continuous_exp.comp_stronglyMeasurable
            (stronglyMeasurable_setIntegral_Icc
              (measurable_const : Measurable fun _ : PixelPlane × ℝ ↦ (1 : ℝ)) measurable_snd
              (hsm1.comp_measurable ((continuous_cameraRay pinholeCam₀).measurable.comp
                ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))).neg
        have hc_eval : StronglyMeasurable fun ps : PixelPlane × ℝ ↦
            ((boundedLpRep sceneBoxΩ₀ (seq m).2 (cameraRay pinholeCam₀ ps.1 ps.2) k :
              ConstSphericalRKHS) (cameraRayUnitDir pinholeCam₀ ps.1)) :=
          (continuous_rkhs_eval ConstSphericalRKHS
            continuous_kernel_constSphericalRKHS).comp_stronglyMeasurable
            (((continuous_cameraRayUnitDir pinholeCam₀_det_ne_zero).measurable.comp
              measurable_fst).stronglyMeasurable.prodMk
              ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ConstSphericalRKHS)
                k).comp_stronglyMeasurable
                (hsm2.comp_measurable (continuous_cameraRay pinholeCam₀).measurable)))
        simp_rw [prefixVolumeRender_apply]
        exact stronglyMeasurable_setIntegral_Icc
          (measurable_const : Measurable fun _ : PixelPlane ↦ (1 : ℝ))
          (measurable_const : Measurable fun _ : PixelPlane ↦ (2 : ℝ))
          ((hT_prod.mul (hsm1.comp_measurable (continuous_cameraRay pinholeCam₀).measurable)).mul
            hc_eval)
      have hVol_sm : StronglyMeasurable fun p' : PixelPlane ↦
          volumeRender (boundedLpRep sceneBoxΩ₀ (seq m).1) (boundedLpRep sceneBoxΩ₀ (seq m).2)
            b₀ 1 2 (cameraRay pinholeCam₀ p') (cameraRayUnitDir pinholeCam₀ p') k := by
        simp_rw [volumeRender_apply]; exact hPre_sm.add (hT_sm.mul_const (b₀ k))
      let B_k : ℝ :=
        Real.exp (‖(seq m).1‖ * (2 - 1)) * ‖(seq m).1‖ * (M_K * ‖(seq m).2‖) * (2 - 1) +
        Real.exp (‖(seq m).1‖ * (2 - 1)) * |b₀ k|
      have hk0_int : Integrable (fun p' : PixelPlane ↦ k₀ (p' - 0)) volume := by
        simpa only [sub_zero] using integrable_antialiasBump₀
      refine (hk0_int.norm.mul_const B_k).mono'
        ((hk0_int.aestronglyMeasurable.mul hVol_sm.aestronglyMeasurable).congr
          (Eventually.of_forall fun p' ↦ by simp only [Pi.mul_apply, PiLp.smul_apply, smul_eq_mul]))
        (Eventually.of_forall fun p' ↦ ?_)
      rw [PiLp.smul_apply, smul_eq_mul, norm_mul, Real.norm_eq_abs (volumeRender _ _ _ _ _ _ _ k)]
      exact mul_le_mul_of_nonneg_left
        (abs_volumeRender_le hMK0 hMK (norm_nonneg (seq m).1) (norm_nonneg (seq m).2)
          (norm_boundedLpRep_le (seq m).1) (norm_boundedLpRep_le (seq m).2) b₀ (by norm_num) _ _ k)
        (norm_nonneg _)
  -- Step 3: Loss divergence to +∞
  have hDiv : Tendsto (fun m ↦ radianceLossL2 sceneBoxΩ₀ (HS := ConstSphericalRKHS) cams k₀ b₀ 1 2
      pixels targets (lInftyPairToL2 sceneBoxΩ₀ volume_sceneBoxΩ₀_ne_top (seq m))) atTop atTop := by
    refine tendsto_atTop_mono (fun m ↦ ?_) exp_four_mul_tendsto_atTop
    rw [radianceLossL2_lInftyPairToL2 measurableSet_sceneBoxΩ₀ volume_sceneBoxΩ₀_ne_top
      (fun _ ↦ pinholeCam₀_focal_ne_zero) (fun _ ↦ pinholeCam₀_det_ne_zero) k₀ b₀ 2 zero_lt_one
      pixels targets (seq m)]
    rw [radianceLoss_def]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one,
      div_one, one_mul, sub_zero, pixels, targets]
    have hRenderEq :
        antialiasedRenderLInfty sceneBoxΩ₀ pinholeCam₀ k₀ b₀ 1 2 (seq m) 0 =
          antialiasedRender pinholeCam₀ k₀ b₀ 1 2 (σ_fn m)
            (0 : Space3 → RGBSpherical ConstSphericalRKHS) 0 := by
      have hInd0 : sceneBoxΩ₀.indicator (0 : Space3 → RGBSpherical ConstSphericalRKHS) = 0 := by
        ext x; simp
      rw [antialiasedRenderLInfty_def, antialiasedRender_congr_ae measurableSet_sceneBoxΩ₀
        pinholeCam₀_focal_ne_zero pinholeCam₀_det_ne_zero k₀ b₀ 2 zero_lt_one
        (hSeq_ae1 m) (hSeq_ae2 m) 0, hInd_σ m, hInd0]
    have hChan0 : (1 / 16 : ℝ) * Real.exp (2 * (m : ℝ)) ≤
        antialiasedRenderLInfty sceneBoxΩ₀ pinholeCam₀ k₀ b₀ 1 2 (seq m) 0 0 := by
      rw [hRenderEq]
      let f_pix : PixelPlane → ℝ := fun p' ↦
        k₀ p' * transmittance (σ_fn m) (cameraRay pinholeCam₀ p') 1 2
      have hf_sm : StronglyMeasurable fun p' : PixelPlane ↦
          transmittance (σ_fn m) (cameraRay pinholeCam₀ p') 1 2 := by
        simp_rw [transmittance_def]
        exact Real.continuous_exp.comp_stronglyMeasurable
          (stronglyMeasurable_setIntegral_Icc
            (measurable_const : Measurable fun _ : PixelPlane ↦ (1 : ℝ))
            (measurable_const : Measurable fun _ : PixelPlane ↦ (2 : ℝ))
            ((hσ_sm m).comp_measurable (continuous_cameraRay pinholeCam₀).measurable)).neg
      have hf_int : Integrable f_pix volume := by
        refine (integrable_antialiasBump₀.norm.mul_const (Real.exp (4 * (m : ℝ) * (2 - 1)))).mono'
          (integrable_antialiasBump₀.aestronglyMeasurable.mul hf_sm.aestronglyMeasurable)
          (Eventually.of_forall fun p' ↦ ?_)
        dsimp only [f_pix]; rw [norm_mul, Real.norm_eq_abs (transmittance _ _ _ _),
          abs_of_pos (transmittance_pos _ _ _ _)]
        exact mul_le_mul_of_nonneg_left
          (transmittance_le_exp_mul (hσ_bd m) (by positivity) _ (by norm_num) le_rfl)
          (norm_nonneg _)
      have hVec_int : Integrable (fun p' : PixelPlane ↦ k₀ (p' - 0) •
          volumeRender (σ_fn m) (0 : Space3 → RGBSpherical ConstSphericalRKHS) b₀ 1 2
            (cameraRay pinholeCam₀ p') (cameraRayUnitDir pinholeCam₀ p')) volume := by
        have hEqVec : (fun p' : PixelPlane ↦ k₀ (p' - 0) •
            volumeRender (σ_fn m) (0 : Space3 → RGBSpherical ConstSphericalRKHS) b₀ 1 2
              (cameraRay pinholeCam₀ p') (cameraRayUnitDir pinholeCam₀ p')) =
            fun p' ↦ f_pix p' • b₀ := by
          funext p'; rw [sub_zero, volumeRender_zero_color, smul_smul]
        rw [hEqVec]; exact hf_int.smul_const b₀
      let proj0 : RGBVec →L[ℝ] ℝ := (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)).comp
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).toContinuousLinearMap
      have hApply0 : antialiasedRender pinholeCam₀ k₀ b₀ 1 2 (σ_fn m)
          (0 : Space3 → RGBSpherical ConstSphericalRKHS) 0 0 = ∫ p' : PixelPlane, f_pix p' := by
        rw [antialiasedRender_def]
        change proj0 (∫ p' : PixelPlane, k₀ (p' - 0) •
          volumeRender (σ_fn m) (0 : Space3 → RGBSpherical ConstSphericalRKHS) b₀ 1 2
            (cameraRay pinholeCam₀ p') (cameraRayUnitDir pinholeCam₀ p')) = _
        rw [← proj0.integral_comp_comm hVec_int]
        refine integral_congr_ae (Eventually.of_forall fun p' ↦ ?_)
        dsimp only [Function.comp_apply, proj0, f_pix]
        rw [sub_zero, volumeRender_zero_color, smul_smul]
        simp [b₀]
      rw [hApply0]
      let S_m : Set PixelPlane :=
        {p : PixelPlane |
          p 0 ∈ Set.Icc (-(r m / 2)) (r m / 2) ∧ p 1 ∈ Set.Icc (-(r m / 2)) (r m / 2)}
      have hSm_meas : MeasurableSet S_m := measurableSet_pixel_square (r m / 2)
      have hNonneg : ∀ p' : PixelPlane, 0 ≤ f_pix p' := fun p' ↦
        mul_nonneg (antialiasBump₀_nonneg p') (transmittance_pos _ _ _ _).le
      have hLowerS : ∀ p' ∈ S_m, f_pix p' = Real.exp (4 * (m : ℝ)) := by
        intro p' hp'
        have hNorm : ‖p'‖ ≤ 1 / 4 := by
          have hsq : ‖p'‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            have h0 : |p' 0| ≤ 1 / 8 :=
              (abs_le.mpr hp'.1).trans (by linarith [hr_le m])
            have h1 : |p' 1| ≤ 1 / 8 :=
              (abs_le.mpr hp'.2).trans (by linarith [hr_le m])
            have h0sq : ‖p' 0‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
              rw [Real.norm_eq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (p' 0)]) h0
            have h1sq : ‖p' 1‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
              rw [Real.norm_eq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (p' 1)]) h1
            linarith
          nlinarith [norm_nonneg p']
        have hk1 : k₀ p' = 1 := antialiasBump₀.one_of_mem_closedBall (by
          rw [Metric.mem_closedBall, dist_zero_right]; exact hNorm)
        have hRayInC : ∀ s ∈ Set.Icc (1 : ℝ) 2, cameraRay pinholeCam₀ p' s ∈ C m := by
          intro s hs
          rw [cameraRay_pinholeCam₀]
          refine ⟨?_, ?_, by simpa using hs⟩
          · simp only [Matrix.cons_val_zero, Set.mem_Icc]
            have h0 := abs_le.mpr hp'.1
            have habs : |s * p' 0| ≤ r m := by
              rw [abs_mul, abs_of_nonneg (by linarith [hs.1])]
              calc s * |p' 0| ≤ 2 * (r m / 2) := mul_le_mul hs.2 h0 (abs_nonneg _) (by norm_num)
                _ = r m := by ring
            exact abs_le.mp habs
          · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, Set.mem_Icc]
            have h1 := abs_le.mpr hp'.2
            have habs : |-(s * p' 1)| ≤ r m := by
              rw [abs_neg, abs_mul, abs_of_nonneg (by linarith [hs.1])]
              calc s * |p' 1| ≤ 2 * (r m / 2) := mul_le_mul hs.2 h1 (abs_nonneg _) (by norm_num)
                _ = r m := by ring
            exact abs_le.mp habs
        have hT : transmittance (σ_fn m) (cameraRay pinholeCam₀ p') 1 2 =
            Real.exp (4 * (m : ℝ)) := by
          rw [transmittance_def]
          have hIntC : ∫ s in Set.Icc (1 : ℝ) 2, σ_fn m (cameraRay pinholeCam₀ p' s) =
              -(4 * (m : ℝ)) := by
            rw [setIntegral_congr_fun measurableSet_Icc fun s hs ↦
              Set.indicator_of_mem (hRayInC s hs) _]
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
              show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one, ENNReal.toReal_one, one_mul]
          rw [hIntC, neg_neg]
        dsimp only [f_pix]; rw [hk1, one_mul, hT]
      have hMono : ∫ p' in S_m, f_pix p' ≤ ∫ p' : PixelPlane, f_pix p' :=
        setIntegral_le_integral hf_int (Eventually.of_forall hNonneg)
      have hSVal : ∫ p' in S_m, f_pix p' = (1 / 16 : ℝ) * Real.exp (2 * (m : ℝ)) := by
        rw [setIntegral_congr_fun hSm_meas hLowerS, setIntegral_const, smul_eq_mul, Measure.real,
          volume_pixel_square (by linarith [hr_pos m]), ENNReal.toReal_ofReal (sq_nonneg _)]
        dsimp only [r]
        rw [show (2 * (1 / 4 * Real.exp (-(m : ℝ)) / 2)) ^ 2 * Real.exp (4 * (m : ℝ)) =
          (1 / 16 : ℝ) * ((Real.exp (-(m : ℝ)) * Real.exp (-(m : ℝ))) * Real.exp (4 * (m : ℝ)))
          by ring, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring
      linarith
    have hNorm0 : (1 / 16 : ℝ) * Real.exp (2 * (m : ℝ)) ≤
        ‖antialiasedRenderLInfty sceneBoxΩ₀ pinholeCam₀ k₀ b₀ 1 2 (seq m) 0‖ :=
      hChan0.trans ((le_abs_self _).trans (by
        simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le
          (antialiasedRenderLInfty sceneBoxΩ₀ pinholeCam₀ k₀ b₀ 1 2 (seq m) 0) 0))
    have hSq : ((1 / 16 : ℝ) * Real.exp (2 * (m : ℝ))) ^ 2 ≤
        ‖antialiasedRenderLInfty sceneBoxΩ₀ pinholeCam₀ k₀ b₀ 1 2 (seq m) 0‖ ^ 2 :=
      pow_le_pow_left₀ (by positivity) hNorm0 2
    calc (1 / 512 : ℝ) * Real.exp (4 * (m : ℝ))
        = (1 / 2 : ℝ) * ((1 / 16 : ℝ) * Real.exp (2 * (m : ℝ))) ^ 2 := by
          rw [mul_pow, sq (Real.exp (2 * (m : ℝ))), ← Real.exp_add,
            show 2 * (m : ℝ) + 2 * (m : ℝ) = 4 * (m : ℝ) by ring]
          ring
      _ ≤ (1 / 2 : ℝ) * ‖antialiasedRenderLInfty sceneBoxΩ₀ pinholeCam₀ k₀ b₀ 1 2 (seq m) 0‖ ^ 2 :=
          by linarith
  have hNotCont : ¬ ContinuousAt (radianceLossL2 sceneBoxΩ₀ (HS := ConstSphericalRKHS)
      cams k₀ b₀ 1 2 pixels targets) 0 := by
    intro hCont
    have hConv : Tendsto (fun m ↦ radianceLossL2 sceneBoxΩ₀ (HS := ConstSphericalRKHS)
        cams k₀ b₀ 1 2 pixels targets (lInftyPairToL2 sceneBoxΩ₀ volume_sceneBoxΩ₀_ne_top (seq m)))
        atTop (𝓝 (radianceLossL2 sceneBoxΩ₀ (HS := ConstSphericalRKHS) cams k₀ b₀ 1 2
          pixels targets 0)) := hCont.tendsto.comp hTendstoZero
    exact not_tendsto_nhds_of_tendsto_atTop hDiv _ hConv
  exact ⟨⟨seq, hTendstoZero, hInt, hDiv⟩, hNotCont, fun hDiff ↦ hNotCont hDiff.continuousAt⟩

/-! ### Non-vacuity witness for `differentiable_radianceLoss` and `fderiv_radianceLoss_eq_inner` -/

private lemma antialiasedRenderLInfty_zero_eq (k : PixelPlane → ℝ) (b₀ : RGBVec) :
    antialiasedRenderLInfty sceneBoxΩ₀ pinholeCam₀ k b₀ 1 2
      (0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS) 0 = (∫ p' : PixelPlane, k p') • b₀ := by
  have hInd0_r : sceneBoxΩ₀.indicator (0 : Space3 → ℝ) = 0 := by ext x; simp
  have hInd0_c : sceneBoxΩ₀.indicator (0 : Space3 → RGBSpherical ConstSphericalRKHS) = 0 := by
    ext x; simp
  have h01 : ((0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS).1 : Space3 → ℝ)
      =ᵐ[volume.restrict sceneBoxΩ₀] 0 := Lp.coeFn_zero ℝ ⊤ (volume.restrict sceneBoxΩ₀)
  have h02 : ((0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS).2 :
      Space3 → RGBSpherical ConstSphericalRKHS) =ᵐ[volume.restrict sceneBoxΩ₀] 0 :=
    Lp.coeFn_zero (RGBSpherical ConstSphericalRKHS) ⊤ (volume.restrict sceneBoxΩ₀)
  rw [antialiasedRenderLInfty_def, antialiasedRender_congr_ae measurableSet_sceneBoxΩ₀
    pinholeCam₀_focal_ne_zero pinholeCam₀_det_ne_zero k b₀ 2 zero_lt_one h01 h02 0,
    hInd0_r, hInd0_c, antialiasedRender_def]
  have hEq : (fun p' : PixelPlane ↦ k (p' - 0) •
      volumeRender (0 : Space3 → ℝ) (0 : Space3 → RGBSpherical ConstSphericalRKHS) b₀ 1 2
        (cameraRay pinholeCam₀ p') (cameraRayUnitDir pinholeCam₀ p')) =
      fun p' ↦ k p' • b₀ := by
    funext p'
    rw [sub_zero, volumeRender_zero_color, transmittance_def]
    simp [Real.exp_zero]
  rw [hEq, integral_smul_const]

private lemma radianceGradSigmaFun_zero_ae (k : PixelPlane → ℝ) :
    radianceGradSigmaFun sceneBoxΩ₀ (fun _ : Fin 1 ↦ pinholeCam₀) k
      (EuclideanSpace.single 0 (1 : ℝ)) 1 2 (fun _ _ : Fin 1 ↦ 0) (fun _ _ : Fin 1 ↦ 0)
      (0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS) =ᵐ[volume.restrict sceneBoxΩ₀]
      fun x : Space3 ↦
        -((∫ p' : PixelPlane, k p') * (k (cameraPixel pinholeCam₀ x) / (x 2) ^ 2)) := by
  let b₀ : RGBVec := EuclideanSpace.single 0 (1 : ℝ)
  have hRender0 := antialiasedRenderLInfty_zero_eq k b₀
  have h0_ae1 : ((0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS).1 : Space3 → ℝ)
      =ᵐ[volume.restrict sceneBoxΩ₀] 0 := Lp.coeFn_zero _ _ _
  have h0_ae2 : ((0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS).2 :
      Space3 → RGBSpherical ConstSphericalRKHS) =ᵐ[volume.restrict sceneBoxΩ₀] 0 :=
    Lp.coeFn_zero _ _ _
  have hRay0 : ∀ᵐ x ∂(volume.restrict sceneBoxΩ₀),
      ∀ᵐ s ∂(volume.restrict (Set.Icc (1 : ℝ) 2)),
        sceneBoxΩ₀.indicator ((0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS).1 : Space3 → ℝ)
          (cameraRay pinholeCam₀ (cameraPixel pinholeCam₀ x) s) = 0 ∧
        sceneBoxΩ₀.indicator ((0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS).2 :
          Space3 → RGBSpherical ConstSphericalRKHS)
          (cameraRay pinholeCam₀ (cameraPixel pinholeCam₀ x) s) = 0 := by
    have hVol1 : sceneBoxΩ₀.indicator
        ((0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS).1 : Space3 → ℝ) =ᵐ[volume] 0 := by
      have hInd0 : sceneBoxΩ₀.indicator (0 : Space3 → ℝ) = 0 := by ext x; simp
      simpa only [hInd0] using
        (ae_eq_restrict_iff_indicator_ae_eq measurableSet_sceneBoxΩ₀).mp h0_ae1
    have hVol2 : sceneBoxΩ₀.indicator ((0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS).2 :
        Space3 → RGBSpherical ConstSphericalRKHS) =ᵐ[volume] 0 := by
      have hInd0 : sceneBoxΩ₀.indicator (0 : Space3 → RGBSpherical ConstSphericalRKHS) = 0 := by
        ext x; simp
      simpa only [hInd0] using
        (ae_eq_restrict_iff_indicator_ae_eq measurableSet_sceneBoxΩ₀).mp h0_ae2
    have hPix1 := ae_ray_of_ae_space3 pinholeCam₀_focal_ne_zero pinholeCam₀_det_ne_zero
      zero_lt_one (t_far := 2) hVol1
    have hPix2 := ae_ray_of_ae_space3 pinholeCam₀_focal_ne_zero pinholeCam₀_det_ne_zero
      zero_lt_one (t_far := 2) hVol2
    have hPixBoth : ∀ᵐ p' ∂volume, ∀ᵐ s ∂(volume.restrict (Set.Icc (1 : ℝ) 2)),
        sceneBoxΩ₀.indicator ((0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS).1 : Space3 → ℝ)
          (cameraRay pinholeCam₀ p' s) = 0 ∧
        sceneBoxΩ₀.indicator ((0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS).2 :
          Space3 → RGBSpherical ConstSphericalRKHS)
          (cameraRay pinholeCam₀ p' s) = 0 := by
      filter_upwards [hPix1, hPix2] with p' h1 h2
      filter_upwards [h1, h2] with s hs1 hs2
      exact ⟨hs1, hs2⟩
    filter_upwards [ae_restrict_of_ae (ae_frustum_of_ae_pixel pinholeCam₀_focal_ne_zero
      pinholeCam₀_det_ne_zero zero_lt_one (t_far := 2) hPixBoth),
      ae_restrict_mem measurableSet_sceneBoxΩ₀] with x hx hxΩ
    exact hx (by rw [cameraDepth_pinholeCam₀]; exact hxΩ.2.2)
  filter_upwards [h0_ae2, hRay0, ae_restrict_mem measurableSet_sceneBoxΩ₀] with x h02x hrx hxΩ
  rw [radianceGradSigmaFun_def]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Nat.cast_one,
    div_one, one_mul]
  have hDepth : cameraDepth pinholeCam₀ x = x 2 := cameraDepth_pinholeCam₀ x
  have hDepthMem : cameraDepth pinholeCam₀ x ∈ Set.Icc (1 : ℝ) 2 := by
    rw [hDepth]; exact hxΩ.2.2
  have hw : cameraFrustumWeight 1 pinholeCam₀ 1 2 x = 1 / (x 2) ^ 2 := by
    rw [cameraFrustumWeight_def, Set.indicator_of_mem hDepthMem, hDepth]
    simp [pinholeCam₀, Matrix.det_diagonal, Fin.prod_univ_three]
  have hc_x : sceneBoxΩ₀.indicator ((0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS).2 :
      Space3 → RGBSpherical ConstSphericalRKHS) x = 0 := by
    rw [Set.indicator_of_mem hxΩ, h02x]; rfl
  have hT_all : ∀ u ∈ Set.Icc (1 : ℝ) 2,
      transmittance (sceneBoxΩ₀.indicator
        ((0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS).1 : Space3 → ℝ))
        (cameraRay pinholeCam₀ (cameraPixel pinholeCam₀ x)) 1 u = 1 := fun u hu ↦ by
    rw [transmittance_def]
    have hsub : ∀ᵐ s ∂(volume.restrict (Set.Icc (1 : ℝ) u)),
        sceneBoxΩ₀.indicator ((0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS).1 : Space3 → ℝ)
          (cameraRay pinholeCam₀ (cameraPixel pinholeCam₀ x) s) = 0 :=
      (hrx.mono fun _ h ↦ h.1).filter_mono
        (ae_mono (Measure.restrict_mono (Set.Icc_subset_Icc_right hu.2) le_rfl))
    rw [integral_congr_ae hsub, integral_zero, neg_zero, Real.exp_zero]
  have hPre_all : ∀ u ∈ Set.Icc (1 : ℝ) 2, ∀ k_ch : Fin 3,
      prefixVolumeRender
        (sceneBoxΩ₀.indicator ((0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS).1 :
          Space3 → ℝ))
        (sceneBoxΩ₀.indicator ((0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS).2 :
          Space3 → RGBSpherical ConstSphericalRKHS))
        1 u (cameraRay pinholeCam₀ (cameraPixel pinholeCam₀ x))
        (cameraUnitDir pinholeCam₀ x) k_ch = 0 := fun u hu k_ch ↦ by
    rw [prefixVolumeRender_apply]
    have hsub : ∀ᵐ s ∂(volume.restrict (Set.Icc (1 : ℝ) u)),
        sceneBoxΩ₀.indicator ((0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS).1 : Space3 → ℝ)
          (cameraRay pinholeCam₀ (cameraPixel pinholeCam₀ x) s) = 0 :=
      (hrx.mono fun _ h ↦ h.1).filter_mono
        (ae_mono (Measure.restrict_mono (Set.Icc_subset_Icc_right hu.2) le_rfl))
    refine (integral_congr_ae ?_).trans (integral_zero ℝ ℝ)
    filter_upwards [hsub] with s hs; rw [hs, mul_zero, zero_mul]
  rw [hw, Fin.sum_univ_three]
  have hDiff_k : ∀ k_ch : Fin 3, antialiasedColorDiff sceneBoxΩ₀ pinholeCam₀ k b₀ 1 2
      (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 0)
      (0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS) x k_ch =
      ((∫ p' : PixelPlane, k p') * b₀ k_ch) * k (cameraPixel pinholeCam₀ x) := fun k_ch ↦ by
    rw [antialiasedColorDiff_apply]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, sub_zero,
      hRender0, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
  let σ0_ext : Space3 → ℝ :=
    sceneBoxΩ₀.indicator ((0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS).1 : Space3 → ℝ)
  let c0_ext : Space3 → RGBSpherical ConstSphericalRKHS :=
    sceneBoxΩ₀.indicator ((0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS).2 :
      Space3 → RGBSpherical ConstSphericalRKHS)
  have hTerm_k : ∀ k_ch : Fin 3,
      (transmittance σ0_ext (cameraRay pinholeCam₀ (cameraPixel pinholeCam₀ x)) 1
          (cameraDepth pinholeCam₀ x) *
          ((c0_ext x k_ch : ConstSphericalRKHS) (cameraUnitDir pinholeCam₀ x)) -
        (volumeRender σ0_ext c0_ext b₀ 1 2
            (cameraRay pinholeCam₀ (cameraPixel pinholeCam₀ x))
            (cameraUnitDir pinholeCam₀ x) k_ch -
          prefixVolumeRender σ0_ext c0_ext 1 (cameraDepth pinholeCam₀ x)
            (cameraRay pinholeCam₀ (cameraPixel pinholeCam₀ x))
            (cameraUnitDir pinholeCam₀ x) k_ch)) = -b₀ k_ch := fun k_ch ↦ by
    dsimp only [σ0_ext, c0_ext]
    rw [hc_x, volumeRender_apply, hPre_all 2 ⟨by norm_num, le_rfl⟩ k_ch,
      hPre_all (cameraDepth pinholeCam₀ x) hDepthMem k_ch, hT_all 2 ⟨by norm_num, le_rfl⟩]
    simp
  change 1 / (x 2) ^ 2 *
      (antialiasedColorDiff sceneBoxΩ₀ pinholeCam₀ k b₀ 1 2 (fun _ ↦ 0) (fun _ ↦ 0) 0 x 0 *
          (transmittance σ0_ext (cameraRay pinholeCam₀ (cameraPixel pinholeCam₀ x)) 1
              (cameraDepth pinholeCam₀ x) *
              ((c0_ext x 0 : ConstSphericalRKHS) (cameraUnitDir pinholeCam₀ x)) -
            (volumeRender σ0_ext c0_ext b₀ 1 2
                (cameraRay pinholeCam₀ (cameraPixel pinholeCam₀ x))
                (cameraUnitDir pinholeCam₀ x) 0 -
              prefixVolumeRender σ0_ext c0_ext 1 (cameraDepth pinholeCam₀ x)
                (cameraRay pinholeCam₀ (cameraPixel pinholeCam₀ x))
                (cameraUnitDir pinholeCam₀ x) 0)) +
        antialiasedColorDiff sceneBoxΩ₀ pinholeCam₀ k b₀ 1 2 (fun _ ↦ 0) (fun _ ↦ 0) 0 x 1 *
          (transmittance σ0_ext (cameraRay pinholeCam₀ (cameraPixel pinholeCam₀ x)) 1
              (cameraDepth pinholeCam₀ x) *
              ((c0_ext x 1 : ConstSphericalRKHS) (cameraUnitDir pinholeCam₀ x)) -
            (volumeRender σ0_ext c0_ext b₀ 1 2
                (cameraRay pinholeCam₀ (cameraPixel pinholeCam₀ x))
                (cameraUnitDir pinholeCam₀ x) 1 -
              prefixVolumeRender σ0_ext c0_ext 1 (cameraDepth pinholeCam₀ x)
                (cameraRay pinholeCam₀ (cameraPixel pinholeCam₀ x))
                (cameraUnitDir pinholeCam₀ x) 1)) +
        antialiasedColorDiff sceneBoxΩ₀ pinholeCam₀ k b₀ 1 2 (fun _ ↦ 0) (fun _ ↦ 0) 0 x 2 *
          (transmittance σ0_ext (cameraRay pinholeCam₀ (cameraPixel pinholeCam₀ x)) 1
              (cameraDepth pinholeCam₀ x) *
              ((c0_ext x 2 : ConstSphericalRKHS) (cameraUnitDir pinholeCam₀ x)) -
            (volumeRender σ0_ext c0_ext b₀ 1 2
                (cameraRay pinholeCam₀ (cameraPixel pinholeCam₀ x))
                (cameraUnitDir pinholeCam₀ x) 2 -
              prefixVolumeRender σ0_ext c0_ext 1 (cameraDepth pinholeCam₀ x)
                (cameraRay pinholeCam₀ (cameraPixel pinholeCam₀ x))
                (cameraUnitDir pinholeCam₀ x) 2))) = _
  rw [hDiff_k 0, hDiff_k 1, hDiff_k 2, hTerm_k 0, hTerm_k 1, hTerm_k 2]
  have hb00 : b₀ 0 = 1 := by simp [b₀]
  have hb01 : b₀ 1 = 0 := by simp [b₀]
  have hb02 : b₀ 2 = 0 := by simp [b₀]
  rw [hb00, hb01, hb02]; ring

/-- Joint non-vacuity witness demonstrating that all hypotheses of `differentiable_radianceLoss`
and `fderiv_radianceLoss_eq_inner` hold simultaneously on the concrete compact 3D scene
`sceneBoxΩ₀`, genuine spherical RKHS `ConstSphericalRKHS`, valid pinhole camera `pinholeCam₀`,
and smooth compactly supported non-negative antialiasing filter `antialiasBump₀`, with strictly
non-zero Fréchet derivative and strictly non-zero $L^2(\Omega)$ Riesz gradient at `0`. -/
theorem radianceLoss_nonvacuous_witness :
    let cams : Fin 1 → PinholeCamera := fun _ ↦ pinholeCam₀
    let k₀ : PixelPlane → ℝ := (antialiasBump₀ : PixelPlane → ℝ)
    let b₀ : RGBVec := EuclideanSpace.single 0 (1 : ℝ)
    let pixels : Fin 1 → Fin 1 → PixelPlane := fun _ _ ↦ 0
    let targets : Fin 1 → Fin 1 → RGBVec := fun _ _ ↦ 0
    Differentiable ℝ (radianceLoss sceneBoxΩ₀ (HS := ConstSphericalRKHS) cams k₀ b₀ 1 2
        pixels targets) ∧
    (∀ v : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS,
      fderiv ℝ (radianceLoss sceneBoxΩ₀ (HS := ConstSphericalRKHS) cams k₀ b₀ 1 2
          pixels targets) 0 v =
        ⟪radianceGradL2 measurableSet_sceneBoxΩ₀ continuous_kernel_constSphericalRKHS
            (fun _ ↦ pinholeCam₀_focal_ne_zero) (fun _ ↦ pinholeCam₀_det_ne_zero)
            integrable_antialiasBump₀ memLp_two_antialiasBump₀ b₀ zero_lt_one (t_far := 2)
            (by norm_num) pixels targets (0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS),
          lInftyPairToL2 sceneBoxΩ₀ volume_sceneBoxΩ₀_ne_top v⟫_ℝ) ∧
    fderiv ℝ (radianceLoss sceneBoxΩ₀ (HS := ConstSphericalRKHS) cams k₀ b₀ 1 2
        pixels targets) 0 ≠ 0 ∧
    radianceGradL2 measurableSet_sceneBoxΩ₀ continuous_kernel_constSphericalRKHS
        (fun _ ↦ pinholeCam₀_focal_ne_zero) (fun _ ↦ pinholeCam₀_det_ne_zero)
        integrable_antialiasBump₀ memLp_two_antialiasBump₀ b₀ zero_lt_one (t_far := 2) (by norm_num)
        pixels targets (0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS) ≠ 0 := by
  intro cams k₀ b₀ pixels targets
  have hDiff := differentiable_radianceLoss measurableSet_sceneBoxΩ₀
    continuous_kernel_constSphericalRKHS (HS := ConstSphericalRKHS)
    (cams := cams) (fun _ ↦ pinholeCam₀_focal_ne_zero) (fun _ ↦ pinholeCam₀_det_ne_zero)
    integrable_antialiasBump₀ b₀ zero_lt_one (t_far := 2) (by norm_num) pixels targets
  have hInner := fun v ↦ fderiv_radianceLoss_eq_inner measurableSet_sceneBoxΩ₀
    volume_sceneBoxΩ₀_ne_top continuous_kernel_constSphericalRKHS (HS := ConstSphericalRKHS)
    (cams := cams) (fun _ ↦ pinholeCam₀_focal_ne_zero) (fun _ ↦ pinholeCam₀_det_ne_zero)
    integrable_antialiasBump₀ memLp_two_antialiasBump₀ b₀ zero_lt_one (t_far := 2) (by norm_num)
    pixels targets (0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS) v
  have hOne_mem : MemLp (fun _ : Space3 ↦ (1 : ℝ)) ⊤ (volume.restrict sceneBoxΩ₀) :=
    memLp_top_const (1 : ℝ)
  let v₁ : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS := (hOne_mem.toLp (fun _ ↦ (1 : ℝ)), 0)
  have hv1_ae : (v₁.1 : Space3 → ℝ) =ᵐ[volume.restrict sceneBoxΩ₀] fun _ ↦ (1 : ℝ) :=
    MemLp.coeFn_toLp hOne_mem
  have hv2_ae : (v₁.2 : Space3 → RGBSpherical ConstSphericalRKHS) =ᵐ[volume.restrict sceneBoxΩ₀]
      0 := Lp.coeFn_zero _ _ _
  let I_k : ℝ := ∫ p' : PixelPlane, k₀ p'
  have hIk_pos : 0 < I_k := by
    let S₀ : Set PixelPlane :=
      {p : PixelPlane | p 0 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) ∧ p 1 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8)}
    have hS0_meas : MeasurableSet S₀ := measurableSet_pixel_square (1 / 8)
    have hOnS0 : ∀ p' ∈ S₀, k₀ p' = 1 := fun p' hp' ↦ antialiasBump₀.one_of_mem_closedBall <| by
      rw [Metric.mem_closedBall, dist_zero_right]
      change ‖p'‖ ≤ 1 / 4
      have hsq : ‖p'‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have h0 : ‖p' 0‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          rw [Real.norm_eq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (p' 0)]) (abs_le.mpr hp'.1)
        have h1 : ‖p' 1‖ ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
          rw [Real.norm_eq_abs]
          exact sq_le_sq' (by linarith [abs_nonneg (p' 1)]) (abs_le.mpr hp'.2)
        linarith
      nlinarith [norm_nonneg p']
    have hS0_int : ∫ p' in S₀, k₀ p' = (1 / 16 : ℝ) := by
      rw [setIntegral_congr_fun hS0_meas hOnS0, setIntegral_const, smul_eq_mul, Measure.real,
        volume_pixel_square (by norm_num), ENNReal.toReal_ofReal (sq_nonneg _)]
      norm_num
    have hLe : ∫ p' in S₀, k₀ p' ≤ I_k :=
      setIntegral_le_integral integrable_antialiasBump₀ (Eventually.of_forall antialiasBump₀_nonneg)
    linarith
  have hFderivNeg :
      fderiv ℝ (radianceLoss sceneBoxΩ₀ (HS := ConstSphericalRKHS) cams k₀ b₀ 1 2
        pixels targets) 0 v₁ < 0 := by
    rw [fderiv_radianceLoss_eq_integral measurableSet_sceneBoxΩ₀
      continuous_kernel_constSphericalRKHS (fun _ ↦ pinholeCam₀_focal_ne_zero)
      (fun _ ↦ pinholeCam₀_det_ne_zero) integrable_antialiasBump₀ b₀ zero_lt_one (t_far := 2)
      (by norm_num) pixels targets 0 v₁]
    let gFun : Space3 → ℝ := fun x ↦ -(I_k * (k₀ (cameraPixel pinholeCam₀ x) / (x 2) ^ 2))
    have hAeEq : (fun x : Space3 ↦
        radianceGradSigmaFun sceneBoxΩ₀ cams k₀ b₀ 1 2 pixels targets
            (0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS) x * v₁.1 x +
          ⟪radianceGradColorFun sceneBoxΩ₀ cams k₀ b₀ 1 2 pixels targets
            (0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS) x, v₁.2 x⟫_ℝ)
        =ᵐ[volume.restrict sceneBoxΩ₀] gFun := by
      filter_upwards [radianceGradSigmaFun_zero_ae k₀, hv1_ae, hv2_ae] with x hg hv1x hv2x
      rw [hv1x, hv2x, Pi.zero_apply, inner_zero_right, add_zero, mul_one, hg]
    rw [integral_congr_ae hAeEq]
    have hNegInt : IntegrableOn (fun x : Space3 ↦ -gFun x) sceneBoxΩ₀ volume := by
      have hg_int : Integrable gFun (volume.restrict sceneBoxΩ₀) := by
        refine Integrable.congr ?_ hAeEq
        have hgrad := integrableOn_radianceGradSigmaFun measurableSet_sceneBoxΩ₀
          continuous_kernel_constSphericalRKHS (fun _ ↦ pinholeCam₀_focal_ne_zero)
          (fun _ ↦ pinholeCam₀_det_ne_zero) integrable_antialiasBump₀ b₀ zero_lt_one (t_far := 2)
          (by norm_num) pixels targets (0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS)
        refine hgrad.congr ?_
        filter_upwards [hv1_ae, hv2_ae] with x hv1x hv2x
        rw [hv1x, hv2x, Pi.zero_apply, inner_zero_right, add_zero, mul_one]
      exact hg_int.neg
    have hPos : 0 < ∫ x in sceneBoxΩ₀, (-gFun x) := by
      let B_pos : Set Space3 :=
        {x : Space3 | x 0 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) ∧
          x 1 ∈ Set.Icc (-(1 / 8 : ℝ)) (1 / 8) ∧ x 2 ∈ Set.Icc (1 : ℝ) 2}
      have hBp_meas : MeasurableSet B_pos := measurableSet_space3_box (1 / 8)
      have hBp_sub : B_pos ⊆ sceneBoxΩ₀ := fun x ⟨h0, h1, h2⟩ ↦
        ⟨⟨by linarith [h0.1], by linarith [h0.2]⟩, ⟨by linarith [h1.1], by linarith [h1.2]⟩, h2⟩
      have hNonneg : ∀ x ∈ sceneBoxΩ₀, 0 ≤ -gFun x := fun x _ ↦ by
        dsimp only [gFun]; rw [neg_neg]
        exact mul_nonneg hIk_pos.le (div_nonneg (antialiasBump₀_nonneg _) (sq_nonneg _))
      have hLowerBp : ∀ x ∈ B_pos, I_k / 4 ≤ -gFun x := fun x hx ↦ by
        dsimp only [gFun]; rw [neg_neg]
        have hPixNorm : ‖cameraPixel pinholeCam₀ x‖ ≤ 1 / 4 := by
          rw [cameraPixel_pinholeCam₀]
          have hsq : ‖(WithLp.toLp 2 ![x 0 / x 2, -(x 1 / x 2)] : PixelPlane)‖ ^ 2 ≤
              (1 / 4 : ℝ) ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, abs_neg,
              abs_div]
            have hx2_pos : 1 ≤ x 2 := hx.2.2.1
            have h0 : |x 0| / |x 2| ≤ 1 / 8 := by
              rw [abs_of_pos (by linarith : 0 < x 2)]
              exact (div_le_self (abs_nonneg _) hx2_pos).trans (abs_le.mpr hx.1)
            have h1 : |x 1| / |x 2| ≤ 1 / 8 := by
              rw [abs_of_pos (by linarith : 0 < x 2)]
              exact (div_le_self (abs_nonneg _) hx2_pos).trans (abs_le.mpr hx.2.1)
            have h0sq : (|x 0| / |x 2|) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
              sq_le_sq' (by linarith [div_nonneg (abs_nonneg (x 0)) (abs_nonneg (x 2))]) h0
            have h1sq : (|x 1| / |x 2|) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
              sq_le_sq' (by linarith [div_nonneg (abs_nonneg (x 1)) (abs_nonneg (x 2))]) h1
            linarith
          nlinarith [norm_nonneg (WithLp.toLp 2 ![x 0 / x 2, -(x 1 / x 2)] : PixelPlane)]
        have hk1 : k₀ (cameraPixel pinholeCam₀ x) = 1 :=
          antialiasBump₀.one_of_mem_closedBall (by
            rw [Metric.mem_closedBall, dist_zero_right]; exact hPixNorm)
        rw [hk1]
        have hx2_sq : (x 2) ^ 2 ≤ 4 := by nlinarith [hx.2.2.1, hx.2.2.2]
        have hInv : 1 / 4 ≤ 1 / (x 2) ^ 2 :=
          one_div_le_one_div_of_le (by nlinarith [hx.2.2.1]) hx2_sq
        calc I_k / 4 = I_k * (1 / 4) := by ring
          _ ≤ I_k * (1 / (x 2) ^ 2) := mul_le_mul_of_nonneg_left hInv hIk_pos.le
      have hIntSub : ∫ x in B_pos, (-gFun x) ≤ ∫ x in sceneBoxΩ₀, (-gFun x) :=
        setIntegral_mono_set hNegInt
          ((ae_restrict_iff' measurableSet_sceneBoxΩ₀).mpr (Eventually.of_forall hNonneg))
          (Eventually.of_forall hBp_sub)
      have hConstLe : ∫ x in B_pos, (I_k / 4 : ℝ) ≤ ∫ x in B_pos, (-gFun x) :=
        setIntegral_mono_on (integrableOn_const (by
          rw [volume_space3_box (by norm_num)]; exact ENNReal.ofReal_lt_top.ne))
          (hNegInt.mono_set hBp_sub) hBp_meas hLowerBp
      have hConstVal : ∫ x in B_pos, (I_k / 4 : ℝ) = I_k / 64 := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, volume_space3_box (by norm_num),
          ENNReal.toReal_ofReal (sq_nonneg _)]
        ring
      linarith
    have hNegEq : ∫ x in sceneBoxΩ₀, (-gFun x) = -(∫ x in sceneBoxΩ₀, gFun x) :=
      integral_neg gFun
    linarith
  have hFderivNe : fderiv ℝ (radianceLoss sceneBoxΩ₀ (HS := ConstSphericalRKHS) cams k₀ b₀ 1 2
      pixels targets) 0 ≠ 0 := by
    intro h0
    have := congrArg (fun L ↦ L v₁) h0
    simp only [zero_apply] at this
    linarith
  have hGradNe : radianceGradL2 measurableSet_sceneBoxΩ₀ continuous_kernel_constSphericalRKHS
      (fun _ ↦ pinholeCam₀_focal_ne_zero) (fun _ ↦ pinholeCam₀_det_ne_zero)
      integrable_antialiasBump₀ memLp_two_antialiasBump₀ b₀ zero_lt_one (t_far := 2) (by norm_num)
      pixels targets (0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS) ≠ 0 := by
    intro h0
    have hval := hInner v₁
    rw [h0, inner_zero_left] at hval
    linarith
  exact ⟨hDiff, hInner, hFderivNe, hGradNe⟩

/-! ### Counterexamples: antialiasing filter $L^1$ and $L^2$ integrability sharpness -/

/-- A non-negative filter `k : PixelPlane → ℝ` having non-empty support need not make the
antialiasing pixel integrand Bochner-integrable even at the zero field `(0, 0)` on `sceneBoxΩ₀`:
for the constant filter `k = 1`, the pixel convolution integrand diverges on `PixelPlane`. -/
theorem not_integrable_antialiasedRender_const_kernel :
    let kConst : PixelPlane → ℝ := fun _ ↦ 1
    let b₀ : RGBVec := EuclideanSpace.single 0 (1 : ℝ)
    (Function.support kConst).Nonempty ∧
    ¬ Integrable (fun p' : PixelPlane ↦ kConst (p' - 0) •
        volumeRender (0 : Space3 → ℝ) (0 : Space3 → RGBSpherical ConstSphericalRKHS) b₀ 1 2
          (cameraRay pinholeCam₀ p') (cameraRayUnitDir pinholeCam₀ p')) volume := by
  intro kConst b₀
  refine ⟨⟨0, one_ne_zero⟩, ?_⟩
  have hEq : (fun p' : PixelPlane ↦ kConst (p' - 0) •
      volumeRender (0 : Space3 → ℝ) (0 : Space3 → RGBSpherical ConstSphericalRKHS) b₀ 1 2
        (cameraRay pinholeCam₀ p') (cameraRayUnitDir pinholeCam₀ p')) = fun _ ↦ b₀ := by
    funext p'
    rw [volumeRender_zero_color, transmittance_def]
    simp [kConst, Real.exp_zero]
  rw [hEq, integrable_const_iff]
  rintro (hb0 | hFin)
  · have : b₀ 0 = 0 := by rw [hb0]; simp
    simp [b₀] at this
  · have hUniv : volume (Set.univ : Set PixelPlane) < ⊤ := hFin.measure_univ_lt_top
    have hUnb : ∀ m : ℕ, ENNReal.ofReal ((2 * (m : ℝ)) ^ 2) ≤ volume (Set.univ : Set PixelPlane) :=
      fun m ↦ by
        rw [← volume_pixel_square (Nat.cast_nonneg m)]
        exact measure_mono (Set.subset_univ _)
    let M : ℝ := (volume (Set.univ : Set PixelPlane)).toReal
    obtain ⟨m, hm⟩ := exists_nat_gt (max M 1)
    have hm1 : 1 < (m : ℝ) := lt_of_le_of_lt (le_max_right M 1) hm
    have hmM : M < (2 * (m : ℝ)) ^ 2 := by
      have : M < (m : ℝ) := lt_of_le_of_lt (le_max_left M 1) hm
      nlinarith
    have hLeM : (2 * (m : ℝ)) ^ 2 ≤ M := by
      simpa only [M, ENNReal.toReal_ofReal (sq_nonneg _)] using
        ENNReal.toReal_mono hUniv.ne (hUnb m)
    linarith

private def dyadicPixelPatch (m : ℕ) : Set PixelPlane :=
  {p : PixelPlane | p 0 ∈ Set.Ico ((1 / 2 : ℝ) ^ (m + 4)) ((1 / 2 : ℝ) ^ (m + 3)) ∧
    p 1 ∈ Set.Icc (0 : ℝ) (1 / 8)}

private lemma measurableSet_dyadicPixelPatch (m : ℕ) : MeasurableSet (dyadicPixelPatch m) :=
  ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0).measurable measurableSet_Ico).inter
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1).measurable measurableSet_Icc)

private lemma disjoint_dyadicPixelPatch {m n : ℕ} (hmn : m ≠ n) :
    Disjoint (dyadicPixelPatch m) (dyadicPixelPatch n) := by
  rw [Set.disjoint_left]
  intro p hpm hpn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have hpow : (1 / 2 : ℝ) ^ (n + 3) ≤ (1 / 2 : ℝ) ^ (m + 4) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [hpm.1.1, hpn.1.2]
  · have hpow : (1 / 2 : ℝ) ^ (m + 3) ≤ (1 / 2 : ℝ) ^ (n + 4) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    linarith [hpn.1.1, hpm.1.2]

private lemma volume_dyadicPixelPatch (m : ℕ) :
    volume (dyadicPixelPatch m) = ENNReal.ofReal ((1 / 128 : ℝ) * (1 / 2 : ℝ) ^ m) := by
  let e : PixelPlane ≃ᵐ (Fin 2 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)
  let S : Set (Fin 2 → ℝ) := Set.univ.pi fun i : Fin 2 ↦
    match i with
    | 0 => Set.Ico ((1 / 2 : ℝ) ^ (m + 4)) ((1 / 2 : ℝ) ^ (m + 3))
    | 1 => Set.Icc (0 : ℝ) (1 / 8)
  have hPre : dyadicPixelPatch m = e ⁻¹' S := by
    ext p; simp only [dyadicPixelPatch, Set.mem_ofPred_eq, Set.mem_preimage, S, Set.mem_univ_pi]
    exact ⟨fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1⟩⟩
  rw [hPre, hmp.measure_preimage (MeasurableSet.univ_pi fun i ↦ by
    fin_cases i
    · exact measurableSet_Ico
    · exact measurableSet_Icc).nullMeasurableSet]
  change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) S = _
  rw [Measure.pi_pi, Fin.prod_univ_two, Real.volume_Ico, Real.volume_Icc]
  have hdiff : (1 / 2 : ℝ) ^ (m + 3) - (1 / 2 : ℝ) ^ (m + 4) = (1 / 16 : ℝ) * (1 / 2 : ℝ) ^ m := by
    ring
  rw [hdiff, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

private def dyadicL1Kernel (p : PixelPlane) : ℝ :=
  ∑' m : ℕ, (dyadicPixelPatch m).indicator (fun _ ↦ (3 / 2 : ℝ) ^ m) p

private lemma dyadicL1Kernel_of_mem {m : ℕ} {p : PixelPlane} (hp : p ∈ dyadicPixelPatch m) :
    dyadicL1Kernel p = (3 / 2 : ℝ) ^ m := by
  rw [dyadicL1Kernel, tsum_eq_single m]
  · exact Set.indicator_of_mem hp _
  · intro n hnm
    exact Set.indicator_of_notMem (Set.disjoint_left.mp (disjoint_dyadicPixelPatch hnm.symm) hp) _

private lemma dyadicL1Kernel_of_notMem {p : PixelPlane} (hp : p ∉ ⋃ m : ℕ, dyadicPixelPatch m) :
    dyadicL1Kernel p = 0 := by
  have h0 : ∀ m : ℕ, (dyadicPixelPatch m).indicator (fun _ ↦ (3 / 2 : ℝ) ^ m) p = 0 :=
    fun m ↦ Set.indicator_of_notMem (fun hm ↦ hp (Set.mem_iUnion.mpr ⟨m, hm⟩)) _
  simp [dyadicL1Kernel, h0]

private lemma dyadicL1Kernel_nonneg (p : PixelPlane) : 0 ≤ dyadicL1Kernel p := by
  by_cases hp : p ∈ ⋃ m : ℕ, dyadicPixelPatch m
  · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hp
    rw [dyadicL1Kernel_of_mem hm]; positivity
  · rw [dyadicL1Kernel_of_notMem hp]

private lemma half_pow_mul_three_halves_sq_pow (m : ℕ) :
    (1 / 2 : ℝ) ^ m * ((3 / 2 : ℝ) ^ m) ^ 2 = (9 / 8 : ℝ) ^ m := by
  rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]
  norm_num

private lemma integrable_dyadicL1Kernel : Integrable dyadicL1Kernel volume := by
  have hIndEq : (⋃ m : ℕ, dyadicPixelPatch m).indicator dyadicL1Kernel = dyadicL1Kernel := by
    ext p
    by_cases hp : p ∈ ⋃ m : ℕ, dyadicPixelPatch m
    · exact Set.indicator_of_mem hp _
    · rw [Set.indicator_of_notMem hp, dyadicL1Kernel_of_notMem hp]
  rw [← hIndEq, integrable_indicator_iff (MeasurableSet.iUnion measurableSet_dyadicPixelPatch)]
  refine integrableOn_iUnion_of_summable_integral_norm
    (fun m ↦ (integrableOn_const (by
      rw [volume_dyadicPixelPatch m]; exact ENNReal.ofReal_lt_top.ne)).congr_fun
      (fun p hp ↦ (dyadicL1Kernel_of_mem hp).symm) (measurableSet_dyadicPixelPatch m)) ?_
  have hIntEq : (fun m : ℕ ↦ ∫ p in dyadicPixelPatch m, ‖dyadicL1Kernel p‖) =
      fun m : ℕ ↦ (1 / 128 : ℝ) * (3 / 4 : ℝ) ^ m := by
    ext m
    rw [setIntegral_congr_fun (measurableSet_dyadicPixelPatch m) (fun p hp ↦ by
      rw [dyadicL1Kernel_of_mem hp, Real.norm_of_nonneg (by positivity)]),
      setIntegral_const, smul_eq_mul, Measure.real, volume_dyadicPixelPatch m,
      ENNReal.toReal_ofReal (by positivity)]
    have hpow : (1 / 2 : ℝ) ^ m * (3 / 2 : ℝ) ^ m = (3 / 4 : ℝ) ^ m := by
      rw [← mul_pow]; norm_num
    linear_combination (1 / 128 : ℝ) * hpow
  rw [hIntEq]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

/-- Even when an antialiasing filter `k : PixelPlane → ℝ` is non-negative, compactly supported with
non-empty support, and integrable (`k ∈ L^1(ℝ²)` — so `radianceLoss` is Fréchet differentiable on
`RadianceLInfty`), if `k ∉ L^2(ℝ²)`, the closed-form density gradient `radianceGradSigmaFun` at
`(0, 0)` fails to belong to $L^2(\Omega_0)$. This establishes sharpness of the `MemLp k_tilde 2`
hypothesis in `fderiv_radianceLoss_eq_inner`. -/
theorem not_memLp_two_radianceGradSigmaFun_of_l1_not_l2 :
    let cams : Fin 1 → PinholeCamera := fun _ ↦ pinholeCam₀
    let b₀ : RGBVec := EuclideanSpace.single 0 (1 : ℝ)
    let pixels : Fin 1 → Fin 1 → PixelPlane := fun _ _ ↦ 0
    let targets : Fin 1 → Fin 1 → RGBVec := fun _ _ ↦ 0
    ∃ k : PixelPlane → ℝ,
      (∀ p, 0 ≤ k p) ∧
      (Function.support k).Nonempty ∧
      HasCompactSupport k ∧
      Integrable k volume ∧
      Differentiable ℝ (radianceLoss sceneBoxΩ₀ (HS := ConstSphericalRKHS) cams k b₀ 1 2
        pixels targets) ∧
      ¬ MemLp k 2 volume ∧
      ¬ MemLp (radianceGradSigmaFun sceneBoxΩ₀ cams k b₀ 1 2 pixels targets
        (0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS)) 2 (volume.restrict sceneBoxΩ₀) := by
  intro cams b₀ pixels targets
  refine ⟨dyadicL1Kernel, dyadicL1Kernel_nonneg, ?_, ?_, integrable_dyadicL1Kernel,
    differentiable_radianceLoss measurableSet_sceneBoxΩ₀ continuous_kernel_constSphericalRKHS
      (fun _ ↦ pinholeCam₀_focal_ne_zero) (fun _ ↦ pinholeCam₀_det_ne_zero)
      integrable_dyadicL1Kernel b₀ zero_lt_one (t_far := 2) (by norm_num) pixels targets, ?_, ?_⟩
  · refine ⟨WithLp.toLp 2 ![(3 / 32 : ℝ), 0], ?_⟩
    rw [Function.mem_support, dyadicL1Kernel_of_mem (m := 0)]
    · norm_num
    · refine ⟨⟨?_, ?_⟩, ?_⟩ <;> simp <;> norm_num
  · refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : PixelPlane) 1) ?_
    intro p hp
    rw [Function.mem_support] at hp
    have hmem : p ∈ ⋃ m : ℕ, dyadicPixelPatch m := by
      by_contra hnot; exact hp (dyadicL1Kernel_of_notMem hnot)
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hmem
    have hp0_ge : 0 ≤ p 0 := le_trans (by positivity) hm.1.1
    have hp0_le : p 0 ≤ 1 / 8 := le_of_lt (lt_of_lt_of_le hm.1.2 (by
      have : (1 / 2 : ℝ) ^ (m + 3) ≤ (1 / 2 : ℝ) ^ 3 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith [show (1 / 2 : ℝ) ^ 3 = 1 / 8 by norm_num]))
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖p‖ ^ 2 ≤ 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Real.norm_eq_abs]
      have h0 : |p 0| ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (p 0)]) (abs_le.mpr ⟨by linarith, hp0_le⟩)
      have h1 : |p 1| ^ 2 ≤ (1 / 8 : ℝ) ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (p 1)]) (abs_le.mpr ⟨by linarith [hm.2.1], hm.2.2⟩)
      linarith
    nlinarith [norm_nonneg p]
  · intro hk2
    have hSqInt : Integrable (fun p : PixelPlane ↦ dyadicL1Kernel p ^ 2) volume := hk2.integrable_sq
    have hBnd : ∀ m : ℕ, (1 / 128 : ℝ) * (9 / 8 : ℝ) ^ m ≤
        ∫ p : PixelPlane, dyadicL1Kernel p ^ 2 := fun m ↦ by
      have hSub : ∫ p in dyadicPixelPatch m, dyadicL1Kernel p ^ 2 ≤
          ∫ p : PixelPlane, dyadicL1Kernel p ^ 2 :=
        setIntegral_le_integral hSqInt (Eventually.of_forall fun p ↦ sq_nonneg _)
      have hVal : ∫ p in dyadicPixelPatch m, dyadicL1Kernel p ^ 2 =
          (1 / 128 : ℝ) * (9 / 8 : ℝ) ^ m := by
        rw [setIntegral_congr_fun (measurableSet_dyadicPixelPatch m) (fun p hp ↦ by
          rw [dyadicL1Kernel_of_mem hp]), setIntegral_const, smul_eq_mul, Measure.real,
          volume_dyadicPixelPatch m, ENNReal.toReal_ofReal (by positivity)]
        linear_combination (1 / 128 : ℝ) * half_pow_mul_three_halves_sq_pow m
      linarith
    have hTend : Tendsto (fun m : ℕ ↦ (1 / 128 : ℝ) * (9 / 8 : ℝ) ^ m) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 9 / 8)).const_mul_atTop
        (by norm_num)
    obtain ⟨m, hm⟩ := (hTend.eventually_gt_atTop (∫ p : PixelPlane, dyadicL1Kernel p ^ 2)).exists
    linarith [hBnd m]
  · intro hGrad2
    have hSqGrad : Integrable (fun x : Space3 ↦
        radianceGradSigmaFun sceneBoxΩ₀ cams dyadicL1Kernel b₀ 1 2 pixels targets
          (0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS) x ^ 2)
        (volume.restrict sceneBoxΩ₀) := hGrad2.integrable_sq
    let I_k : ℝ := ∫ p' : PixelPlane, dyadicL1Kernel p'
    have hIk_pos : 0 < I_k := by
      have hLe : ∫ p in dyadicPixelPatch 0, dyadicL1Kernel p ≤ I_k :=
        setIntegral_le_integral integrable_dyadicL1Kernel
          (Eventually.of_forall dyadicL1Kernel_nonneg)
      have h0 : ∫ p in dyadicPixelPatch 0, dyadicL1Kernel p = 1 / 128 := by
        rw [setIntegral_congr_fun (measurableSet_dyadicPixelPatch 0) (fun p hp ↦
          dyadicL1Kernel_of_mem hp), setIntegral_const, smul_eq_mul, Measure.real,
          volume_dyadicPixelPatch 0, ENNReal.toReal_ofReal (by positivity)]
        norm_num
      linarith
    have hSqAe : (fun x : Space3 ↦
        radianceGradSigmaFun sceneBoxΩ₀ cams dyadicL1Kernel b₀ 1 2 pixels targets
          (0 : RadianceLInfty sceneBoxΩ₀ ConstSphericalRKHS) x ^ 2)
        =ᵐ[volume.restrict sceneBoxΩ₀]
        fun x : Space3 ↦ (I_k * (dyadicL1Kernel (cameraPixel pinholeCam₀ x) / (x 2) ^ 2)) ^ 2 := by
      filter_upwards [radianceGradSigmaFun_zero_ae dyadicL1Kernel] with x hx
      dsimp only [cams, b₀, pixels, targets, I_k] at hx ⊢
      rw [hx]; ring
    have hSqIntTarget : IntegrableOn
        (fun x : Space3 ↦ (I_k * (dyadicL1Kernel (cameraPixel pinholeCam₀ x) / (x 2) ^ 2)) ^ 2)
        sceneBoxΩ₀ volume := hSqGrad.congr hSqAe
    let R : ℕ → Set Space3 := fun m ↦
      {x : Space3 |
        x 0 ∈ Set.Icc ((3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 4))
          ((7 / 4 : ℝ) * (1 / 2 : ℝ) ^ (m + 4)) ∧
        x 1 ∈ Set.Icc (-(1 / 8 : ℝ)) 0 ∧
        x 2 ∈ Set.Icc (1 : ℝ) (3 / 2)}
    have hR_meas : ∀ m : ℕ, MeasurableSet (R m) := fun m ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 0).measurable measurableSet_Icc).inter
        (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 1).measurable measurableSet_Icc).inter
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).measurable measurableSet_Icc))
    have hR_vol : ∀ m : ℕ, volume (R m) = ENNReal.ofReal ((1 / 1024 : ℝ) * (1 / 2 : ℝ) ^ m) :=
      fun m ↦ by
        let e : Space3 ≃ᵐ (Fin 3 → ℝ) := (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
        have hmp : MeasurePreserving e volume volume :=
          EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
        let B : Set (Fin 3 → ℝ) := Set.univ.pi fun i : Fin 3 ↦
          match i with
          | 0 => Set.Icc ((3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 4))
              ((7 / 4 : ℝ) * (1 / 2 : ℝ) ^ (m + 4))
          | 1 => Set.Icc (-(1 / 8 : ℝ)) 0
          | 2 => Set.Icc (1 : ℝ) (3 / 2)
        have hPre : R m = e ⁻¹' B := by
          ext x; simp only [R, Set.mem_ofPred_eq, Set.mem_preimage, B, Set.mem_univ_pi]
          exact ⟨fun ⟨h0, h1, h2⟩ i ↦ by fin_cases i <;> assumption, fun h ↦ ⟨h 0, h 1, h 2⟩⟩
        rw [hPre, hmp.measure_preimage (MeasurableSet.univ_pi fun i ↦ by
          fin_cases i <;> exact measurableSet_Icc).nullMeasurableSet]
        change (Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)) B = _
        rw [Measure.pi_pi, Fin.prod_univ_three]
        simp only [Real.volume_Icc]
        have hd0 : (7 / 4 : ℝ) * (1 / 2 : ℝ) ^ (m + 4) - (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 4) =
            (1 / 64 : ℝ) * (1 / 2 : ℝ) ^ m := by ring
        rw [hd0, show (0 : ℝ) - -(1 / 8) = 1 / 8 by norm_num,
          show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    have hR_sub : ∀ m : ℕ, R m ⊆ sceneBoxΩ₀ := fun m x ⟨h0, h1, h2⟩ ↦ by
      have hpow_le : (1 / 2 : ℝ) ^ (m + 4) ≤ 1 / 16 := by
        calc (1 / 2 : ℝ) ^ (m + 4) ≤ (1 / 2 : ℝ) ^ 4 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 16 := by norm_num
      have hx0_nonneg : 0 ≤ (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 4) := by positivity
      exact ⟨⟨by linarith [h0.1], by linarith [h0.2, hpow_le]⟩,
        ⟨by linarith [h1.1], by linarith [h1.2]⟩,
        ⟨h2.1, by linarith [h2.2]⟩⟩
    let C₀ : ℝ := I_k ^ 2 / 16384
    have hC0_pos : 0 < C₀ := by dsimp only [C₀]; positivity
    have hBnd : ∀ m : ℕ, C₀ * (9 / 8 : ℝ) ^ m ≤
        ∫ x in sceneBoxΩ₀, (I_k * (dyadicL1Kernel (cameraPixel pinholeCam₀ x) / (x 2) ^ 2)) ^ 2 :=
      fun m ↦ by
        have hSub : ∫ x in R m,
            (I_k * (dyadicL1Kernel (cameraPixel pinholeCam₀ x) / (x 2) ^ 2)) ^ 2 ≤
            ∫ x in sceneBoxΩ₀,
              (I_k * (dyadicL1Kernel (cameraPixel pinholeCam₀ x) / (x 2) ^ 2)) ^ 2 :=
          setIntegral_mono_set hSqIntTarget
            ((ae_restrict_iff' measurableSet_sceneBoxΩ₀).mpr (Eventually.of_forall fun _ _ ↦
              sq_nonneg _))
            (Eventually.of_forall (hR_sub m))
        have hLowerOn : ∀ x ∈ R m, (I_k / 4 * (3 / 2 : ℝ) ^ m) ^ 2 ≤
            (I_k * (dyadicL1Kernel (cameraPixel pinholeCam₀ x) / (x 2) ^ 2)) ^ 2 := fun x hx ↦ by
          have hx2_pos : 0 < x 2 := by linarith [hx.2.2.1]
          have hPixMem : cameraPixel pinholeCam₀ x ∈ dyadicPixelPatch m := by
            rw [cameraPixel_pinholeCam₀]
            refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
            · simp only [Matrix.cons_val_zero]
              rw [le_div_iff₀ hx2_pos]
              calc (1 / 2 : ℝ) ^ (m + 4) * x 2 ≤ (1 / 2 : ℝ) ^ (m + 4) * (3 / 2) :=
                    mul_le_mul_of_nonneg_left hx.2.2.2 (by positivity)
                _ = (3 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 4) := by ring
                _ ≤ x 0 := hx.1.1
            · simp only [Matrix.cons_val_zero]
              rw [div_lt_iff₀ hx2_pos]
              have hpow_pos : 0 < (1 / 2 : ℝ) ^ (m + 4) := by positivity
              calc x 0 ≤ (7 / 4 : ℝ) * (1 / 2 : ℝ) ^ (m + 4) := hx.1.2
                _ < 2 * (1 / 2 : ℝ) ^ (m + 4) := by linarith
                _ = (1 / 2 : ℝ) ^ (m + 3) * 1 := by ring
                _ ≤ (1 / 2 : ℝ) ^ (m + 3) * x 2 :=
                    mul_le_mul_of_nonneg_left hx.2.2.1 (by positivity)
            · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
              have : x 1 / x 2 ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx.2.1.2 hx2_pos.le
              linarith
            · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
              rw [← neg_div, div_le_iff₀ hx2_pos]
              nlinarith [hx.2.1.1, hx.2.2.1]
          rw [dyadicL1Kernel_of_mem hPixMem]
          have hx2_sq : (x 2) ^ 2 ≤ 4 := by nlinarith [hx.2.2.1, hx.2.2.2]
          have hBaseLe : I_k / 4 * (3 / 2 : ℝ) ^ m ≤ I_k * ((3 / 2 : ℝ) ^ m / (x 2) ^ 2) := by
            have h1 : (1 / 4 : ℝ) ≤ 1 / (x 2) ^ 2 :=
              one_div_le_one_div_of_le (by nlinarith [hx.2.2.1]) hx2_sq
            have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hIk_pos.le
              (by positivity : 0 ≤ (3 / 2 : ℝ) ^ m))
            linarith [show I_k * (3 / 2 : ℝ) ^ m * (1 / 4) = I_k / 4 * (3 / 2 : ℝ) ^ m by ring,
              show I_k * (3 / 2 : ℝ) ^ m * (1 / (x 2) ^ 2) =
                I_k * ((3 / 2 : ℝ) ^ m / (x 2) ^ 2) by ring]
          exact pow_le_pow_left₀ (by positivity) hBaseLe 2
        have hConstInt : ∫ x in R m, (I_k / 4 * (3 / 2 : ℝ) ^ m) ^ 2 ≤
            ∫ x in R m,
              (I_k * (dyadicL1Kernel (cameraPixel pinholeCam₀ x) / (x 2) ^ 2)) ^ 2 :=
          setIntegral_mono_on (integrableOn_const (by
            rw [hR_vol m]; exact ENNReal.ofReal_lt_top.ne))
            (hSqIntTarget.mono_set (hR_sub m)) (hR_meas m) hLowerOn
        have hConstVal : ∫ x in R m, (I_k / 4 * (3 / 2 : ℝ) ^ m) ^ 2 = C₀ * (9 / 8 : ℝ) ^ m := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, hR_vol m,
            ENNReal.toReal_ofReal (by positivity)]
          dsimp only [C₀]
          linear_combination (I_k ^ 2 / 16384) * half_pow_mul_three_halves_sq_pow m
        linarith
    have hTend : Tendsto (fun m : ℕ ↦ C₀ * (9 / 8 : ℝ) ^ m) atTop atTop :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 9 / 8)).const_mul_atTop hC0_pos
    obtain ⟨m, hm⟩ := (hTend.eventually_gt_atTop
      (∫ x in sceneBoxΩ₀,
        (I_k * (dyadicL1Kernel (cameraPixel pinholeCam₀ x) / (x 2) ^ 2)) ^ 2)).exists
    linarith [hBnd m]

end Papers.arxiv_2606_16926
