module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yifei Xiong, Nianqiao Phyllis Ju, Vinayak
   Rao, "Statistical Properties of Nonparametric MLE under Laplace Noise", arXiv:2608.25997,
   https://arxiv.org/abs/2608.25997. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25997.FourierDeconv

import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Frequency-Split Deconvolution Decomposition (Proposition 4.1)

Formalizes the unit-rescaled Fourier multipliers, integrability of the frequency-split kernels
`k₁`, `k₂`, `K₂`, and the frequency-split decomposition identity (Proposition 4.1, Eq. (6),
Eq. (7)) from Section 4 and Appendix B of `arXiv:2608.25997`.
-/

public section

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal FourierTransform NNReal Real Topology

namespace Papers.arxiv_2608_25997

private lemma continuous_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : ContDiff ℝ 1 f) : Continuous (deriv f) :=
  (show deriv f = fun x ↦ fderiv ℝ f x 1 from funext fun _ ↦ fderiv_apply_one_eq_deriv.symm) ▸
    (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

private lemma lt_abs_of_notMem_Icc {R u : ℝ} (hu : u ∉ Set.Icc (-R) R) : R < |u| := by
  rw [Set.mem_Icc, not_and_or, not_le, not_le] at hu
  exact hu.elim (fun h ↦ lt_of_lt_of_le (by linarith) (neg_le_abs u))
    fun h ↦ lt_of_lt_of_le h (le_abs_self u)

/-- Unit-rescaled low-frequency multiplier `w_{1,η}(u)`. -/
def w1Unit (d : AdmissibleDeconvKernel) (η u : ℝ) : ℂ :=
  paperFourier (fun x ↦ (d.k x : ℂ)) (η * u) * (d.χ u : ℂ) * ((1 + u ^ 2 : ℝ) : ℂ)

/-- Unit-rescaled high-frequency multiplier `w_{2,η}(u)`. -/
def w2Unit (d : AdmissibleDeconvKernel) (η u : ℝ) : ℂ :=
  paperFourier (fun x ↦ (d.k x : ℂ)) (η * u) * ((1 - d.χ u : ℝ) : ℂ) * ((1 + u ^ 2 : ℝ) : ℂ)

/-- Integrated unit high-frequency multiplier `ψ_η(u)`. -/
def ψUnit (d : AdmissibleDeconvKernel) (η u : ℝ) : ℂ := w2Unit d η u / (-Complex.I * u)

/-- Smooth auxiliary extension of `ψUnit` away from `0`. -/
def ψAux (d : AdmissibleDeconvKernel) (η u : ℝ) : ℂ :=
  Complex.I * paperFourier (fun x ↦ (d.k x : ℂ)) (η * u) * ((1 - d.χ u : ℝ) : ℂ) *
    ((u + u⁻¹ : ℝ) : ℂ)

/-- Derivative formula `qAux` for `ψAux`. -/
def qAux (d : AdmissibleDeconvKernel) (η u : ℝ) : ℂ :=
  Complex.I * (
    ((η : ℂ) * deriv (fun s ↦ paperFourier (fun x ↦ (d.k x : ℂ)) s) (η * u) *
      ((1 - d.χ u : ℝ) : ℂ) * ((u + u⁻¹ : ℝ) : ℂ)) +
    (paperFourier (fun x ↦ (d.k x : ℂ)) (η * u) *
      ((-deriv d.χ u : ℝ) : ℂ) * ((u + u⁻¹ : ℝ) : ℂ)) +
    (paperFourier (fun x ↦ (d.k x : ℂ)) (η * u) *
      ((1 - d.χ u : ℝ) : ℂ) * ((1 - u⁻¹ ^ 2 : ℝ) : ℂ)))

/-- Piecewise derivative `qUnit` of `ψUnit`. -/
def qUnit (d : AdmissibleDeconvKernel) (η u : ℝ) : ℂ :=
  if |u| ≤ 1 then 0 else qAux d η u

/-- Definitional unfolding of `w1Unit`. -/
theorem w1Unit_def (d : AdmissibleDeconvKernel) (η u : ℝ) :
    w1Unit d η u = paperFourier (fun x ↦ (d.k x : ℂ)) (η * u) *
      (d.χ u : ℂ) * ((1 + u ^ 2 : ℝ) : ℂ) := by rfl

/-- Definitional unfolding of `w2Unit`. -/
theorem w2Unit_def (d : AdmissibleDeconvKernel) (η u : ℝ) :
    w2Unit d η u = paperFourier (fun x ↦ (d.k x : ℂ)) (η * u) *
      ((1 - d.χ u : ℝ) : ℂ) * ((1 + u ^ 2 : ℝ) : ℂ) := by rfl

/-- Definitional unfolding of `ψUnit`. -/
theorem ψUnit_def (d : AdmissibleDeconvKernel) (η u : ℝ) :
    ψUnit d η u = w2Unit d η u / (-Complex.I * u) := by rfl

/-- Definitional unfolding of `ψAux`. -/
theorem ψAux_def (d : AdmissibleDeconvKernel) (η u : ℝ) :
    ψAux d η u = Complex.I * paperFourier (fun x ↦ (d.k x : ℂ)) (η * u) *
      ((1 - d.χ u : ℝ) : ℂ) * ((u + u⁻¹ : ℝ) : ℂ) := by rfl

/-- Definitional unfolding of `qAux`. -/
theorem qAux_def (d : AdmissibleDeconvKernel) (η u : ℝ) :
    qAux d η u = Complex.I * (
      ((η : ℂ) * deriv (fun s ↦ paperFourier (fun x ↦ (d.k x : ℂ)) s) (η * u) *
        ((1 - d.χ u : ℝ) : ℂ) * ((u + u⁻¹ : ℝ) : ℂ)) +
      (paperFourier (fun x ↦ (d.k x : ℂ)) (η * u) *
        ((-deriv d.χ u : ℝ) : ℂ) * ((u + u⁻¹ : ℝ) : ℂ)) +
      (paperFourier (fun x ↦ (d.k x : ℂ)) (η * u) *
        ((1 - d.χ u : ℝ) : ℂ) * ((1 - u⁻¹ ^ 2 : ℝ) : ℂ))) := by rfl

/-- Definitional unfolding of `qUnit`. -/
theorem qUnit_def (d : AdmissibleDeconvKernel) (η u : ℝ) :
    qUnit d η u = if |u| ≤ 1 then 0 else qAux d η u := by rfl

/-- `C¹` regularity of `w1Unit`. -/
theorem contDiff_w1Unit (d : AdmissibleDeconvKernel) (η : ℝ) : ContDiff ℝ 1 (w1Unit d η) :=
  (((contDiff_paperFourier_k d).comp (contDiff_const.mul contDiff_id)).mul
    (Complex.ofRealCLM.contDiff.comp d.χ_contDiff)).mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_id.pow 2)))

/-- Compact support of `w1Unit`. -/
theorem hasCompactSupport_w1Unit (d : AdmissibleDeconvKernel) (η : ℝ) :
    HasCompactSupport (w1Unit d η) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (-2 : ℝ)) (b := 2))
    fun u hu ↦ by
      by_contra hnot; exact hu (by simp [w1Unit, d.χ_eq_zero u (lt_abs_of_notMem_Icc hnot).le])

private lemma contDiff_w2Unit (d : AdmissibleDeconvKernel) (η : ℝ) : ContDiff ℝ 1 (w2Unit d η) :=
  (((contDiff_paperFourier_k d).comp (contDiff_const.mul contDiff_id)).mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.sub d.χ_contDiff))).mul
    (Complex.ofRealCLM.contDiff.comp (contDiff_const.add (contDiff_id.pow 2)))

private lemma hasCompactSupport_w2Unit (d : AdmissibleDeconvKernel) {η : ℝ} (hη : 0 < η) :
    HasCompactSupport (w2Unit d η) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(d.Rk / η)) (b := d.Rk / η))
    fun u hu ↦ by
      by_contra hnot
      exact hu (by simp [w2Unit, d.fourier_k_supp (η * u) (by
        rw [abs_mul, abs_of_pos hη]; exact (div_lt_iff₀' hη).mp (lt_abs_of_notMem_Icc hnot))])

/-- Vanishing of `ψUnit` on `[-1, 1]`. -/
theorem ψUnit_eq_zero_of_abs_le_one (d : AdmissibleDeconvKernel) (η : ℝ) {u : ℝ}
    (hu : |u| ≤ 1) : ψUnit d η u = 0 := by simp [ψUnit, w2Unit, d.χ_eq_one u hu]

/-- Equivalence `ψUnit = ψAux` away from `0`. -/
theorem ψUnit_eq_ψAux_of_ne_zero (d : AdmissibleDeconvKernel) (η : ℝ) {u : ℝ}
    (hu : u ≠ 0) : ψUnit d η u = ψAux d η u := by
  dsimp only [ψUnit, w2Unit, ψAux]
  have huC : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu
  rw [div_eq_iff (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) huC)]
  push_cast; field_simp [huC]; rw [Complex.I_sq]; ring

private lemma hasDerivAt_ψAux (d : AdmissibleDeconvKernel) (η : ℝ) {u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (ψAux d η) (qAux d η u) u := by
  have hχ : HasDerivAt (fun v : ℝ ↦ ((1 - d.χ v : ℝ) : ℂ)) ((-deriv d.χ u : ℝ) : ℂ) u :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u
      (((contDiff_one_iff_deriv.mp d.χ_contDiff).1 u).hasDerivAt.const_sub 1)
  have hinv : HasDerivAt (fun v : ℝ ↦ ((v + v⁻¹ : ℝ) : ℂ)) ((1 + -(u ^ 2)⁻¹ : ℝ) : ℂ) u :=
    Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id u).fun_add (hasDerivAt_inv hu))
  exact ((((hasDerivAt_paperFourier_k_mul d η u).const_mul Complex.I).fun_mul hχ).fun_mul
    hinv).congr_deriv (by dsimp only [qAux]; push_cast; rw [inv_pow]; ring)

private lemma qAux_eq_zero_of_abs_eq_one (d : AdmissibleDeconvKernel) (η : ℝ) {u : ℝ}
    (hu : |u| = 1) : qAux d η u = 0 := by
  simp [qAux, show 1 - d.χ u = 0 by rw [d.χ_eq_one u hu.le, sub_self],
    deriv_χ_eq_zero_of_abs_le_one d hu.le]

private lemma continuousAt_qAux (d : AdmissibleDeconvKernel) (η : ℝ) {u : ℝ} (hu : u ≠ 0) :
    ContinuousAt (qAux d η) u := by
  have hFk : Continuous (fun v : ℝ ↦ paperFourier (fun x ↦ (d.k x : ℂ)) (η * v)) :=
    (contDiff_paperFourier_k d).continuous.comp (continuous_const.mul continuous_id)
  have hFk' : Continuous (fun v : ℝ ↦
      deriv (fun s ↦ paperFourier (fun x ↦ (d.k x : ℂ)) s) (η * v)) :=
    (continuous_deriv (contDiff_paperFourier_k d)).comp (continuous_const.mul continuous_id)
  have hχ : Continuous (fun v : ℝ ↦ ((1 - d.χ v : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_const.sub d.χ_contDiff.continuous)
  have hχ' : Continuous (fun v : ℝ ↦ ((-deriv d.χ v : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_deriv d.χ_contDiff).neg
  have hinv1 : ContinuousAt (fun v : ℝ ↦ ((v + v⁻¹ : ℝ) : ℂ)) u :=
    Complex.continuous_ofReal.continuousAt.comp
      (continuous_id.continuousAt.add (continuousAt_inv₀ hu))
  have hinv2 : ContinuousAt (fun v : ℝ ↦ ((1 - v⁻¹ ^ 2 : ℝ) : ℂ)) u :=
    Complex.continuous_ofReal.continuousAt.comp
      (continuousAt_const.sub ((continuousAt_inv₀ hu).pow 2))
  exact continuousAt_const.fun_mul (((((continuousAt_const.fun_mul hFk'.continuousAt).fun_mul
    hχ.continuousAt).fun_mul hinv1).fun_add ((hFk.continuousAt.fun_mul hχ'.continuousAt).fun_mul
    hinv1)).fun_add ((hFk.continuousAt.fun_mul hχ.continuousAt).fun_mul hinv2))

/-- Pointwise derivative `HasDerivAt (ψUnit d η) (qUnit d η u) u`. -/
theorem hasDerivAt_ψUnit (d : AdmissibleDeconvKernel) (η u : ℝ) :
    HasDerivAt (ψUnit d η) (qUnit d η u) u := by
  rcases lt_trichotomy |u| 1 with hlt | heq | hgt
  · rw [show qUnit d η u = 0 by simp [qUnit, hlt.le]]
    exact (hasDerivAt_const u (0 : ℂ)).congr_of_eventuallyEq <| Eventually.mono
      ((isOpen_lt continuous_abs continuous_const).mem_nhds hlt)
      fun v (hv : |v| < 1) ↦ ψUnit_eq_zero_of_abs_le_one d η hv.le
  · rw [show qUnit d η u = 0 by simp [qUnit, heq.le]]
    have hda1 : ∀ {s : ℝ} (hs : |s| = 1), HasDerivAt (ψAux d η) 0 s := fun hs ↦
      qAux_eq_zero_of_abs_eq_one d η hs ▸ hasDerivAt_ψAux d η (fun h0 ↦ by subst h0; norm_num at hs)
    rcases (abs_eq zero_le_one).mp heq with rfl | rfl
    · have hIic : HasDerivWithinAt (ψUnit d η) 0 (Set.Iic 1) 1 :=
        (hasDerivWithinAt_const (1 : ℝ) (Set.Iic 1) (0 : ℂ)).congr_of_eventuallyEq (by
          filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num) :
            Set.Ioo (-1 : ℝ) 2 ∈ 𝓝 1), self_mem_nhdsWithin] with v hv1 hv2
          exact ψUnit_eq_zero_of_abs_le_one d η (abs_le.mpr ⟨hv1.1.le, hv2⟩))
          (ψUnit_eq_zero_of_abs_le_one d η (by norm_num))
      have hIci : HasDerivWithinAt (ψUnit d η) 0 (Set.Ici 1) 1 :=
        (hda1 (by norm_num)).hasDerivWithinAt.congr_of_eventuallyEq (by
          filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one)] with v hv
          exact ψUnit_eq_ψAux_of_ne_zero d η hv.ne') (ψUnit_eq_ψAux_of_ne_zero d η one_ne_zero)
      rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (1 : ℝ))]; exact hIic.union hIci
    · have hIic : HasDerivWithinAt (ψUnit d η) 0 (Set.Iic (-1)) (-1) :=
        (hda1 (by norm_num)).hasDerivWithinAt.congr_of_eventuallyEq (by
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (by norm_num) :
            Set.Iio (0 : ℝ) ∈ 𝓝 (-1))] with v hv; exact ψUnit_eq_ψAux_of_ne_zero d η hv.ne)
          (ψUnit_eq_ψAux_of_ne_zero d η (by norm_num))
      have hIci : HasDerivWithinAt (ψUnit d η) 0 (Set.Ici (-1)) (-1) :=
        (hasDerivWithinAt_const (-1 : ℝ) (Set.Ici (-1)) (0 : ℂ)).congr_of_eventuallyEq (by
          filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (by norm_num) (by norm_num) :
            Set.Ioo (-2 : ℝ) 1 ∈ 𝓝 (-1)), self_mem_nhdsWithin] with v hv1 hv2
          exact ψUnit_eq_zero_of_abs_le_one d η (abs_le.mpr ⟨hv2, hv1.2.le⟩))
          (ψUnit_eq_zero_of_abs_le_one d η (by norm_num))
      rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (-1 : ℝ))]; exact hIic.union hIci
  · rw [show qUnit d η u = qAux d η u by simp [qUnit, hgt.not_ge]]
    exact (hasDerivAt_ψAux d η (fun h0 ↦ by subst h0; norm_num at hgt)).congr_of_eventuallyEq <|
      Eventually.mono ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt)
        fun v hv ↦ ψUnit_eq_ψAux_of_ne_zero d η (fun h0 ↦ by subst h0; norm_num at hv)

/-- Continuity of `qUnit d η`. -/
theorem continuous_qUnit (d : AdmissibleDeconvKernel) (η : ℝ) : Continuous (qUnit d η) := by
  refine continuous_iff_continuousAt.mpr fun u ↦ ?_
  rcases lt_trichotomy |u| 1 with hlt | heq | hgt
  · exact continuousAt_const.congr (EventuallyEq.symm <| Eventually.mono
      ((isOpen_lt continuous_abs continuous_const).mem_nhds hlt)
      fun v (hv : |v| < 1) ↦ show qUnit d η v = 0 by simp [qUnit, hv.le])
  · have hne : u ≠ 0 := fun h0 ↦ by subst h0; norm_num at heq
    rw [ContinuousAt, show qUnit d η u = 0 by simp [qUnit, heq.le],
      tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun v ↦ ?_)
      (by simpa [qAux_eq_zero_of_abs_eq_one d η heq] using (continuousAt_qAux d η hne).norm.tendsto)
    dsimp only [qUnit]; split_ifs <;> simp
  · exact (continuousAt_qAux d η (fun h0 ↦ by subst h0; norm_num at hgt)).congr_of_eventuallyEq <|
      Eventually.mono ((isOpen_lt continuous_const continuous_abs).mem_nhds hgt)
        fun v hv ↦ by simp [qUnit, hv.not_ge]

/-- `C¹` regularity of `ψUnit d η`. -/
theorem contDiff_ψUnit (d : AdmissibleDeconvKernel) (η : ℝ) : ContDiff ℝ 1 (ψUnit d η) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun u ↦ (hasDerivAt_ψUnit d η u).differentiableAt, ?_⟩
  rw [show deriv (ψUnit d η) = qUnit d η from funext fun u ↦ (hasDerivAt_ψUnit d η u).deriv]
  exact continuous_qUnit d η

/-- Compact support of `ψUnit d η` for `η > 0`. -/
theorem hasCompactSupport_ψUnit (d : AdmissibleDeconvKernel) {η : ℝ} (hη : 0 < η) :
    HasCompactSupport (ψUnit d η) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(d.Rk / η)) (b := d.Rk / η))
    fun u hu ↦ by
      by_contra hnot
      exact hu (by simp [ψUnit, w2Unit, d.fourier_k_supp (η * u) (by
        rw [abs_mul, abs_of_pos hη]; exact (div_lt_iff₀' hη).mp (lt_abs_of_notMem_Icc hnot))])

/-- Rescaling identity relating `w1` to `w1Unit`. -/
theorem w1_eq_w1Unit (d : AdmissibleDeconvKernel) (h : ℝ) {b : ℝ} (hb : b ≠ 0) :
    w1 d h b = fun t ↦ w1Unit d (h / b) (b * t) := by
  ext t
  rw [w1_def d h b t, w1Unit_def d (h / b) (b * t), ← mul_assoc, div_mul_cancel₀ _ hb, mul_pow]

private lemma w2_eq_w2Unit (d : AdmissibleDeconvKernel) (h : ℝ) {b : ℝ} (hb : b ≠ 0) :
    w2 d h b = fun t ↦ w2Unit d (h / b) (b * t) := by
  ext t; simp only [w2_def, w2Unit]; rw [← mul_assoc, div_mul_cancel₀ _ hb, mul_pow]

private lemma contDiff_w1 (d : AdmissibleDeconvKernel) (h : ℝ) {b : ℝ} (hb : 0 < b) :
    ContDiff ℝ 1 (w1 d h b) :=
  w1_eq_w1Unit d h hb.ne' ▸ (contDiff_w1Unit d (h / b)).comp (contDiff_const.mul contDiff_id)

private lemma hasCompactSupport_w1 (d : AdmissibleDeconvKernel) (h : ℝ) {b : ℝ} (hb : 0 < b) :
    HasCompactSupport (w1 d h b) :=
  w1_eq_w1Unit d h hb.ne' ▸ (hasCompactSupport_w1Unit d (h / b)).comp_isClosedEmbedding
    (Homeomorph.mulLeft₀ b hb.ne').isClosedEmbedding

private lemma contDiff_w2 (d : AdmissibleDeconvKernel) (h : ℝ) {b : ℝ} (hb : 0 < b) :
    ContDiff ℝ 1 (w2 d h b) :=
  w2_eq_w2Unit d h hb.ne' ▸ (contDiff_w2Unit d (h / b)).comp (contDiff_const.mul contDiff_id)

private lemma hasCompactSupport_w2 (d : AdmissibleDeconvKernel) {h b : ℝ}
    (hh : 0 < h) (hb : 0 < b) : HasCompactSupport (w2 d h b) :=
  w2_eq_w2Unit d h hb.ne' ▸ (hasCompactSupport_w2Unit d (div_pos hh hb)).comp_isClosedEmbedding
    (Homeomorph.mulLeft₀ b hb.ne').isClosedEmbedding

/-- Integrability of `k1 d h b` for `b > 0`. -/
theorem integrable_k1 (d : AdmissibleDeconvKernel) (h : ℝ) {b : ℝ} (hb : 0 < b) :
    Integrable (k1 d h b) := by
  rw [show k1 d h b = fun x ↦ Complex.reCLM (paperFourierInv (w1 d h b) x) from
    funext fun x ↦ k1_def d h b x]
  exact Complex.reCLM.integrable_comp (integral_norm_paperFourierInv_le_of_testFunction
    (contDiff_w1 d h hb) (hasCompactSupport_w1 d h hb)).1

/-- Integrability of `k2 d h b` for `h > 0`, `b > 0`. -/
theorem integrable_k2 (d : AdmissibleDeconvKernel) {h b : ℝ} (hh : 0 < h) (hb : 0 < b) :
    Integrable (k2 d h b) := by
  rw [show k2 d h b = fun x ↦ Complex.reCLM (paperFourierInv (w2 d h b) x) from
    funext fun x ↦ k2_def d h b x]
  exact Complex.reCLM.integrable_comp (integral_norm_paperFourierInv_le_of_testFunction
    (contDiff_w2 d h hb) (hasCompactSupport_w2 d hh hb)).1

private lemma hasDerivAt_paperFourierInv_ψUnit (d : AdmissibleDeconvKernel) {η : ℝ} (hη : 0 < η)
    (x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ (paperFourierInv (ψUnit d η) y).re)
      (paperFourierInv (w2Unit d η) x).re x := by
  let ψ := ψUnit d η; have hψ_c : Continuous ψ := (contDiff_ψUnit d η).continuous
  have hψ_s : HasCompactSupport ψ := hasCompactSupport_ψUnit d hη
  have hF := Real.hasDerivAt_fourier (hψ_c.integrable_of_hasCompactSupport hψ_s)
    ((continuous_id.smul hψ_c).integrable_of_hasCompactSupport hψ_s.smul_left) ((2 * Real.pi)⁻¹ * x)
  have hC := (hF.scomp x ((hasDerivAt_id x).const_mul (2 * Real.pi)⁻¹)).const_mul
    (((2 * Real.pi : ℝ) : ℂ)⁻¹)
  rw [show (fun y : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (𝓕 ψ ∘ ((2 * Real.pi)⁻¹ * ·)) y) =
      paperFourierInv ψ from funext fun y ↦ by
    simp only [Function.comp_def, paperFourierInv_eq_fourier, div_eq_inv_mul]] at hC
  have hmul : (fun t : ℝ ↦ (-2 * Real.pi * Complex.I * t) • ψ t) =
      fun t : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ) * w2Unit d η t := by
    ext t; rw [smul_eq_mul]; by_cases ht : t = 0
    · subst ht; simp [ψ, ψUnit, w2Unit, d.χ_eq_one 0 (by norm_num)]
    · dsimp only [ψ, ψUnit]; have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
      field_simp [htC, Complex.I_ne_zero]; push_cast; ring
  have hF_pull : 𝓕 (fun t : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ) * w2Unit d η t) ((2 * Real.pi)⁻¹ * x) =
      ((2 * Real.pi : ℝ) : ℂ) * 𝓕 (w2Unit d η) ((2 * Real.pi)⁻¹ * x) := by
    rw [Real.fourier_eq', Real.fourier_eq', ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun t ↦ by simp only [smul_eq_mul]; ring)
  rw [show ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (((2 * Real.pi)⁻¹ * 1) •
      𝓕 (fun t : ℝ ↦ (-2 * Real.pi * Complex.I * t) • ψ t) ((2 * Real.pi)⁻¹ * x)) =
      paperFourierInv (w2Unit d η) x from by
    rw [hmul, hF_pull, mul_one, Complex.real_smul, Complex.ofReal_inv, paperFourierInv_eq_fourier,
      div_eq_inv_mul]
    have hpiC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    field_simp [hpiC]] at hC
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hC

private lemma integrable_re_paperFourierInv_ψUnit_comp (d : AdmissibleDeconvKernel) {h b : ℝ}
    (hh : 0 < h) (hb : 0 < b) :
    Integrable (fun v : ℝ ↦ (paperFourierInv (ψUnit d (h / b)) (b⁻¹ * v)).re) :=
  Complex.reCLM.integrable_comp ((integral_norm_paperFourierInv_le_of_testFunction
    (contDiff_ψUnit d (h / b)) (hasCompactSupport_ψUnit d (div_pos hh hb))).1.comp_mul_left'
      (inv_ne_zero hb.ne'))

/-- Fourier representation of `K2 d h b`. -/
theorem K2_eq_paperFourierInv_ψUnit (d : AdmissibleDeconvKernel) {h b : ℝ}
    (hh : 0 < h) (hb : 0 < b) (x : ℝ) :
    K2 d h b x = (paperFourierInv (ψUnit d (h / b)) (x / b)).re := by
  let F : ℝ → ℝ := fun v ↦ (paperFourierInv (ψUnit d (h / b)) (b⁻¹ * v)).re
  have hF_deriv : ∀ v : ℝ, HasDerivAt F (k2 d h b v) v := fun v ↦
    ((hasDerivAt_paperFourierInv_ψUnit d (div_pos hh hb) (b⁻¹ * v)).comp v
      ((hasDerivAt_id v).const_mul b⁻¹)).congr_deriv (by
        rw [k2_def, w2_eq_w2Unit d h hb.ne', paperFourierInv_comp_mul_left hb v,
          ← Complex.ofReal_inv, Complex.re_ofReal_mul, mul_one, mul_comm, div_eq_inv_mul v b])
  have hbot : Tendsto F atBot (𝓝 0) := tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := x)
    (fun v _ ↦ hF_deriv v) (integrable_k2 d hh hb).integrableOn
    (integrable_re_paperFourierInv_ψUnit_comp d hh hb).integrableOn
  rw [K2_def, integral_Iic_of_hasDerivAt_of_tendsto' (fun v _ ↦ hF_deriv v)
    (integrable_k2 d hh hb).integrableOn hbot, sub_zero]
  simp only [F, div_eq_inv_mul x b]

/-- Integrability of `K2 d h b` for `h > 0`, `b > 0`. -/
theorem integrable_K2 (d : AdmissibleDeconvKernel) {h b : ℝ} (hh : 0 < h) (hb : 0 < b) :
    Integrable (K2 d h b) :=
  (integrable_re_paperFourierInv_ψUnit_comp d hh hb).congr <| ae_of_all _ fun x ↦ by
    dsimp only; rw [K2_eq_paperFourierInv_ψUnit d hh hb x, div_eq_inv_mul x b]

private lemma integral_sub_left_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (c : ℝ) : ∫ x : ℝ, f (c - x) = ∫ x : ℝ, f x :=
  (Measure.measurePreserving_sub_left volume c).integral_comp
    (Homeomorph.subLeft c).measurableEmbedding f

private lemma integral_sub_right_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (c : ℝ) : ∫ x : ℝ, f (x - c) = ∫ x : ℝ, f x :=
  (measurePreserving_sub_right volume c).integral_comp
    (Homeomorph.subRight c).measurableEmbedding f

private lemma integrable_sub_mul_prod_continuous {𝕜 : Type*} [NormedField 𝕜]
    {f g : ℝ → 𝕜} (hf : Integrable f) (hg : Integrable g)
    (hf_c : Continuous f) (hg_c : Continuous g) :
    Integrable (fun p : ℝ × ℝ ↦ f (p.1 - p.2) * g p.2) (volume.prod volume) := by
  have hm : AEStronglyMeasurable (fun p : ℝ × ℝ ↦ f (p.1 - p.2) * g p.2) (volume.prod volume) :=
    ((hf_c.comp (continuous_fst.sub continuous_snd)).mul
      (hg_c.comp continuous_snd)).aestronglyMeasurable
  rw [integrable_prod_iff' hm]
  refine ⟨ae_of_all _ fun y ↦ (hf.comp_sub_right y).mul_const (g y), ?_⟩
  rw [show (fun y : ℝ ↦ ∫ x : ℝ, ‖f (x - y) * g y‖) = fun y ↦ (∫ x : ℝ, ‖f x‖) * ‖g y‖ from
    funext fun y ↦ by
      simp_rw [norm_mul, integral_mul_const, integral_sub_right_real (fun u ↦ ‖f u‖) y]]
  exact hg.norm.const_mul _

private lemma continuous_k1 (d : AdmissibleDeconvKernel) (h : ℝ) {b : ℝ} (hb : 0 < b) :
    Continuous (k1 d h b) := by
  simp_rw [show (k1 d h b : ℝ → ℝ) = fun x ↦ (paperFourierInv (w1 d h b) x).re from
    funext (k1_def d h b)]
  exact Complex.continuous_re.comp <| continuous_paperFourierInv <|
    (contDiff_w1 d h hb).continuous.integrable_of_hasCompactSupport (hasCompactSupport_w1 d h hb)

private lemma continuous_k2 (d : AdmissibleDeconvKernel) {h b : ℝ} (hh : 0 < h) (hb : 0 < b) :
    Continuous (k2 d h b) := by
  simp_rw [show (k2 d h b : ℝ → ℝ) = fun x ↦ (paperFourierInv (w2 d h b) x).re from
    funext (k2_def d h b)]
  exact Complex.continuous_re.comp <| continuous_paperFourierInv <|
    (contDiff_w2 d h hb).continuous.integrable_of_hasCompactSupport (hasCompactSupport_w2 d hh hb)

/-- Almost-everywhere deconvolution kernel identity:
`scaledKernel d h =ᵐ[volume] fun v ↦ ∫ y, laplaceKernel b (v - y) * (k1 d h b y + k2 d h b y)`. -/
theorem freq_split_kernel_identity (d : AdmissibleDeconvKernel) {h b : ℝ}
    (hh : 0 < h) (hb : 0 < b) :
    scaledKernel d h =ᵐ[volume] fun v : ℝ ↦
      ∫ y : ℝ, laplaceKernel b (v - y) * (k1 d h b y + k2 d h b y) := by
  let f : ℝ → ℂ := fun x ↦ (laplaceKernel b x : ℂ)
  let g : ℝ → ℂ := fun y ↦ ((k1 d h b y + k2 d h b y : ℝ) : ℂ)
  have hf_int : Integrable f := (integrable_laplaceKernel b).ofReal
  have hg_int : Integrable g := ((integrable_k1 d h hb).add (integrable_k2 d hh hb)).ofReal
  have hf_c : Continuous f := Complex.continuous_ofReal.comp (continuous_laplaceKernel b)
  have hg_c : Continuous g :=
    Complex.continuous_ofReal.comp ((continuous_k1 d h hb).add (continuous_k2 d hh hb))
  have hprod := integrable_sub_mul_prod_continuous hf_int hg_int hf_c hg_c
  let c : ℝ → ℂ := fun z ↦ ∫ y : ℝ, f (z - y) * g y
  have hc_c : Continuous c := MeasureTheory.continuous_of_dominated
    (fun z ↦ (hg_int.bdd_mul (hf_c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        change ‖(laplaceKernel b (z - y) : ℂ)‖ ≤ (2 * b)⁻¹
        rw [Complex.norm_real, Real.norm_of_nonneg (laplaceKernel_nonneg b _)]
        exact laplaceKernel_le hb _)).aestronglyMeasurable)
    (fun z ↦ ae_of_all _ fun y ↦ by
      change ‖(laplaceKernel b (z - y) : ℂ) * g y‖ ≤ (2 * b)⁻¹ * ‖g y‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (laplaceKernel_nonneg b _)]
      exact mul_le_mul_of_nonneg_right (laplaceKernel_le hb _) (norm_nonneg _))
    (hg_int.norm.const_mul (2 * b)⁻¹)
    (ae_of_all _ fun y ↦ (hf_c.comp (continuous_id.sub continuous_const)).mul continuous_const)
  have hFc : ∀ t : ℝ, paperFourier c t =
      paperFourier (fun x ↦ (scaledKernel d h x : ℂ)) t := fun t ↦ by
    have hswap_int : Integrable (fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * t * p.1) * (f (p.1 - p.2) * g p.2)) (volume.prod volume) :=
      Integrable.mono hprod ((Complex.continuous_exp.comp (by fun_prop)).mul
        ((hf_c.comp (continuous_fst.sub continuous_snd)).mul
          (hg_c.comp continuous_snd))).aestronglyMeasurable
        (ae_of_all _ fun p ↦ by rw [norm_mul, norm_exp_I_mul, one_mul])
    have hw1_int : Integrable (w1 d h b) :=
      (contDiff_w1 d h hb).continuous.integrable_of_hasCompactSupport (hasCompactSupport_w1 d h hb)
    have hw2_int : Integrable (w2 d h b) :=
      (contDiff_w2 d h hb).continuous.integrable_of_hasCompactSupport (hasCompactSupport_w2 d hh hb)
    rw [paperFourier_def]
    calc ∫ z : ℝ, Complex.exp (Complex.I * t * z) * ∫ y : ℝ, f (z - y) * g y
        = ∫ z : ℝ, ∫ y : ℝ, Complex.exp (Complex.I * t * z) * (f (z - y) * g y) :=
          integral_congr_ae (ae_of_all _ fun z ↦ (integral_const_mul _ _).symm)
      _ = ∫ y : ℝ, ∫ z : ℝ, Complex.exp (Complex.I * t * z) * (f (z - y) * g y) :=
          integral_integral_swap hswap_int
      _ = ∫ y : ℝ, (Complex.exp (Complex.I * t * y) * paperFourier f t) * g y :=
          integral_congr_ae (ae_of_all _ fun y ↦ by
            dsimp only; rw [show (fun z : ℝ ↦ Complex.exp (Complex.I * t * z) * (f (z - y) * g y)) =
              fun z ↦ (Complex.exp (Complex.I * t * ((z - y : ℝ) : ℂ)) * f (z - y)) *
                (Complex.exp (Complex.I * t * y) * g y) from funext fun z ↦ by
              rw [show Complex.I * (t : ℂ) * (z : ℂ) = Complex.I * (t : ℂ) * ((z - y : ℝ) : ℂ) +
                Complex.I * (t : ℂ) * (y : ℂ) by push_cast; ring, Complex.exp_add]; ring,
              integral_mul_const, integral_sub_right_real (fun u ↦ Complex.exp (Complex.I * t * u) *
                f u) y, ← paperFourier_def]; ring)
      _ = paperFourier f t * paperFourier g t := by
          rw [show (fun y : ℝ ↦ (Complex.exp (Complex.I * t * y) * paperFourier f t) * g y) =
              fun y : ℝ ↦ paperFourier f t * (Complex.exp (Complex.I * t * y) * g y) from
              funext fun y ↦ by ring, integral_const_mul, ← paperFourier_def]
      _ = (((1 + b ^ 2 * t ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * (w1 d h b t + w2 d h b t) := by
          congr 1; · exact paperFourier_laplaceKernel hb t
          · have hg_inv : g = paperFourierInv (fun s ↦ w1 d h b s + w2 d h b s) := by
              ext y; dsimp only [g]
              rw [Complex.ofReal_add, ofReal_k1, ofReal_k2, paperFourierInv_def,
                paperFourierInv_def, paperFourierInv_def, ← mul_add, ← integral_add
                  (integrable_exp_neg_I_mul hw1_int y) (integrable_exp_neg_I_mul hw2_int y)]
              congr 2; ext s; ring
            rw [hg_inv]; exact paperFourier_paperFourierInv_eq (hw1_int.add hw2_int)
              (hg_inv ▸ hg_int) ((contDiff_w1 d h hb).continuous.add
                (contDiff_w2 d h hb).continuous).continuousAt
      _ = paperFourier (fun x ↦ (scaledKernel d h x : ℂ)) t := by
          rw [paperFourier_scaledKernel d hh t, show w1 d h b t + w2 d h b t =
              paperFourier (fun x ↦ (d.k x : ℂ)) (h * t) * ((1 + b ^ 2 * t ^ 2 : ℝ) : ℂ) from by
            simp only [w1_def, w2_def]; push_cast; ring, ← mul_assoc,
            mul_comm (((1 + b ^ 2 * t ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) _, mul_assoc, ← Complex.ofReal_mul,
            inv_mul_cancel₀ (by positivity : (1 + b ^ 2 * t ^ 2 : ℝ) ≠ 0),
            Complex.ofReal_one, mul_one]
  have hFc_int : Integrable (paperFourier c) := by
    rw [show paperFourier c = fun t ↦ paperFourier (fun x ↦ (d.k x : ℂ)) (h * t) from
      funext fun t ↦ by rw [hFc t, paperFourier_scaledKernel d hh t]]
    exact ((contDiff_paperFourier_k d).continuous.comp
      (continuous_const.mul continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -(d.Rk / h))
        (b := d.Rk / h)) fun t ht ↦ by by_contra hnot; exact ht (d.fourier_k_supp (h * t) (by
          rw [abs_mul, abs_of_pos hh]; exact (div_lt_iff₀' hh).mp (lt_abs_of_notMem_Icc hnot))))
  have hc_inv : ∀ v : ℝ, c v = paperFourierInv (paperFourier c) v := fun v ↦
    (paperFourierInv_paperFourier_eq hprod.integral_prod_left hFc_int hc_c.continuousAt).symm
  have hsk_ae : paperFourierInv (paperFourier (fun x ↦ (scaledKernel d h x : ℂ))) =ᵐ[volume]
      fun x ↦ (scaledKernel d h x : ℂ) :=
    paperFourierInv_paperFourier_ae_eq (integrable_scaledKernel d h).ofReal
      (memLp_two_scaledKernel d h).ofReal (hFc_int.congr (ae_of_all _ hFc))
  have hcv_ae : (fun x : ℝ ↦ (scaledKernel d h x : ℂ)) =ᵐ[volume] c :=
    hsk_ae.symm.trans (ae_of_all _ fun v ↦ by rw [← funext hFc, ← hc_inv v])
  filter_upwards [hcv_ae] with v hv
  have hre : scaledKernel d h v = (c v).re :=
    (Complex.ofReal_re (scaledKernel d h v)).symm.trans (congrArg Complex.re hv)
  have hof : (∫ y : ℝ, ((laplaceKernel b (v - y) * (k1 d h b y + k2 d h b y) : ℝ) : ℂ)) =
      ((∫ y : ℝ, laplaceKernel b (v - y) * (k1 d h b y + k2 d h b y) : ℝ) : ℂ) :=
    integral_ofReal
  rw [hre]; dsimp only [c, f, g]
  rw [show (fun y : ℝ ↦ (laplaceKernel b (v - y) : ℂ) * ((k1 d h b y + k2 d h b y : ℝ) : ℂ)) =
    fun y : ℝ ↦ ((laplaceKernel b (v - y) * (k1 d h b y + k2 d h b y) : ℝ) : ℂ) from
    funext fun _ ↦ by push_cast; rfl, hof, Complex.ofReal_re]

/-- Frequency-split decomposition (Proposition 4.1, Eq. (6)):
`∫ y, G(x - y) * k_h(y) = ∫ y, M_g(x - y) * k_{1,h,b}(y) + ∫ y, m_g(x - y) * K_{2,h,b}(y)`. -/
theorem freq_split_decomp (d : AdmissibleDeconvKernel) {a b h : ℝ}
    (hb : 0 < b) (hh : 0 < h) (g : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) :
    ∫ y : ℝ, g.cdf (x - y) * scaledKernel d h y =
      (∫ y : ℝ, mixtureCdf b g (x - y) * k1 d h b y) +
        (∫ y : ℝ, mixtureDensity b g (x - y) * K2 d h b y) := by
  have hk1_int := integrable_k1 d h hb; have hk2_int := integrable_k2 d hh hb
  have hK2_int := integrable_K2 d hh hb; have hlap_int := integrable_laplaceKernel b
  have hlap_c := continuous_laplaceKernel b
  have hprod_cdf : ∀ {u : ℝ → ℝ}, Continuous u → Integrable u →
      Integrable (fun p : ℝ × ℝ ↦ g.cdf (x - p.1) * (laplaceKernel b (p.1 - p.2) * u p.2))
        (volume.prod volume) := fun {u} hu_c hu_int ↦
    (integrable_sub_mul_prod_continuous hlap_int hu_int hlap_c hu_c).mono
      ((g.isCdf_cdf.monotone.measurable.comp
        (measurable_const.sub measurable_fst)).aestronglyMeasurable.mul
        (integrable_sub_mul_prod_continuous hlap_int hu_int hlap_c hu_c).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr
          ⟨by linarith [g.isCdf_cdf.nonneg (x - p.1)], g.isCdf_cdf.le_one _⟩))
  have hp1 := hprod_cdf (continuous_k1 d h hb) hk1_int
  have hp2 := hprod_cdf (continuous_k2 d hh hb) hk2_int
  have hlap_mul : ∀ {u : ℝ → ℝ} (hu : Integrable u) (v : ℝ),
      Integrable (fun y : ℝ ↦ laplaceKernel b (v - y) * u y) := fun {u} hu v ↦
    hu.bdd_mul (hlap_c.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (laplaceKernel_nonneg b _)]; exact laplaceKernel_le hb _)
  have hsplit_v : (fun v : ℝ ↦ g.cdf (x - v) * scaledKernel d h v) =ᵐ[volume] fun v : ℝ ↦
      g.cdf (x - v) * (∫ y : ℝ, laplaceKernel b (v - y) * k1 d h b y) +
        g.cdf (x - v) * (∫ y : ℝ, laplaceKernel b (v - y) * k2 d h b y) := by
    filter_upwards [freq_split_kernel_identity d hh hb] with v hv
    rw [hv, show (fun y : ℝ ↦ laplaceKernel b (v - y) * (k1 d h b y + k2 d h b y)) =
      fun y ↦ laplaceKernel b (v - y) * k1 d h b y + laplaceKernel b (v - y) * k2 d h b y from
      funext fun _ ↦ by ring,
      integral_add (hlap_mul hk1_int v) (hlap_mul hk2_int v), mul_add]
  have hT1 : ∫ v : ℝ, g.cdf (x - v) * ∫ y : ℝ, laplaceKernel b (v - y) * k1 d h b y =
      ∫ y : ℝ, mixtureCdf b g (x - y) * k1 d h b y := by
    calc ∫ v : ℝ, g.cdf (x - v) * ∫ y : ℝ, laplaceKernel b (v - y) * k1 d h b y
        = ∫ v : ℝ, ∫ y : ℝ, g.cdf (x - v) * (laplaceKernel b (v - y) * k1 d h b y) :=
          integral_congr_ae (ae_of_all _ fun v ↦ (integral_const_mul _ _).symm)
      _ = ∫ y : ℝ, ∫ v : ℝ, g.cdf (x - v) * (laplaceKernel b (v - y) * k1 d h b y) :=
          integral_integral_swap hp1
      _ = ∫ y : ℝ, mixtureCdf b g (x - y) * k1 d h b y := integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp only
          rw [show (fun v : ℝ ↦ g.cdf (x - v) * (laplaceKernel b (v - y) * k1 d h b y)) =
            fun v ↦ (g.cdf ((x - y) - (v - y)) * laplaceKernel b (v - y)) * k1 d h b y from
            funext fun _ ↦ by ring_nf, integral_mul_const,
            integral_sub_right_real (fun u ↦ g.cdf ((x - y) - u) * laplaceKernel b u) y,
            ← mixtureCdf_eq_integral_cdf hb g (x - y)])
  have hT2 : ∫ v : ℝ, g.cdf (x - v) * ∫ y : ℝ, laplaceKernel b (v - y) * k2 d h b y =
      ∫ y : ℝ, mixtureDensity b g (x - y) * K2 d h b y := by
    let φ : ℝ → ℝ := fun v ↦ ∫ z : ℝ, laplaceKernel b z * k2 d h b (v - z)
    have hφ_eq : ∀ v : ℝ, (∫ y : ℝ, laplaceKernel b (v - y) * k2 d h b y) = φ v := fun v ↦ by
      dsimp only [φ]; rw [← integral_sub_left_real (fun z ↦ laplaceKernel b z * k2 d h b (v - z)) v]
      exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [sub_sub_cancel])
    have hφ_int : Integrable φ := (integrable_sub_mul_prod_continuous hlap_int hk2_int hlap_c
      (continuous_k2 d hh hb)).integral_prod_left.congr (ae_of_all _ hφ_eq)
    have hprod_φ : Integrable (fun p : ℝ × ℝ ↦ laplaceKernel b p.2 * k2 d h b (p.1 - p.2))
        (volume.prod volume) :=
      (integrable_sub_mul_prod_continuous hk2_int hlap_int (continuous_k2 d hh hb) hlap_c).congr
        (ae_of_all _ fun p ↦ mul_comm _ _)
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 ≤ x - p.1}
    have hφ_fst : Integrable (fun p : ℝ × ℝ ↦ φ p.1) (volume.prod g.toMeasure) :=
      (integrable_prod_iff' (hφ_int.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_fst)).mpr ⟨ae_of_all _ fun _ ↦ hφ_int, by simp⟩
    have hswap1_int : Integrable (fun p : ℝ × ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) p * φ p.1)
        (volume.prod g.toMeasure) :=
      hφ_fst.mono ((measurable_const.indicator (measurableSet_le measurable_snd
        (measurable_const.sub measurable_fst))).aestronglyMeasurable.mul
          hφ_fst.aestronglyMeasurable)
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
          exact mul_le_of_le_one_left (abs_nonneg _) (by by_cases hp : p ∈ S <;> simp [hp]))
    have hswap2_int : Integrable (fun p : ℝ × ℝ ↦
        laplaceKernel b ((x - p.2) - p.1) * K2 d h b p.2) (g.toMeasure.prod volume) :=
      ((integrable_prod_iff
        ((hK2_int.abs.const_mul (2 * b)⁻¹).aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.quasiMeasurePreserving_snd)).mpr ⟨ae_of_all _ fun _ ↦ hK2_int.abs.const_mul _,
          by simp⟩).mono'
        (((hlap_c.comp ((continuous_const.sub continuous_snd).sub
          continuous_fst)).aestronglyMeasurable).mul
          (hK2_int.aestronglyMeasurable.comp_quasiMeasurePreserving
            Measure.quasiMeasurePreserving_snd))
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right
            (by rw [abs_of_nonneg (laplaceKernel_nonneg b _)]; exact laplaceKernel_le hb _)
            (abs_nonneg _))
    calc ∫ v : ℝ, g.cdf (x - v) * ∫ y : ℝ, laplaceKernel b (v - y) * k2 d h b y
        = ∫ v : ℝ, g.cdf (x - v) * φ v :=
          integral_congr_ae (ae_of_all _ fun v ↦ by dsimp only; rw [hφ_eq v])
      _ = ∫ v : ℝ, ∫ θ : ℝ, S.indicator (fun _ ↦ (1 : ℝ)) (v, θ) * φ v ∂g.toMeasure :=
          integral_congr_ae (ae_of_all _ fun v ↦ by
            have hcdf_v : g.cdf (x - v) =
                ∫ θ : ℝ, S.indicator (fun _ ↦ (1 : ℝ)) (v, θ) ∂g.toMeasure := by
              rw [MeasureTheory.WassersteinIcc.cdf_apply, ProbabilityTheory.cdf_eq_real,
                ← integral_indicator_one measurableSet_Iic]
              exact integral_congr_ae (ae_of_all _ fun θ ↦ by simp [S, Set.indicator_apply])
            dsimp only; rw [hcdf_v, integral_mul_const])
      _ = ∫ θ : ℝ, (∫ v : ℝ, S.indicator (fun _ ↦ (1 : ℝ)) (v, θ) * φ v) ∂g.toMeasure :=
          integral_integral_swap hswap1_int
      _ = ∫ θ : ℝ, (∫ z : ℝ, laplaceKernel b z * K2 d h b (x - θ - z)) ∂g.toMeasure :=
          integral_congr_ae (ae_of_all _ fun θ ↦ by
            have hind : (fun v : ℝ ↦ S.indicator (fun _ ↦ (1 : ℝ)) (v, θ) * φ v) =
                (Set.Iic (x - θ)).indicator φ := by
              ext v; by_cases hv : v ≤ x - θ
              · simp [S, hv, le_sub_comm.mp hv]
              · simp [S, hv, mt le_sub_comm.mpr hv]
            dsimp only; rw [hind, integral_indicator measurableSet_Iic,
              show (∫ v in Set.Iic (x - θ), φ v) =
                ∫ v in Set.Iic (x - θ), ∫ z : ℝ, laplaceKernel b z * k2 d h b (v - z) from rfl,
              integral_integral_swap (hprod_φ.mono_measure (Measure.prod_mono
                Measure.restrict_le_self le_rfl))]
            refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
            dsimp only; rw [integral_const_mul]; congr 1
            have hpre : (fun v : ℝ ↦ v - z) ⁻¹' Set.Iic (x - θ - z) = Set.Iic (x - θ) := by
              ext v; simp [Set.mem_Iic]
            rw [← hpre, (measurePreserving_sub_right volume z).setIntegral_preimage_emb
              (Homeomorph.subRight z).measurableEmbedding (k2 d h b) (Set.Iic (x - θ - z)), K2_def])
      _ = ∫ θ : ℝ, (∫ u : ℝ, laplaceKernel b ((x - u) - θ) * K2 d h b u) ∂g.toMeasure :=
          integral_congr_ae (ae_of_all _ fun θ ↦ by
            dsimp only; rw [← integral_sub_left_real
              (fun u ↦ laplaceKernel b ((x - u) - θ) * K2 d h b u) (x - θ)]
            exact integral_congr_ae (ae_of_all _ fun z ↦ by
              dsimp only; rw [show (x - (x - θ - z)) - θ = z by ring]))
      _ = ∫ u : ℝ, ∫ θ : ℝ, laplaceKernel b ((x - u) - θ) * K2 d h b u ∂g.toMeasure :=
          integral_integral_swap hswap2_int
      _ = ∫ u : ℝ, mixtureDensity b g (x - u) * K2 d h b u :=
          integral_congr_ae (ae_of_all _ fun u ↦ by
            dsimp only; rw [integral_mul_const, mixtureDensity_def])
  calc ∫ y : ℝ, g.cdf (x - y) * scaledKernel d h y
      = ∫ v : ℝ, (g.cdf (x - v) * ∫ y : ℝ, laplaceKernel b (v - y) * k1 d h b y) +
          (g.cdf (x - v) * ∫ y : ℝ, laplaceKernel b (v - y) * k2 d h b y) :=
        integral_congr_ae hsplit_v
    _ = (∫ v : ℝ, g.cdf (x - v) * ∫ y : ℝ, laplaceKernel b (v - y) * k1 d h b y) +
          (∫ v : ℝ, g.cdf (x - v) * ∫ y : ℝ, laplaceKernel b (v - y) * k2 d h b y) :=
        integral_add (by simpa only [← integral_const_mul] using hp1.integral_prod_left)
          (by simpa only [← integral_const_mul] using hp2.integral_prod_left)
    _ = (∫ y : ℝ, mixtureCdf b g (x - y) * k1 d h b y) +
          (∫ y : ℝ, mixtureDensity b g (x - y) * K2 d h b y) := by rw [hT1, hT2]

/-- Frequency-split difference decomposition
(Proposition 4.1, Eq. (7)):
`G(x) - G₀(x) = B_{g,h}(x) - B_{g₀,h}(x) + ((M_g - M_{g₀}) ∗ k_{1,h,b})(x) +`
`((m_g - m_{g₀}) ∗ K_{2,h,b})(x)`. -/
theorem freq_split_diff_decomp (d : AdmissibleDeconvKernel) {a b h : ℝ}
    (hb : 0 < b) (hh : 0 < h) (g g₀ : MeasureTheory.WassersteinIcc 1 (-a) a) (x : ℝ) :
    g.cdf x - g₀.cdf x = biasFunc d h g x - biasFunc d h g₀ x +
      (∫ y : ℝ, (mixtureCdf b g (x - y) - mixtureCdf b g₀ (x - y)) * k1 d h b y) +
      (∫ y : ℝ, (mixtureDensity b g (x - y) - mixtureDensity b g₀ (x - y)) * K2 d h b y) := by
  have hM_int : ∀ γ : MeasureTheory.WassersteinIcc 1 (-a) a,
      Integrable (fun y : ℝ ↦ mixtureCdf b γ (x - y) * k1 d h b y) := fun γ ↦
    (integrable_k1 d h hb).bdd_mul (((isCdf_mixtureCdf b γ).monotone.measurable.comp
      (measurable_const.sub measurable_id)).aestronglyMeasurable) (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [(isCdf_mixtureCdf b γ).nonneg (x - y)],
          (isCdf_mixtureCdf b γ).le_one _⟩)
  have hm_int : ∀ γ : MeasureTheory.WassersteinIcc 1 (-a) a,
      Integrable (fun y : ℝ ↦ mixtureDensity b γ (x - y) * K2 d h b y) := fun γ ↦
    (integrable_K2 d hh hb).bdd_mul ((continuous_mixtureDensity b γ).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable (ae_of_all _ fun y ↦ by
        rw [Real.norm_of_nonneg (mixtureDensity_nonneg b γ _)]; exact mixtureDensity_le hb γ _)
  have hsubM : (∫ y : ℝ, (mixtureCdf b g (x - y) - mixtureCdf b g₀ (x - y)) * k1 d h b y) =
      (∫ y : ℝ, mixtureCdf b g (x - y) * k1 d h b y) -
        (∫ y : ℝ, mixtureCdf b g₀ (x - y) * k1 d h b y) :=
    (integral_congr_ae (ae_of_all _ fun _ ↦ sub_mul _ _ _)).trans
      (integral_sub (hM_int g) (hM_int g₀))
  have hsubm : (∫ y : ℝ, (mixtureDensity b g (x - y) - mixtureDensity b g₀ (x - y)) * K2 d h b y) =
      (∫ y : ℝ, mixtureDensity b g (x - y) * K2 d h b y) -
        (∫ y : ℝ, mixtureDensity b g₀ (x - y) * K2 d h b y) :=
    (integral_congr_ae (ae_of_all _ fun _ ↦ sub_mul _ _ _)).trans
      (integral_sub (hm_int g) (hm_int g₀))
  rw [hsubM, hsubm, biasFunc_def, biasFunc_def, freq_split_decomp d hb hh g x,
    freq_split_decomp d hb hh g₀ x]; ring

end Papers.arxiv_2608_25997
