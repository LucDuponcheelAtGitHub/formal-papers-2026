module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Afrah Al-Harby, Ezzedine Mliki, "Exact
   finite-sample inference for multi-mixed fractional Brownian motion with drift",
   arXiv:2609.16976v1, https://arxiv.org/abs/2609.16976v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_16976.FiniteSample
public import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
public import PaperLib.Probability.Gaussian.WienerSpace.Isonormal
public import PaperLib.Probability.Malliavin.IsonormalChaos.Basic
public import PaperLib.Probability.Malliavin.IsonormalChaos.Derivative
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic

import PaperLib.Probability.Malliavin.IsonormalChaos.ChainRule
import PaperLib.Probability.Malliavin.IsonormalChaos.SteinWeight
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.LevyConvergence
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Isonormal Hilbert-Space Formulation of Lemma 4.13 and Nourdin–Peccati Convergence

Coordinate-free Hilbert-space formulation of Lemma 4.13 (`manuscript.tex:1164-1194`,
Equation (4.10)) and the second proof of Theorem 4.12 (`manuscript.tex:1196-1211`, Equation (4.9))
via the Nourdin–Peccati criterion on an arbitrary (possibly infinite-dimensional) real Hilbert
space `ℌ` carrying an isonormal Gaussian process `W : ℌ →ₗ[ℝ] (Ω → ℝ)` (`arXiv:2609.16976v1`).

## Main declarations

* `Papers.arxiv_2609_16976.scaleAsympStat`: normalized scale estimator `F_N` (Equation (4.9)).
* `Papers.arxiv_2609_16976.isHermitian_canonProjMatrix`, `canonProjEigenvalues`,
  `canonProjEigenvalues_sq`, `sum_canonProjEigenvalues`: spectral properties of `P = I_N - a aᵀ`.
* `Papers.arxiv_2609_16976.isonormalWhitenVec`, `isonormalObsVec`, `eigenOrthonormalFamily`,
  `malliavinScaleChaosIsonormal`: realization of `V_i = W(e_i)`, `Z = θ T + α Γ_H^{1/2} V`, and
  `\widetilde{G}_N` on `(ℌ, W, P)`.
* `Papers.arxiv_2609_16976.malliavinScaleChaosIsonormal_mem_isonormalWienerChaos`,
  `integral_malliavinScaleChaosIsonormal_sq`,
  `hasIsonormalDeriv_malliavinScaleChaosIsonormal`,
  `isonormalDeriv_norm_sq_malliavinScaleChaosIsonormal`,
  `isonormalDeriv_norm_sq_malliavinScaleChaosIsonormal_of_whiten`: Lemma 4.13 pointwise `P`-a.e.
  on any complete real inner product space `ℌ`.
* `Papers.arxiv_2609_16976.integral_isonormalDeriv_norm_sq_sub_two_sq`,
  `tendsto_integral_isonormalDeriv_norm_sq_sub_two_sq`,
  `wassersteinEDist_one_map_malliavinScaleChaosIsonormal_le`,
  `abs_measureReal_le_sub_cdf_malliavinScaleChaosIsonormal_le`,
  `tendstoInDistribution_scaleAsympStat_isonormal`: quantitative Nourdin–Peccati bounds and
  asymptotic normality on any complete real inner product space `ℌ`.
* `Papers.arxiv_2609_16976.exists_infiniteDimensional_isonormal_malliavinScaleChaos_witness`:
  unconditional witness on the infinite-dimensional Hilbert space `L²(ℝ)`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal MatrixOrder NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2609_16976

section ScaleAndSpectralBase

/-- Normalized scale estimator `F_N = (1 / α²) √(N / 2) (α̂_N² - α²)` (Equation (4.9)). -/
noncomputable def scaleAsympStat (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (α : ℝ)
    (z : Fin N → ℝ) : ℝ :=
  (1 / α ^ 2) * Real.sqrt ((N : ℝ) / 2) * (alphaSqHat h H N z - α ^ 2)

lemma scaleAsympStat_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (α : ℝ) :
    scaleAsympStat h H N α =
      fun z ↦ (1 / α ^ 2) * Real.sqrt ((N : ℝ) / 2) * (alphaSqHat h H N z - α ^ 2) := by
  rfl

@[simp]
lemma scaleAsympStat_apply (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (α : ℝ) (z : Fin N → ℝ) :
    scaleAsympStat h H N α z =
      (1 / α ^ 2) * Real.sqrt ((N : ℝ) / 2) * (alphaSqHat h H N z - α ^ 2) := by
  rfl

lemma measurable_scaleAsympStat (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (α : ℝ) :
    Measurable fun z : EuclideanSpace ℝ (Fin N) ↦ scaleAsympStat h H N α z.ofLp := by
  simp only [scaleAsympStat_def, alphaSqHat_def, dotProduct, Matrix.mulVec]
  fun_prop

lemma modelLaw_isProbabilityMeasure (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (θ α : ℝ) :
    IsProbabilityMeasure (modelLaw h H N θ α) := by
  rw [modelLaw_def]
  infer_instance

lemma isHermitian_canonProjMatrix (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    (canonProjMatrix h H N).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact canonProjMatrix_isSymm h H N

/-- Eigenvalues `μ_i` of `canonProjMatrix h H N` (Lemma 3.4, Lemma 4.13). -/
noncomputable def canonProjEigenvalues (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) : Fin N → ℝ :=
  (isHermitian_canonProjMatrix h H N).eigenvalues

lemma canonProjEigenvalues_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    canonProjEigenvalues h H N = (isHermitian_canonProjMatrix h H N).eigenvalues := by rfl

lemma canonProjEigenvalues_sq {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (i : Fin N) :
    canonProjEigenvalues h H N i ^ 2 = canonProjEigenvalues h H N i := by
  let hP := isHermitian_canonProjMatrix h H N
  let b := hP.eigenvectorBasis
  let μ := canonProjEigenvalues h H N
  have hv : canonProjMatrix h H N *ᵥ (b i).ofLp = μ i • (b i).ofLp := hP.mulVec_eigenvectorBasis i
  have hv2 : (canonProjMatrix h H N * canonProjMatrix h H N) *ᵥ (b i).ofLp =
      (μ i ^ 2) • (b i).ofLp := by
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_smul, hv, smul_smul, sq]
  rw [canonProjMatrix_mul_self hh hm hH hN, hv] at hv2
  have hne : (b i).ofLp ≠ 0 := fun h0 ↦ by
    have hnorm := b.orthonormal.1 i
    have hbi0 : b i = 0 := by ext k; exact congrFun h0 k
    rw [hbi0, norm_zero] at hnorm
    norm_num at hnorm
  have hsub : (μ i - μ i ^ 2) • (b i).ofLp = 0 := by rw [sub_smul, sub_eq_zero]; exact hv2
  exact (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne)).symm

lemma sum_canonProjEigenvalues {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) :
    ∑ i : Fin N, canonProjEigenvalues h H N i = (N : ℝ) - 1 := by
  have h1 := (isHermitian_canonProjMatrix h H N).trace_eq_sum_eigenvalues
  simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
  rw [canonProjEigenvalues_def, ← h1, trace_canonProjMatrix hh hm hH hN]

lemma canonProjMatrix_quadForm_eigenvectorBasis (h : ℝ) {m : ℕ} (H : Fin m → ℝ)
    (N : ℕ) (v : EuclideanSpace ℝ (Fin N)) :
    v.ofLp ⬝ᵥ (canonProjMatrix h H N *ᵥ v.ofLp) =
      ∑ i : Fin N, canonProjEigenvalues h H N i *
        ((isHermitian_canonProjMatrix h H N).eigenvectorBasis.repr v i) ^ 2 := by
  let hP := isHermitian_canonProjMatrix h H N
  let b := hP.eigenvectorBasis
  have hlin : v.ofLp ⬝ᵥ (canonProjMatrix h H N *ᵥ v.ofLp) =
      ⟪v, (canonProjMatrix h H N).toEuclideanLin v⟫ := by
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    change _ = ((canonProjMatrix h H N).toEuclideanLin v).ofLp ⬝ᵥ v.ofLp
    rw [dotProduct_comm]; rfl
  let c : Fin N → ℝ := fun j ↦ ⟪b j, v⟫
  have hv_sum : v = ∑ j : Fin N, c j • b j := (b.sum_repr' v).symm
  rw [hlin]; conv_lhs => rw [hv_sum]
  simpa [c, canonProjEigenvalues_def, hP, b, Real.norm_eq_abs, sq_abs,
    OrthonormalBasis.repr_apply_apply] using
    Matrix.IsHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis hP c

end ScaleAndSpectralBase

section IsonormalHilbertLemma413

/-- Standard Gaussian vector `V(ω)_i = W(e_i)(ω)` generated by an orthonormal family `e : Fin N → ℌ`
under an isonormal Gaussian process `W : ℌ →ₗ[ℝ] (Ω → ℝ)` (Lemma 4.13). -/
def isonormalWhitenVec {ℌ Ω : Type*} [AddCommMonoid ℌ] [Module ℝ ℌ] (W : ℌ →ₗ[ℝ] (Ω → ℝ))
    {N : ℕ} (e : Fin N → ℌ) (ω : Ω) : Fin N → ℝ :=
  fun i ↦ W (e i) ω

lemma isonormalWhitenVec_def {ℌ Ω : Type*} [AddCommMonoid ℌ] [Module ℝ ℌ] (W : ℌ →ₗ[ℝ] (Ω → ℝ))
    {N : ℕ} (e : Fin N → ℌ) :
    isonormalWhitenVec W e = fun ω i ↦ W (e i) ω := by rfl

@[simp]
lemma isonormalWhitenVec_apply {ℌ Ω : Type*} [AddCommMonoid ℌ] [Module ℝ ℌ]
    (W : ℌ →ₗ[ℝ] (Ω → ℝ)) {N : ℕ} (e : Fin N → ℌ) (ω : Ω) (i : Fin N) :
    isonormalWhitenVec W e ω i = W (e i) ω := by rfl

/-- Drifted multi-mixed fBm observation vector `Z(ω) = θ T + α Γ_H^{1/2} V(ω)` realized on
`(Ω, P)` from `V_i = W(e_i)` (Lemma 3.4, Lemma 4.13). -/
noncomputable def isonormalObsVec (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (θ α : ℝ)
    {ℌ Ω : Type*} [AddCommMonoid ℌ] [Module ℝ ℌ] (W : ℌ →ₗ[ℝ] (Ω → ℝ)) (e : Fin N → ℌ)
    (ω : Ω) : Fin N → ℝ :=
  θ • obsTimeVec h N + α • (CFC.sqrt (mmfbmCovMatrix h H N) *ᵥ isonormalWhitenVec W e ω)

lemma isonormalObsVec_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) (θ α : ℝ)
    {ℌ Ω : Type*} [AddCommMonoid ℌ] [Module ℝ ℌ] (W : ℌ →ₗ[ℝ] (Ω → ℝ)) (e : Fin N → ℌ) :
    isonormalObsVec h H N θ α W e = fun ω ↦
      θ • obsTimeVec h N + α • (CFC.sqrt (mmfbmCovMatrix h H N) *ᵥ isonormalWhitenVec W e ω) := by
  rfl

lemma hasLaw_isonormalWhitenVec {ℌ Ω : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ]
    [MeasurableSpace Ω] {W : ℌ →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {N : ℕ} {e : Fin N → ℌ} (he : Orthonormal ℝ e) :
    HasLaw (isonormalWhitenVec W e) (Measure.pi fun _ : Fin N ↦ (gaussianReal 0 1 : Measure ℝ))
      P :=
  hW.hasLaw_orthonormal_pi he

lemma hasLaw_isonormalWhitenVec_stdGaussian {ℌ Ω : Type*} [NormedAddCommGroup ℌ]
    [InnerProductSpace ℝ ℌ] [MeasurableSpace Ω] {W : ℌ →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω}
    (hW : IsIsonormalProcess W P) {N : ℕ} {e : Fin N → ℌ} (he : Orthonormal ℝ e) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (isonormalWhitenVec W e ω))
      (stdGaussian (EuclideanSpace ℝ (Fin N))) P := by
  have hpi := hasLaw_isonormalWhitenVec hW he
  have htoLp : HasLaw (WithLp.toLp 2 : (Fin N → ℝ) → EuclideanSpace ℝ (Fin N))
      (stdGaussian (EuclideanSpace ℝ (Fin N)))
      (Measure.pi fun _ : Fin N ↦ (gaussianReal 0 1 : Measure ℝ)) :=
    ⟨(PiLp.continuous_toLp (p := 2) (fun _ : Fin N ↦ ℝ)).measurable.aemeasurable,
      map_pi_eq_stdGaussian⟩
  exact htoLp.comp hpi

/-- Under `IsIsonormalProcess W P` and `Orthonormal ℝ e`, the realized observation vector
`isonormalObsVec h H N θ α W e` has law `modelLaw h H N θ α`. -/
theorem hasLaw_isonormalObsVec_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (θ α : ℝ)
    {ℌ Ω : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ] [MeasurableSpace Ω]
    {W : ℌ →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {e : Fin N → ℌ} (he : Orthonormal ℝ e) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (isonormalObsVec h H N θ α W e ω))
      (modelLaw h H N θ α) P := by
  have hΓ := posDef_mmfbmCovMatrix hh hm hH N
  have hV := hasLaw_isonormalWhitenVec_stdGaussian hW he
  let L : Matrix (Fin N) (Fin N) ℝ := α • CFC.sqrt (mmfbmCovMatrix h H N)
  let c : EuclideanSpace ℝ (Fin N) := θ • obsTimeLp h N
  let aff : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) :=
    fun v ↦ L.toEuclideanLin v + c
  have haff_meas : Measurable aff := by
    change Measurable fun v ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) L v + c
    fun_prop
  have hmap_aff : (stdGaussian (EuclideanSpace ℝ (Fin N))).map aff = modelLaw h H N θ α := by
    rw [← multivariateGaussian_zero_one,
      TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one L c,
      map_zero, zero_add, modelLaw_def]
    have hL_symm : (CFC.sqrt (mmfbmCovMatrix h H N))ᵀ = CFC.sqrt (mmfbmCovMatrix h H N) :=
      (CFC.sqrt_nonneg _).posSemidef.isHermitian.eq
    have hcov : L * (1 : Matrix (Fin N) (Fin N) ℝ) * Lᵀ = α ^ 2 • mmfbmCovMatrix h H N := by
      simp only [L, Matrix.mul_one, Matrix.transpose_smul, hL_symm, Matrix.mul_smul,
        Matrix.smul_mul, smul_smul]
      have hsq_m := hΓ.posSemidef.sqrt_mul_transpose_sqrt
      rw [hL_symm] at hsq_m
      rw [hsq_m, sq]
    rw [hcov]
  have hcomp : (fun ω ↦ WithLp.toLp 2 (isonormalObsVec h H N θ α W e ω)) =
      aff ∘ (fun ω ↦ WithLp.toLp 2 (isonormalWhitenVec W e ω)) := by
    ext ω i
    simp only [Function.comp_apply, aff, c, L, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      obsTimeLp_apply, isonormalObsVec_def, Pi.add_apply, Pi.smul_apply]
    change _ = (L *ᵥ isonormalWhitenVec W e ω) i + θ * obsTimeVec h N i
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hcomp]
  exact HasLaw.comp ⟨haff_meas.aemeasurable, hmap_aff⟩ hV

lemma whitenMap_isonormalObsVec {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (θ α : ℝ)
    {ℌ Ω : Type*} [AddCommMonoid ℌ] [Module ℝ ℌ] (W : ℌ →ₗ[ℝ] (Ω → ℝ)) (e : Fin N → ℌ) (ω : Ω) :
    whitenMap h H N (WithLp.toLp 2 (isonormalObsVec h H N θ α W e ω) - θ • obsTimeLp h N) =
      α • WithLp.toLp 2 (isonormalWhitenVec W e ω) := by
  have hΓ := posDef_mmfbmCovMatrix hh hm hH N
  have hinv_mul : (CFC.sqrt (mmfbmCovMatrix h H N))⁻¹ * CFC.sqrt (mmfbmCovMatrix h H N) = 1 :=
    Matrix.nonsing_inv_mul _ hΓ.isUnit_det_sqrt
  ext i
  rw [whitenMap_def, Matrix.toEuclideanCLM_apply]
  change ((CFC.sqrt (mmfbmCovMatrix h H N))⁻¹ *ᵥ
      (WithLp.toLp 2 (isonormalObsVec h H N θ α W e ω) - θ • obsTimeLp h N).ofLp) i =
    (α • WithLp.toLp 2 (isonormalWhitenVec W e ω)) i
  have hsub : (WithLp.toLp 2 (isonormalObsVec h H N θ α W e ω) - θ • obsTimeLp h N).ofLp =
      α • (CFC.sqrt (mmfbmCovMatrix h H N) *ᵥ isonormalWhitenVec W e ω) := by
    ext j
    simp [isonormalObsVec_def, obsTimeLp_apply]
  rw [hsub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hinv_mul, Matrix.one_mulVec]
  rfl

lemma alphaSqHat_isonormalObsVec {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : α ≠ 0) {ℌ Ω : Type*} [AddCommMonoid ℌ] [Module ℝ ℌ]
    (W : ℌ →ₗ[ℝ] (Ω → ℝ)) (e : Fin N → ℌ) (ω : Ω) :
    (N : ℝ) * alphaSqHat h H N (isonormalObsVec h H N θ α W e ω) / α ^ 2 =
      isonormalWhitenVec W e ω ⬝ᵥ (canonProjMatrix h H N *ᵥ isonormalWhitenVec W e ω) := by
  let z : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (isonormalObsVec h H N θ α W e ω)
  let u : EuclideanSpace ℝ (Fin N) :=
    WithLp.toLp 2 (CFC.sqrt (mmfbmCovMatrix h H N) *ᵥ isonormalWhitenVec W e ω)
  have hzu : z - θ • obsTimeLp h N = α • u := by
    ext i
    simp [z, u, isonormalObsVec_def, obsTimeLp_apply]
  have hwh : whitenMap h H N u = WithLp.toLp 2 (isonormalWhitenVec W e ω) := by
    have h1 := whitenMap_isonormalObsVec hh hm hH 0 1 W e ω
    have h2 : WithLp.toLp 2 (isonormalObsVec h H N 0 1 W e ω) = u := by
      ext i
      simp [u, isonormalObsVec_def]
    simpa [h2] using h1
  have hc := (canon_alphaSqHat_eq hh hm hH hN hzu).1
  rw [hwh] at hc
  change (N : ℝ) * alphaSqHat h H N (isonormalObsVec h H N θ α W e ω) / α ^ 2 = _
  rw [hc]
  field_simp [hα]

/-- Rotated orthonormal family `f_k = ∑ i, b_{k, i} e_i` inside `ℌ` diagonalizing
`canonProjMatrix h H N` (Lemma 4.13). -/
noncomputable def eigenOrthonormalFamily (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ)
    {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ] (e : Fin N → ℌ) : Fin N → ℌ :=
  fun k ↦ ∑ i : Fin N, ((isHermitian_canonProjMatrix h H N).eigenvectorBasis k).ofLp i • e i

lemma eigenOrthonormalFamily_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ)
    {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ] (e : Fin N → ℌ) :
    eigenOrthonormalFamily h H N e = fun k ↦
      ∑ i : Fin N, ((isHermitian_canonProjMatrix h H N).eigenvectorBasis k).ofLp i • e i := by
  rfl

lemma orthonormal_eigenOrthonormalFamily (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ)
    {ℌ : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ] {e : Fin N → ℌ}
    (he : Orthonormal ℝ e) :
    Orthonormal ℝ (eigenOrthonormalFamily h H N e) := by
  let b := (isHermitian_canonProjMatrix h H N).eigenvectorBasis
  rw [orthonormal_iff_ite]
  intro k l
  dsimp only [eigenOrthonormalFamily]
  rw [sum_inner]
  have hterm : ∀ i : Fin N,
      inner ℝ ((b k).ofLp i • e i) (∑ j : Fin N, (b l).ofLp j • e j) =
        (b k).ofLp i * (b l).ofLp i := fun i ↦ by
    rw [inner_sum, Finset.sum_eq_single i]
    · rw [real_inner_smul_left, real_inner_smul_right, orthonormal_iff_ite.mp he i i]
      simp
    · intro j _ hji
      rw [real_inner_smul_left, real_inner_smul_right, he.2 hji.symm, mul_zero, mul_zero]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have hsum_inner :
      (∑ i : Fin N,
        inner ℝ (((isHermitian_canonProjMatrix h H N).eigenvectorBasis k).ofLp i • e i)
          (∑ j : Fin N,
            ((isHermitian_canonProjMatrix h H N).eigenvectorBasis l).ofLp j • e j)) =
        ∑ i : Fin N, (b k).ofLp i * (b l).ofLp i :=
    Finset.sum_congr rfl fun i _ ↦ hterm i
  rw [hsum_inner]
  have hinner : ⟪b k, b l⟫ = ∑ i : Fin N, (b k).ofLp i * (b l).ofLp i := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [← hinner, orthonormal_iff_ite.mp b.orthonormal k l]

private lemma isonormal_eigenOrthonormalFamily_apply (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ)
    {ℌ Ω : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ]
    (W : ℌ →ₗ[ℝ] (Ω → ℝ)) (e : Fin N → ℌ) (k : Fin N) (ω : Ω) :
    W (eigenOrthonormalFamily h H N e k) ω =
      (isHermitian_canonProjMatrix h H N).eigenvectorBasis.repr
        (WithLp.toLp 2 (isonormalWhitenVec W e ω)) k := by
  dsimp only [eigenOrthonormalFamily]
  rw [map_sum, Finset.sum_apply]
  simp_rw [map_smul, Pi.smul_apply, smul_eq_mul]
  rw [OrthonormalBasis.repr_apply_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm, isonormalWhitenVec_apply]

/-- The second-Wiener-chaos statistic `\widetilde{G}_N` realized directly on `(Ω, P)` for an
arbitrary isonormal Gaussian process `W : ℌ →ₗ[ℝ] (Ω → ℝ)` and orthonormal family `e : Fin N → ℌ`
(Lemma 4.13, `manuscript.tex:1164-1194`). -/
noncomputable def malliavinScaleChaosIsonormal (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ)
    {ℌ Ω : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ] [MeasurableSpace Ω]
    {W : ℌ →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    (e : Fin N → ℌ) : Lp ℝ 2 P :=
  ∑ k : Fin N,
    ((Real.sqrt (2 * (N : ℝ)))⁻¹ * canonProjEigenvalues h H N k) •
      ((hW.memLp_two_aeval_hermite 2 (eigenOrthonormalFamily h H N e k)).toLp
        (fun ω ↦ Polynomial.aeval (W (eigenOrthonormalFamily h H N e k) ω)
          (Polynomial.hermite 2)))

lemma malliavinScaleChaosIsonormal_def (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ)
    {ℌ Ω : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ] [MeasurableSpace Ω]
    {W : ℌ →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    (e : Fin N → ℌ) :
    malliavinScaleChaosIsonormal h H N hW e =
      ∑ k : Fin N,
        ((Real.sqrt (2 * (N : ℝ)))⁻¹ * canonProjEigenvalues h H N k) •
          ((hW.memLp_two_aeval_hermite 2 (eigenOrthonormalFamily h H N e k)).toLp
            (fun ω ↦ Polynomial.aeval (W (eigenOrthonormalFamily h H N e k) ω)
              (Polynomial.hermite 2))) := by
  rfl

private lemma coeFn_finsetSum_lp' {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {κ : Type*} (s : Finset κ) (f : κ → Lp ℝ 2 μ) :
    (⇑(∑ i ∈ s, f i) : α → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Lp.coeFn_zero ℝ 2 μ).mono fun x hx ↦ by rw [hx, Pi.zero_apply]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with x hadd hsum
    rw [hadd, Pi.add_apply, hsum]

private lemma coeFn_finsetSum_lp_vec {E α : Type*} [NormedAddCommGroup E]
    [MeasurableSpace α] {μ : Measure α} {κ : Type*} (s : Finset κ) (f : κ → Lp E 2 μ) :
    (⇑(∑ i ∈ s, f i) : α → E) =ᵐ[μ] fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Lp.coeFn_zero E 2 μ).mono fun x hx ↦ by rw [hx, Pi.zero_apply]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (f i) (∑ j ∈ s, f j), ih] with x hadd hsum
    rw [hadd, Pi.add_apply, hsum]

private lemma aeval_hermite_two (x : ℝ) :
    Polynomial.aeval x (Polynomial.hermite 2) = x ^ 2 - 1 := by
  have h2 : Polynomial.hermite 2 = Polynomial.X ^ 2 - 1 := by
    rw [Polynomial.hermite_succ 1, Polynomial.hermite_one, Polynomial.derivative_X]; ring
  rw [h2]; simp

private lemma aeval_hermite_one (x : ℝ) :
    Polynomial.aeval x (Polynomial.hermite 1) = x := by
  rw [Polynomial.hermite_one]; simp

/-- Almost-everywhere formula for `malliavinScaleChaosIsonormal` on `(Ω, P)` matching
`\widetilde{G}_N = (2N)^{-1/2} (N \widehat{\alpha}_N^2 / \alpha^2 - (N - 1))`
(Lemma 4.13, `manuscript.tex:1165-1166`). -/
theorem malliavinScaleChaosIsonormal_ae_eq {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : α ≠ 0) {ℌ Ω : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ]
    [MeasurableSpace Ω] {W : ℌ →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    (e : Fin N → ℌ) :
    (⇑(malliavinScaleChaosIsonormal h H N hW e) : Ω → ℝ) =ᵐ[P]
      fun ω ↦ (Real.sqrt (2 * (N : ℝ)))⁻¹ *
        ((N : ℝ) * alphaSqHat h H N (isonormalObsVec h H N θ α W e ω) / α ^ 2 -
          ((N : ℝ) - 1)) := by
  have hterm : ∀ k : Fin N,
      (⇑(((Real.sqrt (2 * (N : ℝ)))⁻¹ * canonProjEigenvalues h H N k) •
        ((hW.memLp_two_aeval_hermite 2 (eigenOrthonormalFamily h H N e k)).toLp
          (fun ω ↦ Polynomial.aeval (W (eigenOrthonormalFamily h H N e k) ω)
            (Polynomial.hermite 2)))) : Ω → ℝ) =ᵐ[P]
      fun ω ↦ (Real.sqrt (2 * (N : ℝ)))⁻¹ * canonProjEigenvalues h H N k *
        (W (eigenOrthonormalFamily h H N e k) ω ^ 2 - 1) := fun k ↦ by
    filter_upwards [Lp.coeFn_smul
        ((Real.sqrt (2 * (N : ℝ)))⁻¹ * canonProjEigenvalues h H N k)
        ((hW.memLp_two_aeval_hermite 2 (eigenOrthonormalFamily h H N e k)).toLp
          (fun ω ↦ Polynomial.aeval (W (eigenOrthonormalFamily h H N e k) ω)
            (Polynomial.hermite 2))),
      (hW.memLp_two_aeval_hermite 2 (eigenOrthonormalFamily h H N e k)).coeFn_toLp]
      with ω hsmul hto
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hto, aeval_hermite_two]
  filter_upwards [coeFn_finsetSum_lp' (κ := Fin N) Finset.univ _, ae_all_iff.mpr hterm] with
    ω hsum hk
  rw [malliavinScaleChaosIsonormal_def, hsum]
  simp_rw [hk, mul_assoc]
  rw [← Finset.mul_sum]
  congr 1
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, sum_canonProjEigenvalues hh hm hH hN]
  congr 1
  have hq := canonProjMatrix_quadForm_eigenvectorBasis h H N
    (WithLp.toLp 2 (isonormalWhitenVec W e ω))
  rw [alphaSqHat_isonormalObsVec hh hm hH hN θ hα W e ω, hq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [isonormal_eigenOrthonormalFamily_apply h H N W e k ω]

theorem malliavinScaleChaosIsonormal_ae_eq_scaleAsympStat {h : ℝ} (hh : 0 < h) {m : ℕ}
    (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : α ≠ 0) {ℌ Ω : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ]
    [MeasurableSpace Ω] {W : ℌ →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    (e : Fin N → ℌ) :
    (⇑(malliavinScaleChaosIsonormal h H N hW e) : Ω → ℝ) =ᵐ[P]
      fun ω ↦ scaleAsympStat h H N α (isonormalObsVec h H N θ α W e ω) +
        (Real.sqrt (2 * (N : ℝ)))⁻¹ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hsN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  filter_upwards [malliavinScaleChaosIsonormal_ae_eq hh hm hH hN θ hα hW e] with ω hω
  rw [hω, scaleAsympStat_apply, Real.sqrt_div hNpos.le, Real.sqrt_mul zero_le_two]
  field_simp [hα, hsN, hs2]
  rw [Real.sq_sqrt hNpos.le]
  ring

/-- **Lemma 4.13 (2nd Wiener chaos membership on arbitrary Hilbert space `ℌ`)**:
`\widetilde{G}_N ∈ isonormalWienerChaos W P 2`. -/
theorem malliavinScaleChaosIsonormal_mem_isonormalWienerChaos (h : ℝ) {m : ℕ} (H : Fin m → ℝ)
    (N : ℕ) {ℌ Ω : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ]
    [MeasurableSpace Ω] {W : ℌ →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {e : Fin N → ℌ} (he : Orthonormal ℝ e) :
    malliavinScaleChaosIsonormal h H N hW e ∈ isonormalWienerChaos W P 2 := by
  have he_f := orthonormal_eigenOrthonormalFamily h H N he
  refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
  exact hermite_mem_isonormalWienerChaos (he_f.1 k)
    ((hW.memLp_two_aeval_hermite 2 (eigenOrthonormalFamily h H N e k)).coeFn_toLp)

/-- **Lemma 4.13 (Second moment on arbitrary Hilbert space `ℌ`)**:
`E[\widetilde{G}_N²] = (N - 1) / N` for `1 ≤ N`. -/
theorem integral_malliavinScaleChaosIsonormal_sq {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N)
    {ℌ Ω : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ] [MeasurableSpace Ω]
    {W : ℌ →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {e : Fin N → ℌ} (he : Orthonormal ℝ e) :
    ∫ ω, (malliavinScaleChaosIsonormal h H N hW e ω) ^ 2 ∂P = ((N : ℝ) - 1) / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have he_f := orthonormal_eigenOrthonormalFamily h H N he
  let G : Fin N → Lp ℝ 2 P := fun k ↦
    (hW.memLp_two_aeval_hermite 2 (eigenOrthonormalFamily h H N e k)).toLp
      (fun ω ↦ Polynomial.aeval (W (eigenOrthonormalFamily h H N e k) ω) (Polynomial.hermite 2))
  let c : Fin N → ℝ := fun k ↦ (Real.sqrt (2 * (N : ℝ)))⁻¹ * canonProjEigenvalues h H N k
  have hinner_G : ∀ k l : Fin N, inner ℝ (G k) (G l) = if k = l then 2 else 0 := fun k l ↦ by
    rw [L2.inner_def]
    have hcongr : (fun ω ↦ inner ℝ (G k ω) (G l ω)) =ᵐ[P] fun ω ↦
        Polynomial.aeval (W (eigenOrthonormalFamily h H N e k) ω) (Polynomial.hermite 2) *
          Polynomial.aeval (W (eigenOrthonormalFamily h H N e l) ω) (Polynomial.hermite 2) := by
      filter_upwards
        [(hW.memLp_two_aeval_hermite 2 (eigenOrthonormalFamily h H N e k)).coeFn_toLp,
        (hW.memLp_two_aeval_hermite 2 (eigenOrthonormalFamily h H N e l)).coeFn_toLp]
        with ω hk hl
      rw [hk, hl, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hcongr,
      hW.integral_hermite_mul_hermite (he_f.1 k) (he_f.1 l) 2 2,
      orthonormal_iff_ite.mp he_f k l]
    by_cases hkl : k = l
    · subst hkl; simp
    · simp [hkl]
  have hsq : ∫ ω, (malliavinScaleChaosIsonormal h H N hW e ω) ^ 2 ∂P =
      ‖malliavinScaleChaosIsonormal h H N hW e‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [sq])
  rw [hsq, ← real_inner_self_eq_norm_sq, malliavinScaleChaosIsonormal_def]
  change inner ℝ (∑ k : Fin N, c k • G k) (∑ l : Fin N, c l • G l) = _
  rw [sum_inner]
  have hrow : ∀ k : Fin N,
      inner ℝ (c k • G k) (∑ l : Fin N, c l • G l) = 2 * c k ^ 2 := fun k ↦ by
    rw [inner_sum, Finset.sum_eq_single k]
    · rw [real_inner_smul_left, real_inner_smul_right, hinner_G k k, ite_eq_left_iff.mpr (by simp)]
      ring
    · intro l _ hlk
      rw [real_inner_smul_left, real_inner_smul_right, hinner_G k l,
        ite_eq_right_iff.mpr fun h ↦ absurd h.symm hlk, mul_zero, mul_zero]
    · intro hk; exact False.elim (hk (Finset.mem_univ k))
  simp_rw [hrow]
  have hterm : ∀ k : Fin N, 2 * c k ^ 2 = canonProjEigenvalues h H N k / N := fun k ↦ by
    dsimp only [c]
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), canonProjEigenvalues_sq hh hm hH hN k]
    field_simp [hNpos.ne']
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k, ← Finset.sum_div,
    sum_canonProjEigenvalues hh hm hH hN]

/-- **Lemma 4.13 (Explicit Malliavin derivative in `L²(P; ℌ)`)**:
`D \widetilde{G}_N = (2 / \sqrt{2N}) \sum_{j=1}^N (P V)_j e_j` (`manuscript.tex:1187`). -/
theorem hasIsonormalDeriv_malliavinScaleChaosIsonormal (h : ℝ) {m : ℕ} (H : Fin m → ℝ)
    (N : ℕ) {ℌ Ω : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ] [MeasurableSpace Ω]
    {W : ℌ →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {e : Fin N → ℌ} (he : Orthonormal ℝ e) :
    let DG : Lp ℌ 2 P :=
      (2 / Real.sqrt (2 * (N : ℝ))) • ∑ j : Fin N,
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (e j)).compLp
          (∑ i : Fin N, canonProjMatrix h H N j i • hW.toL2Isometry (e i))
    HasIsonormalDeriv W P (malliavinScaleChaosIsonormal h H N hW e) DG := by
  intro DG
  let b := (isHermitian_canonProjMatrix h H N).eigenvectorBasis
  let μ := canonProjEigenvalues h H N
  have he_f := orthonormal_eigenOrthonormalFamily h H N he
  have hterm_deriv : ∀ k : Fin N,
      HasIsonormalDeriv W P
        ((hW.memLp_two_aeval_hermite 2 (eigenOrthonormalFamily h H N e k)).toLp
          (fun ω ↦ Polynomial.aeval (W (eigenOrthonormalFamily h H N e k) ω)
            (Polynomial.hermite 2)))
        ((2 : ℝ) • (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (eigenOrthonormalFamily h H N e k)).compLp
            (hW.toL2Isometry (eigenOrthonormalFamily h H N e k))) := fun k ↦ by
    have hcyl := (hW.isCylindricalObservable_hermite (he_f.1 k) 2).hasIsonormalDeriv
    have h1_eq : (hW.memLp_two_aeval_hermite (2 - 1) (eigenOrthonormalFamily h H N e k)).toLp
        (fun ω ↦ Polynomial.aeval (W (eigenOrthonormalFamily h H N e k) ω)
          (Polynomial.hermite (2 - 1))) =
        hW.toL2Isometry (eigenOrthonormalFamily h H N e k) := by
      apply Lp.ext
      filter_upwards
        [(hW.memLp_two_aeval_hermite 1 (eigenOrthonormalFamily h H N e k)).coeFn_toLp,
        hW.coeFn_toL2Isometry (eigenOrthonormalFamily h H N e k)] with ω h1 h2
      rw [h1, h2, aeval_hermite_one]
    simpa only [Nat.cast_ofNat, h1_eq] using hcyl
  have hsum_deriv :
      HasIsonormalDeriv W P (malliavinScaleChaosIsonormal h H N hW e)
        (∑ k : Fin N,
          ((Real.sqrt (2 * (N : ℝ)))⁻¹ * μ k) •
            ((2 : ℝ) • (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              (eigenOrthonormalFamily h H N e k)).compLp
                (hW.toL2Isometry (eigenOrthonormalFamily h H N e k)))) := by
    rw [malliavinScaleChaosIsonormal_def]
    exact HasIsonormalDeriv.finsetSum Finset.univ fun k _ ↦ (hterm_deriv k).smul _
  suffices hDG_eq :
      (∑ k : Fin N,
        ((Real.sqrt (2 * (N : ℝ)))⁻¹ * μ k) •
          ((2 : ℝ) • (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (eigenOrthonormalFamily h H N e k)).compLp
              (hW.toL2Isometry (eigenOrthonormalFamily h H N e k)))) = DG by
    rwa [← hDG_eq]
  apply Lp.ext
  have hae_lhs :
      (⇑(∑ k : Fin N,
        ((Real.sqrt (2 * (N : ℝ)))⁻¹ * μ k) •
          ((2 : ℝ) • (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (eigenOrthonormalFamily h H N e k)).compLp
              (hW.toL2Isometry (eigenOrthonormalFamily h H N e k)))) : Ω → ℌ) =ᵐ[P]
      fun ω ↦ (2 / Real.sqrt (2 * (N : ℝ))) •
        ∑ k : Fin N, (μ k * W (eigenOrthonormalFamily h H N e k) ω) •
          eigenOrthonormalFamily h H N e k := by
    have hterm_ae : ∀ k : Fin N,
        (⇑(((Real.sqrt (2 * (N : ℝ)))⁻¹ * μ k) •
          ((2 : ℝ) • (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (eigenOrthonormalFamily h H N e k)).compLp
              (hW.toL2Isometry (eigenOrthonormalFamily h H N e k)))) : Ω → ℌ) =ᵐ[P]
        fun ω ↦ ((Real.sqrt (2 * (N : ℝ)))⁻¹ * 2) •
          ((μ k * W (eigenOrthonormalFamily h H N e k) ω) •
            eigenOrthonormalFamily h H N e k) := fun k ↦ by
      let compK := (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (eigenOrthonormalFamily h H N e k)).compLp
          (hW.toL2Isometry (eigenOrthonormalFamily h H N e k))
      filter_upwards [Lp.coeFn_smul ((Real.sqrt (2 * (N : ℝ)))⁻¹ * μ k) ((2 : ℝ) • compK),
        Lp.coeFn_smul (2 : ℝ) compK,
        ContinuousLinearMap.coeFn_compLp (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
          (eigenOrthonormalFamily h H N e k))
            (hW.toL2Isometry (eigenOrthonormalFamily h H N e k)),
        hW.coeFn_toL2Isometry (eigenOrthonormalFamily h H N e k)] with ω h1 h2 h3 h4
      rw [h1, Pi.smul_apply, h2, Pi.smul_apply, h3,
        ContinuousLinearMap.smulRight_apply, one_apply_eq_self, h4, smul_smul,
        smul_smul, smul_smul]
      congr 1
      ring
    filter_upwards [coeFn_finsetSum_lp_vec (E := ℌ) (α := Ω) (μ := P) (κ := Fin N) Finset.univ _,
      ae_all_iff.mpr hterm_ae] with ω hsum hk
    rw [hsum]
    simp_rw [hk]
    rw [← Finset.smul_sum, div_eq_inv_mul]
  have hae_rhs :
      (⇑DG : Ω → ℌ) =ᵐ[P]
      fun ω ↦ (2 / Real.sqrt (2 * (N : ℝ))) •
        ∑ j : Fin N, (canonProjMatrix h H N *ᵥ isonormalWhitenVec W e ω) j • e j := by
    have hterm_j : ∀ j : Fin N,
        (⇑((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (e j)).compLp
          (∑ i : Fin N, canonProjMatrix h H N j i • hW.toL2Isometry (e i))) : Ω → ℌ) =ᵐ[P]
        fun ω ↦ (canonProjMatrix h H N *ᵥ isonormalWhitenVec W e ω) j • e j := fun j ↦ by
      have hterm_i : ∀ i : Fin N,
          (⇑(canonProjMatrix h H N j i • hW.toL2Isometry (e i)) : Ω → ℝ) =ᵐ[P]
          fun ω ↦ canonProjMatrix h H N j i * W (e i) ω := fun i ↦ by
        filter_upwards [Lp.coeFn_smul (canonProjMatrix h H N j i) (hW.toL2Isometry (e i)),
          hW.coeFn_toL2Isometry (e i)] with ω hs hw
        rw [hs, Pi.smul_apply, smul_eq_mul, hw]
      filter_upwards [ContinuousLinearMap.coeFn_compLp
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (e j))
          (∑ i : Fin N, canonProjMatrix h H N j i • hW.toL2Isometry (e i)),
        coeFn_finsetSum_lp' Finset.univ (fun i ↦ canonProjMatrix h H N j i • hW.toL2Isometry (e i)),
        ae_all_iff.mpr hterm_i] with ω hcomp hsum hi
      rw [hcomp, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, hsum]
      congr 1
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ hi i
    filter_upwards [Lp.coeFn_smul (2 / Real.sqrt (2 * (N : ℝ))) (_ : Lp ℌ 2 P),
      coeFn_finsetSum_lp_vec (E := ℌ) (α := Ω) (μ := P) (κ := Fin N) Finset.univ _,
      ae_all_iff.mpr hterm_j] with ω hsm hsum hj
    rw [hsm, Pi.smul_apply, hsum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ hj j
  filter_upwards [hae_lhs, hae_rhs] with ω hl hr
  rw [hl, hr]
  congr 1
  let v : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 (isonormalWhitenVec W e ω)
  have hv_repr : v = ∑ k : Fin N, (b.repr v).ofLp k • b k := (b.sum_repr v).symm
  have hP_repr : (canonProjMatrix h H N).toEuclideanLin v =
      ∑ k : Fin N, (μ k * (b.repr v).ofLp k) • b k := by
    conv_lhs => rw [hv_repr]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul]
    have hbk : (canonProjMatrix h H N).toEuclideanLin (b k) = μ k • b k := by
      ext j
      exact congrFun ((isHermitian_canonProjMatrix h H N).mulVec_eigenvectorBasis k) j
    rw [hbk, smul_smul, mul_comm]
  have hsum_f :
      ∑ k : Fin N, (μ k * W (eigenOrthonormalFamily h H N e k) ω) •
        eigenOrthonormalFamily h H N e k =
      ∑ k : Fin N, (μ k * (b.repr v).ofLp k) • (∑ j : Fin N, (b k).ofLp j • e j) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [isonormal_eigenOrthonormalFamily_apply h H N W e k ω, eigenOrthonormalFamily_def]
  rw [hsum_f]
  simp_rw [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_smul]
  congr 1
  have hcoord := congrArg (fun x : EuclideanSpace ℝ (Fin N) ↦ x.ofLp j) hP_repr
  rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply] at hcoord
  simpa [Matrix.mulVec, dotProduct, v] using hcoord.symm

/-- **Lemma 4.13 (Equation (4.10), pointwise `P`-a.e. Malliavin norm-squared identity on
arbitrary real Hilbert space `ℌ`)**:
for any complete real inner product space `ℌ`, any `IsIsonormalProcess W P`, and any orthonormal
family `e : Fin N → ℌ`,
`‖D \widetilde{G}_N(ω)‖_ℌ² = 2 \widehat{\alpha}_N²(Z(ω)) / \alpha²` holds `P`-almost everywhere
on `Ω`. -/
theorem isonormalDeriv_norm_sq_malliavinScaleChaosIsonormal {h : ℝ} (hh : 0 < h) {m : ℕ}
    (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : α ≠ 0) {ℌ Ω : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ]
    [MeasurableSpace Ω] {W : ℌ →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {e : Fin N → ℌ} (he : Orthonormal ℝ e) :
    ∀ᵐ ω ∂P,
      ‖isonormalDeriv W P (malliavinScaleChaosIsonormal h H N hW e) ω‖ ^ 2 =
        2 * alphaSqHat h H N (isonormalObsVec h H N θ α W e ω) / α ^ 2 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let DG : Lp ℌ 2 P :=
    (2 / Real.sqrt (2 * (N : ℝ))) • ∑ j : Fin N,
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (e j)).compLp
        (∑ i : Fin N, canonProjMatrix h H N j i • hW.toL2Isometry (e i))
  have hD : HasIsonormalDeriv W P (malliavinScaleChaosIsonormal h H N hW e) DG :=
    hasIsonormalDeriv_malliavinScaleChaosIsonormal h H N hW he
  rw [hD.isonormalDeriv_eq hW]
  have hae_DG :
      (⇑DG : Ω → ℌ) =ᵐ[P]
      fun ω ↦ (2 / Real.sqrt (2 * (N : ℝ))) •
        ∑ j : Fin N, (canonProjMatrix h H N *ᵥ isonormalWhitenVec W e ω) j • e j := by
    have hterm_j : ∀ j : Fin N,
        (⇑((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (e j)).compLp
          (∑ i : Fin N, canonProjMatrix h H N j i • hW.toL2Isometry (e i))) : Ω → ℌ) =ᵐ[P]
        fun ω ↦ (canonProjMatrix h H N *ᵥ isonormalWhitenVec W e ω) j • e j := fun j ↦ by
      have hterm_i : ∀ i : Fin N,
          (⇑(canonProjMatrix h H N j i • hW.toL2Isometry (e i)) : Ω → ℝ) =ᵐ[P]
          fun ω ↦ canonProjMatrix h H N j i * W (e i) ω := fun i ↦ by
        filter_upwards [Lp.coeFn_smul (canonProjMatrix h H N j i) (hW.toL2Isometry (e i)),
          hW.coeFn_toL2Isometry (e i)] with ω hs hw
        rw [hs, Pi.smul_apply, smul_eq_mul, hw]
      filter_upwards [ContinuousLinearMap.coeFn_compLp
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (e j))
          (∑ i : Fin N, canonProjMatrix h H N j i • hW.toL2Isometry (e i)),
        coeFn_finsetSum_lp' Finset.univ (fun i ↦ canonProjMatrix h H N j i • hW.toL2Isometry (e i)),
        ae_all_iff.mpr hterm_i] with ω hcomp hsum hi
      rw [hcomp, ContinuousLinearMap.smulRight_apply,
        one_apply_eq_self, hsum]
      congr 1
      rw [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun i _ ↦ hi i
    filter_upwards [Lp.coeFn_smul (2 / Real.sqrt (2 * (N : ℝ))) (_ : Lp ℌ 2 P),
      coeFn_finsetSum_lp_vec (E := ℌ) (α := Ω) (μ := P) (κ := Fin N) Finset.univ _,
      ae_all_iff.mpr hterm_j] with ω hsm hsum hj
    rw [hsm, Pi.smul_apply, hsum]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ hj j
  filter_upwards [hae_DG] with ω hω
  rw [hω, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, div_pow, Real.sq_sqrt (by positivity)]
  have hnorm_sum :
      ‖∑ j : Fin N, (canonProjMatrix h H N *ᵥ isonormalWhitenVec W e ω) j • e j‖ ^ 2 =
        ∑ j : Fin N, (canonProjMatrix h H N *ᵥ isonormalWhitenVec W e ω) j ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
        he.1 j, one_pow, mul_one, sq]
    · intro k _ hkj
      rw [real_inner_smul_left, real_inner_smul_right, he.2 hkj.symm, mul_zero, mul_zero]
    · intro hj; exact False.elim (hj (Finset.mem_univ j))
  rw [hnorm_sum]
  have hquad :
      (∑ j : Fin N, (canonProjMatrix h H N *ᵥ isonormalWhitenVec W e ω) j ^ 2) =
        isonormalWhitenVec W e ω ⬝ᵥ (canonProjMatrix h H N *ᵥ isonormalWhitenVec W e ω) := by
    have hdot : (∑ j : Fin N, (canonProjMatrix h H N *ᵥ isonormalWhitenVec W e ω) j ^ 2) =
        (canonProjMatrix h H N *ᵥ isonormalWhitenVec W e ω) ⬝ᵥ
          (canonProjMatrix h H N *ᵥ isonormalWhitenVec W e ω) := by
      simp [dotProduct, sq]
    rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (canonProjMatrix_isSymm h H N).eq, Matrix.mulVec_mulVec,
      canonProjMatrix_mul_self hh hm hH hN, dotProduct_comm]
  rw [hquad, ← alphaSqHat_isonormalObsVec hh hm hH hN θ hα W e ω]
  field_simp [hNpos.ne', hα]

/-- **Lemma 4.13 (Equation (4.10) for any coupled process `Z` on `(Ω, P)`)**:
for any `Z : Ω → Fin N → ℝ` whose whitened centered vector satisfies
`whitenMap h H N (WithLp.toLp 2 (Z ω) - θ • obsTimeLp h N) = α • WithLp.toLp 2 (V ω)` a.e.,
`‖D \widetilde{G}_N(ω)‖_ℌ² = 2 \widehat{\alpha}_N²(Z(ω)) / \alpha²` `P`-a.e. -/
theorem isonormalDeriv_norm_sq_malliavinScaleChaosIsonormal_of_whiten {h : ℝ} (hh : 0 < h)
    {m : ℕ} (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N)
    (θ : ℝ) {α : ℝ} (hα : α ≠ 0) {ℌ Ω : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ]
    [MeasurableSpace Ω] {W : ℌ →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {e : Fin N → ℌ} (he : Orthonormal ℝ e) {Z : Ω → Fin N → ℝ}
    (hZ : ∀ᵐ ω ∂P,
      whitenMap h H N (WithLp.toLp 2 (Z ω) - θ • obsTimeLp h N) =
        α • WithLp.toLp 2 (isonormalWhitenVec W e ω)) :
    ∀ᵐ ω ∂P,
      ‖isonormalDeriv W P (malliavinScaleChaosIsonormal h H N hW e) ω‖ ^ 2 =
        2 * alphaSqHat h H N (Z ω) / α ^ 2 := by
  have hΓ := posDef_mmfbmCovMatrix hh hm hH N
  have hmul_inv : CFC.sqrt (mmfbmCovMatrix h H N) * (CFC.sqrt (mmfbmCovMatrix h H N))⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ hΓ.isUnit_det_sqrt
  filter_upwards [isonormalDeriv_norm_sq_malliavinScaleChaosIsonormal hh hm hH hN θ hα hW he,
    hZ] with ω hnorm hω
  have hZ_eq : Z ω = isonormalObsVec h H N θ α W e ω := by
    have hmul := congrArg
      (fun x : EuclideanSpace ℝ (Fin N) ↦
        CFC.sqrt (mmfbmCovMatrix h H N) *ᵥ x.ofLp) hω
    have hsub : (WithLp.toLp 2 (Z ω) - θ • obsTimeLp h N).ofLp = Z ω - θ • obsTimeVec h N := by
      ext j; simp [obsTimeLp_apply]
    rw [whitenMap_def, Matrix.toEuclideanCLM_apply] at hmul
    have hmul' : CFC.sqrt (mmfbmCovMatrix h H N) *ᵥ
        ((CFC.sqrt (mmfbmCovMatrix h H N))⁻¹ *ᵥ
          (WithLp.toLp 2 (Z ω) - θ • obsTimeLp h N).ofLp) =
        CFC.sqrt (mmfbmCovMatrix h H N) *ᵥ (α • isonormalWhitenVec W e ω) := hmul
    rw [hsub, Matrix.mulVec_mulVec, hmul_inv, Matrix.one_mulVec, Matrix.mulVec_smul] at hmul'
    ext i
    have hi := congrFun hmul' i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, isonormalObsVec_def, Pi.add_apply]
      at hi ⊢
    linarith
  rw [hZ_eq, hnorm]

end IsonormalHilbertLemma413

section IsonormalNourdinPeccati

private lemma memLp_two_id_chiSquaredMeasure' {k : ℝ} (hk : 0 < k) :
    MemLp (id : ℝ → ℝ) 2 (chiSquaredMeasure k) :=
  (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr <|
    ((integrable_rpow_chiSquaredMeasure_iff hk 2).mpr (by linarith)).congr
      ((ae_nonneg_chiSquaredMeasure k).mono fun x _ ↦ by simp)

private lemma isonormalSteinWeight_malliavinScaleChaosIsonormal_ae_eq {h : ℝ} (hh : 0 < h)
    {m : ℕ} (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N)
    {ℌ Ω : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ] [CompleteSpace ℌ]
    [MeasurableSpace Ω] {W : ℌ →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {e : Fin N → ℌ} (he : Orthonormal ℝ e) :
    isonormalSteinWeight hW (malliavinScaleChaosIsonormal h H N hW e) =ᵐ[P]
      fun ω ↦ alphaSqHat h H N (isonormalObsVec h H N 0 1 W e ω) := by
  have hmem := malliavinScaleChaosIsonormal_mem_isonormalWienerChaos h H N hW he
  have hst := isonormalSteinWeight_ae_eq_of_mem_isonormalWienerChaos hW
    (by decide : (2 : ℕ) ≠ 0) hmem
  have hnorm := isonormalDeriv_norm_sq_malliavinScaleChaosIsonormal hh hm hH
    (le_trans one_le_two hN) 0 one_ne_zero hW he
  filter_upwards [hst, hnorm] with ω h1 h2
  rw [h1, h2]
  norm_num
  ring

private lemma memLp_isonormalSteinWeight_malliavinScaleChaosIsonormal {h : ℝ} (hh : 0 < h)
    {m : ℕ} (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N)
    {ℌ Ω : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ] [CompleteSpace ℌ]
    [MeasurableSpace Ω] {W : ℌ →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {e : Fin N → ℌ} (he : Orthonormal ℝ e) :
    MemLp (isonormalSteinWeight hW (malliavinScaleChaosIsonormal h H N hW e)) 2 P := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hNsub1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN
    linarith
  have hZ := hasLaw_isonormalObsVec_modelLaw hh hm hH 0 1 hW he
  have hchi := hasLaw_alphaSqHat_scaled_modelLaw hh hm hH (le_trans one_le_two hN) 0 one_pos
  have hm_alpha : Measurable
      (fun z : EuclideanSpace ℝ (Fin N) ↦ (N : ℝ) * alphaSqHat h H N z.ofLp / (1 : ℝ) ^ 2) := by
    simp only [alphaSqHat_def, dotProduct, Matrix.mulVec]; fun_prop
  have hcomp_law :
      HasLaw (fun ω ↦ (N : ℝ) * alphaSqHat h H N (isonormalObsVec h H N 0 1 W e ω))
        (chiSquaredMeasure ((N : ℝ) - 1)) P := by
    have hcomp := (HasLaw.comp ⟨hm_alpha.aemeasurable, hchi.map_eq⟩ hZ)
    simpa only [Function.comp_def, one_pow, div_one] using hcomp
  have hmem_scaled :
      MemLp (fun ω ↦ (N : ℝ) * alphaSqHat h H N (isonormalObsVec h H N 0 1 W e ω)) 2 P :=
    (memLp_map_measure_iff aestronglyMeasurable_id hcomp_law.aemeasurable).mp
      (by rw [hcomp_law.map_eq]; exact memLp_two_id_chiSquaredMeasure' hNsub1)
  have hmem_alpha :
      MemLp (fun ω ↦ alphaSqHat h H N (isonormalObsVec h H N 0 1 W e ω)) 2 P := by
    have hsm := hmem_scaled.const_mul (N : ℝ)⁻¹
    refine hsm.ae_eq (ae_of_all _ fun ω ↦ ?_)
    field_simp [hNpos.ne']
  exact hmem_alpha.ae_eq (isonormalSteinWeight_malliavinScaleChaosIsonormal_ae_eq hh hm hH hN
    hW he).symm

private lemma integral_one_sub_isonormalSteinWeight_sq {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N)
    {ℌ Ω : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ] [CompleteSpace ℌ]
    [MeasurableSpace Ω] {W : ℌ →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {e : Fin N → ℌ} (he : Orthonormal ℝ e) :
    ∫ ω, (1 - isonormalSteinWeight hW (malliavinScaleChaosIsonormal h H N hW e) ω) ^ 2 ∂P =
      (2 * (N : ℝ) - 1) / (N : ℝ) ^ 2 := by
  have hZ := hasLaw_isonormalObsVec_modelLaw hh hm hH 0 1 hW he
  let φ : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦ (alphaSqHat h H N z.ofLp - 1) ^ 2
  have hφ_meas : Measurable φ := by
    simp only [φ, alphaSqHat_def, dotProduct, Matrix.mulVec]; fun_prop
  have hcongr :
      (fun ω ↦ (1 - isonormalSteinWeight hW (malliavinScaleChaosIsonormal h H N hW e) ω) ^ 2)
        =ᵐ[P] fun ω ↦ φ (WithLp.toLp 2 (isonormalObsVec h H N 0 1 W e ω)) := by
    filter_upwards [isonormalSteinWeight_malliavinScaleChaosIsonormal_ae_eq hh hm hH hN hW he]
      with ω hω
    dsimp only [φ]
    rw [hω]
    ring
  rw [integral_congr_ae hcongr, ← integral_map hZ.aemeasurable hφ_meas.aestronglyMeasurable,
    hZ.map_eq]
  have hmse := mse_alphaSqHat_modelLaw hh hm hH hN 0 one_pos
  simpa only [one_pow, mul_one] using hmse

/-- **Second proof of Theorem 4.12 (`L²` Malliavin derivative convergence)**:
`E[(‖D \widetilde{G}_N‖_ℌ² - 2)²] = 4 (2N - 1) / N²` (`manuscript.tex:1201-1205`). -/
theorem integral_isonormalDeriv_norm_sq_sub_two_sq {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N)
    {ℌ Ω : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ] [CompleteSpace ℌ]
    [MeasurableSpace Ω] {W : ℌ →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {e : Fin N → ℌ} (he : Orthonormal ℝ e) :
    ∫ ω, (‖isonormalDeriv W P (malliavinScaleChaosIsonormal h H N hW e) ω‖ ^ 2 - 2) ^ 2 ∂P =
      4 * (2 * (N : ℝ) - 1) / (N : ℝ) ^ 2 := by
  have hmem := malliavinScaleChaosIsonormal_mem_isonormalWienerChaos h H N hW he
  have hst := isonormalSteinWeight_ae_eq_of_mem_isonormalWienerChaos hW
    (by decide : (2 : ℕ) ≠ 0) hmem
  have hcongr :
      (fun ω ↦ (‖isonormalDeriv W P (malliavinScaleChaosIsonormal h H N hW e) ω‖ ^ 2 - 2) ^ 2)
        =ᵐ[P]
      fun ω ↦
        4 * (1 - isonormalSteinWeight hW (malliavinScaleChaosIsonormal h H N hW e) ω) ^ 2 := by
    filter_upwards [hst] with ω hω
    rw [hω]
    ring
  rw [integral_congr_ae hcongr, integral_const_mul,
    integral_one_sub_isonormalSteinWeight_sq hh hm hH hN hW he]
  ring

/-- `‖D \widetilde{G}_N‖_ℌ² → 2` in `L²(P)` as `N → ∞` on any complete real inner product space `ℌ`
(`manuscript.tex:1201-1205`). -/
theorem tendsto_integral_isonormalDeriv_norm_sq_sub_two_sq {h : ℝ} (hh : 0 < h) {m : ℕ}
    (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H)
    {ℌ Ω : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ] [CompleteSpace ℌ]
    [MeasurableSpace Ω] {W : ℌ →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {e : ℕ → ℌ} (he : Orthonormal ℝ e) :
    Tendsto (fun N : ℕ ↦
        ∫ ω, (‖isonormalDeriv W P
          (malliavinScaleChaosIsonormal h H N hW (fun i : Fin N ↦ e i.1)) ω‖ ^ 2 - 2) ^ 2 ∂P)
      atTop (𝓝 0) := by
  have hlim : Tendsto (fun N : ℕ ↦ 4 * (2 * (N : ℝ) - 1) / (N : ℝ) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ 8 / (N : ℝ) - 4 / (N : ℝ) ^ 2) atTop (𝓝 0) := by
      simpa only [sub_zero, Function.comp_def] using
        ((tendsto_const_nhds (x := (8 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop (R := ℝ))).sub
            ((tendsto_const_nhds (x := (4 : ℝ))).div_atTop
              ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
                (tendsto_natCast_atTop_atTop (R := ℝ))))
    exact h1.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ by
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hN0]; ring)
  refine hlim.congr' (eventually_ge_atTop 2 |>.mono fun N hN ↦ ?_)
  exact (integral_isonormalDeriv_norm_sq_sub_two_sq hh hm hH hN hW
    (he.comp Fin.val Fin.val_injective)).symm

/-- **Quantitative Nourdin–Peccati `W₁` bound on arbitrary Hilbert space `ℌ`** (Lemma 4.13):
`W₁(Law(\widetilde{G}_N), N(0, 1)) ≤ √(2 / π) √((2N - 1) / N²)` for `2 ≤ N`. -/
theorem wassersteinEDist_one_map_malliavinScaleChaosIsonormal_le {h : ℝ} (hh : 0 < h)
    {m : ℕ} (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N)
    {ℌ Ω : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ] [CompleteSpace ℌ]
    [MeasurableSpace Ω] {W : ℌ →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {e : Fin N → ℌ} (he : Orthonormal ℝ e) :
    TauCeti.wassersteinEDist 1
        (P.map (malliavinScaleChaosIsonormal h H N hW e)) (gaussianReal 0 1) ≤
      ENNReal.ofReal
        (Real.sqrt (2 / Real.pi) * Real.sqrt ((2 * (N : ℝ) - 1) / (N : ℝ) ^ 2)) := by
  have hmem := malliavinScaleChaosIsonormal_mem_isonormalWienerChaos h H N hW he
  have hsob := hW.inIsonormalSobolev_of_mem_isonormalWienerChaos hmem
  have hmean := hW.integral_eq_zero_of_mem_isonormalWienerChaos (by omega) hmem
  have hW2 := memLp_isonormalSteinWeight_malliavinScaleChaosIsonormal hh hm hH hN hW he
  refine (wassersteinEDist_one_isonormal_le_sqrt hW hsob hmean hW2).trans
    (ENNReal.ofReal_le_ofReal ?_)
  rw [integral_one_sub_isonormalSteinWeight_sq hh hm hH hN hW he]

/-- **Quantitative Nourdin–Peccati Kolmogorov bound on arbitrary Hilbert space `ℌ`**:
`|P(\widetilde{G}_N ≤ x) - Φ(x)| ≤ √((2N - 1) / N²)` for `2 ≤ N`. -/
theorem abs_measureReal_le_sub_cdf_malliavinScaleChaosIsonormal_le {h : ℝ} (hh : 0 < h)
    {m : ℕ} (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N)
    {ℌ Ω : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ] [CompleteSpace ℌ]
    [MeasurableSpace Ω] {W : ℌ →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {e : Fin N → ℌ} (he : Orthonormal ℝ e) (x : ℝ) :
    |P.real {ω | malliavinScaleChaosIsonormal h H N hW e ω ≤ x} - cdf (gaussianReal 0 1) x| ≤
      Real.sqrt ((2 * (N : ℝ) - 1) / (N : ℝ) ^ 2) := by
  have hmem := malliavinScaleChaosIsonormal_mem_isonormalWienerChaos h H N hW he
  have hsob := hW.inIsonormalSobolev_of_mem_isonormalWienerChaos hmem
  have hmean := hW.integral_eq_zero_of_mem_isonormalWienerChaos (by omega) hmem
  have hW2 := memLp_isonormalSteinWeight_malliavinScaleChaosIsonormal hh hm hH hN hW he
  refine (abs_measureReal_le_sub_cdf_le_sqrt_isonormal hW hsob hmean hW2 x).trans ?_
  rw [integral_one_sub_isonormalSteinWeight_sq hh hm hH hN hW he]

private lemma norm_charFun_map_sub_gaussianReal_le_isonormal {ℌ Ω : Type*}
    [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ] [CompleteSpace ℌ] [MeasurableSpace Ω]
    {W : ℌ →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {F : Lp ℝ 2 P} (hF : InIsonormalSobolev W P F) (hmean : ∫ ω, F ω ∂P = 0)
    (hW2 : MemLp (isonormalSteinWeight hW F) 2 P) (t : ℝ) :
    ‖charFun (P.map F) t - charFun (gaussianReal 0 1) t‖ ≤
      2 * (Real.sqrt (2 / Real.pi) * |t| *
        Real.sqrt (∫ ω, (1 - isonormalSteinWeight hW F ω) ^ 2 ∂P)) := by
  have _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hmul_lip : LipschitzWith ‖t‖₊ (fun x : ℝ ↦ t * x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [coe_nnNorm, Real.norm_eq_abs, Real.dist_eq, Real.dist_eq, ← mul_sub, abs_mul]
  have hcos_lip : LipschitzWith ‖t‖₊ (fun x : ℝ ↦ Real.cos (t * x)) := by
    simpa only [one_mul, Function.comp_def] using Real.lipschitzWith_cos.comp hmul_lip
  have hsin_lip : LipschitzWith ‖t‖₊ (fun x : ℝ ↦ Real.sin (t * x)) := by
    simpa only [one_mul, Function.comp_def] using Real.lipschitzWith_sin.comp hmul_lip
  have hint : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
      Integrable (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) μ := fun μ _ ↦
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x ↦ by
      rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp]; simp)
  have hexp : ∀ x : ℝ, Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I) =
      ↑(Real.cos (t * x)) + ↑(Real.sin (t * x)) * Complex.I := fun x ↦ by
    rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
  have hre_eq : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
      (charFun μ t).re = ∫ x : ℝ, Real.cos (t * x) ∂μ := fun μ _ ↦ by
    rw [charFun_apply_real, ← RCLike.re_eq_complex_re, ← integral_re (hint μ)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [RCLike.re_eq_complex_re, hexp x]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
  have him_eq : ∀ (μ : Measure ℝ) [IsFiniteMeasure μ],
      (charFun μ t).im = ∫ x : ℝ, Real.sin (t * x) ∂μ := fun μ _ ↦ by
    rw [charFun_apply_real, ← RCLike.im_eq_complex_im, ← integral_im (hint μ)]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [RCLike.im_eq_complex_im, hexp x]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
      mul_one, Complex.I_re, mul_zero, add_zero, zero_add]
  have hre := abs_integral_comp_sub_gaussianReal_le_isonormal hW hF hmean hcos_lip
  have him := abs_integral_comp_sub_gaussianReal_le_isonormal hW hF hmean hsin_lip
  have hnorm_z : ∀ z : ℂ, ‖z‖ ≤ |z.re| + |z.im| := fun z ↦ by
    have h := norm_add_le (z.re : ℂ) ((z.im : ℂ) * Complex.I)
    rwa [Complex.re_add_im, Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_eq_abs, Real.norm_eq_abs] at h
  have : IsProbabilityMeasure (P.map F) :=
    (Measure.isProbabilityMeasure_map_iff
      (Lp.aestronglyMeasurable F).aemeasurable).mpr inferInstance
  have hre_map : ∫ ω, Real.cos (t * F ω) ∂P = ∫ z, Real.cos (t * z) ∂(P.map F) :=
    (integral_map (Lp.aestronglyMeasurable F).aemeasurable
      (by fun_prop : Continuous fun z : ℝ ↦ Real.cos (t * z)).aestronglyMeasurable).symm
  have him_map : ∫ ω, Real.sin (t * F ω) ∂P = ∫ z, Real.sin (t * z) ∂(P.map F) :=
    (integral_map (Lp.aestronglyMeasurable F).aemeasurable
      (by fun_prop : Continuous fun z : ℝ ↦ Real.sin (t * z)).aestronglyMeasurable).symm
  rw [hre_map, ← hre_eq (P.map F), ← hre_eq (gaussianReal 0 1), ← Complex.sub_re] at hre
  rw [him_map, ← him_eq (P.map F), ← him_eq (gaussianReal 0 1), ← Complex.sub_im] at him
  simp only [coe_nnNorm, Real.norm_eq_abs] at hre him
  have hcs := integral_abs_one_sub_isonormalSteinWeight_le_sqrt hW hW2
  have hre' := hre.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
  have him' := him.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
  exact (hnorm_z _).trans (by linarith [hre', him'])

/-- **Lemma 4.13 / Theorem 4.12 (Second proof via Malliavin calculus on an arbitrary ambient
real Hilbert space `ℌ`)**: for any orthonormal sequence `e : ℕ → ℌ`, `\widetilde{G}_N →^d N(0, 1)`
on `(Ω, P)`. -/
theorem tendstoInDistribution_malliavinScaleChaosIsonormal {h : ℝ} (hh : 0 < h)
    {m : ℕ} (hm : 0 < m) {H : Fin m → ℝ} (hH : IsValidHurstVector H)
    {ℌ Ω : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ] [CompleteSpace ℌ]
    [MeasurableSpace Ω] {W : ℌ →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {e : ℕ → ℌ} (he : Orthonormal ℝ e) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {W_lim : Ω' → ℝ} (hW_lim : HasLaw W_lim (gaussianReal 0 1) P') :
    have _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
    TendstoInDistribution
      (fun N : ℕ ↦
        (⇑(malliavinScaleChaosIsonormal h H N hW (fun i : Fin N ↦ e i.1)) : Ω → ℝ))
      atTop W_lim (fun _ ↦ P) P' := by
  have _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  rw [tendstoInDistribution_iff_tendsto_charFun
    (fun N ↦ (Lp.aestronglyMeasurable _).aemeasurable) hW_lim.aemeasurable]
  intro t
  rw [hW_lim.map_eq]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hrhs_tend : Tendsto (fun N : ℕ ↦
      2 * (Real.sqrt (2 / Real.pi) * |t| * Real.sqrt ((2 * (N : ℝ) - 1) / (N : ℝ) ^ 2)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ 2 / (N : ℝ) - 1 / (N : ℝ) ^ 2) atTop (𝓝 0) := by
      simpa only [sub_zero, Function.comp_def] using ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop (R := ℝ))).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))))
    have h2 : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ) - 1) / (N : ℝ) ^ 2) atTop (𝓝 0) :=
      h1.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ by
        have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hN0])
    have h3 : Tendsto (fun N : ℕ ↦ Real.sqrt ((2 * (N : ℝ) - 1) / (N : ℝ) ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp h2
    simpa only [mul_zero] using (h3.const_mul (Real.sqrt (2 / Real.pi) * |t|)).const_mul 2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_ge_atTop 2 |>.mono fun N hN ↦ ?_) hrhs_tend
  have heN : Orthonormal ℝ (fun i : Fin N ↦ e i.1) :=
    he.comp Fin.val Fin.val_injective
  have hmem := malliavinScaleChaosIsonormal_mem_isonormalWienerChaos h H N hW heN
  have hsob := hW.inIsonormalSobolev_of_mem_isonormalWienerChaos hmem
  have hmean := hW.integral_eq_zero_of_mem_isonormalWienerChaos (by omega) hmem
  have hW2 := memLp_isonormalSteinWeight_malliavinScaleChaosIsonormal hh hm hH hN hW heN
  have hcf := norm_charFun_map_sub_gaussianReal_le_isonormal hW hsob hmean hW2 t
  rwa [integral_one_sub_isonormalSteinWeight_sq hh hm hH hN hW heN] at hcf

/-- **Theorem 4.12 (Equation (4.9), Second proof via Hilbert-space Malliavin calculus)**:
for any complete real inner product space `ℌ`, `IsIsonormalProcess W P`, and orthonormal sequence
`e : ℕ → ℌ`, `F_N(Z) →^d N(0, 1)` on `(Ω, P)`. -/
theorem tendstoInDistribution_scaleAsympStat_isonormal {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (θ : ℝ) {α : ℝ} (hα : 0 < α)
    {ℌ Ω : Type*} [NormedAddCommGroup ℌ] [InnerProductSpace ℝ ℌ] [CompleteSpace ℌ]
    [MeasurableSpace Ω] {W : ℌ →ₗ[ℝ] (Ω → ℝ)} {P : Measure Ω} (hW : IsIsonormalProcess W P)
    {e : ℕ → ℌ} (he : Orthonormal ℝ e) {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {W_lim : Ω' → ℝ} (hW_lim : HasLaw W_lim (gaussianReal 0 1) P') :
    have _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
    TendstoInDistribution
      (fun N ω ↦ scaleAsympStat h H N α (isonormalObsVec h H N θ α W (fun i : Fin N ↦ e i.1) ω))
      atTop W_lim (fun _ ↦ P) P' := by
  have _ : IsProbabilityMeasure P := hW.isProbabilityMeasure
  have hG_tend := tendstoInDistribution_malliavinScaleChaosIsonormal hh hm hH hW he hW_lim
  let G_mod : (N : ℕ) → Ω → ℝ := fun N ω ↦
    scaleAsympStat h H N α (isonormalObsVec h H N θ α W (fun i : Fin N ↦ e i.1) ω) +
      (Real.sqrt (2 * (N : ℝ)))⁻¹
  have hG_mod_meas : ∀ N, AEMeasurable (G_mod N) P := fun N ↦ by
    have hZ := hasLaw_isonormalObsVec_modelLaw hh hm hH θ α hW
      (he.comp Fin.val Fin.val_injective) (N := N)
    exact ((measurable_scaleAsympStat h H N α).add measurable_const).aemeasurable.comp_aemeasurable
      hZ.aemeasurable
  have hG_mod_tend : TendstoInDistribution G_mod atTop W_lim (fun _ ↦ P) P' := by
    refine ⟨hG_mod_meas, hW_lim.aemeasurable,
      hG_tend.tendsto.congr' (eventually_ge_atTop 1 |>.mono fun N hN ↦ ?_)⟩
    apply ProbabilityMeasure.toMeasure_injective
    simp only [ProbabilityMeasure.coe_mk]
    exact Measure.map_congr (malliavinScaleChaosIsonormal_ae_eq_scaleAsympStat hh hm hH hN θ hα.ne'
      hW (fun i : Fin N ↦ e i.1))
  have hscale_meas : ∀ N, AEMeasurable
      (fun ω ↦ scaleAsympStat h H N α (isonormalObsVec h H N θ α W (fun i : Fin N ↦ e i.1) ω))
      P := fun N ↦ by
    have hZ := hasLaw_isonormalObsVec_modelLaw hh hm hH θ α hW
      (he.comp Fin.val Fin.val_injective) (N := N)
    exact (measurable_scaleAsympStat h H N α).aemeasurable.comp_aemeasurable hZ.aemeasurable
  have hshift_lim : Tendsto (fun N : ℕ ↦ (Real.sqrt (2 * (N : ℝ)))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      (Tendsto.const_mul_atTop zero_lt_two (tendsto_natCast_atTop_atTop (R := ℝ))))
  refine tendstoInDistribution_of_tendsto_measure_dist_ge hG_mod_tend hscale_meas fun ε hε ↦ ?_
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hshift_lim.eventually (gt_mem_nhds hε)] with N hN
  rw [show {ω : Ω | ε ≤ dist (scaleAsympStat h H N α
      (isonormalObsVec h H N θ α W (fun i : Fin N ↦ e i.1) ω)) (G_mod N ω)} = ∅ from
    Set.eq_empty_of_forall_notMem fun ω hω ↦ by
      have hdist : dist (scaleAsympStat h H N α
          (isonormalObsVec h H N θ α W (fun i : Fin N ↦ e i.1) ω)) (G_mod N ω) =
          (Real.sqrt (2 * (N : ℝ)))⁻¹ := by
        dsimp only [G_mod]
        rw [Real.dist_eq, sub_add_cancel_left, abs_neg,
          abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      rw [Set.mem_ofPred_eq, hdist] at hω
      linarith,
    measureReal_empty]

/-- **Infinite-dimensional Hilbert-space witness for Lemma 4.13 and Theorem 4.12 (Equation (4.9))**:
on the infinite-dimensional Hilbert space `WienerH = L²(ℝ)` (`¬ FiniteDimensional ℝ WienerH`) with
canonical isonormal Gaussian process `wienerIso : WienerH →ₗ[ℝ] (WienerOmega → ℝ)` and Hermite
orthonormal sequence `e = TauCeti.hermiteFunctionLp ℝ`, all conclusions of Lemma 4.13 hold pointwise
almost everywhere and `F_N →^d N(0, 1)`. -/
theorem exists_infiniteDimensional_isonormal_malliavinScaleChaos_witness :
    let ℌ := PaperLib.ProbabilityTheory.WienerH
    let Ω := PaperLib.ProbabilityTheory.WienerOmega
    let P := PaperLib.ProbabilityTheory.wienerSeqMeasure
    let W := PaperLib.ProbabilityTheory.wienerIso
    let hW := PaperLib.ProbabilityTheory.isIsonormalProcess_wienerIso
    let e := TauCeti.hermiteFunctionLp ℝ
    let h : ℝ := 1
    let m : ℕ := 2
    let H : Fin m → ℝ := ![3 / 4, 4 / 5]
    let θ : ℝ := 1
    let α : ℝ := 2
    let N : ℕ := 2
    let eN : Fin N → ℌ := fun i ↦ e i.1
    (¬ FiniteDimensional ℝ ℌ) ∧
      Orthonormal ℝ e ∧
      malliavinScaleChaosIsonormal h H N hW eN ∈ isonormalWienerChaos W P 2 ∧
      (∫ ω, (malliavinScaleChaosIsonormal h H N hW eN ω) ^ 2 ∂P = ((N : ℝ) - 1) / N) ∧
      (∀ᵐ (ω : Ω) ∂P,
        ‖isonormalDeriv W P (malliavinScaleChaosIsonormal h H N hW eN) ω‖ ^ 2 =
          2 * alphaSqHat h H N (isonormalObsVec h H N θ α W eN ω) / α ^ 2) ∧
      (have _ : IsProbabilityMeasure (gaussianReal (0 : ℝ) (1 : ℝ≥0)) :=
        ProbabilityTheory.instIsProbabilityMeasureGaussianReal _ _
      TendstoInDistribution
        (fun K ω ↦ scaleAsympStat h H K α (isonormalObsVec h H K θ α W (fun i : Fin K ↦ e i.1) ω))
        atTop id (fun _ ↦ P) (gaussianReal 0 1)) := by
  intro ℌ Ω P W hW e h m H θ α N eN
  have he : Orthonormal ℝ e := TauCeti.orthonormal_hermiteFunctionLp
  have heN : Orthonormal ℝ eN := he.comp Fin.val Fin.val_injective
  have hh : (0 : ℝ) < h := zero_lt_one
  have hm : (0 : ℕ) < m := zero_lt_two
  have hH : IsValidHurstVector H := by
    rw [isValidHurstVector_iff]; intro r; fin_cases r <;> norm_num [H]
  have hα : (0 : ℝ) < α := zero_lt_two
  have hnotfin : ¬ FiniteDimensional ℝ ℌ := fun hfin ↦ by
    have hli : LinearIndependent ℝ e := he.linearIndependent
    have hcard : Cardinal.aleph0 ≤ Module.rank ℝ ℌ := by
      simpa [Cardinal.mk_nat] using hli.cardinal_le_rank
    have hlt := Module.rank_lt_aleph0 (R := ℝ) (M := ℌ)
    exact (not_lt_of_ge hcard) hlt
  have hW_lim : HasLaw (id : ℝ → ℝ) (gaussianReal 0 1) (gaussianReal 0 1) :=
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
  refine ⟨hnotfin, he,
    malliavinScaleChaosIsonormal_mem_isonormalWienerChaos h H N hW heN,
    integral_malliavinScaleChaosIsonormal_sq hh hm hH (by omega) hW heN,
    isonormalDeriv_norm_sq_malliavinScaleChaosIsonormal hh hm hH (by omega) θ hα.ne' hW heN,
    tendstoInDistribution_scaleAsympStat_isonormal hh hm hH θ hα hW he hW_lim⟩

end IsonormalNourdinPeccati

end Papers.arxiv_2609_16976
