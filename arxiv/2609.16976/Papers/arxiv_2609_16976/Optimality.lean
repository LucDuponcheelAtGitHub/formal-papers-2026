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
public import PaperLib.Statistics.Sufficiency.GaussianCompleteness

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import PaperLib.Statistics.LinearModel.GaussianProjection
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Completeness, Sufficiency, and UMVUE Optimality

Exponential-family completeness and spherical-disintegration sufficiency of `(θ̂, α̂²)`, and
unique UMVU optimality of `θ̂`, `α̃²`, and `α̂ / b_N` via Lehmann–Scheffé (Theorem 3.9,
Remark 2.2) for `arXiv:2609.16976`, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_16976.isCompleteFamily_thetaHat_alphaSqHat_modelLaw`,
  `sufficiency_thetaHat_alphaSqHat_modelLaw`: completeness and sufficiency of `(θ̂, α̂²)`
  (Theorem 3.9(i)).
* `Papers.arxiv_2609_16976.thetaHat_umvue_modelLaw`, `alphaSqTilde_umvue_modelLaw`,
  `alphaSqTilde_umvue_of_pos_modelLaw`, `alphaHat_div_biasFactor_umvue_modelLaw`: unique UMVUE
  optimality on `modelLaw` (Theorem 3.9(ii)–(iii)).
* `Papers.arxiv_2609_16976.thetaHat_umvue`, `alphaSqTilde_umvue`,
  `alphaHat_div_biasFactor_umvue`: process-level UMVUE optimality on `(Ω, P)`.

## Source correspondence

* Theorem 3.9 (`manuscript.tex:635-673`): completeness, sufficiency, and UMVUE.
* Remark 2.2 (`manuscript.tex:261`): holds for all `H_r ∈ (0, 1)`.
-/

public section

open Filter Finset Matrix MeasureTheory Metric ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal MatrixOrder NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2609_16976

section CompletenessAndSufficiency

private noncomputable def naturalStat (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ)
    (z : EuclideanSpace ℝ (Fin N)) : Fin 2 → ℝ :=
  ![obsTimeVec h N ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ z.ofLp),
    z.ofLp ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ z.ofLp)]

private lemma measurable_naturalStat (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    Measurable (naturalStat h H N) := by
  refine measurable_pi_iff.mpr fun i ↦ ?_
  fin_cases i <;> · simp only [naturalStat, dotProduct, Matrix.mulVec]; fun_prop

private lemma inner_inv_mmfbmCov_eq (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ)
    (x y : EuclideanSpace ℝ (Fin N)) :
    ⟪x, (mmfbmCovMatrix h H N)⁻¹.toEuclideanLin y⟫ =
      x.ofLp ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ y.ofLp) := by
  rw [PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hyi : ((mmfbmCovMatrix h H N)⁻¹.toEuclideanLin y) i =
      ∑ j : Fin N, (mmfbmCovMatrix h H N)⁻¹ i j * y.ofLp j := by
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply]
  rw [hyi, mul_comm]

private lemma inv_smul_mmfbmCovMatrix {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) {s : ℝ} (hs : s ≠ 0) :
    (s • mmfbmCovMatrix h H N)⁻¹ = s⁻¹ • (mmfbmCovMatrix h H N)⁻¹ := by
  have hΓ := posDef_mmfbmCovMatrix hh hm hH N
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul,
    Matrix.nonsing_inv_mul _ hΓ.det_pos.ne'.isUnit]

private lemma modelLaw_eq_withDensity_naturalStat {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    modelLaw h H N θ (Real.sqrt s) =
      (modelLaw h H N 0 1).withDensity (fun z ↦ ENNReal.ofReal
        (s ^ (-(N : ℝ) / 2) * Real.exp (-θ ^ 2 * infoScalar h H N / (2 * s)) *
          Real.exp ((θ / s) * naturalStat h H N z 0 +
            (1 / 2 - 1 / (2 * s)) * naturalStat h H N z 1))) := by
  have hΓ := posDef_mmfbmCovMatrix hh hm hH N
  have hsΓ : (s • mmfbmCovMatrix h H N).PosDef := hΓ.smul hs
  rw [modelLaw_def, modelLaw_def, Real.sq_sqrt hs.le, zero_smul, one_pow, one_smul,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hsΓ,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hΓ]
  let c : ℝ := s ^ (-(N : ℝ) / 2) * Real.exp (-θ ^ 2 * infoScalar h H N / (2 * s))
  let w : EuclideanSpace ℝ (Fin N) → ℝ := fun z ↦
    c * Real.exp ((θ / s) * naturalStat h H N z 0 +
      (1 / 2 - 1 / (2 * s)) * naturalStat h H N z 1)
  have hw_meas : Measurable (fun z ↦ ENNReal.ofReal (w z)) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.continuous_exp.measurable.comp
      ((measurable_const.mul ((measurable_pi_apply 0).comp (measurable_naturalStat h H N))).add
        (measurable_const.mul ((measurable_pi_apply 1).comp (measurable_naturalStat h H N))))))
  rw [← MeasureTheory.withDensity_mul _
    (TauCeti.Probability.measurable_multivariateGaussianPDF _ _) hw_meas]
  refine MeasureTheory.withDensity_congr_ae (ae_of_all _ fun z ↦ ?_)
  rw [TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDF_def]
  dsimp only [Pi.mul_apply]
  rw [← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg _ _ _)]
  congr 1
  simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, sub_zero, Fintype.card_fin]
  have hdet : (s • mmfbmCovMatrix h H N).det ^ (-(1 : ℝ) / 2) =
      s ^ (-(N : ℝ) / 2) * (mmfbmCovMatrix h H N).det ^ (-(1 : ℝ) / 2) := by
    rw [Matrix.det_smul, Fintype.card_fin, Real.mul_rpow (pow_nonneg hs.le _) hΓ.det_pos.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hs.le]; congr 2; ring
  have hlin : (s • mmfbmCovMatrix h H N)⁻¹.toEuclideanLin (z - θ • obsTimeLp h N) =
      s⁻¹ • (mmfbmCovMatrix h H N)⁻¹.toEuclideanLin (z - θ • obsTimeLp h N) := by
    ext i
    simp only [inv_smul_mmfbmCovMatrix hh hm hH N hs.ne', PiLp.smul_apply, smul_eq_mul]
    rw [← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply,
      ← Matrix.toEuclideanCLM_apply (𝕜 := ℝ), Matrix.toEuclideanCLM_apply_apply]
    simp [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hcross : z.ofLp ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ obsTimeVec h N) =
      obsTimeVec h N ⬝ᵥ ((mmfbmCovMatrix h H N)⁻¹ *ᵥ z.ofLp) := by
    conv_lhs => rw [dotProduct_comm z.ofLp, ← hΓ.inv.isHermitian.isSymm.eq,
      Matrix.mulVec_transpose, ← dotProduct_mulVec]
  have hq_exp : ⟪z - θ • obsTimeLp h N,
        (s • mmfbmCovMatrix h H N)⁻¹.toEuclideanLin (z - θ • obsTimeLp h N)⟫ =
      s⁻¹ * (naturalStat h H N z 1 - 2 * θ * naturalStat h H N z 0 +
        θ ^ 2 * infoScalar h H N) := by
    rw [hlin, real_inner_smul_right, inner_inv_mmfbmCov_eq,
      show (z - θ • obsTimeLp h N).ofLp = z.ofLp - θ • obsTimeVec h N from
        funext fun i ↦ by simp [obsTimeLp_apply]]
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hcross, ← infoScalar_def]
    simp only [naturalStat, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hq0 : ⟪z, (mmfbmCovMatrix h H N)⁻¹.toEuclideanLin z⟫ = naturalStat h H N z 1 := by
    rw [inner_inv_mmfbmCov_eq]; simp [naturalStat]
  rw [hdet, hq_exp, hq0,
    show Real.exp (-(s⁻¹ * (naturalStat h H N z 1 - 2 * θ * naturalStat h H N z 0 +
        θ ^ 2 * infoScalar h H N)) / 2) =
      Real.exp (-θ ^ 2 * infoScalar h H N / (2 * s)) *
        Real.exp ((θ / s) * naturalStat h H N z 0 +
          (1 / 2 - 1 / (2 * s)) * naturalStat h H N z 1) *
        Real.exp (-naturalStat h H N z 1 / 2) by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; field_simp [hs.ne']; ring]
  dsimp only [w, c]; ring

private lemma map_withDensity_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) {T : α → β} (hT : Measurable T) {g : β → ℝ≥0∞} (hg : Measurable g) :
    (μ.withDensity (g ∘ T)).map T = (μ.map T).withDensity g := by
  ext s hs
  rw [Measure.map_apply hT hs, withDensity_apply _ (hT hs), withDensity_apply _ hs,
    MeasureTheory.setLIntegral_map hs hg hT]; rfl

private lemma isCompleteFamily_naturalStat {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) :
    IsCompleteFamily (fun ψ : ℝ × {s : ℝ // 0 < s} ↦
      (modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)).map (naturalStat h H N)) := by
  let _ : IsProbabilityMeasure (modelLaw h H N 0 1) := by rw [modelLaw_def]; infer_instance
  let μ : Measure (Fin 2 → ℝ) := (modelLaw h H N 0 1).map (naturalStat h H N)
  have : IsProbabilityMeasure μ := (Measure.isProbabilityMeasure_map_iff
    (measurable_naturalStat h H N).aemeasurable).mpr inferInstance
  let expDens (θ s : ℝ) (u : Fin 2 → ℝ) : ℝ≥0∞ :=
    ENNReal.ofReal (s ^ (-(N : ℝ) / 2) * Real.exp (-θ ^ 2 * infoScalar h H N / (2 * s)) *
      Real.exp ((θ / s) * u 0 + (1 / 2 - 1 / (2 * s)) * u 1))
  have hexpDens_meas (θ s : ℝ) : Measurable (expDens θ s) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.continuous_exp.measurable.comp
      ((measurable_const.mul (measurable_pi_apply 0)).add
        (measurable_const.mul (measurable_pi_apply 1)))))
  have hQ_eq (ψ : ℝ × {s : ℝ // 0 < s}) :
      (modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)).map (naturalStat h H N) =
        μ.withDensity (expDens ψ.1 ψ.2.1) := by
    have hwd := modelLaw_eq_withDensity_naturalStat hh hm hH N ψ.1 ψ.2.2
    change (modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)) =
      (modelLaw h H N 0 1).withDensity (expDens ψ.1 ψ.2.1 ∘ naturalStat h H N) at hwd
    rw [hwd]
    exact map_withDensity_comp _ (measurable_naturalStat h H N) (hexpDens_meas ψ.1 ψ.2.1)
  intro g hg_int hg_zero ψ
  have hg_meas : AEStronglyMeasurable g μ := by
    have h0 : μ = (modelLaw h H N (0 : ℝ) (Real.sqrt 1)).map (naturalStat h H N) := by simp [μ]
    rw [h0]; exact (hg_int (0, ⟨1, one_pos⟩)).aestronglyMeasurable
  let a : Fin 2 → ℝ := ![-1, -1]
  let b : Fin 2 → ℝ := ![1, 1 / 4]
  have hab : ∀ j, a j < b j := fun j ↦ by fin_cases j <;> norm_num [a, b]
  have hparam (t : Fin 2 → ℝ) (ht : ∀ j, t j ∈ Set.Ioo (a j) (b j)) :
      ∃ ψt : ℝ × {s : ℝ // 0 < s},
        ψt.1 / ψt.2.1 = t 0 ∧ 1 / 2 - 1 / (2 * ψt.2.1) = t 1 := by
    have ht1 : t 1 < 1 / 4 := by simpa [b] using (ht 1).2
    let s : ℝ := (1 - 2 * t 1)⁻¹
    have hs : 0 < s := inv_pos.mpr (by linarith)
    refine ⟨(t 0 * s, ⟨s, hs⟩), by field_simp [hs.ne'], ?_⟩
    rw [show 1 / 2 - 1 / (2 * s) = 1 / 2 - s⁻¹ / 2 by ring, inv_inv (1 - 2 * t 1)]; ring
  have hQ_box (t : Fin 2 → ℝ) (ht : ∀ j, t j ∈ Set.Ioo (a j) (b j)) :
      ∃ ψt : ℝ × {s : ℝ // 0 < s}, ∃ c > 0,
        (modelLaw h H N ψt.1 (Real.sqrt ψt.2.1)).map (naturalStat h H N) =
          μ.withDensity (fun u ↦ ENNReal.ofReal (c * Real.exp (t 0 * u 0 + t 1 * u 1))) := by
    obtain ⟨ψt, h0, h1⟩ := hparam t ht
    have hψt2 : 0 < ψt.2.1 := ψt.2.2
    refine ⟨ψt, ψt.2.1 ^ (-(N : ℝ) / 2) *
      Real.exp (-ψt.1 ^ 2 * infoScalar h H N / (2 * ψt.2.1)), by positivity, ?_⟩
    rw [hQ_eq ψt]; congr 1; ext u; dsimp only [expDens]; rw [h0, h1]
  have hf_meas (t : Fin 2 → ℝ) (c : ℝ) :
      Measurable (fun u : Fin 2 → ℝ ↦ ENNReal.ofReal (c * Real.exp (t 0 * u 0 + t 1 * u 1))) :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (Real.continuous_exp.measurable.comp
      ((measurable_const.mul (measurable_pi_apply 0)).add
        (measurable_const.mul (measurable_pi_apply 1)))))
  have hae_μ : g =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_integral_exp_sum_mul_eq_zero hg_meas hab ?_ ?_
    · intro t ht
      obtain ⟨ψt, c, hc, hQ_t⟩ := hQ_box t ht
      have hg_ψt : Integrable g (μ.withDensity fun u ↦
          ENNReal.ofReal (c * Real.exp (t 0 * u 0 + t 1 * u 1))) := by
        rw [← hQ_t]; exact hg_int ψt
      have hint_wd := (integrable_withDensity_iff (hf_meas t c)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)).mp hg_ψt
      refine (hint_wd.const_mul c⁻¹).congr (ae_of_all _ fun u ↦ ?_)
      dsimp only; rw [ENNReal.toReal_ofReal (by positivity), Fin.sum_univ_two]
      field_simp [hc.ne']
    · intro t ht
      obtain ⟨ψt, c, hc, hQ_t⟩ := hQ_box t ht
      have hzero_t : ∫ u, g u ∂(μ.withDensity fun u ↦
          ENNReal.ofReal (c * Real.exp (t 0 * u 0 + t 1 * u 1))) = 0 := by
        rw [← hQ_t]; exact hg_zero ψt
      rw [integral_withDensity_eq_integral_toReal_smul (hf_meas t c)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)] at hzero_t
      have hrew : (∫ u, (ENNReal.ofReal (c * Real.exp (t 0 * u 0 + t 1 * u 1))).toReal • g u ∂μ) =
          c * ∫ u, g u * Real.exp (∑ j : Fin 2, t j * u j) ∂μ := by
        rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
        dsimp only; rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul, Fin.sum_univ_two]; ring
      rw [hrew] at hzero_t
      exact (mul_eq_zero.mp hzero_t).resolve_left hc.ne'
  dsimp only; rw [hQ_eq ψ]
  exact hae_μ.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr
    (withDensity_absolutelyContinuous μ _))

/-- **Theorem 3.9 (part i, completeness)**: for `2 ≤ N`, the joint distribution family of
`(θ̂, α̂²)` under `modelLaw h H N θ √s` is complete over `(θ, s) ∈ ℝ × (0, ∞)`. -/
theorem isCompleteFamily_thetaHat_alphaSqHat_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) :
    IsCompleteFamily (fun ψ : ℝ × {s : ℝ // 0 < s} ↦
      (modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)).map (fun z : EuclideanSpace ℝ (Fin N) ↦
        (thetaHat h H N z.ofLp, alphaSqHat h H N z.ofLp))) := by
  have hd : infoScalar h H N ≠ 0 := (infoScalar_pos hh hm hH (le_trans one_le_two hN)).ne'
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let e_stat : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ :=
    { toFun := fun u ↦ (u 0 / infoScalar h H N, (N : ℝ)⁻¹ * (u 1 - u 0 ^ 2 / infoScalar h H N))
      invFun := fun p ↦ ![infoScalar h H N * p.1, (N : ℝ) * p.2 + infoScalar h H N * p.1 ^ 2]
      left_inv := fun u ↦ by
        ext i; fin_cases i; · dsimp; field_simp [hd]
        · dsimp; field_simp [hd, hN0]; ring
      right_inv := fun p ↦ by
        ext; · dsimp; field_simp [hd]
        · dsimp; field_simp [hd, hN0]; ring
      measurable_toFun := Measurable.prodMk ((measurable_pi_apply 0).div_const _)
        (measurable_const.mul ((measurable_pi_apply 1).sub
          (((measurable_pi_apply 0).pow_const 2).div_const _)))
      measurable_invFun := measurable_pi_iff.mpr fun i ↦ by
        fin_cases i
        · change Measurable fun p : ℝ × ℝ ↦ infoScalar h H N * p.1; fun_prop
        · change Measurable fun p : ℝ × ℝ ↦ (N : ℝ) * p.2 + infoScalar h H N * p.1 ^ 2; fun_prop }
  have hcomp := (isCompleteFamily_naturalStat hh hm hH N).map_measurableEquiv e_stat
  have hmap (ψ : ℝ × {s : ℝ // 0 < s}) :
      ((modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)).map (naturalStat h H N)).map e_stat =
        (modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)).map
          (fun z : EuclideanSpace ℝ (Fin N) ↦
            (thetaHat h H N z.ofLp, alphaSqHat h H N z.ofLp)) := by
    rw [Measure.map_map e_stat.measurable (measurable_naturalStat h H N)]
    congr 1; ext z <;> simp [e_stat, naturalStat, thetaHat_def, alphaSqHat_def]
  simpa only [hmap] using hcomp

private noncomputable def whitenEquiv {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) :
    EuclideanSpace ℝ (Fin N) ≃L[ℝ] EuclideanSpace ℝ (Fin N) :=
  ((CFC.sqrt (mmfbmCovMatrix h H N))⁻¹).toEuclideanCLE (by
    have hΓ := posDef_mmfbmCovMatrix hh hm hH N
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv]
    exact inv_ne_zero hΓ.posDef_cfc_sqrt.det_pos.ne')

private lemma whitenEquiv_apply {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) (z : EuclideanSpace ℝ (Fin N)) :
    whitenEquiv hh hm hH N z = whitenMap h H N z := by
  rw [whitenEquiv, Matrix.toEuclideanCLE_apply, whitenMap_def, Matrix.toEuclideanCLM_apply]

private lemma modelLaw_absCont_volume {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    modelLaw h H N θ (Real.sqrt s) ≪ volume := by
  have hsΓ : (s • mmfbmCovMatrix h H N).PosDef := (posDef_mmfbmCovMatrix hh hm hH N).smul hs
  rw [modelLaw_def, Real.sq_sqrt hs.le,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hsΓ]
  exact withDensity_absolutelyContinuous volume _

private lemma volume_absCont_modelLaw_zero_one {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) (N : ℕ) :
    (volume : Measure (EuclideanSpace ℝ (Fin N))) ≪ modelLaw h H N 0 1 := by
  have hΓ := posDef_mmfbmCovMatrix hh hm hH N
  rw [modelLaw_def, zero_smul, one_pow, one_smul,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hΓ]
  refine Measure.AbsolutelyContinuous.mk fun A hA hzero ↦ ?_
  rw [withDensity_apply _ hA, lintegral_eq_zero_iff
    (TauCeti.Probability.measurable_multivariateGaussianPDF _ _)] at hzero
  have hfalse : ∀ᵐ z ∂(volume.restrict A), False := by
    filter_upwards [hzero] with z hz
    exact (TauCeti.Probability.multivariateGaussianPDF_pos hΓ.det_pos 0 z).ne' hz
  simpa using ae_iff.mp hfalse

private lemma measurable_thetaHat_lp (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    Measurable fun z : EuclideanSpace ℝ (Fin N) ↦ thetaHat h H N z.ofLp := by
  simp only [thetaHat_def, dotProduct, Matrix.mulVec]; fun_prop

private lemma measurable_alphaSqHat_lp (h : ℝ) {m : ℕ} (H : Fin m → ℝ) (N : ℕ) :
    Measurable fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqHat h H N z.ofLp := by
  simp only [alphaSqHat_def, dotProduct, Matrix.mulVec]; fun_prop

/-- **Theorem 3.9 (part i, sufficiency)**: for `2 ≤ N`, `(θ̂, α̂²)` is a sufficient
statistic for `modelLaw h H N θ √s`: every estimator `δ` integrable across `(θ, s)` admits a
parameter-free measurable version `g ∘ (θ̂, α̂²)` of `E[δ | σ(θ̂, α̂²)]`. -/
theorem sufficiency_thetaHat_alphaSqHat_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N)
    {δ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hδ : ∀ ψ : ℝ × {s : ℝ // 0 < s}, Integrable δ (modelLaw h H N ψ.1 (Real.sqrt ψ.2.1))) :
    ∃ g : ℝ × ℝ → ℝ, Measurable g ∧
      ∀ ψ : ℝ × {s : ℝ // 0 < s},
        (modelLaw h H N ψ.1 (Real.sqrt ψ.2.1))[δ |
            MeasurableSpace.comap (fun z : EuclideanSpace ℝ (Fin N) ↦
              (thetaHat h H N z.ofLp, alphaSqHat h H N z.ofLp)) inferInstance] =ᵐ[
            modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)]
          g ∘ (fun z : EuclideanSpace ℝ (Fin N) ↦
            (thetaHat h H N z.ofLp, alphaSqHat h H N z.ofLp)) := by
  have hN1 : 1 ≤ N := le_trans one_le_two hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd : 0 < infoScalar h H N := infoScalar_pos hh hm hH hN1
  have ha1 : ‖canonUnitVec h H N‖ = 1 := norm_canonUnitVec hh hm hH hN1
  let V : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := canonLineSubmodule h H N
  have hV_perp : Vᗮ = canonOrthSubmodule h H N := (canonOrthSubmodule_def h H N).symm
  have hfin_perp : 0 < Module.finrank ℝ (Vᗮ) := by
    rw [hV_perp, finrank_canonOrthSubmodule hh hm hH hN1]; omega
  have : Nontrivial (Vᗮ) := Module.nontrivial_of_finrank_pos hfin_perp
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : Vᗮ)
  let e : sphere (0 : Vᗮ) 1 := ⟨‖e₀‖⁻¹ • e₀, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀)])⟩
  let S_stat : EuclideanSpace ℝ (Fin N) → ℝ × ℝ := fun z ↦
    (thetaHat h H N z.ofLp, alphaSqHat h H N z.ofLp)
  have hS_meas : Measurable S_stat :=
    (measurable_thetaHat_lp h H N).prodMk (measurable_alphaSqHat_lp h H N)
  let D : EuclideanSpace ℝ (Fin N) → sphere (0 : Vᗮ) 1 := fun z ↦
    TauCeti.sphereDirection e (Vᗮ.orthogonalProjectionOnto (whitenMap h H N z))
  let W_inv := whitenEquiv hh hm hH N
  let recon : ℝ × ℝ → sphere (0 : Vᗮ) 1 → EuclideanSpace ℝ (Fin N) := fun p d ↦
    W_inv.symm ((p.1 * Real.sqrt (infoScalar h H N)) • canonUnitVec h H N +
      Real.sqrt (max ((N : ℝ) * p.2) 0) • ((d : Vᗮ) : EuclideanSpace ℝ (Fin N)))
  have hV_proj_eq (z : EuclideanSpace ℝ (Fin N)) :
      V.starProjection (whitenMap h H N z) =
        (thetaHat h H N z.ofLp * Real.sqrt (infoScalar h H N)) • canonUnitVec h H N := by
    rw [show V = ℝ ∙ canonUnitVec h H N from canonLineSubmodule_def h H N,
      Submodule.starProjection_unit_singleton ℝ ha1]
    have hth := canon_thetaHat_eq hh hm hH hN1 (z := z) (u := z) (θ := 0) (α := 1) (by simp)
    rw [sub_zero, one_mul] at hth
    congr 1; rw [hth, div_mul_cancel₀ _ (Real.sqrt_pos.mpr hd).ne']
  have hperp_sq (z : EuclideanSpace ℝ (Fin N)) :
      ‖Vᗮ.starProjection (whitenMap h H N z)‖ ^ 2 = (N : ℝ) * alphaSqHat h H N z.ofLp := by
    obtain ⟨ha1', hb⟩ := canon_alphaSqHat_eq hh hm hH hN1 (z := z) (u := z) (θ := 0) (α := 1)
      (by simp)
    rw [one_pow, one_mul] at ha1'
    rw [← Submodule.norm_coe, ← Submodule.starProjection_apply, ← hV_perp] at hb
    rw [← hb, ← ha1']
  have hrecon_eq (z : EuclideanSpace ℝ (Fin N)) : recon (S_stat z) (D z) = z := by
    have hpolar := starProjection_add_norm_smul_sphereDirection V e (whitenMap h H N z)
    have hperp_norm : ‖Vᗮ.starProjection (whitenMap h H N z)‖ =
        Real.sqrt (max ((N : ℝ) * alphaSqHat h H N z.ofLp) 0) := by
      rw [← Real.sqrt_sq (norm_nonneg (Vᗮ.starProjection (whitenMap h H N z))), hperp_sq z,
        max_eq_left (mul_nonneg (Nat.cast_nonneg N) (alphaSqHat_nonneg hh hm hH hN1 z.ofLp))]
    dsimp only [recon, S_stat, D]
    rw [← hV_proj_eq z, ← hperp_norm, ← hpolar, ← whitenEquiv_apply hh hm hH N z,
      W_inv.symm_apply_apply]
  have hP0_int : Integrable δ (modelLaw h H N 0 1) := by simpa using hδ (0, ⟨1, one_pos⟩)
  let δ' : EuclideanSpace ℝ (Fin N) → ℝ := hP0_int.aestronglyMeasurable.mk δ
  have hδ'_sm : StronglyMeasurable δ' := hP0_int.aestronglyMeasurable.stronglyMeasurable_mk
  have hδ'_eq (ψ : ℝ × {s : ℝ // 0 < s}) :
      δ =ᵐ[modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)] δ' :=
    hP0_int.aestronglyMeasurable.ae_eq_mk.filter_mono (Measure.ae_le_iff_absolutelyContinuous.mpr
      ((modelLaw_absCont_volume hh hm hH N ψ.1 ψ.2.2).trans
        (volume_absCont_modelLaw_zero_one hh hm hH N)))
  let g : ℝ × ℝ → ℝ := fun p ↦ ∫ d, δ' (recon p d) ∂(uniformSphereMeasure (Vᗮ))
  have hrecon_cont : Continuous (Function.uncurry recon) :=
    W_inv.symm.continuous.comp
      ((((continuous_fst.comp continuous_fst).mul continuous_const).smul continuous_const).add
      ((Real.continuous_sqrt.comp ((continuous_const.mul
        (continuous_snd.comp continuous_fst)).max continuous_const)).smul
        (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
  have hg_sm : StronglyMeasurable g :=
    (hδ'_sm.comp_measurable hrecon_cont.measurable).integral_prod_right'
  refine ⟨g, hg_sm.measurable, fun ψ ↦ ?_⟩
  let Pψ := modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)
  let _ : IsProbabilityMeasure Pψ := by dsimp [Pψ]; rw [modelLaw_def]; infer_instance
  have hU := hasLaw_whitenMap_stdGaussian_modelLaw hh hm hH N ψ.1 (Real.sqrt_pos.mpr ψ.2.2).ne'
  let μ₀ : EuclideanSpace ℝ (Fin N) := (ψ.1 * Real.sqrt (infoScalar h H N)) • canonUnitVec h H N
  have hμ₀ : μ₀ ∈ V := by
    change μ₀ ∈ canonLineSubmodule h H N; rw [canonLineSubmodule_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))
  have hY_eq (z : EuclideanSpace ℝ (Fin N)) :
      μ₀ + Real.sqrt ψ.2.1 • ((Real.sqrt ψ.2.1)⁻¹ • whitenMap h H N (z - ψ.1 • obsTimeLp h N)) =
        whitenMap h H N z := by
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr ψ.2.2).ne', one_smul, map_sub, map_smul,
      show whitenMap h H N (obsTimeLp h N) = Real.sqrt (infoScalar h H N) • canonUnitVec h H N by
        rw [canonUnitVec_def, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hd).ne', one_smul]]
    dsimp only [μ₀]; module
  have hind_WD := hU.indepFun_starProjection_norm_sphereDirection_linearModel V e hμ₀
    (Real.sqrt_pos.mpr ψ.2.2)
  have hD_law := hU.sphereDirection_orthogonalProjectionOnto_linearModel V e hμ₀
    (Real.sqrt_pos.mpr ψ.2.2)
  simp_rw [hY_eq] at hind_WD hD_law
  let φW : EuclideanSpace ℝ (Fin N) × ℝ → ℝ × ℝ := fun p ↦
    (⟪canonUnitVec h H N, p.1⟫ / Real.sqrt (infoScalar h H N), p.2 ^ 2 / N)
  have hφW_eq (z : EuclideanSpace ℝ (Fin N)) :
      φW (V.starProjection (whitenMap h H N z), ‖Vᗮ.starProjection (whitenMap h H N z)‖) =
        S_stat z := by
    dsimp only [φW, S_stat]; ext
    · rw [hV_proj_eq z, real_inner_smul_right, real_inner_self_eq_norm_sq, ha1, one_pow, mul_one,
        mul_div_cancel_right₀ _ (Real.sqrt_pos.mpr hd).ne']
    · dsimp only; rw [hperp_sq z]; field_simp [hN0]
  have hind_SD : IndepFun S_stat D Pψ := by
    have hφW_meas : Measurable φW :=
      (((Continuous.inner (continuous_const : Continuous fun _ :
          EuclideanSpace ℝ (Fin N) × ℝ ↦ canonUnitVec h H N) continuous_fst).div_const _).prodMk
        ((continuous_snd.pow 2).div_const _)).measurable
    have hc := hind_WD.comp hφW_meas measurable_id
    rwa [show φW ∘ (fun z ↦ (V.starProjection (whitenMap h H N z),
        ‖Vᗮ.starProjection (whitenMap h H N z)‖)) = S_stat from funext hφW_eq] at hc
  have hjoint := (indepFun_iff_hasLaw_prodMk_prod ⟨hS_meas.aemeasurable, rfl⟩ hD_law).mp hind_SD
  change HasLaw (fun z ↦ (S_stat z, D z))
    ((Pψ.map S_stat).prod (uniformSphereMeasure (Vᗮ))) Pψ at hjoint
  have hprod_int : Integrable (fun q : (ℝ × ℝ) × sphere (0 : Vᗮ) 1 ↦ δ' (recon q.1 q.2))
      ((Pψ.map S_stat).prod (uniformSphereMeasure (Vᗮ))) := by
    have hmap : Integrable (δ' ∘ Function.uncurry recon) (Pψ.map fun z ↦ (S_stat z, D z)) := by
      refine (integrable_map_measure
        (hδ'_sm.comp_measurable hrecon_cont.measurable).aestronglyMeasurable
        hjoint.aemeasurable).mpr ?_
      simpa [Function.comp_def, hrecon_eq] using (hδ ψ).congr (hδ'_eq ψ)
    rwa [hjoint.map_eq] at hmap
  have hg_comp_int : Integrable (g ∘ S_stat) Pψ :=
    (integrable_map_measure hg_sm.aestronglyMeasurable hS_meas.aemeasurable).mp
      hprod_int.integral_prod_left
  refine (ae_eq_condExp_of_forall_setIntegral_eq hS_meas.comap_le (hδ ψ)
    (fun _ _ _ ↦ hg_comp_int.integrableOn) ?_
    (hg_sm.comp_measurable (comap_measurable S_stat)).aestronglyMeasurable).symm
  intro B hB _
  obtain ⟨A, hA, rfl⟩ := hB
  rw [← setIntegral_congr_ae (hS_meas hA) ((hδ'_eq ψ).mono fun z hz _ ↦ hz.symm)]
  change ∫ z in S_stat ⁻¹' A, g (S_stat z) ∂Pψ = ∫ z in S_stat ⁻¹' A, δ' z ∂Pψ
  rw [← setIntegral_map hA hg_sm.aestronglyMeasurable hS_meas.aemeasurable]
  have hpre : S_stat ⁻¹' A = (fun z ↦ (S_stat z, D z)) ⁻¹' (A ×ˢ Set.univ) := by ext z; simp
  have hconv : ∫ z in S_stat ⁻¹' A, δ' z ∂Pψ =
      ∫ z in (fun z ↦ (S_stat z, D z)) ⁻¹' (A ×ˢ Set.univ),
        (δ' ∘ Function.uncurry recon) (S_stat z, D z) ∂Pψ := by
    rw [hpre]; simp_rw [Function.comp_apply, Function.uncurry_apply_pair, hrecon_eq]
  rw [hconv, ← setIntegral_map (hA.prod MeasurableSet.univ)
    (hδ'_sm.comp_measurable hrecon_cont.measurable).aestronglyMeasurable hjoint.aemeasurable,
    hjoint.map_eq]
  have hres : ((Pψ.map S_stat).prod (uniformSphereMeasure (Vᗮ))).restrict (A ×ˢ Set.univ) =
      ((Pψ.map S_stat).restrict A).prod (uniformSphereMeasure (Vᗮ)) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  symm
  change ∫ q, δ' (recon q.1 q.2)
      ∂(((Pψ.map S_stat).prod (uniformSphereMeasure (Vᗮ))).restrict (A ×ˢ Set.univ)) = _
  rw [hres, MeasureTheory.integral_prod _
    (hprod_int.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl))]

end CompletenessAndSufficiency

section UMVUE

private lemma memLp_thetaHat_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 1 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    MemLp (fun z : EuclideanSpace ℝ (Fin N) ↦ thetaHat h H N z.ofLp) 2 (modelLaw h H N θ α) := by
  have hlaw := hasLaw_thetaHat_modelLaw hh hm hH hN θ hα
  refine (memLp_map_measure_iff measurable_id.aestronglyMeasurable hlaw.aemeasurable).mp ?_
  rw [hlaw.map_eq]; exact memLp_id_gaussianReal 2

private lemma memLp_alphaSqTilde_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    MemLp (fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqTilde h H N z.ofLp) 2
      (modelLaw h H N θ α) := by
  have hk : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlaw := hasLaw_alphaSqHat_scaled_modelLaw hh hm hH (le_trans one_le_two hN) θ hα
  have hchi : MemLp (id : ℝ → ℝ) 2 (chiSquaredMeasure ((N : ℝ) - 1)) := by
    refine (memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable).mpr ?_
    refine ((integrable_rpow_chiSquaredMeasure_iff hk 2).mpr (by linarith)).congr ?_
    filter_upwards [ae_nonneg_chiSquaredMeasure ((N : ℝ) - 1)] with x hx; simp
  have hmem_scaled : MemLp (fun z : EuclideanSpace ℝ (Fin N) ↦
      (N : ℝ) * alphaSqHat h H N z.ofLp / α ^ 2) 2 (modelLaw h H N θ α) := by
    refine (memLp_map_measure_iff measurable_id.aestronglyMeasurable hlaw.aemeasurable).mp ?_
    rwa [hlaw.map_eq]
  refine MemLp.ae_eq (ae_of_all _ fun z ↦ ?_) (hmem_scaled.const_mul (α ^ 2 / ((N : ℝ) - 1)))
  dsimp only; rw [alphaSqTilde_def]; field_simp [hN0, hα.ne']

private lemma memLp_alphaHat_div_biasFactor_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N) (θ : ℝ)
    {α : ℝ} (hα : 0 < α) :
    MemLp (fun z : EuclideanSpace ℝ (Fin N) ↦
      Real.sqrt (alphaSqHat h H N z.ofLp) / biasFactor N) 2 (modelLaw h H N θ α) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hNk : (N : ℝ) - 1 ≠ 0 := by have : (2 : ℝ) ≤ N := Nat.ofNat_le_cast.mpr hN; linarith
  let _ : IsProbabilityMeasure (modelLaw h H N θ α) := by rw [modelLaw_def]; infer_instance
  have hmem_sq : MemLp (fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqHat h H N z.ofLp) 2
      (modelLaw h H N θ α) := by
    refine MemLp.ae_eq (ae_of_all _ fun z ↦ ?_)
      ((memLp_alphaSqTilde_modelLaw hh hm hH hN θ hα).const_mul (((N : ℝ) - 1) / N))
    dsimp only; rw [alphaSqTilde_def]; field_simp [hN0, hNk]
  refine (memLp_two_iff_integrable_sq
    ((measurable_alphaSqHat_lp h H N).sqrt.div_const _).aestronglyMeasurable).mpr ?_
  refine ((hmem_sq.integrable one_le_two).div_const (biasFactor N ^ 2)).congr
    (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [div_pow, Real.sq_sqrt (alphaSqHat_nonneg hh hm hH (le_trans one_le_two hN) z.ofLp)]

private lemma umvue_of_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N)
    {γ : ℝ × {s : ℝ // 0 < s} → ℝ} {g₀ : ℝ × ℝ → ℝ} (hg₀ : Measurable g₀)
    (hmem₀ : ∀ ψ : ℝ × {s : ℝ // 0 < s}, MemLp (fun z : EuclideanSpace ℝ (Fin N) ↦
      g₀ (thetaHat h H N z.ofLp, alphaSqHat h H N z.ofLp)) 2
      (modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)))
    (hunb₀ : ∀ ψ : ℝ × {s : ℝ // 0 < s}, ∫ z : EuclideanSpace ℝ (Fin N),
      g₀ (thetaHat h H N z.ofLp, alphaSqHat h H N z.ofLp)
      ∂(modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)) = γ ψ)
    {δ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hmem : ∀ ψ : ℝ × {s : ℝ // 0 < s}, MemLp δ 2 (modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)))
    (hunb : ∀ ψ : ℝ × {s : ℝ // 0 < s},
      ∫ z : EuclideanSpace ℝ (Fin N), δ z ∂(modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)) = γ ψ)
    (ψ : ℝ × {s : ℝ // 0 < s}) :
    Var[fun z : EuclideanSpace ℝ (Fin N) ↦ g₀ (thetaHat h H N z.ofLp, alphaSqHat h H N z.ofLp);
        modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)] ≤
      Var[δ; modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)] ∧
    (Var[fun z : EuclideanSpace ℝ (Fin N) ↦ g₀ (thetaHat h H N z.ofLp, alphaSqHat h H N z.ofLp);
        modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)] =
      Var[δ; modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)] ↔
      δ =ᵐ[modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)]
        fun z ↦ g₀ (thetaHat h H N z.ofLp, alphaSqHat h H N z.ofLp)) := by
  let P : ℝ × {s : ℝ // 0 < s} → Measure (EuclideanSpace ℝ (Fin N)) :=
    fun η ↦ modelLaw h H N η.1 (Real.sqrt η.2.1)
  let _ : ∀ η, IsProbabilityMeasure (P η) := fun η ↦ by
    dsimp [P]; rw [modelLaw_def]; infer_instance
  let S_stat : EuclideanSpace ℝ (Fin N) → ℝ × ℝ := fun z ↦
    (thetaHat h H N z.ofLp, alphaSqHat h H N z.ofLp)
  have hS_meas : Measurable S_stat :=
    (measurable_thetaHat_lp h H N).prodMk (measurable_alphaSqHat_lp h H N)
  obtain ⟨_, hle, heq⟩ := lehmann_scheffe_umvue (P := P) hS_meas
    (isCompleteFamily_thetaHat_alphaSqHat_modelLaw hh hm hH hN) hg₀ hmem₀ hunb₀ hmem hunb
    (sufficiency_thetaHat_alphaSqHat_modelLaw hh hm hH hN
      (fun η ↦ (hmem η).integrable one_le_two))
  have hvar0 : Var[g₀ ∘ S_stat; P ψ] = ∫ z, (g₀ (S_stat z) - γ ψ) ^ 2 ∂(P ψ) := by
    have hm0 : AEStronglyMeasurable (g₀ ∘ S_stat) (P ψ) := (hmem₀ ψ).aestronglyMeasurable
    rw [variance_eq_integral hm0.aemeasurable]
    dsimp only [P, S_stat, Function.comp_apply]; rw [hunb₀ ψ]
  have hvarδ : Var[δ; P ψ] = ∫ z, (δ z - γ ψ) ^ 2 ∂(P ψ) := by
    rw [variance_eq_integral (hmem ψ).aestronglyMeasurable.aemeasurable]
    dsimp only [P]; rw [hunb ψ]
  change Var[g₀ ∘ S_stat; P ψ] ≤ Var[δ; P ψ] ∧ (Var[g₀ ∘ S_stat; P ψ] = Var[δ; P ψ] ↔ _)
  rw [hvar0, hvarδ]; exact ⟨hle ψ, heq ψ⟩

/-- **Theorem 3.9 (part ii)**: for `2 ≤ N`, `θ̂` is the unique UMVUE of `θ` on
`modelLaw`. -/
theorem thetaHat_umvue_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N)
    {δ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hmem : ∀ ψ : ℝ × {s : ℝ // 0 < s}, MemLp δ 2 (modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)))
    (hunb : ∀ ψ : ℝ × {s : ℝ // 0 < s},
      ∫ z : EuclideanSpace ℝ (Fin N), δ z ∂(modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)) = ψ.1)
    (ψ : ℝ × {s : ℝ // 0 < s}) :
    Var[fun z : EuclideanSpace ℝ (Fin N) ↦ thetaHat h H N z.ofLp;
        modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)] ≤
      Var[δ; modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)] ∧
    (Var[fun z : EuclideanSpace ℝ (Fin N) ↦ thetaHat h H N z.ofLp;
        modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)] =
      Var[δ; modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)] ↔
      δ =ᵐ[modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)]
        fun z : EuclideanSpace ℝ (Fin N) ↦ thetaHat h H N z.ofLp) :=
  umvue_of_modelLaw hh hm hH hN measurable_fst
    (fun η ↦ memLp_thetaHat_modelLaw hh hm hH (by omega) η.1 (Real.sqrt_pos.mpr η.2.2))
    (fun η ↦ integral_thetaHat_modelLaw hh hm hH (by omega) η.1 (Real.sqrt_pos.mpr η.2.2))
    hmem hunb ψ

/-- **Theorem 3.9 (part iii, `α̃²`)**: for `2 ≤ N`, `α̃² = (N / (N - 1)) α̂²` is the unique
UMVUE of `s = α²` over `(θ, s) ∈ ℝ × (0, ∞)` on `modelLaw`. -/
theorem alphaSqTilde_umvue_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N)
    {δ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hmem : ∀ ψ : ℝ × {s : ℝ // 0 < s}, MemLp δ 2 (modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)))
    (hunb : ∀ ψ : ℝ × {s : ℝ // 0 < s},
      ∫ z : EuclideanSpace ℝ (Fin N), δ z ∂(modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)) = ψ.2.1)
    (ψ : ℝ × {s : ℝ // 0 < s}) :
    Var[fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqTilde h H N z.ofLp;
        modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)] ≤
      Var[δ; modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)] ∧
    (Var[fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqTilde h H N z.ofLp;
        modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)] =
      Var[δ; modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)] ↔
      δ =ᵐ[modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)]
        fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqTilde h H N z.ofLp) := by
  let g₀ : ℝ × ℝ → ℝ := fun p ↦ ((N : ℝ) / ((N : ℝ) - 1)) * p.2
  have hcomp : (fun z : EuclideanSpace ℝ (Fin N) ↦
      g₀ (thetaHat h H N z.ofLp, alphaSqHat h H N z.ofLp)) =
      fun z ↦ alphaSqTilde h H N z.ofLp := funext fun z ↦ (alphaSqTilde_def h H N z.ofLp).symm
  have hres := umvue_of_modelLaw hh hm hH hN (γ := fun η : ℝ × {s : ℝ // 0 < s} ↦ η.2.1)
    (g₀ := g₀) (measurable_const.mul measurable_snd)
    (fun η ↦ hcomp ▸ memLp_alphaSqTilde_modelLaw hh hm hH hN η.1 (Real.sqrt_pos.mpr η.2.2))
    (fun η ↦ by rw [hcomp, integral_alphaSqTilde_modelLaw hh hm hH hN η.1
      (Real.sqrt_pos.mpr η.2.2), Real.sq_sqrt η.2.2.le]) hmem hunb ψ
  simpa only [hcomp] using hres

/-- **Theorem 3.9 (part iii, `(θ, α)` parameterization)**: for `2 ≤ N`, `α̃²` is the unique
UMVUE of `α²` across `(θ, α) ∈ ℝ × (0, ∞)` on `modelLaw`. -/
theorem alphaSqTilde_umvue_of_pos_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N)
    {δ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hmem : ∀ (θ : ℝ) {α : ℝ}, 0 < α → MemLp δ 2 (modelLaw h H N θ α))
    (hunb : ∀ (θ : ℝ) {α : ℝ}, 0 < α →
      ∫ z : EuclideanSpace ℝ (Fin N), δ z ∂(modelLaw h H N θ α) = α ^ 2)
    (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    Var[fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqTilde h H N z.ofLp; modelLaw h H N θ α] ≤
      Var[δ; modelLaw h H N θ α] ∧
    (Var[fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqTilde h H N z.ofLp; modelLaw h H N θ α] =
      Var[δ; modelLaw h H N θ α] ↔
      δ =ᵐ[modelLaw h H N θ α] fun z : EuclideanSpace ℝ (Fin N) ↦ alphaSqTilde h H N z.ofLp) := by
  have hres := alphaSqTilde_umvue_modelLaw hh hm hH hN
    (fun η ↦ hmem η.1 (Real.sqrt_pos.mpr η.2.2))
    (fun η ↦ (hunb η.1 (Real.sqrt_pos.mpr η.2.2)).trans (Real.sq_sqrt η.2.2.le))
    (θ, ⟨α ^ 2, sq_pos_of_pos hα⟩)
  simpa [Real.sqrt_sq hα.le] using hres

/-- **Theorem 3.9 (part iii, `α̂ / b_N`)**: for `2 ≤ N`, `α̂ / b_N` is the unique UMVUE of
`α = √s` on `modelLaw`. -/
theorem alphaHat_div_biasFactor_umvue_modelLaw {h : ℝ} (hh : 0 < h) {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {N : ℕ} (hN : 2 ≤ N)
    {δ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hmem : ∀ ψ : ℝ × {s : ℝ // 0 < s}, MemLp δ 2 (modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)))
    (hunb : ∀ ψ : ℝ × {s : ℝ // 0 < s},
      ∫ z : EuclideanSpace ℝ (Fin N), δ z ∂(modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)) =
        Real.sqrt ψ.2.1)
    (ψ : ℝ × {s : ℝ // 0 < s}) :
    Var[fun z : EuclideanSpace ℝ (Fin N) ↦ Real.sqrt (alphaSqHat h H N z.ofLp) / biasFactor N;
        modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)] ≤
      Var[δ; modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)] ∧
    (Var[fun z : EuclideanSpace ℝ (Fin N) ↦ Real.sqrt (alphaSqHat h H N z.ofLp) / biasFactor N;
        modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)] =
      Var[δ; modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)] ↔
      δ =ᵐ[modelLaw h H N ψ.1 (Real.sqrt ψ.2.1)]
        fun z : EuclideanSpace ℝ (Fin N) ↦ Real.sqrt (alphaSqHat h H N z.ofLp) / biasFactor N) :=
  umvue_of_modelLaw hh hm hH hN (γ := fun η : ℝ × {s : ℝ // 0 < s} ↦ Real.sqrt η.2.1)
    ((Real.continuous_sqrt.measurable.comp measurable_snd).div_const _)
    (fun η ↦ memLp_alphaHat_div_biasFactor_modelLaw hh hm hH hN η.1 (Real.sqrt_pos.mpr η.2.2))
    (fun η ↦ integral_alphaHat_div_biasFactor_modelLaw hh hm hH hN η.1
      (Real.sqrt_pos.mpr η.2.2)) hmem hunb ψ

private lemma umvue_process_transfer {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 2 ≤ N)
    {γ : ℝ × {s : ℝ // 0 < s} → ℝ} {g₀ : ℝ × ℝ → ℝ} (hg₀ : Measurable g₀)
    {est δ : (Fin N → ℝ) → ℝ} (hest : Measurable est) (hδ : Measurable δ)
    (hest_eq : ∀ z : Fin N → ℝ, est z = g₀ (thetaHat h H N z, alphaSqHat h H N z))
    (hmem₀ : ∀ η : ℝ × {s : ℝ // 0 < s}, MemLp (fun z : EuclideanSpace ℝ (Fin N) ↦ est z.ofLp) 2
      (modelLaw h H N η.1 (Real.sqrt η.2.1)))
    (hunb₀ : ∀ η : ℝ × {s : ℝ // 0 < s},
      ∫ z : EuclideanSpace ℝ (Fin N), est z.ofLp ∂(modelLaw h H N η.1 (Real.sqrt η.2.1)) = γ η)
    (hmem : ∀ (θ : ℝ) {α : ℝ}, 0 < α →
      MemLp (fun ω ↦ δ (gridSample h N (driftedMmfbmProcess θ α B) ω)) 2 P)
    (hunb : ∀ η : ℝ × {s : ℝ // 0 < s},
      ∫ ω, δ (gridSample h N (driftedMmfbmProcess η.1 (Real.sqrt η.2.1) B) ω) ∂P = γ η)
    (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    Var[fun ω ↦ est (gridSample h N (driftedMmfbmProcess θ α B) ω); P] ≤
      Var[fun ω ↦ δ (gridSample h N (driftedMmfbmProcess θ α B) ω); P] ∧
    (Var[fun ω ↦ est (gridSample h N (driftedMmfbmProcess θ α B) ω); P] =
      Var[fun ω ↦ δ (gridSample h N (driftedMmfbmProcess θ α B) ω); P] ↔
      (fun ω ↦ δ (gridSample h N (driftedMmfbmProcess θ α B) ω)) =ᵐ[P]
        fun ω ↦ est (gridSample h N (driftedMmfbmProcess θ α B) ω)) := by
  have hofLp : Measurable (fun z : EuclideanSpace ℝ (Fin N) ↦ z.ofLp) :=
    continuous_pi (fun i ↦ PiLp.continuous_apply 2 (fun _ : Fin N ↦ ℝ) i) |>.measurable
  have hest_lp : Measurable (fun z : EuclideanSpace ℝ (Fin N) ↦ est z.ofLp) := hest.comp hofLp
  have hδ_lp : Measurable (fun z : EuclideanSpace ℝ (Fin N) ↦ δ z.ofLp) := hδ.comp hofLp
  have hcomp : (fun z : EuclideanSpace ℝ (Fin N) ↦
      g₀ (thetaHat h H N z.ofLp, alphaSqHat h H N z.ofLp)) =
      fun z ↦ est z.ofLp := funext fun z ↦ (hest_eq z.ofLp).symm
  have hmem_m (η : ℝ × {s : ℝ // 0 < s}) :
      MemLp (fun z : EuclideanSpace ℝ (Fin N) ↦ δ z.ofLp) 2
        (modelLaw h H N η.1 (Real.sqrt η.2.1)) := by
    have hZ := hasLaw_gridSampleLp_modelLaw hm hH hB hh.le N η.1 (Real.sqrt η.2.1)
    rw [← hZ.map_eq, memLp_map_measure_iff hδ_lp.aestronglyMeasurable hZ.aemeasurable]
    simpa [Function.comp_def, gridSampleLp_def] using hmem η.1 (Real.sqrt_pos.mpr η.2.2)
  have hint_m (η : ℝ × {s : ℝ // 0 < s}) :
      ∫ z : EuclideanSpace ℝ (Fin N), δ z.ofLp ∂(modelLaw h H N η.1 (Real.sqrt η.2.1)) = γ η := by
    have hZ := hasLaw_gridSampleLp_modelLaw hm hH hB hh.le N η.1 (Real.sqrt η.2.1)
    rw [← hunb η, ← hZ.integral_comp hδ_lp.aestronglyMeasurable]; simp [gridSampleLp_def]
  let ψ : ℝ × {s : ℝ // 0 < s} := (θ, ⟨α ^ 2, sq_pos_of_pos hα⟩)
  obtain ⟨hle, heq⟩ := umvue_of_modelLaw hh hm hH hN hg₀ (fun η ↦ hcomp ▸ hmem₀ η)
    (fun η ↦ by rw [hcomp]; exact hunb₀ η) hmem_m hint_m ψ
  simp only [hcomp, ψ, Real.sqrt_sq hα.le] at hle heq
  have hZ := hasLaw_gridSampleLp_modelLaw hm hH hB hh.le N θ α
  have hv_map (f : (Fin N → ℝ) → ℝ)
      (hf : Measurable (fun z : EuclideanSpace ℝ (Fin N) ↦ f z.ofLp)) :
      Var[fun z : EuclideanSpace ℝ (Fin N) ↦ f z.ofLp; modelLaw h H N θ α] =
        Var[fun ω ↦ f (gridSample h N (driftedMmfbmProcess θ α B) ω); P] := by
    rw [← hZ.map_eq, variance_map hf.aemeasurable hZ.aemeasurable]
    simp [Function.comp_def, gridSampleLp_def]
  have hae_iff : ((fun z : EuclideanSpace ℝ (Fin N) ↦ δ z.ofLp) =ᵐ[modelLaw h H N θ α]
        fun z ↦ est z.ofLp) ↔
      ((fun ω ↦ δ (gridSample h N (driftedMmfbmProcess θ α B) ω)) =ᵐ[P]
        fun ω ↦ est (gridSample h N (driftedMmfbmProcess θ α B) ω)) := by
    have hmap := ae_map_iff hZ.aemeasurable (measurableSet_eq_fun hδ_lp hest_lp)
    rw [hZ.map_eq] at hmap; simpa [Filter.EventuallyEq, gridSampleLp_def] using hmap
  rw [hv_map est hest_lp, hv_map δ hδ_lp] at hle heq; rw [hae_iff] at heq; exact ⟨hle, heq⟩

/-- **Theorem 3.9 (part ii, process form)**: `θ̂(Z)` is the unique UMVUE of `θ` on `(Ω, P)`
among measurable square-integrable unbiased estimators `δ(Z)`. -/
theorem thetaHat_umvue {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 2 ≤ N)
    {δ : (Fin N → ℝ) → ℝ} (hδ_meas : Measurable δ)
    (hmem : ∀ (θ : ℝ) {α : ℝ}, 0 < α →
      MemLp (fun ω ↦ δ (gridSample h N (driftedMmfbmProcess θ α B) ω)) 2 P)
    (hunb : ∀ (θ : ℝ) {α : ℝ}, 0 < α →
      ∫ ω, δ (gridSample h N (driftedMmfbmProcess θ α B) ω) ∂P = θ)
    (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    Var[fun ω ↦ thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω); P] ≤
      Var[fun ω ↦ δ (gridSample h N (driftedMmfbmProcess θ α B) ω); P] ∧
    (Var[fun ω ↦ thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω); P] =
      Var[fun ω ↦ δ (gridSample h N (driftedMmfbmProcess θ α B) ω); P] ↔
      (fun ω ↦ δ (gridSample h N (driftedMmfbmProcess θ α B) ω)) =ᵐ[P]
        fun ω ↦ thetaHat h H N (gridSample h N (driftedMmfbmProcess θ α B) ω)) :=
  umvue_process_transfer hm hH hB hh hN measurable_fst
    (by simp only [thetaHat_def, dotProduct, Matrix.mulVec]; fun_prop) hδ_meas (fun _ ↦ rfl)
    (fun η ↦ memLp_thetaHat_modelLaw hh hm hH (by omega) η.1 (Real.sqrt_pos.mpr η.2.2))
    (fun η ↦ integral_thetaHat_modelLaw hh hm hH (by omega) η.1 (Real.sqrt_pos.mpr η.2.2))
    hmem (fun η ↦ hunb η.1 (Real.sqrt_pos.mpr η.2.2)) θ hα

/-- **Theorem 3.9 (part iii, process form for `α̃²`)**: `α̃²(Z)` is the unique UMVUE of `α²`
on `(Ω, P)` among measurable square-integrable unbiased estimators `δ(Z)`. -/
theorem alphaSqTilde_umvue {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 2 ≤ N)
    {δ : (Fin N → ℝ) → ℝ} (hδ_meas : Measurable δ)
    (hmem : ∀ (θ : ℝ) {α : ℝ}, 0 < α →
      MemLp (fun ω ↦ δ (gridSample h N (driftedMmfbmProcess θ α B) ω)) 2 P)
    (hunb : ∀ (θ : ℝ) {α : ℝ}, 0 < α →
      ∫ ω, δ (gridSample h N (driftedMmfbmProcess θ α B) ω) ∂P = α ^ 2)
    (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    Var[fun ω ↦ alphaSqTilde h H N (gridSample h N (driftedMmfbmProcess θ α B) ω); P] ≤
      Var[fun ω ↦ δ (gridSample h N (driftedMmfbmProcess θ α B) ω); P] ∧
    (Var[fun ω ↦ alphaSqTilde h H N (gridSample h N (driftedMmfbmProcess θ α B) ω); P] =
      Var[fun ω ↦ δ (gridSample h N (driftedMmfbmProcess θ α B) ω); P] ↔
      (fun ω ↦ δ (gridSample h N (driftedMmfbmProcess θ α B) ω)) =ᵐ[P]
        fun ω ↦ alphaSqTilde h H N (gridSample h N (driftedMmfbmProcess θ α B) ω)) :=
  umvue_process_transfer hm hH hB hh hN (measurable_const.mul measurable_snd)
    ((by simp_rw [alphaSqTilde_def, alphaSqHat_def, dotProduct, Matrix.mulVec]; fun_prop :
      Measurable fun z : Fin N → ℝ ↦ alphaSqTilde h H N z))
    hδ_meas (fun z ↦ alphaSqTilde_def h H N z)
    (fun η ↦ memLp_alphaSqTilde_modelLaw hh hm hH hN η.1 (Real.sqrt_pos.mpr η.2.2))
    (fun η ↦ by rw [integral_alphaSqTilde_modelLaw hh hm hH hN η.1
      (Real.sqrt_pos.mpr η.2.2), Real.sq_sqrt η.2.2.le])
    hmem (fun η ↦ (hunb η.1 (Real.sqrt_pos.mpr η.2.2)).trans (Real.sq_sqrt η.2.2.le)) θ hα

/-- **Theorem 3.9 (part iii, process form for `α̂ / b_N`)**: `α̂(Z) / b_N` is the unique
UMVUE of `α` on `(Ω, P)` among measurable square-integrable unbiased estimators `δ(Z)`. -/
theorem alphaHat_div_biasFactor_umvue {Ω : Type*} [MeasurableSpace Ω] {m : ℕ} (hm : 0 < m)
    {H : Fin m → ℝ} (hH : IsValidHurstVector H) {B : Fin m → ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsMultiMixedFbmFamily H B P) {h : ℝ} (hh : 0 < h) {N : ℕ} (hN : 2 ≤ N)
    {δ : (Fin N → ℝ) → ℝ} (hδ_meas : Measurable δ)
    (hmem : ∀ (θ : ℝ) {α : ℝ}, 0 < α →
      MemLp (fun ω ↦ δ (gridSample h N (driftedMmfbmProcess θ α B) ω)) 2 P)
    (hunb : ∀ (θ : ℝ) {α : ℝ}, 0 < α →
      ∫ ω, δ (gridSample h N (driftedMmfbmProcess θ α B) ω) ∂P = α)
    (θ : ℝ) {α : ℝ} (hα : 0 < α) :
    Var[fun ω ↦ Real.sqrt (alphaSqHat h H N
        (gridSample h N (driftedMmfbmProcess θ α B) ω)) / biasFactor N; P] ≤
      Var[fun ω ↦ δ (gridSample h N (driftedMmfbmProcess θ α B) ω); P] ∧
    (Var[fun ω ↦ Real.sqrt (alphaSqHat h H N
        (gridSample h N (driftedMmfbmProcess θ α B) ω)) / biasFactor N; P] =
      Var[fun ω ↦ δ (gridSample h N (driftedMmfbmProcess θ α B) ω); P] ↔
      (fun ω ↦ δ (gridSample h N (driftedMmfbmProcess θ α B) ω)) =ᵐ[P]
        fun ω ↦ Real.sqrt (alphaSqHat h H N
          (gridSample h N (driftedMmfbmProcess θ α B) ω)) / biasFactor N) :=
  umvue_process_transfer hm hH hB hh hN
    ((Real.continuous_sqrt.measurable.comp measurable_snd).div_const _)
    ((by simp only [alphaSqHat_def, dotProduct, Matrix.mulVec]; fun_prop :
      Measurable fun z : Fin N → ℝ ↦ alphaSqHat h H N z).sqrt.div_const _)
    hδ_meas (fun _ ↦ rfl)
    (fun η ↦ memLp_alphaHat_div_biasFactor_modelLaw hh hm hH hN η.1 (Real.sqrt_pos.mpr η.2.2))
    (fun η ↦ integral_alphaHat_div_biasFactor_modelLaw hh hm hH hN η.1
      (Real.sqrt_pos.mpr η.2.2))
    hmem (fun η ↦ hunb η.1 (Real.sqrt_pos.mpr η.2.2)) θ hα

end UMVUE

end Papers.arxiv_2609_16976
