module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yue Wu, "Diagnostic Certificates of Data
   Quality and Regression Identifiability for Koopman Identification", arXiv:2605.09545,
   https://arxiv.org/abs/2605.09545. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBernstein.Intrinsic
public import Papers.arxiv_2605_09545.PopulationStandardization

import Mathlib.Probability.Independence.Integration

/-!
# Sampling Concentration and Empirical Isotropy Sample Complexity

This module formalizes the finite-sample matrix concentration bounds and sample-complexity
guarantees connecting population second-moment spectra to the empirical regression isotropy
certificate from Section 5.2 (lines 335–355) of `main.tex` (`arXiv:2605.09545`), under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_09545.vecMulVec_self_le_smul_one`,
  `Papers.arxiv_2605_09545.l2_opNorm_vecMulVec_self_le`,
  `Papers.arxiv_2605_09545.l2_opNorm_vecMulVec_sub_posSemidef_le`
* `Papers.arxiv_2605_09545.sum_integral_empGram_summand_sq_le`,
  `Papers.arxiv_2605_09545.matrixBernstein_empGram_deviation_prob_le`,
  `Papers.arxiv_2605_09545.matrixBernstein_sampleComplexity`
* `Papers.arxiv_2605_09545.matrixChernoff_empGram_lower_prob_le`,
  `Papers.arxiv_2605_09545.matrixChernoff_sampleComplexity`

## Source correspondence

* `main.tex`, Section 5.2 (lines 335–355):
  - Lines 348–354: `matrixBernstein_empGram_deviation_prob_le` and
    `matrixBernstein_sampleComplexity` establish the repaired
    $O((R^2 (\|G_\rho\|_2 + \mu_0 / 6) / \mu_0^2) \log(4p/\delta))$ sample complexity for the
    two-sided operator-norm concentration event $\|\widehat{G}_N - G_\rho\|_2 \le \mu_0 / 2$;
    `matrixChernoff_empGram_lower_prob_le` and `matrixChernoff_sampleComplexity` establish the
    $O((R^2 / \mu_0) \log(p/\delta))$ sample complexity directly for the lower spectral event
    $C_{\mathrm{reg}}^\rho(\mathcal{D}_N) \ge \mu_0 / 2$.

## Formalization Notes

* **Matrix Bernstein vs. Matrix Chernoff sample-complexity rate in Section 5.2
  (`arXiv:2605.09545`, lines 335–354)**:
  Section 5.2 states that under $\|\bar{\xi}_{\rho, k}\|_2 \le R$, a matrix Bernstein-type
  inequality gives sample complexity $N \gtrsim \frac{R^2}{\mu} \log \frac{p}{\delta}$ (line 350)
  for the two-sided operator-norm deviation event $\|\widehat{G}_N - G_\rho\|_2 \le \mu / 2$
  (line 337), where $\mu \le \lambda_{\min}(G_\rho)$. Because the matrix variance parameter of
  $\frac{1}{N} \sum_{k=1}^N (\bar{\xi}_{\rho, k}\bar{\xi}_{\rho, k}^\top - G_\rho)$ scales as
  $\frac{R^2}{N} \|G_\rho\|_2$ with $\|G_\rho\|_2 \ge 1$ for standardized coordinates, Matrix
  Bernstein instead requires
  $N \gtrsim \frac{R^2 (\|G_\rho\|_2 + \mu / 6)}{\mu^2} \log \frac{4p}{\delta}$
  (`matrixBernstein_sampleComplexity`). A compiling real-carrier counterexample to the
  $O((R^2 / \mu) \log(p/\delta))$ rate for the two-sided operator-norm deviation event is proved
  in `Papers/arxiv_2605_09545/BernsteinRateCounterexample.lean`
  (`Papers.arxiv_2605_09545.matrixBernstein_rate_discrepancy_counterexample`). Meanwhile, the
  target lower spectral bound $C_{\mathrm{reg}}^\rho(\mathcal{D}_N) \ge \mu / 2$ (line 346) does
  hold with $N \ge \frac{8 R^2}{\mu} \log \frac{p}{\delta}$ samples via the lower-tail Matrix
  Chernoff inequality (`matrixChernoff_sampleComplexity`).
-/

public section

noncomputable section

namespace Papers.arxiv_2605_09545

open Finset Matrix MeasureTheory ProbabilityTheory
open scoped MatrixOrder Matrix.Norms.L2Operator

/-! ### Matrix Bernstein Deviation Tail and Sample Complexity -/

section MatrixBernsteinBound

private lemma isSymm_vecMulVec_self {p : Type*} (x : p → ℝ) : (vecMulVec x x).IsSymm := by
  ext i j
  simp [vecMulVec_apply, mul_comm]

private lemma measurable_vecMulVec_self {p : Type*} :
    Measurable (fun x : p → ℝ ↦ vecMulVec x x) :=
  measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦
    (measurable_pi_apply i).mul (measurable_pi_apply j)

variable {p : Type*} [Fintype p] [DecidableEq p]

/-- A rank-one outer product `Matrix.vecMulVec x x` with `‖WithLp.toLp 2 x‖ ≤ R` is bounded in
Loewner order by `R ^ 2 • 1`. -/
theorem vecMulVec_self_le_smul_one {x : p → ℝ} {R : ℝ} (hx : ‖WithLp.toLp 2 x‖ ≤ R) :
    vecMulVec x x ≤ R ^ 2 • (1 : Matrix p p ℝ) := by
  rw [Matrix.le_iff]
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr ((isSymm_one.smul (R ^ 2)).sub (isSymm_vecMulVec_self x)))
    fun v ↦ ?_
  have hquad :
      star v ⬝ᵥ (R ^ 2 • (1 : Matrix p p ℝ) - vecMulVec x x) *ᵥ v =
        R ^ 2 * (∑ i : p, v i ^ 2) - (∑ i : p, x i * v i) ^ 2 := by
    simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul]
    have hdot_self : v ⬝ᵥ v = ∑ i : p, v i ^ 2 := by simp [dotProduct, sq]
    have hdot_outer : v ⬝ᵥ (vecMulVec x x *ᵥ v) = (∑ i : p, x i * v i) ^ 2 := by
      simp only [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum, sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hdot_self, hdot_outer]
  rw [hquad, sub_nonneg]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x v
  have hnorm_sq : ∑ i : p, x i ^ 2 ≤ R ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 x)]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  exact hcs.trans (mul_le_mul_of_nonneg_right hnorm_sq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- If `‖WithLp.toLp 2 x‖ ≤ R`, then `‖Matrix.vecMulVec x x‖ ≤ R ^ 2` in
`Matrix.Norms.L2Operator`. -/
theorem l2_opNorm_vecMulVec_self_le {x : p → ℝ} {R : ℝ} (hx : ‖WithLp.toLp 2 x‖ ≤ R) :
    ‖vecMulVec x x‖ ≤ R ^ 2 := by
  have hpsd : (vecMulVec x x).PosSemidef := by
    simpa only [star_trivial] using posSemidef_vecMulVec_self_star x
  by_cases hp : Nonempty p
  · have : Nonempty p := hp
    rw [← hpsd.lambdaMax_eq_norm]
    exact (hpsd.isHermitian.lambdaMax_le_iff_le_smul_one (R ^ 2)).mpr
      (vecMulVec_self_le_smul_one hx)
  · have : IsEmpty p := not_nonempty_iff.mp hp
    have h0 : vecMulVec x x = 0 := Subsingleton.elim _ _
    simp [h0, sq_nonneg R]

/-- Difference of two Loewner-bounded positive-semidefinite matrices: if `0 ≤ A ≤ R ^ 2 • 1` and
`0 ≤ B ≤ R ^ 2 • 1`, then `‖A - B‖ ≤ R ^ 2` in `Matrix.Norms.L2Operator`. -/
theorem l2_opNorm_vecMulVec_sub_posSemidef_le {A B : Matrix p p ℝ} {R : ℝ}
    (hA0 : 0 ≤ A) (hAR : A ≤ R ^ 2 • (1 : Matrix p p ℝ))
    (hB0 : 0 ≤ B) (hBR : B ≤ R ^ 2 • (1 : Matrix p p ℝ)) :
    ‖A - B‖ ≤ R ^ 2 := by
  by_cases hp : Nonempty p
  · have : Nonempty p := hp
    have hA_symm : A.IsSymm :=
      isHermitian_iff_isSymm.mp (nonneg_iff_posSemidef.mp hA0).isHermitian
    have hB_symm : B.IsSymm :=
      isHermitian_iff_isSymm.mp (nonneg_iff_posSemidef.mp hB0).isHermitian
    have hsub : (A - B).IsSymm := hA_symm.sub hB_symm
    rw [hsub.norm_le_iff_lambdaMax_le, hsub.lambdaMax_le_iff_le_smul_one,
      hsub.neg.lambdaMax_le_iff_le_smul_one]
    refine ⟨?_, ?_⟩
    · rw [Matrix.le_iff] at hAR hB0 ⊢
      have heq : R ^ 2 • (1 : Matrix p p ℝ) - (A - B) = (R ^ 2 • 1 - A) + (B - 0) := by
        simp [sub_eq_add_neg]; abel
      rw [heq]; exact hAR.add hB0
    · rw [Matrix.le_iff] at hBR hA0 ⊢
      have heq : R ^ 2 • (1 : Matrix p p ℝ) - -(A - B) = (R ^ 2 • 1 - B) + (A - 0) := by
        simp [sub_eq_add_neg]; abel
      rw [heq]; exact hBR.add hA0
  · have : IsEmpty p := not_nonempty_iff.mp hp
    have h0 : A - B = 0 := Subsingleton.elim _ _
    simp [h0, sq_nonneg R]

private lemma integrable_vecMulVec_self {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {x : Ω → p → ℝ} {R : ℝ} (hx_meas : AEMeasurable x μ)
    (hx_bdd : ∀ᵐ ω ∂μ, ‖WithLp.toLp 2 (x ω)‖ ≤ R) :
    Integrable (fun ω ↦ vecMulVec (x ω) (x ω)) μ := by
  refine Integrable.of_bound
    (measurable_vecMulVec_self.comp_aemeasurable hx_meas).aestronglyMeasurable (R ^ 2) ?_
  filter_upwards [hx_bdd] with ω hω
  exact l2_opNorm_vecMulVec_self_le hω

private lemma isSymm_integral_local {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → Matrix p p ℝ} (hf_int : Integrable f μ) (hf_symm : ∀ᵐ ω ∂μ, (f ω).IsSymm) :
    (∫ ω, f ω ∂μ).IsSymm := by
  let T : Matrix p p ℝ →L[ℝ] Matrix p p ℝ := LinearMap.toContinuousLinearMap
    { toFun := transpose, map_add' := transpose_add, map_smul' := transpose_smul }
  have hT : (∫ ω, f ω ∂μ)ᵀ = ∫ ω, (f ω)ᵀ ∂μ := (T.integral_comp_comm hf_int).symm
  change (∫ ω, f ω ∂μ)ᵀ = ∫ ω, f ω ∂μ
  rw [hT]
  exact integral_congr_ae hf_symm

private lemma integral_mono_loewner_ae_local {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → Matrix p p ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfg : ∀ᵐ ω ∂μ, f ω ≤ g ω) : ∫ ω, f ω ∂μ ≤ ∫ ω, g ω ∂μ := by
  rw [Matrix.le_iff, ← integral_sub hg hf]
  have hpsd : ∀ᵐ ω ∂μ, (g ω - f ω).PosSemidef := by
    filter_upwards [hfg] with ω hω; exact Matrix.le_iff.mp hω
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_integral_local (hg.sub hf) (by
      filter_upwards [hpsd] with ω hω; exact isHermitian_iff_isSymm.mp hω.1))) fun v ↦ ?_
  let L : Matrix p p ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ star v ⬝ᵥ M *ᵥ v
      map_add' := fun M N ↦ by simp [add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [smul_mulVec, dotProduct_smul] }
  rw [show star v ⬝ᵥ (∫ ω, (g ω - f ω) ∂μ) *ᵥ v = ∫ ω, (star v ⬝ᵥ (g ω - f ω) *ᵥ v) ∂μ from
    (L.integral_comp_comm (hg.sub hf)).symm]
  exact integral_nonneg_of_ae (by
    filter_upwards [hpsd] with ω hω
    exact hω.re_dotProduct_nonneg v)

private lemma popSecondMoment_eq_integral_vecMulVec {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {x : Ω → p → ℝ} (hx_int : Integrable (fun ω ↦ vecMulVec (x ω) (x ω)) μ) :
    popSecondMoment μ x = ∫ ω, vecMulVec (x ω) (x ω) ∂μ := by
  ext i j
  let evalCLM : Matrix p p ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  rw [popSecondMoment_apply]
  have h := (evalCLM.integral_comp_comm hx_int).symm
  simp only [evalCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk] at h
  exact h.symm

private lemma popSecondMoment_posSemidef_and_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {x : Ω → p → ℝ} {R : ℝ} (hx_meas : AEMeasurable x μ)
    (hx_bdd : ∀ᵐ ω ∂μ, ‖WithLp.toLp 2 (x ω)‖ ≤ R) :
    (popSecondMoment μ x).PosSemidef ∧ popSecondMoment μ x ≤ R ^ 2 • (1 : Matrix p p ℝ) := by
  have hM_int := integrable_vecMulVec_self hx_meas hx_bdd
  rw [popSecondMoment_eq_integral_vecMulVec hM_int]
  have h0 : (0 : Matrix p p ℝ) ≤ ∫ ω, vecMulVec (x ω) (x ω) ∂μ := by
    have h0' := integral_mono_loewner_ae_local (integrable_const (0 : Matrix p p ℝ)) hM_int
      (Filter.Eventually.of_forall fun ω ↦ nonneg_iff_posSemidef.mpr (by
        simpa only [Pi.star_def, star_trivial] using posSemidef_vecMulVec_self_star (x ω)))
    simpa only [integral_zero] using h0'
  have hle : ∫ ω, vecMulVec (x ω) (x ω) ∂μ ≤ R ^ 2 • (1 : Matrix p p ℝ) := by
    have hle' := integral_mono_loewner_ae_local hM_int
      (integrable_const (R ^ 2 • (1 : Matrix p p ℝ)))
      (by filter_upwards [hx_bdd] with ω hω; exact vecMulVec_self_le_smul_one hω)
    simpa only [integral_const, probReal_univ, one_smul] using hle'
  exact ⟨nonneg_iff_posSemidef.mp h0, hle⟩

private lemma vecMulVec_self_sq (x : p → ℝ) :
    (vecMulVec x x) ^ 2 = (∑ i : p, x i ^ 2) • vecMulVec x x := by
  rw [sq]
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

private lemma integral_vecMulVec_sub_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {x : Ω → p → ℝ} {R : ℝ} {G : Matrix p p ℝ}
    (hx_meas : AEMeasurable x μ) (hx_bdd : ∀ᵐ ω ∂μ, ‖WithLp.toLp 2 (x ω)‖ ≤ R)
    (hx_mom : popSecondMoment μ x = G) :
    ∫ ω, (vecMulVec (x ω) (x ω) - G) ^ 2 ∂μ ≤ R ^ 2 • G := by
  let M : Ω → Matrix p p ℝ := fun ω ↦ vecMulVec (x ω) (x ω)
  have hM_int : Integrable M μ := integrable_vecMulVec_self hx_meas hx_bdd
  have hM_eq_G : ∫ ω, M ω ∂μ = G :=
    (popSecondMoment_eq_integral_vecMulVec hM_int).symm.trans hx_mom
  have hG_symm : G.IsSymm := hx_mom ▸ popSecondMoment_isSymm μ x
  have hMsq_int : Integrable (fun ω ↦ M ω ^ 2) μ := by
    refine Integrable.of_bound (hM_int.aemeasurable.pow_const 2).aestronglyMeasurable
      ((R ^ 2) ^ 2) ?_
    filter_upwards [hx_bdd] with ω hω
    exact (norm_pow_le' (M ω) (by omega)).trans
      (pow_le_pow_left₀ (norm_nonneg _) (l2_opNorm_vecMulVec_self_le hω) 2)
  let mulR : Matrix p p ℝ →L[ℝ] Matrix p p ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ A * G, map_add' := fun _ _ ↦ add_mul _ _ _,
      map_smul' := fun c A ↦ smul_mul c A G }
  let mulL : Matrix p p ℝ →L[ℝ] Matrix p p ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun A ↦ G * A, map_add' := fun _ _ ↦ mul_add _ _ _,
      map_smul' := fun _ _ ↦ by simp }
  have hMG_int : Integrable (fun ω ↦ M ω * G) μ := mulR.integrable_comp hM_int
  have hGM_int : Integrable (fun ω ↦ G * M ω) μ := mulL.integrable_comp hM_int
  have hMG_val : ∫ ω, M ω * G ∂μ = G ^ 2 := by
    have hc := mulR.integral_comp_comm hM_int
    change ∫ ω, M ω * G ∂μ = (∫ ω, M ω ∂μ) * G at hc
    rw [hc, hM_eq_G, sq]
  have hGM_val : ∫ ω, G * M ω ∂μ = G ^ 2 := by
    have hc := mulL.integral_comp_comm hM_int
    change ∫ ω, G * M ω ∂μ = G * (∫ ω, M ω ∂μ) at hc
    rw [hc, hM_eq_G, sq]
  have hexp : ∫ ω, (M ω - G) ^ 2 ∂μ = (∫ ω, M ω ^ 2 ∂μ) - G ^ 2 := by
    have hfun :
        (fun ω ↦ (M ω - G) ^ 2) = fun ω ↦ ((M ω ^ 2 - M ω * G) - G * M ω) + G ^ 2 := by
      funext ω
      calc ((M ω - G) ^ 2) = (M ω - G) * (M ω - G) := sq _
        _ = M ω * M ω - M ω * G - (G * M ω - G * G) := by rw [sub_mul, mul_sub, mul_sub]
        _ = ((M ω ^ 2 - M ω * G) - G * M ω) + G ^ 2 := by rw [sq, sq]; abel
    rw [hfun, integral_add (f := fun ω ↦ (M ω ^ 2 - M ω * G) - G * M ω) (g := fun _ ↦ G ^ 2)
        ((hMsq_int.sub hMG_int).sub hGM_int) (integrable_const _),
      integral_sub (f := fun ω ↦ M ω ^ 2 - M ω * G) (g := fun ω ↦ G * M ω)
        (hMsq_int.sub hMG_int) hGM_int,
      integral_sub (f := fun ω ↦ M ω ^ 2) (g := fun ω ↦ M ω * G) hMsq_int hMG_int,
      hMG_val, hGM_val, integral_const, probReal_univ, one_smul]
    abel
  have hGsq_psd : (0 : Matrix p p ℝ) ≤ G ^ 2 := by
    rw [nonneg_iff_posSemidef, sq]
    nth_rw 1 [← hG_symm.eq]
    change (Gᴴ * G).PosSemidef
    exact posSemidef_conjTranspose_mul_self G
  have hstep1 : ∫ ω, (M ω - G) ^ 2 ∂μ ≤ ∫ ω, M ω ^ 2 ∂μ := by
    rw [hexp, Matrix.le_iff]
    simpa only [sub_sub_cancel, Matrix.le_iff, sub_zero] using hGsq_psd
  have hstep2 : ∫ ω, M ω ^ 2 ∂μ ≤ ∫ ω, R ^ 2 • M ω ∂μ := by
    refine integral_mono_loewner_ae_local hMsq_int (hM_int.smul (R ^ 2)) ?_
    filter_upwards [hx_bdd] with ω hω
    rw [Matrix.le_iff]
    have hMpsd : (M ω).PosSemidef := by
      simpa only [star_trivial] using posSemidef_vecMulVec_self_star (x ω)
    rw [show R ^ 2 • M ω - M ω ^ 2 = (R ^ 2 - ∑ i : p, x ω i ^ 2) • M ω by
      simp only [M, vecMulVec_self_sq, sub_smul]]
    refine hMpsd.smul (sub_nonneg.mpr ?_)
    rw [← EuclideanSpace.real_norm_sq_eq (WithLp.toLp 2 (x ω))]
    exact pow_le_pow_left₀ (norm_nonneg _) hω 2
  exact hstep1.trans (hstep2.trans_eq (by rw [integral_smul, hM_eq_G]))

/-- Variance bound for centered empirical Gram summands `Z k ω = N⁻¹ • (x_k x_kᵀ - G)`:
`∑ k : Fin N, ∫ ω, (Z k ω) ^ 2 ∂μ ≤ (N : ℝ)⁻¹ • (R ^ 2 • G)`. -/
theorem sum_integral_empGram_summand_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → p → ℝ} {N : ℕ} {R : ℝ} {G : Matrix p p ℝ}
    (hX_meas : ∀ k : Fin N, AEMeasurable (X k) μ)
    (hX_bdd : ∀ k : Fin N, ∀ᵐ ω ∂μ, ‖WithLp.toLp 2 (X k ω)‖ ≤ R)
    (hX_mom : ∀ k : Fin N, popSecondMoment μ (X k) = G) :
    ∑ k : Fin N, ∫ ω, ((N : ℝ)⁻¹ • (vecMulVec (X k ω) (X k ω) - G)) ^ 2 ∂μ ≤
      (N : ℝ)⁻¹ • (R ^ 2 • G) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hterm (k : Fin N) :
        ∫ ω, ((N : ℝ)⁻¹ • (vecMulVec (X k ω) (X k ω) - G)) ^ 2 ∂μ ≤
          ((N : ℝ)⁻¹) ^ 2 • (R ^ 2 • G) := by
      have hrew :
          (fun ω ↦ ((N : ℝ)⁻¹ • (vecMulVec (X k ω) (X k ω) - G)) ^ 2) =
            fun ω ↦ ((N : ℝ)⁻¹) ^ 2 • (vecMulVec (X k ω) (X k ω) - G) ^ 2 := by
        ext ω
        simp only [sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [hrew, integral_smul, Matrix.le_iff, ← smul_sub]
      exact (Matrix.le_iff.mp
        (integral_vecMulVec_sub_sq_le (hX_meas k) (hX_bdd k) (hX_mom k))).smul (sq_nonneg _)
    refine (Finset.sum_le_sum fun k _ ↦ hterm k).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul, sq, ← mul_assoc, mul_inv_cancel₀ hNpos.ne', one_mul]

/-- Matrix Bernstein deviation tail bound for `empGramSample X N`: for independent regressors
`X k` (`k : Fin N`, `N > 0`) bounded by `‖X k ω‖₂ ≤ R` a.e. with common population second-moment
matrix `G`, and for every `t > 0`,
`μ.real {ω | t ≤ ‖empGramSample X N ω - G‖} ≤
  4 * G.intrinsicDim * Real.exp (-((N : ℝ) * t ^ 2) / (2 * R ^ 2 * (‖G‖ + t / 3)))`. -/
theorem matrixBernstein_empGram_deviation_prob_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → p → ℝ} {N : ℕ} (hN : 0 < N) {R : ℝ} (hR : 0 ≤ R)
    {G : Matrix p p ℝ} (hX_ind : iIndepFun (fun k : Fin N ↦ X k) μ)
    (hX_meas : ∀ k : Fin N, AEMeasurable (X k) μ)
    (hX_bdd : ∀ k : Fin N, ∀ᵐ ω ∂μ, ‖WithLp.toLp 2 (X k ω)‖ ≤ R)
    (hX_mom : ∀ k : Fin N, popSecondMoment μ (X k) = G) {t : ℝ} (ht : 0 < t) :
    μ.real {ω | t ≤ ‖empGramSample X N ω - G‖} ≤
      4 * G.intrinsicDim * Real.exp (-(N : ℝ) * t ^ 2 / (2 * R ^ 2 * (‖G‖ + t / 3))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let k₀ : Fin N := ⟨0, hN⟩
  obtain ⟨hG_psd, hG_le⟩ :=
    (hX_mom k₀) ▸ popSecondMoment_posSemidef_and_le (hX_meas k₀) (hX_bdd k₀)
  have hG_symm : G.IsSymm := hX_mom k₀ ▸ popSecondMoment_isSymm μ (X k₀)
  let g : (p → ℝ) → Matrix p p ℝ := fun v ↦ (N : ℝ)⁻¹ • (vecMulVec v v - G)
  have hg_meas : Measurable g :=
    (measurable_vecMulVec_self.sub measurable_const).const_smul (N : ℝ)⁻¹
  let Z : Fin N → Ω → Matrix p p ℝ := fun k ω ↦ g (X k ω)
  have hZ_ind : iIndepFun Z μ :=
    hX_ind.comp₀ (fun _ ↦ g) hX_meas fun _ ↦ hg_meas.aemeasurable
  have hZ_meas : ∀ k : Fin N, AEMeasurable (Z k) μ := fun k ↦
    hg_meas.comp_aemeasurable (hX_meas k)
  have hZ_symm : ∀ k ∈ (Finset.univ : Finset (Fin N)), ∀ᵐ ω ∂μ, (Z k ω).IsSymm := fun _ _ ↦
    Filter.Eventually.of_forall fun ω ↦ ((isSymm_vecMulVec_self _).sub hG_symm).smul _
  have hZ_mean : ∀ k ∈ (Finset.univ : Finset (Fin N)), ∫ ω, Z k ω ∂μ = 0 := fun k _ ↦ by
    have hMk := integrable_vecMulVec_self (hX_meas k) (hX_bdd k)
    have hMeq := (popSecondMoment_eq_integral_vecMulVec hMk).symm.trans (hX_mom k)
    change ∫ ω, (N : ℝ)⁻¹ • (vecMulVec (X k ω) (X k ω) - G) ∂μ = 0
    rw [integral_smul, integral_sub hMk (integrable_const G), integral_const, probReal_univ,
      one_smul, hMeq, sub_self, smul_zero]
  have hZ_bdd :
      ∀ k ∈ (Finset.univ : Finset (Fin N)), ∀ᵐ ω ∂μ, ‖Z k ω‖ ≤ R ^ 2 / (N : ℝ) := by
    intro k _
    filter_upwards [hX_bdd k] with ω hω
    have hM0 : 0 ≤ vecMulVec (X k ω) (X k ω) := nonneg_iff_posSemidef.mpr (by
      simpa only [Pi.star_def, star_trivial] using posSemidef_vecMulVec_self_star (X k ω))
    have hnorm : ‖vecMulVec (X k ω) (X k ω) - G‖ ≤ R ^ 2 :=
      l2_opNorm_vecMulVec_sub_posSemidef_le hM0 (vecMulVec_self_le_smul_one hω)
        (nonneg_iff_posSemidef.mpr hG_psd) hG_le
    change ‖(N : ℝ)⁻¹ • (vecMulVec (X k ω) (X k ω) - G)‖ ≤ R ^ 2 / (N : ℝ)
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hnorm (inv_nonneg.mpr hNpos.le)
  let V : Matrix p p ℝ := (N : ℝ)⁻¹ • (R ^ 2 • G)
  have hbern := intrinsic_matrix_bernstein_norm hZ_ind hZ_meas
    (b := R ^ 2 / (N : ℝ)) (by positivity) hZ_symm hZ_mean hZ_bdd
    ((hG_psd.smul (sq_nonneg R)).smul (inv_nonneg.mpr hNpos.le))
    (sum_integral_empGram_summand_sq_le hX_meas hX_bdd hX_mom) ht.le (Or.inl ht)
  have hsum_eq : ∀ ω, ∑ k : Fin N, Z k ω = empGramSample X N ω - G := fun ω ↦ by
    simp only [Z, g, ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ, empGramSample_def]
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hNpos.ne', one_smul]
  simp_rw [hsum_eq] at hbern
  rcases hR.eq_or_lt with rfl | hRpos
  · have hV0 : V = 0 := by simp [V]
    have hG0 : G = 0 := le_antisymm (by simpa using hG_le) (nonneg_iff_posSemidef.mpr hG_psd)
    simpa [hV0, hG0] using hbern
  · have hsc : (0 : ℝ) < (N : ℝ)⁻¹ * R ^ 2 := mul_pos (inv_pos.mpr hNpos) (pow_pos hRpos 2)
    have hV_dim : V.intrinsicDim = G.intrinsicDim := by
      change ((N : ℝ)⁻¹ • (R ^ 2 • G)).intrinsicDim = G.intrinsicDim
      rw [smul_smul]
      exact intrinsicDim_smul_of_pos G hsc
    have hV_norm : ‖V‖ = (N : ℝ)⁻¹ * R ^ 2 * ‖G‖ := by
      change ‖(N : ℝ)⁻¹ • (R ^ 2 • G)‖ = (N : ℝ)⁻¹ * R ^ 2 * ‖G‖
      rw [smul_smul, norm_smul, Real.norm_of_nonneg hsc.le]
    have hexp_eq :
        -(t ^ 2 / 2) / (‖V‖ + R ^ 2 / (N : ℝ) * t / 3) =
          -(N : ℝ) * t ^ 2 / (2 * R ^ 2 * (‖G‖ + t / 3)) := by
      rw [hV_norm]
      field_simp [hNpos.ne', hRpos.ne']
    rwa [hV_dim, hexp_eq] at hbern

private lemma pos_radius_of_pos_lambdaMin {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {x : Ω → p → ℝ} {R μ₀ : ℝ} {G : Matrix p p ℝ}
    (hμ₀ : 0 < μ₀) (hG_min : μ₀ ≤ G.lambdaMin) (hx_meas : AEMeasurable x μ)
    (hx_bdd : ∀ᵐ ω ∂μ, ‖WithLp.toLp 2 (x ω)‖ ≤ R) (hx_mom : popSecondMoment μ x = G) :
    0 < R ∧ G.PosSemidef ∧ G.IsSymm := by
  have hR_nonneg : 0 ≤ R := by
    have hne : ∃ ω, ‖WithLp.toLp 2 (x ω)‖ ≤ R := by
      by_contra h
      push Not at h
      have hnull : ∀ᵐ ω ∂μ, False := by
        filter_upwards [hx_bdd] with ω hω
        exact absurd hω (not_le.mpr (h ω))
      have he := ae_iff.mp hnull
      have hu := measure_univ (μ := μ)
      rw [show (Set.univ : Set Ω) = {ω | ¬ False} by ext; simp, he] at hu
      exact zero_ne_one hu
    obtain ⟨ω₀, hω₀⟩ := hne
    exact (norm_nonneg _).trans hω₀
  obtain ⟨hG_psd, hG_le⟩ := hx_mom ▸ popSecondMoment_posSemidef_and_le hx_meas hx_bdd
  have hG_symm : G.IsSymm := hx_mom ▸ popSecondMoment_isSymm μ x
  have hG_norm_pos : 0 < ‖G‖ := by
    rw [← hG_psd.lambdaMax_eq_norm]
    exact lt_of_lt_of_le hμ₀ (hG_min.trans hG_symm.lambdaMin_le_lambdaMax)
  have hR_pos : 0 < R := by
    by_contra hR0
    have hR_eq0 : R = 0 := le_antisymm (not_lt.mp hR0) hR_nonneg
    have hG0 : G = 0 := le_antisymm (by simpa [hR_eq0] using hG_le)
      (nonneg_iff_posSemidef.mpr hG_psd)
    simp [hG0] at hG_norm_pos
  exact ⟨hR_pos, hG_psd, hG_symm⟩

/-- Matrix Bernstein sample complexity for two-sided empirical Gram concentration and regression
isotropy: if `p` is nonempty, `N > 0`, `0 < μ₀ ≤ G.lambdaMin`, `0 < δ`, and
`8 * R ^ 2 * (‖G‖ + μ₀ / 6) / μ₀ ^ 2 * Real.log (4 * Fintype.card p / δ) ≤ N`,
then with probability at least `1 - δ` both `‖empGramSample X N ω - G‖ ≤ μ₀ / 2` and
`μ₀ / 2 ≤ empRegIsotropyPop X N ω`. -/
theorem matrixBernstein_sampleComplexity [Nonempty p] {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X : ℕ → Ω → p → ℝ} {N : ℕ} (hN : 0 < N)
    {R μ₀ δ : ℝ} (hμ₀ : 0 < μ₀) (hδ : 0 < δ) {G : Matrix p p ℝ}
    (hG_min : μ₀ ≤ G.lambdaMin) (hX_ind : iIndepFun (fun k : Fin N ↦ X k) μ)
    (hX_meas : ∀ k : Fin N, AEMeasurable (X k) μ)
    (hX_bdd : ∀ k : Fin N, ∀ᵐ ω ∂μ, ‖WithLp.toLp 2 (X k ω)‖ ≤ R)
    (hX_mom : ∀ k : Fin N, popSecondMoment μ (X k) = G)
    (hN_ge :
      8 * R ^ 2 * (‖G‖ + μ₀ / 6) / μ₀ ^ 2 *
        Real.log (4 * (Fintype.card p : ℝ) / δ) ≤ (N : ℝ)) :
    1 - δ ≤
      μ.real {ω | ‖empGramSample X N ω - G‖ ≤ μ₀ / 2 ∧ μ₀ / 2 ≤ empRegIsotropyPop X N ω} := by
  let k₀ : Fin N := ⟨0, hN⟩
  obtain ⟨hR_pos, hG_psd, hG_symm⟩ :=
    pos_radius_of_pos_lambdaMin hμ₀ hG_min (hX_meas k₀) (hX_bdd k₀) (hX_mom k₀)
  have htail := matrixBernstein_empGram_deviation_prob_le hN hR_pos.le hX_ind hX_meas hX_bdd
    hX_mom (half_pos hμ₀)
  have hp_pos : (0 : ℝ) < Fintype.card p := Nat.cast_pos.mpr Fintype.card_pos
  have harg_pos : 0 < 4 * (Fintype.card p : ℝ) / δ := by positivity
  have hdenom_pos : 0 < 8 * R ^ 2 * (‖G‖ + μ₀ / 6) / μ₀ ^ 2 := by positivity
  have hexp_arg :
      Real.log (4 * (Fintype.card p : ℝ) / δ) ≤
        (N : ℝ) * (μ₀ / 2) ^ 2 / (2 * R ^ 2 * (‖G‖ + (μ₀ / 2) / 3)) := by
    refine ((le_div_iff₀' hdenom_pos).mpr hN_ge).trans_eq ?_
    field_simp [hR_pos.ne', hμ₀.ne']
    ring
  have hprob_bad : μ.real {ω | μ₀ / 2 ≤ ‖empGramSample X N ω - G‖} ≤ δ := by
    calc μ.real {ω | μ₀ / 2 ≤ ‖empGramSample X N ω - G‖}
        ≤ 4 * G.intrinsicDim *
            Real.exp (-(N : ℝ) * (μ₀ / 2) ^ 2 / (2 * R ^ 2 * (‖G‖ + (μ₀ / 2) / 3))) := htail
      _ ≤ 4 * (Fintype.card p : ℝ) *
            Real.exp (-(N : ℝ) * (μ₀ / 2) ^ 2 / (2 * R ^ 2 * (‖G‖ + (μ₀ / 2) / 3))) := by
          gcongr; exact hG_psd.intrinsicDim_le_card
      _ ≤ 4 * (Fintype.card p : ℝ) * Real.exp (-Real.log (4 * (Fintype.card p : ℝ) / δ)) := by
          gcongr
          have hneg :
              -(N : ℝ) * (μ₀ / 2) ^ 2 / (2 * R ^ 2 * (‖G‖ + (μ₀ / 2) / 3)) =
                -((N : ℝ) * (μ₀ / 2) ^ 2 / (2 * R ^ 2 * (‖G‖ + (μ₀ / 2) / 3))) := by ring
          rw [hneg]
          exact neg_le_neg hexp_arg
      _ = δ := by
          rw [Real.exp_neg, Real.exp_log harg_pos]
          field_simp [hp_pos.ne', hδ.ne']
  set Sgood : Set Ω :=
    {ω | ‖empGramSample X N ω - G‖ ≤ μ₀ / 2 ∧ μ₀ / 2 ≤ empRegIsotropyPop X N ω}
  set Sbad : Set Ω := {ω | μ₀ / 2 ≤ ‖empGramSample X N ω - G‖}
  have huniv : (Set.univ : Set Ω) ⊆ Sgood ∪ Sbad := fun ω _ ↦ by
    by_cases hdev : ‖empGramSample X N ω - G‖ ≤ μ₀ / 2
    · exact Or.inl ⟨hdev, empRegIsotropyPop_ge_half_of_norm_sub_le hG_symm hG_min hdev⟩
    · exact Or.inr (le_of_not_ge hdev)
  have h1 : (1 : ℝ) ≤ μ.real Sgood + μ.real Sbad := by
    calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ ≤ μ.real (Sgood ∪ Sbad) := measureReal_mono huniv
      _ ≤ μ.real Sgood + μ.real Sbad := measureReal_union_le _ _
  linarith

end MatrixBernsteinBound

/-! ### Direct Matrix Chernoff Sample Complexity -/

section MatrixChernoffBound

variable {p : Type*} [Fintype p] [DecidableEq p] [Nonempty p]

/-- Direct Matrix Chernoff lower-tail bound (at `δ = 1 / 2`) for the empirical regression isotropy
certificate `empRegIsotropyPop X N`:
`μ.real {ω | empRegIsotropyPop X N ω ≤ μ₀ / 2} ≤
  Fintype.card p * Real.exp (-((N : ℝ) * μ₀ / R ^ 2) * Matrix.chernoffLowerRate (1 / 2))`. -/
theorem matrixChernoff_empGram_lower_prob_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → p → ℝ} {N : ℕ} (hN : 0 < N) {R μ₀ : ℝ} (hR : 0 < R)
    {G : Matrix p p ℝ} (hG_min : μ₀ ≤ G.lambdaMin)
    (hX_ind : iIndepFun (fun k : Fin N ↦ X k) μ) (hX_meas : ∀ k : Fin N, AEMeasurable (X k) μ)
    (hX_bdd : ∀ k : Fin N, ∀ᵐ ω ∂μ, ‖WithLp.toLp 2 (X k ω)‖ ≤ R)
    (hX_mom : ∀ k : Fin N, popSecondMoment μ (X k) = G) :
    μ.real {ω | empRegIsotropyPop X N ω ≤ μ₀ / 2} ≤
      (Fintype.card p : ℝ) * Real.exp (-((N : ℝ) * μ₀ / R ^ 2) * chernoffLowerRate (1 / 2)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let Y : Fin N → Ω → Matrix p p ℝ := fun k ω ↦ vecMulVec (X k ω) (X k ω)
  have hY_ind : iIndepFun Y μ :=
    hX_ind.comp₀ (fun _ x ↦ vecMulVec x x) hX_meas fun _ ↦ measurable_vecMulVec_self.aemeasurable
  have hY_meas : ∀ k : Fin N, AEMeasurable (Y k) μ := fun k ↦
    measurable_vecMulVec_self.comp_aemeasurable (hX_meas k)
  have hY_psd : ∀ k ∈ (Finset.univ : Finset (Fin N)), ∀ᵐ ω ∂μ, (Y k ω).PosSemidef := fun _ _ ↦
    Filter.Eventually.of_forall fun ω ↦ by
      simpa only [Y, star_trivial] using posSemidef_vecMulVec_self_star (X _ ω)
  have hY_bdd : ∀ k ∈ (Finset.univ : Finset (Fin N)), ∀ᵐ ω ∂μ, ‖Y k ω‖ ≤ R ^ 2 := fun k _ ↦ by
    filter_upwards [hX_bdd k] with ω hω
    exact l2_opNorm_vecMulVec_self_le hω
  let k₀ : Fin N := ⟨0, hN⟩
  have hG_symm : G.IsSymm := hX_mom k₀ ▸ popSecondMoment_isSymm μ (X k₀)
  have hsum_mean : ∑ k ∈ (Finset.univ : Finset (Fin N)), ∫ ω, Y k ω ∂μ = (N : ℝ) • G := by
    have hterm (k : Fin N) : ∫ ω, Y k ω ∂μ = G :=
      (popSecondMoment_eq_integral_vecMulVec
        (integrable_vecMulVec_self (hX_meas k) (hX_bdd k))).symm.trans (hX_mom k)
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
  have hμ_min :
      (N : ℝ) * μ₀ ≤ (∑ k ∈ (Finset.univ : Finset (Fin N)), ∫ ω, Y k ω ∂μ).lambdaMin := by
    rw [hsum_mean, hG_symm.lambdaMin_smul hNpos.le]
    exact mul_le_mul_of_nonneg_left hG_min hNpos.le
  have hmc := matrix_chernoff_lambdaMin_le hY_ind hY_meas hY_psd (pow_pos hR 2) hY_bdd
    hμ_min (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hevent :
      {ω | empRegIsotropyPop X N ω ≤ μ₀ / 2} =
        {ω | (∑ k ∈ (Finset.univ : Finset (Fin N)), Y k ω).lambdaMin ≤
          (1 - 1 / 2) * ((N : ℝ) * μ₀)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, empRegIsotropyPop_def, empGramSample_def]
    have hsum_symm : (∑ k : Fin N, Y k ω).IsSymm := by
      ext i j
      simp [Y, Matrix.sum_apply, vecMulVec_apply, mul_comm]
    rw [hsum_symm.lambdaMin_smul (inv_nonneg.mpr hNpos.le)]
    have h1 : (1 - (1 / 2 : ℝ)) * ((N : ℝ) * μ₀) = (N : ℝ) * (μ₀ / 2) := by ring
    rw [h1, inv_mul_le_iff₀ hNpos]
  rwa [hevent]

/-- Direct Matrix Chernoff sample complexity for `empRegIsotropyPop`: if `p` is nonempty, `N > 0`,
`0 < μ₀ ≤ G.lambdaMin`, `0 < δ`, and `8 * R ^ 2 / μ₀ * Real.log (Fintype.card p / δ) ≤ N`,
then `1 - δ ≤ μ.real {ω | μ₀ / 2 ≤ empRegIsotropyPop X N ω}`, achieving
$O((R^2 / \mu_0) \log(p / \delta))$ scaling directly without passing through two-sided
operator-norm concentration. -/
theorem matrixChernoff_sampleComplexity {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ℕ → Ω → p → ℝ} {N : ℕ} (hN : 0 < N) {R μ₀ δ : ℝ}
    (hμ₀ : 0 < μ₀) (hδ : 0 < δ) {G : Matrix p p ℝ} (hG_min : μ₀ ≤ G.lambdaMin)
    (hX_ind : iIndepFun (fun k : Fin N ↦ X k) μ) (hX_meas : ∀ k : Fin N, AEMeasurable (X k) μ)
    (hX_bdd : ∀ k : Fin N, ∀ᵐ ω ∂μ, ‖WithLp.toLp 2 (X k ω)‖ ≤ R)
    (hX_mom : ∀ k : Fin N, popSecondMoment μ (X k) = G)
    (hN_ge : 8 * R ^ 2 / μ₀ * Real.log ((Fintype.card p : ℝ) / δ) ≤ (N : ℝ)) :
    1 - δ ≤ μ.real {ω | μ₀ / 2 ≤ empRegIsotropyPop X N ω} := by
  let k₀ : Fin N := ⟨0, hN⟩
  obtain ⟨hR_pos, -, -⟩ :=
    pos_radius_of_pos_lambdaMin hμ₀ hG_min (hX_meas k₀) (hX_bdd k₀) (hX_mom k₀)
  have htail := matrixChernoff_empGram_lower_prob_le hN hR_pos hG_min hX_ind hX_meas hX_bdd hX_mom
  have hrate : (1 / 8 : ℝ) ≤ chernoffLowerRate (1 / 2) := by
    rw [chernoffLowerRate_eq_bennettRate_neg]
    have hsq := ProbabilityTheory.sq_div_two_le_bennettRate_neg
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    norm_num at hsq ⊢
    exact hsq
  have hp_pos : (0 : ℝ) < Fintype.card p := Nat.cast_pos.mpr Fintype.card_pos
  have harg_pos : 0 < (Fintype.card p : ℝ) / δ := div_pos hp_pos hδ
  have hdenom_pos : 0 < 8 * R ^ 2 / μ₀ := by positivity
  have hexp_arg :
      Real.log ((Fintype.card p : ℝ) / δ) ≤
        ((N : ℝ) * μ₀ / R ^ 2) * chernoffLowerRate (1 / 2) := by
    have h1 : Real.log ((Fintype.card p : ℝ) / δ) ≤ (N : ℝ) / (8 * R ^ 2 / μ₀) :=
      (le_div_iff₀' hdenom_pos).mpr hN_ge
    have h2 : (N : ℝ) / (8 * R ^ 2 / μ₀) = ((N : ℝ) * μ₀ / R ^ 2) * (1 / 8) := by
      field_simp [hR_pos.ne', hμ₀.ne']
    rw [h2] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hrate (by positivity))
  have hprob_bad : μ.real {ω | empRegIsotropyPop X N ω ≤ μ₀ / 2} ≤ δ := by
    calc μ.real {ω | empRegIsotropyPop X N ω ≤ μ₀ / 2}
        ≤ (Fintype.card p : ℝ) *
            Real.exp (-((N : ℝ) * μ₀ / R ^ 2) * chernoffLowerRate (1 / 2)) := htail
      _ ≤ (Fintype.card p : ℝ) * Real.exp (-Real.log ((Fintype.card p : ℝ) / δ)) := by
          gcongr; linarith
      _ = δ := by
          rw [Real.exp_neg, Real.exp_log harg_pos]
          field_simp [hp_pos.ne', hδ.ne']
  set Sgood : Set Ω := {ω | μ₀ / 2 ≤ empRegIsotropyPop X N ω}
  set Sbad : Set Ω := {ω | empRegIsotropyPop X N ω ≤ μ₀ / 2}
  have huniv : (Set.univ : Set Ω) ⊆ Sgood ∪ Sbad := fun ω _ ↦
    le_total (μ₀ / 2) (empRegIsotropyPop X N ω)
  have h1 : (1 : ℝ) ≤ μ.real Sgood + μ.real Sbad := by
    calc (1 : ℝ) = μ.real Set.univ := probReal_univ.symm
      _ ≤ μ.real (Sgood ∪ Sbad) := measureReal_mono huniv
      _ ≤ μ.real Sgood + μ.real Sbad := measureReal_union_le _ _
  linarith

end MatrixChernoffBound

end Papers.arxiv_2605_09545
