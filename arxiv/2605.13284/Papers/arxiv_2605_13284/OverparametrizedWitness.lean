module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zetai Cen, Chenfei Gu, Jin Zhu, Ting Li,
   Yunxiao Chen, Chengchun Shi, "Learning Perturbations to Extrapolate Your LLM",
   arXiv:2605.13284 (v1), https://arxiv.org/abs/2605.13284. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13284.Model
public import Papers.arxiv_2605_13284.FisherConsistency
public import Papers.arxiv_2605_13284.OverparametrizedConsistency
public import Papers.arxiv_2605_13284.OverparametrizedRate
public import Papers.arxiv_2605_13284.OverparametrizedNormality
public import Papers.arxiv_2605_13284.ErrataModels
public import Papers.arxiv_2605_13284.GaussianModel
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Active Non-Degenerate 2D Witness for Over-Parameterized Asymptotics

Formalizes `exists_overparametrized_asymptotics_witness`, constructing a genuine normalized 2D
(`d = 2, p = 2`, reduced identifiable dimension `r₀ = 1`) Gaussian `ContinuousPerturbModel` and
i.i.d. observation process `(gpmP 2, gpmZ 2, gpmMu 2)` satisfying `HasPerturbedDGP` across the
entire stationary set `Γ*` as well as every standing, regularity, alignment, covariance,
projection-range, stabilization, score-invariance, and fast-optimization hypothesis of
`overparametrized_convergence_rate`, `overparametrized_asymptotic_normality`,
`overparametrized_asymptotic_normality_of_score_invariant`, and
`overparametrized_asymptotic_normality_of_fast_opt`, with:

* Non-singleton stationary segment `Γ* = {1} × [-1, 1] ⊆ interior Γ`,
* Rank-deficient Hessian `hessMat M μ γ* = !![-1, 0; 0, 0]` (`rank = 1 < 2`) on `Γ*`,
* Non-zero identifiable projection `g* = ![1]`, reduced Hessian `H* = !![-1]`, and `Σ̃ = !![2]`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal ProbabilityTheory Topology InnerProductSpace

namespace Papers.arxiv_2605_13284

section OverparametrizedWitness

private abbrev wGamma : Set (EuclideanSpace ℝ (Fin 2)) := boxSet2D 1 2
private abbrev wStar0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
private abbrev wStar1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
private abbrev wGamma0 : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball wStar0 4

private def wM (θ β : ℝ) : TokenEmb 2 := ![θ - 1, bump4 1 β]

private def wModel : ContinuousPerturbModel (EuclideanSpace ℝ (Fin 2)) ℝ ℝ 2 2 1 1 :=
  gaussianPerturbModel wM

private def wDmVec (γ : EuclideanSpace ℝ (Fin 2)) : Fin 2 → EuclideanSpace ℝ (Fin 2)
  | 0 => e₀
  | 1 => bump4Deriv 1 (γ 1) • e₁

private lemma w_hm_fderiv (γ : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ wM (x 0) (x 1) j)
      ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) (wDmVec γ j)) γ := by
  fin_cases j
  · have hp₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p₀ γ :=
      p₀.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (p₀_apply x).symm)
    refine (hp₀.sub_const 1).congr_fderiv ?_
    change p₀ = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) e₀
    rw [e₀_def, toDual_toLp2, one_smul, zero_smul, add_zero]
  · have hp := hasFDerivAt_bump4_coord1 1 0 γ
    refine (hp.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ by
      simp [wM, zero_add])).congr_fderiv ?_
    change bump4Deriv 1 (0 + γ 1) • p₁ =
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))) (bump4Deriv 1 (γ 1) • e₁)
    rw [zero_add, map_smul, e₁_def, toDual_toLp2, zero_smul, one_smul, zero_add]

private lemma w_hm_cont (θ : ℝ) (j : Fin 2) : Continuous (fun β : ℝ ↦ wM θ β j) := by
  fin_cases j
  · exact continuous_const
  · exact continuous_bump4 1

private lemma w_sampleScoreDiff_eq (γ : EuclideanSpace ℝ (Fin 2))
    (obs : PerturbTrainingObs 2 2 1 1) :
    sampleScoreDiff wModel γ obs = WithLp.toLp 2 ![
      obsD obs 0 - (γ 0 - 1),
      (obsD obs 1 - bump4 1 (γ 1)) * bump4Deriv 1 (γ 1)] := by
  rw [wModel, gp_sampleScoreDiff_eq w_hm_fderiv, Fin.sum_univ_two]
  ext i; fin_cases i <;>
    simp [wM, wDmVec, e₀_def, e₁_def, smul_smul, mul_comm]

private def wPsi' (γ : EuclideanSpace ℝ (Fin 2)) (obs : PerturbTrainingObs 2 2 1 1) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  matCLM (-1) 0 0
    (-(bump4Deriv 1 (γ 1)) ^ 2 + (obsD obs 1 - bump4 1 (γ 1)) * bump4Deriv2 1 (γ 1))

private lemma w_sampleScoreDiff_hasFDerivAt (γ : EuclideanSpace ℝ (Fin 2))
    (obs : PerturbTrainingObs 2 2 1 1) :
    HasFDerivAt (fun x ↦ sampleScoreDiff wModel x obs) (wPsi' γ obs) γ := by
  simp_rw [w_sampleScoreDiff_eq]
  have hp₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) p₀ γ :=
    p₀.hasFDerivAt.congr_of_eventuallyEq (Eventually.of_forall fun x ↦ (p₀_apply x).symm)
  have hp := hasFDerivAt_bump4_coord1 1 0 γ
  have hp' := hasFDerivAt_bump4Deriv_coord1 1 0 γ
  have hd₀ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ obsD obs 0 - (x 0 - 1))
      ((-1 : ℝ) • p₀ + (0 : ℝ) • p₁) γ := by
    refine ((hp₀.sub_const 1).const_sub (obsD obs 0)).congr_fderiv ?_
    ext v; simp
  have hd₁ : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦
      (obsD obs 1 - bump4 1 (x 1)) * bump4Deriv 1 (x 1))
      ((0 : ℝ) • p₀ + (-(bump4Deriv 1 (γ 1)) ^ 2 +
        (obsD obs 1 - bump4 1 (γ 1)) * bump4Deriv2 1 (γ 1)) • p₁) γ := by
    have hp0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ bump4 1 (x 1))
        (bump4Deriv 1 (γ 1) • p₁) γ := by
      simpa [zero_add] using hp
    have hp'0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ bump4Deriv 1 (x 1))
        (bump4Deriv2 1 (γ 1) • p₁) γ := by
      simpa [zero_add] using hp'
    refine ((hp0.const_sub (obsD obs 1)).mul hp'0).congr_fderiv ?_
    ext v; simp; ring
  exact hasFDerivAt_vec2 hd₀ hd₁

private lemma w_measurable_score (γ : EuclideanSpace ℝ (Fin 2)) :
    Measurable (fun obs ↦ sampleScoreDiff wModel γ obs) := by
  have ha := measurable_obsD (d := 2) 0
  have hb := measurable_obsD (d := 2) 1
  rw [show (fun obs ↦ sampleScoreDiff wModel γ obs) = fun obs ↦
      (obsD obs 0 - (γ 0 - 1)) • e₀ +
        ((obsD obs 1 - bump4 1 (γ 1)) * bump4Deriv 1 (γ 1)) • e₁ from
    funext fun obs ↦ by rw [w_sampleScoreDiff_eq, toLp_eq_smul_add]]
  exact ((ha.sub_const _).smul_const e₀).add
    (((hb.sub_const _).mul_const _).smul_const e₁)

private lemma w_memLp_score (γ : EuclideanSpace ℝ (Fin 2)) :
    MemLp (sampleScoreDiff wModel γ) 2 (gpmMu 2) := by
  rw [show sampleScoreDiff wModel γ = fun obs ↦
      (obsD obs 0 - (γ 0 - 1)) • e₀ +
        ((obsD obs 1 - bump4 1 (γ 1)) * bump4Deriv 1 (γ 1)) • e₁ from
    funext fun obs ↦ by rw [w_sampleScoreDiff_eq, toLp_eq_smul_add]]
  exact (memLp_smul_const ((gpm_obsD_memLp 2 0).sub (memLp_const _)) e₀).add
    (memLp_smul_const (((gpm_obsD_memLp 2 1).sub (memLp_const _)).mul_const _) e₁)

private lemma w_popGrad_eq (γ : EuclideanSpace ℝ (Fin 2)) :
    popGrad wModel (gpmMu 2) γ =
      WithLp.toLp 2 ![-(γ 0 - 1), -bump4 1 (γ 1) * bump4Deriv 1 (γ 1)] := by
  have h0i : Integrable (fun obs : PerturbTrainingObs 2 2 1 1 ↦ obsD obs 0) (gpmMu 2) :=
    (gpm_obsD_memLp 2 0).integrable one_le_two
  have h1i : Integrable (fun obs : PerturbTrainingObs 2 2 1 1 ↦ obsD obs 1) (gpmMu 2) :=
    (gpm_obsD_memLp 2 1).integrable one_le_two
  have ht0 : Integrable (fun obs ↦ (obsD obs 0 - (γ 0 - 1)) • e₀) (gpmMu 2) :=
    (h0i.sub (integrable_const _)).smul_const e₀
  have ht1 : Integrable (fun obs ↦
      ((obsD obs 1 - bump4 1 (γ 1)) * bump4Deriv 1 (γ 1)) • e₁) (gpmMu 2) :=
    ((h1i.sub (integrable_const _)).mul_const _).smul_const e₁
  rw [popGrad_def]
  simp_rw [w_sampleScoreDiff_eq, toLp_eq_smul_add]
  rw [integral_add ht0 ht1, integral_smul_const, integral_smul_const,
    integral_sub h0i (integrable_const _), gpm_integral_obsD_eq_zero 2 0,
    integral_mul_const, integral_sub h1i (integrable_const _), gpm_integral_obsD_eq_zero 2 1]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, zero_sub, neg_mul]

private lemma w_stationarySet_eq :
    stationarySet wModel (gpmMu 2) wGamma = segSet2D 1 1 := by
  ext γ; rw [mem_stationarySet_iff, w_popGrad_eq, mem_segSet2D_iff]; constructor
  · rintro ⟨_, h0⟩
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    have h01 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h0
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply] at h00 h01
    have hprod : bump4 1 (γ 1) * bump4Deriv 1 (γ 1) = 0 := by linarith
    have hsq : (γ 1) ^ 2 ≤ 1 := by
      rcases mul_eq_zero.mp hprod with hA | hB
      · exact bump4_eq_zero_iff.mp hA
      · exact (bump4Deriv_eq_zero_iff (by norm_num : (0 : ℝ) < 1)).mp hB
    exact ⟨by linarith, (sq_le_sq_iff_abs (by norm_num : (0 : ℝ) ≤ 1)).mp (by simpa using hsq)⟩
  · rintro ⟨h0, h1⟩
    have hsq : (γ 1) ^ 2 ≤ 1 := by
      simpa using (sq_le_sq_iff_abs (by norm_num : (0 : ℝ) ≤ 1)).mpr h1
    refine ⟨mem_boxSet2D_iff.mpr ⟨by simp [h0], by linarith⟩, ?_⟩
    ext i; fin_cases i <;> simp [h0, bump4_eq_zero hsq, bump4Deriv_eq_zero hsq]

private lemma w_assCompact : AssCompact wModel (gpmMu 2) wGamma := by
  rw [assCompact_iff]
  refine ⟨boxSet2D_isCompact 1 2, fun γ hγ ↦ ?_⟩
  rw [w_stationarySet_eq, mem_segSet2D_iff] at hγ
  exact mem_interior_boxSet2D (by simp [hγ.1]) (by linarith [hγ.2])

private lemma w_assSmoothJ : AssSmoothJ wModel (gpmMu 2) wGamma wGamma0 := by
  have hstat_sub : stationarySet wModel (gpmMu 2) wGamma ⊆ wGamma0 := fun γ hγ ↦ by
    rw [w_stationarySet_eq, mem_segSet2D_iff] at hγ
    rw [Metric.mem_ball, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) (by norm_num),
      EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_two, WithLp.ofLp_sub, Pi.sub_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs,
      hγ.1, sub_self, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
    nlinarith [sq_abs (γ 1), abs_nonneg (γ 1), hγ.2]
  let D : PerturbTrainingObs 2 2 1 1 → ℝ :=
    fun obs ↦ |obsD obs 0| + 1024 * |obsD obs 1| + 262146
  have hD_int : Integrable D (gpmMu 2) :=
    (((gpm_obsD_memLp 2 0).integrable one_le_two).norm.add
      (((gpm_obsD_memLp 2 1).integrable one_le_two).norm.const_mul 1024)).add
      (integrable_const _)
  let Mₑ : ℝ := ‖clmE 0 0‖ + ‖clmE 0 1‖ + ‖clmE 1 0‖ + ‖clmE 1 1‖
  let C' : ℝ := 131072 ^ 2 + 65536 * 229376 + 1
  let D' : PerturbTrainingObs 2 2 1 1 → ℝ :=
    fun obs ↦ (229376 * |obsD obs 1| + C') * Mₑ
  have hD'_lp : MemLp D' 2 (gpmMu 2) :=
    (((gpm_obsD_memLp 2 1).norm.const_mul 229376).add (memLp_const C')).mul_const Mₑ
  rw [assSmoothJ_iff]
  refine ⟨Metric.isOpen_ball, hstat_sub, fun obs ↦ (continuous_iff_continuousAt.mpr fun γ ↦
      (w_sampleScoreDiff_hasFDerivAt γ obs).continuousAt).continuousOn,
    fun γ _ ↦ w_measurable_score γ, ⟨D, hD_int, fun γ hγ obs ↦ ?_⟩,
    fun γ _ ↦ w_memLp_score γ, wPsi', fun γ _ obs ↦ w_sampleScoreDiff_hasFDerivAt γ obs,
    fun obs ↦ ?_, fun γ _ ↦ ?_, ⟨D', hD'_lp, fun γ hγ obs ↦ ?_⟩⟩
  · rw [mem_boxSet2D_iff] at hγ
    obtain ⟨hb, hb', _⟩ := bump4_bounds (rSq := 1) (by norm_num) (by norm_num : (0 : ℝ) ≤ 2) hγ.2
    have hb_nn := bump4_nonneg 1 (γ 1)
    have hc0 : |obsD obs 0 - (γ 0 - 1)| ≤ |obsD obs 0| + 2 :=
      (abs_sub _ _).trans (add_le_add le_rfl hγ.1)
    have hc1 : |(obsD obs 1 - bump4 1 (γ 1)) * bump4Deriv 1 (γ 1)| ≤
        1024 * |obsD obs 1| + 262144 := by
      rw [abs_mul]
      calc |obsD obs 1 - bump4 1 (γ 1)| * |bump4Deriv 1 (γ 1)|
        _ ≤ (|obsD obs 1| + 2 ^ 8) * (8 * 2 ^ 7) := mul_le_mul
            ((abs_sub _ _).trans (add_le_add le_rfl (by rwa [abs_of_nonneg hb_nn])))
            hb' (abs_nonneg _) (by positivity)
        _ = 1024 * |obsD obs 1| + 262144 := by ring
    rw [w_sampleScoreDiff_eq]; refine (norm_toLp2_le _ _).trans ?_
    dsimp only [D]; change _ ≤ |obsD obs 0| + 1024 * |obsD obs 1| + 262146; linarith
  · have hc1 : Continuous (fun γ : EuclideanSpace ℝ (Fin 2) ↦ γ 1) :=
      (EuclideanSpace.proj (𝕜 := ℝ) 1).continuous
    have hb := (continuous_bump4 1).comp hc1
    have hb' := (continuous_bump4Deriv 1).comp hc1
    have hb'' := (continuous_bump4Deriv2 1).comp hc1
    exact continuousOn_matCLM continuousOn_const continuousOn_const continuousOn_const
      (((hb'.pow 2).neg.add ((continuous_const.sub hb).mul hb'')).continuousOn)
  · exact measurable_matCLM measurable_const measurable_const measurable_const
      (measurable_const.add (((measurable_obsD 1).sub_const _).mul_const _))
  · have hγ_norm : dist γ wStar0 < 4 := Metric.mem_ball.mp hγ
    have hγ1 : |γ 1| ≤ 4 := by
      have h1 : ‖(γ - wStar0) 1‖ ≤ 4 :=
        (PiLp.norm_apply_le (γ - wStar0) 1).trans (by rw [← dist_eq_norm]; exact hγ_norm.le)
      simpa [Real.norm_eq_abs] using h1
    obtain ⟨hb, hb', hb''⟩ := bump4_bounds (rSq := 1) (by norm_num) (by norm_num : (0 : ℝ) ≤ 4) hγ1
    have hb_nn := bump4_nonneg 1 (γ 1)
    have h00 : |(-1 : ℝ)| ≤ 229376 * |obsD obs 1| + C' := by
      rw [abs_neg, abs_one]; dsimp only [C']; linarith [abs_nonneg (obsD obs 1)]
    have h01 : |(0 : ℝ)| ≤ 229376 * |obsD obs 1| + C' := by
      rw [abs_zero]; dsimp only [C']; positivity
    have h11 : |-(bump4Deriv 1 (γ 1)) ^ 2 +
        (obsD obs 1 - bump4 1 (γ 1)) * bump4Deriv2 1 (γ 1)| ≤
        229376 * |obsD obs 1| + C' := by
      have hsq : |-(bump4Deriv 1 (γ 1)) ^ 2| ≤ 131072 ^ 2 := by
        rw [abs_neg, abs_pow]
        calc |bump4Deriv 1 (γ 1)| ^ 2 ≤ (8 * 4 ^ 7) ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) hb' 2
          _ = 131072 ^ 2 := by norm_num
      have hrem : |(obsD obs 1 - bump4 1 (γ 1)) * bump4Deriv2 1 (γ 1)| ≤
          (|obsD obs 1| + 65536) * 229376 := by
        rw [abs_mul]
        calc |obsD obs 1 - bump4 1 (γ 1)| * |bump4Deriv2 1 (γ 1)|
          _ ≤ (|obsD obs 1| + 4 ^ 8) * (56 * 4 ^ 6) := mul_le_mul
              ((abs_sub _ _).trans (add_le_add le_rfl (by rwa [abs_of_nonneg hb_nn])))
              hb'' (abs_nonneg _) (by positivity)
          _ = (|obsD obs 1| + 65536) * 229376 := by norm_num
      refine (abs_add_le _ _).trans ?_; dsimp only [C']; linarith
    exact norm_matCLM_le_of_bounds h00 h01 h01 h11

private lemma w_hessMat_eq {γStar : EuclideanSpace ℝ (Fin 2)}
    (hγ : γStar ∈ stationarySet wModel (gpmMu 2) wGamma) :
    hessMat wModel (gpmMu 2) γStar = ceH := by
  rw [w_stationarySet_eq, mem_segSet2D_iff] at hγ
  have hsq : (γStar 1) ^ 2 ≤ 1 := by
    simpa using (sq_le_sq_iff_abs (by norm_num : (0 : ℝ) ≤ 1)).mpr hγ.2
  have hclm (obs : PerturbTrainingObs 2 2 1 1) :
      wPsi' γStar obs = Matrix.toEuclideanCLM (𝕜 := ℝ) ceH := by
    ext v i
    have hpsi : wPsi' γStar obs = matCLM (-1) 0 0 0 := by
      simp [wPsi', bump4_eq_zero hsq, bump4Deriv_eq_zero hsq, bump4Deriv2_eq_zero hsq]
    rw [hpsi, matCLM_apply, Matrix.toEuclideanCLM_apply, Matrix.toLpLin_apply]
    fin_cases i <;> simp [ceH_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hpop : popHessian wModel (gpmMu 2) γStar = Matrix.toEuclideanCLM (𝕜 := ℝ) ceH := by
    rw [popHessian_def]
    simp_rw [fun obs ↦ (w_sampleScoreDiff_hasFDerivAt γStar obs).fderiv, hclm]
    simp
  rw [hessMat_def, hpop, (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm_apply_apply]

private lemma w_assHessian : AssHessian wModel (gpmMu 2) wGamma ceQ :=
  ce_assHessian_of wModel (gpmMu 2) wGamma wGamma0 1 1 w_assSmoothJ w_stationarySet_eq
    fun _ h ↦ w_hessMat_eq h

private lemma w_assVariance : AssVariance wModel (gpmMu 2) wGamma ceQ !![2] := by
  rw [assVariance_iff]
  refine ⟨posDef_two_mat, fun γStar hγStar ↦ ?_⟩
  have hγ_mem : γStar ∈ wGamma := by
    rw [w_stationarySet_eq, mem_segSet2D_iff] at hγStar
    exact mem_boxSet2D_iff.mpr ⟨by simp [hγStar.1], by linarith [hγStar.2]⟩
  have hL2 : MemLp (sampleScoreDiff wModel γStar) 2 (gpmMu 2) := w_memLp_score γStar
  refine ⟨hL2, ?_⟩
  rw [w_stationarySet_eq, mem_segSet2D_iff] at hγStar
  have hsq : (γStar 1) ^ 2 ≤ 1 := by
    simpa using (sq_le_sq_iff_abs (by norm_num : (0 : ℝ) ≤ 1)).mpr hγStar.2
  ext i j; fin_cases i; fin_cases j
  change (ceQᵀ * TauCeti.covMatrix ((gpmMu 2).map (sampleScoreDiff wModel γStar)) * ceQ) 0 0 =
    (!![(2 : ℝ)]) 0 0
  have hmat :
      (ceQᵀ * TauCeti.covMatrix ((gpmMu 2).map (sampleScoreDiff wModel γStar)) * ceQ) 0 0 =
        TauCeti.covMatrix ((gpmMu 2).map (sampleScoreDiff wModel γStar)) 0 0 := by
    simp [ceQ_def, Matrix.mul_apply, Fin.sum_univ_two]
  rw [hmat, TauCeti.covMatrix_apply]
  let proj0 : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ z.ofLp 0
  have hp0 : AEStronglyMeasurable proj0 ((gpmMu 2).map (sampleScoreDiff wModel γStar)) :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.aestronglyMeasurable
  rw [covariance_map hp0 hp0 (w_measurable_score γStar).aemeasurable]
  let g : PerturbTrainingObs 2 2 1 1 → ℝ := fun obs ↦ (sampleScoreDiff wModel γStar obs).ofLp 0
  have hg_meas : Measurable g :=
    (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.measurable.comp (w_measurable_score γStar)
  have hg_eq : g = fun obs ↦ √2 * (obsD obs 0 / √2) := by
    ext obs; dsimp only [g]
    rw [w_sampleScoreDiff_eq, WithLp.ofLp_toLp, Matrix.cons_val_zero, hγStar.1, sub_self,
      sub_zero, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))]
  have hlaw_g : HasLaw g (gaussianReal 0 2) (gpmMu 2) := by
    rw [hg_eq]
    have hmul := gaussianReal_const_mul (hasLaw_obsD_div_sqrt2 2 0) √2
    convert hmul using 2
    · rw [mul_zero]
    · ext; simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  change cov[g, g; gpmMu 2] = _
  rw [covariance_self hg_meas.aemeasurable]
  change Var[id ∘ g; gpmMu 2] = _
  rw [← variance_map aemeasurable_id hlaw_g.aemeasurable, hlaw_g.map_eq,
    variance_id_gaussianReal]
  norm_num

private def wZbar (n : ℕ) (ω : ℕ → GPMOmega 2) : ℝ := xBar (gpmB 2 0) n ω

private def wEst (n : ℕ) (ω : ℕ → GPMOmega 2) : EuclideanSpace ℝ (Fin 2) :=
  if |√2 * wZbar n ω| ≤ 2 then WithLp.toLp 2 ![1 + √2 * wZbar n ω, 0] else wStar0

private lemma wEst_mem (n : ℕ) (ω : ℕ → GPMOmega 2) : wEst n ω ∈ wGamma := by
  dsimp only [wEst]; rw [mem_boxSet2D_iff]; split_ifs with h
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, add_sub_cancel_left, abs_zero]
    exact ⟨h, by norm_num⟩
  · simp

private lemma wEst_measurable (n : ℕ) : Measurable (wEst n) := by
  have hz : Measurable (wZbar n) := measurable_xBar (measurable_gpmB 2 0) n
  have hsz : Measurable (fun ω ↦ √2 * wZbar n ω) := measurable_const.mul hz
  have hsz_abs := continuous_abs.measurable.comp hsz
  rw [show wEst n = fun ω ↦ if |√2 * wZbar n ω| ≤ 2 then (1 + √2 * wZbar n ω) • e₀ else wStar0
    from funext fun ω ↦ by
      dsimp only [wEst]; split_ifs
      · ext i; fin_cases i <;> simp [e₀_def]
      · rfl]
  exact ((hsz.const_add 1).smul_const e₀).piecewise
    (measurableSet_le hsz_abs measurable_const) measurable_const

private lemma wEst_convexProj_eq (n : ℕ) (ω : ℕ → GPMOmega 2) :
    Optimization.convexProj (stationarySet wModel (gpmMu 2) wGamma) (wEst n ω) = wStar0 := by
  have hne : (stationarySet wModel (gpmMu 2) wGamma).Nonempty := by
    rw [w_stationarySet_eq]; exact ⟨wStar0, by simp [wStar0]⟩
  have hclosed : IsClosed (stationarySet wModel (gpmMu 2) wGamma) :=
    (assHessian_iff.mp w_assHessian).1
  have hconv : Convex ℝ (stationarySet wModel (gpmMu 2) wGamma) :=
    (assHessian_iff.mp w_assHessian).2.1
  symm
  rw [Optimization.eq_convexProj_iff_inner_le_zero hne hclosed hconv]
  refine ⟨?_, fun γStar hγStar ↦ ?_⟩
  · rw [w_stationarySet_eq, mem_segSet2D_iff]; simp
  · rw [w_stationarySet_eq, mem_segSet2D_iff] at hγStar
    have hdiff : ⟪wEst n ω - wStar0, γStar - wStar0⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      have hw1 : wEst n ω 1 = 0 := by dsimp only [wEst]; split_ifs <;> simp
      simp [wStar0, hγStar.1, hw1]
    exact hdiff.le

private lemma wEst_empEq_eq_zero_of_abs_le {n : ℕ} {ω : ℕ → GPMOmega 2}
    (hle : |√2 * wZbar n ω| ≤ 2) :
    empiricalEstimatingEq wModel (wEst n ω) (fun i : Fin n ↦ gpmZ 2 i.1 ω) = 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [empiricalEstimatingEq_def]
  · have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
    have havg0 : (n : ℝ)⁻¹ * ∑ i : Fin n, obsD (gpmZ 2 i.1 ω) 0 = √2 * wZbar n ω := by
      have hterm (i : Fin n) : obsD (gpmZ 2 i.1 ω) 0 = √2 * gpmB 2 0 i.1 ω := by
        rw [gpmB_def, mul_div_cancel₀ _ (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))]
      simp_rw [hterm, ← Finset.mul_sum, wZbar, xBar_def]; ring
    have hemp (γ : EuclideanSpace ℝ (Fin 2)) :
        empiricalEstimatingEq wModel γ (fun i : Fin n ↦ gpmZ 2 i.1 ω) =
          WithLp.toLp 2 ![
            √2 * wZbar n ω - (γ 0 - 1),
            ((n : ℝ)⁻¹ * ∑ i : Fin n, (obsD (gpmZ 2 i.1 ω) 1 - bump4 1 (γ 1))) *
              bump4Deriv 1 (γ 1)] := by
      rw [empiricalEstimatingEq_def]
      simp_rw [w_sampleScoreDiff_eq]
      rw [inv_nsmul_sum_toLp2]
      ext j; fin_cases j <;> dsimp
      · have hsum0 : ∑ i : Fin n, (obsD (gpmZ 2 i.1 ω) 0 - (γ 0 - 1)) =
            (∑ i : Fin n, obsD (gpmZ 2 i.1 ω) 0) - (n : ℝ) * (γ 0 - 1) := by
          simp [Finset.sum_sub_distrib]; ring
        rw [hsum0, mul_sub, inv_mul_cancel_left₀ hn_ne, havg0]
      · simp only [← Finset.sum_mul, mul_assoc]
    rw [hemp]; dsimp only [wEst]; simp only [hle, ↓reduceIte]
    ext j; fin_cases j <;> simp [bump4Deriv_eq_zero (rSq := 1) (t := 0) (by norm_num)]

/-- **Active 2D non-vacuity witness for over-parameterized asymptotics**:
constructs a normalized Gaussian `ContinuousPerturbModel` on `ℝ²` (`d = 2`, `r₀ = 1`) with i.i.d.
observation process `(gpmP 2, gpmZ 2, gpmMu 2)` satisfying `HasPerturbedDGP` across the entire
non-singleton stationary segment `Γ* = {1} × [-1, 1] ⊆ interior Γ`, rank-1 Hessian `ceH`, non-zero
identifiable component `g* = ![1]`, reduced Hessian `H* = !![-1]`, reduced variance `Σ̃ = !![2]`,
and an estimator `γ̂_n ∈ Γ` jointly satisfying every hypothesis and conclusion of
`overparametrized_convergence_rate`, `overparametrized_asymptotic_normality`,
`overparametrized_asymptotic_normality_of_score_invariant`, and
`overparametrized_asymptotic_normality_of_fast_opt`. -/
theorem exists_overparametrized_asymptotics_witness.{u} :
    ∃ (M : ContinuousPerturbModel (EuclideanSpace ℝ (Fin 2)) ℝ ℝ 2 2 1 1)
      (μ : Measure (PerturbTrainingObs 2 2 1 1))
      (Γ Γ₀ : Set (EuclideanSpace ℝ (Fin 2))) (Q : Matrix (Fin 2) (Fin 1) ℝ)
      (HStar SigmaTilde : Matrix (Fin 1) (Fin 1) ℝ) (gStar : Fin 1 → ℝ)
      (P : Measure (ℕ → GPMOmega 2))
      (Z : ℕ → (ℕ → GPMOmega 2) → PerturbTrainingObs 2 2 1 1)
      (γ_hat : ℕ → (ℕ → GPMOmega 2) → EuclideanSpace ℝ (Fin 2)),
      IsProbabilityMeasure μ ∧
      ∃ (_ : IsProbabilityMeasure P),
      (stationarySet M μ Γ).Nonempty ∧ AssHessian M μ Γ Q ∧
      (∃ γ₁ ∈ stationarySet M μ Γ, ∃ γ₂ ∈ stationarySet M μ Γ, γ₁ ≠ γ₂) ∧
      gStar ≠ 0 ∧
      (∀ γStar ∈ stationarySet M μ Γ, (hessMat M μ γStar).rank = 1) ∧
      AssCompact M μ Γ ∧ AssSmoothJ M μ Γ Γ₀ ∧ AssVariance M μ Γ Q SigmaTilde ∧
      HStar = !![-1] ∧ SigmaTilde = !![2] ∧ gStar = ![1] ∧
      (∀ γStar ∈ stationarySet M μ Γ, (hessMat M μ γStar).IsSymm) ∧
      (∀ γStar ∈ stationarySet M μ Γ, (1 - Q * Qᵀ) * hessMat M μ γStar = 0) ∧
      (∀ γStar ∈ stationarySet M μ Γ, Qᵀ * hessMat M μ γStar * Q = HStar) ∧
      (∀ γStar ∈ stationarySet M μ Γ, Qᵀ *ᵥ γStar.ofLp = gStar) ∧
      (∀ γ₁ ∈ stationarySet M μ Γ, ∀ γ₂ ∈ stationarySet M μ Γ, ∀ obs,
        Qᵀ *ᵥ (sampleScoreDiff M γ₁ obs).ofLp = Qᵀ *ᵥ (sampleScoreDiff M γ₂ obs).ofLp) ∧
      iIndepFun Z P ∧ (∀ i, IdentDistrib (Z i) (Z 0) P P) ∧ P.map (Z 0) = μ ∧
      (∀ γStar ∈ stationarySet M μ Γ, ∀ n : ℕ,
        HasPerturbedDGP M γStar P (fun i : Fin n ↦ Z i.1)) ∧
      (∀ n ω, γ_hat n ω ∈ Γ) ∧ (∀ n, Measurable (γ_hat n)) ∧
      (∀ n ω, γ_hat n ω - Optimization.convexProj (stationarySet M μ Γ) (γ_hat n ω) ∈
        LinearMap.range Q.toEuclideanLin) ∧
      (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω |
        ε ≤ paramSetDist (γ_hat n ω) (stationarySet M μ Γ)}) atTop (𝓝 0)) ∧
      (∃ γStar₀ ∈ stationarySet M μ Γ, ∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω |
        ε ≤ dist (Optimization.convexProj (stationarySet M μ Γ) (γ_hat n ω)) γStar₀})
        atTop (𝓝 0)) ∧
      (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤
        √(n : ℝ) * ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖})
        atTop (𝓝 0)) ∧
      (∀ η > 0, ∃ C > 0, ∀ᶠ n : ℕ in atTop, P.real {ω |
        C * ((√(n : ℝ))⁻¹ +
          ‖empiricalEstimatingEq M (γ_hat n ω) (fun i : Fin n ↦ Z i.1 ω)‖) ≤
          paramSetDist (γ_hat n ω) (stationarySet M μ Γ)} < η) ∧
      (∀ {Ω' : Type u} [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
        {W : Ω' → EuclideanSpace ℝ (Fin 1)},
        HasLaw W (multivariateGaussian 0 (HStar⁻¹ * SigmaTilde * HStar⁻¹.transpose)) P' →
        TendstoInDistribution (fun (n : ℕ) ω ↦
            √(n : ℝ) • (Qᵀ.toEuclideanLin (γ_hat n ω) - WithLp.toLp 2 gStar))
          atTop W (fun _ ↦ P) P') ∧
      (∃ Z_lin R_opt R_rem : ℕ → (ℕ → GPMOmega 2) → EuclideanSpace ℝ (Fin 1),
        (∀ (n : ℕ) ω, √(n : ℝ) • (Qᵀ.toEuclideanLin (γ_hat n ω) - WithLp.toLp 2 gStar) =
          Z_lin n ω + R_opt n ω + R_rem n ω) ∧
        (∀ ε > 0, Tendsto (fun n : ℕ ↦ P.real {ω | ε ≤ ‖R_rem n ω‖}) atTop (𝓝 0))) := by
  have hstat_ne : (stationarySet wModel (gpmMu 2) wGamma).Nonempty := by
    rw [w_stationarySet_eq]; exact ⟨wStar0, by simp [wStar0]⟩
  have hw0_mem : wStar0 ∈ stationarySet wModel (gpmMu 2) wGamma := by
    rw [w_stationarySet_eq]; simp [wStar0]
  have hw1_mem : wStar1 ∈ stationarySet wModel (gpmMu 2) wGamma := by
    rw [w_stationarySet_eq]; simp [wStar1]
  have hw_ne : wStar0 ≠ wStar1 := fun h ↦ by
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h
    simp at h1
  have hinv : ∀ γ₁ ∈ stationarySet wModel (gpmMu 2) wGamma,
      ∀ γ₂ ∈ stationarySet wModel (gpmMu 2) wGamma, ∀ obs,
        ceQᵀ *ᵥ (sampleScoreDiff wModel γ₁ obs).ofLp =
          ceQᵀ *ᵥ (sampleScoreDiff wModel γ₂ obs).ofLp := fun γ₁ h₁ γ₂ h₂ obs ↦ by
    rw [w_stationarySet_eq, mem_segSet2D_iff] at h₁ h₂
    ext i; fin_cases i
    simp [ceQ_def, w_sampleScoreDiff_eq, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h₁.1, h₂.1]
  have hdgp : ∀ γStar ∈ stationarySet wModel (gpmMu 2) wGamma, ∀ n : ℕ,
      HasPerturbedDGP wModel γStar (gpmP 2) (fun i : Fin n ↦ gpmZ 2 i.1) := fun γStar hγStar n ↦ by
    rw [w_stationarySet_eq, mem_segSet2D_iff] at hγStar
    have hsq : (γStar 1) ^ 2 ≤ 1 := by
      simpa using (sq_le_sq_iff_abs (by norm_num : (0 : ℝ) ≤ 1)).mpr hγStar.2
    refine gp_hasPerturbedDGP w_hm_fderiv w_hm_cont γStar (fun j ↦ ?_) n
    fin_cases j
    · simp [wM, hγStar.1]
    · simp [wM, bump4_eq_zero hsq]
  have htail : Tendsto (fun n : ℕ ↦ (gpmP 2).real {ω | 2 < |√2 * wZbar n ω|}) atTop (𝓝 0) := by
    have heq : (fun n : ℕ ↦ (gpmP 2).real {ω | 2 < |√2 * wZbar n ω|}) =
        fun n ↦ (gpmP 2).real {ω | √2 < |wZbar n ω|} := by
      ext n; congr 2; ext ω
      rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 2)]
      constructor <;> intro h
      · by_contra! hle
        have hmul := mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg 2)
        rw [Real.mul_self_sqrt (by norm_num)] at hmul
        linarith
      · calc (2 : ℝ) = √2 * √2 := (Real.mul_self_sqrt (by norm_num)).symm
          _ < √2 * |wZbar n ω| := mul_lt_mul_of_pos_left h (Real.sqrt_pos.mpr (by norm_num))
    rw [heq]
    exact squeeze_zero (fun _ ↦ measureReal_nonneg)
      (fun n ↦ measureReal_mono (fun _ (h : √2 < _) ↦ h.le) (measure_ne_top _ _))
      (tendsto_probReal_abs_xBar_ge (iIndepFun_gpmB 2 0) (measurable_gpmB 2 0)
        (hasLaw_gpmB 2 0) (ε := √2) (Real.sqrt_pos.mpr (by norm_num)))
  have hfast : ∀ ε > 0, Tendsto (fun n : ℕ ↦ (gpmP 2).real {ω | ε ≤ √(n : ℝ) *
      ‖empiricalEstimatingEq wModel (wEst n ω) (fun i : Fin n ↦ gpmZ 2 i.1 ω)‖})
      atTop (𝓝 0) := fun ε hε ↦
    squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono (fun ω hω ↦ by
      by_contra hle; simp only [Set.mem_ofPred_eq, not_lt] at hω hle
      rw [wEst_empEq_eq_zero_of_abs_le hle, norm_zero, mul_zero] at hω; linarith)
      (measure_ne_top (gpmP 2) _)) htail
  have hzero : ∀ c > 0, Tendsto (fun n : ℕ ↦ (gpmP 2).real {ω | c ≤
      ‖empiricalEstimatingEq wModel (wEst n ω) (fun i : Fin n ↦ gpmZ 2 i.1 ω)‖})
      atTop (𝓝 0) := fun c hc ↦
    squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ measureReal_mono (fun ω hω ↦ by
      by_contra hle; simp only [Set.mem_ofPred_eq, not_lt] at hω hle
      rw [wEst_empEq_eq_zero_of_abs_le hle, norm_zero] at hω; linarith)
      (measure_ne_top (gpmP 2) _)) htail
  have hcons : ∀ ε > 0, Tendsto (fun n : ℕ ↦ (gpmP 2).real {ω |
      ε ≤ paramSetDist (wEst n ω) (stationarySet wModel (gpmMu 2) wGamma)}) atTop (𝓝 0) :=
    fun ε hε ↦ (overparametrized_consistency wModel (gpmMu 2) wGamma wGamma0 w_assCompact
      w_assSmoothJ hstat_ne (fun _ _ hij ↦ (gpmZ_indep 2).indepFun hij) (gpmZ_ident 2)
      (gpmZ_map 2 0) wEst wEst_mem hzero ε hε).1
  have hproj_range : ∀ n ω, wEst n ω -
      Optimization.convexProj (stationarySet wModel (gpmMu 2) wGamma) (wEst n ω) ∈
        LinearMap.range ceQ.toEuclideanLin := fun n ω ↦ by
    rw [wEst_convexProj_eq n ω]
    refine ⟨WithLp.toLp 2 (![if |√2 * wZbar n ω| ≤ 2 then √2 * wZbar n ω else 0] : Fin 1 → ℝ), ?_⟩
    dsimp only [wEst]; split_ifs <;> ext i <;> fin_cases i <;>
      simp [ceQ_def, wStar0, Matrix.toLpLin_apply]
  have hproj_tend : Tendsto (fun n : ℕ ↦ (gpmP 2).real {ω | wEst n ω -
      Optimization.convexProj (stationarySet wModel (gpmMu 2) wGamma) (wEst n ω) ∉
        LinearMap.range ceQ.toEuclideanLin}) atTop (𝓝 0) := by
    simp_rw [show ∀ n, {ω | wEst n ω -
        Optimization.convexProj (stationarySet wModel (gpmMu 2) wGamma) (wEst n ω) ∉
          LinearMap.range ceQ.toEuclideanLin} = ∅ from fun n ↦
      Set.eq_empty_of_forall_notMem fun ω h ↦ h (hproj_range n ω), measureReal_empty]
    exact tendsto_const_nhds
  have hstab : ∃ γStar₀ ∈ stationarySet wModel (gpmMu 2) wGamma, ∀ ε > 0,
      Tendsto (fun n : ℕ ↦ (gpmP 2).real {ω | ε ≤ dist
        (Optimization.convexProj (stationarySet wModel (gpmMu 2) wGamma) (wEst n ω)) γStar₀})
        atTop (𝓝 0) := by
    refine ⟨wStar0, hw0_mem, fun ε hε ↦ ?_⟩
    simp_rw [show ∀ n, {ω | ε ≤ dist
        (Optimization.convexProj (stationarySet wModel (gpmMu 2) wGamma) (wEst n ω)) wStar0} = ∅
      from fun n ↦ Set.eq_empty_of_forall_notMem fun ω (h : ε ≤ _) ↦ by
        rw [wEst_convexProj_eq n ω, dist_self] at h; linarith, measureReal_empty]
    exact tendsto_const_nhds
  have hconstH : ∀ γStar ∈ stationarySet wModel (gpmMu 2) wGamma,
      ceQᵀ * hessMat wModel (gpmMu 2) γStar * ceQ = !![-1] := fun _ h ↦ by
    rw [w_hessMat_eq h]; exact ceQ_mul_ceH_mul_ceQ
  have hgStar : ∀ γStar ∈ stationarySet wModel (gpmMu 2) wGamma,
      ceQᵀ *ᵥ γStar.ofLp = ![1] := fun γ h ↦ by
    rw [w_stationarySet_eq, mem_segSet2D_iff] at h
    ext i; fin_cases i; simp [ceQ_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h.1]
  obtain ⟨Z_lin, R_opt, R_rem, _, _, _, hdecomp, _, _, hrem⟩ :=
    overparametrized_asymptotic_normality_of_score_invariant.{0, 0, 0, 0} wModel (gpmMu 2)
      wGamma wGamma0 ceQ !![-1] !![2] ![1] w_assCompact w_assSmoothJ w_assHessian w_assVariance
      hstat_ne hconstH hgStar (gpmZ_indep 2) (gpmZ_ident 2) (gpmZ_map 2 0) wEst
      (fun n ↦ (wEst_measurable n).aemeasurable) hcons hproj_tend hinv
  refine ⟨wModel, gpmMu 2, wGamma, wGamma0, ceQ, !![-1], !![2], ![1], gpmP 2, gpmZ 2, wEst,
    inferInstance, inferInstance, hstat_ne, w_assHessian, ⟨wStar0, hw0_mem, wStar1, hw1_mem, hw_ne⟩,
    fun h ↦ by have h0 := congrFun h 0; norm_num at h0,
    fun _ h ↦ by rw [w_hessMat_eq h, ceH_rank],
    w_assCompact, w_assSmoothJ, w_assVariance, rfl, rfl, rfl,
    fun _ h ↦ by rw [w_hessMat_eq h]; exact ceH_isSymm,
    fun _ h ↦ by rw [w_hessMat_eq h]; exact ceQ_align_ceH, hconstH, hgStar, hinv,
    gpmZ_indep 2, gpmZ_ident 2, gpmZ_map 2 0, hdgp, wEst_mem, wEst_measurable, hproj_range,
    hcons, hstab, hfast,
    overparametrized_convergence_rate_of_tendsto_norm wModel (gpmMu 2) wGamma wGamma0 ceQ !![-1]
      w_assCompact w_assSmoothJ w_assHessian hstat_ne
      (fun _ h ↦ by rw [w_hessMat_eq h]; exact ceH_isSymm)
      (fun _ h ↦ by rw [w_hessMat_eq h]; exact ceQ_align_ceH) hconstH
      (gpmZ_indep 2) (gpmZ_ident 2) (gpmZ_map 2 0) wEst wEst_mem hzero hproj_tend,
    fun {Ω'} _ {P'} _ {W} hW ↦ overparametrized_asymptotic_normality_of_fast_opt.{0, 0, 0, u}
      wModel (gpmMu 2) wGamma wGamma0 ceQ !![-1] !![2] ![1] w_assCompact w_assSmoothJ w_assHessian
      w_assVariance hstat_ne hconstH hgStar (gpmZ_indep 2) (gpmZ_ident 2) (gpmZ_map 2 0)
      (γ_hat := wEst) (fun n ↦ (wEst_measurable n).aemeasurable) hcons hproj_tend hstab hfast hW,
    ⟨Z_lin, R_opt, R_rem, hdecomp, hrem⟩⟩

end OverparametrizedWitness

end Papers.arxiv_2605_13284
