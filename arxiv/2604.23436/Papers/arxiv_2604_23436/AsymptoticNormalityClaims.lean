module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haoxuan Wang, Xinchen Du, Sen Na,
   "Inference of Online Newton Methods with Nesterov's Accelerated Sketching", arXiv:2604.23436
   (v2), https://arxiv.org/abs/2604.23436. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23436.AsymptoticNormalityDecomp

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.Probability.ConditionalExpectation
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Rotated Lyapunov Convergence and Martingale-Array CLT Claim (b)

This module formalizes Appendix B.6 Claim (b) (`appendix.tex:990, 1019–1176`) of Wang–Du–Na
(`arXiv:2604.23436v2`), proved under standard Lean axioms:

1. `rotated_lyapunov_cov_tendsto`: convergence of the rotated finite-horizon covariance sums
   $\Sigma_t \to \Sigma^\star = \text{lyapunovCov } R \, \Gamma^\star \, C_\varphi \, \varphi$.
2. `tendstoInDistribution_errorTermI2`: $\mathcal{I}_{2,t} \xrightarrow{d} \mathcal{N}(0,
   \Sigma^\star)$ via the multivariate Hall–Heyde martingale array CLT.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2604_23436

section ClaimB

private lemma succ_stepSize_perturbation_max_rec {d_seq ε_seq : ℕ → ℝ} {C_φ φ c τ_δ δ : ℝ}
    (hCφ : 0 < C_φ) (hc : 0 < c) (hτδ : 0 ≤ c * τ_δ - δ) {k₁ k : ℕ}
    (hca1 : c * stepSize C_φ φ (k + 1) ≤ 1)
    (hrat : 1 / 2 < stepSize C_φ φ (k + 1) / stepSize C_φ φ k) (hεk_le : ε_seq k ≤ δ)
    (hstep : d_seq (k - k₁ + 1) ≤ (1 - c * stepSize C_φ φ (k + 1)) * d_seq (k - k₁) +
      stepSize C_φ φ (k + 1) * ε_seq k) :
    max (d_seq (k - k₁ + 1) - τ_δ) 0 ≤
      (1 - (c / 2) * stepSize C_φ φ k) * max (d_seq (k - k₁) - τ_δ) 0 +
        0 * (stepSize C_φ φ k) ^ 2 := by
  set j := k - k₁; set u_j : ℝ := max (d_seq j - τ_δ) 0; have hu_nn : 0 ≤ u_j := le_max_right _ _
  have h1ca_nn : 0 ≤ 1 - c * stepSize C_φ φ (k + 1) := sub_nonneg.mpr hca1
  have hbranch : d_seq (j + 1) - τ_δ ≤ (1 - c * stepSize C_φ φ (k + 1)) * u_j := by
    have h1 := mul_le_mul_of_nonneg_left
      (by linarith [le_max_left (d_seq j - τ_δ) 0] : d_seq j ≤ u_j + τ_δ) h1ca_nn
    have h2 := mul_le_mul_of_nonneg_left hεk_le (stepSize_nonneg (φ := φ) hCφ.le (k + 1))
    calc d_seq (j + 1) - τ_δ
        ≤ (1 - c * stepSize C_φ φ (k + 1)) * (u_j + τ_δ) +
            stepSize C_φ φ (k + 1) * δ - τ_δ := by linarith [hstep, h1, h2]
      _ = (1 - c * stepSize C_φ φ (k + 1)) * u_j - stepSize C_φ φ (k + 1) * (c * τ_δ - δ) := by
          ring
      _ ≤ (1 - c * stepSize C_φ φ (k + 1)) * u_j :=
          sub_le_self _ (mul_nonneg (stepSize_nonneg (φ := φ) hCφ.le (k + 1)) hτδ)
  have hk_pos : 0 < stepSize C_φ φ k := stepSize_pos hCφ k
  have hm : (1 / 2) * stepSize C_φ φ k < stepSize C_φ φ (k + 1) := by
    have h := mul_lt_mul_of_pos_right hrat hk_pos; rwa [div_mul_cancel₀ _ hk_pos.ne'] at h
  have hcm : (c / 2) * stepSize C_φ φ k ≤ c * stepSize C_φ φ (k + 1) := by nlinarith
  rw [zero_mul, add_zero]
  exact max_le (hbranch.trans (mul_le_mul_of_nonneg_right (by linarith) hu_nn))
    (mul_nonneg (sub_nonneg.mpr (hcm.trans hca1)) hu_nn)

private lemma tendsto_zero_of_succ_stepSize_perturbation {d_seq ε_seq : ℕ → ℝ} {C_φ φ c : ℝ}
    (k₁ : ℕ) (hd_nn : ∀ k, 0 ≤ d_seq k) (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1)
    (hc : 0 < c) (hε : Tendsto (fun k ↦ ε_seq (k + k₁)) atTop (𝓝 0))
    (hrec : ∀ k, c * stepSize C_φ φ (k + k₁ + 1) ≤ 1 →
      d_seq (k + 1) ≤ (1 - c * stepSize C_φ φ (k + k₁ + 1)) * d_seq k +
        stepSize C_φ φ (k + k₁ + 1) * ε_seq (k + k₁)) :
    Tendsto d_seq atTop (𝓝 0) := by
  let a := stepSize C_φ φ
  have hrat_inv : Tendsto (fun k ↦ a (k + k₁ + 1) / a (k + k₁)) atTop (𝓝 1) := by
    have h1 := ((stepSize_ratio_tendsto_one (φ := φ) hCφ.ne').inv₀ one_ne_zero).comp
      (tendsto_add_atTop_nat k₁)
    rw [inv_one] at h1
    exact h1.congr fun k ↦ by dsimp only [Function.comp_def, a]; exact inv_div _ _
  have ha_zero : Tendsto (fun k ↦ c * a (k + k₁ + 1)) atTop (𝓝 0) := by
    have h1 := ((stepSize_tendsto_zero (C_φ := C_φ) (φ := φ) (by linarith)).comp
      (tendsto_add_atTop_nat (k₁ + 1))).const_mul c
    rw [mul_zero] at h1
    exact h1.congr fun k ↦ by dsimp only [Function.comp_def, a]; rw [add_assoc]
  rw [Metric.tendsto_nhds]; intro ε hε_pos
  set δ : ℝ := (c / 4) * ε; set τ_δ : ℝ := ε / 2
  have hcτ : 0 ≤ c * τ_δ - δ := by dsimp [τ_δ, δ]; nlinarith
  obtain ⟨k₀, hk₀⟩ := ((ha_zero.eventually (gt_mem_nhds zero_lt_one)).and
    ((hrat_inv.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      ((Metric.tendsto_nhds.mp hε) δ (by positivity)))).exists_forall_of_atTop
  let u : ℕ → ℝ := fun k ↦ max (d_seq k - τ_δ) 0
  let v : ℕ → ℝ := fun k ↦ if k < k₁ then 0 else u (k - k₁)
  have hv_nn : ∀ k, 0 ≤ v k := fun k ↦ by dsimp [v]; split_ifs; exacts [le_rfl, le_max_right _ _]
  have hv_rec : ∀ k ≥ k₀ + k₁, v (k + 1) ≤ (1 - (c / 2) * a k) * v k + 0 * a k ^ 2 := fun k hk ↦ by
    have hk_ge : k₁ ≤ k := (Nat.le_add_left k₁ k₀).trans hk
    dsimp only [v]; split_ifs with h1 h2 <;> try omega
    rw [show k + 1 - k₁ = k - k₁ + 1 by omega]; set j := k - k₁
    have hkj : j + k₁ = k := Nat.sub_add_cancel hk_ge
    obtain ⟨hca, hrat, hεk⟩ := hk₀ j (by omega); rw [hkj] at hca hrat hεk
    have hεk_le : ε_seq k ≤ δ := (le_abs_self _).trans
      (by simpa [Real.dist_eq, Function.comp_def, hkj] using hεk : |ε_seq k| < δ).le
    have hstep := hrec j (hkj.symm ▸ hca.le); rw [hkj] at hstep
    exact succ_stepSize_perturbation_max_rec hCφ hc hcτ hca.le hrat hεk_le hstep
  obtain ⟨hv_zero, _⟩ := tendsto_zero_of_stepSize_rec hv_nn hCφ hφ1 hφ2 (half_pos hc) le_rfl hv_rec
  have hu_zero : Tendsto u atTop (𝓝 0) :=
    (hv_zero.comp (tendsto_add_atTop_nat k₁)).congr' (Eventually.of_forall fun j ↦ by
      dsimp only [Function.comp_def, v]; split_ifs <;> [omega; (congr 1; omega)])
  filter_upwards [(Metric.tendsto_nhds.mp hu_zero) τ_δ (half_pos hε_pos)] with k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd_nn k)]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (le_max_right _ _)] at hk; dsimp only [u, τ_δ] at hk
  linarith [le_max_left (d_seq k - ε / 2) 0]

private lemma continuous_vecMulVec_ofLp {d : ℕ} :
    Continuous (fun v : EuclideanSpace ℝ (Fin d) ↦ Matrix.vecMulVec v.ofLp v.ofLp) :=
  continuous_pi fun p ↦ continuous_pi fun q ↦
    ((continuous_apply p).comp (PiLp.continuous_ofLp 2 _)).mul
      ((continuous_apply q).comp (PiLp.continuous_ofLp 2 _))

private lemma l2_opNorm_vecMulVec_le' {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ‖Matrix.vecMulVec v.ofLp v.ofLp‖ ≤ ‖v‖ ^ 2 := by
  rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _) fun w ↦ ?_
  have hm : (Matrix.vecMulVec v.ofLp v.ofLp).toEuclideanLin w = ⟪v, w⟫_ℝ • v := by
    apply WithLp.ofLp_injective 2; ext i
    change (Matrix.vecMulVec v.ofLp v.ofLp *ᵥ w.ofLp) i = (⟪v, w⟫_ℝ • v).ofLp i
    simp only [Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
      EuclideanSpace.inner_eq_star_dotProduct, star_trivial, PiLp.smul_apply, smul_eq_mul]
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  change ‖(Matrix.vecMulVec v.ofLp v.ofLp).toEuclideanLin w‖ ≤ ‖v‖ ^ 2 * ‖w‖
  rw [hm, norm_smul, Real.norm_eq_abs]; nlinarith [abs_real_inner_le_norm v w, norm_nonneg v]

private lemma vecMulVec_smul_conj_eq {d : ℕ} (P_ti : Matrix (Fin d) (Fin d) ℝ) (c_ti : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    Matrix.vecMulVec (c_ti • P_ti.toEuclideanLin v).ofLp
      (c_ti • P_ti.toEuclideanLin v).ofLp =
      (c_ti ^ 2) • (P_ti * Matrix.vecMulVec v.ofLp v.ofLp * P_tiᵀ) := by
  ext p q
  change (c_ti • (P_ti *ᵥ v.ofLp)) p * (c_ti • (P_ti *ᵥ v.ofLp)) q =
    c_ti ^ 2 * (P_ti * Matrix.vecMulVec v.ofLp v.ofLp * P_tiᵀ) p q
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.vecMulVec_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

variable {Ω Ξ : Type*} {m0 : MeasurableSpace Ω} [MeasurableSpace Ξ] {d s τ : ℕ}
  {P : Measure[m0] Ω} {ℱ : Filtration ℕ m0} {μ_ξ : Measure Ξ}
  {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)} {f : EuclideanSpace ℝ (Fin d) → ℝ}
  {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
  {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ}
  {HF : EuclideanSpace ℝ (Fin d) → Ξ → Matrix (Fin d) (Fin d) ℝ}
  {γ_H Υ_H Υ_L q_g C_g1 C_g2 C_H1 C_H2 γ_S Υ_S C_φ φ : ℝ}
  {xStar : EuclideanSpace ℝ (Fin d)} {B₀ : Matrix (Fin d) (Fin d) ℝ}
  {ξ : ℕ → Ω → Ξ} {x g : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
  {H_est B : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} {S : ℕ → Fin τ → Ω → Matrix (Fin d) (Fin s) ℝ}

private lemma condExp_indicator_newtonNoise_props [IsProbabilityMeasure P]
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2) (hq2 : 2 ≤ q_g)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 1)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀s : B₀.IsSymm) (hB₀ : γ_H • 1 ≤ B₀ ∧ B₀ ≤ Υ_H • 1)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ q_g) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    let θ := newtonNoise μ_S τ f x g B S
    let A_ev := noiseCovTruncEvent P ℱ μ_ξ μ_S τ f H F xStar x g B S
    (∀ i, StronglyMeasurable[ℱ (i + 1)] ((A_ev i).indicator (θ i))) ∧
      (∀ i, MemLp ((A_ev i).indicator (θ i)) 2 P) ∧
      (∀ i, P[(A_ev i).indicator (θ i) | ℱ i] =ᵐ[P] 0) ∧
      (∀ i, P[fun ω ↦ Matrix.vecMulVec ((A_ev i).indicator (θ i) ω).ofLp
            ((A_ev i).indicator (θ i) ω).ofLp | ℱ i] =ᵐ[P]
          (A_ev i).indicator (condNewtonNoiseCov P ℱ μ_S τ f x g B S i)) ∧
      (∃ C2_1 > 0, ∃ C2_2 > 0, ∀ i, Integrable (fun ω ↦ ‖θ i ω‖ ^ q_g) P ∧
        P[fun ω ↦ ‖θ i ω‖ ^ q_g | ℱ i] ≤ᵐ[P] fun ω ↦ C2_1 * ‖x i ω - xStar‖ ^ q_g + C2_2) := by
  intro θ A_ev; have : IsProbabilityMeasure μ_S := hSketch.1; have hf := hModel.2.1.1
  have hγH := hf.1; have hΥH := hγH.trans hf.2.1; have hγS := hSketch.2.1
  obtain ⟨hx_meas, hH_meas, hB_meas, hB_bd, _, hx_rq, _, _, _⟩ :=
    trajectory_properties hModel hxStar hGrad hq2 hSketch htraj hB₀s hB₀ hx0
  have hK_half : ∀ t, ∀ᵐ ω ∂P, ‖sketchExpectedMarginalOp μ_S τ (B t ω)‖ ≤ 1 / 2 := fun t ↦ by
    filter_upwards [(hSketch.2.2.2.2.2.2 t).2.2.2.2, hτ_cond t] with ω hZl hτw
    refine (norm_sketchExpectedMarginalOp_le_of_tau_cond (hB_bd t ω).1 hγS hγH hΥH hZl hτ
      hτw).trans ?_
    rw [div_le_div_iff₀ (by positivity) two_pos]; linarith [hf.2.1]
  have hθ_md := isMartingaleDifference_newtonNoise (τ := τ) hf hGrad hSketch hx_meas hB_meas
    hH_meas (fun t ↦ Eventually.of_forall fun ω ↦ (hB_bd t ω).1)
    (fun t ↦ Eventually.of_forall fun ω ↦ (hB_bd t ω).2.1)
  obtain ⟨C2_1, hC21, C2_2, hC22, hθ_q⟩ := condExp_norm_newtonNoise_rpow_le hf hxStar hGrad
    hSketch hx_meas hB_meas (fun t ↦ Eventually.of_forall fun ω ↦ (hB_bd t ω).1)
    (fun t ↦ Eventually.of_forall fun ω ↦ (hB_bd t ω).2.1) hK_half hx_rq
  have hθ_sq : ∀ i, Integrable (fun ω ↦ ‖θ i ω‖ ^ 2) P := fun i ↦
    ((integrable_const (1 : ℝ)).add (hθ_q i).1).mono'
      (((hθ_md.stronglyMeasurable_succ i).mono (ℱ.le (i + 1))).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact sq_le_one_add_rpow (norm_nonneg _) hq2)
  have hA_meas := measurableSet_noiseCovTruncEvent P ℱ μ_ξ μ_S τ f H F xStar x g B S
  have hθ_ind_sm : ∀ i, StronglyMeasurable[ℱ (i + 1)] ((A_ev i).indicator (θ i)) := fun i ↦
    (hθ_md.stronglyMeasurable_succ i).indicator ((ℱ.mono (Nat.le_succ i)) _ (hA_meas i))
  refine ⟨hθ_ind_sm, fun i ↦ (memLp_two_iff_integrable_sq_norm
    ((hθ_ind_sm i).mono (ℱ.le (i + 1))).aestronglyMeasurable).mpr <|
      (hθ_sq i).mono' (((hθ_ind_sm i).mono (ℱ.le (i + 1))).norm.pow 2).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; by_cases hω : ω ∈ A_ev i <;> simp [hω]),
    fun i ↦ by
      classical
      filter_upwards [condExp_indicator (hθ_md.integrable i) (hA_meas i),
        hθ_md.condExp_ae_eq_zero i] with ω hi hz
      rw [hi, Set.indicator_apply]; split_ifs <;> simp [hz], fun i ↦ by
    have hvv_int : Integrable (fun ω ↦ Matrix.vecMulVec (θ i ω).ofLp (θ i ω).ofLp) P :=
      (hθ_sq i).mono' (continuous_vecMulVec_ofLp.comp_aestronglyMeasurable
        ((hθ_md.stronglyMeasurable_succ i).mono (ℱ.le (i + 1))).aestronglyMeasurable)
        (Eventually.of_forall fun ω ↦ l2_opNorm_vecMulVec_le' _)
    have heq : (fun ω ↦ Matrix.vecMulVec ((A_ev i).indicator (θ i) ω).ofLp
          ((A_ev i).indicator (θ i) ω).ofLp) =
        (A_ev i).indicator (fun ω ↦ Matrix.vecMulVec (θ i ω).ofLp (θ i ω).ofLp) := by
      ext ω p q; by_cases hω : ω ∈ A_ev i <;> simp [hω]
    rw [heq, condNewtonNoiseCov_def]; exact condExp_indicator hvv_int (hA_meas i),
    C2_1, hC21, C2_2, hC22, hθ_q⟩

private lemma rotated_lyapunov_cov_entry_tendsto {d : ℕ}
    {R GammaStar U : Matrix (Fin d) (Fin d) ℝ} {eig : Fin d → ℝ}
    {C_φ φ C_bd M_Sigma : ℝ} (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1)
    (hCbd_nn : 0 ≤ C_bd) (hMSigma_nn : 0 ≤ M_Sigma) (hR_symm : R.IsSymm)
    (hU1 : U * Uᵀ = 1) (hU2 : Uᵀ * U = 1) (hdiag : Uᵀ * R * U = Matrix.diagonal eig)
    (hRζ_pd : (R - lyapunovZeta C_φ φ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef)
    (heig_gt_ζ : ∀ p : Fin d, lyapunovZeta C_φ φ < eig p)
    {Gamma_ind covSum : ℕ → Matrix (Fin d) (Fin d) ℝ}
    (hcovSum_bd : ∀ t ≥ 1, ‖covSum t‖ ≤ C_bd * M_Sigma)
    (hGamma_ind_lim : Tendsto Gamma_ind atTop (𝓝 GammaStar))
    (hcovSum_rec : ∀ k : ℕ, 1 ≤ k → stepSize C_φ φ k • covSum (k + 1) =
      (stepSize C_φ φ k) ^ 2 • Gamma_ind k +
      stepSize C_φ φ (k - 1) • ((1 - stepSize C_φ φ k • R) * covSum k *
        (1 - stepSize C_φ φ k • R)ᵀ)) (p q : Fin d) :
    Tendsto (fun t ↦ (Uᵀ * covSum t * U) p q) atTop
      (𝓝 ((Uᵀ * lyapunovCov R GammaStar C_φ φ * U) p q)) := by
  let SigmaStar := lyapunovCov R GammaStar C_φ φ
  let t_star := Uᵀ * SigmaStar * U; let g_star := Uᵀ * GammaStar * U
  let g_seq : ℕ → Matrix (Fin d) (Fin d) ℝ := fun k ↦ Uᵀ * Gamma_ind k * U
  let t_seq : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ Uᵀ * covSum t * U
  have hU_norm : ‖U‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_def]; refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    have hnorm_sq : ‖U.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      have hdot : (U *ᵥ v.ofLp) ⬝ᵥ (U *ᵥ v.ofLp) = v.ofLp ⬝ᵥ v.ofLp := by
        rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hU2, vecMul_one]
      simpa [dotProduct, sq] using hdot
    rw [one_mul]; exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq.le
  have hUt_bd : ∀ t ≥ 1, ‖t_seq t‖ ≤ C_bd * M_Sigma := fun t ht ↦ by
    have hUt : ‖Uᵀ‖ ≤ 1 := by
      simpa [conjTranspose_eq_transpose_of_trivial] using
        (Matrix.l2_opNorm_conjTranspose U).le.trans hU_norm
    exact ((norm_mul_le _ _).trans (mul_le_mul ((norm_mul_le _ _).trans
      (mul_le_mul hUt (hcovSum_bd t ht) (norm_nonneg _) zero_le_one)) hU_norm (norm_nonneg _)
        (by positivity))).trans_eq (by ring)
  have hg_lim : Tendsto (fun k ↦ g_seq k p q) atTop (𝓝 (g_star p q)) :=
    (((continuous_apply q).comp ((continuous_apply p).comp
      (((continuous_const (y := Uᵀ)).matrix_mul continuous_id).matrix_mul
        (continuous_const (y := U))))).tendsto GammaStar).comp hGamma_ind_lim
  have hstar_pq : t_star p q = g_star p q / (eig p + eig q - 2 * lyapunovZeta C_φ φ) :=
    lyapunovCov_hadamard_entry hRζ_pd hU1 hU2 hdiag heig_gt_ζ p q
  set c_pq : ℝ := eig p + eig q - 2 * lyapunovZeta C_φ φ
  have hc_pos : 0 < c_pq := by dsimp only [c_pq]; linarith [heig_gt_ζ p, heig_gt_ζ q]
  have hconj_step : ∀ k : ℕ, 1 ≤ k → stepSize C_φ φ k * t_seq (k + 1) p q =
      (stepSize C_φ φ k) ^ 2 * g_seq k p q + stepSize C_φ φ (k - 1) *
        ((1 - stepSize C_φ φ k * eig p) * (1 - stepSize C_φ φ k * eig q)) * t_seq k p q :=
    fun k hk ↦ by
      have h1 := congrArg (fun M ↦ (Uᵀ * M * U) p q) (hcovSum_rec k hk)
      have hA_conj : Uᵀ * (1 - stepSize C_φ φ k • R) * U =
          Matrix.diagonal (fun i ↦ 1 - stepSize C_φ φ k * eig i) := by
        rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU2, Matrix.mul_smul,
          Matrix.smul_mul, hdiag]; ext i j; by_cases hij : i = j <;> simp [hij]
      have hB_conj : Uᵀ * (1 - stepSize C_φ φ k • R)ᵀ * U =
          Matrix.diagonal (fun i ↦ 1 - stepSize C_φ φ k * eig i) := by
        rw [transpose_sub, transpose_one, transpose_smul, hR_symm.eq]; exact hA_conj
      have hmid : Uᵀ * ((1 - stepSize C_φ φ k • R) * covSum k * (1 - stepSize C_φ φ k • R)ᵀ) *
          U = Matrix.diagonal (fun i ↦ 1 - stepSize C_φ φ k * eig i) * t_seq k *
            Matrix.diagonal (fun i ↦ 1 - stepSize C_φ φ k * eig i) := by
        calc Uᵀ * ((1 - stepSize C_φ φ k • R) * covSum k * (1 - stepSize C_φ φ k • R)ᵀ) * U
            = Uᵀ * (1 - stepSize C_φ φ k • R) * (U * Uᵀ) * covSum k * (U * Uᵀ) *
                (1 - stepSize C_φ φ k • R)ᵀ * U := by
              rw [hU1]; simp only [Matrix.mul_one, Matrix.mul_assoc]
          _ = (Uᵀ * (1 - stepSize C_φ φ k • R) * U) * t_seq k *
                (Uᵀ * (1 - stepSize C_φ φ k • R)ᵀ * U) := by simp only [Matrix.mul_assoc, t_seq]
          _ = _ := by rw [hA_conj, hB_conj]
      rw [show (Uᵀ * (stepSize C_φ φ k • covSum (k + 1)) * U) p q =
          stepSize C_φ φ k * t_seq (k + 1) p q by simp [t_seq],
        Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.smul_mul, hmid] at h1
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, smul_eq_mul] at h1
      simpa [g_seq, t_seq, mul_assoc, mul_left_comm, mul_comm] using h1
  let a := stepSize C_φ φ
  let drift : ℕ → ℝ := fun k ↦ (a (k - 1) / a k - 1) / a k
  have hdrift : Tendsto drift atTop (𝓝 (2 * lyapunovZeta C_φ φ)) :=
    ((tendsto_stepSize_ratio_drift hCφ hφ1 hφ2).comp (tendsto_sub_atTop_nat 1)).congr'
      (by filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
          dsimp only [Function.comp_def, drift, a]; rw [Nat.sub_add_cancel hk])
  have hrat_prev : Tendsto (fun k ↦ a (k - 1) / a k) atTop (𝓝 1) :=
    ((stepSize_ratio_tendsto_one (φ := φ) hCφ.ne').comp (tendsto_sub_atTop_nat 1)).congr'
      (by filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
          dsimp only [Function.comp_def, a]; rw [Nat.sub_add_cancel hk])
  let r_η : ℕ → ℝ := fun k ↦ (drift k - 2 * lyapunovZeta C_φ φ) -
    (eig p + eig q) * (a (k - 1) / a k - 1) + (a (k - 1) / a k) * (eig p * eig q) * a k
  let f_η : ℕ → ℝ := fun k ↦ |drift k - 2 * lyapunovZeta C_φ φ| +
    |eig p + eig q| * |a (k - 1) / a k - 1| + (a (k - 1) / a k) * |eig p * eig q| * a k
  let η_seq : ℕ → ℝ := fun k ↦ |g_seq k p q - g_star p q| + f_η k * |t_seq k p q|
  have hdiv_nn : ∀ k, 0 ≤ a (k - 1) / a k := fun k ↦
    div_nonneg (stepSize_nonneg hCφ.le _) (stepSize_nonneg hCφ.le _)
  have hr_le_f : ∀ k, |r_η k| ≤ f_η k := fun k ↦ (abs_add_le _ _).trans
    (add_le_add ((abs_sub _ _).trans (add_le_add le_rfl (abs_mul _ _).le))
      (by rw [abs_mul, abs_mul, abs_of_nonneg (hdiv_nn k), abs_of_pos (stepSize_pos hCφ k)]))
  have hη_lim : Tendsto η_seq atTop (𝓝 0) := by
    have hfac : Tendsto f_η atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ |drift k - 2 * lyapunovZeta C_φ φ|) atTop (𝓝 0) := by
        simpa [Real.dist_eq] using tendsto_iff_dist_tendsto_zero.mp hdrift
      have h2 : Tendsto (fun k ↦ |eig p + eig q| * |a (k - 1) / a k - 1|) atTop (𝓝 0) := by
        simpa only [Real.dist_eq, mul_zero] using
          (tendsto_iff_dist_tendsto_zero.mp hrat_prev).const_mul _
      simpa only [add_zero, mul_zero] using (h1.add h2).add ((hrat_prev.mul_const _).mul
        (stepSize_tendsto_zero (C_φ := C_φ) (φ := φ) (by linarith)))
    have ht2 : Tendsto (fun k ↦ f_η k * |t_seq k p q|) atTop (𝓝 0) := by
      refine squeeze_zero' (Eventually.of_forall fun k ↦ by
        have := stepSize_nonneg (φ := φ) hCφ.le k; have := hdiv_nn k; dsimp only [f_η]; positivity)
        ?_ (by simpa only [zero_mul] using hfac.mul_const (C_bd * M_Sigma))
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with k hk
      have := stepSize_nonneg (φ := φ) hCφ.le k; have := hdiv_nn k
      exact mul_le_mul_of_nonneg_left ((abs_entry_le_opNorm (t_seq k) p q).trans (hUt_bd k hk))
        (by dsimp only [f_η]; positivity)
    simpa only [Real.dist_eq, add_zero] using (tendsto_iff_dist_tendsto_zero.mp hg_lim).add ht2
  have hrat_succ := stepSize_ratio_tendsto_one (φ := φ) hCφ.ne'
  let ε_pq : ℕ → ℝ := fun k ↦
    (a k / a (k + 1)) * η_seq k + |a k / a (k + 1) - 1| * (c_pq * (C_bd * M_Sigma + |t_star p q|))
  have hεpq_lim : Tendsto ε_pq atTop (𝓝 0) := by
    simpa only [Real.dist_eq, one_mul, zero_mul, add_zero] using (hrat_succ.mul hη_lim).add
      ((tendsto_iff_dist_tendsto_zero.mp hrat_succ).mul_const _)
  obtain ⟨k₁, hk₁⟩ := ((((stepSize_tendsto_zero (C_φ := C_φ) (φ := φ) (by linarith)).const_mul
    c_pq).eventually (gt_mem_nhds (by rw [mul_zero]; exact zero_lt_one))).and
    (eventually_ge_atTop (1 : ℕ))).exists_forall_of_atTop
  let d_seq : ℕ → ℝ := fun k ↦ |t_seq (k + k₁) p q - t_star p q|
  have hd_rec : ∀ k, c_pq * a (k + k₁ + 1) ≤ 1 → d_seq (k + 1) ≤
      (1 - c_pq * a (k + k₁ + 1)) * d_seq k + a (k + k₁ + 1) * ε_pq (k + k₁) := fun k hc1 ↦ by
    obtain ⟨_, hk1_idx⟩ := hk₁ (k + k₁) (Nat.le_add_left k₁ k); set m := k + k₁
    have ham_pos : 0 < a m := stepSize_pos hCφ m
    have ham1_pos : 0 < a (m + 1) := stepSize_pos hCφ (m + 1)
    have hdiv : t_seq (m + 1) p q = a m * g_seq m p q +
        (a (m - 1) / a m) * ((1 - a m * eig p) * (1 - a m * eig q)) * t_seq m p q := by
      rw [show t_seq (m + 1) p q = (a m * t_seq (m + 1) p q) / a m from
        (mul_div_cancel_left₀ _ ham_pos.ne').symm, hconj_step m hk1_idx]
      field_simp [ham_pos.ne']; ring
    have hgstar_eq : g_star p q = c_pq * t_star p q := by
      dsimp only [c_pq]; rw [hstar_pq, mul_div_cancel₀ _ hc_pos.ne']
    have hcoef : (a (m - 1) / a m) * ((1 - a m * eig p) * (1 - a m * eig q)) =
        (1 - c_pq * a m) + a m * r_η m := by
      dsimp only [r_η, drift, c_pq]; field_simp [ham_pos.ne']; ring
    have hdiff_id : t_seq (m + 1) p q - t_star p q =
        ((1 - c_pq * a (m + 1)) * (t_seq m p q - t_star p q) -
          (a m - a (m + 1)) * c_pq * (t_seq m p q - t_star p q)) +
          a m * ((g_seq m p q - g_star p q) + r_η m * t_seq m p q) := by
      rw [hdiv, hcoef, hgstar_eq]; ring
    have hsub_le : |a m - a (m + 1)| ≤ a (m + 1) * |a m / a (m + 1) - 1| := by
      rw [show a m - a (m + 1) = a (m + 1) * (a m / a (m + 1) - 1) by field_simp [ham1_pos.ne'],
        abs_mul, abs_of_pos ham1_pos]
    have hrem_le : |(g_seq m p q - g_star p q) + r_η m * t_seq m p q| ≤ η_seq m := by
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hr_le_f m) (abs_nonneg _)
    have hd_bd : d_seq k ≤ C_bd * M_Sigma + |t_star p q| := (abs_sub _ _).trans
      (add_le_add ((abs_entry_le_opNorm (t_seq m) p q).trans (hUt_bd m hk1_idx)) le_rfl)
    have hd_step : d_seq (k + 1) ≤ (1 - c_pq * a (m + 1)) * d_seq k +
        a (m + 1) * ((a m / a (m + 1)) * η_seq m + |a m / a (m + 1) - 1| * c_pq * d_seq k) := by
      dsimp only [d_seq]; rw [show k + 1 + k₁ = m + 1 by omega, hdiff_id]
      have htri := (abs_add_le
        ((1 - c_pq * a (m + 1)) * (t_seq m p q - t_star p q) -
          (a m - a (m + 1)) * c_pq * (t_seq m p q - t_star p q))
        (a m * ((g_seq m p q - g_star p q) + r_η m * t_seq m p q))).trans
        (add_le_add (abs_sub _ _) le_rfl)
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hc1), abs_mul, abs_mul, abs_of_pos hc_pos,
        abs_mul, abs_of_pos ham_pos] at htri
      have h3 : |a m - a (m + 1)| * c_pq * |t_seq m p q - t_star p q| ≤
          a (m + 1) * (|a m / a (m + 1) - 1| * c_pq * |t_seq m p q - t_star p q|) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsub_le hc_pos.le)
          (abs_nonneg _)).trans_eq (by ring)
      have h4 : a m * |(g_seq m p q - g_star p q) + r_η m * t_seq m p q| ≤
          a (m + 1) * ((a m / a (m + 1)) * η_seq m) :=
        (mul_le_mul_of_nonneg_left hrem_le ham_pos.le).trans_eq (by field_simp [ham1_pos.ne'])
      exact (htri.trans (add_le_add (add_le_add le_rfl h3) h4)).trans_eq (by ring)
    have hbd_step : |a m / a (m + 1) - 1| * c_pq * d_seq k ≤
        |a m / a (m + 1) - 1| * (c_pq * (C_bd * M_Sigma + |t_star p q|)) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd_bd hc_pos.le) (abs_nonneg _)
    exact hd_step.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl hbd_step) ham1_pos.le))
  have hd_nn : ∀ k, 0 ≤ d_seq k := fun _ ↦ abs_nonneg _
  have hshift := tendsto_zero_of_succ_stepSize_perturbation k₁ hd_nn hCφ hφ1 hφ2
    hc_pos (hεpq_lim.comp (tendsto_add_atTop_nat k₁)) hd_rec
  have hdiff_zero : Tendsto (fun t ↦ t_seq t p q - t_star p q) atTop (𝓝 0) :=
    ((tendsto_zero_iff_abs_tendsto_zero _).mpr hshift |>.comp (tendsto_sub_atTop_nat k₁)).congr'
      (by filter_upwards [eventually_ge_atTop k₁] with t ht
          dsimp only [Function.comp_def]; rw [Nat.sub_add_cancel ht])
  change Tendsto (fun t ↦ t_seq t p q) atTop (𝓝 (t_star p q))
  simpa only [sub_add_cancel, zero_add] using hdiff_zero.add_const (t_star p q)

/-- Rotated-coordinate convergence of truncated covariance sums to `lyapunovCov R Γs C_φ φ`. -/
theorem rotated_lyapunov_cov_tendsto
    {μ_ξ : Measure Ξ} {μ_S : Measure (Matrix (Fin d) (Fin s) ℝ)}
    {H : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {F : EuclideanSpace ℝ (Fin d) → Ξ → ℝ} {xStar : EuclideanSpace ℝ (Fin d)}
    {C_φ φ lam_m lam_M : ℝ} (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1)
    (hlam_half : 1 / 2 < lam_m) (hlam_le : lam_m ≤ lam_M)
    (hC_harm : φ = 1 → 1 / (2 * lam_m) < C_φ)
    (hR_symm : (1 - sketchExpectedMarginalOp μ_S τ (H xStar)).IsSymm)
    (hR_lo : lam_m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ 1 - sketchExpectedMarginalOp μ_S τ (H xStar))
    (hR_hi : 1 - sketchExpectedMarginalOp μ_S τ (H xStar) ≤ lam_M • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hRζ_pd : ((1 - sketchExpectedMarginalOp μ_S τ (H xStar)) -
      lyapunovZeta C_φ φ • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef)
    {Γ : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} {A_ev : ℕ → Set Ω}
    (hA_iff : ∀ i ω, ω ∈ A_ev i ↔ ‖Γ i ω‖ ≤ max (2 * ‖sketchedNoiseCov μ_ξ μ_S τ H F xStar‖) 1)
    {ω : Ω}
    (hΓ_lim : Tendsto (fun i ↦ Γ i ω) atTop (𝓝 (sketchedNoiseCov μ_ξ μ_S τ H F xStar))) :
    let R := 1 - sketchExpectedMarginalOp μ_S τ (H xStar)
    let Γs := sketchedNoiseCov μ_ξ μ_S τ H F xStar
    let SigmaStar := lyapunovCov R Γs C_φ φ
    let covSum := fun t : ℕ ↦ (1 / stepSize C_φ φ (t - 1)) • ∑ i ∈ Finset.range t,
      (stepSize C_φ φ i) ^ 2 • (stepTransProd (stepSize C_φ φ) R t (i + 1) *
        (A_ev i).indicator (Γ i) ω * (stepTransProd (stepSize C_φ φ) R t (i + 1))ᵀ)
    Tendsto covSum atTop (𝓝 SigmaStar) := by
  intro R Γs SigmaStar covSum
  have hR_herm : R.IsHermitian := isHermitian_iff_isSymm.mpr hR_symm
  let U : Matrix (Fin d) (Fin d) ℝ := (hR_herm.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let eig : Fin d → ℝ := hR_herm.eigenvalues
  have hU1 : U * Uᵀ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_mul_star_self hR_herm.eigenvectorUnitary
  have hU2 : Uᵀ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      Unitary.coe_star_mul_self hR_herm.eigenvectorUnitary
  have hspec : R = U * Matrix.diagonal eig * Uᵀ := by
    simpa [U, eig, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      conjTranspose_eq_transpose_of_trivial] using hR_herm.spectral_theorem
  have hdiag : Uᵀ * R * U = Matrix.diagonal eig := by
    rw [hspec]
    calc Uᵀ * (U * Matrix.diagonal eig * Uᵀ) * U
        = (Uᵀ * U) * Matrix.diagonal eig * (Uᵀ * U) := by simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal eig := by rw [hU2, Matrix.one_mul, Matrix.mul_one]
  have heig_lo : ∀ p : Fin d, lam_m ≤ eig p := fun p ↦ by
    let v : EuclideanSpace ℝ (Fin d) := hR_herm.eigenvectorBasis p
    have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by
      have h1 : ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
        rw [EuclideanSpace.real_norm_sq_eq]; simp [dotProduct, sq]
      rw [← h1, hR_herm.eigenvectorBasis.norm_eq_one p, one_pow]
    have hdot := congrArg (fun w ↦ v.ofLp ⬝ᵥ w) (hR_herm.mulVec_eigenvectorBasis p)
    rw [dotProduct_smul, smul_eq_mul, hv_dot, mul_one] at hdot
    have hlo := (Matrix.le_iff.mp hR_lo).dotProduct_mulVec_nonneg v.ofLp
    rwa [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub, dotProduct_smul,
      smul_eq_mul, hv_dot, mul_one, sub_nonneg, hdot] at hlo
  have hlam_pos : 0 < lam_m := by linarith
  have heig_gt_ζ : ∀ p : Fin d, lyapunovZeta C_φ φ < eig p := fun p ↦ by
    by_cases hφ : φ = 1
    · subst hφ; rw [lyapunovZeta_one]
      have h1 := hC_harm rfl; rw [div_lt_iff₀ (by positivity)] at h1
      exact ((div_lt_iff₀ (by positivity)).mpr (by linarith)).trans_le (heig_lo p)
    · rw [lyapunovZeta_of_ne_one hφ]; exact hlam_pos.trans_le (heig_lo p)
  obtain ⟨M_Sigma, hMSigma_pos, hMSigma⟩ :=
    exists_bound_inv_stepSize_mul_sum_stepSize_sq_mul_norm_stepTransProd_sq
      hCφ hφ1 hφ2 hlam_pos hlam_le hC_harm hR_symm hR_lo hR_hi
  set C_bd : ℝ := max (2 * ‖Γs‖) 1
  have hCbd_nn : 0 ≤ C_bd := le_trans zero_le_one (le_max_right _ _)
  have hcovSum_bd : ∀ t ≥ 1, ‖covSum t‖ ≤ C_bd * M_Sigma := fun t ht ↦ by
    dsimp only [covSum]
    have ha_nn := one_div_nonneg.mpr (stepSize_nonneg (φ := φ) hCφ.le (t - 1))
    rw [norm_smul, Real.norm_of_nonneg ha_nn]
    have hsum_le : ‖∑ i ∈ Finset.range t, (stepSize C_φ φ i) ^ 2 •
        (stepTransProd (stepSize C_φ φ) R t (i + 1) * (A_ev i).indicator (Γ i) ω *
          (stepTransProd (stepSize C_φ φ) R t (i + 1))ᵀ)‖ ≤
        C_bd * ∑ i ∈ Finset.range t,
          (stepSize C_φ φ i) ^ 2 * ‖stepTransProd (stepSize C_φ φ) R t (i + 1)‖ ^ 2 := by
      refine (norm_sum_le _ _).trans ?_; rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_; rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _)]
      have hΓ_i : ‖(A_ev i).indicator (Γ i) ω‖ ≤ C_bd := by
        by_cases hω : ω ∈ A_ev i
        · simp only [Set.indicator_of_mem hω]; exact (hA_iff i ω).mp hω
        · simp [Set.indicator_of_notMem hω, hCbd_nn]
      have htr : ‖(stepTransProd (stepSize C_φ φ) R t (i + 1))ᵀ‖ =
          ‖stepTransProd (stepSize C_φ φ) R t (i + 1)‖ := by
        simpa [conjTranspose_eq_transpose_of_trivial] using
          Matrix.l2_opNorm_conjTranspose (stepTransProd (stepSize C_φ φ) R t (i + 1))
      have hmul : ‖stepTransProd (stepSize C_φ φ) R t (i + 1) * (A_ev i).indicator (Γ i) ω *
          (stepTransProd (stepSize C_φ φ) R t (i + 1))ᵀ‖ ≤
          ‖stepTransProd (stepSize C_φ φ) R t (i + 1)‖ ^ 2 * C_bd :=
        ((norm_mul_le _ _).trans (mul_le_mul (norm_mul_le _ _) htr.le (norm_nonneg _)
          (mul_nonneg (norm_nonneg _) (norm_nonneg _)))).trans
          ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hΓ_i (norm_nonneg _))
            (norm_nonneg _)).trans_eq (by ring))
      exact (mul_le_mul_of_nonneg_left hmul (sq_nonneg _)).trans_eq (by ring)
    exact ((mul_le_mul_of_nonneg_left hsum_le ha_nn).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_left (hMSigma t ht) hCbd_nn)
  have hthr : ‖Γs‖ < C_bd := by
    rcases eq_or_lt_of_le (norm_nonneg Γs) with h0 | hpos
    · exact (h0.symm ▸ zero_lt_one).trans_le (le_max_right _ _)
    · exact (by linarith : ‖Γs‖ < 2 * ‖Γs‖).trans_le (le_max_left _ _)
  have hΓ_ind_lim : Tendsto (fun i ↦ (A_ev i).indicator (Γ i) ω) atTop (𝓝 Γs) := by
    obtain ⟨J, hJ⟩ := (((continuous_norm.tendsto Γs).comp hΓ_lim).eventually
      (gt_mem_nhds hthr)).exists_forall_of_atTop
    refine hΓ_lim.congr' ?_; filter_upwards [eventually_ge_atTop J] with i hi
    rw [Set.indicator_of_mem ((hA_iff i ω).mpr (hJ i hi).le)]
  have hcovSum_rec : ∀ k : ℕ, 1 ≤ k → stepSize C_φ φ k • covSum (k + 1) =
      (stepSize C_φ φ k) ^ 2 • (A_ev k).indicator (Γ k) ω + stepSize C_φ φ (k - 1) •
        ((1 - stepSize C_φ φ k • R) * covSum k * (1 - stepSize C_φ φ k • R)ᵀ) := fun k hk ↦ by
    have hk_pos : 0 < stepSize C_φ φ k := stepSize_pos hCφ k
    have hk1_pos : 0 < stepSize C_φ φ (k - 1) := stepSize_pos hCφ (k - 1)
    have hL : stepSize C_φ φ k • covSum (k + 1) = ∑ i ∈ Finset.range (k + 1),
        (stepSize C_φ φ i) ^ 2 • (stepTransProd (stepSize C_φ φ) R (k + 1) (i + 1) *
          (A_ev i).indicator (Γ i) ω * (stepTransProd (stepSize C_φ φ) R (k + 1) (i + 1))ᵀ) := by
      dsimp only [covSum]
      rw [Nat.add_sub_cancel, smul_smul, mul_one_div_cancel hk_pos.ne', one_smul]
    have hR_sum : stepSize C_φ φ (k - 1) • ((1 - stepSize C_φ φ k • R) * covSum k *
        (1 - stepSize C_φ φ k • R)ᵀ) = ∑ i ∈ Finset.range k, (stepSize C_φ φ i) ^ 2 •
          (stepTransProd (stepSize C_φ φ) R (k + 1) (i + 1) * (A_ev i).indicator (Γ i) ω *
            (stepTransProd (stepSize C_φ φ) R (k + 1) (i + 1))ᵀ) := by
      dsimp only [covSum]
      rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_one_div_cancel hk1_pos.ne', one_smul,
        Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Matrix.mul_smul, Matrix.smul_mul, stepTransProd_succ_of_le (stepSize C_φ φ) R
        (Nat.succ_le_of_lt (Finset.mem_range.mp hi)), transpose_mul]; simp only [Matrix.mul_assoc]
    rw [hL, hR_sum, Finset.sum_range_succ, stepTransProd_self, transpose_one, Matrix.one_mul,
      Matrix.mul_one, add_comm]
  have hmat_rot : Tendsto (fun t ↦ Uᵀ * covSum t * U) atTop (𝓝 (Uᵀ * SigmaStar * U)) :=
    tendsto_pi_nhds.mpr fun p ↦ tendsto_pi_nhds.mpr fun q ↦
      rotated_lyapunov_cov_entry_tendsto hCφ hφ1 hφ2 hCbd_nn hMSigma_pos.le hR_symm hU1 hU2 hdiag
        hRζ_pd heig_gt_ζ hcovSum_bd hΓ_ind_lim hcovSum_rec p q
  have hrot_inv : ∀ M : Matrix (Fin d) (Fin d) ℝ, U * (Uᵀ * M * U) * Uᵀ = M := fun M ↦ by
    calc U * (Uᵀ * M * U) * Uᵀ = (U * Uᵀ) * M * (U * Uᵀ) := by simp only [Matrix.mul_assoc]
      _ = M := by rw [hU1, Matrix.one_mul, Matrix.mul_one]
  have hmat_rec : Tendsto (fun t ↦ U * (Uᵀ * covSum t * U) * Uᵀ) atTop
      (𝓝 (U * (Uᵀ * SigmaStar * U) * Uᵀ)) :=
    (((continuous_const (y := U)).matrix_mul continuous_id).matrix_mul
      (continuous_const (y := Uᵀ))).tendsto (Uᵀ * SigmaStar * U) |>.comp hmat_rot
  rw [hrot_inv SigmaStar] at hmat_rec
  exact hmat_rec.congr' (Eventually.of_forall fun t ↦ hrot_inv (covSum t))

private lemma errorTermI2_condCov_ae {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    {P : Measure[m0] Ω} {ℱ : Filtration ℕ m0} {C_φ φ : ℝ} (hCφ : 0 < C_φ)
    {R Γs : Matrix (Fin d) (Fin d) ℝ} {θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {Γ : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ} {A_ev : ℕ → Set Ω}
    (hθ_L2 : ∀ i, MemLp ((A_ev i).indicator (θ i)) 2 P)
    (hvv_ce : ∀ i, P[fun ω ↦ Matrix.vecMulVec ((A_ev i).indicator (θ i) ω).ofLp
        ((A_ev i).indicator (θ i) ω).ofLp | ℱ i] =ᵐ[P] (A_ev i).indicator (Γ i))
    (hΓ_ae : ∀ᵐ ω ∂P, Tendsto (fun i ↦ Γ i ω) atTop (𝓝 Γs))
    (W : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hW_eq : ∀ t i ω, W t i ω = (stepSize C_φ φ i / Real.sqrt (stepSize C_φ φ (t - 1))) •
      (stepTransProd (stepSize C_φ φ) R t (i + 1)).toEuclideanLin ((A_ev i).indicator (θ i) ω))
    (hrot : ∀ ω, Tendsto (fun i ↦ Γ i ω) atTop (𝓝 Γs) →
      Tendsto (fun t ↦ (1 / stepSize C_φ φ (t - 1)) • ∑ i ∈ Finset.range t,
        (stepSize C_φ φ i) ^ 2 • (stepTransProd (stepSize C_φ φ) R t (i + 1) *
          (A_ev i).indicator (Γ i) ω * (stepTransProd (stepSize C_φ φ) R t (i + 1))ᵀ))
        atTop (𝓝 (lyapunovCov R Γs C_φ φ))) :
    ∀ᵐ ω ∂P, Tendsto (fun t ↦ ∑ i ∈ Finset.range t,
      P[fun ω' ↦ Matrix.vecMulVec (W t i ω').ofLp (W t i ω').ofLp | ℱ i] ω)
      atTop (𝓝 (lyapunovCov R Γs C_φ φ)) := by
  have hpull_all : ∀ t, ∀ i : Fin t, P[fun ω' ↦ Matrix.vecMulVec (W t i.1 ω').ofLp
        (W t i.1 ω').ofLp | ℱ i.1] =ᵐ[P] fun ω ↦
      ((stepSize C_φ φ i.1) ^ 2 / stepSize C_φ φ (t - 1)) •
        (stepTransProd (stepSize C_φ φ) R t (i.1 + 1) * (A_ev i.1).indicator (Γ i.1) ω *
          (stepTransProd (stepSize C_φ φ) R t (i.1 + 1))ᵀ) := fun t i ↦ by
    let P_ti := stepTransProd (stepSize C_φ φ) R t (i.1 + 1)
    let c_ti : ℝ := stepSize C_φ φ i.1 / Real.sqrt (stepSize C_φ φ (t - 1))
    let M_conj : Matrix (Fin d) (Fin d) ℝ →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun M ↦ (c_ti ^ 2) • (P_ti * M * P_tiᵀ)
          map_add' := fun A B ↦ by rw [Matrix.mul_add, Matrix.add_mul, smul_add]
          map_smul' := fun r A ↦ by
            rw [Matrix.mul_smul, Matrix.smul_mul, smul_comm, RingHom.id_apply] }
    have hvv_ind_int : Integrable (fun ω' ↦ Matrix.vecMulVec ((A_ev i.1).indicator (θ i.1) ω').ofLp
        ((A_ev i.1).indicator (θ i.1) ω').ofLp) P :=
      ((memLp_two_iff_integrable_sq_norm (hθ_L2 i.1).aestronglyMeasurable).mp (hθ_L2 i.1)).mono'
        (continuous_vecMulVec_ofLp.comp_aestronglyMeasurable (hθ_L2 i.1).aestronglyMeasurable)
        (Eventually.of_forall fun ω' ↦ l2_opNorm_vecMulVec_le' _)
    have hcomp_eq : (fun ω' ↦ Matrix.vecMulVec (W t i.1 ω').ofLp (W t i.1 ω').ofLp) =
        M_conj ∘ (fun ω' ↦ Matrix.vecMulVec ((A_ev i.1).indicator (θ i.1) ω').ofLp
          ((A_ev i.1).indicator (θ i.1) ω').ofLp) := by
      ext1 ω'; dsimp only [Function.comp_apply, M_conj]; rw [hW_eq]
      exact vecMulVec_smul_conj_eq P_ti c_ti ((A_ev i.1).indicator (θ i.1) ω')
    rw [hcomp_eq]
    filter_upwards [M_conj.comp_condExp_comm hvv_ind_int (m := ℱ i.1), hvv_ce i.1] with ω hc hv
    rw [← hc, Function.comp_apply, hv]
    change (c_ti ^ 2) • (P_ti * (A_ev i.1).indicator (Γ i.1) ω * P_tiᵀ) = _
    dsimp [c_ti]; rw [div_pow, Real.sq_sqrt (stepSize_nonneg (φ := φ) hCφ.le _)]
  have hae_all : ∀ᵐ ω ∂P, ∀ t, ∑ i ∈ Finset.range t,
      P[fun ω' ↦ Matrix.vecMulVec (W t i ω').ofLp (W t i ω').ofLp | ℱ i] ω =
      (1 / stepSize C_φ φ (t - 1)) • ∑ i ∈ Finset.range t, (stepSize C_φ φ i) ^ 2 •
        (stepTransProd (stepSize C_φ φ) R t (i + 1) * (A_ev i).indicator (Γ i) ω *
          (stepTransProd (stepSize C_φ φ) R t (i + 1))ᵀ) :=
    ae_all_iff.mpr fun t ↦ by
      filter_upwards [ae_all_iff.mpr (hpull_all t)] with ω hω
      have hsum : ∑ i ∈ Finset.range t,
          P[fun ω' ↦ Matrix.vecMulVec (W t i ω').ofLp (W t i ω').ofLp | ℱ i] ω =
          ∑ i ∈ Finset.range t, ((stepSize C_φ φ i) ^ 2 / stepSize C_φ φ (t - 1)) •
            (stepTransProd (stepSize C_φ φ) R t (i + 1) * (A_ev i).indicator (Γ i) ω *
              (stepTransProd (stepSize C_φ φ) R t (i + 1))ᵀ) :=
        Finset.sum_congr rfl fun i hi ↦ hω ⟨i, Finset.mem_range.mp hi⟩
      rw [hsum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]; congr 1; ring
  filter_upwards [hae_all, hΓ_ae] with ω hω_eq hΓω; exact (hrot ω hΓω).congr fun t ↦ (hω_eq t).symm

private lemma errorTermI2_lindeberg_ae {Ω : Type*} {m0 : MeasurableSpace Ω} {d : ℕ}
    {P : Measure[m0] Ω} {ℱ : Filtration ℕ m0} {C_φ φ lam_m lam_M q_g C2_1 C2_2 : ℝ}
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1) (hlam_half : 1 / 2 < lam_m)
    (hlam_le : lam_m ≤ lam_M) (hq_g : 2 < q_g) (hC_harm : φ = 1 → 1 / (2 * lam_m) < C_φ)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR_symm : R.IsSymm)
    (hR_lo : lam_m • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ R)
    (hR_hi : R ≤ lam_M • (1 : Matrix (Fin d) (Fin d) ℝ))
    {xStar : EuclideanSpace ℝ (Fin d)} {x θ : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {A_ev : ℕ → Set Ω} (hx_ae : ∀ᵐ ω ∂P, Tendsto (fun i ↦ x i ω) atTop (𝓝 xStar))
    (hθ_q : ∀ i, Integrable (fun ω ↦ ‖θ i ω‖ ^ q_g) P ∧
      P[fun ω ↦ ‖θ i ω‖ ^ q_g | ℱ i] ≤ᵐ[P] fun ω ↦ C2_1 * ‖x i ω - xStar‖ ^ q_g + C2_2)
    (W : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (hW_eq : ∀ t i ω, W t i ω = (stepSize C_φ φ i / Real.sqrt (stepSize C_φ φ (t - 1))) •
      (stepTransProd (stepSize C_φ φ) R t (i + 1)).toEuclideanLin ((A_ev i).indicator (θ i) ω))
    (hW_sm : ∀ t i, i < t → StronglyMeasurable[ℱ (i + 1)] (W t i))
    (hW_L2 : ∀ t i, i < t → MemLp (W t i) 2 P) (hC21 : 0 < C2_1) (hC22 : 0 < C2_2) :
    ∀ ε : ℝ, 0 < ε → ∀ᵐ ω ∂P, Tendsto (fun t ↦ ∑ i ∈ Finset.range t,
      P[fun ω' ↦ if ε < ‖W t i ω'‖ then ‖W t i ω'‖ ^ 2 else 0 | ℱ i] ω) atTop (𝓝 0) := by
  intro ε hε; set δ : ℝ := q_g - 2; have hδ : 0 < δ := sub_pos.mpr hq_g
  let c : ℕ → ℕ → ℝ := fun t i ↦ stepSize C_φ φ i / Real.sqrt (stepSize C_φ φ (t - 1)) *
    ‖stepTransProd (stepSize C_φ φ) R t (i + 1)‖
  have hc_nn : ∀ t i, 0 ≤ c t i := fun t i ↦ mul_nonneg
    (div_nonneg (stepSize_nonneg (φ := φ) hCφ.le _) (Real.sqrt_nonneg _)) (norm_nonneg _)
  have hsum_zero := tendsto_sum_stepSize_div_sqrt_mul_norm_stepTransProd_rpow_zero
    hCφ hφ1 hφ2 (by linarith) hlam_le hδ hC_harm hR_symm hR_lo hR_hi
  have hce_le : ∀ t, ∀ i : Fin t, P[fun ω' ↦ if ε < ‖W t i.1 ω'‖ then ‖W t i.1 ω'‖ ^ 2 else 0 |
      ℱ i.1] ≤ᵐ[P] fun ω ↦ (1 / ε ^ δ) * (c t i.1 ^ (2 + δ) * (C2_1 * ‖x i.1 ω - xStar‖ ^ q_g +
      C2_2)) := fun t i ↦ by
    have hs_nn : 0 ≤ stepSize C_φ φ i.1 / Real.sqrt (stepSize C_φ φ (t - 1)) :=
      div_nonneg (stepSize_nonneg (φ := φ) hCφ.le i.1) (Real.sqrt_nonneg _)
    have hW_norm_le : ∀ ω', ‖W t i.1 ω'‖ ≤ c t i.1 * ‖θ i.1 ω'‖ := fun ω' ↦ by
      rw [hW_eq, norm_smul, Real.norm_of_nonneg hs_nn]
      have h1 := Matrix.l2_opNorm_mulVec (stepTransProd (stepSize C_φ φ) R t (i.1 + 1))
        ((A_ev i.1).indicator (θ i.1) ω')
      have h2 : ‖(A_ev i.1).indicator (θ i.1) ω'‖ ≤ ‖θ i.1 ω'‖ := by
        by_cases hω' : ω' ∈ A_ev i.1 <;> simp [hω']
      exact (mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)))
        hs_nn).trans_eq (by dsimp [c]; ring)
    have hpt : ∀ ω', (if ε < ‖W t i.1 ω'‖ then ‖W t i.1 ω'‖ ^ 2 else 0) ≤
        (c t i.1 ^ (2 + δ) / ε ^ δ) * ‖θ i.1 ω'‖ ^ q_g := fun ω' ↦ by
      split_ifs with hω'
      · have h1 := Real.one_le_rpow ((one_le_div hε).mpr hω'.le) hδ.le
        have h2 : ‖W t i.1 ω'‖ ^ 2 ≤ ‖W t i.1 ω'‖ ^ q_g / ε ^ δ :=
          (mul_one _).symm.trans_le ((mul_le_mul_of_nonneg_left h1 (sq_nonneg _)).trans_eq <| by
            rw [Real.div_rpow (norm_nonneg _) hε.le, ← Real.rpow_two, ← mul_div_assoc,
              ← Real.rpow_add (hε.trans hω'), show (2 : ℝ) + δ = q_g by dsimp [δ]; ring])
        have hpow : ‖W t i.1 ω'‖ ^ q_g ≤ c t i.1 ^ (2 + δ) * ‖θ i.1 ω'‖ ^ q_g := by
          rw [show (2 : ℝ) + δ = q_g by dsimp [δ]; ring,
            ← Real.mul_rpow (hc_nn t i.1) (norm_nonneg _)]
          exact Real.rpow_le_rpow (norm_nonneg _) (hW_norm_le ω') (by linarith)
        exact h2.trans ((div_le_div_of_nonneg_right hpow (Real.rpow_nonneg hε.le _)).trans_eq
          (div_mul_eq_mul_div _ _ _).symm)
      · exact mul_nonneg (div_nonneg (Real.rpow_nonneg (hc_nn t i.1) _) (Real.rpow_nonneg hε.le _))
          (Real.rpow_nonneg (norm_nonneg _) _)
    have hlhs_int : Integrable (fun ω' ↦ if ε < ‖W t i.1 ω'‖ then ‖W t i.1 ω'‖ ^ 2 else 0) P := by
      have hW_sm' := (hW_sm t i.1 i.2).mono (ℱ.le (i.1 + 1))
      have hW2_int := (memLp_two_iff_integrable_sq_norm (hW_L2 t i.1 i.2).aestronglyMeasurable).mp
        (hW_L2 t i.1 i.2)
      refine hW2_int.mono' (StronglyMeasurable.ite (stronglyMeasurable_const.measurableSet_lt
        hW_sm'.norm) (hW_sm'.norm.pow 2) stronglyMeasurable_const).aestronglyMeasurable
        (Eventually.of_forall fun ω' ↦ by split_ifs <;> simp [Real.norm_of_nonneg (sq_nonneg _)])
    filter_upwards [condExp_mono (m := ℱ i.1) hlhs_int ((hθ_q i.1).1.const_mul _)
        (Eventually.of_forall hpt),
      condExp_smul (μ := P) (c t i.1 ^ (2 + δ) / ε ^ δ) (fun ω' ↦ ‖θ i.1 ω'‖ ^ q_g) (ℱ i.1),
      (hθ_q i.1).2] with ω hm hs hqm
    have hs' : P[fun ω' ↦ (c t i.1 ^ (2 + δ) / ε ^ δ) * ‖θ i.1 ω'‖ ^ q_g | ℱ i.1] ω =
        (c t i.1 ^ (2 + δ) / ε ^ δ) * P[fun ω' ↦ ‖θ i.1 ω'‖ ^ q_g | ℱ i.1] ω := hs
    rw [hs'] at hm
    rw [show (1 / ε ^ δ) * (c t i.1 ^ (2 + δ) * (C2_1 * ‖x i.1 ω - xStar‖ ^ q_g + C2_2)) =
      (c t i.1 ^ (2 + δ) / ε ^ δ) * (C2_1 * ‖x i.1 ω - xStar‖ ^ q_g + C2_2) by ring]
    exact hm.trans (mul_le_mul_of_nonneg_left hqm
      (div_nonneg (Real.rpow_nonneg (hc_nn t i.1) _) (Real.rpow_nonneg hε.le _)))
  have hce_all := ae_all_iff.mpr fun t ↦ ae_all_iff.mpr fun i ↦ hce_le t i
  have hce_nn : ∀ᵐ ω ∂P, ∀ t i,
      0 ≤ P[fun ω' ↦ if ε < ‖W t i ω'‖ then ‖W t i ω'‖ ^ 2 else 0 | ℱ i] ω :=
    ae_all_iff.mpr fun t ↦ ae_all_iff.mpr fun i ↦ condExp_nonneg (μ := P)
      (m := ℱ i) (Eventually.of_forall fun ω' ↦ by dsimp; split_ifs <;> positivity)
  filter_upwards [hx_ae, hce_all, hce_nn] with ω hxω hceω hnnω
  obtain ⟨M_x, hMx_pos, hMx⟩ : ∃ M_x > 0, ∀ i, C2_1 * ‖x i ω - xStar‖ ^ q_g + C2_2 ≤ M_x := by
    obtain ⟨N, hN⟩ := ((tendsto_iff_norm_sub_tendsto_zero.mp hxω).eventually
      (gt_mem_nhds zero_lt_one)).exists_forall_of_atTop
    let M0 : ℝ := 1 + C2_1 + C2_2 + ∑ i ∈ Finset.range N, (C2_1 * ‖x i ω - xStar‖ ^ q_g + C2_2)
    refine ⟨M0, by positivity, fun i ↦ ?_⟩
    by_cases hi : i < N
    · have := Finset.single_le_sum (f := fun j ↦ C2_1 * ‖x j ω - xStar‖ ^ q_g + C2_2)
        (fun _ _ ↦ by positivity) (Finset.mem_range.mpr hi); dsimp [M0]; linarith
    · have := Real.rpow_le_one (norm_nonneg _) (hN i (Nat.le_of_not_lt hi)).le
        (by linarith : (0 : ℝ) ≤ q_g)
      have := Finset.sum_nonneg fun j (_ : j ∈ Finset.range N) ↦
        (by positivity : 0 ≤ C2_1 * ‖x j ω - xStar‖ ^ q_g + C2_2)
      dsimp [M0]; nlinarith
  have hmaj : Tendsto (fun t ↦ ((1 / ε ^ δ) * M_x) * ∑ i ∈ Finset.range t, c t i ^ (2 + δ))
      atTop (𝓝 0) := by simpa only [mul_zero] using hsum_zero.const_mul ((1 / ε ^ δ) * M_x)
  refine squeeze_zero (fun t ↦ Finset.sum_nonneg fun i _ ↦ hnnω t i) (fun t ↦ ?_) hmaj
  refine (Finset.sum_le_sum (g := fun i ↦ (1 / ε ^ δ) * (c t i ^ (2 + δ) * M_x))
    fun i hi ↦ (hceω t ⟨i, Finset.mem_range.mp hi⟩).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hMx i)
        (Real.rpow_nonneg (hc_nn t i) _))
        (one_div_nonneg.mpr (Real.rpow_nonneg hε.le _)))).trans_eq ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- **Appendix B.6 Claim (b) (`appendix.tex:990, 1019–1176`)**:
$\mathcal{I}_{2,t} \xrightarrow{d} \mathcal{N}(0, \Sigma^\star)$ as $t \to \infty$, where
$\Sigma^\star$ is `newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ`. -/
theorem tendstoInDistribution_errorTermI2 [IsProbabilityMeasure P]
    (hModel : IsSampleRealizationModel P ℱ μ_ξ f H F HF γ_H Υ_H Υ_L ξ x g H_est S)
    (hxStar : gradient f xStar = 0)
    (hGrad : GradNoiseMomentBound P ℱ f xStar x g q_g C_g1 C_g2) (hq_g : 2 < q_g)
    (hSketch : SketchAssumption P ℱ g H_est B S μ_S γ_S Υ_S 1)
    (htraj : IsOnlineNewtonTrajectory ℱ μ_S B₀ (stepSize C_φ φ) x g H_est B S)
    (hB₀s : B₀.IsSymm) (hB₀ : γ_H • 1 ≤ B₀ ∧ B₀ ≤ Υ_H • 1)
    (hCφ : 0 < C_φ) (hφ1 : 1 / 2 < φ) (hφ2 : φ ≤ 1)
    (hC_harm : φ = 1 → 1 / (2 * limitingResidualMinEig μ_S τ (H xStar)) < C_φ)
    (hx0 : Integrable (fun ω ↦ ‖x 0 ω - xStar‖ ^ q_g) P) (hτ : 2 ≤ τ)
    (hτ_cond : ∀ t, ∀ᵐ ω ∂P, (τ : ℝ) *
      (1 - Real.sqrt (sketchParamMu μ_S (B t ω) / sketchParamNu μ_S (B t ω))) ^ (τ - 2) ≤
        γ_H / (4 * Υ_H)) :
    TendstoInDistribution (errorTermI2 P ℱ μ_ξ μ_S τ f H F xStar C_φ φ x g B S) atTop
      (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (fun _ ↦ P)
      (ProbabilityTheory.multivariateGaussian 0
        (newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ)) := by
  have : IsProbabilityMeasure μ_ξ := hModel.1; have : IsProbabilityMeasure μ_S := hSketch.1
  have hf := hModel.2.1.1
  obtain ⟨hx_meas, hH_meas, _, _, hH_unb, _, _, hGrad2_ex, hInt0⟩ :=
    trajectory_properties hModel hxStar hGrad hq_g.le hSketch htraj hB₀s hB₀ hx0
  obtain ⟨_, _, hGrad2⟩ := hGrad2_ex
  have hZstar_lo : γ_S • 1 ≤ expectedSketchProj μ_S (H xStar) id :=
    expectedSketchProj_xStar_lo_of_onlineNewton hf hxStar hGrad2 hSketch htraj hB₀s hB₀
      hH_meas hModel.hessianEst_bounds hH_unb hCφ hφ1 hφ2 hInt0 hτ hτ_cond
  obtain ⟨_, hR_symm, hlam_half, hlam_le, hR_lo, hR_hi⟩ :=
    resOp_bounds hf hxStar hGrad hq_g.le hSketch htraj hB₀s hB₀ hH_meas
      hModel.hessianEst_bounds hH_unb hCφ hφ1 hφ2 hx0 hτ hτ_cond
  have hΓ_psd : (sketchedNoiseCov μ_ξ μ_S τ H F xStar).PosSemidef :=
    posSemidef_sketchedNoiseCov (τ := τ) (hf.2.2.2.1.2 xStar).2 hSketch.2.1 hZstar_lo
      (hModel.memLp_two_grad_xStar hGrad hq_g.le htraj.1)
  have hRζ_pd := posDef_resOp_sub_lyapunovZeta hCφ (by linarith) hR_lo hC_harm
  have hSigma_psd : (newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ).PosSemidef := by
    rw [newtonAsymptoticCov_def]; exact posSemidef_lyapunovCov hRζ_pd hΓ_psd
  set R := 1 - sketchExpectedMarginalOp μ_S τ (H xStar)
  set θ := newtonNoise μ_S τ f x g B S
  set A_ev := noiseCovTruncEvent P ℱ μ_ξ μ_S τ f H F xStar x g B S
  obtain ⟨hθ_sm, hθ_L2, hθ_ce, hvv_ce, C2_1, hC21, C2_2, hC22, hθ_q⟩ :=
    condExp_indicator_newtonNoise_props hModel hxStar hGrad hq_g.le hSketch htraj hB₀s hB₀
      hx0 hτ hτ_cond
  let W : ℕ → ℕ → Ω → EuclideanSpace ℝ (Fin d) := fun t i ω ↦
    (stepSize C_φ φ i / Real.sqrt (stepSize C_φ φ (t - 1))) •
      (stepTransProd (stepSize C_φ φ) R t (i + 1)).toEuclideanLin ((A_ev i).indicator (θ i) ω)
  have hI2_eq : errorTermI2 P ℱ μ_ξ μ_S τ f H F xStar C_φ φ x g B S =
      fun t ω ↦ ∑ i ∈ Finset.range t, W t i ω := by
    funext t ω; rw [errorTermI2_def, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [W]; rw [smul_smul]; congr 1; ring
  rw [hI2_eq]
  have hW_sm : ∀ t i, i < t → StronglyMeasurable[ℱ (i + 1)] (W t i) := fun t i _ ↦ by
    dsimp only [W]
    exact ((stepTransProd (stepSize C_φ φ) R t
      (i + 1)).toEuclideanLin.toContinuousLinearMap.continuous.comp_stronglyMeasurable
      (hθ_sm i)).const_smul (stepSize C_φ φ i / Real.sqrt (stepSize C_φ φ (t - 1)))
  have hW_L2 : ∀ t i, i < t → MemLp (W t i) 2 P := fun t i _ ↦ by
    dsimp only [W]
    exact ((stepTransProd (stepSize C_φ φ) R t
      (i + 1)).toEuclideanLin.toContinuousLinearMap.comp_memLp' (hθ_L2 i)).const_smul
      (stepSize C_φ φ i / Real.sqrt (stepSize C_φ φ (t - 1)))
  have hW_ce : ∀ t i, i < t → P[W t i | ℱ i] =ᵐ[P] 0 := fun t i _ ↦ by
    let L_ti : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      (stepSize C_φ φ i / Real.sqrt (stepSize C_φ φ (t - 1))) •
        (stepTransProd (stepSize C_φ φ) R t (i + 1)).toEuclideanLin.toContinuousLinearMap
    change P[fun ω ↦ L_ti ((A_ev i).indicator (θ i) ω) | ℱ i] =ᵐ[P] 0
    filter_upwards [L_ti.comp_condExp_comm ((hθ_L2 i).integrable one_le_two) (m := ℱ i),
      hθ_ce i] with ω hc hz
    change P[L_ti ∘ (A_ev i).indicator (θ i) | ℱ i] ω = 0
    dsimp only [A_ev, θ] at hc hz ⊢; rw [← hc, Function.comp_apply, hz, Pi.zero_apply, map_zero]
  have hΓ_ae : ∀ᵐ ω ∂P, Tendsto (fun i ↦ condNewtonNoiseCov P ℱ μ_S τ f x g B S i ω) atTop
      (𝓝 (sketchedNoiseCov μ_ξ μ_S τ H F xStar)) := by
    filter_upwards [tendsto_condExp_newtonNoise_cov_ae hModel hxStar hGrad hq_g.le hSketch htraj
      hB₀s hB₀ hCφ hφ1 hφ2 hx0 hτ hτ_cond] with ω hω
    exact hω.congr fun t ↦ congrFun (condNewtonNoiseCov_def P ℱ μ_S τ f x g B S t).symm ω
  have hcov_ae : ∀ᵐ ω ∂P, Tendsto (fun t ↦ ∑ i ∈ Finset.range t,
      P[fun ω' ↦ Matrix.vecMulVec (W t i ω').ofLp (W t i ω').ofLp | ℱ i] ω)
      atTop (𝓝 (newtonAsymptoticCov μ_ξ μ_S τ H F xStar C_φ φ)) := by
    rw [newtonAsymptoticCov_def]
    exact errorTermI2_condCov_ae hCφ hθ_L2 hvv_ce hΓ_ae W (fun _ _ _ ↦ rfl)
      (fun ω hΓω ↦ rotated_lyapunov_cov_tendsto hCφ hφ1 hφ2 hlam_half hlam_le hC_harm
        hR_symm hR_lo hR_hi hRζ_pd (fun i ω' ↦ by rw [noiseCovTruncEvent_def]; rfl) hΓω)
  have hx_ae := (tendsto_iterate_ae_of_onlineNewton hf hxStar hGrad2 hSketch htraj hB₀s hB₀
    hH_meas hModel.hessianEst_bounds hCφ hφ1 hφ2 hInt0 hτ hτ_cond).2
  have hLind_ae := errorTermI2_lindeberg_ae hCφ hφ1 hφ2 hlam_half hlam_le hq_g hC_harm hR_symm
    hR_lo hR_hi hx_ae hθ_q W (fun _ _ _ ↦ rfl) hW_sm hW_L2 hC21 hC22
  exact multivariate_hall_heyde_clt_of_ae hSigma_psd hW_sm hW_L2 hW_ce hcov_ae hLind_ae

end ClaimB

end Papers.arxiv_2604_23436
