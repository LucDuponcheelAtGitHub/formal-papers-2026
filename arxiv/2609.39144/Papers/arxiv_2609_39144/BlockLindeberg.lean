module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junghoon Seo, "Sharp Stationary Gaussian
   Approximation for Constant-Stepsize SGD", arXiv:2609.39144 (v2),
   https://arxiv.org/abs/2609.39144v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39144.BlockLindebergConditional
public import Papers.arxiv_2609_39144.BlockLindebergSetup
public import Papers.arxiv_2609_39144.BlockLindebergSteps
public import Papers.arxiv_2609_39144.BlockLindebergWeights
public import Papers.arxiv_2609_39144.BlockLinearization
public import Papers.arxiv_2609_39144.GaussianSmoothingBounds
public import Papers.arxiv_2609_39144.Metrics
public import Papers.arxiv_2609_39144.Setup
public import Papers.arxiv_2609_39144.UniformErgodicity

import PaperLib.Analysis.Matrix.MetricEquivalence
import PaperLib.Analysis.Matrix.NuclearNorm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Process.MarkovChain

/-!
# Gaussian-Smoothed Lindeberg Replacement and Predictable Covariance Correction

Formalization of Section 4 Step 3 (`main.tex` L301--318) and Appendix D.5
(`main.tex` L994--1065) of Junghoon Seo, *Sharp Stationary Gaussian Approximation for
Constant-Stepsize SGD* (`arXiv:2609.39144v2`):

- **Main Wasserstein Lindeberg theorem (`\eqref{eq:mart-gauss-main}`,
  `\eqref{eq:main-lindeberg}`)**: `blockLindebergConst`, `blockLindebergConst_nonneg`,
  `wOne_martingaleSum_gaussianSum_le`, and `wOne_martingaleSum_multivariateGaussian_le`.

All proofs use only standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2609_39144

section MainLindeberg

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

private lemma measurable_toEuclideanLin_local (M : Matrix (Fin d) (Fin d) ℝ) :
    Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ M.toEuclideanLin x :=
  (LinearMap.continuous_of_finiteDimensional M.toEuclideanLin).measurable

private lemma norm_toEuclideanLin_le_local (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ :=
  Matrix.l2_opNorm_mulVec M x

private lemma opNorm_transpose_eq (A : Matrix (Fin d) (Fin d) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  simpa only [← Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A

private lemma integrable_of_meas_bdd_b {α E : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {g : α → E} (hg : Measurable g) {C : ℝ}
    (hb : ∀ a, ‖g a‖ ≤ C) : Integrable g μ :=
  Integrable.of_bound hg.stronglyMeasurable.aestronglyMeasurable C (Eventually.of_forall hb)

private lemma measurable_trace_transpose_mul {d : ℕ} {α : Type*} [MeasurableSpace α]
    {A B : α → Matrix (Fin d) (Fin d) ℝ} (hA : Measurable A) (hB : Measurable B) :
    Measurable fun a ↦ ((A a)ᵀ * B a).trace := by
  have hsum : (fun a ↦ ((A a)ᵀ * B a).trace) =
      fun a ↦ ∑ i : Fin d, ∑ j : Fin d, A a j i * B a j i := by
    ext a
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [hsum]
  refine Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun j _ ↦ ?_
  exact ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp hA)).mul
    ((measurable_pi_apply i).comp ((measurable_pi_apply j).comp hB))

private lemma sum_Icc_telescope_two (X : ℕ → ℕ → ℝ) {n : ℕ} (hn : 1 ≤ n) :
    ∑ r ∈ Finset.Icc 1 n, (X r (r - 1) - X r r) =
      X 1 0 - X n n + ∑ r ∈ Finset.Icc 1 (n - 1), (X (r + 1) r - X r r) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by ext; simp; omega,
      Finset.sum_insert (by simp), ih, show k + 1 - 1 = k by omega,
      show Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) by ext; simp; omega,
      Finset.sum_insert (by simp; omega)]
    ring

private lemma integrable_trace_hessWeight_covCorrector
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b)
    {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹)
    {S : Matrix (Fin d) (Fin d) ℝ} {c : ℝ} (hc : 0 < c) (hS : S.PosDef)
    (hlo : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : LipschitzWith 1 h) (n r j : ℕ) :
    Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
        ((lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
          covCorrector P π ξ (q.1 j)).trace)
      ((TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ)) := by
  have ha2 : 0 ≤ gaussianSmoothBoundTwo c := gaussianSmoothBoundTwo_nonneg hc.le
  refine integrable_of_meas_bdd_b (measurable_trace_transpose_mul
    ((measurable_lindebergHessWeight f α hS hh n r).comp
      (measurable_lindebergHybrid f hnoise α n r))
    ((measurable_covCorrector hnoise).comp ((measurable_pi_apply j).comp measurable_fst)))
    (C := gaussianSmoothBoundTwo c * α *
      (16 * C_Z * noiseCorrectorBound b C_Z ρ ^ 2 / (1 - ρ))) fun q ↦ ?_
  rw [Real.norm_eq_abs]
  exact (Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm _ _).trans
    (mul_le_mul (opNorm_lindebergHessWeight_le hf hα0 hαL hc hS hlo hh n r _)
      (nuclearNorm_covCorrector_le hnoise (q.1 j)) (Matrix.nuclearNorm_nonneg _)
      (mul_nonneg ha2 hα0))

private lemma abs_cov_telescope_step_sub_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b)
    {α : ℝ} (hα0 : 0 < α) (hαL : α ≤ L⁻¹)
    {S : Matrix (Fin d) (Fin d) ℝ} {c : ℝ} (hc : 0 < c) (hS : S.PosDef)
    (hlo : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : LipschitzWith 1 h)
    {n r : ℕ} (hr1 : 1 ≤ r) (hrn : r < n) :
    |∫ q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)),
          ((lindebergHessWeight f α S h n (r + 1)
              (lindebergHybrid f P ξ α n (r + 1) q.1 q.2))ᵀ *
            covCorrector P π ξ (q.1 r)).trace
          ∂((TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ)) -
        ∫ q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)),
          ((lindebergHessWeight f α S h n r
              (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
            covCorrector P π ξ (q.1 r)).trace
          ∂((TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ))| ≤
      let vV := noiseCorrectorBound b C_Z ρ
      let wB := 16 * C_Z * vV ^ 2 / (1 - ρ)
      (2 * gaussianSmoothBoundTwo c * L * α ^ 2 +
        gaussianSmoothBoundThree c * (2 * vV +
          ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖
            ∂(ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ))) *
          α ^ (3 / 2 : ℝ)) * wB := by
  let μZ := TauCeti.Probability.markovChainLaw π P
  let μN := lindebergGaussLaw P π ξ
  let μQ := μZ.prod μN
  have hCZ0 : 0 ≤ C_Z := C_Z_nonneg hnoise
  have hv0 : 0 ≤ noiseCorrectorBound b C_Z ρ := noiseCorrectorBound_nonneg hnoise
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hnoise.hρ.2
  have ha2 : 0 ≤ gaussianSmoothBoundTwo c := gaussianSmoothBoundTwo_nonneg hc.le
  have ha3 : 0 ≤ gaussianSmoothBoundThree c := gaussianSmoothBoundThree_nonneg hc.le
  have hL0 : 0 ≤ L := hf.hm.le.trans hf.hmL
  let vV : ℝ := noiseCorrectorBound b C_Z ρ
  let wB : ℝ := 16 * C_Z * vV ^ 2 / (1 - ρ)
  have hwB0 : 0 ≤ wB := by dsimp only [wB]; positivity
  have hW_meas := measurable_covCorrector hnoise
  have hW_bdd : ∀ z, Matrix.nuclearNorm (covCorrector P π ξ z) ≤ wB :=
    nuclearNorm_covCorrector_le hnoise
  have hX1 := integrable_trace_hessWeight_covCorrector hf hnoise hα0.le hαL hc hS hlo hh n
    (r + 1) r
  have hX0 := integrable_trace_hessWeight_covCorrector hf hnoise hα0.le hαL hc hS hlo hh n r r
  have hN_ν : Integrable (fun ν : ℕ → EuclideanSpace ℝ (Fin d) ↦ ‖ν (r + 1)‖) μN := by
    simpa only [pow_one] using integrable_norm_pow_eval_lindebergGaussLaw P π ξ (r + 1) 1
  have hN_int : Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      ‖q.2 (r + 1)‖) μQ := hN_ν.comp_snd μZ
  let C₀ : ℝ := (2 * gaussianSmoothBoundTwo c * L * α ^ 2 +
    2 * gaussianSmoothBoundThree c * vV * α ^ (3 / 2 : ℝ)) * wB
  let C₁ : ℝ := gaussianSmoothBoundThree c * α ^ (3 / 2 : ℝ) * wB
  have hC0_nn : 0 ≤ C₀ := by dsimp only [C₀]; positivity
  have hC1_nn : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  have hC1 : Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      C₁ * ‖q.2 (r + 1)‖) μQ := hN_int.const_mul C₁
  have hdom_meas : Measurable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      C₀ + C₁ * ‖q.2 (r + 1)‖) :=
    measurable_const.add (measurable_const.mul
      (continuous_norm.measurable.comp ((measurable_pi_apply (r + 1)).comp measurable_snd)))
  have hdom_int : Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      C₀ + C₁ * ‖q.2 (r + 1)‖) μQ :=
    ((integrable_const C₀).add hC1).mono' hdom_meas.aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (add_nonneg hC0_nn (mul_nonneg hC1_nn (norm_nonneg _)))]
        dsimp only [Pi.add_apply]
        exact le_rfl)
  have hsub_pt : ∀ q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)),
      |((lindebergHessWeight f α S h n (r + 1)
            (lindebergHybrid f P ξ α n (r + 1) q.1 q.2))ᵀ *
          covCorrector P π ξ (q.1 r)).trace -
        ((lindebergHessWeight f α S h n r
            (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
          covCorrector P π ξ (q.1 r)).trace| ≤
        C₀ + C₁ * ‖q.2 (r + 1)‖ := fun q ↦ by
    have htr_sub : ((lindebergHessWeight f α S h n (r + 1)
            (lindebergHybrid f P ξ α n (r + 1) q.1 q.2))ᵀ *
          covCorrector P π ξ (q.1 r)).trace -
        ((lindebergHessWeight f α S h n r
            (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
          covCorrector P π ξ (q.1 r)).trace =
        ((lindebergHessWeight f α S h n (r + 1)
            (lindebergHybrid f P ξ α n (r + 1) q.1 q.2) -
          lindebergHessWeight f α S h n r
            (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
          covCorrector P π ξ (q.1 r)).trace := by
      rw [Matrix.transpose_sub, Matrix.sub_mul, Matrix.trace_sub]
    rw [htr_sub]
    have hK_diff := opNorm_lindebergHessWeight_sub_le hf hα0.le hαL hc hS hlo hh hrn
      (lindebergHybrid f P ξ α n r q.1 q.2) (lindebergHybrid f P ξ α n (r + 1) q.1 q.2)
    have hU_diff : lindebergHybrid f P ξ α n (r + 1) q.1 q.2 -
        lindebergHybrid f P ξ α n r q.1 q.2 =
        (blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 (r - 1)) -
          (blockWeight f α n (r + 1)).toEuclideanLin (q.2 (r + 1)) := by
      have hid := lindebergHybrid_add_eq_succ f P ξ α (Finset.mem_Ico.mpr ⟨hr1, hrn⟩) q.1 q.2
      calc lindebergHybrid f P ξ α n (r + 1) q.1 q.2 - lindebergHybrid f P ξ α n r q.1 q.2
          = (lindebergHybrid f P ξ α n (r + 1) q.1 q.2 +
              (blockWeight f α n (r + 1)).toEuclideanLin (q.2 (r + 1))) -
              lindebergHybrid f P ξ α n r q.1 q.2 -
              (blockWeight f α n (r + 1)).toEuclideanLin (q.2 (r + 1)) := by abel
        _ = (lindebergHybrid f P ξ α n r q.1 q.2 +
              (blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 (r - 1))) -
              lindebergHybrid f P ξ α n r q.1 q.2 -
              (blockWeight f α n (r + 1)).toEuclideanLin (q.2 (r + 1)) := by rw [← hid]
        _ = (blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 (r - 1)) -
              (blockWeight f α n (r + 1)).toEuclideanLin (q.2 (r + 1)) := by abel
    have hU_norm : ‖lindebergHybrid f P ξ α n (r + 1) q.1 q.2 -
        lindebergHybrid f P ξ α n r q.1 q.2‖ ≤
        Real.sqrt α * (2 * vV) + Real.sqrt α * ‖q.2 (r + 1)‖ := by
      rw [hU_diff]
      have h1 : ‖(blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 (r - 1))‖ ≤
          Real.sqrt α * (2 * vV) :=
        (norm_toEuclideanLin_le_local _ _).trans
          (mul_le_mul (norm_blockWeight_le hf hα0.le hαL n r)
            (norm_martingaleDiff_le hnoise q.1 (r - 1)) (norm_nonneg _) (Real.sqrt_nonneg α))
      have h2 : ‖(blockWeight f α n (r + 1)).toEuclideanLin (q.2 (r + 1))‖ ≤
          Real.sqrt α * ‖q.2 (r + 1)‖ :=
        (norm_toEuclideanLin_le_local _ _).trans
          (mul_le_mul_of_nonneg_right (norm_blockWeight_le hf hα0.le hαL n (r + 1))
            (norm_nonneg _))
      exact (norm_sub_le _ _).trans (add_le_add h1 h2)
    have hmul_sqrt : α * Real.sqrt α = α ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hα0.le (by norm_num)]; norm_num
    have hK_le : ‖lindebergHessWeight f α S h n (r + 1)
            (lindebergHybrid f P ξ α n (r + 1) q.1 q.2) -
          lindebergHessWeight f α S h n r
            (lindebergHybrid f P ξ α n r q.1 q.2)‖ ≤
        2 * gaussianSmoothBoundTwo c * L * α ^ 2 +
          gaussianSmoothBoundThree c * (2 * vV * α ^ (3 / 2 : ℝ) +
            α ^ (3 / 2 : ℝ) * ‖q.2 (r + 1)‖) := by
      refine hK_diff.trans (add_le_add le_rfl ?_)
      calc gaussianSmoothBoundThree c * α * ‖_ - _‖
          ≤ gaussianSmoothBoundThree c * α *
              (Real.sqrt α * (2 * vV) + Real.sqrt α * ‖q.2 (r + 1)‖) :=
            mul_le_mul_of_nonneg_left hU_norm (mul_nonneg ha3 hα0.le)
        _ = gaussianSmoothBoundThree c * (2 * vV * (α * Real.sqrt α) +
              (α * Real.sqrt α) * ‖q.2 (r + 1)‖) := by ring
        _ = gaussianSmoothBoundThree c * (2 * vV * α ^ (3 / 2 : ℝ) +
              α ^ (3 / 2 : ℝ) * ‖q.2 (r + 1)‖) := by rw [hmul_sqrt]
    refine ((Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm _ _).trans
      (mul_le_mul hK_le (hW_bdd (q.1 r)) (Matrix.nuclearNorm_nonneg _) (by positivity))).trans_eq ?_
    dsimp only [C₀, C₁]; ring
  have hF1_meas : Measurable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      ((lindebergHessWeight f α S h n (r + 1)
          (lindebergHybrid f P ξ α n (r + 1) q.1 q.2))ᵀ *
        covCorrector P π ξ (q.1 r)).trace) :=
    measurable_trace_transpose_mul
      ((measurable_lindebergHessWeight f α hS hh n (r + 1)).comp
        (measurable_lindebergHybrid f hnoise α n (r + 1)))
      (hW_meas.comp ((measurable_pi_apply r).comp measurable_fst))
  have hF0_meas : Measurable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      ((lindebergHessWeight f α S h n r
          (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
        covCorrector P π ξ (q.1 r)).trace) :=
    measurable_trace_transpose_mul
      ((measurable_lindebergHessWeight f α hS hh n r).comp
        (measurable_lindebergHybrid f hnoise α n r))
      (hW_meas.comp ((measurable_pi_apply r).comp measurable_fst))
  have hsub_abs_int : Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      |((lindebergHessWeight f α S h n (r + 1)
            (lindebergHybrid f P ξ α n (r + 1) q.1 q.2))ᵀ *
          covCorrector P π ξ (q.1 r)).trace -
        ((lindebergHessWeight f α S h n r
            (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
          covCorrector P π ξ (q.1 r)).trace|) μQ :=
    hdom_int.mono'
      (continuous_abs.measurable.comp
        (continuous_sub.measurable.comp (hF1_meas.prodMk hF0_meas))).aestronglyMeasurable
      (ae_of_all _ fun q ↦ by
        rw [Real.norm_of_nonneg (abs_nonneg _)]
        exact hsub_pt q)
  have hN_eval : ∫ q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)), ‖q.2 (r + 1)‖ ∂μQ =
      ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖
        ∂(ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ)) := by
    have hint := MeasureTheory.integral_fun_snd
      (μ := μZ) (ν := μN) (fun ν : ℕ → EuclideanSpace ℝ (Fin d) ↦ ‖ν (r + 1)‖)
    rw [probReal_univ, one_smul] at hint
    have hpow := integral_norm_pow_eval_lindebergGaussLaw P π ξ (r + 1) 1
    simp only [pow_one] at hpow
    exact hint.trans hpow
  rw [← integral_sub hX1 hX0]
  refine (abs_integral_le_integral_abs.trans
    (integral_mono_ae hsub_abs_int hdom_int (ae_of_all _ hsub_pt))).trans_eq ?_
  rw [integral_add (integrable_const C₀) hC1, integral_const, probReal_univ, one_smul,
    integral_const_mul, hN_eval]
  dsimp only [C₀, C₁]
  ring

private lemma abs_sum_cov_telescope_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b)
    {α T : ℝ} (hT : 0 ≤ T) (hα0 : 0 < α) (hαL : α ≤ L⁻¹) (hα1 : α ≤ 1)
    {S : Matrix (Fin d) (Fin d) ℝ} {c : ℝ} (hc : 0 < c) (hS : S.PosDef)
    (hlo : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : LipschitzWith 1 h)
    {n : ℕ} (hn : 1 ≤ n) (hαn : α * (n : ℝ) ≤ T + 1) :
    (1 / 2 : ℝ) * |∑ r ∈ Finset.Icc 1 n, ∫ q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)),
        ((lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
          (condCovMatrix P ξ (q.1 (r - 1)) - sigmaM P π ξ)).trace
        ∂((TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ))| ≤
      let vV := noiseCorrectorBound b C_Z ρ
      let wB := 16 * C_Z * vV ^ 2 / (1 - ρ)
      let a2 := gaussianSmoothBoundTwo c
      let a3 := gaussianSmoothBoundThree c
      let β1 := ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖
        ∂(ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ))
      (a2 * wB + (T + 1) * a2 * L * wB + (T + 1) / 2 * a3 * (2 * vV + β1) * wB) *
        Real.sqrt α := by
  let μZ := TauCeti.Probability.markovChainLaw π P
  let μN := lindebergGaussLaw P π ξ
  let μQ := μZ.prod μN
  have hCZ0 : 0 ≤ C_Z := C_Z_nonneg hnoise
  have hv0 : 0 ≤ noiseCorrectorBound b C_Z ρ := noiseCorrectorBound_nonneg hnoise
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hnoise.hρ.2
  have ha2 : 0 ≤ gaussianSmoothBoundTwo c := gaussianSmoothBoundTwo_nonneg hc.le
  have ha3 : 0 ≤ gaussianSmoothBoundThree c := gaussianSmoothBoundThree_nonneg hc.le
  have hL0 : 0 ≤ L := hf.hm.le.trans hf.hmL
  let vV : ℝ := noiseCorrectorBound b C_Z ρ
  let wB : ℝ := 16 * C_Z * vV ^ 2 / (1 - ρ)
  have hwB0 : 0 ≤ wB := by dsimp only [wB]; positivity
  have hW_meas := measurable_covCorrector hnoise
  have hW_bdd : ∀ z, Matrix.nuclearNorm (covCorrector P π ξ z) ≤ wB :=
    nuclearNorm_covCorrector_le hnoise
  have hW_op (z : Z) : ‖covCorrector P π ξ z‖ ≤ wB :=
    (Matrix.l2_opNorm_le_nuclearNorm _).trans (hW_bdd z)
  have hPW_meas : Measurable fun z : Z ↦ ∫ u, covCorrector P π ξ u ∂P z :=
    hW_meas.stronglyMeasurable.integral_kernel.measurable
  have hPW_op (z : Z) : ‖∫ u, covCorrector P π ξ u ∂P z‖ ≤ wB :=
    (norm_integral_le_of_norm_le_const (Eventually.of_forall hW_op)).trans_eq (by simp)
  let X : ℕ → ℕ → ℝ := fun r j ↦ ∫ q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)),
    ((lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
      covCorrector P π ξ (q.1 j)).trace ∂μQ
  have hX_int (r j : ℕ) :=
    integrable_trace_hessWeight_covCorrector hf hnoise hα0.le hαL hc hS hlo hh n r j
  have hX_bd (r j : ℕ) : |X r j| ≤ gaussianSmoothBoundTwo c * α * wB := by
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae (hX_int r j).abs
      (integrable_const (gaussianSmoothBoundTwo c * α * wB)) (ae_of_all _ fun q ↦ ?_)).trans_eq
      (by simp))
    exact (Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm _ _).trans
      (mul_le_mul (opNorm_lindebergHessWeight_le hf hα0.le hαL hc hS hlo hh n r _)
        (hW_bdd (q.1 j)) (Matrix.nuclearNorm_nonneg _) (mul_nonneg ha2 hα0.le))
  have hterm (r : ℕ) (hr : r ∈ Finset.Icc 1 n) :
      ∫ q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)),
          ((lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
            (condCovMatrix P ξ (q.1 (r - 1)) - sigmaM P π ξ)).trace ∂μQ =
        X r (r - 1) - X r r := by
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hK_meas := (measurable_lindebergHessWeight f α hS hh n r).comp
      (measurable_lindebergHybrid f hnoise α n r)
    have hPW_int : Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
        ((lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
          ∫ u, covCorrector P π ξ u ∂P (q.1 (r - 1))).trace) μQ := by
      refine integrable_of_meas_bdd_b (measurable_trace_transpose_mul hK_meas
        (hPW_meas.comp ((measurable_pi_apply (r - 1)).comp measurable_fst)))
        (C := (d : ℝ) * (gaussianSmoothBoundTwo c * α * wB)) fun q ↦ ?_
      have hK_tr : ‖(lindebergHessWeight f α S h n r
          (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ‖ ≤ gaussianSmoothBoundTwo c * α :=
        (opNorm_transpose_eq _).trans_le
          (opNorm_lindebergHessWeight_le hf hα0.le hαL hc hS hlo hh n r _)
      have hprod_le : ‖(lindebergHessWeight f α S h n r
            (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
          ∫ u, covCorrector P π ξ u ∂P (q.1 (r - 1))‖ ≤ gaussianSmoothBoundTwo c * α * wB :=
        (Matrix.l2_opNorm_mul _ _).trans
          (mul_le_mul hK_tr (hPW_op (q.1 (r - 1))) (norm_nonneg _) (mul_nonneg ha2 hα0.le))
      calc ‖((lindebergHessWeight f α S h n r
              (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
            ∫ u, covCorrector P π ξ u ∂P (q.1 (r - 1))).trace‖
          ≤ (Fintype.card (Fin d) : ℝ) *
              ‖(lindebergHessWeight f α S h n r
                (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
              ∫ u, covCorrector P π ξ u ∂P (q.1 (r - 1))‖ :=
            Matrix.norm_trace_le_card_mul_l2_opNorm _
        _ ≤ (d : ℝ) * (gaussianSmoothBoundTwo c * α * wB) := by
            rw [Fintype.card_fin]; exact mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg d)
    have hpt : (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
        ((lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
          (condCovMatrix P ξ (q.1 (r - 1)) - sigmaM P π ξ)).trace) =
        fun q ↦ ((lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
            covCorrector P π ξ (q.1 (r - 1))).trace -
          ((lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
            ∫ u, covCorrector P π ξ u ∂P (q.1 (r - 1))).trace := by
      ext q
      rw [← covCorrector_sub_kernel_eq hnoise (q.1 (r - 1)), Matrix.mul_sub, Matrix.trace_sub]
    rw [hpt, integral_sub (hX_int r (r - 1)) hPW_int,
      ← integral_trace_lindebergHessWeight_covCorrector_succ_eq
        hf hnoise hα0.le hαL hc hS hlo hh hr1]
  rw [Finset.sum_congr rfl hterm, sum_Icc_telescope_two X hn]
  have hvar (r : ℕ) (hr : r ∈ Finset.Icc 1 (n - 1)) :
      |X (r + 1) r - X r r| ≤
        (2 * gaussianSmoothBoundTwo c * L * α ^ 2 +
          gaussianSmoothBoundThree c * (2 * vV +
            ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖
              ∂(ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ))) *
            α ^ (3 / 2 : ℝ)) * wB :=
    abs_cov_telescope_step_sub_le hf hnoise hα0 hαL hc hS hlo hh
      (Finset.mem_Icc.mp hr).1 (by have := (Finset.mem_Icc.mp hr).2; omega)
  have hsqrt_le1 : Real.sqrt α ≤ 1 := by simpa using Real.sqrt_le_sqrt hα1
  have hα_le_sqrt : α ≤ Real.sqrt α := by
    calc α = Real.sqrt α * Real.sqrt α := (Real.mul_self_sqrt hα0.le).symm
      _ ≤ 1 * Real.sqrt α := mul_le_mul_of_nonneg_right hsqrt_le1 (Real.sqrt_nonneg α)
      _ = Real.sqrt α := one_mul _
  have hcard_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
  have hn_a2 : ((n - 1 : ℕ) : ℝ) * α ^ 2 ≤ (T + 1) * Real.sqrt α := by
    calc ((n - 1 : ℕ) : ℝ) * α ^ 2 ≤ (n : ℝ) * α ^ 2 :=
          mul_le_mul_of_nonneg_right hcard_le (sq_nonneg α)
      _ = (α * (n : ℝ)) * α := by ring
      _ ≤ (T + 1) * Real.sqrt α := mul_le_mul hαn hα_le_sqrt hα0.le (by positivity)
  have hmul_sqrt : α * Real.sqrt α = α ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hα0.le (by norm_num)]; norm_num
  have hn_a32 : ((n - 1 : ℕ) : ℝ) * α ^ (3 / 2 : ℝ) ≤ (T + 1) * Real.sqrt α := by
    calc ((n - 1 : ℕ) : ℝ) * α ^ (3 / 2 : ℝ) ≤ (n : ℝ) * α ^ (3 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right hcard_le (Real.rpow_nonneg hα0.le _)
      _ = (α * (n : ℝ)) * Real.sqrt α := by rw [← hmul_sqrt]; ring
      _ ≤ (T + 1) * Real.sqrt α := mul_le_mul_of_nonneg_right hαn (Real.sqrt_nonneg α)
  let β1 := ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖
    ∂(ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ))
  have hβ1 : 0 ≤ β1 := integral_nonneg fun _ ↦ norm_nonneg _
  have hsum_var : |∑ r ∈ Finset.Icc 1 (n - 1), (X (r + 1) r - X r r)| ≤
      (2 * (T + 1) * gaussianSmoothBoundTwo c * L * wB +
        (T + 1) * gaussianSmoothBoundThree c * (2 * vV + β1) * wB) * Real.sqrt α := by
    calc |∑ r ∈ Finset.Icc 1 (n - 1), (X (r + 1) r - X r r)|
        ≤ ∑ r ∈ Finset.Icc 1 (n - 1), |X (r + 1) r - X r r| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ Finset.Icc 1 (n - 1),
            (2 * gaussianSmoothBoundTwo c * L * α ^ 2 +
              gaussianSmoothBoundThree c * (2 * vV + β1) * α ^ (3 / 2 : ℝ)) * wB :=
          Finset.sum_le_sum hvar
      _ = ((n - 1 : ℕ) : ℝ) * α ^ 2 * (2 * gaussianSmoothBoundTwo c * L * wB) +
            ((n - 1 : ℕ) : ℝ) * α ^ (3 / 2 : ℝ) *
              (gaussianSmoothBoundThree c * (2 * vV + β1) * wB) := by
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
            show n - 1 + 1 - 1 = n - 1 by omega]
          ring
      _ ≤ (T + 1) * Real.sqrt α * (2 * gaussianSmoothBoundTwo c * L * wB) +
            (T + 1) * Real.sqrt α * (gaussianSmoothBoundThree c * (2 * vV + β1) * wB) :=
          add_le_add (mul_le_mul_of_nonneg_right hn_a2 (by positivity))
            (mul_le_mul_of_nonneg_right hn_a32 (by positivity))
      _ = (2 * (T + 1) * gaussianSmoothBoundTwo c * L * wB +
            (T + 1) * gaussianSmoothBoundThree c * (2 * vV + β1) * wB) * Real.sqrt α := by ring
  have hbd : |X 1 0 - X n n| ≤ 2 * gaussianSmoothBoundTwo c * wB * Real.sqrt α := by
    calc |X 1 0 - X n n| ≤ |X 1 0| + |X n n| := abs_sub _ _
      _ ≤ gaussianSmoothBoundTwo c * α * wB + gaussianSmoothBoundTwo c * α * wB :=
          add_le_add (hX_bd 1 0) (hX_bd n n)
      _ = 2 * gaussianSmoothBoundTwo c * wB * α := by ring
      _ ≤ 2 * gaussianSmoothBoundTwo c * wB * Real.sqrt α :=
          mul_le_mul_of_nonneg_left hα_le_sqrt (by positivity)
  calc (1 / 2 : ℝ) * |X 1 0 - X n n + ∑ r ∈ Finset.Icc 1 (n - 1), (X (r + 1) r - X r r)|
      ≤ (1 / 2 : ℝ) * (|X 1 0 - X n n| +
          |∑ r ∈ Finset.Icc 1 (n - 1), (X (r + 1) r - X r r)|) :=
        mul_le_mul_of_nonneg_left (abs_add_le _ _) (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (2 * gaussianSmoothBoundTwo c * wB * Real.sqrt α +
          (2 * (T + 1) * gaussianSmoothBoundTwo c * L * wB +
            (T + 1) * gaussianSmoothBoundThree c * (2 * vV + β1) * wB) * Real.sqrt α) :=
        mul_le_mul_of_nonneg_left (add_le_add hbd hsum_var) (by norm_num)
    _ = (gaussianSmoothBoundTwo c * wB + (T + 1) * gaussianSmoothBoundTwo c * L * wB +
          (T + 1) / 2 * gaussianSmoothBoundThree c * (2 * vV + β1) * wB) * Real.sqrt α := by
        ring

/-- Explicit Wasserstein-1 prefactor `C_Lin(T)` for the martingale-to-Gaussian Lindeberg
comparison, depending only on `d, L, b, C_Z, ρ, T, Σ_M`. -/
def blockLindebergConst {d : ℕ} (L b C_Z ρ T : ℝ) (σM : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  if hd : d = 0 then 0 else
    have : NeZero d := ⟨hd⟩
    let c : ℝ := blockSmoothLower L T σM
    let vV : ℝ := noiseCorrectorBound b C_Z ρ
    let wB : ℝ := 16 * C_Z * vV ^ 2 / (1 - ρ)
    let a2 : ℝ := gaussianSmoothBoundTwo c
    let a3 : ℝ := gaussianSmoothBoundThree c
    let β1 : ℝ := ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖
      ∂(ProbabilityTheory.multivariateGaussian 0 σM)
    let β3 : ℝ := ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖ ^ 3
      ∂(ProbabilityTheory.multivariateGaussian 0 σM)
    (T + 1) * (a3 / 6 * ((2 * vV) ^ 3 + β3)) + a2 * wB +
      (T + 1) * a2 * L * wB + (T + 1) / 2 * a3 * (2 * vV + β1) * wB

theorem blockLindebergConst_nonneg {d : ℕ} {L b C_Z ρ T : ℝ} (hL : 0 < L)
    (hb : 0 ≤ b) (hCZ : 0 ≤ C_Z) (hρ : ρ ∈ Set.Ioo (0 : ℝ) 1) (hT : 0 ≤ T)
    {σM : Matrix (Fin d) (Fin d) ℝ} (hpos : σM.PosDef) :
    0 ≤ blockLindebergConst L b C_Z ρ T σM := by
  by_cases hd : d = 0
  · simp [blockLindebergConst, hd]
  · simp only [blockLindebergConst, hd, ↓reduceDIte]
    have : NeZero d := ⟨hd⟩
    have hc : 0 < blockSmoothLower L T σM := blockSmoothLower_pos hL T hpos
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ.2
    have hvV : 0 ≤ noiseCorrectorBound b C_Z ρ := by
      rw [noiseCorrectorBound_def]; positivity
    have ha2 : 0 ≤ gaussianSmoothBoundTwo (blockSmoothLower L T σM) :=
      gaussianSmoothBoundTwo_nonneg hc.le
    have ha3 : 0 ≤ gaussianSmoothBoundThree (blockSmoothLower L T σM) :=
      gaussianSmoothBoundThree_nonneg hc.le
    have hβ1 : 0 ≤ ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖
        ∂(ProbabilityTheory.multivariateGaussian 0 σM) := integral_nonneg fun _ ↦ norm_nonneg _
    have hβ3 : 0 ≤ ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖ ^ 3
        ∂(ProbabilityTheory.multivariateGaussian 0 σM) := integral_nonneg fun _ ↦ by positivity
    positivity

/-- Block Lindeberg comparison:
`W_1(Law(A^n Y_0 + ∑ B_r D_r), Law(A^n Y_0 + ∑ B_r N_r)) ≤ blockLindebergConst * √α`. -/
theorem wOne_martingaleSum_gaussianSum_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (hpos : (sigmaM P π ξ).PosDef)
    {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 < α) (hα2L : α ≤ (2 * L)⁻¹) (hα1 : α ≤ 1)
    {n : ℕ} (hn : n = Nat.ceil (T / α)) :
    wOne
        ((blockJointLaw f P π ξ).map (fun p ↦
          (linearStepMatrix f α ^ n).toEuclideanLin p.1.1 + weightedMartSum f P ξ α n p.1.2))
        ((blockJointLaw f P π ξ).map (fun p ↦
          (linearStepMatrix f α ^ n).toEuclideanLin p.1.1 + weightedGaussSum f α n p.2)) ≤
      blockLindebergConst L b C_Z ρ T (sigmaM P π ξ) * Real.sqrt α := by
  have hL : 0 < L := lt_of_lt_of_le hf.hm hf.hmL
  have hαL : α ≤ L⁻¹ := hα2L.trans ((inv_le_inv₀ (by positivity) hL).mpr (by linarith))
  have hC_nn : 0 ≤ blockLindebergConst L b C_Z ρ T (sigmaM P π ξ) :=
    blockLindebergConst_nonneg hL (b_nonneg hnoise) (C_Z_nonneg hnoise) hnoise.hρ hT hpos
  rw [wOne_def]
  refine Real.sSup_le ?_ (mul_nonneg hC_nn (Real.sqrt_nonneg α))
  rintro r ⟨h, hh, rfl⟩
  by_cases hd : d = 0
  · subst hd
    have hcon : ∀ x : EuclideanSpace ℝ (Fin 0), h x = h 0 := fun x ↦ by
      rw [Subsingleton.elim x 0]
    have hmeas_M : Measurable (fun p : (EuclideanSpace ℝ (Fin 0) × (ℕ → Z)) ×
        (ℕ → EuclideanSpace ℝ (Fin 0)) ↦
        (linearStepMatrix f α ^ n).toEuclideanLin p.1.1 + weightedMartSum f P ξ α n p.1.2) :=
      ((measurable_toEuclideanLin_local _).comp (measurable_fst.comp measurable_fst)).add
        ((measurable_weightedMartSum f hnoise α n).comp
          (measurable_snd.comp measurable_fst))
    have hmeas_G : Measurable (fun p : (EuclideanSpace ℝ (Fin 0) × (ℕ → Z)) ×
        (ℕ → EuclideanSpace ℝ (Fin 0)) ↦
        (linearStepMatrix f α ^ n).toEuclideanLin p.1.1 + weightedGaussSum f α n p.2) :=
      ((measurable_toEuclideanLin_local _).comp (measurable_fst.comp measurable_fst)).add
        ((measurable_weightedGaussSum f α n).comp measurable_snd)
    rw [integral_map hmeas_M.aemeasurable hh.continuous.aestronglyMeasurable,
      integral_map hmeas_G.aemeasurable hh.continuous.aestronglyMeasurable]
    simp_rw [hcon]
    simp [mul_nonneg hC_nn (Real.sqrt_nonneg α)]
  · have : NeZero d := ⟨hd⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hM_eq : (fun p : (EuclideanSpace ℝ (Fin d) × (ℕ → Z)) ×
          (ℕ → EuclideanSpace ℝ (Fin d)) ↦
          (linearStepMatrix f α ^ 0).toEuclideanLin p.1.1 +
            weightedMartSum f P ξ α 0 p.1.2) =
          fun p ↦ (linearStepMatrix f α ^ 0).toEuclideanLin p.1.1 +
            weightedGaussSum f α 0 p.2 := by
        ext p; simp [weightedMartSum_def, weightedGaussSum_def]
      rw [hM_eq, sub_self, abs_zero]
      exact mul_nonneg hC_nn (Real.sqrt_nonneg α)
    · have hmeas_M : Measurable (fun p : (EuclideanSpace ℝ (Fin d) × (ℕ → Z)) ×
          (ℕ → EuclideanSpace ℝ (Fin d)) ↦
          (linearStepMatrix f α ^ n).toEuclideanLin p.1.1 + weightedMartSum f P ξ α n p.1.2) :=
        ((measurable_toEuclideanLin_local _).comp (measurable_fst.comp measurable_fst)).add
          ((measurable_weightedMartSum f hnoise α n).comp
            (measurable_snd.comp measurable_fst))
      have hmeas_G : Measurable (fun p : (EuclideanSpace ℝ (Fin d) × (ℕ → Z)) ×
          (ℕ → EuclideanSpace ℝ (Fin d)) ↦
          (linearStepMatrix f α ^ n).toEuclideanLin p.1.1 + weightedGaussSum f α n p.2) :=
        ((measurable_toEuclideanLin_local _).comp (measurable_fst.comp measurable_fst)).add
          ((measurable_weightedGaussSum f α n).comp measurable_snd)
      let μQ := (TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ)
      let S := blockSmoothCov f P π ξ α n
      let c := blockSmoothLower L T (sigmaM P π ξ)
      let ψ := gaussianSmoothTarget S h
      have hc : 0 < c := blockSmoothLower_pos hL T hpos
      have hS : S.PosDef := posDef_blockSmoothCov hf P π ξ hpos hα0.le hα2L n
      have hlo : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S :=
        blockSmoothLower_smul_one_le_blockSmoothCov_of_ceil hf P π ξ hpos hT hα0 hα2L hα1 hn
      have hU_m_int : Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
          ‖weightedMartSum f P ξ α n q.1‖) μQ :=
        integrable_norm_weightedMartSum hf hnoise hα0.le hαL n
      have hU_g_int : Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
          ‖weightedGaussSum f α n q.2‖) μQ :=
        integrable_norm_weightedGaussSum hf P π ξ hα0.le hαL n
      have hsm_M := integral_blockJointLaw_eq_gaussianSmoothTarget f hf P π ξ hpos α n hh
        (U := fun ω _ ↦ weightedMartSum f P ξ α n ω)
        ((measurable_weightedMartSum f hnoise α n).comp measurable_fst) hU_m_int
      have hsm_G := integral_blockJointLaw_eq_gaussianSmoothTarget f hf P π ξ hpos α n hh
        (U := fun _ ν ↦ weightedGaussSum f α n ν)
        ((measurable_weightedGaussSum f α n).comp measurable_snd) hU_g_int
      have hψ_m_int : Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
          ψ (weightedMartSum f P ξ α n q.1)) μQ := by
        have hψ_lip := lipschitzWith_gaussianSmoothTarget S hh
        refine ((integrable_const |ψ 0|).add hU_m_int).mono'
          (hψ_lip.continuous.measurable.comp
            ((measurable_weightedMartSum f hnoise α n).comp measurable_fst)).aestronglyMeasurable
          (ae_of_all _ fun q ↦ ?_)
        have h0 : |ψ (weightedMartSum f P ξ α n q.1) - ψ 0| ≤
            ‖weightedMartSum f P ξ α n q.1‖ := by
          simpa [Real.dist_eq, dist_eq_norm] using hψ_lip.dist_le_mul _ 0
        have h1 : |ψ (weightedMartSum f P ξ α n q.1)| ≤
            |ψ 0| + |ψ (weightedMartSum f P ξ α n q.1) - ψ 0| := by
          have : ψ (weightedMartSum f P ξ α n q.1) =
              ψ 0 + (ψ (weightedMartSum f P ξ α n q.1) - ψ 0) := by ring
          exact (congrArg abs this).le.trans (abs_add_le _ _)
        rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]; linarith
      have hψ_g_int : Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
          ψ (weightedGaussSum f α n q.2)) μQ := by
        have hψ_lip := lipschitzWith_gaussianSmoothTarget S hh
        refine ((integrable_const |ψ 0|).add hU_g_int).mono'
          (hψ_lip.continuous.measurable.comp
            ((measurable_weightedGaussSum f α n).comp measurable_snd)).aestronglyMeasurable
          (ae_of_all _ fun q ↦ ?_)
        have h0 : |ψ (weightedGaussSum f α n q.2) - ψ 0| ≤ ‖weightedGaussSum f α n q.2‖ := by
          simpa [Real.dist_eq, dist_eq_norm] using hψ_lip.dist_le_mul _ 0
        have h1 : |ψ (weightedGaussSum f α n q.2)| ≤
            |ψ 0| + |ψ (weightedGaussSum f α n q.2) - ψ 0| := by
          have : ψ (weightedGaussSum f α n q.2) =
              ψ 0 + (ψ (weightedGaussSum f α n q.2) - ψ 0) := by ring
          exact (congrArg abs this).le.trans (abs_add_le _ _)
        rw [Real.norm_eq_abs]; dsimp only [Pi.add_apply]; linarith
      have hdiff_tele : ∫ q, (ψ (weightedMartSum f P ξ α n q.1) -
            ψ (weightedGaussSum f α n q.2)) ∂μQ =
          ∑ r ∈ Finset.Icc 1 n, ∫ q,
            (ψ (lindebergHybrid f P ξ α n r q.1 q.2 +
                (blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 (r - 1))) -
              ψ (lindebergHybrid f P ξ α n r q.1 q.2 +
                (blockWeight f α n r).toEuclideanLin (q.2 r))) ∂μQ := by
        simp_rw [fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
          lindeberg_telescoping f P ξ α hn_pos ψ q.1 q.2]
        exact integral_finsetSum _ fun r _ ↦
          (integrable_psi_add_martingaleDiff hf hnoise hα0.le hαL (S := S) hh n r).sub
            (integrable_psi_add_gauss hf hnoise hα0.le hαL (S := S) hh n r)
      have hstep_bd (r : ℕ) (hr : r ∈ Finset.Icc 1 n) :=
        integral_lindeberg_step_sub_eq hf hnoise hpos hα0.le hαL hc hS hlo hh
          (n := n) (Finset.mem_Icc.mp hr).1
      have hαn : α * (n : ℝ) ≤ T + 1 := hn ▸ mul_ceil_div_le hT hα0 hα1
      have hcov_bd := abs_sum_cov_telescope_le hf hnoise hT hα0 hαL hα1 hc hS hlo hh hn_pos hαn
      let vV := noiseCorrectorBound b C_Z ρ
      let wB := 16 * C_Z * vV ^ 2 / (1 - ρ)
      let a2 := gaussianSmoothBoundTwo c
      let a3 := gaussianSmoothBoundThree c
      let β1 := ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖
        ∂(ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ))
      let β3 := ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖ ^ 3
        ∂(ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ))
      let err (r : ℕ) : ℝ :=
        ∫ q, (ψ (lindebergHybrid f P ξ α n r q.1 q.2 +
              (blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 (r - 1))) -
            ψ (lindebergHybrid f P ξ α n r q.1 q.2 +
              (blockWeight f α n r).toEuclideanLin (q.2 r))) ∂μQ -
          (1 / 2 : ℝ) * ∫ q, ((lindebergHessWeight f α S h n r
            (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
              (condCovMatrix P ξ (q.1 (r - 1)) - sigmaM P π ξ)).trace ∂μQ
      let covSum : ℝ := ∑ r ∈ Finset.Icc 1 n, ∫ q, ((lindebergHessWeight f α S h n r
        (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
          (condCovMatrix P ξ (q.1 (r - 1)) - sigmaM P π ξ)).trace ∂μQ
      have hdecomp : ∫ x, h x ∂((blockJointLaw f P π ξ).map (fun p ↦
            (linearStepMatrix f α ^ n).toEuclideanLin p.1.1 +
              weightedMartSum f P ξ α n p.1.2)) -
          ∫ x, h x ∂((blockJointLaw f P π ξ).map (fun p ↦
            (linearStepMatrix f α ^ n).toEuclideanLin p.1.1 +
              weightedGaussSum f α n p.2)) =
          (∑ r ∈ Finset.Icc 1 n, err r) + (1 / 2 : ℝ) * covSum := by
        rw [integral_map hmeas_M.aemeasurable hh.continuous.aestronglyMeasurable,
          integral_map hmeas_G.aemeasurable hh.continuous.aestronglyMeasurable,
          hsm_M, hsm_G, ← integral_sub hψ_m_int hψ_g_int, hdiff_tele]
        simp only [err, covSum, Finset.sum_sub_distrib, ← Finset.mul_sum]
        ring
      have hmul_sqrt : α * Real.sqrt α = α ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hα0.le (by norm_num)]; norm_num
      have hn_a32 : (n : ℝ) * α ^ (3 / 2 : ℝ) ≤ (T + 1) * Real.sqrt α := by
        calc (n : ℝ) * α ^ (3 / 2 : ℝ) = (α * (n : ℝ)) * Real.sqrt α := by
              rw [← hmul_sqrt]; ring
          _ ≤ (T + 1) * Real.sqrt α := mul_le_mul_of_nonneg_right hαn (Real.sqrt_nonneg α)
      have ha3_nn : 0 ≤ a3 := gaussianSmoothBoundThree_nonneg hc.le
      have hvV_nn : 0 ≤ vV := noiseCorrectorBound_nonneg hnoise
      have hβ3_nn : 0 ≤ β3 := integral_nonneg fun _ ↦ by positivity
      have herr_sum : |∑ r ∈ Finset.Icc 1 n, err r| ≤
          ((T + 1) * (a3 / 6 * ((2 * vV) ^ 3 + β3))) * Real.sqrt α := by
        calc |∑ r ∈ Finset.Icc 1 n, err r| ≤ ∑ r ∈ Finset.Icc 1 n, |err r| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _r ∈ Finset.Icc 1 n, a3 / 6 * α ^ (3 / 2 : ℝ) * ((2 * vV) ^ 3 + β3) :=
              Finset.sum_le_sum fun r hr ↦ hstep_bd r hr
          _ = ((n : ℝ) * α ^ (3 / 2 : ℝ)) * (a3 / 6 * ((2 * vV) ^ 3 + β3)) := by
              simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]; ring
          _ ≤ ((T + 1) * Real.sqrt α) * (a3 / 6 * ((2 * vV) ^ 3 + β3)) :=
              mul_le_mul_of_nonneg_right hn_a32 (by positivity)
          _ = ((T + 1) * (a3 / 6 * ((2 * vV) ^ 3 + β3))) * Real.sqrt α := by ring
      have hhalf_cov : |(1 / 2 : ℝ) * covSum| ≤
          (a2 * wB + (T + 1) * a2 * L * wB + (T + 1) / 2 * a3 * (2 * vV + β1) * wB) *
            Real.sqrt α := by
        rw [abs_mul, abs_of_nonneg (by norm_num)]
        exact hcov_bd
      have hconst_eq : blockLindebergConst L b C_Z ρ T (sigmaM P π ξ) =
          (T + 1) * (a3 / 6 * ((2 * vV) ^ 3 + β3)) +
            (a2 * wB + (T + 1) * a2 * L * wB + (T + 1) / 2 * a3 * (2 * vV + β1) * wB) := by
        simp only [blockLindebergConst, hd, ↓reduceDIte, c, vV, wB, a2, a3, β1, β3]; ring
      rw [hdecomp, hconst_eq]
      calc |(∑ r ∈ Finset.Icc 1 n, err r) + (1 / 2 : ℝ) * covSum|
          ≤ |∑ r ∈ Finset.Icc 1 n, err r| + |(1 / 2 : ℝ) * covSum| := abs_add_le _ _
        _ ≤ ((T + 1) * (a3 / 6 * ((2 * vV) ^ 3 + β3))) * Real.sqrt α +
              (a2 * wB + (T + 1) * a2 * L * wB + (T + 1) / 2 * a3 * (2 * vV + β1) * wB) *
                Real.sqrt α := add_le_add herr_sum hhalf_cov
        _ = ((T + 1) * (a3 / 6 * ((2 * vV) ^ 3 + β3)) +
              (a2 * wB + (T + 1) * a2 * L * wB + (T + 1) / 2 * a3 * (2 * vV + β1) * wB)) *
                Real.sqrt α := by ring

/-- Block Lindeberg comparison stated directly on `(targetGaussian × markovChainLaw π P)` and
`multivariateGaussian 0 (S_n + ∑ B_r Σ_M B_rᵀ)`. -/
theorem wOne_martingaleSum_multivariateGaussian_le
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (hpos : (sigmaM P π ξ).PosDef)
    {T α : ℝ} (hT : 0 ≤ T) (hα0 : 0 < α) (hα2L : α ≤ (2 * L)⁻¹) (hα1 : α ≤ 1)
    {n : ℕ} (hn : n = Nat.ceil (T / α)) :
    wOne
        (((targetGaussian f P π ξ).prod (TauCeti.Probability.markovChainLaw π P)).map (fun q ↦
          (linearStepMatrix f α ^ n).toEuclideanLin q.1 + weightedMartSum f P ξ α n q.2))
        (ProbabilityTheory.multivariateGaussian 0
          (blockSmoothCov f P π ξ α n +
            ∑ r ∈ Finset.Icc 1 n,
              blockWeight f α n r * sigmaM P π ξ * (blockWeight f α n r)ᵀ)) ≤
      blockLindebergConst L b C_Z ρ T (sigmaM P π ξ) * Real.sqrt α := by
  have : IsProbabilityMeasure (targetGaussian f P π ξ) := by
    rw [targetGaussian_def]; infer_instance
  have hM_meas : Measurable (fun q : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
      (linearStepMatrix f α ^ n).toEuclideanLin q.1 + weightedMartSum f P ξ α n q.2) :=
    ((measurable_toEuclideanLin_local _).comp measurable_fst).add
      ((measurable_weightedMartSum f hnoise α n).comp measurable_snd)
  have hM_comp :
      (fun p : (EuclideanSpace ℝ (Fin d) × (ℕ → Z)) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
        (linearStepMatrix f α ^ n).toEuclideanLin p.1.1 + weightedMartSum f P ξ α n p.1.2) =
      (fun q : EuclideanSpace ℝ (Fin d) × (ℕ → Z) ↦
        (linearStepMatrix f α ^ n).toEuclideanLin q.1 + weightedMartSum f P ξ α n q.2) ∘
        Prod.fst := rfl
  have hcomp :
      (blockJointLaw f P π ξ).map (fun p ↦
        (linearStepMatrix f α ^ n).toEuclideanLin p.1.1 + weightedMartSum f P ξ α n p.1.2) =
      ((targetGaussian f P π ξ).prod (TauCeti.Probability.markovChainLaw π P)).map (fun q ↦
        (linearStepMatrix f α ^ n).toEuclideanLin q.1 + weightedMartSum f P ξ α n q.2) := by
    rw [blockJointLaw_def, hM_comp, ← Measure.map_map hM_meas measurable_fst, Measure.map_fst_prod,
      measure_univ, one_smul]
  rw [← hcomp, ← map_add_weightedGaussSum_eq_multivariateGaussian f hf P π ξ hpos α n]
  exact wOne_martingaleSum_gaussianSum_le hf hnoise hpos hT hα0 hα2L hα1 hn

end MainLindeberg

end Papers.arxiv_2609_39144
