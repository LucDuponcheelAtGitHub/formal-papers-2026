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
public import Papers.arxiv_2609_39144.BlockLindebergWeights
public import Papers.arxiv_2609_39144.BlockLinearization
public import Papers.arxiv_2609_39144.GaussianSmoothingBounds
public import Papers.arxiv_2609_39144.Setup
public import Papers.arxiv_2609_39144.UniformErgodicity

import PaperLib.Analysis.Matrix.MetricEquivalence
import PaperLib.Analysis.Matrix.NuclearNorm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Probability.Process.MarkovChain

/-!
# One-Step Lindeberg Taylor Estimate (`arxiv-2609.39144`)

Formalization of the one-step Gaussian-smoothed Taylor replacement bound `\eqref{eq:lindeberg-one}`
and `\eqref{eq:lindeberg-third}` in Appendix D.4 (`main.tex` L955--992) of Junghoon Seo,
*Sharp Stationary Gaussian Approximation for Constant-Stepsize SGD* (`arXiv:2609.39144v2`).
All proofs use only standard Lean axioms.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace Matrix MatrixOrder
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2609_39144

section OneStepTaylor

variable {d : ℕ} {Z : Type*} [MeasurableSpace Z]

private lemma measurable_toEuclideanLin_local (M : Matrix (Fin d) (Fin d) ℝ) :
    Measurable fun x : EuclideanSpace ℝ (Fin d) ↦ M.toEuclideanLin x :=
  (LinearMap.continuous_of_finiteDimensional M.toEuclideanLin).measurable

private lemma norm_toEuclideanLin_le_local (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ :=
  Matrix.l2_opNorm_mulVec M x

private lemma measurable_clm_apply {α E G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [MeasurableSpace G] [BorelSpace G]
    {F : α → (E →L[ℝ] G)} {g : α → E} (hF : Measurable F) (hg : Measurable g) :
    Measurable fun a ↦ F a (g a) :=
  (continuous_fst.clm_apply continuous_snd).measurable.comp (hF.prodMk hg)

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

/-- Integrability of `ψ(U_r + B_r D_r)` on `markovChainLaw × lindebergGaussLaw`. -/
theorem integrable_psi_add_martingaleDiff {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z}
    [IsProbabilityMeasure π] {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹)
    {S : Matrix (Fin d) (Fin d) ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : LipschitzWith 1 h) (n r : ℕ) :
    Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
        gaussianSmoothTarget S h
          (lindebergHybrid f P ξ α n r q.1 q.2 +
            (blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 (r - 1))))
      ((TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ)) := by
  let μQ := (TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ)
  let ψ := gaussianSmoothTarget S h
  have hψ_lip : LipschitzWith 1 ψ := lipschitzWith_gaussianSmoothTarget S hh
  have hv0 : 0 ≤ noiseCorrectorBound b C_Z ρ := noiseCorrectorBound_nonneg hnoise
  have hU_meas := measurable_lindebergHybrid f hnoise α n r
  have hD_meas : Measurable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      (blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 (r - 1))) :=
    (measurable_toEuclideanLin_local (blockWeight f α n r)).comp
      ((measurable_martingaleDiff hnoise (r - 1)).comp measurable_fst)
  have hdom : Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      |ψ 0| + Real.sqrt α * (2 * noiseCorrectorBound b C_Z ρ) +
        ‖lindebergHybrid f P ξ α n r q.1 q.2‖) μQ :=
    (integrable_const _).add (integrable_norm_lindebergHybrid hf hnoise hα0 hαL n r)
  refine hdom.mono' (hψ_lip.continuous.measurable.comp (hU_meas.add hD_meas)).aestronglyMeasurable
    (ae_of_all _ fun q ↦ ?_)
  have h0 : |ψ (lindebergHybrid f P ξ α n r q.1 q.2 +
        (blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 (r - 1))) - ψ 0| ≤
      ‖lindebergHybrid f P ξ α n r q.1 q.2 +
        (blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 (r - 1))‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hψ_lip.dist_le_mul _ 0
  have h1 : |ψ (lindebergHybrid f P ξ α n r q.1 q.2 +
        (blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 (r - 1)))| ≤
      |ψ 0| + |ψ (lindebergHybrid f P ξ α n r q.1 q.2 +
        (blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 (r - 1))) - ψ 0| := by
    have hsplit : ψ (lindebergHybrid f P ξ α n r q.1 q.2 +
        (blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 (r - 1))) =
        ψ 0 + (ψ (lindebergHybrid f P ξ α n r q.1 q.2 +
          (blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 (r - 1))) - ψ 0) := by ring
    exact (congrArg abs hsplit).le.trans (abs_add_le _ _)
  have hBD : ‖(blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 (r - 1))‖ ≤
      Real.sqrt α * (2 * noiseCorrectorBound b C_Z ρ) :=
    (norm_toEuclideanLin_le_local _ _).trans (mul_le_mul (norm_blockWeight_le hf hα0 hαL n r)
      (norm_martingaleDiff_le hnoise q.1 (r - 1)) (norm_nonneg _) (Real.sqrt_nonneg α))
  rw [Real.norm_eq_abs]
  linarith [norm_add_le (lindebergHybrid f P ξ α n r q.1 q.2)
    ((blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 (r - 1)))]

/-- Integrability of `ψ(U_r + B_r N_r)` on `markovChainLaw × lindebergGaussLaw`. -/
theorem integrable_psi_add_gauss {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z}
    [IsProbabilityMeasure π] {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹)
    {S : Matrix (Fin d) (Fin d) ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : LipschitzWith 1 h) (n r : ℕ) :
    Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
        gaussianSmoothTarget S h
          (lindebergHybrid f P ξ α n r q.1 q.2 + (blockWeight f α n r).toEuclideanLin (q.2 r)))
      ((TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ)) := by
  let μQ := (TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ)
  let ψ := gaussianSmoothTarget S h
  have hψ_lip : LipschitzWith 1 ψ := lipschitzWith_gaussianSmoothTarget S hh
  have hU_meas := measurable_lindebergHybrid f hnoise α n r
  have hN_meas : Measurable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      (blockWeight f α n r).toEuclideanLin (q.2 r)) :=
    (measurable_toEuclideanLin_local (blockWeight f α n r)).comp
      ((measurable_pi_apply r).comp measurable_snd)
  have hN1_int : Integrable (fun ν : ℕ → EuclideanSpace ℝ (Fin d) ↦ Real.sqrt α * ‖ν r‖)
      (lindebergGaussLaw P π ξ) := by
    simpa only [pow_one] using
      (integrable_norm_pow_eval_lindebergGaussLaw P π ξ r 1).const_mul (Real.sqrt α)
  have hN_int : Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      Real.sqrt α * ‖q.2 r‖) μQ :=
    hN1_int.comp_snd (TauCeti.Probability.markovChainLaw π P)
  have hdom : Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      |ψ 0| + ‖lindebergHybrid f P ξ α n r q.1 q.2‖ + Real.sqrt α * ‖q.2 r‖) μQ :=
    ((integrable_const _).add (integrable_norm_lindebergHybrid hf hnoise hα0 hαL n r)).add hN_int
  refine hdom.mono' (hψ_lip.continuous.measurable.comp (hU_meas.add hN_meas)).aestronglyMeasurable
    (ae_of_all _ fun q ↦ ?_)
  have h0 : |ψ (lindebergHybrid f P ξ α n r q.1 q.2 +
        (blockWeight f α n r).toEuclideanLin (q.2 r)) - ψ 0| ≤
      ‖lindebergHybrid f P ξ α n r q.1 q.2 + (blockWeight f α n r).toEuclideanLin (q.2 r)‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hψ_lip.dist_le_mul _ 0
  have h1 : |ψ (lindebergHybrid f P ξ α n r q.1 q.2 +
        (blockWeight f α n r).toEuclideanLin (q.2 r))| ≤
      |ψ 0| + |ψ (lindebergHybrid f P ξ α n r q.1 q.2 +
        (blockWeight f α n r).toEuclideanLin (q.2 r)) - ψ 0| := by
    have hsplit : ψ (lindebergHybrid f P ξ α n r q.1 q.2 +
        (blockWeight f α n r).toEuclideanLin (q.2 r)) =
        ψ 0 + (ψ (lindebergHybrid f P ξ α n r q.1 q.2 +
          (blockWeight f α n r).toEuclideanLin (q.2 r)) - ψ 0) := by ring
    exact (congrArg abs hsplit).le.trans (abs_add_le _ _)
  have hBN : ‖(blockWeight f α n r).toEuclideanLin (q.2 r)‖ ≤ Real.sqrt α * ‖q.2 r‖ :=
    (norm_toEuclideanLin_le_local _ _).trans
      (mul_le_mul_of_nonneg_right (norm_blockWeight_le hf hα0 hαL n r) (norm_nonneg _))
  rw [Real.norm_eq_abs]
  linarith [norm_add_le (lindebergHybrid f P ξ α n r q.1 q.2)
    ((blockWeight f α n r).toEuclideanLin (q.2 r))]

private lemma integrable_psi_hybrid {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ}
    (hf : ObjectiveAssumptions f m L M) {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z}
    [IsProbabilityMeasure π] {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹)
    {S : Matrix (Fin d) (Fin d) ℝ} {h : EuclideanSpace ℝ (Fin d) → ℝ}
    (hh : LipschitzWith 1 h) (n r : ℕ) :
    Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
        gaussianSmoothTarget S h (lindebergHybrid f P ξ α n r q.1 q.2))
      ((TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ)) := by
  let μQ := (TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ)
  let ψ := gaussianSmoothTarget S h
  have hψ_lip : LipschitzWith 1 ψ := lipschitzWith_gaussianSmoothTarget S hh
  refine ((integrable_const |ψ 0|).add
    (integrable_norm_lindebergHybrid hf hnoise hα0 hαL n r)).mono'
    (hψ_lip.continuous.measurable.comp
      (measurable_lindebergHybrid f hnoise α n r)).aestronglyMeasurable
    (ae_of_all _ fun q ↦ ?_)
  have h0 : |ψ (lindebergHybrid f P ξ α n r q.1 q.2) - ψ 0| ≤
      ‖lindebergHybrid f P ξ α n r q.1 q.2‖ := by
    simpa [Real.dist_eq, dist_eq_norm] using hψ_lip.dist_le_mul _ 0
  have h1 : |ψ (lindebergHybrid f P ξ α n r q.1 q.2)| ≤
      |ψ 0| + |ψ (lindebergHybrid f P ξ α n r q.1 q.2) - ψ 0| := by
    have hsplit : ψ (lindebergHybrid f P ξ α n r q.1 q.2) =
        ψ 0 + (ψ (lindebergHybrid f P ξ α n r q.1 q.2) - ψ 0) := by ring
    exact (congrArg abs hsplit).le.trans (abs_add_le _ _)
  rw [Real.norm_eq_abs]
  dsimp only [Pi.add_apply]
  linarith

private lemma sqrt_pow_three_eq {α : ℝ} (hα0 : 0 ≤ α) :
    Real.sqrt α ^ 3 = α ^ (3 / 2 : ℝ) := by
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · simp [Real.zero_rpow (by norm_num : (3 / 2 : ℝ) ≠ 0)]
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hα0]; norm_num

/-- One-step Lindeberg replacement error after subtracting
`(1 / 2) 𝔼[tr(K_rᵀ (𝒞(Z_{r-1}) - Σ_M))]`. -/
theorem integral_lindeberg_step_sub_eq
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {m L M : ℝ} (hf : ObjectiveAssumptions f m L M)
    {P : Kernel Z Z} [IsMarkovKernel P] {π : Measure Z} [IsProbabilityMeasure π]
    {ξ : Z → EuclideanSpace ℝ (Fin d)} {C_Z ρ b : ℝ}
    (hnoise : MarkovNoiseAssumptions P π ξ C_Z ρ b) (hpos : (sigmaM P π ξ).PosDef)
    {α : ℝ} (hα0 : 0 ≤ α) (hαL : α ≤ L⁻¹) {S : Matrix (Fin d) (Fin d) ℝ} {c : ℝ}
    (hc : 0 < c) (hS : S.PosDef) (hlo : c • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ S)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : LipschitzWith 1 h) {n r : ℕ} (hr : 1 ≤ r) :
    |∫ q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)),
        (gaussianSmoothTarget S h
            (lindebergHybrid f P ξ α n r q.1 q.2 +
              (blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 (r - 1))) -
          gaussianSmoothTarget S h
            (lindebergHybrid f P ξ α n r q.1 q.2 +
              (blockWeight f α n r).toEuclideanLin (q.2 r)))
        ∂((TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ)) -
      (1 / 2 : ℝ) * ∫ q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)),
        ((lindebergHessWeight f α S h n r (lindebergHybrid f P ξ α n r q.1 q.2))ᵀ *
          (condCovMatrix P ξ (q.1 (r - 1)) - sigmaM P π ξ)).trace
        ∂((TauCeti.Probability.markovChainLaw π P).prod (lindebergGaussLaw P π ξ))| ≤
      gaussianSmoothBoundThree c / 6 * α ^ (3 / 2 : ℝ) *
        ((2 * noiseCorrectorBound b C_Z ρ) ^ 3 +
          ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖ ^ 3
            ∂(ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ))) := by
  let μZ := TauCeti.Probability.markovChainLaw π P
  let μN := lindebergGaussLaw P π ξ
  let μQ := μZ.prod μN
  let ψ := gaussianSmoothTarget S h
  have hψ_c2 : ContDiff ℝ 2 ψ := contDiff_gaussianSmoothTarget hS hh
  have hm_d1 : Measurable (fderiv ℝ ψ) := (hψ_c2.continuous_fderiv (by norm_num)).measurable
  have hm_d2 : Measurable (fderiv ℝ (fderiv ℝ ψ)) :=
    ((hψ_c2.fderiv_right (m := 1) (by norm_num)).continuous_fderiv (by norm_num)).measurable
  have ha2 : 0 ≤ gaussianSmoothBoundTwo c := gaussianSmoothBoundTwo_nonneg hc.le
  have ha3 : 0 ≤ gaussianSmoothBoundThree c := gaussianSmoothBoundThree_nonneg hc.le
  have hv0 : 0 ≤ noiseCorrectorBound b C_Z ρ := noiseCorrectorBound_nonneg hnoise
  let U := fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
    lindebergHybrid f P ξ α n r q.1 q.2
  let BD := fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
    (blockWeight f α n r).toEuclideanLin (martingaleDiff P ξ q.1 (r - 1))
  let BN := fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
    (blockWeight f α n r).toEuclideanLin (q.2 r)
  let remD : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) → ℝ := fun q ↦
    ψ (U q + BD q) - ψ (U q) - fderiv ℝ ψ (U q) (BD q) -
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ψ) (U q) (BD q) (BD q)
  let remN : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) → ℝ := fun q ↦
    ψ (U q + BN q) - ψ (U q) - fderiv ℝ ψ (U q) (BN q) -
      (1 / 2 : ℝ) * fderiv ℝ (fderiv ℝ ψ) (U q) (BN q) (BN q)
  have hψD_int := integrable_psi_add_martingaleDiff hf hnoise hα0 hαL (S := S) hh n r
  have hψN_int := integrable_psi_add_gauss hf hnoise hα0 hαL (S := S) hh n r
  have hψU_int := integrable_psi_hybrid hf hnoise hα0 hαL (S := S) hh n r
  have hU_m := measurable_lindebergHybrid f hnoise α n r
  have hBD_m : Measurable BD :=
    (measurable_toEuclideanLin_local _).comp
      ((measurable_martingaleDiff hnoise (r - 1)).comp measurable_fst)
  have hBN_m : Measurable BN :=
    (measurable_toEuclideanLin_local _).comp ((measurable_pi_apply r).comp measurable_snd)
  have hD1_int : Integrable (fun q ↦ fderiv ℝ ψ (U q) (BD q)) μQ := by
    refine integrable_of_meas_bdd_b (measurable_clm_apply (hm_d1.comp hU_m) hBD_m)
      (C := Real.sqrt α * (2 * noiseCorrectorBound b C_Z ρ)) fun q ↦ ?_
    rw [Real.norm_eq_abs]
    have hD : ‖fderiv ℝ ψ (U q)‖ ≤ 1 := by
      simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_gaussianSmoothTarget S hh)
    exact ((fderiv ℝ ψ (U q)).le_opNorm (BD q)).trans <| by
      simpa only [one_mul] using mul_le_mul hD ((norm_toEuclideanLin_le_local _ _).trans
        (mul_le_mul (norm_blockWeight_le hf hα0 hαL n r)
          (norm_martingaleDiff_le hnoise q.1 (r - 1)) (norm_nonneg _) (Real.sqrt_nonneg α)))
        (norm_nonneg _) zero_le_one
  have hN1_int : Integrable (fun q ↦ fderiv ℝ ψ (U q) (BN q)) μQ := by
    have hN1_ν : Integrable (fun ν : ℕ → EuclideanSpace ℝ (Fin d) ↦ Real.sqrt α * ‖ν r‖) μN := by
      simpa only [pow_one] using
        (integrable_norm_pow_eval_lindebergGaussLaw P π ξ r 1).const_mul (Real.sqrt α)
    refine (hN1_ν.comp_snd μZ).mono'
      (measurable_clm_apply (hm_d1.comp hU_m) hBN_m).aestronglyMeasurable (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs]
    have hD : ‖fderiv ℝ ψ (U q)‖ ≤ 1 := by
      simpa using norm_fderiv_le_of_lipschitz ℝ (lipschitzWith_gaussianSmoothTarget S hh)
    exact ((fderiv ℝ ψ (U q)).le_opNorm (BN q)).trans <| by
      simpa only [one_mul] using mul_le_mul hD ((norm_toEuclideanLin_le_local _ _).trans
        (mul_le_mul_of_nonneg_right (norm_blockWeight_le hf hα0 hαL n r) (norm_nonneg _)))
        (norm_nonneg _) zero_le_one
  have hD2_int : Integrable (fun q ↦ fderiv ℝ (fderiv ℝ ψ) (U q) (BD q) (BD q)) μQ := by
    refine integrable_of_meas_bdd_b
      (measurable_clm_apply (measurable_clm_apply (hm_d2.comp hU_m) hBD_m) hBD_m)
      (C := gaussianSmoothBoundTwo c * (Real.sqrt α * (2 * noiseCorrectorBound b C_Z ρ)) *
        (Real.sqrt α * (2 * noiseCorrectorBound b C_Z ρ))) fun q ↦ ?_
    rw [Real.norm_eq_abs]
    have hD2 := norm_fderiv_fderiv_gaussianSmoothTarget_le hc hS hlo hh (U q)
    have hBD : ‖BD q‖ ≤ Real.sqrt α * (2 * noiseCorrectorBound b C_Z ρ) :=
      (norm_toEuclideanLin_le_local _ _).trans (mul_le_mul (norm_blockWeight_le hf hα0 hαL n r)
        (norm_martingaleDiff_le hnoise q.1 (r - 1)) (norm_nonneg _) (Real.sqrt_nonneg α))
    calc |fderiv ℝ (fderiv ℝ ψ) (U q) (BD q) (BD q)|
        ≤ ‖fderiv ℝ (fderiv ℝ ψ) (U q) (BD q)‖ * ‖BD q‖ := (fderiv ℝ (fderiv ℝ ψ) _ _).le_opNorm _
      _ ≤ (‖fderiv ℝ (fderiv ℝ ψ) (U q)‖ * ‖BD q‖) * ‖BD q‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ ψ) _).le_opNorm _) (norm_nonneg _)
      _ ≤ (gaussianSmoothBoundTwo c * (Real.sqrt α * (2 * noiseCorrectorBound b C_Z ρ))) *
            (Real.sqrt α * (2 * noiseCorrectorBound b C_Z ρ)) :=
          mul_le_mul (mul_le_mul hD2 hBD (norm_nonneg _) ha2) hBD (norm_nonneg _) (by positivity)
  have hN2_int : Integrable (fun q ↦ fderiv ℝ (fderiv ℝ ψ) (U q) (BN q) (BN q)) μQ := by
    have hN2_ν : Integrable (fun ν : ℕ → EuclideanSpace ℝ (Fin d) ↦
        gaussianSmoothBoundTwo c * α * ‖ν r‖ ^ 2) μN := by
      simpa only [mul_assoc] using
        (integrable_norm_pow_eval_lindebergGaussLaw P π ξ r 2).const_mul
          (gaussianSmoothBoundTwo c * α)
    refine (hN2_ν.comp_snd μZ).mono'
      (measurable_clm_apply (measurable_clm_apply (hm_d2.comp hU_m) hBN_m) hBN_m
        |>.aestronglyMeasurable)
      (ae_of_all _ fun q ↦ ?_)
    rw [Real.norm_eq_abs]
    have hD2 := norm_fderiv_fderiv_gaussianSmoothTarget_le hc hS hlo hh (U q)
    have hBN : ‖BN q‖ ≤ Real.sqrt α * ‖q.2 r‖ :=
      (norm_toEuclideanLin_le_local _ _).trans
        (mul_le_mul_of_nonneg_right (norm_blockWeight_le hf hα0 hαL n r) (norm_nonneg _))
    calc |fderiv ℝ (fderiv ℝ ψ) (U q) (BN q) (BN q)|
        ≤ ‖fderiv ℝ (fderiv ℝ ψ) (U q) (BN q)‖ * ‖BN q‖ := (fderiv ℝ (fderiv ℝ ψ) _ _).le_opNorm _
      _ ≤ (‖fderiv ℝ (fderiv ℝ ψ) (U q)‖ * ‖BN q‖) * ‖BN q‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ ψ) _).le_opNorm _) (norm_nonneg _)
      _ ≤ (gaussianSmoothBoundTwo c * (Real.sqrt α * ‖q.2 r‖)) * (Real.sqrt α * ‖q.2 r‖) :=
          mul_le_mul (mul_le_mul hD2 hBN (norm_nonneg _) ha2) hBN (norm_nonneg _) (by positivity)
      _ = gaussianSmoothBoundTwo c * (Real.sqrt α * Real.sqrt α) * ‖q.2 r‖ ^ 2 := by ring
      _ = gaussianSmoothBoundTwo c * α * ‖q.2 r‖ ^ 2 := by rw [Real.mul_self_sqrt hα0]
  have hremD_int : Integrable remD μQ :=
    ((hψD_int.sub hψU_int).sub hD1_int).sub (hD2_int.const_mul (1 / 2 : ℝ))
  have hremN_int : Integrable remN μQ :=
    ((hψN_int.sub hψU_int).sub hN1_int).sub (hN2_int.const_mul (1 / 2 : ℝ))
  have hK_m := (measurable_lindebergHessWeight f α hS hh n r).comp hU_m
  have hKC_int : Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      ((lindebergHessWeight f α S h n r (U q))ᵀ * condCovMatrix P ξ (q.1 (r - 1))).trace) μQ := by
    refine integrable_of_meas_bdd_b (measurable_trace_transpose_mul hK_m
      ((measurable_condCovMatrix hnoise).comp ((measurable_pi_apply (r - 1)).comp measurable_fst)))
      (C := gaussianSmoothBoundTwo c * α * (4 * noiseCorrectorBound b C_Z ρ ^ 2)) fun q ↦ ?_
    rw [Real.norm_eq_abs]
    exact (Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm _ _).trans
      (mul_le_mul (opNorm_lindebergHessWeight_le hf hα0 hαL hc hS hlo hh n r _)
        (nuclearNorm_condCovMatrix_le hnoise _) (Matrix.nuclearNorm_nonneg _)
        (mul_nonneg ha2 hα0))
  have hKS_int : Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
      ((lindebergHessWeight f α S h n r (U q))ᵀ * sigmaM P π ξ).trace) μQ := by
    refine integrable_of_meas_bdd_b (measurable_trace_transpose_mul hK_m measurable_const)
      (C := gaussianSmoothBoundTwo c * α * Matrix.nuclearNorm (sigmaM P π ξ)) fun q ↦ ?_
    rw [Real.norm_eq_abs]
    exact (Matrix.abs_trace_transpose_mul_le_opNorm_mul_nuclearNorm _ _).trans
      (mul_le_mul_of_nonneg_right (opNorm_lindebergHessWeight_le hf hα0 hαL hc hS hlo hh n r _)
        (Matrix.nuclearNorm_nonneg _))
  have hpt : (fun q ↦ ψ (U q + BD q) - ψ (U q + BN q)) =
      fun q ↦ (fderiv ℝ ψ (U q) (BD q) - fderiv ℝ ψ (U q) (BN q)) +
        (1 / 2 : ℝ) * (fderiv ℝ (fderiv ℝ ψ) (U q) (BD q) (BD q) -
          fderiv ℝ (fderiv ℝ ψ) (U q) (BN q) (BN q)) + (remD q - remN q) := by
    ext q; dsimp only [remD, remN]; ring
  have hquad_eq : ∫ q, ((lindebergHessWeight f α S h n r (U q))ᵀ *
        (condCovMatrix P ξ (q.1 (r - 1)) - sigmaM P π ξ)).trace ∂μQ =
      ∫ q, fderiv ℝ (fderiv ℝ ψ) (U q) (BD q) (BD q) ∂μQ -
        ∫ q, fderiv ℝ (fderiv ℝ ψ) (U q) (BN q) (BN q) ∂μQ := by
    have htr_sub : (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
        ((lindebergHessWeight f α S h n r (U q))ᵀ *
          (condCovMatrix P ξ (q.1 (r - 1)) - sigmaM P π ξ)).trace) =
        fun q ↦ ((lindebergHessWeight f α S h n r (U q))ᵀ *
            condCovMatrix P ξ (q.1 (r - 1))).trace -
          ((lindebergHessWeight f α S h n r (U q))ᵀ * sigmaM P π ξ).trace := by
      ext q; rw [Matrix.mul_sub, Matrix.trace_sub]
    rw [htr_sub, integral_sub hKC_int hKS_int,
      integral_sndFDeriv_gaussianSmoothTarget_martingaleDiff_eq hf hnoise hα0 hαL hc hS hlo hh hr,
      integral_sndFDeriv_gaussianSmoothTarget_gauss_eq hf hnoise hpos hα0 hαL hc hS hlo hh n r]
  have hid_eq : ∫ q, (ψ (U q + BD q) - ψ (U q + BN q)) ∂μQ -
      (1 / 2 : ℝ) * ∫ q, ((lindebergHessWeight f α S h n r (U q))ᵀ *
        (condCovMatrix P ξ (q.1 (r - 1)) - sigmaM P π ξ)).trace ∂μQ =
      ∫ q, (remD q - remN q) ∂μQ := by
    have hint1 : Integrable (fun q ↦ fderiv ℝ ψ (U q) (BD q) - fderiv ℝ ψ (U q) (BN q)) μQ :=
      hD1_int.sub hN1_int
    have hint2 : Integrable (fun q ↦ (1 / 2 : ℝ) *
        (fderiv ℝ (fderiv ℝ ψ) (U q) (BD q) (BD q) -
          fderiv ℝ (fderiv ℝ ψ) (U q) (BN q) (BN q))) μQ :=
      (hD2_int.sub hN2_int).const_mul (1 / 2 : ℝ)
    have hint12 : Integrable (fun q ↦
        (fderiv ℝ ψ (U q) (BD q) - fderiv ℝ ψ (U q) (BN q)) + (1 / 2 : ℝ) *
          (fderiv ℝ (fderiv ℝ ψ) (U q) (BD q) (BD q) -
            fderiv ℝ (fderiv ℝ ψ) (U q) (BN q) (BN q))) μQ :=
      hint1.add hint2
    have hintR : Integrable (fun q ↦ remD q - remN q) μQ := hremD_int.sub hremN_int
    rw [hpt, integral_add hint12 hintR, integral_add hint1 hint2,
      integral_sub hD1_int hN1_int, integral_const_mul, integral_sub hD2_int hN2_int,
      integral_fderiv_gaussianSmoothTarget_martingaleDiff_eq_zero hf hnoise hα0 hαL hS hh hr,
      integral_fderiv_gaussianSmoothTarget_gauss_eq_zero hf hnoise hα0 hαL hS hh n r,
      sub_zero, zero_add, hquad_eq]
    ring
  rw [hid_eq, integral_sub hremD_int hremN_int]
  have hremD_le : |∫ q, remD q ∂μQ| ≤
      gaussianSmoothBoundThree c / 6 * α ^ (3 / 2 : ℝ) *
        (2 * noiseCorrectorBound b C_Z ρ) ^ 3 := by
    refine abs_integral_le_integral_abs.trans ((integral_mono_ae hremD_int.abs
      (integrable_const (gaussianSmoothBoundThree c / 6 * α ^ (3 / 2 : ℝ) *
        (2 * noiseCorrectorBound b C_Z ρ) ^ 3))
      (ae_of_all _ fun q ↦ ?_)).trans_eq (by simp))
    have htay := abs_taylor_gaussianSmoothTarget_le hc hS hlo hh (U q) (BD q)
    have hBD : ‖BD q‖ ≤ Real.sqrt α * (2 * noiseCorrectorBound b C_Z ρ) :=
      (norm_toEuclideanLin_le_local _ _).trans (mul_le_mul (norm_blockWeight_le hf hα0 hαL n r)
        (norm_martingaleDiff_le hnoise q.1 (r - 1)) (norm_nonneg _) (Real.sqrt_nonneg α))
    calc |remD q| ≤ gaussianSmoothBoundThree c / 6 * ‖BD q‖ ^ 3 := htay
      _ ≤ gaussianSmoothBoundThree c / 6 *
            (Real.sqrt α * (2 * noiseCorrectorBound b C_Z ρ)) ^ 3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hBD 3) (by positivity)
      _ = gaussianSmoothBoundThree c / 6 * Real.sqrt α ^ 3 *
            (2 * noiseCorrectorBound b C_Z ρ) ^ 3 := by ring
      _ = gaussianSmoothBoundThree c / 6 * α ^ (3 / 2 : ℝ) *
            (2 * noiseCorrectorBound b C_Z ρ) ^ 3 := by rw [sqrt_pow_three_eq hα0]
  have hremN_le : |∫ q, remN q ∂μQ| ≤
      gaussianSmoothBoundThree c / 6 * α ^ (3 / 2 : ℝ) *
        ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖ ^ 3
          ∂(ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ)) := by
    have hN3_int : Integrable (fun q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)) ↦
        ‖q.2 r‖ ^ 3) μQ :=
      (integrable_norm_pow_eval_lindebergGaussLaw P π ξ r 3).comp_snd μZ
    have hdom_int := hN3_int.const_mul (gaussianSmoothBoundThree c / 6 * α ^ (3 / 2 : ℝ))
    have hmono : ∫ q, |remN q| ∂μQ ≤
        ∫ q, (gaussianSmoothBoundThree c / 6 * α ^ (3 / 2 : ℝ)) * ‖q.2 r‖ ^ 3 ∂μQ := by
      refine integral_mono_ae hremN_int.abs hdom_int (ae_of_all _ fun q ↦ ?_)
      have htay := abs_taylor_gaussianSmoothTarget_le hc hS hlo hh (U q) (BN q)
      have hBN : ‖BN q‖ ≤ Real.sqrt α * ‖q.2 r‖ :=
        (norm_toEuclideanLin_le_local _ _).trans
          (mul_le_mul_of_nonneg_right (norm_blockWeight_le hf hα0 hαL n r) (norm_nonneg _))
      calc |remN q| ≤ gaussianSmoothBoundThree c / 6 * ‖BN q‖ ^ 3 := htay
        _ ≤ gaussianSmoothBoundThree c / 6 * (Real.sqrt α * ‖q.2 r‖) ^ 3 :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hBN 3) (by positivity)
        _ = gaussianSmoothBoundThree c / 6 * Real.sqrt α ^ 3 * ‖q.2 r‖ ^ 3 := by ring
        _ = (gaussianSmoothBoundThree c / 6 * α ^ (3 / 2 : ℝ)) * ‖q.2 r‖ ^ 3 := by
            rw [sqrt_pow_three_eq hα0]
    have hN_eval : ∫ q : (ℕ → Z) × (ℕ → EuclideanSpace ℝ (Fin d)), ‖q.2 r‖ ^ 3 ∂μQ =
        ∫ g : EuclideanSpace ℝ (Fin d), ‖g‖ ^ 3
          ∂(ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ)) := by
      have hint := MeasureTheory.integral_fun_snd
        (μ := μZ) (ν := μN) (fun ν : ℕ → EuclideanSpace ℝ (Fin d) ↦ ‖ν r‖ ^ 3)
      rw [probReal_univ, one_smul] at hint
      exact hint.trans (integral_norm_pow_eval_lindebergGaussLaw P π ξ r 3)
    calc |∫ q, remN q ∂μQ| ≤ ∫ q, |remN q| ∂μQ := abs_integral_le_integral_abs
      _ ≤ ∫ q, (gaussianSmoothBoundThree c / 6 * α ^ (3 / 2 : ℝ)) * ‖q.2 r‖ ^ 3 ∂μQ := hmono
      _ = gaussianSmoothBoundThree c / 6 * α ^ (3 / 2 : ℝ) * ∫ q, ‖q.2 r‖ ^ 3 ∂μQ :=
          integral_const_mul _ _
      _ = gaussianSmoothBoundThree c / 6 * α ^ (3 / 2 : ℝ) *
            ∫ g, ‖g‖ ^ 3 ∂(ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ)) := by
          rw [hN_eval]
  calc |∫ q, remD q ∂μQ - ∫ q, remN q ∂μQ|
      ≤ |∫ q, remD q ∂μQ| + |∫ q, remN q ∂μQ| := abs_sub _ _
    _ ≤ gaussianSmoothBoundThree c / 6 * α ^ (3 / 2 : ℝ) *
          (2 * noiseCorrectorBound b C_Z ρ) ^ 3 +
        gaussianSmoothBoundThree c / 6 * α ^ (3 / 2 : ℝ) *
          ∫ g, ‖g‖ ^ 3 ∂(ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ)) :=
        add_le_add hremD_le hremN_le
    _ = gaussianSmoothBoundThree c / 6 * α ^ (3 / 2 : ℝ) *
          ((2 * noiseCorrectorBound b C_Z ρ) ^ 3 +
            ∫ g, ‖g‖ ^ 3 ∂(ProbabilityTheory.multivariateGaussian 0 (sigmaM P π ξ))) := by ring

end OneStepTaylor

end Papers.arxiv_2609_39144
