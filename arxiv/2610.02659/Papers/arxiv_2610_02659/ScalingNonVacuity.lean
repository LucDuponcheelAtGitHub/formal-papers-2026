module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Piaseczny, Md Kamran Chowdhury
   Shisher, Shiqiang Wang, Christopher G. Brinton, "Distributed Learning with Selective State
   Space Models: Architecture-Aware Convergence Analysis", arXiv:2610.02659 (v2),
   https://arxiv.org/abs/2610.02659v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2610_02659.CommonLayerScaling
public import Papers.arxiv_2610_02659.Defs
public import Papers.arxiv_2610_02659.Extensions
public import Papers.arxiv_2610_02659.MultiLayerNonVacuity
public import Papers.arxiv_2610_02659.MultiLayerScaling
public import Papers.arxiv_2610_02659.SingleLayerGradient
public import Papers.arxiv_2610_02659.SingleLayerSmoothness
public import Papers.arxiv_2610_02659.SupplementaryConvergence

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Papers.arxiv_2610_02659.FederatedConvergence
import Papers.arxiv_2610_02659.FederatedEngine
import Papers.arxiv_2610_02659.MultiLayerConvergence
import Papers.arxiv_2610_02659.MultiLayerEnvelopes
import Papers.arxiv_2610_02659.MultiLayerGradient
import Papers.arxiv_2610_02659.StochasticOptimization
import TauCeti.Analysis.Calculus.Gradient

/-!
# Single- and Multi-Layer Scaling & `Asymptotics.IsBigO` Joint Non-Vacuity Witnesses

Concrete non-degenerate inhabitants (`Q = 2, N = 2, D = 2, K = 2, T = 2, E = 2, Ξ = 2`, sequence
length `S = 2`, `0 < heterogeneityTV`) for all four `Asymptotics.IsBigO` /
`Asymptotics.IsBigOWith` bundle structures (`SingleLayerFedAvgInstance`,
`MultiLayerGradInstance`, `MultiLayerCommonFedAvgInstance`, `MultiLayerCommonFedProxInstance`),
verifying strict RHS positivity and concrete instantiated rate bounds under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_02659.nvSLLEll`, `nvSLLSSM`, `nvSLGR`, `nvSLEta`: single-layer scaling
  non-vacuity parameters and admissible step size.
- `Papers.arxiv_2610_02659.nvSingleLayerFedAvgInstance`,
  `Papers.arxiv_2610_02659.nvMultiLayerGradInstance`,
  `Papers.arxiv_2610_02659.nvMultiLayerCommonFedAvgInstance`,
  `Papers.arxiv_2610_02659.nvMultiLayerCommonFedProxInstance`: concrete non-degenerate inhabitants
  of all four asymptotic rate-bundle structures.
- `Papers.arxiv_2610_02659.nonvacuous_bigO_instances`: joint non-vacuity theorem establishing
  non-trivial dimensions, `0 < heterogeneityTV`, strict positivity of every asymptotic RHS, and all
  six concrete `IsBigOWith` rate inequalities.

## Source correspondence

Supports the asymptotic scaling corollaries of `arXiv:2610.02659v2`:
- `section_files/theoretical_analysis.tex`.
- `appendix.tex`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_02659

open Asymptotics Filter MeasureTheory Metric Set
open scoped ENNReal Gradient Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

/-! ### Single-Layer Scaling Non-Vacuity Helpers -/

section ScalingNonVacuity

private local instance instMeasurableSingletonClassSeqPair {D : ℕ} :
    MeasurableSingletonClass (SeqPair D) :=
  ⟨fun ξ ↦ ⟨{seqPairEquivSigma D ξ}, MeasurableSpace.measurableSet_iInf.mpr fun S ↦ by
      change MeasurableSet (Sigma.mk S ⁻¹' {seqPairEquivSigma D ξ})
      by_cases hS : S = ξ.len
      · subst hS
        rw [show Sigma.mk ξ.len ⁻¹' {seqPairEquivSigma D ξ} = {(ξ.inputs, ξ.targets)} by
          ext p; simp [seqPairEquivSigma]]
        exact measurableSet_singleton _
      · rw [show Sigma.mk S ⁻¹' {seqPairEquivSigma D ξ} = ∅ by
          ext p; simp [seqPairEquivSigma, hS]]
        exact MeasurableSet.empty,
    by ext ξ'; simp [(seqPairEquivSigma D).injective.eq_iff]⟩⟩

private local instance instProbNvClient (k : Fin 2) :
    IsProbabilityMeasure (nvClientMeasure k) := by
  rw [nvClientMeasure_def]; infer_instance

/-- Token-loss gradient Lipschitz bound `L_ℓ > 0` for the single-layer scaling witness. -/
def nvSLLEll : ℝ := envHR 2 2 1 3 1 (Real.exp (-1 * nvDelta)) * 3 + 1

/-- Single-layer smoothness constant `L_{SSM}` for the scaling witness. -/
def nvSLLSSM : ℝ := ssmSmoothConst 2 2 1 3 3 4 nvSLLEll 1 1 (Real.exp (-1 * nvDelta))

/-- Single-layer gradient moment constant `G_{SSM}` for the scaling witness. -/
def nvSLGR : ℝ := ssmGradMomentConst 2 2 1 3 3 4 nvSLLEll 1 (Real.exp (-1 * nvDelta))

/-- Admissible single-layer step size `η > 0` satisfying FedAvg step-size hypotheses. -/
def nvSLEta : ℝ := min (1 / 2) (min (1 / (4 * nvSLGR + 1)) (1 / (5 * (nvSLLSSM + 1))))

/-- Base stability, bounded-input, and parameter-norm facts for the single-layer scaling
witness. -/
theorem nvSL_master_props :
    0 < nvDelta ∧ SeqTokenNormLe nvZ 1 ∧
    localNeighborhood nvW0 1 ⊆ ssmStabilitySet 2 2 1 nvDelta nvZ ∧
    (wDelta nvW0).l2OpNorm = 0 ∧ (wB nvW0).l2OpNorm ≤ 2 ∧ (wC nvW0).l2OpNorm ≤ 2 ∧
    ‖vecA nvW0‖ ≤ 3 := by
  have hδ : 0 < nvDelta := Real.log_pos (by linarith [Real.exp_pos (-1)])
  have hn0 : ‖nvVec0‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [nvVec0_def]
  have hn1 : ‖nvVec1‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [nvVec1_def]
  have hIn : SeqTokenNormLe nvZ 1 := ⟨by norm_num, fun ξ hξ ↦ by
    rcases hξ with rfl | rfl
    · exact ⟨by decide, fun _ ↦ hn0.le⟩
    · exact ⟨by decide, fun _ ↦ hn1.le⟩⟩
  have hfrob1 : frobeniusNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ 2 :=
    (sq_le_sq₀ (frobeniusNorm_nonneg _) (by norm_num)).mp <| by
      rw [frobeniusNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
  have hwD0 : (wDelta nvW0).l2OpNorm = 0 :=
    le_antisymm ((l2OpNorm_le_frobeniusNorm _).trans (by simp [nvW0_def]))
      (Matrix.l2OpNorm_nonneg _)
  refine ⟨hδ, hIn, fun W hW ↦ ⟨fun n ↦ ?_, fun ξ hξ t d ↦ ?_⟩, hwD0,
    (l2OpNorm_le_frobeniusNorm _).trans (by simpa [nvW0_def] using hfrob1),
    (l2OpNorm_le_frobeniusNorm _).trans (by simpa [nvW0_def] using hfrob1),
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [nvW0_def]; norm_num)⟩
  · have hdiff := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (vecA (W - nvW0)) n :
      |(vecA (W - nvW0)).ofLp n| ≤ ‖vecA (W - nvW0)‖).trans ((norm_vecA_le _).trans hW)
    rw [show (vecA W).ofLp n = -2 + (vecA (W - nvW0)).ofLp n by
      rw [show vecA W = vecA nvW0 + vecA (W - nvW0) by simp]
      change (vecA nvW0).ofLp n + (vecA (W - nvW0)).ofLp n = _; simp [nvW0_def]]
    linarith [(abs_le.mp hdiff).2]
  · have hwDW : (wDelta W).l2OpNorm ≤ 1 := by
      linarith [l2OpNorm_wDelta_le_of_mem_localNeighborhood hW]
    set v := Matrix.toEuclideanRectCLM (wDelta W) (ξ.inputs t)
    have hv : |v.ofLp d| ≤ 1 :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v d : |v.ofLp d| ≤ ‖v‖).trans <|
      ((Matrix.toEuclideanRectCLM (wDelta W)).le_opNorm _).trans
      ((mul_le_mul hwDW ((hIn.2 ξ hξ).2 t) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
    change nvDelta ≤ Real.softplus (v.ofLp d); rw [nvDelta_def, Real.softplus_def]
    exact Real.log_le_log (by positivity)
      (add_le_add_right (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hv).1])) 1)

private theorem nvSL_loss_reg {W : SSMWeights 2 2} (hW : W ∈ localNeighborhood nvW0 1) :
    SingleLayerLossRegularity nvEll nvZ W nvSLLEll 1 := by
  obtain ⟨hδ, hIn, hStab1, _⟩ := nvSL_master_props
  have hρ1 : Real.exp (-1 * nvDelta) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hHR0 := envHR_nonneg 2 2 zero_le_one (by norm_num : (0 : ℝ) ≤ 3) zero_le_one hρ1
  refine ⟨by rw [nvSLLEll]; linarith, zero_lt_one,
    fun _ _ _ ↦ contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ),
    fun ξ hξ t ↦ ⟨?_, ?_⟩⟩
  · rw [nv_grad_ell]
    have hwDW : (wDelta W).l2OpNorm ≤ 1 := by
      linarith [l2OpNorm_wDelta_le_of_mem_localNeighborhood hW]
    have hwBW : (wB W).l2OpNorm ≤ 3 := by linarith [l2OpNorm_wB_le_of_mem_localNeighborhood hW]
    have hwCW : (wC W).l2OpNorm ≤ 3 := by linarith [l2OpNorm_wC_le_of_mem_localNeighborhood hW]
    have hH : frobeniusNorm (ssmHiddenState W ξ.inputs t) ≤
        envHR 2 2 1 3 1 (Real.exp (-1 * nvDelta)) := by
      refine (frobeniusNorm_ssmStatePrefix_le zero_lt_one hδ (hStab1 hW) hIn hξ
        (t.val + 1)).trans ?_
      rw [envHR_def]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul (ssmKB_le_envMKB hwBW 1) (ssmKDelta_le_envMKDelta hwDW zero_le_one)
          (ssmKDelta_nonneg W zero_le_one) ((ssmKB_nonneg W 1).trans (ssmKB_le_envMKB hwBW 1)))
        (Real.sqrt_nonneg _)) (sub_pos.mpr hρ1).le
    have hC : ‖ssmVecC W (ξ.inputs t)‖ ≤ 3 :=
      ((Matrix.toEuclideanRectCLM (wC W)).le_opNorm _).trans
      ((mul_le_mul hwCW ((hIn.2 ξ hξ).2 t) (norm_nonneg _) (by norm_num)).trans_eq (mul_one 3))
    have hop : (Matrix.toEuclideanRectCLM (ssmHiddenState W ξ.inputs t)ᵀ).opNorm ≤
        frobeniusNorm (ssmHiddenState W ξ.inputs t) := by
      change ((ssmHiddenState W ξ.inputs t)ᵀ).l2OpNorm ≤ _
      rw [Matrix.l2OpNorm_transpose]; exact l2OpNorm_le_frobeniusNorm _
    have hout : ‖ssmOutput W ξ.inputs t‖ ≤ envHR 2 2 1 3 1 (Real.exp (-1 * nvDelta)) * 3 := by
      rw [ssmOutput_def]
      exact ((Matrix.toEuclideanRectCLM (ssmHiddenState W ξ.inputs t)ᵀ).le_opNorm _).trans
        ((mul_le_mul hop hC (norm_nonneg _) (frobeniusNorm_nonneg _)).trans
          (mul_le_mul hH le_rfl (by norm_num) hHR0))
    have htarg : ‖ξ.targets t‖ ≤ 1 := by
      rcases hξ with rfl | rfl
      · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [nvSeq0_def, nvVec0_def]
      · simp [nvSeq1_def]
    exact (norm_sub_le _ _).trans (by rw [nvSLLEll]; linarith)
  · have hge : ∇ (fun u ↦ nvEll t.val u (ξ.targets t)) = fun y ↦ y - ξ.targets t :=
      funext fun y ↦ nv_grad_ell t.val y (ξ.targets t)
    have hf : HasFDerivAt (fun y ↦ y - ξ.targets t) (ContinuousLinearMap.id ℝ _)
        (ssmOutput W ξ.inputs t) := (hasFDerivAt_id (ssmOutput W ξ.inputs t)).sub_const _
    dsimp only; rw [hge, hf.fderiv]; exact ContinuousLinearMap.norm_id_le

private theorem nvSL_unbiased (k : Fin 2) (S : Set (SSMWeights 2 2)) :
    UnbiasedGradOn (ssmSeqLoss nvEll) (nvClientMeasure k)
      (ssmClientLoss nvEll (nvClientMeasure k)) S := fun W _ ↦ by
  set ξ_k := if k = 0 then nvSeq0 else nvSeq1
  have hLk : (ssmClientLoss nvEll (nvClientMeasure k) : SSMWeights 2 2 → ℝ) =
      fun V ↦ ssmSeqLoss nvEll V ξ_k :=
    funext fun V ↦ by
      dsimp only [ξ_k]; rw [nvClientMeasure_def, ssmClientLoss_def, integral_dirac]
  have hc2 : ContDiff ℝ 2 (fun (V : SSMWeights 2 2) ↦ ssmSeqLoss nvEll V ξ_k) :=
    contDiff_ssmSeqLoss fun _ ↦ contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  refine ⟨by rw [hLk]; exact hc2.contDiffAt.differentiableAt (by simp), integrable_dirac (by simp),
    ?_⟩
  rw [hLk]; dsimp only [ξ_k]; rw [nvClientMeasure_def, integral_dirac]

/-- Positivity and step-size inequalities for `nvSLLEll`, `nvSLLSSM`, `nvSLGR`, and `nvSLEta`. -/
theorem nvSL_constants :
    (0 ≤ Real.exp (-1 * nvDelta) ∧ Real.exp (-1 * nvDelta) < 1) ∧
    0 ≤ nvSLLEll ∧ 0 ≤ nvSLLSSM ∧ 0 ≤ nvSLGR ∧ 0 < nvSLEta ∧ nvSLEta ≤ 1 / 2 ∧
    2 * nvSLEta * nvSLGR ≤ 1 / 2 ∧ nvSLEta * (nvSLLSSM + 1) ≤ 1 / 5 := by
  obtain ⟨hδ, _⟩ := nvSL_master_props
  have hρ0 : 0 ≤ Real.exp (-1 * nvDelta) := (Real.exp_pos _).le
  have hρ1 : Real.exp (-1 * nvDelta) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hLell0 : 0 ≤ nvSLLEll := (nvSL_loss_reg (W := nvW0) (by simp)).1.le
  have hL0 : 0 ≤ nvSLLSSM := ssmSmoothConst_nonneg 2 2 zero_le_one (by norm_num) (by norm_num)
    (by norm_num) hLell0 zero_le_one zero_le_one hρ0 hρ1
  have hG0 : 0 ≤ nvSLGR := ssmGradMomentConst_nonneg 2 2 zero_le_one (by norm_num) (by norm_num)
    (by norm_num) hLell0 zero_le_one hρ0 hρ1
  have hη0 : 0 < nvSLEta := lt_min (by norm_num)
    (lt_min (div_pos zero_lt_one (by linarith)) (div_pos zero_lt_one (by linarith)))
  refine ⟨⟨hρ0, hρ1⟩, hLell0, hL0, hG0, hη0, min_le_left _ _, ?_, ?_⟩
  · have h1 : nvSLEta ≤ 1 / (4 * nvSLGR + 1) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by linarith)] at h1; nlinarith
  · have h2 : nvSLEta ≤ 1 / (5 * (nvSLLSSM + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h2; linarith

private theorem nvSL_traj_prox_zero :
    ∀ᵐ ω ∂trajectoryMeasure 2 2 2 nvClientMeasure, ∀ r : Fin 2,
      let W_r := fedProxGlobal nvWeights (ssmSeqLoss nvEll) nvSLEta 0 nvW0 ω r.val
      (∀ e ≤ 2, ∀ k : Fin 2,
        fedProxLocal nvWeights (ssmSeqLoss nvEll) nvSLEta 0 nvW0 ω r e k ∈
          localNeighborhood W_r (1 / 2)) ∧
      localNeighborhood W_r (1 / 2) ⊆ ssmStabilitySet 2 2 1 nvDelta nvZ ∧
      (wDelta W_r).l2OpNorm + 1 / 2 ≤ 1 ∧ (wB W_r).l2OpNorm + 1 / 2 ≤ 3 ∧
      (wC W_r).l2OpNorm + 1 / 2 ≤ 3 ∧ ‖vecA W_r‖ + 1 / 2 ≤ 4 ∧
      (∀ W ∈ localNeighborhood W_r (1 / 2), SingleLayerLossRegularity nvEll nvZ W nvSLLEll 1) ∧
      (∀ k : Fin 2, UnbiasedGradOn (ssmSeqLoss nvEll) (nvClientMeasure k)
        (ssmClientLoss nvEll (nvClientMeasure k)) (localNeighborhood W_r (1 / 2))) := by
  obtain ⟨hδ, hIn, hStab1, _⟩ := nvSL_master_props
  obtain ⟨_, _, _, hG_nn, hη_pos, _, hη_drift, _⟩ := nvSL_constants
  have hZ : ∀ k : Fin 2, nvClientMeasure k nvZᶜ = 0 := fun k ↦ by
    have hmem : (if k = 0 then nvSeq0 else nvSeq1) ∈ nvZ := by split_ifs <;> simp [nvZ_def]
    simp [nvClientMeasure_def, hmem]
  have hSubBall : ∀ {W_r : SSMWeights 2 2}, W_r ∈ localNeighborhood nvW0 (1 / 2) →
      localNeighborhood W_r (1 / 2) ⊆ localNeighborhood nvW0 1 := fun {W_r} hWr U hU ↦
    mem_localNeighborhood_iff.mpr <| by
      rw [show U - nvW0 = (U - W_r) + (W_r - nvW0) by abel]
      linarith [norm_add_le (U - W_r) (W_r - nvW0), mem_localNeighborhood_iff.mp hU,
        mem_localNeighborhood_iff.mp hWr]
  have hGrad1 : ∀ W ∈ localNeighborhood nvW0 1, ∀ ξ ∈ nvZ,
      ‖∇ (fun V ↦ ssmSeqLoss nvEll V ξ) W‖ ≤ nvSLGR := fun W hW ξ hξ ↦
    ssm_seq_grad_le_ssmGradMomentConst zero_lt_one hδ hStab1 (fun _ ↦ nvSL_loss_reg) hIn
      (fun _ hU ↦ by linarith [l2OpNorm_wDelta_le_of_mem_localNeighborhood hU])
      (fun _ hU ↦ by linarith [l2OpNorm_wB_le_of_mem_localNeighborhood hU])
      (fun _ hU ↦ by linarith [l2OpNorm_wC_le_of_mem_localNeighborhood hU])
      (fun _ hU ↦ by linarith [norm_vecA_le_of_mem_localNeighborhood hU]) hW hξ
  have hRound : ∀ {W_r : SSMWeights 2 2}, W_r ∈ localNeighborhood nvW0 (1 / 2) →
      ∀ {ω_r : RoundSample 2 2 2 2}, (∀ e k i, ω_r e k i ∈ nvZ) →
      (∀ e ≤ 2, ∀ k : Fin 2,
        fedProxRoundLocal (ssmSeqLoss nvEll) nvSLEta 0 W_r ω_r e k ∈
          localNeighborhood W_r (1 / 2)) ∧
      fedProxRoundAgg nvWeights (ssmSeqLoss nvEll) nvSLEta 0 W_r ω_r ∈
        localNeighborhood W_r (1 / 2) := fun {W_r} hWr {ω_r} hωr ↦ by
    set loc := fedProxRoundLocal (ssmSeqLoss nvEll) nvSLEta 0 W_r ω_r
    have hLoc : ∀ e ≤ 2, ∀ k : Fin 2, ‖loc e k - W_r‖ ≤ (e : ℝ) * nvSLEta * nvSLGR ∧
        loc e k ∈ localNeighborhood W_r (1 / 2) := fun e he k ↦ by
      induction e with
      | zero => simp [loc]
      | succ e ih =>
        have he2 : e < 2 := Nat.lt_of_succ_le he; obtain ⟨hdist, hmem⟩ := ih he2.le
        have hg := miniBatchGrad_norm_le (L_seq := ssmSeqLoss nvEll) (by decide) fun i ↦
          hGrad1 _ (hSubBall hWr hmem) _ (hωr ⟨e, he2⟩ k i)
        have hstep : ‖loc (e + 1) k - W_r‖ ≤ ((e + 1 : ℕ) : ℝ) * nvSLEta * nvSLGR := by
          rw [show loc (e + 1) k - W_r = (1 - nvSLEta * 0) • (loc e k - W_r) -
              nvSLEta • miniBatchGrad (ssmSeqLoss nvEll) (loc e k) (ω_r ⟨e, he2⟩ k) by
            dsimp [loc]; rw [fedProxRoundLocal_succ_of_lt _ _ _ _ _ he2 k]; module]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, norm_smul, show (1 - nvSLEta * 0 : ℝ) = 1 by ring, norm_one, one_mul,
            Real.norm_of_nonneg hη_pos.le]
          exact (add_le_add hdist (mul_le_mul_of_nonneg_left hg hη_pos.le)).trans_eq
            (by push_cast; ring)
        exact ⟨hstep, mem_localNeighborhood_iff.mpr (hstep.trans (by
          have : ((e + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast he
          nlinarith [mul_nonneg hη_pos.le hG_nn]))⟩
    exact ⟨fun e he k ↦ (hLoc e he k).2, fedProxRoundAgg_sub_norm_le
      (fun _ ↦ by norm_num [nvWeights_def]) (by norm_num [Fin.sum_univ_two, nvWeights_def])
      fun k ↦ (hLoc 2 le_rfl k).2⟩
  filter_upwards [ae_trajectoryMeasure_mem hZ] with ω hω r
  have hWr : fedProxGlobal nvWeights (ssmSeqLoss nvEll) nvSLEta 0 nvW0 ω r.val ∈
      localNeighborhood nvW0 (1 / 2) := by
    fin_cases r
    · simp
    · change fedProxGlobal nvWeights (ssmSeqLoss nvEll) nvSLEta 0 nvW0 ω 1 ∈ _
      rw [fedProxGlobal_succ_of_lt _ _ _ _ _ _ (by decide : 0 < 2), fedProxGlobal_zero]
      exact (hRound (by simp) (hω 0)).2
  exact ⟨(hRound hWr (hω r)).1, (hSubBall hWr).trans hStab1,
    by linarith [l2OpNorm_wDelta_le_of_mem_localNeighborhood hWr],
    by linarith [l2OpNorm_wB_le_of_mem_localNeighborhood hWr],
    by linarith [l2OpNorm_wC_le_of_mem_localNeighborhood hWr],
    by linarith [norm_vecA_le_of_mem_localNeighborhood hWr],
    fun _ hW ↦ nvSL_loss_reg (hSubBall hWr hW), fun k ↦ nvSL_unbiased k _⟩

/-- Almost-sure trajectory invariants along single-layer FedAvg iterates on `(nvW0, nvSLEta)`. -/
theorem nvSL_traj_avg :
    ∀ᵐ ω ∂trajectoryMeasure 2 2 2 nvClientMeasure, ∀ r : Fin 2,
      let W_r := fedAvgGlobal nvWeights (ssmSeqLoss nvEll) nvSLEta nvW0 ω r.val
      (∀ e ≤ 2, ∀ k : Fin 2,
        fedAvgLocal nvWeights (ssmSeqLoss nvEll) nvSLEta nvW0 ω r e k ∈
          localNeighborhood W_r (1 / 2)) ∧
      localNeighborhood W_r (1 / 2) ⊆ ssmStabilitySet 2 2 1 nvDelta nvZ ∧
      (wDelta W_r).l2OpNorm + 1 / 2 ≤ 1 ∧ (wB W_r).l2OpNorm + 1 / 2 ≤ 3 ∧
      (wC W_r).l2OpNorm + 1 / 2 ≤ 3 ∧ ‖vecA W_r‖ + 1 / 2 ≤ 4 ∧
      (∀ W ∈ localNeighborhood W_r (1 / 2), SingleLayerLossRegularity nvEll nvZ W nvSLLEll 1) ∧
      (∀ k : Fin 2, UnbiasedGradOn (ssmSeqLoss nvEll) (nvClientMeasure k)
        (ssmClientLoss nvEll (nvClientMeasure k)) (localNeighborhood W_r (1 / 2))) :=
  nvSL_traj_prox_zero.mono fun ω hω r ↦ by
    dsimp only; rw [fedAvgGlobal_eq_fedProx_zero]
    simp_rw [fedAvgLocal_eq_fedProx_zero]; exact hω r

/-- Nonnegativity lower bound `0 ≤ f(W)` on the single-layer global objective. -/
theorem nvSL_hf_low (W : SSMWeights 2 2) :
    0 ≤ federatedGlobalObj nvWeights (fun k ↦ ssmClientLoss nvEll (nvClientMeasure k)) W :=
  Finset.sum_nonneg fun k _ ↦ mul_nonneg (by norm_num [nvWeights_def]) <| by
    dsimp only; rw [nvClientMeasure_def, ssmClientLoss_def, integral_dirac, ssmSeqLoss_def]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ by simp only [nvEll_def]; positivity)

/-! ### Non-Degenerate `IsBigO` Instance Bundle Inhabitants -/

/-- Step-size feasibility checks for `nvMultiLayerCommonFedProxInstance`. -/
theorem nvML_prox_step_conds :
    let hQ : 1 ≤ 2 := by decide
    let G_R := multiLayerGradMomentConst 2 2 nvMLMD nvMLMB nvMLMC nvMLMA nvMLLEll nvMLLx
      nvMLGamma nvMLDelta
    let R_mu := multiLayerFedProxRadius nvMLR G_R 1 nvMLEta 2
    let L_hat_mu := commonHatL 2 2
      (finMax hQ (multiLayerFedProxReducedEnv nvMLMD nvMLR R_mu))
      (finMax hQ (multiLayerFedProxReducedEnv nvMLMB nvMLR R_mu))
      (finMax hQ (multiLayerFedProxReducedEnv nvMLMC nvMLR R_mu))
      (finMax hQ (multiLayerFedProxReducedEnv nvMLMA nvMLR R_mu))
      nvMLLEll 1 (finMax hQ nvMLLx) (finMax hQ (mlRho nvMLGamma nvMLDelta)) 2
    (0 ≤ L_hat_mu ∧
      (∀ q : Fin 2, 1 / 2 ≤ multiLayerFedProxReducedEnv nvMLMB nvMLR R_mu q) ∧
      (∀ q : Fin 2, 0 ≤ multiLayerFedProxReducedEnv nvMLMD nvMLR R_mu q) ∧
      (∀ q : Fin 2, 0 ≤ multiLayerFedProxReducedEnv nvMLMC nvMLR R_mu q) ∧
      (∀ q : Fin 2, 0 ≤ multiLayerFedProxReducedEnv nvMLMA nvMLR R_mu q)) ∧
    nvMLEta * (2 : ℝ) * L_hat_mu ≤ 1 / 2 ∧
    12 * nvMLEta ^ 2 * (L_hat_mu + 1) ^ 2 * (2 : ℝ) * ((2 : ℝ) - 1) ≤ 1 := by
  intro hQ G_R R_mu L_hat_mu
  obtain ⟨hGR0, _, hη0, hη12, _, hη_L, hLx_c0, hρ_c0, hρ_c1⟩ := nvML_constants
  obtain ⟨hLell0, _, _, _, _, _, _, _, hR_pos, _, _, _, _⟩ := nvML_setup_props
  have hRmu0 : ∀ q, 0 ≤ R_mu q := fun q ↦
    multiLayerFedProxRadius_nonneg (hR_pos q).le hGR0 zero_lt_one hη0.le (by linarith) 2
  have hRmu_le : ∀ q, R_mu q ≤ nvMLR q := multiLayerFedProxRadius_le_left nvMLR G_R 1 nvMLEta 2
  have hMD0 : ∀ q, 0 ≤ multiLayerFedProxReducedEnv nvMLMD nvMLR R_mu q := fun q ↦
    multiLayerFedProxReducedEnv_nonneg (by change (1 / 2 : ℝ) ≤ 1; norm_num) (hRmu0 q)
  have hMB0 : ∀ q, 0 ≤ multiLayerFedProxReducedEnv nvMLMB nvMLR R_mu q := fun q ↦
    multiLayerFedProxReducedEnv_nonneg (by change (1 / 2 : ℝ) ≤ 3; norm_num) (hRmu0 q)
  have hMC0 : ∀ q, 0 ≤ multiLayerFedProxReducedEnv nvMLMC nvMLR R_mu q := fun q ↦
    multiLayerFedProxReducedEnv_nonneg (by change (1 / 2 : ℝ) ≤ 3; norm_num) (hRmu0 q)
  have hMA0 : ∀ q, 0 ≤ multiLayerFedProxReducedEnv nvMLMA nvMLR R_mu q := fun q ↦
    multiLayerFedProxReducedEnv_nonneg (by change (1 / 2 : ℝ) ≤ 4; norm_num) (hRmu0 q)
  have hMB_pos : ∀ q : Fin 2, 1 / 2 ≤ multiLayerFedProxReducedEnv nvMLMB nvMLR R_mu q := fun q ↦ by
    rw [multiLayerFedProxReducedEnv_def, fedProxReducedEnv_def]
    linarith [hRmu0 q, show nvMLMB q = 3 from rfl, show nvMLR q = 1 / 2 from rfl]
  have hMD_le : finMax hQ (multiLayerFedProxReducedEnv nvMLMD nvMLR R_mu) ≤ 1 :=
    Finset.sup'_le _ _ fun q _ ↦ multiLayerFedProxReducedEnv_le nvMLMD (hRmu_le q)
  have hMB_le : finMax hQ (multiLayerFedProxReducedEnv nvMLMB nvMLR R_mu) ≤ 3 :=
    Finset.sup'_le _ _ fun q _ ↦ multiLayerFedProxReducedEnv_le nvMLMB (hRmu_le q)
  have hMC_le : finMax hQ (multiLayerFedProxReducedEnv nvMLMC nvMLR R_mu) ≤ 3 :=
    Finset.sup'_le _ _ fun q _ ↦ multiLayerFedProxReducedEnv_le nvMLMC (hRmu_le q)
  have hMA_le : finMax hQ (multiLayerFedProxReducedEnv nvMLMA nvMLR R_mu) ≤ 4 :=
    Finset.sup'_le _ _ fun q _ ↦ multiLayerFedProxReducedEnv_le nvMLMA (hRmu_le q)
  have hLhat_mu_nn : 0 ≤ L_hat_mu := commonHatL_nonneg 2 2 (finMax_nonneg hQ hMD0)
    (finMax_nonneg hQ hMB0) (finMax_nonneg hQ hMC0) (finMax_nonneg hQ hMA0) hLell0 zero_le_one
    hLx_c0 hρ_c0 hρ_c1 2
  have hLhat_mu_le : L_hat_mu ≤ nvMLLhatMax := by
    change L_hat_mu ≤ commonHatL 2 2 1 3 3 4 nvMLLEll 1 (finMax (by decide : 1 ≤ 2) nvMLLx)
      (finMax (by decide : 1 ≤ 2) (mlRho nvMLGamma nvMLDelta)) 2
    exact commonHatL_mono_env (finMax_nonneg hQ hMD0) hMD_le (finMax_nonneg hQ hMB0) hMB_le
      (finMax_nonneg hQ hMC0) hMC_le (finMax_nonneg hQ hMA0) hMA_le hLell0 zero_le_one
      hLx_c0 hρ_c0 hρ_c1 2
  have hProxHat_sq : (nvMLEta * (L_hat_mu + 1)) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  refine ⟨⟨hLhat_mu_nn, hMB_pos, hMD0, hMC0, hMA0⟩, ?_, ?_⟩
  · nlinarith
  · linarith [show nvMLEta ^ 2 * (L_hat_mu + 1) ^ 2 = (nvMLEta * (L_hat_mu + 1)) ^ 2 by ring]

/-- Concrete non-degenerate inhabitant of `SingleLayerFedAvgInstance 2 2 nvSLLEll 1 1`
with `T = E = K = Ξ = 2` and `0 < heterogeneityTV`. -/
def nvSingleLayerFedAvgInstance : SingleLayerFedAvgInstance 2 2 nvSLLEll 1 1 where
  T := 2
  E := 2
  K := 2
  Ξ := 2
  p := nvWeights
  hp_nn := fun _ ↦ by norm_num [nvWeights_def]
  hp_sum := by norm_num [Fin.sum_univ_two, nvWeights_def]
  P := nvClientMeasure
  instP := fun k ↦ by rw [nvClientMeasure_def]; infer_instance
  Z := nvZ
  hZ := fun k ↦ by
    have hmem : (if k = 0 then nvSeq0 else nvSeq1) ∈ nvZ := by split_ifs <;> simp [nvZ_def]
    simp [nvClientMeasure_def, hmem]
  ell := nvEll
  L_client := fun k ↦ ssmClientLoss nvEll (nvClientMeasure k)
  W0 := nvW0
  f_star := 0
  η := nvSLEta
  R := 1 / 2
  γ := 1
  δ := nvDelta
  M_Delta := 1
  M_B := 3
  M_C := 3
  M_A := 4
  hT := by decide
  hE := by decide
  hΞ := by decide
  hη := nvSL_constants.2.2.2.2.1
  hR := by norm_num
  hγ := zero_lt_one
  hδ := nvSL_master_props.1
  hf_low := nvSL_hf_low
  hIn := nvSL_master_props.2.1
  hTraj := nvSL_traj_avg
  hη_step1 := by
    obtain ⟨_, _, hL0, _, hη0, _, _, hηL⟩ := nvSL_constants
    change nvSLEta * (2 : ℝ) * nvSLLSSM ≤ 1 / 2
    nlinarith
  hη_step2 := by
    obtain ⟨_, _, hL0, _, hη0, _, _, hηL⟩ := nvSL_constants
    have hsq : (nvSLEta * nvSLLSSM) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hη0.le hL0) (by nlinarith) 2
    change 12 * nvSLEta ^ 2 * nvSLLSSM ^ 2 * (2 : ℝ) * ((2 : ℝ) - 1) ≤ 1
    linarith [show nvSLEta ^ 2 * nvSLLSSM ^ 2 = (nvSLEta * nvSLLSSM) ^ 2 by ring]

/-- Concrete non-degenerate depth-`2` inhabitant of `MultiLayerGradInstance 2 2 nvMLLEll nvMLLx1`
with `Q = N = D = 2` and `S = 2`. -/
def nvMultiLayerGradInstance : MultiLayerGradInstance 2 2 nvMLLEll nvMLLx1 where
  Q := 2
  γ := nvMLGamma
  δ := nvMLDelta
  L_x_q := nvMLLx
  Z := nvZ
  ell := nvEll
  W := nvMLW0
  H_ell := 1
  ξ := nvSeq0
  M_Delta := 1
  M_B := 3
  M_C := 3
  M_A := 4
  ρ := finMax (by decide : 1 ≤ 2) (mlRho nvMLGamma nvMLDelta)
  hγ := fun _ ↦ zero_lt_one
  hδ := fun q ↦ by
    obtain ⟨hδ0, _, hδ1, _, _, _, _, _⟩ := nvML_base_props
    fin_cases q <;> [exact hδ0; exact hδ1]
  hStab := (nvML_nbhd_props (W := nvMLW0) (mem_multiLayerNeighborhood_iff.mpr fun _ ↦ by simp)).2.1
  hLoss :=
    (nvML_nbhd_props (W := nvMLW0) (mem_multiLayerNeighborhood_iff.mpr fun _ ↦ by simp)).2.2.2
  hIn :=
    (nvML_nbhd_props (W := nvMLW0) (mem_multiLayerNeighborhood_iff.mpr fun _ ↦ by simp)).2.2.1
  hξ := by simp [nvZ_def]
  hMD0 := zero_le_one
  hMD := fun q ↦
    (nvML_nbhd_props (W := nvMLW0) (mem_multiLayerNeighborhood_iff.mpr fun _ ↦ by simp)).1 q |>.1
  hMB0 := by norm_num
  hMB := fun q ↦
    (nvML_nbhd_props (W := nvMLW0) (mem_multiLayerNeighborhood_iff.mpr fun _ ↦ by simp)).1 q |>.2.1
  hMC0 := by norm_num
  hMC := fun q ↦
    (nvML_nbhd_props (W := nvMLW0)
      (mem_multiLayerNeighborhood_iff.mpr fun _ ↦ by simp)).1 q |>.2.2.1
  hMA0 := by norm_num
  hMA := fun q ↦
    (nvML_nbhd_props (W := nvMLW0)
      (mem_multiLayerNeighborhood_iff.mpr fun _ ↦ by simp)).1 q |>.2.2.2
  hLx0 := nvML_base_props.2.1.le
  hLx := fun q ↦ by
    obtain ⟨hδ0, _, _, _, _, _, _, _⟩ := nvML_base_props
    have hρ01 : Real.exp (-1 * nvDelta) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hHR0 := envHR_nonneg 2 2 zero_le_one (by norm_num : (0 : ℝ) ≤ 3) zero_le_one hρ01
    fin_cases q
    · change 1 ≤ envHR 2 2 1 3 1 (Real.exp (-1 * nvDelta)) * 3 + 1; linarith
    · exact le_rfl
  hρ0 := by obtain ⟨_, _, _, _, _, _, _, hρ0, _⟩ := nvML_constants; exact hρ0
  hρ := fun q ↦ le_finMax (by decide : 1 ≤ 2) (mlRho nvMLGamma nvMLDelta) q
  hρ1 := by obtain ⟨_, _, _, _, _, _, _, _, hρ1⟩ := nvML_constants; exact hρ1

/-- Concrete non-degenerate depth-`2` inhabitant of `MultiLayerCommonFedAvgInstance`
with `Q = N = D = K = T = E = Ξ = 2` and `0 < heterogeneityTV`. -/
def nvMultiLayerCommonFedAvgInstance : MultiLayerCommonFedAvgInstance where
  Q := 2
  N := 2
  D := 2
  T := 2
  E := 2
  K := 2
  Ξ := 2
  hQ := by decide
  p := nvWeights
  hp_nn := fun _ ↦ by norm_num [nvWeights_def]
  hp_sum := by norm_num [Fin.sum_univ_two, nvWeights_def]
  P := nvClientMeasure
  instP := fun k ↦ by rw [nvClientMeasure_def]; infer_instance
  Z := nvZ
  hZ := fun k ↦ by
    have hmem : (if k = 0 then nvSeq0 else nvSeq1) ∈ nvZ := by split_ifs <;> simp [nvZ_def]
    simp [nvClientMeasure_def, hmem]
  ell := nvEll
  L_client := fun k ↦ multiLayerClientLoss nvEll (nvClientMeasure k)
  W0 := nvMLW0
  f_star := 0
  η := nvMLEta
  L_ell := nvMLLEll
  H_ell := 1
  R_vec := nvMLR
  γ := nvMLGamma
  δ := nvMLDelta
  M_Delta_q := nvMLMD
  M_B_q := nvMLMB
  M_C_q := nvMLMC
  M_A_q := nvMLMA
  L_x_q := nvMLLx
  hT := by decide
  hE := by decide
  hΞ := by decide
  hη := by obtain ⟨_, _, hη0, _⟩ := nvML_constants; exact hη0
  hR := fun _ ↦ by change 0 < (1 / 2 : ℝ); norm_num
  hγ := fun _ ↦ zero_lt_one
  hδ := fun q ↦ by
    obtain ⟨hδ0, _, hδ1, _, _, _, _, _⟩ := nvML_base_props
    fin_cases q <;> [exact hδ0; exact hδ1]
  hf_low := by
    obtain ⟨_, _, _, _, _, _, _, hf_low, _⟩ := nvML_setup_props
    exact hf_low
  hTraj := nvML_traj_avg
  hη_step1 := by
    obtain ⟨_, _, hη0, _, _, hη_L, _, _, _⟩ := nvML_constants
    obtain ⟨_, hL_hat_nn, _, hL_hat_le⟩ := nvML_Lhat_bound
    nlinarith
  hη_step2 := by
    obtain ⟨_, hMax_nn, hη0, _, _, hη_L, _, _, _⟩ := nvML_constants
    obtain ⟨_, hL_hat_nn, _, hL_hat_le⟩ := nvML_Lhat_bound
    have hη_max : nvMLEta * nvMLLhatMax ≤ 1 / 5 := by nlinarith
    have hsq : (nvMLEta * nvMLLhatMax) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hη0.le hMax_nn) hη_max 2
    have hbound : 12 * nvMLEta ^ 2 * nvMLLhatMax ^ 2 * (2 : ℝ) * ((2 : ℝ) - 1) ≤ 1 := by
      linarith [show nvMLEta ^ 2 * nvMLLhatMax ^ 2 = (nvMLEta * nvMLLhatMax) ^ 2 by ring]
    push_cast
    exact le_trans (by gcongr) hbound

/-- Concrete non-degenerate depth-`2` inhabitant of `MultiLayerCommonFedProxInstance`
with `Q = N = D = K = T = E = Ξ = 2`, `μ = 1`, and `0 < heterogeneityTV`. -/
def nvMultiLayerCommonFedProxInstance : MultiLayerCommonFedProxInstance where
  Q := 2
  N := 2
  D := 2
  T := 2
  E := 2
  K := 2
  Ξ := 2
  hQ := by decide
  p := nvWeights
  hp_nn := fun _ ↦ by norm_num [nvWeights_def]
  hp_sum := by norm_num [Fin.sum_univ_two, nvWeights_def]
  P := nvClientMeasure
  instP := fun k ↦ by rw [nvClientMeasure_def]; infer_instance
  Z := nvZ
  hZ := fun k ↦ by
    have hmem : (if k = 0 then nvSeq0 else nvSeq1) ∈ nvZ := by split_ifs <;> simp [nvZ_def]
    simp [nvClientMeasure_def, hmem]
  ell := nvEll
  L_client := fun k ↦ multiLayerClientLoss nvEll (nvClientMeasure k)
  W0 := nvMLW0
  f_star := 0
  η := nvMLEta
  μ := 1
  L_ell := nvMLLEll
  H_ell := 1
  R_vec := nvMLR
  γ := nvMLGamma
  δ := nvMLDelta
  M_Delta_q := nvMLMD
  M_B_q := nvMLMB
  M_C_q := nvMLMC
  M_A_q := nvMLMA
  L_x_q := nvMLLx
  hT := by decide
  hE := by decide
  hΞ := by decide
  hη := by obtain ⟨_, _, hη0, _⟩ := nvML_constants; exact hη0
  hμ := zero_lt_one
  hημ := by obtain ⟨_, _, _, hη12, _⟩ := nvML_constants; linarith
  hR := fun _ ↦ by change 0 < (1 / 2 : ℝ); norm_num
  hγ := fun _ ↦ zero_lt_one
  hδ := fun q ↦ by
    obtain ⟨hδ0, _, hδ1, _, _, _, _, _⟩ := nvML_base_props
    fin_cases q <;> [exact hδ0; exact hδ1]
  hf_low := by
    obtain ⟨_, _, _, _, _, _, _, hf_low, _⟩ := nvML_setup_props
    exact hf_low
  hTraj := nvML_traj_prox 1 (Or.inr rfl)
  hη_step1 := nvML_prox_step_conds.2.1
  hη_step2 := nvML_prox_step_conds.2.2

/-- Joint non-vacuity check for all four `Asymptotics.IsBigO` bundle structures on non-degenerate
depth-`1` and depth-`2` instances (`T = E = K = Ξ = Q = N = D = 2`, `μ = 1`, `0 < heterogeneityTV`),
confirming strict RHS positivity and instantiated `IsBigOWith` rate bounds. -/
theorem nonvacuous_bigO_instances :
    (nvSingleLayerFedAvgInstance.T = 2 ∧ nvSingleLayerFedAvgInstance.E = 2 ∧
      nvSingleLayerFedAvgInstance.K = 2 ∧ nvSingleLayerFedAvgInstance.Ξ = 2 ∧
      nvMultiLayerGradInstance.Q = 2 ∧
      nvMultiLayerCommonFedAvgInstance.Q = 2 ∧ nvMultiLayerCommonFedAvgInstance.T = 2 ∧
      nvMultiLayerCommonFedAvgInstance.E = 2 ∧ nvMultiLayerCommonFedAvgInstance.K = 2 ∧
      nvMultiLayerCommonFedAvgInstance.Ξ = 2 ∧
      nvMultiLayerCommonFedProxInstance.Q = 2 ∧ nvMultiLayerCommonFedProxInstance.T = 2 ∧
      nvMultiLayerCommonFedProxInstance.E = 2 ∧ nvMultiLayerCommonFedProxInstance.K = 2 ∧
      nvMultiLayerCommonFedProxInstance.Ξ = 2 ∧ nvMultiLayerCommonFedProxInstance.μ = 1) ∧
    (0 < heterogeneityTV nvSingleLayerFedAvgInstance.p nvSingleLayerFedAvgInstance.P ∧
      0 < heterogeneityTV nvMultiLayerCommonFedAvgInstance.p nvMultiLayerCommonFedAvgInstance.P ∧
      0 < heterogeneityTV nvMultiLayerCommonFedProxInstance.p
        nvMultiLayerCommonFedProxInstance.P) ∧
    (0 < singleFedAvgRateRHS nvSingleLayerFedAvgInstance ∧
      0 < multiLayerGradLayerwiseRHS nvMultiLayerGradInstance ∧
      0 < multiLayerGradCommonRHS nvMultiLayerGradInstance ∧
      0 < multiLayerGradCommonCasesRHS nvMultiLayerGradInstance ∧
      0 < multiLayerCommonFedAvgRateRHS nvMultiLayerCommonFedAvgInstance ∧
      0 < multiLayerCommonFedProxRateRHS nvMultiLayerCommonFedProxInstance) ∧
    (singleFedAvgAvgGradSq nvSingleLayerFedAvgInstance ≤
        singleFedAvgRateConst 2 2 nvSLLEll 1 1 *
          singleFedAvgRateRHS nvSingleLayerFedAvgInstance ∧
      multiLayerGradNorm nvMultiLayerGradInstance ≤
        ssmGradScaleFactor 2 2 nvMLLEll nvMLLx1 *
          multiLayerGradLayerwiseRHS nvMultiLayerGradInstance ∧
      multiLayerGradNorm nvMultiLayerGradInstance ≤
        ssmGradScaleFactor 2 2 nvMLLEll nvMLLx1 *
          multiLayerGradCommonRHS nvMultiLayerGradInstance ∧
      multiLayerGradNorm nvMultiLayerGradInstance ≤
        ssmGradScaleFactor 2 2 nvMLLEll nvMLLx1 *
          multiLayerGradCommonCasesRHS nvMultiLayerGradInstance ∧
      multiLayerCommonFedAvgGradSq nvMultiLayerCommonFedAvgInstance ≤
        commonFedAvgRateConst *
          multiLayerCommonFedAvgRateRHS nvMultiLayerCommonFedAvgInstance ∧
      multiLayerCommonFedProxGradSq nvMultiLayerCommonFedProxInstance ≤
        commonFedProxRateConst *
          multiLayerCommonFedProxRateRHS nvMultiLayerCommonFedProxInstance) := by
  have hSL_pos : 0 < singleFedAvgRateRHS nvSingleLayerFedAvgInstance := by
    let x := nvSingleLayerFedAvgInstance
    have hη : 0 < x.η := x.hη
    have hΞ : (0 : ℝ) < (x.Ξ : ℝ) := Nat.cast_pos.mpr x.hΞ
    have hE1 : 0 ≤ (x.E : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ x.E from Nat.one_le_cast.mpr x.hE]
    have hF0 : 0 ≤ federatedGlobalObj x.p x.L_client x.W0 - x.f_star :=
      sub_nonneg.mpr (x.hf_low x.W0)
    have hρ1 : Real.exp (-x.γ * x.δ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [x.hγ, x.hδ])
    have h1ρ : 0 < 1 - Real.exp (-x.γ * x.δ) := sub_pos.mpr hρ1
    have hM1 : 1 ≤ ssmPolyEnvelope x.M_Delta x.M_B x.M_C x.M_A :=
      one_le_ssmPolyEnvelope (by norm_num [x, nvSingleLayerFedAvgInstance])
        (by norm_num [x, nvSingleLayerFedAvgInstance])
        (by norm_num [x, nvSingleLayerFedAvgInstance])
        (by norm_num [x, nvSingleLayerFedAvgInstance])
    have hM_pos : 0 < ssmPolyEnvelope x.M_Delta x.M_B x.M_C x.M_A := zero_lt_one.trans_le hM1
    have hHTV : 0 ≤ heterogeneityTV x.p x.P :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (x.hp_nn k) (sq_nonneg _)
    have h1 : 0 ≤ (federatedGlobalObj x.p x.L_client x.W0 - x.f_star) /
        (x.η * (x.E : ℝ) * (x.T : ℝ)) := by positivity
    have h2 : 0 < x.η * ssmPolyEnvelope x.M_Delta x.M_B x.M_C x.M_A ^ 4 /
        ((x.Ξ : ℝ) * (1 - Real.exp (-x.γ * x.δ)) ^ 8) := by positivity
    have h3 : 0 ≤ x.η ^ 2 * ssmPolyEnvelope x.M_Delta x.M_B x.M_C x.M_A ^ 6 *
        ((x.E : ℝ) - 1) / (1 - Real.exp (-x.γ * x.δ)) ^ 12 *
        (1 / (x.Ξ : ℝ) + (x.E : ℝ) * heterogeneityTV x.p x.P) := by positivity
    exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos h1 h2) h3
  have hG_lw : 0 < multiLayerGradLayerwiseRHS nvMultiLayerGradInstance := by
    let x := nvMultiLayerGradInstance
    have hterm0 : ∀ q : Fin x.Q, 0 ≤ (ssmPolyEnvelope (wDelta (x.W.ofLp q)).l2OpNorm
        (wB (x.W.ofLp q)).l2OpNorm (wC (x.W.ofLp q)).l2OpNorm ‖vecA (x.W.ofLp q)‖ ^ 2 /
        (1 - mlRho x.γ x.δ q) ^ 4) *
        (∏ q' ∈ Finset.univ.filter (q < ·), mlKappa x.W x.L_x_q x.γ x.δ q' ^ 2) := fun q ↦ by
      have h1ρ : 0 < 1 - mlRho x.γ x.δ q := sub_pos.mpr (mlRho_lt_one (x.hγ q) (x.hδ q))
      exact mul_nonneg (div_nonneg (sq_nonneg _) (pow_nonneg h1ρ.le 4))
        (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    let q1 : Fin x.Q := ⟨1, by decide⟩
    have hq1_empty : Finset.univ.filter (q1 < ·) = ∅ := by
      ext q'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false,
        not_lt, q1]
      exact Fin.le_iff_val_le_val.mpr (Nat.le_of_lt_succ q'.isLt)
    have h1ρ1 : 0 < 1 - mlRho x.γ x.δ q1 := sub_pos.mpr (mlRho_lt_one (x.hγ q1) (x.hδ q1))
    have hM1 : 1 ≤ ssmPolyEnvelope (wDelta (x.W.ofLp q1)).l2OpNorm (wB (x.W.ofLp q1)).l2OpNorm
        (wC (x.W.ofLp q1)).l2OpNorm ‖vecA (x.W.ofLp q1)‖ :=
      one_le_ssmPolyEnvelope (Matrix.l2OpNorm_nonneg _) (Matrix.l2OpNorm_nonneg _)
        (Matrix.l2OpNorm_nonneg _) (norm_nonneg _)
    have hM_pos : 0 < ssmPolyEnvelope (wDelta (x.W.ofLp q1)).l2OpNorm (wB (x.W.ofLp q1)).l2OpNorm
        (wC (x.W.ofLp q1)).l2OpNorm ‖vecA (x.W.ofLp q1)‖ := zero_lt_one.trans_le hM1
    have hq1_pos : 0 < (ssmPolyEnvelope (wDelta (x.W.ofLp q1)).l2OpNorm
        (wB (x.W.ofLp q1)).l2OpNorm (wC (x.W.ofLp q1)).l2OpNorm ‖vecA (x.W.ofLp q1)‖ ^ 2 /
        (1 - mlRho x.γ x.δ q1) ^ 4) *
        (∏ q' ∈ Finset.univ.filter (q1 < ·), mlKappa x.W x.L_x_q x.γ x.δ q' ^ 2) := by
      rw [hq1_empty, Finset.prod_empty, mul_one]; positivity
    exact Real.sqrt_pos.mpr (lt_of_lt_of_le hq1_pos
      (Finset.single_le_sum (fun q _ ↦ hterm0 q) (Finset.mem_univ q1)))
  have hG_cm : 0 < multiLayerGradCommonRHS nvMultiLayerGradInstance := by
    let x := nvMultiLayerGradInstance
    have h1ρ : 0 < 1 - x.ρ := sub_pos.mpr x.hρ1
    have hM_pos : 0 < ssmPolyEnvelope x.M_Delta x.M_B x.M_C x.M_A :=
      zero_lt_one.trans_le (one_le_ssmPolyEnvelope x.hMD0 x.hMB0 x.hMC0 x.hMA0)
    have hκ0 : 0 ≤ commonEnvKappa 2 2 x.M_Delta x.M_B x.M_C x.M_A nvMLLx1 x.ρ :=
      commonEnvKappa_nonneg 2 2 x.hMD0 x.hMB0 x.hMC0 x.hMA0 x.hLx0 x.hρ0 x.hρ1
    have hsum_pos : 0 < ∑ q ∈ Finset.range x.Q,
        commonEnvKappa 2 2 x.M_Delta x.M_B x.M_C x.M_A nvMLLx1 x.ρ ^ (2 * q) := by
      rw [show x.Q = 2 from rfl, Finset.sum_range_succ', pow_zero]
      have : 0 ≤ ∑ k ∈ Finset.range 1,
          commonEnvKappa 2 2 x.M_Delta x.M_B x.M_C x.M_A nvMLLx1 x.ρ ^ (2 * (k + 1)) :=
        Finset.sum_nonneg fun _ _ ↦ pow_nonneg hκ0 _
      linarith
    exact mul_pos (by positivity) (Real.sqrt_pos.mpr hsum_pos)
  have hG_cs : 0 < multiLayerGradCommonCasesRHS nvMultiLayerGradInstance := by
    let x := nvMultiLayerGradInstance
    have h1ρ : 0 < 1 - x.ρ := sub_pos.mpr x.hρ1
    have hM_pos : 0 < ssmPolyEnvelope x.M_Delta x.M_B x.M_C x.M_A :=
      zero_lt_one.trans_le (one_le_ssmPolyEnvelope x.hMD0 x.hMB0 x.hMC0 x.hMA0)
    set κ := commonEnvKappa 2 2 x.M_Delta x.M_B x.M_C x.M_A nvMLLx1 x.ρ
    have hκ0 : 0 ≤ κ := commonEnvKappa_nonneg 2 2 x.hMD0 x.hMB0 x.hMC0 x.hMA0 x.hLx0 x.hρ0 x.hρ1
    have hgb : 0 < geomSumSqSqrtBound κ x.Q := by
      change 0 < if κ < 1 then 1 / Real.sqrt (1 - κ ^ 2)
        else if κ = 1 then Real.sqrt x.Q
        else Real.sqrt ((κ ^ (2 * x.Q) - 1) / (κ ^ 2 - 1))
      split_ifs with hlt heq
      · have hsq : 0 < 1 - κ ^ 2 := by nlinarith
        exact div_pos zero_lt_one (Real.sqrt_pos.mpr hsq)
      · rw [show x.Q = 2 from rfl]; exact Real.sqrt_pos.mpr (by norm_num)
      · have hgt : 1 < κ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
        have hsq : 1 < κ ^ 2 := by nlinarith
        have hpow : 1 < κ ^ (2 * x.Q) := one_lt_pow₀ hgt (by decide)
        exact Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hpow) (sub_pos.mpr hsq))
    exact mul_pos (by positivity) hgb
  have hCA_pos : 0 < multiLayerCommonFedAvgRateRHS nvMultiLayerCommonFedAvgInstance := by
    let x := nvMultiLayerCommonFedAvgInstance
    have hη : 0 < x.η := x.hη
    have hΞ : (0 : ℝ) < (x.Ξ : ℝ) := Nat.cast_pos.mpr x.hΞ
    have hE1 : 0 ≤ (x.E : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ x.E from Nat.one_le_cast.mpr x.hE]
    have hF0 : 0 ≤ federatedGlobalObj x.p x.L_client x.W0 - x.f_star :=
      sub_nonneg.mpr (x.hf_low x.W0)
    have hHTV : 0 ≤ heterogeneityTV x.p x.P :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (x.hp_nn k) (sq_nonneg _)
    obtain ⟨hLell0, hLxq0, hγ, hδ, _, _, _, _, _, hMD0, hMB0, hMC0, hMA0⟩ := nvML_setup_props
    obtain ⟨_, _, _, _, _, _, hLx_c0, hρ_c0, hρ_c1⟩ := nvML_constants
    obtain ⟨_, hLhat0, _, _⟩ := nvML_Lhat_bound
    have hLell_pos : 0 < x.L_ell :=
      (nvML_nbhd_props (W := nvMLW0) (mem_multiLayerNeighborhood_iff.mpr fun _ ↦ by simp)).2.2.2.1
    have hLhat_pos : 0 < commonHatL x.N x.D (finMax x.hQ x.M_Delta_q) (finMax x.hQ x.M_B_q)
        (finMax x.hQ x.M_C_q) (finMax x.hQ x.M_A_q) x.L_ell x.H_ell (finMax x.hQ x.L_x_q)
        (finMax x.hQ (mlRho x.γ x.δ)) x.Q := by
      set L_x := finMax x.hQ x.L_x_q
      set ρ := finMax x.hQ (mlRho x.γ x.δ)
      set M_D := finMax x.hQ x.M_Delta_q; set M_B := finMax x.hQ x.M_B_q
      set M_C := finMax x.hQ x.M_C_q; set M_A := finMax x.hQ x.M_A_q
      have hLx_pos : 0 < L_x :=
        lt_of_lt_of_le zero_lt_one
          ((show x.L_x_q ⟨0, x.hQ⟩ = 1 from rfl).symm.trans_le (le_finMax x.hQ x.L_x_q ⟨0, x.hQ⟩))
      have hMB_pos : 0 < M_B :=
        lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3)
          ((show x.M_B_q ⟨0, x.hQ⟩ = 3 from rfl).symm.trans_le (le_finMax x.hQ x.M_B_q ⟨0, x.hQ⟩))
      have hMD_c0 : 0 ≤ M_D := finMax_nonneg x.hQ hMD0
      have hMC_c0 : 0 ≤ M_C := finMax_nonneg x.hQ hMC0
      have hMA_c0 : 0 ≤ M_A := finMax_nonneg x.hQ hMA0
      have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_c1
      have hKD_pos : 0 < envMKDelta x.D M_D L_x := by
        have hxD : (0 : ℝ) < (x.D : ℝ) := by norm_num [x, nvMultiLayerCommonFedAvgInstance]
        have := Real.log_pos one_lt_two; rw [envMKDelta_def]; positivity
      have hKB_pos : 0 < envMKB M_B L_x := by rw [envMKB_def]; positivity
      have hHR_pos : 0 < envHR x.N x.D M_D M_B L_x ρ := by
        rw [envHR_def]; exact div_pos (mul_pos (mul_pos hKB_pos hKD_pos)
          (Real.sqrt_pos.mpr (by norm_num [x, nvMultiLayerCommonFedAvgInstance]))) h1ρ
      have hJR0 : 0 ≤ envJR x.N x.D M_D M_B M_A L_x ρ :=
        envJR_nonneg x.N x.D hMD_c0 hMB_pos.le hMA_c0 hLx_pos.le hρ_c0 hρ_c1
      have hκ0 : 0 ≤ commonEnvKappa x.N x.D M_D M_B M_C M_A L_x ρ :=
        commonEnvKappa_nonneg x.N x.D hMD_c0 hMB_pos.le hMC_c0 hMA_c0 hLx_pos.le hρ_c0 hρ_c1
      have hB0 : 0 ≤ commonSecondB x.N x.D M_D M_B M_C M_A L_x ρ :=
        commonSecondB_nonneg x.N x.D hMD_c0 hMB_pos.le hMC_c0 hMA_c0 hLx_pos.le hρ_c0 hρ_c1
      have hS1_pos : 0 < ∑ q ∈ Finset.range x.Q,
          commonEnvKappa x.N x.D M_D M_B M_C M_A L_x ρ ^ (2 * q) := by
        rw [show x.Q = 2 from rfl, Finset.sum_range_succ', pow_zero]
        have : 0 ≤ ∑ k ∈ Finset.range 1,
            commonEnvKappa x.N x.D M_D M_B M_C M_A L_x ρ ^ (2 * (k + 1)) :=
          Finset.sum_nonneg fun _ _ ↦ pow_nonneg hκ0 _
        linarith
      have hS20 : 0 ≤ ∑ q ∈ Finset.range x.Q,
          commonEnvKappa x.N x.D M_D M_B M_C M_A L_x ρ ^ q :=
        Finset.sum_nonneg fun _ _ ↦ pow_nonneg hκ0 _
      have hS30 : 0 ≤ ∑ q ∈ Finset.range x.Q,
          commonEnvKappa x.N x.D M_D M_B M_C M_A L_x ρ ^ (x.Q - 1 - q) *
            ∑ j ∈ Finset.range (q + 1), commonEnvKappa x.N x.D M_D M_B M_C M_A L_x ρ ^ (2 * j) :=
        Finset.sum_nonneg fun _ _ ↦ mul_nonneg (pow_nonneg hκ0 _)
          (Finset.sum_nonneg fun _ _ ↦ pow_nonneg hκ0 _)
      have hHell_pos : 0 < x.H_ell := zero_lt_one
      change 0 < x.H_ell * (L_x ^ 2 *
          (envHR x.N x.D M_D M_B L_x ρ + M_C * envJR x.N x.D M_D M_B M_A L_x ρ) ^ 2) *
          (∑ q ∈ Finset.range x.Q, commonEnvKappa x.N x.D M_D M_B M_C M_A L_x ρ ^ (2 * q)) +
        x.L_ell * commonSecondB x.N x.D M_D M_B M_C M_A L_x ρ *
          ((∑ q ∈ Finset.range x.Q, commonEnvKappa x.N x.D M_D M_B M_C M_A L_x ρ ^ q) +
            (L_x ^ 2 * (envHR x.N x.D M_D M_B L_x ρ +
              M_C * envJR x.N x.D M_D M_B M_A L_x ρ) ^ 2) *
              (∑ q ∈ Finset.range x.Q, commonEnvKappa x.N x.D M_D M_B M_C M_A L_x ρ ^
                (x.Q - 1 - q) * ∑ j ∈ Finset.range (q + 1),
                  commonEnvKappa x.N x.D M_D M_B M_C M_A L_x ρ ^ (2 * j)))
      have hΘ_pos : 0 < L_x ^ 2 *
          (envHR x.N x.D M_D M_B L_x ρ + M_C * envJR x.N x.D M_D M_B M_A L_x ρ) ^ 2 := by
        positivity
      have ht1 : 0 < x.H_ell * (L_x ^ 2 *
          (envHR x.N x.D M_D M_B L_x ρ + M_C * envJR x.N x.D M_D M_B M_A L_x ρ) ^ 2) *
          (∑ q ∈ Finset.range x.Q, commonEnvKappa x.N x.D M_D M_B M_C M_A L_x ρ ^ (2 * q)) := by
        positivity
      have ht2 : 0 ≤ x.L_ell * commonSecondB x.N x.D M_D M_B M_C M_A L_x ρ *
          ((∑ q ∈ Finset.range x.Q, commonEnvKappa x.N x.D M_D M_B M_C M_A L_x ρ ^ q) +
            (L_x ^ 2 * (envHR x.N x.D M_D M_B L_x ρ +
              M_C * envJR x.N x.D M_D M_B M_A L_x ρ) ^ 2) *
              (∑ q ∈ Finset.range x.Q, commonEnvKappa x.N x.D M_D M_B M_C M_A L_x ρ ^
                (x.Q - 1 - q) * ∑ j ∈ Finset.range (q + 1),
                  commonEnvKappa x.N x.D M_D M_B M_C M_A L_x ρ ^ (2 * j))) := by
        positivity
      linarith
    have hGhat_pos : 0 < commonHatG x.N x.D (finMax x.hQ x.M_Delta_q) (finMax x.hQ x.M_B_q)
        (finMax x.hQ x.M_C_q) (finMax x.hQ x.M_A_q) x.L_ell (finMax x.hQ x.L_x_q)
        (finMax x.hQ (mlRho x.γ x.δ)) x.Q := by
      set L_x := finMax x.hQ x.L_x_q
      set ρ := finMax x.hQ (mlRho x.γ x.δ)
      set M_D := finMax x.hQ x.M_Delta_q; set M_B := finMax x.hQ x.M_B_q
      set M_C := finMax x.hQ x.M_C_q; set M_A := finMax x.hQ x.M_A_q
      have hLx_pos : 0 < L_x :=
        lt_of_lt_of_le zero_lt_one
          ((show x.L_x_q ⟨0, x.hQ⟩ = 1 from rfl).symm.trans_le (le_finMax x.hQ x.L_x_q ⟨0, x.hQ⟩))
      have hMB_pos : 0 < M_B :=
        lt_of_lt_of_le (by norm_num : (0 : ℝ) < 3)
          ((show x.M_B_q ⟨0, x.hQ⟩ = 3 from rfl).symm.trans_le (le_finMax x.hQ x.M_B_q ⟨0, x.hQ⟩))
      have hMD_c0 : 0 ≤ M_D := finMax_nonneg x.hQ hMD0
      have hMC_c0 : 0 ≤ M_C := finMax_nonneg x.hQ hMC0
      have hMA_c0 : 0 ≤ M_A := finMax_nonneg x.hQ hMA0
      have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_c1
      have hKD_pos : 0 < envMKDelta x.D M_D L_x := by
        have hxD : (0 : ℝ) < (x.D : ℝ) := by norm_num [x, nvMultiLayerCommonFedAvgInstance]
        have := Real.log_pos one_lt_two; rw [envMKDelta_def]; positivity
      have hKB_pos : 0 < envMKB M_B L_x := by rw [envMKB_def]; positivity
      have hHR_pos : 0 < envHR x.N x.D M_D M_B L_x ρ := by
        rw [envHR_def]; exact div_pos (mul_pos (mul_pos hKB_pos hKD_pos)
          (Real.sqrt_pos.mpr (by norm_num [x, nvMultiLayerCommonFedAvgInstance]))) h1ρ
      have hJR0 : 0 ≤ envJR x.N x.D M_D M_B M_A L_x ρ :=
        envJR_nonneg x.N x.D hMD_c0 hMB_pos.le hMA_c0 hLx_pos.le hρ_c0 hρ_c1
      have hκ0 : 0 ≤ commonEnvKappa x.N x.D M_D M_B M_C M_A L_x ρ :=
        commonEnvKappa_nonneg x.N x.D hMD_c0 hMB_pos.le hMC_c0 hMA_c0 hLx_pos.le hρ_c0 hρ_c1
      have hS1_pos : 0 < ∑ q ∈ Finset.range x.Q,
          commonEnvKappa x.N x.D M_D M_B M_C M_A L_x ρ ^ (2 * q) := by
        rw [show x.Q = 2 from rfl, Finset.sum_range_succ', pow_zero]
        have : 0 ≤ ∑ k ∈ Finset.range 1,
            commonEnvKappa x.N x.D M_D M_B M_C M_A L_x ρ ^ (2 * (k + 1)) :=
          Finset.sum_nonneg fun _ _ ↦ pow_nonneg hκ0 _
        linarith
      change 0 < x.L_ell * L_x *
          (envHR x.N x.D M_D M_B L_x ρ + M_C * envJR x.N x.D M_D M_B M_A L_x ρ) *
        Real.sqrt (∑ q ∈ Finset.range x.Q, commonEnvKappa x.N x.D M_D M_B M_C M_A L_x ρ ^ (2 * q))
      exact mul_pos (mul_pos (mul_pos hLell_pos hLx_pos) (by positivity))
        (Real.sqrt_pos.mpr hS1_pos)
    have hP2_pos : 0 < ∑ k : Fin x.K, x.p k ^ 2 := by
      change 0 < ∑ k : Fin 2, nvWeights k ^ 2
      norm_num [Fin.sum_univ_two, nvWeights_def]
    let L_hat := commonHatL x.N x.D (finMax x.hQ x.M_Delta_q) (finMax x.hQ x.M_B_q)
      (finMax x.hQ x.M_C_q) (finMax x.hQ x.M_A_q) x.L_ell x.H_ell (finMax x.hQ x.L_x_q)
      (finMax x.hQ (mlRho x.γ x.δ)) x.Q
    let G_hat := commonHatG x.N x.D (finMax x.hQ x.M_Delta_q) (finMax x.hQ x.M_B_q)
      (finMax x.hQ x.M_C_q) (finMax x.hQ x.M_A_q) x.L_ell (finMax x.hQ x.L_x_q)
      (finMax x.hQ (mlRho x.γ x.δ)) x.Q
    have h1 : 0 ≤ (federatedGlobalObj x.p x.L_client x.W0 - x.f_star) /
        (x.η * (x.E : ℝ) * (x.T : ℝ)) := by positivity
    have h2 : 0 < x.η * L_hat * G_hat ^ 2 * (∑ k : Fin x.K, x.p k ^ 2) / (x.Ξ : ℝ) := by
      positivity
    have h3 : 0 ≤ x.η ^ 2 * L_hat ^ 2 * G_hat ^ 2 * ((x.E : ℝ) - 1) *
        (1 / (x.Ξ : ℝ) + (x.E : ℝ) * heterogeneityTV x.p x.P) := by positivity
    exact add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos h1 h2) h3
  have hCP_pos : 0 < multiLayerCommonFedProxRateRHS nvMultiLayerCommonFedProxInstance := by
    let x := nvMultiLayerCommonFedProxInstance
    have hη : 0 < x.η := x.hη
    have hμ : 0 < x.μ := x.hμ
    have hΞ : (0 : ℝ) < (x.Ξ : ℝ) := Nat.cast_pos.mpr x.hΞ
    have hE1_pos : 0 < (x.E : ℝ) - 1 := by norm_num [x, nvMultiLayerCommonFedProxInstance]
    have hF0 : 0 ≤ federatedGlobalObj x.p x.L_client x.W0 - x.f_star :=
      sub_nonneg.mpr (x.hf_low x.W0)
    have hHTV : 0 ≤ heterogeneityTV x.p x.P :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (x.hp_nn k) (sq_nonneg _)
    have hP2_nn : 0 ≤ ∑ k : Fin x.K, x.p k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    obtain ⟨_, _, _, _, _, _, hLx_c0, hρ_c0, hρ_c1⟩ := nvML_constants
    obtain ⟨⟨hLhat_mu_nn, hMB_pos, hMD0, hMC0, hMA0⟩, _, _⟩ := nvML_prox_step_conds
    have hLell_pos : 0 < x.L_ell :=
      (nvML_nbhd_props (W := nvMLW0) (mem_multiLayerNeighborhood_iff.mpr fun _ ↦ by simp)).2.2.2.1
    set G_R := multiLayerGradMomentConst x.N x.D x.M_Delta_q x.M_B_q x.M_C_q x.M_A_q x.L_ell
      x.L_x_q x.γ x.δ
    set R_mu := multiLayerFedProxRadius x.R_vec G_R x.μ x.η x.E
    set M_D := finMax x.hQ (multiLayerFedProxReducedEnv x.M_Delta_q x.R_vec R_mu)
    set M_B := finMax x.hQ (multiLayerFedProxReducedEnv x.M_B_q x.R_vec R_mu)
    set M_C := finMax x.hQ (multiLayerFedProxReducedEnv x.M_C_q x.R_vec R_mu)
    set M_A := finMax x.hQ (multiLayerFedProxReducedEnv x.M_A_q x.R_vec R_mu)
    set L_x := finMax x.hQ x.L_x_q
    set ρ := finMax x.hQ (mlRho x.γ x.δ)
    have hLx_pos : 0 < L_x :=
      lt_of_lt_of_le zero_lt_one
        ((show x.L_x_q ⟨0, x.hQ⟩ = 1 from rfl).symm.trans_le (le_finMax x.hQ x.L_x_q ⟨0, x.hQ⟩))
    have hMB_c_pos : 0 < M_B :=
      lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
        ((hMB_pos ⟨0, x.hQ⟩).trans (le_finMax x.hQ _ ⟨0, x.hQ⟩))
    have hMD_c0 : 0 ≤ M_D := finMax_nonneg x.hQ hMD0
    have hMC_c0 : 0 ≤ M_C := finMax_nonneg x.hQ hMC0
    have hMA_c0 : 0 ≤ M_A := finMax_nonneg x.hQ hMA0
    have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ_c1
    have hKD_pos : 0 < envMKDelta x.D M_D L_x := by
      have hxD : (0 : ℝ) < (x.D : ℝ) := by norm_num [x, nvMultiLayerCommonFedProxInstance]
      have := Real.log_pos one_lt_two; rw [envMKDelta_def]; positivity
    have hKB_pos : 0 < envMKB M_B L_x := by rw [envMKB_def]; positivity
    have hHR_pos : 0 < envHR x.N x.D M_D M_B L_x ρ := by
      rw [envHR_def]; exact div_pos (mul_pos (mul_pos hKB_pos hKD_pos)
        (Real.sqrt_pos.mpr (by norm_num [x, nvMultiLayerCommonFedProxInstance]))) h1ρ
    have hJR0 : 0 ≤ envJR x.N x.D M_D M_B M_A L_x ρ :=
      envJR_nonneg x.N x.D hMD_c0 hMB_c_pos.le hMA_c0 hLx_pos.le hρ_c0 hρ_c1
    have hκ0 : 0 ≤ commonEnvKappa x.N x.D M_D M_B M_C M_A L_x ρ :=
      commonEnvKappa_nonneg x.N x.D hMD_c0 hMB_c_pos.le hMC_c0 hMA_c0 hLx_pos.le hρ_c0 hρ_c1
    have hS1_pos : 0 < ∑ q ∈ Finset.range x.Q,
        commonEnvKappa x.N x.D M_D M_B M_C M_A L_x ρ ^ (2 * q) := by
      rw [show x.Q = 2 from rfl, Finset.sum_range_succ', pow_zero]
      have : 0 ≤ ∑ k ∈ Finset.range 1,
          commonEnvKappa x.N x.D M_D M_B M_C M_A L_x ρ ^ (2 * (k + 1)) :=
        Finset.sum_nonneg fun _ _ ↦ pow_nonneg hκ0 _
      linarith
    have hGhat_pos : 0 < commonHatG x.N x.D M_D M_B M_C M_A x.L_ell L_x ρ x.Q := by
      change 0 < x.L_ell * L_x *
          (envHR x.N x.D M_D M_B L_x ρ + M_C * envJR x.N x.D M_D M_B M_A L_x ρ) *
        Real.sqrt (∑ q ∈ Finset.range x.Q, commonEnvKappa x.N x.D M_D M_B M_C M_A L_x ρ ^ (2 * q))
      exact mul_pos (mul_pos (mul_pos hLell_pos hLx_pos) (by positivity))
        (Real.sqrt_pos.mpr hS1_pos)
    have hLhat_mu_c0 : 0 ≤ commonHatL x.N x.D M_D M_B M_C M_A x.L_ell x.H_ell L_x ρ x.Q :=
      commonHatL_nonneg x.N x.D hMD_c0 hMB_c_pos.le hMC_c0 hMA_c0 hLell_pos.le zero_le_one
        hLx_pos.le hρ_c0 hρ_c1 x.Q
    have h1 : 0 ≤ (federatedGlobalObj x.p x.L_client x.W0 - x.f_star) /
        (x.η * (x.E : ℝ) * (x.T : ℝ)) := by positivity
    have h2 : 0 ≤ x.η * commonHatL x.N x.D M_D M_B M_C M_A x.L_ell x.H_ell L_x ρ x.Q *
        commonHatG x.N x.D M_D M_B M_C M_A x.L_ell L_x ρ x.Q ^ 2 *
        (∑ k : Fin x.K, x.p k ^ 2) / (x.Ξ : ℝ) := by positivity
    have hLmu_pos : 0 < commonHatL x.N x.D M_D M_B M_C M_A x.L_ell x.H_ell L_x ρ x.Q + x.μ := by
      linarith [hLhat_mu_c0, hμ]
    have h3 : 0 < x.η ^ 2 *
        (commonHatL x.N x.D M_D M_B M_C M_A x.L_ell x.H_ell L_x ρ x.Q + x.μ) ^ 2 *
        commonHatG x.N x.D M_D M_B M_C M_A x.L_ell L_x ρ x.Q ^ 2 * ((x.E : ℝ) - 1) *
        (1 / (x.Ξ : ℝ) + (x.E : ℝ) * heterogeneityTV x.p x.P) := by positivity
    exact add_pos_of_nonneg_of_pos (add_nonneg h1 h2) h3
  have hSL_bnd : singleFedAvgAvgGradSq nvSingleLayerFedAvgInstance ≤
      singleFedAvgRateConst 2 2 nvSLLEll 1 1 * singleFedAvgRateRHS nvSingleLayerFedAvgInstance := by
    have hb := (Filter.eventually_top.mp (supp_single_fedavg_isBigOWith 2 2 nvSLLEll 1 1).bound)
      nvSingleLayerFedAvgInstance
    have hLHS0 : 0 ≤ singleFedAvgAvgGradSq nvSingleLayerFedAvgInstance := mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
    rwa [Real.norm_of_nonneg hLHS0, Real.norm_of_nonneg hSL_pos.le] at hb
  have hG_lw_bnd : multiLayerGradNorm nvMultiLayerGradInstance ≤
      ssmGradScaleFactor 2 2 nvMLLEll nvMLLx1 *
        multiLayerGradLayerwiseRHS nvMultiLayerGradInstance := by
    have hb := (Filter.eventually_top.mp
      (supp_gradient_scaling_layerwise_isBigOWith 2 2 nvMLLEll nvMLLx1).bound)
      nvMultiLayerGradInstance
    have hLHS0 : 0 ≤ multiLayerGradNorm nvMultiLayerGradInstance := norm_nonneg _
    rwa [Real.norm_of_nonneg hLHS0, Real.norm_of_nonneg hG_lw.le] at hb
  have hG_cm_bnd : multiLayerGradNorm nvMultiLayerGradInstance ≤
      ssmGradScaleFactor 2 2 nvMLLEll nvMLLx1 *
        multiLayerGradCommonRHS nvMultiLayerGradInstance := by
    have hb := (Filter.eventually_top.mp
      (supp_gradient_scaling_common_isBigOWith 2 2 nvMLLEll nvMLLx1).bound)
      nvMultiLayerGradInstance
    have hLHS0 : 0 ≤ multiLayerGradNorm nvMultiLayerGradInstance := norm_nonneg _
    rwa [Real.norm_of_nonneg hLHS0, Real.norm_of_nonneg hG_cm.le] at hb
  have hG_cs_bnd : multiLayerGradNorm nvMultiLayerGradInstance ≤
      ssmGradScaleFactor 2 2 nvMLLEll nvMLLx1 *
        multiLayerGradCommonCasesRHS nvMultiLayerGradInstance := by
    have hb := (Filter.eventually_top.mp
      (supp_gradient_scaling_cases_isBigOWith 2 2 nvMLLEll nvMLLx1).bound)
      nvMultiLayerGradInstance
    have hLHS0 : 0 ≤ multiLayerGradNorm nvMultiLayerGradInstance := norm_nonneg _
    rwa [Real.norm_of_nonneg hLHS0, Real.norm_of_nonneg hG_cs.le] at hb
  have hCA_bnd : multiLayerCommonFedAvgGradSq nvMultiLayerCommonFedAvgInstance ≤
      commonFedAvgRateConst * multiLayerCommonFedAvgRateRHS nvMultiLayerCommonFedAvgInstance := by
    have hb := (Filter.eventually_top.mp supp_common_fedavg_isBigOWith.bound)
      nvMultiLayerCommonFedAvgInstance
    have hLHS0 : 0 ≤ multiLayerCommonFedAvgGradSq nvMultiLayerCommonFedAvgInstance :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
    rwa [Real.norm_of_nonneg hLHS0, Real.norm_of_nonneg hCA_pos.le] at hb
  have hCP_bnd : multiLayerCommonFedProxGradSq nvMultiLayerCommonFedProxInstance ≤
      commonFedProxRateConst *
        multiLayerCommonFedProxRateRHS nvMultiLayerCommonFedProxInstance := by
    have hb := (Filter.eventually_top.mp supp_common_fedprox_isBigOWith.bound)
      nvMultiLayerCommonFedProxInstance
    have hLHS0 : 0 ≤ multiLayerCommonFedProxGradSq nvMultiLayerCommonFedProxInstance :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun _ _ ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
    rwa [Real.norm_of_nonneg hLHS0, Real.norm_of_nonneg hCP_pos.le] at hb
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    ⟨nv_heterogeneity_pos, nv_heterogeneity_pos, nv_heterogeneity_pos⟩,
    ⟨hSL_pos, hG_lw, hG_cm, hG_cs, hCA_pos, hCP_pos⟩,
    ⟨hSL_bnd, hG_lw_bnd, hG_cm_bnd, hG_cs_bnd, hCA_bnd, hCP_bnd⟩⟩

end ScalingNonVacuity

end Papers.arxiv_2610_02659
