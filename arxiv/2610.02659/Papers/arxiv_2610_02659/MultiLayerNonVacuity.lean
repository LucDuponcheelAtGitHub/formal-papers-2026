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

public import Papers.arxiv_2610_02659.Defs
public import Papers.arxiv_2610_02659.Extensions
public import Papers.arxiv_2610_02659.MultiLayerConvergence
public import Papers.arxiv_2610_02659.MultiLayerEnvelopes
public import Papers.arxiv_2610_02659.MultiLayerGradient
public import Papers.arxiv_2610_02659.MultiLayerScaling
public import Papers.arxiv_2610_02659.SupplementaryConvergence

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Papers.arxiv_2610_02659.FederatedEngine
import Papers.arxiv_2610_02659.MultiLayerSmoothness
import Papers.arxiv_2610_02659.SingleLayerGradient
import Papers.arxiv_2610_02659.StochasticOptimization
import TauCeti.Analysis.Calculus.Gradient

/-!
# Multi-Layer Selective SSM Intended-Domain Joint Non-Vacuity Witness

Concrete heterogeneous depth-`2` (`Q = 2, N = 2, D = 2, K = 2, T = 2, E = 2, Ξ = 2`, sequence
length `S = 2`, `0 < heterogeneityTV`) intended-domain joint non-vacuity witness simultaneously
instantiating all hypotheses of `multilayer_fedavg_ssm_convergence`,
`multilayer_fedprox_ssm_convergence`, `supp_common_fedavg`, and `supp_common_fedprox`, proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_02659.nvMLW0`, `nvMLLx1`, `nvMLLx`, `nvMLDelta1`, `nvMLDelta`, `nvMLLEll`,
  `nvMLMD`, `nvMLMB`, `nvMLMC`, `nvMLMA`, `nvMLGamma`, `nvMLR`, `nvMLGR`, `nvMLLhatMax`,
  `nvMLEta`: depth-`2` non-vacuity parameters and step-size constants.
- `Papers.arxiv_2610_02659.nonvacuous_multi_layer_ssm_convergence`: joint multi-layer
  non-vacuity theorem.

## Source correspondence

Supports the multi-layer convergence statements of `arXiv:2610.02659v2` (`appendix.tex`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_02659

open Asymptotics Filter MeasureTheory Metric Set
open scoped ENNReal Gradient Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

/-! ### Multi-Layer Intended-Domain Joint Non-Vacuity Witness -/

section MultiLayerNonVacuity

private local instance instMeasurableSingletonClassSeqPair {D : ℕ} :
    MeasurableSingletonClass (SeqPair D) :=
  ⟨fun ξ ↦ ⟨{seqPairEquivSigma D ξ}, MeasurableSpace.measurableSet_iInf.mpr fun S ↦ by
      change MeasurableSet (Sigma.mk S ⁻¹' {seqPairEquivSigma D ξ})
      by_cases hS : S = ξ.len
      · subst hS; rw [show Sigma.mk ξ.len ⁻¹' {seqPairEquivSigma D ξ} = {(ξ.inputs, ξ.targets)} by
          ext p; simp [seqPairEquivSigma]]; exact measurableSet_singleton _
      · rw [show Sigma.mk S ⁻¹' {seqPairEquivSigma D ξ} = ∅ by ext p; simp [seqPairEquivSigma, hS]]
        exact MeasurableSet.empty,
    by ext ξ'; simp [(seqPairEquivSigma D).injective.eq_iff]⟩⟩

private local instance instProbNvClient (k : Fin 2) : IsProbabilityMeasure (nvClientMeasure k) := by
  rw [nvClientMeasure_def]; infer_instance

/-- Initial depth-`2` selective SSM weight tuple `(nvW0, nvW0)` for multi-layer non-vacuity. -/
def nvMLW0 : MultiLayerSSMWeights 2 2 2 := WithLp.toLp 2 fun _ : Fin 2 ↦ nvW0
/-- Layer-`1` input norm envelope `L_x^{(1)}` for the depth-`2` non-vacuity witness. -/
def nvMLLx1 : ℝ := envHR 2 2 1 3 1 (Real.exp (-1 * nvDelta)) * 3 + 1
/-- Layerwise input norm bounds `L_x` (`L_x^{(0)} = 1`, `L_x^{(1)} = nvMLLx1`). -/
def nvMLLx : Fin 2 → ℝ := fun q ↦ if q = 0 then 1 else nvMLLx1
/-- Layer-`1` positive Softplus stability margin `δ_1 > 0`. -/
def nvMLDelta1 : ℝ := Real.log (1 + Real.exp (-nvMLLx1))
/-- Layerwise Softplus stability margins `δ_q > 0` for the depth-`2` non-vacuity witness. -/
def nvMLDelta : Fin 2 → ℝ := fun q ↦ if q = 0 then nvDelta else nvMLDelta1
/-- Output token loss Lipschitz constant `L_ℓ > 0` for the depth-`2` non-vacuity witness. -/
def nvMLLEll : ℝ :=
  envHR 2 2 1 3 nvMLLx1 (Real.exp (-1 * nvMLDelta1)) * (3 * nvMLLx1) + 1
/-- Layerwise `Δ`-block operator-norm envelopes `M_Δ` (`= 1`) for the depth-`2` witness. -/
def nvMLMD : Fin 2 → ℝ := fun _ ↦ 1
/-- Layerwise `B`-block operator-norm envelopes `M_B` (`= 3`) for the depth-`2` witness. -/
def nvMLMB : Fin 2 → ℝ := fun _ ↦ 3
/-- Layerwise `C`-block operator-norm envelopes `M_C` (`= 3`) for the depth-`2` witness. -/
def nvMLMC : Fin 2 → ℝ := fun _ ↦ 3
/-- Layerwise `A`-vector norm envelopes `M_A` (`= 4`) for the depth-`2` witness. -/
def nvMLMA : Fin 2 → ℝ := fun _ ↦ 4
/-- Layerwise continuous-time decay rates `γ` (`= 1`) for the depth-`2` non-vacuity witness. -/
def nvMLGamma : Fin 2 → ℝ := fun _ ↦ 1
/-- Layerwise local neighborhood radii `R` (`= 1 / 2`) for the depth-`2` non-vacuity witness. -/
def nvMLR : Fin 2 → ℝ := fun _ ↦ 1 / 2

/-- Base parameter norm bounds, input norms, and Softplus margin positivity for the depth-`2`
non-vacuity witness. -/
theorem nvML_base_props :
    0 < nvDelta ∧ 0 < nvMLLx1 ∧ 0 < nvMLDelta1 ∧ SeqTokenNormLe nvZ 1 ∧
    (wDelta nvW0).l2OpNorm = 0 ∧ (wB nvW0).l2OpNorm ≤ 2 ∧ (wC nvW0).l2OpNorm ≤ 2 ∧
    ‖vecA nvW0‖ ≤ 3 := by
  have hδ0 : 0 < nvDelta := Real.log_pos (by linarith [Real.exp_pos (-1)])
  have hρ01 : Real.exp (-1 * nvDelta) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hHR0 := envHR_nonneg 2 2 zero_le_one (by norm_num : (0 : ℝ) ≤ 3) zero_le_one hρ01
  have hLx1 : 0 < nvMLLx1 := by rw [nvMLLx1]; linarith
  have hδ1 : 0 < nvMLDelta1 := Real.log_pos (by linarith [Real.exp_pos (-nvMLLx1)])
  have hn0 : ‖nvVec0‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [nvVec0_def]
  have hn1 : ‖nvVec1‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [nvVec1_def]
  have hIn : SeqTokenNormLe nvZ 1 := ⟨by norm_num, fun ξ hξ ↦ by
    rcases hξ with rfl | rfl
    · exact ⟨by decide, fun _ ↦ hn0.le⟩
    · exact ⟨by decide, fun _ ↦ hn1.le⟩⟩
  have hfrob1 : frobeniusNorm (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤ 2 :=
    (sq_le_sq₀ (frobeniusNorm_nonneg _) (by norm_num)).mp <| by
      rw [frobeniusNorm_sq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; norm_num
  have hwD0 : (wDelta nvW0).l2OpNorm = 0 := le_antisymm
    ((l2OpNorm_le_frobeniusNorm _).trans (by simp [nvW0_def])) (Matrix.l2OpNorm_nonneg _)
  exact ⟨hδ0, hLx1, hδ1, hIn, hwD0,
    (l2OpNorm_le_frobeniusNorm _).trans (by simpa [nvW0_def] using hfrob1),
    (l2OpNorm_le_frobeniusNorm _).trans (by simpa [nvW0_def] using hfrob1),
    (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mp (by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [nvW0_def]; norm_num)⟩

/-- Local-neighborhood stability, bounded layer inputs, and loss regularity on the unit ball
around `nvMLW0`. -/
theorem nvML_nbhd_props {W : MultiLayerSSMWeights 2 2 2}
    (hW : W ∈ multiLayerNeighborhood nvMLW0 (fun _ ↦ 1)) :
    (∀ q : Fin 2, (wDelta (W.ofLp q)).l2OpNorm ≤ 1 ∧ (wB (W.ofLp q)).l2OpNorm ≤ 3 ∧
      (wC (W.ofLp q)).l2OpNorm ≤ 3 ∧ ‖vecA (W.ofLp q)‖ ≤ 4) ∧
    W ∈ multiLayerStabilitySet 2 2 2 nvMLGamma nvMLDelta nvZ ∧
    LayerTokenNormLe nvZ W nvMLLx ∧ MultiLayerLossRegularity nvEll nvZ W nvMLLEll 1 := by
  obtain ⟨hδ0, hLx1, hδ1, hIn, hwD0, hwB0, hwC0, hA0⟩ := nvML_base_props
  have hBlocks : ∀ q : Fin 2, (wDelta (W.ofLp q)).l2OpNorm ≤ 1 ∧ (wB (W.ofLp q)).l2OpNorm ≤ 3 ∧
      (wC (W.ofLp q)).l2OpNorm ≤ 3 ∧ ‖vecA (W.ofLp q)‖ ≤ 4 := fun q ↦ by
    have hWq := l2OpNorm_wDelta_le_of_mem_multiLayerNeighborhood hW q
    have hWBq := l2OpNorm_wB_le_of_mem_multiLayerNeighborhood hW q
    have hWCq := l2OpNorm_wC_le_of_mem_multiLayerNeighborhood hW q
    have hWAq := norm_vecA_le_of_mem_multiLayerNeighborhood hW q
    change (wDelta (W.ofLp q)).l2OpNorm ≤ (wDelta nvW0).l2OpNorm + 1 at hWq
    change (wB (W.ofLp q)).l2OpNorm ≤ (wB nvW0).l2OpNorm + 1 at hWBq
    change (wC (W.ofLp q)).l2OpNorm ≤ (wC nvW0).l2OpNorm + 1 at hWCq
    change ‖vecA (W.ofLp q)‖ ≤ ‖vecA nvW0‖ + 1 at hWAq
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hVecA : ∀ q : Fin 2, ∀ n : Fin 2, (vecA (W.ofLp q)).ofLp n ≤ -nvMLGamma q := fun q n ↦ by
    have hdiff := (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (vecA (W.ofLp q - nvW0)) n :
      |(vecA (W.ofLp q - nvW0)).ofLp n| ≤ ‖vecA (W.ofLp q - nvW0)‖).trans
      ((norm_vecA_le _).trans (hW q))
    rw [show (vecA (W.ofLp q)).ofLp n = -2 + (vecA (W.ofLp q - nvW0)).ofLp n by
      rw [show vecA (W.ofLp q) = vecA nvW0 + vecA (W.ofLp q - nvW0) by simp]
      change (vecA nvW0).ofLp n + (vecA (W.ofLp q - nvW0)).ofLp n = _; simp [nvW0_def]]
    change -2 + (vecA (W.ofLp q - nvW0)).ofLp n ≤ -1; linarith [(abs_le.mp hdiff).2]
  have hDeltaBound : ∀ (q : Fin 2) (x_t : EuclideanSpace ℝ (Fin 2)) (B : ℝ) (hB : 0 ≤ B)
      (hx : ‖x_t‖ ≤ B) (d : Fin 2),
      Real.log (1 + Real.exp (-B)) ≤ (ssmDelta (W.ofLp q) x_t).ofLp d := fun q x_t B hB hx d ↦ by
    set v := Matrix.toEuclideanRectCLM (wDelta (W.ofLp q)) x_t
    have hv : |v.ofLp d| ≤ B :=
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v d : |v.ofLp d| ≤ ‖v‖).trans <|
      ((Matrix.toEuclideanRectCLM (wDelta (W.ofLp q))).le_opNorm _).trans
      ((mul_le_mul (hBlocks q).1 hx (norm_nonneg _) zero_le_one).trans_eq (one_mul B))
    change Real.log (1 + Real.exp (-B)) ≤ Real.softplus (v.ofLp d); rw [Real.softplus_def]
    exact Real.log_le_log (by positivity)
      (add_le_add_right (Real.exp_le_exp.mpr (by linarith [(abs_le.mp hv).1])) 1)
  have hStab0 : W.ofLp 0 ∈ ssmStabilitySet 2 2 1 nvDelta nvZ :=
    ⟨hVecA 0, fun ξ hξ t d ↦ hDeltaBound 0 (ξ.inputs t) 1 zero_le_one ((hIn.2 ξ hξ).2 t) d⟩
  have hOut0 : ∀ ξ ∈ nvZ, ∀ t : Fin ξ.len, ‖multiLayerInput W ξ.inputs 1 t‖ ≤ nvMLLx1 := by
    intro ξ hξ t
    rw [multiLayerInput_succ_of_lt _ _ (by decide : 0 < 2), multiLayerInput_zero, ssmOutput_def]
    have hρ01 : Real.exp (-1 * nvDelta) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hHR0 := envHR_nonneg 2 2 zero_le_one (by norm_num : (0 : ℝ) ≤ 3) zero_le_one hρ01
    have hH : frobeniusNorm (ssmHiddenState (W.ofLp 0) ξ.inputs t) ≤
        envHR 2 2 1 3 1 (Real.exp (-1 * nvDelta)) := by
      refine (frobeniusNorm_ssmStatePrefix_le zero_lt_one hδ0 hStab0 hIn hξ (t.val + 1)).trans ?_
      rw [envHR_def]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul
        (ssmKB_le_envMKB (hBlocks 0).2.1 1) (ssmKDelta_le_envMKDelta (hBlocks 0).1 zero_le_one)
        (ssmKDelta_nonneg _ zero_le_one)
        ((ssmKB_nonneg _ 1).trans (ssmKB_le_envMKB (hBlocks 0).2.1 1)))
        (Real.sqrt_nonneg _)) (sub_pos.mpr hρ01).le
    have hC : ‖ssmVecC (W.ofLp 0) (ξ.inputs t)‖ ≤ 3 :=
      ((Matrix.toEuclideanRectCLM (wC (W.ofLp 0))).le_opNorm _).trans
      ((mul_le_mul (hBlocks 0).2.2.1 ((hIn.2 ξ hξ).2 t) (norm_nonneg _) (by norm_num)).trans_eq
        (mul_one 3))
    have hop : (Matrix.toEuclideanRectCLM (ssmHiddenState (W.ofLp 0) ξ.inputs t)ᵀ).opNorm ≤
        frobeniusNorm (ssmHiddenState (W.ofLp 0) ξ.inputs t) := by
      change ((ssmHiddenState (W.ofLp 0) ξ.inputs t)ᵀ).l2OpNorm ≤ _
      rw [Matrix.l2OpNorm_transpose]; exact l2OpNorm_le_frobeniusNorm _
    have hout : ‖Matrix.toEuclideanRectCLM (ssmHiddenState (W.ofLp 0) ξ.inputs t)ᵀ
        (ssmVecC (W.ofLp 0) (ξ.inputs t))‖ ≤ envHR 2 2 1 3 1 (Real.exp (-1 * nvDelta)) * 3 :=
      ((Matrix.toEuclideanRectCLM (ssmHiddenState (W.ofLp 0) ξ.inputs t)ᵀ).le_opNorm _).trans
      ((mul_le_mul hop hC (norm_nonneg _) (frobeniusNorm_nonneg _)).trans
        (mul_le_mul hH le_rfl (by norm_num) hHR0))
    rw [nvMLLx1]; exact hout.trans (le_add_of_nonneg_right zero_le_one)
  have hStab : W ∈ multiLayerStabilitySet 2 2 2 nvMLGamma nvMLDelta nvZ := by
    refine ⟨hVecA, fun q ξ hξ t d ↦ ?_⟩
    fin_cases q
    · exact hDeltaBound 0 (ξ.inputs t) 1 zero_le_one ((hIn.2 ξ hξ).2 t) d
    · exact hDeltaBound 1 (multiLayerInput W ξ.inputs 1 t) nvMLLx1 hLx1.le (hOut0 ξ hξ t) d
  have hInML : LayerTokenNormLe nvZ W nvMLLx := by
    refine ⟨fun q ↦ ?_, fun ξ hξ ↦ ⟨(hIn.2 ξ hξ).1, fun q t ↦ ?_⟩⟩
    · fin_cases q <;> [exact zero_lt_one; exact hLx1]
    · fin_cases q
      · exact (hIn.2 ξ hξ).2 t
      · exact hOut0 ξ hξ t
  have hρ11 : Real.exp (-1 * nvMLDelta1) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hHR1 := envHR_nonneg 2 2 zero_le_one (by norm_num : (0 : ℝ) ≤ 3) hLx1.le hρ11
  have hLEllPos : 0 < nvMLLEll := by
    rw [nvMLLEll]; have := mul_nonneg hHR1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hLx1.le)
    linarith
  have hLoss : MultiLayerLossRegularity nvEll nvZ W nvMLLEll 1 := by
    refine ⟨hLEllPos, zero_lt_one,
      fun _ _ _ ↦ contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ),
      fun ξ hξ t ↦ ⟨?_, ?_⟩⟩
    · rw [nv_grad_ell]
      let ξ₁ : SeqPair 2 := ⟨ξ.len, multiLayerInput W ξ.inputs 1, ξ.targets⟩
      have hStab1 : W.ofLp 1 ∈ ssmStabilitySet 2 2 1 nvMLDelta1 {ξ₁} :=
        ⟨hVecA 1, fun _ hmem t' d ↦ by subst hmem; exact hStab.2 1 ξ hξ t' d⟩
      have hIn1 : SeqTokenNormLe {ξ₁} nvMLLx1 :=
        ⟨hLx1, fun _ hmem ↦ by subst hmem; exact ⟨(hIn.2 ξ hξ).1, hOut0 ξ hξ⟩⟩
      have hH1 : frobeniusNorm (ssmHiddenState (W.ofLp 1) ξ₁.inputs t) ≤
          envHR 2 2 1 3 nvMLLx1 (Real.exp (-1 * nvMLDelta1)) := by
        refine (frobeniusNorm_ssmStatePrefix_le zero_lt_one hδ1 hStab1 hIn1 rfl
          (t.val + 1)).trans ?_
        rw [envHR_def]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul
          (ssmKB_le_envMKB (hBlocks 1).2.1 nvMLLx1)
          (ssmKDelta_le_envMKDelta (hBlocks 1).1 hLx1.le) (ssmKDelta_nonneg _ hLx1.le)
          ((ssmKB_nonneg _ nvMLLx1).trans (ssmKB_le_envMKB (hBlocks 1).2.1 nvMLLx1)))
          (Real.sqrt_nonneg _)) (sub_pos.mpr hρ11).le
      have hC1 : ‖ssmVecC (W.ofLp 1) (ξ₁.inputs t)‖ ≤ 3 * nvMLLx1 :=
        ((Matrix.toEuclideanRectCLM (wC (W.ofLp 1))).le_opNorm _).trans
        ((mul_le_mul (hBlocks 1).2.2.1 (hOut0 ξ hξ t) (norm_nonneg _) (by norm_num)).trans_eq
          (by ring))
      have hop1 : (Matrix.toEuclideanRectCLM (ssmHiddenState (W.ofLp 1) ξ₁.inputs t)ᵀ).opNorm ≤
          frobeniusNorm (ssmHiddenState (W.ofLp 1) ξ₁.inputs t) := by
        change ((ssmHiddenState (W.ofLp 1) ξ₁.inputs t)ᵀ).l2OpNorm ≤ _
        rw [Matrix.l2OpNorm_transpose]; exact l2OpNorm_le_frobeniusNorm _
      have hout1 : ‖multiLayerFinalOutput W ξ.inputs t‖ ≤
          envHR 2 2 1 3 nvMLLx1 (Real.exp (-1 * nvMLDelta1)) * (3 * nvMLLx1) := by
        rw [multiLayerFinalOutput_def, multiLayerInput_succ_of_lt _ _ (by decide : 1 < 2),
          ssmOutput_def]
        exact ((Matrix.toEuclideanRectCLM (ssmHiddenState (W.ofLp 1) ξ₁.inputs t)ᵀ).le_opNorm
          _).trans ((mul_le_mul hop1 hC1 (norm_nonneg _) (frobeniusNorm_nonneg _)).trans
          (mul_le_mul hH1 le_rfl (by positivity) hHR1))
      have htarg : ‖ξ.targets t‖ ≤ 1 := by
        rcases hξ with rfl | rfl
        · rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [nvSeq0_def, nvVec0_def]
        · simp [nvSeq1_def]
      exact (norm_sub_le _ _).trans (by rw [nvMLLEll]; linarith)
    · have hge : ∇ (fun u ↦ nvEll t.val u (ξ.targets t)) = fun y ↦ y - ξ.targets t :=
        funext fun y ↦ nv_grad_ell t.val y (ξ.targets t)
      have hf : HasFDerivAt (fun y ↦ y - ξ.targets t) (ContinuousLinearMap.id ℝ _)
          (multiLayerFinalOutput W ξ.inputs t) :=
        (hasFDerivAt_id (multiLayerFinalOutput W ξ.inputs t)).sub_const _
      dsimp only; rw [hge, hf.fderiv]; exact ContinuousLinearMap.norm_id_le
  exact ⟨hBlocks, hStab, hInML, hLoss⟩

private theorem nvML_unbiased (k : Fin 2) (S : Set (MultiLayerSSMWeights 2 2 2)) :
    UnbiasedGradOn (multiLayerSeqLoss nvEll) (nvClientMeasure k)
      (multiLayerClientLoss nvEll (nvClientMeasure k)) S := fun W _ ↦ by
  set ξ_k := if k = 0 then nvSeq0 else nvSeq1
  have hLk : (multiLayerClientLoss nvEll (nvClientMeasure k) : MultiLayerSSMWeights 2 2 2 → ℝ) =
      fun V ↦ multiLayerSeqLoss nvEll V ξ_k :=
    funext fun V ↦ by
      dsimp only [ξ_k]; rw [nvClientMeasure_def, multiLayerClientLoss_def, integral_dirac]
  have hc2 : ContDiff ℝ 2 (fun (V : MultiLayerSSMWeights 2 2 2) ↦ multiLayerSeqLoss nvEll V ξ_k) :=
    contDiff_multiLayerSeqLoss fun _ ↦ contDiff_const.mul
      ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  refine ⟨by rw [hLk]; exact hc2.contDiffAt.differentiableAt (by simp), integrable_dirac (by simp),
    ?_⟩
  rw [hLk]; dsimp only [ξ_k]; rw [nvClientMeasure_def, integral_dirac]

/-- Depth-`2` gradient moment envelope `G_R` for the non-vacuity witness. -/
def nvMLGR : ℝ :=
  multiLayerGradMomentConst 2 2 nvMLMD nvMLMB nvMLMC nvMLMA nvMLLEll nvMLLx nvMLGamma nvMLDelta
/-- Maximal common-layer smoothness envelope `L̂_Q` for the depth-`2` non-vacuity witness. -/
def nvMLLhatMax : ℝ :=
  commonHatL 2 2 1 3 3 4 nvMLLEll 1 (finMax (by decide : 1 ≤ 2) nvMLLx)
    (finMax (by decide : 1 ≤ 2) (mlRho nvMLGamma nvMLDelta)) 2
/-- Admissible step size `η > 0` satisfying both FedAvg and FedProx step conditions for the
depth-`2` non-vacuity witness. -/
def nvMLEta : ℝ :=
  min (1 / 2) (min (1 / (4 * nvMLGR + 1)) (1 / (5 * (nvMLLhatMax + 1))))

/-- Positivity and step-size inequalities for `nvMLGR`, `nvMLLhatMax`, and `nvMLEta`. -/
theorem nvML_constants :
    let hQ : 1 ≤ 2 := by decide
    0 ≤ nvMLGR ∧ 0 ≤ nvMLLhatMax ∧ 0 < nvMLEta ∧ nvMLEta ≤ 1 / 2 ∧
    2 * nvMLEta * nvMLGR ≤ 1 / 2 ∧ nvMLEta * (nvMLLhatMax + 1) ≤ 1 / 5 ∧
    (0 ≤ finMax hQ nvMLLx ∧ 0 ≤ finMax hQ (mlRho nvMLGamma nvMLDelta) ∧
      finMax hQ (mlRho nvMLGamma nvMLDelta) < 1) := by
  intro hQ
  obtain ⟨_, hLx1, _, _, _, _, _, _⟩ := nvML_base_props
  have hLoss0 := (nvML_nbhd_props (W := nvMLW0)
    (mem_multiLayerNeighborhood_iff.mpr fun _ ↦ by simp)).2.2.2
  have hLxq0 : ∀ q : Fin 2, 0 ≤ nvMLLx q := fun q ↦ by
    fin_cases q <;> [exact zero_le_one; exact hLx1.le]
  have hγ : ∀ q : Fin 2, 0 < nvMLGamma q := fun _ ↦ zero_lt_one
  have hδ : ∀ q : Fin 2, 0 < nvMLDelta q := fun q ↦ by
    fin_cases q <;> [exact nvML_base_props.1; exact nvML_base_props.2.2.1]
  have hLx_c0 : 0 ≤ finMax hQ nvMLLx := finMax_nonneg hQ hLxq0
  have hρ_c0 : 0 ≤ finMax hQ (mlRho nvMLGamma nvMLDelta) :=
    finMax_nonneg hQ fun q ↦ mlRho_nonneg _ _ q
  have hρ_c1 : finMax hQ (mlRho nvMLGamma nvMLDelta) < 1 :=
    (finMax_lt_iff hQ _).mpr fun q ↦ mlRho_lt_one (hγ q) (hδ q)
  have hGR0 : 0 ≤ nvMLGR := multiLayerGradMomentConst_nonneg 2 2 hLoss0.1.le
  have hLhat0 : 0 ≤ nvMLLhatMax := commonHatL_nonneg 2 2 zero_le_one (by norm_num) (by norm_num)
    (by norm_num) hLoss0.1.le zero_le_one hLx_c0 hρ_c0 hρ_c1 2
  have hη0 : 0 < nvMLEta := lt_min (by norm_num)
    (lt_min (div_pos zero_lt_one (by linarith)) (div_pos zero_lt_one (by linarith)))
  refine ⟨hGR0, hLhat0, hη0, min_le_left _ _, ?_, ?_, hLx_c0, hρ_c0, hρ_c1⟩
  · have h1 : nvMLEta ≤ 1 / (4 * nvMLGR + 1) := (min_le_right _ _).trans (min_le_left _ _)
    rw [le_div_iff₀ (by linarith)] at h1; nlinarith
  · have h2 : nvMLEta ≤ 1 / (5 * (nvMLLhatMax + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by linarith)] at h2; linarith

/-- Almost-sure trajectory invariants along depth-`2` FedProx (`μ_p ∈ {0, 1}`) iterates on
`(nvMLW0, nvMLEta)`. -/
theorem nvML_traj_prox (μ_p : ℝ) (hμ0 : μ_p = 0 ∨ μ_p = 1) :
    ∀ᵐ ω ∂trajectoryMeasure 2 2 2 nvClientMeasure, ∀ r : Fin 2,
      let W_r := fedProxGlobal nvWeights (multiLayerSeqLoss nvEll) nvMLEta μ_p nvMLW0 ω r.val
      (∀ e ≤ 2, ∀ k : Fin 2,
        fedProxLocal nvWeights (multiLayerSeqLoss nvEll) nvMLEta μ_p nvMLW0 ω r e k ∈
          multiLayerNeighborhood W_r nvMLR) ∧
      multiLayerNeighborhood W_r nvMLR ⊆ multiLayerStabilitySet 2 2 2 nvMLGamma nvMLDelta nvZ ∧
      (∀ q : Fin 2, (wDelta (W_r.ofLp q)).l2OpNorm + nvMLR q ≤ nvMLMD q) ∧
      (∀ q : Fin 2, (wB (W_r.ofLp q)).l2OpNorm + nvMLR q ≤ nvMLMB q) ∧
      (∀ q : Fin 2, (wC (W_r.ofLp q)).l2OpNorm + nvMLR q ≤ nvMLMC q) ∧
      (∀ q : Fin 2, ‖vecA (W_r.ofLp q)‖ + nvMLR q ≤ nvMLMA q) ∧
      (∀ W ∈ multiLayerNeighborhood W_r nvMLR, LayerTokenNormLe nvZ W nvMLLx) ∧
      (∀ W ∈ multiLayerNeighborhood W_r nvMLR, MultiLayerLossRegularity nvEll nvZ W nvMLLEll 1) ∧
      (∀ k : Fin 2, UnbiasedGradOn (multiLayerSeqLoss nvEll) (nvClientMeasure k)
        (multiLayerClientLoss nvEll (nvClientMeasure k)) (multiLayerNeighborhood W_r nvMLR)) := by
  obtain ⟨_, _, _, _, hwD0, hwB0, hwC0, hA0⟩ := nvML_base_props
  obtain ⟨hGR0, _, hη0, _, hη_drift, _, _, _, _⟩ := nvML_constants
  have hγ : ∀ q : Fin 2, 0 < nvMLGamma q := fun _ ↦ zero_lt_one
  have hδ : ∀ q : Fin 2, 0 < nvMLDelta q := fun q ↦ by
    fin_cases q <;> [exact nvML_base_props.1; exact nvML_base_props.2.2.1]
  have hZ : ∀ k : Fin 2, nvClientMeasure k nvZᶜ = 0 := fun k ↦ by
    have hmem : (if k = 0 then nvSeq0 else nvSeq1) ∈ nvZ := by split_ifs <;> simp [nvZ_def]
    simp [nvClientMeasure_def, hmem]
  have hSubBall : ∀ {W_r : MultiLayerSSMWeights 2 2 2},
      W_r ∈ multiLayerNeighborhood nvMLW0 nvMLR →
      multiLayerNeighborhood W_r nvMLR ⊆ multiLayerNeighborhood nvMLW0 (fun _ ↦ 1) :=
    fun {W_r} hWr U hU q ↦ by
      rw [show U.ofLp q - nvMLW0.ofLp q =
        (U.ofLp q - W_r.ofLp q) + (W_r.ofLp q - nvMLW0.ofLp q) by abel]
      have h1 := norm_add_le (U.ofLp q - W_r.ofLp q) (W_r.ofLp q - nvMLW0.ofLp q)
      have h2 := hU q; have h3 := hWr q
      change ‖U.ofLp q - W_r.ofLp q‖ ≤ 1 / 2 at h2
      change ‖W_r.ofLp q - nvMLW0.ofLp q‖ ≤ 1 / 2 at h3
      linarith
  have hGrad1 : ∀ W ∈ multiLayerNeighborhood nvMLW0 (fun _ ↦ 1), ∀ ξ ∈ nvZ,
      ‖∇ (fun V ↦ multiLayerSeqLoss nvEll V ξ) W‖ ≤ nvMLGR := fun W hW ξ hξ ↦
    multilayer_seq_grad_le_gradMomentConst (M_Delta := nvMLMD) (M_B := nvMLMB) (M_C := nvMLMC)
      (M_A := nvMLMA) (L_x := nvMLLx) (γ := nvMLGamma) (δ := nvMLDelta) (L_ell := nvMLLEll)
      (H_ell := 1) hγ hδ (fun _ hU ↦ (nvML_nbhd_props hU).2.1)
      (fun _ hU ↦ (nvML_nbhd_props hU).2.2.2) (fun _ hU ↦ (nvML_nbhd_props hU).2.2.1)
      (fun _ hU q ↦ (nvML_nbhd_props hU).1 q |>.1)
      (fun _ hU q ↦ (nvML_nbhd_props hU).1 q |>.2.1)
      (fun _ hU q ↦ (nvML_nbhd_props hU).1 q |>.2.2.1)
      (fun _ hU q ↦ (nvML_nbhd_props hU).1 q |>.2.2.2) hW hξ
  have hRound : ∀ {W_r : MultiLayerSSMWeights 2 2 2}, W_r ∈ multiLayerNeighborhood nvMLW0 nvMLR →
      ∀ {ω_r : RoundSample 2 2 2 2}, (∀ e k i, ω_r e k i ∈ nvZ) →
      (∀ e ≤ 2, ∀ k : Fin 2,
        fedProxRoundLocal (multiLayerSeqLoss nvEll) nvMLEta μ_p W_r ω_r e k ∈
          multiLayerNeighborhood W_r nvMLR) ∧
      fedProxRoundAgg nvWeights (multiLayerSeqLoss nvEll) nvMLEta μ_p W_r ω_r ∈
        multiLayerNeighborhood W_r nvMLR := fun {W_r} hWr {ω_r} hωr ↦ by
    set loc := fedProxRoundLocal (multiLayerSeqLoss nvEll) nvMLEta μ_p W_r ω_r
    have hLoc : ∀ e ≤ 2, ∀ k : Fin 2,
        ‖loc e k - W_r‖ ≤ (e : ℝ) * nvMLEta * nvMLGR ∧
          loc e k ∈ multiLayerNeighborhood W_r nvMLR := fun e he k ↦ by
      induction e with
      | zero =>
        refine ⟨by simp [loc], fun q ↦ by simp [loc, nvMLR]⟩
      | succ e ih =>
        have he2 : e < 2 := Nat.lt_of_succ_le he; obtain ⟨hdist, hmem⟩ := ih he2.le
        have hg := miniBatchGrad_norm_le (L_seq := multiLayerSeqLoss nvEll) (by decide) fun i ↦
          hGrad1 _ (hSubBall hWr hmem) _ (hωr ⟨e, he2⟩ k i)
        have h1μ : 0 ≤ 1 - nvMLEta * μ_p ∧ 1 - nvMLEta * μ_p ≤ 1 := by
          rcases hμ0 with rfl | rfl <;> constructor <;> linarith
        have hstep : ‖loc (e + 1) k - W_r‖ ≤ ((e + 1 : ℕ) : ℝ) * nvMLEta * nvMLGR := by
          rw [show loc (e + 1) k - W_r = (1 - nvMLEta * μ_p) • (loc e k - W_r) -
              nvMLEta • miniBatchGrad (multiLayerSeqLoss nvEll) (loc e k) (ω_r ⟨e, he2⟩ k) by
            dsimp [loc]; rw [fedProxRoundLocal_succ_of_lt _ _ _ _ _ he2 k]; module]
          refine (norm_sub_le _ _).trans ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg h1μ.1, Real.norm_of_nonneg hη0.le]
          exact (add_le_add ((mul_le_mul h1μ.2 hdist (norm_nonneg _) zero_le_one).trans_eq
            (one_mul _)) (mul_le_mul_of_nonneg_left hg hη0.le)).trans_eq (by push_cast; ring)
        refine ⟨hstep, fun q ↦ (PiLp.norm_apply_le (loc (e + 1) k - W_r) q).trans (hstep.trans ?_)⟩
        have : ((e + 1 : ℕ) : ℝ) ≤ 2 := by exact_mod_cast he
        change (↑(e + 1) : ℝ) * nvMLEta * nvMLGR ≤ 1 / 2
        nlinarith [mul_nonneg hη0.le hGR0]
    refine ⟨fun e he k ↦ (hLoc e he k).2, ?_⟩
    rw [fedProxRoundAgg_def]
    exact (convex_multiLayerNeighborhood W_r nvMLR).sum_mem
      (fun _ _ ↦ by norm_num [nvWeights_def]) (by norm_num [Fin.sum_univ_two, nvWeights_def])
      fun k _ ↦ (hLoc 2 le_rfl k).2
  filter_upwards [ae_trajectoryMeasure_mem hZ] with ω hω r
  have hWr0 : nvMLW0 ∈ multiLayerNeighborhood nvMLW0 nvMLR :=
    mem_multiLayerNeighborhood_iff.mpr fun _ ↦ by norm_num [nvMLR]
  have hWr : fedProxGlobal nvWeights (multiLayerSeqLoss nvEll) nvMLEta μ_p nvMLW0 ω r.val ∈
      multiLayerNeighborhood nvMLW0 nvMLR := by
    fin_cases r
    · exact hWr0
    · change fedProxGlobal nvWeights (multiLayerSeqLoss nvEll) nvMLEta μ_p nvMLW0 ω 1 ∈ _
      rw [fedProxGlobal_succ_of_lt _ _ _ _ _ _ (by decide : 0 < 2), fedProxGlobal_zero]
      exact (hRound hWr0 (hω 0)).2
  refine ⟨(hRound hWr (hω r)).1, fun U hU ↦ (nvML_nbhd_props (hSubBall hWr hU)).2.1,
    fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_, fun q ↦ ?_,
    fun _ hW ↦ (nvML_nbhd_props (hSubBall hWr hW)).2.2.1,
    fun _ hW ↦ (nvML_nbhd_props (hSubBall hWr hW)).2.2.2, fun k ↦ nvML_unbiased k _⟩
  · have := l2OpNorm_wDelta_le_of_mem_multiLayerNeighborhood hWr q
    change _ ≤ (wDelta nvW0).l2OpNorm + 1 / 2 at this
    change _ + 1 / 2 ≤ 1; linarith
  · have := l2OpNorm_wB_le_of_mem_multiLayerNeighborhood hWr q
    change _ ≤ (wB nvW0).l2OpNorm + 1 / 2 at this
    change _ + 1 / 2 ≤ 3; linarith
  · have := l2OpNorm_wC_le_of_mem_multiLayerNeighborhood hWr q
    change _ ≤ (wC nvW0).l2OpNorm + 1 / 2 at this
    change _ + 1 / 2 ≤ 3; linarith
  · have := norm_vecA_le_of_mem_multiLayerNeighborhood hWr q
    change _ ≤ ‖vecA nvW0‖ + 1 / 2 at this
    change _ + 1 / 2 ≤ 4; linarith

/-- Almost-sure trajectory invariants along depth-`2` FedAvg iterates on `(nvMLW0, nvMLEta)`. -/
theorem nvML_traj_avg :
    ∀ᵐ ω ∂trajectoryMeasure 2 2 2 nvClientMeasure, ∀ r : Fin 2,
      let W_r := fedAvgGlobal nvWeights (multiLayerSeqLoss nvEll) nvMLEta nvMLW0 ω r.val
      (∀ e ≤ 2, ∀ k : Fin 2,
        fedAvgLocal nvWeights (multiLayerSeqLoss nvEll) nvMLEta nvMLW0 ω r e k ∈
          multiLayerNeighborhood W_r nvMLR) ∧
      multiLayerNeighborhood W_r nvMLR ⊆ multiLayerStabilitySet 2 2 2 nvMLGamma nvMLDelta nvZ ∧
      (∀ q : Fin 2, (wDelta (W_r.ofLp q)).l2OpNorm + nvMLR q ≤ nvMLMD q) ∧
      (∀ q : Fin 2, (wB (W_r.ofLp q)).l2OpNorm + nvMLR q ≤ nvMLMB q) ∧
      (∀ q : Fin 2, (wC (W_r.ofLp q)).l2OpNorm + nvMLR q ≤ nvMLMC q) ∧
      (∀ q : Fin 2, ‖vecA (W_r.ofLp q)‖ + nvMLR q ≤ nvMLMA q) ∧
      (∀ W ∈ multiLayerNeighborhood W_r nvMLR, LayerTokenNormLe nvZ W nvMLLx) ∧
      (∀ W ∈ multiLayerNeighborhood W_r nvMLR, MultiLayerLossRegularity nvEll nvZ W nvMLLEll 1) ∧
      (∀ k : Fin 2, UnbiasedGradOn (multiLayerSeqLoss nvEll) (nvClientMeasure k)
        (multiLayerClientLoss nvEll (nvClientMeasure k)) (multiLayerNeighborhood W_r nvMLR)) :=
  (nvML_traj_prox 0 (Or.inl rfl)).mono fun ω hω r ↦ by
    dsimp only
    rw [fedAvgGlobal_eq_fedProx_zero]
    simp_rw [fedAvgLocal_eq_fedProx_zero]
    exact hω r

/-- Setup inequalities (nonnegativity, probability weights, support, lower bound, and envelope
radii) for the depth-`2` non-vacuity witness. -/
theorem nvML_setup_props :
    0 ≤ nvMLLEll ∧ (∀ q : Fin 2, 0 ≤ nvMLLx q) ∧ (∀ q : Fin 2, 0 < nvMLGamma q) ∧
    (∀ q : Fin 2, 0 < nvMLDelta q) ∧ (∀ k : Fin 2, 0 ≤ nvWeights k) ∧
    ∑ k : Fin 2, nvWeights k = 1 ∧ (∀ k : Fin 2, nvClientMeasure k nvZᶜ = 0) ∧
    (∀ W : MultiLayerSSMWeights 2 2 2, 0 ≤ federatedGlobalObj nvWeights
      (fun k ↦ multiLayerClientLoss nvEll (nvClientMeasure k)) W) ∧
    (∀ q : Fin 2, 0 < nvMLR q) ∧ (∀ q : Fin 2, 0 ≤ nvMLMD q) ∧
    (∀ q : Fin 2, 0 ≤ nvMLMB q) ∧ (∀ q : Fin 2, 0 ≤ nvMLMC q) ∧
    (∀ q : Fin 2, 0 ≤ nvMLMA q) := by
  obtain ⟨hδ0, hLx1, hδ1, _, _, _, _, _⟩ := nvML_base_props
  have hLoss0 := (nvML_nbhd_props (W := nvMLW0)
    (mem_multiLayerNeighborhood_iff.mpr fun _ ↦ by simp)).2.2.2
  have hp_nn : ∀ k : Fin 2, 0 ≤ nvWeights k := fun _ ↦ by norm_num [nvWeights_def]
  refine ⟨hLoss0.1.le, fun q ↦ by fin_cases q <;> [exact zero_le_one; exact hLx1.le],
    fun _ ↦ zero_lt_one, fun q ↦ by fin_cases q <;> [exact hδ0; exact hδ1], hp_nn,
    by norm_num [Fin.sum_univ_two, nvWeights_def], fun k ↦ ?_, fun W ↦ ?_,
    fun _ ↦ by norm_num [nvMLR], fun _ ↦ by norm_num [nvMLMD],
    fun _ ↦ by norm_num [nvMLMB], fun _ ↦ by norm_num [nvMLMC],
    fun _ ↦ by norm_num [nvMLMA]⟩
  · have hmem : (if k = 0 then nvSeq0 else nvSeq1) ∈ nvZ := by split_ifs <;> simp [nvZ_def]
    simp [nvClientMeasure_def, hmem]
  · refine Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp_nn k) ?_
    dsimp only; rw [nvClientMeasure_def, multiLayerClientLoss_def, integral_dirac,
      multiLayerSeqLoss_def]
    exact mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ by simp only [nvEll_def]; positivity)

/-- Common-envelope smoothness comparison `L_ssm ≤ L_hat ≤ nvMLLhatMax` on the depth-`2`
non-vacuity witness. -/
theorem nvML_Lhat_bound :
    let hQ : 1 ≤ 2 := by decide
    let L_ssm := multiLayerSmoothConst 2 2 nvMLMD nvMLMB nvMLMC nvMLMA nvMLLEll 1 nvMLLx
      nvMLGamma nvMLDelta
    let L_hat := commonHatL 2 2 (finMax hQ nvMLMD) (finMax hQ nvMLMB) (finMax hQ nvMLMC)
      (finMax hQ nvMLMA) nvMLLEll 1 (finMax hQ nvMLLx) (finMax hQ (mlRho nvMLGamma nvMLDelta)) 2
    0 ≤ L_ssm ∧ 0 ≤ L_hat ∧ L_ssm ≤ L_hat ∧ L_hat ≤ nvMLLhatMax := by
  intro hQ L_ssm L_hat
  obtain ⟨_, _, _, _, _, _, hLx_c0, hρ_c0, hρ_c1⟩ := nvML_constants
  obtain ⟨hLell0, hLxq0, hγ, hδ, _, _, _, _, _, hMDq0, hMBq0, hMCq0, hMAq0⟩ := nvML_setup_props
  have hL_ssm_nn : 0 ≤ L_ssm := multiLayerSmoothConst_nonneg 2 2 hMDq0 hMBq0 hMCq0 hMAq0
    hLell0 zero_le_one hLxq0 hγ hδ
  have hL_hat_nn : 0 ≤ L_hat := commonHatL_nonneg 2 2 (finMax_nonneg hQ hMDq0)
    (finMax_nonneg hQ hMBq0) (finMax_nonneg hQ hMCq0) (finMax_nonneg hQ hMAq0)
    hLell0 zero_le_one hLx_c0 hρ_c0 hρ_c1 2
  have hL_ssm_le : L_ssm ≤ L_hat := (multiLayer_consts_le_commonHat hLell0 zero_le_one
    hMDq0 (fun q ↦ le_finMax hQ nvMLMD q) hMBq0 (fun q ↦ le_finMax hQ nvMLMB q)
    hMCq0 (fun q ↦ le_finMax hQ nvMLMC q) hMAq0 (fun q ↦ le_finMax hQ nvMLMA q)
    hLxq0 (fun q ↦ le_finMax hQ nvMLLx q) hγ hδ (fun q ↦ le_finMax hQ (mlRho nvMLGamma nvMLDelta) q)
    (finMax_nonneg hQ hMDq0) (finMax_nonneg hQ hMBq0) (finMax_nonneg hQ hMCq0)
    (finMax_nonneg hQ hMAq0) hLx_c0 hρ_c0 hρ_c1).2
  have hL_hat_le : L_hat ≤ nvMLLhatMax := by
    have hMDmax : finMax hQ nvMLMD = 1 :=
      le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl) (le_finMax hQ nvMLMD ⟨0, hQ⟩)
    have hMBmax : finMax hQ nvMLMB = 3 :=
      le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl) (le_finMax hQ nvMLMB ⟨0, hQ⟩)
    have hMCmax : finMax hQ nvMLMC = 3 :=
      le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl) (le_finMax hQ nvMLMC ⟨0, hQ⟩)
    have hMAmax : finMax hQ nvMLMA = 4 :=
      le_antisymm (Finset.sup'_le _ _ fun _ _ ↦ le_rfl) (le_finMax hQ nvMLMA ⟨0, hQ⟩)
    dsimp only [L_hat]; rw [hMDmax, hMBmax, hMCmax, hMAmax, nvMLLhatMax]
  exact ⟨hL_ssm_nn, hL_hat_nn, hL_ssm_le, hL_hat_le⟩

private theorem nvML_fedavg_ssm_bound :
    let L_client : Fin 2 → MultiLayerSSMWeights 2 2 2 → ℝ :=
      fun k ↦ multiLayerClientLoss nvEll (nvClientMeasure k)
    let G_R := multiLayerGradMomentConst 2 2 nvMLMD nvMLMB nvMLMC nvMLMA nvMLLEll nvMLLx
      nvMLGamma nvMLDelta
    let L_ssm := multiLayerSmoothConst 2 2 nvMLMD nvMLMB nvMLMC nvMLMA nvMLLEll 1 nvMLLx
      nvMLGamma nvMLDelta
    (1 / (2 : ℝ)) * ∑ r : Fin 2, ∫ ω, ‖∇ (federatedGlobalObj nvWeights L_client)
        (fedAvgGlobal nvWeights (multiLayerSeqLoss nvEll) nvMLEta nvMLW0 ω r.val)‖ ^ 2
      ∂trajectoryMeasure 2 2 2 nvClientMeasure ≤
      4 * (federatedGlobalObj nvWeights L_client nvMLW0 - 0) / (nvMLEta * 2 * 2) +
      4 * nvMLEta * L_ssm * G_R ^ 2 / 2 * (∑ k : Fin 2, nvWeights k ^ 2) +
      6 * nvMLEta ^ 2 * L_ssm ^ 2 * (2 - 1) * G_R ^ 2 / 2 +
      48 * nvMLEta ^ 2 * L_ssm ^ 2 * 2 * (2 - 1) * G_R ^ 2 *
        heterogeneityTV nvWeights nvClientMeasure := by
  intro L_client G_R L_ssm
  obtain ⟨_, _, hη0, _, _, hη_L, _, _, _⟩ := nvML_constants
  obtain ⟨_, _, hγ, hδ, hp_nn, hp_sum, hZ, hf_low, hR_pos, _, _, _, _⟩ := nvML_setup_props
  obtain ⟨hL_ssm_nn, hL_hat_nn, hL_ssm_le, hL_hat_le⟩ := nvML_Lhat_bound
  have hη_Lssm : nvMLEta * L_ssm ≤ 1 / 5 := by
    have h1 : nvMLEta * L_ssm ≤ nvMLEta * nvMLLhatMax :=
      mul_le_mul_of_nonneg_left (hL_ssm_le.trans hL_hat_le) hη0.le
    linarith [show nvMLEta * nvMLLhatMax ≤ nvMLEta * (nvMLLhatMax + 1) by nlinarith]
  have hAvg_sq : (nvMLEta * L_ssm) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hη0.le hL_ssm_nn) hη_Lssm 2
  have hAvg := multilayer_fedavg_ssm_convergence (Q := 2) (N := 2) (D := 2) (T := 2) (E := 2)
    (Ξ := 2) hp_nn hp_sum hZ (by decide) (by decide) (by decide) hη0 hR_pos hγ hδ hf_low
    nvML_traj_avg
    (by change nvMLEta * ((2 : ℕ) : ℝ) * L_ssm ≤ 1 / 2; norm_num; linarith)
    (by change 12 * nvMLEta ^ 2 * L_ssm ^ 2 * ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) ≤ 1
        norm_num; linarith [show nvMLEta ^ 2 * L_ssm ^ 2 = (nvMLEta * L_ssm) ^ 2 by ring])
  simpa only [Nat.cast_ofNat] using hAvg.2

private theorem nvML_fedavg_common_bound :
    let hQ : 1 ≤ 2 := by decide
    let L_client : Fin 2 → MultiLayerSSMWeights 2 2 2 → ℝ :=
      fun k ↦ multiLayerClientLoss nvEll (nvClientMeasure k)
    let L_x_c := finMax hQ nvMLLx
    let ρ_c := finMax hQ (mlRho nvMLGamma nvMLDelta)
    let G_hat := commonHatG 2 2 (finMax hQ nvMLMD) (finMax hQ nvMLMB) (finMax hQ nvMLMC)
      (finMax hQ nvMLMA) nvMLLEll L_x_c ρ_c 2
    let L_hat := commonHatL 2 2 (finMax hQ nvMLMD) (finMax hQ nvMLMB) (finMax hQ nvMLMC)
      (finMax hQ nvMLMA) nvMLLEll 1 L_x_c ρ_c 2
    (1 / (2 : ℝ)) * ∑ r : Fin 2, ∫ ω, ‖∇ (federatedGlobalObj nvWeights L_client)
        (fedAvgGlobal nvWeights (multiLayerSeqLoss nvEll) nvMLEta nvMLW0 ω r.val)‖ ^ 2
      ∂trajectoryMeasure 2 2 2 nvClientMeasure ≤
      commonFedAvgRateConst *
        ((federatedGlobalObj nvWeights L_client nvMLW0 - 0) / (nvMLEta * 2 * 2) +
          nvMLEta * L_hat * G_hat ^ 2 * (∑ k : Fin 2, nvWeights k ^ 2) / 2 +
          nvMLEta ^ 2 * L_hat ^ 2 * G_hat ^ 2 * (2 - 1) *
            (1 / 2 + 2 * heterogeneityTV nvWeights nvClientMeasure)) := by
  intro hQ L_client L_x_c ρ_c G_hat L_hat
  obtain ⟨_, _, hη0, _, _, hη_L, _, _, _⟩ := nvML_constants
  obtain ⟨_, _, hγ, hδ, hp_nn, hp_sum, hZ, hf_low, hR_pos, _, _, _, _⟩ := nvML_setup_props
  obtain ⟨_, hL_hat_nn, _, hL_hat_le⟩ := nvML_Lhat_bound
  have hη_Lhat : nvMLEta * L_hat ≤ 1 / 5 := by
    have h1 : nvMLEta * L_hat ≤ nvMLEta * nvMLLhatMax :=
      mul_le_mul_of_nonneg_left hL_hat_le hη0.le
    linarith [show nvMLEta * nvMLLhatMax ≤ nvMLEta * (nvMLLhatMax + 1) by nlinarith]
  have hAvgHat_sq : (nvMLEta * L_hat) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hη0.le hL_hat_nn) hη_Lhat 2
  have hAvgHat := supp_common_fedavg hQ (N := 2) (D := 2) (T := 2) (E := 2) (Ξ := 2)
    hp_nn hp_sum hZ (by decide) (by decide) (by decide) hη0 hR_pos hγ hδ hf_low nvML_traj_avg
    (by change nvMLEta * ((2 : ℕ) : ℝ) * L_hat ≤ 1 / 2; norm_num; linarith)
    (by change 12 * nvMLEta ^ 2 * L_hat ^ 2 * ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) ≤ 1
        norm_num; linarith [show nvMLEta ^ 2 * L_hat ^ 2 = (nvMLEta * L_hat) ^ 2 by ring])
  simpa only [Nat.cast_ofNat] using hAvgHat.2

private theorem nvML_fedprox_bounds :
    let hQ : 1 ≤ 2 := by decide
    let L_client : Fin 2 → MultiLayerSSMWeights 2 2 2 → ℝ :=
      fun k ↦ multiLayerClientLoss nvEll (nvClientMeasure k)
    let G_R := multiLayerGradMomentConst 2 2 nvMLMD nvMLMB nvMLMC nvMLMA nvMLLEll nvMLLx
      nvMLGamma nvMLDelta
    let L_x_c := finMax hQ nvMLLx
    let ρ_c := finMax hQ (mlRho nvMLGamma nvMLDelta)
    let R_mu := multiLayerFedProxRadius nvMLR G_R 1 nvMLEta 2
    let M_D := multiLayerFedProxReducedEnv nvMLMD nvMLR R_mu
    let M_B := multiLayerFedProxReducedEnv nvMLMB nvMLR R_mu
    let M_C := multiLayerFedProxReducedEnv nvMLMC nvMLR R_mu
    let M_A := multiLayerFedProxReducedEnv nvMLMA nvMLR R_mu
    let L_mu := multiLayerSmoothConst 2 2 M_D M_B M_C M_A nvMLLEll 1 nvMLLx nvMLGamma nvMLDelta
    let L_p := multiLayerProxSmoothConst 2 2 M_D M_B M_C M_A nvMLLEll 1 nvMLLx
      nvMLGamma nvMLDelta 1
    let G_mu := multiLayerGradMomentConst 2 2 M_D M_B M_C M_A nvMLLEll nvMLLx
      nvMLGamma nvMLDelta
    let G_hat_mu := commonHatG 2 2 (finMax hQ M_D) (finMax hQ M_B) (finMax hQ M_C)
      (finMax hQ M_A) nvMLLEll L_x_c ρ_c 2
    let L_hat_mu := commonHatL 2 2 (finMax hQ M_D) (finMax hQ M_B) (finMax hQ M_C)
      (finMax hQ M_A) nvMLLEll 1 L_x_c ρ_c 2
    ((1 / (2 : ℝ)) * ∑ r : Fin 2, ∫ ω, ‖∇ (federatedGlobalObj nvWeights L_client)
        (fedProxGlobal nvWeights (multiLayerSeqLoss nvEll) nvMLEta 1 nvMLW0 ω r.val)‖ ^ 2
      ∂trajectoryMeasure 2 2 2 nvClientMeasure ≤
      3 * (federatedGlobalObj nvWeights L_client nvMLW0 - 0) / (nvMLEta * 2 * 2) +
      3 * nvMLEta * L_mu * G_mu ^ 2 / 2 * (∑ k : Fin 2, nvWeights k ^ 2) +
      3 * nvMLEta ^ 2 * L_p ^ 2 * (2 - 1) * G_mu ^ 2 / 2 +
      24 * nvMLEta ^ 2 * L_p ^ 2 * 2 * (2 - 1) * G_mu ^ 2 *
        heterogeneityTV nvWeights nvClientMeasure) ∧
    ((1 / (2 : ℝ)) * ∑ r : Fin 2, ∫ ω, ‖∇ (federatedGlobalObj nvWeights L_client)
        (fedProxGlobal nvWeights (multiLayerSeqLoss nvEll) nvMLEta 1 nvMLW0 ω r.val)‖ ^ 2
      ∂trajectoryMeasure 2 2 2 nvClientMeasure ≤
      commonFedProxRateConst *
        ((federatedGlobalObj nvWeights L_client nvMLW0 - 0) / (nvMLEta * 2 * 2) +
          nvMLEta * L_hat_mu * G_hat_mu ^ 2 * (∑ k : Fin 2, nvWeights k ^ 2) / 2 +
          nvMLEta ^ 2 * (L_hat_mu + 1) ^ 2 * G_hat_mu ^ 2 * (2 - 1) *
            (1 / 2 + 2 * heterogeneityTV nvWeights nvClientMeasure))) := by
  intro hQ L_client G_R L_x_c ρ_c R_mu M_D M_B M_C M_A L_mu L_p G_mu G_hat_mu L_hat_mu
  obtain ⟨hGR0, _, hη0, _, _, hη_L, hLx_c0, hρ_c0, hρ_c1⟩ := nvML_constants
  obtain ⟨hLell0, hLxq0, hγ, hδ, hp_nn, hp_sum, hZ, hf_low, hR_pos, _, _, _, _⟩ := nvML_setup_props
  have hRmu0 : ∀ q, 0 ≤ R_mu q := fun q ↦
    multiLayerFedProxRadius_nonneg (hR_pos q).le hGR0 zero_lt_one hη0.le (by linarith) 2
  have hRmu_le : ∀ q, R_mu q ≤ nvMLR q := multiLayerFedProxRadius_le_left nvMLR G_R 1 nvMLEta 2
  have hMD0 : ∀ q, 0 ≤ M_D q := fun q ↦
    multiLayerFedProxReducedEnv_nonneg (by norm_num [nvMLMD, nvMLR]) (hRmu0 q)
  have hMB0 : ∀ q, 0 ≤ M_B q := fun q ↦
    multiLayerFedProxReducedEnv_nonneg (by norm_num [nvMLMB, nvMLR]) (hRmu0 q)
  have hMC0 : ∀ q, 0 ≤ M_C q := fun q ↦
    multiLayerFedProxReducedEnv_nonneg (by norm_num [nvMLMC, nvMLR]) (hRmu0 q)
  have hMA0 : ∀ q, 0 ≤ M_A q := fun q ↦
    multiLayerFedProxReducedEnv_nonneg (by norm_num [nvMLMA, nvMLR]) (hRmu0 q)
  have hMD_le : finMax hQ M_D ≤ 1 := Finset.sup'_le _ _ fun q _ ↦
    multiLayerFedProxReducedEnv_le nvMLMD (hRmu_le q)
  have hMB_le : finMax hQ M_B ≤ 3 := Finset.sup'_le _ _ fun q _ ↦
    multiLayerFedProxReducedEnv_le nvMLMB (hRmu_le q)
  have hMC_le : finMax hQ M_C ≤ 3 := Finset.sup'_le _ _ fun q _ ↦
    multiLayerFedProxReducedEnv_le nvMLMC (hRmu_le q)
  have hMA_le : finMax hQ M_A ≤ 4 := Finset.sup'_le _ _ fun q _ ↦
    multiLayerFedProxReducedEnv_le nvMLMA (hRmu_le q)
  have hLhat_mu_nn : 0 ≤ L_hat_mu := commonHatL_nonneg 2 2 (finMax_nonneg hQ hMD0)
    (finMax_nonneg hQ hMB0) (finMax_nonneg hQ hMC0) (finMax_nonneg hQ hMA0) hLell0 zero_le_one
    hLx_c0 hρ_c0 hρ_c1 2
  have hLhat_mu_le : L_hat_mu ≤ nvMLLhatMax := by
    rw [nvMLLhatMax]
    exact commonHatL_mono_env (finMax_nonneg hQ hMD0) hMD_le (finMax_nonneg hQ hMB0) hMB_le
      (finMax_nonneg hQ hMC0) hMC_le (finMax_nonneg hQ hMA0) hMA_le hLell0 zero_le_one
      hLx_c0 hρ_c0 hρ_c1 2
  have hLmu_nn : 0 ≤ L_mu :=
    multiLayerSmoothConst_nonneg 2 2 hMD0 hMB0 hMC0 hMA0 hLell0 zero_le_one hLxq0 hγ hδ
  have hLmu_le : L_mu ≤ L_hat_mu := (multiLayer_consts_le_commonHat hLell0 zero_le_one hMD0
    (fun q ↦ le_finMax hQ M_D q) hMB0 (fun q ↦ le_finMax hQ M_B q) hMC0
    (fun q ↦ le_finMax hQ M_C q) hMA0 (fun q ↦ le_finMax hQ M_A q) hLxq0
    (fun q ↦ le_finMax hQ nvMLLx q) hγ hδ (fun q ↦ le_finMax hQ _ q) (finMax_nonneg hQ hMD0)
    (finMax_nonneg hQ hMB0) (finMax_nonneg hQ hMC0) (finMax_nonneg hQ hMA0) hLx_c0 hρ_c0 hρ_c1).2
  have hProx_sq : (nvMLEta * (L_mu + 1)) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have hProxHat_sq : (nvMLEta * (L_hat_mu + 1)) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith) 2
  have hProx := multilayer_fedprox_ssm_convergence (Q := 2) (N := 2) (D := 2) (T := 2) (E := 2)
    (Ξ := 2) hp_nn hp_sum hZ (by decide) (by decide) (by decide) hη0 zero_lt_one (by linarith)
    hR_pos hγ hδ hf_low (nvML_traj_prox 1 (Or.inr rfl))
    (by change nvMLEta * ((2 : ℕ) : ℝ) * L_mu ≤ 1 / 2; push_cast; nlinarith)
    (by change 12 * nvMLEta ^ 2 * L_p ^ 2 * ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) ≤ 1
        have hLp : L_p = L_mu + 1 := rfl
        rw [hLp]; push_cast
        linarith [show nvMLEta ^ 2 * (L_mu + 1) ^ 2 = (nvMLEta * (L_mu + 1)) ^ 2 by ring])
  have hProxHat := supp_common_fedprox hQ (N := 2) (D := 2) (T := 2) (E := 2) (Ξ := 2)
    hp_nn hp_sum hZ (by decide) (by decide) (by decide) hη0 zero_lt_one (by linarith)
    hR_pos hγ hδ hf_low (nvML_traj_prox 1 (Or.inr rfl))
    (by change nvMLEta * ((2 : ℕ) : ℝ) * L_hat_mu ≤ 1 / 2; push_cast; nlinarith)
    (by change 12 * nvMLEta ^ 2 * (L_hat_mu + 1) ^ 2 * ((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) - 1) ≤ 1
        push_cast
        linarith [show nvMLEta ^ 2 * (L_hat_mu + 1) ^ 2 = (nvMLEta * (L_hat_mu + 1)) ^ 2 by ring])
  exact ⟨by simpa only [Nat.cast_ofNat] using hProx.2.1,
    by simpa only [Nat.cast_ofNat] using hProxHat.2.1⟩

/-- Concrete non-degenerate (`Q = 2, N = 2, D = 2, K = 2, T = 2, E = 2, Ξ = 2`, sequence length
`S = 2`, `0 < heterogeneityTV`) depth-`2` intended-domain joint non-vacuity witness simultaneously
instantiating all hypotheses of `multilayer_fedavg_ssm_convergence`,
`multilayer_fedprox_ssm_convergence`, `supp_common_fedavg`, and `supp_common_fedprox`. -/
theorem nonvacuous_multi_layer_ssm_convergence :
    let hQ : 1 ≤ 2 := by decide
    let L_client : Fin 2 → MultiLayerSSMWeights 2 2 2 → ℝ :=
      fun k ↦ multiLayerClientLoss nvEll (nvClientMeasure k)
    let G_R := multiLayerGradMomentConst 2 2 nvMLMD nvMLMB nvMLMC nvMLMA nvMLLEll nvMLLx
      nvMLGamma nvMLDelta
    let L_ssm := multiLayerSmoothConst 2 2 nvMLMD nvMLMB nvMLMC nvMLMA nvMLLEll 1 nvMLLx
      nvMLGamma nvMLDelta
    let L_x_c := finMax hQ nvMLLx
    let ρ_c := finMax hQ (mlRho nvMLGamma nvMLDelta)
    let G_hat := commonHatG 2 2 (finMax hQ nvMLMD) (finMax hQ nvMLMB) (finMax hQ nvMLMC)
      (finMax hQ nvMLMA) nvMLLEll L_x_c ρ_c 2
    let L_hat := commonHatL 2 2 (finMax hQ nvMLMD) (finMax hQ nvMLMB) (finMax hQ nvMLMC)
      (finMax hQ nvMLMA) nvMLLEll 1 L_x_c ρ_c 2
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ 0 < heterogeneityTV nvWeights nvClientMeasure ∧
      ((1 / (2 : ℝ)) * ∑ r : Fin 2, ∫ ω, ‖∇ (federatedGlobalObj nvWeights L_client)
          (fedAvgGlobal nvWeights (multiLayerSeqLoss nvEll) η nvMLW0 ω r.val)‖ ^ 2
        ∂trajectoryMeasure 2 2 2 nvClientMeasure ≤
        4 * (federatedGlobalObj nvWeights L_client nvMLW0 - 0) / (η * 2 * 2) +
        4 * η * L_ssm * G_R ^ 2 / 2 * (∑ k : Fin 2, nvWeights k ^ 2) +
        6 * η ^ 2 * L_ssm ^ 2 * (2 - 1) * G_R ^ 2 / 2 +
        48 * η ^ 2 * L_ssm ^ 2 * 2 * (2 - 1) * G_R ^ 2 *
          heterogeneityTV nvWeights nvClientMeasure) ∧
      ((1 / (2 : ℝ)) * ∑ r : Fin 2, ∫ ω, ‖∇ (federatedGlobalObj nvWeights L_client)
          (fedAvgGlobal nvWeights (multiLayerSeqLoss nvEll) η nvMLW0 ω r.val)‖ ^ 2
        ∂trajectoryMeasure 2 2 2 nvClientMeasure ≤
        commonFedAvgRateConst *
          ((federatedGlobalObj nvWeights L_client nvMLW0 - 0) / (η * 2 * 2) +
            η * L_hat * G_hat ^ 2 * (∑ k : Fin 2, nvWeights k ^ 2) / 2 +
            η ^ 2 * L_hat ^ 2 * G_hat ^ 2 * (2 - 1) *
              (1 / 2 + 2 * heterogeneityTV nvWeights nvClientMeasure))) ∧
      (let R_mu := multiLayerFedProxRadius nvMLR G_R 1 η 2
       let M_D := multiLayerFedProxReducedEnv nvMLMD nvMLR R_mu
       let M_B := multiLayerFedProxReducedEnv nvMLMB nvMLR R_mu
       let M_C := multiLayerFedProxReducedEnv nvMLMC nvMLR R_mu
       let M_A := multiLayerFedProxReducedEnv nvMLMA nvMLR R_mu
       let L_mu := multiLayerSmoothConst 2 2 M_D M_B M_C M_A nvMLLEll 1 nvMLLx
         nvMLGamma nvMLDelta
       let L_p := multiLayerProxSmoothConst 2 2 M_D M_B M_C M_A nvMLLEll 1 nvMLLx
         nvMLGamma nvMLDelta 1
       let G_mu := multiLayerGradMomentConst 2 2 M_D M_B M_C M_A nvMLLEll nvMLLx
         nvMLGamma nvMLDelta
       let G_hat_mu := commonHatG 2 2 (finMax hQ M_D) (finMax hQ M_B) (finMax hQ M_C)
         (finMax hQ M_A) nvMLLEll L_x_c ρ_c 2
       let L_hat_mu := commonHatL 2 2 (finMax hQ M_D) (finMax hQ M_B) (finMax hQ M_C)
         (finMax hQ M_A) nvMLLEll 1 L_x_c ρ_c 2
       (1 / (2 : ℝ)) * ∑ r : Fin 2, ∫ ω, ‖∇ (federatedGlobalObj nvWeights L_client)
          (fedProxGlobal nvWeights (multiLayerSeqLoss nvEll) η 1 nvMLW0 ω r.val)‖ ^ 2
        ∂trajectoryMeasure 2 2 2 nvClientMeasure ≤
        3 * (federatedGlobalObj nvWeights L_client nvMLW0 - 0) / (η * 2 * 2) +
        3 * η * L_mu * G_mu ^ 2 / 2 * (∑ k : Fin 2, nvWeights k ^ 2) +
        3 * η ^ 2 * L_p ^ 2 * (2 - 1) * G_mu ^ 2 / 2 +
        24 * η ^ 2 * L_p ^ 2 * 2 * (2 - 1) * G_mu ^ 2 *
          heterogeneityTV nvWeights nvClientMeasure ∧
       (1 / (2 : ℝ)) * ∑ r : Fin 2, ∫ ω, ‖∇ (federatedGlobalObj nvWeights L_client)
          (fedProxGlobal nvWeights (multiLayerSeqLoss nvEll) η 1 nvMLW0 ω r.val)‖ ^ 2
        ∂trajectoryMeasure 2 2 2 nvClientMeasure ≤
        commonFedProxRateConst *
          ((federatedGlobalObj nvWeights L_client nvMLW0 - 0) / (η * 2 * 2) +
            η * L_hat_mu * G_hat_mu ^ 2 * (∑ k : Fin 2, nvWeights k ^ 2) / 2 +
            η ^ 2 * (L_hat_mu + 1) ^ 2 * G_hat_mu ^ 2 * (2 - 1) *
              (1 / 2 + 2 * heterogeneityTV nvWeights nvClientMeasure))) := by
  intro hQ L_client G_R L_ssm L_x_c ρ_c G_hat L_hat
  obtain ⟨_, _, hη0, hη12, _, _, _, _, _⟩ := nvML_constants
  exact ⟨nvMLEta, hη0, by linarith, nv_heterogeneity_pos,
    nvML_fedavg_ssm_bound, nvML_fedavg_common_bound,
    nvML_fedprox_bounds.1, nvML_fedprox_bounds.2⟩

end MultiLayerNonVacuity

end Papers.arxiv_2610_02659
