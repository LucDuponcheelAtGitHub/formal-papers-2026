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
public import Papers.arxiv_2610_02659.Defs
public import Papers.arxiv_2610_02659.MultiLayerConvergence
public import Papers.arxiv_2610_02659.MultiLayerScaling

import Mathlib.Analysis.Asymptotics.Lemmas
import Papers.arxiv_2610_02659.MultiLayerEnvelopes
import Papers.arxiv_2610_02659.MultiLayerGradient
import Papers.arxiv_2610_02659.StochasticOptimization

/-!
# Multi-Layer Common-Envelope Federated Convergence Rate Corollaries

Common-layer convergence rate corollaries for depth-`Q` selective SSMs under FedAvg and FedProx,
with purely
numerical `Asymptotics.IsBigOWith` / `Asymptotics.IsBigO` guarantees (`48` and `24`, independent
of `μ` and depth `Q`), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_02659.commonFedAvgRateConst`,
  `Papers.arxiv_2610_02659.commonFedProxRateConst`: exact numerical rate constants `48` and `24`
  (independent of `μ`, `Q`, `N`, `D`, envelopes, stability, and optimization parameters).
- `Papers.arxiv_2610_02659.supp_common_fedavg_of_bounds`,
  `Papers.arxiv_2610_02659.supp_common_fedavg`,
  `Papers.arxiv_2610_02659.MultiLayerCommonFedAvgInstance`,
  `Papers.arxiv_2610_02659.multiLayerCommonFedAvgGradSq`,
  `Papers.arxiv_2610_02659.multiLayerCommonFedAvgRateRHS`,
  `Papers.arxiv_2610_02659.supp_common_fedavg_isBigOWith`,
  `Papers.arxiv_2610_02659.supp_common_fedavg_isBigO`: multi-layer FedAvg convergence under
  common layer envelopes.
- `Papers.arxiv_2610_02659.supp_common_fedprox_of_bounds`,
  `Papers.arxiv_2610_02659.supp_common_fedprox`,
  `Papers.arxiv_2610_02659.MultiLayerCommonFedProxInstance`,
  `Papers.arxiv_2610_02659.multiLayerCommonFedProxGradSq`,
  `Papers.arxiv_2610_02659.multiLayerCommonFedProxRateRHS`,
  `Papers.arxiv_2610_02659.supp_common_fedprox_isBigOWith`,
  `Papers.arxiv_2610_02659.supp_common_fedprox_isBigO`: multi-layer FedProx convergence and
  layerwise contraction under reduced common envelopes.

## Source correspondence

Formalizes `arXiv:2610.02659v2`, `appendix.tex` lines 2780–2846:
- `\label{cor:supp_common_fedavg}` (`appendix.tex`, lines 2780–2802).
- `\label{cor:supp_common_fedprox}` (`appendix.tex`, lines 2804–2846).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2610_02659

open Asymptotics Filter MeasureTheory Metric Set
open scoped ENNReal Gradient Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

/-! ### Common-Layer Envelope FedAvg and FedProx Rate Corollaries -/

section CommonConvergence

/-- Purely numerical rate constant `48` for multi-layer FedAvg under common layer envelopes. -/
def commonFedAvgRateConst : ℝ := 48

/-- Purely numerical rate constant `24` for multi-layer FedProx under reduced common layer
envelopes, independent of `μ`. -/
def commonFedProxRateConst : ℝ := 24

theorem commonFedAvgRateConst_def : commonFedAvgRateConst = 48 := rfl

theorem commonFedProxRateConst_def : commonFedProxRateConst = 24 := rfl

private theorem rate_sum_comb {a b c d C c1 c2 c3 c4 x1 x2 x3 x4 : ℝ}
    (hx1 : 0 ≤ x1) (hx2 : 0 ≤ x2) (hx3 : 0 ≤ x3) (hx4 : 0 ≤ x4)
    (hc1 : c1 ≤ C) (hc2 : c2 ≤ C) (hc3 : c3 ≤ C) (hc4 : c4 ≤ C)
    (ha : a ≤ c1 * x1) (hb : b ≤ c2 * x2) (hc : c ≤ c3 * x3) (hd : d ≤ c4 * x4) :
    a + b + c + d ≤ C * (x1 + x2 + x3 + x4) := by
  have h1 := ha.trans (mul_le_mul_of_nonneg_right hc1 hx1)
  have h2 := hb.trans (mul_le_mul_of_nonneg_right hc2 hx2)
  have h3 := hc.trans (mul_le_mul_of_nonneg_right hc3 hx3)
  have h4 := hd.trans (mul_le_mul_of_nonneg_right hc4 hx4)
  linarith

private theorem env_nonneg_of_mlTraj {Q N D T E K Ξ : ℕ} {P : Fin K → Measure (SeqPair D)}
    [∀ k, IsProbabilityMeasure (P k)] {Z : Set (SeqPair D)}
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {globalSeq : TrajectorySample D T E K Ξ → ℕ → MultiLayerSSMWeights Q N D}
    {localSeq : TrajectorySample D T E K Ξ → Fin T → ℕ → Fin K → MultiLayerSSMWeights Q N D}
    {L_client : Fin K → MultiLayerSSMWeights Q N D → ℝ}
    {R_vec γ δ M_Delta_q M_B_q M_C_q M_A_q L_x_q : Fin Q → ℝ} {L_ell H_ell : ℝ}
    (hT : 1 ≤ T) (hR : ∀ q, 0 < R_vec q)
    (hTraj : ∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T,
      let W_r := globalSeq ω r.val
      (∀ e ≤ E, ∀ k : Fin K, localSeq ω r e k ∈ multiLayerNeighborhood W_r R_vec) ∧
      multiLayerNeighborhood W_r R_vec ⊆ multiLayerStabilitySet Q N D γ δ Z ∧
      (∀ q : Fin Q, (wDelta (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_Delta_q q) ∧
      (∀ q : Fin Q, (wB (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_B_q q) ∧
      (∀ q : Fin Q, (wC (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_C_q q) ∧
      (∀ q : Fin Q, ‖vecA (W_r.ofLp q)‖ + R_vec q ≤ M_A_q q) ∧
      (∀ W ∈ multiLayerNeighborhood W_r R_vec, LayerTokenNormLe Z W L_x_q) ∧
      (∀ W ∈ multiLayerNeighborhood W_r R_vec, MultiLayerLossRegularity ell Z W L_ell H_ell) ∧
      (∀ k : Fin K, UnbiasedGradOn (multiLayerSeqLoss ell) (P k) (L_client k)
        (multiLayerNeighborhood W_r R_vec))) :
    0 ≤ L_ell ∧ 0 ≤ H_ell ∧ (∀ q, R_vec q ≤ M_Delta_q q) ∧ (∀ q, R_vec q ≤ M_B_q q) ∧
      (∀ q, R_vec q ≤ M_C_q q) ∧ (∀ q, R_vec q ≤ M_A_q q) ∧
      (∀ q, 0 ≤ M_Delta_q q) ∧ (∀ q, 0 ≤ M_B_q q) ∧ (∀ q, 0 ≤ M_C_q q) ∧
      (∀ q, 0 ≤ M_A_q q) ∧ (∀ q, 0 ≤ L_x_q q) := by
  have _ := isProbabilityMeasure_trajectoryMeasure T E Ξ P
  obtain ⟨ω₀, hω₀⟩ := hTraj.exists
  rcases hω₀ ⟨0, hT⟩ with ⟨_, _, hMD, hMB, hMC, hMA, hIn, hLoss, _⟩
  set W_r := globalSeq ω₀ 0
  have hWr : W_r ∈ multiLayerNeighborhood W_r R_vec :=
    mem_multiLayerNeighborhood_iff.mpr fun q ↦ by simp [(hR q).le]
  rcases hLoss W_r hWr with ⟨hL, hH, _, _⟩
  have hR_MD : ∀ q, R_vec q ≤ M_Delta_q q := fun q ↦ by
    linarith [Matrix.l2OpNorm_nonneg (wDelta (W_r.ofLp q)), hMD q]
  have hR_MB : ∀ q, R_vec q ≤ M_B_q q := fun q ↦ by
    linarith [Matrix.l2OpNorm_nonneg (wB (W_r.ofLp q)), hMB q]
  have hR_MC : ∀ q, R_vec q ≤ M_C_q q := fun q ↦ by
    linarith [Matrix.l2OpNorm_nonneg (wC (W_r.ofLp q)), hMC q]
  have hR_MA : ∀ q, R_vec q ≤ M_A_q q := fun q ↦ by
    linarith [norm_nonneg (vecA (W_r.ofLp q)), hMA q]
  exact ⟨hL.le, hH.le, hR_MD, hR_MB, hR_MC, hR_MA,
    fun q ↦ (hR q).le.trans (hR_MD q), fun q ↦ (hR q).le.trans (hR_MB q),
    fun q ↦ (hR q).le.trans (hR_MC q), fun q ↦ (hR q).le.trans (hR_MA q),
    fun q ↦ ((hIn W_r hWr).1 q).le⟩

/-- Common-envelope multi-layer FedAvg convergence bound under arbitrary common upper bounds
`(M_Δ, M_B, M_C, M_A, L_x, ρ)`. -/
theorem supp_common_fedavg_of_bounds {Q N D T E K Ξ : ℕ}
    {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin K, p k = 1)
    {P : Fin K → Measure (SeqPair D)} [∀ k, IsProbabilityMeasure (P k)]
    {Z : Set (SeqPair D)} (hZ : ∀ k, P k Zᶜ = 0)
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {L_client : Fin K → MultiLayerSSMWeights Q N D → ℝ}
    {W0 : MultiLayerSSMWeights Q N D} {f_star η L_ell H_ell M_Delta M_B M_C M_A L_x ρ : ℝ}
    {R_vec γ δ M_Delta_q M_B_q M_C_q M_A_q L_x_q : Fin Q → ℝ}
    (hT : 1 ≤ T) (hE : 1 ≤ E) (hΞ : 1 ≤ Ξ) (hη : 0 < η)
    (hR : ∀ q, 0 < R_vec q) (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q)
    (hf_low : ∀ W : MultiLayerSSMWeights Q N D, f_star ≤ federatedGlobalObj p L_client W)
    (hTraj : ∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T,
      let W_r := fedAvgGlobal p (multiLayerSeqLoss ell) η W0 ω r.val
      (∀ e ≤ E, ∀ k : Fin K,
        fedAvgLocal p (multiLayerSeqLoss ell) η W0 ω r e k ∈ multiLayerNeighborhood W_r R_vec) ∧
      multiLayerNeighborhood W_r R_vec ⊆ multiLayerStabilitySet Q N D γ δ Z ∧
      (∀ q : Fin Q, (wDelta (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_Delta_q q) ∧
      (∀ q : Fin Q, (wB (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_B_q q) ∧
      (∀ q : Fin Q, (wC (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_C_q q) ∧
      (∀ q : Fin Q, ‖vecA (W_r.ofLp q)‖ + R_vec q ≤ M_A_q q) ∧
      (∀ W ∈ multiLayerNeighborhood W_r R_vec, LayerTokenNormLe Z W L_x_q) ∧
      (∀ W ∈ multiLayerNeighborhood W_r R_vec, MultiLayerLossRegularity ell Z W L_ell H_ell) ∧
      (∀ k : Fin K, UnbiasedGradOn (multiLayerSeqLoss ell) (P k) (L_client k)
        (multiLayerNeighborhood W_r R_vec)))
    (hMD0 : 0 ≤ M_Delta) (hMD : ∀ q, M_Delta_q q ≤ M_Delta)
    (hMB0 : 0 ≤ M_B) (hMB : ∀ q, M_B_q q ≤ M_B)
    (hMC0 : 0 ≤ M_C) (hMC : ∀ q, M_C_q q ≤ M_C)
    (hMA0 : 0 ≤ M_A) (hMA : ∀ q, M_A_q q ≤ M_A)
    (hLx0 : 0 ≤ L_x) (hLx : ∀ q, L_x_q q ≤ L_x)
    (hρ0 : 0 ≤ ρ) (hρ : ∀ q, mlRho γ δ q ≤ ρ) (hρ1 : ρ < 1) :
    let G_hat := commonHatG N D M_Delta M_B M_C M_A L_ell L_x ρ Q
    let L_hat := commonHatL N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ Q
    η * (E : ℝ) * L_hat ≤ 1 / 2 → 12 * η ^ 2 * L_hat ^ 2 * (E : ℝ) * ((E : ℝ) - 1) ≤ 1 →
    (∀ r : Fin T, Integrable (fun ω ↦ ‖∇ (federatedGlobalObj p L_client)
      (fedAvgGlobal p (multiLayerSeqLoss ell) η W0 ω r.val)‖ ^ 2) (trajectoryMeasure T E Ξ P)) ∧
    (1 / (T : ℝ)) * ∑ r : Fin T, ∫ ω, ‖∇ (federatedGlobalObj p L_client)
      (fedAvgGlobal p (multiLayerSeqLoss ell) η W0 ω r.val)‖ ^ 2 ∂trajectoryMeasure T E Ξ P ≤
      commonFedAvgRateConst *
        ((federatedGlobalObj p L_client W0 - f_star) / (η * (E : ℝ) * (T : ℝ)) +
          η * L_hat * G_hat ^ 2 * (∑ k : Fin K, p k ^ 2) / (Ξ : ℝ) +
          η ^ 2 * L_hat ^ 2 * G_hat ^ 2 * ((E : ℝ) - 1) *
            (1 / (Ξ : ℝ) + (E : ℝ) * heterogeneityTV p P)) := by
  intro G_hat L_hat hη_step1 hη_step2
  obtain ⟨hLell, hHell, _, _, _, _, hMDq0, hMBq0, hMCq0, hMAq0, hLxq0⟩ :=
    env_nonneg_of_mlTraj (localSeq := fedAvgLocal p (multiLayerSeqLoss ell) η W0) hT hR hTraj
  obtain ⟨hG_le, hL_le⟩ := multiLayer_consts_le_commonHat hLell hHell hMDq0 hMD hMBq0 hMB
    hMCq0 hMC hMAq0 hMA hLxq0 hLx hγ hδ hρ hMD0 hMB0 hMC0 hMA0 hLx0 hρ0 hρ1
  set L_ssm := multiLayerSmoothConst N D M_Delta_q M_B_q M_C_q M_A_q L_ell H_ell L_x_q γ δ
  set G_ssm := multiLayerGradMomentConst N D M_Delta_q M_B_q M_C_q M_A_q L_ell L_x_q γ δ
  have hL_nn : 0 ≤ L_ssm :=
    multiLayerSmoothConst_nonneg N D hMDq0 hMBq0 hMCq0 hMAq0 hLell hHell hLxq0 hγ hδ
  have hG_nn : 0 ≤ G_ssm := multiLayerGradMomentConst_nonneg N D hLell
  have hLhat0 : 0 ≤ L_hat :=
    commonHatL_nonneg N D hMD0 hMB0 hMC0 hMA0 hLell hHell hLx0 hρ0 hρ1 Q
  have hGhat0 : 0 ≤ G_hat := commonHatG_nonneg N D hMD0 hMB0 hMC0 hMA0 hLell hLx0 hρ0 hρ1 Q
  have hE1 : 0 ≤ (E : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ E from Nat.one_le_cast.mpr hE]
  have hstep1 : η * (E : ℝ) * L_ssm ≤ 1 / 2 := (by gcongr : _ ≤ η * (E : ℝ) * L_hat).trans hη_step1
  have hstep2 : 12 * η ^ 2 * L_ssm ^ 2 * (E : ℝ) * ((E : ℝ) - 1) ≤ 1 :=
    (by gcongr : _ ≤ 12 * η ^ 2 * L_hat ^ 2 * (E : ℝ) * ((E : ℝ) - 1)).trans hη_step2
  have hconv := multilayer_fedavg_ssm_convergence hp_nn hp_sum hZ hT hE hΞ hη hR hγ hδ hf_low hTraj
    hstep1 hstep2
  have hF0 : 0 ≤ federatedGlobalObj p L_client W0 - f_star := sub_nonneg.mpr (hf_low W0)
  have hP20 : 0 ≤ ∑ k : Fin K, p k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hHTV : 0 ≤ heterogeneityTV p P :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp_nn k) (sq_nonneg _)
  have ha : 4 * (federatedGlobalObj p L_client W0 - f_star) / (η * (E : ℝ) * (T : ℝ)) ≤
      4 * ((federatedGlobalObj p L_client W0 - f_star) / (η * (E : ℝ) * (T : ℝ))) := by ring_nf; rfl
  have hb : 4 * η * L_ssm * G_ssm ^ 2 / (Ξ : ℝ) * (∑ k : Fin K, p k ^ 2) ≤
      4 * (η * L_hat * G_hat ^ 2 * (∑ k : Fin K, p k ^ 2) / (Ξ : ℝ)) := by
    refine (by gcongr : _ ≤ 4 * η * L_hat * G_hat ^ 2 / (Ξ : ℝ) * _).trans_eq ?_; ring
  have hc : 6 * η ^ 2 * L_ssm ^ 2 * ((E : ℝ) - 1) * G_ssm ^ 2 / (Ξ : ℝ) ≤
      6 * (η ^ 2 * L_hat ^ 2 * G_hat ^ 2 * ((E : ℝ) - 1) * (1 / (Ξ : ℝ))) := by
    refine (by gcongr : _ ≤ 6 * η ^ 2 * L_hat ^ 2 * ((E : ℝ) - 1) * G_hat ^ 2 / (Ξ : ℝ)).trans_eq ?_
    ring
  have hd : 48 * η ^ 2 * L_ssm ^ 2 * (E : ℝ) * ((E : ℝ) - 1) * G_ssm ^ 2 * heterogeneityTV p P ≤
      48 * (η ^ 2 * L_hat ^ 2 * G_hat ^ 2 * ((E : ℝ) - 1) * ((E : ℝ) * heterogeneityTV p P)) := by
    refine (by gcongr : _ ≤ 48 * η ^ 2 * L_hat ^ 2 * (E : ℝ) * ((E : ℝ) - 1) * G_hat ^ 2 *
      heterogeneityTV p P).trans_eq ?_; ring
  refine ⟨hconv.1, hconv.2.trans ((rate_sum_comb (by positivity) (by positivity) (by positivity)
    (by positivity) (by norm_num) (by norm_num) (by norm_num) le_rfl ha hb hc hd).trans_eq ?_)⟩
  rw [commonFedAvgRateConst_def]; ring

/-- Multi-layer FedAvg convergence under `finMax` common layer envelopes for `1 ≤ Q`
(`\label{cor:supp_common_fedavg}`, `appendix.tex:2781–2795`). -/
theorem supp_common_fedavg {Q N D T E K Ξ : ℕ} (hQ : 1 ≤ Q)
    {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin K, p k = 1)
    {P : Fin K → Measure (SeqPair D)} [∀ k, IsProbabilityMeasure (P k)]
    {Z : Set (SeqPair D)} (hZ : ∀ k, P k Zᶜ = 0)
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {L_client : Fin K → MultiLayerSSMWeights Q N D → ℝ}
    {W0 : MultiLayerSSMWeights Q N D} {f_star η L_ell H_ell : ℝ}
    {R_vec γ δ M_Delta_q M_B_q M_C_q M_A_q L_x_q : Fin Q → ℝ}
    (hT : 1 ≤ T) (hE : 1 ≤ E) (hΞ : 1 ≤ Ξ) (hη : 0 < η)
    (hR : ∀ q, 0 < R_vec q) (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q)
    (hf_low : ∀ W : MultiLayerSSMWeights Q N D, f_star ≤ federatedGlobalObj p L_client W)
    (hTraj : ∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T,
      let W_r := fedAvgGlobal p (multiLayerSeqLoss ell) η W0 ω r.val
      (∀ e ≤ E, ∀ k : Fin K,
        fedAvgLocal p (multiLayerSeqLoss ell) η W0 ω r e k ∈ multiLayerNeighborhood W_r R_vec) ∧
      multiLayerNeighborhood W_r R_vec ⊆ multiLayerStabilitySet Q N D γ δ Z ∧
      (∀ q : Fin Q, (wDelta (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_Delta_q q) ∧
      (∀ q : Fin Q, (wB (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_B_q q) ∧
      (∀ q : Fin Q, (wC (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_C_q q) ∧
      (∀ q : Fin Q, ‖vecA (W_r.ofLp q)‖ + R_vec q ≤ M_A_q q) ∧
      (∀ W ∈ multiLayerNeighborhood W_r R_vec, LayerTokenNormLe Z W L_x_q) ∧
      (∀ W ∈ multiLayerNeighborhood W_r R_vec, MultiLayerLossRegularity ell Z W L_ell H_ell) ∧
      (∀ k : Fin K, UnbiasedGradOn (multiLayerSeqLoss ell) (P k) (L_client k)
        (multiLayerNeighborhood W_r R_vec))) :
    let L_x := finMax hQ L_x_q; let ρ := finMax hQ (mlRho γ δ)
    let M_Delta := finMax hQ M_Delta_q; let M_B := finMax hQ M_B_q
    let M_C := finMax hQ M_C_q; let M_A := finMax hQ M_A_q
    let G_hat := commonHatG N D M_Delta M_B M_C M_A L_ell L_x ρ Q
    let L_hat := commonHatL N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ Q
    η * (E : ℝ) * L_hat ≤ 1 / 2 → 12 * η ^ 2 * L_hat ^ 2 * (E : ℝ) * ((E : ℝ) - 1) ≤ 1 →
    (∀ r : Fin T, Integrable (fun ω ↦ ‖∇ (federatedGlobalObj p L_client)
      (fedAvgGlobal p (multiLayerSeqLoss ell) η W0 ω r.val)‖ ^ 2) (trajectoryMeasure T E Ξ P)) ∧
    (1 / (T : ℝ)) * ∑ r : Fin T, ∫ ω, ‖∇ (federatedGlobalObj p L_client)
      (fedAvgGlobal p (multiLayerSeqLoss ell) η W0 ω r.val)‖ ^ 2 ∂trajectoryMeasure T E Ξ P ≤
      commonFedAvgRateConst *
        ((federatedGlobalObj p L_client W0 - f_star) / (η * (E : ℝ) * (T : ℝ)) +
          η * L_hat * G_hat ^ 2 * (∑ k : Fin K, p k ^ 2) / (Ξ : ℝ) +
          η ^ 2 * L_hat ^ 2 * G_hat ^ 2 * ((E : ℝ) - 1) *
            (1 / (Ξ : ℝ) + (E : ℝ) * heterogeneityTV p P)) := by
  intro L_x ρ M_Delta M_B M_C M_A G_hat L_hat hstep1 hstep2
  obtain ⟨_, _, _, _, _, _, hMDq0, hMBq0, hMCq0, hMAq0, hLxq0⟩ :=
    env_nonneg_of_mlTraj (localSeq := fedAvgLocal p (multiLayerSeqLoss ell) η W0) hT hR hTraj
  exact supp_common_fedavg_of_bounds hp_nn hp_sum hZ hT hE hΞ hη hR hγ hδ hf_low hTraj
    (finMax_nonneg hQ hMDq0) (fun q ↦ le_finMax hQ M_Delta_q q)
    (finMax_nonneg hQ hMBq0) (fun q ↦ le_finMax hQ M_B_q q)
    (finMax_nonneg hQ hMCq0) (fun q ↦ le_finMax hQ M_C_q q)
    (finMax_nonneg hQ hMAq0) (fun q ↦ le_finMax hQ M_A_q q)
    (finMax_nonneg hQ hLxq0) (fun q ↦ le_finMax hQ L_x_q q)
    (finMax_nonneg hQ fun q ↦ mlRho_nonneg γ δ q) (fun q ↦ le_finMax hQ (mlRho γ δ) q)
    ((finMax_lt_iff hQ _).mpr fun q ↦ mlRho_lt_one (hγ q) (hδ q)) hstep1 hstep2

/-- Bundled valid multi-layer common-envelope FedAvg instance with all depth, architecture,
envelope, stability, and optimization parameters free. -/
@[ext]
structure MultiLayerCommonFedAvgInstance where
  /-- Model depth `Q`. -/ (Q : ℕ)
  /-- State dimension `N`. -/ (N : ℕ)
  /-- Feature dimension `D`. -/ (D : ℕ)
  /-- Number of communication rounds `T`. -/ (T : ℕ)
  /-- Number of local SGD steps per round `E`. -/ (E : ℕ)
  /-- Number of participating clients `K`. -/ (K : ℕ)
  /-- Local mini-batch size `Ξ`. -/ (Ξ : ℕ)
  /-- Positive depth `1 ≤ Q`. -/ (hQ : 1 ≤ Q)
  /-- Aggregation weights summing to `1`. -/ (p : Fin K → ℝ)
  /-- Nonnegativity of client weights. -/ (hp_nn : ∀ k, 0 ≤ p k)
  /-- Normalization of client weights. -/ (hp_sum : ∑ k : Fin K, p k = 1)
  /-- Client sequence distributions. -/ (P : Fin K → Measure (SeqPair D))
  /-- Probability-measure instance per client. -/ (instP : ∀ k, IsProbabilityMeasure (P k))
  /-- Admissible sequence support set. -/ (Z : Set (SeqPair D))
  /-- Each client distribution is supported on `Z`. -/ (hZ : ∀ k, P k Zᶜ = 0)
  /-- Per-token loss function `ℓ_t`. -/
  (ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
  /-- Client local objective functions. -/ (L_client : Fin K → MultiLayerSSMWeights Q N D → ℝ)
  /-- Initial multi-layer server weights. -/ (W0 : MultiLayerSSMWeights Q N D)
  /-- Uniform lower bound `f^*` on global objective. -/ (f_star : ℝ)
  /-- Local learning rate `η`. -/ (η : ℝ)
  /-- Token-loss gradient Lipschitz constant `L_ℓ`. -/ (L_ell : ℝ)
  /-- Token-loss Hessian Lipschitz constant `H_ℓ`. -/ (H_ell : ℝ)
  /-- Layerwise neighborhood radii `R_q`. -/ (R_vec : Fin Q → ℝ)
  /-- Layerwise decay margins `γ_q`. -/ (γ : Fin Q → ℝ)
  /-- Layerwise Softplus margins `δ_q`. -/ (δ : Fin Q → ℝ)
  /-- Layerwise operator-norm envelopes on `W_Δ`. -/ (M_Delta_q : Fin Q → ℝ)
  /-- Layerwise operator-norm envelopes on `W_B`. -/ (M_B_q : Fin Q → ℝ)
  /-- Layerwise operator-norm envelopes on `W_C`. -/ (M_C_q : Fin Q → ℝ)
  /-- Layerwise norm envelopes on `A`. -/ (M_A_q : Fin Q → ℝ)
  /-- Layerwise input-norm bounds `L_{x,q}`. -/ (L_x_q : Fin Q → ℝ)
  /-- At least one communication round. -/ (hT : 1 ≤ T)
  /-- At least one local step per round. -/ (hE : 1 ≤ E)
  /-- Positive mini-batch size. -/ (hΞ : 1 ≤ Ξ)
  /-- Positive learning rate. -/ (hη : 0 < η)
  /-- Positivity of layerwise radii. -/ (hR : ∀ q, 0 < R_vec q)
  /-- Positivity of layerwise `γ_q`. -/ (hγ : ∀ q, 0 < γ q)
  /-- Positivity of layerwise `δ_q`. -/ (hδ : ∀ q, 0 < δ q)
  /-- Global objective bounded below by `f_star`. -/
  (hf_low : ∀ W : MultiLayerSSMWeights Q N D, f_star ≤ federatedGlobalObj p L_client W)
  /-- Trajectory stability, envelope, input, regularity, and unbiasedness event. -/
  (hTraj : ∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T,
    let W_r := fedAvgGlobal p (multiLayerSeqLoss ell) η W0 ω r.val
    (∀ e ≤ E, ∀ k : Fin K,
      fedAvgLocal p (multiLayerSeqLoss ell) η W0 ω r e k ∈ multiLayerNeighborhood W_r R_vec) ∧
    multiLayerNeighborhood W_r R_vec ⊆ multiLayerStabilitySet Q N D γ δ Z ∧
    (∀ q : Fin Q, (wDelta (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_Delta_q q) ∧
    (∀ q : Fin Q, (wB (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_B_q q) ∧
    (∀ q : Fin Q, (wC (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_C_q q) ∧
    (∀ q : Fin Q, ‖vecA (W_r.ofLp q)‖ + R_vec q ≤ M_A_q q) ∧
    (∀ W ∈ multiLayerNeighborhood W_r R_vec, LayerTokenNormLe Z W L_x_q) ∧
    (∀ W ∈ multiLayerNeighborhood W_r R_vec, MultiLayerLossRegularity ell Z W L_ell H_ell) ∧
    (∀ k : Fin K, UnbiasedGradOn (multiLayerSeqLoss ell) (P k) (L_client k)
      (multiLayerNeighborhood W_r R_vec)))
  /-- First step-size condition `η E L̂_Q ≤ 1 / 2`. -/
  (hη_step1 : η * (E : ℝ) * commonHatL N D (finMax hQ M_Delta_q) (finMax hQ M_B_q)
    (finMax hQ M_C_q) (finMax hQ M_A_q) L_ell H_ell (finMax hQ L_x_q) (finMax hQ (mlRho γ δ))
    Q ≤ 1 / 2)
  /-- Second step-size condition `12 η² L̂_Q² E (E - 1) ≤ 1`. -/
  (hη_step2 : 12 * η ^ 2 * commonHatL N D (finMax hQ M_Delta_q) (finMax hQ M_B_q)
    (finMax hQ M_C_q) (finMax hQ M_A_q) L_ell H_ell (finMax hQ L_x_q) (finMax hQ (mlRho γ δ))
    Q ^ 2 * (E : ℝ) * ((E : ℝ) - 1) ≤ 1)

/-- Mean expected squared gradient norm along a valid multi-layer FedAvg trajectory. -/
def multiLayerCommonFedAvgGradSq (x : MultiLayerCommonFedAvgInstance) : ℝ :=
  (1 / (x.T : ℝ)) * ∑ r : Fin x.T, ∫ ω, ‖∇ (federatedGlobalObj x.p x.L_client)
    (fedAvgGlobal x.p (multiLayerSeqLoss x.ell) x.η x.W0 ω r.val)‖ ^ 2
    ∂trajectoryMeasure x.T x.E x.Ξ x.P

/-- Common-envelope rate RHS of `\label{cor:supp_common_fedavg}`. -/
def multiLayerCommonFedAvgRateRHS (x : MultiLayerCommonFedAvgInstance) : ℝ :=
  let L_x := finMax x.hQ x.L_x_q; let ρ := finMax x.hQ (mlRho x.γ x.δ)
  let M_Delta := finMax x.hQ x.M_Delta_q; let M_B := finMax x.hQ x.M_B_q
  let M_C := finMax x.hQ x.M_C_q; let M_A := finMax x.hQ x.M_A_q
  let G_hat := commonHatG x.N x.D M_Delta M_B M_C M_A x.L_ell L_x ρ x.Q
  let L_hat := commonHatL x.N x.D M_Delta M_B M_C M_A x.L_ell x.H_ell L_x ρ x.Q
  (federatedGlobalObj x.p x.L_client x.W0 - x.f_star) / (x.η * (x.E : ℝ) * (x.T : ℝ)) +
    x.η * L_hat * G_hat ^ 2 * (∑ k : Fin x.K, x.p k ^ 2) / (x.Ξ : ℝ) +
    x.η ^ 2 * L_hat ^ 2 * G_hat ^ 2 * ((x.E : ℝ) - 1) *
      (1 / (x.Ξ : ℝ) + (x.E : ℝ) * heterogeneityTV x.p x.P)

/-- Exact `Asymptotics.IsBigOWith` version of `\label{cor:supp_common_fedavg}` over `⊤` with
purely numerical constant `48`. -/
theorem supp_common_fedavg_isBigOWith :
    IsBigOWith commonFedAvgRateConst ⊤ multiLayerCommonFedAvgGradSq
      multiLayerCommonFedAvgRateRHS := by
  refine IsBigOWith.of_bound <| Filter.Eventually.of_forall fun x ↦ ?_
  have := x.instP
  have hLHS : 0 ≤ multiLayerCommonFedAvgGradSq x := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
  obtain ⟨hLell, hHell, _, _, _, _, hMDq0, hMBq0, hMCq0, hMAq0, hLxq0⟩ :=
    env_nonneg_of_mlTraj (localSeq := fedAvgLocal x.p (multiLayerSeqLoss x.ell) x.η x.W0)
      x.hT x.hR x.hTraj
  have hLhat0 : 0 ≤ commonHatL x.N x.D (finMax x.hQ x.M_Delta_q) (finMax x.hQ x.M_B_q)
      (finMax x.hQ x.M_C_q) (finMax x.hQ x.M_A_q) x.L_ell x.H_ell (finMax x.hQ x.L_x_q)
      (finMax x.hQ (mlRho x.γ x.δ)) x.Q :=
    commonHatL_nonneg x.N x.D (finMax_nonneg x.hQ hMDq0) (finMax_nonneg x.hQ hMBq0)
      (finMax_nonneg x.hQ hMCq0) (finMax_nonneg x.hQ hMAq0) hLell hHell
      (finMax_nonneg x.hQ hLxq0) (finMax_nonneg x.hQ fun q ↦ mlRho_nonneg x.γ x.δ q)
      ((finMax_lt_iff x.hQ _).mpr fun q ↦ mlRho_lt_one (x.hγ q) (x.hδ q)) x.Q
  have hGhat0 : 0 ≤ commonHatG x.N x.D (finMax x.hQ x.M_Delta_q) (finMax x.hQ x.M_B_q)
      (finMax x.hQ x.M_C_q) (finMax x.hQ x.M_A_q) x.L_ell (finMax x.hQ x.L_x_q)
      (finMax x.hQ (mlRho x.γ x.δ)) x.Q :=
    commonHatG_nonneg x.N x.D (finMax_nonneg x.hQ hMDq0) (finMax_nonneg x.hQ hMBq0)
      (finMax_nonneg x.hQ hMCq0) (finMax_nonneg x.hQ hMAq0) hLell
      (finMax_nonneg x.hQ hLxq0) (finMax_nonneg x.hQ fun q ↦ mlRho_nonneg x.γ x.δ q)
      ((finMax_lt_iff x.hQ _).mpr fun q ↦ mlRho_lt_one (x.hγ q) (x.hδ q)) x.Q
  have hRHS0 : 0 ≤ multiLayerCommonFedAvgRateRHS x := by
    have hF0 := sub_nonneg.mpr (x.hf_low x.W0)
    have hE1 : 0 ≤ (x.E : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ x.E from Nat.one_le_cast.mpr x.hE]
    have hP20 : 0 ≤ ∑ k : Fin x.K, x.p k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hHTV : 0 ≤ heterogeneityTV x.p x.P :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (x.hp_nn k) (sq_nonneg _)
    have hη := x.hη; rw [multiLayerCommonFedAvgRateRHS]; positivity
  rw [Real.norm_of_nonneg hLHS, Real.norm_of_nonneg hRHS0]
  exact (supp_common_fedavg x.hQ x.hp_nn x.hp_sum x.hZ x.hT x.hE x.hΞ x.hη x.hR x.hγ x.hδ
    x.hf_low x.hTraj x.hη_step1 x.hη_step2).2

/-- Asymptotic `=O[⊤]` companion of `\label{cor:supp_common_fedavg}` with numerical constant. -/
theorem supp_common_fedavg_isBigO :
    multiLayerCommonFedAvgGradSq =O[⊤] multiLayerCommonFedAvgRateRHS :=
  supp_common_fedavg_isBigOWith.isBigO

/-- Common-envelope multi-layer FedProx convergence bound and layerwise contraction under
arbitrary reduced common upper bounds `(M_Δ, M_B, M_C, M_A, L_x, ρ)`. -/
theorem supp_common_fedprox_of_bounds {Q N D T E K Ξ : ℕ}
    {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin K, p k = 1)
    {P : Fin K → Measure (SeqPair D)} [∀ k, IsProbabilityMeasure (P k)]
    {Z : Set (SeqPair D)} (hZ : ∀ k, P k Zᶜ = 0)
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {L_client : Fin K → MultiLayerSSMWeights Q N D → ℝ}
    {W0 : MultiLayerSSMWeights Q N D} {f_star η μ L_ell H_ell M_Delta M_B M_C M_A L_x ρ : ℝ}
    {R_vec γ δ M_Delta_q M_B_q M_C_q M_A_q L_x_q : Fin Q → ℝ}
    (hT : 1 ≤ T) (hE : 1 ≤ E) (hΞ : 1 ≤ Ξ) (hη : 0 < η) (hμ : 0 < μ) (hημ : η * μ ≤ 1)
    (hR : ∀ q, 0 < R_vec q) (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q)
    (hf_low : ∀ W : MultiLayerSSMWeights Q N D, f_star ≤ federatedGlobalObj p L_client W)
    (hTraj : ∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T,
      let W_r := fedProxGlobal p (multiLayerSeqLoss ell) η μ W0 ω r.val
      (∀ e ≤ E, ∀ k : Fin K,
        fedProxLocal p (multiLayerSeqLoss ell) η μ W0 ω r e k ∈ multiLayerNeighborhood W_r R_vec) ∧
      multiLayerNeighborhood W_r R_vec ⊆ multiLayerStabilitySet Q N D γ δ Z ∧
      (∀ q : Fin Q, (wDelta (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_Delta_q q) ∧
      (∀ q : Fin Q, (wB (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_B_q q) ∧
      (∀ q : Fin Q, (wC (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_C_q q) ∧
      (∀ q : Fin Q, ‖vecA (W_r.ofLp q)‖ + R_vec q ≤ M_A_q q) ∧
      (∀ W ∈ multiLayerNeighborhood W_r R_vec, LayerTokenNormLe Z W L_x_q) ∧
      (∀ W ∈ multiLayerNeighborhood W_r R_vec, MultiLayerLossRegularity ell Z W L_ell H_ell) ∧
      (∀ k : Fin K, UnbiasedGradOn (multiLayerSeqLoss ell) (P k) (L_client k)
        (multiLayerNeighborhood W_r R_vec)))
    (hMD0 : 0 ≤ M_Delta)
    (hMD : ∀ q, multiLayerFedProxReducedEnv M_Delta_q R_vec
      (multiLayerFedProxRadius R_vec
        (multiLayerGradMomentConst N D M_Delta_q M_B_q M_C_q M_A_q L_ell L_x_q γ δ) μ η E) q ≤
      M_Delta)
    (hMB0 : 0 ≤ M_B)
    (hMB : ∀ q, multiLayerFedProxReducedEnv M_B_q R_vec
      (multiLayerFedProxRadius R_vec
        (multiLayerGradMomentConst N D M_Delta_q M_B_q M_C_q M_A_q L_ell L_x_q γ δ) μ η E) q ≤
      M_B)
    (hMC0 : 0 ≤ M_C)
    (hMC : ∀ q, multiLayerFedProxReducedEnv M_C_q R_vec
      (multiLayerFedProxRadius R_vec
        (multiLayerGradMomentConst N D M_Delta_q M_B_q M_C_q M_A_q L_ell L_x_q γ δ) μ η E) q ≤
      M_C)
    (hMA0 : 0 ≤ M_A)
    (hMA : ∀ q, multiLayerFedProxReducedEnv M_A_q R_vec
      (multiLayerFedProxRadius R_vec
        (multiLayerGradMomentConst N D M_Delta_q M_B_q M_C_q M_A_q L_ell L_x_q γ δ) μ η E) q ≤
      M_A)
    (hLx0 : 0 ≤ L_x) (hLx : ∀ q, L_x_q q ≤ L_x)
    (hρ0 : 0 ≤ ρ) (hρ : ∀ q, mlRho γ δ q ≤ ρ) (hρ1 : ρ < 1) :
    let G_R := multiLayerGradMomentConst N D M_Delta_q M_B_q M_C_q M_A_q L_ell L_x_q γ δ
    let R_mu_vec := multiLayerFedProxRadius R_vec G_R μ η E
    let G_hat := commonHatG N D M_Delta M_B M_C M_A L_ell L_x ρ Q
    let L_hat := commonHatL N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ Q
    η * (E : ℝ) * L_hat ≤ 1 / 2 →
    12 * η ^ 2 * (L_hat + μ) ^ 2 * (E : ℝ) * ((E : ℝ) - 1) ≤ 1 →
    (∀ r : Fin T, Integrable (fun ω ↦ ‖∇ (federatedGlobalObj p L_client)
      (fedProxGlobal p (multiLayerSeqLoss ell) η μ W0 ω r.val)‖ ^ 2) (trajectoryMeasure T E Ξ P)) ∧
    (1 / (T : ℝ)) * ∑ r : Fin T, ∫ ω, ‖∇ (federatedGlobalObj p L_client)
      (fedProxGlobal p (multiLayerSeqLoss ell) η μ W0 ω r.val)‖ ^ 2 ∂trajectoryMeasure T E Ξ P ≤
      commonFedProxRateConst *
        ((federatedGlobalObj p L_client W0 - f_star) / (η * (E : ℝ) * (T : ℝ)) +
          η * L_hat * G_hat ^ 2 * (∑ k : Fin K, p k ^ 2) / (Ξ : ℝ) +
          η ^ 2 * (L_hat + μ) ^ 2 * G_hat ^ 2 * ((E : ℝ) - 1) *
            (1 / (Ξ : ℝ) + (E : ℝ) * heterogeneityTV p P)) ∧
    (∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T,
      let W_r := fedProxGlobal p (multiLayerSeqLoss ell) η μ W0 ω r.val
      (∀ e ≤ E, ∀ k : Fin K, ∀ q : Fin Q,
        ‖(fedProxLocal p (multiLayerSeqLoss ell) η μ W0 ω r e k).ofLp q - W_r.ofLp q‖ ≤
          min (R_vec q) ((G_R / μ) * (1 - (1 - η * μ) ^ e)) ∧
        min (R_vec q) ((G_R / μ) * (1 - (1 - η * μ) ^ e)) ≤ R_mu_vec q) ∧
      (∀ e ≤ E, ∀ k : Fin K,
        fedProxLocal p (multiLayerSeqLoss ell) η μ W0 ω r e k ∈
          multiLayerNeighborhood W_r R_mu_vec) ∧
      fedProxGlobal p (multiLayerSeqLoss ell) η μ W0 ω (r.val + 1) ∈
        multiLayerNeighborhood W_r R_mu_vec ∧
      multiLayerNeighborhood W_r R_mu_vec ⊆ multiLayerNeighborhood W_r R_vec ∧
      multiLayerNeighborhood W_r R_vec ⊆ multiLayerStabilitySet Q N D γ δ Z) := by
  intro G_R R_mu_vec G_hat L_hat hη_step1 hη_step2
  obtain ⟨hLell, hHell, hR_MD, hR_MB, hR_MC, hR_MA, _, _, _, _, hLxq0⟩ :=
    env_nonneg_of_mlTraj (localSeq := fedProxLocal p (multiLayerSeqLoss ell) η μ W0) hT hR hTraj
  have hGR0 : 0 ≤ G_R := multiLayerGradMomentConst_nonneg N D hLell
  have hRmu0 : ∀ q, 0 ≤ R_mu_vec q := fun q ↦
    multiLayerFedProxRadius_nonneg (hR q).le hGR0 hμ hη.le hημ E
  have hMDμ0 : ∀ q, 0 ≤ multiLayerFedProxReducedEnv M_Delta_q R_vec R_mu_vec q :=
    fun q ↦ multiLayerFedProxReducedEnv_nonneg (hR_MD q) (hRmu0 q)
  have hMBμ0 : ∀ q, 0 ≤ multiLayerFedProxReducedEnv M_B_q R_vec R_mu_vec q :=
    fun q ↦ multiLayerFedProxReducedEnv_nonneg (hR_MB q) (hRmu0 q)
  have hMCμ0 : ∀ q, 0 ≤ multiLayerFedProxReducedEnv M_C_q R_vec R_mu_vec q :=
    fun q ↦ multiLayerFedProxReducedEnv_nonneg (hR_MC q) (hRmu0 q)
  have hMAμ0 : ∀ q, 0 ≤ multiLayerFedProxReducedEnv M_A_q R_vec R_mu_vec q :=
    fun q ↦ multiLayerFedProxReducedEnv_nonneg (hR_MA q) (hRmu0 q)
  obtain ⟨hG_le, hL_le⟩ := multiLayer_consts_le_commonHat hLell hHell hMDμ0 hMD hMBμ0 hMB
    hMCμ0 hMC hMAμ0 hMA hLxq0 hLx hγ hδ hρ hMD0 hMB0 hMC0 hMA0 hLx0 hρ0 hρ1
  set M_Delta_mu := multiLayerFedProxReducedEnv M_Delta_q R_vec R_mu_vec
  set M_B_mu := multiLayerFedProxReducedEnv M_B_q R_vec R_mu_vec
  set M_C_mu := multiLayerFedProxReducedEnv M_C_q R_vec R_mu_vec
  set M_A_mu := multiLayerFedProxReducedEnv M_A_q R_vec R_mu_vec
  set L_ssm_mu := multiLayerSmoothConst N D M_Delta_mu M_B_mu M_C_mu M_A_mu L_ell H_ell L_x_q γ δ
  set L_prox_mu :=
    multiLayerProxSmoothConst N D M_Delta_mu M_B_mu M_C_mu M_A_mu L_ell H_ell L_x_q γ δ μ
  set G_ssm_mu := multiLayerGradMomentConst N D M_Delta_mu M_B_mu M_C_mu M_A_mu L_ell L_x_q γ δ
  have hL_nn : 0 ≤ L_ssm_mu :=
    multiLayerSmoothConst_nonneg N D hMDμ0 hMBμ0 hMCμ0 hMAμ0 hLell hHell hLxq0 hγ hδ
  have hLp_nn : 0 ≤ L_prox_mu :=
    multiLayerProxSmoothConst_nonneg N D hMDμ0 hMBμ0 hMCμ0 hMAμ0 hLell hHell hLxq0 hγ hδ hμ.le
  have hLp_le : L_prox_mu ≤ L_hat + μ := by
    rw [show L_prox_mu = L_ssm_mu + μ from rfl]; exact add_le_add hL_le le_rfl
  have hG_nn : 0 ≤ G_ssm_mu := multiLayerGradMomentConst_nonneg N D hLell
  have hLhat0 : 0 ≤ L_hat :=
    commonHatL_nonneg N D hMD0 hMB0 hMC0 hMA0 hLell hHell hLx0 hρ0 hρ1 Q
  have hGhat0 : 0 ≤ G_hat := commonHatG_nonneg N D hMD0 hMB0 hMC0 hMA0 hLell hLx0 hρ0 hρ1 Q
  have hE1 : 0 ≤ (E : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ E from Nat.one_le_cast.mpr hE]
  have hstep1 : η * (E : ℝ) * L_ssm_mu ≤ 1 / 2 :=
    (by gcongr : _ ≤ η * (E : ℝ) * L_hat).trans hη_step1
  have hstep2 : 12 * η ^ 2 * L_prox_mu ^ 2 * (E : ℝ) * ((E : ℝ) - 1) ≤ 1 :=
    (by gcongr : _ ≤ 12 * η ^ 2 * (L_hat + μ) ^ 2 * (E : ℝ) * ((E : ℝ) - 1)).trans hη_step2
  have hconv := multilayer_fedprox_ssm_convergence hp_nn hp_sum hZ hT hE hΞ hη hμ hημ hR hγ hδ
    hf_low hTraj hstep1 hstep2
  have hF0 : 0 ≤ federatedGlobalObj p L_client W0 - f_star := sub_nonneg.mpr (hf_low W0)
  have hP20 : 0 ≤ ∑ k : Fin K, p k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hHTV : 0 ≤ heterogeneityTV p P :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp_nn k) (sq_nonneg _)
  have ha : 3 * (federatedGlobalObj p L_client W0 - f_star) / (η * (E : ℝ) * (T : ℝ)) ≤
      3 * ((federatedGlobalObj p L_client W0 - f_star) / (η * (E : ℝ) * (T : ℝ))) := by ring_nf; rfl
  have hb : 3 * η * L_ssm_mu * G_ssm_mu ^ 2 / (Ξ : ℝ) * (∑ k : Fin K, p k ^ 2) ≤
      3 * (η * L_hat * G_hat ^ 2 * (∑ k : Fin K, p k ^ 2) / (Ξ : ℝ)) := by
    refine (by gcongr : _ ≤ 3 * η * L_hat * G_hat ^ 2 / (Ξ : ℝ) * _).trans_eq ?_; ring
  have hc : 3 * η ^ 2 * L_prox_mu ^ 2 * ((E : ℝ) - 1) * G_ssm_mu ^ 2 / (Ξ : ℝ) ≤
      3 * (η ^ 2 * (L_hat + μ) ^ 2 * G_hat ^ 2 * ((E : ℝ) - 1) * (1 / (Ξ : ℝ))) := by
    refine (by gcongr : _ ≤ 3 * η ^ 2 * (L_hat + μ) ^ 2 * ((E : ℝ) - 1) * G_hat ^ 2 /
      (Ξ : ℝ)).trans_eq ?_; ring
  have hd : 24 * η ^ 2 * L_prox_mu ^ 2 * (E : ℝ) * ((E : ℝ) - 1) * G_ssm_mu ^ 2 *
        heterogeneityTV p P ≤
      24 * (η ^ 2 * (L_hat + μ) ^ 2 * G_hat ^ 2 * ((E : ℝ) - 1) *
        ((E : ℝ) * heterogeneityTV p P)) := by
    refine (by gcongr : _ ≤ 24 * η ^ 2 * (L_hat + μ) ^ 2 * (E : ℝ) * ((E : ℝ) - 1) * G_hat ^ 2 *
      heterogeneityTV p P).trans_eq ?_; ring
  refine ⟨hconv.1, hconv.2.1.trans ((rate_sum_comb (by positivity) (by positivity) (by positivity)
    (by positivity) (by norm_num) (by norm_num) (by norm_num) le_rfl ha hb hc hd).trans_eq ?_),
    hconv.2.2⟩
  rw [commonFedProxRateConst_def]; ring

/-- Multi-layer FedProx convergence and layerwise contraction under `finMax` reduced common layer
envelopes for `1 ≤ Q` (`\label{cor:supp_common_fedprox}`, `appendix.tex:2806–2831`). -/
theorem supp_common_fedprox {Q N D T E K Ξ : ℕ} (hQ : 1 ≤ Q)
    {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin K, p k = 1)
    {P : Fin K → Measure (SeqPair D)} [∀ k, IsProbabilityMeasure (P k)]
    {Z : Set (SeqPair D)} (hZ : ∀ k, P k Zᶜ = 0)
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {L_client : Fin K → MultiLayerSSMWeights Q N D → ℝ}
    {W0 : MultiLayerSSMWeights Q N D} {f_star η μ L_ell H_ell : ℝ}
    {R_vec γ δ M_Delta_q M_B_q M_C_q M_A_q L_x_q : Fin Q → ℝ}
    (hT : 1 ≤ T) (hE : 1 ≤ E) (hΞ : 1 ≤ Ξ) (hη : 0 < η) (hμ : 0 < μ) (hημ : η * μ ≤ 1)
    (hR : ∀ q, 0 < R_vec q) (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q)
    (hf_low : ∀ W : MultiLayerSSMWeights Q N D, f_star ≤ federatedGlobalObj p L_client W)
    (hTraj : ∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T,
      let W_r := fedProxGlobal p (multiLayerSeqLoss ell) η μ W0 ω r.val
      (∀ e ≤ E, ∀ k : Fin K,
        fedProxLocal p (multiLayerSeqLoss ell) η μ W0 ω r e k ∈ multiLayerNeighborhood W_r R_vec) ∧
      multiLayerNeighborhood W_r R_vec ⊆ multiLayerStabilitySet Q N D γ δ Z ∧
      (∀ q : Fin Q, (wDelta (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_Delta_q q) ∧
      (∀ q : Fin Q, (wB (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_B_q q) ∧
      (∀ q : Fin Q, (wC (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_C_q q) ∧
      (∀ q : Fin Q, ‖vecA (W_r.ofLp q)‖ + R_vec q ≤ M_A_q q) ∧
      (∀ W ∈ multiLayerNeighborhood W_r R_vec, LayerTokenNormLe Z W L_x_q) ∧
      (∀ W ∈ multiLayerNeighborhood W_r R_vec, MultiLayerLossRegularity ell Z W L_ell H_ell) ∧
      (∀ k : Fin K, UnbiasedGradOn (multiLayerSeqLoss ell) (P k) (L_client k)
        (multiLayerNeighborhood W_r R_vec))) :
    let G_R := multiLayerGradMomentConst N D M_Delta_q M_B_q M_C_q M_A_q L_ell L_x_q γ δ
    let R_mu_vec := multiLayerFedProxRadius R_vec G_R μ η E
    let M_Delta := finMax hQ (multiLayerFedProxReducedEnv M_Delta_q R_vec R_mu_vec)
    let M_B := finMax hQ (multiLayerFedProxReducedEnv M_B_q R_vec R_mu_vec)
    let M_C := finMax hQ (multiLayerFedProxReducedEnv M_C_q R_vec R_mu_vec)
    let M_A := finMax hQ (multiLayerFedProxReducedEnv M_A_q R_vec R_mu_vec)
    let L_x := finMax hQ L_x_q; let ρ := finMax hQ (mlRho γ δ)
    let G_hat := commonHatG N D M_Delta M_B M_C M_A L_ell L_x ρ Q
    let L_hat := commonHatL N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ Q
    η * (E : ℝ) * L_hat ≤ 1 / 2 →
    12 * η ^ 2 * (L_hat + μ) ^ 2 * (E : ℝ) * ((E : ℝ) - 1) ≤ 1 →
    (∀ r : Fin T, Integrable (fun ω ↦ ‖∇ (federatedGlobalObj p L_client)
      (fedProxGlobal p (multiLayerSeqLoss ell) η μ W0 ω r.val)‖ ^ 2) (trajectoryMeasure T E Ξ P)) ∧
    (1 / (T : ℝ)) * ∑ r : Fin T, ∫ ω, ‖∇ (federatedGlobalObj p L_client)
      (fedProxGlobal p (multiLayerSeqLoss ell) η μ W0 ω r.val)‖ ^ 2 ∂trajectoryMeasure T E Ξ P ≤
      commonFedProxRateConst *
        ((federatedGlobalObj p L_client W0 - f_star) / (η * (E : ℝ) * (T : ℝ)) +
          η * L_hat * G_hat ^ 2 * (∑ k : Fin K, p k ^ 2) / (Ξ : ℝ) +
          η ^ 2 * (L_hat + μ) ^ 2 * G_hat ^ 2 * ((E : ℝ) - 1) *
            (1 / (Ξ : ℝ) + (E : ℝ) * heterogeneityTV p P)) ∧
    (∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T,
      let W_r := fedProxGlobal p (multiLayerSeqLoss ell) η μ W0 ω r.val
      (∀ e ≤ E, ∀ k : Fin K, ∀ q : Fin Q,
        ‖(fedProxLocal p (multiLayerSeqLoss ell) η μ W0 ω r e k).ofLp q - W_r.ofLp q‖ ≤
          min (R_vec q) ((G_R / μ) * (1 - (1 - η * μ) ^ e)) ∧
        min (R_vec q) ((G_R / μ) * (1 - (1 - η * μ) ^ e)) ≤ R_mu_vec q) ∧
      (∀ e ≤ E, ∀ k : Fin K,
        fedProxLocal p (multiLayerSeqLoss ell) η μ W0 ω r e k ∈
          multiLayerNeighborhood W_r R_mu_vec) ∧
      fedProxGlobal p (multiLayerSeqLoss ell) η μ W0 ω (r.val + 1) ∈
        multiLayerNeighborhood W_r R_mu_vec ∧
      multiLayerNeighborhood W_r R_mu_vec ⊆ multiLayerNeighborhood W_r R_vec ∧
      multiLayerNeighborhood W_r R_vec ⊆ multiLayerStabilitySet Q N D γ δ Z) := by
  intro G_R R_mu_vec M_Delta M_B M_C M_A L_x ρ G_hat L_hat hstep1 hstep2
  obtain ⟨hLell, _, hR_MD, hR_MB, hR_MC, hR_MA, _, _, _, _, hLxq0⟩ :=
    env_nonneg_of_mlTraj (localSeq := fedProxLocal p (multiLayerSeqLoss ell) η μ W0) hT hR hTraj
  have hGR0 : 0 ≤ G_R := multiLayerGradMomentConst_nonneg N D hLell
  have hRmu0 : ∀ q, 0 ≤ R_mu_vec q := fun q ↦
    multiLayerFedProxRadius_nonneg (hR q).le hGR0 hμ hη.le hημ E
  exact supp_common_fedprox_of_bounds hp_nn hp_sum hZ hT hE hΞ hη hμ hημ hR hγ hδ hf_low hTraj
    (finMax_nonneg hQ fun q ↦ multiLayerFedProxReducedEnv_nonneg (hR_MD q) (hRmu0 q))
    (fun q ↦ le_finMax hQ _ q)
    (finMax_nonneg hQ fun q ↦ multiLayerFedProxReducedEnv_nonneg (hR_MB q) (hRmu0 q))
    (fun q ↦ le_finMax hQ _ q)
    (finMax_nonneg hQ fun q ↦ multiLayerFedProxReducedEnv_nonneg (hR_MC q) (hRmu0 q))
    (fun q ↦ le_finMax hQ _ q)
    (finMax_nonneg hQ fun q ↦ multiLayerFedProxReducedEnv_nonneg (hR_MA q) (hRmu0 q))
    (fun q ↦ le_finMax hQ _ q)
    (finMax_nonneg hQ hLxq0) (fun q ↦ le_finMax hQ L_x_q q)
    (finMax_nonneg hQ fun q ↦ mlRho_nonneg γ δ q) (fun q ↦ le_finMax hQ (mlRho γ δ) q)
    ((finMax_lt_iff hQ _).mpr fun q ↦ mlRho_lt_one (hγ q) (hδ q)) hstep1 hstep2

/-- Bundled valid multi-layer reduced-common-envelope FedProx instance with all parameters
(including `μ > 0`) free. -/
@[ext]
structure MultiLayerCommonFedProxInstance where
  /-- Model depth `Q`. -/ (Q : ℕ)
  /-- State dimension `N`. -/ (N : ℕ)
  /-- Feature dimension `D`. -/ (D : ℕ)
  /-- Number of communication rounds `T`. -/ (T : ℕ)
  /-- Number of local SGD steps per round `E`. -/ (E : ℕ)
  /-- Number of participating clients `K`. -/ (K : ℕ)
  /-- Local mini-batch size `Ξ`. -/ (Ξ : ℕ)
  /-- Positive depth `1 ≤ Q`. -/ (hQ : 1 ≤ Q)
  /-- Aggregation weights summing to `1`. -/ (p : Fin K → ℝ)
  /-- Nonnegativity of client weights. -/ (hp_nn : ∀ k, 0 ≤ p k)
  /-- Normalization of client weights. -/ (hp_sum : ∑ k : Fin K, p k = 1)
  /-- Client sequence distributions. -/ (P : Fin K → Measure (SeqPair D))
  /-- Probability-measure instance per client. -/ (instP : ∀ k, IsProbabilityMeasure (P k))
  /-- Admissible sequence support set. -/ (Z : Set (SeqPair D))
  /-- Each client distribution is supported on `Z`. -/ (hZ : ∀ k, P k Zᶜ = 0)
  /-- Per-token loss function `ℓ_t`. -/
  (ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
  /-- Client local objective functions. -/ (L_client : Fin K → MultiLayerSSMWeights Q N D → ℝ)
  /-- Initial multi-layer server weights. -/ (W0 : MultiLayerSSMWeights Q N D)
  /-- Uniform lower bound `f^*` on global objective. -/ (f_star : ℝ)
  /-- Local learning rate `η`. -/ (η : ℝ)
  /-- Proximal weight `μ`. -/ (μ : ℝ)
  /-- Token-loss gradient Lipschitz constant `L_ℓ`. -/ (L_ell : ℝ)
  /-- Token-loss Hessian Lipschitz constant `H_ℓ`. -/ (H_ell : ℝ)
  /-- Layerwise neighborhood radii `R_q`. -/ (R_vec : Fin Q → ℝ)
  /-- Layerwise decay margins `γ_q`. -/ (γ : Fin Q → ℝ)
  /-- Layerwise Softplus margins `δ_q`. -/ (δ : Fin Q → ℝ)
  /-- Layerwise operator-norm envelopes on `W_Δ`. -/ (M_Delta_q : Fin Q → ℝ)
  /-- Layerwise operator-norm envelopes on `W_B`. -/ (M_B_q : Fin Q → ℝ)
  /-- Layerwise operator-norm envelopes on `W_C`. -/ (M_C_q : Fin Q → ℝ)
  /-- Layerwise norm envelopes on `A`. -/ (M_A_q : Fin Q → ℝ)
  /-- Layerwise input-norm bounds `L_{x,q}`. -/ (L_x_q : Fin Q → ℝ)
  /-- At least one communication round. -/ (hT : 1 ≤ T)
  /-- At least one local step per round. -/ (hE : 1 ≤ E)
  /-- Positive mini-batch size. -/ (hΞ : 1 ≤ Ξ)
  /-- Positive learning rate. -/ (hη : 0 < η)
  /-- Positive proximal weight. -/ (hμ : 0 < μ)
  /-- Step-size product bound `η μ ≤ 1`. -/ (hημ : η * μ ≤ 1)
  /-- Positivity of layerwise radii. -/ (hR : ∀ q, 0 < R_vec q)
  /-- Positivity of layerwise `γ_q`. -/ (hγ : ∀ q, 0 < γ q)
  /-- Positivity of layerwise `δ_q`. -/ (hδ : ∀ q, 0 < δ q)
  /-- Global objective bounded below by `f_star`. -/
  (hf_low : ∀ W : MultiLayerSSMWeights Q N D, f_star ≤ federatedGlobalObj p L_client W)
  /-- Trajectory stability, envelope, input, regularity, and unbiasedness event. -/
  (hTraj : ∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T,
    let W_r := fedProxGlobal p (multiLayerSeqLoss ell) η μ W0 ω r.val
    (∀ e ≤ E, ∀ k : Fin K,
      fedProxLocal p (multiLayerSeqLoss ell) η μ W0 ω r e k ∈ multiLayerNeighborhood W_r R_vec) ∧
    multiLayerNeighborhood W_r R_vec ⊆ multiLayerStabilitySet Q N D γ δ Z ∧
    (∀ q : Fin Q, (wDelta (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_Delta_q q) ∧
    (∀ q : Fin Q, (wB (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_B_q q) ∧
    (∀ q : Fin Q, (wC (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_C_q q) ∧
    (∀ q : Fin Q, ‖vecA (W_r.ofLp q)‖ + R_vec q ≤ M_A_q q) ∧
    (∀ W ∈ multiLayerNeighborhood W_r R_vec, LayerTokenNormLe Z W L_x_q) ∧
    (∀ W ∈ multiLayerNeighborhood W_r R_vec, MultiLayerLossRegularity ell Z W L_ell H_ell) ∧
    (∀ k : Fin K, UnbiasedGradOn (multiLayerSeqLoss ell) (P k) (L_client k)
      (multiLayerNeighborhood W_r R_vec)))
  /-- First step-size condition `η E L̂_{Q,μ} ≤ 1 / 2`. -/
  (hη_step1 : η * (E : ℝ) * commonHatL N D
    (finMax hQ (multiLayerFedProxReducedEnv M_Delta_q R_vec (multiLayerFedProxRadius R_vec
      (multiLayerGradMomentConst N D M_Delta_q M_B_q M_C_q M_A_q L_ell L_x_q γ δ) μ η E)))
    (finMax hQ (multiLayerFedProxReducedEnv M_B_q R_vec (multiLayerFedProxRadius R_vec
      (multiLayerGradMomentConst N D M_Delta_q M_B_q M_C_q M_A_q L_ell L_x_q γ δ) μ η E)))
    (finMax hQ (multiLayerFedProxReducedEnv M_C_q R_vec (multiLayerFedProxRadius R_vec
      (multiLayerGradMomentConst N D M_Delta_q M_B_q M_C_q M_A_q L_ell L_x_q γ δ) μ η E)))
    (finMax hQ (multiLayerFedProxReducedEnv M_A_q R_vec (multiLayerFedProxRadius R_vec
      (multiLayerGradMomentConst N D M_Delta_q M_B_q M_C_q M_A_q L_ell L_x_q γ δ) μ η E)))
    L_ell H_ell (finMax hQ L_x_q) (finMax hQ (mlRho γ δ)) Q ≤ 1 / 2)
  /-- Second step-size condition `12 η² (L̂_{Q,μ} + μ)² E (E - 1) ≤ 1`. -/
  (hη_step2 : 12 * η ^ 2 * (commonHatL N D
    (finMax hQ (multiLayerFedProxReducedEnv M_Delta_q R_vec (multiLayerFedProxRadius R_vec
      (multiLayerGradMomentConst N D M_Delta_q M_B_q M_C_q M_A_q L_ell L_x_q γ δ) μ η E)))
    (finMax hQ (multiLayerFedProxReducedEnv M_B_q R_vec (multiLayerFedProxRadius R_vec
      (multiLayerGradMomentConst N D M_Delta_q M_B_q M_C_q M_A_q L_ell L_x_q γ δ) μ η E)))
    (finMax hQ (multiLayerFedProxReducedEnv M_C_q R_vec (multiLayerFedProxRadius R_vec
      (multiLayerGradMomentConst N D M_Delta_q M_B_q M_C_q M_A_q L_ell L_x_q γ δ) μ η E)))
    (finMax hQ (multiLayerFedProxReducedEnv M_A_q R_vec (multiLayerFedProxRadius R_vec
      (multiLayerGradMomentConst N D M_Delta_q M_B_q M_C_q M_A_q L_ell L_x_q γ δ) μ η E)))
    L_ell H_ell (finMax hQ L_x_q) (finMax hQ (mlRho γ δ)) Q + μ) ^ 2 *
    (E : ℝ) * ((E : ℝ) - 1) ≤ 1)

/-- Mean expected squared gradient norm along a valid multi-layer FedProx trajectory. -/
def multiLayerCommonFedProxGradSq (x : MultiLayerCommonFedProxInstance) : ℝ :=
  (1 / (x.T : ℝ)) * ∑ r : Fin x.T, ∫ ω, ‖∇ (federatedGlobalObj x.p x.L_client)
    (fedProxGlobal x.p (multiLayerSeqLoss x.ell) x.η x.μ x.W0 ω r.val)‖ ^ 2
    ∂trajectoryMeasure x.T x.E x.Ξ x.P

/-- Reduced common-envelope rate RHS of `\label{cor:supp_common_fedprox}`. -/
def multiLayerCommonFedProxRateRHS (x : MultiLayerCommonFedProxInstance) : ℝ :=
  let G_R := multiLayerGradMomentConst x.N x.D x.M_Delta_q x.M_B_q x.M_C_q x.M_A_q x.L_ell
    x.L_x_q x.γ x.δ
  let R_mu := multiLayerFedProxRadius x.R_vec G_R x.μ x.η x.E
  let M_Delta := finMax x.hQ (multiLayerFedProxReducedEnv x.M_Delta_q x.R_vec R_mu)
  let M_B := finMax x.hQ (multiLayerFedProxReducedEnv x.M_B_q x.R_vec R_mu)
  let M_C := finMax x.hQ (multiLayerFedProxReducedEnv x.M_C_q x.R_vec R_mu)
  let M_A := finMax x.hQ (multiLayerFedProxReducedEnv x.M_A_q x.R_vec R_mu)
  let L_x := finMax x.hQ x.L_x_q; let ρ := finMax x.hQ (mlRho x.γ x.δ)
  let G_hat := commonHatG x.N x.D M_Delta M_B M_C M_A x.L_ell L_x ρ x.Q
  let L_hat := commonHatL x.N x.D M_Delta M_B M_C M_A x.L_ell x.H_ell L_x ρ x.Q
  (federatedGlobalObj x.p x.L_client x.W0 - x.f_star) / (x.η * (x.E : ℝ) * (x.T : ℝ)) +
    x.η * L_hat * G_hat ^ 2 * (∑ k : Fin x.K, x.p k ^ 2) / (x.Ξ : ℝ) +
    x.η ^ 2 * (L_hat + x.μ) ^ 2 * G_hat ^ 2 * ((x.E : ℝ) - 1) *
      (1 / (x.Ξ : ℝ) + (x.E : ℝ) * heterogeneityTV x.p x.P)

/-- Exact `Asymptotics.IsBigOWith` version of `\label{cor:supp_common_fedprox}` over `⊤` with
purely numerical constant `24`, independent of `μ` and depth `Q`. -/
theorem supp_common_fedprox_isBigOWith :
    IsBigOWith commonFedProxRateConst ⊤ multiLayerCommonFedProxGradSq
      multiLayerCommonFedProxRateRHS := by
  refine IsBigOWith.of_bound <| Filter.Eventually.of_forall fun x ↦ ?_
  have := x.instP
  have hLHS : 0 ≤ multiLayerCommonFedProxGradSq x := mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ MeasureTheory.integral_nonneg fun _ ↦ sq_nonneg _)
  obtain ⟨hLell, hHell, hR_MD, hR_MB, hR_MC, hR_MA, _, _, _, _, hLxq0⟩ :=
    env_nonneg_of_mlTraj (localSeq := fedProxLocal x.p (multiLayerSeqLoss x.ell) x.η x.μ x.W0)
      x.hT x.hR x.hTraj
  set G_R := multiLayerGradMomentConst x.N x.D x.M_Delta_q x.M_B_q x.M_C_q x.M_A_q x.L_ell
    x.L_x_q x.γ x.δ
  set R_mu := multiLayerFedProxRadius x.R_vec G_R x.μ x.η x.E
  have hGR0 : 0 ≤ G_R := multiLayerGradMomentConst_nonneg x.N x.D hLell
  have hRmu0 : ∀ q, 0 ≤ R_mu q := fun q ↦
    multiLayerFedProxRadius_nonneg (x.hR q).le hGR0 x.hμ x.hη.le x.hημ x.E
  have hMD0 := finMax_nonneg x.hQ fun q ↦ multiLayerFedProxReducedEnv_nonneg (hR_MD q) (hRmu0 q)
  have hMB0 := finMax_nonneg x.hQ fun q ↦ multiLayerFedProxReducedEnv_nonneg (hR_MB q) (hRmu0 q)
  have hMC0 := finMax_nonneg x.hQ fun q ↦ multiLayerFedProxReducedEnv_nonneg (hR_MC q) (hRmu0 q)
  have hMA0 := finMax_nonneg x.hQ fun q ↦ multiLayerFedProxReducedEnv_nonneg (hR_MA q) (hRmu0 q)
  have hLx0 := finMax_nonneg x.hQ hLxq0
  have hρ0 := finMax_nonneg x.hQ fun q ↦ mlRho_nonneg x.γ x.δ q
  have hρ1 := (finMax_lt_iff x.hQ _).mpr fun q ↦ mlRho_lt_one (x.hγ q) (x.hδ q)
  have hLhat0 := commonHatL_nonneg x.N x.D hMD0 hMB0 hMC0 hMA0 hLell hHell hLx0 hρ0 hρ1 x.Q
  have hGhat0 := commonHatG_nonneg x.N x.D hMD0 hMB0 hMC0 hMA0 hLell hLx0 hρ0 hρ1 x.Q
  have hRHS0 : 0 ≤ multiLayerCommonFedProxRateRHS x := by
    have hF0 := sub_nonneg.mpr (x.hf_low x.W0)
    have hE1 : 0 ≤ (x.E : ℝ) - 1 := by linarith [show (1 : ℝ) ≤ x.E from Nat.one_le_cast.mpr x.hE]
    have hP20 : 0 ≤ ∑ k : Fin x.K, x.p k ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hHTV : 0 ≤ heterogeneityTV x.p x.P :=
      Finset.sum_nonneg fun k _ ↦ mul_nonneg (x.hp_nn k) (sq_nonneg _)
    have hη := x.hη; have hμ := x.hμ; rw [multiLayerCommonFedProxRateRHS]; positivity
  rw [Real.norm_of_nonneg hLHS, Real.norm_of_nonneg hRHS0]
  exact (supp_common_fedprox x.hQ x.hp_nn x.hp_sum x.hZ x.hT x.hE x.hΞ x.hη x.hμ x.hημ x.hR
    x.hγ x.hδ x.hf_low x.hTraj x.hη_step1 x.hη_step2).2.1

/-- Asymptotic `=O[⊤]` companion of `\label{cor:supp_common_fedprox}` with numerical constant
independent of `μ`. -/
theorem supp_common_fedprox_isBigO :
    multiLayerCommonFedProxGradSq =O[⊤] multiLayerCommonFedProxRateRHS :=
  supp_common_fedprox_isBigOWith.isBigO

end CommonConvergence

end Papers.arxiv_2610_02659
