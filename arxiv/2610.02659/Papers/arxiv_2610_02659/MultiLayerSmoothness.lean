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
public import Papers.arxiv_2610_02659.MultiLayerEnvelopes
public import Papers.arxiv_2610_02659.MultiLayerSecondOrder
public import Papers.arxiv_2610_02659.StochasticOptimization

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Calculus.Gradient

/-!
# Multi-Layer Selective SSM Local Smoothness, Variance, and Heterogeneity Bounds

Local gradient smoothness, second-moment bounds, mini-batch variance bounds, and TV client
heterogeneity bounds for depth-`Q` selective SSMs (`arXiv:2610.02659v2`,
`appendix.tex` lines 1828–2280), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_02659.multilayer_local_smoothness`,
  `Papers.arxiv_2610_02659.federatedGlobalObj_multilayer_smoothness`: local
  `L_{SSM,R_Q}^{(Q)}`-smoothness of client and global objectives on `multiLayerNeighborhood`.
- `Papers.arxiv_2610_02659.multilayer_seq_grad_le_gradMomentConst`,
  `Papers.arxiv_2610_02659.multilayer_ssm_fedavg_g_constant`: sequence-level gradient and
  second-moment bounds.
- `Papers.arxiv_2610_02659.multilayer_ssm_variance_bound`: mini-batch stochastic gradient
  variance bound `(σ_{SSM,R_Q,Ξ}^{(Q)})² ≤ (G_{SSM,R_Q}^{(Q)})² / Ξ`.
- `Papers.arxiv_2610_02659.multilayer_ssm_gamma_tv_bound`: client gradient disagreement bound
  `(Γ_{SSM,R_Q}^{(Q)})² ≤ 4 (G_{SSM,R_Q}^{(Q)})² 𝓗_TV`.

## Source correspondence

Formalizes `arXiv:2610.02659v2`, `appendix.tex` lines 1828–2280:
- `\label{lem:multilayer_local_smoothness}`, `\label{lem:multilayer_ssm_gamma_tv_bound}`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2610_02659
open Filter MeasureTheory Metric Set
open scoped ENNReal Gradient Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

/-! ### Multi-Layer Client Smoothness, Second Moment, Variance, and TV Heterogeneity -/

section LocalSmoothnessAndMoments
variable {Q N D K Ξ : ℕ} {p : Fin K → ℝ} {M_Delta M_B M_C M_A L_x γ δ R_vec : Fin Q → ℝ}
  {L_ell H_ell : ℝ} {Z : Set (SeqPair D)} {P_k : Measure (SeqPair D)} [IsProbabilityMeasure P_k]
  {P : Fin K → Measure (SeqPair D)} [∀ k, IsProbabilityMeasure (P k)]
  {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
  {L_k : MultiLayerSSMWeights Q N D → ℝ} {L_client : Fin K → MultiLayerSSMWeights Q N D → ℝ}
  {W_ref : MultiLayerSSMWeights Q N D}
private theorem sup_mlNbhd_bounds (f : MultiLayerSSMWeights Q N D → ℝ) (B : ℝ)
    (hR : ∀ q, 0 ≤ R_vec q) (hf : ∀ W ∈ multiLayerNeighborhood W_ref R_vec, f W ≤ B) :
    (∀ W ∈ multiLayerNeighborhood W_ref R_vec, f W ≤ sSup (f '' multiLayerNeighborhood W_ref R_vec))
      ∧ sSup (f '' multiLayerNeighborhood W_ref R_vec) ≤ B :=
  have hbdd : BddAbove (f '' multiLayerNeighborhood W_ref R_vec) :=
    ⟨B, fun _ ⟨W, hW, h⟩ ↦ h ▸ hf W hW⟩
  ⟨fun W hW ↦ le_csSup hbdd ⟨W, hW, rfl⟩,
    csSup_le ⟨f W_ref, W_ref, mem_multiLayerNeighborhood_iff.mpr fun q ↦ by simp [hR q], rfl⟩
      fun _ ⟨W, hW, h⟩ ↦ h ▸ hf W hW⟩

section GeneralEnvelopes
variable (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q)
  (hNbhd : multiLayerNeighborhood W_ref R_vec ⊆ multiLayerStabilitySet Q N D γ δ Z)
  (hLoss : ∀ W ∈ multiLayerNeighborhood W_ref R_vec, MultiLayerLossRegularity ell Z W L_ell H_ell)
  (hIn : ∀ W ∈ multiLayerNeighborhood W_ref R_vec, LayerTokenNormLe Z W L_x)
  (hMD : ∀ W ∈ multiLayerNeighborhood W_ref R_vec, ∀ q, (wDelta (W.ofLp q)).l2OpNorm ≤ M_Delta q)
  (hMB : ∀ W ∈ multiLayerNeighborhood W_ref R_vec, ∀ q, (wB (W.ofLp q)).l2OpNorm ≤ M_B q)
  (hMC : ∀ W ∈ multiLayerNeighborhood W_ref R_vec, ∀ q, (wC (W.ofLp q)).l2OpNorm ≤ M_C q)
  (hMA : ∀ W ∈ multiLayerNeighborhood W_ref R_vec, ∀ q, ‖vecA (W.ofLp q)‖ ≤ M_A q)
include hγ hδ hNbhd hLoss hIn hMD hMB hMC hMA

/-- Sequence-level gradient Lipschitz bound on `multiLayerNeighborhood W_ref R_vec`. -/
theorem multiLayerSeqLoss_grad_lipschitz {ξ : SeqPair D} (hξ : ξ ∈ Z)
    {W V : MultiLayerSSMWeights Q N D} (hW : W ∈ multiLayerNeighborhood W_ref R_vec)
    (hV : V ∈ multiLayerNeighborhood W_ref R_vec) :
    ‖∇ (fun U ↦ multiLayerSeqLoss ell U ξ) W - ∇ (fun U ↦ multiLayerSeqLoss ell U ξ) V‖ ≤
      multiLayerSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x γ δ * ‖W - V‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun Z' hZ' ↦ ((contDiff_multiLayerSeqLoss ((hLoss Z' hZ').2.2.1 ξ hξ)).gradient_right
      (m := 1) (by decide)).differentiable one_ne_zero Z')
    (fun Z' hZ' ↦ norm_fderiv_grad_multiLayerSeqLoss_le hγ hδ (hNbhd hZ') (hLoss Z' hZ')
      (hIn Z' hZ') (hMD Z' hZ') (hMB Z' hZ') (hMC Z' hZ') (hMA Z' hZ') hξ)
    (convex_multiLayerNeighborhood W_ref R_vec) hV hW

/-- Local `L_{SSM,R_Q}^{(Q)}`-smoothness of client loss `L_k`. -/
theorem multilayer_local_smoothness (hZ : P_k Zᶜ = 0)
    (hUnbiased : UnbiasedGradOn (multiLayerSeqLoss ell) P_k L_k
      (multiLayerNeighborhood W_ref R_vec))
    {W V : MultiLayerSSMWeights Q N D} (hW : W ∈ multiLayerNeighborhood W_ref R_vec)
    (hV : V ∈ multiLayerNeighborhood W_ref R_vec) : ‖∇ L_k W - ∇ L_k V‖ ≤
      multiLayerSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x γ δ * ‖W - V‖ := by
  have hgW := (hUnbiased W hW).2; have hgV := (hUnbiased V hV).2
  rw [← hgW.2, ← hgV.2, ← integral_sub hgW.1 hgV.1]
  have hae := (show ∀ᵐ ξ ∂P_k, ξ ∈ Z from mem_ae_iff.mpr hZ).mono fun ξ hξ ↦
    multiLayerSeqLoss_grad_lipschitz hγ hδ hNbhd hLoss hIn hMD hMB hMC hMA hξ hW hV
  exact (norm_integral_le_integral_norm _).trans <| (integral_mono_ae (hgW.1.sub hgV.1).norm
    (integrable_const _) hae).trans_eq (by simp [Measure.real])

/-- Local `L_{SSM,R_Q}^{(Q)}`-smoothness of `federatedGlobalObj p L_client`. -/
theorem federatedGlobalObj_multilayer_smoothness (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k, p k = 1)
    (hZ : ∀ k, P k Zᶜ = 0)
    (hUnbiased : ∀ k, UnbiasedGradOn (multiLayerSeqLoss ell) (P k) (L_client k)
      (multiLayerNeighborhood W_ref R_vec))
    {W V : MultiLayerSSMWeights Q N D} (hW : W ∈ multiLayerNeighborhood W_ref R_vec)
    (hV : V ∈ multiLayerNeighborhood W_ref R_vec) :
    ‖∇ (federatedGlobalObj p L_client) W - ∇ (federatedGlobalObj p L_client) V‖ ≤
      multiLayerSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x γ δ * ‖W - V‖ := by
  rw [(gradient_federatedGlobalObj p fun k ↦ (hUnbiased k W hW).1).2,
    (gradient_federatedGlobalObj p fun k ↦ (hUnbiased k V hV).1).2, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)).trans_eq
    (by rw [← Finset.sum_mul, hp_sum, one_mul])
  rw [norm_smul, Real.norm_of_nonneg (hp_nn k)]; exact mul_le_mul_of_nonneg_left
    (multilayer_local_smoothness hγ hδ hNbhd hLoss hIn hMD hMB hMC hMA (hZ k) (hUnbiased k) hW hV)
    (hp_nn k)

/-- Pointwise multi-layer sequence-gradient bound `‖∇_W 𝓛^{S,(Q)}(W; ξ)‖_F ≤ G_{SSM,R_Q}^{(Q)}`. -/
theorem multilayer_seq_grad_le_gradMomentConst {W : MultiLayerSSMWeights Q N D}
    (hW : W ∈ multiLayerNeighborhood W_ref R_vec) {ξ : SeqPair D} (hξ : ξ ∈ Z) :
    ‖∇ (fun V ↦ multiLayerSeqLoss ell V ξ) W‖ ≤
      multiLayerGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x γ δ := by
  refine (ssm_multi_layer_grad_bound hγ hδ (hNbhd hW) (hLoss W hW) (hIn W hW) hξ).trans ?_
  rw [multiLayerGradBound_def, multiLayerGradMomentConst_eq_sqrt_sum]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Finset.sum_le_sum fun q _ ↦ ?_))
    (hLoss W hW).1.le
  obtain ⟨_, _, hH, hJ, _, _⟩ := mlLayer_env_le hγ hδ (hIn W hW) (hMD W hW) (hMB W hW)
    (hMC W hW) (hMA W hW) q
  have hLx0 := ((hIn W hW).1 q).le; have hH0 := mlH_nonneg W hLx0 (hγ q) (hδ q)
  have hJ0 := mlJ_nonneg W hLx0 (hγ q) (hδ q); have hwC0 := (wC (W.ofLp q)).l2OpNorm_nonneg
  have hMC' := hMC W hW q; have hMC0 := hwC0.trans hMC'
  have hprod0 : 0 ≤ ∏ q' ∈ Finset.univ.filter (q < ·), (mlKappa W L_x γ δ q') ^ 2 :=
    Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  gcongr with q'
  · exact mlKappa_nonneg W ((hIn W hW).1 q').le (hγ q') (hδ q')
  · exact (mlLayer_env_le hγ hδ (hIn W hW) (hMD W hW) (hMB W hW) (hMC W hW)
      (hMA W hW) q').2.2.2.2.2

/-- Multi-layer gradient second-moment bound `𝔼_ξ ‖∇ 𝓛^{S,(Q)}‖² ≤ (G_{SSM,R_Q}^{(Q)})²`. -/
theorem multilayer_ssm_fedavg_g_constant (hZ : P_k Zᶜ = 0) {W : MultiLayerSSMWeights Q N D}
    (hW : W ∈ multiLayerNeighborhood W_ref R_vec) :
    (∫ ξ, ‖∇ (fun V ↦ multiLayerSeqLoss ell V ξ) W‖ ^ 2 ∂P_k) ≤
      multiLayerGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x γ δ ^ 2 := by
  set G := multiLayerGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x γ δ
  by_cases hint : Integrable (fun ξ ↦ ‖∇ (fun V ↦ multiLayerSeqLoss ell V ξ) W‖ ^ 2) P_k
  · have hae := (show ∀ᵐ ξ ∂P_k, ξ ∈ Z from mem_ae_iff.mpr hZ).mono fun ξ hξ ↦
      pow_le_pow_left₀ (norm_nonneg _)
        (multilayer_seq_grad_le_gradMomentConst hγ hδ hNbhd hLoss hIn hMD hMB hMC hMA hW hξ) 2
    exact (integral_mono_ae hint (integrable_const (G ^ 2)) hae).trans_eq (by simp [Measure.real])
  · rw [integral_undef hint]; exact sq_nonneg G

/-- Integrability and second moment under `UnbiasedGradOn`. -/
theorem multilayer_ssm_fedavg_g_constant_integrable (hZ : P_k Zᶜ = 0)
    (hUnbiased : UnbiasedGradOn (multiLayerSeqLoss ell) P_k L_k
      (multiLayerNeighborhood W_ref R_vec))
    {W : MultiLayerSSMWeights Q N D} (hW : W ∈ multiLayerNeighborhood W_ref R_vec) :
    Integrable (fun ξ ↦ ‖∇ (fun V ↦ multiLayerSeqLoss ell V ξ) W‖ ^ 2) P_k ∧
      (∫ ξ, ‖∇ (fun V ↦ multiLayerSeqLoss ell V ξ) W‖ ^ 2 ∂P_k) ≤
        multiLayerGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x γ δ ^ 2 :=
  second_moment_le_sq hZ (hUnbiased W hW).2.1.aestronglyMeasurable fun _ hξ ↦
    multilayer_seq_grad_le_gradMomentConst hγ hδ hNbhd hLoss hIn hMD hMB hMC hMA hW hξ

/-- Multi-layer SSM mini-batch gradient variance bound. -/
theorem multilayer_ssm_variance_bound (hΞ : 1 ≤ Ξ) (hR : ∀ q, 0 ≤ R_vec q) (hZ : P_k Zᶜ = 0)
    (hUnbiased : UnbiasedGradOn (multiLayerSeqLoss ell) P_k L_k
      (multiLayerNeighborhood W_ref R_vec)) :
    (∀ W ∈ multiLayerNeighborhood W_ref R_vec,
      Integrable (fun batch ↦ ‖miniBatchGrad (multiLayerSeqLoss ell) W batch - ∇ L_k W‖ ^ 2)
        (miniBatchMeasure Ξ P_k) ∧ (∫ batch, ‖miniBatchGrad (multiLayerSeqLoss ell) W batch -
        ∇ L_k W‖ ^ 2 ∂miniBatchMeasure Ξ P_k) ≤ multiLayerSigmaSq Ξ ell P_k L_k W_ref R_vec) ∧
    multiLayerSigmaSq Ξ ell P_k L_k W_ref R_vec ≤
      multiLayerGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x γ δ ^ 2 / (Ξ : ℝ) := by
  have hb := sup_mlNbhd_bounds (W_ref := W_ref)
    (fun W ↦ (∫ ξ, ‖∇ (fun V ↦ multiLayerSeqLoss ell V ξ) W‖ ^ 2 ∂P_k) - ‖∇ L_k W‖ ^ 2)
    (multiLayerGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x γ δ ^ 2) hR fun W hW ↦ by
      have h2 := multilayer_ssm_fedavg_g_constant hγ hδ hNbhd hLoss hIn hMD hMB hMC hMA hZ hW
      linarith [sq_nonneg ‖∇ L_k W‖]
  refine ⟨fun W hW ↦ ?_, by
    rw [multiLayerSigmaSq_def]
    exact (mul_le_mul_of_nonneg_left hb.2 (by positivity)).trans_eq (by ring)⟩
  have hvar := miniBatchGrad_variance_eq hΞ hZ hUnbiased hW fun ξ hξ ↦
    multilayer_seq_grad_le_gradMomentConst hγ hδ hNbhd hLoss hIn hMD hMB hMC hMA hW hξ
  exact ⟨hvar.1, hvar.2.trans_le (multiLayerSigmaSq_def Ξ ell P_k L_k W_ref R_vec ▸
    mul_le_mul_of_nonneg_left (hb.1 W hW) (by positivity))⟩

/-- Nonnegativity of `multiLayerSigmaSq` when `1 ≤ Ξ`, `0 ≤ R_vec q`, and `UnbiasedGradOn` holds. -/
theorem multiLayerSigmaSq_nonneg (hΞ : 1 ≤ Ξ) (hR : ∀ q, 0 ≤ R_vec q) (hZ : P_k Zᶜ = 0)
    (hUnbiased : UnbiasedGradOn (multiLayerSeqLoss ell) P_k L_k
      (multiLayerNeighborhood W_ref R_vec)) : 0 ≤ multiLayerSigmaSq Ξ ell P_k L_k W_ref R_vec :=
  (integral_nonneg fun _ ↦ sq_nonneg _).trans (((multilayer_ssm_variance_bound hγ hδ hNbhd hLoss
    hIn hMD hMB hMC hMA hΞ hR hZ hUnbiased).1 W_ref
    (mem_multiLayerNeighborhood_iff.mpr fun q ↦ by simp [hR q])).2)

/-- Multi-layer SSM client heterogeneity bound under TV. -/
theorem multilayer_ssm_gamma_tv_bound (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k, p k = 1)
    (hR : ∀ q, 0 ≤ R_vec q) (hZ : ∀ k, P k Zᶜ = 0)
    (hUnbiased : ∀ k, UnbiasedGradOn (multiLayerSeqLoss ell) (P k) (L_client k)
      (multiLayerNeighborhood W_ref R_vec)) :
    (∀ W ∈ multiLayerNeighborhood W_ref R_vec,
      ∑ k : Fin K, p k * ‖∇ (L_client k) W - ∇ (federatedGlobalObj p L_client) W‖ ^ 2 ≤
        multiLayerGammaSq p L_client W_ref R_vec) ∧ multiLayerGammaSq p L_client W_ref R_vec ≤
      4 * multiLayerGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x γ δ ^ 2 *
        heterogeneityTV p P := by
  have hW_ref : W_ref ∈ multiLayerNeighborhood W_ref R_vec :=
    mem_multiLayerNeighborhood_iff.mpr fun q ↦ by simp [hR q]
  have hG0 := multiLayerGradMomentConst_nonneg N D (M_Delta := M_Delta) (M_B := M_B) (M_C := M_C)
    (M_A := M_A) (L_x := L_x) (γ := γ) (δ := δ) (hLoss W_ref hW_ref).1.le
  exact sup_mlNbhd_bounds _ _ hR fun W hW ↦ heterogeneity_grad_diff_le_four_mul_tv hp_nn hp_sum hZ
    hUnbiased hG0 (fun U hU ξ hξ ↦
      multilayer_seq_grad_le_gradMomentConst hγ hδ hNbhd hLoss hIn hMD hMB hMC hMA hU hξ) hW
end GeneralEnvelopes

/-- Nonnegativity of `multiLayerGammaSq` for nonnegative client weights and radii. -/
theorem multiLayerGammaSq_nonneg (hp_nn : ∀ k, 0 ≤ p k)
    (L_client : Fin K → MultiLayerSSMWeights Q N D → ℝ) (W_ref : MultiLayerSSMWeights Q N D)
    (hR : ∀ q, 0 ≤ R_vec q) : 0 ≤ multiLayerGammaSq p L_client W_ref R_vec := by
  let ψ : MultiLayerSSMWeights Q N D → ℝ := fun W ↦
    ∑ k : Fin K, p k * ‖∇ (L_client k) W - ∇ (federatedGlobalObj p L_client) W‖ ^ 2
  have h0 : 0 ≤ ψ W_ref := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp_nn k) (sq_nonneg _)
  by_cases hbdd : BddAbove (ψ '' multiLayerNeighborhood W_ref R_vec)
  · exact h0.trans (le_csSup hbdd ⟨W_ref,
      mem_multiLayerNeighborhood_iff.mpr fun q ↦ by simp [hR q], rfl⟩)
  · rw [multiLayerGammaSq_def, Real.sSup_of_not_bddAbove hbdd]

section RadiusEnvelopes
private theorem rMD : ∀ W ∈ multiLayerNeighborhood W_ref R_vec, ∀ q,
    (wDelta (W.ofLp q)).l2OpNorm ≤ (wDelta (W_ref.ofLp q)).l2OpNorm + R_vec q :=
  fun _ ↦ l2OpNorm_wDelta_le_of_mem_multiLayerNeighborhood
private theorem rMB : ∀ W ∈ multiLayerNeighborhood W_ref R_vec, ∀ q,
    (wB (W.ofLp q)).l2OpNorm ≤ (wB (W_ref.ofLp q)).l2OpNorm + R_vec q :=
  fun _ ↦ l2OpNorm_wB_le_of_mem_multiLayerNeighborhood
private theorem rMC : ∀ W ∈ multiLayerNeighborhood W_ref R_vec, ∀ q,
    (wC (W.ofLp q)).l2OpNorm ≤ (wC (W_ref.ofLp q)).l2OpNorm + R_vec q :=
  fun _ ↦ l2OpNorm_wC_le_of_mem_multiLayerNeighborhood
private theorem rMA : ∀ W ∈ multiLayerNeighborhood W_ref R_vec, ∀ q,
    ‖vecA (W.ofLp q)‖ ≤ ‖vecA (W_ref.ofLp q)‖ + R_vec q :=
  fun _ ↦ norm_vecA_le_of_mem_multiLayerNeighborhood
variable (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q)
  (hNbhd : multiLayerNeighborhood W_ref R_vec ⊆ multiLayerStabilitySet Q N D γ δ Z)
  (hLoss : ∀ W ∈ multiLayerNeighborhood W_ref R_vec, MultiLayerLossRegularity ell Z W L_ell H_ell)
  (hIn : ∀ W ∈ multiLayerNeighborhood W_ref R_vec, LayerTokenNormLe Z W L_x)
include hγ hδ hNbhd hLoss hIn

/-- Round-envelope specialization of `multilayer_local_smoothness`. -/
theorem multilayer_local_smoothness_add_radius (hZ : P_k Zᶜ = 0)
    (hUnbiased : UnbiasedGradOn (multiLayerSeqLoss ell) P_k L_k
      (multiLayerNeighborhood W_ref R_vec))
    {W V : MultiLayerSSMWeights Q N D} (hW : W ∈ multiLayerNeighborhood W_ref R_vec)
    (hV : V ∈ multiLayerNeighborhood W_ref R_vec) : ‖∇ L_k W - ∇ L_k V‖ ≤ multiLayerSmoothConst N D
      (fun q ↦ (wDelta (W_ref.ofLp q)).l2OpNorm + R_vec q)
      (fun q ↦ (wB (W_ref.ofLp q)).l2OpNorm + R_vec q)
      (fun q ↦ (wC (W_ref.ofLp q)).l2OpNorm + R_vec q)
      (fun q ↦ ‖vecA (W_ref.ofLp q)‖ + R_vec q) L_ell H_ell L_x γ δ * ‖W - V‖ :=
  multilayer_local_smoothness hγ hδ hNbhd hLoss hIn rMD rMB rMC rMA hZ hUnbiased hW hV

/-- Round-envelope specialization. -/
theorem multilayer_ssm_fedavg_g_constant_add_radius (hZ : P_k Zᶜ = 0)
    {W : MultiLayerSSMWeights Q N D} (hW : W ∈ multiLayerNeighborhood W_ref R_vec) :
    (∫ ξ, ‖∇ (fun V ↦ multiLayerSeqLoss ell V ξ) W‖ ^ 2 ∂P_k) ≤ multiLayerGradMomentConst N D
      (fun q ↦ (wDelta (W_ref.ofLp q)).l2OpNorm + R_vec q)
      (fun q ↦ (wB (W_ref.ofLp q)).l2OpNorm + R_vec q)
      (fun q ↦ (wC (W_ref.ofLp q)).l2OpNorm + R_vec q)
      (fun q ↦ ‖vecA (W_ref.ofLp q)‖ + R_vec q) L_ell L_x γ δ ^ 2 :=
  multilayer_ssm_fedavg_g_constant hγ hδ hNbhd hLoss hIn rMD rMB rMC rMA hZ hW

/-- Round-envelope specialization of `multilayer_ssm_variance_bound`. -/
theorem multilayer_ssm_variance_bound_add_radius (hΞ : 1 ≤ Ξ) (hR : ∀ q, 0 ≤ R_vec q)
    (hZ : P_k Zᶜ = 0) (hUnbiased : UnbiasedGradOn (multiLayerSeqLoss ell) P_k L_k
      (multiLayerNeighborhood W_ref R_vec)) :
    (∀ W ∈ multiLayerNeighborhood W_ref R_vec,
      Integrable (fun batch ↦ ‖miniBatchGrad (multiLayerSeqLoss ell) W batch - ∇ L_k W‖ ^ 2)
        (miniBatchMeasure Ξ P_k) ∧ (∫ batch, ‖miniBatchGrad (multiLayerSeqLoss ell) W batch -
        ∇ L_k W‖ ^ 2 ∂miniBatchMeasure Ξ P_k) ≤ multiLayerSigmaSq Ξ ell P_k L_k W_ref R_vec) ∧
    multiLayerSigmaSq Ξ ell P_k L_k W_ref R_vec ≤ multiLayerGradMomentConst N D
      (fun q ↦ (wDelta (W_ref.ofLp q)).l2OpNorm + R_vec q)
      (fun q ↦ (wB (W_ref.ofLp q)).l2OpNorm + R_vec q)
      (fun q ↦ (wC (W_ref.ofLp q)).l2OpNorm + R_vec q)
      (fun q ↦ ‖vecA (W_ref.ofLp q)‖ + R_vec q) L_ell L_x γ δ ^ 2 / (Ξ : ℝ) :=
  multilayer_ssm_variance_bound hγ hδ hNbhd hLoss hIn rMD rMB rMC rMA hΞ hR hZ hUnbiased

/-- Round-envelope specialization of `multilayer_ssm_gamma_tv_bound`. -/
theorem multilayer_ssm_gamma_tv_bound_add_radius (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k, p k = 1)
    (hR : ∀ q, 0 ≤ R_vec q) (hZ : ∀ k, P k Zᶜ = 0)
    (hUnbiased : ∀ k, UnbiasedGradOn (multiLayerSeqLoss ell) (P k) (L_client k)
      (multiLayerNeighborhood W_ref R_vec)) :
    (∀ W ∈ multiLayerNeighborhood W_ref R_vec,
      ∑ k : Fin K, p k * ‖∇ (L_client k) W - ∇ (federatedGlobalObj p L_client) W‖ ^ 2 ≤
        multiLayerGammaSq p L_client W_ref R_vec) ∧ multiLayerGammaSq p L_client W_ref R_vec ≤
      4 * multiLayerGradMomentConst N D (fun q ↦ (wDelta (W_ref.ofLp q)).l2OpNorm + R_vec q)
        (fun q ↦ (wB (W_ref.ofLp q)).l2OpNorm + R_vec q)
        (fun q ↦ (wC (W_ref.ofLp q)).l2OpNorm + R_vec q)
        (fun q ↦ ‖vecA (W_ref.ofLp q)‖ + R_vec q) L_ell L_x γ δ ^ 2 * heterogeneityTV p P :=
  multilayer_ssm_gamma_tv_bound hγ hδ hNbhd hLoss hIn rMD rMB rMC rMA hp_nn hp_sum hR hZ hUnbiased
end RadiusEnvelopes
end LocalSmoothnessAndMoments
end Papers.arxiv_2610_02659
