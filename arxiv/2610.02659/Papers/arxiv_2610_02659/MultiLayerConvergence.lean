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
public import Papers.arxiv_2610_02659.FederatedEngine
public import Papers.arxiv_2610_02659.FederatedConvergence
public import Papers.arxiv_2610_02659.MultiLayerSmoothness

/-!
# Architecture-Aware Multi-Layer FedAvg/FedProx and One-Step SSM Convergence

Full-participation nonconvex stationarity guarantees for distributed learning of depth-`Q`
selective state space models under FedAvg and
FedProx, together with one-local-step (`E = 1`)
FedAvg and FedProx convergence bounds for both single-layer and
multi-layer selective SSMs, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_02659.multiLayerFedProxRadius`,
  `Papers.arxiv_2610_02659.multiLayerFedProxReducedEnv`,
  `Papers.arxiv_2610_02659.norm_sub_le_sqrt_sum_of_mem_multiLayerNeighborhood`,
  `Papers.arxiv_2610_02659.multiLayerProxSmoothConst`: layerwise effective proximal drift radii,
  reduced parameter-block envelopes, Euclidean neighborhood diameter bound, and proximal-augmented
  multi-layer smoothness constant.
- `Papers.arxiv_2610_02659.multilayer_fedavg_ssm_convergence`: architecture-aware FedAvg
  stationarity bound for depth-`Q` selective SSMs.
- `Papers.arxiv_2610_02659.fedProxRoundLocal_layer_norm_sub_le`,
  `Papers.arxiv_2610_02659.multilayer_fedprox_ssm_trajectory_contraction`,
  `Papers.arxiv_2610_02659.multilayer_fedprox_ssm_convergence`: layerwise proximal displacement
  contraction, reduced-neighborhood containment, and FedProx stationarity bound for depth-`Q`
  selective SSMs.
- `Papers.arxiv_2610_02659.single_layer_one_step_fedavg_convergence`,
  `Papers.arxiv_2610_02659.single_layer_one_step_fedprox_convergence`,
  `Papers.arxiv_2610_02659.multilayer_one_step_fedavg_convergence`,
  `Papers.arxiv_2610_02659.multilayer_one_step_fedprox_convergence`: one-local-step (`E = 1`)
  distributed learning stationarity bounds.

## Source correspondence

Formalizes `arXiv:2610.02659v2`, `appendix.tex` lines 2281–2572 and 2847–2873:
- `\label{thm:multilayer_fedavg_ssm_convergence}` (`appendix.tex`, lines 2284–2403).
- `\label{thm:multilayer_fedprox_ssm_convergence}` (`appendix.tex`, lines 2408–2571).
- `\label{cor:supp_one_local_step}` (`appendix.tex`, lines 2850–2872).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2610_02659

open Filter MeasureTheory Metric Set
open scoped ENNReal Gradient Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

/-! ### Multi-Layer FedProx Effective Radii, Reduced Envelopes, and Proximal Smoothness -/

/-- Layerwise effective FedProx neighborhood radius `R_{μ,q} = min(R_q, (G / μ) (1 - (1 - η μ)^E))`
(`appendix.tex`, line 2460). -/
def multiLayerFedProxRadius {Q : ℕ} (R_vec : Fin Q → ℝ) (G μ η : ℝ) (E : ℕ) (q : Fin Q) : ℝ :=
  fedProxEffectiveRadius (R_vec q) G μ η E

/-- Definitional unfolding of `multiLayerFedProxRadius` in terms of `fedProxEffectiveRadius`. -/
theorem multiLayerFedProxRadius_def {Q : ℕ} (R_vec : Fin Q → ℝ) (G μ η : ℝ) (E : ℕ) (q : Fin Q) :
    multiLayerFedProxRadius R_vec G μ η E q = fedProxEffectiveRadius (R_vec q) G μ η E := rfl

/-- Explicit `min` formula for `multiLayerFedProxRadius`. -/
theorem multiLayerFedProxRadius_eq_min {Q : ℕ} (R_vec : Fin Q → ℝ) (G μ η : ℝ) (E : ℕ) (q : Fin Q) :
    multiLayerFedProxRadius R_vec G μ η E q = min (R_vec q) ((G / μ) * (1 - (1 - η * μ) ^ E)) := rfl

/-- Geometric-sum representation `min(R_q, η G ∑_{j=0}^{E-1} (1 - η μ)^j) = R_{μ,q}` for `μ ≠ 0`. -/
theorem multiLayerFedProxRadius_eq_min_geom_sum {Q : ℕ} (R_vec : Fin Q → ℝ) (G : ℝ) {μ : ℝ}
    (hμ : μ ≠ 0) (η : ℝ) (E : ℕ) (q : Fin Q) :
    min (R_vec q) (η * G * ∑ j ∈ Finset.range E, (1 - η * μ) ^ j) =
      multiLayerFedProxRadius R_vec G μ η E q :=
  fedProxEffectiveRadius_eq_min_geom_sum (R_vec q) G hμ η E

/-- Each layer's FedProx effective radius never exceeds the original layer radius `R_q`. -/
theorem multiLayerFedProxRadius_le_left {Q : ℕ} (R_vec : Fin Q → ℝ) (G μ η : ℝ) (E : ℕ)
    (q : Fin Q) : multiLayerFedProxRadius R_vec G μ η E q ≤ R_vec q :=
  fedProxEffectiveRadius_le_left (R_vec q) G μ η E

/-- Each layer's FedProx effective radius is at most `(G / μ) (1 - (1 - η μ)^E)`. -/
theorem multiLayerFedProxRadius_le_right {Q : ℕ} (R_vec : Fin Q → ℝ) (G μ η : ℝ) (E : ℕ)
    (q : Fin Q) : multiLayerFedProxRadius R_vec G μ η E q ≤ (G / μ) * (1 - (1 - η * μ) ^ E) :=
  fedProxEffectiveRadius_le_right (R_vec q) G μ η E

/-- Monotonicity of `multiLayerFedProxRadius` in local steps `e ≤ E` (`appendix.tex`, line 2528). -/
theorem multiLayerFedProxRadius_mono_steps {Q : ℕ} {R_vec : Fin Q → ℝ} {G μ η : ℝ}
    (hG : 0 ≤ G) (hμ : 0 < μ) (hη : 0 ≤ η) (hημ : η * μ ≤ 1) {e E : ℕ} (he : e ≤ E) (q : Fin Q) :
    multiLayerFedProxRadius R_vec G μ η e q ≤ multiLayerFedProxRadius R_vec G μ η E q :=
  fedProxEffectiveRadius_mono_steps hG hμ hη hημ he

/-- Nonnegativity of `multiLayerFedProxRadius` when `0 ≤ R_vec q`, `0 ≤ G`, `0 < μ`, `0 ≤ η`,
and `η μ ≤ 1`. -/
theorem multiLayerFedProxRadius_nonneg {Q : ℕ} {R_vec : Fin Q → ℝ} {G μ η : ℝ} {q : Fin Q}
    (hR : 0 ≤ R_vec q) (hG : 0 ≤ G) (hμ : 0 < μ) (hη : 0 ≤ η) (hημ : η * μ ≤ 1) (E : ℕ) :
    0 ≤ multiLayerFedProxRadius R_vec G μ η E q :=
  fedProxEffectiveRadius_nonneg hR hG hμ hη hημ E

/-- Layerwise reduced FedProx parameter-block envelope `M_{X,q}^μ = M_{X,q} - R_q + R_{μ,q}`
(`appendix.tex`, line 2462). -/
def multiLayerFedProxReducedEnv {Q : ℕ} (M_X R_vec R_mu_vec : Fin Q → ℝ) (q : Fin Q) : ℝ :=
  fedProxReducedEnv (M_X q) (R_vec q) (R_mu_vec q)

/-- Definitional unfolding of `multiLayerFedProxReducedEnv`. -/
theorem multiLayerFedProxReducedEnv_def {Q : ℕ} (M_X R_vec R_mu_vec : Fin Q → ℝ) (q : Fin Q) :
    multiLayerFedProxReducedEnv M_X R_vec R_mu_vec q =
      fedProxReducedEnv (M_X q) (R_vec q) (R_mu_vec q) := rfl

/-- When `R_{μ,q} ≤ R_q`, the reduced layer envelope `M_{X,q}^μ` is at most `M_{X,q}`. -/
theorem multiLayerFedProxReducedEnv_le {Q : ℕ} (M_X : Fin Q → ℝ) {R_vec R_mu_vec : Fin Q → ℝ}
    {q : Fin Q} (h : R_mu_vec q ≤ R_vec q) :
    multiLayerFedProxReducedEnv M_X R_vec R_mu_vec q ≤ M_X q := fedProxReducedEnv_le (M_X q) h

/-- Nonnegativity of `multiLayerFedProxReducedEnv` when `R_vec q ≤ M_X q` and `0 ≤ R_mu_vec q`. -/
theorem multiLayerFedProxReducedEnv_nonneg {Q : ℕ} {M_X R_vec R_mu_vec : Fin Q → ℝ} {q : Fin Q}
    (hR : R_vec q ≤ M_X q) (hRmu : 0 ≤ R_mu_vec q) :
    0 ≤ multiLayerFedProxReducedEnv M_X R_vec R_mu_vec q := fedProxReducedEnv_nonneg hR hRmu

/-- Inclusion monotonicity `multiLayerNeighborhood W_ref R₁ ⊆ multiLayerNeighborhood W_ref R₂`
under pointwise radius dominance `∀ q, R₁ q ≤ R₂ q` (`appendix.tex`, line 2532). -/
theorem multiLayerNeighborhood_subset_of_le {Q N D : ℕ} (W_ref : MultiLayerSSMWeights Q N D)
    {R₁ R₂ : Fin Q → ℝ} (hR : ∀ q, R₁ q ≤ R₂ q) :
    multiLayerNeighborhood W_ref R₁ ⊆ multiLayerNeighborhood W_ref R₂ := fun _ hV q ↦
  (hV q).trans (hR q)

/-- Block-Frobenius Euclidean ball bound `‖V - W_ref‖ ≤ √(∑_q R_q²)` for every tuple
`V ∈ multiLayerNeighborhood W_ref R_vec`. -/
theorem norm_sub_le_sqrt_sum_of_mem_multiLayerNeighborhood {Q N D : ℕ}
    {W_ref V : MultiLayerSSMWeights Q N D} {R_vec : Fin Q → ℝ}
    (hV : V ∈ multiLayerNeighborhood W_ref R_vec) :
    ‖V - W_ref‖ ≤ Real.sqrt (∑ q : Fin Q, (R_vec q) ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (V - W_ref)), PiLp.norm_sq_eq_of_L2]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun q _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hV q) 2)

/-- Reduced-neighborhood spectral-norm bound `‖W_Δ^{(q)}‖_2 ≤ M_{Δ,q}^μ` (`appendix.tex:2549`). -/
theorem l2OpNorm_wDelta_le_multiLayerFedProxReducedEnv {Q N D : ℕ}
    {W_ref W : MultiLayerSSMWeights Q N D} {M_Delta R_vec R_mu_vec : Fin Q → ℝ} {q : Fin Q}
    (hEnv : (wDelta (W_ref.ofLp q)).l2OpNorm + R_vec q ≤ M_Delta q)
    (hW : W ∈ multiLayerNeighborhood W_ref R_mu_vec) :
    (wDelta (W.ofLp q)).l2OpNorm ≤ multiLayerFedProxReducedEnv M_Delta R_vec R_mu_vec q :=
  l2OpNorm_wDelta_le_fedProxReducedEnv hEnv (mem_localNeighborhood_iff.mpr (hW q))

/-- Reduced-neighborhood spectral-norm bound `‖W_B^{(q)}‖_2 ≤ M_{B,q}^μ` (`appendix.tex:2549`). -/
theorem l2OpNorm_wB_le_multiLayerFedProxReducedEnv {Q N D : ℕ}
    {W_ref W : MultiLayerSSMWeights Q N D} {M_B R_vec R_mu_vec : Fin Q → ℝ} {q : Fin Q}
    (hEnv : (wB (W_ref.ofLp q)).l2OpNorm + R_vec q ≤ M_B q)
    (hW : W ∈ multiLayerNeighborhood W_ref R_mu_vec) :
    (wB (W.ofLp q)).l2OpNorm ≤ multiLayerFedProxReducedEnv M_B R_vec R_mu_vec q :=
  l2OpNorm_wB_le_fedProxReducedEnv hEnv (mem_localNeighborhood_iff.mpr (hW q))

/-- Reduced-neighborhood spectral-norm bound `‖W_C^{(q)}‖_2 ≤ M_{C,q}^μ` (`appendix.tex:2549`). -/
theorem l2OpNorm_wC_le_multiLayerFedProxReducedEnv {Q N D : ℕ}
    {W_ref W : MultiLayerSSMWeights Q N D} {M_C R_vec R_mu_vec : Fin Q → ℝ} {q : Fin Q}
    (hEnv : (wC (W_ref.ofLp q)).l2OpNorm + R_vec q ≤ M_C q)
    (hW : W ∈ multiLayerNeighborhood W_ref R_mu_vec) :
    (wC (W.ofLp q)).l2OpNorm ≤ multiLayerFedProxReducedEnv M_C R_vec R_mu_vec q :=
  l2OpNorm_wC_le_fedProxReducedEnv hEnv (mem_localNeighborhood_iff.mpr (hW q))

/-- Reduced-neighborhood Euclidean-norm bound `‖A^{(q)}‖_2 ≤ M_{A,q}^μ` (`appendix.tex:2549`). -/
theorem norm_vecA_le_multiLayerFedProxReducedEnv {Q N D : ℕ}
    {W_ref W : MultiLayerSSMWeights Q N D} {M_A R_vec R_mu_vec : Fin Q → ℝ} {q : Fin Q}
    (hEnv : ‖vecA (W_ref.ofLp q)‖ + R_vec q ≤ M_A q)
    (hW : W ∈ multiLayerNeighborhood W_ref R_mu_vec) :
    ‖vecA (W.ofLp q)‖ ≤ multiLayerFedProxReducedEnv M_A R_vec R_mu_vec q :=
  norm_vecA_le_fedProxReducedEnv hEnv (mem_localNeighborhood_iff.mpr (hW q))

/-- Proximal-augmented multi-layer selective SSM smoothness constant
`L_{prox,R_{Q,μ}}^{(Q)} = L_{SSM,R_{Q,μ}}^{(Q)} + μ` (`appendix.tex`, lines 2496 & 2555). -/
def multiLayerProxSmoothConst (N D : ℕ) {Q : ℕ} (M_Delta M_B M_C M_A : Fin Q → ℝ)
    (L_ell H_ell : ℝ) (L_x γ δ : Fin Q → ℝ) (μ : ℝ) : ℝ :=
  multiLayerSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x γ δ + μ

/-- Definitional unfolding of `multiLayerProxSmoothConst`. -/
theorem multiLayerProxSmoothConst_def (N D : ℕ) {Q : ℕ} (M_Delta M_B M_C M_A : Fin Q → ℝ)
    (L_ell H_ell : ℝ) (L_x γ δ : Fin Q → ℝ) (μ : ℝ) :
    multiLayerProxSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x γ δ μ =
      multiLayerSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x γ δ + μ := rfl

/-- Nonnegativity of `multiLayerProxSmoothConst` under nonnegative envelopes and `0 ≤ μ`. -/
theorem multiLayerProxSmoothConst_nonneg (N D : ℕ) {Q : ℕ}
    {M_Delta M_B M_C M_A L_x γ δ : Fin Q → ℝ} {L_ell H_ell μ : ℝ}
    (hMD : ∀ q, 0 ≤ M_Delta q) (hMB : ∀ q, 0 ≤ M_B q) (hMC : ∀ q, 0 ≤ M_C q)
    (hMA : ∀ q, 0 ≤ M_A q) (hLell : 0 ≤ L_ell) (hHell : 0 ≤ H_ell)
    (hLx : ∀ q, 0 ≤ L_x q) (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q) (hμ : 0 ≤ μ) :
    0 ≤ multiLayerProxSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x γ δ μ := by
  rw [multiLayerProxSmoothConst_def]
  exact add_nonneg (multiLayerSmoothConst_nonneg N D hMD hMB hMC hMA hLell hHell hLx hγ hδ) hμ

/-- Envelope monotonicity of `multiLayerProxSmoothConst` in `(M_Delta, M_B, M_C, M_A)` and `μ`. -/
theorem multiLayerProxSmoothConst_mono (N D : ℕ) {Q : ℕ}
    {M_Delta M_Delta' M_B M_B' M_C M_C' M_A M_A' L_x γ δ : Fin Q → ℝ} {L_ell H_ell μ μ' : ℝ}
    (hMD0 : ∀ q, 0 ≤ M_Delta q) (hMD : ∀ q, M_Delta q ≤ M_Delta' q)
    (hMB0 : ∀ q, 0 ≤ M_B q) (hMB : ∀ q, M_B q ≤ M_B' q)
    (hMC0 : ∀ q, 0 ≤ M_C q) (hMC : ∀ q, M_C q ≤ M_C' q)
    (hMA0 : ∀ q, 0 ≤ M_A q) (hMA : ∀ q, M_A q ≤ M_A' q)
    (hLell : 0 ≤ L_ell) (hHell : 0 ≤ H_ell) (hLx : ∀ q, 0 ≤ L_x q)
    (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q) (hμ : μ ≤ μ') :
    multiLayerProxSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x γ δ μ ≤
      multiLayerProxSmoothConst N D M_Delta' M_B' M_C' M_A' L_ell H_ell L_x γ δ μ' := by
  rw [multiLayerProxSmoothConst_def, multiLayerProxSmoothConst_def]
  exact add_le_add
    (multiLayerSmoothConst_mono N D hMD0 hMD hMB0 hMB hMC0 hMC hMA0 hMA hLell hHell hLx hγ hδ) hμ

/-- Reduced FedProx envelopes yield `G_{SSM,R_{Q,μ}}^{(Q)} ≤ G_{SSM,R_Q}^{(Q)}` when
`0 ≤ R_{μ,q} ≤ R_q` (`appendix.tex`, line 2551). -/
theorem multiLayerGradMomentConst_fedProxReducedEnv_le (N D : ℕ) {Q : ℕ}
    {M_Delta M_B M_C M_A R_vec R_mu_vec L_x γ δ : Fin Q → ℝ} {L_ell : ℝ}
    (hMD : ∀ q, R_vec q ≤ M_Delta q) (hMB : ∀ q, R_vec q ≤ M_B q)
    (hMC : ∀ q, R_vec q ≤ M_C q) (hMA : ∀ q, R_vec q ≤ M_A q)
    (hRmu0 : ∀ q, 0 ≤ R_mu_vec q) (hRmu : ∀ q, R_mu_vec q ≤ R_vec q)
    (hLell : 0 ≤ L_ell) (hLx : ∀ q, 0 ≤ L_x q) (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q) :
    multiLayerGradMomentConst N D (multiLayerFedProxReducedEnv M_Delta R_vec R_mu_vec)
        (multiLayerFedProxReducedEnv M_B R_vec R_mu_vec)
        (multiLayerFedProxReducedEnv M_C R_vec R_mu_vec)
        (multiLayerFedProxReducedEnv M_A R_vec R_mu_vec) L_ell L_x γ δ ≤
      multiLayerGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x γ δ :=
  multiLayerGradMomentConst_mono N D
    (fun q ↦ multiLayerFedProxReducedEnv_nonneg (hMD q) (hRmu0 q))
    (fun q ↦ multiLayerFedProxReducedEnv_le M_Delta (hRmu q))
    (fun q ↦ multiLayerFedProxReducedEnv_nonneg (hMB q) (hRmu0 q))
    (fun q ↦ multiLayerFedProxReducedEnv_le M_B (hRmu q))
    (fun q ↦ multiLayerFedProxReducedEnv_nonneg (hMC q) (hRmu0 q))
    (fun q ↦ multiLayerFedProxReducedEnv_le M_C (hRmu q))
    (fun q ↦ multiLayerFedProxReducedEnv_nonneg (hMA q) (hRmu0 q))
    (fun q ↦ multiLayerFedProxReducedEnv_le M_A (hRmu q)) hLell hLx hγ hδ

/-- Reduced FedProx envelopes yield `L_{SSM,R_{Q,μ}}^{(Q)} ≤ L_{SSM,R_Q}^{(Q)}` when
`0 ≤ R_{μ,q} ≤ R_q` (`appendix.tex`, line 2551). -/
theorem multiLayerSmoothConst_fedProxReducedEnv_le (N D : ℕ) {Q : ℕ}
    {M_Delta M_B M_C M_A R_vec R_mu_vec L_x γ δ : Fin Q → ℝ} {L_ell H_ell : ℝ}
    (hMD : ∀ q, R_vec q ≤ M_Delta q) (hMB : ∀ q, R_vec q ≤ M_B q)
    (hMC : ∀ q, R_vec q ≤ M_C q) (hMA : ∀ q, R_vec q ≤ M_A q)
    (hRmu0 : ∀ q, 0 ≤ R_mu_vec q) (hRmu : ∀ q, R_mu_vec q ≤ R_vec q)
    (hLell : 0 ≤ L_ell) (hHell : 0 ≤ H_ell) (hLx : ∀ q, 0 ≤ L_x q)
    (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q) :
    multiLayerSmoothConst N D (multiLayerFedProxReducedEnv M_Delta R_vec R_mu_vec)
        (multiLayerFedProxReducedEnv M_B R_vec R_mu_vec)
        (multiLayerFedProxReducedEnv M_C R_vec R_mu_vec)
        (multiLayerFedProxReducedEnv M_A R_vec R_mu_vec) L_ell H_ell L_x γ δ ≤
      multiLayerSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x γ δ :=
  multiLayerSmoothConst_mono N D
    (fun q ↦ multiLayerFedProxReducedEnv_nonneg (hMD q) (hRmu0 q))
    (fun q ↦ multiLayerFedProxReducedEnv_le M_Delta (hRmu q))
    (fun q ↦ multiLayerFedProxReducedEnv_nonneg (hMB q) (hRmu0 q))
    (fun q ↦ multiLayerFedProxReducedEnv_le M_B (hRmu q))
    (fun q ↦ multiLayerFedProxReducedEnv_nonneg (hMC q) (hRmu0 q))
    (fun q ↦ multiLayerFedProxReducedEnv_le M_C (hRmu q))
    (fun q ↦ multiLayerFedProxReducedEnv_nonneg (hMA q) (hRmu0 q))
    (fun q ↦ multiLayerFedProxReducedEnv_le M_A (hRmu q)) hLell hHell hLx hγ hδ

/-! ### Multi-Layer FedAvg and FedProx Selective SSM Convergence -/

private def mlBroadcastSet {Q N D K : ℕ} (P : Fin K → Measure (SeqPair D)) (Z : Set (SeqPair D))
    (ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (L_client : Fin K → MultiLayerSSMWeights Q N D → ℝ)
    (R_vec γ δ M_Delta M_B M_C M_A L_x : Fin Q → ℝ) (L_ell H_ell : ℝ) :
    Set (MultiLayerSSMWeights Q N D) :=
  {W_r | multiLayerNeighborhood W_r R_vec ⊆ multiLayerStabilitySet Q N D γ δ Z ∧
    (∀ q : Fin Q, (wDelta (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_Delta q) ∧
    (∀ q : Fin Q, (wB (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_B q) ∧
    (∀ q : Fin Q, (wC (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_C q) ∧
    (∀ q : Fin Q, ‖vecA (W_r.ofLp q)‖ + R_vec q ≤ M_A q) ∧
    (∀ W ∈ multiLayerNeighborhood W_r R_vec, LayerTokenNormLe Z W L_x) ∧
    (∀ W ∈ multiLayerNeighborhood W_r R_vec, MultiLayerLossRegularity ell Z W L_ell H_ell) ∧
    (∀ k : Fin K, UnbiasedGradOn (multiLayerSeqLoss ell) (P k) (L_client k)
      (multiLayerNeighborhood W_r R_vec))}

private theorem mlBroadcastSet_props {Q N D K : ℕ} {P : Fin K → Measure (SeqPair D)}
    {Z : Set (SeqPair D)} {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {L_client : Fin K → MultiLayerSSMWeights Q N D → ℝ}
    {R_vec γ δ M_Delta M_B M_C M_A L_x : Fin Q → ℝ} {L_ell H_ell : ℝ}
    (hR : ∀ q, 0 ≤ R_vec q) (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q)
    {W_ref : MultiLayerSSMWeights Q N D}
    (hB : W_ref ∈ mlBroadcastSet P Z ell L_client R_vec γ δ M_Delta M_B M_C M_A L_x L_ell H_ell) :
    (∀ ξ ∈ Z, Continuous (fun V : MultiLayerSSMWeights Q N D ↦
      ∇ (fun U ↦ multiLayerSeqLoss ell U ξ) V)) ∧
      (∀ q, R_vec q ≤ M_Delta q) ∧ (∀ q, R_vec q ≤ M_B q) ∧ (∀ q, R_vec q ≤ M_C q) ∧
      (∀ q, R_vec q ≤ M_A q) ∧ (∀ q, 0 ≤ L_x q) ∧ 0 ≤ L_ell ∧ 0 ≤ H_ell ∧
      0 ≤ multiLayerSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x γ δ ∧
      0 ≤ multiLayerGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x γ δ := by
  rcases hB with ⟨_, hMD, hMB, hMC, hMA, hIn, hLoss, _⟩
  have hW_mem : W_ref ∈ multiLayerNeighborhood W_ref R_vec :=
    mem_multiLayerNeighborhood_iff.mpr fun q ↦ by simp [hR q]
  rcases hLoss W_ref hW_mem with ⟨hLell, hHell, hellC2, _⟩
  have hLx0 : ∀ q, 0 ≤ L_x q := fun q ↦ ((hIn W_ref hW_mem).1 q).le
  have hR_MD : ∀ q, R_vec q ≤ M_Delta q := fun q ↦ by
    linarith [Matrix.l2OpNorm_nonneg (wDelta (W_ref.ofLp q)), hMD q]
  have hR_MB : ∀ q, R_vec q ≤ M_B q := fun q ↦ by
    linarith [Matrix.l2OpNorm_nonneg (wB (W_ref.ofLp q)), hMB q]
  have hR_MC : ∀ q, R_vec q ≤ M_C q := fun q ↦ by
    linarith [Matrix.l2OpNorm_nonneg (wC (W_ref.ofLp q)), hMC q]
  have hR_MA : ∀ q, R_vec q ≤ M_A q := fun q ↦ by
    linarith [norm_nonneg (vecA (W_ref.ofLp q)), hMA q]
  exact ⟨fun ξ hξ ↦ continuous_grad_multiLayerSeqLoss (hellC2 ξ hξ),
    hR_MD, hR_MB, hR_MC, hR_MA, hLx0, hLell.le, hHell.le,
    multiLayerSmoothConst_nonneg N D (fun q ↦ (hR q).trans (hR_MD q))
      (fun q ↦ (hR q).trans (hR_MB q)) (fun q ↦ (hR q).trans (hR_MC q))
      (fun q ↦ (hR q).trans (hR_MA q)) hLell.le hHell.le hLx0 hγ hδ,
    multiLayerGradMomentConst_nonneg N D hLell.le⟩

/-- Architecture-aware nonconvex full-participation FedAvg stationarity bound for depth-`Q`
selective state space models (`\label{thm:multilayer_fedavg_ssm_convergence}`, `appendix.tex`
lines 2284–2403). -/
theorem multilayer_fedavg_ssm_convergence {Q N D T E K Ξ : ℕ}
    {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin K, p k = 1)
    {P : Fin K → Measure (SeqPair D)} [∀ k, IsProbabilityMeasure (P k)]
    {Z : Set (SeqPair D)} (hZ : ∀ k, P k Zᶜ = 0)
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {L_client : Fin K → MultiLayerSSMWeights Q N D → ℝ}
    {W0 : MultiLayerSSMWeights Q N D} {f_star η L_ell H_ell : ℝ}
    {R_vec γ δ M_Delta M_B M_C M_A L_x : Fin Q → ℝ}
    (hT : 1 ≤ T) (hE : 1 ≤ E) (hΞ : 1 ≤ Ξ) (hη : 0 < η)
    (hR : ∀ q, 0 < R_vec q) (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q)
    (hf_low : ∀ W : MultiLayerSSMWeights Q N D, f_star ≤ federatedGlobalObj p L_client W)
    (hTraj : ∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T,
      let W_r := fedAvgGlobal p (multiLayerSeqLoss ell) η W0 ω r.val
      (∀ e ≤ E, ∀ k : Fin K,
        fedAvgLocal p (multiLayerSeqLoss ell) η W0 ω r e k ∈ multiLayerNeighborhood W_r R_vec) ∧
      multiLayerNeighborhood W_r R_vec ⊆ multiLayerStabilitySet Q N D γ δ Z ∧
      (∀ q : Fin Q, (wDelta (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_Delta q) ∧
      (∀ q : Fin Q, (wB (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_B q) ∧
      (∀ q : Fin Q, (wC (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_C q) ∧
      (∀ q : Fin Q, ‖vecA (W_r.ofLp q)‖ + R_vec q ≤ M_A q) ∧
      (∀ W ∈ multiLayerNeighborhood W_r R_vec, LayerTokenNormLe Z W L_x) ∧
      (∀ W ∈ multiLayerNeighborhood W_r R_vec, MultiLayerLossRegularity ell Z W L_ell H_ell) ∧
      (∀ k : Fin K, UnbiasedGradOn (multiLayerSeqLoss ell) (P k) (L_client k)
        (multiLayerNeighborhood W_r R_vec)))
    (hη_step1 : η * (E : ℝ) *
      multiLayerSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x γ δ ≤ 1 / 2)
    (hη_step2 : 12 * η ^ 2 *
      multiLayerSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x γ δ ^ 2 *
      (E : ℝ) * ((E : ℝ) - 1) ≤ 1) :
    let L_ssm := multiLayerSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x γ δ
    let G_ssm := multiLayerGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x γ δ
    (∀ r : Fin T, Integrable (fun ω ↦ ‖∇ (federatedGlobalObj p L_client)
      (fedAvgGlobal p (multiLayerSeqLoss ell) η W0 ω r.val)‖ ^ 2) (trajectoryMeasure T E Ξ P)) ∧
    (1 / (T : ℝ)) * ∑ r : Fin T, ∫ ω, ‖∇ (federatedGlobalObj p L_client)
      (fedAvgGlobal p (multiLayerSeqLoss ell) η W0 ω r.val)‖ ^ 2 ∂trajectoryMeasure T E Ξ P ≤
      4 * (federatedGlobalObj p L_client W0 - f_star) / (η * (E : ℝ) * (T : ℝ)) +
      4 * η * L_ssm * G_ssm ^ 2 / (Ξ : ℝ) * (∑ k : Fin K, p k ^ 2) +
      6 * η ^ 2 * L_ssm ^ 2 * ((E : ℝ) - 1) * G_ssm ^ 2 / (Ξ : ℝ) +
      48 * η ^ 2 * L_ssm ^ 2 * (E : ℝ) * ((E : ℝ) - 1) * G_ssm ^ 2 * heterogeneityTV p P := by
  have hProb : IsProbabilityMeasure (trajectoryMeasure T E Ξ P) :=
    isProbabilityMeasure_trajectoryMeasure T E Ξ P
  let B_set := mlBroadcastSet P Z ell L_client R_vec γ δ M_Delta M_B M_C M_A L_x L_ell H_ell
  let S_nbhd : MultiLayerSSMWeights Q N D → Set (MultiLayerSSMWeights Q N D) :=
    fun W_r ↦ multiLayerNeighborhood W_r R_vec
  obtain ⟨ω₀, hω₀⟩ := hTraj.exists
  obtain ⟨hContGrad, _, _, _, _, _, _, _, hL_nn, hG_nn⟩ :=
    mlBroadcastSet_props (fun q ↦ (hR q).le) hγ hδ
      (W_ref := fedAvgGlobal p (multiLayerSeqLoss ell) η W0 ω₀ 0) (hω₀ ⟨0, hT⟩).2
  exact hilbert_fedavg_ssm_stationarity_bound S_nbhd B_set W0 f_star hT hE hΞ hp_nn hp_sum hZ
    hContGrad (fun _ ↦ mem_multiLayerNeighborhood_iff.mpr fun q ↦ by simp [(hR q).le])
    (fun W_r ↦ convex_multiLayerNeighborhood W_r R_vec)
    (fun _ _ hV ↦ norm_sub_le_sqrt_sum_of_mem_multiLayerNeighborhood hV)
    hf_low hL_nn hη (fun _ hB ↦ hB.2.2.2.2.2.2.2)
    (fun _ ⟨hStab, hMD, hMB, hMC, hMA, hIn, hLoss, hUnb⟩ k _ hU₁ _ hU₂ ↦
      multilayer_local_smoothness hγ hδ hStab hLoss hIn
        (fun _ hW q ↦ (l2OpNorm_wDelta_le_of_mem_multiLayerNeighborhood hW q).trans (hMD q))
        (fun _ hW q ↦ (l2OpNorm_wB_le_of_mem_multiLayerNeighborhood hW q).trans (hMB q))
        (fun _ hW q ↦ (l2OpNorm_wC_le_of_mem_multiLayerNeighborhood hW q).trans (hMC q))
        (fun _ hW q ↦ (norm_vecA_le_of_mem_multiLayerNeighborhood hW q).trans (hMA q))
        (hZ k) (hUnb k) hU₁ hU₂) hG_nn
    (fun _ ⟨hStab, hMD, hMB, hMC, hMA, hIn, hLoss, _⟩ _ hU _ hξ ↦
      multilayer_seq_grad_le_gradMomentConst hγ hδ hStab hLoss hIn
        (fun _ hW q ↦ (l2OpNorm_wDelta_le_of_mem_multiLayerNeighborhood hW q).trans (hMD q))
        (fun _ hW q ↦ (l2OpNorm_wB_le_of_mem_multiLayerNeighborhood hW q).trans (hMB q))
        (fun _ hW q ↦ (l2OpNorm_wC_le_of_mem_multiLayerNeighborhood hW q).trans (hMC q))
        (fun _ hW q ↦ (norm_vecA_le_of_mem_multiLayerNeighborhood hW q).trans (hMA q)) hU hξ)
    hη_step1 hη_step2 (hTraj.mono fun _ hω r ↦ ⟨(hω r).2, (hω r).1⟩)

/-- Deterministic layerwise FedProx displacement contraction
`‖W_k^{r,e,(q)} - W^{r,(q)}‖_F ≤ (G / μ) (1 - (1 - η μ)^e)` when `0 < η`, `0 < μ`, `η μ ≤ 1`,
and each full mini-batch gradient up to step `e ≤ E` has norm at most `G`
(`appendix.tex`, lines 2538–2542). -/
theorem fedProxRoundLocal_layer_norm_sub_le
    {Q N D E K Ξ : ℕ} {L_seq : MultiLayerSSMWeights Q N D → SeqPair D → ℝ} {η μ G : ℝ}
    (hη : 0 < η) (hμ : 0 < μ) (hημ : η * μ ≤ 1)
    {W_r : MultiLayerSSMWeights Q N D} {ω : RoundSample D E K Ξ} {e : ℕ} (he : e ≤ E)
    {k : Fin K} (q : Fin Q)
    (hb : ∀ e' (he' : e' < e), ‖miniBatchGrad L_seq (fedProxRoundLocal L_seq η μ W_r ω e' k)
      (ω ⟨e', he'.trans_le he⟩ k)‖ ≤ G) :
    ‖(fedProxRoundLocal L_seq η μ W_r ω e k).ofLp q - W_r.ofLp q‖ ≤
      (G / μ) * (1 - (1 - η * μ) ^ e) := by
  induction e with
  | zero => simp
  | succ e ih =>
    have heE : e < E := Nat.lt_of_succ_le he
    have hprev := ih heE.le fun e' he' ↦ hb e' (Nat.lt_succ_of_lt he')
    set W_cur := fedProxRoundLocal L_seq η μ W_r ω e k
    set g_cur := miniBatchGrad L_seq W_cur (ω ⟨e, heE⟩ k)
    have hstep : (fedProxRoundLocal L_seq η μ W_r ω (e + 1) k).ofLp q - W_r.ofLp q =
        (1 - η * μ) • (W_cur.ofLp q - W_r.ofLp q) - η • g_cur.ofLp q := by
      rw [fedProxRoundLocal_succ_of_lt L_seq η μ W_r ω heE k]; ext idx
      change W_cur.ofLp q idx -
          η * (g_cur.ofLp q idx + μ * (W_cur.ofLp q idx - W_r.ofLp q idx)) - W_r.ofLp q idx =
        (1 - η * μ) * (W_cur.ofLp q idx - W_r.ofLp q idx) - η * g_cur.ofLp q idx
      ring
    have hg_q : ‖g_cur.ofLp q‖ ≤ G :=
      (PiLp.norm_apply_le g_cur q).trans (hb e (Nat.lt_succ_self e))
    rw [hstep]
    calc ‖(1 - η * μ) • (W_cur.ofLp q - W_r.ofLp q) - η • g_cur.ofLp q‖
      _ ≤ (1 - η * μ) * ‖W_cur.ofLp q - W_r.ofLp q‖ + η * ‖g_cur.ofLp q‖ := by
        refine (norm_sub_le _ _).trans_eq ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hη.le]
      _ ≤ (1 - η * μ) * ((G / μ) * (1 - (1 - η * μ) ^ e)) + η * G :=
        add_le_add (mul_le_mul_of_nonneg_left hprev (by linarith))
          (mul_le_mul_of_nonneg_left hg_q hη.le)
      _ = (G / μ) * (1 - (1 - η * μ) ^ (e + 1)) := by field_simp [hμ.ne']; ring

/-- Almost-sure layerwise proximal iterate contraction and reduced-neighborhood containment for
depth-`Q` selective SSM FedProx trajectories (`\label{thm:multilayer_fedprox_ssm_convergence}`,
`appendix.tex` lines 2526–2546). -/
theorem multilayer_fedprox_ssm_trajectory_contraction {Q N D T E K Ξ : ℕ}
    {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin K, p k = 1)
    {P : Fin K → Measure (SeqPair D)} [∀ k, IsProbabilityMeasure (P k)]
    {Z : Set (SeqPair D)} (hZ : ∀ k, P k Zᶜ = 0)
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {W0 : MultiLayerSSMWeights Q N D} {η μ L_ell H_ell : ℝ}
    {R_vec γ δ M_Delta M_B M_C M_A L_x : Fin Q → ℝ}
    (hΞ : 1 ≤ Ξ) (hη : 0 < η) (hμ : 0 < μ) (hημ : η * μ ≤ 1)
    (hR : ∀ q, 0 < R_vec q) (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q)
    (hTraj : ∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T,
      let W_r := fedProxGlobal p (multiLayerSeqLoss ell) η μ W0 ω r.val
      (∀ e ≤ E, ∀ k : Fin K,
        fedProxLocal p (multiLayerSeqLoss ell) η μ W0 ω r e k ∈ multiLayerNeighborhood W_r R_vec) ∧
      multiLayerNeighborhood W_r R_vec ⊆ multiLayerStabilitySet Q N D γ δ Z ∧
      (∀ q : Fin Q, (wDelta (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_Delta q) ∧
      (∀ q : Fin Q, (wB (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_B q) ∧
      (∀ q : Fin Q, (wC (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_C q) ∧
      (∀ q : Fin Q, ‖vecA (W_r.ofLp q)‖ + R_vec q ≤ M_A q) ∧
      (∀ W ∈ multiLayerNeighborhood W_r R_vec, LayerTokenNormLe Z W L_x) ∧
      (∀ W ∈ multiLayerNeighborhood W_r R_vec, MultiLayerLossRegularity ell Z W L_ell H_ell)) :
    let G_R := multiLayerGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x γ δ
    let R_mu_vec := multiLayerFedProxRadius R_vec G_R μ η E
    ∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T,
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
      multiLayerNeighborhood W_r R_vec ⊆ multiLayerStabilitySet Q N D γ δ Z := by
  intro G_R R_mu_vec
  filter_upwards [hTraj, ae_trajectoryMeasure_mem hZ] with ω hω hωZ r
  rcases hω r with ⟨hLocR, hStab, hMD, hMB, hMC, hMA, hIn, hLoss⟩
  set W_r := fedProxGlobal p (multiLayerSeqLoss ell) η μ W0 ω r.val
  have hWr_mem : W_r ∈ multiLayerNeighborhood W_r R_vec :=
    mem_multiLayerNeighborhood_iff.mpr fun q ↦ by simp [(hR q).le]
  have hGR_nn : 0 ≤ G_R := multiLayerGradMomentConst_nonneg N D (hLoss W_r hWr_mem).1.le
  have hSeqBdd : ∀ W ∈ multiLayerNeighborhood W_r R_vec, ∀ ξ ∈ Z,
      ‖∇ (fun V ↦ multiLayerSeqLoss ell V ξ) W‖ ≤ G_R := fun _ hW _ hξ ↦
    multilayer_seq_grad_le_gradMomentConst hγ hδ hStab hLoss hIn
      (fun _ hU q ↦ (l2OpNorm_wDelta_le_of_mem_multiLayerNeighborhood hU q).trans (hMD q))
      (fun _ hU q ↦ (l2OpNorm_wB_le_of_mem_multiLayerNeighborhood hU q).trans (hMB q))
      (fun _ hU q ↦ (l2OpNorm_wC_le_of_mem_multiLayerNeighborhood hU q).trans (hMC q))
      (fun _ hU q ↦ (norm_vecA_le_of_mem_multiLayerNeighborhood hU q).trans (hMA q)) hW hξ
  have hStep : ∀ e ≤ E, ∀ k : Fin K, ∀ q : Fin Q,
      ‖(fedProxLocal p (multiLayerSeqLoss ell) η μ W0 ω r e k).ofLp q - W_r.ofLp q‖ ≤
        min (R_vec q) ((G_R / μ) * (1 - (1 - η * μ) ^ e)) ∧
      min (R_vec q) ((G_R / μ) * (1 - (1 - η * μ) ^ e)) ≤ R_mu_vec q := fun e he k q ↦ by
    refine ⟨le_min (hLocR e he k q) ?_, ?_⟩
    · rw [fedProxLocal_def]
      refine fedProxRoundLocal_layer_norm_sub_le hη hμ hημ he q fun e' he' ↦
        miniBatchGrad_norm_le hΞ fun i ↦ hSeqBdd _ ?_ _ (hωZ r ⟨e', he'.trans_le he⟩ k i)
      rw [← fedProxLocal_def]; exact hLocR e' (he'.le.trans he) k
    · rw [← multiLayerFedProxRadius_eq_min]
      exact multiLayerFedProxRadius_mono_steps hGR_nn hμ hη.le hημ he q
  have hLocMu : ∀ e ≤ E, ∀ k : Fin K,
      fedProxLocal p (multiLayerSeqLoss ell) η μ W0 ω r e k ∈
        multiLayerNeighborhood W_r R_mu_vec :=
    fun e he k q ↦ (hStep e he k q).1.trans (hStep e he k q).2
  refine ⟨hStep, hLocMu, ?_, multiLayerNeighborhood_subset_of_le W_r
    (multiLayerFedProxRadius_le_left R_vec G_R μ η E), hStab⟩
  rw [fedProxGlobal_succ_of_lt p (multiLayerSeqLoss ell) η μ W0 ω r.isLt, fedProxRoundAgg_def]
  refine (convex_multiLayerNeighborhood W_r R_mu_vec).sum_mem (fun k _ ↦ hp_nn k) hp_sum
    fun k _ ↦ ?_
  rw [← fedProxLocal_def]; exact hLocMu E le_rfl k

/-- Architecture-aware nonconvex full-participation FedProx stationarity and layerwise contraction
theorem for depth-`Q` selective state space models
(`\label{thm:multilayer_fedprox_ssm_convergence}`, `appendix.tex` lines 2408–2571). -/
theorem multilayer_fedprox_ssm_convergence {Q N D T E K Ξ : ℕ}
    {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin K, p k = 1)
    {P : Fin K → Measure (SeqPair D)} [∀ k, IsProbabilityMeasure (P k)]
    {Z : Set (SeqPair D)} (hZ : ∀ k, P k Zᶜ = 0)
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {L_client : Fin K → MultiLayerSSMWeights Q N D → ℝ}
    {W0 : MultiLayerSSMWeights Q N D} {f_star η μ L_ell H_ell : ℝ}
    {R_vec γ δ M_Delta M_B M_C M_A L_x : Fin Q → ℝ}
    (hT : 1 ≤ T) (hE : 1 ≤ E) (hΞ : 1 ≤ Ξ) (hη : 0 < η) (hμ : 0 < μ) (hημ : η * μ ≤ 1)
    (hR : ∀ q, 0 < R_vec q) (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q)
    (hf_low : ∀ W : MultiLayerSSMWeights Q N D, f_star ≤ federatedGlobalObj p L_client W)
    (hTraj : ∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T,
      let W_r := fedProxGlobal p (multiLayerSeqLoss ell) η μ W0 ω r.val
      (∀ e ≤ E, ∀ k : Fin K,
        fedProxLocal p (multiLayerSeqLoss ell) η μ W0 ω r e k ∈ multiLayerNeighborhood W_r R_vec) ∧
      multiLayerNeighborhood W_r R_vec ⊆ multiLayerStabilitySet Q N D γ δ Z ∧
      (∀ q : Fin Q, (wDelta (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_Delta q) ∧
      (∀ q : Fin Q, (wB (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_B q) ∧
      (∀ q : Fin Q, (wC (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_C q) ∧
      (∀ q : Fin Q, ‖vecA (W_r.ofLp q)‖ + R_vec q ≤ M_A q) ∧
      (∀ W ∈ multiLayerNeighborhood W_r R_vec, LayerTokenNormLe Z W L_x) ∧
      (∀ W ∈ multiLayerNeighborhood W_r R_vec, MultiLayerLossRegularity ell Z W L_ell H_ell) ∧
      (∀ k : Fin K, UnbiasedGradOn (multiLayerSeqLoss ell) (P k) (L_client k)
        (multiLayerNeighborhood W_r R_vec))) :
    let G_R := multiLayerGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x γ δ
    let R_mu_vec := multiLayerFedProxRadius R_vec G_R μ η E
    let M_Delta_mu := multiLayerFedProxReducedEnv M_Delta R_vec R_mu_vec
    let M_B_mu := multiLayerFedProxReducedEnv M_B R_vec R_mu_vec
    let M_C_mu := multiLayerFedProxReducedEnv M_C R_vec R_mu_vec
    let M_A_mu := multiLayerFedProxReducedEnv M_A R_vec R_mu_vec
    let L_ssm_mu := multiLayerSmoothConst N D M_Delta_mu M_B_mu M_C_mu M_A_mu L_ell H_ell L_x γ δ
    let L_prox_mu :=
      multiLayerProxSmoothConst N D M_Delta_mu M_B_mu M_C_mu M_A_mu L_ell H_ell L_x γ δ μ
    let G_ssm_mu := multiLayerGradMomentConst N D M_Delta_mu M_B_mu M_C_mu M_A_mu L_ell L_x γ δ
    η * (E : ℝ) * L_ssm_mu ≤ 1 / 2 → 12 * η ^ 2 * L_prox_mu ^ 2 * (E : ℝ) * ((E : ℝ) - 1) ≤ 1 →
    (∀ r : Fin T, Integrable (fun ω ↦ ‖∇ (federatedGlobalObj p L_client)
      (fedProxGlobal p (multiLayerSeqLoss ell) η μ W0 ω r.val)‖ ^ 2) (trajectoryMeasure T E Ξ P)) ∧
    (1 / (T : ℝ)) * ∑ r : Fin T, ∫ ω, ‖∇ (federatedGlobalObj p L_client)
      (fedProxGlobal p (multiLayerSeqLoss ell) η μ W0 ω r.val)‖ ^ 2 ∂trajectoryMeasure T E Ξ P ≤
      3 * (federatedGlobalObj p L_client W0 - f_star) / (η * (E : ℝ) * (T : ℝ)) +
      3 * η * L_ssm_mu * G_ssm_mu ^ 2 / (Ξ : ℝ) * (∑ k : Fin K, p k ^ 2) +
      3 * η ^ 2 * L_prox_mu ^ 2 * ((E : ℝ) - 1) * G_ssm_mu ^ 2 / (Ξ : ℝ) +
      24 * η ^ 2 * L_prox_mu ^ 2 * (E : ℝ) * ((E : ℝ) - 1) * G_ssm_mu ^ 2 *
        heterogeneityTV p P ∧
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
  intro G_R R_mu_vec M_Delta_mu M_B_mu M_C_mu M_A_mu L_ssm_mu L_prox_mu G_ssm_mu hη_step1 hη_step2
  have hProb : IsProbabilityMeasure (trajectoryMeasure T E Ξ P) :=
    isProbabilityMeasure_trajectoryMeasure T E Ξ P
  have hContr := multilayer_fedprox_ssm_trajectory_contraction hp_nn hp_sum hZ hΞ hη hμ hημ
    hR hγ hδ (hTraj.mono fun _ hω r ↦ ⟨(hω r).1, (hω r).2.1, (hω r).2.2.1, (hω r).2.2.2.1,
      (hω r).2.2.2.2.1, (hω r).2.2.2.2.2.1, (hω r).2.2.2.2.2.2.1, (hω r).2.2.2.2.2.2.2.1⟩)
  let B_set := mlBroadcastSet P Z ell L_client R_vec γ δ M_Delta M_B M_C M_A L_x L_ell H_ell
  let S_nbhd : MultiLayerSSMWeights Q N D → Set (MultiLayerSSMWeights Q N D) :=
    fun W_r ↦ multiLayerNeighborhood W_r R_mu_vec
  obtain ⟨ω₀, hω₀⟩ := hTraj.exists
  obtain ⟨hContGrad, hR_MD, hR_MB, hR_MC, hR_MA, hLx0, hLell0, hHell0, _, hGR_nn⟩ :=
    mlBroadcastSet_props (fun q ↦ (hR q).le) hγ hδ
      (W_ref := fedProxGlobal p (multiLayerSeqLoss ell) η μ W0 ω₀ 0) (hω₀ ⟨0, hT⟩).2
  have hRmu_nn : ∀ q, 0 ≤ R_mu_vec q := fun q ↦
    multiLayerFedProxRadius_nonneg (hR q).le hGR_nn hμ hη.le hημ E
  have hRmu_le : ∀ q, R_mu_vec q ≤ R_vec q := multiLayerFedProxRadius_le_left R_vec G_R μ η E
  have hLmu_nn : 0 ≤ L_ssm_mu := multiLayerSmoothConst_nonneg N D
    (fun q ↦ multiLayerFedProxReducedEnv_nonneg (hR_MD q) (hRmu_nn q))
    (fun q ↦ multiLayerFedProxReducedEnv_nonneg (hR_MB q) (hRmu_nn q))
    (fun q ↦ multiLayerFedProxReducedEnv_nonneg (hR_MC q) (hRmu_nn q))
    (fun q ↦ multiLayerFedProxReducedEnv_nonneg (hR_MA q) (hRmu_nn q)) hLell0 hHell0 hLx0 hγ hδ
  have hGmu_nn : 0 ≤ G_ssm_mu := multiLayerGradMomentConst_nonneg N D hLell0
  have hSub : ∀ W_r : MultiLayerSSMWeights Q N D,
      multiLayerNeighborhood W_r R_mu_vec ⊆ multiLayerNeighborhood W_r R_vec :=
    fun W_r ↦ multiLayerNeighborhood_subset_of_le W_r hRmu_le
  have hTraj_mu : ∀ᵐ ω ∂trajectoryMeasure T E Ξ P, ∀ r : Fin T,
      fedProxGlobal p (multiLayerSeqLoss ell) η μ W0 ω r.val ∈ B_set ∧
      ∀ e ≤ E, ∀ k : Fin K, fedProxLocal p (multiLayerSeqLoss ell) η μ W0 ω r e k ∈
        S_nbhd (fedProxGlobal p (multiLayerSeqLoss ell) η μ W0 ω r.val) := by
    filter_upwards [hTraj, hContr] with ω hω hc r; exact ⟨(hω r).2, (hc r).2.1⟩
  have hLprox_eq : L_ssm_mu + μ = L_prox_mu :=
    (multiLayerProxSmoothConst_def N D M_Delta_mu M_B_mu M_C_mu M_A_mu L_ell H_ell L_x γ δ μ).symm
  have hEngine := hilbert_fedprox_ssm_stationarity_bound S_nbhd B_set W0 f_star
    hT hE hΞ hp_nn hp_sum hZ hContGrad
    (fun _ ↦ mem_multiLayerNeighborhood_iff.mpr fun q ↦ by simp [hRmu_nn q])
    (fun W_r ↦ convex_multiLayerNeighborhood W_r R_mu_vec)
    (fun _ _ hV ↦ norm_sub_le_sqrt_sum_of_mem_multiLayerNeighborhood hV)
    hf_low hLmu_nn hη (fun W_r hB k _ hU ↦ hB.2.2.2.2.2.2.2 k _ (hSub W_r hU))
    (fun W_r ⟨hStab, hMD, hMB, hMC, hMA, hIn, hLoss, hUnb⟩ k _ hU₁ _ hU₂ ↦
      multilayer_local_smoothness hγ hδ ((hSub W_r).trans hStab)
        (fun _ hW ↦ hLoss _ (hSub W_r hW)) (fun _ hW ↦ hIn _ (hSub W_r hW))
        (fun _ hW q ↦ l2OpNorm_wDelta_le_multiLayerFedProxReducedEnv (hMD q) hW)
        (fun _ hW q ↦ l2OpNorm_wB_le_multiLayerFedProxReducedEnv (hMB q) hW)
        (fun _ hW q ↦ l2OpNorm_wC_le_multiLayerFedProxReducedEnv (hMC q) hW)
        (fun _ hW q ↦ norm_vecA_le_multiLayerFedProxReducedEnv (hMA q) hW)
        (hZ k) (fun _ hW ↦ hUnb k _ (hSub W_r hW)) hU₁ hU₂) hGmu_nn hμ.le
    (fun W_r ⟨hStab, hMD, hMB, hMC, hMA, hIn, hLoss, _⟩ _ hU _ hξ ↦
      multilayer_seq_grad_le_gradMomentConst hγ hδ ((hSub W_r).trans hStab)
        (fun _ hW ↦ hLoss _ (hSub W_r hW)) (fun _ hW ↦ hIn _ (hSub W_r hW))
        (fun _ hW q ↦ l2OpNorm_wDelta_le_multiLayerFedProxReducedEnv (hMD q) hW)
        (fun _ hW q ↦ l2OpNorm_wB_le_multiLayerFedProxReducedEnv (hMB q) hW)
        (fun _ hW q ↦ l2OpNorm_wC_le_multiLayerFedProxReducedEnv (hMC q) hW)
        (fun _ hW q ↦ norm_vecA_le_multiLayerFedProxReducedEnv (hMA q) hW) hU hξ)
    hη_step1 (by rwa [hLprox_eq]) hTraj_mu
  rw [hLprox_eq] at hEngine
  exact ⟨hEngine.1, hEngine.2, hContr⟩

/-! ### One-Local-Step (`E = 1`) Distributed Learning Convergence Bounds -/

/-- One-local-step (`E = 1`) full-participation FedAvg stationarity bound for single-layer
selective SSMs under `η L_{SSM,R} ≤ 1 / 2` (`\label{cor:supp_one_local_step}`,
`appendix.tex` lines 2850–2855). -/
theorem single_layer_one_step_fedavg_convergence {N D T K Ξ : ℕ}
    {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin K, p k = 1)
    {P : Fin K → Measure (SeqPair D)} [∀ k, IsProbabilityMeasure (P k)]
    {Z : Set (SeqPair D)} (hZ : ∀ k, P k Zᶜ = 0)
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {L_client : Fin K → SSMWeights N D → ℝ}
    {W0 : SSMWeights N D} {f_star η R γ δ M_Delta M_B M_C M_A L_ell H_ell L_x : ℝ}
    (hT : 1 ≤ T) (hΞ : 1 ≤ Ξ) (hη : 0 < η) (hR : 0 < R) (hγ : 0 < γ) (hδ : 0 < δ)
    (hf_low : ∀ W : SSMWeights N D, f_star ≤ federatedGlobalObj p L_client W)
    (hIn : SeqTokenNormLe Z L_x)
    (hTraj : ∀ᵐ ω ∂trajectoryMeasure T 1 Ξ P, ∀ r : Fin T,
      let W_r := fedAvgGlobal p (ssmSeqLoss ell) η W0 ω r.val
      (∀ e ≤ 1, ∀ k : Fin K,
        fedAvgLocal p (ssmSeqLoss ell) η W0 ω r e k ∈ localNeighborhood W_r R) ∧
      localNeighborhood W_r R ⊆ ssmStabilitySet N D γ δ Z ∧
      (wDelta W_r).l2OpNorm + R ≤ M_Delta ∧ (wB W_r).l2OpNorm + R ≤ M_B ∧
      (wC W_r).l2OpNorm + R ≤ M_C ∧ ‖vecA W_r‖ + R ≤ M_A ∧
      (∀ W ∈ localNeighborhood W_r R, SingleLayerLossRegularity ell Z W L_ell H_ell) ∧
      (∀ k : Fin K, UnbiasedGradOn (ssmSeqLoss ell) (P k) (L_client k) (localNeighborhood W_r R)))
    (hη_step : η *
      ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x (Real.exp (-γ * δ)) ≤ 1 / 2) :
    let ρ := Real.exp (-γ * δ)
    let L_ssm := ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ
    let G_ssm := ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x ρ
    (∀ r : Fin T, Integrable (fun ω ↦ ‖∇ (federatedGlobalObj p L_client)
      (fedAvgGlobal p (ssmSeqLoss ell) η W0 ω r.val)‖ ^ 2) (trajectoryMeasure T 1 Ξ P)) ∧
    (1 / (T : ℝ)) * ∑ r : Fin T, ∫ ω, ‖∇ (federatedGlobalObj p L_client)
      (fedAvgGlobal p (ssmSeqLoss ell) η W0 ω r.val)‖ ^ 2 ∂trajectoryMeasure T 1 Ξ P ≤
      4 * (federatedGlobalObj p L_client W0 - f_star) / (η * (T : ℝ)) +
      4 * η * L_ssm * G_ssm ^ 2 * (∑ k : Fin K, p k ^ 2) / (Ξ : ℝ) := by
  have hres := fedavg_ssm_convergence hp_nn hp_sum hZ hT le_rfl hΞ hη hR hγ hδ hf_low hIn hTraj
    (by simpa using hη_step) (by norm_num)
  exact ⟨hres.1, hres.2.trans_eq (by push_cast; ring)⟩

/-- One-local-step (`E = 1`) full-participation FedProx stationarity bound for single-layer
selective SSMs under `η L_{SSM,R} ≤ 1 / 2`, valid for arbitrary proximal weight `μ : ℝ` (in
particular every `μ > 0`) with no restriction on `η μ` (`\label{cor:supp_one_local_step}`,
`appendix.tex` lines 2862–2872). -/
theorem single_layer_one_step_fedprox_convergence {N D T K Ξ : ℕ}
    {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin K, p k = 1)
    {P : Fin K → Measure (SeqPair D)} [∀ k, IsProbabilityMeasure (P k)]
    {Z : Set (SeqPair D)} (hZ : ∀ k, P k Zᶜ = 0)
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {L_client : Fin K → SSMWeights N D → ℝ}
    {W0 : SSMWeights N D} {f_star η μ R γ δ M_Delta M_B M_C M_A L_ell H_ell L_x : ℝ}
    (hT : 1 ≤ T) (hΞ : 1 ≤ Ξ) (hη : 0 < η) (hR : 0 < R) (hγ : 0 < γ) (hδ : 0 < δ)
    (hf_low : ∀ W : SSMWeights N D, f_star ≤ federatedGlobalObj p L_client W)
    (hIn : SeqTokenNormLe Z L_x)
    (hTraj : ∀ᵐ ω ∂trajectoryMeasure T 1 Ξ P, ∀ r : Fin T,
      let W_r := fedProxGlobal p (ssmSeqLoss ell) η μ W0 ω r.val
      (∀ e ≤ 1, ∀ k : Fin K,
        fedProxLocal p (ssmSeqLoss ell) η μ W0 ω r e k ∈ localNeighborhood W_r R) ∧
      localNeighborhood W_r R ⊆ ssmStabilitySet N D γ δ Z ∧
      (wDelta W_r).l2OpNorm + R ≤ M_Delta ∧ (wB W_r).l2OpNorm + R ≤ M_B ∧
      (wC W_r).l2OpNorm + R ≤ M_C ∧ ‖vecA W_r‖ + R ≤ M_A ∧
      (∀ W ∈ localNeighborhood W_r R, SingleLayerLossRegularity ell Z W L_ell H_ell) ∧
      (∀ k : Fin K, UnbiasedGradOn (ssmSeqLoss ell) (P k) (L_client k) (localNeighborhood W_r R)))
    (hη_step : η *
      ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x (Real.exp (-γ * δ)) ≤ 1 / 2) :
    let ρ := Real.exp (-γ * δ)
    let L_ssm := ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ
    let G_ssm := ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x ρ
    (∀ r : Fin T, Integrable (fun ω ↦ ‖∇ (federatedGlobalObj p L_client)
      (fedProxGlobal p (ssmSeqLoss ell) η μ W0 ω r.val)‖ ^ 2) (trajectoryMeasure T 1 Ξ P)) ∧
    (1 / (T : ℝ)) * ∑ r : Fin T, ∫ ω, ‖∇ (federatedGlobalObj p L_client)
      (fedProxGlobal p (ssmSeqLoss ell) η μ W0 ω r.val)‖ ^ 2 ∂trajectoryMeasure T 1 Ξ P ≤
      4 * (federatedGlobalObj p L_client W0 - f_star) / (η * (T : ℝ)) +
      4 * η * L_ssm * G_ssm ^ 2 * (∑ k : Fin K, p k ^ 2) / (Ξ : ℝ) := by
  have hres := single_layer_one_step_fedavg_convergence hp_nn hp_sum hZ hT hΞ hη hR hγ hδ hf_low
    hIn (hTraj.mono fun ω hω r ↦ by
      simpa only [fedProxGlobal_one_step_eq_fedAvg, fedProxLocal_one_step_eq_fedAvg] using hω r)
    hη_step
  simpa only [fedProxGlobal_one_step_eq_fedAvg] using hres

/-- One-local-step (`E = 1`) full-participation FedAvg stationarity bound for depth-`Q` selective
SSMs under `η L_{SSM,R_Q}^{(Q)} ≤ 1 / 2` (`\label{cor:supp_one_local_step}`,
`appendix.tex` lines 2857–2860). -/
theorem multilayer_one_step_fedavg_convergence {Q N D T K Ξ : ℕ}
    {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin K, p k = 1)
    {P : Fin K → Measure (SeqPair D)} [∀ k, IsProbabilityMeasure (P k)]
    {Z : Set (SeqPair D)} (hZ : ∀ k, P k Zᶜ = 0)
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {L_client : Fin K → MultiLayerSSMWeights Q N D → ℝ}
    {W0 : MultiLayerSSMWeights Q N D} {f_star η L_ell H_ell : ℝ}
    {R_vec γ δ M_Delta M_B M_C M_A L_x : Fin Q → ℝ}
    (hT : 1 ≤ T) (hΞ : 1 ≤ Ξ) (hη : 0 < η)
    (hR : ∀ q, 0 < R_vec q) (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q)
    (hf_low : ∀ W : MultiLayerSSMWeights Q N D, f_star ≤ federatedGlobalObj p L_client W)
    (hTraj : ∀ᵐ ω ∂trajectoryMeasure T 1 Ξ P, ∀ r : Fin T,
      let W_r := fedAvgGlobal p (multiLayerSeqLoss ell) η W0 ω r.val
      (∀ e ≤ 1, ∀ k : Fin K,
        fedAvgLocal p (multiLayerSeqLoss ell) η W0 ω r e k ∈ multiLayerNeighborhood W_r R_vec) ∧
      multiLayerNeighborhood W_r R_vec ⊆ multiLayerStabilitySet Q N D γ δ Z ∧
      (∀ q : Fin Q, (wDelta (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_Delta q) ∧
      (∀ q : Fin Q, (wB (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_B q) ∧
      (∀ q : Fin Q, (wC (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_C q) ∧
      (∀ q : Fin Q, ‖vecA (W_r.ofLp q)‖ + R_vec q ≤ M_A q) ∧
      (∀ W ∈ multiLayerNeighborhood W_r R_vec, LayerTokenNormLe Z W L_x) ∧
      (∀ W ∈ multiLayerNeighborhood W_r R_vec, MultiLayerLossRegularity ell Z W L_ell H_ell) ∧
      (∀ k : Fin K, UnbiasedGradOn (multiLayerSeqLoss ell) (P k) (L_client k)
        (multiLayerNeighborhood W_r R_vec)))
    (hη_step : η * multiLayerSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x γ δ ≤ 1 / 2) :
    let L_ssm := multiLayerSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x γ δ
    let G_ssm := multiLayerGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x γ δ
    (∀ r : Fin T, Integrable (fun ω ↦ ‖∇ (federatedGlobalObj p L_client)
      (fedAvgGlobal p (multiLayerSeqLoss ell) η W0 ω r.val)‖ ^ 2) (trajectoryMeasure T 1 Ξ P)) ∧
    (1 / (T : ℝ)) * ∑ r : Fin T, ∫ ω, ‖∇ (federatedGlobalObj p L_client)
      (fedAvgGlobal p (multiLayerSeqLoss ell) η W0 ω r.val)‖ ^ 2 ∂trajectoryMeasure T 1 Ξ P ≤
      4 * (federatedGlobalObj p L_client W0 - f_star) / (η * (T : ℝ)) +
      4 * η * L_ssm * G_ssm ^ 2 * (∑ k : Fin K, p k ^ 2) / (Ξ : ℝ) := by
  have hres := multilayer_fedavg_ssm_convergence hp_nn hp_sum hZ hT le_rfl hΞ hη hR hγ hδ
    hf_low hTraj (by simpa using hη_step) (by norm_num)
  exact ⟨hres.1, hres.2.trans_eq (by push_cast; ring)⟩

/-- One-local-step (`E = 1`) full-participation FedProx stationarity bound for depth-`Q` selective
SSMs under `η L_{SSM,R_Q}^{(Q)} ≤ 1 / 2`, valid for arbitrary proximal weight `μ : ℝ` (in
particular every `μ > 0`) with no restriction on `η μ` (`\label{cor:supp_one_local_step}`,
`appendix.tex` lines 2862–2872). -/
theorem multilayer_one_step_fedprox_convergence {Q N D T K Ξ : ℕ}
    {p : Fin K → ℝ} (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k : Fin K, p k = 1)
    {P : Fin K → Measure (SeqPair D)} [∀ k, IsProbabilityMeasure (P k)]
    {Z : Set (SeqPair D)} (hZ : ∀ k, P k Zᶜ = 0)
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {L_client : Fin K → MultiLayerSSMWeights Q N D → ℝ}
    {W0 : MultiLayerSSMWeights Q N D} {f_star η μ L_ell H_ell : ℝ}
    {R_vec γ δ M_Delta M_B M_C M_A L_x : Fin Q → ℝ}
    (hT : 1 ≤ T) (hΞ : 1 ≤ Ξ) (hη : 0 < η)
    (hR : ∀ q, 0 < R_vec q) (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q)
    (hf_low : ∀ W : MultiLayerSSMWeights Q N D, f_star ≤ federatedGlobalObj p L_client W)
    (hTraj : ∀ᵐ ω ∂trajectoryMeasure T 1 Ξ P, ∀ r : Fin T,
      let W_r := fedProxGlobal p (multiLayerSeqLoss ell) η μ W0 ω r.val
      (∀ e ≤ 1, ∀ k : Fin K,
        fedProxLocal p (multiLayerSeqLoss ell) η μ W0 ω r e k ∈ multiLayerNeighborhood W_r R_vec) ∧
      multiLayerNeighborhood W_r R_vec ⊆ multiLayerStabilitySet Q N D γ δ Z ∧
      (∀ q : Fin Q, (wDelta (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_Delta q) ∧
      (∀ q : Fin Q, (wB (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_B q) ∧
      (∀ q : Fin Q, (wC (W_r.ofLp q)).l2OpNorm + R_vec q ≤ M_C q) ∧
      (∀ q : Fin Q, ‖vecA (W_r.ofLp q)‖ + R_vec q ≤ M_A q) ∧
      (∀ W ∈ multiLayerNeighborhood W_r R_vec, LayerTokenNormLe Z W L_x) ∧
      (∀ W ∈ multiLayerNeighborhood W_r R_vec, MultiLayerLossRegularity ell Z W L_ell H_ell) ∧
      (∀ k : Fin K, UnbiasedGradOn (multiLayerSeqLoss ell) (P k) (L_client k)
        (multiLayerNeighborhood W_r R_vec)))
    (hη_step : η * multiLayerSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x γ δ ≤ 1 / 2) :
    let L_ssm := multiLayerSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x γ δ
    let G_ssm := multiLayerGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x γ δ
    (∀ r : Fin T, Integrable (fun ω ↦ ‖∇ (federatedGlobalObj p L_client)
      (fedProxGlobal p (multiLayerSeqLoss ell) η μ W0 ω r.val)‖ ^ 2) (trajectoryMeasure T 1 Ξ P)) ∧
    (1 / (T : ℝ)) * ∑ r : Fin T, ∫ ω, ‖∇ (federatedGlobalObj p L_client)
      (fedProxGlobal p (multiLayerSeqLoss ell) η μ W0 ω r.val)‖ ^ 2 ∂trajectoryMeasure T 1 Ξ P ≤
      4 * (federatedGlobalObj p L_client W0 - f_star) / (η * (T : ℝ)) +
      4 * η * L_ssm * G_ssm ^ 2 * (∑ k : Fin K, p k ^ 2) / (Ξ : ℝ) := by
  have hres := multilayer_one_step_fedavg_convergence hp_nn hp_sum hZ hT hΞ hη hR hγ hδ
    hf_low (hTraj.mono fun ω hω r ↦ by
      simpa only [fedProxGlobal_one_step_eq_fedAvg, fedProxLocal_one_step_eq_fedAvg] using hω r)
    hη_step
  simpa only [fedProxGlobal_one_step_eq_fedAvg] using hres

end Papers.arxiv_2610_02659
