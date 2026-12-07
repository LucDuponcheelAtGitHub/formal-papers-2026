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
public import Papers.arxiv_2610_02659.SingleLayerGradient
public import Papers.arxiv_2610_02659.MultiLayerGradient

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.arxiv_2610_02659.SingleLayerSmoothness

/-!
# Multi-Layer Selective SSM Parameter Envelopes and Sensitivity Recursions

Layerwise parameter envelopes `M_{K_Δ,q}`, `M_{K_B,q}`, `M_{K_W,q}`, `H_{R_q}`, `J_{R_q}`,
`M_{Λ_x,q}`, `M_{κ,q}`, first- and second-order sensitivity recursions `Θ_m`, `𝓔_q`, `Ω_m`,
and smoothness/moment/variance/heterogeneity constants `L_{SSM,R_Q}^{(Q)}`, `G_{SSM,R_Q}^{(Q)}`,
`(σ_{SSM,R_Q,Ξ}^{(Q)})²`, `(Γ_{SSM,R_Q}^{(Q)})²` for depth-`Q` selective SSMs
(`arXiv:2610.02659v2`, `appendix.tex` lines 1761–2280), proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_02659.mlEnvMKDelta`, `mlEnvMKB`, `mlEnvMKW`, `mlEnvHR`, `mlEnvJR`,
  `mlEnvLambdaX`, `mlEnvKappa`: layerwise deterministic parameter envelopes.
- `Papers.arxiv_2610_02659.mlTheta`, `mlForcingE`, `mlOmega`: first-order output sensitivity
  recursion `Θ_m`, second-order state forcing term `𝓔_q`, and second-order output sensitivity
  recursion `Ω_m`.
- `Papers.arxiv_2610_02659.multiLayerSmoothConst`, `multiLayerGradMomentConst`,
  `multiLayerSigmaSq`, `multiLayerGammaSq`: multi-layer smoothness, second-moment, mini-batch
  variance, and client heterogeneity constants, together with nonnegativity, monotonicity, and
  sum-product expansion lemmas.

## Source correspondence

Formalizes `arXiv:2610.02659v2`, `appendix.tex`:
- `\label{eq:multi_layer_parameter_envelopes}`, `\label{eq:multi_layer_M_kappa}`.
- `\label{eq:Theta_Q_def_lemma}`,
  `\label{eq:lem_multilayer_second_sensitivity_recursion}`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2610_02659
open Filter MeasureTheory Metric Set
open scoped ENNReal Gradient Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

/-! ### Multi-Layer Envelopes, Recursions `Θ_q, 𝓔_q, Ω_q`, and Smoothness/Moment Constants -/

/-- Layer-`q` time-scale envelope `M_{K_Δ,q}`. -/
def mlEnvMKDelta (D : ℕ) {Q : ℕ} (M_Delta L_x : Fin Q → ℝ) (q : Fin Q) : ℝ :=
  envMKDelta D (M_Delta q) (L_x q)
/-- Layer-`q` input-projection envelope `M_{K_B,q}`. -/
def mlEnvMKB {Q : ℕ} (M_B L_x : Fin Q → ℝ) (q : Fin Q) : ℝ := envMKB (M_B q) (L_x q)
/-- Layer-`q` hidden-state sensitivity envelope `M_{K_W,q}`. -/
def mlEnvMKW (N D : ℕ) {Q : ℕ} (M_Delta M_B M_A L_x γ δ : Fin Q → ℝ) (q : Fin Q) : ℝ :=
  envMKW N D (M_Delta q) (M_B q) (M_A q) (L_x q) (mlRho γ δ q)
/-- Layer-`q` hidden-state Frobenius envelope `H_{R_q}`. -/
def mlEnvHR (N D : ℕ) {Q : ℕ} (M_Delta M_B L_x γ δ : Fin Q → ℝ) (q : Fin Q) : ℝ :=
  envHR N D (M_Delta q) (M_B q) (L_x q) (mlRho γ δ q)
/-- Layer-`q` state-Jacobian envelope `J_{R_q}`. -/
def mlEnvJR (N D : ℕ) {Q : ℕ} (M_Delta M_B M_A L_x γ δ : Fin Q → ℝ) (q : Fin Q) : ℝ :=
  envJR N D (M_Delta q) (M_B q) (M_A q) (L_x q) (mlRho γ δ q)
/-- Layer-`q` token-sensitivity envelope `M_{Λ_x,q}`. -/
def mlEnvLambdaX (N D : ℕ) {Q : ℕ} (M_Delta M_B M_A L_x γ δ : Fin Q → ℝ) (q : Fin Q) : ℝ :=
  mlRho γ δ q * M_A q * M_Delta q * mlEnvHR N D M_Delta M_B L_x γ δ q +
    M_B q * L_x q * (2 * mlEnvMKDelta D M_Delta L_x q + L_x q * M_Delta q)
/-- Layer-`q` input-output sensitivity envelope `M_{κ,q}`. -/
def mlEnvKappa (N D : ℕ) {Q : ℕ} (M_Delta M_B M_C M_A L_x γ δ : Fin Q → ℝ) (q : Fin Q) : ℝ :=
  M_C q * (mlEnvHR N D M_Delta M_B L_x γ δ q +
    L_x q * mlEnvLambdaX N D M_Delta M_B M_A L_x γ δ q / (1 - mlRho γ δ q))
/-- First-order output sensitivity recursion `Θ_m`. -/
def mlTheta (N D : ℕ) {Q : ℕ} (M_Delta M_B M_C M_A L_x γ δ : Fin Q → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
    if hm : m < Q then
      let q : Fin Q := ⟨m, hm⟩
      Real.sqrt ((L_x q) ^ 2 * (mlEnvHR N D M_Delta M_B L_x γ δ q +
          M_C q * mlEnvJR N D M_Delta M_B M_A L_x γ δ q) ^ 2 +
        (mlEnvKappa N D M_Delta M_B M_C M_A L_x γ δ q) ^ 2 *
          (mlTheta N D M_Delta M_B M_C M_A L_x γ δ m) ^ 2)
    else mlTheta N D M_Delta M_B M_C M_A L_x γ δ m
/-- Second-order state forcing term `𝓔_q`. -/
def mlForcingE (N D : ℕ) {Q : ℕ} (M_Delta M_B M_C M_A L_x γ δ : Fin Q → ℝ) (q : Fin Q) : ℝ :=
  let θ := mlTheta N D M_Delta M_B M_C M_A L_x γ δ q.val
  let ρ := mlRho γ δ q; let HR := mlEnvHR N D M_Delta M_B L_x γ δ q
  let JR := mlEnvJR N D M_Delta M_B M_A L_x γ δ q; let MKD := mlEnvMKDelta D M_Delta L_x q
  let MLam := mlEnvLambdaX N D M_Delta M_B M_A L_x γ δ q; let aD := L_x q + M_Delta q * θ
  ρ * HR * ((MKD + M_A q * aD) ^ 2 + 2 * aD + M_A q * ((1 / 4) * aD ^ 2 + 2 * θ)) +
    2 * ρ * (MKD + M_A q * aD) * (JR + MLam * θ / (1 - ρ)) + 2 * θ * MKD * L_x q +
    2 * (L_x q + M_B q * θ) * (L_x q * aD + MKD * θ) +
    M_B q * L_x q * (L_x q * ((1 / 4) * aD ^ 2 + 2 * θ) + 2 * aD * θ)
/-- Second-order output sensitivity recursion `Ω_m`. -/
def mlOmega (N D : ℕ) {Q : ℕ} (M_Delta M_B M_C M_A L_x γ δ : Fin Q → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 =>
    if hm : m < Q then
      let q : Fin Q := ⟨m, hm⟩; let θ := mlTheta N D M_Delta M_B M_C M_A L_x γ δ m
      M_C q * L_x q * mlForcingE N D M_Delta M_B M_C M_A L_x γ δ q / (1 - mlRho γ δ q) +
        2 * (L_x q + M_C q * θ) * (mlEnvJR N D M_Delta M_B M_A L_x γ δ q +
          mlEnvLambdaX N D M_Delta M_B M_A L_x γ δ q * θ / (1 - mlRho γ δ q)) +
        2 * mlEnvHR N D M_Delta M_B L_x γ δ q * θ +
        mlEnvKappa N D M_Delta M_B M_C M_A L_x γ δ q * mlOmega N D M_Delta M_B M_C M_A L_x γ δ m
    else mlOmega N D M_Delta M_B M_C M_A L_x γ δ m
/-- Multi-layer selective SSM smoothness constant `L_{SSM,R_Q}^{(Q)}`. -/
def multiLayerSmoothConst (N D : ℕ) {Q : ℕ} (M_Delta M_B M_C M_A : Fin Q → ℝ)
    (L_ell H_ell : ℝ) (L_x γ δ : Fin Q → ℝ) : ℝ :=
  H_ell * (mlTheta N D M_Delta M_B M_C M_A L_x γ δ Q) ^ 2 +
    L_ell * mlOmega N D M_Delta M_B M_C M_A L_x γ δ Q
/-- Multi-layer selective SSM gradient moment constant `G_{SSM,R_Q}^{(Q)} = L_ℓ Θ_Q`. -/
def multiLayerGradMomentConst (N D : ℕ) {Q : ℕ} (M_Delta M_B M_C M_A : Fin Q → ℝ)
    (L_ell : ℝ) (L_x γ δ : Fin Q → ℝ) : ℝ :=
  L_ell * mlTheta N D M_Delta M_B M_C M_A L_x γ δ Q
/-- Multi-layer mini-batch gradient variance constant `(σ_{SSM,R_Q,Ξ}^{(Q)})²`. -/
def multiLayerSigmaSq {Q N D : ℕ} (Ξ : ℕ)
    (ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (P_k : Measure (SeqPair D)) (L_k : MultiLayerSSMWeights Q N D → ℝ)
    (W_ref : MultiLayerSSMWeights Q N D) (R_vec : Fin Q → ℝ) : ℝ :=
  (1 / (Ξ : ℝ)) * sSup ((fun W ↦ (∫ ξ, ‖∇ (fun V ↦ multiLayerSeqLoss ell V ξ) W‖ ^ 2 ∂P_k) -
    ‖∇ L_k W‖ ^ 2) '' multiLayerNeighborhood W_ref R_vec)
/-- Multi-layer client heterogeneity constant `(Γ_{SSM,R_Q}^{(Q)})²`. -/
def multiLayerGammaSq {Q N D K : ℕ} (p : Fin K → ℝ)
    (L_client : Fin K → MultiLayerSSMWeights Q N D → ℝ)
    (W_ref : MultiLayerSSMWeights Q N D) (R_vec : Fin Q → ℝ) : ℝ :=
  sSup ((fun W ↦ ∑ k : Fin K,
    p k * ‖∇ (L_client k) W - ∇ (federatedGlobalObj p L_client) W‖ ^ 2) ''
    multiLayerNeighborhood W_ref R_vec)

section DefLemmas
variable {Q : ℕ} (N D : ℕ) (M_Delta M_B M_C M_A L_x γ δ : Fin Q → ℝ)
theorem mlEnvMKDelta_def (q : Fin Q) :
    mlEnvMKDelta D M_Delta L_x q = envMKDelta D (M_Delta q) (L_x q) := rfl
theorem mlEnvMKB_def (q : Fin Q) : mlEnvMKB M_B L_x q = envMKB (M_B q) (L_x q) := rfl
theorem mlEnvMKW_def (q : Fin Q) : mlEnvMKW N D M_Delta M_B M_A L_x γ δ q =
    envMKW N D (M_Delta q) (M_B q) (M_A q) (L_x q) (mlRho γ δ q) := rfl
theorem mlEnvHR_def (q : Fin Q) :
    mlEnvHR N D M_Delta M_B L_x γ δ q = envHR N D (M_Delta q) (M_B q) (L_x q) (mlRho γ δ q) := rfl
theorem mlEnvJR_def (q : Fin Q) : mlEnvJR N D M_Delta M_B M_A L_x γ δ q =
    envJR N D (M_Delta q) (M_B q) (M_A q) (L_x q) (mlRho γ δ q) := rfl
theorem mlEnvLambdaX_def (q : Fin Q) : mlEnvLambdaX N D M_Delta M_B M_A L_x γ δ q =
    mlRho γ δ q * M_A q * M_Delta q * mlEnvHR N D M_Delta M_B L_x γ δ q +
      M_B q * L_x q * (2 * mlEnvMKDelta D M_Delta L_x q + L_x q * M_Delta q) := rfl
theorem mlEnvKappa_def (q : Fin Q) : mlEnvKappa N D M_Delta M_B M_C M_A L_x γ δ q =
    M_C q * (mlEnvHR N D M_Delta M_B L_x γ δ q +
      L_x q * mlEnvLambdaX N D M_Delta M_B M_A L_x γ δ q / (1 - mlRho γ δ q)) := rfl
@[simp] theorem mlTheta_zero : mlTheta N D M_Delta M_B M_C M_A L_x γ δ 0 = 0 := rfl
/-- Step unfolding of `mlTheta` below depth `Q`. -/
theorem mlTheta_succ_of_lt {m : ℕ} (hm : m < Q) : mlTheta N D M_Delta M_B M_C M_A L_x γ δ (m + 1) =
    Real.sqrt ((L_x ⟨m, hm⟩) ^ 2 * (mlEnvHR N D M_Delta M_B L_x γ δ ⟨m, hm⟩ +
        M_C ⟨m, hm⟩ * mlEnvJR N D M_Delta M_B M_A L_x γ δ ⟨m, hm⟩) ^ 2 +
      (mlEnvKappa N D M_Delta M_B M_C M_A L_x γ δ ⟨m, hm⟩) ^ 2 *
        (mlTheta N D M_Delta M_B M_C M_A L_x γ δ m) ^ 2) := by simp [mlTheta, hm]
/-- Stationarity of `mlTheta` at and above depth `Q`. -/
theorem mlTheta_succ_of_not_lt {m : ℕ} (hm : ¬m < Q) :
    mlTheta N D M_Delta M_B M_C M_A L_x γ δ (m + 1) =
      mlTheta N D M_Delta M_B M_C M_A L_x γ δ m := by simp [mlTheta, hm]
theorem mlForcingE_def (q : Fin Q) : mlForcingE N D M_Delta M_B M_C M_A L_x γ δ q =
    let θ := mlTheta N D M_Delta M_B M_C M_A L_x γ δ q.val
    let ρ := mlRho γ δ q; let HR := mlEnvHR N D M_Delta M_B L_x γ δ q
    let JR := mlEnvJR N D M_Delta M_B M_A L_x γ δ q; let MKD := mlEnvMKDelta D M_Delta L_x q
    let MLam := mlEnvLambdaX N D M_Delta M_B M_A L_x γ δ q; let aD := L_x q + M_Delta q * θ
    ρ * HR * ((MKD + M_A q * aD) ^ 2 + 2 * aD + M_A q * ((1 / 4) * aD ^ 2 + 2 * θ)) +
      2 * ρ * (MKD + M_A q * aD) * (JR + MLam * θ / (1 - ρ)) + 2 * θ * MKD * L_x q +
      2 * (L_x q + M_B q * θ) * (L_x q * aD + MKD * θ) +
      M_B q * L_x q * (L_x q * ((1 / 4) * aD ^ 2 + 2 * θ) + 2 * aD * θ) := rfl
@[simp] theorem mlOmega_zero : mlOmega N D M_Delta M_B M_C M_A L_x γ δ 0 = 0 := rfl
/-- Step unfolding of `mlOmega` below depth `Q`. -/
theorem mlOmega_succ_of_lt {m : ℕ} (hm : m < Q) :
    mlOmega N D M_Delta M_B M_C M_A L_x γ δ (m + 1) =
      M_C ⟨m, hm⟩ * L_x ⟨m, hm⟩ * mlForcingE N D M_Delta M_B M_C M_A L_x γ δ ⟨m, hm⟩ /
        (1 - mlRho γ δ ⟨m, hm⟩) +
        2 * (L_x ⟨m, hm⟩ + M_C ⟨m, hm⟩ * mlTheta N D M_Delta M_B M_C M_A L_x γ δ m) *
          (mlEnvJR N D M_Delta M_B M_A L_x γ δ ⟨m, hm⟩ +
            mlEnvLambdaX N D M_Delta M_B M_A L_x γ δ ⟨m, hm⟩ *
              mlTheta N D M_Delta M_B M_C M_A L_x γ δ m / (1 - mlRho γ δ ⟨m, hm⟩)) +
        2 * mlEnvHR N D M_Delta M_B L_x γ δ ⟨m, hm⟩ * mlTheta N D M_Delta M_B M_C M_A L_x γ δ m +
        mlEnvKappa N D M_Delta M_B M_C M_A L_x γ δ ⟨m, hm⟩ *
          mlOmega N D M_Delta M_B M_C M_A L_x γ δ m := by simp [mlOmega, hm]
/-- Stationarity of `mlOmega` at and above depth `Q`. -/
theorem mlOmega_succ_of_not_lt {m : ℕ} (hm : ¬m < Q) :
    mlOmega N D M_Delta M_B M_C M_A L_x γ δ (m + 1) =
      mlOmega N D M_Delta M_B M_C M_A L_x γ δ m := by simp [mlOmega, hm]
theorem multiLayerSmoothConst_def (L_ell H_ell : ℝ) :
    multiLayerSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x γ δ =
      H_ell * (mlTheta N D M_Delta M_B M_C M_A L_x γ δ Q) ^ 2 +
        L_ell * mlOmega N D M_Delta M_B M_C M_A L_x γ δ Q := rfl
theorem multiLayerGradMomentConst_def (L_ell : ℝ) :
    multiLayerGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x γ δ =
      L_ell * mlTheta N D M_Delta M_B M_C M_A L_x γ δ Q := rfl
theorem multiLayerSigmaSq_def {Q N D : ℕ} (Ξ : ℕ)
    (ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (P_k : Measure (SeqPair D)) (L_k : MultiLayerSSMWeights Q N D → ℝ)
    (W_ref : MultiLayerSSMWeights Q N D) (R_vec : Fin Q → ℝ) :
    multiLayerSigmaSq Ξ ell P_k L_k W_ref R_vec = (1 / (Ξ : ℝ)) * sSup ((fun W ↦
      (∫ ξ, ‖∇ (fun V ↦ multiLayerSeqLoss ell V ξ) W‖ ^ 2 ∂P_k) - ‖∇ L_k W‖ ^ 2) ''
      multiLayerNeighborhood W_ref R_vec) := rfl
theorem multiLayerGammaSq_def {Q N D K : ℕ} (p : Fin K → ℝ)
    (L_client : Fin K → MultiLayerSSMWeights Q N D → ℝ)
    (W_ref : MultiLayerSSMWeights Q N D) (R_vec : Fin Q → ℝ) :
    multiLayerGammaSq p L_client W_ref R_vec = sSup ((fun W ↦ ∑ k : Fin K,
      p k * ‖∇ (L_client k) W - ∇ (federatedGlobalObj p L_client) W‖ ^ 2) ''
      multiLayerNeighborhood W_ref R_vec) := rfl
end DefLemmas

/-! ### Neighborhood Block Bounds, Envelope Properties, and Sum-Product Identity -/

section NeighborhoodBlockBounds
variable {Q N D : ℕ} {W_ref W : MultiLayerSSMWeights Q N D} {R_vec : Fin Q → ℝ}
/-- Spectral norm bound on `W_Δ^{(q)}` across `multiLayerNeighborhood W_ref R_vec`. -/
theorem l2OpNorm_wDelta_le_of_mem_multiLayerNeighborhood
    (hW : W ∈ multiLayerNeighborhood W_ref R_vec) (q : Fin Q) :
    (wDelta (W.ofLp q)).l2OpNorm ≤ (wDelta (W_ref.ofLp q)).l2OpNorm + R_vec q :=
  l2OpNorm_wDelta_le_of_mem_localNeighborhood (mem_localNeighborhood_iff.mpr (hW q))
/-- Spectral norm bound on `W_B^{(q)}` across `multiLayerNeighborhood W_ref R_vec`. -/
theorem l2OpNorm_wB_le_of_mem_multiLayerNeighborhood
    (hW : W ∈ multiLayerNeighborhood W_ref R_vec) (q : Fin Q) :
    (wB (W.ofLp q)).l2OpNorm ≤ (wB (W_ref.ofLp q)).l2OpNorm + R_vec q :=
  l2OpNorm_wB_le_of_mem_localNeighborhood (mem_localNeighborhood_iff.mpr (hW q))
/-- Spectral norm bound on `W_C^{(q)}` across `multiLayerNeighborhood W_ref R_vec`. -/
theorem l2OpNorm_wC_le_of_mem_multiLayerNeighborhood
    (hW : W ∈ multiLayerNeighborhood W_ref R_vec) (q : Fin Q) :
    (wC (W.ofLp q)).l2OpNorm ≤ (wC (W_ref.ofLp q)).l2OpNorm + R_vec q :=
  l2OpNorm_wC_le_of_mem_localNeighborhood (mem_localNeighborhood_iff.mpr (hW q))
/-- Euclidean norm bound on `A^{(q)}` across `multiLayerNeighborhood W_ref R_vec`. -/
theorem norm_vecA_le_of_mem_multiLayerNeighborhood
    (hW : W ∈ multiLayerNeighborhood W_ref R_vec) (q : Fin Q) :
    ‖vecA (W.ofLp q)‖ ≤ ‖vecA (W_ref.ofLp q)‖ + R_vec q :=
  norm_vecA_le_of_mem_localNeighborhood (mem_localNeighborhood_iff.mpr (hW q))
end NeighborhoodBlockBounds

section EnvelopeProps
variable {Q : ℕ} {M_Delta M_Delta' M_B M_B' M_C M_C' M_A M_A' L_x γ δ : Fin Q → ℝ}
  {L_ell H_ell : ℝ}
/-- Nonnegativity of `mlEnvMKDelta` for nonnegative `M_Δ,q` and `L_x,q`. -/
theorem mlEnvMKDelta_nonneg (D : ℕ) {q : Fin Q} (hMD : 0 ≤ M_Delta q) (hLx : 0 ≤ L_x q) :
    0 ≤ mlEnvMKDelta D M_Delta L_x q := by
  have := Real.log_pos one_lt_two; rw [mlEnvMKDelta_def, envMKDelta_def]; positivity
/-- Nonnegativity of `mlEnvMKB` for nonnegative `M_B,q`. -/
theorem mlEnvMKB_nonneg {q : Fin Q} (hMB : 0 ≤ M_B q) : 0 ≤ mlEnvMKB M_B L_x q := by
  rw [mlEnvMKB_def, envMKB_def]; positivity
/-- Nonnegativity of `mlEnvHR` for nonnegative envelopes and positive stability margins. -/
theorem mlEnvHR_nonneg (N D : ℕ) {q : Fin Q} (hMD : 0 ≤ M_Delta q) (hMB : 0 ≤ M_B q)
    (hLx : 0 ≤ L_x q) (hγ : 0 < γ q) (hδ : 0 < δ q) : 0 ≤ mlEnvHR N D M_Delta M_B L_x γ δ q :=
  envHR_nonneg N D hMD hMB hLx (mlRho_lt_one hγ hδ)
/-- Nonnegativity of `mlEnvJR` for nonnegative envelopes and positive stability margins. -/
theorem mlEnvJR_nonneg (N D : ℕ) {q : Fin Q} (hMD : 0 ≤ M_Delta q) (hMB : 0 ≤ M_B q)
    (hMA : 0 ≤ M_A q) (hLx : 0 ≤ L_x q) (hγ : 0 < γ q) (hδ : 0 < δ q) :
    0 ≤ mlEnvJR N D M_Delta M_B M_A L_x γ δ q :=
  envJR_nonneg N D hMD hMB hMA hLx (mlRho_nonneg γ δ q) (mlRho_lt_one hγ hδ)
/-- Nonnegativity of `mlEnvLambdaX` for nonnegative envelopes and positive stability margins. -/
theorem mlEnvLambdaX_nonneg (N D : ℕ) {q : Fin Q} (hMD : 0 ≤ M_Delta q) (hMB : 0 ≤ M_B q)
    (hMA : 0 ≤ M_A q) (hLx : 0 ≤ L_x q) (hγ : 0 < γ q) (hδ : 0 < δ q) :
    0 ≤ mlEnvLambdaX N D M_Delta M_B M_A L_x γ δ q := by
  have := mlRho_nonneg γ δ q; have := mlEnvHR_nonneg N D hMD hMB hLx hγ hδ
  have := mlEnvMKDelta_nonneg D hMD hLx; rw [mlEnvLambdaX_def]; positivity
/-- Nonnegativity of `mlEnvKappa` for nonnegative envelopes and positive stability margins. -/
theorem mlEnvKappa_nonneg (N D : ℕ) {q : Fin Q} (hMD : 0 ≤ M_Delta q) (hMB : 0 ≤ M_B q)
    (hMC : 0 ≤ M_C q) (hMA : 0 ≤ M_A q) (hLx : 0 ≤ L_x q) (hγ : 0 < γ q) (hδ : 0 < δ q) :
    0 ≤ mlEnvKappa N D M_Delta M_B M_C M_A L_x γ δ q := by
  have := mlEnvHR_nonneg N D hMD hMB hLx hγ hδ
  have := mlEnvLambdaX_nonneg N D hMD hMB hMA hLx hγ hδ
  have := sub_pos.mpr (mlRho_lt_one hγ hδ); rw [mlEnvKappa_def]; positivity
@[simp] theorem mlTheta_nonneg (N D : ℕ) (M_Delta M_B M_C M_A L_x γ δ : Fin Q → ℝ) (m : ℕ) :
    0 ≤ mlTheta N D M_Delta M_B M_C M_A L_x γ δ m := by
  induction m with
  | zero => rw [mlTheta_zero]
  | succ m ih =>
    by_cases hm : m < Q
    · rw [mlTheta_succ_of_lt N D M_Delta M_B M_C M_A L_x γ δ hm]; exact Real.sqrt_nonneg _
    · rw [mlTheta_succ_of_not_lt N D M_Delta M_B M_C M_A L_x γ δ hm]; exact ih
/-- Nonnegativity of `mlForcingE` for nonnegative envelopes and positive stability margins. -/
theorem mlForcingE_nonneg (N D : ℕ) {q : Fin Q} (hMD : 0 ≤ M_Delta q) (hMB : 0 ≤ M_B q)
    (hMA : 0 ≤ M_A q) (hLx : 0 ≤ L_x q) (hγ : 0 < γ q) (hδ : 0 < δ q) :
    0 ≤ mlForcingE N D M_Delta M_B M_C M_A L_x γ δ q := by
  have := mlRho_nonneg γ δ q; have := sub_pos.mpr (mlRho_lt_one hγ hδ)
  have := mlEnvHR_nonneg N D hMD hMB hLx hγ hδ; have := mlEnvJR_nonneg N D hMD hMB hMA hLx hγ hδ
  have := mlEnvMKDelta_nonneg D hMD hLx; have := mlEnvLambdaX_nonneg N D hMD hMB hMA hLx hγ hδ
  have := mlTheta_nonneg N D M_Delta M_B M_C M_A L_x γ δ q.val
  rw [mlForcingE_def]; positivity
/-- Nonnegativity of `mlOmega` for nonnegative envelopes and positive stability margins. -/
theorem mlOmega_nonneg (N D : ℕ) (hMD : ∀ q, 0 ≤ M_Delta q) (hMB : ∀ q, 0 ≤ M_B q)
    (hMC : ∀ q, 0 ≤ M_C q) (hMA : ∀ q, 0 ≤ M_A q) (hLx : ∀ q, 0 ≤ L_x q) (hγ : ∀ q, 0 < γ q)
    (hδ : ∀ q, 0 < δ q) (m : ℕ) : 0 ≤ mlOmega N D M_Delta M_B M_C M_A L_x γ δ m := by
  induction m with
  | zero => rw [mlOmega_zero]
  | succ m ih =>
    by_cases hm : m < Q
    · let q : Fin Q := ⟨m, hm⟩
      have := hMC q; have := hLx q; have := sub_pos.mpr (mlRho_lt_one (hγ q) (hδ q))
      have := mlForcingE_nonneg N D (M_C := M_C) (hMD q) (hMB q) (hMA q) (hLx q) (hγ q) (hδ q)
      have := mlEnvJR_nonneg N D (hMD q) (hMB q) (hMA q) (hLx q) (hγ q) (hδ q)
      have := mlEnvLambdaX_nonneg N D (hMD q) (hMB q) (hMA q) (hLx q) (hγ q) (hδ q)
      have := mlEnvHR_nonneg N D (hMD q) (hMB q) (hLx q) (hγ q) (hδ q)
      have := mlEnvKappa_nonneg N D (hMD q) (hMB q) (hMC q) (hMA q) (hLx q) (hγ q) (hδ q)
      have := mlTheta_nonneg N D M_Delta M_B M_C M_A L_x γ δ m
      rw [mlOmega_succ_of_lt N D M_Delta M_B M_C M_A L_x γ δ hm]; positivity
    · rw [mlOmega_succ_of_not_lt N D M_Delta M_B M_C M_A L_x γ δ hm]; exact ih
/-- Nonnegativity of `multiLayerSmoothConst` under nonnegative envelopes and regularity bounds. -/
theorem multiLayerSmoothConst_nonneg (N D : ℕ) (hMD : ∀ q, 0 ≤ M_Delta q) (hMB : ∀ q, 0 ≤ M_B q)
    (hMC : ∀ q, 0 ≤ M_C q) (hMA : ∀ q, 0 ≤ M_A q) (hLell : 0 ≤ L_ell) (hHell : 0 ≤ H_ell)
    (hLx : ∀ q, 0 ≤ L_x q) (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q) :
    0 ≤ multiLayerSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x γ δ := by
  have := mlOmega_nonneg N D hMD hMB hMC hMA hLx hγ hδ Q; rw [multiLayerSmoothConst_def]; positivity
/-- Nonnegativity of `multiLayerGradMomentConst` when `0 ≤ L_ℓ`. -/
theorem multiLayerGradMomentConst_nonneg (N D : ℕ) (hLell : 0 ≤ L_ell) :
    0 ≤ multiLayerGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x γ δ := by
  have := mlTheta_nonneg N D M_Delta M_B M_C M_A L_x γ δ Q
  rw [multiLayerGradMomentConst_def]; positivity
/-- Monotonicity of `mlEnvMKDelta` in `M_Δ,q`. -/
theorem mlEnvMKDelta_mono (D : ℕ) {q : Fin Q} (hMD : M_Delta q ≤ M_Delta' q) (hLx : 0 ≤ L_x q) :
    mlEnvMKDelta D M_Delta L_x q ≤ mlEnvMKDelta D M_Delta' L_x q := by
  simp_rw [mlEnvMKDelta_def, envMKDelta_def]; gcongr
/-- Monotonicity of `mlEnvHR` in `(M_Δ,q, M_B,q)`. -/
theorem mlEnvHR_mono (N D : ℕ) {q : Fin Q} (hMD0 : 0 ≤ M_Delta q) (hMD : M_Delta q ≤ M_Delta' q)
    (hMB0 : 0 ≤ M_B q) (hMB : M_B q ≤ M_B' q) (hLx : 0 ≤ L_x q) (hγ : 0 < γ q) (hδ : 0 < δ q) :
    mlEnvHR N D M_Delta M_B L_x γ δ q ≤ mlEnvHR N D M_Delta' M_B' L_x γ δ q :=
  envHR_mono N D hMD0 hMD hMB0 hMB hLx (mlRho_lt_one hγ hδ)
/-- Monotonicity of `mlEnvJR` in `(M_Δ,q, M_B,q, M_A,q)`. -/
theorem mlEnvJR_mono (N D : ℕ) {q : Fin Q} (hMD0 : 0 ≤ M_Delta q) (hMD : M_Delta q ≤ M_Delta' q)
    (hMB0 : 0 ≤ M_B q) (hMB : M_B q ≤ M_B' q) (hMA0 : 0 ≤ M_A q) (hMA : M_A q ≤ M_A' q)
    (hLx : 0 ≤ L_x q) (hγ : 0 < γ q) (hδ : 0 < δ q) :
    mlEnvJR N D M_Delta M_B M_A L_x γ δ q ≤ mlEnvJR N D M_Delta' M_B' M_A' L_x γ δ q :=
  envJR_mono N D hMD0 hMD hMB0 hMB hMA0 hMA hLx (mlRho_nonneg γ δ q) (mlRho_lt_one hγ hδ)
/-- Monotonicity of `mlEnvLambdaX` in `(M_Δ,q, M_B,q, M_A,q)`. -/
theorem mlEnvLambdaX_mono (N D : ℕ) {q : Fin Q} (hMD0 : 0 ≤ M_Delta q)
    (hMD : M_Delta q ≤ M_Delta' q) (hMB0 : 0 ≤ M_B q) (hMB : M_B q ≤ M_B' q)
    (hMA0 : 0 ≤ M_A q) (hMA : M_A q ≤ M_A' q) (hLx : 0 ≤ L_x q) (hγ : 0 < γ q) (hδ : 0 < δ q) :
    mlEnvLambdaX N D M_Delta M_B M_A L_x γ δ q ≤ mlEnvLambdaX N D M_Delta' M_B' M_A' L_x γ δ q := by
  have := mlRho_nonneg γ δ q; have := mlEnvHR_nonneg N D hMD0 hMB0 hLx hγ hδ
  have := mlEnvHR_mono N D hMD0 hMD hMB0 hMB hLx hγ hδ
  have := mlEnvMKDelta_nonneg D hMD0 hLx; have := mlEnvMKDelta_mono D hMD hLx
  have := hMA0.trans hMA; have := hMD0.trans hMD; have := hMB0.trans hMB
  simp_rw [mlEnvLambdaX_def]; gcongr
/-- Monotonicity of `mlEnvKappa` in `(M_Δ,q, M_B,q, M_C,q, M_A,q)`. -/
theorem mlEnvKappa_mono (N D : ℕ) {q : Fin Q} (hMD0 : 0 ≤ M_Delta q)
    (hMD : M_Delta q ≤ M_Delta' q) (hMB0 : 0 ≤ M_B q) (hMB : M_B q ≤ M_B' q)
    (hMC0 : 0 ≤ M_C q) (hMC : M_C q ≤ M_C' q) (hMA0 : 0 ≤ M_A q) (hMA : M_A q ≤ M_A' q)
    (hLx : 0 ≤ L_x q) (hγ : 0 < γ q) (hδ : 0 < δ q) :
    mlEnvKappa N D M_Delta M_B M_C M_A L_x γ δ q ≤
      mlEnvKappa N D M_Delta' M_B' M_C' M_A' L_x γ δ q := by
  have := sub_pos.mpr (mlRho_lt_one hγ hδ); have := mlEnvHR_nonneg N D hMD0 hMB0 hLx hγ hδ
  have := mlEnvHR_mono N D hMD0 hMD hMB0 hMB hLx hγ hδ
  have := mlEnvLambdaX_nonneg N D hMD0 hMB0 hMA0 hLx hγ hδ
  have := mlEnvLambdaX_mono N D hMD0 hMD hMB0 hMB hMA0 hMA hLx hγ hδ
  have := hMC0.trans hMC; simp_rw [mlEnvKappa_def]; gcongr
/-- Monotonicity of `mlTheta` in `(M_Δ, M_B, M_C, M_A)`. -/
theorem mlTheta_mono (N D : ℕ) (hMD0 : ∀ q, 0 ≤ M_Delta q) (hMD : ∀ q, M_Delta q ≤ M_Delta' q)
    (hMB0 : ∀ q, 0 ≤ M_B q) (hMB : ∀ q, M_B q ≤ M_B' q) (hMC0 : ∀ q, 0 ≤ M_C q)
    (hMC : ∀ q, M_C q ≤ M_C' q) (hMA0 : ∀ q, 0 ≤ M_A q) (hMA : ∀ q, M_A q ≤ M_A' q)
    (hLx : ∀ q, 0 ≤ L_x q) (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q) (m : ℕ) :
    mlTheta N D M_Delta M_B M_C M_A L_x γ δ m ≤
      mlTheta N D M_Delta' M_B' M_C' M_A' L_x γ δ m := by
  induction m with
  | zero => rw [mlTheta_zero, mlTheta_zero]
  | succ m ih =>
    by_cases hm : m < Q
    · let q : Fin Q := ⟨m, hm⟩
      have := mlEnvHR_nonneg N D (hMD0 q) (hMB0 q) (hLx q) (hγ q) (hδ q)
      have := mlEnvJR_nonneg N D (hMD0 q) (hMB0 q) (hMA0 q) (hLx q) (hγ q) (hδ q)
      have := mlEnvHR_mono N D (hMD0 q) (hMD q) (hMB0 q) (hMB q) (hLx q) (hγ q) (hδ q)
      have := mlEnvJR_mono N D (hMD0 q) (hMD q) (hMB0 q) (hMB q) (hMA0 q) (hMA q) (hLx q)
        (hγ q) (hδ q)
      have := mlEnvKappa_nonneg N D (hMD0 q) (hMB0 q) (hMC0 q) (hMA0 q) (hLx q) (hγ q) (hδ q)
      have := mlEnvKappa_mono N D (hMD0 q) (hMD q) (hMB0 q) (hMB q) (hMC0 q) (hMC q) (hMA0 q)
        (hMA q) (hLx q) (hγ q) (hδ q)
      have := mlTheta_nonneg N D M_Delta M_B M_C M_A L_x γ δ m
      have := hMC0 q; have := hMC q; have := (hMC0 q).trans (hMC q)
      rw [mlTheta_succ_of_lt _ _ _ _ _ _ _ _ _ hm, mlTheta_succ_of_lt _ _ _ _ _ _ _ _ _ hm]; gcongr
    · rw [mlTheta_succ_of_not_lt _ _ _ _ _ _ _ _ _ hm,
        mlTheta_succ_of_not_lt _ _ _ _ _ _ _ _ _ hm]; exact ih
/-- Monotonicity of `mlForcingE` in `(M_Δ, M_B, M_C, M_A)`. -/
theorem mlForcingE_mono (N D : ℕ) (hMD0 : ∀ q, 0 ≤ M_Delta q) (hMD : ∀ q, M_Delta q ≤ M_Delta' q)
    (hMB0 : ∀ q, 0 ≤ M_B q) (hMB : ∀ q, M_B q ≤ M_B' q) (hMC0 : ∀ q, 0 ≤ M_C q)
    (hMC : ∀ q, M_C q ≤ M_C' q) (hMA0 : ∀ q, 0 ≤ M_A q) (hMA : ∀ q, M_A q ≤ M_A' q)
    (hLx : ∀ q, 0 ≤ L_x q) (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q) (q : Fin Q) :
    mlForcingE N D M_Delta M_B M_C M_A L_x γ δ q ≤
      mlForcingE N D M_Delta' M_B' M_C' M_A' L_x γ δ q := by
  have hMD' := (hMD0 q).trans (hMD q); have hMB' := (hMB0 q).trans (hMB q)
  have hMA' := (hMA0 q).trans (hMA q); have := mlRho_nonneg γ δ q
  have := sub_pos.mpr (mlRho_lt_one (hγ q) (hδ q)); have := hLx q
  have := hMD0 q; have := hMD q; have := hMB0 q; have := hMB q; have := hMA0 q; have := hMA q
  have := mlEnvMKDelta_nonneg D (hMD0 q) (hLx q); have := mlEnvMKDelta_nonneg D hMD' (hLx q)
  have := mlEnvMKDelta_mono D (hMD q) (hLx q)
  have := mlEnvHR_nonneg N D (hMD0 q) (hMB0 q) (hLx q) (hγ q) (hδ q)
  have := mlEnvHR_nonneg N D hMD' hMB' (hLx q) (hγ q) (hδ q)
  have := mlEnvHR_mono N D (hMD0 q) (hMD q) (hMB0 q) (hMB q) (hLx q) (hγ q) (hδ q)
  have := mlEnvJR_nonneg N D (hMD0 q) (hMB0 q) (hMA0 q) (hLx q) (hγ q) (hδ q)
  have := mlEnvJR_mono N D (hMD0 q) (hMD q) (hMB0 q) (hMB q) (hMA0 q) (hMA q) (hLx q) (hγ q) (hδ q)
  have := mlEnvLambdaX_nonneg N D (hMD0 q) (hMB0 q) (hMA0 q) (hLx q) (hγ q) (hδ q)
  have := mlEnvLambdaX_nonneg N D hMD' hMB' hMA' (hLx q) (hγ q) (hδ q)
  have := mlEnvLambdaX_mono N D (hMD0 q) (hMD q) (hMB0 q) (hMB q) (hMA0 q) (hMA q) (hLx q)
    (hγ q) (hδ q)
  have := mlTheta_nonneg N D M_Delta M_B M_C M_A L_x γ δ q.val
  have := mlTheta_nonneg N D M_Delta' M_B' M_C' M_A' L_x γ δ q.val
  have := mlTheta_mono N D hMD0 hMD hMB0 hMB hMC0 hMC hMA0 hMA hLx hγ hδ q.val
  simp_rw [mlForcingE_def]; gcongr
/-- Monotonicity of `mlOmega` in `(M_Δ, M_B, M_C, M_A)`. -/
theorem mlOmega_mono (N D : ℕ) (hMD0 : ∀ q, 0 ≤ M_Delta q) (hMD : ∀ q, M_Delta q ≤ M_Delta' q)
    (hMB0 : ∀ q, 0 ≤ M_B q) (hMB : ∀ q, M_B q ≤ M_B' q) (hMC0 : ∀ q, 0 ≤ M_C q)
    (hMC : ∀ q, M_C q ≤ M_C' q) (hMA0 : ∀ q, 0 ≤ M_A q) (hMA : ∀ q, M_A q ≤ M_A' q)
    (hLx : ∀ q, 0 ≤ L_x q) (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q) (m : ℕ) :
    mlOmega N D M_Delta M_B M_C M_A L_x γ δ m ≤
      mlOmega N D M_Delta' M_B' M_C' M_A' L_x γ δ m := by
  induction m with
  | zero => rw [mlOmega_zero, mlOmega_zero]
  | succ m ih =>
    by_cases hm : m < Q
    · let q : Fin Q := ⟨m, hm⟩
      have hMD' := (hMD0 q).trans (hMD q); have hMB' := (hMB0 q).trans (hMB q)
      have hMC' := (hMC0 q).trans (hMC q); have hMA' := (hMA0 q).trans (hMA q)
      have := hLx q; have := hMC0 q; have := hMC q; have := sub_pos.mpr (mlRho_lt_one (hγ q) (hδ q))
      have := mlForcingE_nonneg N D (M_C := M_C) (hMD0 q) (hMB0 q) (hMA0 q) (hLx q) (hγ q) (hδ q)
      have := mlForcingE_mono N D hMD0 hMD hMB0 hMB hMC0 hMC hMA0 hMA hLx hγ hδ q
      have := mlEnvHR_nonneg N D hMD' hMB' (hLx q) (hγ q) (hδ q)
      have := mlEnvHR_mono N D (hMD0 q) (hMD q) (hMB0 q) (hMB q) (hLx q) (hγ q) (hδ q)
      have := mlEnvJR_nonneg N D (hMD0 q) (hMB0 q) (hMA0 q) (hLx q) (hγ q) (hδ q)
      have := mlEnvJR_mono N D (hMD0 q) (hMD q) (hMB0 q) (hMB q) (hMA0 q) (hMA q) (hLx q)
        (hγ q) (hδ q)
      have := mlEnvLambdaX_nonneg N D (hMD0 q) (hMB0 q) (hMA0 q) (hLx q) (hγ q) (hδ q)
      have := mlEnvLambdaX_nonneg N D hMD' hMB' hMA' (hLx q) (hγ q) (hδ q)
      have := mlEnvLambdaX_mono N D (hMD0 q) (hMD q) (hMB0 q) (hMB q) (hMA0 q) (hMA q) (hLx q)
        (hγ q) (hδ q)
      have := mlEnvKappa_nonneg N D hMD' hMB' hMC' hMA' (hLx q) (hγ q) (hδ q)
      have := mlEnvKappa_mono N D (hMD0 q) (hMD q) (hMB0 q) (hMB q) (hMC0 q) (hMC q) (hMA0 q)
        (hMA q) (hLx q) (hγ q) (hδ q)
      have := mlTheta_nonneg N D M_Delta M_B M_C M_A L_x γ δ m
      have := mlTheta_nonneg N D M_Delta' M_B' M_C' M_A' L_x γ δ m
      have := mlTheta_mono N D hMD0 hMD hMB0 hMB hMC0 hMC hMA0 hMA hLx hγ hδ m
      have := mlOmega_nonneg N D hMD0 hMB0 hMC0 hMA0 hLx hγ hδ m
      rw [mlOmega_succ_of_lt _ _ _ _ _ _ _ _ _ hm, mlOmega_succ_of_lt _ _ _ _ _ _ _ _ _ hm]; gcongr
    · rw [mlOmega_succ_of_not_lt _ _ _ _ _ _ _ _ _ hm,
        mlOmega_succ_of_not_lt _ _ _ _ _ _ _ _ _ hm]; exact ih
/-- Monotonicity of `multiLayerSmoothConst` in `(M_Δ, M_B, M_C, M_A)`. -/
theorem multiLayerSmoothConst_mono (N D : ℕ) (hMD0 : ∀ q, 0 ≤ M_Delta q)
    (hMD : ∀ q, M_Delta q ≤ M_Delta' q) (hMB0 : ∀ q, 0 ≤ M_B q) (hMB : ∀ q, M_B q ≤ M_B' q)
    (hMC0 : ∀ q, 0 ≤ M_C q) (hMC : ∀ q, M_C q ≤ M_C' q) (hMA0 : ∀ q, 0 ≤ M_A q)
    (hMA : ∀ q, M_A q ≤ M_A' q) (hLell : 0 ≤ L_ell) (hHell : 0 ≤ H_ell) (hLx : ∀ q, 0 ≤ L_x q)
    (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q) :
    multiLayerSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x γ δ ≤
      multiLayerSmoothConst N D M_Delta' M_B' M_C' M_A' L_ell H_ell L_x γ δ := by
  have := mlTheta_nonneg N D M_Delta M_B M_C M_A L_x γ δ Q
  have := mlTheta_mono N D hMD0 hMD hMB0 hMB hMC0 hMC hMA0 hMA hLx hγ hδ Q
  have := mlOmega_mono N D hMD0 hMD hMB0 hMB hMC0 hMC hMA0 hMA hLx hγ hδ Q
  simp_rw [multiLayerSmoothConst_def]; gcongr
/-- Monotonicity of `multiLayerGradMomentConst` in `(M_Δ, M_B, M_C, M_A)`. -/
theorem multiLayerGradMomentConst_mono (N D : ℕ) (hMD0 : ∀ q, 0 ≤ M_Delta q)
    (hMD : ∀ q, M_Delta q ≤ M_Delta' q) (hMB0 : ∀ q, 0 ≤ M_B q) (hMB : ∀ q, M_B q ≤ M_B' q)
    (hMC0 : ∀ q, 0 ≤ M_C q) (hMC : ∀ q, M_C q ≤ M_C' q) (hMA0 : ∀ q, 0 ≤ M_A q)
    (hMA : ∀ q, M_A q ≤ M_A' q) (hLell : 0 ≤ L_ell) (hLx : ∀ q, 0 ≤ L_x q) (hγ : ∀ q, 0 < γ q)
    (hδ : ∀ q, 0 < δ q) : multiLayerGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x γ δ ≤
      multiLayerGradMomentConst N D M_Delta' M_B' M_C' M_A' L_ell L_x γ δ := by
  have := mlTheta_mono N D hMD0 hMD hMB0 hMB hMC0 hMC hMA0 hMA hLx hγ hδ Q
  simp_rw [multiLayerGradMomentConst_def]; gcongr

/-- Explicit sum-product expansion of `Θ_m²` (`appendix.tex`, lines 2114 & 2363). -/
theorem mlTheta_sq_eq_sum (N D : ℕ) (M_Delta M_B M_C M_A L_x γ δ : Fin Q → ℝ)
    {m : ℕ} (hm : m ≤ Q) : (mlTheta N D M_Delta M_B M_C M_A L_x γ δ m) ^ 2 =
      ∑ q ∈ Finset.univ.filter (fun q : Fin Q ↦ q.val < m), (L_x q) ^ 2 *
        (mlEnvHR N D M_Delta M_B L_x γ δ q + M_C q * mlEnvJR N D M_Delta M_B M_A L_x γ δ q) ^ 2 *
        (∏ q' ∈ Finset.univ.filter (fun q' : Fin Q ↦ q < q' ∧ q'.val < m),
          (mlEnvKappa N D M_Delta M_B M_C M_A L_x γ δ q') ^ 2) := by
  induction m with
  | zero =>
    have hemp : Finset.univ.filter (fun q : Fin Q ↦ q.val < 0) = ∅ := by ext q; simp
    rw [mlTheta_zero, hemp]; simp
  | succ m ih =>
    have hm' : m < Q := Nat.lt_of_succ_le hm; let qm : Fin Q := ⟨m, hm'⟩
    rw [mlTheta_succ_of_lt _ _ _ _ _ _ _ _ _ hm', Real.sq_sqrt (by positivity), ih hm'.le]
    have hS : Finset.univ.filter (fun q : Fin Q ↦ q.val < m + 1) =
        insert qm (Finset.univ.filter (fun q : Fin Q ↦ q.val < m)) := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, qm]; omega
    have hnot : qm ∉ Finset.univ.filter (fun q : Fin Q ↦ q.val < m) := by simp [qm]
    have hqm_emp : Finset.univ.filter (fun q' : Fin Q ↦ qm < q' ∧ q'.val < m + 1) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro q' _ ⟨h1, h2⟩; change m < q'.val at h1; omega
    rw [hS, Finset.sum_insert hnot, hqm_emp, Finset.prod_empty, mul_one, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hqm_gt : q.val < m := (Finset.mem_filter.mp hq).2
    have hP : Finset.univ.filter (fun q' : Fin Q ↦ q < q' ∧ q'.val < m + 1) =
        insert qm (Finset.univ.filter (fun q' : Fin Q ↦ q < q' ∧ q'.val < m)) := by
      ext q'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.lt_def, qm]; omega
    have hnotP : qm ∉ Finset.univ.filter (fun q' : Fin Q ↦ q < q' ∧ q'.val < m) := by simp [qm]
    rw [hP, Finset.prod_insert hnotP]; ring

/-- Sum-product formula for `G_{SSM,R_Q}^{(Q)} = L_ℓ Θ_Q` (`appendix.tex`, lines 2114 & 2363). -/
theorem multiLayerGradMomentConst_eq_sqrt_sum (N D : ℕ) (M_Delta M_B M_C M_A : Fin Q → ℝ)
    (L_ell : ℝ) (L_x γ δ : Fin Q → ℝ) :
    multiLayerGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x γ δ =
      L_ell * Real.sqrt (∑ q : Fin Q, (L_x q) ^ 2 *
        (mlEnvHR N D M_Delta M_B L_x γ δ q + M_C q * mlEnvJR N D M_Delta M_B M_A L_x γ δ q) ^ 2 *
        (∏ q' ∈ Finset.univ.filter (q < ·),
          (mlEnvKappa N D M_Delta M_B M_C M_A L_x γ δ q') ^ 2)) := by
  rw [multiLayerGradMomentConst_def,
    ← Real.sqrt_sq (mlTheta_nonneg N D M_Delta M_B M_C M_A L_x γ δ Q),
    mlTheta_sq_eq_sum N D M_Delta M_B M_C M_A L_x γ δ le_rfl]
  have h1 : Finset.univ.filter (fun q : Fin Q ↦ q.val < Q) = Finset.univ := by ext q; simp
  rw [h1]; congr 2; refine Finset.sum_congr rfl fun q _ ↦ ?_
  have h2 : Finset.univ.filter (fun q' : Fin Q ↦ q < q' ∧ q'.val < Q) =
      Finset.univ.filter (q < ·) := by ext q'; simp
  rw [h2]

/-- Pointwise dominance of layer-`q` quantities `K_Δ`, `K_B`, `H`, `J`, `Λ_x`, `κ` by their
parameter envelopes (`appendix.tex`, lines 1790–1826). -/
theorem mlLayer_env_le {N D : ℕ} {Z : Set (SeqPair D)} {W : MultiLayerSSMWeights Q N D}
    (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q) (hIn : LayerTokenNormLe Z W L_x)
    (hMD : ∀ q, (wDelta (W.ofLp q)).l2OpNorm ≤ M_Delta q)
    (hMB : ∀ q, (wB (W.ofLp q)).l2OpNorm ≤ M_B q)
    (hMC : ∀ q, (wC (W.ofLp q)).l2OpNorm ≤ M_C q)
    (hMA : ∀ q, ‖vecA (W.ofLp q)‖ ≤ M_A q) (q : Fin Q) :
    mlKDelta W L_x q ≤ mlEnvMKDelta D M_Delta L_x q ∧ mlKB W L_x q ≤ mlEnvMKB M_B L_x q ∧
      mlH W L_x γ δ q ≤ mlEnvHR N D M_Delta M_B L_x γ δ q ∧
      mlJ W L_x γ δ q ≤ mlEnvJR N D M_Delta M_B M_A L_x γ δ q ∧
      mlLambdaX W L_x γ δ q ≤ mlEnvLambdaX N D M_Delta M_B M_A L_x γ δ q ∧
      mlKappa W L_x γ δ q ≤ mlEnvKappa N D M_Delta M_B M_C M_A L_x γ δ q := by
  have hLx := (hIn.1 q).le; have hρ0 := mlRho_nonneg γ δ q; have hρ1 := mlRho_lt_one (hγ q) (hδ q)
  have h1ρ := sub_pos.mpr hρ1
  have hKD : mlKDelta W L_x q ≤ mlEnvMKDelta D M_Delta L_x q := ssmKDelta_le_envMKDelta (hMD q) hLx
  have hKB : mlKB W L_x q ≤ mlEnvMKB M_B L_x q := ssmKB_le_envMKB (hMB q) (L_x q)
  have hKW := ssmKW_le_envMKW (hMD q) (hMB q) (hMA q) hLx hρ0 hρ1
  have hMD0 := (Matrix.l2OpNorm_nonneg _).trans (hMD q)
  have hMB0 := (Matrix.l2OpNorm_nonneg _).trans (hMB q)
  have hMC0 := (Matrix.l2OpNorm_nonneg _).trans (hMC q); have hMA0 := (norm_nonneg _).trans (hMA q)
  have hH : mlH W L_x γ δ q ≤ mlEnvHR N D M_Delta M_B L_x γ δ q := by
    have h1 := mlKDelta_nonneg W hLx; have h2 := mlEnvMKB_nonneg (L_x := L_x) hMB0
    rw [mlH_def, mlEnvHR_def, envHR_def]; exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul hKB hKD h1 h2) (Real.sqrt_nonneg _)) h1ρ.le
  have hJ : mlJ W L_x γ δ q ≤ mlEnvJR N D M_Delta M_B M_A L_x γ δ q := by
    rw [mlJ_def, mlEnvJR_def, envJR_def]; exact div_le_div_of_nonneg_right hKW h1ρ.le
  have hLam : mlLambdaX W L_x γ δ q ≤ mlEnvLambdaX N D M_Delta M_B M_A L_x γ δ q := by
    have := mlH_nonneg W hLx (hγ q) (hδ q); have := mlKDelta_nonneg W hLx
    have := (wDelta (W.ofLp q)).l2OpNorm_nonneg; have := (wB (W.ofLp q)).l2OpNorm_nonneg
    have hMD' := hMD q; have hMB' := hMB q; have hMA' := hMA q
    rw [mlLambdaX_def, mlEnvLambdaX_def]; gcongr
  have hKap : mlKappa W L_x γ δ q ≤ mlEnvKappa N D M_Delta M_B M_C M_A L_x γ δ q := by
    have := mlH_nonneg W hLx (hγ q) (hδ q); have := mlLambdaX_nonneg W hLx (hγ q) (hδ q)
    have := (wC (W.ofLp q)).l2OpNorm_nonneg; have hMC' := hMC q
    rw [mlKappa_def, mlEnvKappa_def]; gcongr
  exact ⟨hKD, hKB, hH, hJ, hLam, hKap⟩
end EnvelopeProps
end Papers.arxiv_2610_02659
