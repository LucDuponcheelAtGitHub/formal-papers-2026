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

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.Gradient

/-!
# Multi-Layer Selective SSM Smoothness, Input-Output Jacobians, and Gradient Norm Bound

Smoothness (`C^m` and `C²`), causal input-output sensitivity, spectral norm bounds on
`K_{t,j}^{(q)}`, layerwise backpropagation bounds, and the sequence-length-independent gradient
norm bound for depth-`Q` selective SSMs
(`arXiv:2610.02659v2`).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2610_02659

open ContinuousLinearMap
open scoped ENNReal Gradient Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

/-! ### Multi-Layer and Input-Sensitivity Constants -/

section Constants
variable {Q N D : ℕ}
/-- Single-layer hidden-state Frobenius bound `H(W) = K_B K_Δ √(N D) / (1 - ρ)`. -/
def ssmH (W : SSMWeights N D) (L_x ρ : ℝ) : ℝ :=
  ssmKB W L_x * ssmKDelta W L_x * Real.sqrt (N * D) / (1 - ρ)
/-- Single-layer token-sensitivity constant `Λ_x(W)`. -/
def ssmLambdaX (W : SSMWeights N D) (L_x ρ : ℝ) : ℝ :=
  ρ * ‖vecA W‖ * (wDelta W).l2OpNorm * ssmH W L_x ρ +
    (wB W).l2OpNorm * L_x * (2 * ssmKDelta W L_x + L_x * (wDelta W).l2OpNorm)
/-- Single-layer uniform input-output sensitivity bound `κ(W)`. -/
def ssmKappa (W : SSMWeights N D) (L_x ρ : ℝ) : ℝ :=
  (wC W).l2OpNorm * (ssmH W L_x ρ + L_x * ssmLambdaX W L_x ρ / (1 - ρ))
theorem ssmH_def (W : SSMWeights N D) (L_x ρ : ℝ) :
    ssmH W L_x ρ = ssmKB W L_x * ssmKDelta W L_x * Real.sqrt (N * D) / (1 - ρ) := rfl
theorem ssmLambdaX_def (W : SSMWeights N D) (L_x ρ : ℝ) : ssmLambdaX W L_x ρ =
    ρ * ‖vecA W‖ * (wDelta W).l2OpNorm * ssmH W L_x ρ +
      (wB W).l2OpNorm * L_x * (2 * ssmKDelta W L_x + L_x * (wDelta W).l2OpNorm) := rfl
theorem ssmKappa_def (W : SSMWeights N D) (L_x ρ : ℝ) : ssmKappa W L_x ρ =
    (wC W).l2OpNorm * (ssmH W L_x ρ + L_x * ssmLambdaX W L_x ρ / (1 - ρ)) := rfl
theorem ssmH_nonneg (W : SSMWeights N D) {L_x ρ : ℝ} (hLx : 0 ≤ L_x) (hρ1 : ρ < 1) :
    0 ≤ ssmH W L_x ρ := by
  have := ssmKDelta_nonneg W hLx; have := ssmKB_nonneg W L_x; have := sub_pos.mpr hρ1
  rw [ssmH_def]; positivity
theorem ssmLambdaX_nonneg (W : SSMWeights N D) {L_x ρ : ℝ} (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) : 0 ≤ ssmLambdaX W L_x ρ := by
  have := ssmH_nonneg W hLx hρ1; have := ssmKDelta_nonneg W hLx; have := (wDelta W).l2OpNorm_nonneg
  have := (wB W).l2OpNorm_nonneg; rw [ssmLambdaX_def]; positivity
theorem ssmKappa_nonneg (W : SSMWeights N D) {L_x ρ : ℝ} (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) : 0 ≤ ssmKappa W L_x ρ := by
  have := ssmH_nonneg W hLx hρ1; have := ssmLambdaX_nonneg W hLx hρ0 hρ1
  have := (wC W).l2OpNorm_nonneg; have := sub_pos.mpr hρ1; rw [ssmKappa_def]; positivity
/-- Layer-`q` state-contraction factor `ρ_q = exp(-γ_q δ_q)`. -/
def mlRho (γ δ : Fin Q → ℝ) (q : Fin Q) : ℝ := Real.exp (-γ q * δ q)
/-- Layer-`q` time-scale norm constant `K_{Δ,q} = ‖W_Δ^{(q)}‖_2 L_{x,q} + √D log 2`. -/
def mlKDelta (W : MultiLayerSSMWeights Q N D) (L_x : Fin Q → ℝ) (q : Fin Q) : ℝ :=
  ssmKDelta (W.ofLp q) (L_x q)
/-- Layer-`q` input-projection norm constant `K_{B,q} = ‖W_B^{(q)}‖_2 L_{x,q}²`. -/
def mlKB (W : MultiLayerSSMWeights Q N D) (L_x : Fin Q → ℝ) (q : Fin Q) : ℝ :=
  ssmKB (W.ofLp q) (L_x q)
/-- Layer-`q` hidden-state parameter-sensitivity constant `K_{W,q}`. -/
def mlKW (W : MultiLayerSSMWeights Q N D) (L_x γ δ : Fin Q → ℝ) (q : Fin Q) : ℝ :=
  ssmKW (W.ofLp q) (L_x q) (mlRho γ δ q)
/-- Layer-`q` hidden-state Frobenius bound `H_q`. -/
def mlH (W : MultiLayerSSMWeights Q N D) (L_x γ δ : Fin Q → ℝ) (q : Fin Q) : ℝ :=
  mlKB W L_x q * mlKDelta W L_x q * Real.sqrt (N * D) / (1 - mlRho γ δ q)
/-- Layer-`q` state-Jacobian bound `J_q`. -/
def mlJ (W : MultiLayerSSMWeights Q N D) (L_x γ δ : Fin Q → ℝ) (q : Fin Q) : ℝ :=
  mlKW W L_x γ δ q / (1 - mlRho γ δ q)
/-- Layer-`q` hidden-state token-sensitivity constant `Λ_{x,q}`. -/
def mlLambdaX (W : MultiLayerSSMWeights Q N D) (L_x γ δ : Fin Q → ℝ) (q : Fin Q) : ℝ :=
  mlRho γ δ q * ‖vecA (W.ofLp q)‖ * (wDelta (W.ofLp q)).l2OpNorm * mlH W L_x γ δ q +
    (wB (W.ofLp q)).l2OpNorm * L_x q * (2 * mlKDelta W L_x q + L_x q * (wDelta (W.ofLp q)).l2OpNorm)
/-- Layer-`q` uniform input-output sensitivity bound `κ_q`. -/
def mlKappa (W : MultiLayerSSMWeights Q N D) (L_x γ δ : Fin Q → ℝ) (q : Fin Q) : ℝ :=
  (wC (W.ofLp q)).l2OpNorm * (mlH W L_x γ δ q + L_x q * mlLambdaX W L_x γ δ q / (1 - mlRho γ δ q))
/-- Depth-`Q` selective SSM sequence-gradient bound `𝓖_SSM^{(Q)}(W)`. -/
def multiLayerGradBound (W : MultiLayerSSMWeights Q N D) (L_ell : ℝ) (L_x γ δ : Fin Q → ℝ) : ℝ :=
  L_ell * Real.sqrt (∑ q : Fin Q, (L_x q) ^ 2 *
    (mlH W L_x γ δ q + (wC (W.ofLp q)).l2OpNorm * mlJ W L_x γ δ q) ^ 2 *
    (∏ q' ∈ Finset.univ.filter (q < ·), (mlKappa W L_x γ δ q') ^ 2))
theorem mlRho_def (γ δ : Fin Q → ℝ) (q : Fin Q) : mlRho γ δ q = Real.exp (-γ q * δ q) := rfl
theorem mlKDelta_def (W : MultiLayerSSMWeights Q N D) (L_x : Fin Q → ℝ) (q : Fin Q) :
    mlKDelta W L_x q = ssmKDelta (W.ofLp q) (L_x q) := rfl
theorem mlKB_def (W : MultiLayerSSMWeights Q N D) (L_x : Fin Q → ℝ) (q : Fin Q) :
    mlKB W L_x q = ssmKB (W.ofLp q) (L_x q) := rfl
theorem mlKW_def (W : MultiLayerSSMWeights Q N D) (L_x γ δ : Fin Q → ℝ) (q : Fin Q) :
    mlKW W L_x γ δ q = ssmKW (W.ofLp q) (L_x q) (mlRho γ δ q) := rfl
theorem mlH_def (W : MultiLayerSSMWeights Q N D) (L_x γ δ : Fin Q → ℝ) (q : Fin Q) :
    mlH W L_x γ δ q = mlKB W L_x q * mlKDelta W L_x q * Real.sqrt (N * D) / (1 - mlRho γ δ q) := rfl
theorem mlJ_def (W : MultiLayerSSMWeights Q N D) (L_x γ δ : Fin Q → ℝ) (q : Fin Q) :
    mlJ W L_x γ δ q = mlKW W L_x γ δ q / (1 - mlRho γ δ q) := rfl
theorem mlLambdaX_def (W : MultiLayerSSMWeights Q N D) (L_x γ δ : Fin Q → ℝ) (q : Fin Q) :
    mlLambdaX W L_x γ δ q =
      mlRho γ δ q * ‖vecA (W.ofLp q)‖ * (wDelta (W.ofLp q)).l2OpNorm * mlH W L_x γ δ q +
        (wB (W.ofLp q)).l2OpNorm * L_x q *
          (2 * mlKDelta W L_x q + L_x q * (wDelta (W.ofLp q)).l2OpNorm) := rfl
theorem mlKappa_def (W : MultiLayerSSMWeights Q N D) (L_x γ δ : Fin Q → ℝ) (q : Fin Q) :
    mlKappa W L_x γ δ q = (wC (W.ofLp q)).l2OpNorm *
      (mlH W L_x γ δ q + L_x q * mlLambdaX W L_x γ δ q / (1 - mlRho γ δ q)) := rfl
theorem multiLayerGradBound_def (W : MultiLayerSSMWeights Q N D) (L_ell : ℝ)
    (L_x γ δ : Fin Q → ℝ) : multiLayerGradBound W L_ell L_x γ δ = L_ell * Real.sqrt (∑ q : Fin Q,
      (L_x q) ^ 2 * (mlH W L_x γ δ q + (wC (W.ofLp q)).l2OpNorm * mlJ W L_x γ δ q) ^ 2 *
      (∏ q' ∈ Finset.univ.filter (q < ·), (mlKappa W L_x γ δ q') ^ 2)) := rfl
theorem mlRho_pos (γ δ : Fin Q → ℝ) (q : Fin Q) : 0 < mlRho γ δ q := Real.exp_pos _
@[simp] theorem mlRho_nonneg (γ δ : Fin Q → ℝ) (q : Fin Q) : 0 ≤ mlRho γ δ q := (Real.exp_pos _).le
@[simp] theorem mlKB_nonneg (W : MultiLayerSSMWeights Q N D) (L_x : Fin Q → ℝ) (q : Fin Q) :
    0 ≤ mlKB W L_x q := ssmKB_nonneg (W.ofLp q) (L_x q)
theorem multiLayerGradBound_nonneg (W : MultiLayerSSMWeights Q N D) {L_ell : ℝ} (hLell : 0 ≤ L_ell)
    (L_x γ δ : Fin Q → ℝ) : 0 ≤ multiLayerGradBound W L_ell L_x γ δ :=
  mul_nonneg hLell (Real.sqrt_nonneg _)
section MLNonneg
variable {L_x γ δ : Fin Q → ℝ} {q : Fin Q}
theorem mlRho_lt_one (hγ : 0 < γ q) (hδ : 0 < δ q) : mlRho γ δ q < 1 := by
  rw [mlRho_def]; exact Real.exp_lt_one_iff.mpr (by nlinarith)
theorem mlKDelta_nonneg (W : MultiLayerSSMWeights Q N D) (hLx : 0 ≤ L_x q) :
    0 ≤ mlKDelta W L_x q := ssmKDelta_nonneg (W.ofLp q) hLx
theorem mlKW_nonneg (W : MultiLayerSSMWeights Q N D) (hLx : 0 ≤ L_x q) (hγ : 0 < γ q)
    (hδ : 0 < δ q) : 0 ≤ mlKW W L_x γ δ q :=
  ssmKW_nonneg (W.ofLp q) hLx (mlRho_nonneg γ δ q) (mlRho_lt_one hγ hδ)
theorem mlH_nonneg (W : MultiLayerSSMWeights Q N D) (hLx : 0 ≤ L_x q) (hγ : 0 < γ q)
    (hδ : 0 < δ q) : 0 ≤ mlH W L_x γ δ q := ssmH_nonneg (W.ofLp q) hLx (mlRho_lt_one hγ hδ)
theorem mlJ_nonneg (W : MultiLayerSSMWeights Q N D) (hLx : 0 ≤ L_x q) (hγ : 0 < γ q)
    (hδ : 0 < δ q) : 0 ≤ mlJ W L_x γ δ q :=
  div_nonneg (mlKW_nonneg W hLx hγ hδ) (sub_pos.mpr (mlRho_lt_one hγ hδ)).le
theorem mlLambdaX_nonneg (W : MultiLayerSSMWeights Q N D) (hLx : 0 ≤ L_x q) (hγ : 0 < γ q)
    (hδ : 0 < δ q) : 0 ≤ mlLambdaX W L_x γ δ q :=
  ssmLambdaX_nonneg (W.ofLp q) hLx (mlRho_nonneg γ δ q) (mlRho_lt_one hγ hδ)
theorem mlKappa_nonneg (W : MultiLayerSSMWeights Q N D) (hLx : 0 ≤ L_x q) (hγ : 0 < γ q)
    (hδ : 0 < δ q) : 0 ≤ mlKappa W L_x γ δ q :=
  ssmKappa_nonneg (W.ofLp q) hLx (mlRho_nonneg γ δ q) (mlRho_lt_one hγ hδ)
end MLNonneg
end Constants

/-! ### Smoothness (`C^m` and `C²`) of Multi-Layer Selective SSM Maps -/

section Smoothness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q N D S : ℕ} {m : WithTop ℕ∞}
  {fW : E → MultiLayerSSMWeights Q N D} {fx : E → Fin S → EuclideanSpace ℝ (Fin D)}
/-- Single-token sequence perturbation replacing token `j : Fin S` of `x` with `z`. -/
def updateToken (x : Fin S → EuclideanSpace ℝ (Fin D)) (j : Fin S)
    (z : EuclideanSpace ℝ (Fin D)) : Fin S → EuclideanSpace ℝ (Fin D) := Function.update x j z
theorem updateToken_def (x : Fin S → EuclideanSpace ℝ (Fin D)) (j : Fin S)
    (z : EuclideanSpace ℝ (Fin D)) : updateToken x j z = Function.update x j z := rfl
/-- Single-layer weight slice perturbation replacing layer `q : Fin Q` of `W` with `V_q`. -/
def updateLayer (W : MultiLayerSSMWeights Q N D) (q : Fin Q) (V_q : SSMWeights N D) :
    MultiLayerSSMWeights Q N D := WithLp.toLp 2 (Function.update W.ofLp q V_q)
theorem updateLayer_def (W : MultiLayerSSMWeights Q N D) (q : Fin Q) (V_q : SSMWeights N D) :
    updateLayer W q V_q = WithLp.toLp 2 (Function.update W.ofLp q V_q) := rfl
@[simp] theorem updateLayer_self (W : MultiLayerSSMWeights Q N D) (q : Fin Q) :
    updateLayer W q (W.ofLp q) = W := by
  rw [updateLayer_def, Function.update_eq_self, WithLp.toLp_ofLp]
@[simp] theorem updateLayer_ofLp_same (W : MultiLayerSSMWeights Q N D) (q : Fin Q)
    (V_q : SSMWeights N D) : (updateLayer W q V_q).ofLp q = V_q := by
  rw [updateLayer_def, WithLp.ofLp_toLp, Function.update_self]
theorem updateLayer_ofLp_of_ne (W : MultiLayerSSMWeights Q N D) {q r : Fin Q}
    (V_q : SSMWeights N D) (h : r ≠ q) : (updateLayer W q V_q).ofLp r = W.ofLp r := by
  rw [updateLayer_def, WithLp.ofLp_toLp, Function.update_of_ne h]
private theorem contDiff_layer_proj (q : Fin Q) :
    ContDiff ℝ m (fun V : MultiLayerSSMWeights Q N D ↦ V.ofLp q) :=
  contDiff_piLp_apply (E := fun _ : Fin Q ↦ SSMWeights N D) 2
theorem contDiff_updateToken (x : Fin S → EuclideanSpace ℝ (Fin D)) (j : Fin S) :
    ContDiff ℝ m (fun z ↦ Function.update x j z) := contDiff_pi.mpr fun i ↦ by
  by_cases hij : i = j
  · subst hij; simp_rw [Function.update_self]; exact contDiff_id
  · simpa only [Function.update_of_ne hij] using contDiff_const
theorem contDiff_updateLayer (W : MultiLayerSSMWeights Q N D) (q : Fin Q) :
    ContDiff ℝ m (updateLayer W q) := contDiff_piLp' 2 fun r ↦ by
  by_cases hrq : r = q
  · subst hrq; simp_rw [updateLayer_ofLp_same]; exact contDiff_id
  · simp_rw [fun V_q ↦ updateLayer_ofLp_of_ne W V_q hrq]; exact contDiff_const
theorem contDiff_multiLayerInput_comp (hW : ContDiff ℝ m fW) (hx : ContDiff ℝ m fx) (r : ℕ) :
    ContDiff ℝ m (fun z ↦ multiLayerInput (fW z) (fx z) r) := by
  induction r with
  | zero => simp_rw [multiLayerInput_zero]; exact hx
  | succ r ih =>
    by_cases hr : r < Q
    · refine contDiff_pi.mpr fun t ↦ ?_; simp_rw [fun z ↦ multiLayerInput_succ_of_lt _ _ hr]
      exact contDiff_ssmOutput_comp ((contDiff_layer_proj ⟨r, hr⟩).comp hW) ih t
    · simp_rw [fun z ↦ multiLayerInput_succ_of_not_lt (fW z) (fx z) hr]; exact ih
theorem contDiff_multiLayerInput_left (x : Fin S → EuclideanSpace ℝ (Fin D)) (r : ℕ) :
    ContDiff ℝ m (fun V : MultiLayerSSMWeights Q N D ↦ multiLayerInput V x r) :=
  contDiff_multiLayerInput_comp contDiff_id contDiff_const r
theorem contDiff_multiLayerHiddenState_comp (hW : ContDiff ℝ m fW) (hx : ContDiff ℝ m fx)
    (q : Fin Q) (t : Fin S) : ContDiff ℝ m (fun z ↦ multiLayerHiddenState (fW z) (fx z) q t) := by
  simp_rw [multiLayerHiddenState_def]; exact contDiff_ssmHiddenState_comp
    ((contDiff_layer_proj q).comp hW) (contDiff_multiLayerInput_comp hW hx q.val) t
theorem contDiff_multiLayerHiddenState_left (x : Fin S → EuclideanSpace ℝ (Fin D)) (q : Fin Q)
    (t : Fin S) :
    ContDiff ℝ m (fun V : MultiLayerSSMWeights Q N D ↦ multiLayerHiddenState V x q t) :=
  contDiff_multiLayerHiddenState_comp contDiff_id contDiff_const q t
theorem contDiff_multiLayerOutput_comp (hW : ContDiff ℝ m fW) (hx : ContDiff ℝ m fx)
    (q : Fin Q) (t : Fin S) : ContDiff ℝ m (fun z ↦ multiLayerOutput (fW z) (fx z) q t) := by
  simp_rw [multiLayerOutput_def]; exact contDiff_ssmOutput_comp ((contDiff_layer_proj q).comp hW)
    (contDiff_multiLayerInput_comp hW hx q.val) t
theorem contDiff_multiLayerOutput_left (x : Fin S → EuclideanSpace ℝ (Fin D)) (q : Fin Q)
    (t : Fin S) : ContDiff ℝ m (fun V : MultiLayerSSMWeights Q N D ↦ multiLayerOutput V x q t) :=
  contDiff_multiLayerOutput_comp contDiff_id contDiff_const q t
theorem contDiff_multiLayerFinalOutput_comp (hW : ContDiff ℝ m fW) (hx : ContDiff ℝ m fx)
    (t : Fin S) : ContDiff ℝ m (fun z ↦ multiLayerFinalOutput (fW z) (fx z) t) := by
  simp_rw [multiLayerFinalOutput_def]
  exact contDiff_pi.mp (contDiff_multiLayerInput_comp hW hx Q) t
theorem contDiff_multiLayerFinalOutput_left (x : Fin S → EuclideanSpace ℝ (Fin D)) (t : Fin S) :
    ContDiff ℝ m (fun V : MultiLayerSSMWeights Q N D ↦ multiLayerFinalOutput V x t) :=
  contDiff_multiLayerFinalOutput_comp contDiff_id contDiff_const t
theorem contDiff_multiLayerSeqLoss
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ} {ξ : SeqPair D}
    (hell : ∀ t : Fin ξ.len, ContDiff ℝ 2 (fun y ↦ ell t.val y (ξ.targets t))) :
    ContDiff ℝ 2 (fun V : MultiLayerSSMWeights Q N D ↦ multiLayerSeqLoss ell V ξ) := by
  simp_rw [multiLayerSeqLoss_def]; exact contDiff_const.mul <|
    ContDiff.sum fun t _ ↦ (hell t).comp (contDiff_multiLayerFinalOutput_left ξ.inputs t)
end Smoothness

/-! ### Single-Layer Input-Sensitivity and Input-Output Jacobian `K_{t,j}` -/

section CausalityAndJacobianK
variable {Q N D S : ℕ}
/-- Single-layer input-output Jacobian operator `∂y_t / ∂x_j` at token `j` and output time `t`. -/
def ssmInputOutputCLM (W_q : SSMWeights N D) (x : Fin S → EuclideanSpace ℝ (Fin D)) (t j : Fin S) :
    EuclideanSpace ℝ (Fin D) →L[ℝ] EuclideanSpace ℝ (Fin D) :=
  fderiv ℝ (fun z ↦ ssmOutput W_q (Function.update x j z) t) (x j)
theorem ssmInputOutputCLM_def (W_q : SSMWeights N D) (x : Fin S → EuclideanSpace ℝ (Fin D))
    (t j : Fin S) : ssmInputOutputCLM W_q x t j =
      fderiv ℝ (fun z ↦ ssmOutput W_q (Function.update x j z) t) (x j) := rfl
/-- Layer-`q` input-output Jacobian matrix `K_{t,j}^{(q)} = ∂y_t^{(q)} / ∂x_j^{(q)} ∈ ℝ^{D×D}`. -/
def mlJacobianK (W : MultiLayerSSMWeights Q N D) (x : Fin S → EuclideanSpace ℝ (Fin D))
    (q : Fin Q) (t j : Fin S) : Matrix (Fin D) (Fin D) ℝ := fun d d' ↦
  (ssmInputOutputCLM (W.ofLp q) (multiLayerInput W x q.val) t j (PiLp.single 2 d' (1 : ℝ))).ofLp d
theorem mlJacobianK_def (W : MultiLayerSSMWeights Q N D) (x : Fin S → EuclideanSpace ℝ (Fin D))
    (q : Fin Q) (t j : Fin S) : mlJacobianK W x q t j = fun d d' ↦ (ssmInputOutputCLM (W.ofLp q)
      (multiLayerInput W x q.val) t j (PiLp.single 2 d' (1 : ℝ))).ofLp d := rfl
theorem mlJacobianK_apply (W : MultiLayerSSMWeights Q N D) (x : Fin S → EuclideanSpace ℝ (Fin D))
    (q : Fin Q) (t j : Fin S) (d d' : Fin D) : mlJacobianK W x q t j d d' =
      (ssmInputOutputCLM (W.ofLp q) (multiLayerInput W x q.val) t j
        (PiLp.single 2 d' (1 : ℝ))).ofLp d := rfl
theorem toEuclideanRectCLM_mlJacobianK (W : MultiLayerSSMWeights Q N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) (q : Fin Q) (t j : Fin S) :
    (mlJacobianK W x q t j).toEuclideanRectCLM =
      ssmInputOutputCLM (W.ofLp q) (multiLayerInput W x q.val) t j := by
  set T := ssmInputOutputCLM (W.ofLp q) (multiLayerInput W x q.val) t j; ext u d
  have hu : u = ∑ d' : Fin D, u.ofLp d' • (PiLp.single 2 d' (1 : ℝ) : EuclideanSpace ℝ (Fin D)) :=
    by ext d'; change u.ofLp d' = (∑ k : Fin D, u.ofLp k •
      (PiLp.single 2 k (1 : ℝ) : EuclideanSpace ℝ (Fin D))).ofLp d'
       simp [PiLp.ofLp_single, Pi.single_apply]
  change (mlJacobianK W x q t j *ᵥ u.ofLp) d = (T u).ofLp d; conv_rhs => rw [hu, map_sum]
  change ∑ d' : Fin D, (T (PiLp.single 2 d' 1)).ofLp d * u.ofLp d' =
    (∑ d' : Fin D, T (u.ofLp d' • PiLp.single 2 d' 1)).ofLp d; simp [map_smul, mul_comm]
theorem l2OpNorm_mlJacobianK (W : MultiLayerSSMWeights Q N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) (q : Fin Q) (t j : Fin S) :
    (mlJacobianK W x q t j).l2OpNorm =
      ‖ssmInputOutputCLM (W.ofLp q) (multiLayerInput W x q.val) t j‖ := by
  rw [Matrix.l2OpNorm_def]; exact congrArg norm (toEuclideanRectCLM_mlJacobianK W x q t j)
theorem ssmStatePrefix_update_of_le (W_q : SSMWeights N D) (x : Fin S → EuclideanSpace ℝ (Fin D))
    (j : Fin S) (z : EuclideanSpace ℝ (Fin D)) {k : ℕ} (hkj : k ≤ j.val) :
    ssmStatePrefix W_q (Function.update x j z) k = ssmStatePrefix W_q x k := by
  induction k with
  | zero => rw [ssmStatePrefix_zero, ssmStatePrefix_zero]
  | succ k ih =>
    have hk : k < S := by omega
    have hne : (⟨k, hk⟩ : Fin S) ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    rw [ssmStatePrefix_succ_of_lt _ _ hk, ssmStatePrefix_succ_of_lt _ _ hk,
      Function.update_of_ne hne, ih (Nat.le_of_succ_le hkj)]
theorem ssmHiddenState_update_of_lt (W_q : SSMWeights N D) (x : Fin S → EuclideanSpace ℝ (Fin D))
    {t j : Fin S} (htj : t < j) (z : EuclideanSpace ℝ (Fin D)) :
    ssmHiddenState W_q (Function.update x j z) t = ssmHiddenState W_q x t := by
  rw [ssmHiddenState_def, ssmHiddenState_def]; exact ssmStatePrefix_update_of_le W_q x j z htj
theorem ssmOutput_update_of_lt (W_q : SSMWeights N D) (x : Fin S → EuclideanSpace ℝ (Fin D))
    {t j : Fin S} (htj : t < j) (z : EuclideanSpace ℝ (Fin D)) :
    ssmOutput W_q (Function.update x j z) t = ssmOutput W_q x t := by
  rw [ssmOutput_def, ssmOutput_def, ssmHiddenState_update_of_lt W_q x htj z,
    Function.update_of_ne (ne_of_lt htj)]
theorem ssmInputOutputCLM_eq_zero_of_lt (W_q : SSMWeights N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) {t j : Fin S} (htj : t < j) :
    ssmInputOutputCLM W_q x t j = 0 := by
  rw [ssmInputOutputCLM_def]; simp_rw [ssmOutput_update_of_lt W_q x htj]; exact fderiv_const_apply _
theorem mlJacobianK_eq_zero_of_lt (W : MultiLayerSSMWeights Q N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) (q : Fin Q) {t j : Fin S} (htj : t < j) :
    mlJacobianK W x q t j = 0 := by
  ext d d'; rw [mlJacobianK_apply, ssmInputOutputCLM_eq_zero_of_lt _ _ htj]; simp
end CausalityAndJacobianK

private theorem differentiableAt_matrix {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite m] [Finite n] {Φ : E → Matrix m n ℝ} {z : E} :
    DifferentiableAt ℝ Φ z ↔ ∀ i j, DifferentiableAt ℝ (fun z' ↦ Φ z' i j) z := by
  cases nonempty_fintype m; cases nonempty_fintype n
  exact differentiableAt_pi.trans (forall_congr' fun _ ↦ differentiableAt_pi)
private theorem fderiv_matrix_apply {E m n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Finite m] [Finite n] {Φ : E → Matrix m n ℝ} {z u : E} (hΦ : DifferentiableAt ℝ Φ z)
    (i : m) (j : n) : fderiv ℝ Φ z u i j = fderiv ℝ (fun z' ↦ Φ z' i j) z u := by
  cases nonempty_fintype m; cases nonempty_fintype n
  rw [(hasFDerivAt_pi'.mp (hasFDerivAt_pi'.mp hΦ.hasFDerivAt i) j).fderiv]; rfl
private theorem frobeniusNorm_outer_eq {N D : ℕ} (u : EuclideanSpace ℝ (Fin N))
    (v : EuclideanSpace ℝ (Fin D)) :
    frobeniusNorm (Matrix.of fun n d ↦ u.ofLp n * v.ofLp d) = ‖u‖ * ‖v‖ := by
  refine (sq_eq_sq₀ (frobeniusNorm_nonneg _) (by positivity)).mp ?_
  rw [frobeniusNorm_sq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by simp [Real.norm_eq_abs, sq_abs, mul_pow]
private theorem frobeniusNorm_outer_mul_diag_le {N D : ℕ} {u : EuclideanSpace ℝ (Fin N)}
    {v x : EuclideanSpace ℝ (Fin D)} {a b c : ℝ} (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) (hx : ‖x‖ ≤ c)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : frobeniusNorm (Matrix.of (fun n d ↦ u.ofLp n * v.ofLp d) *
      Matrix.diagonal (fun d ↦ x.ofLp d)) ≤ a * b * c := by
  let X : Matrix (Fin N) (Fin D) ℝ := Matrix.of fun _ d ↦ x.ofLp d
  let P : Matrix (Fin N) (Fin D) ℝ := Matrix.of fun n d ↦ u.ofLp n * v.ofLp d
  rw [show P * Matrix.diagonal (fun d ↦ x.ofLp d) = Matrix.hadamard X P by
    ext n d; simp [P, X, Matrix.mul_diagonal, Matrix.hadamard_apply, mul_comm]]
  have h0 : frobeniusNorm (Matrix.hadamard X P) ≤ ‖u‖ * ‖v‖ * ‖x‖ :=
    ((frobeniusNorm_hadamard_le_norm_mul X P).trans (mul_le_mul_of_nonneg_right
      ((Matrix.norm_le_iff (norm_nonneg x)).mpr fun _ d ↦ PiLp.norm_apply_le x d)
      (frobeniusNorm_nonneg P))).trans_eq (by rw [frobeniusNorm_outer_eq]; ring)
  exact h0.trans <| mul_le_mul (mul_le_mul hu hv (norm_nonneg _) ha) hx (norm_nonneg _)
    (mul_nonneg ha hb)
private theorem norm_transpose_rectCLM_le {N D : ℕ} (M : Matrix (Fin N) (Fin D) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) : ‖Mᵀ.toEuclideanRectCLM v‖ ≤ frobeniusNorm M * ‖v‖ :=
  (Mᵀ.toEuclideanRectCLM.le_opNorm v).trans (mul_le_mul_of_nonneg_right
    (by rw [← Matrix.l2OpNorm_def, Matrix.l2OpNorm_transpose]; exact l2OpNorm_le_frobeniusNorm M)
    (norm_nonneg v))

section DerivAtTok
variable {D : ℕ} (z u : EuclideanSpace ℝ (Fin D)) {f g : EuclideanSpace ℝ (Fin D) → ℝ} {df dg : ℝ}
private def derivAtTok (f : EuclideanSpace ℝ (Fin D) → ℝ) (df : ℝ) : Prop :=
  DifferentiableAt ℝ f z ∧ fderiv ℝ f z u = df
private theorem derivAtTok_const (c : ℝ) : derivAtTok z u (fun _ ↦ c) 0 :=
  ⟨differentiableAt_const c, by simp⟩
private theorem derivAtTok_coord (d : Fin D) : derivAtTok z u (fun w ↦ w.ofLp d) (u.ofLp d) :=
  let hd : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin D) ↦ w) z := differentiableAt_id
  ⟨differentiableAt_piLp 2 |>.mp hd d, by simpa using hd.fderiv_piLp_apply d u⟩
private theorem derivAtTok_add (hf : derivAtTok z u f df) (hg : derivAtTok z u g dg) :
    derivAtTok z u (fun w ↦ f w + g w) (df + dg) :=
  ⟨hf.1.add hg.1, by rw [fderiv_fun_add hf.1 hg.1, add_apply, hf.2, hg.2]⟩
private theorem derivAtTok_mul (hf : derivAtTok z u f df) (hg : derivAtTok z u g dg) :
    derivAtTok z u (fun w ↦ f w * g w) (df * g z + f z * dg) := ⟨hf.1.mul hg.1, by
  rw [fderiv_fun_mul hf.1 hg.1]; simp only [add_apply, smul_apply, smul_eq_mul, hf.2, hg.2]; ring⟩
private theorem derivAtTok_sum {ι : Type*} (s : Finset ι) {F : ι → EuclideanSpace ℝ (Fin D) → ℝ}
    {dF : ι → ℝ} (hf : ∀ i ∈ s, derivAtTok z u (F i) (dF i)) :
    derivAtTok z u (fun w ↦ ∑ i ∈ s, F i w) (∑ i ∈ s, dF i) :=
  ⟨DifferentiableAt.fun_sum fun i hi ↦ (hf i hi).1, by
    rw [fderiv_fun_sum fun i hi ↦ (hf i hi).1, sum_apply]
    exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).2⟩
private theorem derivAtTok_comp {ϕ : ℝ → ℝ} {dϕ : ℝ} (hϕ : HasDerivAt ϕ dϕ (f z))
    (hf : derivAtTok z u f df) : derivAtTok z u (fun w ↦ ϕ (f w)) (dϕ * df) :=
  ⟨hϕ.differentiableAt.comp z hf.1, by
    change fderiv ℝ (ϕ ∘ f) z u = _
    rw [(hϕ.comp_hasFDerivAt z hf.1.hasFDerivAt).fderiv, smul_apply, smul_eq_mul, hf.2]⟩
private theorem derivAtTok_of_piLp {m : ℕ}
    {F : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin m)} (hf : ContDiff ℝ 2 F) (i : Fin m) :
    derivAtTok z u (fun w ↦ (F w).ofLp i) ((fderiv ℝ F z u).ofLp i) :=
  let hd := hf.differentiable (by decide) z
  ⟨differentiableAt_piLp 2 |>.mp hd i, hd.fderiv_piLp_apply i u⟩
private theorem derivAtTok_of_mat {m n : ℕ}
    {F : EuclideanSpace ℝ (Fin D) → Matrix (Fin m) (Fin n) ℝ} (hf : ContDiff ℝ 2 F)
    (i : Fin m) (j : Fin n) : derivAtTok z u (fun w ↦ F w i j) (fderiv ℝ F z u i j) :=
  let hd := hf.differentiable (by decide) z
  ⟨differentiableAt_matrix.mp hd i j, (fderiv_matrix_apply hd i j).symm⟩
private theorem derivAtTok_rectCLM {m : ℕ} (M : Matrix (Fin m) (Fin D) ℝ) (i : Fin m) :
    derivAtTok z u (fun w ↦ (M.toEuclideanRectCLM w).ofLp i) ((M.toEuclideanRectCLM u).ofLp i) := by
  have hEq (w) : (M.toEuclideanRectCLM w).ofLp i = ∑ d : Fin D, M i d * w.ofLp d := by
    change (M *ᵥ w.ofLp) i = _; simp [Matrix.mulVec, dotProduct]
  have h := derivAtTok_sum z u Finset.univ fun d _ ↦
    derivAtTok_mul z u (derivAtTok_const z u (M i d)) (derivAtTok_coord z u d)
  simp_rw [hEq]; exact ⟨h.1, h.2.trans (by simp)⟩
end DerivAtTok

section SingleLayerInputSensitivity
variable {N D : ℕ} {γ δ L_x : ℝ} {Z : Set (SeqPair D)} {W_q : SSMWeights N D} {ξ : SeqPair D}
theorem norm_fderiv_ssmDelta_right_le (W_q : SSMWeights N D) (z u : EuclideanSpace ℝ (Fin D)) :
    ‖fderiv ℝ (ssmDelta W_q) z u‖ ≤ (wDelta W_q).l2OpNorm * ‖u‖ := by
  set v := (wDelta W_q).toEuclideanRectCLM u
  refine ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg v)).mp ?_).trans
    ((wDelta W_q).toEuclideanRectCLM.le_opNorm u)
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]; refine Finset.sum_le_sum fun d _ ↦ ?_
  have hd := (contDiff_ssmDelta_right (k := 2) W_q).differentiable (by decide) z
  change ‖(fderiv ℝ (ssmDelta W_q) z u).ofLp d‖ ^ 2 ≤ ‖v.ofLp d‖ ^ 2
  rw [← hd.fderiv_piLp_apply d u]; simp_rw [ssmDelta_def, softplusVec_ofLp]
  rw [(derivAtTok_comp z u (Real.hasDerivAt_softplus _)
    (derivAtTok_rectCLM z u (wDelta W_q) d)).2, norm_mul, Real.norm_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _)
    ((div_le_one (by positivity)).mpr (by linarith))) 2
theorem frobeniusNorm_fderiv_ssmBarA_right_le (hγ : 0 < γ) (hδ : 0 < δ)
    (hStab : W_q ∈ ssmStabilitySet N D γ δ Z) (hξ : ξ ∈ Z) (j : Fin ξ.len)
    (u : EuclideanSpace ℝ (Fin D)) : frobeniusNorm (fderiv ℝ (ssmBarA W_q) (ξ.inputs j) u) ≤
      Real.exp (-γ * δ) * ‖vecA W_q‖ * (wDelta W_q).l2OpNorm * ‖u‖ := by
  set xj := ξ.inputs j
  let Z0 := Matrix.of fun n d ↦ (vecA W_q).ofLp n * (fderiv ℝ (ssmDelta W_q) xj u).ofLp d
  have hEq : fderiv ℝ (ssmBarA W_q) xj u = Matrix.hadamard (ssmBarA W_q xj) Z0 := by
    ext n d
    rw [fderiv_matrix_apply ((contDiff_ssmBarA_right (k := 2) W_q).differentiable (by decide) xj)]
    simp_rw [ssmBarA_apply]; rw [(derivAtTok_comp xj u (Real.hasDerivAt_exp _) (derivAtTok_mul xj u
      (derivAtTok_const xj u ((vecA W_q).ofLp n))
      (derivAtTok_of_piLp xj u (contDiff_ssmDelta_right W_q) d))).2]
    simp [Matrix.hadamard_apply, Z0, ssmBarA_apply]
  have hZ0 : frobeniusNorm Z0 ≤ ‖vecA W_q‖ * ((wDelta W_q).l2OpNorm * ‖u‖) := by
    rw [frobeniusNorm_outer_eq]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_ssmDelta_right_le W_q xj u) (norm_nonneg _)
  rw [hEq]; exact ((frobeniusNorm_hadamard_le_norm_mul _ _).trans <|
    mul_le_mul (norm_ssmBarA_le_rho hγ hδ hStab hξ j) hZ0 (frobeniusNorm_nonneg _)
      (Real.exp_pos _).le).trans_eq (by ring)
theorem frobeniusNorm_fderiv_ssmHiddenState_update_self_le (hγ : 0 < γ) (hδ : 0 < δ)
    (hStab : W_q ∈ ssmStabilitySet N D γ δ Z) (hIn : SeqTokenNormLe Z L_x) (hξ : ξ ∈ Z)
    (j : Fin ξ.len) (u : EuclideanSpace ℝ (Fin D)) :
    frobeniusNorm (fderiv ℝ (fun z ↦ ssmHiddenState W_q (Function.update ξ.inputs j z) j)
      (ξ.inputs j) u) ≤ ssmLambdaX W_q L_x (Real.exp (-γ * δ)) * ‖u‖ := by
  set xj := ξ.inputs j; set ρ := Real.exp (-γ * δ); set hprev := ssmStatePrefix W_q ξ.inputs j.val
  have hxj : ‖xj‖ ≤ L_x := (hIn.2 ξ hξ).2 j; have hLx0 := hIn.1.le
  have hwD0 := (wDelta W_q).l2OpNorm_nonneg; have hwB0 := (wB W_q).l2OpNorm_nonneg
  have hKD0 := ssmKDelta_nonneg W_q hLx0
  let B1 := Matrix.of fun n d ↦ (ssmVecB W_q u).ofLp n * (ssmDelta W_q xj).ofLp d
  let B2 := Matrix.of fun n d ↦ (ssmVecB W_q xj).ofLp n * (fderiv ℝ (ssmDelta W_q) xj u).ofLp d
  have hdH : DifferentiableAt ℝ
      (fun z ↦ ssmHiddenState W_q (Function.update ξ.inputs j z) j) xj :=
    ((contDiff_ssmHiddenState_right (m := 2) W_q j).comp
      (contDiff_updateToken ξ.inputs j)).differentiable (by decide) xj
  have hfderiv : fderiv ℝ (fun z ↦ ssmHiddenState W_q (Function.update ξ.inputs j z) j) xj u =
      Matrix.hadamard (fderiv ℝ (ssmBarA W_q) xj u) hprev +
        (B1 * Matrix.diagonal (fun d ↦ xj.ofLp d) + B2 * Matrix.diagonal (fun d ↦ xj.ofLp d)) +
        ssmBarB W_q xj * Matrix.diagonal (fun d ↦ u.ofLp d) := by
    ext n d; rw [fderiv_matrix_apply hdH,
      show (fun z ↦ ssmHiddenState W_q (Function.update ξ.inputs j z) j n d) = fun z ↦
        ssmBarA W_q z n d * hprev n d + (((wB W_q).toEuclideanRectCLM z).ofLp n *
          (ssmDelta W_q z).ofLp d) * z.ofLp d from funext fun z ↦ by
        rw [ssmHiddenState_def, ssmStatePrefix_succ_of_lt _ _ j.isLt,
          ssmStatePrefix_update_of_le W_q ξ.inputs j z le_rfl,
          show (⟨j.val, j.isLt⟩ : Fin ξ.len) = j from Fin.ext rfl, Function.update_self]
        simp [hprev, Matrix.hadamard_apply, Matrix.mul_diagonal, ssmBarB_apply, ssmVecB_def],
      (derivAtTok_add xj u (derivAtTok_mul xj u (derivAtTok_of_mat xj u (contDiff_ssmBarA_right W_q)
        n d) (derivAtTok_const xj u (hprev n d))) (derivAtTok_mul xj u (derivAtTok_mul xj u
          (derivAtTok_rectCLM xj u (wB W_q) n) (derivAtTok_of_piLp xj u (contDiff_ssmDelta_right
            W_q) d)) (derivAtTok_coord xj u d))).2]
    simp [Matrix.hadamard_apply, Matrix.mul_diagonal, B1, B2, ssmBarB_apply, ssmVecB_def, add_mul,
      add_assoc]
  have hT1 := (frobeniusNorm_hadamard_le (fderiv ℝ (ssmBarA W_q) xj u) hprev).trans <|
    mul_le_mul (frobeniusNorm_fderiv_ssmBarA_right_le hγ hδ hStab hξ j u)
      (frobeniusNorm_ssmStatePrefix_le hγ hδ hStab hIn hξ j.val) (frobeniusNorm_nonneg _)
      (by positivity)
  have hBu : ‖ssmVecB W_q u‖ ≤ (wB W_q).l2OpNorm * ‖u‖ := (wB W_q).toEuclideanRectCLM.le_opNorm u
  have hBx : ‖ssmVecB W_q xj‖ ≤ (wB W_q).l2OpNorm * L_x :=
    ((wB W_q).toEuclideanRectCLM.le_opNorm xj).trans (mul_le_mul_of_nonneg_left hxj hwB0)
  have hB1 := frobeniusNorm_outer_mul_diag_le hBu (norm_ssmDelta_le W_q hxj) hxj (by positivity)
    hKD0
  have hB2 := frobeniusNorm_outer_mul_diag_le hBx (norm_fderiv_ssmDelta_right_le W_q xj u) hxj
    (by positivity) (by positivity)
  have hT3 := frobeniusNorm_outer_mul_diag_le hBx (norm_ssmDelta_le W_q hxj) (le_refl ‖u‖)
    (by positivity) hKD0
  rw [hfderiv]
  exact (((frobeniusNorm_add_le _ _).trans (add_le_add (frobeniusNorm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add hT1 ((frobeniusNorm_add_le _ _).trans (add_le_add hB1 hB2)))
      hT3)).trans_eq (by rw [ssmLambdaX_def, ssmH_def]; dsimp [ρ]; rw [neg_mul]; ring)
theorem frobeniusNorm_fderiv_ssmHiddenState_update_le (hγ : 0 < γ) (hδ : 0 < δ)
    (hStab : W_q ∈ ssmStabilitySet N D γ δ Z) (hIn : SeqTokenNormLe Z L_x) (hξ : ξ ∈ Z)
    {t j : Fin ξ.len} (hjt : j ≤ t) (u : EuclideanSpace ℝ (Fin D)) :
    frobeniusNorm (fderiv ℝ (fun z ↦ ssmHiddenState W_q (Function.update ξ.inputs j z) t)
      (ξ.inputs j) u) ≤
      ssmLambdaX W_q L_x (Real.exp (-γ * δ)) * (Real.exp (-γ * δ)) ^ (t.val - j.val) * ‖u‖ := by
  set ρ := Real.exp (-γ * δ); set xj := ξ.inputs j
  have hrec (m : ℕ) : j.val + 1 + m ≤ ξ.len → frobeniusNorm (fderiv ℝ
      (fun z ↦ ssmStatePrefix W_q (Function.update ξ.inputs j z) (j.val + 1 + m)) xj u) ≤
      ssmLambdaX W_q L_x ρ * ρ ^ m * ‖u‖ := by
    induction m with
    | zero =>
      intro _; simp_rw [Nat.add_zero, ← ssmHiddenState_def, pow_zero, mul_one]
      exact frobeniusNorm_fderiv_ssmHiddenState_update_self_le hγ hδ hStab hIn hξ j u
    | succ m ih =>
      intro hm; let k := j.val + 1 + m; have hk : k < ξ.len := by omega
      have hne : (⟨k, hk⟩ : Fin ξ.len) ≠ j := fun h ↦ by
        have := congrArg Fin.val h; dsimp [k] at this; omega
      have hd1 : DifferentiableAt ℝ
          (fun z ↦ ssmStatePrefix W_q (Function.update ξ.inputs j z) (k + 1)) xj :=
        ((contDiff_ssmStatePrefix_right (m := 2) W_q (k + 1)).comp
          (contDiff_updateToken ξ.inputs j)).differentiable (by decide) xj
      have hdk : ContDiff ℝ 2 (fun z ↦ ssmStatePrefix W_q (Function.update ξ.inputs j z) k) :=
        (contDiff_ssmStatePrefix_right W_q k).comp (contDiff_updateToken ξ.inputs j)
      have hEq : fderiv ℝ (fun z ↦ ssmStatePrefix W_q (Function.update ξ.inputs j z) (k + 1))
          xj u = Matrix.hadamard (ssmBarA W_q (ξ.inputs ⟨k, hk⟩))
            (fderiv ℝ (fun z ↦ ssmStatePrefix W_q (Function.update ξ.inputs j z) k) xj u) := by
        ext n d; rw [fderiv_matrix_apply hd1,
          show (fun z ↦ ssmStatePrefix W_q (Function.update ξ.inputs j z) (k + 1) n d) = fun z ↦
            ssmBarA W_q (ξ.inputs ⟨k, hk⟩) n d *
              ssmStatePrefix W_q (Function.update ξ.inputs j z) k n d +
              ssmBarB W_q (ξ.inputs ⟨k, hk⟩) n d * (ξ.inputs ⟨k, hk⟩).ofLp d from funext fun z ↦ by
            rw [ssmStatePrefix_succ_of_lt _ _ hk, Function.update_of_ne hne]
            simp [Matrix.hadamard_apply, Matrix.mul_diagonal],
          (derivAtTok_add xj u (derivAtTok_mul xj u (derivAtTok_const xj u _)
            (derivAtTok_of_mat xj u hdk n d)) (derivAtTok_const xj u _)).2]
        simp [Matrix.hadamard_apply]
      change frobeniusNorm (fderiv ℝ
        (fun z ↦ ssmStatePrefix W_q (Function.update ξ.inputs j z) (k + 1)) xj u) ≤ _
      rw [hEq]; exact ((frobeniusNorm_hadamard_le_norm_mul _ _).trans <|
        mul_le_mul (norm_ssmBarA_le_rho hγ hδ hStab hξ ⟨k, hk⟩) (ih (by omega))
          (frobeniusNorm_nonneg _) (Real.exp_pos _).le).trans_eq (by rw [pow_succ]; ring)
  have h_idx : j.val + 1 + (t.val - j.val) = t.val + 1 := by have : j.val ≤ t.val := hjt; omega
  have hres := hrec (t.val - j.val) (by rw [h_idx]; exact t.isLt)
  rw [h_idx] at hres; simp_rw [← ssmHiddenState_def] at hres; exact hres
theorem ssmInputOutputCLM_apply_eq {S : ℕ} (W_q : SSMWeights N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) (t j : Fin S) (u : EuclideanSpace ℝ (Fin D)) :
    ssmInputOutputCLM W_q x t j u =
      (fderiv ℝ (fun z ↦ ssmHiddenState W_q (Function.update x j z) t) (x j) u)ᵀ.toEuclideanRectCLM
        (ssmVecC W_q (x t)) +
      if j = t then (ssmHiddenState W_q x t)ᵀ.toEuclideanRectCLM (ssmVecC W_q u) else 0 := by
  have hdO : DifferentiableAt ℝ (fun z ↦ ssmOutput W_q (Function.update x j z) t) (x j) :=
    ((contDiff_ssmOutput_right (m := 2) W_q t).comp
      (contDiff_updateToken x j)).differentiable (by decide) (x j)
  have hH_cd : ContDiff ℝ 2 (fun z ↦ ssmHiddenState W_q (Function.update x j z) t) :=
    (contDiff_ssmHiddenState_right W_q t).comp (contDiff_updateToken x j)
  have hC (n : Fin N) : derivAtTok (x j) u
      (fun z ↦ (ssmVecC W_q (Function.update x j z t)).ofLp n)
      (if j = t then (ssmVecC W_q u).ofLp n else 0) := by
    by_cases hjt : j = t
    · subst hjt; simp only [↓reduceIte, Function.update_self, ssmVecC_def]
      exact derivAtTok_rectCLM (x j) u (wC W_q) n
    · simp only [hjt, ↓reduceIte, Function.update_of_ne (Ne.symm hjt)]
      exact derivAtTok_const (x j) u _
  ext d; rw [ssmInputOutputCLM_def, ← hdO.fderiv_piLp_apply d u]
  change fderiv ℝ (fun z ↦ (ssmOutput W_q (Function.update x j z) t).ofLp d) (x j) u = _
  simp_rw [ssmOutput_ofLp]; rw [(derivAtTok_sum (x j) u Finset.univ fun n _ ↦
    derivAtTok_mul (x j) u (derivAtTok_of_mat (x j) u hH_cd n d) (hC n)).2, Function.update_eq_self]
  by_cases hjt : j = t
  · subst hjt; simp only [↓reduceIte, WithLp.ofLp_add]
    change _ = ((fderiv ℝ (fun z ↦ ssmHiddenState W_q (Function.update x j z) j) (x j) u)ᵀ *ᵥ
      (ssmVecC W_q (x j)).ofLp) d + ((ssmHiddenState W_q x j)ᵀ *ᵥ (ssmVecC W_q u).ofLp) d
    simp [Matrix.mulVec, dotProduct, ← Finset.sum_add_distrib]
  · simp only [hjt, ↓reduceIte, add_zero]
    change _ = ((fderiv ℝ (fun z ↦ ssmHiddenState W_q (Function.update x j z) t) (x j) u)ᵀ *ᵥ
      (ssmVecC W_q (x t)).ofLp) d; simp [Matrix.mulVec, dotProduct]
theorem norm_ssmInputOutputCLM_le (hγ : 0 < γ) (hδ : 0 < δ)
    (hStab : W_q ∈ ssmStabilitySet N D γ δ Z) (hIn : SeqTokenNormLe Z L_x) (hξ : ξ ∈ Z)
    {t j : Fin ξ.len} (hjt : j ≤ t) : ‖ssmInputOutputCLM W_q ξ.inputs t j‖ ≤
      (wC W_q).l2OpNorm * L_x * ssmLambdaX W_q L_x (Real.exp (-γ * δ)) *
        (Real.exp (-γ * δ)) ^ (t.val - j.val) +
      if j = t then (wC W_q).l2OpNorm * ssmH W_q L_x (Real.exp (-γ * δ)) else 0 := by
  set ρ := Real.exp (-γ * δ); have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith); have hLx0 : 0 ≤ L_x := hIn.1.le
  have hwC0 := (wC W_q).l2OpNorm_nonneg; have hH0 := ssmH_nonneg W_q hLx0 hρ1
  have hLam0 := ssmLambdaX_nonneg W_q hLx0 hρ0 hρ1
  refine opNorm_le_bound _ (by split_ifs <;> positivity) fun u ↦ ?_; rw [ssmInputOutputCLM_apply_eq]
  have hCx : ‖ssmVecC W_q (ξ.inputs t)‖ ≤ (wC W_q).l2OpNorm * L_x :=
    ((wC W_q).toEuclideanRectCLM.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left ((hIn.2 ξ hξ).2 t) hwC0)
  have h1 := (norm_transpose_rectCLM_le _ _).trans <|
    mul_le_mul (frobeniusNorm_fderiv_ssmHiddenState_update_le hγ hδ hStab hIn hξ hjt u) hCx
      (norm_nonneg _) (by positivity)
  have h2 : ‖if j = t then (ssmHiddenState W_q ξ.inputs t)ᵀ.toEuclideanRectCLM (ssmVecC W_q u)
      else 0‖ ≤ (if j = t then (wC W_q).l2OpNorm * ssmH W_q L_x ρ else 0) * ‖u‖ := by
    split_ifs
    · exact ((norm_transpose_rectCLM_le _ _).trans <| mul_le_mul
        (frobeniusNorm_ssmHiddenState_le hγ hδ hStab hIn hξ t)
        ((wC W_q).toEuclideanRectCLM.le_opNorm u) (norm_nonneg _) hH0).trans_eq
        (by rw [ssmH_def, ← Matrix.l2OpNorm_def]; dsimp [ρ]; rw [neg_mul]; ring)
    · simp
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by dsimp [ρ]; ring))
private theorem geom_sum_le_inv_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (K : ℕ) :
    ∑ m ∈ Finset.range K, ρ ^ m ≤ 1 / (1 - ρ) := by
  rw [le_div_iff₀' (sub_pos.mpr hρ1)]
  have : (1 - ρ) * ∑ m ∈ Finset.range K, ρ ^ m = 1 - ρ ^ K := by
    induction K with | zero => simp | succ K ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
  linarith [pow_nonneg hρ0 K]
theorem sum_norm_ssmInputOutputCLM_le (hγ : 0 < γ) (hδ : 0 < δ)
    (hStab : W_q ∈ ssmStabilitySet N D γ δ Z) (hIn : SeqTokenNormLe Z L_x) (hξ : ξ ∈ Z)
    (t : Fin ξ.len) : ∑ j : Fin ξ.len, ‖ssmInputOutputCLM W_q ξ.inputs t j‖ ≤
      ssmKappa W_q L_x (Real.exp (-γ * δ)) := by
  set ρ := Real.exp (-γ * δ); have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith); have h1ρ := sub_pos.mpr hρ1
  set c1 := (wC W_q).l2OpNorm * L_x * ssmLambdaX W_q L_x ρ
  set c2 := (wC W_q).l2OpNorm * ssmH W_q L_x ρ
  have hc1 : 0 ≤ c1 := mul_nonneg (mul_nonneg (wC W_q).l2OpNorm_nonneg hIn.1.le)
    (ssmLambdaX_nonneg W_q hIn.1.le hρ0 hρ1)
  have hfilt : ∑ j : Fin ξ.len, ‖ssmInputOutputCLM W_q ξ.inputs t j‖ =
      ∑ j ∈ Finset.univ.filter (· ≤ t), ‖ssmInputOutputCLM W_q ξ.inputs t j‖ :=
    (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ by
      rw [ssmInputOutputCLM_eq_zero_of_lt _ _ (lt_of_not_ge fun hle ↦
        hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩)), norm_zero]).symm
  have hgeom : (∑ j ∈ Finset.univ.filter (· ≤ t), ρ ^ (t.val - j.val)) ≤
      ∑ m ∈ Finset.range (t.val + 1), ρ ^ m := by
    rw [← Finset.sum_image fun j₁ hj₁ j₂ hj₂ h ↦ Fin.ext (by
      have : j₁.val ≤ t.val := (Finset.mem_filter.mp hj₁).2
      have : j₂.val ≤ t.val := (Finset.mem_filter.mp hj₂).2; omega)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (fun m hm ↦ by
      rcases Finset.mem_image.mp hm with ⟨j, _, rfl⟩; exact Finset.mem_range.mpr (by omega))
      fun _ _ _ ↦ pow_nonneg hρ0 _
  calc ∑ j : Fin ξ.len, ‖ssmInputOutputCLM W_q ξ.inputs t j‖
    _ ≤ c1 * (∑ j ∈ Finset.univ.filter (· ≤ t), ρ ^ (t.val - j.val)) +
        ∑ j ∈ Finset.univ.filter (· ≤ t), if j = t then c2 else 0 := by
      rw [hfilt, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j hj ↦
        norm_ssmInputOutputCLM_le hγ hδ hStab hIn hξ (Finset.mem_filter.mp hj).2
    _ ≤ c1 * (1 / (1 - ρ)) + c2 := by
      rw [Finset.sum_ite_eq']; simp only [Finset.mem_filter, Finset.mem_univ, le_refl, and_self,
        ↓reduceIte]; exact add_le_add_left
        (mul_le_mul_of_nonneg_left (hgeom.trans (geom_sum_le_inv_one_sub hρ0 hρ1 _)) hc1) c2
    _ = ssmKappa W_q L_x ρ := by dsimp [c1, c2]; rw [ssmKappa_def]; field_simp [h1ρ.ne']; ring
theorem fderiv_ssmOutput_right_eq_sum {S : ℕ} (W_q : SSMWeights N D)
    (x dx : Fin S → EuclideanSpace ℝ (Fin D)) (t : Fin S) :
    fderiv ℝ (fun x' ↦ ssmOutput W_q x' t) x dx =
      ∑ j : Fin S, ssmInputOutputCLM W_q x t j (dx j) := by
  set G : (Fin S → EuclideanSpace ℝ (Fin D)) → EuclideanSpace ℝ (Fin D) :=
    fun x' ↦ ssmOutput W_q x' t
  have hG : DifferentiableAt ℝ G x :=
    (contDiff_ssmOutput_right (m := 2) W_q t).differentiable (by decide) x
  have hdx : dx = ∑ j : Fin S, Pi.single j (dx j) := by ext i; simp [Pi.single_apply]
  conv_lhs => rw [hdx, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hG' : HasFDerivAt G (fderiv ℝ G x) (Function.update x j (x j)) := by
    rw [Function.update_eq_self]; exact hG.hasFDerivAt
  have hcomp := hG'.comp (x j) (hasFDerivAt_update (𝕜 := ℝ) x (x j))
  have hEq : (fun z ↦ ssmOutput W_q (Function.update x j z) t) = G ∘ Function.update x j := rfl
  rw [ssmInputOutputCLM_def, hEq, hcomp.fderiv, comp_apply]; congr 1; ext i
  by_cases hij : i = j <;> simp [hij, pi_apply]
theorem norm_fderiv_ssmOutput_right_le {M : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hM : 0 ≤ M)
    (hStab : W_q ∈ ssmStabilitySet N D γ δ Z) (hIn : SeqTokenNormLe Z L_x) (hξ : ξ ∈ Z)
    {dx : Fin ξ.len → EuclideanSpace ℝ (Fin D)} (hdx : ∀ j : Fin ξ.len, ‖dx j‖ ≤ M)
    (t : Fin ξ.len) : ‖fderiv ℝ (fun x' ↦ ssmOutput W_q x' t) ξ.inputs dx‖ ≤
      ssmKappa W_q L_x (Real.exp (-γ * δ)) * M := by
  rw [fderiv_ssmOutput_right_eq_sum]
  refine ((norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ ↦
    ((ssmInputOutputCLM W_q ξ.inputs t j).le_opNorm (dx j)).trans
      (mul_le_mul_of_nonneg_left (hdx j) (norm_nonneg _))).trans_eq
    (Finset.sum_mul _ _ _).symm)).trans
    (mul_le_mul_of_nonneg_right (sum_norm_ssmInputOutputCLM_le hγ hδ hStab hIn hξ t) hM)
end SingleLayerInputSensitivity

/-! ### Layerwise Backpropagation Induction and Multi-Layer Gradient Norm Bound -/

section MultiLayerBackprop
variable {Q N D : ℕ} {γ δ L_x : Fin Q → ℝ} {Z : Set (SeqPair D)} {W : MultiLayerSSMWeights Q N D}
  {ξ : SeqPair D}
private theorem layer_stab (hStab : W ∈ multiLayerStabilitySet Q N D γ δ Z) (hξ : ξ ∈ Z)
    (q : Fin Q) : W.ofLp q ∈ ssmStabilitySet N D (γ q) (δ q)
      {⟨ξ.len, multiLayerInput W ξ.inputs q.val, ξ.targets⟩} :=
  ⟨hStab.1 q, fun _ hmem t' d ↦ by subst hmem; exact hStab.2 q ξ hξ t' d⟩
theorem norm_ssmBarA_multiLayer_le_mlRho (q : Fin Q) (hγ : 0 < γ q) (hδ : 0 < δ q)
    (hStab : W ∈ multiLayerStabilitySet Q N D γ δ Z) (hξ : ξ ∈ Z) (t : Fin ξ.len) :
    ‖ssmBarA (W.ofLp q) (multiLayerInput W ξ.inputs q.val t)‖ ≤ mlRho γ δ q :=
  let ξ_q : SeqPair D := ⟨ξ.len, multiLayerInput W ξ.inputs q.val, ξ.targets⟩
  norm_ssmBarA_le_rho hγ hδ (layer_stab hStab hξ q) (Set.mem_singleton ξ_q) t
private theorem layer_single_setup (hStab : W ∈ multiLayerStabilitySet Q N D γ δ Z)
    (hIn : LayerTokenNormLe Z W L_x) (hξ : ξ ∈ Z) (q : Fin Q) :
    let ξ_q : SeqPair D := ⟨ξ.len, multiLayerInput W ξ.inputs q.val, ξ.targets⟩
    W.ofLp q ∈ ssmStabilitySet N D (γ q) (δ q) {ξ_q} ∧ SeqTokenNormLe {ξ_q} (L_x q) :=
  ⟨layer_stab hStab hξ q,
   ⟨hIn.1 q, fun _ hmem ↦ by subst hmem; exact ⟨(hIn.2 ξ hξ).1, (hIn.2 ξ hξ).2 q⟩⟩⟩
theorem l2OpNorm_mlJacobianK_le (q : Fin Q) (hγ : 0 < γ q) (hδ : 0 < δ q)
    (hStab : W ∈ multiLayerStabilitySet Q N D γ δ Z) (hIn : LayerTokenNormLe Z W L_x)
    (hξ : ξ ∈ Z) {t j : Fin ξ.len} (hjt : j ≤ t) : (mlJacobianK W ξ.inputs q t j).l2OpNorm ≤
      (wC (W.ofLp q)).l2OpNorm * L_x q * mlLambdaX W L_x γ δ q * (mlRho γ δ q) ^ (t.val - j.val) +
      if j = t then (wC (W.ofLp q)).l2OpNorm * mlH W L_x γ δ q else 0 := by
  obtain ⟨hS, hI⟩ := layer_single_setup hStab hIn hξ q; rw [l2OpNorm_mlJacobianK]
  exact norm_ssmInputOutputCLM_le hγ hδ hS hI (Set.mem_singleton _) hjt
theorem sum_l2OpNorm_mlJacobianK_le_mlKappa (q : Fin Q) (hγ : 0 < γ q) (hδ : 0 < δ q)
    (hStab : W ∈ multiLayerStabilitySet Q N D γ δ Z) (hIn : LayerTokenNormLe Z W L_x)
    (hξ : ξ ∈ Z) (t : Fin ξ.len) :
    ∑ j : Fin ξ.len, (mlJacobianK W ξ.inputs q t j).l2OpNorm ≤ mlKappa W L_x γ δ q := by
  obtain ⟨hS, hI⟩ := layer_single_setup hStab hIn hξ q; simp_rw [l2OpNorm_mlJacobianK]
  exact sum_norm_ssmInputOutputCLM_le hγ hδ hS hI (Set.mem_singleton _) t
theorem multiLayerInput_updateLayer_of_le {S : ℕ} (W : MultiLayerSSMWeights Q N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) (q : Fin Q) (V_q : SSMWeights N D)
    {m : ℕ} (hmq : m ≤ q.val) :
    multiLayerInput (updateLayer W q V_q) x m = multiLayerInput W x m := by
  induction m with
  | zero => rw [multiLayerInput_zero, multiLayerInput_zero]
  | succ m ih =>
    have hm : m < Q := by omega
    have hne : (⟨m, hm⟩ : Fin Q) ≠ q := fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
    rw [multiLayerInput_succ_of_lt _ _ hm, multiLayerInput_succ_of_lt _ _ hm,
      updateLayer_ofLp_of_ne W V_q hne, ih (Nat.le_of_succ_le hmq)]
theorem frobeniusNorm_multiLayerHiddenState_le (q : Fin Q) (hγ : 0 < γ q) (hδ : 0 < δ q)
    (hStab : W ∈ multiLayerStabilitySet Q N D γ δ Z) (hIn : LayerTokenNormLe Z W L_x)
    (hξ : ξ ∈ Z) (t : Fin ξ.len) :
    frobeniusNorm (multiLayerHiddenState W ξ.inputs q t) ≤ mlH W L_x γ δ q := by
  obtain ⟨hS, hI⟩ := layer_single_setup hStab hIn hξ q; rw [multiLayerHiddenState_def]
  exact frobeniusNorm_ssmHiddenState_le hγ hδ hS hI (Set.mem_singleton _) t
theorem norm_fderiv_multiLayerOutput_own_le (q : Fin Q) (hγ : 0 < γ q) (hδ : 0 < δ q)
    (hStab : W ∈ multiLayerStabilitySet Q N D γ δ Z) (hIn : LayerTokenNormLe Z W L_x)
    (hξ : ξ ∈ Z) (t : Fin ξ.len) (U_q : SSMWeights N D) :
    ‖fderiv ℝ (fun V_q ↦ multiLayerOutput (updateLayer W q V_q) ξ.inputs q t) (W.ofLp q) U_q‖ ≤
      L_x q * (mlH W L_x γ δ q + (wC (W.ofLp q)).l2OpNorm * mlJ W L_x γ δ q) * ‖U_q‖ := by
  obtain ⟨hS, hI⟩ := layer_single_setup hStab hIn hξ q
  simp_rw [multiLayerOutput_def, updateLayer_ofLp_same,
    fun V_q ↦ multiLayerInput_updateLayer_of_le W ξ.inputs q V_q le_rfl]
  exact norm_fderiv_ssmOutput_le hγ hδ hS hI (Set.mem_singleton _) t U_q
private theorem norm_fderiv_multiLayerInput_updateLayer_le (hγ : ∀ r, 0 < γ r) (hδ : ∀ r, 0 < δ r)
    (hStab : W ∈ multiLayerStabilitySet Q N D γ δ Z) (hIn : LayerTokenNormLe Z W L_x)
    (hξ : ξ ∈ Z) (q : Fin Q) (U_q : SSMWeights N D) (d : ℕ) (hd : q.val + 1 + d ≤ Q)
    (t : Fin ξ.len) :
    ‖fderiv ℝ (fun V_q ↦ multiLayerInput (updateLayer W q V_q) ξ.inputs (q.val + 1 + d) t)
      (W.ofLp q) U_q‖ ≤ L_x q * (mlH W L_x γ δ q + (wC (W.ofLp q)).l2OpNorm * mlJ W L_x γ δ q) *
        (∏ q' ∈ Finset.univ.filter (fun q' : Fin Q ↦ q < q' ∧ q'.val < q.val + 1 + d),
          mlKappa W L_x γ δ q') * ‖U_q‖ := by
  set C_q := L_x q * (mlH W L_x γ δ q + (wC (W.ofLp q)).l2OpNorm * mlJ W L_x γ δ q)
  have hCq0 : 0 ≤ C_q := by
    have := hIn.1 q; have := mlH_nonneg W (hIn.1 q).le (hγ q) (hδ q)
    have := (wC (W.ofLp q)).l2OpNorm_nonneg; have := mlJ_nonneg W (hIn.1 q).le (hγ q) (hδ q)
    dsimp [C_q]; positivity
  induction d generalizing t with
  | zero =>
    have hemp : Finset.univ.filter (fun q' : Fin Q ↦ q < q' ∧ q'.val < q.val + 1 + 0) = ∅ := by
      rw [Finset.filter_eq_empty_iff]; intro q' _ ⟨h1, h2⟩; change q.val < q'.val at h1; omega
    rw [hemp, Finset.prod_empty, mul_one,
      show (fun V_q ↦ multiLayerInput (updateLayer W q V_q) ξ.inputs (q.val + 1 + 0) t) =
        fun V_q ↦ multiLayerOutput (updateLayer W q V_q) ξ.inputs q t from funext fun _ ↦ by
        rw [Nat.add_zero, multiLayerInput_succ_of_lt _ _ q.isLt, multiLayerOutput_def]]
    exact norm_fderiv_multiLayerOutput_own_le q (hγ q) (hδ q) hStab hIn hξ t U_q
  | succ d ih =>
    let m := q.val + 1 + d; have hm : m < Q := by omega
    let q_m : Fin Q := ⟨m, hm⟩
    set S_m := Finset.univ.filter (fun q' : Fin Q ↦ q < q' ∧ q'.val < m)
    have hSm0 : 0 ≤ ∏ q' ∈ S_m, mlKappa W L_x γ δ q' :=
      Finset.prod_nonneg fun q' _ ↦ mlKappa_nonneg W (hIn.1 q').le (hγ q') (hδ q')
    set F : SSMWeights N D → Fin ξ.len → EuclideanSpace ℝ (Fin D) :=
      fun V_q ↦ multiLayerInput (updateLayer W q V_q) ξ.inputs m
    have hF : DifferentiableAt ℝ F (W.ofLp q) := ((contDiff_multiLayerInput_left (m := 2) ξ.inputs
      m).comp (contDiff_updateLayer W q)).differentiable (by decide) (W.ofLp q)
    have hG : DifferentiableAt ℝ (fun x' ↦ ssmOutput (W.ofLp q_m) x' t) (F (W.ofLp q)) :=
      (contDiff_ssmOutput_right (m := 2) (W.ofLp q_m) t).differentiable (by decide) _
    change ‖fderiv ℝ (fun V_q ↦ multiLayerInput (updateLayer W q V_q) ξ.inputs (m + 1) t)
      (W.ofLp q) U_q‖ ≤ _
    rw [show (fun V_q ↦ multiLayerInput (updateLayer W q V_q) ξ.inputs (m + 1) t) =
      (fun x' ↦ ssmOutput (W.ofLp q_m) x' t) ∘ F from funext fun V_q ↦ by
        rw [Function.comp_apply, multiLayerInput_succ_of_lt _ _ hm,
          updateLayer_ofLp_of_ne W V_q (ne_of_gt (show q.val < m by omega))],
      fderiv_comp (W.ofLp q) hG hF, comp_apply,
      show F (W.ofLp q) = multiLayerInput W ξ.inputs m by simp [F]]
    obtain ⟨hS_m, hI_m⟩ := layer_single_setup hStab hIn hξ q_m
    have hdx (j : Fin ξ.len) : ‖fderiv ℝ F (W.ofLp q) U_q j‖ ≤
        C_q * (∏ q' ∈ S_m, mlKappa W L_x γ δ q') * ‖U_q‖ := by
      have hj : fderiv ℝ F (W.ofLp q) U_q j = fderiv ℝ (fun V_q ↦ F V_q j) (W.ofLp q) U_q := by
        rw [(hasFDerivAt_pi'.mp hF.hasFDerivAt j).fderiv]; rfl
      rw [hj]; exact ih (by omega) j
    have hstep := norm_fderiv_ssmOutput_right_le (hγ q_m) (hδ q_m) (by positivity) hS_m hI_m
      (Set.mem_singleton _) hdx t
    have hS_succ : Finset.univ.filter (fun q' : Fin Q ↦ q < q' ∧ q'.val < q.val + 1 + (d + 1)) =
        insert q_m S_m := by
      ext q'; simp only [S_m, q_m, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff, Fin.lt_def]; omega
    rw [hS_succ, Finset.prod_insert (by simp [S_m, q_m])]
    exact hstep.trans_eq (by change mlKappa W L_x γ δ q_m * _ = _; ring)
/-- Final-layer output Jacobian bound. -/
theorem norm_fderiv_multiLayerFinalOutput_updateLayer_le (hγ : ∀ r, 0 < γ r) (hδ : ∀ r, 0 < δ r)
    (hStab : W ∈ multiLayerStabilitySet Q N D γ δ Z) (hIn : LayerTokenNormLe Z W L_x)
    (hξ : ξ ∈ Z) (q : Fin Q) (t : Fin ξ.len) (U_q : SSMWeights N D) :
    ‖fderiv ℝ (fun V_q ↦ multiLayerFinalOutput (updateLayer W q V_q) ξ.inputs t) (W.ofLp q) U_q‖ ≤
      L_x q * (mlH W L_x γ δ q + (wC (W.ofLp q)).l2OpNorm * mlJ W L_x γ δ q) *
        (∏ q' ∈ Finset.univ.filter (q < ·), mlKappa W L_x γ δ q') * ‖U_q‖ := by
  have hd : q.val + 1 + (Q - (q.val + 1)) = Q := by have := q.isLt; omega
  have hres := norm_fderiv_multiLayerInput_updateLayer_le hγ hδ hStab hIn hξ q U_q
    (Q - (q.val + 1)) (by omega) t
  rw [hd, show Finset.univ.filter (fun q' : Fin Q ↦ q < q' ∧ q'.val < Q) =
    Finset.univ.filter (q < ·) by ext q'; simp] at hres
  simp_rw [multiLayerFinalOutput_def]; exact hres
/-- Layer-`q` block gradient norm bound. -/
theorem norm_gradient_multiLayerSeqLoss_block_le {L_ell H_ell : ℝ}
    (hγ : ∀ r, 0 < γ r) (hδ : ∀ r, 0 < δ r)
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    (hStab : W ∈ multiLayerStabilitySet Q N D γ δ Z)
    (hLoss : MultiLayerLossRegularity ell Z W L_ell H_ell)
    (hIn : LayerTokenNormLe Z W L_x) (hξ : ξ ∈ Z) (q : Fin Q) :
    ‖(∇ (fun V ↦ multiLayerSeqLoss ell V ξ) W).ofLp q‖ ≤
      L_ell * L_x q * (mlH W L_x γ δ q + (wC (W.ofLp q)).l2OpNorm * mlJ W L_x γ δ q) *
        (∏ q' ∈ Finset.univ.filter (q < ·), mlKappa W L_x γ δ q') := by
  rcases hLoss with ⟨hLell, _, hellC2, hellGrad⟩
  set Φ := fun V : MultiLayerSSMWeights Q N D ↦ multiLayerSeqLoss ell V ξ
  have hΦ_diff : DifferentiableAt ℝ Φ (WithLp.toLp 2 (Function.update W.ofLp q (W.ofLp q))) := by
    rw [Function.update_eq_self, WithLp.toLp_ofLp]
    exact (contDiff_multiLayerSeqLoss (hellC2 ξ hξ)).differentiable (by decide) W
  have hnorm_eq := PiLp.norm_fderiv_update Φ W.ofLp q (W.ofLp q) hΦ_diff
  rw [Function.update_eq_self, WithLp.toLp_ofLp] at hnorm_eq; change ‖gradient Φ W q‖ ≤ _
  rw [← hnorm_eq]
  set B_q := L_ell * L_x q * (mlH W L_x γ δ q + (wC (W.ofLp q)).l2OpNorm * mlJ W L_x γ δ q) *
    (∏ q' ∈ Finset.univ.filter (q < ·), mlKappa W L_x γ δ q')
  have hBq0 : 0 ≤ B_q := by
    have := hIn.1 q; have := mlH_nonneg W (hIn.1 q).le (hγ q) (hδ q)
    have := (wC (W.ofLp q)).l2OpNorm_nonneg; have := mlJ_nonneg W (hIn.1 q).le (hγ q) (hδ q)
    have : 0 ≤ ∏ q' ∈ Finset.univ.filter (q < ·), mlKappa W L_x γ δ q' :=
      Finset.prod_nonneg fun q' _ ↦ mlKappa_nonneg W (hIn.1 q').le (hγ q') (hδ q')
    dsimp [B_q]; positivity
  refine opNorm_le_bound _ hBq0 fun U_q ↦ ?_; have hlen1 := (hIn.2 ξ hξ).1
  have hlen_pos : (0 : ℝ) < ξ.len := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hdy (t : Fin ξ.len) : DifferentiableAt ℝ (fun y ↦ ell t.val y (ξ.targets t))
      (multiLayerFinalOutput (updateLayer W q (W.ofLp q)) ξ.inputs t) := by
    rw [updateLayer_self]; exact (hellC2 ξ hξ t).differentiable (by decide) _
  have hdout (t : Fin ξ.len) : DifferentiableAt ℝ
      (fun V_q ↦ multiLayerFinalOutput (updateLayer W q V_q) ξ.inputs t) (W.ofLp q) :=
    ((contDiff_multiLayerFinalOutput_left (m := 2) ξ.inputs t).comp
      (contDiff_updateLayer W q)).differentiable (by decide) (W.ofLp q)
  have hdt (t : Fin ξ.len) : DifferentiableAt ℝ (fun V_q ↦
      ell t.val (multiLayerFinalOutput (updateLayer W q V_q) ξ.inputs t) (ξ.targets t))
      (W.ofLp q) := by exact (hdy t).comp (W.ofLp q) (hdout t)
  have hterm (t : Fin ξ.len) : ‖fderiv ℝ (fun V_q ↦
      ell t.val (multiLayerFinalOutput (updateLayer W q V_q) ξ.inputs t) (ξ.targets t))
      (W.ofLp q) U_q‖ ≤ B_q * ‖U_q‖ := by
    change ‖fderiv ℝ ((fun y ↦ ell t.val y (ξ.targets t)) ∘
      fun V_q ↦ multiLayerFinalOutput (updateLayer W q V_q) ξ.inputs t) (W.ofLp q) U_q‖ ≤ _
    rw [fderiv_comp (W.ofLp q) (hdy t) (hdout t), comp_apply, updateLayer_self]
    have hgrad_le : ‖fderiv ℝ (fun y ↦ ell t.val y (ξ.targets t))
        (multiLayerFinalOutput W ξ.inputs t)‖ ≤ L_ell := by
      rw [← TauCeti.norm_gradient_eq_norm_fderiv]; exact (hellGrad ξ hξ t).1
    exact ((fderiv ℝ _ _).le_opNorm _).trans <| (mul_le_mul hgrad_le
      (norm_fderiv_multiLayerFinalOutput_updateLayer_le hγ hδ hStab hIn hξ q t U_q)
      (norm_nonneg _) hLell.le).trans_eq (by dsimp [B_q]; ring)
  simp_rw [← updateLayer_def, Φ, multiLayerSeqLoss_def]
  rw [fderiv_const_mul (DifferentiableAt.fun_sum fun t _ ↦ hdt t), fderiv_fun_sum fun t _ ↦ hdt t]
  simp only [smul_apply, sum_apply, smul_eq_mul, norm_mul, Real.norm_of_nonneg (by positivity :
    (0 : ℝ) ≤ 1 / ξ.len)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun t _ ↦ hterm t)) (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hlen_pos.ne']
/-- Sequence-length-independent block-Frobenius gradient norm bound for a depth-`Q` selective SSM
on `multiLayerStabilitySet`. -/
theorem ssm_multi_layer_grad_bound {L_ell H_ell : ℝ} (hγ : ∀ q, 0 < γ q) (hδ : ∀ q, 0 < δ q)
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    (hStab : W ∈ multiLayerStabilitySet Q N D γ δ Z)
    (hLoss : MultiLayerLossRegularity ell Z W L_ell H_ell)
    (hIn : LayerTokenNormLe Z W L_x) (hξ : ξ ∈ Z) :
    ‖∇ (fun V ↦ multiLayerSeqLoss ell V ξ) W‖ ≤ multiLayerGradBound W L_ell L_x γ δ := by
  have hLell : 0 ≤ L_ell := hLoss.1.le; set G := ∇ (fun V ↦ multiLayerSeqLoss ell V ξ) W
  rw [← Real.sqrt_sq (norm_nonneg G), multiLayerGradBound_def, ← Real.sqrt_sq hLell,
    ← Real.sqrt_mul (sq_nonneg L_ell)]; apply Real.sqrt_le_sqrt
  rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]; refine Finset.sum_le_sum fun q _ ↦ ?_
  have hblock := norm_gradient_multiLayerSeqLoss_block_le hγ hδ hStab hLoss hIn hξ q
  exact (pow_le_pow_left₀ (norm_nonneg _) hblock 2).trans_eq
    (by rw [mul_pow, Finset.prod_pow]; ring)
end MultiLayerBackprop
end Papers.arxiv_2610_02659
