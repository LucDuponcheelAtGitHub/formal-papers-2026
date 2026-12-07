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
public import Papers.arxiv_2610_02659.StochasticOptimization

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.Gradient

/-!
# Single-Layer Selective SSM Local Smoothness, Variance, and Heterogeneity Bounds

Local gradient smoothness,
second moments, variance, and TV heterogeneity for
single-layer selective SSMs (`arXiv:2610.02659v2`) under standard Lean axioms. Errata: None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2610_02659
open ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped ENNReal Gradient Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

/-! ### Smoothness, Variance, and Heterogeneity Constants -/

/-- First-order transition derivative envelope `M_{A_{1,R}} = ρ (M_{K_Δ} + M_A L_x)`. -/
def envMA1R (D : ℕ) (M_Delta M_A L_x ρ : ℝ) : ℝ := ρ * (envMKDelta D M_Delta L_x + M_A * L_x)
/-- Second-order transition derivative envelope `M_{A_{2,R}}`. -/
def envMA2R (D : ℕ) (M_Delta M_A L_x ρ : ℝ) : ℝ :=
  ρ * ((envMKDelta D M_Delta L_x + M_A * L_x) ^ 2 + 2 * L_x + (1 / 4) * M_A * L_x ^ 2)
/-- Second-order input-injection derivative envelope `M_{B_{2,R}} = 2 L_x³ + (1 / 4) M_B L_x⁴`. -/
def envMB2R (M_B L_x : ℝ) : ℝ := 2 * L_x ^ 3 + (1 / 4) * M_B * L_x ^ 4
/-- Second-order hidden-state derivative envelope `M_{H_{2,R}}`. -/
def envMH2R (N D : ℕ) (M_Delta M_B M_A L_x ρ : ℝ) : ℝ :=
  (envMA2R D M_Delta M_A L_x ρ * envHR N D M_Delta M_B L_x ρ +
    2 * envMA1R D M_Delta M_A L_x ρ * envJR N D M_Delta M_B M_A L_x ρ + envMB2R M_B L_x) / (1 - ρ)
/-- Single-layer selective SSM smoothness constant `L_{SSM,R}`. -/
def ssmSmoothConst (N D : ℕ) (M_Delta M_B M_C M_A L_ell H_ell L_x ρ : ℝ) : ℝ :=
  H_ell * L_x ^ 2 * (envHR N D M_Delta M_B L_x ρ + M_C * envJR N D M_Delta M_B M_A L_x ρ) ^ 2 +
    L_ell * L_x * (M_C * envMH2R N D M_Delta M_B M_A L_x ρ + 2 * envJR N D M_Delta M_B M_A L_x ρ)
/-- Local mini-batch variance constant `σ_{SSM,R,Ξ}²`. -/
def ssmSigmaSq {N D : ℕ} (Ξ : ℕ) (ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (P_k : Measure (SeqPair D)) (L_k : SSMWeights N D → ℝ) (W_ref : SSMWeights N D) (R : ℝ) : ℝ :=
  (1 / (Ξ : ℝ)) * sSup ((fun W ↦ (∫ ξ, ‖∇ (fun V ↦ ssmSeqLoss ell V ξ) W‖ ^ 2 ∂P_k) -
    ‖∇ L_k W‖ ^ 2) '' localNeighborhood W_ref R)
/-- Local client heterogeneity constant `Γ_{SSM,R}²`. -/
def ssmGammaSq {N D K : ℕ} (p : Fin K → ℝ) (L_client : Fin K → SSMWeights N D → ℝ)
    (W_ref : SSMWeights N D) (R : ℝ) : ℝ :=
  sSup ((fun W ↦ ∑ k : Fin K, p k * ‖∇ (L_client k) W - ∇ (federatedGlobalObj p L_client) W‖ ^ 2) ''
    localNeighborhood W_ref R)

theorem envMA1R_def (D : ℕ) (M_Delta M_A L_x ρ : ℝ) :
    envMA1R D M_Delta M_A L_x ρ = ρ * (envMKDelta D M_Delta L_x + M_A * L_x) := rfl
theorem envMA2R_def (D : ℕ) (M_Delta M_A L_x ρ : ℝ) : envMA2R D M_Delta M_A L_x ρ =
    ρ * ((envMKDelta D M_Delta L_x + M_A * L_x) ^ 2 + 2 * L_x + (1 / 4) * M_A * L_x ^ 2) := rfl
theorem envMB2R_def (M_B L_x : ℝ) : envMB2R M_B L_x = 2 * L_x ^ 3 + (1 / 4) * M_B * L_x ^ 4 := rfl
theorem envMH2R_def (N D : ℕ) (M_Delta M_B M_A L_x ρ : ℝ) : envMH2R N D M_Delta M_B M_A L_x ρ =
    (envMA2R D M_Delta M_A L_x ρ * envHR N D M_Delta M_B L_x ρ + 2 * envMA1R D M_Delta M_A L_x ρ *
      envJR N D M_Delta M_B M_A L_x ρ + envMB2R M_B L_x) / (1 - ρ) := rfl
theorem ssmSmoothConst_def (N D : ℕ) (M_Delta M_B M_C M_A L_ell H_ell L_x ρ : ℝ) :
    ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ = H_ell * L_x ^ 2 *
      (envHR N D M_Delta M_B L_x ρ + M_C * envJR N D M_Delta M_B M_A L_x ρ) ^ 2 + L_ell * L_x *
      (M_C * envMH2R N D M_Delta M_B M_A L_x ρ + 2 * envJR N D M_Delta M_B M_A L_x ρ) := rfl
theorem ssmSigmaSq_def {N D : ℕ} (Ξ : ℕ)
    (ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ)
    (P_k : Measure (SeqPair D)) (L_k : SSMWeights N D → ℝ) (W_ref : SSMWeights N D) (R : ℝ) :
    ssmSigmaSq Ξ ell P_k L_k W_ref R = (1 / (Ξ : ℝ)) * sSup ((fun W ↦
      (∫ ξ, ‖∇ (fun V ↦ ssmSeqLoss ell V ξ) W‖ ^ 2 ∂P_k) - ‖∇ L_k W‖ ^ 2) ''
      localNeighborhood W_ref R) := rfl
theorem ssmGammaSq_def {N D K : ℕ} (p : Fin K → ℝ) (L_client : Fin K → SSMWeights N D → ℝ)
    (W_ref : SSMWeights N D) (R : ℝ) : ssmGammaSq p L_client W_ref R = sSup ((fun W ↦ ∑ k : Fin K,
      p k * ‖∇ (L_client k) W - ∇ (federatedGlobalObj p L_client) W‖ ^ 2) ''
      localNeighborhood W_ref R) := rfl

section EnvelopeProps
variable {M_Delta M_Delta' M_B M_B' M_C M_C' M_A M_A' L_ell H_ell L_x ρ : ℝ}
private theorem envMKDelta_nonneg (D : ℕ) (hMD : 0 ≤ M_Delta) (hLx : 0 ≤ L_x) :
    0 ≤ envMKDelta D M_Delta L_x := by
  have := Real.log_pos one_lt_two; rw [envMKDelta_def]; positivity
private theorem envMKB_nonneg (hMB : 0 ≤ M_B) (L_x : ℝ) : 0 ≤ envMKB M_B L_x := by
  rw [envMKB_def]; positivity
theorem envHR_nonneg (N D : ℕ) (hMD : 0 ≤ M_Delta) (hMB : 0 ≤ M_B) (hLx : 0 ≤ L_x) (hρ1 : ρ < 1) :
    0 ≤ envHR N D M_Delta M_B L_x ρ := by
  have := envMKDelta_nonneg D hMD hLx; have := envMKB_nonneg hMB L_x; have := sub_pos.mpr hρ1
  rw [envHR_def]; positivity
theorem envJR_nonneg (N D : ℕ) (hMD : 0 ≤ M_Delta) (hMB : 0 ≤ M_B) (hMA : 0 ≤ M_A) (hLx : 0 ≤ L_x)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : 0 ≤ envJR N D M_Delta M_B M_A L_x ρ := by
  have := envMKDelta_nonneg D hMD hLx; have := envMKB_nonneg hMB L_x; have := sub_pos.mpr hρ1
  rw [envJR_def, envMKW_def]; positivity
theorem envMA1R_nonneg (D : ℕ) (hMD : 0 ≤ M_Delta) (hMA : 0 ≤ M_A) (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ) :
    0 ≤ envMA1R D M_Delta M_A L_x ρ := by
  have := envMKDelta_nonneg D hMD hLx; rw [envMA1R_def]; positivity
theorem envMA2R_nonneg (D : ℕ) (M_Delta : ℝ) (hMA : 0 ≤ M_A) (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ) :
    0 ≤ envMA2R D M_Delta M_A L_x ρ := by rw [envMA2R_def]; positivity
theorem envMB2R_nonneg (hMB : 0 ≤ M_B) (hLx : 0 ≤ L_x) : 0 ≤ envMB2R M_B L_x := by
  rw [envMB2R_def]; positivity
theorem envMH2R_nonneg (N D : ℕ) (hMD : 0 ≤ M_Delta) (hMB : 0 ≤ M_B) (hMA : 0 ≤ M_A)
    (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : 0 ≤ envMH2R N D M_Delta M_B M_A L_x ρ := by
  have := Real.log_pos one_lt_two; have := sub_pos.mpr hρ1
  rw [envMH2R_def, envMA2R_def, envMA1R_def, envMB2R_def, envHR_def, envJR_def, envMKW_def,
    envMKDelta_def, envMKB_def]; positivity
/-- Nonnegativity of `ssmSmoothConst` for nonnegative envelopes and `0 ≤ ρ < 1`. -/
theorem ssmSmoothConst_nonneg (N D : ℕ) (hMD : 0 ≤ M_Delta) (hMB : 0 ≤ M_B) (hMC : 0 ≤ M_C)
    (hMA : 0 ≤ M_A) (hLell : 0 ≤ L_ell) (hHell : 0 ≤ H_ell) (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) : 0 ≤ ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ := by
  have := envHR_nonneg N D hMD hMB hLx hρ1; have := envJR_nonneg N D hMD hMB hMA hLx hρ0 hρ1
  have := envMH2R_nonneg N D hMD hMB hMA hLx hρ0 hρ1; rw [ssmSmoothConst_def]; positivity
theorem envHR_mono (N D : ℕ) (hMD0 : 0 ≤ M_Delta) (hMD : M_Delta ≤ M_Delta') (hMB0 : 0 ≤ M_B)
    (hMB : M_B ≤ M_B') (hLx : 0 ≤ L_x) (hρ1 : ρ < 1) :
    envHR N D M_Delta M_B L_x ρ ≤ envHR N D M_Delta' M_B' L_x ρ := by
  have := Real.log_pos one_lt_two; have := sub_pos.mpr hρ1; have := hMB0.trans hMB
  simp_rw [envHR_def, envMKDelta_def, envMKB_def]; gcongr
theorem envJR_mono (N D : ℕ) (hMD0 : 0 ≤ M_Delta) (hMD : M_Delta ≤ M_Delta') (hMB0 : 0 ≤ M_B)
    (hMB : M_B ≤ M_B') (hMA0 : 0 ≤ M_A) (hMA : M_A ≤ M_A') (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) : envJR N D M_Delta M_B M_A L_x ρ ≤ envJR N D M_Delta' M_B' M_A' L_x ρ := by
  have := Real.log_pos one_lt_two; have := sub_pos.mpr hρ1; have := hMD0.trans hMD
  have := hMB0.trans hMB; simp_rw [envJR_def, envMKW_def, envMKDelta_def, envMKB_def]; gcongr
theorem envMA1R_mono (D : ℕ) (hMD : M_Delta ≤ M_Delta') (hMA : M_A ≤ M_A') (hLx : 0 ≤ L_x)
    (hρ0 : 0 ≤ ρ) : envMA1R D M_Delta M_A L_x ρ ≤ envMA1R D M_Delta' M_A' L_x ρ := by
  simp_rw [envMA1R_def, envMKDelta_def]; gcongr
theorem envMA2R_mono (D : ℕ) (hMD0 : 0 ≤ M_Delta) (hMD : M_Delta ≤ M_Delta') (hMA0 : 0 ≤ M_A)
    (hMA : M_A ≤ M_A') (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ) :
    envMA2R D M_Delta M_A L_x ρ ≤ envMA2R D M_Delta' M_A' L_x ρ := by
  have := Real.log_pos one_lt_two; simp_rw [envMA2R_def, envMKDelta_def]; gcongr
theorem envMB2R_mono (hMB : M_B ≤ M_B') (L_x : ℝ) : envMB2R M_B L_x ≤ envMB2R M_B' L_x := by
  have : 0 ≤ L_x ^ 4 := by positivity
  simp_rw [envMB2R_def]; gcongr
theorem envMH2R_mono (N D : ℕ) (hMD0 : 0 ≤ M_Delta) (hMD : M_Delta ≤ M_Delta') (hMB0 : 0 ≤ M_B)
    (hMB : M_B ≤ M_B') (hMA0 : 0 ≤ M_A) (hMA : M_A ≤ M_A') (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) : envMH2R N D M_Delta M_B M_A L_x ρ ≤ envMH2R N D M_Delta' M_B' M_A' L_x ρ := by
  have := Real.log_pos one_lt_two; have := sub_pos.mpr hρ1; have := hMD0.trans hMD
  have := hMB0.trans hMB; have := hMA0.trans hMA
  simp_rw [envMH2R_def, envMA2R_def, envMA1R_def, envMB2R_def, envHR_def, envJR_def, envMKW_def,
    envMKDelta_def, envMKB_def]; gcongr
/-- Envelope monotonicity of `ssmGradMomentConst` in `(M_Delta, M_B, M_C, M_A)`. -/
theorem ssmGradMomentConst_mono (N D : ℕ) (hMD0 : 0 ≤ M_Delta) (hMD : M_Delta ≤ M_Delta')
    (hMB0 : 0 ≤ M_B) (hMB : M_B ≤ M_B') (hMC0 : 0 ≤ M_C) (hMC : M_C ≤ M_C') (hMA0 : 0 ≤ M_A)
    (hMA : M_A ≤ M_A') (hLell : 0 ≤ L_ell) (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x ρ ≤
      ssmGradMomentConst N D M_Delta' M_B' M_C' M_A' L_ell L_x ρ := by
  have := envHR_mono N D hMD0 hMD hMB0 hMB hLx hρ1; have := hMC0.trans hMC
  have := envJR_mono N D hMD0 hMD hMB0 hMB hMA0 hMA hLx hρ0 hρ1
  have := envJR_nonneg N D hMD0 hMB0 hMA0 hLx hρ0 hρ1; simp_rw [ssmGradMomentConst_def]; gcongr
/-- Envelope monotonicity of `ssmSmoothConst` in `(M_Delta, M_B, M_C, M_A)`. -/
theorem ssmSmoothConst_mono (N D : ℕ) (hMD0 : 0 ≤ M_Delta) (hMD : M_Delta ≤ M_Delta')
    (hMB0 : 0 ≤ M_B) (hMB : M_B ≤ M_B') (hMC0 : 0 ≤ M_C) (hMC : M_C ≤ M_C') (hMA0 : 0 ≤ M_A)
    (hMA : M_A ≤ M_A') (hLell : 0 ≤ L_ell) (hHell : 0 ≤ H_ell) (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) : ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ ≤
      ssmSmoothConst N D M_Delta' M_B' M_C' M_A' L_ell H_ell L_x ρ := by
  have := envHR_mono N D hMD0 hMD hMB0 hMB hLx hρ1; have := hMC0.trans hMC
  have := envJR_mono N D hMD0 hMD hMB0 hMB hMA0 hMA hLx hρ0 hρ1
  have := envMH2R_mono N D hMD0 hMD hMB0 hMB hMA0 hMA hLx hρ0 hρ1
  have := envHR_nonneg N D hMD0 hMB0 hLx hρ1; have := envJR_nonneg N D hMD0 hMB0 hMA0 hLx hρ0 hρ1
  have := envMH2R_nonneg N D hMD0 hMB0 hMA0 hLx hρ0 hρ1; simp_rw [ssmSmoothConst_def]; gcongr
end EnvelopeProps

/-! ### Second-Order Directional Derivatives and Sequence-Loss Hessian Bound -/

section SecondOrder
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {N D : ℕ} {γ δ M_Delta M_B M_C M_A L_ell H_ell L_x ρ : ℝ} {Z : Set (SeqPair D)}
private def fderiv2 (Φ : E → F) (W U V : E) : F := fderiv ℝ (fun Z ↦ fderiv ℝ Φ Z U) W V
private theorem c2Diff {Φ : E → F} (hΦ : ContDiff ℝ 2 Φ) (W : E) : DifferentiableAt ℝ Φ W :=
  hΦ.differentiable (by decide) W
private theorem diffF2 {Φ : E → F} (hΦ : ContDiff ℝ 2 Φ) (W U : E) :
    DifferentiableAt ℝ (fun Z ↦ fderiv ℝ Φ Z U) W :=
  ((ContinuousLinearMap.apply ℝ F U).contDiff.comp
    (hΦ.fderiv_right (m := 1) (by decide))).differentiable one_ne_zero W
private theorem fderiv_mat {m n : Type*} [Finite m] [Finite n] {Φ : E → Matrix m n ℝ} {z : E}
    (hΦ : DifferentiableAt ℝ Φ z) (u : E) (i : m) (j : n) :
    fderiv ℝ Φ z u i j = fderiv ℝ (fun z' ↦ Φ z' i j) z u := by
  cases nonempty_fintype m; cases nonempty_fintype n
  rw [(hasFDerivAt_pi'.mp (hasFDerivAt_pi'.mp hΦ.hasFDerivAt i) j).fderiv]; rfl
private def deriv2At (W U V : E) (f : E → ℝ) (dU dV dUV : ℝ) : Prop :=
  ContDiff ℝ 2 f ∧ fderiv ℝ f W U = dU ∧ fderiv ℝ f W V = dV ∧ fderiv2 f W U V = dUV
private theorem deriv2At_mk {W U V : E} {f : E → ℝ} (df : E → E → ℝ) {dU dV dUV : ℝ}
    (hc : ContDiff ℝ 2 f) (h1 : ∀ Z P, fderiv ℝ f Z P = df Z P) (hu : df W U = dU)
    (hv : df W V = dV) (h2 : fderiv ℝ (fun Z ↦ df Z U) W V = dUV) : deriv2At W U V f dU dV dUV :=
  ⟨hc, (h1 W U).trans hu, (h1 W V).trans hv, by simp_rw [fderiv2, h1 _ U]; exact h2⟩
private theorem deriv2At_const (W U V : E) (c : ℝ) : deriv2At W U V (fun _ ↦ c) 0 0 0 :=
  deriv2At_mk (fun _ _ ↦ 0) contDiff_const (fun _ _ ↦ by simp) rfl rfl (by simp)
private theorem deriv2At_coord (W U V : SSMWeights N D) (idx : SSMBlockIdx N D) :
    deriv2At W U V (fun Z ↦ Z.ofLp idx) (U.ofLp idx) (V.ofLp idx) 0 :=
  deriv2At_mk (fun _ P ↦ P.ofLp idx) (contDiff_piLp_apply 2 (i := idx)) (fun Z P ↦ by
    simpa using (differentiableAt_id :
      DifferentiableAt ℝ (fun Q : SSMWeights N D ↦ Q) Z).fderiv_piLp_apply idx P) rfl rfl (by simp)
private theorem deriv2At_add {W U V : E} {f g : E → ℝ} {dfU dfV dfUV dgU dgV dgUV : ℝ}
    (hf : deriv2At W U V f dfU dfV dfUV) (hg : deriv2At W U V g dgU dgV dgUV) :
    deriv2At W U V (fun Z ↦ f Z + g Z) (dfU + dgU) (dfV + dgV) (dfUV + dgUV) :=
  deriv2At_mk (fun Z P ↦ fderiv ℝ f Z P + fderiv ℝ g Z P) (hf.1.add hg.1)
    (fun Z P ↦ by rw [fderiv_fun_add (c2Diff hf.1 Z) (c2Diff hg.1 Z), add_apply])
    (by rw [hf.2.1, hg.2.1]) (by rw [hf.2.2.1, hg.2.2.1]) (by
      rw [fderiv_fun_add (diffF2 hf.1 W U) (diffF2 hg.1 W U), add_apply]
      exact congrArg₂ (· + ·) hf.2.2.2 hg.2.2.2)
private theorem deriv2At_mul {W U V : E} {f g : E → ℝ} {dfU dfV dfUV dgU dgV dgUV : ℝ}
    (hf : deriv2At W U V f dfU dfV dfUV) (hg : deriv2At W U V g dgU dgV dgUV) :
    deriv2At W U V (fun Z ↦ f Z * g Z) (dfU * g W + f W * dgU) (dfV * g W + f W * dgV)
      (dfUV * g W + dfU * dgV + dfV * dgU + f W * dgUV) := by
  have hdf := diffF2 hf.1 W U; have hfW := c2Diff hf.1 W
  have hdg := diffF2 hg.1 W U; have hgW := c2Diff hg.1 W
  exact deriv2At_mk (fun Z P ↦ fderiv ℝ f Z P * g Z + f Z * fderiv ℝ g Z P) (hf.1.mul hg.1)
    (fun Z P ↦ by rw [fderiv_fun_mul (c2Diff hf.1 Z) (c2Diff hg.1 Z)]; simp [smul_eq_mul]; ring)
    (by rw [hf.2.1, hg.2.1]) (by rw [hf.2.2.1, hg.2.2.1]) (by
      rw [fderiv_fun_add (hdf.fun_mul hgW) (hfW.fun_mul hdg), add_apply, fderiv_fun_mul hdf hgW,
        fderiv_fun_mul hfW hdg]; simp only [add_apply, smul_apply, smul_eq_mul]
      rw [show fderiv ℝ (fun Z ↦ fderiv ℝ f Z U) W V = dfUV from hf.2.2.2,
        show fderiv ℝ (fun Z ↦ fderiv ℝ g Z U) W V = dgUV from hg.2.2.2,
        hf.2.1, hf.2.2.1, hg.2.1, hg.2.2.1]; ring)
private theorem deriv2At_sum {ι : Type*} {W U V : E} (s : Finset ι) {f : ι → E → ℝ}
    {dfU dfV dfUV : ι → ℝ} (hf : ∀ i ∈ s, deriv2At W U V (f i) (dfU i) (dfV i) (dfUV i)) :
    deriv2At W U V (fun Z ↦ ∑ i ∈ s, f i Z) (∑ i ∈ s, dfU i) (∑ i ∈ s, dfV i) (∑ i ∈ s, dfUV i) :=
  deriv2At_mk (fun Z P ↦ ∑ i ∈ s, fderiv ℝ (f i) Z P) (ContDiff.sum fun i hi ↦ (hf i hi).1)
    (fun Z P ↦ by rw [fderiv_fun_sum fun i hi ↦ c2Diff (hf i hi).1 Z, sum_apply])
    (Finset.sum_congr rfl fun i hi ↦ (hf i hi).2.1)
    (Finset.sum_congr rfl fun i hi ↦ (hf i hi).2.2.1) (by
      rw [fderiv_fun_sum fun i hi ↦ diffF2 (hf i hi).1 W U, sum_apply]
      exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).2.2.2)
private theorem deriv2At_comp {W U V : E} {ϕ ϕ' : ℝ → ℝ} {d2ϕ dfU dfV dfUV : ℝ} {f : E → ℝ}
    (hϕ : ContDiff ℝ 2 ϕ) (hϕ1 : ∀ x, HasDerivAt ϕ (ϕ' x) x) (hϕ2 : HasDerivAt ϕ' d2ϕ (f W))
    (hf : deriv2At W U V f dfU dfV dfUV) :
    deriv2At W U V (fun Z ↦ ϕ (f Z)) (ϕ' (f W) * dfU) (ϕ' (f W) * dfV)
      (d2ϕ * dfV * dfU + ϕ' (f W) * dfUV) := by
  have hd1 := hϕ2.comp_hasFDerivAt W (c2Diff hf.1 W).hasFDerivAt
  exact deriv2At_mk (fun Z P ↦ ϕ' (f Z) * fderiv ℝ f Z P) (hϕ.comp hf.1)
    (fun Z P ↦ by change fderiv ℝ (ϕ ∘ f) Z P = _; rw [((hϕ1 (f Z)).comp_hasFDerivAt Z
      (c2Diff hf.1 Z).hasFDerivAt).fderiv, smul_apply, smul_eq_mul]) (by rw [hf.2.1])
    (by rw [hf.2.2.1]) (by
      change fderiv ℝ (fun Z ↦ (ϕ' ∘ f) Z * fderiv ℝ f Z U) W V = _
      rw [fderiv_fun_mul hd1.differentiableAt (diffF2 hf.1 W U), hd1.fderiv]
      simp only [Function.comp_apply, add_apply, smul_apply, smul_eq_mul]
      rw [show fderiv ℝ (fun Z ↦ fderiv ℝ f Z U) W V = dfUV from hf.2.2.2, hf.2.1, hf.2.2.1]; ring)
private theorem deriv2At_piLp {m : ℕ} (W U V : SSMWeights N D)
    {f : SSMWeights N D → EuclideanSpace ℝ (Fin m)} (hf : ContDiff ℝ 2 f) (i : Fin m) :
    deriv2At W U V (fun Z ↦ (f Z).ofLp i) ((fderiv ℝ f W U).ofLp i) ((fderiv ℝ f W V).ofLp i)
      ((fderiv2 f W U V).ofLp i) :=
  deriv2At_mk (fun Z P ↦ (fderiv ℝ f Z P).ofLp i) ((contDiff_piLp_apply 2 (i := i)).comp hf)
    (fun Z P ↦ (c2Diff hf Z).fderiv_piLp_apply i P) rfl rfl ((diffF2 hf W U).fderiv_piLp_apply i V)
private theorem deriv2At_mat {m n : ℕ} (W U V : SSMWeights N D)
    {f : SSMWeights N D → Matrix (Fin m) (Fin n) ℝ} (hf : ContDiff ℝ 2 f) (i : Fin m) (j : Fin n) :
    deriv2At W U V (fun Z ↦ f Z i j) (fderiv ℝ f W U i j) (fderiv ℝ f W V i j)
      (fderiv2 f W U V i j) :=
  deriv2At_mk (fun Z P ↦ fderiv ℝ f Z P i j) (contDiff_pi.mp (contDiff_pi.mp hf i) j)
    (fun Z P ↦ (fderiv_mat (c2Diff hf Z) P i j).symm) rfl rfl
    (fderiv_mat (diffF2 hf W U) V i j).symm
private theorem deriv2At_rect {m n : ℕ} (proj : SSMWeights N D → Matrix (Fin m) (Fin n) ℝ)
    (idx : Fin m → Fin n → SSMBlockIdx N D) (hidx : ∀ Z i j, proj Z i j = Z.ofLp (idx i j))
    (W U V : SSMWeights N D) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    deriv2At W U V (fun Z ↦ (Matrix.toEuclideanRectCLM (proj Z) x).ofLp i)
      ((Matrix.toEuclideanRectCLM (proj U) x).ofLp i)
      ((Matrix.toEuclideanRectCLM (proj V) x).ofLp i) 0 := by
  have hEq : ∀ Z, (Matrix.toEuclideanRectCLM (proj Z) x).ofLp i =
      ∑ j : Fin n, Z.ofLp (idx i j) * x.ofLp j := fun Z ↦ by
    change (proj Z *ᵥ x.ofLp) i = _; simp [Matrix.mulVec, dotProduct, hidx Z i]
  have h := deriv2At_sum Finset.univ fun j _ ↦
    deriv2At_mul (deriv2At_coord W U V (idx i j)) (deriv2At_const W U V (x.ofLp j))
  simp_rw [hEq]
  exact ⟨h.1, h.2.1.trans (by simp), h.2.2.1.trans (by simp), h.2.2.2.trans (by simp)⟩
private theorem frob_add3 {m n : Type*} [Fintype m] [Fintype n] (A B C : Matrix m n ℝ) {a b c : ℝ}
    (hA : frobeniusNorm A ≤ a) (hB : frobeniusNorm B ≤ b) (hC : frobeniusNorm C ≤ c) :
    frobeniusNorm (A + B + C) ≤ a + b + c :=
  ((frobeniusNorm_add_le _ _).trans (add_le_add (frobeniusNorm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add hA hB) hC)
private theorem frob_outer {u : EuclideanSpace ℝ (Fin N)} {v : EuclideanSpace ℝ (Fin D)} {a b : ℝ}
    (hu : ‖u‖ ≤ a) (hv : ‖v‖ ≤ b) :
    frobeniusNorm (Matrix.of fun n d ↦ u.ofLp n * v.ofLp d) ≤ a * b := by
  have ha := (norm_nonneg u).trans hu; have hb := (norm_nonneg v).trans hv
  have hEq : frobeniusNorm (Matrix.of fun n d ↦ u.ofLp n * v.ofLp d) ^ 2 = (‖u‖ * ‖v‖) ^ 2 := by
    rw [frobeniusNorm_sq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by simp [Real.norm_eq_abs, sq_abs, mul_pow]
  exact (sq_le_sq₀ (frobeniusNorm_nonneg _) (mul_nonneg ha hb)).mp
    (hEq.trans_le (pow_le_pow_left₀ (by positivity) (mul_le_mul hu hv (norm_nonneg _) ha) 2))
private theorem norm_rect_le {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {a b : ℝ} (hM : M.l2OpNorm ≤ a) (hx : ‖x‖ ≤ b) :
    ‖Matrix.toEuclideanRectCLM M x‖ ≤ a * b :=
  ((Matrix.toEuclideanRectCLM M).le_opNorm x).trans
    (mul_le_mul hM hx (norm_nonneg _) ((Matrix.l2OpNorm_nonneg M).trans hM))
private theorem frob_mul_diag (M : Matrix (Fin N) (Fin D) ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    frobeniusNorm (M * Matrix.diagonal (fun d ↦ x.ofLp d)) ≤ frobeniusNorm M * ‖x‖ := by
  refine (sq_le_sq₀ (frobeniusNorm_nonneg _)
    (mul_nonneg (frobeniusNorm_nonneg M) (norm_nonneg x))).mp ?_
  rw [frobeniusNorm_sq, mul_pow, frobeniusNorm_sq M, Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ ↦ ?_; rw [Finset.sum_mul]; refine Finset.sum_le_sum fun d _ ↦ ?_
  have hd := pow_le_pow_left₀ (abs_nonneg _)
    (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x d) 2
  rw [sq_abs] at hd
  simpa [Matrix.mul_diagonal, mul_pow] using mul_le_mul_of_nonneg_left hd (sq_nonneg (M n d))
private theorem norm_tr_rect (M : Matrix (Fin N) (Fin D) ℝ) (v : EuclideanSpace ℝ (Fin N)) :
    ‖Matrix.toEuclideanRectCLM Mᵀ v‖ ≤ frobeniusNorm M * ‖v‖ :=
  ((Matrix.toEuclideanRectCLM Mᵀ).le_opNorm v).trans <| mul_le_mul_of_nonneg_right
    ((Matrix.l2OpNorm_transpose M).trans_le (l2OpNorm_le_frobeniusNorm M)) (norm_nonneg v)
private theorem prefix_geom_bound (S : ℕ) (a : ℕ → ℝ) (ρ M : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hM : 0 ≤ M) (ha0 : a 0 ≤ 0) (ha_ge : ∀ k, ¬k < S → a (k + 1) ≤ a k)
    (ha_lt : ∀ k, k < S → a (k + 1) ≤ ρ * a k + M) (k : ℕ) : a k ≤ M / (1 - ρ) := by
  have h1ρ := sub_pos.mpr hρ1; induction k with
  | zero => exact ha0.trans (div_nonneg hM h1ρ.le)
  | succ k ih =>
    by_cases hk : k < S
    · exact ((ha_lt k hk).trans (add_le_add (mul_le_mul_of_nonneg_left ih hρ0)
        le_rfl)).trans_eq (by field_simp [h1ρ.ne']; ring)
    · exact (ha_ge k hk).trans ih
private theorem c2BarB_diag (x_t : EuclideanSpace ℝ (Fin D)) :
    ContDiff ℝ 2 (fun Z : SSMWeights N D ↦ ssmBarB Z x_t * Matrix.diagonal (fun d ↦ x_t.ofLp d)) :=
  contDiff_pi.mpr fun n ↦ contDiff_pi.mpr fun d ↦ by
    have hEq : (fun Z : SSMWeights N D ↦ (ssmBarB Z x_t * Matrix.diagonal (fun d' ↦ x_t.ofLp d'))
        n d) = fun Z ↦ ssmBarB Z x_t n d * x_t.ofLp d := by ext Z; simp [Matrix.mul_diagonal]
    rw [hEq]; exact (contDiff_pi.mp (contDiff_pi.mp (contDiff_ssmBarB_left x_t) n) d).mul
      contDiff_const
private theorem ssmHR_le_envHR {W : SSMWeights N D} (hMD : (wDelta W).l2OpNorm ≤ M_Delta)
    (hMB : (wB W).l2OpNorm ≤ M_B) (hLx : 0 ≤ L_x) (hρ1 : ρ < 1) :
    ssmKB W L_x * ssmKDelta W L_x * Real.sqrt (N * D) / (1 - ρ) ≤ envHR N D M_Delta M_B L_x ρ := by
  rw [envHR_def]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul
    (ssmKB_le_envMKB hMB L_x) (ssmKDelta_le_envMKDelta hMD hLx) (ssmKDelta_nonneg W hLx)
    (envMKB_nonneg ((Matrix.l2OpNorm_nonneg _).trans hMB) L_x)) (Real.sqrt_nonneg _))
    (sub_pos.mpr hρ1).le
private theorem ssmJR_le_envJR {W : SSMWeights N D} (hMD : (wDelta W).l2OpNorm ≤ M_Delta)
    (hMB : (wB W).l2OpNorm ≤ M_B) (hMA : ‖vecA W‖ ≤ M_A) (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ)
    (hρ1 : ρ < 1) : ssmKW W L_x ρ / (1 - ρ) ≤ envJR N D M_Delta M_B M_A L_x ρ := by
  rw [envJR_def]; exact div_le_div_of_nonneg_right (ssmKW_le_envMKW hMD hMB hMA hLx hρ0 hρ1)
    (sub_pos.mpr hρ1).le
private theorem d1Delta_le (W P : SSMWeights N D) {x_t : EuclideanSpace ℝ (Fin D)}
    (hxt : ‖x_t‖ ≤ L_x) : ‖fderiv ℝ (fun Q ↦ ssmDelta Q x_t) W P‖ ≤ L_x * ‖P‖ :=
  (norm_fderiv_ssmDelta_le W P x_t).trans (mul_le_mul_of_nonneg_right hxt (norm_nonneg P))
private theorem d2Delta_le (W U V : SSMWeights N D) {x_t : EuclideanSpace ℝ (Fin D)}
    (hxt : ‖x_t‖ ≤ L_x) :
    ‖fderiv2 (fun Z ↦ ssmDelta Z x_t) W U V‖ ≤ (1 / 4) * L_x ^ 2 * ‖U‖ * ‖V‖ := by
  let wD (Q : SSMWeights N D) := Matrix.toEuclideanRectCLM (wDelta Q) x_t
  have hLx := (norm_nonneg x_t).trans hxt
  have hsp : ContDiff ℝ 2 Real.softplus := by
    rw [show Real.softplus = fun x ↦ Real.log (1 + Real.exp x) from funext Real.softplus_def,
      contDiff_iff_contDiffAt]; exact fun x ↦ (Real.contDiffAt_log.mpr (by positivity)).comp x
      (contDiffAt_const.add Real.contDiff_exp.contDiffAt)
  have hlog_d : ∀ z : ℝ, HasDerivAt (fun x ↦ Real.exp x / (1 + Real.exp x))
      (Real.exp z / (1 + Real.exp z) ^ 2) z := fun z ↦
    ((Real.hasDerivAt_exp z).div ((Real.hasDerivAt_exp z).const_add 1)
      (by positivity)).congr_deriv (by ring)
  have hdom : ‖fderiv2 (fun Z ↦ ssmDelta Z x_t) W U V‖ ≤ (1 / 4) * (‖wD U‖ * ‖wD V‖) := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, show ((1 / 4 : ℝ) * (‖wD U‖ * ‖wD V‖)) ^ 2 =
      ((1 / 4) * ‖wD V‖) ^ 2 * ‖wD U‖ ^ 2 by ring, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun d _ ↦ ?_
    have h2 : (fderiv2 (fun Z ↦ ssmDelta Z x_t) W U V).ofLp d = (Real.exp ((wD W).ofLp d) /
        (1 + Real.exp ((wD W).ofLp d)) ^ 2) * (wD V).ofLp d * (wD U).ofLp d := by
      rw [← (deriv2At_piLp W U V (contDiff_ssmDelta_left x_t) d).2.2.2]
      simp_rw [fderiv2, ssmDelta_def, softplusVec_ofLp]
      exact (deriv2At_comp hsp Real.hasDerivAt_softplus (hlog_d _)
        (deriv2At_rect wDelta (fun i j ↦ Sum.inl (i, j)) wDelta_apply W U V x_t d)).2.2.2.trans
        (by ring)
    rw [h2]; set z := (wD W).ofLp d
    have hlog : Real.exp z / (1 + Real.exp z) ^ 2 ≤ 1 / 4 :=
      (div_le_div_iff₀ (by positivity) (by norm_num)).mpr (by linarith [sq_nonneg (1 - Real.exp z)])
    have habs : |Real.exp z / (1 + Real.exp z) ^ 2 * (wD V).ofLp d * (wD U).ofLp d| ≤
        (1 / 4) * ‖wD V‖ * |(wD U).ofLp d| := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_mul_of_nonneg_right
        (mul_le_mul hlog (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (wD V) d)
          (abs_nonneg _) (by norm_num)) (abs_nonneg _)
    simpa [Real.norm_eq_abs, sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  exact (hdom.trans (mul_le_mul_of_nonneg_left (mul_le_mul (norm_rect_le (l2OpNorm_wDelta_le U) hxt)
    (norm_rect_le (l2OpNorm_wDelta_le V) hxt) (norm_nonneg (wD V)) (by positivity))
    (by norm_num))).trans_eq (by ring)
private def outerDelta2 (u : SSMWeights N D → EuclideanSpace ℝ (Fin N))
    (x_t : EuclideanSpace ℝ (Fin D)) (W U V : SSMWeights N D) : Matrix (Fin N) (Fin D) ℝ :=
  Matrix.of (fun n d ↦ (u U).ofLp n * (fderiv ℝ (fun Q ↦ ssmDelta Q x_t) W V).ofLp d) +
    Matrix.of (fun n d ↦ (u V).ofLp n * (fderiv ℝ (fun Q ↦ ssmDelta Q x_t) W U).ofLp d) +
    Matrix.of (fun n d ↦ (u W).ofLp n * (fderiv2 (fun Q ↦ ssmDelta Q x_t) W U V).ofLp d)
private theorem frob_outerDelta2 (u : SSMWeights N D → EuclideanSpace ℝ (Fin N))
    (x_t : EuclideanSpace ℝ (Fin D)) (W U V : SSMWeights N D) {c m : ℝ} (hxt : ‖x_t‖ ≤ L_x)
    (hu : ∀ P, ‖u P‖ ≤ c * ‖P‖) (huW : ‖u W‖ ≤ m) :
    frobeniusNorm (outerDelta2 u x_t W U V) ≤ (2 * c * L_x + (1 / 4) * m * L_x ^ 2) * ‖U‖ * ‖V‖ :=
  (frob_add3 _ _ _ (frob_outer (hu U) (d1Delta_le W V hxt)) (frob_outer (hu V) (d1Delta_le W U hxt))
    (frob_outer huW (d2Delta_le W U V hxt))).trans_eq (by ring)
private theorem d2BarB_le {W : SSMWeights N D} {x_t : EuclideanSpace ℝ (Fin D)} (hxt : ‖x_t‖ ≤ L_x)
    (hMB : (wB W).l2OpNorm ≤ M_B) (U V : SSMWeights N D) :
    frobeniusNorm (fderiv2 (fun Z ↦ ssmBarB Z x_t * Matrix.diagonal (fun d ↦ x_t.ofLp d)) W U V) ≤
      envMB2R M_B L_x * ‖U‖ * ‖V‖ := by
  have hMB0 := (Matrix.l2OpNorm_nonneg _).trans hMB; have hLx := (norm_nonneg _).trans hxt
  have h2 : fderiv2 (fun Z ↦ ssmBarB Z x_t * Matrix.diagonal (fun d ↦ x_t.ofLp d)) W U V =
      outerDelta2 (fun Q ↦ ssmVecB Q x_t) x_t W U V * Matrix.diagonal (fun d ↦ x_t.ofLp d) := by
    ext n d; rw [← (deriv2At_mat W U V (c2BarB_diag x_t) n d).2.2.2]
    have hEq : ∀ Q : SSMWeights N D, (ssmBarB Q x_t * Matrix.diagonal (fun d' ↦ x_t.ofLp d')) n d =
        ((Matrix.toEuclideanRectCLM (wB Q) x_t).ofLp n * (ssmDelta Q x_t).ofLp d) * x_t.ofLp d :=
      fun Q ↦ by simp [Matrix.mul_diagonal, ssmBarB_apply, ssmVecB_def]
    simp_rw [fderiv2, hEq]
    exact (deriv2At_mul (deriv2At_mul (deriv2At_rect wB (fun i j ↦ Sum.inr (Sum.inl (i, j)))
      wB_apply W U V x_t n) (deriv2At_piLp W U V (contDiff_ssmDelta_left x_t) d))
      (deriv2At_const W U V (x_t.ofLp d))).2.2.2.trans
      (by simp [outerDelta2, Matrix.mul_diagonal, ssmVecB_def, fderiv2, add_assoc])
  have hM2 := frob_outerDelta2 (fun Q ↦ ssmVecB Q x_t) x_t W U V (c := L_x) (m := M_B * L_x) hxt
    (fun P ↦ by rw [ssmVecB_def, mul_comm]; exact norm_rect_le (l2OpNorm_wB_le P) hxt)
    (by rw [ssmVecB_def]; exact norm_rect_le hMB hxt)
  rw [h2, envMB2R_def]; exact ((frob_mul_diag _ x_t).trans
    (mul_le_mul hM2 hxt (norm_nonneg _) (by positivity))).trans_eq (by ring)

section PointwiseSSM
variable (hγ : 0 < γ) (hδ : 0 < δ) {W : SSMWeights N D} (hStab : W ∈ ssmStabilitySet N D γ δ Z)
  (hIn : SeqTokenNormLe Z L_x) {ξ : SeqPair D} (hξ : ξ ∈ Z) (hMD : (wDelta W).l2OpNorm ≤ M_Delta)
  (hMB : (wB W).l2OpNorm ≤ M_B) (hMC : (wC W).l2OpNorm ≤ M_C) (hMA : ‖vecA W‖ ≤ M_A)
include hγ hδ hStab hIn hξ
private theorem d2BarA_le (hMD' : (wDelta W).l2OpNorm ≤ M_Delta) (hMA' : ‖vecA W‖ ≤ M_A)
    (t : Fin ξ.len) (U V : SSMWeights N D) :
    frobeniusNorm (fderiv2 (fun Z' ↦ ssmBarA Z' (ξ.inputs t)) W U V) ≤
      envMA2R D M_Delta M_A L_x (Real.exp (-γ * δ)) * ‖U‖ * ‖V‖ := by
  set x_t := ξ.inputs t; have hxt := (hIn.2 ξ hξ).2 t; have hLx := hIn.1.le
  let dz (P : SSMWeights N D) := Matrix.of fun n d ↦ (vecA P).ofLp n * (ssmDelta W x_t).ofLp d +
    (vecA W).ofLp n * (fderiv ℝ (fun Q ↦ ssmDelta Q x_t) W P).ofLp d
  have h2 : fderiv2 (fun Q ↦ ssmBarA Q x_t) W U V = Matrix.hadamard (ssmBarA W x_t)
      (Matrix.hadamard (dz V) (dz U) + outerDelta2 vecA x_t W U V) := by
    ext n d; rw [← (deriv2At_mat W U V (contDiff_ssmBarA_left x_t) n d).2.2.2]
    simp_rw [fderiv2, ssmBarA_apply, vecA_ofLp]
    exact (deriv2At_comp Real.contDiff_exp Real.hasDerivAt_exp (Real.hasDerivAt_exp _)
      (deriv2At_mul (deriv2At_coord W U V (Sum.inr (Sum.inr (Sum.inr n))))
        (deriv2At_piLp W U V (contDiff_ssmDelta_left x_t) d))).2.2.2.trans
      (by simp [Matrix.hadamard, dz, outerDelta2, ssmBarA_apply, vecA_ofLp, fderiv2]; ring)
  have hdz_le : ∀ P, frobeniusNorm (dz P) ≤ (envMKDelta D M_Delta L_x + M_A * L_x) * ‖P‖ := fun P ↦
    ((frobeniusNorm_add_le _ _).trans (add_le_add (frob_outer (norm_vecA_le P)
      ((norm_ssmDelta_le W hxt).trans (ssmKDelta_le_envMKDelta hMD' hLx)))
      (frob_outer hMA' (d1Delta_le W P hxt)))).trans_eq (by ring)
  have hhad : frobeniusNorm (Matrix.hadamard (dz V) (dz U)) ≤
      (envMKDelta D M_Delta L_x + M_A * L_x) ^ 2 * ‖U‖ * ‖V‖ := by
    have := envMKDelta_nonneg D ((Matrix.l2OpNorm_nonneg _).trans hMD') hLx
    have := (norm_nonneg _).trans hMA'
    exact ((frobeniusNorm_hadamard_le _ _).trans (mul_le_mul (hdz_le V) (hdz_le U)
      (frobeniusNorm_nonneg _) (by positivity))).trans_eq (by ring)
  have hD2Z := frob_outerDelta2 vecA x_t W U V (c := 1) (m := M_A) hxt
    (fun P ↦ (norm_vecA_le P).trans_eq (one_mul _).symm) hMA'
  rw [h2, envMA2R_def]; exact ((frobeniusNorm_hadamard_le_norm_mul _ _).trans <| mul_le_mul
    (norm_ssmBarA_le_rho hγ hδ hStab hξ t) ((frobeniusNorm_add_le _ _).trans (add_le_add hhad hD2Z))
    (frobeniusNorm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
include hMD hMB hMA
private theorem d1State_le (j : ℕ) (P : SSMWeights N D) :
    frobeniusNorm (fderiv ℝ (fun Q ↦ ssmStatePrefix Q ξ.inputs j) W P) ≤
      envJR N D M_Delta M_B M_A L_x (Real.exp (-γ * δ)) * ‖P‖ :=
  (frobeniusNorm_fderiv_ssmStatePrefix_le hγ hδ hStab hIn hξ j P).trans <|
    mul_le_mul_of_nonneg_right (ssmJR_le_envJR hMD hMB hMA hIn.1.le (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by nlinarith))) (norm_nonneg P)
private theorem d2State_le (k : ℕ) (U V : SSMWeights N D) :
    frobeniusNorm (fderiv2 (fun Q ↦ ssmStatePrefix Q ξ.inputs k) W U V) ≤
      envMH2R N D M_Delta M_B M_A L_x (Real.exp (-γ * δ)) * ‖U‖ * ‖V‖ := by
  set ρ := Real.exp (-γ * δ); have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith); have hLx := hIn.1.le
  have hMD0 := (Matrix.l2OpNorm_nonneg _).trans hMD; have hMA0 := (norm_nonneg _).trans hMA
  have hMB0 := (Matrix.l2OpNorm_nonneg _).trans hMB; have := envHR_nonneg N D hMD0 hMB0 hLx hρ1
  have := envJR_nonneg N D hMD0 hMB0 hMA0 hLx hρ0 hρ1; have := envMA1R_nonneg D hMD0 hMA0 hLx hρ0
  have := envMA2R_nonneg D M_Delta hMA0 hLx hρ0; have := envMB2R_nonneg hMB0 hLx
  set M_step := (envMA2R D M_Delta M_A L_x ρ * envHR N D M_Delta M_B L_x ρ +
    2 * envMA1R D M_Delta M_A L_x ρ * envJR N D M_Delta M_B M_A L_x ρ + envMB2R M_B L_x) *
    ‖U‖ * ‖V‖
  rw [envMH2R_def, div_mul_eq_mul_div, div_mul_eq_mul_div]
  refine prefix_geom_bound ξ.len (fun j ↦ frobeniusNorm (fderiv2 (fun Q ↦
    ssmStatePrefix Q ξ.inputs j) W U V)) ρ M_step hρ0 hρ1 (by positivity)
    (by simp [fderiv2, ssmStatePrefix_zero]) (fun j hj ↦ by
      have hEq := funext fun Q : SSMWeights N D ↦ ssmStatePrefix_succ_of_not_lt Q ξ.inputs hj
      rw [hEq]) (fun j hj ↦ ?_) k
  let xj := ξ.inputs ⟨j, hj⟩; let H_j (Q : SSMWeights N D) := ssmStatePrefix Q ξ.inputs j
  have hrec : fderiv2 (fun Q ↦ ssmStatePrefix Q ξ.inputs (j + 1)) W U V =
      (Matrix.hadamard (fderiv2 (fun Z ↦ ssmBarA Z xj) W U V) (H_j W) +
        Matrix.hadamard (fderiv ℝ (fun Z ↦ ssmBarA Z xj) W U) (fderiv ℝ H_j W V) +
        Matrix.hadamard (fderiv ℝ (fun Z ↦ ssmBarA Z xj) W V) (fderiv ℝ H_j W U)) +
        Matrix.hadamard (ssmBarA W xj) (fderiv2 H_j W U V) +
        fderiv2 (fun Z ↦ ssmBarB Z xj * Matrix.diagonal (fun d ↦ xj.ofLp d)) W U V := by
    ext n d; rw [← (deriv2At_mat W U V (contDiff_ssmStatePrefix_left ξ.inputs (j + 1)) n d).2.2.2]
    have hEq : ∀ Q, ssmStatePrefix Q ξ.inputs (j + 1) n d = ssmBarA Q xj n d * H_j Q n d +
        (ssmBarB Q xj * Matrix.diagonal (fun d' ↦ xj.ofLp d')) n d := fun Q ↦ by
      rw [ssmStatePrefix_succ_of_lt _ _ hj]; simp [Matrix.hadamard, xj, H_j]
    simp_rw [fderiv2, hEq]
    exact (deriv2At_add (deriv2At_mul (deriv2At_mat W U V (contDiff_ssmBarA_left xj) n d)
      (deriv2At_mat W U V (contDiff_ssmStatePrefix_left ξ.inputs j) n d))
      (deriv2At_mat W U V (c2BarB_diag xj) n d)).2.2.2.trans
      (by simp [Matrix.hadamard, fderiv2, H_j])
  have hA1 : ∀ P, frobeniusNorm (fderiv ℝ (fun V' ↦ ssmBarA V' xj) W P) ≤
      envMA1R D M_Delta M_A L_x ρ * ‖P‖ := fun P ↦ by
    refine (frobeniusNorm_fderiv_ssmBarA_le hγ hδ hStab hIn hξ ⟨j, hj⟩ P).trans ?_; rw [envMA1R_def]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (add_le_add (ssmKDelta_le_envMKDelta hMD hLx) (mul_le_mul_of_nonneg_right hMA hLx)) hρ0)
      (norm_nonneg P)
  have hT1 := (frobeniusNorm_hadamard_le _ _).trans (mul_le_mul
    (d2BarA_le hγ hδ hStab hIn hξ hMD hMA ⟨j, hj⟩ U V)
    ((frobeniusNorm_ssmStatePrefix_le hγ hδ hStab hIn hξ j).trans (ssmHR_le_envHR hMD hMB hLx hρ1))
    (frobeniusNorm_nonneg _) (by positivity))
  have hT23 : ∀ P Q, frobeniusNorm (Matrix.hadamard (fderiv ℝ (fun Z ↦ ssmBarA Z xj) W P)
      (fderiv ℝ H_j W Q)) ≤ envMA1R D M_Delta M_A L_x ρ * ‖P‖ *
        (envJR N D M_Delta M_B M_A L_x ρ * ‖Q‖) := fun P Q ↦
    (frobeniusNorm_hadamard_le _ _).trans (mul_le_mul (hA1 P)
      (d1State_le hγ hδ hStab hIn hξ hMD hMB hMA j Q) (frobeniusNorm_nonneg _) (by positivity))
  have hT4 := (frobeniusNorm_hadamard_le_norm_mul (ssmBarA W xj) (fderiv2 H_j W U V)).trans <|
    mul_le_mul_of_nonneg_right (norm_ssmBarA_le_rho hγ hδ hStab hξ ⟨j, hj⟩) (frobeniusNorm_nonneg _)
  rw [hrec]; refine (frob_add3 _ _ _ (frob_add3 _ _ _ hT1 (hT23 U V) (hT23 V U)) hT4
    (d2BarB_le ((hIn.2 ξ hξ).2 ⟨j, hj⟩) hMB U V)).trans_eq ?_; dsimp only [M_step, ρ]; ring
include hMC
private theorem d2Out_le (t : Fin ξ.len) (U V : SSMWeights N D) :
    ‖fderiv2 (fun Z' ↦ ssmOutput Z' ξ.inputs t) W U V‖ ≤ L_x *
      (M_C * envMH2R N D M_Delta M_B M_A L_x (Real.exp (-γ * δ)) +
        2 * envJR N D M_Delta M_B M_A L_x (Real.exp (-γ * δ))) * ‖U‖ * ‖V‖ := by
  let Ht (Q : SSMWeights N D) := ssmHiddenState Q ξ.inputs t
  have hout : fderiv2 (fun Z' ↦ ssmOutput Z' ξ.inputs t) W U V =
      Matrix.toEuclideanRectCLM (fderiv2 Ht W U V)ᵀ (ssmVecC W (ξ.inputs t)) +
        Matrix.toEuclideanRectCLM (fderiv ℝ Ht W U)ᵀ (ssmVecC V (ξ.inputs t)) +
        Matrix.toEuclideanRectCLM (fderiv ℝ Ht W V)ᵀ (ssmVecC U (ξ.inputs t)) := by
    ext d; rw [← (deriv2At_piLp W U V (contDiff_ssmOutput_left ξ.inputs t) d).2.2.2]
    have hEq : ∀ Q, (ssmOutput Q ξ.inputs t).ofLp d = ∑ n : Fin N,
        Ht Q n d * (Matrix.toEuclideanRectCLM (wC Q) (ξ.inputs t)).ofLp n :=
      fun Q ↦ by rw [ssmOutput_ofLp, ssmVecC_def]
    simp_rw [fderiv2, hEq]
    exact (deriv2At_sum Finset.univ fun n _ ↦ deriv2At_mul
      (deriv2At_mat W U V (contDiff_ssmHiddenState_left ξ.inputs t) n d)
      (deriv2At_rect wC (fun i j ↦ Sum.inr (Sum.inr (Sum.inl (i, j)))) wC_apply W U V
        (ξ.inputs t) n)).2.2.2.trans (by
      change _ = ((fderiv2 Ht W U V)ᵀ *ᵥ (ssmVecC W (ξ.inputs t)).ofLp) d +
        ((fderiv ℝ Ht W U)ᵀ *ᵥ (ssmVecC V (ξ.inputs t)).ofLp) d +
        ((fderiv ℝ Ht W V)ᵀ *ᵥ (ssmVecC U (ξ.inputs t)).ofLp) d
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ssmVecC_def,
        ← Finset.sum_add_distrib, fderiv2, Ht]; exact Finset.sum_congr rfl fun _ _ ↦ by ring)
  set ρ := Real.exp (-γ * δ); set xt := ξ.inputs t
  have hxt := (hIn.2 ξ hξ).2 t; have hLx := hIn.1.le; have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hMD0 := (Matrix.l2OpNorm_nonneg _).trans hMD; have hMA0 := (norm_nonneg _).trans hMA
  have hMB0 := (Matrix.l2OpNorm_nonneg _).trans hMB
  have := envMH2R_nonneg N D hMD0 hMB0 hMA0 hLx hρ0 hρ1
  have := envJR_nonneg N D hMD0 hMB0 hMA0 hLx hρ0 hρ1
  have hCW : ‖ssmVecC W xt‖ ≤ M_C * L_x := by rw [ssmVecC_def]; exact norm_rect_le hMC hxt
  have hCP : ∀ P : SSMWeights N D, ‖ssmVecC P xt‖ ≤ ‖P‖ * L_x := fun P ↦ by
    rw [ssmVecC_def]; exact norm_rect_le (l2OpNorm_wC_le P) hxt
  have h1 := (norm_tr_rect _ (ssmVecC W xt)).trans (mul_le_mul
    (d2State_le hγ hδ hStab hIn hξ hMD hMB hMA (t.val + 1) U V) hCW (norm_nonneg _) (by positivity))
  have h23 : ∀ P Q, ‖Matrix.toEuclideanRectCLM (fderiv ℝ Ht W P)ᵀ (ssmVecC Q xt)‖ ≤
      envJR N D M_Delta M_B M_A L_x ρ * ‖P‖ * (‖Q‖ * L_x) := fun P Q ↦
    (norm_tr_rect _ (ssmVecC Q xt)).trans (mul_le_mul
      (d1State_le hγ hδ hStab hIn hξ hMD hMB hMA (t.val + 1) P) (hCP Q) (norm_nonneg _)
      (by positivity))
  rw [hout]; refine (((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (add_le_add (add_le_add h1 (h23 U V)) (h23 V U))).trans_eq ?_; dsimp only [ρ]; ring
end PointwiseSSM

/-- Continuity of the single-layer sequence-loss parameter gradient `W ↦ ∇_W 𝓛^S(W; ξ)`. -/
theorem continuous_grad_ssmSeqLoss
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ} {ξ : SeqPair D}
    (hell : ∀ t : Fin ξ.len, ContDiff ℝ 2 (fun y ↦ ell t.val y (ξ.targets t))) :
    Continuous (fun W : SSMWeights N D ↦ ∇ (fun V ↦ ssmSeqLoss ell V ξ) W) :=
  (contDiff_ssmSeqLoss hell).continuous_gradient (by decide)

/-- Operator-norm bound on the sequence-loss parameter Hessian. -/
theorem norm_fderiv_grad_ssmSeqLoss_le (hγ : 0 < γ) (hδ : 0 < δ)
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ} {W : SSMWeights N D}
    (hStab : W ∈ ssmStabilitySet N D γ δ Z) (hLoss : SingleLayerLossRegularity ell Z W L_ell H_ell)
    (hIn : SeqTokenNormLe Z L_x) (hMD : (wDelta W).l2OpNorm ≤ M_Delta)
    (hMB : (wB W).l2OpNorm ≤ M_B) (hMC : (wC W).l2OpNorm ≤ M_C) (hMA : ‖vecA W‖ ≤ M_A)
    {ξ : SeqPair D} (hξ : ξ ∈ Z) : ‖fderiv ℝ (∇ (fun V ↦ ssmSeqLoss ell V ξ)) W‖ ≤
      ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x (Real.exp (-γ * δ)) := by
  rcases hLoss with ⟨hLell, hHell, hellC2, hellBnd⟩; set ρ := Real.exp (-γ * δ)
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le; have hLx := hIn.1.le; have hlen1 := (hIn.2 ξ hξ).1
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith); have h1ρ := sub_pos.mpr hρ1
  have hlen_pos : (0 : ℝ) < ξ.len := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set L := ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x ρ
  have hL0 := ssmSmoothConst_nonneg N D ((Matrix.l2OpNorm_nonneg _).trans hMD)
    ((Matrix.l2OpNorm_nonneg _).trans hMB) ((Matrix.l2OpNorm_nonneg _).trans hMC)
    ((norm_nonneg _).trans hMA) hLell.le hHell.le hLx hρ0 hρ1
  let ϕ : SSMWeights N D → ℝ := fun V ↦ ssmSeqLoss ell V ξ
  have hϕ : ContDiff ℝ 2 ϕ := contDiff_ssmSeqLoss (hellC2 ξ hξ)
  have hdout : ∀ (t : Fin ξ.len) (P : SSMWeights N D),
      ‖fderiv ℝ (fun V ↦ ssmOutput V ξ.inputs t) W P‖ ≤
        L_x * (envHR N D M_Delta M_B L_x ρ + M_C * envJR N D M_Delta M_B M_A L_x ρ) * ‖P‖ :=
    fun t P ↦ (norm_fderiv_ssmOutput_le hγ hδ hStab hIn hξ t P).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add
        (ssmHR_le_envHR hMD hMB hLx hρ1) (mul_le_mul hMC (ssmJR_le_envJR hMD hMB hMA hLx hρ0 hρ1)
          (div_nonneg (ssmKW_nonneg W hLx hρ0 hρ1) h1ρ.le) ((Matrix.l2OpNorm_nonneg _).trans hMC)))
        hLx) (norm_nonneg P)
  refine ContinuousLinearMap.opNorm_le_bound _ hL0 fun V ↦ ?_
  set U := fderiv ℝ (∇ ϕ) W V
  let ϕ_t (t : Fin ξ.len) (Q : SSMWeights N D) := ell t.val (ssmOutput Q ξ.inputs t) (ξ.targets t)
  have htoken : ∀ t : Fin ξ.len, |fderiv2 (ϕ_t t) W U V| ≤ L * ‖U‖ * ‖V‖ := fun t ↦ by
    let g : EuclideanSpace ℝ (Fin D) → ℝ := fun y ↦ ell t.val y (ξ.targets t)
    let y : SSMWeights N D → EuclideanSpace ℝ (Fin D) := fun Q ↦ ssmOutput Q ξ.inputs t
    have hg : ContDiff ℝ 2 g := hellC2 ξ hξ t
    have hy : ContDiff ℝ 2 y := contDiff_ssmOutput_left ξ.inputs t
    have h1 : ∀ Q, fderiv ℝ (ϕ_t t) Q U = ⟪∇ g (y Q), fderiv ℝ y Q U⟫ := fun Q ↦ by
      change fderiv ℝ (g ∘ y) Q U = _
      rw [fderiv_comp Q (c2Diff hg (y Q)) (c2Diff hy Q), comp_apply,
        ← toDual_gradient (f := g) (x := y Q), InnerProductSpace.toDual_apply_apply]
    have hF1 : HasFDerivAt (fun Q ↦ ∇ g (y Q)) ((fderiv ℝ (∇ g) (y W)).comp (fderiv ℝ y W)) W :=
      ((hg.gradient_right (m := 1) (by decide)).differentiable one_ne_zero (y W)).hasFDerivAt.comp
        W (c2Diff hy W).hasFDerivAt
    have hd2_eq : fderiv2 (ϕ_t t) W U V =
        ⟪∇ g (y W), fderiv2 y W U V⟫ + ⟪fderiv ℝ (∇ g) (y W) (fderiv ℝ y W V), fderiv ℝ y W U⟫ := by
      change fderiv ℝ (fun Q ↦ fderiv ℝ (ϕ_t t) Q U) W V = _; simp_rw [h1]
      rw [(hF1.inner ℝ (diffF2 hy W U).hasFDerivAt).fderiv]; rfl
    have hcs := (abs_real_inner_le_norm (fderiv ℝ (∇ g) (y W) (fderiv ℝ y W V))
      (fderiv ℝ y W U)).trans (mul_le_mul_of_nonneg_right
        ((fderiv ℝ (∇ g) (y W)).le_opNorm (fderiv ℝ y W V)) (norm_nonneg (fderiv ℝ y W U)))
    have hA := hcs.trans (mul_le_mul ((mul_le_mul_of_nonneg_right (hellBnd ξ hξ t).2
      (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left (hdout t V) hHell.le)) (hdout t U)
      (norm_nonneg _) (mul_nonneg hHell.le ((norm_nonneg _).trans (hdout t V))))
    have hB := (abs_real_inner_le_norm (∇ g (y W)) (fderiv2 y W U V)).trans (mul_le_mul
      (hellBnd ξ hξ t).1 (d2Out_le hγ hδ hStab hIn hξ hMD hMB hMC hMA t U V) (norm_nonneg _)
      hLell.le)
    rw [hd2_eq, add_comm]; refine ((abs_add_le _ _).trans (add_le_add hA hB)).trans_eq ?_
    dsimp only [L, ρ]; rw [ssmSmoothConst_def]; ring
  have hsum2 : fderiv2 ϕ W U V = (1 / (ξ.len : ℝ)) * ∑ t : Fin ξ.len, fderiv2 (ϕ_t t) W U V := by
    have h := (deriv2At_mul (deriv2At_const W U V (1 / (ξ.len : ℝ))) (deriv2At_sum Finset.univ
      fun t _ ↦ (⟨(hellC2 ξ hξ t).comp (contDiff_ssmOutput_left ξ.inputs t), rfl, rfl, rfl⟩ :
        deriv2At W U V (ϕ_t t) _ _ _))).2.2.2
    simpa [ϕ, ssmSeqLoss_def, ϕ_t] using h
  have hid : fderiv2 ϕ W U V = ‖U‖ ^ 2 := by
    have hdual : ∀ Q, fderiv ℝ ϕ Q U = ⟪∇ ϕ Q, U⟫ := fun Q ↦ by
      rw [← toDual_gradient (f := ϕ) (x := Q), InnerProductSpace.toDual_apply_apply]
    change fderiv ℝ (fun Q ↦ fderiv ℝ ϕ Q U) W V = _; simp_rw [hdual]
    rw [(((hϕ.gradient_right (m := 1) (by decide)).differentiable one_ne_zero W).hasFDerivAt.inner ℝ
      (hasFDerivAt_const U W)).fderiv]; simp [U]
  have hb : ‖U‖ ^ 2 ≤ L * ‖U‖ * ‖V‖ := by
    rw [← abs_of_nonneg (sq_nonneg ‖U‖), ← hid, hsum2, abs_mul, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun t _ ↦ htoken t)) (by positivity)).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hlen_pos.ne']
  by_cases hU : ‖U‖ = 0
  · rw [hU]; positivity
  · have := lt_of_le_of_ne (norm_nonneg U) (Ne.symm hU); nlinarith
end SecondOrder

/-! ### Client Smoothness, Second Moment, Variance, and Total-Variation Heterogeneity -/

section LocalSmoothnessAndMoments
variable {N D K Ξ : ℕ} {p : Fin K → ℝ} {γ δ R M_Delta M_B M_C M_A L_ell H_ell L_x : ℝ}
  {Z : Set (SeqPair D)} {P_k : Measure (SeqPair D)} [IsProbabilityMeasure P_k]
  {P : Fin K → Measure (SeqPair D)} [∀ k, IsProbabilityMeasure (P k)]
  {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
  {L_k : SSMWeights N D → ℝ} {L_client : Fin K → SSMWeights N D → ℝ} {W_ref : SSMWeights N D}
private theorem sup_nbhd_bounds (f : SSMWeights N D → ℝ) (B : ℝ) (hR : 0 ≤ R)
    (hf : ∀ W ∈ localNeighborhood W_ref R, f W ≤ B) :
    (∀ W ∈ localNeighborhood W_ref R, f W ≤ sSup (f '' localNeighborhood W_ref R)) ∧
      sSup (f '' localNeighborhood W_ref R) ≤ B :=
  have hbdd : BddAbove (f '' localNeighborhood W_ref R) := ⟨B, fun _ ⟨W, hW, h⟩ ↦ h ▸ hf W hW⟩
  ⟨fun W hW ↦ le_csSup hbdd ⟨W, hW, rfl⟩,
    csSup_le ⟨f W_ref, W_ref, by simp [hR], rfl⟩ fun _ ⟨W, hW, h⟩ ↦ h ▸ hf W hW⟩

section GeneralEnvelopes
variable (hγ : 0 < γ) (hδ : 0 < δ) (hNbhd : localNeighborhood W_ref R ⊆ ssmStabilitySet N D γ δ Z)
  (hLoss : ∀ W ∈ localNeighborhood W_ref R, SingleLayerLossRegularity ell Z W L_ell H_ell)
  (hIn : SeqTokenNormLe Z L_x)
  (hMD : ∀ W ∈ localNeighborhood W_ref R, (wDelta W).l2OpNorm ≤ M_Delta)
  (hMB : ∀ W ∈ localNeighborhood W_ref R, (wB W).l2OpNorm ≤ M_B)
  (hMC : ∀ W ∈ localNeighborhood W_ref R, (wC W).l2OpNorm ≤ M_C)
  (hMA : ∀ W ∈ localNeighborhood W_ref R, ‖vecA W‖ ≤ M_A)
include hγ hδ hNbhd hLoss hIn hMD hMB hMC hMA

/-- Sequence-level gradient Lipschitz bound on `localNeighborhood W_ref R`. -/
theorem ssmSeqLoss_grad_lipschitz {ξ : SeqPair D} (hξ : ξ ∈ Z) {W V : SSMWeights N D}
    (hW : W ∈ localNeighborhood W_ref R) (hV : V ∈ localNeighborhood W_ref R) :
    ‖∇ (fun U ↦ ssmSeqLoss ell U ξ) W - ∇ (fun U ↦ ssmSeqLoss ell U ξ) V‖ ≤
      ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x (Real.exp (-γ * δ)) * ‖W - V‖ :=
  Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun Z' hZ' ↦ ((contDiff_ssmSeqLoss ((hLoss Z' hZ').2.2.1 ξ hξ)).gradient_right
      (m := 1) (by decide)).differentiable one_ne_zero Z')
    (fun Z' hZ' ↦ norm_fderiv_grad_ssmSeqLoss_le hγ hδ (hNbhd hZ') (hLoss Z' hZ') hIn (hMD Z' hZ')
      (hMB Z' hZ') (hMC Z' hZ') (hMA Z' hZ') hξ) (convex_localNeighborhood W_ref R) hV hW
/-- Local `L_{SSM,R}`-smoothness of `L_k`. -/
theorem ssm_local_smoothness (hZ : P_k Zᶜ = 0)
    (hUnbiased : UnbiasedGradOn (ssmSeqLoss ell) P_k L_k (localNeighborhood W_ref R))
    {W V : SSMWeights N D} (hW : W ∈ localNeighborhood W_ref R)
    (hV : V ∈ localNeighborhood W_ref R) : ‖∇ L_k W - ∇ L_k V‖ ≤
      ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x (Real.exp (-γ * δ)) * ‖W - V‖ := by
  have hgW := (hUnbiased W hW).2; have hgV := (hUnbiased V hV).2
  rw [← hgW.2, ← hgV.2, ← integral_sub hgW.1 hgV.1]
  have hae := (show ∀ᵐ ξ ∂P_k, ξ ∈ Z from mem_ae_iff.mpr hZ).mono fun ξ hξ ↦
    ssmSeqLoss_grad_lipschitz hγ hδ hNbhd hLoss hIn hMD hMB hMC hMA hξ hW hV
  exact (norm_integral_le_integral_norm _).trans <| (integral_mono_ae (hgW.1.sub hgV.1).norm
    (integrable_const _) hae).trans_eq (by simp [Measure.real])
/-- Local `L_{SSM,R}`-smoothness of `federatedGlobalObj p L_client`. -/
theorem federatedGlobalObj_ssm_smoothness (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k, p k = 1)
    (hZ : ∀ k, P k Zᶜ = 0) (hUnbiased : ∀ k, UnbiasedGradOn (ssmSeqLoss ell) (P k) (L_client k)
      (localNeighborhood W_ref R)) {W V : SSMWeights N D} (hW : W ∈ localNeighborhood W_ref R)
    (hV : V ∈ localNeighborhood W_ref R) :
    ‖∇ (federatedGlobalObj p L_client) W - ∇ (federatedGlobalObj p L_client) V‖ ≤
      ssmSmoothConst N D M_Delta M_B M_C M_A L_ell H_ell L_x (Real.exp (-γ * δ)) * ‖W - V‖ := by
  rw [(gradient_federatedGlobalObj p fun k ↦ (hUnbiased k W hW).1).2,
    (gradient_federatedGlobalObj p fun k ↦ (hUnbiased k V hV).1).2, ← Finset.sum_sub_distrib]
  simp_rw [← smul_sub]
  refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)).trans_eq
    (by rw [← Finset.sum_mul, hp_sum, one_mul])
  rw [norm_smul, Real.norm_of_nonneg (hp_nn k)]; exact mul_le_mul_of_nonneg_left
    (ssm_local_smoothness hγ hδ hNbhd hLoss hIn hMD hMB hMC hMA (hZ k) (hUnbiased k) hW hV)
    (hp_nn k)
/-- Sequence-gradient bound `‖∇_W 𝓛^S(W; ξ)‖_F ≤ G_{SSM,R}`. -/
theorem ssm_seq_grad_le_ssmGradMomentConst {W : SSMWeights N D}
    (hW : W ∈ localNeighborhood W_ref R) {ξ : SeqPair D} (hξ : ξ ∈ Z) :
    ‖∇ (fun V ↦ ssmSeqLoss ell V ξ) W‖ ≤
      ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x (Real.exp (-γ * δ)) :=
  (ssm_grad_bound hγ hδ (hNbhd hW) (hLoss W hW) hIn hξ).trans <|
    ssmGradBound_le_ssmGradMomentConst (hMD W hW) (hMB W hW) (hMC W hW) (hMA W hW)
      (hLoss W hW).1.le hIn.1.le (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by nlinarith))
/-- Second-moment bound `𝔼_ξ ‖∇ 𝓛^S‖² ≤ G_{SSM,R}²`. -/
theorem ssm_fedavg_g_constant (hZ : P_k Zᶜ = 0) {W : SSMWeights N D}
    (hW : W ∈ localNeighborhood W_ref R) : (∫ ξ, ‖∇ (fun V ↦ ssmSeqLoss ell V ξ) W‖ ^ 2 ∂P_k) ≤
      ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x (Real.exp (-γ * δ)) ^ 2 := by
  set G := ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x (Real.exp (-γ * δ))
  by_cases hint : Integrable (fun ξ ↦ ‖∇ (fun V ↦ ssmSeqLoss ell V ξ) W‖ ^ 2) P_k
  · have hae := (show ∀ᵐ ξ ∂P_k, ξ ∈ Z from mem_ae_iff.mpr hZ).mono fun ξ hξ ↦
      pow_le_pow_left₀ (norm_nonneg _)
        (ssm_seq_grad_le_ssmGradMomentConst hγ hδ hNbhd hLoss hIn hMD hMB hMC hMA hW hξ) 2
    exact (integral_mono_ae hint (integrable_const (G ^ 2)) hae).trans_eq (by simp [Measure.real])
  · rw [integral_undef hint]; exact sq_nonneg G
/-- Integrability and second moment under `UnbiasedGradOn`. -/
theorem ssm_fedavg_g_constant_integrable (hZ : P_k Zᶜ = 0)
    (hUnbiased : UnbiasedGradOn (ssmSeqLoss ell) P_k L_k (localNeighborhood W_ref R))
    {W : SSMWeights N D} (hW : W ∈ localNeighborhood W_ref R) :
    Integrable (fun ξ ↦ ‖∇ (fun V ↦ ssmSeqLoss ell V ξ) W‖ ^ 2) P_k ∧
      (∫ ξ, ‖∇ (fun V ↦ ssmSeqLoss ell V ξ) W‖ ^ 2 ∂P_k) ≤
        ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x (Real.exp (-γ * δ)) ^ 2 :=
  second_moment_le_sq hZ (hUnbiased W hW).2.1.aestronglyMeasurable fun _ hξ ↦
    ssm_seq_grad_le_ssmGradMomentConst hγ hδ hNbhd hLoss hIn hMD hMB hMC hMA hW hξ
/-- Single-layer SSM mini-batch gradient variance bound. -/
theorem ssm_variance_bound (hΞ : 1 ≤ Ξ) (hR : 0 ≤ R) (hZ : P_k Zᶜ = 0)
    (hUnbiased : UnbiasedGradOn (ssmSeqLoss ell) P_k L_k (localNeighborhood W_ref R)) :
    (∀ W ∈ localNeighborhood W_ref R,
      Integrable (fun batch ↦ ‖miniBatchGrad (ssmSeqLoss ell) W batch - ∇ L_k W‖ ^ 2)
        (miniBatchMeasure Ξ P_k) ∧ (∫ batch, ‖miniBatchGrad (ssmSeqLoss ell) W batch - ∇ L_k W‖ ^ 2
        ∂miniBatchMeasure Ξ P_k) ≤ ssmSigmaSq Ξ ell P_k L_k W_ref R) ∧
    ssmSigmaSq Ξ ell P_k L_k W_ref R ≤
      ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x (Real.exp (-γ * δ)) ^ 2 / (Ξ : ℝ) := by
  have hb := sup_nbhd_bounds (W_ref := W_ref)
    (fun W ↦ (∫ ξ, ‖∇ (fun V ↦ ssmSeqLoss ell V ξ) W‖ ^ 2 ∂P_k) - ‖∇ L_k W‖ ^ 2)
    (ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x (Real.exp (-γ * δ)) ^ 2) hR fun W hW ↦ by
      have h2 := ssm_fedavg_g_constant hγ hδ hNbhd hLoss hIn hMD hMB hMC hMA hZ hW
      linarith [sq_nonneg ‖∇ L_k W‖]
  refine ⟨fun W hW ↦ ?_, by
    rw [ssmSigmaSq_def]; exact (mul_le_mul_of_nonneg_left hb.2 (by positivity)).trans_eq (by ring)⟩
  have hvar := miniBatchGrad_variance_eq hΞ hZ hUnbiased hW fun ξ hξ ↦
    ssm_seq_grad_le_ssmGradMomentConst hγ hδ hNbhd hLoss hIn hMD hMB hMC hMA hW hξ
  exact ⟨hvar.1, hvar.2.trans_le (ssmSigmaSq_def Ξ ell P_k L_k W_ref R ▸
    mul_le_mul_of_nonneg_left (hb.1 W hW) (by positivity))⟩
/-- Nonnegativity of `ssmSigmaSq` when `1 ≤ Ξ`, `0 ≤ R`, and `UnbiasedGradOn` holds. -/
theorem ssmSigmaSq_nonneg (hΞ : 1 ≤ Ξ) (hR : 0 ≤ R) (hZ : P_k Zᶜ = 0)
    (hUnbiased : UnbiasedGradOn (ssmSeqLoss ell) P_k L_k (localNeighborhood W_ref R)) :
    0 ≤ ssmSigmaSq Ξ ell P_k L_k W_ref R :=
  (integral_nonneg fun _ ↦ sq_nonneg _).trans (((ssm_variance_bound hγ hδ hNbhd hLoss hIn
    hMD hMB hMC hMA hΞ hR hZ hUnbiased).1 W_ref (by simp [hR])).2)
/-- Single-layer SSM client heterogeneity bound under TV. -/
theorem ssm_gamma_tv_bound (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k, p k = 1) (hR : 0 ≤ R)
    (hZ : ∀ k, P k Zᶜ = 0) (hUnbiased : ∀ k, UnbiasedGradOn (ssmSeqLoss ell) (P k) (L_client k)
      (localNeighborhood W_ref R)) :
    (∀ W ∈ localNeighborhood W_ref R,
      ∑ k : Fin K, p k * ‖∇ (L_client k) W - ∇ (federatedGlobalObj p L_client) W‖ ^ 2 ≤
        ssmGammaSq p L_client W_ref R) ∧ ssmGammaSq p L_client W_ref R ≤
      4 * ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x (Real.exp (-γ * δ)) ^ 2 *
        heterogeneityTV p P := by
  have hW_ref : W_ref ∈ localNeighborhood W_ref R := by simp [hR]
  have hG0 : 0 ≤ ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x (Real.exp (-γ * δ)) :=
    ssmGradMomentConst_nonneg N D ((Matrix.l2OpNorm_nonneg _).trans (hMD W_ref hW_ref))
      ((Matrix.l2OpNorm_nonneg _).trans (hMB W_ref hW_ref))
      ((Matrix.l2OpNorm_nonneg _).trans (hMC W_ref hW_ref))
      ((norm_nonneg _).trans (hMA W_ref hW_ref)) (hLoss W_ref hW_ref).1.le hIn.1.le
      (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by nlinarith))
  exact sup_nbhd_bounds _ _ hR fun W hW ↦ heterogeneity_grad_diff_le_four_mul_tv hp_nn hp_sum hZ
    hUnbiased hG0 (fun U hU ξ hξ ↦
      ssm_seq_grad_le_ssmGradMomentConst hγ hδ hNbhd hLoss hIn hMD hMB hMC hMA hU hξ) hW
end GeneralEnvelopes

/-- Nonnegativity of `ssmGammaSq` for nonnegative client weights `0 ≤ p k` and `0 ≤ R`. -/
theorem ssmGammaSq_nonneg (hp_nn : ∀ k, 0 ≤ p k) (L_client : Fin K → SSMWeights N D → ℝ)
    (W_ref : SSMWeights N D) (hR : 0 ≤ R) : 0 ≤ ssmGammaSq p L_client W_ref R := by
  let ψ : SSMWeights N D → ℝ := fun W ↦
    ∑ k : Fin K, p k * ‖∇ (L_client k) W - ∇ (federatedGlobalObj p L_client) W‖ ^ 2
  have h0 : 0 ≤ ψ W_ref := Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp_nn k) (sq_nonneg _)
  by_cases hbdd : BddAbove (ψ '' localNeighborhood W_ref R)
  · exact h0.trans (le_csSup hbdd ⟨W_ref, by simp [hR], rfl⟩)
  · rw [ssmGammaSq_def, Real.sSup_of_not_bddAbove hbdd]

section RadiusEnvelopes
private theorem rMD : ∀ W ∈ localNeighborhood W_ref R,
    (wDelta W).l2OpNorm ≤ (wDelta W_ref).l2OpNorm + R :=
  fun _ ↦ l2OpNorm_wDelta_le_of_mem_localNeighborhood
private theorem rMB : ∀ W ∈ localNeighborhood W_ref R,
    (wB W).l2OpNorm ≤ (wB W_ref).l2OpNorm + R := fun _ ↦ l2OpNorm_wB_le_of_mem_localNeighborhood
private theorem rMC : ∀ W ∈ localNeighborhood W_ref R,
    (wC W).l2OpNorm ≤ (wC W_ref).l2OpNorm + R := fun _ ↦ l2OpNorm_wC_le_of_mem_localNeighborhood
private theorem rMA : ∀ W ∈ localNeighborhood W_ref R, ‖vecA W‖ ≤ ‖vecA W_ref‖ + R :=
  fun _ ↦ norm_vecA_le_of_mem_localNeighborhood
variable (hγ : 0 < γ) (hδ : 0 < δ) (hNbhd : localNeighborhood W_ref R ⊆ ssmStabilitySet N D γ δ Z)
  (hLoss : ∀ W ∈ localNeighborhood W_ref R, SingleLayerLossRegularity ell Z W L_ell H_ell)
  (hIn : SeqTokenNormLe Z L_x)
include hγ hδ hNbhd hLoss hIn

/-- Round-envelope specialization of `ssm_local_smoothness`. -/
theorem ssm_local_smoothness_add_radius (hZ : P_k Zᶜ = 0)
    (hUnbiased : UnbiasedGradOn (ssmSeqLoss ell) P_k L_k (localNeighborhood W_ref R))
    {W V : SSMWeights N D} (hW : W ∈ localNeighborhood W_ref R)
    (hV : V ∈ localNeighborhood W_ref R) : ‖∇ L_k W - ∇ L_k V‖ ≤ ssmSmoothConst N D
      ((wDelta W_ref).l2OpNorm + R) ((wB W_ref).l2OpNorm + R) ((wC W_ref).l2OpNorm + R)
      (‖vecA W_ref‖ + R) L_ell H_ell L_x (Real.exp (-γ * δ)) * ‖W - V‖ :=
  ssm_local_smoothness hγ hδ hNbhd hLoss hIn rMD rMB rMC rMA hZ hUnbiased hW hV
/-- Round-envelope specialization. -/
theorem ssm_fedavg_g_constant_add_radius (hZ : P_k Zᶜ = 0) {W : SSMWeights N D}
    (hW : W ∈ localNeighborhood W_ref R) : (∫ ξ, ‖∇ (fun V ↦ ssmSeqLoss ell V ξ) W‖ ^ 2 ∂P_k) ≤
      ssmGradMomentConst N D ((wDelta W_ref).l2OpNorm + R) ((wB W_ref).l2OpNorm + R)
        ((wC W_ref).l2OpNorm + R) (‖vecA W_ref‖ + R) L_ell L_x (Real.exp (-γ * δ)) ^ 2 :=
  ssm_fedavg_g_constant hγ hδ hNbhd hLoss hIn rMD rMB rMC rMA hZ hW
/-- Round-envelope specialization of `ssm_variance_bound`. -/
theorem ssm_variance_bound_add_radius (hΞ : 1 ≤ Ξ) (hR : 0 ≤ R) (hZ : P_k Zᶜ = 0)
    (hUnbiased : UnbiasedGradOn (ssmSeqLoss ell) P_k L_k (localNeighborhood W_ref R)) :
    (∀ W ∈ localNeighborhood W_ref R,
      Integrable (fun batch ↦ ‖miniBatchGrad (ssmSeqLoss ell) W batch - ∇ L_k W‖ ^ 2)
        (miniBatchMeasure Ξ P_k) ∧ (∫ batch, ‖miniBatchGrad (ssmSeqLoss ell) W batch - ∇ L_k W‖ ^ 2
        ∂miniBatchMeasure Ξ P_k) ≤ ssmSigmaSq Ξ ell P_k L_k W_ref R) ∧
    ssmSigmaSq Ξ ell P_k L_k W_ref R ≤ ssmGradMomentConst N D ((wDelta W_ref).l2OpNorm + R)
      ((wB W_ref).l2OpNorm + R) ((wC W_ref).l2OpNorm + R) (‖vecA W_ref‖ + R) L_ell L_x
      (Real.exp (-γ * δ)) ^ 2 / (Ξ : ℝ) :=
  ssm_variance_bound hγ hδ hNbhd hLoss hIn rMD rMB rMC rMA hΞ hR hZ hUnbiased
/-- Round-envelope specialization of `ssm_gamma_tv_bound`. -/
theorem ssm_gamma_tv_bound_add_radius (hp_nn : ∀ k, 0 ≤ p k) (hp_sum : ∑ k, p k = 1)
    (hR : 0 ≤ R) (hZ : ∀ k, P k Zᶜ = 0) (hUnbiased : ∀ k, UnbiasedGradOn (ssmSeqLoss ell) (P k)
      (L_client k) (localNeighborhood W_ref R)) :
    (∀ W ∈ localNeighborhood W_ref R,
      ∑ k : Fin K, p k * ‖∇ (L_client k) W - ∇ (federatedGlobalObj p L_client) W‖ ^ 2 ≤
        ssmGammaSq p L_client W_ref R) ∧ ssmGammaSq p L_client W_ref R ≤ 4 * ssmGradMomentConst N D
      ((wDelta W_ref).l2OpNorm + R) ((wB W_ref).l2OpNorm + R) ((wC W_ref).l2OpNorm + R)
      (‖vecA W_ref‖ + R) L_ell L_x (Real.exp (-γ * δ)) ^ 2 * heterogeneityTV p P :=
  ssm_gamma_tv_bound hγ hδ hNbhd hLoss hIn rMD rMB rMC rMA hp_nn hp_sum hR hZ hUnbiased
end RadiusEnvelopes
end LocalSmoothnessAndMoments
end Papers.arxiv_2610_02659
