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

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Calculus.FDeriv.Pi.Lp
import TauCeti.Analysis.Calculus.Gradient

/-!
# Single-Layer Selective SSM Gradient Bound and Local Lipschitz Continuity

Smoothness (`C²`), forward hidden-state bounds, parameter Jacobian bounds, sequence-loss gradient
bounds, neighborhood envelope comparisons, and local Lipschitz
continuity for single-layer selective state space
models from `arXiv:2610.02659v2`, proved under standard Lean axioms.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2610_02659

open ContinuousLinearMap
open scoped ENNReal Gradient Matrix Matrix.Norms.Elementwise RealInnerProductSpace Topology

/-! ### Single-Layer Gradient Constants and Local-Neighborhood Envelopes -/

/-- Time-scale norm bound constant `K_Δ(W) = ‖W_Δ‖_2 L_x + √D log 2`. -/
def ssmKDelta {N D : ℕ} (W : SSMWeights N D) (L_x : ℝ) : ℝ :=
  Matrix.l2OpNorm (wDelta W) * L_x + Real.sqrt D * Real.log 2

/-- Input-projection norm bound constant `K_B(W) = ‖W_B‖_2 L_x²`. -/
def ssmKB {N D : ℕ} (W : SSMWeights N D) (L_x : ℝ) : ℝ := Matrix.l2OpNorm (wB W) * L_x ^ 2

/-- Hidden-state parameter-sensitivity constant `K_W(W)`. -/
def ssmKW {N D : ℕ} (W : SSMWeights N D) (L_x ρ : ℝ) : ℝ :=
  (N : ℝ) * (D : ℝ) * ssmKB W L_x * ssmKDelta W L_x *
    (ssmKDelta W L_x + Real.sqrt D * ‖vecA W‖ * L_x) * (ρ / (1 - ρ)) +
    L_x ^ 2 * Real.sqrt N * ssmKDelta W L_x + L_x * Real.sqrt D * ssmKB W L_x

/-- Single-layer selective SSM sequence-gradient bounding function `𝓖_SSM(W)`. -/
def ssmGradBound {N D : ℕ} (W : SSMWeights N D) (L_ell L_x ρ : ℝ) : ℝ :=
  L_ell * L_x * (ssmKB W L_x * ssmKDelta W L_x * Real.sqrt (N * D) / (1 - ρ) +
    Matrix.l2OpNorm (wC W) * (ssmKW W L_x ρ / (1 - ρ)))

/-- Neighborhood envelope `M_{K_Δ} = M_Δ L_x + √D log 2`. -/
def envMKDelta (D : ℕ) (M_Delta L_x : ℝ) : ℝ := M_Delta * L_x + Real.sqrt D * Real.log 2

/-- Neighborhood envelope `M_{K_B} = M_B L_x²`. -/
def envMKB (M_B L_x : ℝ) : ℝ := M_B * L_x ^ 2

/-- Neighborhood envelope `M_{K_W}` for the hidden-state parameter Jacobian. -/
def envMKW (N D : ℕ) (M_Delta M_B M_A L_x ρ : ℝ) : ℝ :=
  (N : ℝ) * (D : ℝ) * envMKB M_B L_x * envMKDelta D M_Delta L_x *
    (envMKDelta D M_Delta L_x + Real.sqrt D * M_A * L_x) * (ρ / (1 - ρ)) +
    L_x ^ 2 * Real.sqrt N * envMKDelta D M_Delta L_x + L_x * Real.sqrt D * envMKB M_B L_x

/-- Neighborhood hidden-state Frobenius norm envelope `H_R = M_{K_B} M_{K_Δ} √(N D) / (1 - ρ)`. -/
def envHR (N D : ℕ) (M_Delta M_B L_x ρ : ℝ) : ℝ :=
  envMKB M_B L_x * envMKDelta D M_Delta L_x * Real.sqrt (N * D) / (1 - ρ)

/-- Neighborhood hidden-state parameter-Jacobian envelope `J_R = M_{K_W} / (1 - ρ)`. -/
def envJR (N D : ℕ) (M_Delta M_B M_A L_x ρ : ℝ) : ℝ :=
  envMKW N D M_Delta M_B M_A L_x ρ / (1 - ρ)

/-- Uniform gradient-norm envelope `G_{SSM,R} = L_ℓ L_x (H_R + M_C J_R)`. -/
def ssmGradMomentConst (N D : ℕ) (M_Delta M_B M_C M_A L_ell L_x ρ : ℝ) : ℝ :=
  L_ell * L_x * (envHR N D M_Delta M_B L_x ρ + M_C * envJR N D M_Delta M_B M_A L_x ρ)

/-- Local Lipschitz constant `L_{𝓖_{SSM,R}}` of `ssmGradBound` over `localNeighborhood W_ref R`. -/
def lipGradBound {N D : ℕ} (W_ref : SSMWeights N D) (R L_ell L_x ρ : ℝ) : ℝ :=
  let M_Delta := Matrix.l2OpNorm (wDelta W_ref) + R; let M_B := Matrix.l2OpNorm (wB W_ref) + R
  let M_C := Matrix.l2OpNorm (wC W_ref) + R; let M_A := ‖vecA W_ref‖ + R
  let MKD := envMKDelta D M_Delta L_x; let MKB := envMKB M_B L_x
  let LP1 := MKB * L_x + MKD * L_x ^ 2; let LP2 := L_x + Real.sqrt D * L_x
  let LP3 := (MKB * MKD) * LP2 + (MKD + Real.sqrt D * M_A * L_x) * LP1
  let LKW := (N : ℝ) * (D : ℝ) * (ρ / (1 - ρ)) * LP3 + L_x ^ 3 * Real.sqrt N +
    L_x ^ 3 * Real.sqrt D
  L_ell * L_x * (Real.sqrt (N * D) / (1 - ρ) * LP1 +
    (1 / (1 - ρ)) * (M_C * LKW + envMKW N D M_Delta M_B M_A L_x ρ))

theorem ssmKDelta_def {N D : ℕ} (W : SSMWeights N D) (L_x : ℝ) :
    ssmKDelta W L_x = Matrix.l2OpNorm (wDelta W) * L_x + Real.sqrt D * Real.log 2 := rfl
theorem ssmKB_def {N D : ℕ} (W : SSMWeights N D) (L_x : ℝ) :
    ssmKB W L_x = Matrix.l2OpNorm (wB W) * L_x ^ 2 := rfl
theorem ssmKW_def {N D : ℕ} (W : SSMWeights N D) (L_x ρ : ℝ) :
    ssmKW W L_x ρ = (N : ℝ) * (D : ℝ) * ssmKB W L_x * ssmKDelta W L_x *
      (ssmKDelta W L_x + Real.sqrt D * ‖vecA W‖ * L_x) * (ρ / (1 - ρ)) +
      L_x ^ 2 * Real.sqrt N * ssmKDelta W L_x + L_x * Real.sqrt D * ssmKB W L_x := rfl
theorem ssmGradBound_def {N D : ℕ} (W : SSMWeights N D) (L_ell L_x ρ : ℝ) :
    ssmGradBound W L_ell L_x ρ =
      L_ell * L_x * (ssmKB W L_x * ssmKDelta W L_x * Real.sqrt (N * D) / (1 - ρ) +
        Matrix.l2OpNorm (wC W) * (ssmKW W L_x ρ / (1 - ρ))) := rfl
theorem envMKDelta_def (D : ℕ) (M_Delta L_x : ℝ) :
    envMKDelta D M_Delta L_x = M_Delta * L_x + Real.sqrt D * Real.log 2 := rfl
theorem envMKB_def (M_B L_x : ℝ) : envMKB M_B L_x = M_B * L_x ^ 2 := rfl
theorem envMKW_def (N D : ℕ) (M_Delta M_B M_A L_x ρ : ℝ) :
    envMKW N D M_Delta M_B M_A L_x ρ =
      (N : ℝ) * (D : ℝ) * envMKB M_B L_x * envMKDelta D M_Delta L_x *
        (envMKDelta D M_Delta L_x + Real.sqrt D * M_A * L_x) * (ρ / (1 - ρ)) +
        L_x ^ 2 * Real.sqrt N * envMKDelta D M_Delta L_x +
        L_x * Real.sqrt D * envMKB M_B L_x := rfl
theorem envHR_def (N D : ℕ) (M_Delta M_B L_x ρ : ℝ) :
    envHR N D M_Delta M_B L_x ρ =
      envMKB M_B L_x * envMKDelta D M_Delta L_x * Real.sqrt (N * D) / (1 - ρ) := rfl
theorem envJR_def (N D : ℕ) (M_Delta M_B M_A L_x ρ : ℝ) :
    envJR N D M_Delta M_B M_A L_x ρ = envMKW N D M_Delta M_B M_A L_x ρ / (1 - ρ) := rfl
theorem ssmGradMomentConst_def (N D : ℕ) (M_Delta M_B M_C M_A L_ell L_x ρ : ℝ) :
    ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x ρ =
      L_ell * L_x * (envHR N D M_Delta M_B L_x ρ + M_C * envJR N D M_Delta M_B M_A L_x ρ) := rfl

theorem ssmKDelta_nonneg {N D : ℕ} (W : SSMWeights N D) {L_x : ℝ} (hLx : 0 ≤ L_x) :
    0 ≤ ssmKDelta W L_x := by
  have := Matrix.l2OpNorm_nonneg (wDelta W); have := Real.log_pos one_lt_two
  dsimp [ssmKDelta]; positivity
@[simp] theorem ssmKB_nonneg {N D : ℕ} (W : SSMWeights N D) (L_x : ℝ) : 0 ≤ ssmKB W L_x :=
  mul_nonneg (Matrix.l2OpNorm_nonneg _) (sq_nonneg _)
theorem ssmKW_nonneg {N D : ℕ} (W : SSMWeights N D) {L_x ρ : ℝ}
    (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) : 0 ≤ ssmKW W L_x ρ := by
  have := ssmKDelta_nonneg W hLx; have := ssmKB_nonneg W L_x; have : 0 < 1 - ρ := sub_pos.mpr hρ1
  dsimp [ssmKW]; positivity
theorem ssmGradBound_nonneg {N D : ℕ} (W : SSMWeights N D) {L_ell L_x ρ : ℝ}
    (hLell : 0 ≤ L_ell) (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    0 ≤ ssmGradBound W L_ell L_x ρ := by
  have := ssmKDelta_nonneg W hLx; have := ssmKB_nonneg W L_x
  have := ssmKW_nonneg W hLx hρ0 hρ1; have := Matrix.l2OpNorm_nonneg (wC W)
  have : 0 < 1 - ρ := sub_pos.mpr hρ1; dsimp [ssmGradBound]; positivity
theorem ssmGradMomentConst_nonneg (N D : ℕ) {M_Delta M_B M_C M_A L_ell L_x ρ : ℝ}
    (hMD : 0 ≤ M_Delta) (hMB : 0 ≤ M_B) (hMC : 0 ≤ M_C) (hMA : 0 ≤ M_A)
    (hLell : 0 ≤ L_ell) (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    0 ≤ ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x ρ := by
  have := Real.log_pos one_lt_two; have : 0 < 1 - ρ := sub_pos.mpr hρ1
  dsimp [ssmGradMomentConst, envHR, envJR, envMKW, envMKDelta, envMKB]; positivity

/-! ### Smoothness (`C^k` and `C²`) of Single-Layer Selective SSM Maps -/

section Smoothness
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {N D S : ℕ} {k : WithTop ℕ∞}

private theorem contDiff_matrix {m n : Type*} [Fintype m] [Fintype n] {Φ : E → Matrix m n ℝ} :
    ContDiff ℝ k Φ ↔ ∀ i j, ContDiff ℝ k (fun z ↦ Φ z i j) :=
  contDiff_pi.trans (forall_congr' fun _ ↦ contDiff_pi)
private theorem differentiableAt_matrix {m n : Type*} [Finite m] [Finite n]
    {Φ : E → Matrix m n ℝ} {z : E} :
    DifferentiableAt ℝ Φ z ↔ ∀ i j, DifferentiableAt ℝ (fun z' ↦ Φ z' i j) z := by
  cases nonempty_fintype m; cases nonempty_fintype n
  exact differentiableAt_pi.trans (forall_congr' fun _ ↦ differentiableAt_pi)
private theorem fderiv_matrix_apply {m n : Type*} [Finite m] [Finite n]
    {Φ : E → Matrix m n ℝ} {z u : E} (hΦ : DifferentiableAt ℝ Φ z) (i : m) (j : n) :
    fderiv ℝ Φ z u i j = fderiv ℝ (fun z' ↦ Φ z' i j) z u := by
  cases nonempty_fintype m; cases nonempty_fintype n
  rw [(hasFDerivAt_pi'.mp (hasFDerivAt_pi'.mp hΦ.hasFDerivAt i) j).fderiv]; rfl

/-- Elementwise `softplusVec` is smooth of arbitrary order `k` (including `C²`). -/
theorem contDiff_softplusVec : ContDiff ℝ k (softplusVec (D := D)) := by
  have hsp : ContDiff ℝ k Real.softplus := by
    rw [show Real.softplus = fun x ↦ Real.log (1 + Real.exp x) from funext Real.softplus_def,
      contDiff_iff_contDiffAt]
    exact fun x ↦ (Real.contDiffAt_log.mpr (by positivity)).comp x
      (contDiffAt_const.add Real.contDiff_exp.contDiffAt)
  exact contDiff_piLp' 2 fun d ↦ hsp.comp (contDiff_piLp_apply 2 (i := d))

private theorem contDiff_toEuclideanRectCLM_comp {m n : ℕ} {fM : E → Matrix (Fin m) (Fin n) ℝ}
    {fx : E → EuclideanSpace ℝ (Fin n)} (hM : ContDiff ℝ k fM) (hx : ContDiff ℝ k fx) :
    ContDiff ℝ k (fun z ↦ Matrix.toEuclideanRectCLM (fM z) (fx z)) := by
  refine contDiff_piLp' 2 fun i ↦ ?_
  have hEq : (fun z ↦ (Matrix.toEuclideanRectCLM (fM z) (fx z)) i) =
      fun z ↦ ∑ j : Fin n, fM z i j * (fx z) j := by
    ext z; change (fM z *ᵥ (fx z).ofLp) i = _; simp [Matrix.mulVec, dotProduct]
  rw [hEq]; exact ContDiff.sum fun j _ ↦ (contDiff_matrix.mp hM i j).mul
    ((contDiff_piLp_apply 2 (i := j)).comp hx)

theorem contDiff_ssmDelta_comp {fW : E → SSMWeights N D} {fx : E → EuclideanSpace ℝ (Fin D)}
    (hW : ContDiff ℝ k fW) (hx : ContDiff ℝ k fx) :
    ContDiff ℝ k (fun z ↦ ssmDelta (fW z) (fx z)) :=
  contDiff_softplusVec.comp <| contDiff_toEuclideanRectCLM_comp
    (contDiff_matrix.mpr fun d d' ↦ (contDiff_piLp_apply 2 (i := Sum.inl (d, d'))).comp hW) hx
theorem contDiff_uncurry_ssmDelta : ContDiff ℝ k (Function.uncurry (@ssmDelta N D)) :=
  contDiff_ssmDelta_comp contDiff_fst contDiff_snd
theorem contDiff_ssmDelta_left (x_t : EuclideanSpace ℝ (Fin D)) :
    ContDiff ℝ k (ssmDelta (N := N) · x_t) := contDiff_ssmDelta_comp contDiff_id contDiff_const
theorem contDiff_ssmDelta_right (W : SSMWeights N D) : ContDiff ℝ k (ssmDelta W) :=
  contDiff_ssmDelta_comp contDiff_const contDiff_id

theorem contDiff_ssmBarA_comp {fW : E → SSMWeights N D} {fx : E → EuclideanSpace ℝ (Fin D)}
    (hW : ContDiff ℝ k fW) (hx : ContDiff ℝ k fx) :
    ContDiff ℝ k (fun z ↦ ssmBarA (fW z) (fx z)) :=
  contDiff_matrix.mpr fun n d ↦ Real.contDiff_exp.comp <|
    ((contDiff_piLp_apply 2 (i := Sum.inr (Sum.inr (Sum.inr n)))).comp hW).mul
      ((contDiff_piLp_apply 2 (i := d)).comp (contDiff_ssmDelta_comp hW hx))
theorem contDiff_uncurry_ssmBarA : ContDiff ℝ k (Function.uncurry (@ssmBarA N D)) :=
  contDiff_ssmBarA_comp contDiff_fst contDiff_snd
theorem contDiff_ssmBarA_left (x_t : EuclideanSpace ℝ (Fin D)) :
    ContDiff ℝ k (ssmBarA (N := N) · x_t) := contDiff_ssmBarA_comp contDiff_id contDiff_const
theorem contDiff_ssmBarA_right (W : SSMWeights N D) : ContDiff ℝ k (ssmBarA W) :=
  contDiff_ssmBarA_comp contDiff_const contDiff_id

theorem contDiff_ssmVecB_comp {fW : E → SSMWeights N D} {fx : E → EuclideanSpace ℝ (Fin D)}
    (hW : ContDiff ℝ k fW) (hx : ContDiff ℝ k fx) :
    ContDiff ℝ k (fun z ↦ ssmVecB (fW z) (fx z)) :=
  contDiff_toEuclideanRectCLM_comp (contDiff_matrix.mpr fun n d ↦
    (contDiff_piLp_apply 2 (i := Sum.inr (Sum.inl (n, d)))).comp hW) hx
theorem contDiff_uncurry_ssmVecB : ContDiff ℝ k (Function.uncurry (@ssmVecB N D)) :=
  contDiff_ssmVecB_comp contDiff_fst contDiff_snd
theorem contDiff_ssmVecB_left (x_t : EuclideanSpace ℝ (Fin D)) :
    ContDiff ℝ k (ssmVecB (N := N) · x_t) := contDiff_ssmVecB_comp contDiff_id contDiff_const
theorem contDiff_ssmVecB_right (W : SSMWeights N D) : ContDiff ℝ k (ssmVecB W) :=
  contDiff_ssmVecB_comp contDiff_const contDiff_id

theorem contDiff_ssmBarB_comp {fW : E → SSMWeights N D} {fx : E → EuclideanSpace ℝ (Fin D)}
    (hW : ContDiff ℝ k fW) (hx : ContDiff ℝ k fx) :
    ContDiff ℝ k (fun z ↦ ssmBarB (fW z) (fx z)) :=
  contDiff_matrix.mpr fun n d ↦
    ((contDiff_piLp_apply 2 (i := n)).comp (contDiff_ssmVecB_comp hW hx)).mul
      ((contDiff_piLp_apply 2 (i := d)).comp (contDiff_ssmDelta_comp hW hx))
theorem contDiff_uncurry_ssmBarB : ContDiff ℝ k (Function.uncurry (@ssmBarB N D)) :=
  contDiff_ssmBarB_comp contDiff_fst contDiff_snd
theorem contDiff_ssmBarB_left (x_t : EuclideanSpace ℝ (Fin D)) :
    ContDiff ℝ k (ssmBarB (N := N) · x_t) := contDiff_ssmBarB_comp contDiff_id contDiff_const
theorem contDiff_ssmBarB_right (W : SSMWeights N D) : ContDiff ℝ k (ssmBarB W) :=
  contDiff_ssmBarB_comp contDiff_const contDiff_id

theorem contDiff_ssmVecC_comp {fW : E → SSMWeights N D} {fx : E → EuclideanSpace ℝ (Fin D)}
    (hW : ContDiff ℝ k fW) (hx : ContDiff ℝ k fx) :
    ContDiff ℝ k (fun z ↦ ssmVecC (fW z) (fx z)) :=
  contDiff_toEuclideanRectCLM_comp (contDiff_matrix.mpr fun n d ↦
    (contDiff_piLp_apply 2 (i := Sum.inr (Sum.inr (Sum.inl (n, d))))).comp hW) hx
theorem contDiff_uncurry_ssmVecC : ContDiff ℝ k (Function.uncurry (@ssmVecC N D)) :=
  contDiff_ssmVecC_comp contDiff_fst contDiff_snd
theorem contDiff_ssmVecC_left (x_t : EuclideanSpace ℝ (Fin D)) :
    ContDiff ℝ k (ssmVecC (N := N) · x_t) := contDiff_ssmVecC_comp contDiff_id contDiff_const
theorem contDiff_ssmVecC_right (W : SSMWeights N D) : ContDiff ℝ k (ssmVecC W) :=
  contDiff_ssmVecC_comp contDiff_const contDiff_id

theorem contDiff_ssmStatePrefix_comp {m : WithTop ℕ∞} {fW : E → SSMWeights N D}
    {fx : E → Fin S → EuclideanSpace ℝ (Fin D)} (hW : ContDiff ℝ m fW) (hx : ContDiff ℝ m fx)
    (j : ℕ) : ContDiff ℝ m (fun z ↦ ssmStatePrefix (fW z) (fx z) j) := by
  induction j with
  | zero => exact contDiff_const
  | succ j ih =>
    by_cases hj : j < S
    · refine contDiff_matrix.mpr fun n d ↦ ?_
      have hxj : ContDiff ℝ m (fun z ↦ fx z ⟨j, hj⟩) := contDiff_pi.mp hx ⟨j, hj⟩
      have hEq : (fun z ↦ ssmStatePrefix (fW z) (fx z) (j + 1) n d) = fun z ↦
          ssmBarA (fW z) (fx z ⟨j, hj⟩) n d * ssmStatePrefix (fW z) (fx z) j n d +
            ssmBarB (fW z) (fx z ⟨j, hj⟩) n d * (fx z ⟨j, hj⟩) d := by
        ext z; rw [ssmStatePrefix_succ_of_lt _ _ hj]; simp [Matrix.hadamard, Matrix.mul_diagonal]
      rw [hEq]; exact ((contDiff_matrix.mp (contDiff_ssmBarA_comp hW hxj) n d).mul
        (contDiff_matrix.mp ih n d)).add ((contDiff_matrix.mp (contDiff_ssmBarB_comp hW hxj)
          n d).mul ((contDiff_piLp_apply 2 (i := d)).comp hxj))
    · have hEq : (fun z ↦ ssmStatePrefix (fW z) (fx z) (j + 1)) =
          fun z ↦ ssmStatePrefix (fW z) (fx z) j := by
        funext z; exact ssmStatePrefix_succ_of_not_lt _ _ hj
      rwa [hEq]
theorem contDiff_uncurry_ssmStatePrefix {m : WithTop ℕ∞} (j : ℕ) :
    ContDiff ℝ m (Function.uncurry fun (W : SSMWeights N D) (x : Fin S → _) ↦
      ssmStatePrefix W x j) := contDiff_ssmStatePrefix_comp contDiff_fst contDiff_snd j
theorem contDiff_ssmStatePrefix_left {m : WithTop ℕ∞}
    (x : Fin S → EuclideanSpace ℝ (Fin D)) (j : ℕ) :
    ContDiff ℝ m (ssmStatePrefix (N := N) · x j) :=
  contDiff_ssmStatePrefix_comp contDiff_id contDiff_const j
theorem contDiff_ssmStatePrefix_right {m : WithTop ℕ∞} (W : SSMWeights N D) (j : ℕ) :
    ContDiff ℝ m (ssmStatePrefix W (S := S) · j) :=
  contDiff_ssmStatePrefix_comp contDiff_const contDiff_id j

theorem contDiff_ssmHiddenState_comp {m : WithTop ℕ∞} {fW : E → SSMWeights N D}
    {fx : E → Fin S → EuclideanSpace ℝ (Fin D)} (hW : ContDiff ℝ m fW) (hx : ContDiff ℝ m fx)
    (t : Fin S) : ContDiff ℝ m (fun z ↦ ssmHiddenState (fW z) (fx z) t) :=
  contDiff_ssmStatePrefix_comp hW hx (t.val + 1)
theorem contDiff_uncurry_ssmHiddenState {m : WithTop ℕ∞} (t : Fin S) :
    ContDiff ℝ m (Function.uncurry fun (W : SSMWeights N D) (x : Fin S → _) ↦
      ssmHiddenState W x t) := contDiff_ssmHiddenState_comp contDiff_fst contDiff_snd t
theorem contDiff_ssmHiddenState_left {m : WithTop ℕ∞}
    (x : Fin S → EuclideanSpace ℝ (Fin D)) (t : Fin S) :
    ContDiff ℝ m (ssmHiddenState (N := N) · x t) :=
  contDiff_ssmHiddenState_comp contDiff_id contDiff_const t
theorem contDiff_ssmHiddenState_right {m : WithTop ℕ∞} (W : SSMWeights N D) (t : Fin S) :
    ContDiff ℝ m (ssmHiddenState W · t) :=
  contDiff_ssmHiddenState_comp contDiff_const contDiff_id t

theorem contDiff_ssmOutput_comp {m : WithTop ℕ∞} {fW : E → SSMWeights N D}
    {fx : E → Fin S → EuclideanSpace ℝ (Fin D)} (hW : ContDiff ℝ m fW) (hx : ContDiff ℝ m fx)
    (t : Fin S) : ContDiff ℝ m (fun z ↦ ssmOutput (fW z) (fx z) t) := by
  refine contDiff_piLp' 2 fun d ↦ ?_
  have hEq : (fun z ↦ (ssmOutput (fW z) (fx z) t) d) = fun z ↦
      ∑ n : Fin N, ssmHiddenState (fW z) (fx z) t n d * (ssmVecC (fW z) (fx z t)) n := by
    ext z; exact ssmOutput_ofLp (fW z) (fx z) t d
  rw [hEq]; exact ContDiff.sum fun n _ ↦
    (contDiff_matrix.mp (contDiff_ssmHiddenState_comp hW hx t) n d).mul
      ((contDiff_piLp_apply 2 (i := n)).comp (contDiff_ssmVecC_comp hW (contDiff_pi.mp hx t)))
theorem contDiff_uncurry_ssmOutput {m : WithTop ℕ∞} (t : Fin S) :
    ContDiff ℝ m (Function.uncurry fun (W : SSMWeights N D) (x : Fin S → _) ↦ ssmOutput W x t) :=
  contDiff_ssmOutput_comp contDiff_fst contDiff_snd t
theorem contDiff_ssmOutput_left {m : WithTop ℕ∞}
    (x : Fin S → EuclideanSpace ℝ (Fin D)) (t : Fin S) : ContDiff ℝ m (ssmOutput (N := N) · x t) :=
  contDiff_ssmOutput_comp contDiff_id contDiff_const t
theorem contDiff_ssmOutput_right {m : WithTop ℕ∞} (W : SSMWeights N D) (t : Fin S) :
    ContDiff ℝ m (ssmOutput W · t) := contDiff_ssmOutput_comp contDiff_const contDiff_id t

/-- Twice continuous differentiability (`C²`) of `ssmSeqLoss` whenever each token loss is `C²`. -/
theorem contDiff_ssmSeqLoss {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ}
    {ξ : SeqPair D} (hell : ∀ t : Fin ξ.len, ContDiff ℝ 2 (fun y ↦ ell t.val y (ξ.targets t))) :
    ContDiff ℝ 2 (fun V : SSMWeights N D ↦ ssmSeqLoss ell V ξ) :=
  contDiff_const.mul <| ContDiff.sum fun t _ ↦ (hell t).comp (contDiff_ssmOutput_left ξ.inputs t)
end Smoothness

/-! ### Forward and Fréchet Derivative Bounds for Single-Layer Selective SSMs -/

/-- Euclidean norm bound `‖Δ_t‖_2 ≤ K_Δ(W)` for bounded input tokens `‖x_t‖_2 ≤ L_x`. -/
theorem norm_ssmDelta_le {N D : ℕ} (W : SSMWeights N D) {x_t : EuclideanSpace ℝ (Fin D)}
    {L_x : ℝ} (hx : ‖x_t‖ ≤ L_x) : ‖ssmDelta W x_t‖ ≤ ssmKDelta W L_x := by
  set v := Matrix.toEuclideanRectCLM (wDelta W) x_t
  let u : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 fun d ↦ |v.ofLp d|
  let c : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 fun _ ↦ Real.log 2
  have hu : ‖u‖ = ‖v‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (by simp [EuclideanSpace.norm_sq_eq, u])
  have hc : ‖c‖ = Real.sqrt D * Real.log 2 := by
    have hlog : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le; rw [EuclideanSpace.norm_eq]
    simp only [c, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Real.norm_of_nonneg hlog, Real.sqrt_mul (Nat.cast_nonneg D), Real.sqrt_sq hlog]
  have hdom : ‖ssmDelta W x_t‖ ≤ ‖u + c‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_le_sum fun d _ ↦ ?_; set a := v.ofLp d
    have hpos := Real.softplus_nonneg a
    have hle : Real.softplus a ≤ |a| + Real.log 2 := by
      rw [Real.softplus_def]
      refine (Real.log_le_log (by positivity) (show 1 + Real.exp a ≤ 2 * Real.exp |a| by
        linarith [Real.one_le_exp (abs_nonneg a), Real.exp_le_exp.mpr (le_abs_self a)])).trans_eq ?_
      rw [Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]; ring
    change ‖Real.softplus a‖ ^ 2 ≤ ‖|a| + Real.log 2‖ ^ 2
    rw [Real.norm_of_nonneg hpos, Real.norm_of_nonneg (hpos.trans hle)]
    exact pow_le_pow_left₀ hpos hle 2
  have hv : ‖v‖ ≤ Matrix.l2OpNorm (wDelta W) * L_x :=
    ((Matrix.toEuclideanRectCLM (wDelta W)).le_opNorm x_t).trans
      (mul_le_mul_of_nonneg_left hx (Matrix.l2OpNorm_nonneg _))
  dsimp [ssmKDelta]; linarith [hdom.trans (norm_add_le u c)]

private theorem frobeniusNorm_hadamard_le_of_bound {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) {C : ℝ} (hC : 0 ≤ C) (hA : ∀ i j, |A i j| ≤ C) :
    frobeniusNorm (Matrix.hadamard A B) ≤ C * frobeniusNorm B := by
  rw [frobeniusNorm_def, ← Real.sqrt_sq (mul_nonneg hC (frobeniusNorm_nonneg B))]
  apply Real.sqrt_le_sqrt; rw [mul_pow, frobeniusNorm_sq B, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_; rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
  have hsq : (A i j) ^ 2 ≤ C ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hA i j) 2
  simpa [Matrix.hadamard, mul_pow] using mul_le_mul_of_nonneg_right hsq (sq_nonneg (B i j))

/-- Hadamard-Frobenius bound `‖A ⊙ B‖_F ≤ ‖A‖_max ‖B‖_F` using the entrywise supremum norm `‖A‖`. -/
theorem frobeniusNorm_hadamard_le_norm_mul {m n : Type*} [Fintype m] [Fintype n]
    (A B : Matrix m n ℝ) : frobeniusNorm (Matrix.hadamard A B) ≤ ‖A‖ * frobeniusNorm B :=
  frobeniusNorm_hadamard_le_of_bound A B (norm_nonneg A) fun i j ↦ by
    simpa only [Real.norm_eq_abs] using (Matrix.norm_apply_le_norm A : ‖A i j‖ ≤ ‖A‖)
theorem frobeniusNorm_hadamard_le {m n : Type*} [Fintype m] [Fintype n] (A B : Matrix m n ℝ) :
    frobeniusNorm (Matrix.hadamard A B) ≤ frobeniusNorm A * frobeniusNorm B :=
  frobeniusNorm_hadamard_le_of_bound A B (frobeniusNorm_nonneg A) (abs_entry_le_frobeniusNorm A)

private theorem frobeniusNorm_outer_eq {N D : ℕ}
    (u : EuclideanSpace ℝ (Fin N)) (v : EuclideanSpace ℝ (Fin D)) :
    frobeniusNorm (Matrix.of fun n d ↦ u.ofLp n * v.ofLp d) = ‖u‖ * ‖v‖ := by
  refine (sq_eq_sq₀ (frobeniusNorm_nonneg _) (by positivity)).mp ?_
  rw [frobeniusNorm_sq, mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun d _ ↦ by simp [Real.norm_eq_abs, sq_abs, mul_pow]

private theorem frobeniusNorm_outer_mul_diag_le {N D : ℕ}
    (u : EuclideanSpace ℝ (Fin N)) (v x : EuclideanSpace ℝ (Fin D)) :
    frobeniusNorm (Matrix.of (fun n d ↦ u.ofLp n * v.ofLp d) *
      Matrix.diagonal (fun d ↦ x.ofLp d)) ≤ ‖u‖ * ‖v‖ * ‖x‖ := by
  have hEq : Matrix.of (fun n d ↦ u.ofLp n * v.ofLp d) * Matrix.diagonal (fun d ↦ x.ofLp d) =
      Matrix.hadamard (Matrix.of fun _ d ↦ x.ofLp d)
        (Matrix.of fun n d ↦ u.ofLp n * v.ofLp d) := by
    ext n d; simp [Matrix.mul_diagonal, Matrix.hadamard, mul_comm]
  rw [hEq]; refine (frobeniusNorm_hadamard_le_of_bound _ _ (norm_nonneg x) fun _ d ↦ ?_).trans_eq ?_
  · simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x d
  · rw [frobeniusNorm_outer_eq]; ring

private theorem frobeniusNorm_eq_zero_of_zero_dim {N D : ℕ} (h0 : N = 0 ∨ D = 0)
    (M : Matrix (Fin N) (Fin D) ℝ) : frobeniusNorm M = 0 := by
  rcases h0 with rfl | rfl <;> simp [frobeniusNorm_def]
private theorem one_le_sqrt_nat {n : ℕ} (hn : n ≠ 0) : (1 : ℝ) ≤ Real.sqrt n := by
  rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn))

private theorem prefix_geom_bound (S : ℕ) (a : ℕ → ℝ) (ρ M : ℝ) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hM : 0 ≤ M) (ha0 : a 0 ≤ 0) (ha_ge : ∀ k, ¬k < S → a (k + 1) ≤ a k)
    (ha_lt : ∀ k, k < S → a (k + 1) ≤ ρ * a k + M) (k : ℕ) : a k ≤ M / (1 - ρ) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  induction k with
  | zero => exact ha0.trans (div_nonneg hM h1ρ.le)
  | succ k ih =>
    by_cases hk : k < S
    · exact ((ha_lt k hk).trans (add_le_add (mul_le_mul_of_nonneg_left ih hρ0)
        le_rfl)).trans_eq (by field_simp [h1ρ.ne']; ring)
    · exact (ha_ge k hk).trans ih

theorem frobeniusNorm_ssmStatePrefix_le {N D : ℕ} {γ δ L_x : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    {Z : Set (SeqPair D)} {W : SSMWeights N D} (hStab : W ∈ ssmStabilitySet N D γ δ Z)
    (hIn : SeqTokenNormLe Z L_x) {ξ : SeqPair D} (hξ : ξ ∈ Z) (k : ℕ) :
    frobeniusNorm (ssmStatePrefix W ξ.inputs k) ≤
      ssmKB W L_x * ssmKDelta W L_x * Real.sqrt (N * D) / (1 - Real.exp (-γ * δ)) := by
  have hρ0 : 0 ≤ Real.exp (-γ * δ) := (Real.exp_pos _).le
  have hρ1 : Real.exp (-γ * δ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hKD := ssmKDelta_nonneg W hIn.1.le; have hKB := ssmKB_nonneg W L_x
  by_cases hND : N = 0 ∨ D = 0
  · rw [frobeniusNorm_eq_zero_of_zero_dim hND]
    exact div_nonneg (by positivity) (sub_pos.mpr hρ1).le
  push Not at hND
  have hND1 : (1 : ℝ) ≤ Real.sqrt ((N : ℝ) * (D : ℝ)) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg N)]; nlinarith [one_le_sqrt_nat hND.1, one_le_sqrt_nat hND.2]
  refine prefix_geom_bound ξ.len (fun j ↦ frobeniusNorm (ssmStatePrefix W ξ.inputs j))
    (Real.exp (-γ * δ)) (ssmKB W L_x * ssmKDelta W L_x * Real.sqrt (N * D)) hρ0 hρ1 (by positivity)
    (by simp only [ssmStatePrefix_zero, frobeniusNorm_zero, le_refl])
    (fun j hj ↦ by rw [ssmStatePrefix_succ_of_not_lt _ _ hj]) (fun j hj ↦ ?_) k
  rw [ssmStatePrefix_succ_of_lt _ _ hj]
  set xj := ξ.inputs ⟨j, hj⟩; have hxj : ‖xj‖ ≤ L_x := (hIn.2 ξ hξ).2 ⟨j, hj⟩
  have hwB0 := Matrix.l2OpNorm_nonneg (wB W); have hLx0 := hIn.1.le
  have hB_vec : ‖ssmVecB W xj‖ ≤ Matrix.l2OpNorm (wB W) * L_x :=
    ((Matrix.toEuclideanRectCLM (wB W)).le_opNorm xj).trans (mul_le_mul_of_nonneg_left hxj hwB0)
  have hb : frobeniusNorm (ssmBarB W xj * Matrix.diagonal (fun d ↦ xj.ofLp d)) ≤
      ssmKB W L_x * ssmKDelta W L_x * Real.sqrt (N * D) := by
    have hraw := (frobeniusNorm_outer_mul_diag_le (ssmVecB W xj) (ssmDelta W xj) xj).trans
      (mul_le_mul (mul_le_mul hB_vec (norm_ssmDelta_le W hxj) (norm_nonneg _) (by positivity))
        hxj (norm_nonneg _) (by positivity))
    change frobeniusNorm (Matrix.of (fun n d ↦ (ssmVecB W xj).ofLp n *
      (ssmDelta W xj).ofLp d) * Matrix.diagonal (fun d ↦ xj.ofLp d)) ≤ _
    exact (hraw.trans_eq (by dsimp [ssmKB]; ring)).trans
      (le_mul_of_one_le_right (mul_nonneg hKB hKD) hND1)
  exact (frobeniusNorm_add_le _ _).trans <| add_le_add
    ((frobeniusNorm_hadamard_le_norm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (norm_ssmBarA_le_rho hγ hδ hStab hξ ⟨j, hj⟩)
        (frobeniusNorm_nonneg _))) hb

/-- Hidden-state Frobenius bound `‖h_t‖_F ≤ K_B K_Δ √(N D) / (1 - ρ)`. -/
theorem frobeniusNorm_ssmHiddenState_le {N D : ℕ} {γ δ L_x : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    {Z : Set (SeqPair D)} {W : SSMWeights N D} (hStab : W ∈ ssmStabilitySet N D γ δ Z)
    (hIn : SeqTokenNormLe Z L_x) {ξ : SeqPair D} (hξ : ξ ∈ Z) (t : Fin ξ.len) :
    frobeniusNorm (ssmHiddenState W ξ.inputs t) ≤
      ssmKB W L_x * ssmKDelta W L_x * Real.sqrt (N * D) / (1 - Real.exp (-γ * δ)) :=
  frobeniusNorm_ssmStatePrefix_le hγ hδ hStab hIn hξ (t.val + 1)

private def derivAtCoord {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W U : E) (f : E → ℝ) (df : ℝ) : Prop := DifferentiableAt ℝ f W ∧ fderiv ℝ f W U = df

private theorem derivAtCoord_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W U : E) (c : ℝ) : derivAtCoord W U (fun _ ↦ c) 0 := ⟨differentiableAt_const c, by simp⟩
private theorem derivAtCoord_coord {N D : ℕ} (W U : SSMWeights N D) (idx : SSMBlockIdx N D) :
    derivAtCoord W U (fun V ↦ V.ofLp idx) (U.ofLp idx) := by
  have hd : DifferentiableAt ℝ (fun V : SSMWeights N D ↦ V) W := differentiableAt_id
  exact ⟨differentiableAt_piLp 2 |>.mp hd idx, by simpa using hd.fderiv_piLp_apply idx U⟩
private theorem derivAtCoord_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W U : E} {f g : E → ℝ} {df dg : ℝ} (hf : derivAtCoord W U f df)
    (hg : derivAtCoord W U g dg) : derivAtCoord W U (fun V ↦ f V + g V) (df + dg) :=
  ⟨hf.1.add hg.1, by rw [fderiv_fun_add hf.1 hg.1, add_apply, hf.2, hg.2]⟩
private theorem derivAtCoord_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W U : E} {f g : E → ℝ} {df dg : ℝ} (hf : derivAtCoord W U f df)
    (hg : derivAtCoord W U g dg) :
    derivAtCoord W U (fun V ↦ f V * g V) (df * g W + f W * dg) :=
  ⟨hf.1.mul hg.1, by
    rw [fderiv_fun_mul hf.1 hg.1]; simp only [add_apply, smul_apply, smul_eq_mul, hf.2, hg.2]; ring⟩
private theorem derivAtCoord_sum {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W U : E} (s : Finset ι) {f : ι → E → ℝ} {df : ι → ℝ}
    (hf : ∀ i ∈ s, derivAtCoord W U (f i) (df i)) :
    derivAtCoord W U (fun V ↦ ∑ i ∈ s, f i V) (∑ i ∈ s, df i) :=
  ⟨DifferentiableAt.fun_sum fun i hi ↦ (hf i hi).1, by
    rw [fderiv_fun_sum fun i hi ↦ (hf i hi).1, sum_apply]
    exact Finset.sum_congr rfl fun i hi ↦ (hf i hi).2⟩
private theorem derivAtCoord_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W U : E} {ϕ : ℝ → ℝ} {dϕ df : ℝ} {f : E → ℝ} (hϕ : HasDerivAt ϕ dϕ (f W))
    (hf : derivAtCoord W U f df) : derivAtCoord W U (fun V ↦ ϕ (f V)) (dϕ * df) :=
  ⟨hϕ.differentiableAt.comp W hf.1, by
    change fderiv ℝ (ϕ ∘ f) W U = _
    rw [(hϕ.comp_hasFDerivAt W hf.1.hasFDerivAt).fderiv, smul_apply, smul_eq_mul, hf.2]⟩
private theorem derivAtCoord_of_piLp {N D m : ℕ} (W U : SSMWeights N D)
    {f : SSMWeights N D → EuclideanSpace ℝ (Fin m)} (hf : ContDiff ℝ 2 f) (i : Fin m) :
    derivAtCoord W U (fun V ↦ (f V).ofLp i) ((fderiv ℝ f W U).ofLp i) := by
  have hd := hf.differentiable (by decide) W
  exact ⟨differentiableAt_piLp 2 |>.mp hd i, hd.fderiv_piLp_apply i U⟩
private theorem derivAtCoord_of_mat {N D m n : ℕ} (W U : SSMWeights N D)
    {f : SSMWeights N D → Matrix (Fin m) (Fin n) ℝ} (hf : ContDiff ℝ 2 f) (i : Fin m)
    (j : Fin n) : derivAtCoord W U (fun V ↦ f V i j) (fderiv ℝ f W U i j) := by
  have hd := hf.differentiable (by decide) W
  exact ⟨differentiableAt_matrix.mp hd i j, (fderiv_matrix_apply hd i j).symm⟩
private theorem derivAtCoord_rectCLM {N D m n : ℕ}
    (proj : SSMWeights N D → Matrix (Fin m) (Fin n) ℝ)
    (idx : Fin m → Fin n → SSMBlockIdx N D) (hidx : ∀ V i j, proj V i j = V.ofLp (idx i j))
    (W U : SSMWeights N D) (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    derivAtCoord W U (fun V ↦ (Matrix.toEuclideanRectCLM (proj V) x).ofLp i)
      ((Matrix.toEuclideanRectCLM (proj U) x).ofLp i) := by
  have hEq : ∀ V, (Matrix.toEuclideanRectCLM (proj V) x).ofLp i =
      ∑ j : Fin n, V.ofLp (idx i j) * x.ofLp j := fun V ↦ by
    change (proj V *ᵥ x.ofLp) i = _; simp [Matrix.mulVec, dotProduct, hidx V i]
  have h := derivAtCoord_sum Finset.univ fun j _ ↦
    derivAtCoord_mul (derivAtCoord_coord W U (idx i j)) (derivAtCoord_const W U (x.ofLp j))
  simp_rw [hEq]
  exact ⟨h.1, h.2.trans (by simp)⟩

theorem norm_fderiv_ssmDelta_le {N D : ℕ} (W U : SSMWeights N D) (x_t : EuclideanSpace ℝ (Fin D)) :
    ‖fderiv ℝ (fun V ↦ ssmDelta V x_t) W U‖ ≤ ‖x_t‖ * ‖U‖ := by
  set u := Matrix.toEuclideanRectCLM (wDelta U) x_t
  have hle : ‖fderiv ℝ (fun V ↦ ssmDelta V x_t) W U‖ ≤ ‖u‖ :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg u)).mp <| by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_le_sum fun d _ ↦ ?_
      have hd := ((contDiff_ssmDelta_left (k := 2) x_t).differentiable (by decide) W)
      have hcoord := (derivAtCoord_comp (Real.hasDerivAt_softplus _)
        (derivAtCoord_rectCLM wDelta (fun i j ↦ Sum.inl (i, j)) (fun _ _ _ ↦ rfl) W U x_t d)).2
      change ‖(fderiv ℝ (fun V ↦ ssmDelta V x_t) W U).ofLp d‖ ^ 2 ≤ ‖u.ofLp d‖ ^ 2
      rw [← hd.fderiv_piLp_apply d U]
      change ‖fderiv ℝ (fun V ↦ Real.softplus ((Matrix.toEuclideanRectCLM (wDelta V) x_t).ofLp d))
        W U‖ ^ 2 ≤ _
      rw [hcoord, norm_mul]; set z := (Matrix.toEuclideanRectCLM (wDelta W) x_t).ofLp d
      have hσ0 : 0 ≤ Real.exp z / (1 + Real.exp z) := by positivity
      have hσ1 : Real.exp z / (1 + Real.exp z) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
      rw [Real.norm_of_nonneg hσ0]
      exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_left (norm_nonneg _) hσ1) 2
  exact (hle.trans ((Matrix.toEuclideanRectCLM (wDelta U)).le_opNorm x_t)).trans <|
    (mul_le_mul_of_nonneg_right (l2OpNorm_wDelta_le U) (norm_nonneg _)).trans_eq (mul_comm _ _)

theorem frobeniusNorm_fderiv_ssmBarA_le {N D : ℕ} {γ δ L_x : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    {Z : Set (SeqPair D)} {W : SSMWeights N D} (hStab : W ∈ ssmStabilitySet N D γ δ Z)
    (hIn : SeqTokenNormLe Z L_x) {ξ : SeqPair D} (hξ : ξ ∈ Z) (t : Fin ξ.len) (U : SSMWeights N D) :
    frobeniusNorm (fderiv ℝ (fun V ↦ ssmBarA V (ξ.inputs t)) W U) ≤
      Real.exp (-γ * δ) * (ssmKDelta W L_x + ‖vecA W‖ * L_x) * ‖U‖ := by
  set x_t := ξ.inputs t; have hxt : ‖x_t‖ ≤ L_x := (hIn.2 ξ hξ).2 t
  let Z1 := Matrix.of fun n d ↦ (vecA U).ofLp n * (ssmDelta W x_t).ofLp d
  let Z2 := Matrix.of fun n d ↦ (vecA W).ofLp n * (fderiv ℝ (fun V ↦ ssmDelta V x_t) W U).ofLp d
  have hEq : fderiv ℝ (fun V ↦ ssmBarA V x_t) W U = Matrix.hadamard (ssmBarA W x_t) (Z1 + Z2) := by
    ext n d
    rw [fderiv_matrix_apply ((contDiff_ssmBarA_left (k := 2) x_t).differentiable (by decide) W)]
    have hc := (derivAtCoord_comp (Real.hasDerivAt_exp _) (derivAtCoord_mul
      (derivAtCoord_coord W U (Sum.inr (Sum.inr (Sum.inr n))))
      (derivAtCoord_of_piLp W U (contDiff_ssmDelta_left x_t) d))).2
    change fderiv ℝ (fun V ↦ Real.exp (V.ofLp (Sum.inr (Sum.inr (Sum.inr n))) *
      (ssmDelta V x_t).ofLp d)) W U = _
    rw [hc]; simp [Matrix.hadamard, Z1, Z2, ssmBarA_apply, vecA_ofLp, mul_add]
  have hZ1 : frobeniusNorm Z1 ≤ ssmKDelta W L_x * ‖U‖ := by
    rw [frobeniusNorm_outer_eq, mul_comm]
    exact mul_le_mul (norm_ssmDelta_le W hxt) (norm_vecA_le U) (norm_nonneg _)
      (ssmKDelta_nonneg W hIn.1.le)
  have hZ2 : frobeniusNorm Z2 ≤ ‖vecA W‖ * L_x * ‖U‖ := by
    rw [frobeniusNorm_outer_eq, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((norm_fderiv_ssmDelta_le W U x_t).trans (mul_le_mul_of_nonneg_right hxt (norm_nonneg U)))
      (norm_nonneg _)
  rw [hEq]
  exact ((frobeniusNorm_hadamard_le_norm_mul _ _).trans <|
    mul_le_mul (norm_ssmBarA_le_rho hγ hδ hStab hξ t)
      ((frobeniusNorm_add_le Z1 Z2).trans (add_le_add hZ1 hZ2))
      (frobeniusNorm_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)

private theorem fderiv_ssmStatePrefix_succ_of_lt {N D S : ℕ} (W U : SSMWeights N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) {k : ℕ} (hk : k < S) :
    fderiv ℝ (fun V ↦ ssmStatePrefix V x (k + 1)) W U =
      Matrix.hadamard (fderiv ℝ (fun V ↦ ssmBarA V (x ⟨k, hk⟩)) W U) (ssmStatePrefix W x k) +
        Matrix.hadamard (ssmBarA W (x ⟨k, hk⟩)) (fderiv ℝ (fun V ↦ ssmStatePrefix V x k) W U) +
        fderiv ℝ (fun V ↦ ssmBarB V (x ⟨k, hk⟩)) W U *
          Matrix.diagonal (fun d ↦ (x ⟨k, hk⟩).ofLp d) := by
  set xk := x ⟨k, hk⟩
  ext n d; rw [fderiv_matrix_apply
    ((contDiff_ssmStatePrefix_left (m := 2) x (k + 1)).differentiable (by decide) W)]
  have hEq : ∀ V, ssmStatePrefix V x (k + 1) n d =
      ssmBarA V xk n d * ssmStatePrefix V x k n d + ssmBarB V xk n d * xk.ofLp d := fun V ↦ by
    rw [ssmStatePrefix_succ_of_lt _ _ hk]; simp [Matrix.hadamard, Matrix.mul_diagonal, xk]
  simp_rw [hEq]
  rw [(derivAtCoord_add (derivAtCoord_mul (derivAtCoord_of_mat W U (contDiff_ssmBarA_left xk) n d)
    (derivAtCoord_of_mat W U (contDiff_ssmStatePrefix_left x k) n d))
    (derivAtCoord_mul (derivAtCoord_of_mat W U (contDiff_ssmBarB_left xk) n d)
      (derivAtCoord_const W U _))).2]
  simp [Matrix.hadamard, Matrix.mul_diagonal]

theorem frobeniusNorm_fderiv_ssmStatePrefix_le {N D : ℕ} {γ δ L_x : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    {Z : Set (SeqPair D)} {W : SSMWeights N D} (hStab : W ∈ ssmStabilitySet N D γ δ Z)
    (hIn : SeqTokenNormLe Z L_x) {ξ : SeqPair D} (hξ : ξ ∈ Z) (k : ℕ) (U : SSMWeights N D) :
    frobeniusNorm (fderiv ℝ (fun V ↦ ssmStatePrefix V ξ.inputs k) W U) ≤
      (ssmKW W L_x (Real.exp (-γ * δ)) / (1 - Real.exp (-γ * δ))) * ‖U‖ := by
  have hρ0 : 0 ≤ Real.exp (-γ * δ) := (Real.exp_pos _).le
  have hρ1 : Real.exp (-γ * δ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1ρ : 0 < 1 - Real.exp (-γ * δ) := sub_pos.mpr hρ1; have hLx : 0 ≤ L_x := hIn.1.le
  have hKW : 0 ≤ ssmKW W L_x (Real.exp (-γ * δ)) := ssmKW_nonneg W hLx hρ0 hρ1
  by_cases hND : N = 0 ∨ D = 0
  · rw [frobeniusNorm_eq_zero_of_zero_dim hND]; positivity
  push Not at hND; have hN1 := one_le_sqrt_nat hND.1; have hD1 := one_le_sqrt_nat hND.2
  have hND_one : (1 : ℝ) ≤ (N : ℝ) * D := one_le_mul_of_one_le_of_one_le
    (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hND.1))
    (Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hND.2))
  have hND_le : Real.sqrt ((N : ℝ) * D) ≤ (N : ℝ) * D :=
    Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩
  rw [mul_comm (_ / _), ← mul_div_assoc]
  refine prefix_geom_bound ξ.len
    (fun j ↦ frobeniusNorm (fderiv ℝ (fun V ↦ ssmStatePrefix V ξ.inputs j) W U))
    (Real.exp (-γ * δ)) (‖U‖ * ssmKW W L_x (Real.exp (-γ * δ))) hρ0 hρ1
    (mul_nonneg (norm_nonneg U) hKW)
    (by simp only [ssmStatePrefix_zero, fderiv_fun_const, Pi.zero_apply, zero_apply,
      frobeniusNorm_zero, le_refl]) (fun j hj ↦ ?_) (fun j hj ↦ ?_) k
  · have hEq : (fun V : SSMWeights N D ↦ ssmStatePrefix V ξ.inputs (j + 1)) =
        fun V ↦ ssmStatePrefix V ξ.inputs j := by
      funext V; exact ssmStatePrefix_succ_of_not_lt _ _ hj
    rw [hEq]
  · rw [fderiv_ssmStatePrefix_succ_of_lt W U ξ.inputs hj]
    set xj := ξ.inputs ⟨j, hj⟩; have hxj : ‖xj‖ ≤ L_x := (hIn.2 ξ hξ).2 ⟨j, hj⟩
    have hKD := ssmKDelta_nonneg W hLx; have hKB := ssmKB_nonneg W L_x
    set P2 := ssmKDelta W L_x + Real.sqrt D * ‖vecA W‖ * L_x
    have hP2_sub : ssmKDelta W L_x + ‖vecA W‖ * L_x ≤ P2 := by
      have hsub0 := mul_le_mul_of_nonneg_right hD1 (by positivity : 0 ≤ ‖vecA W‖ * L_x)
      dsimp [P2]; linarith
    have hDA' := (frobeniusNorm_fderiv_ssmBarA_le hγ hδ hStab hIn hξ ⟨j, hj⟩ U).trans <|
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hP2_sub hρ0) (norm_nonneg U)
    have hHj' := (frobeniusNorm_ssmStatePrefix_le hγ hδ hStab hIn hξ j).trans <|
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hND_le (by positivity)) h1ρ.le
    have hTerm1 := ((frobeniusNorm_hadamard_le _ _).trans
      (mul_le_mul hDA' hHj' (frobeniusNorm_nonneg _) (by dsimp [P2]; positivity))).trans_eq
      (show Real.exp (-γ * δ) * P2 * ‖U‖ *
          (ssmKB W L_x * ssmKDelta W L_x * ((N : ℝ) * D) / (1 - Real.exp (-γ * δ))) =
        ‖U‖ * ((N : ℝ) * D * ssmKB W L_x * ssmKDelta W L_x * P2 *
          (Real.exp (-γ * δ) / (1 - Real.exp (-γ * δ)))) by ring)
    have hTerm2 := (frobeniusNorm_hadamard_le_norm_mul (ssmBarA W xj)
      (fderiv ℝ (fun V ↦ ssmStatePrefix V ξ.inputs j) W U)).trans <|
      mul_le_mul_of_nonneg_right (norm_ssmBarA_le_rho hγ hδ hStab hξ ⟨j, hj⟩)
        (frobeniusNorm_nonneg _)
    let B1 := Matrix.of fun n d ↦ (ssmVecB U xj).ofLp n * (ssmDelta W xj).ofLp d
    let B2 := Matrix.of
      fun n d ↦ (ssmVecB W xj).ofLp n * (fderiv ℝ (fun V ↦ ssmDelta V xj) W U).ofLp d
    have hBeq : fderiv ℝ (fun V ↦ ssmBarB V xj) W U * Matrix.diagonal (fun d ↦ xj.ofLp d) =
        B1 * Matrix.diagonal (fun d ↦ xj.ofLp d) + B2 * Matrix.diagonal (fun d ↦ xj.ofLp d) := by
      rw [← Matrix.add_mul]; congr 1; ext n d
      rw [fderiv_matrix_apply ((contDiff_ssmBarB_left (k := 2) xj).differentiable (by decide) W)]
      change fderiv ℝ (fun V ↦ (Matrix.toEuclideanRectCLM (wB V) xj).ofLp n *
        (ssmDelta V xj).ofLp d) W U = B1 n d + B2 n d
      rw [(derivAtCoord_mul (derivAtCoord_rectCLM wB (fun i j' ↦ Sum.inr (Sum.inl (i, j')))
        (fun _ _ _ ↦ rfl) W U xj n) (derivAtCoord_of_piLp W U (contDiff_ssmDelta_left xj) d)).2]
      dsimp only [B1, B2]; simp only [Matrix.of_apply, ssmVecB_def]
    have hwB0 := Matrix.l2OpNorm_nonneg (wB W)
    have hBU : ‖ssmVecB U xj‖ ≤ ‖U‖ * L_x :=
      ((Matrix.toEuclideanRectCLM (wB U)).le_opNorm xj).trans
        (mul_le_mul (l2OpNorm_wB_le U) hxj (norm_nonneg _) (norm_nonneg U))
    have hBW : ‖ssmVecB W xj‖ ≤ Matrix.l2OpNorm (wB W) * L_x :=
      ((Matrix.toEuclideanRectCLM (wB W)).le_opNorm xj).trans (mul_le_mul_of_nonneg_left hxj hwB0)
    have hB1 : frobeniusNorm (B1 * Matrix.diagonal (fun d ↦ xj.ofLp d)) ≤
        ‖U‖ * (L_x ^ 2 * Real.sqrt N * ssmKDelta W L_x) := by
      have hr := (frobeniusNorm_outer_mul_diag_le (ssmVecB U xj) (ssmDelta W xj) xj).trans
        (mul_le_mul (mul_le_mul hBU (norm_ssmDelta_le W hxj) (norm_nonneg _) (by positivity))
          hxj (norm_nonneg _) (by positivity))
      have h1 := mul_le_mul_of_nonneg_right hN1
        (by positivity : 0 ≤ ‖U‖ * L_x * ssmKDelta W L_x * L_x)
      linarith
    have hB2 : frobeniusNorm (B2 * Matrix.diagonal (fun d ↦ xj.ofLp d)) ≤
        ‖U‖ * (L_x * Real.sqrt D * ssmKB W L_x) := by
      have hDD := (norm_fderiv_ssmDelta_le W U xj).trans
        (mul_le_mul_of_nonneg_right hxj (norm_nonneg U))
      have hr := (frobeniusNorm_outer_mul_diag_le (ssmVecB W xj)
        (fderiv ℝ (fun V ↦ ssmDelta V xj) W U) xj).trans
        (mul_le_mul (mul_le_mul hBW hDD (norm_nonneg _) (by positivity))
          hxj (norm_nonneg _) (by positivity))
      have h1 := mul_le_mul_of_nonneg_right hD1
        (by positivity : 0 ≤ Matrix.l2OpNorm (wB W) * L_x * (L_x * ‖U‖) * L_x)
      have h2 : Real.sqrt D * (Matrix.l2OpNorm (wB W) * L_x * (L_x * ‖U‖) * L_x) =
          ‖U‖ * (L_x * Real.sqrt D * ssmKB W L_x) := by dsimp [ssmKB]; ring
      linarith
    have hTerm3 : frobeniusNorm (fderiv ℝ (fun V ↦ ssmBarB V xj) W U *
        Matrix.diagonal (fun d ↦ xj.ofLp d)) ≤
        ‖U‖ * (L_x ^ 2 * Real.sqrt N * ssmKDelta W L_x + L_x * Real.sqrt D * ssmKB W L_x) := by
      rw [hBeq]; exact (frobeniusNorm_add_le _ _).trans ((add_le_add hB1 hB2).trans_eq (by ring))
    exact (((frobeniusNorm_add_le _ _).trans (add_le_add (frobeniusNorm_add_le _ _) le_rfl)).trans
      (add_le_add (add_le_add hTerm1 hTerm2) hTerm3)).trans_eq (by dsimp [ssmKW, P2]; ring)

/-- Hidden-state parameter Fréchet-derivative Frobenius bound
`‖D h_t(W)[U]‖_F ≤ (K_W(W) / (1 - ρ)) ‖U‖_F`. -/
theorem frobeniusNorm_fderiv_ssmHiddenState_le {N D : ℕ} {γ δ L_x : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    {Z : Set (SeqPair D)} {W : SSMWeights N D} (hStab : W ∈ ssmStabilitySet N D γ δ Z)
    (hIn : SeqTokenNormLe Z L_x) {ξ : SeqPair D} (hξ : ξ ∈ Z) (t : Fin ξ.len) (U : SSMWeights N D) :
    frobeniusNorm (fderiv ℝ (fun V ↦ ssmHiddenState V ξ.inputs t) W U) ≤
      (ssmKW W L_x (Real.exp (-γ * δ)) / (1 - Real.exp (-γ * δ))) * ‖U‖ :=
  frobeniusNorm_fderiv_ssmStatePrefix_le hγ hδ hStab hIn hξ (t.val + 1) U

theorem fderiv_ssmOutput_eq {N D S : ℕ} (W U : SSMWeights N D)
    (x : Fin S → EuclideanSpace ℝ (Fin D)) (t : Fin S) :
    fderiv ℝ (fun V ↦ ssmOutput V x t) W U =
      Matrix.toEuclideanRectCLM (fderiv ℝ (fun V ↦ ssmHiddenState V x t) W U)ᵀ (ssmVecC W (x t)) +
        Matrix.toEuclideanRectCLM (ssmHiddenState W x t)ᵀ (ssmVecC U (x t)) := by
  ext d
  rw [← ((contDiff_ssmOutput_left (m := 2) x t).differentiable (by decide) W).fderiv_piLp_apply d U]
  have hEq : ∀ V, (ssmOutput V x t).ofLp d =
      ∑ n : Fin N, ssmHiddenState V x t n d * (Matrix.toEuclideanRectCLM (wC V) (x t)).ofLp n :=
    fun V ↦ ssmOutput_ofLp V x t d
  change fderiv ℝ (fun V ↦ (ssmOutput V x t).ofLp d) W U = _; simp_rw [hEq]
  rw [(derivAtCoord_sum Finset.univ fun n _ ↦ derivAtCoord_mul
    (derivAtCoord_of_mat W U (contDiff_ssmHiddenState_left x t) n d)
    (derivAtCoord_rectCLM wC (fun i j ↦ Sum.inr (Sum.inr (Sum.inl (i, j))))
      (fun _ _ _ ↦ rfl) W U (x t) n)).2]
  change _ = ((fderiv ℝ (fun V ↦ ssmHiddenState V x t) W U)ᵀ *ᵥ (ssmVecC W (x t)).ofLp) d +
    ((ssmHiddenState W x t)ᵀ *ᵥ (ssmVecC U (x t)).ofLp) d
  simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, ssmVecC_def, ← Finset.sum_add_distrib]

private theorem norm_transpose_rectCLM_le {N D : ℕ} (M : Matrix (Fin N) (Fin D) ℝ)
    (v : EuclideanSpace ℝ (Fin N)) :
    ‖Matrix.toEuclideanRectCLM Mᵀ v‖ ≤ frobeniusNorm M * ‖v‖ := by
  have hop : Matrix.l2OpNorm Mᵀ ≤ frobeniusNorm M := by
    rw [Matrix.l2OpNorm_transpose]; exact l2OpNorm_le_frobeniusNorm M
  exact ((Matrix.toEuclideanRectCLM Mᵀ).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg v))

/-- Output parameter Fréchet-derivative norm bound for a single-layer selective SSM. -/
theorem norm_fderiv_ssmOutput_le {N D : ℕ} {γ δ L_x : ℝ} (hγ : 0 < γ) (hδ : 0 < δ)
    {Z : Set (SeqPair D)} {W : SSMWeights N D} (hStab : W ∈ ssmStabilitySet N D γ δ Z)
    (hIn : SeqTokenNormLe Z L_x) {ξ : SeqPair D} (hξ : ξ ∈ Z) (t : Fin ξ.len) (U : SSMWeights N D) :
    ‖fderiv ℝ (fun V ↦ ssmOutput V ξ.inputs t) W U‖ ≤
      L_x * (ssmKB W L_x * ssmKDelta W L_x * Real.sqrt (N * D) / (1 - Real.exp (-γ * δ)) +
        Matrix.l2OpNorm (wC W) *
          (ssmKW W L_x (Real.exp (-γ * δ)) / (1 - Real.exp (-γ * δ)))) * ‖U‖ := by
  set xt := ξ.inputs t; have hxt : ‖xt‖ ≤ L_x := (hIn.2 ξ hξ).2 t
  have hρ0 : 0 ≤ Real.exp (-γ * δ) := (Real.exp_pos _).le
  have hρ1 : Real.exp (-γ * δ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1ρ : 0 < 1 - Real.exp (-γ * δ) := sub_pos.mpr hρ1
  have hwC0 := Matrix.l2OpNorm_nonneg (wC W)
  have hCW : ‖ssmVecC W xt‖ ≤ Matrix.l2OpNorm (wC W) * L_x :=
    ((Matrix.toEuclideanRectCLM (wC W)).le_opNorm xt).trans (mul_le_mul_of_nonneg_left hxt hwC0)
  have hCU : ‖ssmVecC U xt‖ ≤ ‖U‖ * L_x :=
    ((Matrix.toEuclideanRectCLM (wC U)).le_opNorm xt).trans
      (mul_le_mul (l2OpNorm_wC_le U) hxt (norm_nonneg _) (norm_nonneg U))
  have hKW0 := ssmKW_nonneg W hIn.1.le hρ0 hρ1; have hKD0 := ssmKDelta_nonneg W hIn.1.le
  have hKB0 := ssmKB_nonneg W L_x
  have h1 := (norm_transpose_rectCLM_le (fderiv ℝ (fun V ↦ ssmHiddenState V ξ.inputs t) W U)
    (ssmVecC W xt)).trans <|
    mul_le_mul (frobeniusNorm_fderiv_ssmHiddenState_le hγ hδ hStab hIn hξ t U) hCW
      (norm_nonneg _) (by positivity)
  have h2 := (norm_transpose_rectCLM_le (ssmHiddenState W ξ.inputs t) (ssmVecC U xt)).trans <|
    mul_le_mul (frobeniusNorm_ssmHiddenState_le hγ hδ hStab hIn hξ t) hCU
      (norm_nonneg _) (by positivity)
  rw [fderiv_ssmOutput_eq]; exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-! ### Main Theorems: Single-Layer Gradient Bound, Envelope Monotonicity, and Local Lipschitz -/

/-- Sequence-length-independent block-Frobenius gradient norm bound for a single-layer selective
SSM on `ssmStabilitySet`. -/
theorem ssm_grad_bound {N D : ℕ} {γ δ L_ell H_ell L_x : ℝ}
    (hγ : 0 < γ) (hδ : 0 < δ) {Z : Set (SeqPair D)}
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ} {W : SSMWeights N D}
    (hStab : W ∈ ssmStabilitySet N D γ δ Z)
    (hLoss : SingleLayerLossRegularity ell Z W L_ell H_ell)
    (hIn : SeqTokenNormLe Z L_x) {ξ : SeqPair D} (hξ : ξ ∈ Z) :
    ‖∇ (fun V ↦ ssmSeqLoss ell V ξ) W‖ ≤ ssmGradBound W L_ell L_x (Real.exp (-γ * δ)) := by
  rcases hLoss with ⟨hLell, _, hellC2, hellGrad⟩; set ρ := Real.exp (-γ * δ)
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  rw [TauCeti.norm_gradient_eq_norm_fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _
    (ssmGradBound_nonneg W hLell.le hIn.1.le hρ0 hρ1) fun U ↦ ?_
  have hlen1 : 1 ≤ ξ.len := (hIn.2 ξ hξ).1
  have hlen_pos : (0 : ℝ) < ξ.len := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hdy : ∀ t : Fin ξ.len, DifferentiableAt ℝ (fun y ↦ ell t.val y (ξ.targets t))
      (ssmOutput W ξ.inputs t) := fun t ↦ (hellC2 ξ hξ t).differentiable (by decide) _
  have hdout : ∀ t : Fin ξ.len, DifferentiableAt ℝ (fun V ↦ ssmOutput V ξ.inputs t) W := fun t ↦
    (contDiff_ssmOutput_left (m := 2) ξ.inputs t).differentiable (by decide) W
  have hdt : ∀ t : Fin ξ.len,
      DifferentiableAt ℝ (fun V ↦ ell t.val (ssmOutput V ξ.inputs t) (ξ.targets t)) W :=
    fun t ↦ by exact (hdy t).comp W (hdout t)
  have hfderiv_loss : fderiv ℝ (fun V ↦ ssmSeqLoss ell V ξ) W U =
      (1 / (ξ.len : ℝ)) * ∑ t : Fin ξ.len,
        fderiv ℝ (fun V ↦ ell t.val (ssmOutput V ξ.inputs t) (ξ.targets t)) W U := by
    change fderiv ℝ (fun V ↦ (1 / (ξ.len : ℝ)) *
      ∑ t : Fin ξ.len, ell t.val (ssmOutput V ξ.inputs t) (ξ.targets t)) W U = _
    rw [fderiv_const_mul (DifferentiableAt.fun_sum fun t _ ↦ hdt t),
      fderiv_fun_sum fun t _ ↦ hdt t]; simp
  have hterm_le : ∀ t : Fin ξ.len,
      ‖fderiv ℝ (fun V ↦ ell t.val (ssmOutput V ξ.inputs t) (ξ.targets t)) W U‖ ≤
        ssmGradBound W L_ell L_x ρ * ‖U‖ := fun t ↦ by
    change ‖fderiv ℝ ((fun y ↦ ell t.val y (ξ.targets t)) ∘ fun V ↦ ssmOutput V ξ.inputs t)
      W U‖ ≤ _
    rw [fderiv_comp W (hdy t) (hdout t), comp_apply]
    have hgrad_le : ‖fderiv ℝ (fun y ↦ ell t.val y (ξ.targets t)) (ssmOutput W ξ.inputs t)‖ ≤
        L_ell := by rw [← TauCeti.norm_gradient_eq_norm_fderiv]; exact (hellGrad ξ hξ t).1
    exact ((fderiv ℝ _ _).le_opNorm _).trans <|
      (mul_le_mul hgrad_le (norm_fderiv_ssmOutput_le hγ hδ hStab hIn hξ t U)
        (norm_nonneg _) hLell.le).trans_eq (by dsimp [ssmGradBound, ρ]; ring)
  rw [hfderiv_loss, norm_mul, Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans
    (Finset.sum_le_sum fun t _ ↦ hterm_le t)) (by positivity)).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hlen_pos.ne']

theorem ssmKDelta_le_envMKDelta {N D : ℕ} {W : SSMWeights N D} {M_Delta L_x : ℝ}
    (hMD : Matrix.l2OpNorm (wDelta W) ≤ M_Delta) (hLx : 0 ≤ L_x) :
    ssmKDelta W L_x ≤ envMKDelta D M_Delta L_x := by
  dsimp [ssmKDelta, envMKDelta]; gcongr
theorem ssmKB_le_envMKB {N D : ℕ} {W : SSMWeights N D} {M_B : ℝ}
    (hMB : Matrix.l2OpNorm (wB W) ≤ M_B) (L_x : ℝ) : ssmKB W L_x ≤ envMKB M_B L_x := by
  dsimp [ssmKB, envMKB]; gcongr
theorem ssmKW_le_envMKW {N D : ℕ} {W : SSMWeights N D} {M_Delta M_B M_A L_x ρ : ℝ}
    (hMD : Matrix.l2OpNorm (wDelta W) ≤ M_Delta) (hMB : Matrix.l2OpNorm (wB W) ≤ M_B)
    (hMA : ‖vecA W‖ ≤ M_A) (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ssmKW W L_x ρ ≤ envMKW N D M_Delta M_B M_A L_x ρ := by
  have hKD := ssmKDelta_le_envMKDelta hMD hLx; have hKB := ssmKB_le_envMKB hMB L_x
  have hKD0 := ssmKDelta_nonneg W hLx; have hKB0 := ssmKB_nonneg W L_x
  have hMKD0 : 0 ≤ envMKDelta D M_Delta L_x := hKD0.trans hKD
  have hMKB0 : 0 ≤ envMKB M_B L_x := hKB0.trans hKB
  have : 0 < 1 - ρ := sub_pos.mpr hρ1
  dsimp [ssmKW, envMKW]; gcongr

/-- Envelope comparison `ssmGradBound W L_ell L_x ρ ≤ ssmGradMomentConst ...`. -/
theorem ssmGradBound_le_ssmGradMomentConst {N D : ℕ} {W : SSMWeights N D}
    {M_Delta M_B M_C M_A L_ell L_x ρ : ℝ}
    (hMD : Matrix.l2OpNorm (wDelta W) ≤ M_Delta) (hMB : Matrix.l2OpNorm (wB W) ≤ M_B)
    (hMC : Matrix.l2OpNorm (wC W) ≤ M_C) (hMA : ‖vecA W‖ ≤ M_A)
    (hLell : 0 ≤ L_ell) (hLx : 0 ≤ L_x) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ssmGradBound W L_ell L_x ρ ≤ ssmGradMomentConst N D M_Delta M_B M_C M_A L_ell L_x ρ := by
  have hKD := ssmKDelta_le_envMKDelta hMD hLx; have hKB := ssmKB_le_envMKB hMB L_x
  have hKW := ssmKW_le_envMKW hMD hMB hMA hLx hρ0 hρ1; have hKD0 := ssmKDelta_nonneg W hLx
  have hKB0 := ssmKB_nonneg W L_x; have hMKB0 : 0 ≤ envMKB M_B L_x := hKB0.trans hKB
  have hKW0 := ssmKW_nonneg W hLx hρ0 hρ1
  have hWC0 := Matrix.l2OpNorm_nonneg (wC W); have hMC0 : 0 ≤ M_C := hWC0.trans hMC
  have : 0 < 1 - ρ := sub_pos.mpr hρ1
  dsimp [ssmGradBound, ssmGradMomentConst, envHR, envJR]; gcongr

theorem l2OpNorm_wDelta_le_of_mem_localNeighborhood {N D : ℕ} {W_ref W : SSMWeights N D} {R : ℝ}
    (hW : W ∈ localNeighborhood W_ref R) :
    Matrix.l2OpNorm (wDelta W) ≤ Matrix.l2OpNorm (wDelta W_ref) + R := by
  rw [show wDelta W = wDelta W_ref + wDelta (W - W_ref) by simp]
  exact (Matrix.l2OpNorm_add_le _ _).trans (add_le_add le_rfl ((l2OpNorm_wDelta_le _).trans hW))
theorem l2OpNorm_wB_le_of_mem_localNeighborhood {N D : ℕ} {W_ref W : SSMWeights N D} {R : ℝ}
    (hW : W ∈ localNeighborhood W_ref R) :
    Matrix.l2OpNorm (wB W) ≤ Matrix.l2OpNorm (wB W_ref) + R := by
  rw [show wB W = wB W_ref + wB (W - W_ref) by simp]
  exact (Matrix.l2OpNorm_add_le _ _).trans (add_le_add le_rfl ((l2OpNorm_wB_le _).trans hW))
theorem l2OpNorm_wC_le_of_mem_localNeighborhood {N D : ℕ} {W_ref W : SSMWeights N D} {R : ℝ}
    (hW : W ∈ localNeighborhood W_ref R) :
    Matrix.l2OpNorm (wC W) ≤ Matrix.l2OpNorm (wC W_ref) + R := by
  rw [show wC W = wC W_ref + wC (W - W_ref) by simp]
  exact (Matrix.l2OpNorm_add_le _ _).trans (add_le_add le_rfl ((l2OpNorm_wC_le _).trans hW))
theorem norm_vecA_le_of_mem_localNeighborhood {N D : ℕ} {W_ref W : SSMWeights N D} {R : ℝ}
    (hW : W ∈ localNeighborhood W_ref R) : ‖vecA W‖ ≤ ‖vecA W_ref‖ + R := by
  rw [show vecA W = vecA W_ref + vecA (W - W_ref) by simp]
  exact (norm_add_le _ _).trans (add_le_add le_rfl ((norm_vecA_le _).trans hW))

private theorem abs_l2OpNorm_sub_le {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (A B : Matrix m n ℝ) : |Matrix.l2OpNorm A - Matrix.l2OpNorm B| ≤ Matrix.l2OpNorm (A - B) := by
  refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
  · have h := Matrix.l2OpNorm_add_le (A - B) B; rw [sub_add_cancel] at h; linarith
  · have h := Matrix.l2OpNorm_add_le (B - A) A
    rw [sub_add_cancel, show B - A = -(A - B) by abel, Matrix.l2OpNorm_neg] at h; linarith

private def lipBoundPair {N D : ℕ} (W V : SSMWeights N D) (f : SSMWeights N D → ℝ)
    (M L : ℝ) : Prop :=
  0 ≤ f W ∧ f W ≤ M ∧ 0 ≤ f V ∧ f V ≤ M ∧ |f W - f V| ≤ L * ‖W - V‖

private theorem lipBoundPair_const {N D : ℕ} (W V : SSMWeights N D) {c : ℝ} (hc : 0 ≤ c) :
    lipBoundPair W V (fun _ ↦ c) c 0 := ⟨hc, le_rfl, hc, le_rfl, by simp⟩

private theorem lipBoundPair_lin2 {N D : ℕ} {W V : SSMWeights N D}
    {f g : SSMWeights N D → ℝ} {Mf Lf Mg Lg a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : lipBoundPair W V f Mf Lf) (hg : lipBoundPair W V g Mg Lg) :
    lipBoundPair W V (fun Z ↦ a * f Z + b * g Z) (a * Mf + b * Mg) (a * Lf + b * Lg) := by
  rcases hf with ⟨hfW0, hfW, hfV0, hfV, hfL⟩; rcases hg with ⟨hgW0, hgW, hgV0, hgV, hgL⟩
  refine ⟨by positivity, add_le_add (mul_le_mul_of_nonneg_left hfW ha)
    (mul_le_mul_of_nonneg_left hgW hb), by positivity,
    add_le_add (mul_le_mul_of_nonneg_left hfV ha) (mul_le_mul_of_nonneg_left hgV hb), ?_⟩
  rw [show (a * f W + b * g W) - (a * f V + b * g V) = a * (f W - f V) + b * (g W - g V) by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_of_nonneg ha, abs_mul, abs_of_nonneg hb]
  exact (add_le_add (mul_le_mul_of_nonneg_left hfL ha)
    (mul_le_mul_of_nonneg_left hgL hb)).trans_eq (by ring)

private theorem lipBoundPair_mul {N D : ℕ} {W V : SSMWeights N D}
    {f g : SSMWeights N D → ℝ} {Mf Lf Mg Lg : ℝ}
    (hf : lipBoundPair W V f Mf Lf) (hg : lipBoundPair W V g Mg Lg) :
    lipBoundPair W V (fun Z ↦ f Z * g Z) (Mf * Mg) (Mf * Lg + Mg * Lf) := by
  rcases hf with ⟨hfW0, hfW, hfV0, hfV, hfL⟩; rcases hg with ⟨hgW0, hgW, hgV0, hgV, hgL⟩
  refine ⟨mul_nonneg hfW0 hgW0, mul_le_mul hfW hgW hgW0 (hfW0.trans hfW),
    mul_nonneg hfV0 hgV0, mul_le_mul hfV hgV hgV0 (hfV0.trans hfV), ?_⟩
  rw [show f W * g W - f V * g V = f W * (g W - g V) + (f W - f V) * g V by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_nonneg hfW0, abs_mul, abs_of_nonneg hgV0]
  exact (add_le_add (mul_le_mul hfW hgL (abs_nonneg _) (hfW0.trans hfW))
    (mul_le_mul hfL hgV hgV0 ((abs_nonneg _).trans hfL))).trans_eq (by ring)

/-- Local Lipschitz continuity of `ssmGradBound` on `localNeighborhood W_ref R`. -/
theorem local_lipschitz_ssm_grad_bound {N D : ℕ} (hN : 0 < N) (hD : 0 < D)
    {γ δ R L_ell H_ell L_x : ℝ} (hγ : 0 < γ) (hδ : 0 < δ) (hR : 0 < R) {Z : Set (SeqPair D)}
    {ell : ℕ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) → ℝ} {W_ref : SSMWeights N D}
    (hNbhd : localNeighborhood W_ref R ⊆ ssmStabilitySet N D γ δ Z)
    (hLoss : ∀ W ∈ localNeighborhood W_ref R, SingleLayerLossRegularity ell Z W L_ell H_ell)
    (hIn : SeqTokenNormLe Z L_x) :
    0 < lipGradBound W_ref R L_ell L_x (Real.exp (-γ * δ)) ∧
      ∀ W ∈ localNeighborhood W_ref R, ∀ V ∈ localNeighborhood W_ref R,
        |ssmGradBound W L_ell L_x (Real.exp (-γ * δ)) -
          ssmGradBound V L_ell L_x (Real.exp (-γ * δ))| ≤
          lipGradBound W_ref R L_ell L_x (Real.exp (-γ * δ)) * ‖W - V‖ := by
  set ρ := Real.exp (-γ * δ); have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hW_ref_mem : W_ref ∈ localNeighborhood W_ref R := by simp [hR.le]
  have hLell : 0 < L_ell := (hLoss W_ref hW_ref_mem).1; have hLx : 0 < L_x := hIn.1
  have hAn0 : (vecA W_ref).ofLp ⟨0, hN⟩ ≤ -γ := (hNbhd hW_ref_mem).1 ⟨0, hN⟩
  have hnormA_pos : 0 < ‖vecA W_ref‖ :=
    hγ.trans_le ((le_abs.mpr (Or.inr (by linarith))).trans
      (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (vecA W_ref) ⟨0, hN⟩))
  have hMD0 := Matrix.l2OpNorm_nonneg (wDelta W_ref); have hMB0 := Matrix.l2OpNorm_nonneg (wB W_ref)
  have hMC0 := Matrix.l2OpNorm_nonneg (wC W_ref); have hlog2 := Real.log_pos one_lt_two
  refine ⟨by dsimp [lipGradBound, envMKW, envMKDelta, envMKB]; positivity, fun W hW V hV ↦ ?_⟩
  have hbD : lipBoundPair W V (fun Z ↦ Matrix.l2OpNorm (wDelta Z))
      (Matrix.l2OpNorm (wDelta W_ref) + R) 1 :=
    ⟨Matrix.l2OpNorm_nonneg _, l2OpNorm_wDelta_le_of_mem_localNeighborhood hW,
      Matrix.l2OpNorm_nonneg _, l2OpNorm_wDelta_le_of_mem_localNeighborhood hV, by
      simpa using (abs_l2OpNorm_sub_le _ _).trans (by simpa using l2OpNorm_wDelta_le (W - V))⟩
  have hbB : lipBoundPair W V (fun Z ↦ Matrix.l2OpNorm (wB Z))
      (Matrix.l2OpNorm (wB W_ref) + R) 1 :=
    ⟨Matrix.l2OpNorm_nonneg _, l2OpNorm_wB_le_of_mem_localNeighborhood hW,
      Matrix.l2OpNorm_nonneg _, l2OpNorm_wB_le_of_mem_localNeighborhood hV, by
      simpa using (abs_l2OpNorm_sub_le _ _).trans (by simpa using l2OpNorm_wB_le (W - V))⟩
  have hbC : lipBoundPair W V (fun Z ↦ Matrix.l2OpNorm (wC Z))
      (Matrix.l2OpNorm (wC W_ref) + R) 1 :=
    ⟨Matrix.l2OpNorm_nonneg _, l2OpNorm_wC_le_of_mem_localNeighborhood hW,
      Matrix.l2OpNorm_nonneg _, l2OpNorm_wC_le_of_mem_localNeighborhood hV, by
      simpa using (abs_l2OpNorm_sub_le _ _).trans (by simpa using l2OpNorm_wC_le (W - V))⟩
  have hbA : lipBoundPair W V (fun Z ↦ ‖vecA Z‖) (‖vecA W_ref‖ + R) 1 :=
    ⟨norm_nonneg _, norm_vecA_le_of_mem_localNeighborhood hW,
      norm_nonneg _, norm_vecA_le_of_mem_localNeighborhood hV, by
      simpa using (abs_norm_sub_norm_le _ _).trans (by simpa using norm_vecA_le (W - V))⟩
  have hKD := lipBoundPair_lin2 hLx.le zero_le_one hbD
    (lipBoundPair_const W V (by positivity : 0 ≤ Real.sqrt D * Real.log 2))
  have hKB := lipBoundPair_lin2 (sq_nonneg L_x) zero_le_one hbB (lipBoundPair_const W V le_rfl)
  have hP1 := lipBoundPair_mul hKB hKD
  have hP2 := lipBoundPair_lin2 zero_le_one (by positivity : 0 ≤ Real.sqrt D * L_x) hKD hbA
  have hP3 := lipBoundPair_mul hP1 hP2
  have hKW := lipBoundPair_lin2 (by positivity : 0 ≤ (N : ℝ) * D * (ρ / (1 - ρ))) zero_le_one hP3
    (lipBoundPair_lin2 (by positivity : 0 ≤ L_x ^ 2 * Real.sqrt N)
      (by positivity : 0 ≤ L_x * Real.sqrt D) hKD hKB)
  have hP4 := lipBoundPair_mul hbC hKW
  have hGrad := lipBoundPair_lin2 (by positivity : 0 ≤ L_ell * L_x * (Real.sqrt (N * D) / (1 - ρ)))
    (by positivity : 0 ≤ L_ell * L_x * (1 / (1 - ρ))) hP1 hP4
  have hEq : ∀ Z, (L_ell * L_x * (Real.sqrt (N * D) / (1 - ρ))) *
      ((L_x ^ 2 * Matrix.l2OpNorm (wB Z) + 1 * 0) *
        (L_x * Matrix.l2OpNorm (wDelta Z) + 1 * (Real.sqrt D * Real.log 2))) +
      (L_ell * L_x * (1 / (1 - ρ))) * (Matrix.l2OpNorm (wC Z) *
        (((N : ℝ) * D * (ρ / (1 - ρ))) * (((L_x ^ 2 * Matrix.l2OpNorm (wB Z) + 1 * 0) *
          (L_x * Matrix.l2OpNorm (wDelta Z) + 1 * (Real.sqrt D * Real.log 2))) *
          (1 * (L_x * Matrix.l2OpNorm (wDelta Z) + 1 * (Real.sqrt D * Real.log 2)) +
            Real.sqrt D * L_x * ‖vecA Z‖)) +
        1 * (L_x ^ 2 * Real.sqrt N *
          (L_x * Matrix.l2OpNorm (wDelta Z) + 1 * (Real.sqrt D * Real.log 2)) +
          L_x * Real.sqrt D * (L_x ^ 2 * Matrix.l2OpNorm (wB Z) + 1 * 0)))) =
      ssmGradBound Z L_ell L_x ρ := fun Z ↦ by
    dsimp [ssmGradBound, ssmKW, ssmKDelta, ssmKB]; ring
  have hres := hGrad.2.2.2.2; dsimp only [] at hres; rw [hEq W, hEq V] at hres
  exact hres.trans_eq (by dsimp [lipGradBound, envMKW, envMKDelta, envMKB]; ring)

end Papers.arxiv_2610_02659
