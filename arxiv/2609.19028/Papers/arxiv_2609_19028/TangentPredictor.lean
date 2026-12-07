module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Archakov, Peter Reinhard Hansen, "Fast
   inversion of the generalized Fisher transformation of correlation matrices", arXiv:2609.19028
   (v2), https://arxiv.org/abs/2609.19028v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19028.Defs
public import Papers.arxiv_2609_19028.Variational
public import Papers.arxiv_2609_19028.AlgorithmProperties

import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Tangent Predictor Implicit Differentiation and Local Error Bounds

Formalizes the off-diagonal directional derivative $B(z, x)$, the implicit differentiation
equation for $z \mapsto x^{\ast}(z)$, quadratic Taylor bounds for $x^{\ast}$, and local linear
model decompositions and residual-to-error estimates for the tangent predictor Eq. (11):

1. **Off-diagonal directional derivative**: $B(z, x)(\Delta z) =
   \mathrm{D}_z \mathrm{diag}(e^{A[x; z]})(\Delta z)$ and its Daleckii--Krein formula.
2. **Implicit differentiation**: $H(x^{\ast}(z)) \circ \mathrm{D}x^{\ast}(z) = -B(z, x^{\ast}(z))$.
3. **Tangent predictor decomposition and local estimates**: quadratic Taylor bound on
   $x^{\ast}(z_0 + \Delta z) - x^{\ast}(z_0) - \mathrm{D}x^{\ast}(z_0)\Delta z$, exact error
   decomposition at $x_{\mathrm{prev}}$, and local Lipschitz/operator-norm bounds for
   $H(x_{\mathrm{prev}}) p = -(B(z_0, x_{\mathrm{prev}})\Delta z + D(x_{\mathrm{prev}})
   \ell(x_{\mathrm{prev}})) + r$.

## Main declarations

- `offDiagExpDeriv`, `offDiagExpDeriv_eq_daleckiiKrein`: off-diagonal directional derivative $B$.
- `fderiv_uniqueMinimizer_equation`: implicit differentiation identity for $x^{\ast}(z)$.
- `uniqueMinimizer_taylor_bound`: local quadratic Taylor remainder bound for $x^{\ast}$.
- `tangentPredictor`, `tangentPredictor_def`, `tangentPredictor_firstOrder_decomp`,
  `tangentPredictor_local_bounds`, `tangentPredictor_error_of_res_mul`: tangent predictor step
  and local perturbation estimates used by `GlobalConvergence.lean`.

## Source correspondence

- `arXiv:2609.19028v2`, Section 5 (lines 597–615) and Section 6 (lines 845–859).

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_19028

open scoped Matrix Topology ContDiff Matrix.Norms.L2Operator
open Filter

private def symmWithDiagPairCLM (n : ℕ) :
    ((Fin (strictLowerDim n) → ℝ) × (Fin n → ℝ)) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (symmWithDiagLinearMap n).toContinuousLinearMap

private def diagEntryCLM {n : ℕ} (i : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  ((LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ).comp
    (LinearMap.proj i : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n → ℝ))).toContinuousLinearMap

/-- Off-diagonal directional derivative map
$B(z, x)(\Delta z) = \mathrm{D}_z \mathrm{diag}(e^{A[x; z]})(\Delta z)$, representing the
action $B \Delta z$ in the tangent predictor equation. -/
@[expose] def offDiagExpDeriv {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    (Fin (strictLowerDim n) → ℝ) →L[ℝ] (Fin n → ℝ) :=
  fderiv ℝ (fun z' i ↦ (matExp (symmWithDiag z' x)) i i) z

/-- Daleckii--Krein formula for the off-diagonal directional derivative:
$B(z, x)\Delta z = \mathrm{diag}[Q\{L \circ (Q^{\mathsf{T}} \Delta A Q)\}Q^{\mathsf{T}}]$ with
$\Delta A = A[0; \Delta z]$. -/
theorem offDiagExpDeriv_eq_daleckiiKrein {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x : Fin n → ℝ) {Q : Matrix (Fin n) (Fin n) ℝ} (hQQ : Q * Qᵀ = 1) (hQ'Q : Qᵀ * Q = 1)
    (lam : Fin n → ℝ) (hspec : symmWithDiag z x = Q * Matrix.diagonal lam * Qᵀ)
    (Δz : Fin (strictLowerDim n) → ℝ) :
    offDiagExpDeriv z x Δz =
      (Q * (dividedDiffMatrix lam ⊙ (Qᵀ * symmWithDiag Δz 0 * Q)) * Qᵀ).diag := by
  have hline : HasFDerivAt (fun z' : Fin (strictLowerDim n) → ℝ ↦ symmWithDiag z' x)
      ((symmWithDiagPairCLM n).comp
        (ContinuousLinearMap.inl ℝ (Fin (strictLowerDim n) → ℝ) (Fin n → ℝ))) z := by
    have heq : (fun z' : Fin (strictLowerDim n) → ℝ ↦ symmWithDiag z' x) =
        fun z' ↦ symmWithDiagPairCLM n (z', x) := rfl
    rw [heq]
    exact (symmWithDiagPairCLM n).hasFDerivAt.comp z
      ((hasFDerivAt_id z).prodMk (hasFDerivAt_const x z))
  have hexp := (TauCeti.hasFDerivAt_exp (symmWithDiag z x)).comp z hline
  let diagMatCLM : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
    ({ toFun := Matrix.diag
       map_add' := fun _ _ ↦ rfl
       map_smul' := fun _ _ ↦ rfl } :
      Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n → ℝ)).toContinuousLinearMap
  have hdiag := diagMatCLM.hasFDerivAt.comp z hexp
  have hfn : (fun z' i ↦ (matExp (symmWithDiag z' x)) i i) =
      diagMatCLM ∘ NormedSpace.exp ∘ fun z' ↦ symmWithDiag z' x := by
    ext z' i; rfl
  have hfderiv : offDiagExpDeriv z x =
      diagMatCLM.comp ((TauCeti.expFDeriv ℝ (symmWithDiag z x)).comp
        ((symmWithDiagPairCLM n).comp
          (ContinuousLinearMap.inl ℝ (Fin (strictLowerDim n) → ℝ) (Fin n → ℝ)))) := by
    rw [offDiagExpDeriv, hfn, hdiag.fderiv]
  rw [hfderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply]
  change (TauCeti.expFDeriv ℝ (symmWithDiag z x) (symmWithDiag Δz 0)).diag = _
  exact frechetDiagExp_eq_daleckiiKrein z x hQQ hQ'Q lam hspec (symmWithDiag Δz 0)

/-- Implicit differentiation identity for the solution map $z \mapsto x^{\ast}(z)$:
$H(x^{\ast}(z)) \circ \mathrm{D}x^{\ast}(z) = -B(z, x^{\ast}(z))$. -/
theorem fderiv_uniqueMinimizer_equation {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) :
    (Matrix.toLin' (hessianMat z (uniqueMinimizer z))).toContinuousLinearMap ∘L
        fderiv ℝ (uniqueMinimizer (n := n)) z =
      -offDiagExpDeriv z (uniqueMinimizer z) := by
  let xStar : Fin n → ℝ := uniqueMinimizer z
  let F : (Fin (strictLowerDim n) → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) :=
    fun p i ↦ (matExp (symmWithDiag p.1 p.2)) i i - 1
  have hF_cd : ContDiff ℝ ω F := by
    rw [contDiff_pi]
    intro i
    have hsub :
        (fun p : (Fin (strictLowerDim n) → ℝ) × (Fin n → ℝ) ↦ F p i) =
          (fun p ↦ diagEntryCLM i (NormedSpace.exp (symmWithDiagPairCLM n p))) - fun _ ↦ 1 := by
      ext p
      change (matExp (symmWithDiag p.1 p.2)) i i - 1 = _
      rw [matExp_def]
      rfl
    rw [hsub]
    have h1 : ContDiff ℝ ω (fun p : (Fin (strictLowerDim n) → ℝ) × (Fin n → ℝ) ↦
        NormedSpace.exp (symmWithDiagPairCLM n p)) :=
      (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ω)).comp (symmWithDiagPairCLM n).contDiff
    have hcomp :
        ContDiff ℝ ω
          (fun p : (Fin (strictLowerDim n) → ℝ) × (Fin n → ℝ) ↦
            diagEntryCLM i (NormedSpace.exp (symmWithDiagPairCLM n p))) :=
      (diagEntryCLM i).contDiff.comp h1
    exact hcomp.sub contDiff_const
  have hF_diff : HasFDerivAt F (fderiv ℝ F (z, xStar)) (z, xStar) :=
    (hF_cd.differentiable (by simp)).differentiableAt.hasFDerivAt
  have hx_diff :
      HasFDerivAt (uniqueMinimizer (n := n)) (fderiv ℝ (uniqueMinimizer (n := n)) z) z :=
    (analyticOnNhd_uniqueMinimizer z (Set.mem_univ z)).differentiableAt.hasFDerivAt
  have hcomp_zero : (fun z' ↦ F (z', uniqueMinimizer z')) = 0 := by
    ext z' i
    simp [F, uniqueMinimizer_spec z' i]
  have hid : HasFDerivAt (fun z' ↦ z') (ContinuousLinearMap.id ℝ (Fin (strictLowerDim n) → ℝ)) z :=
    hasFDerivAt_id z
  have hcomp_diff : HasFDerivAt (F ∘ fun z' ↦ (z', uniqueMinimizer z'))
      ((fderiv ℝ F (z, xStar)).comp
        (ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ _)
          (fderiv ℝ (uniqueMinimizer (n := n)) z))) z :=
    hF_diff.comp z (hid.prodMk hx_diff)
  have hzero : (fderiv ℝ F (z, xStar)).comp
      (ContinuousLinearMap.prod (ContinuousLinearMap.id ℝ _)
        (fderiv ℝ (uniqueMinimizer (n := n)) z)) = 0 := by
    change HasFDerivAt (fun z' ↦ F (z', uniqueMinimizer z')) _ z at hcomp_diff
    rw [hcomp_zero] at hcomp_diff
    exact (hasFDerivAt_const (0 : Fin n → ℝ) z).unique hcomp_diff |>.symm
  have hF1 : HasFDerivAt (F ∘ fun z' ↦ (z', xStar)) (offDiagExpDeriv z xStar) z := by
    have hdiff_z : DifferentiableAt ℝ (fun z' i ↦ (matExp (symmWithDiag z' xStar)) i i) z := by
      have h := (hF_cd.differentiable (by simp)).differentiableAt.comp z
        (differentiableAt_id.prodMk (differentiableAt_const xStar))
      have heq : (fun z' i ↦ (matExp (symmWithDiag z' xStar)) i i) =
          fun z' ↦ F (z', xStar) + fun _ ↦ 1 := by
        ext z' i; simp [F]
      rw [heq]
      exact h.add (differentiableAt_const _)
    have heq2 : (F ∘ fun z' ↦ (z', xStar)) =
        fun z' ↦ (fun z'' i ↦ (matExp (symmWithDiag z'' xStar)) i i) z' - fun _ ↦ 1 := by
      ext z' i; rfl
    rw [heq2]
    simpa [offDiagExpDeriv] using
      hdiff_z.hasFDerivAt.sub (hasFDerivAt_const (fun _ : Fin n ↦ (1 : ℝ)) z)
  have hF2 : HasFDerivAt (fun x' ↦ F (z, x'))
      (Matrix.toLin' (hessianMat z xStar)).toContinuousLinearMap xStar :=
    hasFDerivAt_gradVarObj z xStar
  have hF1_eq : (fderiv ℝ F (z, xStar)) ∘L ContinuousLinearMap.inl ℝ _ _ =
      offDiagExpDeriv z xStar :=
    (hF_diff.comp z (hid.prodMk (hasFDerivAt_const xStar z))).unique hF1
  have hF2_eq : (fderiv ℝ F (z, xStar)) ∘L ContinuousLinearMap.inr ℝ _ _ =
      (Matrix.toLin' (hessianMat z xStar)).toContinuousLinearMap :=
    (hF_diff.comp xStar ((hasFDerivAt_const z xStar).prodMk (hasFDerivAt_id xStar))).unique hF2
  ext Δz i
  have h0 := congrArg (fun L ↦ (L Δz) i) hzero
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, Pi.zero_apply] at h0
  have hsplit : (Δz, fderiv ℝ (uniqueMinimizer (n := n)) z Δz) =
      ContinuousLinearMap.inl ℝ (Fin (strictLowerDim n) → ℝ) (Fin n → ℝ) Δz +
        ContinuousLinearMap.inr ℝ (Fin (strictLowerDim n) → ℝ) (Fin n → ℝ)
          (fderiv ℝ (uniqueMinimizer (n := n)) z Δz) := by
    ext <;> simp
  rw [hsplit, map_add, Pi.add_apply] at h0
  have h1 : (fderiv ℝ F (z, xStar))
      ((ContinuousLinearMap.inl ℝ (Fin (strictLowerDim n) → ℝ) (Fin n → ℝ)) Δz) i =
      (offDiagExpDeriv z xStar) Δz i :=
    congrFun (congrArg (fun L ↦ L Δz) hF1_eq) i
  have h2 : (fderiv ℝ F (z, xStar))
      ((ContinuousLinearMap.inr ℝ (Fin (strictLowerDim n) → ℝ) (Fin n → ℝ))
        (fderiv ℝ (uniqueMinimizer (n := n)) z Δz)) i =
      (Matrix.toLin' (hessianMat z xStar)).toContinuousLinearMap
        (fderiv ℝ (uniqueMinimizer (n := n)) z Δz) i :=
    congrFun (congrArg (fun L ↦ L (fderiv ℝ (uniqueMinimizer (n := n)) z Δz)) hF2_eq) i
  rw [h1, h2] at h0
  dsimp only [xStar] at h0
  simp only [ContinuousLinearMap.comp_apply, neg_apply, Pi.neg_apply]
  linarith

/-- Quadratic Taylor remainder bound for $z \mapsto x^{\ast}(z)$ on any bounded ball:
for any $z_0$ and $R_z > 0$, there exists $C \ge 0$ such that for all $\|\Delta z\| \le R_z$,
$\|x^{\ast}(z_0 + \Delta z) - x^{\ast}(z_0) - \mathrm{D}x^{\ast}(z_0)\Delta z\| \le
C \|\Delta z\|^2$. -/
theorem uniqueMinimizer_taylor_bound {n : ℕ} (z₀ : Fin (strictLowerDim n) → ℝ)
    {Rz : ℝ} (hRz : 0 < Rz) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ Δz : Fin (strictLowerDim n) → ℝ, ‖Δz‖ ≤ Rz →
        ‖uniqueMinimizer (z₀ + Δz) - uniqueMinimizer z₀ -
          fderiv ℝ (uniqueMinimizer (n := n)) z₀ Δz‖ ≤ C * ‖Δz‖ ^ 2 := by
  have hcd2 : ContDiff ℝ 2 (uniqueMinimizer (n := n)) :=
    (analyticOnNhd_uniqueMinimizer.contDiff.of_le le_top)
  have hcd_df : ContDiff ℝ 1 (fderiv ℝ (uniqueMinimizer (n := n))) :=
    hcd2.fderiv_right (by norm_num)
  have hcont_d2f : Continuous (fderiv ℝ (fderiv ℝ (uniqueMinimizer (n := n)))) :=
    hcd_df.continuous_fderiv (by norm_num)
  have hdiff_df : Differentiable ℝ (fderiv ℝ (uniqueMinimizer (n := n))) :=
    hcd_df.differentiable (by norm_num)
  obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ Rz).exists_bound_of_continuousOn
    hcont_d2f.continuousOn
  refine ⟨max M 0, le_max_right _ _, fun Δz hΔz ↦ ?_⟩
  have hlip_df : ∀ w ∈ Metric.closedBall z₀ Rz,
      ‖fderiv ℝ (uniqueMinimizer (n := n)) w - fderiv ℝ (uniqueMinimizer (n := n)) z₀‖ ≤
        max M 0 * ‖w - z₀‖ := by
    intro w hw
    have hmv := (convex_closedBall z₀ Rz).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ ↦ hdiff_df.differentiableAt)
      (fun u hu ↦ (hM u hu).trans (le_max_left M 0))
      (Metric.mem_closedBall_self hRz.le) hw
    exact hmv.trans (mul_le_mul_of_nonneg_right (le_refl _) (norm_nonneg _))
  let g : (Fin (strictLowerDim n) → ℝ) → (Fin n → ℝ) := fun w ↦
    uniqueMinimizer (z₀ + w) - uniqueMinimizer z₀ - fderiv ℝ (uniqueMinimizer (n := n)) z₀ w
  have hg_diff : ∀ w : Fin (strictLowerDim n) → ℝ,
      HasFDerivAt g
        (fderiv ℝ (uniqueMinimizer (n := n)) (z₀ + w) -
          fderiv ℝ (uniqueMinimizer (n := n)) z₀) w := by
    intro w
    have h1 : HasFDerivAt (fun u ↦ uniqueMinimizer (z₀ + u))
        (fderiv ℝ (uniqueMinimizer (n := n)) (z₀ + w)) w := by
      have hu :=
        (analyticOnNhd_uniqueMinimizer (z₀ + w) (Set.mem_univ _)).differentiableAt.hasFDerivAt
      have hadd : HasFDerivAt (fun u ↦ z₀ + u) (ContinuousLinearMap.id ℝ _) w :=
        (hasFDerivAt_id w).const_add z₀
      simpa using hu.comp w hadd
    exact (h1.sub_const (uniqueMinimizer z₀)).sub
      (fderiv ℝ (uniqueMinimizer (n := n)) z₀).hasFDerivAt
  have hball_sub : ∀ w ∈ Metric.closedBall (0 : Fin (strictLowerDim n) → ℝ) ‖Δz‖,
      z₀ + w ∈ Metric.closedBall z₀ Rz := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    rw [Metric.mem_closedBall, dist_zero_right] at hw
    exact hw.trans hΔz
  have h_bound : ∀ w ∈ Metric.closedBall (0 : Fin (strictLowerDim n) → ℝ) ‖Δz‖,
      ‖fderiv ℝ (uniqueMinimizer (n := n)) (z₀ + w) -
        fderiv ℝ (uniqueMinimizer (n := n)) z₀‖ ≤ max M 0 * ‖Δz‖ := by
    intro w hw
    have hw_norm : ‖w‖ ≤ ‖Δz‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hw
    calc
      ‖fderiv ℝ (uniqueMinimizer (n := n)) (z₀ + w) -
          fderiv ℝ (uniqueMinimizer (n := n)) z₀‖
          ≤ max M 0 * ‖(z₀ + w) - z₀‖ := hlip_df (z₀ + w) (hball_sub w hw)
      _ = max M 0 * ‖w‖ := by rw [add_sub_cancel_left]
      _ ≤ max M 0 * ‖Δz‖ := mul_le_mul_of_nonneg_left hw_norm (le_max_right M 0)
  have hmv_g :=
    (convex_closedBall (0 : Fin (strictLowerDim n) → ℝ) ‖Δz‖).norm_image_sub_le_of_norm_fderiv_le
      (fun w _ ↦ (hg_diff w).differentiableAt)
      (fun w hw ↦ by rw [(hg_diff w).fderiv]; exact h_bound w hw)
      (Metric.mem_closedBall_self (norm_nonneg Δz))
      (show Δz ∈ Metric.closedBall (0 : Fin (strictLowerDim n) → ℝ) ‖Δz‖ by
        simp [Metric.mem_closedBall, dist_zero_right])
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero] at hmv_g
  simpa [g, sq, mul_assoc] using hmv_g

/-- First-order tangent predictor step $\hat{x}_t = x_{t-1} + p$, where $p$ solves (possibly
inexactly) $H(x_{t-1}) p = -(B \Delta z_t + D \ell(x_{t-1}))$. -/
@[expose] def tangentPredictor {n : ℕ} (xPrev p : Fin n → ℝ) : Fin n → ℝ :=
  xPrev + p

theorem tangentPredictor_def {n : ℕ} (xPrev p : Fin n → ℝ) :
    tangentPredictor xPrev p = xPrev + p :=
  rfl

/-- Exact-arithmetic prediction error decomposition for the tangent predictor solving
Eq. (11) at the previous iterate $x_{\mathrm{prev}}$:
$H(x_{\mathrm{prev}}) p = -(B(z_0, x_{\mathrm{prev}})\Delta z +
D(x_{\mathrm{prev}})\ell(x_{\mathrm{prev}})) + r$. -/
theorem tangentPredictor_firstOrder_decomp {n : ℕ} (z₀ Δz : Fin (strictLowerDim n) → ℝ)
    (xPrev p r : Fin n → ℝ)
    (hp : hessianMat z₀ xPrev *ᵥ p =
      -(offDiagExpDeriv z₀ xPrev Δz +
        Matrix.diagonal (fun i ↦ (matExp (symmWithDiag z₀ xPrev)) i i) *ᵥ
          logDiagResidual z₀ xPrev) + r) :
    let xStar₀ := uniqueMinimizer z₀
    let HPrev := hessianMat z₀ xPrev
    let HPrevInv := HPrev⁻¹
    let HStar₀ := hessianMat z₀ xStar₀
    let DPrev := Matrix.diagonal (fun i ↦ (matExp (symmWithDiag z₀ xPrev)) i i)
    let dx := fderiv ℝ (uniqueMinimizer (n := n)) z₀ Δz
    ‖tangentPredictor xPrev p - uniqueMinimizer (z₀ + Δz)‖ ≤
      ‖uniqueMinimizer (z₀ + Δz) - (xStar₀ + dx)‖ +
        ‖xPrev - xStar₀‖ +
        ‖HPrevInv *ᵥ ((HStar₀ - HPrev) *ᵥ dx)‖ +
        ‖HPrevInv *ᵥ (offDiagExpDeriv z₀ xStar₀ Δz - offDiagExpDeriv z₀ xPrev Δz)‖ +
        ‖HPrevInv *ᵥ (DPrev *ᵥ logDiagResidual z₀ xPrev)‖ +
        ‖HPrevInv *ᵥ r‖ := by
  intro xStar₀ HPrev HPrevInv HStar₀ DPrev dx
  have hH_det_unit : IsUnit HPrev.det :=
    isUnit_iff_ne_zero.mpr (posDef_hessianMat z₀ xPrev).det_pos.ne'
  have hH_mul : HPrevInv * HPrev = 1 := Matrix.nonsing_inv_mul _ hH_det_unit
  have heq_dx : HStar₀ *ᵥ dx = -offDiagExpDeriv z₀ xStar₀ Δz := by
    have h := congrFun (congrArg (fun L ↦ L Δz) (fderiv_uniqueMinimizer_equation z₀))
    simpa [xStar₀, HStar₀, dx] using funext h
  have hp_sub : HPrev *ᵥ (p - dx) =
      (HStar₀ - HPrev) *ᵥ dx +
        (offDiagExpDeriv z₀ xStar₀ Δz - offDiagExpDeriv z₀ xPrev Δz) -
        DPrev *ᵥ logDiagResidual z₀ xPrev + r := by
    rw [Matrix.mulVec_sub, hp, Matrix.sub_mulVec, heq_dx]
    abel
  have hp_eq : p - dx =
      HPrevInv *ᵥ ((HStar₀ - HPrev) *ᵥ dx) +
        HPrevInv *ᵥ (offDiagExpDeriv z₀ xStar₀ Δz - offDiagExpDeriv z₀ xPrev Δz) -
        HPrevInv *ᵥ (DPrev *ᵥ logDiagResidual z₀ xPrev) +
        HPrevInv *ᵥ r := by
    calc p - dx = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ (p - dx) := by simp
      _ = (HPrevInv * HPrev) *ᵥ (p - dx) := by rw [hH_mul]
      _ = HPrevInv *ᵥ (HPrev *ᵥ (p - dx)) := by rw [Matrix.mulVec_mulVec]
      _ = HPrevInv *ᵥ ((HStar₀ - HPrev) *ᵥ dx +
          (offDiagExpDeriv z₀ xStar₀ Δz - offDiagExpDeriv z₀ xPrev Δz) -
          DPrev *ᵥ logDiagResidual z₀ xPrev + r) := by rw [hp_sub]
      _ = _ := by simp only [Matrix.mulVec_add, Matrix.mulVec_sub]
  have hsplit : tangentPredictor xPrev p - uniqueMinimizer (z₀ + Δz) =
      -(uniqueMinimizer (z₀ + Δz) - (xStar₀ + dx)) + (xPrev - xStar₀) + (p - dx) := by
    rw [tangentPredictor_def]
    abel
  rw [hsplit]
  have h1 := norm_add_le (-(uniqueMinimizer (z₀ + Δz) - (xStar₀ + dx)) + (xPrev - xStar₀)) (p - dx)
  have h2 := norm_add_le (-(uniqueMinimizer (z₀ + Δz) - (xStar₀ + dx))) (xPrev - xStar₀)
  rw [norm_neg] at h2
  have h3 : ‖p - dx‖ ≤
      ‖HPrevInv *ᵥ ((HStar₀ - HPrev) *ᵥ dx)‖ +
        ‖HPrevInv *ᵥ (offDiagExpDeriv z₀ xStar₀ Δz - offDiagExpDeriv z₀ xPrev Δz)‖ +
        ‖HPrevInv *ᵥ (DPrev *ᵥ logDiagResidual z₀ xPrev)‖ +
        ‖HPrevInv *ᵥ r‖ := by
    rw [hp_eq]
    have ha := norm_add_le
      (HPrevInv *ᵥ ((HStar₀ - HPrev) *ᵥ dx) +
        HPrevInv *ᵥ (offDiagExpDeriv z₀ xStar₀ Δz - offDiagExpDeriv z₀ xPrev Δz) -
        HPrevInv *ᵥ (DPrev *ᵥ logDiagResidual z₀ xPrev)) (HPrevInv *ᵥ r)
    have hb := norm_sub_le
      (HPrevInv *ᵥ ((HStar₀ - HPrev) *ᵥ dx) +
        HPrevInv *ᵥ (offDiagExpDeriv z₀ xStar₀ Δz - offDiagExpDeriv z₀ xPrev Δz))
      (HPrevInv *ᵥ (DPrev *ᵥ logDiagResidual z₀ xPrev))
    have hc := norm_add_le
      (HPrevInv *ᵥ ((HStar₀ - HPrev) *ᵥ dx))
      (HPrevInv *ᵥ (offDiagExpDeriv z₀ xStar₀ Δz - offDiagExpDeriv z₀ xPrev Δz))
    linarith
  linarith

/-- Uniform operator-norm and Lipschitz bounds on a closed ball around $x^{\ast}(z_0)$ for
$H(x)^{-1}$, $D(x)$, $D(x)^{-1}$, $B(z_0, x)$, $H$, $B$, and $\ell$. -/
theorem tangentPredictor_local_bounds {n : ℕ}
    (z₀ : Fin (strictLowerDim n) → ℝ) {Rx : ℝ} (hRx : 0 < Rx) :
    let xStar₀ := uniqueMinimizer z₀
    ∃ M_Hinv M_D M_Dinv M_B L_H L_B L_ℓ : ℝ,
      0 ≤ M_Hinv ∧ 0 ≤ M_D ∧ 0 ≤ M_Dinv ∧ 0 ≤ M_B ∧
        0 ≤ L_H ∧ 0 ≤ L_B ∧ 0 ≤ L_ℓ ∧
      ∀ x ∈ Metric.closedBall xStar₀ Rx,
        ‖(Matrix.toLin' (hessianMat z₀ x)⁻¹).toContinuousLinearMap‖ ≤ M_Hinv ∧
        ‖(Matrix.toLin' (Matrix.diagonal (fun i ↦
          (matExp (symmWithDiag z₀ x)) i i))).toContinuousLinearMap‖ ≤ M_D ∧
        ‖(Matrix.toLin' (Matrix.diagonal (fun i ↦
          ((matExp (symmWithDiag z₀ x)) i i)⁻¹))).toContinuousLinearMap‖ ≤ M_Dinv ∧
        ‖offDiagExpDeriv z₀ x‖ ≤ M_B ∧
        ‖(Matrix.toLin' (hessianMat z₀ x - hessianMat z₀ xStar₀)).toContinuousLinearMap‖ ≤
          L_H * ‖x - xStar₀‖ ∧
        ‖offDiagExpDeriv z₀ x - offDiagExpDeriv z₀ xStar₀‖ ≤ L_B * ‖x - xStar₀‖ ∧
        ‖logDiagResidual z₀ x‖ ≤ L_ℓ * ‖x - xStar₀‖ := by
  intro xStar₀
  let F : (Fin (strictLowerDim n) → ℝ) × (Fin n → ℝ) → (Fin n → ℝ) :=
    fun p i ↦ (matExp (symmWithDiag p.1 p.2)) i i - 1
  have hF_cd : ContDiff ℝ ω F := by
    rw [contDiff_pi]
    intro i
    have hsub :
        (fun p : (Fin (strictLowerDim n) → ℝ) × (Fin n → ℝ) ↦ F p i) =
          (fun p ↦ diagEntryCLM i (NormedSpace.exp (symmWithDiagPairCLM n p))) - fun _ ↦ 1 := by
      ext p
      change (matExp (symmWithDiag p.1 p.2)) i i - 1 = _
      rw [matExp_def]
      rfl
    rw [hsub]
    exact ((diagEntryCLM i).contDiff.comp
      ((NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ω)).comp
        (symmWithDiagPairCLM n).contDiff)).sub contDiff_const
  have hF_cd2 : ContDiff ℝ 2 F := hF_cd.of_le le_top
  have hF_df_cd : ContDiff ℝ 1 (fderiv ℝ F) := hF_cd2.fderiv_right (by norm_num)
  have hF_df_diff : Differentiable ℝ (fderiv ℝ F) := hF_df_cd.differentiable (by norm_num)
  have hG_cd : ContDiff ℝ 2 (fun x ↦ F (z₀, x)) :=
    hF_cd2.comp (contDiff_const.prodMk contDiff_id)
  have hG_df_cd : ContDiff ℝ 1 (fderiv ℝ (fun x ↦ F (z₀, x))) :=
    hG_cd.fderiv_right (by norm_num)
  have hG_df_diff : Differentiable ℝ (fderiv ℝ (fun x ↦ F (z₀, x))) :=
    hG_df_cd.differentiable (by norm_num)
  have hH_eq : ∀ x : Fin n → ℝ,
      (Matrix.toLin' (hessianMat z₀ x)).toContinuousLinearMap =
        fderiv ℝ (fun y ↦ F (z₀, y)) x := by
    intro x
    exact (hasFDerivAt_gradVarObj z₀ x).fderiv.symm
  have hB_eq : ∀ x : Fin n → ℝ,
      offDiagExpDeriv z₀ x =
        (fderiv ℝ F (z₀, x)).comp (ContinuousLinearMap.inl ℝ _ _) := by
    intro x
    have hF_diff : HasFDerivAt F (fderiv ℝ F (z₀, x)) (z₀, x) :=
      (hF_cd2.differentiable (by norm_num)).differentiableAt.hasFDerivAt
    have hid : HasFDerivAt (fun z' : Fin (strictLowerDim n) → ℝ ↦ z')
        (ContinuousLinearMap.id ℝ _) z₀ := hasFDerivAt_id z₀
    have hF1 : HasFDerivAt (F ∘ fun z' ↦ (z', x)) (offDiagExpDeriv z₀ x) z₀ := by
      have hdiff_z : DifferentiableAt ℝ (fun z' i ↦ (matExp (symmWithDiag z' x)) i i) z₀ := by
        have h := (hF_cd2.differentiable (by norm_num)).differentiableAt.comp z₀
          (differentiableAt_id.prodMk (differentiableAt_const x))
        have heq : (fun z' i ↦ (matExp (symmWithDiag z' x)) i i) =
            fun z' ↦ F (z', x) + fun _ ↦ 1 := by
          ext z' i; simp [F]
        rw [heq]
        exact h.add (differentiableAt_const _)
      have heq2 : (F ∘ fun z' ↦ (z', x)) =
          fun z' ↦ (fun z'' i ↦ (matExp (symmWithDiag z'' x)) i i) z' - fun _ ↦ 1 := by
        ext z' i; rfl
      rw [heq2]
      simpa [offDiagExpDeriv] using
        hdiff_z.hasFDerivAt.sub (hasFDerivAt_const (fun _ : Fin n ↦ (1 : ℝ)) z₀)
    exact ((hF_diff.comp z₀ (hid.prodMk (hasFDerivAt_const x z₀))).unique hF1).symm
  have hH_cont : Continuous (fun x ↦ hessianMat z₀ x) := by
    refine continuous_matrix fun i j ↦ ?_
    have hcont : Continuous (fun x ↦ (fderiv ℝ (fun y ↦ F (z₀, y)) x (Pi.single j 1)) i) := by
      have h1 : Continuous (fun x ↦ fderiv ℝ (fun y ↦ F (z₀, y)) x) := hG_df_cd.continuous
      exact (continuous_apply i).comp ((ContinuousLinearMap.apply ℝ (Fin n → ℝ)
        (Pi.single j 1)).continuous.comp h1)
    convert hcont using 1
    ext x
    rw [← hH_eq x]
    simp [Matrix.mulVec_single]
  have hHinv_cont : Continuous (fun x ↦ (hessianMat z₀ x)⁻¹) := by
    refine continuous_matrix fun i j ↦ ?_
    have hdet_ne : ∀ x : Fin n → ℝ, (hessianMat z₀ x).det ≠ 0 := fun x ↦
      (posDef_hessianMat z₀ x).det_pos.ne'
    have hdet_cont : Continuous (fun x ↦ (hessianMat z₀ x).det) :=
      Continuous.matrix_det hH_cont
    have hadj_cont : Continuous (fun x ↦ (hessianMat z₀ x).adjugate i j) := by
      have ha : Continuous (fun x ↦ (hessianMat z₀ x).adjugate) :=
        Continuous.matrix_adjugate hH_cont
      exact (continuous_apply j).comp ((continuous_apply i).comp ha)
    have heq : (fun x ↦ (hessianMat z₀ x)⁻¹ i j) =
        fun x ↦ (hessianMat z₀ x).det⁻¹ * (hessianMat z₀ x).adjugate i j := by
      ext x
      rw [Matrix.inv_def, Ring.inverse_eq_inv]
      simp [smul_eq_mul]
    rw [heq]
    exact (hdet_cont.inv₀ hdet_ne).mul hadj_cont
  have hD_entry_cont : ∀ i : Fin n, Continuous (fun x ↦ (matExp (symmWithDiag z₀ x)) i i) := by
    intro i
    have hcontF : Continuous (fun x ↦ F (z₀, x)) :=
      hF_cd2.continuous.comp (continuous_const.prodMk continuous_id)
    have hcontFi := (continuous_apply i).comp hcontF
    have heq : (fun x ↦ (matExp (symmWithDiag z₀ x)) i i) = fun x ↦ F (z₀, x) i + 1 := by
      ext x; simp [F]
    rw [heq]
    exact hcontFi.add continuous_const
  have hD_pos : ∀ x : Fin n → ℝ, ∀ i : Fin n, (matExp (symmWithDiag z₀ x)) i i ≠ 0 :=
    fun x i ↦ (matExp_diag_pos (isSymm_symmWithDiag z₀ x) i).ne'
  have opNorm_toLin_le_sum_abs : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      ‖(Matrix.toLin' M).toContinuousLinearMap‖ ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j| := by
    intro M
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun _ _ ↦
      Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun v ↦ ?_
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    change |(M *ᵥ v) i| ≤ (∑ i' : Fin n, ∑ j : Fin n, |M i' j|) * ‖v‖
    calc
      |(M *ᵥ v) i| = |∑ j : Fin n, M i j * v j| := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : Fin n, |M i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin n, |M i j| * |v j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : Fin n, |M i j| * ‖v‖ := by
          refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          simpa [Real.norm_eq_abs] using norm_le_pi_norm v j
      _ = (∑ j : Fin n, |M i j|) * ‖v‖ := (Finset.sum_mul _ _ _).symm
      _ ≤ (∑ i' : Fin n, ∑ j : Fin n, |M i' j|) * ‖v‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg v)
          exact Finset.single_le_sum (f := fun i' : Fin n ↦ ∑ j : Fin n, |M i' j|)
            (fun i' _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
  have hK_compact : IsCompact (Metric.closedBall xStar₀ Rx) := isCompact_closedBall xStar₀ Rx
  obtain ⟨M_Hinv, hM_Hinv⟩ := hK_compact.exists_bound_of_continuousOn
    (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      ((continuous_apply j).comp ((continuous_apply i).comp hHinv_cont)).abs).continuousOn
  obtain ⟨M_D, hM_D⟩ := hK_compact.exists_bound_of_continuousOn
    (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (by
        by_cases hij : i = j
        · subst hij; simpa using (hD_entry_cont i).abs
        · simp only [Matrix.diagonal_apply, hij, ↓reduceIte, abs_zero]
          exact continuous_const :
          Continuous (fun x ↦
            |(Matrix.diagonal (fun k ↦ (matExp (symmWithDiag z₀ x)) k k)) i j|))).continuousOn
  obtain ⟨M_Dinv, hM_Dinv⟩ := hK_compact.exists_bound_of_continuousOn
    (continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦
      (by
        by_cases hij : i = j
        · subst hij; simpa using ((hD_entry_cont i).inv₀ (fun x ↦ hD_pos x i)).abs
        · simp only [Matrix.diagonal_apply, hij, ↓reduceIte, abs_zero]
          exact continuous_const :
          Continuous (fun x ↦
            |(Matrix.diagonal (fun k ↦ ((matExp (symmWithDiag z₀ x)) k k)⁻¹)) i j|))).continuousOn
  have hB_cont : Continuous (fun x ↦ offDiagExpDeriv z₀ x) := by
    have h1 : Continuous (fun x ↦ (fderiv ℝ F (z₀, x)).comp
        (ContinuousLinearMap.inl ℝ (Fin (strictLowerDim n) → ℝ) (Fin n → ℝ))) :=
      ((ContinuousLinearMap.compL ℝ (Fin (strictLowerDim n) → ℝ)
        ((Fin (strictLowerDim n) → ℝ) × (Fin n → ℝ)) (Fin n → ℝ)).flip
        (ContinuousLinearMap.inl ℝ (Fin (strictLowerDim n) → ℝ) (Fin n → ℝ))).continuous.comp
        (hF_df_cd.continuous.comp (continuous_const.prodMk continuous_id))
    simpa only [hB_eq] using h1
  obtain ⟨M_B, hM_B⟩ := hK_compact.exists_bound_of_continuousOn hB_cont.continuousOn
  have hG_d2_cont : Continuous (fderiv ℝ (fderiv ℝ (fun x ↦ F (z₀, x)))) :=
    hG_df_cd.continuous_fderiv (by norm_num)
  obtain ⟨L_H, hL_H⟩ := hK_compact.exists_bound_of_continuousOn hG_d2_cont.continuousOn
  obtain ⟨L_F, hL_F⟩ := (isCompact_closedBall (z₀, xStar₀) Rx).exists_bound_of_continuousOn
    (hF_df_cd.continuous_fderiv (by norm_num)).continuousOn
  have hJ_cont : Continuous (fun x ↦ ∑ i : Fin n, ∑ j : Fin n, |logResidualJacobian z₀ x i j|) := by
    refine continuous_finsetSum _ fun i _ ↦ continuous_finsetSum _ fun j _ ↦ ?_
    have hlog_eq : ∀ x : Fin n → ℝ,
        logResidualJacobian z₀ x i j =
          ((matExp (symmWithDiag z₀ x)) i i)⁻¹ * hessianMat z₀ x i j := by
      intro x
      rw [logResidualJacobian_apply, exp_logDiagResidual_apply]
    simp_rw [hlog_eq]
    have hHij_cont : Continuous (fun x ↦ hessianMat z₀ x i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp hH_cont)
    exact (((hD_entry_cont i).inv₀ (fun x ↦ hD_pos x i)).mul hHij_cont).abs
  obtain ⟨L_ℓ, hL_ℓ⟩ := hK_compact.exists_bound_of_continuousOn hJ_cont.continuousOn
  refine ⟨max M_Hinv 0, max M_D 0, max M_Dinv 0, max M_B 0,
    max L_H 0, max L_F 0, max L_ℓ 0,
    le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _,
    le_max_right _ _, le_max_right _ _, le_max_right _ _, fun x hx ↦ ?_⟩
  have hnorm_le_max : ∀ {a b : ℝ}, ‖a‖ ≤ b → a ≤ max b 0 := fun {a b} h ↦
    (le_abs_self a).trans (h.trans (le_max_left b 0))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (opNorm_toLin_le_sum_abs (hessianMat z₀ x)⁻¹).trans (hnorm_le_max (hM_Hinv x hx))
  · exact (opNorm_toLin_le_sum_abs _).trans (hnorm_le_max (hM_D x hx))
  · exact (opNorm_toLin_le_sum_abs _).trans (hnorm_le_max (hM_Dinv x hx))
  · exact (hM_B x hx).trans (le_max_left M_B 0)
  · have hsub :
        (Matrix.toLin' (hessianMat z₀ x - hessianMat z₀ xStar₀)).toContinuousLinearMap =
          fderiv ℝ (fun y ↦ F (z₀, y)) x - fderiv ℝ (fun y ↦ F (z₀, y)) xStar₀ := by
      ext u i
      simp [← hH_eq]
    rw [hsub]
    have hmv := (convex_closedBall xStar₀ Rx).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ ↦ hG_df_diff.differentiableAt)
      (fun u hu ↦ (hL_H u hu).trans (le_max_left L_H 0))
      (Metric.mem_closedBall_self hRx.le) hx
    simpa [dist_eq_norm] using hmv
  · have hsub : offDiagExpDeriv z₀ x - offDiagExpDeriv z₀ xStar₀ =
        (fderiv ℝ F (z₀, x) - fderiv ℝ F (z₀, xStar₀)).comp
          (ContinuousLinearMap.inl ℝ (Fin (strictLowerDim n) → ℝ) (Fin n → ℝ)) := by
      ext Δz i
      simp [hB_eq]
    rw [hsub]
    have hcomp_le :
        ‖(fderiv ℝ F (z₀, x) - fderiv ℝ F (z₀, xStar₀)).comp
            (ContinuousLinearMap.inl ℝ (Fin (strictLowerDim n) → ℝ) (Fin n → ℝ))‖ ≤
          ‖fderiv ℝ F (z₀, x) - fderiv ℝ F (z₀, xStar₀)‖ *
            ‖ContinuousLinearMap.inl ℝ (Fin (strictLowerDim n) → ℝ) (Fin n → ℝ)‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have hinl_le :
        ‖ContinuousLinearMap.inl ℝ (Fin (strictLowerDim n) → ℝ) (Fin n → ℝ)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
      simp [one_mul, Prod.norm_def]
    have hp_mem : (z₀, x) ∈ Metric.closedBall (z₀, xStar₀) Rx := by
      rw [Metric.mem_closedBall, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
      simpa [Metric.mem_closedBall] using hx
    have hmv := (convex_closedBall (z₀, xStar₀) Rx).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ ↦ hF_df_diff.differentiableAt)
      (fun p hp ↦ (hL_F p hp).trans (le_max_left L_F 0))
      (Metric.mem_closedBall_self hRx.le) hp_mem
    have hdist : dist (z₀, x) (z₀, xStar₀) = ‖x - xStar₀‖ := by
      rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, dist_eq_norm]
    calc
      ‖(fderiv ℝ F (z₀, x) - fderiv ℝ F (z₀, xStar₀)).comp
          (ContinuousLinearMap.inl ℝ (Fin (strictLowerDim n) → ℝ) (Fin n → ℝ))‖
          ≤ ‖fderiv ℝ F (z₀, x) - fderiv ℝ F (z₀, xStar₀)‖ * 1 :=
          hcomp_le.trans (mul_le_mul_of_nonneg_left hinl_le (norm_nonneg _))
      _ = ‖fderiv ℝ F (z₀, x) - fderiv ℝ F (z₀, xStar₀)‖ := mul_one _
      _ ≤ max L_F 0 * dist (z₀, x) (z₀, xStar₀) := hmv
      _ = max L_F 0 * ‖x - xStar₀‖ := by rw [hdist]
  · have hℓ_star : logDiagResidual z₀ xStar₀ = 0 :=
      (logDiagResidual_eq_zero_iff z₀ xStar₀).mpr (uniqueMinimizer_spec z₀)
    have hmv := (convex_closedBall xStar₀ Rx).norm_image_sub_le_of_norm_fderiv_le
      (fun u _ ↦ (hasFDerivAt_logDiagResidual z₀ u).differentiableAt)
      (fun u hu ↦ by
        rw [(hasFDerivAt_logDiagResidual z₀ u).fderiv]
        exact (opNorm_toLin_le_sum_abs (logResidualJacobian z₀ u)).trans
          (hnorm_le_max (hL_ℓ u hu)))
      (Metric.mem_closedBall_self hRx.le) hx
    simpa [hℓ_star, dist_eq_norm] using hmv

/-- Tangent predictor error bound from a general multiplier `Kr` on `ηp * ‖rhs‖`. -/
theorem tangentPredictor_error_of_res_mul {n : ℕ}
    (z₀ : Fin (strictLowerDim n) → ℝ) {Rx Rz Kr : ℝ} (hRx : 0 < Rx) (hRz : 0 < Rz)
    (hKr : 0 ≤ Kr) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (xPrev p r : Fin n → ℝ) (Δz : Fin (strictLowerDim n) → ℝ) (ηp : ℝ),
        ‖xPrev - uniqueMinimizer z₀‖ ≤ Rx →
        ‖Δz‖ ≤ Rz →
        0 ≤ ηp → ηp ≤ 1 →
        let D := Matrix.diagonal (fun i ↦ (matExp (symmWithDiag z₀ xPrev)) i i)
        let rhs := -(offDiagExpDeriv z₀ xPrev Δz + D *ᵥ logDiagResidual z₀ xPrev)
        hessianMat z₀ xPrev *ᵥ p = rhs + r →
        ‖r‖ ≤ Kr * ηp * ‖rhs‖ →
        ‖tangentPredictor xPrev p - uniqueMinimizer (z₀ + Δz)‖ ≤
          C * (‖Δz‖ ^ 2 + ‖xPrev - uniqueMinimizer z₀‖ + ηp * ‖Δz‖) := by
  obtain ⟨Ct, _, hTaylor⟩ := uniqueMinimizer_taylor_bound z₀ hRz
  obtain ⟨M_Hinv, M_D, _, M_B, L_H, L_B, L_ℓ,
    hM_Hinv_nn, hM_D_nn, _, hM_B_nn, hL_H_nn, hL_B_nn, hL_ℓ_nn, hlocal⟩ :=
    tangentPredictor_local_bounds z₀ hRx
  let J := ‖fderiv ℝ (uniqueMinimizer (n := n)) z₀‖
  let C : ℝ := max Ct 1 +
    M_Hinv * (L_H * J * Rz + L_B * Rz + M_D * L_ℓ + Kr * M_B + Kr * M_D * L_ℓ)
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, ?_⟩
  intro xPrev p r Δz ηp hxPrev hΔz hη0 hη1 D rhs hp hr
  have hx_mem : xPrev ∈ Metric.closedBall (uniqueMinimizer z₀) Rx := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hxPrev
  obtain ⟨hHinv, hD, _, hB, hLH, hLB, hLℓ⟩ := hlocal xPrev hx_mem
  have hdecomp := tangentPredictor_firstOrder_decomp z₀ Δz xPrev p r hp
  let xStar₀ := uniqueMinimizer z₀
  let HPrevInv := (hessianMat z₀ xPrev)⁻¹
  let dx := fderiv ℝ (uniqueMinimizer (n := n)) z₀ Δz
  have h1 : ‖uniqueMinimizer (z₀ + Δz) - (xStar₀ + dx)‖ ≤ Ct * ‖Δz‖ ^ 2 := by
    have h := hTaylor Δz hΔz
    rwa [show uniqueMinimizer (z₀ + Δz) - xStar₀ - dx =
      uniqueMinimizer (z₀ + Δz) - (xStar₀ + dx) by abel] at h
  have hHinv_le : ∀ w : Fin n → ℝ, ‖HPrevInv *ᵥ w‖ ≤ M_Hinv * ‖w‖ := fun w ↦
    ((Matrix.toLin' HPrevInv).toContinuousLinearMap.le_opNorm w).trans
      (mul_le_mul_of_nonneg_right hHinv (norm_nonneg w))
  have h2 : ‖HPrevInv *ᵥ ((hessianMat z₀ xStar₀ - hessianMat z₀ xPrev) *ᵥ dx)‖ ≤
      M_Hinv * (L_H * J * Rz) * ‖xPrev - xStar₀‖ := by
    have hdx_le : ‖dx‖ ≤ J * ‖Δz‖ := (fderiv ℝ (uniqueMinimizer (n := n)) z₀).le_opNorm Δz
    have hb : ‖(hessianMat z₀ xStar₀ - hessianMat z₀ xPrev) *ᵥ dx‖ ≤
        L_H * J * Rz * ‖xPrev - xStar₀‖ := by
      have hneg : hessianMat z₀ xStar₀ - hessianMat z₀ xPrev =
          -(hessianMat z₀ xPrev - hessianMat z₀ xStar₀) := by abel
      rw [hneg, Matrix.neg_mulVec, norm_neg]
      have hop :
          ‖(hessianMat z₀ xPrev - hessianMat z₀ xStar₀) *ᵥ dx‖ ≤
            ‖(Matrix.toLin' (hessianMat z₀ xPrev - hessianMat z₀ xStar₀)).toContinuousLinearMap‖ *
              ‖dx‖ :=
        (Matrix.toLin' (hessianMat z₀ xPrev - hessianMat z₀ xStar₀)).toContinuousLinearMap.le_opNorm
          dx
      calc
        ‖(hessianMat z₀ xPrev - hessianMat z₀ xStar₀) *ᵥ dx‖
            ≤ L_H * ‖xPrev - xStar₀‖ * ‖dx‖ :=
          hop.trans (mul_le_mul_of_nonneg_right hLH (norm_nonneg dx))
        _ ≤ L_H * ‖xPrev - xStar₀‖ * (J * Rz) := by
          gcongr; exact hdx_le.trans (mul_le_mul_of_nonneg_left hΔz (norm_nonneg _))
        _ = L_H * J * Rz * ‖xPrev - xStar₀‖ := by ring
    exact (hHinv_le _).trans ((mul_le_mul_of_nonneg_left hb hM_Hinv_nn).trans_eq (by ring))
  have h3 : ‖HPrevInv *ᵥ (offDiagExpDeriv z₀ xStar₀ Δz - offDiagExpDeriv z₀ xPrev Δz)‖ ≤
      M_Hinv * (L_B * Rz) * ‖xPrev - xStar₀‖ := by
    have hb : ‖offDiagExpDeriv z₀ xStar₀ Δz - offDiagExpDeriv z₀ xPrev Δz‖ ≤
        L_B * Rz * ‖xPrev - xStar₀‖ := by
      have hsub : offDiagExpDeriv z₀ xStar₀ Δz - offDiagExpDeriv z₀ xPrev Δz =
          -((offDiagExpDeriv z₀ xPrev - offDiagExpDeriv z₀ xStar₀) Δz) := by
        simp [sub_eq_add_neg]
      rw [hsub, norm_neg]
      calc
        ‖(offDiagExpDeriv z₀ xPrev - offDiagExpDeriv z₀ xStar₀) Δz‖
            ≤ L_B * ‖xPrev - xStar₀‖ * ‖Δz‖ :=
          ((offDiagExpDeriv z₀ xPrev - offDiagExpDeriv z₀ xStar₀).le_opNorm Δz).trans
            (mul_le_mul_of_nonneg_right hLB (norm_nonneg Δz))
        _ ≤ L_B * ‖xPrev - xStar₀‖ * Rz := by gcongr
        _ = L_B * Rz * ‖xPrev - xStar₀‖ := by ring
    exact (hHinv_le _).trans ((mul_le_mul_of_nonneg_left hb hM_Hinv_nn).trans_eq (by ring))
  have hDℓ_le : ‖D *ᵥ logDiagResidual z₀ xPrev‖ ≤ M_D * L_ℓ * ‖xPrev - xStar₀‖ := by
    calc
      ‖D *ᵥ logDiagResidual z₀ xPrev‖ ≤ M_D * ‖logDiagResidual z₀ xPrev‖ :=
        ((Matrix.toLin' D).toContinuousLinearMap.le_opNorm _).trans
          (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
      _ ≤ M_D * (L_ℓ * ‖xPrev - xStar₀‖) := mul_le_mul_of_nonneg_left hLℓ hM_D_nn
      _ = M_D * L_ℓ * ‖xPrev - xStar₀‖ := by ring
  have h4 : ‖HPrevInv *ᵥ (D *ᵥ logDiagResidual z₀ xPrev)‖ ≤
      M_Hinv * (M_D * L_ℓ) * ‖xPrev - xStar₀‖ :=
    (hHinv_le _).trans ((mul_le_mul_of_nonneg_left hDℓ_le hM_Hinv_nn).trans_eq (by ring))
  have hrhs_le : ‖rhs‖ ≤ M_B * ‖Δz‖ + M_D * L_ℓ * ‖xPrev - xStar₀‖ := by
    dsimp only [rhs]
    rw [norm_neg]
    have hsum := norm_add_le (offDiagExpDeriv z₀ xPrev Δz) (D *ᵥ logDiagResidual z₀ xPrev)
    have hB_le : ‖offDiagExpDeriv z₀ xPrev Δz‖ ≤ M_B * ‖Δz‖ :=
      ((offDiagExpDeriv z₀ xPrev).le_opNorm Δz).trans
        (mul_le_mul_of_nonneg_right hB (norm_nonneg Δz))
    linarith
  have h5 : ‖HPrevInv *ᵥ r‖ ≤
      M_Hinv * (Kr * M_B) * (ηp * ‖Δz‖) + M_Hinv * (Kr * M_D * L_ℓ) * ‖xPrev - xStar₀‖ := by
    have hb : ‖r‖ ≤ Kr * M_B * (ηp * ‖Δz‖) + Kr * M_D * L_ℓ * ‖xPrev - xStar₀‖ := by
      have h1' : ‖r‖ ≤ Kr * ηp * (M_B * ‖Δz‖ + M_D * L_ℓ * ‖xPrev - xStar₀‖) :=
        hr.trans (mul_le_mul_of_nonneg_left hrhs_le (mul_nonneg hKr hη0))
      have hη_le : Kr * ηp * (M_D * L_ℓ * ‖xPrev - xStar₀‖) ≤
          Kr * 1 * (M_D * L_ℓ * ‖xPrev - xStar₀‖) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη1 hKr) (by positivity)
      linarith
    exact (hHinv_le _).trans ((mul_le_mul_of_nonneg_left hb hM_Hinv_nn).trans_eq (by ring))
  have htotal :
      ‖tangentPredictor xPrev p - uniqueMinimizer (z₀ + Δz)‖ ≤
        Ct * ‖Δz‖ ^ 2 +
          (1 + M_Hinv * (L_H * J * Rz + L_B * Rz + M_D * L_ℓ + Kr * M_D * L_ℓ)) *
            ‖xPrev - xStar₀‖ +
          M_Hinv * (Kr * M_B) * (ηp * ‖Δz‖) := by
    dsimp only [xStar₀, HPrevInv, dx] at h1 h2 h3 h4 h5
    linarith
  refine htotal.trans ?_
  have hRz_nn : 0 ≤ Rz := hRz.le
  have hCt_le : Ct ≤ C := (le_max_left Ct 1).trans (le_add_of_nonneg_right (by positivity))
  have h1_le : 1 + M_Hinv * (L_H * J * Rz + L_B * Rz + M_D * L_ℓ + Kr * M_D * L_ℓ) ≤ C := by
    have : (1 : ℝ) ≤ max Ct 1 := le_max_right Ct 1
    have hmul :
        M_Hinv * (L_H * J * Rz + L_B * Rz + M_D * L_ℓ + Kr * M_D * L_ℓ) ≤
          M_Hinv * (L_H * J * Rz + L_B * Rz + M_D * L_ℓ + Kr * M_B + Kr * M_D * L_ℓ) :=
      mul_le_mul_of_nonneg_left (by linarith [mul_nonneg hKr hM_B_nn]) hM_Hinv_nn
    dsimp only [C]; linarith
  have hMB_le : M_Hinv * (Kr * M_B) ≤ C := by
    have hnn : 0 ≤ L_H * J * Rz + L_B * Rz + M_D * L_ℓ + Kr * M_D * L_ℓ := by positivity
    have hmul :
        M_Hinv * (Kr * M_B) ≤
          M_Hinv * (L_H * J * Rz + L_B * Rz + M_D * L_ℓ + Kr * M_B + Kr * M_D * L_ℓ) :=
      mul_le_mul_of_nonneg_left (by linarith) hM_Hinv_nn
    have : (0 : ℝ) ≤ max Ct 1 := by positivity
    dsimp only [C]; linarith
  calc
    Ct * ‖Δz‖ ^ 2 +
        (1 + M_Hinv * (L_H * J * Rz + L_B * Rz + M_D * L_ℓ + Kr * M_D * L_ℓ)) *
          ‖xPrev - xStar₀‖ +
        M_Hinv * (Kr * M_B) * (ηp * ‖Δz‖)
      ≤ C * ‖Δz‖ ^ 2 + C * ‖xPrev - xStar₀‖ + C * (ηp * ‖Δz‖) := by gcongr
    _ = C * (‖Δz‖ ^ 2 + ‖xPrev - uniqueMinimizer z₀‖ + ηp * ‖Δz‖) := by
        dsimp only [xStar₀]; ring

end Papers.arxiv_2609_19028
