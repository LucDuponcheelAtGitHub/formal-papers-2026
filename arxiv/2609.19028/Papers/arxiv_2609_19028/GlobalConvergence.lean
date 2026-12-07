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
public import Papers.arxiv_2609_19028.TangentPredictor

import Papers.arxiv_2609_19028.SpectralBounds
import Papers.arxiv_2609_19028.AlgorithmProperties
import Papers.arxiv_2609_19028.QuadratureAndVariants
import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Normed.Algebra.MatrixExponential

/-!
# Global Convergence, Tangent Predictor, and Log-Determinant Identity

Formalizes the global convergence theorems, tangent-space predictor equation, log-determinant
identity, and non-descent example from Sections 4, 5, 6, and S5 of the source paper:

1. **Global convergence of GFT-FP**: the fixed-point iteration $x_{k+1} = x_k - \ell(x_k)$
   converges to $x^{\ast}(z)$ from every starting point $x_0 \in \mathbb{R}^n$.
2. **Global convergence of safeguarded acceleration**: for any $\theta \in (0, 1]$ and any
   sequence of trial points $(y_k)$, the safeguarded scheme accepting $y_k$ when
   $f(y_k) \le f(x_k) - \theta V(x_k)$ and taking $x_k - \ell(x_k)$ otherwise converges to
   $x^{\ast}(z)$ from every $x_0$, and near $x^{\ast}(z)$ the quadratic full-Newton decrease
   dominates $\frac{1}{2}\|\ell\|^2$ while $V(x) = \frac{1}{2}\|\ell(x)\|^2 + O(\|\ell(x)\|^3)$.
3. **Tangent predictor equation and error bound**: differentiating
   $\mathrm{diag}(e^{A[x^{\ast}(z); z]}) = \mathbf{1}$ yields
   $H^{\ast} \, \mathrm{D}x^{\ast}(z)(\Delta z) = -B(z) \, \Delta z$, and the one-step tangent
   predictor $\hat{x}_t = x_{t-1} + p$ solving
   $H(x_{t-1}) p = -(B(z_0, x_{t-1}) \Delta z + D(x_{t-1})\ell(x_{t-1})) + r$ satisfies
   $\|\hat{x}_t - x^{\ast}(z_t)\| = O(\|\Delta z_t\|^2 + \tau + \eta_p \|\Delta z_t\|)$
   along with the $O(\|\Delta z\|^2)$ Taylor remainder for $x^{\ast}$.
4. **Log-determinant identity**:
   $\log \det \gamma^{-1}(z) = \mathrm{tr}(A[x^{\ast}(z); z]) = \mathbf{1}' x^{\ast}(z)$.
5. **Non-descent witness for $H \delta = -D \ell$**: explicit $3 \times 3$ symmetric matrix where
   the exact solution $\delta$ of $H(x)\delta = -D(x)\ell(x)$ has $g(x)' \delta > 0$.

## Main declarations

- `gftFixedPointStep`, `gftFixedPointSeq`, `gftFixedPointSeq_tendsto`: global convergence of
  GFT-FP from any starting point.
- `safeguardedStep`, `safeguardedSeq`, `varObj_safeguardedStep_le`, `safeguardedSeq_tendsto`:
  global convergence of $\theta$-safeguarded acceleration.
- `newton_quad_decrease_ge_of_le_one`, `newton_model_decrease_ge_half_normSq`,
  `abs_exp_sub_one_sub_self_sub_half_sq_le`: quadratic Newton decrease and Taylor expansion of $V$.
- `offDiagExpDeriv`, `offDiagExpDeriv_eq_daleckiiKrein`, `fderiv_uniqueMinimizer_equation`,
  `uniqueMinimizer_taylor_isBigO`, `uniqueMinimizer_taylor_isLittleO`, `tangentPredictor`,
  `tangentPredictor_firstOrder_decomp`, `tangentPredictor_firstOrder_error`,
  `tangentPredictor_firstOrder_error_precond`, `log_det_gftInv`: implicit differentiation of
  $x^{\ast}(z)$, $O(\|\Delta z\|^2)$ Taylor remainder, $O(h^2 + \tau + \eta_p h)$ tangent
  predictor error bound, and log-determinant identity.
- `exists_hessian_logResidual_nonDescent_fin3`: $3 \times 3$ non-descent witness for
  $H(x) \delta = -D(x) \ell(x)$.

## Source correspondence

- `arXiv:2609.19028v2`, Section 4 (lines 331–333 & 388–411):
  `gftFixedPointSeq_tendsto`, `safeguardedSeq_tendsto`, `newton_model_decrease_ge_half_normSq`,
  `exists_hessian_logResidual_nonDescent_fin3`.
- `arXiv:2609.19028v2`, Section 5 (lines 599–615):
  `offDiagExpDeriv_eq_daleckiiKrein`, `tangentPredictor`, `tangentPredictor_firstOrder_decomp`,
  `tangentPredictor_firstOrder_error`, `tangentPredictor_firstOrder_error_precond`,
  `uniqueMinimizer_taylor_isBigO`.
- `arXiv:2609.19028v2`, Section 6 (lines 845–859):
  `offDiagExpDeriv`, `fderiv_uniqueMinimizer_equation`, `log_det_gftInv`.
- `arXiv:2609.19028v2`, Section S5 (lines 1207–1252):
  `exists_hessian_logResidual_nonDescent_fin3`, `safeguardedSeq_tendsto`,
  `abs_exp_sub_one_sub_self_sub_half_sq_le`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_19028

open scoped Matrix MatrixOrder Topology ContDiff Matrix.Norms.L2Operator
open Filter

attribute [local simp] CorrMat.diag_eq_one
/-! ### Global Convergence of GFT-FP and Safeguarded Acceleration -/

section GlobalConvergence

/-- The fixed-point step $T(x) = x - \ell(x)$. -/
@[expose] def gftFixedPointStep {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  x - logDiagResidual z x

theorem gftFixedPointStep_def {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    gftFixedPointStep z x = x - logDiagResidual z x :=
  rfl

/-- Sequence of iterates $x_{k+1} = x_k - \ell(x_k)$ generated by GFT-FP. -/
@[expose] def gftFixedPointSeq {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x₀ : Fin n → ℝ) :
    ℕ → Fin n → ℝ
  | 0 => x₀
  | k + 1 => gftFixedPointStep z (gftFixedPointSeq z x₀ k)

@[simp] theorem gftFixedPointSeq_zero {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x₀ : Fin n → ℝ) :
    gftFixedPointSeq z x₀ 0 = x₀ :=
  rfl

@[simp] theorem gftFixedPointSeq_succ {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x₀ : Fin n → ℝ) (k : ℕ) :
    gftFixedPointSeq z x₀ (k + 1) = gftFixedPointStep z (gftFixedPointSeq z x₀ k) :=
  rfl

/-- Safeguarded acceleration update: takes trial point $y$ when
$f(y) \le f(x) - \theta V(x)$, and falls back to the fixed-point step $x - \ell(x)$ otherwise. -/
@[expose] def safeguardedStep {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (θ : ℝ)
    (x y : Fin n → ℝ) : Fin n → ℝ :=
  if varObj z y ≤ varObj z x - θ * descentLyapunov z x then y else gftFixedPointStep z x

theorem safeguardedStep_def {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (θ : ℝ)
    (x y : Fin n → ℝ) :
    safeguardedStep z θ x y =
      if varObj z y ≤ varObj z x - θ * descentLyapunov z x then y else gftFixedPointStep z x :=
  rfl

/-- Sequence of iterates produced by $\theta$-safeguarded acceleration with trial points
$(y_k)$. -/
@[expose] def safeguardedSeq {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (θ : ℝ)
    (y : ℕ → Fin n → ℝ) (x₀ : Fin n → ℝ) : ℕ → Fin n → ℝ
  | 0 => x₀
  | k + 1 => safeguardedStep z θ (safeguardedSeq z θ y x₀ k) (y k)

@[simp] theorem safeguardedSeq_zero {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (θ : ℝ)
    (y : ℕ → Fin n → ℝ) (x₀ : Fin n → ℝ) :
    safeguardedSeq z θ y x₀ 0 = x₀ :=
  rfl

@[simp] theorem safeguardedSeq_succ {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (θ : ℝ)
    (y : ℕ → Fin n → ℝ) (x₀ : Fin n → ℝ) (k : ℕ) :
    safeguardedSeq z θ y x₀ (k + 1) = safeguardedStep z θ (safeguardedSeq z θ y x₀ k) (y k) :=
  rfl

/-- Every step of $\theta$-safeguarded acceleration ($\theta \le 1$) decreases the objective $f$
by at least $\theta V(x)$. -/
theorem varObj_safeguardedStep_le {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) {θ : ℝ} (hθ : θ ≤ 1)
    (x y : Fin n → ℝ) :
    varObj z (safeguardedStep z θ x y) ≤ varObj z x - θ * descentLyapunov z x := by
  rw [safeguardedStep_def]
  split_ifs with h
  · exact h
  · have hfp := varObj_fixedPoint_descent z x
    have hV := descentLyapunov_nonneg z x
    have hθV : θ * descentLyapunov z x ≤ 1 * descentLyapunov z x :=
      mul_le_mul_of_nonneg_right hθ hV
    rw [gftFixedPointStep_def]
    linarith

private lemma continuous_sum_finset_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert a s' ha ih =>
    have h1 : Continuous (f a) := hf a (Finset.mem_insert_self a s')
    have h2 : Continuous (fun x ↦ ∑ i ∈ s', f i x) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp only [Finset.sum_insert ha]
    exact h1.add h2

private def symmWithDiagPairCLM (n : ℕ) :
    ((Fin (strictLowerDim n) → ℝ) × (Fin n → ℝ)) →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (symmWithDiagLinearMap n).toContinuousLinearMap

private def diagEntryCLM {n : ℕ} (i : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  ((LinearMap.proj i : (Fin n → ℝ) →ₗ[ℝ] ℝ).comp
    (LinearMap.proj i : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n → ℝ))).toContinuousLinearMap

private theorem continuous_logDiagResidual {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) :
    Continuous (logDiagResidual z) := by
  refine continuous_pi fun i ↦ Continuous.log ?_ (fun x ↦ ?_)
  · have hfun :
        (fun x : Fin n → ℝ ↦ (matExp (symmWithDiag z x)) i i) =
          fun x ↦ diagEntryCLM i (NormedSpace.exp (symmWithDiagPairCLM n (z, x))) := by
      ext x
      rw [matExp_def]
      rfl
    rw [hfun]
    have h1 : ContDiff ℝ ω (fun x : Fin n → ℝ ↦ symmWithDiagPairCLM n (z, x)) :=
      (symmWithDiagPairCLM n).contDiff.comp (contDiff_const.prodMk contDiff_id)
    have h2 : ContDiff ℝ ω (fun x : Fin n → ℝ ↦ NormedSpace.exp (symmWithDiagPairCLM n (z, x))) :=
      (NormedSpace.contDiff_exp (𝕂 := ℝ) (k := ω)).comp h1
    have hcd :
        ContDiff ℝ ω
          (fun x : Fin n → ℝ ↦
            diagEntryCLM i (NormedSpace.exp (symmWithDiagPairCLM n (z, x)))) :=
      (diagEntryCLM i).contDiff.comp h2
    exact hcd.continuous
  · exact ne_of_gt (matExp_diag_pos (isSymm_symmWithDiag z x) i)

private theorem continuous_descentLyapunov {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) :
    Continuous (descentLyapunov z) := by
  have heq : descentLyapunov z =
      fun x ↦ ∑ i : Fin n, (Real.exp (logDiagResidual z x i) - 1 - logDiagResidual z x i) := by
    ext x
    exact descentLyapunov_def z x
  rw [heq]
  refine continuous_sum_finset_real Finset.univ _ fun i _ ↦ ?_
  have hℓ : Continuous (fun x ↦ logDiagResidual z x i) :=
    (continuous_apply i).comp (continuous_logDiagResidual z)
  exact ((Real.continuous_exp.comp hℓ).sub continuous_const).sub hℓ

private theorem varObj_uniqueMinimizer_le {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x : Fin n → ℝ) :
    varObj z (uniqueMinimizer z) ≤ varObj z x :=
  (isMinOn_uniqueMinimizer z) (Set.mem_univ x)

private theorem tendsto_zero_of_safeguarded_lyapunov {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (y : ℕ → Fin n → ℝ) (x₀ : Fin n → ℝ) :
    Tendsto (fun k ↦ descentLyapunov z (safeguardedSeq z θ y x₀ k)) atTop (𝓝 0) := by
  let x := safeguardedSeq z θ y x₀
  have hstep (k : ℕ) :
      θ * descentLyapunov z (x k) ≤ varObj z (x k) - varObj z (x (k + 1)) := by
    have h := varObj_safeguardedStep_le z hθ1 (x k) (y k)
    change varObj z (x (k + 1)) ≤ varObj z (x k) - θ * descentLyapunov z (x k) at h
    linarith
  have hpartial (N : ℕ) :
      ∑ k ∈ Finset.range N, θ * descentLyapunov z (x k) ≤
        varObj z x₀ - varObj z (uniqueMinimizer z) := by
    have htel : ∑ k ∈ Finset.range N, (varObj z (x k) - varObj z (x (k + 1))) =
        varObj z (x 0) - varObj z (x N) := by
      induction N with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm]
        ring
    calc
      ∑ k ∈ Finset.range N, θ * descentLyapunov z (x k)
          ≤ ∑ k ∈ Finset.range N, (varObj z (x k) - varObj z (x (k + 1))) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
      _ = varObj z (x 0) - varObj z (x N) := htel
      _ ≤ varObj z x₀ - varObj z (uniqueMinimizer z) := by
        have hmin := varObj_uniqueMinimizer_le z (x N)
        have h0 : x 0 = x₀ := safeguardedSeq_zero z θ y x₀
        rw [h0]
        linarith
  have hsumm : Summable (fun k ↦ θ * descentLyapunov z (x k)) :=
    summable_of_sum_range_le
      (fun k ↦ mul_nonneg (le_of_lt hθ0) (descentLyapunov_nonneg _ _))
      (fun N ↦ hpartial N)
  have ht0 := hsumm.tendsto_atTop_zero
  have hdiv : (fun k ↦ descentLyapunov z (x k)) =
      fun k ↦ θ⁻¹ * (θ * descentLyapunov z (x k)) := by
    ext k
    field_simp [ne_of_gt hθ0]
  rw [hdiv]
  simpa using ht0.const_mul θ⁻¹

/-- Sublevel sets $\{x : f(x) \le c\}$ are compact because $f$ is continuous and coercive. -/
theorem isCompact_varObj_sublevel {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (c : ℝ) :
    IsCompact {x : Fin n → ℝ | varObj z x ≤ c} := by
  have hclosed : IsClosed {x : Fin n → ℝ | varObj z x ≤ c} :=
    isClosed_le (contDiff_varObj z).continuous continuous_const
  have hcoerc := tendsto_varObj_cocompact z
  have hmem : ∀ᶠ x in Filter.cocompact (Fin n → ℝ), c < varObj z x :=
    hcoerc.eventually (Filter.eventually_gt_atTop c)
  rcases (Filter.hasBasis_cocompact.eventually_iff.mp hmem) with ⟨K, hK, hKc⟩
  refine IsCompact.of_isClosed_subset hK hclosed ?_
  intro x hx
  by_contra hxK
  have hgt := hKc hxK
  simp only [Set.mem_ofPred_eq] at hx
  linarith

/-- Global convergence of $\theta$-safeguarded acceleration: for any $\theta \in (0, 1]$, any
starting point $x_0 \in \mathbb{R}^n$, and any sequence of trial points $(y_k)$, the safeguarded
sequence converges to the unique minimizer $x^{\ast}(z)$. -/
theorem safeguardedSeq_tendsto {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (y : ℕ → Fin n → ℝ) (x₀ : Fin n → ℝ) :
    Tendsto (safeguardedSeq z θ y x₀) atTop (𝓝 (uniqueMinimizer z)) := by
  let x := safeguardedSeq z θ y x₀
  let K : Set (Fin n → ℝ) := {w | varObj z w ≤ varObj z x₀}
  have hK : IsCompact K := isCompact_varObj_sublevel z (varObj z x₀)
  have hx_mem (k : ℕ) : x k ∈ K := by
    induction k with
    | zero =>
      change varObj z (x 0) ≤ varObj z x₀
      rw [show x 0 = x₀ from safeguardedSeq_zero z θ y x₀]
    | succ m ihm =>
      have hs := varObj_safeguardedStep_le z hθ1 (x m) (y m)
      have hV := descentLyapunov_nonneg z (x m)
      change varObj z (x (m + 1)) ≤ varObj z (x m) - θ * descentLyapunov z (x m) at hs
      change varObj z (x (m + 1)) ≤ varObj z x₀
      have hθV : 0 ≤ θ * descentLyapunov z (x m) := mul_nonneg (le_of_lt hθ0) hV
      exact le_trans (by linarith) ihm
  have hV_tend := tendsto_zero_of_safeguarded_lyapunov z hθ0 hθ1 y x₀
  have hcontV := continuous_descentLyapunov z
  refine hK.tendsto_nhds_of_unique_mapClusterPt (Filter.Eventually.of_forall hx_mem)
    fun w _hwK hwcl ↦ ?_
  have hw_zero : descentLyapunov z w = 0 := by
    have hcl_V :
        ClusterPt (descentLyapunov z w) (map (fun k ↦ descentLyapunov z (x k)) atTop) :=
      hwcl.map (f := descentLyapunov z) hcontV.continuousAt tendsto_map
    have hinf :
        (𝓝 (descentLyapunov z w) ⊓ map (fun k ↦ descentLyapunov z (x k)) atTop).NeBot :=
      hcl_V.neBot
    have hL1 : Tendsto id (𝓝 (descentLyapunov z w) ⊓
        map (fun k ↦ descentLyapunov z (x k)) atTop) (𝓝 (descentLyapunov z w)) :=
      tendsto_id.mono_left inf_le_left
    have hV_id : Tendsto id (map (fun k ↦ descentLyapunov z (x k)) atTop) (𝓝 0) :=
      tendsto_id'.mpr hV_tend
    have hL2 : Tendsto id (𝓝 (descentLyapunov z w) ⊓
        map (fun k ↦ descentLyapunov z (x k)) atTop) (𝓝 0) :=
      hV_id.mono_left inf_le_right
    exact tendsto_nhds_unique hL1 hL2
  have hdiag : ∀ i, (matExp (symmWithDiag z w)) i i = 1 :=
    (descentLyapunov_eq_zero_iff z w).mp hw_zero
  exact eq_uniqueMinimizer_of_exp_diag_eq_one hdiag

/-- Global convergence of GFT-FP: from every starting point $x_0 \in \mathbb{R}^n$, the
iteration $x_{k+1} = x_k - \ell(x_k)$ converges to $x^{\ast}(z)$. -/
theorem gftFixedPointSeq_tendsto {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x₀ : Fin n → ℝ) :
    Tendsto (gftFixedPointSeq z x₀) atTop (𝓝 (uniqueMinimizer z)) := by
  have hseq :
      gftFixedPointSeq z x₀ = safeguardedSeq z 1 (fun k ↦ gftFixedPointSeq z x₀ k) x₀ := by
    funext k
    induction k with
    | zero => rfl
    | succ m ihm =>
      simp only [gftFixedPointSeq_succ, safeguardedSeq_succ, safeguardedStep_def, one_mul]
      rw [← ihm]
      split_ifs with h
      · have hV0 : descentLyapunov z (gftFixedPointSeq z x₀ m) = 0 := by
          have hnn := descentLyapunov_nonneg z (gftFixedPointSeq z x₀ m)
          linarith
        have hdiag := (descentLyapunov_eq_zero_iff z (gftFixedPointSeq z x₀ m)).mp hV0
        have hℓ0 := (logDiagResidual_eq_zero_iff z (gftFixedPointSeq z x₀ m)).mpr hdiag
        simp [gftFixedPointStep_def, hℓ0]
      · rfl
  rw [hseq]
  exact safeguardedSeq_tendsto z zero_lt_one le_rfl _ x₀

end GlobalConvergence

/-! ### Local Newton Decrease Ratio Near $x^{\ast}(z)$ -/

section NewtonDecreaseRatio

/-- For any symmetric positive definite matrix $H \preceq I$ and any vector $v$,
$\frac{1}{2} v' v \le \frac{1}{2} v' H^{-1} v$. -/
theorem newton_quad_decrease_ge_of_le_one {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hHpd : H.PosDef)
    (hHle : H ≤ (1 : Matrix (Fin n) (Fin n) ℝ)) (v : Fin n → ℝ) :
    (1 / 2 : ℝ) * (v ⬝ᵥ v) ≤ (1 / 2 : ℝ) * (v ⬝ᵥ (H⁻¹ *ᵥ v)) := by
  have hHinv_ge : (1 : Matrix (Fin n) (Fin n) ℝ) ≤ H⁻¹ := by
    have hinv := hHpd.inv_le_inv hHle
    simpa only [inv_one] using hinv
  have hpsd : (H⁻¹ - 1).PosSemidef := hHinv_ge
  have hquad := hpsd.dotProduct_mulVec_nonneg v
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec] at hquad
  linarith

/-- Near $x^{\ast}(z)$, since $H(x^{\ast}(z)) \preceq I$, the quadratic Newton decrease
$\frac{1}{2} \ell' H(x^{\ast}(z))^{-1} \ell$ satisfies
$\frac{1}{2} \|\ell\|^2 \le \frac{1}{2} \ell' H(x^{\ast}(z))^{-1} \ell$ for all
$\ell \in \mathbb{R}^n$. -/
theorem newton_model_decrease_ge_half_normSq {n : ℕ} [NeZero n]
    (z : Fin (strictLowerDim n) → ℝ) (v : Fin n → ℝ) :
    (1 / 2 : ℝ) * (v ⬝ᵥ v) ≤
      (1 / 2 : ℝ) * (v ⬝ᵥ ((hessianMat z (uniqueMinimizer z))⁻¹ *ᵥ v)) := by
  have hspec := hessianMat_at_solution_spec z (uniqueMinimizer z) (uniqueMinimizer_spec z)
  have hHpd : (hessianMat z (uniqueMinimizer z)).PosDef := posDef_hessianMat z (uniqueMinimizer z)
  have hHsym := isSymm_hessianMat z (uniqueMinimizer z)
  have hHle : hessianMat z (uniqueMinimizer z) ≤ (1 : Matrix (Fin n) (Fin n) ℝ) := by
    have hle := le_symmMaxEig_smul_one (hessianMat z (uniqueMinimizer z)) hHsym
    rw [hspec.2.1, one_smul] at hle
    exact hle
  exact newton_quad_decrease_ge_of_le_one hHpd hHle v

/-- Taylor bound for $e^t - 1 - t$ near zero:
$|(e^t - 1 - t) - t^2 / 2| \le |t|^3 e^{|t|} / 6$ for all $t \in \mathbb{R}$, confirming
$V(x) = \frac{1}{2}\|\ell(x)\|^2 + O(\|\ell(x)\|^3)$. -/
theorem abs_exp_sub_one_sub_self_sub_half_sq_le (t : ℝ) :
    |(Real.exp t - 1 - t) - t ^ 2 / 2| ≤ |t| ^ 3 * Real.exp |t| / 6 := by
  have hrem : Real.exp t - 1 - t - t ^ 2 / 2 =
      ∫ s in (0 : ℝ)..1, ((1 - s) ^ 2 / 2) * (t ^ 3 * Real.exp (s * t)) := by
    have hcont : Continuous (fun s : ℝ ↦ (1 - s) ^ 2 / 2 * (t ^ 3 * Real.exp (s * t))) := by
      fun_prop
    let F : ℝ → ℝ :=
      fun s ↦ Real.exp (s * t) * ((1 - s) ^ 2 / 2 * t ^ 2 + (1 - s) * t + 1)
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (((1 - s) ^ 2 / 2) * (t ^ 3 * Real.exp (s * t))) s := by
      intro s _
      have hF1 : HasDerivAt (fun s : ℝ ↦ Real.exp (s * t)) (t * Real.exp (s * t)) s := by
        have := (Real.hasDerivAt_exp (s * t)).comp s ((hasDerivAt_id s).mul_const t)
        simpa [Function.comp_def, mul_comm] using this
      have hF2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2 / 2 * t ^ 2 + (1 - s) * t + 1)
          (-(1 - s) * t ^ 2 - t) s := by
        have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s) (0 - 1) s :=
          (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
        rw [zero_sub] at h1
        have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2) (2 * (1 - s) ^ 1 * (-1)) s :=
          h1.pow 2
        have h3 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 2 / 2 * t ^ 2)
            ((2 * (1 - s) ^ 1 * (-1)) / 2 * t ^ 2) s :=
          (h2.div_const 2).mul_const (t ^ 2)
        have h4 : HasDerivAt (fun s : ℝ ↦ (1 - s) * t) ((-1) * t) s := h1.mul_const t
        convert (h3.add h4).add (hasDerivAt_const s (1 : ℝ)) using 1
        ring
      have hF : HasDerivAt F
          ((t * Real.exp (s * t)) * ((1 - s) ^ 2 / 2 * t ^ 2 + (1 - s) * t + 1) +
            Real.exp (s * t) * (-(1 - s) * t ^ 2 - t)) s :=
        hF1.mul hF2
      convert hF using 1
      ring
    have hint :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
    rw [hint]
    simp only [F, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      zero_mul, add_zero, one_mul, sub_zero, Real.exp_zero]
    ring
  rw [show (Real.exp t - 1 - t) - t ^ 2 / 2 = Real.exp t - 1 - t - t ^ 2 / 2 from rfl, hrem]
  have hnorm_le :
      ‖∫ s in (0 : ℝ)..1, ((1 - s) ^ 2 / 2) * (t ^ 3 * Real.exp (s * t))‖ ≤
        ∫ s in (0 : ℝ)..1, ((1 - s) ^ 2 / 2) * (|t| ^ 3 * Real.exp |t|) := by
    refine intervalIntegral.norm_integral_le_of_norm_le (by norm_num) ?_ ?_
    · refine Filter.Eventually.of_forall fun s hs ↦ ?_
      have hs0 : 0 ≤ s := le_of_lt hs.1
      have hs1 : s ≤ 1 := hs.2
      have hsq_nn : 0 ≤ (1 - s) ^ 2 / 2 := by positivity
      have hst : s * t ≤ |t| := by
        calc s * t ≤ |s * t| := le_abs_self _
          _ = |s| * |t| := abs_mul s t
          _ = s * |t| := by rw [abs_of_nonneg hs0]
          _ ≤ 1 * |t| := mul_le_mul_of_nonneg_right hs1 (abs_nonneg t)
          _ = |t| := one_mul _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hsq_nn, abs_mul, abs_pow,
        abs_of_pos (Real.exp_pos (s * t))]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hst) (by positivity)) hsq_nn
    · exact Continuous.intervalIntegrable (by fun_prop) _ _
  have hint_const :
      ∫ s in (0 : ℝ)..1, ((1 - s) ^ 2 / 2) * (|t| ^ 3 * Real.exp |t|) =
        |t| ^ 3 * Real.exp |t| / 6 := by
    rw [intervalIntegral.integral_mul_const]
    have hsub : ∫ s in (0 : ℝ)..1, (1 - s) ^ 2 / 2 = 1 / 6 := by
      have hcont : Continuous (fun s : ℝ ↦ (1 - s) ^ 2 / 2) := by fun_prop
      have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ -(1 - s) ^ 3 / 6) ((1 - s) ^ 2 / 2) s := by
        intro s _
        have h1 : HasDerivAt (fun s : ℝ ↦ (1 : ℝ) - s) (0 - 1) s :=
          (hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)
        rw [zero_sub] at h1
        have h3 : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ 3) (3 * (1 - s) ^ 2 * (-1)) s :=
          h1.pow 3
        convert (h3.neg.div_const 6) using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)]
      norm_num
    rw [hsub]
    ring
  simpa only [Real.norm_eq_abs] using hnorm_le.trans_eq hint_const

end NewtonDecreaseRatio

/-! ### Tangent Predictor and Log-Determinant Identity -/

section TangentAndLogDet

/-- Big-$O$ differentiability remainder for the solution map $z \mapsto x^{\ast}(z)$:
$x^{\ast}(z_0 + \Delta z) - x^{\ast}(z_0) - \mathrm{D}x^{\ast}(z_0)\Delta z = O(\|\Delta z\|^2)$
as $\Delta z \to 0$. -/
theorem uniqueMinimizer_taylor_isBigO {n : ℕ} (z₀ : Fin (strictLowerDim n) → ℝ) :
    (fun Δz ↦ uniqueMinimizer (z₀ + Δz) - uniqueMinimizer z₀ -
        fderiv ℝ (uniqueMinimizer (n := n)) z₀ Δz) =O[𝓝 0]
      (fun Δz ↦ ‖Δz‖ ^ 2) := by
  obtain ⟨C, _, hC⟩ := uniqueMinimizer_taylor_bound z₀ one_pos
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [Metric.closedBall_mem_nhds (0 : Fin (strictLowerDim n) → ℝ) one_pos] with Δz hΔz
  have hnorm : ‖Δz‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hΔz
  simpa [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖Δz‖)] using hC Δz hnorm

/-- Little-$o$ differentiability remainder for the solution map $z \mapsto x^{\ast}(z)$:
$x^{\ast}(z_0 + \Delta z) - x^{\ast}(z_0) - \mathrm{D}x^{\ast}(z_0)\Delta z = o(\|\Delta z\|)$
as $\Delta z \to 0$. -/
theorem uniqueMinimizer_taylor_isLittleO {n : ℕ} (z₀ : Fin (strictLowerDim n) → ℝ) :
    (fun Δz ↦ uniqueMinimizer (z₀ + Δz) - uniqueMinimizer z₀ -
        fderiv ℝ (uniqueMinimizer (n := n)) z₀ Δz) =o[𝓝 0]
      (fun Δz ↦ Δz) := by
  have hdiff : HasFDerivAt (uniqueMinimizer (n := n)) (fderiv ℝ (uniqueMinimizer (n := n)) z₀) z₀ :=
    (analyticOnNhd_uniqueMinimizer z₀ (Set.mem_univ z₀)).differentiableAt.hasFDerivAt
  have hlo := hdiff.isLittleO
  have hcomp :
      Tendsto (fun Δz : Fin (strictLowerDim n) → ℝ ↦ z₀ + Δz) (𝓝 0) (𝓝 (z₀ + 0)) :=
    tendsto_const_nhds.add tendsto_id
  rw [add_zero] at hcomp
  simpa [Function.comp_def] using hlo.comp_tendsto hcomp

/-- First-order prediction error bound for the tangent predictor Eq. (11):
for any previous iterate $x_{\mathrm{prev}}$ and step $p$ solving
$H(x_{\mathrm{prev}}) p = -(B(z_0, x_{\mathrm{prev}})\Delta z +
D(x_{\mathrm{prev}})\ell(x_{\mathrm{prev}})) + r$
with relative residual $\|r\| \le \eta_p \|B\Delta z + D\ell\|$, on any bounded neighborhood
$\|x_{\mathrm{prev}} - x^{\ast}(z_0)\| \le R_x$ and $\|\Delta z\| \le R_z$ with
$\eta_p \in [0, 1]$,
$\|\hat{x} - x^{\ast}(z_0 + \Delta z)\| \le
C (\|\Delta z\|^2 + \|x_{\mathrm{prev}} - x^{\ast}(z_0)\| + \eta_p \|\Delta z\|)$. -/
theorem tangentPredictor_firstOrder_error {n : ℕ}
    (z₀ : Fin (strictLowerDim n) → ℝ) {Rx Rz : ℝ} (hRx : 0 < Rx) (hRz : 0 < Rz) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (xPrev p r : Fin n → ℝ) (Δz : Fin (strictLowerDim n) → ℝ) (ηp : ℝ),
        ‖xPrev - uniqueMinimizer z₀‖ ≤ Rx →
        ‖Δz‖ ≤ Rz →
        0 ≤ ηp → ηp ≤ 1 →
        let D := Matrix.diagonal (fun i ↦ (matExp (symmWithDiag z₀ xPrev)) i i)
        let rhs := -(offDiagExpDeriv z₀ xPrev Δz + D *ᵥ logDiagResidual z₀ xPrev)
        hessianMat z₀ xPrev *ᵥ p = rhs + r →
        ‖r‖ ≤ ηp * ‖rhs‖ →
        ‖tangentPredictor xPrev p - uniqueMinimizer (z₀ + Δz)‖ ≤
          C * (‖Δz‖ ^ 2 + ‖xPrev - uniqueMinimizer z₀‖ + ηp * ‖Δz‖) := by
  obtain ⟨C, hC, h⟩ := tangentPredictor_error_of_res_mul z₀ hRx hRz zero_le_one
  refine ⟨C, hC, ?_⟩
  intro xPrev p r Δz ηp hxPrev hΔz hη0 hη1 D rhs hp hr
  exact h xPrev p r Δz ηp hxPrev hΔz hη0 hη1 hp (by simpa only [one_mul] using hr)

/-- Preconditioned first-order prediction error bound for the tangent predictor Eq. (11)
with $D$-preconditioned relative residual $\|D^{-1} r\| \le \eta_p \|D^{-1}(B\Delta z + D\ell)\|$
(the conjugate-gradient stopping test used in Section 5). -/
theorem tangentPredictor_firstOrder_error_precond {n : ℕ}
    (z₀ : Fin (strictLowerDim n) → ℝ) {Rx Rz : ℝ} (hRx : 0 < Rx) (hRz : 0 < Rz) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (xPrev p r : Fin n → ℝ) (Δz : Fin (strictLowerDim n) → ℝ) (ηp : ℝ),
        ‖xPrev - uniqueMinimizer z₀‖ ≤ Rx →
        ‖Δz‖ ≤ Rz →
        0 ≤ ηp → ηp ≤ 1 →
        let D := Matrix.diagonal (fun i ↦ (matExp (symmWithDiag z₀ xPrev)) i i)
        let DInv := Matrix.diagonal (fun i ↦ ((matExp (symmWithDiag z₀ xPrev)) i i)⁻¹)
        let rhs := -(offDiagExpDeriv z₀ xPrev Δz + D *ᵥ logDiagResidual z₀ xPrev)
        hessianMat z₀ xPrev *ᵥ p = rhs + r →
        ‖DInv *ᵥ r‖ ≤ ηp * ‖DInv *ᵥ rhs‖ →
        ‖tangentPredictor xPrev p - uniqueMinimizer (z₀ + Δz)‖ ≤
          C * (‖Δz‖ ^ 2 + ‖xPrev - uniqueMinimizer z₀‖ + ηp * ‖Δz‖) := by
  obtain ⟨_, M_D, M_Dinv, _, _, _, _, _, hM_D_nn, hM_Dinv_nn, _, _, _, _, hlocal⟩ :=
    tangentPredictor_local_bounds z₀ hRx
  obtain ⟨C, hC, h⟩ :=
    tangentPredictor_error_of_res_mul z₀ hRx hRz (mul_nonneg hM_D_nn hM_Dinv_nn)
  refine ⟨C, hC, ?_⟩
  intro xPrev p r Δz ηp hxPrev hΔz hη0 hη1 D DInv rhs hp hr_pre
  have hx_mem : xPrev ∈ Metric.closedBall (uniqueMinimizer z₀) Rx := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hxPrev
  obtain ⟨_, hD, hDinv, _, _, _, _⟩ := hlocal xPrev hx_mem
  have hDDinv : D * DInv = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [D, DInv, mul_inv_cancel₀ (matExp_diag_pos (isSymm_symmWithDiag z₀ xPrev) i).ne']
    · simp [D, DInv, hij]
  have hr_eq : r = D *ᵥ (DInv *ᵥ r) := by
    rw [Matrix.mulVec_mulVec, hDDinv, Matrix.one_mulVec]
  have hr_le : ‖r‖ ≤ M_D * M_Dinv * ηp * ‖rhs‖ := by
    have h1 : ‖r‖ ≤ M_D * ‖DInv *ᵥ r‖ := by
      conv_lhs => rw [hr_eq]
      exact ((Matrix.toLin' D).toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hD (norm_nonneg _))
    have h2 : ‖DInv *ᵥ rhs‖ ≤ M_Dinv * ‖rhs‖ :=
      ((Matrix.toLin' DInv).toContinuousLinearMap.le_opNorm _).trans
        (mul_le_mul_of_nonneg_right hDinv (norm_nonneg _))
    calc
      ‖r‖ ≤ M_D * ‖DInv *ᵥ r‖ := h1
      _ ≤ M_D * (ηp * ‖DInv *ᵥ rhs‖) := mul_le_mul_of_nonneg_left hr_pre hM_D_nn
      _ ≤ M_D * (ηp * (M_Dinv * ‖rhs‖)) := by gcongr
      _ = M_D * M_Dinv * ηp * ‖rhs‖ := by ring
  exact h xPrev p r Δz ηp hxPrev hΔz hη0 hη1 hp hr_le

/-- Log-determinant identity for the inverse generalized Fisher transformation:
$\log \det \gamma^{-1}(z) = \mathrm{tr}(A[x^{\ast}(z); z]) = \sum_{i=1}^n x^{\ast}(z)_i$. -/
theorem log_det_gftInv {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) :
    Real.log ((gftInv z).val.det) = ∑ i : Fin n, uniqueMinimizer z i := by
  rw [gftInv_val, matExp_def, Matrix.det_exp, ← congrFun Real.exp_eq_exp_ℝ _, Real.log_exp]
  simp [Matrix.trace]

end TangentAndLogDet

/-! ### Non-Descent Witness for $H \delta = -D \ell$ -/

section NonDescentWitness

private def witQ : Matrix (Fin 3) (Fin 3) ℝ :=
  (1 / 35 : ℝ) • Matrix.of ![![(-18 : ℝ), -15, 26], ![-30, 10, -15], ![-1, -30, -18]]

private def witLam : Fin 3 → ℝ := ![1, -9, -32]

private lemma witQ_mul_transpose : witQ * witQᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witQ, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma witQ_transpose_mul : witQᵀ * witQ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [witQ, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num

private lemma exp_one_bounds : (2.718 : ℝ) ≤ Real.exp 1 ∧ Real.exp 1 ≤ (2.719 : ℝ) :=
  ⟨by linarith [Real.exp_one_gt_d9], by linarith [Real.exp_one_lt_d9]⟩

private lemma exp_neg_nine_bounds :
    (1 / 8230 : ℝ) ≤ Real.exp (-9 : ℝ) ∧ Real.exp (-9 : ℝ) ≤ (1 / 7950 : ℝ) := by
  have ⟨he1, he2⟩ := exp_one_bounds
  have he9_lo : (7950 : ℝ) ≤ Real.exp (9 : ℝ) := by
    have hpow : (2.718 : ℝ) ^ 9 ≤ (Real.exp 1) ^ 9 := by gcongr
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
    linarith [show (7950 : ℝ) ≤ (2.718 : ℝ) ^ 9 by norm_num]
  have he9_hi : Real.exp (9 : ℝ) ≤ (8230 : ℝ) := by
    have hpow : (Real.exp 1) ^ 9 ≤ (2.719 : ℝ) ^ 9 := by gcongr
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
    linarith [show (2.719 : ℝ) ^ 9 ≤ (8230 : ℝ) by norm_num]
  rw [Real.exp_neg]
  exact ⟨(one_div_le_one_div_of_le (Real.exp_pos _) he9_hi).trans (by norm_num),
    by rw [one_div]; exact (inv_anti₀ (by norm_num) he9_lo)⟩

private lemma exp_neg_32_bounds :
    (0 : ℝ) ≤ Real.exp (-32 : ℝ) ∧ Real.exp (-32 : ℝ) ≤ (1e-6 : ℝ) := by
  have ⟨he1, _⟩ := exp_one_bounds
  have he32_lo : (1e6 : ℝ) ≤ Real.exp (32 : ℝ) := by
    have hpow : (2.718 : ℝ) ^ 32 ≤ (Real.exp 1) ^ 32 := by gcongr
    rw [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hpow
    linarith [show (1e6 : ℝ) ≤ (2.718 : ℝ) ^ 32 by norm_num]
  refine ⟨le_of_lt (Real.exp_pos _), ?_⟩
  rw [Real.exp_neg]
  exact (inv_anti₀ (by positivity) he32_lo).trans (by norm_num)

private lemma log_bounds_of_pos {x c lo hi : ℝ} (hc : 0 < c) (hlo_pos : 0 < lo)
    (hlo : lo ≤ x) (hhi : x ≤ hi) :
    Real.log c + (1 - c / lo) ≤ Real.log x ∧ Real.log x ≤ Real.log c + (hi / c - 1) := by
  have hx0 : 0 < x := lt_of_lt_of_le hlo_pos hlo
  have h1 : Real.log (x / c) ≤ x / c - 1 := Real.log_le_sub_one_of_pos (div_pos hx0 hc)
  have h2 : 1 - c / x ≤ Real.log (x / c) := by
    have := Real.one_sub_inv_le_log_of_pos (div_pos hx0 hc)
    simpa [inv_div] using this
  have hlog : Real.log x = Real.log c + Real.log (x / c) := by
    rw [Real.log_div (ne_of_gt hx0) (ne_of_gt hc)]
    ring
  rw [hlog]
  constructor
  · have hdiv : c / x ≤ c / lo := div_le_div_of_nonneg_left (le_of_lt hc) hlo_pos hlo
    linarith
  · have hdiv : x / c ≤ hi / c := div_le_div_of_nonneg_right hhi (le_of_lt hc)
    linarith

private lemma iv_mul_bounds {a₁ b₁ a₂ b₂ x y : ℝ}
    (hx : a₁ ≤ x ∧ x ≤ b₁) (hy : a₂ ≤ y ∧ y ≤ b₂) :
    min (min (a₁ * a₂) (a₁ * b₂)) (min (b₁ * a₂) (b₁ * b₂)) ≤ x * y ∧
      x * y ≤ max (max (a₁ * a₂) (a₁ * b₂)) (max (b₁ * a₂) (b₁ * b₂)) := by
  have hx1 : a₁ * y ≤ x * y ∧ x * y ≤ b₁ * y ∨ b₁ * y ≤ x * y ∧ x * y ≤ a₁ * y := by
    rcases le_total 0 y with hy0 | hy0
    · exact Or.inl ⟨mul_le_mul_of_nonneg_right hx.1 hy0, mul_le_mul_of_nonneg_right hx.2 hy0⟩
    · exact Or.inr ⟨mul_le_mul_of_nonpos_right hx.2 hy0, mul_le_mul_of_nonpos_right hx.1 hy0⟩
  have ha1 : min (a₁ * a₂) (a₁ * b₂) ≤ a₁ * y ∧ a₁ * y ≤ max (a₁ * a₂) (a₁ * b₂) := by
    rcases le_total 0 a₁ with h0 | h0
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 h0),
        le_trans (mul_le_mul_of_nonneg_left hy.2 h0) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 h0),
        le_trans (mul_le_mul_of_nonpos_left hy.1 h0) (le_max_left _ _)⟩
  have hb1 : min (b₁ * a₂) (b₁ * b₂) ≤ b₁ * y ∧ b₁ * y ≤ max (b₁ * a₂) (b₁ * b₂) := by
    rcases le_total 0 b₁ with h0 | h0
    · exact ⟨le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hy.1 h0),
        le_trans (mul_le_mul_of_nonneg_left hy.2 h0) (le_max_right _ _)⟩
    · exact ⟨le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hy.2 h0),
        le_trans (mul_le_mul_of_nonpos_left hy.1 h0) (le_max_left _ _)⟩
  have hm1 := min_le_left (min (a₁ * a₂) (a₁ * b₂)) (min (b₁ * a₂) (b₁ * b₂))
  have hm2 := min_le_right (min (a₁ * a₂) (a₁ * b₂)) (min (b₁ * a₂) (b₁ * b₂))
  have hM1 := le_max_left (max (a₁ * a₂) (a₁ * b₂)) (max (b₁ * a₂) (b₁ * b₂))
  have hM2 := le_max_right (max (a₁ * a₂) (a₁ * b₂)) (max (b₁ * a₂) (b₁ * b₂))
  rcases hx1 with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> constructor <;> linarith

private lemma iv_mul_rounded {a₁ b₁ a₂ b₂ x y : ℝ} (lo hi : ℝ)
    (hx : a₁ ≤ x ∧ x ≤ b₁) (hy : a₂ ≤ y ∧ y ≤ b₂)
    (h1 : lo ≤ a₁ * a₂) (h2 : lo ≤ a₁ * b₂) (h3 : lo ≤ b₁ * a₂) (h4 : lo ≤ b₁ * b₂)
    (u1 : a₁ * a₂ ≤ hi) (u2 : a₁ * b₂ ≤ hi) (u3 : b₁ * a₂ ≤ hi) (u4 : b₁ * b₂ ≤ hi) :
    lo ≤ x * y ∧ x * y ≤ hi := by
  have hm : lo ≤ min (min (a₁ * a₂) (a₁ * b₂)) (min (b₁ * a₂) (b₁ * b₂)) :=
    le_min (le_min h1 h2) (le_min h3 h4)
  have hM : max (max (a₁ * a₂) (a₁ * b₂)) (max (b₁ * a₂) (b₁ * b₂)) ≤ hi :=
    max_le (max_le u1 u2) (max_le u3 u4)
  exact ⟨hm.trans (iv_mul_bounds hx hy).1, (iv_mul_bounds hx hy).2.trans hM⟩

private noncomputable def witMat : Matrix (Fin 3) (Fin 3) ℝ :=
  witQ * Matrix.diagonal witLam * witQᵀ

private lemma witMat_isSymm : witMat.IsSymm := by
  ext i j
  simp only [witMat, Matrix.transpose_apply, Matrix.mul_apply, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.sum_univ_three]
  ring

private lemma matExp_witMat :
    matExp witMat = witQ * Matrix.diagonal (fun k ↦ Real.exp (witLam k)) * witQᵀ := by
  have hQ_inv : witQ⁻¹ = witQᵀ := Matrix.inv_eq_right_inv witQ_mul_transpose
  have hQ_unit : IsUnit witQ := ⟨⟨witQ, witQᵀ, witQ_mul_transpose, witQ_transpose_mul⟩, rfl⟩
  change NormedSpace.exp (witQ * Matrix.diagonal witLam * witQᵀ) =
    witQ * Matrix.diagonal (fun k ↦ Real.exp (witLam k)) * witQᵀ
  rw [← hQ_inv, Matrix.exp_conj _ _ hQ_unit, Matrix.exp_diagonal, Pi.exp_def, hQ_inv]
  have hdiag_exp :
      Matrix.diagonal (fun k ↦ NormedSpace.exp (witLam k)) =
        Matrix.diagonal (fun k ↦ Real.exp (witLam k)) := by
    congr 1
    ext k
    exact congrFun Real.exp_eq_exp_ℝ.symm _
  rw [hdiag_exp]

private lemma wit_diag_bounds :
    let d : Fin 3 → ℝ := fun i ↦ (matExp witMat) i i
    (7189 / 10000 : ℝ) ≤ d 0 ∧ d 0 ≤ (35959 / 50000 : ℝ) ∧
    (19969 / 10000 : ℝ) ≤ d 1 ∧ d 1 ≤ (39953 / 20000 : ℝ) ∧
    (23 / 10000 : ℝ) ≤ d 2 ∧ d 2 ≤ (29 / 12500 : ℝ) := by
  intro d
  have hd_eq (i : Fin 3) :
      d i = witQ i 0 ^ 2 * Real.exp 1 + witQ i 1 ^ 2 * Real.exp (-9) +
        witQ i 2 ^ 2 * Real.exp (-32) := by
    simp only [d, matExp_witMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.sum_univ_three,
      witLam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  have he1 := exp_one_bounds
  have hem9 := exp_neg_nine_bounds
  have hem32 := exp_neg_32_bounds
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd_eq 0]; norm_num [witQ]; linarith
  · rw [hd_eq 0]; norm_num [witQ]; linarith
  · rw [hd_eq 1]; norm_num [witQ]; linarith
  · rw [hd_eq 1]; norm_num [witQ]; linarith
  · rw [hd_eq 2]; norm_num [witQ]; linarith
  · rw [hd_eq 2]; norm_num [witQ]; linarith

private lemma wit_rhs_bounds :
    let z := vecl witMat
    let x := witMat.diag
    let d : Fin 3 → ℝ := fun i ↦ (matExp (symmWithDiag z x)) i i
    let rhs : Fin 3 → ℝ := -(Matrix.diagonal d *ᵥ logDiagResidual z x)
    (5047 / 25000 : ℝ) ≤ rhs 0 ∧ rhs 0 ≤ (14061 / 50000 : ℝ) ∧
    (-69117 / 50000 : ℝ) ≤ rhs 1 ∧ rhs 1 ≤ (-138103 / 100000 : ℝ) ∧
    (1391 / 100000 : ℝ) ≤ rhs 2 ∧ rhs 2 ≤ (1413 / 100000 : ℝ) := by
  intro z x d rhs
  have hAzx : symmWithDiag z x = witMat := symmWithDiag_vecl_diag witMat_isSymm
  have hd_eq : d = fun i ↦ (matExp witMat) i i := by ext i; simp [d, hAzx]
  obtain ⟨hd0l, hd0u, hd1l, hd1u, hd2l, hd2u⟩ := wit_diag_bounds
  rw [← hd_eq] at hd0l hd0u hd1l hd1u hd2l hd2u
  have hlog2 : (693147 / 1000000 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ (693148 / 1000000 : ℝ) :=
    ⟨by linarith [Real.log_two_gt_d9], by linarith [Real.log_two_lt_d9]⟩
  have hlog_512 : Real.log (1 / 512 : ℝ) = -9 * Real.log 2 := by
    have heq : (1 / 512 : ℝ) = (2 : ℝ) ^ (-9 : ℤ) := by norm_num
    rw [heq, Real.log_zpow]
    norm_num
  have hell0 : (-19551 / 50000 : ℝ) ≤ logDiagResidual z x 0 ∧
      logDiagResidual z x 0 ≤ (-14041 / 50000 : ℝ) := by
    have hl := log_bounds_of_pos zero_lt_one (by norm_num) hd0l hd0u
    rw [Real.log_one] at hl
    change (-19551 / 50000 : ℝ) ≤ Real.log (d 0) ∧ Real.log (d 0) ≤ (-14041 / 50000 : ℝ)
    constructor <;> linarith
  have hell1 : (69159 / 100000 : ℝ) ≤ logDiagResidual z x 1 ∧
      logDiagResidual z x 1 ≤ (34599 / 50000 : ℝ) := by
    have hl := log_bounds_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num) hd1l hd1u
    change (69159 / 100000 : ℝ) ≤ Real.log (d 1) ∧ Real.log (d 1) ≤ (34599 / 50000 : ℝ)
    constructor <;> linarith
  have hell2 : (-38047 / 6250 : ℝ) ≤ logDiagResidual z x 2 ∧
      logDiagResidual z x 2 ≤ (-75631 / 12500 : ℝ) := by
    have hl := log_bounds_of_pos (by norm_num : (0 : ℝ) < 1 / 512) (by norm_num) hd2l hd2u
    rw [hlog_512] at hl
    change (-38047 / 6250 : ℝ) ≤ Real.log (d 2) ∧ Real.log (d 2) ≤ (-75631 / 12500 : ℝ)
    constructor <;> linarith
  have hm0 := iv_mul_rounded (-14061 / 50000 : ℝ) (-5047 / 25000 : ℝ) ⟨hd0l, hd0u⟩ hell0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm1 := iv_mul_rounded (138103 / 100000 : ℝ) (69117 / 50000 : ℝ) ⟨hd1l, hd1u⟩ hell1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hm2 := iv_mul_rounded (-1413 / 100000 : ℝ) (-1391 / 100000 : ℝ) ⟨hd2l, hd2u⟩ hell2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  simp only [rhs, Pi.neg_apply, Matrix.mulVec_diagonal]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith

private lemma wit_hessian_bounds :
    let H := hessianMat (vecl witMat) witMat.diag
    (240591 / 1000000 : ℝ) ≤ H 0 0 ∧ H 0 0 ≤ (120341 / 500000 : ℝ) ∧
    (475683 / 1000000 : ℝ) ≤ H 0 1 ∧ H 0 1 ≤ (475897 / 1000000 : ℝ) ∧
    (261 / 100000 : ℝ) ≤ H 0 2 ∧ H 0 2 ≤ (1307 / 500000 : ℝ) ∧
    (1521939 / 1000000 : ℝ) ≤ H 1 1 ∧ H 1 1 ≤ (609 / 400 : ℝ) ∧
    (-23 / 31250 : ℝ) ≤ H 1 2 ∧ H 1 2 ≤ (-183 / 250000 : ℝ) ∧
    (431 / 1000000 : ℝ) ≤ H 2 2 ∧ H 2 2 ≤ (217 / 500000 : ℝ) := by
  intro H
  have hAzx : symmWithDiag (vecl witMat) witMat.diag = witMat :=
    symmWithDiag_vecl_diag witMat_isSymm
  have hH_eq (i j : Fin 3) :
      H i j = ∑ k : Fin 3, ∑ l : Fin 3,
        (witQ i k * witQ i l * witQ j k * witQ j l) * dividedDiffExp (witLam k) (witLam l) := by
    change hessianMat (vecl witMat) witMat.diag i j = _
    have hcol : hessianMat (vecl witMat) witMat.diag *ᵥ (Pi.single j (1 : ℝ)) =
        (witQ * (dividedDiffMatrix witLam ⊙ (witQᵀ * Matrix.diagonal (Pi.single j 1) * witQ)) *
          witQᵀ).diag :=
      hessianMat_mulVec_eq_daleckiiKrein (vecl witMat) witMat.diag
        witQ_mul_transpose witQ_transpose_mul witLam hAzx (Pi.single j 1)
    have hi := congrFun hcol i
    simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.diag_apply] at hi
    rw [hi]
    simp only [Matrix.mul_apply, Matrix.hadamard_apply, dividedDiffMatrix_apply,
      Matrix.transpose_apply, Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, Fin.sum_univ_three, Pi.single_apply]
    fin_cases j <;> simp <;> ring
  have he1 := exp_one_bounds
  have hem9 := exp_neg_nine_bounds
  have hem32 := exp_neg_32_bounds
  have hL00 : dividedDiffExp (witLam 0) (witLam 0) = Real.exp 1 := by
    rw [dividedDiffExp_self]; simp [witLam]
  have hL11 : dividedDiffExp (witLam 1) (witLam 1) = Real.exp (-9) := by
    rw [dividedDiffExp_self]; simp [witLam]
  have hL22 : dividedDiffExp (witLam 2) (witLam 2) = Real.exp (-32) := by
    rw [dividedDiffExp_self]; simp [witLam]
  have hL01 : dividedDiffExp (witLam 0) (witLam 1) = (Real.exp 1 - Real.exp (-9)) / 10 := by
    rw [dividedDiffExp_of_ne (by simp [witLam]; norm_num)]
    simp only [witLam, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hL10 : dividedDiffExp (witLam 1) (witLam 0) = (Real.exp 1 - Real.exp (-9)) / 10 := by
    rw [dividedDiffExp_symm, hL01]
  have hL02 : dividedDiffExp (witLam 0) (witLam 2) = (Real.exp 1 - Real.exp (-32)) / 33 := by
    rw [dividedDiffExp_of_ne (by simp [witLam]; norm_num)]
    simp only [witLam, Matrix.cons_val_zero, Matrix.cons_val]; ring
  have hL20 : dividedDiffExp (witLam 2) (witLam 0) = (Real.exp 1 - Real.exp (-32)) / 33 := by
    rw [dividedDiffExp_symm, hL02]
  have hL12 : dividedDiffExp (witLam 1) (witLam 2) = (Real.exp (-9) - Real.exp (-32)) / 23 := by
    rw [dividedDiffExp_of_ne (by simp [witLam])]
    simp only [witLam, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hL21 : dividedDiffExp (witLam 2) (witLam 1) = (Real.exp (-9) - Real.exp (-32)) / 23 := by
    rw [dividedDiffExp_symm, hL12]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hH_eq 0 0, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hL00, hL01, hL02, hL10, hL11, hL12, hL20, hL21, hL22]
    norm_num [witQ]; linarith
  · rw [hH_eq 0 0, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hL00, hL01, hL02, hL10, hL11, hL12, hL20, hL21, hL22]
    norm_num [witQ]; linarith
  · rw [hH_eq 0 1, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hL00, hL01, hL02, hL10, hL11, hL12, hL20, hL21, hL22]
    norm_num [witQ]; linarith
  · rw [hH_eq 0 1, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hL00, hL01, hL02, hL10, hL11, hL12, hL20, hL21, hL22]
    norm_num [witQ]; linarith
  · rw [hH_eq 0 2, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hL00, hL01, hL02, hL10, hL11, hL12, hL20, hL21, hL22]
    norm_num [witQ]; linarith
  · rw [hH_eq 0 2, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hL00, hL01, hL02, hL10, hL11, hL12, hL20, hL21, hL22]
    norm_num [witQ]; linarith
  · rw [hH_eq 1 1, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hL00, hL01, hL02, hL10, hL11, hL12, hL20, hL21, hL22]
    norm_num [witQ]; linarith
  · rw [hH_eq 1 1, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hL00, hL01, hL02, hL10, hL11, hL12, hL20, hL21, hL22]
    norm_num [witQ]; linarith
  · rw [hH_eq 1 2, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hL00, hL01, hL02, hL10, hL11, hL12, hL20, hL21, hL22]
    norm_num [witQ]; linarith
  · rw [hH_eq 1 2, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hL00, hL01, hL02, hL10, hL11, hL12, hL20, hL21, hL22]
    norm_num [witQ]; linarith
  · rw [hH_eq 2 2, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hL00, hL01, hL02, hL10, hL11, hL12, hL20, hL21, hL22]
    norm_num [witQ]; linarith
  · rw [hH_eq 2 2, Fin.sum_univ_three]
    simp only [Fin.sum_univ_three, hL00, hL01, hL02, hL10, hL11, hL12, hL20, hL21, hL22]
    norm_num [witQ]; linarith

private lemma wit_adjugate_bounds :
    let H := hessianMat (vecl witMat) witMat.diag
    (327 / 500000 : ℝ) ≤ H.adjugate 0 0 ∧ H.adjugate 0 0 ≤ (661 / 1000000 : ℝ) ∧
    (-209 / 1000000 : ℝ) ≤ H.adjugate 0 1 ∧ H.adjugate 0 1 ≤ (-103 / 500000 : ℝ) ∧
    (-4331 / 1000000 : ℝ) ≤ H.adjugate 0 2 ∧ H.adjugate 0 2 ≤ (-27 / 6250 : ℝ) ∧
    (-209 / 1000000 : ℝ) ≤ H.adjugate 1 0 ∧ H.adjugate 1 0 ≤ (-103 / 500000 : ℝ) ∧
    (3 / 31250 : ℝ) ≤ H.adjugate 1 1 ∧ H.adjugate 1 1 ≤ (99 / 1000000 : ℝ) ∧
    (1417 / 1000000 : ℝ) ≤ H.adjugate 1 2 ∧ H.adjugate 1 2 ≤ (711 / 500000 : ℝ) ∧
    (-4331 / 1000000 : ℝ) ≤ H.adjugate 2 0 ∧ H.adjugate 2 0 ≤ (-27 / 6250 : ℝ) ∧
    (1417 / 1000000 : ℝ) ≤ H.adjugate 2 1 ∧ H.adjugate 2 1 ≤ (711 / 500000 : ℝ) ∧
    (69843 / 500000 : ℝ) ≤ H.adjugate 2 2 ∧ H.adjugate 2 2 ≤ (28033 / 200000 : ℝ) := by
  intro H
  obtain ⟨hH00l, hH00u, hH01l, hH01u, hH02l, hH02u,
    hH11l, hH11u, hH12l, hH12u, hH22l, hH22u⟩ := wit_hessian_bounds
  have hHsym : H.IsSymm := isSymm_hessianMat (vecl witMat) witMat.diag
  have hH10 : H 1 0 = H 0 1 := hHsym.apply 0 1
  have hH01_eq : H 0 1 = H 1 0 := hHsym.apply 1 0
  have hH20 : H 2 0 = H 0 2 := hHsym.apply 0 2
  have hH21 : H 2 1 = H 1 2 := hHsym.apply 1 2
  dsimp only [H] at hH10 hH01_eq hH20 hH21
  have hadj00 : (327 / 500000 : ℝ) ≤ H.adjugate 0 0 ∧ H.adjugate 0 0 ≤ (661 / 1000000 : ℝ) := by
    have hp1 := iv_mul_rounded (131 / 200000 : ℝ) (661 / 1000000 : ℝ) ⟨hH11l, hH11u⟩ ⟨hH22l, hH22u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hp2 := iv_mul_rounded (0 : ℝ) (1 / 1000000 : ℝ)
      ⟨hH12l, hH12u⟩ ⟨hH21.symm ▸ hH12l, hH21.symm ▸ hH12u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [Matrix.adjugate_fin_three]
    change _ ≤ H 1 1 * H 2 2 - H 1 2 * H 2 1 ∧ H 1 1 * H 2 2 - H 1 2 * H 2 1 ≤ _
    dsimp only [H]; constructor <;> linarith
  have hadj01 : (-209 / 1000000 : ℝ) ≤ H.adjugate 0 1 ∧ H.adjugate 0 1 ≤ (-103 / 500000 : ℝ) := by
    have hp1 := iv_mul_rounded (41 / 200000 : ℝ) (207 / 1000000 : ℝ) ⟨hH01l, hH01u⟩ ⟨hH22l, hH22u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hp2 := iv_mul_rounded (-1 / 500000 : ℝ) (-1 / 1000000 : ℝ)
      ⟨hH02l, hH02u⟩ ⟨hH21.symm ▸ hH12l, hH21.symm ▸ hH12u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [Matrix.adjugate_fin_three]
    change _ ≤ -(H 0 1 * H 2 2) + H 0 2 * H 2 1 ∧ -(H 0 1 * H 2 2) + H 0 2 * H 2 1 ≤ _
    dsimp only [H]; constructor <;> linarith
  have hadj02 : (-4331 / 1000000 : ℝ) ≤ H.adjugate 0 2 ∧ H.adjugate 0 2 ≤ (-27 / 6250 : ℝ) := by
    have hp1 := iv_mul_rounded (-351 / 1000000 : ℝ) (-87 / 250000 : ℝ) ⟨hH01l, hH01u⟩ ⟨hH12l, hH12u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hp2 := iv_mul_rounded (993 / 250000 : ℝ) (199 / 50000 : ℝ) ⟨hH02l, hH02u⟩ ⟨hH11l, hH11u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [Matrix.adjugate_fin_three]; dsimp; constructor <;> linarith
  have hadj10 : (-209 / 1000000 : ℝ) ≤ H.adjugate 1 0 ∧ H.adjugate 1 0 ≤ (-103 / 500000 : ℝ) := by
    have hp1 := iv_mul_rounded (41 / 200000 : ℝ) (207 / 1000000 : ℝ)
      ⟨hH01_eq ▸ hH01l, hH01_eq ▸ hH01u⟩ ⟨hH22l, hH22u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hp2 := iv_mul_rounded (-1 / 500000 : ℝ) (-1 / 1000000 : ℝ)
      ⟨hH12l, hH12u⟩ ⟨hH20.symm ▸ hH02l, hH20.symm ▸ hH02u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [Matrix.adjugate_fin_three]
    change _ ≤ -(H 1 0 * H 2 2) + H 1 2 * H 2 0 ∧ -(H 1 0 * H 2 2) + H 1 2 * H 2 0 ≤ _
    dsimp only [H]; constructor <;> linarith
  have hadj11 : (3 / 31250 : ℝ) ≤ H.adjugate 1 1 ∧ H.adjugate 1 1 ≤ (99 / 1000000 : ℝ) := by
    have hp1 := iv_mul_rounded (103 / 1000000 : ℝ) (21 / 200000 : ℝ) ⟨hH00l, hH00u⟩ ⟨hH22l, hH22u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hp2 := iv_mul_rounded (3 / 500000 : ℝ) (7 / 1000000 : ℝ)
      ⟨hH02l, hH02u⟩ ⟨hH20.symm ▸ hH02l, hH20.symm ▸ hH02u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [Matrix.adjugate_fin_three]
    change _ ≤ H 0 0 * H 2 2 - H 0 2 * H 2 0 ∧ H 0 0 * H 2 2 - H 0 2 * H 2 0 ≤ _
    dsimp only [H]; constructor <;> linarith
  have hadj12 : (1417 / 1000000 : ℝ) ≤ H.adjugate 1 2 ∧ H.adjugate 1 2 ≤ (711 / 500000 : ℝ) := by
    have hp1 := iv_mul_rounded (-89 / 500000 : ℝ) (-11 / 62500 : ℝ) ⟨hH00l, hH00u⟩ ⟨hH12l, hH12u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hp2 := iv_mul_rounded (1241 / 1000000 : ℝ) (311 / 250000 : ℝ)
      ⟨hH02l, hH02u⟩ ⟨hH01_eq ▸ hH01l, hH01_eq ▸ hH01u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [Matrix.adjugate_fin_three]
    change _ ≤ -(H 0 0 * H 1 2) + H 0 2 * H 1 0 ∧ -(H 0 0 * H 1 2) + H 0 2 * H 1 0 ≤ _
    dsimp only [H]; constructor <;> linarith
  have hadj20 : (-4331 / 1000000 : ℝ) ≤ H.adjugate 2 0 ∧ H.adjugate 2 0 ≤ (-27 / 6250 : ℝ) := by
    have hp1 := iv_mul_rounded (-351 / 1000000 : ℝ) (-87 / 250000 : ℝ)
      ⟨hH01_eq ▸ hH01l, hH01_eq ▸ hH01u⟩ ⟨hH21.symm ▸ hH12l, hH21.symm ▸ hH12u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hp2 := iv_mul_rounded (993 / 250000 : ℝ) (199 / 50000 : ℝ)
      ⟨hH11l, hH11u⟩ ⟨hH20.symm ▸ hH02l, hH20.symm ▸ hH02u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [Matrix.adjugate_fin_three]
    change _ ≤ H 1 0 * H 2 1 - H 1 1 * H 2 0 ∧ H 1 0 * H 2 1 - H 1 1 * H 2 0 ≤ _
    dsimp only [H]; constructor <;> linarith
  have hadj21 : (1417 / 1000000 : ℝ) ≤ H.adjugate 2 1 ∧ H.adjugate 2 1 ≤ (711 / 500000 : ℝ) := by
    have hp1 := iv_mul_rounded (-89 / 500000 : ℝ) (-11 / 62500 : ℝ)
      ⟨hH00l, hH00u⟩ ⟨hH21.symm ▸ hH12l, hH21.symm ▸ hH12u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hp2 := iv_mul_rounded (1241 / 1000000 : ℝ) (311 / 250000 : ℝ)
      ⟨hH01l, hH01u⟩ ⟨hH20.symm ▸ hH02l, hH20.symm ▸ hH02u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [Matrix.adjugate_fin_three]
    change _ ≤ -(H 0 0 * H 2 1) + H 0 1 * H 2 0 ∧ -(H 0 0 * H 2 1) + H 0 1 * H 2 0 ≤ _
    dsimp only [H]; constructor <;> linarith
  have hadj22 : (69843 / 500000 : ℝ) ≤ H.adjugate 2 2 ∧ H.adjugate 2 2 ≤ (28033 / 200000 : ℝ) := by
    have hp1 := iv_mul_rounded (91541 / 250000 : ℝ) (366439 / 1000000 : ℝ)
      ⟨hH00l, hH00u⟩ ⟨hH11l, hH11u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hp2 := iv_mul_rounded (113137 / 500000 : ℝ) (113239 / 500000 : ℝ)
      ⟨hH01l, hH01u⟩ ⟨hH01_eq ▸ hH01l, hH01_eq ▸ hH01u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [Matrix.adjugate_fin_three]
    change _ ≤ H 0 0 * H 1 1 - H 0 1 * H 1 0 ∧ H 0 0 * H 1 1 - H 0 1 * H 1 0 ≤ _
    dsimp only [H]
    constructor <;> linarith
  exact ⟨hadj00.1, hadj00.2, hadj01.1, hadj01.2, hadj02.1, hadj02.2,
    hadj10.1, hadj10.2, hadj11.1, hadj11.2, hadj12.1, hadj12.2,
    hadj20.1, hadj20.2, hadj21.1, hadj21.2, hadj22.1, hadj22.2⟩

/-- There exists a $3 \times 3$ symmetric matrix $A[x; z]$ where the exact solution $\delta$ of
$H(x)\delta = -D(x)\ell(x)$ is not a descent direction for $f$, i.e., $\nabla f(x)' \delta > 0$. -/
theorem exists_hessian_logResidual_nonDescent_fin3 :
    ∃ (z : Fin (strictLowerDim 3) → ℝ) (x δ : Fin 3 → ℝ),
      (hessianMat z x) *ᵥ δ =
        -(Matrix.diagonal (fun i ↦ (matExp (symmWithDiag z x)) i i) *ᵥ logDiagResidual z x) ∧
      0 < ∑ i : Fin 3, ((matExp (symmWithDiag z x)) i i - 1) * δ i := by
  let z := vecl witMat
  let x := witMat.diag
  have hAzx : symmWithDiag z x = witMat := symmWithDiag_vecl_diag witMat_isSymm
  let H := hessianMat z x
  let d : Fin 3 → ℝ := fun i ↦ (matExp (symmWithDiag z x)) i i
  let rhs : Fin 3 → ℝ := -(Matrix.diagonal d *ᵥ logDiagResidual z x)
  have hH_pd : H.PosDef := posDef_hessianMat z x
  have hH_det_pos : 0 < H.det := hH_pd.det_pos
  let δ : Fin 3 → ℝ := H⁻¹ *ᵥ rhs
  have hsol : H *ᵥ δ = rhs := by
    have hunit : IsUnit H.det := isUnit_iff_ne_zero.mpr (ne_of_gt hH_det_pos)
    calc H *ᵥ (H⁻¹ *ᵥ rhs) = (H * H⁻¹) *ᵥ rhs := by rw [Matrix.mulVec_mulVec]
      _ = (1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ rhs := by rw [Matrix.mul_nonsing_inv H hunit]
      _ = rhs := by simp
  refine ⟨z, x, δ, hsol, ?_⟩
  have hdet_mul : H.det * (∑ i : Fin 3, (d i - 1) * δ i) =
      ∑ i : Fin 3, (d i - 1) * (H.adjugate *ᵥ rhs) i := by
    have hadj : H.adjugate *ᵥ rhs = H.det • δ := by
      have hmul : H.adjugate * H = H.det • (1 : Matrix (Fin 3) (Fin 3) ℝ) := Matrix.adjugate_mul H
      calc H.adjugate *ᵥ rhs = H.adjugate *ᵥ (H *ᵥ δ) := by rw [hsol]
        _ = (H.adjugate * H) *ᵥ δ := by rw [Matrix.mulVec_mulVec]
        _ = (H.det • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ δ := by rw [hmul]
        _ = H.det • δ := by simp [Matrix.smul_mulVec]
    rw [hadj]
    simp [Finset.mul_sum, mul_left_comm]
  suffices hpos : 0 < ∑ i : Fin 3, (d i - 1) * (H.adjugate *ᵥ rhs) i by
    exact pos_of_mul_pos_right (hdet_mul.symm ▸ hpos) (le_of_lt hH_det_pos)
  have hd_eq : d = fun i ↦ (matExp witMat) i i := by ext i; simp [d, hAzx]
  obtain ⟨hd0l, hd0u, hd1l, hd1u, hd2l, hd2u⟩ := wit_diag_bounds
  rw [← hd_eq] at hd0l hd0u hd1l hd1u hd2l hd2u
  obtain ⟨hr0l, hr0u, hr1l, hr1u, hr2l, hr2u⟩ := wit_rhs_bounds
  obtain ⟨ha00l, ha00u, ha01l, ha01u, ha02l, ha02u,
    ha10l, ha10u, ha11l, ha11u, ha12l, ha12u,
    ha20l, ha20u, ha21l, ha21u, ha22l, ha22u⟩ := wit_adjugate_bounds
  dsimp only [H, rhs, d, z, x] at *
  have har0 : (177 / 500000 : ℝ) ≤ (H.adjugate *ᵥ rhs) 0 ∧
      (H.adjugate *ᵥ rhs) 0 ≤ (83 / 200000 : ℝ) := by
    have p0 := iv_mul_rounded (33 / 250000 : ℝ) (93 / 500000 : ℝ) ⟨ha00l, ha00u⟩ ⟨hr0l, hr0u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have p1 := iv_mul_rounded (71 / 250000 : ℝ) (289 / 1000000 : ℝ) ⟨ha01l, ha01u⟩ ⟨hr1l, hr1u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have p2 := iv_mul_rounded (-31 / 500000 : ℝ) (-3 / 50000 : ℝ) ⟨ha02l, ha02u⟩ ⟨hr2l, hr2u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    dsimp only [H, rhs, d, z, x]
    constructor <;> linarith
  have har1 : (-89 / 500000 : ℝ) ≤ (H.adjugate *ᵥ rhs) 1 ∧
      (H.adjugate *ᵥ rhs) 1 ≤ (-19 / 125000 : ℝ) := by
    have p0 := iv_mul_rounded (-59 / 1000000 : ℝ) (-41 / 1000000 : ℝ) ⟨ha10l, ha10u⟩ ⟨hr0l, hr0u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have p1 := iv_mul_rounded (-69 / 500000 : ℝ) (-33 / 250000 : ℝ) ⟨ha11l, ha11u⟩ ⟨hr1l, hr1u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have p2 := iv_mul_rounded (19 / 1000000 : ℝ) (21 / 1000000 : ℝ) ⟨ha12l, ha12u⟩ ⟨hr2l, hr2u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    dsimp only [H, rhs, d, z, x]
    constructor <;> linarith
  have har2 : (-1241 / 1000000 : ℝ) ≤ (H.adjugate *ᵥ rhs) 2 ∧
      (H.adjugate *ᵥ rhs) 2 ≤ (-847 / 1000000 : ℝ) := by
    have p0 := iv_mul_rounded (-609 / 500000 : ℝ) (-109 / 125000 : ℝ) ⟨ha20l, ha20u⟩ ⟨hr0l, hr0u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have p1 := iv_mul_rounded (-983 / 500000 : ℝ) (-489 / 250000 : ℝ) ⟨ha21l, ha21u⟩ ⟨hr1l, hr1u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have p2 := iv_mul_rounded (1943 / 1000000 : ℝ) (1981 / 1000000 : ℝ) ⟨ha22l, ha22u⟩ ⟨hr2l, hr2u⟩
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    dsimp only [H, rhs, d, z, x]
    constructor <;> linarith
  have hdm0 : (-2811 / 10000 : ℝ) ≤ d 0 - 1 ∧ d 0 - 1 ≤ (-14041 / 50000 : ℝ) :=
    ⟨by linarith, by linarith⟩
  have hdm1 : (9969 / 10000 : ℝ) ≤ d 1 - 1 ∧ d 1 - 1 ≤ (19953 / 20000 : ℝ) :=
    ⟨by linarith, by linarith⟩
  have hdm2 : (-9977 / 10000 : ℝ) ≤ d 2 - 1 ∧ d 2 - 1 ≤ (-12471 / 12500 : ℝ) :=
    ⟨by linarith, by linarith⟩
  have ht0 := iv_mul_rounded (-117 / 1000000 : ℝ) (-99 / 1000000 : ℝ) hdm0 har0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ht1 := iv_mul_rounded (-178 / 1000000 : ℝ) (-151 / 1000000 : ℝ) hdm1 har1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have ht2 := iv_mul_rounded (845 / 1000000 : ℝ) (1239 / 1000000 : ℝ) hdm2 har2
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [Fin.sum_univ_three]
  linarith

end NonDescentWitness

end Papers.arxiv_2609_19028
