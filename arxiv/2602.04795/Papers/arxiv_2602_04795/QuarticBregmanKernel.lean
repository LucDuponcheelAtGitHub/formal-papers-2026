module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Vu Thanh, Nicolas Gillis,
   "Maximum-Volume Nonnegative Matrix Factorization", arXiv:2602.04795 (v1),
   https://arxiv.org/abs/2602.04795. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Optimization.FirstOrder.RelativeSmoothness
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.Matrix.Frobenius

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Scaled Quartic-Quadratic Bregman Distance Kernel

Formalization under standard Lean axioms of the scaled quartic-quadratic distance kernel
$h(H) = \frac{\alpha}{4}\|H\|^4 + \frac{\sigma}{2}\|H\|^2$ and its Bregman divergence calculus
from Section 3.2 of Olivier Vu Thanh and Nicolas Gillis,
*Maximum-Volume Nonnegative Matrix Factorization* (`arXiv:2602.04795v1`).

## Main declarations

- **Scaled quartic-quadratic kernel and gradient**: `quarticSurrogateKernel`,
  `quarticSurrogateKernel_def`, `quarticSurrogateKernel_zero`, `quarticSurrogateKernel_neg`,
  `quarticSurrogateKernel_eq_quarticKernel`, `quarticSurrogateKernelGrad`,
  `quarticSurrogateKernelGrad_def`, `quarticSurrogateKernelGrad_zero`,
  `quarticSurrogateKernelGrad_neg`.
- **Differential and Bregman calculus**: `hasFDerivAt_quarticSurrogateKernel`,
  `contDiff_quarticSurrogateKernel`, `bregmanDivergence_quarticSurrogateKernel`,
  `bregmanDivergence_quarticSurrogateKernel_eq_sum_sq`,
  `bregmanDivergence_quarticSurrogateKernel_ge_twelfth`, `secondDeriv_quarticSurrogateKernel_eq`,
  `strongConvexOn_quarticSurrogateKernel`, `strictConvexOn_quarticSurrogateKernel`.
- **Frobenius matrix specializations**: `contDiff_norm_sq_frob`,
  `contDiff_quarticSurrogateKernel_frob`, `hasGradientAt_quarticSurrogateKernel_frob`,
  `bregmanDivergence_quarticSurrogateKernel_frob`,
  `bregmanDivergence_quarticSurrogateKernel_ge_twelfth_frob`,
  `strictConvexOn_quarticSurrogateKernel_frob`.

## Source correspondence

- `MaxVol-NMF-arXiv.tex` (`arXiv:2602.04795v1`, Section 3.2):
  - Bregman distance definition and quartic-quadratic distance kernel $h$:
    `quarticSurrogateKernel`, `quarticSurrogateKernelGrad`, `hasFDerivAt_quarticSurrogateKernel`,
    `bregmanDivergence_quarticSurrogateKernel`,
    `bregmanDivergence_quarticSurrogateKernel_eq_sum_sq`,
    `bregmanDivergence_quarticSurrogateKernel_ge_twelfth`, `secondDeriv_quarticSurrogateKernel_eq`,
    `strongConvexOn_quarticSurrogateKernel`, `strictConvexOn_quarticSurrogateKernel`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_04795

open Filter Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Private Frobenius and Second-Derivative Helpers -/

section PrivateHelpers

private lemma frob_ips_smul_eq {r n : ℕ} (c : ℝ) (A : Matrix (Fin r) (Fin n) ℝ) :
    @HSMul.hSMul ℝ (Matrix (Fin r) (Fin n) ℝ) (Matrix (Fin r) (Fin n) ℝ)
      (@instHSMul ℝ (Matrix (Fin r) (Fin n) ℝ)
        (@DistribMulAction.toDistribSMul ℝ (Matrix (Fin r) (Fin n) ℝ) _ _
          (@Module.toDistribMulAction ℝ (Matrix (Fin r) (Fin n) ℝ) _ _
            (@NormedSpace.toModule ℝ (Matrix (Fin r) (Fin n) ℝ) _ _
              Matrix.frobeniusInnerProductSpace.toNormedSpace))).toSMul) c A =
    c • A := by
  let x₁ : Matrix (Fin r) (Fin n) ℝ :=
    @HSMul.hSMul ℝ (Matrix (Fin r) (Fin n) ℝ) (Matrix (Fin r) (Fin n) ℝ)
      (@instHSMul ℝ (Matrix (Fin r) (Fin n) ℝ)
        (@DistribMulAction.toDistribSMul ℝ (Matrix (Fin r) (Fin n) ℝ) _ _
          (@Module.toDistribMulAction ℝ (Matrix (Fin r) (Fin n) ℝ) _ _
            (@NormedSpace.toModule ℝ (Matrix (Fin r) (Fin n) ℝ) _ _
              Matrix.frobeniusInnerProductSpace.toNormedSpace))).toSMul) c A
  have hdiff : ∀ B : Matrix (Fin r) (Fin n) ℝ, ⟪x₁ - c • A, B⟫_ℝ = 0 := by
    intro B
    have h1 : ⟪x₁, B⟫_ℝ = c * ⟪A, B⟫_ℝ :=
      @inner_smul_left ℝ (Matrix (Fin r) (Fin n) ℝ) _
        Matrix.frobeniusSeminormedAddCommGroup Matrix.frobeniusInnerProductSpace A B c
    have h2 : ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
      rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]
    rw [inner_sub_left, h1, h2, sub_self]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hdiff (x₁ - c • A)))

private lemma frob_smul_inner {r n : ℕ} (c : ℝ) (A B : Matrix (Fin r) (Fin n) ℝ) :
    ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [Matrix.frobenius_inner_smul_left, RCLike.conj_to_real]

private lemma frob_inner_comm {r n : ℕ} (A B : Matrix (Fin r) (Fin n) ℝ) :
    ⟪A, B⟫_ℝ = ⟪B, A⟫_ℝ :=
  real_inner_comm B A

private lemma frob_inner_smul_right {r n : ℕ} (c : ℝ) (A B : Matrix (Fin r) (Fin n) ℝ) :
    ⟪A, c • B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  rw [frob_inner_comm, frob_smul_inner, frob_inner_comm]

private abbrev FrobCLM (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] :=
  E →L[ℝ] F

private noncomputable def mkFrobCLM {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : E → F) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : ℝ) x, f (c • x) = c • f x)
    (C : ℝ) (hC : ∀ x, ‖f x‖ ≤ C * ‖x‖) : FrobCLM E F :=
  LinearMap.mkContinuous { toFun := f, map_add' := hadd, map_smul' := hsmul } C hC

private noncomputable def frobInnerCLM {r n : ℕ}
    (G : Matrix (Fin r) (Fin n) ℝ) : FrobCLM (Matrix (Fin r) (Fin n) ℝ) ℝ :=
  mkFrobCLM (fun Δ ↦ ⟪G, Δ⟫_ℝ) (inner_add_right G)
    (fun c Δ ↦ frob_inner_smul_right c G Δ) ‖G‖ (norm_inner_le_norm G)

@[simp]
private lemma frobInnerCLM_apply {r n : ℕ}
    (G Δ : Matrix (Fin r) (Fin n) ℝ) : frobInnerCLM G Δ = ⟪G, Δ⟫_ℝ := rfl

private lemma hasGradientAt_of_hasFDerivAt_frobInnerCLM {r n : ℕ}
    {F : Matrix (Fin r) (Fin n) ℝ → ℝ} {G X : Matrix (Fin r) (Fin n) ℝ}
    (h : HasFDerivAt F (frobInnerCLM G) X) :
    HasGradientAt F G X := by
  rw [hasFDerivAt_iff_isLittleO] at h; rw [hasGradientAt_iff_isLittleO]
  simpa only [frobInnerCLM_apply] using h

private noncomputable def frobIdCLM (r n : ℕ) :
    FrobCLM (Matrix (Fin r) (Fin n) ℝ) (Matrix (Fin r) (Fin n) ℝ) :=
  mkFrobCLM (fun U ↦ U) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 1 (fun U ↦ by rw [one_mul])

@[simp]
private lemma frobIdCLM_apply {r n : ℕ} (U : Matrix (Fin r) (Fin n) ℝ) :
    frobIdCLM r n U = U := rfl

private noncomputable def frobSmulRightCLM {r n : ℕ}
    (Z Y : Matrix (Fin r) (Fin n) ℝ) :
    FrobCLM (Matrix (Fin r) (Fin n) ℝ) (Matrix (Fin r) (Fin n) ℝ) :=
  mkFrobCLM (fun U ↦ ⟪Z, U⟫_ℝ • Y)
    (fun U V ↦ by rw [inner_add_right, add_smul])
    (fun c U ↦ by rw [frob_inner_smul_right, smul_smul])
    (‖Z‖ * ‖Y‖)
    (fun U ↦ by
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm Z U) (norm_nonneg Y)).trans_eq
        (by ring))

@[simp]
private lemma frobSmulRightCLM_apply {r n : ℕ}
    (Z Y U : Matrix (Fin r) (Fin n) ℝ) : frobSmulRightCLM Z Y U = ⟪Z, U⟫_ℝ • Y := rfl

private noncomputable def frobCoordCLM {r n : ℕ} (i : Fin r) (j : Fin n) :
    FrobCLM (Matrix (Fin r) (Fin n) ℝ) ℝ :=
  mkFrobCLM (fun U ↦ U i j) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) 1
    (fun U ↦ by rw [one_mul, Real.norm_eq_abs]; exact Matrix.norm_apply_le_frobenius_norm U i j)

@[simp]
private lemma frobCoordCLM_apply {r n : ℕ} (i : Fin r) (j : Fin n)
    (U : Matrix (Fin r) (Fin n) ℝ) : frobCoordCLM i j U = U i j := rfl

private lemma hasFDerivAt_of_norm_sub_le_gen {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : E → F} {L : E →L[ℝ] F} {x : E} {b : E → ℝ}
    (hb : Continuous b) (hle : ∀ u : E, ‖f (x + u) - f x - L u‖ ≤ b u * ‖u‖ ^ 2) :
    HasFDerivAt f L x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  have hpow : (fun u : E ↦ ‖u‖ ^ 2) =o[𝓝 0] (fun u : E ↦ ‖u‖) :=
    (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2)).comp_tendsto tendsto_norm_zero
  have hbO : b =O[𝓝 0] (fun _ : E ↦ (1 : ℝ)) :=
    Asymptotics.isBigO_const_of_tendsto (hb.tendsto 0) one_ne_zero
  have ho : (fun u : E ↦ |b u| * ‖u‖ ^ 2) =o[𝓝 0] (fun u : E ↦ u) := by
    have h1 : (fun u : E ↦ ‖b u‖ * ‖u‖ ^ 2) =o[𝓝 0] (fun u : E ↦ ‖u‖) := by
      simpa only [one_mul] using hbO.norm_left.mul_isLittleO hpow
    simpa only [Real.norm_eq_abs] using
      h1.trans_isBigO (Asymptotics.isBigO_refl (fun u : E ↦ u) (𝓝 0)).norm_left
  refine (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun u ↦ ?_)).trans_isLittleO ho
  simpa [one_mul] using
    (hle u).trans (mul_le_mul_of_nonneg_right (le_abs_self (b u)) (sq_nonneg ‖u‖))

private lemma frob_norm_sq_eq_sum {r n : ℕ} (W : Matrix (Fin r) (Fin n) ℝ) :
    ‖W‖ ^ 2 = ∑ i : Fin r, ∑ j : Fin n, W i j * W i j := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
  simp [sq]

private lemma norm_quarticGrad_rem_le {r n : ℕ} (alpha : ℝ)
    (Z V : Matrix (Fin r) (Fin n) ℝ) :
    ‖(alpha * ‖V‖ ^ 2) • Z + (2 * alpha * ⟪Z, V⟫_ℝ + alpha * ‖V‖ ^ 2) • V‖ ≤
      (3 * |alpha| * ‖Z‖ + |alpha| * ‖V‖) * ‖V‖ ^ 2 := by
  have hcs : |⟪Z, V⟫_ℝ| ≤ ‖Z‖ * ‖V‖ := abs_real_inner_le_norm Z V
  calc ‖(alpha * ‖V‖ ^ 2) • Z + (2 * alpha * ⟪Z, V⟫_ℝ + alpha * ‖V‖ ^ 2) • V‖
      ≤ ‖(alpha * ‖V‖ ^ 2) • Z‖ + ‖(2 * alpha * ⟪Z, V⟫_ℝ + alpha * ‖V‖ ^ 2) • V‖ :=
        norm_add_le _ _
    _ = |alpha * ‖V‖ ^ 2| * ‖Z‖ + |2 * alpha * ⟪Z, V⟫_ℝ + alpha * ‖V‖ ^ 2| * ‖V‖ := by
        simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ (|alpha| * ‖V‖ ^ 2) * ‖Z‖ +
          (2 * |alpha| * (‖Z‖ * ‖V‖) + |alpha| * ‖V‖ ^ 2) * ‖V‖ := by
        gcongr
        · rw [abs_mul, abs_of_nonneg (sq_nonneg ‖V‖)]
        · refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            exact mul_le_mul_of_nonneg_left hcs (by positivity)
          · rw [abs_mul, abs_of_nonneg (sq_nonneg ‖V‖)]
    _ = (3 * |alpha| * ‖Z‖ + |alpha| * ‖V‖) * ‖V‖ ^ 2 := by ring

private lemma secondDeriv_eval_of_hasFDerivAt_frob {r n : ℕ}
    {f : Matrix (Fin r) (Fin n) ℝ → ℝ}
    {g : Matrix (Fin r) (Fin n) ℝ → Matrix (Fin r) (Fin n) ℝ}
    {H : Matrix (Fin r) (Fin n) ℝ →
      FrobCLM (Matrix (Fin r) (Fin n) ℝ) (Matrix (Fin r) (Fin n) ℝ)}
    (hg : ∀ x, HasFDerivAt f (frobInnerCLM (g x)) x)
    (hH : ∀ x, HasFDerivAt g (H x) x) (x u : Matrix (Fin r) (Fin n) ℝ) :
    fderiv ℝ (fderiv ℝ f) x u u = ⟪H x u, u⟫_ℝ := by
  let innerCLM : FrobCLM (Matrix (Fin r) (Fin n) ℝ) (FrobCLM (Matrix (Fin r) (Fin n) ℝ) ℝ) :=
    mkFrobCLM frobInnerCLM
      (fun a b ↦ ContinuousLinearMap.ext fun v ↦ inner_add_left a b v)
      (fun c a ↦ ContinuousLinearMap.ext fun v ↦ by
        simp only [frobInnerCLM_apply, smul_apply, smul_eq_mul, frob_smul_inner])
      1 (fun a ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦
        (norm_inner_le_norm a v).trans_eq (by ring))
  have hfd : fderiv ℝ f = fun z ↦ innerCLM (g z) := funext fun z ↦ (hg z).fderiv
  rw [hfd]
  have h2 := (innerCLM.hasFDerivAt (x := g x)).comp x (hH x)
  exact congrArg (fun L : FrobCLM (Matrix (Fin r) (Fin n) ℝ)
    (FrobCLM (Matrix (Fin r) (Fin n) ℝ) ℝ) ↦ L u u) h2.fderiv

end PrivateHelpers

/-! ### Scaled Quartic-Quadratic Kernel and Bregman Divergence -/

section QuarticSurrogateKernel

/-- Scaled quartic-quadratic Bregman distance kernel
`h(H) = (alpha / 4) * ‖H‖ ^ 4 + (sigma / 2) * ‖H‖ ^ 2`. -/
noncomputable def quarticSurrogateKernel {E : Type*} [NormedAddCommGroup E]
    (alpha sigma : ℝ) (H : E) : ℝ :=
  (alpha / 4 : ℝ) * ‖H‖ ^ 4 + (sigma / 2 : ℝ) * ‖H‖ ^ 2

/-- Definitional unfolding of `quarticSurrogateKernel`. -/
theorem quarticSurrogateKernel_def {E : Type*} [NormedAddCommGroup E]
    (alpha sigma : ℝ) (H : E) :
    quarticSurrogateKernel alpha sigma H =
      (alpha / 4 : ℝ) * ‖H‖ ^ 4 + (sigma / 2 : ℝ) * ‖H‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem quarticSurrogateKernel_zero {E : Type*} [NormedAddCommGroup E] (alpha sigma : ℝ) :
    quarticSurrogateKernel alpha sigma (0 : E) = 0 := by
  simp [quarticSurrogateKernel_def]

@[simp, grind =]
theorem quarticSurrogateKernel_neg {E : Type*} [NormedAddCommGroup E]
    (alpha sigma : ℝ) (H : E) :
    quarticSurrogateKernel alpha sigma (-H) = quarticSurrogateKernel alpha sigma H := by
  simp [quarticSurrogateKernel_def]

/-- Relation between `quarticSurrogateKernel` and `Optimization.quarticKernel`. -/
theorem quarticSurrogateKernel_eq_quarticKernel {E : Type*} [NormedAddCommGroup E]
    (alpha sigma : ℝ) (H : E) :
    quarticSurrogateKernel alpha sigma H =
      alpha * Optimization.quarticKernel H + ((sigma - alpha) / 2 : ℝ) * ‖H‖ ^ 2 := by
  rw [quarticSurrogateKernel_def, Optimization.quarticKernel_def]
  ring

/-- Gradient of `quarticSurrogateKernel`: `∇h(H) = (alpha * ‖H‖ ^ 2 + sigma) • H`. -/
noncomputable def quarticSurrogateKernelGrad {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (alpha sigma : ℝ) (H : E) : E :=
  (alpha * ‖H‖ ^ 2 + sigma) • H

/-- Definitional unfolding of `quarticSurrogateKernelGrad`. -/
theorem quarticSurrogateKernelGrad_def {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (alpha sigma : ℝ) (H : E) :
    quarticSurrogateKernelGrad alpha sigma H = (alpha * ‖H‖ ^ 2 + sigma) • H :=
  rfl

@[simp, grind =]
theorem quarticSurrogateKernelGrad_zero {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (alpha sigma : ℝ) :
    quarticSurrogateKernelGrad alpha sigma (0 : E) = 0 := by
  simp [quarticSurrogateKernelGrad_def]

@[simp, grind =]
theorem quarticSurrogateKernelGrad_neg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (alpha sigma : ℝ) (H : E) :
    quarticSurrogateKernelGrad alpha sigma (-H) = -quarticSurrogateKernelGrad alpha sigma H := by
  simp [quarticSurrogateKernelGrad_def]

/-- Fréchet derivative of `quarticSurrogateKernel alpha sigma` at `H` on a real inner product
space. -/
theorem hasFDerivAt_quarticSurrogateKernel {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (alpha sigma : ℝ) (H : E) :
    HasFDerivAt (quarticSurrogateKernel alpha sigma)
      (innerSL ℝ (quarticSurrogateKernelGrad alpha sigma H)) H := by
  have hfun : quarticSurrogateKernel alpha sigma =
      fun z : E ↦ alpha * Optimization.quarticKernel z +
        (sigma - alpha) * ((1 / 2 : ℝ) * ‖z‖ ^ 2) := by
    ext z; rw [quarticSurrogateKernel_eq_quarticKernel]; ring
  rw [hfun]
  convert ((Optimization.hasFDerivAt_quarticKernel H).const_mul alpha).add
    ((hasFDerivAt_half_norm_sq H).const_mul (sigma - alpha)) using 1
  ext v
  simp only [quarticSurrogateKernelGrad_def, Optimization.quarticKernelGrad_def,
    add_apply, smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
  ring

/-- Smoothness (`ContDiff ℝ ⊤`) of the squared Frobenius norm on finite real matrices. -/
theorem contDiff_norm_sq_frob (r n : ℕ) :
    ContDiff ℝ ⊤ (fun Z : Matrix (Fin r) (Fin n) ℝ ↦ ‖Z‖ ^ 2) := by
  have hnsq : (fun Z : Matrix (Fin r) (Fin n) ℝ ↦ ‖Z‖ ^ 2) =
      fun Z ↦ ∑ i : Fin r, ∑ j : Fin n, (frobCoordCLM i j Z) ^ 2 := by
    ext Z
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      simp [frobCoordCLM_apply, sq]
  rw [hnsq]
  exact ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ (frobCoordCLM i j).contDiff.pow 2

/-- Smoothness (`ContDiff ℝ ⊤`) of `quarticSurrogateKernel` on Frobenius-normed matrices. -/
theorem contDiff_quarticSurrogateKernel_frob {r n : ℕ} (alpha sigma : ℝ) :
    ContDiff ℝ ⊤ (quarticSurrogateKernel alpha sigma : Matrix (Fin r) (Fin n) ℝ → ℝ) := by
  have hcd := contDiff_norm_sq_frob r n
  have hfun : (quarticSurrogateKernel alpha sigma : Matrix (Fin r) (Fin n) ℝ → ℝ) =
      fun z ↦ (alpha / 4 : ℝ) * (‖z‖ ^ 2) ^ 2 + (sigma / 2 : ℝ) * ‖z‖ ^ 2 := by
    ext z; rw [quarticSurrogateKernel_def]; ring
  rw [hfun]
  exact (contDiff_const.mul (hcd.pow 2)).add (contDiff_const.mul hcd)

private lemma hasFDerivAt_quarticSurrogateKernel_frob {r n : ℕ}
    (alpha sigma : ℝ) (H : Matrix (Fin r) (Fin n) ℝ) :
    HasFDerivAt (quarticSurrogateKernel alpha sigma)
      (frobInnerCLM (quarticSurrogateKernelGrad alpha sigma H)) H := by
  have hnsq : ∀ Z : Matrix (Fin r) (Fin n) ℝ,
      HasFDerivAt (fun W : Matrix (Fin r) (Fin n) ℝ ↦ ‖W‖ ^ 2)
        (frobInnerCLM ((2 : ℝ) • Z)) Z := fun Z ↦ by
    have hfun : (fun W : Matrix (Fin r) (Fin n) ℝ ↦ ‖W‖ ^ 2) =
        ∑ i : Fin r, ∑ j : Fin n, fun W : Matrix (Fin r) (Fin n) ℝ ↦ (frobCoordCLM i j W) ^ 2 := by
      ext W
      rw [frob_norm_sq_eq_sum]
      simp only [Finset.sum_apply, frobCoordCLM_apply, sq]
    rw [hfun]
    refine (HasFDerivAt.sum fun i _ ↦ HasFDerivAt.sum fun j _ ↦
      (frobCoordCLM i j).hasFDerivAt.pow 2).congr_fderiv ?_
    ext U
    simp only [sum_apply, smul_apply, frobCoordCLM_apply, frobInnerCLM_apply,
      Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hfun : (quarticSurrogateKernel alpha sigma : Matrix (Fin r) (Fin n) ℝ → ℝ) =
      fun z ↦ (alpha / 4 : ℝ) * (‖z‖ ^ 2) ^ 2 + (sigma / 2 : ℝ) * ‖z‖ ^ 2 := by
    ext z; rw [quarticSurrogateKernel_def]; ring
  rw [hfun]
  refine ((((hnsq H).pow 2).const_mul (alpha / 4)).add
    ((hnsq H).const_mul (sigma / 2))).congr_fderiv ?_
  ext U
  simp only [add_apply, smul_apply, frobInnerCLM_apply, quarticSurrogateKernelGrad_def,
    smul_eq_mul, frob_smul_inner]
  ring

/-- Frobenius gradient of `quarticSurrogateKernel` on finite real matrices. -/
theorem hasGradientAt_quarticSurrogateKernel_frob {r n : ℕ}
    (alpha sigma : ℝ) (H : Matrix (Fin r) (Fin n) ℝ) :
    HasGradientAt (quarticSurrogateKernel alpha sigma)
      (quarticSurrogateKernelGrad alpha sigma H) H :=
  hasGradientAt_of_hasFDerivAt_frobInnerCLM (hasFDerivAt_quarticSurrogateKernel_frob alpha sigma H)

/-- Smoothness (`ContDiff ℝ ⊤`) of `quarticSurrogateKernel alpha sigma` on any real inner product
space. -/
theorem contDiff_quarticSurrogateKernel {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (alpha sigma : ℝ) :
    ContDiff ℝ ⊤ (quarticSurrogateKernel alpha sigma : E → ℝ) := by
  have hfun : (quarticSurrogateKernel alpha sigma : E → ℝ) =
      fun z ↦ (alpha / 4 : ℝ) * (‖z‖ ^ 2) ^ 2 + (sigma / 2 : ℝ) * ‖z‖ ^ 2 := by
    ext z; rw [quarticSurrogateKernel_def]; ring
  rw [hfun]
  exact (contDiff_const.mul ((contDiff_norm_sq ℝ).pow 2)).add
    (contDiff_const.mul (contDiff_norm_sq ℝ))

/-- Explicit Bregman divergence formula for `quarticSurrogateKernel` on a real inner product
space. -/
theorem bregmanDivergence_quarticSurrogateKernel {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (alpha sigma : ℝ) (H Hk : E) :
    bregmanDivergence (quarticSurrogateKernel alpha sigma) H Hk =
      quarticSurrogateKernel alpha sigma H - quarticSurrogateKernel alpha sigma Hk -
        ⟪quarticSurrogateKernelGrad alpha sigma Hk, H - Hk⟫_ℝ := by
  rw [(hasFDerivAt_quarticSurrogateKernel alpha sigma Hk).bregmanDivergence_eq,
    innerSL_apply_apply]

/-- Explicit Bregman divergence formula for `quarticSurrogateKernel` on Frobenius-normed
matrices. -/
theorem bregmanDivergence_quarticSurrogateKernel_frob {r n : ℕ}
    (alpha sigma : ℝ) (H Hk : Matrix (Fin r) (Fin n) ℝ) :
    bregmanDivergence (quarticSurrogateKernel alpha sigma) H Hk =
      quarticSurrogateKernel alpha sigma H - quarticSurrogateKernel alpha sigma Hk -
        ⟪quarticSurrogateKernelGrad alpha sigma Hk, H - Hk⟫_ℝ := by
  rw [(hasFDerivAt_quarticSurrogateKernel_frob alpha sigma Hk).bregmanDivergence_eq,
    frobInnerCLM_apply]

/-- Sum-of-squares representation of the Bregman divergence of `quarticSurrogateKernel`. -/
theorem bregmanDivergence_quarticSurrogateKernel_eq_sum_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (alpha sigma : ℝ) (H Hk : E) :
    bregmanDivergence (quarticSurrogateKernel alpha sigma) H Hk =
      (alpha / 4 : ℝ) * (2 * ⟪Hk, H - Hk⟫_ℝ + ‖H - Hk‖ ^ 2) ^ 2 +
        ((alpha * ‖Hk‖ ^ 2 + sigma) / 2 : ℝ) * ‖H - Hk‖ ^ 2 := by
  rw [bregmanDivergence_quarticSurrogateKernel, quarticSurrogateKernel_def,
    quarticSurrogateKernel_def, quarticSurrogateKernelGrad_def]
  set U : E := H - Hk
  have hnsq : ‖H‖ ^ 2 = ‖Hk‖ ^ 2 + 2 * ⟪Hk, U⟫_ℝ + ‖U‖ ^ 2 := by
    rw [show H = Hk + U by simp only [U]; abel, norm_add_sq_real]
  have hn4 : ‖H‖ ^ 4 = (‖Hk‖ ^ 2 + 2 * ⟪Hk, U⟫_ℝ + ‖U‖ ^ 2) ^ 2 := by
    rw [show ‖H‖ ^ 4 = (‖H‖ ^ 2) ^ 2 by ring, hnsq]
  rw [hn4, hnsq, real_inner_smul_left]
  ring

/-- Coercive quartic-quadratic lower bound on
`bregmanDivergence (quarticSurrogateKernel alpha sigma)` for `0 ≤ alpha` and `0 ≤ sigma`. -/
theorem bregmanDivergence_quarticSurrogateKernel_ge_twelfth {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {alpha sigma : ℝ}
    (halpha : 0 ≤ alpha) (hsigma : 0 ≤ sigma) (H Hk : E) :
    (alpha / 12 : ℝ) * ‖H - Hk‖ ^ 4 + (sigma / 2 : ℝ) * ‖H - Hk‖ ^ 2 ≤
      bregmanDivergence (quarticSurrogateKernel alpha sigma) H Hk := by
  rw [bregmanDivergence_quarticSurrogateKernel_eq_sum_sq]
  set b : ℝ := ⟪Hk, H - Hk⟫_ℝ
  set c : ℝ := ‖H - Hk‖ ^ 2
  have hcs : b ^ 2 ≤ ‖Hk‖ ^ 2 * c := by
    simpa [b, c, sq_abs, mul_pow] using
      pow_le_pow_left₀ (abs_nonneg b) (abs_real_inner_le_norm Hk (H - Hk)) 2
  have hpoly : (1 / 3 : ℝ) * c ^ 2 ≤ (2 * b + c) ^ 2 + 2 * ‖Hk‖ ^ 2 * c := by
    nlinarith [sq_nonneg (b + (1 / 3 : ℝ) * c)]
  have h1 : (alpha / 12 : ℝ) * ‖H - Hk‖ ^ 4 ≤
      (alpha / 4 : ℝ) * (2 * b + c) ^ 2 + (alpha * ‖Hk‖ ^ 2 / 2 : ℝ) * c := by
    rw [show ‖H - Hk‖ ^ 4 = c ^ 2 by simp [c]; ring]
    nlinarith
  have hsig : 0 ≤ (sigma / 2 : ℝ) * c := mul_nonneg (div_nonneg hsigma (by norm_num)) (sq_nonneg _)
  nlinarith

/-- Coercive quartic-quadratic lower bound on `bregmanDivergence` of `quarticSurrogateKernel`
for Frobenius-normed matrices. -/
theorem bregmanDivergence_quarticSurrogateKernel_ge_twelfth_frob {r n : ℕ}
    {alpha sigma : ℝ} (halpha : 0 ≤ alpha) (hsigma : 0 ≤ sigma)
    (H Hk : Matrix (Fin r) (Fin n) ℝ) :
    (alpha / 12 : ℝ) * ‖H - Hk‖ ^ 4 + (sigma / 2 : ℝ) * ‖H - Hk‖ ^ 2 ≤
      bregmanDivergence (quarticSurrogateKernel alpha sigma) H Hk := by
  rw [bregmanDivergence_quarticSurrogateKernel_frob, quarticSurrogateKernel_def,
    quarticSurrogateKernel_def, quarticSurrogateKernelGrad_def, frob_smul_inner]
  set U : Matrix (Fin r) (Fin n) ℝ := H - Hk
  have hnsq : ‖H‖ ^ 2 = ‖Hk‖ ^ 2 + 2 * ⟪Hk, U⟫_ℝ + ‖U‖ ^ 2 := by
    rw [show H = Hk + U by simp only [U]; abel, norm_add_sq_real]
  have hn4 : ‖H‖ ^ 4 = (‖Hk‖ ^ 2 + 2 * ⟪Hk, U⟫_ℝ + ‖U‖ ^ 2) ^ 2 := by
    rw [show ‖H‖ ^ 4 = (‖H‖ ^ 2) ^ 2 by ring, hnsq]
  set b : ℝ := ⟪Hk, U⟫_ℝ
  set c : ℝ := ‖U‖ ^ 2
  have hcs : b ^ 2 ≤ ‖Hk‖ ^ 2 * c := by
    simpa [b, c, sq_abs, mul_pow] using
      pow_le_pow_left₀ (abs_nonneg b) (abs_real_inner_le_norm Hk U) 2
  have hpoly : (1 / 3 : ℝ) * c ^ 2 ≤ (2 * b + c) ^ 2 + 2 * ‖Hk‖ ^ 2 * c := by
    nlinarith [sq_nonneg (b + (1 / 3 : ℝ) * c)]
  have h1 : (alpha / 12 : ℝ) * ‖U‖ ^ 4 ≤
      (alpha / 4 : ℝ) * (2 * b + c) ^ 2 + (alpha * ‖Hk‖ ^ 2 / 2 : ℝ) * c := by
    rw [show ‖U‖ ^ 4 = c ^ 2 by simp [c]; ring]
    nlinarith
  have hsig : 0 ≤ (sigma / 2 : ℝ) * c := mul_nonneg (div_nonneg hsigma (by norm_num)) (sq_nonneg _)
  have heq : (alpha / 4 : ℝ) * ‖H‖ ^ 4 + (sigma / 2 : ℝ) * ‖H‖ ^ 2 -
      ((alpha / 4 : ℝ) * ‖Hk‖ ^ 4 + (sigma / 2 : ℝ) * ‖Hk‖ ^ 2) -
      (alpha * ‖Hk‖ ^ 2 + sigma) * b =
      (alpha / 4 : ℝ) * (2 * b + c) ^ 2 + ((alpha * ‖Hk‖ ^ 2 + sigma) / 2 : ℝ) * c := by
    rw [hn4, hnsq]
    dsimp only [b, c]
    ring
  rw [heq]
  linarith

/-- Second directional derivative formula for `quarticSurrogateKernel alpha sigma`:
`∇² h(H)[U, U] = alpha * (‖H‖ ^ 2 * ‖U‖ ^ 2 + 2 * ⟪H, U⟫_ℝ ^ 2) + sigma * ‖U‖ ^ 2`. -/
theorem secondDeriv_quarticSurrogateKernel_eq {r n : ℕ}
    (alpha sigma : ℝ) (H U : Matrix (Fin r) (Fin n) ℝ) :
    fderiv ℝ (fderiv ℝ (quarticSurrogateKernel alpha sigma :
      Matrix (Fin r) (Fin n) ℝ → ℝ)) H U U =
      alpha * (‖H‖ ^ 2 * ‖U‖ ^ 2 + 2 * ⟪H, U⟫_ℝ ^ 2) + sigma * ‖U‖ ^ 2 := by
  let hessCLM : Matrix (Fin r) (Fin n) ℝ →
      FrobCLM (Matrix (Fin r) (Fin n) ℝ) (Matrix (Fin r) (Fin n) ℝ) := fun Z ↦
    (alpha * ‖Z‖ ^ 2 + sigma) • frobIdCLM r n + frobSmulRightCLM Z ((2 * alpha) • Z)
  have hgrad : ∀ Z : Matrix (Fin r) (Fin n) ℝ,
      HasFDerivAt (quarticSurrogateKernelGrad alpha sigma) (hessCLM Z) Z := by
    intro Z
    refine hasFDerivAt_of_norm_sub_le_gen (b := fun V ↦ 3 * |alpha| * ‖Z‖ + |alpha| * ‖V‖)
      (by fun_prop) fun V ↦ ?_
    have hrem : quarticSurrogateKernelGrad alpha sigma (Z + V) -
        quarticSurrogateKernelGrad alpha sigma Z - hessCLM Z V =
        (alpha * ‖V‖ ^ 2) • Z + (2 * alpha * ⟪Z, V⟫_ℝ + alpha * ‖V‖ ^ 2) • V := by
      simp only [quarticSurrogateKernelGrad_def, hessCLM, add_apply, smul_apply, frobIdCLM_apply,
        frobSmulRightCLM_apply, norm_add_sq_real]
      module
    rw [hrem]
    exact norm_quarticGrad_rem_le alpha Z V
  rw [secondDeriv_eval_of_hasFDerivAt_frob (hasFDerivAt_quarticSurrogateKernel_frob alpha sigma)
    hgrad H U]
  simp only [hessCLM, add_apply, smul_apply, frobIdCLM_apply, frobSmulRightCLM_apply,
    inner_add_left, frob_smul_inner, real_inner_self_eq_norm_sq]
  ring

/-- For `0 ≤ alpha` and `0 ≤ sigma`, `quarticSurrogateKernel alpha sigma` is `sigma`-strongly
convex on `Set.univ`. -/
theorem strongConvexOn_quarticSurrogateKernel {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {alpha sigma : ℝ}
    (halpha : 0 ≤ alpha) (hsigma : 0 ≤ sigma) :
    StrongConvexOn (Set.univ : Set E) sigma (quarticSurrogateKernel alpha sigma) := by
  rw [strongConvexOn_iff_tangent_le_of_hasFDerivWithinAt convex_univ
    (fun x _ ↦ (hasFDerivAt_quarticSurrogateKernel alpha sigma x).hasFDerivWithinAt)]
  intro x _ y _
  simp only [innerSL_apply_apply]
  have hb := bregmanDivergence_quarticSurrogateKernel_ge_twelfth halpha hsigma x y
  rw [bregmanDivergence_quarticSurrogateKernel] at hb
  have hq : 0 ≤ (alpha / 12 : ℝ) * ‖x - y‖ ^ 4 :=
    mul_nonneg (div_nonneg halpha (by norm_num)) (pow_nonneg (norm_nonneg _) 4)
  linarith

/-- For `0 < alpha` and `0 ≤ sigma`, `quarticSurrogateKernel alpha sigma` is strictly convex on
`Set.univ`. -/
theorem strictConvexOn_quarticSurrogateKernel {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {alpha sigma : ℝ}
    (halpha : 0 < alpha) (hsigma : 0 ≤ sigma) :
    StrictConvexOn ℝ (Set.univ : Set E) (quarticSurrogateKernel alpha sigma) := by
  rw [strictConvexOn_univ_iff_bregmanDivergence_pos
    (fun x ↦ (hasFDerivAt_quarticSurrogateKernel alpha sigma x).differentiableAt)]
  intro x y hne
  have hb := bregmanDivergence_quarticSurrogateKernel_ge_twelfth halpha.le hsigma x y
  have hpos : 0 < (alpha / 12 : ℝ) * ‖x - y‖ ^ 4 :=
    mul_pos (div_pos halpha (by norm_num)) (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 4)
  have hsq : 0 ≤ (sigma / 2 : ℝ) * ‖x - y‖ ^ 2 :=
    mul_nonneg (div_nonneg hsigma (by norm_num)) (sq_nonneg _)
  linarith

/-- Strict convexity of `quarticSurrogateKernel alpha sigma` on Frobenius-normed matrices when
`0 < alpha` and `0 ≤ sigma`. -/
theorem strictConvexOn_quarticSurrogateKernel_frob {r n : ℕ}
    {alpha sigma : ℝ} (halpha : 0 < alpha) (hsigma : 0 ≤ sigma) :
    StrictConvexOn ℝ (Set.univ : Set (Matrix (Fin r) (Fin n) ℝ))
      (quarticSurrogateKernel alpha sigma) := by
  refine ⟨convex_univ, fun H₁ _ H₂ _ hne a b ha hb hab ↦ ?_⟩
  have hsc := (strictConvexOn_quarticSurrogateKernel (E := Matrix (Fin r) (Fin n) ℝ)
    halpha hsigma).2 (Set.mem_univ H₁) (Set.mem_univ H₂) hne ha hb hab
  simp only [smul_eq_mul, frob_ips_smul_eq] at hsc
  exact hsc

end QuarticSurrogateKernel

end Papers.arxiv_2602_04795
