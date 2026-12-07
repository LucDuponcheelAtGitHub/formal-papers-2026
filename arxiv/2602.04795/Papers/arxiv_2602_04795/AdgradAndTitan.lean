module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Vu Thanh, Nicolas Gillis,
   "Maximum-Volume Nonnegative Matrix Factorization", arXiv:2602.04795 (v3),
   https://arxiv.org/abs/2602.04795. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.KroneckerGradient
public import PaperLib.LinearAlgebra.Matrix.Majorization.Basic
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import PaperLib.Optimization.FirstOrder.SemismoothSimplex
public import PaperLib.Optimization.InputConvexNetwork.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Order.Interval.Set.Basic
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.LogDet
import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.RelativeSmoothness
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.PosDef

/-!
# Inexact MaxVol NMF Gradients, Projections, Adgrad2, and TITAN `W`-Update

Formalization under standard Lean axioms of the inexact MaxVol NMF objective and its exact
Frobenius/Fréchet partial gradients, Euclidean projections onto nonnegative and column-stochastic
simplex matrices, the two-block adaptive accelerated gradient method (`Adgrad2`, Algorithm 1), the
ADMM augmented Lagrangian, and the TITAN extrapolated gradient `W`-update (Algorithm 2) from
Sections 2.4, 3.1, and 3.2 of Olivier Vu Thanh and Nicolas Gillis,
*Maximum-Volume Nonnegative Matrix Factorization* (`arXiv:2602.04795v3`).

## Main declarations

- **Inexact MaxVol NMF objective and gradients**: `inexactMaxVolObj`, `maxVolGradW`,
  `maxVolGradH`, `hasGradientAt_inexactMaxVolObj_W`, `hasFDerivAt_inexactMaxVolObj_W`,
  `hasGradientAt_inexactMaxVolObj_H`, `hasFDerivAt_inexactMaxVolObj_H`.
- **Projections and `Adgrad2`**: `nonnegProj`, `isClosed_colStochasticSet`,
  `isCompact_colStochasticSet`, `nonempty_colStochasticSet`, `simplexMatProj`,
  `inner_sub_simplexMatProj_nonpos`, `eq_simplexMatProj_iff`, `exists_simplexMatProj_eq_max`,
  `eq_simplexMatProj_of_eq_max`, `Adgrad2BlockIter`, `adgrad2InnerStep`, `Adgrad2Iter`,
  `adgrad2Init`, `adgrad2OuterStep`, `adgrad2Init_feasible`, `adgrad2OuterStep_feasible`,
  `adgrad2_iterate_feasible`.
- **ADMM augmented Lagrangian and TITAN `W`-update**: `admmLagrangian`,
  `admmLagrangian_eq_inexactMaxVolObj_of_eq`, `admmWSubproblem_equiv`,
  `norm_maxVolGradW_sub_le`, `half_norm_sq_mul_right_descent`, `TitanWIter`, `titanAlphaNext`,
  `titanBeta`, `titanStepW`, `titanAlphaNext_ge_one`, `titanBeta_mem_Ico`, `titanStepW_nonneg`.

## Source correspondence

- `MaxVol-NMF-arXiv.tex` (`arXiv:2602.04795v3`):
  - Section 2.4 & Section 3.1: inexact MaxVol NMF objective and partial gradients:
    `inexactMaxVolObj`, `maxVolGradW`, `maxVolGradH`, `hasGradientAt_inexactMaxVolObj_W`,
    `hasFDerivAt_inexactMaxVolObj_W`, `hasGradientAt_inexactMaxVolObj_H`,
    `hasFDerivAt_inexactMaxVolObj_H`.
  - Section 3.1 (Algorithm 1): two-block adaptive accelerated gradient (`Adgrad2`) feasibility
    preservation: `nonnegProj`, `simplexMatProj`, `Adgrad2BlockIter`, `adgrad2InnerStep`,
    `Adgrad2Iter`, `adgrad2Init`, `adgrad2OuterStep`, `adgrad2OuterStep_feasible`,
    `adgrad2_iterate_feasible`.
  - Section 3.2 (Algorithm 2): ADMM augmented Lagrangian, `W`-subproblem equivalence, gradient
    Lipschitz continuity, and TITAN inertial `W`-update: `admmLagrangian`,
    `admmWSubproblem_equiv`, `norm_maxVolGradW_sub_le`, `TitanWIter`, `titanAlphaNext`,
    `titanStepW`, `titanAlphaNext_ge_one`, `titanBeta_mem_Ico`, `titanStepW_nonneg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_04795

open Filter Set Topology WithLp

section OperatorToPiBridge

open scoped Matrix.Norms.Operator

private noncomputable def piToOpMatrixCLE (r : ℕ) :
    (Fin r → Fin r → ℝ) ≃L[ℝ] Matrix (Fin r) (Fin r) ℝ :=
  { (Matrix.ofLinearEquiv ℝ : (Fin r → Fin r → ℝ) ≃ₗ[ℝ] Matrix (Fin r) (Fin r) ℝ) with
    continuous_toFun := continuous_id
    continuous_invFun := continuous_id }

private lemma hasFDerivAt_log_det_pi {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef) :
    ∃ D : (Fin r → Fin r → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun M : Fin r → Fin r → ℝ ↦ Real.log (Matrix.of M).det) D
        ((piToOpMatrixCLE r).symm A) ∧
        ∀ dA : Fin r → Fin r → ℝ, D dA = (A⁻¹ * Matrix.of dA).trace := by
  let E := piToOpMatrixCLE r
  obtain ⟨Dop, hop, hDop⟩ : ∃ Dop : Matrix (Fin r) (Fin r) ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun M : Matrix (Fin r) (Fin r) ℝ ↦ Real.log M.det) Dop A ∧
        ∀ dA, Dop dA = (A⁻¹ * dA).trace :=
    ⟨_, Matrix.hasFDerivAt_log_det_of_posDef hA, fun _ ↦ rfl⟩
  exact ⟨Dop.comp E.toContinuousLinearMap,
    (E.apply_symm_apply A ▸ hop).comp (E.symm A) E.hasFDerivAt,
    fun dA ↦ hDop (Matrix.of dA)⟩

end OperatorToPiBridge

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Private Calculus, Positivity, and Norm Helpers -/

section PrivateHelpers

private noncomputable def matrixToPiCLE (r n : ℕ) :
    Matrix (Fin r) (Fin n) ℝ ≃L[ℝ] (Fin r → Fin n → ℝ) :=
  { (Matrix.ofLinearEquiv ℝ : (Fin r → Fin n → ℝ) ≃ₗ[ℝ] Matrix (Fin r) (Fin n) ℝ).symm with
    continuous_toFun := continuous_id
    continuous_invFun := continuous_id }

@[simp]
private lemma matrixToPiCLE_apply (r n : ℕ) (M : Matrix (Fin r) (Fin n) ℝ)
    (i : Fin r) (j : Fin n) : matrixToPiCLE r n M i j = M i j := rfl

@[simp]
private lemma matrixToPiCLE_symm_apply (r n : ℕ) (f : Fin r → Fin n → ℝ)
    (i : Fin r) (j : Fin n) : (matrixToPiCLE r n).symm f i j = f i j := rfl

private lemma hasGradientAt_of_norm_sub_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {g x : E} {b : E → ℝ}
    (hb : Continuous b) (hle : ∀ u : E, |f (x + u) - f x - ⟪g, u⟫_ℝ| ≤ b u * ‖u‖ ^ 2) :
    HasGradientAt f g x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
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
  simpa [Real.norm_eq_abs, one_mul] using
    (hle u).trans (mul_le_mul_of_nonneg_right (le_abs_self (b u)) (sq_nonneg ‖u‖))

private lemma hasGradientAt_sub_const_mul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f f₁ f₂ : E → ℝ} {g g₁ g₂ x : E} (lam : ℝ)
    (hf : ∀ z, f z = f₁ z - lam * f₂ z)
    (hg : ∀ d, ⟪g, d⟫_ℝ = ⟪g₁, d⟫_ℝ - lam * ⟪g₂, d⟫_ℝ)
    (h₁ : HasGradientAt f₁ g₁ x) (h₂ : HasGradientAt f₂ g₂ x) :
    HasGradientAt f g x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero] at h₁ h₂ ⊢
  refine (h₁.sub (h₂.const_mul_left lam)).congr_left fun d ↦ ?_
  rw [hf (x + d), hf x, hg d]
  ring

private lemma hasFDerivAt_gram_add_smul_one {r n : ℕ}
    (delta : ℝ) (M₀ : Matrix (Fin r) (Fin n) ℝ) :
    ∃ D : Matrix (Fin r) (Fin n) ℝ →L[ℝ] Matrix (Fin r) (Fin r) ℝ,
      HasFDerivAt (fun M : Matrix (Fin r) (Fin n) ℝ ↦ M * Mᵀ + delta • 1) D M₀ ∧
        ∀ dM, D dM = dM * M₀ᵀ + M₀ * dMᵀ := by
  let gpi : (Fin r → Fin n → ℝ) → (Fin r → Fin r → ℝ) :=
    fun M i j ↦ (∑ k : Fin n, M i k * M j k) + if i = j then delta else 0
  let proj : Fin r → Fin n → (Fin r → Fin n → ℝ) →L[ℝ] ℝ := fun i k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ Fin n → ℝ) i)
  let Dpi : (Fin r → Fin n → ℝ) →L[ℝ] (Fin r → Fin r → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
      ∑ k : Fin n, (M₀ j k • proj i k + M₀ i k • proj j k)
  have hpi : HasFDerivAt gpi Dpi (matrixToPiCLE r n M₀) := by
    rw [hasFDerivAt_pi]; intro i; rw [hasFDerivAt_pi]; intro j
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        HasFDerivAt (fun M : Fin r → Fin n → ℝ ↦ proj i k M * proj j k M)
          (M₀ j k • proj i k + M₀ i k • proj j k) (matrixToPiCLE r n M₀) := fun k _ ↦ by
      refine ((proj i k).hasFDerivAt.mul (proj j k).hasFDerivAt).congr_fderiv ?_
      ext dM
      simp only [add_apply, smul_apply, smul_eq_mul,
        proj, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
      change M₀ i k * dM j k + M₀ j k * dM i k = M₀ j k * dM i k + M₀ i k * dM j k
      ring
    have hsum_fn : (fun M : Fin r → Fin n → ℝ ↦ ∑ k : Fin n, M i k * M j k) =
        ∑ k : Fin n, fun M : Fin r → Fin n → ℝ ↦ proj i k M * proj j k M := by
      ext M; simp [proj]
    have hsum : HasFDerivAt (fun M : Fin r → Fin n → ℝ ↦ ∑ k : Fin n, M i k * M j k)
        (∑ k : Fin n, (M₀ j k • proj i k + M₀ i k • proj j k)) (matrixToPiCLE r n M₀) := by
      rw [hsum_fn]; exact HasFDerivAt.sum hterm
    exact hsum.add_const (if i = j then delta else 0)
  let D : Matrix (Fin r) (Fin n) ℝ →L[ℝ] Matrix (Fin r) (Fin r) ℝ :=
    (matrixToPiCLE r r).symm.toContinuousLinearMap.comp
      (Dpi.comp (matrixToPiCLE r n).toContinuousLinearMap)
  have hfn : ((matrixToPiCLE r r).symm ∘ gpi ∘ matrixToPiCLE r n) =
      fun M : Matrix (Fin r) (Fin n) ℝ ↦ M * Mᵀ + delta • 1 := by
    funext M; ext i j
    by_cases hij : i = j <;> simp [gpi, Matrix.mul_apply, hij]
  have hgram : HasFDerivAt (fun M : Matrix (Fin r) (Fin n) ℝ ↦ M * Mᵀ + delta • 1) D M₀ := by
    rw [← hfn]
    exact ((matrixToPiCLE r r).symm.hasFDerivAt (x := gpi (matrixToPiCLE r n M₀))).comp M₀
      (hpi.comp M₀ (matrixToPiCLE r n).hasFDerivAt)
  refine ⟨D, hgram, fun dM ↦ ?_⟩
  ext i j
  have hD_ij : D dM i j = ∑ k : Fin n, (M₀ j k * dM i k + M₀ i k * dM j k) := by
    simp [D, Dpi, proj]
  rw [hD_ij]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma hasFDerivAt_log_det_frob {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef) :
    ∃ D : Matrix (Fin r) (Fin r) ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun M : Matrix (Fin r) (Fin r) ℝ ↦ Real.log M.det) D A ∧
        ∀ dA, D dA = (A⁻¹ * dA).trace := by
  obtain ⟨Dpi, hpi, hDpi⟩ := hasFDerivAt_log_det_pi hA
  refine ⟨Dpi.comp (matrixToPiCLE r r).toContinuousLinearMap, ?_,
    fun dA ↦ hDpi (matrixToPiCLE r r dA)⟩
  have hpi' : HasFDerivAt (fun M : Fin r → Fin r → ℝ ↦ Real.log (Matrix.of M).det)
      Dpi (matrixToPiCLE r r A) := hpi
  exact hpi'.comp A (matrixToPiCLE r r).hasFDerivAt

private lemma posDef_mul_transpose_add_smul_one {r n : ℕ}
    (H : Matrix (Fin r) (Fin n) ℝ) {delta : ℝ} (hdelta : 0 < delta) :
    (H * Hᵀ + delta • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  have hH : (H * Hᵀ).PosSemidef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose H
  have h1 : (delta • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := Matrix.PosDef.one.smul hdelta
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simpa using hH.isHermitian.add h1.isHermitian, fun x hx ↦ ?_⟩
  simpa [Matrix.add_mulVec, dotProduct_add, star_trivial] using
    add_pos_of_nonneg_of_pos (hH.dotProduct_mulVec_nonneg x) (h1.dotProduct_mulVec_pos hx)

private lemma frobenius_norm_sq_eq_sum_row {m r : ℕ} (A : Matrix (Fin m) (Fin r) ℝ) :
    ‖A‖ ^ 2 = ∑ i : Fin m, ‖toLp 2 (fun k : Fin r ↦ A i k)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [sq]

private lemma frobenius_norm_mul_le_l2_opNorm_right {m r : ℕ}
    (A : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin r) (Fin r) ℝ) :
    ‖A * B‖ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ * ‖A‖ := by
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℝ) B)) (norm_nonneg A))).mp ?_
  rw [mul_pow, frobenius_norm_sq_eq_sum_row (A * B), frobenius_norm_sq_eq_sum_row A,
    Finset.mul_sum]
  have hadj : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Bᵀ‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ := by
    have h : Matrix.toEuclideanCLM (𝕜 := ℝ) Bᵀ = (Matrix.toEuclideanCLM (𝕜 := ℝ) B).adjoint := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        (Matrix.adjoint_toEuclideanCLM (𝕜 := ℝ) B).symm
    rw [h, ContinuousLinearMap.adjoint.norm_map]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  set v := toLp 2 (fun k : Fin r ↦ A i k)
  have hrow : toLp 2 (fun j : Fin r ↦ (A * B) i j) = Matrix.toEuclideanCLM (𝕜 := ℝ) Bᵀ v := by
    ext j
    simp [v, Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
  rw [hrow]
  have hle : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Bᵀ v‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) B‖ * ‖v‖ :=
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) Bᵀ).le_opNorm v).trans_eq (by rw [hadj])
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hle 2

private lemma frobenius_inner_mul_right {m n r : ℕ}
    (B : Matrix (Fin r) (Fin n) ℝ) (A : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin m) (Fin r) ℝ) :
    ⟪A, C * B⟫_ℝ = ⟪A * Bᵀ, C⟫_ℝ := by
  simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose,
    ← Matrix.mul_assoc]
  exact Matrix.trace_mul_cycle Aᵀ C B

private lemma frobenius_inner_mul_left {m n r : ℕ}
    (A : Matrix (Fin m) (Fin r) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (C : Matrix (Fin r) (Fin n) ℝ) :
    ⟪B, A * C⟫_ℝ = ⟪Aᵀ * B, C⟫_ℝ := by
  simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc]

private lemma hasGradientAt_const_frob {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (c : ℝ) (x : E) :
    HasGradientAt (fun _ : E ↦ c) 0 x :=
  hasGradientAt_of_norm_sub_le (b := fun _ ↦ 0) (by fun_prop) fun _ ↦ by simp

private lemma hasGradientAt_half_norm_sq_sub_mul_right {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin m) (Fin r) ℝ)
    (H : Matrix (Fin r) (Fin n) ℝ) :
    HasGradientAt (fun W' : Matrix (Fin m) (Fin r) ℝ ↦ (1 / 2 : ℝ) * ‖X - W' * H‖ ^ 2)
      ((W * H - X) * Hᵀ) W := by
  refine hasGradientAt_of_norm_sub_le (b := fun _ ↦ (1 / 2 : ℝ) * ‖H‖ ^ 2) (by fun_prop)
    fun dW ↦ ?_
  have hsub : X - (W + dW) * H = (X - W * H) - dW * H := by rw [Matrix.add_mul]; abel
  have hrem : (1 / 2 : ℝ) * ‖X - (W + dW) * H‖ ^ 2 - (1 / 2 : ℝ) * ‖X - W * H‖ ^ 2 -
      ⟪(W * H - X) * Hᵀ, dW⟫_ℝ = (1 / 2 : ℝ) * ‖dW * H‖ ^ 2 := by
    rw [hsub, norm_sub_sq_real (X - W * H) (dW * H),
      ← frobenius_inner_mul_right H (W * H - X) dW,
      show W * H - X = -(X - W * H) by abel, inner_neg_left]
    ring
  rw [hrem, abs_of_nonneg (by positivity)]
  have hmul : ‖dW * H‖ ^ 2 ≤ (‖dW‖ * ‖H‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul dW H) 2
  nlinarith

private lemma hasGradientAt_half_norm_sq_sub_mul_left {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin m) (Fin r) ℝ)
    (H : Matrix (Fin r) (Fin n) ℝ) :
    HasGradientAt (fun H' : Matrix (Fin r) (Fin n) ℝ ↦ (1 / 2 : ℝ) * ‖X - W * H'‖ ^ 2)
      (Wᵀ * (W * H - X)) H := by
  refine hasGradientAt_of_norm_sub_le (b := fun _ ↦ (1 / 2 : ℝ) * ‖W‖ ^ 2) (by fun_prop)
    fun dH ↦ ?_
  have hsub : X - W * (H + dH) = (X - W * H) - W * dH := by rw [Matrix.mul_add]; abel
  have hrem : (1 / 2 : ℝ) * ‖X - W * (H + dH)‖ ^ 2 - (1 / 2 : ℝ) * ‖X - W * H‖ ^ 2 -
      ⟪Wᵀ * (W * H - X), dH⟫_ℝ = (1 / 2 : ℝ) * ‖W * dH‖ ^ 2 := by
    rw [hsub, norm_sub_sq_real (X - W * H) (W * dH),
      ← frobenius_inner_mul_left W (W * H - X) dH,
      show W * H - X = -(X - W * H) by abel, inner_neg_left]
    ring
  rw [hrem, abs_of_nonneg (by positivity)]
  have hmul : ‖W * dH‖ ^ 2 ≤ (‖W‖ * ‖dH‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul W dH) 2
  nlinarith

end PrivateHelpers

/-! ### 1. Inexact MaxVol NMF Objective and Gradients -/

section ObjectiveAndGradients

/-- The inexact MaxVol NMF objective
`f(W, H) = (1 / 2) * ‖X - W * H‖_F ^ 2 - lam * log det (H * Hᵀ + delta • 1)`. -/
noncomputable def inexactMaxVolObj {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖X - W * H‖ ^ 2 - lam * Real.log (H * Hᵀ + delta • 1).det

/-- Definitional unfolding of `inexactMaxVolObj`. -/
theorem inexactMaxVolObj_def {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ) :
    inexactMaxVolObj X lam delta W H =
      (1 / 2 : ℝ) * ‖X - W * H‖ ^ 2 - lam * Real.log (H * Hᵀ + delta • 1).det :=
  rfl

/-- Partial Frobenius gradient of `inexactMaxVolObj` with respect to `W`:
`∇_W f(W, H) = (W * H - X) * Hᵀ`. -/
def maxVolGradW {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ) :
    Matrix (Fin m) (Fin r) ℝ :=
  (W * H - X) * Hᵀ

/-- Definitional unfolding of `maxVolGradW`. -/
theorem maxVolGradW_def {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ) :
    maxVolGradW X W H = (W * H - X) * Hᵀ :=
  rfl

/-- Partial Frobenius gradient of `inexactMaxVolObj` with respect to `H`:
`∇_H f(W, H) = Wᵀ * (W * H - X) - (2 * lam) • ((H * Hᵀ + delta • 1)⁻¹ * H)`. -/
noncomputable def maxVolGradH {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ) :
    Matrix (Fin r) (Fin n) ℝ :=
  Wᵀ * (W * H - X) - (2 * lam) • ((H * Hᵀ + delta • 1)⁻¹ * H)

/-- Definitional unfolding of `maxVolGradH`. -/
theorem maxVolGradH_def {m n r : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ) :
    maxVolGradH X lam delta W H =
      Wᵀ * (W * H - X) - (2 * lam) • ((H * Hᵀ + delta • 1)⁻¹ * H) :=
  rfl

/-- Frobenius gradient of `W ↦ inexactMaxVolObj X lam delta W H` at `W` is `maxVolGradW X W H`. -/
theorem hasGradientAt_inexactMaxVolObj_W {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ) :
    HasGradientAt (fun W' ↦ inexactMaxVolObj X lam delta W' H)
      (maxVolGradW X W H) W := by
  refine hasGradientAt_sub_const_mul (lam * Real.log (H * Hᵀ + delta • 1).det)
    (fun _ ↦ by simp [inexactMaxVolObj]) (fun dW ↦ by simp [maxVolGradW])
    (hasGradientAt_half_norm_sq_sub_mul_right X W H)
    (hasGradientAt_const_frob (1 : ℝ) W)

/-- Fréchet derivative of `W ↦ inexactMaxVolObj X lam delta W H` at `W`. -/
theorem hasFDerivAt_inexactMaxVolObj_W {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ) :
    HasFDerivAt (fun W' ↦ inexactMaxVolObj X lam delta W' H)
      (Matrix.frobeniusInnerCLM (maxVolGradW X W H)) W :=
  Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM.mp
    (hasGradientAt_inexactMaxVolObj_W X lam delta W H)

/-- For `0 < delta`, Frobenius gradient of `H ↦ inexactMaxVolObj X lam delta W H` at `H` is
`maxVolGradH X lam delta W H`. -/
theorem hasGradientAt_inexactMaxVolObj_H {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) {delta : ℝ} (hdelta : 0 < delta)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ) :
    HasGradientAt (fun H' ↦ inexactMaxVolObj X lam delta W H')
      (maxVolGradH X lam delta W H) H := by
  set A : Matrix (Fin r) (Fin r) ℝ := H * Hᵀ + delta • 1
  have hA : A.PosDef := posDef_mul_transpose_add_smul_one H hdelta
  have hAinvT : A⁻¹ᵀ = A⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hA.isHermitian.inv
  obtain ⟨Dgram, hgram, hDgram⟩ := hasFDerivAt_gram_add_smul_one delta H
  obtain ⟨Dlog, hlog_op, hDlog⟩ := hasFDerivAt_log_det_frob hA
  have hcomp : HasFDerivAt
      (fun H' : Matrix (Fin r) (Fin n) ℝ ↦ Real.log (H' * H'ᵀ + delta • 1).det)
      (Dlog.comp Dgram) H :=
    HasFDerivAt.comp H (g := fun M : Matrix (Fin r) (Fin r) ℝ ↦ Real.log M.det)
      (f := fun H' : Matrix (Fin r) (Fin n) ℝ ↦ H' * H'ᵀ + delta • 1)
      hlog_op hgram
  have hlog : HasGradientAt
      (fun H' : Matrix (Fin r) (Fin n) ℝ ↦ Real.log (H' * H'ᵀ + delta • 1).det)
      ((2 : ℝ) • (A⁻¹ * H)) H := by
    rw [Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM]
    refine hcomp.congr_fderiv ?_
    ext dH
    rw [Matrix.frobeniusInnerCLM_apply, ContinuousLinearMap.comp_apply, hDlog, hDgram]
    simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_add, Matrix.trace_add]
    have h1 : (A⁻¹ * (dH * Hᵀ)).trace = ((A⁻¹ * H)ᵀ * dH).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle, Matrix.transpose_mul, hAinvT]
    have h2 : (A⁻¹ * (H * dHᵀ)).trace = ((A⁻¹ * H)ᵀ * dH).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle,
        Matrix.transpose_mul]
    rw [h1, h2, Matrix.transpose_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    ring
  refine hasGradientAt_sub_const_mul lam (fun _ ↦ rfl) (fun dH ↦ ?_)
    (hasGradientAt_half_norm_sq_sub_mul_left X W H) hlog
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, maxVolGradH, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- For `0 < delta`, Fréchet derivative of `H ↦ inexactMaxVolObj X lam delta W H` at `H`. -/
theorem hasFDerivAt_inexactMaxVolObj_H {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) {delta : ℝ} (hdelta : 0 < delta)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ) :
    HasFDerivAt (fun H' ↦ inexactMaxVolObj X lam delta W H')
      (Matrix.frobeniusInnerCLM (maxVolGradH X lam delta W H)) H :=
  Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM.mp
    (hasGradientAt_inexactMaxVolObj_H X lam hdelta W H)

end ObjectiveAndGradients

/-! ### 2. Projections and Adgrad2 Algorithm -/

section ProjectionsAndAdgrad2

/-- Entrywise nonnegative projection `[M]_+` of a real matrix `M`, defined row-wise via
`Optimization.nonnegProj`. -/
def nonnegProj {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun i j ↦ Optimization.nonnegProj (M i) j

/-- Definitional unfolding of `nonnegProj`. -/
theorem nonnegProj_def {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    nonnegProj M = Matrix.of fun i j ↦ Optimization.nonnegProj (M i) j :=
  rfl

@[simp, grind =]
theorem nonnegProj_apply {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    nonnegProj M i j = max (M i j) 0 := by
  rw [nonnegProj_def, Matrix.of_apply, Optimization.nonnegProj_apply, Real.relu_def, max_comm]

/-- Every entry of `nonnegProj M` is nonnegative (`(nonnegProj M).IsEntrywiseNonneg`). -/
theorem isEntrywiseNonneg_nonnegProj {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    (nonnegProj M).IsEntrywiseNonneg :=
  fun i j ↦ Optimization.nonnegProj_nonneg (M i) j

/-- Entrywise nonnegativity of `nonnegProj M`. -/
theorem nonnegProj_nonneg {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    0 ≤ nonnegProj M i j :=
  isEntrywiseNonneg_nonnegProj M i j

/-- `nonnegProj` fixes entrywise nonnegative matrices. -/
theorem nonnegProj_eq_self_of_nonneg {m n : ℕ} {M : Matrix (Fin m) (Fin n) ℝ}
    (hM : M.IsEntrywiseNonneg) : nonnegProj M = M := by
  ext i j
  rw [nonnegProj_apply]
  exact max_eq_left (hM i j)

/-- Variational characterization of the Frobenius projection onto entrywise nonnegative matrices:
`⟪M - nonnegProj M, W - nonnegProj M⟫_ℝ ≤ 0` for all `W.IsEntrywiseNonneg`. -/
theorem inner_sub_nonnegProj_nonpos {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {W : Matrix (Fin m) (Fin n) ℝ} (hW : W.IsEntrywiseNonneg) :
    ⟪M - nonnegProj M, W - nonnegProj M⟫_ℝ ≤ 0 := by
  rw [Matrix.frobenius_real_inner_eq_sum_mul]
  refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
  simp only [Matrix.sub_apply, nonnegProj_apply]
  rcases le_total (M i j) 0 with hle | hge
  · rw [max_eq_right hle, sub_zero, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg hle (hW i j)
  · rw [max_eq_left hge, sub_self, zero_mul]

/-- Pythagorean contraction inequality for `nonnegProj` in the Frobenius norm. -/
theorem frobenius_norm_sub_nonnegProj_sq_add_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {W : Matrix (Fin m) (Fin n) ℝ} (hW : W.IsEntrywiseNonneg) :
    ‖M - nonnegProj M‖ ^ 2 + ‖W - nonnegProj M‖ ^ 2 ≤ ‖M - W‖ ^ 2 := by
  have hdiff : M - W = (M - nonnegProj M) - (W - nonnegProj M) := by abel
  rw [hdiff, norm_sub_sq_real (M - nonnegProj M) (W - nonnegProj M)]
  linarith [inner_sub_nonnegProj_nonpos M hW]

/-- Hilbert metric projection optimality for `nonnegProj`:
`‖M - nonnegProj M‖ ^ 2 ≤ ‖M - W‖ ^ 2` for every entrywise nonnegative matrix `W`. -/
theorem frobenius_norm_sub_nonnegProj_sq_le {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    {W : Matrix (Fin m) (Fin n) ℝ} (hW : W.IsEntrywiseNonneg) :
    ‖M - nonnegProj M‖ ^ 2 ≤ ‖M - W‖ ^ 2 :=
  (le_add_of_nonneg_right (sq_nonneg _)).trans (frobenius_norm_sub_nonnegProj_sq_add_le M hW)

/-- `Matrix.colStochasticSet (Fin r) (Fin n)` is closed in the Frobenius norm topology. -/
theorem isClosed_colStochasticSet (r n : ℕ) :
    IsClosed (Matrix.colStochasticSet (Fin r) (Fin n)) := by
  have heq : Matrix.colStochasticSet (Fin r) (Fin n) =
      (⋂ i : Fin r, ⋂ j : Fin n, {H : Matrix (Fin r) (Fin n) ℝ | 0 ≤ H i j}) ∩
      (⋂ j : Fin n, {H : Matrix (Fin r) (Fin n) ℝ | ∑ i : Fin r, H i j = 1}) := by
    ext H
    simp [Matrix.mem_colStochasticSet_iff]
  rw [heq]
  refine IsClosed.inter (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_)
    (isClosed_iInter fun j ↦ ?_)
  · exact isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
  · exact isClosed_eq (by fun_prop) continuous_const

/-- `Matrix.colStochasticSet (Fin r) (Fin n)` is compact in the Frobenius norm topology. -/
theorem isCompact_colStochasticSet (r n : ℕ) :
    IsCompact (Matrix.colStochasticSet (Fin r) (Fin n)) := by
  refine Metric.isCompact_of_isClosed_isBounded (isClosed_colStochasticSet r n) ?_
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt (r * n), fun H hH ↦ ?_⟩
  obtain ⟨hnn, hsum⟩ := Matrix.mem_colStochasticSet_iff.mp hH
  have hle1 : ∀ i j, H i j ≤ 1 := fun i j ↦
    (Finset.single_le_sum (fun k _ ↦ hnn k j) (Finset.mem_univ i)).trans_eq (hsum j)
  refine (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (by positivity), ← real_inner_self_eq_norm_sq,
    Matrix.frobenius_real_inner_eq_sum_mul]
  calc ∑ i : Fin r, ∑ j : Fin n, H i j * H i j
      ≤ ∑ _i : Fin r, ∑ _j : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
          (mul_le_mul (hle1 i j) (hle1 i j) (hnn i j) zero_le_one).trans_eq (mul_one 1)
    _ = r * n := by simp

/-- `Matrix.colStochasticSet (Fin r) (Fin n)` is nonempty whenever `0 < r`. -/
theorem nonempty_colStochasticSet {r : ℕ} (hr : 0 < r) (n : ℕ) :
    (Matrix.colStochasticSet (Fin r) (Fin n)).Nonempty := by
  let i₀ : Fin r := ⟨0, hr⟩
  refine ⟨Matrix.of fun i _ ↦ if i = i₀ then 1 else 0,
    Matrix.mem_colStochasticSet_iff.mpr ⟨fun i _ ↦ ?_, fun _ ↦ ?_⟩⟩
  · simp only [Matrix.of_apply]; split_ifs <;> norm_num
  · simp [Finset.sum_ite_eq']

/-- Column-wise Euclidean projection of `M : Matrix (Fin r) (Fin n) ℝ` onto
`Matrix.colStochasticSet (Fin r) (Fin n)`. -/
noncomputable def simplexMatProj {r n : ℕ} (hr : 0 < r)
    (M : Matrix (Fin r) (Fin n) ℝ) : Matrix (Fin r) (Fin n) ℝ :=
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  Matrix.of fun i j ↦ Optimization.projSimplex (toLp 2 fun k : Fin r ↦ M k j) i

/-- Definitional unfolding of `simplexMatProj`. -/
theorem simplexMatProj_def {r n : ℕ} (hr : 0 < r) (M : Matrix (Fin r) (Fin n) ℝ) :
    simplexMatProj hr M =
      let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
      Matrix.of fun i j ↦ Optimization.projSimplex (toLp 2 fun k : Fin r ↦ M k j) i :=
  rfl

/-- `simplexMatProj hr M` belongs to `Matrix.colStochasticSet (Fin r) (Fin n)`. -/
theorem simplexMatProj_mem {r n : ℕ} (hr : 0 < r) (M : Matrix (Fin r) (Fin n) ℝ) :
    simplexMatProj hr M ∈ Matrix.colStochasticSet (Fin r) (Fin n) := by
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  rw [Matrix.mem_colStochasticSet_iff]
  refine ⟨fun i j ↦ Optimization.projSimplex_nonneg _ i, fun j ↦ ?_⟩
  exact Optimization.sum_projSimplex (toLp 2 fun k : Fin r ↦ M k j)

/-- Variational inequality characterizing `simplexMatProj`:
`⟪M - simplexMatProj hr M, H - simplexMatProj hr M⟫_ℝ ≤ 0` for all
`H ∈ Matrix.colStochasticSet (Fin r) (Fin n)`. -/
theorem inner_sub_simplexMatProj_nonpos {r n : ℕ} (hr : 0 < r) (M : Matrix (Fin r) (Fin n) ℝ)
    {H : Matrix (Fin r) (Fin n) ℝ} (hH : H ∈ Matrix.colStochasticSet (Fin r) (Fin n)) :
    ⟪M - simplexMatProj hr M, H - simplexMatProj hr M⟫_ℝ ≤ 0 := by
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨hHnn, hHsum⟩ := Matrix.mem_colStochasticSet_iff.mp hH
  rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
  refine Finset.sum_nonpos fun j _ ↦ ?_
  set mj : EuclideanSpace ℝ (Fin r) := toLp 2 fun k : Fin r ↦ M k j
  set hj : EuclideanSpace ℝ (Fin r) := toLp 2 fun k : Fin r ↦ H k j
  have hhj : hj ∈ Optimization.stdSimplex (Fin r) :=
    ⟨fun i ↦ hHnn i j, hHsum j⟩
  have hvi := Optimization.inner_sub_projSimplex_nonpos mj hhj
  rw [PiLp.inner_apply] at hvi
  refine le_trans (le_of_eq ?_) hvi
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.sub_apply, simplexMatProj, Matrix.of_apply, PiLp.sub_apply,
    RCLike.inner_apply, conj_trivial, mj, hj]
  ring

/-- Uniqueness characterization of `simplexMatProj` via membership in
`Matrix.colStochasticSet (Fin r) (Fin n)` and the variational inequality. -/
theorem eq_simplexMatProj_iff {r n : ℕ} (hr : 0 < r) {M P : Matrix (Fin r) (Fin n) ℝ} :
    P = simplexMatProj hr M ↔
      P ∈ Matrix.colStochasticSet (Fin r) (Fin n) ∧
        ∀ H ∈ Matrix.colStochasticSet (Fin r) (Fin n), ⟪M - P, H - P⟫_ℝ ≤ 0 := by
  constructor
  · rintro rfl
    exact ⟨simplexMatProj_mem hr M, fun _ hH ↦ inner_sub_simplexMatProj_nonpos hr M hH⟩
  · rintro ⟨hP, hvi⟩
    have h1 := hvi (simplexMatProj hr M) (simplexMatProj_mem hr M)
    have h2 := inner_sub_simplexMatProj_nonpos hr M hP
    have hsq : ‖P - simplexMatProj hr M‖ ^ 2 ≤ 0 := by
      rw [← real_inner_self_eq_norm_sq]
      have hsum : ⟪M - P, simplexMatProj hr M - P⟫_ℝ +
          ⟪M - simplexMatProj hr M, P - simplexMatProj hr M⟫_ℝ =
          ⟪P - simplexMatProj hr M, P - simplexMatProj hr M⟫_ℝ := by
        rw [show simplexMatProj hr M - P = -(P - simplexMatProj hr M) by abel,
          inner_neg_right, add_comm, ← sub_eq_add_neg, ← inner_sub_left,
          show (M - simplexMatProj hr M) - (M - P) = P - simplexMatProj hr M by abel]
      linarith
    exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
      (by nlinarith [norm_nonneg (P - simplexMatProj hr M)]) (norm_nonneg _)))

/-- `simplexMatProj` fixes matrices already in `Matrix.colStochasticSet (Fin r) (Fin n)`. -/
theorem simplexMatProj_eq_self {r n : ℕ} (hr : 0 < r) {H : Matrix (Fin r) (Fin n) ℝ}
    (hH : H ∈ Matrix.colStochasticSet (Fin r) (Fin n)) : simplexMatProj hr H = H :=
  ((eq_simplexMatProj_iff hr).mpr ⟨hH, fun _ _ ↦ by
    rw [sub_self, inner_zero_left]⟩).symm

/-- Hilbert metric projection optimality for `simplexMatProj`:
`‖M - simplexMatProj hr M‖ ^ 2 ≤ ‖M - H‖ ^ 2` for every
`H ∈ Matrix.colStochasticSet (Fin r) (Fin n)`. -/
theorem frobenius_norm_sub_simplexMatProj_sq_le {r n : ℕ} (hr : 0 < r)
    (M : Matrix (Fin r) (Fin n) ℝ) {H : Matrix (Fin r) (Fin n) ℝ}
    (hH : H ∈ Matrix.colStochasticSet (Fin r) (Fin n)) :
    ‖M - simplexMatProj hr M‖ ^ 2 ≤ ‖M - H‖ ^ 2 := by
  have hdiff : M - H = (M - simplexMatProj hr M) - (H - simplexMatProj hr M) := by abel
  rw [hdiff, norm_sub_sq_real (M - simplexMatProj hr M) (H - simplexMatProj hr M)]
  linarith [inner_sub_simplexMatProj_nonpos hr M hH, sq_nonneg ‖H - simplexMatProj hr M‖]

/-- Column-wise water-filling KKT representation of `simplexMatProj M`: there exists
`nu : Fin n → ℝ` such that `simplexMatProj hr M = nonnegProj (M - Matrix.of fun _ j ↦ nu j)`. -/
theorem exists_simplexMatProj_eq_max {r n : ℕ} (hr : 0 < r) (M : Matrix (Fin r) (Fin n) ℝ) :
    ∃ nu : Fin n → ℝ,
      simplexMatProj hr M = nonnegProj (M - Matrix.of fun _ j ↦ nu j) := by
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hex : ∀ j : Fin n, ∃ nuJ : ℝ,
      ∀ i : Fin r,
        Optimization.projSimplex (toLp 2 fun k : Fin r ↦ M k j) i = max 0 (M i j - nuJ) :=
    fun j ↦ by
      obtain ⟨nuJ, hnuJ, _⟩ :=
        Optimization.exists_projSimplex_eq_max (toLp 2 fun k : Fin r ↦ M k j)
      exact ⟨nuJ, fun i ↦ by simpa using hnuJ i⟩
  choose nu hnu using hex
  refine ⟨nu, ?_⟩
  ext i j
  rw [simplexMatProj_def, Matrix.of_apply, nonnegProj_apply, Matrix.sub_apply, Matrix.of_apply,
    max_comm]
  exact hnu j i

/-- Any matrix in `Matrix.colStochasticSet (Fin r) (Fin n)` of the water-filling form
`nonnegProj (M - Matrix.of fun _ j ↦ nu j)` equals `simplexMatProj hr M`. -/
theorem eq_simplexMatProj_of_eq_max {r n : ℕ} (hr : 0 < r)
    {M P : Matrix (Fin r) (Fin n) ℝ} {nu : Fin n → ℝ}
    (hP : P = nonnegProj (M - Matrix.of fun _ j ↦ nu j))
    (hPmem : P ∈ Matrix.colStochasticSet (Fin r) (Fin n)) :
    P = simplexMatProj hr M := by
  let : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  obtain ⟨_, hPsum⟩ := Matrix.mem_colStochasticSet_iff.mp hPmem
  ext i j
  have hcol : toLp 2 (fun k : Fin r ↦ P k j) =
      Optimization.projSimplex (toLp 2 fun k : Fin r ↦ M k j) := by
    refine Optimization.eq_projSimplex_of_eq_max (lam := nu j) (fun k ↦ ?_) (hPsum j)
    have hk := congrFun (congrFun hP k) j
    simpa [nonnegProj_apply, max_comm] using hk
  exact congrArg (fun v : EuclideanSpace ℝ (Fin r) ↦ v i) hcol

/-- Single-block iterate record for the two-block adaptive accelerated gradient method
(`Adgrad2`, Algorithm 1). -/
@[ext]
structure Adgrad2BlockIter (α : Type*) where
  /-- Current block iterate (`W` or `H`, serving as `\Wold`/`\Hold` at extrapolation). -/
  curr : α
  /-- Previous extrapolated point (`\Wextraold` or `\Hextraold`). -/
  extraPrev : α
  /-- Current extrapolated point (`\Wextra` or `\Hextra`). -/
  extra : α
  /-- Previous stepsize (`\gamma_{W_o}` or `\gamma_{H_o}`). -/
  stepPrev : ℝ
  /-- Previous inverse-stepsize / curvature estimate (`\Gamma_{W_o}` or `\Gamma_{H_o}`). -/
  lipPrev : ℝ
  /-- Stepsize growth ratio (`\theta_W` or `\theta_H`). -/
  theta : ℝ
  /-- Curvature-estimate growth ratio (`\Theta_W` or `\Theta_H`). -/
  bigTheta : ℝ

/-- One inner adaptive accelerated gradient step for a block with gradient `grad` and metric
projection `proj`, guarding zero-gradient / stationary-extrapolate denominators so the ratio
branch is omitted when `gNorm = 0` or `xNorm = 0` (Malitsky--Mishchenko 2020, Algorithm 2). -/
noncomputable def adgrad2InnerStep {α : Type*} [NormedAddCommGroup α] [Module ℝ α]
    (grad : α → α) (proj : α → α) (st : Adgrad2BlockIter α) : Adgrad2BlockIter α :=
  let gNorm : ℝ := ‖grad st.extra - grad st.extraPrev‖
  let xNorm : ℝ := ‖st.extra - st.extraPrev‖
  let stepCand : ℝ := st.stepPrev * Real.sqrt (1 + st.theta / 2)
  let lipCand : ℝ := st.lipPrev * Real.sqrt (1 + st.bigTheta / 2)
  let gamma : ℝ := if gNorm = 0 then stepCand else min stepCand (xNorm / (2 * gNorm))
  let bigGamma : ℝ := if xNorm = 0 then lipCand else min lipCand (gNorm / (2 * xNorm))
  let next : α := proj (st.extra - gamma • grad st.extra)
  let thetaNext : ℝ := if st.stepPrev = 0 then 0 else gamma / st.stepPrev
  let bigThetaNext : ℝ := if st.lipPrev = 0 then 0 else bigGamma / st.lipPrev
  let beta : ℝ := (1 - Real.sqrt (gamma * bigGamma)) / (1 + Real.sqrt (gamma * bigGamma))
  let extraNext : α := next + beta • (next - st.curr)
  { curr := next
    extraPrev := st.extra
    extra := extraNext
    stepPrev := gamma
    lipPrev := bigGamma
    theta := thetaNext
    bigTheta := bigThetaNext }

/-- Definitional unfolding of `adgrad2InnerStep`. -/
theorem adgrad2InnerStep_def {α : Type*} [NormedAddCommGroup α] [Module ℝ α]
    (grad : α → α) (proj : α → α) (st : Adgrad2BlockIter α) :
    adgrad2InnerStep grad proj st =
      let gNorm : ℝ := ‖grad st.extra - grad st.extraPrev‖
      let xNorm : ℝ := ‖st.extra - st.extraPrev‖
      let stepCand : ℝ := st.stepPrev * Real.sqrt (1 + st.theta / 2)
      let lipCand : ℝ := st.lipPrev * Real.sqrt (1 + st.bigTheta / 2)
      let gamma : ℝ := if gNorm = 0 then stepCand else min stepCand (xNorm / (2 * gNorm))
      let bigGamma : ℝ := if xNorm = 0 then lipCand else min lipCand (gNorm / (2 * xNorm))
      let next : α := proj (st.extra - gamma • grad st.extra)
      let thetaNext : ℝ := if st.stepPrev = 0 then 0 else gamma / st.stepPrev
      let bigThetaNext : ℝ := if st.lipPrev = 0 then 0 else bigGamma / st.lipPrev
      let beta : ℝ := (1 - Real.sqrt (gamma * bigGamma)) / (1 + Real.sqrt (gamma * bigGamma))
      let extraNext : α := next + beta • (next - st.curr)
      { curr := next
        extraPrev := st.extra
        extra := extraNext
        stepPrev := gamma
        lipPrev := bigGamma
        theta := thetaNext
        bigTheta := bigThetaNext } :=
  rfl

/-- Joint two-block iterate record for `Adgrad2`. -/
@[ext]
structure Adgrad2Iter (m n r : ℕ) where
  /-- Iterate record of the `W` block. -/
  W : Adgrad2BlockIter (Matrix (Fin m) (Fin r) ℝ)
  /-- Iterate record of the `H` block. -/
  H : Adgrad2BlockIter (Matrix (Fin r) (Fin n) ℝ)

/-- Initialization of `Adgrad2` (Algorithm 1) from initial factors `W0` and `H0`, guarding zero
Gram operator norms with fallback initial stepsize `1`. -/
noncomputable def adgrad2Init {m n r : ℕ} (hr : 0 < r)
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (W0 : Matrix (Fin m) (Fin r) ℝ) (H0 : Matrix (Fin r) (Fin n) ℝ) : Adgrad2Iter m n r :=
  let lipW0 : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H0 * H0ᵀ)‖
  let gammaW0 : ℝ := if lipW0 = 0 then 1 else lipW0⁻¹
  let W1 : Matrix (Fin m) (Fin r) ℝ :=
    nonnegProj (W0 - (10 : ℝ) ^ (-6 : ℤ) • maxVolGradW X W0 H0)
  let lipH0 : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (W0ᵀ * W0)‖
  let gammaH0 : ℝ := if lipH0 = 0 then 1 else lipH0⁻¹
  let H1 : Matrix (Fin r) (Fin n) ℝ :=
    simplexMatProj hr (H0 - (10 : ℝ) ^ (-6 : ℤ) • maxVolGradH X lam delta W0 H0)
  { W :=
      { curr := W1
        extraPrev := W0
        extra := W1
        stepPrev := gammaW0
        lipPrev := lipW0
        theta := 10 ^ 9
        bigTheta := 10 ^ 9 }
    H :=
      { curr := H1
        extraPrev := H0
        extra := H1
        stepPrev := gammaH0
        lipPrev := lipH0
        theta := 10 ^ 9
        bigTheta := 10 ^ 9 } }

/-- Definitional unfolding of `adgrad2Init`. -/
theorem adgrad2Init_def {m n r : ℕ} (hr : 0 < r)
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (W0 : Matrix (Fin m) (Fin r) ℝ) (H0 : Matrix (Fin r) (Fin n) ℝ) :
    adgrad2Init hr X lam delta W0 H0 =
      let lipW0 : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H0 * H0ᵀ)‖
      let gammaW0 : ℝ := if lipW0 = 0 then 1 else lipW0⁻¹
      let W1 : Matrix (Fin m) (Fin r) ℝ :=
        nonnegProj (W0 - (10 : ℝ) ^ (-6 : ℤ) • maxVolGradW X W0 H0)
      let lipH0 : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (W0ᵀ * W0)‖
      let gammaH0 : ℝ := if lipH0 = 0 then 1 else lipH0⁻¹
      let H1 : Matrix (Fin r) (Fin n) ℝ :=
        simplexMatProj hr (H0 - (10 : ℝ) ^ (-6 : ℤ) • maxVolGradH X lam delta W0 H0)
      { W :=
          { curr := W1
            extraPrev := W0
            extra := W1
            stepPrev := gammaW0
            lipPrev := lipW0
            theta := 10 ^ 9
            bigTheta := 10 ^ 9 }
        H :=
          { curr := H1
            extraPrev := H0
            extra := H1
            stepPrev := gammaH0
            lipPrev := lipH0
            theta := 10 ^ 9
            bigTheta := 10 ^ 9 } } :=
  rfl

/-- Inner loop of `kW` adaptive gradient steps on `W` with `H` fixed. -/
noncomputable def adgrad2WLoop {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (H : Matrix (Fin r) (Fin n) ℝ)
    (kW : ℕ) (stW : Adgrad2BlockIter (Matrix (Fin m) (Fin r) ℝ)) :
    Adgrad2BlockIter (Matrix (Fin m) (Fin r) ℝ) :=
  (adgrad2InnerStep (fun W' ↦ maxVolGradW X W' H) nonnegProj)^[kW] stW

/-- Definitional unfolding of `adgrad2WLoop`. -/
theorem adgrad2WLoop_def {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (H : Matrix (Fin r) (Fin n) ℝ)
    (kW : ℕ) (stW : Adgrad2BlockIter (Matrix (Fin m) (Fin r) ℝ)) :
    adgrad2WLoop X H kW stW =
      (adgrad2InnerStep (fun W' ↦ maxVolGradW X W' H) nonnegProj)^[kW] stW :=
  rfl

/-- Inner loop of `kH` adaptive gradient steps on `H` with `W` fixed. -/
noncomputable def adgrad2HLoop {m n r : ℕ} (hr : 0 < r)
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ) (W : Matrix (Fin m) (Fin r) ℝ)
    (kH : ℕ) (stH : Adgrad2BlockIter (Matrix (Fin r) (Fin n) ℝ)) :
    Adgrad2BlockIter (Matrix (Fin r) (Fin n) ℝ) :=
  (adgrad2InnerStep (fun H' ↦ maxVolGradH X lam delta W H') (simplexMatProj hr))^[kH] stH

/-- Definitional unfolding of `adgrad2HLoop`. -/
theorem adgrad2HLoop_def {m n r : ℕ} (hr : 0 < r)
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ) (W : Matrix (Fin m) (Fin r) ℝ)
    (kH : ℕ) (stH : Adgrad2BlockIter (Matrix (Fin r) (Fin n) ℝ)) :
    adgrad2HLoop hr X lam delta W kH stH =
      (adgrad2InnerStep (fun H' ↦ maxVolGradH X lam delta W H') (simplexMatProj hr))^[kH] stH :=
  rfl

/-- One outer alternating iteration of `Adgrad2`: `kW` inner updates on `W`, followed by
`kH` inner updates on `H`. -/
noncomputable def adgrad2OuterStep {m n r : ℕ} (hr : 0 < r)
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ) (kW kH : ℕ)
    (st : Adgrad2Iter m n r) : Adgrad2Iter m n r :=
  let Wnext := adgrad2WLoop X st.H.curr kW st.W
  let Hnext := adgrad2HLoop hr X lam delta Wnext.curr kH st.H
  { W := Wnext, H := Hnext }

/-- Definitional unfolding of `adgrad2OuterStep`. -/
theorem adgrad2OuterStep_def {m n r : ℕ} (hr : 0 < r)
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ) (kW kH : ℕ)
    (st : Adgrad2Iter m n r) :
    adgrad2OuterStep hr X lam delta kW kH st =
      let Wnext := adgrad2WLoop X st.H.curr kW st.W
      let Hnext := adgrad2HLoop hr X lam delta Wnext.curr kH st.H
      { W := Wnext, H := Hnext } :=
  rfl

/-- `adgrad2Init` produces feasible iterates `W.IsEntrywiseNonneg` and
`H ∈ Matrix.colStochasticSet (Fin r) (Fin n)`. -/
theorem adgrad2Init_feasible {m n r : ℕ} (hr : 0 < r)
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (W0 : Matrix (Fin m) (Fin r) ℝ) (H0 : Matrix (Fin r) (Fin n) ℝ) :
    (adgrad2Init hr X lam delta W0 H0).W.curr.IsEntrywiseNonneg ∧
      (adgrad2Init hr X lam delta W0 H0).H.curr ∈ Matrix.colStochasticSet (Fin r) (Fin n) := by
  dsimp only [adgrad2Init]
  exact ⟨isEntrywiseNonneg_nonnegProj _, simplexMatProj_mem hr _⟩

private lemma adgrad2WLoop_nonneg {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (H : Matrix (Fin r) (Fin n) ℝ)
    (kW : ℕ) (stW : Adgrad2BlockIter (Matrix (Fin m) (Fin r) ℝ))
    (hW : stW.curr.IsEntrywiseNonneg) :
    (adgrad2WLoop X H kW stW).curr.IsEntrywiseNonneg := by
  induction kW generalizing stW with
  | zero => exact hW
  | succ k ih =>
    rw [adgrad2WLoop_def, Function.iterate_succ_apply]
    exact ih _ (isEntrywiseNonneg_nonnegProj _)

private lemma adgrad2HLoop_mem {m n r : ℕ} (hr : 0 < r)
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ) (W : Matrix (Fin m) (Fin r) ℝ)
    (kH : ℕ) (stH : Adgrad2BlockIter (Matrix (Fin r) (Fin n) ℝ))
    (hH : stH.curr ∈ Matrix.colStochasticSet (Fin r) (Fin n)) :
    (adgrad2HLoop hr X lam delta W kH stH).curr ∈ Matrix.colStochasticSet (Fin r) (Fin n) := by
  induction kH generalizing stH with
  | zero => exact hH
  | succ k ih =>
    rw [adgrad2HLoop_def, Function.iterate_succ_apply]
    exact ih _ (simplexMatProj_mem hr _)

/-- Every outer iteration of `Adgrad2` preserves feasibility `W.IsEntrywiseNonneg` and
`H ∈ Matrix.colStochasticSet (Fin r) (Fin n)`. -/
theorem adgrad2OuterStep_feasible {m n r : ℕ} (hr : 0 < r)
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ) (kW kH : ℕ)
    (st : Adgrad2Iter m n r)
    (hW : st.W.curr.IsEntrywiseNonneg)
    (hH : st.H.curr ∈ Matrix.colStochasticSet (Fin r) (Fin n)) :
    (adgrad2OuterStep hr X lam delta kW kH st).W.curr.IsEntrywiseNonneg ∧
      (adgrad2OuterStep hr X lam delta kW kH st).H.curr ∈
        Matrix.colStochasticSet (Fin r) (Fin n) :=
  ⟨adgrad2WLoop_nonneg X st.H.curr kW st.W hW,
    adgrad2HLoop_mem hr X lam delta (adgrad2WLoop X st.H.curr kW st.W).curr kH st.H hH⟩

/-- Every iterate of `Adgrad2` starting from `adgrad2Init` is feasible (`W.IsEntrywiseNonneg` and
`H ∈ Matrix.colStochasticSet (Fin r) (Fin n)`). -/
theorem adgrad2_iterate_feasible {m n r : ℕ} (hr : 0 < r)
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (W0 : Matrix (Fin m) (Fin r) ℝ) (H0 : Matrix (Fin r) (Fin n) ℝ)
    (kW kH K : ℕ) :
    let stK := (adgrad2OuterStep hr X lam delta kW kH)^[K]
      (adgrad2Init hr X lam delta W0 H0)
    stK.W.curr.IsEntrywiseNonneg ∧ stK.H.curr ∈ Matrix.colStochasticSet (Fin r) (Fin n) := by
  induction K with
  | zero => exact adgrad2Init_feasible hr X lam delta W0 H0
  | succ K ih =>
    rw [Function.iterate_succ_apply']
    exact adgrad2OuterStep_feasible hr X lam delta kW kH _ ih.1 ih.2

end ProjectionsAndAdgrad2

/-! ### 3. ADMM Augmented Lagrangian, `W`-Subproblem, and TITAN Update -/

section AdmmAndTitanW

/-- Augmented Lagrangian for the ADMM reformulation of inexact MaxVol NMF:
`L(W, H, Y, Lam) = (1 / 2) * ‖X - W * H‖_F ^ 2 - lam * log det (Y + delta • 1)
  + ⟪Y - H * Hᵀ, Lam⟫_ℝ + (rho / 2) * ‖Y - H * Hᵀ‖_F ^ 2`. -/
noncomputable def admmLagrangian {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta rho : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ)
    (Y Lam : Matrix (Fin r) (Fin r) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖X - W * H‖ ^ 2 - lam * Real.log (Y + delta • 1).det +
    ⟪Y - H * Hᵀ, Lam⟫_ℝ + (rho / 2) * ‖Y - H * Hᵀ‖ ^ 2

/-- Definitional unfolding of `admmLagrangian`. -/
theorem admmLagrangian_def {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta rho : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ)
    (Y Lam : Matrix (Fin r) (Fin r) ℝ) :
    admmLagrangian X lam delta rho W H Y Lam =
      (1 / 2 : ℝ) * ‖X - W * H‖ ^ 2 - lam * Real.log (Y + delta • 1).det +
        ⟪Y - H * Hᵀ, Lam⟫_ℝ + (rho / 2) * ‖Y - H * Hᵀ‖ ^ 2 :=
  rfl

/-- When `Y = H * Hᵀ`, the augmented Lagrangian reduces to `inexactMaxVolObj`. -/
theorem admmLagrangian_eq_inexactMaxVolObj_of_eq {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta rho : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ)
    {Y : Matrix (Fin r) (Fin r) ℝ} (Lam : Matrix (Fin r) (Fin r) ℝ)
    (hY : Y = H * Hᵀ) :
    admmLagrangian X lam delta rho W H Y Lam = inexactMaxVolObj X lam delta W H := by
  subst hY
  simp [admmLagrangian, inexactMaxVolObj]

/-- Equivalence of the ADMM `W`-subproblem with nonnegative least squares: minimizing
`W ↦ admmLagrangian X lam delta rho W H Y Lam` over `S` is equivalent to minimizing
`W ↦ (1 / 2 : ℝ) * ‖X - W * H‖ ^ 2` over `S`. -/
theorem admmWSubproblem_equiv {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta rho : ℝ)
    (H : Matrix (Fin r) (Fin n) ℝ) (Y Lam : Matrix (Fin r) (Fin r) ℝ)
    (S : Set (Matrix (Fin m) (Fin r) ℝ)) (W : Matrix (Fin m) (Fin r) ℝ) :
    IsMinOn (fun W' ↦ admmLagrangian X lam delta rho W' H Y Lam) S W ↔
      IsMinOn (fun W' ↦ (1 / 2 : ℝ) * ‖X - W' * H‖ ^ 2) S W := by
  simp only [isMinOn_iff, admmLagrangian_def]
  constructor <;> intro h W' hW' <;> have h0 := h W' hW' <;> linarith

/-- Lipschitz continuity of `W ↦ maxVolGradW X W H` in the Frobenius norm with Lipschitz constant
`‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H * Hᵀ)‖`. -/
theorem norm_maxVolGradW_sub_le {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (W₁ W₂ : Matrix (Fin m) (Fin r) ℝ)
    (H : Matrix (Fin r) (Fin n) ℝ) :
    ‖maxVolGradW X W₁ H - maxVolGradW X W₂ H‖ ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H * Hᵀ)‖ * ‖W₁ - W₂‖ := by
  have hdiff : maxVolGradW X W₁ H - maxVolGradW X W₂ H = (W₁ - W₂) * (H * Hᵀ) := by
    simp only [maxVolGradW, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  rw [hdiff]
  exact frobenius_norm_mul_le_l2_opNorm_right (W₁ - W₂) (H * Hᵀ)

/-- Quadratic descent inequality for `W ↦ (1 / 2 : ℝ) * ‖X - W * H‖ ^ 2` with Lipschitz
constant `L_W = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H * Hᵀ)‖`. -/
theorem half_norm_sq_mul_right_descent {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (W₁ W₂ : Matrix (Fin m) (Fin r) ℝ)
    (H : Matrix (Fin r) (Fin n) ℝ) :
    (1 / 2 : ℝ) * ‖X - W₁ * H‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖X - W₂ * H‖ ^ 2 + ⟪maxVolGradW X W₂ H, W₁ - W₂⟫_ℝ +
        (‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H * Hᵀ)‖ / 2 : ℝ) * ‖W₁ - W₂‖ ^ 2 := by
  have hexp : (1 / 2 : ℝ) * ‖X - W₁ * H‖ ^ 2 =
      (1 / 2 : ℝ) * ‖X - W₂ * H‖ ^ 2 + ⟪maxVolGradW X W₂ H, W₁ - W₂⟫_ℝ +
        (1 / 2 : ℝ) * ‖(W₁ - W₂) * H‖ ^ 2 := by
    have hsplit : X - W₁ * H = (X - W₂ * H) - (W₁ - W₂) * H := by
      rw [Matrix.sub_mul]; abel
    rw [hsplit, norm_sub_sq_real, maxVolGradW,
      frobenius_inner_mul_right H (X - W₂ * H) (W₁ - W₂),
      show X - W₂ * H = -(W₂ * H - X) by abel, Matrix.neg_mul, inner_neg_left]
    ring
  have hquad : ‖(W₁ - W₂) * H‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H * Hᵀ)‖ * ‖W₁ - W₂‖ ^ 2 := by
    have htr : ‖(W₁ - W₂) * H‖ ^ 2 = ⟪(W₁ - W₂) * (H * Hᵀ), W₁ - W₂⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, frobenius_inner_mul_right, Matrix.mul_assoc]
    have hcs : ⟪(W₁ - W₂) * (H * Hᵀ), W₁ - W₂⟫_ℝ ≤
        ‖(W₁ - W₂) * (H * Hᵀ)‖ * ‖W₁ - W₂‖ :=
      real_inner_le_norm _ _
    have hmul := frobenius_norm_mul_le_l2_opNorm_right (W₁ - W₂) (H * Hᵀ)
    nlinarith [norm_nonneg (W₁ - W₂)]
  nlinarith

/-- Iterate record for the TITAN extrapolated gradient update of `W` (Algorithm 2). -/
@[ext]
structure TitanWIter (m r : ℕ) where
  /-- Previous iterate `W_o`. -/
  prev : Matrix (Fin m) (Fin r) ℝ
  /-- Current iterate `W`. -/
  curr : Matrix (Fin m) (Fin r) ℝ
  /-- Inertial sequence parameter `α`. -/
  alpha : ℝ

/-- Inertial parameter recurrence `α_{k+1} = (1 + √(1 + 4 α_k²)) / 2` in TITAN. -/
noncomputable def titanAlphaNext (alpha : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (1 + Real.sqrt (1 + 4 * alpha ^ 2))

/-- Definitional unfolding of `titanAlphaNext`. -/
theorem titanAlphaNext_def (alpha : ℝ) :
    titanAlphaNext alpha = (1 / 2 : ℝ) * (1 + Real.sqrt (1 + 4 * alpha ^ 2)) :=
  rfl

/-- Extrapolation coefficient `β_k = (α_k - 1) / α_{k+1}` in TITAN. -/
noncomputable def titanBeta (alpha : ℝ) : ℝ :=
  (alpha - 1) / titanAlphaNext alpha

/-- Definitional unfolding of `titanBeta`. -/
theorem titanBeta_def (alpha : ℝ) :
    titanBeta alpha = (alpha - 1) / titanAlphaNext alpha :=
  rfl

/-- One inner TITAN iteration for the nonnegative least-squares subproblem in `W`, guarding
`L_W = 0` (`H = 0`) where the gradient `(W * H - X) * Hᵀ` vanishes identically. -/
noncomputable def titanStepW {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (H : Matrix (Fin r) (Fin n) ℝ)
    (st : TitanWIter m r) : TitanWIter m r :=
  let LW : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H * Hᵀ)‖
  let alpha1 : ℝ := titanAlphaNext st.alpha
  let beta : ℝ := (st.alpha - 1) / alpha1
  let Wextra : Matrix (Fin m) (Fin r) ℝ := st.curr + beta • (st.curr - st.prev)
  let step : ℝ := if LW = 0 then 0 else 1 / LW
  let Wnext : Matrix (Fin m) (Fin r) ℝ :=
    nonnegProj (Wextra + step • (X * Hᵀ - Wextra * (H * Hᵀ)))
  { prev := st.curr
    curr := Wnext
    alpha := alpha1 }

/-- Definitional unfolding of `titanStepW`. -/
theorem titanStepW_def {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (H : Matrix (Fin r) (Fin n) ℝ)
    (st : TitanWIter m r) :
    titanStepW X H st =
      let LW : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H * Hᵀ)‖
      let alpha1 : ℝ := titanAlphaNext st.alpha
      let beta : ℝ := (st.alpha - 1) / alpha1
      let Wextra : Matrix (Fin m) (Fin r) ℝ := st.curr + beta • (st.curr - st.prev)
      let step : ℝ := if LW = 0 then 0 else 1 / LW
      let Wnext : Matrix (Fin m) (Fin r) ℝ :=
        nonnegProj (Wextra + step • (X * Hᵀ - Wextra * (H * Hᵀ)))
      { prev := st.curr
        curr := Wnext
        alpha := alpha1 } :=
  rfl

/-- For every `alpha : ℝ`, `1 ≤ titanAlphaNext alpha`. -/
theorem titanAlphaNext_ge_one (alpha : ℝ) : 1 ≤ titanAlphaNext alpha := by
  rw [titanAlphaNext_def]
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (1 + 4 * alpha ^ 2) :=
    Real.one_le_sqrt.mpr (by linarith [sq_nonneg alpha])
  linarith

/-- Whenever `1 ≤ alpha`, the TITAN extrapolation parameter `titanBeta alpha` lies in `[0, 1)`. -/
theorem titanBeta_mem_Ico {alpha : ℝ} (halpha : 1 ≤ alpha) :
    titanBeta alpha ∈ Set.Ico 0 1 := by
  rw [titanBeta_def, Set.mem_Ico]
  have h1 : 1 ≤ titanAlphaNext alpha := titanAlphaNext_ge_one alpha
  have hpos : 0 < titanAlphaNext alpha := lt_of_lt_of_le zero_lt_one h1
  refine ⟨div_nonneg (sub_nonneg.mpr halpha) hpos.le, (div_lt_one hpos).mpr ?_⟩
  rw [titanAlphaNext_def]
  have hsqrt : 2 * alpha < 1 + Real.sqrt (1 + 4 * alpha ^ 2) := by
    have h2 : 2 * alpha = Real.sqrt (4 * alpha ^ 2) := by
      rw [show 4 * alpha ^ 2 = (2 * alpha) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    have hlt : Real.sqrt (4 * alpha ^ 2) < Real.sqrt (1 + 4 * alpha ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) (by linarith)
    linarith
  linarith

/-- Every TITAN step produces an entrywise nonnegative matrix `Wnext`. -/
theorem titanStepW_nonneg {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (H : Matrix (Fin r) (Fin n) ℝ)
    (st : TitanWIter m r) :
    (titanStepW X H st).curr.IsEntrywiseNonneg := by
  dsimp only [titanStepW]
  exact isEntrywiseNonneg_nonnegProj _

end AdmmAndTitanW

end Papers.arxiv_2602_04795
