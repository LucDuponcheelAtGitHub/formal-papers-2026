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
public import PaperLib.Analysis.Matrix.KroneckerGradient
public import PaperLib.Optimization.FirstOrder.RelativeSmoothness
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2602_04795.AdgradAndTitan
public import Papers.arxiv_2602_04795.QuarticBregmanKernel
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Convex.HessianTaylor
import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.BregmanIteration
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Quartic Bregman Surrogate and Second-Order Relative Smoothness for ADMM

Formalization under standard Lean axioms of the quartic-quadratic Bregman surrogate and
second-order relative smoothness for the ADMM `H`-subproblem in MaxVol NMF from Section 3.2 of
Olivier Vu Thanh and Nicolas Gillis, *Maximum-Volume Nonnegative Matrix Factorization*
(`arXiv:2602.04795v1`):

- **Relative smoothness and ADMM surrogate majorization**: `quarticFidelity_le_bregman`,
  `isRelativelySmoothOn_quarticFidelity`, `admmHSurrogate`, `admmHSurrogate_def`,
  `admmHSurrogate_self`, `admmLagrangian_le_admmHSurrogate`, `admmHSurrogateGrad`,
  `admmHSurrogateGrad_def`, `admmHSurrogateGrad_self`, `hasGradientAt_admmHSurrogate`,
  `hasFDerivAt_admmHSurrogate`, `admmAlphaTilde`, `admmAlphaTilde_def`, `admmSigmaTilde`,
  `admmSigmaTilde_def`, `secondDeriv_admmHSurrogate_eq`, `secondDeriv_admmHSurrogate_le`,
  `admmHSurrogate_le_bregman`, `admmLagrangian_le_bregman`,
  `isRelativelySmoothOn_admmHSurrogate`, `isRelativelySmoothOn_admmLagrangian`.

## Source correspondence

- `MaxVol-NMF-arXiv.tex` (`arXiv:2602.04795v1`):
  - Section 3.2 (quartic fidelity relative smoothness, ADMM augmented Lagrangian surrogate
    majorization, and second-order Hessian majorization):
    `quarticFidelity_le_bregman`, `isRelativelySmoothOn_quarticFidelity`, `admmHSurrogate`,
    `admmLagrangian_le_admmHSurrogate`, `secondDeriv_admmHSurrogate_eq`,
    `secondDeriv_admmHSurrogate_le`, `admmLagrangian_le_bregman`,
    `isRelativelySmoothOn_admmHSurrogate`, `isRelativelySmoothOn_admmLagrangian`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_04795

open Filter Set Topology WithLp
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### Private Calculus and Frobenius Helpers -/

section PrivateHelpers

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

private lemma hasGradientAt_of_norm_sub_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {g x : E} {b : E → ℝ}
    (hb : Continuous b) (hle : ∀ u : E, |f (x + u) - f x - ⟪g, u⟫_ℝ| ≤ b u * ‖u‖ ^ 2) :
    HasGradientAt f g x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  exact hasFDerivAt_of_norm_sub_le_gen hb fun u ↦ by simpa [Real.norm_eq_abs] using hle u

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
    rw [hsub, norm_sub_sq_real (X - W * H) (W * dH), ← frobenius_inner_mul_left W (W * H - X) dH,
      show W * H - X = -(X - W * H) by abel, inner_neg_left]
    ring
  rw [hrem, abs_of_nonneg (by positivity)]
  nlinarith [pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul W dH) 2]

private lemma frobenius_norm_mul_transpose_le {r n : ℕ}
    (A B : Matrix (Fin r) (Fin n) ℝ) : ‖A * Bᵀ‖ ≤ ‖A‖ * ‖B‖ :=
  (Matrix.frobenius_norm_mul A Bᵀ).trans_eq (by rw [Matrix.frobenius_norm_transpose])

private lemma frobenius_inner_symm_mul_left {r n : ℕ}
    (Lam : Matrix (Fin r) (Fin r) ℝ) (U : Matrix (Fin r) (Fin n) ℝ) :
    ⟪Lam * U, U⟫_ℝ = ⟪Lamᵀ * U, U⟫_ℝ := by
  simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [← Matrix.trace_transpose]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]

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

private lemma hasFDerivAt_frobInnerCLM_of_hasGradientAt {r n : ℕ}
    {F : Matrix (Fin r) (Fin n) ℝ → ℝ} {G X : Matrix (Fin r) (Fin n) ℝ}
    (h : HasGradientAt F G X) :
    HasFDerivAt F (frobInnerCLM G) X := by
  rw [hasGradientAt_iff_isLittleO] at h; rw [hasFDerivAt_iff_isLittleO]
  simpa only [frobInnerCLM_apply] using h

private lemma hasGradientAt_of_hasFDerivAt_frobInnerCLM {r n : ℕ}
    {F : Matrix (Fin r) (Fin n) ℝ → ℝ} {G X : Matrix (Fin r) (Fin n) ℝ}
    (h : HasFDerivAt F (frobInnerCLM G) X) :
    HasGradientAt F G X := by
  rw [hasFDerivAt_iff_isLittleO] at h; rw [hasGradientAt_iff_isLittleO]
  simpa only [frobInnerCLM_apply] using h

private lemma contDiff_inner_frob {r n : ℕ} (M : Matrix (Fin r) (Fin n) ℝ) :
    ContDiff ℝ ⊤ (fun H : Matrix (Fin r) (Fin n) ℝ ↦ ⟪M, H⟫_ℝ) :=
  (frobInnerCLM M).contDiff

private lemma frobenius_inner_mul_le_l2_opNorm {r n : ℕ}
    (M : Matrix (Fin r) (Fin r) ℝ) (U : Matrix (Fin r) (Fin n) ℝ) :
    ⟪M * U, U⟫_ℝ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖U‖ ^ 2 := by
  have hin : ⟪M * U, U⟫_ℝ = ∑ j : Fin n, ⟪toLp 2 (fun i : Fin r ↦ U i j),
      Matrix.toEuclideanCLM (𝕜 := ℝ) M (toLp 2 (fun i : Fin r ↦ U i j))⟫_ℝ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.inner_toEuclideanCLM]
    simp only [dotProduct, Matrix.mul_apply, Matrix.mulVec]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hnsq : ‖U‖ ^ 2 = ∑ j : Fin n, ‖toLp 2 (fun i : Fin r ↦ U i j)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
  rw [hin, hnsq, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set u := toLp 2 (fun i : Fin r ↦ U i j)
  calc ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) M u⟫_ℝ
      ≤ ‖u‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M u‖ := real_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖u‖) :=
        mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm u) (norm_nonneg u)
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M‖ * ‖u‖ ^ 2 := by ring

private noncomputable def frobLeftMulCLM {m r n : ℕ} (M : Matrix (Fin m) (Fin r) ℝ) :
    FrobCLM (Matrix (Fin r) (Fin n) ℝ) (Matrix (Fin m) (Fin n) ℝ) :=
  mkFrobCLM (fun U ↦ M * U) (Matrix.mul_add M)
    (fun c U ↦ by ext i j; simp [Matrix.mul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm])
    ‖M‖ (Matrix.frobenius_norm_mul M)

@[simp]
private lemma frobLeftMulCLM_apply {m r n : ℕ}
    (M : Matrix (Fin m) (Fin r) ℝ) (U : Matrix (Fin r) (Fin n) ℝ) :
    frobLeftMulCLM M U = M * U := rfl

private noncomputable def frobRightMulCLM {r n : ℕ} (N : Matrix (Fin n) (Fin n) ℝ) :
    FrobCLM (Matrix (Fin r) (Fin n) ℝ) (Matrix (Fin r) (Fin n) ℝ) :=
  mkFrobCLM (fun U ↦ U * N) (fun A B ↦ Matrix.add_mul A B N)
    (fun c U ↦ by ext i j; simp [Matrix.mul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc])
    ‖N‖ (fun U ↦ (Matrix.frobenius_norm_mul U N).trans_eq (mul_comm _ _))

@[simp]
private lemma frobRightMulCLM_apply {r n : ℕ}
    (N : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin r) (Fin n) ℝ) :
    frobRightMulCLM N U = U * N := rfl

private noncomputable def frobConjTransposeMulCLM {r n : ℕ} (Z : Matrix (Fin r) (Fin n) ℝ) :
    FrobCLM (Matrix (Fin r) (Fin n) ℝ) (Matrix (Fin r) (Fin n) ℝ) :=
  mkFrobCLM (fun U ↦ Z * Uᵀ * Z)
    (fun A B ↦ by rw [Matrix.transpose_add, Matrix.mul_add, Matrix.add_mul])
    (fun c U ↦ by
      ext i j
      simp [Matrix.mul_apply, Matrix.transpose_apply, smul_eq_mul, Finset.mul_sum,
        mul_left_comm, mul_comm])
    (‖Z‖ * ‖Z‖) fun U ↦ by
      calc ‖Z * Uᵀ * Z‖ ≤ ‖Z * Uᵀ‖ * ‖Z‖ := Matrix.frobenius_norm_mul _ Z
        _ ≤ (‖Z‖ * ‖Uᵀ‖) * ‖Z‖ :=
            mul_le_mul_of_nonneg_right (Matrix.frobenius_norm_mul Z Uᵀ) (norm_nonneg _)
        _ = ‖Z‖ * ‖Z‖ * ‖U‖ := by rw [Matrix.frobenius_norm_transpose]; ring

@[simp]
private lemma frobConjTransposeMulCLM_apply {r n : ℕ}
    (Z U : Matrix (Fin r) (Fin n) ℝ) : frobConjTransposeMulCLM Z U = Z * Uᵀ * Z := rfl

private lemma contDiff_mul_self_transpose (r n : ℕ) :
    ContDiff ℝ ⊤ (fun H : Matrix (Fin r) (Fin n) ℝ ↦ H * Hᵀ) := by
  let mulCLM : FrobCLM (Matrix (Fin r) (Fin n) ℝ)
      (FrobCLM (Matrix (Fin n) (Fin r) ℝ) (Matrix (Fin r) (Fin r) ℝ)) :=
    mkFrobCLM frobLeftMulCLM
      (fun A B ↦ ContinuousLinearMap.ext fun U ↦ by
        simp only [add_apply, frobLeftMulCLM_apply, Matrix.add_mul])
      (fun c A ↦ ContinuousLinearMap.ext fun U ↦ by
        simp only [smul_apply, frobLeftMulCLM_apply, Matrix.smul_mul])
      1 (fun A ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun U ↦
        (Matrix.frobenius_norm_mul A U).trans_eq (by ring))
  let trCLM : FrobCLM (Matrix (Fin r) (Fin n) ℝ) (Matrix (Fin n) (Fin r) ℝ) :=
    mkFrobCLM Matrix.transpose Matrix.transpose_add (fun _ _ ↦ rfl) 1
      (fun U ↦ by rw [one_mul, Matrix.frobenius_norm_transpose])
  exact mulCLM.isBoundedBilinearMap.contDiff (n := ⊤) |>.comp (contDiff_id.prodMk trCLM.contDiff)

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

private lemma relSmooth_of_secondDeriv_nonneg_frob {r n : ℕ}
    {φ f : Matrix (Fin r) (Fin n) ℝ → ℝ}
    {gφ gf : Matrix (Fin r) (Fin n) ℝ → Matrix (Fin r) (Fin n) ℝ}
    {Hη : Matrix (Fin r) (Fin n) ℝ →
      FrobCLM (Matrix (Fin r) (Fin n) ℝ) (Matrix (Fin r) (Fin n) ℝ)}
    (hC2 : ContDiff ℝ 2 (fun z ↦ φ z - f z))
    (hφ : ∀ x, HasFDerivAt φ (frobInnerCLM (gφ x)) x)
    (hf : ∀ x, HasFDerivAt f (frobInnerCLM (gf x)) x)
    (hH : ∀ x, HasFDerivAt (fun z ↦ gφ z - gf z) (Hη x) x)
    (hnonneg : ∀ x u, 0 ≤ ⟪Hη x u, u⟫_ℝ) (x y : Matrix (Fin r) (Fin n) ℝ) :
    f x - f y - ⟪gf y, x - y⟫_ℝ ≤ bregmanDivergence φ x y := by
  let η : Matrix (Fin r) (Fin n) ℝ → ℝ := fun z ↦ φ z - f z
  have hgη : ∀ z, HasFDerivAt η (frobInnerCLM (gφ z - gf z)) z := fun z ↦ by
    refine ((hφ z).sub (hf z)).congr_fderiv ?_
    ext v; simp only [frobInnerCLM_apply, sub_apply, inner_sub_left]
  have h2nd : ∀ z u, 0 ≤ fderiv ℝ (fderiv ℝ η) z u u := fun z u ↦ by
    rw [secondDeriv_eval_of_hasFDerivAt_frob hgη hH z u]
    exact hnonneg z u
  have htay := Convex.quadratic_le_taylorRemainder_of_convex (η := η) isOpen_univ
    hC2.contDiffOn convex_univ (Set.subset_univ _) (c := 0)
    (fun z _ u ↦ by rw [zero_mul]; exact h2nd z u)
    (Set.mem_univ x) (Set.mem_univ y)
  have hrem : Convex.taylorRemainder η x y =
      bregmanDivergence φ x y - (f x - f y - ⟪gf y, x - y⟫_ℝ) := by
    rw [(hgη y).taylorRemainder_eq, (hφ y).bregmanDivergence_eq]
    simp only [η, frobInnerCLM_apply, inner_sub_left]
    ring
  rw [hrem] at htay
  linarith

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

private lemma hasGradientAt_quarticFidelity {r n : ℕ}
    {Y : Matrix (Fin r) (Fin r) ℝ} (hY : Yᵀ = Y) (Z : Matrix (Fin r) (Fin n) ℝ) :
    HasGradientAt (fun H : Matrix (Fin r) (Fin n) ℝ ↦ (1 / 2 : ℝ) * ‖Y - H * Hᵀ‖ ^ 2)
      ((2 : ℝ) • ((Z * Zᵀ - Y) * Z)) Z := by
  refine hasGradientAt_of_norm_sub_le
    (b := fun U ↦ (1 / 2 : ℝ) * (2 * ‖Z‖ + ‖U‖) ^ 2 + ‖Z * Zᵀ - Y‖) (by fun_prop) fun U ↦ ?_
  set R : Matrix (Fin r) (Fin r) ℝ := Z * Zᵀ - Y
  have hRT : Rᵀ = R := by
    simp only [R, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose, hY]
  have hsplit : Y - (Z + U) * (Z + U)ᵀ = -R - (U * Zᵀ + Z * Uᵀ + U * Uᵀ) := by
    simp only [R, Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
  have hn1 : ‖Y - Z * Zᵀ‖ ^ 2 = ‖R‖ ^ 2 := by
    rw [show Y - Z * Zᵀ = -R by simp [R], norm_neg]
  have hn2 : ‖-R - (U * Zᵀ + Z * Uᵀ + U * Uᵀ)‖ ^ 2 =
      ‖R‖ ^ 2 + 2 * ⟪R, U * Zᵀ + Z * Uᵀ + U * Uᵀ⟫_ℝ + ‖U * Zᵀ + Z * Uᵀ + U * Uᵀ‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_neg, inner_neg_left]; ring
  have hin1 : ⟪R, U * Zᵀ⟫_ℝ = ⟪R * Z, U⟫_ℝ := by
    rw [frobenius_inner_mul_right Zᵀ R U, Matrix.transpose_transpose]
  have hin2 : ⟪R, Z * Uᵀ⟫_ℝ = ⟪R * Z, U⟫_ℝ := by
    rw [frob_inner_comm (R * Z) U]
    simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, hRT]
    rw [← Matrix.mul_assoc R Z Uᵀ, Matrix.trace_mul_comm (R * Z) Uᵀ]
  have hrem : (1 / 2 : ℝ) * ‖Y - (Z + U) * (Z + U)ᵀ‖ ^ 2 - (1 / 2 : ℝ) * ‖Y - Z * Zᵀ‖ ^ 2 -
      ⟪(2 : ℝ) • ((Z * Zᵀ - Y) * Z), U⟫_ℝ =
      (1 / 2 : ℝ) * ‖U * Zᵀ + Z * Uᵀ + U * Uᵀ‖ ^ 2 + ⟪R, U * Uᵀ⟫_ℝ := by
    rw [hsplit, hn1, hn2, inner_add_right, inner_add_right, hin1, hin2, frob_smul_inner]
    dsimp only [R]
    ring
  rw [hrem]
  have hn : ‖U * Zᵀ + Z * Uᵀ + U * Uᵀ‖ ≤ (2 * ‖Z‖ + ‖U‖) * ‖U‖ := by
    calc ‖U * Zᵀ + Z * Uᵀ + U * Uᵀ‖
        ≤ (‖U * Zᵀ‖ + ‖Z * Uᵀ‖) + ‖U * Uᵀ‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (‖U‖ * ‖Z‖ + ‖Z‖ * ‖U‖) + ‖U‖ * ‖U‖ := add_le_add
          (add_le_add (frobenius_norm_mul_transpose_le U Z) (frobenius_norm_mul_transpose_le Z U))
          (frobenius_norm_mul_transpose_le U U)
      _ = (2 * ‖Z‖ + ‖U‖) * ‖U‖ := by ring
  have hsq : ‖U * Zᵀ + Z * Uᵀ + U * Uᵀ‖ ^ 2 ≤ (2 * ‖Z‖ + ‖U‖) ^ 2 * ‖U‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hcs : |⟪R, U * Uᵀ⟫_ℝ| ≤ ‖R‖ * ‖U‖ ^ 2 := (abs_real_inner_le_norm R (U * Uᵀ)).trans
    (mul_le_mul_of_nonneg_left (by simpa [sq] using frobenius_norm_mul_transpose_le U U)
      (norm_nonneg _))
  calc |(1 / 2 : ℝ) * ‖U * Zᵀ + Z * Uᵀ + U * Uᵀ‖ ^ 2 + ⟪R, U * Uᵀ⟫_ℝ|
      ≤ |(1 / 2 : ℝ) * ‖U * Zᵀ + Z * Uᵀ + U * Uᵀ‖ ^ 2| + |⟪R, U * Uᵀ⟫_ℝ| := abs_add_le _ _
    _ = (1 / 2 : ℝ) * ‖U * Zᵀ + Z * Uᵀ + U * Uᵀ‖ ^ 2 + |⟪R, U * Uᵀ⟫_ℝ| := by
        rw [abs_of_nonneg (by positivity)]
    _ ≤ ((1 / 2 : ℝ) * (2 * ‖Z‖ + ‖U‖) ^ 2 + ‖R‖) * ‖U‖ ^ 2 := by linarith

end PrivateHelpers

/-! ### Relative Smoothness, ADMM Surrogate Majorization, and KKT Water-Filling Form -/

section QuarticSurrogateAndBregman

/-- Relative smoothness of the quartic fidelity `g(H) = (1 / 2) * ‖Y - H * Hᵀ‖ ^ 2` with
respect to `quarticSurrogateKernel 6 (2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Y‖)` for symmetric
`Y`. -/
theorem quarticFidelity_le_bregman {r n : ℕ}
    {Y : Matrix (Fin r) (Fin r) ℝ} (hY : Yᵀ = Y)
    (H Hk : Matrix (Fin r) (Fin n) ℝ) :
    (1 / 2 : ℝ) * ‖Y - H * Hᵀ‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖Y - Hk * Hkᵀ‖ ^ 2 +
        ⟪(2 : ℝ) • ((Hk * Hkᵀ - Y) * Hk), H - Hk⟫_ℝ +
        bregmanDivergence
          (quarticSurrogateKernel 6 (2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Y‖)) H Hk := by
  set sigma : ℝ := 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Y‖
  let Hη : Matrix (Fin r) (Fin n) ℝ →
      FrobCLM (Matrix (Fin r) (Fin n) ℝ) (Matrix (Fin r) (Fin n) ℝ) := fun Z ↦
    ((6 * ‖Z‖ ^ 2 + sigma) • frobIdCLM r n + frobSmulRightCLM Z ((12 : ℝ) • Z)) -
      (2 : ℝ) • (frobRightMulCLM (Zᵀ * Z) + frobConjTransposeMulCLM Z +
        frobLeftMulCLM (Z * Zᵀ - Y))
  have hHη : ∀ Z : Matrix (Fin r) (Fin n) ℝ,
      HasFDerivAt (fun W' : Matrix (Fin r) (Fin n) ℝ ↦
        quarticSurrogateKernelGrad 6 sigma W' - (2 : ℝ) • ((W' * W'ᵀ - Y) * W')) (Hη Z) Z := by
    intro Z
    refine hasFDerivAt_of_norm_sub_le_gen (b := fun U ↦ 24 * ‖Z‖ + 8 * ‖U‖)
      (by fun_prop) fun U ↦ ?_
    have hrem : (quarticSurrogateKernelGrad 6 sigma (Z + U) -
          (2 : ℝ) • (((Z + U) * (Z + U)ᵀ - Y) * (Z + U))) -
        (quarticSurrogateKernelGrad 6 sigma Z - (2 : ℝ) • ((Z * Zᵀ - Y) * Z)) - Hη Z U =
        (6 * ‖U‖ ^ 2) • Z + (12 * ⟪Z, U⟫_ℝ + 6 * ‖U‖ ^ 2) • U -
          (2 : ℝ) • ((U * Zᵀ + Z * Uᵀ) * U + (U * Uᵀ) * Z + (U * Uᵀ) * U) := by
      simp only [quarticSurrogateKernelGrad_def, Hη, sub_apply, add_apply, smul_apply,
        frobIdCLM_apply, frobSmulRightCLM_apply, frobRightMulCLM_apply,
        frobConjTransposeMulCLM_apply, frobLeftMulCLM_apply, norm_add_sq_real,
        Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul,
        Matrix.mul_assoc, smul_add, smul_sub, add_smul, smul_smul]
      module
    rw [hrem]
    have hq : ‖(6 * ‖U‖ ^ 2) • Z + (12 * ⟪Z, U⟫_ℝ + 6 * ‖U‖ ^ 2) • U‖ ≤
        (18 * ‖Z‖ + 6 * ‖U‖) * ‖U‖ ^ 2 := by
      have h0 := norm_quarticGrad_rem_le 6 Z U
      rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)] at h0
      convert h0 using 3 <;> norm_num
    have hUZT := frobenius_norm_mul_transpose_le U Z
    have hZUT := frobenius_norm_mul_transpose_le Z U
    have hUUT := frobenius_norm_mul_transpose_le U U
    have hmul_le : ‖(U * Zᵀ + Z * Uᵀ) * U + (U * Uᵀ) * Z + (U * Uᵀ) * U‖ ≤
        (3 * ‖Z‖ + ‖U‖) * ‖U‖ ^ 2 := by
      calc ‖(U * Zᵀ + Z * Uᵀ) * U + (U * Uᵀ) * Z + (U * Uᵀ) * U‖
          ≤ ‖(U * Zᵀ + Z * Uᵀ) * U‖ + ‖(U * Uᵀ) * Z‖ + ‖(U * Uᵀ) * U‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ ‖U * Zᵀ + Z * Uᵀ‖ * ‖U‖ + ‖U * Uᵀ‖ * ‖Z‖ + ‖U * Uᵀ‖ * ‖U‖ :=
            add_le_add (add_le_add (Matrix.frobenius_norm_mul _ U)
              (Matrix.frobenius_norm_mul _ Z)) (Matrix.frobenius_norm_mul _ U)
        _ ≤ (‖U * Zᵀ‖ + ‖Z * Uᵀ‖) * ‖U‖ + (‖U‖ * ‖U‖) * ‖Z‖ + (‖U‖ * ‖U‖) * ‖U‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ (‖U‖ * ‖Z‖ + ‖Z‖ * ‖U‖) * ‖U‖ + (‖U‖ * ‖U‖) * ‖Z‖ + (‖U‖ * ‖U‖) * ‖U‖ := by
            gcongr
        _ = (3 * ‖Z‖ + ‖U‖) * ‖U‖ ^ 2 := by ring
    calc ‖(6 * ‖U‖ ^ 2) • Z + (12 * ⟪Z, U⟫_ℝ + 6 * ‖U‖ ^ 2) • U -
            (2 : ℝ) • ((U * Zᵀ + Z * Uᵀ) * U + (U * Uᵀ) * Z + (U * Uᵀ) * U)‖
        ≤ ‖(6 * ‖U‖ ^ 2) • Z + (12 * ⟪Z, U⟫_ℝ + 6 * ‖U‖ ^ 2) • U‖ +
            ‖(2 : ℝ) • ((U * Zᵀ + Z * Uᵀ) * U + (U * Uᵀ) * Z + (U * Uᵀ) * U)‖ := norm_sub_le _ _
      _ ≤ (18 * ‖Z‖ + 6 * ‖U‖) * ‖U‖ ^ 2 + 2 * ((3 * ‖Z‖ + ‖U‖) * ‖U‖ ^ 2) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]; gcongr
      _ = (24 * ‖Z‖ + 8 * ‖U‖) * ‖U‖ ^ 2 := by ring
  have hnonneg : ∀ Z U : Matrix (Fin r) (Fin n) ℝ, 0 ≤ ⟪Hη Z U, U⟫_ℝ := by
    intro Z U
    have h1 : ⟪U * (Zᵀ * Z), U⟫_ℝ = ‖U * Zᵀ‖ ^ 2 := by
      rw [← Matrix.mul_assoc, frob_inner_comm _ U,
        frobenius_inner_mul_right (B := Z) (A := U) (C := U * Zᵀ),
        real_inner_self_eq_norm_sq]
    have h2 : ⟪Z * Uᵀ * Z, U⟫_ℝ = ⟪Z * Uᵀ, U * Zᵀ⟫_ℝ := by
      rw [frob_inner_comm _ U, frobenius_inner_mul_right (B := Z) (A := U) (C := Z * Uᵀ),
        frob_inner_comm]
    have h3 : ⟪(Z * Zᵀ - Y) * U, U⟫_ℝ = ‖Zᵀ * U‖ ^ 2 - ⟪Y * U, U⟫_ℝ := by
      rw [Matrix.sub_mul, inner_sub_left, frob_inner_comm (Z * Zᵀ * U) U,
        Matrix.mul_assoc Z Zᵀ U, frobenius_inner_mul_left Z U (Zᵀ * U),
        real_inner_self_eq_norm_sq]
    have hUZT := frobenius_norm_mul_transpose_le U Z
    have hZUT := frobenius_norm_mul_transpose_le Z U
    have hb1 : ‖U * Zᵀ‖ ^ 2 ≤ ‖Z‖ ^ 2 * ‖U‖ ^ 2 := by
      simpa [mul_pow, mul_comm] using pow_le_pow_left₀ (norm_nonneg _) hUZT 2
    have hb2 : ⟪Z * Uᵀ, U * Zᵀ⟫_ℝ ≤ ‖Z‖ ^ 2 * ‖U‖ ^ 2 :=
      (real_inner_le_norm _ _).trans ((mul_le_mul hZUT hUZT (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq (by ring))
    have hb3 : ‖Zᵀ * U‖ ^ 2 ≤ ‖Z‖ ^ 2 * ‖U‖ ^ 2 := by
      simpa [mul_pow, Matrix.frobenius_norm_transpose] using
        pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul Zᵀ U) 2
    have hbY : -⟪Y * U, U⟫_ℝ ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Y‖ * ‖U‖ ^ 2 := by
      simpa [Matrix.neg_mul, inner_neg_left, map_neg, norm_neg] using
        frobenius_inner_mul_le_l2_opNorm (-Y) U
    have h12 : 0 ≤ 12 * ⟪Z, U⟫_ℝ ^ 2 := by positivity
    simp only [Hη, sub_apply, add_apply, smul_apply, frobIdCLM_apply, frobSmulRightCLM_apply,
      frobRightMulCLM_apply, frobConjTransposeMulCLM_apply, frobLeftMulCLM_apply,
      inner_sub_left, inner_add_left, frob_smul_inner, real_inner_self_eq_norm_sq,
      h1, h2, h3]
    dsimp only [sigma]
    linarith
  have hC2 : ContDiff ℝ 2 (fun Z : Matrix (Fin r) (Fin n) ℝ ↦
      quarticSurrogateKernel 6 sigma Z - (1 / 2 : ℝ) * ‖Y - Z * Zᵀ‖ ^ 2) :=
    ((contDiff_quarticSurrogateKernel_frob 6 sigma).sub (contDiff_const.mul
      ((contDiff_norm_sq_frob r r).comp (contDiff_const.sub
        (contDiff_mul_self_transpose r n))))).of_le le_top
  linarith [relSmooth_of_secondDeriv_nonneg_frob hC2
    (fun Z ↦ hasFDerivAt_frobInnerCLM_of_hasGradientAt
      (hasGradientAt_quarticSurrogateKernel_frob 6 sigma Z))
    (fun Z ↦ hasFDerivAt_frobInnerCLM_of_hasGradientAt (hasGradientAt_quarticFidelity hY Z))
    hHη hnonneg H Hk]

/-- For symmetric `Y`, `H ↦ (1 / 2) * ‖Y - H * Hᵀ‖ ^ 2` is `1`-relatively smooth on `Set.univ`
with respect to `quarticSurrogateKernel 6 (2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Y‖)`. -/
theorem isRelativelySmoothOn_quarticFidelity {r n : ℕ}
    {Y : Matrix (Fin r) (Fin r) ℝ} (hY : Yᵀ = Y) :
    Optimization.IsRelativelySmoothOn Set.univ 1
      (quarticSurrogateKernel 6 (2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Y‖))
      (fun H : Matrix (Fin r) (Fin n) ℝ ↦ (1 / 2 : ℝ) * ‖Y - H * Hᵀ‖ ^ 2) := by
  rw [Optimization.isRelativelySmoothOn_iff]
  intro H _ Hk _
  have hgrad := hasFDerivAt_frobInnerCLM_of_hasGradientAt (hasGradientAt_quarticFidelity hY Hk)
  rw [one_mul, hgrad.fderiv, frobInnerCLM_apply]
  linarith [quarticFidelity_le_bregman hY H Hk]

/-- Majorizing Bregman surrogate `u_{H^k}(H)` for the ADMM `H`-subproblem. -/
noncomputable def admmHSurrogate {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta rho : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (Y Lam : Matrix (Fin r) (Fin r) ℝ)
    (Hk H : Matrix (Fin r) (Fin n) ℝ) : ℝ :=
  let sigma : ℝ := 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Y‖
  let gradG : Matrix (Fin r) (Fin n) ℝ := (2 : ℝ) • ((Hk * Hkᵀ - Y) * Hk)
  let hH : ℝ := quarticSurrogateKernel 6 sigma H
  let hHk : ℝ := quarticSurrogateKernel 6 sigma Hk
  let gradH : Matrix (Fin r) (Fin n) ℝ := quarticSurrogateKernelGrad 6 sigma Hk
  let constH : ℝ :=
    -lam * Real.log (Y + delta • 1).det + ⟪Y, Lam⟫_ℝ +
      rho * ((1 / 2 : ℝ) * ‖Y - Hk * Hkᵀ‖ ^ 2 - ⟪gradG, Hk⟫_ℝ - hHk + ⟪gradH, Hk⟫_ℝ)
  (1 / 2 : ℝ) * ‖X - W * H‖ ^ 2 - ⟪H * Hᵀ, Lam⟫_ℝ +
    rho * ⟪gradG, H⟫_ℝ + rho * hH - rho * ⟪gradH, H⟫_ℝ + constH

/-- Definitional unfolding of `admmHSurrogate`. -/
theorem admmHSurrogate_def {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta rho : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (Y Lam : Matrix (Fin r) (Fin r) ℝ)
    (Hk H : Matrix (Fin r) (Fin n) ℝ) :
    admmHSurrogate X lam delta rho W Y Lam Hk H =
      let sigma : ℝ := 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Y‖
      let gradG : Matrix (Fin r) (Fin n) ℝ := (2 : ℝ) • ((Hk * Hkᵀ - Y) * Hk)
      let hH : ℝ := quarticSurrogateKernel 6 sigma H
      let hHk : ℝ := quarticSurrogateKernel 6 sigma Hk
      let gradH : Matrix (Fin r) (Fin n) ℝ := quarticSurrogateKernelGrad 6 sigma Hk
      let constH : ℝ :=
        -lam * Real.log (Y + delta • 1).det + ⟪Y, Lam⟫_ℝ +
          rho * ((1 / 2 : ℝ) * ‖Y - Hk * Hkᵀ‖ ^ 2 - ⟪gradG, Hk⟫_ℝ - hHk + ⟪gradH, Hk⟫_ℝ)
      (1 / 2 : ℝ) * ‖X - W * H‖ ^ 2 - ⟪H * Hᵀ, Lam⟫_ℝ +
        rho * ⟪gradG, H⟫_ℝ + rho * hH - rho * ⟪gradH, H⟫_ℝ + constH := rfl

/-- At `H = Hk`, the surrogate `admmHSurrogate` equals `admmLagrangian`. -/
theorem admmHSurrogate_self {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta rho : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (Y Lam : Matrix (Fin r) (Fin r) ℝ)
    (Hk : Matrix (Fin r) (Fin n) ℝ) :
    admmHSurrogate X lam delta rho W Y Lam Hk Hk =
      admmLagrangian X lam delta rho W Hk Y Lam := by
  rw [admmHSurrogate_def, admmLagrangian_def, inner_sub_left]; ring

/-- Majorization property: for symmetric `Y` and `0 ≤ rho`,
`admmLagrangian X lam delta rho W H Y Lam ≤ admmHSurrogate X lam delta rho W Y Lam Hk H`. -/
theorem admmLagrangian_le_admmHSurrogate {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta rho : ℝ) (hrho : 0 ≤ rho)
    (W : Matrix (Fin m) (Fin r) ℝ) {Y : Matrix (Fin r) (Fin r) ℝ} (hY : Yᵀ = Y)
    (Lam : Matrix (Fin r) (Fin r) ℝ) (Hk H : Matrix (Fin r) (Fin n) ℝ) :
    admmLagrangian X lam delta rho W H Y Lam ≤
      admmHSurrogate X lam delta rho W Y Lam Hk H := by
  have hfid := quarticFidelity_le_bregman hY H Hk
  rw [bregmanDivergence_quarticSurrogateKernel_frob] at hfid
  have hmul := mul_le_mul_of_nonneg_left hfid hrho
  rw [admmLagrangian_def, admmHSurrogate_def]
  rw [inner_sub_left, inner_sub_right, inner_sub_right] at *
  linarith

/-- Frobenius gradient `∇u_{H^k}(H)` of `admmHSurrogate X lam delta rho W Y Lam Hk` at `H`. -/
noncomputable def admmHSurrogateGrad {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin m) (Fin r) ℝ)
    (Y Lam : Matrix (Fin r) (Fin r) ℝ) (rho : ℝ)
    (Hk H : Matrix (Fin r) (Fin n) ℝ) : Matrix (Fin r) (Fin n) ℝ :=
  let sigma : ℝ := 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Y‖
  Wᵀ * (W * H - X) - (Lam + Lamᵀ) * H +
    rho • ((2 : ℝ) • ((Hk * Hkᵀ - Y) * Hk) +
      quarticSurrogateKernelGrad 6 sigma H - quarticSurrogateKernelGrad 6 sigma Hk)

/-- Definitional unfolding of `admmHSurrogateGrad`. -/
theorem admmHSurrogateGrad_def {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin m) (Fin r) ℝ)
    (Y Lam : Matrix (Fin r) (Fin r) ℝ) (rho : ℝ)
    (Hk H : Matrix (Fin r) (Fin n) ℝ) :
    admmHSurrogateGrad X W Y Lam rho Hk H =
      let sigma : ℝ := 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Y‖
      Wᵀ * (W * H - X) - (Lam + Lamᵀ) * H +
        rho • ((2 : ℝ) • ((Hk * Hkᵀ - Y) * Hk) +
          quarticSurrogateKernelGrad 6 sigma H - quarticSurrogateKernelGrad 6 sigma Hk) := rfl

/-- At `H = Hk`, `admmHSurrogateGrad` simplifies to
`Wᵀ * (W * Hk - X) - (Lam + Lamᵀ) * Hk + (2 * rho) • ((Hk * Hkᵀ - Y) * Hk)`. -/
theorem admmHSurrogateGrad_self {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin m) (Fin r) ℝ)
    (Y Lam : Matrix (Fin r) (Fin r) ℝ) (rho : ℝ)
    (Hk : Matrix (Fin r) (Fin n) ℝ) :
    admmHSurrogateGrad X W Y Lam rho Hk Hk =
      Wᵀ * (W * Hk - X) - (Lam + Lamᵀ) * Hk + (2 * rho) • ((Hk * Hkᵀ - Y) * Hk) := by
  dsimp only [admmHSurrogateGrad]
  rw [add_sub_cancel_right, smul_smul, mul_comm rho 2]

private lemma hasGradientAt_inner_mul_self_transpose {r n : ℕ}
    (Lam : Matrix (Fin r) (Fin r) ℝ) (Z : Matrix (Fin r) (Fin n) ℝ) :
    HasGradientAt (fun H : Matrix (Fin r) (Fin n) ℝ ↦ ⟪H * Hᵀ, Lam⟫_ℝ)
      ((Lam + Lamᵀ) * Z) Z := by
  refine hasGradientAt_of_norm_sub_le (b := fun _ ↦ ‖Lam‖) (by fun_prop) fun U ↦ ?_
  have hin1 : ⟪U * Zᵀ, Lam⟫_ℝ = ⟪Lam * Z, U⟫_ℝ := by
    rw [frob_inner_comm, frobenius_inner_mul_right Zᵀ Lam U, Matrix.transpose_transpose]
  have hin2 : ⟪Z * Uᵀ, Lam⟫_ℝ = ⟪Lamᵀ * Z, U⟫_ℝ := by
    simp only [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose]
    rw [Matrix.mul_assoc U Zᵀ Lam, Matrix.trace_mul_comm U (Zᵀ * Lam)]
  have hrem : ⟪(Z + U) * (Z + U)ᵀ, Lam⟫_ℝ - ⟪Z * Zᵀ, Lam⟫_ℝ -
      ⟪(Lam + Lamᵀ) * Z, U⟫_ℝ = ⟪U * Uᵀ, Lam⟫_ℝ := by
    rw [Matrix.transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      inner_add_left, inner_add_left, inner_add_left, hin1, hin2, Matrix.add_mul, inner_add_left]
    ring
  rw [hrem]
  have hcs := abs_real_inner_le_norm (U * Uᵀ) Lam
  have hUUT : ‖U * Uᵀ‖ ≤ ‖U‖ ^ 2 := by
    simpa [sq] using frobenius_norm_mul_transpose_le U U
  nlinarith [norm_nonneg Lam]

private lemma hasFDerivAt_admmHSurrogate_frob {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta rho : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (Y Lam : Matrix (Fin r) (Fin r) ℝ)
    (Hk H : Matrix (Fin r) (Fin n) ℝ) :
    HasFDerivAt (admmHSurrogate X lam delta rho W Y Lam Hk)
      (frobInnerCLM (admmHSurrogateGrad X W Y Lam rho Hk H)) H := by
  set sigma : ℝ := 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Y‖
  set gradG : Matrix (Fin r) (Fin n) ℝ := (2 : ℝ) • ((Hk * Hkᵀ - Y) * Hk)
  set gradH : Matrix (Fin r) (Fin n) ℝ := quarticSurrogateKernelGrad 6 sigma Hk
  have h1 := hasFDerivAt_frobInnerCLM_of_hasGradientAt
    (hasGradientAt_half_norm_sq_sub_mul_left X W H)
  have h2 := hasFDerivAt_frobInnerCLM_of_hasGradientAt
    (hasGradientAt_inner_mul_self_transpose Lam H)
  have h3 := ((frobInnerCLM gradG).hasFDerivAt (x := H)).const_mul rho
  have h4 := (hasFDerivAt_frobInnerCLM_of_hasGradientAt
    (hasGradientAt_quarticSurrogateKernel_frob 6 sigma H)).const_mul rho
  have h5 := ((frobInnerCLM gradH).hasFDerivAt (x := H)).const_mul rho
  have hsum := ((((h1.sub h2).add h3).add h4).sub h5).add_const
    (-lam * Real.log (Y + delta • 1).det + ⟪Y, Lam⟫_ℝ +
      rho * ((1 / 2 : ℝ) * ‖Y - Hk * Hkᵀ‖ ^ 2 - ⟪gradG, Hk⟫_ℝ -
        quarticSurrogateKernel 6 sigma Hk + ⟪gradH, Hk⟫_ℝ))
  refine hsum.congr_fderiv ?_
  ext U
  dsimp only [sigma, gradG, gradH]
  simp only [admmHSurrogateGrad_def, frobInnerCLM_apply, sub_apply, add_apply, smul_apply,
    smul_eq_mul, inner_sub_left, inner_add_left, frob_smul_inner]
  ring

/-- Frobenius gradient of `H ↦ admmHSurrogate X lam delta rho W Y Lam Hk H` at `H`. -/
theorem hasGradientAt_admmHSurrogate {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta rho : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (Y Lam : Matrix (Fin r) (Fin r) ℝ)
    (Hk H : Matrix (Fin r) (Fin n) ℝ) :
    HasGradientAt (admmHSurrogate X lam delta rho W Y Lam Hk)
      (admmHSurrogateGrad X W Y Lam rho Hk H) H :=
  hasGradientAt_of_hasFDerivAt_frobInnerCLM
    (hasFDerivAt_admmHSurrogate_frob X lam delta rho W Y Lam Hk H)

/-- Fréchet derivative of `H ↦ admmHSurrogate X lam delta rho W Y Lam Hk H` at `H`. -/
theorem hasFDerivAt_admmHSurrogate {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta rho : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (Y Lam : Matrix (Fin r) (Fin r) ℝ)
    (Hk H : Matrix (Fin r) (Fin n) ℝ) :
    HasFDerivAt (admmHSurrogate X lam delta rho W Y Lam Hk)
      (Matrix.frobeniusInnerCLM (admmHSurrogateGrad X W Y Lam rho Hk H)) H :=
  Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM.mp
    (hasGradientAt_admmHSurrogate X lam delta rho W Y Lam Hk H)

/-- Quartic kernel parameter `α̃ = 6 ρ` for the relative smoothness of `u_{H^k}`. -/
def admmAlphaTilde (rho : ℝ) : ℝ := rho * 6

/-- Definitional unfolding of `admmAlphaTilde`. -/
theorem admmAlphaTilde_def (rho : ℝ) : admmAlphaTilde rho = rho * 6 := rfl

/-- Quadratic kernel parameter `σ̃ = 2 ρ ‖Y‖₂ + ‖Wᵀ W - 2 Λᵀ‖₂` for the relative smoothness
of `u_{H^k}`. -/
noncomputable def admmSigmaTilde {m r : ℕ}
    (W : Matrix (Fin m) (Fin r) ℝ) (Y Lam : Matrix (Fin r) (Fin r) ℝ) (rho : ℝ) : ℝ :=
  rho * (2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Y‖) +
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Wᵀ * W - (2 : ℝ) • Lamᵀ)‖

/-- Definitional unfolding of `admmSigmaTilde`. -/
theorem admmSigmaTilde_def {m r : ℕ}
    (W : Matrix (Fin m) (Fin r) ℝ) (Y Lam : Matrix (Fin r) (Fin r) ℝ) (rho : ℝ) :
    admmSigmaTilde W Y Lam rho =
      rho * (2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Y‖) +
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Wᵀ * W - (2 : ℝ) • Lamᵀ)‖ := rfl

private noncomputable def admmHSurrogateHessCLM {m n r : ℕ}
    (W : Matrix (Fin m) (Fin r) ℝ) (Y Lam : Matrix (Fin r) (Fin r) ℝ) (rho : ℝ)
    (Z : Matrix (Fin r) (Fin n) ℝ) :
    FrobCLM (Matrix (Fin r) (Fin n) ℝ) (Matrix (Fin r) (Fin n) ℝ) :=
  let sigma : ℝ := 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Y‖
  frobLeftMulCLM (Wᵀ * W - (Lam + Lamᵀ)) +
    rho • ((6 * ‖Z‖ ^ 2 + sigma) • frobIdCLM r n + frobSmulRightCLM Z ((12 : ℝ) • Z))

private lemma hasFDerivAt_admmHSurrogateGrad {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (W : Matrix (Fin m) (Fin r) ℝ)
    (Y Lam : Matrix (Fin r) (Fin r) ℝ) (rho : ℝ)
    (Hk Z : Matrix (Fin r) (Fin n) ℝ) :
    HasFDerivAt (admmHSurrogateGrad X W Y Lam rho Hk)
      (admmHSurrogateHessCLM W Y Lam rho Z) Z := by
  refine hasFDerivAt_of_norm_sub_le_gen
    (b := fun U ↦ |rho| * (18 * ‖Z‖ + 6 * ‖U‖)) (by fun_prop) fun U ↦ ?_
  have hrem : admmHSurrogateGrad X W Y Lam rho Hk (Z + U) -
      admmHSurrogateGrad X W Y Lam rho Hk Z - admmHSurrogateHessCLM W Y Lam rho Z U =
      rho • ((6 * ‖U‖ ^ 2) • Z + (12 * ⟪Z, U⟫_ℝ + 6 * ‖U‖ ^ 2) • U) := by
    rw [admmHSurrogateGrad_def, admmHSurrogateGrad_def]
    dsimp only [admmHSurrogateHessCLM]
    simp only [quarticSurrogateKernelGrad_def, add_apply, smul_apply, frobIdCLM_apply,
      frobSmulRightCLM_apply, frobLeftMulCLM_apply, norm_add_sq_real, Matrix.mul_add,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]
    module
  rw [hrem, norm_smul, Real.norm_eq_abs]
  have hinner : ‖(6 * ‖U‖ ^ 2) • Z + (12 * ⟪Z, U⟫_ℝ + 6 * ‖U‖ ^ 2) • U‖ ≤
      (18 * ‖Z‖ + 6 * ‖U‖) * ‖U‖ ^ 2 := by
    have h0 := norm_quarticGrad_rem_le 6 Z U
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)] at h0
    convert h0 using 3 <;> norm_num
  calc |rho| * ‖(6 * ‖U‖ ^ 2) • Z + (12 * ⟪Z, U⟫_ℝ + 6 * ‖U‖ ^ 2) • U‖
      ≤ |rho| * ((18 * ‖Z‖ + 6 * ‖U‖) * ‖U‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hinner (abs_nonneg rho)
    _ = (|rho| * (18 * ‖Z‖ + 6 * ‖U‖)) * ‖U‖ ^ 2 := by ring

/-- Exact second directional derivative of `admmHSurrogate`. -/
theorem secondDeriv_admmHSurrogate_eq {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta rho : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (Y Lam : Matrix (Fin r) (Fin r) ℝ)
    (Hk H U : Matrix (Fin r) (Fin n) ℝ) :
    fderiv ℝ (fderiv ℝ (admmHSurrogate X lam delta rho W Y Lam Hk)) H U U =
      ⟪(Wᵀ * W - (2 : ℝ) • Lamᵀ) * U, U⟫_ℝ +
        rho * (2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Y‖) * ‖U‖ ^ 2 +
        rho * 6 * (‖H‖ ^ 2 * ‖U‖ ^ 2 + 2 * ⟪H, U⟫_ℝ ^ 2) := by
  rw [secondDeriv_eval_of_hasFDerivAt_frob
    (hasFDerivAt_admmHSurrogate_frob X lam delta rho W Y Lam Hk)
    (hasFDerivAt_admmHSurrogateGrad X W Y Lam rho Hk) H U]
  simp only [admmHSurrogateHessCLM, add_apply, smul_apply, frobIdCLM_apply,
    frobSmulRightCLM_apply, frobLeftMulCLM_apply, Matrix.sub_mul, Matrix.add_mul,
    Matrix.smul_mul, inner_add_left, inner_sub_left, frob_smul_inner,
    frobenius_inner_symm_mul_left Lam U, real_inner_self_eq_norm_sq]
  ring

/-- Second-order majorization: the Hessian quadratic form of `admmHSurrogate` is bounded above by
that of `quarticSurrogateKernel (admmAlphaTilde rho) (admmSigmaTilde W Y Lam rho)`. -/
theorem secondDeriv_admmHSurrogate_le {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta rho : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (Y Lam : Matrix (Fin r) (Fin r) ℝ)
    (Hk H U : Matrix (Fin r) (Fin n) ℝ) :
    fderiv ℝ (fderiv ℝ (admmHSurrogate X lam delta rho W Y Lam Hk)) H U U ≤
      fderiv ℝ (fderiv ℝ (quarticSurrogateKernel (admmAlphaTilde rho)
        (admmSigmaTilde W Y Lam rho) : Matrix (Fin r) (Fin n) ℝ → ℝ)) H U U := by
  rw [secondDeriv_admmHSurrogate_eq, secondDeriv_quarticSurrogateKernel_eq,
    admmAlphaTilde_def, admmSigmaTilde_def]
  linarith [frobenius_inner_mul_le_l2_opNorm (Wᵀ * W - (2 : ℝ) • Lamᵀ) U]

private lemma contDiff_admmHSurrogate {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta rho : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (Y Lam : Matrix (Fin r) (Fin r) ℝ)
    (Hk : Matrix (Fin r) (Fin n) ℝ) :
    ContDiff ℝ ⊤ (admmHSurrogate X lam delta rho W Y Lam Hk) := by
  set sigma : ℝ := 2 * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Y‖
  set gradG : Matrix (Fin r) (Fin n) ℝ := (2 : ℝ) • ((Hk * Hkᵀ - Y) * Hk)
  set gradH : Matrix (Fin r) (Fin n) ℝ := quarticSurrogateKernelGrad 6 sigma Hk
  have hW : ContDiff ℝ ⊤ (fun H : Matrix (Fin r) (Fin n) ℝ ↦
      (1 / 2 : ℝ) * ‖X - frobLeftMulCLM W H‖ ^ 2) :=
    contDiff_const.mul
      ((contDiff_norm_sq_frob m n).comp (contDiff_const.sub (frobLeftMulCLM W).contDiff))
  have hLam : ContDiff ℝ ⊤ (fun H : Matrix (Fin r) (Fin n) ℝ ↦ ⟪H * Hᵀ, Lam⟫_ℝ) := by
    simpa only [Function.comp_def, frob_inner_comm Lam] using
      (contDiff_inner_frob Lam).comp (contDiff_mul_self_transpose r n)
  exact (((((hW.sub hLam).add (contDiff_const.mul (contDiff_inner_frob gradG))).add
    (contDiff_const.mul (contDiff_quarticSurrogateKernel_frob 6 sigma))).sub
    (contDiff_const.mul (contDiff_inner_frob gradH))).add contDiff_const :
    ContDiff ℝ ⊤ (admmHSurrogate X lam delta rho W Y Lam Hk))

private lemma admmHSurrogate_le_bregman_at {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta rho : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (Y Lam : Matrix (Fin r) (Fin r) ℝ)
    (Hk H H' : Matrix (Fin r) (Fin n) ℝ) :
    admmHSurrogate X lam delta rho W Y Lam Hk H ≤
      admmHSurrogate X lam delta rho W Y Lam Hk H' +
        ⟪admmHSurrogateGrad X W Y Lam rho Hk H', H - H'⟫_ℝ +
        bregmanDivergence
          (quarticSurrogateKernel (admmAlphaTilde rho) (admmSigmaTilde W Y Lam rho)) H H' := by
  set aT := admmAlphaTilde rho
  set sT := admmSigmaTilde W Y Lam rho
  set gu : Matrix (Fin r) (Fin n) ℝ → Matrix (Fin r) (Fin n) ℝ :=
    admmHSurrogateGrad X W Y Lam rho Hk
  let Hη : Matrix (Fin r) (Fin n) ℝ →
      FrobCLM (Matrix (Fin r) (Fin n) ℝ) (Matrix (Fin r) (Fin n) ℝ) := fun Z ↦
    ((aT * ‖Z‖ ^ 2 + sT) • frobIdCLM r n + frobSmulRightCLM Z ((2 * aT) • Z)) -
      admmHSurrogateHessCLM W Y Lam rho Z
  have hHη : ∀ Z : Matrix (Fin r) (Fin n) ℝ,
      HasFDerivAt (fun W' ↦ quarticSurrogateKernelGrad aT sT W' - gu W') (Hη Z) Z := by
    intro Z
    refine hasFDerivAt_of_norm_sub_le_gen (b := fun _ ↦ (0 : ℝ)) (by fun_prop) fun U ↦ ?_
    have hrem : (quarticSurrogateKernelGrad aT sT (Z + U) - gu (Z + U)) -
        (quarticSurrogateKernelGrad aT sT Z - gu Z) - Hη Z U = 0 := by
      dsimp only [Hη, gu, aT]
      rw [admmAlphaTilde_def]
      simp only [quarticSurrogateKernelGrad_def, admmHSurrogateGrad_def,
        admmHSurrogateHessCLM, sub_apply, add_apply, smul_apply, frobIdCLM_apply,
        frobSmulRightCLM_apply, frobLeftMulCLM_apply, norm_add_sq_real, Matrix.mul_add,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.add_mul, Matrix.mul_assoc]
      module
    rw [hrem, norm_zero, zero_mul]
  have hnonneg : ∀ Z U : Matrix (Fin r) (Fin n) ℝ, 0 ≤ ⟪Hη Z U, U⟫_ℝ := by
    intro Z U
    have hval : ⟪Hη Z U, U⟫_ℝ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Wᵀ * W - (2 : ℝ) • Lamᵀ)‖ * ‖U‖ ^ 2 -
          ⟪(Wᵀ * W - (2 : ℝ) • Lamᵀ) * U, U⟫_ℝ := by
      dsimp only [Hη]
      simp only [admmHSurrogateHessCLM, sub_apply, add_apply, smul_apply, frobIdCLM_apply,
        frobSmulRightCLM_apply, frobLeftMulCLM_apply, Matrix.sub_mul, Matrix.add_mul,
        Matrix.smul_mul, inner_sub_left, inner_add_left, frob_smul_inner,
        frobenius_inner_symm_mul_left Lam U, real_inner_self_eq_norm_sq]
      dsimp only [aT, sT]
      rw [admmAlphaTilde_def, admmSigmaTilde_def]
      ring
    rw [hval]
    linarith [frobenius_inner_mul_le_l2_opNorm (Wᵀ * W - (2 : ℝ) • Lamᵀ) U]
  have hC2 : ContDiff ℝ 2 (fun Z : Matrix (Fin r) (Fin n) ℝ ↦
      quarticSurrogateKernel aT sT Z - admmHSurrogate X lam delta rho W Y Lam Hk Z) :=
    ((contDiff_quarticSurrogateKernel_frob aT sT).sub
      (contDiff_admmHSurrogate X lam delta rho W Y Lam Hk)).of_le le_top
  linarith [relSmooth_of_secondDeriv_nonneg_frob hC2
    (fun Z ↦ hasFDerivAt_frobInnerCLM_of_hasGradientAt
      (hasGradientAt_quarticSurrogateKernel_frob aT sT Z))
    (hasFDerivAt_admmHSurrogate_frob X lam delta rho W Y Lam Hk) hHη hnonneg H H']

/-- Bregman majorization of `admmHSurrogate` by `quarticSurrogateKernel` with parameters
`admmAlphaTilde rho` and `admmSigmaTilde W Y Lam rho`. -/
theorem admmHSurrogate_le_bregman {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta rho : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (Y Lam : Matrix (Fin r) (Fin r) ℝ)
    (Hk H : Matrix (Fin r) (Fin n) ℝ) :
    admmHSurrogate X lam delta rho W Y Lam Hk H ≤
      admmHSurrogate X lam delta rho W Y Lam Hk Hk +
        ⟪admmHSurrogateGrad X W Y Lam rho Hk Hk, H - Hk⟫_ℝ +
        bregmanDivergence
          (quarticSurrogateKernel (admmAlphaTilde rho) (admmSigmaTilde W Y Lam rho)) H Hk :=
  admmHSurrogate_le_bregman_at X lam delta rho W Y Lam Hk H Hk

/-- Majorization of the ADMM augmented Lagrangian by the quadratic-quartic Bregman model. -/
theorem admmLagrangian_le_bregman {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta rho : ℝ) (hrho : 0 ≤ rho)
    (W : Matrix (Fin m) (Fin r) ℝ) {Y : Matrix (Fin r) (Fin r) ℝ} (hY : Yᵀ = Y)
    (Lam : Matrix (Fin r) (Fin r) ℝ) (Hk H : Matrix (Fin r) (Fin n) ℝ) :
    admmLagrangian X lam delta rho W H Y Lam ≤
      admmHSurrogate X lam delta rho W Y Lam Hk Hk +
        ⟪admmHSurrogateGrad X W Y Lam rho Hk Hk, H - Hk⟫_ℝ +
        bregmanDivergence
          (quarticSurrogateKernel (admmAlphaTilde rho) (admmSigmaTilde W Y Lam rho)) H Hk :=
  (admmLagrangian_le_admmHSurrogate X lam delta rho hrho W hY Lam Hk H).trans
    (admmHSurrogate_le_bregman X lam delta rho W Y Lam Hk H)

/-- `admmHSurrogate` is `1`-relatively smooth on `Set.univ` with respect to
`quarticSurrogateKernel (admmAlphaTilde rho) (admmSigmaTilde W Y Lam rho)`. -/
theorem isRelativelySmoothOn_admmHSurrogate {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta rho : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (Y Lam : Matrix (Fin r) (Fin r) ℝ)
    (Hk : Matrix (Fin r) (Fin n) ℝ) :
    Optimization.IsRelativelySmoothOn Set.univ 1
      (quarticSurrogateKernel (admmAlphaTilde rho) (admmSigmaTilde W Y Lam rho))
      (admmHSurrogate X lam delta rho W Y Lam Hk) := by
  rw [Optimization.isRelativelySmoothOn_iff_of_hasFDerivAt
    (fun Z _ ↦ hasFDerivAt_frobInnerCLM_of_hasGradientAt
      (hasGradientAt_quarticSurrogateKernel_frob _ _ Z))
    (fun Z _ ↦ hasFDerivAt_admmHSurrogate_frob X lam delta rho W Y Lam Hk Z)]
  intro H _ H' _
  have hle := admmHSurrogate_le_bregman_at X lam delta rho W Y Lam Hk H H'
  rw [bregmanDivergence_quarticSurrogateKernel_frob] at hle
  simp only [frobInnerCLM_apply]
  linarith

private lemma hasFDerivAt_admmLagrangian_H {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta rho : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) {Y : Matrix (Fin r) (Fin r) ℝ} (hY : Yᵀ = Y)
    (Lam : Matrix (Fin r) (Fin r) ℝ) (Hk : Matrix (Fin r) (Fin n) ℝ) :
    HasFDerivAt (fun H ↦ admmLagrangian X lam delta rho W H Y Lam)
      (frobInnerCLM (admmHSurrogateGrad X W Y Lam rho Hk Hk)) Hk := by
  have h1 := hasFDerivAt_frobInnerCLM_of_hasGradientAt
    (hasGradientAt_half_norm_sq_sub_mul_left X W Hk)
  have h2 := hasFDerivAt_frobInnerCLM_of_hasGradientAt
    (hasGradientAt_inner_mul_self_transpose Lam Hk)
  have h3 := (hasFDerivAt_frobInnerCLM_of_hasGradientAt
    (hasGradientAt_quarticFidelity hY Hk)).const_mul rho
  have hsum := ((h1.sub h2).add h3).add_const
    (-lam * Real.log (Y + delta • 1).det + ⟪Y, Lam⟫_ℝ)
  have hfun : (fun H : Matrix (Fin r) (Fin n) ℝ ↦ admmLagrangian X lam delta rho W H Y Lam) =
      fun H ↦ ((1 / 2 : ℝ) * ‖X - W * H‖ ^ 2 - ⟪H * Hᵀ, Lam⟫_ℝ +
        rho * ((1 / 2 : ℝ) * ‖Y - H * Hᵀ‖ ^ 2)) +
        (-lam * Real.log (Y + delta • 1).det + ⟪Y, Lam⟫_ℝ) := by
    ext H
    rw [admmLagrangian_def, inner_sub_left]
    ring
  rw [hfun]
  refine hsum.congr_fderiv ?_
  ext U
  rw [admmHSurrogateGrad_self]
  simp only [frobInnerCLM_apply, add_apply, sub_apply, smul_apply, smul_eq_mul,
    inner_add_left, inner_sub_left, frob_smul_inner]
  ring

/-- For symmetric `Y` and `0 ≤ rho`, the ADMM augmented Lagrangian
`H ↦ admmLagrangian X lam delta rho W H Y Lam` is `1`-relatively smooth on `Set.univ` with respect
to `quarticSurrogateKernel (admmAlphaTilde rho) (admmSigmaTilde W Y Lam rho)`. -/
theorem isRelativelySmoothOn_admmLagrangian {m n r : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam delta rho : ℝ) (hrho : 0 ≤ rho)
    (W : Matrix (Fin m) (Fin r) ℝ) {Y : Matrix (Fin r) (Fin r) ℝ} (hY : Yᵀ = Y)
    (Lam : Matrix (Fin r) (Fin r) ℝ) :
    Optimization.IsRelativelySmoothOn Set.univ 1
      (quarticSurrogateKernel (admmAlphaTilde rho) (admmSigmaTilde W Y Lam rho))
      (fun H ↦ admmLagrangian X lam delta rho W H Y Lam) := by
  rw [Optimization.isRelativelySmoothOn_iff_of_hasFDerivAt
    (fun Z _ ↦ hasFDerivAt_frobInnerCLM_of_hasGradientAt
      (hasGradientAt_quarticSurrogateKernel_frob _ _ Z))
    (fun Z _ ↦ hasFDerivAt_admmLagrangian_H X lam delta rho W hY Lam Z)]
  intro H _ Hk _
  have hle := admmLagrangian_le_bregman X lam delta rho hrho W hY Lam Hk H
  rw [admmHSurrogate_self, bregmanDivergence_quarticSurrogateKernel_frob] at hle
  simp only [frobInnerCLM_apply]
  linarith

end QuarticSurrogateAndBregman

end Papers.arxiv_2602_04795
