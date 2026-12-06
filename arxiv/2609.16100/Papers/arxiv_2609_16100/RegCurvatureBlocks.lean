module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Yunbum Kook, "A simpler
   proof of the Matrix Spencer Theorem", arXiv:2609.16100, https://arxiv.org/abs/2609.16100.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.MatrixBrascampLieb.Defs
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2609_16100.AnalyticCutoff
public import Papers.arxiv_2609_16100.Barrier
public import Papers.arxiv_2609_16100.SmoothApproximation
public import Papers.arxiv_2609_16100.SmoothRegularization

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Operator.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Papers.arxiv_2609_16100.Curvature
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Matrix, Spectral, Resolvent-Perturbation, and Block Helpers for Regularized Curvature

Supporting spectral, trace, quadratic-form, resolvent-perturbation, Taylor derivative, and
normalized block-reduction helpers for the global Bakry--Émery curvature lower bound of the
regularized matrix weight in `Papers.«arxiv-2609.16100».RegCurvature`.

## Main declarations

- `Papers.«arxiv-2609.16100».regNormBlock`: normalized curvature block matrix
  $R^{1/2}(\cdots)R^{1/2}$.
- `Papers.«arxiv-2609.16100».regMatrixWeight_le_of_regNormBlock`: reduction of the global
  Bakry--Émery curvature lower bound to nonnegativity of the `regNormBlock` quadratic form.
- `Papers.«arxiv-2609.16100».regNormBlock_quad_eq`: expansion of the `regNormBlock` quadratic
  form into Euclidean, Taylor Hessian, convex-ramp Hessian, and resolvent-perturbation terms.
- `Papers.«arxiv-2609.16100».norm_sqrt_inv_sub_le`: operator-norm perturbation bound on
  $R(cY)^{1/2} - R(Y)^{1/2}$.
- `Papers.«arxiv-2609.16100».v_grad_dot_self_le` and
  `Papers.«arxiv-2609.16100».abs_sum_trace_pow_dot_mulVec_le`: quadratic trace-form bounds for
  region-2 gradient and Hessian cross terms.
- `dot_herm_mulVec`, `sum_ite_dot`, `trace_sq_nonneg`, `sum_quad_eq_sum_c`, `block_sq_le_trace`,
  `QD_nonneg`, `QD_w_le`: Hermitian dot-product, trace-square, and block-trace helpers used in
  `Papers.«arxiv-2609.16100».RegCurvature`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Topology
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace Nat

namespace Papers.arxiv_2609_16100

private abbrev Mat (d : ℕ) := Matrix (Fin d) (Fin d) ℝ
private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)
private abbrev eVec {n : ℕ} (i : Fin n) : Euc n := EuclideanSpace.single i 1
private abbrev qFn (N : ℕ) (b α r : ℝ) {n d : ℕ} (A : Fin n → Mat d) (s : ℝ) : Euc n → ℝ :=
  fun y ↦ taylorBarrierPotential N b α (s • rescaledMatrix r A y)
private abbrev hessAt {n : ℕ} (f : Euc n → ℝ) (g : Euc n) (i j : Fin n) : ℝ :=
  fderiv ℝ (fderiv ℝ f) g (eVec i) (eVec j)

private abbrev rescaledCLM (r : ℝ) {n d : ℕ} (A : Fin n → Mat d) (s : ℝ) : Euc n →L[ℝ] Mat d :=
  ∑ k : Fin n, (EuclideanSpace.proj k).smulRight ((s / r) • A k)

private lemma rescaledCLM_eq (r : ℝ) {n d : ℕ} (A : Fin n → Mat d) (s : ℝ) (y : Euc n) :
    s • rescaledMatrix r A y = rescaledCLM r A s y := by
  rw [rescaledMatrix_def, smul_smul, mul_one_div, Finset.smul_sum, rescaledCLM]
  simp only [FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
  exact Finset.sum_congr rfl fun k _ ↦ smul_comm _ _ _

private lemma rescaledCLM_single (r : ℝ) {n d : ℕ} (A : Fin n → Mat d) (s : ℝ) (k : Fin n) :
    rescaledCLM r A s (eVec k) = (s / r) • A k := by
  simp [rescaledCLM, ContinuousLinearMap.smulRight_apply]

/-! ### Section 1: Elementary Matrix, Spectral, Trace, and Quadratic-Form Helpers -/

/-- Scalar multiples of real Hermitian matrices remain Hermitian. -/
lemma herm_smul {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (c : ℝ) :
    (c • M).IsHermitian := hM.smul (star_trivial c)

private lemma norm_one_mat_le {d : ℕ} : ‖(1 : Mat d)‖ ≤ 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp

private lemma norm_pow_le_one {d : ℕ} {M : Mat d} (hM : ‖M‖ ≤ 1) : ∀ p : ℕ, ‖M ^ p‖ ≤ 1
  | 0 => by simpa only [pow_zero] using norm_one_mat_le (d := d)
  | p + 1 => by
    rw [pow_succ]
    exact (norm_mul_le _ _).trans
      ((mul_le_mul (norm_pow_le_one hM p) hM (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))

private lemma hessAt_symm {n : ℕ} {f : Euc n → ℝ} (hf : ContDiff ℝ ⊤ f) (g : Euc n)
    (i j : Fin n) : hessAt f g j i = hessAt f g i j :=
  ((hf.contDiffAt (x := g)).isSymmSndFDerivAt (by simp)).eq _ _

private lemma secondPartial_linear {n : ℕ} (c₁ c₂ : ℝ) {f₁ f₂ : Euc n → ℝ}
    (hf₁ : ContDiff ℝ ⊤ f₁) (hf₂ : ContDiff ℝ ⊤ f₂) (g : Euc n) (i j : Fin n) :
    hessAt (fun y ↦ c₁ * f₁ y + c₂ * f₂ y) g i j =
      c₁ * hessAt f₁ g i j + c₂ * hessAt f₂ g i j :=
  congr_arg (fun (ψ : Euc n →L[ℝ] Euc n →L[ℝ] ℝ) ↦ ψ (eVec i) (eVec j))
    (((((hf₁.fderiv_right (m := 1) le_top).differentiable_one g).hasFDerivAt.const_smul c₁).add
      (((hf₂.fderiv_right (m := 1) le_top).differentiable_one
        g).hasFDerivAt.const_smul c₂)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦
      ((((hf₁.of_le le_top).differentiable_one y).hasFDerivAt.const_mul c₁).add
        (((hf₂.of_le le_top).differentiable_one y).hasFDerivAt.const_mul c₂)).fderiv)).fderiv

private lemma secondPartial_finset_sum {n : ℕ} (s : Finset ℕ) (c : ℕ → ℝ) (F : ℕ → Euc n → ℝ)
    (hF : ∀ k, ContDiff ℝ ⊤ (F k)) (g : Euc n) (i j : Fin n) :
    hessAt (fun y ↦ ∑ k ∈ s, c k * F k y) g i j = ∑ k ∈ s, c k * hessAt (F k) g i j := by
  induction s using Finset.induction_on with
  | empty => simp [hessAt]
  | @insert k s hks ih =>
    rw [show (fun y ↦ ∑ m ∈ insert k s, c m * F m y) =
        fun y ↦ 1 * (c k * F k y) + 1 * (∑ m ∈ s, c m * F m y) from
      funext fun y ↦ by rw [one_mul, one_mul, Finset.sum_insert hks],
      secondPartial_linear 1 1 (contDiff_const.mul (hF k))
        (ContDiff.sum fun m _ ↦ contDiff_const.mul (hF m)), one_mul, one_mul,
      show (fun y ↦ c k * F k y) = fun y ↦ c k * F k y + 0 * F k y from funext fun y ↦ by ring,
      secondPartial_linear (c k) 0 (hF k) (hF k), zero_mul, add_zero, ih, Finset.sum_insert hks]

/-- Self-adjointness of a real Hermitian matrix with respect to `dotProduct`. -/
lemma dot_herm_mulVec {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian)
    (u v : Fin d → ℝ) :
    u ⬝ᵥ (M *ᵥ v) = (M *ᵥ u) ⬝ᵥ v := by
  simpa [dotProduct_comm] using hM.star_dotProduct_mulVec_comm u v

/-- Rearrange a block trace-quadratic sum into a sum over the matrix coordinate index `c`. -/
lemma sum_quad_eq_sum_c {n d : ℕ} (K : Fin n → Fin n → ℝ) (z : Fin n → Fin d → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, K i j * (z i ⬝ᵥ z j)) =
      ∑ c : Fin d, ∑ i : Fin n, ∑ j : Fin n, z i c * z j c * K i j :=
  (Finset.sum_congr rfl fun i _ ↦ by
    simp_rw [dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring).trans
    Finset.sum_comm

/-- Diagonal quadratic sum identity for `(if i = j then c else 0) * (z i ⬝ᵥ z j)`. -/
lemma sum_ite_dot {n d : ℕ} (c : ℝ) (z : Fin n → Fin d → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, (if i = j then c else 0) * (z i ⬝ᵥ z j)) =
      c * ∑ i : Fin n, z i ⬝ᵥ z i := by
  simp [ite_mul, Finset.mul_sum]

private lemma abs_trace_le_mul_opNorm {d : ℕ} (M : Mat d) : |M.trace| ≤ (d : ℝ) * ‖M‖ :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun a _ ↦ by
    simpa [Real.norm_eq_abs] using Matrix.norm_apply_le_l2_opNorm M a a).trans_eq
    (by simp [Finset.sum_const, nsmul_eq_mul]))

/-- Nonnegativity of `(M * M).trace` for a real Hermitian matrix `M`. -/
lemma trace_sq_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) :
    0 ≤ (M * M).trace := by
  rw [← sq, hM.trace_pow_eq_sum_eigenvalues_pow 2]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Frobenius-norm bound `(M * M).trace ≤ d * ‖M‖ ^ 2` for a real Hermitian matrix `M`. -/
lemma trace_sq_le_mul_opNorm_sq {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) :
    (M * M).trace ≤ (d : ℝ) * ‖M‖ ^ 2 := by
  rw [← sq, hM.trace_pow_eq_sum_eigenvalues_pow 2]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  calc ∑ a : Fin d, hM.eigenvalues a ^ 2
      ≤ ∑ _a : Fin d, ‖M‖ ^ 2 := Finset.sum_le_sum fun a _ ↦ by
          rw [← sq_abs (hM.eigenvalues a)]
          exact pow_le_pow_left₀ (abs_nonneg _) (abs_eigenvalue_le_l2_opNorm hM a) 2
    _ = (d : ℝ) * ‖M‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Cauchy--Schwarz bound `(P * W).trace ^ 2 ≤ (P * P).trace * (W * W).trace` for real Hermitian
matrices. -/
lemma trace_mul_sq_le {d : ℕ} {P W : Matrix (Fin d) (Fin d) ℝ} (hP : P.IsHermitian)
    (hW : W.IsHermitian) :
    (P * W).trace ^ 2 ≤ (P * P).trace * (W * W).trace := by
  have hPs a b : P b a = P a b := by
    simpa [Matrix.conjTranspose_apply] using congr_fun₂ hP.eq a b
  have hWs a b : W b a = W a b := by
    simpa [Matrix.conjTranspose_apply] using congr_fun₂ hW.eq a b
  have hPW : (P * W).trace = ∑ p : Fin d × Fin d, P p.1 p.2 * W p.2 p.1 := by
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  have hPP : (P * P).trace = ∑ p : Fin d × Fin d, P p.1 p.2 ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hPs a b, sq]
  have hWW : (W * W).trace = ∑ p : Fin d × Fin d, W p.2 p.1 ^ 2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hWs b a, sq]
  rw [hPW, hPP, hWW]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun p : Fin d × Fin d ↦ P p.1 p.2) (fun p : Fin d × Fin d ↦ W p.2 p.1)

/-- Triangle bound `((A + B) * (A + B)).trace ≤ 2 * (A * A).trace + 2 * (B * B).trace` for real
Hermitian matrices. -/
lemma trace_add_sq_le_two {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian)
    (hB : B.IsHermitian) :
    ((A + B) * (A + B)).trace ≤ 2 * (A * A).trace + 2 * (B * B).trace := by
  have hsub := trace_sq_nonneg (hA.sub hB)
  have hid : ((A + B) * (A + B)).trace + ((A - B) * (A - B)).trace =
      2 * (A * A).trace + 2 * (B * B).trace := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_add,
      Matrix.trace_sub, Matrix.trace_mul_comm B A]; ring
  linarith

/-- Bilinear operator-norm bound `2 * |u ⬝ᵥ (M *ᵥ v)| ≤ ‖M‖ * (u ⬝ᵥ u + v ⬝ᵥ v)`. -/
lemma abs_dotProduct_mulVec_le {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) :
    2 * |u ⬝ᵥ (M *ᵥ v)| ≤ ‖M‖ * (u ⬝ᵥ u + v ⬝ᵥ v) := by
  have hcs : (u ⬝ᵥ (M *ᵥ v)) ^ 2 ≤ (u ⬝ᵥ u) * ((M *ᵥ v) ⬝ᵥ (M *ᵥ v)) := by
    rw [dotProduct, dotProduct, dotProduct]
    simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u (M *ᵥ v)
  have hMv : (M *ᵥ v) ⬝ᵥ (M *ᵥ v) ≤ ‖M‖ ^ 2 * (v ⬝ᵥ v) := by
    let y : Euc d := WithLp.toLp 2 v
    have hy : ‖y‖ ^ 2 = v ⬝ᵥ v := by
      rw [EuclideanSpace.real_norm_sq_eq]; simp [y, dotProduct, sq]
    have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) M y‖ ≤ ‖M‖ * ‖y‖ := by
      simpa [Matrix.l2_opNorm_toEuclideanCLM] using
        (Matrix.toEuclideanCLM (𝕜 := ℝ) M).le_opNorm y
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hop 2
    rw [Matrix.toEuclideanCLM_toLp M v, EuclideanSpace.real_norm_sq_eq, mul_pow, hy] at hsq
    simpa [dotProduct, sq] using hsq
  have hunn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hvnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hsq : (2 * |u ⬝ᵥ (M *ᵥ v)|) ^ 2 ≤ (‖M‖ * (u ⬝ᵥ u + v ⬝ᵥ v)) ^ 2 := by
    rw [mul_pow, sq_abs, mul_pow]
    have h1 : 4 * (u ⬝ᵥ (M *ᵥ v)) ^ 2 ≤ 4 * (u ⬝ᵥ u) * (‖M‖ ^ 2 * (v ⬝ᵥ v)) := by
      nlinarith [mul_le_mul_of_nonneg_left hMv hunn]
    nlinarith [sq_nonneg (u ⬝ᵥ u - v ⬝ᵥ v), sq_nonneg ‖M‖]
  exact (abs_le_of_sq_le_sq' hsq (by positivity)).2

/-- AM--GM dot-product bound `2 * |u ⬝ᵥ v| ≤ u ⬝ᵥ u + v ⬝ᵥ v`. -/
lemma two_abs_dotProduct_le {d : ℕ} (u v : Fin d → ℝ) :
    2 * |u ⬝ᵥ v| ≤ u ⬝ᵥ u + v ⬝ᵥ v := by
  have hcs : (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
    rw [dotProduct, dotProduct, dotProduct]
    simpa only [sq] using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hunn : 0 ≤ u ⬝ᵥ u := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hvnn : 0 ≤ v ⬝ᵥ v := Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hsq : (2 * |u ⬝ᵥ v|) ^ 2 ≤ (u ⬝ᵥ u + v ⬝ᵥ v) ^ 2 := by
    rw [mul_pow, sq_abs]; nlinarith [sq_nonneg (u ⬝ᵥ u - v ⬝ᵥ v)]
  exact (abs_le_of_sq_le_sq' hsq (by linarith)).2

/-- Block quadratic-form bound from uniform entrywise block operator-norm bounds `‖B i j‖ ≤ M_B`. -/
lemma block_quad_opNorm_le {n d : ℕ} (B : Fin n → Fin n → Matrix (Fin d) (Fin d) ℝ) {M_B : ℝ}
    (hB : ∀ i j, ‖B i j‖ ≤ M_B) (z : Fin n → Fin d → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, z i ⬝ᵥ (B i j *ᵥ z j) ≤
      ((n : ℝ) * M_B) * ∑ i : Fin n, z i ⬝ᵥ z i := by
  have hij (i j : Fin n) : 2 * (z i ⬝ᵥ (B i j *ᵥ z j)) ≤ M_B * (z i ⬝ᵥ z i + z j ⬝ᵥ z j) :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two).trans ((abs_dotProduct_mulVec_le
      (B i j) (z i) (z j)).trans (mul_le_mul_of_nonneg_right (hB i j) (add_nonneg
        (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))))
  have hsum : 2 * ∑ i : Fin n, ∑ j : Fin n, z i ⬝ᵥ (B i j *ᵥ z j) ≤
      ∑ i : Fin n, ∑ j : Fin n, M_B * (z i ⬝ᵥ z i + z j ⬝ᵥ z j) := by
    rw [Finset.mul_sum]; simp_rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hij i j
  have hrhs : (∑ i : Fin n, ∑ j : Fin n, M_B * (z i ⬝ᵥ z i + z j ⬝ᵥ z j)) =
      2 * (((n : ℝ) * M_B) * ∑ i : Fin n, z i ⬝ᵥ z i) := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_comm (f := fun _ j ↦ z j ⬝ᵥ z j)]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum]
    ring
  linarith

/-- Partial-trace quadratic bound for `∑ i j, z i ⬝ᵥ ((M j * M i) *ᵥ z j)`. -/
lemma block_sq_le_trace {n d : ℕ} {M : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i, (M i).IsHermitian) (z : Fin n → Fin d → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, z i ⬝ᵥ ((M j * M i) *ᵥ z j)) ≤
      ∑ i : Fin n, ∑ j : Fin n, (M i * M j).trace * (z i ⬝ᵥ z j) := by
  let B := fun i j ↦ M i * M j
  have hB_psd := matrixOfBlocks_posSemidef_of_forall_dotProduct_nonneg (isHermitian_matrixOfBlocks
    (B := B) fun i j ↦ by simp only [B, Matrix.conjTranspose_mul, (hM i).eq, (hM j).eq]) fun u ↦ by
    rw [show (∑ i, ∑ j, u i ⬝ᵥ ((M i * M j) *ᵥ u j)) = (∑ i, M i *ᵥ u i) ⬝ᵥ (∑ j, M j *ᵥ u j) by
      rw [sum_dotProduct]; simp_rw [dotProduct_sum]; exact Finset.sum_congr rfl fun i _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by rw [← Matrix.mulVec_mulVec, dot_herm_mulVec (hM i)]]
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hlin :=
    (lin_block_partialTrace_posSemidef hB_psd).dotProduct_mulVec_nonneg (Function.uncurry z)
  rw [star_trivial, dotProduct_matrixOfBlocks_mulVec] at hlin
  have hlin_eq : (∑ i, ∑ j, z i ⬝ᵥ (((B j i).trace • 1 - B j i) *ᵥ z j)) =
      (∑ i, ∑ j, (M i * M j).trace * (z i ⬝ᵥ z j)) - ∑ i, ∑ j, z i ⬝ᵥ ((M j * M i) *ᵥ z j) := by
    simp_rw [B, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul, Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.trace_mul_comm (M j) (M i)]
  linarith

/-- Rewrite `∑ i j, (M i * M j).trace * (z i ⬝ᵥ z j)` as a sum of coordinate traces. -/
lemma sum_trace_prod_eq_sum_c {n d : ℕ} (M : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (z : Fin n → Fin d → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, (M i * M j).trace * (z i ⬝ᵥ z j)) =
      ∑ c : Fin d, ((∑ i : Fin n, z i c • M i) * (∑ i : Fin n, z i c • M i)).trace := by
  rw [sum_quad_eq_sum_c]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Matrix.sum_mul, Matrix.trace_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_sum, Matrix.trace_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]

/-- Bound on `(∑ i, M i *ᵥ z i) ⬝ᵥ (∑ i, M i *ᵥ z i)` via coordinatewise matrix traces. -/
lemma sum_M_mulVec_dot_self_le {n d : ℕ} {M : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i, (M i).IsHermitian) (z : Fin n → Fin d → ℝ) :
    (∑ i : Fin n, M i *ᵥ z i) ⬝ᵥ (∑ i : Fin n, M i *ᵥ z i) ≤
      (d : ℝ) * ∑ c : Fin d,
        ((∑ i : Fin n, z i c • M i) * (∑ i : Fin n, z i c • M i)).trace := by
  let v := ∑ i : Fin n, M i *ᵥ z i
  let W : Fin d → Mat d := fun c ↦ ∑ i : Fin n, z i c • M i
  have hWh c : (W c).IsHermitian := by
    simp only [W, Matrix.IsHermitian, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      star_trivial, (hM _).eq]
  have hv_eq a : v a = ∑ c : Fin d, W c a c := by
    simp only [v, W, Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.sum_apply,
      Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  calc v ⬝ᵥ v = ∑ a : Fin d, (∑ c : Fin d, W c a c) ^ 2 := by
        simp only [dotProduct]; exact Finset.sum_congr rfl fun a _ ↦ by rw [hv_eq a, sq]
    _ ≤ ∑ a : Fin d, (d : ℝ) * ∑ c : Fin d, W c a c ^ 2 := Finset.sum_le_sum fun a _ ↦ by
        simpa using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d))
          (fun _ ↦ (1 : ℝ)) (fun c ↦ W c a c)
    _ = (d : ℝ) * ∑ c : Fin d, ∑ a : Fin d, W c a c ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (d : ℝ) * ∑ c : Fin d, ∑ a : Fin d, ∑ b : Fin d, W c a b ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun a _ ↦
          Finset.single_le_sum (f := fun b ↦ W c a b ^ 2) (fun _ _ ↦ sq_nonneg _)
            (Finset.mem_univ c))
          (Nat.cast_nonneg d)
    _ = (d : ℝ) * ∑ c : Fin d, (W c * W c).trace := by
        congr 1; refine Finset.sum_congr rfl fun c _ ↦ ?_
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by
          have hs : W c b a = W c a b := by
            simpa [Matrix.conjTranspose_apply] using congr_fun₂ (hWh c).eq a b
          rw [hs, sq]

/-- Spectral bound `((R^{1/2} * W * R^{1/2}) ^ 2).trace ≤ M_R ^ 2 * (W * W).trace` for `R ≥ 0`.
-/
lemma trace_sqrt_mul_sq_le {d : ℕ} {R W : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosSemidef)
    (hW : W.IsHermitian) {M_R : ℝ} (hMR : ‖R‖ ≤ M_R) :
    ((CFC.sqrt R * W * CFC.sqrt R) * (CFC.sqrt R * W * CFC.sqrt R)).trace ≤
      M_R ^ 2 * (W * W).trace := by
  rw [hR.trace_sqrt_mul_mul_sqrt_mul_self W]
  let hRh := hR.isHermitian; let U : Mat d := hRh.eigenvectorUnitary
  let r := hRh.eigenvalues; let M := Uᴴ * W * U
  have hU₁ : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hRh.eigenvectorUnitary.prop
  have hU₂ : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hRh.eigenvectorUnitary.prop
  have hdiag (s : Fin d → ℝ) :
      ((U * Matrix.diagonal s * Uᴴ) * W * (U * Matrix.diagonal s * Uᴴ) * W).trace =
        ∑ a : Fin d, ∑ b : Fin d, s a * s b * M a b ^ 2 := by
    have hMs a b : M b a = M a b := by
      have hMh : Mᴴ = M := by
        simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hW.eq,
          Matrix.mul_assoc]
      simpa [Matrix.conjTranspose_apply] using congr_fun₂ hMh a b
    have hWM : Uᴴ * W = M * Uᴴ := by simp only [M, Matrix.mul_assoc, hU₁, Matrix.mul_one]
    have hprod : (U * Matrix.diagonal s * Uᴴ) * W * (U * Matrix.diagonal s * Uᴴ) * W =
        U * ((Matrix.diagonal s * M) * (Matrix.diagonal s * M)) * Uᴴ := by
      calc (U * Matrix.diagonal s * Uᴴ) * W * (U * Matrix.diagonal s * Uᴴ) * W
          = U * Matrix.diagonal s * M * Matrix.diagonal s * (Uᴴ * W) := by
              simp only [M, Matrix.mul_assoc]
        _ = _ := by rw [hWM]; simp only [Matrix.mul_assoc]
    rw [hprod, Matrix.mul_assoc U, Matrix.trace_mul_comm U,
      Matrix.mul_assoc ((Matrix.diagonal s * M) * _), hU₂, Matrix.mul_one]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      show ∀ i j, (Matrix.diagonal s * M) i j = s i * M i j from fun _ _ ↦ by
        simp [Matrix.mul_apply, Matrix.diagonal_apply]]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hMs a b]; ring
  have htr_W : (W * W).trace = ∑ a : Fin d, ∑ b : Fin d, M a b ^ 2 := by
    simpa only [Matrix.diagonal_one, Matrix.mul_one, hU₁, Matrix.one_mul, one_mul] using
      hdiag (fun _ ↦ 1)
  have hr_bd a : r a ≤ M_R := (le_abs_self _).trans ((abs_eigenvalue_le_l2_opNorm hRh a).trans hMR)
  rw [Matrix.trace_mul_comm (W * R * W) R, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    show R = U * Matrix.diagonal r * Uᴴ from by
      simpa [U, r, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
        hRh.spectral_theorem,
    hdiag r, htr_W, Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ ↦ ?_; rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [sq]
  exact mul_le_mul (hr_bd a) (hr_bd b) (hR.eigenvalues_nonneg b)
    ((hR.eigenvalues_nonneg a).trans (hr_bd a))

/-- Upper bound on the rescaled quadratic trace form `∑ i j, (D i * D j).trace * (z i ⬝ᵥ z j)`. -/
lemma sum_QD_le {n d : ℕ} {r s : ℝ} (hr : 0 < r) {A : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_herm : ∀ i, (A i).IsHermitian) (hA_norm : ∀ i, ‖A i‖ ≤ 1) (z : Fin n → Fin d → ℝ) :
    let D := fun k ↦ (s / r) • A k
    ∑ i : Fin n, ∑ j : Fin n, (D i * D j).trace * (z i ⬝ᵥ z j) ≤
      (d : ℝ) * ((n : ℝ) * s ^ 2 / r ^ 2) * ∑ i : Fin n, z i ⬝ᵥ z i := by
  intro D; rw [sum_trace_prod_eq_sum_c]
  have hD_norm i : ‖D i‖ ≤ |s| / r := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hr]
    exact mul_le_of_le_one_right (by positivity) (hA_norm i)
  have hc_le (c : Fin d) : ((∑ i : Fin n, z i c • D i) * (∑ i : Fin n, z i c • D i)).trace ≤
      (d : ℝ) * ((n : ℝ) * s ^ 2 / r ^ 2) * ∑ i : Fin n, z i c ^ 2 := by
    let W := ∑ i : Fin n, z i c • D i
    have hWh : W.IsHermitian := by
      simp only [W, D, Matrix.IsHermitian, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
        star_trivial, (hA_herm _).eq]
    have hWn : ‖W‖ ≤ (|s| / r) * ∑ i : Fin n, |z i c| := by
      calc ‖W‖ ≤ ∑ i : Fin n, ‖z i c • D i‖ := norm_sum_le _ _
        _ ≤ ∑ i : Fin n, |z i c| * (|s| / r) := Finset.sum_le_sum fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (hD_norm i) (abs_nonneg _)
        _ = (|s| / r) * ∑ i : Fin n, |z i c| := by rw [← Finset.sum_mul, mul_comm]
    have hcs : (∑ i : Fin n, |z i c|) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, z i c ^ 2 := by
      simpa [sq_abs] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
        (fun _ ↦ (1 : ℝ)) (fun i ↦ |z i c|)
    have hWsq : ‖W‖ ^ 2 ≤ ((n : ℝ) * s ^ 2 / r ^ 2) * ∑ i : Fin n, z i c ^ 2 := by
      calc ‖W‖ ^ 2 ≤ ((|s| / r) * ∑ i : Fin n, |z i c|) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hWn 2
        _ = (|s| / r) ^ 2 * (∑ i : Fin n, |z i c|) ^ 2 := mul_pow _ _ 2
        _ ≤ (|s| / r) ^ 2 * ((n : ℝ) * ∑ i : Fin n, z i c ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = ((n : ℝ) * s ^ 2 / r ^ 2) * ∑ i : Fin n, z i c ^ 2 := by rw [div_pow, sq_abs]; ring
    calc (W * W).trace ≤ (d : ℝ) * ‖W‖ ^ 2 := trace_sq_le_mul_opNorm_sq hWh
      _ ≤ (d : ℝ) * (((n : ℝ) * s ^ 2 / r ^ 2) * ∑ i : Fin n, z i c ^ 2) :=
          mul_le_mul_of_nonneg_left hWsq (Nat.cast_nonneg d)
      _ = (d : ℝ) * ((n : ℝ) * s ^ 2 / r ^ 2) * ∑ i : Fin n, z i c ^ 2 := by ring
  calc ∑ c : Fin d, ((∑ i, z i c • D i) * (∑ i, z i c • D i)).trace
      ≤ ∑ c : Fin d, (d : ℝ) * ((n : ℝ) * s ^ 2 / r ^ 2) * ∑ i, z i c ^ 2 :=
        Finset.sum_le_sum fun c _ ↦ hc_le c
    _ = (d : ℝ) * ((n : ℝ) * s ^ 2 / r ^ 2) * ∑ i, z i ⬝ᵥ z i := by
        rw [← Finset.mul_sum, Finset.sum_comm]; congr 1
        exact Finset.sum_congr rfl fun i _ ↦ by simp [dotProduct, sq]

/-- Lower bound on the Hessian quadratic form of the Taylor barrier potential. -/
lemma quad_hess_taylor_ge {N : ℕ} {b α r : ℝ} (hα : 0 ≤ α) {n d : ℕ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian) (s : ℝ)
    (g : EuclideanSpace ℝ (Fin n)) (z : Fin n → Fin d → ℝ) :
    2 * b * (∑ i : Fin n, ∑ j : Fin n,
      (((s / r) • A i) * ((s / r) • A j)).trace * (z i ⬝ᵥ z j)) ≤
      ∑ i : Fin n, ∑ j : Fin n,
        fderiv ℝ (fderiv ℝ (fun y ↦ taylorBarrierPotential N b α (s • rescaledMatrix r A y)))
          g (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * (z i ⬝ᵥ z j) := by
  rw [sum_quad_eq_sum_c, sum_quad_eq_sum_c, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ ↦ by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      secondPartial_taylorBarrierPotential_ge (N := N) (b := b) hα r hA_herm s g (fun i ↦ z i c)

/-- Lower bound on the Hessian quadratic form of `analyticConvexRamp a β ∘ q` via monotonicity
and convexity of the ramp. -/
lemma quad_hess_ramp_ge {N : ℕ} {a β b α r : ℝ} (hβ : 0 < β) {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (s : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (z : Fin n → Fin d → ℝ) :
    analyticRamp a β (taylorBarrierPotential N b α (s • rescaledMatrix r A g)) *
        (∑ i : Fin n, ∑ j : Fin n,
          fderiv ℝ (fderiv ℝ
            (fun y ↦ taylorBarrierPotential N b α (s • rescaledMatrix r A y)))
            g (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * (z i ⬝ᵥ z j)) ≤
      ∑ i : Fin n, ∑ j : Fin n,
        fderiv ℝ (fderiv ℝ
          (fun y ↦ analyticConvexRamp a β
            (taylorBarrierPotential N b α (s • rescaledMatrix r A y))))
          g (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) * (z i ⬝ᵥ z j) := by
  rw [sum_quad_eq_sum_c, sum_quad_eq_sum_c, Finset.mul_sum]
  exact Finset.sum_le_sum fun c _ ↦ by
    simpa [mul_comm, mul_left_comm, mul_assoc] using secondPartial_comp_analyticConvexRamp_ge
      (contDiff_taylor_comp N b α r A s) hβ g (fun i ↦ z i c)

/-! ### Section 2: Square-Root Resolvent Perturbation and Taylor Derivative Bounds -/

/-- Operator-norm bound `‖CFC.sqrt R‖ ≤ M_R` from `1 ≤ M_R` and `‖R‖ ≤ M_R` for `R ≻ 0`. -/
lemma norm_sqrt_posDef_le {d : ℕ} {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosDef) {M_R : ℝ}
    (hMR1 : 1 ≤ M_R) (hR_bd : ‖R‖ ≤ M_R) : ‖CFC.sqrt R‖ ≤ M_R := by
  let Rs := CFC.sqrt R
  have hRs_h : Rs.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
  have hsq : Rs * Rs = R :=
    CFC.sqrt_mul_sqrt_self R (Matrix.nonneg_iff_posSemidef.mpr hR.posSemidef)
  have hn_sq : ‖Rs‖ * ‖Rs‖ = ‖R‖ := by
    have h1 := (CStarRing.norm_star_mul_self (x := Rs)).symm
    rw [Matrix.star_eq_conjTranspose, hRs_h.eq, hsq] at h1
    exact h1
  exact (abs_le_of_sq_le_sq' (by
    rw [sq, hn_sq]; exact hR_bd.trans (le_self_pow₀ hMR1 (by decide))) (by positivity)).2

private lemma one_sub_smul_inv_eq_conj {d : ℕ} {Y : Mat d} (hY : Y.IsHermitian) {qstar : ℝ}
    (hq1 : qstar < 1) (hYq : ‖Y‖ ≤ qstar) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t • Y)⁻¹ = (hY.eigenvectorUnitary : Mat d) *
      Matrix.diagonal (fun a ↦ (1 - t * hY.eigenvalues a)⁻¹) *
        (hY.eigenvectorUnitary : Mat d)ᴴ := by
  let U : Mat d := hY.eigenvectorUnitary; let x := hY.eigenvalues
  have hU₁ : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hY.eigenvectorUnitary.prop
  have hU₂ : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hY.eigenvectorUnitary.prop
  have h1mt a : 0 < 1 - t * x a := by
    have := abs_le.mp ((abs_eigenvalue_le_l2_opNorm hY a).trans hYq); nlinarith
  refine Matrix.inv_eq_right_inv ?_
  rw [show 1 - t • Y = U * Matrix.diagonal (fun a ↦ 1 - t * x a) * Uᴴ from by
    simpa [U, x, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hY.one_sub_smul_eq_conjStarAlgAut_diagonal t]
  calc (U * Matrix.diagonal (fun a ↦ 1 - t * x a) * Uᴴ) *
        (U * Matrix.diagonal (fun a ↦ (1 - t * x a)⁻¹) * Uᴴ)
      = U * (Matrix.diagonal (fun a ↦ 1 - t * x a) *
          Matrix.diagonal (fun a ↦ (1 - t * x a)⁻¹)) * Uᴴ := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU₂, Matrix.one_mul]
    _ = 1 := by
        rw [Matrix.diagonal_mul_diagonal]
        have hd1 : Matrix.diagonal (fun a ↦ (1 - t * x a) * (1 - t * x a)⁻¹) = (1 : Mat d) := by
          convert Matrix.diagonal_one using 2; ext a; exact mul_inv_cancel₀ (h1mt a).ne'
        rw [hd1, Matrix.mul_one, hU₁]

/-- Resolvent operator-norm bound `‖(1 - Y)⁻¹‖ ≤ (1 - qstar)⁻¹` when `‖Y‖ ≤ qstar < 1`. -/
lemma norm_inv_one_sub_le {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℝ} (hY : Y.IsHermitian)
    {qstar : ℝ} (hq1 : qstar < 1) (hYq : ‖Y‖ ≤ qstar) :
    ‖(1 - Y)⁻¹‖ ≤ (1 - qstar)⁻¹ := by
  have hinv := one_sub_smul_inv_eq_conj hY hq1 hYq zero_le_one le_rfl; rw [one_smul] at hinv
  have hUmem : (hY.eigenvectorUnitary : Mat d) ∈ unitary (Mat d) := hY.eigenvectorUnitary.2
  rw [hinv, ← Matrix.star_eq_conjTranspose,
    CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hUmem),
    CStarRing.norm_mem_unitary_mul _ hUmem, Matrix.l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg (inv_nonneg.mpr (sub_nonneg.mpr hq1.le))]
  intro a; have hx := abs_le.mp ((abs_eigenvalue_le_l2_opNorm hY a).trans hYq)
  rw [one_mul, Real.norm_of_nonneg (inv_nonneg.mpr (by linarith))]
  exact inv_anti₀ (sub_pos.mpr hq1) (by linarith)

/-- Spectral perturbation bound for `CFC.sqrt (1 - c • Y)⁻¹ - CFC.sqrt (1 - Y)⁻¹`. -/
lemma norm_sqrt_inv_sub_le {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℝ} (hY : Y.IsHermitian)
    {qstar : ℝ} (hq0 : 0 < qstar) (hq1 : qstar < 1) (hYq : ‖Y‖ ≤ qstar) {c : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ‖CFC.sqrt (1 - c • Y)⁻¹ - CFC.sqrt (1 - Y)⁻¹‖ ≤ (1 - c) * qstar * (1 - qstar)⁻¹ ^ 2 := by
  let U : Mat d := hY.eigenvectorUnitary; let x := hY.eigenvalues
  have hUmem : U ∈ unitary (Mat d) := hY.eigenvectorUnitary.2
  have hU₂ : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hY.eigenvectorUnitary.prop
  have hx a : |x a| ≤ qstar := (abs_eigenvalue_le_l2_opNorm hY a).trans hYq
  have hsqrt_inv t (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
      CFC.sqrt (1 - t • Y)⁻¹ = U * Matrix.diagonal (fun a ↦ √((1 - t * x a)⁻¹)) * Uᴴ := by
    have h1mt a : 0 < 1 - t * x a := by have := abs_le.mp (hx a); nlinarith
    refine CFC.sqrt_unique ?_ (Matrix.nonneg_iff_posSemidef.mpr
      ((Matrix.posSemidef_diagonal_iff.mpr fun a ↦ Real.sqrt_nonneg _).mul_mul_conjTranspose_same
        U))
    calc (U * Matrix.diagonal (fun a ↦ √((1 - t * x a)⁻¹)) * Uᴴ) * _
        = U * (Matrix.diagonal (fun a ↦ √((1 - t * x a)⁻¹)) *
            Matrix.diagonal (fun a ↦ √((1 - t * x a)⁻¹))) * Uᴴ := by
          simp only [Matrix.mul_assoc]
          rw [← Matrix.mul_assoc Uᴴ U, hU₂, Matrix.one_mul]
      _ = (1 - t • Y)⁻¹ := by
          rw [Matrix.diagonal_mul_diagonal, one_sub_smul_inv_eq_conj hY hq1 hYq ht0 ht1]
          rw [show (fun a ↦ √((1 - t * x a)⁻¹) * √((1 - t * x a)⁻¹)) =
              fun a ↦ (1 - t * x a)⁻¹ from
            funext fun a ↦ Real.mul_self_sqrt (inv_pos.mpr (h1mt a)).le]
  have hdiff : CFC.sqrt (1 - c • Y)⁻¹ - CFC.sqrt (1 - Y)⁻¹ =
      U * Matrix.diagonal (fun a ↦ √((1 - c * x a)⁻¹) - √((1 - 1 * x a)⁻¹)) * Uᴴ := by
    rw [hsqrt_inv c hc0 hc1, show (1 - Y)⁻¹ = (1 - (1 : ℝ) • Y)⁻¹ by simp,
      hsqrt_inv 1 zero_le_one le_rfl, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
  rw [hdiff, ← Matrix.star_eq_conjTranspose,
    CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hUmem),
    CStarRing.norm_mem_unitary_mul _ hUmem, Matrix.l2_opNorm_diagonal,
    pi_norm_le_iff_of_nonneg (by positivity)]
  intro a; have ha := abs_le.mp (hx a)
  let u := (1 - c * x a)⁻¹; let v := (1 - 1 * x a)⁻¹
  have h1c_pos : 0 < 1 - c * x a := by nlinarith
  have h11_pos : 0 < 1 - 1 * x a := by nlinarith
  have hu_ge : (1 / 2 : ℝ) ≤ u := by rw [one_div]; exact inv_anti₀ h1c_pos (by nlinarith)
  have hv_ge : (1 / 2 : ℝ) ≤ v := by rw [one_div]; exact inv_anti₀ h11_pos (by nlinarith)
  have hsq_ge1 : 1 ≤ √u + √v := (abs_le_of_sq_le_sq' (by
    have hu' : 1 / 2 ≤ √u ^ 2 := by rwa [Real.sq_sqrt (inv_pos.mpr h1c_pos).le]
    have hv' : 1 / 2 ≤ √v ^ 2 := by rwa [Real.sq_sqrt (inv_pos.mpr h11_pos).le]
    nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg v]) (by positivity)).2
  have hdiff_sqrt : |√u - √v| ≤ |u - v| := by
    have hid : (√u - √v) * (√u + √v) = u - v := by
      nlinarith [Real.mul_self_sqrt (inv_pos.mpr h1c_pos).le,
        Real.mul_self_sqrt (inv_pos.mpr h11_pos).le]
    rw [← hid, abs_mul, abs_of_pos (by linarith : 0 < √u + √v)]
    exact le_mul_of_one_le_right (abs_nonneg _) hsq_ge1
  have huv_eq : u - v = (c - 1) * x a * u * v := by
    have h11' : 1 - x a ≠ 0 := by linarith
    dsimp only [u, v]; rw [one_mul]; field_simp [h1c_pos.ne', h11']; ring
  rw [Real.norm_eq_abs]; refine hdiff_sqrt.trans ?_
  rw [huv_eq, abs_mul, abs_mul, abs_mul, abs_of_nonneg (inv_pos.mpr h1c_pos).le,
    abs_of_nonneg (inv_pos.mpr h11_pos).le,
    show |c - 1| = 1 - c by rw [abs_of_nonpos (by linarith)]; ring]
  exact (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (hx a) (by linarith))
    (inv_anti₀ (sub_pos.mpr hq1) (by nlinarith)) (inv_pos.mpr h1c_pos).le (by positivity))
    (inv_anti₀ (sub_pos.mpr hq1) (by nlinarith)) (inv_pos.mpr h11_pos).le
    (by positivity)).trans_eq (by rw [sq, mul_assoc])

/-- Coordinate directional derivative bound for `taylorBarrierPotential N b α (s • X(g))`. -/
lemma abs_fderiv_taylor_le {N : ℕ} {b α r s : ℝ} (hb : 0 ≤ b) (hα : 0 ≤ α)
    (hr : 0 < r) (hs : |s| ≤ 1) {n d : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_norm : ∀ i, ‖A i‖ ≤ 1) {M : ℝ} (g : EuclideanSpace ℝ (Fin n))
    (hYM : ‖s • rescaledMatrix r A g‖ ≤ M) (k : Fin n) :
    |fderiv ℝ (fun y ↦ taylorBarrierPotential N b α (s • rescaledMatrix r A y)) g
        (EuclideanSpace.single k 1)| ≤
      (d : ℝ) * (2 * b * M + α * ∑ j ∈ Finset.Icc 2 N, 2 * M ^ (2 * j - 1)) * (1 / r) := by
  let P := taylorGradMatrix N b α (s • rescaledMatrix r A g)
  have hDk : ‖(s / r) • A k‖ ≤ 1 / r := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hr]
    exact (mul_le_of_le_one_right (by positivity) (hA_norm k)).trans
      (div_le_div_of_nonneg_right hs hr.le)
  rw [fderiv_taylorBarrierPotential_eq]
  exact (abs_trace_le_mul_opNorm _).trans ((mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul (norm_taylorGradMatrix_le hb hα hYM) hDk (norm_nonneg _)
      ((norm_nonneg P).trans (norm_taylorGradMatrix_le hb hα hYM))))
    (Nat.cast_nonneg d)).trans_eq (by ring))

/-- Explicit trace formula for the second coordinate partial derivatives of
`taylorBarrierPotential N b α (s • X(g))`. -/
lemma hessAt_taylor_eq (N : ℕ) (b α r : ℝ) {n d : ℕ} (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (s : ℝ) (g : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    let Y := s • rescaledMatrix r A g
    let D := fun k ↦ (s / r) • A k
    fderiv ℝ (fderiv ℝ (fun y ↦ taylorBarrierPotential N b α (s • rescaledMatrix r A y))) g
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      2 * b * (D i * D j).trace +
        α * ∑ k ∈ Finset.Icc 2 N, 2 * ∑ p ∈ Finset.range (2 * k - 1),
          (Y ^ p * D j * Y ^ (2 * k - 2 - p) * D i).trace := by
  intro Y D; let L := rescaledCLM r A s
  change hessAt (qFn N b α r A s) g i j = _
  rw [show qFn N b α r A s = fun y ↦ b * (L y ^ 2).trace + α * (∑ k ∈ Finset.Icc 2 N,
        (1 / (k : ℝ)) * (L y ^ (2 * k)).trace) from
      funext fun y ↦ by simp only [qFn, taylorBarrierPotential_def, rescaledCLM_eq, L, sq],
    secondPartial_linear b α (contDiff_trace_pow_comp L 2)
      (ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_trace_pow_comp L (2 * k))),
    secondPartial_finset_sum (Finset.Icc 2 N) _ _ (fun k ↦ contDiff_trace_pow_comp L (2 * k))]
  congr 1
  · dsimp only [hessAt]
    rw [secondPartial_trace_sq_eq L g i j, rescaledCLM_single, rescaledCLM_single]; ring
  · congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := le_trans (by decide) (Finset.mem_Icc.mp hk).1
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [hessAt]
    rw [secondPartial_trace_pow_eq L hk1 g i j, rescaledCLM_single, rescaledCLM_single,
      ← rescaledCLM_eq r A s g]
    dsimp only [Y, D]
    field_simp

/-- Entrywise upper bound on the second partial derivatives of
`taylorBarrierPotential N b α (s • X(g))` when `‖s • X(g)‖ ≤ 1`. -/
lemma abs_hess_taylor_le (N : ℕ) {b α r s : ℝ} (hb : 0 ≤ b) (hα : 0 ≤ α)
    (hr : 0 < r) (hs : |s| ≤ 1) {n d : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hA_norm : ∀ i, ‖A i‖ ≤ 1) (g : EuclideanSpace ℝ (Fin n))
    (hY1 : ‖s • rescaledMatrix r A g‖ ≤ 1) (i j : Fin n) :
    |fderiv ℝ (fderiv ℝ (fun y ↦ taylorBarrierPotential N b α (s • rescaledMatrix r A y))) g
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      2 * b * (d : ℝ) * (1 / r) ^ 2 +
        α * ∑ k ∈ Finset.Icc 2 N, 2 * (2 * k - 1 : ℝ) * (d : ℝ) * (1 / r) ^ 2 := by
  let Y := s • rescaledMatrix r A g; let D k := (s / r) • A k
  have hD k : ‖D k‖ ≤ 1 / r := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hr]
    exact (mul_le_of_le_one_right (by positivity) (hA_norm k)).trans
      (div_le_div_of_nonneg_right hs hr.le)
  rw [hessAt_taylor_eq]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * b)]
    have htr : |(D i * D j).trace| ≤ (d : ℝ) * (1 / r) ^ 2 :=
      (abs_trace_le_mul_opNorm _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
        (by rw [sq]; exact mul_le_mul (hD i) (hD j) (norm_nonneg _) (by positivity)))
        (Nat.cast_nonneg d))
    nlinarith
  · rw [abs_mul, abs_of_nonneg hα]
    refine mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)) hα
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [abs_mul, abs_of_nonneg zero_le_two]
    have htr_sum : |∑ p ∈ Finset.range (2 * k - 1),
        (Y ^ p * D j * Y ^ (2 * k - 2 - p) * D i).trace| ≤
        (2 * k - 1 : ℝ) * (d : ℝ) * (1 / r) ^ 2 := by
      calc |∑ p ∈ Finset.range (2 * k - 1), (Y ^ p * D j * Y ^ (2 * k - 2 - p) * D i).trace|
          ≤ ∑ p ∈ Finset.range (2 * k - 1),
              |(Y ^ p * D j * Y ^ (2 * k - 2 - p) * D i).trace| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ Finset.range (2 * k - 1), (d : ℝ) * (1 / r) ^ 2 :=
            Finset.sum_le_sum fun p _ ↦ (abs_trace_le_mul_opNorm _).trans
              (mul_le_mul_of_nonneg_left (by
                calc ‖Y ^ p * D j * Y ^ (2 * k - 2 - p) * D i‖
                    ≤ ‖Y ^ p * D j * Y ^ (2 * k - 2 - p)‖ * ‖D i‖ := norm_mul_le _ _
                  _ ≤ (‖Y ^ p * D j‖ * ‖Y ^ (2 * k - 2 - p)‖) * ‖D i‖ :=
                      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
                  _ ≤ ((‖Y ^ p‖ * ‖D j‖) * ‖Y ^ (2 * k - 2 - p)‖) * ‖D i‖ :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
                        (norm_nonneg _)
                  _ ≤ ((1 * (1 / r)) * 1) * (1 / r) :=
                      mul_le_mul (mul_le_mul (mul_le_mul (norm_pow_le_one hY1 p) (hD j)
                        (norm_nonneg _) zero_le_one) (norm_pow_le_one hY1 _) (norm_nonneg _)
                        (by positivity)) (hD i) (norm_nonneg _) (by positivity)
                  _ = (1 / r) ^ 2 := by ring) (Nat.cast_nonneg d))
        _ = (2 * k - 1 : ℝ) * (d : ℝ) * (1 / r) ^ 2 := by
            simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              Nat.cast_sub (by omega : 1 ≤ 2 * k), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
            ring
    linarith

/-! ### Section 3: Normalized Block Reduction and Spectral/Cutoff Helpers -/

/-- Normalized curvature block $R^{1/2}(\cdots)R^{1/2}$ whose positive semidefiniteness
implies `(1 / 2 - ε) • matrixBlockMetric M g ≤ matrixCurvature M g`. -/
def regNormBlock (a β b₁ γ K : ℝ) (N : ℕ) (b α r : ℝ) {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (s ε : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) : Matrix (Fin d) (Fin d) ℝ :=
  let q := qFn N b α r A s; let Y := s • rescaledMatrix r A g; let D k := (s / r) • A k
  let R := regResolvent b₁ γ N b α r A s g; let Rs := CFC.sqrt R; let χ := analyticCutoff b₁ γ
  let B k := χ (q g) • D k + (deriv χ (q g) * fderiv ℝ q g (eVec k)) • Y
  let H_Y := (deriv (deriv χ) (q g) * fderiv ℝ q g (eVec i) * fderiv ℝ q g (eVec j) +
    deriv χ (q g) * hessAt q g i j) • Y + (deriv χ (q g) * fderiv ℝ q g (eVec j)) • D i +
    (deriv χ (q g) * fderiv ℝ q g (eVec i)) • D j
  let E k := Rs * B k * Rs
  ((if i = j then (1 / 2 : ℝ) + ε else 0) + hessAt q g i j +
    K * hessAt (fun y ↦ analyticConvexRamp a β (q y)) g i j) • (1 : Mat d) -
    (E j * E i + Rs * H_Y * Rs)

/-- Definitional equation for `Papers.«arxiv-2609.16100».regNormBlock`. -/
theorem regNormBlock_def (a β b₁ γ K : ℝ) (N : ℕ) (b α r : ℝ) {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (s ε : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (i j : Fin n) :
    regNormBlock a β b₁ γ K N b α r A s ε g i j =
      let q : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun y ↦ taylorBarrierPotential N b α (s • rescaledMatrix r A y)
      let Y := s • rescaledMatrix r A g
      let D := fun k : Fin n ↦ (s / r) • A k
      let R := regResolvent b₁ γ N b α r A s g
      let Rs := CFC.sqrt R
      let χ := analyticCutoff b₁ γ
      let e : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦ EuclideanSpace.single k 1
      let B := fun k : Fin n ↦ χ (q g) • D k + (deriv χ (q g) * fderiv ℝ q g (e k)) • Y
      let H_Y := (deriv (deriv χ) (q g) * fderiv ℝ q g (e i) * fderiv ℝ q g (e j) +
        deriv χ (q g) * fderiv ℝ (fderiv ℝ q) g (e i) (e j)) • Y +
        (deriv χ (q g) * fderiv ℝ q g (e j)) • D i +
        (deriv χ (q g) * fderiv ℝ q g (e i)) • D j
      let E := fun k : Fin n ↦ Rs * B k * Rs
      ((if i = j then (1 / 2 : ℝ) + ε else 0) + fderiv ℝ (fderiv ℝ q) g (e i) (e j) +
        K * fderiv ℝ (fderiv ℝ (fun y ↦ analyticConvexRamp a β (q y))) g (e i) (e j)) •
          (1 : Matrix (Fin d) (Fin d) ℝ) -
        (E j * E i + Rs * H_Y * Rs) := by
  rw [regNormBlock]

private lemma regNormBlock_conjTranspose {a β b₁ γ K : ℝ} {N : ℕ} {b α r : ℝ} {n d : ℕ}
    {A : Fin n → Mat d} (hA_herm : ∀ i, (A i).IsHermitian) (s ε : ℝ) (g : Euc n) (i j : Fin n) :
    (regNormBlock a β b₁ γ K N b α r A s ε g j i)ᴴ =
      regNormBlock a β b₁ γ K N b α r A s ε g i j := by
  dsimp only [regNormBlock]
  set q := qFn N b α r A s; set Y := s • rescaledMatrix r A g
  set D : Fin n → Mat d := fun k ↦ (s / r) • A k
  set R := regResolvent b₁ γ N b α r A s g; set Rs := CFC.sqrt R; set χ := analyticCutoff b₁ γ
  have hY : Y.IsHermitian := herm_smul (isHermitian_rescaledMatrix (r := r) hA_herm g) s
  have hD k : (D k).IsHermitian := herm_smul (hA_herm k) _
  have hRs : Rs.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
  have hB k : (χ (q g) • D k + (deriv χ (q g) * fderiv ℝ q g (eVec k)) • Y).IsHermitian :=
    (herm_smul (hD k) _).add (herm_smul hY _)
  have hE k : (Rs * (χ (q g) • D k + (deriv χ (q g) * fderiv ℝ q g (eVec k)) • Y) *
      Rs).IsHermitian := Matrix.isHermitian_sqrt_mul_mul_sqrt R (hB k)
  have hq_sym : hessAt q g j i = hessAt q g i j :=
    hessAt_symm (contDiff_taylor_comp N b α r A s) g i j
  have hr_sym : hessAt (fun y ↦ analyticConvexRamp a β (q y)) g j i =
      hessAt (fun y ↦ analyticConvexRamp a β (q y)) g i j :=
    hessAt_symm ((contDiff_analyticConvexRamp a β).comp (contDiff_taylor_comp N b α r A s)) g i j
  have hHY : ((deriv (deriv χ) (q g) * fderiv ℝ q g (eVec j) * fderiv ℝ q g (eVec i) +
      deriv χ (q g) * hessAt q g j i) • Y + (deriv χ (q g) * fderiv ℝ q g (eVec i)) • D j +
      (deriv χ (q g) * fderiv ℝ q g (eVec j)) • D i)ᴴ =
      (deriv (deriv χ) (q g) * fderiv ℝ q g (eVec i) * fderiv ℝ q g (eVec j) +
      deriv χ (q g) * hessAt q g i j) • Y + (deriv χ (q g) * fderiv ℝ q g (eVec j)) • D i +
      (deriv χ (q g) * fderiv ℝ q g (eVec i)) • D j := by
    simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_trivial, hY.eq,
      (hD i).eq, (hD j).eq, hq_sym, mul_right_comm (deriv (deriv χ) (q g))]
    abel
  change (((if j = i then (1 / 2 : ℝ) + ε else 0) + hessAt q g j i +
      K * hessAt (fun y ↦ analyticConvexRamp a β (q y)) g j i) • (1 : Mat d) -
      ((Rs * (χ (q g) • D i + (deriv χ (q g) * fderiv ℝ q g (eVec i)) • Y) * Rs) *
        (Rs * (χ (q g) • D j + (deriv χ (q g) * fderiv ℝ q g (eVec j)) • Y) * Rs) +
        Rs * ((deriv (deriv χ) (q g) * fderiv ℝ q g (eVec j) * fderiv ℝ q g (eVec i) +
          deriv χ (q g) * hessAt q g j i) • Y + (deriv χ (q g) * fderiv ℝ q g (eVec i)) • D j +
          (deriv χ (q g) * fderiv ℝ q g (eVec j)) • D i) * Rs))ᴴ = _
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one,
    Matrix.conjTranspose_add, Matrix.conjTranspose_mul, (hE i).eq, (hE j).eq,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hRs.eq, hHY, hq_sym, hr_sym]
  by_cases hij : j = i
  · subst hij; simp only [↓reduceIte, D, Matrix.mul_assoc]
  · simp only [hij, Ne.symm hij, ↓reduceIte, D, Matrix.mul_assoc]

/-- Reduction of `(1 / 2 - ε) • matrixBlockMetric ≤ matrixCurvature` at `g` to nonnegativity of
the `regNormBlock` quadratic form. -/
lemma regMatrixWeight_le_of_regNormBlock {a β b₁ b₂ γ K : ℝ} (hb₁ : 0 ≤ b₁)
    (hb₂ : b₂ = b₁ + 1) (hγ : 2 ≤ γ) {N : ℕ} {b α r : ℝ} (hb : 0 < b) (hα : 0 ≤ α) {n d : ℕ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian) {s qstar ε : ℝ}
    (hq0 : 0 < qstar) (hq1 : qstar < 1)
    (hcontain : ∀ {Y : Matrix (Fin d) (Fin d) ℝ}, Y.IsHermitian →
      taylorBarrierPotential N b α Y ≤ b₂ → ‖Y‖ ≤ qstar)
    (hγ_conf : Real.exp (-(γ / 2)) * √((b₁ + 1) / b) ≤ qstar) (g : EuclideanSpace ℝ (Fin n))
    (hquad : ∀ z : Fin n → Fin d → ℝ,
      0 ≤ ∑ i : Fin n, ∑ j : Fin n,
        z i ⬝ᵥ (regNormBlock a β b₁ γ K N b α r A s ε g i j *ᵥ z j)) :
    (1 / 2 - ε) • ProbabilityTheory.matrixBlockMetric
        (regMatrixWeight a β b₁ γ K N b α r A s) g ≤
      ProbabilityTheory.matrixCurvature (regMatrixWeight a β b₁ γ K N b α r A s) g := by
  let R := regResolvent b₁ γ N b α r A s g; let Rs := CFC.sqrt R
  have hR_pd : R.PosDef := posDef_regResolvent hb₁ hb₂ hγ hb hα hA_herm hq0 hq1 hcontain hγ_conf g
  have hRs_h : Rs.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
  have hRs_sq : Rs * Rs = R :=
    CFC.sqrt_mul_sqrt_self R (Matrix.nonneg_iff_posSemidef.mpr hR_pd.posSemidef)
  rw [Matrix.le_iff,
    regMatrixWeight_curvature_sub_metric hb₁ hb₂ hγ hb hα hA_herm hq0 hq1 hcontain hγ_conf ε g]
  have hblk_eq : (fun i j ↦ ProbabilityTheory.matrixCurvatureBlock
      (regResolvent b₁ γ N b α r A s) g i j + ((if i = j then (1 / 2 : ℝ) + ε else 0) +
        fderiv ℝ (fderiv ℝ (fun y ↦ taylorBarrierPotential N b α
          (s • rescaledMatrix r A y))) g (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) +
        K * fderiv ℝ (fderiv ℝ (fun y ↦ analyticConvexRamp a β
          (taylorBarrierPotential N b α (s • rescaledMatrix r A y)))) g
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) •
        regResolvent b₁ γ N b α r A s g) =
      fun i j ↦ Rs * regNormBlock a β b₁ γ K N b α r A s ε g i j * Rs := by
    ext i j a_idx b_idx
    have hcurv := regResolvent_curvatureBlock_eq (r := r) (s := s) hb₁ hb₂ hγ hb hα hA_herm
      hq0 hq1 hcontain hγ_conf g i j
    dsimp only at hcurv
    rw [hcurv]
    let q := qFn N b α r A s; let Y := s • rescaledMatrix r A g; let D k := (s / r) • A k
    let χ := analyticCutoff b₁ γ
    let B k := χ (q g) • D k + (deriv χ (q g) * fderiv ℝ q g (eVec k)) • Y
    let H_Y := (deriv (deriv χ) (q g) * fderiv ℝ q g (eVec i) * fderiv ℝ q g (eVec j) +
      deriv χ (q g) * hessAt q g i j) • Y + (deriv χ (q g) * fderiv ℝ q g (eVec j)) • D i +
      (deriv χ (q g) * fderiv ℝ q g (eVec i)) • D j
    let c := (if i = j then (1 / 2 : ℝ) + ε else 0) + hessAt q g i j +
      K * hessAt (fun y ↦ analyticConvexRamp a β (q y)) g i j
    have hmat : -(R * B j * R * B i * R + R * H_Y * R) + c • R =
        Rs * regNormBlock a β b₁ γ K N b α r A s ε g i j * Rs := by
      change -(R * B j * R * B i * R + R * H_Y * R) + c • R =
        Rs * (c • (1 : Mat d) - ((Rs * B j * Rs) * (Rs * B i * Rs) + Rs * H_Y * Rs)) * Rs
      have h1 : Rs * ((Rs * B j * Rs) * (Rs * B i * Rs)) * Rs = R * B j * R * B i * R := by
        calc Rs * ((Rs * B j * Rs) * (Rs * B i * Rs)) * Rs
            = (Rs * Rs) * B j * (Rs * Rs) * B i * (Rs * Rs) := by simp only [Matrix.mul_assoc]
          _ = R * B j * R * B i * R := by rw [hRs_sq]
      have h2 : Rs * (Rs * H_Y * Rs) * Rs = R * H_Y * R := by
        calc Rs * (Rs * H_Y * Rs) * Rs
            = (Rs * Rs) * H_Y * (Rs * Rs) := by simp only [Matrix.mul_assoc]
          _ = R * H_Y * R := by rw [hRs_sq]
      have hrhs : Rs * ((Rs * B j * Rs) * (Rs * B i * Rs) + Rs * H_Y * Rs) * Rs =
          R * B j * R * B i * R + R * H_Y * R := by
        rw [Matrix.mul_add, Matrix.add_mul, h1, h2]
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, hRs_sq, hrhs]; abel
    exact congr_fun₂ hmat a_idx b_idx
  rw [hblk_eq]
  refine (matrixOfBlocks_posSemidef_of_forall_dotProduct_nonneg (isHermitian_matrixOfBlocks
    fun i j ↦ by
      simp only [Matrix.conjTranspose_mul, hRs_h.eq,
        regNormBlock_conjTranspose hA_herm, Matrix.mul_assoc]) fun u ↦ ?_).smul (Real.exp_pos _).le
  have hsum : (∑ i, ∑ j, u i ⬝ᵥ ((Rs * regNormBlock a β b₁ γ K N b α r A s ε g i j * Rs) *ᵥ u j)) =
      ∑ i, ∑ j, (Rs *ᵥ u i) ⬝ᵥ (regNormBlock a β b₁ γ K N b α r A s ε g i j *ᵥ (Rs *ᵥ u j)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, dot_herm_mulVec hRs_h]
  simpa only [hsum] using hquad (fun i ↦ Rs *ᵥ u i)

/-- Quadratic-form expansion of `regNormBlock` into Euclidean, Taylor Hessian, convex-ramp
Hessian, and resolvent-perturbation terms. -/
lemma regNormBlock_quad_eq {a β b₁ γ K : ℝ} {N : ℕ} {b α r : ℝ} {n d : ℕ}
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (s ε : ℝ) (g : EuclideanSpace ℝ (Fin n))
    (z : Fin n → Fin d → ℝ) :
    let q : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun y ↦ taylorBarrierPotential N b α (s • rescaledMatrix r A y)
    let Y := s • rescaledMatrix r A g
    let D := fun k : Fin n ↦ (s / r) • A k
    let R := regResolvent b₁ γ N b α r A s g
    let Rs := CFC.sqrt R
    let χ := analyticCutoff b₁ γ
    let e : Fin n → EuclideanSpace ℝ (Fin n) := fun k ↦ EuclideanSpace.single k 1
    let B := fun k : Fin n ↦ χ (q g) • D k + (deriv χ (q g) * fderiv ℝ q g (e k)) • Y
    let H_Y := fun i j : Fin n ↦
      (deriv (deriv χ) (q g) * fderiv ℝ q g (e i) * fderiv ℝ q g (e j) +
        deriv χ (q g) * fderiv ℝ (fderiv ℝ q) g (e i) (e j)) • Y +
      (deriv χ (q g) * fderiv ℝ q g (e j)) • D i +
      (deriv χ (q g) * fderiv ℝ q g (e i)) • D j
    let E := fun k : Fin n ↦ Rs * B k * Rs
    (∑ i : Fin n, ∑ j : Fin n,
      z i ⬝ᵥ (regNormBlock a β b₁ γ K N b α r A s ε g i j *ᵥ z j)) =
      ((1 / 2 : ℝ) + ε) * (∑ i : Fin n, z i ⬝ᵥ z i) +
      (∑ i : Fin n, ∑ j : Fin n, fderiv ℝ (fderiv ℝ q) g (e i) (e j) * (z i ⬝ᵥ z j)) +
      K * (∑ i : Fin n, ∑ j : Fin n,
        fderiv ℝ (fderiv ℝ (fun y ↦ analyticConvexRamp a β (q y))) g (e i) (e j) *
          (z i ⬝ᵥ z j)) -
      ∑ i : Fin n, ∑ j : Fin n, z i ⬝ᵥ ((E j * E i + Rs * H_Y i j * Rs) *ᵥ z j) := by
  intro q Y D R Rs χ e B H_Y E
  dsimp only [q, Y, D, R, Rs, χ, e, B, H_Y, E]
  simp only [regNormBlock, qFn, hessAt, eVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, add_mul,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_ite_dot, mul_assoc, ← Finset.mul_sum]

/-- Nonnegativity of the block trace quadratic form `∑ i j, (D i * D j).trace * (z i ⬝ᵥ z j)` for
Hermitian `D i`. -/
lemma QD_nonneg {n d : ℕ} {D : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hD : ∀ i, (D i).IsHermitian) (z : Fin n → Fin d → ℝ) :
    0 ≤ ∑ i : Fin n, ∑ j : Fin n, (D i * D j).trace * (z i ⬝ᵥ z j) := by
  rw [sum_trace_prod_eq_sum_c]
  exact Finset.sum_nonneg fun c _ ↦ trace_sq_nonneg (by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
      star_trivial, (hD _).eq])

/-- Spectral norm contraction of the block trace quadratic form under `w i = CFC.sqrt R *ᵥ z i`. -/
lemma QD_w_le {n d : ℕ} {D : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hD : ∀ i, (D i).IsHermitian) {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosDef) {M_R : ℝ}
    (hR_bd : ‖R‖ ≤ M_R) (z : Fin n → Fin d → ℝ) :
    let w i := CFC.sqrt R *ᵥ z i
    (∑ i : Fin n, ∑ j : Fin n, (D i * D j).trace * (w i ⬝ᵥ w j)) ≤
      M_R * ∑ i : Fin n, ∑ j : Fin n, (D i * D j).trace * (z i ⬝ᵥ z j) := by
  intro w; let Rs := CFC.sqrt R
  have hRs_h : Rs.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg R)).isHermitian
  have hRs_sq : Rs * Rs = R :=
    CFC.sqrt_mul_sqrt_self R (Matrix.nonneg_iff_posSemidef.mpr hR.posSemidef)
  have htr_D i j : (D i * D j).trace = ∑ p : Fin d × Fin d, D i p.1 p.2 * D j p.1 p.2 := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    have hDj : D j b a = D j a b := by
      simpa [Matrix.conjTranspose_apply] using congr_fun₂ (hD j).eq a b
    rw [hDj]
  let v (p : Fin d × Fin d) : Fin d → ℝ := ∑ i : Fin n, D i p.1 p.2 • z i
  have hsum_eq (u : Fin n → Fin d → ℝ) :
      (∑ i, ∑ j, (D i * D j).trace * (u i ⬝ᵥ u j)) =
        ∑ p : Fin d × Fin d, (∑ i, D i p.1 p.2 • u i) ⬝ᵥ (∑ j, D j p.1 p.2 • u j) := by
    calc (∑ i : Fin n, ∑ j : Fin n, (D i * D j).trace * (u i ⬝ᵥ u j))
        = ∑ i : Fin n, ∑ j : Fin n,
            ∑ p : Fin d × Fin d, D i p.1 p.2 * D j p.1 p.2 * (u i ⬝ᵥ u j) := by
          simp_rw [htr_D, Finset.sum_mul]
      _ = ∑ i : Fin n, ∑ p : Fin d × Fin d,
            ∑ j : Fin n, D i p.1 p.2 * D j p.1 p.2 * (u i ⬝ᵥ u j) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ p : Fin d × Fin d, ∑ i : Fin n,
            ∑ j : Fin n, D i p.1 p.2 * D j p.1 p.2 * (u i ⬝ᵥ u j) := Finset.sum_comm
      _ = ∑ p : Fin d × Fin d, (∑ i, D i p.1 p.2 • u i) ⬝ᵥ (∑ j, D j p.1 p.2 • u j) := by
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [sum_dotProduct]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [dotProduct_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  have hRs_v p : (∑ i, D i p.1 p.2 • w i) = Rs *ᵥ v p := by
    dsimp only [v, w, Rs]; simp only [Matrix.mulVec_sum, Matrix.mulVec_smul]
  rw [hsum_eq w, hsum_eq z, Finset.mul_sum]
  refine Finset.sum_le_sum fun p _ ↦ ?_
  rw [hRs_v p, dot_herm_mulVec hRs_h, Matrix.mulVec_mulVec, hRs_sq, dotProduct_comm]
  have h1 := abs_dotProduct_mulVec_le R (v p) (v p)
  have h2 : 2 * (v p ⬝ᵥ (R *ᵥ v p)) ≤ 2 * (M_R * (v p ⬝ᵥ v p)) := by
    have hle := (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two).trans
      (h1.trans (mul_le_mul_of_nonneg_right hR_bd
        (add_nonneg (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _)
          (Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _))))
    linarith
  linarith

/-- Uniform decay bound on `analyticCutoff b₁ γ (q g) * ‖Y(g)‖ ^ m` in terms of
`(1 + b₁ / b + 1 / b) ^ m * m!`. -/
lemma cutoff_mul_norm_pow_le {b₁ b₂ γ : ℝ} (hb₁ : 0 ≤ b₁) (hb₂ : b₂ = b₁ + 1)
    (hγ : 2 ≤ γ) {N : ℕ} {b α r : ℝ} (hb : 0 < b) (hα : 0 ≤ α) {n d : ℕ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian) {s qstar : ℝ}
    (hq1 : qstar < 1)
    (hcontain : ∀ {Y : Matrix (Fin d) (Fin d) ℝ}, Y.IsHermitian →
      taylorBarrierPotential N b α Y ≤ b₂ → ‖Y‖ ≤ qstar)
    (m : ℕ) (g : EuclideanSpace ℝ (Fin n)) :
    analyticCutoff b₁ γ (taylorBarrierPotential N b α (s • rescaledMatrix r A g)) *
        ‖s • rescaledMatrix r A g‖ ^ m ≤
      (1 + b₁ / b + 1 / b) ^ m * (m ! : ℝ) := by
  let Y := s • rescaledMatrix r A g; let u := qFn N b α r A s g
  have hY : Y.IsHermitian := herm_smul (isHermitian_rescaledMatrix (r := r) hA_herm g) s
  have hCY1 : 1 ≤ 1 + b₁ / b + 1 / b := by
    have : 0 ≤ b₁ / b := div_nonneg hb₁ hb.le
    have : 0 ≤ 1 / b := by positivity
    linarith
  have hfac1 : (1 : ℝ) ≤ (m ! : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rcases le_or_gt u b₂ with hle | hgt
  · have hY1 : ‖Y‖ ≤ 1 := (hcontain hY hle).trans hq1.le
    calc analyticCutoff b₁ γ u * ‖Y‖ ^ m
        ≤ 1 * 1 ^ m := mul_le_mul (analyticCutoff_le_one b₁ γ u)
            (pow_le_pow_left₀ (norm_nonneg Y) hY1 m) (pow_nonneg (norm_nonneg Y) m) zero_le_one
      _ = 1 := by simp
      _ ≤ (1 + b₁ / b + 1 / b) ^ m * (m ! : ℝ) :=
          one_le_mul_of_one_le_of_one_le (one_le_pow₀ hCY1) hfac1
  · let t := u - b₁
    have ht1 : 1 ≤ t := by dsimp only [t]; linarith
    have ht0 : 0 ≤ t := by linarith
    have hY_sq : ‖Y‖ ^ 2 ≤ u / b := (le_div_iff₀ hb).mpr
      ((mul_comm (‖Y‖ ^ 2) b).trans_le (b_mul_opNorm_sq_le_taylorBarrierPotential hb.le hα hY))
    have hY_lin : ‖Y‖ ≤ (1 + b₁ / b + 1 / b) * t := by
      have h1 : ‖Y‖ ≤ 1 + ‖Y‖ ^ 2 := by nlinarith [sq_nonneg (‖Y‖ - 1 / 2)]
      have h2 : u / b = b₁ / b + t / b := by dsimp only [t]; ring
      have h3 : 1 + b₁ / b + t / b ≤ (1 + b₁ / b + 1 / b) * t := by
        have : 0 ≤ b₁ / b := div_nonneg hb₁ hb.le
        nlinarith [show t / b = (1 / b) * t by ring]
      linarith
    have hcut : analyticCutoff b₁ γ u ≤ Real.exp (-t) :=
      (analyticCutoff_le_exp b₁ γ u).trans (Real.exp_le_exp.mpr (by nlinarith))
    calc analyticCutoff b₁ γ u * ‖Y‖ ^ m
        ≤ Real.exp (-t) * ((1 + b₁ / b + 1 / b) * t) ^ m :=
          mul_le_mul hcut (pow_le_pow_left₀ (norm_nonneg Y) hY_lin m)
            (pow_nonneg (norm_nonneg Y) m) (Real.exp_pos _).le
      _ = (1 + b₁ / b + 1 / b) ^ m * (t ^ m * Real.exp (-t)) := by rw [mul_pow]; ring
      _ ≤ (1 + b₁ / b + 1 / b) ^ m * (m ! : ℝ) :=
          mul_le_mul_of_nonneg_left (pow_mul_exp_neg_le_factorial ht0 m) (by positivity)

/-- Elementary power bound `x ^ k ≤ 1 + x ^ m` for `0 ≤ x` and `k ≤ m`. -/
lemma pow_le_one_add_pow {x : ℝ} (hx : 0 ≤ x) {k m : ℕ} (hkm : k ≤ m) :
    x ^ k ≤ 1 + x ^ m := by
  rcases le_or_gt x 1 with h1 | h1
  · exact (pow_le_one₀ hx h1).trans (le_add_of_nonneg_right (pow_nonneg hx m))
  · exact (pow_le_pow_right₀ h1.le hkm).trans (le_add_of_nonneg_left zero_le_one)

/-- Polynomial norm bound on `(taylorGradMatrix N b α Y * taylorGradMatrix N b α Y).trace`. -/
lemma trace_sq_taylorGradMatrix_le {N : ℕ} (hN : 1 ≤ N) {b α : ℝ} (hb : 0 ≤ b)
    (hα : 0 ≤ α) {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℝ} (hY : Y.IsHermitian) :
    (taylorGradMatrix N b α Y * taylorGradMatrix N b α Y).trace ≤
      2 * (d : ℝ) * (2 * b + 2 * α * (N : ℝ)) ^ 2 * (1 + ‖Y‖ ^ (4 * N)) := by
  have hP : ‖taylorGradMatrix N b α Y‖ ≤ (2 * b + 2 * α * (N : ℝ)) * (1 + ‖Y‖ ^ (2 * N)) := by
    have h1 := norm_taylorGradMatrix_le (N := N) hb hα (le_rfl : ‖Y‖ ≤ ‖Y‖)
    have hsum : ∑ k ∈ Finset.Icc 2 N, 2 * ‖Y‖ ^ (2 * k - 1) ≤
        2 * (N : ℝ) * (1 + ‖Y‖ ^ (2 * N)) := by
      calc ∑ k ∈ Finset.Icc 2 N, 2 * ‖Y‖ ^ (2 * k - 1)
          ≤ ∑ _k ∈ Finset.Icc 2 N, 2 * (1 + ‖Y‖ ^ (2 * N)) :=
            Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
              (pow_le_one_add_pow (norm_nonneg Y) (by have := (Finset.mem_Icc.mp hk).2; omega))
              zero_le_two
        _ = ((Finset.Icc 2 N).card : ℝ) * (2 * (1 + ‖Y‖ ^ (2 * N))) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (N : ℝ) * (2 * (1 + ‖Y‖ ^ (2 * N))) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact_mod_cast (show (Finset.Icc 2 N).card ≤ N by rw [Nat.card_Icc]; omega)
        _ = 2 * (N : ℝ) * (1 + ‖Y‖ ^ (2 * N)) := by ring
    have hY1 : ‖Y‖ ≤ 1 + ‖Y‖ ^ (2 * N) := by
      simpa only [pow_one] using pow_le_one_add_pow (norm_nonneg Y) (by omega : 1 ≤ 2 * N)
    calc ‖taylorGradMatrix N b α Y‖
        ≤ 2 * b * ‖Y‖ + α * ∑ k ∈ Finset.Icc 2 N, 2 * ‖Y‖ ^ (2 * k - 1) := h1
      _ ≤ 2 * b * (1 + ‖Y‖ ^ (2 * N)) + α * (2 * (N : ℝ) * (1 + ‖Y‖ ^ (2 * N))) :=
          add_le_add (mul_le_mul_of_nonneg_left hY1 (by positivity))
            (mul_le_mul_of_nonneg_left hsum hα)
      _ = (2 * b + 2 * α * (N : ℝ)) * (1 + ‖Y‖ ^ (2 * N)) := by ring
  have hPsq : ‖taylorGradMatrix N b α Y‖ ^ 2 ≤
      2 * (2 * b + 2 * α * (N : ℝ)) ^ 2 * (1 + ‖Y‖ ^ (4 * N)) := by
    calc ‖taylorGradMatrix N b α Y‖ ^ 2
        ≤ ((2 * b + 2 * α * (N : ℝ)) * (1 + ‖Y‖ ^ (2 * N))) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hP 2
      _ = (2 * b + 2 * α * (N : ℝ)) ^ 2 * (1 + ‖Y‖ ^ (2 * N)) ^ 2 := mul_pow _ _ 2
      _ ≤ (2 * b + 2 * α * (N : ℝ)) ^ 2 * (2 * (1 + ‖Y‖ ^ (4 * N))) :=
          mul_le_mul_of_nonneg_left (by
            have h4 : (‖Y‖ ^ (2 * N)) ^ 2 = ‖Y‖ ^ (4 * N) := by rw [← pow_mul]; ring_nf
            nlinarith [sq_nonneg (1 - ‖Y‖ ^ (2 * N))]) (sq_nonneg _)
      _ = 2 * (2 * b + 2 * α * (N : ℝ)) ^ 2 * (1 + ‖Y‖ ^ (4 * N)) := by ring
  calc (taylorGradMatrix N b α Y * taylorGradMatrix N b α Y).trace
      ≤ (d : ℝ) * ‖taylorGradMatrix N b α Y‖ ^ 2 :=
        trace_sq_le_mul_opNorm_sq (isHermitian_taylorGradMatrix N b α hY)
    _ ≤ (d : ℝ) * (2 * (2 * b + 2 * α * (N : ℝ)) ^ 2 * (1 + ‖Y‖ ^ (4 * N))) :=
        mul_le_mul_of_nonneg_left hPsq (Nat.cast_nonneg d)
    _ = 2 * (d : ℝ) * (2 * b + 2 * α * (N : ℝ)) ^ 2 * (1 + ‖Y‖ ^ (4 * N)) := by ring

/-- Quadratic trace-form bound on `vg ⬝ᵥ vg` for the Taylor gradient directional sum
`vg = ∑ i, ∂_i q(g) • (CFC.sqrt R *ᵥ z i)`. -/
lemma v_grad_dot_self_le {N : ℕ} {b α r s : ℝ} {n d : ℕ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA_herm : ∀ i, (A i).IsHermitian)
    {R : Matrix (Fin d) (Fin d) ℝ} (hR : R.PosDef) {M_R : ℝ} (hR_bd : ‖R‖ ≤ M_R)
    (g : EuclideanSpace ℝ (Fin n)) (z : Fin n → Fin d → ℝ) :
    let Y := s • rescaledMatrix r A g; let D k := (s / r) • A k
    let P := taylorGradMatrix N b α Y; let w i := CFC.sqrt R *ᵥ z i
    let vg := ∑ i : Fin n,
      fderiv ℝ (fun y ↦ taylorBarrierPotential N b α (s • rescaledMatrix r A y)) g
        (EuclideanSpace.single i 1) • w i
    vg ⬝ᵥ vg ≤ (P * P).trace * M_R *
      ∑ i : Fin n, ∑ j : Fin n, (D i * D j).trace * (z i ⬝ᵥ z j) := by
  intro Y D P w vg
  have hY : Y.IsHermitian := herm_smul (isHermitian_rescaledMatrix (r := r) hA_herm g) s
  have hD k : (D k).IsHermitian := herm_smul (hA_herm k) _
  have hP : P.IsHermitian := isHermitian_taylorGradMatrix N b α hY
  have hv_eq (c : Fin d) : vg c = (P * ∑ i : Fin n, w i c • D i).trace := by
    simp only [vg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum,
      Matrix.mul_smul, Matrix.trace_smul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [fderiv_taylorBarrierPotential_eq]; ring
  calc vg ⬝ᵥ vg = ∑ c : Fin d, (P * ∑ i : Fin n, w i c • D i).trace ^ 2 := by
        simp only [dotProduct]; exact Finset.sum_congr rfl fun c _ ↦ by rw [hv_eq c, sq]
    _ ≤ ∑ c : Fin d, (P * P).trace *
          ((∑ i : Fin n, w i c • D i) * (∑ i : Fin n, w i c • D i)).trace :=
        Finset.sum_le_sum fun c _ ↦ trace_mul_sq_le hP (by
          simp only [Matrix.IsHermitian, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
            star_trivial, (hD _).eq])
    _ = (P * P).trace * ∑ i : Fin n, ∑ j : Fin n, (D i * D j).trace * (w i ⬝ᵥ w j) := by
        rw [← Finset.mul_sum, ← sum_trace_prod_eq_sum_c]
    _ ≤ (P * P).trace * (M_R * ∑ i : Fin n, ∑ j : Fin n, (D i * D j).trace * (z i ⬝ᵥ z j)) :=
        mul_le_mul_of_nonneg_left (QD_w_le hD hR hR_bd z) (trace_sq_nonneg hP)
    _ = (P * P).trace * M_R * ∑ i : Fin n, ∑ j : Fin n, (D i * D j).trace * (z i ⬝ᵥ z j) := by
        ring

/-- Spectral norm bound on `∑ i j, (Y ^ p * D j * Y ^ m * D i).trace * (w i ⬝ᵥ (Y *ᵥ w j))`. -/
lemma abs_sum_trace_pow_dot_mulVec_le {n d : ℕ} {Y : Matrix (Fin d) (Fin d) ℝ}
    (hY : Y.IsHermitian) {D : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hD : ∀ i, (D i).IsHermitian) (p m : ℕ) (w : Fin n → Fin d → ℝ) :
    |∑ i : Fin n, ∑ j : Fin n, (Y ^ p * D j * Y ^ m * D i).trace * (w i ⬝ᵥ (Y *ᵥ w j))| ≤
      ‖Y‖ ^ (1 + p + m) * ∑ i : Fin n, ∑ j : Fin n, (D i * D j).trace * (w i ⬝ᵥ w j) := by
  let U : Mat d := hY.eigenvectorUnitary; let x := hY.eigenvalues
  let M k : Mat d := Uᴴ * D k * U; let u k : Fin d → ℝ := Uᴴ *ᵥ w k
  have hU₁ : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp hY.eigenvectorUnitary.prop
  have hU₂ : Uᴴ * U = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp hY.eigenvectorUnitary.prop
  have hY_spec : Y = U * Matrix.diagonal x * Uᴴ := by
    simpa [U, x, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
      hY.spectral_theorem
  have hY_pow (k : ℕ) : Y ^ k = U * Matrix.diagonal (fun a ↦ x a ^ k) * Uᴴ := by
    induction k with
    | zero => simp only [pow_zero, Matrix.diagonal_one, Matrix.mul_one, hU₁]
    | succ k ih =>
      rw [pow_succ, ih, hY_spec]
      calc (U * Matrix.diagonal (fun a ↦ x a ^ k) * Uᴴ) * (U * Matrix.diagonal x * Uᴴ)
          = U * (Matrix.diagonal (fun a ↦ x a ^ k) * Matrix.diagonal x) * Uᴴ := by
            simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Uᴴ U, hU₂, Matrix.one_mul]
        _ = U * Matrix.diagonal (fun a ↦ x a ^ (k + 1)) * Uᴴ := by
            rw [Matrix.diagonal_mul_diagonal]; simp only [pow_succ]
  have hM_sym k a b : M k b a = M k a b := by
    have hMh : (M k)ᴴ = M k := by
      simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, (hD k).eq,
        Matrix.mul_assoc]
    simpa [Matrix.conjTranspose_apply] using congr_fun₂ hMh a b
  have htr_pm (p' m' : ℕ) i j : (Y ^ p' * D j * Y ^ m' * D i).trace =
      ∑ a : Fin d, ∑ b : Fin d, x a ^ p' * x b ^ m' * M i a b * M j a b := by
    have hUD k : Uᴴ * D k = M k * Uᴴ := by simp only [M, Matrix.mul_assoc, hU₁, Matrix.mul_one]
    have hprod : Y ^ p' * D j * Y ^ m' * D i =
        U * (Matrix.diagonal (fun a ↦ x a ^ p') * M j *
          Matrix.diagonal (fun a ↦ x a ^ m') * M i) * Uᴴ := by
      rw [hY_pow p', hY_pow m']
      calc (U * Matrix.diagonal (fun a ↦ x a ^ p') * Uᴴ) * D j *
            (U * Matrix.diagonal (fun a ↦ x a ^ m') * Uᴴ) * D i
          = U * Matrix.diagonal (fun a ↦ x a ^ p') * M j *
              Matrix.diagonal (fun a ↦ x a ^ m') * (Uᴴ * D i) := by simp only [M, Matrix.mul_assoc]
        _ = _ := by rw [hUD i]; simp only [Matrix.mul_assoc]
    rw [hprod, Matrix.mul_assoc U, Matrix.trace_mul_comm U, Matrix.mul_assoc, hU₂, Matrix.mul_one]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hM_sym i a b]
    ring
  have hu_dot_Y i j : w i ⬝ᵥ (Y *ᵥ w j) = ∑ c : Fin d, x c * u i c * u j c := by
    have hUT : Uᵀ = Uᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial U).symm
    rw [hY_spec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hUT]
    simp only [u, dotProduct, Matrix.mulVec_diagonal]
    exact Finset.sum_congr rfl fun c _ ↦ by ring
  have htr_D i j : (D i * D j).trace = ∑ a : Fin d, ∑ b : Fin d, M i a b * M j a b := by
    rw [Matrix.trace_mul_comm]
    simpa only [pow_zero, Matrix.one_mul, Matrix.mul_one, one_mul] using htr_pm 0 0 i j
  have hu_dot i j : u i ⬝ᵥ u j = w i ⬝ᵥ w j := by
    calc u i ⬝ᵥ u j = (Uᴴ *ᵥ w i) ⬝ᵥ (Uᴴ *ᵥ w j) := rfl
      _ = w i ⬝ᵥ (U *ᵥ (Uᴴ *ᵥ w j)) := by
          rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
            ← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_conjTranspose,
            dotProduct_comm]
      _ = w i ⬝ᵥ ((U * Uᴴ) *ᵥ w j) := by rw [Matrix.mulVec_mulVec]
      _ = w i ⬝ᵥ w j := by rw [hU₁, Matrix.one_mulVec]
  let S (a b c : Fin d) : ℝ := ∑ i : Fin n, M i a b * u i c
  have hid (f : Fin d → Fin d → Fin d → ℝ) :
      (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, f a b c * S a b c ^ 2) =
        ∑ i : Fin n, ∑ j : Fin n,
          (∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
            f a b c * (M i a b * M j a b) * (u i c * u j c)) := by
    have hS2 a b c : f a b c * S a b c ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n, f a b c * (M i a b * M j a b) * (u i c * u j c) := by
      dsimp only [S]; rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    simp_rw [hS2]
    calc ∑ a, ∑ b, ∑ c, ∑ i, ∑ j, f a b c * (M i a b * M j a b) * (u i c * u j c)
        = ∑ a, ∑ b, ∑ i, ∑ c, ∑ j, f a b c * (M i a b * M j a b) * (u i c * u j c) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ a, ∑ i, ∑ b, ∑ c, ∑ j, f a b c * (M i a b * M j a b) * (u i c * u j c) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ b, ∑ c, ∑ j, f a b c * (M i a b * M j a b) * (u i c * u j c) :=
          Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ b, ∑ j, ∑ c, f a b c * (M i a b * M j a b) * (u i c * u j c) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ a, ∑ j, ∑ b, ∑ c, f a b c * (M i a b * M j a b) * (u i c * u j c) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i, ∑ j, ∑ a, ∑ b, ∑ c, f a b c * (M i a b * M j a b) * (u i c * u j c) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  have hlhs : (∑ i : Fin n, ∑ j : Fin n,
      (Y ^ p * D j * Y ^ m * D i).trace * (w i ⬝ᵥ (Y *ᵥ w j))) =
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, (x a ^ p * x b ^ m * x c) * S a b c ^ 2 := by
    rw [hid]; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [htr_pm p m, hu_dot_Y, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
  have hrhs : (∑ i : Fin n, ∑ j : Fin n, (D i * D j).trace * (w i ⬝ᵥ w j)) =
      ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, S a b c ^ 2 := by
    calc (∑ i : Fin n, ∑ j : Fin n, (D i * D j).trace * (w i ⬝ᵥ w j))
        = ∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d,
            (1 : ℝ) * (M i a b * M j a b) * (u i c * u j c) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← hu_dot, htr_D, dotProduct, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ ↦ by ring
      _ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, (1 : ℝ) * S a b c ^ 2 := (hid (fun _ _ _ ↦ 1)).symm
      _ = ∑ a : Fin d, ∑ b : Fin d, ∑ c : Fin d, S a b c ^ 2 := by simp only [one_mul]
  rw [hlhs, hrhs, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ ↦ ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg (S a b c))]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [abs_mul, abs_mul, abs_pow, abs_pow]
  calc |x a| ^ p * |x b| ^ m * |x c|
      ≤ ‖Y‖ ^ p * ‖Y‖ ^ m * ‖Y‖ := mul_le_mul (mul_le_mul
          (pow_le_pow_left₀ (abs_nonneg _) (abs_eigenvalue_le_l2_opNorm hY a) p)
          (pow_le_pow_left₀ (abs_nonneg _) (abs_eigenvalue_le_l2_opNorm hY b) m)
          (pow_nonneg (abs_nonneg _) m) (pow_nonneg (norm_nonneg Y) p))
          (abs_eigenvalue_le_l2_opNorm hY c) (abs_nonneg _) (by positivity)
    _ = ‖Y‖ ^ (1 + p + m) := by rw [pow_add, pow_add, pow_one]; ring

end Papers.arxiv_2609_16100
