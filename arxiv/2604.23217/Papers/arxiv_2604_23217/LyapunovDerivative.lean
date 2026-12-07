module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gootzen and Michelle S. Chong,
   "Secure estimator design for Lur'e-type systems with nonuniformly and synchronously sampled
   measurements under attacks [extended version]", arXiv:2604.23217 (v1),
   https://arxiv.org/abs/2604.23217. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2604_23217.CombinedLmiSchur
public import PaperLib.Analysis.Matrix.HermitianInverse
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Papers.arxiv_2604_23217.LureSystem
import PaperLib.Analysis.ODE.ControlBarrier
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Impulsive Lyapunov-Krasovskii Functional and Flow Derivative Bounds

This module formalizes the finite-dimensional impulsive Lyapunov-Krasovskii functional
$U(\xi, \tau) = V_1(\tilde{z}) + V_2(\xi, \tau) + V_3(\xi, \tau)$ of Appendix A
(`main-v1.tex:615-914`) in Gootzen and Chong (2026) (`arXiv:2604.23217v1`) for
general finite index types `(ι, μ)`:

- **Quadratic form calculus**: `Papers.«arxiv-2604.23217».quadForm`,
  `Papers.«arxiv-2604.23217».hasDerivWithinAt_quadForm`, and spectral upper/lower bounds.
- **Sector-ratio `Q₁–Q₇` algebraic reductions and $\varepsilon$-split integral inequality**:
  `Papers.«arxiv-2604.23217».augVec`, `Papers.«arxiv-2604.23217».quadForm_q1Mat`,
  `Papers.«arxiv-2604.23217».quadForm_q2Mat_le`,
  `Papers.«arxiv-2604.23217».quadForm_q3Mat`, `Papers.«arxiv-2604.23217».quadForm_q5Mat`,
  `Papers.«arxiv-2604.23217».quadForm_q6Mat`, `Papers.«arxiv-2604.23217».quadForm_q7Mat`,
  and `Papers.«arxiv-2604.23217».integral_trick_V2_le`.
- **Epoch Lyapunov functional**: `Papers.«arxiv-2604.23217».lyapV1`,
  `Papers.«arxiv-2604.23217».lyapV2Epoch`, `Papers.«arxiv-2604.23217».lyapV3Epoch`,
  `Papers.«arxiv-2604.23217».lyapUEpoch`, jump non-increase
  `Papers.«arxiv-2604.23217».lyapUEpoch_jump_le`, right-derivative dissipation
  `Papers.«arxiv-2604.23217».lyapUEpoch_hasDerivWithinAt_and_bound`, and single-epoch affine
  exponential comparison `Papers.«arxiv-2604.23217».lyapUEpoch_le_affine_exp_Icc`.

## Main declarations

- `Papers.«arxiv-2604.23217».quadForm`, `Papers.«arxiv-2604.23217».augVec`,
  `Papers.«arxiv-2604.23217».lyapV1`, `Papers.«arxiv-2604.23217».lyapV2Epoch`,
  `Papers.«arxiv-2604.23217».lyapV3Epoch`, `Papers.«arxiv-2604.23217».lyapUEpoch`.
- `Papers.«arxiv-2604.23217».lyapUEpoch_le_affine_exp_Icc`.

## Source correspondence

- `main-v1.tex`, Appendix A (Eqs. `(22)`–`(34)`).
- Proves the `Q₂` bound directly from Eq. `(26)` via `quadForm_q2Mat_le` and handles `V₂`
  via the `(1 - ε)`-split integral inequality (`integral_trick_V2_le` and
  `exists_eps_kappa_convex_neg_combined`) without invoking the global `U(ξ, τ) ≤ ā_U |ξ|²` bound.
-/

public section

open Filter Matrix MeasureTheory Set WithLp
open scoped Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2604_23217

/-! ### 1. Quadratic Form Calculus and Spectral Bounds -/

section QuadraticForms

variable {ι : Type*} [Fintype ι]

/-- Real quadratic form `vᵀ M v` on `EuclideanSpace ℝ ι`. -/
@[expose] def quadForm (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) : ℝ :=
  ofLp v ⬝ᵥ (M *ᵥ ofLp v)

lemma quadForm_def (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    quadForm M v = ofLp v ⬝ᵥ (M *ᵥ ofLp v) := rfl

lemma quadForm_eq_inner [DecidableEq ι] (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    quadForm M v = ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) M v⟫_ℝ :=
  (Matrix.inner_toEuclideanCLM M v v).symm

lemma quadForm_neg (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    quadForm (-M) v = -quadForm M v := by
  simp only [quadForm_def, Matrix.neg_mulVec, dotProduct_neg]

lemma quadForm_pos_nonneg {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (v : EuclideanSpace ℝ ι) :
    0 ≤ quadForm M v := by
  simpa only [quadForm_def, star_trivial] using hM.dotProduct_mulVec_nonneg (ofLp v)

lemma minEigenvalue_mul_norm_sq_le_quadForm [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (v : EuclideanSpace ℝ ι) :
    hM.minEigenvalue * ‖v‖ ^ 2 ≤ quadForm M v := by
  rw [quadForm_eq_inner]
  change hM.minEigenvalue * ‖v‖ ^ 2 ≤ ⟪v, Matrix.toEuclideanLin M v⟫_ℝ
  simpa only [RCLike.re_to_real] using hM.minEigenvalue_mul_norm_sq_le_re_inner v

lemma quadForm_le_maxEigenvalue_mul_norm_sq [DecidableEq ι] [Nonempty ι] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (v : EuclideanSpace ℝ ι) :
    quadForm M v ≤ hM.maxEigenvalue * ‖v‖ ^ 2 := by
  rw [quadForm_eq_inner]
  change ⟪v, Matrix.toEuclideanLin M v⟫_ℝ ≤ hM.maxEigenvalue * ‖v‖ ^ 2
  simpa only [RCLike.re_to_real] using hM.re_inner_le_maxEigenvalue_mul_norm_sq v

private lemma norm_toEuclideanLin_le_opNorm {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (M : Matrix m n ℝ) (v : EuclideanSpace ℝ n) :
    ‖Matrix.toEuclideanLin M v‖ ≤ ‖M‖ * ‖v‖ :=
  Matrix.l2_opNorm_mulVec M v

/-- Right-hand derivative of `r ↦ (f r)ᵀ M (f r)` along `(Ici s)` when `M` is symmetric. -/
theorem hasDerivWithinAt_quadForm {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    {f : ℝ → EuclideanSpace ℝ ι} {f' : EuclideanSpace ℝ ι} {s : ℝ}
    (hf : HasDerivWithinAt f f' (Ici s) s) :
    HasDerivWithinAt (fun r ↦ quadForm M (f r))
      (2 * (ofLp (f s) ⬝ᵥ (M *ᵥ ofLp f'))) (Ici s) s := by
  classical
  have hclm : HasDerivWithinAt (fun r ↦ Matrix.toEuclideanCLM (𝕜 := ℝ) M (f r))
      (Matrix.toEuclideanCLM (𝕜 := ℝ) M f') (Ici s) s :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M).hasFDerivAt.comp_hasDerivWithinAt s hf
  have hinner := HasDerivWithinAt.inner ℝ hf hclm
  have heq : (fun r ↦ ⟪f r, Matrix.toEuclideanCLM (𝕜 := ℝ) M (f r)⟫_ℝ) =
      (fun r ↦ quadForm M (f r)) := by
    ext r; exact (quadForm_eq_inner M (f r)).symm
  rw [heq] at hinner
  refine hinner.congr_deriv ?_
  have h1 : ⟪f s, Matrix.toEuclideanCLM (𝕜 := ℝ) M f'⟫_ℝ = ofLp (f s) ⬝ᵥ (M *ᵥ ofLp f') :=
    Matrix.inner_toEuclideanCLM M (f s) f'
  have h2 : ⟪f', Matrix.toEuclideanCLM (𝕜 := ℝ) M (f s)⟫_ℝ = ofLp (f s) ⬝ᵥ (M *ᵥ ofLp f') := by
    rw [Matrix.inner_toEuclideanCLM M f' (f s), dotProduct_mulVec, dotProduct_comm]
    have hMt : Mᵀ = M := hM.eq
    rw [← Matrix.mulVec_transpose]
    simp [hMt]
  linarith

end QuadraticForms

/-! ### 2. Augmented State Vector `X` and `Q₁–Q₇` Quadratic Identities -/

section AugmentedQuadratic

/-- Six-block stacked vector `X = (z, e, ec, ekc, bd, bw)` in `EuclideanSpace ℝ (Fin 6 × ι)`. -/
@[expose] def augVec {ι : Type*} (z e ec ekc bd bw : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ (Fin 6 × ι) :=
  toLp 2 fun (a, i) ↦ match a with
    | 0 => z i
    | 1 => e i
    | 2 => ec i
    | 3 => ekc i
    | 4 => bd i
    | 5 => bw i

@[simp] lemma augVec_0 {ι : Type*} (z e ec ekc bd bw : EuclideanSpace ℝ ι) (i : ι) :
    augVec z e ec ekc bd bw (0, i) = z i := rfl
@[simp] lemma augVec_1 {ι : Type*} (z e ec ekc bd bw : EuclideanSpace ℝ ι) (i : ι) :
    augVec z e ec ekc bd bw (1, i) = e i := rfl
@[simp] lemma augVec_2 {ι : Type*} (z e ec ekc bd bw : EuclideanSpace ℝ ι) (i : ι) :
    augVec z e ec ekc bd bw (2, i) = ec i := rfl
@[simp] lemma augVec_3 {ι : Type*} (z e ec ekc bd bw : EuclideanSpace ℝ ι) (i : ι) :
    augVec z e ec ekc bd bw (3, i) = ekc i := rfl
@[simp] lemma augVec_4 {ι : Type*} (z e ec ekc bd bw : EuclideanSpace ℝ ι) (i : ι) :
    augVec z e ec ekc bd bw (4, i) = bd i := rfl
@[simp] lemma augVec_5 {ι : Type*} (z e ec ekc bd bw : EuclideanSpace ℝ ι) (i : ι) :
    augVec z e ec ekc bd bw (5, i) = bw i := rfl

variable {ι μ : Type*} [Fintype ι] [Fintype μ]

omit [Fintype μ] in
lemma norm_sq_ge_augVec (z e ec ekc bd bw : EuclideanSpace ℝ ι) :
    ‖z‖ ^ 2 + ‖e‖ ^ 2 ≤ ‖augVec z e ec ekc bd bw‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
    Fintype.sum_prod_type, Fin.sum_univ_six]
  simp only [augVec_0, augVec_1, augVec_2, augVec_3, augVec_4, augVec_5]
  have hnn : ∀ w : EuclideanSpace ℝ ι, 0 ≤ ∑ i : ι, ‖w i‖ ^ 2 := fun _ ↦
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith [hnn ec, hnn ekc, hnn bd, hnn bw]

omit [Fintype μ] in
private lemma dotProduct_vec_mul_left (u v : ι → ℝ) (M : Matrix ι ι ℝ) (hM : Mᵀ = M) :
    v ⬝ᵥ (M *ᵥ u) = u ⬝ᵥ (M *ᵥ v) := by
  rw [dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hM]

omit [Fintype μ] in
private lemma dotProduct_transpose_mulVec {m : Type*} [Fintype m]
    (u : ι → ℝ) (M : Matrix m ι ℝ) (v : m → ℝ) :
    u ⬝ᵥ (Mᵀ *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
  rw [dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, Matrix.transpose_transpose]

private lemma quadForm_blockMat_augVec (M : Fin 6 → Fin 6 → Matrix ι ι ℝ)
    (z e ec ekc bd bw : EuclideanSpace ℝ ι) :
    quadForm (blockMat M) (augVec z e ec ekc bd bw) =
      ∑ a : Fin 6, ∑ b : Fin 6,
        (fun i ↦ augVec z e ec ekc bd bw (a, i)) ⬝ᵥ
          (M a b *ᵥ fun j ↦ augVec z e ec ekc bd bw (b, j)) :=
  dotProduct_blockMat_mulVec M _ _

theorem quadForm_q1Mat {A B P1 : Matrix ι ι ℝ} {CStar : Matrix μ ι ℝ}
    {L : Matrix ι μ ℝ} (hP1 : P1.IsHermitian) (z e ec ekc bd bw : EuclideanSpace ℝ ι) :
    quadForm (q1Mat A B CStar L P1) (augVec z e ec ekc bd bw) =
      2 * (ofLp z ⬝ᵥ (P1 *ᵥ (A *ᵥ ofLp z + (L * CStar) *ᵥ ofLp e +
        B *ᵥ ofLp ec + B *ᵥ ofLp ekc + ofLp bd + ofLp bw))) := by
  have hP1t : P1ᵀ = P1 := hP1.eq
  have heta : ∀ w : EuclideanSpace ℝ ι, (fun j ↦ ofLp w j) = ofLp w := fun _ ↦ rfl
  rw [q1Mat_def, quadForm_blockMat_augVec]
  simp only [Fin.sum_univ_six, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, augVec_0, augVec_1, augVec_2, augVec_3, augVec_4, augVec_5,
    Matrix.zero_mulVec, dotProduct_zero, add_zero, heta]
  have h00 : ofLp z ⬝ᵥ ((P1 * A + Aᵀ * P1) *ᵥ ofLp z) =
      2 * (ofLp z ⬝ᵥ (P1 *ᵥ (A *ᵥ ofLp z))) := by
    have h2 : ofLp z ⬝ᵥ (Aᵀ *ᵥ (P1 *ᵥ ofLp z)) = ofLp z ⬝ᵥ (P1 *ᵥ (A *ᵥ ofLp z)) := by
      rw [dotProduct_transpose_mulVec, dotProduct_comm,
        dotProduct_vec_mul_left (A *ᵥ ofLp z) (ofLp z) P1 hP1t]
    rw [Matrix.add_mulVec, dotProduct_add, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h2]
    ring
  have h10 : ofLp e ⬝ᵥ ((CStarᵀ * (Lᵀ * P1)) *ᵥ ofLp z) =
      ofLp z ⬝ᵥ (P1 *ᵥ ((L * CStar) *ᵥ ofLp e)) := by
    rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
      dotProduct_transpose_mulVec (ofLp e) (L * CStar) (P1 *ᵥ ofLp z), dotProduct_comm,
      dotProduct_vec_mul_left ((L * CStar) *ᵥ ofLp e) (ofLp z) P1 hP1t]
  have h20 : ofLp ec ⬝ᵥ ((Bᵀ * P1) *ᵥ ofLp z) = ofLp z ⬝ᵥ (P1 *ᵥ (B *ᵥ ofLp ec)) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec (ofLp ec) B (P1 *ᵥ ofLp z),
      dotProduct_comm, dotProduct_vec_mul_left (B *ᵥ ofLp ec) (ofLp z) P1 hP1t]
  have h30 : ofLp ekc ⬝ᵥ ((Bᵀ * P1) *ᵥ ofLp z) = ofLp z ⬝ᵥ (P1 *ᵥ (B *ᵥ ofLp ekc)) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec (ofLp ekc) B (P1 *ᵥ ofLp z),
      dotProduct_comm, dotProduct_vec_mul_left (B *ᵥ ofLp ekc) (ofLp z) P1 hP1t]
  have h40 : ofLp bd ⬝ᵥ (P1 *ᵥ ofLp z) = ofLp z ⬝ᵥ (P1 *ᵥ ofLp bd) :=
    dotProduct_vec_mul_left _ _ P1 hP1t
  have h50 : ofLp bw ⬝ᵥ (P1 *ᵥ ofLp z) = ofLp z ⬝ᵥ (P1 *ᵥ ofLp bw) :=
    dotProduct_vec_mul_left _ _ P1 hP1t
  simp only [Matrix.mul_assoc]
  rw [h00, h10, h20, h30, h40, h50]
  simp only [Matrix.mulVec_add, dotProduct_add, ← Matrix.mulVec_mulVec]
  ring

private lemma quad_diag_sector_nonneg [DecidableEq ι] {u ζ ε : ι → ℝ}
    (hu : ∀ i, 0 < u i) (hζ : ∀ i, 0 < ζ i) (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ ζ i) (y : ι → ℝ) :
    2 * (y ⬝ᵥ ((Matrix.diagonal u * Matrix.diagonal ε) *ᵥ y)) -
      2 * ((Matrix.diagonal ε *ᵥ y) ⬝ᵥ
        ((Matrix.diagonal u * (Matrix.diagonal ζ)⁻¹) *ᵥ (Matrix.diagonal ε *ᵥ y))) ≥ 0 := by
  have hinv := diagonal_inv_of_pos hζ
  simp only [hinv, diagonal_mul_diagonal, mulVec_diagonal, dotProduct]
  rw [← mul_sub]
  refine mul_nonneg (by norm_num) ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hzi : 0 < ζ i := hζ i
  have hui : 0 ≤ u i := (hu i).le
  have h0 : 0 ≤ ε i := (hε i).1
  have hle : ε i ≤ ζ i := (hε i).2
  have hterm : y i * (u i * ε i * y i) - ε i * y i * (u i * (ζ i)⁻¹ * (ε i * y i)) =
      u i * ε i * (1 - ε i / ζ i) * (y i) ^ 2 := by
    field_simp [hzi.ne']
  rw [hterm]
  have h1 : 0 ≤ 1 - ε i / ζ i := sub_nonneg.mpr ((div_le_one hzi).mpr hle)
  exact mul_nonneg (mul_nonneg (mul_nonneg hui h0) h1) (sq_nonneg _)

private lemma diag_cross_le [DecidableEq ι] {u ε : ι → ℝ}
    (hu : ∀ i, 0 ≤ u i) (hε : ∀ i, 0 ≤ ε i) (a b : ι → ℝ) :
    -(2 * (a ⬝ᵥ ((Matrix.diagonal u * Matrix.diagonal ε) *ᵥ b))) ≤
      a ⬝ᵥ ((Matrix.diagonal u * Matrix.diagonal ε) *ᵥ a) +
        b ⬝ᵥ ((Matrix.diagonal u * Matrix.diagonal ε) *ᵥ b) := by
  simp only [diagonal_mul_diagonal, mulVec_diagonal, dotProduct, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  rw [← sub_nonneg, sub_neg_eq_add, ← Finset.sum_add_distrib]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hsq : 0 ≤ u i * ε i * (a i + b i) ^ 2 :=
    mul_nonneg (mul_nonneg (hu i) (hε i)) (sq_nonneg _)
  linarith [hsq]

/-- Bound Eq. `(30)` (`main-v1.tex:746`): evaluates `Xᵀ Q₂ X` at `ec = E C z`,
`ekc = E K CStar e` and uses componentwise sector monotonicity and Young's inequality to
eliminate cross terms in `e` and bound the `δ = z - e` term by
`‖U * EBar‖ * ‖K * CStar‖² * ‖z - e‖²`. -/
theorem quadForm_q2Mat_le [DecidableEq ι] {C : Matrix ι ι ℝ} {CStar : Matrix μ ι ℝ}
    {K : Matrix ι μ ℝ} {u ζ ε : ι → ℝ} {ν μd μw : ℝ}
    (hu : ∀ i, 0 < u i) (hζ : ∀ i, 0 < ζ i) (hε : ∀ i, 0 ≤ ε i ∧ ε i ≤ ζ i)
    (z e bd bw : EuclideanSpace ℝ ι) :
    let E := Matrix.diagonal ε
    let U := Matrix.diagonal u
    let EBar := Matrix.diagonal ζ
    let ec := Matrix.toEuclideanLin (E * C) z
    let ekc := Matrix.toEuclideanLin (E * K * CStar) e
    quadForm (q2Mat C EBar U CStar K ν μd μw) (augVec z e ec ekc bd bw) ≤
      -(ν * ‖z‖ ^ 2) + ‖U * EBar‖ * ‖K * CStar‖ ^ 2 * ‖z - e‖ ^ 2 +
        μd * ‖bd‖ ^ 2 + μw * ‖bw‖ ^ 2 := by
  intro E U EBar ec ekc
  have hec : ofLp ec = E *ᵥ (C *ᵥ ofLp z) := by
    simp [ec, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  have hekc : ofLp ekc = E *ᵥ ((K * CStar) *ᵥ ofLp e) := by
    simp [ekc, Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hE_t : Eᵀ = E := Matrix.diagonal_transpose ε
  have hUt : Uᵀ = U := Matrix.diagonal_transpose u
  have heta : ∀ w : EuclideanSpace ℝ ι, (fun j ↦ ofLp w j) = ofLp w := fun _ ↦ rfl
  have hnorm : ∀ w : EuclideanSpace ℝ ι, ofLp w ⬝ᵥ ofLp w = ‖w‖ ^ 2 := fun w ↦ by
    rw [EuclideanSpace.norm_sq_eq]; simp [dotProduct, Real.norm_eq_abs, sq]
  rw [q2Mat_def, quadForm_blockMat_augVec]
  simp only [Fin.sum_univ_six, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, augVec_0, augVec_1, augVec_2, augVec_3, augVec_4, augVec_5,
    Matrix.zero_mulVec, dotProduct_zero, add_zero, zero_add, heta]
  have h00 : ofLp z ⬝ᵥ (((-ν) • (1 : Matrix ι ι ℝ)) *ᵥ ofLp z) = -(ν * ‖z‖ ^ 2) := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hnorm z]; ring
  have h44 : ofLp bd ⬝ᵥ ((μd • (1 : Matrix ι ι ℝ)) *ᵥ ofLp bd) = μd * ‖bd‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hnorm bd]
  have h55 : ofLp bw ⬝ᵥ ((μw • (1 : Matrix ι ι ℝ)) *ᵥ ofLp bw) = μw * ‖bw‖ ^ 2 := by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, hnorm bw]
  have hcz : ofLp z ⬝ᵥ ((-(Cᵀ * U)) *ᵥ ofLp ec) + ofLp ec ⬝ᵥ ((-(U * C)) *ᵥ ofLp z) =
      -(2 * ((C *ᵥ ofLp z) ⬝ᵥ ((U * E) *ᵥ (C *ᵥ ofLp z)))) := by
    rw [hec, Matrix.neg_mulVec, Matrix.neg_mulVec, dotProduct_neg, dotProduct_neg]
    have h1 : ofLp z ⬝ᵥ ((Cᵀ * U) *ᵥ (E *ᵥ (C *ᵥ ofLp z))) =
        (C *ᵥ ofLp z) ⬝ᵥ ((U * E) *ᵥ (C *ᵥ ofLp z)) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec _ C, dotProduct_comm,
        ← Matrix.mulVec_mulVec]
    have h2 : (E *ᵥ (C *ᵥ ofLp z)) ⬝ᵥ ((U * C) *ᵥ ofLp z) =
        (C *ᵥ ofLp z) ⬝ᵥ ((U * E) *ᵥ (C *ᵥ ofLp z)) := by
      rw [dotProduct_comm, dotProduct_vec_mul_left _ _ E hE_t]
      congr 1
      ext i
      simp only [E, U, ← Matrix.mulVec_mulVec, mulVec_diagonal]
      ring
    rw [h1, h2]; ring
  have h22 : ofLp ec ⬝ᵥ (((2 : ℝ) • (U * EBar⁻¹)) *ᵥ ofLp ec) =
      2 * ((E *ᵥ (C *ᵥ ofLp z)) ⬝ᵥ ((U * EBar⁻¹) *ᵥ (E *ᵥ (C *ᵥ ofLp z)))) := by
    rw [hec, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h33 : ofLp ekc ⬝ᵥ (((2 : ℝ) • (U * EBar⁻¹)) *ᵥ ofLp ekc) =
      2 * ((E *ᵥ ((K * CStar) *ᵥ ofLp e)) ⬝ᵥ
        ((U * EBar⁻¹) *ᵥ (E *ᵥ ((K * CStar) *ᵥ ofLp e)))) := by
    rw [hekc, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  have h11 : ofLp e ⬝ᵥ ((-(CStarᵀ * Kᵀ * U * EBar * K * CStar)) *ᵥ ofLp e) =
      -(((K * CStar) *ᵥ ofLp e) ⬝ᵥ ((U * EBar) *ᵥ ((K * CStar) *ᵥ ofLp e))) := by
    rw [Matrix.neg_mulVec, dotProduct_neg]
    congr 1
    rw [show CStarᵀ * Kᵀ * U * EBar * K * CStar = (K * CStar)ᵀ * (U * EBar * (K * CStar)) by
      simp [Matrix.transpose_mul, Matrix.mul_assoc]]
    rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec _ (K * CStar), dotProduct_comm]
    simp only [← Matrix.mulVec_mulVec]
  have h03 : ofLp z ⬝ᵥ ((-(CStarᵀ * Kᵀ * U)) *ᵥ ofLp ekc) +
      ofLp ekc ⬝ᵥ ((-(U * K * CStar)) *ᵥ ofLp z) =
      -(2 * (((K * CStar) *ᵥ ofLp (z - e)) ⬝ᵥ ((U * E) *ᵥ ((K * CStar) *ᵥ ofLp e)))) -
        2 * (((K * CStar) *ᵥ ofLp e) ⬝ᵥ ((U * E) *ᵥ ((K * CStar) *ᵥ ofLp e))) := by
    rw [hekc, Matrix.neg_mulVec, Matrix.neg_mulVec, dotProduct_neg, dotProduct_neg]
    have h1 : ofLp z ⬝ᵥ ((CStarᵀ * Kᵀ * U) *ᵥ (E *ᵥ ((K * CStar) *ᵥ ofLp e))) =
        ((K * CStar) *ᵥ ofLp z) ⬝ᵥ ((U * E) *ᵥ ((K * CStar) *ᵥ ofLp e)) := by
      rw [show CStarᵀ * Kᵀ * U = (K * CStar)ᵀ * U by simp [Matrix.transpose_mul]]
      rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec _ (K * CStar), dotProduct_comm]
      simp only [← Matrix.mulVec_mulVec]
    have h2 : (E *ᵥ ((K * CStar) *ᵥ ofLp e)) ⬝ᵥ ((U * K * CStar) *ᵥ ofLp z) =
        ((K * CStar) *ᵥ ofLp z) ⬝ᵥ ((U * E) *ᵥ ((K * CStar) *ᵥ ofLp e)) := by
      have hU : (U * K * CStar) *ᵥ ofLp z = U *ᵥ ((K * CStar) *ᵥ ofLp z) := by
        simp only [← Matrix.mulVec_mulVec]
      rw [hU, dotProduct_vec_mul_left ((K * CStar) *ᵥ ofLp z) _ U hUt]
      simp only [← Matrix.mulVec_mulVec]
    have hsplit : (K * CStar) *ᵥ ofLp z =
        (K * CStar) *ᵥ ofLp (z - e) + (K * CStar) *ᵥ ofLp e := by
      rw [show ofLp z = ofLp (z - e) + ofLp e by ext i; simp, Matrix.mulVec_add]
    rw [h1, h2, hsplit, add_dotProduct]
    ring
  have hsec_c := quad_diag_sector_nonneg hu hζ hε (C *ᵥ ofLp z)
  have hsec_k := quad_diag_sector_nonneg hu hζ hε ((K * CStar) *ᵥ ofLp e)
  have hyoung := diag_cross_le (fun i ↦ (hu i).le) (fun i ↦ (hε i).1)
    ((K * CStar) *ᵥ ofLp (z - e)) ((K * CStar) *ᵥ ofLp e)
  have hrest :
      (((K * CStar) *ᵥ ofLp e) ⬝ᵥ ((U * E) *ᵥ ((K * CStar) *ᵥ ofLp e))) -
        (((K * CStar) *ᵥ ofLp e) ⬝ᵥ ((U * EBar) *ᵥ ((K * CStar) *ᵥ ofLp e))) ≤ 0 := by
    simp only [E, U, EBar, diagonal_mul_diagonal, mulVec_diagonal, dotProduct,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_nonpos fun i _ ↦ ?_
    have hdiff : ((K * CStar) *ᵥ ofLp e) i * (u i * ε i * ((K * CStar) *ᵥ ofLp e) i) -
        ((K * CStar) *ᵥ ofLp e) i * (u i * ζ i * ((K * CStar) *ᵥ ofLp e) i) =
        -(u i * (ζ i - ε i) * (((K * CStar) *ᵥ ofLp e) i) ^ 2) := by ring
    rw [hdiff, neg_nonpos]
    exact mul_nonneg (mul_nonneg (hu i).le (sub_nonneg.mpr (hε i).2)) (sq_nonneg _)
  have hdelta_le :
      ((K * CStar) *ᵥ ofLp (z - e)) ⬝ᵥ ((U * E) *ᵥ ((K * CStar) *ᵥ ofLp (z - e))) ≤
        ‖U * EBar‖ * ‖K * CStar‖ ^ 2 * ‖z - e‖ ^ 2 := by
    let v : EuclideanSpace ℝ ι := Matrix.toEuclideanLin (K * CStar) (z - e)
    have hv_eq : ofLp v = (K * CStar) *ᵥ ofLp (z - e) := rfl
    have hmon : ofLp v ⬝ᵥ ((U * E) *ᵥ ofLp v) ≤ ofLp v ⬝ᵥ ((U * EBar) *ᵥ ofLp v) := by
      simp only [E, U, EBar, diagonal_mul_diagonal, mulVec_diagonal, dotProduct]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have h1 : ofLp v i * (u i * ε i * ofLp v i) = u i * ε i * (ofLp v i) ^ 2 := by ring
      have h2 : ofLp v i * (u i * ζ i * ofLp v i) = u i * ζ i * (ofLp v i) ^ 2 := by ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hε i).2 (hu i).le) (sq_nonneg _)
    have hcs : ofLp v ⬝ᵥ ((U * EBar) *ᵥ ofLp v) ≤ ‖U * EBar‖ * ‖v‖ ^ 2 := by
      rw [← Matrix.inner_toEuclideanCLM]
      calc ⟪v, Matrix.toEuclideanCLM (𝕜 := ℝ) (U * EBar) v⟫_ℝ
          ≤ ‖v‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (U * EBar) v‖ := real_inner_le_norm _ _
        _ ≤ ‖v‖ * (‖U * EBar‖ * ‖v‖) := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            exact norm_toEuclideanLin_le_opNorm (U * EBar) v
        _ = ‖U * EBar‖ * ‖v‖ ^ 2 := by ring
    have hv_norm : ‖v‖ ≤ ‖K * CStar‖ * ‖z - e‖ := norm_toEuclideanLin_le_opNorm (K * CStar) (z - e)
    have hv_sq : ‖v‖ ^ 2 ≤ ‖K * CStar‖ ^ 2 * ‖z - e‖ ^ 2 := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hv_norm 2
    calc ((K * CStar) *ᵥ ofLp (z - e)) ⬝ᵥ ((U * E) *ᵥ ((K * CStar) *ᵥ ofLp (z - e)))
        = ofLp v ⬝ᵥ ((U * E) *ᵥ ofLp v) := by rw [hv_eq]
      _ ≤ ofLp v ⬝ᵥ ((U * EBar) *ᵥ ofLp v) := hmon
      _ ≤ ‖U * EBar‖ * ‖v‖ ^ 2 := hcs
      _ ≤ ‖U * EBar‖ * (‖K * CStar‖ ^ 2 * ‖z - e‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hv_sq (norm_nonneg _)
      _ = ‖U * EBar‖ * ‖K * CStar‖ ^ 2 * ‖z - e‖ ^ 2 := by ring
  rw [h00, h44, h55]
  have hsum_eq :
      -(ν * ‖z‖ ^ 2) + ofLp z ⬝ᵥ ((-(Cᵀ * U)) *ᵥ ofLp ec) +
          ofLp z ⬝ᵥ ((-(CStarᵀ * Kᵀ * U)) *ᵥ ofLp ekc) +
          ofLp e ⬝ᵥ ((-(CStarᵀ * Kᵀ * U * EBar * K * CStar)) *ᵥ ofLp e) +
          (ofLp ec ⬝ᵥ ((-(U * C)) *ᵥ ofLp z) +
            ofLp ec ⬝ᵥ (((2 : ℝ) • (U * EBar⁻¹)) *ᵥ ofLp ec)) +
          (ofLp ekc ⬝ᵥ ((-(U * K * CStar)) *ᵥ ofLp z) +
            ofLp ekc ⬝ᵥ (((2 : ℝ) • (U * EBar⁻¹)) *ᵥ ofLp ekc)) +
          μd * ‖bd‖ ^ 2 + μw * ‖bw‖ ^ 2 =
        -(ν * ‖z‖ ^ 2) +
          (ofLp z ⬝ᵥ ((-(Cᵀ * U)) *ᵥ ofLp ec) + ofLp ec ⬝ᵥ ((-(U * C)) *ᵥ ofLp z)) +
          ofLp ec ⬝ᵥ (((2 : ℝ) • (U * EBar⁻¹)) *ᵥ ofLp ec) +
          (ofLp z ⬝ᵥ ((-(CStarᵀ * Kᵀ * U)) *ᵥ ofLp ekc) +
            ofLp ekc ⬝ᵥ ((-(U * K * CStar)) *ᵥ ofLp z)) +
          ofLp ekc ⬝ᵥ (((2 : ℝ) • (U * EBar⁻¹)) *ᵥ ofLp ekc) +
          ofLp e ⬝ᵥ ((-(CStarᵀ * Kᵀ * U * EBar * K * CStar)) *ᵥ ofLp e) +
          μd * ‖bd‖ ^ 2 + μw * ‖bw‖ ^ 2 := by ring
  rw [hsum_eq, hcz, h22, h33, h11, h03]
  dsimp only [E, U, EBar] at hdelta_le ⊢
  linarith

theorem quadForm_q3Mat [DecidableEq ι] {A B P2 : Matrix ι ι ℝ} {CStar : Matrix μ ι ℝ}
    {L : Matrix ι μ ℝ} (z e ec ekc bd bw : EuclideanSpace ℝ ι) :
    quadForm (q3Mat A B CStar L P2) (augVec z e ec ekc bd bw) =
      quadForm P2 (toLp 2 (A *ᵥ ofLp z + (L * CStar) *ᵥ ofLp e +
        B *ᵥ ofLp ec + B *ᵥ ofLp ekc + ofLp bd + ofLp bw)) := by
  let Mcol : Fin 6 → Matrix ι ι ℝ := ![A, L * CStar, B, B, 1, 1]
  let w : ι → ℝ := A *ᵥ ofLp z + (L * CStar) *ᵥ ofLp e + B *ᵥ ofLp ec +
    B *ᵥ ofLp ekc + ofLp bd + ofLp bw
  have hw : w = ∑ a : Fin 6, Mcol a *ᵥ fun i ↦ augVec z e ec ekc bd bw (a, i) := by
    simp only [Fin.sum_univ_six, Fin.isValue, Mcol, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Matrix.one_mulVec, w]
    ext i
    simp [augVec]
  rw [q3Mat_def, quadForm_blockMat_augVec]
  change ∑ a : Fin 6, ∑ b : Fin 6,
      (fun i ↦ augVec z e ec ekc bd bw (a, i)) ⬝ᵥ
        (((Mcol a)ᵀ * P2 * Mcol b) *ᵥ fun j ↦ augVec z e ec ekc bd bw (b, j)) =
    w ⬝ᵥ (P2 *ᵥ w)
  have hrow (a : Fin 6) : ∑ b : Fin 6,
      (fun i ↦ augVec z e ec ekc bd bw (a, i)) ⬝ᵥ
        (((Mcol a)ᵀ * P2 * Mcol b) *ᵥ fun j ↦ augVec z e ec ekc bd bw (b, j)) =
      (Mcol a *ᵥ fun i ↦ augVec z e ec ekc bd bw (a, i)) ⬝ᵥ (P2 *ᵥ w) := by
    have hterm (b : Fin 6) :
        (fun i ↦ augVec z e ec ekc bd bw (a, i)) ⬝ᵥ
          (((Mcol a)ᵀ * P2 * Mcol b) *ᵥ fun j ↦ augVec z e ec ekc bd bw (b, j)) =
        (Mcol a *ᵥ fun i ↦ augVec z e ec ekc bd bw (a, i)) ⬝ᵥ
          (P2 *ᵥ (Mcol b *ᵥ fun j ↦ augVec z e ec ekc bd bw (b, j))) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dotProduct_transpose_mulVec _ (Mcol a), dotProduct_comm]
    simp_rw [hterm, ← dotProduct_sum, ← Matrix.mulVec_sum, ← hw]
  simp_rw [hrow, ← sum_dotProduct, ← hw]

omit [Fintype μ] in
theorem quadForm_q5Mat (N : Fin 6 → Matrix ι ι ℝ)
    (z e ec ekc bd bw : EuclideanSpace ℝ ι) :
    quadForm (q5Mat N) (augVec z e ec ekc bd bw) =
      2 * (ofLp z ⬝ᵥ (N 0 *ᵥ ofLp (z - e)) + ofLp e ⬝ᵥ (N 1 *ᵥ ofLp (z - e)) +
        ofLp ec ⬝ᵥ (N 2 *ᵥ ofLp (z - e)) + ofLp ekc ⬝ᵥ (N 3 *ᵥ ofLp (z - e)) +
        ofLp bd ⬝ᵥ (N 4 *ᵥ ofLp (z - e)) + ofLp bw ⬝ᵥ (N 5 *ᵥ ofLp (z - e))) := by
  have heta : ∀ w : EuclideanSpace ℝ ι, (fun j ↦ ofLp w j) = ofLp w := fun _ ↦ rfl
  rw [q5Mat_def, quadForm_blockMat_augVec]
  simp only [Fin.sum_univ_six, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, augVec_0, augVec_1, augVec_2, augVec_3, augVec_4, augVec_5,
    Matrix.zero_mulVec, dotProduct_zero, add_zero, heta,
    Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_neg]
  have htr : ∀ (k : Fin 6) (u v : EuclideanSpace ℝ ι),
      ofLp u ⬝ᵥ ((N k)ᵀ *ᵥ ofLp v) = ofLp v ⬝ᵥ (N k *ᵥ ofLp u) := fun k u v ↦
    dotProduct_transpose_mulVec _ (N k) _
  have hsub : ∀ (k : Fin 6) (u : EuclideanSpace ℝ ι),
      ofLp u ⬝ᵥ (N k *ᵥ ofLp (z - e)) =
        ofLp u ⬝ᵥ (N k *ᵥ ofLp z) - ofLp u ⬝ᵥ (N k *ᵥ ofLp e) := fun k u ↦ by
    rw [show ofLp (z - e) = ofLp z - ofLp e from rfl, Matrix.mulVec_sub, dotProduct_sub]
  simp_rw [htr, hsub]
  ring

omit [Fintype μ] in
theorem quadForm_q6Mat (P3 : Matrix ι ι ℝ)
    (z e ec ekc bd bw : EuclideanSpace ℝ ι) :
    quadForm (q6Mat P3) (augVec z e ec ekc bd bw) = -quadForm P3 (z - e) := by
  have heta : ∀ w : EuclideanSpace ℝ ι, (fun j ↦ ofLp w j) = ofLp w := fun _ ↦ rfl
  rw [q6Mat_def, quadForm_blockMat_augVec]
  simp only [Fin.sum_univ_six, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, augVec_0, augVec_1, Matrix.zero_mulVec, dotProduct_zero, add_zero, heta,
    Matrix.neg_mulVec, dotProduct_neg]
  rw [quadForm_def, show ofLp (z - e) = ofLp z - ofLp e from rfl, Matrix.mulVec_sub,
    dotProduct_sub, sub_dotProduct, sub_dotProduct]
  ring

theorem quadForm_q7Mat {A B P3 : Matrix ι ι ℝ} {CStar : Matrix μ ι ℝ}
    {L : Matrix ι μ ℝ} (hP3 : P3.IsHermitian) (z e ec ekc bd bw : EuclideanSpace ℝ ι) :
    quadForm (q7Mat A B CStar L P3) (augVec z e ec ekc bd bw) =
      2 * (ofLp (z - e) ⬝ᵥ (P3 *ᵥ (A *ᵥ ofLp z + (L * CStar) *ᵥ ofLp e +
        B *ᵥ ofLp ec + B *ᵥ ofLp ekc + ofLp bd + ofLp bw))) := by
  have hP3t : P3ᵀ = P3 := hP3.eq
  have heta : ∀ w : EuclideanSpace ℝ ι, (fun j ↦ ofLp w j) = ofLp w := fun _ ↦ rfl
  rw [q7Mat_def, quadForm_blockMat_augVec]
  simp only [Fin.sum_univ_six, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, augVec_0, augVec_1, augVec_2, augVec_3, augVec_4, augVec_5,
    Matrix.zero_mulVec, dotProduct_zero, add_zero, heta,
    Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.neg_mulVec,
    dotProduct_add, dotProduct_sub, dotProduct_neg]
  have hsym : ∀ u v : ι → ℝ, u ⬝ᵥ (P3 *ᵥ v) = v ⬝ᵥ (P3 *ᵥ u) :=
    fun u v ↦ dotProduct_vec_mul_left _ _ P3 hP3t
  have ha1 : ofLp z ⬝ᵥ ((Aᵀ * P3) *ᵥ ofLp z) = ofLp z ⬝ᵥ (P3 *ᵥ (A *ᵥ ofLp z)) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec _ A, dotProduct_comm, hsym]
  have ha2 : ofLp z ⬝ᵥ ((Aᵀ * P3) *ᵥ ofLp e) = ofLp e ⬝ᵥ (P3 *ᵥ (A *ᵥ ofLp z)) := by
    rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec _ A, dotProduct_comm, hsym]
  have ha3 : ofLp e ⬝ᵥ ((P3 * A) *ᵥ ofLp z) = ofLp e ⬝ᵥ (P3 *ᵥ (A *ᵥ ofLp z)) := by
    rw [← Matrix.mulVec_mulVec]
  have hl1 : ofLp e ⬝ᵥ ((CStarᵀ * Lᵀ * P3) *ᵥ ofLp z) =
      ofLp z ⬝ᵥ (P3 *ᵥ ((L * CStar) *ᵥ ofLp e)) := by
    rw [← Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
      dotProduct_transpose_mulVec _ (L * CStar), dotProduct_comm, hsym]
  have hl2 : ofLp e ⬝ᵥ ((CStarᵀ * Lᵀ * P3) *ᵥ ofLp e) =
      ofLp e ⬝ᵥ (P3 *ᵥ ((L * CStar) *ᵥ ofLp e)) := by
    rw [← Matrix.transpose_mul, ← Matrix.mulVec_mulVec,
      dotProduct_transpose_mulVec _ (L * CStar), dotProduct_comm, hsym]
  have hb : ∀ u : EuclideanSpace ℝ ι,
      ofLp u ⬝ᵥ ((Bᵀ * P3) *ᵥ ofLp z) = ofLp z ⬝ᵥ (P3 *ᵥ (B *ᵥ ofLp u)) ∧
      ofLp u ⬝ᵥ ((Bᵀ * P3) *ᵥ ofLp e) = ofLp e ⬝ᵥ (P3 *ᵥ (B *ᵥ ofLp u)) := fun u ↦
    ⟨by rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec _ B, dotProduct_comm, hsym],
     by rw [← Matrix.mulVec_mulVec, dotProduct_transpose_mulVec _ B, dotProduct_comm, hsym]⟩
  have hz : ∀ u : EuclideanSpace ℝ ι, ofLp u ⬝ᵥ (P3 *ᵥ ofLp z) = ofLp z ⬝ᵥ (P3 *ᵥ ofLp u) :=
    fun u ↦ hsym _ _
  have he : ∀ u : EuclideanSpace ℝ ι, ofLp u ⬝ᵥ (P3 *ᵥ ofLp e) = ofLp e ⬝ᵥ (P3 *ᵥ ofLp u) :=
    fun u ↦ hsym _ _
  simp only [Matrix.mul_assoc] at hl1 hl2 ⊢
  have hl1' : ofLp e ⬝ᵥ ((CStarᵀ * (Lᵀ * P3)) *ᵥ ofLp z) =
      ofLp z ⬝ᵥ (P3 *ᵥ ((L * CStar) *ᵥ ofLp e)) := by
    simpa only [Matrix.mul_assoc] using hl1
  have hl2' : ofLp e ⬝ᵥ ((CStarᵀ * (Lᵀ * P3)) *ᵥ ofLp e) =
      ofLp e ⬝ᵥ (P3 *ᵥ ((L * CStar) *ᵥ ofLp e)) := by
    simpa only [Matrix.mul_assoc] using hl2
  rw [ha1, ha2, ha3, hl1', hl2', (hb ec).1, (hb ec).2, (hb ekc).1, (hb ekc).2,
    hz bd, he bd, hz bw, he bw]
  simp only [← Matrix.mulVec_mulVec, show ofLp (z - e) = ofLp z - ofLp e from rfl,
    sub_dotProduct, Matrix.mulVec_add, dotProduct_add]
  ring

omit [Fintype μ] in
/-- Perturbed integral trick (Eq. `(33)`, `main-v1.tex:767`, with `(1 - ε)` splitting):
`0 ≤ (1 - ε) ∫_{a}^{s} z'(r)ᵀ P₂ z'(r) dr + Xᵀ Q₅(N) X + ((s - a) / (1 - ε)) Xᵀ Q₄(P₂, N) X`. -/
theorem integral_trick_V2_le [DecidableEq ι] {P2 : Matrix ι ι ℝ} (hP2 : P2.PosDef)
    (N : Fin 6 → Matrix ι ι ℝ) {ε a s : ℝ} (hε : ε ∈ Ioo (0 : ℝ) 1) (has : a ≤ s)
    {z z' : ℝ → EuclideanSpace ℝ ι} (hz' : ContinuousOn z' (Icc a s))
    (hint : ∫ r in a..s, z' r = z s - z a) (ec ekc bd bw : EuclideanSpace ℝ ι) :
    let v := augVec (z s) (z a) ec ekc bd bw
    0 ≤ (1 - ε) * (∫ r in a..s, quadForm P2 (z' r)) +
      quadForm (q5Mat N) v + ((s - a) / (1 - ε)) * quadForm (q4Mat P2 N) v := by
  intro v
  have h1mε : 0 < 1 - ε := sub_pos.mpr hε.2
  have hsq_pos : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr h1mε
  let vecs : Fin 6 → EuclideanSpace ℝ ι := ![z s, z a, ec, ekc, bd, bw]
  let u : ι → ℝ := ∑ k : Fin 6, (N k)ᵀ *ᵥ ofLp (vecs k)
  let c : ι → ℝ := P2⁻¹ *ᵥ u
  have hP2_det : IsUnit P2.det := IsUnit.mk0 P2.det hP2.det_pos.ne'
  have hP2_mul_inv : P2 * P2⁻¹ = 1 := Matrix.mul_nonsing_inv P2 hP2_det
  have hP2t : P2ᵀ = P2 := hP2.1.eq
  have hP2c : P2 *ᵥ c = u := by simp [c, Matrix.mulVec_mulVec, hP2_mul_inv]
  let integrand : ℝ → ℝ := fun r ↦
    (Real.sqrt (1 - ε) • ofLp (z' r) + (Real.sqrt (1 - ε))⁻¹ • c) ⬝ᵥ
      (P2 *ᵥ (Real.sqrt (1 - ε) • ofLp (z' r) + (Real.sqrt (1 - ε))⁻¹ • c))
  have h_nn : ∀ r ∈ Icc a s, 0 ≤ integrand r := fun r _ ↦ by
    simpa only [integrand, star_trivial] using
      hP2.posSemidef.dotProduct_mulVec_nonneg
        (Real.sqrt (1 - ε) • ofLp (z' r) + (Real.sqrt (1 - ε))⁻¹ • c)
  have hint_pos : 0 ≤ ∫ r in a..s, integrand r := intervalIntegral.integral_nonneg has h_nn
  have heq : ∀ r : ℝ, integrand r =
      (1 - ε) * quadForm P2 (z' r) + 2 * (u ⬝ᵥ ofLp (z' r)) + (1 - ε)⁻¹ * (u ⬝ᵥ c) := fun r ↦ by
    have hcross1 : ofLp (z' r) ⬝ᵥ (P2 *ᵥ c) = u ⬝ᵥ ofLp (z' r) := by
      rw [hP2c, dotProduct_comm]
    have hcross2 : c ⬝ᵥ (P2 *ᵥ ofLp (z' r)) = u ⬝ᵥ ofLp (z' r) := by
      rw [dotProduct_vec_mul_left _ _ P2 hP2t, hP2c, dotProduct_comm]
    have hcc : c ⬝ᵥ (P2 *ᵥ c) = u ⬝ᵥ c := by rw [hP2c, dotProduct_comm]
    have hsq1 : Real.sqrt (1 - ε) * Real.sqrt (1 - ε) = 1 - ε := Real.mul_self_sqrt h1mε.le
    have hsq2 : Real.sqrt (1 - ε) * (Real.sqrt (1 - ε))⁻¹ = 1 :=
      mul_inv_cancel₀ hsq_pos.ne'
    have hsq3 : (Real.sqrt (1 - ε))⁻¹ * Real.sqrt (1 - ε) = 1 :=
      inv_mul_cancel₀ hsq_pos.ne'
    have hsq4 : (Real.sqrt (1 - ε))⁻¹ * (Real.sqrt (1 - ε))⁻¹ = (1 - ε)⁻¹ := by
      rw [← mul_inv, hsq1]
    have hexp :
        (Real.sqrt (1 - ε) • ofLp (z' r) + (Real.sqrt (1 - ε))⁻¹ • c) ⬝ᵥ
          (P2 *ᵥ (Real.sqrt (1 - ε) • ofLp (z' r) + (Real.sqrt (1 - ε))⁻¹ • c)) =
        (Real.sqrt (1 - ε) * Real.sqrt (1 - ε)) * (ofLp (z' r) ⬝ᵥ (P2 *ᵥ ofLp (z' r))) +
          (Real.sqrt (1 - ε) * (Real.sqrt (1 - ε))⁻¹ +
            (Real.sqrt (1 - ε))⁻¹ * Real.sqrt (1 - ε)) * (u ⬝ᵥ ofLp (z' r)) +
          ((Real.sqrt (1 - ε))⁻¹ * (Real.sqrt (1 - ε))⁻¹) * (u ⬝ᵥ c) := by
      simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
        dotProduct_smul, smul_dotProduct, smul_eq_mul]
      rw [hcross1, hcross2, hcc]
      ring
    rw [show integrand r = _ from hexp, hsq1, hsq2, hsq3, hsq4, quadForm_def]
    ring
  have hq_cont : ContinuousOn (fun r ↦ quadForm P2 (z' r)) (Icc a s) := by
    have hfun : (fun r ↦ quadForm P2 (z' r)) =
        fun r ↦ ⟪z' r, Matrix.toEuclideanCLM (𝕜 := ℝ) P2 (z' r)⟫_ℝ := by
      ext r; exact quadForm_eq_inner P2 (z' r)
    rw [hfun]
    exact hz'.inner ((Matrix.toEuclideanCLM (𝕜 := ℝ) P2).continuous.comp_continuousOn hz')
  have hu_cont : ContinuousOn (fun r ↦ u ⬝ᵥ ofLp (z' r)) (Icc a s) := by
    have hfun : (fun r ↦ u ⬝ᵥ ofLp (z' r)) = fun r ↦ ⟪toLp 2 u, z' r⟫_ℝ := by
      ext r; simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rw [hfun]
    exact continuousOn_const.inner hz'
  have hi_q : IntervalIntegrable (fun r ↦ quadForm P2 (z' r)) volume a s :=
    hq_cont.intervalIntegrable_of_Icc has
  have hi_u : IntervalIntegrable (fun r ↦ u ⬝ᵥ ofLp (z' r)) volume a s :=
    hu_cont.intervalIntegrable_of_Icc has
  have hi_z : IntervalIntegrable z' volume a s := hz'.intervalIntegrable_of_Icc has
  have hi_c : IntervalIntegrable (fun _ : ℝ ↦ (1 - ε)⁻¹ * (u ⬝ᵥ c)) volume a s :=
    intervalIntegrable_const
  have hint_expand : ∫ r in a..s, integrand r =
      (1 - ε) * (∫ r in a..s, quadForm P2 (z' r)) +
        2 * (∫ r in a..s, u ⬝ᵥ ofLp (z' r)) +
        (s - a) * (1 - ε)⁻¹ * (u ⬝ᵥ c) := by
    simp_rw [heq]
    rw [intervalIntegral.integral_add ((hi_q.const_mul (1 - ε)).add (hi_u.const_mul 2)) hi_c,
      intervalIntegral.integral_add (hi_q.const_mul (1 - ε)) (hi_u.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    ring
  have hpull : ∫ r in a..s, u ⬝ᵥ ofLp (z' r) = u ⬝ᵥ ofLp (z s - z a) := by
    let linU : EuclideanSpace ℝ ι →L[ℝ] ℝ := innerSL ℝ (toLp 2 u)
    have hlin_eq : ∀ w : EuclideanSpace ℝ ι, linU w = u ⬝ᵥ ofLp w := fun w ↦ by
      simp [linU, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    have hcom : ∫ r in a..s, linU (z' r) = linU (∫ r in a..s, z' r) :=
      linU.intervalIntegral_comp_comm hi_z
    simpa only [hlin_eq, hint] using hcom
  have hq5_eq : 2 * (u ⬝ᵥ ofLp (z s - z a)) = quadForm (q5Mat N) v := by
    rw [quadForm_q5Mat]
    have hu_expand : u ⬝ᵥ ofLp (z s - z a) =
        ∑ k : Fin 6, ofLp (vecs k) ⬝ᵥ (N k *ᵥ ofLp (z s - z a)) := by
      simp only [u, sum_dotProduct]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [dotProduct_comm, dotProduct_transpose_mulVec _ (N k)]
    rw [hu_expand, Fin.sum_univ_six]
    simp only [Fin.isValue, vecs, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hq4_eq : u ⬝ᵥ c = quadForm (q4Mat P2 N) v := by
    dsimp only [v]
    rw [q4Mat_def, quadForm_blockMat_augVec]
    have hv_eq : ∀ k : Fin 6,
        (fun i ↦ augVec (z s) (z a) ec ekc bd bw (k, i)) = ofLp (vecs k) := fun k ↦ by
      fin_cases k <;> rfl
    simp_rw [hv_eq]
    have hu_c : u ⬝ᵥ c = ∑ a_1 : Fin 6, ∑ b : Fin 6,
        ((N a_1)ᵀ *ᵥ ofLp (vecs a_1)) ⬝ᵥ (P2⁻¹ *ᵥ ((N b)ᵀ *ᵥ ofLp (vecs b))) := by
      simp only [c, u, Matrix.mulVec_sum, sum_dotProduct, dotProduct_sum]
      exact Finset.sum_comm
    rw [hu_c]
    refine Finset.sum_congr rfl fun a_1 _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [dotProduct_comm, dotProduct_transpose_mulVec _ (N a_1), ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec]
  rw [hint_expand, hpull, hq5_eq, hq4_eq] at hint_pos
  rw [div_eq_mul_inv]
  linarith

end AugmentedQuadratic

/-! ### 3. Epoch Lyapunov Functional and Single-Epoch Affine Exponential Comparison -/

section EpochLyapunov

variable {ι : Type*} [Fintype ι]

/-- Quadratic Lyapunov component $V_1(\tilde{z}) = \tilde{z}^T P_1 \tilde{z}$. -/
def lyapV1 (P1 : Matrix ι ι ℝ) (z : ℝ → EuclideanSpace ℝ ι) (s : ℝ) : ℝ :=
  quadForm P1 (z s)

/-- Integral Lyapunov-Krasovskii component $V_2$ on epoch $[a, \cdot)$ with upper bound `Tmax`. -/
noncomputable def lyapV2Epoch (P2 : Matrix ι ι ℝ) (z' : ℝ → EuclideanSpace ℝ ι)
    (Tmax a s : ℝ) : ℝ :=
  ∫ r in a..s, (Tmax - s + r) * quadForm P2 (z' r)

/-- Sample-and-hold quadratic component $V_3$ on epoch $[a, \cdot)$ with upper bound `Tmax`. -/
def lyapV3Epoch (P3 : Matrix ι ι ℝ) (z : ℝ → EuclideanSpace ℝ ι)
    (Tmax a s : ℝ) : ℝ :=
  (Tmax - (s - a)) * quadForm P3 (z s - z a)

/-- Epoch Lyapunov-Krasovskii functional $U_a(s) = V_1(s) + V_2(a, s) + V_3(a, s)$. -/
noncomputable def lyapUEpoch (P1 P2 P3 : Matrix ι ι ℝ) (z z' : ℝ → EuclideanSpace ℝ ι)
    (Tmax a s : ℝ) : ℝ :=
  lyapV1 P1 z s + lyapV2Epoch P2 z' Tmax a s + lyapV3Epoch P3 z Tmax a s

lemma lyapV2Epoch_nonneg {P2 : Matrix ι ι ℝ} (hP2 : P2.PosDef) (z' : ℝ → EuclideanSpace ℝ ι)
    {Tmax a s : ℝ} (has : a ≤ s) (_hsT : s - a ≤ Tmax) :
    0 ≤ lyapV2Epoch P2 z' Tmax a s := by
  refine intervalIntegral.integral_nonneg has fun r hr ↦ ?_
  have hker : 0 ≤ Tmax - s + r := by linarith [hr.1]
  exact mul_nonneg hker (quadForm_pos_nonneg hP2.posSemidef (z' r))

lemma lyapV2Epoch_le_Tmax_mul {P2 : Matrix ι ι ℝ} (hP2 : P2.PosDef)
    (z' : ℝ → EuclideanSpace ℝ ι) {Tmax a s : ℝ} (has : a ≤ s) (hz' : ContinuousOn z' (Icc a s)) :
    lyapV2Epoch P2 z' Tmax a s ≤ Tmax * ∫ r in a..s, quadForm P2 (z' r) := by
  classical
  have h_cont : ContinuousOn (fun r ↦ quadForm P2 (z' r)) (Icc a s) := by
    have hfun : (fun r ↦ quadForm P2 (z' r)) =
        fun r ↦ ⟪z' r, Matrix.toEuclideanCLM (𝕜 := ℝ) P2 (z' r)⟫_ℝ := by
      ext r; exact quadForm_eq_inner P2 (z' r)
    rw [hfun]
    exact hz'.inner ((Matrix.toEuclideanCLM (𝕜 := ℝ) P2).continuous.comp_continuousOn hz')
  have h_ker_cont : ContinuousOn (fun r ↦ (Tmax - s + r) * quadForm P2 (z' r)) (Icc a s) :=
    ((continuousOn_const.sub continuousOn_const).add continuousOn_id).mul h_cont
  have h1 : IntervalIntegrable (fun r ↦ (Tmax - s + r) * quadForm P2 (z' r)) volume a s :=
    h_ker_cont.intervalIntegrable_of_Icc has
  have h2 : IntervalIntegrable (fun r ↦ Tmax * quadForm P2 (z' r)) volume a s :=
    (h_cont.intervalIntegrable_of_Icc has).const_mul Tmax
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on has h1 h2 fun r hr ↦
    mul_le_mul_of_nonneg_right (by linarith [hr.2]) (quadForm_pos_nonneg hP2.posSemidef (z' r))

lemma lyapV3Epoch_nonneg {P3 : Matrix ι ι ℝ} (hP3 : P3.PosDef) (z : ℝ → EuclideanSpace ℝ ι)
    {Tmax a s : ℝ} (hsT : s - a ≤ Tmax) :
    0 ≤ lyapV3Epoch P3 z Tmax a s :=
  mul_nonneg (sub_nonneg.mpr hsT) (quadForm_pos_nonneg hP3.posSemidef (z s - z a))

lemma lyapV1_le_lyapUEpoch {P1 P2 P3 : Matrix ι ι ℝ} (hP2 : P2.PosDef) (hP3 : P3.PosDef)
    (z z' : ℝ → EuclideanSpace ℝ ι) {Tmax a s : ℝ} (has : a ≤ s) (hsT : s - a ≤ Tmax) :
    lyapV1 P1 z s ≤ lyapUEpoch P1 P2 P3 z z' Tmax a s := by
  unfold lyapUEpoch
  linarith [lyapV2Epoch_nonneg hP2 z' has hsT, lyapV3Epoch_nonneg hP3 z hsT]

lemma minEigenvalue_mul_norm_sq_le_lyapUEpoch [DecidableEq ι] [Nonempty ι]
    {P1 P2 P3 : Matrix ι ι ℝ} (hP1 : P1.PosDef) (hP2 : P2.PosDef) (hP3 : P3.PosDef)
    (z z' : ℝ → EuclideanSpace ℝ ι) {Tmax a s : ℝ} (has : a ≤ s) (hsT : s - a ≤ Tmax) :
    hP1.isHermitian.minEigenvalue * ‖z s‖ ^ 2 ≤ lyapUEpoch P1 P2 P3 z z' Tmax a s :=
  (minEigenvalue_mul_norm_sq_le_quadForm hP1.isHermitian (z s)).trans
    (lyapV1_le_lyapUEpoch hP2 hP3 z z' has hsT)

lemma lyapUEpoch_self_le_maxEigenvalue [DecidableEq ι] [Nonempty ι]
    {P1 P2 P3 : Matrix ι ι ℝ} (hP1 : P1.PosDef) (z z' : ℝ → EuclideanSpace ℝ ι) (Tmax a : ℝ) :
    lyapUEpoch P1 P2 P3 z z' Tmax a a ≤ hP1.isHermitian.maxEigenvalue * ‖z a‖ ^ 2 := by
  have hv2 : lyapV2Epoch P2 z' Tmax a a = 0 := by simp [lyapV2Epoch]
  have hv3 : lyapV3Epoch P3 z Tmax a a = 0 := by simp [lyapV3Epoch, quadForm_def]
  rw [lyapUEpoch, hv2, hv3, add_zero, add_zero, lyapV1]
  exact quadForm_le_maxEigenvalue_mul_norm_sq hP1.isHermitian (z a)

lemma lyapUEpoch_jump_le {P1 P2 P3 : Matrix ι ι ℝ} (hP2 : P2.PosDef) (hP3 : P3.PosDef)
    (z z' zNext' : ℝ → EuclideanSpace ℝ ι) {Tmax a b : ℝ} (hab : a ≤ b) (hbT : b - a ≤ Tmax) :
    lyapUEpoch P1 P2 P3 z zNext' Tmax b b ≤ lyapUEpoch P1 P2 P3 z z' Tmax a b := by
  have hv2 : lyapV2Epoch P2 zNext' Tmax b b = 0 := by simp [lyapV2Epoch]
  have hv3 : lyapV3Epoch P3 z Tmax b b = 0 := by simp [lyapV3Epoch, quadForm_def]
  rw [lyapUEpoch, hv2, hv3, add_zero, add_zero]
  exact lyapV1_le_lyapUEpoch hP2 hP3 z z' hab hbT

lemma lyapV1_add_lyapV3Epoch_le [DecidableEq ι] [Nonempty ι] {P1 P3 : Matrix ι ι ℝ}
    (hP1 : P1.PosDef) (hP3 : P3.PosDef) (z : ℝ → EuclideanSpace ℝ ι) {Tmax a s : ℝ}
    (has : a ≤ s) (hsT : s - a ≤ Tmax) :
    lyapV1 P1 z s + lyapV3Epoch P3 z Tmax a s ≤
      (hP1.isHermitian.maxEigenvalue + 2 * Tmax * hP3.isHermitian.maxEigenvalue) *
        (‖z s‖ ^ 2 + ‖z a‖ ^ 2) := by
  have hv1 : lyapV1 P1 z s ≤ hP1.isHermitian.maxEigenvalue * ‖z s‖ ^ 2 :=
    quadForm_le_maxEigenvalue_mul_norm_sq hP1.isHermitian (z s)
  have hp1_pos : 0 < hP1.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hP1.minEigenvalue_pos hP1.isHermitian.minEigenvalue_le_maxEigenvalue
  have hp3_pos : 0 < hP3.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hP3.minEigenvalue_pos hP3.isHermitian.minEigenvalue_le_maxEigenvalue
  have hsq : ‖z s - z a‖ ^ 2 ≤ 2 * (‖z s‖ ^ 2 + ‖z a‖ ^ 2) := by
    have htri : ‖z s - z a‖ ≤ ‖z s‖ + ‖z a‖ := norm_sub_le _ _
    have hpow : ‖z s - z a‖ ^ 2 ≤ (‖z s‖ + ‖z a‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖z s‖ - ‖z a‖)]
  have hv3 : lyapV3Epoch P3 z Tmax a s ≤
      2 * Tmax * hP3.isHermitian.maxEigenvalue * (‖z s‖ ^ 2 + ‖z a‖ ^ 2) := by
    rw [lyapV3Epoch]
    have hq : quadForm P3 (z s - z a) ≤ hP3.isHermitian.maxEigenvalue * ‖z s - z a‖ ^ 2 :=
      quadForm_le_maxEigenvalue_mul_norm_sq hP3.isHermitian (z s - z a)
    have h1 : quadForm P3 (z s - z a) ≤
        hP3.isHermitian.maxEigenvalue * (2 * (‖z s‖ ^ 2 + ‖z a‖ ^ 2)) :=
      hq.trans (mul_le_mul_of_nonneg_left hsq hp3_pos.le)
    have hTm : Tmax - (s - a) ≤ Tmax := by linarith
    have hnonneg : 0 ≤ Tmax - (s - a) := sub_nonneg.mpr hsT
    calc (Tmax - (s - a)) * quadForm P3 (z s - z a)
        ≤ Tmax * quadForm P3 (z s - z a) :=
            mul_le_mul_of_nonneg_right hTm (quadForm_pos_nonneg hP3.posSemidef _)
      _ ≤ Tmax * (hP3.isHermitian.maxEigenvalue * (2 * (‖z s‖ ^ 2 + ‖z a‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left h1 (hnonneg.trans hTm)
      _ = 2 * Tmax * hP3.isHermitian.maxEigenvalue * (‖z s‖ ^ 2 + ‖z a‖ ^ 2) := by ring
  have hv1' : lyapV1 P1 z s ≤ hP1.isHermitian.maxEigenvalue * (‖z s‖ ^ 2 + ‖z a‖ ^ 2) :=
    hv1.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) hp1_pos.le)
  linarith

private lemma continuousOn_quadForm (M : Matrix ι ι ℝ)
    {f : ℝ → EuclideanSpace ℝ ι} {s : Set ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun r ↦ quadForm M (f r)) s := by
  classical
  have hfun : (fun r ↦ quadForm M (f r)) =
      fun r ↦ ⟪f r, Matrix.toEuclideanCLM (𝕜 := ℝ) M (f r)⟫_ℝ := by
    ext r; exact quadForm_eq_inner M (f r)
  rw [hfun]
  exact hf.inner ((Matrix.toEuclideanCLM (𝕜 := ℝ) M).continuous.comp_continuousOn hf)

private lemma lyapV2Epoch_eq_split {P2 : Matrix ι ι ℝ}
    (z' : ℝ → EuclideanSpace ℝ ι) {Tmax a b s : ℝ} (hz' : ContinuousOn z' (Icc a b))
    (hs : s ∈ Icc a b) :
    lyapV2Epoch P2 z' Tmax a s =
      (Tmax - s) * (∫ r in a..s, quadForm P2 (z' r)) + ∫ r in a..s, r * quadForm P2 (z' r) := by
  have hq : ContinuousOn (fun r ↦ quadForm P2 (z' r)) (Icc a b) := continuousOn_quadForm P2 hz'
  have hq_sub : ContinuousOn (fun r ↦ quadForm P2 (z' r)) (Icc a s) :=
    hq.mono (Icc_subset_Icc_right hs.2)
  have hrq_sub : ContinuousOn (fun r ↦ r * quadForm P2 (z' r)) (Icc a s) :=
    continuousOn_id.mul hq_sub
  have hi1 : IntervalIntegrable (fun r ↦ (Tmax - s) * quadForm P2 (z' r)) volume a s :=
    ((hq_sub.intervalIntegrable_of_Icc hs.1).const_mul (Tmax - s))
  have hi2 : IntervalIntegrable (fun r ↦ r * quadForm P2 (z' r)) volume a s :=
    hrq_sub.intervalIntegrable_of_Icc hs.1
  have hfn : (fun r ↦ (Tmax - s + r) * quadForm P2 (z' r)) =
      fun r ↦ (Tmax - s) * quadForm P2 (z' r) + r * quadForm P2 (z' r) := by
    ext r; ring
  rw [lyapV2Epoch, hfn, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul]

lemma continuousOn_lyapUEpoch {P1 P2 P3 : Matrix ι ι ℝ}
    {z z' : ℝ → EuclideanSpace ℝ ι} {Tmax a b : ℝ} (hab : a ≤ b)
    (hz : ContinuousOn z (Icc a b)) (hz' : ContinuousOn z' (Icc a b)) :
    ContinuousOn (lyapUEpoch P1 P2 P3 z z' Tmax a) (Icc a b) := by
  have hq1 : ContinuousOn (lyapV1 P1 z) (Icc a b) := continuousOn_quadForm P1 hz
  have hq3 : ContinuousOn (lyapV3Epoch P3 z Tmax a) (Icc a b) :=
    (continuousOn_const.sub (continuousOn_id.sub continuousOn_const)).mul
      (continuousOn_quadForm P3 (hz.sub continuousOn_const))
  have hq : ContinuousOn (fun r ↦ quadForm P2 (z' r)) (Icc a b) := continuousOn_quadForm P2 hz'
  have hI1 : ContinuousOn (fun s ↦ ∫ r in a..s, quadForm P2 (z' r)) (Icc a b) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (a := a) (b := b)
      (f := fun r ↦ quadForm P2 (z' r)) (μ := volume)
      (by rw [uIcc_of_le hab]; exact hq.integrableOn_Icc)
    rwa [uIcc_of_le hab] at h1
  have hI2 : ContinuousOn (fun s ↦ ∫ r in a..s, r * quadForm P2 (z' r)) (Icc a b) := by
    have h1 := intervalIntegral.continuousOn_primitive_interval (a := a) (b := b)
      (f := fun r ↦ r * quadForm P2 (z' r)) (μ := volume)
      (by rw [uIcc_of_le hab]; exact (continuousOn_id.mul hq).integrableOn_Icc)
    rwa [uIcc_of_le hab] at h1
  have hv2 : ContinuousOn (lyapV2Epoch P2 z' Tmax a) (Icc a b) := by
    refine ContinuousOn.congr
      (f := fun s ↦ (Tmax - s) * (∫ r in a..s, quadForm P2 (z' r)) +
        ∫ r in a..s, r * quadForm P2 (z' r))
      (((continuousOn_const.sub continuousOn_id).mul hI1).add hI2) ?_
    intro s hs
    exact lyapV2Epoch_eq_split z' hz' hs
  exact (hq1.add hv2).add hq3

private lemma hasDerivWithinAt_lyapV2Epoch {P2 : Matrix ι ι ℝ}
    (z' : ℝ → EuclideanSpace ℝ ι) {Tmax a b s : ℝ} (hz' : ContinuousOn z' (Icc a b))
    (hs : s ∈ Ico a b) :
    HasDerivWithinAt (lyapV2Epoch P2 z' Tmax a)
      (Tmax * quadForm P2 (z' s) - ∫ r in a..s, quadForm P2 (z' r)) (Ici s) s := by
  have hq : ContinuousOn (fun r ↦ quadForm P2 (z' r)) (Icc a b) := continuousOn_quadForm P2 hz'
  have hrq : ContinuousOn (fun r ↦ r * quadForm P2 (z' r)) (Icc a b) := continuousOn_id.mul hq
  have hi1 : IntervalIntegrable (fun r ↦ quadForm P2 (z' r)) volume a s :=
    (hq.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1
  have hi2 : IntervalIntegrable (fun r ↦ r * quadForm P2 (z' r)) volume a s :=
    (hrq.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1
  have hmem : Icc a b ∈ 𝓝[Ioi s] s :=
    mem_of_superset (Ioc_mem_nhdsGT hs.2)
      (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left hs.1))
  have hm1 : StronglyMeasurableAtFilter (fun r ↦ quadForm P2 (z' r)) (𝓝[Ioi s] s) :=
    (hq.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s).filter_mono
      (nhdsWithin_le_of_mem hmem)
  have hm2 : StronglyMeasurableAtFilter (fun r ↦ r * quadForm P2 (z' r)) (𝓝[Ioi s] s) :=
    (hrq.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc s).filter_mono
      (nhdsWithin_le_of_mem hmem)
  have hc1 : ContinuousWithinAt (fun r ↦ quadForm P2 (z' r)) (Ioi s) s :=
    (hq s (Ico_subset_Icc_self hs)).mono_left (nhdsWithin_le_of_mem hmem)
  have hc2 : ContinuousWithinAt (fun r ↦ r * quadForm P2 (z' r)) (Ioi s) s :=
    (hrq s (Ico_subset_Icc_self hs)).mono_left (nhdsWithin_le_of_mem hmem)
  have hd1 := intervalIntegral.integral_hasDerivWithinAt_right hi1 (s := Ici s) (t := Ioi s) hm1 hc1
  have hd2 := intervalIntegral.integral_hasDerivWithinAt_right hi2 (s := Ici s) (t := Ioi s) hm2 hc2
  have hdT : HasDerivWithinAt (fun r : ℝ ↦ Tmax - r) (-1) (Ici s) s :=
    (hasDerivWithinAt_id s (Ici s)).const_sub Tmax
  have hprod := (hdT.mul hd1).add hd2
  have hsub : Ico s b ∈ 𝓝[Ici s] s := Ico_mem_nhdsGE hs.2
  refine (hprod.congr_of_eventuallyEq (Eventually.mono hsub fun r hr ↦ ?_)
    (lyapV2Epoch_eq_split z' hz' (Ico_subset_Icc_self hs))).congr_deriv (by ring)
  exact lyapV2Epoch_eq_split z' hz' ⟨hs.1.trans hr.1, hr.2.le⟩

/-- Flow derivative and dissipation inequality for `lyapUEpoch` on `[a, b)` when `b - a ≤ Tmax`.
On `[a, b)`, `z` satisfies the Lur'e-observer error ODE parameterized by bounded diagonal sector
ratio `ε(s) ∈ [0, ζ]`, while `z'` is continuous on the closed epoch `[a, b]`. -/
theorem lyapUEpoch_hasDerivWithinAt_and_bound {μ : Type*} [Fintype μ] [DecidableEq ι] [Nonempty ι]
    {A B C P1 P2 P3 : Matrix ι ι ℝ} {CStar : Matrix μ ι ℝ} {K L : Matrix ι μ ℝ}
    {N : Fin 6 → Matrix ι ι ℝ} {u ζ : ι → ℝ} {ν μd μw Tmax : ℝ}
    (hT : 0 < Tmax) (hν : 0 < ν) (hμd : 0 < μd) (_hμw : 0 < μw)
    (hu : ∀ i, 0 < u i) (hζ : ∀ i, 0 < ζ i)
    (hP1 : P1.PosDef) (hP2 : P2.PosDef) (hP3 : P3.PosDef)
    {ε0 κ : ℝ} (hε0 : ε0 ∈ Ioo (0 : ℝ) 1) (hκ : 0 < κ)
    (hconv : ∀ τ ∈ Icc (0 : ℝ) Tmax, ∀ v : EuclideanSpace ℝ (Fin 6 × ι),
      quadForm ((q1Mat A B CStar L P1 - q2Mat C (diagonal ζ) (diagonal u) CStar K ν μd μw) +
        (r1Mat A B CStar L P2 P3 N Tmax + (τ / (1 - ε0)) • r2Mat P2 N +
          (Tmax - τ) • r3Mat A B CStar L P3)) v ≤ -(κ * ‖v‖ ^ 2))
    {a b : ℝ} (_hab : a ≤ b) (hbT : b - a ≤ Tmax)
    {z z' bd bw : ℝ → EuclideanSpace ℝ ι} {εs : ℝ → ι → ℝ}
    (hz_cont : ContinuousOn z (Icc a b)) (hz'_cont : ContinuousOn z' (Icc a b))
    (hz_deriv : ∀ s ∈ Ico a b, HasDerivWithinAt z (z' s) (Ici s) s)
    (hεs : ∀ s ∈ Ico a b, ∀ i, 0 ≤ εs s i ∧ εs s i ≤ ζ i)
    (hz'_eq : ∀ s ∈ Ico a b,
      ofLp (z' s) = A *ᵥ ofLp (z s) + (L * CStar) *ᵥ ofLp (z a) +
        B *ᵥ ofLp (Matrix.toEuclideanLin (Matrix.diagonal (εs s) * C) (z s)) +
        B *ᵥ ofLp (Matrix.toEuclideanLin (Matrix.diagonal (εs s) * K * CStar) (z a)) +
        ofLp (bd s) + ofLp (bw s)) :
    let c2 : ℝ := hP1.isHermitian.maxEigenvalue + 2 * Tmax * hP3.isHermitian.maxEigenvalue
    let muU : ℝ := min (ε0 / Tmax) (κ / c2)
    let Theta : ℝ := max (‖Matrix.diagonal u * Matrix.diagonal ζ‖ * ‖K * CStar‖ ^ 2) (max μd μw)
    0 < muU ∧ 0 ≤ Theta ∧
      ∀ s ∈ Ico a b, ∃ U' : ℝ,
        HasDerivWithinAt (lyapUEpoch P1 P2 P3 z z' Tmax a) U' (Ici s) s ∧
        U' ≤ -muU * lyapUEpoch P1 P2 P3 z z' Tmax a s +
          Theta * (‖z s - z a‖ ^ 2 + ‖bd s‖ ^ 2 + ‖bw s‖ ^ 2) := by
  intro c2 muU Theta
  have hp1_pos : 0 < hP1.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hP1.minEigenvalue_pos hP1.isHermitian.minEigenvalue_le_maxEigenvalue
  have hp3_pos : 0 < hP3.isHermitian.maxEigenvalue :=
    lt_of_lt_of_le hP3.minEigenvalue_pos hP3.isHermitian.minEigenvalue_le_maxEigenvalue
  have hc2_pos : 0 < c2 := by positivity
  have hmuU_pos : 0 < muU := lt_min (div_pos hε0.1 hT) (div_pos hκ hc2_pos)
  have hTheta_nn : 0 ≤ Theta :=
    le_trans (le_trans hμd.le (le_max_left _ _)) (le_max_right _ _)
  refine ⟨hmuU_pos, hTheta_nn, fun s hs ↦ ?_⟩
  have hd_v1 := hasDerivWithinAt_quadForm hP1.isHermitian (hz_deriv s hs)
  have hd_v2 := hasDerivWithinAt_lyapV2Epoch (P2 := P2) (Tmax := Tmax) z' hz'_cont hs
  have hd_diff : HasDerivWithinAt (fun r ↦ z r - z a) (z' s) (Ici s) s :=
    (hz_deriv s hs).sub_const (z a)
  have hd_q3 := hasDerivWithinAt_quadForm hP3.isHermitian hd_diff
  have hd_τ : HasDerivWithinAt (fun r : ℝ ↦ Tmax - (r - a)) (-1) (Ici s) s :=
    ((hasDerivWithinAt_id s (Ici s)).sub_const a).const_sub Tmax
  have hd_v3 : HasDerivWithinAt (lyapV3Epoch P3 z Tmax a)
      (-quadForm P3 (z s - z a) +
        (Tmax - (s - a)) * (2 * (ofLp (z s - z a) ⬝ᵥ (P3 *ᵥ ofLp (z' s))))) (Ici s) s :=
    (hd_τ.mul hd_q3).congr_deriv (by ring)
  refine ⟨_, (hd_v1.add hd_v2).add hd_v3, ?_⟩
  let ec := Matrix.toEuclideanLin (Matrix.diagonal (εs s) * C) (z s)
  let ekc := Matrix.toEuclideanLin (Matrix.diagonal (εs s) * K * CStar) (z a)
  let X := augVec (z s) (z a) ec ekc (bd s) (bw s)
  have hzeq := hz'_eq s hs
  have hq1 : 2 * (ofLp (z s) ⬝ᵥ (P1 *ᵥ ofLp (z' s))) = quadForm (q1Mat A B CStar L P1) X := by
    rw [quadForm_q1Mat hP1.isHermitian, hzeq]
  have hq3 : quadForm P2 (z' s) = quadForm (q3Mat A B CStar L P2) X := by
    rw [quadForm_q3Mat, ← hzeq]
  have hq6 : -quadForm P3 (z s - z a) = quadForm (q6Mat P3) X :=
    (quadForm_q6Mat P3 (z s) (z a) ec ekc (bd s) (bw s)).symm
  have hq7 : 2 * (ofLp (z s - z a) ⬝ᵥ (P3 *ᵥ ofLp (z' s))) =
      quadForm (q7Mat A B CStar L P3) X := by
    rw [quadForm_q7Mat hP3.isHermitian, hzeq]
  have hint_z : ∫ r in a..s, z' r = z s - z a := by
    refine intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hs.1
      (hz_cont.mono (Icc_subset_Icc_right hs.2.le)) ?_
      ((hz'_cont.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1)
    intro r hr
    exact (hz_deriv r ⟨hr.1.le, hr.2.trans hs.2⟩).mono Ioi_subset_Ici_self
  have htrick := integral_trick_V2_le hP2 N hε0 hs.1 (hz'_cont.mono (Icc_subset_Icc_right hs.2.le))
    hint_z ec ekc (bd s) (bw s)
  have hV2_pos : -(ε0 * ∫ r in a..s, quadForm P2 (z' r)) ≤
      -(ε0 / Tmax) * lyapV2Epoch P2 z' Tmax a s := by
    have hv2_le := lyapV2Epoch_le_Tmax_mul (Tmax := Tmax) hP2 z' hs.1
      (hz'_cont.mono (Icc_subset_Icc_right hs.2.le))
    have hdiv : lyapV2Epoch P2 z' Tmax a s / Tmax ≤ ∫ r in a..s, quadForm P2 (z' r) :=
      (div_le_iff₀ hT).mpr (by linarith)
    calc -(ε0 * ∫ r in a..s, quadForm P2 (z' r))
        ≤ -(ε0 * (lyapV2Epoch P2 z' Tmax a s / Tmax)) := by
            nlinarith [hε0.1]
      _ = -(ε0 / Tmax) * lyapV2Epoch P2 z' Tmax a s := by ring
  have hV2_split : Tmax * quadForm P2 (z' s) - ∫ r in a..s, quadForm P2 (z' r) ≤
      -(ε0 / Tmax) * lyapV2Epoch P2 z' Tmax a s +
        Tmax * quadForm (q3Mat A B CStar L P2) X + quadForm (q5Mat N) X +
        ((s - a) / (1 - ε0)) * quadForm (q4Mat P2 N) X := by
    rw [hq3]
    linarith [htrick, hV2_pos]
  have hsτ : s - a ∈ Icc (0 : ℝ) Tmax := ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
  have hconv_s := hconv (s - a) hsτ X
  have hconv_expand :
      quadForm (q1Mat A B CStar L P1) X -
        quadForm (q2Mat C (diagonal ζ) (diagonal u) CStar K ν μd μw) X +
        (Tmax * quadForm (q3Mat A B CStar L P2) X + quadForm (q5Mat N) X +
          quadForm (q6Mat P3) X + ((s - a) / (1 - ε0)) * quadForm (q4Mat P2 N) X +
          (Tmax - (s - a)) * quadForm (q7Mat A B CStar L P3) X) ≤
      -(κ * ‖X‖ ^ 2) := by
    simpa only [quadForm_def, r1Mat_def, r2Mat_def, r3Mat_def, Matrix.add_mulVec, Matrix.sub_mulVec,
      Matrix.smul_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] using
      hconv_s
  have hq2 := quadForm_q2Mat_le (C := C) (CStar := CStar) (K := K) (ν := ν) (μd := μd)
    (μw := μw) hu hζ (hεs s hs) (z s) (z a) (bd s) (bw s)
  have hX_norm : ‖z s‖ ^ 2 + ‖z a‖ ^ 2 ≤ ‖X‖ ^ 2 :=
    norm_sq_ge_augVec (z s) (z a) ec ekc (bd s) (bw s)
  have hmu_v13 : muU * (lyapV1 P1 z s + lyapV3Epoch P3 z Tmax a s) ≤
      κ * (‖z s‖ ^ 2 + ‖z a‖ ^ 2) := by
    have hv13 := lyapV1_add_lyapV3Epoch_le hP1 hP3 z hs.1 hsτ.2
    have hmul : muU ≤ κ / c2 := min_le_right _ _
    have hc2_div : (κ / c2) * c2 = κ := div_mul_cancel₀ κ hc2_pos.ne'
    calc muU * (lyapV1 P1 z s + lyapV3Epoch P3 z Tmax a s)
        ≤ (κ / c2) * (c2 * (‖z s‖ ^ 2 + ‖z a‖ ^ 2)) := by
            exact mul_le_mul hmul hv13
              (add_nonneg (quadForm_pos_nonneg hP1.posSemidef _)
                (lyapV3Epoch_nonneg hP3 z hsτ.2))
              (div_pos hκ hc2_pos).le
      _ = ((κ / c2) * c2) * (‖z s‖ ^ 2 + ‖z a‖ ^ 2) := by ring
      _ = κ * (‖z s‖ ^ 2 + ‖z a‖ ^ 2) := by rw [hc2_div]
  have hmu_v2 : muU * lyapV2Epoch P2 z' Tmax a s ≤ (ε0 / Tmax) * lyapV2Epoch P2 z' Tmax a s :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) (lyapV2Epoch_nonneg hP2 z' hs.1 hsτ.2)
  have htheta_bound :
      ‖Matrix.diagonal u * Matrix.diagonal ζ‖ * ‖K * CStar‖ ^ 2 * ‖z s - z a‖ ^ 2 +
        μd * ‖bd s‖ ^ 2 + μw * ‖bw s‖ ^ 2 ≤
      Theta * (‖z s - z a‖ ^ 2 + ‖bd s‖ ^ 2 + ‖bw s‖ ^ 2) := by
    have hc1 : ‖Matrix.diagonal u * Matrix.diagonal ζ‖ * ‖K * CStar‖ ^ 2 ≤ Theta := le_max_left _ _
    have hc2t : μd ≤ Theta := le_trans (le_max_left _ _) (le_max_right _ _)
    have hc3t : μw ≤ Theta := le_trans (le_max_right _ _) (le_max_right _ _)
    nlinarith [sq_nonneg ‖z s - z a‖, sq_nonneg ‖bd s‖, sq_nonneg ‖bw s‖]
  have hnu_nn : 0 ≤ ν * ‖z s‖ ^ 2 := mul_nonneg hν.le (sq_nonneg _)
  have hκ_norm : -(κ * ‖X‖ ^ 2) ≤ -(κ * (‖z s‖ ^ 2 + ‖z a‖ ^ 2)) := by
    nlinarith [hX_norm, hκ]
  rw [hq1, hq6, hq7]
  rw [lyapUEpoch]
  linarith [hV2_split, hconv_expand, hq2, hmu_v13, hmu_v2, htheta_bound, hnu_nn, hκ_norm]

/-- Single-epoch affine exponential bound extending `ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico`
to the closed epoch `[a, b]` by continuity of `lyapUEpoch`. -/
theorem lyapUEpoch_le_affine_exp_Icc {P1 P2 P3 : Matrix ι ι ℝ} {z z' : ℝ → EuclideanSpace ℝ ι}
    {Tmax a b muU c : ℝ} (hmu : 0 < muU) (hab : a ≤ b)
    (hcont : ContinuousOn (lyapUEpoch P1 P2 P3 z z' Tmax a) (Icc a b))
    (hd : ∀ s ∈ Ico a b, ∃ U' : ℝ,
      HasDerivWithinAt (lyapUEpoch P1 P2 P3 z z' Tmax a) U' (Ici s) s ∧
      U' ≤ -muU * lyapUEpoch P1 P2 P3 z z' Tmax a s + c)
    {s : ℝ} (hs : s ∈ Icc a b) :
    lyapUEpoch P1 P2 P3 z z' Tmax a s ≤
      lyapUEpoch P1 P2 P3 z z' Tmax a a * Real.exp (-muU * (s - a)) +
        (c / muU) * (1 - Real.exp (-muU * (s - a))) := by
  classical
  let V := lyapUEpoch P1 P2 P3 z z' Tmax a
  let V' : ℝ → ℝ := fun r ↦
    if h : r ∈ Ico a b then Classical.choose (hd r h) else 0
  have hVd : ∀ r ∈ Ico a b, HasDerivWithinAt V (V' r) (Ici r) r := fun r hr ↦ by
    simpa only [V', hr, ↓reduceDIte] using (Classical.choose_spec (hd r hr)).1
  have hle : ∀ r ∈ Ico a b, V' r ≤ -muU * V r + c := fun r hr ↦ by
    simpa only [V', hr, ↓reduceDIte] using (Classical.choose_spec (hd r hr)).2
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · rcases eq_or_lt_of_le hab with rfl | hab_lt
    · simp [sub_self]
    · let rhs : ℝ → ℝ := fun r ↦
        V a * Real.exp (-muU * (r - a)) + (c / muU) * (1 - Real.exp (-muU * (r - a)))
      have hrhs_cont : ContinuousOn rhs (Icc a s) := by
        refine Continuous.continuousOn ?_
        fun_prop
      have h_ico : ∀ r ∈ Ico a s, V r ≤ rhs r := fun r hr ↦
        ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico hmu (hcont.mono Ico_subset_Icc_self) hVd hle hr
      have hV_lim : Tendsto V (𝓝[Ico a s] s) (𝓝 (V s)) :=
        (hcont s hs).mono_left (nhdsWithin_mono s Ico_subset_Icc_self)
      have hrhs_lim : Tendsto rhs (𝓝[Ico a s] s) (𝓝 (rhs s)) :=
        (hrhs_cont s hs).mono_left (nhdsWithin_mono s Ico_subset_Icc_self)
      have _ : (𝓝[Ico a s] s).NeBot := by rw [nhdsWithin_Ico_eq_nhdsLT hab_lt]; infer_instance
      exact le_of_tendsto_of_tendsto hV_lim hrhs_lim (eventually_nhdsWithin_of_forall h_ico)
  · exact ODE.le_affine_exp_of_hasDerivWithinAt_le_Ico hmu (hcont.mono Ico_subset_Icc_self)
      hVd hle ⟨hs.1, hlt⟩

end EpochLyapunov

end Papers.arxiv_2604_23217

