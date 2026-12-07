module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Esteban Leiva, Andrés L. Medaglia, and
Luis F. Zuluaga, "Computational Framework for Bézier Distributions", arXiv:2606.23841 (v1),
https://arxiv.org/abs/2606.23841v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Positive
public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2606_23841.BezierConvolution

import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Fixed-x Convex Quadratic Bézier Fitting and Spectral Smoothness

Formalization of the fixed-$x$ convex quadratic least-squares reformulation,
gradient $\nabla f(\mathbf{z}) = \frac{2}{m}\mathbf{B}^\top(\mathbf{B}\mathbf{z} - \mathbf{c})$,
Hessian $\nabla^2 f(\mathbf{z}) = \frac{2}{m}\mathbf{B}^\top\mathbf{B}$, convexity, and spectral
$\beta$-smoothness $\beta = \frac{2}{m}\lambda_{\max}(\mathbf{B}^\top\mathbf{B})$ from Section
3.3 of Leiva, Medaglia, and Zuluaga (`arXiv:2606.23841v1`).

## Main declarations

- **Least-squares formulation**: `empiricalCdfVec`, `bernsteinRowVec`, `bernsteinDesignMatrix`,
  `bernsteinDesignOp`, `inner_bernsteinRowVec_eq_bernsteinDesignOp`,
  `bernsteinDesignOp_adjoint_eq_toEuclideanLin_transpose`, `bernsteinDesignOp_adjoint_apply`,
  `bezierFixedXMseObj`, `bezierFixedXMseObj_eq_bezierMseObj`, `convexOn_univ_bezierFixedXMseObj`,
  `convexOn_bezierMonotoneZ_bezierFixedXMseObj`, `exists_isMinOn_bezierFixedXMseObj`,
  `mem_bezierMonotoneSet_and_param_of_fixed_x`, `le_bezierFixedXMseObj_of_le_restricted`,
  `empiricalQuantileCoords`, `empiricalQuantileCoords_mem_monotoneEndpointSet`.
- **Gradient, Hessian, and $\beta$-smoothness**: `bezierFixedXMseGrad`,
  `bezierFixedXMseGrad_apply`, `bezierFixedXMseHessian`, `bezierFixedXMseHessian_eq_toEuclideanLin`,
  `bezierFixedXMseObj_sub_sub_inner_grad`, `hasFDerivAt_bezierFixedXMseObj`,
  `hasGradientAt_bezierFixedXMseObj`, `gradient_bezierFixedXMseObj`,
  `hasFDerivAt_bezierFixedXMseGrad`, `isPositive_bezierFixedXMseHessian`,
  `posSemidef_bernsteinDesignMatrix_transpose_mul`, `bezierFixedXMseSmoothConst`,
  `bezierFixedXMseSmoothConst_eq_two_div_m_mul_opNorm_sq`,
  `bezierFixedXMseSmoothConst_eq_sSup_rayleigh`,
  `bezierFixedXMseSmoothConst_eq_hessian_eigenvalue_max`,
  `bezierFixedXMseSmoothConst_eq_two_div_m_mul_gram_eigenvalue_max`,
  `bezierFixedXMseSmoothConst_eq_two_div_m_mul_matrix_eigenvalue_max`,
  `two_div_add_one_le_bezierFixedXMseSmoothConst`, `bezierFixedXMseSmoothConst_pos`,
  `hasLipschitzGrad_bezierFixedXMseObj`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2606.23841v1`, Section 3.3):
- Section 3.3 (`main.tex:363-374`, Eq. (11)): `empiricalCdfVec`,
  `bernsteinDesignMatrix`, `bernsteinDesignOp`, `bezierFixedXMseObj`,
  `bezierFixedXMseObj_eq_bezierMseObj`, `convexOn_bezierMonotoneZ_bezierFixedXMseObj`,
  `exists_isMinOn_bezierFixedXMseObj`, `le_bezierFixedXMseObj_of_le_restricted`,
  `bezierFixedXMseGrad`, `bezierFixedXMseHessian`, `bezierFixedXMseSmoothConst`,
  `bezierFixedXMseSmoothConst_pos`, `hasLipschitzGrad_bezierFixedXMseObj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_23841

open Filter Matrix Optimization Polynomial ProbabilityTheory Set
open scoped InnerProductSpace NNReal Topology

/-! ### Section 1: Fixed-x convex quadratic least-squares formulation -/

section LeastSquaresFormulation

/-- Sample empirical CDF vector $\mathbf{c} \in \mathbb{R}^m$ with entries $c_j = F_m(X_j)$. -/
@[expose]
noncomputable def empiricalCdfVec {m : ℕ} [NeZero m] (X : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun j : Fin m ↦ empiricalCdfOfFintype X (X j))

/-- Definitional unfolding of `empiricalCdfVec`. -/
theorem empiricalCdfVec_def {m : ℕ} [NeZero m] (X : Fin m → ℝ) :
    empiricalCdfVec X = WithLp.toLp 2 (fun j : Fin m ↦ empiricalCdfOfFintype X (X j)) := rfl

/-- Coordinate evaluation of `empiricalCdfVec`. -/
@[simp, grind =]
theorem empiricalCdfVec_apply {m : ℕ} [NeZero m] (X : Fin m → ℝ) (j : Fin m) :
    empiricalCdfVec X j = empiricalCdfOfFintype X (X j) := rfl

/-- Every coordinate of `empiricalCdfVec X` lies in `[0, 1]`. -/
theorem empiricalCdfVec_mem_Icc {m : ℕ} [NeZero m] (X : Fin m → ℝ) (j : Fin m) :
    empiricalCdfVec X j ∈ Set.Icc (0 : ℝ) 1 := empiricalCdfOfFintype_mem_Icc X (X j)

/-- Bernstein basis vector $\mathbf{b}(s) \in \mathbb{R}^{n+1}$ at $s \in \mathbb{R}$. -/
@[expose]
noncomputable def bernsteinRowVec (n : ℕ) (s : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (bernsteinPolynomial ℝ n i).eval s)

/-- Definitional unfolding of `bernsteinRowVec`. -/
theorem bernsteinRowVec_def (n : ℕ) (s : ℝ) :
    bernsteinRowVec n s =
      WithLp.toLp 2 (fun i : Fin (n + 1) ↦ (bernsteinPolynomial ℝ n i).eval s) := rfl

/-- Coordinate evaluation of `bernsteinRowVec`. -/
@[simp, grind =]
theorem bernsteinRowVec_apply (n : ℕ) (s : ℝ) (i : Fin (n + 1)) :
    bernsteinRowVec n s i = (bernsteinPolynomial ℝ n i).eval s := rfl

/-- Bernstein design matrix $\mathbf{B} \in \mathbb{R}^{m \times (n + 1)}$ with $(j, i)$ entry
$B_{n, i}(t_j)$. -/
@[expose]
noncomputable def bernsteinDesignMatrix (n : ℕ) {m : ℕ} (t : Fin m → ℝ) :
    Matrix (Fin m) (Fin (n + 1)) ℝ :=
  Matrix.of fun (j : Fin m) (i : Fin (n + 1)) ↦ (bernsteinPolynomial ℝ n i).eval (t j)

/-- Definitional unfolding of `bernsteinDesignMatrix`. -/
theorem bernsteinDesignMatrix_def (n : ℕ) {m : ℕ} (t : Fin m → ℝ) :
    bernsteinDesignMatrix n t =
      Matrix.of fun (j : Fin m) (i : Fin (n + 1)) ↦ (bernsteinPolynomial ℝ n i).eval (t j) := rfl

/-- Entry evaluation of `bernsteinDesignMatrix`. -/
@[simp, grind =]
theorem bernsteinDesignMatrix_apply (n : ℕ) {m : ℕ} (t : Fin m → ℝ) (j : Fin m)
    (i : Fin (n + 1)) :
    bernsteinDesignMatrix n t j i = (bernsteinPolynomial ℝ n i).eval (t j) := rfl

/-- Continuous linear Bernstein design operator
$\mathbf{B} : \mathbb{R}^{n+1} \to_L \mathbb{R}^m$ associated with `bernsteinDesignMatrix n t`. -/
@[expose]
noncomputable def bernsteinDesignOp (n : ℕ) {m : ℕ} (t : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  (Matrix.toEuclideanLin (bernsteinDesignMatrix n t)).toContinuousLinearMap

/-- Definitional unfolding of `bernsteinDesignOp`. -/
theorem bernsteinDesignOp_def (n : ℕ) {m : ℕ} (t : Fin m → ℝ) :
    bernsteinDesignOp n t =
      (Matrix.toEuclideanLin (bernsteinDesignMatrix n t)).toContinuousLinearMap := rfl

/-- Coordinate action `(bernsteinDesignOp n t z) j = bezierCoord n z (t j)`. -/
@[simp, grind =]
theorem bernsteinDesignOp_apply (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin m) :
    bernsteinDesignOp n t z j = bezierCoord n z (t j) := by
  rw [bernsteinDesignOp_def, LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply,
    PiLp.toLp_apply, bezierCoord_apply]
  simp only [Matrix.mulVec, dotProduct, bernsteinDesignMatrix_apply]

/-- Row inner-product representation `⟪bernsteinRowVec n (t j), z⟫_ℝ = bernsteinDesignOp n t z j`.
-/
theorem inner_bernsteinRowVec_eq_bernsteinDesignOp (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) (j : Fin m) :
    ⟪bernsteinRowVec n (t j), z⟫_ℝ = bernsteinDesignOp n t z j := by
  rw [PiLp.inner_apply, bernsteinDesignOp_apply, bezierCoord_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, bernsteinRowVec_apply, mul_comm]

/-- Adjoint `(bernsteinDesignOp n t).adjoint` induced by `(bernsteinDesignMatrix n t)ᵀ`. -/
theorem bernsteinDesignOp_adjoint_eq_toEuclideanLin_transpose (n : ℕ) {m : ℕ} (t : Fin m → ℝ) :
    (bernsteinDesignOp n t).adjoint =
      (Matrix.toEuclideanLin (bernsteinDesignMatrix n t)ᵀ).toContinuousLinearMap := by
  rw [bernsteinDesignOp_def, ← LinearMap.adjoint_toContinuousLinearMap,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Coordinate action of `(bernsteinDesignOp n t).adjoint` via `(bernsteinDesignMatrix n t)ᵀ`. -/
@[simp, grind =]
theorem bernsteinDesignOp_adjoint_apply (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (y : EuclideanSpace ℝ (Fin m)) (i : Fin (n + 1)) :
    (bernsteinDesignOp n t).adjoint y i = ∑ j : Fin m, (bernsteinDesignMatrix n t)ᵀ i j * y j := by
  rw [bernsteinDesignOp_adjoint_eq_toEuclideanLin_transpose, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLpLin_apply, PiLp.toLp_apply]; rfl

/-- Fixed-$x$ mean squared error objective
$f(\mathbf{z}) = \frac{1}{m} \Vert \mathbf{c} - \mathbf{B}\mathbf{z} \Vert_2^2$. -/
@[expose]
noncomputable def bezierFixedXMseObj {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ)
    (t : Fin m → ℝ) (z : EuclideanSpace ℝ (Fin (n + 1))) : ℝ :=
  (1 / (m : ℝ)) * ‖empiricalCdfVec X - bernsteinDesignOp n t z‖ ^ 2

/-- Definitional unfolding of `bezierFixedXMseObj`. -/
theorem bezierFixedXMseObj_def {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ) (t : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    bezierFixedXMseObj X n t z =
      (1 / (m : ℝ)) * ‖empiricalCdfVec X - bernsteinDesignOp n t z‖ ^ 2 := rfl

/-- Agreement between `bezierFixedXMseObj` and `bezierMseObj`. -/
theorem bezierFixedXMseObj_eq_bezierMseObj {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ)
    (t : Fin m → ℝ) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    bezierFixedXMseObj X n t z = bezierMseObj X n z t := by
  rw [bezierFixedXMseObj_def, bezierMseObj_apply, PiLp.norm_sq_eq_of_L2]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.sub_apply, empiricalCdfVec_apply, bernsteinDesignOp_apply, Real.norm_eq_abs, sq_abs]

/-- Nonnegativity of `bezierFixedXMseObj`. -/
theorem bezierFixedXMseObj_nonneg {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ) (t : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) : 0 ≤ bezierFixedXMseObj X n t z := by
  rw [bezierFixedXMseObj_def]; positivity

/-- Continuity of `bezierFixedXMseObj X n t`. -/
theorem continuous_bezierFixedXMseObj {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ) (t : Fin m → ℝ) :
    Continuous (bezierFixedXMseObj X n t) := by
  have hfn : bezierFixedXMseObj X n t =
      fun z ↦ (1 / (m : ℝ)) * ‖empiricalCdfVec X - bernsteinDesignOp n t z‖ ^ 2 := rfl
  rw [hfn]; fun_prop

/-- `bezierMonotoneZ n` is closed. -/
theorem isClosed_bezierMonotoneZ (n : ℕ) : IsClosed (bezierMonotoneZ n) := by
  rw [bezierMonotoneZ_def]; exact isClosed_monotoneEndpointSet n 0 1

/-- `bezierMonotoneZ n` is convex over `ℝ`. -/
theorem convex_bezierMonotoneZ (n : ℕ) : Convex ℝ (bezierMonotoneZ n) := by
  rw [bezierMonotoneZ_def]; exact convex_monotoneEndpointSet n 0 1

/-- `bezierMonotoneZ n` is compact. -/
theorem isCompact_bezierMonotoneZ (n : ℕ) : IsCompact (bezierMonotoneZ n) := by
  rw [bezierMonotoneZ_def]; exact isCompact_monotoneEndpointSet n 0 1

/-- For `1 ≤ n`, `bezierMonotoneZ n` is nonempty. -/
theorem nonempty_bezierMonotoneZ {n : ℕ} (hn : 1 ≤ n) : (bezierMonotoneZ n).Nonempty := by
  rw [bezierMonotoneZ_def]; exact nonempty_monotoneEndpointSet hn (by norm_num : (0 : ℝ) ≤ 1)

/-- Feasibility embedding: fixing `x ∈ monotoneEndpointSet n a b` (`a < b`) with `X j ∈ [a, b]`
and `t j = bezierParamInv n x (X j)` yields a feasible triple `((x, z), t)` for every
`z ∈ bezierMonotoneZ n`. -/
theorem mem_bezierMonotoneSet_and_param_of_fixed_x {m n : ℕ} {a b : ℝ} (hab : a < b)
    {X : Fin m → ℝ} (hX : ∀ j : Fin m, X j ∈ Set.Icc a b)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ monotoneEndpointSet n a b)
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ bezierMonotoneZ n) :
    let t : Fin m → ℝ := fun j ↦ bezierParamInv n x (X j)
    (x, z) ∈ bezierMonotoneSet n a b ∧ (x, z) ∈ bezierValidSet n a b ∧
      ∀ j : Fin m, t j ∈ Set.Icc (0 : ℝ) 1 ∧ bezierCoord n x (t j) = X j := by
  intro t
  have hxz_mono : (x, z) ∈ bezierMonotoneSet n a b := (mem_bezierMonotoneSet_iff).mpr ⟨hx, hz⟩
  have hxz_valid : (x, z) ∈ bezierValidSet n a b :=
    bezierMonotoneSet_subset_bezierValidSet hab hxz_mono
  exact ⟨hxz_mono, hxz_valid, fun j ↦
    ⟨bezierParamInv_mem_Icc hxz_valid (hX j), bezierCoord_bezierParamInv hxz_valid (hX j)⟩⟩

/-- Restriction inequality: any lower bound `L` on the joint restricted MSE over `bezierMonotoneSet`
also lower-bounds `bezierFixedXMseObj X n (fun j ↦ bezierParamInv n x (X j)) z`. -/
theorem le_bezierFixedXMseObj_of_le_restricted {m n : ℕ} [NeZero m] {a b L : ℝ} (hab : a < b)
    {X : Fin m → ℝ} (hX : ∀ j : Fin m, X j ∈ Set.Icc a b)
    {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ monotoneEndpointSet n a b)
    (hL : ∀ (x' z' : EuclideanSpace ℝ (Fin (n + 1))) (t' : Fin m → ℝ),
      (x', z') ∈ bezierMonotoneSet n a b →
      (∀ j : Fin m, t' j ∈ Set.Icc (0 : ℝ) 1 ∧ bezierCoord n x' (t' j) = X j) →
      L ≤ bezierMseObj X n z' t')
    {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ bezierMonotoneZ n) :
    L ≤ bezierFixedXMseObj X n (fun j ↦ bezierParamInv n x (X j)) z := by
  obtain ⟨hxz_mono, _, ht⟩ := mem_bezierMonotoneSet_and_param_of_fixed_x hab hX hx hz
  rw [bezierFixedXMseObj_eq_bezierMseObj]
  exact hL x z (fun j ↦ bezierParamInv n x (X j)) hxz_mono ht

/-- Empirical `(i / n)`-quantile control-point vector $x_i = X_{\lfloor i (m - 1) / n \rfloor}$
from Section 3.3 for a sorted sample $X : \mathrm{Fin}\, m \to \mathbb{R}$ ($m \ge 1$). -/
@[expose]
noncomputable def empiricalQuantileCoords {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ) :
    EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 fun i : Fin (n + 1) ↦
    X ⟨((i : ℕ) * (m - 1)) / n, by
      have hm : 1 ≤ m := NeZero.one_le
      rcases eq_or_ne n 0 with rfl | hn
      · simp; omega
      · have hle : ((i : ℕ) * (m - 1)) / n ≤ m - 1 := by
          rw [Nat.div_le_iff_le_mul_add_pred (Nat.pos_of_ne_zero hn)]
          have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
          nlinarith
        omega⟩

/-- Definitional unfolding of `empiricalQuantileCoords`. -/
lemma empiricalQuantileCoords_def {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ) :
    empiricalQuantileCoords X n =
      WithLp.toLp 2 fun i : Fin (n + 1) ↦
        X ⟨((i : ℕ) * (m - 1)) / n, by
          have hm : 1 ≤ m := NeZero.one_le
          rcases eq_or_ne n 0 with rfl | hn
          · simp; omega
          · have hle : ((i : ℕ) * (m - 1)) / n ≤ m - 1 := by
              rw [Nat.div_le_iff_le_mul_add_pred (Nat.pos_of_ne_zero hn)]
              have hi : (i : ℕ) ≤ n := Nat.lt_succ_iff.mp i.isLt
              nlinarith
            omega⟩ := rfl

/-- For a sorted sample `Monotone X` ($m \ge 1$) and any degree $n \ge 1$, the empirical quantile
control points `empiricalQuantileCoords X n` belong to `monotoneEndpointSet n (X 0) (X ⟨m - 1, _⟩)`.
-/
theorem empiricalQuantileCoords_mem_monotoneEndpointSet {m n : ℕ} [NeZero m] (hn : 1 ≤ n)
    {X : Fin m → ℝ} (hX_mono : Monotone X) :
    empiricalQuantileCoords X n ∈
      monotoneEndpointSet n (X 0) (X ⟨m - 1, Nat.sub_lt (NeZero.pos m) Nat.one_pos⟩) := by
  refine ⟨?_, ?_, fun i ↦ ?_⟩
  · simp [empiricalQuantileCoords_def]
  · simp only [empiricalQuantileCoords_def, WithLp.ofLp_toLp, Fin.val_last,
      Nat.mul_div_cancel_left _ (by omega : 0 < n)]
  · simp only [empiricalQuantileCoords_def, WithLp.ofLp_toLp, Fin.val_succ, Fin.val_castSucc]
    refine hX_mono (Fin.mk_le_mk.mpr ?_)
    exact Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ _))

end LeastSquaresFormulation

/-! ### Section 2: Gradient, Hessian, convexity, and spectral smoothness -/

section GradientHessianSmoothness

/-- Gradient $\nabla f(\mathbf{z}) = \frac{2}{m} \mathbf{B}^\top(\mathbf{B}\mathbf{z} -
\mathbf{c})$ of `bezierFixedXMseObj X n t`. -/
@[expose]
noncomputable def bezierFixedXMseGrad {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ)
    (t : Fin m → ℝ) (z : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (2 / (m : ℝ)) • (bernsteinDesignOp n t).adjoint (bernsteinDesignOp n t z - empiricalCdfVec X)

/-- Definitional unfolding of `bezierFixedXMseGrad`. -/
theorem bezierFixedXMseGrad_def {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ) (t : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    bezierFixedXMseGrad X n t z = (2 / (m : ℝ)) •
      (bernsteinDesignOp n t).adjoint (bernsteinDesignOp n t z - empiricalCdfVec X) := rfl

/-- Coordinate representation of `bezierFixedXMseGrad`. -/
theorem bezierFixedXMseGrad_apply {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ) (t : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin (n + 1)) :
    bezierFixedXMseGrad X n t z i = (2 / (m : ℝ)) * ∑ j : Fin m,
      (bernsteinDesignMatrix n t)ᵀ i j *
        (bezierCoord n z (t j) - empiricalCdfOfFintype X (X j)) := by
  rw [bezierFixedXMseGrad_def, PiLp.smul_apply, smul_eq_mul, bernsteinDesignOp_adjoint_apply]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [PiLp.sub_apply, bernsteinDesignOp_apply, empiricalCdfVec_apply]

/-- Constant Hessian operator $\nabla^2 f(\mathbf{z}) = \frac{2}{m}\mathbf{B}^\top\mathbf{B}$. -/
@[expose]
noncomputable def bezierFixedXMseHessian (n : ℕ) {m : ℕ} (t : Fin m → ℝ) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  (2 / (m : ℝ)) • ((bernsteinDesignOp n t).adjoint.comp (bernsteinDesignOp n t))

/-- Definitional unfolding of `bezierFixedXMseHessian`. -/
theorem bezierFixedXMseHessian_def (n : ℕ) {m : ℕ} (t : Fin m → ℝ) :
    bezierFixedXMseHessian n t =
      (2 / (m : ℝ)) • ((bernsteinDesignOp n t).adjoint.comp (bernsteinDesignOp n t)) := rfl

/-- Evaluation of `bezierFixedXMseHessian`. -/
@[simp, grind =]
theorem bezierFixedXMseHessian_apply (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    bezierFixedXMseHessian n t v =
      (2 / (m : ℝ)) • (bernsteinDesignOp n t).adjoint (bernsteinDesignOp n t v) := rfl

private lemma gramMatrix_toEuclideanLin (n : ℕ) {m : ℕ} (t : Fin m → ℝ) :
    ((bernsteinDesignMatrix n t)ᵀ * bernsteinDesignMatrix n t).toEuclideanLin =
      (((bernsteinDesignOp n t).adjoint.comp (bernsteinDesignOp n t) :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
      EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) := by
  ext v i
  change (((bernsteinDesignMatrix n t)ᵀ * bernsteinDesignMatrix n t) *ᵥ v.ofLp) i =
    (bernsteinDesignOp n t).adjoint (bernsteinDesignOp n t v) i
  rw [← Matrix.mulVec_mulVec, bernsteinDesignOp_adjoint_apply]
  simp only [Matrix.mulVec, dotProduct, bernsteinDesignOp_apply, bezierCoord_apply,
    bernsteinDesignMatrix_apply]

/-- Matrix-operator representation of `bezierFixedXMseHessian n t` as the Euclidean
linear map of $\frac{2}{m} \mathbf{B}^\top \mathbf{B}$. -/
theorem bezierFixedXMseHessian_eq_toEuclideanLin (n : ℕ) {m : ℕ} (t : Fin m → ℝ) :
    (bezierFixedXMseHessian n t :
        EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))) =
      Matrix.toEuclideanLin
        ((2 / (m : ℝ)) • ((bernsteinDesignMatrix n t)ᵀ * bernsteinDesignMatrix n t)) := by
  rw [map_smul, gramMatrix_toEuclideanLin]; rfl

/-- Exact quadratic Taylor identity:
$f(\mathbf{w}) - f(\mathbf{z}) - \langle \nabla f(\mathbf{z}), \mathbf{w} - \mathbf{z} \rangle =
\frac{1}{m} \Vert \mathbf{B}(\mathbf{w} - \mathbf{z}) \Vert_2^2$. -/
theorem bezierFixedXMseObj_sub_sub_inner_grad {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ)
    (t : Fin m → ℝ) (z w : EuclideanSpace ℝ (Fin (n + 1))) :
    bezierFixedXMseObj X n t w - bezierFixedXMseObj X n t z -
        ⟪bezierFixedXMseGrad X n t z, w - z⟫_ℝ =
      (1 / (m : ℝ)) * ‖bernsteinDesignOp n t (w - z)‖ ^ 2 := by
  set B := bernsteinDesignOp n t; set r := empiricalCdfVec X - B z
  have hrw : empiricalCdfVec X - B w = r - B (w - z) := by rw [map_sub]; dsimp only [r]; abel
  have hnorm := norm_sub_sq_real r (B (w - z))
  have hgrad : ⟪bezierFixedXMseGrad X n t z, w - z⟫_ℝ = -(2 / (m : ℝ)) * ⟪r, B (w - z)⟫_ℝ := by
    rw [bezierFixedXMseGrad_def, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left B,
      show B z - empiricalCdfVec X = -r by dsimp only [r]; abel, inner_neg_left]; ring
  rw [bezierFixedXMseObj_def, bezierFixedXMseObj_def, hrw, hnorm, hgrad]; ring

/-- Global convexity of `bezierFixedXMseObj X n t` on `Set.univ`. -/
theorem convexOn_univ_bezierFixedXMseObj {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ)
    (t : Fin m → ℝ) : ConvexOn ℝ Set.univ (bezierFixedXMseObj X n t) := by
  refine ⟨convex_univ, fun z _ w _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]; set u := a • z + b • w
  have hz := bezierFixedXMseObj_sub_sub_inner_grad X n t u z
  have hw := bezierFixedXMseObj_sub_sub_inner_grad X n t u w
  have hz_nn : 0 ≤ (1 / (m : ℝ)) * ‖bernsteinDesignOp n t (z - u)‖ ^ 2 := by positivity
  have hw_nn : 0 ≤ (1 / (m : ℝ)) * ‖bernsteinDesignOp n t (w - u)‖ ^ 2 := by positivity
  have hcomb : a • (z - u) + b • (w - u) = 0 := by
    calc a • (z - u) + b • (w - u) = (a • z + b • w) - (a + b) • u := by module
      _ = 0 := by rw [hab, one_smul, sub_self]
  have hinner : a * ⟪bezierFixedXMseGrad X n t u, z - u⟫_ℝ +
      b * ⟪bezierFixedXMseGrad X n t u, w - u⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hcomb]
    exact inner_zero_right _
  have hsum : a * bezierFixedXMseObj X n t u + b * bezierFixedXMseObj X n t u =
      bezierFixedXMseObj X n t u := by rw [← add_mul, hab, one_mul]
  nlinarith

/-- Convexity of `bezierFixedXMseObj X n t` on `bezierMonotoneZ n`. -/
theorem convexOn_bezierMonotoneZ_bezierFixedXMseObj {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ)
    (t : Fin m → ℝ) : ConvexOn ℝ (bezierMonotoneZ n) (bezierFixedXMseObj X n t) :=
  (convexOn_univ_bezierFixedXMseObj X n t).subset (Set.subset_univ _) (convex_bezierMonotoneZ n)

/-- Existence of a global minimizer on `bezierMonotoneZ n` for `1 ≤ n`. -/
theorem exists_isMinOn_bezierFixedXMseObj {m : ℕ} [NeZero m] (X : Fin m → ℝ) {n : ℕ} (hn : 1 ≤ n)
    (t : Fin m → ℝ) :
    ∃ zStar ∈ bezierMonotoneZ n, IsMinOn (bezierFixedXMseObj X n t) (bezierMonotoneZ n) zStar :=
  (isCompact_bezierMonotoneZ n).exists_isMinOn (nonempty_bezierMonotoneZ hn)
    (continuous_bezierFixedXMseObj X n t).continuousOn

/-- Fréchet differentiability of `bezierFixedXMseObj X n t`. -/
theorem hasFDerivAt_bezierFixedXMseObj {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ) (t : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    HasFDerivAt (bezierFixedXMseObj X n t) (innerSL ℝ (bezierFixedXMseGrad X n t z)) z := by
  set B := bernsteinDesignOp n t
  set r : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin m) :=
    fun u ↦ empiricalCdfVec X - B u
  have hr : HasFDerivAt r (-B) z := B.hasFDerivAt.const_sub (empiricalCdfVec X)
  have hobj : HasFDerivAt (bezierFixedXMseObj X n t)
      ((1 / (m : ℝ)) • ((2 • innerSL ℝ (r z)).comp (-B))) z :=
    ((hasStrictFDerivAt_norm_sq (r z)).hasFDerivAt.comp z hr).const_smul (1 / (m : ℝ))
  refine hobj.congr_fderiv ?_; ext v
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply, FunLike.coe_neg,
    Pi.neg_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, inner_neg_right,
    bezierFixedXMseGrad_def, real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
  rw [show B z - empiricalCdfVec X = -r z by dsimp only [r]; abel, inner_neg_left]; ring

/-- `HasGradientAt` for `bezierFixedXMseObj X n t` with `bezierFixedXMseGrad`. -/
theorem hasGradientAt_bezierFixedXMseObj {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ)
    (t : Fin m → ℝ) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    HasGradientAt (bezierFixedXMseObj X n t) (bezierFixedXMseGrad X n t z) z := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hdual : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin (n + 1))))
      (bezierFixedXMseGrad X n t z) = innerSL ℝ (bezierFixedXMseGrad X n t z) := by ext v; simp
  rw [hdual]; exact hasFDerivAt_bezierFixedXMseObj X n t z

/-- Identification of Mathlib's `gradient (bezierFixedXMseObj X n t) z`. -/
theorem gradient_bezierFixedXMseObj {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ) (t : Fin m → ℝ)
    (z : EuclideanSpace ℝ (Fin (n + 1))) :
    gradient (bezierFixedXMseObj X n t) z = bezierFixedXMseGrad X n t z :=
  (hasGradientAt_bezierFixedXMseObj X n t z).gradient

/-- Fréchet differentiability of `bezierFixedXMseGrad` with derivative
`bezierFixedXMseHessian n t`. -/
theorem hasFDerivAt_bezierFixedXMseGrad {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ)
    (t : Fin m → ℝ) (z : EuclideanSpace ℝ (Fin (n + 1))) :
    HasFDerivAt (bezierFixedXMseGrad X n t) (bezierFixedXMseHessian n t) z := by
  have hlin : bezierFixedXMseGrad X n t =
      fun u ↦ bezierFixedXMseHessian n t u -
        (2 / (m : ℝ)) • (bernsteinDesignOp n t).adjoint (empiricalCdfVec X) := by
    ext u i; rw [bezierFixedXMseGrad_def, bezierFixedXMseHessian_apply, map_sub, smul_sub]
  rw [hlin]; exact (bezierFixedXMseHessian n t).hasFDerivAt.sub_const _

/-- Linear gradient-difference formula
`bezierFixedXMseGrad X n t w - bezierFixedXMseGrad X n t z = bezierFixedXMseHessian n t (w - z)`.
-/
theorem bezierFixedXMseGrad_sub_eq_hessian {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ)
    (t : Fin m → ℝ) (w z : EuclideanSpace ℝ (Fin (n + 1))) :
    bezierFixedXMseGrad X n t w - bezierFixedXMseGrad X n t z =
      bezierFixedXMseHessian n t (w - z) := by
  rw [bezierFixedXMseGrad_def, bezierFixedXMseGrad_def, bezierFixedXMseHessian_apply, ← smul_sub,
    ← map_sub, sub_sub_sub_cancel_right, ← map_sub]

/-- Bilinear form of `bezierFixedXMseHessian`. -/
theorem inner_bezierFixedXMseHessian_eq (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (u v : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪u, bezierFixedXMseHessian n t v⟫_ℝ =
      (2 / (m : ℝ)) * ⟪bernsteinDesignOp n t u, bernsteinDesignOp n t v⟫_ℝ := by
  rw [bezierFixedXMseHessian_apply, real_inner_smul_right, ContinuousLinearMap.adjoint_inner_right]

/-- Quadratic form `⟪v, bezierFixedXMseHessian n t v⟫_ℝ = (2 / m) * ‖bernsteinDesignOp n t v‖ ^ 2`.
-/
theorem inner_self_bezierFixedXMseHessian_eq (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (v : EuclideanSpace ℝ (Fin (n + 1))) :
    ⟪v, bezierFixedXMseHessian n t v⟫_ℝ = (2 / (m : ℝ)) * ‖bernsteinDesignOp n t v‖ ^ 2 := by
  rw [inner_bezierFixedXMseHessian_eq, real_inner_self_eq_norm_sq]

/-- Positive semidefiniteness of `bezierFixedXMseHessian`. -/
theorem inner_self_bezierFixedXMseHessian_nonneg (n : ℕ) {m : ℕ} (t : Fin m → ℝ)
    (v : EuclideanSpace ℝ (Fin (n + 1))) : 0 ≤ ⟪v, bezierFixedXMseHessian n t v⟫_ℝ := by
  rw [inner_self_bezierFixedXMseHessian_eq]; positivity

/-- Symmetry of `bezierFixedXMseHessian n t` as a linear map. -/
theorem isSymmetric_bezierFixedXMseHessian (n : ℕ) {m : ℕ} (t : Fin m → ℝ) :
    (bezierFixedXMseHessian n t :
      EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))).IsSymmetric := by
  intro u v; change ⟪bezierFixedXMseHessian n t u, v⟫_ℝ = ⟪u, bezierFixedXMseHessian n t v⟫_ℝ
  rw [real_inner_comm, inner_bezierFixedXMseHessian_eq, inner_bezierFixedXMseHessian_eq,
    real_inner_comm]

/-- Self-adjointness of `bezierFixedXMseHessian n t`. -/
theorem isSelfAdjoint_bezierFixedXMseHessian (n : ℕ) {m : ℕ} (t : Fin m → ℝ) :
    IsSelfAdjoint (bezierFixedXMseHessian n t) :=
  (isSymmetric_bezierFixedXMseHessian n t).isSelfAdjoint

/-- Positivity (symmetric and positive semidefinite) of `bezierFixedXMseHessian`. -/
theorem isPositive_bezierFixedXMseHessian (n : ℕ) {m : ℕ} (t : Fin m → ℝ) :
    (bezierFixedXMseHessian n t).IsPositive :=
  ⟨isSymmetric_bezierFixedXMseHessian n t, fun x ↦ by
    simpa [ContinuousLinearMap.reApplyInnerSelf_apply, real_inner_comm] using
      inner_self_bezierFixedXMseHessian_nonneg n t x⟩

/-- Positive semidefiniteness of `(bernsteinDesignMatrix n t)ᵀ * bernsteinDesignMatrix n t`. -/
theorem posSemidef_bernsteinDesignMatrix_transpose_mul (n : ℕ) {m : ℕ} (t : Fin m → ℝ) :
    ((bernsteinDesignMatrix n t)ᵀ * bernsteinDesignMatrix n t).PosSemidef := by
  rw [← Matrix.isPositive_toEuclideanLin_iff, gramMatrix_toEuclideanLin]
  refine ⟨fun u v ↦ ?_, fun v ↦ ?_⟩
  · change ⟪(bernsteinDesignOp n t).adjoint (bernsteinDesignOp n t u), v⟫_ℝ =
      ⟪u, (bernsteinDesignOp n t).adjoint (bernsteinDesignOp n t v)⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
  · simp only [RCLike.re_to_real]
    change 0 ≤ ⟪(bernsteinDesignOp n t).adjoint (bernsteinDesignOp n t v), v⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]; exact sq_nonneg _

/-- Smoothness constant $\beta = \Vert \nabla^2 f \Vert_{\mathrm{op}} =
\frac{2}{m}\lambda_{\max}(\mathbf{B}^\top \mathbf{B})$ of `bezierFixedXMseObj`. -/
@[expose]
noncomputable def bezierFixedXMseSmoothConst (n : ℕ) {m : ℕ} (t : Fin m → ℝ) : ℝ :=
  ‖bezierFixedXMseHessian n t‖

/-- Definitional unfolding of `bezierFixedXMseSmoothConst`. -/
theorem bezierFixedXMseSmoothConst_def (n : ℕ) {m : ℕ} (t : Fin m → ℝ) :
    bezierFixedXMseSmoothConst n t = ‖bezierFixedXMseHessian n t‖ := rfl

/-- Nonnegativity of `bezierFixedXMseSmoothConst`. -/
theorem bezierFixedXMseSmoothConst_nonneg (n : ℕ) {m : ℕ} (t : Fin m → ℝ) :
    0 ≤ bezierFixedXMseSmoothConst n t := norm_nonneg _

/-- Operator-norm Gram representation `bezierFixedXMseSmoothConst n t = (2 / m) * ‖B† ∘L B‖`. -/
theorem bezierFixedXMseSmoothConst_eq_two_div_m_mul_opNorm_gram (n : ℕ) {m : ℕ}
    (t : Fin m → ℝ) : bezierFixedXMseSmoothConst n t =
      (2 / (m : ℝ)) * ‖(bernsteinDesignOp n t).adjoint.comp (bernsteinDesignOp n t)‖ := by
  rw [bezierFixedXMseSmoothConst_def, bezierFixedXMseHessian_def, norm_smul,
    Real.norm_of_nonneg (by positivity)]

/-- Operator-norm squared representation
`bezierFixedXMseSmoothConst n t = (2 / m) * ‖bernsteinDesignOp n t‖ ^ 2`. -/
theorem bezierFixedXMseSmoothConst_eq_two_div_m_mul_opNorm_sq (n : ℕ) {m : ℕ}
    (t : Fin m → ℝ) :
    bezierFixedXMseSmoothConst n t = (2 / (m : ℝ)) * ‖bernsteinDesignOp n t‖ ^ 2 := by
  rw [bezierFixedXMseSmoothConst_eq_two_div_m_mul_opNorm_gram,
    ContinuousLinearMap.norm_adjoint_comp_self, sq]

/-- Rayleigh-quotient supremum characterization
$\beta = \sup_{v} \frac{\langle v, \nabla^2 f \, v \rangle}{\Vert v \Vert^2}$. -/
theorem bezierFixedXMseSmoothConst_eq_sSup_rayleigh (n : ℕ) {m : ℕ} (t : Fin m → ℝ) :
    bezierFixedXMseSmoothConst n t =
      sSup (Set.range fun v : EuclideanSpace ℝ (Fin (n + 1)) ↦
        ⟪v, bezierFixedXMseHessian n t v⟫_ℝ / ‖v‖ ^ 2) := by
  rw [bezierFixedXMseSmoothConst_def, (bezierFixedXMseHessian n t).norm_eq_iSup_rayleighQuotient
    (isSymmetric_bezierFixedXMseHessian n t)]
  change (⨆ v : EuclideanSpace ℝ (Fin (n + 1)),
      |(bezierFixedXMseHessian n t).rayleighQuotient v|) = _
  rw [← sSup_range]; congr 2; ext v
  simp only [ContinuousLinearMap.rayleighQuotient, ContinuousLinearMap.reApplyInnerSelf_apply,
    RCLike.re_to_real]
  rw [real_inner_comm, abs_of_nonneg (div_nonneg (inner_self_bezierFixedXMseHessian_nonneg n t v)
    (sq_nonneg _))]

private lemma opNorm_eq_eigenvalues_zero_of_isPositive {d k : ℕ} [NeZero k]
    {T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} (hT : T.IsPositive)
    (hk : Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) = k) :
    ‖T‖ = (hT.isSymmetric : (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _).IsSymmetric).eigenvalues
      hk 0 := by
  let hsymm : (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _).IsSymmetric := hT.isSymmetric
  let b := hsymm.eigenvectorBasis hk; let lam := hsymm.eigenvalues hk
  have hT_lin : (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).IsPositive :=
    ⟨hT.1, hT.2⟩
  have hlam_nn : ∀ i : Fin k, 0 ≤ lam i := fun i ↦ hT_lin.nonneg_eigenvalues hk i
  have hlam_le : ∀ i : Fin k, lam i ≤ lam 0 := fun i ↦ hsymm.eigenvalues_antitone hk (Fin.zero_le i)
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound T (hlam_nn 0) fun v ↦ ?_
    have hv_sq : ‖T v‖ ^ 2 ≤ (lam 0 * ‖v‖) ^ 2 := by
      have hTv : ‖T v‖ ^ 2 = ∑ i : Fin k, (lam i * b.repr v i) ^ 2 := by
        rw [← b.repr.norm_map (T v), PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Real.norm_eq_abs, sq_abs]
        exact congrArg (· ^ 2) (hsymm.eigenvectorBasis_apply_self_apply hk v i)
      have hv : ‖v‖ ^ 2 = ∑ i : Fin k, (b.repr v i) ^ 2 := by
        rw [← b.repr.norm_map v, PiLp.norm_sq_eq_of_L2]
        refine Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
      rw [hTv, mul_pow, hv, Finset.mul_sum]; refine Finset.sum_le_sum fun i _ ↦ ?_; rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hlam_nn i) (hlam_le i) 2) (sq_nonneg _)
    exact (abs_le_of_sq_le_sq' hv_sq (mul_nonneg (hlam_nn 0) (norm_nonneg v))).2
  · have hnorm_b0 : ‖b 0‖ = 1 := b.orthonormal.1 0
    have h : (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] _) (b 0) = lam 0 • b 0 :=
      hsymm.apply_eigenvectorBasis hk 0
    have hnorm_Tb0 : ‖T (b 0)‖ = lam 0 := by
      calc ‖T (b 0)‖ = ‖lam 0 • b 0‖ := congrArg (‖·‖) h
        _ = lam 0 := by rw [norm_smul, Real.norm_of_nonneg (hlam_nn 0), hnorm_b0, mul_one]
    calc lam 0 = ‖T (b 0)‖ := hnorm_Tb0.symm
      _ ≤ ‖T‖ * ‖b 0‖ := T.le_opNorm _
      _ = ‖T‖ := by rw [hnorm_b0, mul_one]

/-- Maximum-eigenvalue characterization on the Hessian: `bezierFixedXMseSmoothConst n t` equals
the largest eigenvalue `eigenvalues _ 0` of `bezierFixedXMseHessian n t`. -/
theorem bezierFixedXMseSmoothConst_eq_hessian_eigenvalue_max (n : ℕ) {m : ℕ}
    (t : Fin m → ℝ) : bezierFixedXMseSmoothConst n t =
      (isSymmetric_bezierFixedXMseHessian n t).eigenvalues finrank_euclideanSpace_fin 0 := by
  rw [bezierFixedXMseSmoothConst_def]
  exact opNorm_eq_eigenvalues_zero_of_isPositive (isPositive_bezierFixedXMseHessian n t)
    finrank_euclideanSpace_fin

/-- Spectral characterization via the Gram operator $\mathbf{B}^\top \mathbf{B}$:
$\beta = \frac{2}{m} \lambda_{\max}(\mathbf{B}^\top \mathbf{B})$. -/
theorem bezierFixedXMseSmoothConst_eq_two_div_m_mul_gram_eigenvalue_max (n : ℕ) {m : ℕ}
    (t : Fin m → ℝ)
    (hsymm : (((bernsteinDesignOp n t).adjoint.comp (bernsteinDesignOp n t) :
        EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1))) :
      EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))).IsSymmetric) :
    bezierFixedXMseSmoothConst n t =
      (2 / (m : ℝ)) * hsymm.eigenvalues finrank_euclideanSpace_fin 0 ∧
      ∀ i : Fin (n + 1), hsymm.eigenvalues finrank_euclideanSpace_fin i ≤
        hsymm.eigenvalues finrank_euclideanSpace_fin 0 := by
  set G := (bernsteinDesignOp n t).adjoint.comp (bernsteinDesignOp n t)
  have hG_pos : G.IsPositive := ⟨hsymm, fun x ↦ by
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real,
      ContinuousLinearMap.comp_apply, G]
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]; exact sq_nonneg _⟩
  refine ⟨?_, fun i ↦ hsymm.eigenvalues_antitone finrank_euclideanSpace_fin (Fin.zero_le i)⟩
  rw [bezierFixedXMseSmoothConst_eq_two_div_m_mul_opNorm_gram]
  congr 1; exact opNorm_eq_eigenvalues_zero_of_isPositive hG_pos finrank_euclideanSpace_fin

/-- Spectral characterization via the matrix $\mathbf{B}^\top \mathbf{B}$:
`bezierFixedXMseSmoothConst n t = (2 / m) * hM.eigenvalues₀ 0`. -/
theorem bezierFixedXMseSmoothConst_eq_two_div_m_mul_matrix_eigenvalue_max (n : ℕ) {m : ℕ}
    (t : Fin m → ℝ)
    (hM : ((bernsteinDesignMatrix n t)ᵀ * bernsteinDesignMatrix n t).IsHermitian) :
    bezierFixedXMseSmoothConst n t = (2 / (m : ℝ)) * hM.eigenvalues₀ 0 ∧
      ∀ i : Fin (n + 1), hM.eigenvalues i ≤ hM.eigenvalues₀ 0 := by
  set G := (bernsteinDesignOp n t).adjoint.comp (bernsteinDesignOp n t)
  have hMG := gramMatrix_toEuclideanLin n t
  have hG_symm :
      (G : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (n + 1))).IsSymmetric := by
    rw [← hMG]; exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  have hG_pos : G.IsPositive := ⟨hG_symm, fun x ↦ by
    simp only [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real,
      ContinuousLinearMap.comp_apply, G]
    rw [ContinuousLinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]; exact sq_nonneg _⟩
  have heigs : (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvalues finrank_euclideanSpace =
      hG_symm.eigenvalues finrank_euclideanSpace := by
    rw [LinearMap.IsSymmetric.eigenvalues_eq_eigenvalues_iff, hMG]
  refine ⟨?_, fun i ↦ hM.eigenvalues₀_antitone (Fin.zero_le _)⟩
  rw [bezierFixedXMseSmoothConst_eq_two_div_m_mul_opNorm_gram,
    opNorm_eq_eigenvalues_zero_of_isPositive hG_pos finrank_euclideanSpace,
    Matrix.IsHermitian.eigenvalues₀, heigs]

/-- Applying `bernsteinDesignOp n t` to the all-ones vector gives the all-ones vector. -/
theorem bernsteinDesignOp_ones (n : ℕ) {m : ℕ} (t : Fin m → ℝ) (j : Fin m) :
    bernsteinDesignOp n t (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) j = 1 := by
  rw [bernsteinDesignOp_apply, bezierCoord_apply]
  have h1 : ∀ i : Fin (n + 1),
      (bernsteinPolynomial ℝ n i).eval (t j) * (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) i =
      (bernsteinPolynomial ℝ n i).eval (t j) := fun i ↦ mul_one _
  rw [Finset.sum_congr rfl fun i _ ↦ h1 i,
    Fin.sum_univ_eq_sum_range (fun k ↦ (bernsteinPolynomial ℝ n k).eval (t j)),
    ← eval_finsetSum, bernsteinPolynomial.sum, eval_one]

/-- Universal positive lower bound $\frac{2}{n + 1} \le \beta$ on the smoothness constant. -/
theorem two_div_add_one_le_bezierFixedXMseSmoothConst (n : ℕ) {m : ℕ} [NeZero m]
    (t : Fin m → ℝ) : 2 / ((n : ℝ) + 1) ≤ bezierFixedXMseSmoothConst n t := by
  let ones : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hones_sq : ‖ones‖ ^ 2 = (n : ℝ) + 1 := by rw [PiLp.norm_sq_eq_of_L2]; simp [ones]
  have hBon_sq : ‖bernsteinDesignOp n t ones‖ ^ 2 = (m : ℝ) := by
    have hj : ∀ j : Fin m, ‖bernsteinDesignOp n t ones j‖ ^ 2 = 1 := fun j ↦ by
      rw [Real.norm_eq_abs, sq_abs]
      change (bernsteinDesignOp n t (WithLp.toLp 2 fun _ ↦ 1) j) ^ 2 = 1
      rw [bernsteinDesignOp_ones]; norm_num
    rw [PiLp.norm_sq_eq_of_L2]; simp_rw [hj]; simp
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hquad : ⟪ones, bezierFixedXMseHessian n t ones⟫_ℝ = 2 := by
    rw [inner_self_bezierFixedXMseHessian_eq, hBon_sq]; field_simp
  have hcs : ⟪ones, bezierFixedXMseHessian n t ones⟫_ℝ ≤
      bezierFixedXMseSmoothConst n t * ‖ones‖ ^ 2 := by
    calc ⟪ones, bezierFixedXMseHessian n t ones⟫_ℝ
        ≤ ‖ones‖ * ‖bezierFixedXMseHessian n t ones‖ := real_inner_le_norm _ _
      _ ≤ ‖ones‖ * (bezierFixedXMseSmoothConst n t * ‖ones‖) :=
          mul_le_mul_of_nonneg_left ((bezierFixedXMseHessian n t).le_opNorm ones) (norm_nonneg _)
      _ = bezierFixedXMseSmoothConst n t * ‖ones‖ ^ 2 := by ring
  rw [hquad, hones_sq] at hcs; rw [div_le_iff₀ (by positivity)]; linarith

/-- Strict positivity $0 < \beta$ of `bezierFixedXMseSmoothConst`. -/
theorem bezierFixedXMseSmoothConst_pos (n : ℕ) {m : ℕ} [NeZero m] (t : Fin m → ℝ) :
    0 < bezierFixedXMseSmoothConst n t :=
  lt_of_lt_of_le (by positivity) (two_div_add_one_le_bezierFixedXMseSmoothConst n t)

/-- Global $\beta$-Lipschitz continuity of `bezierFixedXMseGrad`. -/
theorem lipschitz_bezierFixedXMseGrad {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ) (t : Fin m → ℝ)
    (w z : EuclideanSpace ℝ (Fin (n + 1))) :
    ‖bezierFixedXMseGrad X n t w - bezierFixedXMseGrad X n t z‖ ≤
      bezierFixedXMseSmoothConst n t * ‖w - z‖ := by
  rw [bezierFixedXMseGrad_sub_eq_hessian, bezierFixedXMseSmoothConst_def]
  exact (bezierFixedXMseHessian n t).le_opNorm (w - z)

/-- `TauCeti.HasLipschitzGrad` witness for `bezierFixedXMseObj`. -/
theorem hasLipschitzGrad_bezierFixedXMseObj {m : ℕ} [NeZero m] (X : Fin m → ℝ) (n : ℕ)
    (t : Fin m → ℝ) : TauCeti.HasLipschitzGrad (bezierFixedXMseSmoothConst n t)
      (bezierFixedXMseObj X n t) (bezierFixedXMseGrad X n t) :=
  ⟨bezierFixedXMseSmoothConst_nonneg n t, hasFDerivAt_bezierFixedXMseObj X n t,
    lipschitz_bezierFixedXMseGrad X n t⟩

end GradientHessianSmoothness

end Papers.arxiv_2606_23841
