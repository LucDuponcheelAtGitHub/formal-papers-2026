module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohammed Alshahrani,
"State-Dependent Metric Projection Neural Network for Variational Inequalities",
arXiv:2607.14519 (v1), https://arxiv.org/abs/2607.14519.
Original paper copyright (c) 2026 Mohammed Alshahrani, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2607_14519.Operators

/-!
# Illustrative Examples: Hypercube Quadratic Programs and Polyhedral Regularized LPs

This module formalizes the illustrative examples from Section 7 and
Appendix A of Mohammed Alshahrani,
*State-Dependent Metric Projection Neural Network for Variational Inequalities*
(`arXiv:2607.14519v1`).

## Main declarations

- **Hypercube feasible set and strongly monotone affine QP**:
  `unitCubeSet`, `unitCubeSet_def`, `mem_unitCubeSet_iff`, `unitCubeSet_nonempty`,
  `isClosed_unitCubeSet`, `convex_unitCubeSet`, `isCompact_unitCubeSet`, `affineQuadrOp`,
  `quadProgramObj`, `isStronglyMonotoneOperatorOn_affineQuadrOp`, `norm_affineQuadrOp_sub_le`,
  `isMinOn_quadProgramObj_iff_isVariationalInequalitySol`,
  `existsUnique_isVariationalInequalitySol_affineQuadrOp`,
  `existsUnique_isMinOn_quadProgramObj`.
- **Smoothly varying diagonal metric & non-degenerate witness**:
  `diagStateMetric`, `posDef_diagStateMetric`, `isStateMetricOn_diagStateMetric`,
  `isUniformMetricBounded_diagStateMetric`, `lipschitzOn_diagStateMetric`,
  `exists_nondegenerate_sdspnn_instance`.
- **Polyhedral regularized LPs, proximal projection & planar rotation metric**:
  `polyhedronSet`, `isClosed_polyhedronSet`, `convex_polyhedronSet`, `regLPObj`, `regLPOp`,
  `isStronglyMonotoneOperatorOn_regLPOp`, `norm_regLPOp_sub_le`,
  `isMinOn_regLPObj_iff_isVariationalInequalitySol`, `regLPObj_eq_half_mul_norm_sq_sub`,
  `regLP_sol_iff_eq_hilbertProjection`, `regLP_sol_eq_hilbertProjection`, `planarRot`,
  `rotStateMetric`, `planarRot_transpose_mul_self`, `posDef_rotStateMetric`,
  `sdMetricInner_rotStateMetric_bounds`, `isUniformMetricBounded_rotStateMetric`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2607.14519v1`):

- Section 7 (`main.tex:1121-1168`): `unitCubeSet`, `affineQuadrOp`, `quadProgramObj`,
  `isMinOn_quadProgramObj_iff_isVariationalInequalitySol`, `diagStateMetric`,
  `isStateMetricOn_diagStateMetric`, `isUniformMetricBounded_diagStateMetric`,
  `lipschitzOn_diagStateMetric`, `exists_nondegenerate_sdspnn_instance`.
- Appendix A (`main.tex:1705-1776`) and Section 8.3, Eq. (13) (`main.tex:1380`):
  `polyhedronSet`, `regLPObj`, `regLPOp`, `regLP_sol_iff_eq_hilbertProjection`,
  `regLP_sol_eq_hilbertProjection`, `planarRot`, `rotStateMetric`,
  `planarRot_transpose_mul_self`, `posDef_rotStateMetric`, `sdMetricInner_rotStateMetric_bounds`,
  `isUniformMetricBounded_rotStateMetric`.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

open Filter Matrix Metric Set Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator NNReal

namespace Papers.arxiv_2607_14519

private lemma toEuclideanCLM_coord {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) M v i = (M *ᵥ v.ofLp) i :=
  rfl

private lemma isMinOn_iff_isVariationalInequalitySol_of_quad_bounds {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_conv : Convex ℝ S)
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {c : ℝ} (hc_nn : 0 ≤ c)
    (hlow : ∀ x y : EuclideanSpace ℝ (Fin n), ⟪F x, y - x⟫_ℝ ≤ f y - f x)
    (hupp : ∀ x y : EuclideanSpace ℝ (Fin n), f y - f x ≤ ⟪F x, y - x⟫_ℝ + c * ‖y - x‖ ^ 2)
    {xbar : EuclideanSpace ℝ (Fin n)} (hxbar : xbar ∈ S) :
    IsMinOn f S xbar ↔ GameTheory.IsVariationalInequalitySol S F xbar := by
  rw [GameTheory.isVariationalInequalitySol_iff]
  refine ⟨fun hmin ↦ ⟨hxbar, fun y hy ↦ ?_⟩, fun ⟨_, hvi⟩ y hy ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    let a : ℝ := ⟪F xbar, y - xbar⟫_ℝ
    let d : ℝ := ‖y - xbar‖ ^ 2
    have hd_nn : 0 ≤ d := sq_nonneg _
    let t : ℝ := min (1 / 2 : ℝ) ((-a) / (c * d + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos (neg_pos.mpr hlt) (by positivity))
    have ht_le_half : t ≤ 1 / 2 := min_le_left _ _
    have hxt_mem : (1 - t) • xbar + t • y ∈ S :=
      hS_conv hxbar hy (by linarith) ht_pos.le (by ring)
    have hxt_sub : ((1 - t) • xbar + t • y) - xbar = t • (y - xbar) := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    have hmin_le : 0 ≤ f ((1 - t) • xbar + t • y) - f xbar := sub_nonneg.mpr (hmin hxt_mem)
    have hub : f ((1 - t) • xbar + t • y) - f xbar ≤ t * a + c * (t ^ 2 * d) := by
      have h0 := hupp xbar ((1 - t) • xbar + t • y)
      rwa [hxt_sub, inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, mul_pow] at h0
    have ht_bound : t * (c * d + 1) ≤ -a :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have ht_sq : c * (t ^ 2 * d) ≤ t * (c * d) := by
      nlinarith [mul_nonneg ht_pos.le hd_nn]
    ring_nf at hub ht_bound ht_sq
    nlinarith
  · change f xbar ≤ f y
    linarith [hlow xbar y, hvi y hy]

/-! ### Section 7: Hypercube Feasible Set and Strongly Monotone Affine QP -/

section HypercubeExample

/-- The unit hypercube $[0, 1]^n \subset \mathbb{R}^n$. -/
@[expose] def unitCubeSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1}

theorem unitCubeSet_def (n : ℕ) :
    unitCubeSet n = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1} := rfl

theorem mem_unitCubeSet_iff {n : ℕ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ unitCubeSet n ↔ ∀ i : Fin n, x i ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

theorem zero_mem_unitCubeSet (n : ℕ) : (0 : EuclideanSpace ℝ (Fin n)) ∈ unitCubeSet n :=
  fun _ ↦ ⟨le_rfl, zero_le_one⟩

theorem unitCubeSet_nonempty (n : ℕ) : (unitCubeSet n).Nonempty := ⟨0, zero_mem_unitCubeSet n⟩

theorem isClosed_unitCubeSet (n : ℕ) : IsClosed (unitCubeSet n) := by
  have heq : unitCubeSet n =
      ⋂ i : Fin n, {x : EuclideanSpace ℝ (Fin n) | x i ∈ Set.Icc (0 : ℝ) 1} := by
    ext x; simp [mem_unitCubeSet_iff]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

theorem convex_unitCubeSet (n : ℕ) : Convex ℝ (unitCubeSet n) := by
  intro x hx y hy a b ha hb hab i
  have hcoord : (a • x + b • y) i = a * x i + b * y i := by simp
  rw [hcoord]
  exact convex_Icc (0 : ℝ) 1 (hx i) (hy i) ha hb hab

theorem isBounded_unitCubeSet (n : ℕ) : Bornology.IsBounded (unitCubeSet n) := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n))]
  refine ⟨Real.sqrt n, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ n := by
    rw [EuclideanSpace.norm_sq_eq]
    calc ∑ i : Fin n, ‖x i‖ ^ 2
        ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ by
          have hi := hx i; rw [Real.norm_of_nonneg hi.1]; nlinarith [hi.1, hi.2]
      _ = n := by simp
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg x)] at hsqrt

theorem isCompact_unitCubeSet (n : ℕ) : IsCompact (unitCubeSet n) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_unitCubeSet n) (isBounded_unitCubeSet n)

/-- Affine variational inequality operator $F(x) := Qx + q$ on `EuclideanSpace ℝ (Fin n)`. -/
@[expose] noncomputable def affineQuadrOp {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (q x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q x + q

theorem affineQuadrOp_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (q x : EuclideanSpace ℝ (Fin n)) :
    affineQuadrOp Q q x = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q x + q := rfl

@[simp, grind =]
theorem affineQuadrOp_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (q x : EuclideanSpace ℝ (Fin n)) :
    affineQuadrOp Q q x = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q x + q := rfl

/-- Quadratic objective $f(x) := \frac{1}{2} x^\top Q x + q^\top x$. -/
@[expose] noncomputable def quadProgramObj {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (q x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 / 2 : ℝ) * sdMetricInner Q x x + ⟪q, x⟫_ℝ

theorem quadProgramObj_def {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (q x : EuclideanSpace ℝ (Fin n)) :
    quadProgramObj Q q x = (1 / 2 : ℝ) * sdMetricInner Q x x + ⟪q, x⟫_ℝ := rfl

@[simp, grind =]
theorem quadProgramObj_apply {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (q x : EuclideanSpace ℝ (Fin n)) :
    quadProgramObj Q q x = (1 / 2 : ℝ) * sdMetricInner Q x x + ⟪q, x⟫_ℝ := rfl

theorem affineQuadrOp_sub {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (q x y : EuclideanSpace ℝ (Fin n)) :
    affineQuadrOp Q q x - affineQuadrOp Q q y =
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q (x - y) := by
  simp only [affineQuadrOp_apply, map_sub]; abel

/-- For symmetric positive-definite `Q`, `affineQuadrOp Q q` is strongly monotone on any set
`S` with positive modulus `lMin > 0`. -/
theorem isStronglyMonotoneOperatorOn_affineQuadrOp {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (q : EuclideanSpace ℝ (Fin n))
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    ∃ lMin : ℝ, 0 < lMin ∧ GameTheory.IsStronglyMonotoneOperatorOn S lMin (affineQuadrOp Q q) := by
  obtain ⟨lMin, lMax, hM⟩ := exists_isMetricOperator_of_posDef hQ
  refine ⟨lMin, hM.pos_lower, fun x _ y _ ↦ ?_⟩
  rw [affineQuadrOp_sub, real_inner_comm]
  exact hM.lower_le (x - y)

/-- Global Lipschitz bound `‖Q‖ + 1` for `affineQuadrOp Q q`. -/
theorem norm_affineQuadrOp_sub_le {n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (q x y : EuclideanSpace ℝ (Fin n)) :
    ‖affineQuadrOp Q q x - affineQuadrOp Q q y‖ ≤ (‖Q‖ + 1) * ‖x - y‖ := by
  rw [affineQuadrOp_sub]
  let Qclm := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q
  calc ‖Qclm (x - y)‖ ≤ ‖Qclm‖ * ‖x - y‖ := ContinuousLinearMap.le_opNorm Qclm (x - y)
    _ = ‖Q‖ * ‖x - y‖ := by rw [Matrix.l2_opNorm_toEuclideanCLM]
    _ ≤ (‖Q‖ + 1) * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]

private lemma quadProgramObj_sub_eq {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.IsHermitian)
    (q x y : EuclideanSpace ℝ (Fin n)) :
    quadProgramObj Q q y - quadProgramObj Q q x =
      ⟪affineQuadrOp Q q x, y - x⟫_ℝ + (1 / 2 : ℝ) * sdMetricInner Q (y - x) (y - x) := by
  have hy : y = x + (y - x) := by abel
  have hquad : sdMetricInner Q y y =
      sdMetricInner Q x x + 2 * sdMetricInner Q x (y - x) + sdMetricInner Q (y - x) (y - x) := by
    conv_lhs => rw [hy]
    rw [sdMetricInner_add_left, sdMetricInner_add_right, sdMetricInner_add_right,
      sdMetricInner_symm hQ (y - x) x]
    ring
  have hlin : ⟪q, y⟫_ℝ - ⟪q, x⟫_ℝ = ⟪q, y - x⟫_ℝ := by rw [← inner_sub_right]
  have hgrad : sdMetricInner Q x (y - x) + ⟪q, y - x⟫_ℝ = ⟪affineQuadrOp Q q x, y - x⟫_ℝ := by
    rw [sdMetricInner_symm hQ, sdMetricInner_def, real_inner_comm, affineQuadrOp_apply,
      inner_add_left]
  simp only [quadProgramObj_apply]
  linarith

/-- First-order optimality equivalence: on a convex set `S` with `Q.PosDef`, `xbar ∈ S` minimizes
`quadProgramObj Q q` over `S` if and only if `xbar` solves `VI(S, affineQuadrOp Q q)`. -/
theorem isMinOn_quadProgramObj_iff_isVariationalInequalitySol {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))} (hS_conv : Convex ℝ S)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (q : EuclideanSpace ℝ (Fin n))
    {xbar : EuclideanSpace ℝ (Fin n)} (hxbar : xbar ∈ S) :
    IsMinOn (quadProgramObj Q q) S xbar ↔
      GameTheory.IsVariationalInequalitySol S (affineQuadrOp Q q) xbar := by
  refine isMinOn_iff_isVariationalInequalitySol_of_quad_bounds hS_conv
    (by positivity : 0 ≤ (1 / 2 : ℝ) * ‖Q‖) (fun x y ↦ ?_) (fun x y ↦ ?_) hxbar
  · have hq := sdMetricInner_self_nonneg hQ (y - x)
    linarith [quadProgramObj_sub_eq hQ.isHermitian q x y]
  · have hle : sdMetricInner Q (y - x) (y - x) ≤ ‖Q‖ * ‖y - x‖ ^ 2 := by
      let Qclm := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) Q
      calc sdMetricInner Q (y - x) (y - x) = ⟪y - x, Qclm (y - x)⟫_ℝ := rfl
        _ ≤ ‖y - x‖ * ‖Qclm (y - x)‖ := real_inner_le_norm _ _
        _ ≤ ‖y - x‖ * (‖Qclm‖ * ‖y - x‖) :=
            mul_le_mul_of_nonneg_left (Qclm.le_opNorm _) (norm_nonneg _)
        _ = ‖Q‖ * ‖y - x‖ ^ 2 := by rw [Matrix.l2_opNorm_toEuclideanCLM]; ring
    linarith [quadProgramObj_sub_eq hQ.isHermitian q x y]

/-- Existence and uniqueness of the variational inequality solution for `affineQuadrOp Q q` over a
nonempty closed convex set `S` when `Q.PosDef`. -/
theorem existsUnique_isVariationalInequalitySol_affineQuadrOp {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (q : EuclideanSpace ℝ (Fin n)) :
    ∃! xbar : EuclideanSpace ℝ (Fin n),
      GameTheory.IsVariationalInequalitySol S (affineQuadrOp Q q) xbar := by
  obtain ⟨lMin, hlMin_pos, hstrong⟩ := isStronglyMonotoneOperatorOn_affineQuadrOp hQ q S
  let L : ℝ := max lMin (‖Q‖ + 1)
  have hlip : ∀ x ∈ S, ∀ y ∈ S,
      ‖affineQuadrOp Q q x - affineQuadrOp Q q y‖ ≤ L * ‖x - y‖ := fun x _ y _ ↦
    (norm_affineQuadrOp_sub_le Q q x y).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  exact GameTheory.existsUnique_isVariationalInequalitySol_of_stronglyMonotone
    hS_ne hS_closed.isComplete hS_conv hlMin_pos (le_max_left _ _) hstrong hlip

/-- Existence and uniqueness of the global minimizer of `quadProgramObj Q q` over a nonempty
closed convex set `S` when `Q.PosDef`. -/
theorem existsUnique_isMinOn_quadProgramObj {n : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin n))}
    (hS_ne : S.Nonempty) (hS_closed : IsClosed S) (hS_conv : Convex ℝ S)
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (q : EuclideanSpace ℝ (Fin n)) :
    ∃! xbar : EuclideanSpace ℝ (Fin n), xbar ∈ S ∧ IsMinOn (quadProgramObj Q q) S xbar := by
  obtain ⟨xbar, hxbar_vi, huniq⟩ :=
    existsUnique_isVariationalInequalitySol_affineQuadrOp hS_ne hS_closed hS_conv hQ q
  refine ⟨xbar, ⟨hxbar_vi.mem,
    (isMinOn_quadProgramObj_iff_isVariationalInequalitySol hS_conv hQ q hxbar_vi.mem).mpr hxbar_vi⟩,
    fun y ⟨hy_mem, hy_min⟩ ↦ huniq y
      ((isMinOn_quadProgramObj_iff_isVariationalInequalitySol hS_conv hQ q hy_mem).mp hy_min)⟩

end HypercubeExample

/-! ### Section 7: Smoothly Varying Diagonal Metric and Non-Degenerate Witness -/

section DiagonalMetricExample

/-- Smoothly varying diagonal state-dependent metric
$M(x) := \mathrm{diag}(m_1(x), \dots, m_n(x))$ with
$m_i(x) := m_{\min} + (m_{\max} - m_{\min})(4 x_i (1 - x_i))$. -/
@[expose] noncomputable def diagStateMetric {n : ℕ} (mMin mMax : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ mMin + (mMax - mMin) * (4 * x i * (1 - x i)))

theorem diagStateMetric_def {n : ℕ} (mMin mMax : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    diagStateMetric mMin mMax x =
      Matrix.diagonal (fun i ↦ mMin + (mMax - mMin) * (4 * x i * (1 - x i))) := rfl

@[simp, grind =]
theorem diagStateMetric_apply_diag {n : ℕ} (mMin mMax : ℝ) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) :
    diagStateMetric mMin mMax x i i = mMin + (mMax - mMin) * (4 * x i * (1 - x i)) := by
  simp [diagStateMetric_def]

@[simp, grind =]
theorem diagStateMetric_apply_of_ne {n : ℕ} (mMin mMax : ℝ) (x : EuclideanSpace ℝ (Fin n))
    {i j : Fin n} (hij : i ≠ j) : diagStateMetric mMin mMax x i j = 0 := by
  simp [diagStateMetric_def, hij]

/-- Elementary quadratic bump bound $0 \le 4t(1-t) \le 1$ on $[0, 1]$. -/
theorem four_mul_mul_one_sub_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    4 * t * (1 - t) ∈ Set.Icc (0 : ℝ) 1 := by
  rcases ht with ⟨ht0, ht1⟩; exact ⟨by nlinarith, by nlinarith [sq_nonneg (2 * t - 1)]⟩

/-- Diagonal entry bounds $m_{\min} \le m_i(x) \le m_{\max}$ on the unit hypercube $[0, 1]^n$. -/
theorem diagStateMetric_entry_mem_Icc {n : ℕ} {mMin mMax : ℝ} (hm_le : mMin ≤ mMax)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ unitCubeSet n) (i : Fin n) :
    mMin + (mMax - mMin) * (4 * x i * (1 - x i)) ∈ Set.Icc mMin mMax := by
  have hs := four_mul_mul_one_sub_mem_Icc (hx i)
  have hdiff : 0 ≤ mMax - mMin := sub_nonneg.mpr hm_le
  exact ⟨by nlinarith [hs.1], by nlinarith [hs.2]⟩

private lemma posDef_diagonal_of_pos {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, 0 < d i) :
    (Matrix.diagonal d).PosDef := by
  have hherm : (Matrix.diagonal d).IsHermitian :=
    Matrix.isHermitian_diagonal_of_self_adjoint d (Pi.isSelfAdjoint.mpr fun i ↦ star_trivial (d i))
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  rw [star_trivial, dotProduct]
  refine Finset.sum_pos' (fun j _ ↦ ?_) ⟨i, Finset.mem_univ i, ?_⟩
  · rw [Matrix.mulVec_diagonal]
    calc 0 ≤ (x j * x j) * d j := mul_nonneg (mul_self_nonneg (x j)) (hd j).le
      _ = x j * (d j * x j) := by ring
  · rw [Matrix.mulVec_diagonal]
    calc 0 < (x i * x i) * d i := mul_pos (mul_self_pos.mpr hi) (hd i)
      _ = x i * (d i * x i) := by ring

private lemma norm_diagonal_le {n : ℕ} (d : Fin n → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hd : ∀ i, |d i| ≤ B) : ‖Matrix.diagonal d‖ ≤ B := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hB fun v ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Matrix.diagonal d) v‖ ^ 2 ≤
      (B * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcoord : (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Matrix.diagonal d) v) i =
        d i * v i := by rw [toEuclideanCLM_coord, Matrix.mulVec_diagonal]
    rw [hcoord, Real.norm_eq_abs, abs_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hd i) 2) (sq_nonneg _)
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) (Matrix.diagonal d) v),
    mul_nonneg hB (norm_nonneg v)]

private lemma inv_diagonal_of_ne_zero {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d)⁻¹ = Matrix.diagonal (fun i ↦ (d i)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.diagonal_mul_diagonal]; ext i j
  by_cases hij : i = j
  · subst hij; simp [mul_inv_cancel₀ (hd i)]
  · simp [hij]

/-- For `0 < mMin` and `mMin ≤ mMax`, `diagStateMetric mMin mMax x` is symmetric positive
definite at every `x ∈ unitCubeSet n`. -/
theorem posDef_diagStateMetric {n : ℕ} {mMin mMax : ℝ} (hmMin : 0 < mMin) (hm_le : mMin ≤ mMax)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ unitCubeSet n) :
    (diagStateMetric mMin mMax x).PosDef :=
  posDef_diagonal_of_pos fun i ↦ lt_of_lt_of_le hmMin (diagStateMetric_entry_mem_Icc hm_le hx i).1

/-- Standing state-metric property `IsStateMetricOn (unitCubeSet n) (diagStateMetric mMin mMax)`
for `0 < mMin ≤ mMax`. -/
theorem isStateMetricOn_diagStateMetric {n : ℕ} {mMin mMax : ℝ}
    (hmMin : 0 < mMin) (hm_le : mMin ≤ mMax) :
    IsStateMetricOn (unitCubeSet n) (diagStateMetric mMin mMax) :=
  fun _ hx ↦ posDef_diagStateMetric hmMin hm_le hx

/-- Uniform metric boundedness `IsUniformMetricBounded` for `diagStateMetric mMin mMax` on
`unitCubeSet n` with explicit constant `max 2 (max mMax mMin⁻¹)`. -/
theorem isUniformMetricBounded_diagStateMetric {n : ℕ} {mMin mMax : ℝ}
    (hmMin : 0 < mMin) (hm_le : mMin ≤ mMax) :
    IsUniformMetricBounded (unitCubeSet n) (diagStateMetric mMin mMax)
      (max 2 (max mMax mMin⁻¹)) := by
  have hmMax : 0 < mMax := lt_of_lt_of_le hmMin hm_le
  refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine (norm_diagonal_le _ hmMax.le fun i ↦ ?_).trans
      ((le_max_left _ _).trans (le_max_right _ _))
    have hi := diagStateMetric_entry_mem_Icc hm_le hx i
    rw [abs_of_pos (lt_of_lt_of_le hmMin hi.1)]; exact hi.2
  · have hd_pos : ∀ i : Fin n, 0 < mMin + (mMax - mMin) * (4 * x i * (1 - x i)) :=
      fun i ↦ lt_of_lt_of_le hmMin (diagStateMetric_entry_mem_Icc hm_le hx i).1
    rw [diagStateMetric_def, inv_diagonal_of_ne_zero fun i ↦ (hd_pos i).ne']
    refine (norm_diagonal_le _ (inv_nonneg.mpr hmMin.le) fun i ↦ ?_).trans
      ((le_max_right _ _).trans (le_max_right _ _))
    rw [abs_of_pos (inv_pos.mpr (hd_pos i))]
    exact inv_anti₀ hmMin (diagStateMetric_entry_mem_Icc hm_le hx i).1

/-- Global Lipschitz bound `4 * (mMax - mMin) + 1` for `diagStateMetric mMin mMax` on
`unitCubeSet n`. -/
theorem lipschitzOn_diagStateMetric {n : ℕ} {mMin mMax : ℝ} (hm_le : mMin ≤ mMax) :
    ∀ x ∈ unitCubeSet n, ∀ y ∈ unitCubeSet n,
      ‖diagStateMetric mMin mMax x - diagStateMetric mMin mMax y‖ ≤
        (4 * (mMax - mMin) + 1) * ‖x - y‖ := by
  intro x hx y hy
  have hsub : diagStateMetric mMin mMax x - diagStateMetric mMin mMax y =
      Matrix.diagonal (fun i ↦ (mMax - mMin) * (4 * (1 - x i - y i) * (x i - y i))) := by
    ext i j; by_cases hij : i = j
    · subst hij; simp only [Matrix.sub_apply, diagStateMetric_apply_diag, Matrix.diagonal_apply_eq]
      ring
    · simp [hij]
  rw [hsub]
  refine norm_diagonal_le _ (mul_nonneg (by linarith) (norm_nonneg (x - y))) fun i ↦ ?_
  have hmid : |1 - x i - y i| ≤ 1 :=
    abs_le.mpr ⟨by linarith [(hx i).2, (hy i).2], by linarith [(hx i).1, (hy i).1]⟩
  have hcoord : |x i - y i| ≤ ‖x - y‖ := by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i
  have hdiff_nn : 0 ≤ mMax - mMin := sub_nonneg.mpr hm_le
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hdiff_nn, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc (mMax - mMin) * (4 * |1 - x i - y i| * |x i - y i|)
      ≤ (mMax - mMin) * (4 * 1 * ‖x - y‖) := by gcongr
    _ ≤ (4 * (mMax - mMin) + 1) * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]

/-- Non-degenerate joint intended-domain witness in dimension `n = 2` (`unitCubeSet 2`,
`Q = !![2, 1; 1, 2]`, `q = !₂[-1, -1]`, `mMin = 1/2`, `mMax = 2`, `xbar = !₂[1/3, 1/3]`)
simultaneously satisfying `IsStateMetricOn`, `IsUniformMetricBounded`, Lipschitz regularity of `F`
and `M`, strong monotonicity of `F`, variational inequality optimality, and quadratic program
minimization. -/
theorem exists_nondegenerate_sdspnn_instance :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ) (q xbar : EuclideanSpace ℝ (Fin 2))
      (mMin mMax L : ℝ),
      Q.PosDef ∧ Q ≠ 1 ∧ 0 < mMin ∧ mMin ≤ mMax ∧
      diagStateMetric mMin mMax 0 ≠ diagStateMetric mMin mMax !₂[(1 / 2 : ℝ), 1 / 2] ∧
      IsStateMetricOn (unitCubeSet 2) (diagStateMetric mMin mMax) ∧
      IsUniformMetricBounded (unitCubeSet 2) (diagStateMetric mMin mMax) L ∧
      (∀ x ∈ unitCubeSet 2, ∀ y ∈ unitCubeSet 2,
        ‖diagStateMetric mMin mMax x - diagStateMetric mMin mMax y‖ ≤
          (4 * (mMax - mMin) + 1) * ‖x - y‖) ∧
      (∃ μ : ℝ, 0 < μ ∧
        GameTheory.IsStronglyMonotoneOperatorOn (unitCubeSet 2) μ (affineQuadrOp Q q)) ∧
      (∀ x ∈ unitCubeSet 2, ∀ y ∈ unitCubeSet 2,
        ‖affineQuadrOp Q q x - affineQuadrOp Q q y‖ ≤ (‖Q‖ + 1) * ‖x - y‖) ∧
      xbar ∈ unitCubeSet 2 ∧
      GameTheory.IsVariationalInequalitySol (unitCubeSet 2) (affineQuadrOp Q q) xbar ∧
      IsMinOn (quadProgramObj Q q) (unitCubeSet 2) xbar := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := !![(2 : ℝ), 1; 1, 2]
  let q : EuclideanSpace ℝ (Fin 2) := !₂[(-1 : ℝ), -1]
  let xbar : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 3 : ℝ), 1 / 3]
  have hQ_herm : Q.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  have hQ : Q.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hQ_herm fun v hv ↦ ?_
    rw [star_trivial, dotProduct, Fin.sum_univ_two]
    simp only [Q, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra h; push Not at h; apply hv; ext i; fin_cases i <;> simp [h]
    rcases hne with h0 | h1
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (v 1), sq_nonneg (v 0 + v 1)]
    · nlinarith [sq_nonneg (v 0), sq_pos_of_ne_zero h1, sq_nonneg (v 0 + v 1)]
  have hQ_ne_one : Q ≠ 1 := fun h ↦ by
    have h01 := congr_fun (congr_fun h 0) 1; simp [Q] at h01
  have hM_nonconst :
      diagStateMetric (1 / 2) 2 0 ≠ diagStateMetric (1 / 2) 2 !₂[(1 / 2 : ℝ), 1 / 2] := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0; simp [diagStateMetric] at h00; norm_num at h00
  have hxbar_mem : xbar ∈ unitCubeSet 2 := fun i ↦ by fin_cases i <;> simp [xbar] <;> norm_num
  have hFxbar : affineQuadrOp Q q xbar = 0 := by
    ext i; rw [affineQuadrOp_apply, PiLp.add_apply, toEuclideanCLM_coord]
    fin_cases i <;> simp [Q, q, xbar, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
  have hvi : GameTheory.IsVariationalInequalitySol (unitCubeSet 2) (affineQuadrOp Q q) xbar := by
    rw [GameTheory.isVariationalInequalitySol_iff]
    exact ⟨hxbar_mem, fun y _ ↦ by rw [hFxbar, inner_zero_left]⟩
  refine ⟨Q, q, xbar, 1 / 2, 2, max 2 (max 2 (1 / 2 : ℝ)⁻¹), hQ, hQ_ne_one, by norm_num,
    by norm_num, hM_nonconst, isStateMetricOn_diagStateMetric (by norm_num) (by norm_num),
    isUniformMetricBounded_diagStateMetric (by norm_num) (by norm_num),
    lipschitzOn_diagStateMetric (by norm_num),
    isStronglyMonotoneOperatorOn_affineQuadrOp hQ q (unitCubeSet 2),
    fun x _ y _ ↦ norm_affineQuadrOp_sub_le Q q x y, hxbar_mem, hvi,
    (isMinOn_quadProgramObj_iff_isVariationalInequalitySol (convex_unitCubeSet 2) hQ q
      hxbar_mem).mpr hvi⟩

end DiagonalMetricExample

/-! ### Appendix A: Regularized Linear Programs on Polyhedra and Planar Rotation Metric -/

section PolyhedralLPExample

/-- Polyhedral feasible set $\mathcal{P} := \{x \in \mathbb{R}^n : A x \le b\}$. -/
@[expose] def polyhedronSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin m, (A *ᵥ x.ofLp) i ≤ b i}

theorem polyhedronSet_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    polyhedronSet A b = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin m, (A *ᵥ x.ofLp) i ≤ b i} := rfl

theorem mem_polyhedronSet_iff {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} {b : Fin m → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ polyhedronSet A b ↔ ∀ i : Fin m, (A *ᵥ x.ofLp) i ≤ b i := Iff.rfl

theorem isClosed_polyhedronSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    IsClosed (polyhedronSet A b) := by
  have heq : polyhedronSet A b =
      ⋂ i : Fin m, {x : EuclideanSpace ℝ (Fin n) | (A *ᵥ x.ofLp) i ≤ b i} := by
    ext x; simp [mem_polyhedronSet_iff]
  rw [heq]
  refine isClosed_iInter fun i ↦ (isClosed_Iic (a := b i)).preimage ?_
  have hrow : (fun x : EuclideanSpace ℝ (Fin n) ↦ (A *ᵥ x.ofLp) i) =
      fun x ↦ ⟪WithLp.toLp 2 (A i), x⟫_ℝ := by
    ext x; rw [PiLp.inner_apply]; simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hrow]; exact continuous_const.inner continuous_id

theorem convex_polyhedronSet {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) :
    Convex ℝ (polyhedronSet A b) := by
  intro x hx y hy a b₀ ha hb₀ hab i
  have hlin : (A *ᵥ (a • x + b₀ • y).ofLp) i = a * (A *ᵥ x.ofLp) i + b₀ * (A *ᵥ y.ofLp) i := by
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_add_distrib, mul_add, mul_left_comm]
  rw [hlin]
  calc a * (A *ᵥ x.ofLp) i + b₀ * (A *ᵥ y.ofLp) i ≤ a * b i + b₀ * b i :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb₀)
    _ = b i := by rw [← add_mul, hab, one_mul]

/-- Tikhonov-regularized linear program objective
$f_\mu(x) := \langle c, x \rangle + \frac{\mu}{2}\|x\|^2$. -/
@[expose] noncomputable def regLPObj {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := ⟪c, x⟫_ℝ + (μ / 2) * ‖x‖ ^ 2

theorem regLPObj_def {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : regLPObj c μ x = ⟪c, x⟫_ℝ + (μ / 2) * ‖x‖ ^ 2 := rfl

@[simp, grind =]
theorem regLPObj_apply {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : regLPObj c μ x = ⟪c, x⟫_ℝ + (μ / 2) * ‖x‖ ^ 2 := rfl

/-- Strongly monotone affine gradient operator $F_\mu(x) := c + \mu x$ of the regularized LP. -/
@[expose] noncomputable def regLPOp {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := c + μ • x

theorem regLPOp_def {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : regLPOp c μ x = c + μ • x := rfl

@[simp, grind =]
theorem regLPOp_apply {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : regLPOp c μ x = c + μ • x := rfl

theorem regLPOp_sub {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : regLPOp c μ x - regLPOp c μ y = μ • (x - y) := by
  simp only [regLPOp_apply, smul_sub]; abel

/-- For `0 < μ`, `regLPOp c μ` is `μ`-strongly monotone on any set `P` with modulus `μ > 0`. -/
theorem isStronglyMonotoneOperatorOn_regLPOp {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    {μ : ℝ} (hμ : 0 < μ) (P : Set (EuclideanSpace ℝ (Fin n))) :
    0 < μ ∧ GameTheory.IsStronglyMonotoneOperatorOn P μ (regLPOp c μ) :=
  ⟨hμ, fun x _ y _ ↦ by rw [regLPOp_sub, real_inner_smul_left, real_inner_self_eq_norm_sq]⟩

/-- For `0 ≤ μ`, `regLPOp c μ` is `μ`-Lipschitz. -/
theorem norm_regLPOp_sub_le {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    {μ : ℝ} (hμ : 0 ≤ μ) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖regLPOp c μ x - regLPOp c μ y‖ ≤ μ * ‖x - y‖ := by
  rw [regLPOp_sub, norm_smul, Real.norm_of_nonneg hμ]

private lemma regLPObj_sub_eq {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (μ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    regLPObj c μ y - regLPObj c μ x =
      ⟪regLPOp c μ x, y - x⟫_ℝ + (μ / 2) * ‖y - x‖ ^ 2 := by
  have hy : y = x + (y - x) := by abel
  have hnorm : ‖y‖ ^ 2 = ‖x‖ ^ 2 + 2 * ⟪x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
    conv_lhs => rw [hy]; rw [norm_add_sq_real]
  have hlin : ⟪c, y⟫_ℝ - ⟪c, x⟫_ℝ = ⟪c, y - x⟫_ℝ := by rw [← inner_sub_right]
  have hgrad : ⟪c, y - x⟫_ℝ + μ * ⟪x, y - x⟫_ℝ = ⟪regLPOp c μ x, y - x⟫_ℝ := by
    rw [regLPOp_apply, inner_add_left, real_inner_smul_left]
  simp only [regLPObj_apply]; rw [hnorm, ← hgrad]; linarith

/-- Variational inequality optimality equivalence for the regularized LP. -/
theorem isMinOn_regLPObj_iff_isVariationalInequalitySol {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))} (hP_conv : Convex ℝ P)
    (c : EuclideanSpace ℝ (Fin n)) {μ : ℝ} (hμ : 0 < μ)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ P) :
    IsMinOn (regLPObj c μ) P xStar ↔
      GameTheory.IsVariationalInequalitySol P (regLPOp c μ) xStar := by
  refine isMinOn_iff_isVariationalInequalitySol_of_quad_bounds hP_conv
    (by positivity : 0 ≤ μ / 2) (fun x y ↦ ?_) (fun x y ↦ ?_) hxStar
  · have hq : 0 ≤ (μ / 2) * ‖y - x‖ ^ 2 := by positivity
    linarith [regLPObj_sub_eq c μ x y]
  · exact le_of_eq (regLPObj_sub_eq c μ x y)

/-- Completing-the-square identity for the Tikhonov-regularized LP objective
(`c^\top x + \frac{\mu}{2}\|x\|^2 = \frac{\mu}{2}\|x + \mu^{-1}c\|^2 -
\frac{\mu^{-1}}{2}\|c\|^2`). -/
theorem regLPObj_eq_half_mul_norm_sq_sub {n : ℕ} (c : EuclideanSpace ℝ (Fin n))
    {μ : ℝ} (hμ : μ ≠ 0) (x : EuclideanSpace ℝ (Fin n)) :
    regLPObj c μ x = (μ / 2) * ‖x - (-μ⁻¹ • c)‖ ^ 2 - (μ⁻¹ / 2) * ‖c‖ ^ 2 := by
  have hsub : x - (-μ⁻¹ • c) = x + μ⁻¹ • c := by rw [neg_smul]; abel
  rw [hsub, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    regLPObj_apply]
  have h1 : (μ / 2) * (2 * (μ⁻¹ * ⟪x, c⟫_ℝ)) = ⟪c, x⟫_ℝ := by
    rw [real_inner_comm]; field_simp [hμ]
  have h2 : (μ / 2) * (μ⁻¹ ^ 2 * ‖c‖ ^ 2) = (μ⁻¹ / 2) * ‖c‖ ^ 2 := by field_simp [hμ]
  linarith

/-- Euclidean projection characterization of the regularized LP variational inequality solution
(`x^\star = \mathrm{Proj}_{\mathcal{P}}(-\mu^{-1}c)`). -/
theorem regLP_sol_iff_eq_hilbertProjection {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP_ne : P.Nonempty) (hP_closed : IsClosed P) (hP_conv : Convex ℝ P)
    (c : EuclideanSpace ℝ (Fin n)) {μ : ℝ} (hμ : 0 < μ)
    (xStar : EuclideanSpace ℝ (Fin n)) :
    GameTheory.IsVariationalInequalitySol P (regLPOp c μ) xStar ↔
      xStar = GameTheory.hilbertProjection P hP_ne hP_closed.isComplete hP_conv (-μ⁻¹ • c) := by
  rw [GameTheory.isVariationalInequalitySol_iff,
    GameTheory.eq_hilbertProjection_iff hP_ne hP_closed.isComplete hP_conv]
  refine and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ ?_
  have hgrad : regLPOp c μ xStar = -μ • ((-μ⁻¹ • c) - xStar) := by
    rw [regLPOp_apply, neg_smul, smul_sub, neg_sub, neg_smul, smul_neg, sub_neg_eq_add,
      smul_smul, mul_inv_cancel₀ hμ.ne', one_smul, add_comm]
  rw [hgrad, real_inner_smul_left, neg_mul, neg_nonneg, mul_nonpos_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨hμ.le, h⟩⟩
  rcases h with ⟨_, hle⟩ | ⟨hneg, _⟩
  · exact hle
  · linarith

/-- Explicit projection formula $x^\star = \mathrm{Proj}_{\mathcal{P}}(-\mu^{-1} c)$. -/
theorem regLP_sol_eq_hilbertProjection {n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP_ne : P.Nonempty) (hP_closed : IsClosed P) (hP_conv : Convex ℝ P)
    (c : EuclideanSpace ℝ (Fin n)) {μ : ℝ} (hμ : 0 < μ)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : GameTheory.IsVariationalInequalitySol P (regLPOp c μ) xStar) :
    xStar = GameTheory.hilbertProjection P hP_ne hP_closed.isComplete hP_conv (-μ⁻¹ • c) :=
  (regLP_sol_iff_eq_hilbertProjection hP_ne hP_closed hP_conv c hμ xStar).mp hxStar

/-- Planar rotation matrix $R(\theta) = \begin{pmatrix} \cos\theta & -\sin\theta \\
\sin\theta & \cos\theta \end{pmatrix}$. -/
@[expose] noncomputable def planarRot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

theorem planarRot_def (θ : ℝ) :
    planarRot θ = !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := rfl

/-- State-dependent metric with fixed eigenvalues `d₁, d₂` and smoothly rotating eigenframe
$M(x) := R(\theta(x))^\top \mathrm{diag}(d_1, d_2) R(\theta(x))$. -/
@[expose] noncomputable def rotStateMetric (d₁ d₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (planarRot (θ x))ᵀ * Matrix.diagonal ![d₁, d₂] * planarRot (θ x)

theorem rotStateMetric_def (d₁ d₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    rotStateMetric d₁ d₂ θ x =
      (planarRot (θ x))ᵀ * Matrix.diagonal ![d₁, d₂] * planarRot (θ x) := rfl

/-- Orthogonality of `planarRot θ`: $R(\theta)^\top R(\theta) = I_2$. -/
theorem planarRot_transpose_mul_self (θ : ℝ) : (planarRot θ)ᵀ * planarRot θ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planarRot_def, Matrix.mul_apply, Fin.sum_univ_two]
  · nlinarith [Real.cos_sq_add_sin_sq θ]
  · ring
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq θ]

/-- Right orthogonality of `planarRot θ`: $R(\theta) R(\theta)^\top = I_2$. -/
theorem planarRot_mul_transpose (θ : ℝ) : planarRot θ * (planarRot θ)ᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planarRot_def, Matrix.mul_apply, Fin.sum_univ_two]
  · nlinarith [Real.cos_sq_add_sin_sq θ]
  · ring
  · ring
  · nlinarith [Real.sin_sq_add_cos_sq θ]

private lemma toEuclideanCLM_planarRot_coords (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (planarRot θ) v 0 =
      Real.cos θ * v 0 + -Real.sin θ * v 1 ∧
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (planarRot θ) v 1 =
      Real.sin θ * v 0 + Real.cos θ * v 1 := by
  refine ⟨?_, ?_⟩ <;>
    · rw [toEuclideanCLM_coord]; simp [planarRot_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Euclidean norm preservation $\|R(\theta) v\| = \|v\|$ of `planarRot θ`. -/
theorem norm_toEuclideanCLM_planarRot (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (planarRot θ) v‖ = ‖v‖ := by
  obtain ⟨h0, h1⟩ := toEuclideanCLM_planarRot_coords θ v
  have hsq : ‖Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (planarRot θ) v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]; rw [h0, h1]
    have htrig := Real.cos_sq_add_sin_sq θ
    calc (Real.cos θ * v 0 + -Real.sin θ * v 1) ^ 2 + (Real.sin θ * v 0 + Real.cos θ * v 1) ^ 2
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (v 0 ^ 2 + v 1 ^ 2) := by ring
      _ = v 0 ^ 2 + v 1 ^ 2 := by rw [htrig, one_mul]
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (planarRot θ) v),
    norm_nonneg v]

/-- Quadratic-form diagonalization $\langle v, M(x) v \rangle = d_1 (R(\theta(x)) v)_0^2 +
d_2 (R(\theta(x)) v)_1^2$. -/
theorem sdMetricInner_rotStateMetric_eq (d₁ d₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 2)) :
    sdMetricInner (rotStateMetric d₁ d₂ θ x) v v =
      d₁ * (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (planarRot (θ x)) v 0) ^ 2 +
        d₂ * (Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (planarRot (θ x)) v 1) ^ 2 := by
  obtain ⟨h0, h1⟩ := toEuclideanCLM_planarRot_coords (θ x) v
  rw [h0, h1, sdMetricInner_def, Matrix.inner_toEuclideanCLM, rotStateMetric_def, dotProduct,
    Fin.sum_univ_two]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, planarRot_def,
    Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, ite_true, ite_false, zero_ne_one, one_ne_zero]
  ring

/-- Uniform spectral quadratic bounds
$\min(d_1, d_2)\|v\|^2 \le \langle v, M(x)v\rangle \le \max(d_1, d_2)\|v\|^2$ independent of the
rotation angle $\theta(x)$. -/
theorem sdMetricInner_rotStateMetric_bounds (d₁ d₂ : ℝ) (θ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x v : EuclideanSpace ℝ (Fin 2)) :
    min d₁ d₂ * ‖v‖ ^ 2 ≤ sdMetricInner (rotStateMetric d₁ d₂ θ x) v v ∧
      sdMetricInner (rotStateMetric d₁ d₂ θ x) v v ≤ max d₁ d₂ * ‖v‖ ^ 2 := by
  let w : EuclideanSpace ℝ (Fin 2) :=
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ) (planarRot (θ x)) v
  have hnorm : ‖v‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
    rw [← norm_toEuclideanCLM_planarRot (θ x) v]
    change ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
  rw [sdMetricInner_rotStateMetric_eq, hnorm]
  change min d₁ d₂ * (w 0 ^ 2 + w 1 ^ 2) ≤ d₁ * w 0 ^ 2 + d₂ * w 1 ^ 2 ∧
    d₁ * w 0 ^ 2 + d₂ * w 1 ^ 2 ≤ max d₁ d₂ * (w 0 ^ 2 + w 1 ^ 2)
  exact ⟨by nlinarith [min_le_left d₁ d₂, min_le_right d₁ d₂, sq_nonneg (w 0), sq_nonneg (w 1)],
    by nlinarith [le_max_left d₁ d₂, le_max_right d₁ d₂, sq_nonneg (w 0), sq_nonneg (w 1)]⟩

/-- Symmetry and positive definiteness of `rotStateMetric d₁ d₂ θ x` for `0 < d₁`, `0 < d₂`. -/
theorem posDef_rotStateMetric {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (θ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (rotStateMetric d₁ d₂ θ x).PosDef := by
  have hherm : (rotStateMetric d₁ d₂ θ x).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, rotStateMetric_def,
      Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun v hv ↦ ?_
  have hv_ne : (WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun h0 ↦
    hv (by ext i; exact congr_fun (congr_arg WithLp.ofLp h0) i)
  have hlow := (sdMetricInner_rotStateMetric_bounds d₁ d₂ θ x (WithLp.toLp 2 v)).1
  rw [sdMetricInner_def, Matrix.inner_toEuclideanCLM] at hlow
  have hpos : 0 < min d₁ d₂ * ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin 2))‖ ^ 2 :=
    mul_pos (lt_min hd₁ hd₂) (sq_pos_of_pos (norm_pos_iff.mpr hv_ne))
  simpa using lt_of_lt_of_le hpos hlow

/-- Standing state-metric property `IsStateMetricOn S (rotStateMetric d₁ d₂ θ)` for `0 < d₁`,
`0 < d₂`. -/
theorem isStateMetricOn_rotStateMetric {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (θ : EuclideanSpace ℝ (Fin 2) → ℝ) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsStateMetricOn S (rotStateMetric d₁ d₂ θ) := fun x _ ↦ posDef_rotStateMetric hd₁ hd₂ θ x

/-- Explicit inverse of `rotStateMetric d₁ d₂ θ x` for nonzero eigenvalues `d₁, d₂`. -/
theorem rotStateMetric_inv {d₁ d₂ : ℝ} (hd₁ : d₁ ≠ 0) (hd₂ : d₂ ≠ 0)
    (θ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (rotStateMetric d₁ d₂ θ x)⁻¹ = rotStateMetric d₁⁻¹ d₂⁻¹ θ x := by
  refine Matrix.inv_eq_right_inv ?_
  rw [rotStateMetric_def, rotStateMetric_def]
  have h1 : (planarRot (θ x))ᵀ * Matrix.diagonal ![d₁, d₂] * planarRot (θ x) *
      ((planarRot (θ x))ᵀ * Matrix.diagonal ![d₁⁻¹, d₂⁻¹] * planarRot (θ x)) =
      (planarRot (θ x))ᵀ * (Matrix.diagonal ![d₁, d₂] *
        (planarRot (θ x) * (planarRot (θ x))ᵀ) * Matrix.diagonal ![d₁⁻¹, d₂⁻¹]) *
        planarRot (θ x) := by simp only [Matrix.mul_assoc]
  rw [h1, planarRot_mul_transpose, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
  have hdiag : Matrix.diagonal (![d₁, d₂] * ![d₁⁻¹, d₂⁻¹]) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_inv_cancel₀ hd₁, mul_inv_cancel₀ hd₂]
  change (planarRot (θ x))ᵀ * Matrix.diagonal (![d₁, d₂] * ![d₁⁻¹, d₂⁻¹]) * planarRot (θ x) = 1
  rw [hdiag, Matrix.mul_one, planarRot_transpose_mul_self]

private lemma norm_planarRot_le_one (θ : ℝ) : ‖planarRot θ‖ ≤ 1 := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
    rw [norm_toEuclideanCLM_planarRot, one_mul]

private lemma norm_rotStateMetric_le {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (θ : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ‖rotStateMetric d₁ d₂ θ x‖ ≤ max d₁ d₂ := by
  have hdiag : ‖Matrix.diagonal (![d₁, d₂] : Fin 2 → ℝ)‖ ≤ max d₁ d₂ :=
    norm_diagonal_le _ (le_trans hd₁.le (le_max_left _ _)) fun i ↦ by
      fin_cases i <;> simp [abs_of_pos hd₁, abs_of_pos hd₂]
  have hrot_t : (planarRot (θ x))ᵀ = planarRot (-θ x) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [planarRot_def]
  rw [rotStateMetric_def, hrot_t]
  have h12 : ‖planarRot (-θ x)‖ * ‖Matrix.diagonal (![d₁, d₂] : Fin 2 → ℝ)‖ ≤ max d₁ d₂ :=
    (mul_le_mul (norm_planarRot_le_one _) hdiag (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  calc ‖planarRot (-θ x) * Matrix.diagonal ![d₁, d₂] * planarRot (θ x)‖
      ≤ (‖planarRot (-θ x)‖ * ‖Matrix.diagonal ![d₁, d₂]‖) * ‖planarRot (θ x)‖ :=
        (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ max d₁ d₂ :=
        (mul_le_mul h12 (norm_planarRot_le_one _) (norm_nonneg _)
          (le_trans hd₁.le (le_max_left _ _))).trans_eq (mul_one _)

/-- Uniform metric boundedness `IsUniformMetricBounded` for `rotStateMetric d₁ d₂ θ` on any set
`S`, with constant independent of `θ`. -/
theorem isUniformMetricBounded_rotStateMetric {d₁ d₂ : ℝ} (hd₁ : 0 < d₁) (hd₂ : 0 < d₂)
    (θ : EuclideanSpace ℝ (Fin 2) → ℝ) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    IsUniformMetricBounded S (rotStateMetric d₁ d₂ θ)
      (max 2 (max (max d₁ d₂) (min d₁ d₂)⁻¹)) := by
  refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), fun x _ ↦ ?_, fun x _ ↦ ?_⟩
  · exact (norm_rotStateMetric_le hd₁ hd₂ θ x).trans ((le_max_left _ _).trans (le_max_right _ _))
  · rw [rotStateMetric_inv hd₁.ne' hd₂.ne']
    have hmin_inv : max d₁⁻¹ d₂⁻¹ = (min d₁ d₂)⁻¹ := by
      rcases le_total d₁ d₂ with hle | hle
      · rw [min_eq_left hle, max_eq_left (inv_anti₀ hd₁ hle)]
      · rw [min_eq_right hle, max_eq_right (inv_anti₀ hd₂ hle)]
    exact (norm_rotStateMetric_le (inv_pos.mpr hd₁) (inv_pos.mpr hd₂) θ x).trans
      (by rw [hmin_inv]; exact (le_max_right _ _).trans (le_max_right _ _))

end PolyhedralLPExample

end Papers.arxiv_2607_14519
