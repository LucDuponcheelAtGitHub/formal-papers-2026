module
/- Source paper attribution (adapted work):
   Adapted from: O. O. Pokutnyi, R. R. Salimov, M. V. Stefanchuk,
   "Extremal problem of area approximation", arXiv:2607.24828 (v2),
   https://arxiv.org/abs/2607.24828. Copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2607_24828.Preliminaries

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# The Case of a Quadratic Parabola

This module formalizes Section 2 (*"The case of a quadratic parabola"*) of O. O. Pokutnyi,
R. R. Salimov, and M. V. Stefanchuk, *"Extremal problem of area approximation"*
(`arXiv:2607.24828v2`):

1. **Secant line and enclosed area on a single subinterval**: for `f(x) = A x^2 + B x + C` and
   `p < q`, the chord connecting `(p, f(p))` and `(q, f(q))` is `(A (p + q) + B) x - A p q + C`
   and encloses area `|A| / 6 * (q - p) ^ 3` with the parabola; summing over a strictly increasing
   partition expresses the total polygonal deviation area as `|A| / 6 * ∑ i, (x_{i+1} - x_i) ^ 3`.
2. **Gradient, tridiagonal Hessian matrix, and positive definiteness**: computing the coordinate
   partial derivatives and second partial derivatives of the cubic-step objective yields a
   symmetric `n × n` tridiagonal Hessian matrix whose quadratic form telescopes into a positive
   weighted sum of squared coordinate increments whenever `A ≠ 0` and the partition is strictly
   increasing.
3. **Global optimality and uniqueness of the uniform partition**: applying the multivariate strict
   convexity criterion on `openPartitionDomain n a b` proves that the equidistant partition
   `x_i = a + i * (b - a) / (n + 1)` uniquely minimizes the polygonal enclosed area on `[a, b]`,
   attaining the minimum value `|A| / (6 * (n + 1) ^ 2) * (b - a) ^ 3`.

## Main declarations

- `PiecewiseLinear.quadParabola`, `PiecewiseLinear.secantLine_quadParabola`,
  `PiecewiseLinear.secantArea_quadParabola`, `PiecewiseLinear.polygonalArea_quadParabola`,
  `PiecewiseLinear.interiorPolygonalArea_quadParabola`
- `PiecewiseLinear.quadCubicSum`, `PiecewiseLinear.contDiff_quadCubicSum`,
  `PiecewiseLinear.partialDeriv_quadCubicSum`,
  `PiecewiseLinear.partialDeriv_interiorPolygonalArea_quadParabola`
- `PiecewiseLinear.quadTridiagMatrix`, `PiecewiseLinear.isSymm_quadTridiagMatrix`,
  `PiecewiseLinear.hessianMatrix_quadCubicSum`,
  `PiecewiseLinear.hessianMatrix_interiorPolygonalArea_quadParabola`
- `PiecewiseLinear.dotProduct_quadTridiagMatrix_mulVec`,
  `PiecewiseLinear.posDef_quadTridiagMatrix`,
  `PiecewiseLinear.posDef_hessianMatrix_interiorPolygonalArea_quadParabola`
- `PiecewiseLinear.uniformPartition`, `PiecewiseLinear.uniformInteriorVec`,
  `PiecewiseLinear.quadMinArea`,
  `PiecewiseLinear.polygonalArea_quadParabola_uniformPartition`,
  `PiecewiseLinear.gradient_interiorPolygonalArea_quadParabola_uniformInteriorVec`
- `PiecewiseLinear.isUniqueGlobalMinOn_interiorPolygonalArea_quadParabola`,
  `PiecewiseLinear.quadMinArea_le_polygonalArea_quadParabola`,
  `PiecewiseLinear.polygonalArea_quadParabola_eq_quadMinArea_iff`,
  `PiecewiseLinear.isLeast_polygonalArea_quadParabola`,
  `PiecewiseLinear.sInf_polygonalArea_quadParabola`,
  `PiecewiseLinear.uniformPartition_unit_two_nodes`

## Source correspondence

- **Lemma 2.1 (`\label{lemma1}`, `arxivPSS.tex:132–137`)** of `arXiv:2607.24828v2`:
  `PiecewiseLinear.secantLine_quadParabola`.
- **Lemma 2.2 (`\label{lemma2}`, `arxivPSS.tex:152–157`)** of `arXiv:2607.24828v2`:
  `PiecewiseLinear.secantArea_quadParabola`.
- **Lemma 2.3 (`\label{lemma3}`, `arxivPSS.tex:178–183`)** of `arXiv:2607.24828v2`:
  `PiecewiseLinear.polygonalArea_quadParabola` and
  `PiecewiseLinear.interiorPolygonalArea_quadParabola`.
- **Lemma 2.4 (`\label{lemma4}`, `arxivPSS.tex:202–223`)** of `arXiv:2607.24828v2`:
  `PiecewiseLinear.partialDeriv_quadCubicSum`,
  `PiecewiseLinear.partialDeriv_interiorPolygonalArea_quadParabola`,
  `PiecewiseLinear.hessianMatrix_quadCubicSum`, and
  `PiecewiseLinear.hessianMatrix_interiorPolygonalArea_quadParabola`.
- **Lemma 2.5 (`\label{lemma5}`, `arxivPSS.tex:281–298`)** of `arXiv:2607.24828v2`:
  `PiecewiseLinear.dotProduct_quadTridiagMatrix_mulVec`,
  `PiecewiseLinear.posDef_quadTridiagMatrix`, and
  `PiecewiseLinear.posDef_hessianMatrix_interiorPolygonalArea_quadParabola`.
- **Theorem 2.1 (`\label{theorem1}`, `arxivPSS.tex:311–322`)** of `arXiv:2607.24828v2`:
  `PiecewiseLinear.isUniqueGlobalMinOn_interiorPolygonalArea_quadParabola`,
  `PiecewiseLinear.quadMinArea_le_polygonalArea_quadParabola`,
  `PiecewiseLinear.polygonalArea_quadParabola_eq_quadMinArea_iff`,
  `PiecewiseLinear.isLeast_polygonalArea_quadParabola`, and
  `PiecewiseLinear.sInf_polygonalArea_quadParabola`.
-/

public section

open Filter Set MeasureTheory
open scoped Topology Gradient Matrix

namespace Papers.arxiv_2607_24828

namespace PiecewiseLinear

/-! ### Quadratic parabola, secant chord, and polygonal enclosed area -/

/-- The quadratic function `x ↦ A * x ^ 2 + B * x + C` on `ℝ`. -/
def quadParabola (A B C x : ℝ) : ℝ :=
  A * x ^ 2 + B * x + C

theorem quadParabola_def (A B C : ℝ) :
    quadParabola A B C = fun x ↦ A * x ^ 2 + B * x + C := by rfl

@[simp, grind =]
theorem quadParabola_apply (A B C x : ℝ) :
    quadParabola A B C x = A * x ^ 2 + B * x + C := by rfl

/-- `quadParabola A B C` is continuous on `ℝ`. -/
theorem continuous_quadParabola (A B C : ℝ) : Continuous (quadParabola A B C) := by
  rw [quadParabola_def]
  fun_prop

/-- `quadParabola A B C` is continuous on every subset `s ⊆ ℝ`. -/
theorem continuousOn_quadParabola (A B C : ℝ) (s : Set ℝ) :
    ContinuousOn (quadParabola A B C) s :=
  (continuous_quadParabola A B C).continuousOn

/-- For `p < q`, the secant line of `quadParabola A B C` connecting `(p, quadParabola A B C p)` and
`(q, quadParabola A B C q)` has equation `x ↦ (A * (p + q) + B) * x - A * p * q + C`. -/
theorem secantLine_quadParabola (A B C : ℝ) {p q : ℝ} (hpq : p < q) (x : ℝ) :
    secantLine (quadParabola A B C) p q x = (A * (p + q) + B) * x - A * p * q + C := by
  have hsub : q - p ≠ 0 := sub_ne_zero.mpr hpq.ne'
  rw [secantLine_def, quadParabola_apply, quadParabola_apply]
  field_simp [hsub]
  ring

/-- For `p < q`, the planar area enclosed between `quadParabola A B C` and its secant line over
`[p, q]` equals `|A| / 6 * (q - p) ^ 3`. -/
theorem secantArea_quadParabola (A B C : ℝ) {p q : ℝ} (hpq : p < q) :
    secantArea (quadParabola A B C) p q = |A| / 6 * (q - p) ^ 3 := by
  rw [secantArea_def, enclosedArea_eq_intervalIntegral hpq.le]
  have hcongr : (∫ x in p..q, |quadParabola A B C x - secantLine (quadParabola A B C) p q x|) =
      ∫ x in p..q, |A| * ((x - p) * (q - x)) := by
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [Set.uIcc_of_le hpq.le] at hx
    have hdiff : quadParabola A B C x - secantLine (quadParabola A B C) p q x =
        -A * ((x - p) * (q - x)) := by
      rw [quadParabola_apply, secantLine_quadParabola A B C hpq x]
      ring
    have hnonneg : 0 ≤ (x - p) * (q - x) :=
      mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)
    rw [hdiff, abs_mul, abs_neg, abs_of_nonneg hnonneg]
  rw [hcongr]
  let F : ℝ → ℝ := fun x ↦ |A| * ((q - p) * ((x - p) ^ 2 / 2) - (x - p) ^ 3 / 3)
  have hderiv : ∀ x ∈ Set.uIcc p q, HasDerivAt F (|A| * ((x - p) * (q - x))) x := by
    intro x _
    have hsub : HasDerivAt (fun y : ℝ ↦ y - p) 1 x := (hasDerivAt_id x).sub_const p
    have hsq : HasDerivAt (fun y : ℝ ↦ (y - p) ^ 2 / 2) (x - p) x := by
      simpa [pow_one] using (hsub.pow 2).div_const 2
    have hcb : HasDerivAt (fun y : ℝ ↦ (y - p) ^ 3 / 3) ((x - p) ^ 2) x := by
      simpa using (hsub.pow 3).div_const 3
    exact (((hsq.const_mul (q - p)).sub hcb).const_mul |A|).congr_deriv (by ring)
  have hint : IntervalIntegrable (fun x : ℝ ↦ |A| * ((x - p) * (q - x))) volume p q :=
    (by fun_prop : Continuous fun x : ℝ ↦ |A| * ((x - p) * (q - x))).intervalIntegrable p q
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  ring

/-- For any strictly increasing partition `x : Fin (n + 2) → ℝ`, the total enclosed area between
`quadParabola A B C` and its inscribed polygonal interpolant equals
`|A| / 6 * ∑ i : Fin (n + 1), (x i.succ - x i.castSucc) ^ 3`. -/
theorem polygonalArea_quadParabola {n : ℕ} (A B C : ℝ) {x : Fin (n + 2) → ℝ}
    (hx : StrictMono x) :
    polygonalArea (quadParabola A B C) x =
      |A| / 6 * ∑ i : Fin (n + 1), (x i.succ - x i.castSucc) ^ 3 := by
  rw [polygonalArea_eq_sum_secantArea hx (continuousOn_quadParabola A B C _), Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ secantArea_quadParabola A B C (hx i.castSucc_lt_succ)

/-- For `u ∈ openPartitionDomain n a b`, the enclosed polygonal area of `quadParabola A B C` on
`[a, b]` with interior nodes `u` equals `|A| / 6` times the sum of cubed subinterval lengths. -/
theorem interiorPolygonalArea_quadParabola {n : ℕ} (A B C : ℝ) {a b : ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ openPartitionDomain n a b) :
    interiorPolygonalArea (quadParabola A B C) a b u =
      |A| / 6 * ∑ i : Fin (n + 1),
        (extendPartition a b u.ofLp i.succ - extendPartition a b u.ofLp i.castSucc) ^ 3 := by
  rw [interiorPolygonalArea_apply]
  exact polygonalArea_quadParabola A B C (mem_openPartitionDomain_iff.mp hu)

/-! ### Cubic-step objective, partial derivatives, and tridiagonal Hessian matrix -/

/-- Smooth cubic-step objective `u ↦ |A| / 6 * ∑ i : Fin (n + 1), (x_{i+1} - x_i) ^ 3` extending
`interiorPolygonalArea (quadParabola A B C) a b` from `openPartitionDomain n a b` to all of
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def quadCubicSum (A a b : ℝ) {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) : ℝ :=
  |A| / 6 * ∑ i : Fin (n + 1),
    (extendPartition a b u.ofLp i.succ - extendPartition a b u.ofLp i.castSucc) ^ 3

theorem quadCubicSum_def (A a b : ℝ) {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    quadCubicSum A a b u =
      |A| / 6 * ∑ i : Fin (n + 1),
        (extendPartition a b u.ofLp i.succ - extendPartition a b u.ofLp i.castSucc) ^ 3 := by rfl

/-- `quadCubicSum A a b` is smooth (`C^∞`) on `EuclideanSpace ℝ (Fin n)`. -/
theorem contDiff_quadCubicSum (A a b : ℝ) {n : ℕ} :
    ContDiff ℝ ⊤ (quadCubicSum A a b (n := n)) := by
  unfold quadCubicSum
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ?_)
  exact ((contDiff_extendPartition_coord a b i.succ).sub
    (contDiff_extendPartition_coord a b i.castSucc)).pow 3

private lemma interiorPolygonalArea_quadParabola_eventuallyEq_quadCubicSum {n : ℕ}
    (A B C : ℝ) {a b : ℝ} {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ openPartitionDomain n a b) :
    interiorPolygonalArea (quadParabola A B C) a b =ᶠ[𝓝 u] quadCubicSum A a b :=
  Filter.eventuallyEq_of_mem ((isOpen_openPartitionDomain n a b).mem_nhds hu) fun _ hv ↦
    interiorPolygonalArea_quadParabola A B C hv

/-- `interiorPolygonalArea (quadParabola A B C) a b` is smooth (`C^∞`) on
`openPartitionDomain n a b`. -/
theorem contDiffOn_interiorPolygonalArea_quadParabola {n : ℕ} (A B C a b : ℝ) :
    ContDiffOn ℝ ⊤ (interiorPolygonalArea (quadParabola A B C) a b)
      (openPartitionDomain n a b) :=
  (contDiff_quadCubicSum A a b).contDiffOn.congr fun _ hu ↦
    interiorPolygonalArea_quadParabola A B C hu

/-- Symmetric `n × n` tridiagonal Hessian matrix associated with a quadratic leading coefficient
`A` and an `(n + 2)`-node sequence `x : Fin (n + 2) → ℝ`, having diagonal entries
`|A| * (x_{i+2} - x_i)` and adjacent off-diagonal entries `-|A| * (x_{i+2} - x_{i+1})` and
`-|A| * (x_{i+1} - x_i)`. -/
noncomputable def quadTridiagMatrix (A : ℝ) {n : ℕ} (x : Fin (n + 2) → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if i = j then |A| * (x i.succ.succ - x i.castSucc.castSucc)
    else if j.val = i.val + 1 then -|A| * (x i.succ.succ - x i.castSucc.succ)
    else if i.val = j.val + 1 then -|A| * (x i.castSucc.succ - x i.castSucc.castSucc)
    else 0

theorem quadTridiagMatrix_def (A : ℝ) {n : ℕ} (x : Fin (n + 2) → ℝ) :
    quadTridiagMatrix A x =
      Matrix.of fun i j ↦
        if i = j then |A| * (x i.succ.succ - x i.castSucc.castSucc)
        else if j.val = i.val + 1 then -|A| * (x i.succ.succ - x i.castSucc.succ)
        else if i.val = j.val + 1 then -|A| * (x i.castSucc.succ - x i.castSucc.castSucc)
        else 0 := by rfl

@[simp, grind =]
theorem quadTridiagMatrix_apply_diag (A : ℝ) {n : ℕ} (x : Fin (n + 2) → ℝ) (i : Fin n) :
    quadTridiagMatrix A x i i = |A| * (x i.succ.succ - x i.castSucc.castSucc) := by
  simp [quadTridiagMatrix]

/-- Superdiagonal entry `(i, j)` of `quadTridiagMatrix A x` when `j.val = i.val + 1`. -/
theorem quadTridiagMatrix_apply_superdiag (A : ℝ) {n : ℕ} (x : Fin (n + 2) → ℝ)
    {i j : Fin n} (hij : j.val = i.val + 1) :
    quadTridiagMatrix A x i j = -|A| * (x i.succ.succ - x i.castSucc.succ) := by
  have hne : i ≠ j := fun h ↦ by omega
  rw [quadTridiagMatrix_def, Matrix.of_apply, ite_eq_right hne, ite_eq_left hij]

/-- Subdiagonal entry `(i, j)` of `quadTridiagMatrix A x` when `i.val = j.val + 1`. -/
theorem quadTridiagMatrix_apply_subdiag (A : ℝ) {n : ℕ} (x : Fin (n + 2) → ℝ)
    {i j : Fin n} (hij : i.val = j.val + 1) :
    quadTridiagMatrix A x i j = -|A| * (x i.castSucc.succ - x i.castSucc.castSucc) := by
  have hne : i ≠ j := fun h ↦ by omega
  have hsup : j.val ≠ i.val + 1 := by omega
  rw [quadTridiagMatrix_def, Matrix.of_apply, ite_eq_right hne, ite_eq_right hsup, ite_eq_left hij]

/-- Non-adjacent off-diagonal entry `(i, j)` of `quadTridiagMatrix A x` vanishes. -/
theorem quadTridiagMatrix_apply_off (A : ℝ) {n : ℕ} (x : Fin (n + 2) → ℝ)
    {i j : Fin n} (hne : i ≠ j) (hsup : j.val ≠ i.val + 1) (hsub : i.val ≠ j.val + 1) :
    quadTridiagMatrix A x i j = 0 := by
  rw [quadTridiagMatrix_def, Matrix.of_apply, ite_eq_right hne, ite_eq_right hsup,
    ite_eq_right hsub]

/-- `quadTridiagMatrix A x` is symmetric for every `A : ℝ` and `x : Fin (n + 2) → ℝ`. -/
theorem isSymm_quadTridiagMatrix (A : ℝ) {n : ℕ} (x : Fin (n + 2) → ℝ) :
    (quadTridiagMatrix A x).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · have hji : j ≠ i := Ne.symm hij
    by_cases hsup : j.val = i.val + 1
    · rw [quadTridiagMatrix_apply_superdiag A x hsup, quadTridiagMatrix_apply_subdiag A x hsup]
      have h1 : j.castSucc.succ = i.succ.succ := by ext; simp [hsup]
      have h2 : j.castSucc.castSucc = i.castSucc.succ := by ext; simp [hsup]
      rw [h1, h2]
    · by_cases hsub : i.val = j.val + 1
      · rw [quadTridiagMatrix_apply_subdiag A x hsub, quadTridiagMatrix_apply_superdiag A x hsub]
        have h1 : i.castSucc.succ = j.succ.succ := by ext; simp [hsub]
        have h2 : i.castSucc.castSucc = j.castSucc.succ := by ext; simp [hsub]
        rw [h1, h2]
      · rw [quadTridiagMatrix_apply_off A x hij hsup hsub,
          quadTridiagMatrix_apply_off A x hji hsub hsup]

/-- Coordinate partial derivative of `quadCubicSum A a b`: the `i`-th partial derivative equals
`|A| / 2 * ((x_{i+1} - x_i) ^ 2 - (x_{i+2} - x_{i+1}) ^ 2)`. -/
theorem partialDeriv_quadCubicSum (A a b : ℝ) {n : ℕ} (i : Fin n)
    (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.partialDeriv i (quadCubicSum A a b) u =
      |A| / 2 *
        ((extendPartition a b u.ofLp i.castSucc.succ -
            extendPartition a b u.ofLp i.castSucc.castSucc) ^ 2 -
          (extendPartition a b u.ofLp i.succ.succ -
            extendPartition a b u.ofLp i.castSucc.succ) ^ 2) := by
  let g : Fin (n + 1) → EuclideanSpace ℝ (Fin n) → ℝ := fun k v ↦
    extendPartition a b v.ofLp k.succ - extendPartition a b v.ofLp k.castSucc
  have hg_deriv : ∀ k : Fin (n + 1), HasFDerivAt (fun v ↦ g k v ^ 3)
      ((3 • g k u ^ (3 - 1)) •
        (extendPartitionCoordCLM k.succ - extendPartitionCoordCLM k.castSucc)) u := fun k ↦
    ((hasFDerivAt_extendPartition_coord a b k.succ u).fun_sub
      (hasFDerivAt_extendPartition_coord a b k.castSucc u)).pow 3
  have hsum : HasFDerivAt (quadCubicSum A a b)
      ((|A| / 6) • ∑ k : Fin (n + 1),
        (3 • g k u ^ (3 - 1)) •
          (extendPartitionCoordCLM k.succ - extendPartitionCoordCLM k.castSucc)) u :=
    (HasFDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ hg_deriv k).const_mul (|A| / 6)
  rw [EuclideanSpace.partialDeriv_of_hasFDerivAt hsum i]
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, sub_apply,
    extendPartitionCoordCLM_apply_single, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul, Fin.succ_inj]
  have hcast : ∀ k : Fin (n + 1), (k.castSucc = i.castSucc.succ) ↔ k = i.succ := fun k ↦ by
    rw [Fin.succ_castSucc i, Fin.castSucc_inj]
  simp_rw [hcast, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  dsimp only [g]
  rw [← Fin.succ_castSucc]
  ring

/-- For `u ∈ openPartitionDomain n a b`, the `i`-th partial derivative of
`interiorPolygonalArea (quadParabola A B C) a b` at `u` equals
`|A| / 2 * ((x_{i+1} - x_i) ^ 2 - (x_{i+2} - x_{i+1}) ^ 2)`. -/
theorem partialDeriv_interiorPolygonalArea_quadParabola {n : ℕ} (A B C : ℝ) {a b : ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ openPartitionDomain n a b) (i : Fin n) :
    EuclideanSpace.partialDeriv i (interiorPolygonalArea (quadParabola A B C) a b) u =
      |A| / 2 *
        ((extendPartition a b u.ofLp i.castSucc.succ -
            extendPartition a b u.ofLp i.castSucc.castSucc) ^ 2 -
          (extendPartition a b u.ofLp i.succ.succ -
            extendPartition a b u.ofLp i.castSucc.succ) ^ 2) := by
  rw [EuclideanSpace.partialDeriv_congr_nhds i
    (interiorPolygonalArea_quadParabola_eventuallyEq_quadCubicSum A B C hu)]
  exact partialDeriv_quadCubicSum A a b i u

/-- Explicit tridiagonal formula for the Hessian matrix of `quadCubicSum A a b` at every
`u : EuclideanSpace ℝ (Fin n)`. -/
theorem hessianMatrix_quadCubicSum (A a b : ℝ) {n : ℕ} (u : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace.hessianMatrix (quadCubicSum A a b) u =
      quadTridiagMatrix A (extendPartition a b u.ofLp) := by
  ext i j
  let d₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦
    extendPartition a b v.ofLp i.castSucc.succ - extendPartition a b v.ofLp i.castSucc.castSucc
  let d₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦
    extendPartition a b v.ofLp i.succ.succ - extendPartition a b v.ofLp i.castSucc.succ
  have hd₁ : HasFDerivAt (fun v ↦ d₁ v ^ 2)
      ((2 • d₁ u ^ (2 - 1)) •
        (extendPartitionCoordCLM i.castSucc.succ - extendPartitionCoordCLM i.castSucc.castSucc))
      u :=
    ((hasFDerivAt_extendPartition_coord a b i.castSucc.succ u).fun_sub
      (hasFDerivAt_extendPartition_coord a b i.castSucc.castSucc u)).pow 2
  have hd₂ : HasFDerivAt (fun v ↦ d₂ v ^ 2)
      ((2 • d₂ u ^ (2 - 1)) •
        (extendPartitionCoordCLM i.succ.succ - extendPartitionCoordCLM i.castSucc.succ)) u :=
    ((hasFDerivAt_extendPartition_coord a b i.succ.succ u).fun_sub
      (hasFDerivAt_extendPartition_coord a b i.castSucc.succ u)).pow 2
  have hpd_eq : EuclideanSpace.partialDeriv i (quadCubicSum A a b) =
      fun v ↦ |A| / 2 * (d₁ v ^ 2 - d₂ v ^ 2) :=
    funext (partialDeriv_quadCubicSum A a b i)
  have hpd_deriv : HasFDerivAt (EuclideanSpace.partialDeriv i (quadCubicSum A a b))
      ((|A| / 2) •
        (((2 • d₁ u ^ (2 - 1)) •
            (extendPartitionCoordCLM i.castSucc.succ -
              extendPartitionCoordCLM i.castSucc.castSucc)) -
          ((2 • d₂ u ^ (2 - 1)) •
            (extendPartitionCoordCLM i.succ.succ - extendPartitionCoordCLM i.castSucc.succ))))
      u := by
    rw [hpd_eq]
    exact (hd₁.fun_sub hd₂).const_mul (|A| / 2)
  rw [EuclideanSpace.hessianMatrix_apply_of_hasFDerivAt hpd_deriv j]
  conv_lhs =>
    simp only [smul_apply, sub_apply, extendPartitionCoordCLM_apply_single, nsmul_eq_mul,
      Nat.cast_ofNat, smul_eq_mul, Fin.succ_inj, Fin.castSucc_inj]
  have hsup_iff : (i.succ = j.castSucc) ↔ j.val = i.val + 1 := by
    simp [Fin.ext_iff]
    omega
  have hsub_iff : (i.castSucc.castSucc = j.castSucc.succ) ↔ i.val = j.val + 1 := by
    simp [Fin.ext_iff]
  conv_lhs => simp only [hsup_iff, hsub_iff]
  by_cases hij : i = j
  · subst hij
    have h1 : ¬ i.val = i.val + 1 := by omega
    rw [quadTridiagMatrix_apply_diag, ite_eq_left rfl, ite_eq_right h1]
    dsimp only [d₁, d₂]
    ring
  · by_cases hsup : j.val = i.val + 1
    · have hsub : ¬ i.val = j.val + 1 := by omega
      rw [quadTridiagMatrix_apply_superdiag A _ hsup, ite_eq_right hij, ite_eq_right hsub,
        ite_eq_left hsup]
      dsimp only [d₁, d₂]
      ring
    · by_cases hsub : i.val = j.val + 1
      · rw [quadTridiagMatrix_apply_subdiag A _ hsub, ite_eq_right hij, ite_eq_left hsub,
          ite_eq_right hsup]
        dsimp only [d₁, d₂]
        ring
      · rw [quadTridiagMatrix_apply_off A _ hij hsup hsub, ite_eq_right hij, ite_eq_right hsub,
          ite_eq_right hsup]
        ring

/-- For `u ∈ openPartitionDomain n a b`, the Hessian matrix of
`interiorPolygonalArea (quadParabola A B C) a b` at `u` equals
`quadTridiagMatrix A (extendPartition a b u.ofLp)`. -/
theorem hessianMatrix_interiorPolygonalArea_quadParabola {n : ℕ} (A B C : ℝ) {a b : ℝ}
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ openPartitionDomain n a b) :
    EuclideanSpace.hessianMatrix (interiorPolygonalArea (quadParabola A B C) a b) u =
      quadTridiagMatrix A (extendPartition a b u.ofLp) := by
  rw [EuclideanSpace.hessianMatrix_congr_nhds
    (interiorPolygonalArea_quadParabola_eventuallyEq_quadCubicSum A B C hu)]
  exact hessianMatrix_quadCubicSum A a b u

/-! ### Telescoping quadratic form and positive definiteness of the Hessian matrix -/

private lemma extendPartition_interiorNodes_add_smul {n : ℕ} (x : Fin (n + 2) → ℝ)
    (v : Fin n → ℝ) (t : ℝ) (j : Fin (n + 2)) :
    extendPartition (x 0) (x (Fin.last (n + 1)))
        (WithLp.toLp 2 (interiorNodes x) + t • WithLp.toLp 2 v).ofLp j =
      x j + t * extendPartition 0 0 v j := by
  refine Fin.cases ?_ (fun k ↦ Fin.lastCases ?_ (fun i ↦ ?_) k) j
  · simp
  · rw [Fin.succ_last]
    simp
  · simp

/-- Quadratic form identity for `quadTridiagMatrix A x`: for every `v : Fin n → ℝ`, extending `v`
by zero at both endpoints expresses `vᵀ (quadTridiagMatrix A x) v` as
`|A| * ∑ k : Fin (n + 1), (x_{k+1} - x_k) * (v_{k+1} - v_k) ^ 2`. -/
theorem dotProduct_quadTridiagMatrix_mulVec (A : ℝ) {n : ℕ} (x : Fin (n + 2) → ℝ)
    (v : Fin n → ℝ) :
    star v ⬝ᵥ (quadTridiagMatrix A x *ᵥ v) =
      |A| * ∑ k : Fin (n + 1),
        (x k.succ - x k.castSucc) *
          (extendPartition 0 0 v k.succ - extendPartition 0 0 v k.castSucc) ^ 2 := by
  let a : ℝ := x 0
  let b : ℝ := x (Fin.last (n + 1))
  let u : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (interiorNodes x)
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 v
  let F : EuclideanSpace ℝ (Fin n) → ℝ := quadCubicSum A a b
  let ℓ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ u + t • w
  let dx : Fin (n + 1) → ℝ := fun k ↦ x k.succ - x k.castSucc
  let dv : Fin (n + 1) → ℝ := fun k ↦
    extendPartition 0 0 v k.succ - extendPartition 0 0 v k.castSucc
  have hℓ : ∀ t : ℝ, HasDerivAt ℓ w t := fun t ↦
    (((hasDerivAt_id t).smul_const w).const_add u).congr_deriv (one_smul ℝ w)
  have hℓ0 : ℓ 0 = u := by simp [ℓ]
  have hFat : ∀ y : EuclideanSpace ℝ (Fin n), ContDiffAt ℝ 2 F y := fun _ ↦
    ((contDiff_quadCubicSum A a b).of_le le_top).contDiffAt
  have h₁ : ∀ t : ℝ, HasDerivAt (F ∘ ℓ) (fderiv ℝ F (ℓ t) w) t := fun t ↦
    ((hFat (ℓ t)).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt t (hℓ t)
  have h₂ : HasDerivAt (fun t ↦ fderiv ℝ F (ℓ t) w) (fderiv ℝ (fderiv ℝ F) u w w) 0 := by
    have hcomp := ((hFat (ℓ 0)).hasFDerivAt_fderiv_apply le_rfl w).comp_hasDerivAt 0 (hℓ 0)
    exact hcomp.congr_deriv (by rw [hℓ0]; rfl)
  have hFℓ : ∀ t : ℝ, (F ∘ ℓ) t = |A| / 6 * ∑ k : Fin (n + 1), (dx k + t * dv k) ^ 3 := by
    intro t
    simp only [Function.comp_apply, F, quadCubicSum_def, ℓ, a, b, u, w]
    refine congrArg (|A| / 6 * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
    rw [extendPartition_interiorNodes_add_smul, extendPartition_interiorNodes_add_smul]
    dsimp only [dx, dv]
    ring
  have h₁_poly : ∀ t : ℝ, HasDerivAt (F ∘ ℓ)
      (|A| / 6 * ∑ k : Fin (n + 1), 3 * (dx k + t * dv k) ^ 2 * dv k) t := by
    intro t
    rw [show F ∘ ℓ = fun s ↦ |A| / 6 * ∑ k : Fin (n + 1), (dx k + s * dv k) ^ 3
      from funext hFℓ]
    refine (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ ?_).const_mul (|A| / 6)
    have hlin : HasDerivAt (fun s : ℝ ↦ dx k + s * dv k) (dv k) t :=
      (((hasDerivAt_id t).mul_const (dv k)).const_add (dx k)).congr_deriv (one_mul (dv k))
    exact (hlin.fun_pow 3).congr_deriv (by ring)
  have hfderiv_eq : (fun t : ℝ ↦ fderiv ℝ F (ℓ t) w) =
      fun t : ℝ ↦ |A| / 6 * ∑ k : Fin (n + 1), 3 * (dx k + t * dv k) ^ 2 * dv k :=
    funext fun t ↦ (h₁ t).unique (h₁_poly t)
  have h₂_poly : HasDerivAt
      (fun t : ℝ ↦ |A| / 6 * ∑ k : Fin (n + 1), 3 * (dx k + t * dv k) ^ 2 * dv k)
      (|A| * ∑ k : Fin (n + 1), dx k * dv k ^ 2) 0 := by
    have hraw : HasDerivAt
        (fun t : ℝ ↦ |A| / 6 * ∑ k : Fin (n + 1), 3 * (dx k + t * dv k) ^ 2 * dv k)
        (|A| / 6 * ∑ k : Fin (n + 1), 3 * (2 * (dx k + 0 * dv k) ^ (2 - 1) * dv k) * dv k) 0 := by
      refine (HasDerivAt.fun_sum fun k (_ : k ∈ Finset.univ) ↦ ?_).const_mul (|A| / 6)
      have hlin : HasDerivAt (fun s : ℝ ↦ dx k + s * dv k) (dv k) 0 :=
        (((hasDerivAt_id (0 : ℝ)).mul_const (dv k)).const_add (dx k)).congr_deriv (one_mul (dv k))
      exact (((hlin.fun_pow 2).const_mul 3).mul_const (dv k)).congr_deriv (by ring)
    refine hraw.congr_deriv ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfderiv_eq] at h₂
  have h2nd : fderiv ℝ (fderiv ℝ F) u w w = |A| * ∑ k : Fin (n + 1), dx k * dv k ^ 2 :=
    h₂.unique h₂_poly
  have hx_eq : extendPartition a b u.ofLp = x := extendPartition_interiorNodes rfl rfl
  conv_lhs => rw [← hx_eq, ← hessianMatrix_quadCubicSum A a b u]
  rw [EuclideanSpace.dotProduct_hessianMatrix_mulVec (hFat u) v]
  exact h2nd

/-- Whenever `A ≠ 0` and `x : Fin (n + 2) → ℝ` is strictly increasing, `quadTridiagMatrix A x` is
positive definite. -/
theorem posDef_quadTridiagMatrix {n : ℕ} {A : ℝ} {x : Fin (n + 2) → ℝ}
    (hA : A ≠ 0) (hx : StrictMono x) : (quadTridiagMatrix A x).PosDef := by
  have hHerm : (quadTridiagMatrix A x).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact isSymm_quadTridiagMatrix A x
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun v hv ↦ ?_
  rw [dotProduct_quadTridiagMatrix_mulVec]
  refine mul_pos (abs_pos.mpr hA) ?_
  have hnonneg : ∀ k ∈ (Finset.univ : Finset (Fin (n + 1))),
      0 ≤ (x k.succ - x k.castSucc) *
        (extendPartition 0 0 v k.succ - extendPartition 0 0 v k.castSucc) ^ 2 :=
    fun k _ ↦ mul_nonneg (sub_pos.mpr (hx k.castSucc_lt_succ)).le (sq_nonneg _)
  by_contra! hle
  have hsum_zero : ∑ k : Fin (n + 1),
      (x k.succ - x k.castSucc) *
        (extendPartition 0 0 v k.succ - extendPartition 0 0 v k.castSucc) ^ 2 = 0 :=
    le_antisymm hle (Finset.sum_nonneg hnonneg)
  have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum_zero
  have hstep : ∀ k : Fin (n + 1),
      extendPartition 0 0 v k.succ = extendPartition 0 0 v k.castSucc := by
    intro k
    have hk := hterm_zero k (Finset.mem_univ k)
    have hdx_ne : x k.succ - x k.castSucc ≠ 0 := (sub_pos.mpr (hx k.castSucc_lt_succ)).ne'
    have hsq : (extendPartition 0 0 v k.succ - extendPartition 0 0 v k.castSucc) ^ 2 = 0 :=
      (mul_eq_zero.mp hk).resolve_left hdx_ne
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hall : ∀ j : Fin (n + 2), extendPartition 0 0 v j = 0 :=
    Fin.induction (extendPartition_zero 0 0 v) fun k ih ↦ (hstep k).trans ih
  exact hv (funext fun i ↦ by rw [← extendPartition_castSucc_succ 0 0 v i, hall]; rfl)

/-- For `A ≠ 0` and `u ∈ openPartitionDomain n a b`, the Hessian matrix of
`interiorPolygonalArea (quadParabola A B C) a b` at `u` is positive definite. -/
theorem posDef_hessianMatrix_interiorPolygonalArea_quadParabola {n : ℕ} {A : ℝ} (B C : ℝ)
    {a b : ℝ} {u : EuclideanSpace ℝ (Fin n)} (hA : A ≠ 0)
    (hu : u ∈ openPartitionDomain n a b) :
    (EuclideanSpace.hessianMatrix (interiorPolygonalArea (quadParabola A B C) a b) u).PosDef := by
  rw [hessianMatrix_interiorPolygonalArea_quadParabola A B C hu]
  exact posDef_quadTridiagMatrix hA (mem_openPartitionDomain_iff.mp hu)

/-! ### Uniform partition and global minimization of polygonal enclosed area -/

/-- The uniform `(n + 2)`-node partition `i ↦ a + i * ((b - a) / (n + 1))` of `[a, b]`. -/
noncomputable def uniformPartition (a b : ℝ) (n : ℕ) (i : Fin (n + 2)) : ℝ :=
  a + (i : ℝ) * ((b - a) / ((n : ℝ) + 1))

theorem uniformPartition_def (a b : ℝ) (n : ℕ) (i : Fin (n + 2)) :
    uniformPartition a b n i = a + (i : ℝ) * ((b - a) / ((n : ℝ) + 1)) := by rfl

@[simp, grind =]
theorem uniformPartition_zero (a b : ℝ) (n : ℕ) :
    uniformPartition a b n 0 = a := by
  simp [uniformPartition]

@[simp, grind =]
theorem uniformPartition_last (a b : ℝ) (n : ℕ) :
    uniformPartition a b n (Fin.last (n + 1)) = b := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp only [uniformPartition, Fin.val_last, Nat.cast_add, Nat.cast_one]
  field_simp [hn]
  ring

/-- Every consecutive subinterval of `uniformPartition a b n` has length `(b - a) / (n + 1)`. -/
theorem uniformPartition_succ_sub_castSucc (a b : ℝ) (n : ℕ) (i : Fin (n + 1)) :
    uniformPartition a b n i.succ - uniformPartition a b n i.castSucc =
      (b - a) / ((n : ℝ) + 1) := by
  simp only [uniformPartition, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one]
  ring

/-- When `a < b`, `uniformPartition a b n` is strictly increasing. -/
theorem strictMono_uniformPartition {a b : ℝ} (hab : a < b) (n : ℕ) :
    StrictMono (uniformPartition a b n) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  rw [← sub_pos, uniformPartition_succ_sub_castSucc]
  exact div_pos (sub_pos.mpr hab) (by positivity)

/-- The interior node vector in `EuclideanSpace ℝ (Fin n)` extracted from
`uniformPartition a b n`. -/
noncomputable def uniformInteriorVec (a b : ℝ) (n : ℕ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (interiorNodes (uniformPartition a b n))

theorem uniformInteriorVec_def (a b : ℝ) (n : ℕ) :
    uniformInteriorVec a b n = WithLp.toLp 2 (interiorNodes (uniformPartition a b n)) := by rfl

@[simp, grind =]
theorem extendPartition_uniformInteriorVec (a b : ℝ) (n : ℕ) :
    extendPartition a b (uniformInteriorVec a b n).ofLp = uniformPartition a b n :=
  extendPartition_interiorNodes (uniformPartition_zero a b n) (uniformPartition_last a b n)

/-- When `a < b`, `uniformInteriorVec a b n` belongs to `openPartitionDomain n a b`. -/
theorem uniformInteriorVec_mem_openPartitionDomain {a b : ℝ} (hab : a < b) (n : ℕ) :
    uniformInteriorVec a b n ∈ openPartitionDomain n a b :=
  interiorNodes_toLp_mem_openPartitionDomain (uniformPartition_zero a b n)
    (uniformPartition_last a b n) (strictMono_uniformPartition hab n)

/-- Minimum polygonal enclosed area `|A| / (6 * (n + 1) ^ 2) * (b - a) ^ 3` achieved on `[a, b]`
for `quadParabola A B C` with `n` interior nodes. -/
noncomputable def quadMinArea (A a b : ℝ) (n : ℕ) : ℝ :=
  |A| / (6 * ((n : ℝ) + 1) ^ 2) * (b - a) ^ 3

theorem quadMinArea_def (A a b : ℝ) (n : ℕ) :
    quadMinArea A a b n = |A| / (6 * ((n : ℝ) + 1) ^ 2) * (b - a) ^ 3 := by rfl

/-- For `a < b`, the polygonal enclosed area of `quadParabola A B C` at `uniformPartition a b n`
equals `quadMinArea A a b n`. -/
theorem polygonalArea_quadParabola_uniformPartition (A B C : ℝ) {a b : ℝ} (hab : a < b) (n : ℕ) :
    polygonalArea (quadParabola A B C) (uniformPartition a b n) = quadMinArea A a b n := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  rw [polygonalArea_quadParabola A B C (strictMono_uniformPartition hab n)]
  simp_rw [uniformPartition_succ_sub_castSucc]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, quadMinArea_def]
  field_simp [hn]

/-- For `a < b`, `interiorPolygonalArea (quadParabola A B C) a b` evaluated at
`uniformInteriorVec a b n` equals `quadMinArea A a b n`. -/
theorem interiorPolygonalArea_quadParabola_uniformInteriorVec (A B C : ℝ) {a b : ℝ}
    (hab : a < b) (n : ℕ) :
    interiorPolygonalArea (quadParabola A B C) a b (uniformInteriorVec a b n) =
      quadMinArea A a b n := by
  rw [interiorPolygonalArea_apply, extendPartition_uniformInteriorVec]
  exact polygonalArea_quadParabola_uniformPartition A B C hab n

/-- For `a < b`, `uniformInteriorVec a b n` is a critical point of
`interiorPolygonalArea (quadParabola A B C) a b` with zero gradient. -/
theorem gradient_interiorPolygonalArea_quadParabola_uniformInteriorVec (A B C : ℝ) {a b : ℝ}
    (hab : a < b) (n : ℕ) :
    ∇ (interiorPolygonalArea (quadParabola A B C) a b) (uniformInteriorVec a b n) = 0 := by
  rw [EuclideanSpace.gradient_eq_zero_iff_forall_partialDeriv]
  intro i
  rw [partialDeriv_interiorPolygonalArea_quadParabola A B C
    (uniformInteriorVec_mem_openPartitionDomain hab n) i,
    extendPartition_uniformInteriorVec]
  have h1 := uniformPartition_succ_sub_castSucc a b n i.castSucc
  have h2 := uniformPartition_succ_sub_castSucc a b n i.succ
  rw [← Fin.succ_castSucc] at h2
  rw [h1, h2, sub_self, mul_zero]

/-- For `A ≠ 0` and `a < b`, `uniformInteriorVec a b n` is the unique global minimizer of
`interiorPolygonalArea (quadParabola A B C) a b` on `openPartitionDomain n a b`, attaining
`quadMinArea A a b n`. -/
theorem isUniqueGlobalMinOn_interiorPolygonalArea_quadParabola {n : ℕ} {A : ℝ} (B C : ℝ)
    {a b : ℝ} (hA : A ≠ 0) (hab : a < b) :
    IsMinOn (interiorPolygonalArea (quadParabola A B C) a b) (openPartitionDomain n a b)
      (uniformInteriorVec a b n) ∧
      ∀ u ∈ openPartitionDomain n a b,
        interiorPolygonalArea (quadParabola A B C) a b u ≤ quadMinArea A a b n →
          u = uniformInteriorVec a b n := by
  have hmin := EuclideanSpace.isUniqueGlobalMinOn_of_gradient_eq_zero_of_posDef_hessianMatrix
    (convex_openPartitionDomain n a b)
    (isOpen_openPartitionDomain n a b)
    ((contDiffOn_interiorPolygonalArea_quadParabola A B C a b).of_le le_top)
    (uniformInteriorVec_mem_openPartitionDomain hab n)
    (gradient_interiorPolygonalArea_quadParabola_uniformInteriorVec A B C hab n)
    (fun _ hu ↦ posDef_hessianMatrix_interiorPolygonalArea_quadParabola B C hA hu)
  refine ⟨hmin.1, fun u hu hle ↦ hmin.2 u hu ?_⟩
  rwa [interiorPolygonalArea_quadParabola_uniformInteriorVec A B C hab n]

/-- For any strictly increasing partition `x : Fin (n + 2) → ℝ` with `x 0 = a` and
`x (Fin.last (n + 1)) = b`, `quadMinArea A a b n ≤ polygonalArea (quadParabola A B C) x`. -/
theorem quadMinArea_le_polygonalArea_quadParabola {n : ℕ} (A B C : ℝ) {a b : ℝ}
    {x : Fin (n + 2) → ℝ} (hx0 : x 0 = a) (hxl : x (Fin.last (n + 1)) = b)
    (hx : StrictMono x) :
    quadMinArea A a b n ≤ polygonalArea (quadParabola A B C) x := by
  rcases eq_or_ne A 0 with rfl | hA
  · simp [quadMinArea_def, polygonalArea_quadParabola 0 B C hx]
  · have hu : WithLp.toLp 2 (interiorNodes x) ∈ openPartitionDomain n a b :=
      interiorNodes_toLp_mem_openPartitionDomain hx0 hxl hx
    have hab : a < b := lt_of_mem_openPartitionDomain hu
    have hle : interiorPolygonalArea (quadParabola A B C) a b (uniformInteriorVec a b n) ≤
        interiorPolygonalArea (quadParabola A B C) a b (WithLp.toLp 2 (interiorNodes x)) :=
      (isUniqueGlobalMinOn_interiorPolygonalArea_quadParabola B C hA hab).1 hu
    rwa [interiorPolygonalArea_quadParabola_uniformInteriorVec A B C hab n,
      ← polygonalArea_eq_interiorPolygonalArea (quadParabola A B C) hx0 hxl] at hle

/-- For `A ≠ 0` and any strictly increasing partition `x : Fin (n + 2) → ℝ` with `x 0 = a` and
`x (Fin.last (n + 1)) = b`, the polygonal enclosed area equals `quadMinArea A a b n` if and only
if `x = uniformPartition a b n`. -/
theorem polygonalArea_quadParabola_eq_quadMinArea_iff {n : ℕ} {A : ℝ} (B C : ℝ) {a b : ℝ}
    {x : Fin (n + 2) → ℝ} (hA : A ≠ 0) (hx0 : x 0 = a) (hxl : x (Fin.last (n + 1)) = b)
    (hx : StrictMono x) :
    polygonalArea (quadParabola A B C) x = quadMinArea A a b n ↔
      x = uniformPartition a b n := by
  have hu : WithLp.toLp 2 (interiorNodes x) ∈ openPartitionDomain n a b :=
    interiorNodes_toLp_mem_openPartitionDomain hx0 hxl hx
  have hab : a < b := lt_of_mem_openPartitionDomain hu
  constructor
  · intro heq
    have hle : interiorPolygonalArea (quadParabola A B C) a b (WithLp.toLp 2 (interiorNodes x)) ≤
        quadMinArea A a b n := by
      rw [← polygonalArea_eq_interiorPolygonalArea (quadParabola A B C) hx0 hxl, heq]
    have hu_eq := (isUniqueGlobalMinOn_interiorPolygonalArea_quadParabola B C hA hab).2 _ hu hle
    calc
      x = extendPartition a b (WithLp.toLp 2 (interiorNodes x)).ofLp :=
        (extendPartition_interiorNodes hx0 hxl).symm
      _ = extendPartition a b (uniformInteriorVec a b n).ofLp := by rw [hu_eq]
      _ = uniformPartition a b n := extendPartition_uniformInteriorVec a b n
  · rintro rfl
    exact polygonalArea_quadParabola_uniformPartition A B C hab n

/-- For `a < b`, `quadMinArea A a b n` is the least element of the set of polygonal enclosed areas
of `quadParabola A B C` over all strictly increasing `(n + 2)`-node partitions of `[a, b]`. -/
theorem isLeast_polygonalArea_quadParabola (A B C : ℝ) {a b : ℝ} (hab : a < b) (n : ℕ) :
    IsLeast
      (polygonalArea (quadParabola A B C) ''
        {x : Fin (n + 2) → ℝ | x 0 = a ∧ x (Fin.last (n + 1)) = b ∧ StrictMono x})
      (quadMinArea A a b n) := by
  refine ⟨⟨uniformPartition a b n, ⟨uniformPartition_zero a b n, uniformPartition_last a b n,
      strictMono_uniformPartition hab n⟩,
    polygonalArea_quadParabola_uniformPartition A B C hab n⟩, ?_⟩
  rintro _ ⟨x, ⟨hx0, hxl, hx⟩, rfl⟩
  exact quadMinArea_le_polygonalArea_quadParabola A B C hx0 hxl hx

/-- For `a < b`, the infimum of `polygonalArea (quadParabola A B C)` over all strictly increasing
`(n + 2)`-node partitions of `[a, b]` equals `quadMinArea A a b n`. -/
theorem sInf_polygonalArea_quadParabola (A B C : ℝ) {a b : ℝ} (hab : a < b) (n : ℕ) :
    sInf
      (polygonalArea (quadParabola A B C) ''
        {x : Fin (n + 2) → ℝ | x 0 = a ∧ x (Fin.last (n + 1)) = b ∧ StrictMono x}) =
      quadMinArea A a b n :=
  (isLeast_polygonalArea_quadParabola A B C hab n).csInf_eq

/-- Concrete benchmark check for `y = x ^ 2` on `[0, 1]` with `n = 2` interior nodes: the optimal
interior nodes are `1 / 3` and `2 / 3`, and the minimum polygonal enclosed area is `1 / 54`. -/
theorem uniformPartition_unit_two_nodes :
    uniformPartition 0 1 2 1 = 1 / 3 ∧
      uniformPartition 0 1 2 2 = 2 / 3 ∧
      quadMinArea 1 0 1 2 = 1 / 54 := by
  simp only [uniformPartition_def, quadMinArea_def]
  norm_num

end PiecewiseLinear

end Papers.arxiv_2607_24828
