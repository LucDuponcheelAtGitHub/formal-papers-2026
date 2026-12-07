module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgios Leventidis, Evangelos Melas, "A
   Differential-Geometric Framework for Risk-Optimal Asset Reallocation", arXiv:2609.22459v1,
   https://arxiv.org/abs/2609.22459v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Riemannian.MatrixMetric
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
# Markowitz Target, Direct Rebalancing, and Myopic Projected Gradient-Ascent Flow

This module formalizes the mean–variance optimization target, the straight-line direct rebalancing
path $p_0$, and the myopic projected gradient-ascent flow $p_1$ on the budget hyperplane
$\{w \in \mathbb{R}^n : \mathbf{1}^\top w = 1\}$ from Sections 3.2 and 3.5 of
`paper.tex` (`arXiv:2609.22459`), proved under standard Lean
axioms.

## Main declarations

* `Papers.«arxiv-2609.22459».markowitzObj`, `Papers.«arxiv-2609.22459».onesVec`,
  `Papers.«arxiv-2609.22459».mertonA`, `Papers.«arxiv-2609.22459».mertonB`,
  `Papers.«arxiv-2609.22459».markowitzGMV`, `Papers.«arxiv-2609.22459».markowitzTarget`:
  the Markowitz mean–variance objective, Merton constants, global minimum-variance portfolio, and
  closed-form two-fund target portfolio $B$, together with strict global optimality
  (`markowitzObj_le_markowitzTarget`, `markowitzObj_eq_markowitzTarget_iff`) and the high
  risk-aversion limit (`tendsto_markowitzTarget_atTop`).
* `Papers.«arxiv-2609.22459».directPath`, `Papers.«arxiv-2609.22459».budgetProj`:
  the straight-line path $p_0(t) = (1 - t) A + t B$ and the orthogonal projection
  $P = I - \tfrac{1}{n}\mathbf{1}\mathbf{1}^\top$ onto the budget-neutral tangent hyperplane.
* `Papers.«arxiv-2609.22459».flowGen`, `Papers.«arxiv-2609.22459».gradFlowPath`:
  the projected gradient-ascent flow $p_1$ solving $\dot{w} = P(\mu - 2\lambda\Sigma w)$ with
  $w(0) = A$, together with budget conservation (`sum_gradFlowPath_eq_one`), ODE uniqueness
  (`eq_gradFlowPath_of_hasDerivAt`), equilibrium characterization (`gradFlowPath_const_iff`),
  exponential convergence (`exists_pos_norm_gradFlowPath_sub_le`, `tendsto_gradFlowPath_atTop`),
  and $L^1([0, \infty))$ speed integrability (`integrableOn_norm_deriv_gradFlowPath_Ici`).
* `Papers.«arxiv-2609.22459».exists_pos_gradFlowPath_not_mem_openSimplex`:
  concrete $3$-asset positive-definite counterexample showing that even when both $A$ and $B$ lie
  in the open probability simplex, the projected gradient flow $p_1$ can exit the open simplex in
  finite time.

## Source correspondence

* `paper.tex`, §3.2 (`\label{eq:markowitz}`, footnote 1):
  `markowitzObj`, `mertonA`, `mertonB`, `markowitzGMV`, `markowitzTarget`,
  `markowitzTarget_stationary`, `markowitzObj_le_markowitzTarget`,
  `markowitzObj_eq_markowitzTarget_iff`, `tendsto_markowitzTarget_atTop`.
* `paper.tex`, §3.5 (`\label{eq:gradflow}`):
  `directPath`, `budgetProj`, `flowGen`, `gradFlowPath`, `hasDerivAt_gradFlowPath`,
  `sum_gradFlowPath_eq_one`, `eq_gradFlowPath_of_hasDerivAt`, `gradFlowPath_const_iff`,
  `tendsto_gradFlowPath_atTop`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff Matrix Topology

namespace Papers.arxiv_2609_22459

/-! ### Markowitz Mean–Variance Objective and Closed-Form Target -/

section Markowitz

/-- The Markowitz mean–variance objective
$f(w) = \mu^\top w - \lambda w^\top \Sigma w$. -/
def markowitzObj {n : ℕ} (μ : EuclideanSpace ℝ (Fin n)) (lbd : ℝ)
    (Sigma : Matrix (Fin n) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ μ w - lbd * inner ℝ w (Matrix.toEuclideanLin Sigma w)

/-- Definitional unfolding of `markowitzObj`. -/
theorem markowitzObj_def {n : ℕ} (μ : EuclideanSpace ℝ (Fin n)) (lbd : ℝ)
    (Sigma : Matrix (Fin n) (Fin n) ℝ) (w : EuclideanSpace ℝ (Fin n)) :
    markowitzObj μ lbd Sigma w =
      inner ℝ μ w - lbd * inner ℝ w (Matrix.toEuclideanLin Sigma w) := rfl

/-- The all-ones vector $\mathbf{1} \in \mathbb{R}^n$ in `EuclideanSpace ℝ (Fin n)`. -/
def onesVec (n : ℕ) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun _ ↦ 1)

/-- Definitional unfolding of `onesVec`. -/
theorem onesVec_def (n : ℕ) : onesVec n = WithLp.toLp 2 (fun _ ↦ 1) := rfl

/-- Coordinate evaluation of `onesVec`. -/
@[simp, grind =]
theorem onesVec_apply (n : ℕ) (i : Fin n) : onesVec n i = 1 := rfl

/-- Inner product with `onesVec n` on the left equals the coordinate sum. -/
@[simp, grind =]
theorem inner_onesVec_left {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (onesVec n) v = ∑ i : Fin n, v i := by
  simp [PiLp.inner_apply]

/-- Inner product with `onesVec n` on the right equals the coordinate sum. -/
@[simp, grind =]
theorem inner_onesVec_right {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ v (onesVec n) = ∑ i : Fin n, v i := by
  rw [real_inner_comm, inner_onesVec_left]

/-- For positive dimension `n ≠ 0`, `onesVec n` is nonzero. -/
theorem onesVec_ne_zero (n : ℕ) [NeZero n] : onesVec n ≠ 0 := by
  intro h
  have h0 : onesVec n (0 : Fin n) = (0 : EuclideanSpace ℝ (Fin n)) (0 : Fin n) :=
    congrArg (fun u ↦ u 0) h
  simp at h0

/-- The first Merton constant $\mathsf{a} = \mathbf{1}^\top \Sigma^{-1} \mathbf{1}$. -/
def mertonA {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  inner ℝ (onesVec n) (Matrix.toEuclideanLin Sigma⁻¹ (onesVec n))

/-- Definitional unfolding of `mertonA`. -/
theorem mertonA_def {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) :
    mertonA Sigma = inner ℝ (onesVec n) (Matrix.toEuclideanLin Sigma⁻¹ (onesVec n)) := rfl

/-- The second Merton constant $\mathsf{b} = \mathbf{1}^\top \Sigma^{-1} \mu$. -/
def mertonB {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) (μ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ (onesVec n) (Matrix.toEuclideanLin Sigma⁻¹ μ)

/-- Definitional unfolding of `mertonB`. -/
theorem mertonB_def {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) :
    mertonB Sigma μ = inner ℝ (onesVec n) (Matrix.toEuclideanLin Sigma⁻¹ μ) := rfl

/-- The global minimum-variance portfolio $\Sigma^{-1}\mathbf{1} / \mathsf{a}$. -/
def markowitzGMV {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) : EuclideanSpace ℝ (Fin n) :=
  (mertonA Sigma)⁻¹ • Matrix.toEuclideanLin Sigma⁻¹ (onesVec n)

/-- Definitional unfolding of `markowitzGMV`. -/
theorem markowitzGMV_def {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) :
    markowitzGMV Sigma = (mertonA Sigma)⁻¹ • Matrix.toEuclideanLin Sigma⁻¹ (onesVec n) := rfl

/-- The closed-form Markowitz target portfolio
$B = \frac{\Sigma^{-1}\mathbf{1}}{\mathsf{a}} + \frac{1}{2\lambda}
\left(\Sigma^{-1}\mu - \frac{\mathsf{b}}{\mathsf{a}}\Sigma^{-1}\mathbf{1}\right)$. -/
def markowitzTarget {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (lbd : ℝ) : EuclideanSpace ℝ (Fin n) :=
  markowitzGMV Sigma +
    (2 * lbd)⁻¹ •
      (Matrix.toEuclideanLin Sigma⁻¹ μ -
        (mertonB Sigma μ / mertonA Sigma) • Matrix.toEuclideanLin Sigma⁻¹ (onesVec n))

/-- Definitional unfolding of `markowitzTarget`. -/
theorem markowitzTarget_def {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (lbd : ℝ) :
    markowitzTarget Sigma μ lbd =
      markowitzGMV Sigma +
        (2 * lbd)⁻¹ •
          (Matrix.toEuclideanLin Sigma⁻¹ μ -
            (mertonB Sigma μ / mertonA Sigma) • Matrix.toEuclideanLin Sigma⁻¹ (onesVec n)) := rfl

private lemma toEuclideanLin_mul_inv_self {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin Sigma (Matrix.toEuclideanLin Sigma⁻¹ v) = v := by
  have hmul : Sigma * Sigma⁻¹ = 1 :=
    Matrix.mul_nonsing_inv Sigma ((Matrix.isUnit_iff_isUnit_det Sigma).mp hSigma.isUnit)
  ext i
  change (Sigma *ᵥ (Sigma⁻¹ *ᵥ v.ofLp)) i = v.ofLp i
  rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec]

private lemma inner_toEuclideanLin_symm {n : ℕ} {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.IsSymm) (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ (Matrix.toEuclideanLin Sigma x) y = inner ℝ x (Matrix.toEuclideanLin Sigma y) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr hSigma) x y

/-- For positive dimension `n ≠ 0` and positive-definite `Sigma`, the first Merton constant
$\mathsf{a} = \mathbf{1}^\top \Sigma^{-1} \mathbf{1}$ is strictly positive. -/
theorem mertonA_pos {n : ℕ} [NeZero n] {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) :
    0 < mertonA Sigma := by
  rw [mertonA_def]
  exact ((TauCeti.Manifold.matrix_posDef_iff_isSymm_and_inner_pos Sigma⁻¹).1 hSigma.inv).2
    (onesVec n) (onesVec_ne_zero n)

/-- The global minimum-variance portfolio satisfies the unit-budget constraint
$\sum_i (\Sigma^{-1}\mathbf{1}/\mathsf{a})_i = 1$. -/
theorem sum_markowitzGMV_eq_one {n : ℕ} [NeZero n] {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) :
    ∑ i : Fin n, markowitzGMV Sigma i = 1 := by
  have ha : mertonA Sigma ≠ 0 := (mertonA_pos hSigma).ne'
  rw [← inner_onesVec_left, markowitzGMV_def, inner_smul_right, ← mertonA_def,
    inv_mul_cancel₀ ha]

/-- The closed-form Markowitz target satisfies the unit-budget constraint $\sum_i B_i = 1$. -/
theorem sum_markowitzTarget_eq_one {n : ℕ} [NeZero n] {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) (μ : EuclideanSpace ℝ (Fin n)) (lbd : ℝ) :
    ∑ i : Fin n, markowitzTarget Sigma μ lbd i = 1 := by
  have ha : mertonA Sigma ≠ 0 := (mertonA_pos hSigma).ne'
  rw [← inner_onesVec_left, markowitzTarget_def, inner_add_right, inner_onesVec_left,
    sum_markowitzGMV_eq_one hSigma, inner_smul_right, inner_sub_right, inner_smul_right,
    ← mertonB_def, ← mertonA_def, div_mul_cancel₀ _ ha, sub_self, mul_zero, add_zero]

/-- Lagrange stationarity of `markowitzTarget` on the budget hyperplane:
$\mu - 2\lambda \Sigma B - \frac{\mathsf{b} - 2\lambda}{\mathsf{a}} \mathbf{1} = 0$. -/
theorem markowitzTarget_stationary {n : ℕ} [NeZero n] {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) (μ : EuclideanSpace ℝ (Fin n)) {lbd : ℝ} (hlbd : 0 < lbd) :
    μ - (2 * lbd) • Matrix.toEuclideanLin Sigma (markowitzTarget Sigma μ lbd) -
        ((mertonB Sigma μ - 2 * lbd) / mertonA Sigma) • onesVec n = 0 := by
  have ha : mertonA Sigma ≠ 0 := (mertonA_pos hSigma).ne'
  have hl2 : 2 * lbd ≠ 0 := (mul_pos zero_lt_two hlbd).ne'
  have hlin : Matrix.toEuclideanLin Sigma (markowitzTarget Sigma μ lbd) =
      (mertonA Sigma)⁻¹ • onesVec n +
        (2 * lbd)⁻¹ • (μ - (mertonB Sigma μ / mertonA Sigma) • onesVec n) := by
    rw [markowitzTarget_def, map_add, markowitzGMV_def, map_smul, map_smul, map_sub, map_smul,
      toEuclideanLin_mul_inv_self hSigma, toEuclideanLin_mul_inv_self hSigma]
  rw [hlin, smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hl2, one_smul]
  ext i
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, onesVec_apply, PiLp.zero_apply,
    smul_eq_mul, mul_one]
  field_simp [ha]
  ring

/-- Quadratic completion identity for the Markowitz objective on the budget hyperplane:
$f(B) - f(w) = \lambda (w - B)^\top \Sigma (w - B)$ whenever $\sum_i w_i = 1$. -/
theorem markowitzObj_sub_eq {n : ℕ} [NeZero n] {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) (μ : EuclideanSpace ℝ (Fin n)) {lbd : ℝ} (hlbd : 0 < lbd)
    {w : EuclideanSpace ℝ (Fin n)} (hw : ∑ i : Fin n, w i = 1) :
    markowitzObj μ lbd Sigma (markowitzTarget Sigma μ lbd) - markowitzObj μ lbd Sigma w =
      lbd * inner ℝ (w - markowitzTarget Sigma μ lbd)
        (Matrix.toEuclideanLin Sigma (w - markowitzTarget Sigma μ lbd)) := by
  set B := markowitzTarget Sigma μ lbd
  set γ := (mertonB Sigma μ - 2 * lbd) / mertonA Sigma
  have hstat : (2 * lbd) • Matrix.toEuclideanLin Sigma B = μ - γ • onesVec n := by
    have h0 := markowitzTarget_stationary hSigma μ hlbd
    change μ - (2 * lbd) • Matrix.toEuclideanLin Sigma B - γ • onesVec n = 0 at h0
    have hneg : -(μ - (2 * lbd) • Matrix.toEuclideanLin Sigma B - γ • onesVec n) = 0 := by
      rw [h0, neg_zero]
    rw [← sub_eq_zero, ← hneg]
    abel
  have hsymm : Sigma.IsSymm := hSigma.isHermitian
  have hw1 : inner ℝ w (onesVec n) = 1 := by rw [inner_onesVec_right, hw]
  have hB1 : inner ℝ B (onesVec n) = 1 := by
    rw [inner_onesVec_right, sum_markowitzTarget_eq_one hSigma]
  have hinner_w : 2 * lbd * inner ℝ w (Matrix.toEuclideanLin Sigma B) = inner ℝ μ w - γ := by
    rw [← inner_smul_right, hstat, inner_sub_right, inner_smul_right, hw1,
      mul_one, real_inner_comm μ w]
  have hinner_B : 2 * lbd * inner ℝ B (Matrix.toEuclideanLin Sigma B) = inner ℝ μ B - γ := by
    rw [← inner_smul_right, hstat, inner_sub_right, inner_smul_right, hB1,
      mul_one, real_inner_comm μ B]
  have hquad : inner ℝ (w - B) (Matrix.toEuclideanLin Sigma (w - B)) =
      inner ℝ w (Matrix.toEuclideanLin Sigma w) - 2 * inner ℝ w (Matrix.toEuclideanLin Sigma B) +
        inner ℝ B (Matrix.toEuclideanLin Sigma B) := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
      ← inner_toEuclideanLin_symm hsymm B w, real_inner_comm (Matrix.toEuclideanLin Sigma B) w]
    ring
  rw [markowitzObj_def, markowitzObj_def, hquad]
  linarith

/-- Global optimality of `markowitzTarget` on the unit-budget hyperplane:
$f(w) \le f(B)$ whenever $\sum_i w_i = 1$. -/
theorem markowitzObj_le_markowitzTarget {n : ℕ} [NeZero n] {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) (μ : EuclideanSpace ℝ (Fin n)) {lbd : ℝ} (hlbd : 0 < lbd)
    {w : EuclideanSpace ℝ (Fin n)} (hw : ∑ i : Fin n, w i = 1) :
    markowitzObj μ lbd Sigma w ≤ markowitzObj μ lbd Sigma (markowitzTarget Sigma μ lbd) := by
  have hsub := markowitzObj_sub_eq hSigma μ hlbd hw
  have hnn : 0 ≤ inner ℝ (w - markowitzTarget Sigma μ lbd)
      (Matrix.toEuclideanLin Sigma (w - markowitzTarget Sigma μ lbd)) := by
    by_cases h0 : w - markowitzTarget Sigma μ lbd = 0
    · simp [h0]
    · exact (((TauCeti.Manifold.matrix_posDef_iff_isSymm_and_inner_pos Sigma).1 hSigma).2 _ h0).le
  have hmul : 0 ≤ lbd * inner ℝ (w - markowitzTarget Sigma μ lbd)
      (Matrix.toEuclideanLin Sigma (w - markowitzTarget Sigma μ lbd)) :=
    mul_nonneg hlbd.le hnn
  linarith

/-- Strict uniqueness of `markowitzTarget` as the global maximizer on the budget hyperplane:
for $\sum_i w_i = 1$, $f(w) = f(B)$ if and only if $w = B$. -/
theorem markowitzObj_eq_markowitzTarget_iff {n : ℕ} [NeZero n] {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) (μ : EuclideanSpace ℝ (Fin n)) {lbd : ℝ} (hlbd : 0 < lbd)
    {w : EuclideanSpace ℝ (Fin n)} (hw : ∑ i : Fin n, w i = 1) :
    markowitzObj μ lbd Sigma w = markowitzObj μ lbd Sigma (markowitzTarget Sigma μ lbd) ↔
      w = markowitzTarget Sigma μ lbd := by
  constructor
  · intro heq
    have hsub := markowitzObj_sub_eq hSigma μ hlbd hw
    rw [heq, sub_self] at hsub
    have hzero : inner ℝ (w - markowitzTarget Sigma μ lbd)
        (Matrix.toEuclideanLin Sigma (w - markowitzTarget Sigma μ lbd)) = 0 :=
      (mul_eq_zero.mp hsub.symm).resolve_left hlbd.ne'
    by_contra hne
    have hpos := ((TauCeti.Manifold.matrix_posDef_iff_isSymm_and_inner_pos Sigma).1 hSigma).2
      (w - markowitzTarget Sigma μ lbd) (sub_ne_zero.mpr hne)
    linarith
  · rintro rfl; rfl

/-- High risk-aversion limit (footnote 1 of §3.2): as $\lambda \to \infty$, the Markowitz target
converges to the global minimum-variance portfolio $\Sigma^{-1}\mathbf{1}/\mathsf{a}$. -/
theorem tendsto_markowitzTarget_atTop {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) :
    Filter.Tendsto (fun l : ℝ ↦ markowitzTarget Sigma μ l) Filter.atTop
      (nhds (markowitzGMV Sigma)) := by
  let tilt : EuclideanSpace ℝ (Fin n) :=
    Matrix.toEuclideanLin Sigma⁻¹ μ -
      (mertonB Sigma μ / mertonA Sigma) • Matrix.toEuclideanLin Sigma⁻¹ (onesVec n)
  have hinv : Filter.Tendsto (fun l : ℝ ↦ (2 * l)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop zero_lt_two)
  have hsmul : Filter.Tendsto (fun l : ℝ ↦ (2 * l)⁻¹ • tilt) Filter.atTop
      (nhds ((0 : ℝ) • tilt)) := hinv.smul_const tilt
  rw [zero_smul] at hsmul
  simpa [markowitzTarget_def, tilt, add_zero] using tendsto_const_nhds.add hsmul

end Markowitz

/-! ### Direct Rebalancing Path and Budget Hyperplane Projection -/

section DirectPathAndProjection

/-- The direct (straight-line) rebalancing trajectory $p_0(t) = (1 - t) A + t B$. -/
def directPath {n : ℕ} (A B : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  (1 - t) • A + t • B

/-- Definitional unfolding of `directPath`. -/
theorem directPath_def {n : ℕ} (A B : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    directPath A B t = (1 - t) • A + t • B := rfl

/-- At $t = 0$, `directPath A B 0 = A`. -/
@[simp, grind =]
theorem directPath_zero {n : ℕ} (A B : EuclideanSpace ℝ (Fin n)) :
    directPath A B 0 = A := by
  simp [directPath_def]

/-- At $t = 1$, `directPath A B 1 = B`. -/
@[simp, grind =]
theorem directPath_one {n : ℕ} (A B : EuclideanSpace ℝ (Fin n)) :
    directPath A B 1 = B := by
  simp [directPath_def]

/-- The direct path preserves the unit-budget hyperplane $\sum_i w_i = 1$. -/
theorem sum_directPath_eq_one {n : ℕ} {A B : EuclideanSpace ℝ (Fin n)}
    (hA : ∑ i : Fin n, A i = 1) (hB : ∑ i : Fin n, B i = 1) (t : ℝ) :
    ∑ i : Fin n, directPath A B t i = 1 := by
  rw [← inner_onesVec_left, directPath_def, inner_add_right, inner_smul_right,
    inner_smul_right, inner_onesVec_left, inner_onesVec_left, hA, hB]
  ring

/-- Derivative of `directPath A B`: $\dot{p}_0(t) = B - A$. -/
theorem hasDerivAt_directPath {n : ℕ} (A B : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (directPath A B) (B - A) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • A) ((0 - 1 : ℝ) • A) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).smul_const A
  have h2 : HasDerivAt (fun s : ℝ ↦ s • B) ((1 : ℝ) • B) t :=
    (hasDerivAt_id t).smul_const B
  have hsum : HasDerivAt (fun s : ℝ ↦ (1 - s) • A + s • B)
      ((0 - 1 : ℝ) • A + (1 : ℝ) • B) t := h1.add h2
  have hder : (0 - 1 : ℝ) • A + (1 : ℝ) • B = B - A := by
    rw [zero_sub, neg_one_smul, one_smul, add_comm, sub_eq_add_neg]
  exact hder ▸ hsum

/-- Smoothness (`C^m`) of `directPath A B`. -/
theorem contDiff_directPath {n : ℕ} {m : ℕ∞ω} (A B : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ m (directPath A B) :=
  ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)

/-- Orthogonal projection $P = I - \tfrac{1}{n} \mathbf{1}\mathbf{1}^\top$ onto the
budget-neutral tangent hyperplane $\{v \in \mathbb{R}^n : \mathbf{1}^\top v = 0\}$. -/
def budgetProj (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  1 - (n : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ))

/-- Definitional unfolding of `budgetProj`. -/
theorem budgetProj_def (n : ℕ) :
    budgetProj n = 1 - (n : ℝ)⁻¹ • Matrix.of (fun _ _ ↦ (1 : ℝ)) := rfl

/-- Coordinate formula for `budgetProj n *ᵥ v`. -/
theorem budgetProj_apply_mulVec (n : ℕ) (v : Fin n → ℝ) (i : Fin n) :
    (budgetProj n *ᵥ v) i = v i - (n : ℝ)⁻¹ * ∑ j : Fin n, v j := by
  rw [budgetProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp [Matrix.mulVec, dotProduct]

/-- Coordinate formula for `Matrix.toEuclideanLin (budgetProj n) v`. -/
theorem toEuclideanLin_budgetProj_apply (n : ℕ) (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Matrix.toEuclideanLin (budgetProj n) v i = v i - (n : ℝ)⁻¹ * ∑ j : Fin n, v j :=
  budgetProj_apply_mulVec n v.ofLp i

/-- `budgetProj n` is symmetric. -/
theorem budgetProj_isSymm (n : ℕ) : (budgetProj n).IsSymm := by
  ext i j
  simp [budgetProj_def, Matrix.one_apply, eq_comm]

/-- `budgetProj n` is idempotent: $P^2 = P$. -/
theorem budgetProj_mul_self (n : ℕ) [NeZero n] :
    budgetProj n * budgetProj n = budgetProj n := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of (fun _ _ ↦ (1 : ℝ))
  have hJJ : J * J = (n : ℝ) • J := by
    ext i j
    simp [J, Matrix.mul_apply]
  have hsq : ((n : ℝ)⁻¹ • J) * ((n : ℝ)⁻¹ • J) = (n : ℝ)⁻¹ • J := by
    rw [Matrix.smul_mul, Matrix.mul_smul, hJJ, smul_smul, smul_smul]
    congr 1
    field_simp [hn]
  rw [budgetProj_def]
  change (1 - (n : ℝ)⁻¹ • J) * (1 - (n : ℝ)⁻¹ • J) = 1 - (n : ℝ)⁻¹ • J
  simp only [sub_mul, mul_sub, one_mul, mul_one, hsq]
  abel

/-- Every vector in the image of `budgetProj n` is budget-neutral: $\mathbf{1}^\top P v = 0$. -/
theorem sum_toEuclideanLin_budgetProj_eq_zero {n : ℕ} [NeZero n]
    (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin n, Matrix.toEuclideanLin (budgetProj n) v i = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  simp_rw [toEuclideanLin_budgetProj_apply, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hn]
  ring

/-- Fixed-point characterization of the budget-neutral tangent subspace:
$P v = v$ if and only if $\sum_i v_i = 0$. -/
theorem toEuclideanLin_budgetProj_eq_self_iff {n : ℕ} [NeZero n]
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (budgetProj n) v = v ↔ ∑ i : Fin n, v i = 0 := by
  have hn : (n : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne n))
  constructor
  · intro h
    have h0 := congrArg (fun u ↦ u (0 : Fin n)) h
    rw [toEuclideanLin_budgetProj_apply] at h0
    have hmul : (n : ℝ)⁻¹ * ∑ j : Fin n, v j = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hn
  · intro h
    ext i
    rw [toEuclideanLin_budgetProj_apply, h, mul_zero, sub_zero]

/-- `budgetProj n` annihilates the all-ones vector: $P \mathbf{1} = 0$. -/
theorem toEuclideanLin_budgetProj_onesVec (n : ℕ) [NeZero n] :
    Matrix.toEuclideanLin (budgetProj n) (onesVec n) = 0 := by
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  ext i
  simp [toEuclideanLin_budgetProj_apply, hn]

/-- `Matrix.toEuclideanLin (budgetProj n)` is non-expansive: $\|P v\| \le \|v\|$. -/
theorem norm_toEuclideanLin_budgetProj_le {n : ℕ} [NeZero n] (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin (budgetProj n) v‖ ≤ ‖v‖ := by
  set P := Matrix.toEuclideanLin (budgetProj n)
  have hPP : P (P v) = P v := by
    ext i
    change (budgetProj n *ᵥ (budgetProj n *ᵥ v.ofLp)) i = (budgetProj n *ᵥ v.ofLp) i
    rw [Matrix.mulVec_mulVec, budgetProj_mul_self n]
  have hsq : ‖P v‖ ^ 2 = inner ℝ v (P v) := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_symm (budgetProj_isSymm n), hPP]
  have hle : ‖P v‖ ^ 2 ≤ ‖v‖ * ‖P v‖ := hsq ▸ real_inner_le_norm v (P v)
  by_cases h0 : P v = 0
  · simp [h0]
  · have hp : 0 < ‖P v‖ := norm_pos_iff.mpr h0
    nlinarith

end DirectPathAndProjection

/-! ### Myopic Projected Gradient-Ascent Flow -/

section GradientFlow

/-- The linear generator $L = -2\lambda P \Sigma$ of the projected gradient-ascent flow
$\dot{w} = P(\mu - 2\lambda \Sigma w)$ centered at the Markowitz target $B$. -/
def flowGen (n : ℕ) (Sigma : Matrix (Fin n) (Fin n) ℝ) (lbd : ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (-2 * lbd) • ((Matrix.toEuclideanLin (budgetProj n)).comp (Matrix.toEuclideanLin Sigma))
  ⟨L, L.continuous_of_finiteDimensional⟩

/-- Definitional unfolding of `flowGen`. -/
theorem flowGen_def (n : ℕ) (Sigma : Matrix (Fin n) (Fin n) ℝ) (lbd : ℝ) :
    flowGen n Sigma lbd =
      let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
        (-2 * lbd) • ((Matrix.toEuclideanLin (budgetProj n)).comp (Matrix.toEuclideanLin Sigma))
      ⟨L, L.continuous_of_finiteDimensional⟩ := rfl

/-- Evaluation of `flowGen n Sigma lbd` on a vector `v`. -/
@[simp, grind =]
theorem flowGen_apply (n : ℕ) (Sigma : Matrix (Fin n) (Fin n) ℝ) (lbd : ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    flowGen n Sigma lbd v =
      (-2 * lbd) • Matrix.toEuclideanLin (budgetProj n) (Matrix.toEuclideanLin Sigma v) := rfl

/-- The myopic projected gradient-ascent flow $p_1(t) = B + \exp(t L)(A - B)$ starting at $A$. -/
def gradFlowPath {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ) (μ : EuclideanSpace ℝ (Fin n))
    (lbd : ℝ) (A : EuclideanSpace ℝ (Fin n)) (t : ℝ) : EuclideanSpace ℝ (Fin n) :=
  markowitzTarget Sigma μ lbd +
    NormedSpace.exp (t • flowGen n Sigma lbd) (A - markowitzTarget Sigma μ lbd)

/-- Definitional unfolding of `gradFlowPath`. -/
theorem gradFlowPath_def {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (lbd : ℝ) (A : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    gradFlowPath Sigma μ lbd A t =
      markowitzTarget Sigma μ lbd +
        NormedSpace.exp (t • flowGen n Sigma lbd) (A - markowitzTarget Sigma μ lbd) := rfl

/-- Initial condition: `gradFlowPath Sigma μ lbd A 0 = A`. -/
@[simp, grind =]
theorem gradFlowPath_zero {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (lbd : ℝ) (A : EuclideanSpace ℝ (Fin n)) :
    gradFlowPath Sigma μ lbd A 0 = A := by
  have h0 : (0 : ℝ) • flowGen n Sigma lbd = 0 := by ext v; simp
  rw [gradFlowPath_def, h0, NormedSpace.exp_zero, one_apply_eq_self, add_sub_cancel]

private lemma toEuclideanLin_budgetProj_grad_eq_flowGen {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef) (μ : EuclideanSpace ℝ (Fin n))
    {lbd : ℝ} (hlbd : 0 < lbd) (w : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (budgetProj n) (μ - (2 * lbd) • Matrix.toEuclideanLin Sigma w) =
      flowGen n Sigma lbd (w - markowitzTarget Sigma μ lbd) := by
  set B := markowitzTarget Sigma μ lbd
  set γ := (mertonB Sigma μ - 2 * lbd) / mertonA Sigma
  have hstat : μ - (2 * lbd) • Matrix.toEuclideanLin Sigma B = γ • onesVec n :=
    sub_eq_zero.mp (markowitzTarget_stationary hSigma μ hlbd)
  have hP0 :
      Matrix.toEuclideanLin (budgetProj n)
        (μ - (2 * lbd) • Matrix.toEuclideanLin Sigma B) = 0 := by
    rw [hstat, map_smul, toEuclideanLin_budgetProj_onesVec, smul_zero]
  have hdecomp : μ - (2 * lbd) • Matrix.toEuclideanLin Sigma w =
      (μ - (2 * lbd) • Matrix.toEuclideanLin Sigma B) +
        (-(2 * lbd)) • Matrix.toEuclideanLin Sigma (w - B) := by
    ext i
    simp only [map_sub, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hdecomp, map_add, hP0, zero_add, map_smul, flowGen_apply]
  congr 1
  ring

/-- Budget conservation along the projected gradient flow: if $\sum_i A_i = 1$, then
$\sum_i (p_1(t))_i = 1$ for all $t \in \mathbb{R}$. -/
theorem sum_gradFlowPath_eq_one {n : ℕ} [NeZero n] {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) (μ : EuclideanSpace ℝ (Fin n)) (lbd : ℝ)
    {A : EuclideanSpace ℝ (Fin n)} (hA : ∑ i : Fin n, A i = 1) (t : ℝ) :
    ∑ i : Fin n, gradFlowPath Sigma μ lbd A t i = 1 := by
  set B := markowitzTarget Sigma μ lbd
  set L := flowGen n Sigma lbd
  let φ : ℝ → ℝ := fun s ↦ ∑ i : Fin n, NormedSpace.exp (s • L) (A - B) i
  have hderiv : ∀ s : ℝ, HasDerivAt φ
      (∑ i : Fin n, (L (NormedSpace.exp (s • L) (A - B))) i) s := by
    intro s
    have hL : HasDerivAt (fun u ↦ NormedSpace.exp (u • L) (A - B))
        (L (NormedSpace.exp (s • L) (A - B))) s := by
      convert (hasDerivAt_exp_smul_const' L s).clm_apply (hasDerivAt_const s (A - B)) using 1
      simp [mul_apply_eq_comp]
    have hsum : HasDerivAt (fun u ↦ inner ℝ (onesVec n) (NormedSpace.exp (u • L) (A - B)))
        (inner ℝ (onesVec n) (L (NormedSpace.exp (s • L) (A - B)))) s := by
      convert (hasDerivAt_const s (onesVec n)).inner ℝ hL using 1
      simp
    simpa [φ, inner_onesVec_left] using hsum
  have hderiv_zero : ∀ s : ℝ, deriv φ s = 0 := by
    intro s
    rw [(hderiv s).deriv]
    simp only [L, flowGen_apply, PiLp.smul_apply, smul_eq_mul, ← Finset.mul_sum,
      sum_toEuclideanLin_budgetProj_eq_zero, mul_zero]
  have hconst := is_const_of_deriv_eq_zero (fun s ↦ (hderiv s).differentiableAt) hderiv_zero t 0
  have hφ0 : φ 0 = 0 := by
    have h0 : (0 : ℝ) • L = 0 := by ext v; simp
    dsimp [φ]
    rw [h0, NormedSpace.exp_zero, one_apply_eq_self]
    simp only [PiLp.sub_apply, Finset.sum_sub_distrib, hA]
    rw [sum_markowitzTarget_eq_one hSigma, sub_self]
  have hφt : φ t = 0 := hconst.trans hφ0
  rw [gradFlowPath_def]
  simp only [PiLp.add_apply, Finset.sum_add_distrib]
  rw [sum_markowitzTarget_eq_one hSigma]
  change 1 + φ t = 1
  rw [hφt, add_zero]

/-- Derivative of the error `t ↦ gradFlowPath Sigma μ lbd A t - markowitzTarget Sigma μ lbd`
along `p₁`. -/
theorem hasDerivAt_gradFlowPath_sub {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (lbd : ℝ) (A : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (fun s ↦ gradFlowPath Sigma μ lbd A s - markowitzTarget Sigma μ lbd)
      (flowGen n Sigma lbd (gradFlowPath Sigma μ lbd A t - markowitzTarget Sigma μ lbd)) t := by
  have h := (hasDerivAt_exp_smul_const' (flowGen n Sigma lbd) t).clm_apply
    (hasDerivAt_const t (A - markowitzTarget Sigma μ lbd))
  simpa [gradFlowPath_def, mul_apply_eq_comp] using h

/-- Smoothness (`C^m`) of `gradFlowPath Sigma μ lbd A`. -/
theorem contDiff_gradFlowPath {n : ℕ} {m : ℕ∞ω} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (lbd : ℝ) (A : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ m (gradFlowPath Sigma μ lbd A) := by
  let 𝔸 := EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)
  have hexp : ContDiff ℝ m (NormedSpace.exp : 𝔸 → 𝔸) :=
    contDiff_iff_contDiffAt.mpr fun T ↦ (NormedSpace.exp_analytic T).contDiffAt
  have hlin : ContDiff ℝ m (fun t : ℝ ↦ t • flowGen n Sigma lbd) :=
    contDiff_id.smul contDiff_const
  exact contDiff_const.add ((hexp.comp hlin).clm_apply contDiff_const)

/-- Differentiability of `gradFlowPath Sigma μ lbd A`. -/
theorem differentiable_gradFlowPath {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (lbd : ℝ) (A : EuclideanSpace ℝ (Fin n)) :
    Differentiable ℝ (gradFlowPath Sigma μ lbd A) := fun t ↦ by
  have h := (hasDerivAt_gradFlowPath_sub Sigma μ lbd A t).const_add (markowitzTarget Sigma μ lbd)
  have h' : HasDerivAt (gradFlowPath Sigma μ lbd A)
      (flowGen n Sigma lbd (gradFlowPath Sigma μ lbd A t - markowitzTarget Sigma μ lbd)) t := by
    simpa [add_sub_cancel] using h
  exact h'.differentiableAt

/-- Continuity of `gradFlowPath Sigma μ lbd A`. -/
theorem continuous_gradFlowPath {n : ℕ} (Sigma : Matrix (Fin n) (Fin n) ℝ)
    (μ : EuclideanSpace ℝ (Fin n)) (lbd : ℝ) (A : EuclideanSpace ℝ (Fin n)) :
    Continuous (gradFlowPath Sigma μ lbd A) :=
  (differentiable_gradFlowPath Sigma μ lbd A).continuous

/-- The path `gradFlowPath Sigma μ lbd A` solves the projected gradient-ascent ODE
$\dot{w} = P(\mu - 2\lambda \Sigma w)$ at every $t \in \mathbb{R}$. -/
theorem hasDerivAt_gradFlowPath {n : ℕ} [NeZero n] {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) (μ : EuclideanSpace ℝ (Fin n)) {lbd : ℝ} (hlbd : 0 < lbd)
    (A : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    HasDerivAt (gradFlowPath Sigma μ lbd A)
      (Matrix.toEuclideanLin (budgetProj n)
        (μ - (2 * lbd) • Matrix.toEuclideanLin Sigma (gradFlowPath Sigma μ lbd A t))) t := by
  have h := (hasDerivAt_gradFlowPath_sub Sigma μ lbd A t).const_add (markowitzTarget Sigma μ lbd)
  rw [toEuclideanLin_budgetProj_grad_eq_flowGen hSigma μ hlbd]
  simpa [add_sub_cancel] using h

/-- ODE uniqueness for the projected gradient-ascent flow: any trajectory solving
$\dot{w} = P(\mu - 2\lambda\Sigma w)$ with $w(0) = A$ coincides with
`gradFlowPath Sigma μ lbd A`. -/
theorem eq_gradFlowPath_of_hasDerivAt {n : ℕ} [NeZero n] {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) (μ : EuclideanSpace ℝ (Fin n)) {lbd : ℝ} (hlbd : 0 < lbd)
    (A : EuclideanSpace ℝ (Fin n)) {w : ℝ → EuclideanSpace ℝ (Fin n)} (hw0 : w 0 = A)
    (hw : ∀ t : ℝ, HasDerivAt w
      (Matrix.toEuclideanLin (budgetProj n)
        (μ - (2 * lbd) • Matrix.toEuclideanLin Sigma (w t))) t) (t : ℝ) :
    w t = gradFlowPath Sigma μ lbd A t := by
  set B := markowitzTarget Sigma μ lbd
  set L := flowGen n Sigma lbd
  let z : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ NormedSpace.exp ((-s) • L) (w s - B)
  have hderiv : ∀ s : ℝ, HasDerivAt z 0 s := by
    intro s
    have hexp : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp ((-u) • L))
        (-(NormedSpace.exp ((-s) • L) * L)) s := by
      have hneg := (hasDerivAt_exp_smul_const L (-s)).scomp s (hasDerivAt_neg s)
      have hder : (-1 : ℝ) • (NormedSpace.exp ((-s) • L) * L) =
          -(NormedSpace.exp ((-s) • L) * L) := by
        ext x; simp
      exact hder ▸ hneg
    have hwsub : HasDerivAt (fun u ↦ w u - B) (L (w s - B)) s := by
      rw [← toEuclideanLin_budgetProj_grad_eq_flowGen hSigma μ hlbd (w s)]
      exact (hw s).sub_const B
    have hclm := hexp.clm_apply hwsub
    have hder : (-(NormedSpace.exp ((-s) • L) * L)) (w s - B) +
        NormedSpace.exp ((-s) • L) (L (w s - B)) = 0 := by
      simp [mul_apply_eq_comp]
    exact hder ▸ hclm
  have hzconst := is_const_of_deriv_eq_zero
    (fun s ↦ (hderiv s).differentiableAt) (fun s ↦ (hderiv s).deriv) t 0
  have hz0 : z 0 = A - B := by
    have h0 : (-0 : ℝ) • L = 0 := by ext v; simp
    dsimp [z]
    rw [h0, NormedSpace.exp_zero, one_apply_eq_self, hw0]
  have hzt : NormedSpace.exp ((-t) • L) (w t - B) = A - B := hzconst.trans hz0
  have hneg_smul : (-t) • L = -(t • L) := by ext v; simp
  have hinv : NormedSpace.exp (t • L) * NormedSpace.exp ((-t) • L) = 1 := by
    have hcomm : Commute (t • L) ((-t) • L) := by
      rw [hneg_smul]
      exact (Commute.refl (t • L)).neg_right
    let 𝔸 := EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)
    rw [← NormedSpace.exp_add_of_commute_of_mem_ball (𝕂 := ℝ) hcomm
        ((NormedSpace.expSeries_radius_eq_top ℝ 𝔸).symm ▸ edist_lt_top _ _)
        ((NormedSpace.expSeries_radius_eq_top ℝ 𝔸).symm ▸ edist_lt_top _ _),
      hneg_smul, add_neg_cancel, NormedSpace.exp_zero]
  have happ : w t - B = NormedSpace.exp (t • L) (A - B) := by
    calc w t - B
        = (1 : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (w t - B) := rfl
      _ = (NormedSpace.exp (t • L) * NormedSpace.exp ((-t) • L)) (w t - B) := by rw [hinv]
      _ = NormedSpace.exp (t • L) (NormedSpace.exp ((-t) • L) (w t - B)) := rfl
      _ = NormedSpace.exp (t • L) (A - B) := by rw [hzt]
  rw [gradFlowPath_def, ← happ, add_sub_cancel]

/-- Spectral coercivity on `EuclideanSpace ℝ (Fin n)`: every positive-definite matrix `Sigma`
(for `n ≠ 0`) admits `c > 0` with $c \|v\|^2 \le v^\top \Sigma v$ for all $v$. -/
theorem exists_pos_mul_norm_sq_le_inner_toEuclideanLin {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef) :
    ∃ c : ℝ, 0 < c ∧
      ∀ v : EuclideanSpace ℝ (Fin n),
        c * ‖v‖ ^ 2 ≤ inner ℝ v (Matrix.toEuclideanLin Sigma v) := by
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun v ↦ inner ℝ v (Matrix.toEuclideanLin Sigma v)
  have hq_cont : Continuous q :=
    continuous_id.inner (Matrix.toEuclideanLin Sigma).continuous_of_finiteDimensional
  let u0 : EuclideanSpace ℝ (Fin n) := (‖onesVec n‖)⁻¹ • onesVec n
  have hones_norm : ‖onesVec n‖ ≠ 0 := norm_ne_zero_iff.mpr (onesVec_ne_zero n)
  have hu0_mem : u0 ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
    simp [u0, norm_smul, inv_mul_cancel₀ hones_norm]
  obtain ⟨v0, hv0_mem, hv0_min⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).exists_isMinOn ⟨u0, hu0_mem⟩
      hq_cont.continuousOn
  have hv0_norm : ‖v0‖ = 1 := by simpa using hv0_mem
  have hv0_ne : v0 ≠ 0 := fun h ↦ by simp [h] at hv0_norm
  have hc_pos : 0 < q v0 :=
    ((TauCeti.Manifold.matrix_posDef_iff_isSymm_and_inner_pos Sigma).1 hSigma).2 v0 hv0_ne
  refine ⟨q v0, hc_pos, fun v ↦ ?_⟩
  by_cases hv : v = 0
  · simp [hv, q]
  · have hvn_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let u : EuclideanSpace ℝ (Fin n) := (‖v‖)⁻¹ • v
    have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hvn_ne]
    have hmin : q v0 ≤ q u := hv0_min hu_mem
    have hqu : q u = (‖v‖ ^ 2)⁻¹ * q v := by
      simp only [q, u, map_smul, inner_smul_left, inner_smul_right, conj_trivial]
      ring
    rw [hqu] at hmin
    have hsq_pos : 0 < ‖v‖ ^ 2 := by positivity
    exact (le_inv_mul_iff₀ hsq_pos).mp hmin |>.trans_eq' (mul_comm _ _)

/-- Explicit exponential decay estimate for `gradFlowPath` given a coercivity constant `c > 0`
for `Sigma`. -/
theorem norm_gradFlowPath_sub_le_of_coercive {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    (μ : EuclideanSpace ℝ (Fin n)) {lbd : ℝ} (hlbd : 0 < lbd)
    {A : EuclideanSpace ℝ (Fin n)} (hA : ∑ i : Fin n, A i = 1) {c : ℝ}
    (hcoer : ∀ v : EuclideanSpace ℝ (Fin n),
      c * ‖v‖ ^ 2 ≤ inner ℝ v (Matrix.toEuclideanLin Sigma v))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖gradFlowPath Sigma μ lbd A t - markowitzTarget Sigma μ lbd‖ ≤
      Real.exp (-2 * lbd * c * t) * ‖A - markowitzTarget Sigma μ lbd‖ := by
  set B := markowitzTarget Sigma μ lbd
  let e : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ gradFlowPath Sigma μ lbd A s - B
  let φ : ℝ → ℝ := fun s ↦ Real.exp (4 * lbd * c * s) * ‖e s‖ ^ 2
  have hsum_e : ∀ s : ℝ, ∑ i : Fin n, e s i = 0 := fun s ↦ by
    simp only [e, PiLp.sub_apply, Finset.sum_sub_distrib,
      sum_gradFlowPath_eq_one hSigma μ lbd hA s]
    rw [sum_markowitzTarget_eq_one hSigma, sub_self]
  have hPe : ∀ s : ℝ, Matrix.toEuclideanLin (budgetProj n) (e s) = e s :=
    fun s ↦ (toEuclideanLin_budgetProj_eq_self_iff (e s)).mpr (hsum_e s)
  have hderiv_e : ∀ s : ℝ, HasDerivAt e (flowGen n Sigma lbd (e s)) s :=
    fun s ↦ hasDerivAt_gradFlowPath_sub Sigma μ lbd A s
  have hderiv_sq : ∀ s : ℝ,
      HasDerivAt (fun u ↦ ‖e u‖ ^ 2) (2 * inner ℝ (e s) (flowGen n Sigma lbd (e s))) s := by
    intro s
    have hinner := (hderiv_e s).inner ℝ (hderiv_e s)
    convert hinner using 1
    · funext u; exact (real_inner_self_eq_norm_sq (e u)).symm
    · rw [real_inner_comm (flowGen n Sigma lbd (e s)) (e s)]; ring
  have hderiv_φ : ∀ s : ℝ, HasDerivAt φ
      (4 * lbd * c * Real.exp (4 * lbd * c * s) * ‖e s‖ ^ 2 +
        Real.exp (4 * lbd * c * s) * (2 * inner ℝ (e s) (flowGen n Sigma lbd (e s)))) s := by
    intro s
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (4 * lbd * c * u))
        (Real.exp (4 * lbd * c * s) * (4 * lbd * c)) s :=
      (Real.hasDerivAt_exp (4 * lbd * c * s)).comp s
        (by simpa using (hasDerivAt_id s).const_mul (4 * lbd * c))
    convert hexp.mul (hderiv_sq s) using 1
    ring
  have hnonpos : ∀ s : ℝ, 4 * lbd * c * Real.exp (4 * lbd * c * s) * ‖e s‖ ^ 2 +
      Real.exp (4 * lbd * c * s) * (2 * inner ℝ (e s) (flowGen n Sigma lbd (e s))) ≤ 0 := by
    intro s
    have hinner_eq : inner ℝ (e s) (flowGen n Sigma lbd (e s)) =
        (-2 * lbd) * inner ℝ (e s) (Matrix.toEuclideanLin Sigma (e s)) := by
      rw [flowGen_apply, inner_smul_right, ← inner_toEuclideanLin_symm (budgetProj_isSymm n),
        hPe s]
    have hinner_le :
        inner ℝ (e s) (flowGen n Sigma lbd (e s)) ≤ -2 * lbd * (c * ‖e s‖ ^ 2) := by
      rw [hinner_eq]
      have hneg : -2 * lbd ≤ 0 := by linarith
      exact mul_le_mul_of_nonpos_left (hcoer (e s)) hneg
    have hexp_pos : 0 < Real.exp (4 * lbd * c * s) := Real.exp_pos _
    nlinarith
  have hanti : Antitone φ :=
    antitone_of_hasDerivAt_nonpos hderiv_φ hnonpos
  have hle : φ t ≤ φ 0 := hanti ht
  have hφ0 : φ 0 = ‖A - B‖ ^ 2 := by simp [φ, e, gradFlowPath_zero]
  rw [hφ0] at hle
  have hexp_pos : 0 < Real.exp (4 * lbd * c * t) := Real.exp_pos _
  have hsq_le : ‖e t‖ ^ 2 ≤ (Real.exp (-2 * lbd * c * t) * ‖A - B‖) ^ 2 := by
    have hmul : ‖e t‖ ^ 2 ≤ (Real.exp (4 * lbd * c * t))⁻¹ * ‖A - B‖ ^ 2 :=
      (le_inv_mul_iff₀ hexp_pos).mpr (by linarith [hle])
    have hexp_eq : (Real.exp (4 * lbd * c * t))⁻¹ = Real.exp (-2 * lbd * c * t) ^ 2 := by
      rw [← Real.exp_neg, sq, ← Real.exp_add]
      congr 1; ring
    rw [mul_pow, ← hexp_eq]
    exact hmul
  have hnn : 0 ≤ Real.exp (-2 * lbd * c * t) * ‖A - B‖ := by positivity
  nlinarith [norm_nonneg (e t)]

/-- Exponential convergence rate of `gradFlowPath`: there exists `c > 0` such that
$\|p_1(t) - B\| \le e^{-2\lambda c t}\|A - B\|$ for all $t \ge 0$. -/
theorem exists_pos_norm_gradFlowPath_sub_le {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    (μ : EuclideanSpace ℝ (Fin n)) {lbd : ℝ} (hlbd : 0 < lbd)
    {A : EuclideanSpace ℝ (Fin n)} (hA : ∑ i : Fin n, A i = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ ⦃t : ℝ⦄, 0 ≤ t →
      ‖gradFlowPath Sigma μ lbd A t - markowitzTarget Sigma μ lbd‖ ≤
        Real.exp (-2 * lbd * c * t) * ‖A - markowitzTarget Sigma μ lbd‖ := by
  obtain ⟨c, hc, hcoer⟩ := exists_pos_mul_norm_sq_le_inner_toEuclideanLin hSigma
  exact ⟨c, hc, fun _ ht ↦ norm_gradFlowPath_sub_le_of_coercive hSigma μ hlbd hA hcoer ht⟩

/-- Monotonicity of the Euclidean error along `p₁`: $\|p_1(t) - B\| \le \|A - B\|$ for all
$t \ge 0$. -/
theorem norm_gradFlowPath_sub_le_init {n : ℕ} [NeZero n] {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) (μ : EuclideanSpace ℝ (Fin n)) {lbd : ℝ} (hlbd : 0 < lbd)
    {A : EuclideanSpace ℝ (Fin n)} (hA : ∑ i : Fin n, A i = 1)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖gradFlowPath Sigma μ lbd A t - markowitzTarget Sigma μ lbd‖ ≤
      ‖A - markowitzTarget Sigma μ lbd‖ := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_norm_gradFlowPath_sub_le hSigma μ hlbd hA
  have hnonneg : 0 ≤ 2 * lbd * c * t := by positivity
  have hexp_le : Real.exp (-2 * lbd * c * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  exact (hbound ht).trans (mul_le_of_le_one_left (norm_nonneg _) hexp_le)

/-- Exponential decay of the velocity norm along `p₁`: there exists `c > 0` such that
$\|\dot{p}_1(t)\| \le \|L\| e^{-2\lambda c t}\|A - B\|$ for all $t \ge 0$. -/
theorem exists_pos_norm_deriv_gradFlowPath_le {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    (μ : EuclideanSpace ℝ (Fin n)) {lbd : ℝ} (hlbd : 0 < lbd)
    {A : EuclideanSpace ℝ (Fin n)} (hA : ∑ i : Fin n, A i = 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ ⦃t : ℝ⦄, 0 ≤ t →
      ‖deriv (gradFlowPath Sigma μ lbd A) t‖ ≤
        ‖flowGen n Sigma lbd‖ * Real.exp (-2 * lbd * c * t) *
          ‖A - markowitzTarget Sigma μ lbd‖ := by
  obtain ⟨c, hc, hcoer⟩ := exists_pos_mul_norm_sq_le_inner_toEuclideanLin hSigma
  refine ⟨c, hc, fun t ht ↦ ?_⟩
  have hd : deriv (gradFlowPath Sigma μ lbd A) t =
      flowGen n Sigma lbd (gradFlowPath Sigma μ lbd A t - markowitzTarget Sigma μ lbd) := by
    rw [(hasDerivAt_gradFlowPath hSigma μ hlbd A t).deriv,
      toEuclideanLin_budgetProj_grad_eq_flowGen hSigma μ hlbd]
  rw [hd]
  calc ‖flowGen n Sigma lbd (gradFlowPath Sigma μ lbd A t - markowitzTarget Sigma μ lbd)‖
      ≤ ‖flowGen n Sigma lbd‖ * ‖gradFlowPath Sigma μ lbd A t - markowitzTarget Sigma μ lbd‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖flowGen n Sigma lbd‖ *
          (Real.exp (-2 * lbd * c * t) * ‖A - markowitzTarget Sigma μ lbd‖) :=
        mul_le_mul_of_nonneg_left
          (norm_gradFlowPath_sub_le_of_coercive hSigma μ hlbd hA hcoer ht) (norm_nonneg _)
    _ = ‖flowGen n Sigma lbd‖ * Real.exp (-2 * lbd * c * t) *
          ‖A - markowitzTarget Sigma μ lbd‖ := by
        ring

/-- Integrability of the speed $\|\dot{p}_1(t)\|$ on $[0, \infty)$, guaranteeing finite arc
length on $[0, \infty)$. -/
theorem integrableOn_norm_deriv_gradFlowPath_Ici {n : ℕ} [NeZero n]
    {Sigma : Matrix (Fin n) (Fin n) ℝ} (hSigma : Sigma.PosDef)
    (μ : EuclideanSpace ℝ (Fin n)) {lbd : ℝ} (hlbd : 0 < lbd)
    {A : EuclideanSpace ℝ (Fin n)} (hA : ∑ i : Fin n, A i = 1) :
    IntegrableOn (fun t : ℝ ↦ ‖deriv (gradFlowPath Sigma μ lbd A) t‖) (Set.Ici 0) := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_norm_deriv_gradFlowPath_le hSigma μ hlbd hA
  set B := markowitzTarget Sigma μ lbd
  set L := flowGen n Sigma lbd
  have hexp : IntegrableOn (fun t : ℝ ↦ Real.exp ((-2 * lbd * c) * t)) (Set.Ici 0) :=
    (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
      (integrableOn_exp_mul_Ioi (a := -2 * lbd * c) (by nlinarith) 0)
  have hdom : IntegrableOn
      (fun t : ℝ ↦ (‖L‖ * ‖A - B‖) * Real.exp ((-2 * lbd * c) * t)) (Set.Ici 0) :=
    hexp.const_mul (‖L‖ * ‖A - B‖)
  have hcont : Continuous (fun t : ℝ ↦ ‖deriv (gradFlowPath Sigma μ lbd A) t‖) := by
    have hderiv_eq : ∀ t : ℝ, deriv (gradFlowPath Sigma μ lbd A) t =
        L (gradFlowPath Sigma μ lbd A t - B) := fun t ↦ by
      rw [(hasDerivAt_gradFlowPath hSigma μ hlbd A t).deriv,
        toEuclideanLin_budgetProj_grad_eq_flowGen hSigma μ hlbd]
    simp_rw [hderiv_eq]
    have hpath_cont : Continuous (gradFlowPath Sigma μ lbd A) :=
      continuous_iff_continuousAt.mpr fun t ↦
        (hasDerivAt_gradFlowPath hSigma μ hlbd A t).continuousAt
    exact (L.continuous.comp (hpath_cont.sub continuous_const)).norm
  refine hdom.mono' hcont.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  calc ‖deriv (gradFlowPath Sigma μ lbd A) t‖
      ≤ ‖L‖ * Real.exp (-2 * lbd * c * t) * ‖A - B‖ := hbound ht
    _ = (‖L‖ * ‖A - B‖) * Real.exp ((-2 * lbd * c) * t) := by ring

/-- Asymptotic arrival of `gradFlowPath`: for any starting point $A$ on the budget hyperplane
($\sum_i A_i = 1$), $p_1(t) \to B$ as $t \to \infty$. -/
theorem tendsto_gradFlowPath_atTop {n : ℕ} [NeZero n] {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) (μ : EuclideanSpace ℝ (Fin n)) {lbd : ℝ} (hlbd : 0 < lbd)
    {A : EuclideanSpace ℝ (Fin n)} (hA : ∑ i : Fin n, A i = 1) :
    Filter.Tendsto (gradFlowPath Sigma μ lbd A) Filter.atTop
      (nhds (markowitzTarget Sigma μ lbd)) := by
  obtain ⟨c, hc, hbound⟩ := exists_pos_norm_gradFlowPath_sub_le hSigma μ hlbd hA
  set B := markowitzTarget Sigma μ lbd
  have hexp : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-2 * lbd * c * t) * ‖A - B‖)
      Filter.atTop (nhds (0 * ‖A - B‖)) := by
    have hneg : -2 * lbd * c < 0 := by nlinarith
    have hmul : Filter.Tendsto (fun t : ℝ ↦ (-2 * lbd * c) * t) Filter.atTop Filter.atBot :=
      tendsto_id.const_mul_atTop_of_neg hneg
    have hexp0 : Filter.Tendsto (fun t : ℝ ↦ Real.exp (-2 * lbd * c * t))
        Filter.atTop (nhds 0) := by
      have hfun : (fun t : ℝ ↦ Real.exp (-2 * lbd * c * t)) =
          Real.exp ∘ (fun t : ℝ ↦ (-2 * lbd * c) * t) := by
        ext t; simp [mul_assoc]
      rw [hfun]
      exact Real.tendsto_exp_atBot.comp hmul
    exact hexp0.mul_const ‖A - B‖
  rw [zero_mul] at hexp
  have hnorm : Filter.Tendsto (fun t : ℝ ↦ ‖gradFlowPath Sigma μ lbd A t - B‖)
      Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_ge_atTop (0 : ℝ) |>.mono fun _ ht ↦ hbound ht)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hnorm

/-- Unique equilibrium on the budget hyperplane: for $\sum_i A_i = 1$, $p_1(t) = A$ for all
$t \in \mathbb{R}$ if and only if $A$ is the Markowitz target $B$. -/
theorem gradFlowPath_const_iff {n : ℕ} [NeZero n] {Sigma : Matrix (Fin n) (Fin n) ℝ}
    (hSigma : Sigma.PosDef) (μ : EuclideanSpace ℝ (Fin n)) {lbd : ℝ} (hlbd : 0 < lbd)
    {A : EuclideanSpace ℝ (Fin n)} (hA : ∑ i : Fin n, A i = 1) :
    (∀ t : ℝ, gradFlowPath Sigma μ lbd A t = A) ↔ A = markowitzTarget Sigma μ lbd := by
  constructor
  · intro hconst
    have hlim1 : Filter.Tendsto (gradFlowPath Sigma μ lbd A) Filter.atTop (nhds A) :=
      tendsto_const_nhds.congr fun t ↦ (hconst t).symm
    exact tendsto_nhds_unique hlim1 (tendsto_gradFlowPath_atTop hSigma μ hlbd hA)
  · intro hAB t
    rw [hAB, gradFlowPath_def, sub_self, map_zero, add_zero]

end GradientFlow

/-! ### Finite-Time Simplex Exit Counterexample for `p₁` -/

section Counterexample

private def ceSigma : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 20 else if j = 1 then -4 else 4)
    else if i = 1 then (if j = 0 then -4 else if j = 1 then 2 else 0)
    else (if j = 0 then 4 else if j = 1 then 0 else 2)

private lemma ceSigma_isSymm : ceSigma.IsSymm := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ceSigma]

private lemma inner_toEuclideanLin_ceSigma (v : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ v (Matrix.toEuclideanLin ceSigma v) =
      4 * v 0 ^ 2 + 2 * (2 * v 0 - v 1) ^ 2 + 2 * (2 * v 0 + v 2) ^ 2 := by
  rw [PiLp.inner_apply]
  have h0 : Matrix.toEuclideanLin ceSigma v 0 = 20 * v 0 - 4 * v 1 + 4 * v 2 := by
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ceSigma]
    ring
  have h1 : Matrix.toEuclideanLin ceSigma v 1 = -4 * v 0 + 2 * v 1 := by
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ceSigma]
  have h2 : Matrix.toEuclideanLin ceSigma v 2 = 4 * v 0 + 2 * v 2 := by
    simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ceSigma]
  rw [Fin.sum_univ_three]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [h0, h1, h2]
  ring

private lemma ceSigma_posDef : ceSigma.PosDef := by
  rw [TauCeti.Manifold.matrix_posDef_iff_isSymm_and_inner_pos]
  refine ⟨ceSigma_isSymm, fun v hv ↦ ?_⟩
  rw [inner_toEuclideanLin_ceSigma]
  by_cases h0 : v 0 = 0
  · have h12 : v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      by_contra h
      push Not at h
      apply hv
      ext i
      fin_cases i <;> simp [h0, h.1, h.2]
    rcases h12 with h1 | h2
    · have hpos : 0 < 2 * (2 * v 0 - v 1) ^ 2 := by
        rw [h0]
        simp only [mul_zero, zero_sub, neg_sq]
        positivity
      nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 0 + v 2)]
    · have hpos : 0 < 2 * (2 * v 0 + v 2) ^ 2 := by
        rw [h0]
        simp only [mul_zero, zero_add]
        positivity
      nlinarith [sq_nonneg (v 0), sq_nonneg (2 * v 0 - v 1)]
  · have hpos : 0 < 4 * v 0 ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * v 0 - v 1), sq_nonneg (2 * v 0 + v 2)]

private def ceA : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦
    if i = 0 then (1 / 1000 : ℝ) else if i = 1 then 1 / 1000 else 998 / 1000)

private def ceB : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦
    if i = 0 then (1 / 1000 : ℝ) else if i = 1 then 998 / 1000 else 1 / 1000)

private lemma ceB_eq_markowitzTarget :
    markowitzTarget ceSigma (Matrix.toEuclideanLin ceSigma ceB) (1 / 2) = ceB := by
  set μ := Matrix.toEuclideanLin ceSigma ceB
  set T := markowitzTarget ceSigma μ (1 / 2)
  have hlbd : (0 : ℝ) < 1 / 2 := by norm_num
  have hsumB : ∑ i : Fin 3, ceB i = 1 := by
    rw [Fin.sum_univ_three]
    simp [ceB]
    norm_num
  have hle1 : markowitzObj μ (1 / 2) ceSigma ceB ≤ markowitzObj μ (1 / 2) ceSigma T :=
    markowitzObj_le_markowitzTarget ceSigma_posDef μ hlbd hsumB
  have hdiff : markowitzObj μ (1 / 2) ceSigma ceB - markowitzObj μ (1 / 2) ceSigma T =
      (1 / 2 : ℝ) * inner ℝ (T - ceB) (Matrix.toEuclideanLin ceSigma (T - ceB)) := by
    have hq : inner ℝ (T - ceB) (Matrix.toEuclideanLin ceSigma (T - ceB)) =
        inner ℝ T (Matrix.toEuclideanLin ceSigma T) - 2 * inner ℝ T μ +
          inner ℝ ceB μ := by
      simp only [μ]
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
        ← inner_toEuclideanLin_symm ceSigma_isSymm ceB T,
        real_inner_comm (Matrix.toEuclideanLin ceSigma ceB) T]
      ring
    rw [markowitzObj_def, markowitzObj_def, hq]
    simp only [μ]
    rw [real_inner_comm (Matrix.toEuclideanLin ceSigma ceB) ceB,
      real_inner_comm (Matrix.toEuclideanLin ceSigma ceB) T]
    ring
  have hnn : 0 ≤ (1 / 2 : ℝ) * inner ℝ (T - ceB) (Matrix.toEuclideanLin ceSigma (T - ceB)) := by
    by_cases h0 : T - ceB = 0
    · simp [h0]
    · have hpos := ((TauCeti.Manifold.matrix_posDef_iff_isSymm_and_inner_pos ceSigma).1
        ceSigma_posDef).2 (T - ceB) h0
      linarith
  have heq : markowitzObj μ (1 / 2) ceSigma T = markowitzObj μ (1 / 2) ceSigma ceB := by linarith
  have hzero : inner ℝ (T - ceB) (Matrix.toEuclideanLin ceSigma (T - ceB)) = 0 := by linarith
  by_contra hne
  have hpos := ((TauCeti.Manifold.matrix_posDef_iff_isSymm_and_inner_pos ceSigma).1
    ceSigma_posDef).2 (T - ceB) (sub_ne_zero.mpr hne)
  linarith

private lemma opNorm_flowGen_ceSigma_le : ‖flowGen 3 ceSigma (1 / 2)‖ ≤ 25 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v ↦ ?_
  have hP : ‖flowGen 3 ceSigma (1 / 2) v‖ ≤ ‖Matrix.toEuclideanLin ceSigma v‖ := by
    rw [flowGen_apply, show (-2 * (1 / 2 : ℝ)) = -1 by norm_num, neg_one_smul, norm_neg]
    exact norm_toEuclideanLin_budgetProj_le _
  have hS : ‖Matrix.toEuclideanLin ceSigma v‖ ^ 2 ≤ (25 * ‖v‖) ^ 2 := by
    have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin 3),
        ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := fun x ↦ by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp only [RCLike.inner_apply, conj_trivial]; ring
    rw [mul_pow, hnorm_sq (Matrix.toEuclideanLin ceSigma v), hnorm_sq v]
    have h0 : Matrix.toEuclideanLin ceSigma v 0 = 20 * v 0 - 4 * v 1 + 4 * v 2 := by
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ceSigma]
      ring
    have h1 : Matrix.toEuclideanLin ceSigma v 1 = -4 * v 0 + 2 * v 1 := by
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ceSigma]
    have h2 : Matrix.toEuclideanLin ceSigma v 2 = 4 * v 0 + 2 * v 2 := by
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three, ceSigma]
    rw [h0, h1, h2]
    have hid : (20 * v 0 - 4 * v 1 + 4 * v 2) ^ 2 + (-4 * v 0 + 2 * v 1) ^ 2 +
          (4 * v 0 + 2 * v 2) ^ 2 +
          88 * (v 0 + v 1) ^ 2 + 88 * (v 0 - v 2) ^ 2 + 16 * (v 1 + v 2) ^ 2 +
          17 * v 0 ^ 2 + 501 * v 1 ^ 2 + 501 * v 2 ^ 2 =
        (25 : ℝ) ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by ring
    linarith [hid, sq_nonneg (v 0 + v 1), sq_nonneg (v 0 - v 2), sq_nonneg (v 1 + v 2),
      sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have hS' : ‖Matrix.toEuclideanLin ceSigma v‖ ≤ 25 * ‖v‖ := by
    have hnn : 0 ≤ 25 * ‖v‖ := by positivity
    nlinarith [norm_nonneg (Matrix.toEuclideanLin ceSigma v)]
  exact hP.trans hS'

/-- Finite-time open-simplex exit counterexample for `p₁`: even when both the starting
portfolio $A$ and the Markowitz target $B$ have strictly positive entries summing to $1$, the
myopic projected gradient-ascent flow $p_1(t)$ can exit the open simplex in finite time. -/
theorem exists_pos_gradFlowPath_not_mem_openSimplex :
    ∃ (Sigma : Matrix (Fin 3) (Fin 3) ℝ) (μ A : EuclideanSpace ℝ (Fin 3)) (lbd : ℝ),
      Sigma.PosDef ∧ 0 < lbd ∧ (∀ i, 0 < A i) ∧ (∑ i, A i = 1) ∧
        (∀ i, 0 < markowitzTarget Sigma μ lbd i) ∧
        ∃ t > 0, (gradFlowPath Sigma μ lbd A t) 0 < 0 := by
  let μ := Matrix.toEuclideanLin ceSigma ceB
  refine ⟨ceSigma, μ, ceA, 1 / 2, ceSigma_posDef, by norm_num, ?_, ?_, ?_,
    1 / 1000, by norm_num, ?_⟩
  · intro i; fin_cases i <;> simp [ceA]
  · rw [Fin.sum_univ_three]; simp [ceA]; norm_num
  · intro i; rw [ceB_eq_markowitzTarget]; fin_cases i <;> simp [ceB]
  · have hsumA : ∑ i : Fin 3, ceA i = 1 := by rw [Fin.sum_univ_three]; simp [ceA]; norm_num
    have hlbd : (0 : ℝ) < 1 / 2 := by norm_num
    set L := flowGen 3 ceSigma (1 / 2)
    let w := gradFlowPath ceSigma μ (1 / 2) ceA
    have hw0 : w 0 = ceA := gradFlowPath_zero ceSigma μ (1 / 2) ceA
    have hw_deriv : ∀ s : ℝ, HasDerivAt w (L (w s - ceB)) s := fun s ↦ by
      rw [← ceB_eq_markowitzTarget]
      have h := hasDerivAt_gradFlowPath ceSigma_posDef μ hlbd ceA s
      rwa [toEuclideanLin_budgetProj_grad_eq_flowGen ceSigma_posDef μ hlbd] at h
    have hAB_norm : ‖ceA - ceB‖ ≤ 2 := by
      have hsq : ‖ceA - ceB‖ ^ 2 =
          (ceA 0 - ceB 0) ^ 2 + (ceA 1 - ceB 1) ^ 2 + (ceA 2 - ceB 2) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
        simp only [RCLike.inner_apply, conj_trivial, PiLp.sub_apply]; ring
      have hval : ‖ceA - ceB‖ ^ 2 ≤ 4 := by
        rw [hsq]; simp [ceA, ceB]; norm_num
      nlinarith [norm_nonneg (ceA - ceB)]
    have hw_sub_A : ∀ s ∈ Set.Icc (0 : ℝ) (1 / 1000), ‖w s - ceA‖ ≤ 1 / 20 := by
      intro s hs
      have hderiv_bound : ∀ u ∈ Set.Icc (0 : ℝ) s, ‖L (w u - ceB)‖ ≤ 50 := by
        intro u hu
        have heu : ‖w u - ceB‖ ≤ ‖ceA - ceB‖ := by
          have hinit := norm_gradFlowPath_sub_le_init ceSigma_posDef μ hlbd hsumA hu.1
          rwa [ceB_eq_markowitzTarget] at hinit
        calc ‖L (w u - ceB)‖
            ≤ ‖L‖ * ‖w u - ceB‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ 25 * 2 := mul_le_mul opNorm_flowGen_ceSigma_le (heu.trans hAB_norm)
              (norm_nonneg _) (by norm_num)
          _ = 50 := by norm_num
      have hdiff_s : ∀ u ∈ Set.Icc (0 : ℝ) s, DifferentiableAt ℝ w u :=
        fun u _ ↦ (hw_deriv u).differentiableAt
      have hderiv_eq : ∀ u ∈ Set.Icc (0 : ℝ) s, ‖deriv w u‖ ≤ 50 := fun u hu ↦ by
        rw [(hw_deriv u).deriv]
        exact hderiv_bound u hu
      have hmvt := (convex_Icc 0 s).norm_image_sub_le_of_norm_deriv_le hdiff_s hderiv_eq
        (Set.left_mem_Icc.mpr hs.1) (Set.right_mem_Icc.mpr hs.1)
      rw [hw0, sub_zero, Real.norm_of_nonneg hs.1] at hmvt
      have h50 : 50 * s ≤ 1 / 20 := by linarith [hs.2]
      exact hmvt.trans h50
    let h : ℝ → EuclideanSpace ℝ (Fin 3) := fun s ↦ w s - ceA - s • L (ceA - ceB)
    have hh0 : h 0 = 0 := by simp [h, hw0]
    have hh_deriv : ∀ u : ℝ, HasDerivAt h (L (w u - ceA)) u := by
      intro u
      have h1 : HasDerivAt (fun s ↦ w s - ceA) (L (w u - ceB)) u :=
        (hw_deriv u).sub_const ceA
      have h2 : HasDerivAt (fun s : ℝ ↦ s • L (ceA - ceB)) ((1 : ℝ) • L (ceA - ceB)) u :=
        (hasDerivAt_id u).smul_const (L (ceA - ceB))
      have h12 : HasDerivAt (fun s ↦ (w s - ceA) - s • L (ceA - ceB))
          (L (w u - ceB) - (1 : ℝ) • L (ceA - ceB)) u := h1.sub h2
      convert h12 using 1
      rw [one_smul, ← map_sub]
      congr 1; abel
    have hh_diff : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 1000), DifferentiableAt ℝ h u :=
      fun u _ ↦ (hh_deriv u).differentiableAt
    have hh_bound : ∀ u ∈ Set.Icc (0 : ℝ) (1 / 1000), ‖deriv h u‖ ≤ 5 / 4 := fun u hu ↦ by
      rw [(hh_deriv u).deriv]
      calc ‖L (w u - ceA)‖
          ≤ ‖L‖ * ‖w u - ceA‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ 25 * (1 / 20) := mul_le_mul opNorm_flowGen_ceSigma_le
            (hw_sub_A u hu) (norm_nonneg _) (by norm_num)
        _ = 5 / 4 := by norm_num
    have hh_mvt := (convex_Icc 0 (1 / 1000)).norm_image_sub_le_of_norm_deriv_le hh_diff hh_bound
      (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
    rw [hh0, sub_zero, sub_zero, Real.norm_of_nonneg (by norm_num)] at hh_mvt
    have hcoord0 : |h (1 / 1000) 0| ≤ (5 / 4 : ℝ) * (1 / 1000) :=
      (PiLp.norm_apply_le (h (1 / 1000)) 0).trans hh_mvt
    have hm0 : Matrix.toEuclideanLin ceSigma (ceA - ceB) 0 = 1994 / 250 := by
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        ceSigma, ceA, ceB]
      norm_num
    have hm1 : Matrix.toEuclideanLin ceSigma (ceA - ceB) 1 = -997 / 500 := by
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        ceSigma, ceA, ceB]
      norm_num
    have hm2 : Matrix.toEuclideanLin ceSigma (ceA - ceB) 2 = 997 / 500 := by
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
        ceSigma, ceA, ceB]
      norm_num
    have hL0 : L (ceA - ceB) 0 = -15952 / 3000 := by
      simp only [L, flowGen_apply, PiLp.smul_apply, smul_eq_mul,
        toEuclideanLin_budgetProj_apply, Fin.sum_univ_three]
      rw [hm0, hm1, hm2]
      norm_num
    have hceA0 : ceA 0 = 1 / 1000 := by simp [ceA]
    have hpt : w (1 / 1000) 0 =
        h (1 / 1000) 0 + ceA 0 + (1 / 1000 : ℝ) * L (ceA - ceB) 0 := by
      simp only [h, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    have habs : h (1 / 1000) 0 ≤ (5 / 4 : ℝ) * (1 / 1000) := (le_abs_self _).trans hcoord0
    rw [hpt, hceA0, hL0]
    linarith

end Counterexample

end Papers.arxiv_2609_22459

end
end
