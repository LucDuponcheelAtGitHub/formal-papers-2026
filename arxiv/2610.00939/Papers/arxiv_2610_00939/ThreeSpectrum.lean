module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yu Li and Qihang Wang,
"Counterexamples to R-Superlinear Convergence of Cyclic Steepest Descent",
arXiv:2610.00939 (v1), https://arxiv.org/abs/2610.00939. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Optimization.SteepestDescent.Benchmarks
public import PaperLib.Optimization.SteepestDescent.Quadratic
public import PaperLib.Optimization.SteepestDescent.RootConvergence

import Mathlib.Algebra.Order.Star.Real

/-!
# Full-Support Three-Spectral Period-Two Counterexample (`arXiv:2610.00939v2`, Section 3.2)

Formalization of the genuinely three-dimensional full-support cyclic steepest descent (CSD)
counterexample at the proposed threshold $n = 3$, $m = 2 = \lceil (3 + 1) / 2 \rceil$ from Yu Li
and Qihang Wang, *Counterexamples to $R$-Superlinear Convergence of Cyclic Steepest Descent*
(`arXiv:2610.00939v2`, Section 3.2):

- **Three-spectral data and initial state**: diagonal Hessian `Optimization.threeSpecMatrix`
  ($A = \mathrm{diag}(1, 2, 3)$), initial gradient `Optimization.threeSpecGradInit`
  ($g_0 = ((2 + \sqrt{2}) / 4, 1 / 2, (2 - \sqrt{2}) / 4)$), initial iterate
  `Optimization.threeSpecInit` ($x_0 = A^{-1} g_0$), and alternating Rayleigh quotients /
  stepsizes `Optimization.threeSpecMuMinus`, `Optimization.threeSpecMuPlus`,
  `Optimization.threeSpecAlphaMinus`, and `Optimization.threeSpecAlphaPlus`.
- **Simplex weight dynamics**: normalized squared component weight map
  `Optimization.threeSpecGradWeight`, cycle-boundary interior simplex points
  `Optimization.threeSpecWeightMinus` and `Optimization.threeSpecWeightPlus`, and the quartic
  cycle transition map `Optimization.threeSpecWeightMap` exchanging $w^-$ and $w^+$.
- **Complete CSD trajectory and convergence rates**: projective period-two alternation at cycle
  boundaries, stepsize pattern $\alpha_-, \alpha_-, \alpha_+, \alpha_+, \dots$ with
  $\alpha_- \ne \alpha_+$, full spectral support and nonresonance at all iterations, exact
  four-step contraction $g_{k+4} = \frac{1}{49} g_k$ and $e_{k+4} = \frac{1}{49} e_k$, exact
  $R$-linear convergence with Ortega–Rheinboldt root factor $49^{-1/4} = 1 / \sqrt{7}$, failure of
  $R$-superlinear convergence, exclusion from every two-eigenvector plane, and standalone
  refutation of universal $R$-superlinear convergence at $(n, m) = (3, 2)$.

## Main declarations

- **Data, Rayleigh quotients & simplex weights**:
  `Optimization.threeSpecEigenval`, `Optimization.threeSpecMatrix`,
  `Optimization.threeSpecGradInit`, `Optimization.threeSpecInit`,
  `Optimization.threeSpecMuMinus`, `Optimization.threeSpecMuPlus`,
  `Optimization.threeSpecAlphaMinus`, `Optimization.threeSpecAlphaPlus`,
  `Optimization.threeSpecGradWeight`, `Optimization.threeSpecGradWeight_smul`,
  `Optimization.threeSpecWeightMinus`, `Optimization.threeSpecWeightPlus`,
  `Optimization.threeSpecWeightMap`.
- **Algebraic, spectral & simplex identities**:
  `Optimization.threeSpecMatrix_posDef`, `Optimization.threeSpec_minimizer`,
  `Optimization.threeSpecInit_eq_inv_gradInit`, `Optimization.threeSpec_grad_zero`,
  `Optimization.threeSpec_threshold`, `Optimization.threeSpecWeightMinus_pos`,
  `Optimization.threeSpecWeightMinus_sum`, `Optimization.threeSpecWeightPlus_pos`,
  `Optimization.threeSpecWeightPlus_sum`, `Optimization.threeSpecWeightMinus_ne_plus`,
  `Optimization.threeSpecGradWeight_init`, `Optimization.threeSpec_weighted_mean_minus`,
  `Optimization.threeSpec_weighted_mean_plus`, `Optimization.threeSpec_one_sub_mu_mul`,
  `Optimization.threeSpec_two_sub_mu_mul`, `Optimization.threeSpec_three_sub_mu_mul`,
  `Optimization.threeSpecMuMinus_mul_plus`, `Optimization.threeSpec_weightMinus_quartic`,
  `Optimization.threeSpec_weightPlus_quartic`, `Optimization.threeSpecWeightMap_minus`,
  `Optimization.threeSpecWeightMap_plus`, `Optimization.threeSpec_four_step_factor`,
  `Optimization.threeSpecGradWeight_cycle_step`.
- **Full orbit dynamics, exact contraction, root rate & non-zigzag structure**:
  `Optimization.threeSpec_gradWeight_four_mul`,
  `Optimization.threeSpec_gradWeight_four_mul_add_two`,
  `Optimization.threeSpecAlphaMinus_ne_plus`,
  `Optimization.threeSpec_stepsize_four_mul`,
  `Optimization.threeSpec_stepsize_four_mul_add_one`,
  `Optimization.threeSpec_stepsize_four_mul_add_two`,
  `Optimization.threeSpec_stepsize_four_mul_add_three`,
  `Optimization.threeSpec_exactStepsize_four_mul`,
  `Optimization.threeSpec_exactStepsize_four_mul_add_two`,
  `Optimization.threeSpec_full_support`, `Optimization.threeSpec_nonterminating`,
  `Optimization.threeSpec_nonresonant_eigenval`, `Optimization.threeSpec_nonresonant_cycle`,
  `Optimization.threeSpec_csdGrad_add_four`, `Optimization.threeSpec_csdError_add_four`,
  `Optimization.threeSpec_iterate_add_four`, `Optimization.threeSpec_root_factor_eq`,
  `Optimization.threeSpec_contraction_rpow_eq`,
  `Optimization.threeSpec_convergesRLinearlyWithFactor`,
  `Optimization.threeSpec_convergesRLinearlyWithFactor_inv_sqrt_seven`,
  `Optimization.threeSpec_not_convergesRSuperlinearlyTo`,
  `Optimization.threeSpec_grad_convergesRLinearlyWithFactor`,
  `Optimization.threeSpec_grad_convergesRLinearlyWithFactor_inv_sqrt_seven`,
  `Optimization.threeSpec_grad_not_convergesRSuperlinearlyTo`,
  `Optimization.threeSpec_cycle_stepsize_ne`,
  `Optimization.threeSpec_csdGrad_not_in_two_eigenvector_span`,
  `Optimization.threeSpecGradInit_not_in_two_eigenvector_span`,
  `Optimization.thm_three_spectrum`, `Optimization.threeSpec_disproves_threshold_three_two`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2610.00939v2`, Section 3.2):
- : `threeSpecEigenval`, `threeSpecMatrix`,
  `threeSpecMatrix_posDef`, `threeSpec_minimizer`, `threeSpec_threshold`.
- : `threeSpecGradInit`, `threeSpecInit`,
  `threeSpecInit_eq_inv_gradInit`, `threeSpec_grad_zero`, `threeSpecMuMinus`, `threeSpecMuPlus`,
  `threeSpecAlphaMinus`, `threeSpecAlphaPlus`.
- : `threeSpecGradWeight`, `threeSpecWeightMinus`,
  `threeSpecWeightPlus`, `threeSpecWeightMap`, `threeSpecGradWeight_cycle_step`,
  `threeSpecWeightMap_minus`, `threeSpecWeightMap_plus`.
- : `threeSpec_four_step_factor`,
  `threeSpec_csdGrad_add_four`, `threeSpec_csdError_add_four`, `threeSpec_iterate_add_four`.
- : `threeSpec_gradWeight_four_mul`,
  `threeSpec_gradWeight_four_mul_add_two`, `threeSpec_stepsize_four_mul`,
  `threeSpec_stepsize_four_mul_add_one`, `threeSpec_stepsize_four_mul_add_two`,
  `threeSpec_stepsize_four_mul_add_three`, `threeSpec_full_support`,
  `threeSpec_nonterminating`, `threeSpec_nonresonant_eigenval`, `threeSpec_nonresonant_cycle`,
  `threeSpec_root_factor_eq`, `threeSpec_convergesRLinearlyWithFactor`,
  `threeSpec_convergesRLinearlyWithFactor_inv_sqrt_seven`,
  `threeSpec_not_convergesRSuperlinearlyTo`, `threeSpec_cycle_stepsize_ne`,
  `threeSpecGradInit_not_in_two_eigenvector_span`, `thm_three_spectrum`.
- Section 3.2 standalone threshold obstruction (`main.tex` line 429):
  `threeSpec_disproves_threshold_three_two`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Optimization

/-! ### Private `ℚ(√2)` and CSD shift/scaling helpers -/

private lemma sqrt_two_sq : Real.sqrt 2 ^ 2 = 2 :=
  Real.sq_sqrt (by norm_num)

private lemma sqrt_two_bounds : 1 < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
  have hs0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs2 : Real.sqrt 2 ^ 2 = 2 := sqrt_two_sq
  constructor <;> nlinarith

private lemma three_add_two_sqrt_two_mul_sub :
    (3 + 2 * Real.sqrt 2) * (3 - 2 * Real.sqrt 2) = 1 := by
  nlinarith [sqrt_two_sq]

private lemma abs_pow_four (x : ℝ) : |x| ^ 4 = x ^ 4 := by
  rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]

private lemma cyclicSteepestDescent_cycle_shift {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (c : EuclideanSpace ℝ ι) {m : ℕ} (hm : 0 < m)
    (x₀ : EuclideanSpace ℝ ι) (ℓ j : ℕ) :
    cyclicSteepestDescent A c m x₀ (m * ℓ + j) =
      cyclicSteepestDescent A c m (cyclicSteepestDescent A c m x₀ (m * ℓ)) j := by
  let y₀ := cyclicSteepestDescent A c m x₀ (m * ℓ)
  change cyclicSteepestDescent A c m x₀ (m * ℓ + j) = cyclicSteepestDescent A c m y₀ j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      rcases j with _ | k
      · simp [y₀]
      · have hk : m * ℓ + (k + 1) = (m * ℓ + k) + 1 := by omega
        have hdiv : m * ((m * ℓ + k) / m) = m * ℓ + m * (k / m) := by
          rw [Nat.mul_add_div hm, Nat.mul_add]
        have ih_k := ih k (Nat.lt_succ_self k)
        have ih_b := ih (m * (k / m)) (Nat.lt_succ_of_le (Nat.mul_div_le k m))
        have hgrad_k : csdGrad A c m x₀ (m * ℓ + k) = csdGrad A c m y₀ k := by
          rw [csdGrad_def, csdGrad_def, ih_k]
        have hgrad_b :
            csdGrad A c m x₀ (m * ((m * ℓ + k) / m)) = csdGrad A c m y₀ (m * (k / m)) := by
          rw [hdiv, csdGrad_def, csdGrad_def, ih_b]
        have hstep_k : csdStepsize A c m x₀ (m * ℓ + k) = csdStepsize A c m y₀ k := by
          rw [csdStepsize_def, csdStepsize_def, hgrad_b]
        rw [hk, cyclicSteepestDescent_succ_sub, cyclicSteepestDescent_succ_sub,
          ih_k, hstep_k, hgrad_k]

private lemma cyclicSteepestDescent_zero_rhs_smul {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (m : ℕ) (x₀ : EuclideanSpace ℝ ι) {s : ℝ} (hs : s ≠ 0) (j : ℕ) :
    cyclicSteepestDescent A 0 m (s • x₀) j = s • cyclicSteepestDescent A 0 m x₀ j := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
      rcases j with _ | k
      · simp
      · have ih_k := ih k (Nat.lt_succ_self k)
        have ih_b := ih (m * (k / m)) (Nat.lt_succ_of_le (Nat.mul_div_le k m))
        have hgrad_k : csdGrad A 0 m (s • x₀) k = s • csdGrad A 0 m x₀ k := by
          rw [csdGrad_def, csdGrad_def, ih_k, quadGrad_zero_rhs, quadGrad_zero_rhs, map_smul]
        have hgrad_b :
            csdGrad A 0 m (s • x₀) (m * (k / m)) = s • csdGrad A 0 m x₀ (m * (k / m)) := by
          rw [csdGrad_def, csdGrad_def, ih_b, quadGrad_zero_rhs, quadGrad_zero_rhs, map_smul]
        have hstep_k : csdStepsize A 0 m (s • x₀) k = csdStepsize A 0 m x₀ k := by
          rw [csdStepsize_def, csdStepsize_def, hgrad_b, quadExactStepsize_smul hs]
        rw [cyclicSteepestDescent_succ_sub, cyclicSteepestDescent_succ_sub,
          ih_k, hstep_k, hgrad_k, smul_comm (csdStepsize A 0 m x₀ k) s, ← smul_sub]

/-! ### Exact data, Rayleigh quotients, and simplex weight definitions -/

/-- Spectral diagonal vector `(1, 2, 3)` of the three-dimensional counterexample Hessian. -/
def threeSpecEigenval : Fin 3 → ℝ := ![1, 2, 3]

theorem threeSpecEigenval_def : threeSpecEigenval = ![1, 2, 3] := rfl

@[simp, grind =] theorem threeSpecEigenval_zero : threeSpecEigenval 0 = 1 := rfl
@[simp, grind =] theorem threeSpecEigenval_one : threeSpecEigenval 1 = 2 := rfl
@[simp, grind =] theorem threeSpecEigenval_two : threeSpecEigenval 2 = 3 := rfl

/-- Diagonal positive-definite Hessian $A = \mathrm{diag}(1, 2, 3)$ on `Fin 3`. -/
noncomputable def threeSpecMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal threeSpecEigenval

theorem threeSpecMatrix_def : threeSpecMatrix = Matrix.diagonal threeSpecEigenval := rfl

/-- Initial gradient $g_0 = ((2 + \sqrt{2}) / 4, 1 / 2, (2 - \sqrt{2}) / 4)$ in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def threeSpecGradInit : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(2 + Real.sqrt 2) / 4, 1 / 2, (2 - Real.sqrt 2) / 4]

theorem threeSpecGradInit_def :
    threeSpecGradInit =
      WithLp.toLp 2 ![(2 + Real.sqrt 2) / 4, 1 / 2, (2 - Real.sqrt 2) / 4] := rfl

@[simp, grind =] theorem threeSpecGradInit_ofLp_zero :
    threeSpecGradInit.ofLp 0 = (2 + Real.sqrt 2) / 4 := rfl
@[simp, grind =] theorem threeSpecGradInit_ofLp_one : threeSpecGradInit.ofLp 1 = 1 / 2 := rfl
@[simp, grind =] theorem threeSpecGradInit_ofLp_two :
    threeSpecGradInit.ofLp 2 = (2 - Real.sqrt 2) / 4 := rfl

/-- Initial iterate $x_0 = A^{-1} g_0 = ((2 + \sqrt{2}) / 4, 1 / 4, (2 - \sqrt{2}) / 12)$ in
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def threeSpecInit : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(2 + Real.sqrt 2) / 4, 1 / 4, (2 - Real.sqrt 2) / 12]

theorem threeSpecInit_def :
    threeSpecInit =
      WithLp.toLp 2 ![(2 + Real.sqrt 2) / 4, 1 / 4, (2 - Real.sqrt 2) / 12] := rfl

@[simp, grind =] theorem threeSpecInit_ofLp_zero :
    threeSpecInit.ofLp 0 = (2 + Real.sqrt 2) / 4 := rfl
@[simp, grind =] theorem threeSpecInit_ofLp_one : threeSpecInit.ofLp 1 = 1 / 4 := rfl
@[simp, grind =] theorem threeSpecInit_ofLp_two :
    threeSpecInit.ofLp 2 = (2 - Real.sqrt 2) / 12 := rfl

/-- First cycle-boundary Rayleigh quotient $\mu_- = 2 - \sqrt{2} / 2$. -/
noncomputable def threeSpecMuMinus : ℝ :=
  2 - Real.sqrt 2 / 2

theorem threeSpecMuMinus_def : threeSpecMuMinus = 2 - Real.sqrt 2 / 2 := rfl

/-- Second cycle-boundary Rayleigh quotient $\mu_+ = 2 + \sqrt{2} / 2$. -/
noncomputable def threeSpecMuPlus : ℝ :=
  2 + Real.sqrt 2 / 2

theorem threeSpecMuPlus_def : threeSpecMuPlus = 2 + Real.sqrt 2 / 2 := rfl

/-- First cycle-boundary exact steepest-descent stepsize $\alpha_- = 1 / \mu_-$. -/
noncomputable def threeSpecAlphaMinus : ℝ :=
  1 / threeSpecMuMinus

theorem threeSpecAlphaMinus_def : threeSpecAlphaMinus = 1 / threeSpecMuMinus := rfl

/-- Second cycle-boundary exact steepest-descent stepsize $\alpha_+ = 1 / \mu_+$. -/
noncomputable def threeSpecAlphaPlus : ℝ :=
  1 / threeSpecMuPlus

theorem threeSpecAlphaPlus_def : threeSpecAlphaPlus = 1 / threeSpecMuPlus := rfl

/-- Normalized squared component weight $w_i(g) = g_i^2 / \sum_{j=1}^3 g_j^2$ of a gradient vector
`g : EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def threeSpecGradWeight (g : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) : ℝ :=
  (g.ofLp i) ^ 2 / ∑ j : Fin 3, (g.ofLp j) ^ 2

theorem threeSpecGradWeight_def (g : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    threeSpecGradWeight g i = (g.ofLp i) ^ 2 / ∑ j : Fin 3, (g.ofLp j) ^ 2 := rfl

/-- Nonzero scalar scale invariance of `threeSpecGradWeight`. -/
@[simp]
theorem threeSpecGradWeight_smul {c : ℝ} (hc : c ≠ 0) (g : EuclideanSpace ℝ (Fin 3)) :
    threeSpecGradWeight (c • g) = threeSpecGradWeight g := by
  ext i
  have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc
  rw [threeSpecGradWeight_def, threeSpecGradWeight_def]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hc2

/-- First cycle-boundary simplex weight vector
$w^- = ((3 + 2\sqrt{2}) / 8, 1 / 4, (3 - 2\sqrt{2}) / 8)$. -/
noncomputable def threeSpecWeightMinus : Fin 3 → ℝ :=
  ![(3 + 2 * Real.sqrt 2) / 8, 1 / 4, (3 - 2 * Real.sqrt 2) / 8]

theorem threeSpecWeightMinus_def :
    threeSpecWeightMinus =
      ![(3 + 2 * Real.sqrt 2) / 8, 1 / 4, (3 - 2 * Real.sqrt 2) / 8] := rfl

@[simp, grind =] theorem threeSpecWeightMinus_zero :
    threeSpecWeightMinus 0 = (3 + 2 * Real.sqrt 2) / 8 := rfl
@[simp, grind =] theorem threeSpecWeightMinus_one : threeSpecWeightMinus 1 = 1 / 4 := rfl
@[simp, grind =] theorem threeSpecWeightMinus_two :
    threeSpecWeightMinus 2 = (3 - 2 * Real.sqrt 2) / 8 := rfl

/-- Second cycle-boundary simplex weight vector
$w^+ = ((3 - 2\sqrt{2}) / 8, 1 / 4, (3 + 2\sqrt{2}) / 8)$. -/
noncomputable def threeSpecWeightPlus : Fin 3 → ℝ :=
  ![(3 - 2 * Real.sqrt 2) / 8, 1 / 4, (3 + 2 * Real.sqrt 2) / 8]

theorem threeSpecWeightPlus_def :
    threeSpecWeightPlus =
      ![(3 - 2 * Real.sqrt 2) / 8, 1 / 4, (3 + 2 * Real.sqrt 2) / 8] := rfl

@[simp, grind =] theorem threeSpecWeightPlus_zero :
    threeSpecWeightPlus 0 = (3 - 2 * Real.sqrt 2) / 8 := rfl
@[simp, grind =] theorem threeSpecWeightPlus_one : threeSpecWeightPlus 1 = 1 / 4 := rfl
@[simp, grind =] theorem threeSpecWeightPlus_two :
    threeSpecWeightPlus 2 = (3 + 2 * Real.sqrt 2) / 8 := rfl

/-- Simplex weight transition map
$T_i(w) = w_i |\mu - \lambda_i|^4 / \sum_j w_j |\mu - \lambda_j|^4$ with weighted spectral mean
$\mu = \sum_k \lambda_k w_k$. -/
noncomputable def threeSpecWeightMap (w : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  let μ := ∑ k : Fin 3, threeSpecEigenval k * w k
  w i * |μ - threeSpecEigenval i| ^ 4 / ∑ j : Fin 3, w j * |μ - threeSpecEigenval j| ^ 4

theorem threeSpecWeightMap_def (w : Fin 3 → ℝ) (i : Fin 3) :
    threeSpecWeightMap w i =
      let μ := ∑ k : Fin 3, threeSpecEigenval k * w k
      w i * |μ - threeSpecEigenval i| ^ 4 /
        ∑ j : Fin 3, w j * |μ - threeSpecEigenval j| ^ 4 := rfl

/-! ### Positive definiteness, initialization, simplex properties, and `ℚ(√2)` identities -/

/-- Positive definiteness of $A = \mathrm{diag}(1, 2, 3)$. -/
theorem threeSpecMatrix_posDef : threeSpecMatrix.PosDef := by
  rw [threeSpecMatrix_def]
  refine Matrix.PosDef.diagonal fun i ↦ ?_
  fin_cases i <;> simp

/-- The global minimizer of $\frac{1}{2} x^{\mathsf{T}} A x$ for $A = \mathrm{diag}(1, 2, 3)$ and
$c = 0$ is the origin $x_* = 0$. -/
theorem threeSpec_minimizer : quadMinimizer threeSpecMatrix 0 = 0 :=
  quadMinimizer_zero_rhs threeSpecMatrix

/-- Linear relation $A x_0 = g_0$ between `threeSpecInit` and `threeSpecGradInit`. -/
theorem euclideanLin_threeSpecMatrix_init :
    euclideanLin threeSpecMatrix threeSpecInit = threeSpecGradInit := by
  apply WithLp.ofLp_injective 2
  ext i
  rw [threeSpecMatrix_def, euclideanLin_diagonal]
  fin_cases i <;> simp <;> ring

/-- Inverse linear relation $x_0 = A^{-1} g_0$. -/
theorem threeSpecInit_eq_inv_gradInit :
    threeSpecInit = euclideanLin threeSpecMatrix⁻¹ threeSpecGradInit := by
  rw [← euclideanLin_threeSpecMatrix_init,
    euclideanLin_inv_euclideanLin_of_posDef threeSpecMatrix_posDef]

/-- At the initial iterate `threeSpecInit`, the quadratic gradient equals `threeSpecGradInit`. -/
theorem threeSpec_grad_zero : quadGrad threeSpecMatrix 0 threeSpecInit = threeSpecGradInit := by
  rw [quadGrad_zero_rhs, euclideanLin_threeSpecMatrix_init]

/-- Cycle length $m = 2$ satisfies the three-dimensional threshold condition
$\lceil (3 + 1) / 2 \rceil \le 2$. -/
theorem threeSpec_threshold : Nat.ceil (((3 : ℝ) + 1) / 2) ≤ 2 :=
  Nat.ceil_le.mpr (by norm_num)

/-- Every coordinate of `threeSpecGradInit` is strictly positive. -/
theorem threeSpecGradInit_pos (i : Fin 3) : 0 < threeSpecGradInit.ofLp i := by
  fin_cases i <;> simp; linarith [sqrt_two_bounds.1]

/-- Every entry of `threeSpecWeightMinus` is strictly positive. -/
theorem threeSpecWeightMinus_pos : ∀ i : Fin 3, 0 < threeSpecWeightMinus i := by
  intro i
  fin_cases i <;> simp <;> linarith [sqrt_two_bounds.1, sqrt_two_bounds.2]

/-- The entries of `threeSpecWeightMinus` sum to `1`. -/
theorem threeSpecWeightMinus_sum : ∑ i : Fin 3, threeSpecWeightMinus i = 1 := by
  rw [Fin.sum_univ_three]
  simp
  ring

/-- Every entry of `threeSpecWeightPlus` is strictly positive. -/
theorem threeSpecWeightPlus_pos : ∀ i : Fin 3, 0 < threeSpecWeightPlus i := by
  intro i
  fin_cases i <;> simp <;> linarith [sqrt_two_bounds.1, sqrt_two_bounds.2]

/-- The entries of `threeSpecWeightPlus` sum to `1`. -/
theorem threeSpecWeightPlus_sum : ∑ i : Fin 3, threeSpecWeightPlus i = 1 := by
  rw [Fin.sum_univ_three]
  simp
  ring

/-- The two interior simplex weight vectors `threeSpecWeightMinus` and `threeSpecWeightPlus` are
distinct. -/
theorem threeSpecWeightMinus_ne_plus : threeSpecWeightMinus ≠ threeSpecWeightPlus := by
  intro h
  have h0 := congr_fun h 0
  simp at h0
  linarith [sqrt_two_bounds.1]

/-- Squared coordinate identity $(g_{0,i})^2 = w_i^-$ for all $i \in \{0, 1, 2\}$. -/
theorem threeSpecGradInit_sq_eq_weightMinus (i : Fin 3) :
    (threeSpecGradInit.ofLp i) ^ 2 = threeSpecWeightMinus i := by
  fin_cases i <;> simp <;> nlinarith [sqrt_two_sq]

/-- Unit Euclidean squared norm $\sum_{i=1}^3 g_{0,i}^2 = 1$ of `threeSpecGradInit`. -/
theorem threeSpecGradInit_sum_sq : ∑ i : Fin 3, (threeSpecGradInit.ofLp i) ^ 2 = 1 := by
  simp only [threeSpecGradInit_sq_eq_weightMinus]
  exact threeSpecWeightMinus_sum

/-- The normalized squared component weights of `threeSpecGradInit` equal `threeSpecWeightMinus`. -/
theorem threeSpecGradWeight_init :
    threeSpecGradWeight threeSpecGradInit = threeSpecWeightMinus := by
  ext i
  rw [threeSpecGradWeight_def, threeSpecGradInit_sum_sq, div_one,
    threeSpecGradInit_sq_eq_weightMinus]

/-- Weighted spectral mean $\sum_{i=1}^3 \lambda_i w_i^- = \mu_-$. -/
theorem threeSpec_weighted_mean_minus :
    ∑ i : Fin 3, threeSpecEigenval i * threeSpecWeightMinus i = threeSpecMuMinus := by
  rw [Fin.sum_univ_three, threeSpecMuMinus_def]
  simp
  ring

/-- Weighted spectral mean $\sum_{i=1}^3 \lambda_i w_i^+ = \mu_+$. -/
theorem threeSpec_weighted_mean_plus :
    ∑ i : Fin 3, threeSpecEigenval i * threeSpecWeightPlus i = threeSpecMuPlus := by
  rw [Fin.sum_univ_three, threeSpecMuPlus_def]
  simp
  ring

/-- Strict positivity of $\mu_- = 2 - \sqrt{2} / 2$. -/
theorem threeSpecMuMinus_pos : 0 < threeSpecMuMinus := by
  rw [threeSpecMuMinus_def]
  linarith [sqrt_two_bounds.2]

/-- Strict positivity of $\mu_+ = 2 + \sqrt{2} / 2$. -/
theorem threeSpecMuPlus_pos : 0 < threeSpecMuPlus := by
  rw [threeSpecMuPlus_def]
  linarith [sqrt_two_bounds.1]

/-- Strict positivity of $\alpha_- = 1 / \mu_-$. -/
theorem threeSpecAlphaMinus_pos : 0 < threeSpecAlphaMinus := by
  rw [threeSpecAlphaMinus_def]
  exact one_div_pos.mpr threeSpecMuMinus_pos

/-- Strict positivity of $\alpha_+ = 1 / \mu_+$. -/
theorem threeSpecAlphaPlus_pos : 0 < threeSpecAlphaPlus := by
  rw [threeSpecAlphaPlus_def]
  exact one_div_pos.mpr threeSpecMuPlus_pos

/-- The two cycle-boundary stepsizes $\alpha_-$ and $\alpha_+$ are distinct. -/
theorem threeSpecAlphaMinus_ne_plus : threeSpecAlphaMinus ≠ threeSpecAlphaPlus := by
  rw [threeSpecAlphaMinus_def, threeSpecAlphaPlus_def]
  intro h
  have hmu : threeSpecMuMinus = threeSpecMuPlus := by
    have hm := threeSpecMuMinus_pos.ne'
    have hp := threeSpecMuPlus_pos.ne'
    field_simp [hm, hp] at h
    linarith
  rw [threeSpecMuMinus_def, threeSpecMuPlus_def] at hmu
  linarith [sqrt_two_bounds.1]

/-- Conjugate eigenvalue shift product $(1 - \mu_-)(1 - \mu_+) = 1 / 2$. -/
theorem threeSpec_one_sub_mu_mul :
    (1 - threeSpecMuMinus) * (1 - threeSpecMuPlus) = 1 / 2 := by
  rw [threeSpecMuMinus_def, threeSpecMuPlus_def]
  nlinarith [sqrt_two_sq]

/-- Conjugate eigenvalue shift product $(2 - \mu_-)(2 - \mu_+) = -1 / 2$. -/
theorem threeSpec_two_sub_mu_mul :
    (2 - threeSpecMuMinus) * (2 - threeSpecMuPlus) = -(1 / 2) := by
  rw [threeSpecMuMinus_def, threeSpecMuPlus_def]
  nlinarith [sqrt_two_sq]

/-- Conjugate eigenvalue shift product $(3 - \mu_-)(3 - \mu_+) = 1 / 2$. -/
theorem threeSpec_three_sub_mu_mul :
    (3 - threeSpecMuMinus) * (3 - threeSpecMuPlus) = 1 / 2 := by
  rw [threeSpecMuMinus_def, threeSpecMuPlus_def]
  nlinarith [sqrt_two_sq]

/-- Product of the two Rayleigh quotients $\mu_- \mu_+ = 7 / 2$. -/
theorem threeSpecMuMinus_mul_plus : threeSpecMuMinus * threeSpecMuPlus = 7 / 2 := by
  rw [threeSpecMuMinus_def, threeSpecMuPlus_def]
  nlinarith [sqrt_two_sq]

private lemma conj_quartic_scale {a b x : ℝ} (hab : a * b = 1) (hx : x ^ 2 = b / 2) :
    a / 8 * x ^ 4 = (1 / 4 : ℝ) * (b / 8) := by
  calc
    a / 8 * x ^ 4 = a / 8 * (x ^ 2) ^ 2 := by ring
    _ = a / 8 * (b / 2) ^ 2 := by rw [hx]
    _ = (a * b) * b / 32 := by ring
    _ = 1 * b / 32 := by rw [hab]
    _ = (1 / 4 : ℝ) * (b / 8) := by ring

/-- Quartic scaling identity $w_i^- |\mu_- - \lambda_i|^4 = \frac{1}{4} w_i^+$ for every spectral
index $i \in \{0, 1, 2\}$. -/
theorem threeSpec_weightMinus_quartic (i : Fin 3) :
    threeSpecWeightMinus i * |threeSpecMuMinus - threeSpecEigenval i| ^ 4 =
      (1 / 4 : ℝ) * threeSpecWeightPlus i := by
  have hconj' : (3 - 2 * Real.sqrt 2) * (3 + 2 * Real.sqrt 2) = 1 := by nlinarith [sqrt_two_sq]
  rw [abs_pow_four]
  fin_cases i
  · simp only [Fin.zero_eta, threeSpecWeightMinus_zero, threeSpecEigenval_zero,
      threeSpecWeightPlus_zero]
    exact conj_quartic_scale three_add_two_sqrt_two_mul_sub
      (by rw [threeSpecMuMinus_def]; nlinarith [sqrt_two_sq])
  · simp only [Fin.mk_one, threeSpecWeightMinus_one, threeSpecEigenval_one,
      threeSpecWeightPlus_one]
    have hsq : (threeSpecMuMinus - 2) ^ 2 = 1 / 2 := by
      rw [threeSpecMuMinus_def]; nlinarith [sqrt_two_sq]
    calc
      (1 / 4 : ℝ) * (threeSpecMuMinus - 2) ^ 4
          = (1 / 4 : ℝ) * ((threeSpecMuMinus - 2) ^ 2) ^ 2 := by ring
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ 2 := by rw [hsq]
      _ = (1 / 4 : ℝ) * (1 / 4) := by norm_num
  · simp only [Fin.reduceFinMk, threeSpecWeightMinus_two, threeSpecEigenval_two,
      threeSpecWeightPlus_two]
    exact conj_quartic_scale hconj' (by rw [threeSpecMuMinus_def]; nlinarith [sqrt_two_sq])

/-- Quartic scaling identity $w_i^+ |\mu_+ - \lambda_i|^4 = \frac{1}{4} w_i^-$ for every spectral
index $i \in \{0, 1, 2\}$. -/
theorem threeSpec_weightPlus_quartic (i : Fin 3) :
    threeSpecWeightPlus i * |threeSpecMuPlus - threeSpecEigenval i| ^ 4 =
      (1 / 4 : ℝ) * threeSpecWeightMinus i := by
  have hconj' : (3 - 2 * Real.sqrt 2) * (3 + 2 * Real.sqrt 2) = 1 := by nlinarith [sqrt_two_sq]
  rw [abs_pow_four]
  fin_cases i
  · simp only [Fin.zero_eta, threeSpecWeightPlus_zero, threeSpecEigenval_zero,
      threeSpecWeightMinus_zero]
    exact conj_quartic_scale hconj' (by rw [threeSpecMuPlus_def]; nlinarith [sqrt_two_sq])
  · simp only [Fin.mk_one, threeSpecWeightPlus_one, threeSpecEigenval_one,
      threeSpecWeightMinus_one]
    have hsq : (threeSpecMuPlus - 2) ^ 2 = 1 / 2 := by
      rw [threeSpecMuPlus_def]; nlinarith [sqrt_two_sq]
    calc
      (1 / 4 : ℝ) * (threeSpecMuPlus - 2) ^ 4
          = (1 / 4 : ℝ) * ((threeSpecMuPlus - 2) ^ 2) ^ 2 := by ring
      _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ 2 := by rw [hsq]
      _ = (1 / 4 : ℝ) * (1 / 4) := by norm_num
  · simp only [Fin.reduceFinMk, threeSpecWeightPlus_two, threeSpecEigenval_two,
      threeSpecWeightMinus_two]
    exact conj_quartic_scale three_add_two_sqrt_two_mul_sub
      (by rw [threeSpecMuPlus_def]; nlinarith [sqrt_two_sq])

/-- The weight transition map sends `threeSpecWeightMinus` to `threeSpecWeightPlus`:
$T(w^-) = w^+$. -/
theorem threeSpecWeightMap_minus :
    threeSpecWeightMap threeSpecWeightMinus = threeSpecWeightPlus := by
  ext i
  rw [threeSpecWeightMap_def]
  dsimp only
  rw [threeSpec_weighted_mean_minus]
  simp only [threeSpec_weightMinus_quartic, ← Finset.mul_sum, threeSpecWeightPlus_sum, mul_one]
  ring

/-- The weight transition map sends `threeSpecWeightPlus` to `threeSpecWeightMinus`:
$T(w^+) = w^-$. -/
theorem threeSpecWeightMap_plus :
    threeSpecWeightMap threeSpecWeightPlus = threeSpecWeightMinus := by
  ext i
  rw [threeSpecWeightMap_def]
  dsimp only
  rw [threeSpec_weighted_mean_plus]
  simp only [threeSpec_weightPlus_quartic, ← Finset.mul_sum, threeSpecWeightMinus_sum, mul_one]
  ring

/-- Uniform four-step spectral contraction factor
$((1 - \lambda_i \alpha_-)(1 - \lambda_i \alpha_+))^2 = 1 / 49$ for every $i \in \{0, 1, 2\}$. -/
theorem threeSpec_four_step_factor (i : Fin 3) :
    ((1 - threeSpecEigenval i * threeSpecAlphaMinus) *
      (1 - threeSpecEigenval i * threeSpecAlphaPlus)) ^ 2 = 1 / 49 := by
  have hm : threeSpecMuMinus ≠ 0 := threeSpecMuMinus_pos.ne'
  have hp : threeSpecMuPlus ≠ 0 := threeSpecMuPlus_pos.ne'
  have hprod :
      (1 - threeSpecEigenval i * threeSpecAlphaMinus) *
          (1 - threeSpecEigenval i * threeSpecAlphaPlus) =
        ((threeSpecEigenval i - threeSpecMuMinus) *
          (threeSpecEigenval i - threeSpecMuPlus)) /
          (threeSpecMuMinus * threeSpecMuPlus) := by
    rw [threeSpecAlphaMinus_def, threeSpecAlphaPlus_def]
    field_simp [hm, hp]
    ring
  rw [hprod, threeSpecMuMinus_mul_plus]
  fin_cases i
  · simp only [Fin.zero_eta, threeSpecEigenval_zero, threeSpec_one_sub_mu_mul]
    norm_num
  · simp only [Fin.mk_one, threeSpecEigenval_one, threeSpec_two_sub_mu_mul]
    norm_num
  · simp only [Fin.reduceFinMk, threeSpecEigenval_two, threeSpec_three_sub_mu_mul]
    norm_num

/-! ### Cycle-boundary Rayleigh bridge and weight transition along CSD -/

/-- For any nonzero gradient `g`, the exact steepest-descent stepsize on `threeSpecMatrix` is the
reciprocal of the `threeSpecGradWeight g`-weighted mean of `threeSpecEigenval`. -/
theorem quadExactStepsize_threeSpecMatrix_of_ne_zero {g : EuclideanSpace ℝ (Fin 3)} (hg : g ≠ 0) :
    quadExactStepsize threeSpecMatrix g =
      1 / ∑ i : Fin 3, threeSpecEigenval i * threeSpecGradWeight g i := by
  have hgg : inner ℝ g g = ∑ j : Fin 3, (g.ofLp j) ^ 2 := by
    rw [inner_eq_dotProduct_ofLp, dotProduct]
    exact Finset.sum_congr rfl fun j _ ↦ (sq (g.ofLp j)).symm
  rw [quadExactStepsize_of_ne_zero threeSpecMatrix hg, hgg, threeSpecMatrix_def,
    inner_euclideanLin_diagonal]
  simp only [threeSpecGradWeight_def, ← mul_div_assoc, ← Finset.sum_div, one_div_div]

private lemma csdGrad_threeSpecMatrix_succ_ofLp
    (x₀ : EuclideanSpace ℝ (Fin 3)) (k : ℕ) (i : Fin 3) :
    (csdGrad threeSpecMatrix 0 2 x₀ (k + 1)).ofLp i =
      (1 - csdStepsize threeSpecMatrix 0 2 x₀ k * threeSpecEigenval i) *
        (csdGrad threeSpecMatrix 0 2 x₀ k).ofLp i := by
  rw [threeSpecMatrix_def]
  exact csdGrad_diagonal_succ_ofLp threeSpecEigenval 0 2 x₀ k i

/-- Across a two-step CSD cycle `2 * ℓ → 2 * ℓ + 2` on `threeSpecMatrix`, whenever the gradient at
`2 * ℓ + 2` is nonzero, the normalized squared component weights evolve by
`threeSpecWeightMap`. -/
theorem threeSpecGradWeight_cycle_step {x₀ : EuclideanSpace ℝ (Fin 3)} {ℓ : ℕ}
    (hg2 : csdGrad threeSpecMatrix 0 2 x₀ (2 * ℓ + 2) ≠ 0) :
    threeSpecGradWeight (csdGrad threeSpecMatrix 0 2 x₀ (2 * ℓ + 2)) =
      threeSpecWeightMap (threeSpecGradWeight (csdGrad threeSpecMatrix 0 2 x₀ (2 * ℓ))) := by
  set g := csdGrad threeSpecMatrix 0 2 x₀ (2 * ℓ)
  set g2 := csdGrad threeSpecMatrix 0 2 x₀ (2 * ℓ + 2)
  have hg : g ≠ 0 := by
    intro hg0
    exact hg2 (csdGrad_eq_zero_of_le hg0 (by omega))
  have hS : (∑ j : Fin 3, (g.ofLp j) ^ 2) ≠ 0 := by
    have hgg : inner ℝ g g = ∑ j : Fin 3, (g.ofLp j) ^ 2 := by
      rw [inner_eq_dotProduct_ofLp, dotProduct]
      exact Finset.sum_congr rfl fun j _ ↦ (sq (g.ofLp j)).symm
    rw [← hgg]
    exact (real_inner_self_pos.mpr hg).ne'
  set μ := ∑ k : Fin 3, threeSpecEigenval k * threeSpecGradWeight g k
  have hstep : quadExactStepsize threeSpecMatrix g = 1 / μ :=
    quadExactStepsize_threeSpecMatrix_of_ne_zero hg
  have hμ : μ ≠ 0 := by
    have hpos := quadExactStepsize_pos threeSpecMatrix_posDef hg
    rw [hstep] at hpos
    exact (one_div_pos.mp hpos).ne'
  have hs0 : csdStepsize threeSpecMatrix 0 2 x₀ (2 * ℓ) = 1 / μ := by
    simpa [g] using (csdStepsize_cycle_offset (m := 2) (by norm_num) ℓ (i := 0) (by norm_num)).trans
      hstep
  have hs1 : csdStepsize threeSpecMatrix 0 2 x₀ (2 * ℓ + 1) = 1 / μ := by
    exact (csdStepsize_cycle_offset (m := 2) (by norm_num) ℓ (i := 1) (by norm_num)).trans hstep
  have hcoord : ∀ i : Fin 3,
      (g2.ofLp i) ^ 2 =
        ((∑ j : Fin 3, (g.ofLp j) ^ 2) / μ ^ 4) *
          (threeSpecGradWeight g i * |μ - threeSpecEigenval i| ^ 4) := by
    intro i
    have hc1 : (csdGrad threeSpecMatrix 0 2 x₀ (2 * ℓ + 1)).ofLp i =
        (1 - 1 / μ * threeSpecEigenval i) * g.ofLp i := by
      rw [csdGrad_threeSpecMatrix_succ_ofLp, hs0]
    have hc2 : g2.ofLp i = (1 - 1 / μ * threeSpecEigenval i) ^ 2 * g.ofLp i := by
      have hidx : 2 * ℓ + 2 = (2 * ℓ + 1) + 1 := by omega
      rw [show g2 = csdGrad threeSpecMatrix 0 2 x₀ ((2 * ℓ + 1) + 1) by rw [← hidx],
        csdGrad_threeSpecMatrix_succ_ofLp, hs1, hc1]
      ring
    rw [hc2, abs_pow_four, threeSpecGradWeight_def]
    field_simp [hS, hμ]
  have hscale : ((∑ j : Fin 3, (g.ofLp j) ^ 2) / μ ^ 4) ≠ 0 :=
    div_ne_zero hS (pow_ne_zero 4 hμ)
  ext i
  rw [threeSpecGradWeight_def, threeSpecWeightMap_def]
  dsimp only
  change (g2.ofLp i) ^ 2 / ∑ j : Fin 3, (g2.ofLp j) ^ 2 =
    threeSpecGradWeight g i * |μ - threeSpecEigenval i| ^ 4 /
      ∑ j : Fin 3, threeSpecGradWeight g j * |μ - threeSpecEigenval j| ^ 4
  simp only [hcoord, ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hscale

/-! ### Initial four-step closed-form computation and universal four-step periodicity -/

private lemma threeSpec_nonresonant_minus (i : Fin 3) :
    threeSpecMuMinus ≠ threeSpecEigenval i := by
  fin_cases i <;> simp [threeSpecMuMinus_def] <;> linarith [sqrt_two_bounds.1, sqrt_two_bounds.2]

private lemma threeSpec_nonresonant_plus (i : Fin 3) :
    threeSpecMuPlus ≠ threeSpecEigenval i := by
  fin_cases i <;> simp [threeSpecMuPlus_def] <;> linarith [sqrt_two_bounds.1, sqrt_two_bounds.2]

/-- Both Rayleigh quotients $\mu_-$ and $\mu_+$ avoid every eigenvalue of `threeSpecMatrix`. -/
theorem threeSpec_nonresonant_eigenval (i : Fin 3) :
    threeSpecMuMinus ≠ threeSpecEigenval i ∧ threeSpecMuPlus ≠ threeSpecEigenval i :=
  ⟨threeSpec_nonresonant_minus i, threeSpec_nonresonant_plus i⟩

private lemma one_sub_alphaMinus_mul_ne_zero (i : Fin 3) :
    1 - threeSpecAlphaMinus * threeSpecEigenval i ≠ 0 := by
  have hm : threeSpecMuMinus ≠ 0 := threeSpecMuMinus_pos.ne'
  have hdiff : threeSpecMuMinus - threeSpecEigenval i ≠ 0 :=
    sub_ne_zero.mpr (threeSpec_nonresonant_minus i)
  rw [threeSpecAlphaMinus_def]
  intro h
  apply hdiff
  field_simp [hm] at h
  linarith

private lemma one_sub_alphaPlus_mul_ne_zero (i : Fin 3) :
    1 - threeSpecAlphaPlus * threeSpecEigenval i ≠ 0 := by
  have hp : threeSpecMuPlus ≠ 0 := threeSpecMuPlus_pos.ne'
  have hdiff : threeSpecMuPlus - threeSpecEigenval i ≠ 0 :=
    sub_ne_zero.mpr (threeSpec_nonresonant_plus i)
  rw [threeSpecAlphaPlus_def]
  intro h
  apply hdiff
  field_simp [hp] at h
  linarith

private lemma threeSpec_exactStepsize_zero :
    quadExactStepsize threeSpecMatrix (csdGrad threeSpecMatrix 0 2 threeSpecInit 0) =
      threeSpecAlphaMinus := by
  have hg0 : csdGrad threeSpecMatrix 0 2 threeSpecInit 0 = threeSpecGradInit := by
    rw [csdGrad_zero, threeSpec_grad_zero]
  have hne : threeSpecGradInit ≠ 0 := by
    intro h
    have hc : threeSpecGradInit.ofLp 0 = 0 := by rw [h]; rfl
    linarith [threeSpecGradInit_pos 0]
  rw [hg0, quadExactStepsize_threeSpecMatrix_of_ne_zero hne, threeSpecGradWeight_init,
    threeSpec_weighted_mean_minus, threeSpecAlphaMinus_def]

private lemma threeSpec_stepsize_zero :
    csdStepsize threeSpecMatrix 0 2 threeSpecInit 0 = threeSpecAlphaMinus := by
  simpa using (csdStepsize_cycle_offset (A := threeSpecMatrix) (c := 0) (m := 2)
    (x₀ := threeSpecInit) (by norm_num) 0 (i := 0) (by norm_num)).trans
    threeSpec_exactStepsize_zero

private lemma threeSpec_stepsize_one :
    csdStepsize threeSpecMatrix 0 2 threeSpecInit 1 = threeSpecAlphaMinus := by
  simpa using (csdStepsize_cycle_offset (A := threeSpecMatrix) (c := 0) (m := 2)
    (x₀ := threeSpecInit) (by norm_num) 0 (i := 1) (by norm_num)).trans
    threeSpec_exactStepsize_zero

private lemma threeSpec_csdGrad_one_ofLp (i : Fin 3) :
    (csdGrad threeSpecMatrix 0 2 threeSpecInit 1).ofLp i =
      (1 - threeSpecAlphaMinus * threeSpecEigenval i) * threeSpecGradInit.ofLp i := by
  rw [csdGrad_threeSpecMatrix_succ_ofLp, threeSpec_stepsize_zero, csdGrad_zero,
    threeSpec_grad_zero]

private lemma threeSpec_csdGrad_two_ofLp (i : Fin 3) :
    (csdGrad threeSpecMatrix 0 2 threeSpecInit 2).ofLp i =
      (1 - threeSpecAlphaMinus * threeSpecEigenval i) ^ 2 * threeSpecGradInit.ofLp i := by
  rw [show (2 : ℕ) = 1 + 1 by rfl, csdGrad_threeSpecMatrix_succ_ofLp, threeSpec_stepsize_one,
    threeSpec_csdGrad_one_ofLp]
  ring

private lemma threeSpec_csdGrad_two_ne_zero :
    csdGrad threeSpecMatrix 0 2 threeSpecInit 2 ≠ 0 := by
  intro h
  have hc : (csdGrad threeSpecMatrix 0 2 threeSpecInit 2).ofLp 0 = 0 := by rw [h]; rfl
  rw [threeSpec_csdGrad_two_ofLp] at hc
  exact mul_ne_zero (pow_ne_zero 2 (one_sub_alphaMinus_mul_ne_zero 0))
    (threeSpecGradInit_pos 0).ne' hc

private lemma threeSpec_gradWeight_two :
    threeSpecGradWeight (csdGrad threeSpecMatrix 0 2 threeSpecInit 2) = threeSpecWeightPlus := by
  have hstep := threeSpecGradWeight_cycle_step (x₀ := threeSpecInit) (ℓ := 0)
    (by simpa using threeSpec_csdGrad_two_ne_zero)
  rw [Nat.mul_zero, zero_add, csdGrad_zero, threeSpec_grad_zero, threeSpecGradWeight_init,
    threeSpecWeightMap_minus] at hstep
  exact hstep

private lemma threeSpec_exactStepsize_two :
    quadExactStepsize threeSpecMatrix (csdGrad threeSpecMatrix 0 2 threeSpecInit 2) =
      threeSpecAlphaPlus := by
  rw [quadExactStepsize_threeSpecMatrix_of_ne_zero threeSpec_csdGrad_two_ne_zero,
    threeSpec_gradWeight_two, threeSpec_weighted_mean_plus, threeSpecAlphaPlus_def]

private lemma threeSpec_stepsize_two :
    csdStepsize threeSpecMatrix 0 2 threeSpecInit 2 = threeSpecAlphaPlus := by
  simpa using (csdStepsize_cycle_offset (A := threeSpecMatrix) (c := 0) (m := 2)
    (x₀ := threeSpecInit) (by norm_num) 1 (i := 0) (by norm_num)).trans
    threeSpec_exactStepsize_two

private lemma threeSpec_stepsize_three :
    csdStepsize threeSpecMatrix 0 2 threeSpecInit 3 = threeSpecAlphaPlus := by
  simpa using (csdStepsize_cycle_offset (A := threeSpecMatrix) (c := 0) (m := 2)
    (x₀ := threeSpecInit) (by norm_num) 1 (i := 1) (by norm_num)).trans
    threeSpec_exactStepsize_two

private lemma threeSpec_csdGrad_three_ofLp (i : Fin 3) :
    (csdGrad threeSpecMatrix 0 2 threeSpecInit 3).ofLp i =
      (1 - threeSpecAlphaPlus * threeSpecEigenval i) *
        (1 - threeSpecAlphaMinus * threeSpecEigenval i) ^ 2 * threeSpecGradInit.ofLp i := by
  change (csdGrad threeSpecMatrix 0 2 threeSpecInit (2 + 1)).ofLp i = _
  rw [csdGrad_threeSpecMatrix_succ_ofLp, threeSpec_stepsize_two, threeSpec_csdGrad_two_ofLp]
  ring

private lemma threeSpec_csdGrad_four :
    csdGrad threeSpecMatrix 0 2 threeSpecInit 4 = (1 / 49 : ℝ) • threeSpecGradInit := by
  apply WithLp.ofLp_injective 2
  ext i
  rw [show (4 : ℕ) = 3 + 1 by rfl, csdGrad_threeSpecMatrix_succ_ofLp, threeSpec_stepsize_three,
    threeSpec_csdGrad_three_ofLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  calc
    (1 - threeSpecAlphaPlus * threeSpecEigenval i) *
        ((1 - threeSpecAlphaPlus * threeSpecEigenval i) *
          (1 - threeSpecAlphaMinus * threeSpecEigenval i) ^ 2 * threeSpecGradInit.ofLp i)
        = ((1 - threeSpecEigenval i * threeSpecAlphaMinus) *
            (1 - threeSpecEigenval i * threeSpecAlphaPlus)) ^ 2 *
          threeSpecGradInit.ofLp i := by ring
    _ = (1 / 49 : ℝ) * threeSpecGradInit.ofLp i := by rw [threeSpec_four_step_factor]

/-- Because $c = 0$, the error vector `csdError` coincides identically with the iterate
`cyclicSteepestDescent` along the three-spectral trajectory. -/
theorem threeSpec_csdError_eq_iterate (k : ℕ) :
    csdError threeSpecMatrix 0 2 threeSpecInit k =
      cyclicSteepestDescent threeSpecMatrix 0 2 threeSpecInit k := by
  rw [csdError_def, quadError_zero_rhs]

private lemma threeSpec_iterate_four :
    cyclicSteepestDescent threeSpecMatrix 0 2 threeSpecInit 4 = (1 / 49 : ℝ) • threeSpecInit := by
  rw [← threeSpec_csdError_eq_iterate, csdError_eq_euclideanLin_inv_csdGrad threeSpecMatrix_posDef,
    threeSpec_csdGrad_four, map_smul, ← threeSpecInit_eq_inv_gradInit]

/-- Exact four-step contraction $x_{k+4} = \frac{1}{49} x_k$ for all $k \ge 0$. -/
theorem threeSpec_iterate_add_four (k : ℕ) :
    cyclicSteepestDescent threeSpecMatrix 0 2 threeSpecInit (k + 4) =
      (1 / 49 : ℝ) • cyclicSteepestDescent threeSpecMatrix 0 2 threeSpecInit k := by
  rw [show k + 4 = 2 * 2 + k by omega,
    cyclicSteepestDescent_cycle_shift threeSpecMatrix 0 (by norm_num) threeSpecInit 2 k,
    threeSpec_iterate_four,
    cyclicSteepestDescent_zero_rhs_smul threeSpecMatrix 2 threeSpecInit (by norm_num) k]

/-- Exact four-step gradient contraction $g_{k+4} = \frac{1}{49} g_k$ for all $k \ge 0$. -/
theorem threeSpec_csdGrad_add_four (k : ℕ) :
    csdGrad threeSpecMatrix 0 2 threeSpecInit (k + 4) =
      (1 / 49 : ℝ) • csdGrad threeSpecMatrix 0 2 threeSpecInit k := by
  rw [csdGrad_def, csdGrad_def, threeSpec_iterate_add_four, quadGrad_zero_rhs, quadGrad_zero_rhs,
    map_smul]

/-- Exact four-step error contraction $e_{k+4} = \frac{1}{49} e_k$ for all $k \ge 0$. -/
theorem threeSpec_csdError_add_four (k : ℕ) :
    csdError threeSpecMatrix 0 2 threeSpecInit (k + 4) =
      (1 / 49 : ℝ) • csdError threeSpecMatrix 0 2 threeSpecInit k := by
  rw [threeSpec_csdError_eq_iterate, threeSpec_csdError_eq_iterate, threeSpec_iterate_add_four]

private lemma threeSpec_csdGrad_four_mul_add (ℓ r : ℕ) :
    csdGrad threeSpecMatrix 0 2 threeSpecInit (4 * ℓ + r) =
      ((1 / 49 : ℝ) ^ ℓ) • csdGrad threeSpecMatrix 0 2 threeSpecInit r := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
      rw [show 4 * (ℓ + 1) + r = (4 * ℓ + r) + 4 by omega, threeSpec_csdGrad_add_four, ih,
        smul_smul, pow_succ']

private lemma threeSpec_stepsize_add_four (k : ℕ) :
    csdStepsize threeSpecMatrix 0 2 threeSpecInit (k + 4) =
      csdStepsize threeSpecMatrix 0 2 threeSpecInit k := by
  have hdiv : 2 * ((k + 4) / 2) = 2 * (k / 2) + 4 := by omega
  rw [csdStepsize_def, csdStepsize_def, hdiv, threeSpec_csdGrad_add_four,
    quadExactStepsize_smul (by norm_num)]

private lemma threeSpec_stepsize_four_mul_add (ℓ r : ℕ) :
    csdStepsize threeSpecMatrix 0 2 threeSpecInit (4 * ℓ + r) =
      csdStepsize threeSpecMatrix 0 2 threeSpecInit r := by
  induction ℓ with
  | zero => simp
  | succ ℓ ih =>
      rw [show 4 * (ℓ + 1) + r = (4 * ℓ + r) + 4 by omega, threeSpec_stepsize_add_four, ih]

/-! ### Projective period two, stepsize pattern, full support, and nonresonance -/

/-- At even-indexed cycles `4 * ℓ`, the normalized squared component weights equal
`threeSpecWeightMinus`. -/
theorem threeSpec_gradWeight_four_mul (ℓ : ℕ) :
    threeSpecGradWeight (csdGrad threeSpecMatrix 0 2 threeSpecInit (4 * ℓ)) =
      threeSpecWeightMinus := by
  have h := threeSpec_csdGrad_four_mul_add ℓ 0
  rw [add_zero, csdGrad_zero, threeSpec_grad_zero] at h
  rw [h, threeSpecGradWeight_smul (pow_ne_zero ℓ (by norm_num)), threeSpecGradWeight_init]

/-- At odd-indexed cycles `4 * ℓ + 2`, the normalized squared component weights equal
`threeSpecWeightPlus`. -/
theorem threeSpec_gradWeight_four_mul_add_two (ℓ : ℕ) :
    threeSpecGradWeight (csdGrad threeSpecMatrix 0 2 threeSpecInit (4 * ℓ + 2)) =
      threeSpecWeightPlus := by
  rw [threeSpec_csdGrad_four_mul_add ℓ 2,
    threeSpecGradWeight_smul (pow_ne_zero ℓ (by norm_num)), threeSpec_gradWeight_two]

/-- At cycle boundaries `4 * ℓ`, the exact steepest-descent stepsize is `threeSpecAlphaMinus`. -/
theorem threeSpec_exactStepsize_four_mul (ℓ : ℕ) :
    quadExactStepsize threeSpecMatrix (csdGrad threeSpecMatrix 0 2 threeSpecInit (4 * ℓ)) =
      threeSpecAlphaMinus := by
  have h := threeSpec_csdGrad_four_mul_add ℓ 0
  rw [add_zero] at h
  rw [h, quadExactStepsize_smul (pow_ne_zero ℓ (by norm_num)), threeSpec_exactStepsize_zero]

/-- At cycle boundaries `4 * ℓ + 2`, the exact steepest-descent stepsize is
`threeSpecAlphaPlus`. -/
theorem threeSpec_exactStepsize_four_mul_add_two (ℓ : ℕ) :
    quadExactStepsize threeSpecMatrix (csdGrad threeSpecMatrix 0 2 threeSpecInit (4 * ℓ + 2)) =
      threeSpecAlphaPlus := by
  rw [threeSpec_csdGrad_four_mul_add ℓ 2,
    quadExactStepsize_smul (pow_ne_zero ℓ (by norm_num)), threeSpec_exactStepsize_two]

/-- Applied CSD stepsize $\alpha_{4\ell} = \alpha_-$. -/
theorem threeSpec_stepsize_four_mul (ℓ : ℕ) :
    csdStepsize threeSpecMatrix 0 2 threeSpecInit (4 * ℓ) = threeSpecAlphaMinus := by
  simpa using (threeSpec_stepsize_four_mul_add ℓ 0).trans threeSpec_stepsize_zero

/-- Applied CSD stepsize $\alpha_{4\ell + 1} = \alpha_-$. -/
theorem threeSpec_stepsize_four_mul_add_one (ℓ : ℕ) :
    csdStepsize threeSpecMatrix 0 2 threeSpecInit (4 * ℓ + 1) = threeSpecAlphaMinus :=
  (threeSpec_stepsize_four_mul_add ℓ 1).trans threeSpec_stepsize_one

/-- Applied CSD stepsize $\alpha_{4\ell + 2} = \alpha_+$. -/
theorem threeSpec_stepsize_four_mul_add_two (ℓ : ℕ) :
    csdStepsize threeSpecMatrix 0 2 threeSpecInit (4 * ℓ + 2) = threeSpecAlphaPlus :=
  (threeSpec_stepsize_four_mul_add ℓ 2).trans threeSpec_stepsize_two

/-- Applied CSD stepsize $\alpha_{4\ell + 3} = \alpha_+$. -/
theorem threeSpec_stepsize_four_mul_add_three (ℓ : ℕ) :
    csdStepsize threeSpecMatrix 0 2 threeSpecInit (4 * ℓ + 3) = threeSpecAlphaPlus :=
  (threeSpec_stepsize_four_mul_add ℓ 3).trans threeSpec_stepsize_three

/-- Full spectral support: every coordinate of `csdGrad threeSpecMatrix 0 2 threeSpecInit k` is
nonzero at every iteration `k`. -/
theorem threeSpec_full_support (k : ℕ) (i : Fin 3) :
    (csdGrad threeSpecMatrix 0 2 threeSpecInit k).ofLp i ≠ 0 := by
  induction k with
  | zero =>
      rw [csdGrad_zero, threeSpec_grad_zero]
      exact (threeSpecGradInit_pos i).ne'
  | succ k ih =>
      rw [csdGrad_threeSpecMatrix_succ_ofLp]
      refine mul_ne_zero ?_ ih
      have hdiv : k = 4 * (k / 4) + k % 4 := (Nat.div_add_mod k 4).symm
      have hmod : k % 4 < 4 := Nat.mod_lt k (by norm_num)
      rw [hdiv, threeSpec_stepsize_four_mul_add]
      interval_cases (k % 4)
      · rw [threeSpec_stepsize_zero]; exact one_sub_alphaMinus_mul_ne_zero i
      · rw [threeSpec_stepsize_one]; exact one_sub_alphaMinus_mul_ne_zero i
      · rw [threeSpec_stepsize_two]; exact one_sub_alphaPlus_mul_ne_zero i
      · rw [threeSpec_stepsize_three]; exact one_sub_alphaPlus_mul_ne_zero i

/-- Nontermination of both gradient and error trajectories along the three-spectral CSD orbit. -/
theorem threeSpec_nonterminating (k : ℕ) :
    csdGrad threeSpecMatrix 0 2 threeSpecInit k ≠ 0 ∧
      csdError threeSpecMatrix 0 2 threeSpecInit k ≠ 0 := by
  have hg : csdGrad threeSpecMatrix 0 2 threeSpecInit k ≠ 0 := by
    intro h0
    have hc : (csdGrad threeSpecMatrix 0 2 threeSpecInit k).ofLp 0 = 0 := by rw [h0]; rfl
    exact threeSpec_full_support k 0 hc
  refine ⟨hg, fun he0 ↦ hg ?_⟩
  rw [csdGrad_eq_euclideanLin_csdError threeSpecMatrix_posDef, he0, map_zero]

/-- Nonresonance at every cycle boundary `2 * ℓ`: no recomputed steepest-descent stepsize
annihilates any spectral component. -/
theorem threeSpec_nonresonant_cycle (ℓ : ℕ) (i : Fin 3) :
    1 - threeSpecEigenval i *
      quadExactStepsize threeSpecMatrix
        (csdGrad threeSpecMatrix 0 2 threeSpecInit (2 * ℓ)) ≠ 0 := by
  rcases Nat.even_or_odd' ℓ with ⟨q, rfl | rfl⟩
  · rw [show 2 * (2 * q) = 4 * q by omega, threeSpec_exactStepsize_four_mul, mul_comm]
    exact one_sub_alphaMinus_mul_ne_zero i
  · rw [show 2 * (2 * q + 1) = 4 * q + 2 by omega, threeSpec_exactStepsize_four_mul_add_two,
      mul_comm]
    exact one_sub_alphaPlus_mul_ne_zero i

/-! ### Exact root-convergence factor $49^{-1/4} = 1 / \sqrt{7}$ and rate conclusions -/

/-- Real-power identity $(1 / 49)^{1/4} = 49^{-1/4}$. -/
theorem threeSpec_contraction_rpow_eq :
    (1 / 49 : ℝ) ^ (1 / (4 : ℝ)) = (49 : ℝ) ^ (-(1 / 4 : ℝ)) := by
  rw [one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num)]

/-- Algebraic simplification of the root-convergence factor $49^{-1/4} = 1 / \sqrt{7}$. -/
theorem threeSpec_root_factor_eq : (49 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / Real.sqrt 7 := by
  calc
    (49 : ℝ) ^ (-(1 / 4 : ℝ))
        = ((7 : ℝ) ^ (2 : ℝ)) ^ (-(1 / 4 : ℝ)) := by norm_num
    _ = (7 : ℝ) ^ ((2 : ℝ) * (-(1 / 4 : ℝ))) := by rw [← Real.rpow_mul (by norm_num)]
    _ = (7 : ℝ) ^ (-(1 / 2 : ℝ)) := by norm_num
    _ = ((7 : ℝ) ^ (1 / 2 : ℝ))⁻¹ := Real.rpow_neg (by norm_num) (1 / 2 : ℝ)
    _ = (Real.sqrt 7)⁻¹ := by rw [← Real.sqrt_eq_rpow]
    _ = 1 / Real.sqrt 7 := (one_div (Real.sqrt 7)).symm

/-- Exact $R$-linear convergence of `csdError threeSpecMatrix 0 2 threeSpecInit` to `0` with
root-convergence factor $49^{-1/4}$. -/
theorem threeSpec_convergesRLinearlyWithFactor :
    ConvergesRLinearlyWithFactor (csdError threeSpecMatrix 0 2 threeSpecInit) 0
      ((49 : ℝ) ^ (-(1 / 4 : ℝ))) := by
  have h := convergesRLinearlyWithFactor_zero_of_periodic_smul (m := 4) (q := (1 / 49 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) threeSpec_csdError_add_four
    (fun r _ ↦ (threeSpec_nonterminating r).2)
  rwa [Nat.cast_ofNat, threeSpec_contraction_rpow_eq] at h

/-- Exact $R$-linear convergence of `csdError threeSpecMatrix 0 2 threeSpecInit` to `0` with
root-convergence factor $1 / \sqrt{7}$. -/
theorem threeSpec_convergesRLinearlyWithFactor_inv_sqrt_seven :
    ConvergesRLinearlyWithFactor (csdError threeSpecMatrix 0 2 threeSpecInit) 0
      (1 / Real.sqrt 7) := by
  rw [← threeSpec_root_factor_eq]
  exact threeSpec_convergesRLinearlyWithFactor

/-- Failure of $R$-superlinear convergence for the error sequence
`csdError threeSpecMatrix 0 2 threeSpecInit`. -/
theorem threeSpec_not_convergesRSuperlinearlyTo :
    ¬ ConvergesRSuperlinearlyTo (csdError threeSpecMatrix 0 2 threeSpecInit) 0 :=
  threeSpec_convergesRLinearlyWithFactor.not_convergesRSuperlinearlyTo

/-- Exact $R$-linear convergence of `csdGrad threeSpecMatrix 0 2 threeSpecInit` to `0` with
root-convergence factor $49^{-1/4}$. -/
theorem threeSpec_grad_convergesRLinearlyWithFactor :
    ConvergesRLinearlyWithFactor (csdGrad threeSpecMatrix 0 2 threeSpecInit) 0
      ((49 : ℝ) ^ (-(1 / 4 : ℝ))) := by
  have h := convergesRLinearlyWithFactor_zero_of_periodic_smul (m := 4) (q := (1 / 49 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) threeSpec_csdGrad_add_four
    (fun r _ ↦ (threeSpec_nonterminating r).1)
  rwa [Nat.cast_ofNat, threeSpec_contraction_rpow_eq] at h

/-- Exact $R$-linear convergence of `csdGrad threeSpecMatrix 0 2 threeSpecInit` to `0` with
root-convergence factor $1 / \sqrt{7}$. -/
theorem threeSpec_grad_convergesRLinearlyWithFactor_inv_sqrt_seven :
    ConvergesRLinearlyWithFactor (csdGrad threeSpecMatrix 0 2 threeSpecInit) 0
      (1 / Real.sqrt 7) := by
  rw [← threeSpec_root_factor_eq]
  exact threeSpec_grad_convergesRLinearlyWithFactor

/-- Failure of $R$-superlinear convergence for the gradient sequence
`csdGrad threeSpecMatrix 0 2 threeSpecInit`. -/
theorem threeSpec_grad_not_convergesRSuperlinearlyTo :
    ¬ ConvergesRSuperlinearlyTo (csdGrad threeSpecMatrix 0 2 threeSpecInit) 0 :=
  threeSpec_grad_convergesRLinearlyWithFactor.not_convergesRSuperlinearlyTo

/-! ### Exclusion from two-dimensional balanced-zigzag orbits -/

/-- Consecutive cycle-boundary exact stepsizes along the three-spectral orbit are distinct,
distinguishing it from constant-stepsize balanced-zigzag orbits. -/
theorem threeSpec_cycle_stepsize_ne :
    quadExactStepsize threeSpecMatrix (csdGrad threeSpecMatrix 0 2 threeSpecInit 0) ≠
      quadExactStepsize threeSpecMatrix (csdGrad threeSpecMatrix 0 2 threeSpecInit 2) := by
  rw [threeSpec_exactStepsize_zero, threeSpec_exactStepsize_two]
  exact threeSpecAlphaMinus_ne_plus

private lemma eq_eigenval_of_eigenvector_coord_ne_zero {u : EuclideanSpace ℝ (Fin 3)} {a : ℝ}
    (hu : euclideanLin threeSpecMatrix u = a • u) {i : Fin 3} (hi : u.ofLp i ≠ 0) :
    threeSpecEigenval i = a := by
  have hcoord : (euclideanLin threeSpecMatrix u).ofLp i = (a • u).ofLp i :=
    congr_fun (congr_arg WithLp.ofLp hu) i
  rw [threeSpecMatrix_def, euclideanLin_diagonal, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul] at hcoord
  have hsub : (threeSpecEigenval i - a) * u.ofLp i = 0 := by linear_combination hcoord
  exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_right hi)

/-- No gradient iterate `csdGrad threeSpecMatrix 0 2 threeSpecInit k` lies in the linear span of
any two eigenvectors of `threeSpecMatrix`. -/
theorem threeSpec_csdGrad_not_in_two_eigenvector_span (k : ℕ) :
    ¬ ∃ (u v : EuclideanSpace ℝ (Fin 3)) (a b s τ : ℝ),
      euclideanLin threeSpecMatrix u = a • u ∧
        euclideanLin threeSpecMatrix v = b • v ∧
        csdGrad threeSpecMatrix 0 2 threeSpecInit k = s • u + τ • v := by
  rintro ⟨u, v, a, b, s, τ, hu, hv, hg⟩
  have heig : ∀ i : Fin 3, threeSpecEigenval i = a ∨ threeSpecEigenval i = b := by
    intro i
    have hgi : (csdGrad threeSpecMatrix 0 2 threeSpecInit k).ofLp i ≠ 0 :=
      threeSpec_full_support k i
    rw [hg, WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      Pi.smul_apply, smul_eq_mul, smul_eq_mul] at hgi
    by_cases hui : u.ofLp i = 0
    · have hvi : v.ofLp i ≠ 0 := by
        intro hvi0
        apply hgi
        simp [hui, hvi0]
      exact Or.inr (eq_eigenval_of_eigenvector_coord_ne_zero hv hvi)
    · exact Or.inl (eq_eigenval_of_eigenvector_coord_ne_zero hu hui)
  have h0 := heig 0
  have h1 := heig 1
  have h2 := heig 2
  simp only [threeSpecEigenval_zero, threeSpecEigenval_one, threeSpecEigenval_two] at h0 h1 h2
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith

/-- The initial gradient `threeSpecGradInit` does not lie in the linear span of any two
eigenvectors of `threeSpecMatrix`. -/
theorem threeSpecGradInit_not_in_two_eigenvector_span :
    ¬ ∃ (u v : EuclideanSpace ℝ (Fin 3)) (a b s τ : ℝ),
      euclideanLin threeSpecMatrix u = a • u ∧
        euclideanLin threeSpecMatrix v = b • v ∧
        threeSpecGradInit = s • u + τ • v := by
  have h := threeSpec_csdGrad_not_in_two_eigenvector_span 0
  rwa [csdGrad_zero, threeSpec_grad_zero] at h

/-! ### Complete packaged counterexample theorem and standalone threshold refutation -/

/-- Complete three-spectral full-support period-two counterexample on $\mathbb{R}^3$ with cycle
length $m = 2$: the CSD trajectory is nonterminating, full-support, and nonresonant; its
cycle-boundary normalized squared weights alternate between two distinct interior simplex points
with alternating stepsizes $\alpha_-, \alpha_-, \alpha_+, \alpha_+, \dots$; every four updates
contract the gradient and error by $1 / 49$; the trajectory converges $R$-linearly with root
factor $49^{-1/4} = 1 / \sqrt{7}$ and fails $R$-superlinear convergence; and it is not a
two-dimensional balanced-zigzag orbit. -/
theorem thm_three_spectrum :
    threeSpecMatrix.PosDef ∧
      quadGrad threeSpecMatrix 0 threeSpecInit = threeSpecGradInit ∧
      threeSpecInit = euclideanLin threeSpecMatrix⁻¹ threeSpecGradInit ∧
      (∀ k : ℕ,
        csdGrad threeSpecMatrix 0 2 threeSpecInit k ≠ 0 ∧
          csdError threeSpecMatrix 0 2 threeSpecInit k ≠ 0) ∧
      (∀ (k : ℕ) (i : Fin 3), (csdGrad threeSpecMatrix 0 2 threeSpecInit k).ofLp i ≠ 0) ∧
      (∀ i : Fin 3,
        threeSpecMuMinus ≠ threeSpecEigenval i ∧ threeSpecMuPlus ≠ threeSpecEigenval i) ∧
      (∀ (ℓ : ℕ) (i : Fin 3),
        1 - threeSpecEigenval i *
          quadExactStepsize threeSpecMatrix
            (csdGrad threeSpecMatrix 0 2 threeSpecInit (2 * ℓ)) ≠ 0) ∧
      (∀ i : Fin 3, 0 < threeSpecWeightMinus i) ∧
      ∑ i : Fin 3, threeSpecWeightMinus i = 1 ∧
      (∀ i : Fin 3, 0 < threeSpecWeightPlus i) ∧
      ∑ i : Fin 3, threeSpecWeightPlus i = 1 ∧
      threeSpecWeightMinus ≠ threeSpecWeightPlus ∧
      (∀ ℓ : ℕ,
        threeSpecGradWeight (csdGrad threeSpecMatrix 0 2 threeSpecInit (4 * ℓ)) =
          threeSpecWeightMinus ∧
        threeSpecGradWeight (csdGrad threeSpecMatrix 0 2 threeSpecInit (4 * ℓ + 2)) =
          threeSpecWeightPlus) ∧
      threeSpecAlphaMinus ≠ threeSpecAlphaPlus ∧
      (∀ ℓ : ℕ,
        csdStepsize threeSpecMatrix 0 2 threeSpecInit (4 * ℓ) = threeSpecAlphaMinus ∧
        csdStepsize threeSpecMatrix 0 2 threeSpecInit (4 * ℓ + 1) = threeSpecAlphaMinus ∧
        csdStepsize threeSpecMatrix 0 2 threeSpecInit (4 * ℓ + 2) = threeSpecAlphaPlus ∧
        csdStepsize threeSpecMatrix 0 2 threeSpecInit (4 * ℓ + 3) = threeSpecAlphaPlus) ∧
      (∀ k : ℕ,
        csdGrad threeSpecMatrix 0 2 threeSpecInit (k + 4) =
          (1 / 49 : ℝ) • csdGrad threeSpecMatrix 0 2 threeSpecInit k ∧
        csdError threeSpecMatrix 0 2 threeSpecInit (k + 4) =
          (1 / 49 : ℝ) • csdError threeSpecMatrix 0 2 threeSpecInit k) ∧
      (49 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / Real.sqrt 7 ∧
      ConvergesRLinearlyWithFactor (csdError threeSpecMatrix 0 2 threeSpecInit) 0
        ((49 : ℝ) ^ (-(1 / 4 : ℝ))) ∧
      ¬ ConvergesRSuperlinearlyTo (csdError threeSpecMatrix 0 2 threeSpecInit) 0 ∧
      quadExactStepsize threeSpecMatrix (csdGrad threeSpecMatrix 0 2 threeSpecInit 0) ≠
        quadExactStepsize threeSpecMatrix (csdGrad threeSpecMatrix 0 2 threeSpecInit 2) ∧
      ¬ ∃ (u v : EuclideanSpace ℝ (Fin 3)) (a b s τ : ℝ),
        euclideanLin threeSpecMatrix u = a • u ∧
          euclideanLin threeSpecMatrix v = b • v ∧
          threeSpecGradInit = s • u + τ • v :=
  ⟨threeSpecMatrix_posDef,
    threeSpec_grad_zero,
    threeSpecInit_eq_inv_gradInit,
    threeSpec_nonterminating,
    threeSpec_full_support,
    threeSpec_nonresonant_eigenval,
    threeSpec_nonresonant_cycle,
    threeSpecWeightMinus_pos,
    threeSpecWeightMinus_sum,
    threeSpecWeightPlus_pos,
    threeSpecWeightPlus_sum,
    threeSpecWeightMinus_ne_plus,
    fun ℓ ↦ ⟨threeSpec_gradWeight_four_mul ℓ, threeSpec_gradWeight_four_mul_add_two ℓ⟩,
    threeSpecAlphaMinus_ne_plus,
    fun ℓ ↦ ⟨threeSpec_stepsize_four_mul ℓ, threeSpec_stepsize_four_mul_add_one ℓ,
      threeSpec_stepsize_four_mul_add_two ℓ, threeSpec_stepsize_four_mul_add_three ℓ⟩,
    fun k ↦ ⟨threeSpec_csdGrad_add_four k, threeSpec_csdError_add_four k⟩,
    threeSpec_root_factor_eq,
    threeSpec_convergesRLinearlyWithFactor,
    threeSpec_not_convergesRSuperlinearlyTo,
    threeSpec_cycle_stepsize_ne,
    threeSpecGradInit_not_in_two_eigenvector_span⟩

/-- Standalone three-dimensional threshold counterexample: at $n = 3$ and $m = 2$, the threshold
inequality $\lceil (3 + 1) / 2 \rceil \le 2$ holds, yet there exist a positive-definite Hessian
$A$, linear term $c$, and initial iterate $x_0$ for which cyclic steepest descent does not converge
$R$-superlinearly. -/
theorem threeSpec_disproves_threshold_three_two :
    ∃ (A : Matrix (Fin 3) (Fin 3) ℝ) (c x₀ : EuclideanSpace ℝ (Fin 3)),
      A.PosDef ∧
        Nat.ceil (((3 : ℝ) + 1) / 2) ≤ 2 ∧
        ¬ ConvergesRSuperlinearlyTo (csdError A c 2 x₀) 0 :=
  ⟨threeSpecMatrix, 0, threeSpecInit, threeSpecMatrix_posDef, threeSpec_threshold,
    threeSpec_not_convergesRSuperlinearlyTo⟩

end Optimization
