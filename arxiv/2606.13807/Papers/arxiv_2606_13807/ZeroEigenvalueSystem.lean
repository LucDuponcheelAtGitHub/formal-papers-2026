module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juliane Rosemeier, Rupert Klein, "A
   WKB-related time-stepping scheme for differential equations describing oscillatory systems",
   arXiv:2606.13807, https://arxiv.org/abs/2606.13807. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2606_13807.WeaklyNonlinear

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# System 1: Problem with Zero Eigenvalue

This module formalizes the three-dimensional oscillatory test problem with a zero eigenvalue from
Section 3.1 and Appendix B of Rosemeier and Klein
(`arXiv:2606.13807`), under standard Lean axioms.

## Main declarations

* `zeroEigLinearMatrix`, `zeroEigNonlinearField`, `zeroEigSystem`,
  `neg_e3_cross_eq_zeroEigLinearMatrix_mulVec`, `weaklyNonlinearField_zeroEigSystem_apply`,
  `weaklyNonlinearField_zeroEigSystem_zero`: matrix-vector and cross-product formulations of the
  zero-eigenvalue system and equilibrium at `0`.
* `zeroEigVec0`, `zeroEigVec1`, `conjEuclid_zeroEigVec1`, `zeroEigLinearMatrix_mulVec_zeroEigVec0`,
  `zeroEigLinearMatrix_mulVec_zeroEigVec1`, `zeroEigLinearMatrix_mulVec_conjZeroEigVec1`,
  `isLinearOscillatorySol_zeroEigSystem`: spectral data (`0`, `I`, `-I`) and linear superposition.
* `zeroEigLyapunov`, `IsForwardWeaklyNonlinearSol`, `hasDerivWithinAt_zeroEigLyapunov`,
  `hasDerivAt_zeroEigLyapunov`, `hasDerivAt_zeroEigLyapunov_nonpos`,
  `derivWithin_zeroEigLyapunov_nonpos`, `not_isWeaklyNonlinearSol_of_pos_of_ne_zero`,
  `zeroEigLyapunov_eq_closedForm`, `lyapunov_stable_zeroEigSystem`,
  `tendsto_zero_of_isZeroEigSol`: Lyapunov dissipation `-lam * ‖y‖ ^ 4`, nonpositivity on `ℝ` and
  `[0, ∞)`, backward blow-up for `lam > 0`, closed-form forward decay on `[0, ∞)`, Lyapunov
  stability, and convergence to `0`.
* `zeroEigAnsatz`, `zeroEigAnsatz_eq_complexModal`, `zeroEigAnsatz_eq_wkbModalAnsatz`,
  `exists_zeroEigAnsatz_eq`, `exists_zeroEigAnsatz_trajectory`, `norm_sq_zeroEigAnsatz`,
  `amplitude_recover_zeroEigAnsatz`, `tan_phase_recover_zeroEigAnsatz`: amplitude-phase
  coordinates, complex eigenmode & `wkbModalAnsatz` bridges, polar coordinate surjectivity, and
  amplitude/tangent recovery.
* `IsZeroEigSlowSystem`, `IsForwardZeroEigSlowSystem`,
  `isWeaklyNonlinearSol_zeroEigAnsatz_of_slowSystem`, `isWeaklyNonlinearSol_zeroEigAnsatz_iff`,
  `isForwardWeaklyNonlinearSol_zeroEigAnsatz_of_slowSystem`,
  `isForwardWeaklyNonlinearSol_zeroEigAnsatz_iff`, `amplitude_ratio_const_of_slowSystem`,
  `amplitude_ratio_const_of_forwardSlowSystem`, `log_amplitude_diff_const_of_forwardSlowSystem`,
  `amplitude_eq_mul_exp_of_forwardSlowSystem`: equivalence with the reduced slow ODE system for
  `eps ≠ 0` and constancy of the amplitude ratio `a1 / a0`.
* `zeroEigBenchmarkSol`, `zeroEigBenchmarkSol_init`,
  `isForwardWeaklyNonlinearSol_zeroEigBenchmarkSol`, `isForwardZeroEigSlowSystem_benchmark`,
  `zeroEigBenchmarkSol_lyapunov`, `zeroEigBenchmarkSol_paper_params`: closed-form benchmark
  trajectory from `(√2/2, 0, √2/2)`.

## Source correspondence

* Section 3.1 (`eqs. (7)–(8)`, spectral data): `zeroEigSystem`,
  `neg_e3_cross_eq_zeroEigLinearMatrix_mulVec`, `weaklyNonlinearField_zeroEigSystem_apply`,
  `zeroEigVec0`, `zeroEigVec1`, `zeroEigLinearMatrix_mulVec_zeroEigVec0`,
  `zeroEigLinearMatrix_mulVec_zeroEigVec1`, `zeroEigLinearMatrix_mulVec_conjZeroEigVec1`.
* Section 3.1 (`eq. (9)`) & Appendix B.1: `zeroEigLyapunov`, `hasDerivAt_zeroEigLyapunov`,
  `hasDerivAt_zeroEigLyapunov_nonpos`, `derivWithin_zeroEigLyapunov_nonpos`,
  `zeroEigLyapunov_eq_closedForm`, `lyapunov_stable_zeroEigSystem`, `tendsto_zero_of_isZeroEigSol`.
* Section 3.1.1 (`eqs. (10)–(11)`) & Appendix B.2–B.3 (`eqs. (41)–(55)`): `zeroEigAnsatz`,
  `zeroEigAnsatz_eq_complexModal`, `zeroEigAnsatz_eq_wkbModalAnsatz`, `exists_zeroEigAnsatz_eq`,
  `exists_zeroEigAnsatz_trajectory`, `norm_sq_zeroEigAnsatz`,
  `amplitude_recover_zeroEigAnsatz`, `tan_phase_recover_zeroEigAnsatz`.
* Section 3.1.2 (`eqs. (12)–(15)`) & Appendix B.2, B.4 (`eqs. (45)–(52)`, `(56)–(59)`):
  `IsZeroEigSlowSystem`, `IsForwardZeroEigSlowSystem`,
  `isWeaklyNonlinearSol_zeroEigAnsatz_of_slowSystem`, `isWeaklyNonlinearSol_zeroEigAnsatz_iff`,
  `isForwardWeaklyNonlinearSol_zeroEigAnsatz_of_slowSystem`,
  `isForwardWeaklyNonlinearSol_zeroEigAnsatz_iff`, `amplitude_ratio_const_of_slowSystem`,
  `amplitude_ratio_const_of_forwardSlowSystem`, `log_amplitude_diff_const_of_forwardSlowSystem`,
  `amplitude_eq_mul_exp_of_forwardSlowSystem`.
* Figures 2–3 benchmark initial-value problem: `zeroEigBenchmarkSol`, `zeroEigBenchmarkSol_init`,
  `isForwardWeaklyNonlinearSol_zeroEigBenchmarkSol`, `zeroEigBenchmarkSol_paper_params`.

## Formalization Notes

Three minor sign and exponent discrepancies in `main.tex`
(`arXiv:2606.13807`) are corrected in the formalization and witnessed by counterexamples:
1. In Section 3.1 (lines 306–308), the eigenvectors for eigenvalues `i` and `-i` are swapped;
   direct matrix multiplication gives `L *ᵥ (1, I, 0) = I • (1, I, 0)` and
   `L *ᵥ (1, -I, 0) = (-I) • (1, -I, 0)` (`zeroEigLinearMatrix_mulVec_conj_ne_I`).
2. In Section 3.1.1 (eq. (11)) and Appendix B.2 (eq. (41)), the second component of the modal
   superposition is written `+√2 a1(t) sin(t/eps + psi1(t))`, which corresponds to the opposite
   rotation sense and yields `psi1' = -2/eps` rather than `psi1' = 0`; using the true `I`-mode
   `(1, I, 0) / √2` produces `-√2 a1(t) sin(t/eps + psi1(t))` and `psi1' = 0`
   (`not_isWeaklyNonlinearSol_plusSin_counterexample`).
3. In Section 3.1.2 (eqs. (12) and (14)), the nonlinear factor is written `2 a1^2 + a0` instead of
   `2 a1^2 + a0^2` (Appendix B.2 eqs. (45)–(46), (50)–(52) state `2 a1^2 + a0^2`; see
   `zeroEig_erratum_exponent_counterexample`).

Additionally, because the cubic damping term `-lam * ‖y‖^2 • y` with `lam > 0` induces finite-time
backward blow-up at `t = -1 / (2 * lam * ‖y 0‖^2) < 0` for any `y 0 ≠ 0`
(`not_isWeaklyNonlinearSol_of_pos_of_ne_zero`), non-trivial trajectories for `lam > 0` exist forward
in time on `[0, ∞)` (`IsForwardWeaklyNonlinearSol` and `IsForwardZeroEigSlowSystem`), whereas
global solutions on all of `ℝ` exist for `lam ≤ 0` and for the zero equilibrium.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2606_13807

private theorem norm_sq_euclid3 (y : EuclideanSpace ℝ (Fin 3)) :
    ‖y‖ ^ 2 = y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]

/-! ### System Definition and Cross-Product Equivalence -/

/-- Skew-symmetric `3 × 3` linear operator matrix for the zero-eigenvalue oscillatory system. -/
@[expose]
def zeroEigLinearMatrix : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; -1, 0, 0; 0, 0, 0]

/-- Definitional equation for `zeroEigLinearMatrix`. -/
theorem zeroEigLinearMatrix_def : zeroEigLinearMatrix = !![0, 1, 0; -1, 0, 0; 0, 0, 0] := rfl

/-- Skew-symmetry of `zeroEigLinearMatrix`. -/
@[simp, grind =]
theorem zeroEigLinearMatrix_skew : zeroEigLinearMatrixᵀ = -zeroEigLinearMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [zeroEigLinearMatrix]

/-- Cubic isotropic damping nonlinearity `y ↦ -(lam * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) • y`. -/
@[expose]
def zeroEigNonlinearField (lam : ℝ) (y : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  -(lam * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) • y

/-- Definitional equation for `zeroEigNonlinearField`. -/
theorem zeroEigNonlinearField_def (lam : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    zeroEigNonlinearField lam y = -(lam * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) • y := rfl

/-- Coordinate-wise evaluation of `zeroEigNonlinearField`. -/
@[simp, grind =]
theorem zeroEigNonlinearField_apply (lam : ℝ) (y : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    zeroEigNonlinearField lam y i = -(lam * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) * y i := rfl

/-- Norm-squared form of `zeroEigNonlinearField`. -/
theorem zeroEigNonlinearField_eq_norm_sq (lam : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    zeroEigNonlinearField lam y = -(lam * ‖y‖ ^ 2) • y := by
  rw [zeroEigNonlinearField_def, norm_sq_euclid3]

/-- Weakly nonlinear oscillatory system with a zero eigenvalue and cubic isotropic damping. -/
@[expose]
def zeroEigSystem (lam : ℝ) : WeaklyNonlinearSystem 3 where
  L := zeroEigLinearMatrix
  skew_L := zeroEigLinearMatrix_skew
  N := zeroEigNonlinearField lam

/-- Definitional equation for `zeroEigSystem`. -/
theorem zeroEigSystem_def (lam : ℝ) : zeroEigSystem lam =
    ⟨zeroEigLinearMatrix, zeroEigLinearMatrix_skew, zeroEigNonlinearField lam⟩ := rfl

/-- Linear operator projection of `zeroEigSystem`. -/
@[simp, grind =]
theorem zeroEigSystem_L (lam : ℝ) : (zeroEigSystem lam).L = zeroEigLinearMatrix := rfl

/-- Nonlinearity projection of `zeroEigSystem`. -/
@[simp, grind =]
theorem zeroEigSystem_N (lam : ℝ) : (zeroEigSystem lam).N = zeroEigNonlinearField lam := rfl

private theorem weaklyNonlinearField_zeroEigSystem_coords (lam eps : ℝ)
    (y : EuclideanSpace ℝ (Fin 3)) :
    weaklyNonlinearField (zeroEigSystem lam) eps y 0 =
      (1 / eps) * y 1 - lam * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * y 0 ∧
    weaklyNonlinearField (zeroEigSystem lam) eps y 1 =
      -(1 / eps) * y 0 - lam * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * y 1 ∧
    weaklyNonlinearField (zeroEigSystem lam) eps y 2 =
      -lam * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) * y 2 := by
  simp only [weaklyNonlinearField_apply, zeroEigSystem_L, zeroEigSystem_N,
    zeroEigNonlinearField_apply, Matrix.mulVec, dotProduct, zeroEigLinearMatrix,
    Fin.sum_univ_three]
  refine ⟨by simp; ring, by simp; ring, by simp⟩

/-- Equivalence between `-crossProduct ![0, 0, 1] y` and `zeroEigLinearMatrix *ᵥ y`. -/
theorem neg_e3_cross_eq_zeroEigLinearMatrix_mulVec (y : EuclideanSpace ℝ (Fin 3)) :
    -crossProduct ![0, 0, 1] y = zeroEigLinearMatrix *ᵥ y := by
  ext i; fin_cases i <;>
    simp [cross_apply, zeroEigLinearMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Full vector field identity equating the matrix-vector and cross-product formulations. -/
theorem weaklyNonlinearField_zeroEigSystem_apply (lam eps : ℝ) (y : EuclideanSpace ℝ (Fin 3)) :
    weaklyNonlinearField (zeroEigSystem lam) eps y =
      -(1 / eps) • toEuclid (crossProduct ![0, 0, 1] y) - (lam * ‖y‖ ^ 2) • y := by
  ext i
  rw [weaklyNonlinearField_apply, zeroEigSystem_L, zeroEigSystem_N,
    ← neg_e3_cross_eq_zeroEigLinearMatrix_mulVec, zeroEigNonlinearField_eq_norm_sq]
  simp [sub_eq_add_neg]

/-- The origin `0` is an equilibrium point of `zeroEigSystem`. -/
@[simp, grind =]
theorem weaklyNonlinearField_zeroEigSystem_zero (lam eps : ℝ) :
    weaklyNonlinearField (zeroEigSystem lam) eps 0 = 0 := by
  ext i; fin_cases i <;> simp [weaklyNonlinearField_apply, Matrix.mulVec, dotProduct]

/-! ### Spectral Decomposition and Linear Modal Superposition -/

/-- Complex eigenvector `(0, 0, 1)` for the zero eigenvalue of `zeroEigLinearMatrix`. -/
@[expose]
def zeroEigVec0 : EuclideanSpace ℂ (Fin 3) := toEuclid ![0, 0, 1]

/-- Definitional equation for `zeroEigVec0`. -/
theorem zeroEigVec0_def : zeroEigVec0 = toEuclid ![0, 0, 1] := rfl

/-- Coordinate-wise evaluation of `zeroEigVec0`. -/
@[simp, grind =]
theorem zeroEigVec0_apply (i : Fin 3) : zeroEigVec0 i = (![0, 0, 1] : Fin 3 → ℂ) i := rfl

/-- Complex eigenvector `(1 / √2) • (1, I, 0)` corresponding to eigenvalue `I`. -/
@[expose]
def zeroEigVec1 : EuclideanSpace ℂ (Fin 3) :=
  toEuclid ![(1 : ℂ) / Real.sqrt 2, Complex.I / Real.sqrt 2, 0]

/-- Definitional equation for `zeroEigVec1`. -/
theorem zeroEigVec1_def :
    zeroEigVec1 = toEuclid ![(1 : ℂ) / Real.sqrt 2, Complex.I / Real.sqrt 2, 0] := rfl

/-- Coordinate-wise evaluation of `zeroEigVec1`. -/
@[simp, grind =]
theorem zeroEigVec1_apply (i : Fin 3) :
    zeroEigVec1 i = (![(1 : ℂ) / Real.sqrt 2, Complex.I / Real.sqrt 2, 0] : Fin 3 → ℂ) i := rfl

/-- Explicit coordinates of the conjugate eigenvector `conjEuclid zeroEigVec1`. -/
theorem conjEuclid_zeroEigVec1 :
    conjEuclid zeroEigVec1 =
      toEuclid ![(1 : ℂ) / Real.sqrt 2, -Complex.I / Real.sqrt 2, 0] := by
  ext i; rw [conjEuclid_apply, zeroEigVec1_def]; fin_cases i <;> simp [neg_div]

/-- `zeroEigVec0` lies in the kernel of `zeroEigLinearMatrix`. -/
theorem zeroEigLinearMatrix_mulVec_zeroEigVec0 :
    zeroEigLinearMatrix.map (algebraMap ℝ ℂ) *ᵥ zeroEigVec0 = 0 := by
  ext i; fin_cases i <;> simp [zeroEigLinearMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- `zeroEigVec1` is an eigenvector of `zeroEigLinearMatrix` with eigenvalue `I`. -/
theorem zeroEigLinearMatrix_mulVec_zeroEigVec1 :
    zeroEigLinearMatrix.map (algebraMap ℝ ℂ) *ᵥ zeroEigVec1 =
      Complex.I • (zeroEigVec1 : Fin 3 → ℂ) := by
  ext i; fin_cases i <;>
    simp [zeroEigLinearMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three, div_eq_mul_inv,
      ← mul_assoc, Complex.I_mul_I]

/-- `conjEuclid zeroEigVec1` is an eigenvector of `zeroEigLinearMatrix` with eigenvalue `-I`. -/
theorem zeroEigLinearMatrix_mulVec_conjZeroEigVec1 :
    zeroEigLinearMatrix.map (algebraMap ℝ ℂ) *ᵥ conjEuclid zeroEigVec1 =
      (-Complex.I) • (conjEuclid zeroEigVec1 : Fin 3 → ℂ) := by
  ext i; rw [conjEuclid_zeroEigVec1]; fin_cases i <;>
    simp [zeroEigLinearMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three,
      div_eq_mul_inv, mul_neg, neg_mul, neg_neg, ← mul_assoc, Complex.I_mul_I]

/-- Erratum counterexample for the swapped eigenvectors in Section 3.1: `(1, -I, 0) / √2` is an
eigenvector of `zeroEigLinearMatrix` with eigenvalue `-I`, not `I`. -/
theorem zeroEigLinearMatrix_mulVec_conj_ne_I :
    zeroEigLinearMatrix.map (algebraMap ℝ ℂ) *ᵥ conjEuclid zeroEigVec1 ≠
      Complex.I • (conjEuclid zeroEigVec1 : Fin 3 → ℂ) := by
  rw [zeroEigLinearMatrix_mulVec_conjZeroEigVec1]
  intro h
  have h0 : -(Complex.I * (Real.sqrt 2 : ℂ)⁻¹) = Complex.I * (Real.sqrt 2 : ℂ)⁻¹ := by
    simpa [conjEuclid_zeroEigVec1] using congrFun h 0
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hprod : (2 : ℂ) * Complex.I * (Real.sqrt 2 : ℂ)⁻¹ = 0 := by linear_combination -h0
  simp [hsqrt2, Complex.I_ne_zero] at hprod

/-- Real linear modal superposition solves the unperturbed `zeroEigSystem 0` for all `eps ≠ 0`. -/
theorem isLinearOscillatorySol_zeroEigSystem (a0 a1 psi1 : ℝ) {eps : ℝ} (heps : eps ≠ 0) :
    IsLinearOscillatorySol (zeroEigSystem 0) eps
      (realLinearModalSuperposition a0 (toEuclid ![0, 0, 1]) ![1] ![a1] ![psi1]
        ![zeroEigVec1] eps) := by
  refine isLinearOscillatorySol_realLinearModalSuperposition (zeroEigSystem 0)
    a0 (toEuclid ![0, 0, 1]) ![1] ![a1] ![psi1] ![zeroEigVec1] ?_ (fun j => ?_) heps
  · ext i; fin_cases i <;> simp [zeroEigLinearMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · fin_cases j
    simp only [zeroEigSystem_L, Matrix.cons_val_fin_one, zeroEigLinearMatrix_mulVec_zeroEigVec1]
    ext i; simp

/-! ### Lyapunov Stability and Global Asymptotic Convergence -/

/-- Quadratic Lyapunov function `V(y) = (1 / 2) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)` for the
zero-eigenvalue system. -/
@[expose]
def zeroEigLyapunov (y : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)

/-- Definitional equation for `zeroEigLyapunov`. -/
theorem zeroEigLyapunov_def (y : EuclideanSpace ℝ (Fin 3)) :
    zeroEigLyapunov y = (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := rfl

/-- Evaluation of `zeroEigLyapunov`. -/
@[simp, grind =]
theorem zeroEigLyapunov_apply (y : EuclideanSpace ℝ (Fin 3)) :
    zeroEigLyapunov y = (1 / 2 : ℝ) * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) := rfl

/-- Relationship `zeroEigLyapunov y = (1 / 2) * ‖y‖ ^ 2`. -/
theorem zeroEigLyapunov_eq_half_norm_sq (y : EuclideanSpace ℝ (Fin 3)) :
    zeroEigLyapunov y = (1 / 2 : ℝ) * ‖y‖ ^ 2 := by rw [zeroEigLyapunov_def, norm_sq_euclid3]

/-- Vanishing of `zeroEigLyapunov` at the origin. -/
theorem zeroEigLyapunov_zero : zeroEigLyapunov 0 = 0 := by simp [zeroEigLyapunov]

/-- Strict positivity of `zeroEigLyapunov` away from the origin. -/
theorem zeroEigLyapunov_pos_of_ne_zero {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ 0) :
    0 < zeroEigLyapunov y := by
  rw [zeroEigLyapunov_eq_half_norm_sq]; have hnorm : 0 < ‖y‖ := norm_pos_iff.mpr hy; positivity

/-- Predicate expressing that `y` solves a weakly nonlinear oscillatory system forward in time on
`[0, ∞)` with right-hand derivative at every `t ≥ 0`. -/
@[expose]
def IsForwardWeaklyNonlinearSol {n : ℕ} (sys : WeaklyNonlinearSystem n) (eps : ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y (weaklyNonlinearField sys eps (y t)) (Set.Ici 0) t

/-- Definitional characterization of `IsForwardWeaklyNonlinearSol`. -/
theorem isForwardWeaklyNonlinearSol_def {n : ℕ} (sys : WeaklyNonlinearSystem n) (eps : ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) : IsForwardWeaklyNonlinearSol sys eps y ↔
    ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y (weaklyNonlinearField sys eps (y t)) (Set.Ici 0) t :=
  by rfl

/-- Characterization of `IsForwardWeaklyNonlinearSol` via pointwise derivatives on `[0, ∞)`. -/
@[simp, grind =]
theorem isForwardWeaklyNonlinearSol_iff {n : ℕ} (sys : WeaklyNonlinearSystem n) (eps : ℝ)
    (y : ℝ → EuclideanSpace ℝ (Fin n)) : IsForwardWeaklyNonlinearSol sys eps y ↔
    ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt y (weaklyNonlinearField sys eps (y t)) (Set.Ici 0) t :=
  by rfl

private theorem hasDerivWithinAt_euclid_iff {n : ℕ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {y' : EuclideanSpace ℝ (Fin n)} {s : Set ℝ} {t : ℝ} :
    HasDerivWithinAt y y' s t ↔ ∀ i : Fin n, HasDerivWithinAt (fun u => y u i) (y' i) s t := by
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_piLp]
  refine forall_congr' fun i => ?_
  rw [hasDerivWithinAt_iff_hasFDerivWithinAt,
    show PiLp.proj (p := 2) (fun _ : Fin n => ℝ) (𝕜 := ℝ) i ∘L
        ContinuousLinearMap.toSpanSingleton ℝ y' =
      ContinuousLinearMap.toSpanSingleton ℝ (y' i) from ContinuousLinearMap.ext fun _ => rfl]

private theorem hasDerivAt_euclid_iff {n : ℕ}
    {y : ℝ → EuclideanSpace ℝ (Fin n)} {y' : EuclideanSpace ℝ (Fin n)} {t : ℝ} :
    HasDerivAt y y' t ↔ ∀ i : Fin n, HasDerivAt (fun u => y u i) (y' i) t := by
  simpa only [hasDerivWithinAt_univ] using
    (hasDerivWithinAt_euclid_iff (y := y) (y' := y') (s := Set.univ) (t := t))

private theorem is_const_on_Ici_of_hasDerivWithinAt_eq_zero {f : ℝ → ℝ}
    (hf : ∀ t : ℝ, 0 ≤ t → HasDerivWithinAt f 0 (Set.Ici 0) t)
    {t t₀ : ℝ} (ht : 0 ≤ t) (ht₀ : 0 ≤ t₀) : f t = f t₀ := by
  have hcont : ContinuousOn f (Set.Ici 0) := fun x hx => (hf x hx).continuousWithinAt
  have hmono : MonotoneOn f (Set.Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
    hcont (fun x hx => (hf x (interior_subset hx)).mono interior_subset) (fun _ _ => le_rfl)
  have hanti : AntitoneOn f (Set.Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    hcont (fun x hx => (hf x (interior_subset hx)).mono interior_subset) (fun _ _ => le_rfl)
  rcases le_total t t₀ with hle | hle
  · exact le_antisymm (hmono ht ht₀ hle) (hanti ht ht₀ hle)
  · exact le_antisymm (hanti ht₀ ht hle) (hmono ht₀ ht hle)

private theorem norm_pow_four_eq_four_sq_lyapunov (y : EuclideanSpace ℝ (Fin 3)) :
    ‖y‖ ^ 4 = 4 * zeroEigLyapunov y ^ 2 := by
  have hsq : ‖y‖ ^ 2 = 2 * zeroEigLyapunov y := by linarith [zeroEigLyapunov_eq_half_norm_sq y]
  calc ‖y‖ ^ 4 = (‖y‖ ^ 2) ^ 2 := by ring
    _ = (2 * zeroEigLyapunov y) ^ 2 := by rw [hsq]
    _ = 4 * zeroEigLyapunov y ^ 2 := by ring

/-- Along any solution segment of `zeroEigSystem lam`, the Lyapunov function `zeroEigLyapunov`
satisfies `V'(t) = -lam * ‖y t‖ ^ 4`. -/
theorem hasDerivWithinAt_zeroEigLyapunov {lam eps : ℝ}
    {y : ℝ → EuclideanSpace ℝ (Fin 3)} {s : Set ℝ} {t : ℝ}
    (hy : HasDerivWithinAt y (weaklyNonlinearField (zeroEigSystem lam) eps (y t)) s t) :
    HasDerivWithinAt (fun u => zeroEigLyapunov (y u)) (-lam * ‖y t‖ ^ 4) s t := by
  have hc := hasDerivWithinAt_euclid_iff.mp hy
  have hsum : HasDerivWithinAt (fun u => zeroEigLyapunov (y u))
      ((1 / 2 : ℝ) * (2 * y t 0 ^ (2 - 1) * weaklyNonlinearField (zeroEigSystem lam) eps (y t) 0 +
        2 * y t 1 ^ (2 - 1) * weaklyNonlinearField (zeroEigSystem lam) eps (y t) 1 +
        2 * y t 2 ^ (2 - 1) * weaklyNonlinearField (zeroEigSystem lam) eps (y t) 2)) s t :=
    (((hc 0).pow 2).add ((hc 1).pow 2) |>.add ((hc 2).pow 2)).const_mul (1 / 2 : ℝ)
  convert hsum using 1
  rcases weaklyNonlinearField_zeroEigSystem_coords lam eps (y t) with ⟨hf0, hf1, hf2⟩
  have hnorm4 : ‖y t‖ ^ 4 = (y t 0 ^ 2 + y t 1 ^ 2 + y t 2 ^ 2) ^ 2 := by
    calc ‖y t‖ ^ 4 = (‖y t‖ ^ 2) ^ 2 := by ring
      _ = (y t 0 ^ 2 + y t 1 ^ 2 + y t 2 ^ 2) ^ 2 := by rw [norm_sq_euclid3]
  rw [hf0, hf1, hf2, hnorm4]; ring

private theorem antitoneOn_zeroEigLyapunov_of_nonneg {lam eps : ℝ} (hlam : 0 ≤ lam)
    {y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hy : IsForwardWeaklyNonlinearSol (zeroEigSystem lam) eps y) :
    AntitoneOn (fun s => zeroEigLyapunov (y s)) (Set.Ici 0) :=
  antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun s hs => (hasDerivWithinAt_zeroEigLyapunov (hy s hs)).continuousWithinAt)
    (fun s hs =>
      (hasDerivWithinAt_zeroEigLyapunov (hy s (interior_subset hs))).mono interior_subset)
    (fun s _ => mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) (by positivity))

/-- Along any global solution of `zeroEigSystem lam`, `HasDerivAt` of `zeroEigLyapunov (y t)`
equals `-lam * ‖y t‖ ^ 4`. -/
theorem hasDerivAt_zeroEigLyapunov {lam eps : ℝ} {y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hy : IsWeaklyNonlinearSol (zeroEigSystem lam) eps y) (t : ℝ) :
    HasDerivAt (fun u => zeroEigLyapunov (y u)) (-lam * ‖y t‖ ^ 4) t := by
  rw [← hasDerivWithinAt_univ]
  exact hasDerivWithinAt_zeroEigLyapunov (isWeaklyNonlinearSol_apply hy t).hasDerivWithinAt

/-- When `0 ≤ lam`, the time derivative of `zeroEigLyapunov` along any solution is nonpositive. -/
theorem hasDerivAt_zeroEigLyapunov_nonpos {lam eps : ℝ} (hlam : 0 ≤ lam)
    {y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hy : IsWeaklyNonlinearSol (zeroEigSystem lam) eps y) (t : ℝ) :
    deriv (fun u => zeroEigLyapunov (y u)) t ≤ 0 := by
  rw [(hasDerivAt_zeroEigLyapunov hy t).deriv]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) (by positivity)

/-- Along any forward solution on `[0, ∞)` with `0 ≤ lam`, `zeroEigLyapunov (y t)` has
nonpositive derivative within `[0, ∞)`
(`derivWithin (fun u => zeroEigLyapunov (y u)) (Set.Ici 0) t ≤ 0`). -/
theorem derivWithin_zeroEigLyapunov_nonpos {lam eps : ℝ} (hlam : 0 ≤ lam)
    {y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hy : IsForwardWeaklyNonlinearSol (zeroEigSystem lam) eps y) {t : ℝ} (ht : 0 ≤ t) :
    derivWithin (fun u => zeroEigLyapunov (y u)) (Set.Ici 0) t ≤ 0 := by
  rw [(hasDerivWithinAt_zeroEigLyapunov (hy t ht)).derivWithin (uniqueDiffOn_Ici 0 t ht)]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) (by positivity)

/-- Finite-time backward blow-up: when `0 < lam`, no trajectory with `y 0 ≠ 0` can solve
`zeroEigSystem lam` globally on all of `ℝ` (as `V(y(t))` blows up at
`t = -1 / (4 * lam * V(y(0))) < 0`). -/
theorem not_isWeaklyNonlinearSol_of_pos_of_ne_zero {lam eps : ℝ} (hlam : 0 < lam)
    {y : ℝ → EuclideanSpace ℝ (Fin 3)} (hy0 : y 0 ≠ 0) :
    ¬ IsWeaklyNonlinearSol (zeroEigSystem lam) eps y := by
  intro hy
  set v : ℝ → ℝ := fun t => zeroEigLyapunov (y t)
  have hv_deriv : ∀ t : ℝ, HasDerivAt v (-4 * lam * v t ^ 2) t := fun t => by
    convert hasDerivAt_zeroEigLyapunov hy t using 1; rw [norm_pow_four_eq_four_sq_lyapunov]; ring
  have hv_anti : Antitone v := antitone_of_hasDerivAt_nonpos hv_deriv fun t =>
    show (-4 * lam * v t ^ 2 : ℝ) ≤ 0 by have hsq : 0 ≤ v t ^ 2 := sq_nonneg (v t); nlinarith
  have hv0_pos : 0 < v 0 := zeroEigLyapunov_pos_of_ne_zero hy0
  have hv_pos : ∀ t : ℝ, t ≤ 0 → 0 < v t := fun t ht => lt_of_lt_of_le hv0_pos (hv_anti ht)
  let t₀ : ℝ := -(4 * lam * v 0)⁻¹
  have ht₀_neg : t₀ < 0 := neg_neg_of_pos (inv_pos.mpr (by positivity))
  have hcont : ContinuousOn (fun t => (v t)⁻¹) (Set.Icc t₀ 0) := fun t ht =>
    ((hv_deriv t).continuousAt.inv₀ (hv_pos t ht.2).ne').continuousWithinAt
  have hderiv_inv : ∀ t ∈ Set.Ioo t₀ 0, HasDerivAt (fun s => (v s)⁻¹) (4 * lam) t :=
    fun t ht => by
      have hne : v t ≠ 0 := (hv_pos t ht.2.le).ne'
      convert (hv_deriv t).inv hne using 1; field_simp [hne]
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun s => (v s)⁻¹) (fun _ => 4 * lam)
    ht₀_neg hcont hderiv_inv
  have hvt₀_inv : (v t₀)⁻¹ = 0 := by
    have h2 : (v 0)⁻¹ - (v t₀)⁻¹ = 4 * lam * (0 - t₀) :=
      (div_eq_iff (sub_ne_zero.mpr ht₀_neg.ne')).mp hc.symm
    have h3 : (v t₀)⁻¹ = (v 0)⁻¹ + 4 * lam * t₀ := by linarith
    rw [h3]; simp only [t₀]; field_simp [hv0_pos.ne', hlam.ne']; ring
  linarith [inv_pos.mpr (hv_pos t₀ ht₀_neg.le)]

/-- Closed-form decay of the Lyapunov function along any forward solution of `zeroEigSystem lam`
with `0 < lam` and `y 0 ≠ 0`: `V(y(t)) = V(y(0)) / (1 + 4 * lam * V(y(0)) * t)` for `t ≥ 0`. -/
theorem zeroEigLyapunov_eq_closedForm {lam eps : ℝ} (hlam : 0 < lam)
    {y : ℝ → EuclideanSpace ℝ (Fin 3)} (hy : IsForwardWeaklyNonlinearSol (zeroEigSystem lam) eps y)
    (hy0 : y 0 ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    zeroEigLyapunov (y t) = zeroEigLyapunov (y 0) / (1 + 4 * lam * zeroEigLyapunov (y 0) * t) := by
  set v : ℝ → ℝ := fun s => zeroEigLyapunov (y s)
  set v₀ : ℝ := v 0
  let w : ℝ → ℝ := fun s => v s * (1 + 4 * lam * v₀ * s) - v₀
  let q : ℝ → ℝ := fun s => w s ^ 2
  have hv_deriv : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt v (-4 * lam * v s ^ 2) (Set.Ici 0) s :=
    fun s hs => by
      convert hasDerivWithinAt_zeroEigLyapunov (hy s hs) using 1
      rw [norm_pow_four_eq_four_sq_lyapunov]; ring
  have hq_deriv : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt q (-8 * lam * v s * w s ^ 2) (Set.Ici 0) s := fun s hs => by
    have hlin : HasDerivWithinAt (fun u => 1 + 4 * lam * v₀ * u) (4 * lam * v₀) (Set.Ici 0) s :=
      (((hasDerivWithinAt_id s (Set.Ici 0)).const_mul (4 * lam * v₀)).const_add 1).congr
        (fun _ _ => rfl) rfl |>.congr_deriv (mul_one (4 * lam * v₀))
    have hw : HasDerivWithinAt w (-4 * lam * v s * w s) (Set.Ici 0) s := by
      convert ((hv_deriv s hs).mul hlin).sub_const v₀ using 1; simp only [w]; ring
    convert hw.pow 2 using 1; ring
  have hanti : AntitoneOn q (Set.Ici 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
    (fun s hs => (hq_deriv s hs).continuousWithinAt)
    (fun s hs => (hq_deriv s (interior_subset hs)).mono interior_subset)
    (fun s _ => by
      have hvs : 0 ≤ v s := by dsimp [v, zeroEigLyapunov]; positivity
      have hws : 0 ≤ w s ^ 2 := sq_nonneg (w s)
      have hmul : 0 ≤ 8 * lam * v s * w s ^ 2 := by positivity
      linarith)
  have hq_le : q t ≤ q 0 := hanti (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
  have hw_zero : w t = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (hq_le.trans_eq (by simp [q, w, v₀])) (sq_nonneg (w t)))
  have hv0_pos : 0 < v₀ := zeroEigLyapunov_pos_of_ne_zero hy0
  exact eq_div_of_mul_eq (by positivity) (sub_eq_zero.mp hw_zero)

/-- Lyapunov stability of the equilibrium `0` for `zeroEigSystem lam` (`0 ≤ lam`): for every
`η > 0`, there exists `δ > 0` (namely `δ = η`) such that any forward trajectory starting with
`‖y 0‖ < δ` satisfies `‖y t‖ < η` for all `t ≥ 0`. -/
theorem lyapunov_stable_zeroEigSystem {lam eps : ℝ} (hlam : 0 ≤ lam) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ y : ℝ → EuclideanSpace ℝ (Fin 3),
      IsForwardWeaklyNonlinearSol (zeroEigSystem lam) eps y →
      ‖y 0‖ < δ → ∀ t : ℝ, 0 ≤ t → ‖y t‖ < η := by
  refine ⟨η, hη, fun y hy hy0 t ht => ?_⟩
  have hv_le := antitoneOn_zeroEigLyapunov_of_nonneg hlam hy (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
  have hsq_le : ‖y t‖ ^ 2 ≤ ‖y 0‖ ^ 2 := by
    linarith [zeroEigLyapunov_eq_half_norm_sq (y t), zeroEigLyapunov_eq_half_norm_sq (y 0)]
  have hnorm_le : ‖y t‖ ≤ ‖y 0‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (y t)), ← Real.sqrt_sq (norm_nonneg (y 0))]
    exact Real.sqrt_le_sqrt hsq_le
  exact lt_of_le_of_lt hnorm_le hy0

/-- Global asymptotic convergence to the steady state `0` along any forward solution of
`zeroEigSystem lam` when `0 < lam`. -/
theorem tendsto_zero_of_isZeroEigSol {lam eps : ℝ} (hlam : 0 < lam)
    {y : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hy : IsForwardWeaklyNonlinearSol (zeroEigSystem lam) eps y) :
    Filter.Tendsto y Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  by_cases hy0 : y 0 = 0
  · have hzero : ∀ t : ℝ, 0 ≤ t → ‖y t‖ = 0 := fun t ht => by
      have hv_le := antitoneOn_zeroEigLyapunov_of_nonneg hlam.le hy
        (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
      have hv_nn : 0 ≤ zeroEigLyapunov (y t) := by rw [zeroEigLyapunov_eq_half_norm_sq]; positivity
      have hvt : zeroEigLyapunov (y t) = 0 := le_antisymm (hv_le.trans_eq (by simp [hy0])) hv_nn
      exact sq_eq_zero_iff.mp (by linarith [zeroEigLyapunov_eq_half_norm_sq (y t)])
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht; exact (hzero t ht).symm
  · set v₀ : ℝ := zeroEigLyapunov (y 0)
    have hv₀_pos : 0 < v₀ := zeroEigLyapunov_pos_of_ne_zero hy0
    have hden : Filter.Tendsto (fun t : ℝ => 1 + 4 * lam * v₀ * t) Filter.atTop Filter.atTop :=
      (tendsto_const_nhds (x := (1 : ℝ))).add_atTop
        (Filter.tendsto_id.const_mul_atTop (by positivity))
    have hsq : Filter.Tendsto (fun t : ℝ => 2 * (v₀ / (1 + 4 * lam * v₀ * t)))
        Filter.atTop (nhds 0) := by simpa using (tendsto_const_nhds.div_atTop hden).const_mul 2
    have hnorm_sq : Filter.Tendsto (fun t : ℝ => ‖y t‖ ^ 2) Filter.atTop (nhds 0) := by
      refine Filter.Tendsto.congr' ?_ hsq
      filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
      have hclosed := zeroEigLyapunov_eq_closedForm hlam hy hy0 ht
      linarith [zeroEigLyapunov_eq_half_norm_sq (y t)]
    have hsqrt : Filter.Tendsto (fun t : ℝ => Real.sqrt (‖y t‖ ^ 2))
        Filter.atTop (nhds (Real.sqrt 0)) := hnorm_sq.sqrt
    rw [Real.sqrt_zero] at hsqrt
    refine Filter.Tendsto.congr' ?_ hsqrt
    filter_upwards with t; exact Real.sqrt_sq (norm_nonneg (y t))

/-! ### Amplitude-Phase Coordinate Transformation -/

/-- Time-dependent amplitude-phase coordinate ansatz for the zero-eigenvalue system:
`t ↦ (√2 * a1 t * cos (t / eps + psi1 t), -√2 * a1 t * sin (t / eps + psi1 t), a0 t)`. -/
@[expose]
def zeroEigAnsatz (eps : ℝ) (a0 a1 psi1 : ℝ → ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toEuclid ![Real.sqrt 2 * a1 t * Real.cos (t / eps + psi1 t),
    -(Real.sqrt 2 * a1 t * Real.sin (t / eps + psi1 t)), a0 t]

/-- Definitional equation for `zeroEigAnsatz`. -/
theorem zeroEigAnsatz_def (eps : ℝ) (a0 a1 psi1 : ℝ → ℝ) (t : ℝ) :
    zeroEigAnsatz eps a0 a1 psi1 t = toEuclid ![Real.sqrt 2 * a1 t * Real.cos (t / eps + psi1 t),
      -(Real.sqrt 2 * a1 t * Real.sin (t / eps + psi1 t)), a0 t] := rfl

/-- First coordinate of `zeroEigAnsatz`. -/
@[simp, grind =]
theorem zeroEigAnsatz_zero (eps : ℝ) (a0 a1 psi1 : ℝ → ℝ) (t : ℝ) :
    zeroEigAnsatz eps a0 a1 psi1 t 0 = Real.sqrt 2 * a1 t * Real.cos (t / eps + psi1 t) := rfl

/-- Second coordinate of `zeroEigAnsatz`. -/
@[simp, grind =]
theorem zeroEigAnsatz_one (eps : ℝ) (a0 a1 psi1 : ℝ → ℝ) (t : ℝ) :
    zeroEigAnsatz eps a0 a1 psi1 t 1 = -(Real.sqrt 2 * a1 t * Real.sin (t / eps + psi1 t)) := rfl

/-- Third coordinate of `zeroEigAnsatz`. -/
@[simp, grind =]
theorem zeroEigAnsatz_two (eps : ℝ) (a0 a1 psi1 : ℝ → ℝ) (t : ℝ) :
    zeroEigAnsatz eps a0 a1 psi1 t 2 = a0 t := rfl

/-- Erratum counterexample for the `+√2 a1(t) sin(t/eps + psi1(t))` sign in eq. (11) of the
source preprint: with constant phase `psi1 = 0`, constant nonzero amplitude `a1 = 1`, `a0 = 0`,
`lam = 0`, and `eps = 1`, the `+sin` ansatz fails to solve `zeroEigSystem 0`. -/
theorem not_isWeaklyNonlinearSol_plusSin_counterexample :
    ¬ IsWeaklyNonlinearSol (zeroEigSystem 0) 1
      (fun t => toEuclid ![Real.sqrt 2 * Real.cos t, Real.sqrt 2 * Real.sin t, 0]) := by
  intro h
  have hd1 := (hasDerivAt_euclid_iff.mp (h 0)) 1
  have hcos : HasDerivAt (fun t : ℝ => Real.sqrt 2 * Real.sin t) (Real.sqrt 2 * Real.cos 0) 0 :=
    (Real.hasDerivAt_sin 0).const_mul (Real.sqrt 2)
  have heq := hd1.unique hcos
  simp [weaklyNonlinearField_apply, zeroEigLinearMatrix, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three] at heq
  linarith [Real.sqrt_pos.mpr zero_lt_two]

/-- Complex eigenmode expansion of `zeroEigAnsatz` in terms of `zeroEigVec0`, `zeroEigVec1`, and
`conjEuclid zeroEigVec1`. -/
theorem zeroEigAnsatz_eq_complexModal (eps : ℝ) (a0 a1 psi1 : ℝ → ℝ) (t : ℝ) :
    ofRealEuclid (zeroEigAnsatz eps a0 a1 psi1 t) =
      (a0 t : ℂ) • zeroEigVec0 +
        ((a1 t : ℂ) * Complex.exp (Complex.I * ((t / eps + psi1 t : ℝ) : ℂ))) • zeroEigVec1 +
        ((a1 t : ℂ) * Complex.exp (-Complex.I * ((t / eps + psi1 t : ℝ) : ℂ))) •
          conjEuclid zeroEigVec1 := by
  set c : ℂ := Complex.cos ((t : ℂ) / (eps : ℂ) + (psi1 t : ℂ))
  set s : ℂ := Complex.sin ((t : ℂ) / (eps : ℂ) + (psi1 t : ℂ))
  let rhs : EuclideanSpace ℂ (Fin 3) := (a0 t : ℂ) • zeroEigVec0 +
    ((a1 t : ℂ) * Complex.exp (Complex.I * ((t / eps + psi1 t : ℝ) : ℂ))) • zeroEigVec1 +
    ((a1 t : ℂ) * Complex.exp (-Complex.I * ((t / eps + psi1 t : ℝ) : ℂ))) • conjEuclid zeroEigVec1
  have hexp1 : Complex.exp (Complex.I * ((t / eps + psi1 t : ℝ) : ℂ)) = c + s * Complex.I := by
    rw [mul_comm, Complex.exp_mul_I]; push_cast; rfl
  have hexp2 : Complex.exp (-Complex.I * ((t / eps + psi1 t : ℝ) : ℂ)) = c - s * Complex.I := by
    have harg : -Complex.I * ((t / eps + psi1 t : ℝ) : ℂ) =
        (-((t : ℂ) / (eps : ℂ) + (psi1 t : ℂ))) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h0 : ofRealEuclid (zeroEigAnsatz eps a0 a1 psi1 t) 0 = rhs 0 := by
    simp only [rhs, ofRealEuclid_apply, zeroEigAnsatz_zero, PiLp.add_apply, PiLp.smul_apply,
      zeroEigVec0_apply, zeroEigVec1_apply, conjEuclid_zeroEigVec1, smul_eq_mul,
      Matrix.cons_val_zero, mul_zero, zero_add]
    rw [hexp1, hexp2]; field_simp [hsqrt2]; push_cast
    linear_combination (a1 t : ℂ) * c * hsq2
  have h1 : ofRealEuclid (zeroEigAnsatz eps a0 a1 psi1 t) 1 = rhs 1 := by
    simp only [rhs, ofRealEuclid_apply, zeroEigAnsatz_one, PiLp.add_apply, PiLp.smul_apply,
      zeroEigVec0_apply, zeroEigVec1_apply, conjEuclid_zeroEigVec1, smul_eq_mul,
      Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, zero_add]
    rw [hexp1, hexp2]; field_simp [hsqrt2]; push_cast
    linear_combination -((a1 t : ℂ) * s * hsq2) - (a1 t : ℂ) * s * 2 * Complex.I_sq
  have h2 : ofRealEuclid (zeroEigAnsatz eps a0 a1 psi1 t) 2 = rhs 2 := by
    simp [rhs, ofRealEuclid_apply, zeroEigAnsatz_two, zeroEigVec0_apply, zeroEigVec1_apply,
      conjEuclid_zeroEigVec1]
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- Bridge identifying `zeroEigAnsatz` with the general multi-modal `wkbModalAnsatz` from
`WeaklyNonlinear` for `eps ≠ 0`. -/
theorem zeroEigAnsatz_eq_wkbModalAnsatz {eps : ℝ} (heps : eps ≠ 0) (a0 a1 psi1 : ℝ → ℝ) (t : ℝ) :
    zeroEigAnsatz eps a0 a1 psi1 t =
      wkbModalAnsatz a0 (toEuclid ![0, 0, 1]) ![1] ![a1] ![psi1] ![zeroEigVec1] eps t := by
  have hcomplex := zeroEigAnsatz_eq_complexModal eps a0 a1 psi1 t
  have hphase : ((t + eps * psi1 t) / eps : ℝ) = t / eps + psi1 t := by field_simp [heps]
  ext i; apply Complex.ofReal_injective
  have hi := congrArg (fun v => v i) hcomplex
  simp only [ofRealEuclid_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    zeroEigVec0_apply, conjEuclid_apply] at hi
  rw [hi]
  have hwkb :
      ((wkbModalAnsatz a0 (toEuclid ![0, 0, 1]) ![1] ![a1] ![psi1] ![zeroEigVec1] eps t i : ℝ) :
        ℂ) = complexWkbModalAnsatz a0 (toEuclid ![0, 0, 1]) ![1] ![a1] ![psi1] ![zeroEigVec1]
          eps t i :=
    congrArg (fun v => v i) (ofRealEuclid_wkbModalAnsatz a0 (toEuclid ![0, 0, 1]) ![1] ![a1]
      ![psi1] ![zeroEigVec1] eps t)
  rw [hwkb, complexWkbModalAnsatz_apply, Fin.sum_univ_one]
  simp only [Matrix.cons_val_zero, complexWkbModalTerm_apply, wkbPhase_apply, one_mul]
  rw [hphase]; fin_cases i <;> simp

private theorem ofRealEuclid_eq_zeroEig_conjSymmetric (y : EuclideanSpace ℝ (Fin 3)) :
    let c : Fin 1 → ℂ := ![((y 0 : ℂ) - Complex.I * (y 1 : ℂ)) / Real.sqrt 2]
    ofRealEuclid y =
      (y 2 : ℂ) • ofRealEuclid (toEuclid ![0, 0, 1]) +
        ∑ j : Fin 1, (c j • (![zeroEigVec1] j) + star (c j) • conjEuclid (![zeroEigVec1] j)) := by
  intro c
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  ext i
  rw [Fin.sum_univ_one]
  fin_cases i
  · simp [c, conjEuclid_zeroEigVec1]
    field_simp [hsqrt2]
    linear_combination (y 0 : ℂ) * hsq2
  · simp [c, conjEuclid_zeroEigVec1]
    field_simp [hsqrt2]
    linear_combination (y 1 : ℂ) * hsq2 + 2 * (y 1 : ℂ) * Complex.I_sq
  · simp [c, conjEuclid_zeroEigVec1]

/-- Polar coordinate surjectivity for `zeroEigAnsatz` (`eps ≠ 0`): every vector
`y : EuclideanSpace ℝ (Fin 3)` is represented at time `t` by `zeroEigAnsatz` with non-negative
oscillatory amplitude `0 ≤ a1`. -/
theorem exists_zeroEigAnsatz_eq {eps : ℝ} (heps : eps ≠ 0) (y : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) :
    ∃ a0 a1 psi1 : ℝ, 0 ≤ a1 ∧
      y = zeroEigAnsatz eps (fun _ => a0) (fun _ => a1) (fun _ => psi1) t := by
  obtain ⟨a, psi, ha, hy⟩ := exists_wkbModalAnsatz_of_conjSymmetric (y := y) (c₀ := y 2)
    (r₀ := toEuclid ![0, 0, 1]) ![1]
    (c := ![((y 0 : ℂ) - Complex.I * (y 1 : ℂ)) / Real.sqrt 2]) (r := ![zeroEigVec1]) heps t
    (ofRealEuclid_eq_zeroEig_conjSymmetric y)
  have ha_eq : (fun j : Fin 1 => fun _ : ℝ => a j) = ![fun _ : ℝ => a 0] := by
    ext j _; fin_cases j; rfl
  have hpsi_eq : (fun j : Fin 1 => fun _ : ℝ => psi j) = ![fun _ : ℝ => psi 0] := by
    ext j _; fin_cases j; rfl
  refine ⟨y 2, a 0, psi 0, ha 0, ?_⟩
  rw [zeroEigAnsatz_eq_wkbModalAnsatz heps, ← ha_eq, ← hpsi_eq]
  exact hy

/-- Trajectory polar coordinate surjectivity for `zeroEigAnsatz` (`eps ≠ 0`): every trajectory
`y : ℝ → EuclideanSpace ℝ (Fin 3)` is represented across all `t : ℝ` by `zeroEigAnsatz` with
non-negative oscillatory amplitude `0 ≤ a1 t`. -/
theorem exists_zeroEigAnsatz_trajectory {eps : ℝ} (heps : eps ≠ 0)
    (y : ℝ → EuclideanSpace ℝ (Fin 3)) :
    ∃ a0 a1 psi1 : ℝ → ℝ, (∀ t, 0 ≤ a1 t) ∧ ∀ t, y t = zeroEigAnsatz eps a0 a1 psi1 t := by
  obtain ⟨a, psi, ha, hy⟩ := exists_wkbModalAnsatz_trajectory_of_conjSymmetric (y := y)
    (c₀ := fun t => y t 2) (r₀ := toEuclid ![0, 0, 1]) ![1]
    (c := fun _ t => ((y t 0 : ℂ) - Complex.I * (y t 1 : ℂ)) / Real.sqrt 2)
    (r := ![zeroEigVec1]) heps (fun t => ofRealEuclid_eq_zeroEig_conjSymmetric (y t))
  have ha_eq : a = ![a 0] := by ext j _; fin_cases j; rfl
  have hpsi_eq : psi = ![psi 0] := by ext j _; fin_cases j; rfl
  refine ⟨fun t => y t 2, a 0, psi 0, ha 0, fun t => ?_⟩
  rw [zeroEigAnsatz_eq_wkbModalAnsatz heps, ← ha_eq, ← hpsi_eq]
  exact hy t

private theorem norm_sq_zeroEigAnsatz_coords (eps : ℝ) (a0 a1 psi1 : ℝ → ℝ) (t : ℝ) :
    (Real.sqrt 2 * a1 t * Real.cos (t / eps + psi1 t)) ^ 2 +
      (-(Real.sqrt 2 * a1 t * Real.sin (t / eps + psi1 t))) ^ 2 + a0 t ^ 2 =
      2 * a1 t ^ 2 + a0 t ^ 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc (Real.sqrt 2 * a1 t * Real.cos (t / eps + psi1 t)) ^ 2 +
        (-(Real.sqrt 2 * a1 t * Real.sin (t / eps + psi1 t))) ^ 2 + a0 t ^ 2
      = Real.sqrt 2 ^ 2 * a1 t ^ 2 *
          (Real.cos (t / eps + psi1 t) ^ 2 + Real.sin (t / eps + psi1 t) ^ 2) + a0 t ^ 2 := by ring
    _ = 2 * a1 t ^ 2 + a0 t ^ 2 := by rw [h2, Real.cos_sq_add_sin_sq]; ring

/-- Squared Euclidean norm in amplitude-phase coordinates: `‖y‖ ^ 2 = 2 * a1 t ^ 2 + a0 t ^ 2`. -/
theorem norm_sq_zeroEigAnsatz (eps : ℝ) (a0 a1 psi1 : ℝ → ℝ) (t : ℝ) :
    ‖zeroEigAnsatz eps a0 a1 psi1 t‖ ^ 2 = 2 * a1 t ^ 2 + a0 t ^ 2 := by
  rw [norm_sq_euclid3, zeroEigAnsatz_zero, zeroEigAnsatz_one, zeroEigAnsatz_two]
  exact norm_sq_zeroEigAnsatz_coords eps a0 a1 psi1 t

/-- Recovery of the oscillatory amplitude `a1 t` from Cartesian coordinates when `0 ≤ a1 t`. -/
theorem amplitude_recover_zeroEigAnsatz (eps : ℝ) (a0 a1 psi1 : ℝ → ℝ) (t : ℝ) (ha1 : 0 ≤ a1 t) :
    (1 / Real.sqrt 2) * Real.sqrt
      (zeroEigAnsatz eps a0 a1 psi1 t 0 ^ 2 + zeroEigAnsatz eps a0 a1 psi1 t 1 ^ 2) = a1 t := by
  simp only [zeroEigAnsatz_zero, zeroEigAnsatz_one]
  have hsqrt2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
  have hsum : (Real.sqrt 2 * a1 t * Real.cos (t / eps + psi1 t)) ^ 2 +
      (-(Real.sqrt 2 * a1 t * Real.sin (t / eps + psi1 t))) ^ 2 = (Real.sqrt 2 * a1 t) ^ 2 := by
    calc (Real.sqrt 2 * a1 t * Real.cos (t / eps + psi1 t)) ^ 2 +
          (-(Real.sqrt 2 * a1 t * Real.sin (t / eps + psi1 t))) ^ 2
        = Real.sqrt 2 ^ 2 * a1 t ^ 2 *
            (Real.cos (t / eps + psi1 t) ^ 2 + Real.sin (t / eps + psi1 t) ^ 2) := by ring
      _ = (Real.sqrt 2 * a1 t) ^ 2 := by rw [Real.cos_sq_add_sin_sq]; ring
  rw [hsum, Real.sqrt_sq (mul_nonneg hsqrt2.le ha1)]; field_simp [hsqrt2.ne']

/-- Recovery of the tangent of the total phase `t / eps + psi1 t` from Cartesian coordinates
when `eps ≠ 0`, `a1 t ≠ 0`, and `cos (t / eps + psi1 t) ≠ 0`. -/
theorem tan_phase_recover_zeroEigAnsatz {eps : ℝ} (heps : eps ≠ 0)
    (a0 a1 psi1 : ℝ → ℝ) (t : ℝ) (ha1 : a1 t ≠ 0)
    (hcos : Real.cos (t / eps + psi1 t) ≠ 0) :
    Real.tan (t / eps + psi1 t) =
      -(zeroEigAnsatz eps a0 a1 psi1 t 1 / zeroEigAnsatz eps a0 a1 psi1 t 0) := by
  have hphase : t / eps + psi1 t = unitWkbPhase psi1 eps t / eps := by
    rw [unitWkbPhase_apply]; field_simp [heps]
  have hsqrt2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hcos' : Real.cos (unitWkbPhase psi1 eps t / eps) ≠ 0 := hphase ▸ hcos
  have hz0 : Real.sqrt 2 * a1 t * Real.cos (unitWkbPhase psi1 eps t / eps) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hsqrt2 ha1) hcos'
  rw [zeroEigAnsatz_zero, zeroEigAnsatz_one, hphase, Real.tan_eq_sin_div_cos, neg_div, neg_neg]
  exact (div_eq_div_iff hcos' hz0).mpr (by ring)

/-! ### Reduced Slow ODE System and Amplitude Ratio Conservation -/

/-- Predicate expressing that `(a0, a1, psi1)` solves the reduced slow amplitude-phase ODE system
globally on `ℝ`: `a1' = -lam * (2 * a1^2 + a0^2) * a1`, `psi1' = 0`, and
`a0' = -lam * (2 * a1^2 + a0^2) * a0`. -/
@[expose]
def IsZeroEigSlowSystem (lam : ℝ) (a0 a1 psi1 : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, HasDerivAt a1 (-lam * (2 * a1 t ^ 2 + a0 t ^ 2) * a1 t) t ∧
    HasDerivAt psi1 0 t ∧ HasDerivAt a0 (-lam * (2 * a1 t ^ 2 + a0 t ^ 2) * a0 t) t

/-- Definitional characterization of `IsZeroEigSlowSystem`. -/
theorem isZeroEigSlowSystem_def (lam : ℝ) (a0 a1 psi1 : ℝ → ℝ) :
    IsZeroEigSlowSystem lam a0 a1 psi1 ↔
      ∀ t : ℝ, HasDerivAt a1 (-lam * (2 * a1 t ^ 2 + a0 t ^ 2) * a1 t) t ∧
        HasDerivAt psi1 0 t ∧ HasDerivAt a0 (-lam * (2 * a1 t ^ 2 + a0 t ^ 2) * a0 t) t := Iff.rfl

/-- Pointwise derivative characterization of `IsZeroEigSlowSystem`. -/
@[simp, grind =]
theorem isZeroEigSlowSystem_iff (lam : ℝ) (a0 a1 psi1 : ℝ → ℝ) :
    IsZeroEigSlowSystem lam a0 a1 psi1 ↔
      ∀ t : ℝ, HasDerivAt a1 (-lam * (2 * a1 t ^ 2 + a0 t ^ 2) * a1 t) t ∧
        HasDerivAt psi1 0 t ∧ HasDerivAt a0 (-lam * (2 * a1 t ^ 2 + a0 t ^ 2) * a0 t) t := Iff.rfl

/-- Predicate expressing that `(a0, a1, psi1)` solves the reduced slow amplitude-phase ODE system
forward in time on `[0, ∞)`. -/
@[expose]
def IsForwardZeroEigSlowSystem (lam : ℝ) (a0 a1 psi1 : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    HasDerivWithinAt a1 (-lam * (2 * a1 t ^ 2 + a0 t ^ 2) * a1 t) (Set.Ici 0) t ∧
    HasDerivWithinAt psi1 0 (Set.Ici 0) t ∧
    HasDerivWithinAt a0 (-lam * (2 * a1 t ^ 2 + a0 t ^ 2) * a0 t) (Set.Ici 0) t

/-- Definitional characterization of `IsForwardZeroEigSlowSystem`. -/
theorem isForwardZeroEigSlowSystem_def (lam : ℝ) (a0 a1 psi1 : ℝ → ℝ) :
    IsForwardZeroEigSlowSystem lam a0 a1 psi1 ↔ ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt a1 (-lam * (2 * a1 t ^ 2 + a0 t ^ 2) * a1 t) (Set.Ici 0) t ∧
      HasDerivWithinAt psi1 0 (Set.Ici 0) t ∧
      HasDerivWithinAt a0 (-lam * (2 * a1 t ^ 2 + a0 t ^ 2) * a0 t) (Set.Ici 0) t := Iff.rfl

/-- Pointwise derivative characterization of `IsForwardZeroEigSlowSystem`. -/
@[simp, grind =]
theorem isForwardZeroEigSlowSystem_iff (lam : ℝ) (a0 a1 psi1 : ℝ → ℝ) :
    IsForwardZeroEigSlowSystem lam a0 a1 psi1 ↔ ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt a1 (-lam * (2 * a1 t ^ 2 + a0 t ^ 2) * a1 t) (Set.Ici 0) t ∧
      HasDerivWithinAt psi1 0 (Set.Ici 0) t ∧
      HasDerivWithinAt a0 (-lam * (2 * a1 t ^ 2 + a0 t ^ 2) * a0 t) (Set.Ici 0) t := Iff.rfl

/-- Erratum counterexample for the linear `a0` exponent in eqs. (12) and (14): at `a0 = 2`,
`a1 = 1`, `psi1 = 0`, `lam = 1`, `eps = 1`, the true third component of the vector field is
`-12`, whereas `-lam * (2 * a1^2 + a0) * a0 = -8`. -/
theorem zeroEig_erratum_exponent_counterexample :
    weaklyNonlinearField (zeroEigSystem 1) 1
      (zeroEigAnsatz 1 (fun _ => 2) (fun _ => 1) (fun _ => 0) 0) 2 ≠
      -(1 : ℝ) * (2 * (1 : ℝ) ^ 2 + 2) * 2 := by
  rcases weaklyNonlinearField_zeroEigSystem_coords 1 1
    (zeroEigAnsatz 1 (fun _ => 2) (fun _ => 1) (fun _ => 0) 0) with ⟨_, _, hf2⟩
  rw [hf2]; simp; norm_num

private theorem hasDerivWithinAt_zeroEigAnsatz_of_slow {lam eps : ℝ} (heps : eps ≠ 0)
    {a0 a1 psi1 : ℝ → ℝ} {s : Set ℝ} {t : ℝ}
    (ha1 : HasDerivWithinAt a1 (-lam * (2 * a1 t ^ 2 + a0 t ^ 2) * a1 t) s t)
    (hpsi1 : HasDerivWithinAt psi1 0 s t)
    (ha0 : HasDerivWithinAt a0 (-lam * (2 * a1 t ^ 2 + a0 t ^ 2) * a0 t) s t) :
    HasDerivWithinAt (zeroEigAnsatz eps a0 a1 psi1)
      (weaklyNonlinearField (zeroEigSystem lam) eps (zeroEigAnsatz eps a0 a1 psi1 t)) s t := by
  have hunit : HasDerivWithinAt (unitWkbPhase psi1 eps) 1 s t :=
    ((hasDerivWithinAt_id t s).add (hpsi1.const_mul eps)).congr (fun _ _ => rfl) rfl
      |>.congr_deriv (by ring)
  have hphase : (fun u => unitWkbPhase psi1 eps u / eps) = fun u => u / eps + psi1 u := by
    ext u; rw [unitWkbPhase_apply]; field_simp [heps]
  have hθ : HasDerivWithinAt (fun u => u / eps + psi1 u) (1 / eps) s t :=
    hphase ▸ hunit.div_const eps
  rcases weaklyNonlinearField_zeroEigSystem_coords lam eps (zeroEigAnsatz eps a0 a1 psi1 t)
    with ⟨hf0, hf1, hf2⟩
  simp only [zeroEigAnsatz_zero, zeroEigAnsatz_one, zeroEigAnsatz_two] at hf0 hf1 hf2
  rw [norm_sq_zeroEigAnsatz_coords] at hf0 hf1 hf2
  rw [hasDerivWithinAt_euclid_iff]; intro i; fin_cases i
  · change HasDerivWithinAt (fun u => zeroEigAnsatz eps a0 a1 psi1 u 0)
      (weaklyNonlinearField (zeroEigSystem lam) eps (zeroEigAnsatz eps a0 a1 psi1 t) 0) s t
    convert (ha1.const_mul (Real.sqrt 2)).mul hθ.cos using 1
    · ext u; simp
    · rw [hf0]; ring
  · change HasDerivWithinAt (fun u => zeroEigAnsatz eps a0 a1 psi1 u 1)
      (weaklyNonlinearField (zeroEigSystem lam) eps (zeroEigAnsatz eps a0 a1 psi1 t) 1) s t
    convert ((ha1.const_mul (Real.sqrt 2)).mul hθ.sin).neg using 1
    · ext u; simp
    · rw [hf1]; ring
  · change HasDerivWithinAt (fun u => zeroEigAnsatz eps a0 a1 psi1 u 2)
      (weaklyNonlinearField (zeroEigSystem lam) eps (zeroEigAnsatz eps a0 a1 psi1 t) 2) s t
    rw [hf2]; exact ha0

private theorem hasDerivWithinAt_zeroEigAnsatz_imp_slow {lam eps : ℝ} (heps : eps ≠ 0)
    {a0 a1 psi1 : ℝ → ℝ} {s : Set ℝ} {t : ℝ} (hs : UniqueDiffWithinAt ℝ s t)
    (ha0 : DifferentiableWithinAt ℝ a0 s t) (ha1 : DifferentiableWithinAt ℝ a1 s t)
    (hpsi1 : DifferentiableWithinAt ℝ psi1 s t) (ha1_ne : a1 t ≠ 0)
    (hy : HasDerivWithinAt (zeroEigAnsatz eps a0 a1 psi1)
      (weaklyNonlinearField (zeroEigSystem lam) eps (zeroEigAnsatz eps a0 a1 psi1 t)) s t) :
    HasDerivWithinAt a1 (-lam * (2 * a1 t ^ 2 + a0 t ^ 2) * a1 t) s t ∧
    HasDerivWithinAt psi1 0 s t ∧
    HasDerivWithinAt a0 (-lam * (2 * a1 t ^ 2 + a0 t ^ 2) * a0 t) s t := by
  set a1' := derivWithin a1 s t; set psi1' := derivWithin psi1 s t; set a0' := derivWithin a0 s t
  have ha1_d := ha1.hasDerivWithinAt; have hpsi1_d := hpsi1.hasDerivWithinAt
  have ha0_d := ha0.hasDerivWithinAt
  have hunit : HasDerivWithinAt (unitWkbPhase psi1 eps) (1 + eps * psi1') s t :=
    ((hasDerivWithinAt_id t s).add (hpsi1_d.const_mul eps)).congr (fun _ _ => rfl) rfl
  have hphase : (fun u => unitWkbPhase psi1 eps u / eps) = fun u => u / eps + psi1 u := by
    ext u; rw [unitWkbPhase_apply]; field_simp [heps]
  have hθ_deriv : (1 + eps * psi1') / eps = 1 / eps + psi1' := by field_simp [heps]
  have hθ : HasDerivWithinAt (fun u => u / eps + psi1 u) (1 / eps + psi1') s t :=
    hphase ▸ (hunit.div_const eps).congr_deriv hθ_deriv
  have hc := hasDerivWithinAt_euclid_iff.mp hy
  have h0_eq : Real.sqrt 2 * a1' * Real.cos (t / eps + psi1 t) +
      Real.sqrt 2 * a1 t * (-Real.sin (t / eps + psi1 t) * (1 / eps + psi1')) =
      weaklyNonlinearField (zeroEigSystem lam) eps (zeroEigAnsatz eps a0 a1 psi1 t) 0 := by
    simpa using DFunLike.congr_fun (hs.eq ((ha1_d.const_mul (Real.sqrt 2)).mul hθ.cos) (hc 0)) 1
  have h1_eq : -(Real.sqrt 2 * a1' * Real.sin (t / eps + psi1 t) +
      Real.sqrt 2 * a1 t * (Real.cos (t / eps + psi1 t) * (1 / eps + psi1'))) =
      weaklyNonlinearField (zeroEigSystem lam) eps (zeroEigAnsatz eps a0 a1 psi1 t) 1 := by
    simpa using DFunLike.congr_fun
      (hs.eq ((ha1_d.const_mul (Real.sqrt 2)).mul hθ.sin).neg (hc 1)) 1
  have h2_eq : a0' =
      weaklyNonlinearField (zeroEigSystem lam) eps (zeroEigAnsatz eps a0 a1 psi1 t) 2 := by
    simpa using DFunLike.congr_fun (hs.eq ha0_d (hc 2)) 1
  rcases weaklyNonlinearField_zeroEigSystem_coords lam eps (zeroEigAnsatz eps a0 a1 psi1 t)
    with ⟨hf0, hf1, hf2⟩
  simp only [zeroEigAnsatz_zero, zeroEigAnsatz_one, zeroEigAnsatz_two] at hf0 hf1 hf2
  rw [norm_sq_zeroEigAnsatz_coords] at hf0 hf1 hf2
  rw [hf0] at h0_eq; rw [hf1] at h1_eq; rw [hf2] at h2_eq
  set c := Real.cos (t / eps + psi1 t); set sn := Real.sin (t / eps + psi1 t)
  set R := 2 * a1 t ^ 2 + a0 t ^ 2
  have ha0_eq : a0' = -lam * R * a0 t := by linear_combination h2_eq
  have hcs : c ^ 2 + sn ^ 2 = 1 := Real.cos_sq_add_sin_sq (t / eps + psi1 t)
  have hcomb1 : Real.sqrt 2 * (a1' + lam * R * a1 t) * (c ^ 2 + sn ^ 2) = 0 := by
    linear_combination c * h0_eq - sn * h1_eq
  rw [hcs, mul_one] at hcomb1
  have hsqrt2_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have ha1_eq : a1' = -lam * R * a1 t := by
    linarith [(mul_eq_zero.mp hcomb1).resolve_left hsqrt2_ne]
  have hcomb2 : Real.sqrt 2 * a1 t * psi1' * (sn ^ 2 + c ^ 2) = 0 := by
    linear_combination -sn * h0_eq - c * h1_eq
  rw [add_comm (sn ^ 2) (c ^ 2), hcs, mul_one] at hcomb2
  have hpsi1_eq : psi1' = 0 := (mul_eq_zero.mp hcomb2).resolve_left (mul_ne_zero hsqrt2_ne ha1_ne)
  exact ⟨ha1_eq ▸ ha1_d, hpsi1_eq ▸ hpsi1_d, ha0_eq ▸ ha0_d⟩

/-- For `eps ≠ 0`, any global solution `(a0, a1, psi1)` of the reduced slow ODE system induces a
global solution `zeroEigAnsatz eps a0 a1 psi1` of `zeroEigSystem lam`. -/
theorem isWeaklyNonlinearSol_zeroEigAnsatz_of_slowSystem {lam eps : ℝ} (heps : eps ≠ 0)
    {a0 a1 psi1 : ℝ → ℝ} (hslow : IsZeroEigSlowSystem lam a0 a1 psi1) :
    IsWeaklyNonlinearSol (zeroEigSystem lam) eps (zeroEigAnsatz eps a0 a1 psi1) := by
  intro t; rw [← hasDerivWithinAt_univ]; rcases hslow t with ⟨ha1, hpsi1, ha0⟩
  exact hasDerivWithinAt_zeroEigAnsatz_of_slow heps ha1.hasDerivWithinAt hpsi1.hasDerivWithinAt
    ha0.hasDerivWithinAt

/-- Equivalence between global solutions of `zeroEigSystem lam` in amplitude-phase coordinates and
solutions of the reduced slow ODE system when `eps ≠ 0` and `a1 t ≠ 0`. -/
theorem isWeaklyNonlinearSol_zeroEigAnsatz_iff {lam eps : ℝ} (heps : eps ≠ 0)
    {a0 a1 psi1 : ℝ → ℝ}
    (ha0 : Differentiable ℝ a0) (ha1 : Differentiable ℝ a1) (hpsi1 : Differentiable ℝ psi1)
    (ha1_ne : ∀ t : ℝ, a1 t ≠ 0) :
    IsWeaklyNonlinearSol (zeroEigSystem lam) eps (zeroEigAnsatz eps a0 a1 psi1) ↔
      IsZeroEigSlowSystem lam a0 a1 psi1 := by
  constructor
  · intro hy t
    have hwithin := hasDerivWithinAt_zeroEigAnsatz_imp_slow heps (uniqueDiffWithinAt_univ (𝕜 := ℝ))
      (ha0 t).differentiableWithinAt (ha1 t).differentiableWithinAt (hpsi1 t).differentiableWithinAt
      (ha1_ne t) (hy t).hasDerivWithinAt
    simpa only [hasDerivWithinAt_univ] using hwithin
  · exact isWeaklyNonlinearSol_zeroEigAnsatz_of_slowSystem heps

/-- For `eps ≠ 0`, any forward solution `(a0, a1, psi1)` of `IsForwardZeroEigSlowSystem` on
`[0, ∞)` induces a forward solution `zeroEigAnsatz eps a0 a1 psi1` of `zeroEigSystem lam`. -/
theorem isForwardWeaklyNonlinearSol_zeroEigAnsatz_of_slowSystem {lam eps : ℝ} (heps : eps ≠ 0)
    {a0 a1 psi1 : ℝ → ℝ} (hslow : IsForwardZeroEigSlowSystem lam a0 a1 psi1) :
    IsForwardWeaklyNonlinearSol (zeroEigSystem lam) eps (zeroEigAnsatz eps a0 a1 psi1) := by
  intro t ht; rcases hslow t ht with ⟨ha1, hpsi1, ha0⟩
  exact hasDerivWithinAt_zeroEigAnsatz_of_slow heps ha1 hpsi1 ha0

/-- Equivalence between forward solutions of `zeroEigSystem lam` on `[0, ∞)` in amplitude-phase
coordinates and solutions of `IsForwardZeroEigSlowSystem` when `eps ≠ 0` and `a1 t ≠ 0` on
`[0, ∞)`. -/
theorem isForwardWeaklyNonlinearSol_zeroEigAnsatz_iff {lam eps : ℝ} (heps : eps ≠ 0)
    {a0 a1 psi1 : ℝ → ℝ}
    (ha0 : DifferentiableOn ℝ a0 (Set.Ici 0)) (ha1 : DifferentiableOn ℝ a1 (Set.Ici 0))
    (hpsi1 : DifferentiableOn ℝ psi1 (Set.Ici 0)) (ha1_ne : ∀ t : ℝ, 0 ≤ t → a1 t ≠ 0) :
    IsForwardWeaklyNonlinearSol (zeroEigSystem lam) eps (zeroEigAnsatz eps a0 a1 psi1) ↔
      IsForwardZeroEigSlowSystem lam a0 a1 psi1 := by
  constructor
  · intro hy t ht
    exact hasDerivWithinAt_zeroEigAnsatz_imp_slow heps (uniqueDiffOn_Ici (0 : ℝ) t ht)
      (ha0 t ht) (ha1 t ht) (hpsi1 t ht) (ha1_ne t ht) (hy t ht)
  · exact isForwardWeaklyNonlinearSol_zeroEigAnsatz_of_slowSystem heps

/-- Constancy of the amplitude ratio `a1 t / a0 t = a1 t₀ / a0 t₀` along any global solution of
`IsZeroEigSlowSystem` with `a0` everywhere nonzero. -/
theorem amplitude_ratio_const_of_slowSystem {lam : ℝ} {a0 a1 psi1 : ℝ → ℝ}
    (hslow : IsZeroEigSlowSystem lam a0 a1 psi1) (ha0_ne : ∀ s : ℝ, a0 s ≠ 0) (t t₀ : ℝ) :
    a1 t / a0 t = a1 t₀ / a0 t₀ := by
  have hderiv : ∀ s : ℝ, HasDerivAt (fun u => a1 u / a0 u) 0 s := fun s => by
    rcases hslow s with ⟨ha1, _, ha0⟩; convert ha1.div ha0 (ha0_ne s) using 1; ring
  exact is_const_of_deriv_eq_zero (fun s => (hderiv s).differentiableAt)
    (fun s => (hderiv s).deriv) t t₀

/-- Constancy of the amplitude ratio `a1 t / a0 t = a1 t₀ / a0 t₀` along any forward solution of
`IsForwardZeroEigSlowSystem` on `[0, ∞)` with `a0` nonzero on `[0, ∞)`. -/
theorem amplitude_ratio_const_of_forwardSlowSystem {lam : ℝ} {a0 a1 psi1 : ℝ → ℝ}
    (hslow : IsForwardZeroEigSlowSystem lam a0 a1 psi1)
    (ha0_ne : ∀ s : ℝ, 0 ≤ s → a0 s ≠ 0) {t t₀ : ℝ} (ht : 0 ≤ t) (ht₀ : 0 ≤ t₀) :
    a1 t / a0 t = a1 t₀ / a0 t₀ := by
  have hderiv : ∀ s : ℝ, 0 ≤ s → HasDerivWithinAt (fun u => a1 u / a0 u) 0 (Set.Ici 0) s :=
    fun s hs => by
      rcases hslow s hs with ⟨ha1, _, ha0⟩
      convert ha1.div ha0 (ha0_ne s hs) using 1; ring
  exact is_const_on_Ici_of_hasDerivWithinAt_eq_zero hderiv ht ht₀

/-- Logarithmic difference conservation `log (a1 t) - log (a0 t) = log (a1 t₀) - log (a0 t₀)`
along any forward slow-system solution with positive amplitudes on `[0, ∞)`. -/
theorem log_amplitude_diff_const_of_forwardSlowSystem {lam : ℝ} {a0 a1 psi1 : ℝ → ℝ}
    (hslow : IsForwardZeroEigSlowSystem lam a0 a1 psi1)
    (ha0_pos : ∀ s : ℝ, 0 ≤ s → 0 < a0 s) (ha1_pos : ∀ s : ℝ, 0 ≤ s → 0 < a1 s)
    {t t₀ : ℝ} (ht : 0 ≤ t) (ht₀ : 0 ≤ t₀) :
    Real.log (a1 t) - Real.log (a0 t) = Real.log (a1 t₀) - Real.log (a0 t₀) := by
  have hratio := amplitude_ratio_const_of_forwardSlowSystem hslow
    (fun s hs => (ha0_pos s hs).ne') ht ht₀
  rw [← Real.log_div (ha1_pos t ht).ne' (ha0_pos t ht).ne',
    ← Real.log_div (ha1_pos t₀ ht₀).ne' (ha0_pos t₀ ht₀).ne', hratio]

/-- Exponential proportionality `a1 t = a0 t * exp (log (a1 t₀) - log (a0 t₀))` along any
forward slow-system solution with positive amplitudes on `[0, ∞)`. -/
theorem amplitude_eq_mul_exp_of_forwardSlowSystem {lam : ℝ} {a0 a1 psi1 : ℝ → ℝ}
    (hslow : IsForwardZeroEigSlowSystem lam a0 a1 psi1)
    (ha0_pos : ∀ s : ℝ, 0 ≤ s → 0 < a0 s) (ha1_pos : ∀ s : ℝ, 0 ≤ s → 0 < a1 s)
    {t t₀ : ℝ} (ht : 0 ≤ t) (ht₀ : 0 ≤ t₀) :
    a1 t = a0 t * Real.exp (Real.log (a1 t₀) - Real.log (a0 t₀)) := by
  have hratio := amplitude_ratio_const_of_forwardSlowSystem hslow
    (fun s hs => (ha0_pos s hs).ne') ht ht₀
  rw [Real.exp_sub, Real.exp_log (ha1_pos t₀ ht₀), Real.exp_log (ha0_pos t₀ ht₀), ← hratio,
    mul_div_cancel₀ _ (ha0_pos t ht).ne']

/-! ### Explicit Closed-Form Benchmark Trajectory -/

/-- Explicit closed-form trajectory starting from `(√2 / 2, 0, √2 / 2)` for `zeroEigSystem lam`. -/
@[expose]
def zeroEigBenchmarkSol (eps lam t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  toEuclid ![(Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * t) * Real.cos (t / eps),
    -(Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * t) * Real.sin (t / eps),
    (Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * t)]

/-- Definitional equation for `zeroEigBenchmarkSol`. -/
theorem zeroEigBenchmarkSol_def (eps lam t : ℝ) :
    zeroEigBenchmarkSol eps lam t =
      toEuclid ![(Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * t) * Real.cos (t / eps),
        -(Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * t) * Real.sin (t / eps),
        (Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * t)] := rfl

/-- First coordinate of `zeroEigBenchmarkSol`. -/
@[simp, grind =]
theorem zeroEigBenchmarkSol_zero (eps lam t : ℝ) :
    zeroEigBenchmarkSol eps lam t 0 =
      (Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * t) * Real.cos (t / eps) := rfl

/-- Second coordinate of `zeroEigBenchmarkSol`. -/
@[simp, grind =]
theorem zeroEigBenchmarkSol_one (eps lam t : ℝ) :
    zeroEigBenchmarkSol eps lam t 1 =
      -(Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * t) * Real.sin (t / eps) := rfl

/-- Third coordinate of `zeroEigBenchmarkSol`. -/
@[simp, grind =]
theorem zeroEigBenchmarkSol_two (eps lam t : ℝ) :
    zeroEigBenchmarkSol eps lam t 2 = (Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * t) := rfl

/-- Initial value `zeroEigBenchmarkSol eps lam 0 = (√2 / 2, 0, √2 / 2)`. -/
@[simp, grind =]
theorem zeroEigBenchmarkSol_init (eps lam : ℝ) :
    zeroEigBenchmarkSol eps lam 0 = toEuclid ![Real.sqrt 2 / 2, 0, Real.sqrt 2 / 2] := by
  ext i; fin_cases i <;> simp

/-- Representation of `zeroEigBenchmarkSol` in amplitude-phase coordinates `zeroEigAnsatz`. -/
theorem zeroEigBenchmarkSol_eq_ansatz (eps lam t : ℝ) :
    zeroEigBenchmarkSol eps lam t =
      zeroEigAnsatz eps (fun s => (Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * s))
        (fun s => (1 / 2 : ℝ) / Real.sqrt (1 + 2 * lam * s)) (fun _ => 0) t := by
  set a0b := fun s => (Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * s)
  set a1b := fun s => (1 / 2 : ℝ) / Real.sqrt (1 + 2 * lam * s)
  have h0 : zeroEigBenchmarkSol eps lam t 0 = zeroEigAnsatz eps a0b a1b (fun _ => 0) t 0 := by
    simp only [zeroEigBenchmarkSol_zero, zeroEigAnsatz_zero, a1b, add_zero]; ring
  have h1 : zeroEigBenchmarkSol eps lam t 1 = zeroEigAnsatz eps a0b a1b (fun _ => 0) t 1 := by
    simp only [zeroEigBenchmarkSol_one, zeroEigAnsatz_one, a1b, add_zero]; ring
  have h2 : zeroEigBenchmarkSol eps lam t 2 = zeroEigAnsatz eps a0b a1b (fun _ => 0) t 2 := by
    simp [a0b]
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

private theorem half_div_sqrt_sq (lam t : ℝ) (hpos : 0 < 1 + 2 * lam * t) :
    ((Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * t)) ^ 2 = (1 / 2 : ℝ) / (1 + 2 * lam * t) := by
  have hsq : Real.sqrt (1 + 2 * lam * t) ^ 2 = 1 + 2 * lam * t := Real.sq_sqrt hpos.le
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc ((Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * t)) ^ 2
      = (Real.sqrt 2 ^ 2 / 4) / Real.sqrt (1 + 2 * lam * t) ^ 2 := by ring
    _ = (1 / 2 : ℝ) / (1 + 2 * lam * t) := by rw [h2, hsq]; norm_num

private theorem hasDerivAt_inv_sqrt_linear {lam t : ℝ} (hpos : 0 < 1 + 2 * lam * t) :
    HasDerivAt (fun s => (Real.sqrt (1 + 2 * lam * s))⁻¹)
      (-lam * (1 + 2 * lam * t)⁻¹ * (Real.sqrt (1 + 2 * lam * t))⁻¹) t := by
  have hlin : HasDerivAt (fun s => 1 + 2 * lam * s) (2 * lam) t :=
    (((hasDerivAt_id t).const_mul (2 * lam)).const_add 1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ => rfl) |>.congr_deriv (mul_one (2 * lam))
  have hsqrt_ne : Real.sqrt (1 + 2 * lam * t) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  convert (hlin.sqrt hpos.ne').inv hsqrt_ne using 1
  rw [Real.sq_sqrt hpos.le]; field_simp [hsqrt_ne, hpos.ne']

/-- Explicit benchmark amplitudes satisfy the forward reduced slow ODE system on `[0, ∞)` whenever
`0 ≤ lam`. -/
theorem isForwardZeroEigSlowSystem_benchmark {lam : ℝ} (hlam : 0 ≤ lam) :
    IsForwardZeroEigSlowSystem lam
      (fun s => (Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * s))
      (fun s => (1 / 2 : ℝ) / Real.sqrt (1 + 2 * lam * s)) (fun _ => 0) := by
  intro t ht
  have hpos : 0 < 1 + 2 * lam * t := by positivity
  have hinv := hasDerivAt_inv_sqrt_linear hpos
  have hsq : Real.sqrt (1 + 2 * lam * t) ^ 2 = 1 + 2 * lam * t := Real.sq_sqrt hpos.le
  have hR : 2 * ((1 / 2 : ℝ) / Real.sqrt (1 + 2 * lam * t)) ^ 2 +
      ((Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * t)) ^ 2 = (1 + 2 * lam * t)⁻¹ := by
    rw [half_div_sqrt_sq lam t hpos]
    calc 2 * ((1 / 2 : ℝ) / Real.sqrt (1 + 2 * lam * t)) ^ 2 + (1 / 2 : ℝ) / (1 + 2 * lam * t)
        = (1 / 2 : ℝ) / Real.sqrt (1 + 2 * lam * t) ^ 2 + (1 / 2 : ℝ) / (1 + 2 * lam * t) := by ring
      _ = (1 + 2 * lam * t)⁻¹ := by rw [hsq]; ring
  refine ⟨?_, (hasDerivAt_const t (0 : ℝ)).hasDerivWithinAt, ?_⟩
  · have ha1 : HasDerivAt (fun s => (1 / 2 : ℝ) / Real.sqrt (1 + 2 * lam * s))
        ((1 / 2 : ℝ) * (-lam * (1 + 2 * lam * t)⁻¹ * (Real.sqrt (1 + 2 * lam * t))⁻¹)) t := by
      simpa only [div_eq_mul_inv] using hinv.const_mul (1 / 2 : ℝ)
    rw [hR]; convert ha1.hasDerivWithinAt using 1; ring
  · have ha0 : HasDerivAt (fun s => (Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * s))
        ((Real.sqrt 2 / 2) * (-lam * (1 + 2 * lam * t)⁻¹ * (Real.sqrt (1 + 2 * lam * t))⁻¹)) t := by
      simpa only [div_eq_mul_inv] using hinv.const_mul (Real.sqrt 2 / 2)
    rw [hR]; convert ha0.hasDerivWithinAt using 1; ring

/-- Pointwise derivative verification for `zeroEigBenchmarkSol` at any `t ≥ 0` (`0 ≤ lam`,
`eps ≠ 0`). -/
theorem hasDerivAt_zeroEigBenchmarkSol (eps : ℝ) (_heps : eps ≠ 0) {lam : ℝ} (hlam : 0 ≤ lam)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (zeroEigBenchmarkSol eps lam)
      (weaklyNonlinearField (zeroEigSystem lam) eps (zeroEigBenchmarkSol eps lam t)) t := by
  have hpos : 0 < 1 + 2 * lam * t := by positivity
  have hinv := hasDerivAt_inv_sqrt_linear hpos
  have hθ : HasDerivAt (fun s => s / eps) (1 / eps) t := (hasDerivAt_id t).div_const eps
  have hnorm : zeroEigBenchmarkSol eps lam t 0 ^ 2 + zeroEigBenchmarkSol eps lam t 1 ^ 2 +
      zeroEigBenchmarkSol eps lam t 2 ^ 2 = (1 + 2 * lam * t)⁻¹ := by
    simp only [zeroEigBenchmarkSol_zero, zeroEigBenchmarkSol_one, zeroEigBenchmarkSol_two]
    calc ((Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * t) * Real.cos (t / eps)) ^ 2 +
          (-(Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * t) * Real.sin (t / eps)) ^ 2 +
          ((Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * t)) ^ 2
        = ((Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * t)) ^ 2 *
            (Real.cos (t / eps) ^ 2 + Real.sin (t / eps) ^ 2) +
          ((Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * t)) ^ 2 := by ring
      _ = (1 + 2 * lam * t)⁻¹ := by
          rw [Real.cos_sq_add_sin_sq, half_div_sqrt_sq lam t hpos]; ring
  rcases weaklyNonlinearField_zeroEigSystem_coords lam eps (zeroEigBenchmarkSol eps lam t)
    with ⟨hf0, hf1, hf2⟩
  rw [hasDerivAt_euclid_iff]; intro i; fin_cases i
  · change HasDerivAt (fun s => zeroEigBenchmarkSol eps lam s 0)
      (weaklyNonlinearField (zeroEigSystem lam) eps (zeroEigBenchmarkSol eps lam t) 0) t
    convert (hinv.const_mul (Real.sqrt 2 / 2)).mul hθ.cos using 1
    · ext s; simp [div_eq_mul_inv]
    · rw [hf0, hnorm]; simp; ring
  · change HasDerivAt (fun s => zeroEigBenchmarkSol eps lam s 1)
      (weaklyNonlinearField (zeroEigSystem lam) eps (zeroEigBenchmarkSol eps lam t) 1) t
    convert (hinv.const_mul (-(Real.sqrt 2 / 2))).mul hθ.sin using 1
    · ext s; simp [div_eq_mul_inv]
    · rw [hf1, hnorm]; simp; ring
  · change HasDerivAt (fun s => zeroEigBenchmarkSol eps lam s 2)
      (weaklyNonlinearField (zeroEigSystem lam) eps (zeroEigBenchmarkSol eps lam t) 2) t
    convert hinv.const_mul (Real.sqrt 2 / 2) using 1
    · ext s; simp [div_eq_mul_inv]
    · rw [hf2, hnorm]; simp; ring

/-- Verification that `zeroEigBenchmarkSol eps lam` solves `IsForwardWeaklyNonlinearSol` on
`[0, ∞)` for any `eps ≠ 0` and `0 < lam`. -/
theorem isForwardWeaklyNonlinearSol_zeroEigBenchmarkSol (eps : ℝ) (heps : eps ≠ 0)
    {lam : ℝ} (hlam : 0 < lam) :
    IsForwardWeaklyNonlinearSol (zeroEigSystem lam) eps (zeroEigBenchmarkSol eps lam) :=
  fun _ ht => (hasDerivAt_zeroEigBenchmarkSol eps heps hlam.le ht).hasDerivWithinAt

/-- Closed-form Lyapunov value `V(y(t)) = (1 / 2) / (1 + 2 * lam * t)` along the benchmark
trajectory. -/
theorem zeroEigBenchmarkSol_lyapunov (eps : ℝ) {lam : ℝ} (hlam : 0 < lam)
    {t : ℝ} (ht : 0 ≤ t) :
    zeroEigLyapunov (zeroEigBenchmarkSol eps lam t) = (1 / 2 : ℝ) / (1 + 2 * lam * t) := by
  have hpos : 0 < 1 + 2 * lam * t := by positivity
  rw [zeroEigLyapunov_apply, zeroEigBenchmarkSol_zero, zeroEigBenchmarkSol_one,
    zeroEigBenchmarkSol_two]
  calc (1 / 2 : ℝ) *
        (((Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * t) * Real.cos (t / eps)) ^ 2 +
          (-(Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * t) * Real.sin (t / eps)) ^ 2 +
          ((Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * t)) ^ 2)
      = (1 / 2 : ℝ) * (((Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * t)) ^ 2 *
          (Real.cos (t / eps) ^ 2 + Real.sin (t / eps) ^ 2) +
          ((Real.sqrt 2 / 2) / Real.sqrt (1 + 2 * lam * t)) ^ 2) := by ring
    _ = (1 / 2 : ℝ) / (1 + 2 * lam * t) := by
          rw [Real.cos_sq_add_sin_sq, half_div_sqrt_sq lam t hpos]; ring

/-- Benchmark witness for the paper's parameter choice `eps = 0.2 / (2 * π)` and `lam = 1`. -/
theorem zeroEigBenchmarkSol_paper_params :
    zeroEigBenchmarkSol ((0.2 : ℝ) / (2 * Real.pi)) 1 0 =
        toEuclid ![Real.sqrt 2 / 2, 0, Real.sqrt 2 / 2] ∧
      IsForwardWeaklyNonlinearSol (zeroEigSystem 1) ((0.2 : ℝ) / (2 * Real.pi))
        (zeroEigBenchmarkSol ((0.2 : ℝ) / (2 * Real.pi)) 1) :=
  ⟨zeroEigBenchmarkSol_init _ _,
    isForwardWeaklyNonlinearSol_zeroEigBenchmarkSol _ (by positivity) zero_lt_one⟩

/-- When `lam = 0` and `eps ≠ 0`, `zeroEigBenchmarkSol eps 0` solves the unperturbed linear system
globally on all of `ℝ`. -/
theorem isWeaklyNonlinearSol_zeroEigBenchmarkSol_zero (eps : ℝ) (_heps : eps ≠ 0) :
    IsWeaklyNonlinearSol (zeroEigSystem 0) eps (zeroEigBenchmarkSol eps 0) := by
  intro t
  have hθ : HasDerivAt (fun s => s / eps) (1 / eps) t := (hasDerivAt_id t).div_const eps
  rcases weaklyNonlinearField_zeroEigSystem_coords 0 eps (zeroEigBenchmarkSol eps 0 t)
    with ⟨hf0, hf1, hf2⟩
  rw [hasDerivAt_euclid_iff]; intro i; fin_cases i
  · change HasDerivAt (fun s => zeroEigBenchmarkSol eps 0 s 0)
      (weaklyNonlinearField (zeroEigSystem 0) eps (zeroEigBenchmarkSol eps 0 t) 0) t
    convert hθ.cos.const_mul (Real.sqrt 2 / 2) using 1
    · ext s; simp
    · rw [hf0]; simp; ring
  · change HasDerivAt (fun s => zeroEigBenchmarkSol eps 0 s 1)
      (weaklyNonlinearField (zeroEigSystem 0) eps (zeroEigBenchmarkSol eps 0 t) 1) t
    convert hθ.sin.const_mul (-(Real.sqrt 2 / 2)) using 1
    · ext s; simp
    · rw [hf1]; simp; ring
  · change HasDerivAt (fun s => zeroEigBenchmarkSol eps 0 s 2)
      (weaklyNonlinearField (zeroEigSystem 0) eps (zeroEigBenchmarkSol eps 0 t) 2) t
    convert hasDerivAt_const t (Real.sqrt 2 / 2) using 1
    · ext s; simp
    · rw [hf2]; ring

attribute [nolint defsWithUnderscore]
  IsForwardWeaklyNonlinearSol IsForwardZeroEigSlowSystem IsZeroEigSlowSystem zeroEigAnsatz
  zeroEigBenchmarkSol zeroEigLinearMatrix zeroEigLyapunov zeroEigNonlinearField zeroEigSystem
  zeroEigVec0 zeroEigVec1

end Papers.arxiv_2606_13807
