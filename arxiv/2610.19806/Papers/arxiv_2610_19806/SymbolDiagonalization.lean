module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roberto Ferretti, Michel Mehrenberger,
   "Stability of the P_2 semi-Lagrangian scheme", arXiv:2610.19806,
   https://arxiv.org/abs/2610.19806. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PaperLib.Analysis.Matrix.Perturbation
public import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
public import Papers.arxiv_2610_19806.SymbolSpectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Diagonalization, Condition Number Bound, and Counterexample for the $\mathbb{P}_2$ Symbol

Formalization of Section 3.1 (Theorem 3.1 and Remark 3.1) of Roberto Ferretti and
Michel Mehrenberger, "Stability of the $\mathbb{P}_2$ semi-Lagrangian scheme"
(`arXiv:2610.19806`, v6), covering:

1. The eigenvector transformation matrix $M_\omega(\lambda)$ (`eigenvectorMatrix`), its
   determinant, invertibility on $\lambda \in [0, 1]$, explicit inverse $M_\omega(\lambda)^{-1}$,
   and the similarity diagonalization
   $\mathcal{A}_\omega(\lambda) =
   M_\omega(\lambda)\,\mathrm{diag}(\rho_1, \rho_2)\,M_\omega(\lambda)^{-1}$.
2. The uniform $L^2$ condition number bound $\kappa_2(M_\omega(\lambda)) \le 100$ and the
   resulting power-stability bound $\|(\mathcal{A}_\omega(\lambda))^n\|_2 \le 100$ for all
   $\lambda \in [0, 1]$, $\omega \in \mathbb{R}$, and $n \in \mathbb{N}$ (Theorem 3.1).
3. The $2 \times 2$ upper-triangular counterexample of Remark 3.1 demonstrating that
   diagonalizability with eigenvalues in $[-1, 1]$ does not alone yield uniform power bounds.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_19806

/-! ### Eigenvector Transformation Matrix $M_\omega(\lambda)$ -/

/-- Second coordinate
$\frac{\rho - L_0(\lambda) - L_2(\lambda)e^{i\omega}}{L_1(\lambda)}$ of an eigenvector of
$\mathcal{A}_\omega(\lambda)$ normalized to have first coordinate $1$. -/
@[expose] noncomputable def eigenvectorCoord (lam omega : ℝ) (rho : ℂ) : ℂ :=
  (rho - (lagrangeP2_0 lam : ℂ) -
      (lagrangeP2_2 lam : ℂ) * Complex.exp (Complex.I * (omega : ℂ))) /
    (lagrangeP2_1 lam : ℂ)

/-- Definitional expansion of `eigenvectorCoord`. -/
theorem eigenvectorCoord_def :
    eigenvectorCoord = fun (lam omega : ℝ) (rho : ℂ) ↦
      (rho - (lagrangeP2_0 lam : ℂ) -
          (lagrangeP2_2 lam : ℂ) * Complex.exp (Complex.I * (omega : ℂ))) /
        (lagrangeP2_1 lam : ℂ) := rfl

/-- Applied evaluation formula for `eigenvectorCoord`. -/
@[simp, grind =]
theorem eigenvectorCoord_apply (lam omega : ℝ) (rho : ℂ) :
    eigenvectorCoord lam omega rho =
      (rho - (lagrangeP2_0 lam : ℂ) -
          (lagrangeP2_2 lam : ℂ) * Complex.exp (Complex.I * (omega : ℂ))) /
        (lagrangeP2_1 lam : ℂ) := rfl

/-- Eigenvector transformation matrix $M_\omega(\lambda)$ diagonalizing
$\mathcal{A}_\omega(\lambda)$ for $\lambda \in [0, 1]$, defined as $I_2$ at $\lambda = 0$ and
by \eqref{eq:m} for $\lambda \ne 0$. -/
@[expose] noncomputable def eigenvectorMatrix (lam omega : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  if lam = 0 then 1
  else Matrix.of ![![1, 1],
    ![eigenvectorCoord lam omega (symbolRoot1 lam omega),
      eigenvectorCoord lam omega (symbolRoot2 lam omega)]]

/-- Definitional expansion of `eigenvectorMatrix`. -/
theorem eigenvectorMatrix_def :
    eigenvectorMatrix = fun (lam omega : ℝ) ↦
      if lam = 0 then 1
      else Matrix.of ![![1, 1],
        ![eigenvectorCoord lam omega (symbolRoot1 lam omega),
          eigenvectorCoord lam omega (symbolRoot2 lam omega)]] := rfl

/-- At Courant number $\lambda = 0$, $M_\omega(0) = I_2$. -/
@[simp]
theorem eigenvectorMatrix_zero (omega : ℝ) : eigenvectorMatrix 0 omega = 1 := by
  simp [eigenvectorMatrix_def]

/-- Matrix form of $M_\omega(\lambda)$ for $\lambda \ne 0$. -/
theorem eigenvectorMatrix_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (omega : ℝ) :
    eigenvectorMatrix lam omega =
      Matrix.of ![![1, 1],
        ![eigenvectorCoord lam omega (symbolRoot1 lam omega),
          eigenvectorCoord lam omega (symbolRoot2 lam omega)]] := by
  rw [eigenvectorMatrix_def]
  exact ite_eq_right_iff.mpr fun h ↦ False.elim (hlam h)

/-- Top-left entry of $M_\omega(\lambda)$ for $\lambda \ne 0$. -/
@[simp]
theorem eigenvectorMatrix_apply_zero_zero_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (omega : ℝ) :
    eigenvectorMatrix lam omega 0 0 = 1 := by
  rw [eigenvectorMatrix_of_ne_zero hlam]; rfl

/-- Top-right entry of $M_\omega(\lambda)$ for $\lambda \ne 0$. -/
@[simp]
theorem eigenvectorMatrix_apply_zero_one_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (omega : ℝ) :
    eigenvectorMatrix lam omega 0 1 = 1 := by
  rw [eigenvectorMatrix_of_ne_zero hlam]; rfl

/-- Bottom-left entry of $M_\omega(\lambda)$ for $\lambda \ne 0$. -/
@[simp]
theorem eigenvectorMatrix_apply_one_zero_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (omega : ℝ) :
    eigenvectorMatrix lam omega 1 0 = eigenvectorCoord lam omega (symbolRoot1 lam omega) := by
  rw [eigenvectorMatrix_of_ne_zero hlam]; rfl

/-- Bottom-right entry of $M_\omega(\lambda)$ for $\lambda \ne 0$. -/
@[simp]
theorem eigenvectorMatrix_apply_one_one_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (omega : ℝ) :
    eigenvectorMatrix lam omega 1 1 = eigenvectorCoord lam omega (symbolRoot2 lam omega) := by
  rw [eigenvectorMatrix_of_ne_zero hlam]; rfl

/-! ### Determinant, Explicit Inverse $M_\omega^{-1}$, and Diagonalization -/

private lemma lagrangeP2_1_pos_of_pos_of_le_one {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) :
    0 < lagrangeP2_1 lam := by
  rw [lagrangeP2_1_apply]
  exact mul_pos hlam0 (by linarith)

/-- Determinant formula
$\det(M_\omega(\lambda)) = \frac{\rho_2(\lambda, \omega) - \rho_1(\lambda, \omega)}{L_1(\lambda)}$
for $\lambda \in (0, 1]$. -/
theorem det_eigenvectorMatrix_of_pos {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (omega : ℝ) :
    (eigenvectorMatrix lam omega).det =
      (symbolRoot2 lam omega - symbolRoot1 lam omega) / (lagrangeP2_1 lam : ℂ) := by
  have _ := hlam1
  have hne : lam ≠ 0 := hlam0.ne'
  simp only [Matrix.det_fin_two, eigenvectorMatrix_apply_zero_zero_of_ne_zero hne,
    eigenvectorMatrix_apply_zero_one_of_ne_zero hne,
    eigenvectorMatrix_apply_one_zero_of_ne_zero hne,
    eigenvectorMatrix_apply_one_one_of_ne_zero hne, eigenvectorCoord_apply]
  ring

/-- For all $\lambda \in [0, 1]$ and $\omega \in \mathbb{R}$, the eigenvector transformation
matrix $M_\omega(\lambda)$ is nonsingular (`IsUnit`). -/
theorem isUnit_eigenvectorMatrix {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (omega : ℝ) :
    IsUnit (eigenvectorMatrix lam omega) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  rcases eq_or_lt_of_le hlam.1 with rfl | hlam0
  · simp
  · rw [det_eigenvectorMatrix_of_pos hlam0 hlam.2 omega]
    have hdiff : symbolRoot2 lam omega - symbolRoot1 lam omega ≠ 0 :=
      sub_ne_zero.mpr ((lemma2_eigenvalues_simple_and_bound hlam omega).1 hlam0).symm
    have hL1 : (lagrangeP2_1 lam : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (lagrangeP2_1_pos_of_pos_of_le_one hlam0 hlam.2).ne'
    exact div_ne_zero hdiff hL1

/-- Explicit inverse formula \eqref{eq:m_minus_1} for $M_\omega(\lambda)^{-1}$ on
$\lambda \in (0, 1]$. -/
theorem eigenvectorMatrix_inv_of_pos {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (omega : ℝ) :
    (eigenvectorMatrix lam omega)⁻¹ =
      ((lagrangeP2_1 lam : ℂ) / (symbolRoot2 lam omega - symbolRoot1 lam omega)) •
        Matrix.of ![![eigenvectorCoord lam omega (symbolRoot2 lam omega), -1],
          ![-eigenvectorCoord lam omega (symbolRoot1 lam omega), 1]] := by
  have hne : lam ≠ 0 := hlam0.ne'
  have hL1 : (lagrangeP2_1 lam : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (lagrangeP2_1_pos_of_pos_of_le_one hlam0 hlam1).ne'
  have hdiff : symbolRoot2 lam omega - symbolRoot1 lam omega ≠ 0 :=
    sub_ne_zero.mpr
      ((lemma2_eigenvalues_simple_and_bound ⟨hlam0.le, hlam1⟩ omega).1 hlam0).symm
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
      Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true, smul_eq_mul,
      eigenvectorMatrix_apply_zero_zero_of_ne_zero hne,
      eigenvectorMatrix_apply_zero_one_of_ne_zero hne,
      eigenvectorMatrix_apply_one_zero_of_ne_zero hne,
      eigenvectorMatrix_apply_one_one_of_ne_zero hne, eigenvectorCoord_apply] <;>
    · field_simp
      ring

private lemma symbolMatrix_mul_eigenvectorMatrix {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (omega : ℝ) :
    symbolMatrix lam omega * eigenvectorMatrix lam omega =
      eigenvectorMatrix lam omega *
        Matrix.diagonal ![symbolRoot1 lam omega, symbolRoot2 lam omega] := by
  rcases eq_or_lt_of_le hlam.1 with rfl | hlam0
  · have hdisc : symbolDiscriminant 0 omega = 0 := by
      rw [symbolDiscriminant_eq_compact]; simp
    have hsqrt : symbolDiscriminantSqrt 0 omega = 0 := by
      rw [symbolDiscriminantSqrt_def]; dsimp only; rw [hdisc, Complex.sqrt_zero]
    have hr1 : symbolRoot1 0 omega = 1 := by simp [symbolRoot1_def, hsqrt]
    have hr2 : symbolRoot2 0 omega = 1 := by simp [symbolRoot2_def, hsqrt]
    have hdiag :
        Matrix.diagonal ![symbolRoot1 0 omega, symbolRoot2 0 omega] =
          (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [hr1, hr2]
    rw [symbolMatrix_zero, eigenvectorMatrix_zero, hdiag, Matrix.one_mul]
  · have hne : lam ≠ 0 := hlam0.ne'
    have hL1 : (lagrangeP2_1 lam : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (lagrangeP2_1_pos_of_pos_of_le_one hlam0 hlam.2).ne'
    have hchar1 :
        symbolRoot1 lam omega ^ 2 -
            Matrix.trace (symbolMatrix lam omega) * symbolRoot1 lam omega +
            Matrix.det (symbolMatrix lam omega) = 0 := by
      rw [← symbolRoot1_add_symbolRoot2 lam omega, ← symbolRoot1_mul_symbolRoot2 lam omega]
      ring
    have hchar2 :
        symbolRoot2 lam omega ^ 2 -
            Matrix.trace (symbolMatrix lam omega) * symbolRoot2 lam omega +
            Matrix.det (symbolMatrix lam omega) = 0 := by
      rw [← symbolRoot1_add_symbolRoot2 lam omega, ← symbolRoot1_mul_symbolRoot2 lam omega]
      ring
    ext i j
    rw [Matrix.mul_diagonal]
    fin_cases i <;> fin_cases j
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta,
        Matrix.cons_val_zero, symbolMatrix_apply_zero_zero,
        symbolMatrix_apply_zero_one, eigenvectorMatrix_apply_zero_zero_of_ne_zero hne,
        eigenvectorMatrix_apply_one_zero_of_ne_zero hne, eigenvectorCoord_apply]
      field_simp
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, symbolMatrix_apply_zero_zero,
        symbolMatrix_apply_zero_one, eigenvectorMatrix_apply_zero_one_of_ne_zero hne,
        eigenvectorMatrix_apply_one_one_of_ne_zero hne, eigenvectorCoord_apply]
      field_simp
      ring
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
        Matrix.cons_val_zero, symbolMatrix_apply_one_zero,
        symbolMatrix_apply_one_one, eigenvectorMatrix_apply_zero_zero_of_ne_zero hne,
        eigenvectorMatrix_apply_one_zero_of_ne_zero hne, eigenvectorCoord_apply]
      have hquad :
          (symbolMatrix lam omega 1 0 * (lagrangeP2_1 lam : ℂ) +
              symbolMatrix lam omega 1 1 *
                (symbolRoot1 lam omega - (lagrangeP2_0 lam : ℂ) -
                  (lagrangeP2_2 lam : ℂ) * Complex.exp (Complex.I * (omega : ℂ)))) -
            (symbolRoot1 lam omega - (lagrangeP2_0 lam : ℂ) -
              (lagrangeP2_2 lam : ℂ) * Complex.exp (Complex.I * (omega : ℂ))) *
              symbolRoot1 lam omega =
          -(symbolRoot1 lam omega ^ 2 -
              Matrix.trace (symbolMatrix lam omega) * symbolRoot1 lam omega +
              Matrix.det (symbolMatrix lam omega)) := by
        simp only [Matrix.trace_fin_two, Matrix.det_fin_two, symbolMatrix_apply_zero_zero,
          symbolMatrix_apply_zero_one, symbolMatrix_apply_one_zero, symbolMatrix_apply_one_one]
        ring
      have hnum :
          symbolMatrix lam omega 1 0 * (lagrangeP2_1 lam : ℂ) +
              symbolMatrix lam omega 1 1 *
                (symbolRoot1 lam omega - (lagrangeP2_0 lam : ℂ) -
                  (lagrangeP2_2 lam : ℂ) * Complex.exp (Complex.I * (omega : ℂ))) =
            (symbolRoot1 lam omega - (lagrangeP2_0 lam : ℂ) -
              (lagrangeP2_2 lam : ℂ) * Complex.exp (Complex.I * (omega : ℂ))) *
              symbolRoot1 lam omega := by
        linear_combination hquad - hchar1
      simp only [symbolMatrix_apply_one_zero, symbolMatrix_apply_one_one] at hnum
      field_simp
      linear_combination hnum
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Fin.mk_one,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, symbolMatrix_apply_one_zero,
        symbolMatrix_apply_one_one, eigenvectorMatrix_apply_zero_one_of_ne_zero hne,
        eigenvectorMatrix_apply_one_one_of_ne_zero hne, eigenvectorCoord_apply]
      have hquad :
          (symbolMatrix lam omega 1 0 * (lagrangeP2_1 lam : ℂ) +
              symbolMatrix lam omega 1 1 *
                (symbolRoot2 lam omega - (lagrangeP2_0 lam : ℂ) -
                  (lagrangeP2_2 lam : ℂ) * Complex.exp (Complex.I * (omega : ℂ)))) -
            (symbolRoot2 lam omega - (lagrangeP2_0 lam : ℂ) -
              (lagrangeP2_2 lam : ℂ) * Complex.exp (Complex.I * (omega : ℂ))) *
              symbolRoot2 lam omega =
          -(symbolRoot2 lam omega ^ 2 -
              Matrix.trace (symbolMatrix lam omega) * symbolRoot2 lam omega +
              Matrix.det (symbolMatrix lam omega)) := by
        simp only [Matrix.trace_fin_two, Matrix.det_fin_two, symbolMatrix_apply_zero_zero,
          symbolMatrix_apply_zero_one, symbolMatrix_apply_one_zero, symbolMatrix_apply_one_one]
        ring
      have hnum :
          symbolMatrix lam omega 1 0 * (lagrangeP2_1 lam : ℂ) +
              symbolMatrix lam omega 1 1 *
                (symbolRoot2 lam omega - (lagrangeP2_0 lam : ℂ) -
                  (lagrangeP2_2 lam : ℂ) * Complex.exp (Complex.I * (omega : ℂ))) =
            (symbolRoot2 lam omega - (lagrangeP2_0 lam : ℂ) -
              (lagrangeP2_2 lam : ℂ) * Complex.exp (Complex.I * (omega : ℂ))) *
              symbolRoot2 lam omega := by
        linear_combination hquad - hchar2
      simp only [symbolMatrix_apply_one_zero, symbolMatrix_apply_one_one] at hnum
      field_simp
      linear_combination hnum

/-- **Equation \eqref{eq:A_omega}**: For all $\lambda \in [0, 1]$ and $\omega \in \mathbb{R}$,
$\mathcal{A}_\omega(\lambda) =
M_\omega(\lambda)\,\mathrm{diag}(\rho_1, \rho_2)\,M_\omega(\lambda)^{-1}$. -/
theorem symbolMatrix_eq_conj_diagonal {lam : ℝ} (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (omega : ℝ) :
    symbolMatrix lam omega =
      eigenvectorMatrix lam omega *
        Matrix.diagonal ![symbolRoot1 lam omega, symbolRoot2 lam omega] *
        (eigenvectorMatrix lam omega)⁻¹ := by
  have hM := isUnit_eigenvectorMatrix hlam omega
  have hdetM : IsUnit (eigenvectorMatrix lam omega).det :=
    (eigenvectorMatrix lam omega).isUnit_iff_isUnit_det.mp hM
  calc symbolMatrix lam omega
      = symbolMatrix lam omega *
          (eigenvectorMatrix lam omega * (eigenvectorMatrix lam omega)⁻¹) := by
          rw [Matrix.mul_nonsing_inv _ hdetM, Matrix.mul_one]
    _ = (symbolMatrix lam omega * eigenvectorMatrix lam omega) *
          (eigenvectorMatrix lam omega)⁻¹ := by
          rw [Matrix.mul_assoc]
    _ = eigenvectorMatrix lam omega *
          Matrix.diagonal ![symbolRoot1 lam omega, symbolRoot2 lam omega] *
          (eigenvectorMatrix lam omega)⁻¹ := by
          rw [symbolMatrix_mul_eigenvectorMatrix hlam omega]

/-! ### Power Bound and Uniform Condition Number Bound (Theorem 3.1) -/

/-- Exact power diagonalization formula
$(\mathcal{A}_\omega(\lambda))^n =
M_\omega(\lambda)\,\mathrm{diag}(\rho_1^n, \rho_2^n)\,M_\omega(\lambda)^{-1}$
for $\lambda \in [0, 1]$, $\omega \in \mathbb{R}$, and $n \in \mathbb{N}$. -/
theorem symbolMatrix_pow_eq_conj_diagonal {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (omega : ℝ) (n : ℕ) :
    (symbolMatrix lam omega) ^ n =
      eigenvectorMatrix lam omega *
        Matrix.diagonal ![symbolRoot1 lam omega ^ n, symbolRoot2 lam omega ^ n] *
        (eigenvectorMatrix lam omega)⁻¹ := by
  have hM := isUnit_eigenvectorMatrix hlam omega
  have hdetM : IsUnit (eigenvectorMatrix lam omega).det :=
    (eigenvectorMatrix lam omega).isUnit_iff_isUnit_det.mp hM
  induction n with
  | zero =>
    have hdiag :
        Matrix.diagonal ![symbolRoot1 lam omega ^ 0, symbolRoot2 lam omega ^ 0] =
          (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    rw [pow_zero, hdiag, Matrix.mul_one, Matrix.mul_nonsing_inv _ hdetM]
  | succ n ih =>
    rw [pow_succ, ih, symbolMatrix_eq_conj_diagonal hlam omega]
    have hdiag_mul :
        Matrix.diagonal ![symbolRoot1 lam omega ^ n, symbolRoot2 lam omega ^ n] *
            Matrix.diagonal ![symbolRoot1 lam omega, symbolRoot2 lam omega] =
          Matrix.diagonal ![symbolRoot1 lam omega ^ (n + 1), symbolRoot2 lam omega ^ (n + 1)] := by
      rw [Matrix.diagonal_mul_diagonal]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [pow_succ]
    calc eigenvectorMatrix lam omega *
            Matrix.diagonal ![symbolRoot1 lam omega ^ n, symbolRoot2 lam omega ^ n] *
            (eigenvectorMatrix lam omega)⁻¹ *
            (eigenvectorMatrix lam omega *
              Matrix.diagonal ![symbolRoot1 lam omega, symbolRoot2 lam omega] *
              (eigenvectorMatrix lam omega)⁻¹)
        = eigenvectorMatrix lam omega *
            Matrix.diagonal ![symbolRoot1 lam omega ^ n, symbolRoot2 lam omega ^ n] *
            ((eigenvectorMatrix lam omega)⁻¹ * eigenvectorMatrix lam omega) *
            Matrix.diagonal ![symbolRoot1 lam omega, symbolRoot2 lam omega] *
            (eigenvectorMatrix lam omega)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = eigenvectorMatrix lam omega *
            (Matrix.diagonal ![symbolRoot1 lam omega ^ n, symbolRoot2 lam omega ^ n] *
              Matrix.diagonal ![symbolRoot1 lam omega, symbolRoot2 lam omega]) *
            (eigenvectorMatrix lam omega)⁻¹ := by
            rw [Matrix.nonsing_inv_mul _ hdetM, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = eigenvectorMatrix lam omega *
            Matrix.diagonal ![symbolRoot1 lam omega ^ (n + 1), symbolRoot2 lam omega ^ (n + 1)] *
            (eigenvectorMatrix lam omega)⁻¹ := by
            rw [hdiag_mul]

section OperatorNormBounds
open scoped Matrix.Norms.L2Operator

/-- Power norm bound $\|(\mathcal{A}_\omega(\lambda))^n\|_2 \le \kappa_2(M_\omega(\lambda))$ for
all $\lambda \in [0, 1]$, $\omega \in \mathbb{R}$, and $n \in \mathbb{N}$. -/
theorem l2_opNorm_symbolMatrix_pow_le_l2CondNumber {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (omega : ℝ) (n : ℕ) :
    ‖(symbolMatrix lam omega) ^ n‖ ≤ (eigenvectorMatrix lam omega).l2CondNumber := by
  rw [symbolMatrix_pow_eq_conj_diagonal hlam omega n, Matrix.l2CondNumber_def]
  have hdiag :
      ‖Matrix.diagonal ![symbolRoot1 lam omega ^ n, symbolRoot2 lam omega ^ n]‖ ≤ 1 := by
    rw [Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    fin_cases i
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (lemma3_eigenvalues_modulus_le_one hlam omega).1
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (lemma3_eigenvalues_modulus_le_one hlam omega).2
  calc ‖eigenvectorMatrix lam omega *
          Matrix.diagonal ![symbolRoot1 lam omega ^ n, symbolRoot2 lam omega ^ n] *
          (eigenvectorMatrix lam omega)⁻¹‖
      ≤ ‖eigenvectorMatrix lam omega *
          Matrix.diagonal ![symbolRoot1 lam omega ^ n, symbolRoot2 lam omega ^ n]‖ *
          ‖(eigenvectorMatrix lam omega)⁻¹‖ := norm_mul_le _ _
    _ ≤ (‖eigenvectorMatrix lam omega‖ *
          ‖Matrix.diagonal ![symbolRoot1 lam omega ^ n, symbolRoot2 lam omega ^ n]‖) *
          ‖(eigenvectorMatrix lam omega)⁻¹‖ := by
          gcongr
          exact norm_mul_le _ _
    _ ≤ (‖eigenvectorMatrix lam omega‖ * 1) * ‖(eigenvectorMatrix lam omega)⁻¹‖ := by
          gcongr
    _ = ‖eigenvectorMatrix lam omega‖ * ‖(eigenvectorMatrix lam omega)⁻¹‖ := by ring

private lemma norm_eigenvectorCoord_le {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1)
    (omega : ℝ) {rho : ℂ} (hrho : ‖rho - 1‖ ≤ (2 + Real.sqrt 7) / 2 * lam) :
    ‖eigenvectorCoord lam omega rho‖ ≤ 3 + Real.sqrt 7 / 2 := by
  rw [eigenvectorCoord_apply, norm_div]
  have hnum_split :
      rho - (lagrangeP2_0 lam : ℂ) -
          (lagrangeP2_2 lam : ℂ) * Complex.exp (Complex.I * (omega : ℂ)) =
        (rho - 1) + ((1 - lagrangeP2_0 lam : ℝ) : ℂ) -
          (lagrangeP2_2 lam : ℂ) * Complex.exp (Complex.I * (omega : ℂ)) := by
    push_cast
    ring
  have h1L0 : ‖((1 - lagrangeP2_0 lam : ℝ) : ℂ)‖ ≤ (3 / 2 : ℝ) * lam := by
    rw [Complex.norm_real, Real.norm_eq_abs, lagrangeP2_0_apply, abs_le]
    constructor <;> nlinarith
  have hL2 :
      ‖(lagrangeP2_2 lam : ℂ) * Complex.exp (Complex.I * (omega : ℂ))‖ ≤ (1 / 2 : ℝ) * lam := by
    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one, Complex.norm_real, Real.norm_eq_abs,
      lagrangeP2_2_apply, abs_le]
    constructor <;> nlinarith
  have hnum :
      ‖rho - (lagrangeP2_0 lam : ℂ) -
          (lagrangeP2_2 lam : ℂ) * Complex.exp (Complex.I * (omega : ℂ))‖ ≤
        (3 + Real.sqrt 7 / 2) * lam := by
    rw [hnum_split]
    have htri1 := norm_sub_le ((rho - 1) + ((1 - lagrangeP2_0 lam : ℝ) : ℂ))
      ((lagrangeP2_2 lam : ℂ) * Complex.exp (Complex.I * (omega : ℂ)))
    have htri2 := norm_add_le (rho - 1) ((1 - lagrangeP2_0 lam : ℝ) : ℂ)
    linarith
  have hL1_pos : 0 < lagrangeP2_1 lam := lagrangeP2_1_pos_of_pos_of_le_one hlam0 hlam1
  have hL1_ge : lam ≤ lagrangeP2_1 lam := by
    rw [lagrangeP2_1_apply]
    nlinarith
  have hden : ‖(lagrangeP2_1 lam : ℂ)‖ = lagrangeP2_1 lam := by
    rw [Complex.norm_real, Real.norm_of_nonneg hL1_pos.le]
  rw [hden]
  calc ‖rho - (lagrangeP2_0 lam : ℂ) -
          (lagrangeP2_2 lam : ℂ) * Complex.exp (Complex.I * (omega : ℂ))‖ / lagrangeP2_1 lam
      ≤ ((3 + Real.sqrt 7 / 2) * lam) / lam :=
        div_le_div₀ (by positivity) hnum hlam0 hL1_ge
    _ = 3 + Real.sqrt 7 / 2 := mul_div_cancel_right₀ _ hlam0.ne'

/-- Uniform bound on the $(2, 1)$ entry of $M_\omega(\lambda)$ for $\lambda \in (0, 1]$. -/
theorem norm_eigenvectorCoord_symbolRoot1_le {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (omega : ℝ) :
    ‖eigenvectorCoord lam omega (symbolRoot1 lam omega)‖ ≤ 3 + Real.sqrt 7 / 2 :=
  norm_eigenvectorCoord_le hlam0 hlam1 omega
    (lemma2_eigenvalues_simple_and_bound ⟨hlam0.le, hlam1⟩ omega).2.1

/-- Uniform bound on the $(2, 2)$ entry of $M_\omega(\lambda)$ for $\lambda \in (0, 1]$. -/
theorem norm_eigenvectorCoord_symbolRoot2_le {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (omega : ℝ) :
    ‖eigenvectorCoord lam omega (symbolRoot2 lam omega)‖ ≤ 3 + Real.sqrt 7 / 2 :=
  norm_eigenvectorCoord_le hlam0 hlam1 omega
    (lemma2_eigenvalues_simple_and_bound ⟨hlam0.le, hlam1⟩ omega).2.2

/-- Uniform bound on the prefactor $\frac{L_1(\lambda)}{\rho_2 - \rho_1}$ of
$M_\omega(\lambda)^{-1}$ for $\lambda \in (0, 1]$. -/
theorem norm_lagrangeP2_1_div_root_diff_le {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (omega : ℝ) :
    ‖(lagrangeP2_1 lam : ℂ) / (symbolRoot2 lam omega - symbolRoot1 lam omega)‖ ≤ 1 := by
  rw [norm_div]
  have hL1_pos : 0 < lagrangeP2_1 lam := lagrangeP2_1_pos_of_pos_of_le_one hlam0 hlam1
  have hL1_le : lagrangeP2_1 lam ≤ 2 * lam := by
    rw [lagrangeP2_1_apply]
    nlinarith
  have hsep : 2 * lam ≤ ‖symbolRoot2 lam omega - symbolRoot1 lam omega‖ :=
    (norm_symbolRoot2_sub_symbolRoot1_bounds ⟨hlam0.le, hlam1⟩ omega).1
  rw [Complex.norm_real, Real.norm_of_nonneg hL1_pos.le]
  exact (div_le_one (by linarith)).mpr (hL1_le.trans hsep)

private lemma l2_opNorm_eigenvectorMatrix_le_of_pos {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (omega : ℝ) :
    ‖eigenvectorMatrix lam omega‖ ≤ 10 := by
  have hne : lam ≠ 0 := hlam0.ne'
  have hsqrt7 : Real.sqrt 7 ≤ 3 := by
    calc Real.sqrt 7 ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 3 := Real.sqrt_sq (by norm_num)
  have hy1 : ‖eigenvectorCoord lam omega (symbolRoot1 lam omega)‖ ≤ 5 := by
    linarith [norm_eigenvectorCoord_symbolRoot1_le hlam0 hlam1 omega]
  have hy2 : ‖eigenvectorCoord lam omega (symbolRoot2 lam omega)‖ ≤ 5 := by
    linarith [norm_eigenvectorCoord_symbolRoot2_le hlam0 hlam1 omega]
  have hfrob := (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul
    (eigenvectorMatrix lam omega)).1
  have hsum :
      ∑ i : Fin 2, ∑ j : Fin 2, ‖eigenvectorMatrix lam omega i j‖ ^ 2 ≤ 10 ^ 2 := by
    simp only [Fin.sum_univ_two,
      eigenvectorMatrix_apply_zero_zero_of_ne_zero hne,
      eigenvectorMatrix_apply_zero_one_of_ne_zero hne,
      eigenvectorMatrix_apply_one_zero_of_ne_zero hne,
      eigenvectorMatrix_apply_one_one_of_ne_zero hne, norm_one]
    nlinarith [norm_nonneg (eigenvectorCoord lam omega (symbolRoot1 lam omega)),
      norm_nonneg (eigenvectorCoord lam omega (symbolRoot2 lam omega))]
  calc ‖eigenvectorMatrix lam omega‖
      ≤ Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖eigenvectorMatrix lam omega i j‖ ^ 2) := hfrob
    _ ≤ Real.sqrt (10 ^ 2) := Real.sqrt_le_sqrt hsum
    _ = 10 := Real.sqrt_sq (by norm_num)

private lemma l2_opNorm_eigenvectorMatrix_inv_le_of_pos {lam : ℝ}
    (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (omega : ℝ) :
    ‖(eigenvectorMatrix lam omega)⁻¹‖ ≤ 10 := by
  have hsqrt7 : Real.sqrt 7 ≤ 3 := by
    calc Real.sqrt 7 ≤ Real.sqrt (3 ^ 2) := Real.sqrt_le_sqrt (by norm_num)
      _ = 3 := Real.sqrt_sq (by norm_num)
  have hy1 : ‖eigenvectorCoord lam omega (symbolRoot1 lam omega)‖ ≤ 5 := by
    linarith [norm_eigenvectorCoord_symbolRoot1_le hlam0 hlam1 omega]
  have hy2 : ‖eigenvectorCoord lam omega (symbolRoot2 lam omega)‖ ≤ 5 := by
    linarith [norm_eigenvectorCoord_symbolRoot2_le hlam0 hlam1 omega]
  let N : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of ![![eigenvectorCoord lam omega (symbolRoot2 lam omega), -1],
      ![-eigenvectorCoord lam omega (symbolRoot1 lam omega), 1]]
  have hfrob := (Matrix.l2_opNorm_le_sqrt_sum_norm_sq_and_le_sqrt_rank_mul N).1
  have hsum : ∑ i : Fin 2, ∑ j : Fin 2, ‖N i j‖ ^ 2 ≤ 10 ^ 2 := by
    simp only [N, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, norm_neg, norm_one]
    nlinarith [norm_nonneg (eigenvectorCoord lam omega (symbolRoot1 lam omega)),
      norm_nonneg (eigenvectorCoord lam omega (symbolRoot2 lam omega))]
  have hN : ‖N‖ ≤ 10 := by
    calc ‖N‖ ≤ Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, ‖N i j‖ ^ 2) := hfrob
      _ ≤ Real.sqrt (10 ^ 2) := Real.sqrt_le_sqrt hsum
      _ = 10 := Real.sqrt_sq (by norm_num)
  rw [eigenvectorMatrix_inv_of_pos hlam0 hlam1 omega, norm_smul]
  have hc := norm_lagrangeP2_1_div_root_diff_le hlam0 hlam1 omega
  nlinarith [norm_nonneg N,
    norm_nonneg ((lagrangeP2_1 lam : ℂ) / (symbolRoot2 lam omega - symbolRoot1 lam omega))]

/-- Uniform condition number bound $\kappa_2(M_\omega(\lambda)) \le 100$ for all
$\lambda \in [0, 1]$ and $\omega \in \mathbb{R}$. -/
theorem l2CondNumber_eigenvectorMatrix_le {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (omega : ℝ) :
    (eigenvectorMatrix lam omega).l2CondNumber ≤ 100 := by
  rcases eq_or_lt_of_le hlam.1 with rfl | hlam0
  · rw [eigenvectorMatrix_zero, Matrix.l2CondNumber_one]
    norm_num
  · rw [Matrix.l2CondNumber_def]
    have hM := l2_opNorm_eigenvectorMatrix_le_of_pos hlam0 hlam.2 omega
    have hMinv := l2_opNorm_eigenvectorMatrix_inv_le_of_pos hlam0 hlam.2 omega
    nlinarith [norm_nonneg (eigenvectorMatrix lam omega),
      norm_nonneg (eigenvectorMatrix lam omega)⁻¹]

/-- **Theorem 3.1**: For every $\lambda \in [0, 1]$ and
$\omega \in \mathbb{R}$, there exists an invertible $M_\omega \in \mathcal{M}_2(\mathbb{C})$ such
that $\mathcal{A}_\omega(\lambda) = M_\omega\,\mathrm{diag}(\rho_1, \rho_2)\,M_\omega^{-1}$,
$\|(\mathcal{A}_\omega(\lambda))^n\|_2 \le \kappa_2(M_\omega)$ for all $n \in \mathbb{N}$, and
$\kappa_2(M_\omega) \le 100$ (so $\|(\mathcal{A}_\omega(\lambda))^n\|_2 \le 100$). -/
theorem theorem1_symbol_diagonalization_and_stability {lam : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (omega : ℝ) :
    ∃ M : Matrix (Fin 2) (Fin 2) ℂ,
      IsUnit M ∧
        symbolMatrix lam omega =
          M * Matrix.diagonal ![symbolRoot1 lam omega, symbolRoot2 lam omega] * M⁻¹ ∧
        (∀ n : ℕ, ‖(symbolMatrix lam omega) ^ n‖ ≤ M.l2CondNumber) ∧
        M.l2CondNumber ≤ 100 ∧
        ∀ n : ℕ, ‖(symbolMatrix lam omega) ^ n‖ ≤ 100 :=
  ⟨eigenvectorMatrix lam omega,
    isUnit_eigenvectorMatrix hlam omega,
    symbolMatrix_eq_conj_diagonal hlam omega,
    fun n ↦ l2_opNorm_symbolMatrix_pow_le_l2CondNumber hlam omega n,
    l2CondNumber_eigenvectorMatrix_le hlam omega,
    fun n ↦ (l2_opNorm_symbolMatrix_pow_le_l2CondNumber hlam omega n).trans
      (l2CondNumber_eigenvectorMatrix_le hlam omega)⟩

end OperatorNormBounds

/-! ### Remark 3.1 Counterexample -/

/-- Counterexample matrix
$A(\lambda) = \begin{pmatrix} 1 - \lambda^2 & \lambda \\ 0 & 1 \end{pmatrix}$
from Remark 3.1 (`SL_P2_v6.tex:688–691`), illustrating that diagonalizability with eigenvalues in
$[-1, 1]$ is insufficient for uniform power boundedness. -/
@[expose] noncomputable def remark1Counterexample (lam : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![((1 - lam ^ 2 : ℝ) : ℂ), (lam : ℂ)], ![0, 1]]

/-- Definitional expansion of `remark1Counterexample`. -/
theorem remark1Counterexample_def :
    remark1Counterexample = fun (lam : ℝ) ↦
      Matrix.of ![![((1 - lam ^ 2 : ℝ) : ℂ), (lam : ℂ)], ![0, 1]] := rfl

/-- Applied entry evaluation of `remark1Counterexample`. -/
@[simp, grind =]
theorem remark1Counterexample_apply (lam : ℝ) (i j : Fin 2) :
    remark1Counterexample lam i j =
      Matrix.of ![![((1 - lam ^ 2 : ℝ) : ℂ), (lam : ℂ)], ![0, 1]] i j := rfl

/-- For every $\lambda \in (0, 1]$, `remark1Counterexample lam` is diagonalizable over $\mathbb{C}$
with eigenvalues $1 - \lambda^2$ and $1$, both of modulus at most $1$. -/
theorem remark1Counterexample_diagonalizable_and_eigenvalues {lam : ℝ}
    (hlam : lam ∈ Set.Ioc (0 : ℝ) 1) :
    (∃ M : Matrix (Fin 2) (Fin 2) ℂ,
      IsUnit M ∧
        remark1Counterexample lam =
          M * Matrix.diagonal ![((1 - lam ^ 2 : ℝ) : ℂ), 1] * M⁻¹) ∧
      ‖((1 - lam ^ 2 : ℝ) : ℂ)‖ ≤ 1 ∧
      ‖(1 : ℂ)‖ ≤ 1 := by
  have hlam_c : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.1.ne'
  refine ⟨?_, ?_, ?_⟩
  · let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![1, 1], ![0, (lam : ℂ)]]
    let Minv : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![1, -((lam : ℂ)⁻¹)], ![0, (lam : ℂ)⁻¹]]
    have hMM : M * Minv = 1 := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp only [M, Minv, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta, Fin.mk_one,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply_eq,
          Matrix.one_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true] <;>
        · field_simp
          ring
    have hM_unit : IsUnit M :=
      M.isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr (by
        simp only [M, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one]
        ring_nf
        exact hlam_c))
    have hMinv_eq : M⁻¹ = Minv := Matrix.inv_eq_right_inv hMM
    refine ⟨M, hM_unit, ?_⟩
    rw [hMinv_eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [remark1Counterexample_apply, M, Minv, Matrix.mul_apply, Fin.sum_univ_two,
        Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.diagonal_apply_eq,
        Matrix.diagonal_apply_ne, ne_eq, zero_ne_one, one_ne_zero, not_false_eq_true,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      · push_cast
        field_simp
        ring
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith [hlam.1, hlam.2]
  · rw [norm_one]

/-- Explicit $n$-th power of `remark1Counterexample lam`:
$A(\lambda)^n = \begin{pmatrix} (1 - \lambda^2)^n &
\frac{1 - (1 - \lambda^2)^n}{\lambda} \\ 0 & 1 \end{pmatrix}$. -/
theorem remark1Counterexample_pow (lam : ℝ) (n : ℕ) :
    (remark1Counterexample lam) ^ n =
      Matrix.of ![![(((1 - lam ^ 2) ^ n : ℝ) : ℂ),
        (((1 - (1 - lam ^ 2) ^ n) / lam : ℝ) : ℂ)], ![0, 1]] := by
  induction n with
  | zero =>
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [remark1Counterexample_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.zero_eta,
        Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      · push_cast
        field_simp
        ring

section Remark1Norm
open scoped Matrix.Norms.L2Operator

/-- **Remark 3.1**: For every bound $B \in \mathbb{R}$, there exist $\lambda \in (0, 1]$ and
$n \in \mathbb{N}$ such that $B < \|A(\lambda)^n\|_2$. -/
theorem remark1_unbounded_powers (B : ℝ) :
    ∃ lam ∈ Set.Ioc (0 : ℝ) 1, ∃ n : ℕ, B < ‖(remark1Counterexample lam) ^ n‖ := by
  let M : ℝ := max B 1 + 1
  have hM1 : 1 < M := by linarith [le_max_right B 1]
  have hBM : B < M := by linarith [le_max_left B 1]
  let lam : ℝ := 1 / (2 * M)
  have hlam_pos : 0 < lam := by positivity
  have hlam_lt_half : lam < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hlam_le_one : lam ≤ 1 := by linarith
  have hbase_lt_one : 1 - lam ^ 2 < 1 := by nlinarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 2) hbase_lt_one
  refine ⟨lam, ⟨hlam_pos, hlam_le_one⟩, n, ?_⟩
  have hnum_gt : 1 / 2 < 1 - (1 - lam ^ 2) ^ n := by linarith
  have hentry_gt : M < (1 - (1 - lam ^ 2) ^ n) / lam := by
    have hdiv : (1 / 2) / lam < (1 - (1 - lam ^ 2) ^ n) / lam :=
      div_lt_div_of_pos_right hnum_gt hlam_pos
    have hhalf_div : (1 / 2) / lam = M := by
      simp only [lam]
      field_simp
    linarith
  have hentry_le_norm :
      (1 - (1 - lam ^ 2) ^ n) / lam ≤ ‖((remark1Counterexample lam) ^ n) 0 1‖ := by
    rw [remark1Counterexample_pow lam n]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact le_abs_self _
  exact hBM.trans (hentry_gt.trans_le (hentry_le_norm.trans
    (Matrix.norm_apply_le_l2_opNorm ((remark1Counterexample lam) ^ n) 0 1)))

/-- Combined statement of **Remark 3.1** (`SL_P2_v6.tex:684–708`): `remark1Counterexample lam` is
diagonalizable with eigenvalues of modulus at most $1$ for every $\lambda \in (0, 1]$, yet its
powers have unbounded $L^2$ operator norm. -/
theorem remark1_counterexample_matrix :
    (∀ {lam : ℝ}, lam ∈ Set.Ioc (0 : ℝ) 1 →
      (∃ M : Matrix (Fin 2) (Fin 2) ℂ,
        IsUnit M ∧
          remark1Counterexample lam =
            M * Matrix.diagonal ![((1 - lam ^ 2 : ℝ) : ℂ), 1] * M⁻¹) ∧
        ‖((1 - lam ^ 2 : ℝ) : ℂ)‖ ≤ 1 ∧
        ‖(1 : ℂ)‖ ≤ 1) ∧
      ∀ B : ℝ, ∃ lam ∈ Set.Ioc (0 : ℝ) 1, ∃ n : ℕ, B < ‖(remark1Counterexample lam) ^ n‖ :=
  ⟨fun hlam ↦ remark1Counterexample_diagonalizable_and_eigenvalues hlam,
    remark1_unbounded_powers⟩

end Remark1Norm

end Papers.arxiv_2610_19806
