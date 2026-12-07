module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilya Archakov, Peter Reinhard Hansen, "Fast
   inversion of the generalized Fisher transformation of correlation matrices", arXiv:2609.19028
   (v2), https://arxiv.org/abs/2609.19028v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_19028.Defs
public import Papers.arxiv_2609_19028.QuadratureAndVariants
public import Papers.arxiv_2609_19028.SpectralBounds
public import Papers.arxiv_2609_19028.Variational

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Normed.Algebra.MatrixExponential
import PaperLib.Analysis.Matrix.GoldenThompsonExt

/-!
# Algorithmic Identities, Scale Normalization, and Fixed-Point Descent

Formalization of the structural properties underlying the fast inverse generalized Fisher
transformation algorithm:

1. **Daleckii--Krein Hessian-vector and directional derivative formulas**:
   $H(x) v = \mathrm{diag}(Q (L \circ (Q^{\mathsf{T}} \mathrm{diag}(v) Q)) Q^{\mathsf{T}})$ and
   $D(\mathrm{diag}(e^A))[\Delta A] =
   \mathrm{diag}(Q (L \circ (Q^{\mathsf{T}} \Delta A Q)) Q^{\mathsf{T}})$ from any orthogonal
   eigendecomposition $A[x; z] = Q \mathrm{diag}(\lambda) Q^{\mathsf{T}}$ and divided-difference
   matrix $L_{kl} = L(\lambda_k, \lambda_l)$.
2. **Shift equivariance and exactness along $\mathbf{1}$**:
   $e^{A[x + c\mathbf{1}; z]} = e^c e^{A[x; z]}$, $\ell(x + c\mathbf{1}) = \ell(x) + c\mathbf{1}$,
   $H(x + c\mathbf{1}) = e^c H(x)$, Fréchet derivative $\mathrm{D}\ell(x) = D(x)^{-1} H(x)$,
   fixed-point Jacobian $I - D(x)^{-1} H(x)$, shift invariance of the log-residual Jacobian
   $D(x)^{-1} H(x)$, the eigenvector identity $D(x)^{-1} H(x)\mathbf{1} = \mathbf{1}$, and exact
   one-step recovery of $x^*(z)$ from $x^*(z) + c\mathbf{1}$ by the log-residual Newton step
   $\delta = -c\mathbf{1}$ versus $\delta_g = -(1 - e^{-c})\mathbf{1}$ for the gradient system.
3. **Trace scale normalization**:
   for $s(x) = \log(\mathrm{tr}(e^{A[x; z]}) / n)$ and $N(x) = x - s(x)\mathbf{1}$, the identities
   $\mathrm{tr}(e^{A[N(x); z]}) = n$,
   $f(x) - f(N(x)) = n(e^{s(x)} - 1 - s(x)) \ge 0$,
   $\lambda_{\max}(A[N(x); z]) \le \log n$, and $f(N(x)) = n - \mathbf{1}' N(x)$.
4. **Global fixed-point descent inequality**:
   $f(x - \ell(x)) \le f(x) - V(x)$ via the Golden--Thompson trace inequality, with strict
   positivity $V(x) > 0$ and strict decrease $f(x - \ell(x)) < f(x)$ whenever $x \ne x^*(z)$.

## Main declarations

- `dividedDiffMatrix`, `dividedDiffMatrix_def`, `dividedDiffMatrix_apply`,
  `isSymm_dividedDiffMatrix`: divided-difference matrix $L_{kl} = L(\lambda_k, \lambda_l)$.
- `hessianMat_mulVec_eq_daleckiiKrein`, `frechetDiagExp_eq_daleckiiKrein`,
  `hasDerivAt_matExp_diag_daleckiiKrein`: Daleckii--Krein formulas for $H(x)v$ and the
  directional derivative of $\mathrm{diag}(e^A)$.
- `matExp_symmWithDiag_add_const`, `logDiagResidual_add_const`, `hessianMat_add_const`,
  `logResidualJacobian`, `hasFDerivAt_logDiagResidual`, `hasFDerivAt_fixedPointMap`,
  `logResidualJacobian_uniqueMinimizer`, `logResidualJacobian_add_const`,
  `logResidualJacobian_mulVec_one`, `linearModel_logDiagResidual_exact_along_ones`:
  shift equivariance and Jacobian identities along $\mathbf{1}$.
- `normShift`, `normalizedPoint`, `varObj_add_const`, `trace_matExp_normalizedPoint`,
  `varObj_sub_normalizedPoint`, `symmMaxEig_normalizedPoint_le_log`, `varObj_normalizedPoint_eq`:
  trace normalization identities and spectral overflow bound.
- `varObj_fixedPoint_descent`, `descentLyapunov_pos_of_ne_uniqueMinimizer`,
  `varObj_fixedPoint_strict_descent`: global fixed-point descent inequality and strict decrease.

## Source correspondence

- `arXiv:2609.19028v2`, Section 3 (lines 220–226):
  `hasFDerivAt_fixedPointMap`, `logResidualJacobian_uniqueMinimizer`.
- `arXiv:2609.19028v2`, Section 4 (lines 259–323 & 371–386):
  - Equation (6): `dividedDiffMatrix`, `hessianMat_mulVec_eq_daleckiiKrein`.
  - Equation (7) and Newton exactness along $\mathbf{1}$:
    `matExp_symmWithDiag_add_const`, `logDiagResidual_add_const`, `hessianMat_add_const`,
    `logResidualJacobian`, `hasFDerivAt_logDiagResidual`, `logResidualJacobian_add_const`,
    `logResidualJacobian_mulVec_one`, `linearModel_logDiagResidual_exact_along_ones`.
  - Equation (8): `normShift`, `normalizedPoint`, `varObj_add_const`,
    `trace_matExp_normalizedPoint`, `varObj_sub_normalizedPoint`,
    `symmMaxEig_normalizedPoint_le_log`, `varObj_normalizedPoint_eq`.
  - Proposition 1: `varObj_fixedPoint_descent`,
    `descentLyapunov_pos_of_ne_uniqueMinimizer`, `varObj_fixedPoint_strict_descent`.
- `arXiv:2609.19028v2`, Section 5 (lines 605–608):
  - Equation (11): `frechetDiagExp_eq_daleckiiKrein`,
    `hasDerivAt_matExp_diag_daleckiiKrein`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_19028

open scoped Matrix

attribute [local simp] CorrMat.diag_eq_one
/-! ### Daleckii--Krein Formulas for the Hessian and Matrix Exponential Diagonal -/

/-- Divided-difference matrix $L$ with entries $L_{kl} = L(\lambda_k, \lambda_l)$ for a vector of
eigenvalues $\lambda \in \mathbb{R}^n$. -/
@[expose] def dividedDiffMatrix {n : ℕ} (lam : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun k l ↦ dividedDiffExp (lam k) (lam l)

/-- Definitional expansion of `dividedDiffMatrix`. -/
theorem dividedDiffMatrix_def {n : ℕ} (lam : Fin n → ℝ) :
    dividedDiffMatrix lam = Matrix.of fun k l ↦ dividedDiffExp (lam k) (lam l) :=
  rfl

/-- Entrywise evaluation of `dividedDiffMatrix`. -/
@[simp] theorem dividedDiffMatrix_apply {n : ℕ} (lam : Fin n → ℝ) (k l : Fin n) :
    dividedDiffMatrix lam k l = dividedDiffExp (lam k) (lam l) :=
  rfl

/-- The divided-difference matrix $L$ is symmetric. -/
theorem isSymm_dividedDiffMatrix {n : ℕ} (lam : Fin n → ℝ) :
    (dividedDiffMatrix lam).IsSymm := by
  ext k l
  simp [dividedDiffExp_symm]

private def projEntryCLM {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] ℝ :=
  ((LinearMap.proj j : (Fin n → ℝ) →ₗ[ℝ] ℝ).comp
    (LinearMap.proj i : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n → ℝ))).toContinuousLinearMap

private def diagCLM (n : ℕ) : Matrix (Fin n) (Fin n) ℝ →L[ℝ] (Fin n → ℝ) :=
  ({ toFun := Matrix.diag
     map_add' := fun _ _ ↦ rfl
     map_smul' := fun _ _ ↦ rfl } :
    Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] (Fin n → ℝ)).toContinuousLinearMap

private lemma matExp_smul_of_orthogonal_conj {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQQ : Q * Qᵀ = 1) (hQ'Q : Qᵀ * Q = 1)
    {lam : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hspec : A = Q * Matrix.diagonal lam * Qᵀ) (s : ℝ) :
    matExp (s • A) = Q * Matrix.diagonal (fun k ↦ Real.exp (s * lam k)) * Qᵀ := by
  have hQ_unit : IsUnit Q := ⟨⟨Q, Qᵀ, hQQ, hQ'Q⟩, rfl⟩
  have hQ_inv : Q⁻¹ = Qᵀ := Matrix.inv_eq_right_inv hQQ
  have hsmul : s • A = Q * Matrix.diagonal (fun k ↦ s * lam k) * Q⁻¹ := by
    rw [hQ_inv]
    conv_lhs => rw [hspec]
    ext i j
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul, mul_ite,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [matExp_def, hsmul, Matrix.exp_conj Q _ hQ_unit, Matrix.exp_diagonal, Pi.exp_def, hQ_inv]
  have hdiag_exp :
      Matrix.diagonal (fun k ↦ NormedSpace.exp (s * lam k)) =
        Matrix.diagonal (fun k ↦ Real.exp (s * lam k)) := by
    congr 1
    ext k
    exact congrFun Real.exp_eq_exp_ℝ.symm _
  rw [hdiag_exp]

private lemma integrand_conjugation_apply {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQQ : Q * Qᵀ = 1) (hQ'Q : Qᵀ * Q = 1)
    {lam : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hspec : A = Q * Matrix.diagonal lam * Qᵀ)
    (M W : Matrix (Fin n) (Fin n) ℝ) (hW : W = Qᵀ * M * Q) (i j : Fin n) (s : ℝ) :
    (matExp (s • A) * M * matExp ((1 - s) • A)) i j =
      ∑ l : Fin n, ∑ k : Fin n,
        (Q i k * W k l * Qᵀ l j) * Real.exp (s * lam k + (1 - s) * lam l) := by
  let D1 : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun k ↦ Real.exp (s * lam k))
  let D2 : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun l ↦ Real.exp ((1 - s) * lam l))
  have hprod :
      matExp (s • A) * M * matExp ((1 - s) • A) = Q * (D1 * W * D2) * Qᵀ := by
    rw [matExp_smul_of_orthogonal_conj hQQ hQ'Q hspec s,
      matExp_smul_of_orthogonal_conj hQQ hQ'Q hspec (1 - s), hW]
    simp only [D1, D2, Matrix.mul_assoc]
  rw [hprod]
  simp only [Matrix.mul_apply, D1, D2, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite,
    mul_zero, Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Real.exp_add]
  ring

private lemma integral_exp_smul_mul_mul_exp_one_sub_smul_apply {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQQ : Q * Qᵀ = 1) (hQ'Q : Qᵀ * Q = 1)
    {lam : Fin n → ℝ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hspec : A = Q * Matrix.diagonal lam * Qᵀ)
    (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    (∫ s in (0 : ℝ)..1,
      (matExp (s • A) * M * matExp ((1 - s) • A)) i j) =
      (Q * (dividedDiffMatrix lam ⊙ (Qᵀ * M * Q)) * Qᵀ) i j := by
  generalize hW : Qᵀ * M * Q = W
  have hint_term (l k : Fin n) :
      IntervalIntegrable
        (fun s : ℝ ↦
          (Q i k * W k l * Qᵀ l j) * Real.exp (s * lam k + (1 - s) * lam l))
        MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    fun_prop
  simp_rw [integrand_conjugation_apply hQQ hQ'Q hspec M W hW.symm i j]
  rw [intervalIntegral.integral_finsetSum]
  · simp only [Matrix.mul_apply, Matrix.hadamard_apply, dividedDiffMatrix_apply,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, ← dividedDiffExp_eq_integral]
      ring
    · intro k _
      exact hint_term l k
  · intro l _
    have hsum_fn :
        (fun s : ℝ ↦ ∑ k : Fin n,
          (Q i k * W k l * Qᵀ l j) * Real.exp (s * lam k + (1 - s) * lam l)) =
        ∑ k : Fin n, fun s : ℝ ↦
          (Q i k * W k l * Qᵀ l j) * Real.exp (s * lam k + (1 - s) * lam l) := by
      ext s; simp
    rw [hsum_fn]
    exact IntervalIntegrable.sum Finset.univ fun k _ ↦ hint_term l k

/-- Daleckii--Krein Hessian-vector product formula: for any orthogonal eigendecomposition
$A[x; z] = Q \mathrm{diag}(\lambda) Q^{\mathsf{T}}$ and $v \in \mathbb{R}^n$,
$H(x) v = \mathrm{diag}(Q (L \circ (Q^{\mathsf{T}} \mathrm{diag}(v) Q)) Q^{\mathsf{T}})$. -/
theorem hessianMat_mulVec_eq_daleckiiKrein {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x : Fin n → ℝ) {Q : Matrix (Fin n) (Fin n) ℝ} (hQQ : Q * Qᵀ = 1) (hQ'Q : Qᵀ * Q = 1)
    (lam : Fin n → ℝ) (hspec : symmWithDiag z x = Q * Matrix.diagonal lam * Qᵀ)
    (v : Fin n → ℝ) :
    hessianMat z x *ᵥ v =
      (Q * (dividedDiffMatrix lam ⊙ (Qᵀ * Matrix.diagonal v * Q)) * Qᵀ).diag := by
  ext i
  let A := symmWithDiag z x
  have hA : A.IsSymm := isSymm_symmWithDiag z x
  have hint_entry (j : Fin n) :
      IntervalIntegrable
        (fun s : ℝ ↦ (matExp (s • A)) i j * (matExp ((1 - s) • A)) i j * v j)
        MeasureTheory.volume 0 1 := by
    refine Continuous.intervalIntegrable ?_ 0 1
    dsimp only [A]
    simp_rw [matExp_smul_of_orthogonal_conj hQQ hQ'Q hspec]
    fun_prop
  have hdiag_entry (s : ℝ) :
      (matExp (s • A) * Matrix.diagonal v * matExp ((1 - s) • A)) i i =
        ∑ j : Fin n, (matExp (s • A)) i j * (matExp ((1 - s) • A)) i j * v j := by
    have hsym : (matExp ((1 - s) • A)).IsSymm := isSymm_matExp (hA.smul (1 - s))
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsym.apply i j]
    ring
  rw [Matrix.diag_apply,
    ← integral_exp_smul_mul_mul_exp_one_sub_smul_apply hQQ hQ'Q hspec (Matrix.diagonal v) i i]
  change (hessianMat z x *ᵥ v) i =
    ∫ s in (0 : ℝ)..1, (matExp (s • A) * Matrix.diagonal v * matExp ((1 - s) • A)) i i
  simp_rw [hdiag_entry]
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ hint_entry j]
  simp only [Matrix.mulVec, dotProduct, hessianMat_apply, A]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [intervalIntegral.integral_mul_const]

section Frechet

open scoped Matrix.Norms.L2Operator

/-- Daleckii--Krein Fréchet derivative formula for $\mathrm{diag}(e^A)$: for any orthogonal
eigendecomposition $A[x; z] = Q \mathrm{diag}(\lambda) Q^{\mathsf{T}}$ and perturbation
$\Delta A \in \mathbb{R}^{n \times n}$,
$D(\mathrm{diag}(e^A))[\Delta A] =
\mathrm{diag}(Q (L \circ (Q^{\mathsf{T}} \Delta A Q)) Q^{\mathsf{T}})$. -/
theorem frechetDiagExp_eq_daleckiiKrein {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x : Fin n → ℝ) {Q : Matrix (Fin n) (Fin n) ℝ} (hQQ : Q * Qᵀ = 1) (hQ'Q : Qᵀ * Q = 1)
    (lam : Fin n → ℝ) (hspec : symmWithDiag z x = Q * Matrix.diagonal lam * Qᵀ)
    (ΔA : Matrix (Fin n) (Fin n) ℝ) :
    (TauCeti.expFDeriv ℝ (symmWithDiag z x) ΔA).diag =
      (Q * (dividedDiffMatrix lam ⊙ (Qᵀ * ΔA * Q)) * Qᵀ).diag := by
  ext i
  let A := symmWithDiag z x
  change (TauCeti.expFDeriv ℝ A ΔA) i i = _
  rw [TauCeti.expFDeriv_apply_eq_integral A ΔA]
  have hint_comm :
      (∫ t in (0 : ℝ)..1,
        NormedSpace.exp ((1 - t) • A) * ΔA * NormedSpace.exp (t • A)) i i =
      ∫ t in (0 : ℝ)..1,
        (NormedSpace.exp ((1 - t) • A) * ΔA * NormedSpace.exp (t • A)) i i := by
    change (projEntryCLM i i) (∫ t in (0 : ℝ)..1,
      NormedSpace.exp ((1 - t) • A) * ΔA * NormedSpace.exp (t • A)) =
      ∫ t in (0 : ℝ)..1, (projEntryCLM i i)
        (NormedSpace.exp ((1 - t) • A) * ΔA * NormedSpace.exp (t • A))
    exact ((projEntryCLM i i).intervalIntegral_comp_comm
      (TauCeti.intervalIntegrable_exp_smul_mul_mul_exp_smul A ΔA A)).symm
  rw [hint_comm]
  have hrev :
      (∫ t in (0 : ℝ)..1,
        (NormedSpace.exp ((1 - t) • A) * ΔA * NormedSpace.exp (t • A)) i i) =
      ∫ s in (0 : ℝ)..1,
        (matExp (s • A) * ΔA * matExp ((1 - s) • A)) i i := by
    have hsub := intervalIntegral.integral_comp_sub_left
      (f := fun s : ℝ ↦ (matExp (s • A) * ΔA * matExp ((1 - s) • A)) i i)
      (a := (0 : ℝ)) (b := 1) 1
    simpa only [sub_zero, sub_self, sub_sub_cancel, matExp_def] using hsub
  rw [hrev]
  exact integral_exp_smul_mul_mul_exp_one_sub_smul_apply hQQ hQ'Q hspec ΔA i i

/-- Directional derivative of $t \mapsto \mathrm{diag}(e^{A[x; z] + t \Delta A})$ at $t = 0$
via the Daleckii--Krein formula. -/
theorem hasDerivAt_matExp_diag_daleckiiKrein {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x : Fin n → ℝ) {Q : Matrix (Fin n) (Fin n) ℝ} (hQQ : Q * Qᵀ = 1) (hQ'Q : Qᵀ * Q = 1)
    (lam : Fin n → ℝ) (hspec : symmWithDiag z x = Q * Matrix.diagonal lam * Qᵀ)
    (ΔA : Matrix (Fin n) (Fin n) ℝ) :
    HasDerivAt (fun t : ℝ ↦ (matExp (symmWithDiag z x + t • ΔA)).diag)
      ((Q * (dividedDiffMatrix lam ⊙ (Qᵀ * ΔA * Q)) * Qᵀ).diag) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ symmWithDiag z x + t • ΔA) ΔA 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ΔA).const_add (symmWithDiag z x)
  have hexp :
      HasDerivAt (fun t : ℝ ↦ matExp (symmWithDiag z x + t • ΔA))
        (TauCeti.expFDeriv ℝ (symmWithDiag z x) ΔA) 0 := by
    have hc := (TauCeti.hasFDerivAt_exp (symmWithDiag z x + (0 : ℝ) • ΔA)).comp_hasDerivAt 0 hline
    simpa only [zero_smul, add_zero, Function.comp_def, matExp_def] using hc
  have hdiag := (diagCLM n).hasFDerivAt.comp_hasDerivAt 0 hexp
  change HasDerivAt (fun t : ℝ ↦ (matExp (symmWithDiag z x + t • ΔA)).diag)
    ((TauCeti.expFDeriv ℝ (symmWithDiag z x) ΔA).diag) 0 at hdiag
  rwa [frechetDiagExp_eq_daleckiiKrein z x hQQ hQ'Q lam hspec ΔA] at hdiag

end Frechet

/-! ### Shift Equivariance Along $\mathbf{1}$ -/

private lemma matExp_smul_one {n : ℕ} (c : ℝ) :
    matExp (c • (1 : Matrix (Fin n) (Fin n) ℝ)) =
      Real.exp c • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hdiag : c • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ : Fin n ↦ c) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [matExp_def, hdiag, Matrix.exp_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [Real.exp_eq_exp_ℝ]
  · simp [hij]

private lemma matExp_add_smul_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    matExp (A + c • (1 : Matrix (Fin n) (Fin n) ℝ)) = Real.exp c • matExp A := by
  have hcomm : Commute A (c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, mul_comm]
  rw [matExp_def, Matrix.exp_add_of_commute A (c • 1) hcomm, ← matExp_def,
    ← matExp_def (c • (1 : Matrix (Fin n) (Fin n) ℝ)), matExp_smul_one,
    Matrix.mul_smul, Matrix.mul_one]

/-- Shift equivariance of the matrix exponential:
$e^{A[x + c\mathbf{1}; z]} = e^c e^{A[x; z]}$. -/
theorem matExp_symmWithDiag_add_const {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x : Fin n → ℝ) (c : ℝ) :
    matExp (symmWithDiag z (x + fun _ ↦ c)) = Real.exp c • matExp (symmWithDiag z x) := by
  rw [symmWithDiag_add_const, matExp_add_smul_one]

/-- Shift equivariance of the log-diagonal residual:
$\ell(x + c\mathbf{1}) = \ell(x) + c\mathbf{1}$. -/
theorem logDiagResidual_add_const {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x : Fin n → ℝ) (c : ℝ) :
    logDiagResidual z (x + fun _ ↦ c) = logDiagResidual z x + fun _ ↦ c := by
  ext i
  simp only [Pi.add_apply, logDiagResidual_apply, matExp_symmWithDiag_add_const,
    Matrix.smul_apply, smul_eq_mul]
  rw [Real.log_mul (Real.exp_ne_zero c) (matExp_diag_pos (isSymm_symmWithDiag z x) i).ne',
    Real.log_exp, add_comm]

/-- Shift equivariance of the integral Hessian:
$H(x + c\mathbf{1}) = e^c H(x)$. -/
theorem hessianMat_add_const {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x : Fin n → ℝ) (c : ℝ) :
    hessianMat z (x + fun _ ↦ c) = Real.exp c • hessianMat z x := by
  ext i j
  simp only [hessianMat_apply, Matrix.smul_apply, smul_eq_mul]
  have hintegrand (s : ℝ) :
      (matExp (s • symmWithDiag z (x + fun _ ↦ c))) i j *
        (matExp ((1 - s) • symmWithDiag z (x + fun _ ↦ c))) i j =
      Real.exp c *
        ((matExp (s • symmWithDiag z x)) i j * (matExp ((1 - s) • symmWithDiag z x)) i j) := by
    have h1 : s • symmWithDiag z (x + fun _ ↦ c) =
        s • symmWithDiag z x + (s * c) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [symmWithDiag_add_const, smul_add, smul_smul]
    have h2 : (1 - s) • symmWithDiag z (x + fun _ ↦ c) =
        (1 - s) • symmWithDiag z x + ((1 - s) * c) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      rw [symmWithDiag_add_const, smul_add, smul_smul]
    rw [h1, h2, matExp_add_smul_one, matExp_add_smul_one]
    simp only [Matrix.smul_apply, smul_eq_mul]
    calc
      (Real.exp (s * c) * (matExp (s • symmWithDiag z x)) i j) *
          (Real.exp ((1 - s) * c) * (matExp ((1 - s) • symmWithDiag z x)) i j) =
        (Real.exp (s * c) * Real.exp ((1 - s) * c)) *
          ((matExp (s • symmWithDiag z x)) i j * (matExp ((1 - s) • symmWithDiag z x)) i j) := by
        ring
      _ = Real.exp (s * c + (1 - s) * c) *
          ((matExp (s • symmWithDiag z x)) i j * (matExp ((1 - s) • symmWithDiag z x)) i j) := by
        rw [Real.exp_add]
      _ = Real.exp c *
          ((matExp (s • symmWithDiag z x)) i j * (matExp ((1 - s) • symmWithDiag z x)) i j) := by
        have hc : s * c + (1 - s) * c = c := by ring
        rw [hc]
  simp_rw [hintegrand, intervalIntegral.integral_const_mul]

/-- Jacobian $J_{\ell}(x) = D(x)^{-1} H(x)$ of the log-diagonal residual map
$\ell(x) = \log \mathrm{diag}(e^{A[x; z]})$. -/
@[expose] def logResidualJacobian {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i ↦ (Real.exp (logDiagResidual z x i))⁻¹) * hessianMat z x

/-- Definitional expansion of `logResidualJacobian`. -/
theorem logResidualJacobian_def {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    logResidualJacobian z x =
      Matrix.diagonal (fun i ↦ (Real.exp (logDiagResidual z x i))⁻¹) * hessianMat z x :=
  rfl

/-- Entrywise evaluation of `logResidualJacobian`. -/
@[simp] theorem logResidualJacobian_apply {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ)
    (i j : Fin n) :
    logResidualJacobian z x i j =
      (Real.exp (logDiagResidual z x i))⁻¹ * hessianMat z x i j := by
  simp [logResidualJacobian, Matrix.mul_apply, Matrix.diagonal_apply]

/-- The log-residual Jacobian $D(x)^{-1} H(x)$ is the Fréchet derivative of
$\ell(x) = \log \mathrm{diag}(e^{A[x; z]})$. -/
theorem hasFDerivAt_logDiagResidual {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (logDiagResidual z)
      (Matrix.toLin' (logResidualJacobian z x)).toContinuousLinearMap x := by
  have hdiag :
      HasFDerivAt (fun y i ↦ (matExp (symmWithDiag z y)) i i)
        (Matrix.toLin' (hessianMat z x)).toContinuousLinearMap x := by
    have hsub := (hasFDerivAt_gradVarObj z x).add_const (fun _ : Fin n ↦ (1 : ℝ))
    convert hsub using 1
    ext y i
    simp
  have hpi :
      HasFDerivAt (logDiagResidual z)
        (ContinuousLinearMap.pi fun i ↦
          ((matExp (symmWithDiag z x)) i i)⁻¹ •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
              (Matrix.toLin' (hessianMat z x)).toContinuousLinearMap)) x := by
    rw [hasFDerivAt_pi]
    intro i
    have hi :
        HasFDerivAt (fun y ↦ (matExp (symmWithDiag z y)) i i)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
            (Matrix.toLin' (hessianMat z x)).toContinuousLinearMap) x := by
      have h1 :
          HasFDerivAt
            (fun y ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
              (fun j ↦ (matExp (symmWithDiag z y)) j j))
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
              (Matrix.toLin' (hessianMat z x)).toContinuousLinearMap) x :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp x hdiag
      exact h1
    have hpos : (matExp (symmWithDiag z x)) i i ≠ 0 :=
      (matExp_diag_pos (isSymm_symmWithDiag z x) i).ne'
    exact (Real.hasDerivAt_log hpos).comp_hasFDerivAt x hi
  convert hpi using 1
  ext u i
  simp only [LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
    ContinuousLinearMap.pi_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  change (logResidualJacobian z x *ᵥ u) i =
    ((matExp (symmWithDiag z x)) i i)⁻¹ * (hessianMat z x *ᵥ u) i
  rw [Matrix.mulVec, dotProduct]
  simp_rw [logResidualJacobian_apply, exp_logDiagResidual_apply, mul_assoc, ← Finset.mul_sum]
  rfl

/-- The Fréchet derivative of the fixed-point map $T(x) = x - \ell(x)$ is
$I - D(x)^{-1} H(x)$. -/
theorem hasFDerivAt_fixedPointMap {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun y ↦ y - logDiagResidual z y)
      (Matrix.toLin' (1 - logResidualJacobian z x)).toContinuousLinearMap x := by
  have hsub :
      HasFDerivAt (fun y ↦ y - logDiagResidual z y)
        (ContinuousLinearMap.id ℝ (Fin n → ℝ) -
          (Matrix.toLin' (logResidualJacobian z x)).toContinuousLinearMap) x :=
    (hasFDerivAt_id x).sub (hasFDerivAt_logDiagResidual z x)
  have hderiv_eq :
      ContinuousLinearMap.id ℝ (Fin n → ℝ) -
          (Matrix.toLin' (logResidualJacobian z x)).toContinuousLinearMap =
        (Matrix.toLin' (1 - logResidualJacobian z x)).toContinuousLinearMap := by
    ext u i
    simp
  rw [← hderiv_eq]
  exact hsub

/-- At the unique minimizer $x^*(z)$, $D(x^*(z)) = I$ so the log-residual Jacobian reduces to
$H^*(z) = H(x^*(z))$. -/
theorem logResidualJacobian_uniqueMinimizer {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) :
    logResidualJacobian z (uniqueMinimizer z) = hessianMat z (uniqueMinimizer z) := by
  ext i j
  rw [logResidualJacobian_apply, exp_logDiagResidual_apply, uniqueMinimizer_spec z i, inv_one,
    one_mul]

/-- Shift invariance of the log-residual Jacobian:
$D(x + c\mathbf{1})^{-1} H(x + c\mathbf{1}) = D(x)^{-1} H(x)$. -/
theorem logResidualJacobian_add_const {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x : Fin n → ℝ) (c : ℝ) :
    logResidualJacobian z (x + fun _ ↦ c) = logResidualJacobian z x := by
  ext i j
  simp only [logResidualJacobian_apply, logDiagResidual_add_const, Pi.add_apply, Real.exp_add,
    mul_inv, hessianMat_add_const, Matrix.smul_apply, smul_eq_mul]
  have hne : Real.exp c ≠ 0 := Real.exp_ne_zero c
  calc
    (Real.exp (logDiagResidual z x i))⁻¹ * (Real.exp c)⁻¹ * (Real.exp c * hessianMat z x i j) =
        (Real.exp (logDiagResidual z x i))⁻¹ * ((Real.exp c)⁻¹ * Real.exp c) *
          hessianMat z x i j := by ring
    _ = (Real.exp (logDiagResidual z x i))⁻¹ * hessianMat z x i j := by
        rw [inv_mul_cancel₀ hne, mul_one]

/-- The log-residual Jacobian maps $\mathbf{1}$ to $\mathbf{1}$:
$D(x)^{-1} H(x) \mathbf{1} = \mathbf{1}$. -/
theorem logResidualJacobian_mulVec_one {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    logResidualJacobian z x *ᵥ (fun _ ↦ 1) = (fun _ ↦ 1) := by
  ext i
  rw [logResidualJacobian_def, ← Matrix.mulVec_mulVec]
  have h1 : hessianMat z x *ᵥ (fun _ ↦ 1) = (matExp (symmWithDiag z x)).diag :=
    hessianMat_mulVec_one z x
  rw [h1, Matrix.mulVec_diagonal, exp_logDiagResidual_apply]
  exact inv_mul_cancel₀ (matExp_diag_pos (isSymm_symmWithDiag z x) i).ne'

/-- Exactness of the log-residual linear model along $\mathbf{1}$: from $x^*(z) + c\mathbf{1}$,
the log-residual Newton step $\delta = -c\mathbf{1}$ solves $H\delta = -D\ell$ and recovers
$x^*(z)$ in one step, whereas the gradient Newton system $H\delta_g = -g$ yields
$\delta_g = -(1 - e^{-c})\mathbf{1}$. -/
theorem linearModel_logDiagResidual_exact_along_ones {n : ℕ}
    (z : Fin (strictLowerDim n) → ℝ) (c : ℝ) :
    let xStar := uniqueMinimizer z
    let y := xStar + fun _ ↦ c
    let δ : Fin n → ℝ := fun _ ↦ -c
    let δg : Fin n → ℝ := fun _ ↦ -(1 - Real.exp (-c))
    hessianMat z y *ᵥ δ =
      -(Matrix.diagonal (fun i ↦ (matExp (symmWithDiag z y)) i i) *ᵥ logDiagResidual z y) ∧
    hessianMat z y *ᵥ δg =
      -(fun i ↦ (matExp (symmWithDiag z y)) i i - 1) := by
  intro xStar y δ δg
  have hdiag_star : ∀ i : Fin n, (matExp (symmWithDiag z xStar)) i i = 1 :=
    uniqueMinimizer_spec z
  have hℓ_star : logDiagResidual z xStar = 0 :=
    (logDiagResidual_eq_zero_iff z xStar).mpr hdiag_star
  have hℓ_y : logDiagResidual z y = fun _ ↦ c := by
    simp only [y, logDiagResidual_add_const, hℓ_star, zero_add]
  have hH_star_one : hessianMat z xStar *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := by
    ext i
    change (hessianMat z xStar *ᵥ (1 : Fin n → ℝ)) i = 1
    rw [hessianMat_mulVec_one_apply, hdiag_star i]
  refine ⟨?_, ?_⟩
  · ext i
    have hδ_eq : δ = (-c) • (fun _ : Fin n ↦ (1 : ℝ)) := by ext j; simp [δ]
    rw [hδ_eq]
    simp only [y, hessianMat_add_const, Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply,
      smul_eq_mul, congrFun hH_star_one i, Pi.neg_apply, Matrix.mulVec_diagonal,
      matExp_symmWithDiag_add_const, Matrix.smul_apply, hdiag_star i, mul_one]
    have hℓ_yi : logDiagResidual z (xStar + fun _ ↦ c) i = c := congrFun hℓ_y i
    rw [hℓ_yi]
    ring
  · ext i
    have hδg_eq : δg = (-(1 - Real.exp (-c))) • (fun _ : Fin n ↦ (1 : ℝ)) := by
      ext j; simp [δg]
    rw [hδg_eq]
    simp only [y, hessianMat_add_const, Matrix.smul_mulVec, Matrix.mulVec_smul, Pi.smul_apply,
      smul_eq_mul, congrFun hH_star_one i, Pi.neg_apply, matExp_symmWithDiag_add_const,
      Matrix.smul_apply, hdiag_star i, mul_one]
    have hexp_prod : Real.exp c * Real.exp (-c) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith

/-! ### Trace Scale Normalization -/

private lemma trace_matExp_symmWithDiag_pos {n : ℕ} [NeZero n]
    (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    0 < (matExp (symmWithDiag z x)).trace :=
  Finset.sum_pos (fun i _ ↦ matExp_diag_pos (isSymm_symmWithDiag z x) i) Finset.univ_nonempty

/-- Trace normalization shift $s(x) = \log(\mathrm{tr}(e^{A[x; z]}) / n)$. -/
@[expose] def normShift {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.log ((matExp (symmWithDiag z x)).trace / (n : ℝ))

/-- Definitional expansion of `normShift`. -/
theorem normShift_def {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    normShift z x = Real.log ((matExp (symmWithDiag z x)).trace / (n : ℝ)) :=
  rfl

private lemma exp_normShift {n : ℕ} [NeZero n] (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    Real.exp (normShift z x) = (matExp (symmWithDiag z x)).trace / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  exact Real.exp_log (div_pos (trace_matExp_symmWithDiag_pos z x) hn_pos)

/-- Normalized iterate $N(x) = x - s(x)\mathbf{1}$ satisfying
$\mathrm{tr}(e^{A[N(x); z]}) = n$ for $n \ge 1$. -/
@[expose] def normalizedPoint {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x : Fin n → ℝ) : Fin n → ℝ :=
  x - fun _ ↦ normShift z x

/-- Definitional expansion of `normalizedPoint`. -/
theorem normalizedPoint_def {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    normalizedPoint z x = x - fun _ ↦ normShift z x :=
  rfl

/-- Coordinate evaluation of `normalizedPoint`. -/
@[simp] theorem normalizedPoint_apply {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x : Fin n → ℝ) (i : Fin n) :
    normalizedPoint z x i = x i - normShift z x :=
  rfl

/-- Shift formula for the variational objective:
$f(x + c\mathbf{1}) = e^c \mathrm{tr}(e^{A[x; z]}) - \mathbf{1}' x - n c$. -/
theorem varObj_add_const {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) (c : ℝ) :
    varObj z (x + fun _ ↦ c) =
      Real.exp c * (matExp (symmWithDiag z x)).trace - ∑ i, x i - (n : ℝ) * c := by
  rw [varObj_def, matExp_symmWithDiag_add_const, Matrix.trace_smul, smul_eq_mul]
  simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Trace normalization identity: $\mathrm{tr}(e^{A[N(x); z]}) = n$. -/
theorem trace_matExp_normalizedPoint {n : ℕ} [NeZero n]
    (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    (matExp (symmWithDiag z (normalizedPoint z x))).trace = (n : ℝ) := by
  have hshift : normalizedPoint z x = x + fun _ ↦ -normShift z x := by
    ext i; simp [normalizedPoint_apply, sub_eq_add_neg]
  have htr_ne : (matExp (symmWithDiag z x)).trace ≠ 0 := (trace_matExp_symmWithDiag_pos z x).ne'
  rw [hshift, matExp_symmWithDiag_add_const, Matrix.trace_smul, smul_eq_mul, Real.exp_neg,
    exp_normShift]
  field_simp [htr_ne]

/-- Objective decrease under trace normalization:
$f(x) - f(N(x)) = n(e^{s(x)} - 1 - s(x)) \ge 0$. -/
theorem varObj_sub_normalizedPoint {n : ℕ} [NeZero n]
    (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    varObj z x - varObj z (normalizedPoint z x) =
      (n : ℝ) * (Real.exp (normShift z x) - 1 - normShift z x) ∧
    varObj z (normalizedPoint z x) ≤ varObj z x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have htr_eq : (matExp (symmWithDiag z x)).trace = (n : ℝ) * Real.exp (normShift z x) := by
    rw [exp_normShift, mul_div_cancel₀ _ hn_ne]
  have hnorm_val :
      varObj z (normalizedPoint z x) = (n : ℝ) - ∑ i, x i + (n : ℝ) * normShift z x := by
    rw [varObj_def, trace_matExp_normalizedPoint]
    simp only [normalizedPoint_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  have hdiff :
      varObj z x - varObj z (normalizedPoint z x) =
        (n : ℝ) * (Real.exp (normShift z x) - 1 - normShift z x) := by
    rw [varObj_def, htr_eq, hnorm_val]
    ring
  refine ⟨hdiff, ?_⟩
  have hexp_ge := Real.add_one_le_exp (normShift z x)
  have hnonneg : 0 ≤ (n : ℝ) * (Real.exp (normShift z x) - 1 - normShift z x) :=
    mul_nonneg hn_pos.le (by linarith)
  linarith

/-- Spectral overflow bound at a normalized point:
$\lambda_{\max}(A[N(x); z]) \le \log n$. -/
theorem symmMaxEig_normalizedPoint_le_log {n : ℕ} [NeZero n]
    (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    symmMaxEig (symmWithDiag z (normalizedPoint z x)) (isSymm_symmWithDiag _ _) ≤
      Real.log (n : ℝ) := by
  let A := symmWithDiag z (normalizedPoint z x)
  have hA : A.IsSymm := isSymm_symmWithDiag z (normalizedPoint z x)
  let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  have hspec : A = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
    have hs := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hs
    simpa [U, Function.comp_def] using hs
  have hUU : U * Uᵀ = 1 := by
    have hm := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    rw [Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at hm
    exact hm
  have hU'U : Uᵀ * U = 1 := by
    have hm := Unitary.coe_star_mul_self hH.eigenvectorUnitary
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hm
    exact hm
  have htr_eigs : (matExp A).trace = ∑ k : Fin n, Real.exp (hH.eigenvalues k) := by
    have hexp : matExp A = U * Matrix.diagonal (fun k ↦ Real.exp (hH.eigenvalues k)) * Uᵀ := by
      simpa [one_mul] using matExp_smul_of_orthogonal_conj hUU hU'U hspec 1
    rw [hexp, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU'U, Matrix.one_mul,
      Matrix.trace_diagonal]
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_eq_symmMaxEig A hA
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  rw [Real.le_log_iff_exp_le hn_pos, ← hi₀]
  calc
    Real.exp (hH.eigenvalues i₀) ≤ ∑ k : Fin n, Real.exp (hH.eigenvalues k) :=
      Finset.single_le_sum (fun k _ ↦ Real.exp_nonneg _) (Finset.mem_univ i₀)
    _ = (matExp A).trace := htr_eigs.symm
    _ = (n : ℝ) := trace_matExp_normalizedPoint z x

/-- Simplified objective formula at a normalized point:
$f(N(x)) = n - \mathbf{1}' N(x)$. -/
theorem varObj_normalizedPoint_eq {n : ℕ} [NeZero n]
    (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    varObj z (normalizedPoint z x) = (n : ℝ) - ∑ i, normalizedPoint z x i := by
  rw [varObj_def, trace_matExp_normalizedPoint]

/-! ### Global Fixed-Point Descent Inequality -/

/-- Global fixed-point descent inequality: for every $z \in \mathbb{R}^{n(n-1)/2}$ and
$x \in \mathbb{R}^n$,
$f(x - \ell(x)) \le f(x) - \sum_{i=1}^n (e^{\ell_i(x)} - 1 - \ell_i(x))$. -/
theorem varObj_fixedPoint_descent {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    varObj z (x - logDiagResidual z x) ≤ varObj z x - descentLyapunov z x := by
  let B : Matrix (Fin n) (Fin n) ℝ := symmWithDiag z x
  let C : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun i ↦ -logDiagResidual z x i)
  have hB : B.IsSymm := isSymm_symmWithDiag z x
  have hC : C.IsSymm := Matrix.isSymm_diagonal _
  have hBC : symmWithDiag z (x - logDiagResidual z x) = B + C := by
    rw [sub_eq_add_neg]
    exact symmWithDiag_add_diagonal z x (-logDiagResidual z x)
  have hexpC :
      NormedSpace.exp C = Matrix.diagonal (fun i ↦ Real.exp (-logDiagResidual z x i)) := by
    rw [Matrix.exp_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Real.exp_eq_exp_ℝ]
    · simp [hij]
  have hgt : (matExp (symmWithDiag z (x - logDiagResidual z x))).trace ≤ (n : ℝ) := by
    calc
      (matExp (symmWithDiag z (x - logDiagResidual z x))).trace =
          (NormedSpace.exp (B + C)).trace := by rw [matExp_def, hBC]
      _ ≤ (NormedSpace.exp B * NormedSpace.exp C).trace :=
          hB.trace_exp_add_le_trace_exp_mul_exp' hC
      _ = ∑ i : Fin n, (matExp B) i i * Real.exp (-logDiagResidual z x i) := by
          rw [hexpC, ← matExp_def]
          simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
      _ = ∑ i : Fin n, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← exp_logDiagResidual_apply z x i, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
      _ = (n : ℝ) := by simp
  have hV :
      descentLyapunov z x =
        (matExp B).trace - (n : ℝ) - ∑ i : Fin n, logDiagResidual z x i := by
    rw [descentLyapunov_def]
    simp_rw [exp_logDiagResidual_apply z x]
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Matrix.trace, Matrix.diag_apply, B]
  rw [varObj_def, varObj_def, hV]
  simp only [Pi.sub_apply, Finset.sum_sub_distrib]
  change (matExp (symmWithDiag z (x - logDiagResidual z x))).trace -
      (∑ i, x i - ∑ i, logDiagResidual z x i) ≤
    (matExp B).trace - ∑ i, x i -
      ((matExp B).trace - (n : ℝ) - ∑ i, logDiagResidual z x i)
  linarith

/-- Strict positivity of the Bregman Lyapunov decrease $V(x)$ away from the unique minimizer:
$x \ne x^*(z) \implies V(x) > 0$. -/
theorem descentLyapunov_pos_of_ne_uniqueMinimizer {n : ℕ}
    (z : Fin (strictLowerDim n) → ℝ) {x : Fin n → ℝ} (hx : x ≠ uniqueMinimizer z) :
    0 < descentLyapunov z x := by
  refine lt_of_le_of_ne (descentLyapunov_nonneg z x) ?_
  intro h0
  have hdiag := (descentLyapunov_eq_zero_iff z x).mp h0.symm
  exact hx (eq_uniqueMinimizer_of_exp_diag_eq_one hdiag)

/-- Strict objective decrease of the fixed-point step away from the unique minimizer:
$x \ne x^*(z) \implies f(x - \ell(x)) < f(x)$. -/
theorem varObj_fixedPoint_strict_descent {n : ℕ}
    (z : Fin (strictLowerDim n) → ℝ) {x : Fin n → ℝ} (hx : x ≠ uniqueMinimizer z) :
    varObj z (x - logDiagResidual z x) < varObj z x := by
  have h1 := varObj_fixedPoint_descent z x
  have h2 := descentLyapunov_pos_of_ne_uniqueMinimizer z hx
  linarith

end Papers.arxiv_2609_19028
