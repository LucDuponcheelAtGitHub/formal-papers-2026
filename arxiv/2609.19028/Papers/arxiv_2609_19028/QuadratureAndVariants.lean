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
public import Papers.arxiv_2609_19028.ReducedObjective
public import Papers.arxiv_2609_19028.SpectralBounds
public import Papers.arxiv_2609_19028.Variational

import PaperLib.Analysis.Matrix.SchurProduct
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cancellation-Free Evaluation, Merit Descent, Reduced Hessian, and Quadrature Preconditioning

Formalization of auxiliary numerical identities, merit-function descent, reduced-problem Hessian
bounds, and quadrature preconditioning certificates for the generalized Fisher transformation
inverse problem (building on the reduced objective $F$, $\nabla F$, and $\nabla^2 F$ defined in
`ReducedObjective.lean`):

1. **Cancellation-free evaluation identities**: integral representation and symmetric
   $\mathrm{expm1}$ evaluation of the exponential divided difference
   $L(a, b) = \int_0^1 e^{s a + (1-s) b} \, ds$, and row-wise log-sum-exp representation of the
   log-diagonal residual $\ell_i(x) = \log (e^{A[x; z]})_{ii}$.
2. **Merit descent and reduced-objective Hessian bounds**: Fréchet derivative and global
   directional descent of the overflow-free residual merit function
   $\psi(x) = \frac{1}{2}\|\ell(x)\|^2$ under the preconditioned inexact Newton forcing condition;
   exact kernel $\ker(M_{\mathrm{red}}) = \mathrm{span}(\mathbf{1})$ and spectral/Loewner bounds
   $0 \preceq H(y) - \frac{1}{n} d d^{\mathsf{T}} \preceq D - \frac{1}{n} d d^{\mathsf{T}} \preceq
   \frac{n}{2} I$ at normalized points $\sum_{i=1}^n d_i = n$, global bounds
   $0 \preceq \nabla^2 F(y) \preceq \frac{n}{2} I$, and global $\frac{n}{2}$-Lipschitz continuity
   of $\nabla F$.
3. **Quadrature preconditioning and spectral certificates**: positive definiteness of
   $M_r = \sum_{j=1}^r a_j (e^{t_j A} \circ e^{(1-t_j) A})$ via the Schur product theorem, the
   midpoint lower bound $e^{A/2} \circ e^{A/2} \preceq H(x)$, the two-sided spectral spread
   certificate $M_r \preceq H(x) \preceq \beta M_r$, and verification that the $2$-point
   Gauss--Legendre rule on $[0, 1]$ underestimates $\int_0^1 e^{s u} \, ds$ for all
   $u \in \mathbb{R}$.

## Main declarations

- `dividedDiffExp`, `dividedDiffExp_def`, `dividedDiffExp_self`, `dividedDiffExp_of_ne`,
  `dividedDiffExp_symm`, `dividedDiffExp_eq_integral`, `dividedDiffExp_eq_expm1`: exponential
  divided difference, integral identity, and cancellation-free symmetric $\mathrm{expm1}$ formula.
- `support_row_nonempty_of_mul_transpose_eq_one`, `logDiagResidual_eq_logSumExp`: row-wise
  weighted log-sum-exp representation of $\ell_i(x)$.
- `residualMerit`, `hasFDerivAt_residualMerit`, `fderiv_residualMerit_apply`,
  `psi_descent_of_inexact_newton`: residual merit function $\psi(x) = \frac{1}{2}\|\ell(x)\|^2$,
  its Fréchet derivative, directional derivative bound, and strict descent under the
  preconditioned inexact Newton residual test.
- `reducedObj_hessian_bounds`, `reducedHessian_bounds`, `gradReducedObj_lipschitz`: exact null
  space $\mathrm{span}(\mathbf{1})$, positive-semidefiniteness, diagonal domination, global
  Loewner bounds $0 \preceq \nabla^2 F \preceq \frac{n}{2} I$, and global $\frac{n}{2}$-Lipschitz
  gradient of $F$.
- `quadraturePrecond`, `quadraturePrecond_def`, `quadraturePrecond_apply`,
  `isSymm_quadraturePrecond`, `posDef_quadraturePrecond`, `midpointPrecond_le_hessian`,
  `quadratureRatio`, `quadratureRatio_def`, `quadraturePrecond_certificate`,
  `twoPointGaussLegendre_underestimates_exp`: quadrature preconditioner $M_r$, positive
  definiteness, midpoint bound, spectral certificate, and $2$-point Gauss--Legendre inequality.

## Source correspondence

- `arXiv:2609.19028v2`, Section 4 (lines 340–353):
  `quadraturePrecond`, `posDef_quadraturePrecond`, `quadraturePrecond_certificate`.
- `arXiv:2609.19028v2`, Appendix Section S2 (lines 978–1026):
  `logDiagResidual_eq_logSumExp`, `dividedDiffExp`, `dividedDiffExp_eq_integral`,
  `dividedDiffExp_eq_expm1`.
- `arXiv:2609.19028v2`, Appendix Section S5 (lines 1215–1221 & 1356–1363):
  `residualMerit`, `hasFDerivAt_residualMerit`, `psi_descent_of_inexact_newton`,
  `reducedObj`, `gradReducedObj`, `reducedHessian`, `reducedObj_min_varObj`,
  `hasFDerivAt_reducedObj`, `hasFDerivAt_gradReducedObj`, `reducedObj_hessian_bounds`,
  `gradReducedObj_lipschitz`.
- `arXiv:2609.19028v2`, Appendix Section S6 (lines 1367–1405):
  `quadraturePrecond`, `posDef_quadraturePrecond`, `midpointPrecond_le_hessian`,
  `quadratureRatio`, `quadraturePrecond_certificate`, `twoPointGaussLegendre_underestimates_exp`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_19028

open scoped Matrix MatrixOrder

attribute [local simp] CorrMat.diag_eq_one
/-! ### Section S2: Cancellation-Free Divided Differences and Log-Diagonal Residual -/

/-- Divided difference $L(a, b)$ of the exponential function: $(e^a - e^b)/(a - b)$ for $a \ne b$
and $e^a$ for $a = b$. -/
@[expose] def dividedDiffExp (a b : ℝ) : ℝ :=
  if a = b then Real.exp a else (Real.exp a - Real.exp b) / (a - b)

/-- Definitional expansion of `dividedDiffExp`. -/
theorem dividedDiffExp_def (a b : ℝ) :
    dividedDiffExp a b = if a = b then Real.exp a else (Real.exp a - Real.exp b) / (a - b) :=
  rfl

/-- On the diagonal $a = b$, `dividedDiffExp a a = Real.exp a`. -/
@[simp] theorem dividedDiffExp_self (a : ℝ) : dividedDiffExp a a = Real.exp a := by
  simp [dividedDiffExp]

/-- Off the diagonal $a \ne b$, `dividedDiffExp a b = (Real.exp a - Real.exp b) / (a - b)`. -/
theorem dividedDiffExp_of_ne {a b : ℝ} (hab : a ≠ b) :
    dividedDiffExp a b = (Real.exp a - Real.exp b) / (a - b) := by
  simp [dividedDiffExp, hab]

/-- Symmetry $L(a, b) = L(b, a)$ of the exponential divided difference. -/
theorem dividedDiffExp_symm (a b : ℝ) : dividedDiffExp a b = dividedDiffExp b a := by
  by_cases hab : a = b
  · subst hab; rfl
  · have hba : b ≠ a := Ne.symm hab
    rw [dividedDiffExp_of_ne hab, dividedDiffExp_of_ne hba, ← neg_div_neg_eq, neg_sub, neg_sub]

/-- Integral representation $L(a, b) = \int_0^1 e^{s a + (1-s) b} \, ds$. -/
theorem dividedDiffExp_eq_integral (a b : ℝ) :
    dividedDiffExp a b = ∫ s in (0 : ℝ)..1, Real.exp (s * a + (1 - s) * b) := by
  by_cases hab : a = b
  · subst hab
    have hconst : ∀ s : ℝ, Real.exp (s * a + (1 - s) * a) = Real.exp a := fun s ↦ by
      congr 1; ring
    simp_rw [hconst]
    simp [dividedDiffExp_self]
  · rw [dividedDiffExp_of_ne hab]
    have hsub_ne : a - b ≠ 0 := sub_ne_zero.mpr hab
    let F : ℝ → ℝ := fun s ↦ Real.exp (s * a + (1 - s) * b) / (a - b)
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F (Real.exp (s * a + (1 - s) * b)) s := by
      intro s _
      have hlin : HasDerivAt (fun t : ℝ ↦ t * a + (1 - t) * b) (a - b) s := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t * a) a s := by
          simpa using (hasDerivAt_id' s).mul_const a
        have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) * b) (-b) s := by
          simpa using ((hasDerivAt_id' s).const_sub 1).mul_const b
        simpa only [sub_eq_add_neg] using h1.fun_add h2
      have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (t * a + (1 - t) * b))
          (Real.exp (s * a + (1 - s) * b) * (a - b)) s :=
        (Real.hasDerivAt_exp _).comp s hlin
      simpa [F, mul_div_cancel_right₀ _ hsub_ne] using hexp.div_const (a - b)
    have hint : IntervalIntegrable (fun s : ℝ ↦ Real.exp (s * a + (1 - s) * b))
        MeasureTheory.volume 0 1 := by
      refine Continuous.intervalIntegrable ?_ 0 1
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    simp [F, sub_div]

/-- Cancellation-free symmetric $\mathrm{expm1}$ representation of `dividedDiffExp a b` for
$a \ne b$:
$L(a, b) = e^{\max(a, b)} \frac{-\mathrm{expm1}(-|a - b|)}{|a - b|}$. -/
theorem dividedDiffExp_eq_expm1 {a b : ℝ} (hab : a ≠ b) :
    dividedDiffExp a b = Real.exp (max a b) * (-(Real.exp (-|a - b|) - 1) / |a - b|) := by
  rw [dividedDiffExp_of_ne hab]
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hpos : 0 < b - a := sub_pos.mpr hlt
    have hneg : -(a - b) = b - a := neg_sub a b
    rw [max_eq_right hlt.le, abs_of_neg (sub_neg.mpr hlt), hneg]
    have hmul : Real.exp b * (-(Real.exp (-(b - a)) - 1)) = Real.exp b - Real.exp a := by
      calc
        Real.exp b * (-(Real.exp (-(b - a)) - 1)) =
            Real.exp b - Real.exp (b + -(b - a)) := by
          rw [Real.exp_add]; ring
        _ = Real.exp b - Real.exp a := by
          have : b + -(b - a) = a := by ring
          rw [this]
    have hdiv_lhs :
        (Real.exp a - Real.exp b) / (a - b) = (Real.exp b - Real.exp a) / (b - a) := by
      rw [← neg_div_neg_eq, neg_sub, neg_sub]
    rw [hdiv_lhs, ← hmul, mul_div_assoc']
  · exact absurd rfl hab
  · have hpos : 0 < a - b := sub_pos.mpr hgt
    rw [max_eq_left hgt.le, abs_of_pos hpos]
    have hmul : Real.exp a * (-(Real.exp (-(a - b)) - 1)) = Real.exp a - Real.exp b := by
      calc
        Real.exp a * (-(Real.exp (-(a - b)) - 1)) =
            Real.exp a - Real.exp (a + -(a - b)) := by
          rw [Real.exp_add]; ring
        _ = Real.exp a - Real.exp b := by
          have : a + -(a - b) = b := by ring
          rw [this]
    rw [mul_div_assoc', hmul]

/-- Every row of a real orthogonal matrix $U$ ($U U^{\mathsf{T}} = I$) has nonempty support. -/
theorem support_row_nonempty_of_mul_transpose_eq_one {n : ℕ}
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U * Uᵀ = 1) (i : Fin n) :
    (Finset.univ.filter (fun k : Fin n ↦ U i k ≠ 0)).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hzero : ∀ k : Fin n, U i k = 0 := by
    intro k
    by_contra hk
    have hmem : k ∈ Finset.univ.filter (fun k : Fin n ↦ U i k ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
    rw [hempty] at hmem
    exact Finset.notMem_empty k hmem
  have hdiag : (U * Uᵀ) i i = (1 : Matrix (Fin n) (Fin n) ℝ) i i :=
    congrFun (congrFun hU i) i
  simp [Matrix.mul_apply, hzero] at hdiag

/-- Row-wise weighted log-sum-exp identity for $\ell_i(x) = \log (e^{A[x; z]})_{ii}$ from any
orthogonal eigendecomposition $A[x; z] = U \mathrm{diag}(\lambda) U^{\mathsf{T}}$. -/
theorem logDiagResidual_eq_logSumExp {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ)
    {U : Matrix (Fin n) (Fin n) ℝ} (hU : U * Uᵀ = 1) (lam : Fin n → ℝ)
    (hspec : symmWithDiag z x = U * Matrix.diagonal lam * Uᵀ) (i : Fin n)
    (hS : (Finset.univ.filter (fun k : Fin n ↦ U i k ≠ 0)).Nonempty) :
    let S_i := Finset.univ.filter (fun k : Fin n ↦ U i k ≠ 0)
    let a : Fin n → ℝ := fun k ↦ lam k + 2 * Real.log |U i k|
    let m : ℝ := S_i.sup' hS a
    logDiagResidual z x i = m + Real.log (∑ k ∈ S_i, Real.exp (a k - m)) := by
  intro S_i a m
  have hUU' : Uᵀ * U = 1 := mul_eq_one_comm.mp hU
  have hU_unit : IsUnit U := ⟨⟨U, Uᵀ, hU, hUU'⟩, rfl⟩
  have hU_inv : U⁻¹ = Uᵀ := Matrix.inv_eq_right_inv hU
  have hspec_inv : symmWithDiag z x = U * Matrix.diagonal lam * U⁻¹ := by
    rwa [hU_inv]
  have hExp : matExp (symmWithDiag z x) =
      U * Matrix.diagonal (fun k ↦ Real.exp (lam k)) * Uᵀ := by
    rw [matExp_def, hspec_inv, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, Pi.exp_def,
      hU_inv]
    have hdiag_exp :
        Matrix.diagonal (fun k ↦ NormedSpace.exp (lam k)) =
          Matrix.diagonal (fun k ↦ Real.exp (lam k)) := by
      congr 1
      ext k
      exact congrFun Real.exp_eq_exp_ℝ.symm _
    rw [hdiag_exp]
  have hdiag_eq : (matExp (symmWithDiag z x)) i i =
      ∑ k ∈ S_i, Real.exp m * Real.exp (a k - m) := by
    rw [hExp]
    simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hsplit : (∑ k : Fin n, U i k * Real.exp (lam k) * U i k) =
        ∑ k ∈ S_i, U i k * Real.exp (lam k) * U i k := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n ↦ U i k ≠ 0)]
      have hrest : ∑ k ∈ Finset.univ.filter (fun k : Fin n ↦ ¬ U i k ≠ 0),
          U i k * Real.exp (lam k) * U i k = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have h0 : U i k = 0 := by simpa using (Finset.mem_filter.mp hk).2
        simp [h0]
      rw [hrest, add_zero]
    rw [hsplit]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_ne : U i k ≠ 0 := (Finset.mem_filter.mp hk).2
    have habs_pos : 0 < |U i k| := abs_pos.mpr hk_ne
    have hsq : U i k * U i k = Real.exp (2 * Real.log |U i k|) := by
      calc
        U i k * U i k = |U i k| ^ 2 := by rw [sq_abs, sq]
        _ = Real.exp (Real.log (|U i k| ^ 2)) := (Real.exp_log (sq_pos_of_pos habs_pos)).symm
        _ = Real.exp (2 * Real.log |U i k|) := by
          congr 1; exact Real.log_pow |U i k| 2
    calc
      U i k * Real.exp (lam k) * U i k = (U i k * U i k) * Real.exp (lam k) := by ring
      _ = Real.exp (2 * Real.log |U i k|) * Real.exp (lam k) := by rw [hsq]
      _ = Real.exp (lam k + 2 * Real.log |U i k|) := by
        rw [← Real.exp_add]; congr 1; ring
      _ = Real.exp (m + (a k - m)) := by simp [a]
      _ = Real.exp m * Real.exp (a k - m) := Real.exp_add _ _
  rw [logDiagResidual_apply, hdiag_eq, ← Finset.mul_sum]
  have hsum_pos : 0 < ∑ k ∈ S_i, Real.exp (a k - m) :=
    Finset.sum_pos (fun k _ ↦ Real.exp_pos _) hS
  rw [Real.log_mul (Real.exp_ne_zero m) hsum_pos.ne', Real.log_exp]

/-! ### Section S5: Merit Function Descent and Reduced-Objective Hessian Bounds -/

/-- Overflow-free residual merit function $\psi(x) = \frac{1}{2} \|\ell(x)\|_2^2$. -/
@[expose] def residualMerit {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin n, (logDiagResidual z x i) ^ 2

/-- Definitional expansion of `residualMerit`. -/
theorem residualMerit_def {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    residualMerit z x = (1 / 2 : ℝ) * ∑ i : Fin n, (logDiagResidual z x i) ^ 2 :=
  rfl

/-- Fréchet derivative of the residual merit function $\psi(x) = \frac{1}{2} \|\ell(x)\|_2^2$:
$\mathrm{D}\psi(x) = \ell(x)^{\mathsf{T}} D(x)^{-1} H(x)$. -/
theorem hasFDerivAt_residualMerit {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (residualMerit z)
      (∑ i : Fin n,
        (logDiagResidual z x i * Real.exp (-logDiagResidual z x i)) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
            (Matrix.toLin' (hessianMat z x)).toContinuousLinearMap)) x := by
  have hdiag :
      HasFDerivAt (fun y i ↦ (matExp (symmWithDiag z y)) i i)
        (Matrix.toLin' (hessianMat z x)).toContinuousLinearMap x := by
    have hsub := (hasFDerivAt_gradVarObj z x).add_const (fun _ : Fin n ↦ (1 : ℝ))
    convert hsub using 1
    ext y i
    simp
  have hterm : ∀ i : Fin n,
      HasFDerivAt (fun y ↦ (logDiagResidual z y i) ^ 2)
        ((2 * logDiagResidual z x i * Real.exp (-logDiagResidual z x i)) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
            (Matrix.toLin' (hessianMat z x)).toContinuousLinearMap)) x := by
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
    have hlog_fn :
        HasFDerivAt (fun y ↦ logDiagResidual z y i)
          ((matExp (symmWithDiag z x) i i)⁻¹ •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
              (Matrix.toLin' (hessianMat z x)).toContinuousLinearMap)) x :=
      (Real.hasDerivAt_log hpos).comp_hasFDerivAt x hi
    have hsq := (hasDerivAt_pow 2 (logDiagResidual z x i)).comp_hasFDerivAt x hlog_fn
    have hderiv_eq :
        (((2 : ℕ) : ℝ) * logDiagResidual z x i ^ (2 - 1)) •
            ((matExp (symmWithDiag z x) i i)⁻¹ •
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
                (Matrix.toLin' (hessianMat z x)).toContinuousLinearMap)) =
          (2 * logDiagResidual z x i * Real.exp (-logDiagResidual z x i)) •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
              (Matrix.toLin' (hessianMat z x)).toContinuousLinearMap) := by
      ext δ
      have hexp : ((matExp (symmWithDiag z x)) i i)⁻¹ = Real.exp (-logDiagResidual z x i) := by
        rw [← exp_logDiagResidual_apply z x i, Real.exp_neg]
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, FunLike.coe_smul, Pi.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hexp]
      ring
    rw [← hderiv_eq]
    exact hsq
  have hsum :
      HasFDerivAt (fun y ↦ ∑ i : Fin n, (logDiagResidual z y i) ^ 2)
        (∑ i : Fin n,
          (2 * logDiagResidual z x i * Real.exp (-logDiagResidual z x i)) •
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
              (Matrix.toLin' (hessianMat z x)).toContinuousLinearMap)) x :=
    HasFDerivAt.fun_sum fun i _ ↦ hterm i
  have hhalf := hsum.const_mul (1 / 2 : ℝ)
  change HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ∑ i : Fin n, (logDiagResidual z y i) ^ 2) _ x
  convert hhalf using 1
  ext δ
  simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
    Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Directional derivative evaluation of $\psi(x) = \frac{1}{2}\|\ell(x)\|^2$:
$\nabla \psi(x)^{\mathsf{T}} \delta = \ell(x)^{\mathsf{T}} D(x)^{-1} H(x) \delta$. -/
theorem fderiv_residualMerit_apply {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x δ : Fin n → ℝ) :
    fderiv ℝ (residualMerit z) x δ =
      ∑ i : Fin n,
        logDiagResidual z x i * Real.exp (-logDiagResidual z x i) * (hessianMat z x *ᵥ δ) i := by
  rw [(hasFDerivAt_residualMerit z x).fderiv]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, smul_eq_mul, mul_assoc]

/-- Under the preconditioned inexact Newton residual test
$\|D^{-1}(H\delta + D\ell)\|_2 \le \eta \|\ell\|_2$ with $\eta < 1$, the directional derivative of
$\psi(x) = \frac{1}{2}\|\ell(x)\|^2$ satisfies
$\nabla \psi(x)^{\mathsf{T}} \delta = \ell^{\mathsf{T}} D^{-1} H \delta
\le -(1 - \eta)\|\ell\|^2$, and is strictly negative whenever $\ell(x) \ne 0$. -/
theorem psi_descent_of_inexact_newton {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x δ : Fin n → ℝ) {η : ℝ} (hη : η < 1)
    (hres :
      let r_pre : Fin n → ℝ := fun i ↦
        Real.exp (-logDiagResidual z x i) *
          ((hessianMat z x *ᵥ δ) i + Real.exp (logDiagResidual z x i) * logDiagResidual z x i)
      Real.sqrt (∑ i : Fin n, r_pre i ^ 2) ≤
        η * Real.sqrt (∑ i : Fin n, logDiagResidual z x i ^ 2)) :
    fderiv ℝ (residualMerit z) x δ =
      (∑ i : Fin n,
        logDiagResidual z x i * Real.exp (-logDiagResidual z x i) * (hessianMat z x *ᵥ δ) i) ∧
    fderiv ℝ (residualMerit z) x δ ≤ -(1 - η) * ∑ i : Fin n, logDiagResidual z x i ^ 2 ∧
    (logDiagResidual z x ≠ 0 → fderiv ℝ (residualMerit z) x δ < 0) := by
  let ℓ : Fin n → ℝ := logDiagResidual z x
  let r_pre : Fin n → ℝ := fun i ↦
    Real.exp (-ℓ i) * ((hessianMat z x *ᵥ δ) i + Real.exp (ℓ i) * ℓ i)
  have hfderiv : fderiv ℝ (residualMerit z) x δ =
      ∑ i : Fin n, ℓ i * Real.exp (-ℓ i) * (hessianMat z x *ᵥ δ) i :=
    fderiv_residualMerit_apply z x δ
  have hres' : Real.sqrt (∑ i : Fin n, r_pre i ^ 2) ≤ η * Real.sqrt (∑ i : Fin n, ℓ i ^ 2) := hres
  have hterm : ∀ i : Fin n,
      ℓ i * Real.exp (-ℓ i) * (hessianMat z x *ᵥ δ) i = ℓ i * r_pre i - ℓ i ^ 2 := by
    intro i
    have hexp_cancel : Real.exp (-ℓ i) * Real.exp (ℓ i) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc
      ℓ i * Real.exp (-ℓ i) * (hessianMat z x *ᵥ δ) i =
          ℓ i * (Real.exp (-ℓ i) * ((hessianMat z x *ᵥ δ) i + Real.exp (ℓ i) * ℓ i) -
            (Real.exp (-ℓ i) * Real.exp (ℓ i)) * ℓ i) := by ring
      _ = ℓ i * (r_pre i - 1 * ℓ i) := by rw [hexp_cancel]
      _ = ℓ i * r_pre i - ℓ i ^ 2 := by ring
  have hsum_eq :
      (∑ i : Fin n, ℓ i * Real.exp (-ℓ i) * (hessianMat z x *ᵥ δ) i) =
        (∑ i : Fin n, ℓ i * r_pre i) - ∑ i : Fin n, ℓ i ^ 2 := by
    simp_rw [hterm, Finset.sum_sub_distrib]
  have hcs_sq :
      (∑ i : Fin n, ℓ i * r_pre i) ^ 2 ≤
        (∑ i : Fin n, ℓ i ^ 2) * (∑ i : Fin n, r_pre i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ ℓ r_pre
  have hℓ_nonneg : 0 ≤ ∑ i : Fin n, ℓ i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (ℓ i)
  have hr_nonneg : 0 ≤ ∑ i : Fin n, r_pre i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (r_pre i)
  have hcs : ∑ i : Fin n, ℓ i * r_pre i ≤
      Real.sqrt (∑ i : Fin n, ℓ i ^ 2) * Real.sqrt (∑ i : Fin n, r_pre i ^ 2) := by
    calc
      ∑ i : Fin n, ℓ i * r_pre i ≤ |∑ i : Fin n, ℓ i * r_pre i| := le_abs_self _
      _ = Real.sqrt ((∑ i : Fin n, ℓ i * r_pre i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((∑ i : Fin n, ℓ i ^ 2) * (∑ i : Fin n, r_pre i ^ 2)) :=
        Real.sqrt_le_sqrt hcs_sq
      _ = Real.sqrt (∑ i : Fin n, ℓ i ^ 2) * Real.sqrt (∑ i : Fin n, r_pre i ^ 2) :=
        Real.sqrt_mul hℓ_nonneg _
  have hinner_le : ∑ i : Fin n, ℓ i * r_pre i ≤ η * ∑ i : Fin n, ℓ i ^ 2 := by
    calc
      ∑ i : Fin n, ℓ i * r_pre i ≤
          Real.sqrt (∑ i : Fin n, ℓ i ^ 2) * Real.sqrt (∑ i : Fin n, r_pre i ^ 2) := hcs
      _ ≤ Real.sqrt (∑ i : Fin n, ℓ i ^ 2) * (η * Real.sqrt (∑ i : Fin n, ℓ i ^ 2)) :=
        mul_le_mul_of_nonneg_left hres' (Real.sqrt_nonneg _)
      _ = η * (Real.sqrt (∑ i : Fin n, ℓ i ^ 2) ^ 2) := by ring
      _ = η * ∑ i : Fin n, ℓ i ^ 2 := by rw [Real.sq_sqrt hℓ_nonneg]
  have hmain :
      (∑ i : Fin n, ℓ i * Real.exp (-ℓ i) * (hessianMat z x *ᵥ δ) i) ≤
        -(1 - η) * ∑ i : Fin n, ℓ i ^ 2 := by
    rw [hsum_eq]
    linarith
  refine ⟨hfderiv, hfderiv ▸ hmain, fun hne ↦ ?_⟩
  have hℓ_pos : 0 < ∑ i : Fin n, ℓ i ^ 2 := by
    refine Finset.sum_pos' (fun i _ ↦ sq_nonneg (ℓ i)) ?_
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hne
    exact ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  have h1η : 0 < 1 - η := sub_pos.mpr hη
  have hneg : -(1 - η) * ∑ i : Fin n, ℓ i ^ 2 < 0 := by nlinarith
  rw [hfderiv]
  exact lt_of_le_of_lt hmain hneg

private lemma reduced_bound_polynomial_identity (n d₀ q t s : ℝ) (hn : n ≠ 0) (hdq : d₀ + q = n) :
    d₀ * t ^ 2 + q * s ^ 2 - (n / 2) * (t ^ 2 + s ^ 2) - (d₀ * t - q * s) ^ 2 / n =
      -(n / 4) * (t - s) ^ 2 - ((d₀ - n / 2) ^ 2 / n) * (t + s) ^ 2 := by
  have hq : q = n - d₀ := by linarith
  subst hq
  field_simp
  ring

private lemma diag_sub_rankOne_quadForm_le_half_n {n : ℕ} [NeZero n] (d : Fin n → ℝ)
    (hd_pos : ∀ i, 0 < d i) (hd_sum : ∑ i : Fin n, d i = (n : ℝ)) (u : Fin n → ℝ) :
    (∑ i : Fin n, d i * u i ^ 2) - (n : ℝ)⁻¹ * (∑ i : Fin n, d i * u i) ^ 2 ≤
      ((n : ℝ) / 2) * ∑ i : Fin n, u i ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image Finset.univ d Finset.univ_nonempty
  by_cases hhalf : d i₀ ≤ (n : ℝ) / 2
  · have hsum_le : ∑ i : Fin n, d i * u i ^ 2 ≤ ((n : ℝ) / 2) * ∑ i : Fin n, u i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right ((hi₀_max i (Finset.mem_univ i)).trans hhalf) (sq_nonneg _)
    have hpen_nonneg : 0 ≤ (n : ℝ)⁻¹ * (∑ i : Fin n, d i * u i) ^ 2 :=
      mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _)
    linarith
  · push Not at hhalf
    let S_rest : Finset (Fin n) := Finset.univ.erase i₀
    let q : ℝ := ∑ i ∈ S_rest, d i
    have hq_eq : q = (n : ℝ) - d i₀ := by
      have hsplit := Finset.add_sum_erase Finset.univ d (Finset.mem_univ i₀)
      linarith
    have hq_nonneg : 0 ≤ q := Finset.sum_nonneg fun i _ ↦ (hd_pos i).le
    have hq_lt : q < (n : ℝ) / 2 := by linarith
    let W' : ℝ := ∑ i ∈ S_rest, d i * u i ^ 2
    let r : ℝ := ∑ i ∈ S_rest, d i * u i
    let U' : ℝ := ∑ i ∈ S_rest, u i ^ 2
    have hsum_du2 : ∑ i : Fin n, d i * u i ^ 2 = d i₀ * u i₀ ^ 2 + W' :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ d i * u i ^ 2) (Finset.mem_univ i₀)).symm
    have hsum_du : ∑ i : Fin n, d i * u i = d i₀ * u i₀ + r :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ d i * u i) (Finset.mem_univ i₀)).symm
    have hsum_u2 : ∑ i : Fin n, u i ^ 2 = u i₀ ^ 2 + U' :=
      (Finset.add_sum_erase Finset.univ (fun i ↦ u i ^ 2) (Finset.mem_univ i₀)).symm
    have hdi_le_q : ∀ i ∈ S_rest, d i ≤ q := fun i hi ↦
      Finset.single_le_sum (fun j _ ↦ (hd_pos j).le) hi
    have hW'_le : W' ≤ q * U' := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      exact mul_le_mul_of_nonneg_right (hdi_le_q i hi) (sq_nonneg _)
    have hr_sq_le : r ^ 2 ≤ q ^ 2 * U' := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq S_rest d u
      have hd2_le : ∑ i ∈ S_rest, d i ^ 2 ≤ q ^ 2 := by
        calc
          ∑ i ∈ S_rest, d i ^ 2 ≤ ∑ i ∈ S_rest, q * d i := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            have hsq : d i ^ 2 = d i * d i := sq _
            rw [hsq]
            exact mul_le_mul_of_nonneg_right (hdi_le_q i hi) (hd_pos i).le
          _ = q * ∑ i ∈ S_rest, d i := (Finset.mul_sum _ _ _).symm
          _ = q ^ 2 := by rw [sq]
      exact hcs.trans (mul_le_mul_of_nonneg_right hd2_le
        (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
    let t : ℝ := |u i₀|
    let s : ℝ := Real.sqrt U'
    have hU'_nonneg : 0 ≤ U' := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hs_sq : s ^ 2 = U' := Real.sq_sqrt hU'_nonneg
    have ht_sq : t ^ 2 = u i₀ ^ 2 := sq_abs _
    have hr_abs : |r| ≤ q * s := by
      have hsq : r ^ 2 ≤ (q * s) ^ 2 := by
        calc
          r ^ 2 ≤ q ^ 2 * U' := hr_sq_le
          _ = q ^ 2 * s ^ 2 := by rw [hs_sq]
          _ = (q * s) ^ 2 := by ring
      have hqs_nonneg : 0 ≤ q * s := mul_nonneg hq_nonneg (Real.sqrt_nonneg _)
      exact (sq_le_sq.mp hsq).trans_eq (abs_of_nonneg hqs_nonneg)
    rw [hsum_du2, hsum_du, hsum_u2, ← ht_sq, ← hs_sq]
    have hq_le_di : q ≤ d i₀ := hq_lt.le.trans hhalf.le
    by_cases hbranch : d i₀ * t ≤ q * s
    · have ht_le_s : t ≤ s := by
        have h1 : d i₀ * t ≤ d i₀ * s :=
          hbranch.trans (mul_le_mul_of_nonneg_right hq_le_di (Real.sqrt_nonneg _))
        exact le_of_mul_le_mul_left h1 (hd_pos i₀)
      have ht2_le_s2 : t ^ 2 ≤ s ^ 2 := by nlinarith [abs_nonneg (u i₀)]
      have hpen : 0 ≤ (n : ℝ)⁻¹ * (d i₀ * u i₀ + r) ^ 2 :=
        mul_nonneg (inv_nonneg.mpr hn_pos.le) (sq_nonneg _)
      have hdelta : 0 < d i₀ - (n : ℝ) / 2 := sub_pos.mpr hhalf
      have hdiff : d i₀ * t ^ 2 + q * s ^ 2 - ((n : ℝ) / 2) * (t ^ 2 + s ^ 2) =
          (d i₀ - (n : ℝ) / 2) * (t ^ 2 - s ^ 2) := by
        rw [hq_eq]
        ring
      have hprod_nonpos : (d i₀ - (n : ℝ) / 2) * (t ^ 2 - s ^ 2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hdelta.le (sub_nonpos.mpr ht2_le_s2)
      have hW'_le' : W' ≤ q * s ^ 2 := by simpa only [hs_sq] using hW'_le
      have hmain_le : d i₀ * t ^ 2 + W' ≤ d i₀ * t ^ 2 + q * s ^ 2 :=
        add_le_add_right hW'_le' (d i₀ * t ^ 2)
      linarith
    · push Not at hbranch
      have hdiff_pos : 0 < d i₀ * t - q * s := sub_pos.mpr hbranch
      have habs_lower : d i₀ * t - q * s ≤ |d i₀ * u i₀ + r| := by
        have htri : |d i₀ * u i₀| - |r| ≤ |d i₀ * u i₀ + r| := abs_sub_abs_le_abs_add _ _
        have hdu_abs : |d i₀ * u i₀| = d i₀ * t := by
          rw [abs_mul, abs_of_pos (hd_pos i₀)]
        linarith
      have hsq_lower : (d i₀ * t - q * s) ^ 2 ≤ (d i₀ * u i₀ + r) ^ 2 := by
        calc
          (d i₀ * t - q * s) ^ 2 ≤ |d i₀ * u i₀ + r| ^ 2 :=
            pow_le_pow_left₀ hdiff_pos.le habs_lower 2
          _ = (d i₀ * u i₀ + r) ^ 2 := sq_abs _
      have hdiv_lower : (d i₀ * t - q * s) ^ 2 / (n : ℝ) ≤
          (n : ℝ)⁻¹ * (d i₀ * u i₀ + r) ^ 2 := by
        rw [div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_left hsq_lower (inv_nonneg.mpr hn_pos.le)
      have hid := reduced_bound_polynomial_identity (n : ℝ) (d i₀) q t s hn_ne (by linarith)
      have hnonpos :
          -((n : ℝ) / 4) * (t - s) ^ 2 -
            ((d i₀ - (n : ℝ) / 2) ^ 2 / (n : ℝ)) * (t + s) ^ 2 ≤ 0 := by
        have h1 : 0 ≤ ((n : ℝ) / 4) * (t - s) ^ 2 := by positivity
        have h2 : 0 ≤ ((d i₀ - (n : ℝ) / 2) ^ 2 / (n : ℝ)) * (t + s) ^ 2 := by positivity
        linarith
      have hW'_le' : W' ≤ q * s ^ 2 := by simpa only [hs_sq] using hW'_le
      have hmain_le : d i₀ * t ^ 2 + W' ≤ d i₀ * t ^ 2 + q * s ^ 2 :=
        add_le_add_right hW'_le' (d i₀ * t ^ 2)
      linarith


/-- Reduced-objective Hessian bounds at a normalized point $y \in \mathbb{R}^n$ with
$\sum_{i=1}^n (e^{A[y; z]})_{ii} = n$: let $d = \mathrm{diag}(e^{A[y; z]})$,
$D = \mathrm{diag}(d)$, $H = H(y)$, and
$M_{\mathrm{red}} = H - \frac{1}{n} d d^{\mathsf{T}}$. Then:
1. $M_{\mathrm{red}} = \nabla^2 F(y)$,
2. $\ker(M_{\mathrm{red}}) = \mathrm{span}(\mathbf{1})$,
3. $0 \preceq M_{\mathrm{red}}$,
4. $M_{\mathrm{red}} \preceq D - \frac{1}{n} d d^{\mathsf{T}}$,
5. $D - \frac{1}{n} d d^{\mathsf{T}} \preceq \frac{n}{2} I$. -/
theorem reducedObj_hessian_bounds {n : ℕ} [NeZero n] (z : Fin (strictLowerDim n) → ℝ)
    (y : Fin n → ℝ) (hnorm : ∑ i : Fin n, (matExp (symmWithDiag z y)) i i = (n : ℝ)) :
    let d : Fin n → ℝ := (matExp (symmWithDiag z y)).diag
    let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal d
    let H : Matrix (Fin n) (Fin n) ℝ := hessianMat z y
    let M_red : Matrix (Fin n) (Fin n) ℝ := H - ((n : ℝ)⁻¹) • Matrix.of (fun i j ↦ d i * d j)
    reducedHessian z y = M_red ∧
      LinearMap.ker (Matrix.toLin' M_red) = Submodule.span ℝ {(1 : Fin n → ℝ)} ∧
      0 ≤ M_red ∧
      M_red ≤ D - ((n : ℝ)⁻¹) • Matrix.of (fun i j ↦ d i * d j) ∧
      D - ((n : ℝ)⁻¹) • Matrix.of (fun i j ↦ d i * d j) ≤
        ((n : ℝ) / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  intro d D H M_red
  let P : Matrix (Fin n) (Fin n) ℝ := ((n : ℝ)⁻¹) • Matrix.of (fun i j ↦ d i * d j)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hd_sum : ∑ i : Fin n, d i = (n : ℝ) := hnorm
  have hP_symm : P.IsSymm := by
    ext i j
    simp [P, mul_comm]
  have hH_symm : H.IsSymm := isSymm_hessianMat z y
  have hD_symm : D.IsSymm := Matrix.isSymm_diagonal d
  have hM_symm : M_red.IsSymm := hH_symm.sub hP_symm
  have hDP_symm : (D - P).IsSymm := hD_symm.sub hP_symm
  have hP_mulVec :
      ∀ u : Fin n → ℝ, P *ᵥ u = fun i ↦ ((n : ℝ)⁻¹ * ∑ j : Fin n, d j * u j) * d i := by
    intro u
    ext i
    simp only [P, Matrix.mulVec, dotProduct]
    change (∑ j : Fin n, ((n : ℝ)⁻¹ * (d i * d j)) * u j) =
      ((n : ℝ)⁻¹ * ∑ j : Fin n, d j * u j) * d i
    calc
      ∑ j : Fin n, ((n : ℝ)⁻¹ * (d i * d j)) * u j =
          ((n : ℝ)⁻¹ * d i) * ∑ j : Fin n, d j * u j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ((n : ℝ)⁻¹ * ∑ j : Fin n, d j * u j) * d i := by ring
  have hP_quad : ∀ u : Fin n → ℝ, u ⬝ᵥ (P *ᵥ u) = (n : ℝ)⁻¹ * (∑ i : Fin n, d i * u i) ^ 2 := by
    intro u
    rw [hP_mulVec]
    simp only [dotProduct]
    have hmul : ∀ i : Fin n, u i * (((n : ℝ)⁻¹ * ∑ j : Fin n, d j * u j) * d i) =
        ((n : ℝ)⁻¹ * ∑ j : Fin n, d j * u j) * (d i * u i) := fun i ↦ by ring
    simp_rw [hmul, ← Finset.mul_sum]
    rw [sq]
    ring
  have hM_one : M_red *ᵥ 1 = 0 := by
    ext i
    change ((H - P) *ᵥ 1) i = (0 : ℝ)
    rw [Matrix.sub_mulVec, Pi.sub_apply, hessianMat_mulVec_one_apply, hP_mulVec]
    have hsum1 : ∑ j : Fin n, d j * (1 : Fin n → ℝ) j = (n : ℝ) := by
      simpa [mul_one] using hd_sum
    have hd_eq : (matExp (symmWithDiag z y)) i i = d i := rfl
    rw [hd_eq, hsum1, inv_mul_cancel₀ hn_ne]
    simp only [one_mul, sub_self]
  have hH1_symm : ∀ u : Fin n → ℝ, (1 : Fin n → ℝ) ⬝ᵥ (H *ᵥ u) = u ⬝ᵥ (H *ᵥ 1) := by
    intro u
    have hvec : (1 : Fin n → ℝ) ᵥ* H = H *ᵥ (1 : Fin n → ℝ) := by
      rw [← Matrix.mulVec_transpose, hH_symm.eq]
    rw [Matrix.dotProduct_mulVec, hvec, dotProduct_comm]
  have h_expand : ∀ u : Fin n → ℝ,
      let c : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, d i * u i
      (u - c • (1 : Fin n → ℝ)) ⬝ᵥ (H *ᵥ (u - c • (1 : Fin n → ℝ))) =
        u ⬝ᵥ (M_red *ᵥ u) := by
    intro u c
    have hH_sub : H *ᵥ (u - c • (1 : Fin n → ℝ)) = H *ᵥ u - c • (H *ᵥ (1 : Fin n → ℝ)) := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul]
    rw [hH_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, hH1_symm u, hessianMat_mulVec_one z y]
    have hd1 : (1 : Fin n → ℝ) ⬝ᵥ d = (n : ℝ) := by
      simpa [dotProduct] using hd_sum
    have hud : u ⬝ᵥ d = ∑ i : Fin n, d i * u i := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hd1, hud]
    change u ⬝ᵥ (H *ᵥ u) - c * (∑ i : Fin n, d i * u i) -
        (c * (∑ i : Fin n, d i * u i) - c * (c * (n : ℝ))) =
      u ⬝ᵥ ((H - P) *ᵥ u)
    rw [Matrix.sub_mulVec, dotProduct_sub, hP_quad]
    dsimp only [c]
    have hinv : (n : ℝ)⁻¹ * (n : ℝ) = 1 := inv_mul_cancel₀ hn_ne
    let S : ℝ := ∑ i : Fin n, d i * u i
    calc
      u ⬝ᵥ (H *ᵥ u) - ((n : ℝ)⁻¹ * S) * S -
          (((n : ℝ)⁻¹ * S) * S - ((n : ℝ)⁻¹ * S) * (((n : ℝ)⁻¹ * S) * (n : ℝ))) =
        u ⬝ᵥ (H *ᵥ u) - ((n : ℝ)⁻¹ * S) * S -
          (((n : ℝ)⁻¹ * S) * S - ((n : ℝ)⁻¹ * (n : ℝ)) * (((n : ℝ)⁻¹ * S) * S)) := by
        ring
      _ = u ⬝ᵥ (H *ᵥ u) - (n : ℝ)⁻¹ * S ^ 2 := by
        rw [hinv]; ring
  refine ⟨reducedHessian_eq_of_normalized z y hnorm, ?_, ?_, ?_, ?_⟩
  · ext u
    rw [LinearMap.mem_ker, Matrix.toLin'_apply, Submodule.mem_span_singleton]
    constructor
    · intro hu
      let c : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, d i * u i
      let v : Fin n → ℝ := u - c • (1 : Fin n → ℝ)
      have hv_quad : v ⬝ᵥ (H *ᵥ v) = 0 := by
        rw [h_expand u, hu, dotProduct_zero]
      have hv_zero : v = 0 := by
        by_contra hv_ne
        have hpos : 0 < star v ⬝ᵥ (H *ᵥ v) := (posDef_hessianMat z y).dotProduct_mulVec_pos hv_ne
        simp only [star_trivial] at hpos
        linarith
      refine ⟨c, ?_⟩
      exact (sub_eq_zero.mp hv_zero).symm
    · rintro ⟨c, rfl⟩
      rw [Matrix.mulVec_smul, hM_one, smul_zero]
  · rw [isSymm_le_iff_dotProduct_mulVec Matrix.isSymm_zero hM_symm]
    intro u
    simp only [Matrix.zero_mulVec, dotProduct_zero]
    let c : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, d i * u i
    let v : Fin n → ℝ := u - c • (1 : Fin n → ℝ)
    have hE_pd := posDef_matExp (isSymm_symmWithDiag z y)
    have hmin_pos : 0 < symmMinEig (matExp (symmWithDiag z y))
        (isSymm_matExp (isSymm_symmWithDiag z y)) :=
      symmMinEig_pos_of_posDef hE_pd
    have hH_nonneg : 0 ≤ v ⬝ᵥ (H *ᵥ v) :=
      le_trans (mul_nonneg hmin_pos.le (dotProduct_self_star_nonneg v |>.trans_eq (by simp)))
        (hessianMat_dotProduct_mulVec_bounds z y v).1
    exact (h_expand u).symm ▸ hH_nonneg
  · exact sub_le_sub_right (hessianMat_loewner_bounds z y).2.1 P
  · rw [isSymm_le_iff_dotProduct_mulVec hDP_symm
      (by ext i j; simp [Matrix.one_apply, eq_comm])]
    intro u
    rw [Matrix.sub_mulVec, dotProduct_sub, hP_quad, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul]
    have hD_quad : u ⬝ᵥ (D *ᵥ u) = ∑ i : Fin n, d i * u i ^ 2 := by
      simp only [D, dotProduct, Matrix.mulVec_diagonal]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hu_quad : u ⬝ᵥ u = ∑ i : Fin n, u i ^ 2 := by
      simp only [dotProduct, sq]
    rw [hD_quad, hu_quad]
    exact diag_sub_rankOne_quadForm_le_half_n d
      (fun i ↦ matExp_diag_pos (isSymm_symmWithDiag z y) i) hd_sum u

/-- Global Loewner bounds on the reduced Hessian at any point $y \in \mathbb{R}^n$:
$0 \preceq \nabla^2 F(y) \preceq \frac{n}{2} I$. -/
theorem reducedHessian_bounds {n : ℕ} [NeZero n] (z : Fin (strictLowerDim n) → ℝ)
    (y : Fin n → ℝ) :
    0 ≤ reducedHessian z y ∧
      reducedHessian z y ≤ ((n : ℝ) / 2) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have htr_pos : 0 < (matExp (symmWithDiag z y)).trace :=
    Finset.sum_pos (fun i _ ↦ matExp_diag_pos (isSymm_symmWithDiag z y) i) Finset.univ_nonempty
  let s : ℝ := Real.log ((matExp (symmWithDiag z y)).trace / (n : ℝ))
  let yNorm : Fin n → ℝ := y + fun _ ↦ -s
  have hnorm : ∑ i : Fin n, (matExp (symmWithDiag z yNorm)) i i = (n : ℝ) := by
    have hcomm : Commute (symmWithDiag z y) ((-s) • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
      ext i j; simp [Matrix.mul_apply, Matrix.one_apply, mul_comm]
    have hdiag : (-s) • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ : Fin n ↦ -s) := by
      ext i j; by_cases hij : i = j <;> simp [hij]
    have hexp_shift :
        matExp (symmWithDiag z yNorm) = Real.exp (-s) • matExp (symmWithDiag z y) := by
      rw [show yNorm = y + fun _ ↦ -s from rfl, symmWithDiag_add_const, matExp_def,
        Matrix.exp_add_of_commute _ _ hcomm, hdiag, Matrix.exp_diagonal]
      ext i j
      have hexp : NormedSpace.exp (fun _ : Fin n ↦ -s) = fun _ ↦ Real.exp (-s) := by
        rw [Pi.exp_def]
        ext i
        exact (congrFun Real.exp_eq_exp_ℝ (-s)).symm
      simp [Matrix.mul_apply, Matrix.diagonal_apply, hexp, mul_comm, matExp_def]
    have htr : (matExp (symmWithDiag z yNorm)).trace =
        Real.exp (-s) * (matExp (symmWithDiag z y)).trace := by
      rw [hexp_shift, Matrix.trace_smul, smul_eq_mul]
    change (matExp (symmWithDiag z yNorm)).trace = (n : ℝ)
    rw [htr, Real.exp_neg, show Real.exp s = (matExp (symmWithDiag z y)).trace / (n : ℝ) from
      Real.exp_log (div_pos htr_pos hn_pos), inv_div,
      div_mul_cancel₀ _ htr_pos.ne']
  have hred := reducedObj_hessian_bounds z yNorm hnorm
  have heq : reducedHessian z y = reducedHessian z yNorm :=
    (reducedHessian_add_const z y (-s)).symm
  rw [heq, hred.1]
  exact ⟨hred.2.2.1, hred.2.2.2.1.trans hred.2.2.2.2⟩

/-- Global Lipschitz continuity of $\nabla F$ with constant $n / 2$ in the Euclidean norm:
$\|\nabla F(y_1) - \nabla F(y_2)\|_2 \le \frac{n}{2} \|y_1 - y_2\|_2$. -/
theorem gradReducedObj_lipschitz {n : ℕ} [NeZero n] (z : Fin (strictLowerDim n) → ℝ)
    (y₁ y₂ : Fin n → ℝ) :
    Real.sqrt ((gradReducedObj z y₁ - gradReducedObj z y₂) ⬝ᵥ
        (gradReducedObj z y₁ - gradReducedObj z y₂)) ≤
      ((n : ℝ) / 2) * Real.sqrt ((y₁ - y₂) ⬝ᵥ (y₁ - y₂)) := by
  let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  let g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ e.symm (gradReducedObj z (e x))
  have hnorm_sq : ∀ v : EuclideanSpace ℝ (Fin n), ‖v‖ ^ 2 = (e v) ⬝ᵥ (e v) := by
    intro v
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    simp only [dotProduct, sq]
    rfl
  have hderiv : ∀ x : EuclideanSpace ℝ (Fin n),
      HasFDerivAt g
        (e.symm.toContinuousLinearMap.comp
          ((Matrix.toLin' (reducedHessian z (e x))).toContinuousLinearMap.comp
            e.toContinuousLinearMap)) x := by
    intro x
    exact e.symm.hasFDerivAt.comp x
      ((hasFDerivAt_gradReducedObj z (e x)).comp x e.hasFDerivAt)
  have hbound : ∀ x : EuclideanSpace ℝ (Fin n), ‖fderiv ℝ g x‖ ≤ (n : ℝ) / 2 := by
    intro x
    rw [(hderiv x).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    let M : Matrix (Fin n) (Fin n) ℝ := reducedHessian z (e x)
    have hM_symm : M.IsSymm := by
      ext i j
      simp only [M, reducedHessian_def, Matrix.transpose_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      rw [(isSymm_hessianMat z (e x)).apply i j]
      ring
    have hM_bounds := reducedHessian_bounds z (e x)
    have hH : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hM_symm
    let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
    have hUU : U * Uᵀ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.prop
    have hU'U : Uᵀ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.prop
    have hspec : M = U * Matrix.diagonal hH.eigenvalues * Uᵀ := by
      simpa [U, Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using
        hH.spectral_theorem
    have heig_nonneg : ∀ k : Fin n, 0 ≤ hH.eigenvalues k := by
      intro k
      have hpos : M.PosSemidef := by
        rw [← Matrix.nonneg_iff_posSemidef]
        exact hM_bounds.1
      exact hpos.eigenvalues_nonneg k
    have heig_le : ∀ k : Fin n, hH.eigenvalues k ≤ (n : ℝ) / 2 := by
      intro k
      have h1 := le_symmMaxEig_of_mulVec_eq hM_symm
        (v := fun i ↦ U i k) (μ := hH.eigenvalues k) ?_ ?_
      · exact h1.trans (le_symmMaxEig_of_le_smul_one hM_symm hM_bounds.2)
      · intro h0
        have hcol : (Uᵀ * U) k k = 0 := by
          simp [Matrix.mul_apply, congrFun h0]
        rw [hU'U, Matrix.one_apply_eq] at hcol
        norm_num at hcol
      · ext i
        conv_lhs => rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        have hU'k : Uᵀ *ᵥ (fun j ↦ U j k) = Pi.single k 1 := by
          ext j
          have := congrArg (fun A : Matrix (Fin n) (Fin n) ℝ ↦ A j k) hU'U
          simpa [Matrix.mul_apply, Matrix.one_apply, Pi.single_apply, eq_comm,
            Matrix.mulVec, dotProduct] using this
        rw [hU'k]
        simp [Matrix.mulVec, dotProduct, Matrix.diagonal_apply, Pi.single_apply, mul_comm]
    let w : Fin n → ℝ := Uᵀ *ᵥ (e v)
    have hMw_eq : M *ᵥ (e v) = U *ᵥ (fun k ↦ hH.eigenvalues k * w k) := by
      conv_lhs => rw [hspec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      congr 1
      ext k
      simp [w, Matrix.mulVec, dotProduct, Matrix.diagonal_apply]
    have hw_norm : w ⬝ᵥ w = (e v) ⬝ᵥ (e v) := by
      change (Uᵀ *ᵥ (e v)) ⬝ᵥ (Uᵀ *ᵥ (e v)) = (e v) ⬝ᵥ (e v)
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec, hUU,
        Matrix.one_mulVec]
    have hM_norm_sq : (M *ᵥ (e v)) ⬝ᵥ (M *ᵥ (e v)) =
        ∑ k : Fin n, (hH.eigenvalues k * w k) ^ 2 := by
      rw [hMw_eq, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hU'U,
        Matrix.one_mulVec]
      simp [dotProduct, sq]
    have h_sq_le :
        ‖e.symm (M *ᵥ e v)‖ ^ 2 ≤ (((n : ℝ) / 2) * ‖v‖) ^ 2 := by
      rw [hnorm_sq, show e (e.symm (M *ᵥ e v)) = M *ᵥ e v from e.apply_symm_apply _,
        hM_norm_sq, mul_pow, hnorm_sq, ← hw_norm]
      calc
        ∑ k : Fin n, (hH.eigenvalues k * w k) ^ 2 =
            ∑ k : Fin n, hH.eigenvalues k ^ 2 * w k ^ 2 := by
          refine Finset.sum_congr rfl fun k _ ↦ by ring
        _ ≤ ∑ k : Fin n, ((n : ℝ) / 2) ^ 2 * w k ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (heig_nonneg k) (heig_le k) 2)
            (sq_nonneg _)
        _ = ((n : ℝ) / 2) ^ 2 * (w ⬝ᵥ w) := by
          rw [← Finset.mul_sum]
          simp [dotProduct, sq]
    have hrhs_nn : 0 ≤ ((n : ℝ) / 2) * ‖v‖ := by positivity
    exact le_of_sq_le_sq h_sq_le hrhs_nn
  have hlip := convex_univ.norm_image_sub_le_of_norm_fderiv_le
    (fun x _ ↦ (hderiv x).differentiableAt) (fun x _ ↦ hbound x)
    (Set.mem_univ (e.symm y₂)) (Set.mem_univ (e.symm y₁))
  have hlhs_nn : 0 ≤ (gradReducedObj z y₁ - gradReducedObj z y₂) ⬝ᵥ
      (gradReducedObj z y₁ - gradReducedObj z y₂) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hlhs : Real.sqrt ((gradReducedObj z y₁ - gradReducedObj z y₂) ⬝ᵥ
      (gradReducedObj z y₁ - gradReducedObj z y₂)) = ‖g (e.symm y₁) - g (e.symm y₂)‖ := by
    rw [Real.sqrt_eq_iff_mul_self_eq hlhs_nn (norm_nonneg _), ← sq, hnorm_sq]
    simp [g, e.apply_symm_apply]
  have hrhs_nn : 0 ≤ (y₁ - y₂) ⬝ᵥ (y₁ - y₂) :=
    Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _
  have hrhs : Real.sqrt ((y₁ - y₂) ⬝ᵥ (y₁ - y₂)) = ‖e.symm y₁ - e.symm y₂‖ := by
    rw [Real.sqrt_eq_iff_mul_self_eq hrhs_nn (norm_nonneg _), ← sq, hnorm_sq]
    simp [e.apply_symm_apply]
  rw [hlhs, hrhs]
  exact hlip

/-! ### Section S6: Quadrature Preconditioning and Spectral Certificates -/

/-- $r$-point quadrature preconditioner
$M_r = \sum_{j=1}^r a_j (e^{t_j A} \circ e^{(1-t_j) A})$. -/
@[expose] def quadraturePrecond {n r : ℕ} (t a : Fin r → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ∑ j : Fin r, a j • (matExp (t j • A) ⊙ matExp ((1 - t j) • A))

/-- Definitional expansion of `quadraturePrecond`. -/
theorem quadraturePrecond_def {n r : ℕ} (t a : Fin r → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    quadraturePrecond t a A = ∑ j : Fin r, a j • (matExp (t j • A) ⊙ matExp ((1 - t j) • A)) :=
  rfl

/-- Entrywise evaluation of `quadraturePrecond`. -/
@[simp] theorem quadraturePrecond_apply {n r : ℕ} (t a : Fin r → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) :
    quadraturePrecond t a A i k =
      ∑ j : Fin r, a j * ((matExp (t j • A)) i k * (matExp ((1 - t j) • A)) i k) := by
  simp [quadraturePrecond, Matrix.sum_apply, Matrix.smul_apply, Matrix.hadamard_apply,
    smul_eq_mul]

/-- Symmetry of $M_r$ whenever $A$ is symmetric. -/
theorem isSymm_quadraturePrecond {n r : ℕ} (t a : Fin r → ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (quadraturePrecond t a A).IsSymm := by
  ext i k
  simp only [Matrix.transpose_apply, quadraturePrecond_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hs1 : (matExp (t j • A)).IsSymm := isSymm_matExp (hA.smul (t j))
  have hs2 : (matExp ((1 - t j) • A)).IsSymm := isSymm_matExp (hA.smul (1 - t j))
  rw [hs1.apply i k, hs2.apply i k]

/-- Positive definiteness of the quadrature preconditioner $M_r$ for symmetric $A$, nonempty
quadrature order $r \ge 1$, and strictly positive weights $a_j > 0$, via the Schur product
theorem. -/
theorem posDef_quadraturePrecond {n r : ℕ} [NeZero r] (t a : Fin r → ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (ha : ∀ j : Fin r, 0 < a j) :
    (quadraturePrecond t a A).PosDef := by
  have hterm : ∀ j : Fin r, (a j • (matExp (t j • A) ⊙ matExp ((1 - t j) • A))).PosDef := by
    intro j
    have hp1 : (matExp (t j • A)).PosDef := posDef_matExp (hA.smul (t j))
    have hp2 : (matExp ((1 - t j) • A)).PosDef := posDef_matExp (hA.smul (1 - t j))
    exact (hp1.hadamard_of_minEigenvalue_shift hp2).smul (ha j)
  rw [quadraturePrecond_def]
  exact Finset.Nonempty.cons_induction
    (fun j ↦ by simpa using hterm j)
    (fun j s _ _ hs ↦ by
      rw [Finset.sum_cons]
      exact (hterm j).add hs)
    Finset.univ_nonempty

private lemma hadamard_matExp_quadForm_spectral {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (u : Fin n → ℝ) (s : ℝ) :
    let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
    let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
    let B : Matrix (Fin n) (Fin n) ℝ := Uᵀ * Matrix.diagonal u * U
    u ⬝ᵥ ((matExp (s • A) ⊙ matExp ((1 - s) • A)) *ᵥ u) =
      ∑ k : Fin n, ∑ l : Fin n,
        (B k l) ^ 2 * Real.exp (s * hH.eigenvalues k + (1 - s) * hH.eigenvalues l) := by
  intro hH U B
  have hquad :
      u ⬝ᵥ ((matExp (s • A) ⊙ matExp ((1 - s) • A)) *ᵥ u) =
        (Matrix.diagonal u * matExp (s • A) * Matrix.diagonal u *
          matExp ((1 - s) • A)).trace := by
    have hsym2 : (matExp ((1 - s) • A)).IsSymm := isSymm_matExp (hA.smul (1 - s))
    simp only [dotProduct, Matrix.mulVec, Matrix.hadamard_apply, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Matrix.diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsym2.apply j i]
    ring
  rw [hquad]
  have hspec : A = U * Matrix.diagonal hH.eigenvalues * Uᵀ ∧ U * Uᵀ = 1 ∧ Uᵀ * U = 1 := by
    refine ⟨?_, ?_, ?_⟩
    · have hs := hH.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] at hs
      simpa [U, Function.comp_def] using hs
    · have hm := Unitary.coe_mul_star_self hH.eigenvectorUnitary
      rw [Unitary.coe_star, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] at hm
      exact hm
    · have hm := Unitary.coe_star_mul_self hH.eigenvectorUnitary
      rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hm
      exact hm
  obtain ⟨hA_spec, hUU, hUU'⟩ := hspec
  have hU_unit : IsUnit U := ⟨⟨U, Uᵀ, hUU, hUU'⟩, rfl⟩
  have hU_inv : U⁻¹ = Uᵀ := Matrix.inv_eq_right_inv hUU
  have hexp_s : ∀ t : ℝ,
      matExp (t • A) = U * Matrix.diagonal (fun k ↦ Real.exp (t * hH.eigenvalues k)) * Uᵀ := by
    intro t
    have hsmul : t • A = U * Matrix.diagonal (fun k ↦ t * hH.eigenvalues k) * U⁻¹ := by
      rw [hU_inv]
      conv_lhs => rw [hA_spec]
      ext i j
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul, mul_ite,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [matExp_def, hsmul, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, Pi.exp_def, hU_inv]
    have hdiag_exp :
        Matrix.diagonal (fun i ↦ NormedSpace.exp (t * hH.eigenvalues i)) =
          Matrix.diagonal (fun k ↦ Real.exp (t * hH.eigenvalues k)) := by
      congr 1
      ext k
      exact congrFun Real.exp_eq_exp_ℝ.symm _
    rw [hdiag_exp]
  rw [hexp_s s, hexp_s (1 - s)]
  let D1 := Matrix.diagonal (fun k ↦ Real.exp (s * hH.eigenvalues k))
  let D2 := Matrix.diagonal (fun l ↦ Real.exp ((1 - s) * hH.eigenvalues l))
  have hB_symm : B.IsSymm := by
    ext k l
    simp [B, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm, mul_left_comm, mul_assoc]
  have hcyc :
      (Matrix.diagonal u * (U * D1 * Uᵀ) * Matrix.diagonal u * (U * D2 * Uᵀ)).trace =
        (B * D1 * B * D2).trace := by
    have h1 :
        Matrix.diagonal u * (U * D1 * Uᵀ) * Matrix.diagonal u * (U * D2 * Uᵀ) =
          (Matrix.diagonal u * U) * (D1 * (Uᵀ * Matrix.diagonal u * U) * D2 * Uᵀ) := by
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    have h2 :
        D1 * (Uᵀ * Matrix.diagonal u * U) * D2 * Uᵀ * (Matrix.diagonal u * U) =
          D1 * B * D2 * B := by
      simp only [B, Matrix.mul_assoc]
    rw [h2, Matrix.trace_mul_cycle]
    simp only [Matrix.mul_assoc]
  rw [hcyc]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, D1, D2, Matrix.diagonal_apply,
    mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [hB_symm.apply l k, Real.exp_add]
  ring

private lemma quadraturePrecond_quadForm_spectral {n r : ℕ} (t a : Fin r → ℝ)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (u : Fin n → ℝ) :
    let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
    let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
    let B : Matrix (Fin n) (Fin n) ℝ := Uᵀ * Matrix.diagonal u * U
    u ⬝ᵥ (quadraturePrecond t a A *ᵥ u) =
      ∑ k : Fin n, ∑ l : Fin n,
        (B k l) ^ 2 *
          (∑ j : Fin r,
            a j * Real.exp (t j * hH.eigenvalues k + (1 - t j) * hH.eigenvalues l)) := by
  intro hH U B
  rw [quadraturePrecond_def]
  simp only [Matrix.sum_mulVec, Matrix.smul_mulVec, dotProduct_sum, dotProduct_smul, smul_eq_mul]
  simp_rw [hadamard_matExp_quadForm_spectral hA u]
  have hswap1 :
      (∑ j : Fin r,
        a j * ∑ k : Fin n, ∑ l : Fin n,
          (B k l) ^ 2 *
            Real.exp (t j * hH.eigenvalues k + (1 - t j) * hH.eigenvalues l)) =
        ∑ k : Fin n, ∑ l : Fin n,
          ∑ j : Fin r,
            a j * ((B k l) ^ 2 *
              Real.exp (t j * hH.eigenvalues k + (1 - t j) * hH.eigenvalues l)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
  change (∑ j : Fin r,
      a j * ∑ k : Fin n, ∑ l : Fin n,
        (B k l) ^ 2 * Real.exp (t j * hH.eigenvalues k + (1 - t j) * hH.eigenvalues l)) = _
  rw [hswap1]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma hessianMat_quadForm_spectral {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (x u : Fin n → ℝ) :
    let A := symmWithDiag z x
    let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (isSymm_symmWithDiag z x)
    let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
    let B : Matrix (Fin n) (Fin n) ℝ := Uᵀ * Matrix.diagonal u * U
    u ⬝ᵥ (hessianMat z x *ᵥ u) =
      ∑ k : Fin n, ∑ l : Fin n,
        (B k l) ^ 2 * dividedDiffExp (hH.eigenvalues k) (hH.eigenvalues l) := by
  intro A hH U B
  have hA : A.IsSymm := isSymm_symmWithDiag z x
  have h_entry : ∀ i j : Fin n,
      hessianMat z x i j =
        ∫ s in (0 : ℝ)..1, (matExp (s • A) ⊙ matExp ((1 - s) • A)) i j := by
    intro i j
    simp [hessianMat_apply, Matrix.hadamard_apply, A]
  have h_int : ∀ s : ℝ,
      u ⬝ᵥ ((matExp (s • A) ⊙ matExp ((1 - s) • A)) *ᵥ u) =
        ∑ k : Fin n, ∑ l : Fin n,
          (B k l) ^ 2 * Real.exp (s * hH.eigenvalues k + (1 - s) * hH.eigenvalues l) :=
    hadamard_matExp_quadForm_spectral hA u
  have hexp_spectral : ∀ t : ℝ,
      matExp (t • A) =
        U * Matrix.diagonal (fun k ↦ Real.exp (t * hH.eigenvalues k)) * Uᵀ := by
    intro t
    have hspec : A = U * Matrix.diagonal hH.eigenvalues * Uᵀ ∧ U * Uᵀ = 1 ∧ Uᵀ * U = 1 := by
      refine ⟨?_, ?_, ?_⟩
      · have hs := hH.spectral_theorem
        rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial] at hs
        simpa [U, Function.comp_def] using hs
      · have hm := Unitary.coe_mul_star_self hH.eigenvectorUnitary
        rw [Unitary.coe_star, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_eq_transpose_of_trivial] at hm
        exact hm
      · have hm := Unitary.coe_star_mul_self hH.eigenvectorUnitary
        rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hm
        exact hm
    obtain ⟨hA_spec, hUU, hUU'⟩ := hspec
    have hU_unit : IsUnit U := ⟨⟨U, Uᵀ, hUU, hUU'⟩, rfl⟩
    have hU_inv : U⁻¹ = Uᵀ := Matrix.inv_eq_right_inv hUU
    have hsmul : t • A = U * Matrix.diagonal (fun k ↦ t * hH.eigenvalues k) * U⁻¹ := by
      rw [hU_inv]
      conv_lhs => rw [hA_spec]
      ext a b
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, smul_eq_mul,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [matExp_def, hsmul, Matrix.exp_conj U _ hU_unit, Matrix.exp_diagonal, Pi.exp_def,
      hU_inv]
    have hdiag_exp :
        Matrix.diagonal (fun k ↦ NormedSpace.exp (t * hH.eigenvalues k)) =
          Matrix.diagonal (fun k ↦ Real.exp (t * hH.eigenvalues k)) := by
      congr 1
      ext k
      exact congrFun Real.exp_eq_exp_ℝ.symm _
    rw [hdiag_exp]
  have hint_ij : ∀ i j : Fin n,
      IntervalIntegrable
        (fun s : ℝ ↦ u i * ((matExp (s • A) ⊙ matExp ((1 - s) • A)) i j * u j))
        MeasureTheory.volume 0 1 := by
    intro i j
    refine Continuous.intervalIntegrable ?_ 0 1
    simp only [Matrix.hadamard_apply]
    simp_rw [hexp_spectral]
    fun_prop
  have hint_row : ∀ i : Fin n,
      IntervalIntegrable
        (fun s : ℝ ↦
          ∑ j : Fin n, u i * ((matExp (s • A) ⊙ matExp ((1 - s) • A)) i j * u j))
        MeasureTheory.volume 0 1 := by
    intro i
    refine Continuous.intervalIntegrable ?_ 0 1
    simp only [Matrix.hadamard_apply]
    simp_rw [hexp_spectral]
    fun_prop
  have hquad_int :
      u ⬝ᵥ (hessianMat z x *ᵥ u) =
        ∫ s in (0 : ℝ)..1, u ⬝ᵥ ((matExp (s • A) ⊙ matExp ((1 - s) • A)) *ᵥ u) := by
    simp only [dotProduct, Matrix.mulVec, h_entry, Finset.mul_sum]
    simp_rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
    have hrow : ∀ i : Fin n,
        (∑ j : Fin n,
          ∫ s in (0 : ℝ)..1, u i * ((matExp (s • A) ⊙ matExp ((1 - s) • A)) i j * u j)) =
        ∫ s in (0 : ℝ)..1,
          ∑ j : Fin n, u i * ((matExp (s • A) ⊙ matExp ((1 - s) • A)) i j * u j) := fun i ↦
      (intervalIntegral.integral_finsetSum fun j _ ↦ hint_ij i j).symm
    simp_rw [hrow]
    have hs := intervalIntegral.integral_finsetSum (s := Finset.univ)
      (f := fun (i : Fin n) (s : ℝ) ↦
        ∑ j : Fin n, u i * ((matExp (s • A) ⊙ matExp ((1 - s) • A)) i j * u j))
      fun i _ ↦ hint_row i
    rw [← hs]
  rw [hquad_int]
  simp_rw [h_int, dividedDiffExp_eq_integral]
  have hint_kl : ∀ k l : Fin n,
      IntervalIntegrable
        (fun s : ℝ ↦ (B k l) ^ 2 * Real.exp (s * hH.eigenvalues k + (1 - s) * hH.eigenvalues l))
        MeasureTheory.volume 0 1 := fun k l ↦
    (Continuous.intervalIntegrable (by fun_prop) 0 1).const_mul _
  have hs_outer := intervalIntegral.integral_finsetSum (s := Finset.univ)
    (μ := MeasureTheory.volume)
    (f := fun (k : Fin n) (s : ℝ) ↦
      ∑ l : Fin n,
        (B k l) ^ 2 * Real.exp (s * hH.eigenvalues k + (1 - s) * hH.eigenvalues l))
    fun k _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 1
  rw [hs_outer]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hs_inner := intervalIntegral.integral_finsetSum (s := Finset.univ)
    (μ := MeasureTheory.volume)
    (f := fun (l : Fin n) (s : ℝ) ↦
      (B k l) ^ 2 * Real.exp (s * hH.eigenvalues k + (1 - s) * hH.eigenvalues l))
    fun l _ ↦ hint_kl k l
  rw [hs_inner]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]

private lemma exp_midpoint_le_dividedDiffExp (a b : ℝ) :
    Real.exp ((1 / 2 : ℝ) * a + (1 - 1 / 2 : ℝ) * b) ≤ dividedDiffExp a b := by
  rw [dividedDiffExp_eq_integral]
  let f : ℝ → ℝ := fun s ↦ Real.exp (s * a + (1 - s) * b)
  have hf_int : IntervalIntegrable f MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have hsymm_int : (∫ s in (0 : ℝ)..1, f (1 - s)) = ∫ s in (0 : ℝ)..1, f s := by
    have h := intervalIntegral.integral_comp_sub_left f (1 : ℝ) (a := (0 : ℝ)) (b := 1)
    rw [sub_zero, sub_self] at h
    exact h
  have hf_sub_int : IntervalIntegrable (fun s ↦ f (1 - s)) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) 0 1
  have havg_int :
      (∫ s in (0 : ℝ)..1, f s) = ∫ s in (0 : ℝ)..1, (f s + f (1 - s)) / 2 := by
    have hadd : (∫ s in (0 : ℝ)..1, (f s + f (1 - s)) / 2) =
        ((∫ s in (0 : ℝ)..1, f s) + (∫ s in (0 : ℝ)..1, f (1 - s))) / 2 := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_add hf_int hf_sub_int]
    rw [hadd, hsymm_int]
    ring
  rw [havg_int]
  have hconst :
      Real.exp ((1 / 2 : ℝ) * a + (1 - 1 / 2 : ℝ) * b) =
        ∫ _ in (0 : ℝ)..1, Real.exp ((1 / 2 : ℝ) * a + (1 - 1 / 2 : ℝ) * b) := by
    simp
  rw [hconst]
  refine intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
    ((hf_int.add hf_sub_int).div_const 2) fun s _ ↦ ?_
  have hprod : f s * f (1 - s) = (Real.exp ((1 / 2 : ℝ) * a + (1 - 1 / 2 : ℝ) * b)) ^ 2 := by
    dsimp only [f]
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    congr 1
    ring
  have hamgm : 2 * Real.exp ((1 / 2 : ℝ) * a + (1 - 1 / 2 : ℝ) * b) ≤ f s + f (1 - s) := by
    have hsq : 0 ≤ (Real.sqrt (f s) - Real.sqrt (f (1 - s))) ^ 2 := sq_nonneg _
    have h1 : Real.sqrt (f s) ^ 2 = f s := Real.sq_sqrt (Real.exp_pos _).le
    have h2 : Real.sqrt (f (1 - s)) ^ 2 = f (1 - s) := Real.sq_sqrt (Real.exp_pos _).le
    have h12 : Real.sqrt (f s) * Real.sqrt (f (1 - s)) =
        Real.exp ((1 / 2 : ℝ) * a + (1 - 1 / 2 : ℝ) * b) := by
      rw [← Real.sqrt_mul (Real.exp_pos _).le, hprod, Real.sqrt_sq (Real.exp_pos _).le]
    nlinarith
  linarith

/-- Midpoint preconditioner lower bound: $M_1 = e^{A/2} \circ e^{A/2} \preceq H(x)$. -/
theorem midpointPrecond_le_hessian {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) :
    quadraturePrecond ![1 / 2] ![1] (symmWithDiag z x) ≤ hessianMat z x := by
  have hA : (symmWithDiag z x).IsSymm := isSymm_symmWithDiag z x
  rw [isSymm_le_iff_dotProduct_mulVec (isSymm_quadraturePrecond _ _ hA) (isSymm_hessianMat z x)]
  intro u
  rw [quadraturePrecond_quadForm_spectral _ _ hA u, hessianMat_quadForm_spectral z x u]
  refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
  simp only [Fin.sum_univ_one, Matrix.cons_val_zero, one_mul]
  exact mul_le_mul_of_nonneg_left (exp_midpoint_le_dividedDiffExp _ _) (sq_nonneg _)

/-- Spectral ratio function
$\phi_r(u) = \frac{\sinh(u/2)/(u/2)}{\sum_{j=1}^r a_j \cosh((t_j - \frac{1}{2}) u)}$
(with value $1 / \sum_{j=1}^r a_j$ at $u = 0$). -/
@[expose] def quadratureRatio {r : ℕ} (t a : Fin r → ℝ) (u : ℝ) : ℝ :=
  (if u = 0 then 1 else Real.sinh (u / 2) / (u / 2)) /
    (∑ j : Fin r, a j * Real.cosh ((t j - 1 / 2) * u))

/-- Definitional expansion of `quadratureRatio`. -/
theorem quadratureRatio_def {r : ℕ} (t a : Fin r → ℝ) (u : ℝ) :
    quadratureRatio t a u =
      (if u = 0 then 1 else Real.sinh (u / 2) / (u / 2)) /
        (∑ j : Fin r, a j * Real.cosh ((t j - 1 / 2) * u)) :=
  rfl

private lemma dividedDiffExp_eq_exp_mid_mul_sinh_div (a b : ℝ) :
    dividedDiffExp a b =
      Real.exp ((a + b) / 2) *
        (if a - b = 0 then 1 else Real.sinh ((a - b) / 2) / ((a - b) / 2)) := by
  by_cases hab : a - b = 0
  · have heq : a = b := sub_eq_zero.mp hab
    subst heq
    simp [dividedDiffExp_self]
  · have hne : a ≠ b := sub_ne_zero.mp hab
    rw [dividedDiffExp_of_ne hne, ite_eq_right_iff.mpr (fun h ↦ absurd h hab), Real.sinh_eq]
    have hnum : Real.exp ((a + b) / 2) *
        ((Real.exp ((a - b) / 2) - Real.exp (-((a - b) / 2))) / 2) =
        (Real.exp a - Real.exp b) / 2 := by
      rw [mul_div_assoc', mul_sub, ← Real.exp_add, ← Real.exp_add]
      have h1 : (a + b) / 2 + (a - b) / 2 = a := by ring
      have h2 : (a + b) / 2 + -((a - b) / 2) = b := by ring
      rw [h1, h2]
    calc
      (Real.exp a - Real.exp b) / (a - b) =
          ((Real.exp a - Real.exp b) / 2) / ((a - b) / 2) := by
        field_simp
      _ = Real.exp ((a + b) / 2) *
            ((Real.exp ((a - b) / 2) - Real.exp (-((a - b) / 2))) / 2) / ((a - b) / 2) := by
        rw [hnum]
      _ = Real.exp ((a + b) / 2) *
            ((Real.exp ((a - b) / 2) - Real.exp (-((a - b) / 2))) / 2 / ((a - b) / 2)) := by
        rw [mul_div_assoc]

/-- Two-sided spectral spread certificate for quadrature preconditioning: if the quadrature rule
$(t_j, a_j)$ has positive weights summing to $1$, underestimates $\int_0^1 e^{s u} \, ds$ for all
$u \in \mathbb{R}$, and satisfies $\phi_r(u) \le \beta$ for $|u| \le \lambda_{\max}(A[x; z]) -
\lambda_{\min}(A[x; z])$, then $M_r \preceq H(x) \preceq \beta M_r$. -/
theorem quadraturePrecond_certificate {n r : ℕ} [NeZero n]
    (z : Fin (strictLowerDim n) → ℝ) (x : Fin n → ℝ) (t a : Fin r → ℝ) (β : ℝ)
    (ha_pos : ∀ j : Fin r, 0 < a j) (ha_sum : ∑ j : Fin r, a j = 1)
    (hunder : ∀ u : ℝ, ∑ j : Fin r, a j * Real.exp (t j * u) ≤
      ∫ s in (0 : ℝ)..1, Real.exp (s * u))
    (hcert : ∀ u : ℝ,
      |u| ≤
        symmMaxEig (symmWithDiag z x) (isSymm_symmWithDiag z x) -
          symmMinEig (symmWithDiag z x) (isSymm_symmWithDiag z x) →
      quadratureRatio t a u ≤ β) :
    quadraturePrecond t a (symmWithDiag z x) ≤ hessianMat z x ∧
      hessianMat z x ≤ β • quadraturePrecond t a (symmWithDiag z x) := by
  let A := symmWithDiag z x
  have hA : A.IsSymm := isSymm_symmWithDiag z x
  let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let U : Matrix (Fin n) (Fin n) ℝ := hH.eigenvectorUnitary
  let lam : Fin n → ℝ := hH.eigenvalues
  have hlow : quadraturePrecond t a A ≤ hessianMat z x := by
    rw [isSymm_le_iff_dotProduct_mulVec (isSymm_quadraturePrecond t a hA) (isSymm_hessianMat z x)]
    intro u
    rw [quadraturePrecond_quadForm_spectral t a hA u, hessianMat_quadForm_spectral z x u]
    refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun l _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    have h_lhs :
        (∑ j : Fin r, a j * Real.exp (t j * lam k + (1 - t j) * lam l)) =
          Real.exp (lam l) * ∑ j : Fin r, a j * Real.exp (t j * (lam k - lam l)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hexp : t j * lam k + (1 - t j) * lam l = lam l + t j * (lam k - lam l) := by ring
      rw [hexp, Real.exp_add]
      ring
    have h_rhs :
        dividedDiffExp (lam k) (lam l) =
          Real.exp (lam l) * ∫ s in (0 : ℝ)..1, Real.exp (s * (lam k - lam l)) := by
      rw [dividedDiffExp_eq_integral, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      have hexp : s * lam k + (1 - s) * lam l = lam l + s * (lam k - lam l) := by ring
      rw [hexp, Real.exp_add]
    rw [h_lhs, h_rhs]
    exact mul_le_mul_of_nonneg_left (hunder (lam k - lam l)) (Real.exp_pos _).le
  have hup : hessianMat z x ≤ β • quadraturePrecond t a A := by
    rw [isSymm_le_iff_dotProduct_mulVec (isSymm_hessianMat z x)
      ((isSymm_quadraturePrecond t a hA).smul β)]
    intro u
    let B : Matrix (Fin n) (Fin n) ℝ := Uᵀ * Matrix.diagonal u * U
    have hB_symm : B.IsSymm := by
      ext k l
      simp [B, Matrix.mul_apply, Matrix.diagonal_apply, mul_comm, mul_left_comm, mul_assoc]
    rw [hessianMat_quadForm_spectral z x u, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      quadraturePrecond_quadForm_spectral t a hA u]
    let Q : Fin n → Fin n → ℝ := fun k l ↦
      ∑ j : Fin r, a j * Real.exp (t j * lam k + (1 - t j) * lam l)
    have hsym_quad :
        (∑ k : Fin n, ∑ l : Fin n, (B k l) ^ 2 * Q k l) =
          ∑ k : Fin n, ∑ l : Fin n, (B k l) ^ 2 * ((Q k l + Q l k) / 2) := by
      have hswap :
          (∑ k : Fin n, ∑ l : Fin n, (B k l) ^ 2 * Q l k) =
            ∑ k : Fin n, ∑ l : Fin n, (B k l) ^ 2 * Q k l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hB_symm.apply k l]
      have havg :
          (∑ k : Fin n, ∑ l : Fin n, (B k l) ^ 2 * ((Q k l + Q l k) / 2)) =
            ((∑ k : Fin n, ∑ l : Fin n, (B k l) ^ 2 * Q k l) +
              (∑ k : Fin n, ∑ l : Fin n, (B k l) ^ 2 * Q l k)) / 2 := by
        simp only [mul_add, mul_div_assoc', Finset.sum_add_distrib, ← Finset.sum_div]
      rw [havg, hswap]
      ring
    have hsym_quad' :
        (∑ k : Fin n, ∑ l : Fin n,
          (B k l) ^ 2 * ∑ j : Fin r, a j * Real.exp (t j * lam k + (1 - t j) * lam l)) =
          ∑ k : Fin n, ∑ l : Fin n, (B k l) ^ 2 * ((Q k l + Q l k) / 2) := hsym_quad
    change (∑ k : Fin n, ∑ l : Fin n, (B k l) ^ 2 * dividedDiffExp (lam k) (lam l)) ≤
        β * ∑ k : Fin n, ∑ l : Fin n,
          (B k l) ^ 2 * ∑ j : Fin r, a j * Real.exp (t j * lam k + (1 - t j) * lam l)
    rw [hsym_quad', Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    have hterm_eq :
        β * ((B k l) ^ 2 * ((Q k l + Q l k) / 2)) =
          (B k l) ^ 2 * (β * ((Q k l + Q l k) / 2)) := by ring
    rw [hterm_eq]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    let diff : ℝ := lam k - lam l
    have hspread :
        |diff| ≤ symmMaxEig A hA - symmMinEig A hA := by
      have hk_min := symmMinEig_le_eigenvalue A hA k
      have hk_max := eigenvalue_le_symmMaxEig A hA k
      have hl_min := symmMinEig_le_eigenvalue A hA l
      have hl_max := eigenvalue_le_symmMaxEig A hA l
      rw [abs_le]
      constructor <;> linarith
    have hphi := hcert diff hspread
    have hdenom_pos : 0 < ∑ j : Fin r, a j * Real.cosh ((t j - 1 / 2) * diff) := by
      have hge : ∑ j : Fin r, a j ≤ ∑ j : Fin r, a j * Real.cosh ((t j - 1 / 2) * diff) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        calc
          a j = a j * 1 := (mul_one _).symm
          _ ≤ a j * Real.cosh ((t j - 1 / 2) * diff) :=
            mul_le_mul_of_nonneg_left (Real.one_le_cosh _) (ha_pos j).le
      linarith
    have hnum_le :
        (if diff = 0 then 1 else Real.sinh (diff / 2) / (diff / 2)) ≤
          β * ∑ j : Fin r, a j * Real.cosh ((t j - 1 / 2) * diff) :=
      (div_le_iff₀ hdenom_pos).mp hphi
    have havg_cosh :
        (Q k l + Q l k) / 2 =
          Real.exp ((lam k + lam l) / 2) *
            ∑ j : Fin r, a j * Real.cosh ((t j - 1 / 2) * diff) := by
      dsimp only [Q]
      rw [← Finset.sum_add_distrib, Finset.sum_div, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Real.cosh_eq]
      have e1 : t j * lam k + (1 - t j) * lam l =
          (lam k + lam l) / 2 + (t j - 1 / 2) * diff := by
        dsimp only [diff]; ring
      have e2 : t j * lam l + (1 - t j) * lam k =
          (lam k + lam l) / 2 + -((t j - 1 / 2) * diff) := by
        dsimp only [diff]; ring
      rw [e1, e2, Real.exp_add, Real.exp_add]
      ring
    rw [dividedDiffExp_eq_exp_mid_mul_sinh_div, havg_cosh]
    calc
      Real.exp ((lam k + lam l) / 2) *
          (if diff = 0 then 1 else Real.sinh (diff / 2) / (diff / 2)) ≤
          Real.exp ((lam k + lam l) / 2) *
            (β * ∑ j : Fin r, a j * Real.cosh ((t j - 1 / 2) * diff)) :=
        mul_le_mul_of_nonneg_left hnum_le (Real.exp_pos _).le
      _ = β * (Real.exp ((lam k + lam l) / 2) *
            ∑ j : Fin r, a j * Real.cosh ((t j - 1 / 2) * diff)) := by ring
  exact ⟨hlow, hup⟩

private lemma two_mul_add_one_le_three_pow (k : ℕ) : 2 * k + 1 ≤ 3 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have h3 : 1 ≤ 3 ^ k := Nat.one_le_pow k 3 (by norm_num)
    calc
      2 * (k + 1) + 1 = (2 * k + 1) + 2 := by ring
      _ ≤ 3 ^ k + 2 * 3 ^ k := by omega
      _ = 3 ^ (k + 1) := by ring

/-- The $2$-point Gauss--Legendre quadrature rule on $[0, 1]$ with nodes
$t = (\frac{1}{2} - \frac{\sqrt{3}}{6}, \frac{1}{2} + \frac{\sqrt{3}}{6})$ and weights
$a = (\frac{1}{2}, \frac{1}{2})$ underestimates $\int_0^1 e^{s u} \, ds$ for every
$u \in \mathbb{R}$. -/
theorem twoPointGaussLegendre_underestimates_exp (u : ℝ) :
    ∑ j : Fin 2,
      (![(1 / 2 : ℝ), 1 / 2] j) *
        Real.exp ((![1 / 2 - Real.sqrt 3 / 6, 1 / 2 + Real.sqrt 3 / 6] j) * u) ≤
      ∫ s in (0 : ℝ)..1, Real.exp (s * u) := by
  have hint_eq :
      (∫ s in (0 : ℝ)..1, Real.exp (s * u)) =
        Real.exp (u / 2) * (if u = 0 then 1 else Real.sinh (u / 2) / (u / 2)) := by
    have h1 := dividedDiffExp_eq_integral u 0
    have h2 := dividedDiffExp_eq_exp_mid_mul_sinh_div u 0
    simp only [mul_zero, add_zero, sub_zero] at h1 h2
    exact h1.symm.trans h2
  have hquad_eq :
      (∑ j : Fin 2,
        (![(1 / 2 : ℝ), 1 / 2] j) *
          Real.exp ((![1 / 2 - Real.sqrt 3 / 6, 1 / 2 + Real.sqrt 3 / 6] j) * u)) =
        Real.exp (u / 2) * Real.cosh (u / (2 * Real.sqrt 3)) := by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsqrt_ne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    have h1 : (1 / 2 - Real.sqrt 3 / 6) * u = u / 2 + -(u / (2 * Real.sqrt 3)) := by
      have : Real.sqrt 3 / 6 = 1 / (2 * Real.sqrt 3) := by
        field_simp
        linarith
      rw [this]
      ring
    have h2 : (1 / 2 + Real.sqrt 3 / 6) * u = u / 2 + u / (2 * Real.sqrt 3) := by
      have : Real.sqrt 3 / 6 = 1 / (2 * Real.sqrt 3) := by
        field_simp
        linarith
      rw [this]
      ring
    rw [h1, h2, Real.exp_add, Real.exp_add, Real.cosh_eq]
    ring
  rw [hquad_eq, hint_eq]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  by_cases hu : u = 0
  · subst hu
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hu)]
    have hu2 : u / 2 ≠ 0 := div_ne_zero hu two_ne_zero
    have hsum_lhs :
        HasSum (fun k : ℕ ↦ (u / (2 * Real.sqrt 3)) ^ (2 * k) / ((2 * k).factorial : ℝ))
          (Real.cosh (u / (2 * Real.sqrt 3))) :=
      Real.hasSum_cosh _
    have hsum_rhs :
        HasSum (fun k : ℕ ↦ (u / 2) ^ (2 * k) / ((2 * k + 1).factorial : ℝ))
          (Real.sinh (u / 2) / (u / 2)) := by
      have hs := (Real.hasSum_sinh (u / 2)).div_const (u / 2)
      refine hs.congr_fun fun k ↦ ?_
      rw [pow_succ, div_div, mul_div_mul_right _ _ hu2]
    refine hasSum_le (fun k ↦ ?_) hsum_lhs hsum_rhs
    have hsq3 : (2 * Real.sqrt 3) ^ 2 = 12 := by
      calc
        (2 * Real.sqrt 3) ^ 2 = 4 * Real.sqrt 3 ^ 2 := by ring
        _ = 4 * 3 := by rw [Real.sq_sqrt (by norm_num)]
        _ = 12 := by norm_num
    have hpow_eq :
        (u / (2 * Real.sqrt 3)) ^ (2 * k) = (u / 2) ^ (2 * k) / (3 ^ k : ℝ) := by
      rw [pow_mul, pow_mul, ← div_pow, div_pow, hsq3]
      congr 1
      ring
    rw [hpow_eq, div_div]
    have hnum_nonneg : 0 ≤ (u / 2) ^ (2 * k) := by
      rw [pow_mul]
      exact pow_nonneg (sq_nonneg _) k
    have hden_pos : (0 : ℝ) < ((2 * k + 1).factorial : ℝ) :=
      Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hden_le : ((2 * k + 1).factorial : ℝ) ≤ (3 ^ k : ℝ) * ((2 * k).factorial : ℝ) := by
      have hnat : (2 * k + 1).factorial ≤ 3 ^ k * (2 * k).factorial := by
        rw [Nat.factorial_succ]
        exact Nat.mul_le_mul_right _ (two_mul_add_one_le_three_pow k)
      exact_mod_cast hnat
    exact div_le_div_of_nonneg_left hnum_nonneg hden_pos hden_le

end Papers.arxiv_2609_19028
