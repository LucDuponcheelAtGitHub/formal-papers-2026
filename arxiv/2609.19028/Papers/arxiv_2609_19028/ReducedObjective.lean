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

import Papers.arxiv_2609_19028.Variational
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Scale-Eliminated Reduced Objective, Gradient, and Hessian

Formalization of the scale-eliminated reduced variational problem from Appendix Section S5
(`Options not adopted`) of the source paper:

1. **Exact scale elimination**: minimizing $c \mapsto f(y + c\mathbf{1})$ over $c \in \mathbb{R}$
   for $y$ with $\mathbf{1}^{\mathsf{T}} y = 0$ yields the reduced objective
   $F(y) = n + n \log(\mathrm{tr}(e^{A[y; z]}) / n)$.
2. **Gradient and Hessian via `HasFDerivAt`**:
   $\nabla F(y) = \frac{n}{\mathrm{tr}(e^{A[y; z]})} \mathrm{diag}(e^{A[y; z]})$ and
   $\nabla^2 F(y) = \frac{n}{\mathrm{tr}(e^{A[y; z]})} H(y) -
   \frac{n}{\mathrm{tr}(e^{A[y; z]})^2} d(y) d(y)^{\mathsf{T}}$, which reduces to
   $H(y) - \frac{1}{n} d d^{\mathsf{T}}$ at any normalized point
   $\sum_{i=1}^n (e^{A[y; z]})_{ii} = n$ and is invariant under shifts $y \mapsto y + c\mathbf{1}$.

## Main declarations

- `reducedObj`, `reducedObj_def`: scale-eliminated objective $F(y)$.
- `gradReducedObj`, `gradReducedObj_def`: gradient $\nabla F(y)$.
- `reducedHessian`, `reducedHessian_def`: Hessian $\nabla^2 F(y)$.
- `reducedObj_min_varObj`: exact minimization characterization of $F(y)$.
- `hasFDerivAt_reducedObj`, `fderiv_reducedObj_apply`: Fréchet derivative of $F$.
- `hasFDerivAt_gradReducedObj`, `reducedHessian_eq_of_normalized`,
  `reducedHessian_add_const`: Fréchet derivative of $\nabla F$, normalized form
  $H - \frac{1}{n} d d^{\mathsf{T}}$, and shift invariance along $\mathbf{1}$.

## Source correspondence

- `arXiv:2609.19028v2`, Appendix Section S5 (lines 1356–1363):
  `reducedObj`, `gradReducedObj`, `reducedHessian`, `reducedObj_min_varObj`,
  `hasFDerivAt_reducedObj`, `hasFDerivAt_gradReducedObj`, `reducedHessian_eq_of_normalized`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_19028

open scoped Matrix

attribute [local simp] CorrMat.diag_eq_one

/-- Scale-eliminated reduced objective $F(y) = n + n \log(\mathrm{tr}(e^{A[y; z]}) / n)$. -/
@[expose] def reducedObj {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (y : Fin n → ℝ) : ℝ :=
  (n : ℝ) + (n : ℝ) * Real.log ((matExp (symmWithDiag z y)).trace / (n : ℝ))

/-- Definitional expansion of `reducedObj`. -/
theorem reducedObj_def {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (y : Fin n → ℝ) :
    reducedObj z y =
      (n : ℝ) + (n : ℝ) * Real.log ((matExp (symmWithDiag z y)).trace / (n : ℝ)) :=
  rfl

/-- Gradient of the scale-eliminated reduced objective $F(y)$:
$\nabla F(y) = \frac{n}{\mathrm{tr}(e^{A[y; z]})} \mathrm{diag}(e^{A[y; z]})$. -/
@[expose] def gradReducedObj {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (y : Fin n → ℝ) :
    Fin n → ℝ :=
  ((n : ℝ) / (matExp (symmWithDiag z y)).trace) • (matExp (symmWithDiag z y)).diag

/-- Definitional expansion of `gradReducedObj`. -/
theorem gradReducedObj_def {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (y : Fin n → ℝ) :
    gradReducedObj z y =
      ((n : ℝ) / (matExp (symmWithDiag z y)).trace) • (matExp (symmWithDiag z y)).diag :=
  rfl

/-- Hessian of the scale-eliminated reduced objective $F(y)$:
$\nabla^2 F(y) = \frac{n}{\mathrm{tr}(e^{A[y; z]})} H(y) -
  \frac{n}{\mathrm{tr}(e^{A[y; z]})^2} d(y) d(y)^{\mathsf{T}}$. -/
@[expose] def reducedHessian {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (y : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  let tr := (matExp (symmWithDiag z y)).trace
  let d := (matExp (symmWithDiag z y)).diag
  ((n : ℝ) / tr) • hessianMat z y - ((n : ℝ) / tr ^ 2) • Matrix.of (fun i j ↦ d i * d j)

/-- Definitional expansion of `reducedHessian`. -/
theorem reducedHessian_def {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (y : Fin n → ℝ) :
    reducedHessian z y =
      ((n : ℝ) / (matExp (symmWithDiag z y)).trace) • hessianMat z y -
        ((n : ℝ) / (matExp (symmWithDiag z y)).trace ^ 2) •
          Matrix.of (fun i j ↦
            (matExp (symmWithDiag z y)).diag i * (matExp (symmWithDiag z y)).diag j) :=
  rfl

private lemma trace_matExp_symmWithDiag_pos' {n : ℕ} [NeZero n]
    (z : Fin (strictLowerDim n) → ℝ) (y : Fin n → ℝ) :
    0 < (matExp (symmWithDiag z y)).trace :=
  Finset.sum_pos (fun i _ ↦ matExp_diag_pos (isSymm_symmWithDiag z y) i) Finset.univ_nonempty

private lemma matExp_add_smul_one' {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) :
    matExp (A + c • (1 : Matrix (Fin n) (Fin n) ℝ)) = Real.exp c • matExp A := by
  have hcomm : Commute A (c • (1 : Matrix (Fin n) (Fin n) ℝ)) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.one_apply, mul_comm]
  have hdiag : c • (1 : Matrix (Fin n) (Fin n) ℝ) = Matrix.diagonal (fun _ : Fin n ↦ c) := by
    ext i j
    by_cases hij : i = j <;> simp [hij]
  rw [matExp_def, Matrix.exp_add_of_commute _ _ hcomm, hdiag, Matrix.exp_diagonal]
  ext i j
  have hexp : NormedSpace.exp (fun _ : Fin n ↦ c) = fun _ ↦ Real.exp c := by
    rw [Pi.exp_def]
    ext i
    exact (congrFun Real.exp_eq_exp_ℝ c).symm
  simp [Matrix.mul_apply, Matrix.diagonal_apply, hexp, mul_comm, matExp_def]

private lemma matExp_symmWithDiag_add_const' {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (y : Fin n → ℝ) (c : ℝ) :
    matExp (symmWithDiag z (y + fun _ ↦ c)) = Real.exp c • matExp (symmWithDiag z y) := by
  rw [symmWithDiag_add_const, matExp_add_smul_one']

/-- Exact scale elimination: for $y \in \mathbb{R}^n$ with $\mathbf{1}^{\mathsf{T}} y = 0$,
minimizing $c \mapsto f(y + c\mathbf{1})$ over $c \in \mathbb{R}$ attains $F(y)$ at
$c^{\ast} = -\log(\mathrm{tr}(e^{A[y; z]})/n)$. -/
theorem reducedObj_min_varObj {n : ℕ} [NeZero n] (z : Fin (strictLowerDim n) → ℝ)
    (y : Fin n → ℝ) (hy : ∑ i : Fin n, y i = 0) :
    let cStar := -Real.log ((matExp (symmWithDiag z y)).trace / (n : ℝ))
    varObj z (y + fun _ ↦ cStar) = reducedObj z y ∧
      ∀ c : ℝ, reducedObj z y ≤ varObj z (y + fun _ ↦ c) := by
  intro cStar
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have htr_pos : 0 < (matExp (symmWithDiag z y)).trace := trace_matExp_symmWithDiag_pos' z y
  have hvar : ∀ c : ℝ, varObj z (y + fun _ ↦ c) =
      Real.exp c * (matExp (symmWithDiag z y)).trace - (n : ℝ) * c := by
    intro c
    rw [varObj_def, matExp_symmWithDiag_add_const', Matrix.trace_smul, smul_eq_mul]
    simp only [Pi.add_apply, Finset.sum_add_distrib, hy, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hexp_cStar : Real.exp cStar = (n : ℝ) / (matExp (symmWithDiag z y)).trace := by
    rw [show cStar = -Real.log ((matExp (symmWithDiag z y)).trace / (n : ℝ)) from rfl,
      Real.exp_neg, Real.exp_log (div_pos htr_pos hn_pos), inv_div]
  refine ⟨?_, ?_⟩
  · rw [hvar cStar, hexp_cStar]
    have htr_ne : (matExp (symmWithDiag z y)).trace ≠ 0 := htr_pos.ne'
    have h1 : (n : ℝ) / (matExp (symmWithDiag z y)).trace * (matExp (symmWithDiag z y)).trace =
        (n : ℝ) := div_mul_cancel₀ _ htr_ne
    rw [h1]
    simp only [cStar, reducedObj_def]
    ring
  · intro c
    rw [hvar c, reducedObj_def]
    let s : ℝ := Real.log ((matExp (symmWithDiag z y)).trace / (n : ℝ))
    have htr_eq : (matExp (symmWithDiag z y)).trace = (n : ℝ) * Real.exp s := by
      have hs : Real.exp s = (matExp (symmWithDiag z y)).trace / (n : ℝ) :=
        Real.exp_log (div_pos htr_pos hn_pos)
      rw [hs, mul_div_cancel₀ _ hn_pos.ne']
    have hineq : (c + s) + 1 ≤ Real.exp (c + s) := Real.add_one_le_exp (c + s)
    calc
      (n : ℝ) + (n : ℝ) * s = (n : ℝ) * ((c + s) + 1) - (n : ℝ) * c := by ring
      _ ≤ (n : ℝ) * Real.exp (c + s) - (n : ℝ) * c := by gcongr
      _ = Real.exp c * ((n : ℝ) * Real.exp s) - (n : ℝ) * c := by
          rw [Real.exp_add]; ring
      _ = Real.exp c * (matExp (symmWithDiag z y)).trace - (n : ℝ) * c := by
          rw [← htr_eq]

private lemma hasFDerivAt_trace_matExp {n : ℕ} (z : Fin (strictLowerDim n) → ℝ) (y : Fin n → ℝ) :
    HasFDerivAt (fun w ↦ (matExp (symmWithDiag z w)).trace)
      (∑ i : Fin n, (matExp (symmWithDiag z y)) i i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) y := by
  have hsum : HasFDerivAt (fun w ↦ varObj z w + ∑ i : Fin n, w i)
      ((∑ i : Fin n, ((matExp (symmWithDiag z y)) i i - 1) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) +
        (∑ i : Fin n, ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)) y :=
    (hasFDerivAt_varObj z y).add
      (HasFDerivAt.fun_sum fun i _ ↦
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt)
  convert hsum using 1
  · ext w; simp [varObj_def]
  · ext u
    simp only [add_apply, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ by ring

/-- Fréchet derivative of the reduced objective $F(y)$:
$\mathrm{D}F(y)(u) = \nabla F(y)^{\mathsf{T}} u$. -/
theorem hasFDerivAt_reducedObj {n : ℕ} [NeZero n] (z : Fin (strictLowerDim n) → ℝ)
    (y : Fin n → ℝ) :
    HasFDerivAt (reducedObj z)
      (∑ i : Fin n, gradReducedObj z y i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) y := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have htr_pos : 0 < (matExp (symmWithDiag z y)).trace := trace_matExp_symmWithDiag_pos' z y
  have hdiv : HasFDerivAt (fun w ↦ (matExp (symmWithDiag z w)).trace / (n : ℝ))
      (((n : ℝ)⁻¹) • (∑ i : Fin n, (matExp (symmWithDiag z y)) i i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)) y := by
    simpa only [div_eq_mul_inv] using (hasFDerivAt_trace_matExp z y).mul_const (n : ℝ)⁻¹
  have hlog := (Real.hasDerivAt_log (div_pos htr_pos hn_pos).ne').comp_hasFDerivAt y hdiv
  have hmul := (hlog.const_mul (n : ℝ)).const_add (n : ℝ)
  have heq :
      (∑ i : Fin n, gradReducedObj z y i •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) =
      (n : ℝ) • (((matExp (symmWithDiag z y)).trace / (n : ℝ))⁻¹ •
        (((n : ℝ)⁻¹) • (∑ i : Fin n, (matExp (symmWithDiag z y)) i i •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i))) := by
    ext u
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, gradReducedObj_def, Matrix.diag_apply]
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
    have htr_ne : (matExp (symmWithDiag z y)).trace ≠ 0 := htr_pos.ne'
    field_simp
  rw [heq]
  exact hmul

/-- Directional derivative evaluation of $F(y)$:
$\mathrm{D}F(y)(u) = \nabla F(y) \cdot u$. -/
theorem fderiv_reducedObj_apply {n : ℕ} [NeZero n] (z : Fin (strictLowerDim n) → ℝ)
    (y u : Fin n → ℝ) :
    fderiv ℝ (reducedObj z) y u = gradReducedObj z y ⬝ᵥ u := by
  rw [(hasFDerivAt_reducedObj z y).fderiv]
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct]

/-- Fréchet derivative of $\nabla F$: at every $y \in \mathbb{R}^n$,
$\mathrm{D}(\nabla F)(y) = \mathrm{reducedHessian}(z, y)$. -/
theorem hasFDerivAt_gradReducedObj {n : ℕ} [NeZero n] (z : Fin (strictLowerDim n) → ℝ)
    (y : Fin n → ℝ) :
    HasFDerivAt (gradReducedObj z)
      (Matrix.toLin' (reducedHessian z y)).toContinuousLinearMap y := by
  have htr_pos : 0 < (matExp (symmWithDiag z y)).trace := trace_matExp_symmWithDiag_pos' z y
  have htr_ne : (matExp (symmWithDiag z y)).trace ≠ 0 := htr_pos.ne'
  have hdiag :
      HasFDerivAt (fun w i ↦ (matExp (symmWithDiag z w)).diag i)
        (Matrix.toLin' (hessianMat z y)).toContinuousLinearMap y := by
    have hsub := (hasFDerivAt_gradVarObj z y).add_const (fun _ : Fin n ↦ (1 : ℝ))
    convert hsub using 1
    ext w i
    simp
  have hinv_tr :
      HasFDerivAt (fun w ↦ (n : ℝ) / (matExp (symmWithDiag z w)).trace)
        ((-(n : ℝ) / (matExp (symmWithDiag z y)).trace ^ 2) •
          (∑ j : Fin n, (matExp (symmWithDiag z y)) j j •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)) y := by
    have hinv := (hasDerivAt_inv htr_ne).comp_hasFDerivAt y (hasFDerivAt_trace_matExp z y)
    have hmul := hinv.const_mul (n : ℝ)
    convert hmul using 1
    · ext w; simp [div_eq_mul_inv]
    · ext u
      simp only [FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply, Finset.sum_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
      ring
  change HasFDerivAt (fun w i ↦ gradReducedObj z w i)
    (ContinuousLinearMap.pi fun i ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
        (Matrix.toLin' (reducedHessian z y)).toContinuousLinearMap) y
  · rw [hasFDerivAt_pi]
    intro i
    have hi :
        HasFDerivAt (fun w ↦ (matExp (symmWithDiag z w)).diag i)
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
            (Matrix.toLin' (hessianMat z y)).toContinuousLinearMap) y := by
      have h1 :
          HasFDerivAt
            (fun w ↦ (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i)
              (fun j ↦ (matExp (symmWithDiag z w)).diag j))
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp
              (Matrix.toLin' (hessianMat z y)).toContinuousLinearMap) y :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp y hdiag
      exact h1
    have hprod := hinv_tr.mul hi
    convert hprod using 1
    · ext w; simp [gradReducedObj_def, Pi.smul_apply, smul_eq_mul]
    · ext u
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
        add_apply, FunLike.coe_smul, FunLike.coe_sum,
        Pi.smul_apply, Finset.sum_apply, smul_eq_mul, reducedHessian_def]
      change ((Matrix.toLin' _ u) i) = _
      rw [Matrix.toLin'_apply, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
        Matrix.of_apply, Matrix.diag_apply]
      have hsum :
          (∑ j : Fin n, (matExp (symmWithDiag z y)) i i * (matExp (symmWithDiag z y)) j j * u j) =
            (matExp (symmWithDiag z y)) i i *
              ∑ j : Fin n, (matExp (symmWithDiag z y)) j j * u j := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hsum]
      ring

/-- At any normalized point $\sum_{i=1}^n (e^{A[y; z]})_{ii} = n$, the reduced Hessian
`reducedHessian z y` equals $H(y) - \frac{1}{n} d d^{\mathsf{T}}$. -/
theorem reducedHessian_eq_of_normalized {n : ℕ} [NeZero n] (z : Fin (strictLowerDim n) → ℝ)
    (y : Fin n → ℝ) (hnorm : ∑ i : Fin n, (matExp (symmWithDiag z y)) i i = (n : ℝ)) :
    reducedHessian z y =
      hessianMat z y - ((n : ℝ)⁻¹) •
        Matrix.of (fun i j ↦
          (matExp (symmWithDiag z y)).diag i * (matExp (symmWithDiag z y)).diag j) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have htr : (matExp (symmWithDiag z y)).trace = (n : ℝ) := hnorm
  rw [reducedHessian_def, htr, div_self hn_ne, one_smul]
  have hdiv : (n : ℝ) / (n : ℝ) ^ 2 = (n : ℝ)⁻¹ := by
    rw [sq, div_mul_cancel_left₀ hn_ne]
  rw [hdiv]

/-- Shift invariance of the reduced Hessian along $\mathbf{1}$:
$\nabla^2 F(y + c\mathbf{1}) = \nabla^2 F(y)$. -/
theorem reducedHessian_add_const {n : ℕ} (z : Fin (strictLowerDim n) → ℝ)
    (y : Fin n → ℝ) (c : ℝ) :
    reducedHessian z (y + fun _ ↦ c) = reducedHessian z y := by
  have htr : (matExp (symmWithDiag z (y + fun _ ↦ c))).trace =
      Real.exp c * (matExp (symmWithDiag z y)).trace := by
    rw [matExp_symmWithDiag_add_const', Matrix.trace_smul, smul_eq_mul]
  have hd : (matExp (symmWithDiag z (y + fun _ ↦ c))).diag =
      Real.exp c • (matExp (symmWithDiag z y)).diag := by
    ext i
    simp [matExp_symmWithDiag_add_const']
  have hH : hessianMat z (y + fun _ ↦ c) = Real.exp c • hessianMat z y := by
    ext i j
    simp only [hessianMat_apply, Matrix.smul_apply, smul_eq_mul]
    have hintegrand (s : ℝ) :
        (matExp (s • symmWithDiag z (y + fun _ ↦ c))) i j *
          (matExp ((1 - s) • symmWithDiag z (y + fun _ ↦ c))) i j =
        Real.exp c *
          ((matExp (s • symmWithDiag z y)) i j * (matExp ((1 - s) • symmWithDiag z y)) i j) := by
      have h1 : matExp (s • symmWithDiag z (y + fun _ ↦ c)) =
          Real.exp (s * c) • matExp (s • symmWithDiag z y) := by
        rw [symmWithDiag_add_const, smul_add, smul_smul, matExp_add_smul_one']
      have h2 : matExp ((1 - s) • symmWithDiag z (y + fun _ ↦ c)) =
          Real.exp ((1 - s) * c) • matExp ((1 - s) • symmWithDiag z y) := by
        rw [symmWithDiag_add_const, smul_add, smul_smul, matExp_add_smul_one']
      rw [h1, h2]
      simp only [Matrix.smul_apply, smul_eq_mul]
      calc
        Real.exp (s * c) * (matExp (s • symmWithDiag z y)) i j *
            (Real.exp ((1 - s) * c) * (matExp ((1 - s) • symmWithDiag z y)) i j) =
          (Real.exp (s * c) * Real.exp ((1 - s) * c)) *
            ((matExp (s • symmWithDiag z y)) i j * (matExp ((1 - s) • symmWithDiag z y)) i j) := by
          ring
        _ = Real.exp c *
            ((matExp (s • symmWithDiag z y)) i j * (matExp ((1 - s) • symmWithDiag z y)) i j) := by
          rw [← Real.exp_add, show s * c + (1 - s) * c = c by ring]
    simp_rw [hintegrand, intervalIntegral.integral_const_mul]
  have hexp_ne : Real.exp c ≠ 0 := Real.exp_ne_zero c
  ext i j
  simp only [reducedHessian_def, Matrix.sub_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    htr, hd, hH, Pi.smul_apply]
  field_simp

end Papers.arxiv_2609_19028
