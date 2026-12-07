module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olivier Vu Thanh, Nicolas Gillis,
   "Maximum-Volume Nonnegative Matrix Factorization", arXiv:2602.04795 (v3),
   https://arxiv.org/abs/2602.04795. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.KroneckerGradient
public import PaperLib.LinearAlgebra.Matrix.Metzler
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2602_04795.AdgradAndTitan
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Analysis.Matrix.LogDet
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Analysis.Matrix.PosDef

/-!
# Normalized MaxVol NMF and Row-Wise Normalized Gradient Calculus

Formalization under standard Lean axioms of Section 4 (Normalized MaxVol NMF objective,
row-wise $\ell_2$-normalized Gram matrix properties, exact Fréchet and Frobenius gradients
with respect to $H$, and the Section 4.1 `Adgrad2` specialization onto $\mathbb{R}^{r \times n}_+$)
of Olivier Vu Thanh and Nicolas Gillis,
*Maximum-Volume Nonnegative Matrix Factorization* (`arXiv:2602.04795v3`).

## Main declarations

- `rowNorm`, `rowNormalizeVec`, `rowNormalize`, `rowNormDiag`: row-wise $\ell_2$-norm and
  row-normalized matrix $\widetilde{H} = S^{-1} H$.
- `rowNormalize_gram_diag`, `rowNormalize_gram_posSemidef`, `rowNormalize_gram_entry_bounds`:
  structural properties of $\widetilde{H}\widetilde{H}^\top$ (unit diagonal, positive
  semidefiniteness, and $[0, 1]$ entry bounds for nonnegative $H$ with nonzero rows).
- `normMaxVolObj`, `tildeDDelta`, `normMaxVolGradH`, `rowNormalizeFDeriv`: Normalized MaxVol NMF
  objective and partial gradient with respect to $H$.
- `hasFDerivAt_rowNormalize_row`, `hasFDerivAt_normMaxVolObj_H`, `hasGradientAt_normMaxVolObj_H`:
  exact Fréchet and Frobenius gradient theorems for $H \mapsto f(W, H)$.
- `nMaxVolAdgrad2Init`, `nMaxVolAdgrad2HLoop`, `nMaxVolAdgrad2OuterStep`,
  `nMaxVolAdgrad2Init_nonneg`, `nMaxVolAdgrad2OuterStep_nonneg`, `nMaxVolAdgrad2_iterate_nonneg`:
  Section 4.1 `Adgrad2` solver for N-MaxVol NMF projecting $H$ onto $\mathbb{R}^{r \times n}_+$.

## Source correspondence

- `MaxVol-NMF-arXiv.tex` (`arXiv:2602.04795v3`, Section 4):
  - Row-wise $\ell_2$-normalized factor, Gram matrix properties, and Normalized MaxVol NMF
    objective: `rowNorm`, `rowNormalize`, `rowNormDiag`, `rowNormalize_gram_diag`,
    `rowNormalize_gram_posSemidef`, `rowNormalize_gram_entry_bounds`, `normMaxVolObj`.
  - Exact Fréchet and Frobenius partial gradients with respect to $H$ and `Adgrad2` specialization
    for N-MaxVol NMF (Section 4.1): `tildeDDelta`, `normMaxVolGradH`,
    `hasFDerivAt_rowNormalize_row`, `hasFDerivAt_normMaxVolObj_H`, `hasGradientAt_normMaxVolObj_H`,
    `nMaxVolAdgrad2Init`, `nMaxVolAdgrad2HLoop`, `nMaxVolAdgrad2OuterStep`,
    `nMaxVolAdgrad2Init_nonneg`, `nMaxVolAdgrad2OuterStep_nonneg`, `nMaxVolAdgrad2_iterate_nonneg`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2602_04795

noncomputable section

open Filter Finset Matrix Topology

section OperatorToPiBridge

open scoped Matrix.Norms.Operator

private noncomputable def piToOpMatrixCLE (r : ℕ) :
    (Fin r → Fin r → ℝ) ≃L[ℝ] Matrix (Fin r) (Fin r) ℝ :=
  { (Matrix.ofLinearEquiv ℝ : (Fin r → Fin r → ℝ) ≃ₗ[ℝ] Matrix (Fin r) (Fin r) ℝ) with
    continuous_toFun := continuous_id
    continuous_invFun := continuous_id }

private lemma hasFDerivAt_log_det_pi {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef) :
    ∃ D : (Fin r → Fin r → ℝ) →L[ℝ] ℝ,
      HasFDerivAt (fun M : Fin r → Fin r → ℝ ↦ Real.log (Matrix.of M).det) D
        ((piToOpMatrixCLE r).symm A) ∧
        ∀ dA : Fin r → Fin r → ℝ, D dA = (A⁻¹ * Matrix.of dA).trace := by
  let E := piToOpMatrixCLE r
  obtain ⟨Dop, hop, hDop⟩ : ∃ Dop : Matrix (Fin r) (Fin r) ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun M : Matrix (Fin r) (Fin r) ℝ ↦ Real.log M.det) Dop A ∧
        ∀ dA, Dop dA = (A⁻¹ * dA).trace :=
    ⟨_, Matrix.hasFDerivAt_log_det_of_posDef hA, fun _ ↦ rfl⟩
  exact ⟨Dop.comp E.toContinuousLinearMap,
    (E.apply_symm_apply A ▸ hop).comp (E.symm A) E.hasFDerivAt,
    fun dA ↦ hDop (Matrix.of dA)⟩

end OperatorToPiBridge

open scoped Matrix.Norms.Frobenius InnerProductSpace

section PrivateHelpers

private lemma isHermitian_of_isSymm {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ}
    (hG : G.IsSymm) : G.IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hG

private lemma isSymm_of_isHermitian {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ}
    (hG : G.IsHermitian) : G.IsSymm := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hG
  exact hG

private lemma frobenius_inner_eq_trace_transpose_mul {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) ℝ) : ⟪A, B⟫_ℝ = (Aᵀ * B).trace := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul A B

private lemma posDef_add_smul_one_of_posSemidef {r : ℕ} {G : Matrix (Fin r) (Fin r) ℝ}
    (hG : G.PosSemidef) {delta : ℝ} (hdelta : 0 < delta) :
    (G + delta • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := by
  have h1 : (delta • (1 : Matrix (Fin r) (Fin r) ℝ)).PosDef := Matrix.PosDef.one.smul hdelta
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by simpa using hG.isHermitian.add h1.isHermitian, fun x hx ↦ ?_⟩
  simpa [Matrix.add_mulVec, dotProduct_add, star_trivial] using
    add_pos_of_nonneg_of_pos (hG.dotProduct_mulVec_nonneg x) (h1.dotProduct_mulVec_pos hx)

private noncomputable def matrixToPiCLE (r n : ℕ) :
    Matrix (Fin r) (Fin n) ℝ ≃L[ℝ] (Fin r → Fin n → ℝ) :=
  { (Matrix.ofLinearEquiv ℝ : (Fin r → Fin n → ℝ) ≃ₗ[ℝ] Matrix (Fin r) (Fin n) ℝ).symm with
    continuous_toFun := continuous_id
    continuous_invFun := continuous_id }

@[simp]
private lemma matrixToPiCLE_apply (r n : ℕ) (M : Matrix (Fin r) (Fin n) ℝ)
    (i : Fin r) (j : Fin n) : matrixToPiCLE r n M i j = M i j := rfl

@[simp]
private lemma matrixToPiCLE_symm_apply (r n : ℕ) (f : Fin r → Fin n → ℝ)
    (i : Fin r) (j : Fin n) : (matrixToPiCLE r n).symm f i j = f i j := rfl

end PrivateHelpers

/-! ### Row-Wise Normalized N-MaxVol NMF and Gradient Calculus -/

section NormalizedMaxVol

variable {m r n : ℕ}

/-- Euclidean ($\ell_2$) norm of row `k` of `H`. -/
def rowNorm (H : Matrix (Fin r) (Fin n) ℝ) (k : Fin r) : ℝ := Real.sqrt (∑ j, H k j ^ 2)

/-- Definitional expansion of `rowNorm`. -/
theorem rowNorm_def (H : Matrix (Fin r) (Fin n) ℝ) (k : Fin r) :
    rowNorm H k = Real.sqrt (∑ j, H k j ^ 2) := rfl

/-- Nonnegativity of `rowNorm`. -/
theorem rowNorm_nonneg (H : Matrix (Fin r) (Fin n) ℝ) (k : Fin r) : 0 ≤ rowNorm H k :=
  Real.sqrt_nonneg _

@[simp, grind =]
theorem rowNorm_sq (H : Matrix (Fin r) (Fin n) ℝ) (k : Fin r) :
    rowNorm H k ^ 2 = ∑ j, H k j ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Row-wise $\ell_2$-normalized vector map $h \mapsto h / \|h\|_2$. -/
def rowNormalizeVec (h : Fin n → ℝ) : Fin n → ℝ := fun j ↦ h j / Real.sqrt (∑ i, h i ^ 2)

/-- Definitional expansion of `rowNormalizeVec`. -/
theorem rowNormalizeVec_def (h : Fin n → ℝ) :
    rowNormalizeVec h = fun j ↦ h j / Real.sqrt (∑ i, h i ^ 2) := rfl

@[simp, grind =]
theorem rowNormalizeVec_apply (h : Fin n → ℝ) (j : Fin n) :
    rowNormalizeVec h j = h j / Real.sqrt (∑ i, h i ^ 2) := rfl

/-- Row-wise $\ell_2$-normalized matrix $\widetilde{H} = S^{-1} H$. -/
def rowNormalize (H : Matrix (Fin r) (Fin n) ℝ) : Matrix (Fin r) (Fin n) ℝ :=
  Matrix.of fun k j ↦ H k j / rowNorm H k

/-- Definitional expansion of `rowNormalize`. -/
theorem rowNormalize_def (H : Matrix (Fin r) (Fin n) ℝ) :
    rowNormalize H = Matrix.of fun k j ↦ H k j / rowNorm H k := rfl

@[simp, grind =]
theorem rowNormalize_apply (H : Matrix (Fin r) (Fin n) ℝ) (k : Fin r) (j : Fin n) :
    rowNormalize H k j = H k j / rowNorm H k := rfl

/-- Diagonal matrix $S = \mathrm{Diag}(\|H(1,:)\|_2, \dots, \|H(r,:)\|_2)$ of row norms. -/
def rowNormDiag (H : Matrix (Fin r) (Fin n) ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal (rowNorm H)

/-- Definitional expansion of `rowNormDiag`. -/
theorem rowNormDiag_def (H : Matrix (Fin r) (Fin n) ℝ) :
    rowNormDiag H = Matrix.diagonal (rowNorm H) := rfl

@[simp, grind =]
theorem rowNormDiag_apply (H : Matrix (Fin r) (Fin n) ℝ) (i j : Fin r) :
    rowNormDiag H i j = if i = j then rowNorm H i else 0 :=
  Matrix.diagonal_apply (rowNorm H) i j

/-- Each diagonal entry of $\widetilde{H}\widetilde{H}^\top$ equals `1` when all rows of `H` are
nonzero. -/
theorem rowNormalize_gram_diag {H : Matrix (Fin r) (Fin n) ℝ}
    (hH : ∀ i, rowNorm H i ≠ 0) (i : Fin r) :
    (rowNormalize H * (rowNormalize H)ᵀ) i i = 1 := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rowNormalize_apply]
  have hsum : ∑ x : Fin n, (H i x / rowNorm H i) * (H i x / rowNorm H i) =
      (∑ x : Fin n, H i x ^ 2) / rowNorm H i ^ 2 := by
    simp_rw [div_mul_div_comm, ← sq, ← Finset.sum_div]
  rw [hsum, ← rowNorm_sq H i, div_self (pow_ne_zero 2 (hH i))]

/-- The Gram matrix $\widetilde{H}\widetilde{H}^\top$ is positive semidefinite for every `H`. -/
theorem rowNormalize_gram_posSemidef (H : Matrix (Fin r) (Fin n) ℝ) :
    (rowNormalize H * (rowNormalize H)ᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose (rowNormalize H)

/-- Every entry of $\widetilde{H}\widetilde{H}^\top$ lies in `[0, 1]` when `H` is entrywise
nonnegative with nonzero rows. -/
theorem rowNormalize_gram_entry_bounds {H : Matrix (Fin r) (Fin n) ℝ}
    (hnonneg : H.IsEntrywiseNonneg) (hH : ∀ i, rowNorm H i ≠ 0) (i j : Fin r) :
    0 ≤ (rowNormalize H * (rowNormalize H)ᵀ) i j ∧
      (rowNormalize H * (rowNormalize H)ᵀ) i j ≤ 1 := by
  have h_entry_nn : ∀ a b, 0 ≤ rowNormalize H a b := fun a b ↦
    div_nonneg (hnonneg a b) (rowNorm_nonneg H a)
  refine ⟨?_, ?_⟩
  · simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (h_entry_nn i k) (h_entry_nn j k)
  · have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun k ↦ rowNormalize H i k) (fun k ↦ rowNormalize H j k)
    have hi : ∑ k : Fin n, rowNormalize H i k ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using rowNormalize_gram_diag hH i
    have hj : ∑ k : Fin n, rowNormalize H j k ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Matrix.transpose_apply, sq] using rowNormalize_gram_diag hH j
    have hsq_le : ((rowNormalize H * (rowNormalize H)ᵀ) i j) ^ 2 ≤ 1 := by
      simpa only [Matrix.mul_apply, Matrix.transpose_apply, hi, hj, mul_one] using hcs
    nlinarith [sq_nonneg ((rowNormalize H * (rowNormalize H)ᵀ) i j - 1)]

/-- Objective function of Normalized MaxVol NMF:
$f(W, H) = \frac{1}{2}\|X - WH\|_F^2 -
\lambda \log\det(\widetilde{H}\widetilde{H}^\top + \delta I)$. -/
def normMaxVolObj (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ‖X - W * H‖ ^ 2 -
    lam * Real.log (rowNormalize H * (rowNormalize H)ᵀ + delta • 1).det

/-- Definitional expansion of `normMaxVolObj`. -/
theorem normMaxVolObj_def (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ) :
    normMaxVolObj X lam delta W H =
      (1 / 2 : ℝ) * ‖X - W * H‖ ^ 2 -
        lam * Real.log (rowNormalize H * (rowNormalize H)ᵀ + delta • 1).det := rfl

/-- Auxiliary diagonal matrix
$\widetilde{D}_\delta = \mathrm{Diag}((\widetilde{H}\widetilde{H}^\top + \delta I)^{-1}
\widetilde{H}\widetilde{H}^\top)$. -/
def tildeDDelta (delta : ℝ) (Htilde : Matrix (Fin r) (Fin n) ℝ) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.diagonal
    (Matrix.diag ((Htilde * Htildeᵀ + delta • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹ *
      (Htilde * Htildeᵀ)))

/-- Definitional expansion of `tildeDDelta`. -/
theorem tildeDDelta_def (delta : ℝ) (Htilde : Matrix (Fin r) (Fin n) ℝ) :
    tildeDDelta delta Htilde =
      Matrix.diagonal
        (Matrix.diag ((Htilde * Htildeᵀ + delta • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹ *
          (Htilde * Htildeᵀ))) := rfl

@[simp, grind =]
theorem tildeDDelta_apply (delta : ℝ) (Htilde : Matrix (Fin r) (Fin n) ℝ) (i j : Fin r) :
    tildeDDelta delta Htilde i j =
      if i = j then
        ((Htilde * Htildeᵀ + delta • (1 : Matrix (Fin r) (Fin r) ℝ))⁻¹ *
          (Htilde * Htildeᵀ)) i i
      else 0 :=
  Matrix.diagonal_apply _ i j

/-- Partial gradient $\nabla_H f(W, H)$ of Normalized MaxVol NMF with respect to $H$. -/
def normMaxVolGradH (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ) :
    Matrix (Fin r) (Fin n) ℝ :=
  Wᵀ * (W * H - X) -
    (2 * lam) • ((rowNormDiag H)⁻¹ *
      ((rowNormalize H * (rowNormalize H)ᵀ + delta • 1)⁻¹ -
        tildeDDelta delta (rowNormalize H)) * rowNormalize H)

/-- Definitional expansion of `normMaxVolGradH`. -/
theorem normMaxVolGradH_def (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ) :
    normMaxVolGradH X lam delta W H =
      Wᵀ * (W * H - X) -
        (2 * lam) • ((rowNormDiag H)⁻¹ *
          ((rowNormalize H * (rowNormalize H)ᵀ + delta • 1)⁻¹ -
            tildeDDelta delta (rowNormalize H)) * rowNormalize H) := rfl

/-- Fréchet derivative operator of $h \mapsto h / \|h\|_2$ at $h \in \mathbb{R}^n$. -/
def rowNormalizeFDeriv (h : Fin n → ℝ) : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
  let s := Real.sqrt (∑ j, h j ^ 2)
  (s⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ)) -
    ((s ^ 3)⁻¹ • (∑ j : Fin n, h j •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)).smulRight h

/-- Definitional expansion of `rowNormalizeFDeriv`. -/
theorem rowNormalizeFDeriv_def (h : Fin n → ℝ) :
    rowNormalizeFDeriv h =
      let s := Real.sqrt (∑ j, h j ^ 2)
      (s⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ)) -
        ((s ^ 3)⁻¹ • (∑ j : Fin n, h j •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j)).smulRight h :=
  rfl

@[simp, grind =]
theorem rowNormalizeFDeriv_apply (h dh : Fin n → ℝ) (j : Fin n) :
    rowNormalizeFDeriv h dh j =
      (Real.sqrt (∑ i, h i ^ 2))⁻¹ * dh j -
        (Real.sqrt (∑ i, h i ^ 2) ^ 3)⁻¹ * (∑ i, h i * dh i) * h j := by
  simp only [rowNormalizeFDeriv_def, sub_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, sum_apply, ContinuousLinearMap.proj_apply,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- Fréchet differentiability of the row-normalization map $h \mapsto h / \|h\|_2$ at row
`H k` whenever `rowNorm H k ≠ 0`. -/
theorem hasFDerivAt_rowNormalize_row {H : Matrix (Fin r) (Fin n) ℝ} {k : Fin r}
    (hk : rowNorm H k ≠ 0) :
    HasFDerivAt (fun h : Fin n → ℝ ↦ fun j ↦ h j / Real.sqrt (∑ i, h i ^ 2))
      (rowNormalizeFDeriv (H k)) (H k) := by
  set h₀ : Fin n → ℝ := H k
  set s : ℝ := Real.sqrt (∑ i, h₀ i ^ 2)
  have hs : s ≠ 0 := hk
  have hsum_pos : 0 < ∑ i, h₀ i ^ 2 := by
    by_contra hle; push Not at hle; exact hs (Real.sqrt_eq_zero_of_nonpos hle)
  have hsq : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      HasFDerivAt (fun h : Fin n → ℝ ↦ h j ^ 2)
        ((2 * h₀ j) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) h₀ :=
    fun j _ ↦ by
      have hp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j).hasFDerivAt
        (x := h₀)
      refine (hp.pow 2).congr_fderiv ?_
      ext v; simp [smul_eq_mul]
  have hsum_fn : (fun h : Fin n → ℝ ↦ ∑ j : Fin n, h j ^ 2) =
      ∑ j : Fin n, fun h : Fin n → ℝ ↦ h j ^ 2 := by
    ext h; simp
  have hsum_deriv : HasFDerivAt (fun h : Fin n → ℝ ↦ ∑ j, h j ^ 2)
      (∑ j : Fin n, (2 * h₀ j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) h₀ := by
    rw [hsum_fn]; exact HasFDerivAt.sum hsq
  have hsqrt_deriv : HasFDerivAt (fun h : Fin n → ℝ ↦ Real.sqrt (∑ j, h j ^ 2))
      ((1 / (2 * s)) • ∑ j : Fin n, (2 * h₀ j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) h₀ :=
    hsum_deriv.sqrt hsum_pos.ne'
  have hinv_deriv := (hasDerivAt_inv hs).comp_hasFDerivAt h₀ hsqrt_deriv
  have hsmul_deriv := hinv_deriv.smul (hasFDerivAt_id h₀)
  have heq : (fun h : Fin n → ℝ ↦ fun j ↦ h j / Real.sqrt (∑ i, h i ^ 2)) =
      fun h : Fin n → ℝ ↦ (Real.sqrt (∑ j, h j ^ 2))⁻¹ • h := by
    funext h; ext j; simp [div_eq_inv_mul]
  rw [heq]
  refine hsmul_deriv.congr_fderiv ?_
  ext dh j
  simp only [rowNormalizeFDeriv_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, sum_apply, ContinuousLinearMap.proj_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, id_eq]
  have hsum_eq : (2 * s)⁻¹ * ∑ i : Fin n, 2 * h₀ i * dh i = s⁻¹ * ∑ i : Fin n, h₀ i * dh i := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    field_simp [hs]
  simp only [one_div]
  rw [hsum_eq]
  change s⁻¹ * dh j + -(s ^ 2)⁻¹ * (s⁻¹ * ∑ i, h₀ i * dh i) * h₀ j =
    s⁻¹ * dh j - ((s ^ 3)⁻¹ * ∑ i, h₀ i * dh i) * h₀ j
  field_simp [hs]
  ring

private lemma hasFDerivAt_rowNormalize_matrix {H : Matrix (Fin r) (Fin n) ℝ}
    (hH : ∀ k, rowNorm H k ≠ 0) :
    ∃ D : Matrix (Fin r) (Fin n) ℝ →L[ℝ] Matrix (Fin r) (Fin n) ℝ,
      HasFDerivAt rowNormalize D H ∧
        ∀ dH k j, D dH k j = (rowNorm H k)⁻¹ *
          (dH k j - (∑ l, rowNormalize H k l * dH k l) * rowNormalize H k j) := by
  let fpi : (Fin r → Fin n → ℝ) → (Fin r → Fin n → ℝ) := fun M k ↦ rowNormalizeVec (M k)
  let Dpi : (Fin r → Fin n → ℝ) →L[ℝ] (Fin r → Fin n → ℝ) :=
    ContinuousLinearMap.pi fun k ↦
      (rowNormalizeFDeriv (H k)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ Fin n → ℝ) k)
  have hpi : HasFDerivAt fpi Dpi (matrixToPiCLE r n H) := by
    rw [hasFDerivAt_pi]; intro k
    exact (hasFDerivAt_rowNormalize_row (hH k)).comp (matrixToPiCLE r n H)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ Fin n → ℝ) k).hasFDerivAt
  let D : Matrix (Fin r) (Fin n) ℝ →L[ℝ] Matrix (Fin r) (Fin n) ℝ :=
    (matrixToPiCLE r n).symm.toContinuousLinearMap.comp
      (Dpi.comp (matrixToPiCLE r n).toContinuousLinearMap)
  have hnorm : HasFDerivAt rowNormalize D H :=
    ((matrixToPiCLE r n).symm.hasFDerivAt (x := fpi (matrixToPiCLE r n H))).comp H
      (hpi.comp H (matrixToPiCLE r n).hasFDerivAt)
  refine ⟨D, hnorm, fun dH k j ↦ ?_⟩
  have hD_apply : D dH k j = rowNormalizeFDeriv (H k) (dH k) j := rfl
  rw [hD_apply, rowNormalizeFDeriv_apply]
  set s : ℝ := rowNorm H k
  have hs : s ≠ 0 := hH k
  have hH_eq : ∀ l, H k l = s * rowNormalize H k l := fun l ↦ (mul_div_cancel₀ (H k l) hs).symm
  have hdot : (∑ l, H k l * dH k l) = s * ∑ l, rowNormalize H k l * dH k l := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by rw [hH_eq l, mul_assoc]
  change s⁻¹ * dH k j - (s ^ 3)⁻¹ * (∑ l, H k l * dH k l) * H k j =
    s⁻¹ * (dH k j - (∑ l, rowNormalize H k l * dH k l) * rowNormalize H k j)
  rw [hdot, hH_eq j]; field_simp [hs]

private lemma hasFDerivAt_gram_add_smul_one (delta : ℝ) (M₀ : Matrix (Fin r) (Fin n) ℝ) :
    ∃ D : Matrix (Fin r) (Fin n) ℝ →L[ℝ] Matrix (Fin r) (Fin r) ℝ,
      HasFDerivAt (fun M : Matrix (Fin r) (Fin n) ℝ ↦ M * Mᵀ + delta • 1) D M₀ ∧
        ∀ dM, D dM = dM * M₀ᵀ + M₀ * dMᵀ := by
  let gpi : (Fin r → Fin n → ℝ) → (Fin r → Fin r → ℝ) :=
    fun M i j ↦ (∑ k : Fin n, M i k * M j k) + if i = j then delta else 0
  let proj : Fin r → Fin n → (Fin r → Fin n → ℝ) →L[ℝ] ℝ := fun i k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) k).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin r ↦ Fin n → ℝ) i)
  let Dpi : (Fin r → Fin n → ℝ) →L[ℝ] (Fin r → Fin r → ℝ) :=
    ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.pi fun j ↦
      ∑ k : Fin n, (M₀ j k • proj i k + M₀ i k • proj j k)
  have hpi : HasFDerivAt gpi Dpi (matrixToPiCLE r n M₀) := by
    rw [hasFDerivAt_pi]; intro i; rw [hasFDerivAt_pi]; intro j
    have hterm : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        HasFDerivAt (fun M : Fin r → Fin n → ℝ ↦ proj i k M * proj j k M)
          (M₀ j k • proj i k + M₀ i k • proj j k) (matrixToPiCLE r n M₀) := fun k _ ↦ by
      refine ((proj i k).hasFDerivAt.mul (proj j k).hasFDerivAt).congr_fderiv ?_
      ext dM
      simp only [add_apply, smul_apply, smul_eq_mul, proj, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.proj_apply]
      change M₀ i k * dM j k + M₀ j k * dM i k = M₀ j k * dM i k + M₀ i k * dM j k
      ring
    have hsum_fn : (fun M : Fin r → Fin n → ℝ ↦ ∑ k : Fin n, M i k * M j k) =
        ∑ k : Fin n, fun M : Fin r → Fin n → ℝ ↦ proj i k M * proj j k M := by
      ext M; simp [proj]
    have hsum : HasFDerivAt (fun M : Fin r → Fin n → ℝ ↦ ∑ k : Fin n, M i k * M j k)
        (∑ k : Fin n, (M₀ j k • proj i k + M₀ i k • proj j k)) (matrixToPiCLE r n M₀) := by
      rw [hsum_fn]; exact HasFDerivAt.sum hterm
    exact hsum.add_const (if i = j then delta else 0)
  let D : Matrix (Fin r) (Fin n) ℝ →L[ℝ] Matrix (Fin r) (Fin r) ℝ :=
    (matrixToPiCLE r r).symm.toContinuousLinearMap.comp
      (Dpi.comp (matrixToPiCLE r n).toContinuousLinearMap)
  have hfn : ((matrixToPiCLE r r).symm ∘ gpi ∘ matrixToPiCLE r n) =
      fun M : Matrix (Fin r) (Fin n) ℝ ↦ M * Mᵀ + delta • 1 := by
    funext M; ext i j
    by_cases hij : i = j <;> simp [gpi, Matrix.mul_apply, hij]
  have hgram : HasFDerivAt (fun M : Matrix (Fin r) (Fin n) ℝ ↦ M * Mᵀ + delta • 1) D M₀ := by
    rw [← hfn]
    exact ((matrixToPiCLE r r).symm.hasFDerivAt (x := gpi (matrixToPiCLE r n M₀))).comp M₀
      (hpi.comp M₀ (matrixToPiCLE r n).hasFDerivAt)
  refine ⟨D, hgram, fun dM ↦ ?_⟩
  ext i j
  have hD_ij : D dM i j = ∑ k : Fin n, (M₀ j k * dM i k + M₀ i k * dM j k) := by
    simp [D, Dpi, proj]
  rw [hD_ij]
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma hasFDerivAt_log_det_frob {A : Matrix (Fin r) (Fin r) ℝ} (hA : A.PosDef) :
    ∃ D : Matrix (Fin r) (Fin r) ℝ →L[ℝ] ℝ,
      HasFDerivAt (fun M : Matrix (Fin r) (Fin r) ℝ ↦ Real.log M.det) D A ∧
        ∀ dA, D dA = (A⁻¹ * dA).trace := by
  obtain ⟨Dpi, hpi, hDpi⟩ := hasFDerivAt_log_det_pi hA
  refine ⟨Dpi.comp (matrixToPiCLE r r).toContinuousLinearMap, ?_,
    fun dA ↦ hDpi (matrixToPiCLE r r dA)⟩
  have hpi' : HasFDerivAt (fun M : Fin r → Fin r → ℝ ↦ Real.log (Matrix.of M).det)
      Dpi (matrixToPiCLE r r A) := hpi
  exact hpi'.comp A (matrixToPiCLE r r).hasFDerivAt

private lemma hasGradientAt_half_norm_sq_sub_mul (X : Matrix (Fin m) (Fin n) ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ) :
    HasGradientAt (fun H' : Matrix (Fin r) (Fin n) ℝ ↦ (1 / 2 : ℝ) * ‖X - W * H'‖ ^ 2)
      (Wᵀ * (W * H - X)) H := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero]
  have hpow : (fun dH : Matrix (Fin r) (Fin n) ℝ ↦ ‖dH‖ ^ 2) =o[𝓝 0]
      (fun dH : Matrix (Fin r) (Fin n) ℝ ↦ ‖dH‖) :=
    (Asymptotics.isLittleO_pow_id (by norm_num : 1 < 2)).comp_tendsto tendsto_norm_zero
  have ho : (fun dH : Matrix (Fin r) (Fin n) ℝ ↦ ((1 / 2 : ℝ) * ‖W‖ ^ 2) * ‖dH‖ ^ 2) =o[𝓝 0]
      (fun dH : Matrix (Fin r) (Fin n) ℝ ↦ dH) :=
    (hpow.const_mul_left ((1 / 2 : ℝ) * ‖W‖ ^ 2)).trans_isBigO
      ((Asymptotics.isBigO_refl (fun dH : Matrix (Fin r) (Fin n) ℝ ↦ dH) (𝓝 0)).norm_left)
  refine (Asymptotics.IsBigO.of_bound 1
    (Filter.Eventually.of_forall fun dH ↦ ?_)).trans_isLittleO ho
  have hsub : X - W * (H + dH) = (X - W * H) - W * dH := by rw [Matrix.mul_add]; abel
  have hinner : ⟪X - W * H, W * dH⟫_ℝ = -⟪Wᵀ * (W * H - X), dH⟫_ℝ := by
    rw [frobenius_inner_eq_trace_transpose_mul, frobenius_inner_eq_trace_transpose_mul,
      ← Matrix.trace_neg]
    congr 1
    simp only [Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
    abel
  have hrem : (1 / 2 : ℝ) * ‖X - W * (H + dH)‖ ^ 2 - (1 / 2 : ℝ) * ‖X - W * H‖ ^ 2 -
      ⟪Wᵀ * (W * H - X), dH⟫_ℝ = (1 / 2 : ℝ) * ‖W * dH‖ ^ 2 := by
    rw [hsub, norm_sub_sq_real (X - W * H) (W * dH), hinner]
    ring
  simp_rw [Real.norm_eq_abs]
  rw [one_mul, hrem,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖W * dH‖ ^ 2),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * ‖W‖ ^ 2 * ‖dH‖ ^ 2)]
  have hmul : ‖W * dH‖ ^ 2 ≤ ‖W‖ ^ 2 * ‖dH‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (Matrix.frobenius_norm_mul W dH) 2
  nlinarith

private lemma hasGradientAt_sub_const_mul {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f f₁ f₂ : E → ℝ} {g g₁ g₂ x : E} (lam : ℝ)
    (hf : ∀ z, f z = f₁ z - lam * f₂ z)
    (hg : ∀ d, ⟪g, d⟫_ℝ = ⟪g₁, d⟫_ℝ - lam * ⟪g₂, d⟫_ℝ)
    (h₁ : HasGradientAt f₁ g₁ x) (h₂ : HasGradientAt f₂ g₂ x) :
    HasGradientAt f g x := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero] at h₁ h₂ ⊢
  refine (h₁.sub (h₂.const_mul_left lam)).congr_left fun d ↦ ?_
  rw [hf (x + d), hf x, hg d]
  ring

/-- Frobenius gradient of $H' \mapsto f(W, H')$ in Normalized MaxVol NMF at `H` whenever
`0 < delta` and every row of `H` is nonzero. -/
theorem hasGradientAt_normMaxVolObj_H (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (hdelta : 0 < delta) (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : ∀ k, rowNorm H k ≠ 0) :
    HasGradientAt (fun H' ↦ normMaxVolObj X lam delta W H')
      (normMaxVolGradH X lam delta W H) H := by
  set Htilde : Matrix (Fin r) (Fin n) ℝ := rowNormalize H
  set A : Matrix (Fin r) (Fin r) ℝ := Htilde * Htildeᵀ + delta • 1
  have hA_pd : A.PosDef := posDef_add_smul_one_of_posSemidef
    (rowNormalize_gram_posSemidef H) hdelta
  have hAinv_symm : A⁻¹.IsSymm := isSymm_of_isHermitian hA_pd.isHermitian.inv
  obtain ⟨Dnorm, hDnorm, hDnorm_apply⟩ := hasFDerivAt_rowNormalize_matrix hH
  obtain ⟨Dgram, hDgram, hDgram_apply⟩ := hasFDerivAt_gram_add_smul_one delta Htilde
  obtain ⟨Dlog, hDlog, hDlog_apply⟩ := hasFDerivAt_log_det_frob hA_pd
  have hgram_norm : HasFDerivAt
      (fun H' : Matrix (Fin r) (Fin n) ℝ ↦ rowNormalize H' * (rowNormalize H')ᵀ + delta • 1)
      (Dgram.comp Dnorm) H :=
    HasFDerivAt.comp H (g := fun M : Matrix (Fin r) (Fin n) ℝ ↦ M * Mᵀ + delta • 1)
      (f := rowNormalize) hDgram hDnorm
  have hcomp : HasFDerivAt
      (fun H' : Matrix (Fin r) (Fin n) ℝ ↦
        Real.log (rowNormalize H' * (rowNormalize H')ᵀ + delta • 1).det)
      (Dlog.comp (Dgram.comp Dnorm)) H :=
    HasFDerivAt.comp H (g := fun M : Matrix (Fin r) (Fin r) ℝ ↦ Real.log M.det)
      (f := fun H' : Matrix (Fin r) (Fin n) ℝ ↦
        rowNormalize H' * (rowNormalize H')ᵀ + delta • 1)
      hDlog hgram_norm
  set Glog : Matrix (Fin r) (Fin n) ℝ :=
    (2 : ℝ) • ((rowNormDiag H)⁻¹ * (A⁻¹ - tildeDDelta delta Htilde) * Htilde)
  have hD_eq : ∀ dH : Matrix (Fin r) (Fin n) ℝ,
      (Dlog.comp (Dgram.comp Dnorm)) dH = ⟪Glog, dH⟫_ℝ := by
    intro dH
    simp only [ContinuousLinearMap.comp_apply]
    rw [hDlog_apply, hDgram_apply]
    set dHtilde : Matrix (Fin r) (Fin n) ℝ := Dnorm dH
    have htr_symm : (A⁻¹ * (dHtilde * Htildeᵀ + Htilde * dHtildeᵀ)).trace =
        2 * ((A⁻¹ * Htilde)ᵀ * dHtilde).trace := by
      have h1 : (A⁻¹ * (dHtilde * Htildeᵀ)).trace = (A⁻¹ * (Htilde * dHtildeᵀ)).trace := by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, hAinv_symm.eq, Matrix.trace_mul_cycle, Matrix.mul_assoc]
      have h2 : (A⁻¹ * (Htilde * dHtildeᵀ)).trace = ((A⁻¹ * Htilde)ᵀ * dHtilde).trace := by
        rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle,
          ← Matrix.transpose_mul]
      rw [Matrix.mul_add, Matrix.trace_add, h1, h2, two_mul]
    have hinner_dHtilde : ((A⁻¹ * Htilde)ᵀ * dHtilde).trace =
        ⟪(rowNormDiag H)⁻¹ * (A⁻¹ - tildeDDelta delta Htilde) * Htilde, dH⟫_ℝ := by
      rw [frobenius_inner_eq_trace_transpose_mul]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hinv_diag : ∀ i : Fin r, (rowNormDiag H)⁻¹ k i =
          if k = i then (rowNorm H k)⁻¹ else 0 := fun i ↦ by
        have hinv_eq : (rowNormDiag H)⁻¹ = Matrix.diagonal (fun a ↦ (rowNorm H a)⁻¹) := by
          apply Matrix.inv_eq_right_inv
          rw [rowNormDiag, Matrix.diagonal_mul_diagonal]
          ext a b
          by_cases hab : a = b
          · subst hab; simp [mul_inv_cancel₀ (hH a)]
          · simp [hab]
        rw [hinv_eq]; exact Matrix.diagonal_apply _ k i
      have hrow_sum : ∀ j : Fin n,
          (∑ x : Fin r, (rowNormDiag H)⁻¹ k x *
            ((A⁻¹ - tildeDDelta delta Htilde) * Htilde) x j) =
          (rowNorm H k)⁻¹ * ((A⁻¹ * Htilde) k j -
            (A⁻¹ * (Htilde * Htildeᵀ)) k k * Htilde k j) := fun j ↦ by
        simp only [hinv_diag, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        congr 1
        simp only [Matrix.mul_apply, Matrix.sub_apply, tildeDDelta_apply, sub_mul, ite_mul,
          zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, A]
      have hdot_eq : (∑ x : Fin n, (A⁻¹ * Htilde) k x * Htilde k x) =
          (A⁻¹ * (Htilde * Htildeᵀ)) k k := by
        calc (∑ x : Fin n, (A⁻¹ * Htilde) k x * Htilde k x)
            = ∑ x : Fin n, ∑ l : Fin r, A⁻¹ k l * Htilde l x * Htilde k x := by
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [Matrix.mul_apply, Finset.sum_mul]
          _ = ∑ l : Fin r, ∑ x : Fin n, A⁻¹ k l * (Htilde l x * Htilde k x) := by
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun x _ ↦ by ring
          _ = (A⁻¹ * (Htilde * Htildeᵀ)) k k := by
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
      have h_lhs : (∑ j : Fin n, (A⁻¹ * Htilde) k j * dHtilde k j) =
          (∑ j : Fin n, (rowNorm H k)⁻¹ * (A⁻¹ * Htilde) k j * dH k j) -
          (∑ j : Fin n, (rowNorm H k)⁻¹ * (A⁻¹ * Htilde) k j *
            (∑ l : Fin n, Htilde k l * dH k l) * Htilde k j) := by
        simp_rw [dHtilde, hDnorm_apply]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (A⁻¹ * Htilde) k j * ((rowNorm H k)⁻¹ *
            (dH k j - (∑ l : Fin n, Htilde k l * dH k l) * Htilde k j)) =
          (rowNorm H k)⁻¹ * (A⁻¹ * Htilde) k j * dH k j -
          (rowNorm H k)⁻¹ * (A⁻¹ * Htilde) k j *
            (∑ l : Fin n, Htilde k l * dH k l) * Htilde k j
        ring
      have h_cross : (∑ j : Fin n, (rowNorm H k)⁻¹ * (A⁻¹ * Htilde) k j *
            (∑ l : Fin n, Htilde k l * dH k l) * Htilde k j) =
          ∑ j : Fin n, (rowNorm H k)⁻¹ * (A⁻¹ * (Htilde * Htildeᵀ)) k k * Htilde k j * dH k j := by
        calc (∑ j : Fin n, (rowNorm H k)⁻¹ * (A⁻¹ * Htilde) k j *
              (∑ l : Fin n, Htilde k l * dH k l) * Htilde k j)
            = ∑ j : Fin n, ∑ l : Fin n,
                (rowNorm H k)⁻¹ * ((A⁻¹ * Htilde) k j * Htilde k j) * Htilde k l * dH k l := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun l _ ↦ by ring
          _ = ∑ l : Fin n, ∑ j : Fin n,
                (rowNorm H k)⁻¹ * ((A⁻¹ * Htilde) k j * Htilde k j) * Htilde k l * dH k l :=
              Finset.sum_comm
          _ = ∑ l : Fin n, (rowNorm H k)⁻¹ * (A⁻¹ * (Htilde * Htildeᵀ)) k k *
                Htilde k l * dH k l := by
              refine Finset.sum_congr rfl fun l _ ↦ ?_
              rw [← hdot_eq, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
      have h_goal_lhs : (∑ x : Fin n, (∑ j : Fin r, A⁻¹ k j * Htilde j x) * dHtilde k x) =
          ∑ j : Fin n, (A⁻¹ * Htilde) k j * dHtilde k j := rfl
      rw [h_goal_lhs, h_lhs, h_cross, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have h_rhs_j :
          (∑ j_1 : Fin r, (∑ j_2 : Fin r,
            (rowNormDiag H)⁻¹ k j_2 * (A⁻¹ - tildeDDelta delta Htilde) j_2 j_1) * Htilde j_1 j) =
          ∑ x : Fin r, (rowNormDiag H)⁻¹ k x *
            ((A⁻¹ - tildeDDelta delta Htilde) * Htilde) x j := by
        simp only [← Matrix.mul_apply, Matrix.mul_assoc]
      rw [h_rhs_j, hrow_sum j]
      ring
    rw [htr_symm, hinner_dHtilde, Matrix.frobenius_real_inner_eq_sum_mul,
      Matrix.frobenius_real_inner_eq_sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Glog, Matrix.smul_apply, smul_eq_mul]
    ring
  have hlog_fderiv : HasFDerivAt
      (fun H' : Matrix (Fin r) (Fin n) ℝ ↦
        Real.log (rowNormalize H' * (rowNormalize H')ᵀ + delta • 1).det)
      (Matrix.frobeniusInnerCLM Glog) H := by
    refine hcomp.congr_fderiv ?_
    ext dH
    rw [Matrix.frobeniusInnerCLM_apply]
    exact hD_eq dH
  have hquad_grad := hasGradientAt_half_norm_sq_sub_mul X W H
  have hlog_grad : HasGradientAt
      (fun H' : Matrix (Fin r) (Fin n) ℝ ↦
        Real.log (rowNormalize H' * (rowNormalize H')ᵀ + delta • 1).det)
      Glog H :=
    Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM.mpr hlog_fderiv
  refine hasGradientAt_sub_const_mul lam (fun _ ↦ rfl) (fun dH ↦ ?_) hquad_grad hlog_grad
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Glog, normMaxVolGradH_def,
    Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Fréchet differentiability of $H' \mapsto f(W, H')$ in Normalized MaxVol NMF at `H` whenever
`0 < delta` and every row of `H` is nonzero. -/
theorem hasFDerivAt_normMaxVolObj_H (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (hdelta : 0 < delta) (W : Matrix (Fin m) (Fin r) ℝ) (H : Matrix (Fin r) (Fin n) ℝ)
    (hH : ∀ k, rowNorm H k ≠ 0) :
    HasFDerivAt (fun H' ↦ normMaxVolObj X lam delta W H')
      (Matrix.frobeniusInnerCLM (normMaxVolGradH X lam delta W H)) H :=
  Matrix.hasGradientAt_iff_hasFDerivAt_frobeniusInnerCLM.mp
    (hasGradientAt_normMaxVolObj_H X lam delta hdelta W H hH)

/-! ### Section 4.1 `Adgrad2` Specialization for N-MaxVol NMF -/

/-- Initialization of `Adgrad2` for Normalized MaxVol NMF (Section 4.1), projecting both `W` and
`H` onto entrywise nonnegative matrices via `nonnegProj` and guarding zero initial Lipschitz
estimates. -/
def nMaxVolAdgrad2Init (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (W0 : Matrix (Fin m) (Fin r) ℝ) (H0 : Matrix (Fin r) (Fin n) ℝ) :
    Adgrad2Iter m n r :=
  let lipW0 : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H0 * H0ᵀ)‖
  let gammaW0 : ℝ := if lipW0 = 0 then 1 else lipW0⁻¹
  let W1 : Matrix (Fin m) (Fin r) ℝ :=
    nonnegProj (W0 - (10 : ℝ) ^ (-6 : ℤ) • maxVolGradW X W0 H0)
  let lipH0 : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (W0ᵀ * W0)‖
  let gammaH0 : ℝ := if lipH0 = 0 then 1 else lipH0⁻¹
  let H1 : Matrix (Fin r) (Fin n) ℝ :=
    nonnegProj (H0 - (10 : ℝ) ^ (-6 : ℤ) • normMaxVolGradH X lam delta W0 H0)
  { W :=
      { curr := W1
        extraPrev := W0
        extra := W1
        stepPrev := gammaW0
        lipPrev := lipW0
        theta := 10 ^ 9
        bigTheta := 10 ^ 9 }
    H :=
      { curr := H1
        extraPrev := H0
        extra := H1
        stepPrev := gammaH0
        lipPrev := lipH0
        theta := 10 ^ 9
        bigTheta := 10 ^ 9 } }

/-- Definitional unfolding of `nMaxVolAdgrad2Init`. -/
theorem nMaxVolAdgrad2Init_def (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (W0 : Matrix (Fin m) (Fin r) ℝ) (H0 : Matrix (Fin r) (Fin n) ℝ) :
    nMaxVolAdgrad2Init X lam delta W0 H0 =
      let lipW0 : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (H0 * H0ᵀ)‖
      let gammaW0 : ℝ := if lipW0 = 0 then 1 else lipW0⁻¹
      let W1 : Matrix (Fin m) (Fin r) ℝ :=
        nonnegProj (W0 - (10 : ℝ) ^ (-6 : ℤ) • maxVolGradW X W0 H0)
      let lipH0 : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (W0ᵀ * W0)‖
      let gammaH0 : ℝ := if lipH0 = 0 then 1 else lipH0⁻¹
      let H1 : Matrix (Fin r) (Fin n) ℝ :=
        nonnegProj (H0 - (10 : ℝ) ^ (-6 : ℤ) • normMaxVolGradH X lam delta W0 H0)
      { W :=
          { curr := W1
            extraPrev := W0
            extra := W1
            stepPrev := gammaW0
            lipPrev := lipW0
            theta := 10 ^ 9
            bigTheta := 10 ^ 9 }
        H :=
          { curr := H1
            extraPrev := H0
            extra := H1
            stepPrev := gammaH0
            lipPrev := lipH0
            theta := 10 ^ 9
            bigTheta := 10 ^ 9 } } :=
  rfl

/-- Inner loop of `kH` adaptive gradient steps on `H` for Normalized MaxVol NMF (Section 4.1),
replacing `simplexMatProj` in Algorithm 1 with `nonnegProj` and `maxVolGradH` with
`normMaxVolGradH`. -/
def nMaxVolAdgrad2HLoop (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (kH : ℕ)
    (stH : Adgrad2BlockIter (Matrix (Fin r) (Fin n) ℝ)) :
    Adgrad2BlockIter (Matrix (Fin r) (Fin n) ℝ) :=
  (adgrad2InnerStep (fun H' ↦ normMaxVolGradH X lam delta W H') nonnegProj)^[kH] stH

/-- Definitional unfolding of `nMaxVolAdgrad2HLoop`. -/
theorem nMaxVolAdgrad2HLoop_def (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (kH : ℕ)
    (stH : Adgrad2BlockIter (Matrix (Fin r) (Fin n) ℝ)) :
    nMaxVolAdgrad2HLoop X lam delta W kH stH =
      (adgrad2InnerStep (fun H' ↦ normMaxVolGradH X lam delta W H') nonnegProj)^[kH] stH :=
  rfl

/-- One outer alternating iteration of `Adgrad2` for Normalized MaxVol NMF (Section 4.1):
`kW` inner updates on `W` via `adgrad2WLoop`, followed by `kH` inner updates on `H` via
`nMaxVolAdgrad2HLoop`. -/
def nMaxVolAdgrad2OuterStep (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (kW kH : ℕ) (st : Adgrad2Iter m n r) : Adgrad2Iter m n r :=
  let Wnext := adgrad2WLoop X st.H.curr kW st.W
  let Hnext := nMaxVolAdgrad2HLoop X lam delta Wnext.curr kH st.H
  { W := Wnext, H := Hnext }

/-- Definitional unfolding of `nMaxVolAdgrad2OuterStep`. -/
theorem nMaxVolAdgrad2OuterStep_def (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (kW kH : ℕ) (st : Adgrad2Iter m n r) :
    nMaxVolAdgrad2OuterStep X lam delta kW kH st =
      let Wnext := adgrad2WLoop X st.H.curr kW st.W
      let Hnext := nMaxVolAdgrad2HLoop X lam delta Wnext.curr kH st.H
      { W := Wnext, H := Hnext } :=
  rfl

/-- `nMaxVolAdgrad2Init` produces entrywise nonnegative iterates `W.IsEntrywiseNonneg` and
`H.IsEntrywiseNonneg`. -/
theorem nMaxVolAdgrad2Init_nonneg (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (W0 : Matrix (Fin m) (Fin r) ℝ) (H0 : Matrix (Fin r) (Fin n) ℝ) :
    (nMaxVolAdgrad2Init X lam delta W0 H0).W.curr.IsEntrywiseNonneg ∧
      (nMaxVolAdgrad2Init X lam delta W0 H0).H.curr.IsEntrywiseNonneg :=
  ⟨isEntrywiseNonneg_nonnegProj _, isEntrywiseNonneg_nonnegProj _⟩

private lemma nMaxVolAdgrad2WLoop_nonneg (X : Matrix (Fin m) (Fin n) ℝ)
    (H : Matrix (Fin r) (Fin n) ℝ) (kW : ℕ)
    (stW : Adgrad2BlockIter (Matrix (Fin m) (Fin r) ℝ))
    (hW : stW.curr.IsEntrywiseNonneg) :
    (adgrad2WLoop X H kW stW).curr.IsEntrywiseNonneg := by
  induction kW generalizing stW with
  | zero => rw [adgrad2WLoop_def]; exact hW
  | succ k ih =>
    rw [adgrad2WLoop_def, Function.iterate_succ_apply, ← adgrad2WLoop_def]
    exact ih _ (by rw [adgrad2InnerStep_def]; exact isEntrywiseNonneg_nonnegProj _)

private lemma nMaxVolAdgrad2HLoop_nonneg (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (W : Matrix (Fin m) (Fin r) ℝ) (kH : ℕ)
    (stH : Adgrad2BlockIter (Matrix (Fin r) (Fin n) ℝ))
    (hH : stH.curr.IsEntrywiseNonneg) :
    (nMaxVolAdgrad2HLoop X lam delta W kH stH).curr.IsEntrywiseNonneg := by
  induction kH generalizing stH with
  | zero => exact hH
  | succ k ih =>
    rw [nMaxVolAdgrad2HLoop_def, Function.iterate_succ_apply, ← nMaxVolAdgrad2HLoop_def]
    exact ih _ (by rw [adgrad2InnerStep_def]; exact isEntrywiseNonneg_nonnegProj _)

/-- Every outer iteration of N-MaxVol `Adgrad2` preserves entrywise nonnegativity of `W` and `H`. -/
theorem nMaxVolAdgrad2OuterStep_nonneg (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (kW kH : ℕ) (st : Adgrad2Iter m n r)
    (hW : st.W.curr.IsEntrywiseNonneg) (hH : st.H.curr.IsEntrywiseNonneg) :
    (nMaxVolAdgrad2OuterStep X lam delta kW kH st).W.curr.IsEntrywiseNonneg ∧
      (nMaxVolAdgrad2OuterStep X lam delta kW kH st).H.curr.IsEntrywiseNonneg :=
  ⟨nMaxVolAdgrad2WLoop_nonneg X st.H.curr kW st.W hW,
    nMaxVolAdgrad2HLoop_nonneg X lam delta (adgrad2WLoop X st.H.curr kW st.W).curr kH st.H hH⟩

/-- Every iterate of N-MaxVol `Adgrad2` starting from `nMaxVolAdgrad2Init` satisfies
`W.IsEntrywiseNonneg` and `H.IsEntrywiseNonneg`. -/
theorem nMaxVolAdgrad2_iterate_nonneg (X : Matrix (Fin m) (Fin n) ℝ) (lam delta : ℝ)
    (W0 : Matrix (Fin m) (Fin r) ℝ) (H0 : Matrix (Fin r) (Fin n) ℝ)
    (kW kH K : ℕ) :
    let stK := (nMaxVolAdgrad2OuterStep X lam delta kW kH)^[K]
      (nMaxVolAdgrad2Init X lam delta W0 H0)
    stK.W.curr.IsEntrywiseNonneg ∧ stK.H.curr.IsEntrywiseNonneg := by
  induction K with
  | zero => exact nMaxVolAdgrad2Init_nonneg X lam delta W0 H0
  | succ K ih =>
    rw [Function.iterate_succ_apply']
    exact nMaxVolAdgrad2OuterStep_nonneg X lam delta kW kH _ ih.1 ih.2

end NormalizedMaxVol

end

end Papers.arxiv_2602_04795
