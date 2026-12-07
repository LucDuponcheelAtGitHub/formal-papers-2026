module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keith Rush,
   "Global Convergence of Multiplicative Updates for the Matrix Mechanism:
   A Collaborative Proof with Gemini 3", arXiv:2603.19465 (v2),
   https://arxiv.org/abs/2603.19465. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.Matrix.OrthogonalProcrustes
public import PaperLib.Analysis.Matrix.MatrixSign.PolarFactor
public import PaperLib.Analysis.Matrix.UnitaryProcrustes.Basic
public import TauCeti.Analysis.Matrix.Polar

import PaperLib.Analysis.Matrix.NuclearNorm
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import PaperLib.InformationTheory.QuantumEntropy.Fidelity
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Matrix Mechanism Potential, Multiplicative Updates, Variational Nuclear Norm, and Invariance

Foundational definitions, polar-decomposition bridge, variational nuclear norm duality, and
positive-orthant invariance for the matrix mechanism fixed-point iteration from Sections 1 and 2.1
of Keith Rush, *"Global Convergence of Multiplicative Updates for the Matrix Mechanism: A
Collaborative Proof with Gemini 3"* (`arXiv:2603.19465v2`):

- **Objective & updates**: `Papers.arxiv_2603_19465.potentialJ`,
  `Papers.arxiv_2603_19465.phiMap`, `Papers.arxiv_2603_19465.phiIter`,
  `Papers.arxiv_2603_19465.psiMap`, `Papers.arxiv_2603_19465.psiIter`.
- **MM surrogate**: `Papers.arxiv_2603_19465.surrogateCoeff`,
  `Papers.arxiv_2603_19465.surrogateG` (via canonical `Matrix.polarFactor`).
- **Variational characterization of nuclear norm (Lemma 1)**:
  `Papers.arxiv_2603_19465.nuclearNorm_eq_trace_sqrt_transpose_mul_self`,
  `Papers.arxiv_2603_19465.potentialJ_eq_two_mul_nuclearNorm_sub_sum`,
  `Papers.arxiv_2603_19465.isGreatest_trace_orthogonal_nuclearNorm`,
  `Papers.arxiv_2603_19465.iSup_trace_orthogonal_eq_nuclearNorm`,
  `Papers.arxiv_2603_19465.isGreatest_re_trace_unitary_nuclearNorm`,
  `Papers.arxiv_2603_19465.iSup_re_trace_unitary_eq_nuclearNorm`.
- **Positive invariance**: `Papers.arxiv_2603_19465.phiMap_pos`,
  `Papers.arxiv_2603_19465.phiIter_pos`, `Papers.arxiv_2603_19465.psiMap_pos`,
  `Papers.arxiv_2603_19465.psiIter_pos`.

## Source correspondence

- `main.tex`:
  - Section 1, Eqs. (1)–(3):
    `potentialJ`, `phiMap`, `phiIter`.
  - Section 2.1, Definition 1 (`Matrix.nuclearNorm`) & Lemma 1 (Variational nuclear norm):
    `nuclearNorm_eq_trace_sqrt_transpose_mul_self`,
    `potentialJ_eq_two_mul_nuclearNorm_sub_sum`, `isGreatest_trace_orthogonal_nuclearNorm`,
    `iSup_trace_orthogonal_eq_nuclearNorm`, `isGreatest_re_trace_unitary_nuclearNorm`,
    `iSup_re_trace_unitary_eq_nuclearNorm`.
  - Section 2.1, Lemma 4 (Positive Invariance): `phiMap_pos`, `phiIter_pos`.
  - Sections 2.3–2.4: `surrogateCoeff`, `surrogateG`, `psiMap`, `psiIter`, `psiMap_pos`,
    `psiIter_pos`.

## Formalization notes

None.
-/

public section

noncomputable section

open Matrix
open scoped MatrixOrder ComplexOrder

namespace Matrix
export PaperLib.Matrix (polarFactor)
end Matrix

namespace Papers.arxiv_2603_19465

section Definitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Definition 1 (Nuclear norm)**: for any real matrix `A`, `‖A‖_* = Tr((Aᵀ * A)^{1/2})`. -/
theorem nuclearNorm_eq_trace_sqrt_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] (A : Matrix m n ℝ) :
    A.nuclearNorm = (CFC.sqrt (Aᵀ * A)).trace :=
  Matrix.nuclearNorm_eq_trace_sqrt_transpose_mul_self A

/-- The matrix mechanism potential function
`J(v) = 2 * Tr((D_v^{1/2} M D_v^{1/2})^{1/2}) - ∑ i, v i` on `ℝ^ι`. Intended domain:
`∀ i, 0 ≤ v i` (or `0 < v i`). -/
def potentialJ (M : Matrix ι ι ℝ) (v : ι → ℝ) : ℝ :=
  2 * (CFC.sqrt (Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * M *
    Matrix.diagonal (fun i ↦ Real.sqrt (v i)))).trace - ∑ i, v i

/-- Definitional expansion of `potentialJ`. -/
theorem potentialJ_def (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    potentialJ M v = 2 * (CFC.sqrt (Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * M *
      Matrix.diagonal (fun i ↦ Real.sqrt (v i)))).trace - ∑ i, v i := by rfl

/-- The multiplicative fixed-point map
`φ(v) = diag((D_v^{1/2} M D_v^{1/2})^{1/2})`. Intended domain: `∀ i, 0 ≤ v i`. -/
def phiMap (M : Matrix ι ι ℝ) (v : ι → ℝ) : ι → ℝ :=
  fun i ↦ (CFC.sqrt (Matrix.diagonal (fun j ↦ Real.sqrt (v j)) * M *
    Matrix.diagonal (fun j ↦ Real.sqrt (v j)))) i i

/-- Definitional expansion of `phiMap`. -/
theorem phiMap_def (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    phiMap M v = fun i ↦ (CFC.sqrt (Matrix.diagonal (fun j ↦ Real.sqrt (v j)) * M *
      Matrix.diagonal (fun j ↦ Real.sqrt (v j)))) i i := by rfl

@[simp, grind =]
theorem phiMap_apply (M : Matrix ι ι ℝ) (v : ι → ℝ) (i : ι) :
    phiMap M v i = (CFC.sqrt (Matrix.diagonal (fun j ↦ Real.sqrt (v j)) * M *
      Matrix.diagonal (fun j ↦ Real.sqrt (v j)))) i i := by rfl

/-- The `k`-th iterate of `phiMap M` initialized at `v₀`. -/
def phiIter (M : Matrix ι ι ℝ) (v₀ : ι → ℝ) (k : ℕ) : ι → ℝ :=
  (phiMap M)^[k] v₀

/-- Definitional expansion of `phiIter`. -/
theorem phiIter_def (M : Matrix ι ι ℝ) (v₀ : ι → ℝ) (k : ℕ) :
    phiIter M v₀ k = (phiMap M)^[k] v₀ := by rfl

@[simp, grind =]
theorem phiIter_zero (M : Matrix ι ι ℝ) (v₀ : ι → ℝ) :
    phiIter M v₀ 0 = v₀ := by rfl

@[simp, grind =]
theorem phiIter_succ (M : Matrix ι ι ℝ) (v₀ : ι → ℝ) (k : ℕ) :
    phiIter M v₀ (k + 1) = phiMap M (phiIter M v₀ k) :=
  Function.iterate_succ_apply' (phiMap M) k v₀

/-- Additivity of iteration count for `phiIter`. -/
theorem phiIter_add (M : Matrix ι ι ℝ) (v₀ : ι → ℝ) (m n : ℕ) :
    phiIter M v₀ (m + n) = phiIter M (phiIter M v₀ n) m :=
  Function.iterate_add_apply (phiMap M) m n v₀

/-- The Bures–Wasserstein surrogate-maximizing jump map
`ψ(v)_i = φ(v)_i ^ 2 / v_i`. Intended domain: `∀ i, 0 < v i`. -/
def psiMap (M : Matrix ι ι ℝ) (v : ι → ℝ) : ι → ℝ :=
  fun i ↦ (phiMap M v i) ^ 2 / v i

/-- Definitional expansion of `psiMap`. -/
theorem psiMap_def (M : Matrix ι ι ℝ) (v : ι → ℝ) :
    psiMap M v = fun i ↦ (phiMap M v i) ^ 2 / v i := by rfl

@[simp, grind =]
theorem psiMap_apply (M : Matrix ι ι ℝ) (v : ι → ℝ) (i : ι) :
    psiMap M v i = (phiMap M v i) ^ 2 / v i := by rfl

/-- The `k`-th iterate of `psiMap M` initialized at `v₀`. -/
def psiIter (M : Matrix ι ι ℝ) (v₀ : ι → ℝ) (k : ℕ) : ι → ℝ :=
  (psiMap M)^[k] v₀

/-- Definitional expansion of `psiIter`. -/
theorem psiIter_def (M : Matrix ι ι ℝ) (v₀ : ι → ℝ) (k : ℕ) :
    psiIter M v₀ k = (psiMap M)^[k] v₀ := by rfl

@[simp, grind =]
theorem psiIter_zero (M : Matrix ι ι ℝ) (v₀ : ι → ℝ) :
    psiIter M v₀ 0 = v₀ := by rfl

@[simp, grind =]
theorem psiIter_succ (M : Matrix ι ι ℝ) (v₀ : ι → ℝ) (k : ℕ) :
    psiIter M v₀ (k + 1) = psiMap M (psiIter M v₀ k) :=
  Function.iterate_succ_apply' (psiMap M) k v₀

/-- Additivity of iteration count for `psiIter`. -/
theorem psiIter_add (M : Matrix ι ι ℝ) (v₀ : ι → ℝ) (m n : ℕ) :
    psiIter M v₀ (m + n) = psiIter M (psiIter M v₀ n) m :=
  Function.iterate_add_apply (psiMap M) m n v₀

end Definitions

section PolarDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma mem_unitaryGroup_real_iff (U : Matrix ι ι ℝ) :
    U ∈ Matrix.unitaryGroup ι ℝ ↔ Uᵀ * U = 1 := by
  rw [Matrix.mem_unitaryGroup_iff']
  simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

/-- Orthogonal matrices in `Matrix.orthogonalGroup ι ℝ` satisfy `Uᵀ * U = 1`. -/
theorem orthogonalGroup_transpose_mul_self (U : Matrix.orthogonalGroup ι ℝ) :
    (U : Matrix ι ι ℝ)ᵀ * (U : Matrix ι ι ℝ) = 1 :=
  (mem_unitaryGroup_real_iff (U : Matrix ι ι ℝ)).mp U.2

/-- Orthogonal matrices in `Matrix.orthogonalGroup ι ℝ` satisfy `U * Uᵀ = 1`. -/
theorem orthogonalGroup_mul_transpose_self (U : Matrix.orthogonalGroup ι ℝ) :
    (U : Matrix ι ι ℝ) * (U : Matrix ι ι ℝ)ᵀ = 1 :=
  mul_eq_one_comm.mp (orthogonalGroup_transpose_mul_self U)

/-- Every real square matrix admits a left orthogonal polar decomposition
`A = U * CFC.sqrt (Aᵀ * A)` with `U ∈ Matrix.orthogonalGroup ι ℝ`. -/
theorem exists_left_polar_decomposition (A : Matrix ι ι ℝ) :
    ∃ U : Matrix.orthogonalGroup ι ℝ, A = (U : Matrix ι ι ℝ) * CFC.sqrt (Aᵀ * A) := by
  obtain ⟨U₀, V₀, σ, hU₀, hV₀, hσ, hA⟩ := Matrix.exists_real_svd A
  have hV₀' : V₀ * V₀ᵀ = 1 := mul_eq_one_comm.mp hV₀
  let U : Matrix ι ι ℝ := U₀ * V₀ᵀ
  have hU_orth : Uᵀ * U = 1 := by
    calc Uᵀ * U = V₀ * (U₀ᵀ * U₀) * V₀ᵀ := by
          simp only [U, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [hU₀, Matrix.mul_one, hV₀']
  let P : Matrix ι ι ℝ := V₀ * Matrix.diagonal σ * V₀ᵀ
  have hP_nonneg : 0 ≤ P := by
    rw [Matrix.nonneg_iff_posSemidef]
    have hdiag : (Matrix.diagonal σ).PosSemidef := Matrix.posSemidef_diagonal_iff.mpr hσ
    simpa [P, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hdiag.mul_mul_conjTranspose_same V₀
  have hPP : P * P = Aᵀ * A := by
    calc P * P = V₀ * Matrix.diagonal σ * (V₀ᵀ * V₀) * Matrix.diagonal σ * V₀ᵀ := by
          simp only [P, Matrix.mul_assoc]
      _ = V₀ * (Matrix.diagonal σ * 1 * Matrix.diagonal σ) * V₀ᵀ := by
          rw [hV₀, Matrix.mul_one, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = (V₀ * Matrix.diagonal σ * U₀ᵀ) * (U₀ * Matrix.diagonal σ * V₀ᵀ) := by
          rw [← hU₀]; simp only [Matrix.mul_assoc]
      _ = Aᵀ * A := by
          rw [hA, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
            Matrix.diagonal_transpose]
          simp only [Matrix.mul_assoc]
  have hsqrt : CFC.sqrt (Aᵀ * A) = P := CFC.sqrt_unique hPP hP_nonneg
  refine ⟨⟨U, (mem_unitaryGroup_real_iff U).mpr hU_orth⟩, ?_⟩
  rw [hsqrt]
  calc A = U₀ * Matrix.diagonal σ * V₀ᵀ := hA
    _ = U₀ * (V₀ᵀ * V₀) * Matrix.diagonal σ * V₀ᵀ := by rw [hV₀, Matrix.mul_one]
    _ = U * P := by simp only [U, P, Matrix.mul_assoc]

/-- When `A` is invertible (`IsUnit A`), canonical `A.polarFactor` belongs to
`Matrix.orthogonalGroup ι ℝ` and coincides with `Units.polarUnitary hA.unit`. -/
theorem polarFactor_mem_orthogonalGroup_of_isUnit {A : Matrix ι ι ℝ} (hA : IsUnit A) :
    A.polarFactor ∈ Matrix.orthogonalGroup ι ℝ :=
  PaperLib.Matrix.polarFactor_mem_unitaryGroup_of_isUnit hA

/-- When `A` is invertible (`IsUnit A`), `A.polarFactor` equals `Units.polarUnitary hA.unit`. -/
theorem polarFactor_eq_polarUnitary_of_isUnit {A : Matrix ι ι ℝ} (hA : IsUnit A) :
    A.polarFactor = ((Units.polarUnitary hA.unit : Matrix.unitaryGroup ι ℝ) : Matrix ι ι ℝ) := by
  simpa using PaperLib.Matrix.polarFactor_coe_generalLinearGroup hA.unit

/-- Surrogate coefficients `c_i = [U_0ᵀ * M^{1/2}]_{ii}` where
`U_0 = (M^{1/2} D_{v₀}^{1/2}).polarFactor`. -/
def surrogateCoeff (M : Matrix ι ι ℝ) (v₀ : ι → ℝ) : ι → ℝ :=
  fun i ↦ ((CFC.sqrt M *
    Matrix.diagonal (fun j ↦ Real.sqrt (v₀ j))).polarFactorᵀ * CFC.sqrt M) i i

/-- Definitional expansion of `surrogateCoeff`. -/
theorem surrogateCoeff_def (M : Matrix ι ι ℝ) (v₀ : ι → ℝ) :
    surrogateCoeff M v₀ = fun i ↦ ((CFC.sqrt M *
      Matrix.diagonal (fun j ↦ Real.sqrt (v₀ j))).polarFactorᵀ * CFC.sqrt M) i i := by rfl

@[simp, grind =]
theorem surrogateCoeff_apply (M : Matrix ι ι ℝ) (v₀ : ι → ℝ) (i : ι) :
    surrogateCoeff M v₀ i = ((CFC.sqrt M *
      Matrix.diagonal (fun j ↦ Real.sqrt (v₀ j))).polarFactorᵀ * CFC.sqrt M) i i := by rfl

/-- The Majorization-Minimization surrogate function
`G(v; v₀) = 2 * Tr(U₀ᵀ M^{1/2} D_v^{1/2}) - ∑ i, v_i` with frozen polar factor
`U₀ = (M^{1/2} D_{v₀}^{1/2}).polarFactor`. -/
def surrogateG (M : Matrix ι ι ℝ) (v₀ v : ι → ℝ) : ℝ :=
  2 * ((CFC.sqrt M *
    Matrix.diagonal (fun j ↦ Real.sqrt (v₀ j))).polarFactorᵀ * CFC.sqrt M *
    Matrix.diagonal (fun j ↦ Real.sqrt (v j))).trace - ∑ i, v i

/-- Definitional expansion of `surrogateG`. -/
theorem surrogateG_def (M : Matrix ι ι ℝ) (v₀ v : ι → ℝ) :
    surrogateG M v₀ v = 2 * ((CFC.sqrt M *
      Matrix.diagonal (fun j ↦ Real.sqrt (v₀ j))).polarFactorᵀ * CFC.sqrt M *
      Matrix.diagonal (fun j ↦ Real.sqrt (v j))).trace - ∑ i, v i := by rfl

/-- Separable coordinate expansion `G(v; v₀) = ∑ i, (2 * c_i * √(v_i) - v_i)` (Eq. (14)).
-/
theorem surrogateG_eq_sum (M : Matrix ι ι ℝ) (v₀ v : ι → ℝ) :
    surrogateG M v₀ v = ∑ i, (2 * surrogateCoeff M v₀ i * Real.sqrt (v i) - v i) := by
  rw [surrogateG_def]
  set B := (CFC.sqrt M *
    Matrix.diagonal (fun j ↦ Real.sqrt (v₀ j))).polarFactorᵀ * CFC.sqrt M
  have htr : (B * Matrix.diagonal (fun j ↦ Real.sqrt (v j))).trace =
      ∑ i, surrogateCoeff M v₀ i * Real.sqrt (v i) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal, surrogateCoeff_apply, B]
  rw [htr, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

end PolarDecomposition

section MatrixSqrtIdentities

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- On nonnegative diagonal matrices, `CFC.sqrt` acts entrywise by `Real.sqrt`. -/
theorem cfc_sqrt_diagonal {d : ι → ℝ} (hd : ∀ i, 0 ≤ d i) :
    CFC.sqrt (Matrix.diagonal d) = Matrix.diagonal (fun i ↦ Real.sqrt (d i)) := by
  rw [CFC.sqrt_eq_rpow]
  simpa only [RCLike.ofReal_real_eq_id, id_eq, Real.sqrt_eq_rpow] using
    Matrix.rpow_diagonal_ofReal (𝕜 := ℝ) hd (1 / 2 : ℝ)

/-- Multiplying `diagonal (Real.sqrt ∘ v)` by itself recovers `diagonal v` for `v ≥ 0`. -/
theorem diagonal_sqrt_mul_diagonal_sqrt {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * Matrix.diagonal (fun i ↦ Real.sqrt (v i)) =
      Matrix.diagonal v := by
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  exact Real.mul_self_sqrt (hv i)

/-- Trace–nuclear-norm bridge:
`Tr((D_v^{1/2} M D_v^{1/2})^{1/2}) = ‖M^{1/2} D_v^{1/2}‖_*` for `M ≽ 0`. -/
theorem trace_sqrt_diag_mul_diag_eq_nuclearNorm {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (v : ι → ℝ) :
    (CFC.sqrt (Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * M *
      Matrix.diagonal (fun i ↦ Real.sqrt (v i)))).trace =
      (CFC.sqrt M * Matrix.diagonal (fun i ↦ Real.sqrt (v i))).nuclearNorm := by
  set D := Matrix.diagonal (fun i ↦ Real.sqrt (v i))
  set S := CFC.sqrt M
  have hSt : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  have hEq : (S * D)ᵀ * (S * D) = D * M * D := by
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, hSt, Matrix.mul_assoc,
      ← Matrix.mul_assoc S S D, CFC.sqrt_mul_sqrt_self M hM.nonneg, ← Matrix.mul_assoc]
  rw [Matrix.nuclearNorm_eq_trace_sqrt_transpose_mul_self (S * D), hEq]

/-- Similarity identity (via nuclear-norm transpose invariance):
`Tr((D_v^{1/2} M D_v^{1/2})^{1/2}) = Tr((M^{1/2} D_v M^{1/2})^{1/2})` for `M ≽ 0`, `v ≥ 0`. -/
theorem trace_sqrt_diag_mul_diag_eq_trace_sqrt_mul_diag_mul {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    {v : ι → ℝ} (hv : ∀ i, 0 ≤ v i) :
    (CFC.sqrt (Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * M *
      Matrix.diagonal (fun i ↦ Real.sqrt (v i)))).trace =
      (CFC.sqrt (CFC.sqrt M * Matrix.diagonal v * CFC.sqrt M)).trace := by
  set D := Matrix.diagonal (fun i ↦ Real.sqrt (v i))
  set S := CFC.sqrt M
  have hSt : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian.eq
  have hEq : (D * S)ᵀ * (D * S) = S * Matrix.diagonal v * S := by
    rw [Matrix.transpose_mul, Matrix.diagonal_transpose, hSt, Matrix.mul_assoc,
      ← Matrix.mul_assoc D D S, diagonal_sqrt_mul_diagonal_sqrt hv, ← Matrix.mul_assoc]
  rw [trace_sqrt_diag_mul_diag_eq_nuclearNorm hM v, ← Matrix.nuclearNorm_transpose (S * D),
    Matrix.transpose_mul, Matrix.diagonal_transpose, hSt,
    Matrix.nuclearNorm_eq_trace_sqrt_transpose_mul_self (D * S), hEq]

/-- Definition 1 representation of the potential function via `Matrix.nuclearNorm`:
`J(v) = 2 * ‖M^{1/2} D_v^{1/2}‖_* - ∑ i, v_i` for `M ≽ 0`. -/
theorem potentialJ_eq_two_mul_nuclearNorm_sub_sum {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (v : ι → ℝ) :
    potentialJ M v =
      2 * (CFC.sqrt M * Matrix.diagonal (fun i ↦ Real.sqrt (v i))).nuclearNorm - ∑ i, v i := by
  rw [potentialJ_def, trace_sqrt_diag_mul_diag_eq_nuclearNorm hM v]

end MatrixSqrtIdentities

section VariationalNuclearNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.L2Operator in
private lemma l2_opNorm_le_one_of_mem_orthogonalGroup {U : Matrix.orthogonalGroup ι ℝ} :
    ‖(U : Matrix ι ι ℝ)‖ ≤ 1 := by
  rw [← Matrix.posSemidef_one_sub_conjTranspose_mul_self_iff_l2_opNorm_le_one,
    Matrix.conjTranspose_eq_transpose_of_trivial, orthogonalGroup_transpose_mul_self, sub_self]
  exact Matrix.PosSemidef.zero

/-- **Real orthogonal trace bound (Lemma 1)**: for every orthogonal `U ∈ orthogonalGroup ι ℝ`,
`Tr(Uᵀ * A) ≤ ‖A‖_*`. -/
theorem trace_orthogonal_transpose_mul_le_nuclearNorm (A : Matrix ι ι ℝ)
    (U : Matrix.orthogonalGroup ι ℝ) :
    ((U : Matrix ι ι ℝ)ᵀ * A).trace ≤ A.nuclearNorm := by
  rw [Matrix.trace_mul_comm]
  refine (Matrix.isGreatest_trace_mul_contractions A).2 ⟨(U : Matrix ι ι ℝ)ᵀ, ?_, rfl⟩
  open scoped Matrix.Norms.L2Operator in
  change ‖(U : Matrix ι ι ℝ)ᵀ‖ ≤ 1
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]
  exact l2_opNorm_le_one_of_mem_orthogonalGroup (U := U)

/-- **Polar attainment (Lemma 1)**: `A.polarFactor` attains `Tr(Pᵀ * A) = ‖A‖_*`. -/
theorem trace_polarFactor_transpose_mul (A : Matrix ι ι ℝ) :
    (A.polarFactorᵀ * A).trace = A.nuclearNorm := by
  rw [PaperLib.Matrix.transpose_polarFactor_mul_self_eq_sqrt,
    Matrix.nuclearNorm_eq_trace_sqrt_transpose_mul_self]

/-- **Orthogonal attainment (Lemma 1)**: there exists `U ∈ orthogonalGroup ι ℝ` (from the polar
decomposition of `A`) attaining `Tr(Uᵀ * A) = ‖A‖_*`. -/
theorem exists_orthogonal_trace_transpose_mul_eq_nuclearNorm (A : Matrix ι ι ℝ) :
    ∃ U : Matrix.orthogonalGroup ι ℝ, ((U : Matrix ι ι ℝ)ᵀ * A).trace = A.nuclearNorm := by
  obtain ⟨U, hU⟩ := exists_left_polar_decomposition A
  refine ⟨U, ?_⟩
  have hmul : (U : Matrix ι ι ℝ)ᵀ * A = CFC.sqrt (Aᵀ * A) := by
    conv_lhs => rw [hU]
    rw [← Matrix.mul_assoc, orthogonalGroup_transpose_mul_self, Matrix.one_mul]
  rw [hmul, Matrix.nuclearNorm_eq_trace_sqrt_transpose_mul_self]

/-- **Variational characterization of the nuclear norm over `O(ι)` (Lemma 1)**:
the maximum of `Tr(Uᵀ * A)` over real orthogonal matrices is `‖A‖_*`. -/
theorem isGreatest_trace_orthogonal_nuclearNorm (A : Matrix ι ι ℝ) :
    IsGreatest ((fun U : Matrix.orthogonalGroup ι ℝ ↦ ((U : Matrix ι ι ℝ)ᵀ * A).trace) ''
      Set.univ) A.nuclearNorm := by
  obtain ⟨U₀, hU₀⟩ := exists_orthogonal_trace_transpose_mul_eq_nuclearNorm A
  refine ⟨⟨U₀, Set.mem_univ _, hU₀⟩, ?_⟩
  rintro _ ⟨U, -, rfl⟩
  exact trace_orthogonal_transpose_mul_le_nuclearNorm A U

/-- **Supremum characterization of the nuclear norm over `O(ι)` (Lemma 1)**:
`⨆ U : orthogonalGroup ι ℝ, Tr(Uᵀ * A) = ‖A‖_*`. -/
theorem iSup_trace_orthogonal_eq_nuclearNorm (A : Matrix ι ι ℝ) :
    (⨆ U : Matrix.orthogonalGroup ι ℝ, ((U : Matrix ι ι ℝ)ᵀ * A).trace) = A.nuclearNorm := by
  simpa only [Set.image_univ, sSup_range] using
    (isGreatest_trace_orthogonal_nuclearNorm A).csSup_eq

private lemma transpose_mem_unitaryGroup_complex {U : Matrix ι ι ℂ}
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) : Uᵀ ∈ Matrix.unitaryGroup ι ℂ := by
  have hU' : (star U) * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.mem_unitaryGroup_iff]
  calc Uᵀ * star Uᵀ = (star U * U)ᵀ := by
        ext i j
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.star_eq_conjTranspose,
          Matrix.conjTranspose_apply, mul_comm]
    _ = 1 := by rw [hU', Matrix.transpose_one]

private lemma map_ofReal_mem_unitaryGroup {W : Matrix ι ι ℝ} (hW : Wᵀ * W = 1) :
    W.map Complex.ofReal ∈ Matrix.unitaryGroup ι ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  ext i j
  have hij := congrFun (congrFun hW i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply] at hij
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.map_apply, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← Complex.ofReal_sum]
  rw [hij, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

private lemma schattenNorm_one_map_ofReal (A : Matrix ι ι ℝ) :
    Matrix.schattenNorm 1 (A.map Complex.ofReal) = A.nuclearNorm := by
  obtain ⟨U₀, V₀, σ, hU₀, hV₀, hσ, hA⟩ := Matrix.exists_real_svd A
  let Uc : Matrix.unitaryGroup ι ℂ := ⟨U₀.map Complex.ofReal, map_ofReal_mem_unitaryGroup hU₀⟩
  let Vc : Matrix.unitaryGroup ι ℂ := ⟨V₀.map Complex.ofReal, map_ofReal_mem_unitaryGroup hV₀⟩
  have hAc : A.map Complex.ofReal =
      (Uc : Matrix ι ι ℂ) * Matrix.diagonal (fun i ↦ (σ i : ℂ)) * (Vc : Matrix ι ι ℂ)ᴴ := by
    ext i j
    have hij := congrFun (congrFun hA i) j
    simp only [Matrix.map_apply, Matrix.mul_apply, Matrix.diagonal_apply, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.conjTranspose_apply,
      Uc, Vc, Complex.star_def, Complex.conj_ofReal] at hij ⊢
    exact_mod_cast hij
  rw [PaperLib.Matrix.schattenNorm_one_of_unitary_svd hAc hσ, hA,
    Matrix.nuclearNorm_of_svd hU₀ hV₀ hσ]

/-- **Complex unitary trace bound (Lemma 1, norm form)**: for every complex unitary matrix
`U ∈ unitaryGroup ι ℂ`, `‖Tr(Uᵀ * A)‖ ≤ ‖A‖_*`. -/
theorem norm_trace_unitary_transpose_mul_le_nuclearNorm (A : Matrix ι ι ℝ)
    (U : Matrix.unitaryGroup ι ℂ) :
    ‖((U : Matrix ι ι ℂ)ᵀ * A.map Complex.ofReal).trace‖ ≤ A.nuclearNorm := by
  let V : Matrix.unitaryGroup ι ℂ := star ⟨(U : Matrix ι ι ℂ)ᵀ,
    transpose_mem_unitaryGroup_complex U.2⟩
  have hV : (V : Matrix ι ι ℂ) = ((U : Matrix ι ι ℂ)ᵀ)ᴴ := rfl
  have hconj : ((A.map Complex.ofReal)ᴴ * (V : Matrix ι ι ℂ)).trace =
      star ((U : Matrix ι ι ℂ)ᵀ * A.map Complex.ofReal).trace := by
    rw [hV, ← Matrix.conjTranspose_mul, Matrix.trace_conjTranspose, RCLike.star_def]
  have hbound := PaperLib.Matrix.norm_trace_conjTranspose_mul_le_schattenNorm_one_of_mem_unitary
    (A.map Complex.ofReal) V
  rw [hconj, norm_star, schattenNorm_one_map_ofReal] at hbound
  exact hbound

/-- **Complex unitary trace bound (Lemma 1, real part form)**: for every complex unitary matrix
`U ∈ unitaryGroup ι ℂ`, `Re Tr(Uᵀ * A) ≤ ‖A‖_*`. -/
theorem re_trace_unitary_transpose_mul_le_nuclearNorm (A : Matrix ι ι ℝ)
    (U : Matrix.unitaryGroup ι ℂ) :
    (((U : Matrix ι ι ℂ)ᵀ * A.map Complex.ofReal).trace).re ≤ A.nuclearNorm :=
  (Complex.re_le_norm _).trans (norm_trace_unitary_transpose_mul_le_nuclearNorm A U)

/-- **Variational characterization of the nuclear norm over `U(ι)` (Lemma 1)**:
the maximum of `Re Tr(Uᵀ * A)` over complex unitary matrices is `‖A‖_*`, attained by the real
orthogonal polar factor embedded in `unitaryGroup ι ℂ`. -/
theorem isGreatest_re_trace_unitary_nuclearNorm (A : Matrix ι ι ℝ) :
    IsGreatest ((fun U : Matrix.unitaryGroup ι ℂ ↦
      (((U : Matrix ι ι ℂ)ᵀ * A.map Complex.ofReal).trace).re) '' Set.univ) A.nuclearNorm := by
  obtain ⟨U₀, hU₀⟩ := exists_orthogonal_trace_transpose_mul_eq_nuclearNorm A
  let Uc : Matrix.unitaryGroup ι ℂ :=
    ⟨(U₀ : Matrix ι ι ℝ).map Complex.ofReal,
      map_ofReal_mem_unitaryGroup (orthogonalGroup_transpose_mul_self U₀)⟩
  refine ⟨⟨Uc, Set.mem_univ _, ?_⟩, ?_⟩
  · have htr : (((Uc : Matrix ι ι ℂ)ᵀ * A.map Complex.ofReal).trace).re =
        ((U₀ : Matrix ι ι ℝ)ᵀ * A).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
        Matrix.map_apply, Uc, ← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re]
    change (((Uc : Matrix ι ι ℂ)ᵀ * A.map Complex.ofReal).trace).re = A.nuclearNorm
    rw [htr, hU₀]
  · rintro _ ⟨U, -, rfl⟩
    exact re_trace_unitary_transpose_mul_le_nuclearNorm A U

/-- **Supremum characterization of the nuclear norm over `U(ι)` (Lemma 1)**:
`⨆ U : unitaryGroup ι ℂ, Re Tr(Uᵀ * A) = ‖A‖_*`. -/
theorem iSup_re_trace_unitary_eq_nuclearNorm (A : Matrix ι ι ℝ) :
    (⨆ U : Matrix.unitaryGroup ι ℂ,
      (((U : Matrix ι ι ℂ)ᵀ * A.map Complex.ofReal).trace).re) = A.nuclearNorm := by
  simpa only [Set.image_univ, sSup_range] using
    (isGreatest_re_trace_unitary_nuclearNorm A).csSup_eq

end VariationalNuclearNorm

section PositiveInvariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma isUnit_diagonal_sqrt_of_pos {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    IsUnit (Matrix.diagonal (fun i ↦ Real.sqrt (v i))) := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (Real.sqrt_pos.mpr (hv i)).ne'

/-- If `M ≻ 0` and `v > 0` elementwise, then `D_v^{1/2} M D_v^{1/2} ≻ 0`. -/
theorem posDef_diagSqrt_mul_mul_diagSqrt {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    (Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * M *
      Matrix.diagonal (fun i ↦ Real.sqrt (v i))).PosDef := by
  have hD := isUnit_diagonal_sqrt_of_pos hv
  have hDt : (Matrix.diagonal (fun i ↦ Real.sqrt (v i)))ᴴ =
      Matrix.diagonal (fun i ↦ Real.sqrt (v i)) := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  simpa only [hDt] using hM.conjTranspose_mul_mul_same (Matrix.mulVec_injective_of_isUnit hD)

/-- For `M ≻ 0` and `v₀ ∈ ℝ_{++}^ι`, `(M^{1/2} D_{v₀}^{1/2}).polarFactor` is an orthogonal
matrix in `Matrix.orthogonalGroup ι ℝ`. -/
theorem polarFactor_sqrt_mul_diag_mem_orthogonalGroup {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {v₀ : ι → ℝ} (hv₀ : ∀ i, 0 < v₀ i) :
    (CFC.sqrt M * Matrix.diagonal (fun j ↦ Real.sqrt (v₀ j))).polarFactor ∈
      Matrix.orthogonalGroup ι ℝ := by
  have hS : (CFC.sqrt M).PosDef := by
    simpa only [CFC.sqrt_eq_rpow] using hM.rpow_posDef (1 / 2 : ℝ)
  exact polarFactor_mem_orthogonalGroup_of_isUnit
    (hS.isUnit.mul (isUnit_diagonal_sqrt_of_pos hv₀))

/-- If `M ≻ 0` and `v > 0` elementwise, then `(D_v^{1/2} M D_v^{1/2})^{1/2} ≻ 0`. -/
theorem posDef_sqrt_diag_mul_mul_diag {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) :
    (CFC.sqrt (Matrix.diagonal (fun i ↦ Real.sqrt (v i)) * M *
      Matrix.diagonal (fun i ↦ Real.sqrt (v i)))).PosDef := by
  rw [CFC.sqrt_eq_rpow]
  exact (posDef_diagSqrt_mul_mul_diagSqrt hM hv).rpow_posDef (1 / 2 : ℝ)

/-- **Lemma 4 (Positive invariance of `φ`)**: if `M ≻ 0` and `v ∈ ℝ_{++}^ι`, then
`φ(v) ∈ ℝ_{++}^ι`. -/
theorem phiMap_pos {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (i : ι) : 0 < phiMap M v i := by
  rw [phiMap_apply]
  exact (posDef_sqrt_diag_mul_mul_diag hM hv).diag_pos

/-- Positive invariance along all iterates of `phiIter`: if `M ≻ 0` and `v₀ ∈ ℝ_{++}^ι`,
then `phiIter M v₀ k ∈ ℝ_{++}^ι` for every `k : ℕ`. -/
theorem phiIter_pos {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {v₀ : ι → ℝ} (hv₀ : ∀ i, 0 < v₀ i) (k : ℕ) (i : ι) : 0 < phiIter M v₀ k i := by
  induction k generalizing i with
  | zero => exact hv₀ i
  | succ k ih => rw [phiIter_succ]; exact phiMap_pos hM ih i

/-- Positive invariance of `ψ`: if `M ≻ 0` and `v ∈ ℝ_{++}^ι`, then `ψ(v) ∈ ℝ_{++}^ι`. -/
theorem psiMap_pos {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {v : ι → ℝ} (hv : ∀ i, 0 < v i) (i : ι) : 0 < psiMap M v i := by
  rw [psiMap_apply]
  exact div_pos (sq_pos_of_pos (phiMap_pos hM hv i)) (hv i)

/-- Positive invariance along all iterates of `psiIter`: if `M ≻ 0` and `v₀ ∈ ℝ_{++}^ι`,
then `psiIter M v₀ k ∈ ℝ_{++}^ι` for every `k : ℕ`. -/
theorem psiIter_pos {M : Matrix ι ι ℝ} (hM : M.PosDef)
    {v₀ : ι → ℝ} (hv₀ : ∀ i, 0 < v₀ i) (k : ℕ) (i : ι) : 0 < psiIter M v₀ k i := by
  induction k generalizing i with
  | zero => exact hv₀ i
  | succ k ih => rw [psiIter_succ]; exact psiMap_pos hM ih i

end PositiveInvariance

end Papers.arxiv_2603_19465

end
