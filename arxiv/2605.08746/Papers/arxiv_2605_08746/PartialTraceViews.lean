module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: James Hazelden, Laura Driscoll, Eli
   Shlizerman, Eric Shea-Brown, "The Global Empirical NTK: Self-Referential Bias and
   Dimensionality of Gradient Descent Learning", arXiv:2605.08746 (v2),
   https://arxiv.org/abs/2605.08746. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2605_08746.Defs
public import TauCeti.LinearAlgebra.Matrix.Trace.Partial

/-!
# Space-Time Partial-Trace Views and Matrix-Free Probing

This module formalizes the space-time partial-trace reductions, matrix-free probing identities,
Kronecker-separable bilinear matrix operators, and rank-one temporal bottleneck illustration of
`arXiv:2605.08746v2` under standard Lean axioms. For continuous linear operators
$\Phi : \mathbb{R}^{\kappa \times \nu} \to_L \mathbb{R}^{\kappa \times \nu}$ acting on
unvectorized temporal-by-spatial state matrices (`Matrix κ ν ℝ` equipped with the real Frobenius
Hilbert-space inner product from `Papers.arxiv_2605_08746.Defs`), we establish:

1. The standard-basis matrix representation `matrixOpRepr` in `Matrix (κ × ν) (κ × ν) ℝ`, together
   with its normalized temporal partial-trace view `ntkTemp`
   ($\frac{1}{|\nu|}\mathrm{tr}_\nu(\Phi)$ via `Matrix.partialTraceRight`) and normalized spatial
   partial-trace view `ntkSpace` ($\frac{1}{|\kappa|}\mathrm{tr}_\kappa(\Phi)$ via
   `Matrix.partialTraceLeft`).
2. Matrix-free probing formulas (`ntkTemp_mulVec`, `ntkSpace_mulVec`) formalizing the three-step
   coordinate-expansion, operator-evaluation, and column/row-averaging procedure, together with
   the Frobenius quadratic-form expansions (`dotProduct_ntkTemp_mulVec`,
   `dotProduct_ntkSpace_mulVec`).
3. Kronecker-separable continuous linear operators `separableMatrixOp A B`
   ($E \mapsto A E B^\top$), their composition and Frobenius Hilbert adjoint laws, their Kronecker
   representation `matrixOpRepr (separableMatrixOp A B) = A ⊗ₖ B`, and their exact temporal and
   spatial partial-trace reductions.
4. The rank-one temporal mode illustration $(v v^\top) E = v (E^\top v)^\top$ of matrix rank at
   most $1$, demonstrating how a rank-one temporal operator enforces a spatial rank-one bottleneck
   even when its spatial reduced view has full rank $|\nu|$.

## Main declarations

- `Papers.arxiv_2605_08746.matrixOpRepr`, `Papers.arxiv_2605_08746.ntkTemp`,
  `Papers.arxiv_2605_08746.ntkSpace`: standard-basis matrix representation and normalized
  temporal and spatial partial-trace views of an operator on `Matrix κ ν ℝ`.
- `Papers.arxiv_2605_08746.apply_eq_matrixOpRepr_mulVec_uncurry`,
  `Papers.arxiv_2605_08746.frobenius_inner_apply_eq_dotProduct_matrixOpRepr`,
  `Papers.arxiv_2605_08746.matrixOpRepr_adjoint`: compatibility of `matrixOpRepr` with matrix
  evaluation, the Frobenius inner product, and Hilbert-space adjoints.
- `Papers.arxiv_2605_08746.ntkTemp_mulVec`,
  `Papers.arxiv_2605_08746.dotProduct_ntkTemp_mulVec`,
  `Papers.arxiv_2605_08746.ntkSpace_mulVec`,
  `Papers.arxiv_2605_08746.dotProduct_ntkSpace_mulVec`: matrix-free probing and Frobenius
  quadratic-form identities along coordinate probes.
- `Papers.arxiv_2605_08746.separableMatrixOp`,
  `Papers.arxiv_2605_08746.separableMatrixOp_comp`,
  `Papers.arxiv_2605_08746.adjoint_separableMatrixOp`,
  `Papers.arxiv_2605_08746.matrixOpRepr_separableMatrixOp`,
  `Papers.arxiv_2605_08746.ntkTemp_separableMatrixOp`,
  `Papers.arxiv_2605_08746.ntkSpace_separableMatrixOp`,
  `Papers.arxiv_2605_08746.ntkTemp_of_apply_eq_gram_mul`: Kronecker-separable operators
  $E \mapsto A E B^\top$ and their partial traces.
- `Papers.arxiv_2605_08746.vecMulVec_self_mul_eq_vecMulVec`,
  `Papers.arxiv_2605_08746.row_vecMulVec_self_mul`,
  `Papers.arxiv_2605_08746.rank_vecMulVec_self_mul_le_one`,
  `Papers.arxiv_2605_08746.separableMatrixOp_vecMulVec_one_apply`,
  `Papers.arxiv_2605_08746.rank_ntkSpace_separableMatrixOp_vecMulVec_one`: rank-one temporal
  bottleneck identities and full spatial reduced rank.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2605.08746v2`),
Section 4.3, Appendix A.1.3, and Appendix A.4:
- `\label{eqn:ntkview}` (`main_arxiv.tex:517-523, 825-839, 1144-1151`): `matrixOpRepr`, `ntkTemp`,
  `ntkSpace`, `ntkTemp_mulVec`, `dotProduct_ntkTemp_mulVec`, `ntkSpace_mulVec`,
  `dotProduct_ntkSpace_mulVec`, `separableMatrixOp`, `matrixOpRepr_separableMatrixOp`,
  `ntkTemp_separableMatrixOp`, `ntkSpace_separableMatrixOp`, `ntkTemp_separableMatrixOp_one`,
  `ntkTemp_of_apply_eq_mul_left`, `ntkTemp_of_apply_eq_gram_mul`.
- Rank-one temporal illustration (`main_arxiv.tex:526-531`): `vecMulVec_self_mul_eq_vecMulVec`,
  `row_vecMulVec_self_mul`, `rank_vecMulVec_self_mul_le_one`,
  `separableMatrixOp_vecMulVec_one_apply`, `rank_ntkSpace_separableMatrixOp_vecMulVec_one`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_08746

open scoped Matrix Kronecker RealInnerProductSpace

/-! ### 1. Operator Matrix Representation, Partial-Trace Views, and Matrix-Free Probing -/

section MatrixOpReprDefs

variable {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

/-- Standard-basis matrix representation in `Matrix (κ × ν) (κ × ν) ℝ` of a continuous linear
operator `Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ`, with entries
`matrixOpRepr Φ (i, j) (i', j') = Φ (Matrix.single i' j' 1) i j`. -/
def matrixOpRepr (Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ) : Matrix (κ × ν) (κ × ν) ℝ :=
  Matrix.of fun ij i'j' ↦ Φ (Matrix.single i'j'.1 i'j'.2 1) ij.1 ij.2

theorem matrixOpRepr_def (Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ) :
    matrixOpRepr Φ = Matrix.of fun ij i'j' ↦ Φ (Matrix.single i'j'.1 i'j'.2 1) ij.1 ij.2 :=
  rfl

@[simp, grind =]
theorem matrixOpRepr_apply (Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ) (ij i'j' : κ × ν) :
    matrixOpRepr Φ ij i'j' = Φ (Matrix.single i'j'.1 i'j'.2 1) ij.1 ij.2 :=
  rfl

@[simp, grind =]
theorem matrixOpRepr_zero :
    matrixOpRepr (0 : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ) = 0 := by
  ext
  simp

@[simp, grind =]
theorem matrixOpRepr_add (Φ Ψ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ) :
    matrixOpRepr (Φ + Ψ) = matrixOpRepr Φ + matrixOpRepr Ψ := by
  ext
  simp

@[simp, grind =]
theorem matrixOpRepr_neg (Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ) :
    matrixOpRepr (-Φ) = -matrixOpRepr Φ := by
  ext
  simp

@[simp, grind =]
theorem matrixOpRepr_smul (c : ℝ) (Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ) :
    matrixOpRepr (c • Φ) = c • matrixOpRepr Φ := by
  ext
  simp

end MatrixOpReprDefs

section NtkTempDefs

variable {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

/-- Reduced temporal operator view
$\mathrm{NTK}_S^{\mathrm{temp}} := \frac{1}{|\nu|}\mathrm{tr}_\nu(\Phi)$ in `Matrix κ κ ℝ`,
averaging `matrixOpRepr Φ` over the spatial index type `ν` via `Matrix.partialTraceRight`. -/
noncomputable def ntkTemp (Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ) : Matrix κ κ ℝ :=
  (Fintype.card ν : ℝ)⁻¹ • Matrix.partialTraceRight (matrixOpRepr Φ)

theorem ntkTemp_def (Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ) :
    ntkTemp Φ = (Fintype.card ν : ℝ)⁻¹ • Matrix.partialTraceRight (matrixOpRepr Φ) :=
  rfl

@[simp, grind =]
theorem ntkTemp_apply (Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ) (i i' : κ) :
    ntkTemp Φ i i' = (Fintype.card ν : ℝ)⁻¹ * ∑ j : ν, Φ (Matrix.single i' j 1) i j := by
  simp [ntkTemp]

@[simp, grind =]
theorem ntkTemp_neg (Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ) :
    ntkTemp (-Φ) = -ntkTemp Φ := by
  ext i i'
  simp [Finset.sum_neg_distrib]

end NtkTempDefs

section NtkSpaceDefs

variable {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

/-- Reduced spatial operator view
$\mathrm{NTK}_S^{\mathrm{space}} := \frac{1}{|\kappa|}\mathrm{tr}_\kappa(\Phi)$ in `Matrix ν ν ℝ`,
averaging `matrixOpRepr Φ` over the temporal index type `κ` via `Matrix.partialTraceLeft`. -/
noncomputable def ntkSpace (Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ) : Matrix ν ν ℝ :=
  (Fintype.card κ : ℝ)⁻¹ • Matrix.partialTraceLeft (matrixOpRepr Φ)

theorem ntkSpace_def (Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ) :
    ntkSpace Φ = (Fintype.card κ : ℝ)⁻¹ • Matrix.partialTraceLeft (matrixOpRepr Φ) :=
  rfl

@[simp, grind =]
theorem ntkSpace_apply (Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ) (j j' : ν) :
    ntkSpace Φ j j' = (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, Φ (Matrix.single i j' 1) i j := by
  simp [ntkSpace]

@[simp, grind =]
theorem ntkSpace_neg (Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ) :
    ntkSpace (-Φ) = -ntkSpace Φ := by
  ext j j'
  simp [Finset.sum_neg_distrib]

end NtkSpaceDefs

section ThreeTensorViews

variable {β τ ν : Type*} [Fintype β] [DecidableEq β] [Fintype τ] [DecidableEq τ]
  [Fintype ν] [DecidableEq ν]

/-- Reduced batch-by-batch operator view
$\mathrm{NTK}_S^{\mathrm{batch}} := \frac{1}{|\tau|\,|\nu|}\mathrm{tr}_{\tau, \nu}(\Phi)$ in
`Matrix β β ℝ` for an operator acting on 3-tensor batch-time-hidden states
`Matrix (β × τ) ν ℝ`, averaging `ntkTemp Φ` over the time axis `τ`. -/
noncomputable def ntkBatch (Φ : Matrix (β × τ) ν ℝ →L[ℝ] Matrix (β × τ) ν ℝ) : Matrix β β ℝ :=
  (Fintype.card τ : ℝ)⁻¹ • Matrix.partialTraceRight (ntkTemp Φ)

theorem ntkBatch_def (Φ : Matrix (β × τ) ν ℝ →L[ℝ] Matrix (β × τ) ν ℝ) :
    ntkBatch Φ = (Fintype.card τ : ℝ)⁻¹ • Matrix.partialTraceRight (ntkTemp Φ) :=
  rfl

/-- Entrywise expansion of `ntkBatch Φ` as the normalized double sum over time `τ` and hidden
units `ν`. -/
@[simp, grind =]
theorem ntkBatch_apply (Φ : Matrix (β × τ) ν ℝ →L[ℝ] Matrix (β × τ) ν ℝ) (b b' : β) :
    ntkBatch Φ b b' =
      ((Fintype.card τ : ℝ) * (Fintype.card ν : ℝ))⁻¹ *
        ∑ t : τ, ∑ j : ν, Φ (Matrix.single (b', t) j 1) (b, t) j := by
  simp only [ntkBatch, Matrix.smul_apply, Matrix.partialTraceRight_apply, ntkTemp_apply,
    smul_eq_mul, ← Finset.mul_sum, mul_inv, mul_assoc]

/-- Reduced time-by-time operator view
$\mathrm{NTK}_S^{\mathrm{time}} := \frac{1}{|\beta|\,|\nu|}\mathrm{tr}_{\beta, \nu}(\Phi)$ in
`Matrix τ τ ℝ` for an operator acting on 3-tensor batch-time-hidden states
`Matrix (β × τ) ν ℝ`, averaging `ntkTemp Φ` over the batch axis `β`. -/
noncomputable def ntkTime (Φ : Matrix (β × τ) ν ℝ →L[ℝ] Matrix (β × τ) ν ℝ) : Matrix τ τ ℝ :=
  (Fintype.card β : ℝ)⁻¹ • Matrix.partialTraceLeft (ntkTemp Φ)

theorem ntkTime_def (Φ : Matrix (β × τ) ν ℝ →L[ℝ] Matrix (β × τ) ν ℝ) :
    ntkTime Φ = (Fintype.card β : ℝ)⁻¹ • Matrix.partialTraceLeft (ntkTemp Φ) :=
  rfl

/-- Entrywise expansion of `ntkTime Φ` as the normalized double sum over batch `β` and hidden
units `ν`. -/
@[simp, grind =]
theorem ntkTime_apply (Φ : Matrix (β × τ) ν ℝ →L[ℝ] Matrix (β × τ) ν ℝ) (t t' : τ) :
    ntkTime Φ t t' =
      ((Fintype.card β : ℝ) * (Fintype.card ν : ℝ))⁻¹ *
        ∑ b : β, ∑ j : ν, Φ (Matrix.single (b, t') j 1) (b, t) j := by
  simp only [ntkTime, Matrix.smul_apply, Matrix.partialTraceLeft_apply, ntkTemp_apply,
    smul_eq_mul, ← Finset.mul_sum, mul_inv, mul_assoc]

end ThreeTensorViews

section MatrixFreeProbing

private lemma vecMulVec_single_left_eq_sum {κ ν : Type*} [DecidableEq κ] [Fintype ν]
    [DecidableEq ν] (i : κ) (v : ν → ℝ) :
    Matrix.vecMulVec (Pi.single i (1 : ℝ)) v = ∑ j' : ν, v j' • Matrix.single i j' 1 := by
  ext a b
  simp only [Matrix.vecMulVec_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single b]
  · obtain rfl | hai := eq_or_ne i a
    · simp
    · simp [Pi.single_eq_of_ne' hai, Matrix.single_apply_of_row_ne hai]
  · intro j' _ hj'
    simp [Matrix.single_apply_of_col_ne i a hj']
  · intro hb
    exact absurd (Finset.mem_univ b) hb

private lemma vecMulVec_single_right_eq_sum {κ ν : Type*} [Fintype κ] [DecidableEq κ]
    [DecidableEq ν] (u : κ → ℝ) (j : ν) :
    Matrix.vecMulVec u (Pi.single j (1 : ℝ)) = ∑ i' : κ, u i' • Matrix.single i' j 1 := by
  ext a b
  simp only [Matrix.vecMulVec_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · obtain rfl | hbj := eq_or_ne j b
    · simp
    · simp [Pi.single_eq_of_ne' hbj, Matrix.single_apply_of_col_ne a a hbj]
  · intro i' _ hi'
    simp [Matrix.single_apply_of_row_ne hi']
  · intro ha
    exact absurd (Finset.mem_univ a) ha

variable {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

private lemma frobenius_inner_single_left (i : κ) (j : ν) (M : Matrix κ ν ℝ) :
    ⟪Matrix.single i j (1 : ℝ), M⟫ = M i j := by
  rw [frobenius_inner_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Matrix.single_apply_of_col_ne i i hb.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    simp [Matrix.single_apply_of_row_ne ha.symm]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Action of `Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ` in row-major uncurried coordinates equals
matrix-vector multiplication by `matrixOpRepr Φ`. -/
theorem apply_eq_matrixOpRepr_mulVec_uncurry (Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ)
    (E : Matrix κ ν ℝ) (i : κ) (j : ν) :
    Φ E i j = (matrixOpRepr Φ *ᵥ Function.uncurry E) (i, j) := by
  have hE : E = ∑ i' : κ, ∑ j' : ν, E i' j' • Matrix.single i' j' (1 : ℝ) := by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using Matrix.matrix_eq_sum_single E
  conv_lhs => rw [hE]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.mulVec,
    dotProduct, Fintype.sum_prod_type, matrixOpRepr_apply]
  exact Finset.sum_congr rfl fun i' _ ↦ Finset.sum_congr rfl fun j' _ ↦ mul_comm _ _

/-- The Frobenius inner product `⟪A, Φ B⟫` equals the Euclidean dot product of uncurried matrices
against `matrixOpRepr Φ`. -/
theorem frobenius_inner_apply_eq_dotProduct_matrixOpRepr (Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ)
    (A B : Matrix κ ν ℝ) :
    ⟪A, Φ B⟫ = Function.uncurry A ⬝ᵥ (matrixOpRepr Φ *ᵥ Function.uncurry B) := by
  rw [frobenius_inner_apply, dotProduct, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [apply_eq_matrixOpRepr_mulVec_uncurry]
  rfl

/-- Standard-basis matrix representation commutes with taking the Frobenius Hilbert adjoint:
`matrixOpRepr (adjoint Φ) = (matrixOpRepr Φ)ᵀ`. -/
theorem matrixOpRepr_adjoint (Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ) :
    matrixOpRepr (ContinuousLinearMap.adjoint Φ) = (matrixOpRepr Φ)ᵀ := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp only [matrixOpRepr_apply, Matrix.transpose_apply]
  rw [← frobenius_inner_single_left i j (ContinuousLinearMap.adjoint Φ _),
    ContinuousLinearMap.adjoint_inner_right, real_inner_comm, frobenius_inner_single_left]

omit [DecidableEq κ] in
/-- Frobenius inner product of a rank-one probe `Matrix.vecMulVec u (Pi.single j 1)` with `M`
equals the dot product `u ⬝ᵥ (M *ᵥ Pi.single j 1)`. -/
theorem frobenius_inner_vecMulVec_single_right (u : κ → ℝ) (j : ν) (M : Matrix κ ν ℝ) :
    ⟪Matrix.vecMulVec u (Pi.single j 1), M⟫ = u ⬝ᵥ (M *ᵥ Pi.single j 1) := by
  rw [frobenius_inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single j]
  · simp [Matrix.vecMulVec_apply, Matrix.mulVec_single]
  · intro b _ hb
    simp [Matrix.vecMulVec_apply, Pi.single_eq_of_ne hb]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

omit [DecidableEq ν] in
/-- Frobenius inner product of a rank-one probe `Matrix.vecMulVec (Pi.single i 1) v` with `M`
equals the dot product `v ⬝ᵥ (Mᵀ *ᵥ Pi.single i 1)`. -/
theorem frobenius_inner_vecMulVec_single_left (i : κ) (v : ν → ℝ) (M : Matrix κ ν ℝ) :
    ⟪Matrix.vecMulVec (Pi.single i 1) v, M⟫ = v ⬝ᵥ (Mᵀ *ᵥ Pi.single i 1) := by
  rw [frobenius_inner_apply, Finset.sum_comm, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [Matrix.vecMulVec_apply, Matrix.mulVec_single]
  · intro a _ ha
    simp [Matrix.vecMulVec_apply, Pi.single_eq_of_ne ha]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Matrix-free three-step averaging formula for `ntkTemp`: expanding `u : κ → ℝ` along each
spatial coordinate vector `e_j` into `u e_jᵀ`, applying `Φ`, and averaging the `j`-th output
columns `Φ (u e_jᵀ) e_j` across `j : ν` computes `ntkTemp Φ *ᵥ u`. -/
theorem ntkTemp_mulVec (Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ) (u : κ → ℝ) :
    ntkTemp Φ *ᵥ u =
      (Fintype.card ν : ℝ)⁻¹ •
        ∑ j : ν, Φ (Matrix.vecMulVec u (Pi.single j 1)) *ᵥ Pi.single j 1 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, ntkTemp_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul]
  have hcol (M : Matrix κ ν ℝ) (j : ν) :
      (∑ b : ν, M i b * (Pi.single j 1 : ν → ℝ) b) = M i j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      simp [Pi.single_eq_of_ne hb]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  simp_rw [hcol, vecMulVec_single_right_eq_sum, map_sum, map_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i' _ ↦ ?_
  ring

/-- Quadratic-form expansion for `ntkTemp`: `u ⬝ᵥ (ntkTemp Φ *ᵥ u)` equals the average over
`j : ν` of the Frobenius quadratic forms `⟪u e_jᵀ, Φ (u e_jᵀ)⟫`. -/
theorem dotProduct_ntkTemp_mulVec (Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ) (u : κ → ℝ) :
    u ⬝ᵥ (ntkTemp Φ *ᵥ u) =
      (Fintype.card ν : ℝ)⁻¹ *
        ∑ j : ν,
          ⟪Matrix.vecMulVec u (Pi.single j 1), Φ (Matrix.vecMulVec u (Pi.single j 1))⟫ := by
  rw [ntkTemp_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_sum]
  simp_rw [frobenius_inner_vecMulVec_single_right]

/-- Matrix-free three-step averaging formula for `ntkSpace`: expanding `v : ν → ℝ` along each
temporal coordinate vector `e_i` into `e_i vᵀ`, applying `Φ`, and averaging the transposed `i`-th
output rows `(Φ (e_i vᵀ))ᵀ e_i` across `i : κ` computes `ntkSpace Φ *ᵥ v`. -/
theorem ntkSpace_mulVec (Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ) (v : ν → ℝ) :
    ntkSpace Φ *ᵥ v =
      (Fintype.card κ : ℝ)⁻¹ •
        ∑ i : κ, (Φ (Matrix.vecMulVec (Pi.single i 1) v))ᵀ *ᵥ Pi.single i 1 := by
  ext j
  simp only [Matrix.mulVec, dotProduct, ntkSpace_apply, Pi.smul_apply, Finset.sum_apply,
    smul_eq_mul, Matrix.transpose_apply]
  have hrow (M : Matrix κ ν ℝ) (i : κ) :
      (∑ a : κ, M a j * (Pi.single i 1 : κ → ℝ) a) = M i j := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro a _ ha
      simp [Pi.single_eq_of_ne ha]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  simp_rw [hrow, vecMulVec_single_left_eq_sum, map_sum, map_smul, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j' _ ↦ ?_
  ring

/-- Quadratic-form expansion for `ntkSpace`: `v ⬝ᵥ (ntkSpace Φ *ᵥ v)` equals the average over
`i : κ` of the Frobenius quadratic forms `⟪e_i vᵀ, Φ (e_i vᵀ)⟫`. -/
theorem dotProduct_ntkSpace_mulVec (Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ) (v : ν → ℝ) :
    v ⬝ᵥ (ntkSpace Φ *ᵥ v) =
      (Fintype.card κ : ℝ)⁻¹ *
        ∑ i : κ,
          ⟪Matrix.vecMulVec (Pi.single i 1) v, Φ (Matrix.vecMulVec (Pi.single i 1) v)⟫ := by
  rw [ntkSpace_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_sum]
  simp_rw [frobenius_inner_vecMulVec_single_left]

end MatrixFreeProbing

section SeparableMatrixOp

variable {κ ν : Type*} [Fintype κ] [Fintype ν]

/-- Continuous linear Kronecker-separable operator `E ↦ A * E * Bᵀ` on `Matrix κ ν ℝ`. -/
noncomputable def separableMatrixOp (A : Matrix κ κ ℝ) (B : Matrix ν ν ℝ) :
    Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun E : Matrix κ ν ℝ ↦ A * E * Bᵀ
       map_add' := fun E₁ E₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
       map_smul' := fun c E ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] } :
      Matrix κ ν ℝ →ₗ[ℝ] Matrix κ ν ℝ)

theorem separableMatrixOp_def (A : Matrix κ κ ℝ) (B : Matrix ν ν ℝ) :
    separableMatrixOp A B =
      LinearMap.toContinuousLinearMap
        ({ toFun := fun E : Matrix κ ν ℝ ↦ A * E * Bᵀ
           map_add' := fun E₁ E₂ ↦ by rw [Matrix.mul_add, Matrix.add_mul]
           map_smul' := fun c E ↦ by simp [Matrix.mul_smul, Matrix.smul_mul] } :
          Matrix κ ν ℝ →ₗ[ℝ] Matrix κ ν ℝ) :=
  rfl

@[simp, grind =]
theorem separableMatrixOp_apply (A : Matrix κ κ ℝ) (B : Matrix ν ν ℝ) (E : Matrix κ ν ℝ) :
    separableMatrixOp A B E = A * E * Bᵀ :=
  rfl

/-- Composition of Kronecker-separable matrix operators multiplies the temporal and spatial
factors independently: `(A₁ ⊗ B₁) ∘ (A₂ ⊗ B₂) = (A₁ A₂) ⊗ (B₁ B₂)`. -/
theorem separableMatrixOp_comp (A₁ A₂ : Matrix κ κ ℝ) (B₁ B₂ : Matrix ν ν ℝ) :
    (separableMatrixOp A₁ B₁).comp (separableMatrixOp A₂ B₂) =
      separableMatrixOp (A₁ * A₂) (B₁ * B₂) := by
  ext E i j
  simp only [ContinuousLinearMap.comp_apply, separableMatrixOp_apply, Matrix.transpose_mul,
    Matrix.mul_assoc]

/-- The Frobenius Hilbert adjoint of `separableMatrixOp A B` transposes both factors:
`(A ⊗ B)* = Aᵀ ⊗ Bᵀ`. -/
theorem adjoint_separableMatrixOp (A : Matrix κ κ ℝ) (B : Matrix ν ν ℝ) :
    ContinuousLinearMap.adjoint (separableMatrixOp A B) = separableMatrixOp Aᵀ Bᵀ := by
  refine ContinuousLinearMap.ext fun Y ↦ ext_inner_left ℝ fun X ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, separableMatrixOp_apply, separableMatrixOp_apply,
    Matrix.transpose_transpose, frobenius_inner_eq_trace_transpose_mul,
    frobenius_inner_eq_trace_transpose_mul]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [Matrix.mul_assoc B (Xᵀ * Aᵀ) Y, Matrix.trace_mul_comm B (Xᵀ * Aᵀ * Y)]
  simp only [Matrix.mul_assoc]

end SeparableMatrixOp

section SeparablePartialTrace

variable {κ ν : Type*} [Fintype κ] [DecidableEq κ] [Fintype ν] [DecidableEq ν]

/-- In row-major coordinates `κ × ν`, the standard-basis matrix of `separableMatrixOp A B`
($E \mapsto A E B^\top$) is the Kronecker product `A ⊗ₖ B`. -/
@[simp, grind =]
theorem matrixOpRepr_separableMatrixOp (A : Matrix κ κ ℝ) (B : Matrix ν ν ℝ) :
    matrixOpRepr (separableMatrixOp A B) = A ⊗ₖ B := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  rw [matrixOpRepr_apply, separableMatrixOp_apply, Matrix.kronecker_apply, Matrix.mul_apply]
  rw [Finset.sum_eq_single j']
  · rw [Matrix.mul_apply, Finset.sum_eq_single i']
    · simp
    · intro a _ ha
      simp [Matrix.single_apply_of_row_ne ha.symm]
    · intro hi'
      exact absurd (Finset.mem_univ i') hi'
  · intro b _ hb
    rw [Matrix.mul_apply]
    have hzero : (∑ a : κ, A i a * Matrix.single i' j' 1 a b) = 0 :=
      Finset.sum_eq_zero fun a _ ↦ by simp [Matrix.single_apply_of_col_ne i' a hb.symm]
    rw [hzero, zero_mul]
  · intro hj'
    exact absurd (Finset.mem_univ j') hj'

/-- Reduced temporal view of `separableMatrixOp A B`:
`ntkTemp (separableMatrixOp A B) = (|ν|⁻¹ * B.trace) • A`. -/
@[simp, grind =]
theorem ntkTemp_separableMatrixOp (A : Matrix κ κ ℝ) (B : Matrix ν ν ℝ) :
    ntkTemp (separableMatrixOp A B) = ((Fintype.card ν : ℝ)⁻¹ * B.trace) • A := by
  rw [ntkTemp_def, matrixOpRepr_separableMatrixOp, Matrix.partialTraceRight_kronecker, smul_smul]

/-- Reduced spatial view of `separableMatrixOp A B`:
`ntkSpace (separableMatrixOp A B) = (|κ|⁻¹ * A.trace) • B`. -/
@[simp, grind =]
theorem ntkSpace_separableMatrixOp (A : Matrix κ κ ℝ) (B : Matrix ν ν ℝ) :
    ntkSpace (separableMatrixOp A B) = ((Fintype.card κ : ℝ)⁻¹ * A.trace) • B := by
  rw [ntkSpace_def, matrixOpRepr_separableMatrixOp, Matrix.partialTraceLeft_kronecker, smul_smul]

/-- When `ν` is nonempty, the reduced temporal view of `E ↦ A * E` (`A ⊗ₖ 1`) recovers `A`. -/
@[grind =]
theorem ntkTemp_separableMatrixOp_one [Nonempty ν] (A : Matrix κ κ ℝ) :
    ntkTemp (separableMatrixOp A (1 : Matrix ν ν ℝ)) = A := by
  have hν : (Fintype.card ν : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [ntkTemp_separableMatrixOp, Matrix.trace_one, inv_mul_cancel₀ hν, one_smul]

/-- Any continuous linear operator acting by left multiplication `E ↦ A * E` has (for
`[Nonempty ν]`) reduced temporal view `ntkTemp Φ = A`. -/
theorem ntkTemp_of_apply_eq_mul_left [Nonempty ν] {Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ}
    (A : Matrix κ κ ℝ) (hΦ : ∀ E, Φ E = A * E) :
    ntkTemp Φ = A := by
  have heq : Φ = separableMatrixOp A (1 : Matrix ν ν ℝ) := by
    ext E i j
    simp [hΦ E]
  rw [heq, ntkTemp_separableMatrixOp_one]

/-- Specializing `ntkTemp_of_apply_eq_mul_left` to the Kronecker core `E ↦ (V * Vᵀ) * E` recovers
the weight-site Gram matrix `V * Vᵀ` whenever `[Nonempty ν]`. -/
theorem ntkTemp_of_apply_eq_gram_mul {μ : Type*} [Fintype μ] [Nonempty ν]
    {Φ : Matrix κ ν ℝ →L[ℝ] Matrix κ ν ℝ} (V : Matrix κ μ ℝ)
    (hΦ : ∀ E, Φ E = (V * Vᵀ) * E) :
    ntkTemp Φ = V * Vᵀ :=
  ntkTemp_of_apply_eq_mul_left (V * Vᵀ) hΦ

end SeparablePartialTrace

/-! ### 2. Rank-One Temporal Bottleneck Illustration -/

section RankOneTemporalBottleneck

/-- Rank-one temporal bottleneck identity: for a temporal mode `v : κ → ℝ` and any error matrix
`E : Matrix κ ν ℝ`, left multiplication by `v vᵀ` collapses `E` to the outer product `v qᵀ` with
`q := Eᵀ *ᵥ v`. -/
theorem vecMulVec_self_mul_eq_vecMulVec {κ ν : Type*} [Fintype κ] (v : κ → ℝ)
    (E : Matrix κ ν ℝ) :
    Matrix.vecMulVec v v * E = Matrix.vecMulVec v (Eᵀ *ᵥ v) := by
  rw [Matrix.vecMulVec_mul, Matrix.mulVec_transpose]

/-- Every row `i` of `(v vᵀ) * E` is the scalar multiple `v i • (Eᵀ *ᵥ v)` of the single spatial
direction `q = Eᵀ *ᵥ v`. -/
theorem row_vecMulVec_self_mul {κ ν : Type*} [Fintype κ] (v : κ → ℝ) (E : Matrix κ ν ℝ)
    (i : κ) :
    (Matrix.vecMulVec v v * E).row i = v i • (Eᵀ *ᵥ v) := by
  rw [vecMulVec_self_mul_eq_vecMulVec, Matrix.row_vecMulVec]

/-- Rank-one temporal modes enforce a spatial rank bottleneck of at most `1` on every output
matrix `(v vᵀ) * E`. -/
theorem rank_vecMulVec_self_mul_le_one {κ ν : Type*} [Fintype κ] [Fintype ν] (v : κ → ℝ)
    (E : Matrix κ ν ℝ) :
    (Matrix.vecMulVec v v * E).rank ≤ 1 := by
  rw [vecMulVec_self_mul_eq_vecMulVec]
  exact Matrix.rank_vecMulVec_le v (Eᵀ *ᵥ v)

/-- Action of the Kronecker-separable rank-one temporal operator `(v vᵀ) ⊗ₖ 1` on `E` produces
`Matrix.vecMulVec v (Eᵀ *ᵥ v)` of rank at most `1`. -/
theorem separableMatrixOp_vecMulVec_one_apply {κ ν : Type*} [Fintype κ] [Fintype ν]
    [DecidableEq ν] (v : κ → ℝ) (E : Matrix κ ν ℝ) :
    separableMatrixOp (Matrix.vecMulVec v v) (1 : Matrix ν ν ℝ) E =
      Matrix.vecMulVec v (Eᵀ *ᵥ v) := by
  rw [separableMatrixOp_apply, Matrix.transpose_one, Matrix.mul_one,
    vecMulVec_self_mul_eq_vecMulVec]

/-- For a nonzero temporal mode `v ≠ 0` on nonempty `κ`, `(v vᵀ) ⊗ₖ 1` has full spatial reduced
rank `|ν|`. -/
theorem rank_ntkSpace_separableMatrixOp_vecMulVec_one {κ ν : Type*}
    [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype ν] [DecidableEq ν]
    {v : κ → ℝ} (hv : v ≠ 0) :
    (ntkSpace (separableMatrixOp (Matrix.vecMulVec v v) (1 : Matrix ν ν ℝ))).rank =
      Fintype.card ν := by
  have htr : (Matrix.vecMulVec v v).trace = v ⬝ᵥ v := by
    simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct]
  have hvv : v ⬝ᵥ v ≠ 0 := mt dotProduct_self_eq_zero.mp hv
  have hκ : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc : (Fintype.card κ : ℝ)⁻¹ * (Matrix.vecMulVec v v).trace ≠ 0 :=
    mul_ne_zero (inv_ne_zero hκ) (htr ▸ hvv)
  rw [ntkSpace_separableMatrixOp,
    Matrix.rank_smul_of_mem_nonZeroDivisors _ (IsUnit.mk0 _ hc).mem_nonZeroDivisors,
    Matrix.rank_one]

end RankOneTemporalBottleneck

end Papers.arxiv_2605_08746
