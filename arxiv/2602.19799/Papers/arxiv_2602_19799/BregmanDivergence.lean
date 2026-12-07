module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Lebeurrier, Titouan Vayer, Rémi
   Gribonval, "Path-conditioned training: a principled way to rescale ReLU neural networks",
   arXiv:2602.19799 (v1), https://arxiv.org/abs/2602.19799. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.FormalizedPaper.BregmanDivergence
public import PaperLib.Analysis.Matrix.LogDetDivergence.Basic
public import PaperLib.InformationTheory.Divergence.Bregman.Scalar
public import PaperLib.LinearAlgebra.Determinant.PseudoDet
public import PaperLib.LinearAlgebra.QuantumInformation.QuantumWalkSVD.Schmidt
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Matrix.BaseChange
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.LinearAlgebra.Matrix.PosSemidef
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix Bregman Divergences, Spectral $\zeta^+$ Divergence, and Compact SVD Reduction

This module formalizes Appendix E (`sec:breg_div`) and the spectral/SVD reduction of
Proposition F.1 (`prop:equiv_convex_problem`) and Remark F.2 of Arthur Lebeurrier, Titouan Vayer,
and Rémi Gribonval, *Path-conditioned training: a principled way to rescale ReLU neural networks*
(`arXiv:2602.19799v2`), built on canonical `PaperLib` carriers (`bregmanDivergence`,
`Matrix.logDetDiv`, `InformationTheory.scalarBregmanDivReal`, `Matrix.pseudoDet`, and
`Matrix.frobeniusNormSq`).

## Main declarations

* `Papers.arxiv_2602_19799.hasFDerivAt_frobeniusNormSq` and
  `Papers.arxiv_2602_19799.bregmanDivergence_frobeniusNormSq`: Fréchet derivative
  `H ↦ 2 * (Yᵀ * H).trace` of `Matrix.frobeniusNormSq` and the Frobenius Bregman divergence
  identity `bregmanDivergence Matrix.frobeniusNormSq X Y = Matrix.frobeniusNormSq (X - Y)`.
* `Papers.arxiv_2602_19799.logDetDiv_eq_bregmanDivergence` and
  `Papers.arxiv_2602_19799.logDetDiv_one_eq_trace_sub_log_det`: Logdet Bregman divergence
  wrappers on canonical `Matrix.logDetDiv`.
* `Papers.arxiv_2602_19799.spectralPlusDiv` and `Papers.arxiv_2602_19799.logdetPlusDiv`:
  Spectral `ζ⁺` divergence on Hermitian matrices restricting the eigenbasis expansion to nonzero
  eigenvalues, together with `scalarBregmanDivReal_neg_log_eq_logDetScalar`,
  `spectralPlusDiv_one`, `logdetPlusDiv_eq_logDetDiv_of_posDef`,
  `spectralPlusDiv_mul_transpose_eq_transpose_mul`, `logdetPlusDiv_one_eq_of_posSemidef`, and
  `logdetPlusDiv_mul_transpose_eq`.
* `Papers.arxiv_2602_19799.exists_compactSVD`: Existence of a compact singular value
  decomposition `A = U * diagonal sigma * Vᵀ` with `0 < sigma k`, `Uᵀ * U = 1`, `Vᵀ * V = 1`.
* `Papers.arxiv_2602_19799.pseudoDet_invDiag_mul_gram`,
  `Papers.arxiv_2602_19799.logdetPlusDiv_scaled_gram_comm`,
  `Papers.arxiv_2602_19799.logdetPlusDiv_scaled_gram_eq_pseudoDet`,
  `Papers.arxiv_2602_19799.logdetPlusDiv_scaled_gram_eq`,
  `Papers.arxiv_2602_19799.logdetPlusDiv_scaled_gram_eq_logDetDiv`,
  `Papers.arxiv_2602_19799.logdetPlusDiv_scaled_gram_min_alpha`,
  `Papers.arxiv_2602_19799.min_logdetPlusDiv_iff_min_reduced`,
  `Papers.arxiv_2602_19799.min_logDetDiv_iff_min_reduced`, and
  `Papers.arxiv_2602_19799.minimizer_of_reduced_minimizer`: Spectral and compact SVD reduction
  of the path-conditioning optimization problem in both full-rank and rank-deficient regimes.

## Source correspondence

* Appendix E (`sec:breg_div`, `eq:bregman_div_matric`): `hasFDerivAt_frobeniusNormSq`,
  `bregmanDivergence_frobeniusNormSq`, `logDetDiv_eq_bregmanDivergence`,
  `logDetDiv_one_eq_trace_sub_log_det`.
* Appendix E (`def:plusdiv`, `eq:divplusdivergence`): `spectralPlusDiv`, `logdetPlusDiv`,
  `scalarBregmanDivReal_neg_log_eq_logDetScalar`, `spectralPlusDiv_one`,
  `logdetPlusDiv_eq_logDetDiv_of_posDef`, `logdetPlusDiv_one_eq_of_posSemidef`.
* Appendix E, Lemma E.2 (`lemma:reverse_transpose`):
  `spectralPlusDiv_mul_transpose_eq_transpose_mul`.
* Appendix E, Lemma E.3 (`lemma:totheloss`): `logdetPlusDiv_mul_transpose_eq`.
* Appendix F, Proposition F.1 (`prop:equiv_convex_problem`, `eq:FirstFormula`,
  `eq:propgeneralizeddet`, `eq:MinAlphaOnly`, `eq:DetDivFullRank`, `eq:almostfinal`):
  `exists_compactSVD`, `pseudoDet_invDiag_mul_gram`, `logdetPlusDiv_scaled_gram_comm`,
  `logdetPlusDiv_scaled_gram_eq_pseudoDet`, `logdetPlusDiv_scaled_gram_eq`,
  `logdetPlusDiv_scaled_gram_eq_logDetDiv`, `logdetPlusDiv_scaled_gram_min_alpha`,
  `min_logDetDiv_iff_min_reduced`, `minimizer_of_reduced_minimizer`.
* Appendix F, Remark F.2: `min_logdetPlusDiv_iff_min_reduced`.

## Formalization Notes

None. All theorems are proved under standard Lean axioms.
-/

public section

noncomputable section

open Matrix PaperLib
open scoped BigOperators InnerProductSpace Matrix.Norms.Operator

namespace Papers.arxiv_2602_19799

/-! ### Appendix E: Frobenius and logdet matrix Bregman divergences -/

/-- The squared Frobenius norm `Matrix.frobeniusNormSq` on `Matrix n n ℝ` has Fréchet derivative
`H ↦ 2 * (Yᵀ * H).trace` at `Y`. -/
theorem hasFDerivAt_frobeniusNormSq {n : Type*} [Fintype n] (Y : Matrix n n ℝ) :
    HasFDerivAt (Matrix.frobeniusNormSq : Matrix n n ℝ → ℝ)
      (LinearMap.toContinuousLinearMap
        ({ toFun := fun H : Matrix n n ℝ ↦ 2 * (Yᵀ * H).trace
           map_add' := fun H₁ H₂ ↦ by rw [Matrix.mul_add, Matrix.trace_add, mul_add]
           map_smul' := fun c H ↦ by
             rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, RingHom.id_apply, smul_eq_mul]
             ring } : Matrix n n ℝ →ₗ[ℝ] ℝ)) Y := by
  let entryCLM : n → n → (Matrix n n ℝ →L[ℝ] ℝ) := fun i j ↦
    LinearMap.toContinuousLinearMap
      ({ toFun := fun M : Matrix n n ℝ ↦ M i j
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : Matrix n n ℝ →ₗ[ℝ] ℝ)
  have hentry (i j : n) (M : Matrix n n ℝ) : entryCLM i j M = M i j := rfl
  have hfrob : (Matrix.frobeniusNormSq : Matrix n n ℝ → ℝ) =
      fun M ↦ ∑ i : n, ∑ j : n, entryCLM i j M * entryCLM i j M := by
    funext M
    rw [Matrix.frobeniusNormSq_def]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hentry, Real.norm_eq_abs, sq_abs, sq]
  have hsum : HasFDerivAt
      (fun M : Matrix n n ℝ ↦ ∑ i : n, ∑ j : n, entryCLM i j M * entryCLM i j M)
      (∑ i : n, ∑ j : n, (2 * Y i j) • entryCLM i j) Y := by
    refine HasFDerivAt.fun_sum fun i _ ↦ HasFDerivAt.fun_sum fun j _ ↦ ?_
    refine ((entryCLM i j).hasFDerivAt (x := Y) |>.mul
      ((entryCLM i j).hasFDerivAt (x := Y))).congr_fderiv ?_
    ext H
    change Y i j * H i j + Y i j * H i j = (2 * Y i j) * H i j
    ring
  rw [hfrob]
  refine hsum.congr_fderiv ?_
  ext H
  change (∑ i : n, ∑ j : n, (2 * Y i j) • entryCLM i j) H = 2 * (Yᵀ * H).trace
  simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, hentry]
  rw [Matrix.trace, Finset.mul_sum]
  simp_rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Frobenius matrix Bregman divergence** (`sec:breg_div`): for all `X, Y : Matrix n n ℝ`, the
Fréchet Bregman divergence of `Matrix.frobeniusNormSq` equals `Matrix.frobeniusNormSq (X - Y)`. -/
theorem bregmanDivergence_frobeniusNormSq {n : Type*} [Fintype n] (X Y : Matrix n n ℝ) :
    bregmanDivergence (Matrix.frobeniusNormSq : Matrix n n ℝ → ℝ) X Y =
      Matrix.frobeniusNormSq (X - Y) := by
  rw [(hasFDerivAt_frobeniusNormSq Y).bregmanDivergence_eq X]
  change Matrix.frobeniusNormSq X - Matrix.frobeniusNormSq Y - 2 * (Yᵀ * (X - Y)).trace =
    Matrix.frobeniusNormSq (X - Y)
  rw [Matrix.frobeniusNormSq_def, Matrix.frobeniusNormSq_def, Matrix.frobeniusNormSq_def]
  simp only [Real.norm_eq_abs, sq_abs]
  have htr : 2 * (Yᵀ * (X - Y)).trace =
      ∑ i : n, ∑ j : n, 2 * Y i j * (X i j - Y i j) := by
    rw [Matrix.trace, Finset.mul_sum]
    simp_rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.sub_apply,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [htr, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.sub_apply]
  ring

/-- **Logdet matrix Bregman divergence** (`sec:breg_div`): for positive-definite real matrices `X`
and `Y`, `Matrix.logDetDiv X Y` equals the Fréchet Bregman divergence of
`M ↦ -Real.log M.det`. -/
theorem logDetDiv_eq_bregmanDivergence {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : X.PosDef) (hY : Y.PosDef) :
    Matrix.logDetDiv X Y =
      bregmanDivergence (fun M : Matrix n n ℝ ↦ -Real.log M.det) X Y :=
  PaperLib.Matrix.PosDef.logDetDiv_eq_bregmanDivergence_real hX hY

/-- Evaluation of `Matrix.logDetDiv X 1` at the identity for positive-definite `X`:
`Matrix.logDetDiv X 1 = X.trace - Real.log X.det - Fintype.card n`. -/
theorem logDetDiv_one_eq_trace_sub_log_det {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosDef) :
    Matrix.logDetDiv X 1 = X.trace - Real.log X.det - (Fintype.card n : ℝ) := by
  rw [PaperLib.Matrix.PosDef.logDetDiv_eq_sub_log_det hX Matrix.PosDef.one,
    inv_one, Matrix.mul_one, Matrix.det_one, RCLike.re_to_real, RCLike.re_to_real,
    RCLike.re_to_real, Real.log_one, sub_zero]

/-! ### Appendix E: Spectral `ζ⁺` divergence and `logdetPlusDiv` -/

/-- Positive semidefiniteness of `A * Aᵀ` for any real rectangular matrix `A`. -/
theorem posSemidef_mul_transpose_self {q p : Type*} [Finite q] [Fintype p] (A : Matrix q p ℝ) :
    (A * Aᵀ).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_self_mul_conjTranspose A

/-- Positive semidefiniteness of `Aᵀ * A` for any real rectangular matrix `A`. -/
theorem posSemidef_transpose_mul_self {q p : Type*} [Fintype q] [Finite p] (A : Matrix q p ℝ) :
    (Aᵀ * A).PosSemidef := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self A

/-- The spectral `ζ⁺` divergence between Hermitian real matrices `X` and `Y` (`def:plusdiv`),
restricting the eigenbasis double sum to nonzero eigenvalues of `X` and `Y` and using the
canonical scalar Bregman divergence `InformationTheory.scalarBregmanDivReal`. -/
def spectralPlusDiv (ψ : ℝ → ℝ) {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i ↦ hX.eigenvalues i ≠ 0),
    ∑ j ∈ Finset.univ.filter (fun j ↦ hY.eigenvalues j ≠ 0),
      (inner ℝ (hX.eigenvectorBasis i) (hY.eigenvectorBasis j)) ^ 2 *
        InformationTheory.scalarBregmanDivReal ψ (hX.eigenvalues i) (hY.eigenvalues j)

/-- Definitional unfolding of `spectralPlusDiv`. -/
theorem spectralPlusDiv_def (ψ : ℝ → ℝ) {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    spectralPlusDiv ψ hX hY =
      ∑ i ∈ Finset.univ.filter (fun i ↦ hX.eigenvalues i ≠ 0),
        ∑ j ∈ Finset.univ.filter (fun j ↦ hY.eigenvalues j ≠ 0),
          (inner ℝ (hX.eigenvectorBasis i) (hY.eigenvectorBasis j)) ^ 2 *
            InformationTheory.scalarBregmanDivReal ψ (hX.eigenvalues i) (hY.eigenvalues j) := by
  rfl

/-- Congruence lemma for `spectralPlusDiv` under matrix equalities. -/
theorem spectralPlusDiv_congr (ψ : ℝ → ℝ) {n : Type*} [Fintype n] [DecidableEq n]
    {X X' Y Y' : Matrix n n ℝ} (hX : X.IsHermitian) (hX' : X'.IsHermitian)
    (hY : Y.IsHermitian) (hY' : Y'.IsHermitian) (hXX : X = X') (hYY : Y = Y') :
    spectralPlusDiv ψ hX hY = spectralPlusDiv ψ hX' hY' := by
  subst hXX
  subst hYY
  rfl

/-- The spectral logdet divergence `d_{(-logdet)⁺}(X ‖ Y)` for Hermitian real matrices `X` and `Y`,
defined as `spectralPlusDiv (fun t ↦ -Real.log t) hX hY`. -/
def logdetPlusDiv {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian) : ℝ :=
  spectralPlusDiv (fun t ↦ -Real.log t) hX hY

/-- Definitional unfolding of `logdetPlusDiv`. -/
theorem logdetPlusDiv_def {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : X.IsHermitian) (hY : Y.IsHermitian) :
    logdetPlusDiv hX hY = spectralPlusDiv (fun t ↦ -Real.log t) hX hY := by
  rfl

/-- Congruence lemma for `logdetPlusDiv` under matrix equalities. -/
theorem logdetPlusDiv_congr {n : Type*} [Fintype n] [DecidableEq n]
    {X X' Y Y' : Matrix n n ℝ} (hX : X.IsHermitian) (hX' : X'.IsHermitian)
    (hY : Y.IsHermitian) (hY' : Y'.IsHermitian) (hXX : X = X') (hYY : Y = Y') :
    logdetPlusDiv hX hY = logdetPlusDiv hX' hY' := by
  subst hXX
  subst hYY
  rfl

/-- For `0 < u` and `0 < v`, `InformationTheory.scalarBregmanDivReal (fun t ↦ -Real.log t) u v`
equals the Itakura–Saito logdet scalar kernel `Matrix.logDetScalar (u / v)`. -/
theorem scalarBregmanDivReal_neg_log_eq_logDetScalar {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    InformationTheory.scalarBregmanDivReal (fun t ↦ -Real.log t) u v =
      Matrix.logDetScalar (u / v) := by
  rw [InformationTheory.scalarBregmanDivReal_of_pos _ u hv, Matrix.logDetScalar_def]
  have hderiv : HasDerivAt (fun t : ℝ ↦ -Real.log t) (-v⁻¹) v :=
    (Real.hasDerivAt_log hv.ne').neg
  rw [hderiv.deriv, Real.log_div hu.ne' hv.ne']
  field_simp [hv.ne']
  ring

private theorem inner_euclideanSpace_eq_dotProduct {m : Type*} [Fintype m]
    (u v : EuclideanSpace ℝ m) :
    ⟪u, v⟫_ℝ = dotProduct (u : m → ℝ) (v : m → ℝ) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private theorem eigenvalues_one_eq {m : Type*} [Fintype m] [DecidableEq m]
    (h1 : (1 : Matrix m m ℝ).IsHermitian) (j : m) :
    h1.eigenvalues j = 1 := by
  have hv := h1.mulVec_eigenvectorBasis j
  rw [Matrix.one_mulVec] at hv
  have hnorm : dotProduct (h1.eigenvectorBasis j : m → ℝ) (h1.eigenvectorBasis j : m → ℝ) = 1 := by
    rw [← inner_euclideanSpace_eq_dotProduct, h1.eigenvectorBasis.inner_eq_one j]
  have hdot : dotProduct (h1.eigenvectorBasis j : m → ℝ) (h1.eigenvectorBasis j : m → ℝ) =
      h1.eigenvalues j *
        dotProduct (h1.eigenvectorBasis j : m → ℝ) (h1.eigenvectorBasis j : m → ℝ) := by
    rw [← smul_eq_mul, ← smul_dotProduct, ← hv]
  rw [hnorm, mul_one] at hdot
  exact hdot.symm

/-- Simplification of `spectralPlusDiv ψ hX Matrix.isHermitian_one` against the identity matrix:
eigenvector overlaps sum to `1` by orthonormality, leaving only the sum over nonzero eigenvalues
of `X`. -/
theorem spectralPlusDiv_one (ψ : ℝ → ℝ) {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.IsHermitian) :
    spectralPlusDiv ψ hX Matrix.isHermitian_one =
      ∑ i ∈ Finset.univ.filter (fun i ↦ hX.eigenvalues i ≠ 0),
        InformationTheory.scalarBregmanDivReal ψ (hX.eigenvalues i) 1 := by
  have h1 : (1 : Matrix n n ℝ).IsHermitian := Matrix.isHermitian_one
  rw [spectralPlusDiv_def]
  have heig : ∀ j : n, h1.eigenvalues j = 1 := eigenvalues_one_eq h1
  have hfilt : Finset.univ.filter (fun j : n ↦ h1.eigenvalues j ≠ 0) = Finset.univ := by
    ext j
    simp [heig j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hfilt]
  simp_rw [heig, ← Finset.sum_mul]
  have hsq : ∑ j : n, (inner ℝ (hX.eigenvectorBasis i) (h1.eigenvectorBasis j)) ^ 2 = 1 := by
    have h := OrthonormalBasis.sum_sq_norm_inner_right h1.eigenvectorBasis (hX.eigenvectorBasis i)
    rw [hX.eigenvectorBasis.orthonormal.norm_eq_one i, one_pow] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
  rw [hsq, one_mul]

/-- For positive-definite matrices `X` and `Y`, `logdetPlusDiv hX.isHermitian hY.isHermitian`
coincides with the canonical `Matrix.logDetDiv X Y`. -/
theorem logdetPlusDiv_eq_logDetDiv_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {X Y : Matrix n n ℝ} (hX : X.PosDef) (hY : Y.PosDef) :
    logdetPlusDiv hX.isHermitian hY.isHermitian = Matrix.logDetDiv X Y := by
  have hXH := hX.isHermitian
  have hYH := hY.isHermitian
  rw [logdetPlusDiv_def, spectralPlusDiv_def]
  have hfiltX : Finset.univ.filter (fun i : n ↦ hXH.eigenvalues i ≠ 0) = Finset.univ := by
    ext i
    simp [(hX.eigenvalues_pos i).ne']
  have hfiltY : Finset.univ.filter (fun j : n ↦ hYH.eigenvalues j ≠ 0) = Finset.univ := by
    ext j
    simp [(hY.eigenvalues_pos j).ne']
  rw [hfiltX, hfiltY]
  have hspecX : X = (hXH.eigenvectorUnitary : Matrix n n ℝ) *
      Matrix.diagonal (fun i ↦ (hXH.eigenvalues i : ℝ)) *
      (hXH.eigenvectorUnitary : Matrix n n ℝ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_def,
      star_eq_conjTranspose] using hXH.spectral_theorem
  have hspecY : Y = (hYH.eigenvectorUnitary : Matrix n n ℝ) *
      Matrix.diagonal (fun j ↦ (hYH.eigenvalues j : ℝ)) *
      (hYH.eigenvectorUnitary : Matrix n n ℝ)ᴴ := by
    simpa [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id, Function.comp_def,
      star_eq_conjTranspose] using hYH.spectral_theorem
  have hlogDet : Matrix.logDetDiv X Y =
      ∑ j : n, ∑ i : n,
        PaperLib.Matrix.unitaryOverlapMatrix (hYH.eigenvectorUnitary : Matrix n n ℝ)
          (hXH.eigenvectorUnitary : Matrix n n ℝ) j i *
          Matrix.logDetScalar (hXH.eigenvalues i / hYH.eigenvalues j) := by
    conv_lhs => rw [hspecX, hspecY]
    exact Matrix.logDetDiv_spectral_overlap hYH.eigenvectorUnitary hXH.eigenvectorUnitary
      hX.eigenvalues_pos hY.eigenvalues_pos
  rw [hlogDet, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [scalarBregmanDivReal_neg_log_eq_logDetScalar (hX.eigenvalues_pos i) (hY.eigenvalues_pos j)]
  dsimp only [PaperLib.Matrix.unitaryOverlapMatrix, Matrix.of_apply]
  rw [Real.norm_eq_abs, sq_abs]
  congr 2

/-! ### Appendix E: Transpose invariance and logdet trace-rank formula -/

private theorem sum_filter_eq_multiset_sum_filter {n : Type*} [Fintype n]
    (f : n → ℝ) (g : ℝ → ℝ) :
    (∑ i ∈ Finset.univ.filter (fun i ↦ f i ≠ 0), g (f i)) =
      (((Finset.univ.val.map f).filter (· ≠ 0)).map g).sum := by
  classical
  have h1 : (∑ i ∈ Finset.univ.filter (fun i ↦ f i ≠ 0), g (f i)) =
      ∑ i : n, if f i = 0 then 0 else g (f i) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : f i = 0 <;> simp [hi]
  rw [h1]
  have h2 : (∑ i : n, if f i = 0 then 0 else g (f i)) =
      ((Finset.univ.val.map f).map (fun x : ℝ ↦ if x = 0 then 0 else g x)).sum := by
    rw [Multiset.map_map, Function.comp_def, Finset.sum_eq_multiset_sum]
  rw [h2]
  induction (Finset.univ.val.map f) using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : a = 0 <;> simp [ha, ih]

private theorem prod_filter_eq_multiset_prod_filter {n : Type*} [Fintype n] (f : n → ℝ) :
    (∏ i ∈ Finset.univ.filter (fun i ↦ f i ≠ 0), f i) =
      ((Finset.univ.val.map f).filter (· ≠ 0)).prod := by
  classical
  have h1 : (∏ i ∈ Finset.univ.filter (fun i ↦ f i ≠ 0), f i) =
      ∏ i : n, if f i = 0 then 1 else f i := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    by_cases hi : f i = 0 <;> simp [hi]
  rw [h1]
  have h2 : (∏ i : n, if f i = 0 then 1 else f i) =
      ((Finset.univ.val.map f).map (fun x : ℝ ↦ if x = 0 then 1 else x)).prod := by
    rw [Multiset.map_map, Function.comp_def, Finset.prod_eq_multiset_prod]
  rw [h2]
  induction (Finset.univ.val.map f) using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    by_cases ha : a = 0 <;> simp [ha, ih]

/-- **Transpose invariance of `spectralPlusDiv` against the identity** (Lemma E.2,
`lemma:reverse_transpose`): for any `A : Matrix q p ℝ` and any `ψ : ℝ → ℝ`,
`spectralPlusDiv ψ (A * Aᵀ) 1 = spectralPlusDiv ψ (Aᵀ * A) 1`. -/
theorem spectralPlusDiv_mul_transpose_eq_transpose_mul (ψ : ℝ → ℝ)
    {q p : Type*} [Fintype q] [DecidableEq q] [Fintype p] [DecidableEq p]
    (A : Matrix q p ℝ) :
    spectralPlusDiv ψ (posSemidef_mul_transpose_self A).isHermitian Matrix.isHermitian_one =
      spectralPlusDiv ψ (posSemidef_transpose_mul_self A).isHermitian Matrix.isHermitian_one := by
  have hAAt := (posSemidef_mul_transpose_self A).isHermitian
  have hAtA := (posSemidef_transpose_mul_self A).isHermitian
  rw [spectralPlusDiv_one ψ hAAt, spectralPlusDiv_one ψ hAtA,
    sum_filter_eq_multiset_sum_filter hAAt.eigenvalues
      (fun x ↦ InformationTheory.scalarBregmanDivReal ψ x 1),
    sum_filter_eq_multiset_sum_filter hAtA.eigenvalues
      (fun x ↦ InformationTheory.scalarBregmanDivReal ψ x 1)]
  have hfilt := Matrix.filter_map_eigenvalues_conjTranspose_mul_self A
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hfilt
  rw [hfilt]

/-- **Logdet `ζ⁺` divergence against the identity for a positive-semidefinite matrix**:
`logdetPlusDiv hX.isHermitian Matrix.isHermitian_one = X.trace - Real.log X.pseudoDet - X.rank`. -/
theorem logdetPlusDiv_one_eq_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) :
    logdetPlusDiv hX.isHermitian Matrix.isHermitian_one =
      X.trace - Real.log X.pseudoDet - (X.rank : ℝ) := by
  have hXH := hX.isHermitian
  rw [logdetPlusDiv_def, spectralPlusDiv_one]
  set s : Finset n := Finset.univ.filter (fun i ↦ hXH.eigenvalues i ≠ 0)
  have hsum :
      (∑ i ∈ s,
        InformationTheory.scalarBregmanDivReal (fun t ↦ -Real.log t) (hXH.eigenvalues i) 1) =
      ∑ i ∈ s, (hXH.eigenvalues i - Real.log (hXH.eigenvalues i) - 1) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hpos : 0 < hXH.eigenvalues i :=
      lt_of_le_of_ne (hX.eigenvalues_nonneg i) (Ne.symm (Finset.mem_filter.mp hi).2)
    rw [scalarBregmanDivReal_neg_log_eq_logDetScalar hpos zero_lt_one, div_one,
      Matrix.logDetScalar_def]
  rw [hsum, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have htr : (∑ i ∈ s, hXH.eigenvalues i) = X.trace := by
    have htr1 := hXH.trace_pow_eq_sum_eigenvalues_pow 1
    simp only [pow_one, RCLike.ofReal_real_eq_id, id_eq] at htr1
    rw [htr1]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    simpa [s] using hi
  have hlog : (∑ i ∈ s, Real.log (hXH.eigenvalues i)) = Real.log X.pseudoDet := by
    rw [PaperLib.Matrix.IsHermitian.pseudoDet_eq_prod_eigenvalues hXH]
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    exact (Real.log_prod fun i hi ↦ (Finset.mem_filter.mp hi).2).symm
  have hrank : (∑ _i ∈ s, (1 : ℝ)) = (X.rank : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [hXH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  rw [htr, hlog, hrank]

/-- **Logdet trace-rank formula** (Lemma E.3, `lemma:totheloss`): for any `A : Matrix q p ℝ`,
`logdetPlusDiv (A * Aᵀ) 1 = tr(Aᵀ A) - log det₊(Aᵀ A) - rank(A)`. -/
theorem logdetPlusDiv_mul_transpose_eq
    {q p : Type*} [Fintype q] [DecidableEq q] [Fintype p] [DecidableEq p]
    (A : Matrix q p ℝ) :
    logdetPlusDiv (posSemidef_mul_transpose_self A).isHermitian Matrix.isHermitian_one =
      (Aᵀ * A).trace - Real.log (Aᵀ * A).pseudoDet - (A.rank : ℝ) := by
  rw [logdetPlusDiv_def, spectralPlusDiv_mul_transpose_eq_transpose_mul, ← logdetPlusDiv_def,
    logdetPlusDiv_one_eq_of_posSemidef (posSemidef_transpose_mul_self A)]
  have hr : (Aᵀ * A).rank = A.rank := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.rank_conjTranspose_mul_self A
  rw [hr]

/-! ### Appendix F: Compact SVD and Proposition F.1 / Remark F.2 reduction -/

private theorem map_eigenvalues_smul {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.IsHermitian) (α : ℝ) :
    Finset.univ.val.map (hX.smul (IsSelfAdjoint.all α) : (α • X).IsHermitian).eigenvalues =
      Finset.univ.val.map (fun i ↦ α * hX.eigenvalues i) := by
  have hchar : (α • X).charpoly =
      ∏ i : n, (Polynomial.X - Polynomial.C (α * hX.eigenvalues i)) := by
    let U : Matrix n n ℝ := ↑hX.eigenvectorUnitary
    have hUU : star U * U = 1 := Unitary.coe_star_mul_self _
    have hspec : α • X =
        U * Matrix.diagonal (fun i ↦ α * hX.eigenvalues i) * star U := by
      conv_lhs => rw [hX.spectral_theorem, Unitary.conjStarAlgAut_apply]
      have hdiag : α • Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues) =
          Matrix.diagonal (fun i ↦ α * hX.eigenvalues i) := by
        ext i j
        by_cases hij : i = j <;> simp [hij]
      change α • (U * Matrix.diagonal (RCLike.ofReal ∘ hX.eigenvalues) * star U) = _
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, hdiag]
    rw [hspec, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hUU, Matrix.one_mul,
      Matrix.charpoly_diagonal]
  have hαX : (α • X).IsHermitian := Matrix.IsHermitian.smul hX (IsSelfAdjoint.all α)
  have hroots := congrArg Polynomial.roots (hαX.charpoly_eq.symm.trans hchar)
  simp only [RCLike.ofReal_real_eq_id, id_eq] at hroots
  have h1 : (∏ x : n, (Polynomial.X - Polynomial.C (hαX.eigenvalues x))).roots =
      Finset.univ.val.map hαX.eigenvalues := by
    rw [Finset.prod_eq_multiset_prod]
    have hmap : Multiset.map (fun x : n ↦ Polynomial.X - Polynomial.C (hαX.eigenvalues x))
        Finset.univ.val =
        Multiset.map (fun x : ℝ ↦ Polynomial.X - Polynomial.C x)
          (Finset.univ.val.map hαX.eigenvalues) := by
      simp [Multiset.map_map]
    rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]
  have h2 : (∏ i : n, (Polynomial.X - Polynomial.C (α * hX.eigenvalues i))).roots =
      Finset.univ.val.map (fun i ↦ α * hX.eigenvalues i) := by
    rw [Finset.prod_eq_multiset_prod]
    have hmap : Multiset.map (fun i : n ↦ Polynomial.X - Polynomial.C (α * hX.eigenvalues i))
        Finset.univ.val =
        Multiset.map (fun x : ℝ ↦ Polynomial.X - Polynomial.C x)
          (Finset.univ.val.map (fun i ↦ α * hX.eigenvalues i)) := by
      simp [Multiset.map_map]
    rw [hmap, Polynomial.roots_multiset_prod_X_sub_C]
  exact h1.symm.trans (hroots.trans h2)

/-- For any real rectangular matrix `A`, `(A * Aᵀ).pseudoDet = (Aᵀ * A).pseudoDet`. -/
theorem pseudoDet_mul_transpose_eq_transpose_mul
    {q p : Type*} [Fintype q] [DecidableEq q] [Fintype p] [DecidableEq p]
    (A : Matrix q p ℝ) :
    (A * Aᵀ).pseudoDet = (Aᵀ * A).pseudoDet := by
  have hAAt := (posSemidef_mul_transpose_self A).isHermitian
  have hAtA := (posSemidef_transpose_mul_self A).isHermitian
  rw [PaperLib.Matrix.IsHermitian.pseudoDet_eq_prod_eigenvalues hAAt,
    PaperLib.Matrix.IsHermitian.pseudoDet_eq_prod_eigenvalues hAtA]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [prod_filter_eq_multiset_prod_filter hAAt.eigenvalues,
    prod_filter_eq_multiset_prod_filter hAtA.eigenvalues]
  have hfilt := Matrix.filter_map_eigenvalues_conjTranspose_mul_self A
  simp only [Matrix.conjTranspose_eq_transpose_of_trivial] at hfilt
  rw [hfilt]

/-- For a positive-semidefinite real matrix `X` and `0 < α`,
`(α • X).pseudoDet = α ^ X.rank * X.pseudoDet`. -/
theorem pseudoDet_smul_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.PosSemidef) {α : ℝ} (hα : 0 < α) :
    (α • X).pseudoDet = α ^ X.rank * X.pseudoDet := by
  have hαX : (α • X).IsHermitian := hX.isHermitian.smul (IsSelfAdjoint.all α)
  rw [PaperLib.Matrix.IsHermitian.pseudoDet_eq_prod_eigenvalues hαX,
    PaperLib.Matrix.IsHermitian.pseudoDet_eq_prod_eigenvalues hX.isHermitian]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [prod_filter_eq_multiset_prod_filter hαX.eigenvalues,
    prod_filter_eq_multiset_prod_filter hX.isHermitian.eigenvalues,
    map_eigenvalues_smul hX.isHermitian α]
  have hfilt : (Finset.univ.val.map (fun i ↦ α * hX.isHermitian.eigenvalues i)).filter (· ≠ 0) =
      ((Finset.univ.val.map hX.isHermitian.eigenvalues).filter (· ≠ 0)).map (α * ·) := by
    change (Finset.univ.val.map ((α * ·) ∘ hX.isHermitian.eigenvalues)).filter (· ≠ 0) = _
    rw [← Multiset.map_map (α * ·) hX.isHermitian.eigenvalues Finset.univ.val,
      Multiset.filter_map]
    congr 1
    ext x
    simp [hα.ne']
  rw [hfilt, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate,
    Multiset.map_id']
  congr 1
  rw [hX.isHermitian.rank_eq_card_non_zero_eigs, Fintype.card_subtype,
    Finset.card_def, Finset.filter_val, Multiset.filter_map, Multiset.card_map]
  rfl

/-- **Existence of a compact SVD**: every real matrix `A : Matrix q p ℝ` admits a decomposition
`A = U * diagonal sigma * Vᵀ` with `r = A.rank`, `0 < sigma k` for all `k : Fin A.rank`,
`Uᵀ * U = 1`, and `Vᵀ * V = 1`. -/
theorem exists_compactSVD {q p : Type*} [Fintype q] [Fintype p]
    (A : Matrix q p ℝ) :
    ∃ (U : Matrix q (Fin A.rank) ℝ) (sigma : Fin A.rank → ℝ) (V : Matrix p (Fin A.rank) ℝ),
      (∀ k, 0 < sigma k) ∧ Uᵀ * U = 1 ∧ Vᵀ * V = 1 ∧ A = U * Matrix.diagonal sigma * Vᵀ := by
  classical
  set G : Matrix p p ℝ := Aᵀ * A
  have hG : G.IsHermitian := Matrix.isHermitian_conjTranspose_mul_self A
  have hGpsd : G.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self A
  set s : Finset p := Finset.univ.filter (fun j ↦ hG.eigenvalues j ≠ 0)
  let e0 : {j : p // hG.eigenvalues j ≠ 0} ≃ s :=
    Equiv.subtypeEquivRight fun j ↦ by simp [s]
  have hcard : Fintype.card s = A.rank := by
    rw [← Fintype.card_congr e0, ← hG.rank_eq_card_non_zero_eigs]
    simpa [G, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.rank_conjTranspose_mul_self A
  let e : Fin A.rank ≃ s := (finCongr hcard.symm).trans (Fintype.equivFin s).symm
  let idx : Fin A.rank → p := fun k ↦ (e k : p)
  have hidx_inj : Function.Injective idx := Subtype.coe_injective.comp e.injective
  have hidx_mem (k : Fin A.rank) : idx k ∈ s := (e k).2
  have hEigPos (k : Fin A.rank) : 0 < hG.eigenvalues (idx k) :=
    lt_of_le_of_ne (hGpsd.eigenvalues_nonneg (idx k))
      (Ne.symm (Finset.mem_filter.mp (hidx_mem k)).2)
  let sigma : Fin A.rank → ℝ := fun k ↦ Real.sqrt (hG.eigenvalues (idx k))
  have hσ_pos : ∀ k, 0 < sigma k := fun k ↦ Real.sqrt_pos.mpr (hEigPos k)
  let v : Fin A.rank → EuclideanSpace ℝ p := fun k ↦ hG.eigenvectorBasis (idx k)
  let u : Fin A.rank → EuclideanSpace ℝ q := fun k ↦ (sigma k)⁻¹ • toEuclideanLin A (v k)
  let V : Matrix p (Fin A.rank) ℝ := Matrix.of fun i k ↦ v k i
  let U : Matrix q (Fin A.rank) ℝ := Matrix.of fun i k ↦ u k i
  have hadj (x : EuclideanSpace ℝ p) (y : EuclideanSpace ℝ p) :
      ⟪toEuclideanLin A x, toEuclideanLin A y⟫_ℝ = ⟪x, toEuclideanLin G y⟫_ℝ := by
    simp only [inner_euclideanSpace_eq_dotProduct, toEuclideanLin, Matrix.toLpLin_apply, G]
    rw [← Matrix.vecMul_transpose A x.ofLp, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      Matrix.dotProduct_mulVec]
  have hGv (k : Fin A.rank) : toEuclideanLin G (v k) = (sigma k ^ 2) • v k := by
    have h1 := hG.toEuclideanLin_eigenvectorBasis (idx k)
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h1
    rw [h1, Real.sq_sqrt (hEigPos k).le]
  have hortho := orthonormal_iff_ite.mp hG.eigenvectorBasis.orthonormal
  have hVV : Vᵀ * V = 1 := by
    ext k l
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hdot : (∑ i : p, Vᵀ k i * V i l) = ⟪v k, v l⟫_ℝ := by
      rw [inner_euclideanSpace_eq_dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ rfl
    rw [hdot, hortho (idx k) (idx l), hidx_inj.eq_iff]
    split_ifs <;> rfl
  have hUU : Uᵀ * U = 1 := by
    ext k l
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hdot : (∑ i : q, Uᵀ k i * U i l) = ⟪u k, u l⟫_ℝ := by
      rw [inner_euclideanSpace_eq_dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ rfl
    rw [hdot]
    simp only [u, inner_smul_left, inner_smul_right, hadj, hGv]
    rw [hortho (idx k) (idx l)]
    by_cases hkl : k = l
    · subst hkl
      simp only [ite_true, conj_trivial]
      field_simp [(hσ_pos k).ne']
    · have hne : idx k ≠ idx l := fun h ↦ hkl (hidx_inj h)
      simp [hkl, hne]
  have hofLp_sum : ∀ (f : Fin A.rank → EuclideanSpace ℝ q) (i : q),
      (∑ k : Fin A.rank, f k).ofLp i = ∑ k : Fin A.rank, (f k).ofLp i := by
    intro f i
    induction (Finset.univ : Finset (Fin A.rank)) using Finset.induction with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hSVD : A = U * Matrix.diagonal sigma * Vᵀ := by
    apply toEuclideanLin.injective
    apply hG.eigenvectorBasis.toBasis.ext
    intro j
    change toEuclideanLin A (hG.eigenvectorBasis j) =
      toEuclideanLin (U * Matrix.diagonal sigma * Vᵀ) (hG.eigenvectorBasis j)
    have hRHS_vec (k : Fin A.rank) :
        ((Matrix.diagonal sigma * Vᵀ) *ᵥ ⇑(hG.eigenvectorBasis j)) k =
          if idx k = j then sigma k else 0 := by
      rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal, Matrix.mulVec, dotProduct]
      have hdot : (∑ i : p, Vᵀ k i * hG.eigenvectorBasis j i) =
          ⟪v k, hG.eigenvectorBasis j⟫_ℝ := by
        rw [inner_euclideanSpace_eq_dotProduct]
        rfl
      rw [hdot, hortho (idx k) j]
      split_ifs <;> simp
    have hRHS : toEuclideanLin (U * Matrix.diagonal sigma * Vᵀ) (hG.eigenvectorBasis j) =
        ∑ k : Fin A.rank, (if idx k = j then sigma k else 0) • u k := by
      ext i
      rw [hofLp_sum]
      simp only [toEuclideanLin, Matrix.toLpLin_apply, Matrix.mul_assoc]
      have hmul : (U * (Matrix.diagonal sigma * Vᵀ)) *ᵥ ⇑(hG.eigenvectorBasis j) =
          U *ᵥ ((Matrix.diagonal sigma * Vᵀ) *ᵥ ⇑(hG.eigenvectorBasis j)) :=
        (Matrix.mulVec_mulVec ⇑(hG.eigenvectorBasis j) U (Matrix.diagonal sigma * Vᵀ)).symm
      rw [hmul, Matrix.mulVec]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hRHS_vec k, mul_comm]
      rfl
    rw [hRHS]
    by_cases hj : j ∈ s
    · obtain ⟨k₀, hk₀⟩ := e.surjective ⟨j, hj⟩
      have hk₀_eq : idx k₀ = j := congrArg Subtype.val hk₀
      have hsum : (∑ k : Fin A.rank, (if idx k = j then sigma k else 0) • u k) =
          sigma k₀ • u k₀ := by
        rw [Finset.sum_eq_single k₀]
        · simp [hk₀_eq]
        · intro k _ hk
          have hne : idx k ≠ j := fun heq ↦ hk (hidx_inj (heq.trans hk₀_eq.symm))
          simp [hne]
        · intro h
          exact False.elim (h (Finset.mem_univ k₀))
      rw [hsum]
      simp only [u, smul_smul, mul_inv_cancel₀ (hσ_pos k₀).ne', one_smul, v, hk₀_eq]
    · have hzero_eig : hG.eigenvalues j = 0 := by
        by_contra hne
        exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
      have hsum : (∑ k : Fin A.rank, (if idx k = j then sigma k else 0) • u k) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : idx k ≠ j := fun heq ↦ hj (heq ▸ hidx_mem k)
        simp [hne]
      rw [hsum]
      have hnorm0 : ‖toEuclideanLin A (hG.eigenvectorBasis j)‖ ^ 2 = 0 := by
        rw [← real_inner_self_eq_norm_sq, hadj, hG.toEuclideanLin_eigenvectorBasis,
          RCLike.ofReal_real_eq_id, id_eq, hzero_eig, zero_smul, inner_zero_right]
      exact (sq_eq_zero_iff.mp hnorm0 |> norm_eq_zero.mp)
  exact ⟨U, sigma, V, hσ_pos, hUU, hVV, hSVD⟩

private theorem mulVec_injective_of_transpose_mul_self_eq_one
    {p : Type*} [Fintype p] {r : ℕ}
    {V : Matrix p (Fin r) ℝ} (hV : Vᵀ * V = 1) :
    Function.Injective V.mulVec := by
  intro x y hxy
  have h1 : (Vᵀ * V) *ᵥ x = (Vᵀ * V) *ᵥ y := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hxy]
  simpa [hV] using h1

/-- If `Vᵀ * V = 1` and `w i > 0` for all `i`, then `Vᵀ * diagonal w * V` is positive definite. -/
theorem posDef_transpose_mul_diagonal_mul
    {p : Type*} [Fintype p] [DecidableEq p] {r : ℕ}
    {V : Matrix p (Fin r) ℝ} (hV : Vᵀ * V = 1) {w : p → ℝ} (hw : ∀ i, 0 < w i) :
    (Vᵀ * Matrix.diagonal w * V).PosDef := by
  have hD : (Matrix.diagonal w).PosDef := Matrix.PosDef.diagonal hw
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hD.conjTranspose_mul_mul_same (mulVec_injective_of_transpose_mul_self_eq_one hV)

private theorem rank_eq_of_compactSVD
    {q p : Type*} [Fintype q] [Fintype p] {r : ℕ}
    {A : Matrix q p ℝ} {U : Matrix q (Fin r) ℝ} {sigma : Fin r → ℝ} {V : Matrix p (Fin r) ℝ}
    (hσ : ∀ k, 0 < sigma k) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hSVD : A = U * Matrix.diagonal sigma * Vᵀ) :
    A.rank = r := by
  classical
  have hU_rank : U.rank = r := by
    refine le_antisymm (by simpa using U.rank_le_card_width) ?_
    have h1 : (Uᵀ * U).rank = (1 : Matrix (Fin r) (Fin r) ℝ).rank := by rw [hU]
    rw [Matrix.rank_one, Fintype.card_fin] at h1
    exact h1.symm.trans_le (Matrix.rank_mul_le_right Uᵀ U)
  have hV_rank : V.rank = r := by
    refine le_antisymm (by simpa using V.rank_le_card_width) ?_
    have h1 : (Vᵀ * V).rank = (1 : Matrix (Fin r) (Fin r) ℝ).rank := by rw [hV]
    rw [Matrix.rank_one, Fintype.card_fin] at h1
    exact h1.symm.trans_le (Matrix.rank_mul_le_right Vᵀ V)
  have hσ_unit : IsUnit (Matrix.diagonal sigma).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun k _ ↦ (hσ k).ne'
  have hUσ_rank : (U * Matrix.diagonal sigma).rank = r := by
    rw [Matrix.rank_mul_eq_left_of_isUnit_det (Matrix.diagonal sigma) U hσ_unit, hU_rank]
  rw [hSVD, Matrix.rank_mul_eq_right_of_rank_eq_card (U * Matrix.diagonal sigma) Vᵀ
    (by simpa using hUσ_rank), Matrix.rank_transpose, hV_rank]

private theorem gram_eq_of_compactSVD
    {q : Type*} [Fintype q] {p : Type*} {r : ℕ}
    {A : Matrix q p ℝ} {U : Matrix q (Fin r) ℝ} {sigma : Fin r → ℝ} {V : Matrix p (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hSVD : A = U * Matrix.diagonal sigma * Vᵀ) :
    Aᵀ * A = V * Matrix.diagonal (fun k ↦ sigma k ^ 2) * Vᵀ := by
  classical
  calc Aᵀ * A
      = (U * Matrix.diagonal sigma * Vᵀ)ᵀ * (U * Matrix.diagonal sigma * Vᵀ) := by rw [hSVD]
    _ = V * Matrix.diagonal sigma * (Uᵀ * U) * Matrix.diagonal sigma * Vᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
          Matrix.mul_assoc]
    _ = V * (Matrix.diagonal sigma * Matrix.diagonal sigma) * Vᵀ := by
        rw [hU, Matrix.mul_one]
        simp only [Matrix.mul_assoc]
    _ = V * Matrix.diagonal (fun k ↦ sigma k ^ 2) * Vᵀ := by
        congr 2
        rw [Matrix.diagonal_mul_diagonal]
        congr 1
        ext k
        ring

/-- **Generalized determinant identity** (`eq:propgeneralizeddet`): for any compact SVD
`A = U * diagonal sigma * Vᵀ` and any `d : p → ℝ` with `∀ i, d i ≠ 0`,
`(diag(d⁻¹) (Aᵀ A) diag(d⁻¹)).pseudoDet = (∏ k, sigma k ^ 2) * det(Vᵀ diag(d⁻¹ ^ 2) V)`. -/
theorem pseudoDet_invDiag_mul_gram
    {q p : Type*} [Fintype q] [Fintype p] [DecidableEq p] {r : ℕ}
    {A : Matrix q p ℝ} {U : Matrix q (Fin r) ℝ} {sigma : Fin r → ℝ} {V : Matrix p (Fin r) ℝ}
    (hσ : ∀ k, 0 < sigma k) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hSVD : A = U * Matrix.diagonal sigma * Vᵀ) {d : p → ℝ} (hd : ∀ i, d i ≠ 0) :
    (Matrix.diagonal d⁻¹ * (Aᵀ * A) * Matrix.diagonal d⁻¹).pseudoDet =
      (∏ k, sigma k ^ 2) * (Vᵀ * Matrix.diagonal (fun i ↦ (d i)⁻¹ ^ 2) * V).det := by
  classical
  let X : Matrix p (Fin r) ℝ := Matrix.diagonal d⁻¹ * V * Matrix.diagonal sigma
  have hAtA := gram_eq_of_compactSVD hU hSVD
  have hXXt : X * Xᵀ = Matrix.diagonal d⁻¹ * (Aᵀ * A) * Matrix.diagonal d⁻¹ := by
    have hdiag : Matrix.diagonal sigma * Matrix.diagonal sigma =
        Matrix.diagonal (fun k ↦ sigma k ^ 2) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext k
      ring
    calc X * Xᵀ
        = (Matrix.diagonal d⁻¹ * V * Matrix.diagonal sigma) *
            (Matrix.diagonal sigma * Vᵀ * Matrix.diagonal d⁻¹) := by
          simp only [X, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = Matrix.diagonal d⁻¹ * (V * (Matrix.diagonal sigma * Matrix.diagonal sigma) * Vᵀ) *
            Matrix.diagonal d⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal d⁻¹ * (Aᵀ * A) * Matrix.diagonal d⁻¹ := by
          rw [hdiag, hAtA]
  have hXtX : Xᵀ * X = Matrix.diagonal sigma *
      (Vᵀ * Matrix.diagonal (fun i ↦ (d i)⁻¹ ^ 2) * V) * Matrix.diagonal sigma := by
    have hdiag : Matrix.diagonal d⁻¹ * Matrix.diagonal d⁻¹ =
        Matrix.diagonal (fun i ↦ (d i)⁻¹ ^ 2) := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      simp [sq]
    calc Xᵀ * X
        = (Matrix.diagonal sigma * Vᵀ * Matrix.diagonal d⁻¹) *
            (Matrix.diagonal d⁻¹ * V * Matrix.diagonal sigma) := by
          simp only [X, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
      _ = Matrix.diagonal sigma * (Vᵀ * (Matrix.diagonal d⁻¹ * Matrix.diagonal d⁻¹) * V) *
            Matrix.diagonal sigma := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal sigma *
            (Vᵀ * Matrix.diagonal (fun i ↦ (d i)⁻¹ ^ 2) * V) * Matrix.diagonal sigma := by
          rw [hdiag]
  have hXtX_posDef : (Xᵀ * X).PosDef := by
    rw [hXtX]
    have hM : (Vᵀ * Matrix.diagonal (fun i ↦ (d i)⁻¹ ^ 2) * V).PosDef :=
      posDef_transpose_mul_diagonal_mul hV fun i ↦ sq_pos_of_ne_zero (inv_ne_zero (hd i))
    have hσ_inj : Function.Injective (Matrix.diagonal sigma).mulVec := by
      intro x y hxy
      ext k
      have hk := congrFun hxy k
      simp only [Matrix.mulVec_diagonal] at hk
      exact mul_left_cancel₀ (hσ k).ne' hk
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose] using
      hM.conjTranspose_mul_mul_same hσ_inj
  rw [← hXXt, pseudoDet_mul_transpose_eq_transpose_mul,
    Matrix.pseudoDet_of_det_ne_zero hXtX_posDef.det_pos.ne', hXtX, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_diagonal]
  rw [mul_right_comm, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun k _ ↦ (sq (sigma k)).symm

private theorem trace_invDiag_mul_gram
    {q p : Type*} [Fintype q] [Fintype p] [DecidableEq p]
    (A : Matrix q p ℝ) (d : p → ℝ) :
    (Matrix.diagonal d⁻¹ * (Aᵀ * A) * Matrix.diagonal d⁻¹).trace =
      ∑ i : p, (d i)⁻¹ ^ 2 * (Aᵀ * A) i i := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Matrix.diag_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.inv_apply]
  ring

/-- **Transpose equality in `eq:FirstFormula`** (Proposition F.1): for any `0 < α` and `d`,
`logdetPlusDiv (α • (A_d * A_dᵀ)) 1 = logdetPlusDiv (α • (A_dᵀ * A_d)) 1`. -/
theorem logdetPlusDiv_scaled_gram_comm
    {q p : Type*} [Fintype q] [DecidableEq q] [Fintype p] [DecidableEq p]
    (A : Matrix q p ℝ) {α : ℝ} (hα : 0 < α) (d : p → ℝ) :
    logdetPlusDiv
        ((posSemidef_mul_transpose_self (A * Matrix.diagonal d⁻¹)).smul hα.le).isHermitian
        Matrix.isHermitian_one =
      logdetPlusDiv
        ((posSemidef_transpose_mul_self (A * Matrix.diagonal d⁻¹)).smul hα.le).isHermitian
        Matrix.isHermitian_one := by
  let B : Matrix q p ℝ := Real.sqrt α • (A * Matrix.diagonal d⁻¹)
  have hBBt : α • ((A * Matrix.diagonal d⁻¹) * (A * Matrix.diagonal d⁻¹)ᵀ) = B * Bᵀ := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt hα.le]
  have hBtB : Bᵀ * B = α • ((A * Matrix.diagonal d⁻¹)ᵀ * (A * Matrix.diagonal d⁻¹)) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt hα.le]
  calc logdetPlusDiv
          ((posSemidef_mul_transpose_self (A * Matrix.diagonal d⁻¹)).smul hα.le).isHermitian
          Matrix.isHermitian_one
      = logdetPlusDiv (posSemidef_mul_transpose_self B).isHermitian Matrix.isHermitian_one :=
          logdetPlusDiv_congr _ _ _ _ hBBt rfl
    _ = logdetPlusDiv (posSemidef_transpose_mul_self B).isHermitian Matrix.isHermitian_one :=
          spectralPlusDiv_mul_transpose_eq_transpose_mul _ B
    _ = logdetPlusDiv
          ((posSemidef_transpose_mul_self (A * Matrix.diagonal d⁻¹)).smul hα.le).isHermitian
          Matrix.isHermitian_one :=
          logdetPlusDiv_congr _ _ _ _ hBtB rfl

/-- **Intermediate `pseudoDet` formula in Proposition F.1**: for `A_d := A * diagonal d⁻¹`,
`0 < α`, and `∀ i, d i ≠ 0`,
`logdetPlusDiv (α • (A_d * A_dᵀ)) 1 = α * ∑ i, (d i)⁻¹ ^ 2 * (Aᵀ * A) i i - A.rank * log α -
log (diag(d⁻¹) (Aᵀ A) diag(d⁻¹)).pseudoDet - A.rank`. -/
theorem logdetPlusDiv_scaled_gram_eq_pseudoDet
    {q p : Type*} [Fintype q] [DecidableEq q] [Fintype p] [DecidableEq p]
    (A : Matrix q p ℝ) {α : ℝ} (hα : 0 < α) {d : p → ℝ} (hd : ∀ i, d i ≠ 0) :
    logdetPlusDiv
        ((posSemidef_mul_transpose_self (A * Matrix.diagonal d⁻¹)).smul hα.le).isHermitian
        Matrix.isHermitian_one =
      α * (∑ i, (d i)⁻¹ ^ 2 * (Aᵀ * A) i i) - (A.rank : ℝ) * Real.log α -
        Real.log (Matrix.diagonal d⁻¹ * (Aᵀ * A) * Matrix.diagonal d⁻¹).pseudoDet -
        (A.rank : ℝ) := by
  let A_d : Matrix q p ℝ := A * Matrix.diagonal d⁻¹
  let B : Matrix q p ℝ := Real.sqrt α • A_d
  have hBBt : α • (A_d * A_dᵀ) = B * Bᵀ := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt hα.le]
  have hBtB : Bᵀ * B = α • (A_dᵀ * A_d) := by
    rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Real.mul_self_sqrt hα.le]
  have hAd_gram : A_dᵀ * A_d = Matrix.diagonal d⁻¹ * (Aᵀ * A) * Matrix.diagonal d⁻¹ := by
    simp only [A_d, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hd_unit : IsUnit (Matrix.diagonal d⁻¹).det := by
    rw [Matrix.det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    exact fun i _ ↦ inv_ne_zero (hd i)
  have hAd_rank : A_d.rank = A.rank :=
    Matrix.rank_mul_eq_left_of_isUnit_det (Matrix.diagonal d⁻¹) A hd_unit
  have hB_rank : B.rank = A.rank := by
    rw [Matrix.rank_smul_of_mem_nonZeroDivisors A_d
      (Ne.isUnit (Real.sqrt_pos.mpr hα).ne').mem_nonZeroDivisors, hAd_rank]
  have hAd_gram_rank : (A_dᵀ * A_d).rank = A.rank := by
    have h1 : (A_dᵀ * A_d).rank = A_d.rank := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
        Matrix.rank_conjTranspose_mul_self A_d
    rw [h1, hAd_rank]
  rw [logdetPlusDiv_congr _ (posSemidef_mul_transpose_self B).isHermitian
      Matrix.isHermitian_one Matrix.isHermitian_one hBBt rfl,
    logdetPlusDiv_mul_transpose_eq B, hBtB, hB_rank, Matrix.trace_smul, smul_eq_mul,
    pseudoDet_smul_of_posSemidef (posSemidef_transpose_mul_self A_d) hα, hAd_gram_rank,
    hAd_gram, trace_invDiag_mul_gram]
  have hpd_pos : 0 < (Matrix.diagonal d⁻¹ * (Aᵀ * A) * Matrix.diagonal d⁻¹).pseudoDet := by
    rw [← hAd_gram]
    exact PaperLib.Matrix.PosSemidef.pseudoDet_pos (posSemidef_transpose_mul_self A_d)
  rw [Real.log_mul (pow_pos hα A.rank).ne' hpd_pos.ne', Real.log_pow]
  ring

/-- **First spectral/SVD formula in Proposition F.1** (`eq:FirstFormula`):
for `A_d := A * diagonal d⁻¹`, `0 < α`, and `∀ i, d i ≠ 0`,
`logdetPlusDiv (α • (A_d * A_dᵀ)) 1 = α * ∑ i, (d i)⁻¹ ^ 2 * (Aᵀ * A) i i - r * log α -
log (∏ k, sigma k ^ 2) - log det(Vᵀ diagonal(d⁻¹ ^ 2) V) - r`. -/
theorem logdetPlusDiv_scaled_gram_eq
    {q p : Type*} [Fintype q] [DecidableEq q] [Fintype p] [DecidableEq p] {r : ℕ}
    {A : Matrix q p ℝ} {U : Matrix q (Fin r) ℝ} {sigma : Fin r → ℝ} {V : Matrix p (Fin r) ℝ}
    (hσ : ∀ k, 0 < sigma k) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hSVD : A = U * Matrix.diagonal sigma * Vᵀ) {α : ℝ} (hα : 0 < α)
    {d : p → ℝ} (hd : ∀ i, d i ≠ 0) :
    logdetPlusDiv
        ((posSemidef_mul_transpose_self (A * Matrix.diagonal d⁻¹)).smul hα.le).isHermitian
        Matrix.isHermitian_one =
      α * (∑ i, (d i)⁻¹ ^ 2 * (Aᵀ * A) i i) - (r : ℝ) * Real.log α -
        Real.log (∏ k, sigma k ^ 2) -
        Real.log (Vᵀ * Matrix.diagonal (fun i ↦ (d i)⁻¹ ^ 2) * V).det - (r : ℝ) := by
  have hA_rank : A.rank = r := rank_eq_of_compactSVD hσ hU hV hSVD
  rw [logdetPlusDiv_scaled_gram_eq_pseudoDet A hα hd, hA_rank,
    pseudoDet_invDiag_mul_gram hσ hU hV hSVD hd]
  have hM_pos : 0 < (Vᵀ * Matrix.diagonal (fun i ↦ (d i)⁻¹ ^ 2) * V).det :=
    (posDef_transpose_mul_diagonal_mul hV fun i ↦ sq_pos_of_ne_zero (inv_ne_zero (hd i))).det_pos
  have hσ_pos : 0 < ∏ k, sigma k ^ 2 :=
    Finset.prod_pos fun k _ ↦ sq_pos_of_pos (hσ k)
  rw [Real.log_mul hσ_pos.ne' hM_pos.ne']
  ring

/-- When `r = Fintype.card p`, `V * Vᵀ = 1` from `Vᵀ * V = 1`. -/
private theorem mul_transpose_eq_one_of_rank_eq
    {p : Type*} [Fintype p] [DecidableEq p] {r : ℕ}
    {V : Matrix p (Fin r) ℝ} (hV : Vᵀ * V = 1) (hr : r = Fintype.card p) :
    V * Vᵀ = 1 := by
  let e : Fin r ≃ p := Fintype.equivOfCardEq (by simp [hr])
  exact (Matrix.mul_eq_one_comm_of_equiv e).mp hV

/-- When `r = Fintype.card p`, `det(Vᵀ diagonal w V) = ∏ i, w i`. -/
private theorem det_transpose_mul_diagonal_mul_of_rank_eq
    {p : Type*} [Fintype p] [DecidableEq p] {r : ℕ}
    {V : Matrix p (Fin r) ℝ} (hV : Vᵀ * V = 1) (hr : r = Fintype.card p) (w : p → ℝ) :
    (Vᵀ * Matrix.diagonal w * V).det = ∏ i : p, w i := by
  let e : Fin r ≃ p := Fintype.equivOfCardEq (by simp [hr])
  let V' : Matrix p p ℝ := V.submatrix id e.symm
  have hV' : V'ᵀ * V' = 1 := by
    ext i j
    simp only [V', Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
      Matrix.one_apply]
    have h := congrFun (congrFun hV (e.symm i)) (e.symm j)
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hdet_sq : V'.det * V'.det = 1 := by
    have h := congrArg Matrix.det hV'
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have hM : Vᵀ * Matrix.diagonal w * V =
      (V'ᵀ * Matrix.diagonal w * V').submatrix e e := by
    ext k l
    simp only [V', Matrix.submatrix_apply, id_eq, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply, Equiv.symm_apply_apply]
  rw [hM, Matrix.det_submatrix_equiv_self, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_diagonal]
  calc V'.det * (∏ i : p, w i) * V'.det
      = (∏ i : p, w i) * (V'.det * V'.det) := by ring
    _ = ∏ i : p, w i := by rw [hdet_sq, mul_one]

/-- **Full-rank positive definiteness** (Proposition F.1, `prop:equiv_convex_problem`): when
`r = Fintype.card p`, `0 < α`, and `∀ i, d i ≠ 0`, the matrix `α • (A_dᵀ * A_d)` is positive
definite. -/
theorem posDef_scaled_gram_of_rank_eq
    {q p : Type*} [Fintype q] [Fintype p] [DecidableEq p] {r : ℕ}
    {A : Matrix q p ℝ} {U : Matrix q (Fin r) ℝ} {sigma : Fin r → ℝ} {V : Matrix p (Fin r) ℝ}
    (hσ : ∀ k, 0 < sigma k) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hSVD : A = U * Matrix.diagonal sigma * Vᵀ) (hr : r = Fintype.card p)
    {α : ℝ} (hα : 0 < α) {d : p → ℝ} (hd : ∀ i, d i ≠ 0) :
    (α • ((A * Matrix.diagonal d⁻¹)ᵀ * (A * Matrix.diagonal d⁻¹))).PosDef := by
  have hAtA := gram_eq_of_compactSVD hU hSVD
  have hAd_gram : (A * Matrix.diagonal d⁻¹)ᵀ * (A * Matrix.diagonal d⁻¹) =
      (Vᵀ * Matrix.diagonal d⁻¹)ᵀ * Matrix.diagonal (fun k ↦ sigma k ^ 2) *
        (Vᵀ * Matrix.diagonal d⁻¹) := by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose]
    rw [Matrix.mul_assoc (Matrix.diagonal d⁻¹) Aᵀ, ← Matrix.mul_assoc Aᵀ A, hAtA]
    simp only [Matrix.mul_assoc]
  rw [hAd_gram]
  have hVVt : V * Vᵀ = 1 := mul_transpose_eq_one_of_rank_eq hV hr
  have hinj : Function.Injective (Vᵀ * Matrix.diagonal d⁻¹).mulVec := by
    intro x y hxy
    have hid : (Matrix.diagonal d * V) * (Vᵀ * Matrix.diagonal d⁻¹) = 1 := by
      calc (Matrix.diagonal d * V) * (Vᵀ * Matrix.diagonal d⁻¹)
          = Matrix.diagonal d * (V * Vᵀ) * Matrix.diagonal d⁻¹ := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal d * Matrix.diagonal d⁻¹ := by rw [hVVt, Matrix.mul_one]
        _ = 1 := by
            rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
            congr 1
            ext i
            exact mul_inv_cancel₀ (hd i)
    have h1 : (Matrix.diagonal d * V) *ᵥ ((Vᵀ * Matrix.diagonal d⁻¹) *ᵥ x) =
        (Matrix.diagonal d * V) *ᵥ ((Vᵀ * Matrix.diagonal d⁻¹) *ᵥ y) := by
      rw [hxy]
    simpa [Matrix.mulVec_mulVec, hid] using h1
  have hD : (Matrix.diagonal (fun k ↦ sigma k ^ 2)).PosDef :=
    Matrix.PosDef.diagonal fun k ↦ sq_pos_of_pos (hσ k)
  have hgram_pd : ((Vᵀ * Matrix.diagonal d⁻¹)ᵀ * Matrix.diagonal (fun k ↦ sigma k ^ 2) *
      (Vᵀ * Matrix.diagonal d⁻¹)).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hD.conjTranspose_mul_mul_same hinj
  exact hgram_pd.smul hα

/-- **Full-rank logdet equivalence** (Proposition F.1, `eq:DetDivFullRank`): when
`A.rank = Fintype.card p`, `0 < α`, and `∀ i, d i ≠ 0`,
`logdetPlusDiv (α • (A_d * A_dᵀ)) 1 = Matrix.logDetDiv (α • (A_dᵀ * A_d)) 1`. -/
theorem logdetPlusDiv_scaled_gram_eq_logDetDiv
    {q p : Type*} [Fintype q] [DecidableEq q] [Fintype p] [DecidableEq p]
    {A : Matrix q p ℝ} (hA : A.rank = Fintype.card p)
    {α : ℝ} (hα : 0 < α) {d : p → ℝ} (hd : ∀ i, d i ≠ 0) :
    logdetPlusDiv
        ((posSemidef_mul_transpose_self (A * Matrix.diagonal d⁻¹)).smul hα.le).isHermitian
        Matrix.isHermitian_one =
      Matrix.logDetDiv
        (α • ((A * Matrix.diagonal d⁻¹)ᵀ * (A * Matrix.diagonal d⁻¹))) 1 := by
  obtain ⟨U, sigma, V, hσ, hU, hV, hSVD⟩ := exists_compactSVD A
  have hpd := posDef_scaled_gram_of_rank_eq hσ hU hV hSVD hA hα hd
  rw [logdetPlusDiv_scaled_gram_comm A hα d]
  exact logdetPlusDiv_eq_logDetDiv_of_posDef hpd Matrix.PosDef.one

private theorem mul_sub_mul_log_min_iff {c r α : ℝ} (hc : 0 < c) (hr : 0 < r) (hα : 0 < α) :
    (∀ α' : ℝ, 0 < α' → c * α - r * Real.log α ≤ c * α' - r * Real.log α') ↔ α = r / c := by
  have hdiff (x : ℝ) (hx : 0 < x) :
      c * x - r * Real.log x - (r - r * Real.log (r / c)) =
        r * (c * x / r - 1 - Real.log (c * x / r)) := by
    rw [Real.log_div (mul_pos hc hx).ne' hr.ne', Real.log_mul hc.ne' hx.ne',
      Real.log_div hr.ne' hc.ne']
    field_simp [hr.ne']
    ring
  have hmin (x : ℝ) (hx : 0 < x) : r - r * Real.log (r / c) ≤ c * x - r * Real.log x := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos (mul_pos hc hx) hr)
    have hmul := mul_nonneg hr.le (sub_nonneg.mpr hlog)
    linarith [hdiff x hx]
  refine ⟨fun h ↦ ?_, fun h α' hα' ↦ ?_⟩
  · have hle := h (r / c) (div_pos hr hc)
    have hEq : c * (r / c) - r * Real.log (r / c) = r - r * Real.log (r / c) := by
      rw [mul_div_cancel₀ r hc.ne']
    rw [hEq] at hle
    have hnonpos : r * (c * α / r - 1 - Real.log (c * α / r)) ≤ 0 := by
      linarith [hdiff α hα]
    by_cases h1 : c * α / r = 1
    · rw [div_eq_iff hr.ne', one_mul, mul_comm] at h1
      exact eq_div_of_mul_eq hc.ne' h1
    · have hlt := Real.log_lt_sub_one_of_pos (div_pos (mul_pos hc hα) hr) h1
      have hpos : 0 < r * (c * α / r - 1 - Real.log (c * α / r)) :=
        mul_pos hr (sub_pos.mpr hlt)
      exact False.elim (lt_irrefl (0 : ℝ) (lt_of_lt_of_le hpos hnonpos))
  · rw [h, mul_div_cancel₀ r hc.ne']
    exact hmin α' hα'

private theorem sum_diag_gram_eq
    {q p : Type*} [Fintype q] [Fintype p] {r : ℕ}
    {A : Matrix q p ℝ} {U : Matrix q (Fin r) ℝ} {sigma : Fin r → ℝ} {V : Matrix p (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hSVD : A = U * Matrix.diagonal sigma * Vᵀ) (d' : p → ℝ) :
    (∑ i : p, d' i * (Aᵀ * A) i i) =
      ∑ k : Fin r, sigma k ^ 2 * ∑ i : p, d' i * V i k ^ 2 := by
  have hAtA := gram_eq_of_compactSVD hU hSVD
  have hentry (i : p) : (Aᵀ * A) i i = ∑ k : Fin r, sigma k ^ 2 * V i k ^ 2 := by
    rw [hAtA, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.transpose_apply]
    ring
  simp_rw [hentry, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private theorem sum_diag_gram_pos
    {q p : Type*} [Fintype q] [Fintype p] {r : ℕ}
    {A : Matrix q p ℝ} {U : Matrix q (Fin r) ℝ} {sigma : Fin r → ℝ} {V : Matrix p (Fin r) ℝ}
    (hσ : ∀ k, 0 < sigma k) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hSVD : A = U * Matrix.diagonal sigma * Vᵀ) (hr_pos : 0 < r)
    {d' : p → ℝ} (hd' : ∀ i, 0 < d' i) :
    0 < ∑ i : p, d' i * (Aᵀ * A) i i := by
  rw [sum_diag_gram_eq hU hSVD d']
  have hterm_pos (k : Fin r) : 0 < sigma k ^ 2 * ∑ i : p, d' i * V i k ^ 2 := by
    have hVkk : ∑ i : p, V i k ^ 2 = 1 := by
      have h1 := congrFun (congrFun hV k) k
      rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
      simpa [sq] using h1
    obtain ⟨i₀, _, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hVkk]; exact one_ne_zero)
    have hsum_pos : 0 < ∑ i : p, d' i * V i k ^ 2 :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (hd' i).le (sq_nonneg _))
        ⟨i₀, Finset.mem_univ i₀, mul_pos (hd' i₀) (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hi₀))⟩
    exact mul_pos (sq_pos_of_pos (hσ k)) hsum_pos
  exact Finset.sum_pos' (fun k _ ↦ (hterm_pos k).le)
    ⟨⟨0, hr_pos⟩, Finset.mem_univ _, hterm_pos ⟨0, hr_pos⟩⟩

/-- **Inner minimization over `α > 0`** (Proposition F.1, `eq:MinAlphaOnly`): for fixed `d` with
`∀ i, 0 < d i` and `0 < r`, `α* := r / (∑ i, (d i)⁻¹ ^ 2 * (Aᵀ * A) i i)` minimizes
`logdetPlusDiv (α • (A_d * A_dᵀ)) 1` over `α > 0`, with minimum value
`-r * log r + r * log (∑ i, (d i)⁻¹ ^ 2 * (Aᵀ * A) i i) - log (∏ k, sigma k ^ 2) -
log det(Vᵀ diag(d⁻¹ ^ 2) V)`. -/
theorem logdetPlusDiv_scaled_gram_min_alpha
    {q p : Type*} [Fintype q] [DecidableEq q] [Fintype p] [DecidableEq p] {r : ℕ}
    {A : Matrix q p ℝ} {U : Matrix q (Fin r) ℝ} {sigma : Fin r → ℝ} {V : Matrix p (Fin r) ℝ}
    (hσ : ∀ k, 0 < sigma k) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hSVD : A = U * Matrix.diagonal sigma * Vᵀ) (hr_pos : 0 < r)
    {d : p → ℝ} (hd : ∀ i, 0 < d i) :
    let c := ∑ i : p, (d i)⁻¹ ^ 2 * (Aᵀ * A) i i
    let αStar := (r : ℝ) / c
    ∃ hαStar : 0 < αStar,
      logdetPlusDiv
          ((posSemidef_mul_transpose_self (A * Matrix.diagonal d⁻¹)).smul hαStar.le).isHermitian
          Matrix.isHermitian_one =
        -(r : ℝ) * Real.log (r : ℝ) + (r : ℝ) * Real.log c -
          Real.log (∏ k, sigma k ^ 2) -
          Real.log (Vᵀ * Matrix.diagonal (fun i ↦ (d i)⁻¹ ^ 2) * V).det ∧
      ∀ (α : ℝ) (hα : 0 < α),
        logdetPlusDiv
            ((posSemidef_mul_transpose_self (A * Matrix.diagonal d⁻¹)).smul hαStar.le).isHermitian
            Matrix.isHermitian_one ≤
          logdetPlusDiv
            ((posSemidef_mul_transpose_self (A * Matrix.diagonal d⁻¹)).smul hα.le).isHermitian
            Matrix.isHermitian_one := by
  intro c αStar
  have hc_pos : 0 < c :=
    sum_diag_gram_pos hσ hU hV hSVD hr_pos fun i ↦ sq_pos_of_pos (inv_pos.mpr (hd i))
  have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hαStar : 0 < αStar := div_pos hrR hc_pos
  refine ⟨hαStar, ?_, fun α hα ↦ ?_⟩
  · rw [logdetPlusDiv_scaled_gram_eq hσ hU hV hSVD hαStar fun i ↦ (hd i).ne']
    dsimp only [αStar, c]
    rw [div_mul_cancel₀ _ hc_pos.ne', Real.log_div hrR.ne' hc_pos.ne']
    ring
  · rw [logdetPlusDiv_scaled_gram_eq hσ hU hV hSVD hαStar fun i ↦ (hd i).ne',
      logdetPlusDiv_scaled_gram_eq hσ hU hV hSVD hα fun i ↦ (hd i).ne']
    have hmin : c * αStar - (r : ℝ) * Real.log αStar ≤ c * α - (r : ℝ) * Real.log α :=
      (mul_sub_mul_log_min_iff hc_pos hrR hαStar).mpr rfl α hα
    dsimp only [αStar, c] at hmin ⊢
    linarith

/-- **General spectral/SVD optimization reduction** (Remark F.2 / Proposition F.1):
for any compact SVD `A = U * diagonal sigma * Vᵀ` with `0 < r` and any `S : Set (p → ℝ)` of
strictly positive vectors closed under `d ↦ fun i ↦ (d i)⁻¹ ^ 2`, `(α, d)` minimizes
`logdetPlusDiv (α • (A_d * A_dᵀ)) 1` over `α > 0, d ∈ S` if and only if
`d' := fun i ↦ (d i)⁻¹ ^ 2` minimizes `r * log(∑ i, d' i (Aᵀ A) i i) - log det(Vᵀ diag(d') V)`
over `d' ∈ S` and `α = r / (∑ i, (d i)⁻¹ ^ 2 (Aᵀ A) i i)`. -/
theorem min_logdetPlusDiv_iff_min_reduced
    {q p : Type*} [Fintype q] [DecidableEq q] [Fintype p] [DecidableEq p] {r : ℕ}
    {A : Matrix q p ℝ} {U : Matrix q (Fin r) ℝ} {sigma : Fin r → ℝ} {V : Matrix p (Fin r) ℝ}
    (hσ : ∀ k, 0 < sigma k) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hSVD : A = U * Matrix.diagonal sigma * Vᵀ) (hr_pos : 0 < r)
    {S : Set (p → ℝ)} (hS_pos : ∀ d ∈ S, ∀ i, 0 < d i)
    (hS_inv : ∀ d : p → ℝ, (∀ i, 0 < d i) → (d ∈ S ↔ (fun i ↦ (d i)⁻¹ ^ 2) ∈ S))
    {α : ℝ} (hα : 0 < α) {d : p → ℝ} (hd : d ∈ S) :
    (∀ (α' : ℝ) (hα' : 0 < α') (d₁ : p → ℝ), d₁ ∈ S →
        logdetPlusDiv
            ((posSemidef_mul_transpose_self (A * Matrix.diagonal d⁻¹)).smul hα.le).isHermitian
            Matrix.isHermitian_one ≤
          logdetPlusDiv
            ((posSemidef_mul_transpose_self (A * Matrix.diagonal d₁⁻¹)).smul hα'.le).isHermitian
            Matrix.isHermitian_one) ↔
      (∀ d' ∈ S,
        (r : ℝ) * Real.log (∑ i, (d i)⁻¹ ^ 2 * (Aᵀ * A) i i) -
          Real.log (Vᵀ * Matrix.diagonal (fun i ↦ (d i)⁻¹ ^ 2) * V).det ≤
        (r : ℝ) * Real.log (∑ i, d' i * (Aᵀ * A) i i) -
          Real.log (Vᵀ * Matrix.diagonal d' * V).det) ∧
      α = (r : ℝ) / (∑ i, (d i)⁻¹ ^ 2 * (Aᵀ * A) i i) := by
  let c : (p → ℝ) → ℝ := fun d' ↦ ∑ i : p, d' i * (Aᵀ * A) i i
  let L : (p → ℝ) → ℝ := fun d' ↦ Real.log (Vᵀ * Matrix.diagonal d' * V).det
  let φ : (p → ℝ) → (p → ℝ) := fun d₁ i ↦ (d₁ i)⁻¹ ^ 2
  let ψ : (p → ℝ) → (p → ℝ) := fun d' i ↦ (Real.sqrt (d' i))⁻¹
  have hφ_mem : ∀ d₁ ∈ S, φ d₁ ∈ S :=
    fun d₁ hd₁ ↦ (hS_inv d₁ (hS_pos d₁ hd₁)).mp hd₁
  have hψ_pos : ∀ d' ∈ S, ∀ i, 0 < ψ d' i :=
    fun d' hd' i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hS_pos d' hd' i))
  have hφψ : ∀ d' ∈ S, φ (ψ d') = d' := by
    intro d' hd'
    ext i
    simp only [φ, ψ, inv_inv]
    exact Real.sq_sqrt (hS_pos d' hd' i).le
  have hψ_mem : ∀ d' ∈ S, ψ d' ∈ S := by
    intro d' hd'
    rw [hS_inv (ψ d') (hψ_pos d' hd')]
    change φ (ψ d') ∈ S
    rw [hφψ d' hd']
    exact hd'
  have hc_pos : ∀ d' ∈ S, 0 < c d' :=
    fun d' hd' ↦ sum_diag_gram_pos hσ hU hV hSVD hr_pos (hS_pos d' hd')
  have hrR : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  have hobj (α' : ℝ) (hα' : 0 < α') (d₁ : p → ℝ) (hd₁ : d₁ ∈ S) :
      logdetPlusDiv
          ((posSemidef_mul_transpose_self (A * Matrix.diagonal d₁⁻¹)).smul hα'.le).isHermitian
          Matrix.isHermitian_one =
        (c (φ d₁) * α' - (r : ℝ) * Real.log α') - L (φ d₁) -
          Real.log (∏ k, sigma k ^ 2) - (r : ℝ) := by
    rw [logdetPlusDiv_scaled_gram_eq hσ hU hV hSVD hα' fun i ↦ (hS_pos d₁ hd₁ i).ne']
    change α' * c (φ d₁) - (r : ℝ) * Real.log α' - Real.log (∏ k, sigma k ^ 2) -
        L (φ d₁) - (r : ℝ) = _
    ring
  have hopt_val (d₁ : p → ℝ) (hd₁ : d₁ ∈ S) :
      c (φ d₁) * ((r : ℝ) / c (φ d₁)) - (r : ℝ) * Real.log ((r : ℝ) / c (φ d₁)) - L (φ d₁) =
        ((r : ℝ) * Real.log (c (φ d₁)) - L (φ d₁)) +
          ((r : ℝ) - (r : ℝ) * Real.log (r : ℝ)) := by
    have hc1 : 0 < c (φ d₁) := hc_pos (φ d₁) (hφ_mem d₁ hd₁)
    rw [mul_div_cancel₀ _ hc1.ne', Real.log_div hrR.ne' hc1.ne']
    ring
  constructor
  · intro hmin
    have hα_min : ∀ α' : ℝ, 0 < α' → c (φ d) * α - (r : ℝ) * Real.log α ≤
        c (φ d) * α' - (r : ℝ) * Real.log α' := by
      intro α' hα'
      have h := hmin α' hα' d hd
      rw [hobj α hα d hd, hobj α' hα' d hd] at h
      linarith
    have hα_eq : α = (r : ℝ) / c (φ d) :=
      (mul_sub_mul_log_min_iff (hc_pos (φ d) (hφ_mem d hd)) hrR hα).mp hα_min
    refine ⟨fun d' hd' ↦ ?_, hα_eq⟩
    let d₁ := ψ d'
    have hd₁ : d₁ ∈ S := hψ_mem d' hd'
    have hφd₁ : φ d₁ = d' := hφψ d' hd'
    have hα₁ : 0 < (r : ℝ) / c (φ d₁) := div_pos hrR (hc_pos (φ d₁) (hφ_mem d₁ hd₁))
    have h := hmin ((r : ℝ) / c (φ d₁)) hα₁ d₁ hd₁
    rw [hobj α hα d hd, hobj ((r : ℝ) / c (φ d₁)) hα₁ d₁ hd₁, hα_eq] at h
    have h' : c (φ d) * ((r : ℝ) / c (φ d)) - (r : ℝ) * Real.log ((r : ℝ) / c (φ d)) -
        L (φ d) ≤
        c (φ d₁) * ((r : ℝ) / c (φ d₁)) - (r : ℝ) * Real.log ((r : ℝ) / c (φ d₁)) -
        L (φ d₁) := by
      linarith
    rw [hopt_val d hd, hopt_val d₁ hd₁, hφd₁] at h'
    linarith
  · rintro ⟨hmin, hα_eq⟩ α' hα' d₁ hd₁
    rw [hobj α hα d hd, hobj α' hα' d₁ hd₁, hα_eq]
    have h1 : c (φ d₁) * ((r : ℝ) / c (φ d₁)) - (r : ℝ) * Real.log ((r : ℝ) / c (φ d₁)) ≤
        c (φ d₁) * α' - (r : ℝ) * Real.log α' :=
      (mul_sub_mul_log_min_iff (hc_pos (φ d₁) (hφ_mem d₁ hd₁)) hrR
        (div_pos hrR (hc_pos (φ d₁) (hφ_mem d₁ hd₁)))).mpr rfl α' hα'
    have h2 : (r : ℝ) * Real.log (c (φ d)) - L (φ d) ≤
        (r : ℝ) * Real.log (c (φ d₁)) - L (φ d₁) :=
      hmin (φ d₁) (hφ_mem d₁ hd₁)
    have h3 : c (φ d) * ((r : ℝ) / c (φ d)) - (r : ℝ) * Real.log ((r : ℝ) / c (φ d)) -
        L (φ d) ≤
        c (φ d₁) * ((r : ℝ) / c (φ d₁)) - (r : ℝ) * Real.log ((r : ℝ) / c (φ d₁)) -
        L (φ d₁) := by
      rw [hopt_val d hd, hopt_val d₁ hd₁]
      linarith
    linarith

/-- **Full-rank optimization equivalence in Proposition F.1** (`eq:almostfinal`):
when `r = Fintype.card p` and `Nonempty p`, `(α, d)` minimizes
`Matrix.logDetDiv (α • (A_dᵀ * A_d)) 1` over `α > 0, d ∈ S` if and only if
`d' := fun i ↦ (d i)⁻¹ ^ 2` minimizes `p * log(∑ i, d' i (Aᵀ A) i i) - ∑ i, log(d' i)`
over `d' ∈ S` and `α = p / (∑ i, (d i)⁻¹ ^ 2 (Aᵀ A) i i)`. -/
theorem min_logDetDiv_iff_min_reduced
    {q p : Type*} [Fintype q] [Fintype p] [DecidableEq p] [Nonempty p] {r : ℕ}
    {A : Matrix q p ℝ} {U : Matrix q (Fin r) ℝ} {sigma : Fin r → ℝ} {V : Matrix p (Fin r) ℝ}
    (hσ : ∀ k, 0 < sigma k) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hSVD : A = U * Matrix.diagonal sigma * Vᵀ) (hr : r = Fintype.card p)
    {S : Set (p → ℝ)} (hS_pos : ∀ d ∈ S, ∀ i, 0 < d i)
    (hS_inv : ∀ d : p → ℝ, (∀ i, 0 < d i) → (d ∈ S ↔ (fun i ↦ (d i)⁻¹ ^ 2) ∈ S))
    {α : ℝ} (hα : 0 < α) {d : p → ℝ} (hd : d ∈ S) :
    (∀ α' : ℝ, 0 < α' → ∀ d₁ ∈ S,
        Matrix.logDetDiv (α • ((A * Matrix.diagonal d⁻¹)ᵀ * (A * Matrix.diagonal d⁻¹))) 1 ≤
          Matrix.logDetDiv
            (α' • ((A * Matrix.diagonal d₁⁻¹)ᵀ * (A * Matrix.diagonal d₁⁻¹))) 1) ↔
      (∀ d' ∈ S,
        (Fintype.card p : ℝ) * Real.log (∑ i, (d i)⁻¹ ^ 2 * (Aᵀ * A) i i) -
          ∑ i, Real.log ((d i)⁻¹ ^ 2) ≤
        (Fintype.card p : ℝ) * Real.log (∑ i, d' i * (Aᵀ * A) i i) -
          ∑ i, Real.log (d' i)) ∧
      α = (Fintype.card p : ℝ) / (∑ i, (d i)⁻¹ ^ 2 * (Aᵀ * A) i i) := by
  classical
  subst hr
  have hr_pos : 0 < Fintype.card p := Fintype.card_pos
  have hA_rank : A.rank = Fintype.card p := rank_eq_of_compactSVD hσ hU hV hSVD
  have hLHS (α' : ℝ) (hα' : 0 < α') (d₁ : p → ℝ) (hd₁ : d₁ ∈ S) :
      Matrix.logDetDiv (α' • ((A * Matrix.diagonal d₁⁻¹)ᵀ * (A * Matrix.diagonal d₁⁻¹))) 1 =
        logdetPlusDiv
          ((posSemidef_mul_transpose_self (A * Matrix.diagonal d₁⁻¹)).smul hα'.le).isHermitian
          Matrix.isHermitian_one :=
    (logdetPlusDiv_scaled_gram_eq_logDetDiv hA_rank hα' fun i ↦ (hS_pos d₁ hd₁ i).ne').symm
  have hRHS (d' : p → ℝ) (hd' : d' ∈ S) :
      Real.log (Vᵀ * Matrix.diagonal d' * V).det = ∑ i : p, Real.log (d' i) := by
    rw [det_transpose_mul_diagonal_mul_of_rank_eq hV rfl d',
      Real.log_prod fun i _ ↦ (hS_pos d' hd' i).ne']
  have hd_inv_mem : (fun i ↦ (d i)⁻¹ ^ 2) ∈ S := (hS_inv d (hS_pos d hd)).mp hd
  have hiff := min_logdetPlusDiv_iff_min_reduced hσ hU hV hSVD hr_pos hS_pos hS_inv hα hd
  have hiff2 :
      (∀ (α' : ℝ) (hα' : 0 < α') (d₁ : p → ℝ), d₁ ∈ S →
          logdetPlusDiv
              ((posSemidef_mul_transpose_self (A * Matrix.diagonal d⁻¹)).smul hα.le).isHermitian
              Matrix.isHermitian_one ≤
            logdetPlusDiv
              ((posSemidef_mul_transpose_self (A * Matrix.diagonal d₁⁻¹)).smul hα'.le).isHermitian
              Matrix.isHermitian_one) ↔
        (∀ d' ∈ S,
          (Fintype.card p : ℝ) * Real.log (∑ i, (d i)⁻¹ ^ 2 * (Aᵀ * A) i i) -
            ∑ i, Real.log ((d i)⁻¹ ^ 2) ≤
          (Fintype.card p : ℝ) * Real.log (∑ i, d' i * (Aᵀ * A) i i) -
            ∑ i, Real.log (d' i)) ∧
        α = (Fintype.card p : ℝ) / (∑ i, (d i)⁻¹ ^ 2 * (Aᵀ * A) i i) := by
    refine Iff.trans hiff (Iff.and ?_ Iff.rfl)
    rw [hRHS _ hd_inv_mem]
    exact forall₂_congr fun d' hd' ↦ by rw [hRHS d' hd']
  refine Iff.trans ⟨fun h α' hα' d₁ hd₁ ↦ ?_, fun h α' hα' d₁ hd₁ ↦ ?_⟩ hiff2
  · rw [← hLHS α hα d hd, ← hLHS α' hα' d₁ hd₁]
    exact h α' hα' d₁ hd₁
  · rw [hLHS α hα d hd, hLHS α' hα' d₁ hd₁]
    exact h α' hα' d₁ hd₁

/-- **Reconstruction of `(α, d)` from a reduced minimizer** (Proposition F.1,
`prop:equiv_convex_problem`): if `r = Fintype.card p`, `Nonempty p`, and `d' ∈ S` minimizes
`p * log(∑ i, d' i (Aᵀ A) i i) - ∑ i, log(d' i)` over `S`, then `d := fun i ↦ (√(d' i))⁻¹` and
`α := p / (∑ i, (d i)⁻¹ ^ 2 * (Aᵀ * A) i i)` belong to `S` and `(0, ∞)` and minimize
`Matrix.logDetDiv (α • (A_dᵀ * A_d)) 1`. -/
theorem minimizer_of_reduced_minimizer
    {q p : Type*} [Fintype q] [Fintype p] [DecidableEq p] [Nonempty p] {r : ℕ}
    {A : Matrix q p ℝ} {U : Matrix q (Fin r) ℝ} {sigma : Fin r → ℝ} {V : Matrix p (Fin r) ℝ}
    (hσ : ∀ k, 0 < sigma k) (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1)
    (hSVD : A = U * Matrix.diagonal sigma * Vᵀ) (hr : r = Fintype.card p)
    {S : Set (p → ℝ)} (hS_pos : ∀ d ∈ S, ∀ i, 0 < d i)
    (hS_inv : ∀ d : p → ℝ, (∀ i, 0 < d i) → (d ∈ S ↔ (fun i ↦ (d i)⁻¹ ^ 2) ∈ S))
    {d' : p → ℝ} (hd' : d' ∈ S)
    (hmin : ∀ d'' ∈ S,
      (Fintype.card p : ℝ) * Real.log (∑ i, d' i * (Aᵀ * A) i i) - ∑ i, Real.log (d' i) ≤
      (Fintype.card p : ℝ) * Real.log (∑ i, d'' i * (Aᵀ * A) i i) - ∑ i, Real.log (d'' i)) :
    let d : p → ℝ := fun i ↦ (Real.sqrt (d' i))⁻¹
    let α : ℝ := (Fintype.card p : ℝ) / (∑ i, (d i)⁻¹ ^ 2 * (Aᵀ * A) i i)
    d ∈ S ∧ 0 < α ∧
      ∀ α' : ℝ, 0 < α' → ∀ d₁ ∈ S,
        Matrix.logDetDiv (α • ((A * Matrix.diagonal d⁻¹)ᵀ * (A * Matrix.diagonal d⁻¹))) 1 ≤
          Matrix.logDetDiv
            (α' • ((A * Matrix.diagonal d₁⁻¹)ᵀ * (A * Matrix.diagonal d₁⁻¹))) 1 := by
  intro d α
  have hd_pos : ∀ i, 0 < d i := fun i ↦ inv_pos.mpr (Real.sqrt_pos.mpr (hS_pos d' hd' i))
  have hd_sq : (fun i ↦ (d i)⁻¹ ^ 2) = d' := by
    ext i
    simp only [d, inv_inv]
    exact Real.sq_sqrt (hS_pos d' hd' i).le
  have hd_mem : d ∈ S := by
    rw [hS_inv d hd_pos, hd_sq]
    exact hd'
  have hc_pos : 0 < ∑ i : p, (d i)⁻¹ ^ 2 * (Aᵀ * A) i i :=
    sum_diag_gram_pos hσ hU hV hSVD (hr ▸ Fintype.card_pos)
      fun i ↦ sq_pos_of_pos (inv_pos.mpr (hd_pos i))
  have hα : 0 < α := div_pos (Nat.cast_pos.mpr Fintype.card_pos) hc_pos
  refine ⟨hd_mem, hα, ?_⟩
  rw [min_logDetDiv_iff_min_reduced hσ hU hV hSVD hr hS_pos hS_inv hα hd_mem]
  have hd_sq_i : ∀ i : p, (d i)⁻¹ ^ 2 = d' i := fun i ↦ congrFun hd_sq i
  refine ⟨fun d'' hd'' ↦ ?_, rfl⟩
  simp_rw [hd_sq_i]
  exact hmin d'' hd''

end Papers.arxiv_2602_19799
