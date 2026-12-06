module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sriram Nagaraj, "Joint Lyapunov
   Certificates for K-Agent Generative AI Governance: Stochastic Stability, Emergent Ensemble
   Risk, and Zero-Knowledge Governance Attestation", arXiv:2608.09087v1,
   https://arxiv.org/abs/2608.09087. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.Analysis.Matrix.Normal

/-!
# Admissible Interaction Matrices and Spectral Coupling Thresholds

This module formalizes admissible `K`-agent interaction matrices, symmetric-part numerical range
bounds, complex characteristic spectra, Perron consensus and Gershgorin spectral-radius bounds,
coupling stability thresholds `gammaCert` and `gammaStar`, and explicit finite-dimensional
spectral counterexample matrices for `arXiv:2608.09087v1` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_09087

open scoped BigOperators Matrix InnerProductSpace ComplexConjugate

/-! ### Admissible Adjacency Matrices and Symmetric Part -/

/-- An interaction matrix `A ∈ ℝ^{K × K}` is admissible if its entries are nonnegative, its
diagonal vanishes, and each row sums to `1`. -/
@[nolint defsWithUnderscore]
def IsAdmissibleAdjacency {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) : Prop :=
  (∀ k j : Fin K, 0 ≤ A k j) ∧ (∀ k : Fin K, A k k = 0) ∧ (∀ k : Fin K, ∑ j : Fin K, A k j = 1)

/-- Definitional expansion of `IsAdmissibleAdjacency`. -/
theorem isAdmissibleAdjacency_def {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    IsAdmissibleAdjacency A = ((∀ k j : Fin K, 0 ≤ A k j) ∧
      (∀ k : Fin K, A k k = 0) ∧ (∀ k : Fin K, ∑ j : Fin K, A k j = 1)) := by rfl

/-- Characterization of `IsAdmissibleAdjacency` by nonnegativity, zero diagonal, and unit row
sums. -/
theorem isAdmissibleAdjacency_iff {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ} :
    IsAdmissibleAdjacency A ↔ (∀ k j : Fin K, 0 ≤ A k j) ∧
      (∀ k : Fin K, A k k = 0) ∧ (∀ k : Fin K, ∑ j : Fin K, A k j = 1) := Iff.rfl

/-- Entries of an admissible adjacency matrix are nonnegative. -/
theorem IsAdmissibleAdjacency.nonneg {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) (k j : Fin K) : 0 ≤ A k j := hA.1 k j

/-- Diagonal entries of an admissible adjacency matrix vanish. -/
theorem IsAdmissibleAdjacency.diag_eq_zero {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) (k : Fin K) : A k k = 0 := hA.2.1 k

/-- Each row of an admissible adjacency matrix sums to `1`. -/
theorem IsAdmissibleAdjacency.row_sum_eq_one {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) (k : Fin K) : ∑ j : Fin K, A k j = 1 := hA.2.2 k

/-- Every admissible adjacency matrix belongs to the convex set of row-stochastic matrices. -/
theorem IsAdmissibleAdjacency.mem_rowStochastic {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) : A ∈ Matrix.rowStochastic ℝ (Fin K) :=
  Matrix.mem_rowStochastic_iff_sum.mpr ⟨hA.nonneg, hA.row_sum_eq_one⟩

/-- Every admissible adjacency matrix fixes the all-ones consensus vector. -/
theorem IsAdmissibleAdjacency.mulVec_ones {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) : A *ᵥ 1 = 1 :=
  Matrix.one_vecMul_of_mem_rowStochastic hA.mem_rowStochastic

/-- The trace of an admissible adjacency matrix vanishes. -/
theorem IsAdmissibleAdjacency.trace_eq_zero {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) : A.trace = 0 := by
  simp [Matrix.trace, Matrix.diag, hA.diag_eq_zero]

/-- The symmetric part `(1 / 2) • (A + Aᵀ)` of a square real matrix `A`. -/
@[nolint defsWithUnderscore]
noncomputable def symPart {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  (1 / 2 : ℝ) • (A + Aᵀ)

/-- Definitional expansion of `symPart`. -/
theorem symPart_def {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    symPart A = (1 / 2 : ℝ) • (A + Aᵀ) := by rfl

/-- Entrywise formula for `symPart A`. -/
@[simp]
theorem symPart_apply {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (k j : Fin K) :
    symPart A k j = (1 / 2 : ℝ) * (A k j + A j k) := by simp [symPart]

/-- The symmetric part `symPart A` is symmetric. -/
theorem isSymm_symPart {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) : (symPart A).IsSymm := by
  ext k j; simp [symPart_apply, add_comm]

/-- The symmetric part `symPart A` is Hermitian. -/
theorem isHermitian_symPart {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    (symPart A).IsHermitian := by
  ext k j; simp [Matrix.conjTranspose_apply, symPart_apply, add_comm]

/-- A symmetric matrix equals its symmetric part. -/
theorem symPart_eq_self_of_isSymm {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ} (hA : A.IsSymm) :
    symPart A = A := by
  ext k j
  have hkj : A j k = A k j := by simpa [Matrix.transpose_apply] using congr_fun₂ hA.eq k j
  rw [symPart_apply, hkj]; ring

/-- Taking the symmetric part preserves the matrix trace. -/
theorem trace_symPart {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    (symPart A).trace = A.trace := by
  simp [symPart_def, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_transpose]; ring

/-- The real quadratic form associated with `symPart A` coincides with that of `A`. -/
theorem dotProduct_mulVec_symPart {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (v : Fin K → ℝ) :
    v ⬝ᵥ symPart A *ᵥ v = v ⬝ᵥ A *ᵥ v := by
  have hT : v ⬝ᵥ Aᵀ *ᵥ v = v ⬝ᵥ A *ᵥ v := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [symPart_def, Matrix.smul_mulVec, Matrix.add_mulVec, dotProduct_smul, dotProduct_add,
    smul_eq_mul, hT]
  ring

private lemma inner_toEuclideanLin_eq_dotProduct {K : ℕ} (M : Matrix (Fin K) (Fin K) ℝ)
    (v : EuclideanSpace ℝ (Fin K)) : ⟪v, M.toEuclideanLin v⟫_ℝ = v.ofLp ⬝ᵥ M *ᵥ v.ofLp := by
  rw [PiLp.inner_apply]; simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

private lemma norm_sq_eq_dotProduct {K : ℕ} (v : EuclideanSpace ℝ (Fin K)) :
    ‖v‖ ^ 2 = v.ofLp ⬝ᵥ v.ofLp := by
  rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]; simp [dotProduct, sq]

/-- The Euclidean quadratic form of `symPart A` coincides with that of `A`. -/
theorem inner_toEuclideanLin_symPart {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ)
    (v : EuclideanSpace ℝ (Fin K)) :
    ⟪v, (symPart A).toEuclideanLin v⟫_ℝ = ⟪v, A.toEuclideanLin v⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct, inner_toEuclideanLin_eq_dotProduct,
    dotProduct_mulVec_symPart]

/-! ### Smallest Symmetric Eigenvalue `minSymEigenvalue` -/

/-- Smallest eigenvalue of `symPart A` when `0 < K`, and `0` when `K = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def minSymEigenvalue {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  if hK : 0 < K then
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩) (isHermitian_symPart A).eigenvalues
  else 0

/-- Definitional expansion of `minSymEigenvalue`. -/
theorem minSymEigenvalue_def {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    minSymEigenvalue A = if hK : 0 < K then
      Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
        (isHermitian_symPart A).eigenvalues else 0 := by rfl

/-- Expression for `minSymEigenvalue A` as the infimum of eigenvalues of `symPart A`. -/
theorem minSymEigenvalue_eq_inf' {K : ℕ} (hK : 0 < K) (A : Matrix (Fin K) (Fin K) ℝ) :
    minSymEigenvalue A = Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩)
      (isHermitian_symPart A).eigenvalues := by simp [minSymEigenvalue_def, hK]

/-- Every eigenvalue of `symPart A` is bounded below by `minSymEigenvalue A`. -/
theorem minSymEigenvalue_le_eigenvalues {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (i : Fin K) :
    minSymEigenvalue A ≤ (isHermitian_symPart A).eigenvalues i := by
  rw [minSymEigenvalue_eq_inf' i.pos]
  exact Finset.inf'_le (isHermitian_symPart A).eigenvalues (Finset.mem_univ i)

private lemma toEuclideanLin_eigenvectorBasis {K : ℕ} {M : Matrix (Fin K) (Fin K) ℝ}
    (hM : M.IsHermitian) (i : Fin K) :
    M.toEuclideanLin (hM.eigenvectorBasis i) = hM.eigenvalues i • hM.eigenvectorBasis i := by
  ext k; simpa [Matrix.toLpLin_apply] using congr_fun (hM.mulVec_eigenvectorBasis i) k

private lemma inner_sub_smul_norm_sq_eq_sum {K : ℕ} {M : Matrix (Fin K) (Fin K) ℝ}
    (hM : M.IsHermitian) (c : ℝ) (v : EuclideanSpace ℝ (Fin K)) :
    ⟪v, M.toEuclideanLin v⟫_ℝ - c * ‖v‖ ^ 2 =
      ∑ i : Fin K, (hM.eigenvalues i - c) * ⟪hM.eigenvectorBasis i, v⟫_ℝ ^ 2 := by
  let b := hM.eigenvectorBasis
  have hb_eig : ∀ i : Fin K, M.toEuclideanLin (b i) = hM.eigenvalues i • b i :=
    toEuclideanLin_eigenvectorBasis hM
  have hv : v = ∑ i : Fin K, ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
  rw [← real_inner_self_eq_norm_sq]
  conv_lhs => enter [1]; rw [hv]
  conv_lhs => enter [2, 2]; rw [hv]
  simp only [map_sum, map_smul, inner_sum, sum_inner, real_inner_smul_left, real_inner_smul_right,
    hb_eig, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i]
  · rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow]; ring
  · intro j _ hji; rw [b.orthonormal.2 hji]; ring
  · intro hi; exact False.elim (hi (Finset.mem_univ i))

/-- Rayleigh-quotient lower bound `minSymEigenvalue A * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ`. -/
theorem minSymEigenvalue_mul_norm_sq_le {K : ℕ} (_hK : 0 < K) (A : Matrix (Fin K) (Fin K) ℝ)
    (v : EuclideanSpace ℝ (Fin K)) :
    minSymEigenvalue A * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ := by
  rw [← inner_toEuclideanLin_symPart, ← sub_nonneg,
    inner_sub_smul_norm_sq_eq_sum (isHermitian_symPart A)]
  exact Finset.sum_nonneg fun i _ ↦
    mul_nonneg (sub_nonneg.mpr (minSymEigenvalue_le_eigenvalues A i)) (sq_nonneg _)

/-- Coordinate-vector Rayleigh lower bound `minSymEigenvalue A * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v`. -/
theorem minSymEigenvalue_mul_dotProduct_self_le {K : ℕ} (hK : 0 < K)
    (A : Matrix (Fin K) (Fin K) ℝ) (v : Fin K → ℝ) :
    minSymEigenvalue A * (v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v := by
  have h := minSymEigenvalue_mul_norm_sq_le hK A (WithLp.toLp 2 v)
  rwa [inner_toEuclideanLin_eq_dotProduct, norm_sq_eq_dotProduct] at h

/-- Existence of a unit eigenvector of `symPart A` attaining `minSymEigenvalue A`. -/
theorem exists_unit_eigenvector_minSymEigenvalue {K : ℕ} (hK : 0 < K)
    (A : Matrix (Fin K) (Fin K) ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin K),
      ‖v‖ = 1 ∧ (symPart A).toEuclideanLin v = minSymEigenvalue A • v := by
  have hne : (Finset.univ : Finset (Fin K)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hK⟩⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hne (isHermitian_symPart A).eigenvalues
  refine ⟨(isHermitian_symPart A).eigenvectorBasis i,
    (isHermitian_symPart A).eigenvectorBasis.orthonormal.1 i, ?_⟩
  rw [toEuclideanLin_eigenvectorBasis, ← hi, ← minSymEigenvalue_eq_inf' hK A]

/-- Variational characterization of lower bounds on `minSymEigenvalue A`. -/
theorem le_minSymEigenvalue_iff {K : ℕ} (hK : 0 < K) {A : Matrix (Fin K) (Fin K) ℝ} {c : ℝ} :
    c ≤ minSymEigenvalue A ↔
      ∀ v : EuclideanSpace ℝ (Fin K), c * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫_ℝ := by
  refine ⟨fun hc v ↦ (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans
    (minSymEigenvalue_mul_norm_sq_le hK A v), fun h ↦ ?_⟩
  obtain ⟨v, hv_norm, hv_eig⟩ := exists_unit_eigenvector_minSymEigenvalue hK A
  have hv := h v
  rwa [← inner_toEuclideanLin_symPart, hv_eig, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one, mul_one] at hv

/-- Positive-definiteness characterization for `α_self • 1 + γ • symPart A` when `0 ≤ γ`. -/
theorem posDef_smul_one_add_smul_symPart_iff {K : ℕ} (hK : 0 < K) (α_self : ℝ) {γ : ℝ}
    (hγ : 0 ≤ γ) (A : Matrix (Fin K) (Fin K) ℝ) :
    (α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • symPart A).PosDef ↔
      0 < α_self + γ * minSymEigenvalue A := by
  let M := α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • symPart A
  have hM_herm : M.IsHermitian := by
    ext k j; simp [M, Matrix.one_apply, symPart_apply, add_comm, eq_comm]
  have hM_quad : ∀ x : Fin K → ℝ,
      star x ⬝ᵥ (M *ᵥ x) = α_self * (x ⬝ᵥ x) + γ * (x ⬝ᵥ symPart A *ᵥ x) := fun x ↦ by
    rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul,
      smul_eq_mul]
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpos⟩
    obtain ⟨v, hv_norm, hv_eig⟩ := exists_unit_eigenvector_minSymEigenvalue hK A
    have hv_dot : v.ofLp ⬝ᵥ v.ofLp = 1 := by rw [← norm_sq_eq_dotProduct, hv_norm, one_pow]
    have heig_lp : symPart A *ᵥ v.ofLp = minSymEigenvalue A • v.ofLp := by
      ext k; simpa [Matrix.toLpLin_apply] using congr_arg (fun w ↦ w.ofLp k) hv_eig
    have hval := hpos (x := v.ofLp) fun h0 ↦ by
      rw [h0, zero_dotProduct] at hv_dot; norm_num at hv_dot
    rwa [hM_quad, heig_lp, dotProduct_smul, smul_eq_mul, hv_dot, mul_one, mul_one] at hval
  · intro hα
    refine ⟨hM_herm, fun x hx ↦ ?_⟩
    obtain ⟨k, hk⟩ := Function.ne_iff.mp hx
    have hx_pos : 0 < x ⬝ᵥ x := Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j))
      ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
    have hray := minSymEigenvalue_mul_dotProduct_self_le hK A x
    rw [← dotProduct_mulVec_symPart] at hray; rw [hM_quad]
    exact lt_of_lt_of_le (mul_pos hα hx_pos) (by linarith [mul_le_mul_of_nonneg_left hray hγ])

/-! ### Complex Spectrum and Smallest-Real-Part Eigenvalue `minReEigenvalue` -/

private lemma charpoly_map_ne_zero {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    A.charpoly.map (algebraMap ℝ ℂ) ≠ 0 :=
  ((Matrix.charpoly_monic A).map (algebraMap ℝ ℂ)).ne_zero

private lemma mem_charpoly_complexRoots_iff {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ} {z : ℂ} :
    z ∈ (A.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset ↔
      Polynomial.aeval z A.charpoly = 0 := by
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (charpoly_map_ne_zero A),
    Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def]

/-- For `0 < K`, the complex root set of `A.charpoly` is nonempty. -/
theorem charpoly_complexRoots_nonempty {K : ℕ} (hK : 0 < K) (A : Matrix (Fin K) (Fin K) ℝ) :
    ((A.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset).Nonempty := by
  let r := (A.charpoly.map (algebraMap ℝ ℂ)).roots
  have hcard : r.card = K := by
    rw [IsAlgClosed.card_roots_map_eq_natDegree_from_simpleRing, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero (s := r)
    (fun h0 ↦ by rw [h0, Multiset.card_zero] at hcard; omega)
  exact ⟨z, Multiset.mem_toFinset.mpr hz⟩

/-- Minimum real part of the complex roots of `A.charpoly` when `0 < K`, and `0` when `K = 0`. -/
@[nolint defsWithUnderscore]
noncomputable def minReEigenvalue {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  if hK : 0 < K then ((A.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset).inf'
    (charpoly_complexRoots_nonempty hK A) Complex.re else 0

/-- Definitional expansion of `minReEigenvalue`. -/
theorem minReEigenvalue_def {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) :
    minReEigenvalue A = if hK : 0 < K then
      ((A.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset).inf'
        (charpoly_complexRoots_nonempty hK A) Complex.re else 0 := by rfl

/-- Expression for `minReEigenvalue A` as a finite infimum over complex characteristic roots. -/
theorem minReEigenvalue_eq_inf' {K : ℕ} (hK : 0 < K) (A : Matrix (Fin K) (Fin K) ℝ) :
    minReEigenvalue A = ((A.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset).inf'
      (charpoly_complexRoots_nonempty hK A) Complex.re := by simp [minReEigenvalue_def, hK]

/-- Every complex root `z` of `A.charpoly` has real part at least `minReEigenvalue A`. -/
theorem minReEigenvalue_le_re_of_aeval_charpoly_eq_zero {K : ℕ} (hK : 0 < K)
    {A : Matrix (Fin K) (Fin K) ℝ} {z : ℂ} (hz : Polynomial.aeval z A.charpoly = 0) :
    minReEigenvalue A ≤ z.re := by
  rw [minReEigenvalue_eq_inf' hK]
  exact Finset.inf'_le Complex.re (mem_charpoly_complexRoots_iff.mpr hz)

/-- Existence of a complex root of `A.charpoly` whose real part equals `minReEigenvalue A`. -/
theorem exists_aeval_charpoly_eq_zero_re_eq_minReEigenvalue {K : ℕ} (hK : 0 < K)
    (A : Matrix (Fin K) (Fin K) ℝ) :
    ∃ z : ℂ, Polynomial.aeval z A.charpoly = 0 ∧ z.re = minReEigenvalue A := by
  obtain ⟨z, hz, hmin⟩ :=
    Finset.exists_mem_eq_inf' (charpoly_complexRoots_nonempty hK A) Complex.re
  exact ⟨z, mem_charpoly_complexRoots_iff.mp hz, by rw [minReEigenvalue_eq_inf' hK, hmin]⟩

/-- Every complex characteristic root of `A` admits a nonzero complex right eigenvector. -/
theorem exists_right_eigenvector_of_aeval_charpoly_eq_zero {K : ℕ}
    {A : Matrix (Fin K) (Fin K) ℝ} {z : ℂ} (hz : Polynomial.aeval z A.charpoly = 0) :
    ∃ v : Fin K → ℂ, v ≠ 0 ∧ A.map (algebraMap ℝ ℂ) *ᵥ v = z • v := by
  let Aℂ := A.map (algebraMap ℝ ℂ)
  have hdet : (Matrix.scalar (Fin K) z - Aℂ).det = 0 := by
    rwa [← Matrix.eval_charpoly, Matrix.charpoly_map, Polynomial.eval_map, ← Polynomial.aeval_def]
  obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hsc : (Matrix.scalar (Fin K) z : Matrix (Fin K) (Fin K) ℂ) *ᵥ v = z • v := by ext k; simp
  rw [Matrix.sub_mulVec, hsc, sub_eq_zero] at hv0
  exact ⟨v, hv_ne, hv0.symm⟩

/-- Every complex characteristic root of `A` admits a nonzero complex left eigenvector. -/
theorem exists_left_eigenvector_of_aeval_charpoly_eq_zero {K : ℕ}
    {A : Matrix (Fin K) (Fin K) ℝ} {z : ℂ} (hz : Polynomial.aeval z A.charpoly = 0) :
    ∃ w : Fin K → ℂ, w ≠ 0 ∧ Aᵀ.map (algebraMap ℝ ℂ) *ᵥ w = z • w := by
  rw [← Matrix.charpoly_transpose A] at hz
  exact exists_right_eigenvector_of_aeval_charpoly_eq_zero hz

/-- Any eigenvalue admitting a nonzero complex right eigenvector is a root of `A.charpoly`. -/
theorem aeval_charpoly_eq_zero_of_mulVec_eq_smul {K : ℕ} {A : Matrix (Fin K) (Fin K) ℝ}
    {z : ℂ} {v : Fin K → ℂ} (hv : v ≠ 0) (heig : A.map (algebraMap ℝ ℂ) *ᵥ v = z • v) :
    Polynomial.aeval z A.charpoly = 0 := by
  let Aℂ := A.map (algebraMap ℝ ℂ)
  have h0 : (Matrix.scalar (Fin K) z - Aℂ) *ᵥ v = 0 := by
    rw [Matrix.sub_mulVec, show Aℂ *ᵥ v = z • v from heig]; ext k; simp
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, h0⟩

/-- Bendixson inequality: `minSymEigenvalue A` bounds `minReEigenvalue A` from below. -/
theorem minSymEigenvalue_le_minReEigenvalue {K : ℕ} (hK : 0 < K)
    (A : Matrix (Fin K) (Fin K) ℝ) : minSymEigenvalue A ≤ minReEigenvalue A := by
  obtain ⟨z, hz, hre⟩ := exists_aeval_charpoly_eq_zero_re_eq_minReEigenvalue hK A
  obtain ⟨v, hv_ne, heig⟩ := exists_right_eigenvector_of_aeval_charpoly_eq_zero hz
  let u : Fin K → ℝ := fun k ↦ (v k).re
  let w : Fin K → ℝ := fun k ↦ (v k).im
  have hpos : 0 < u ⬝ᵥ u + w ⬝ᵥ w := by
    obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hv_ne
    have hk_pos : 0 < u k₀ * u k₀ + w k₀ * w k₀ := by
      simpa [Complex.normSq_apply, u, w] using Complex.normSq_pos.mpr hk₀
    rw [show u ⬝ᵥ u + w ⬝ᵥ w = ∑ k : Fin K, (u k * u k + w k * w k) by
      simp [dotProduct, Finset.sum_add_distrib]]
    exact lt_of_lt_of_le hk_pos (Finset.single_le_sum
      (fun k _ ↦ add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (Finset.mem_univ k₀))
  have hlhs : (star v ⬝ᵥ (A.map (algebraMap ℝ ℂ) *ᵥ v)).re = z.re * (u ⬝ᵥ u + w ⬝ᵥ w) := by
    rw [heig, dotProduct_smul, smul_eq_mul]
    have hvv : star v ⬝ᵥ v = ((u ⬝ᵥ u + w ⬝ᵥ w : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum,
        Complex.ofReal_add, Complex.ofReal_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by apply Complex.ext <;> simp [u, w]; ring
    rw [hvv]; simp
  have hrhs : (star v ⬝ᵥ (A.map (algebraMap ℝ ℂ) *ᵥ v)).re = u ⬝ᵥ A *ᵥ u + w ⬝ᵥ A *ᵥ w := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, Matrix.map_apply,
      RCLike.algebraMap_eq_ofReal, Finset.mul_sum, Complex.re_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [u, w]
  rw [← hre]
  exact le_of_mul_le_mul_right (by linarith [minSymEigenvalue_mul_dotProduct_self_le hK A u,
    minSymEigenvalue_mul_dotProduct_self_le hK A w, hlhs, hrhs]) hpos

/-- For any normal real matrix `A`, `minSymEigenvalue A` equals `minReEigenvalue A`. -/
theorem minSymEigenvalue_eq_minReEigenvalue_of_normal {K : ℕ} (hK : 0 < K)
    {A : Matrix (Fin K) (Fin K) ℝ} (hnorm : A * Aᵀ = Aᵀ * A) :
    minSymEigenvalue A = minReEigenvalue A := by
  apply le_antisymm (minSymEigenvalue_le_minReEigenvalue hK A)
  let Aℂ : Matrix (Fin K) (Fin K) ℂ := A.map (algebraMap ℝ ℂ)
  have hnormalℂ : IsStarNormal Aℂ := ⟨by
    ext k j; simpa [Aℂ, Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congr_arg (algebraMap ℝ ℂ) (congr_fun₂ hnorm.symm k j)⟩
  obtain ⟨U, hU, d, hd⟩ := Matrix.exists_mem_unitaryGroup_star_mul_mul_eq_diagonal Aℂ
  have hUUstar : (U : Matrix (Fin K) (Fin K) ℂ) * star (U : Matrix (Fin K) (Fin K) ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hU
  have hU_det : (U : Matrix (Fin K) (Fin K) ℂ).det ≠ 0 := fun h0 ↦ by
    have h1 : ((U : Matrix (Fin K) (Fin K) ℂ) * star U).det = 1 := by simp [hUUstar]
    rw [Matrix.det_mul, h0, zero_mul] at h1; exact zero_ne_one h1
  have hconj_char : ∀ (M : Matrix (Fin K) (Fin K) ℂ) (f : Fin K → ℂ),
      star (U : Matrix (Fin K) (Fin K) ℂ) * M * U = Matrix.diagonal f →
      M.charpoly = ∏ i : Fin K, (Polynomial.X - Polynomial.C (f i)) := fun M f hMf ↦ by
    have hMU : M * U = U * Matrix.diagonal f := by
      calc M * U = (U * star (U : Matrix (Fin K) (Fin K) ℂ)) * M * U := by simp [hUUstar]
        _ = U * Matrix.diagonal f := by simp [Matrix.mul_assoc, hMf]
    rw [Matrix.charpoly_eq_of_mul_eq_mul hU_det hMU, Matrix.charpoly_diagonal]
  let Sℂ : Matrix (Fin K) (Fin K) ℂ := (symPart A).map (algebraMap ℝ ℂ)
  have hstar_diag : star (U : Matrix (Fin K) (Fin K) ℂ) * star Aℂ * U =
      Matrix.diagonal (star d) := by
    simpa [star_mul, Matrix.mul_assoc, Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose] using congr_arg star hd
  have hSU_conj : star (U : Matrix (Fin K) (Fin K) ℂ) * Sℂ * U =
      Matrix.diagonal (fun i ↦ ((d i).re : ℂ)) := by
    rw [show Sℂ = (1 / 2 : ℂ) • (Aℂ + star Aℂ) by ext k j; simp [Sℂ, Aℂ, symPart_apply]]
    calc star (U : Matrix (Fin K) (Fin K) ℂ) * ((1 / 2 : ℂ) • (Aℂ + star Aℂ)) * U
        = (1 / 2 : ℂ) • (star U * Aℂ * U + star U * star Aℂ * U) := by
          simp [Matrix.mul_add, Matrix.add_mul]
      _ = (1 / 2 : ℂ) • (Matrix.diagonal d + Matrix.diagonal (star d)) := by rw [hd, hstar_diag]
      _ = Matrix.diagonal (fun i ↦ ((d i).re : ℂ)) := by
          ext i j; by_cases hij : i = j
          · subst hij; simp [Pi.star_apply, RCLike.star_def, Complex.add_conj]
          · simp [Matrix.diagonal_apply_ne _ hij]
  obtain ⟨v, hv_norm, hv_eig⟩ := exists_unit_eigenvector_minSymEigenvalue hK A
  have hv_ne : (fun k ↦ (v.ofLp k : ℂ)) ≠ 0 := fun h0 ↦ by
    have hv0 : v.ofLp = 0 := funext fun k ↦ Complex.ofReal_injective (congr_fun h0 k)
    have hsq : ‖v‖ ^ 2 = 0 := by rw [norm_sq_eq_dotProduct, hv0, zero_dotProduct]
    rw [hv_norm] at hsq; norm_num at hsq
  have hSeig : Sℂ *ᵥ (fun k ↦ (v.ofLp k : ℂ)) =
      (minSymEigenvalue A : ℂ) • fun k ↦ (v.ofLp k : ℂ) := by
    ext k; simpa [Sℂ, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
      congr_arg (fun w ↦ (w.ofLp k : ℂ)) hv_eig
  have hS_root : Sℂ.charpoly.eval (minSymEigenvalue A : ℂ) = 0 := by
    have hae := aeval_charpoly_eq_zero_of_mulVec_eq_smul hv_ne hSeig
    rwa [Polynomial.aeval_def, ← Polynomial.eval_map, ← Matrix.charpoly_map] at hae
  rw [hconj_char Sℂ _ hSU_conj, Polynomial.eval_prod] at hS_root
  obtain ⟨j, _, hj⟩ := Finset.prod_eq_zero_iff.mp hS_root
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
  rw [Complex.ofReal_injective hj]
  refine minReEigenvalue_le_re_of_aeval_charpoly_eq_zero hK ?_
  rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← Matrix.charpoly_map,
    show A.map (algebraMap ℝ ℂ) = Aℂ from rfl, hconj_char Aℂ d hd, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp)

/-- For any symmetric real matrix `A`, `minSymEigenvalue A` equals `minReEigenvalue A`. -/
theorem minSymEigenvalue_eq_minReEigenvalue_of_isSymm {K : ℕ} (hK : 0 < K)
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : A.IsSymm) :
    minSymEigenvalue A = minReEigenvalue A :=
  minSymEigenvalue_eq_minReEigenvalue_of_normal hK (by rw [hA.eq])

/-! ### Perron Consensus Root, Gershgorin Spectral Bound, and Negative Bounds -/

/-- Every admissible adjacency matrix on `K ≥ 1` agents has consensus eigenvalue `1`. -/
theorem IsAdmissibleAdjacency.aeval_one_charpoly_eq_zero {K : ℕ} (hK : 0 < K)
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A) :
    Polynomial.aeval (1 : ℂ) A.charpoly = 0 := by
  let ones : Fin K → ℂ := fun _ ↦ 1
  have heig : A.map (algebraMap ℝ ℂ) *ᵥ ones = (1 : ℂ) • ones := by
    ext k; simp [ones, Matrix.mulVec, dotProduct, ← Complex.ofReal_sum, hA.row_sum_eq_one k]
  exact aeval_charpoly_eq_zero_of_mulVec_eq_smul
    (fun h0 ↦ one_ne_zero (congr_fun h0 ⟨0, hK⟩)) heig

/-- Every complex eigenvalue `z` of an admissible adjacency matrix satisfies `‖z‖ ≤ 1`. -/
theorem IsAdmissibleAdjacency.norm_le_one_of_aeval_charpoly_eq_zero {K : ℕ}
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A) {z : ℂ}
    (hz : Polynomial.aeval z A.charpoly = 0) : ‖z‖ ≤ 1 := by
  obtain ⟨v, hv_ne, heig⟩ := exists_right_eigenvector_of_aeval_charpoly_eq_zero hz
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hv_ne
  obtain ⟨k, _, hk_max⟩ :=
    Finset.exists_max_image Finset.univ (fun j : Fin K ↦ ‖v j‖) ⟨k₀, Finset.mem_univ k₀⟩
  have hvk_pos : 0 < ‖v k‖ :=
    lt_of_lt_of_le (norm_pos_iff.mpr hk₀) (hk_max k₀ (Finset.mem_univ k₀))
  have hnorm_eq : ‖z‖ * ‖v k‖ = ‖(A.map (algebraMap ℝ ℂ) *ᵥ v) k‖ := by
    rw [congr_fun heig k, Pi.smul_apply, smul_eq_mul, norm_mul]
  have hbound : ‖(A.map (algebraMap ℝ ℂ) *ᵥ v) k‖ ≤ 1 * ‖v k‖ := by
    calc ‖(A.map (algebraMap ℝ ℂ) *ᵥ v) k‖
        = ‖∑ j : Fin K, (A k j : ℂ) * v j‖ := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : Fin K, ‖(A k j : ℂ) * v j‖ := norm_sum_le _ _
      _ = ∑ j : Fin K, A k j * ‖v j‖ := Finset.sum_congr rfl fun j _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hA.nonneg k j)]
      _ ≤ ∑ j : Fin K, A k j * ‖v k‖ := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hk_max j (Finset.mem_univ j)) (hA.nonneg k j)
      _ = 1 * ‖v k‖ := by rw [← Finset.sum_mul, hA.row_sum_eq_one k]
  exact le_of_mul_le_mul_right (hnorm_eq.trans_le hbound) hvk_pos

private lemma multiset_re_sum (s : Multiset ℂ) : (s.map Complex.re).sum = s.sum.re := by
  induction s using Multiset.induction_on with | empty => simp | cons a s ih => simp [ih]

private lemma multiset_card_nsmul_le_sum {s : Multiset ℝ} {c : ℝ} (h : ∀ x ∈ s, c ≤ x) :
    (s.card : ℝ) * c ≤ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, Multiset.sum_cons]
    linarith [h a (Multiset.mem_cons_self a s), ih fun x hx ↦ h x (Multiset.mem_cons_of_mem hx)]

/-- Trace-zero and consensus-root upper bound `minReEigenvalue A ≤ -1 / (K - 1)` for any
admissible matrix `A` with `2 ≤ K`. -/
theorem minReEigenvalue_le_neg_inv {K : ℕ} (hK : 2 ≤ K) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) : minReEigenvalue A ≤ -1 / ((K : ℝ) - 1) := by
  have hK0 : 0 < K := by omega
  let Aℂ : Matrix (Fin K) (Fin K) ℂ := A.map (algebraMap ℝ ℂ)
  let r : Multiset ℂ := Aℂ.charpoly.roots
  have hr_eq : r = (A.charpoly.map (algebraMap ℝ ℂ)).roots :=
    congr_arg Polynomial.roots (Matrix.charpoly_map A (algebraMap ℝ ℂ))
  have hr_card : r.card = K := by
    rw [hr_eq, IsAlgClosed.card_roots_map_eq_natDegree_from_simpleRing,
      Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
  have hr_sum : r.sum = 0 := by
    have htr0 : Aℂ.trace = 0 := by
      simpa [Aℂ, Matrix.trace, Matrix.diag] using congr_arg (algebraMap ℝ ℂ) hA.trace_eq_zero
    simpa [r, htr0] using (Matrix.trace_eq_sum_roots_charpoly (A := Aℂ)).symm
  have hone_mem : (1 : ℂ) ∈ r := by
    rw [hr_eq, Polynomial.mem_roots (charpoly_map_ne_zero A), Polynomial.IsRoot.def,
      Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hA.aeval_one_charpoly_eq_zero hK0
  obtain ⟨r', hr'⟩ := Multiset.exists_cons_of_mem hone_mem
  have hr'_card : r'.card = K - 1 := by rw [hr', Multiset.card_cons] at hr_card; omega
  have hr'_re_sum : (r'.map Complex.re).sum = -1 := by
    have hs := congr_arg Complex.re hr_sum
    rw [hr', Multiset.sum_cons, Complex.add_re, Complex.one_re, Complex.zero_re] at hs
    rw [multiset_re_sum]; linarith
  have hle_each : ∀ x ∈ r'.map Complex.re, minReEigenvalue A ≤ x := fun x hx ↦ by
    obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.mp hx
    have hz_r : z ∈ (A.charpoly.map (algebraMap ℝ ℂ)).roots := by
      rw [← hr_eq, hr']; exact Multiset.mem_cons_of_mem hz
    exact minReEigenvalue_le_re_of_aeval_charpoly_eq_zero hK0
      (mem_charpoly_complexRoots_iff.mp (Multiset.mem_toFinset.mpr hz_r))
  have h1 := multiset_card_nsmul_le_sum hle_each
  rw [Multiset.card_map, hr'_card, Nat.cast_sub (by omega), Nat.cast_one, hr'_re_sum] at h1
  have hKm1_pos : 0 < (K : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ K by exact_mod_cast hK]
  exact (le_div_iff₀ hKm1_pos).mpr (by linarith)

/-- Every admissible matrix on `K ≥ 2` agents has strictly negative `minReEigenvalue`. -/
theorem minReEigenvalue_neg {K : ℕ} (hK : 2 ≤ K) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) : minReEigenvalue A < 0 := by
  have hKm1_pos : 0 < (K : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ K by exact_mod_cast hK]
  exact (minReEigenvalue_le_neg_inv hK hA).trans_lt (div_neg_of_neg_of_pos (by norm_num) hKm1_pos)

/-- Upper bound `minSymEigenvalue A ≤ -1 / (K - 1)` for any admissible matrix `A` with `2 ≤ K`. -/
theorem minSymEigenvalue_le_neg_inv {K : ℕ} (hK : 2 ≤ K) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) : minSymEigenvalue A ≤ -1 / ((K : ℝ) - 1) :=
  (minSymEigenvalue_le_minReEigenvalue (by omega) A).trans (minReEigenvalue_le_neg_inv hK hA)

/-- Every admissible matrix on `K ≥ 2` agents has strictly negative `minSymEigenvalue`. -/
theorem minSymEigenvalue_neg {K : ℕ} (hK : 2 ≤ K) {A : Matrix (Fin K) (Fin K) ℝ}
    (hA : IsAdmissibleAdjacency A) : minSymEigenvalue A < 0 :=
  (minSymEigenvalue_le_minReEigenvalue (by omega) A).trans_lt (minReEigenvalue_neg hK hA)

/-! ### Certified and Exact Coupling Thresholds -/

/-- Certified Lyapunov coupling threshold `α_self / |minSymEigenvalue A|`. -/
@[nolint defsWithUnderscore]
noncomputable def gammaCert {K : ℕ} (α_self : ℝ) (A : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  α_self / |minSymEigenvalue A|

/-- Definitional expansion of `gammaCert`. -/
theorem gammaCert_def {K : ℕ} (α_self : ℝ) (A : Matrix (Fin K) (Fin K) ℝ) :
    gammaCert α_self A = α_self / |minSymEigenvalue A| := by rfl

/-- Exact critical coupling threshold `α_self / |minReEigenvalue A|`. -/
@[nolint defsWithUnderscore]
noncomputable def gammaStar {K : ℕ} (α_self : ℝ) (A : Matrix (Fin K) (Fin K) ℝ) : ℝ :=
  α_self / |minReEigenvalue A|

/-- Definitional expansion of `gammaStar`. -/
theorem gammaStar_def {K : ℕ} (α_self : ℝ) (A : Matrix (Fin K) (Fin K) ℝ) :
    gammaStar α_self A = α_self / |minReEigenvalue A| := by rfl

/-- The certified quadratic-Lyapunov threshold never exceeds the exact critical threshold. -/
theorem gammaCert_le_gammaStar {K : ℕ} (hK : 2 ≤ K) {α_self : ℝ} (hα : 0 < α_self)
    {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A) :
    gammaCert α_self A ≤ gammaStar α_self A := by
  rw [gammaCert_def, gammaStar_def]
  have hre_neg := minReEigenvalue_neg hK hA; have hsym_neg := minSymEigenvalue_neg hK hA
  have hle := minSymEigenvalue_le_minReEigenvalue (by omega) A
  refine div_le_div_of_nonneg_left hα.le (abs_pos.mpr hre_neg.ne) ?_
  rw [abs_of_neg hre_neg, abs_of_neg hsym_neg]; linarith

/-- For any normal interaction matrix `A`, `gammaCert α_self A = gammaStar α_self A`. -/
theorem gammaCert_eq_gammaStar_of_normal {K : ℕ} (hK : 0 < K) (α_self : ℝ)
    {A : Matrix (Fin K) (Fin K) ℝ} (hnorm : A * Aᵀ = Aᵀ * A) :
    gammaCert α_self A = gammaStar α_self A := by
  rw [gammaCert_def, gammaStar_def, minSymEigenvalue_eq_minReEigenvalue_of_normal hK hnorm]

/-- For an admissible matrix on `K ≥ 2` agents and `0 ≤ γ`, `γ < gammaCert α_self A` holds iff
`α_self • 1 + γ • symPart A` is positive definite. -/
theorem lt_gammaCert_iff_posDef {K : ℕ} (hK : 2 ≤ K) {α_self γ : ℝ} (_hα : 0 < α_self)
    (hγ : 0 ≤ γ) {A : Matrix (Fin K) (Fin K) ℝ} (hA : IsAdmissibleAdjacency A) :
    γ < gammaCert α_self A ↔
      (α_self • (1 : Matrix (Fin K) (Fin K) ℝ) + γ • symPart A).PosDef := by
  have hsym_neg := minSymEigenvalue_neg hK hA
  rw [gammaCert_def, lt_div_iff₀ (abs_pos.mpr hsym_neg.ne), abs_of_neg hsym_neg,
    posDef_smul_one_add_smul_symPart_iff (by omega) α_self hγ A]
  constructor <;> intro h <;> linarith

/-! ### Explicit Admissible Spectral Counterexample Matrices -/

/-- Block-diagonal `5 × 5` admissible non-normal matrix with equal thresholds. -/
@[nolint defsWithUnderscore]
noncomputable def nonNormalEqualThresholdFive : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![0, 1, 0, 0, 0], ![1, 0, 0, 0, 0], ![0, 0, 0, 3 / 4, 1 / 4],
    ![0, 0, 1 / 4, 0, 3 / 4], ![0, 0, 1 / 2, 1 / 2, 0]]

/-- `nonNormalEqualThresholdFive` is an admissible `5`-agent adjacency matrix. -/
theorem isAdmissibleAdjacency_nonNormalEqualThresholdFive :
    IsAdmissibleAdjacency nonNormalEqualThresholdFive :=
  ⟨fun k j ↦ by fin_cases k <;> fin_cases j <;> norm_num [nonNormalEqualThresholdFive],
   fun k ↦ by fin_cases k <;> norm_num [nonNormalEqualThresholdFive],
   fun k ↦ by fin_cases k <;> simp [Fin.sum_univ_five, nonNormalEqualThresholdFive] <;> norm_num⟩

/-- `nonNormalEqualThresholdFive` is non-normal (`A * Aᵀ ≠ Aᵀ * A`). -/
theorem not_normal_nonNormalEqualThresholdFive :
    nonNormalEqualThresholdFive * nonNormalEqualThresholdFiveᵀ ≠
      nonNormalEqualThresholdFiveᵀ * nonNormalEqualThresholdFive := fun h ↦ by
  have h24 := congr_fun₂ h 2 4
  simp [Matrix.mul_apply, Fin.sum_univ_five, nonNormalEqualThresholdFive] at h24; norm_num at h24

private lemma minReEigenvalue_nonNormalEqualThresholdFive_le :
    minReEigenvalue nonNormalEqualThresholdFive ≤ -1 := by
  let v : Fin 5 → ℂ := ![1, -1, 0, 0, 0]
  have heig : nonNormalEqualThresholdFive.map (algebraMap ℝ ℂ) *ᵥ v = (-1 : ℂ) • v := by
    ext k; fin_cases k <;>
      simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_five, nonNormalEqualThresholdFive]
  simpa using minReEigenvalue_le_re_of_aeval_charpoly_eq_zero (by decide)
    (aeval_charpoly_eq_zero_of_mulVec_eq_smul (fun h0 ↦ one_ne_zero (congr_fun h0 0)) heig)

private lemma neg_one_le_minSymEigenvalue_nonNormalEqualThresholdFive :
    -1 ≤ minSymEigenvalue nonNormalEqualThresholdFive := by
  rw [le_minSymEigenvalue_iff (by decide)]
  intro u; rw [inner_toEuclideanLin_eq_dotProduct, norm_sq_eq_dotProduct]
  let v := u.ofLp
  have hsos : 0 ≤ (v 0 + v 1) ^ 2 + (v 2 + 1 / 2 * v 3 + 3 / 8 * v 4) ^ 2 +
      3 / 4 * (v 3 + 7 / 12 * v 4) ^ 2 + 29 / 48 * v 4 ^ 2 := by positivity
  have hid : v ⬝ᵥ nonNormalEqualThresholdFive *ᵥ v + v ⬝ᵥ v =
      (v 0 + v 1) ^ 2 + (v 2 + 1 / 2 * v 3 + 3 / 8 * v 4) ^ 2 +
        3 / 4 * (v 3 + 7 / 12 * v 4) ^ 2 + 29 / 48 * v 4 ^ 2 := by
    simp [v, dotProduct, Matrix.mulVec, Fin.sum_univ_five, nonNormalEqualThresholdFive]; ring
  linarith

/-- The smallest symmetric-part eigenvalue of `nonNormalEqualThresholdFive` equals `-1`. -/
theorem minSymEigenvalue_nonNormalEqualThresholdFive :
    minSymEigenvalue nonNormalEqualThresholdFive = -1 :=
  le_antisymm ((minSymEigenvalue_le_minReEigenvalue (by decide) _).trans
    minReEigenvalue_nonNormalEqualThresholdFive_le)
    neg_one_le_minSymEigenvalue_nonNormalEqualThresholdFive

/-- The smallest-real-part eigenvalue of `nonNormalEqualThresholdFive` equals `-1`. -/
theorem minReEigenvalue_nonNormalEqualThresholdFive :
    minReEigenvalue nonNormalEqualThresholdFive = -1 :=
  le_antisymm minReEigenvalue_nonNormalEqualThresholdFive_le
    (neg_one_le_minSymEigenvalue_nonNormalEqualThresholdFive.trans
      (minSymEigenvalue_le_minReEigenvalue (by decide) _))

/-- Despite being non-normal, `nonNormalEqualThresholdFive` satisfies
`gammaCert α_self A = gammaStar α_self A`. -/
theorem gammaCert_eq_gammaStar_nonNormalEqualThresholdFive (α_self : ℝ) :
    gammaCert α_self nonNormalEqualThresholdFive =
      gammaStar α_self nonNormalEqualThresholdFive := by
  rw [gammaCert_def, gammaStar_def, minSymEigenvalue_nonNormalEqualThresholdFive,
    minReEigenvalue_nonNormalEqualThresholdFive]

/-- Directed `3`-cycle permutation adjacency matrix. -/
@[nolint defsWithUnderscore]
def directedThreeCycle : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 0], ![0, 0, 1], ![1, 0, 0]]

/-- `directedThreeCycle` is an admissible `3`-agent adjacency matrix. -/
theorem isAdmissibleAdjacency_directedThreeCycle : IsAdmissibleAdjacency directedThreeCycle :=
  ⟨fun k j ↦ by fin_cases k <;> fin_cases j <;> norm_num [directedThreeCycle],
   fun k ↦ by fin_cases k <;> norm_num [directedThreeCycle],
   fun k ↦ by fin_cases k <;> simp [Fin.sum_univ_three, directedThreeCycle]⟩

/-- The smallest-real-part eigenvalue of `directedThreeCycle` is `-1 / 2`. -/
theorem minReEigenvalue_directedThreeCycle : minReEigenvalue directedThreeCycle = -1 / 2 := by
  apply le_antisymm
  · let ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
    let v : Fin 3 → ℂ := ![1, ω, ω ^ 2]
    have hω3 : ω * ω ^ 2 = 1 := by
      have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
      apply Complex.ext
      · simp only [ω, sq, Complex.mul_re, Complex.mul_im, Complex.one_re]
        linear_combination 3 / 8 * hsq
      · simp only [ω, sq, Complex.mul_re, Complex.mul_im, Complex.one_im]
        linear_combination -(Real.sqrt 3 / 8) * hsq
    have heig : directedThreeCycle.map (algebraMap ℝ ℂ) *ᵥ v = ω • v := by
      ext k; fin_cases k
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, directedThreeCycle]
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, directedThreeCycle, sq]
      · simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_three, directedThreeCycle, hω3]
    simpa [ω] using minReEigenvalue_le_re_of_aeval_charpoly_eq_zero (by decide)
      (aeval_charpoly_eq_zero_of_mulVec_eq_smul (fun h0 ↦ one_ne_zero (congr_fun h0 0)) heig)
  · obtain ⟨z, hz, hre⟩ :=
      exists_aeval_charpoly_eq_zero_re_eq_minReEigenvalue (by decide) directedThreeCycle
    obtain ⟨v, hv_ne, heig⟩ := exists_right_eigenvector_of_aeval_charpoly_eq_zero hz
    have hrow (k : Fin 3) := congr_fun heig k
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, directedThreeCycle,
      Matrix.map_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at hrow
    have h0 : v 1 = z * v 0 := by simpa using hrow 0
    have h1 : v 2 = z * v 1 := by simpa using hrow 1
    have h2 : v 0 = z * v 2 := by simpa using hrow 2
    have hv0_ne : v 0 ≠ 0 := fun hv0 ↦
      hv_ne (funext fun k ↦ by fin_cases k <;> simp [h0, h1, hv0])
    have hz3 : (z - 1) * (z ^ 2 + z + 1) * v 0 = 0 := by
      linear_combination -h2 - z * h1 - z ^ 2 * h0
    rw [← hre]
    rcases mul_eq_zero.mp ((mul_eq_zero.mp hz3).resolve_right hv0_ne) with hz1 | hquad
    · rw [sub_eq_zero.mp hz1]; norm_num
    · have him : z.im * (2 * z.re + 1) = 0 := by
        have h := congr_arg Complex.im hquad
        simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im] at h
        linarith
      have hre_eq : z.re ^ 2 - z.im ^ 2 + z.re + 1 = 0 := by
        have h := congr_arg Complex.re hquad
        simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re] at h
        linarith
      rcases mul_eq_zero.mp him with hy0 | hx
      · rw [hy0] at hre_eq; nlinarith [sq_nonneg (z.re + 1 / 2)]
      · linarith

/-- `directedThreeCycle` admits no nonzero real right eigenvector with eigenvalue
`minReEigenvalue directedThreeCycle`. -/
theorem not_exists_real_neg_eigenvector_directedThreeCycle :
    ¬ ∃ ζ : Fin 3 → ℝ,
      ζ ≠ 0 ∧ directedThreeCycle *ᵥ ζ = minReEigenvalue directedThreeCycle • ζ := by
  rintro ⟨ζ, hζ_ne, heig⟩; rw [minReEigenvalue_directedThreeCycle] at heig
  have hrow (k : Fin 3) := congr_fun heig k
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, directedThreeCycle, Matrix.of_apply,
    Pi.smul_apply, smul_eq_mul] at hrow
  have h0 : ζ 1 = (-1 / 2) * ζ 0 := by simpa using hrow 0
  have h1 : ζ 2 = (-1 / 2) * ζ 1 := by simpa using hrow 1
  have h2 : ζ 0 = (-1 / 2) * ζ 2 := by simpa using hrow 2
  exact hζ_ne (funext fun k ↦ by fin_cases k <;> simp <;> linarith)

/-- Upper-block-triangular defective `5 × 5` admissible adjacency matrix with a nontrivial Jordan
block at `minReEigenvalue = -1 / 2`. -/
@[nolint defsWithUnderscore]
noncomputable def defectiveAdmissibleFive : Matrix (Fin 5) (Fin 5) ℝ :=
  Matrix.of ![![0, 1 / 2, 1 / 2, 0, 0], ![1 / 2, 0, 0, 1 / 2, 0],
    ![0, 0, 0, 1 / 2, 1 / 2], ![0, 0, 1 / 2, 0, 1 / 2], ![0, 0, 1 / 2, 1 / 2, 0]]

/-- `defectiveAdmissibleFive` is an admissible `5`-agent adjacency matrix. -/
theorem isAdmissibleAdjacency_defectiveAdmissibleFive :
    IsAdmissibleAdjacency defectiveAdmissibleFive := by
  refine ⟨fun k j ↦ ?_, fun k ↦ ?_, fun k ↦ ?_⟩
  · fin_cases k <;> fin_cases j <;> norm_num [defectiveAdmissibleFive]
  · fin_cases k <;> norm_num [defectiveAdmissibleFive]
  · fin_cases k <;> simp [Fin.sum_univ_five, defectiveAdmissibleFive] <;> norm_num

/-- The smallest-real-part eigenvalue of `defectiveAdmissibleFive` is `-1 / 2`. -/
theorem minReEigenvalue_defectiveAdmissibleFive :
    minReEigenvalue defectiveAdmissibleFive = -1 / 2 := by
  apply le_antisymm
  · let e : Fin 5 → ℂ := ![1, -1, 0, 0, 0]
    have heig : defectiveAdmissibleFive.map (algebraMap ℝ ℂ) *ᵥ e = (-1 / 2 : ℂ) • e := by
      ext k; fin_cases k <;>
        simp [e, Matrix.mulVec, dotProduct, Fin.sum_univ_five, defectiveAdmissibleFive] <;> ring
    simpa using minReEigenvalue_le_re_of_aeval_charpoly_eq_zero (by decide)
      (aeval_charpoly_eq_zero_of_mulVec_eq_smul (fun h0 ↦ one_ne_zero (congr_fun h0 0)) heig)
  · obtain ⟨z, hz, hre⟩ :=
      exists_aeval_charpoly_eq_zero_re_eq_minReEigenvalue (by decide) defectiveAdmissibleFive
    obtain ⟨v, hv_ne, heig⟩ := exists_right_eigenvector_of_aeval_charpoly_eq_zero hz
    have hrow (k : Fin 5) := congr_fun heig k
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_five, defectiveAdmissibleFive,
      Matrix.map_apply, Matrix.of_apply, Pi.smul_apply, smul_eq_mul] at hrow
    have hr0 : (1 / 2 : ℂ) * v 1 + (1 / 2 : ℂ) * v 2 = z * v 0 := by simpa using hrow 0
    have hr1 : (1 / 2 : ℂ) * v 0 + (1 / 2 : ℂ) * v 3 = z * v 1 := by simpa using hrow 1
    have hr2 : (1 / 2 : ℂ) * v 3 + (1 / 2 : ℂ) * v 4 = z * v 2 := by simpa using hrow 2
    have hr3 : (1 / 2 : ℂ) * v 2 + (1 / 2 : ℂ) * v 4 = z * v 3 := by simpa using hrow 3
    have hr4 : (1 / 2 : ℂ) * v 2 + (1 / 2 : ℂ) * v 3 = z * v 4 := by simpa using hrow 4
    rw [← hre]
    by_cases htail : v 2 = 0 ∧ v 3 = 0 ∧ v 4 = 0
    · rcases htail with ⟨hv2, hv3, hv4⟩; rw [hv2] at hr0; rw [hv3] at hr1
      have h01 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra hnot; push Not at hnot
        exact hv_ne (funext fun k ↦ by fin_cases k <;> simp [hnot.1, hnot.2, hv2, hv3, hv4])
      have hsq0 : (z - 1 / 2) * (z + 1 / 2) * v 0 = 0 := by
        linear_combination -z * hr0 - 1 / 2 * hr1
      have hsq1 : (z - 1 / 2) * (z + 1 / 2) * v 1 = 0 := by
        linear_combination -z * hr1 - 1 / 2 * hr0
      rcases mul_eq_zero.mp (h01.elim (fun h ↦ (mul_eq_zero.mp hsq0).resolve_right h)
          (fun h ↦ (mul_eq_zero.mp hsq1).resolve_right h)) with hp | hm
      · rw [sub_eq_zero.mp hp]; norm_num
      · rw [add_eq_zero_iff_eq_neg.mp hm]; norm_num
    · by_cases hsum : v 2 + v 3 + v 4 = 0
      · have hz2 : (z + 1 / 2) * v 2 = 0 := by linear_combination -hr2 + 1 / 2 * hsum
        have hz3 : (z + 1 / 2) * v 3 = 0 := by linear_combination -hr3 + 1 / 2 * hsum
        have hz4 : (z + 1 / 2) * v 4 = 0 := by linear_combination -hr4 + 1 / 2 * hsum
        have hzp : z + 1 / 2 = 0 := by
          by_contra hne
          exact htail ⟨(mul_eq_zero.mp hz2).resolve_left hne,
            (mul_eq_zero.mp hz3).resolve_left hne, (mul_eq_zero.mp hz4).resolve_left hne⟩
        rw [add_eq_zero_iff_eq_neg.mp hzp]; norm_num
      · have hz1 : (z - 1) * (v 2 + v 3 + v 4) = 0 := by linear_combination -hr2 - hr3 - hr4
        rw [sub_eq_zero.mp ((mul_eq_zero.mp hz1).resolve_right hsum)]; norm_num

/-- Generalized and ordinary eigenvectors of `defectiveAdmissibleFiveᵀ` witnessing a rank-`2`
Jordan chain at eigenvalue `-1 / 2`. -/
theorem jordanChain_transpose_defectiveAdmissibleFive :
    ((defectiveAdmissibleFiveᵀ + (1 / 2 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ)) *ᵥ
        ![(1 : ℝ), -1, 0, 0, 0] =
      (1 / 2 : ℝ) • ![(0 : ℝ), 0, 1, -1, 0]) ∧
    ((defectiveAdmissibleFiveᵀ + (1 / 2 : ℝ) • (1 : Matrix (Fin 5) (Fin 5) ℝ)) *ᵥ
        ![(0 : ℝ), 0, 1, -1, 0] = 0) := by
  constructor <;>
    · ext k; fin_cases k <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_five, Matrix.one_apply,
          defectiveAdmissibleFive]

end Papers.arxiv_2608_09087
