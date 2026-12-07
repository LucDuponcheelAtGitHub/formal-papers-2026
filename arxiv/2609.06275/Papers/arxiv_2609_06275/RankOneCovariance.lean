module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Humpherys, "Riccati Stability
   Without Auxiliary Matrices", arXiv:2609.06275, https://arxiv.org/abs/2609.06275v2. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Matrix.Order

import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Rank-One Outer-Product Covariances and Spectral-Radius Eigenvector Amplification

For complex column vectors `z : n → ℂ`, this module defines the rank-one outer-product covariance
matrix `rankOneCov z = Matrix.vecMulVec z (star z)` (`z zᴴ`), proves its Hermiticity, positive
semidefiniteness, scaling laws, congruence identity `X * rankOneCov z * Xᴴ = rankOneCov (X *ᵥ z)`,
trace pairings against Hermitian matrices and Euclidean `ℓ²` norms, and eigenvector amplification at
modulus `(spectralRadius ℂ X).toReal`.

## Main declarations

- `Papers.arxiv_2609_06275.rankOneCov`, `rankOneCov_def`, `rankOneCov_apply`,
  `rankOneCov_zero`, `rankOneCov_smul`, `rankOneCov_real_smul`, `conjTranspose_rankOneCov`,
  `isHermitian_rankOneCov`, `posSemidef_rankOneCov`.
- `Papers.arxiv_2609_06275.mul_rankOneCov_conjTranspose`, `trace_rankOneCov`,
  `re_trace_rankOneCov`, `trace_mul_rankOneCov`, `re_trace_mul_rankOneCov`,
  `mul_rankOneCov_conjTranspose_of_mulVec_eq_smul`.
- `Papers.arxiv_2609_06275.exists_eigenvector_norm_eq_spectralRadius`.

## Source correspondence

`arXiv:2609.06275v2`, Section 2 (lines 101–107 of `Riccati_final.tex`):
- Rank-one outer-product covariances and eigenvector covariance amplification: `rankOneCov`,
  `mul_rankOneCov_conjTranspose`, `mul_rankOneCov_conjTranspose_of_mulVec_eq_smul`,
  `exists_eigenvector_norm_eq_spectralRadius`.

## Formalization Notes

None.
-/

public section

open Filter Matrix Topology
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2609_06275

section RankOneCovBasic

variable {n : Type*}

/-- The rank-one outer-product covariance matrix `z zᴴ = Matrix.vecMulVec z (star z)` of
`z : n → ℂ`. -/
def rankOneCov (z : n → ℂ) : Matrix n n ℂ :=
  Matrix.vecMulVec z (star z)

/-- Definitional unfolding of `rankOneCov`. -/
theorem rankOneCov_def (z : n → ℂ) : rankOneCov z = Matrix.vecMulVec z (star z) := by
  rfl

@[simp, grind =]
theorem rankOneCov_apply (z : n → ℂ) (i j : n) : rankOneCov z i j = z i * star (z j) := by
  simp [rankOneCov_def, Matrix.vecMulVec_apply]

@[simp, grind =]
theorem rankOneCov_zero : rankOneCov (0 : n → ℂ) = 0 := by
  ext i j; simp

@[simp, grind =]
theorem rankOneCov_smul (c : ℂ) (z : n → ℂ) :
    rankOneCov (c • z) = (‖c‖ ^ 2 : ℝ) • rankOneCov z := by
  ext i j
  simp only [rankOneCov_apply, Pi.smul_apply, smul_eq_mul, star_mul', Matrix.smul_apply,
    Complex.real_smul]
  calc c * z i * (star c * star (z j))
      = (c * star c) * (z i * star (z j)) := by ring
    _ = ((‖c‖ ^ 2 : ℝ) : ℂ) * (z i * star (z j)) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

@[simp, grind =]
theorem rankOneCov_real_smul (r : ℝ) (z : n → ℂ) :
    rankOneCov (r • z) = (r ^ 2) • rankOneCov z := by
  ext i j
  simp only [rankOneCov_apply, Pi.smul_apply, Matrix.smul_apply, Complex.real_smul, star_mul',
    Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]
  ring

@[simp, grind =]
theorem conjTranspose_rankOneCov (z : n → ℂ) : (rankOneCov z)ᴴ = rankOneCov z := by
  ext i j; simp [mul_comm]

/-- Every rank-one covariance matrix `z zᴴ` is Hermitian. -/
theorem isHermitian_rankOneCov (z : n → ℂ) : (rankOneCov z).IsHermitian :=
  conjTranspose_rankOneCov z

/-- Every rank-one covariance matrix `z zᴴ` is positive semidefinite. -/
theorem posSemidef_rankOneCov [Finite n] (z : n → ℂ) : (rankOneCov z).PosSemidef :=
  Matrix.posSemidef_vecMulVec_self_star z

end RankOneCovBasic

section RankOneCovFintype

variable {m n : Type*} [Fintype n]

/-- Congruence of `rankOneCov z` by `X` equals `rankOneCov (X *ᵥ z)`. -/
@[simp, grind =]
theorem mul_rankOneCov_conjTranspose (X : Matrix m n ℂ) (z : n → ℂ) :
    X * rankOneCov z * Xᴴ = rankOneCov (X *ᵥ z) := by
  ext i j
  simp only [Matrix.mul_apply, rankOneCov_apply, Matrix.conjTranspose_apply, Matrix.mulVec,
    dotProduct, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =]
theorem trace_rankOneCov (z : n → ℂ) : (rankOneCov z).trace = star z ⬝ᵥ z := by
  simp [Matrix.trace, Matrix.diag_apply, dotProduct, mul_comm]

/-- The real part of `(rankOneCov z).trace` equals the squared Euclidean `ℓ²` norm of `z`. -/
theorem re_trace_rankOneCov (z : n → ℂ) :
    ((rankOneCov z).trace).re = ‖WithLp.toLp 2 z‖ ^ 2 := by
  rw [trace_rankOneCov, EuclideanSpace.norm_sq_eq]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- The trace of `H * z zᴴ` equals `star z ⬝ᵥ (H *ᵥ z)`. -/
@[simp, grind =]
theorem trace_mul_rankOneCov (H : Matrix n n ℂ) (z : n → ℂ) :
    (H * rankOneCov z).trace = star z ⬝ᵥ (H *ᵥ z) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rankOneCov_apply, dotProduct,
    Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The real part of `(H * z zᴴ).trace` equals `(star z ⬝ᵥ (H *ᵥ z)).re`. -/
theorem re_trace_mul_rankOneCov (H : Matrix n n ℂ) (z : n → ℂ) :
    ((H * rankOneCov z).trace).re = (star z ⬝ᵥ (H *ᵥ z)).re := by
  rw [trace_mul_rankOneCov]

/-- **Rank-one eigenvector covariance amplification**: `X *ᵥ z = μ • z` implies
`X * rankOneCov z * Xᴴ = (‖μ‖ ^ 2 : ℝ) • rankOneCov z`. -/
theorem mul_rankOneCov_conjTranspose_of_mulVec_eq_smul {X : Matrix n n ℂ} {z : n → ℂ} {μ : ℂ}
    (hXz : X *ᵥ z = μ • z) :
    X * rankOneCov z * Xᴴ = (‖μ‖ ^ 2 : ℝ) • rankOneCov z := by
  rw [mul_rankOneCov_conjTranspose, hXz, rankOneCov_smul]

/-- On a nonempty finite index type, every complex square matrix `X` admits a nonzero eigenvector
with eigenvalue modulus `(spectralRadius ℂ X).toReal`. -/
theorem exists_eigenvector_norm_eq_spectralRadius [Nonempty n] (X : Matrix n n ℂ) :
    ∃ (μ : ℂ) (z : n → ℂ), z ≠ 0 ∧ X *ᵥ z = μ • z ∧ ‖μ‖ = (spectralRadius ℂ X).toReal ∧
      X * rankOneCov z * Xᴴ = ((spectralRadius ℂ X).toReal ^ 2) • rankOneCov z := by
  classical
  obtain ⟨μ, hμ_spec, hμ_rad⟩ := spectrum.exists_nnNorm_eq_spectralRadius X
  have hdet : (algebraMap ℂ (Matrix n n ℂ) μ - X).det = 0 := by
    by_contra hne
    exact spectrum.mem_iff.mp hμ_spec ((Matrix.isUnit_iff_isUnit_det _).mpr (Ne.isUnit hne))
  obtain ⟨z, hz_ne, hz_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  have hXz : X *ᵥ z = μ • z := by
    rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_eq_zero] at hz_ker
    exact hz_ker.symm
  have hμ_norm : ‖μ‖ = (spectralRadius ℂ X).toReal := by
    simpa only [ENNReal.coe_toReal, coe_nnNorm] using congrArg ENNReal.toReal hμ_rad
  exact ⟨μ, z, hz_ne, hXz, hμ_norm,
    by rw [mul_rankOneCov_conjTranspose_of_mulVec_eq_smul hXz, hμ_norm]⟩

end RankOneCovFintype

end Papers.arxiv_2609_06275
