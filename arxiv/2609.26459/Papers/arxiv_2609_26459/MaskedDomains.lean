module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nils Wildt, Wolfgang Nowak, "Fast
   Karhunen-Loève Expansions via FFT-Accelerated Toeplitz Operators", arXiv:2609.26459,
   https://arxiv.org/abs/2609.26459v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.CooleyTukey
public import PaperLib.Analysis.Fourier.ToeplitzEmbedding
public import Papers.arxiv_2609_26459.DiscreteKLE
public import Papers.arxiv_2609_26459.KrylovSubstitution
public import TauCeti.Analysis.Matrix.Eigenvalues.Interlacing

/-!
# Masked Tensor-Grid Domains, Bounding-Box FFT Operators, and Eigenvalue Interlacing

Piecewise-constant stationary random fields on non-rectangular domains given as active cell subsets
`Ω ⊆ GridIdx grid` of an equispaced bounding-box tensor grid inherit exact matrix-free FFT
matrix-vector multiplication from the full bounding box:

1. **Zero-extension and restriction operators**: `zeroExtendMatrix Ω` (`E`) extends vectors
   on `Ω : Finset I` by zero (`zeroExtendVec`), while `restrictMatrix Ω = Eᵀ` (`R`)
   restricts back to `Ω` (`restrictVec`), satisfying `R * E = 1` and the universal principal
   submatrix identity `R * K * E = K.submatrix Subtype.val Subtype.val` (`R K E = K_{ΩΩ}`),
   preserving symmetry, PSD, and SPD, and interlacing the spectrum of `K`.
2. **Masked covariance, bounding-box FFT, and Lanczos invariance**: On `grid : TensorGrid d`,
   `grid.maskedCovMatrix Ω c *ᵥ v` evaluates via full-box `ZMod.piVarDFT` / `ZMod.piVarIDFT` and
   radix-2 `ZMod.piVarRadix2FFT` / `ZMod.piVarRadix2IFFT` on `zeroExtendVec Ω v` with padding `M`
   depending solely on `grid.shape` and independent of `Ω`, leaving symmetric Lanczos Ritz values,
   Ritz vectors, and Rayleigh--Ritz residuals invariant.
3. **Concrete masked domains and rotational eigenvalue degeneracy**: Formalizes `lShapeMask`
   (`1728` cells, `3 / 4` occupancy) and `circularCutoutMask` (`1856` cells, `29 / 36` occupancy) on
   `grid48x48`, proves order-4 rotational eigenvalue multiplicity on `circularCutoutMask`, and
   verifies a concrete `2 × 3` L-mask (`5` cells) rational matvec and radix-2 FFT witness.

## Main declarations

- **Zero-extension & restriction**: `zeroExtendMatrix`, `restrictMatrix`,
  `zeroExtendVec`, `restrictVec`, `zeroExtendMatrix_mulVec_eq_zeroExtendVec`,
  `restrictMatrix_mulVec_eq_restrictVec`, `restrictMatrix_mul_zeroExtendMatrix`,
  `restrictMatrix_mul_mul_zeroExtendMatrix`, `restrictVec_mulVec_zeroExtendVec`,
  `zeroExtendVec_eq_zero_of_not_mem`, `dotProduct_zeroExtendVec`,
  `norm_zeroExtendVec`.
- **Symmetry, definiteness, interlacing & degeneracy**:
  `transpose_restrictMatrix_mul_mul_zeroExtendMatrix`,
  `isSymm_restrictMatrix_mul_mul_zeroExtendMatrix`,
  `posSemidef_restrictMatrix_mul_mul_zeroExtendMatrix`,
  `posDef_restrictMatrix_mul_mul_zeroExtendMatrix`,
  `eigenvalues₀_restrictMatrix_mul_mul_zeroExtendMatrix_le`,
  `eigenvalues₀_le_eigenvalues₀_restrictMatrix_mul_mul_zeroExtendMatrix`,
  `exists_orthonormal_eigenvector_pair_of_order_four_symm`.
- **Masked covariance, bounding-box FFT & Lanczos**: `TensorGrid.maskedCovMatrix`,
  `TensorGrid.maskedMassMatrix`, `TensorGrid.maskedGalerkinCovMatrix`,
  `TensorGrid.maskedGalerkinCovMatrix_mulVec_eq_smul_maskedMassMatrix_iff`,
  `TensorGrid.maskedCovMatrix_trace`,
  `TensorGrid.sum_eigenvalues_maskedCovMatrix_div_card`,
  `TensorGrid.maskedCovMatrix_mulVec_eq_piVarIDFT`,
  `TensorGrid.maskedCovMatrix_mulVec_eq_piVarIDFT_of_even`,
  `TensorGrid.maskedCovMatrix_mulVec_eq_piVarRadix2IFFT`,
  `TensorGrid.maskedFFTMatvec`,
  `TensorGrid.maskedFFTMatvec_eq_maskedCovMatrix_mulVec`,
  `TensorGrid.maskedCovMatrix_eigenvalues₀_le`,
  `TensorGrid.le_maskedCovMatrix_eigenvalues₀`,
  `TensorGrid.maskedFFTMatvec_symmetric_ritz_invariant`.
- **Paper masked domains & witnesses**: `TensorGrid.lShapeMask`,
  `TensorGrid.card_lShapeMask`, `TensorGrid.card_lShapeMask_div_cellCount`,
  `TensorGrid.circularCutoutMask`, `TensorGrid.mem_circularCutoutMask_iff_cellCenter`,
  `TensorGrid.card_circularCutoutMask`,
  `TensorGrid.card_circularCutoutMask_div_cellCount`,
  `TensorGrid.rot90CircularCutout`,
  `TensorGrid.circularCutoutMask_exists_repeated_eigenvalue`,
  `TensorGrid.grid2x3Cell`, `TensorGrid.grid2x3LMask`,
  `TensorGrid.card_grid2x3LMask`, `TensorGrid.tentKernel2D`,
  `TensorGrid.grid2x3LMaskInput`, `TensorGrid.grid2x3EmbedMod`,
  `TensorGrid.grid2x3LMask_matvec_and_fft_witness`.

## Source correspondence

- `fft_kld.tex` (`arXiv:2609.26459`): Section 2 (lines 245--263), Section 3 (lines 285--293,
  415--470, Table 1, Figure 2), and Section 4 (lines 477--495).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_26459

open Matrix
open scoped BigOperators Matrix RealInnerProductSpace ZMod

/-! ### 1. Zero-Extension and Restriction Operators -/

section ZeroExtendAndRestrict
variable {I : Type*}

/-- Zero-extension matrix `E : Matrix I Ω ℝ` from `Ω : Finset I` into `I`. -/
def zeroExtendMatrix [DecidableEq I] (Ω : Finset I) : Matrix I Ω ℝ :=
  Matrix.of fun i j ↦ if i = j.1 then 1 else 0
theorem zeroExtendMatrix_def [DecidableEq I] (Ω : Finset I) :
    zeroExtendMatrix Ω = Matrix.of fun i j ↦ if i = j.1 then 1 else 0 := by rfl
@[simp, grind =] theorem zeroExtendMatrix_apply [DecidableEq I] (Ω : Finset I) (i : I) (j : Ω) :
    zeroExtendMatrix Ω i j = if i = j.1 then 1 else 0 := by rfl

/-- Restriction matrix `R = Eᵀ : Matrix Ω I ℝ` projecting coordinates on `I` onto `Ω : Finset I`. -/
def restrictMatrix [DecidableEq I] (Ω : Finset I) : Matrix Ω I ℝ := (zeroExtendMatrix Ω)ᵀ
theorem restrictMatrix_def [DecidableEq I] (Ω : Finset I) :
    restrictMatrix Ω = (zeroExtendMatrix Ω)ᵀ := by rfl
@[simp, grind =] theorem restrictMatrix_apply [DecidableEq I] (Ω : Finset I) (j : Ω) (i : I) :
    restrictMatrix Ω j i = if i = j.1 then 1 else 0 := by rfl
@[simp] theorem transpose_zeroExtendMatrix [DecidableEq I] (Ω : Finset I) :
    (zeroExtendMatrix Ω)ᵀ = restrictMatrix Ω := by rfl
@[simp] theorem transpose_restrictMatrix [DecidableEq I] (Ω : Finset I) :
    (restrictMatrix Ω)ᵀ = zeroExtendMatrix Ω := by rw [restrictMatrix_def, transpose_transpose]

/-- Zero-extension of `v : Ω → ℝ` from `Ω : Finset I` to the full index type `I`. -/
def zeroExtendVec [DecidableEq I] (Ω : Finset I) (v : Ω → ℝ) (i : I) : ℝ :=
  if hi : i ∈ Ω then v ⟨i, hi⟩ else 0
theorem zeroExtendVec_def [DecidableEq I] (Ω : Finset I) (v : Ω → ℝ) :
    zeroExtendVec Ω v = fun i ↦ if hi : i ∈ Ω then v ⟨i, hi⟩ else 0 := by rfl
theorem zeroExtendVec_apply [DecidableEq I] (Ω : Finset I) (v : Ω → ℝ) (i : I) :
    zeroExtendVec Ω v i = if hi : i ∈ Ω then v ⟨i, hi⟩ else 0 := by rfl
/-- On any active index `i ∈ Ω`, `zeroExtendVec Ω v i` evaluates to `v ⟨i, hi⟩`. -/
@[simp, grind =] theorem zeroExtendVec_of_mem [DecidableEq I] (Ω : Finset I) (v : Ω → ℝ) {i : I}
    (hi : i ∈ Ω) : zeroExtendVec Ω v i = v ⟨i, hi⟩ := by simp [zeroExtendVec_apply, hi]
/-- Off the active subset (`i ∉ Ω`), `zeroExtendVec Ω v i` vanishes. -/
@[simp, grind =] theorem zeroExtendVec_eq_zero_of_not_mem [DecidableEq I] (Ω : Finset I)
    (v : Ω → ℝ) {i : I} (hi : i ∉ Ω) : zeroExtendVec Ω v i = 0 := by simp [zeroExtendVec_apply, hi]
/-- On a subtype element `j : Ω`, `zeroExtendVec Ω v j.1` evaluates to `v j`. -/
theorem zeroExtendVec_coe [DecidableEq I] (Ω : Finset I) (v : Ω → ℝ) (j : Ω) :
    zeroExtendVec Ω v j.1 = v j := zeroExtendVec_of_mem Ω v j.2

/-- Restriction of a full-domain vector `w : I → ℝ` to `Ω : Finset I`. -/
def restrictVec (Ω : Finset I) (w : I → ℝ) (j : Ω) : ℝ := w j.1
theorem restrictVec_def (Ω : Finset I) (w : I → ℝ) : restrictVec Ω w = fun j ↦ w j.1 := by rfl
@[simp, grind =] theorem restrictVec_apply (Ω : Finset I) (w : I → ℝ) (j : Ω) :
    restrictVec Ω w j = w j.1 := by rfl
/-- Restricting a zero-extended vector back to `Ω` recovers `v`. -/
@[simp, grind =] theorem restrictVec_zeroExtendVec [DecidableEq I] (Ω : Finset I) (v : Ω → ℝ) :
    restrictVec Ω (zeroExtendVec Ω v) = v := by ext j; simp

/-- Multiplying `zeroExtendMatrix Ω` by `v : Ω → ℝ` computes `zeroExtendVec Ω v`. -/
theorem zeroExtendMatrix_mulVec_eq_zeroExtendVec [DecidableEq I] (Ω : Finset I) (v : Ω → ℝ) :
    zeroExtendMatrix Ω *ᵥ v = zeroExtendVec Ω v := by
  ext i; simp only [mulVec, dotProduct, zeroExtendMatrix_apply, ite_mul, one_mul, zero_mul]
  by_cases hi : i ∈ Ω
  · rw [zeroExtendVec_of_mem Ω v hi]
    refine (Finset.sum_eq_single ⟨i, hi⟩ ?_
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)).trans (by simp)
    intro j _ hj; simp [show i ≠ j.1 from fun h ↦ hj (Subtype.ext h.symm)]
  · rw [zeroExtendVec_eq_zero_of_not_mem Ω v hi]
    exact Finset.sum_eq_zero fun j _ ↦ by
      simp [show i ≠ j.1 from fun h ↦ hi (by subst h; exact j.2)]
/-- Multiplying `restrictMatrix Ω` by `w : I → ℝ` computes `restrictVec Ω w`. -/
theorem restrictMatrix_mulVec_eq_restrictVec [Fintype I] [DecidableEq I] (Ω : Finset I)
    (w : I → ℝ) : restrictMatrix Ω *ᵥ w = restrictVec Ω w := by
  ext j; simp only [mulVec, dotProduct, restrictMatrix_apply, ite_mul, one_mul, zero_mul,
    restrictVec_apply]
  exact (Finset.sum_eq_single j.1 (fun i _ hij ↦ by simp [hij])
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot)).trans (by simp)
/-- Left-inverse identity `R * E = 1` on `Ω`. -/
@[simp] theorem restrictMatrix_mul_zeroExtendMatrix [Fintype I] [DecidableEq I] (Ω : Finset I) :
    restrictMatrix Ω * zeroExtendMatrix Ω = 1 := by
  ext i j; simp only [Matrix.mul_apply, restrictMatrix_apply, zeroExtendMatrix_apply,
    Matrix.one_apply, Subtype.ext_iff]
  by_cases hij : i.1 = j.1
  · simp only [hij, ↓reduceIte]
    exact (Finset.sum_eq_single j.1 (fun x _ hxj ↦ by simp [hxj])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)).trans (by simp)
  · simp only [hij, ↓reduceIte]
    exact Finset.sum_eq_zero fun x _ ↦ by by_cases hxi : x = i.1 <;> [subst hxi; skip] <;> simp [*]
/-- Entrywise formula for the coordinate projector `E * R : Matrix I I ℝ` onto `Ω`. -/
theorem zeroExtendMatrix_mul_restrictMatrix_apply [DecidableEq I] (Ω : Finset I) (i j : I) :
    (zeroExtendMatrix Ω * restrictMatrix Ω) i j = if i = j ∧ i ∈ Ω then 1 else 0 := by
  simp only [Matrix.mul_apply, zeroExtendMatrix_apply, restrictMatrix_apply]
  by_cases h : i = j ∧ i ∈ Ω
  · rcases h with ⟨rfl, hi⟩; simp only [true_and, hi, ↓reduceIte]
    exact (Finset.sum_eq_single ⟨i, hi⟩
      (fun q _ hq ↦ by simp [show i ≠ q.1 from fun heq ↦ hq (Subtype.ext heq.symm)])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)).trans (by simp)
  · simp only [h, ↓reduceIte]
    exact Finset.sum_eq_zero fun q _ ↦ by
      by_cases hiq : i = q.1
      · simp [hiq, show j ≠ q.1 from fun hjq ↦ h ⟨hiq.trans hjq.symm, by rw [hiq]; exact q.2⟩]
      · simp [hiq]
/-- The coordinate projector `zeroExtendMatrix Ω * restrictMatrix Ω` is symmetric and idempotent. -/
theorem isSymm_and_idempotent_zeroExtendMatrix_mul_restrictMatrix [Fintype I] [DecidableEq I]
    (Ω : Finset I) :
    (zeroExtendMatrix Ω * restrictMatrix Ω).IsSymm ∧
      (zeroExtendMatrix Ω * restrictMatrix Ω) * (zeroExtendMatrix Ω * restrictMatrix Ω) =
        zeroExtendMatrix Ω * restrictMatrix Ω :=
  ⟨by rw [IsSymm, transpose_mul, transpose_restrictMatrix, transpose_zeroExtendMatrix], by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (restrictMatrix Ω),
      restrictMatrix_mul_zeroExtendMatrix, Matrix.one_mul]⟩

/-- **Universal principal-submatrix factorization (`R * K * E = K_{ΩΩ}`)**: for any matrix
`K : Matrix I I ℝ` and active subset `Ω : Finset I`, `R * K * E` equals `K_{ΩΩ}`. -/
theorem restrictMatrix_mul_mul_zeroExtendMatrix [Fintype I] [DecidableEq I] (Ω : Finset I)
    (K : Matrix I I ℝ) :
    restrictMatrix Ω * K * zeroExtendMatrix Ω = K.submatrix Subtype.val Subtype.val := by
  ext i j
  have hleft : ∀ q : I, (restrictMatrix Ω * K) i q = K i.1 q := fun q ↦ by
    simp only [Matrix.mul_apply, restrictMatrix_apply, ite_mul, one_mul, zero_mul]
    exact (Finset.sum_eq_single i.1 (fun x _ hxi ↦ by simp [hxi])
      (fun hnot ↦ absurd (Finset.mem_univ _) hnot)).trans (by simp)
  simp only [Matrix.mul_apply, submatrix_apply, hleft, zeroExtendMatrix_apply, mul_ite, mul_one,
    mul_zero]
  exact (Finset.sum_eq_single j.1 (fun q _ hqj ↦ by simp [hqj])
    (fun hnot ↦ absurd (Finset.mem_univ _) hnot)).trans (by simp)
/-- Matrix-vector form of `R * K * E = K_{ΩΩ}`: `(R * K * E) *ᵥ v = K_{ΩΩ} *ᵥ v`. -/
theorem restrictMatrix_mul_mul_zeroExtendMatrix_mulVec [Fintype I] [DecidableEq I] (Ω : Finset I)
    (K : Matrix I I ℝ) (v : Ω → ℝ) :
    (restrictMatrix Ω * K * zeroExtendMatrix Ω) *ᵥ v =
      K.submatrix Subtype.val Subtype.val *ᵥ v := by
  rw [restrictMatrix_mul_mul_zeroExtendMatrix]
/-- Operator-composition form: `restrictVec Ω (K *ᵥ zeroExtendVec Ω v) = K_{ΩΩ} *ᵥ v`. -/
theorem restrictVec_mulVec_zeroExtendVec [Fintype I] [DecidableEq I] (Ω : Finset I)
    (K : Matrix I I ℝ) (v : Ω → ℝ) :
    restrictVec Ω (K *ᵥ zeroExtendVec Ω v) = K.submatrix Subtype.val Subtype.val *ᵥ v := by
  rw [← zeroExtendMatrix_mulVec_eq_zeroExtendVec, ← restrictMatrix_mulVec_eq_restrictVec,
    mulVec_mulVec, mulVec_mulVec, restrictMatrix_mul_mul_zeroExtendMatrix]
/-- Euclidean adjointness: `w ⬝ᵥ zeroExtendVec Ω v = restrictVec Ω w ⬝ᵥ v`. -/
theorem dotProduct_zeroExtendVec_right [Fintype I] [DecidableEq I] (Ω : Finset I) (w : I → ℝ)
    (v : Ω → ℝ) : w ⬝ᵥ zeroExtendVec Ω v = restrictVec Ω w ⬝ᵥ v := by
  rw [← zeroExtendMatrix_mulVec_eq_zeroExtendVec, dotProduct_mulVec, ← mulVec_transpose,
    transpose_zeroExtendMatrix, restrictMatrix_mulVec_eq_restrictVec]
/-- Zero-extension preserves the standard dot product. -/
@[simp] theorem dotProduct_zeroExtendVec [Fintype I] [DecidableEq I] (Ω : Finset I) (u v : Ω → ℝ) :
    zeroExtendVec Ω u ⬝ᵥ zeroExtendVec Ω v = u ⬝ᵥ v := by
  rw [dotProduct_zeroExtendVec_right, restrictVec_zeroExtendVec]
/-- Compatibility of `zeroExtendVec` with `LinearIsometry.piLpExtendByZero` along `Ω ↪ I`. -/
theorem toLp_zeroExtendVec_eq_piLpExtendByZero [Fintype I] [DecidableEq I] (Ω : Finset I)
    (v : EuclideanSpace ℝ Ω) :
    WithLp.toLp 2 (zeroExtendVec Ω v.ofLp) =
      LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Ω)) v := by
  apply WithLp.ofLp_injective 2; ext i
  change zeroExtendVec Ω v.ofLp i =
    (LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Ω)) v).ofLp i
  by_cases hi : i ∈ Ω
  · rw [zeroExtendVec_of_mem Ω v.ofLp hi]
    exact (LinearIsometry.piLpExtendByZero_apply_apply
      (Function.Embedding.subtype (· ∈ Ω)) v ⟨i, hi⟩).symm
  · have hnot : i ∉ Set.range (Function.Embedding.subtype (· ∈ Ω)) := by
      rintro ⟨⟨_, hx⟩, rfl⟩; exact hi hx
    rw [zeroExtendVec_eq_zero_of_not_mem Ω v.ofLp hi,
      LinearIsometry.piLpExtendByZero_apply_eq_zero hnot]
/-- Zero-extension is an `L²` isometry: `‖WithLp.toLp 2 (zeroExtendVec Ω v)‖ = ‖WithLp.toLp 2 v‖`.
-/
@[simp] theorem norm_zeroExtendVec [Fintype I] [DecidableEq I] (Ω : Finset I) (v : Ω → ℝ) :
    ‖WithLp.toLp 2 (zeroExtendVec Ω v)‖ = ‖WithLp.toLp 2 v‖ := by
  simpa using (congrArg norm (toLp_zeroExtendVec_eq_piLpExtendByZero Ω (WithLp.toLp 2 v))).trans
    ((LinearIsometry.piLpExtendByZero 2 ℝ ℝ (Function.Embedding.subtype (· ∈ Ω))).norm_map
      (WithLp.toLp 2 v))
end ZeroExtendAndRestrict

/-! ### 2. Symmetry, Definiteness, Interlacing, and Rotational Eigenvalue Degeneracy -/

section SymmetryAndInterlacing
variable {I : Type*} [Fintype I] [DecidableEq I]
/-- Transposing `R * K * E` swaps `R` and `E = Rᵀ`, yielding `R * Kᵀ * E`. -/
theorem transpose_restrictMatrix_mul_mul_zeroExtendMatrix (Ω : Finset I) (K : Matrix I I ℝ) :
    (restrictMatrix Ω * K * zeroExtendMatrix Ω)ᵀ =
      restrictMatrix Ω * Kᵀ * zeroExtendMatrix Ω := by
  rw [transpose_mul, transpose_mul, transpose_zeroExtendMatrix, transpose_restrictMatrix,
    Matrix.mul_assoc]
/-- `R * K * E` inherits symmetry from `K`. -/
theorem isSymm_restrictMatrix_mul_mul_zeroExtendMatrix (Ω : Finset I) {K : Matrix I I ℝ}
    (hK : K.IsSymm) : (restrictMatrix Ω * K * zeroExtendMatrix Ω).IsSymm := by
  rw [IsSymm, transpose_restrictMatrix_mul_mul_zeroExtendMatrix, hK.eq]
/-- `R * K * E` inherits Hermitian symmetry from `K`. -/
theorem isHermitian_restrictMatrix_mul_mul_zeroExtendMatrix (Ω : Finset I) {K : Matrix I I ℝ}
    (hK : K.IsHermitian) : (restrictMatrix Ω * K * zeroExtendMatrix Ω).IsHermitian :=
  isHermitian_iff_isSymm.mpr
    (isSymm_restrictMatrix_mul_mul_zeroExtendMatrix Ω (isHermitian_iff_isSymm.mp hK))
/-- `R * K * E` inherits positive semidefiniteness from `K`. -/
theorem posSemidef_restrictMatrix_mul_mul_zeroExtendMatrix (Ω : Finset I) {K : Matrix I I ℝ}
    (hK : K.PosSemidef) : (restrictMatrix Ω * K * zeroExtendMatrix Ω).PosSemidef := by
  rw [restrictMatrix_mul_mul_zeroExtendMatrix]; exact hK.submatrix Subtype.val
/-- `R * K * E` inherits strict positive definiteness from `K`. -/
theorem posDef_restrictMatrix_mul_mul_zeroExtendMatrix (Ω : Finset I) {K : Matrix I I ℝ}
    (hK : K.PosDef) : (restrictMatrix Ω * K * zeroExtendMatrix Ω).PosDef := by
  rw [restrictMatrix_mul_mul_zeroExtendMatrix]; exact hK.submatrix Subtype.val_injective
/-- **Cauchy interlacing upper bound for `R * K * E`**. -/
theorem eigenvalues₀_restrictMatrix_mul_mul_zeroExtendMatrix_le {K : Matrix I I ℝ}
    (hK : K.IsHermitian) (Ω : Finset I) (i : Fin (Fintype.card Ω)) :
    (isHermitian_restrictMatrix_mul_mul_zeroExtendMatrix Ω hK).eigenvalues₀ i ≤
      hK.eigenvalues₀
        (Fin.castLE (Fintype.card_le_of_embedding (Function.Embedding.subtype (· ∈ Ω))) i) := by
  have heq : restrictMatrix Ω * K * zeroExtendMatrix Ω =
      K.submatrix (Function.Embedding.subtype (· ∈ Ω)) (Function.Embedding.subtype (· ∈ Ω)) :=
    restrictMatrix_mul_mul_zeroExtendMatrix Ω K
  have heig : (isHermitian_restrictMatrix_mul_mul_zeroExtendMatrix Ω hK).eigenvalues₀ =
      (hK.submatrix (Function.Embedding.subtype (· ∈ Ω))).eigenvalues₀ := by congr!
  rw [heig]; exact hK.eigenvalues₀_submatrix_le (Function.Embedding.subtype (· ∈ Ω)) i
/-- **Cauchy interlacing lower bound for `R * K * E`**. -/
theorem eigenvalues₀_le_eigenvalues₀_restrictMatrix_mul_mul_zeroExtendMatrix
    {K : Matrix I I ℝ} (hK : K.IsHermitian) (Ω : Finset I) (i : Fin (Fintype.card Ω)) :
    hK.eigenvalues₀
        (Fin.cast
          (Nat.add_sub_of_le (Fintype.card_le_of_embedding (Function.Embedding.subtype (· ∈ Ω))))
          (i.addNat (Fintype.card I - Fintype.card Ω))) ≤
      (isHermitian_restrictMatrix_mul_mul_zeroExtendMatrix Ω hK).eigenvalues₀ i := by
  have heq : restrictMatrix Ω * K * zeroExtendMatrix Ω =
      K.submatrix (Function.Embedding.subtype (· ∈ Ω)) (Function.Embedding.subtype (· ∈ Ω)) :=
    restrictMatrix_mul_mul_zeroExtendMatrix Ω K
  have heig : (isHermitian_restrictMatrix_mul_mul_zeroExtendMatrix Ω hK).eigenvalues₀ =
      (hK.submatrix (Function.Embedding.subtype (· ∈ Ω))).eigenvalues₀ := by congr!
  rw [heig]; exact hK.eigenvalues₀_le_eigenvalues₀_submatrix (Function.Embedding.subtype (· ∈ Ω)) i
end SymmetryAndInterlacing

section OrderFourDegeneracy
variable {I : Type*} [Fintype I]
/-- **Order-4 rotational symmetry eigenvalue degeneracy**: if a real symmetric matrix `A` is
invariant under an order-4 permutation `ρ : I ≃ I` (`ρ⁴ = id`) whose half-turn `ρ²` moves at least
one index, then `A` possesses an eigenvalue `lam` with two orthonormal eigenvectors `u, u'`
(`u ⬝ᵥ u' = 0`, principal angle `π / 2`) both having identically zero eigenpair residual. -/
theorem exists_orthonormal_eigenvector_pair_of_order_four_symm {A : Matrix I I ℝ}
    (hA : A.IsHermitian) (ρ : I ≃ I) (hinv : ∀ i j, A (ρ i) (ρ j) = A i j)
    (hord4 : ∀ i, ρ (ρ (ρ (ρ i))) = i) (hne : ∃ i₀ : I, ρ (ρ i₀) ≠ i₀) :
    ∃ (lam : ℝ) (u u' : I → ℝ),
      ‖WithLp.toLp 2 u‖ = 1 ∧ ‖WithLp.toLp 2 u'‖ = 1 ∧ u ⬝ᵥ u' = 0 ∧
      A *ᵥ u = lam • u ∧ A *ᵥ u' = lam • u' ∧
      A *ᵥ u - lam • u = 0 ∧ A *ᵥ u' - lam • u' = 0 := by
  classical
  let b := hA.eigenvectorBasis; obtain ⟨i₀, hi₀⟩ := hne
  have hex : ∃ r : I, ∃ i₁ : I, (b r).ofLp (ρ (ρ i₁)) ≠ (b r).ofLp i₁ := by
    by_contra hall; push Not at hall
    let e₀ : EuclideanSpace ℝ I := EuclideanSpace.single i₀ 1
    have hrepr : e₀.ofLp = ∑ r : I, ⟪b r, e₀⟫ • (b r).ofLp :=
      congrArg (WithLp.linearEquiv 2 ℝ (I → ℝ)) (b.sum_repr' e₀).symm |>.trans
        (map_sum (WithLp.linearEquiv 2 ℝ (I → ℝ)) _ _)
    have heq_val : e₀.ofLp (ρ (ρ i₀)) = e₀.ofLp i₀ := by
      rw [congrFun hrepr (ρ (ρ i₀)), congrFun hrepr i₀]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [hall r i₀]
    linarith [show e₀.ofLp (ρ (ρ i₀)) = 0 by simp [e₀, hi₀], show e₀.ofLp i₀ = 1 by simp [e₀]]
  obtain ⟨r, i₁, hne_r⟩ := hex; let lam := hA.eigenvalues r
  have hrot_eig : ∀ (v : I → ℝ), A *ᵥ v = lam • v → A *ᵥ (v ∘ ρ) = lam • (v ∘ ρ) := fun v hv ↦ by
    ext i; have hi := congrFun hv (ρ i)
    simp only [mulVec, dotProduct, Function.comp_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    rw [← hi, ← Equiv.sum_comp ρ fun j ↦ A (ρ i) j * v j]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hinv i j]
  let w : I → ℝ := fun i ↦ (b r).ofLp i - (b r).ofLp (ρ (ρ i))
  have hw_ne : WithLp.toLp 2 w ≠ 0 := fun h0 ↦
    hne_r (sub_eq_zero.mp (congrFun (congrArg (WithLp.ofLp (p := 2)) h0) i₁)).symm
  have hw_odd : ∀ i, w (ρ (ρ i)) = -w i := fun i ↦ by dsimp only [w]; rw [hord4 i]; ring
  have hw_eig : A *ᵥ w = lam • w := by
    have hb0 := hA.mulVec_eigenvectorBasis r; have hb2 := hrot_eig _ (hrot_eig _ hb0)
    change A *ᵥ ((b r).ofLp - (((b r).ofLp ∘ ρ) ∘ ρ)) = lam • ((b r).ofLp - (((b r).ofLp ∘ ρ) ∘ ρ))
    rw [mulVec_sub, hb0, hb2, smul_sub]
  let nw : ℝ := ‖WithLp.toLp 2 w‖; have hnw_pos : 0 < nw := norm_pos_iff.mpr hw_ne
  let u : I → ℝ := nw⁻¹ • w; let u' : I → ℝ := u ∘ ρ
  have hu_norm : ‖WithLp.toLp 2 u‖ = 1 := by
    change ‖nw⁻¹ • WithLp.toLp 2 w‖ = 1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnw_pos), inv_mul_cancel₀ hnw_pos.ne']
  have hu'_norm : ‖WithLp.toLp 2 u'‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    have hu_sq : ‖WithLp.toLp 2 u‖ ^ 2 = 1 := by rw [hu_norm, one_pow]
    rw [one_pow, ← hu_sq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    exact Equiv.sum_comp ρ fun j ↦ (u j) ^ 2
  have hu_odd : ∀ i, u (ρ (ρ i)) = -u i := fun i ↦ by simp [u, hw_odd i]
  have horth : u ⬝ᵥ u' = 0 := by
    have hsum : ∑ i : I, u i * u (ρ i) = -(∑ i : I, u i * u (ρ i)) := by
      calc ∑ i : I, u i * u (ρ i)
          = ∑ i : I, u (ρ i) * u (ρ (ρ i)) := (Equiv.sum_comp ρ fun j ↦ u j * u (ρ j)).symm
        _ = ∑ i : I, -(u i * u (ρ i)) := Finset.sum_congr rfl fun i _ ↦ by rw [hu_odd i]; ring
        _ = -(∑ i : I, u i * u (ρ i)) := by rw [Finset.sum_neg_distrib]
    change ∑ i : I, u i * u (ρ i) = 0; linarith
  have hu_eig : A *ᵥ u = lam • u := by
    change A *ᵥ (nw⁻¹ • w) = lam • (nw⁻¹ • w); rw [mulVec_smul, hw_eig, smul_comm]
  have hu'_eig : A *ᵥ u' = lam • u' := hrot_eig u hu_eig
  exact ⟨lam, u, u', hu_norm, hu'_norm, horth, hu_eig, hu'_eig,
    sub_eq_zero.mpr hu_eig, sub_eq_zero.mpr hu'_eig⟩
end OrderFourDegeneracy

/-! ### 3. Masked Tensor-Grid Covariance, Bounding-Box FFT, and Lanczos Invariance -/

namespace TensorGrid
section MaskedOperator

/-- Masked stationary covariance matrix `K_{ΩΩ}` on `Ω : Finset (GridIdx grid)`. -/
def maskedCovMatrix {d : ℕ} (grid : TensorGrid d) (Ω : Finset (GridIdx grid))
    (c : (Fin d → ℝ) → ℝ) : Matrix Ω Ω ℝ :=
  (grid.stationaryCovMatrix c).submatrix Subtype.val Subtype.val
theorem maskedCovMatrix_def {d : ℕ} (grid : TensorGrid d) (Ω : Finset (GridIdx grid))
    (c : (Fin d → ℝ) → ℝ) :
    grid.maskedCovMatrix Ω c =
      (grid.stationaryCovMatrix c).submatrix Subtype.val Subtype.val := by rfl
@[simp, grind =] theorem maskedCovMatrix_apply {d : ℕ} (grid : TensorGrid d)
    (Ω : Finset (GridIdx grid)) (c : (Fin d → ℝ) → ℝ) (i j : Ω) :
    grid.maskedCovMatrix Ω c i j = c (grid.cellPoint i.1 - grid.cellPoint j.1) := by rfl
/-- Exact matrix factorization `R * K * E = K_{ΩΩ}` for `grid.stationaryCovMatrix c`. -/
theorem restrictMatrix_mul_stationaryCovMatrix_mul_zeroExtendMatrix {d : ℕ} (grid : TensorGrid d)
    (Ω : Finset (GridIdx grid)) (c : (Fin d → ℝ) → ℝ) :
    restrictMatrix Ω * grid.stationaryCovMatrix c * zeroExtendMatrix Ω =
      grid.maskedCovMatrix Ω c :=
  restrictMatrix_mul_mul_zeroExtendMatrix Ω (grid.stationaryCovMatrix c)
/-- Exact vector-level factorization:
`restrictVec Ω (grid.stationaryCovMatrix c *ᵥ zeroExtendVec Ω v) = grid.maskedCovMatrix Ω c *ᵥ v`.
-/
theorem restrictVec_stationaryCovMatrix_mulVec_zeroExtendVec {d : ℕ} (grid : TensorGrid d)
    (Ω : Finset (GridIdx grid)) (c : (Fin d → ℝ) → ℝ) (v : Ω → ℝ) :
    restrictVec Ω (grid.stationaryCovMatrix c *ᵥ zeroExtendVec Ω v) =
      grid.maskedCovMatrix Ω c *ᵥ v :=
  restrictVec_mulVec_zeroExtendVec Ω (grid.stationaryCovMatrix c) v

/-- Piecewise-constant Galerkin mass matrix `M_Ω = V • 1` on `Ω`. -/
def maskedMassMatrix {d : ℕ} (grid : TensorGrid d) (Ω : Finset (GridIdx grid)) : Matrix Ω Ω ℝ :=
  (grid.massMatrix).submatrix Subtype.val Subtype.val
theorem maskedMassMatrix_def {d : ℕ} (grid : TensorGrid d) (Ω : Finset (GridIdx grid)) :
    grid.maskedMassMatrix Ω = (grid.massMatrix).submatrix Subtype.val Subtype.val := by rfl
@[simp, grind =] theorem maskedMassMatrix_apply {d : ℕ} (grid : TensorGrid d)
    (Ω : Finset (GridIdx grid)) (i j : Ω) :
    grid.maskedMassMatrix Ω i j = if i = j then grid.cellVolume else 0 := by
  rw [maskedMassMatrix_def, submatrix_apply, massMatrix_apply]
  by_cases hij : i = j <;> [subst hij; simp [hij, show i.1 ≠ j.1 from fun h ↦ hij (Subtype.ext h)]]
  simp
/-- Piecewise-constant Galerkin covariance matrix `G_Ω = V^2 • K_{ΩΩ}` on `Ω`. -/
def maskedGalerkinCovMatrix {d : ℕ} (grid : TensorGrid d) (Ω : Finset (GridIdx grid))
    (c : (Fin d → ℝ) → ℝ) : Matrix Ω Ω ℝ :=
  (grid.galerkinCovMatrix (grid.stationaryCovMatrix c)).submatrix Subtype.val Subtype.val
theorem maskedGalerkinCovMatrix_def {d : ℕ} (grid : TensorGrid d) (Ω : Finset (GridIdx grid))
    (c : (Fin d → ℝ) → ℝ) :
    grid.maskedGalerkinCovMatrix Ω c =
      (grid.galerkinCovMatrix (grid.stationaryCovMatrix c)).submatrix Subtype.val Subtype.val := by
  exact (rfl : grid.maskedGalerkinCovMatrix Ω c = _)
@[simp, grind =] theorem maskedGalerkinCovMatrix_apply {d : ℕ} (grid : TensorGrid d)
    (Ω : Finset (GridIdx grid)) (c : (Fin d → ℝ) → ℝ) (i j : Ω) :
    grid.maskedGalerkinCovMatrix Ω c i j = grid.cellVolume ^ 2 * grid.maskedCovMatrix Ω c i j := by
  rfl
/-- On any masked subset `Ω` of an equispaced tensor grid, `G_Ω u = μ M_Ω u` reduces to
`K_{ΩΩ} u = (μ / V) u`. -/
theorem maskedGalerkinCovMatrix_mulVec_eq_smul_maskedMassMatrix_iff {d : ℕ} (grid : TensorGrid d)
    (Ω : Finset (GridIdx grid)) (c : (Fin d → ℝ) → ℝ) (u : Ω → ℝ) (μ : ℝ) :
    grid.maskedGalerkinCovMatrix Ω c *ᵥ u = μ • (grid.maskedMassMatrix Ω *ᵥ u) ↔
      grid.maskedCovMatrix Ω c *ᵥ u = (μ / grid.cellVolume) • u := by
  have hV : grid.cellVolume ≠ 0 := grid.cellVolume_pos.ne'
  have hM : grid.maskedMassMatrix Ω = grid.cellVolume • (1 : Matrix Ω Ω ℝ) := by
    ext i j; simp [Matrix.one_apply]
  have hG : grid.maskedGalerkinCovMatrix Ω c = grid.cellVolume ^ 2 • grid.maskedCovMatrix Ω c := by
    ext i j; rfl
  rw [hG, hM, smul_mulVec, smul_mulVec, one_mulVec]
  constructor <;> intro h <;> ext j <;> have hj := congrFun h j <;>
    simp only [Pi.smul_apply, smul_eq_mul] at hj ⊢
  · calc (grid.maskedCovMatrix Ω c *ᵥ u) j
        = (grid.cellVolume ^ 2 * (grid.maskedCovMatrix Ω c *ᵥ u) j) / grid.cellVolume ^ 2 := by
            field_simp
      _ = (μ * (grid.cellVolume * u j)) / grid.cellVolume ^ 2 := by rw [hj]
      _ = μ / grid.cellVolume * u j := by field_simp
  · rw [hj]; field_simp

/-- If `c` is even, `grid.maskedCovMatrix Ω c` is symmetric for every mask `Ω`. -/
theorem maskedCovMatrix_isSymm_of_even {d : ℕ} (grid : TensorGrid d) (Ω : Finset (GridIdx grid))
    {c : (Fin d → ℝ) → ℝ} (hc : ∀ x, c (-x) = c x) : (grid.maskedCovMatrix Ω c).IsSymm := by
  rw [← restrictMatrix_mul_stationaryCovMatrix_mul_zeroExtendMatrix]
  exact isSymm_restrictMatrix_mul_mul_zeroExtendMatrix Ω
    (grid.stationaryCovMatrix_isSymm_of_even hc)
/-- If `c` is even, `grid.maskedCovMatrix Ω c` is Hermitian for every mask `Ω`. -/
theorem maskedCovMatrix_isHermitian_of_even {d : ℕ} (grid : TensorGrid d)
    (Ω : Finset (GridIdx grid)) {c : (Fin d → ℝ) → ℝ} (hc : ∀ x, c (-x) = c x) :
    (grid.maskedCovMatrix Ω c).IsHermitian :=
  isHermitian_iff_isSymm.mpr (grid.maskedCovMatrix_isSymm_of_even Ω hc)
/-- `grid.maskedCovMatrix Ω c` inherits PSD from difference-positive-definite `c`. -/
theorem maskedCovMatrix_posSemidef_of_isPositiveDefiniteSub {d : ℕ} (grid : TensorGrid d)
    (Ω : Finset (GridIdx grid)) {c : (Fin d → ℝ) → ℝ}
    (hc : TauCeti.IsPositiveDefiniteSub (fun x : Fin d → ℝ ↦ (c x : ℂ))) :
    (grid.maskedCovMatrix Ω c).PosSemidef :=
  (grid.stationaryCovMatrix_posSemidef_of_isPositiveDefiniteSub hc).submatrix Subtype.val
/-- `grid.maskedCovMatrix Ω c` inherits strict PD from strictly difference-PD `c`. -/
theorem maskedCovMatrix_posDef_of_isStrictlyPositiveDefiniteSub {d : ℕ} (grid : TensorGrid d)
    (Ω : Finset (GridIdx grid)) {c : (Fin d → ℝ) → ℝ}
    (hc : TauCeti.IsStrictlyPositiveDefiniteSub (fun x : Fin d → ℝ ↦ (c x : ℂ))) :
    (grid.maskedCovMatrix Ω c).PosDef :=
  (grid.stationaryCovMatrix_posDef_of_isStrictlyPositiveDefiniteSub hc).submatrix
    Subtype.val_injective
/-- Total variance on a masked domain: `trace (grid.maskedCovMatrix Ω c) = Ω.card * c 0`. -/
theorem maskedCovMatrix_trace {d : ℕ} (grid : TensorGrid d) (Ω : Finset (GridIdx grid))
    (c : (Fin d → ℝ) → ℝ) : (grid.maskedCovMatrix Ω c).trace = (Ω.card : ℝ) * c 0 := by
  change (∑ i : Ω, grid.maskedCovMatrix Ω c i i) = _; simp
/-- `N_Ω`-normalized eigenvalue sum: dividing the eigenvalue sum of `grid.maskedCovMatrix Ω c` by
`Ω.card` yields the mask-independent pointwise variance `c 0`. -/
theorem sum_eigenvalues_maskedCovMatrix_div_card {d : ℕ} (grid : TensorGrid d)
    {Ω : Finset (GridIdx grid)} (hΩ : Ω.Nonempty) {c : (Fin d → ℝ) → ℝ}
    (hKΩ : (grid.maskedCovMatrix Ω c).PosSemidef) :
    (∑ r : Ω, hKΩ.isHermitian.eigenvalues r) / (Ω.card : ℝ) = c 0 := by
  have hcard : (Ω.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hΩ.card_pos.ne'
  rw [← posSemidef_trace_eq_sum_eigenvalues hKΩ, grid.maskedCovMatrix_trace,
    mul_div_cancel_left₀ _ hcard]

private lemma stationaryCovMatrix_eq_multiToeplitz_aux {d : ℕ} (grid : TensorGrid d)
    (c : (Fin d → ℝ) → ℝ) :
    grid.stationaryCovMatrix c =
      Matrix.multiToeplitz grid.shape (fun z ↦ c (fun k ↦ (z k : ℝ) * grid.spacing k)) := by
  ext i j; simp only [stationaryCovMatrix_apply, multiToeplitz_apply]
  congr 1; ext k; simp only [Pi.sub_apply, cellPoint_apply, Int.cast_sub, Int.cast_natCast]; ring

/-- **Masked Bounding-Box FFT Theorem**: for any mask `Ω` and bounding-box padding `M` with
`∀ k, 2 * grid.shape k - 1 ≤ M k` (independent of `Ω`!), `(K_{ΩΩ} *ᵥ v) j` equals the bounding-box
`ZMod.piVarIDFT` of the kernel spectrum times the `ZMod.piVarDFT` of `zeroExtendVec Ω v`. -/
theorem maskedCovMatrix_mulVec_eq_piVarIDFT {d : ℕ} (grid : TensorGrid d)
    (Ω : Finset (GridIdx grid)) {M : Fin d → ℕ} [∀ k, NeZero (M k)]
    (hM : ∀ k, 2 * grid.shape k - 1 ≤ M k) (c : (Fin d → ℝ) → ℝ) (v : Ω → ℝ) (j : Ω) :
    ((grid.maskedCovMatrix Ω c *ᵥ v) j : ℂ) =
      ZMod.piVarIDFT M
        (fun m ↦ ZMod.piVarDFT M (fun s ↦ (ZMod.toeplitzEmbedKernel (R := ℝ) grid.shape M
            (fun z ↦ c (fun k ↦ (z k : ℝ) * grid.spacing k)) s : ℂ)) m *
          ZMod.piVarDFT M (fun s ↦ (ZMod.zeroPad (R := ℝ) grid.shape M
            (zeroExtendVec Ω v) s : ℂ)) m)
        (fun k ↦ ((j.1 k).val : ZMod (M k))) := by
  rw [← restrictVec_stationaryCovMatrix_mulVec_zeroExtendVec, restrictVec_apply,
    stationaryCovMatrix_eq_multiToeplitz_aux]
  exact Matrix.multiToeplitz_mulVec_ofReal_eq_piVarIDFT hM
    (fun z ↦ c (fun k ↦ (z k : ℝ) * grid.spacing k)) (zeroExtendVec Ω v) j.1
/-- **Even-Kernel Masked Bounding-Box FFT Theorem**: when `c` is even, `(grid.maskedCovMatrix Ω c
*ᵥ v) j` is evaluated via the purely real bounding-box circulant spectrum. -/
theorem maskedCovMatrix_mulVec_eq_piVarIDFT_of_even {d : ℕ} (grid : TensorGrid d)
    (Ω : Finset (GridIdx grid)) {M : Fin d → ℕ} [∀ k, NeZero (M k)]
    (hM : ∀ k, 2 * grid.shape k - 1 ≤ M k) {c : (Fin d → ℝ) → ℝ} (hc : ∀ x, c (-x) = c x)
    (v : Ω → ℝ) (j : Ω) :
    ((grid.maskedCovMatrix Ω c *ᵥ v) j : ℂ) =
      ZMod.piVarIDFT M
        (fun m ↦ ((ZMod.piVarDFT M (fun s ↦ (ZMod.toeplitzEmbedKernel (R := ℝ) grid.shape M
            (fun z ↦ c (fun k ↦ (z k : ℝ) * grid.spacing k)) s : ℂ)) m).re : ℂ) *
          ZMod.piVarDFT M (fun s ↦ (ZMod.zeroPad (R := ℝ) grid.shape M
            (zeroExtendVec Ω v) s : ℂ)) m)
        (fun k ↦ ((j.1 k).val : ZMod (M k))) := by
  have hev : Function.Even (fun z : Fin d → ℤ ↦ c (fun k ↦ (z k : ℝ) * grid.spacing k)) :=
    fun z ↦ by
      dsimp only; rw [← hc (fun k ↦ (z k : ℝ) * grid.spacing k)]
      exact congrArg c (funext fun k ↦ by simp)
  rw [← restrictVec_stationaryCovMatrix_mulVec_zeroExtendVec, restrictVec_apply,
    stationaryCovMatrix_eq_multiToeplitz_aux]
  exact Matrix.multiToeplitz_mulVec_ofReal_eq_piVarIDFT_of_even hM hev (zeroExtendVec Ω v) j.1
/-- **Radix-2 Cooley--Tukey Masked Bounding-Box FFT Theorem**: on dyadic moduli `2 ^ K k` with
`∀ k, 2 * grid.shape k - 1 ≤ 2 ^ K k`, `(grid.maskedCovMatrix Ω c *ᵥ v) j` evaluates via separable
`ZMod.piVarRadix2FFT K` and `ZMod.piVarRadix2IFFT K` at mask-independent operation count
`ZMod.piVarRadix2OpCount K`. -/
theorem maskedCovMatrix_mulVec_eq_piVarRadix2IFFT {d : ℕ} (grid : TensorGrid d)
    (Ω : Finset (GridIdx grid)) {K : Fin d → ℕ} (hK : ∀ k, 2 * grid.shape k - 1 ≤ 2 ^ K k)
    (c : (Fin d → ℝ) → ℝ) (v : Ω → ℝ) (j : Ω) :
    ((grid.maskedCovMatrix Ω c *ᵥ v) j : ℂ) =
      ZMod.piVarRadix2IFFT K
        (fun m ↦ ZMod.piVarRadix2FFT K (fun s ↦ (ZMod.toeplitzEmbedKernel (R := ℝ) grid.shape
            (fun k ↦ 2 ^ K k) (fun z ↦ c (fun k ↦ (z k : ℝ) * grid.spacing k)) s : ℂ)) m *
          ZMod.piVarRadix2FFT K (fun s ↦ (ZMod.zeroPad (R := ℝ) grid.shape (fun k ↦ 2 ^ K k)
            (zeroExtendVec Ω v) s : ℂ)) m)
        (fun k ↦ ((j.1 k).val : ZMod (2 ^ K k))) := by
  simp only [ZMod.piVarRadix2IFFT_eq_piVarIDFT, ZMod.piVarRadix2FFT_eq_piVarDFT]
  exact grid.maskedCovMatrix_mulVec_eq_piVarIDFT Ω hK c v j

/-- Matrix-free real masked operator `(Ω → ℝ) → (Ω → ℝ)` via bounding-box `ZMod.piVarIDFT`. -/
noncomputable def maskedFFTMatvec {d : ℕ} (grid : TensorGrid d) (Ω : Finset (GridIdx grid))
    (M : Fin d → ℕ) [∀ k, NeZero (M k)] (c : (Fin d → ℝ) → ℝ) (v : Ω → ℝ) (j : Ω) : ℝ :=
  (ZMod.piVarIDFT M (fun m ↦
    ZMod.piVarDFT M (fun s ↦ (ZMod.toeplitzEmbedKernel (R := ℝ) grid.shape M
      (fun z ↦ c (fun k ↦ (z k : ℝ) * grid.spacing k)) s : ℂ)) m *
    ZMod.piVarDFT M (fun s ↦ (ZMod.zeroPad (R := ℝ) grid.shape M (zeroExtendVec Ω v) s : ℂ)) m)
    (fun k ↦ ((j.1 k).val : ZMod (M k)))).re
theorem maskedFFTMatvec_def {d : ℕ} (grid : TensorGrid d) (Ω : Finset (GridIdx grid))
    (M : Fin d → ℕ) [∀ k, NeZero (M k)] (c : (Fin d → ℝ) → ℝ) (v : Ω → ℝ) :
    grid.maskedFFTMatvec Ω M c v = fun j ↦ (ZMod.piVarIDFT M (fun m ↦
      ZMod.piVarDFT M (fun s ↦ (ZMod.toeplitzEmbedKernel (R := ℝ) grid.shape M
        (fun z ↦ c (fun k ↦ (z k : ℝ) * grid.spacing k)) s : ℂ)) m *
      ZMod.piVarDFT M (fun s ↦ (ZMod.zeroPad (R := ℝ) grid.shape M (zeroExtendVec Ω v) s : ℂ)) m)
      (fun k ↦ ((j.1 k).val : ZMod (M k)))).re := by rfl
@[simp, grind =] theorem maskedFFTMatvec_apply {d : ℕ} (grid : TensorGrid d)
    (Ω : Finset (GridIdx grid)) (M : Fin d → ℕ) [∀ k, NeZero (M k)] (c : (Fin d → ℝ) → ℝ)
    (v : Ω → ℝ) (j : Ω) :
    grid.maskedFFTMatvec Ω M c v j = (ZMod.piVarIDFT M (fun m ↦
      ZMod.piVarDFT M (fun s ↦ (ZMod.toeplitzEmbedKernel (R := ℝ) grid.shape M
        (fun z ↦ c (fun k ↦ (z k : ℝ) * grid.spacing k)) s : ℂ)) m *
      ZMod.piVarDFT M (fun s ↦ (ZMod.zeroPad (R := ℝ) grid.shape M (zeroExtendVec Ω v) s : ℂ)) m)
      (fun k ↦ ((j.1 k).val : ZMod (M k)))).re := by rfl
/-- Exact operator agreement `grid.maskedFFTMatvec Ω M c v = grid.maskedCovMatrix Ω c *ᵥ v`. -/
theorem maskedFFTMatvec_eq_maskedCovMatrix_mulVec {d : ℕ} (grid : TensorGrid d)
    (Ω : Finset (GridIdx grid)) {M : Fin d → ℕ} [∀ k, NeZero (M k)]
    (hM : ∀ k, 2 * grid.shape k - 1 ≤ M k) (c : (Fin d → ℝ) → ℝ) (v : Ω → ℝ) :
    grid.maskedFFTMatvec Ω M c v = grid.maskedCovMatrix Ω c *ᵥ v := by
  ext j; simpa [maskedFFTMatvec_apply] using
    (congrArg Complex.re (grid.maskedCovMatrix_mulVec_eq_piVarIDFT Ω hM c v j)).symm

/-- **Bounding-box eigenvalue interlacing upper bound** for `grid.maskedCovMatrix Ω c`. -/
theorem maskedCovMatrix_eigenvalues₀_le {d : ℕ} (grid : TensorGrid d) (Ω : Finset (GridIdx grid))
    {c : (Fin d → ℝ) → ℝ} (hc : ∀ x, c (-x) = c x) (i : Fin (Fintype.card Ω)) :
    (grid.maskedCovMatrix_isHermitian_of_even Ω hc).eigenvalues₀ i ≤
      (grid.stationaryCovMatrix_isHermitian_of_even hc).eigenvalues₀
        (Fin.castLE (Fintype.card_le_of_embedding (Function.Embedding.subtype (· ∈ Ω))) i) :=
  (grid.stationaryCovMatrix_isHermitian_of_even hc).eigenvalues₀_submatrix_le
    (Function.Embedding.subtype (· ∈ Ω)) i
/-- **Bounding-box eigenvalue interlacing lower bound** for `grid.maskedCovMatrix Ω c`. -/
theorem le_maskedCovMatrix_eigenvalues₀ {d : ℕ} (grid : TensorGrid d) (Ω : Finset (GridIdx grid))
    {c : (Fin d → ℝ) → ℝ} (hc : ∀ x, c (-x) = c x) (i : Fin (Fintype.card Ω)) :
    (grid.stationaryCovMatrix_isHermitian_of_even hc).eigenvalues₀
        (Fin.cast
          (Nat.add_sub_of_le (Fintype.card_le_of_embedding (Function.Embedding.subtype (· ∈ Ω))))
          (i.addNat (Fintype.card (GridIdx grid) - Fintype.card Ω))) ≤
      (grid.maskedCovMatrix_isHermitian_of_even Ω hc).eigenvalues₀ i :=
  (grid.stationaryCovMatrix_isHermitian_of_even hc).eigenvalues₀_le_eigenvalues₀_submatrix
    (Function.Embedding.subtype (· ∈ Ω)) i

/-- **Masked Lanczos Rayleigh--Ritz substitution invariance**: dense Lanczos on
`grid.maskedCovMatrix Ω c` and matrix-free bounding-box FFT Lanczos (`grid.maskedFFTMatvec Ω M c`)
produce identical Hermitian tridiagonal Ritz matrices, sorted Ritz values, Ritz vectors, and
Rayleigh--Ritz residual norms. -/
theorem maskedFFTMatvec_symmetric_ritz_invariant {d : ℕ} (grid : TensorGrid d)
    (Ω : Finset (GridIdx grid)) {M : Fin d → ℕ} [∀ k, NeZero (M k)]
    (hM : ∀ k, 2 * grid.shape k - 1 ≤ M k) {c : (Fin d → ℝ) → ℝ} (hc : ∀ x, c (-x) = c x)
    {v₀ : EuclideanSpace ℝ Ω} (hv₀ : v₀ ≠ 0) {k : ℕ} (hk : 0 < k)
    (hnd : ∀ j, j + 1 < k →
      arnoldiSubdiag (fun v ↦ WithLp.toLp 2 (grid.maskedCovMatrix Ω c *ᵥ v.ofLp)) v₀ j ≠ 0) :
    let L_dense := fun v : EuclideanSpace ℝ Ω ↦
      WithLp.toLp 2 (grid.maskedCovMatrix Ω c *ᵥ v.ofLp)
    let L_fft := fun v : EuclideanSpace ℝ Ω ↦
      WithLp.toLp 2 (grid.maskedFFTMatvec Ω M c v.ofLp)
    let H₁ := arnoldiH L_dense v₀ k
    let H₂ := arnoldiH L_fft v₀ k
    H₁ = H₂ ∧ H₁.IsHermitian ∧ H₂.IsHermitian ∧
      ∀ (hH₁ : H₁.IsHermitian) (hH₂ : H₂.IsHermitian),
        hH₁.eigenvalues₀ = hH₂.eigenvalues₀ ∧
        ∀ i : Fin k,
          arnoldiQ L_dense v₀ k *ᵥ ⇑(hH₁.eigenvectorBasis i) =
            arnoldiQ L_fft v₀ k *ᵥ ⇑(hH₂.eigenvectorBasis i) ∧
          (grid.maskedCovMatrix Ω c *ᵥ (arnoldiQ L_dense v₀ k *ᵥ ⇑(hH₁.eigenvectorBasis i))) -
              hH₁.eigenvalues i • (arnoldiQ L_dense v₀ k *ᵥ ⇑(hH₁.eigenvectorBasis i)) =
            grid.maskedFFTMatvec Ω M c (arnoldiQ L_fft v₀ k *ᵥ ⇑(hH₂.eigenvectorBasis i)) -
              hH₂.eigenvalues i • (arnoldiQ L_fft v₀ k *ᵥ ⇑(hH₂.eigenvectorBasis i)) ∧
          ‖WithLp.toLp 2
              ((grid.maskedCovMatrix Ω c *ᵥ (arnoldiQ L_dense v₀ k *ᵥ ⇑(hH₁.eigenvectorBasis i))) -
                hH₁.eigenvalues i • (arnoldiQ L_dense v₀ k *ᵥ ⇑(hH₁.eigenvectorBasis i)))‖ =
            |arnoldiSubdiag L_dense v₀ (k - 1)| *
              |(hH₁.eigenvectorBasis i) ⟨k - 1, Nat.sub_lt hk one_pos⟩| *
              ‖arnoldiBasis L_dense v₀ k‖ :=
  symmetric_ritz_substitution_invariant (grid.maskedCovMatrix_isSymm_of_even Ω hc)
    (fun _ ↦ rfl) (fun v ↦ grid.maskedFFTMatvec_eq_maskedCovMatrix_mulVec Ω hM c v) hv₀ hk hnd
end MaskedOperator

/-! ### 4. Concrete Paper Masked Domains on `grid48x48` and `grid2x3` Masked FFT Witness -/

section ConcretePaperMasks

private noncomputable def mkGrid48 (a b : Fin 48) : GridIdx grid48x48 :=
  fun k ↦ if hk : k.val = 0 then
    ⟨a.val, by
      have ha := a.isLt; have h0 : k = 0 := Fin.ext hk; rw [h0, grid48x48_shape 0]; exact ha⟩
  else
    ⟨b.val, by
      have hb := b.isLt; have h1 : k = 1 := Fin.ext (by have := k.isLt; omega)
      rw [h1, grid48x48_shape 1]; exact hb⟩
@[simp] private lemma mkGrid48_zero_val (a b : Fin 48) : (mkGrid48 a b 0).val = a.val := rfl
@[simp] private lemma mkGrid48_one_val (a b : Fin 48) : (mkGrid48 a b 1).val = b.val := rfl
private noncomputable def grid48Equiv : GridIdx grid48x48 ≃ Fin 48 × Fin 48 where
  toFun i := (⟨(i 0).val, by change (i 0).val < grid48x48.shape 0; exact (i 0).isLt⟩,
              ⟨(i 1).val, by change (i 1).val < grid48x48.shape 1; exact (i 1).isLt⟩)
  invFun p := mkGrid48 p.1 p.2
  left_inv i := funext fun k ↦ Fin.ext (by fin_cases k <;> rfl)
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext (Fin.ext rfl) (Fin.ext rfl)

/-- The L-shaped domain mask on `grid48x48` (`48 × 48` bounding box, one quadrant removed). -/
noncomputable def lShapeMask : Finset (GridIdx grid48x48) :=
  Finset.univ.filter fun i ↦ (i 0).val < 24 ∨ (i 1).val < 24
theorem lShapeMask_def :
    lShapeMask = Finset.univ.filter fun i : GridIdx grid48x48 ↦
      (i 0).val < 24 ∨ (i 1).val < 24 := by rfl
@[simp, grind =] theorem mem_lShapeMask (i : GridIdx grid48x48) :
    i ∈ lShapeMask ↔ (i 0).val < 24 ∨ (i 1).val < 24 := by simp [lShapeMask_def]
/-- Removed-quadrant characterization `i ∈ lShapeMask ↔ ¬ (24 ≤ (i 0).val ∧ 24 ≤ (i 1).val)`. -/
theorem mem_lShapeMask_iff_not_quadrant (i : GridIdx grid48x48) :
    i ∈ lShapeMask ↔ ¬ (24 ≤ (i 0).val ∧ 24 ≤ (i 1).val) := by rw [mem_lShapeMask]; omega
/-- Exact active cell count `lShapeMask.card = 1728` reported in Table 1 of `arXiv:2609.26459`. -/
theorem card_lShapeMask : lShapeMask.card = 1728 := by
  have hcompl : (lShapeMaskᶜ).card = 576 := by
    have hbij : (lShapeMaskᶜ).card = (Finset.univ : Finset (Fin 24 × Fin 24)).card := by
      refine Finset.card_bij
        (fun i _ ↦ (⟨(grid48Equiv i).1.val - 24, by have := (grid48Equiv i).1.isLt; omega⟩,
                    ⟨(grid48Equiv i).2.val - 24, by have := (grid48Equiv i).2.isLt; omega⟩))
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [lShapeMask_def, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or, not_lt] at hi₁ hi₂
        have h0 : (i₁ 0).val - 24 = (i₂ 0).val - 24 :=
          congrArg (fun p : Fin 24 × Fin 24 ↦ p.1.val) heq
        have h1 : (i₁ 1).val - 24 = (i₂ 1).val - 24 :=
          congrArg (fun p : Fin 24 × Fin 24 ↦ p.2.val) heq
        apply grid48Equiv.injective
        exact Prod.ext (Fin.ext (by change (i₁ 0).val = (i₂ 0).val; omega))
          (Fin.ext (by change (i₁ 1).val = (i₂ 1).val; omega))
      · intro ⟨a, b⟩ _
        refine ⟨mkGrid48 ⟨24 + a.val, by omega⟩ ⟨24 + b.val, by omega⟩, ?_, ?_⟩
        · simp only [lShapeMask_def, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ,
            true_and, not_or, not_lt, mkGrid48_zero_val, mkGrid48_one_val]; omega
        · exact Prod.ext (Fin.ext (by change (24 + a.val) - 24 = a.val; omega))
            (Fin.ext (by change (24 + b.val) - 24 = b.val; omega))
    rw [hbij]; simp
  have htot := Finset.card_add_card_compl lShapeMask
  rw [card_gridIdx, grid48x48_cellCount, hcompl] at htot; linarith
/-- Exact `75%` bounding-box occupancy of `lShapeMask`: `1728 / 2304 = 3 / 4`. -/
theorem card_lShapeMask_div_cellCount :
    (lShapeMask.card : ℝ) / (grid48x48.cellCount : ℝ) = 3 / 4 := by
  rw [card_lShapeMask, grid48x48_cellCount]; norm_num

/-- The circular-cutout mask on `grid48x48`, removing the central disk of radius `1 / 4` (`12` grid
cells) at cell midpoints `((i_k + 1 / 2) / 48)`. -/
noncomputable def circularCutoutMask : Finset (GridIdx grid48x48) :=
  Finset.univ.filter fun i ↦
    576 ≤ (2 * ((i 0).val : ℤ) - 47) ^ 2 + (2 * ((i 1).val : ℤ) - 47) ^ 2
theorem circularCutoutMask_def :
    circularCutoutMask = Finset.univ.filter fun i : GridIdx grid48x48 ↦
      576 ≤ (2 * ((i 0).val : ℤ) - 47) ^ 2 + (2 * ((i 1).val : ℤ) - 47) ^ 2 := by rfl
@[simp, grind =] theorem mem_circularCutoutMask (i : GridIdx grid48x48) :
    i ∈ circularCutoutMask ↔
      576 ≤ (2 * ((i 0).val : ℤ) - 47) ^ 2 + (2 * ((i 1).val : ℤ) - 47) ^ 2 := by
  simp [circularCutoutMask_def]
/-- Cell-center geometric characterization `(1 / 4)^2 ≤ (x_c - 1 / 2)^2 + (y_c - 1 / 2)^2`. -/
theorem mem_circularCutoutMask_iff_cellCenter (i : GridIdx grid48x48) :
    i ∈ circularCutoutMask ↔
      (1 / 4 : ℝ) ^ 2 ≤
        ((((i 0).val : ℝ) + 1 / 2) / 48 - 1 / 2) ^ 2 +
          ((((i 1).val : ℝ) + 1 / 2) / 48 - 1 / 2) ^ 2 := by
  rw [mem_circularCutoutMask]
  have hcast :
      (576 : ℝ) ≤ (2 * ((i 0).val : ℝ) - 47) ^ 2 + (2 * ((i 1).val : ℝ) - 47) ^ 2 ↔
        (1 / 4 : ℝ) ^ 2 ≤
          ((((i 0).val : ℝ) + 1 / 2) / 48 - 1 / 2) ^ 2 +
            ((((i 1).val : ℝ) + 1 / 2) / 48 - 1 / 2) ^ 2 :=
    ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  exact (by exact_mod_cast Iff.rfl :
    (576 ≤ (2 * ((i 0).val : ℤ) - 47) ^ 2 + (2 * ((i 1).val : ℤ) - 47) ^ 2) ↔
      (576 : ℝ) ≤ (2 * ((i 0).val : ℝ) - 47) ^ 2 + (2 * ((i 1).val : ℝ) - 47) ^ 2).trans hcast

private def halfFoldEquiv : Bool × Fin 24 ≃ Fin 48 where
  toFun p := if p.1 then ⟨24 + p.2.val, by omega⟩ else ⟨23 - p.2.val, by omega⟩
  invFun a := if h : 24 ≤ a.val then (true, ⟨a.val - 24, by omega⟩)
    else (false, ⟨23 - a.val, by omega⟩)
  left_inv := fun ⟨s, r⟩ ↦ by
    cases s
    · have hnot : ¬ 24 ≤ 23 - r.val := by omega
      dsimp only; simp only [Bool.false_eq_true, ↓reduceIte, hnot, ↓reduceDIte]
      exact Prod.ext rfl (Fin.ext (by dsimp; omega))
    · have hge : 24 ≤ 24 + r.val := by omega
      dsimp only; simp only [↓reduceIte, hge, ↓reduceDIte]
      exact Prod.ext rfl (Fin.ext (by dsimp; omega))
  right_inv a := by
    have ha := a.isLt; by_cases h : 24 ≤ a.val <;> dsimp only <;>
      simp only [h, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true] <;> exact Fin.ext (by dsimp; omega)
private lemma halfFoldEquiv_sq (p : Bool × Fin 24) :
    (2 * ((halfFoldEquiv p).val : ℤ) - 47) ^ 2 = (2 * (p.2.val : ℤ) + 1) ^ 2 := by
  rcases p with ⟨s, r⟩
  cases s <;> simp only [halfFoldEquiv, Equiv.coe_fn_mk, ↓reduceIte, Bool.false_eq_true]
  · rw [show ((23 - r.val : ℕ) : ℤ) = 23 - (r.val : ℤ) by omega]; ring
  · push_cast; ring
private def quadrantCutoutRowBound (r : ℕ) : ℕ :=
  match r with
  | 0 | 1 | 2 => 12 | 3 | 4 | 5 => 11 | 6 => 10 | 7 => 9
  | 8 => 8 | 9 => 7 | 10 => 6 | 11 => 3 | _ => 0
private lemma quadrant_cutout_nat_iff (r₀ r₁ : Fin 24) :
    (2 * r₀.val + 1) ^ 2 + (2 * r₁.val + 1) ^ 2 < 576 ↔
      r₁.val < quadrantCutoutRowBound r₀.val := by
  by_cases h12 : r₀.val < 12
  · interval_cases hr0 : r₀.val <;> simp only [quadrantCutoutRowBound] <;>
      (constructor <;> intro h <;>
        [(by_contra hge; push Not at hge; nlinarith); (have hle : r₁.val + 1 ≤ _ := h; nlinarith)])
  · have hge12 : 12 ≤ r₀.val := Nat.le_of_not_lt h12
    have hbound : quadrantCutoutRowBound r₀.val = 0 := by
      unfold quadrantCutoutRowBound; split <;> omega
    rw [hbound]; exact ⟨fun h ↦ by nlinarith, fun h ↦ by omega⟩
private lemma card_quadrantCutout :
    (Finset.univ.filter fun p : Fin 24 × Fin 24 ↦
      (2 * (p.1.val : ℤ) + 1) ^ 2 + (2 * (p.2.val : ℤ) + 1) ^ 2 < 576).card = 112 := by
  let S : Finset (Σ _ : Fin 24, Fin 24) := Finset.univ.sigma fun r₀ : Fin 24 ↦
    Finset.univ.filter fun r₁ : Fin 24 ↦ r₁.val < quadrantCutoutRowBound r₀.val
  have hbij : (Finset.univ.filter fun p : Fin 24 × Fin 24 ↦
      (2 * (p.1.val : ℤ) + 1) ^ 2 + (2 * (p.2.val : ℤ) + 1) ^ 2 < 576).card = S.card := by
    refine Finset.card_bij (fun p _ ↦ ⟨p.1, p.2⟩) ?_ (fun ⟨_, _⟩ _ ⟨_, _⟩ _ h ↦ by cases h; rfl) ?_
    · intro ⟨r₀, r₁⟩ hp
      have hN : (2 * r₀.val + 1) ^ 2 + (2 * r₁.val + 1) ^ 2 < 576 := by
        exact_mod_cast (Finset.mem_filter.mp hp).2
      exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (quadrant_cutout_nat_iff r₀ r₁).mp hN⟩⟩
    · intro ⟨r₀, r₁⟩ hs
      have hN := (quadrant_cutout_nat_iff r₀ r₁).mpr
        (Finset.mem_filter.mp (Finset.mem_sigma.mp hs).2).2
      exact ⟨(r₀, r₁), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by exact_mod_cast hN⟩, rfl⟩
  rw [hbij, Finset.card_sigma]
  have hrow : ∀ r₀ : Fin 24,
      (Finset.univ.filter fun r₁ : Fin 24 ↦ r₁.val < quadrantCutoutRowBound r₀.val).card =
        quadrantCutoutRowBound r₀.val := fun r₀ ↦ by
    have hle : quadrantCutoutRowBound r₀.val ≤ 24 := by
      unfold quadrantCutoutRowBound; split <;> omega
    refine (Finset.card_bij (fun (r₁ : Fin 24) _ ↦ r₁.val)
      (fun r₁ hr₁ ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hr₁).2)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ⟨⟨k, lt_of_lt_of_le (Finset.mem_range.mp hk) hle⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)).trans
      (Finset.card_range _)
  simp_rw [hrow, Fin.sum_univ_eq_sum_range quadrantCutoutRowBound 24]
  norm_num [Finset.sum_range_succ, quadrantCutoutRowBound]
/-- Exact active cell count `circularCutoutMask.card = 1856` (`2304 - 4 * 112`) reported in Table 1
of `arXiv:2609.26459`. -/
theorem card_circularCutoutMask : circularCutoutMask.card = 1856 := by
  let E : (Bool × Bool) × (Fin 24 × Fin 24) ≃ GridIdx grid48x48 :=
    ((Equiv.prodProdProdComm Bool Bool (Fin 24) (Fin 24)).trans
      (halfFoldEquiv.prodCongr halfFoldEquiv)).trans grid48Equiv.symm
  have hcompl : (circularCutoutMaskᶜ).card = 448 := by
    let Q := Finset.univ.filter fun p : Fin 24 × Fin 24 ↦
      (2 * (p.1.val : ℤ) + 1) ^ 2 + (2 * (p.2.val : ℤ) + 1) ^ 2 < 576
    have hbij : (circularCutoutMaskᶜ).card = ((Finset.univ : Finset (Bool × Bool)) ×ˢ Q).card := by
      refine (Finset.card_equiv E fun x ↦ ?_).symm
      rcases x with ⟨⟨s₀, s₁⟩, ⟨r₀, r₁⟩⟩
      have h0 : (E ((s₀, s₁), (r₀, r₁)) 0).val = (halfFoldEquiv (s₀, r₀)).val := rfl
      have h1 : (E ((s₀, s₁), (r₀, r₁)) 1).val = (halfFoldEquiv (s₁, r₁)).val := rfl
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Q, Finset.mem_filter,
        circularCutoutMask_def, Finset.mem_compl, not_le, h0, h1, halfFoldEquiv_sq]
    rw [hbij, Finset.card_product, card_quadrantCutout]; simp
  have htot := Finset.card_add_card_compl circularCutoutMask
  rw [card_gridIdx, grid48x48_cellCount, hcompl] at htot; linarith
/-- Exact bounding-box occupancy `1856 / 2304 = 29 / 36` (`≈ 80.56%`, `81%` in Table 1). -/
theorem card_circularCutoutMask_div_cellCount :
    (circularCutoutMask.card : ℝ) / (grid48x48.cellCount : ℝ) = 29 / 36 := by
  rw [card_circularCutoutMask, grid48x48_cellCount]; norm_num

private lemma sub_47_sq {n : ℕ} (hn : n < 48) :
    (2 * ((47 - n : ℕ) : ℤ) - 47) ^ 2 = (2 * (n : ℤ) - 47) ^ 2 := by
  rw [show ((47 - n : ℕ) : ℤ) = 47 - (n : ℤ) by omega]; ring
private noncomputable def rot90Grid48 (i : GridIdx grid48x48) : GridIdx grid48x48 :=
  mkGrid48 ⟨47 - (grid48Equiv i).2.val, by omega⟩ (grid48Equiv i).1
private noncomputable def rot270Grid48 (i : GridIdx grid48x48) : GridIdx grid48x48 :=
  mkGrid48 (grid48Equiv i).2 ⟨47 - (grid48Equiv i).1.val, by omega⟩
private lemma mem_circularCutoutMask_rot90Grid48 (i : GridIdx grid48x48) :
    rot90Grid48 i ∈ circularCutoutMask ↔ i ∈ circularCutoutMask := by
  have hi1 : (i 1).val < 48 := (grid48Equiv i).2.isLt
  simp only [mem_circularCutoutMask, rot90Grid48, mkGrid48_zero_val, mkGrid48_one_val]
  change 576 ≤ (2 * ((47 - (i 1).val : ℕ) : ℤ) - 47) ^ 2 + (2 * ((i 0).val : ℤ) - 47) ^ 2 ↔ _
  rw [sub_47_sq hi1, add_comm]
private lemma mem_circularCutoutMask_rot270Grid48 (i : GridIdx grid48x48) :
    rot270Grid48 i ∈ circularCutoutMask ↔ i ∈ circularCutoutMask := by
  have hi0 : (i 0).val < 48 := (grid48Equiv i).1.isLt
  simp only [mem_circularCutoutMask, rot270Grid48, mkGrid48_zero_val, mkGrid48_one_val]
  change 576 ≤ (2 * ((i 1).val : ℤ) - 47) ^ 2 + (2 * ((47 - (i 0).val : ℕ) : ℤ) - 47) ^ 2 ↔ _
  rw [sub_47_sq hi0, add_comm]
/-- Order-4 quarter-turn symmetry `(i_0, i_1) ↦ (47 - i_1, i_0)` of `circularCutoutMask`. -/
noncomputable def rot90CircularCutout : circularCutoutMask ≃ circularCutoutMask where
  toFun p := ⟨rot90Grid48 p.1, (mem_circularCutoutMask_rot90Grid48 p.1).mpr p.2⟩
  invFun p := ⟨rot270Grid48 p.1, (mem_circularCutoutMask_rot270Grid48 p.1).mpr p.2⟩
  left_inv p := by
    have hi1 : (p.1 1).val < 48 := (grid48Equiv p.1).2.isLt
    exact Subtype.ext <| grid48Equiv.injective <| Prod.ext (Fin.ext rfl)
      (Fin.ext (by change 47 - (47 - (p.1 1).val) = (p.1 1).val; omega))
  right_inv p := by
    have hi0 : (p.1 0).val < 48 := (grid48Equiv p.1).1.isLt
    exact Subtype.ext <| grid48Equiv.injective <| Prod.ext
      (Fin.ext (by change 47 - (47 - (p.1 0).val) = (p.1 0).val; omega)) (Fin.ext rfl)
@[simp, grind =] theorem rot90CircularCutout_zero_val (p : circularCutoutMask) :
    ((rot90CircularCutout p).1 0).val = 47 - (p.1 1).val := by rfl
@[simp, grind =] theorem rot90CircularCutout_one_val (p : circularCutoutMask) :
    ((rot90CircularCutout p).1 1).val = (p.1 0).val := by rfl
/-- **Repeated-eigenvalue theorem on `circularCutoutMask`**: for every isotropic kernel
`c h = ψ (h 0 ^ 2 + h 1 ^ 2)`, `grid48x48.maskedCovMatrix circularCutoutMask c` possesses a
repeated eigenvalue `lam` with two orthonormal eigenvectors `u, u'` (`u ⬝ᵥ u' = 0`) both having
zero eigenpair residual. -/
theorem circularCutoutMask_exists_repeated_eigenvalue (ψ : ℝ → ℝ) :
    let c : (Fin 2 → ℝ) → ℝ := fun h ↦ ψ (h 0 ^ 2 + h 1 ^ 2)
    let KΩ := grid48x48.maskedCovMatrix circularCutoutMask c
    ∃ (lam : ℝ) (u u' : circularCutoutMask → ℝ),
      ‖WithLp.toLp 2 u‖ = 1 ∧ ‖WithLp.toLp 2 u'‖ = 1 ∧ u ⬝ᵥ u' = 0 ∧
      KΩ *ᵥ u = lam • u ∧ KΩ *ᵥ u' = lam • u' ∧
      KΩ *ᵥ u - lam • u = 0 ∧ KΩ *ᵥ u' - lam • u' = 0 := by
  intro c KΩ
  have hc_even : ∀ x, c (-x) = c x := fun x ↦ by simp [c]
  have hKΩ_herm := grid48x48.maskedCovMatrix_isHermitian_of_even circularCutoutMask hc_even
  have hinv : ∀ i j : circularCutoutMask,
      KΩ (rot90CircularCutout i) (rot90CircularCutout j) = KΩ i j := fun i j ↦ by
    simp only [KΩ, maskedCovMatrix_apply, c, Pi.sub_apply, cellPoint_apply,
      grid48x48_spacing, rot90CircularCutout_zero_val, rot90CircularCutout_one_val]
    have hi1 : (i.1 1).val < 48 := (grid48Equiv i.1).2.isLt
    have hj1 : (j.1 1).val < 48 := (grid48Equiv j.1).2.isLt
    have hsub_i : ((47 - (i.1 1).val : ℕ) : ℝ) = 47 - ((i.1 1).val : ℝ) := by
      rw [Nat.cast_sub (by omega)]; norm_num
    have hsub_j : ((47 - (j.1 1).val : ℕ) : ℝ) = 47 - ((j.1 1).val : ℝ) := by
      rw [Nat.cast_sub (by omega)]; norm_num
    change ψ ((((47 - (i.1 1).val : ℕ) : ℝ) * (1 / 48) -
        ((47 - (j.1 1).val : ℕ) : ℝ) * (1 / 48)) ^ 2 + _) = _
    rw [hsub_i, hsub_j]; congr 1; ring
  have hord4 : ∀ p : circularCutoutMask,
      rot90CircularCutout (rot90CircularCutout (rot90CircularCutout (rot90CircularCutout p))) =
        p := fun p ↦ by
    apply Subtype.ext; ext k
    have hi0 : (p.1 0).val < 48 := (grid48Equiv p.1).1.isLt
    have hi1 : (p.1 1).val < 48 := (grid48Equiv p.1).2.isLt
    fin_cases k <;> dsimp only <;>
      simp only [Fin.zero_eta, Fin.mk_one, rot90CircularCutout_zero_val,
        rot90CircularCutout_one_val] <;> omega
  let p₀ : circularCutoutMask := ⟨mkGrid48 0 0, by simp [mem_circularCutoutMask]⟩
  have hne : ∃ p : circularCutoutMask, rot90CircularCutout (rot90CircularCutout p) ≠ p :=
    ⟨p₀, fun heq ↦ by
      have hval := congrArg (fun q : circularCutoutMask ↦ (q.1 0).val) heq; simp [p₀] at hval⟩
  exact exists_orthonormal_eigenvector_pair_of_order_four_symm hKΩ_herm rot90CircularCutout
    hinv hord4 hne

/-- Coordinate constructor `(a, b) : Fin 2 × Fin 3` for cells of `grid2x3`. -/
noncomputable def grid2x3Cell (a : Fin 2) (b : Fin 3) : GridIdx grid2x3 :=
  fun k ↦ if hk : k.val = 0 then
    ⟨a.val, by
      have ha := a.isLt; have h0 : k = 0 := Fin.ext hk; rw [h0, grid2x3_shape_zero]; exact ha⟩
  else
    ⟨b.val, by
      have hb := b.isLt; have h1 : k = 1 := Fin.ext (by have := k.isLt; omega)
      rw [h1, grid2x3_shape_one]; exact hb⟩
theorem grid2x3Cell_def (a : Fin 2) (b : Fin 3) :
    grid2x3Cell a b = fun k ↦ if hk : k.val = 0 then
      ⟨a.val, by
        have ha := a.isLt; have h0 : k = 0 := Fin.ext hk; rw [h0, grid2x3_shape_zero]; exact ha⟩
    else
      ⟨b.val, by
        have hb := b.isLt; have h1 : k = 1 := Fin.ext (by have := k.isLt; omega)
        rw [h1, grid2x3_shape_one]; exact hb⟩ := by rfl
@[simp, grind =] theorem grid2x3Cell_zero_val (a : Fin 2) (b : Fin 3) :
    (grid2x3Cell a b 0).val = a.val := by rfl
@[simp, grind =] theorem grid2x3Cell_one_val (a : Fin 2) (b : Fin 3) :
    (grid2x3Cell a b 1).val = b.val := by rfl
private noncomputable def grid2x3Equiv : GridIdx grid2x3 ≃ Fin 2 × Fin 3 where
  toFun i := (⟨(i 0).val, by change (i 0).val < grid2x3.shape 0; exact (i 0).isLt⟩,
              ⟨(i 1).val, by change (i 1).val < grid2x3.shape 1; exact (i 1).isLt⟩)
  invFun p := grid2x3Cell p.1 p.2
  left_inv i := funext fun k ↦ Fin.ext (by fin_cases k <;> rfl)
  right_inv := fun ⟨_, _⟩ ↦ Prod.ext (Fin.ext rfl) (Fin.ext rfl)

/-- Concrete `5`-cell L-shaped mask on `grid2x3` obtained by removing the corner cell `(1, 2)`. -/
noncomputable def grid2x3LMask : Finset (GridIdx grid2x3) :=
  Finset.univ.filter fun i ↦ ¬ ((i 0).val = 1 ∧ (i 1).val = 2)
theorem grid2x3LMask_def :
    grid2x3LMask = Finset.univ.filter fun i : GridIdx grid2x3 ↦
      ¬ ((i 0).val = 1 ∧ (i 1).val = 2) := by rfl
@[simp, grind =] theorem mem_grid2x3LMask (i : GridIdx grid2x3) :
    i ∈ grid2x3LMask ↔ ¬ ((i 0).val = 1 ∧ (i 1).val = 2) := by simp [grid2x3LMask_def]
/-- `grid2x3LMask` contains exactly `5` of the `6` cells of `grid2x3`. -/
theorem card_grid2x3LMask : grid2x3LMask.card = 5 := by
  have hcompl : grid2x3LMaskᶜ = {grid2x3Cell 1 2} := by
    ext i; simp only [Finset.mem_compl, mem_grid2x3LMask, Classical.not_not, Finset.mem_singleton]
    exact ⟨fun ⟨h0, h1⟩ ↦ grid2x3Equiv.injective (Prod.ext (Fin.ext h0) (Fin.ext h1)),
      fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩
  have htot := Finset.card_add_card_compl grid2x3LMask
  rw [card_gridIdx, grid2x3_cellCount, hcompl, Finset.card_singleton] at htot; linarith

/-- Separable 2D triangular tent covariance kernel `max 0 (1 - |h 0|) * max 0 (1 - |h 1|)`. -/
def tentKernel2D (h : Fin 2 → ℝ) : ℝ := max 0 (1 - |h 0|) * max 0 (1 - |h 1|)
theorem tentKernel2D_def :
    tentKernel2D = fun h : Fin 2 → ℝ ↦ max 0 (1 - |h 0|) * max 0 (1 - |h 1|) := by rfl
@[simp, grind =] theorem tentKernel2D_apply (h : Fin 2 → ℝ) :
    tentKernel2D h = max 0 (1 - |h 0|) * max 0 (1 - |h 1|) := by rfl
/-- `tentKernel2D` is even on `Fin 2 → ℝ`. -/
theorem tentKernel2D_even (h : Fin 2 → ℝ) : tentKernel2D (-h) = tentKernel2D h := by
  simp [tentKernel2D_apply]
/-- Concrete input vector `v j = (j 0) + 2 * (j 1) + 1` on the `5`-cell L-mask `grid2x3LMask`. -/
def grid2x3LMaskInput (j : grid2x3LMask) : ℝ := ((j.1 0).val : ℝ) + 2 * ((j.1 1).val : ℝ) + 1
theorem grid2x3LMaskInput_def :
    grid2x3LMaskInput =
      fun j : grid2x3LMask ↦ ((j.1 0).val : ℝ) + 2 * ((j.1 1).val : ℝ) + 1 := by rfl
@[simp, grind =] theorem grid2x3LMaskInput_apply (j : grid2x3LMask) :
    grid2x3LMaskInput j = ((j.1 0).val : ℝ) + 2 * ((j.1 1).val : ℝ) + 1 := by rfl
private lemma sum_grid2x3 (f : GridIdx grid2x3 → ℝ) :
    ∑ i : GridIdx grid2x3, f i =
      f (grid2x3Cell 0 0) + f (grid2x3Cell 0 1) + f (grid2x3Cell 0 2) +
        f (grid2x3Cell 1 0) + f (grid2x3Cell 1 1) + f (grid2x3Cell 1 2) := by
  rw [← grid2x3Equiv.symm.sum_comp, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_three,
    Fin.sum_univ_three]; dsimp [grid2x3Equiv]; ring
/-- Dyadic `4 × 8` circulant-embedding moduli `![4, 8]` for `grid2x3`. -/
def grid2x3EmbedMod : Fin 2 → ℕ := ![4, 8]
theorem grid2x3EmbedMod_def : grid2x3EmbedMod = ![4, 8] := by rfl
@[simp, grind =] theorem grid2x3EmbedMod_apply (k : Fin 2) : grid2x3EmbedMod k = ![4, 8] k := by
  rfl
/-- Every coordinate of `grid2x3EmbedMod` is nonzero. -/
instance instNeZeroGrid2x3EmbedMod (k : Fin 2) : NeZero (grid2x3EmbedMod k) := by
  fin_cases k <;> exact ⟨by decide⟩

/-- **Concrete `2 × 3` L-mask (`5`-cell) witness**: verifies `R * K * E = K_{ΩΩ}`, symmetry, exact
agreement with both `ZMod.piVarIDFT` (`grid2x3EmbedMod = ![4, 8]`) and separable radix-2
`ZMod.piVarRadix2IFFT ![2, 3]` on the `4 × 8` dyadic bounding box, vanishing of `zeroExtendVec` at
the excised cell `(1, 2)`, and explicit rational outputs `7` at `(0, 0)` and `53 / 6` at `(1, 1)`.
-/
theorem grid2x3LMask_matvec_and_fft_witness :
    let K := grid2x3.stationaryCovMatrix tentKernel2D
    let KΩ := grid2x3.maskedCovMatrix grid2x3LMask tentKernel2D
    restrictMatrix grid2x3LMask * K * zeroExtendMatrix grid2x3LMask = KΩ ∧
      KΩ.IsSymm ∧
      zeroExtendVec grid2x3LMask grid2x3LMaskInput (grid2x3Cell 1 2) = 0 ∧
      grid2x3.maskedFFTMatvec grid2x3LMask grid2x3EmbedMod tentKernel2D grid2x3LMaskInput =
        KΩ *ᵥ grid2x3LMaskInput ∧
      (∀ j : grid2x3LMask, ((KΩ *ᵥ grid2x3LMaskInput) j : ℂ) =
        ZMod.piVarRadix2IFFT ![2, 3]
          (fun m ↦ ZMod.piVarRadix2FFT ![2, 3] (fun s ↦ (ZMod.toeplitzEmbedKernel (R := ℝ)
              grid2x3.shape (fun k ↦ 2 ^ (![2, 3] k))
              (fun z ↦ tentKernel2D (fun k ↦ (z k : ℝ) * grid2x3.spacing k)) s : ℂ)) m *
            ZMod.piVarRadix2FFT ![2, 3] (fun s ↦ (ZMod.zeroPad (R := ℝ) grid2x3.shape
              (fun k ↦ 2 ^ (![2, 3] k)) (zeroExtendVec grid2x3LMask grid2x3LMaskInput) s : ℂ)) m)
          (fun k ↦ ((j.1 k).val : ZMod (2 ^ (![2, 3] k))))) ∧
      (KΩ *ᵥ grid2x3LMaskInput) ⟨grid2x3Cell 0 0, by simp [mem_grid2x3LMask]⟩ = 7 ∧
      (KΩ *ᵥ grid2x3LMaskInput) ⟨grid2x3Cell 1 1, by simp [mem_grid2x3LMask]⟩ = 53 / 6 := by
  intro K KΩ
  have hpad48 : ∀ k : Fin 2, 2 * grid2x3.shape k - 1 ≤ grid2x3EmbedMod k := fun k ↦ by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, grid2x3_shape_zero, grid2x3_shape_one,
      grid2x3EmbedMod_apply] <;> norm_num
  have hpad23 : ∀ k : Fin 2, 2 * grid2x3.shape k - 1 ≤ 2 ^ (![2, 3] k) := fun k ↦ by
    fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, grid2x3_shape_zero, grid2x3_shape_one] <;>
      norm_num
  have hv (a : Fin 2) (b : Fin 3) (h : grid2x3Cell a b ∈ grid2x3LMask) :
      zeroExtendVec grid2x3LMask grid2x3LMaskInput (grid2x3Cell a b) =
        (a.val : ℝ) + 2 * (b.val : ℝ) + 1 := by
    rw [zeroExtendVec_of_mem _ _ h, grid2x3LMaskInput_apply]; simp
  have hv12 : zeroExtendVec grid2x3LMask grid2x3LMaskInput (grid2x3Cell 1 2) = 0 :=
    zeroExtendVec_eq_zero_of_not_mem _ _ (by simp [mem_grid2x3LMask])
  refine ⟨grid2x3.restrictMatrix_mul_stationaryCovMatrix_mul_zeroExtendMatrix grid2x3LMask
      tentKernel2D,
    grid2x3.maskedCovMatrix_isSymm_of_even grid2x3LMask tentKernel2D_even, hv12,
    grid2x3.maskedFFTMatvec_eq_maskedCovMatrix_mulVec grid2x3LMask hpad48 tentKernel2D
      grid2x3LMaskInput,
    grid2x3.maskedCovMatrix_mulVec_eq_piVarRadix2IFFT grid2x3LMask hpad23 tentKernel2D
      grid2x3LMaskInput, ?_, ?_⟩
  all_goals
    rw [← restrictVec_stationaryCovMatrix_mulVec_zeroExtendVec, restrictVec_apply, mulVec,
      dotProduct, sum_grid2x3, hv 0 0 (by simp [mem_grid2x3LMask]),
      hv 0 1 (by simp [mem_grid2x3LMask]), hv 0 2 (by simp [mem_grid2x3LMask]),
      hv 1 0 (by simp [mem_grid2x3LMask]), hv 1 1 (by simp [mem_grid2x3LMask]), hv12]
    simp only [stationaryCovMatrix_apply, tentKernel2D_apply, Pi.sub_apply, cellPoint_apply,
      grid2x3_spacing_zero, grid2x3_spacing_one, grid2x3Cell_zero_val, grid2x3Cell_one_val,
      Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
end ConcretePaperMasks

end TensorGrid

end Papers.arxiv_2609_26459
