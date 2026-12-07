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
public import Papers.arxiv_2609_26459.MixedRadixFFT

/-!
# Multilevel BTTB Circulant-Embedding Operators, FFT Evaluation, and Storage Scaling

Formalizes the matrix-free multilevel Toeplitz (BTTB) covariance operator on equispaced tensor
grids, its exact `d`-dimensional and 1D FFT circulant-embedding matrix--vector products, radix-2
and mixed-radix 2-3-5-smooth Cooley--Tukey evaluation, positive-definite covariance kernels whose
valid circulant embeddings have negative Fourier modes yet preserve exact Krylov/Lanczos Ritz pairs,
row-major multi-index flattening, and asymptotic storage and arithmetic cost comparisons for
arbitrary grids and general 2-3-5-smooth padded dimensions.

## Main declarations

- **Grid-spacing kernels & BTTB equivalence**: `TensorGrid.gridKernel`,
  `TensorGrid.gridKernel_even`, `TensorGrid.stationaryCovMatrix_eq_multiToeplitz`,
  `TensorGrid.paddedKernel`, `TensorGrid.paddedKernel_sub_fin`,
  `TensorGrid.paddedKernel_even`, `TensorGrid.precomputedSpectrum`,
  `TensorGrid.precomputedSpectrum_im_eq_zero_of_even`,
  `TensorGrid.precomputedSpectrum_eq_ofReal_re_of_even`,
  `TensorGrid.bttbMatvec`, `TensorGrid.bttbRealMatvec`,
  `TensorGrid.bttbRadix2Matvec`, `TensorGrid.bttbMixedRadixMatvec`.
- **Exact `d`-D, 1D, radix-2, and mixed-radix FFT Toeplitz matvec & Krylov invariance**:
  `TensorGrid.stationaryCovMatrix_mulVec_ofReal_eq_piVarIDFT`,
  `TensorGrid.stationaryCovMatrix_mulVec_eq_bttbMatvec`,
  `TensorGrid.stationaryCovMatrix_mulVec_ofReal_eq_piVarIDFT_of_even`,
  `TensorGrid.stationaryCovMatrix_mulVec_eq_bttbRealMatvec_of_even`,
  `TensorGrid.stationaryCovMatrix_finOne_mulVec_ofReal_eq_invDFT`,
  `TensorGrid.stationaryCovMatrix_finOne_mulVec_eq_invDFT`,
  `TensorGrid.stationaryCovMatrix_finOne_mulVec_eq_invDFT_of_even`,
  `TensorGrid.bttbRadix2Matvec_eq_bttbMatvec`,
  `TensorGrid.stationaryCovMatrix_mulVec_eq_radix2FFT`,
  `TensorGrid.stationaryCovMatrix_mulVec_eq_mixedRadixFFT`,
  `TensorGrid.bttbRealMatvec_symmetric_ritz_invariant`.
- **SPD stationary kernel with negative FFT embedding spectrum**:
  `TensorGrid.unitGrid3`, `TensorGrid.negSpecRealKernel`,
  `TensorGrid.negSpecRealKernel_even`, `TensorGrid.gridKernel_unitGrid3_negSpec`,
  `TensorGrid.posDef_stationaryCovMatrix_unitGrid3_negSpec`,
  `TensorGrid.precomputedSpectrum_unitGrid3_negSpec_three`,
  `TensorGrid.not_posSemidef_multiCirculant_unitGrid3_negSpec`,
  `TensorGrid.stationaryCovMatrix_unitGrid3_negSpec_eq_bttbRealMatvec`,
  `TensorGrid.unitGrid3_negSpec_krylov_ritz_invariant`.
- **Row-major multi-index flattening & storage/cost bounds**:
  `TensorGrid.GridIdx.rowMajorEquiv`, `TensorGrid.GridIdx.rowMajorEquiv_succ_val`,
  `TensorGrid.GridIdx.rowMajorEquiv_finOne_val`,
  `TensorGrid.GridIdx.rowMajorEquiv_finTwo_val`,
  `TensorGrid.stationaryCovMatrix_submatrix_rowMajorEquiv`,
  `TensorGrid.minPaddedShape`, `TensorGrid.minPaddedCount`,
  `TensorGrid.card_filter_isSome_signedMultiDisp?`,
  `TensorGrid.prod_two_mul_sub_one_le_two_pow_mul_cellCount`,
  `TensorGrid.prod_minPadded_lt_sq`,
  `TensorGrid.piVarRadix2Size_le_two_pow_mul_cellCount`,
  `TensorGrid.dyadicOpCount_lt_cellCount_sq_of_size_le`,
  `TensorGrid.dyadicBttbTotalWork_lt_dense_sq`,
  `TensorGrid.dyadicBttbTotalWork_eq_real_logb`,
  `TensorGrid.dyadicBttbTotalWork_lt_dense_sq_of_general_grid`,
  `TensorGrid.clog_dyadicBttbTotalWork_lt_dense_sq`,
  `TensorGrid.smooth235BttbTotalWork_lt_dense_sq`,
  `TensorGrid.grid8x8x8_storage_and_dyadic_cost`,
  `TensorGrid.grid48x48_storage_and_dyadic_cost`,
  `TensorGrid.grid48x48_and_grid20x20_smooth235_witness`.

## Source correspondence

- `fft_kld.tex` (`arXiv:2609.26459`): Section 2 (lines 160--244) and Section 3 (lines 352--405,
  Table 2).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_26459

open Matrix
open scoped BigOperators Matrix ZMod

namespace TensorGrid

/-! ### 1. Grid-Spacing Kernels, Multilevel Toeplitz Equivalence, and BTTB Operators -/

section BttbOperators

/-- Discrete integer-displacement kernel `z ↦ c (z_0 h_0, ..., z_{d-1} h_{d-1})` induced by a
stationary spatial covariance function `c : (Fin d → ℝ) → ℝ` on an equispaced tensor grid. -/
@[expose] def gridKernel {d : ℕ} (grid : TensorGrid d) (c : (Fin d → ℝ) → ℝ) (z : Fin d → ℤ) : ℝ :=
  c (fun k ↦ (z k : ℝ) * grid.spacing k)

theorem gridKernel_def {d : ℕ} (grid : TensorGrid d) (c : (Fin d → ℝ) → ℝ) :
    grid.gridKernel c = fun z : Fin d → ℤ ↦ c (fun k ↦ (z k : ℝ) * grid.spacing k) := rfl

@[simp, grind =] theorem gridKernel_apply {d : ℕ} (grid : TensorGrid d) (c : (Fin d → ℝ) → ℝ)
    (z : Fin d → ℤ) : grid.gridKernel c z = c (fun k ↦ (z k : ℝ) * grid.spacing k) := rfl

/-- Evenness of the spatial covariance kernel `c` transfers to `grid.gridKernel c`. -/
theorem gridKernel_even {d : ℕ} (grid : TensorGrid d) {c : (Fin d → ℝ) → ℝ}
    (hc : Function.Even c) : Function.Even (grid.gridKernel c) := by
  intro z; rw [gridKernel_apply, gridKernel_apply]
  have hneg : (fun k : Fin d ↦ ((-z) k : ℝ) * grid.spacing k) =
      -(fun k : Fin d ↦ (z k : ℝ) * grid.spacing k) := by ext k; simp
  rw [hneg, hc]

/-- On any equispaced tensor grid, the stationary covariance matrix `grid.stationaryCovMatrix c`
is identically the `d`-level Toeplitz (BTTB) matrix `Matrix.multiToeplitz grid.shape
(grid.gridKernel c)`. -/
theorem stationaryCovMatrix_eq_multiToeplitz {d : ℕ} (grid : TensorGrid d)
    (c : (Fin d → ℝ) → ℝ) :
    grid.stationaryCovMatrix c = Matrix.multiToeplitz grid.shape (grid.gridKernel c) := by
  ext i j; rw [grid.stationaryCovMatrix_apply, Matrix.multiToeplitz_apply, grid.gridKernel_apply]
  congr 1; ext k; simp only [Pi.sub_apply, cellPoint_apply, Int.cast_sub, Int.cast_natCast]; ring

/-- Zero-padded multilevel circulant embedding array `Λ_pad` on `(k : Fin d) → ZMod (M k)`
associated with a stationary kernel `c` on `grid`. -/
@[expose] noncomputable def paddedKernel {d : ℕ} (grid : TensorGrid d) (M : Fin d → ℕ)
    (c : (Fin d → ℝ) → ℝ) : ((k : Fin d) → ZMod (M k)) → ℝ :=
  ZMod.toeplitzEmbedKernel grid.shape M (grid.gridKernel c)

theorem paddedKernel_def {d : ℕ} (grid : TensorGrid d) (M : Fin d → ℕ) (c : (Fin d → ℝ) → ℝ) :
    grid.paddedKernel M c = ZMod.toeplitzEmbedKernel grid.shape M (grid.gridKernel c) := rfl

@[simp, grind =] theorem paddedKernel_apply {d : ℕ} (grid : TensorGrid d) (M : Fin d → ℕ)
    (c : (Fin d → ℝ) → ℝ) (j : (k : Fin d) → ZMod (M k)) :
    grid.paddedKernel M c j =
      (ZMod.signedMultiDisp? grid.shape M j).elim 0 (grid.gridKernel c) := by
  rw [paddedKernel_def, ZMod.toeplitzEmbedKernel_apply]

/-- At valid padding `2 * grid.shape k - 1 ≤ M k`, evaluating `grid.paddedKernel M c` on the
modular index difference between cells `i` and `j` recovers `(grid.stationaryCovMatrix c) i j`. -/
theorem paddedKernel_sub_fin {d : ℕ} (grid : TensorGrid d) {M : Fin d → ℕ} [∀ k, NeZero (M k)]
    (hM : ∀ k, 2 * grid.shape k - 1 ≤ M k) (c : (Fin d → ℝ) → ℝ) (i j : GridIdx grid) :
    grid.paddedKernel M c (fun k ↦ ((i k).val : ZMod (M k)) - ((j k).val : ZMod (M k))) =
      grid.stationaryCovMatrix c i j := by
  rw [grid.paddedKernel_def, ZMod.toeplitzEmbedKernel_sub_fin hM,
    grid.stationaryCovMatrix_eq_multiToeplitz, Matrix.multiToeplitz_apply]

/-- Evenness of `c` makes the padded circulant kernel `grid.paddedKernel M c` symmetric about the
origin on `(k : Fin d) → ZMod (M k)` whenever `2 * grid.shape k - 1 ≤ M k`. -/
theorem paddedKernel_even {d : ℕ} (grid : TensorGrid d) {M : Fin d → ℕ} [∀ k, NeZero (M k)]
    (hM : ∀ k, 2 * grid.shape k - 1 ≤ M k) {c : (Fin d → ℝ) → ℝ} (hc : Function.Even c) :
    Function.Even (grid.paddedKernel M c) :=
  ZMod.toeplitzEmbedKernel_even hM (grid.gridKernel_even hc)

/-- Precomputed unnormalized `d`-dimensional DFT `Λ = FFT(Λ_pad)` of the padded circulant kernel on
`(k : Fin d) → ZMod (M k)`. -/
@[expose] noncomputable def precomputedSpectrum {d : ℕ} (grid : TensorGrid d) (M : Fin d → ℕ)
    [∀ k, NeZero (M k)] (c : (Fin d → ℝ) → ℝ) : ((k : Fin d) → ZMod (M k)) → ℂ :=
  ZMod.piVarDFT M (fun s ↦ (grid.paddedKernel M c s : ℂ))

theorem precomputedSpectrum_def {d : ℕ} (grid : TensorGrid d) (M : Fin d → ℕ) [∀ k, NeZero (M k)]
    (c : (Fin d → ℝ) → ℝ) :
    grid.precomputedSpectrum M c = ZMod.piVarDFT M (fun s ↦ (grid.paddedKernel M c s : ℂ)) := rfl

@[simp, grind =] theorem precomputedSpectrum_apply {d : ℕ} (grid : TensorGrid d) (M : Fin d → ℕ)
    [∀ k, NeZero (M k)] (c : (Fin d → ℝ) → ℝ) (m : (k : Fin d) → ZMod (M k)) :
    grid.precomputedSpectrum M c m =
      ZMod.piVarDFT M (fun s ↦ (grid.paddedKernel M c s : ℂ)) m := rfl

/-- When the stationary kernel `c` is even (`∀ x, c (-x) = c x`) and `2 * grid.shape k - 1 ≤ M k`,
every Fourier mode of `grid.precomputedSpectrum M c` has vanishing imaginary part. -/
theorem precomputedSpectrum_im_eq_zero_of_even {d : ℕ} (grid : TensorGrid d) {M : Fin d → ℕ}
    [∀ k, NeZero (M k)] (hM : ∀ k, 2 * grid.shape k - 1 ≤ M k) {c : (Fin d → ℝ) → ℝ}
    (hc : Function.Even c) (m : (k : Fin d) → ZMod (M k)) :
    (grid.precomputedSpectrum M c m).im = 0 := by
  rw [precomputedSpectrum_apply, paddedKernel_def]
  exact ZMod.piVarDFT_toeplitzEmbedKernel_im_eq_zero_of_even hM (grid.gridKernel_even hc) m

/-- When `c` is even and `2 * grid.shape k - 1 ≤ M k`, `grid.precomputedSpectrum M c` equals the
complex cast of its real part at every frequency mode. -/
theorem precomputedSpectrum_eq_ofReal_re_of_even {d : ℕ} (grid : TensorGrid d) {M : Fin d → ℕ}
    [∀ k, NeZero (M k)] (hM : ∀ k, 2 * grid.shape k - 1 ≤ M k) {c : (Fin d → ℝ) → ℝ}
    (hc : Function.Even c) (m : (k : Fin d) → ZMod (M k)) :
    grid.precomputedSpectrum M c m = ((grid.precomputedSpectrum M c m).re : ℂ) :=
  Complex.ext rfl (grid.precomputedSpectrum_im_eq_zero_of_even hM hc m)

/-- Matrix-free BTTB matrix--vector product evaluating `(IFFT (Λ * FFT(v_pad)))` restricted to the
leading `grid.shape` block and taking the real part. -/
@[expose]
noncomputable def bttbMatvec {d : ℕ} (grid : TensorGrid d) (M : Fin d → ℕ) [∀ k, NeZero (M k)]
    (c : (Fin d → ℝ) → ℝ) (v : GridIdx grid → ℝ) : GridIdx grid → ℝ :=
  fun i ↦ (ZMod.piVarIDFT M
    (fun m ↦ grid.precomputedSpectrum M c m *
      ZMod.piVarDFT M (fun s ↦ (ZMod.zeroPad (R := ℝ) grid.shape M v s : ℂ)) m)
    (fun k ↦ ((i k).val : ZMod (M k)))).re

theorem bttbMatvec_def {d : ℕ} (grid : TensorGrid d) (M : Fin d → ℕ) [∀ k, NeZero (M k)]
    (c : (Fin d → ℝ) → ℝ) (v : GridIdx grid → ℝ) :
    grid.bttbMatvec M c v = fun i ↦ (ZMod.piVarIDFT M
      (fun m ↦ grid.precomputedSpectrum M c m *
        ZMod.piVarDFT M (fun s ↦ (ZMod.zeroPad (R := ℝ) grid.shape M v s : ℂ)) m)
      (fun k ↦ ((i k).val : ZMod (M k)))).re := rfl

@[simp, grind =] theorem bttbMatvec_apply {d : ℕ} (grid : TensorGrid d) (M : Fin d → ℕ)
    [∀ k, NeZero (M k)] (c : (Fin d → ℝ) → ℝ) (v : GridIdx grid → ℝ) (i : GridIdx grid) :
    grid.bttbMatvec M c v i = (ZMod.piVarIDFT M
      (fun m ↦ grid.precomputedSpectrum M c m *
        ZMod.piVarDFT M (fun s ↦ (ZMod.zeroPad (R := ℝ) grid.shape M v s : ℂ)) m)
      (fun k ↦ ((i k).val : ZMod (M k)))).re := rfl

/-- Real-spectrum matrix-free BTTB matrix--vector product multiplying `FFT(v_pad)` pointwise by the
real part `((grid.precomputedSpectrum M c m).re : ℂ)` for even stationary kernels. -/
@[expose]
noncomputable def bttbRealMatvec {d : ℕ} (grid : TensorGrid d) (M : Fin d → ℕ) [∀ k, NeZero (M k)]
    (c : (Fin d → ℝ) → ℝ) (v : GridIdx grid → ℝ) : GridIdx grid → ℝ :=
  fun i ↦ (ZMod.piVarIDFT M
    (fun m ↦ ((grid.precomputedSpectrum M c m).re : ℂ) *
      ZMod.piVarDFT M (fun s ↦ (ZMod.zeroPad (R := ℝ) grid.shape M v s : ℂ)) m)
    (fun k ↦ ((i k).val : ZMod (M k)))).re

theorem bttbRealMatvec_def {d : ℕ} (grid : TensorGrid d) (M : Fin d → ℕ) [∀ k, NeZero (M k)]
    (c : (Fin d → ℝ) → ℝ) (v : GridIdx grid → ℝ) :
    grid.bttbRealMatvec M c v = fun i ↦ (ZMod.piVarIDFT M
      (fun m ↦ ((grid.precomputedSpectrum M c m).re : ℂ) *
        ZMod.piVarDFT M (fun s ↦ (ZMod.zeroPad (R := ℝ) grid.shape M v s : ℂ)) m)
      (fun k ↦ ((i k).val : ZMod (M k)))).re := rfl

@[simp, grind =] theorem bttbRealMatvec_apply {d : ℕ} (grid : TensorGrid d) (M : Fin d → ℕ)
    [∀ k, NeZero (M k)] (c : (Fin d → ℝ) → ℝ) (v : GridIdx grid → ℝ) (i : GridIdx grid) :
    grid.bttbRealMatvec M c v i = (ZMod.piVarIDFT M
      (fun m ↦ ((grid.precomputedSpectrum M c m).re : ℂ) *
        ZMod.piVarDFT M (fun s ↦ (ZMod.zeroPad (R := ℝ) grid.shape M v s : ℂ)) m)
      (fun k ↦ ((i k).val : ZMod (M k)))).re := rfl

end BttbOperators

/-! ### 2. Exact `d`-D, 1D, and Radix-2 FFT Toeplitz Matvec Theorems -/

section ExactFFTMatvec

/-- Exact complex-valued `d`-dimensional FFT circulant-embedding identity: for every padding vector
`M` satisfying `2 * grid.shape k - 1 ≤ M k`, `((grid.stationaryCovMatrix c *ᵥ v) i : ℂ)` equals the
restricted inverse `piVarIDFT` of the pointwise product in Fourier space, whatever the sign of the
embedding spectrum. -/
theorem stationaryCovMatrix_mulVec_ofReal_eq_piVarIDFT {d : ℕ} (grid : TensorGrid d)
    {M : Fin d → ℕ} [∀ k, NeZero (M k)] (hM : ∀ k, 2 * grid.shape k - 1 ≤ M k)
    (c : (Fin d → ℝ) → ℝ) (v : GridIdx grid → ℝ) (i : GridIdx grid) :
    ((grid.stationaryCovMatrix c *ᵥ v) i : ℂ) =
      ZMod.piVarIDFT M
        (fun m ↦ grid.precomputedSpectrum M c m *
          ZMod.piVarDFT M (fun s ↦ (ZMod.zeroPad (R := ℝ) grid.shape M v s : ℂ)) m)
        (fun k ↦ ((i k).val : ZMod (M k))) := by
  rw [stationaryCovMatrix_eq_multiToeplitz, Matrix.multiToeplitz_mulVec_ofReal_eq_piVarIDFT hM,
    ← paddedKernel_def, ← precomputedSpectrum_def]

/-- Exact real matrix--vector agreement: `grid.stationaryCovMatrix c *ᵥ v = grid.bttbMatvec M c v`
for every `M` with `2 * grid.shape k - 1 ≤ M k` and `[∀ k, NeZero (M k)]`. -/
theorem stationaryCovMatrix_mulVec_eq_bttbMatvec {d : ℕ} (grid : TensorGrid d)
    {M : Fin d → ℕ} [∀ k, NeZero (M k)] (hM : ∀ k, 2 * grid.shape k - 1 ≤ M k)
    (c : (Fin d → ℝ) → ℝ) (v : GridIdx grid → ℝ) :
    grid.stationaryCovMatrix c *ᵥ v = grid.bttbMatvec M c v := by
  ext i
  simpa [bttbMatvec_apply] using
    congrArg Complex.re (grid.stationaryCovMatrix_mulVec_ofReal_eq_piVarIDFT hM c v i)

/-- For an even stationary kernel `c`, `((grid.stationaryCovMatrix c *ᵥ v) i : ℂ)` is given by
multiplying `piVarDFT` of the zero-padded input by the real spectrum `(Λ m).re`. -/
theorem stationaryCovMatrix_mulVec_ofReal_eq_piVarIDFT_of_even {d : ℕ} (grid : TensorGrid d)
    {M : Fin d → ℕ} [∀ k, NeZero (M k)] (hM : ∀ k, 2 * grid.shape k - 1 ≤ M k)
    {c : (Fin d → ℝ) → ℝ} (hc : Function.Even c) (v : GridIdx grid → ℝ) (i : GridIdx grid) :
    ((grid.stationaryCovMatrix c *ᵥ v) i : ℂ) =
      ZMod.piVarIDFT M
        (fun m ↦ ((grid.precomputedSpectrum M c m).re : ℂ) *
          ZMod.piVarDFT M (fun s ↦ (ZMod.zeroPad (R := ℝ) grid.shape M v s : ℂ)) m)
        (fun k ↦ ((i k).val : ZMod (M k))) := by
  rw [grid.stationaryCovMatrix_mulVec_ofReal_eq_piVarIDFT hM c v i]
  refine congrArg (fun f ↦ ZMod.piVarIDFT M f (fun k ↦ ((i k).val : ZMod (M k)))) ?_
  ext m
  exact congrArg (· * ZMod.piVarDFT M (fun s ↦ (ZMod.zeroPad (R := ℝ) grid.shape M v s : ℂ)) m)
    (grid.precomputedSpectrum_eq_ofReal_re_of_even hM hc m)

/-- For an even stationary kernel `c` (`∀ x, c (-x) = c x`), `grid.bttbRealMatvec M c v` agrees
with `grid.bttbMatvec M c v` when `2 * grid.shape k - 1 ≤ M k`. -/
theorem bttbRealMatvec_eq_bttbMatvec_of_even {d : ℕ} (grid : TensorGrid d) {M : Fin d → ℕ}
    [∀ k, NeZero (M k)] (hM : ∀ k, 2 * grid.shape k - 1 ≤ M k) {c : (Fin d → ℝ) → ℝ}
    (hc : Function.Even c) (v : GridIdx grid → ℝ) :
    grid.bttbRealMatvec M c v = grid.bttbMatvec M c v := by
  ext i; simp only [bttbRealMatvec_apply, bttbMatvec_apply]
  refine congrArg Complex.re (congrArg
    (fun f ↦ ZMod.piVarIDFT M f (fun k ↦ ((i k).val : ZMod (M k)))) ?_)
  ext m
  exact congrArg (· * ZMod.piVarDFT M (fun s ↦ (ZMod.zeroPad (R := ℝ) grid.shape M v s : ℂ)) m)
    (grid.precomputedSpectrum_eq_ofReal_re_of_even hM hc m).symm

/-- For an even stationary kernel `c`, the dense covariance matrix--vector product equals the
real-spectrum FFT operator `grid.bttbRealMatvec M c v` whenever `2 * grid.shape k - 1 ≤ M k`. -/
theorem stationaryCovMatrix_mulVec_eq_bttbRealMatvec_of_even {d : ℕ} (grid : TensorGrid d)
    {M : Fin d → ℕ} [∀ k, NeZero (M k)] (hM : ∀ k, 2 * grid.shape k - 1 ≤ M k)
    {c : (Fin d → ℝ) → ℝ} (hc : Function.Even c) (v : GridIdx grid → ℝ) :
    grid.stationaryCovMatrix c *ᵥ v = grid.bttbRealMatvec M c v := by
  rw [stationaryCovMatrix_mulVec_eq_bttbMatvec grid hM c v,
    bttbRealMatvec_eq_bttbMatvec_of_even grid hM hc v]

/-- Exact 1D complex FFT identity on a 1D tensor grid (`d = 1`) expressed directly via `ZMod.dft`
(`𝓕`) and `ZMod.dft.symm` (`𝓕⁻`). -/
theorem stationaryCovMatrix_finOne_mulVec_ofReal_eq_invDFT (grid : TensorGrid 1) {M : ℕ}
    [NeZero M] (hM : 2 * grid.shape 0 - 1 ≤ M) (c : (Fin 1 → ℝ) → ℝ)
    (v : GridIdx grid → ℝ) (i : GridIdx grid) :
    ((grid.stationaryCovMatrix c *ᵥ v) i : ℂ) =
      (𝓕⁻ (fun m : ZMod M ↦
        𝓕 (fun s ↦ (ZMod.toeplitzEmbedKernel1D (R := ℝ) (grid.shape 0) M
            (fun z : ℤ ↦ grid.gridKernel c (fun _ ↦ z)) s : ℂ)) m *
          𝓕 (fun s ↦ (ZMod.zeroPad1D (R := ℝ) (grid.shape 0) M
            (v ∘ (finOneGridIdxEquiv grid).symm) s : ℂ)) m))
        ((i 0).val : ZMod M) := by
  have hsub := congrFun (congrArg
    (fun A : Matrix (Fin (grid.shape 0)) (Fin (grid.shape 0)) ℝ ↦
      A *ᵥ (v ∘ (finOneGridIdxEquiv grid).symm))
    (grid.stationaryCovMatrix_finOne_eq_toeplitzMatrix c)) (finOneGridIdxEquiv grid i)
  have hlhs : ((grid.stationaryCovMatrix c).submatrix (finOneGridIdxEquiv grid).symm
        (finOneGridIdxEquiv grid).symm *ᵥ (v ∘ (finOneGridIdxEquiv grid).symm))
        (finOneGridIdxEquiv grid i) = (grid.stationaryCovMatrix c *ᵥ v) i := by
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply,
      Equiv.symm_apply_apply]
    exact Fintype.sum_equiv (finOneGridIdxEquiv grid).symm _ _ fun _ ↦ rfl
  have hker : (fun k : ℤ ↦ c (fun _ ↦ (k : ℝ) * grid.spacing 0)) =
      fun z : ℤ ↦ grid.gridKernel c (fun _ ↦ z) := by
    ext z; rw [gridKernel_apply]
    exact congrArg c (funext fun k ↦ by obtain rfl : k = 0 := Fin.eq_zero k; rfl)
  rw [hlhs, hker] at hsub; rw [hsub]
  exact Matrix.toeplitzMatrix_mulVec_ofReal_eq_invDFT hM
    (fun z : ℤ ↦ grid.gridKernel c (fun _ ↦ z)) (v ∘ (finOneGridIdxEquiv grid).symm) (i 0)

/-- Exact 1D real FFT Toeplitz matvec formula on a 1D tensor grid via `𝓕` and `𝓕⁻`. -/
theorem stationaryCovMatrix_finOne_mulVec_eq_invDFT (grid : TensorGrid 1) {M : ℕ} [NeZero M]
    (hM : 2 * grid.shape 0 - 1 ≤ M) (c : (Fin 1 → ℝ) → ℝ) (v : GridIdx grid → ℝ) :
    grid.stationaryCovMatrix c *ᵥ v = fun i ↦
      ((𝓕⁻ (fun m : ZMod M ↦
        𝓕 (fun s ↦ (ZMod.toeplitzEmbedKernel1D (R := ℝ) (grid.shape 0) M
            (fun z : ℤ ↦ grid.gridKernel c (fun _ ↦ z)) s : ℂ)) m *
          𝓕 (fun s ↦ (ZMod.zeroPad1D (R := ℝ) (grid.shape 0) M
            (v ∘ (finOneGridIdxEquiv grid).symm) s : ℂ)) m))
        ((i 0).val : ZMod M)).re := by
  ext i
  exact congrArg Complex.re (grid.stationaryCovMatrix_finOne_mulVec_ofReal_eq_invDFT hM c v i)

/-- Exact 1D real even-kernel FFT Toeplitz matvec formula on a 1D tensor grid using the real part
of the 1D DFT spectrum. -/
theorem stationaryCovMatrix_finOne_mulVec_eq_invDFT_of_even (grid : TensorGrid 1) {M : ℕ}
    [NeZero M] (hM : 2 * grid.shape 0 - 1 ≤ M) {c : (Fin 1 → ℝ) → ℝ} (hc : Function.Even c)
    (v : GridIdx grid → ℝ) :
    grid.stationaryCovMatrix c *ᵥ v = fun i ↦
      ((𝓕⁻ (fun m : ZMod M ↦
        ((𝓕 (fun s ↦ (ZMod.toeplitzEmbedKernel1D (R := ℝ) (grid.shape 0) M
            (fun z : ℤ ↦ grid.gridKernel c (fun _ ↦ z)) s : ℂ)) m).re : ℂ) *
          𝓕 (fun s ↦ (ZMod.zeroPad1D (R := ℝ) (grid.shape 0) M
            (v ∘ (finOneGridIdxEquiv grid).symm) s : ℂ)) m))
        ((i 0).val : ZMod M)).re := by
  have hev1 : Function.Even (fun z : ℤ ↦ grid.gridKernel c (fun _ ↦ z)) := fun z ↦ by
    simpa [show (fun _ : Fin 1 ↦ -z) = -(fun _ : Fin 1 ↦ z) from rfl] using
      grid.gridKernel_even hc (fun _ ↦ z)
  rw [grid.stationaryCovMatrix_finOne_mulVec_eq_invDFT hM c v]
  ext i; refine congrArg Complex.re (congrFun (congrArg ZMod.dft.symm ?_) ((i 0).val : ZMod M))
  ext m
  exact congrArg (· * 𝓕 (fun s ↦ (ZMod.zeroPad1D (R := ℝ) (grid.shape 0) M
      (v ∘ (finOneGridIdxEquiv grid).symm) s : ℂ)) m)
    (ZMod.dft_toeplitzEmbedKernel1D_eq_ofReal_re_of_even hM hev1 m)

/-- Dyadic radix-2 Cooley--Tukey BTTB matrix--vector product on `(k : Fin d) → ZMod (2 ^ K k)`,
evaluating both the kernel spectrum and the padded vector transform via `ZMod.piVarRadix2FFT` and
the inverse transform via `ZMod.piVarRadix2IFFT`. -/
@[expose] noncomputable def bttbRadix2Matvec {d : ℕ} (grid : TensorGrid d) (K : Fin d → ℕ)
    (c : (Fin d → ℝ) → ℝ) (v : GridIdx grid → ℝ) : GridIdx grid → ℝ :=
  let M : Fin d → ℕ := fun k ↦ 2 ^ K k
  fun i ↦ (ZMod.piVarRadix2IFFT K
    (fun m ↦ ZMod.piVarRadix2FFT K (fun s ↦ (grid.paddedKernel M c s : ℂ)) m *
      ZMod.piVarRadix2FFT K (fun s ↦ (ZMod.zeroPad (R := ℝ) grid.shape M v s : ℂ)) m)
    (fun k ↦ ((i k).val : ZMod (2 ^ K k)))).re

theorem bttbRadix2Matvec_def {d : ℕ} (grid : TensorGrid d) (K : Fin d → ℕ)
    (c : (Fin d → ℝ) → ℝ) (v : GridIdx grid → ℝ) :
    grid.bttbRadix2Matvec K c v = fun i ↦ (ZMod.piVarRadix2IFFT K
      (fun m ↦ ZMod.piVarRadix2FFT K
          (fun s ↦ (grid.paddedKernel (fun k ↦ 2 ^ K k) c s : ℂ)) m *
        ZMod.piVarRadix2FFT K
          (fun s ↦ (ZMod.zeroPad (R := ℝ) grid.shape (fun k ↦ 2 ^ K k) v s : ℂ)) m)
      (fun k ↦ ((i k).val : ZMod (2 ^ K k)))).re := rfl

@[simp, grind =] theorem bttbRadix2Matvec_apply {d : ℕ} (grid : TensorGrid d) (K : Fin d → ℕ)
    (c : (Fin d → ℝ) → ℝ) (v : GridIdx grid → ℝ) (i : GridIdx grid) :
    grid.bttbRadix2Matvec K c v i = (ZMod.piVarRadix2IFFT K
      (fun m ↦ ZMod.piVarRadix2FFT K
          (fun s ↦ (grid.paddedKernel (fun k ↦ 2 ^ K k) c s : ℂ)) m *
        ZMod.piVarRadix2FFT K
          (fun s ↦ (ZMod.zeroPad (R := ℝ) grid.shape (fun k ↦ 2 ^ K k) v s : ℂ)) m)
      (fun k ↦ ((i k).val : ZMod (2 ^ K k)))).re := rfl

/-- The dyadic radix-2 Cooley--Tukey operator `grid.bttbRadix2Matvec K c` agrees identically with
`grid.bttbMatvec (fun k ↦ 2 ^ K k) c`. -/
theorem bttbRadix2Matvec_eq_bttbMatvec {d : ℕ} (grid : TensorGrid d) (K : Fin d → ℕ)
    (c : (Fin d → ℝ) → ℝ) (v : GridIdx grid → ℝ) :
    grid.bttbRadix2Matvec K c v = grid.bttbMatvec (fun k ↦ 2 ^ K k) c v := by
  ext i
  simp only [grid.bttbRadix2Matvec_apply, grid.bttbMatvec_apply,
    ZMod.piVarRadix2IFFT_eq_piVarIDFT, ZMod.piVarRadix2FFT_eq_piVarDFT,
    grid.precomputedSpectrum_apply]

/-- **Dyadic Cooley--Tukey BTTB evaluation**: whenever `2 * grid.shape k - 1 ≤ 2 ^ K k` along each
axis `k`, `grid.stationaryCovMatrix c *ᵥ v` is computed without approximation by the separable
radix-2 Cooley--Tukey FFT/IFFT operator `grid.bttbRadix2Matvec K c v`. -/
theorem stationaryCovMatrix_mulVec_eq_radix2FFT {d : ℕ} (grid : TensorGrid d) {K : Fin d → ℕ}
    (hK : ∀ k, 2 * grid.shape k - 1 ≤ 2 ^ K k) (c : (Fin d → ℝ) → ℝ) (v : GridIdx grid → ℝ) :
    grid.stationaryCovMatrix c *ᵥ v = grid.bttbRadix2Matvec K c v := by
  rw [bttbRadix2Matvec_eq_bttbMatvec, stationaryCovMatrix_mulVec_eq_bttbMatvec grid hK c v]

/-- **Lanczos Rayleigh--Ritz substitution invariance for BTTB operators**: for any even stationary
kernel `c` and valid padding `2 * grid.shape k - 1 ≤ M k`, replacing dense multiplication
`v ↦ grid.stationaryCovMatrix c *ᵥ v` with `grid.bttbRealMatvec M c` produces identical symmetric
tridiagonal Ritz matrices, sorted Ritz values, Ritz vectors, and residuals from any `v₀ ≠ 0`. -/
theorem bttbRealMatvec_symmetric_ritz_invariant {d : ℕ} (grid : TensorGrid d) {M : Fin d → ℕ}
    [∀ k, NeZero (M k)] (hM : ∀ k, 2 * grid.shape k - 1 ≤ M k) {c : (Fin d → ℝ) → ℝ}
    (hc : Function.Even c) {v₀ : EuclideanSpace ℝ (GridIdx grid)} (hv₀ : v₀ ≠ 0)
    {k : ℕ} (hk : 0 < k)
    (hnd : ∀ j, j + 1 < k → arnoldiSubdiag
      (fun v ↦ WithLp.toLp 2 (grid.stationaryCovMatrix c *ᵥ v.ofLp)) v₀ j ≠ 0) :
    let L_dense := fun v : EuclideanSpace ℝ (GridIdx grid) ↦
      WithLp.toLp 2 (grid.stationaryCovMatrix c *ᵥ v.ofLp)
    let L_bttb := fun v : EuclideanSpace ℝ (GridIdx grid) ↦
      WithLp.toLp 2 (grid.bttbRealMatvec M c v.ofLp)
    let H_dense := arnoldiH L_dense v₀ k
    let H_bttb := arnoldiH L_bttb v₀ k
    H_dense = H_bttb ∧ H_dense.IsHermitian ∧ H_bttb.IsHermitian ∧
      ∀ (hH₁ : H_dense.IsHermitian) (hH₂ : H_bttb.IsHermitian),
        hH₁.eigenvalues₀ = hH₂.eigenvalues₀ ∧
        ∀ r : Fin k,
          arnoldiQ L_dense v₀ k *ᵥ ⇑(hH₁.eigenvectorBasis r) =
            arnoldiQ L_bttb v₀ k *ᵥ ⇑(hH₂.eigenvectorBasis r) ∧
          (grid.stationaryCovMatrix c *ᵥ
              (arnoldiQ L_dense v₀ k *ᵥ ⇑(hH₁.eigenvectorBasis r))) -
            hH₁.eigenvalues r •
              (arnoldiQ L_dense v₀ k *ᵥ ⇑(hH₁.eigenvectorBasis r)) =
          (grid.bttbRealMatvec M c
              (arnoldiQ L_bttb v₀ k *ᵥ ⇑(hH₂.eigenvectorBasis r))) -
            hH₂.eigenvalues r •
              (arnoldiQ L_bttb v₀ k *ᵥ ⇑(hH₂.eigenvectorBasis r)) := by
  have hsymm : (grid.stationaryCovMatrix c).IsSymm := grid.stationaryCovMatrix_isSymm_of_even hc
  have hmv : ∀ v, grid.bttbRealMatvec M c v = grid.stationaryCovMatrix c *ᵥ v := fun v ↦
    (grid.stationaryCovMatrix_mulVec_eq_bttbRealMatvec_of_even hM hc v).symm
  obtain ⟨hHeq, hH1, hH2, hrest⟩ :=
    symmetric_ritz_substitution_invariant hsymm (fun _ ↦ rfl) hmv hv₀ hk hnd
  exact ⟨hHeq, hH1, hH2, fun hH₁ hH₂ ↦
    ⟨(hrest hH₁ hH₂).1, fun r ↦ ⟨((hrest hH₁ hH₂).2 r).1, ((hrest hH₁ hH₂).2 r).2.1⟩⟩⟩

end ExactFFTMatvec

/-! ### 3. SPD Stationary Kernel with Negative Circulant-Embedding Spectrum -/

section NegativeEmbeddingSpectrum

/-- The `3`-cell 1D equispaced tensor grid of unit spacing (`shape = ![3]`, `spacing = ![1]`). -/
@[expose] def unitGrid3 : TensorGrid 1 :=
  ⟨![3], fun k ↦ by fin_cases k; norm_num, ![1], fun k ↦ by fin_cases k; norm_num⟩

@[simp, grind =] theorem unitGrid3_shape_zero : unitGrid3.shape 0 = 3 := rfl
@[simp, grind =] theorem unitGrid3_spacing_zero : unitGrid3.spacing 0 = 1 := rfl
@[simp, grind =] theorem unitGrid3_cellCount : unitGrid3.cellCount = 3 := by
  simp [cellCount_def, unitGrid3]

/-- Even stationary covariance kernel on `Fin 1 → ℝ` (`1` at `0`, `3/4` at `±1`, `1/5` at `±2`,
`0` elsewhere), matching `ZMod.negSpecToeplitzKernel` on integer displacements. -/
@[expose] noncomputable def negSpecRealKernel (x : Fin 1 → ℝ) : ℝ :=
  if x 0 = 0 then 1 else if x 0 = 1 ∨ x 0 = -1 then 3 / 4
  else if x 0 = 2 ∨ x 0 = -2 then 1 / 5 else 0

theorem negSpecRealKernel_def : negSpecRealKernel = fun x : Fin 1 → ℝ ↦
    if x 0 = 0 then (1 : ℝ) else if x 0 = 1 ∨ x 0 = -1 then 3 / 4
    else if x 0 = 2 ∨ x 0 = -2 then 1 / 5 else 0 := rfl

@[simp, grind =] theorem negSpecRealKernel_apply (x : Fin 1 → ℝ) : negSpecRealKernel x =
    if x 0 = 0 then 1 else if x 0 = 1 ∨ x 0 = -1 then 3 / 4
    else if x 0 = 2 ∨ x 0 = -2 then 1 / 5 else 0 := rfl

/-- `negSpecRealKernel` is an even stationary kernel (`Function.Even negSpecRealKernel`). -/
theorem negSpecRealKernel_even : Function.Even negSpecRealKernel := by
  intro x; simp only [negSpecRealKernel_apply, Pi.neg_apply]
  have h0 : (-x 0 = 0) ↔ (x 0 = 0) := neg_eq_zero
  have h1 : (-x 0 = 1 ∨ -x 0 = -1) ↔ (x 0 = 1 ∨ x 0 = -1) := by
    constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
  have h2 : (-x 0 = 2 ∨ -x 0 = -2) ↔ (x 0 = 2 ∨ x 0 = -2) := by
    constructor <;> rintro (h | h) <;> [right; left; right; left] <;> linarith
  simp only [h0, h1, h2]

/-- On `unitGrid3`, the discrete `gridKernel` of `negSpecRealKernel` agrees identically with
`ZMod.negSpecToeplitzKernel (z 0)`. -/
theorem gridKernel_unitGrid3_negSpec (z : Fin 1 → ℤ) :
    unitGrid3.gridKernel negSpecRealKernel z = ZMod.negSpecToeplitzKernel (z 0) := by
  rw [gridKernel_apply, negSpecRealKernel_apply, unitGrid3_spacing_zero, mul_one,
    ZMod.negSpecToeplitzKernel_apply]
  have h0 : ((z 0 : ℝ) = 0) ↔ z 0 = 0 := Int.cast_eq_zero
  have h1 : ((z 0 : ℝ) = 1 ∨ (z 0 : ℝ) = -1) ↔ (z 0 = 1 ∨ z 0 = -1) :=
    ⟨fun h ↦ h.elim (fun h ↦ Or.inl (by exact_mod_cast h))
      (fun h ↦ Or.inr (Int.cast_injective (α := ℝ) (by simpa using h))),
     fun h ↦ h.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])⟩
  have h2 : ((z 0 : ℝ) = 2 ∨ (z 0 : ℝ) = -2) ↔ (z 0 = 2 ∨ z 0 = -2) :=
    ⟨fun h ↦ h.elim (fun h ↦ Or.inl (by exact_mod_cast h))
      (fun h ↦ Or.inr (Int.cast_injective (α := ℝ) (by simpa using h))),
     fun h ↦ h.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])⟩
  simp only [h0, h1, h2]

/-- The `3 × 3` stationary covariance matrix `unitGrid3.stationaryCovMatrix negSpecRealKernel` is
strictly positive definite (`Matrix.PosDef`). -/
theorem posDef_stationaryCovMatrix_unitGrid3_negSpec :
    (unitGrid3.stationaryCovMatrix negSpecRealKernel).PosDef := by
  have hsub := unitGrid3.stationaryCovMatrix_finOne_eq_toeplitzMatrix negSpecRealKernel
  have hker : (fun k : ℤ ↦ negSpecRealKernel (fun _ ↦ (k : ℝ) * unitGrid3.spacing 0)) =
      ZMod.negSpecToeplitzKernel := by
    ext k; have hg := gridKernel_unitGrid3_negSpec (fun _ ↦ k); rw [gridKernel_apply] at hg
    simpa [show (fun x : Fin 1 ↦ (k : ℝ) * unitGrid3.spacing x) =
      (fun _ : Fin 1 ↦ (k : ℝ) * unitGrid3.spacing 0) from
        funext fun x ↦ by obtain rfl : x = 0 := Fin.eq_zero x; rfl] using hg
  rw [hker] at hsub
  have hpd : ((unitGrid3.stationaryCovMatrix negSpecRealKernel).submatrix
      (finOneGridIdxEquiv unitGrid3).symm (finOneGridIdxEquiv unitGrid3).symm).PosDef := by
    rw [hsub]; exact Matrix.posDef_toeplitzMatrix_negSpecToeplitzKernel
  have heq : unitGrid3.stationaryCovMatrix negSpecRealKernel =
      ((unitGrid3.stationaryCovMatrix negSpecRealKernel).submatrix
        (finOneGridIdxEquiv unitGrid3).symm (finOneGridIdxEquiv unitGrid3).symm).submatrix
        (finOneGridIdxEquiv unitGrid3) (finOneGridIdxEquiv unitGrid3) := by
    ext i j; simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [heq]; exact hpd.submatrix (finOneGridIdxEquiv unitGrid3).injective

private lemma piVarDFT_finOne_eq_dft {M : ℕ} [NeZero M] (f : (Fin 1 → ZMod M) → ℂ)
    (m : Fin 1 → ZMod M) :
    ZMod.piVarDFT (fun _ : Fin 1 ↦ M) f m = 𝓕 (fun s : ZMod M ↦ f (fun _ ↦ s)) (m 0) := by
  rw [← ZMod.foldl_axisDFT_eq_piVarDFT]
  have hr : List.finRange 1 = [0] := rfl
  rw [hr, List.foldl_cons, List.foldl_nil, ZMod.axisDFT_apply]
  exact congrArg (𝓕 · (m 0)) (funext fun s ↦ congrArg f (funext fun k ↦ by
    obtain rfl : k = 0 := Fin.eq_zero k; simp))

/-- At padding `M = fun _ ↦ 6` (`6 ≥ 2 * 3 - 1`), the precomputed Fourier spectrum of the SPD
covariance matrix `unitGrid3.stationaryCovMatrix negSpecRealKernel` is purely real (`im = 0`) yet
strictly negative (`re = -1 / 10 < 0`) at the Nyquist mode `m = fun _ ↦ 3`. -/
theorem precomputedSpectrum_unitGrid3_negSpec_three :
    let M6 : Fin 1 → ℕ := fun _ ↦ 6
    let m₃ : Fin 1 → ZMod 6 := fun _ ↦ 3
    (unitGrid3.precomputedSpectrum M6 negSpecRealKernel m₃).im = 0 ∧
      (unitGrid3.precomputedSpectrum M6 negSpecRealKernel m₃).re = -1 / 10 ∧
      (unitGrid3.precomputedSpectrum M6 negSpecRealKernel m₃).re < 0 := by
  intro M6 m₃
  have hpad : ∀ s : ZMod 6, unitGrid3.paddedKernel M6 negSpecRealKernel (fun _ ↦ s) =
      ZMod.toeplitzEmbedKernel1D 3 6 ZMod.negSpecToeplitzKernel s := by
    intro s; rw [paddedKernel_apply, ZMod.toeplitzEmbedKernel1D_apply]
    cases hs : ZMod.signedDisp? 3 6 s with
    | none =>
      rw [ZMod.signedMultiDisp?_eq_none_iff.mpr ⟨0, hs⟩, Option.elim_none, Option.elim_none]
    | some z =>
      have hsome : ZMod.signedMultiDisp? unitGrid3.shape M6 (fun _ ↦ s) = some (fun _ ↦ z) :=
        ZMod.signedMultiDisp?_eq_some_iff.mpr fun k ↦ by
          obtain rfl : k = 0 := Fin.eq_zero k; exact hs
      rw [hsome, Option.elim_some, Option.elim_some, gridKernel_unitGrid3_negSpec]
  have hdft : unitGrid3.precomputedSpectrum M6 negSpecRealKernel m₃ =
      𝓕 (fun s : ZMod 6 ↦ (ZMod.toeplitzEmbedKernel1D (R := ℝ) 3 6
        ZMod.negSpecToeplitzKernel s : ℂ)) (3 : ZMod 6) := by
    rw [precomputedSpectrum_apply, piVarDFT_finOne_eq_dft]
    exact congrArg (𝓕 · (3 : ZMod 6)) (funext fun s ↦ congrArg Complex.ofReal (hpad s))
  rw [hdft]; exact ZMod.dft_toeplitzEmbedKernel1D_negSpec_three

/-- Direct circulant-embedding sampling fails at `M = fun _ ↦ 6` for `negSpecRealKernel`: the
embedded real circulant matrix
`Matrix.multiCirculant (fun _ ↦ 6) (unitGrid3.paddedKernel (fun _ ↦ 6) negSpecRealKernel)` is
**not** positive semidefinite, even though `unitGrid3.stationaryCovMatrix negSpecRealKernel` is
positive definite (`lines 168--172`, `234--236`). -/
theorem not_posSemidef_multiCirculant_unitGrid3_negSpec :
    let M6 : Fin 1 → ℕ := fun _ ↦ 6
    ¬ (Matrix.multiCirculant M6 (unitGrid3.paddedKernel M6 negSpecRealKernel)).PosSemidef := by
  intro M6 hpsd
  let m₃ : Fin 1 → ZMod 6 := fun _ ↦ 3
  let w : (Fin 1 → ZMod 6) → ℝ := fun x ↦ (ZMod.piVarAddChar M6 m₃ x).re
  have hw_im : ∀ x : Fin 1 → ZMod 6, (ZMod.piVarAddChar M6 m₃ x).im = 0 := by
    intro x; rw [ZMod.piVarAddChar_apply, Fin.prod_univ_one]
    have hhalf : ZMod.stdAddChar (3 : ZMod 6) = -1 := ZMod.stdAddChar_half_period (h := 3) rfl
    have hmul : ∀ a : ZMod 6, (3 : ZMod 6) * a = 0 ∨ (3 : ZMod 6) * a = 3 := by decide
    rcases hmul (x 0) with h0 | h3
    · dsimp [m₃]; rw [h0, AddChar.map_zero_eq_one]; rfl
    · dsimp [m₃]; rw [h3, hhalf]; norm_num
  have hw_cast : (fun x : Fin 1 → ZMod 6 ↦ (w x : ℂ)) = fun x ↦ ZMod.piVarAddChar M6 m₃ x := by
    ext x; refine Complex.ext (by simp [w]) (by rw [Complex.ofReal_im, hw_im x])
  have hnonneg : 0 ≤ star w ⬝ᵥ
      (Matrix.multiCirculant M6 (unitGrid3.paddedKernel M6 negSpecRealKernel) *ᵥ w) :=
    hpsd.dotProduct_mulVec_nonneg w
  have hstar_w : star w = w := rfl
  rw [hstar_w] at hnonneg
  have hcomplex : ((w ⬝ᵥ
        (Matrix.multiCirculant M6 (unitGrid3.paddedKernel M6 negSpecRealKernel) *ᵥ w) : ℝ) : ℂ) =
      (unitGrid3.precomputedSpectrum M6 negSpecRealKernel m₃) * (6 : ℂ) := by
    have hlhs : ((w ⬝ᵥ (Matrix.multiCirculant M6
            (unitGrid3.paddedKernel M6 negSpecRealKernel) *ᵥ w) : ℝ) : ℂ) =
        star (fun x ↦ ZMod.piVarAddChar M6 m₃ x) ⬝ᵥ
          (Matrix.multiCirculant M6
            (fun s ↦ (unitGrid3.paddedKernel M6 negSpecRealKernel s : ℂ)) *ᵥ
            (fun x ↦ ZMod.piVarAddChar M6 m₃ x)) := by
      have hconj : star (fun x ↦ ZMod.piVarAddChar M6 m₃ x) = fun x ↦ (w x : ℂ) := by
        ext x; rw [Pi.star_apply, ← congrFun hw_cast x, Complex.star_def, Complex.conj_ofReal]
      rw [hconj, ← hw_cast]
      simp only [dotProduct, Matrix.mulVec, Matrix.multiCirculant_apply, Complex.ofReal_sum,
        Complex.ofReal_mul]; rfl
    rw [hlhs, Matrix.multiCirculant_mulVec_piVarAddChar, dotProduct_smul, smul_eq_mul,
      ← precomputedSpectrum_apply]
    have hnorm : star (fun x ↦ ZMod.piVarAddChar M6 m₃ x) ⬝ᵥ
        (fun x ↦ ZMod.piVarAddChar M6 m₃ x) = (6 : ℂ) := by
      rw [dotProduct]
      have h1 : ∀ x : Fin 1 → ZMod 6,
          (star (fun y ↦ ZMod.piVarAddChar M6 m₃ y)) x * ZMod.piVarAddChar M6 m₃ x = 1 := fun x ↦ by
        rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj',
          ZMod.norm_piVarAddChar M6 m₃ x, Complex.ofReal_one, one_pow]
      simp_rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : Fintype.card (Fin 1 → ZMod 6) = 6 := by simp
      rw [Finset.card_univ, hcard]; norm_num
    rw [hnorm, mul_comm]
  have hre := congrArg Complex.re hcomplex
  obtain ⟨him_m3, hre_m3, _⟩ := precomputedSpectrum_unitGrid3_negSpec_three
  simp only [Complex.ofReal_re, Complex.mul_re] at hre
  change _ = (unitGrid3.precomputedSpectrum (fun _ ↦ 6) negSpecRealKernel (fun _ ↦ 3)).re *
      Complex.re 6 -
    (unitGrid3.precomputedSpectrum (fun _ ↦ 6) negSpecRealKernel (fun _ ↦ 3)).im *
      Complex.im 6 at hre
  rw [hre_m3, him_m3] at hre; norm_num at hre; linarith

/-- Despite the negative circulant eigenvalue `-1 / 10` at `M = fun _ ↦ 6`, the real-spectrum BTTB
operator `unitGrid3.bttbRealMatvec (fun _ ↦ 6) negSpecRealKernel` computes the exact covariance
product `unitGrid3.stationaryCovMatrix negSpecRealKernel *ᵥ v` for every `v`. -/
theorem stationaryCovMatrix_unitGrid3_negSpec_eq_bttbRealMatvec (v : GridIdx unitGrid3 → ℝ) :
    unitGrid3.stationaryCovMatrix negSpecRealKernel *ᵥ v =
      unitGrid3.bttbRealMatvec (fun _ ↦ 6) negSpecRealKernel v :=
  unitGrid3.stationaryCovMatrix_mulVec_eq_bttbRealMatvec_of_even
    (fun k ↦ by fin_cases k; decide) negSpecRealKernel_even v

/-- Consequently, Lanczos / Arnoldi iterates and Rayleigh--Ritz eigenpairs driven by
`unitGrid3.bttbRealMatvec (fun _ ↦ 6) negSpecRealKernel` are identical to those of the dense SPD
matrix `unitGrid3.stationaryCovMatrix negSpecRealKernel`, notwithstanding the indefinite circulant
embedding. -/
theorem unitGrid3_negSpec_krylov_ritz_invariant
    {v₀ : EuclideanSpace ℝ (GridIdx unitGrid3)} (hv₀ : v₀ ≠ 0) {k : ℕ} (hk : 0 < k)
    (hnd : ∀ j, j + 1 < k → arnoldiSubdiag
      (fun v ↦ WithLp.toLp 2 (unitGrid3.stationaryCovMatrix negSpecRealKernel *ᵥ v.ofLp))
      v₀ j ≠ 0) :
    let L_dense := fun v : EuclideanSpace ℝ (GridIdx unitGrid3) ↦
      WithLp.toLp 2 (unitGrid3.stationaryCovMatrix negSpecRealKernel *ᵥ v.ofLp)
    let L_bttb := fun v : EuclideanSpace ℝ (GridIdx unitGrid3) ↦
      WithLp.toLp 2 (unitGrid3.bttbRealMatvec (fun _ ↦ 6) negSpecRealKernel v.ofLp)
    let H_dense := arnoldiH L_dense v₀ k
    let H_bttb := arnoldiH L_bttb v₀ k
    H_dense = H_bttb ∧ H_dense.IsHermitian ∧ H_bttb.IsHermitian ∧
      ∀ (hH₁ : H_dense.IsHermitian) (hH₂ : H_bttb.IsHermitian),
        hH₁.eigenvalues₀ = hH₂.eigenvalues₀ := by
  have hfull := unitGrid3.bttbRealMatvec_symmetric_ritz_invariant
    (M := fun _ ↦ 6) (fun r ↦ by fin_cases r; decide) negSpecRealKernel_even hv₀ hk hnd
  exact ⟨hfull.1, hfull.2.1, hfull.2.2.1, fun hH₁ hH₂ ↦ (hfull.2.2.2 hH₁ hH₂).1⟩

end NegativeEmbeddingSpectrum

/-! ### 4. Row-Major Multi-Index Flattening and Storage / Arithmetic Complexity -/

section FlatteningAndComplexity

/-- Recursive row-major mixed-radix bijection `((k : Fin d) → Fin (s k)) ≃ Fin (∏ k, s k)`,
mapping `i` on `d + 1` axes to `(i 0) * (∏_{k ≥ 1} s k) + flatten(tail i)`. -/
@[expose]
def shapeRowMajorEquiv : ∀ {d : ℕ} (s : Fin d → ℕ), ((k : Fin d) → Fin (s k)) ≃ Fin (∏ k, s k)
  | 0, _ =>
    { toFun := fun _ ↦ ⟨0, by simp⟩
      invFun := fun _ k ↦ Fin.elim0 k
      left_inv := fun _ ↦ funext fun k ↦ Fin.elim0 k
      right_inv := fun j ↦ by
        apply Fin.ext; have hj : j.val < 1 := by simpa using j.isLt
        change 0 = j.val; omega }
  | _ + 1, s =>
    ((Fin.consEquiv (fun k ↦ Fin (s k))).symm.trans
      (Equiv.prodCongr (Equiv.refl (Fin (s 0))) (shapeRowMajorEquiv (fun k ↦ s k.succ)))).trans
      (finProdFinEquiv.trans (finCongr (Fin.prod_univ_succ s).symm))

@[simp, grind =] theorem shapeRowMajorEquiv_zero_val (s : Fin 0 → ℕ)
    (i : (k : Fin 0) → Fin (s k)) : (shapeRowMajorEquiv s i).val = 0 := rfl

/-- Exact mixed-radix linear index recurrence for `shapeRowMajorEquiv` on `d + 1` axes. -/
@[simp, grind =] theorem shapeRowMajorEquiv_succ_val {d : ℕ} (s : Fin (d + 1) → ℕ)
    (i : (k : Fin (d + 1)) → Fin (s k)) :
    (shapeRowMajorEquiv s i).val =
      (i 0).val * (∏ k : Fin d, s k.succ) +
        (shapeRowMajorEquiv (fun k ↦ s k.succ) (fun k ↦ i k.succ)).val := by
  simp only [shapeRowMajorEquiv, Equiv.trans_apply, Fin.consEquiv_symm_apply, Equiv.prodCongr_apply,
    Equiv.coe_refl, id_eq, Prod.map_apply, finCongr_apply, Fin.val_cast]
  change (shapeRowMajorEquiv (fun k ↦ s k.succ) (Fin.tail i)).val +
      (∏ k : Fin d, s k.succ) * (i 0).val = _
  rw [show Fin.tail i = fun k : Fin d ↦ i k.succ from rfl]; ring

/-- Row-major mixed-radix flattening equivalence `GridIdx grid ≃ Fin grid.cellCount` identifying
multi-indices on an equispaced tensor grid with flat linear indices `0, ..., N - 1`. -/
@[expose]
def GridIdx.rowMajorEquiv {d : ℕ} (grid : TensorGrid d) : GridIdx grid ≃ Fin grid.cellCount :=
  (shapeRowMajorEquiv grid.shape).trans (finCongr grid.cellCount_def.symm)

theorem GridIdx.rowMajorEquiv_def {d : ℕ} (grid : TensorGrid d) :
    GridIdx.rowMajorEquiv grid =
      (shapeRowMajorEquiv grid.shape).trans (finCongr grid.cellCount_def.symm) := rfl

@[simp, grind =] theorem GridIdx.rowMajorEquiv_val {d : ℕ} (grid : TensorGrid d)
    (i : GridIdx grid) :
    (GridIdx.rowMajorEquiv grid i).val = (shapeRowMajorEquiv grid.shape i).val := rfl

/-- On `d + 1` axes, `GridIdx.rowMajorEquiv` satisfies `(i 0) * (∏_{k ≥ 1} n_k) + tail_index`. -/
theorem GridIdx.rowMajorEquiv_succ_val {d : ℕ} (grid : TensorGrid (d + 1)) (i : GridIdx grid) :
    (GridIdx.rowMajorEquiv grid i).val =
      (i 0).val * (∏ k : Fin d, grid.shape k.succ) +
        (shapeRowMajorEquiv (fun k ↦ grid.shape k.succ) (fun k ↦ i k.succ)).val := by
  rw [GridIdx.rowMajorEquiv_val, shapeRowMajorEquiv_succ_val]

/-- On a 1D grid, `GridIdx.rowMajorEquiv` preserves the coordinate `(i 0).val`. -/
theorem GridIdx.rowMajorEquiv_finOne_val (grid : TensorGrid 1)
    (i : GridIdx grid) : (GridIdx.rowMajorEquiv grid i).val = (i 0).val := by
  rw [GridIdx.rowMajorEquiv_succ_val grid]; simp

/-- On a 2D grid of shape `(n_0, n_1)`, `GridIdx.rowMajorEquiv` maps `(i_0, i_1)` to the standard
row-major offset `i_0 * n_1 + i_1`. -/
theorem GridIdx.rowMajorEquiv_finTwo_val (grid : TensorGrid 2) (i : GridIdx grid) :
    (GridIdx.rowMajorEquiv grid i).val = (i 0).val * grid.shape 1 + (i 1).val := by
  rw [GridIdx.rowMajorEquiv_succ_val, shapeRowMajorEquiv_succ_val]; simp

/-- Flattening `grid.stationaryCovMatrix c` into an `N × N` dense matrix on `Fin grid.cellCount`
via `GridIdx.rowMajorEquiv` commutes with matrix--vector multiplication (`lines 189--195`). -/
theorem stationaryCovMatrix_submatrix_rowMajorEquiv {d : ℕ} (grid : TensorGrid d)
    (c : (Fin d → ℝ) → ℝ) (v : GridIdx grid → ℝ) :
    ((grid.stationaryCovMatrix c).submatrix (GridIdx.rowMajorEquiv grid).symm
        (GridIdx.rowMajorEquiv grid).symm) *ᵥ (v ∘ (GridIdx.rowMajorEquiv grid).symm) =
      (grid.stationaryCovMatrix c *ᵥ v) ∘ (GridIdx.rowMajorEquiv grid).symm := by
  ext r; simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  exact Fintype.sum_equiv (GridIdx.rowMajorEquiv grid).symm _ _ fun _ ↦ rfl

/-- Tail `d`-dimensional tensor grid obtained by dropping coordinate axis `0` of a
`(d + 1)`-dimensional tensor grid. -/
@[expose] def tail {d : ℕ} (grid : TensorGrid (d + 1)) : TensorGrid d where
  shape k := grid.shape k.succ
  shape_pos k := grid.shape_pos k.succ
  spacing k := grid.spacing k.succ
  spacing_pos k := grid.spacing_pos k.succ

theorem tail_shape {d : ℕ} (grid : TensorGrid (d + 1)) (k : Fin d) :
    grid.tail.shape k = grid.shape k.succ := rfl

theorem tail_spacing {d : ℕ} (grid : TensorGrid (d + 1)) (k : Fin d) :
    grid.tail.spacing k = grid.spacing k.succ := rfl

/-- Head/tail multi-index splitting `GridIdx grid ≃ Fin (grid.shape 0) × GridIdx grid.tail`
partitioning a `(d + 1)`-level BTTB matrix into `n_0 × n_0` Toeplitz blocks of `d`-level
Toeplitz submatrices (`lines 189--195`). -/
@[expose] def headTailEquiv {d : ℕ} (grid : TensorGrid (d + 1)) :
    GridIdx grid ≃ Fin (grid.shape 0) × GridIdx grid.tail :=
  (Fin.consEquiv (fun k ↦ Fin (grid.shape k))).symm

@[simp, grind =] theorem headTailEquiv_apply {d : ℕ} (grid : TensorGrid (d + 1))
    (i : GridIdx grid) : grid.headTailEquiv i = (i 0, fun k : Fin d ↦ i k.succ) := rfl

@[simp, grind =] theorem headTailEquiv_symm_apply_zero {d : ℕ} (grid : TensorGrid (d + 1))
    (a : Fin (grid.shape 0)) (i' : GridIdx grid.tail) :
    grid.headTailEquiv.symm (a, i') 0 = a := rfl

@[simp, grind =] theorem headTailEquiv_symm_apply_succ {d : ℕ} (grid : TensorGrid (d + 1))
    (a : Fin (grid.shape 0)) (i' : GridIdx grid.tail) (k : Fin d) :
    grid.headTailEquiv.symm (a, i') k.succ = i' k := rfl

/-- Row-major linear flattening agrees with the block-stride offset `a * N_tail + flat(i')`. -/
theorem rowMajorEquiv_headTailEquiv_symm_val {d : ℕ} (grid : TensorGrid (d + 1))
    (a : Fin (grid.shape 0)) (i' : GridIdx grid.tail) :
    (GridIdx.rowMajorEquiv grid (grid.headTailEquiv.symm (a, i'))).val =
      a.val * grid.tail.cellCount + (GridIdx.rowMajorEquiv grid.tail i').val := by
  rw [GridIdx.rowMajorEquiv_succ_val grid]; rfl

/-- **Recursive `(d + 1)`-level block-Toeplitz (BTTB) decomposition** (`lines 189--195`): for
outer indices `a, b : Fin (grid.shape 0)`, the `(a, b)` block of `grid.stationaryCovMatrix c`
equals the `d`-level stationary Toeplitz covariance matrix on `grid.tail` generated by the
outer-displacement slice `h' ↦ c (Fin.cons ((a - b) * h_0) h')`. -/
theorem stationaryCovMatrix_blockToeplitz {d : ℕ} (grid : TensorGrid (d + 1))
    (c : (Fin (d + 1) → ℝ) → ℝ) (a b : Fin (grid.shape 0)) (i' j' : GridIdx grid.tail) :
    grid.stationaryCovMatrix c
        (grid.headTailEquiv.symm (a, i')) (grid.headTailEquiv.symm (b, j')) =
      grid.tail.stationaryCovMatrix
        (fun h' ↦ c (Fin.cons ((((a : ℤ) - (b : ℤ) : ℤ) : ℝ) * grid.spacing 0) h')) i' j' := by
  simp only [stationaryCovMatrix_apply]
  congr 1; ext k
  refine Fin.cases ?_ (fun k' ↦ ?_) k
  · simp only [Pi.sub_apply, cellPoint_apply, headTailEquiv_symm_apply_zero, Fin.cons_zero,
      Int.cast_sub, Int.cast_natCast]
    ring
  · simp only [Pi.sub_apply, cellPoint_apply, headTailEquiv_symm_apply_succ, Fin.cons_succ,
      tail_spacing]

/-- Outer-block Toeplitz invariance: blocks `(a₁, b₁)` and `(a₂, b₂)` of
`grid.stationaryCovMatrix c` coincide whenever `(a₁ : ℤ) - b₁ = (a₂ : ℤ) - b₂`. -/
theorem stationaryCovMatrix_blockToeplitz_shift_invariant {d : ℕ} (grid : TensorGrid (d + 1))
    (c : (Fin (d + 1) → ℝ) → ℝ) {a₁ b₁ a₂ b₂ : Fin (grid.shape 0)}
    (hdisp : (a₁ : ℤ) - (b₁ : ℤ) = (a₂ : ℤ) - (b₂ : ℤ)) (i' j' : GridIdx grid.tail) :
    grid.stationaryCovMatrix c
        (grid.headTailEquiv.symm (a₁, i')) (grid.headTailEquiv.symm (b₁, j')) =
      grid.stationaryCovMatrix c
        (grid.headTailEquiv.symm (a₂, i')) (grid.headTailEquiv.symm (b₂, j')) := by
  rw [grid.stationaryCovMatrix_blockToeplitz, grid.stationaryCovMatrix_blockToeplitz, hdisp]

/-- Recursive `(d + 1)`-level block-Toeplitz decomposition directly on `Matrix.multiToeplitz`. -/
theorem multiToeplitz_blockToeplitz {d : ℕ} (grid : TensorGrid (d + 1)) (g : (Fin (d + 1) → ℤ) → ℝ)
    (a b : Fin (grid.shape 0)) (i' j' : GridIdx grid.tail) :
    Matrix.multiToeplitz grid.shape g
        (grid.headTailEquiv.symm (a, i')) (grid.headTailEquiv.symm (b, j')) =
      Matrix.multiToeplitz grid.tail.shape
        (fun z' ↦ g (Fin.cons ((a : ℤ) - (b : ℤ)) z')) i' j' := by
  simp only [Matrix.multiToeplitz_apply]
  congr 1; ext k
  refine Fin.cases ?_ (fun k' ↦ ?_) k <;> simp [tail_shape grid]

/-- Minimal valid circulant-embedding length `2 * grid.shape k - 1` along coordinate axis `k`. -/
@[expose] def minPaddedShape {d : ℕ} (grid : TensorGrid d) (k : Fin d) : ℕ := 2 * grid.shape k - 1

theorem minPaddedShape_def {d : ℕ} (grid : TensorGrid d) :
    grid.minPaddedShape = fun k ↦ 2 * grid.shape k - 1 := rfl

@[simp, grind =] theorem minPaddedShape_apply {d : ℕ} (grid : TensorGrid d) (k : Fin d) :
    grid.minPaddedShape k = 2 * grid.shape k - 1 := rfl

/-- Every coordinate of `grid.minPaddedShape` is strictly positive (`2 * n_k - 1 ≥ 1`). -/
theorem minPaddedShape_pos {d : ℕ} (grid : TensorGrid d) (k : Fin d) :
    0 < grid.minPaddedShape k := by
  have hk := grid.shape_pos k; rw [minPaddedShape_apply]; omega

/-- `NeZero` instance for every coordinate of `grid.minPaddedShape`. -/
instance instNeZeroMinPaddedShape {d : ℕ} (grid : TensorGrid d) (k : Fin d) :
    NeZero (grid.minPaddedShape k) := ⟨(grid.minPaddedShape_pos k).ne'⟩

/-- `grid.minPaddedShape` satisfies the exact Toeplitz circulant-embedding condition. -/
theorem two_mul_shape_sub_one_le_minPaddedShape {d : ℕ} (grid : TensorGrid d) (k : Fin d) :
    2 * grid.shape k - 1 ≤ grid.minPaddedShape k := by
  rw [grid.minPaddedShape_apply]

/-- Total number of distinct `d`-level Toeplitz displacement entries `∏ k, (2 * n_k - 1)` (also the
minimal valid circulant-embedding array size). -/
@[expose] def minPaddedCount {d : ℕ} (grid : TensorGrid d) : ℕ := ∏ k, grid.minPaddedShape k

theorem minPaddedCount_def {d : ℕ} (grid : TensorGrid d) :
    grid.minPaddedCount = ∏ k, grid.minPaddedShape k := rfl

/-- Exactly `grid.minPaddedCount = ∏ k, (2 * n_k - 1)` indices in `(k : Fin d) → ZMod (M k)` carry
defined signed displacements under `ZMod.signedMultiDisp?` whenever `2 * n_k - 1 ≤ M k`
(`lines 207--210`). -/
theorem card_filter_isSome_signedMultiDisp? {d : ℕ} (grid : TensorGrid d) {M : Fin d → ℕ}
    [∀ k, NeZero (M k)] (hM : ∀ k, 2 * grid.shape k - 1 ≤ M k) :
    (Finset.univ.filter fun j : (k : Fin d) → ZMod (M k) ↦
      (ZMod.signedMultiDisp? grid.shape M j).isSome).card = grid.minPaddedCount := by
  classical
  have hset : (Finset.univ.filter fun j : (k : Fin d) → ZMod (M k) ↦
        (ZMod.signedMultiDisp? grid.shape M j).isSome) =
      Fintype.piFinset (fun k : Fin d ↦ Finset.univ.filter fun jk : ZMod (M k) ↦
        (ZMod.signedDisp? (grid.shape k) (M k) jk).isSome) := by
    ext j; simp [Fintype.mem_piFinset, ZMod.signedMultiDisp?_isSome_iff]
  rw [hset, Fintype.card_piFinset, minPaddedCount_def]
  exact Finset.prod_congr rfl fun k _ ↦
    ZMod.card_filter_isSome_signedDisp? (grid.shape k) (M k) (hM k)

/-- In 1D, the undefined dead-zone locus of `ZMod.signedDisp? n M` has exact cardinality
`M - (2 * n - 1)` when `2 * n - 1 ≤ M` (`lines 209--210`). -/
theorem card_filter_isNone_signedDisp? {n M : ℕ} [NeZero M] (hM : 2 * n - 1 ≤ M) :
    (Finset.univ.filter fun j : ZMod M ↦ (ZMod.signedDisp? n M j).isNone).card =
      M - (2 * n - 1) := by
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (ZMod M)))
    (p := fun j ↦ (ZMod.signedDisp? n M j).isSome)
  have hnot : (Finset.univ.filter fun j : ZMod M ↦
      ¬ ((ZMod.signedDisp? n M j).isSome = true)) =
      Finset.univ.filter fun j : ZMod M ↦ (ZMod.signedDisp? n M j).isNone := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true,
      Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
  rw [hnot, ZMod.card_filter_isSome_signedDisp? n M hM, Finset.card_univ, ZMod.card] at hsplit
  omega

/-- Multi-axis dead-zone count: exactly `(∏ k, M k) - grid.minPaddedCount` indices in
`(k : Fin d) → ZMod (M k)` have undefined `ZMod.signedMultiDisp?`. -/
theorem card_filter_isNone_signedMultiDisp? {d : ℕ} (grid : TensorGrid d) {M : Fin d → ℕ}
    [∀ k, NeZero (M k)] (hM : ∀ k, 2 * grid.shape k - 1 ≤ M k) :
    (Finset.univ.filter fun j : (k : Fin d) → ZMod (M k) ↦
      (ZMod.signedMultiDisp? grid.shape M j).isNone).card =
      (∏ k, M k) - grid.minPaddedCount := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset ((k : Fin d) → ZMod (M k))))
    (p := fun j ↦ (ZMod.signedMultiDisp? grid.shape M j).isSome)
  have hnot : (Finset.univ.filter fun j : (k : Fin d) → ZMod (M k) ↦
      ¬ ((ZMod.signedMultiDisp? grid.shape M j).isSome = true)) =
      Finset.univ.filter fun j : (k : Fin d) → ZMod (M k) ↦
        (ZMod.signedMultiDisp? grid.shape M j).isNone := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Bool.not_eq_true,
      Option.isSome_eq_false_iff, Option.isNone_iff_eq_none]
  rw [hnot, grid.card_filter_isSome_signedMultiDisp? hM, Finset.card_univ, Fintype.card_pi]
    at hsplit
  simp_rw [ZMod.card] at hsplit; omega

/-- **Zero dead-zone at minimal padding** (`line 210`): when `M_k = 2 * n_k - 1` along every axis,
every padded multi-index corresponds to a valid cell displacement (zero undefined indices). -/
theorem isSome_signedMultiDisp?_minPaddedShape {d : ℕ} (grid : TensorGrid d)
    (j : (k : Fin d) → ZMod (grid.minPaddedShape k)) :
    (ZMod.signedMultiDisp? grid.shape grid.minPaddedShape j).isSome = true := by
  rw [ZMod.signedMultiDisp?_isSome_iff]
  intro k
  by_cases hj : (j k).val < grid.shape k
  · rw [ZMod.signedDisp?_lt hj, Option.isSome_some]
  · have hle : grid.minPaddedShape k - grid.shape k + 1 ≤ (j k).val := by
      have hmin : grid.minPaddedShape k = 2 * grid.shape k - 1 := rfl
      have := grid.shape_pos k; omega
    rw [ZMod.signedDisp?_ge (grid.two_mul_shape_sub_one_le_minPaddedShape k) hle,
      Option.isSome_some]

/-- At minimal padding `M_k = 2 * n_k - 1`, the undefined dead-zone filter is empty. -/
theorem filter_isNone_signedMultiDisp?_minPaddedShape {d : ℕ} (grid : TensorGrid d) :
    (Finset.univ.filter fun j : (k : Fin d) → ZMod (grid.minPaddedShape k) ↦
      (ZMod.signedMultiDisp? grid.shape grid.minPaddedShape j).isNone) = ∅ := by
  rw [Finset.filter_eq_empty_iff]; intro j _
  have hsome := grid.isSome_signedMultiDisp?_minPaddedShape j
  cases h : ZMod.signedMultiDisp? grid.shape grid.minPaddedShape j with
  | none => simp [h] at hsome
  | some _ => simp

/-- **Storage price of `d`-D circulant embedding** (`lines 240--243`, Table 2):
the minimal padded size (and distinct Toeplitz generator entry count) satisfies
`∏ k, (2 * n_k - 1) ≤ 2 ^ d * N`. -/
theorem prod_two_mul_sub_one_le_two_pow_mul_cellCount {d : ℕ} (grid : TensorGrid d) :
    grid.minPaddedCount ≤ 2 ^ d * grid.cellCount := by
  rw [grid.minPaddedCount_def, grid.cellCount_def,
    show (2 ^ d : ℕ) = ∏ _k : Fin d, 2 by simp, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun k _ ↦ by
    rw [minPaddedShape_apply]; omega

/-- Strict BTTB generator storage saving over dense covariance storage `N ^ 2`: for every tensor
grid with `2 ≤ grid.cellCount`, `grid.minPaddedCount < grid.cellCount ^ 2`
(`∏ k, (2 * n_k - 1) < N ^ 2`). -/
theorem prod_minPadded_lt_sq {d : ℕ} (grid : TensorGrid d) (hN : 2 ≤ grid.cellCount) :
    grid.minPaddedCount < grid.cellCount ^ 2 := by
  rw [minPaddedCount_def, cellCount_def, sq, ← Finset.prod_mul_distrib]
  have hexists : ∃ k₀ : Fin d, 2 ≤ grid.shape k₀ := by
    by_contra hall; push Not at hall
    have hprod : ∏ k : Fin d, grid.shape k = 1 :=
      Finset.prod_eq_one fun k _ ↦ by have hk := grid.shape_pos k; have hk2 := hall k; omega
    rw [cellCount_def, hprod] at hN; omega
  obtain ⟨k₀, hk₀⟩ := hexists
  refine Finset.prod_lt_prod₀ (fun k _ ↦ grid.minPaddedShape_pos k) (fun k _ ↦ ?_)
    ⟨k₀, Finset.mem_univ k₀, ?_⟩
  · have hk : 1 ≤ grid.shape k := grid.shape_pos k
    obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk
    rw [minPaddedShape_apply, ht, show 2 * (1 + t) - 1 = 2 * t + 1 by omega]; nlinarith
  · obtain ⟨t, ht⟩ := Nat.exists_eq_add_of_le hk₀
    rw [minPaddedShape_apply, ht, show 2 * (2 + t) - 1 = 2 * t + 3 by omega]; nlinarith

/-- If a dyadic FFT padding `2 ^ K k` satisfies `2 ^ K k ≤ 2 * grid.shape k` on every axis (exact
axis doubling), then the total FFT embedding size `ZMod.piVarRadix2Size K` is at most
`2 ^ d * grid.cellCount` (`lines 240--243`). -/
theorem piVarRadix2Size_le_two_pow_mul_cellCount {d : ℕ} (grid : TensorGrid d) {K : Fin d → ℕ}
    (hupper : ∀ k, 2 ^ K k ≤ 2 * grid.shape k) :
    ZMod.piVarRadix2Size K ≤ 2 ^ d * grid.cellCount := by
  rw [ZMod.piVarRadix2Size_apply, grid.cellCount_def,
    show (2 ^ d : ℕ) = ∏ _k : Fin d, 2 by simp, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun k _ ↦ hupper k

/-- Direct operation-count bound when `ZMod.piVarRadix2Size K ≤ grid.cellCount` and `3 ≤ ∑ k, K k`:
`ZMod.piVarRadix2OpCount K < grid.cellCount ^ 2`. -/
theorem dyadicOpCount_lt_cellCount_sq_of_size_le {d : ℕ} (grid : TensorGrid d) {K : Fin d → ℕ}
    (hK : 3 ≤ ∑ k : Fin d, K k) (hsize : ZMod.piVarRadix2Size K ≤ grid.cellCount) :
    ZMod.piVarRadix2OpCount K < grid.cellCount ^ 2 :=
  (ZMod.piVarRadix2OpCount_lt_sq hK).trans_le
    (Nat.pow_le_pow_left (hsize : ZMod.piVarRadix2Size K ≤ grid.cellCount) 2)

/-- **General asymptotic dyadic BTTB speedup** (`lines 236--243`, Table 2): on any
power-of-two `d`-dimensional grid `grid.shape k = 2 ^ m k` padded to `K k = m k + 1` (`M = 2^d N`),
the total arithmetic work of a BTTB matrix--vector product (`2` radix-2 transforms of size `M` plus
`M` pointwise multiplications) is strictly less than the dense `N ^ 2` work whenever
`(3 * (∑ k, (m k + 1)) + 1) * 2 ^ d < 2 ^ ∑ k, m k`. -/
theorem dyadicBttbTotalWork_lt_dense_sq {d : ℕ} (grid : TensorGrid d) (m : Fin d → ℕ)
    (hshape : ∀ k, grid.shape k = 2 ^ m k)
    (hN : (3 * (∑ k : Fin d, (m k + 1)) + 1) * 2 ^ d < 2 ^ ∑ k : Fin d, m k) :
    let K : Fin d → ℕ := fun k ↦ m k + 1
    (∀ k, 2 * grid.shape k - 1 ≤ 2 ^ K k) ∧
      ZMod.piVarRadix2Size K = 2 ^ d * grid.cellCount ∧
      2 * ZMod.piVarRadix2OpCount K + ZMod.piVarRadix2Size K < grid.cellCount ^ 2 := by
  intro K
  have hpad : ∀ k, 2 * grid.shape k - 1 ≤ 2 ^ K k := fun k ↦ by
    rw [hshape k, show K k = m k + 1 from rfl, pow_succ']; omega
  have hcell : grid.cellCount = 2 ^ ∑ k : Fin d, m k := by
    rw [cellCount_def, Finset.prod_congr rfl fun k _ ↦ hshape k, Finset.prod_pow_eq_pow_sum]
  have hsize : ZMod.piVarRadix2Size K = 2 ^ d * grid.cellCount := by
    rw [ZMod.piVarRadix2Size_eq_two_pow, hcell, ← pow_add]
    congr 1; simp [K, Finset.sum_add_distrib, add_comm]
  refine ⟨hpad, hsize, ?_⟩
  rw [ZMod.two_mul_piVarRadix2OpCount, hsize, hcell, sq]
  set S := ∑ k : Fin d, (m k + 1); set P := 2 ^ ∑ k : Fin d, m k
  calc 3 * S * (2 ^ d * P) + 2 ^ d * P = ((3 * S + 1) * 2 ^ d) * P := by ring
    _ < P * P := Nat.mul_lt_mul_of_pos_right hN (pow_pos (by decide) _)

/-- **Fixed per-axis resolution scaling** (`lines 365--368`, Figure 1(c)):
on a `d`-dimensional grid with `grid.shape k = n` along every axis, dense covariance storage is
`N ^ 2 = n ^ (2 * d)`, whereas BTTB generator storage is `(2 * n - 1) ^ d ≤ 2 ^ d * n ^ d`,
with `n ^ d` storage-gap amplification across dimensions (`2 ≤ n`, `1 ≤ d`). -/
theorem isotropicGrid_storage_scaling {d n : ℕ} (grid : TensorGrid d)
    (hshape : ∀ k, grid.shape k = n) (hn : 2 ≤ n) (hd : 1 ≤ d) :
    grid.cellCount = n ^ d ∧
      grid.cellCount ^ 2 = n ^ (2 * d) ∧
      grid.minPaddedCount = (2 * n - 1) ^ d ∧
      grid.minPaddedCount ≤ 2 ^ d * n ^ d ∧
      grid.minPaddedCount < n ^ (2 * d) ∧
      (grid.cellCount ^ 2 : ℝ) / (grid.cellCount : ℝ) = (n : ℝ) ^ d := by
  have hcell : grid.cellCount = n ^ d := by
    rw [cellCount_def, Finset.prod_congr rfl fun k _ ↦ hshape k]; simp
  have hsq : grid.cellCount ^ 2 = n ^ (2 * d) := by
    rw [hcell, ← pow_mul, mul_comm d 2]
  have hmin : grid.minPaddedCount = (2 * n - 1) ^ d := by
    rw [minPaddedCount_def, Finset.prod_congr rfl fun k _ ↦ by rw [minPaddedShape_apply, hshape k]]
    simp
  have hle_two : grid.minPaddedCount ≤ 2 ^ d * n ^ d := by
    rw [← hcell]; exact grid.prod_two_mul_sub_one_le_two_pow_mul_cellCount
  have hlt_sq : grid.minPaddedCount < n ^ (2 * d) := by
    rw [← hsq]
    refine grid.prod_minPadded_lt_sq ?_
    rw [hcell]; exact le_trans hn (Nat.le_self_pow (by omega) n)
  have hcell_pos : (0 : ℝ) < (grid.cellCount : ℝ) := Nat.cast_pos.mpr grid.cellCount_pos
  refine ⟨hcell, hsq, hmin, hle_two, hlt_sq, ?_⟩
  rw [sq, mul_div_cancel_right₀ _ hcell_pos.ne', hcell, Nat.cast_pow]

/-- **Multi-product Krylov solve operator work and `k`-independent speedup**
(Table 2, `lines 398--413`): over `k_iter ≥ 1` matvecs, BTTB total operator work
remains strictly below dense `k_iter * N ^ 2`, while the work ratio `(k_iter * N ^ 2) /
(k_iter * bttbWork)` is independent of `k_iter`. -/
theorem krylov_solve_operator_work_lt_dense {d : ℕ} (grid : TensorGrid d) (m : Fin d → ℕ)
    (hshape : ∀ k, grid.shape k = 2 ^ m k)
    (hN : (3 * (∑ k : Fin d, (m k + 1)) + 1) * 2 ^ d < 2 ^ ∑ k : Fin d, m k)
    {k_iter : ℕ} (hk : 0 < k_iter) :
    let K : Fin d → ℕ := fun k ↦ m k + 1
    let bttbWork : ℕ := 2 * ZMod.piVarRadix2OpCount K + ZMod.piVarRadix2Size K
    k_iter * bttbWork < k_iter * grid.cellCount ^ 2 ∧
      ((k_iter : ℝ) * (grid.cellCount ^ 2 : ℝ)) / ((k_iter : ℝ) * (bttbWork : ℝ)) =
        (grid.cellCount ^ 2 : ℝ) / (bttbWork : ℝ) := by
  intro K bttbWork
  have h1 := (dyadicBttbTotalWork_lt_dense_sq grid m hshape hN).2.2
  have hk_ne : (k_iter : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  refine ⟨Nat.mul_lt_mul_of_pos_left h1 hk, ?_⟩
  rw [mul_div_mul_left _ _ hk_ne]

/-- Concrete validation-table storage and cost comparison on `grid8x8x8` (`d = 3`, `N = 512`,
Table 1 & Table 2):
- distinct Toeplitz entries `minPaddedCount = 3375 ≤ 2 ^ 3 * 512 = 4096 < 512 ^ 2 = 262144`;
- dyadic FFT padding `K = ![4, 4, 4]` (`M = 16 × 16 × 16 = 4096 ≥ 15 ^ 3`) satisfies
  `2 * ZMod.piVarRadix2OpCount ![4, 4, 4] + 4096 = 151552 < 262144 = 512 ^ 2`. -/
theorem grid8x8x8_storage_and_dyadic_cost :
    grid8x8x8.minPaddedCount = 3375 ∧
      grid8x8x8.minPaddedCount ≤ 2 ^ 3 * grid8x8x8.cellCount ∧
      grid8x8x8.minPaddedCount < grid8x8x8.cellCount ^ 2 ∧
      (∀ k : Fin 3, 2 * grid8x8x8.shape k - 1 ≤ 2 ^ (![4, 4, 4] k)) ∧
      ZMod.piVarRadix2Size ![4, 4, 4] = 2 ^ 3 * grid8x8x8.cellCount ∧
      2 * ZMod.piVarRadix2OpCount ![4, 4, 4] + ZMod.piVarRadix2Size ![4, 4, 4] <
        grid8x8x8.cellCount ^ 2 := by
  have hshape : ∀ k : Fin 3, grid8x8x8.shape k = 8 := fun k ↦ by fin_cases k <;> rfl
  have hmin : grid8x8x8.minPaddedCount = 3375 := by
    rw [minPaddedCount_def, Fin.prod_univ_three]; simp only [minPaddedShape_apply, hshape]; norm_num
  have hdyad := dyadicBttbTotalWork_lt_dense_sq grid8x8x8 ![3, 3, 3]
    (fun k ↦ by rw [hshape k]; fin_cases k <;> rfl) (by simp [Fin.sum_univ_three])
  have hKeq : (fun k : Fin 3 ↦ (![3, 3, 3] k) + 1) = ![4, 4, 4] := by ext k; fin_cases k <;> rfl
  rw [hKeq] at hdyad
  exact ⟨hmin, prod_two_mul_sub_one_le_two_pow_mul_cellCount grid8x8x8,
    prod_minPadded_lt_sq grid8x8x8 (by rw [grid8x8x8_cellCount]; norm_num),
    hdyad.1, hdyad.2.1, hdyad.2.2⟩

/-- Concrete validation-table storage and cost comparison on `grid48x48` (`d = 2`, `N = 2304`,
Table 1 & Table 2):
- distinct Toeplitz entries `minPaddedCount = 95 ^ 2 = 9025 ≤ 2 ^ 2 * 2304 = 9216 < 2304 ^ 2`;
- dyadic FFT padding `K = ![7, 7]` (`M = 128 × 128 = 16384`, `128 ≥ 95`) executes two 2D FFTs plus
  `16384` pointwise products in `704512 < 5308416 = 2304 ^ 2` operations. -/
theorem grid48x48_storage_and_dyadic_cost :
    grid48x48.minPaddedCount = 9025 ∧
      grid48x48.minPaddedCount ≤ 2 ^ 2 * grid48x48.cellCount ∧
      grid48x48.minPaddedCount < grid48x48.cellCount ^ 2 ∧
      (∀ k : Fin 2, 2 * grid48x48.shape k - 1 ≤ 2 ^ (![7, 7] k)) ∧
      2 * ZMod.piVarRadix2OpCount ![7, 7] + ZMod.piVarRadix2Size ![7, 7] <
        grid48x48.cellCount ^ 2 := by
  have hshape : ∀ k : Fin 2, grid48x48.shape k = 48 := fun k ↦ by fin_cases k <;> rfl
  have hmin : grid48x48.minPaddedCount = 9025 := by
    rw [minPaddedCount_def, Fin.prod_univ_two]; simp only [minPaddedShape_apply, hshape]; norm_num
  have hpad : ∀ k : Fin 2, 2 * grid48x48.shape k - 1 ≤ 2 ^ (![7, 7] k) := fun k ↦ by
    rw [hshape k]; fin_cases k <;> norm_num
  have hsumK : ∑ i : Fin 2, (![7, 7] i) = 14 := by simp
  have hsize : ZMod.piVarRadix2Size ![7, 7] = 16384 := by
    rw [ZMod.piVarRadix2Size_eq_two_pow, hsumK]; norm_num
  have h2op : 2 * ZMod.piVarRadix2OpCount ![7, 7] = 688128 := by
    rw [ZMod.two_mul_piVarRadix2OpCount, hsumK, hsize]
  refine ⟨hmin, prod_two_mul_sub_one_le_two_pow_mul_cellCount grid48x48,
    prod_minPadded_lt_sq grid48x48 (by rw [grid48x48_cellCount]; norm_num), hpad, ?_⟩
  rw [h2op, hsize, grid48x48_cellCount]; norm_num

end FlatteningAndComplexity

/-! ### 5. General-Grid Dyadic Bounds and 2-3-5-Smooth Mixed-Radix BTTB Evaluation -/

section Smooth235AndGeneralBounds

/-- Exact logarithmic scaling law on `ℝ` for arbitrary grids and dyadic padding `K : Fin d → ℕ`:
`2 * piVarRadix2OpCount K + piVarRadix2Size K = (3 * Real.logb 2 M + 1) * M`. -/
theorem dyadicBttbTotalWork_eq_real_logb {d : ℕ} (K : Fin d → ℕ) :
    2 * (ZMod.piVarRadix2OpCount K : ℝ) + (ZMod.piVarRadix2Size K : ℝ) =
      (3 * Real.logb 2 (ZMod.piVarRadix2Size K : ℝ) + 1) * (ZMod.piVarRadix2Size K : ℝ) := by
  rw [ZMod.two_mul_piVarRadix2OpCount_eq_real_logb K]; ring

/-- **General-grid dyadic BTTB work bound** (no power-of-two grid-shape hypothesis): for any
`grid : TensorGrid d` and any dyadic padding `K : Fin d → ℕ` with `2 * grid.shape k - 1 ≤ 2 ^ K k`,
whenever `(3 * ∑ k, K k + 1) * ZMod.piVarRadix2Size K < grid.cellCount ^ 2`, total BTTB work is
strictly below dense `N ^ 2`. -/
theorem dyadicBttbTotalWork_lt_dense_sq_of_general_grid {d : ℕ} (grid : TensorGrid d)
    (K : Fin d → ℕ) (hpad : ∀ k, 2 * grid.shape k - 1 ≤ 2 ^ K k)
    (hwork : (3 * (∑ k : Fin d, K k) + 1) * ZMod.piVarRadix2Size K < grid.cellCount ^ 2) :
    (∀ k, 2 * grid.shape k - 1 ≤ 2 ^ K k) ∧
      2 * ZMod.piVarRadix2OpCount K + ZMod.piVarRadix2Size K < grid.cellCount ^ 2 := by
  refine ⟨hpad, ?_⟩
  rw [ZMod.two_mul_piVarRadix2OpCount]
  calc 3 * (∑ k : Fin d, K k) * ZMod.piVarRadix2Size K + ZMod.piVarRadix2Size K
      = (3 * (∑ k : Fin d, K k) + 1) * ZMod.piVarRadix2Size K := by ring
    _ < grid.cellCount ^ 2 := hwork

/-- **Automatic `Nat.clog 2` dyadic padding bound for arbitrary grids**: for any
`grid : TensorGrid d`, `K k := Nat.clog 2 (2 * grid.shape k - 1)` satisfies
`2 * grid.shape k - 1 ≤ 2 ^ K k`, `ZMod.piVarRadix2Size K ≤ 4 ^ d * grid.cellCount`, and total
work `< grid.cellCount ^ 2` whenever `(3 * ∑ k, K k + 1) * 4 ^ d < grid.cellCount`. -/
theorem clog_dyadicBttbTotalWork_lt_dense_sq {d : ℕ} (grid : TensorGrid d)
    (hN : (3 * (∑ k : Fin d, Nat.clog 2 (2 * grid.shape k - 1)) + 1) * 4 ^ d <
      grid.cellCount) :
    let K : Fin d → ℕ := fun k ↦ Nat.clog 2 (2 * grid.shape k - 1)
    (∀ k, 2 * grid.shape k - 1 ≤ 2 ^ K k) ∧
      ZMod.piVarRadix2Size K ≤ 4 ^ d * grid.cellCount ∧
      2 * ZMod.piVarRadix2OpCount K + ZMod.piVarRadix2Size K < grid.cellCount ^ 2 := by
  intro K
  have hpad : ∀ k, 2 * grid.shape k - 1 ≤ 2 ^ K k := fun k ↦
    Nat.le_pow_clog (by decide) (2 * grid.shape k - 1)
  have hupper : ∀ k, 2 ^ K k ≤ 4 * grid.shape k := fun k ↦ by
    have hk := grid.shape_pos k
    by_cases h1 : 2 * grid.shape k - 1 ≤ 1
    · have hsh : grid.shape k = 1 := by omega
      have hK0 : K k = 0 := by simp [K, hsh]
      rw [hK0, pow_zero, hsh]; norm_num
    · have hK_pos : 0 < K k := Nat.clog_pos (by decide) (by omega)
      have hlt_pred : 2 ^ (K k - 1) < 2 * grid.shape k - 1 := by
        by_contra hle; push Not at hle
        have hle_clog : K k ≤ K k - 1 := Nat.clog_le_of_le_pow hle
        omega
      have hpow : 2 ^ K k = 2 * 2 ^ (K k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hK_pos]
      have h1 : 2 ^ K k ≤ 2 * (2 * grid.shape k - 2) := by
        rw [hpow]; omega
      omega
  have hsize : ZMod.piVarRadix2Size K ≤ 4 ^ d * grid.cellCount := by
    rw [ZMod.piVarRadix2Size_apply, cellCount_def,
      show (4 ^ d : ℕ) = ∏ _k : Fin d, 4 by simp, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ Nat.zero_le _) fun k _ ↦ hupper k
  refine ⟨hpad, hsize, (dyadicBttbTotalWork_lt_dense_sq_of_general_grid grid K hpad ?_).2⟩
  calc (3 * (∑ k : Fin d, K k) + 1) * ZMod.piVarRadix2Size K
      ≤ (3 * (∑ k : Fin d, K k) + 1) * (4 ^ d * grid.cellCount) :=
        Nat.mul_le_mul_left _ hsize
    _ = ((3 * (∑ k : Fin d, K k) + 1) * 4 ^ d) * grid.cellCount := by ring
    _ < grid.cellCount * grid.cellCount :=
        Nat.mul_lt_mul_of_pos_right hN grid.cellCount_pos
    _ = grid.cellCount ^ 2 := (sq _).symm

/-- Mixed-radix 2-3-5-smooth BTTB matrix--vector product on `(k : Fin d) → ZMod (rs k).prod`. -/
@[expose] noncomputable def bttbMixedRadixMatvec {d : ℕ} (grid : TensorGrid d) (rs : Fin d → List ℕ)
    (hrs : ∀ k r, r ∈ rs k → 0 < r) (c : (Fin d → ℝ) → ℝ) (v : GridIdx grid → ℝ) :
    GridIdx grid → ℝ :=
  let M : Fin d → ℕ := fun k ↦ (rs k).prod
  fun i ↦ (piVarMixedRadixIFFT rs hrs
    (fun m ↦ piVarMixedRadixFFT rs hrs (fun s ↦ (grid.paddedKernel M c s : ℂ)) m *
      piVarMixedRadixFFT rs hrs (fun s ↦ (ZMod.zeroPad (R := ℝ) grid.shape M v s : ℂ)) m)
    (fun k ↦ ((i k).val : ZMod (rs k).prod))).re

/-- **Exact mixed-radix 2-3-5-smooth BTTB evaluation**: whenever `∀ k r, r ∈ rs k → 0 < r` and
`2 * grid.shape k - 1 ≤ (rs k).prod`, `grid.stationaryCovMatrix c *ᵥ v` agrees identically with
`grid.bttbMixedRadixMatvec rs hrs c v`. -/
theorem stationaryCovMatrix_mulVec_eq_mixedRadixFFT {d : ℕ} (grid : TensorGrid d)
    {rs : Fin d → List ℕ} (hrs : ∀ k r, r ∈ rs k → 0 < r)
    (hpad : ∀ k, 2 * grid.shape k - 1 ≤ (rs k).prod) (c : (Fin d → ℝ) → ℝ)
    (v : GridIdx grid → ℝ) :
    grid.stationaryCovMatrix c *ᵥ v = grid.bttbMixedRadixMatvec rs hrs c v := by
  have : ∀ k, NeZero (rs k).prod := fun k ↦ ⟨(List.prod_pos (hrs k)).ne'⟩
  rw [stationaryCovMatrix_mulVec_eq_bttbMatvec grid hpad c v]
  ext i
  simp only [bttbMixedRadixMatvec, bttbMatvec_apply, piVarMixedRadixFFT_eq_piVarDFT rs hrs,
    piVarMixedRadixIFFT_eq_piVarIDFT rs hrs]
  rfl

/-- **General 2-3-5-smooth BTTB speedup and `k`-independent Krylov solve cost** (Section 2,
`line 199` & Table 2): for ANY `grid : TensorGrid d` and ANY 2-3-5-smooth padding
`rs : Fin d → List ℕ` with `2 * grid.shape k - 1 ≤ (rs k).prod`, total BTTB work satisfies the
`O(M log M)` bound `2 * piVarMixedRadixOpCount rs + M ≤ (20 * log_2 M + 1) * M` and beats dense
`N ^ 2` (and `k_iter * N ^ 2` with `k_iter`-independent speedup ratio) whenever
`2 * piVarMixedRadixOpCount rs + M < grid.cellCount ^ 2`. -/
theorem smooth235BttbTotalWork_lt_dense_sq {d : ℕ} (grid : TensorGrid d) (rs : Fin d → List ℕ)
    (hrs : ∀ k, IsSmooth235Factors (rs k))
    (hpad : ∀ k, 2 * grid.shape k - 1 ≤ (rs k).prod)
    (hwork : 2 * piVarMixedRadixOpCount rs + piVarMixedRadixSize rs < grid.cellCount ^ 2)
    {k_iter : ℕ} (hk : 0 < k_iter) :
    let bttbWork := 2 * piVarMixedRadixOpCount rs + piVarMixedRadixSize rs
    (∀ k, 2 * grid.shape k - 1 ≤ (rs k).prod) ∧
      (bttbWork : ℝ) ≤
        (20 * Real.logb 2 (piVarMixedRadixSize rs : ℝ) + 1) * (piVarMixedRadixSize rs : ℝ) ∧
      bttbWork < grid.cellCount ^ 2 ∧
      k_iter * bttbWork < k_iter * grid.cellCount ^ 2 ∧
      ((k_iter : ℝ) * (grid.cellCount ^ 2 : ℝ)) / ((k_iter : ℝ) * (bttbWork : ℝ)) =
        (grid.cellCount ^ 2 : ℝ) / (bttbWork : ℝ) := by
  intro bttbWork
  have hlog := (piVarMixedRadixOpCount_le_real_logb rs hrs).2
  have hk_ne : (k_iter : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  refine ⟨hpad, ?_, hwork, Nat.mul_lt_mul_of_pos_left hwork hk, ?_⟩
  · push_cast [bttbWork]; linarith
  · rw [mul_div_mul_left _ _ hk_ne]

/-- **Concrete 2-3-5-smooth non-power-of-two `2^d N` witnesses** (`grid48x48` and `grid20x20`,
Table 1 & Table 2):
- on `grid48x48` (`N = 2304`), `rs₄₈ = fun _ ↦ [2, 2, 2, 2, 2, 3]` gives exact axis doubling
  `M_k = 96 = 2 * 48`, `M = 9216 = 2^2 * N`, exact `bttbMixedRadixMatvec` agreement, and
  `2 * opCount + M = 863232 < 5308416 = 2304 ^ 2`;
- on `grid20x20` (`N = 400`), `rs₂₀ = fun _ ↦ [2, 2, 2, 5]` gives exact axis doubling
  `M_k = 40 = 2 * 20`, `M = 1600 = 2^2 * N`, exact `bttbMixedRadixMatvec` agreement, and
  `2 * opCount + M = 131520 < 160000 = 400 ^ 2`. -/
theorem grid48x48_and_grid20x20_smooth235_witness :
    let rs48 : Fin 2 → List ℕ := fun _ ↦ [2, 2, 2, 2, 2, 3]
    let rs20 : Fin 2 → List ℕ := fun _ ↦ [2, 2, 2, 5]
    let hrs48 : ∀ k r, r ∈ rs48 k → 0 < r := fun _ r hr ↦ by
      simp only [rs48, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    let hrs20 : ∀ k r, r ∈ rs20 k → 0 < r := fun _ r hr ↦ by
      simp only [rs20, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> decide
    (∀ k, IsSmooth235Factors (rs48 k)) ∧
      (∀ k, (rs48 k).prod = 96) ∧
      piVarMixedRadixSize rs48 = 2 ^ 2 * grid48x48.cellCount ∧
      2 * piVarMixedRadixOpCount rs48 + piVarMixedRadixSize rs48 < grid48x48.cellCount ^ 2 ∧
      (∀ (c : (Fin 2 → ℝ) → ℝ) (v : GridIdx grid48x48 → ℝ),
        grid48x48.stationaryCovMatrix c *ᵥ v =
          grid48x48.bttbMixedRadixMatvec rs48 hrs48 c v) ∧
    (∀ k, IsSmooth235Factors (rs20 k)) ∧
      (∀ k, (rs20 k).prod = 40) ∧
      piVarMixedRadixSize rs20 = 2 ^ 2 * 400 ∧
      2 * piVarMixedRadixOpCount rs20 + piVarMixedRadixSize rs20 < 400 ^ 2 ∧
      (∀ (grid20 : TensorGrid 2), (∀ k, grid20.shape k = 20) →
        ∀ (c : (Fin 2 → ℝ) → ℝ) (v : GridIdx grid20 → ℝ),
          grid20.stationaryCovMatrix c *ᵥ v = grid20.bttbMixedRadixMatvec rs20 hrs20 c v) := by
  intro rs48 rs20 hrs48 hrs20
  have h48_sm : ∀ k, IsSmooth235Factors (rs48 k) := fun _ r hr ↦ by
    simp only [rs48, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have h20_sm : ∀ k, IsSmooth235Factors (rs20 k) := fun _ r hr ↦ by
    simp only [rs20, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl <;> simp
  have h48_prod : ∀ k, (rs48 k).prod = 96 := fun _ ↦ by norm_num [rs48]
  have h20_prod : ∀ k, (rs20 k).prod = 40 := fun _ ↦ by norm_num [rs20]
  have h48_size : piVarMixedRadixSize rs48 = 2 ^ 2 * grid48x48.cellCount := by
    rw [piVarMixedRadixSize_def, Fin.prod_univ_two, h48_prod 0, grid48x48_cellCount]; norm_num
  have h20_size : piVarMixedRadixSize rs20 = 2 ^ 2 * 400 := by
    rw [piVarMixedRadixSize_def, Fin.prod_univ_two, h20_prod 0]; norm_num
  have h48_op : 2 * piVarMixedRadixOpCount rs48 + piVarMixedRadixSize rs48 <
      grid48x48.cellCount ^ 2 := by
    rw [grid48x48_cellCount]; decide
  have h20_op : 2 * piVarMixedRadixOpCount rs20 + piVarMixedRadixSize rs20 < 400 ^ 2 := by
    decide
  have h48_mv : ∀ (c : (Fin 2 → ℝ) → ℝ) (v : GridIdx grid48x48 → ℝ),
      grid48x48.stationaryCovMatrix c *ᵥ v = grid48x48.bttbMixedRadixMatvec rs48 hrs48 c v :=
    fun c v ↦ grid48x48.stationaryCovMatrix_mulVec_eq_mixedRadixFFT hrs48
      (fun k ↦ by rw [h48_prod k, grid48x48_shape k]; norm_num) c v
  have h20_mv : ∀ (grid20 : TensorGrid 2), (∀ k, grid20.shape k = 20) →
      ∀ (c : (Fin 2 → ℝ) → ℝ) (v : GridIdx grid20 → ℝ),
        grid20.stationaryCovMatrix c *ᵥ v = grid20.bttbMixedRadixMatvec rs20 hrs20 c v :=
    fun grid20 hsh c v ↦ grid20.stationaryCovMatrix_mulVec_eq_mixedRadixFFT hrs20
      (fun k ↦ by rw [h20_prod k, hsh k]; norm_num) c v
  exact ⟨h48_sm, h48_prod, h48_size, h48_op, h48_mv, h20_sm, h20_prod, h20_size, h20_op, h20_mv⟩

end Smooth235AndGeneralBounds

end TensorGrid

end Papers.arxiv_2609_26459

