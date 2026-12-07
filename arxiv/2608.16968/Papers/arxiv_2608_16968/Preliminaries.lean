module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maksim V. Kukushkin, Mikhail S. Arbatskiy,
   Dmitriy E. Balandin, Alexey V. Churov, "Diagonal Multi-omics Integration of Heterogeneous
   Datasets", arXiv:2608.16968 (v2), https://arxiv.org/abs/2608.16968. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.KNumericalRange.BergerConvexity

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Coupled Graph Laplacians, Connection Manifolds, and Sectorial Preliminaries

Formalization of the operator-theoretic and geometric preliminaries for coupled graph Laplacians
of heterogeneous datasets under standard Lean axioms.

## Main declarations

- `IsCoupledWeight`, `degreeDiag`, `coupledLaplacian`, `connectionMatrix`: complex symmetric
  coupling weight matrices with positive real and imaginary parts, their complex degree matrix,
  coupled graph Laplacian `L = D - W`, and Hermitian connection matrix `T_ζ`.
- `coupledTrace`, `eulerHermitian`, `sectorialHermitian`, `ambientStiefelSet`,
  `coupledStiefelSet`, `coupledNumericalRange`: quadratic trace functional, Euler–Lagrange
  Hermitian operator, rotated sectorial Hermitian pencil `Ψ(θ)`, connection Stiefel manifolds,
  and subspace-restricted coupled `m`-numerical range.
- `trace_coupledLaplacian_eq_half_sum_sq`, `inner_coupledLaplacian_self_eq_half_sum_sq`:
  discrete Dirichlet energy representation of `tr(Xᴴ L X)` and `⟪x, L x⟫`.
- `ker_coupledLaplacian_eq_span_ones`, `ker_coupledLaplacian_conjTranspose_eq_ker`,
  `range_coupledLaplacian_eq_ker_orthogonal`, `isCompl_ker_range_coupledLaplacian`,
  `finrank_ker_coupledLaplacian`, `finrank_range_coupledLaplacian`,
  `coupledLaplacian_mapsTo_range`: kernel, orthogonal complement decomposition `ℂⁿ = N(L) ⊕ R(L)`,
  dimensions, and `L`-invariance of `R(L)`.
- `isClosed_coupledStiefelSet`, `isCompact_coupledStiefelSet`, `nonempty_coupledStiefelSet_iff`,
  `isPathConnected_coupledStiefelSet`, `isCompact_coupledNumericalRange`,
  `convex_coupledNumericalRange`, `nonempty_coupledNumericalRange_iff`: manifold topology and
  convexity of the coupled Stiefel manifold and numerical range.
- `posSemidef_sectorialHermitian`, `inner_sectorialHermitian_pos_of_notMem_ker`,
  `ker_sectorialHermitian_eq_ker_coupledLaplacian`,
  `ker_sectorialHermitian_eq_ker_coupledLaplacian_Ioo`: positivity and kernel preservation of the
  sectorial Hermitian pencil `Ψ(θ)` on `[0, π / 2]` and `(0, π / 2)`.
- `coupledTrace_pos_re_im_of_mem`, `coupledNumericalRange_subset_openFirstQuadrant`,
  `exists_arg_image_coupledNumericalRange_eq_Icc`: open-first-quadrant sectoriality and compact
  argument interval `𝕁 ⊂ (0, π / 2)`.

## Source correspondence

`Kukushkin.tex` (`arXiv:2608.16968v2`), Section 2 (`Preliminaries`):
- Coupled weight matrix `W`, degree matrix `D`, coupled Laplacian `L = D - W`, symmetry
  `L* = \bar{L}`, kernel `N(L) = span{1}`, orthogonal decomposition `ℂⁿ = N(L) ⊕ R(L)`, and
  invariance of `R(L)`: `IsCoupledWeight`, `degreeDiag`, `coupledLaplacian`,
  `ker_coupledLaplacian_eq_span_ones`, `range_coupledLaplacian_eq_ker_orthogonal`,
  `isCompl_ker_range_coupledLaplacian`, `finrank_range_coupledLaplacian`,
  `coupledLaplacian_mapsTo_range`.
- Eq. (1) (`Kukushkin.tex:256–258`): `trace_coupledLaplacian_eq_half_sum_sq`,
  `inner_coupledLaplacian_self_eq_half_sum_sq`.
- Eq. (2) (`Kukushkin.tex:260–267`) and sets `\mathfrak{M}_m^n`, `\psi`, `H`, `\Psi(\theta)`:
  `connectionMatrix`, `ambientStiefelSet`, `coupledStiefelSet`, `coupledTrace`,
  `eulerHermitian`, `sectorialHermitian`, `coupledNumericalRange`, and the manifold theorems.
- Lemma 1 (`Kukushkin.tex:277–281`): `ker_sectorialHermitian_eq_ker_coupledLaplacian_Ioo`
  (proved as a corollary of `ker_sectorialHermitian_eq_ker_coupledLaplacian` on `[0, π / 2]`).
- Argument interval `\mathbb{J} ⊂ (0, π / 2)`:
  `coupledNumericalRange_subset_openFirstQuadrant`, `exists_arg_image_coupledNumericalRange_eq_Icc`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Matrix Set
open scoped BigOperators ComplexOrder InnerProductSpace MatrixOrder Real

namespace Papers.arxiv_2608_16968

/-! ### 1. Coupled Weight Matrices, Degree Diagonal, and Coupled Graph Laplacian -/

section CoreDefs

/-- A complex `n × n` matrix `W` is a coupled weight matrix if it is symmetric (`Wᵀ = W`) and
every entry has strictly positive real and imaginary parts. -/
def IsCoupledWeight {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  W.IsSymm ∧ ∀ s j : Fin n, 0 < (W s j).re ∧ 0 < (W s j).im

/-- Definitional expansion of `IsCoupledWeight`. -/
theorem isCoupledWeight_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) :
    IsCoupledWeight W = (W.IsSymm ∧ ∀ s j : Fin n, 0 < (W s j).re ∧ 0 < (W s j).im) := by rfl

/-- Characterization of `IsCoupledWeight`. -/
@[simp, grind =]
theorem isCoupledWeight_iff {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ} :
    IsCoupledWeight W ↔ W.IsSymm ∧ ∀ s j : Fin n, 0 < (W s j).re ∧ 0 < (W s j).im := Iff.rfl

/-- Symmetry (`Wᵀ = W`) of a coupled weight matrix. -/
theorem IsCoupledWeight.isSymm {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) : W.IsSymm := hW.1

/-- Strict positivity of the real part of every entry of a coupled weight matrix. -/
theorem IsCoupledWeight.re_pos {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) (s j : Fin n) : 0 < (W s j).re := (hW.2 s j).1

/-- Strict positivity of the imaginary part of every entry of a coupled weight matrix. -/
theorem IsCoupledWeight.im_pos {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) (s j : Fin n) : 0 < (W s j).im := (hW.2 s j).2

/-- Every entry of a coupled weight matrix is nonzero. -/
theorem IsCoupledWeight.ne_zero {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) (s j : Fin n) : W s j ≠ 0 := fun h0 ↦ by
  have hre := hW.re_pos s j
  rw [h0, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

private lemma arg_mem_Ioo_of_pos_re_im {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) :
    Complex.arg z ∈ Ioo 0 (Real.pi / 2) := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr him.le) fun h0 ↦ ?_,
    lt_of_le_of_ne (Complex.arg_le_pi_div_two_iff.mpr (Or.inl hre.le)) fun hpi2 ↦ ?_⟩
  · linarith [(Complex.arg_eq_zero_iff.mp h0.symm).2]
  · linarith [(Complex.arg_eq_pi_div_two_iff.mp hpi2).1]

/-- The argument of every entry of a coupled weight matrix lies in `(0, π / 2)`. -/
theorem IsCoupledWeight.arg_mem_Ioo {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) (s j : Fin n) :
    Complex.arg (W s j) ∈ Ioo 0 (Real.pi / 2) :=
  arg_mem_Ioo_of_pos_re_im (hW.re_pos s j) (hW.im_pos s j)

/-- The complex diagonal degree matrix `D` with diagonal entries `D_{jj} = ∑ k, W_{kj}`. -/
def degreeDiag {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun j ↦ ∑ k : Fin n, W k j

/-- Definitional expansion of `degreeDiag`. -/
theorem degreeDiag_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) :
    degreeDiag W = Matrix.diagonal fun j ↦ ∑ k : Fin n, W k j := by rfl

/-- Entrywise expansion of `degreeDiag`. -/
@[simp, grind =]
theorem degreeDiag_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (s j : Fin n) :
    degreeDiag W s j = if s = j then ∑ k : Fin n, W k j else 0 := by
  rw [degreeDiag, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- Symmetry of the diagonal degree matrix `degreeDiag W`. -/
theorem degreeDiag_isSymm {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) : (degreeDiag W).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Strict positivity of `(degreeDiag W j j).re` for a coupled weight matrix. -/
theorem degreeDiag_re_pos {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) (j : Fin n) : 0 < (degreeDiag W j j).re := by
  simp only [degreeDiag_apply, ↓reduceIte, Complex.re_sum]
  exact Finset.sum_pos (fun k _ ↦ hW.re_pos k j) ⟨j, Finset.mem_univ j⟩

/-- Strict positivity of `(degreeDiag W j j).im` for a coupled weight matrix. -/
theorem degreeDiag_im_pos {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) (j : Fin n) : 0 < (degreeDiag W j j).im := by
  simp only [degreeDiag_apply, ↓reduceIte, Complex.im_sum]
  exact Finset.sum_pos (fun k _ ↦ hW.im_pos k j) ⟨j, Finset.mem_univ j⟩

/-- Nonvanishing of every diagonal entry `degreeDiag W j j` for a coupled weight matrix. -/
theorem degreeDiag_ne_zero {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) (j : Fin n) : degreeDiag W j j ≠ 0 := fun h0 ↦ by
  have hre := degreeDiag_re_pos hW j
  rw [h0, Complex.zero_re] at hre
  exact lt_irrefl 0 hre

/-- The coupled graph Laplacian `L = degreeDiag W - W`. -/
def coupledLaplacian {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  degreeDiag W - W

/-- Definitional expansion of `coupledLaplacian`. -/
theorem coupledLaplacian_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) :
    coupledLaplacian W = degreeDiag W - W := by rfl

/-- Entrywise expansion of `coupledLaplacian`. -/
@[simp, grind =]
theorem coupledLaplacian_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (s j : Fin n) :
    coupledLaplacian W s j = (if s = j then ∑ k : Fin n, W k j else 0) - W s j := by
  simp [coupledLaplacian]

/-- Symmetry (`Lᵀ = L`) of the coupled graph Laplacian when `W.IsSymm`. -/
theorem coupledLaplacian_isSymm {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsSymm) :
    (coupledLaplacian W).IsSymm :=
  (degreeDiag_isSymm W).sub hW

/-- For symmetric `W`, the conjugate transpose of `coupledLaplacian W` equals its entrywise
complex conjugate `(coupledLaplacian W).map star`. -/
theorem coupledLaplacian_conjTranspose_eq {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W.IsSymm) :
    (coupledLaplacian W)ᴴ = (coupledLaplacian W).map star := by
  ext s j
  rw [Matrix.conjTranspose_apply, Matrix.map_apply]
  exact congrArg star ((coupledLaplacian_isSymm hW).apply s j)

/-- The all-ones vector lies in the kernel of `coupledLaplacian W` when `W.IsSymm`. -/
theorem coupledLaplacian_mulVec_const_ones {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W.IsSymm) :
    coupledLaplacian W *ᵥ (fun _ : Fin n ↦ (1 : ℂ)) = 0 := by
  ext s
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply, coupledLaplacian_apply,
    Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, sub_eq_zero]
  exact Finset.sum_congr rfl fun k _ ↦ hW.apply s k

/-- The all-ones vector lies in the kernel of `(coupledLaplacian W)ᴴ`. -/
theorem coupledLaplacian_conjTranspose_mulVec_const_ones {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℂ) :
    (coupledLaplacian W)ᴴ *ᵥ (fun _ : Fin n ↦ (1 : ℂ)) = 0 := by
  ext s
  simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, coupledLaplacian_apply,
    Finset.sum_sub_distrib, ← map_sum]

end CoreDefs

/-! ### 2. Connection Matrix, Stiefel Sets, and Sectorial Hermitian Pencils -/

section StiefelAndPencils

/-- The Hermitian connection matrix
`T_ζ = \mathrm{diag}(Re(D_{jj} e^{i ζ_j}))`. -/
def connectionMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal fun j ↦
    (((degreeDiag W j j * Complex.exp ((ζ j : ℂ) * Complex.I)).re : ℝ) : ℂ)

/-- Definitional expansion of `connectionMatrix`. -/
theorem connectionMatrix_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ) :
    connectionMatrix W ζ =
      Matrix.diagonal fun j ↦
        (((degreeDiag W j j * Complex.exp ((ζ j : ℂ) * Complex.I)).re : ℝ) : ℂ) := by rfl

/-- Entrywise expansion of `connectionMatrix`. -/
@[simp, grind =]
theorem connectionMatrix_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ)
    (s j : Fin n) :
    connectionMatrix W ζ s j =
      if s = j then
        (((degreeDiag W j j * Complex.exp ((ζ j : ℂ) * Complex.I)).re : ℝ) : ℂ)
      else 0 := by
  rw [connectionMatrix, Matrix.diagonal_apply]
  split_ifs with h
  · subst h; rfl
  · rfl

/-- Exact match between `connectionMatrix W ζ` and the Hermitian part
`((D * \mathrm{diag}(e^{i ζ})) + (D * \mathrm{diag}(e^{i ζ}))ᴴ) / 2`. -/
theorem connectionMatrix_eq_hermitianPart {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ)
    (ζ : Fin n → ℝ) :
    connectionMatrix W ζ =
      (1 / 2 : ℂ) •
        (degreeDiag W * Matrix.diagonal (fun j ↦ Complex.exp ((ζ j : ℂ) * Complex.I)) +
          (degreeDiag W * Matrix.diagonal (fun j ↦ Complex.exp ((ζ j : ℂ) * Complex.I)))ᴴ) := by
  ext s j
  by_cases hsj : s = j
  · subst hsj
    simp only [connectionMatrix_apply, ↓reduceIte, Matrix.smul_apply, Matrix.add_apply,
      Matrix.conjTranspose_apply, degreeDiag, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_eq, smul_eq_mul, RCLike.star_def]
    rw [Complex.add_conj]
    push_cast
    ring
  · simp only [connectionMatrix_apply, hsj, ↓reduceIte, Matrix.smul_apply, Matrix.add_apply,
      Matrix.conjTranspose_apply, degreeDiag, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_apply_ne _ hsj, Matrix.diagonal_apply_ne _ (Ne.symm hsj)]
    simp

/-- `connectionMatrix W ζ` is always Hermitian. -/
theorem isHermitian_connectionMatrix {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ) :
    (connectionMatrix W ζ).IsHermitian :=
  Matrix.isHermitian_diagonal_of_self_adjoint _ (funext fun _ ↦ Complex.conj_ofReal _)

/-- Positive-definiteness criterion for `connectionMatrix W ζ`: it is positive definite if and
only if `(degreeDiag W j j).re * cos(ζ j) - (degreeDiag W j j).im * sin(ζ j) > 0` for all `j`. -/
theorem posDef_connectionMatrix_iff {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ) :
    (connectionMatrix W ζ).PosDef ↔
      ∀ j : Fin n,
        0 < (degreeDiag W j j).re * Real.cos (ζ j) - (degreeDiag W j j).im * Real.sin (ζ j) := by
  have hre : ∀ j : Fin n,
      (degreeDiag W j j * Complex.exp ((ζ j : ℂ) * Complex.I)).re =
        (degreeDiag W j j).re * Real.cos (ζ j) - (degreeDiag W j j).im * Real.sin (ζ j) := by
    intro j
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.add_re, Complex.mul_im, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [connectionMatrix_def, Matrix.posDef_diagonal_iff]
  refine forall_congr' fun j ↦ ?_
  simp only [Complex.pos_iff, Complex.ofReal_re, Complex.ofReal_im, and_true, hre j]

/-- Sufficient angle condition for `(connectionMatrix W ζ).PosDef`: if `W` is a coupled weight
matrix, `0 ≤ ζ j`, and `ζ j + Complex.arg (degreeDiag W j j) < π / 2` for every `j`, then
`connectionMatrix W ζ` is positive definite. -/
theorem posDef_connectionMatrix_of_arg_add_lt {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) {ζ : Fin n → ℝ} (hζ0 : ∀ j : Fin n, 0 ≤ ζ j)
    (hζ : ∀ j : Fin n, ζ j + Complex.arg (degreeDiag W j j) < Real.pi / 2) :
    (connectionMatrix W ζ).PosDef := by
  rw [posDef_connectionMatrix_iff]
  intro j
  have harg : Complex.arg (degreeDiag W j j) ∈ Ioo 0 (Real.pi / 2) :=
    arg_mem_Ioo_of_pos_re_im (degreeDiag_re_pos hW j) (degreeDiag_im_pos hW j)
  have hcos : 0 < Real.cos (ζ j + Complex.arg (degreeDiag W j j)) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, hζ j⟩
    linarith [Real.pi_pos, hζ0 j, harg.1]
  have hnorm : 0 < ‖degreeDiag W j j‖ := norm_pos_iff.mpr (degreeDiag_ne_zero hW j)
  have hid :
      (degreeDiag W j j).re * Real.cos (ζ j) - (degreeDiag W j j).im * Real.sin (ζ j) =
        ‖degreeDiag W j j‖ * Real.cos (ζ j + Complex.arg (degreeDiag W j j)) := by
    calc
      (degreeDiag W j j).re * Real.cos (ζ j) - (degreeDiag W j j).im * Real.sin (ζ j)
          = (‖degreeDiag W j j‖ * Real.cos (Complex.arg (degreeDiag W j j))) * Real.cos (ζ j) -
              (‖degreeDiag W j j‖ *
                Real.sin (Complex.arg (degreeDiag W j j))) * Real.sin (ζ j) := by
            rw [Complex.norm_mul_cos_arg, Complex.norm_mul_sin_arg]
      _ = ‖degreeDiag W j j‖ * Real.cos (ζ j + Complex.arg (degreeDiag W j j)) := by
            rw [Real.cos_add]; ring
  rw [hid]
  exact mul_pos hnorm hcos

/-- The coupled trace functional `ψ(X) = tr(Xᴴ L X)`. -/
def coupledTrace {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) (Fin m) ℂ) : ℂ :=
  (Xᴴ * coupledLaplacian W * X).trace

/-- Definitional expansion of `coupledTrace`. -/
theorem coupledTrace_def {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin m) ℂ) :
    coupledTrace W X = (Xᴴ * coupledLaplacian W * X).trace := by rfl

/-- The Euler–Lagrange Hermitian matrix
`H(X) = \overline{ψ(X)} L + ψ(X) Lᴴ`. -/
def eulerHermitian {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) (Fin m) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  star (coupledTrace W X) • coupledLaplacian W + coupledTrace W X • (coupledLaplacian W)ᴴ

/-- Definitional expansion of `eulerHermitian`. -/
theorem eulerHermitian_def {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin m) ℂ) :
    eulerHermitian W X =
      star (coupledTrace W X) • coupledLaplacian W +
        coupledTrace W X • (coupledLaplacian W)ᴴ := by rfl

/-- Entrywise expansion of `eulerHermitian`. -/
@[simp, grind =]
theorem eulerHermitian_apply {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin m) ℂ) (s j : Fin n) :
    eulerHermitian W X s j =
      star (coupledTrace W X) * coupledLaplacian W s j +
        coupledTrace W X * star (coupledLaplacian W j s) := by
  simp [eulerHermitian]

/-- `eulerHermitian W X` is Hermitian. -/
theorem isHermitian_eulerHermitian {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℂ)
    (X : Matrix (Fin n) (Fin m) ℂ) : (eulerHermitian W X).IsHermitian := by
  rw [Matrix.IsHermitian, eulerHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, star_star, Matrix.conjTranspose_conjTranspose, add_comm]

/-- The rotated sectorial Hermitian pencil
`Ψ(θ) = e^{-iθ} L + e^{iθ} Lᴴ`. -/
def sectorialHermitian {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (θ : ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (coupledLaplacian W).sectorialPencilHerm θ

/-- Definitional expansion of `sectorialHermitian`. -/
theorem sectorialHermitian_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (θ : ℝ) :
    sectorialHermitian W θ = (coupledLaplacian W).sectorialPencilHerm θ := by rfl

/-- Entrywise expansion of `sectorialHermitian`. -/
@[simp, grind =]
theorem sectorialHermitian_apply {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (θ : ℝ) (s j : Fin n) :
    sectorialHermitian W θ s j =
      Complex.exp (-(θ : ℂ) * Complex.I) * coupledLaplacian W s j +
        Complex.exp ((θ : ℂ) * Complex.I) * star (coupledLaplacian W j s) := by
  simp [sectorialHermitian]

/-- `sectorialHermitian W θ` is Hermitian for every angle `θ : ℝ`. -/
theorem isHermitian_sectorialHermitian {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (θ : ℝ) :
    (sectorialHermitian W θ).IsHermitian :=
  Matrix.isHermitian_sectorialPencilHerm (coupledLaplacian W) θ

/-- The ambient `T_ζ`-weighted complex Stiefel set
`{X : Matrix (Fin n) (Fin m) ℂ | Xᴴ * T_ζ * X = I_m}`. -/
def ambientStiefelSet {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ) (m : ℕ) :
    Set (Matrix (Fin n) (Fin m) ℂ) :=
  Matrix.weightedComplexStiefelSet (connectionMatrix W ζ) (Fin m)

/-- Definitional expansion of `ambientStiefelSet`. -/
theorem ambientStiefelSet_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ) (m : ℕ) :
    ambientStiefelSet W ζ m =
      Matrix.weightedComplexStiefelSet (connectionMatrix W ζ) (Fin m) := by rfl

/-- Membership criterion for `ambientStiefelSet`. -/
@[simp, grind =]
theorem mem_ambientStiefelSet_iff {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin m) ℂ} :
    X ∈ ambientStiefelSet W ζ m ↔ Xᴴ * connectionMatrix W ζ * X = 1 :=
  Iff.rfl

/-- The coupled Stiefel manifold `𝔐_m^n`: matrices `X : Matrix (Fin n) (Fin m) ℂ` whose
columns lie in `R(L)` and satisfy `Xᴴ * T_ζ * X = I_m`. -/
def coupledStiefelSet {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ) (m : ℕ) :
    Set (Matrix (Fin n) (Fin m) ℂ) :=
  Matrix.subspaceWeightedStiefelSet (LinearMap.range (coupledLaplacian W).toEuclideanLin)
    (connectionMatrix W ζ) (Fin m)

/-- Definitional expansion of `coupledStiefelSet`. -/
theorem coupledStiefelSet_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ) (m : ℕ) :
    coupledStiefelSet W ζ m =
      Matrix.subspaceWeightedStiefelSet (LinearMap.range (coupledLaplacian W).toEuclideanLin)
        (connectionMatrix W ζ) (Fin m) := by rfl

/-- Membership criterion for `coupledStiefelSet`. -/
@[simp, grind =]
theorem mem_coupledStiefelSet_iff {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ}
    {X : Matrix (Fin n) (Fin m) ℂ} :
    X ∈ coupledStiefelSet W ζ m ↔
      (∀ j : Fin m, WithLp.toLp 2 (X.col j) ∈ LinearMap.range (coupledLaplacian W).toEuclideanLin)
        ∧ Xᴴ * connectionMatrix W ζ * X = 1 :=
  Iff.rfl

/-- The coupled `m`-numerical range `{tr(Xᴴ L X) | X ∈ coupledStiefelSet W ζ m}`. -/
def coupledNumericalRange {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ) (m : ℕ) :
    Set ℂ :=
  Matrix.subspaceWeightedKNumericalRange (LinearMap.range (coupledLaplacian W).toEuclideanLin)
    (coupledLaplacian W) (connectionMatrix W ζ) m

/-- Definitional expansion of `coupledNumericalRange`. -/
theorem coupledNumericalRange_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ)
    (m : ℕ) :
    coupledNumericalRange W ζ m =
      Matrix.subspaceWeightedKNumericalRange (LinearMap.range (coupledLaplacian W).toEuclideanLin)
        (coupledLaplacian W) (connectionMatrix W ζ) m := by rfl

/-- Membership criterion for `coupledNumericalRange`. -/
@[simp, grind =]
theorem mem_coupledNumericalRange_iff {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ}
    {z : ℂ} :
    z ∈ coupledNumericalRange W ζ m ↔
      ∃ X ∈ coupledStiefelSet W ζ m, coupledTrace W X = z :=
  Iff.rfl

end StiefelAndPencils

/-! ### 3. Quadratic-Form Trace Identity and Subspace Structure -/

section QuadraticAndSubspace

private lemma norm_sq_sub_coe (a b : ℂ) :
    ((‖a - b‖ ^ 2 : ℝ) : ℂ) = a * star a + b * star b - a * star b - b * star a := by
  have h : ((‖a - b‖ ^ 2 : ℝ) : ℂ) = (a - b) * star (a - b) := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, RCLike.star_def]
  rw [h, star_sub]
  ring

/-- Quadratic-form identity for a single vector under `coupledLaplacian W` when `W.IsSymm`:
`⟪x, L x⟫ = (1 / 2) * ∑ s, ∑ j, ‖x_s - x_j‖^2 * W_{sj}`. -/
theorem inner_coupledLaplacian_self_eq_half_sum_sq {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W.IsSymm) (x : EuclideanSpace ℂ (Fin n)) :
    ⟪x, (coupledLaplacian W).toEuclideanLin x⟫_ℂ =
      (1 / 2 : ℂ) * ∑ s : Fin n, ∑ j : Fin n, (((‖x s - x j‖ ^ 2 : ℝ) : ℂ) * W s j) := by
  have hW_symm : ∀ s j : Fin n, W s j = W j s := fun s j ↦ (hW.apply s j).symm
  have hlhs : ⟪x, (coupledLaplacian W).toEuclideanLin x⟫_ℂ =
      (∑ s : Fin n, (∑ k : Fin n, W k s) * (x s * star (x s))) -
        ∑ s : Fin n, ∑ j : Fin n, (star (x s) * x j) * W s j := by
    rw [PiLp.inner_apply]
    simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, coupledLaplacian_apply,
      RCLike.inner_apply, ← RCLike.star_def, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    · refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
  have hrhs : ∑ s : Fin n, ∑ j : Fin n, (((‖x s - x j‖ ^ 2 : ℝ) : ℂ) * W s j) =
      2 * (∑ s : Fin n, (∑ k : Fin n, W k s) * (x s * star (x s))) -
        2 * (∑ s : Fin n, ∑ j : Fin n, (star (x s) * x j) * W s j) := by
    simp_rw [norm_sq_sub_coe, sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ s : Fin n, ∑ j : Fin n, x s * star (x s) * W s j =
        ∑ s : Fin n, (∑ k : Fin n, W k s) * (x s * star (x s)) := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.mul_sum, mul_comm]
      congr 1
      exact Finset.sum_congr rfl fun k _ ↦ hW_symm s k
    have h2 : ∑ s : Fin n, ∑ j : Fin n, x j * star (x j) * W s j =
        ∑ s : Fin n, (∑ k : Fin n, W k s) * (x s * star (x s)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, mul_comm]
    have h3 : ∑ s : Fin n, ∑ j : Fin n, x s * star (x j) * W s j =
        ∑ s : Fin n, ∑ j : Fin n, (star (x s) * x j) * W s j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hW_symm s j]
      ring
    have h4 : ∑ s : Fin n, ∑ j : Fin n, x j * star (x s) * W s j =
        ∑ s : Fin n, ∑ j : Fin n, (star (x s) * x j) * W s j := by
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [h1, h2, h3, h4]
    ring
  rw [hlhs, hrhs]
  ring

private lemma trace_conjTranspose_mul_mul_eq_sum_col_inner {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℂ) (X : Matrix (Fin n) (Fin m) ℂ) :
    (Xᴴ * A * X).trace =
      ∑ r : Fin m, ⟪WithLp.toLp 2 (X.col r), A.toEuclideanLin (WithLp.toLp 2 (X.col r))⟫_ℂ := by
  simp only [PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def,
    Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, Matrix.col_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm.trans
    (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)

/-- Matrix trace energy identity: for symmetric `W`,
`tr(Xᴴ L X) = (1 / 2) * ∑ s, ∑ j, (∑ r, ‖X_{sr} - X_{jr}‖^2) * W_{sj}`. -/
theorem trace_coupledLaplacian_eq_half_sum_sq {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W.IsSymm) (X : Matrix (Fin n) (Fin m) ℂ) :
    (Xᴴ * coupledLaplacian W * X).trace =
      (1 / 2 : ℂ) * ∑ s : Fin n, ∑ j : Fin n,
        (((∑ r : Fin m, ‖X s r - X j r‖ ^ 2 : ℝ) : ℂ) * W s j) := by
  rw [trace_conjTranspose_mul_mul_eq_sum_col_inner]
  simp_rw [inner_coupledLaplacian_self_eq_half_sum_sq hW]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Complex.ofReal_sum, Finset.sum_mul]
  rfl

/-- Reformulation of the trace energy identity in terms of `coupledTrace W X`. -/
theorem coupledTrace_eq_half_sum_sq {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : W.IsSymm) (X : Matrix (Fin n) (Fin m) ℂ) :
    coupledTrace W X =
      (1 / 2 : ℂ) * ∑ s : Fin n, ∑ j : Fin n,
        (((∑ r : Fin m, ‖X s r - X j r‖ ^ 2 : ℝ) : ℂ) * W s j) :=
  trace_coupledLaplacian_eq_half_sum_sq hW X

private lemma const_of_re_inner_coupledLaplacian_eq_zero {n : ℕ}
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : IsCoupledWeight W) {x : EuclideanSpace ℂ (Fin n)}
    (hx : (⟪x, (coupledLaplacian W).toEuclideanLin x⟫_ℂ).re ≤ 0) :
    ∀ s j : Fin n, x s = x j := by
  rw [inner_coupledLaplacian_self_eq_half_sum_sq hW.isSymm] at hx
  have hre : ((1 / 2 : ℂ) * ∑ s : Fin n, ∑ j : Fin n,
      (((‖x s - x j‖ ^ 2 : ℝ) : ℂ) * W s j)).re =
      (1 / 2 : ℝ) * ∑ s : Fin n, ∑ j : Fin n, ‖x s - x j‖ ^ 2 * (W s j).re := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
    simp only [Complex.re_sum, Complex.re_ofReal_mul]
  rw [hre] at hx
  have hnn : ∀ s : Fin n, ∑ j : Fin n, ‖x s - x j‖ ^ 2 * (W s j).re ≥ 0 := fun s ↦
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (hW.re_pos s j).le
  have hsum0 : ∑ s : Fin n, ∑ j : Fin n, ‖x s - x j‖ ^ 2 * (W s j).re = 0 :=
    le_antisymm (by linarith) (Finset.sum_nonneg fun s _ ↦ hnn s)
  intro s j
  have hs := (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ hnn a).mp hsum0 s (Finset.mem_univ s)
  have hsj := (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦
    mul_nonneg (sq_nonneg _) (hW.re_pos s b).le).mp hs j (Finset.mem_univ j)
  rcases mul_eq_zero.mp hsj with hnorm | hWre
  · exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))
  · exact absurd hWre (hW.re_pos s j).ne'

private lemma mem_span_ones_iff_forall_eq {n : ℕ} (x : EuclideanSpace ℂ (Fin n)) :
    x ∈ Submodule.span ℂ {WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℂ))} ↔
      ∀ s j : Fin n, x s = x j := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩ s j
    simp
  · intro h
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, PiLp.ext fun i ↦ Fin.elim0 i⟩
    · refine ⟨x ⟨0, hn⟩, PiLp.ext fun s ↦ ?_⟩
      simpa using (h ⟨0, hn⟩ s)

/-- For a coupled weight matrix `W`, the kernel of `coupledLaplacian W` equals the span of the
all-ones vector `1`. -/
theorem ker_coupledLaplacian_eq_span_ones {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) :
    LinearMap.ker (coupledLaplacian W).toEuclideanLin =
      Submodule.span ℂ {WithLp.toLp 2 (fun _ : Fin n ↦ (1 : ℂ))} := by
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    have h0 : (⟪x, (coupledLaplacian W).toEuclideanLin x⟫_ℂ).re ≤ 0 := by
      rw [hx, inner_zero_right, Complex.zero_re]
    exact (mem_span_ones_iff_forall_eq x).mpr (const_of_re_inner_coupledLaplacian_eq_zero hW h0)
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact WithLp.ofLp_injective 2 (coupledLaplacian_mulVec_const_ones hW.isSymm)

/-- For a coupled weight matrix `W`, the kernel of `(coupledLaplacian W)ᴴ` coincides with the
kernel of `coupledLaplacian W`. -/
theorem ker_coupledLaplacian_conjTranspose_eq_ker {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) :
    LinearMap.ker (coupledLaplacian W)ᴴ.toEuclideanLin =
      LinearMap.ker (coupledLaplacian W).toEuclideanLin := by
  rw [ker_coupledLaplacian_eq_span_ones hW]
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    have hinner0 : ⟪x, (coupledLaplacian W)ᴴ.toEuclideanLin x⟫_ℂ = 0 := by
      rw [hx, inner_zero_right]
    have hconj : ⟪x, (coupledLaplacian W).toEuclideanLin x⟫_ℂ = 0 := by
      have hadj : ⟪x, (coupledLaplacian W)ᴴ.toEuclideanLin x⟫_ℂ =
          star ⟪x, (coupledLaplacian W).toEuclideanLin x⟫_ℂ := by
        rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
          RCLike.star_def, inner_conj_symm]
      rw [hadj] at hinner0
      exact star_eq_zero.mp hinner0
    have h0 : (⟪x, (coupledLaplacian W).toEuclideanLin x⟫_ℂ).re ≤ 0 := by
      rw [hconj, Complex.zero_re]
    exact (mem_span_ones_iff_forall_eq x).mpr (const_of_re_inner_coupledLaplacian_eq_zero hW h0)
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    exact WithLp.ofLp_injective 2 (coupledLaplacian_conjTranspose_mulVec_const_ones W)

/-- For a coupled weight matrix `W`, the range of `coupledLaplacian W` is the orthogonal
complement of its kernel. -/
theorem range_coupledLaplacian_eq_ker_orthogonal {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) :
    LinearMap.range (coupledLaplacian W).toEuclideanLin =
      (LinearMap.ker (coupledLaplacian W).toEuclideanLin)ᗮ := by
  let T := Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (coupledLaplacian W)
  have hrange : LinearMap.range (coupledLaplacian W).toEuclideanLin =
      LinearMap.range (T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) := by
    rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  have hker_adj : LinearMap.ker (T.adjoint : EuclideanSpace ℂ (Fin n) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin n)) = LinearMap.ker (coupledLaplacian W).toEuclideanLin := by
    simp only [T, Matrix.adjoint_toEuclideanCLM, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      ker_coupledLaplacian_conjTranspose_eq_ker hW]
  have horth : (LinearMap.range (T : EuclideanSpace ℂ (Fin n) →ₗ[ℂ]
      EuclideanSpace ℂ (Fin n)))ᗮ =
      LinearMap.ker (T.adjoint : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) :=
    T.orthogonal_range
  rw [hrange, ← Submodule.orthogonal_orthogonal (LinearMap.range _), horth, hker_adj]

/-- Orthogonal direct-sum decomposition `ℂⁿ = N(L) ⊕ R(L)` for a coupled weight matrix `W`. -/
theorem isCompl_ker_range_coupledLaplacian {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) :
    IsCompl (LinearMap.ker (coupledLaplacian W).toEuclideanLin)
      (LinearMap.range (coupledLaplacian W).toEuclideanLin) := by
  rw [range_coupledLaplacian_eq_ker_orthogonal hW]
  exact Submodule.isCompl_orthogonal _

/-- When `0 < n` and `W` is a coupled weight matrix, `N(L)` is one-dimensional. -/
theorem finrank_ker_coupledLaplacian {n : ℕ} (hn : 0 < n) {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) :
    Module.finrank ℂ (LinearMap.ker (coupledLaplacian W).toEuclideanLin) = 1 := by
  rw [ker_coupledLaplacian_eq_span_ones hW]
  refine finrank_span_singleton fun h0 ↦ ?_
  have hval := congr_fun (congr_arg WithLp.ofLp h0) ⟨0, hn⟩
  simp at hval

/-- For a coupled weight matrix `W`, `R(L)` has dimension `n - 1`. -/
theorem finrank_range_coupledLaplacian {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) :
    Module.finrank ℂ (LinearMap.range (coupledLaplacian W).toEuclideanLin) = n - 1 := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (coupledLaplacian W).toEuclideanLin
  rw [finrank_euclideanSpace_fin] at hrk
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · omega
  · rw [finrank_ker_coupledLaplacian hn hW] at hrk
    omega

/-- The range `R(L)` is an invariant subspace of `L`. -/
theorem coupledLaplacian_mapsTo_range {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ)
    {x : EuclideanSpace ℂ (Fin n)}
    (hx : x ∈ LinearMap.range (coupledLaplacian W).toEuclideanLin) :
    (coupledLaplacian W).toEuclideanLin x ∈
      LinearMap.range (coupledLaplacian W).toEuclideanLin := by
  obtain ⟨y, rfl⟩ := hx
  exact ⟨(coupledLaplacian W).toEuclideanLin y, rfl⟩

end QuadraticAndSubspace

/-! ### 4. Manifold Properties of `coupledStiefelSet` and `coupledNumericalRange` -/

section ManifoldProperties

/-- `coupledStiefelSet W ζ m` is closed in `Matrix (Fin n) (Fin m) ℂ`. -/
theorem isClosed_coupledStiefelSet {n m : ℕ} (W : Matrix (Fin n) (Fin n) ℂ) (ζ : Fin n → ℝ) :
    IsClosed (coupledStiefelSet W ζ m) :=
  Matrix.isClosed_subspaceWeightedStiefelSet _ _

/-- When `connectionMatrix W ζ` is positive definite, `coupledStiefelSet W ζ m` is compact. -/
theorem isCompact_coupledStiefelSet {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ}
    (hT : (connectionMatrix W ζ).PosDef) :
    IsCompact (coupledStiefelSet W ζ m) :=
  Matrix.isCompact_subspaceWeightedStiefelSet _ hT

/-- Nonemptiness criterion for `coupledStiefelSet W ζ m`: under `IsCoupledWeight W` and
`(connectionMatrix W ζ).PosDef`, `coupledStiefelSet W ζ m` is nonempty iff `m ≤ n - 1`. -/
theorem nonempty_coupledStiefelSet_iff {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) {ζ : Fin n → ℝ} (hT : (connectionMatrix W ζ).PosDef) :
    (coupledStiefelSet W ζ m).Nonempty ↔ m ≤ n - 1 := by
  rw [coupledStiefelSet_def, Matrix.nonempty_subspaceWeightedStiefelSet_iff _ hT, Fintype.card_fin,
    finrank_range_coupledLaplacian hW]

/-- Under `IsCoupledWeight W`, `(connectionMatrix W ζ).PosDef`, and `m ≤ n - 1`,
`coupledStiefelSet W ζ m` is path connected. -/
theorem isPathConnected_coupledStiefelSet {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) {ζ : Fin n → ℝ} (hT : (connectionMatrix W ζ).PosDef)
    (hm : m ≤ n - 1) :
    IsPathConnected (coupledStiefelSet W ζ m) := by
  rw [coupledStiefelSet_def]
  refine Matrix.isPathConnected_subspaceWeightedStiefelSet _ hT ?_
  rwa [Fintype.card_fin, finrank_range_coupledLaplacian hW]

/-- Under `1 ≤ n`, `m < n`, `IsCoupledWeight W`, and `(connectionMatrix W ζ).PosDef`,
`coupledStiefelSet W ζ m` is nonempty. -/
theorem nonempty_coupledStiefelSet_of_lt {n m : ℕ} (hn : 1 ≤ n) (hm : m < n)
    {W : Matrix (Fin n) (Fin n) ℂ} (hW : IsCoupledWeight W) {ζ : Fin n → ℝ}
    (hT : (connectionMatrix W ζ).PosDef) :
    (coupledStiefelSet W ζ m).Nonempty :=
  (nonempty_coupledStiefelSet_iff hW hT).mpr
    ((Nat.le_sub_one_iff_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)).mpr hm)

/-- When `connectionMatrix W ζ` is positive definite, `coupledNumericalRange W ζ m` is
compact. -/
theorem isCompact_coupledNumericalRange {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ}
    (hT : (connectionMatrix W ζ).PosDef) :
    IsCompact (coupledNumericalRange W ζ m) :=
  Matrix.isCompact_subspaceWeightedKNumericalRange _ _ hT m

/-- When `connectionMatrix W ζ` is positive definite, `coupledNumericalRange W ζ m` is convex
over `ℝ`. -/
theorem convex_coupledNumericalRange {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℂ} {ζ : Fin n → ℝ}
    (hT : (connectionMatrix W ζ).PosDef) :
    Convex ℝ (coupledNumericalRange W ζ m) :=
  Matrix.convex_subspaceWeightedKNumericalRange _ hT _ m

/-- Nonemptiness criterion for `coupledNumericalRange W ζ m`: under `IsCoupledWeight W` and
`(connectionMatrix W ζ).PosDef`, `coupledNumericalRange W ζ m` is nonempty iff `m ≤ n - 1`. -/
theorem nonempty_coupledNumericalRange_iff {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) {ζ : Fin n → ℝ} (hT : (connectionMatrix W ζ).PosDef) :
    (coupledNumericalRange W ζ m).Nonempty ↔ m ≤ n - 1 := by
  rw [coupledNumericalRange_def, Matrix.subspaceWeightedKNumericalRange_nonempty_iff _ _ hT m,
    finrank_range_coupledLaplacian hW]

end ManifoldProperties

/-! ### 5. Sectorial Positivity, Kernel Equality, and Argument Interval -/

section SectorialAndFirstQuadrant

private lemma sectorialHermitian_toEuclideanLin {n : ℕ} (W : Matrix (Fin n) (Fin n) ℂ)
    (θ : ℝ) (x : EuclideanSpace ℂ (Fin n)) :
    (sectorialHermitian W θ).toEuclideanLin x =
      Complex.exp (-(θ : ℂ) * Complex.I) • (coupledLaplacian W).toEuclideanLin x +
        Complex.exp ((θ : ℂ) * Complex.I) • (coupledLaplacian W)ᴴ.toEuclideanLin x := by
  refine PiLp.ext fun s ↦ ?_
  rw [sectorialHermitian_def, Matrix.sectorialPencilHerm_def]
  simp [Matrix.toLpLin_apply]

private lemma inner_sectorialHermitian_eq_two_re_exp {n : ℕ}
    (W : Matrix (Fin n) (Fin n) ℂ) (θ : ℝ) (x : EuclideanSpace ℂ (Fin n)) :
    ⟪x, (sectorialHermitian W θ).toEuclideanLin x⟫_ℂ =
      ((2 * (Complex.exp (-(θ : ℂ) * Complex.I) *
        ⟪x, (coupledLaplacian W).toEuclideanLin x⟫_ℂ).re : ℝ) : ℂ) := by
  have hc : Complex.exp ((θ : ℂ) * Complex.I) = star (Complex.exp (-(θ : ℂ) * Complex.I)) := by
    rw [RCLike.star_def, ← Complex.exp_conj]
    simp [map_neg, map_mul]
  have hadj : ⟪x, (coupledLaplacian W)ᴴ.toEuclideanLin x⟫_ℂ =
      star ⟪x, (coupledLaplacian W).toEuclideanLin x⟫_ℂ := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_right,
      RCLike.star_def, inner_conj_symm]
  rw [sectorialHermitian_toEuclideanLin, inner_add_right, inner_smul_right, inner_smul_right,
    hc, hadj, ← star_mul, mul_comm ⟪x, (coupledLaplacian W).toEuclideanLin x⟫_ℂ,
    RCLike.star_def, Complex.add_conj, Complex.ofReal_mul]

private lemma pos_re_exp_neg_mul_I_of_pos_re_im {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 2))
    {z : ℂ} (hre : 0 < z.re) (him : 0 < z.im) :
    0 < (Complex.exp (-(θ : ℂ) * Complex.I) * z).re := by
  rw [Matrix.re_exp_neg_mul_I_mul]
  have hcos : 0 ≤ Real.cos θ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩
  have hsin : 0 ≤ Real.sin θ :=
    Real.sin_nonneg_of_mem_Icc ⟨hθ.1, by linarith [Real.pi_pos, hθ.2]⟩
  have hsq : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  rcases eq_or_lt_of_le hcos with hcos0 | hcos_pos
  · have hsin_pos : 0 < Real.sin θ := by
      nlinarith [hsq, hsin]
    have h2 : 0 < z.im * Real.sin θ := mul_pos him hsin_pos
    linarith [mul_nonneg hre.le hcos]
  · have h1 : 0 < z.re * Real.cos θ := mul_pos hre hcos_pos
    linarith [mul_nonneg him.le hsin]

/-- For a coupled weight matrix `W`, `θ ∈ [0, π / 2]`, and `x ∉ N(L)`, the quadratic form of
`sectorialHermitian W θ` at `x` has strictly positive real part. -/
theorem inner_sectorialHermitian_pos_of_notMem_ker {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 2))
    {x : EuclideanSpace ℂ (Fin n)}
    (hx : x ∉ LinearMap.ker (coupledLaplacian W).toEuclideanLin) :
    0 < (⟪x, (sectorialHermitian W θ).toEuclideanLin x⟫_ℂ).re := by
  rw [ker_coupledLaplacian_eq_span_ones hW, mem_span_ones_iff_forall_eq] at hx
  push Not at hx
  obtain ⟨s₀, j₀, hne⟩ := hx
  have hdiff_pos : 0 < ‖x s₀ - x j₀‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  have hinner := inner_coupledLaplacian_self_eq_half_sum_sq hW.isSymm x
  have hre : 0 < (⟪x, (coupledLaplacian W).toEuclideanLin x⟫_ℂ).re := by
    rw [hinner]
    have hrew : ((1 / 2 : ℂ) * ∑ s : Fin n, ∑ j : Fin n,
        (((‖x s - x j‖ ^ 2 : ℝ) : ℂ) * W s j)).re =
        (1 / 2 : ℝ) * ∑ s : Fin n, ∑ j : Fin n, ‖x s - x j‖ ^ 2 * (W s j).re := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      simp only [Complex.re_sum, Complex.re_ofReal_mul]
    rw [hrew]
    refine mul_pos (by norm_num) ?_
    refine Finset.sum_pos' (fun s _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (sq_nonneg _) (hW.re_pos s j).le) ?_
    refine ⟨s₀, Finset.mem_univ s₀, Finset.sum_pos' (fun j _ ↦
      mul_nonneg (sq_nonneg _) (hW.re_pos s₀ j).le) ?_⟩
    exact ⟨j₀, Finset.mem_univ j₀, mul_pos hdiff_pos (hW.re_pos s₀ j₀)⟩
  have him : 0 < (⟪x, (coupledLaplacian W).toEuclideanLin x⟫_ℂ).im := by
    rw [hinner]
    have hrew : ((1 / 2 : ℂ) * ∑ s : Fin n, ∑ j : Fin n,
        (((‖x s - x j‖ ^ 2 : ℝ) : ℂ) * W s j)).im =
        (1 / 2 : ℝ) * ∑ s : Fin n, ∑ j : Fin n, ‖x s - x j‖ ^ 2 * (W s j).im := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul]
      simp only [Complex.im_sum, Complex.im_ofReal_mul]
    rw [hrew]
    refine mul_pos (by norm_num) ?_
    refine Finset.sum_pos' (fun s _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (sq_nonneg _) (hW.im_pos s j).le) ?_
    refine ⟨s₀, Finset.mem_univ s₀, Finset.sum_pos' (fun j _ ↦
      mul_nonneg (sq_nonneg _) (hW.im_pos s₀ j).le) ?_⟩
    exact ⟨j₀, Finset.mem_univ j₀, mul_pos hdiff_pos (hW.im_pos s₀ j₀)⟩
  rw [inner_sectorialHermitian_eq_two_re_exp, Complex.ofReal_re]
  exact mul_pos two_pos (pos_re_exp_neg_mul_I_of_pos_re_im hθ hre him)

/-- For a coupled weight matrix `W` and `θ ∈ [0, π / 2]`, `sectorialHermitian W θ` is positive
semidefinite. -/
theorem posSemidef_sectorialHermitian {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    (sectorialHermitian W θ).PosSemidef := by
  have hH := isHermitian_sectorialHermitian W θ
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hH
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hH fun v ↦ ?_
  let x : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v
  have hdot : star v ⬝ᵥ (sectorialHermitian W θ *ᵥ v) =
      ⟪x, (sectorialHermitian W θ).toEuclideanLin x⟫_ℂ := by
    simp only [x, PiLp.inner_apply, Matrix.toLpLin_apply, RCLike.inner_apply, ← RCLike.star_def,
      dotProduct, Pi.star_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have him : (star v ⬝ᵥ (sectorialHermitian W θ *ᵥ v)).im = 0 := by
    rw [hdot]
    have hconj : star ⟪x, (sectorialHermitian W θ).toEuclideanLin x⟫_ℂ =
        ⟪x, (sectorialHermitian W θ).toEuclideanLin x⟫_ℂ := by
      rw [RCLike.star_def, inner_conj_symm, hsym x x]
    have him' := congr_arg Complex.im hconj
    simp only [RCLike.star_def, Complex.conj_im] at him'
    linarith
  have hre : 0 ≤ (star v ⬝ᵥ (sectorialHermitian W θ *ᵥ v)).re := by
    rw [hdot]
    by_cases hx : x ∈ LinearMap.ker (coupledLaplacian W).toEuclideanLin
    · have hxH : x ∈ LinearMap.ker (coupledLaplacian W)ᴴ.toEuclideanLin := by
        rwa [ker_coupledLaplacian_conjTranspose_eq_ker hW]
      rw [sectorialHermitian_toEuclideanLin, LinearMap.mem_ker.mp hx, LinearMap.mem_ker.mp hxH,
        smul_zero, smul_zero, add_zero, inner_zero_right, Complex.zero_re]
    · exact (inner_sectorialHermitian_pos_of_notMem_ker hW hθ hx).le
  exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩

/-- For a coupled weight matrix `W` and any `θ ∈ [0, π / 2]`, the kernel of
`sectorialHermitian W θ` equals `N(L)`. -/
theorem ker_sectorialHermitian_eq_ker_coupledLaplacian {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) {θ : ℝ} (hθ : θ ∈ Icc 0 (Real.pi / 2)) :
    LinearMap.ker (sectorialHermitian W θ).toEuclideanLin =
      LinearMap.ker (coupledLaplacian W).toEuclideanLin := by
  apply le_antisymm
  · intro x hx
    by_contra hnot
    have hpos := inner_sectorialHermitian_pos_of_notMem_ker hW hθ hnot
    rw [LinearMap.mem_ker.mp hx, inner_zero_right, Complex.zero_re] at hpos
    exact lt_irrefl 0 hpos
  · intro x hx
    have hxH : x ∈ LinearMap.ker (coupledLaplacian W)ᴴ.toEuclideanLin := by
      rwa [ker_coupledLaplacian_conjTranspose_eq_ker hW]
    rw [LinearMap.mem_ker, sectorialHermitian_toEuclideanLin, LinearMap.mem_ker.mp hx,
      LinearMap.mem_ker.mp hxH, smul_zero, smul_zero, add_zero]

/-- For a coupled weight matrix `W` and any `θ ∈ (0, π / 2)`, the kernel of
`sectorialHermitian W θ` equals `N(L)`. -/
theorem ker_sectorialHermitian_eq_ker_coupledLaplacian_Ioo {n : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) {θ : ℝ} (hθ : θ ∈ Ioo 0 (Real.pi / 2)) :
    LinearMap.ker (sectorialHermitian W θ).toEuclideanLin =
      LinearMap.ker (coupledLaplacian W).toEuclideanLin :=
  ker_sectorialHermitian_eq_ker_coupledLaplacian hW (Ioo_subset_Icc_self hθ)

/-- Every matrix `X` in the coupled Stiefel manifold `coupledStiefelSet W ζ m` with `0 < m` has
coupled trace `coupledTrace W X` in the open first quadrant (`0 < re` and `0 < im`). -/
theorem coupledTrace_pos_re_im_of_mem {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) {ζ : Fin n → ℝ}
    (hm : 0 < m) {X : Matrix (Fin n) (Fin m) ℂ} (hX : X ∈ coupledStiefelSet W ζ m) :
    0 < (coupledTrace W X).re ∧ 0 < (coupledTrace W X).im := by
  obtain ⟨hcols, hgram⟩ := mem_coupledStiefelSet_iff.mp hX
  let r₀ : Fin m := ⟨0, hm⟩
  let x₀ : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 (X.col r₀)
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have hdot : (Xᴴ * connectionMatrix W ζ * X) r₀ r₀ =
        star (X.col r₀) ⬝ᵥ (connectionMatrix W ζ *ᵥ X.col r₀) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
        Matrix.col_apply, Pi.star_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    have hx₀_col : X.col r₀ = 0 := congr_arg WithLp.ofLp h0
    have h1 := congr_fun (congr_fun hgram r₀) r₀
    rw [Matrix.one_apply_eq, hdot, hx₀_col, star_zero, zero_dotProduct] at h1
    exact zero_ne_one h1
  have hx₀_mem_range : x₀ ∈ LinearMap.range (coupledLaplacian W).toEuclideanLin := hcols r₀
  have hx₀_notMem_ker : x₀ ∉ LinearMap.ker (coupledLaplacian W).toEuclideanLin := by
    intro hker
    have hdisj : LinearMap.ker (coupledLaplacian W).toEuclideanLin ⊓
        LinearMap.range (coupledLaplacian W).toEuclideanLin = ⊥ :=
      (isCompl_ker_range_coupledLaplacian hW).inf_eq_bot
    have hmem : x₀ ∈ (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin n))) :=
      hdisj ▸ ⟨hker, hx₀_mem_range⟩
    exact hx₀_ne (by simpa using hmem)
  rw [ker_coupledLaplacian_eq_span_ones hW, mem_span_ones_iff_forall_eq] at hx₀_notMem_ker
  push Not at hx₀_notMem_ker
  obtain ⟨s₀, j₀, hsj⟩ := hx₀_notMem_ker
  have hcol_ne : X s₀ r₀ ≠ X j₀ r₀ := hsj
  have hterm_pos : 0 < ∑ r : Fin m, ‖X s₀ r - X j₀ r‖ ^ 2 :=
    Finset.sum_pos' (fun r _ ↦ sq_nonneg _)
      ⟨r₀, Finset.mem_univ r₀, sq_pos_of_pos (norm_sub_pos_iff.mpr hcol_ne)⟩
  have htr := coupledTrace_eq_half_sum_sq hW.isSymm X
  constructor
  · rw [htr]
    have hrew : ((1 / 2 : ℂ) * ∑ s : Fin n, ∑ j : Fin n,
        (((∑ r : Fin m, ‖X s r - X j r‖ ^ 2 : ℝ) : ℂ) * W s j)).re =
        (1 / 2 : ℝ) * ∑ s : Fin n, ∑ j : Fin n,
          (∑ r : Fin m, ‖X s r - X j r‖ ^ 2) * (W s j).re := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul]
      simp only [Complex.re_sum, Complex.re_ofReal_mul]
    rw [hrew]
    refine mul_pos (by norm_num) ?_
    refine Finset.sum_pos' (fun s _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hW.re_pos s j).le) ?_
    refine ⟨s₀, Finset.mem_univ s₀, Finset.sum_pos' (fun j _ ↦
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hW.re_pos s₀ j).le) ?_⟩
    exact ⟨j₀, Finset.mem_univ j₀, mul_pos hterm_pos (hW.re_pos s₀ j₀)⟩
  · rw [htr]
    have hrew : ((1 / 2 : ℂ) * ∑ s : Fin n, ∑ j : Fin n,
        (((∑ r : Fin m, ‖X s r - X j r‖ ^ 2 : ℝ) : ℂ) * W s j)).im =
        (1 / 2 : ℝ) * ∑ s : Fin n, ∑ j : Fin n,
          (∑ r : Fin m, ‖X s r - X j r‖ ^ 2) * (W s j).im := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.im_ofReal_mul]
      simp only [Complex.im_sum, Complex.im_ofReal_mul]
    rw [hrew]
    refine mul_pos (by norm_num) ?_
    refine Finset.sum_pos' (fun s _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hW.im_pos s j).le) ?_
    refine ⟨s₀, Finset.mem_univ s₀, Finset.sum_pos' (fun j _ ↦
      mul_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (hW.im_pos s₀ j).le) ?_⟩
    exact ⟨j₀, Finset.mem_univ j₀, mul_pos hterm_pos (hW.im_pos s₀ j₀)⟩

/-- When `W` is a coupled weight matrix and `0 < m`, the coupled `m`-numerical range lies in
the open first quadrant. -/
theorem coupledNumericalRange_subset_openFirstQuadrant {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) {ζ : Fin n → ℝ} (hm : 0 < m) :
    ∀ z ∈ coupledNumericalRange W ζ m, 0 < z.re ∧ 0 < z.im := by
  rintro z hz
  obtain ⟨X, hX, rfl⟩ := mem_coupledNumericalRange_iff.mp hz
  exact coupledTrace_pos_re_im_of_mem hW hm hX

/-- When `W` is a coupled weight matrix, `0 < m`, `m < n`, and `connectionMatrix W ζ` is
positive definite, the image of `coupledNumericalRange W ζ m` under `Complex.arg` is a nonempty
closed subinterval `Icc θ_min θ_max ⊂ (0, π / 2)`. -/
theorem exists_arg_image_coupledNumericalRange_eq_Icc {n m : ℕ} {W : Matrix (Fin n) (Fin n) ℂ}
    (hW : IsCoupledWeight W) {ζ : Fin n → ℝ} (hT : (connectionMatrix W ζ).PosDef)
    (hm : 0 < m) (hmn : m < n) :
    ∃ θ_min θ_max : ℝ,
      0 < θ_min ∧ θ_min ≤ θ_max ∧ θ_max < Real.pi / 2 ∧
        Complex.arg '' coupledNumericalRange W ζ m = Icc θ_min θ_max := by
  let K : Set ℂ := coupledNumericalRange W ζ m
  have hKc : IsCompact K := isCompact_coupledNumericalRange hT
  have hKne : K.Nonempty := (nonempty_coupledNumericalRange_iff hW hT).mpr (by omega)
  have hKconv : Convex ℝ K := convex_coupledNumericalRange hT
  have hKpos : ∀ z ∈ K, 0 < z.re ∧ 0 < z.im :=
    coupledNumericalRange_subset_openFirstQuadrant hW hm
  have hKslit : K ⊆ Complex.slitPlane := fun z hz ↦
    Complex.mem_slitPlane_iff.mpr (Or.inl (hKpos z hz).1)
  have hcont : ContinuousOn Complex.arg K := Complex.continuousOn_arg.mono hKslit
  let S : Set ℝ := Complex.arg '' K
  have hSc : IsCompact S := hKc.image_of_continuousOn hcont
  have hSne : S.Nonempty := hKne.image Complex.arg
  have hSconn : IsPreconnected S := IsPreconnected.image hKconv.isPreconnected Complex.arg hcont
  let θ_min : ℝ := sInf S
  let θ_max : ℝ := sSup S
  have hmin_mem : θ_min ∈ S := hSc.isClosed.csInf_mem hSne hSc.bddBelow
  have hmax_mem : θ_max ∈ S := hSc.isClosed.csSup_mem hSne hSc.bddAbove
  have hle : θ_min ≤ θ_max := le_csSup hSc.bddAbove hmin_mem
  have hS_eq : S = Icc θ_min θ_max := by
    refine Subset.antisymm (fun θ hθ ↦ ⟨csInf_le hSc.bddBelow hθ, le_csSup hSc.bddAbove hθ⟩) ?_
    exact hSconn.Icc_subset hmin_mem hmax_mem
  obtain ⟨z_min, hz_minK, hz_min_arg⟩ := hmin_mem
  obtain ⟨z_max, hz_maxK, hz_max_arg⟩ := hmax_mem
  have hmin_Ioo := hz_min_arg ▸ arg_mem_Ioo_of_pos_re_im (hKpos z_min hz_minK).1
    (hKpos z_min hz_minK).2
  have hmax_Ioo := hz_max_arg ▸ arg_mem_Ioo_of_pos_re_im (hKpos z_max hz_maxK).1
    (hKpos z_max hz_maxK).2
  exact ⟨θ_min, θ_max, hmin_Ioo.1, hle, hmax_Ioo.2, hS_eq⟩

end SectorialAndFirstQuadrant

/-! ### 6. Concrete Non-Vacuity Witness -/

section Witness

/-- Concrete `Fin 3`, `m = 2` non-vacuity witness confirming joint satisfiability of
`IsCoupledWeight W`, `ζ j ∈ (0, π / 2)`, `(connectionMatrix W ζ).PosDef`, nonemptiness of
`coupledStiefelSet W ζ 2`, and open-first-quadrant membership of `coupledNumericalRange W ζ 2`. -/
theorem exists_coupledStiefelSet_witness_finThree :
    ∃ (W : Matrix (Fin 3) (Fin 3) ℂ) (ζ : Fin 3 → ℝ),
      IsCoupledWeight W ∧
        (∀ j : Fin 3, ζ j ∈ Ioo 0 (Real.pi / 2)) ∧
        (connectionMatrix W ζ).PosDef ∧
        (coupledStiefelSet W ζ 2).Nonempty ∧
        (∀ z ∈ coupledNumericalRange W ζ 2, 0 < z.re ∧ 0 < z.im) := by
  let W : Matrix (Fin 3) (Fin 3) ℂ :=
    Matrix.of fun s j ↦ if s = j then (2 + Complex.I) else (1 + (1 / 2 : ℂ) * Complex.I)
  let ζ : Fin 3 → ℝ := fun _ ↦ Real.pi / 6
  have hW : IsCoupledWeight W := by
    refine ⟨?_, fun s j ↦ ?_⟩
    · ext s j
      by_cases hsj : s = j
      · subst hsj; rfl
      · simp [W, hsj, Ne.symm hsj]
    · by_cases hsj : s = j
      · subst hsj; simp [W]
      · simp [W, hsj]
  have hζ : ∀ j : Fin 3, ζ j ∈ Ioo 0 (Real.pi / 2) := fun _ ↦ by
    dsimp only [ζ]
    exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hT : (connectionMatrix W ζ).PosDef := by
    rw [posDef_connectionMatrix_iff]
    intro j
    have hD : degreeDiag W j j = 4 + 2 * Complex.I := by
      simp only [degreeDiag_apply, ↓reduceIte]
      fin_cases j <;> simp [W, Fin.sum_univ_three] <;> ring
    rw [hD]
    simp only [ζ, Real.cos_pi_div_six, Real.sin_pi_div_six, Complex.add_re, Complex.add_im,
      Complex.re_ofNat, Complex.im_ofNat, Complex.mul_re, Complex.mul_im,
      Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_add, mul_one]
    have hsqrt : 1 < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
    nlinarith
  have hne : (coupledStiefelSet W ζ 2).Nonempty :=
    nonempty_coupledStiefelSet_of_lt (by omega) (by omega) hW hT
  have hquad : ∀ z ∈ coupledNumericalRange W ζ 2, 0 < z.re ∧ 0 < z.im :=
    coupledNumericalRange_subset_openFirstQuadrant hW (by omega)
  exact ⟨W, ζ, hW, hζ, hT, hne, hquad⟩

end Witness

end Papers.arxiv_2608_16968
