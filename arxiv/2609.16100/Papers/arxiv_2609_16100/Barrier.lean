module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikhil Bansal, Yunbum Kook, "A simpler
   proof of the Matrix Spencer Theorem", arXiv:2609.16100, https://arxiv.org/abs/2609.16100.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef

import PaperLib.Analysis.Matrix.SpectralFunction
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Rescaled Matrix and Modified Logarithmic Barrier Potential

This module defines the rescaled random Gaussian matrix $X(g) = \frac{1}{r} \sum_{i=1}^n g_i A_i$
and the modified logarithmic barrier potential
$V(Y) = (b - \alpha)\,\mathrm{Tr}(Y^2) - \alpha \log \det(I - Y^2)$ from Section 2.1 of Nikhil
Bansal and Yunbum Kook, *A Simpler Proof of the Matrix Spencer Theorem* (`arXiv:2609.16100`),
and establishes positive-definiteness of $I \pm Y$ on $\{\|Y\| < 1\}$, evenness, nonnegativity,
and convexity of $V$.

## Main declarations

- `Papers.«arxiv-2609.16100».rescaledMatrix`,
  `Papers.«arxiv-2609.16100».isHermitian_rescaledMatrix`,
  `Papers.«arxiv-2609.16100».rescaledMatrix_neg`, `Papers.«arxiv-2609.16100».rescaledMatrix_zero`,
  `Papers.«arxiv-2609.16100».norm_rescaledMatrix_le`: the rescaled symmetric matrix $X(g)$ and its
  Euclidean-to-operator norm bound.
- `Papers.«arxiv-2609.16100».rescaledSelfAdjoint`,
  `Papers.«arxiv-2609.16100».rescaledSelfAdjointCLM`: continuous linear self-adjoint matrix lift of
  `rescaledMatrix`.
- `Papers.«arxiv-2609.16100».abs_eigenvalue_le_l2_opNorm`,
  `Papers.«arxiv-2609.16100».posDef_one_sub_of_norm_lt_one`,
  `Papers.«arxiv-2609.16100».posSemidef_one_sub_sq_of_norm_le_one`,
  `Papers.«arxiv-2609.16100».inv_one_sub_sq_eq_half_add`: spectral and resolvent identities for
  Hermitian contractions.
- `Papers.«arxiv-2609.16100».barrierPotential`, `Papers.«arxiv-2609.16100».barrierPotential_even`,
  `Papers.«arxiv-2609.16100».barrierPotential_zero`,
  `Papers.«arxiv-2609.16100».barrierPotential_nonneg`,
  `Papers.«arxiv-2609.16100».barrierPotential_convexOn`: the modified log barrier $V$ and its
  nonnegativity and convexity on Hermitian matrices with $\|Y\| < 1$.

## Source correspondence

- Section 2 (`\label{sec:general}`), eqs. `\eqref{eq1}`–`\eqref{eq2}`: `rescaledMatrix`,
  `norm_rescaledMatrix_le`.
- Section 2.1 (`\label{sec:modified-barrier}`), eqs. `\eqref{eq:general-potential}`–`\eqref{eq3}`:
  `barrierPotential`, `barrierPotential_nonneg`, `barrierPotential_convexOn`,
  `barrierPotential_even`.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open scoped Matrix.Norms.L2Operator MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2609_16100

section RescaledMatrix

/-- The rescaled random matrix $X(g) = \frac{1}{r} \sum_{i=1}^n g_i A_i$. -/
def rescaledMatrix {n d : ℕ} (r : ℝ) (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / r) • ∑ i : Fin n, g i • A i

/-- Definitional equation for `Papers.«arxiv-2609.16100».rescaledMatrix`. -/
theorem rescaledMatrix_def {n d : ℕ} (r : ℝ) (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) :
    rescaledMatrix r A g = (1 / r) • ∑ i : Fin n, g i • A i := rfl

/-- The rescaled matrix `rescaledMatrix r A g` is symmetric when each `A i` is symmetric. -/
theorem isHermitian_rescaledMatrix {n d : ℕ} {r : ℝ}
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ i, (A i).IsHermitian)
    (g : EuclideanSpace ℝ (Fin n)) : (rescaledMatrix r A g).IsHermitian := by
  simp only [rescaledMatrix_def, Matrix.IsHermitian, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_sum, star_trivial, (hA _).eq]

/-- Oddness of `rescaledMatrix r A`. -/
@[simp]
theorem rescaledMatrix_neg {n d : ℕ} (r : ℝ) (A : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) :
    rescaledMatrix r A (-g) = -rescaledMatrix r A g := by
  simp [rescaledMatrix_def, neg_smul, Finset.sum_neg_distrib, smul_neg]

/-- Value of `rescaledMatrix r A` at zero. -/
@[simp]
theorem rescaledMatrix_zero {n d : ℕ} (r : ℝ) (A : Fin n → Matrix (Fin d) (Fin d) ℝ) :
    rescaledMatrix r A 0 = 0 := by
  simp [rescaledMatrix_def]

/-- Operator-norm bound `‖rescaledMatrix r A g‖ ≤ (√n / r) * ‖g‖` when `0 < r` and `‖A i‖ ≤ 1`. -/
theorem norm_rescaledMatrix_le {n d : ℕ} {r : ℝ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ}
    (hr : 0 < r) (hA : ∀ i, ‖A i‖ ≤ 1) (g : EuclideanSpace ℝ (Fin n)) :
    ‖rescaledMatrix r A g‖ ≤ (√(n : ℝ) / r) * ‖g‖ := by
  rw [rescaledMatrix_def, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hsum : ‖∑ i : Fin n, g i • A i‖ ≤ ∑ i : Fin n, ‖g i‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (hA i))
  have hcs_sq : (∑ i : Fin n, ‖g i‖) ^ 2 ≤ (√(n : ℝ) * ‖g‖) ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n ↦ (1 : ℝ)) (fun i ↦ ‖g i‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
      Real.norm_eq_abs, sq_abs] at h
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n), EuclideanSpace.norm_sq_eq]
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hcs : ∑ i : Fin n, ‖g i‖ ≤ √(n : ℝ) * ‖g‖ :=
    (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity)).mp hcs_sq
  calc (1 / r) * ‖∑ i : Fin n, g i • A i‖ ≤ (1 / r) * (√(n : ℝ) * ‖g‖) :=
        mul_le_mul_of_nonneg_left (hsum.trans hcs) (by positivity)
    _ = (√(n : ℝ) / r) * ‖g‖ := by ring

/-- Self-adjoint subtype packaging of `rescaledMatrix r A g`. -/
def rescaledSelfAdjoint {n d : ℕ} (r : ℝ)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian)
    (g : EuclideanSpace ℝ (Fin n)) : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) :=
  ⟨rescaledMatrix r A g, Matrix.isHermitian_iff_isSelfAdjoint.mp (isHermitian_rescaledMatrix hA g)⟩

/-- Value of `rescaledSelfAdjoint` at zero. -/
@[simp]
theorem rescaledSelfAdjoint_zero {n d : ℕ} (r : ℝ)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) :
    rescaledSelfAdjoint r A hA 0 = 0 := by
  apply Subtype.ext
  simp [rescaledSelfAdjoint]

/-- Oddness of `rescaledSelfAdjoint`. -/
@[simp]
theorem rescaledSelfAdjoint_neg {n d : ℕ} (r : ℝ)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian)
    (g : EuclideanSpace ℝ (Fin n)) :
    rescaledSelfAdjoint r A hA (-g) = -rescaledSelfAdjoint r A hA g := by
  apply Subtype.ext
  simp [rescaledSelfAdjoint]

/-- Continuous linear map realizing `g ↦ rescaledSelfAdjoint r A hA g`. -/
def rescaledSelfAdjointCLM {n d : ℕ} (r : ℝ)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] selfAdjoint (Matrix (Fin d) (Fin d) ℝ) :=
  let lm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] selfAdjoint (Matrix (Fin d) (Fin d) ℝ) :=
    { toFun := rescaledSelfAdjoint r A hA
      map_add' := fun _ _ ↦ by
        apply Subtype.ext
        simp [rescaledSelfAdjoint, rescaledMatrix_def, add_smul, Finset.sum_add_distrib, smul_add]
      map_smul' := fun c _ ↦ by
        apply Subtype.ext
        simp [rescaledSelfAdjoint, rescaledMatrix_def, smul_smul,
          Finset.smul_sum, mul_assoc, mul_comm c] }
  { toLinearMap := lm, cont := LinearMap.continuous_of_finiteDimensional lm }

/-- Evaluation of `rescaledSelfAdjointCLM` as `rescaledSelfAdjoint`. -/
@[simp]
theorem rescaledSelfAdjointCLM_apply {n d : ℕ} (r : ℝ)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian)
    (g : EuclideanSpace ℝ (Fin n)) :
    rescaledSelfAdjointCLM r A hA g = rescaledSelfAdjoint r A hA g := rfl

/-- Evaluation of the underlying matrix of `rescaledSelfAdjoint`. -/
@[simp]
theorem coe_rescaledSelfAdjoint {n d : ℕ} (r : ℝ)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (hA : ∀ i, (A i).IsHermitian)
    (g : EuclideanSpace ℝ (Fin n)) :
    (rescaledSelfAdjoint r A hA g : Matrix (Fin d) (Fin d) ℝ) = rescaledMatrix r A g := rfl

end RescaledMatrix

section SpectralContractions

/-- Every eigenvalue of a real symmetric matrix has absolute value at most its `ℓ²` operator
norm. -/
theorem abs_eigenvalue_le_l2_opNorm {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℝ}
    (hY : Y.IsHermitian) (i : Fin d) : |hY.eigenvalues i| ≤ ‖Y‖ := by
  rw [hY.l2_opNorm_eq_norm_eigenvalues, ← Real.norm_eq_abs]
  exact norm_le_pi_norm hY.eigenvalues i

private lemma one_sub_sq_eq_conjStarAlgAut_diagonal {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℝ}
    (hY : Y.IsHermitian) :
    1 - Y * Y = Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) hY.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ 1 - hY.eigenvalues i ^ 2) := by
  have hdiag : (Matrix.diagonal fun i ↦ 1 - hY.eigenvalues i ^ 2) =
      1 - (Matrix.diagonal (RCLike.ofReal ∘ hY.eigenvalues)) *
        (Matrix.diagonal (RCLike.ofReal ∘ hY.eigenvalues)) := by
    ext i j
    by_cases hij : i = j <;> simp [hij, sq]
  rw [hdiag, map_sub, map_one, map_mul, ← hY.spectral_theorem]

/-- Determinant of `1 - Y * Y` expressed as the product of `1 - λ_i^2`. -/
theorem det_one_sub_sq_eq_prod {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℝ}
    (hY : Y.IsHermitian) :
    (1 - Y * Y).det = ∏ i : Fin d, (1 - hY.eigenvalues i ^ 2) := by
  rw [one_sub_sq_eq_conjStarAlgAut_diagonal hY, Unitary.conjStarAlgAut_apply,
    Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul,
    Unitary.mul_star_self_of_mem hY.eigenvectorUnitary.2, Matrix.det_one, one_mul,
    Matrix.det_diagonal]

private lemma conjStarAlgAut_diagonal_quad {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℝ)
    (D : Fin d → ℝ) (x : Fin d → ℝ) :
    (Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) U (Matrix.diagonal D)).IsHermitian ∧
      dotProduct (star x) (Matrix.mulVec (Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) U
          (Matrix.diagonal D)) x) =
        ∑ i : Fin d, D i * (Matrix.mulVec (star (U : Matrix (Fin d) (Fin d) ℝ)) x i) ^ 2 := by
  have hH :
      (Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) U (Matrix.diagonal D)).IsHermitian := by
    rw [Matrix.IsHermitian, Unitary.conjStarAlgAut_apply, ← Matrix.star_eq_conjTranspose,
      star_mul, star_mul, star_star, Matrix.mul_assoc]
    congr 2
    ext i j
    by_cases h : i = j
    · subst h; simp
    · simp [Matrix.diagonal_apply_ne, h, Ne.symm h]
  refine ⟨hH, ?_⟩
  let y : Fin d → ℝ := Matrix.mulVec (star (U : Matrix (Fin d) (Fin d) ℝ)) x
  rw [Unitary.conjStarAlgAut_apply, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hstar : star (U : Matrix (Fin d) (Fin d) ℝ) =
      Matrix.transpose (U : Matrix (Fin d) (Fin d) ℝ) :=
    Matrix.conjTranspose_eq_transpose_of_trivial _
  have hdot : dotProduct (star x) (Matrix.mulVec (U : Matrix (Fin d) (Fin d) ℝ)
      (Matrix.mulVec (Matrix.diagonal D) y)) =
      dotProduct y (Matrix.mulVec (Matrix.diagonal D) y) := by
    simp only [star_trivial]
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, ← hstar]
  rw [hdot]
  simp only [y, dotProduct, Matrix.mulVec_diagonal, sq]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private lemma conjStarAlgAut_diagonal_posDef {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℝ)
    {D : Fin d → ℝ} (hD : ∀ i, 0 < D i) :
    (Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) U (Matrix.diagonal D)).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr
    ⟨(conjStarAlgAut_diagonal_quad U D 0).1, fun x hx ↦ ?_⟩
  rw [(conjStarAlgAut_diagonal_quad U D x).2]
  let y : Fin d → ℝ := Matrix.mulVec (star (U : Matrix (Fin d) (Fin d) ℝ)) x
  have hy_ne : y ≠ 0 := fun hy0 ↦ hx <| by
    calc x = Matrix.mulVec 1 x := (Matrix.one_mulVec x).symm
      _ = Matrix.mulVec
          ((U : Matrix (Fin d) (Fin d) ℝ) * star (U : Matrix (Fin d) (Fin d) ℝ)) x := by
          rw [← Unitary.coe_mul_star_self U]; simp
      _ = Matrix.mulVec (U : Matrix (Fin d) (Fin d) ℝ) y := by rw [Matrix.mulVec_mulVec]
      _ = 0 := by rw [hy0, Matrix.mulVec_zero]
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy_ne
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hD i).le (sq_nonneg (y i)))
    ⟨i₀, Finset.mem_univ i₀, mul_pos (hD i₀) (sq_pos_of_ne_zero hi₀)⟩

private lemma conjStarAlgAut_diagonal_posSemidef {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℝ)
    {D : Fin d → ℝ} (hD : ∀ i, 0 ≤ D i) :
    (Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) U (Matrix.diagonal D)).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨(conjStarAlgAut_diagonal_quad U D 0).1, fun x ↦ ?_⟩
  rw [(conjStarAlgAut_diagonal_quad U D x).2]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hD i) (sq_nonneg _)

/-- For any symmetric matrix `Y` with `‖Y‖ < 1`, the matrices `1 - Y`, `1 + Y`, and `1 - Y * Y`
are strictly positive definite with positive determinant. -/
theorem posDef_one_sub_of_norm_lt_one {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℝ}
    (hY : Y.IsHermitian) (hnorm : ‖Y‖ < 1) :
    (1 - Y).PosDef ∧ (1 + Y).PosDef ∧ (1 - Y * Y).PosDef ∧ 0 < (1 - Y * Y).det := by
  have heig : ∀ i : Fin d, |hY.eigenvalues i| < 1 := fun i ↦
    (abs_eigenvalue_le_l2_opNorm hY i).trans_lt hnorm
  have h1m : (1 - Y).PosDef := by
    simpa only [one_smul] using
      (hY.posDef_one_sub_smul_iff (1 : ℝ)).mpr fun i ↦ by linarith [(abs_lt.mp (heig i)).2]
  have h1p : (1 + Y).PosDef := by
    simpa only [neg_smul, one_smul, sub_neg_eq_add] using
      (hY.posDef_one_sub_smul_iff (-1 : ℝ)).mpr fun i ↦ by linarith [(abs_lt.mp (heig i)).1]
  have h1sq : (1 - Y * Y).PosDef := by
    rw [one_sub_sq_eq_conjStarAlgAut_diagonal hY]
    exact conjStarAlgAut_diagonal_posDef hY.eigenvectorUnitary fun i ↦ by
      have hi := abs_lt.mp (heig i)
      nlinarith [hi.1, hi.2]
  exact ⟨h1m, h1p, h1sq, h1sq.det_pos⟩

/-- For any symmetric matrix `Y` with `‖Y‖ ≤ 1`, one has `Y * Y ≤ 1` in the Loewner order. -/
theorem posSemidef_one_sub_sq_of_norm_le_one {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℝ}
    (hY : Y.IsHermitian) (hnorm : ‖Y‖ ≤ 1) : Y * Y ≤ 1 := by
  rw [Matrix.le_iff, one_sub_sq_eq_conjStarAlgAut_diagonal hY]
  exact conjStarAlgAut_diagonal_posSemidef hY.eigenvectorUnitary fun i ↦ by
    have hi := abs_le.mp ((abs_eigenvalue_le_l2_opNorm hY i).trans hnorm)
    nlinarith [hi.1, hi.2]

/-- Partial-fractions identity `(1 - M * M)⁻¹ = (1 / 2) • ((1 - M)⁻¹ + (1 + M)⁻¹)`. -/
theorem inv_one_sub_sq_eq_half_add {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (h1m : (1 - M).PosDef) (h1p : (1 + M).PosDef) :
    (1 - M * M)⁻¹ = (1 / 2 : ℝ) • ((1 - M)⁻¹ + (1 + M)⁻¹) := by
  refine Matrix.inv_eq_right_inv ?_
  have hu1m : IsUnit (1 - M).det := isUnit_iff_ne_zero.mpr h1m.det_pos.ne'
  have hu1p : IsUnit (1 + M).det := isUnit_iff_ne_zero.mpr h1p.det_pos.ne'
  have hfac1 : 1 - M * M = (1 + M) * (1 - M) := by noncomm_ring
  have hfac2 : 1 - M * M = (1 - M) * (1 + M) := by noncomm_ring
  rw [Matrix.mul_smul, Matrix.mul_add]
  conv_lhs => arg 2; arg 1; rw [hfac1, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu1m, mul_one]
  conv_lhs => arg 2; arg 2; rw [hfac2, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu1p, mul_one]
  ext i j
  by_cases hij : i = j
  · subst hij; simp; norm_num
  · simp [hij]

end SpectralContractions

section BarrierPotential

/-- The modified logarithmic barrier potential
$V(Y) = (b - \alpha) \mathrm{Tr}(Y^2) - \alpha \log \det(I - Y^2)$ for $\|Y\| < 1$. -/
def barrierPotential (b α : ℝ) {d : ℕ} (Y : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  (b - α) * (Y * Y).trace - α * Real.log (1 - Y * Y).det

/-- Definitional equation for `Papers.«arxiv-2609.16100».barrierPotential`. -/
theorem barrierPotential_def (b α : ℝ) {d : ℕ} (Y : Matrix (Fin d) (Fin d) ℝ) :
    barrierPotential b α Y = (b - α) * (Y * Y).trace - α * Real.log (1 - Y * Y).det := rfl

/-- Evenness of `barrierPotential`. -/
@[simp]
theorem barrierPotential_even (b α : ℝ) {d : ℕ} (Y : Matrix (Fin d) (Fin d) ℝ) :
    barrierPotential b α (-Y) = barrierPotential b α Y := by
  simp [barrierPotential_def]

/-- Value of `barrierPotential` at the zero matrix. -/
@[simp]
theorem barrierPotential_zero (b α : ℝ) {d : ℕ} :
    barrierPotential b α (0 : Matrix (Fin d) (Fin d) ℝ) = 0 := by
  simp [barrierPotential_def]

private def barrierInnerScalar (x : ℝ) : ℝ := -Real.log (1 - x ^ 2) - x ^ 2

private lemma barrierPotential_eq_traceSpectralFun {b α : ℝ} {d : ℕ}
    {Y : Matrix (Fin d) (Fin d) ℝ} (hY : Y.IsHermitian) (hnorm : ‖Y‖ < 1) :
    barrierPotential b α Y = b * (Y * Y).trace + α * Matrix.traceSpectralFun
      barrierInnerScalar ⟨Y, Matrix.isHermitian_iff_isSelfAdjoint.mp hY⟩ := by
  have heig : ∀ i : Fin d, 0 < 1 - hY.eigenvalues i ^ 2 := fun i ↦ by
    have hi := abs_lt.mp ((abs_eigenvalue_le_l2_opNorm hY i).trans_lt hnorm)
    nlinarith [hi.1, hi.2]
  have htr : (Y * Y).trace = ∑ i : Fin d, hY.eigenvalues i ^ 2 := by
    rw [← sq]
    simpa using hY.trace_pow_eq_sum_eigenvalues_pow 2
  have hlog : Real.log (1 - Y * Y).det = ∑ i : Fin d, Real.log (1 - hY.eigenvalues i ^ 2) := by
    rw [det_one_sub_sq_eq_prod hY, Real.log_prod fun i _ ↦ (heig i).ne']
  have hspec : Matrix.traceSpectralFun barrierInnerScalar
      ⟨Y, Matrix.isHermitian_iff_isSelfAdjoint.mp hY⟩ =
      ∑ i : Fin d, (-Real.log (1 - hY.eigenvalues i ^ 2) - hY.eigenvalues i ^ 2) := by
    simpa [barrierInnerScalar] using Matrix.traceSpectralFun_eq_sum_eigenvalues
      barrierInnerScalar ⟨Y, Matrix.isHermitian_iff_isSelfAdjoint.mp hY⟩
  rw [barrierPotential_def, htr, hlog, hspec]
  simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib]
  ring

/-- Nonnegativity of `barrierPotential b α Y` when `0 ≤ b`, `0 ≤ α`, `Y` is symmetric, and
`‖Y‖ < 1`. -/
theorem barrierPotential_nonneg {b α : ℝ} {d : ℕ} {Y : Matrix (Fin d) (Fin d) ℝ}
    (hb : 0 ≤ b) (hα : 0 ≤ α) (hY : Y.IsHermitian) (hnorm : ‖Y‖ < 1) :
    0 ≤ barrierPotential b α Y := by
  rw [barrierPotential_eq_traceSpectralFun hY hnorm]
  have htr : 0 ≤ (Y * Y).trace := by
    rw [show (Y * Y).trace = ∑ i : Fin d, hY.eigenvalues i ^ 2 by
      rw [← sq]
      simpa using hY.trace_pow_eq_sum_eigenvalues_pow 2]
    exact Finset.sum_nonneg fun i _ ↦ sq_nonneg (hY.eigenvalues i)
  have hspec : 0 ≤ Matrix.traceSpectralFun barrierInnerScalar
      ⟨Y, Matrix.isHermitian_iff_isSelfAdjoint.mp hY⟩ := by
    rw [Matrix.traceSpectralFun_eq_sum_eigenvalues]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have hi := abs_lt.mp ((abs_eigenvalue_le_l2_opNorm hY i).trans_lt hnorm)
    have hlog := Real.log_le_sub_one_of_pos
      (by nlinarith [hi.1, hi.2] : 0 < 1 - hY.eigenvalues i ^ 2)
    dsimp [barrierInnerScalar]
    linarith
  exact add_nonneg (mul_nonneg hb htr) (mul_nonneg hα hspec)

private lemma contDiffOn_barrierInnerScalar :
    ContDiffOn ℝ 2 barrierInnerScalar (Set.Ioo (-1 : ℝ) 1) :=
  ((contDiff_const.sub (contDiff_id.pow 2)).contDiffOn.log
    fun _ hx ↦ by dsimp; nlinarith [hx.1, hx.2]).neg.sub (contDiff_id.pow 2).contDiffOn

private lemma hasDerivAt_sq_real (x : ℝ) : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
  convert (hasDerivAt_id' x).pow 2 using 1
  ring

private lemma hasDerivAt_barrierInnerScalar {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt barrierInnerScalar (2 * x ^ 3 / (1 - x ^ 2)) x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_sq_real x) using 1
    ring
  refine ((h1.log hpos.ne').neg.sub (hasDerivAt_sq_real x)).congr_deriv ?_
  field_simp
  ring

private lemma hasDerivAt_barrierInnerScalar_deriv {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun y : ℝ ↦ 2 * y ^ 3 / (1 - y ^ 2))
      (2 * x ^ 2 * (3 - x ^ 2) / (1 - x ^ 2) ^ 2) x := by
  have hpos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
  have h1 : HasDerivAt (fun y : ℝ ↦ 1 - y ^ 2) (-2 * x) x := by
    convert (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_sq_real x) using 1
    ring
  have h3 : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x := by
    convert (hasDerivAt_id' x).pow 3 using 1
    ring
  refine ((h3.const_mul (2 : ℝ)).div h1 hpos.ne').congr_deriv ?_
  field_simp
  ring

private lemma dslope_deriv_barrierInnerScalar_nonneg {x y : ℝ}
    (hx : x ∈ Set.Ioo (-1 : ℝ) 1) (hy : y ∈ Set.Ioo (-1 : ℝ) 1) :
    0 ≤ dslope (deriv barrierInnerScalar) x y := by
  let g : ℝ → ℝ := fun z ↦ 2 * z ^ 3 / (1 - z ^ 2)
  have hg_mono : MonotoneOn g (Set.Ioo (-1 : ℝ) 1) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo (-1 : ℝ) 1)
    · exact continuousOn_of_forall_continuousAt fun z hz ↦
        (hasDerivAt_barrierInnerScalar_deriv hz).continuousAt
    · exact fun z hz ↦ (hasDerivAt_barrierInnerScalar_deriv
        (interior_subset hz)).differentiableAt.differentiableWithinAt
    · intro z hz
      have hz' : z ∈ Set.Ioo (-1 : ℝ) 1 := interior_subset hz
      rw [(hasDerivAt_barrierInnerScalar_deriv hz').deriv]
      have h1 : 0 < 1 - z ^ 2 := by nlinarith [hz'.1, hz'.2]
      have h2 : 0 < 3 - z ^ 2 := by nlinarith [hz'.1, hz'.2]
      positivity
  rcases eq_or_ne y x with rfl | hne
  · rw [dslope_same]
    have hev : deriv barrierInnerScalar =ᶠ[𝓝 y] g := Filter.eventuallyEq_of_mem
      (isOpen_Ioo.mem_nhds hy) fun z hz ↦ (hasDerivAt_barrierInnerScalar hz).deriv
    rw [hev.deriv_eq, (hasDerivAt_barrierInnerScalar_deriv hy).deriv]
    have h1 : 0 < 1 - y ^ 2 := by nlinarith [hy.1, hy.2]
    have h2 : 0 < 3 - y ^ 2 := by nlinarith [hy.1, hy.2]
    positivity
  · rw [dslope_of_ne _ hne, slope_def_field, (hasDerivAt_barrierInnerScalar hx).deriv,
      (hasDerivAt_barrierInnerScalar hy).deriv]
    rcases lt_trichotomy x y with hxy | rfl | hyx
    · exact div_nonneg (sub_nonneg.mpr (hg_mono hx hy hxy.le)) (sub_pos.mpr hxy).le
    · exact absurd rfl hne
    · rw [← neg_div_neg_eq, neg_sub, neg_sub]
      exact div_nonneg (sub_nonneg.mpr (hg_mono hy hx hyx.le)) (sub_pos.mpr hyx).le

private lemma isHermitian_smul_add_smul {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (u v : ℝ) : (u • A + v • B).IsHermitian := by
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    star_trivial, hA.eq, hB.eq]

private lemma norm_smul_add_smul_lt_one {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (huv : u + v = 1) : ‖u • x + v • y‖ < 1 := by
  have htri : ‖u • x + v • y‖ ≤ u * ‖x‖ + v * ‖y‖ := (norm_add_le _ _).trans
    (by rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv])
  rcases eq_or_lt_of_le hu with rfl | hu_pos
  · rw [zero_add] at huv
    subst huv
    simpa using hy
  · have h1 : u * ‖x‖ < u * 1 := mul_lt_mul_of_pos_left hx hu_pos
    have h2 : v * ‖y‖ ≤ v * 1 := mul_le_mul_of_nonneg_left hy.le hv
    linarith

private def barrierInnerMatrix {d : ℕ} (Y : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  if hY : Y.IsHermitian then
    Matrix.traceSpectralFun barrierInnerScalar ⟨Y, Matrix.isHermitian_iff_isSelfAdjoint.mp hY⟩
  else 0

private lemma convexOn_barrierInnerMatrix (d : ℕ) :
    ConvexOn ℝ {Y : Matrix (Fin d) (Fin d) ℝ | Y.IsHermitian ∧ ‖Y‖ < 1} barrierInnerMatrix := by
  refine ⟨fun A hA B hB u v hu hv huv ↦
    ⟨isHermitian_smul_add_smul hA.1 hB.1 u v, norm_smul_add_smul_lt_one hA.2 hB.2 hu hv huv⟩,
    fun A hA B hB u v hu hv huv ↦ ?_⟩
  have hC : (u • A + v • B).IsHermitian := isHermitian_smul_add_smul hA.1 hB.1 u v
  simp only [barrierInnerMatrix, hA.1, hB.1, hC, ↓reduceDIte, smul_eq_mul]
  let As : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) :=
    ⟨A, Matrix.isHermitian_iff_isSelfAdjoint.mp hA.1⟩
  let Bs : selfAdjoint (Matrix (Fin d) (Fin d) ℝ) :=
    ⟨B, Matrix.isHermitian_iff_isSelfAdjoint.mp hB.1⟩
  let γ : ℝ → selfAdjoint (Matrix (Fin d) (Fin d) ℝ) := fun t ↦ (1 - t) • As + t • Bs
  let U : Set ℝ := {t : ℝ | ‖((γ t : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
    Matrix (Fin d) (Fin d) ℝ)‖ < 1}
  have hU_open : IsOpen U :=
    isOpen_lt (continuous_subtype_val.comp (by fun_prop : Continuous γ)).norm continuous_const
  have hU_conv : Convex ℝ U := by
    intro t₁ ht₁ t₂ ht₂ a b ha hb hab
    change ‖(1 - (a * t₁ + b * t₂)) • A + (a * t₁ + b * t₂) • B‖ < 1
    have hsplit : (1 - (a * t₁ + b * t₂)) • A + (a * t₁ + b * t₂) • B =
        a • ((1 - t₁) • A + t₁ • B) + b • ((1 - t₂) • A + t₂ • B) := by
      have h1 : 1 - (a * t₁ + b * t₂) = a * (1 - t₁) + b * (1 - t₂) := by
        calc 1 - (a * t₁ + b * t₂) = (a + b) - (a * t₁ + b * t₂) := by rw [hab]
          _ = a * (1 - t₁) + b * (1 - t₂) := by ring
      rw [h1]
      module
    rw [hsplit]
    exact norm_smul_add_smul_lt_one ht₁ ht₂ ha hb hab
  have h0U : (0 : ℝ) ∈ U := by simpa [U, γ, As] using hA.2
  have h1U : (1 : ℝ) ∈ U := by simpa [U, γ, Bs] using hB.2
  have hspec_sub : ∀ t ∈ U, spectrum ℝ ((γ t : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
      Matrix (Fin d) (Fin d) ℝ) ⊆ Set.Ioo (-1 : ℝ) 1 := by
    intro t ht x hx
    have hγH : ((γ t : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
        Matrix (Fin d) (Fin d) ℝ).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr (γ t).2
    rw [hγH.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact abs_lt.mp ((abs_eigenvalue_le_l2_opNorm hγH i).trans_lt ht)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (Bs - As) t := fun t ↦ by
    have heq : γ = fun s : ℝ ↦ As + s • (Bs - As) := funext fun s ↦ by module
    rw [heq]
    simpa using ((hasDerivAt_id t).smul_const (Bs - As)).const_add As
  have hderiv1 : ∀ t ∈ U, HasDerivAt (fun s ↦ Matrix.traceSpectralFun barrierInnerScalar (γ s))
      (Matrix.traceSpectralGradCLM barrierInnerScalar (γ t) (Bs - As)) t := fun t ht ↦
    (Matrix.hasFDerivAt_traceSpectralFun_of_contDiffOn isOpen_Ioo (convex_Ioo (-1) 1)
      (contDiffOn_barrierInnerScalar.of_le (by norm_num)) (hspec_sub t ht)).comp_hasDerivAt t
      (hγ_deriv t)
  have hderiv2 : ∀ t ∈ U,
      HasDerivAt (fun s ↦ Matrix.traceSpectralGradCLM barrierInnerScalar (γ s) (Bs - As))
        (Matrix.traceSpectralHessianCLM barrierInnerScalar (γ t) (Bs - As) (Bs - As)) t := by
    intro t ht
    have hG : HasFDerivAt (Matrix.traceSpectralGradCLM barrierInnerScalar)
        (Matrix.traceSpectralHessianCLM barrierInnerScalar (γ t)) (γ t) :=
      Matrix.hasFDerivAt_traceSpectralGradCLM_of_contDiffOn isOpen_Ioo (convex_Ioo (-1) 1)
        contDiffOn_barrierInnerScalar (hspec_sub t ht)
    simpa using (hG.comp_hasDerivAt t (hγ_deriv t)).clm_apply (hasDerivAt_const t (Bs - As))
  have heq_all : ∀ t ∈ U,
      deriv (fun s ↦ Matrix.traceSpectralFun barrierInnerScalar (γ s)) =ᶠ[𝓝 t]
        fun s ↦ Matrix.traceSpectralGradCLM barrierInnerScalar (γ s) (Bs - As) := fun t ht ↦
    Filter.eventuallyEq_of_mem (hU_open.mem_nhds ht) fun s hs ↦ (hderiv1 s hs).deriv
  have hconv_line : ConvexOn ℝ U (fun s ↦ Matrix.traceSpectralFun barrierInnerScalar (γ s)) := by
    refine convexOn_of_deriv2_nonneg hU_conv
      (fun t ht ↦ (hderiv1 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv1 t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦
        let hdw := (hderiv2 t (interior_subset ht)).differentiableAt.differentiableWithinAt
        hdw.congr_of_eventuallyEq ((heq_all t (interior_subset ht)).filter_mono nhdsWithin_le_nhds)
          (hderiv1 t (interior_subset ht)).deriv) ?_
    intro t ht
    rw [hU_open.interior_eq] at ht
    change 0 ≤ deriv (deriv (fun s ↦ Matrix.traceSpectralFun barrierInnerScalar (γ s))) t
    rw [(heq_all t ht).deriv_eq, (hderiv2 t ht).deriv]
    refine Matrix.re_traceSpectralHessianCLM_self_nonneg (𝕜 := ℝ) (fun i j ↦ ?_) (Bs - As)
    have hγH : ((γ t : selfAdjoint (Matrix (Fin d) (Fin d) ℝ)) :
        Matrix (Fin d) (Fin d) ℝ).IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr (γ t).2
    exact dslope_deriv_barrierInnerScalar_nonneg
      (hspec_sub t ht (hγH.eigenvalues_mem_spectrum_real i))
      (hspec_sub t ht (hγH.eigenvalues_mem_spectrum_real j))
  have hle := hconv_line.2 h0U h1U hu hv huv
  have hguv : γ (u * 0 + v * 1) = γ v := by simp
  have hγv : γ v = ⟨u • A + v • B, Matrix.isHermitian_iff_isSelfAdjoint.mp hC⟩ := by
    apply Subtype.ext
    ext i j
    have hu' : 1 - v = u := by linarith
    change (1 - v) * A i j + v * B i j = u * A i j + v * B i j
    rw [hu']
  have hγ0 : γ 0 = As := by
    apply Subtype.ext
    ext i j
    change (1 - (0 : ℝ)) * A i j + 0 * B i j = A i j
    ring
  have hγ1 : γ 1 = Bs := by
    apply Subtype.ext
    ext i j
    change (1 - (1 : ℝ)) * A i j + 1 * B i j = B i j
    ring
  simpa only [smul_eq_mul, hguv, hγv, hγ0, hγ1] using hle

/-- Convexity of `barrierPotential b α` on symmetric contractions `{Y | Y.IsHermitian ∧ ‖Y‖ < 1}`
for `0 ≤ b` and `0 ≤ α`. -/
theorem barrierPotential_convexOn {b α : ℝ} (d : ℕ) (hb : 0 ≤ b) (hα : 0 ≤ α) :
    ConvexOn ℝ {Y : Matrix (Fin d) (Fin d) ℝ | Y.IsHermitian ∧ ‖Y‖ < 1} (barrierPotential b α) := by
  have hspec := convexOn_barrierInnerMatrix d
  refine ⟨hspec.1, fun A hA B hB u v hu hv huv ↦ ?_⟩
  have hC : (u • A + v • B).IsHermitian := isHermitian_smul_add_smul hA.1 hB.1 u v
  have hC_mem := hspec.1 hA hB hu hv huv
  rw [barrierPotential_eq_traceSpectralFun hC hC_mem.2,
    barrierPotential_eq_traceSpectralFun hA.1 hA.2, barrierPotential_eq_traceSpectralFun hB.1 hB.2]
  have htr_eq : ∀ {M : Matrix (Fin d) (Fin d) ℝ}, M.IsHermitian →
      (M * M).trace = ∑ i : Fin d, ∑ j : Fin d, M i j ^ 2 := fun {M} hM ↦ by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hij : M j i = M i j := by
      simpa [Matrix.IsHermitian, Matrix.conjTranspose_apply] using congrFun (congrFun hM.eq i) j
    rw [hij, sq]
  have htr_conv :
      ((u • A + v • B) * (u • A + v • B)).trace ≤ u * (A * A).trace + v * (B * B).trace := by
    rw [htr_eq hC, htr_eq hA.1, htr_eq hB.1, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have hsq : u * A i j ^ 2 + v * B i j ^ 2 - (u * A i j + v * B i j) ^ 2 =
        u * v * (A i j - B i j) ^ 2 := calc
      u * A i j ^ 2 + v * B i j ^ 2 - (u * A i j + v * B i j) ^ 2
          = (u + v) * (u * A i j ^ 2 + v * B i j ^ 2) - (u * A i j + v * B i j) ^ 2 := by
            rw [huv, one_mul]
        _ = u * v * (A i j - B i j) ^ 2 := by ring
    nlinarith [mul_nonneg hu hv, sq_nonneg (A i j - B i j)]
  have hspec_conv := hspec.2 hA hB hu hv huv
  simp only [barrierInnerMatrix, hA.1, hB.1, hC, ↓reduceDIte, smul_eq_mul] at hspec_conv
  simp only [smul_eq_mul]
  nlinarith

end BarrierPotential

end Papers.arxiv_2609_16100
