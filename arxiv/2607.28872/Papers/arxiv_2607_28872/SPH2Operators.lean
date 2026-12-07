module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shujiro Fujioka, Kumpei Tsuji, Naoto
   Mitsume, Mitsuteru Asai, "A generalized vertical coordinate transformation based on SPH(2)
   for efficient free surface flow simulations", arXiv:2607.28872,
   https://arxiv.org/abs/2607.28872, DOI: https://doi.org/10.1016/j.jcp.2025.114407. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28872.BaselineSPH
public import Papers.arxiv_2607_28872.VerticalTransform
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# First-Order Corrected SPH Operators and 2D SPH(2) Second-Derivative Operator

This module formalizes Section 3.1.2 (Eqs. (22)–(25), `main.tex`, lines 461–505) of
Fujioka et al.,
*A generalized vertical coordinate transformation based on SPH(2) for efficient free surface flow
simulations* (`arXiv:2607.28872`), under standard Lean axioms:

- **First-order renormalization and corrected kernel gradient**:
  - `Papers.arxiv_2607_28872.sphGradCorrectionSum`: moment sum
    $\sum_{j \in S_i} V_j (\nabla w_{ij} \otimes \bm{r}_{ij})$.
  - `Papers.arxiv_2607_28872.sphRenormMatrix`: renormalization matrix
    $\bm{L}_i = \left[\sum_{j \in S_i} V_j (\nabla w_{ij} \otimes \bm{r}_{ij})\right]^{-1}$.
  - `Papers.arxiv_2607_28872.sphCorrectedGrad`: corrected kernel gradient
    $\widetilde{\nabla} w_{ij} = \bm{L}_i \nabla w_{ij}$.
- **First-order corrected SPH gradient and divergence**:
  - `Papers.arxiv_2607_28872.sphGrad1`, `Papers.arxiv_2607_28872.sphDiv1`.
  - `Papers.arxiv_2607_28872.sphGrad1_affine_exact`,
    `Papers.arxiv_2607_28872.sphDiv1_affine_exact`: exact reproduction of the gradient of any
    affine scalar field and the divergence (trace) of any affine vector field whenever
    $\det(\sum_{j \in S_i} V_j (\nabla w_{ij} \otimes \bm{r}_{ij})) \ne 0$.
- **2D SPH(2) second-order second-derivative operator**:
  - `Papers.arxiv_2607_28872.sph2QuadVec`, `Papers.arxiv_2607_28872.sph2MomentVec`,
    `Papers.arxiv_2607_28872.sph2WeightF`, `Papers.arxiv_2607_28872.sph2MomentMatrix`,
    `Papers.arxiv_2607_28872.sph2SecondDeriv`.
  - `Papers.arxiv_2607_28872.sph2SecondDeriv_quadratic_exact`: exact reproduction of
    $(2 a_3, 2 a_4, 2 a_5)^T = (\partial_x^2 \varphi, \partial_y^2 \varphi,
    2 \partial_{xy}\varphi)^T$ for every quadratic polynomial
    $\varphi(x, y) = a_0 + a_1 x + a_2 y + a_3 x^2 + a_4 y^2 + a_5 x y$ whenever both the
    first-order correction matrix and $\bm{M}_i$ are invertible.
  - `Papers.arxiv_2607_28872.sph2UnshiftedMomentMatrix`,
    `Papers.arxiv_2607_28872.sph2UnshiftedSecondDeriv`,
    `Papers.arxiv_2607_28872.exists_asymmetric_stencil_sph2_erratum`: explicit six-particle
    asymmetric 2D stencil comparing `sph2SecondDeriv` against the unshifted variant.

## Source correspondence

- `main.tex`, Section 3.1.2 (lines 461–505):
  - First-order corrected gradient (Eq. (22), line 466): `sphGrad1`.
  - First-order corrected divergence (Eq. (23), line 468): `sphDiv1`.
  - Renormalization matrix $\bm{L}_i$ and $\widetilde{\nabla} w_{ij}$ (lines 469–470):
    `sphGradCorrectionSum`, `sphRenormMatrix`, `sphCorrectedGrad`.
  - Two-dimensional SPH(2) second-derivative operator (Eq. (25), lines 474–504):
    `sph2SecondDeriv`, `sph2MomentMatrix`, `sph2WeightF`, `sph2MomentVec`, `sph2QuadVec`.

## Formalization Notes

- In `main.tex` (lines 492–497), the vector $\bm{p}_{ij}$ is printed
  without the inner-product contraction $\bm{r}_{ij} \cdot$ inside each summation (subtracting the
  two-component vector $\sum_k V_k x_{ik}^2 \widetilde{\nabla} w_{ik}$ from the scalar $x_{ij}^2$,
  and similarly for $y_{ij}^2$ and $x_{ij} y_{ij}$). We formalize the dimensionally consistent
  contracted moment vector $\bm{p}_{ij} = \bm{q}_{ij} - \sum_{k \in S_i} V_k (\bm{r}_{ij} \cdot
  \widetilde{\nabla} w_{ik}) \bm{q}_{ik}$ (matching Asai et al., 2023, Eq. (17)) and exhibit in
  `exists_asymmetric_stencil_sph2_erratum` why the moment-correction shift is essential for
  quadratic consistency on asymmetric stencils.
-/

public section
noncomputable section
namespace Papers.arxiv_2607_28872
open scoped Matrix

/-! ### First-order renormalization matrix and corrected kernel gradient -/

/-- First-order gradient correction moment sum
$\sum_{j \in S_i} V_j (\nabla w_{ij} \otimes \bm{r}_{ij}) \in \mathbb{R}^{d \times d}$. -/
@[expose] def sphGradCorrectionSum {ι : Type*} {d : ℕ} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ j ∈ S_i, vol j • Matrix.of fun I K ↦ wGrad i j I * (pos j - pos i) K

theorem sphGradCorrectionSum_def {ι : Type*} {d : ℕ} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    sphGradCorrectionSum S_i pos vol wGrad i =
      ∑ j ∈ S_i, vol j • Matrix.of fun I K ↦ wGrad i j I * (pos j - pos i) K := rfl

@[simp] theorem sphGradCorrectionSum_apply {ι : Type*} {d : ℕ} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) (I K : Fin d) :
    sphGradCorrectionSum S_i pos vol wGrad i I K =
      ∑ j ∈ S_i, vol j * (wGrad i j I * (pos j - pos i) K) := by
  simp [sphGradCorrectionSum_def, Matrix.sum_apply, smul_eq_mul]

/-- First-order kernel gradient renormalization matrix
$\bm{L}_i := \left[\sum_{j \in S_i} V_j (\nabla w_{ij} \otimes \bm{r}_{ij})\right]^{-1}$. -/
@[expose] def sphRenormMatrix {ι : Type*} {d : ℕ} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) : Matrix (Fin d) (Fin d) ℝ :=
  (sphGradCorrectionSum S_i pos vol wGrad i)⁻¹

theorem sphRenormMatrix_def {ι : Type*} {d : ℕ} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    sphRenormMatrix S_i pos vol wGrad i = (sphGradCorrectionSum S_i pos vol wGrad i)⁻¹ := rfl

/-- Left-inverse identity $\bm{L}_i \sum_{j \in S_i} V_j (\nabla w_{ij} \otimes \bm{r}_{ij}) = I$
whenever the correction moment sum has invertible determinant. -/
theorem sphRenormMatrix_mul_sphGradCorrectionSum {ι : Type*} {d : ℕ} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι)
    (hdet : IsUnit (sphGradCorrectionSum S_i pos vol wGrad i).det) :
    sphRenormMatrix S_i pos vol wGrad i * sphGradCorrectionSum S_i pos vol wGrad i = 1 :=
  Matrix.nonsing_inv_mul _ hdet

/-- First-order corrected kernel gradient $\widetilde{\nabla} w_{ij} := \bm{L}_i \nabla w_{ij}$. -/
@[expose] def sphCorrectedGrad {ι : Type*} {d : ℕ} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i j : ι) : EuclideanSpace ℝ (Fin d) :=
  matMulEuclid (sphRenormMatrix S_i pos vol wGrad i) (wGrad i j)

theorem sphCorrectedGrad_def {ι : Type*} {d : ℕ} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i j : ι) :
    sphCorrectedGrad S_i pos vol wGrad i j =
      matMulEuclid (sphRenormMatrix S_i pos vol wGrad i) (wGrad i j) :=
  rfl

@[simp]
theorem sphCorrectedGrad_apply {ι : Type*} {d : ℕ} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i j : ι) (A : Fin d) :
    sphCorrectedGrad S_i pos vol wGrad i j A =
      ∑ I : Fin d, sphRenormMatrix S_i pos vol wGrad i A I * wGrad i j I :=
  matMulEuclid_apply _ _ _

/-- Discrete first-order linear consistency identity
$\sum_{j \in S_i} V_j (\widetilde{\nabla} w_{ij})_A (\bm{r}_j - \bm{r}_i)_K = \delta_{AK}$. -/
theorem sum_vol_mul_correctedGrad_mul_diff {ι : Type*} {d : ℕ} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι)
    (hdet : IsUnit (sphGradCorrectionSum S_i pos vol wGrad i).det) (A K : Fin d) :
    (∑ j ∈ S_i, vol j * sphCorrectedGrad S_i pos vol wGrad i j A * (pos j - pos i) K) =
      if A = K then 1 else 0 := by
  have hmul :
      (sphRenormMatrix S_i pos vol wGrad i *
        sphGradCorrectionSum S_i pos vol wGrad i) A K =
        (1 : Matrix (Fin d) (Fin d) ℝ) A K := by
    rw [sphRenormMatrix_mul_sphGradCorrectionSum S_i pos vol wGrad i hdet]
  rw [Matrix.mul_apply, Matrix.one_apply] at hmul
  rw [← hmul]
  simp only [sphCorrectedGrad_apply, sphGradCorrectionSum_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun I _ ↦ ?_
  ring

/-! ### First-order corrected SPH gradient and divergence -/

/-- First-order corrected SPH discrete gradient:
$\langle \nabla \phi \rangle_i^{(1)} :=
\sum_{j \in S_i} V_j \phi_{ij} \widetilde{\nabla} w_{ij}$. -/
@[expose] def sphGrad1 {ι : Type*} {d : ℕ} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) : EuclideanSpace ℝ (Fin d) :=
  ∑ j ∈ S_i, (vol j * (φ j - φ i)) • sphCorrectedGrad S_i pos vol wGrad i j

theorem sphGrad1_def {ι : Type*} {d : ℕ} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    sphGrad1 S_i pos vol φ wGrad i =
      ∑ j ∈ S_i, (vol j * (φ j - φ i)) • sphCorrectedGrad S_i pos vol wGrad i j := rfl

@[simp] theorem sphGrad1_apply {ι : Type*} {d : ℕ} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) (A : Fin d) :
    sphGrad1 S_i pos vol φ wGrad i A =
      ∑ j ∈ S_i, vol j * (φ j - φ i) * sphCorrectedGrad S_i pos vol wGrad i j A := by
  simp [sphGrad1_def, smul_eq_mul]

/-- Constant-field exactness: `sphGrad1` vanishes identically on any constant scalar field. -/
@[simp] theorem sphGrad1_const_eq_zero {ι : Type*} {d : ℕ} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol : ι → ℝ) (c : ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    sphGrad1 S_i pos vol (fun _ ↦ c) wGrad i = 0 := by simp [sphGrad1_def]

/-- Additivity of `sphGrad1` in the scalar field $\varphi$. -/
theorem sphGrad1_add {ι : Type*} {d : ℕ} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol φ ψ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    sphGrad1 S_i pos vol (fun j ↦ φ j + ψ j) wGrad i =
      sphGrad1 S_i pos vol φ wGrad i + sphGrad1 S_i pos vol ψ wGrad i := by
  simp only [sphGrad1_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_sub_add_comm, mul_add, add_smul]

/-- Scalar homogeneity of `sphGrad1` in the scalar field $\varphi$. -/
theorem sphGrad1_smul {ι : Type*} {d : ℕ} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol : ι → ℝ) (c : ℝ) (φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    sphGrad1 S_i pos vol (fun j ↦ c * φ j) wGrad i =
      c • sphGrad1 S_i pos vol φ wGrad i := by
  simp only [sphGrad1_def, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← mul_sub, ← mul_assoc, mul_comm (vol j) c, mul_assoc, mul_smul]

/-- First-order exactness of `sphGrad1`: whenever $\det(\sum_{j \in S_i} V_j (\nabla w_{ij}
\otimes \bm{r}_{ij}))$ is invertible, `sphGrad1` reproduces the exact gradient $\bm{g}$ of every
affine scalar field $\varphi(\bm{r}) = c + \langle \bm{g}, \bm{r} \rangle$. -/
theorem sphGrad1_affine_exact {ι : Type*} {d : ℕ} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι)
    (hdet : IsUnit (sphGradCorrectionSum S_i pos vol wGrad i).det)
    (c : ℝ) (g : EuclideanSpace ℝ (Fin d)) :
    sphGrad1 S_i pos vol (fun j ↦ c + inner ℝ g (pos j)) wGrad i = g := by
  ext A
  rw [sphGrad1_apply]
  have hdiff : ∀ j, (c + inner ℝ g (pos j)) - (c + inner ℝ g (pos i)) =
      ∑ K : Fin d, g K * (pos j - pos i) K := by
    intro j
    rw [add_sub_add_left_eq_sub, ← inner_sub_right, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    simp [mul_comm]
  simp_rw [hdiff, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ K : Fin d,
      (∑ j ∈ S_i, vol j * (g K * (pos j - pos i) K) * sphCorrectedGrad S_i pos vol wGrad i j A) =
        g K * (if A = K then 1 else 0) := by
    intro K
    rw [← sum_vol_mul_correctedGrad_mul_diff S_i pos vol wGrad i hdet A K, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hterm]
  simp

/-- First-order corrected SPH discrete divergence:
$\langle \nabla \cdot \bm{u} \rangle_i^{(1)} :=
\sum_{j \in S_i} V_j \langle \bm{u}_{ij}, \widetilde{\nabla} w_{ij} \rangle$. -/
@[expose] def sphDiv1 {ι : Type*} {d : ℕ} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol : ι → ℝ)
    (u : ι → EuclideanSpace ℝ (Fin d))
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) : ℝ :=
  ∑ j ∈ S_i, vol j * inner ℝ (u j - u i) (sphCorrectedGrad S_i pos vol wGrad i j)

theorem sphDiv1_def {ι : Type*} {d : ℕ} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol : ι → ℝ)
    (u : ι → EuclideanSpace ℝ (Fin d))
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    sphDiv1 S_i pos vol u wGrad i =
      ∑ j ∈ S_i, vol j * inner ℝ (u j - u i) (sphCorrectedGrad S_i pos vol wGrad i j) :=
  rfl

/-- Constant-field exactness: `sphDiv1` vanishes identically on any constant vector field. -/
@[simp]
theorem sphDiv1_const_eq_zero {ι : Type*} {d : ℕ} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol : ι → ℝ) (u₀ : EuclideanSpace ℝ (Fin d))
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    sphDiv1 S_i pos vol (fun _ ↦ u₀) wGrad i = 0 := by
  simp [sphDiv1_def]

/-- Additivity of `sphDiv1` in the vector field $\bm{u}$. -/
theorem sphDiv1_add {ι : Type*} {d : ℕ} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol : ι → ℝ)
    (u v : ι → EuclideanSpace ℝ (Fin d))
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    sphDiv1 S_i pos vol (fun j ↦ u j + v j) wGrad i =
      sphDiv1 S_i pos vol u wGrad i + sphDiv1 S_i pos vol v wGrad i := by
  simp only [sphDiv1_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [add_sub_add_comm, inner_add_left, mul_add]

/-- Scalar homogeneity of `sphDiv1` in the vector field $\bm{u}$. -/
theorem sphDiv1_smul {ι : Type*} {d : ℕ} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol : ι → ℝ) (c : ℝ)
    (u : ι → EuclideanSpace ℝ (Fin d))
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι) :
    sphDiv1 S_i pos vol (fun j ↦ c • u j) wGrad i =
      c * sphDiv1 S_i pos vol u wGrad i := by
  simp only [sphDiv1_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← smul_sub, real_inner_smul_left]
  ring

/-- First-order exactness of `sphDiv1`: whenever $\det(\sum_{j \in S_i} V_j (\nabla w_{ij}
\otimes \bm{r}_{ij}))$ is invertible, `sphDiv1` reproduces $\mathrm{tr}(B)$ for every
affine vector field $\bm{u}(\bm{r}) = \bm{u}_0 + B \bm{r}$. -/
theorem sphDiv1_affine_exact {ι : Type*} {d : ℕ} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin d)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin d)) (i : ι)
    (hdet : IsUnit (sphGradCorrectionSum S_i pos vol wGrad i).det)
    (u₀ : EuclideanSpace ℝ (Fin d)) (B : Matrix (Fin d) (Fin d) ℝ) :
    sphDiv1 S_i pos vol (fun j ↦ u₀ + matMulEuclid B (pos j)) wGrad i = Matrix.trace B := by
  rw [sphDiv1_def]
  have hdiff : ∀ j,
      (u₀ + matMulEuclid B (pos j)) - (u₀ + matMulEuclid B (pos i)) =
        matMulEuclid B (pos j - pos i) := by
    intro j
    rw [add_sub_add_left_eq_sub]
    apply PiLp.ext
    intro A
    rw [PiLp.sub_apply, matMulEuclid_apply, matMulEuclid_apply, matMulEuclid_apply,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [PiLp.sub_apply]
    ring
  conv_lhs =>
    simp only [hdiff, PiLp.inner_apply, matMulEuclid_apply, RCLike.inner_apply,
      conj_trivial, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun A _ ↦ ?_
  rw [Finset.sum_comm]
  have hinner : ∀ K : Fin d,
      (∑ j ∈ S_i, vol j * (sphCorrectedGrad S_i pos vol wGrad i j A *
        (B A K * (pos j - pos i) K))) =
        B A K * (if A = K then 1 else 0) := by
    intro K
    rw [← sum_vol_mul_correctedGrad_mul_diff S_i pos vol wGrad i hdet A K, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hinner]
  simp [Matrix.diag]

/-! ### 2D SPH(2) second-order second-derivative operator -/

/-- Quadratic monomial basis vector $\bm{q}_{ij} = (x_{ij}^2, y_{ij}^2, x_{ij} y_{ij})^T \in
\mathbb{R}^3$ for a two-dimensional relative displacement $\Delta \bm{r} = (x_{ij}, y_{ij})$. -/
@[expose] def sph2QuadVec (dx : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![dx 0 ^ 2, dx 1 ^ 2, dx 0 * dx 1]

theorem sph2QuadVec_def (dx : EuclideanSpace ℝ (Fin 2)) :
    sph2QuadVec dx = WithLp.toLp 2 ![dx 0 ^ 2, dx 1 ^ 2, dx 0 * dx 1] :=
  rfl

@[simp]
theorem sph2QuadVec_zero (dx : EuclideanSpace ℝ (Fin 2)) : sph2QuadVec dx 0 = dx 0 ^ 2 :=
  rfl

@[simp]
theorem sph2QuadVec_one (dx : EuclideanSpace ℝ (Fin 2)) : sph2QuadVec dx 1 = dx 1 ^ 2 :=
  rfl

@[simp]
theorem sph2QuadVec_two (dx : EuclideanSpace ℝ (Fin 2)) : sph2QuadVec dx 2 = dx 0 * dx 1 :=
  rfl

@[simp]
theorem sph2QuadVec_zero_vec : sph2QuadVec 0 = 0 := by
  ext a
  fin_cases a <;> simp

/-- Moment-shifted quadratic basis vector
$\bm{p}_{ij} := \bm{q}_{ij} - \sum_{k \in S_i} V_k \langle \bm{r}_{ij}, \widetilde{\nabla} w_{ik}
\rangle \bm{q}_{ik} \in \mathbb{R}^3$. -/
@[expose] def sph2MomentVec {ι : Type*} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i j : ι) : EuclideanSpace ℝ (Fin 3) :=
  sph2QuadVec (pos j - pos i) -
    ∑ k ∈ S_i,
      (vol k * inner ℝ (pos j - pos i) (sphCorrectedGrad S_i pos vol wGrad i k)) •
        sph2QuadVec (pos k - pos i)

theorem sph2MomentVec_def {ι : Type*} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i j : ι) :
    sph2MomentVec S_i pos vol wGrad i j =
      sph2QuadVec (pos j - pos i) -
        ∑ k ∈ S_i,
          (vol k * inner ℝ (pos j - pos i) (sphCorrectedGrad S_i pos vol wGrad i k)) •
            sph2QuadVec (pos k - pos i) :=
  rfl

@[simp]
theorem sph2MomentVec_apply {ι : Type*} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i j : ι) (b : Fin 3) :
    sph2MomentVec S_i pos vol wGrad i j b =
      sph2QuadVec (pos j - pos i) b -
        ∑ k ∈ S_i,
          vol k * inner ℝ (pos j - pos i) (sphCorrectedGrad S_i pos vol wGrad i k) *
            sph2QuadVec (pos k - pos i) b := by
  simp [sph2MomentVec_def, smul_eq_mul]

/-- Scalar radial kernel factor
$F_{ij} := \langle \bm{r}_{ij}, \widetilde{\nabla} w_{ij} \rangle / \|\bm{r}_{ij}\|^4$. -/
@[expose] def sph2WeightF {ι : Type*} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i j : ι) : ℝ :=
  inner ℝ (pos j - pos i) (sphCorrectedGrad S_i pos vol wGrad i j) / ‖pos j - pos i‖ ^ 4

theorem sph2WeightF_def {ι : Type*} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i j : ι) :
    sph2WeightF S_i pos vol wGrad i j =
      inner ℝ (pos j - pos i) (sphCorrectedGrad S_i pos vol wGrad i j) / ‖pos j - pos i‖ ^ 4 :=
  rfl

/-- Two-dimensional SPH(2) second-derivative moment matrix
$\bm{M}_i := \sum_{j \in S_i} V_j F_{ij} (\bm{q}_{ij} \otimes \bm{p}_{ij}) \in
\mathbb{R}^{3 \times 3}$. -/
@[expose] def sph2MomentMatrix {ι : Type*} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i : ι) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ j ∈ S_i, (vol j * sph2WeightF S_i pos vol wGrad i j) •
    Matrix.of fun a b ↦ sph2QuadVec (pos j - pos i) a * sph2MomentVec S_i pos vol wGrad i j b

theorem sph2MomentMatrix_def {ι : Type*} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i : ι) :
    sph2MomentMatrix S_i pos vol wGrad i =
      ∑ j ∈ S_i, (vol j * sph2WeightF S_i pos vol wGrad i j) •
        Matrix.of fun a b ↦
          sph2QuadVec (pos j - pos i) a * sph2MomentVec S_i pos vol wGrad i j b :=
  rfl

@[simp]
theorem sph2MomentMatrix_apply {ι : Type*} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i : ι) (a b : Fin 3) :
    sph2MomentMatrix S_i pos vol wGrad i a b =
      ∑ j ∈ S_i, vol j * sph2WeightF S_i pos vol wGrad i j *
        (sph2QuadVec (pos j - pos i) a * sph2MomentVec S_i pos vol wGrad i j b) := by
  simp [sph2MomentMatrix_def, Matrix.sum_apply, smul_eq_mul]

/-- Two-dimensional SPH(2) second-order second-derivative operator:
$\langle \bm{D} \phi \rangle_i^{(2)} := 2 \bm{M}_i^{-1} \sum_{j \in S_i} V_j F_{ij}
(\phi_{ij} - \langle \bm{r}_{ij}, \langle \nabla \phi \rangle_i^{(1)} \rangle) \bm{q}_{ij}$. -/
@[expose] def sph2SecondDeriv {ι : Type*} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i : ι) : EuclideanSpace ℝ (Fin 3) :=
  (2 : ℝ) • matMulEuclid (sph2MomentMatrix S_i pos vol wGrad i)⁻¹
    (∑ j ∈ S_i,
      (vol j * sph2WeightF S_i pos vol wGrad i j *
        (φ j - φ i - inner ℝ (pos j - pos i) (sphGrad1 S_i pos vol φ wGrad i))) •
        sph2QuadVec (pos j - pos i))

theorem sph2SecondDeriv_def {ι : Type*} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i : ι) :
    sph2SecondDeriv S_i pos vol φ wGrad i =
      (2 : ℝ) • matMulEuclid (sph2MomentMatrix S_i pos vol wGrad i)⁻¹
        (∑ j ∈ S_i,
          (vol j * sph2WeightF S_i pos vol wGrad i j *
            (φ j - φ i - inner ℝ (pos j - pos i) (sphGrad1 S_i pos vol φ wGrad i))) •
            sph2QuadVec (pos j - pos i)) :=
  rfl

/-- Constant-field exactness: `sph2SecondDeriv` vanishes identically on any constant field. -/
@[simp]
theorem sph2SecondDeriv_const_eq_zero {ι : Type*} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol : ι → ℝ) (c : ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i : ι) :
    sph2SecondDeriv S_i pos vol (fun _ ↦ c) wGrad i = 0 := by
  simp [sph2SecondDeriv_def]

/-- Affine-field exactness: `sph2SecondDeriv` vanishes on any affine scalar field whenever
the first-order gradient correction matrix is invertible. -/
theorem sph2SecondDeriv_affine_eq_zero {ι : Type*} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i : ι)
    (hdet : IsUnit (sphGradCorrectionSum S_i pos vol wGrad i).det)
    (c : ℝ) (g : EuclideanSpace ℝ (Fin 2)) :
    sph2SecondDeriv S_i pos vol (fun j ↦ c + inner ℝ g (pos j)) wGrad i = 0 := by
  rw [sph2SecondDeriv_def, sphGrad1_affine_exact S_i pos vol wGrad i hdet c g]
  have hzero : ∀ j, inner ℝ g (pos j) - inner ℝ g (pos i) - inner ℝ (pos j - pos i) g = 0 := by
    intro j
    rw [← inner_sub_right, real_inner_comm (pos j - pos i) g, sub_self]
  simp [hzero]

/-- Additivity of `sph2SecondDeriv` in the scalar field $\varphi$. -/
theorem sph2SecondDeriv_add {ι : Type*} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol φ ψ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i : ι) :
    sph2SecondDeriv S_i pos vol (fun j ↦ φ j + ψ j) wGrad i =
      sph2SecondDeriv S_i pos vol φ wGrad i + sph2SecondDeriv S_i pos vol ψ wGrad i := by
  simp only [sph2SecondDeriv_def, sphGrad1_add, ← smul_add, ← matMulEuclid_add,
    ← Finset.sum_add_distrib]
  refine congrArg ((2 : ℝ) • matMulEuclid (sph2MomentMatrix S_i pos vol wGrad i)⁻¹ ·)
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [← add_smul]
  refine congrArg (· • sph2QuadVec (pos j - pos i)) ?_
  rw [add_sub_add_comm, inner_add_right]
  ring

/-- Scalar homogeneity of `sph2SecondDeriv` in the scalar field $\varphi$. -/
theorem sph2SecondDeriv_smul {ι : Type*} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol : ι → ℝ) (c : ℝ) (φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i : ι) :
    sph2SecondDeriv S_i pos vol (fun j ↦ c * φ j) wGrad i =
      c • sph2SecondDeriv S_i pos vol φ wGrad i := by
  rw [sph2SecondDeriv_def, sph2SecondDeriv_def, sphGrad1_smul, smul_comm c (2 : ℝ)]
  refine congrArg ((2 : ℝ) • ·) ?_
  rw [← matMulEuclid_smul, Finset.smul_sum]
  refine congrArg (matMulEuclid (sph2MomentMatrix S_i pos vol wGrad i)⁻¹)
    (Finset.sum_congr rfl fun j _ ↦ ?_)
  rw [smul_smul]
  refine congrArg (· • sph2QuadVec (pos j - pos i)) ?_
  rw [real_inner_smul_right]
  ring

private lemma quadratic_diff_decomp (r_i r_j : EuclideanSpace ℝ (Fin 2))
    (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) :
    (a₀ + a₁ * r_j 0 + a₂ * r_j 1 + a₃ * r_j 0 ^ 2 + a₄ * r_j 1 ^ 2 + a₅ * r_j 0 * r_j 1) -
      (a₀ + a₁ * r_i 0 + a₂ * r_i 1 + a₃ * r_i 0 ^ 2 + a₄ * r_i 1 ^ 2 + a₅ * r_i 0 * r_i 1) =
    inner ℝ (WithLp.toLp 2 ![a₁ + 2 * a₃ * r_i 0 + a₅ * r_i 1,
        a₂ + 2 * a₄ * r_i 1 + a₅ * r_i 0]) (r_j - r_i) +
      (a₃ * sph2QuadVec (r_j - r_i) 0 + a₄ * sph2QuadVec (r_j - r_i) 1 +
        a₅ * sph2QuadVec (r_j - r_i) 2) := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial, PiLp.sub_apply, sph2QuadVec_zero,
    sph2QuadVec_one, sph2QuadVec_two]
  ring

private lemma sph2SecondDeriv_quadPart {ι : Type*} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i : ι)
    (hM : IsUnit (sph2MomentMatrix S_i pos vol wGrad i).det) (a₃ a₄ a₅ : ℝ) :
    sph2SecondDeriv S_i pos vol
        (fun j ↦ a₃ * sph2QuadVec (pos j - pos i) 0 +
          a₄ * sph2QuadVec (pos j - pos i) 1 + a₅ * sph2QuadVec (pos j - pos i) 2)
        wGrad i =
      WithLp.toLp 2 ![2 * a₃, 2 * a₄, 2 * a₅] := by
  let ψ : ι → ℝ := fun j ↦
    a₃ * sph2QuadVec (pos j - pos i) 0 +
      a₄ * sph2QuadVec (pos j - pos i) 1 + a₅ * sph2QuadVec (pos j - pos i) 2
  let cVec : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a₃, a₄, a₅]
  have hψi : ψ i = 0 := by simp [ψ]
  have ha5 : (![a₄, a₅] ∘ Fin.succ) 0 = a₅ := rfl
  have hres : ∀ j, ψ j - ψ i - inner ℝ (pos j - pos i) (sphGrad1 S_i pos vol ψ wGrad i) =
      ∑ b : Fin 3, sph2MomentVec S_i pos vol wGrad i j b * cVec b := by
    intro j
    rw [hψi, sub_zero, PiLp.inner_apply, Fin.sum_univ_three]
    simp only [sph2MomentVec_apply, sphGrad1_apply, RCLike.inner_apply, conj_trivial,
      PiLp.inner_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail, ha5, cVec, ψ, hψi, sub_zero,
      sub_mul, Finset.sum_mul, sub_add_sub_comm, ← Finset.sum_add_distrib]
    refine congrArg₂ (· - ·) (by ring) (Finset.sum_congr rfl fun x _ ↦ ?_)
    ring
  have hsum_eq :
      (∑ j ∈ S_i,
        (vol j * sph2WeightF S_i pos vol wGrad i j *
          (ψ j - ψ i - inner ℝ (pos j - pos i) (sphGrad1 S_i pos vol ψ wGrad i))) •
          sph2QuadVec (pos j - pos i)) =
      matMulEuclid (sph2MomentMatrix S_i pos vol wGrad i) cVec := by
    ext a
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      hres, matMulEuclid_apply, sph2MomentMatrix_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  change sph2SecondDeriv S_i pos vol ψ wGrad i = _
  rw [sph2SecondDeriv_def, hsum_eq, ← matMulEuclid_mul, Matrix.nonsing_inv_mul _ hM,
    matMulEuclid_one]
  ext a
  fin_cases a <;> simp [cVec, smul_eq_mul]

/-- Second-order exactness of `sph2SecondDeriv`: whenever both the
first-order correction matrix and the SPH(2) moment matrix $\bm{M}_i$ have invertible determinants,
`sph2SecondDeriv` reproduces $(2 a_3, 2 a_4, 2 a_5)^T = (\partial_x^2 \varphi,
\partial_y^2 \varphi, 2 \partial_{xy} \varphi)^T$ on every two-dimensional quadratic polynomial
$\varphi(x, y) = a_0 + a_1 x + a_2 y + a_3 x^2 + a_4 y^2 + a_5 x y$. -/
theorem sph2SecondDeriv_quadratic_exact {ι : Type*} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i : ι)
    (hL : IsUnit (sphGradCorrectionSum S_i pos vol wGrad i).det)
    (hM : IsUnit (sph2MomentMatrix S_i pos vol wGrad i).det)
    (a₀ a₁ a₂ a₃ a₄ a₅ : ℝ) :
    sph2SecondDeriv S_i pos vol
        (fun r ↦ a₀ + a₁ * pos r 0 + a₂ * pos r 1 +
          a₃ * pos r 0 ^ 2 + a₄ * pos r 1 ^ 2 + a₅ * pos r 0 * pos r 1)
        wGrad i =
      WithLp.toLp 2 ![2 * a₃, 2 * a₄, 2 * a₅] := by
  let g : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 ![a₁ + 2 * a₃ * pos i 0 + a₅ * pos i 1,
      a₂ + 2 * a₄ * pos i 1 + a₅ * pos i 0]
  let c₀ : ℝ :=
    a₀ + a₁ * pos i 0 + a₂ * pos i 1 +
      a₃ * pos i 0 ^ 2 + a₄ * pos i 1 ^ 2 + a₅ * pos i 0 * pos i 1 - inner ℝ g (pos i)
  have hdecomp :
      (fun r ↦ a₀ + a₁ * pos r 0 + a₂ * pos r 1 +
        a₃ * pos r 0 ^ 2 + a₄ * pos r 1 ^ 2 + a₅ * pos r 0 * pos r 1) =
      fun r ↦ (c₀ + inner ℝ g (pos r)) +
        (a₃ * sph2QuadVec (pos r - pos i) 0 +
          a₄ * sph2QuadVec (pos r - pos i) 1 + a₅ * sph2QuadVec (pos r - pos i) 2) := by
    ext r
    have hq := quadratic_diff_decomp (pos i) (pos r) a₀ a₁ a₂ a₃ a₄ a₅
    have hg : inner ℝ g (pos r) - inner ℝ g (pos i) = inner ℝ g (pos r - pos i) := by
      rw [← inner_sub_right]
    dsimp only [c₀]
    linarith
  rw [hdecomp, sph2SecondDeriv_add,
    sph2SecondDeriv_affine_eq_zero S_i pos vol wGrad i hL c₀ g, zero_add,
    sph2SecondDeriv_quadPart S_i pos vol wGrad i hM a₃ a₄ a₅]

/-! ### Unshifted SPH(2) moment operator and asymmetric-stencil counterexample -/

/-- Unshifted SPH(2) moment matrix obtained by replacing $\bm{p}_{ij}$ with $\bm{q}_{ij}$
(omitting the $\bm{r}_{ij}$-contracted shift in `main.tex`, lines 492–497). -/
@[expose] def sph2UnshiftedMomentMatrix {ι : Type*} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i : ι) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ j ∈ S_i, (vol j * sph2WeightF S_i pos vol wGrad i j) •
    Matrix.of fun a b ↦ sph2QuadVec (pos j - pos i) a * sph2QuadVec (pos j - pos i) b

theorem sph2UnshiftedMomentMatrix_def {ι : Type*} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i : ι) :
    sph2UnshiftedMomentMatrix S_i pos vol wGrad i =
      ∑ j ∈ S_i, (vol j * sph2WeightF S_i pos vol wGrad i j) •
        Matrix.of fun a b ↦
          sph2QuadVec (pos j - pos i) a * sph2QuadVec (pos j - pos i) b := rfl

@[simp] theorem sph2UnshiftedMomentMatrix_apply {ι : Type*} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i : ι) (a b : Fin 3) :
    sph2UnshiftedMomentMatrix S_i pos vol wGrad i a b =
      ∑ j ∈ S_i, vol j * sph2WeightF S_i pos vol wGrad i j *
        (sph2QuadVec (pos j - pos i) a * sph2QuadVec (pos j - pos i) b) := by
  simp [sph2UnshiftedMomentMatrix_def, Matrix.sum_apply, smul_eq_mul]

/-- Unshifted SPH(2) second-derivative operator using `sph2UnshiftedMomentMatrix`. -/
@[expose] def sph2UnshiftedSecondDeriv {ι : Type*} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i : ι) : EuclideanSpace ℝ (Fin 3) :=
  (2 : ℝ) • matMulEuclid (sph2UnshiftedMomentMatrix S_i pos vol wGrad i)⁻¹
    (∑ j ∈ S_i,
      (vol j * sph2WeightF S_i pos vol wGrad i j *
        (φ j - φ i - inner ℝ (pos j - pos i) (sphGrad1 S_i pos vol φ wGrad i))) •
        sph2QuadVec (pos j - pos i))

theorem sph2UnshiftedSecondDeriv_def {ι : Type*} (S_i : Finset ι)
    (pos : ι → EuclideanSpace ℝ (Fin 2)) (vol φ : ι → ℝ)
    (wGrad : ι → ι → EuclideanSpace ℝ (Fin 2)) (i : ι) :
    sph2UnshiftedSecondDeriv S_i pos vol φ wGrad i =
      (2 : ℝ) • matMulEuclid (sph2UnshiftedMomentMatrix S_i pos vol wGrad i)⁻¹
        (∑ j ∈ S_i,
          (vol j * sph2WeightF S_i pos vol wGrad i j *
            (φ j - φ i - inner ℝ (pos j - pos i) (sphGrad1 S_i pos vol φ wGrad i))) •
            sph2QuadVec (pos j - pos i)) := rfl

/-- Concrete six-particle asymmetric two-dimensional configuration (`Fin 6`, target particle `0`
with five neighbors) on which `sph2SecondDeriv` reproduces the exact Hessian $(2, 0, 0)^T$ of
$\varphi(x, y) = x^2$, whereas `sph2UnshiftedSecondDeriv` yields $(2, 0, -1)^T \ne (2, 0, 0)^T$. -/
theorem exists_asymmetric_stencil_sph2_erratum :
    ∃ (S_0 : Finset (Fin 6)) (pos : Fin 6 → EuclideanSpace ℝ (Fin 2)) (vol : Fin 6 → ℝ)
      (wGrad : Fin 6 → Fin 6 → EuclideanSpace ℝ (Fin 2)),
      Function.Injective pos ∧
      (∀ j, 0 < vol j) ∧
      IsUnit (sphGradCorrectionSum S_0 pos vol wGrad 0).det ∧
      IsUnit (sph2MomentMatrix S_0 pos vol wGrad 0).det ∧
      IsUnit (sph2UnshiftedMomentMatrix S_0 pos vol wGrad 0).det ∧
      sph2SecondDeriv S_0 pos vol (fun j ↦ pos j 0 ^ 2) wGrad 0 = WithLp.toLp 2 ![2, 0, 0] ∧
      sph2UnshiftedSecondDeriv S_0 pos vol (fun j ↦ pos j 0 ^ 2) wGrad 0 =
        WithLp.toLp 2 ![2, 0, -1] ∧
      sph2UnshiftedSecondDeriv S_0 pos vol (fun j ↦ pos j 0 ^ 2) wGrad 0 ≠
        WithLp.toLp 2 ![2, 0, 0] := by
  let S_0 : Finset (Fin 6) := Finset.univ
  let pos : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
    ![WithLp.toLp 2 ![(0 : ℝ), 0], WithLp.toLp 2 ![(-1 : ℝ), 0],
      WithLp.toLp 2 ![(1 : ℝ), 0], WithLp.toLp 2 ![(0 : ℝ), 1],
      WithLp.toLp 2 ![(0 : ℝ), -1], WithLp.toLp 2 ![(1 : ℝ), 1]]
  let vol : Fin 6 → ℝ := fun _ ↦ 1
  let wGrad : Fin 6 → Fin 6 → EuclideanSpace ℝ (Fin 2) := fun i j ↦ -(pos j - pos i)
  have hsum6 : ∀ f : Fin 6 → ℝ, (∑ j ∈ S_0, f j) = ∑ j : Fin 6, f j := fun _ ↦ rfl
  have hinj : Function.Injective pos := by
    intro a b hab
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hab
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hab
    fin_cases a <;> fin_cases b <;> simp [pos] at h0 h1 <;> (try rfl) <;> linarith
  have hvol : ∀ j, 0 < vol j := fun _ ↦ zero_lt_one
  have hC : sphGradCorrectionSum S_0 pos vol wGrad 0 = !![(-3 : ℝ), -1; -1, -3] := by
    ext I K
    rw [sphGradCorrectionSum_apply, hsum6, Fin.sum_univ_six]
    fin_cases I <;> fin_cases K <;> simp [pos, vol, wGrad]
    all_goals norm_num
  have hdetC : IsUnit (sphGradCorrectionSum S_0 pos vol wGrad 0).det := by
    rw [hC, Matrix.det_fin_two]; simp [isUnit_iff_ne_zero]; norm_num
  have hL : sphRenormMatrix S_0 pos vol wGrad 0 = !![(-3 / 8 : ℝ), 1 / 8; 1 / 8, -3 / 8] := by
    rw [sphRenormMatrix_def, hC]
    refine Matrix.inv_eq_right_inv ?_
    ext I K
    fin_cases I <;> fin_cases K <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hnorm : ∀ j : Fin 6, ‖pos j - pos 0‖ ^ 4 = ![(0 : ℝ), 1, 1, 1, 1, 4] j := by
    intro j
    have hsq : ‖pos j - pos 0‖ ^ 2 = ![(0 : ℝ), 1, 1, 1, 1, 2] j := by
      fin_cases j <;> (rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]; simp [pos]); norm_num
    calc ‖pos j - pos 0‖ ^ 4 = (‖pos j - pos 0‖ ^ 2) ^ 2 := by ring
      _ = ![(0 : ℝ), 1, 1, 1, 1, 4] j := by rw [hsq]; fin_cases j <;> simp; norm_num
  have hF : ∀ j : Fin 6,
      sph2WeightF S_0 pos vol wGrad 0 j = ![(0 : ℝ), 3 / 8, 3 / 8, 3 / 8, 3 / 8, 1 / 8] j := by
    intro j
    rw [sph2WeightF_def, hnorm j, PiLp.inner_apply, Fin.sum_univ_two,
      sphCorrectedGrad_apply, sphCorrectedGrad_apply, hL]
    fin_cases j <;> simp [pos, wGrad] <;> norm_num
  have hM : sph2MomentMatrix S_0 pos vol wGrad 0 =
      !![(13 / 16 : ℝ), 1 / 16, 1 / 16; 1 / 16, 13 / 16, 1 / 16; 1 / 16, 1 / 16, 1 / 16] := by
    ext a b
    rw [sph2MomentMatrix_apply, hsum6, Fin.sum_univ_six]
    simp only [hF, sph2MomentVec_apply, hsum6, Fin.sum_univ_six,
      PiLp.inner_apply, Fin.sum_univ_two, sphCorrectedGrad_apply, hL]
    fin_cases a <;> fin_cases b <;> simp [vol, pos, wGrad] <;> norm_num
  have hdetM : IsUnit (sph2MomentMatrix S_0 pos vol wGrad 0).det := by
    rw [hM, Matrix.det_fin_three]; simp [isUnit_iff_ne_zero]; norm_num
  have hMu : sph2UnshiftedMomentMatrix S_0 pos vol wGrad 0 =
      !![(7 / 8 : ℝ), 1 / 8, 1 / 8; 1 / 8, 7 / 8, 1 / 8; 1 / 8, 1 / 8, 1 / 8] := by
    ext a b
    rw [sph2UnshiftedMomentMatrix_apply, hsum6, Fin.sum_univ_six]
    simp only [hF]
    fin_cases a <;> fin_cases b <;> simp [vol, pos] <;> norm_num
  have hdetMu : IsUnit (sph2UnshiftedMomentMatrix S_0 pos vol wGrad 0).det := by
    rw [hMu, Matrix.det_fin_three]; simp [isUnit_iff_ne_zero]; norm_num
  have hexact :
      sph2SecondDeriv S_0 pos vol (fun j ↦ pos j 0 ^ 2) wGrad 0 = WithLp.toLp 2 ![2, 0, 0] := by
    simpa using sph2SecondDeriv_quadratic_exact S_0 pos vol wGrad 0 hdetC hdetM 0 0 0 1 0 0
  have hrhs :
      (∑ j ∈ S_0,
        (vol j * sph2WeightF S_0 pos vol wGrad 0 j *
          ((pos j 0 ^ 2 - pos 0 0 ^ 2) -
            inner ℝ (pos j - pos 0)
              (sphGrad1 S_0 pos vol (fun k ↦ pos k 0 ^ 2) wGrad 0))) •
          sph2QuadVec (pos j - pos 0)) =
      matMulEuclid (sph2UnshiftedMomentMatrix S_0 pos vol wGrad 0)
        (WithLp.toLp 2 ![1, 0, -1 / 2]) := by
    ext a
    rw [WithLp.ofLp_sum, Finset.sum_apply, hsum6, Fin.sum_univ_six, matMulEuclid_apply, hMu,
      Fin.sum_univ_three]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hF,
      PiLp.inner_apply, Fin.sum_univ_two, sphGrad1_apply, hsum6, Fin.sum_univ_six,
      sphCorrectedGrad_apply, hL]
    fin_cases a <;> simp [vol, pos, wGrad] <;> norm_num
  have hunshifted :
      sph2UnshiftedSecondDeriv S_0 pos vol (fun j ↦ pos j 0 ^ 2) wGrad 0 =
        WithLp.toLp 2 ![2, 0, -1] := by
    rw [sph2UnshiftedSecondDeriv_def, hrhs, ← matMulEuclid_mul,
      Matrix.nonsing_inv_mul _ hdetMu, matMulEuclid_one]
    ext a; fin_cases a <;> simp; norm_num
  have hne : WithLp.toLp 2 ![(2 : ℝ), 0, -1] ≠ WithLp.toLp 2 ![2, 0, 0] := by
    intro h; have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) h; simp at h2
  exact ⟨S_0, pos, vol, wGrad, hinj, hvol, hdetC, hdetM, hdetMu, hexact, hunshifted,
    hunshifted.symm ▸ hne⟩
end Papers.arxiv_2607_28872
end
