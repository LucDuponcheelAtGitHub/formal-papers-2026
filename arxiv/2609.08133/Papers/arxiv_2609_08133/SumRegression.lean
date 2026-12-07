module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Tahmasebi, Melanie Weber, "Sparse
   Data Augmentation for Optimization with Provable Guarantees", arXiv:2609.08133 (v2),
   https://arxiv.org/abs/2609.08133v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ReproducingKernel.InvariantKernel
public import Papers.arxiv_2609_08133.AugmentedRisk

import Mathlib.Analysis.Convex.Basic

/-!
# Permutation-Invariant Sum Regression with Factorized Gaussian Kernel Predictors

Formalization of the `S_6` coordinate-permutation sum regression setup, Euclidean distance and
Gaussian kernel invariance, unitary pullback action on the Gaussian reproducing kernel Hilbert
space, nonconvexity of the bilinearly factorized predictor and squared-loss empirical risk on
`[-3, 3]^{160} × [-3, 3]^{160}`, and identification of the permutation-averaged test risk with
`fullAugmentedRisk` for Behrooz Tahmasebi and Melanie Weber, *"Sparse Data Augmentation for
Optimization with Provable Guarantees"*, `arXiv:2609.08133v2` (2026), proved under standard Lean
axioms.

## Main declarations

* **Permutation-invariant target and Euclidean isometric action**: `permSumTarget`,
  `permSumTarget_def`, `permSumTarget_apply`, `permSumTarget_perm_invariant`,
  `permEuclidAction_norm_eq`, `permEuclidAction_dist_eq`.
* **Isotropic Gaussian scalar kernel and RKHS unitary action**: `gaussianScalarKernel`,
  `gaussianScalarKernel_def`, `gaussianScalarKernel_apply`, `gaussianScalarKernel_self`,
  `gaussianScalarKernel_perm_invariant`, `gaussianScalarKernel_eq_spectralMixture`,
  `posSemidef_gaussianScalarKernel`, `posSemidef_gaussianRealScalarKernelMatrix`,
  `gaussianRealScalarOfKernel_perm_invariant`, `scalarGaussianRKHS_unitaryPullback`.
* **Factorized kernel predictor, nonconvex empirical risk, and permutation test risk**:
  `factorizedKernelPredictor`, `factorizedKernelPredictor_def`, `factorizedKernelPredictor_apply`,
  `factorizedKernelPredictor_nonconvex`, `factorizedErmRisk_nonconvex`,
  `factorizedErmRisk_nonconvex_univ`, `permTestRisk`, `permTestRisk_def`, `permTestRisk_apply`,
  `permTestRisk_eq_fullAugmentedRisk`.
* **Multi-output Gaussian operator kernel and unitary pullback**:
  `posSemidef_gaussianPullbackKernel`, `gaussianPullbackKernel_perm_invariant`,
  `gaussianOfKernel_perm_invariant`, `gaussianRKHS_unitaryPullback`.

## Source correspondence

From `main.tex` (`arXiv:2609.08133v2`, Section 5):
* Coordinate-sum regression target `y(x) = ∑_{j=1}^6 x_j` and exact `S_6` permutation invariance
  (`main.tex:1084–1092`): `permSumTarget`, `permSumTarget_perm_invariant`.
* Isotropic Gaussian kernel `k_σ(x, z) = exp(-‖x - z‖_2^2 / (2 σ^2))`, preservation of Euclidean
  distance under coordinate permutations, and induced unitary pullback representation on the
  Gaussian RKHS (`main.tex:1098–1106`): `permEuclidAction_norm_eq`, `permEuclidAction_dist_eq`,
  `gaussianScalarKernel`, `gaussianScalarKernel_perm_invariant`, `posSemidef_gaussianScalarKernel`,
  `scalarGaussianRKHS_unitaryPullback`, `posSemidef_gaussianPullbackKernel`,
  `gaussianPullbackKernel_perm_invariant`, `gaussianRKHS_unitaryPullback`.
* Factorized Gaussian kernel model `f_{a,b}(x) = ∑_{r=1}^{160} a_r b_r k_σ(x, z_r)` with `σ = 5/4`
  and nonconvexity of the parameterized squared-loss empirical risk on
  `[-3, 3]^{160} × [-3, 3]^{160}` (`main.tex:1106–1119`): `factorizedKernelPredictor`,
  `factorizedKernelPredictor_nonconvex`, `factorizedErmRisk_nonconvex`,
  `factorizedErmRisk_nonconvex_univ`.
* Permutation-averaged squared test risk `R_test^G(a, b)` (`main.tex:1138–1149`):
  `permTestRisk`, `permTestRisk_eq_fullAugmentedRisk`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset InnerProductSpace Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2609_08133

/-! ### 1. Permutation-Invariant Target and Isometric Coordinate-Permutation Action -/

section PermTargetAndIsometry

/-- Permutation-invariant target function `x ↦ ∑ j : Fin 6, x j` on `EuclideanSpace ℝ (Fin 6)`. -/
def permSumTarget (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  ∑ j : Fin 6, x j

/-- Defining formula for `permSumTarget`. -/
theorem permSumTarget_def (x : EuclideanSpace ℝ (Fin 6)) :
    permSumTarget x = ∑ j : Fin 6, x j := by rfl

/-- Evaluation formula for `permSumTarget`. -/
@[simp, grind =]
theorem permSumTarget_apply (x : EuclideanSpace ℝ (Fin 6)) :
    permSumTarget x = ∑ j : Fin 6, x j := by rfl

/-- Coordinate-permutation invariance of `permSumTarget` under `RKHS.permEuclidAction 6`. -/
theorem permSumTarget_perm_invariant (g : Equiv.Perm (Fin 6))
    (x : EuclideanSpace ℝ (Fin 6)) :
    let _ : MulAction (Equiv.Perm (Fin 6)) (EuclideanSpace ℝ (Fin 6)) :=
      RKHS.permEuclidAction 6
    permSumTarget (g • x) = permSumTarget x := by
  dsimp only
  simp only [permSumTarget_apply, RKHS.permEuclidAction_smul_apply]
  exact Equiv.sum_comp g⁻¹ (fun j : Fin 6 ↦ x j)

/-- Coordinate permutations preserve the Euclidean norm on `EuclideanSpace ℝ (Fin 6)` under
`RKHS.permEuclidAction 6`. -/
theorem permEuclidAction_norm_eq (g : Equiv.Perm (Fin 6))
    (x : EuclideanSpace ℝ (Fin 6)) :
    let _ : MulAction (Equiv.Perm (Fin 6)) (EuclideanSpace ℝ (Fin 6)) :=
      RKHS.permEuclidAction 6
    ‖g • x‖ = ‖x‖ := by
  dsimp only
  let _ : MulAction (Equiv.Perm (Fin 6)) (EuclideanSpace ℝ (Fin 6)) :=
    RKHS.permEuclidAction 6
  rw [EuclideanSpace.norm_eq (g • x), EuclideanSpace.norm_eq x]
  congr 1
  simp only [RKHS.permEuclidAction_smul_apply]
  exact Equiv.sum_comp g⁻¹ (fun i : Fin 6 ↦ ‖x i‖ ^ 2)

/-- Coordinate permutations preserve Euclidean distance `‖g • x - g • z‖ = ‖x - z‖` on
`EuclideanSpace ℝ (Fin 6)` under `RKHS.permEuclidAction 6`. -/
theorem permEuclidAction_dist_eq (g : Equiv.Perm (Fin 6))
    (x z : EuclideanSpace ℝ (Fin 6)) :
    let _ : MulAction (Equiv.Perm (Fin 6)) (EuclideanSpace ℝ (Fin 6)) :=
      RKHS.permEuclidAction 6
    ‖g • x - g • z‖ = ‖x - z‖ := by
  dsimp only
  let _ : MulAction (Equiv.Perm (Fin 6)) (EuclideanSpace ℝ (Fin 6)) :=
    RKHS.permEuclidAction 6
  have hsub : g • x - g • z = g • (x - z) := by
    ext i
    simp [RKHS.permEuclidAction_smul_apply]
  rw [hsub]
  exact permEuclidAction_norm_eq g (x - z)

end PermTargetAndIsometry

/-! ### 2. Isotropic Gaussian Kernel and Unitary Pullback on the Gaussian RKHS -/

section GaussianKernelAndRKHS

/-- Isotropic Gaussian scalar kernel `k_σ(x, z) = exp (-‖x - z‖ ^ 2 / (2 * σ ^ 2))` on
`EuclideanSpace ℝ (Fin 6)`. -/
def gaussianScalarKernel (σ : ℝ) (x z : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  Real.exp (-‖x - z‖ ^ 2 / (2 * σ ^ 2))

/-- Defining formula for `gaussianScalarKernel`. -/
theorem gaussianScalarKernel_def (σ : ℝ) (x z : EuclideanSpace ℝ (Fin 6)) :
    gaussianScalarKernel σ x z = Real.exp (-‖x - z‖ ^ 2 / (2 * σ ^ 2)) := by rfl

/-- Evaluation formula for `gaussianScalarKernel`. -/
@[simp, grind =]
theorem gaussianScalarKernel_apply (σ : ℝ) (x z : EuclideanSpace ℝ (Fin 6)) :
    gaussianScalarKernel σ x z = Real.exp (-‖x - z‖ ^ 2 / (2 * σ ^ 2)) := by rfl

/-- Diagonal normalization `gaussianScalarKernel σ x x = 1`. -/
theorem gaussianScalarKernel_self (σ : ℝ) (x : EuclideanSpace ℝ (Fin 6)) :
    gaussianScalarKernel σ x x = 1 := by
  simp [gaussianScalarKernel_apply]

/-- Coordinate-permutation invariance of `gaussianScalarKernel σ` under
`RKHS.permEuclidAction 6`. -/
theorem gaussianScalarKernel_perm_invariant (σ : ℝ) (g : Equiv.Perm (Fin 6))
    (x z : EuclideanSpace ℝ (Fin 6)) :
    let _ : MulAction (Equiv.Perm (Fin 6)) (EuclideanSpace ℝ (Fin 6)) :=
      RKHS.permEuclidAction 6
    gaussianScalarKernel σ (g • x) (g • z) = gaussianScalarKernel σ x z := by
  dsimp only
  let _ : MulAction (Equiv.Perm (Fin 6)) (EuclideanSpace ℝ (Fin 6)) :=
    RKHS.permEuclidAction 6
  rw [gaussianScalarKernel_apply, gaussianScalarKernel_apply, permEuclidAction_dist_eq g x z]

/-- Identification of `gaussianScalarKernel σ x z` (`σ ≠ 0`) as a single-component isotropic
`RKHS.spectralMixtureScalarKernel` with precision matrix `(σ ^ 2)⁻¹ • 1` and frequency `0`. -/
theorem gaussianScalarKernel_eq_spectralMixture {σ : ℝ} (hσ : σ ≠ 0)
    (x z : EuclideanSpace ℝ (Fin 6)) :
    gaussianScalarKernel σ x z =
      RKHS.spectralMixtureScalarKernel 6 1 (fun _ ↦ 1)
        (fun _ ↦ (σ ^ 2)⁻¹ • (1 : Matrix (Fin 6) (Fin 6) ℝ)) (fun _ ↦ 0) x z := by
  rw [gaussianScalarKernel_apply, RKHS.spectralMixtureScalarKernel_apply, Fin.sum_univ_one]
  have hlin : Matrix.toEuclideanLin
      ((σ ^ 2)⁻¹ • (1 : Matrix (Fin 6) (Fin 6) ℝ)) (x - z) =
      (σ ^ 2)⁻¹ • (x - z) := by
    ext i
    simp
  rw [hlin, inner_smul_right, real_inner_self_eq_norm_sq, inner_zero_left, Real.cos_zero,
    one_mul, mul_one]
  congr 1
  field_simp [hσ]

private lemma posDef_inv_sq_smul_one {σ : ℝ} (hσ : σ ≠ 0) :
    ((σ ^ 2)⁻¹ • (1 : Matrix (Fin 6) (Fin 6) ℝ)).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by ext i j; simp [Matrix.one_apply, eq_comm], fun x hx ↦ ?_⟩
  have hquad : dotProduct (star x)
      (Matrix.mulVec ((σ ^ 2)⁻¹ • (1 : Matrix (Fin 6) (Fin 6) ℝ)) x) =
      (σ ^ 2)⁻¹ * ∑ i : Fin 6, x i ^ 2 := by
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct, Pi.star_apply, star_trivial,
      Pi.smul_apply, smul_eq_mul, sq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hquad]
  have hsum_pos : 0 < ∑ i : Fin 6, x i ^ 2 := by
    obtain ⟨i, hi⟩ : ∃ i : Fin 6, x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    exact Finset.sum_pos' (fun j _ ↦ sq_nonneg (x j))
      ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
  exact mul_pos (inv_pos.2 (sq_pos_of_ne_zero hσ)) hsum_pos

/-- Positive semidefiniteness of `Matrix.of (gaussianScalarKernel σ)` on `EuclideanSpace ℝ (Fin 6)`
for any `σ ≠ 0`. -/
theorem posSemidef_gaussianScalarKernel {σ : ℝ} (hσ : σ ≠ 0) :
    (Matrix.of (gaussianScalarKernel σ)).PosSemidef := by
  have hfun : gaussianScalarKernel σ =
      RKHS.spectralMixtureScalarKernel 6 1 (fun _ ↦ 1)
        (fun _ ↦ (σ ^ 2)⁻¹ • (1 : Matrix (Fin 6) (Fin 6) ℝ)) (fun _ ↦ 0) := by
    ext x z
    exact gaussianScalarKernel_eq_spectralMixture hσ x z
  rw [hfun]
  exact RKHS.posSemidef_spectralMixtureScalarKernel (fun _ ↦ zero_le_one)
    (fun _ ↦ posDef_inv_sq_smul_one hσ)

/-- Positive semidefiniteness of the scalar operator-valued reproducing kernel matrix
`RKHS.realScalarKernelMatrix (gaussianScalarKernel σ)` for any `σ ≠ 0`. -/
theorem posSemidef_gaussianRealScalarKernelMatrix {σ : ℝ} (hσ : σ ≠ 0) :
    (RKHS.realScalarKernelMatrix (gaussianScalarKernel σ)).PosSemidef :=
  (RKHS.posSemidef_realScalarKernelMatrix_iff (gaussianScalarKernel σ)).2
    (posSemidef_gaussianScalarKernel hσ)

/-- Reproducing-kernel invariance of `RKHS.OfKernel (RKHS.realScalarKernelMatrix
(gaussianScalarKernel σ))` under `RKHS.permEuclidAction 6` (`σ ≠ 0`). -/
theorem gaussianRealScalarOfKernel_perm_invariant {σ : ℝ} (hσ : σ ≠ 0) :
    let _ : MulAction (Equiv.Perm (Fin 6)) (EuclideanSpace ℝ (Fin 6)) :=
      RKHS.permEuclidAction 6
    let K := RKHS.realScalarKernelMatrix (gaussianScalarKernel σ)
    let _ : Fact K.PosSemidef := ⟨posSemidef_gaussianRealScalarKernelMatrix hσ⟩
    ∀ (g : Equiv.Perm (Fin 6)) (x z : EuclideanSpace ℝ (Fin 6)),
      RKHS.kernel (RKHS.OfKernel K) (g • x) (g • z) = RKHS.kernel (RKHS.OfKernel K) x z := by
  dsimp only
  let _ : MulAction (Equiv.Perm (Fin 6)) (EuclideanSpace ℝ (Fin 6)) :=
    RKHS.permEuclidAction 6
  let K := RKHS.realScalarKernelMatrix (gaussianScalarKernel σ)
  let _ : Fact K.PosSemidef := ⟨posSemidef_gaussianRealScalarKernelMatrix hσ⟩
  intro g x z
  rw [RKHS.OfKernel.kernel_ofKernel]
  simp only [RKHS.realScalarKernelMatrix_apply, gaussianScalarKernel_perm_invariant σ g x z]

/-- Coordinate permutations act unitarily by pullback `(U g h) x = h (g⁻¹ • x)` on the scalar
Gaussian RKHS `RKHS.OfKernel (RKHS.realScalarKernelMatrix (gaussianScalarKernel σ))` (`σ ≠ 0`). -/
theorem scalarGaussianRKHS_unitaryPullback {σ : ℝ} (hσ : σ ≠ 0) :
    let _ : MulAction (Equiv.Perm (Fin 6)) (EuclideanSpace ℝ (Fin 6)) :=
      RKHS.permEuclidAction 6
    let K := RKHS.realScalarKernelMatrix (gaussianScalarKernel σ)
    let _ : Fact K.PosSemidef := ⟨posSemidef_gaussianRealScalarKernelMatrix hσ⟩
    let H := RKHS.OfKernel K
    let U : Representation ℝ (Equiv.Perm (Fin 6)) H :=
      RKHS.unitaryPullback H (gaussianRealScalarOfKernel_perm_invariant hσ)
    (∀ (g : Equiv.Perm (Fin 6)) (x z : EuclideanSpace ℝ (Fin 6)), K (g • x) (g • z) = K x z) ∧
      (∀ (g : Equiv.Perm (Fin 6)) (h₁ h₂ : H), ⟪U g h₁, U g h₂⟫_ℝ = ⟪h₁, h₂⟫_ℝ) ∧
      (∀ (g : Equiv.Perm (Fin 6)) (h : H), ‖U g h‖ = ‖h‖) ∧
      (∀ (g : Equiv.Perm (Fin 6)) (h : H) (x : EuclideanSpace ℝ (Fin 6)),
        U g h x = h (g⁻¹ • x)) := by
  dsimp only
  let _ : MulAction (Equiv.Perm (Fin 6)) (EuclideanSpace ℝ (Fin 6)) :=
    RKHS.permEuclidAction 6
  let K := RKHS.realScalarKernelMatrix (gaussianScalarKernel σ)
  let _ : Fact K.PosSemidef := ⟨posSemidef_gaussianRealScalarKernelMatrix hσ⟩
  refine ⟨fun g x z ↦ ?_, fun g h₁ h₂ ↦ RKHS.unitaryPullback_isUnitary g h₁ h₂,
    fun g h ↦ RKHS.unitaryPullback_norm g h,
    fun g h x ↦ RKHS.unitaryPullback_apply g h x⟩
  simp only [RKHS.realScalarKernelMatrix_apply, gaussianScalarKernel_perm_invariant σ g x z]

/-- Positive semidefiniteness of the isotropic Gaussian `RKHS.spectralMixtureKernelMatrix`
on `EuclideanSpace ℝ (Fin 6)` for any `p : ℕ` and `σ ≠ 0`. -/
theorem posSemidef_gaussianPullbackKernel (p : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    (RKHS.spectralMixtureKernelMatrix p 6 (fun _ ↦ 1) (fun _ _ ↦ 1)
      (fun _ _ ↦ (σ ^ 2)⁻¹ • (1 : Matrix (Fin 6) (Fin 6) ℝ)) (fun _ _ ↦ 0)).PosSemidef :=
  RKHS.spectralMixtureKernelMatrix_posSemidef (fun _ _ ↦ zero_le_one)
    (fun _ _ ↦ posDef_inv_sq_smul_one hσ)

/-- Coordinate-permutation invariance of the isotropic Gaussian `RKHS.spectralMixtureKernelMatrix`
on `EuclideanSpace ℝ (Fin 6)` under `RKHS.permEuclidAction 6`. -/
theorem gaussianPullbackKernel_perm_invariant (p : ℕ) (σ : ℝ)
    (g : Equiv.Perm (Fin 6)) (x z : EuclideanSpace ℝ (Fin 6)) :
    let _ : MulAction (Equiv.Perm (Fin 6)) (EuclideanSpace ℝ (Fin 6)) :=
      RKHS.permEuclidAction 6
    RKHS.spectralMixtureKernelMatrix p 6 (fun _ ↦ 1) (fun _ _ ↦ 1)
      (fun _ _ ↦ (σ ^ 2)⁻¹ • (1 : Matrix (Fin 6) (Fin 6) ℝ)) (fun _ _ ↦ 0) (g • x) (g • z) =
    RKHS.spectralMixtureKernelMatrix p 6 (fun _ ↦ 1) (fun _ _ ↦ 1)
      (fun _ _ ↦ (σ ^ 2)⁻¹ • (1 : Matrix (Fin 6) (Fin 6) ℝ)) (fun _ _ ↦ 0) x z := by
  dsimp only
  let _ : MulAction (Equiv.Perm (Fin 6)) (EuclideanSpace ℝ (Fin 6)) :=
    RKHS.permEuclidAction 6
  ext v r
  simp only [RKHS.spectralMixtureKernelMatrix_apply, RKHS.spectralMixtureScalarKernel_apply,
    Fin.sum_univ_one]
  have hquad : ∀ u : EuclideanSpace ℝ (Fin 6),
      ⟪u, Matrix.toEuclideanLin ((σ ^ 2)⁻¹ • (1 : Matrix (Fin 6) (Fin 6) ℝ)) u⟫_ℝ =
        (σ ^ 2)⁻¹ * ‖u‖ ^ 2 := by
    intro u
    have hlin : Matrix.toEuclideanLin
        ((σ ^ 2)⁻¹ • (1 : Matrix (Fin 6) (Fin 6) ℝ)) u = (σ ^ 2)⁻¹ • u := by
      ext i
      simp
    rw [hlin, inner_smul_right, real_inner_self_eq_norm_sq]
  rw [hquad (g • x - g • z), hquad (x - z), permEuclidAction_dist_eq g x z,
    inner_zero_left, inner_zero_left]

/-- Reproducing-kernel invariance of `RKHS.OfKernel K` for the isotropic Gaussian operator kernel
`K` under `RKHS.permEuclidAction 6` (`σ ≠ 0`). -/
theorem gaussianOfKernel_perm_invariant (p : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    let _ : MulAction (Equiv.Perm (Fin 6)) (EuclideanSpace ℝ (Fin 6)) :=
      RKHS.permEuclidAction 6
    let K := RKHS.spectralMixtureKernelMatrix p 6 (fun _ ↦ 1) (fun _ _ ↦ 1)
      (fun _ _ ↦ (σ ^ 2)⁻¹ • (1 : Matrix (Fin 6) (Fin 6) ℝ)) (fun _ _ ↦ 0)
    let _ : Fact K.PosSemidef := ⟨posSemidef_gaussianPullbackKernel p hσ⟩
    ∀ (g : Equiv.Perm (Fin 6)) (x z : EuclideanSpace ℝ (Fin 6)),
      RKHS.kernel (RKHS.OfKernel K) (g • x) (g • z) = RKHS.kernel (RKHS.OfKernel K) x z := by
  dsimp only
  let _ : MulAction (Equiv.Perm (Fin 6)) (EuclideanSpace ℝ (Fin 6)) :=
    RKHS.permEuclidAction 6
  let K := RKHS.spectralMixtureKernelMatrix p 6 (fun _ ↦ 1) (fun _ _ ↦ 1)
    (fun _ _ ↦ (σ ^ 2)⁻¹ • (1 : Matrix (Fin 6) (Fin 6) ℝ)) (fun _ _ ↦ 0)
  let _ : Fact K.PosSemidef := ⟨posSemidef_gaussianPullbackKernel p hσ⟩
  intro g x z
  rw [RKHS.OfKernel.kernel_ofKernel]
  exact gaussianPullbackKernel_perm_invariant p σ g x z

/-- Unconditional permutation invariance, unit diagonal bound `√‖K x x‖ ≤ 1`, and unitary pullback
representation `(U g h) x = h (g⁻¹ • x)` of `Equiv.Perm (Fin 6)` on `H = RKHS.OfKernel K` for the
`p`-dimensional isotropic Gaussian operator kernel `K` (`σ ≠ 0`). -/
theorem gaussianRKHS_unitaryPullback (p : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    let _ : MulAction (Equiv.Perm (Fin 6)) (EuclideanSpace ℝ (Fin 6)) :=
      RKHS.permEuclidAction 6
    let K := RKHS.spectralMixtureKernelMatrix p 6 (fun _ ↦ 1) (fun _ _ ↦ 1)
      (fun _ _ ↦ (σ ^ 2)⁻¹ • (1 : Matrix (Fin 6) (Fin 6) ℝ)) (fun _ _ ↦ 0)
    let _ : Fact K.PosSemidef := ⟨posSemidef_gaussianPullbackKernel p hσ⟩
    let H := RKHS.OfKernel K
    let U : Representation ℝ (Equiv.Perm (Fin 6)) H :=
      RKHS.unitaryPullback H (gaussianOfKernel_perm_invariant p hσ)
    (∀ (g : Equiv.Perm (Fin 6)) (x z : EuclideanSpace ℝ (Fin 6)), K (g • x) (g • z) = K x z) ∧
      (∀ x : EuclideanSpace ℝ (Fin 6), √‖K x x‖ ≤ 1) ∧
      (∀ (g : Equiv.Perm (Fin 6)) (h₁ h₂ : H), ⟪U g h₁, U g h₂⟫_ℝ = ⟪h₁, h₂⟫_ℝ) ∧
      (∀ (g : Equiv.Perm (Fin 6)) (h : H), ‖U g h‖ = ‖h‖) ∧
      (∀ (g : Equiv.Perm (Fin 6)) (h : H) (x : EuclideanSpace ℝ (Fin 6)),
        U g h x = h (g⁻¹ • x)) := by
  dsimp only
  let _ : MulAction (Equiv.Perm (Fin 6)) (EuclideanSpace ℝ (Fin 6)) :=
    RKHS.permEuclidAction 6
  let K := RKHS.spectralMixtureKernelMatrix p 6 (fun _ ↦ 1) (fun _ _ ↦ 1)
    (fun _ _ ↦ (σ ^ 2)⁻¹ • (1 : Matrix (Fin 6) (Fin 6) ℝ)) (fun _ _ ↦ 0)
  let _ : Fact K.PosSemidef := ⟨posSemidef_gaussianPullbackKernel p hσ⟩
  refine ⟨gaussianPullbackKernel_perm_invariant p σ, fun x ↦ ?_,
    fun g h₁ h₂ ↦ RKHS.unitaryPullback_isUnitary g h₁ h₂,
    fun g h ↦ RKHS.unitaryPullback_norm g h,
    fun g h x ↦ RKHS.unitaryPullback_apply g h x⟩
  have h1 : ‖K x x‖ ≤ 1 :=
    RKHS.norm_spectralMixtureKernelMatrix_diag_le_one (fun _ ↦ Finset.sum_singleton 1 0) x
  calc √‖K x x‖ ≤ √1 := Real.sqrt_le_sqrt h1
    _ = 1 := Real.sqrt_one

end GaussianKernelAndRKHS

/-! ### 3. Factorized Kernel Predictor, Nonconvex Risk, and Permutation Test Risk -/

section PredictorAndRisks

/-- Factorized kernel predictor `f_{a,b}(x) = ∑ r : Fin m_c, a r * b r * k_σ(x, z r)` with
landmarks `z : Fin m_c → EuclideanSpace ℝ (Fin 6)`. -/
def factorizedKernelPredictor (m_c : ℕ) (σ : ℝ)
    (z : Fin m_c → EuclideanSpace ℝ (Fin 6)) (a b : Fin m_c → ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  ∑ r : Fin m_c, a r * b r * gaussianScalarKernel σ x (z r)

/-- Defining formula for `factorizedKernelPredictor`. -/
theorem factorizedKernelPredictor_def (m_c : ℕ) (σ : ℝ)
    (z : Fin m_c → EuclideanSpace ℝ (Fin 6)) (a b : Fin m_c → ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) :
    factorizedKernelPredictor m_c σ z a b x =
      ∑ r : Fin m_c, a r * b r * gaussianScalarKernel σ x (z r) := by rfl

/-- Evaluation formula for `factorizedKernelPredictor`. -/
@[simp, grind =]
theorem factorizedKernelPredictor_apply (m_c : ℕ) (σ : ℝ)
    (z : Fin m_c → EuclideanSpace ℝ (Fin 6)) (a b : Fin m_c → ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) :
    factorizedKernelPredictor m_c σ z a b x =
      ∑ r : Fin m_c, a r * b r * gaussianScalarKernel σ x (z r) := by rfl

private def firstBasis160 : Fin 160 → ℝ :=
  fun r ↦ if r = 0 then 1 else 0

private lemma factorizedKernelPredictor_smul_firstBasis160
    (σ : ℝ) (z : Fin 160 → EuclideanSpace ℝ (Fin 6)) (α β : ℝ)
    (x : EuclideanSpace ℝ (Fin 6)) :
    factorizedKernelPredictor 160 σ z (α • firstBasis160) (β • firstBasis160) x =
      (α * β) * gaussianScalarKernel σ x (z 0) := by
  rw [factorizedKernelPredictor_apply, Finset.sum_eq_single 0]
  · simp [firstBasis160]
  · intro r _ hr
    simp [firstBasis160, hr]
  · intro h0
    exact absurd (Finset.mem_univ 0) h0

private lemma smul_firstBasis160_mem_Icc {α : ℝ} (h1 : -3 ≤ α) (h2 : α ≤ 3) :
    α • firstBasis160 ∈ Set.Icc (-3 : Fin 160 → ℝ) 3 := by
  refine ⟨fun r ↦ ?_, fun r ↦ ?_⟩
  · simp only [Pi.neg_apply, Pi.ofNat_apply, Pi.smul_apply, firstBasis160, smul_eq_mul]
    split_ifs <;> linarith
  · simp only [Pi.ofNat_apply, Pi.smul_apply, firstBasis160, smul_eq_mul]
    split_ifs <;> linarith

/-- Nonconvexity of the factorized kernel predictor `(a, b) ↦ f_{a,b}(x)` on
`(Fin 160 → ℝ) × (Fin 160 → ℝ)` with `σ = 5 / 4`, for any landmarks `z` and input `x`. -/
theorem factorizedKernelPredictor_nonconvex
    (z : Fin 160 → EuclideanSpace ℝ (Fin 6)) (x : EuclideanSpace ℝ (Fin 6)) :
    ¬ ConvexOn ℝ Set.univ
      (fun ab : (Fin 160 → ℝ) × (Fin 160 → ℝ) ↦
        factorizedKernelPredictor 160 (5 / 4) z ab.1 ab.2 x) := by
  intro hconv
  let u : (Fin 160 → ℝ) × (Fin 160 → ℝ) := ((1 : ℝ) • firstBasis160, (-1 : ℝ) • firstBasis160)
  let v : (Fin 160 → ℝ) × (Fin 160 → ℝ) := ((-1 : ℝ) • firstBasis160, (1 : ℝ) • firstBasis160)
  have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v =
      ((0 : ℝ) • firstBasis160, (0 : ℝ) • firstBasis160) := by
    ext r <;> simp [u, v]
  have hineq := hconv.2 (Set.mem_univ u) (Set.mem_univ v)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  rw [hmid] at hineq
  simp only [smul_eq_mul, u, v, factorizedKernelPredictor_smul_firstBasis160] at hineq
  have hk_pos : 0 < gaussianScalarKernel (5 / 4) x (z 0) := Real.exp_pos _
  linarith

/-- Nonconvexity of the parameterized squared-loss empirical risk on the projected box domain
`[-3, 3]^{160} × [-3, 3]^{160}` for any nonempty dataset `0 < n`, centers `z`, training inputs
`x_train`, and targets `y`. -/
theorem factorizedErmRisk_nonconvex
    {n : ℕ} (hn : 0 < n)
    (z : Fin 160 → EuclideanSpace ℝ (Fin 6))
    (x_train : Fin n → EuclideanSpace ℝ (Fin 6))
    (y : Fin n → ℝ) :
    ¬ ConvexOn ℝ (Set.Icc (-3 : Fin 160 → ℝ) 3 ×ˢ Set.Icc (-3 : Fin 160 → ℝ) 3)
      (fun ab : (Fin 160 → ℝ) × (Fin 160 → ℝ) ↦
        ermRisk n
          (fun i x (pq : (Fin 160 → ℝ) × (Fin 160 → ℝ)) ↦
            (1 / 2 : ℝ) * (factorizedKernelPredictor 160 (5 / 4) z pq.1 pq.2 x - y i) ^ 2)
          x_train ab) := by
  intro hconv
  set R : (Fin 160 → ℝ) × (Fin 160 → ℝ) → ℝ := fun ab ↦
    ermRisk n
      (fun i x (pq : (Fin 160 → ℝ) × (Fin 160 → ℝ)) ↦
        (1 / 2 : ℝ) * (factorizedKernelPredictor 160 (5 / 4) z pq.1 pq.2 x - y i) ^ 2)
      x_train ab
  set c : Fin n → ℝ := fun i ↦ gaussianScalarKernel (5 / 4) (x_train i) (z 0)
  set A : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, c i ^ 2
  set B : ℝ := (n : ℝ)⁻¹ * ∑ i : Fin n, c i * y i
  set C₀ : ℝ := (n : ℝ)⁻¹ * ((1 / 2 : ℝ) * ∑ i : Fin n, y i ^ 2)
  have hA_pos : 0 < A := by
    have hn_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hn)
    have hc0 : 0 < c ⟨0, hn⟩ := Real.exp_pos _
    have hsum : 0 < ∑ i : Fin n, c i ^ 2 :=
      Finset.sum_pos' (fun i _ ↦ sq_nonneg (c i)) ⟨⟨0, hn⟩, Finset.mem_univ _, sq_pos_of_pos hc0⟩
    exact mul_pos hn_pos hsum
  have hR_eval : ∀ α β : ℝ,
      R (α • firstBasis160, β • firstBasis160) =
        C₀ - (α * β) * B + (1 / 2 : ℝ) * (α * β) ^ 2 * A := by
    intro α β
    simp only [R, ermRisk_apply, factorizedKernelPredictor_smul_firstBasis160]
    have hterm : ∀ i : Fin n,
        (1 / 2 : ℝ) * ((α * β) * gaussianScalarKernel (5 / 4) (x_train i) (z 0) - y i) ^ 2 =
          (1 / 2 : ℝ) * y i ^ 2 - (α * β) * (c i * y i) +
            (1 / 2 : ℝ) * (α * β) ^ 2 * c i ^ 2 := fun _ ↦ by
      dsimp only [c]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    dsimp only [A, B, C₀]
    ring
  rcases lt_trichotomy B 0 with hB_neg | hB_zero | hB_pos
  · set δ : ℝ := min 1 (-B / A)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos (neg_pos.2 hB_neg) hA_pos)
    have hδ_le1 : δ ≤ 1 := min_le_left 1 (-B / A)
    have hδA : δ * A ≤ -B := (le_div_iff₀ hA_pos).1 (min_le_right 1 (-B / A))
    let u : (Fin 160 → ℝ) × (Fin 160 → ℝ) := (δ • firstBasis160, (-1 : ℝ) • firstBasis160)
    let v : (Fin 160 → ℝ) × (Fin 160 → ℝ) := ((-δ) • firstBasis160, (1 : ℝ) • firstBasis160)
    have hu : u ∈ Set.Icc (-3 : Fin 160 → ℝ) 3 ×ˢ Set.Icc (-3 : Fin 160 → ℝ) 3 :=
      ⟨smul_firstBasis160_mem_Icc (by linarith) (by linarith),
        smul_firstBasis160_mem_Icc (by norm_num) (by norm_num)⟩
    have hv : v ∈ Set.Icc (-3 : Fin 160 → ℝ) 3 ×ˢ Set.Icc (-3 : Fin 160 → ℝ) 3 :=
      ⟨smul_firstBasis160_mem_Icc (by linarith) (by linarith),
        smul_firstBasis160_mem_Icc (by norm_num) (by norm_num)⟩
    have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v =
        ((0 : ℝ) • firstBasis160, (0 : ℝ) • firstBasis160) := by
      ext r <;> simp [u, v]
    have hineq := hconv.2 hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    rw [hmid] at hineq
    change R ((0 : ℝ) • firstBasis160, (0 : ℝ) • firstBasis160) ≤
      (1 / 2 : ℝ) * R u + (1 / 2 : ℝ) * R v at hineq
    rw [hR_eval 0 0, hR_eval δ (-1), hR_eval (-δ) 1] at hineq
    nlinarith
  · let u : (Fin 160 → ℝ) × (Fin 160 → ℝ) := ((1 : ℝ) • firstBasis160, (0 : ℝ) • firstBasis160)
    let v : (Fin 160 → ℝ) × (Fin 160 → ℝ) := ((0 : ℝ) • firstBasis160, (1 : ℝ) • firstBasis160)
    have hu : u ∈ Set.Icc (-3 : Fin 160 → ℝ) 3 ×ˢ Set.Icc (-3 : Fin 160 → ℝ) 3 :=
      ⟨smul_firstBasis160_mem_Icc (by norm_num) (by norm_num),
        smul_firstBasis160_mem_Icc (by norm_num) (by norm_num)⟩
    have hv : v ∈ Set.Icc (-3 : Fin 160 → ℝ) 3 ×ˢ Set.Icc (-3 : Fin 160 → ℝ) 3 :=
      ⟨smul_firstBasis160_mem_Icc (by norm_num) (by norm_num),
        smul_firstBasis160_mem_Icc (by norm_num) (by norm_num)⟩
    have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v =
        ((1 / 2 : ℝ) • firstBasis160, (1 / 2 : ℝ) • firstBasis160) := by
      ext r <;> simp [u, v]
    have hineq := hconv.2 hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    rw [hmid] at hineq
    change R ((1 / 2 : ℝ) • firstBasis160, (1 / 2 : ℝ) • firstBasis160) ≤
      (1 / 2 : ℝ) * R u + (1 / 2 : ℝ) * R v at hineq
    rw [hR_eval (1 / 2) (1 / 2), hR_eval 1 0, hR_eval 0 1, hB_zero] at hineq
    linarith
  · set δ : ℝ := min 1 (B / A)
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hB_pos hA_pos)
    have hδ_le1 : δ ≤ 1 := min_le_left 1 (B / A)
    have hδA : δ * A ≤ B := (le_div_iff₀ hA_pos).1 (min_le_right 1 (B / A))
    let u : (Fin 160 → ℝ) × (Fin 160 → ℝ) := (δ • firstBasis160, (1 : ℝ) • firstBasis160)
    let v : (Fin 160 → ℝ) × (Fin 160 → ℝ) := ((-δ) • firstBasis160, (-1 : ℝ) • firstBasis160)
    have hu : u ∈ Set.Icc (-3 : Fin 160 → ℝ) 3 ×ˢ Set.Icc (-3 : Fin 160 → ℝ) 3 :=
      ⟨smul_firstBasis160_mem_Icc (by linarith) (by linarith),
        smul_firstBasis160_mem_Icc (by norm_num) (by norm_num)⟩
    have hv : v ∈ Set.Icc (-3 : Fin 160 → ℝ) 3 ×ˢ Set.Icc (-3 : Fin 160 → ℝ) 3 :=
      ⟨smul_firstBasis160_mem_Icc (by linarith) (by linarith),
        smul_firstBasis160_mem_Icc (by norm_num) (by norm_num)⟩
    have hmid : (1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v =
        ((0 : ℝ) • firstBasis160, (0 : ℝ) • firstBasis160) := by
      ext r <;> simp [u, v]
    have hineq := hconv.2 hu hv (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
    rw [hmid] at hineq
    change R ((0 : ℝ) • firstBasis160, (0 : ℝ) • firstBasis160) ≤
      (1 / 2 : ℝ) * R u + (1 / 2 : ℝ) * R v at hineq
    rw [hR_eval 0 0, hR_eval δ 1, hR_eval (-δ) (-1)] at hineq
    nlinarith

/-- Nonconvexity of the parameterized squared-loss empirical risk on the full parameter space
`Set.univ` for any nonempty dataset `0 < n`, centers `z`, training inputs `x_train`, and targets
`y`. -/
theorem factorizedErmRisk_nonconvex_univ
    {n : ℕ} (hn : 0 < n)
    (z : Fin 160 → EuclideanSpace ℝ (Fin 6))
    (x_train : Fin n → EuclideanSpace ℝ (Fin 6))
    (y : Fin n → ℝ) :
    ¬ ConvexOn ℝ Set.univ
      (fun ab : (Fin 160 → ℝ) × (Fin 160 → ℝ) ↦
        ermRisk n
          (fun i x (pq : (Fin 160 → ℝ) × (Fin 160 → ℝ)) ↦
            (1 / 2 : ℝ) * (factorizedKernelPredictor 160 (5 / 4) z pq.1 pq.2 x - y i) ^ 2)
          x_train ab) := by
  intro hconv
  exact factorizedErmRisk_nonconvex hn z x_train y
    (hconv.subset (Set.subset_univ _)
      ((convex_Icc (-3 : Fin 160 → ℝ) 3).prod (convex_Icc (-3 : Fin 160 → ℝ) 3)))

/-- Group-averaged squared test risk `R_test^G(a, b)` for `S_6` permutation-invariant sum
regression with factorized Gaussian kernel predictor. -/
def permTestRisk (n_test : ℕ) (σ : ℝ) (m_c : ℕ)
    (z : Fin m_c → EuclideanSpace ℝ (Fin 6))
    (x_test : Fin n_test → EuclideanSpace ℝ (Fin 6))
    (y_test : Fin n_test → ℝ)
    (a b : Fin m_c → ℝ) : ℝ :=
  let _ : MulAction (Equiv.Perm (Fin 6)) (EuclideanSpace ℝ (Fin 6)) :=
    RKHS.permEuclidAction 6
  (n_test : ℝ)⁻¹ * (Fintype.card (Equiv.Perm (Fin 6)) : ℝ)⁻¹ *
    ∑ i : Fin n_test, ∑ g : Equiv.Perm (Fin 6),
      (1 / 2 : ℝ) * (factorizedKernelPredictor m_c σ z a b (g • x_test i) - y_test i) ^ 2

/-- Defining formula for `permTestRisk`. -/
theorem permTestRisk_def (n_test : ℕ) (σ : ℝ) (m_c : ℕ)
    (z : Fin m_c → EuclideanSpace ℝ (Fin 6))
    (x_test : Fin n_test → EuclideanSpace ℝ (Fin 6))
    (y_test : Fin n_test → ℝ)
    (a b : Fin m_c → ℝ) :
    permTestRisk n_test σ m_c z x_test y_test a b =
      let _ : MulAction (Equiv.Perm (Fin 6)) (EuclideanSpace ℝ (Fin 6)) :=
        RKHS.permEuclidAction 6
      (n_test : ℝ)⁻¹ * (Fintype.card (Equiv.Perm (Fin 6)) : ℝ)⁻¹ *
        ∑ i : Fin n_test, ∑ g : Equiv.Perm (Fin 6),
          (1 / 2 : ℝ) * (factorizedKernelPredictor m_c σ z a b (g • x_test i) - y_test i) ^ 2 := by
  rfl

/-- Evaluation formula for `permTestRisk`. -/
@[simp, grind =]
theorem permTestRisk_apply (n_test : ℕ) (σ : ℝ) (m_c : ℕ)
    (z : Fin m_c → EuclideanSpace ℝ (Fin 6))
    (x_test : Fin n_test → EuclideanSpace ℝ (Fin 6))
    (y_test : Fin n_test → ℝ)
    (a b : Fin m_c → ℝ) :
    permTestRisk n_test σ m_c z x_test y_test a b =
      let _ : MulAction (Equiv.Perm (Fin 6)) (EuclideanSpace ℝ (Fin 6)) :=
        RKHS.permEuclidAction 6
      (n_test : ℝ)⁻¹ * (Fintype.card (Equiv.Perm (Fin 6)) : ℝ)⁻¹ *
        ∑ i : Fin n_test, ∑ g : Equiv.Perm (Fin 6),
          (1 / 2 : ℝ) * (factorizedKernelPredictor m_c σ z a b (g • x_test i) - y_test i) ^ 2 := by
  rfl

/-- Identification of `permTestRisk` with `fullAugmentedRisk` for the group `Equiv.Perm (Fin 6)`
acting via `RKHS.permEuclidAction 6`. -/
theorem permTestRisk_eq_fullAugmentedRisk
    (n_test : ℕ) (σ : ℝ) (m_c : ℕ)
    (z : Fin m_c → EuclideanSpace ℝ (Fin 6))
    (x_test : Fin n_test → EuclideanSpace ℝ (Fin 6))
    (y_test : Fin n_test → ℝ)
    (a b : Fin m_c → ℝ) :
    let _ : MulAction (Equiv.Perm (Fin 6)) (EuclideanSpace ℝ (Fin 6)) :=
      RKHS.permEuclidAction 6
    permTestRisk n_test σ m_c z x_test y_test a b =
      fullAugmentedRisk (G := Equiv.Perm (Fin 6)) n_test
        (fun i x (ab : (Fin m_c → ℝ) × (Fin m_c → ℝ)) ↦
          (1 / 2 : ℝ) * (factorizedKernelPredictor m_c σ z ab.1 ab.2 x - y_test i) ^ 2)
        x_test (a, b) := by rfl

end PredictorAndRisks

end Papers.arxiv_2609_08133

end
