module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raul Jimenez, Svitlana Mayboroda, Pavlos
   Protopapas, Leonid Sarieddine, David N. Spergel, Pedro Tarancón-Álvarez, "Physics-Informed
   Neural Embeddings of PDE Solution Families", arXiv:2607.06348 (v1),
   https://arxiv.org/abs/2607.06348v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Matrix.Eigenvalues.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Latent Space Reparameterizations, PCA Invariance, and Fourier Shell Weights

This module formalizes the finite-dimensional latent space algebra, orthogonal invariance,
discrete Fourier shell decomposition, and wave-equation Fourier mode orthogonality from
`arXiv:2607.06348v1` (`paper_NCA.tex`).

## Main declarations

- Hard-enforcement spatial/temporal boundary weights and multihead ansatzes:
  `hardBoundaryWeight`, `firstOrderTimeFactor`, `secondOrderTimeFactor`,
  `multiheadAnsatz`, `waveMultiheadAnsatz`, `hasDerivAt_waveMultiheadAnsatz_zero`.
- Linear-head identifiability, centered latent vectors, sample covariance, orthogonal invariance
  of sorted eigenvalues, and head orthogonalization penalty:
  `latent_eq_inv_mulVec_of_mulVec_eq`, `sampleMean`, `centeredLatent`, `sampleCovariance`,
  `charpoly_conj_orthogonal`, `eigenvalues₀_conj_orthogonal`, `headOrthPenalty`.
- Discrete Fourier shell decomposition, shelled covariance `C^(Q)`, shell power `P(Q)`,
  and spectral weights `ρ_n(Q)`:
  `fourierBasis`, `invFourierBasis`, `riemannDFT`, `riemannDFT_neg_eq_star`,
  `riemannDFT_shell_inversion`, `riemannCovariance`, `shellCovariance`,
  `riemannCovariance_eq_sum_shellCovariance`, `shellCovariance_isHermitian`,
  `shellCovariance_eq_complex_of_neg_mem`, `shellPower`,
  `shellPower_shellCovariance_eq_sum`, `spectralWeight`,
  `sum_spectralWeight_eq_eigenvalue`, `spectralWeight_orthogonal_invariant`.
- Wave equation orthonormal Fourier mode space-time inner product:
  `waveFourierModeInner`, `waveFourierModeInner_eq`.

## Source correspondence

- `paper_NCA.tex`:
  Sec. 3.2.2, Sec. 3.3,
  Sec. 3.4,
  and App. C (wave equation second-order time factor and orthonormal Fourier mode inner product).

## Formalization Notes

- Section 3.4 (`paper_NCA.tex`, lines 343–402 and 440–445): the discrete Fourier sums omit the
  uniform grid step weight `Δx = 2π / N` required for the continuous-style normalization
  `∑_x e^{i x (k + k')} = 2π δ_{k, -k'}`, and the displayed formula for `P(Q) = Tr(C^(Q))` at
  lines 440–445 omits the outer sample sum `∑_{l=1}^M` and factor `1 / (2π)` present in the
  definition of `C^(Q)` at lines 389–395. Both are restored in `riemannDFT`, `shellCovariance`,
  and `shellPower_shellCovariance_eq_sum` (while `shellCovariance_isHermitian` and
  `shellCovariance_eq_complex_of_neg_mem` confirm real symmetry and exactness of `Complex.re`
  for symmetric shells `Q = -Q`); see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2607_06348

open Matrix
open scoped BigOperators

section HardEnforcement

/-- Hard-enforcement spatial boundary factor vanishing at `x = xMin` and `x = xMax`. -/
noncomputable def hardBoundaryWeight (xMin xMax x : ℝ) : ℝ :=
  ((x - xMin) / (xMax - xMin)) * (1 - (x - xMin) / (xMax - xMin))

theorem hardBoundaryWeight_def (xMin xMax x : ℝ) :
    hardBoundaryWeight xMin xMax x =
      ((x - xMin) / (xMax - xMin)) * (1 - (x - xMin) / (xMax - xMin)) := by rfl

@[simp]
theorem hardBoundaryWeight_left (xMin xMax : ℝ) :
    hardBoundaryWeight xMin xMax xMin = 0 := by
  simp [hardBoundaryWeight_def]

@[simp]
theorem hardBoundaryWeight_right (xMin xMax : ℝ) :
    hardBoundaryWeight xMin xMax xMax = 0 := by
  rw [hardBoundaryWeight_def]
  by_cases h : xMax - xMin = 0 <;> simp [h]

/-- Exact quadratic numerator factorization of `hardBoundaryWeight` on `[xMin, xMax]`. -/
theorem hardBoundaryWeight_eq_mul_div {xMin xMax x : ℝ} (hne : xMin ≠ xMax) :
    hardBoundaryWeight xMin xMax x = (x - xMin) * (xMax - x) / (xMax - xMin) ^ 2 := by
  have hsub : xMax - xMin ≠ 0 := sub_ne_zero.mpr hne.symm
  rw [hardBoundaryWeight_def]
  field_simp [hsub]
  ring

/-- First-order initial-condition enforcement weight `1 - exp(-t)` vanishing at `t = 0`. -/
noncomputable def firstOrderTimeFactor (t : ℝ) : ℝ :=
  1 - Real.exp (-t)

theorem firstOrderTimeFactor_def (t : ℝ) :
    firstOrderTimeFactor t = 1 - Real.exp (-t) := by rfl

@[simp]
theorem firstOrderTimeFactor_zero : firstOrderTimeFactor 0 = 0 := by
  simp [firstOrderTimeFactor_def]

/-- Second-order initial-condition enforcement weight `1 - exp(-t^2)` for the wave equation. -/
noncomputable def secondOrderTimeFactor (t : ℝ) : ℝ :=
  1 - Real.exp (-(t ^ 2))

theorem secondOrderTimeFactor_def (t : ℝ) :
    secondOrderTimeFactor t = 1 - Real.exp (-(t ^ 2)) := by rfl

@[simp]
theorem secondOrderTimeFactor_zero : secondOrderTimeFactor 0 = 0 := by
  simp [secondOrderTimeFactor_def]

/-- Multihead neural ansatz with hard Dirichlet spatial and initial-condition enforcement. -/
noncomputable def multiheadAnsatz {n : ℕ} (xMin xMax : ℝ) (v : Fin n → ℝ → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (H : ℝ → ℝ → Fin n → ℝ) (i : Fin n) (x t : ℝ) : ℝ :=
  v i x + hardBoundaryWeight xMin xMax x * firstOrderTimeFactor t * ∑ j, W i j * H x t j

theorem multiheadAnsatz_def {n : ℕ} (xMin xMax : ℝ) (v : Fin n → ℝ → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (H : ℝ → ℝ → Fin n → ℝ) (i : Fin n) (x t : ℝ) :
    multiheadAnsatz xMin xMax v W H i x t =
      v i x + hardBoundaryWeight xMin xMax x * firstOrderTimeFactor t *
        ∑ j, W i j * H x t j := by rfl

/-- Multihead neural ansatz with second-order initial time-derivative vanishing at `t = 0`. -/
noncomputable def waveMultiheadAnsatz {n : ℕ} (xMin xMax : ℝ) (v : Fin n → ℝ → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (H : ℝ → ℝ → Fin n → ℝ) (i : Fin n) (x t : ℝ) : ℝ :=
  v i x + hardBoundaryWeight xMin xMax x * secondOrderTimeFactor t * ∑ j, W i j * H x t j

theorem waveMultiheadAnsatz_def {n : ℕ} (xMin xMax : ℝ) (v : Fin n → ℝ → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (H : ℝ → ℝ → Fin n → ℝ) (i : Fin n) (x t : ℝ) :
    waveMultiheadAnsatz xMin xMax v W H i x t =
      v i x + hardBoundaryWeight xMin xMax x * secondOrderTimeFactor t *
        ∑ j, W i j * H x t j := by rfl

@[simp]
theorem multiheadAnsatz_left {n : ℕ} (xMin xMax : ℝ) (v : Fin n → ℝ → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (H : ℝ → ℝ → Fin n → ℝ) (i : Fin n) (t : ℝ) :
    multiheadAnsatz xMin xMax v W H i xMin t = v i xMin := by
  simp [multiheadAnsatz_def]

@[simp]
theorem multiheadAnsatz_right {n : ℕ} (xMin xMax : ℝ) (v : Fin n → ℝ → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (H : ℝ → ℝ → Fin n → ℝ) (i : Fin n) (t : ℝ) :
    multiheadAnsatz xMin xMax v W H i xMax t = v i xMax := by
  simp [multiheadAnsatz_def]

@[simp]
theorem multiheadAnsatz_zero {n : ℕ} (xMin xMax : ℝ) (v : Fin n → ℝ → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (H : ℝ → ℝ → Fin n → ℝ) (i : Fin n) (x : ℝ) :
    multiheadAnsatz xMin xMax v W H i x 0 = v i x := by
  simp [multiheadAnsatz_def]

@[simp]
theorem waveMultiheadAnsatz_zero {n : ℕ} (xMin xMax : ℝ) (v : Fin n → ℝ → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (H : ℝ → ℝ → Fin n → ℝ) (i : Fin n) (x : ℝ) :
    waveMultiheadAnsatz xMin xMax v W H i x 0 = v i x := by
  simp [waveMultiheadAnsatz_def]

/-- Exact vanishing of the initial time derivative `∂_t ψ(x, 0) = 0` for the wave ansatz. -/
theorem hasDerivAt_waveMultiheadAnsatz_zero {n : ℕ} (xMin xMax : ℝ) (v : Fin n → ℝ → ℝ)
    (W : Matrix (Fin n) (Fin n) ℝ) (H : ℝ → ℝ → Fin n → ℝ) (i : Fin n) (x : ℝ)
    (hH : ∀ j, DifferentiableAt ℝ (fun t ↦ H x t j) 0) :
    HasDerivAt (fun t ↦ waveMultiheadAnsatz xMin xMax v W H i x t) 0 0 := by
  have hsq : HasDerivAt (fun t : ℝ ↦ -(t ^ 2)) 0 0 := by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ 2) 0 0 := by
      simpa only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_zero] using
        hasDerivAt_pow 2 (0 : ℝ)
    simpa only [neg_zero] using hpow.fun_neg
  have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-(t ^ 2))) 0 0 := by
    have hcomp := (Real.hasDerivAt_exp (-((0 : ℝ) ^ 2))).comp (0 : ℝ) hsq
    simpa only [Function.comp_def, mul_zero] using hcomp
  have htime : HasDerivAt secondOrderTimeFactor 0 0 := by
    have hsub := hexp.const_sub 1
    have hfun : (fun t : ℝ ↦ 1 - Real.exp (-(t ^ 2))) = secondOrderTimeFactor := by
      ext t
      exact (secondOrderTimeFactor_def t).symm
    rw [hfun, neg_zero] at hsub
    exact hsub
  have hpref :
      HasDerivAt (fun t ↦ hardBoundaryWeight xMin xMax x * secondOrderTimeFactor t) 0 0 := by
    simpa only [mul_zero] using htime.const_mul (hardBoundaryWeight xMin xMax x)
  have hsum :
      HasDerivAt (fun t ↦ ∑ j : Fin n, W i j * H x t j)
        (∑ j : Fin n, W i j * deriv (fun t ↦ H x t j) 0) 0 :=
    HasDerivAt.fun_sum fun j _ ↦ (hH j).hasDerivAt.const_mul (W i j)
  have hprod :
      HasDerivAt
        (fun t ↦ (hardBoundaryWeight xMin xMax x * secondOrderTimeFactor t) *
          ∑ j : Fin n, W i j * H x t j) 0 0 := by
    simpa only [secondOrderTimeFactor_zero, mul_zero, zero_mul, zero_add] using
      hpref.fun_mul hsum
  have hfinal := hprod.const_add (v i x)
  have hfun2 :
      (fun t ↦ v i x + hardBoundaryWeight xMin xMax x * secondOrderTimeFactor t *
        ∑ j, W i j * H x t j) =
      fun t ↦ waveMultiheadAnsatz xMin xMax v W H i x t := by
    ext t
    exact (waveMultiheadAnsatz_def xMin xMax v W H i x t).symm
  rwa [hfun2] at hfinal

end HardEnforcement

section LinearHeadsPCA

/-- Linear-head identifiability: matching outputs across two invertible heads determines the
latent representation up to `A = W⁻¹ * W_hat`. -/
theorem latent_eq_inv_mulVec_of_mulVec_eq {n : ℕ}
    {W W_hat : Matrix (Fin n) (Fin n) ℝ} {h h_hat : Fin n → ℝ}
    (hW : IsUnit W.det) (heq : W *ᵥ h = W_hat *ᵥ h_hat) :
    h = (W⁻¹ * W_hat) *ᵥ h_hat := by
  calc
    h = (1 : Matrix (Fin n) (Fin n) ℝ) *ᵥ h := (one_mulVec h).symm
    _ = (W⁻¹ * W) *ᵥ h := by rw [Matrix.nonsing_inv_mul W hW]
    _ = W⁻¹ *ᵥ (W *ᵥ h) := (mulVec_mulVec h W⁻¹ W).symm
    _ = W⁻¹ *ᵥ (W_hat *ᵥ h_hat) := by rw [heq]
    _ = (W⁻¹ * W_hat) *ᵥ h_hat := mulVec_mulVec h_hat W⁻¹ W_hat

/-- Sample mean of the latent vectors over a finite sample set indexed by `ι`. -/
noncomputable def sampleMean {ι : Type*} [Fintype ι] {n : ℕ}
    (H : ι → Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ ((Fintype.card ι : ℝ)⁻¹) * ∑ l : ι, H l i

theorem sampleMean_def {ι : Type*} [Fintype ι] {n : ℕ}
    (H : ι → Fin n → ℝ) (i : Fin n) :
    sampleMean H i = ((Fintype.card ι : ℝ)⁻¹) * ∑ l : ι, H l i := by rfl

/-- Centered latent vectors obtained by subtracting `sampleMean H` at every sample point. -/
noncomputable def centeredLatent {ι : Type*} [Fintype ι] {n : ℕ}
    (H : ι → Fin n → ℝ) : ι → Fin n → ℝ :=
  fun l i ↦ H l i - sampleMean H i

theorem centeredLatent_def {ι : Type*} [Fintype ι] {n : ℕ}
    (H : ι → Fin n → ℝ) (l : ι) (i : Fin n) :
    centeredLatent H l i = H l i - sampleMean H i := by rfl

/-- Covariant transformation of sample-mean vectors under linear reparameterizations
`H l = A *ᵥ H_hat l`. -/
theorem sampleMean_eq_mulVec {ι : Type*} [Fintype ι] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (H H_hat : ι → Fin n → ℝ)
    (hrel : ∀ l, H l = A *ᵥ H_hat l) :
    sampleMean H = A *ᵥ sampleMean H_hat := by
  ext i
  rw [sampleMean_def, mulVec, dotProduct]
  simp_rw [hrel, mulVec, dotProduct, Finset.mul_sum, sampleMean_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ by ring

/-- Covariant transformation of centered latent vectors under linear reparameterizations
`H l = A *ᵥ H_hat l`. -/
theorem centeredLatent_eq_mulVec {ι : Type*} [Fintype ι] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (H H_hat : ι → Fin n → ℝ)
    (hrel : ∀ l, H l = A *ᵥ H_hat l) (l : ι) :
    centeredLatent H l = A *ᵥ centeredLatent H_hat l := by
  ext i
  have hsub : centeredLatent H_hat l = H_hat l - sampleMean H_hat := by
    ext j
    exact centeredLatent_def H_hat l j
  rw [centeredLatent_def, hrel l, sampleMean_eq_mulVec A H H_hat hrel, ← Pi.sub_apply,
    ← mulVec_sub, hsub]

/-- Unnormalized empirical covariance matrix `C_{i j} = ∑ l, H l i * H l j`. -/
def sampleCovariance {ι : Type*} [Fintype ι] {n : ℕ}
    (H : ι → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∑ l : ι, H l i * H l j

@[simp]
theorem sampleCovariance_apply {ι : Type*} [Fintype ι] {n : ℕ}
    (H : ι → Fin n → ℝ) (i j : Fin n) :
    sampleCovariance H i j = ∑ l : ι, H l i * H l j := by rfl

/-- The empirical covariance matrix is symmetric (real Hermitian). -/
theorem sampleCovariance_isHermitian {ι : Type*} [Fintype ι] {n : ℕ}
    (H : ι → Fin n → ℝ) : (sampleCovariance H).IsHermitian := by
  ext i j
  simp [conjTranspose_apply, mul_comm]

/-- The empirical covariance matrix is positive semidefinite. -/
theorem sampleCovariance_posSemidef {ι : Type*} [Fintype ι] {n : ℕ}
    (H : ι → Fin n → ℝ) : (sampleCovariance H).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (sampleCovariance_isHermitian H) fun x ↦ ?_
  have hquad :
      star x ⬝ᵥ (sampleCovariance H *ᵥ x) = ∑ l : ι, (∑ i : Fin n, x i * H l i) ^ 2 := by
    simp only [star_trivial, dotProduct, mulVec, sampleCovariance_apply]
    have hswap :
        ∑ i : Fin n, x i * ∑ j : Fin n, (∑ l : ι, H l i * H l j) * x j =
          ∑ l : ι, ∑ i : Fin n, ∑ j : Fin n, x i * (H l i * H l j * x j) := by
      have ha :
          ∑ i : Fin n, x i * ∑ j : Fin n, (∑ l : ι, H l i * H l j) * x j =
            ∑ i : Fin n, ∑ j : Fin n, ∑ l : ι, x i * (H l i * H l j * x j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.sum_mul, Finset.mul_sum]
      have hb :
          ∑ i : Fin n, ∑ j : Fin n, ∑ l : ι, x i * (H l i * H l j * x j) =
            ∑ i : Fin n, ∑ l : ι, ∑ j : Fin n, x i * (H l i * H l j * x j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
      rw [ha, hb, Finset.sum_comm]
    rw [hswap]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hsplit :
        ∑ i : Fin n, ∑ j : Fin n, x i * (H l i * H l j * x j) =
          ∑ i : Fin n, (x i * H l i) * ∑ j : Fin n, x j * H l j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsplit, ← Finset.sum_mul, sq]
  rw [hquad]
  exact Finset.sum_nonneg fun l _ ↦ sq_nonneg _

/-- Under `H l = A *ᵥ H_hat l`, the empirical covariance matrix transforms by congruence
`C = A * C_hat * Aᵀ`. -/
theorem sampleCovariance_eq_conj {ι : Type*} [Fintype ι] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (H H_hat : ι → Fin n → ℝ)
    (hrel : ∀ l, H l = A *ᵥ H_hat l) :
    sampleCovariance H = A * sampleCovariance H_hat * Aᵀ := by
  ext i j
  rw [sampleCovariance_apply, Matrix.mul_apply]
  have hrhs (m : Fin n) :
      (A * sampleCovariance H_hat) i m * Aᵀ m j =
        (∑ k : Fin n, A i k * ∑ l : ι, H_hat l k * H_hat l m) * A j m := by
    rw [Matrix.mul_apply, transpose_apply]
    rfl
  simp_rw [hrhs, hrel, mulVec, dotProduct]
  have h1 :
      ∑ l : ι, (∑ k : Fin n, A i k * H_hat l k) * (∑ m : Fin n, A j m * H_hat l m) =
        ∑ l : ι, ∑ k : Fin n, ∑ m : Fin n, A i k * H_hat l k * (H_hat l m * A j m) := by
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have h2 :
      ∑ l : ι, ∑ k : Fin n, ∑ m : Fin n, A i k * H_hat l k * (H_hat l m * A j m) =
        ∑ k : Fin n, ∑ m : Fin n, ∑ l : ι, A i k * H_hat l k * (H_hat l m * A j m) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_comm
  have h3 :
      ∑ k : Fin n, ∑ m : Fin n, ∑ l : ι, A i k * H_hat l k * (H_hat l m * A j m) =
        ∑ m : Fin n, (∑ k : Fin n, A i k * ∑ l : ι, H_hat l k * H_hat l m) * A j m := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ by ring
  exact h1.trans (h2.trans h3)

/-- An orthogonal similarity transform `A * C_hat * Aᵀ` preserves the characteristic polynomial. -/
theorem charpoly_conj_orthogonal {n : ℕ} {A C_hat : Matrix (Fin n) (Fin n) ℝ}
    (_hAAt : A * Aᵀ = 1) (hAtA : Aᵀ * A = 1) :
    (A * C_hat * Aᵀ).charpoly = C_hat.charpoly := by
  calc
    (A * C_hat * Aᵀ).charpoly = (Aᵀ * (A * C_hat)).charpoly := Matrix.charpoly_mul_comm _ Aᵀ
    _ = ((Aᵀ * A) * C_hat).charpoly := by rw [Matrix.mul_assoc]
    _ = C_hat.charpoly := by rw [hAtA, one_mul]

/-- An orthogonal similarity transform `A * C_hat * Aᵀ` preserves the decreasingly sorted
eigenvalues of a real symmetric matrix. -/
theorem eigenvalues₀_conj_orthogonal {n : ℕ} {A C_hat : Matrix (Fin n) (Fin n) ℝ}
    (hC : C_hat.IsHermitian) (hAAt : A * Aᵀ = 1) (hAtA : Aᵀ * A = 1)
    (hConj : (A * C_hat * Aᵀ).IsHermitian) :
    hConj.eigenvalues₀ = hC.eigenvalues₀ := by
  have hchar : (A * C_hat * Aᵀ).charpoly = C_hat.charpoly :=
    charpoly_conj_orthogonal hAAt hAtA
  rw [← List.ofFn_inj, ← hConj.sort_roots_charpoly_eq_eigenvalues₀,
    ← hC.sort_roots_charpoly_eq_eigenvalues₀, hchar]

/-- Frobenius orthogonalization penalty `‖W Wᵀ - I‖_F^2 + ‖Wᵀ W - I‖_F^2` on head weights. -/
def headOrthPenalty {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (∑ i, ∑ j, ((W * Wᵀ - 1) i j) ^ 2) + (∑ i, ∑ j, ((Wᵀ * W - 1) i j) ^ 2)

theorem headOrthPenalty_def {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    headOrthPenalty W =
      (∑ i, ∑ j, ((W * Wᵀ - 1) i j) ^ 2) + (∑ i, ∑ j, ((Wᵀ * W - 1) i j) ^ 2) := by rfl

/-- The head orthogonalization penalty is always non-negative. -/
theorem headOrthPenalty_nonneg {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ headOrthPenalty W := by
  rw [headOrthPenalty_def]
  exact add_nonneg
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

private lemma sum_sq_eq_zero_iff_matrix_eq {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, (M i j) ^ 2 = 0) ↔ M = 0 := by
  constructor
  · intro h
    have hnn : ∀ i ∈ (Finset.univ : Finset (Fin n)),
        0 ≤ ∑ j : Fin n, (M i j) ^ 2 :=
      fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hall : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∑ j : Fin n, (M i j) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h
    ext i j
    have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg _)).mp
      (hall i (Finset.mem_univ i)) j (Finset.mem_univ j)
    exact sq_eq_zero_iff.mp hj
  · intro h
    simp [h]

/-- Vanishing of `headOrthPenalty W` characterizes orthogonality `W * Wᵀ = 1 ∧ Wᵀ * W = 1`. -/
theorem headOrthPenalty_eq_zero_iff {n : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) :
    headOrthPenalty W = 0 ↔ W * Wᵀ = 1 ∧ Wᵀ * W = 1 := by
  rw [headOrthPenalty_def]
  have h1 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ((W * Wᵀ - 1) i j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ i : Fin n, ∑ j : Fin n, ((Wᵀ * W - 1) i j) ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _
  rw [add_eq_zero_iff_of_nonneg h1 h2, sum_sq_eq_zero_iff_matrix_eq,
    sum_sq_eq_zero_iff_matrix_eq, sub_eq_zero, sub_eq_zero]

/-- When both `W` and `W_hat` minimize the orthogonalization penalty to zero,
`A = W⁻¹ * W_hat` satisfies `A * Aᵀ = 1` and `Aᵀ * A = 1`. -/
theorem inv_mul_orthogonal_of_headOrthPenalty_eq_zero {n : ℕ}
    {W W_hat : Matrix (Fin n) (Fin n) ℝ}
    (hW : headOrthPenalty W = 0) (hWhat : headOrthPenalty W_hat = 0) :
    (W⁻¹ * W_hat) * (W⁻¹ * W_hat)ᵀ = 1 ∧ (W⁻¹ * W_hat)ᵀ * (W⁻¹ * W_hat) = 1 := by
  rcases (headOrthPenalty_eq_zero_iff W).mp hW with ⟨hWWt, hWtW⟩
  rcases (headOrthPenalty_eq_zero_iff W_hat).mp hWhat with ⟨hWhWht, hWhtWh⟩
  have hdet : IsUnit W.det := by
    have hmul : W.det * Wᵀ.det = 1 := by
      rw [← Matrix.det_mul, hWWt, Matrix.det_one]
    exact IsUnit.of_mul_eq_one Wᵀ.det hmul
  have hWinv : W⁻¹ = Wᵀ := by
    calc
      W⁻¹ = W⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = W⁻¹ * (W * Wᵀ) := by rw [hWWt]
      _ = (W⁻¹ * W) * Wᵀ := (Matrix.mul_assoc _ _ _).symm
      _ = Wᵀ := by rw [Matrix.nonsing_inv_mul W hdet, Matrix.one_mul]
  rw [hWinv]
  refine ⟨?_, ?_⟩
  · calc
      (Wᵀ * W_hat) * (Wᵀ * W_hat)ᵀ = Wᵀ * ((W_hat * W_hatᵀ) * W) := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Wᵀ * W := by rw [hWhWht, Matrix.one_mul]
      _ = 1 := hWtW
  · calc
      (Wᵀ * W_hat)ᵀ * (Wᵀ * W_hat) = W_hatᵀ * ((W * Wᵀ) * W_hat) := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = W_hatᵀ * W_hat := by rw [hWWt, Matrix.one_mul]
      _ = 1 := hWhtWh

end LinearHeadsPCA

section FourierShellDecomposition

/-- Forward discrete Fourier mode `exp(2π i s k / N)` on the uniform grid `Fin N`. -/
noncomputable def fourierBasis (N : ℕ) (s k : Fin N) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((s : ℕ) * (k : ℕ) : ℝ) / (N : ℝ))

theorem fourierBasis_def (N : ℕ) (s k : Fin N) :
    fourierBasis N s k =
      Complex.exp (2 * Real.pi * Complex.I * ((s : ℕ) * (k : ℕ) : ℝ) / (N : ℝ)) := by rfl

/-- Inverse discrete Fourier mode `exp(-2π i s k / N)` on the uniform grid `Fin N`. -/
noncomputable def invFourierBasis (N : ℕ) (s k : Fin N) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * ((s : ℕ) * (k : ℕ) : ℝ) / (N : ℝ))

theorem invFourierBasis_def (N : ℕ) (s k : Fin N) :
    invFourierBasis N s k =
      Complex.exp (-2 * Real.pi * Complex.I * ((s : ℕ) * (k : ℕ) : ℝ) / (N : ℝ)) := by rfl

private lemma cexp_two_pi_mul_I_mul_nat_div_eq_of_mod_eq (N : ℕ) [NeZero N] {a b : ℕ}
    (h : a % N = b % N) :
    Complex.exp (2 * Real.pi * Complex.I * ((a : ℕ) : ℝ) / (N : ℝ)) =
      Complex.exp (2 * Real.pi * Complex.I * ((b : ℕ) : ℝ) / (N : ℝ)) := by
  have hdecomp (m : ℕ) :
      Complex.exp (2 * Real.pi * Complex.I * ((m : ℕ) : ℝ) / (N : ℝ)) =
        Complex.exp (2 * Real.pi * Complex.I * ((m % N : ℕ) : ℝ) / (N : ℝ)) := by
    have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hnat : m = (m / N) * N + m % N := by
      simpa [Nat.mul_comm] using (Nat.div_add_mod m N).symm
    have hdiv : (m : ℂ) = ((m / N : ℕ) : ℂ) * (N : ℂ) + ((m % N : ℕ) : ℂ) := by
      exact_mod_cast hnat
    have hexp_split :
        2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (N : ℂ) =
          ((m / N : ℕ) : ℂ) * (2 * Real.pi * Complex.I) +
            2 * Real.pi * Complex.I * ((m % N : ℕ) : ℂ) / (N : ℂ) := by
      rw [hdiv]
      field_simp [hN]
    have hexp :
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) / (N : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * ((m % N : ℕ) : ℂ) / (N : ℂ)) := by
      rw [hexp_split, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
    simpa only [Complex.ofReal_natCast] using hexp
  rw [hdecomp a, hdecomp b, h]

private lemma invFourierBasis_eq_fourierBasis_neg (N : ℕ) [NeZero N] (s k : Fin N) :
    invFourierBasis N s k = fourierBasis N s (-k) := by
  rw [invFourierBasis_def, fourierBasis_def]
  have hsum : Complex.exp (-2 * Real.pi * Complex.I * ((s : ℕ) * (k : ℕ) : ℝ) / (N : ℝ)) *
      Complex.exp (2 * Real.pi * Complex.I * ((s : ℕ) * (k : ℕ) : ℝ) / (N : ℝ)) = 1 := by
    rw [← Complex.exp_add]
    have hzero : -2 * Real.pi * Complex.I * ((s : ℕ) * (k : ℕ) : ℝ) / (N : ℝ) +
        2 * Real.pi * Complex.I * ((s : ℕ) * (k : ℕ) : ℝ) / (N : ℝ) = 0 := by
      ring
    rw [hzero, Complex.exp_zero]
  have hprod_one :
      Complex.exp (2 * Real.pi * Complex.I * ((s : ℕ) * ((-k : Fin N) : ℕ) : ℝ) / (N : ℝ)) *
        Complex.exp (2 * Real.pi * Complex.I * ((s : ℕ) * (k : ℕ) : ℝ) / (N : ℝ)) = 1 := by
    rw [← Complex.exp_add]
    have hadd :
        2 * (Real.pi : ℂ) * Complex.I * ((s : ℕ) * ((-k : Fin N) : ℕ) : ℝ) / (N : ℝ) +
          2 * (Real.pi : ℂ) * Complex.I * ((s : ℕ) * (k : ℕ) : ℝ) / (N : ℝ) =
          2 * (Real.pi : ℂ) * Complex.I *
            (((s : ℕ) * (((-k : Fin N) : ℕ) + (k : ℕ)) : ℕ) : ℝ) / (N : ℝ) := by
      push_cast
      ring
    rw [hadd]
    have hmod : ((s : ℕ) * (((-k : Fin N) : ℕ) + (k : ℕ))) % N = 0 % N := by
      have hkmod : (((-k : Fin N) : ℕ) + (k : ℕ)) % N = 0 := by
        rw [← Fin.val_add]
        simp
      rw [Nat.mul_mod, hkmod, Nat.mul_zero, Nat.zero_mod]
    have hcong :
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (((s : ℕ) * (((-k : Fin N) : ℕ) + (k : ℕ)) : ℕ) : ℝ) / (N : ℝ)) =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((0 : ℕ) : ℝ) / (N : ℝ)) := by
      simpa only [Complex.ofReal_natCast] using
        cexp_two_pi_mul_I_mul_nat_div_eq_of_mod_eq N hmod
    rw [hcong]
    simp
  exact mul_right_cancel₀ (Complex.exp_ne_zero _) (hsum.trans hprod_one.symm)

private lemma fourierBasis_mul_invFourierBasis (N : ℕ) [NeZero N] (s s' k : Fin N) :
    fourierBasis N s k * invFourierBasis N s' k = fourierBasis N (s - s') k := by
  have h1 : invFourierBasis N s' k = fourierBasis N (-s') k := by
    rw [invFourierBasis_eq_fourierBasis_neg N s' k, fourierBasis_def, fourierBasis_def]
    have hmul1 : ((s' : ℕ) * ((-k : Fin N) : ℕ)) % N = (((-s' : Fin N) : ℕ) * (k : ℕ)) % N := by
      have hk1 : (s' * (-k) : Fin N) = (-s') * k := mul_neg s' k |>.trans (neg_mul s' k).symm
      have hk1v : (s' * (-k) : Fin N).val = ((-s') * k : Fin N).val := congrArg Fin.val hk1
      rw [← Fin.val_mul s' (-k), hk1v, Fin.val_mul]
    have hcong := cexp_two_pi_mul_I_mul_nat_div_eq_of_mod_eq N hmul1
    simpa only [Complex.ofReal_natCast, Nat.cast_mul] using hcong
  rw [h1, fourierBasis_def, fourierBasis_def, fourierBasis_def, ← Complex.exp_add]
  have harg :
      2 * (Real.pi : ℂ) * Complex.I * ((s : ℕ) * (k : ℕ) : ℝ) / (N : ℝ) +
        2 * (Real.pi : ℂ) * Complex.I * (((-s' : Fin N) : ℕ) * (k : ℕ) : ℝ) / (N : ℝ) =
        2 * (Real.pi : ℂ) * Complex.I * ((((s : ℕ) + ((-s' : Fin N) : ℕ)) * (k : ℕ) : ℕ) : ℝ) /
          (N : ℝ) := by
    push_cast
    ring
  rw [harg]
  have hmod :
      (((s : ℕ) + ((-s' : Fin N) : ℕ)) * (k : ℕ)) % N =
        (((s - s' : Fin N) : ℕ) * (k : ℕ)) % N := by
    have hsub : (s - s' : Fin N) = s + (-s') := sub_eq_add_neg s s'
    rw [hsub, Fin.val_add, Nat.mul_mod]
    conv_rhs => rw [Nat.mul_mod]
    simp only [Nat.mod_mod_of_dvd _ (dvd_refl N)]
  have hcong := cexp_two_pi_mul_I_mul_nat_div_eq_of_mod_eq N hmod
  simpa only [Complex.ofReal_natCast, Nat.cast_mul] using hcong

private lemma fourierBasis_comm (N : ℕ) (s k : Fin N) :
    fourierBasis N s k = fourierBasis N k s := by
  simp [fourierBasis_def, mul_comm ((s : ℕ) : ℂ) ((k : ℕ) : ℂ)]

/-- Riemann-sum discrete Fourier transform along the spatial coordinate `s : Fin N` with step
`2π / N`. -/
noncomputable def riemannDFT {Y : Type*} {n : ℕ} {N : ℕ}
    (H : Fin N → Y → Fin n → ℝ) (k : Fin N) (y : Y) (i : Fin n) : ℂ :=
  ∑ s : Fin N, ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * invFourierBasis N s k * (H s y i : ℂ)

theorem riemannDFT_def {Y : Type*} {n : ℕ} {N : ℕ}
    (H : Fin N → Y → Fin n → ℝ) (k : Fin N) (y : Y) (i : Fin n) :
    riemannDFT H k y i =
      ∑ s : Fin N, ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * invFourierBasis N s k *
        (H s y i : ℂ) := by rfl

private lemma sum_fourierBasis_geom (N : ℕ) [NeZero N] (m : Fin N) :
    ∑ s : Fin N, fourierBasis N s m = if m = 0 then (N : ℂ) else 0 := by
  have hNne : N ≠ 0 := NeZero.ne N
  by_cases hm : m = 0
  · subst hm
    simp [fourierBasis_def]
  · simp only [hm, ↓reduceIte]
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (m : ℕ) / (N : ℝ))
    have hpow : ∀ j : ℕ, ζ ^ j = Complex.exp (2 * Real.pi * Complex.I * (j * (m : ℕ) : ℕ) /
        (N : ℝ)) := by
      intro j
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    have hsum : ∑ s : Fin N, fourierBasis N s m = ∑ j ∈ Finset.range N, ζ ^ j := by
      have hfn :
          (fun s : Fin N ↦ fourierBasis N s m) =
            fun s : Fin N ↦
              Complex.exp (2 * Real.pi * Complex.I * ((s : ℕ) * (m : ℕ) : ℝ) / (N : ℝ)) := by
        ext s
        exact fourierBasis_def N s m
      rw [hfn]
      have hrange :
          ∑ s : Fin N, Complex.exp (2 * Real.pi * Complex.I * ((s : ℕ) * (m : ℕ) : ℝ) / (N : ℝ)) =
            ∑ j ∈ Finset.range N,
              Complex.exp (2 * Real.pi * Complex.I * ((j : ℕ) * (m : ℕ) : ℝ) / (N : ℝ)) :=
        Fin.sum_univ_eq_sum_range (fun j : ℕ ↦
          Complex.exp (2 * Real.pi * Complex.I * ((j : ℕ) * (m : ℕ) : ℝ) / (N : ℝ))) N
      rw [hrange]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hpow j]
      simp [Nat.cast_mul]
    have hζne : ζ ≠ 1 := by
      intro h1
      have hdvd : N ∣ (m : ℕ) := (Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hNne).mp h1
      have hlt : (m : ℕ) < N := m.isLt
      have hm0 : (m : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
      exact hm (Fin.ext hm0)
    rw [hsum, geom_sum_eq hζne, hpow N]
    have hexpN :
        Complex.exp (2 * Real.pi * Complex.I * (N * (m : ℕ) : ℕ) / (N : ℝ)) = 1 := by
      have hNℂ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hNne
      have harg :
          2 * (Real.pi : ℂ) * Complex.I * (N * (m : ℕ) : ℕ) / (N : ℝ) =
            ((m : ℕ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hNℂ]
      rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
    rw [hexpN, sub_self, zero_div]

/-- Discrete Fourier orthogonality relation `∑ s, (2π / N) exp(2π i s (k + k') / N)` equals
`2π` when `k + k' = 0` and `0` otherwise. -/
theorem sum_fourierBasis_eq (N : ℕ) [NeZero N] (k k' : Fin N) :
    ∑ s : Fin N, ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * fourierBasis N s (k + k') =
      if k + k' = 0 then (2 * Real.pi : ℂ) else 0 := by
  rw [← Finset.mul_sum, sum_fourierBasis_geom N (k + k')]
  have hNℂ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  split_ifs with h
  · push_cast
    field_simp [hNℂ]
  · simp

/-- Fourier shell inversion recovering `H s y i` by summing over disjoint shells `Q q`. -/
theorem riemannDFT_shell_inversion {Y Κ : Type*} [Fintype Κ] {n N : ℕ} [NeZero N]
    (H : Fin N → Y → Fin n → ℝ) (Q : Κ → Finset (Fin N))
    (hdisj : ∀ q q', q ≠ q' → Disjoint (Q q) (Q q'))
    (hcov : Finset.biUnion Finset.univ Q = Finset.univ)
    (s : Fin N) (y : Y) (i : Fin n) :
    ∑ q : Κ, ∑ k ∈ Q q, (1 / (2 * Real.pi : ℂ)) * fourierBasis N s k * riemannDFT H k y i =
      (H s y i : ℂ) := by
  have hdisj' : Set.Pairwise (Finset.univ : Finset Κ) (fun q q' ↦ Disjoint (Q q) (Q q')) :=
    fun q _ q' _ hne ↦ hdisj q q' hne
  rw [← Finset.sum_biUnion hdisj', hcov]
  simp_rw [riemannDFT_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hNℂ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  calc
    ∑ s' : Fin N, ∑ k : Fin N,
        (1 / (2 * Real.pi : ℂ)) * fourierBasis N s k *
          (((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * invFourierBasis N s' k * (H s' y i : ℂ))
      = ∑ s' : Fin N, ((H s' y i : ℂ) / (N : ℂ)) *
          ∑ k : Fin N, fourierBasis N k (s - s') := by
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← fourierBasis_comm N (s - s') k, ← fourierBasis_mul_invFourierBasis N s s' k]
        push_cast
        field_simp [hpi, hNℂ]
    _ = ∑ s' : Fin N, (if s - s' = 0 then (H s' y i : ℂ) else 0) := by
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [sum_fourierBasis_geom N (s - s')]
        split_ifs with h
        · field_simp [hNℂ]
        · simp
    _ = (H s y i : ℂ) := by
        rw [Finset.sum_eq_single s]
        · simp
        · intro s' _ hne
          have hsub : s - s' ≠ 0 := fun h ↦ hne (sub_eq_zero.mp h).symm
          simp [hsub]
        · intro hmem
          exact absurd (Finset.mem_univ s) hmem

/-- Riemann-sum covariance matrix along `(s, y)` with spatial step `2π / N`. -/
noncomputable def riemannCovariance {Y : Type*} [Fintype Y] {n N : ℕ}
    (H : Fin N → Y → Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ ∑ y : Y, ∑ s : Fin N, (2 * Real.pi / (N : ℝ)) * H s y i * H s y j

@[simp]
theorem riemannCovariance_apply {Y : Type*} [Fintype Y] {n N : ℕ}
    (H : Fin N → Y → Fin n → ℝ) (i j : Fin n) :
    riemannCovariance H i j =
      ∑ y : Y, ∑ s : Fin N, (2 * Real.pi / (N : ℝ)) * H s y i * H s y j := by rfl

/-- Shell-restricted covariance matrix `C^(Q)` summed over wavenumbers `k ∈ Q`. -/
noncomputable def shellCovariance {Y : Type*} [Fintype Y] {n N : ℕ}
    (H : Fin N → Y → Fin n → ℝ) (Q : Finset (Fin N)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    Complex.re (∑ y : Y, ∑ k ∈ Q, (1 / (2 * Real.pi : ℂ)) * riemannDFT H k y i *
      riemannDFT H (-k) y j)

@[simp]
theorem shellCovariance_apply {Y : Type*} [Fintype Y] {n N : ℕ}
    (H : Fin N → Y → Fin n → ℝ) (Q : Finset (Fin N)) (i j : Fin n) :
    shellCovariance H Q i j =
      Complex.re (∑ y : Y, ∑ k ∈ Q, (1 / (2 * Real.pi : ℂ)) * riemannDFT H k y i *
        riemannDFT H (-k) y j) := by rfl

/-- Decomposition of the full Riemann covariance matrix as the sum of shell covariances
`C = ∑ q, C^(Q q)`. -/
theorem riemannCovariance_eq_sum_shellCovariance {Y Κ : Type*} [Fintype Y] [Fintype Κ]
    {n N : ℕ} [NeZero N] (H : Fin N → Y → Fin n → ℝ) (Q : Κ → Finset (Fin N))
    (hdisj : ∀ q q', q ≠ q' → Disjoint (Q q) (Q q'))
    (hcov : Finset.biUnion Finset.univ Q = Finset.univ) :
    riemannCovariance H = ∑ q : Κ, shellCovariance H (Q q) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hNℂ : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hdisj' : Set.Pairwise (Finset.univ : Finset Κ) (fun q q' ↦ Disjoint (Q q) (Q q')) :=
    fun q _ q' _ hne ↦ hdisj q q' hne
  ext i j
  rw [riemannCovariance_apply, Matrix.sum_apply]
  simp_rw [shellCovariance_apply]
  rw [← Complex.re_sum]
  have hbi :
      ∑ q : Κ, ∑ y : Y, ∑ k ∈ Q q, (1 / (2 * Real.pi : ℂ)) * riemannDFT H k y i *
          riemannDFT H (-k) y j =
        ∑ y : Y, ∑ k : Fin N, (1 / (2 * Real.pi : ℂ)) * riemannDFT H k y i *
          riemannDFT H (-k) y j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.sum_biUnion hdisj', hcov]
  rw [hbi]
  have hcomplex :
      ((∑ y : Y, ∑ s : Fin N, (2 * Real.pi / (N : ℝ)) * H s y i * H s y j : ℝ) : ℂ) =
        ∑ y : Y, ∑ k : Fin N, (1 / (2 * Real.pi : ℂ)) * riemannDFT H k y i *
          riemannDFT H (-k) y j := by
    push_cast
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp_rw [riemannDFT_def, invFourierBasis_eq_fourierBasis_neg, neg_neg]
    calc
      ∑ s : Fin N, (2 * (Real.pi : ℂ) / (N : ℂ)) * (H s y i : ℂ) * (H s y j : ℂ)
        = ∑ s : Fin N, (H s y i : ℂ) * (H s y j : ℂ) * (2 * (Real.pi : ℂ) / (N : ℂ)) := by
          refine Finset.sum_congr rfl fun s _ ↦ by ring
      _ = ∑ s : Fin N, ∑ s' : Fin N,
            ((2 * (Real.pi : ℂ) / (N : ℂ)) / (N : ℂ)) * (H s y i : ℂ) * (H s' y j : ℂ) *
              (if s' - s = 0 then (N : ℂ) else 0) := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_eq_single s]
          · simp only [sub_self, ↓reduceIte]
            field_simp [hNℂ]
          · intro s' _ hne
            have hsub : s' - s ≠ 0 := fun h ↦ hne (sub_eq_zero.mp h)
            simp [hsub]
          · intro hmem
            exact absurd (Finset.mem_univ s) hmem
      _ = ∑ s : Fin N, ∑ s' : Fin N, ∑ k : Fin N,
            (1 / (2 * (Real.pi : ℂ))) *
              ((2 * (Real.pi : ℂ) / (N : ℂ)) * fourierBasis N s (-k) * (H s y i : ℂ)) *
              ((2 * (Real.pi : ℂ) / (N : ℂ)) * fourierBasis N s' k * (H s' y j : ℂ)) := by
          refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [← sum_fourierBasis_geom N (s' - s), Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hinv : fourierBasis N s (-k) = invFourierBasis N s k :=
            (invFourierBasis_eq_fourierBasis_neg N s k).symm
          have hf : fourierBasis N k (s' - s) = fourierBasis N s' k * fourierBasis N s (-k) := by
            rw [← fourierBasis_comm N (s' - s) k, hinv,
              fourierBasis_mul_invFourierBasis N s' s k]
          rw [hf]
          field_simp [hpi, hNℂ]
      _ = ∑ k : Fin N,
            (1 / (2 * (Real.pi : ℂ))) *
              (∑ s : Fin N, ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * fourierBasis N s (-k) *
                (H s y i : ℂ)) *
              (∑ s' : Fin N, ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * fourierBasis N s' k *
                (H s' y j : ℂ)) := by
          have hstep1 :
              ∑ s : Fin N, ∑ s' : Fin N, ∑ k : Fin N,
                  (1 / (2 * (Real.pi : ℂ))) *
                    ((2 * (Real.pi : ℂ) / (N : ℂ)) * fourierBasis N s (-k) * (H s y i : ℂ)) *
                    ((2 * (Real.pi : ℂ) / (N : ℂ)) * fourierBasis N s' k * (H s' y j : ℂ)) =
                ∑ s : Fin N, ∑ k : Fin N, ∑ s' : Fin N,
                  (1 / (2 * (Real.pi : ℂ))) *
                    ((2 * (Real.pi : ℂ) / (N : ℂ)) * fourierBasis N s (-k) * (H s y i : ℂ)) *
                    ((2 * (Real.pi : ℂ) / (N : ℂ)) * fourierBasis N s' k * (H s' y j : ℂ)) :=
            Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
          have hstep2 :
              ∑ s : Fin N, ∑ k : Fin N, ∑ s' : Fin N,
                  (1 / (2 * (Real.pi : ℂ))) *
                    ((2 * (Real.pi : ℂ) / (N : ℂ)) * fourierBasis N s (-k) * (H s y i : ℂ)) *
                    ((2 * (Real.pi : ℂ) / (N : ℂ)) * fourierBasis N s' k * (H s' y j : ℂ)) =
                ∑ k : Fin N, ∑ s : Fin N, ∑ s' : Fin N,
                  (1 / (2 * (Real.pi : ℂ))) *
                    ((2 * (Real.pi : ℂ) / (N : ℂ)) * fourierBasis N s (-k) * (H s y i : ℂ)) *
                    ((2 * (Real.pi : ℂ) / (N : ℂ)) * fourierBasis N s' k * (H s' y j : ℂ)) :=
            Finset.sum_comm
          rw [hstep1, hstep2]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s' _ ↦ ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          push_cast
          ring
  simpa using congrArg Complex.re hcomplex

/-- Congruence transformation of `riemannDFT` and `shellCovariance` under
`H s y = A *ᵥ H_hat s y`. -/
theorem shellCovariance_eq_conj {Y : Type*} [Fintype Y] {n N : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (H H_hat : Fin N → Y → Fin n → ℝ)
    (Q : Finset (Fin N)) (hrel : ∀ s y, H s y = A *ᵥ H_hat s y) :
    shellCovariance H Q = A * shellCovariance H_hat Q * Aᵀ := by
  have hdft (k : Fin N) (y : Y) (i : Fin n) :
      riemannDFT H k y i = ∑ m : Fin n, (A i m : ℂ) * riemannDFT H_hat k y m := by
    rw [riemannDFT_def]
    simp_rw [hrel, mulVec, dotProduct, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [riemannDFT_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ by ring
  ext i j
  rw [shellCovariance_apply, Matrix.mul_apply]
  have hrhs (r : Fin n) :
      (A * shellCovariance H_hat Q) i r * Aᵀ r j =
        (∑ m : Fin n, A i m * Complex.re (∑ y : Y, ∑ k ∈ Q,
          (1 / (2 * Real.pi : ℂ)) * riemannDFT H_hat k y m * riemannDFT H_hat (-k) y r)) *
          A j r := by
    rw [Matrix.mul_apply, transpose_apply]
    rfl
  simp_rw [hrhs]
  have hreal :
      ∑ r : Fin n, (∑ m : Fin n, A i m * Complex.re (∑ y : Y, ∑ k ∈ Q,
        (1 / (2 * Real.pi : ℂ)) * riemannDFT H_hat k y m * riemannDFT H_hat (-k) y r)) *
          A j r =
        Complex.re (∑ r : Fin n, (∑ m : Fin n, (A i m : ℂ) * (∑ y : Y, ∑ k ∈ Q,
          (1 / (2 * Real.pi : ℂ)) * riemannDFT H_hat k y m * riemannDFT H_hat (-k) y r)) *
            (A j r : ℂ)) := by
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, mul_zero]
  rw [hreal]
  congr 1
  simp_rw [hdft]
  calc
    ∑ y : Y, ∑ k ∈ Q, (1 / (2 * Real.pi : ℂ)) *
        (∑ m : Fin n, (A i m : ℂ) * riemannDFT H_hat k y m) *
        (∑ r : Fin n, (A j r : ℂ) * riemannDFT H_hat (-k) y r)
      = ∑ y : Y, ∑ k ∈ Q, ∑ r : Fin n, ∑ m : Fin n,
          (A i m : ℂ) * ((1 / (2 * Real.pi : ℂ)) * riemannDFT H_hat k y m *
            riemannDFT H_hat (-k) y r) * (A j r : ℂ) := by
        refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ by ring
    _ = ∑ r : Fin n, ∑ m : Fin n, ∑ y : Y, ∑ k ∈ Q,
          (A i m : ℂ) * ((1 / (2 * Real.pi : ℂ)) * riemannDFT H_hat k y m *
            riemannDFT H_hat (-k) y r) * (A j r : ℂ) := by
        have h1 :
            ∑ y : Y, ∑ k ∈ Q, ∑ r : Fin n, ∑ m : Fin n,
                (A i m : ℂ) * ((1 / (2 * Real.pi : ℂ)) * riemannDFT H_hat k y m *
                  riemannDFT H_hat (-k) y r) * (A j r : ℂ) =
              ∑ y : Y, ∑ r : Fin n, ∑ k ∈ Q, ∑ m : Fin n,
                (A i m : ℂ) * ((1 / (2 * Real.pi : ℂ)) * riemannDFT H_hat k y m *
                  riemannDFT H_hat (-k) y r) * (A j r : ℂ) :=
          Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
        have h2 :
            ∑ y : Y, ∑ r : Fin n, ∑ k ∈ Q, ∑ m : Fin n,
                (A i m : ℂ) * ((1 / (2 * Real.pi : ℂ)) * riemannDFT H_hat k y m *
                  riemannDFT H_hat (-k) y r) * (A j r : ℂ) =
              ∑ r : Fin n, ∑ y : Y, ∑ k ∈ Q, ∑ m : Fin n,
                (A i m : ℂ) * ((1 / (2 * Real.pi : ℂ)) * riemannDFT H_hat k y m *
                  riemannDFT H_hat (-k) y r) * (A j r : ℂ) :=
          Finset.sum_comm
        have h3 :
            ∑ r : Fin n, ∑ y : Y, ∑ k ∈ Q, ∑ m : Fin n,
                (A i m : ℂ) * ((1 / (2 * Real.pi : ℂ)) * riemannDFT H_hat k y m *
                  riemannDFT H_hat (-k) y r) * (A j r : ℂ) =
              ∑ r : Fin n, ∑ y : Y, ∑ m : Fin n, ∑ k ∈ Q,
                (A i m : ℂ) * ((1 / (2 * Real.pi : ℂ)) * riemannDFT H_hat k y m *
                  riemannDFT H_hat (-k) y r) * (A j r : ℂ) :=
          Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun y _ ↦ Finset.sum_comm
        have h4 :
            ∑ r : Fin n, ∑ y : Y, ∑ m : Fin n, ∑ k ∈ Q,
                (A i m : ℂ) * ((1 / (2 * Real.pi : ℂ)) * riemannDFT H_hat k y m *
                  riemannDFT H_hat (-k) y r) * (A j r : ℂ) =
              ∑ r : Fin n, ∑ m : Fin n, ∑ y : Y, ∑ k ∈ Q,
                (A i m : ℂ) * ((1 / (2 * Real.pi : ℂ)) * riemannDFT H_hat k y m *
                  riemannDFT H_hat (-k) y r) * (A j r : ℂ) :=
          Finset.sum_congr rfl fun r _ ↦ Finset.sum_comm
        exact h1.trans (h2.trans (h3.trans h4))
    _ = ∑ r : Fin n, (∑ m : Fin n, (A i m : ℂ) *
          (∑ y : Y, ∑ k ∈ Q, (1 / (2 * Real.pi : ℂ)) * riemannDFT H_hat k y m *
            riemannDFT H_hat (-k) y r)) * (A j r : ℂ) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]

/-- Total shell power `P(Q) = Tr(C^(Q))`. -/
def shellPower {n : ℕ} (CQ : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  CQ.trace

theorem shellPower_def {n : ℕ} (CQ : Matrix (Fin n) (Fin n) ℝ) :
    shellPower CQ = CQ.trace := by rfl

/-- Conjugate symmetry `H̃^i(-k, y) = conj(H̃^i(k, y))` of the discrete Fourier transform
for real-valued latent fields `H`. -/
theorem riemannDFT_neg_eq_star {Y : Type*} {n N : ℕ}
    (H : Fin N → Y → Fin n → ℝ) (k : Fin N) (y : Y) (i : Fin n) :
    riemannDFT H (-k) y i = star (riemannDFT H k y i) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact Fin.elim0 k
  · have hNeZero : NeZero N := ⟨hN.ne'⟩
    rw [riemannDFT_def, riemannDFT_def, star_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [invFourierBasis_eq_fourierBasis_neg N s (-k), neg_neg, fourierBasis_def,
      invFourierBasis_def]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj :
        (starRingEnd ℂ) (-2 * (Real.pi : ℂ) * Complex.I * ((s : ℕ) * (k : ℕ) : ℝ) / (N : ℝ)) =
          2 * (Real.pi : ℂ) * Complex.I * ((s : ℕ) * (k : ℕ) : ℝ) / (N : ℝ) := by
      simp only [map_div₀, map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [hconj]
    ring

/-- The shell covariance matrix `shellCovariance H Q` is real symmetric for any `Q`. -/
theorem shellCovariance_isHermitian {Y : Type*} [Fintype Y] {n N : ℕ}
    (H : Fin N → Y → Fin n → ℝ) (Q : Finset (Fin N)) :
    (shellCovariance H Q).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, shellCovariance_apply]
  have hstar :
      star (∑ y : Y, ∑ k ∈ Q, (1 / (2 * Real.pi : ℂ)) * riemannDFT H k y i *
          riemannDFT H (-k) y j) =
        ∑ y : Y, ∑ k ∈ Q, (1 / (2 * Real.pi : ℂ)) * riemannDFT H k y j *
          riemannDFT H (-k) y i := by
    simp only [star_sum, star_mul, one_div, star_inv₀, Complex.star_def, map_ofNat,
      Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    have h1 : (starRingEnd ℂ) (riemannDFT H k y i) = riemannDFT H (-k) y i :=
      (riemannDFT_neg_eq_star H k y i).symm
    have h2 : (starRingEnd ℂ) (riemannDFT H (-k) y j) = riemannDFT H k y j := by
      simpa using (riemannDFT_neg_eq_star H (-k) y j).symm
    rw [h1, h2]
    ring
  rw [← hstar, Complex.star_def, Complex.conj_re]

/-- For symmetric shells (`∀ k ∈ Q, -k ∈ Q`), the complex shell-covariance sum is already real,
so `Complex.re` in `shellCovariance` discards zero imaginary part. -/
theorem shellCovariance_eq_complex_of_neg_mem {Y : Type*} [Fintype Y] {n N : ℕ}
    (H : Fin N → Y → Fin n → ℝ) (Q : Finset (Fin N)) (hQ : ∀ k ∈ Q, -k ∈ Q)
    (i j : Fin n) :
    ((shellCovariance H Q i j : ℝ) : ℂ) =
      ∑ y : Y, ∑ k ∈ Q, (1 / (2 * Real.pi : ℂ)) * riemannDFT H k y i *
        riemannDFT H (-k) y j := by
  rw [shellCovariance_apply]
  set S : ℂ := ∑ y : Y, ∑ k ∈ Q, (1 / (2 * Real.pi : ℂ)) * riemannDFT H k y i *
    riemannDFT H (-k) y j
  refine (Complex.conj_eq_iff_re.mp ?_ : (S.re : ℂ) = S)
  dsimp only [S]
  simp only [map_sum, map_mul, one_div, map_inv₀, map_ofNat, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  refine Finset.sum_bij (fun k _ ↦ -k) (fun k hk ↦ hQ k hk)
    (fun k₁ _ k₂ _ h ↦ neg_inj.mp h) (fun k hk ↦ ⟨-k, hQ k hk, neg_neg k⟩)
    (fun k _ ↦ ?_)
  have h1 : (starRingEnd ℂ) (riemannDFT H k y i) = riemannDFT H (-k) y i := by
    simpa [Complex.star_def] using (riemannDFT_neg_eq_star H k y i).symm
  have h2 : (starRingEnd ℂ) (riemannDFT H (-k) y j) = riemannDFT H k y j := by
    simpa [Complex.star_def] using (riemannDFT_neg_eq_star H (-k) y j).symm
  rw [h1, h2, neg_neg]

/-- Explicit Fourier-mode energy identity for total shell power: for real-valued `H`,
`P(Q) = Tr(C^(Q)) = ∑ y, ∑ k ∈ Q, ∑ i, (1 / (2π)) ‖H̃^i(k, y)‖²`
(`paper_NCA.tex`, Section 3.4, lines 440–445, with the `(1 / (2π)) ∑_y` prefactor from
`C^(Q)` restored). -/
theorem shellPower_shellCovariance_eq_sum {Y : Type*} [Fintype Y] {n N : ℕ}
    (H : Fin N → Y → Fin n → ℝ) (Q : Finset (Fin N)) :
    shellPower (shellCovariance H Q) =
      ∑ y : Y, ∑ k ∈ Q, ∑ i : Fin n, (1 / (2 * Real.pi)) * ‖riemannDFT H k y i‖ ^ 2 := by
  rw [shellPower_def, Matrix.trace]
  simp only [Matrix.diag_apply, shellCovariance_apply, Complex.re_sum]
  have hterm (i : Fin n) (y : Y) (k : Fin N) :
      Complex.re ((1 / (2 * Real.pi : ℂ)) * riemannDFT H k y i * riemannDFT H (-k) y i) =
        (1 / (2 * Real.pi)) * ‖riemannDFT H k y i‖ ^ 2 := by
    rw [riemannDFT_neg_eq_star, mul_assoc]
    have hmul : riemannDFT H k y i * star (riemannDFT H k y i) =
        ((‖riemannDFT H k y i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hmul]
    have hcast : (1 / (2 * (Real.pi : ℂ))) * ((‖riemannDFT H k y i‖ ^ 2 : ℝ) : ℂ) =
        (((1 / (2 * Real.pi)) * ‖riemannDFT H k y i‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [hcast, Complex.ofReal_re]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  exact Finset.sum_comm

/-- Orthogonal invariance of shell power `P(Q) = Tr(A C_hat^(Q) Aᵀ) = Tr(C_hat^(Q))`. -/
theorem shellPower_orthogonal_invariant {n : ℕ}
    {A CQ CQ_hat : Matrix (Fin n) (Fin n) ℝ}
    (hconj : CQ = A * CQ_hat * Aᵀ) (hAtA : Aᵀ * A = 1) :
    shellPower CQ = shellPower CQ_hat := by
  rw [shellPower_def, shellPower_def, hconj, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    hAtA, Matrix.one_mul]

/-- Spectral weight `ρ_n(Q) = vᵀ C^(Q) v` of a principal direction `v` on shell `Q`. -/
def spectralWeight {n : ℕ} (CQ : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  dotProduct v (CQ *ᵥ v)

theorem spectralWeight_def {n : ℕ} (CQ : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    spectralWeight CQ v = dotProduct v (CQ *ᵥ v) := by rfl

/-- Summing spectral weights `ρ_n(Q)` over all shells recovers the PCA eigenvalue `λ_n`. -/
theorem sum_spectralWeight_eq_eigenvalue {Κ : Type*} [Fintype Κ] {n : ℕ}
    {C : Matrix (Fin n) (Fin n) ℝ} {CQ : Κ → Matrix (Fin n) (Fin n) ℝ}
    {v : Fin n → ℝ} {lam : ℝ}
    (hsum : C = ∑ q : Κ, CQ q) (heig : C *ᵥ v = lam • v) (hnorm : dotProduct v v = 1) :
    ∑ q : Κ, spectralWeight (CQ q) v = lam := by
  calc
    ∑ q : Κ, spectralWeight (CQ q) v = ∑ q : Κ, dotProduct v (CQ q *ᵥ v) := by
      refine Finset.sum_congr rfl fun q _ ↦ spectralWeight_def (CQ q) v
    _ = dotProduct v ((∑ q : Κ, CQ q) *ᵥ v) := by
      simp_rw [Matrix.sum_mulVec, dotProduct_sum]
    _ = dotProduct v (lam • v) := by rw [← hsum, heig]
    _ = lam := by rw [dotProduct_smul, smul_eq_mul, hnorm, mul_one]

/-- Orthogonal invariance of the spectral weight `ρ_n(Q)` under `v = A *ᵥ v_hat` and
`C^(Q) = A * C_hat^(Q) * Aᵀ`. -/
theorem spectralWeight_orthogonal_invariant {n : ℕ}
    {A CQ CQ_hat : Matrix (Fin n) (Fin n) ℝ} {v v_hat : Fin n → ℝ}
    (hconj : CQ = A * CQ_hat * Aᵀ) (hvec : v = A *ᵥ v_hat) (hAtA : Aᵀ * A = 1) :
    spectralWeight CQ v = spectralWeight CQ_hat v_hat := by
  rw [spectralWeight_def, spectralWeight_def, hconj, hvec]
  calc
    dotProduct (A *ᵥ v_hat) ((A * CQ_hat * Aᵀ) *ᵥ (A *ᵥ v_hat))
      = dotProduct (A *ᵥ v_hat) (A *ᵥ (CQ_hat *ᵥ ((Aᵀ * A) *ᵥ v_hat))) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = dotProduct (A *ᵥ v_hat) (A *ᵥ (CQ_hat *ᵥ v_hat)) := by
        rw [hAtA, Matrix.one_mulVec]
    _ = dotProduct ((A *ᵥ v_hat) ᵥ* A) (CQ_hat *ᵥ v_hat) := by
        rw [Matrix.dotProduct_mulVec]
    _ = dotProduct (Aᵀ *ᵥ (A *ᵥ v_hat)) (CQ_hat *ᵥ v_hat) := by
        rw [← Matrix.mulVec_transpose]
    _ = dotProduct v_hat (CQ_hat *ᵥ v_hat) := by
        rw [Matrix.mulVec_mulVec, hAtA, Matrix.one_mulVec]

end FourierShellDecomposition

section WaveFourierModeInner

/-- Space-time `L^2` inner product `⟨u_k, u_k'⟩_{x,t}` of standing-wave Fourier modes
`u_k(x, t) = phi_k(x) cos(v √λ_k t)` over `[a, b] × [0, T]`. -/
noncomputable def waveFourierModeInner (a b T v lam_k lam_k' : ℝ)
    (phi_k phi_k' : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ∫ x in a..b,
    (phi_k x * Real.cos (v * Real.sqrt lam_k * t)) *
      (phi_k' x * Real.cos (v * Real.sqrt lam_k' * t))

theorem waveFourierModeInner_def (a b T v lam_k lam_k' : ℝ)
    (phi_k phi_k' : ℝ → ℝ) :
    waveFourierModeInner a b T v lam_k lam_k' phi_k phi_k' =
      ∫ t in (0 : ℝ)..T, ∫ x in a..b,
        (phi_k x * Real.cos (v * Real.sqrt lam_k * t)) *
          (phi_k' x * Real.cos (v * Real.sqrt lam_k' * t)) := by rfl

/-- Evaluation of the space-time inner product for orthonormal spatial modes `φ_k, φ_k'`:
off-diagonal inner products vanish, while diagonal inner products equal
`(1/2)(T + sin(2 v √λ_k T) / (2 v √λ_k))`. -/
theorem waveFourierModeInner_eq {ι : Type*} [DecidableEq ι] (k k' : ι)
    {a b T v lam_k lam_k' : ℝ} {phi_k phi_k' : ℝ → ℝ}
    (hv : 0 < v) (hlam : 0 < lam_k) (hlam_eq : k = k' → lam_k = lam_k')
    (horth : (∫ x in a..b, phi_k x * phi_k' x) = if k = k' then 1 else 0) :
    waveFourierModeInner a b T v lam_k lam_k' phi_k phi_k' =
      if k = k' then
        (1 / 2 : ℝ) * (T + Real.sin (2 * v * Real.sqrt lam_k * T) / (2 * v * Real.sqrt lam_k))
      else 0 := by
  have hspatial (t : ℝ) :
      (∫ x in a..b,
        (phi_k x * Real.cos (v * Real.sqrt lam_k * t)) *
          (phi_k' x * Real.cos (v * Real.sqrt lam_k' * t))) =
        (Real.cos (v * Real.sqrt lam_k * t) * Real.cos (v * Real.sqrt lam_k' * t)) *
          (∫ x in a..b, phi_k x * phi_k' x) := by
    have hfun :
        (fun x ↦ (phi_k x * Real.cos (v * Real.sqrt lam_k * t)) *
            (phi_k' x * Real.cos (v * Real.sqrt lam_k' * t))) =
          fun x ↦ (Real.cos (v * Real.sqrt lam_k * t) * Real.cos (v * Real.sqrt lam_k' * t)) *
            (phi_k x * phi_k' x) := by
      funext x
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
  rw [waveFourierModeInner_def]
  simp_rw [hspatial, horth]
  by_cases hkk' : k = k'
  · simp only [hkk', ↓reduceIte]
    have hlamk : lam_k = lam_k' := hlam_eq hkk'
    rw [← hlamk]
    simp_rw [mul_one, ← sq]
    set ω : ℝ := v * Real.sqrt lam_k
    have hω : ω ≠ 0 := mul_ne_zero hv.ne' (Real.sqrt_ne_zero'.mpr hlam)
    have hcomp :=
      intervalIntegral.integral_comp_mul_left (f := fun u : ℝ ↦ Real.cos u ^ 2)
        (a := (0 : ℝ)) (b := T) hω
    calc
      ∫ t in (0 : ℝ)..T, Real.cos (ω * t) ^ 2
        = ω⁻¹ * ∫ u in (ω * 0)..(ω * T), Real.cos u ^ 2 := by simpa [smul_eq_mul] using hcomp
      _ = ω⁻¹ * ((Real.cos (ω * T) * Real.sin (ω * T) -
            Real.cos (ω * 0) * Real.sin (ω * 0) + ω * T - ω * 0) / 2) := by
          rw [integral_cos_sq]
      _ = (1 / 2 : ℝ) * (T + Real.sin (2 * ω * T) / (2 * ω)) := by
          rw [mul_zero, Real.sin_zero, mul_zero, sub_zero, sub_zero]
          have hdouble : Real.sin (2 * ω * T) = 2 * Real.sin (ω * T) * Real.cos (ω * T) := by
            rw [show 2 * ω * T = 2 * (ω * T) by ring, Real.sin_two_mul]
          rw [hdouble]
          field_simp [hω]
          ring
      _ = (1 / 2 : ℝ) * (T + Real.sin (2 * v * Real.sqrt lam_k * T) / (2 * v * Real.sqrt lam_k)) :=
          by simp only [ω, mul_assoc]
  · simp [hkk']

end WaveFourierModeInner

end Papers.arxiv_2607_06348
