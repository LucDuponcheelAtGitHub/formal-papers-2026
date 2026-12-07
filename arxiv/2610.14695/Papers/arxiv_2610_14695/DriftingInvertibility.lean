module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Bücker, "The price of a weak shadow
   variable: inference under nonignorable missingness as relevance vanishes", arXiv:2610.14695
   (v3), https://arxiv.org/abs/2610.14695. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2610_14695.RepresenterFactorization
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Measure.MvPolynomialZeroLocus
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Drifting-Relevance Block Cancellation and Almost-Sure Invertibility

This module formalizes Parts 1–2 of Section 5.4 (Theorem 5.3)
of Michael Bücker's "The price of a weak shadow variable: inference under nonignorable missingness
as relevance vanishes" (`arXiv:2610.14695v3`):

- **Drifting-relevance empirical objects & exact block cancellation**: sample design matrix
  $\hat M_n$, missing-sieve mean $\hat v_n$, and representer weight
  $\hat q_n = \hat M_n^{-\mathrm{T}} \hat v_n$ along the local-to-zero relevance sequence
  $\rho_n = c / n^{1/2}$, together with exact cancellation of $n^{-1/2}$ across the two blocks.
- **Continuous mapping & almost-sure invertibility of $[A, M_0 + \xi]$**: continuous mapping on
  open full-measure loci, zero-locus nullity of matrix-valued Gaussian determinants, orthonormal
  complement of `col A`, and nonsingularity of $[A, M_0 + \xi]$ when $\Omega$ is positive definite
  on $(\mathrm{col}\,A)^\perp$.

All theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_14695

open Filter Matrix MeasureTheory ProbabilityTheory Real Set
open scoped Topology ProbabilityTheory NNReal ENNReal

/-- Block cancellation identity `(M * D(s))⁻¹ᵀ (D(s) *ᵥ v) = M⁻¹ᵀ v` for `s ≠ 0`. -/
theorem relevanceScaleMatrix_inv_transpose_mulVec {d₁ d₂ : ℕ}
    (M : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ) (v : Fin d₁ ⊕ Fin d₂ → ℝ)
    {s : ℝ} (hs : s ≠ 0) :
    (M * relevanceScaleMatrix d₁ d₂ s)⁻¹ᵀ *ᵥ (relevanceScaleMatrix d₁ d₂ s *ᵥ v) = M⁻¹ᵀ *ᵥ v := by
  rw [Matrix.mul_inv_rev, inv_relevanceScaleMatrix d₁ d₂ hs, Matrix.transpose_mul,
    transpose_relevanceScaleMatrix, Matrix.mulVec_mulVec, Matrix.mul_assoc,
    relevanceScaleMatrix_mul, inv_mul_cancel₀ hs, relevanceScaleMatrix_one, Matrix.mul_one]

/-! ### 1. Drifting-Relevance Empirical Objects and Exact Block Cancellation -/

section DriftingEmpirical

/-- Local-to-zero relevance sequence $\rho_n = c / \sqrt{n}$ (Theorem 5.3). -/
@[expose] noncomputable def driftingRho (c : ℝ) (n : ℕ) : ℝ := c / Real.sqrt (n : ℝ)

theorem driftingRho_def (c : ℝ) (n : ℕ) : driftingRho c n = c / Real.sqrt (n : ℝ) := rfl

@[simp, grind =]
theorem driftingRho_apply (c : ℝ) (n : ℕ) : driftingRho c n = c / Real.sqrt (n : ℝ) := rfl

/-- Empirical design matrix $\hat M_n$ under the drifting relevance $\rho_n = c / \sqrt{n}$. -/
@[expose] noncomputable def driftingDesignMatrix {Ω : Type*} {d₁ d₂ : ℕ} (c : ℝ)
    (R : ℕ → Ω → ℝ) (a : ℕ → Ω → Fin d₁ ⊕ Fin d₂ → ℝ) (b₀ : ℕ → Ω → Fin d₁ → ℝ)
    (k : ℕ → Ω → Fin d₂ → ℝ) (S ν : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ :=
  Matrix.of fun r s ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
    R i ω * a i ω r * relevanceSieve (driftingRho c n) (S i) (ν i) (b₀ i) (k i) ω s

theorem driftingDesignMatrix_def {Ω : Type*} {d₁ d₂ : ℕ} (c : ℝ) (R : ℕ → Ω → ℝ)
    (a : ℕ → Ω → Fin d₁ ⊕ Fin d₂ → ℝ) (b₀ : ℕ → Ω → Fin d₁ → ℝ) (k : ℕ → Ω → Fin d₂ → ℝ)
    (S ν : ℕ → Ω → ℝ) (n : ℕ) : driftingDesignMatrix c R a b₀ k S ν n = fun ω ↦ Matrix.of fun r s ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, R i ω * a i ω r *
        relevanceSieve (driftingRho c n) (S i) (ν i) (b₀ i) (k i) ω s := rfl

@[simp, grind =]
theorem driftingDesignMatrix_apply {Ω : Type*} {d₁ d₂ : ℕ} (c : ℝ) (R : ℕ → Ω → ℝ)
    (a : ℕ → Ω → Fin d₁ ⊕ Fin d₂ → ℝ) (b₀ : ℕ → Ω → Fin d₁ → ℝ) (k : ℕ → Ω → Fin d₂ → ℝ)
    (S ν : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (r s : Fin d₁ ⊕ Fin d₂) :
    driftingDesignMatrix c R a b₀ k S ν n ω r s = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      R i ω * a i ω r * relevanceSieve (driftingRho c n) (S i) (ν i) (b₀ i) (k i) ω s := rfl

/-- Empirical missing-sieve mean $\hat v_n$ under $\rho_n = c / \sqrt{n}$. -/
@[expose] noncomputable def driftingMissingSieveMean {Ω : Type*} {d₁ d₂ : ℕ} (c : ℝ)
    (R : ℕ → Ω → ℝ) (b₀ : ℕ → Ω → Fin d₁ → ℝ) (k : ℕ → Ω → Fin d₂ → ℝ)
    (S ν : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin d₁ ⊕ Fin d₂ → ℝ :=
  fun j ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
    (1 - R i ω) * relevanceSieve (driftingRho c n) (S i) (ν i) (b₀ i) (k i) ω j

theorem driftingMissingSieveMean_def {Ω : Type*} {d₁ d₂ : ℕ} (c : ℝ) (R : ℕ → Ω → ℝ)
    (b₀ : ℕ → Ω → Fin d₁ → ℝ) (k : ℕ → Ω → Fin d₂ → ℝ) (S ν : ℕ → Ω → ℝ) (n : ℕ) :
    driftingMissingSieveMean c R b₀ k S ν n = fun ω j ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      (1 - R i ω) * relevanceSieve (driftingRho c n) (S i) (ν i) (b₀ i) (k i) ω j := rfl

@[simp, grind =]
theorem driftingMissingSieveMean_apply {Ω : Type*} {d₁ d₂ : ℕ} (c : ℝ) (R : ℕ → Ω → ℝ)
    (b₀ : ℕ → Ω → Fin d₁ → ℝ) (k : ℕ → Ω → Fin d₂ → ℝ) (S ν : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) (j : Fin d₁ ⊕ Fin d₂) : driftingMissingSieveMean c R b₀ k S ν n ω j = (n : ℝ)⁻¹ *
      ∑ i ∈ Finset.range n, (1 - R i ω) *
        relevanceSieve (driftingRho c n) (S i) (ν i) (b₀ i) (k i) ω j := rfl

/-- Empirical first-block design matrix $A_n = n^{-1}\sum_{i=1}^n R_i a_i (b_i^0)^{\mathrm{T}}$. -/
@[expose] noncomputable def empBaseDesign {Ω : Type*} {d₁ d₂ : ℕ} (R : ℕ → Ω → ℝ)
    (a : ℕ → Ω → Fin d₁ ⊕ Fin d₂ → ℝ) (b₀ : ℕ → Ω → Fin d₁ → ℝ) (n : ℕ) (ω : Ω) :
    Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁) ℝ :=
  Matrix.of fun r j ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, R i ω * a i ω r * b₀ i ω j

theorem empBaseDesign_def {Ω : Type*} {d₁ d₂ : ℕ} (R : ℕ → Ω → ℝ)
    (a : ℕ → Ω → Fin d₁ ⊕ Fin d₂ → ℝ) (b₀ : ℕ → Ω → Fin d₁ → ℝ) (n : ℕ) :
    empBaseDesign R a b₀ n = fun ω ↦ Matrix.of fun r j ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, R i ω * a i ω r * b₀ i ω j := rfl

@[simp, grind =]
theorem empBaseDesign_apply {Ω : Type*} {d₁ d₂ : ℕ} (R : ℕ → Ω → ℝ)
    (a : ℕ → Ω → Fin d₁ ⊕ Fin d₂ → ℝ) (b₀ : ℕ → Ω → Fin d₁ → ℝ) (n : ℕ) (ω : Ω)
    (r : Fin d₁ ⊕ Fin d₂) (j : Fin d₁) : empBaseDesign R a b₀ n ω r j =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, R i ω * a i ω r * b₀ i ω j := rfl

/-- Rescaled empirical $Z$-block design matrix
$\Psi_n = c\, n^{-1}\sum R_i a_i S_i k_i^{\mathrm{T}} +
\sqrt{1 - \rho_n^2}\, n^{-1/2}\sum R_i a_i \nu_i k_i^{\mathrm{T}}$. -/
@[expose] noncomputable def empPsi {Ω : Type*} {d₁ d₂ : ℕ} (c : ℝ) (R : ℕ → Ω → ℝ)
    (a : ℕ → Ω → Fin d₁ ⊕ Fin d₂ → ℝ) (k : ℕ → Ω → Fin d₂ → ℝ) (S ν : ℕ → Ω → ℝ)
    (n : ℕ) (ω : Ω) : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₂) ℝ :=
  Matrix.of fun r j ↦ c * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, R i ω * a i ω r * (S i ω * k i ω j))
    + Real.sqrt (1 - driftingRho c n ^ 2) *
        ((Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, R i ω * a i ω r * (ν i ω * k i ω j))

theorem empPsi_def {Ω : Type*} {d₁ d₂ : ℕ} (c : ℝ) (R : ℕ → Ω → ℝ)
    (a : ℕ → Ω → Fin d₁ ⊕ Fin d₂ → ℝ) (k : ℕ → Ω → Fin d₂ → ℝ) (S ν : ℕ → Ω → ℝ) (n : ℕ) :
    empPsi c R a k S ν n = fun ω ↦ Matrix.of fun r j ↦
      c * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, R i ω * a i ω r * (S i ω * k i ω j)) +
        Real.sqrt (1 - driftingRho c n ^ 2) * ((Real.sqrt (n : ℝ))⁻¹ *
          ∑ i ∈ Finset.range n, R i ω * a i ω r * (ν i ω * k i ω j)) := rfl

@[simp, grind =]
theorem empPsi_apply {Ω : Type*} {d₁ d₂ : ℕ} (c : ℝ) (R : ℕ → Ω → ℝ)
    (a : ℕ → Ω → Fin d₁ ⊕ Fin d₂ → ℝ) (k : ℕ → Ω → Fin d₂ → ℝ) (S ν : ℕ → Ω → ℝ) (n : ℕ)
    (ω : Ω) (r : Fin d₁ ⊕ Fin d₂) (j : Fin d₂) : empPsi c R a k S ν n ω r j =
      c * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, R i ω * a i ω r * (S i ω * k i ω j)) +
        Real.sqrt (1 - driftingRho c n ^ 2) * ((Real.sqrt (n : ℝ))⁻¹ *
          ∑ i ∈ Finset.range n, R i ω * a i ω r * (ν i ω * k i ω j)) := rfl

/-- Empirical first-block missingness mean $\hat v_{0,n} = n^{-1}\sum (1 - R_i) b_i^0$. -/
@[expose] noncomputable def empMissingBase {Ω : Type*} {d₁ : ℕ} (R : ℕ → Ω → ℝ)
    (b₀ : ℕ → Ω → Fin d₁ → ℝ) (n : ℕ) (ω : Ω) : Fin d₁ → ℝ :=
  fun j ↦ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (1 - R i ω) * b₀ i ω j

theorem empMissingBase_def {Ω : Type*} {d₁ : ℕ} (R : ℕ → Ω → ℝ)
    (b₀ : ℕ → Ω → Fin d₁ → ℝ) (n : ℕ) : empMissingBase R b₀ n = fun ω j ↦
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (1 - R i ω) * b₀ i ω j := rfl

@[simp, grind =]
theorem empMissingBase_apply {Ω : Type*} {d₁ : ℕ} (R : ℕ → Ω → ℝ) (b₀ : ℕ → Ω → Fin d₁ → ℝ)
    (n : ℕ) (ω : Ω) (j : Fin d₁) :
    empMissingBase R b₀ n ω j = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (1 - R i ω) * b₀ i ω j := rfl

/-- Rescaled empirical $Z$-block missingness mean
$\Phi_n = c\,n^{-1}\sum (1-R_i)S_i k_i + \sqrt{1-\rho_n^2}\,n^{-1/2}\sum (1-R_i)\nu_i k_i$. -/
@[expose] noncomputable def empPhi {Ω : Type*} {d₂ : ℕ} (c : ℝ) (R : ℕ → Ω → ℝ)
    (k : ℕ → Ω → Fin d₂ → ℝ) (S ν : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin d₂ → ℝ :=
  fun j ↦ c * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (1 - R i ω) * (S i ω * k i ω j)) +
    Real.sqrt (1 - driftingRho c n ^ 2) *
      ((Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, (1 - R i ω) * (ν i ω * k i ω j))

theorem empPhi_def {Ω : Type*} {d₂ : ℕ} (c : ℝ) (R : ℕ → Ω → ℝ) (k : ℕ → Ω → Fin d₂ → ℝ)
    (S ν : ℕ → Ω → ℝ) (n : ℕ) : empPhi c R k S ν n = fun ω j ↦
      c * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (1 - R i ω) * (S i ω * k i ω j)) +
        Real.sqrt (1 - driftingRho c n ^ 2) * ((Real.sqrt (n : ℝ))⁻¹ *
          ∑ i ∈ Finset.range n, (1 - R i ω) * (ν i ω * k i ω j)) := rfl

@[simp, grind =]
theorem empPhi_apply {Ω : Type*} {d₂ : ℕ} (c : ℝ) (R : ℕ → Ω → ℝ) (k : ℕ → Ω → Fin d₂ → ℝ)
    (S ν : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (j : Fin d₂) : empPhi c R k S ν n ω j =
      c * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (1 - R i ω) * (S i ω * k i ω j)) +
        Real.sqrt (1 - driftingRho c n ^ 2) * ((Real.sqrt (n : ℝ))⁻¹ *
          ∑ i ∈ Finset.range n, (1 - R i ω) * (ν i ω * k i ω j)) := rfl

/-- Empirical representer weight $\hat q_n = \hat M_n^{-\mathrm{T}} \hat v_n$. -/
@[expose] noncomputable def driftingRepresenterWeight {Ω : Type*} {d₁ d₂ : ℕ} (c : ℝ)
    (R : ℕ → Ω → ℝ) (a : ℕ → Ω → Fin d₁ ⊕ Fin d₂ → ℝ) (b₀ : ℕ → Ω → Fin d₁ → ℝ)
    (k : ℕ → Ω → Fin d₂ → ℝ) (S ν : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : Fin d₁ ⊕ Fin d₂ → ℝ :=
  (driftingDesignMatrix c R a b₀ k S ν n ω)⁻¹ᵀ *ᵥ driftingMissingSieveMean c R b₀ k S ν n ω

theorem driftingRepresenterWeight_def {Ω : Type*} {d₁ d₂ : ℕ} (c : ℝ) (R : ℕ → Ω → ℝ)
    (a : ℕ → Ω → Fin d₁ ⊕ Fin d₂ → ℝ) (b₀ : ℕ → Ω → Fin d₁ → ℝ) (k : ℕ → Ω → Fin d₂ → ℝ)
    (S ν : ℕ → Ω → ℝ) (n : ℕ) : driftingRepresenterWeight c R a b₀ k S ν n = fun ω ↦
      (driftingDesignMatrix c R a b₀ k S ν n ω)⁻¹ᵀ *ᵥ
        driftingMissingSieveMean c R b₀ k S ν n ω := rfl

@[simp, grind =]
theorem driftingRepresenterWeight_apply {Ω : Type*} {d₁ d₂ : ℕ} (c : ℝ) (R : ℕ → Ω → ℝ)
    (a : ℕ → Ω → Fin d₁ ⊕ Fin d₂ → ℝ) (b₀ : ℕ → Ω → Fin d₁ → ℝ) (k : ℕ → Ω → Fin d₂ → ℝ)
    (S ν : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) (i : Fin d₁ ⊕ Fin d₂) :
    driftingRepresenterWeight c R a b₀ k S ν n ω i =
      ((driftingDesignMatrix c R a b₀ k S ν n ω)⁻¹ᵀ *ᵥ
        driftingMissingSieveMean c R b₀ k S ν n ω) i := rfl

private lemma drifting_block_split_sum {n : ℕ} (c : ℝ) (w S ν k : ℕ → ℝ) :
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, w i * ((c / Real.sqrt (n : ℝ) * S i +
        Real.sqrt (1 - (c / Real.sqrt (n : ℝ)) ^ 2) * ν i) * k i) =
      (c * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, w i * (S i * k i)) +
        Real.sqrt (1 - (c / Real.sqrt (n : ℝ)) ^ 2) *
          ((Real.sqrt (n : ℝ))⁻¹ * ∑ i ∈ Finset.range n, w i * (ν i * k i))) *
        (Real.sqrt (n : ℝ))⁻¹ := by
  have hinv : (Real.sqrt (n : ℝ))⁻¹ * (Real.sqrt (n : ℝ))⁻¹ = (n : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n)]
  have hsplit : (∑ i ∈ Finset.range n, w i * ((c / Real.sqrt (n : ℝ) * S i +
      Real.sqrt (1 - (c / Real.sqrt (n : ℝ)) ^ 2) * ν i) * k i)) =
      (c / Real.sqrt (n : ℝ)) * (∑ i ∈ Finset.range n, w i * (S i * k i)) +
        Real.sqrt (1 - (c / Real.sqrt (n : ℝ)) ^ 2) * (∑ i ∈ Finset.range n, w i * (ν i * k i)) :=
    by rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
       exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsplit, ← hinv]; ring

/-- **Exact block cancellation** (Section 5.4): for `0 < n`, `hatM_n` and `hatv_n`
factor through `D(n^{-1/2}) = relevanceScaleMatrix d₁ d₂ (√n)⁻¹`, so `n^{-1/2}` cancels
identically in `hatq_n = [A_n, Ψ_n]⁻¹ᵀ *ᵥ (hatv₀_n, Φ_n)`. -/
theorem drifting_block_cancellation {Ω : Type*} {d₁ d₂ : ℕ} (c : ℝ)
    (R : ℕ → Ω → ℝ) (a : ℕ → Ω → Fin d₁ ⊕ Fin d₂ → ℝ) (b₀ : ℕ → Ω → Fin d₁ → ℝ)
    (k : ℕ → Ω → Fin d₂ → ℝ) (S ν : ℕ → Ω → ℝ) {n : ℕ} (hn : 0 < n) (ω : Ω) :
    driftingDesignMatrix c R a b₀ k S ν n ω =
      Matrix.fromCols (empBaseDesign R a b₀ n ω) (empPsi c R a k S ν n ω) *
        relevanceScaleMatrix d₁ d₂ (Real.sqrt (n : ℝ))⁻¹ ∧
    driftingMissingSieveMean c R b₀ k S ν n ω =
      relevanceScaleMatrix d₁ d₂ (Real.sqrt (n : ℝ))⁻¹ *ᵥ
        Sum.elim (empMissingBase R b₀ n ω) (empPhi c R k S ν n ω) ∧
    (IsUnit (Matrix.fromCols (empBaseDesign R a b₀ n ω) (empPsi c R a k S ν n ω)) →
      IsUnit (driftingDesignMatrix c R a b₀ k S ν n ω) ∧
      driftingRepresenterWeight c R a b₀ k S ν n ω =
        (Matrix.fromCols (empBaseDesign R a b₀ n ω) (empPsi c R a k S ν n ω))⁻¹ᵀ *ᵥ
          Sum.elim (empMissingBase R b₀ n ω) (empPhi c R k S ν n ω)) := by
  have hM_eq : driftingDesignMatrix c R a b₀ k S ν n ω =
      Matrix.fromCols (empBaseDesign R a b₀ n ω) (empPsi c R a k S ν n ω) *
        relevanceScaleMatrix d₁ d₂ (Real.sqrt (n : ℝ))⁻¹ := by
    rw [relevanceScaleMatrix_def]; ext r s; rw [Matrix.mul_apply, Fintype.sum_sum_type]
    rcases s with j | j
    · simp [Matrix.fromCols, Matrix.fromBlocks, Matrix.one_apply, Matrix.zero_apply,
        relevanceSieve_inl]
    · simp only [Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₂,
        Matrix.smul_apply, Matrix.one_apply, Matrix.zero_apply, smul_eq_mul, mul_ite, mul_zero,
        mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const_zero, zero_add,
        driftingDesignMatrix_apply, empPsi_apply, relevanceSieve_inr, relevanceParam_apply,
        driftingRho_apply]
      exact drifting_block_split_sum c (fun i ↦ R i ω * a i ω r) (S · ω) (ν · ω) (k · ω j)
  have hv_eq : driftingMissingSieveMean c R b₀ k S ν n ω =
      relevanceScaleMatrix d₁ d₂ (Real.sqrt (n : ℝ))⁻¹ *ᵥ
        Sum.elim (empMissingBase R b₀ n ω) (empPhi c R k S ν n ω) := by
    ext j; rcases j with j | j
    · simp [relevanceScaleMatrix_mulVec_inl, relevanceSieve_inl]
    · simp only [driftingMissingSieveMean_apply, relevanceScaleMatrix_mulVec_inr, Sum.elim_inr,
        empPhi_apply, relevanceSieve_inr, relevanceParam_apply, driftingRho_apply]
      rw [mul_comm (Real.sqrt (n : ℝ))⁻¹]
      exact drifting_block_split_sum c (fun i ↦ 1 - R i ω) (S · ω) (ν · ω) (k · ω j)
  refine ⟨hM_eq, hv_eq, fun hunit ↦ ?_⟩
  have hscale_ne : (Real.sqrt (n : ℝ))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
  refine ⟨hM_eq ▸ hunit.mul (isUnit_relevanceScaleMatrix d₁ d₂ hscale_ne), ?_⟩
  rw [driftingRepresenterWeight_def]; dsimp only; rw [hM_eq, hv_eq]
  exact relevanceScaleMatrix_inv_transpose_mulVec _ _ hscale_ne

end DriftingEmpirical

/-! ### 2. Continuous Mapping on Open Full-Measure Loci and Invertibility of `[A, Ψ]` -/

section ContinuousMappingAndInvertibility

/-- **Continuous mapping theorem on an open full-measure locus**: if `X i → Z` in distribution,
`g` is measurable and continuous on an open set `U` with `(P'.map Z) Uᶜ = 0`, then `g ∘ X i → g ∘ Z`
in distribution. -/
theorem tendstoInDistribution_continuousOn_open
    {J E F Ω' : Type*} {Ω : J → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [TopologicalSpace E] [MeasurableSpace E] [OpensMeasurableSpace E] [HasOuterApproxClosed E]
    [TopologicalSpace F] [MeasurableSpace F] [OpensMeasurableSpace F]
    {l : Filter J} [l.IsCountablyGenerated] {X : (i : J) → Ω i → E} {Z : Ω' → E}
    {g : E → F} {U : Set E}
    (hXZ : TendstoInDistribution X l Z P P') (hg_meas : Measurable g)
    (hU_open : IsOpen U) (hg_cont : ContinuousOn g U) (hZU : (P'.map Z) Uᶜ = 0) :
    TendstoInDistribution (fun i ↦ g ∘ X i) l (g ∘ Z) P P' := by
  refine ⟨fun i ↦ hg_meas.comp_aemeasurable (hXZ.forall_aemeasurable i),
    hg_meas.comp_aemeasurable hXZ.aemeasurable_limit,
    tendsto_of_forall_isOpen_le_liminf' fun G hG ↦ ?_⟩
  let V : Set E := U ∩ g ⁻¹' G
  have hZ_bound : ((⟨P'.map (g ∘ Z), inferInstance⟩ : ProbabilityMeasure F) : Measure F) G ≤
      ((⟨P'.map Z, inferInstance⟩ : ProbabilityMeasure E) : Measure E) V := by
    change (P'.map (g ∘ Z)) G ≤ (P'.map Z) V
    rw [← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable hXZ.aemeasurable_limit,
      Measure.map_apply hg_meas hG.measurableSet]
    exact ((measure_mono fun x hx ↦ (em (x ∈ U)).imp (fun hxU ↦ ⟨hxU, hx⟩) id).trans
      (measure_union_le V Uᶜ)).trans_eq (by rw [hZU, add_zero])
  have h_liminf := ProbabilityMeasure.le_liminf_measure_open_of_tendsto hXZ.tendsto
    (hg_cont.isOpen_inter_preimage hU_open hG)
  have h_mono : (l.liminf fun i ↦
      ((⟨(P i).map (X i), inferInstance⟩ : ProbabilityMeasure E) : Measure E) V) ≤
      l.liminf fun i ↦
        ((⟨(P i).map (g ∘ X i), inferInstance⟩ : ProbabilityMeasure F) : Measure F) G := by
    refine Filter.liminf_le_liminf (Eventually.of_forall fun i ↦ ?_)
      (by isBoundedDefault) (by isBoundedDefault)
    change ((P i).map (X i)) V ≤ ((P i).map (g ∘ X i)) G
    rw [← AEMeasurable.map_map_of_aemeasurable hg_meas.aemeasurable (hXZ.forall_aemeasurable i),
      Measure.map_apply hg_meas hG.measurableSet]
    exact measure_mono Set.inter_subset_right
  exact (hZ_bound.trans h_liminf).trans h_mono

/-- **Gaussian matrix determinant non-vanishing**: if `Z` has nondegenerate multivariate Gaussian
law `multivariateGaussian 0 S` (`S.PosDef`) and `L` is a surjective linear map into `d₂ × d₂` real
matrices, then `m₀ + L (Z ω')` has nonzero determinant almost surely. -/
theorem multivariateGaussian_det_eq_zero_eq_zero
    {Ω' ι : Type*} {d₂ : ℕ} [Fintype ι] [DecidableEq ι]
    [MeasurableSpace Ω'] {P' : Measure Ω'}
    {Z : Ω' → EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ}
    (hS : S.PosDef) (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (m₀ : Matrix (Fin d₂) (Fin d₂) ℝ)
    (L : EuclideanSpace ℝ ι →ₗ[ℝ] Matrix (Fin d₂) (Fin d₂) ℝ)
    (hL : Function.Surjective L) :
    P' {ω' | (m₀ + L (Z ω')).det = 0} = 0 := by
  obtain ⟨C, hC⟩ := hS.exists_generalLinearGroup_mul_transpose_eq
  let C₀ : Matrix ι ι ℝ := (C : Matrix ι ι ℝ)
  let eLp : (ι → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ ι := (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm
  let T : (ι → ℝ) →ₗ[ℝ] Matrix (Fin d₂) (Fin d₂) ℝ :=
    L.comp (C₀.toEuclideanLin.comp eLp.toLinearMap)
  have hC_surj : Function.Surjective C₀.toEuclideanLin := fun y ↦
    ⟨WithLp.toLp 2 (C₀⁻¹ *ᵥ y.ofLp), WithLp.ofLp_injective 2 <| by
      change C₀ *ᵥ (C₀⁻¹ *ᵥ y.ofLp) = y.ofLp
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (C₀.isUnit_iff_isUnit_det.mp C.isUnit),
        Matrix.one_mulVec]⟩
  let Mpoly : Matrix (Fin d₂) (Fin d₂) (MvPolynomial ι ℝ) := Matrix.of fun r c ↦
    MvPolynomial.C (m₀ r c) + ∑ i : ι, MvPolynomial.C (T (Pi.single i 1) r c) * MvPolynomial.X i
  let Pdet : MvPolynomial ι ℝ := Mpoly.det
  have heval_det (x : ι → ℝ) : MvPolynomial.eval x Pdet = (m₀ + T x).det := by
    have hmap : Mpoly.map (MvPolynomial.eval x) = m₀ + T x := by
      ext r c
      have hx : x = ∑ i : ι, x i • Pi.single i (1 : ℝ) := by
        ext i; simp [Finset.sum_apply, Pi.single_apply]
      have hT : (T x) r c = ∑ i : ι, T (Pi.single i 1) r c * x i := by
        conv_lhs => rw [hx, map_sum]
        simp only [map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      simp [Mpoly, hT]
    dsimp only [Pdet]; rw [RingHom.map_det]
    change (Mpoly.map (MvPolynomial.eval x)).det = _; rw [hmap]
  have hP_ne : Pdet ≠ 0 := by
    obtain ⟨x₀, hx₀⟩ := (hL.comp (hC_surj.comp eLp.surjective)) (1 - m₀); intro h0
    change T x₀ = 1 - m₀ at hx₀
    have hev : MvPolynomial.eval x₀ Pdet = 0 := by simp [h0]
    rw [heval_det, hx₀, add_sub_cancel, Matrix.det_one] at hev; exact one_ne_zero hev
  let μstd : Measure (ι → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hpi_zero := MvPolynomial.measure_pi_setOfPred_eval_eq_zero (fun _ ↦ gaussianReal 0 1)
    Pdet hP_ne
  let φ : (ι → ℝ) → EuclideanSpace ℝ ι := fun x ↦ C₀.toEuclideanLin (WithLp.toLp 2 x)
  have hφ_meas : Measurable φ := (C₀.toEuclideanLin.continuous_of_finiteDimensional.comp
    (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℝ))).measurable
  have hlaw_eq : P'.map Z = μstd.map φ := by
    have hcomp : φ = (fun z : EuclideanSpace ℝ ι ↦ C₀.toEuclideanLin z + 0) ∘ WithLp.toLp 2 := by
      ext x i; simp [φ]
    have hstd : multivariateGaussian (0 : EuclideanSpace ℝ ι) 1 = μstd.map (WithLp.toLp 2) := by
      simpa [μstd] using TauCeti.Probability.multivariateGaussian_one_eq_map_pi 0
    rw [hZ.map_eq, hcomp, ← Measure.map_map (by fun_prop) (PiLp.continuous_toLp 2 _).measurable,
      ← hstd, TauCeti.Probability.map_affine_multivariateGaussian 0 Matrix.PosSemidef.one C₀ 0]
    simp [C₀, hC]
  have hset_meas : MeasurableSet {z : EuclideanSpace ℝ ι | (m₀ + L z).det = 0} :=
    (isClosed_singleton.preimage (Continuous.matrix_det
      (continuous_const.add L.continuous_of_finiteDimensional))).measurableSet
  rw [show P' {ω' | (m₀ + L (Z ω')).det = 0} =
      (P'.map Z) {z : EuclideanSpace ℝ ι | (m₀ + L z).det = 0} from
      (Measure.map_apply_of_aemeasurable hZ.aemeasurable hset_meas).symm,
    hlaw_eq, Measure.map_apply hφ_meas hset_meas]
  convert hpi_zero using 2; ext x
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, heval_det, T, LinearMap.comp_apply,
    LinearEquiv.coe_coe, eLp, WithLp.linearEquiv_symm_apply, φ]; rfl

/-- From injectivity of `A.mulVec` (`A` has full column rank `d₁`), construct an orthonormal basis
`U_perp` for `(col A)ᗮ` satisfying `U_perpᵀ * U_perp = 1` and `Aᵀ * U_perp = 0`. -/
theorem exists_orthonormalComplement_of_injective_mulVec {d₁ d₂ : ℕ}
    {A : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁) ℝ} (hA : Function.Injective A.mulVec) :
    ∃ U_perp : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₂) ℝ,
      U_perpᵀ * U_perp = 1 ∧ Aᵀ * U_perp = 0 := by
  have hlin_inj : Function.Injective A.toEuclideanLin := fun x y hxy ↦
    WithLp.ofLp_injective 2 (hA (congrArg WithLp.ofLp hxy))
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin d₁ ⊕ Fin d₂)) := (LinearMap.range A.toEuclideanLin)ᗮ
  have hdim_K : Module.finrank ℝ K = d₂ := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (LinearMap.range A.toEuclideanLin)
    rw [LinearMap.finrank_range_of_inj hlin_inj, finrank_euclideanSpace_fin,
      finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at hsum
    change d₁ + Module.finrank ℝ K = d₁ + d₂ at hsum; omega
  let b : OrthonormalBasis (Fin d₂) ℝ K := (stdOrthonormalBasis ℝ K).reindex (finCongr hdim_K)
  refine ⟨Matrix.of fun i j ↦ (b j : EuclideanSpace ℝ (Fin d₁ ⊕ Fin d₂)).ofLp i, ?_, ?_⟩
  · ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    have hinner := b.inner_eq_ite j₂ j₁
    simp only [Submodule.coe_inner, PiLp.inner_apply, RCLike.inner_apply, conj_trivial] at hinner
    simpa [eq_comm] using hinner
  · ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.zero_apply]
    let ai := A.toEuclideanLin (EuclideanSpace.single i 1)
    have hai_coord (p : Fin d₁ ⊕ Fin d₂) : ai.ofLp p = A p i := by
      change (A *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) p = A p i
      simp [Matrix.mulVec, dotProduct]
    have horth : inner ℝ ai (b j : EuclideanSpace ℝ (Fin d₁ ⊕ Fin d₂)) = 0 :=
      (Submodule.mem_orthogonal _ _).mp (b j).2 ai ⟨EuclideanSpace.single i 1, rfl⟩
    rw [← horth]; simp [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, hai_coord, mul_comm]

/-- Block invertibility equivalence `IsUnit [A, B] ↔ IsUnit (U_perpᵀ * B)` via `Q = [A, U_perp]`. -/
theorem isUnit_fromCols_iff_orthonormalComplement {d₁ d₂ : ℕ}
    {A : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁) ℝ} (hA : Function.Injective A.mulVec)
    {U_perp : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₂) ℝ}
    (hUU : U_perpᵀ * U_perp = 1) (hAU : Aᵀ * U_perp = 0)
    (B : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₂) ℝ) :
    IsUnit (Matrix.fromCols A B) ↔ IsUnit (U_perpᵀ * B) := by
  have hAtA_unit : IsUnit (Aᵀ * A) := (Matrix.PosDef.of_dotProduct_mulVec_pos
    (by simp [Matrix.IsHermitian]) fun x hx ↦ by
      have hAx_ne : A *ᵥ x ≠ 0 := fun h0 ↦ hx (hA (by simpa using h0))
      have hdot : x ⬝ᵥ (Aᵀ * A) *ᵥ x = ∑ i : Fin d₁ ⊕ Fin d₂, (A *ᵥ x) i ^ 2 := by
        rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [star_trivial, hdot]; obtain ⟨i, hi⟩ := Function.ne_iff.mp hAx_ne
      exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨i, Finset.mem_univ i, sq_pos_of_ne_zero hi⟩
    ).isUnit
  have hUA : U_perpᵀ * A = 0 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hAU
  let Q : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁ ⊕ Fin d₂) ℝ := Matrix.fromCols A U_perp
  have hQ_prod (C : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₂) ℝ) :
      Qᵀ * Matrix.fromCols A C = Matrix.fromBlocks (Aᵀ * A) (Aᵀ * C) 0 (U_perpᵀ * C) := by
    rw [Matrix.transpose_fromCols, Matrix.fromRows_mul_fromCols, hUA]
  have hQ_unit : IsUnit Qᵀ := by
    have hQtQ : IsUnit (Qᵀ * Q) := by
      rw [hQ_prod U_perp, hUU, Matrix.isUnit_fromBlocks_zero₂₁]; exact ⟨hAtA_unit, isUnit_one⟩
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hQtQ ⊢
    exact fun h0 ↦ hQtQ (by rw [Matrix.det_mul, h0, zero_mul])
  calc IsUnit (Matrix.fromCols A B)
      ↔ IsUnit (Qᵀ * Matrix.fromCols A B) :=
        ⟨fun hB ↦ hQ_unit.mul hB, fun hQB ↦ by
          have h1 : Qᵀ⁻¹ * (Qᵀ * Matrix.fromCols A B) = Matrix.fromCols A B := by
            rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (Qᵀ.isUnit_iff_isUnit_det.mp hQ_unit),
              Matrix.one_mul]
          exact h1 ▸ (isUnit_iff_exists_inv.mpr ⟨Qᵀ, Matrix.nonsing_inv_mul _
            (Qᵀ.isUnit_iff_isUnit_det.mp hQ_unit)⟩).mul hQB⟩
    _ ↔ IsUnit (Matrix.fromBlocks (Aᵀ * A) (Aᵀ * B) 0 (U_perpᵀ * B)) := by rw [hQ_prod B]
    _ ↔ IsUnit (Aᵀ * A) ∧ IsUnit (U_perpᵀ * B) := Matrix.isUnit_fromBlocks_zero₂₁
    _ ↔ IsUnit (U_perpᵀ * B) := and_iff_right hAtA_unit

/-- Covariance matrix $\Omega := \mathrm{var}\{\mathrm{vec}(R a \nu k^{\mathrm{T}})\}$
on column-stacked indices `Fin d₂ × (Fin d₁ ⊕ Fin d₂)` (Theorem 5.3). -/
@[expose] noncomputable def driftingCovMatrix {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Ω → ℝ) (a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ) (ν : Ω → ℝ)
    (k : Ω → Fin d₂ → ℝ) :
    Matrix (Fin d₂ × (Fin d₁ ⊕ Fin d₂)) (Fin d₂ × (Fin d₁ ⊕ Fin d₂)) ℝ :=
  TauCeti.covMatrix (P.map fun ω ↦
    WithLp.toLp 2 (Matrix.of fun r j ↦ R ω * a ω r * ν ω * k ω j).vec)

theorem driftingCovMatrix_def {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω] (P : Measure Ω)
    (R : Ω → ℝ) (a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ) (ν : Ω → ℝ) (k : Ω → Fin d₂ → ℝ) :
    driftingCovMatrix P R a ν k = TauCeti.covMatrix (P.map fun ω ↦
      WithLp.toLp 2 (Matrix.of fun r j ↦ R ω * a ω r * ν ω * k ω j).vec) := rfl

/-- Joint covariance matrix of `(vec(R a ν kᵀ), (1 - R) ν k)`. -/
@[expose] noncomputable def driftingJointCovMatrix {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Ω → ℝ) (a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ) (ν : Ω → ℝ)
    (k : Ω → Fin d₂ → ℝ) :
    Matrix ((Fin d₂ × (Fin d₁ ⊕ Fin d₂)) ⊕ Fin d₂)
      ((Fin d₂ × (Fin d₁ ⊕ Fin d₂)) ⊕ Fin d₂) ℝ :=
  TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (Sum.elim
    (Matrix.of fun r j ↦ R ω * a ω r * ν ω * k ω j).vec (fun j ↦ (1 - R ω) * ν ω * k ω j)))

theorem driftingJointCovMatrix_def {Ω : Type*} {d₁ d₂ : ℕ} [MeasurableSpace Ω]
    (P : Measure Ω) (R : Ω → ℝ) (a : Ω → Fin d₁ ⊕ Fin d₂ → ℝ) (ν : Ω → ℝ)
    (k : Ω → Fin d₂ → ℝ) :
    driftingJointCovMatrix P R a ν k = TauCeti.covMatrix (P.map fun ω ↦ WithLp.toLp 2 (Sum.elim
      (Matrix.of fun r j ↦ R ω * a ω r * ν ω * k ω j).vec
      (fun j ↦ (1 - R ω) * ν ω * k ω j))) := rfl

/-- **Almost-sure invertibility of `[A, M₀ + ξ]`**: when `A` has full column rank, `Ω` is positive
definite on `(col A)ᗮ`, and `vec(ξ) ~ N(0, Ω)`, the matrix `[A, M₀ + ξ]` is almost surely
invertible for any deterministic `M₀`. -/
theorem ae_isUnit_fromCols_gaussian {Ω' : Type*} {d₁ d₂ : ℕ}
    [MeasurableSpace Ω'] {P' : Measure Ω'}
    {A : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₁) ℝ} (hA : Function.Injective A.mulVec)
    {Cov : Matrix (Fin d₂ × (Fin d₁ ⊕ Fin d₂)) (Fin d₂ × (Fin d₁ ⊕ Fin d₂)) ℝ}
    (hCov_psd : Cov.PosSemidef)
    (hCov_perp : ∀ W : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₂) ℝ,
      W ≠ 0 → Aᵀ * W = 0 → 0 < W.vec ⬝ᵥ Cov *ᵥ W.vec)
    {ξ : Ω' → Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₂) ℝ}
    (hξ : HasLaw (fun ω' ↦ WithLp.toLp 2 (ξ ω').vec) (multivariateGaussian 0 Cov) P')
    (M₀ : Matrix (Fin d₁ ⊕ Fin d₂) (Fin d₂) ℝ) :
    P' {ω' | ¬ IsUnit (Matrix.fromCols A (M₀ + ξ ω'))} = 0 := by
  obtain ⟨U_perp, hUU, hAU⟩ := exists_orthonormalComplement_of_injective_mulVec hA
  let K_mat : Matrix (Fin d₂ × Fin d₂) (Fin d₂ × (Fin d₁ ⊕ Fin d₂)) ℝ :=
    Matrix.kronecker (1 : Matrix (Fin d₂) (Fin d₂) ℝ) U_perpᵀ
  let S_sub : Matrix (Fin d₂ × Fin d₂) (Fin d₂ × Fin d₂) ℝ := K_mat * Cov * K_matᵀ
  have hS_sub_pd : S_sub.PosDef := by
    have hpsd : S_sub.PosSemidef := by
      simpa only [S_sub, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hCov_psd.mul_mul_conjTranspose_same K_mat
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun y hy ↦ ?_
    let Y : Matrix (Fin d₂) (Fin d₂) ℝ := Matrix.of fun i j ↦ y (j, i)
    have hY_vec : Y.vec = y := by ext ⟨j, i⟩; simp [Y, Matrix.vec]
    have hW_ne : U_perp * Y ≠ 0 := fun h0 ↦ hy <| by
      rw [← hY_vec, show Y = 0 by rw [← Matrix.one_mul Y, ← hUU, Matrix.mul_assoc, h0,
        Matrix.mul_zero], Matrix.vec_zero]
    have hKt_y : K_matᵀ *ᵥ y = (U_perp * Y).vec := by
      have hKt : K_matᵀ = Matrix.kronecker (1 : Matrix (Fin d₂) (Fin d₂) ℝ) U_perp := by
        change (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin d₂) (Fin d₂) ℝ) U_perpᵀ)ᵀ = _
        rw [← Matrix.kroneckerMap_transpose, Matrix.transpose_one, Matrix.transpose_transpose]; rfl
      rw [hKt, ← hY_vec]; exact (Matrix.vec_mul_eq_mulVec U_perp Y).symm
    have hquad : y ⬝ᵥ S_sub *ᵥ y = (U_perp * Y).vec ⬝ᵥ Cov *ᵥ (U_perp * Y).vec := by
      rw [← hKt_y, show S_sub *ᵥ y = K_mat *ᵥ (Cov *ᵥ (K_matᵀ *ᵥ y)) by
        simp only [S_sub, Matrix.mul_assoc, Matrix.mulVec_mulVec],
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
    rw [star_trivial, hquad]
    exact hCov_perp (U_perp * Y) hW_ne (by rw [← Matrix.mul_assoc, hAU, Matrix.zero_mul])
  let Z_sub : Ω' → EuclideanSpace ℝ (Fin d₂ × Fin d₂) :=
    fun ω' ↦ K_mat.toEuclideanLin (WithLp.toLp 2 (ξ ω').vec)
  have hZ_sub : HasLaw Z_sub (multivariateGaussian 0 S_sub) P' := by
    have hKm := K_mat.toEuclideanLin.continuous_of_finiteDimensional.measurable
    refine ⟨hKm.comp_aemeasurable hξ.aemeasurable, ?_⟩
    change P'.map (K_mat.toEuclideanLin ∘ fun ω' ↦ WithLp.toLp 2 (ξ ω').vec) = _
    rw [← AEMeasurable.map_map_of_aemeasurable hKm.aemeasurable hξ.aemeasurable, hξ.map_eq]
    simpa [S_sub] using TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin d₂ × (Fin d₁ ⊕ Fin d₂))) hCov_psd K_mat 0
  let L : EuclideanSpace ℝ (Fin d₂ × Fin d₂) →ₗ[ℝ] Matrix (Fin d₂) (Fin d₂) ℝ :=
    { toFun := fun v ↦ Matrix.of fun i j ↦ v.ofLp (j, i)
      map_add' := fun u v ↦ by ext i j; simp
      map_smul' := fun r u ↦ by ext i j; simp }
  have heq_set : {ω' | ¬ IsUnit (Matrix.fromCols A (M₀ + ξ ω'))} =
      {ω' | (U_perpᵀ * M₀ + L (Z_sub ω')).det = 0} := by
    ext ω'; simp only [Set.mem_ofPred_eq]
    rw [isUnit_fromCols_iff_orthonormalComplement hA hUU hAU (M₀ + ξ ω'),
      Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    have hL_Z : L (Z_sub ω') = U_perpᵀ * ξ ω' := by
      ext i j
      have hv := congrFun (Matrix.vec_mul_eq_mulVec U_perpᵀ (ξ ω')) (j, i)
      simpa [L, Z_sub, K_mat, Matrix.vec] using hv.symm
    rw [hL_Z, Matrix.mul_add]
  rw [heq_set]
  exact multivariateGaussian_det_eq_zero_eq_zero hS_sub_pd hZ_sub (U_perpᵀ * M₀) L fun M ↦
    ⟨WithLp.toLp 2 M.vec, by ext i j; simp [L, Matrix.vec]⟩

end ContinuousMappingAndInvertibility

end Papers.arxiv_2610_14695
