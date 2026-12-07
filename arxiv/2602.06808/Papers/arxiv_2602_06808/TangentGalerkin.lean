module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Liu Liu, Limin Xu, and Zhenyi Zhu,
"Dynamical low-rank approximation for the semiclassical Schrödinger equation with uncertainties",
arXiv:2602.06808 (v2), https://arxiv.org/abs/2602.06808.
Original paper copyright (c) 2026 Liu Liu, Limin Xu, and Zhenyi Zhu, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2602_06808.Defs
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Tangent Space, Orthogonal Gauge, and Dynamical Low-Rank Galerkin System

This file formalizes the tangent space geometry of the rank-`r` separated manifold `𝓜ᵣ`, the
skew-Hermitian orthogonality derivative condition and orthogonal gauge, unique recovery of tangent
components under the orthogonal gauge, and the equivalence of variational residual minimization,
Dirac-Frenkel / Galerkin projection principle, and coupled dynamical low-rank (DLR) factor
evolution equations for the uncertain semiclassical Schrödinger equation. All statements are proved
in Lean under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.06808».tangentEval`: evaluation of a tangent perturbation
  `∑ᵢ ∑ⱼ (η_{X,i} S_{ij} W_j + X_i η_{S,ij} W_j + X_i S_{ij} η_{W,j})`.
* `Papers.«arxiv-2602.06808».IsSkewHermitianTangent`,
  `Papers.«arxiv-2602.06808».IsOrthogonalGauge`: skew-Hermitian basis-variation and orthogonal
  gauge conditions.
* `Papers.«arxiv-2602.06808».tangentSpace`: tangent space `𝓣_{ψ_A} 𝓜ᵣ` at `(X, S, W)`.
* `Papers.«arxiv-2602.06808».exists_isOrthogonalGauge_eq_tangentEval`,
  `Papers.«arxiv-2602.06808».skewHermitianTangentSet_eq_tangentSpace`: gauge-absorption equality.
* `Papers.«arxiv-2602.06808».hasDerivAt_lowRankEval`,
  `Papers.«arxiv-2602.06808».isSkewHermitianTangent_of_orthonormal_curve`,
  `Papers.«arxiv-2602.06808».curve_tangent_mem_tangentSpace`: curve differentiation in `𝓜ᵣ`.
* `Papers.«arxiv-2602.06808».erratum1_skewHermitian_decomp_not_unique`,
  `Papers.«arxiv-2602.06808».erratum1_real_skewSymm_decomp_not_unique`: component non-uniqueness
  under the skew-Hermitian condition alone (`r ≥ 1` complex, `r ≥ 2` real rotations).
* `Papers.«arxiv-2602.06808».tangent_unique_S`, `Papers.«arxiv-2602.06808».tangent_unique_W`,
  `Papers.«arxiv-2602.06808».tangent_unique_X`, `Papers.«arxiv-2602.06808».tangent_unique_W_inv`,
  `Papers.«arxiv-2602.06808».tangent_unique_X_inv`,
  `Papers.«arxiv-2602.06808».tangentEval_inj_of_isOrthogonalGauge`: orthogonal-gauge uniqueness.
* `Papers.«arxiv-2602.06808».dlr_galerkin_tfae`,
  `Papers.«arxiv-2602.06808».dlr_galerkin_iff_factor_eqs_ae`,
  `Papers.«arxiv-2602.06808».dlr_galerkin_iff_factor_eqs_pointwise`,
  `Papers.«arxiv-2602.06808».schrodinger_dlr_galerkin_iff_ae`,
  `Papers.«arxiv-2602.06808».schrodinger_dlr_galerkin_iff_pointwise`: variational and Galerkin
  equivalences.

## Source correspondence

* `\label{lemma: tangent space of M_r at psi_A}`, `\label{eq: derivative of orthogonality}`
  (`DLR.tex`): `tangentEval`, `IsSkewHermitianTangent`, `hasDerivAt_lowRankEval`,
  `isSkewHermitianTangent_of_orthonormal_curve`, `skewHermitianTangentSet_eq_tangentSpace`.
* `\label{eq: orthogonal gauge}` and `\label{eq: unique S}`–`\label{eq: unique X}` (`DLR.tex`):
  `IsOrthogonalGauge`, `tangentSpace`, `tangent_unique_S`, `tangent_unique_W`, `tangent_unique_X`,
  `tangentEval_inj_of_isOrthogonalGauge`.
* `\label{eq: Galerkin projection for semiclassical Schrodinger equation}`,
  `\label{eq: total_velocity}`–`\label{eq: dot_X}` (`DLR.tex`): `dlr_galerkin_tfae`,
  `dlr_galerkin_iff_factor_eqs_ae`, `dlr_galerkin_iff_factor_eqs_pointwise`,
  `schrodinger_dlr_galerkin_iff_ae`, `schrodinger_dlr_galerkin_iff_pointwise`.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology ComplexConjugate Matrix

namespace Papers.arxiv_2602_06808

/-! ### 1. Tangent vectors, skew-Hermitian condition, orthogonal gauge, and tangent space -/

/-- Evaluation of a tangent perturbation
`∑ᵢ ∑ⱼ (η_{X,i}(x) S_{ij} W_j(ξ) + X_i(x) η_{S,ij} W_j(ξ) + X_i(x) S_{ij} η_{W,j}(ξ))`
at a low-rank triple `(X, S, W)`. -/
def tangentEval {m n r : ℕ} (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ)
    (S : Matrix (Fin r) (Fin r) ℂ) (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
    (ηX : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (ηS : Matrix (Fin r) (Fin r) ℂ)
    (ηW : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑ i : Fin r, ∑ j : Fin r,
    (ηX i x * S i j * W j ξ + X i x * ηS i j * W j ξ + X i x * S i j * ηW j ξ)

theorem tangentEval_def {m n r : ℕ} (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ)
    (S : Matrix (Fin r) (Fin r) ℂ) (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
    (ηX : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (ηS : Matrix (Fin r) (Fin r) ℂ)
    (ηW : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) :
    tangentEval X S W ηX ηS ηW x ξ = ∑ i : Fin r, ∑ j : Fin r,
      (ηX i x * S i j * W j ξ + X i x * ηS i j * W j ξ + X i x * S i j * ηW j ξ) := rfl

section TangentEvalAlgebra
variable {m n r : ℕ} (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ)
  (S : Matrix (Fin r) (Fin r) ℂ) (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ) (c : ℂ)
  (ηX ηX₁ ηX₂ : Fin r → EuclideanSpace ℝ (Fin m) → ℂ)
  (ηS ηS₁ ηS₂ : Matrix (Fin r) (Fin r) ℂ)
  (ηW ηW₁ ηW₂ : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
  (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n))

/-- Decomposition of `tangentEval` into three `lowRankEval` summands for `X`, `S`, and `W`. -/
theorem tangentEval_eq_lowRankEval_add :
    tangentEval X S W ηX ηS ηW x ξ =
      lowRankEval ηX S W x ξ + lowRankEval X ηS W x ξ + lowRankEval X S ηW x ξ := by
  simp_rw [tangentEval_def, lowRankEval_def, ← Finset.sum_add_distrib]

@[simp, grind =] theorem tangentEval_zero_apply : tangentEval X S W 0 0 0 x ξ = 0 := by
  simp [tangentEval_def]
theorem tangentEval_zero : tangentEval X S W 0 0 0 = 0 := by
  ext x' ξ'; exact tangentEval_zero_apply X S W x' ξ'
@[simp, grind =] theorem tangentEval_add_apply :
    tangentEval X S W (ηX₁ + ηX₂) (ηS₁ + ηS₂) (ηW₁ + ηW₂) x ξ =
      tangentEval X S W ηX₁ ηS₁ ηW₁ x ξ + tangentEval X S W ηX₂ ηS₂ ηW₂ x ξ := by
  simp_rw [tangentEval_def, Pi.add_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem tangentEval_add : tangentEval X S W (ηX₁ + ηX₂) (ηS₁ + ηS₂) (ηW₁ + ηW₂) =
    tangentEval X S W ηX₁ ηS₁ ηW₁ + tangentEval X S W ηX₂ ηS₂ ηW₂ := by
  ext x' ξ'; exact tangentEval_add_apply X S W ηX₁ ηX₂ ηS₁ ηS₂ ηW₁ ηW₂ x' ξ'
@[simp, grind =] theorem tangentEval_neg_apply :
    tangentEval X S W (-ηX) (-ηS) (-ηW) x ξ = -tangentEval X S W ηX ηS ηW x ξ := by
  simp_rw [tangentEval_def, Pi.neg_apply, Matrix.neg_apply, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem tangentEval_neg : tangentEval X S W (-ηX) (-ηS) (-ηW) = -tangentEval X S W ηX ηS ηW := by
  ext x' ξ'; exact tangentEval_neg_apply X S W ηX ηS ηW x' ξ'
@[simp, grind =] theorem tangentEval_sub_apply :
    tangentEval X S W (ηX₁ - ηX₂) (ηS₁ - ηS₂) (ηW₁ - ηW₂) x ξ =
      tangentEval X S W ηX₁ ηS₁ ηW₁ x ξ - tangentEval X S W ηX₂ ηS₂ ηW₂ x ξ := by
  simp_rw [sub_eq_add_neg, tangentEval_add_apply, tangentEval_neg_apply]
theorem tangentEval_sub : tangentEval X S W (ηX₁ - ηX₂) (ηS₁ - ηS₂) (ηW₁ - ηW₂) =
    tangentEval X S W ηX₁ ηS₁ ηW₁ - tangentEval X S W ηX₂ ηS₂ ηW₂ := by
  ext x' ξ'; exact tangentEval_sub_apply X S W ηX₁ ηX₂ ηS₁ ηS₂ ηW₁ ηW₂ x' ξ'
@[simp, grind =] theorem tangentEval_smul_apply :
    tangentEval X S W (c • ηX) (c • ηS) (c • ηW) x ξ = c * tangentEval X S W ηX ηS ηW x ξ := by
  simp_rw [tangentEval_def, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
theorem tangentEval_smul :
    tangentEval X S W (c • ηX) (c • ηS) (c • ηW) = c • tangentEval X S W ηX ηS ηW := by
  ext x' ξ'; exact tangentEval_smul_apply X S W c ηX ηS ηW x' ξ'
end TangentEvalAlgebra

section TangentEvalL2
variable {m n r : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
  {X ηX : Fin r → EuclideanSpace ℝ (Fin m) → ℂ} {W ηW : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}

/-- When `X`, `ηX` belong to `L²(ℝᵐ)` and `W`, `ηW` belong to `MemRandomL2 π`,
`tangentEval X S W ηX ηS ηW` belongs to `MemJointL2 π`. -/
theorem memJointL2_tangentEval_of_memLp (hπ : IsProbDensity π) (hX : ∀ i, MemLp (X i) 2 volume)
    (S : Matrix (Fin r) (Fin r) ℂ) (hW : ∀ j, MemRandomL2 π (W j))
    (hηX : ∀ i, MemLp (ηX i) 2 volume) (ηS : Matrix (Fin r) (Fin r) ℂ)
    (hηW : ∀ j, MemRandomL2 π (ηW j)) : MemJointL2 π (tangentEval X S W ηX ηS ηW) := by
  have heq : tangentEval X S W ηX ηS ηW =
      (lowRankEval ηX S W + lowRankEval X ηS W) + lowRankEval X S ηW := by
    ext x ξ; exact tangentEval_eq_lowRankEval_add X S W ηX ηS ηW x ξ
  rw [heq]
  exact ((memJointL2_lowRankEval_of_memLp hπ hηX S hW).add
    (memJointL2_lowRankEval_of_memLp hπ hX ηS hW)).add
    (memJointL2_lowRankEval_of_memLp hπ hX S hηW)

/-- For orthonormal bases `X` and `W` and `L²` tangent components `ηX` and `ηW`,
`tangentEval X S W ηX ηS ηW` belongs to `MemJointL2 π`. -/
theorem memJointL2_tangentEval (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (S : Matrix (Fin r) (Fin r) ℂ) (hW : IsRandomOrthonormal π W)
    (hηX : ∀ i, MemLp (ηX i) 2 volume) (ηS : Matrix (Fin r) (Fin r) ℂ)
    (hηW : ∀ j, MemRandomL2 π (ηW j)) : MemJointL2 π (tangentEval X S W ηX ηS ηW) :=
  memJointL2_tangentEval_of_memLp hπ hX.memLp S (hW.memRandomL2 hπ) hηX ηS hηW

end TangentEvalL2

/-- Skew-Hermitian tangent condition for basis perturbations `(ηX, ηW)` relative to `(X, W)`:
`ηX i ∈ L²(ℝᵐ)`, `ηW j ∈ L²(ℝⁿ, π dξ)`, `⟨ηX_i, X_j⟩_x + ⟨X_i, ηX_j⟩_x = 0`, and
`⟨ηW_i, W_j⟩_ξ + ⟨W_i, ηW_j⟩_ξ = 0` for all `i, j`. -/
def IsSkewHermitianTangent {m n r : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
    (ηX : Fin r → EuclideanSpace ℝ (Fin m) → ℂ)
    (ηW : Fin r → EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  (∀ i, MemLp (ηX i) 2 volume) ∧ (∀ j, MemRandomL2 π (ηW j)) ∧
    (∀ i j, spatialInner (ηX i) (X j) + spatialInner (X i) (ηX j) = 0) ∧
    (∀ i j, randomInner π (ηW i) (W j) + randomInner π (W i) (ηW j) = 0)

theorem isSkewHermitianTangent_def {m n r : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
    (ηX : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (ηW : Fin r → EuclideanSpace ℝ (Fin n) → ℂ) :
    IsSkewHermitianTangent π X W ηX ηW =
      ((∀ i, MemLp (ηX i) 2 volume) ∧ (∀ j, MemRandomL2 π (ηW j)) ∧
        (∀ i j, spatialInner (ηX i) (X j) + spatialInner (X i) (ηX j) = 0) ∧
        (∀ i j, randomInner π (ηW i) (W j) + randomInner π (W i) (ηW j) = 0)) := rfl

@[simp, grind =] theorem isSkewHermitianTangent_iff {m n r : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {X ηX : Fin r → EuclideanSpace ℝ (Fin m) → ℂ} {W ηW : Fin r → EuclideanSpace ℝ (Fin n) → ℂ} :
    IsSkewHermitianTangent π X W ηX ηW ↔
      (∀ i, MemLp (ηX i) 2 volume) ∧ (∀ j, MemRandomL2 π (ηW j)) ∧
        (∀ i j, spatialInner (ηX i) (X j) + spatialInner (X i) (ηX j) = 0) ∧
        (∀ i j, randomInner π (ηW i) (W j) + randomInner π (W i) (ηW j) = 0) := Iff.rfl

/-- Horizontal orthogonal gauge condition for basis perturbations `(ηX, ηW)` relative to `(X, W)`:
`ηX i ∈ L²(ℝᵐ)`, `ηW j ∈ L²(ℝⁿ, π dξ)`, `⟨ηX_i, X_j⟩_x = 0`, and `⟨ηW_i, W_j⟩_ξ = 0`. -/
def IsOrthogonalGauge {m n r : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
    (ηX : Fin r → EuclideanSpace ℝ (Fin m) → ℂ)
    (ηW : Fin r → EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  (∀ i, MemLp (ηX i) 2 volume) ∧ (∀ j, MemRandomL2 π (ηW j)) ∧
    (∀ i j, spatialInner (ηX i) (X j) = 0) ∧
    (∀ i j, randomInner π (ηW i) (W j) = 0)

theorem isOrthogonalGauge_def {m n r : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
    (ηX : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (ηW : Fin r → EuclideanSpace ℝ (Fin n) → ℂ) :
    IsOrthogonalGauge π X W ηX ηW =
      ((∀ i, MemLp (ηX i) 2 volume) ∧ (∀ j, MemRandomL2 π (ηW j)) ∧
        (∀ i j, spatialInner (ηX i) (X j) = 0) ∧
        (∀ i j, randomInner π (ηW i) (W j) = 0)) := rfl

@[simp, grind =] theorem isOrthogonalGauge_iff {m n r : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {X ηX : Fin r → EuclideanSpace ℝ (Fin m) → ℂ} {W ηW : Fin r → EuclideanSpace ℝ (Fin n) → ℂ} :
    IsOrthogonalGauge π X W ηX ηW ↔
      (∀ i, MemLp (ηX i) 2 volume) ∧ (∀ j, MemRandomL2 π (ηW j)) ∧
        (∀ i j, spatialInner (ηX i) (X j) = 0) ∧
        (∀ i j, randomInner π (ηW i) (W j) = 0) := Iff.rfl

section GaugeClosure
variable {m n r : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
  {X ηX ηX₁ ηX₂ : Fin r → EuclideanSpace ℝ (Fin m) → ℂ}
  {W ηW ηW₁ ηW₂ : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}

/-- Every pair satisfying `IsOrthogonalGauge` also satisfies `IsSkewHermitianTangent`. -/
theorem IsOrthogonalGauge.isSkewHermitianTangent (h : IsOrthogonalGauge π X W ηX ηW) :
    IsSkewHermitianTangent π X W ηX ηW :=
  ⟨h.1, h.2.1, fun i j ↦ by rw [h.2.2.1 i j, ← star_spatialInner, h.2.2.1 j i, star_zero, add_zero],
    fun i j ↦ by rw [h.2.2.2 i j, ← star_randomInner, h.2.2.2 j i, star_zero, add_zero]⟩

theorem isSkewHermitianTangent_zero (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ) :
    IsSkewHermitianTangent π X W 0 0 :=
  ⟨fun _ ↦ MemLp.zero, fun _ ↦ memRandomL2_zero π, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

theorem IsSkewHermitianTangent.neg (h : IsSkewHermitianTangent π X W ηX ηW) :
    IsSkewHermitianTangent π X W (-ηX) (-ηW) :=
  ⟨fun i ↦ (h.1 i).neg, fun j ↦ (h.2.1 j).neg,
    fun i j ↦ by simp [← neg_add, h.2.2.1 i j], fun i j ↦ by simp [← neg_add, h.2.2.2 i j]⟩

theorem IsSkewHermitianTangent.real_smul (h : IsSkewHermitianTangent π X W ηX ηW) (c : ℝ) :
    IsSkewHermitianTangent π X W (c • ηX) (c • ηW) := by
  have hcX : ∀ k, (c • ηX) k = (c : ℂ) • ηX k := fun k ↦ by ext x; simp [Complex.real_smul]
  have hcW : ∀ k, (c • ηW) k = (c : ℂ) • ηW k := fun k ↦ by ext ξ; simp [Complex.real_smul]
  refine ⟨fun i ↦ by rw [hcX]; exact (h.1 i).const_smul (c : ℂ),
    fun j ↦ by rw [hcW]; exact (h.2.1 j).const_smul (c : ℂ), fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rw [hcX i, hcX j, spatialInner_smul_left, spatialInner_smul_right, Complex.star_def,
      Complex.conj_ofReal, ← mul_add, h.2.2.1 i j, mul_zero]
  · rw [hcW i, hcW j, randomInner_smul_left, randomInner_smul_right, Complex.star_def,
      Complex.conj_ofReal, ← mul_add, h.2.2.2 i j, mul_zero]

theorem IsSkewHermitianTangent.add (hπ : IsProbDensity π) (hX : ∀ i, MemLp (X i) 2 volume)
    (hW : ∀ j, MemRandomL2 π (W j)) (h₁ : IsSkewHermitianTangent π X W ηX₁ ηW₁)
    (h₂ : IsSkewHermitianTangent π X W ηX₂ ηW₂) :
    IsSkewHermitianTangent π X W (ηX₁ + ηX₂) (ηW₁ + ηW₂) := by
  refine ⟨fun i ↦ (h₁.1 i).add (h₂.1 i), fun j ↦ (h₁.2.1 j).add (h₂.2.1 j),
    fun i j ↦ ?_, fun i j ↦ ?_⟩
  · change spatialInner (ηX₁ i + ηX₂ i) (X j) + spatialInner (X i) (ηX₁ j + ηX₂ j) = 0
    rw [spatialInner_add_left (h₁.1 i) (h₂.1 i) (hX j),
      spatialInner_add_right (hX i) (h₁.1 j) (h₂.1 j)]
    linear_combination h₁.2.2.1 i j + h₂.2.2.1 i j
  · change randomInner π (ηW₁ i + ηW₂ i) (W j) + randomInner π (W i) (ηW₁ j + ηW₂ j) = 0
    rw [randomInner_add_left hπ (h₁.2.1 i) (h₂.2.1 i) (hW j),
      randomInner_add_right hπ (hW i) (h₁.2.1 j) (h₂.2.1 j)]
    linear_combination h₁.2.2.2 i j + h₂.2.2.2 i j

theorem IsSkewHermitianTangent.sub (hπ : IsProbDensity π) (hX : ∀ i, MemLp (X i) 2 volume)
    (hW : ∀ j, MemRandomL2 π (W j)) (h₁ : IsSkewHermitianTangent π X W ηX₁ ηW₁)
    (h₂ : IsSkewHermitianTangent π X W ηX₂ ηW₂) :
    IsSkewHermitianTangent π X W (ηX₁ - ηX₂) (ηW₁ - ηW₂) := by
  simpa only [sub_eq_add_neg] using h₁.add hπ hX hW h₂.neg

theorem isOrthogonalGauge_zero (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ) :
    IsOrthogonalGauge π X W 0 0 :=
  ⟨fun _ ↦ MemLp.zero, fun _ ↦ memRandomL2_zero π, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

theorem IsOrthogonalGauge.neg (h : IsOrthogonalGauge π X W ηX ηW) :
    IsOrthogonalGauge π X W (-ηX) (-ηW) :=
  ⟨fun i ↦ (h.1 i).neg, fun j ↦ (h.2.1 j).neg, fun i j ↦ by simp [h.2.2.1 i j],
    fun i j ↦ by simp [h.2.2.2 i j]⟩

theorem IsOrthogonalGauge.smul (h : IsOrthogonalGauge π X W ηX ηW) (c : ℂ) :
    IsOrthogonalGauge π X W (c • ηX) (c • ηW) :=
  ⟨fun i ↦ (h.1 i).const_smul c, fun j ↦ (h.2.1 j).const_smul c,
    fun i j ↦ by change spatialInner (c • ηX i) (X j) = 0; simp [h.2.2.1 i j],
    fun i j ↦ by change randomInner π (c • ηW i) (W j) = 0; simp [h.2.2.2 i j]⟩

theorem IsOrthogonalGauge.add (hπ : IsProbDensity π) (hX : ∀ i, MemLp (X i) 2 volume)
    (hW : ∀ j, MemRandomL2 π (W j)) (h₁ : IsOrthogonalGauge π X W ηX₁ ηW₁)
    (h₂ : IsOrthogonalGauge π X W ηX₂ ηW₂) :
    IsOrthogonalGauge π X W (ηX₁ + ηX₂) (ηW₁ + ηW₂) :=
  ⟨fun i ↦ (h₁.1 i).add (h₂.1 i), fun j ↦ (h₁.2.1 j).add (h₂.2.1 j),
    fun i j ↦ by
      change spatialInner (ηX₁ i + ηX₂ i) (X j) = 0
      rw [spatialInner_add_left (h₁.1 i) (h₂.1 i) (hX j), h₁.2.2.1 i j, h₂.2.2.1 i j, add_zero],
    fun i j ↦ by
      change randomInner π (ηW₁ i + ηW₂ i) (W j) = 0
      rw [randomInner_add_left hπ (h₁.2.1 i) (h₂.2.1 i) (hW j), h₁.2.2.2 i j, h₂.2.2.2 i j,
        add_zero]⟩

theorem IsOrthogonalGauge.sub (hπ : IsProbDensity π) (hX : ∀ i, MemLp (X i) 2 volume)
    (hW : ∀ j, MemRandomL2 π (W j)) (h₁ : IsOrthogonalGauge π X W ηX₁ ηW₁)
    (h₂ : IsOrthogonalGauge π X W ηX₂ ηW₂) :
    IsOrthogonalGauge π X W (ηX₁ - ηX₂) (ηW₁ - ηW₂) := by
  simpa only [sub_eq_add_neg] using h₁.add hπ hX hW h₂.neg
end GaugeClosure

/-- The tangent space `𝓣_{ψ_A} 𝓜ᵣ` at `(X, S, W)`, consisting of all wave-function perturbations
`tangentEval X S W ηX ηS ηW` with `(ηX, ηW)` satisfying `IsOrthogonalGauge π X W ηX ηW`. -/
def tangentSpace {m n r : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
    (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ) :
    Set (EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) :=
  {η | ∃ ηX ηS ηW, IsOrthogonalGauge π X W ηX ηW ∧ η = tangentEval X S W ηX ηS ηW}

theorem tangentSpace_def {m n r : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
    (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ) :
    tangentSpace π X S W =
      {η | ∃ ηX ηS ηW, IsOrthogonalGauge π X W ηX ηW ∧ η = tangentEval X S W ηX ηS ηW} := rfl

@[simp, grind =] theorem mem_tangentSpace_iff {m n r : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ} {S : Matrix (Fin r) (Fin r) ℂ}
    {W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
    {η : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ} :
    η ∈ tangentSpace π X S W ↔
      ∃ ηX ηS ηW, IsOrthogonalGauge π X W ηX ηW ∧ η = tangentEval X S W ηX ηS ηW := Iff.rfl

private lemma spatialInner_basis_linComb {m r : ℕ} {X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ}
    (hX : IsSpatialOrthonormal X) (c : Fin r → ℂ) (j : Fin r) :
    spatialInner (fun x ↦ ∑ k : Fin r, c k * X k x) (X j) = c j := by
  rw [spatialInner_sum_left Finset.univ (fun k _ ↦ (hX.memLp k).const_mul (c k)) (hX.memLp j)]
  have hk : ∀ k : Fin r, spatialInner (fun x ↦ c k * X k x) (X j) =
      c k * (if k = j then 1 else 0) := fun k ↦ by
    change spatialInner (c k • X k) (X j) = _; rw [spatialInner_smul_left, hX.2 k j]
  simp_rw [hk]; simp

private lemma randomInner_basis_linComb {n r : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ} (hπ : IsProbDensity π)
    (hW : IsRandomOrthonormal π W) (c : Fin r → ℂ) (j : Fin r) :
    randomInner π (fun ξ ↦ ∑ k : Fin r, c k * W k ξ) (W j) = c j := by
  rw [randomInner_sum_left Finset.univ hπ
    (fun k _ ↦ (hW.memRandomL2 hπ k).const_mul (c k)) (hW.memRandomL2 hπ j)]
  have hk : ∀ k : Fin r, randomInner π (fun ξ ↦ c k * W k ξ) (W j) =
      c k * (if k = j then 1 else 0) := fun k ↦ by
    change randomInner π (c k • W k) (W j) = _; rw [randomInner_smul_left, hW.2 k j]
  simp_rw [hk]; simp

private lemma lowRankEval_linComb_left {m n r : ℕ} (P S : Matrix (Fin r) (Fin r) ℂ)
    (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) :
    lowRankEval (fun i x' ↦ ∑ k : Fin r, P i k * X k x') S W x ξ =
      lowRankEval X (Pᵀ * S) W x ξ := by
  simp only [lowRankEval_def, Matrix.mul_apply, Matrix.transpose_apply]
  calc
    ∑ l : Fin r, ∑ j : Fin r, (∑ i : Fin r, P l i * X i x) * S l j * W j ξ
      = ∑ l : Fin r, ∑ i : Fin r, ∑ j : Fin r, X i x * (P l i * S l j) * W j ξ := by
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ i : Fin r, ∑ j : Fin r, X i x * (∑ l : Fin r, P l i * S l j) * W j ξ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp_rw [Finset.mul_sum, Finset.sum_mul]

private lemma lowRankEval_linComb_right {m n r : ℕ} (S Q : Matrix (Fin r) (Fin r) ℂ)
    (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) :
    lowRankEval X S (fun j ξ' ↦ ∑ k : Fin r, Q j k * W k ξ') x ξ =
      lowRankEval X (S * Q) W x ξ := by
  have hswap : ∀ (A : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (M : Matrix (Fin r) (Fin r) ℂ)
      (B : Fin r → EuclideanSpace ℝ (Fin n) → ℂ),
      lowRankEval A M B x ξ = lowRankEval B Mᵀ A ξ x := fun A M B ↦ by
    simp only [lowRankEval_def, Matrix.transpose_apply]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hswap, lowRankEval_linComb_left Q Sᵀ W X ξ x, hswap X (S * Q) W, Matrix.transpose_mul]

section TangentSpaceAPI
variable {m n r : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
  {X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ} {S : Matrix (Fin r) (Fin r) ℂ}
  {W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
  {η η₁ η₂ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}

theorem zero_mem_tangentSpace (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (S : Matrix (Fin r) (Fin r) ℂ)
    (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ) : 0 ∈ tangentSpace π X S W :=
  ⟨0, 0, 0, isOrthogonalGauge_zero π X W, (tangentEval_zero X S W).symm⟩
theorem neg_mem_tangentSpace (hη : η ∈ tangentSpace π X S W) : -η ∈ tangentSpace π X S W := by
  rcases hη with ⟨ηX, ηS, ηW, hg, rfl⟩
  exact ⟨-ηX, -ηS, -ηW, hg.neg, (tangentEval_neg X S W ηX ηS ηW).symm⟩
theorem smul_mem_tangentSpace (c : ℂ) (hη : η ∈ tangentSpace π X S W) :
    c • η ∈ tangentSpace π X S W := by
  rcases hη with ⟨ηX, ηS, ηW, hg, rfl⟩
  exact ⟨c • ηX, c • ηS, c • ηW, hg.smul c, (tangentEval_smul X S W c ηX ηS ηW).symm⟩
theorem add_mem_tangentSpace (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) (h₁ : η₁ ∈ tangentSpace π X S W)
    (h₂ : η₂ ∈ tangentSpace π X S W) : η₁ + η₂ ∈ tangentSpace π X S W := by
  rcases h₁ with ⟨ηX₁, ηS₁, ηW₁, hg₁, rfl⟩; rcases h₂ with ⟨ηX₂, ηS₂, ηW₂, hg₂, rfl⟩
  exact ⟨ηX₁ + ηX₂, ηS₁ + ηS₂, ηW₁ + ηW₂, hg₁.add hπ hX.memLp (hW.memRandomL2 hπ) hg₂,
    (tangentEval_add X S W ηX₁ ηX₂ ηS₁ ηS₂ ηW₁ ηW₂).symm⟩
theorem sub_mem_tangentSpace (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) (h₁ : η₁ ∈ tangentSpace π X S W)
    (h₂ : η₂ ∈ tangentSpace π X S W) : η₁ - η₂ ∈ tangentSpace π X S W := by
  rcases h₁ with ⟨ηX₁, ηS₁, ηW₁, hg₁, rfl⟩; rcases h₂ with ⟨ηX₂, ηS₂, ηW₂, hg₂, rfl⟩
  exact ⟨ηX₁ - ηX₂, ηS₁ - ηS₂, ηW₁ - ηW₂, hg₁.sub hπ hX.memLp (hW.memRandomL2 hπ) hg₂,
    (tangentEval_sub X S W ηX₁ ηX₂ ηS₁ ηS₂ ηW₁ ηW₂).symm⟩

/-- Every tangent vector in `tangentSpace π X S W` at orthonormal `(X, W)` belongs to
`MemJointL2 π`. -/
theorem memJointL2_of_mem_tangentSpace (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) (hη : η ∈ tangentSpace π X S W) : MemJointL2 π η := by
  rcases hη with ⟨ηX, ηS, ηW, hg, rfl⟩
  exact memJointL2_tangentEval hπ hX S hW hg.1 ηS hg.2.1

/-- Gauge-absorption lemma: for any `L²` perturbations `(ηX, ηS, ηW)` (without assuming any
orthogonality or skew-Hermitian relation), subtracting the basis projections from `ηX` and `ηW`
and absorbing them into `ηS'` produces an `IsOrthogonalGauge` triple `(ηX', ηS', ηW')` with the
exact same `tangentEval`. -/
theorem exists_isOrthogonalGauge_eq_tangentEval (hπ : IsProbDensity π)
    (hX : IsSpatialOrthonormal X) (hW : IsRandomOrthonormal π W) (S : Matrix (Fin r) (Fin r) ℂ)
    {ηX : Fin r → EuclideanSpace ℝ (Fin m) → ℂ} (hηX : ∀ i, MemLp (ηX i) 2 volume)
    (ηS : Matrix (Fin r) (Fin r) ℂ)
    {ηW : Fin r → EuclideanSpace ℝ (Fin n) → ℂ} (hηW : ∀ j, MemRandomL2 π (ηW j)) :
    ∃ ηX' ηS' ηW', IsOrthogonalGauge π X W ηX' ηW' ∧
      tangentEval X S W ηX ηS ηW = tangentEval X S W ηX' ηS' ηW' := by
  let P : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i k ↦ spatialInner (ηX i) (X k)
  let Q : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun j k ↦ randomInner π (ηW j) (W k)
  let pX : Fin r → EuclideanSpace ℝ (Fin m) → ℂ := fun i x ↦ ∑ k : Fin r, P i k * X k x
  let pW : Fin r → EuclideanSpace ℝ (Fin n) → ℂ := fun j ξ ↦ ∑ k : Fin r, Q j k * W k ξ
  have hpX : ∀ i, MemLp (pX i) 2 volume :=
    fun i ↦ memLp_finsetSum Finset.univ fun k _ ↦ (hX.memLp k).const_mul (P i k)
  have hpW : ∀ j, MemRandomL2 π (pW j) :=
    fun j ↦ memRandomL2_finset_sum Finset.univ fun k _ ↦ (hW.memRandomL2 hπ k).const_mul (Q j k)
  refine ⟨ηX - pX, ηS + Pᵀ * S + S * Q, ηW - pW, ?_, ?_⟩
  · refine ⟨fun i ↦ (hηX i).sub (hpX i), fun j ↦ (hηW j).sub (hpW j),
      fun i j ↦ ?_, fun i j ↦ ?_⟩
    · change spatialInner (ηX i - pX i) (X j) = 0
      rw [spatialInner_sub_left (hηX i) (hpX i) (hX.memLp j),
        spatialInner_basis_linComb hX (P i) j]; simp [P]
    · change randomInner π (ηW i - pW i) (W j) = 0
      rw [randomInner_sub_left hπ (hηW i) (hpW i) (hW.memRandomL2 hπ j),
        randomInner_basis_linComb hπ hW (Q i) j]; simp [Q]
  · ext x ξ
    rw [tangentEval_eq_lowRankEval_add, tangentEval_eq_lowRankEval_add]
    have h1 : lowRankEval (ηX - pX) S W x ξ =
        lowRankEval ηX S W x ξ - lowRankEval X (Pᵀ * S) W x ξ := by
      rw [← lowRankEval_linComb_left P S X W x ξ]
      simp_rw [lowRankEval_def, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]; rfl
    have h2 : lowRankEval X S (ηW - pW) x ξ =
        lowRankEval X S ηW x ξ - lowRankEval X (S * Q) W x ξ := by
      rw [← lowRankEval_linComb_right S Q X W x ξ]
      simp_rw [lowRankEval_def, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; rfl
    have h3 : lowRankEval X (ηS + Pᵀ * S + S * Q) W x ξ =
        lowRankEval X ηS W x ξ + lowRankEval X (Pᵀ * S) W x ξ + lowRankEval X (S * Q) W x ξ := by
      simp_rw [lowRankEval_def, Matrix.add_apply, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, h2, h3]; ring

/-- The set of tangent vectors generated by triples satisfying `IsSkewHermitianTangent` coincides
with `tangentSpace π X S W` (defined via `IsOrthogonalGauge`). -/
theorem skewHermitianTangentSet_eq_tangentSpace (hπ : IsProbDensity π)
    (hX : IsSpatialOrthonormal X) (S : Matrix (Fin r) (Fin r) ℂ) (hW : IsRandomOrthonormal π W) :
    {η | ∃ ηX ηS ηW, IsSkewHermitianTangent π X W ηX ηW ∧ η = tangentEval X S W ηX ηS ηW} =
      tangentSpace π X S W := by
  ext η; simp only [Set.mem_ofPred_eq, mem_tangentSpace_iff]
  exact ⟨fun ⟨ηX, ηS, ηW, hsk, h⟩ ↦ h ▸ exists_isOrthogonalGauge_eq_tangentEval hπ hX hW S
    hsk.1 ηS hsk.2.1, fun ⟨ηX, ηS, ηW, hg, h⟩ ↦ ⟨ηX, ηS, ηW, hg.isSkewHermitianTangent, h⟩⟩

end TangentSpaceAPI

/-! ### 2. Curve differentiation on `𝓜ᵣ` and non-uniqueness under skew-Hermitian perturbations -/

private lemma memLp_deriv_zero_of_dominated {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {δ : ℝ} (hδ : 0 < δ) {u du : ℝ → α → ℂ} {B : α → ℝ}
    (hu_meas : ∀ τ ∈ Set.Ioo (-δ) δ, AEStronglyMeasurable (u τ) μ)
    (hu_deriv : ∀ τ ∈ Set.Ioo (-δ) δ, ∀ a, HasDerivAt (fun s ↦ u s a) (du τ a) τ)
    (hB_mem : MemLp B 2 μ) (hB_bound : ∀ τ ∈ Set.Ioo (-δ) δ, ∀ a, ‖du τ a‖ ≤ B a) :
    MemLp (du 0) 2 μ := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  let h : ℕ → ℝ := fun k ↦ (δ / 2) / ((k : ℝ) + 1)
  have hh_pos : ∀ k, 0 < h k := fun k ↦ div_pos (half_pos hδ) (by positivity)
  have hh_mem : ∀ k, h k ∈ Set.Ioo (-δ) δ := fun k ↦
    ⟨lt_trans (neg_lt_zero.mpr hδ) (hh_pos k),
      (div_le_div_of_nonneg_left (by positivity) one_pos
        (by linarith [Nat.cast_nonneg (α := ℝ) k])).trans_lt (by linarith)⟩
  have hh_tendsto : Tendsto h atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun k ↦ (hh_pos k).ne'⟩
    have hinv : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [h, div_eq_mul_inv] using tendsto_const_nhds.mul hinv
  have hmeas_seq : ∀ k, AEStronglyMeasurable (fun a ↦ slope (fun s ↦ u s a) 0 (h k)) μ := fun k ↦ by
    simp_rw [slope_def_module]
    exact ((hu_meas (h k) (hh_mem k)).sub (hu_meas 0 h0)).const_smul (h k - 0)⁻¹
  have hdu_meas : AEStronglyMeasurable (du 0) μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hmeas_seq
      (Eventually.of_forall fun a ↦ (hu_deriv 0 h0 a).tendsto_slope.comp hh_tendsto)
  refine hB_mem.of_le_mul (c := 1) hdu_meas (Eventually.of_forall fun a ↦ ?_)
  rw [one_mul, Real.norm_of_nonneg (le_trans (norm_nonneg _) (hB_bound 0 h0 a))]
  exact hB_bound 0 h0 a

private lemma norm_le_of_hasDerivAt_Ioo {δ : ℝ} (hδ : 0 < δ) {f df : ℝ → ℂ} {C : ℝ}
    (hf : ∀ τ ∈ Set.Ioo (-δ) δ, HasDerivAt f (df τ) τ)
    (hdf : ∀ τ ∈ Set.Ioo (-δ) δ, ‖df τ‖ ≤ C) {τ : ℝ} (hτ : τ ∈ Set.Ioo (-δ) δ) :
    ‖f τ‖ ≤ ‖f 0‖ + δ * C := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hC : 0 ≤ C := le_trans (norm_nonneg _) (hdf 0 h0)
  have hlip : ‖f τ - f 0‖ ≤ C * ‖τ - 0‖ :=
    (convex_Ioo (-δ) δ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs ↦ (hf s hs).hasDerivWithinAt) hdf h0 hτ
  have hτ_le : ‖τ - 0‖ ≤ δ := by
    rw [sub_zero, Real.norm_eq_abs, abs_le]; exact ⟨hτ.1.le, hτ.2.le⟩
  calc
    ‖f τ‖ = ‖f 0 + (f τ - f 0)‖ := by ring_nf
    _ ≤ ‖f 0‖ + ‖f τ - f 0‖ := norm_add_le _ _
    _ ≤ ‖f 0‖ + C * ‖τ - 0‖ := by linarith
    _ ≤ ‖f 0‖ + C * δ := add_le_add_right (mul_le_mul_of_nonneg_left hτ_le hC) _
    _ = ‖f 0‖ + δ * C := by ring

private lemma hasDerivAt_integral_mul_star_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {δ : ℝ} (hδ : 0 < δ) {u v du dv : ℝ → α → ℂ} {B : α → ℝ}
    (hu_meas : ∀ τ ∈ Set.Ioo (-δ) δ, AEStronglyMeasurable (u τ) μ)
    (hv_meas : ∀ τ ∈ Set.Ioo (-δ) δ, AEStronglyMeasurable (v τ) μ)
    (hu0 : MemLp (u 0) 2 μ) (hv0 : MemLp (v 0) 2 μ)
    (hu_deriv : ∀ τ ∈ Set.Ioo (-δ) δ, ∀ a, HasDerivAt (fun s ↦ u s a) (du τ a) τ)
    (hv_deriv : ∀ τ ∈ Set.Ioo (-δ) δ, ∀ a, HasDerivAt (fun s ↦ v s a) (dv τ a) τ)
    (hB_mem : MemLp B 2 μ) (hBu : ∀ τ ∈ Set.Ioo (-δ) δ, ∀ a, ‖du τ a‖ ≤ B a)
    (hBv : ∀ τ ∈ Set.Ioo (-δ) δ, ∀ a, ‖dv τ a‖ ≤ B a) :
    HasDerivAt (fun τ ↦ ∫ a, u τ a * star (v τ a) ∂μ)
      (∫ a, du 0 a * star (v 0 a) ∂μ + ∫ a, u 0 a * star (dv 0 a) ∂μ) 0 := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hdu0 := memLp_deriv_zero_of_dominated hδ hu_meas hu_deriv hB_mem hBu
  have hdv0 := memLp_deriv_zero_of_dominated hδ hv_meas hv_deriv hB_mem hBv
  let F : ℝ → α → ℂ := fun τ a ↦ u τ a * star (v τ a)
  let F' : ℝ → α → ℂ := fun τ a ↦ du τ a * star (v τ a) + u τ a * star (dv τ a)
  let bound : α → ℝ := fun a ↦ B a * (‖v 0 a‖ + δ * B a) + (‖u 0 a‖ + δ * B a) * B a
  have hs : Set.Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ
  have hF_meas : ∀ᶠ τ in 𝓝 (0 : ℝ), AEStronglyMeasurable (F τ) μ := by
    filter_upwards [hs] with τ hτ; exact (hu_meas τ hτ).mul (hv_meas τ hτ).star
  have hF'_meas : AEStronglyMeasurable (F' 0) μ :=
    (hdu0.aestronglyMeasurable.mul hv0.aestronglyMeasurable.star).add
      (hu0.aestronglyMeasurable.mul hdv0.aestronglyMeasurable.star)
  have h_bound : ∀ᵐ a ∂μ, ∀ τ ∈ Set.Ioo (-δ) δ, ‖F' τ a‖ ≤ bound a := by
    refine Eventually.of_forall fun a τ hτ ↦ ?_
    have hBa : 0 ≤ B a := le_trans (norm_nonneg _) (hBu 0 h0 a)
    have hu_le := norm_le_of_hasDerivAt_Ioo hδ (fun s hs ↦ hu_deriv s hs a)
      (fun s hs ↦ hBu s hs a) hτ
    have hv_le := norm_le_of_hasDerivAt_Ioo hδ (fun s hs ↦ hv_deriv s hs a)
      (fun s hs ↦ hBv s hs a) hτ
    calc
      ‖du τ a * star (v τ a) + u τ a * star (dv τ a)‖
        ≤ ‖du τ a * star (v τ a)‖ + ‖u τ a * star (dv τ a)‖ := norm_add_le _ _
      _ = ‖du τ a‖ * ‖v τ a‖ + ‖u τ a‖ * ‖dv τ a‖ := by simp
      _ ≤ B a * (‖v 0 a‖ + δ * B a) + (‖u 0 a‖ + δ * B a) * B a :=
        add_le_add (mul_le_mul (hBu τ hτ a) hv_le (norm_nonneg _) hBa)
          (mul_le_mul hu_le (hBv τ hτ a) (norm_nonneg _)
            (add_nonneg (norm_nonneg _) (mul_nonneg hδ.le hBa)))
  have hbound_int : Integrable bound μ := by
    have heq : bound = fun a ↦ B a * ‖v 0 a‖ + ‖u 0 a‖ * B a + (2 * δ) * (B a * B a) := by
      ext a; simp only [bound]; ring
    rw [heq]
    exact ((hB_mem.integrable_mul hv0.norm).add (hu0.norm.integrable_mul hB_mem)).add
      ((hB_mem.integrable_mul hB_mem).const_mul (2 * δ))
  have h_diff : ∀ᵐ a ∂μ, ∀ τ ∈ Set.Ioo (-δ) δ, HasDerivAt (F · a) (F' τ a) τ :=
    Eventually.of_forall fun a τ hτ ↦ (hu_deriv τ hτ a).mul (hv_deriv τ hτ a).star
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas
    (integrable_mul_star_memLp hu0 hv0) hF'_meas h_bound hbound_int h_diff).2
  rwa [integral_add (integrable_mul_star_memLp hdu0 hv0)
    (integrable_mul_star_memLp hu0 hdv0)] at hmain
where
  integrable_mul_star_memLp {w₁ w₂ : α → ℂ} (hw₁ : MemLp w₁ 2 μ) (hw₂ : MemLp w₂ 2 μ) :
      Integrable (fun a ↦ w₁ a * star (w₂ a)) μ := by
    refine (integrable_congr ?_).mp (L2.integrable_inner (𝕜 := ℂ) (hw₂.toLp w₂) (hw₁.toLp w₁))
    filter_upwards [hw₁.coeFn_toLp, hw₂.coeFn_toLp] with a ha₁ ha₂
    simp [RCLike.inner_apply, ha₁, ha₂]

section CurveDifferentiation
variable {m n r : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ} {δ : ℝ}
  {X_c dX_c : ℝ → Fin r → EuclideanSpace ℝ (Fin m) → ℂ}
  {S_c : ℝ → Matrix (Fin r) (Fin r) ℂ} {dS : Matrix (Fin r) (Fin r) ℂ}
  {W_c dW_c : ℝ → Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
  {B_X : EuclideanSpace ℝ (Fin m) → ℝ} {B_W : EuclideanSpace ℝ (Fin n) → ℝ}

/-- Pointwise Leibniz differentiation rule for a curve `(X_c τ, S_c τ, W_c τ)` of separated
rank-`r` expansions. -/
theorem hasDerivAt_lowRankEval {dX : Fin r → EuclideanSpace ℝ (Fin m) → ℂ}
    {dW : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
    {x : EuclideanSpace ℝ (Fin m)} {ξ : EuclideanSpace ℝ (Fin n)} {τ₀ : ℝ}
    (hX : ∀ i, HasDerivAt (fun τ ↦ X_c τ i x) (dX i x) τ₀)
    (hS : ∀ i j, HasDerivAt (fun τ ↦ S_c τ i j) (dS i j) τ₀)
    (hW : ∀ j, HasDerivAt (fun τ ↦ W_c τ j ξ) (dW j ξ) τ₀) :
    HasDerivAt (fun τ ↦ lowRankEval (X_c τ) (S_c τ) (W_c τ) x ξ)
      (tangentEval (X_c τ₀) (S_c τ₀) (W_c τ₀) dX dS dW x ξ) τ₀ := by
  simp_rw [lowRankEval_def, tangentEval_def]
  refine HasDerivAt.fun_sum fun i _ ↦ HasDerivAt.fun_sum fun j _ ↦ ?_
  simpa only [add_mul] using ((hX i).fun_mul (hS i j)).fun_mul (hW j)

/-- Dominated product-rule differentiation for `τ ↦ spatialInner (X_c τ i) (X_c τ j)` at `τ = 0`
under a spatial `L²` domination bound `‖dX_c τ k x‖ ≤ B_X x`. -/
theorem hasDerivAt_spatialInner (hδ : 0 < δ)
    (hX_meas : ∀ τ ∈ Set.Ioo (-δ) δ, ∀ k, AEStronglyMeasurable (X_c τ k) volume)
    (hX0 : ∀ k, MemLp (X_c 0 k) 2 volume)
    (hX_deriv : ∀ τ ∈ Set.Ioo (-δ) δ, ∀ k x, HasDerivAt (fun s ↦ X_c s k x) (dX_c τ k x) τ)
    (hBX_mem : MemLp B_X 2 volume) (hBX_bound : ∀ τ ∈ Set.Ioo (-δ) δ, ∀ k x, ‖dX_c τ k x‖ ≤ B_X x)
    (i j : Fin r) :
    HasDerivAt (fun τ ↦ spatialInner (X_c τ i) (X_c τ j))
      (spatialInner (dX_c 0 i) (X_c 0 j) + spatialInner (X_c 0 i) (dX_c 0 j)) 0 := by
  simp_rw [spatialInner_def]
  exact hasDerivAt_integral_mul_star_zero hδ
    (fun τ hτ ↦ hX_meas τ hτ i) (fun τ hτ ↦ hX_meas τ hτ j) (hX0 i) (hX0 j)
    (fun τ hτ x ↦ hX_deriv τ hτ i x) (fun τ hτ x ↦ hX_deriv τ hτ j x)
    hBX_mem (fun τ hτ x ↦ hBX_bound τ hτ i x) (fun τ hτ x ↦ hBX_bound τ hτ j x)

/-- Dominated product-rule differentiation for `τ ↦ randomInner π (W_c τ i) (W_c τ j)` at `τ = 0`
under a `randomMeasure π` `L²` domination bound `‖dW_c τ k ξ‖ ≤ B_W ξ`. -/
theorem hasDerivAt_randomInner (hπ : IsProbDensity π) (hδ : 0 < δ)
    (hW_meas : ∀ τ ∈ Set.Ioo (-δ) δ, ∀ k, AEStronglyMeasurable (W_c τ k) (randomMeasure π))
    (hW0 : ∀ k, MemRandomL2 π (W_c 0 k))
    (hW_deriv : ∀ τ ∈ Set.Ioo (-δ) δ, ∀ k ξ, HasDerivAt (fun s ↦ W_c s k ξ) (dW_c τ k ξ) τ)
    (hBW_mem : MemLp B_W 2 (randomMeasure π))
    (hBW_bound : ∀ τ ∈ Set.Ioo (-δ) δ, ∀ k ξ, ‖dW_c τ k ξ‖ ≤ B_W ξ) (i j : Fin r) :
    HasDerivAt (fun τ ↦ randomInner π (W_c τ i) (W_c τ j))
      (randomInner π (dW_c 0 i) (W_c 0 j) + randomInner π (W_c 0 i) (dW_c 0 j)) 0 := by
  simp_rw [randomInner_eq_integral_randomMeasure hπ]
  exact hasDerivAt_integral_mul_star_zero hδ
    (fun τ hτ ↦ hW_meas τ hτ i) (fun τ hτ ↦ hW_meas τ hτ j) (hW0 i) (hW0 j)
    (fun τ hτ ξ ↦ hW_deriv τ hτ i ξ) (fun τ hτ ξ ↦ hW_deriv τ hτ j ξ)
    hBW_mem (fun τ hτ ξ ↦ hBW_bound τ hτ i ξ) (fun τ hτ ξ ↦ hBW_bound τ hτ j ξ)

/-- Orthogonality-derivative rule: if `(X_c τ)` is spatial-orthonormal and `(W_c τ)` is
`π`-orthonormal for all `τ ∈ (-δ, δ)` with `L²`-dominated derivatives `dX_c` and `dW_c`, then
`(dX_c 0, dW_c 0)` satisfies `IsSkewHermitianTangent π (X_c 0) (W_c 0)`. -/
theorem isSkewHermitianTangent_of_orthonormal_curve (hπ : IsProbDensity π) (hδ : 0 < δ)
    (hX_orth : ∀ τ ∈ Set.Ioo (-δ) δ, IsSpatialOrthonormal (X_c τ))
    (hW_orth : ∀ τ ∈ Set.Ioo (-δ) δ, IsRandomOrthonormal π (W_c τ))
    (hX_deriv : ∀ τ ∈ Set.Ioo (-δ) δ, ∀ i x, HasDerivAt (fun s ↦ X_c s i x) (dX_c τ i x) τ)
    (hW_deriv : ∀ τ ∈ Set.Ioo (-δ) δ, ∀ j ξ, HasDerivAt (fun s ↦ W_c s j ξ) (dW_c τ j ξ) τ)
    (hBX_mem : MemLp B_X 2 volume) (hBX_bound : ∀ τ ∈ Set.Ioo (-δ) δ, ∀ i x, ‖dX_c τ i x‖ ≤ B_X x)
    (hBW_mem : MemLp B_W 2 (randomMeasure π))
    (hBW_bound : ∀ τ ∈ Set.Ioo (-δ) δ, ∀ j ξ, ‖dW_c τ j ξ‖ ≤ B_W ξ) :
    IsSkewHermitianTangent π (X_c 0) (W_c 0) (dX_c 0) (dW_c 0) := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hs : Set.Ioo (-δ) δ ∈ 𝓝 (0 : ℝ) := Ioo_mem_nhds (neg_lt_zero.mpr hδ) hδ
  have hW_meas_rm : ∀ τ ∈ Set.Ioo (-δ) δ, ∀ j,
      AEStronglyMeasurable (W_c τ j) (randomMeasure π) :=
    fun τ hτ j ↦ ((hW_orth τ hτ).1 j).mono_ac (randomMeasure_absolutelyContinuous π)
  refine ⟨fun i ↦ memLp_deriv_zero_of_dominated hδ (fun τ hτ ↦ (hX_orth τ hτ).1 i)
      (fun τ hτ x ↦ hX_deriv τ hτ i x) hBX_mem (fun τ hτ x ↦ hBX_bound τ hτ i x),
    fun j ↦ memLp_deriv_zero_of_dominated hδ (fun τ hτ ↦ hW_meas_rm τ hτ j)
      (fun τ hτ ξ ↦ hW_deriv τ hτ j ξ) hBW_mem (fun τ hτ ξ ↦ hBW_bound τ hτ j ξ),
    fun i j ↦ ?_, fun i j ↦ ?_⟩
  · refine (hasDerivAt_spatialInner hδ (fun τ hτ k ↦ (hX_orth τ hτ).1 k) (hX_orth 0 h0).memLp
      hX_deriv hBX_mem hBX_bound i j).unique ?_
    refine (hasDerivAt_const (0 : ℝ) (if i = j then (1 : ℂ) else 0)).congr_of_eventuallyEq ?_
    filter_upwards [hs] with τ hτ; exact (hX_orth τ hτ).2 i j
  · refine (hasDerivAt_randomInner hπ hδ hW_meas_rm ((hW_orth 0 h0).memRandomL2 hπ)
      hW_deriv hBW_mem hBW_bound i j).unique ?_
    refine (hasDerivAt_const (0 : ℝ) (if i = j then (1 : ℂ) else 0)).congr_of_eventuallyEq ?_
    filter_upwards [hs] with τ hτ; exact (hW_orth τ hτ).2 i j

/-- Combined tangent-curve theorem: for any curve `(X_c τ, S_c τ, W_c τ)` with orthonormal `X_c τ`,
`π`-orthonormal `W_c τ`, `L²`-dominated basis derivatives on `(-δ, δ)`, and core derivative `dS` at
`0`, the velocity `tangentEval (X_c 0) (S_c 0) (W_c 0) (dX_c 0) dS (dW_c 0)` is the pointwise
derivative of `lowRankEval (X_c τ) (S_c τ) (W_c τ)` at `0`, satisfies `IsSkewHermitianTangent`, and
belongs to `tangentSpace π (X_c 0) (S_c 0) (W_c 0)`. -/
theorem curve_tangent_mem_tangentSpace (hπ : IsProbDensity π) (hδ : 0 < δ)
    (hX_orth : ∀ τ ∈ Set.Ioo (-δ) δ, IsSpatialOrthonormal (X_c τ))
    (hW_orth : ∀ τ ∈ Set.Ioo (-δ) δ, IsRandomOrthonormal π (W_c τ))
    (hX_deriv : ∀ τ ∈ Set.Ioo (-δ) δ, ∀ i x, HasDerivAt (fun s ↦ X_c s i x) (dX_c τ i x) τ)
    (hS_deriv : ∀ i j, HasDerivAt (fun s ↦ S_c s i j) (dS i j) 0)
    (hW_deriv : ∀ τ ∈ Set.Ioo (-δ) δ, ∀ j ξ, HasDerivAt (fun s ↦ W_c s j ξ) (dW_c τ j ξ) τ)
    (hBX_mem : MemLp B_X 2 volume) (hBX_bound : ∀ τ ∈ Set.Ioo (-δ) δ, ∀ i x, ‖dX_c τ i x‖ ≤ B_X x)
    (hBW_mem : MemLp B_W 2 (randomMeasure π))
    (hBW_bound : ∀ τ ∈ Set.Ioo (-δ) δ, ∀ j ξ, ‖dW_c τ j ξ‖ ≤ B_W ξ) :
    (∀ x ξ, HasDerivAt (fun τ ↦ lowRankEval (X_c τ) (S_c τ) (W_c τ) x ξ)
      (tangentEval (X_c 0) (S_c 0) (W_c 0) (dX_c 0) dS (dW_c 0) x ξ) 0) ∧
    IsSkewHermitianTangent π (X_c 0) (W_c 0) (dX_c 0) (dW_c 0) ∧
    tangentEval (X_c 0) (S_c 0) (W_c 0) (dX_c 0) dS (dW_c 0) ∈
      tangentSpace π (X_c 0) (S_c 0) (W_c 0) := by
  have h0 : (0 : ℝ) ∈ Set.Ioo (-δ) δ := ⟨neg_lt_zero.mpr hδ, hδ⟩
  have hsk := isSkewHermitianTangent_of_orthonormal_curve hπ hδ hX_orth hW_orth hX_deriv hW_deriv
    hBX_mem hBX_bound hBW_mem hBW_bound
  refine ⟨fun x ξ ↦ hasDerivAt_lowRankEval (fun i ↦ hX_deriv 0 h0 i x) hS_deriv
    (fun j ↦ hW_deriv 0 h0 j ξ), hsk, ?_⟩
  rw [← skewHermitianTangentSet_eq_tangentSpace hπ (hX_orth 0 h0) (S_c 0) (hW_orth 0 h0)]
  exact ⟨dX_c 0, dS, dW_c 0, hsk, rfl⟩

end CurveDifferentiation

/-- Non-uniqueness of tangent component decompositions under `IsSkewHermitianTangent` alone:
whenever `r ≥ 1` (`[NeZero r]`), `X` is spatial-orthonormal, and `S` is nonsingular, the distinct
triples `(i • X, -(i • S), 0)` and `(0, 0, 0)` both satisfy `IsSkewHermitianTangent π X W` and
evaluate to the exact same tangent vector (`0`). -/
theorem erratum1_skewHermitian_decomp_not_unique {m n r : ℕ} [NeZero r]
    {π : EuclideanSpace ℝ (Fin n) → ℝ} {X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ}
    {S : Matrix (Fin r) (Fin r) ℂ} {W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
    (hX : IsSpatialOrthonormal X) (hS : IsUnit S) :
    ∃ (ηX₁ ηX₂ : Fin r → EuclideanSpace ℝ (Fin m) → ℂ)
      (ηS₁ ηS₂ : Matrix (Fin r) (Fin r) ℂ)
      (ηW₁ ηW₂ : Fin r → EuclideanSpace ℝ (Fin n) → ℂ),
      IsSkewHermitianTangent π X W ηX₁ ηW₁ ∧ IsSkewHermitianTangent π X W ηX₂ ηW₂ ∧
      tangentEval X S W ηX₁ ηS₁ ηW₁ = tangentEval X S W ηX₂ ηS₂ ηW₂ ∧
      ηX₁ ≠ ηX₂ ∧ ηS₁ ≠ ηS₂ := by
  let ηX₁ : Fin r → EuclideanSpace ℝ (Fin m) → ℂ := fun i x ↦ Complex.I * X i x
  let ηS₁ : Matrix (Fin r) (Fin r) ℂ := -(Complex.I • S)
  refine ⟨ηX₁, 0, ηS₁, 0, 0, 0, ?_, isSkewHermitianTangent_zero π X W, ?_, ?_, ?_⟩
  · refine ⟨fun i ↦ (hX.memLp i).const_mul Complex.I, fun _ ↦ memRandomL2_zero π,
      fun i j ↦ ?_, fun _ _ ↦ by simp⟩
    change spatialInner (Complex.I • X i) (X j) + spatialInner (X i) (Complex.I • X j) = 0
    rw [spatialInner_smul_left, spatialInner_smul_right, Complex.star_def, Complex.conj_I]; ring
  · ext x ξ
    simp only [tangentEval_def, ηX₁, ηS₁, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.zero_apply, Matrix.zero_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  · intro h_eq
    have h0 : spatialInner (ηX₁ 0) (X 0) = 0 := by rw [h_eq]; simp
    have h1 : spatialInner (ηX₁ 0) (X 0) = Complex.I := by
      change spatialInner (Complex.I • X 0) (X 0) = Complex.I
      rw [spatialInner_smul_left, hX.2 0 0]; simp
    exact Complex.I_ne_zero (h1.symm.trans h0)
  · intro h_eq
    have hS0 : S = 0 := by
      ext i j
      have hij : -(Complex.I * S i j) = 0 := congr_fun (congr_fun h_eq i) j
      exact (mul_eq_zero.mp (neg_eq_zero.mp hij)).resolve_left Complex.I_ne_zero
    have hmul := Matrix.mul_nonsing_inv S ((Matrix.isUnit_iff_isUnit_det S).mp hS)
    rw [hS0, Matrix.zero_mul] at hmul
    simpa using congr_fun (congr_fun hmul 0) 0

/-- Real skew-symmetric non-uniqueness under `IsSkewHermitianTangent` when `2 ≤ r`: using a real
`2 × 2` skew-symmetric rotation `A`, the triple `(∑_k A_{ik} X_k, A S, 0)` is distinct from
`(0, 0, 0)`, satisfies `IsSkewHermitianTangent π X W`, evaluates to `0` under `tangentEval`, and
preserves real-valuedness whenever `X` and `S` are real-valued. -/
theorem erratum1_real_skewSymm_decomp_not_unique {m n r : ℕ} (hr : 2 ≤ r)
    {π : EuclideanSpace ℝ (Fin n) → ℝ} {X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ}
    {S : Matrix (Fin r) (Fin r) ℂ} {W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
    (hX : IsSpatialOrthonormal X) (hS : IsUnit S) :
    ∃ (ηX₁ : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (ηS₁ : Matrix (Fin r) (Fin r) ℂ),
      IsSkewHermitianTangent π X W ηX₁ 0 ∧
      tangentEval X S W ηX₁ ηS₁ 0 = tangentEval X S W 0 0 0 ∧
      ηX₁ ≠ 0 ∧ ηS₁ ≠ 0 ∧
      ((∀ i x, (X i x).im = 0) → ∀ i x, (ηX₁ i x).im = 0) ∧
      ((∀ i j, (S i j).im = 0) → ∀ i j, (ηS₁ i j).im = 0) := by
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  let A : Matrix (Fin r) (Fin r) ℝ := Matrix.of fun i k ↦
    if i = i₀ ∧ k = i₁ then 1 else if i = i₁ ∧ k = i₀ then -1 else 0
  have hA_skew : ∀ i k, A k i = -A i k := by
    intro i k; simp only [A, Matrix.of_apply]
    by_cases h1 : k = i₀ ∧ i = i₁
    · rcases h1 with ⟨rfl, rfl⟩; simp [hi₀₁]
    · by_cases h2 : k = i₁ ∧ i = i₀
      · rcases h2 with ⟨rfl, rfl⟩; simp [hi₀₁]
      · simp [h1, h2, show ¬(i = i₁ ∧ k = i₀) from fun h ↦ h1 ⟨h.2, h.1⟩,
          show ¬(i = i₀ ∧ k = i₁) from fun h ↦ h2 ⟨h.2, h.1⟩]
  let Aℂ : Matrix (Fin r) (Fin r) ℂ := A.map Complex.ofReal
  let ηX₁ : Fin r → EuclideanSpace ℝ (Fin m) → ℂ := fun i x ↦ ∑ k : Fin r, Aℂ i k * X k x
  let ηS₁ : Matrix (Fin r) (Fin r) ℂ := Aℂ * S
  have hAℂ_tr : Aℂᵀ = -Aℂ := by ext i k; simp [Aℂ, hA_skew k i]
  have hηX₁_inner : ∀ i j, spatialInner (ηX₁ i) (X j) = Aℂ i j :=
    fun i j ↦ spatialInner_basis_linComb hX (Aℂ i) j
  refine ⟨ηX₁, ηS₁, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun i ↦ memLp_finsetSum Finset.univ fun k _ ↦ (hX.memLp k).const_mul (Aℂ i k),
      fun _ ↦ memRandomL2_zero π, fun i j ↦ ?_, fun _ _ ↦ by simp⟩
    have hconj : spatialInner (X i) (ηX₁ j) = Aℂ j i := by
      rw [← star_spatialInner, hηX₁_inner j i]; simp [Aℂ]
    rw [hηX₁_inner i j, hconj]; simp [Aℂ, hA_skew i j]
  · ext x ξ
    rw [tangentEval_zero_apply, tangentEval_eq_lowRankEval_add,
      lowRankEval_linComb_left Aℂ S X W x ξ, hAℂ_tr, Matrix.neg_mul]
    simp [lowRankEval_def, ηS₁, Finset.sum_neg_distrib]
  · intro h0
    have hinner0 : spatialInner (ηX₁ i₀) (X i₁) = 0 := by rw [h0]; simp
    rw [hηX₁_inner i₀ i₁] at hinner0; simp [Aℂ, A, i₀, i₁] at hinner0
  · intro h0
    have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
    have hA0 : Aℂ = 0 := by
      calc
        Aℂ = Aℂ * S * S⁻¹ := (Matrix.mul_nonsing_inv_cancel_right S Aℂ hS_det).symm
        _ = 0 * S⁻¹ := by rw [show Aℂ * S = ηS₁ from rfl, h0]
        _ = 0 := Matrix.zero_mul _
    simpa [Aℂ, A, i₀, i₁] using congr_fun (congr_fun hA0 i₀) i₁
  · intro hX_im i x; simp only [ηX₁, Aℂ, Matrix.map_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [Complex.mul_im, hX_im k x]
  · intro hS_im i j; simp only [ηS₁, Matrix.mul_apply, Aℂ, Matrix.map_apply, Complex.im_sum]
    exact Finset.sum_eq_zero fun k _ ↦ by simp [Complex.mul_im, hS_im k j]

/-! ### 3. Orthogonal-gauge component formulas and strict uniqueness -/

section OrthogonalGaugeUniqueness
variable {m n r : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
  {X ηX ηX₁ ηX₂ : Fin r → EuclideanSpace ℝ (Fin m) → ℂ}
  {S ηS ηS₁ ηS₂ : Matrix (Fin r) (Fin r) ℂ}
  {W ηW ηW₁ ηW₂ : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}

private lemma memLp_lowRankEval_fst {A : Fin r → EuclideanSpace ℝ (Fin m) → ℂ}
    (hA : ∀ k, MemLp (A k) 2 volume) (M : Matrix (Fin r) (Fin r) ℂ)
    (B : Fin r → EuclideanSpace ℝ (Fin n) → ℂ) (ξ : EuclideanSpace ℝ (Fin n)) :
    MemLp (fun x ↦ lowRankEval A M B x ξ) 2 volume :=
  memLp_finsetSum Finset.univ fun k _ ↦ memLp_finsetSum Finset.univ fun l _ ↦ by
    simpa [mul_assoc] using (hA k).mul_const (M k l * B l ξ)

private lemma memRandomL2_lowRankEval_snd (A : Fin r → EuclideanSpace ℝ (Fin m) → ℂ)
    (M : Matrix (Fin r) (Fin r) ℂ) {B : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
    (hB : ∀ l, MemRandomL2 π (B l)) (x : EuclideanSpace ℝ (Fin m)) :
    MemRandomL2 π (lowRankEval A M B x) :=
  memRandomL2_finset_sum Finset.univ fun k _ ↦
    memRandomL2_finset_sum Finset.univ fun l _ ↦ (hB l).const_mul (A k x * M k l)

private lemma partialInnerX_lowRankEval_of_orthog {u : EuclideanSpace ℝ (Fin m) → ℂ}
    (hηX : ∀ k, MemLp (ηX k) 2 volume) (hu : MemLp u 2 volume)
    (horth : ∀ k, spatialInner (ηX k) u = 0)
    (M : Matrix (Fin r) (Fin r) ℂ) (B : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) : partialInnerX (lowRankEval ηX M B) u ξ = 0 := by
  rw [partialInnerX_def]
  have hterm : ∀ k l : Fin r, MemLp (fun x ↦ ηX k x * M k l * B l ξ) 2 volume := fun k l ↦ by
    simpa [mul_assoc] using (hηX k).mul_const (M k l * B l ξ)
  change spatialInner (fun x ↦ ∑ k : Fin r, ∑ l : Fin r, ηX k x * M k l * B l ξ) u = 0
  rw [spatialInner_sum_left Finset.univ
    (fun k _ ↦ memLp_finsetSum Finset.univ fun l _ ↦ hterm k l) hu]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [spatialInner_sum_left Finset.univ (fun l _ ↦ hterm k l) hu]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  have hsmul : (fun x ↦ ηX k x * M k l * B l ξ) = (M k l * B l ξ) • ηX k := by
    ext x; simp [smul_eq_mul, mul_comm, mul_left_comm]
  rw [hsmul, spatialInner_smul_left, horth k, mul_zero]

private lemma partialInnerXi_lowRankEval_of_orthog {w : EuclideanSpace ℝ (Fin n) → ℂ}
    (hπ : IsProbDensity π) (hηW : ∀ l, MemRandomL2 π (ηW l)) (hw : MemRandomL2 π w)
    (horth : ∀ l, randomInner π (ηW l) w = 0)
    (A : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (M : Matrix (Fin r) (Fin r) ℂ)
    (x : EuclideanSpace ℝ (Fin m)) : partialInnerXi π (lowRankEval A M ηW) w x = 0 := by
  rw [partialInnerXi_def]
  change randomInner π (fun ξ ↦ ∑ k : Fin r, ∑ l : Fin r, A k x * M k l * ηW l ξ) w = 0
  rw [randomInner_sum_left Finset.univ hπ (fun k _ ↦ memRandomL2_finset_sum Finset.univ
    fun l _ ↦ (hηW l).const_mul (A k x * M k l)) hw]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [randomInner_sum_left Finset.univ hπ (fun l _ ↦ (hηW l).const_mul (A k x * M k l)) hw]
  refine Finset.sum_eq_zero fun l _ ↦ ?_
  change randomInner π ((A k x * M k l) • ηW l) w = 0
  rw [randomInner_smul_left, horth l, mul_zero]

/-- Under the orthogonal gauge `IsOrthogonalGauge π X W ηX ηW`, the random-factor combination
`∑_j S_{ij} ηW_j(ξ)` equals `⟨η, X_i⟩_x(ξ) - ∑_j ηS_{ij} W_j(ξ)` pointwise everywhere. -/
theorem tangent_unique_W (hX : IsSpatialOrthonormal X) (S : Matrix (Fin r) (Fin r) ℂ)
    (hη : IsOrthogonalGauge π X W ηX ηW) (ηS : Matrix (Fin r) (Fin r) ℂ)
    (i : Fin r) (ξ : EuclideanSpace ℝ (Fin n)) :
    ∑ j : Fin r, S i j * ηW j ξ =
      partialInnerX (tangentEval X S W ηX ηS ηW) (X i) ξ - ∑ j : Fin r, ηS i j * W j ξ := by
  have heq : tangentEval X S W ηX ηS ηW =
      (lowRankEval ηX S W + lowRankEval X ηS W) + lowRankEval X S ηW := by
    ext x ξ'; exact tangentEval_eq_lowRankEval_add X S W ηX ηS ηW x ξ'
  have hm1 := memLp_lowRankEval_fst hη.1 S W ξ
  have hm2 := memLp_lowRankEval_fst hX.memLp ηS W ξ
  have hm3 := memLp_lowRankEval_fst hX.memLp S ηW ξ
  rw [heq, partialInnerX_add_left (ψ₁ := lowRankEval ηX S W + lowRankEval X ηS W)
      (ψ₂ := lowRankEval X S ηW) (hm1.add hm2) hm3 (hX.memLp i),
    partialInnerX_add_left (ψ₁ := lowRankEval ηX S W) (ψ₂ := lowRankEval X ηS W) hm1 hm2
      (hX.memLp i),
    partialInnerX_lowRankEval_of_orthog hη.1 (hX.memLp i) (fun k ↦ hη.2.2.1 k i) S W ξ,
    partialInnerX_lowRankEval hX ηS W i ξ, partialInnerX_lowRankEval hX S ηW i ξ]
  ring

/-- Under the orthogonal gauge `IsOrthogonalGauge π X W ηX ηW`, the core variation `ηS_{ij}` equals
`⟨η, X_i W_j⟩_{x,ξ}` for all `i, j`. -/
theorem tangent_unique_S (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) (S : Matrix (Fin r) (Fin r) ℂ)
    (hη : IsOrthogonalGauge π X W ηX ηW) (ηS : Matrix (Fin r) (Fin r) ℂ) (i j : Fin r) :
    ηS i j = jointInner π (tangentEval X S W ηX ηS ηW) (fun x ξ ↦ X i x * W j ξ) := by
  have hmem := memJointL2_tangentEval hπ hX S hW hη.1 ηS hη.2.1
  rw [jointInner_mul_right_eq_randomInner hπ hmem (hX.memLp i) (hW.memRandomL2 hπ j)]
  have hpx : partialInnerX (tangentEval X S W ηX ηS ηW) (X i) =
      (fun ξ ↦ ∑ k : Fin r, ηS i k * W k ξ) + (fun ξ ↦ ∑ k : Fin r, S i k * ηW k ξ) := by
    ext ξ; have hw := tangent_unique_W hX S hη ηS i ξ; dsimp only [Pi.add_apply]
    linear_combination -hw
  have hm_a : MemRandomL2 π (fun ξ ↦ ∑ k : Fin r, ηS i k * W k ξ) :=
    memRandomL2_finset_sum Finset.univ fun k _ ↦ (hW.memRandomL2 hπ k).const_mul (ηS i k)
  have hm_b : MemRandomL2 π (fun ξ ↦ ∑ k : Fin r, S i k * ηW k ξ) :=
    memRandomL2_finset_sum Finset.univ fun k _ ↦ (hη.2.1 k).const_mul (S i k)
  rw [hpx, randomInner_add_left hπ hm_a hm_b (hW.memRandomL2 hπ j),
    randomInner_basis_linComb hπ hW (ηS i) j,
    randomInner_sum_left Finset.univ hπ
      (fun k _ ↦ (hη.2.1 k).const_mul (S i k)) (hW.memRandomL2 hπ j)]
  have h2 : ∀ k : Fin r, randomInner π (fun ξ ↦ S i k * ηW k ξ) (W j) = 0 := fun k ↦ by
    change randomInner π (S i k • ηW k) (W j) = 0
    rw [randomInner_smul_left, hη.2.2.2 k j, mul_zero]
  simp_rw [h2]; simp

/-- Under the orthogonal gauge `IsOrthogonalGauge π X W ηX ηW`, the spatial-factor combination
`∑_i ηX_i(x) S_{ij}` equals `⟨η, W_j⟩_ξ(x) - ∑_i X_i(x) ηS_{ij}` pointwise everywhere. -/
theorem tangent_unique_X (hπ : IsProbDensity π) (hW : IsRandomOrthonormal π W)
    (S : Matrix (Fin r) (Fin r) ℂ) (hη : IsOrthogonalGauge π X W ηX ηW)
    (ηS : Matrix (Fin r) (Fin r) ℂ) (j : Fin r) (x : EuclideanSpace ℝ (Fin m)) :
    ∑ i : Fin r, ηX i x * S i j =
      partialInnerXi π (tangentEval X S W ηX ηS ηW) (W j) x - ∑ i : Fin r, X i x * ηS i j := by
  have heq : tangentEval X S W ηX ηS ηW =
      (lowRankEval ηX S W + lowRankEval X ηS W) + lowRankEval X S ηW := by
    ext x' ξ; exact tangentEval_eq_lowRankEval_add X S W ηX ηS ηW x' ξ
  have hm1 := memRandomL2_lowRankEval_snd ηX S (hW.memRandomL2 hπ) x
  have hm2 := memRandomL2_lowRankEval_snd X ηS (hW.memRandomL2 hπ) x
  have hm3 := memRandomL2_lowRankEval_snd X S hη.2.1 x
  rw [heq, partialInnerXi_add_left (ψ₁ := lowRankEval ηX S W + lowRankEval X ηS W)
      (ψ₂ := lowRankEval X S ηW) hπ (hm1.add hm2) hm3 (hW.memRandomL2 hπ j),
    partialInnerXi_add_left (ψ₁ := lowRankEval ηX S W) (ψ₂ := lowRankEval X ηS W)
      hπ hm1 hm2 (hW.memRandomL2 hπ j),
    partialInnerXi_lowRankEval hπ hW ηX S j x,
    partialInnerXi_lowRankEval hπ hW X ηS j x,
    partialInnerXi_lowRankEval_of_orthog hπ hη.2.1 (hW.memRandomL2 hπ j)
      (fun l ↦ hη.2.2.2 l j) X S x]
  ring

/-- Explicit inverse formula recovering `ηW_j(ξ)` from `tangentEval X S W ηX ηS ηW` under
`IsOrthogonalGauge` and `IsUnit S`. -/
theorem tangent_unique_W_inv (hX : IsSpatialOrthonormal X) (hS : IsUnit S)
    (hη : IsOrthogonalGauge π X W ηX ηW) (ηS : Matrix (Fin r) (Fin r) ℂ)
    (j : Fin r) (ξ : EuclideanSpace ℝ (Fin n)) :
    ηW j ξ = ∑ i : Fin r, S⁻¹ j i *
      (partialInnerX (tangentEval X S W ηX ηS ηW) (X i) ξ - ∑ k : Fin r, ηS i k * W k ξ) := by
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  simp_rw [← tangent_unique_W hX S hη ηS _ ξ, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hmul : ∀ l : Fin r, (∑ i : Fin r, S⁻¹ j i * (S i l * ηW l ξ)) =
      (S⁻¹ * S) j l * ηW l ξ := fun l ↦ by simp_rw [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  simp_rw [hmul, Matrix.nonsing_inv_mul S hS_det, Matrix.one_apply]; simp

/-- Explicit inverse formula recovering `ηX_i(x)` from `tangentEval X S W ηX ηS ηW` under
`IsOrthogonalGauge` and `IsUnit S`. -/
theorem tangent_unique_X_inv (hπ : IsProbDensity π) (hW : IsRandomOrthonormal π W) (hS : IsUnit S)
    (hη : IsOrthogonalGauge π X W ηX ηW) (ηS : Matrix (Fin r) (Fin r) ℂ)
    (i : Fin r) (x : EuclideanSpace ℝ (Fin m)) :
    ηX i x = ∑ j : Fin r,
      (partialInnerXi π (tangentEval X S W ηX ηS ηW) (W j) x - ∑ k : Fin r, X k x * ηS k j) *
        S⁻¹ j i := by
  have hS_det : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  simp_rw [← tangent_unique_X hπ hW S hη ηS _ x, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hmul : ∀ l : Fin r, (∑ j : Fin r, ηX l x * S l j * S⁻¹ j i) =
      ηX l x * (S * S⁻¹) l i := fun l ↦ by simp_rw [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
  simp_rw [hmul, Matrix.mul_nonsing_inv S hS_det, Matrix.one_apply]; simp

/-- Strict uniqueness of tangent components under the orthogonal gauge: when `S` is nonsingular and
both `(ηX₁, ηW₁)` and `(ηX₂, ηW₂)` satisfy `IsOrthogonalGauge π X W`, equality of `tangentEval`
is equivalent to equality of all three component families `(ηX, ηS, ηW)`. -/
theorem tangentEval_inj_of_isOrthogonalGauge (hπ : IsProbDensity π)
    (hX : IsSpatialOrthonormal X) (hW : IsRandomOrthonormal π W) (hS : IsUnit S)
    (hη₁ : IsOrthogonalGauge π X W ηX₁ ηW₁) (hη₂ : IsOrthogonalGauge π X W ηX₂ ηW₂) :
    tangentEval X S W ηX₁ ηS₁ ηW₁ = tangentEval X S W ηX₂ ηS₂ ηW₂ ↔
      ηX₁ = ηX₂ ∧ ηS₁ = ηS₂ ∧ ηW₁ = ηW₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂, h₃⟩ ↦ by rw [h₁, h₂, h₃]⟩
  have hS_eq : ηS₁ = ηS₂ := by
    ext i j
    rw [tangent_unique_S hπ hX hW S hη₁ ηS₁ i j, tangent_unique_S hπ hX hW S hη₂ ηS₂ i j, h]
  refine ⟨?_, hS_eq, ?_⟩
  · ext i x
    rw [tangent_unique_X_inv hπ hW hS hη₁ ηS₁ i x,
      tangent_unique_X_inv hπ hW hS hη₂ ηS₂ i x, h, hS_eq]
  · ext j ξ
    rw [tangent_unique_W_inv hX hS hη₁ ηS₁ j ξ, tangent_unique_W_inv hX hS hη₂ ηS₂ j ξ, h, hS_eq]

end OrthogonalGaugeUniqueness

/-! ### 4. Variational optimality and DLR Galerkin factor equations -/

section GalerkinSystem
variable {m n r : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
  {X dX : Fin r → EuclideanSpace ℝ (Fin m) → ℂ}
  {S dS : Matrix (Fin r) (Fin r) ℂ}
  {W dW : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
  {Fψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}

private lemma eq_zero_of_sum_star_mul_eq_zero {M : Matrix (Fin r) (Fin r) ℂ} (hM : IsUnit M.det)
    {v : Fin r → ℂ} (h : ∀ l : Fin r, ∑ i : Fin r, star (M i l) * v i = 0) (i₀ : Fin r) :
    v i₀ = 0 := by
  have hsum0 : ∑ l : Fin r, star (M⁻¹ l i₀) * (∑ i : Fin r, star (M i l) * v i) = 0 := by
    simp_rw [h, mul_zero, Finset.sum_const_zero]
  simp_rw [Finset.mul_sum, ← mul_assoc] at hsum0
  rw [Finset.sum_comm] at hsum0
  have hmat : ∀ i : Fin r, (∑ l : Fin r, star (M⁻¹ l i₀) * star (M i l) * v i) =
      star ((M * M⁻¹) i i₀) * v i := fun i ↦ by
    rw [← Finset.sum_mul, Matrix.mul_apply, star_sum]
    exact congrArg (· * _) (Finset.sum_congr rfl fun _ _ ↦ by rw [star_mul', mul_comm])
  simp_rw [hmat, Matrix.mul_nonsing_inv M hM, Matrix.one_apply] at hsum0
  simpa using hsum0

private lemma jointInner_lowRankEval_right {A : Fin r → EuclideanSpace ℝ (Fin m) → ℂ}
    {B : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hπ : IsProbDensity π) (hg : MemJointL2 π g) (hA : ∀ i, MemLp (A i) 2 volume)
    (M : Matrix (Fin r) (Fin r) ℂ) (hB : ∀ j, MemRandomL2 π (B j)) :
    jointInner π g (lowRankEval A M B) =
      ∑ i : Fin r, ∑ j : Fin r, star (M i j) * jointInner π g (fun x ξ ↦ A i x * B j ξ) := by
  have heq : ∀ i j, (fun x ξ ↦ A i x * M i j * B j ξ) = M i j • (fun x ξ ↦ A i x * B j ξ) :=
    fun i j ↦ by ext x ξ; simp [smul_eq_mul, mul_left_comm, mul_assoc]
  have hterm : ∀ i j : Fin r, MemJointL2 π (fun x ξ ↦ A i x * M i j * B j ξ) := fun i j ↦ by
    rw [heq i j]; exact (memJointL2_mul hπ (hA i) (hB j)).const_smul (M i j)
  change jointInner π g (fun x ξ ↦ ∑ i : Fin r, ∑ j : Fin r, A i x * M i j * B j ξ) = _
  rw [jointInner_sum_right Finset.univ hπ hg
    (fun i _ ↦ memJointL2_finset_sum Finset.univ fun j _ ↦ hterm i j)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [jointInner_sum_right Finset.univ hπ hg (fun j _ ↦ hterm i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [heq i j, jointInner_smul_right]

private lemma galerkin_opt_of_orthog (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) (hF : MemJointL2 π Fψ) (hd : IsOrthogonalGauge π X W dX dW)
    (horth : ∀ η ∈ tangentSpace π X S W,
      jointInner π (fun x ξ ↦ tangentEval X S W dX dS dW x ξ - Fψ x ξ) η = 0) :
    ∀ η ∈ tangentSpace π X S W,
      jointNorm π (fun x ξ ↦ tangentEval X S W dX dS dW x ξ - Fψ x ξ) ≤
        jointNorm π (fun x ξ ↦ η x ξ - Fψ x ξ) := by
  intro η hη
  let dψ := tangentEval X S W dX dS dW
  have hdψ_L2 : MemJointL2 π dψ := memJointL2_tangentEval hπ hX S hW hd.1 dS hd.2.1
  have hη_L2 : MemJointL2 π η := memJointL2_of_mem_tangentSpace hπ hX hW hη
  have hdiff_T : η - dψ ∈ tangentSpace π X S W :=
    sub_mem_tangentSpace hπ hX hW hη ⟨dX, dS, dW, hd, rfl⟩
  have hsplit : (fun x ξ ↦ η x ξ - Fψ x ξ) = (dψ - Fψ) + (η - dψ) := by
    ext x ξ; simp [Pi.add_apply, Pi.sub_apply]
  have hpyth := jointNorm_add_sq_of_orthog hπ (hdψ_L2.sub hF) (hη_L2.sub hdψ_L2)
    (horth (η - dψ) hdiff_T)
  have hsq_le : jointNorm π (dψ - Fψ) ^ 2 ≤ jointNorm π (fun x ξ ↦ η x ξ - Fψ x ξ) ^ 2 := by
    rw [hsplit, hpyth]; linarith [sq_nonneg (jointNorm π (η - dψ))]
  change jointNorm π (dψ - Fψ) ≤ jointNorm π (fun x ξ ↦ η x ξ - Fψ x ξ)
  nlinarith [jointNorm_nonneg π (dψ - Fψ), jointNorm_nonneg π (fun x ξ ↦ η x ξ - Fψ x ξ)]

private lemma galerkin_orthog_of_opt (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) (hF : MemJointL2 π Fψ) (hd : IsOrthogonalGauge π X W dX dW)
    (hopt : ∀ η ∈ tangentSpace π X S W,
      jointNorm π (fun x ξ ↦ tangentEval X S W dX dS dW x ξ - Fψ x ξ) ≤
        jointNorm π (fun x ξ ↦ η x ξ - Fψ x ξ)) :
    ∀ η ∈ tangentSpace π X S W,
      jointInner π (fun x ξ ↦ tangentEval X S W dX dS dW x ξ - Fψ x ξ) η = 0 := by
  intro η hη
  let dψ := tangentEval X S W dX dS dW
  let r₀ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ := dψ - Fψ
  have hr₀_L2 : MemJointL2 π r₀ := (memJointL2_tangentEval hπ hX S hW hd.1 dS hd.2.1).sub hF
  have hη_L2 : MemJointL2 π η := memJointL2_of_mem_tangentSpace hπ hX hW hη
  by_cases hη0 : jointNorm π η = 0
  · have hcs := norm_jointInner_le hπ hr₀_L2 hη_L2
    rwa [hη0, mul_zero, norm_le_zero_iff] at hcs
  · have hN_pos : 0 < jointNorm π η ^ 2 := sq_pos_of_ne_zero hη0
    let z : ℂ := jointInner π r₀ η
    let c : ℂ := z / ((jointNorm π η ^ 2 : ℝ) : ℂ)
    have hle := hopt (dψ - c • η)
      (sub_mem_tangentSpace hπ hX hW ⟨dX, dS, dW, hd, rfl⟩ (smul_mem_tangentSpace c hη))
    have hsub_eq : (fun x ξ ↦ (dψ - c • η) x ξ - Fψ x ξ) = r₀ - c • η := by
      ext x ξ; simp [r₀, Pi.sub_apply, Pi.smul_apply]; ring
    have hle_sq : jointNorm π r₀ ^ 2 ≤ jointNorm π (r₀ - c • η) ^ 2 := by
      change jointNorm π r₀ ≤ jointNorm π (fun x ξ ↦ (dψ - c • η) x ξ - Fψ x ξ) at hle
      rw [hsub_eq] at hle; nlinarith [jointNorm_nonneg π r₀, jointNorm_nonneg π (r₀ - c • η)]
    rw [jointNorm_sub_sq hπ hr₀_L2 (hη_L2.const_smul c)] at hle_sq
    have h_inner_c : (jointInner π r₀ (c • η)).re = ‖z‖ ^ 2 / jointNorm π η ^ 2 := by
      rw [jointInner_smul_right]
      change (star (z / ((jointNorm π η ^ 2 : ℝ) : ℂ)) * z).re = _
      rw [star_div₀, Complex.star_def, Complex.conj_ofReal, div_mul_eq_mul_div,
        Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]
    have h_norm_c : jointNorm π (c • η) ^ 2 = ‖z‖ ^ 2 / jointNorm π η ^ 2 := by
      rw [jointNorm_sq hπ, jointInner_smul_left, jointInner_smul_right]
      have hcc : c * (star c * jointInner π η η) = ((‖c‖ ^ 2 : ℝ) : ℂ) * jointInner π η η := by
        rw [← mul_assoc, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hnorm_c' : ‖c‖ = ‖z‖ / jointNorm π η ^ 2 := by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hN_pos.le]
      rw [hcc, Complex.re_ofReal_mul, ← jointNorm_sq hπ η, hnorm_c', div_pow]
      field_simp [hN_pos.ne']
    have hdiv_zero : ‖z‖ ^ 2 / jointNorm π η ^ 2 = 0 :=
      le_antisymm (by linarith) (div_nonneg (sq_nonneg _) hN_pos.le)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((div_eq_zero_iff.mp hdiv_zero).resolve_right
      hN_pos.ne'))

private lemma jointInner_lowRankEval_X {ηX : Fin r → EuclideanSpace ℝ (Fin m) → ℂ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hπ : IsProbDensity π) (hW : IsRandomOrthonormal π W) (hg : MemJointL2 π g)
    (hηX : ∀ i, MemLp (ηX i) 2 volume) :
    jointInner π g (lowRankEval ηX S W) =
      ∑ i : Fin r, ∑ j : Fin r, star (S i j) * spatialInner (partialInnerXi π g (W j)) (ηX i) := by
  rw [jointInner_lowRankEval_right hπ hg hηX S (hW.memRandomL2 hπ)]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    congrArg _ (jointInner_mul_right_eq_spatialInner hπ hg (hηX i) (hW.memRandomL2 hπ j))

private lemma jointInner_lowRankEval_W {ηW : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X) (hg : MemJointL2 π g)
    (hηW : ∀ j, MemRandomL2 π (ηW j)) :
    jointInner π g (lowRankEval X S ηW) =
      ∑ i : Fin r, ∑ j : Fin r, star (S i j) * randomInner π (partialInnerX g (X i)) (ηW j) := by
  rw [jointInner_lowRankEval_right hπ hg hX.memLp S hηW]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    congrArg _ (jointInner_mul_right_eq_randomInner hπ hg (hX.memLp i) (hηW j))

private lemma galerkin_factor_W_of_orthog (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) (hS : IsUnit S) (hF : MemJointL2 π Fψ)
    (hd : IsOrthogonalGauge π X W dX dW)
    (heq_inner : ∀ η ∈ tangentSpace π X S W,
      jointInner π (tangentEval X S W dX dS dW) η = jointInner π Fψ η)
    (hdS_eq : ∀ i j, dS i j = jointInner π Fψ (fun x ξ ↦ X i x * W j ξ)) (i₀ : Fin r) :
    (fun ξ ↦ ∑ k : Fin r, S i₀ k * dW k ξ) =ᵐ[randomMeasure π]
      (fun ξ ↦ partialInnerX Fψ (X i₀) ξ - ∑ k : Fin r, dS i₀ k * W k ξ) := by
  let dψ := tangentEval X S W dX dS dW
  have hdψ_L2 : MemJointL2 π dψ := memJointL2_tangentEval hπ hX S hW hd.1 dS hd.2.1
  let LW : Fin r → EuclideanSpace ℝ (Fin n) → ℂ := fun i ξ ↦ ∑ k : Fin r, S i k * dW k ξ
  let RW : Fin r → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun i ξ ↦ partialInnerX Fψ (X i) ξ - ∑ k : Fin r, dS i k * W k ξ
  have hLW_mem : ∀ i, MemRandomL2 π (LW i) :=
    fun i ↦ memRandomL2_finset_sum Finset.univ fun k _ ↦ (hd.2.1 k).const_mul (S i k)
  have hRW_mem : ∀ i, MemRandomL2 π (RW i) := fun i ↦
    (memRandomL2_partialInnerX hπ hF (hX.memLp i)).sub
      (memRandomL2_finset_sum Finset.univ fun k _ ↦ (hW.memRandomL2 hπ k).const_mul (dS i k))
  let ΔW : Fin r → EuclideanSpace ℝ (Fin n) → ℂ := fun i ↦ LW i - RW i
  have hΔW_mem : ∀ i, MemRandomL2 π (ΔW i) := fun i ↦ (hLW_mem i).sub (hRW_mem i)
  have hΔW_orth : ∀ i m_idx, randomInner π (ΔW i) (W m_idx) = 0 := by
    intro i m_idx
    have hL0 : randomInner π (LW i) (W m_idx) = 0 := by
      rw [randomInner_sum_left Finset.univ hπ
        (fun k _ ↦ (hd.2.1 k).const_mul (S i k)) (hW.memRandomL2 hπ m_idx)]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      change randomInner π (S i k • dW k) (W m_idx) = 0
      rw [randomInner_smul_left, hd.2.2.2 k m_idx, mul_zero]
    have hR0 : randomInner π (RW i) (W m_idx) = 0 := by
      change randomInner π (partialInnerX Fψ (X i) - fun ξ ↦ ∑ k : Fin r, dS i k * W k ξ)
        (W m_idx) = 0
      rw [randomInner_sub_left hπ (memRandomL2_partialInnerX hπ hF (hX.memLp i))
        (memRandomL2_finset_sum Finset.univ fun k _ ↦ (hW.memRandomL2 hπ k).const_mul (dS i k))
        (hW.memRandomL2 hπ m_idx),
        ← jointInner_mul_right_eq_randomInner hπ hF (hX.memLp i) (hW.memRandomL2 hπ m_idx),
        ← hdS_eq i m_idx, randomInner_basis_linComb hπ hW (dS i) m_idx, sub_self]
    rw [randomInner_sub_left hπ (hLW_mem i) (hRW_mem i) (hW.memRandomL2 hπ m_idx), hL0, hR0,
      sub_zero]
  have hcol : ∀ l : Fin r, ∑ i : Fin r, star (S i l) * randomInner π (ΔW i) (ΔW i₀) = 0 := by
    intro l
    let ηW_l : Fin r → EuclideanSpace ℝ (Fin n) → ℂ := fun j ↦ if j = l then ΔW i₀ else 0
    have hηW_mem : ∀ j, MemRandomL2 π (ηW_l j) := fun j ↦ by
      by_cases hj : j = l
      · simp only [ηW_l, hj, ite_true]; exact hΔW_mem i₀
      · simp only [ηW_l, hj, ite_false]; exact memRandomL2_zero π
    have hg_l : IsOrthogonalGauge π X W 0 ηW_l := ⟨fun _ ↦ MemLp.zero, hηW_mem,
      fun _ _ ↦ by simp, fun j m_idx ↦ by
        by_cases hj : j = l
        · simp only [ηW_l, hj, ite_true]; exact hΔW_orth i₀ m_idx
        · simp only [ηW_l, hj, ite_false, randomInner_zero_left]⟩
    have hte : lowRankEval X S ηW_l = tangentEval X S W 0 0 ηW_l := by
      ext x ξ; simp [tangentEval_eq_lowRankEval_add, lowRankEval_def]
    have heq_l := heq_inner (lowRankEval X S ηW_l) ⟨0, 0, ηW_l, hg_l, hte⟩
    rw [jointInner_lowRankEval_W hπ hX hdψ_L2 hηW_mem,
      jointInner_lowRankEval_W hπ hX hF hηW_mem, ← sub_eq_zero, ← Finset.sum_sub_distrib] at heq_l
    refine Eq.trans ?_ heq_l
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib,
      Finset.sum_eq_single l (fun j _ hjl ↦ by simp [ηW_l, hjl]) (by simp)]
    simp only [ηW_l, ite_true, ← mul_sub]
    have hpx : partialInnerX dψ (X i) - partialInnerX Fψ (X i) = ΔW i := by
      ext ξ; have hw := tangent_unique_W hX S hd dS i ξ
      simp only [Pi.sub_apply, ΔW, LW, RW]; linear_combination -hw
    rw [← randomInner_sub_left hπ (memRandomL2_partialInnerX hπ hdψ_L2 (hX.memLp i))
      (memRandomL2_partialInnerX hπ hF (hX.memLp i)) (hΔW_mem i₀), hpx]
  have hiso := eq_zero_of_sum_star_mul_eq_zero ((Matrix.isUnit_iff_isUnit_det S).mp hS) hcol i₀
  filter_upwards [(randomInner_self_eq_zero_iff_ae hπ (hΔW_mem i₀)).mp hiso] with ξ hξ
  exact sub_eq_zero.mp hξ

private lemma galerkin_factor_X_of_orthog (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) (hS : IsUnit S) (hF : MemJointL2 π Fψ)
    (hd : IsOrthogonalGauge π X W dX dW)
    (heq_inner : ∀ η ∈ tangentSpace π X S W,
      jointInner π (tangentEval X S W dX dS dW) η = jointInner π Fψ η)
    (hdS_eq : ∀ i j, dS i j = jointInner π Fψ (fun x ξ ↦ X i x * W j ξ)) (j₀ : Fin r) :
    (fun x ↦ ∑ k : Fin r, dX k x * S k j₀) =ᵐ[volume]
      (fun x ↦ partialInnerXi π Fψ (W j₀) x - ∑ k : Fin r, X k x * dS k j₀) := by
  let dψ := tangentEval X S W dX dS dW
  have hdψ_L2 : MemJointL2 π dψ := memJointL2_tangentEval hπ hX S hW hd.1 dS hd.2.1
  let LX : Fin r → EuclideanSpace ℝ (Fin m) → ℂ := fun j x ↦ ∑ k : Fin r, dX k x * S k j
  let RX : Fin r → EuclideanSpace ℝ (Fin m) → ℂ :=
    fun j x ↦ partialInnerXi π Fψ (W j) x - ∑ k : Fin r, X k x * dS k j
  have hLX_mem : ∀ j, MemLp (LX j) 2 volume :=
    fun j ↦ memLp_finsetSum Finset.univ fun k _ ↦ (hd.1 k).mul_const (S k j)
  have hRX_mem : ∀ j, MemLp (RX j) 2 volume := fun j ↦
    (memLp_partialInnerXi hπ hF (hW.memRandomL2 hπ j)).sub
      (memLp_finsetSum Finset.univ fun k _ ↦ (hX.memLp k).mul_const (dS k j))
  let ΔX : Fin r → EuclideanSpace ℝ (Fin m) → ℂ := fun j ↦ LX j - RX j
  have hΔX_mem : ∀ j, MemLp (ΔX j) 2 volume := fun j ↦ (hLX_mem j).sub (hRX_mem j)
  have hΔX_orth : ∀ j m_idx, spatialInner (ΔX j) (X m_idx) = 0 := by
    intro j m_idx
    have hL0 : spatialInner (LX j) (X m_idx) = 0 := by
      rw [spatialInner_sum_left Finset.univ
        (fun k _ ↦ (hd.1 k).mul_const (S k j)) (hX.memLp m_idx)]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hsmul : (fun x ↦ dX k x * S k j) = S k j • dX k := by ext x; simp [smul_eq_mul, mul_comm]
      rw [hsmul, spatialInner_smul_left, hd.2.2.1 k m_idx, mul_zero]
    have hR0 : spatialInner (RX j) (X m_idx) = 0 := by
      have heq_sum : (fun x ↦ ∑ k : Fin r, X k x * dS k j) =
          fun x ↦ ∑ k : Fin r, dS k j * X k x := by ext x; simp [mul_comm]
      change spatialInner (partialInnerXi π Fψ (W j) - fun x ↦ ∑ k : Fin r, X k x * dS k j)
        (X m_idx) = 0
      rw [spatialInner_sub_left (memLp_partialInnerXi hπ hF (hW.memRandomL2 hπ j))
        (memLp_finsetSum Finset.univ fun k _ ↦ (hX.memLp k).mul_const (dS k j))
        (hX.memLp m_idx),
        ← jointInner_mul_right_eq_spatialInner hπ hF (hX.memLp m_idx) (hW.memRandomL2 hπ j),
        ← hdS_eq m_idx j, heq_sum, spatialInner_basis_linComb hX (fun k ↦ dS k j) m_idx, sub_self]
    rw [spatialInner_sub_left (hLX_mem j) (hRX_mem j) (hX.memLp m_idx), hL0, hR0, sub_zero]
  have hrow : ∀ l : Fin r, ∑ j : Fin r, star (Sᵀ j l) * spatialInner (ΔX j) (ΔX j₀) = 0 := by
    intro l
    let ηX_l : Fin r → EuclideanSpace ℝ (Fin m) → ℂ := fun i ↦ if i = l then ΔX j₀ else 0
    have hηX_mem : ∀ i, MemLp (ηX_l i) 2 volume := fun i ↦ by
      by_cases hi : i = l
      · simp only [ηX_l, hi, ite_true]; exact hΔX_mem j₀
      · simp only [ηX_l, hi, ite_false]; exact MemLp.zero
    have hg_l : IsOrthogonalGauge π X W ηX_l 0 := ⟨hηX_mem, fun _ ↦ memRandomL2_zero π,
      fun i m_idx ↦ by
        by_cases hi : i = l
        · simp only [ηX_l, hi, ite_true]; exact hΔX_orth j₀ m_idx
        · simp only [ηX_l, hi, ite_false, spatialInner_zero_left],
      fun _ _ ↦ by simp⟩
    have hte : lowRankEval ηX_l S W = tangentEval X S W ηX_l 0 0 := by
      ext x ξ; simp [tangentEval_eq_lowRankEval_add, lowRankEval_def]
    have heq_l := heq_inner (lowRankEval ηX_l S W) ⟨ηX_l, 0, 0, hg_l, hte⟩
    rw [jointInner_lowRankEval_X hπ hW hdψ_L2 hηX_mem,
      jointInner_lowRankEval_X hπ hW hF hηX_mem, ← sub_eq_zero] at heq_l
    rw [Finset.sum_comm (f := fun i j ↦ star (S i j) * spatialInner (partialInnerXi π dψ (W j)) _),
      Finset.sum_comm (f := fun i j ↦ star (S i j) * spatialInner (partialInnerXi π Fψ (W j)) _),
      ← Finset.sum_sub_distrib] at heq_l
    refine Eq.trans ?_ heq_l
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib,
      Finset.sum_eq_single l (fun i _ hil ↦ by simp [ηX_l, hil]) (by simp)]
    simp only [ηX_l, ite_true, Matrix.transpose_apply, ← mul_sub]
    have hpxi : partialInnerXi π dψ (W j) - partialInnerXi π Fψ (W j) = ΔX j := by
      ext x; have hx := tangent_unique_X hπ hW S hd dS j x
      simp only [Pi.sub_apply, ΔX, LX, RX]; linear_combination -hx
    rw [← spatialInner_sub_left (memLp_partialInnerXi hπ hdψ_L2 (hW.memRandomL2 hπ j))
      (memLp_partialInnerXi hπ hF (hW.memRandomL2 hπ j)) (hΔX_mem j₀), hpxi]
  have hST_det : IsUnit Sᵀ.det := by
    rw [Matrix.det_transpose]; exact (Matrix.isUnit_iff_isUnit_det S).mp hS
  have hiso := eq_zero_of_sum_star_mul_eq_zero hST_det hrow j₀
  filter_upwards [(spatialInner_self_eq_zero_iff_ae (hΔX_mem j₀)).mp hiso] with x hx
  exact sub_eq_zero.mp hx

private lemma galerkin_factor_eqs_of_orthog (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) (hS : IsUnit S) (hF : MemJointL2 π Fψ)
    (hd : IsOrthogonalGauge π X W dX dW)
    (horth : ∀ η ∈ tangentSpace π X S W,
      jointInner π (fun x ξ ↦ tangentEval X S W dX dS dW x ξ - Fψ x ξ) η = 0) :
    (∀ i j, dS i j = jointInner π Fψ (fun x ξ ↦ X i x * W j ξ)) ∧
      (∀ i, (fun ξ ↦ ∑ k : Fin r, S i k * dW k ξ) =ᵐ[randomMeasure π]
        (fun ξ ↦ partialInnerX Fψ (X i) ξ - ∑ k : Fin r, dS i k * W k ξ)) ∧
      (∀ j, (fun x ↦ ∑ k : Fin r, dX k x * S k j) =ᵐ[volume]
        (fun x ↦ partialInnerXi π Fψ (W j) x - ∑ k : Fin r, X k x * dS k j)) := by
  let dψ := tangentEval X S W dX dS dW
  have hdψ_L2 : MemJointL2 π dψ := memJointL2_tangentEval hπ hX S hW hd.1 dS hd.2.1
  have heq_inner : ∀ η ∈ tangentSpace π X S W, jointInner π dψ η = jointInner π Fψ η := by
    intro η hη; have h0 : jointInner π (dψ - Fψ) η = 0 := horth η hη
    rwa [jointInner_sub_left hπ hdψ_L2 hF (memJointL2_of_mem_tangentSpace hπ hX hW hη),
      sub_eq_zero] at h0
  have hdS_eq : ∀ i j, dS i j = jointInner π Fψ (fun x ξ ↦ X i x * W j ξ) := by
    intro i j
    let Eij : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun k l ↦ if k = i ∧ l = j then 1 else 0
    have hbasis_T : (fun x ξ ↦ X i x * W j ξ) ∈ tangentSpace π X S W := by
      refine ⟨0, Eij, 0, isOrthogonalGauge_zero π X W, ?_⟩
      ext x ξ; simp only [tangentEval_def, Eij, Matrix.of_apply, Pi.zero_apply, zero_mul, mul_zero,
        zero_add, add_zero]
      have hsum : ∀ k : Fin r,
          (∑ l : Fin r, X k x * (if k = i ∧ l = j then (1 : ℂ) else 0) * W l ξ) =
            if k = i then X i x * W j ξ else 0 := fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp
        · simp [hk]
      simp_rw [hsum]; simp
    rw [tangent_unique_S hπ hX hW S hd dS i j, heq_inner _ hbasis_T]
  exact ⟨hdS_eq, galerkin_factor_W_of_orthog hπ hX hW hS hF hd heq_inner hdS_eq,
    galerkin_factor_X_of_orthog hπ hX hW hS hF hd heq_inner hdS_eq⟩

private lemma galerkin_orthog_of_factor_eqs (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) (hF : MemJointL2 π Fψ) (hd : IsOrthogonalGauge π X W dX dW)
    (heqs : (∀ i j, dS i j = jointInner π Fψ (fun x ξ ↦ X i x * W j ξ)) ∧
      (∀ i, (fun ξ ↦ ∑ k : Fin r, S i k * dW k ξ) =ᵐ[randomMeasure π]
        (fun ξ ↦ partialInnerX Fψ (X i) ξ - ∑ k : Fin r, dS i k * W k ξ)) ∧
      (∀ j, (fun x ↦ ∑ k : Fin r, dX k x * S k j) =ᵐ[volume]
        (fun x ↦ partialInnerXi π Fψ (W j) x - ∑ k : Fin r, X k x * dS k j))) :
    ∀ η ∈ tangentSpace π X S W,
      jointInner π (fun x ξ ↦ tangentEval X S W dX dS dW x ξ - Fψ x ξ) η = 0 := by
  rcases heqs with ⟨hdS_eq, hdW_ae, hdX_ae⟩
  rintro η ⟨ηX, ηS, ηW, hg, rfl⟩
  let dψ := tangentEval X S W dX dS dW
  have hdψ_L2 : MemJointL2 π dψ := memJointL2_tangentEval hπ hX S hW hd.1 dS hd.2.1
  have hη_L2 : MemJointL2 π (tangentEval X S W ηX ηS ηW) :=
    memJointL2_tangentEval hπ hX S hW hg.1 ηS hg.2.1
  change jointInner π (dψ - Fψ) (tangentEval X S W ηX ηS ηW) = 0
  rw [jointInner_sub_left hπ hdψ_L2 hF hη_L2, sub_eq_zero]
  have hsplit : tangentEval X S W ηX ηS ηW =
      (lowRankEval ηX S W + lowRankEval X ηS W) + lowRankEval X S ηW := by
    ext x ξ; exact tangentEval_eq_lowRankEval_add X S W ηX ηS ηW x ξ
  have hm1 := memJointL2_lowRankEval_of_memLp hπ hg.1 S (hW.memRandomL2 hπ)
  have hm2 := memJointL2_lowRankEval_of_memLp hπ hX.memLp ηS (hW.memRandomL2 hπ)
  have hm3 := memJointL2_lowRankEval_of_memLp hπ hX.memLp S hg.2.1
  rw [hsplit, jointInner_add_right hπ hdψ_L2 (hm1.add hm2) hm3,
    jointInner_add_right hπ hdψ_L2 hm1 hm2,
    jointInner_add_right hπ hF (hm1.add hm2) hm3,
    jointInner_add_right hπ hF hm1 hm2]
  have h1 : jointInner π dψ (lowRankEval ηX S W) = jointInner π Fψ (lowRankEval ηX S W) := by
    rw [jointInner_lowRankEval_X hπ hW hdψ_L2 hg.1, jointInner_lowRankEval_X hπ hW hF hg.1]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
    rw [spatialInner_def, spatialInner_def]
    refine integral_congr_ae ?_
    filter_upwards [hdX_ae j] with x hx
    have hux := tangent_unique_X hπ hW S hd dS j x
    rw [show partialInnerXi π dψ (W j) x = partialInnerXi π Fψ (W j) x by
      linear_combination -hux + hx]
  have h2 : jointInner π dψ (lowRankEval X ηS W) = jointInner π Fψ (lowRankEval X ηS W) := by
    rw [jointInner_lowRankEval_right hπ hdψ_L2 hX.memLp ηS (hW.memRandomL2 hπ),
      jointInner_lowRankEval_right hπ hF hX.memLp ηS (hW.memRandomL2 hπ)]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← tangent_unique_S hπ hX hW S hd dS i j, hdS_eq i j]
  have h3 : jointInner π dψ (lowRankEval X S ηW) = jointInner π Fψ (lowRankEval X S ηW) := by
    rw [jointInner_lowRankEval_W hπ hX hdψ_L2 hg.2.1, jointInner_lowRankEval_W hπ hX hF hg.2.1]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ congrArg _ ?_
    rw [randomInner_eq_integral_randomMeasure hπ, randomInner_eq_integral_randomMeasure hπ]
    refine integral_congr_ae ?_
    filter_upwards [hdW_ae i] with ξ hξ
    have huw := tangent_unique_W hX S hd dS i ξ
    rw [show partialInnerX dψ (X i) ξ = partialInnerX Fψ (X i) ξ by
      linear_combination -huw + hξ]
  rw [h1, h2, h3]

/-- Three-way equivalence (`List.TFAE`) for the dynamical low-rank approximation at `(X, S, W)`
under the orthogonal gauge `IsOrthogonalGauge π X W dX dW`:
1. Variational residual minimization `‖dψ - Fψ‖ ≤ ‖η - Fψ‖` over `η ∈ tangentSpace π X S W`;
2. Dirac-Frenkel / Galerkin orthogonality `⟨dψ - Fψ, η⟩_{x,ξ} = 0` on `tangentSpace π X S W`;
3. The coupled factor system for `dS` (exact), `S dW` (`randomMeasure π`-a.e.), and `dX S`
   (`volume`-a.e.). -/
theorem dlr_galerkin_tfae (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) (hS : IsUnit S) (hF : MemJointL2 π Fψ)
    (hd : IsOrthogonalGauge π X W dX dW) (dS : Matrix (Fin r) (Fin r) ℂ) :
    List.TFAE
      [∀ η ∈ tangentSpace π X S W,
          jointNorm π (fun x ξ ↦ tangentEval X S W dX dS dW x ξ - Fψ x ξ) ≤
            jointNorm π (fun x ξ ↦ η x ξ - Fψ x ξ),
        ∀ η ∈ tangentSpace π X S W,
          jointInner π (fun x ξ ↦ tangentEval X S W dX dS dW x ξ - Fψ x ξ) η = 0,
        (∀ i j, dS i j = jointInner π Fψ (fun x ξ ↦ X i x * W j ξ)) ∧
          (∀ i, (fun ξ ↦ ∑ k : Fin r, S i k * dW k ξ) =ᵐ[randomMeasure π]
            (fun ξ ↦ partialInnerX Fψ (X i) ξ - ∑ k : Fin r, dS i k * W k ξ)) ∧
          (∀ j, (fun x ↦ ∑ k : Fin r, dX k x * S k j) =ᵐ[volume]
            (fun x ↦ partialInnerXi π Fψ (W j) x - ∑ k : Fin r, X k x * dS k j))] := by
  tfae_have 1 → 2 := galerkin_orthog_of_opt hπ hX hW hF hd
  tfae_have 2 → 1 := galerkin_opt_of_orthog hπ hX hW hF hd
  tfae_have 2 → 3 := galerkin_factor_eqs_of_orthog hπ hX hW hS hF hd
  tfae_have 3 → 2 := galerkin_orthog_of_factor_eqs hπ hX hW hF hd
  tfae_finish

/-- Direct equivalence between the Galerkin projection condition on `tangentSpace π X S W` and the
almost-everywhere coupled DLR factor evolution equations under `IsOrthogonalGauge π X W dX dW`. -/
theorem dlr_galerkin_iff_factor_eqs_ae (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) (hS : IsUnit S) (hF : MemJointL2 π Fψ)
    (hd : IsOrthogonalGauge π X W dX dW) :
    (∀ η ∈ tangentSpace π X S W,
        jointInner π (fun x ξ ↦ tangentEval X S W dX dS dW x ξ - Fψ x ξ) η = 0) ↔
      (∀ i j, dS i j = jointInner π Fψ (fun x ξ ↦ X i x * W j ξ)) ∧
        (∀ i, (fun ξ ↦ ∑ k : Fin r, S i k * dW k ξ) =ᵐ[randomMeasure π]
          (fun ξ ↦ partialInnerX Fψ (X i) ξ - ∑ k : Fin r, dS i k * W k ξ)) ∧
        (∀ j, (fun x ↦ ∑ k : Fin r, dX k x * S k j) =ᵐ[volume]
          (fun x ↦ partialInnerXi π Fψ (W j) x - ∑ k : Fin r, X k x * dS k j)) :=
  ⟨galerkin_factor_eqs_of_orthog hπ hX hW hS hF hd, galerkin_orthog_of_factor_eqs hπ hX hW hF hd⟩

/-- Classical pointwise specialization of the DLR Galerkin equivalence: when `π` is strictly
positive everywhere and the basis functions, basis velocities, and partial contractions of `Fψ` are
continuous, Galerkin orthogonality is equivalent to the pointwise-everywhere factor system. -/
theorem dlr_galerkin_iff_factor_eqs_pointwise (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) (hS : IsUnit S) (hF : MemJointL2 π Fψ)
    (hd : IsOrthogonalGauge π X W dX dW) (hπ_pos : ∀ ξ, 0 < π ξ)
    (hX_cont : ∀ i, Continuous (X i)) (hW_cont : ∀ j, Continuous (W j))
    (hdX_cont : ∀ i, Continuous (dX i)) (hdW_cont : ∀ j, Continuous (dW j))
    (hFX_cont : ∀ i, Continuous (partialInnerX Fψ (X i)))
    (hFW_cont : ∀ j, Continuous (partialInnerXi π Fψ (W j))) :
    (∀ η ∈ tangentSpace π X S W,
        jointInner π (fun x ξ ↦ tangentEval X S W dX dS dW x ξ - Fψ x ξ) η = 0) ↔
      (∀ i j, dS i j = jointInner π Fψ (fun x ξ ↦ X i x * W j ξ)) ∧
        (∀ i ξ, ∑ k : Fin r, S i k * dW k ξ =
          partialInnerX Fψ (X i) ξ - ∑ k : Fin r, dS i k * W k ξ) ∧
        (∀ j x, ∑ k : Fin r, dX k x * S k j =
          partialInnerXi π Fψ (W j) x - ∑ k : Fin r, X k x * dS k j) := by
  rw [dlr_galerkin_iff_factor_eqs_ae hπ hX hW hS hF hd]
  refine ⟨?_, fun ⟨hdS_eq, hdW_pt, hdX_pt⟩ ↦
    ⟨hdS_eq, fun i ↦ Eventually.of_forall (hdW_pt i), fun j ↦ Eventually.of_forall (hdX_pt j)⟩⟩
  rintro ⟨hdS_eq, hdW_ae, hdX_ae⟩
  refine ⟨hdS_eq, fun i ξ ↦ ?_, fun j x ↦ ?_⟩
  · let u₁ : EuclideanSpace ℝ (Fin n) → ℂ := fun ξ' ↦ ∑ k : Fin r, S i k * dW k ξ'
    let u₂ : EuclideanSpace ℝ (Fin n) → ℂ :=
      fun ξ' ↦ partialInnerX Fψ (X i) ξ' - ∑ k : Fin r, dS i k * W k ξ'
    have hu_mem : MemRandomL2 π (u₁ - u₂) :=
      (memRandomL2_finset_sum Finset.univ fun k _ ↦ (hd.2.1 k).const_mul (S i k)).sub
        ((memRandomL2_partialInnerX hπ hF (hX.memLp i)).sub
          (memRandomL2_finset_sum Finset.univ fun k _ ↦ (hW.memRandomL2 hπ k).const_mul (dS i k)))
    have hu_cont : Continuous (u₁ - u₂) := by have := hFX_cont i; fun_prop
    have hdiff_ae : u₁ - u₂ =ᵐ[randomMeasure π] 0 := by
      filter_upwards [hdW_ae i] with ξ' hξ'; exact sub_eq_zero.mpr hξ'
    have h0_inner := (randomInner_self_eq_zero_iff_ae hπ hu_mem).mpr hdiff_ae
    exact sub_eq_zero.mp ((randomInner_self_eq_zero_iff_of_continuous_pos hπ hπ_pos hu_cont
      hu_mem).mp h0_inner ξ)
  · let v₁ : EuclideanSpace ℝ (Fin m) → ℂ := fun x' ↦ ∑ k : Fin r, dX k x' * S k j
    let v₂ : EuclideanSpace ℝ (Fin m) → ℂ :=
      fun x' ↦ partialInnerXi π Fψ (W j) x' - ∑ k : Fin r, X k x' * dS k j
    have hv_mem : MemLp (v₁ - v₂) 2 volume :=
      (memLp_finsetSum Finset.univ fun k _ ↦ (hd.1 k).mul_const (S k j)).sub
        ((memLp_partialInnerXi hπ hF (hW.memRandomL2 hπ j)).sub
          (memLp_finsetSum Finset.univ fun k _ ↦ (hX.memLp k).mul_const (dS k j)))
    have hv_cont : Continuous (v₁ - v₂) := by have := hFW_cont j; fun_prop
    have hdiff_ae : v₁ - v₂ =ᵐ[volume] 0 := by
      filter_upwards [hdX_ae j] with x' hx'; exact sub_eq_zero.mpr hx'
    have h0_inner := (spatialInner_self_eq_zero_iff_ae hv_mem).mpr hdiff_ae
    exact sub_eq_zero.mp ((spatialInner_self_eq_zero_iff_of_continuous hv_cont
      hv_mem).mp h0_inner x)

/-- Specialization of the almost-everywhere DLR Galerkin equivalence to
`schrodingerRHS ε V (lowRankEval X S W)`. -/
theorem schrodinger_dlr_galerkin_iff_ae {ε : ℝ}
    {V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X) (hW : IsRandomOrthonormal π W)
    (hS : IsUnit S) (hF : MemJointL2 π (schrodingerRHS ε V (lowRankEval X S W)))
    (hd : IsOrthogonalGauge π X W dX dW) :
    (∀ η ∈ tangentSpace π X S W, jointInner π (fun x ξ ↦
        tangentEval X S W dX dS dW x ξ - schrodingerRHS ε V (lowRankEval X S W) x ξ) η = 0) ↔
      (∀ i j, dS i j = jointInner π (schrodingerRHS ε V (lowRankEval X S W))
          (fun x ξ ↦ X i x * W j ξ)) ∧
        (∀ i, (fun ξ ↦ ∑ k : Fin r, S i k * dW k ξ) =ᵐ[randomMeasure π]
          (fun ξ ↦ partialInnerX (schrodingerRHS ε V (lowRankEval X S W)) (X i) ξ -
            ∑ k : Fin r, dS i k * W k ξ)) ∧
        (∀ j, (fun x ↦ ∑ k : Fin r, dX k x * S k j) =ᵐ[volume]
          (fun x ↦ partialInnerXi π (schrodingerRHS ε V (lowRankEval X S W)) (W j) x -
            ∑ k : Fin r, X k x * dS k j)) :=
  dlr_galerkin_iff_factor_eqs_ae hπ hX hW hS hF hd

/-- Specialization of the classical pointwise DLR Galerkin equivalence to
`schrodingerRHS ε V (lowRankEval X S W)`. -/
theorem schrodinger_dlr_galerkin_iff_pointwise {ε : ℝ}
    {V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X) (hW : IsRandomOrthonormal π W)
    (hS : IsUnit S) (hF : MemJointL2 π (schrodingerRHS ε V (lowRankEval X S W)))
    (hd : IsOrthogonalGauge π X W dX dW) (hπ_pos : ∀ ξ, 0 < π ξ)
    (hX_cont : ∀ i, Continuous (X i)) (hW_cont : ∀ j, Continuous (W j))
    (hdX_cont : ∀ i, Continuous (dX i)) (hdW_cont : ∀ j, Continuous (dW j))
    (hFX_cont : ∀ i, Continuous (partialInnerX (schrodingerRHS ε V (lowRankEval X S W)) (X i)))
    (hFW_cont : ∀ j, Continuous (partialInnerXi π (schrodingerRHS ε V (lowRankEval X S W)) (W j))) :
    (∀ η ∈ tangentSpace π X S W, jointInner π (fun x ξ ↦
        tangentEval X S W dX dS dW x ξ - schrodingerRHS ε V (lowRankEval X S W) x ξ) η = 0) ↔
      (∀ i j, dS i j = jointInner π (schrodingerRHS ε V (lowRankEval X S W))
          (fun x ξ ↦ X i x * W j ξ)) ∧
        (∀ i ξ, ∑ k : Fin r, S i k * dW k ξ =
          partialInnerX (schrodingerRHS ε V (lowRankEval X S W)) (X i) ξ -
            ∑ k : Fin r, dS i k * W k ξ) ∧
        (∀ j x, ∑ k : Fin r, dX k x * S k j =
          partialInnerXi π (schrodingerRHS ε V (lowRankEval X S W)) (W j) x -
            ∑ k : Fin r, X k x * dS k j) :=
  dlr_galerkin_iff_factor_eqs_pointwise hπ hX hW hS hF hd hπ_pos hX_cont hW_cont hdX_cont hdW_cont
    hFX_cont hFW_cont
end GalerkinSystem

end Papers.arxiv_2602_06808
