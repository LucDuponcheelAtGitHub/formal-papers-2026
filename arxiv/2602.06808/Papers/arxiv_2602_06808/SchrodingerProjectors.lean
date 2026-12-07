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

public import Papers.arxiv_2602_06808.ObservablesComplexity
public import Papers.arxiv_2602_06808.TangentGalerkin

/-!
# Spatial, Random, and Tangent-Space Orthogonal Projectors

This module formalizes the tangent-space orthogonal projection operator and projection form of the
DLR evolution equations (`DLR.tex`, lines 225–238, `\label{eq: projected_F}`,
`\label{eq: projector_expression}`, `\label{eq: projector_operator_form}`) of `arXiv:2602.06808v2`.
All statements are proved in Lean under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.06808».projSpatial`: orthogonal projector
  $P_{\mathcal{V}_X} g = \sum_i \langle g, X_i \rangle_x X_i$ onto $\mathrm{span}\{X_i\}$.
* `Papers.«arxiv-2602.06808».projRandom`: orthogonal projector
  $P_{\mathcal{V}_W} g = \sum_j \langle g, W_j \rangle_\xi W_j$ onto $\mathrm{span}\{W_j\}$.
* `Papers.«arxiv-2602.06808».tangentProj`: tangent-space orthogonal projector
  $\mathcal{P}(\psi_A) g = P_{\mathcal{V}_W} g - P_{\mathcal{V}_W} P_{\mathcal{V}_X} g +
  P_{\mathcal{V}_X} g$.
* `Papers.«arxiv-2602.06808».tangentProj_eq_sum`,
  `Papers.«arxiv-2602.06808».tangentProj_idem`,
  `Papers.«arxiv-2602.06808».jointInner_tangentProj_left`,
  `Papers.«arxiv-2602.06808».mem_tangentSpace_iff_tangentProj_eq`,
  `Papers.«arxiv-2602.06808».jointNorm_sub_tangentProj_le`,
  `Papers.«arxiv-2602.06808».schrodinger_dlr_eq_tangentProj_iff_ae`,
  `Papers.«arxiv-2602.06808».schrodinger_dlr_eq_tangentProj_iff_pointwise`:
  idempotence, self-adjointness, tangent-space characterization, least-squares optimality, and
  projection form of the DLR Galerkin equations.

## Source correspondence

* `\label{eq: projected_F}`, `\label{eq: projector_expression}`,
  `\label{eq: projector_operator_form}` (`DLR.tex`, lines 225–238):
  `projSpatial`, `projRandom`, `tangentProj`, `tangentProj_eq_sum`, `tangentProj_eq_operator`,
  `schrodinger_dlr_eq_tangentProj_iff_ae`, `schrodinger_dlr_eq_tangentProj_iff_pointwise`.

## Formalization notes

None.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal ComplexConjugate Matrix

namespace Papers.arxiv_2602_06808

private lemma spatialInner_sum_mul_basis {m r : ℕ}
    {X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ} (hX : IsSpatialOrthonormal X)
    (c : Fin r → ℂ) (i : Fin r) :
    spatialInner (fun x ↦ ∑ k : Fin r, c k * X k x) (X i) = c i := by
  rw [spatialInner_sum_left Finset.univ (fun k _ ↦ (hX.memLp k).const_mul (c k)) (hX.memLp i)]
  have hk : ∀ k : Fin r, spatialInner (fun x ↦ c k * X k x) (X i) =
      c k * (if k = i then 1 else 0) := fun k ↦ by
    change spatialInner (c k • X k) (X i) = _; rw [spatialInner_smul_left, hX.2 k i]
  simp_rw [hk]; simp

private lemma randomInner_sum_mul_basis {n r : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
    {W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ} (hπ : IsProbDensity π)
    (hW : IsRandomOrthonormal π W) (c : Fin r → ℂ) (j : Fin r) :
    randomInner π (fun ξ ↦ ∑ k : Fin r, c k * W k ξ) (W j) = c j := by
  rw [randomInner_sum_left Finset.univ hπ
    (fun k _ ↦ (hW.memRandomL2 hπ k).const_mul (c k)) (hW.memRandomL2 hπ j)]
  have hk : ∀ k : Fin r, randomInner π (fun ξ ↦ c k * W k ξ) (W j) =
      c k * (if k = j then 1 else 0) := fun k ↦ by
    change randomInner π (c k • W k) (W j) = _; rw [randomInner_smul_left, hW.2 k j]
  simp_rw [hk]; simp

/-! ### 1. Spatial, random, and tangent-space orthogonal projectors -/

/-- Orthogonal projection `P_{V_X} g(x, ξ) = ∑ᵢ ⟨g, Xᵢ⟩_x(ξ) Xᵢ(x)` onto `span{X₁, …, Xᵣ}` in the
spatial variable `x`. -/
noncomputable def projSpatial {m n r : ℕ} (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ)
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑ i : Fin r, partialInnerX g (X i) ξ * X i x

/-- Orthogonal projection `P_{V_W} g(x, ξ) = ∑ⱼ ⟨g, Wⱼ⟩_ξ(x) Wⱼ(ξ)` onto `span{W₁, …, Wᵣ}` in the
random variable `ξ`. -/
noncomputable def projRandom {m n r : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑ j : Fin r, partialInnerXi π g (W j) x * W j ξ

/-- Tangent-space orthogonal projector
`P(ψ_A) g = P_{V_W} g - P_{V_W} (P_{V_X} g) + P_{V_X} g` onto `𝓣_{ψ_A} 𝓜ᵣ`. -/
noncomputable def tangentProj {m n r : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
    (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ)
    (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
    (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  projRandom π W g x ξ - projRandom π W (projSpatial X g) x ξ + projSpatial X g x ξ

section ProjectorBasicAPI
variable {m n r : ℕ} (π : EuclideanSpace ℝ (Fin n) → ℝ)
  (X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ) (W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ)
  (g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ)
  (c : ℂ) (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n))

theorem projSpatial_def :
    projSpatial X g x ξ = ∑ i : Fin r, partialInnerX g (X i) ξ * X i x := rfl

@[simp, grind =] theorem projSpatial_zero_apply : projSpatial X 0 x ξ = 0 := by
  simp [projSpatial_def]

theorem projSpatial_zero :
    projSpatial X (0 : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) = 0 := by
  ext x' ξ'; exact projSpatial_zero_apply X x' ξ'

@[simp, grind =] theorem projSpatial_smul_apply :
    projSpatial X (c • g) x ξ = c * projSpatial X g x ξ := by
  simp_rw [projSpatial_def, partialInnerX_smul_left, mul_assoc, ← Finset.mul_sum]

theorem projRandom_def :
    projRandom π W g x ξ = ∑ j : Fin r, partialInnerXi π g (W j) x * W j ξ := rfl

@[simp, grind =] theorem projRandom_zero_apply : projRandom π W 0 x ξ = 0 := by
  simp [projRandom_def]

theorem projRandom_zero :
    projRandom π W (0 : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) = 0 := by
  ext x' ξ'; exact projRandom_zero_apply π W x' ξ'

@[simp, grind =] theorem projRandom_smul_apply :
    projRandom π W (c • g) x ξ = c * projRandom π W g x ξ := by
  simp_rw [projRandom_def, partialInnerXi_smul_left, mul_assoc, ← Finset.mul_sum]

theorem tangentProj_def :
    tangentProj π X W g x ξ =
      projRandom π W g x ξ - projRandom π W (projSpatial X g) x ξ + projSpatial X g x ξ := rfl

/-- Operator form `P(ψ_A) g = P_{V_W} g - P_{V_W} P_{V_X} g + P_{V_X} g` of `tangentProj`. -/
theorem tangentProj_eq_operator :
    tangentProj π X W g x ξ =
      projRandom π W g x ξ - projRandom π W (projSpatial X g) x ξ + projSpatial X g x ξ := rfl

@[simp, grind =] theorem tangentProj_zero_apply : tangentProj π X W 0 x ξ = 0 := by
  simp [tangentProj_def, projSpatial_zero]

theorem tangentProj_zero :
    tangentProj π X W (0 : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ) = 0 := by
  ext x' ξ'; exact tangentProj_zero_apply π X W x' ξ'

end ProjectorBasicAPI

section ProjectorProperties
variable {m n r : ℕ} {π : EuclideanSpace ℝ (Fin n) → ℝ}
  {X : Fin r → EuclideanSpace ℝ (Fin m) → ℂ} {W : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
  {g g₁ g₂ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}

theorem memJointL2_projSpatial (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hg : MemJointL2 π g) : MemJointL2 π (projSpatial X g) := by
  refine memJointL2_finset_sum Finset.univ fun i _ ↦ ?_
  have heq : (fun x ξ ↦ partialInnerX g (X i) ξ * X i x) =
      fun x ξ ↦ X i x * partialInnerX g (X i) ξ := by ext x ξ; ring
  rw [heq]; exact memJointL2_mul hπ (hX.memLp i) (memRandomL2_partialInnerX hπ hg (hX.memLp i))

theorem memJointL2_projRandom (hπ : IsProbDensity π) (hW : IsRandomOrthonormal π W)
    (hg : MemJointL2 π g) : MemJointL2 π (projRandom π W g) :=
  memJointL2_finset_sum Finset.univ fun j _ ↦
    memJointL2_mul hπ (memLp_partialInnerXi hπ hg (hW.memRandomL2 hπ j)) (hW.memRandomL2 hπ j)

theorem memJointL2_tangentProj (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) (hg : MemJointL2 π g) :
    MemJointL2 π (tangentProj π X W g) := by
  have h1 := memJointL2_projRandom hπ hW hg
  have h2 := memJointL2_projSpatial hπ hX hg
  have h3 := memJointL2_projRandom hπ hW h2
  change MemJointL2 π (projRandom π W g - projRandom π W (projSpatial X g) + projSpatial X g)
  exact (h1.sub h3).add h2

theorem projSpatial_add (hX : IsSpatialOrthonormal X)
    (hg₁ : ∀ ξ, MemLp (fun x ↦ g₁ x ξ) 2 volume)
    (hg₂ : ∀ ξ, MemLp (fun x ↦ g₂ x ξ) 2 volume) :
    projSpatial X (g₁ + g₂) = projSpatial X g₁ + projSpatial X g₂ := by
  ext x ξ
  simp only [projSpatial_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialInnerX_add_left (hg₁ ξ) (hg₂ ξ) (hX.memLp i), add_mul]

theorem projSpatial_sub (hX : IsSpatialOrthonormal X)
    (hg₁ : ∀ ξ, MemLp (fun x ↦ g₁ x ξ) 2 volume)
    (hg₂ : ∀ ξ, MemLp (fun x ↦ g₂ x ξ) 2 volume) :
    projSpatial X (g₁ - g₂) = projSpatial X g₁ - projSpatial X g₂ := by
  ext x ξ
  simp only [projSpatial_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [partialInnerX_sub_left (hg₁ ξ) (hg₂ ξ) (hX.memLp i), sub_mul]

theorem projRandom_add (hπ : IsProbDensity π) (hW : IsRandomOrthonormal π W)
    (hg₁ : ∀ x, MemRandomL2 π (g₁ x)) (hg₂ : ∀ x, MemRandomL2 π (g₂ x)) :
    projRandom π W (g₁ + g₂) = projRandom π W g₁ + projRandom π W g₂ := by
  ext x ξ
  simp only [projRandom_def, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partialInnerXi_add_left hπ (hg₁ x) (hg₂ x) (hW.memRandomL2 hπ j), add_mul]

theorem projRandom_sub (hπ : IsProbDensity π) (hW : IsRandomOrthonormal π W)
    (hg₁ : ∀ x, MemRandomL2 π (g₁ x)) (hg₂ : ∀ x, MemRandomL2 π (g₂ x)) :
    projRandom π W (g₁ - g₂) = projRandom π W g₁ - projRandom π W g₂ := by
  ext x ξ
  simp only [projRandom_def, Pi.sub_apply, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partialInnerXi_sub_left hπ (hg₁ x) (hg₂ x) (hW.memRandomL2 hπ j), sub_mul]

theorem partialInnerX_projSpatial_basis (hX : IsSpatialOrthonormal X) (i : Fin r)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    partialInnerX (projSpatial X g) (X i) ξ = partialInnerX g (X i) ξ := by
  rw [partialInnerX_def]
  exact spatialInner_sum_mul_basis hX (fun k ↦ partialInnerX g (X k) ξ) i

theorem partialInnerXi_projRandom_basis (hπ : IsProbDensity π) (hW : IsRandomOrthonormal π W)
    (j : Fin r) (x : EuclideanSpace ℝ (Fin m)) :
    partialInnerXi π (projRandom π W g) (W j) x = partialInnerXi π g (W j) x := by
  rw [partialInnerXi_def]
  exact randomInner_sum_mul_basis hπ hW (fun k ↦ partialInnerXi π g (W k) x) j

/-- Idempotence `P_{V_X} (P_{V_X} g) = P_{V_X} g` of `projSpatial` for spatial-orthonormal `X`. -/
theorem projSpatial_idem (hX : IsSpatialOrthonormal X) :
    projSpatial X (projSpatial X g) = projSpatial X g := by
  ext x ξ
  simp only [projSpatial_def, partialInnerX_projSpatial_basis hX]

/-- Idempotence `P_{V_W} (P_{V_W} g) = P_{V_W} g` of `projRandom` for `π`-orthonormal `W`. -/
theorem projRandom_idem (hπ : IsProbDensity π) (hW : IsRandomOrthonormal π W) :
    projRandom π W (projRandom π W g) = projRandom π W g := by
  ext x ξ
  simp only [projRandom_def, partialInnerXi_projRandom_basis hπ hW]

/-- Explicit matrix-sum expansion of `projRandom π W (projSpatial X g)`. -/
theorem projRandom_projSpatial_eq_sum (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) (hg : MemJointL2 π g)
    (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) :
    projRandom π W (projSpatial X g) x ξ =
      ∑ i : Fin r, ∑ j : Fin r,
        jointInner π g (fun y η ↦ X i y * W j η) * X i x * W j ξ := by
  rw [projRandom_def]
  have hterm : ∀ j : Fin r, partialInnerXi π (projSpatial X g) (W j) x =
      ∑ i : Fin r, jointInner π g (fun y η ↦ X i y * W j η) * X i x := fun j ↦ by
    rw [partialInnerXi_def]
    have hmem : ∀ i : Fin r, MemRandomL2 π (fun η ↦ partialInnerX g (X i) η * X i x) :=
      fun i ↦ (memRandomL2_partialInnerX hπ hg (hX.memLp i)).mul_const (X i x)
    change randomInner π (fun η ↦ ∑ i : Fin r, partialInnerX g (X i) η * X i x) (W j) = _
    rw [randomInner_sum_left Finset.univ hπ (fun i _ ↦ hmem i) (hW.memRandomL2 hπ j)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsmul : (fun η ↦ partialInnerX g (X i) η * X i x) = X i x • partialInnerX g (X i) := by
      ext η; simp [smul_eq_mul, mul_comm]
    rw [hsmul, randomInner_smul_left,
      jointInner_mul_right_eq_randomInner hπ hg (hX.memLp i) (hW.memRandomL2 hπ j), mul_comm]
  simp_rw [hterm, Finset.sum_mul]
  exact Finset.sum_comm

/-- Explicit matrix-sum expansion of `projSpatial X (projRandom π W g)`. -/
theorem projSpatial_projRandom_eq_sum (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) (hg : MemJointL2 π g)
    (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) :
    projSpatial X (projRandom π W g) x ξ =
      ∑ i : Fin r, ∑ j : Fin r,
        jointInner π g (fun y η ↦ X i y * W j η) * X i x * W j ξ := by
  rw [projSpatial_def]
  have hterm : ∀ i : Fin r, partialInnerX (projRandom π W g) (X i) ξ =
      ∑ j : Fin r, jointInner π g (fun y η ↦ X i y * W j η) * W j ξ := fun i ↦ by
    rw [partialInnerX_def]
    have hmem : ∀ j : Fin r, MemLp (fun y ↦ partialInnerXi π g (W j) y * W j ξ) 2 volume :=
      fun j ↦ (memLp_partialInnerXi hπ hg (hW.memRandomL2 hπ j)).mul_const (W j ξ)
    change spatialInner (fun y ↦ ∑ j : Fin r, partialInnerXi π g (W j) y * W j ξ) (X i) = _
    rw [spatialInner_sum_left Finset.univ (fun j _ ↦ hmem j) (hX.memLp i)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsmul : (fun y ↦ partialInnerXi π g (W j) y * W j ξ) =
        W j ξ • partialInnerXi π g (W j) := by
      ext y; simp [smul_eq_mul, mul_comm]
    rw [hsmul, spatialInner_smul_left,
      jointInner_mul_right_eq_spatialInner hπ hg (hX.memLp i) (hW.memRandomL2 hπ j), mul_comm]
  simp_rw [hterm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Commutativity `P_{V_X} P_{V_W} g = P_{V_W} P_{V_X} g` for `g ∈ MemJointL2 π`. -/
theorem projSpatial_projRandom_comm (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) (hg : MemJointL2 π g) :
    projSpatial X (projRandom π W g) = projRandom π W (projSpatial X g) := by
  ext x ξ
  rw [projSpatial_projRandom_eq_sum hπ hX hW hg x ξ, projRandom_projSpatial_eq_sum hπ hX hW hg x ξ]

/-- Explicit basis-expansion form of `tangentProj`:
`P(ψ_A) g = ∑ⱼ ⟨g, Wⱼ⟩_ξ Wⱼ - ∑ᵢ ∑ⱼ ⟨g, Xᵢ Wⱼ⟩_{x,ξ} Xᵢ Wⱼ + ∑ᵢ ⟨g, Xᵢ⟩_x Xᵢ`. -/
theorem tangentProj_eq_sum (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) (hg : MemJointL2 π g)
    (x : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) :
    tangentProj π X W g x ξ =
      ∑ j : Fin r, partialInnerXi π g (W j) x * W j ξ -
        ∑ i : Fin r, ∑ j : Fin r,
          jointInner π g (fun y η ↦ X i y * W j η) * X i x * W j ξ +
        ∑ i : Fin r, partialInnerX g (X i) ξ * X i x := by
  rw [tangentProj_def, projRandom_projSpatial_eq_sum hπ hX hW hg x ξ, projRandom_def,
    projSpatial_def]

/-- Self-adjointness of `projSpatial` under `jointInner`. -/
theorem jointInner_projSpatial_left (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hg₁ : MemJointL2 π g₁) (hg₂ : MemJointL2 π g₂) :
    jointInner π (projSpatial X g₁) g₂ = jointInner π g₁ (projSpatial X g₂) := by
  have ht₁ : ∀ i : Fin r, MemJointL2 π (fun x ξ ↦ partialInnerX g₁ (X i) ξ * X i x) := fun i ↦ by
    have heq : (fun x ξ ↦ partialInnerX g₁ (X i) ξ * X i x) =
        fun x ξ ↦ X i x * partialInnerX g₁ (X i) ξ := by ext x ξ; ring
    rw [heq]; exact memJointL2_mul hπ (hX.memLp i) (memRandomL2_partialInnerX hπ hg₁ (hX.memLp i))
  have ht₂ : ∀ i : Fin r, MemJointL2 π (fun x ξ ↦ partialInnerX g₂ (X i) ξ * X i x) := fun i ↦ by
    have heq : (fun x ξ ↦ partialInnerX g₂ (X i) ξ * X i x) =
        fun x ξ ↦ X i x * partialInnerX g₂ (X i) ξ := by ext x ξ; ring
    rw [heq]; exact memJointL2_mul hπ (hX.memLp i) (memRandomL2_partialInnerX hπ hg₂ (hX.memLp i))
  change jointInner π (fun x ξ ↦ ∑ i : Fin r, partialInnerX g₁ (X i) ξ * X i x) g₂ =
    jointInner π g₁ (fun x ξ ↦ ∑ i : Fin r, partialInnerX g₂ (X i) ξ * X i x)
  rw [jointInner_sum_left Finset.univ hπ (fun i _ ↦ ht₁ i) hg₂,
    jointInner_sum_right Finset.univ hπ hg₁ (fun i _ ↦ ht₂ i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq₁ : (fun x ξ ↦ partialInnerX g₁ (X i) ξ * X i x) =
      fun x ξ ↦ X i x * partialInnerX g₁ (X i) ξ := by ext x ξ; ring
  have heq₂ : (fun x ξ ↦ partialInnerX g₂ (X i) ξ * X i x) =
      fun x ξ ↦ X i x * partialInnerX g₂ (X i) ξ := by ext x ξ; ring
  rw [heq₁, heq₂, ← star_jointInner π g₂,
    jointInner_mul_right_eq_randomInner hπ hg₂ (hX.memLp i)
      (memRandomL2_partialInnerX hπ hg₁ (hX.memLp i)),
    star_randomInner,
    jointInner_mul_right_eq_randomInner hπ hg₁ (hX.memLp i)
      (memRandomL2_partialInnerX hπ hg₂ (hX.memLp i))]

/-- Self-adjointness of `projRandom` under `jointInner`. -/
theorem jointInner_projRandom_left (hπ : IsProbDensity π) (hW : IsRandomOrthonormal π W)
    (hg₁ : MemJointL2 π g₁) (hg₂ : MemJointL2 π g₂) :
    jointInner π (projRandom π W g₁) g₂ = jointInner π g₁ (projRandom π W g₂) := by
  have ht₁ : ∀ j : Fin r, MemJointL2 π (fun x ξ ↦ partialInnerXi π g₁ (W j) x * W j ξ) :=
    fun j ↦ memJointL2_mul hπ (memLp_partialInnerXi hπ hg₁ (hW.memRandomL2 hπ j))
      (hW.memRandomL2 hπ j)
  have ht₂ : ∀ j : Fin r, MemJointL2 π (fun x ξ ↦ partialInnerXi π g₂ (W j) x * W j ξ) :=
    fun j ↦ memJointL2_mul hπ (memLp_partialInnerXi hπ hg₂ (hW.memRandomL2 hπ j))
      (hW.memRandomL2 hπ j)
  change jointInner π (fun x ξ ↦ ∑ j : Fin r, partialInnerXi π g₁ (W j) x * W j ξ) g₂ =
    jointInner π g₁ (fun x ξ ↦ ∑ j : Fin r, partialInnerXi π g₂ (W j) x * W j ξ)
  rw [jointInner_sum_left Finset.univ hπ (fun j _ ↦ ht₁ j) hg₂,
    jointInner_sum_right Finset.univ hπ hg₁ (fun j _ ↦ ht₂ j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← star_jointInner π g₂,
    jointInner_mul_right_eq_spatialInner hπ hg₂
      (memLp_partialInnerXi hπ hg₁ (hW.memRandomL2 hπ j)) (hW.memRandomL2 hπ j),
    star_spatialInner,
    jointInner_mul_right_eq_spatialInner hπ hg₁
      (memLp_partialInnerXi hπ hg₂ (hW.memRandomL2 hπ j)) (hW.memRandomL2 hπ j)]

/-- Self-adjointness of `tangentProj` under `jointInner`:
`⟨P(ψ_A) g₁, g₂⟩_{x,ξ} = ⟨g₁, P(ψ_A) g₂⟩_{x,ξ}`. -/
theorem jointInner_tangentProj_left (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) (hg₁ : MemJointL2 π g₁) (hg₂ : MemJointL2 π g₂) :
    jointInner π (tangentProj π X W g₁) g₂ = jointInner π g₁ (tangentProj π X W g₂) := by
  have hpW₁ := memJointL2_projRandom hπ hW hg₁
  have hpX₁ := memJointL2_projSpatial hπ hX hg₁
  have hpWX₁ := memJointL2_projRandom hπ hW hpX₁
  have hpW₂ := memJointL2_projRandom hπ hW hg₂
  have hpX₂ := memJointL2_projSpatial hπ hX hg₂
  have hpWX₂ := memJointL2_projRandom hπ hW hpX₂
  change jointInner π (projRandom π W g₁ - projRandom π W (projSpatial X g₁) + projSpatial X g₁)
      g₂ =
    jointInner π g₁ (projRandom π W g₂ - projRandom π W (projSpatial X g₂) + projSpatial X g₂)
  rw [jointInner_add_left hπ (hpW₁.sub hpWX₁) hpX₁ hg₂,
    jointInner_sub_left hπ hpW₁ hpWX₁ hg₂,
    jointInner_add_right hπ hg₁ (hpW₂.sub hpWX₂) hpX₂,
    jointInner_sub_right hπ hg₁ hpW₂ hpWX₂,
    jointInner_projRandom_left hπ hW hg₁ hg₂,
    jointInner_projSpatial_left hπ hX hg₁ hg₂,
    jointInner_projRandom_left hπ hW hpX₁ hg₂,
    jointInner_projSpatial_left hπ hX hg₁ hpW₂,
    projSpatial_projRandom_comm hπ hX hW hg₂]

/-- Idempotence `P(ψ_A) (P(ψ_A) g) = P(ψ_A) g` of `tangentProj` for `g ∈ MemJointL2 π`. -/
theorem tangentProj_idem (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) (hg : MemJointL2 π g) :
    tangentProj π X W (tangentProj π X W g) = tangentProj π X W g := by
  have hpX : MemJointL2 π (projSpatial X g) := memJointL2_projSpatial hπ hX hg
  have heq : tangentProj π X W g =
      (projRandom π W g - projRandom π W (projSpatial X g)) + projSpatial X g := rfl
  have hW1 : ∀ x, MemRandomL2 π (projRandom π W g x) := fun x ↦
    memRandomL2_finset_sum Finset.univ fun j _ ↦
      (hW.memRandomL2 hπ j).const_mul (partialInnerXi π g (W j) x)
  have hW2 : ∀ x, MemRandomL2 π (projRandom π W (projSpatial X g) x) := fun x ↦
    memRandomL2_finset_sum Finset.univ fun j _ ↦
      (hW.memRandomL2 hπ j).const_mul (partialInnerXi π (projSpatial X g) (W j) x)
  have hW3 : ∀ x, MemRandomL2 π (projSpatial X g x) := fun x ↦
    memRandomL2_finset_sum Finset.univ fun i _ ↦
      (memRandomL2_partialInnerX hπ hg (hX.memLp i)).mul_const (X i x)
  have hX1 : ∀ ξ, MemLp (fun x ↦ projRandom π W g x ξ) 2 volume := fun ξ ↦
    memLp_finsetSum Finset.univ fun j _ ↦
      (memLp_partialInnerXi hπ hg (hW.memRandomL2 hπ j)).mul_const (W j ξ)
  have hX2 : ∀ ξ, MemLp (fun x ↦ projRandom π W (projSpatial X g) x ξ) 2 volume := fun ξ ↦
    memLp_finsetSum Finset.univ fun j _ ↦
      (memLp_partialInnerXi hπ hpX (hW.memRandomL2 hπ j)).mul_const (W j ξ)
  have hX3 : ∀ ξ, MemLp (fun x ↦ projSpatial X g x ξ) 2 volume := fun ξ ↦
    memLp_finsetSum Finset.univ fun i _ ↦
      (hX.memLp i).const_mul (partialInnerX g (X i) ξ)
  have hpW_idem : projRandom π W (tangentProj π X W g) = projRandom π W g := by
    change projRandom π W ((projRandom π W g - projRandom π W (projSpatial X g)) +
      projSpatial X g) = projRandom π W g
    rw [projRandom_add (g₁ := projRandom π W g - projRandom π W (projSpatial X g))
        hπ hW (fun x ↦ (hW1 x).sub (hW2 x)) hW3,
      projRandom_sub hπ hW hW1 hW2, projRandom_idem hπ hW, projRandom_idem hπ hW,
      sub_add_cancel]
  have hpX_idem : projSpatial X (tangentProj π X W g) = projSpatial X g := by
    change projSpatial X ((projRandom π W g - projRandom π W (projSpatial X g)) +
      projSpatial X g) = projSpatial X g
    rw [projSpatial_add (g₁ := projRandom π W g - projRandom π W (projSpatial X g))
        hX (fun ξ ↦ (hX1 ξ).sub (hX2 ξ)) hX3,
      projSpatial_sub hX hX1 hX2, projSpatial_projRandom_comm hπ hX hW hg,
      projSpatial_projRandom_comm hπ hX hW hpX, projSpatial_idem hX, sub_self, zero_add]
  change projRandom π W (tangentProj π X W g) -
      projRandom π W (projSpatial X (tangentProj π X W g)) +
      projSpatial X (tangentProj π X W g) = tangentProj π X W g
  rw [hpW_idem, hpX_idem]; rfl

/-- Range membership: for any `g ∈ MemJointL2 π` and nonsingular `S`, `tangentProj π X W g` lies
in `tangentSpace π X S W`. -/
theorem tangentProj_mem_tangentSpace (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) {S : Matrix (Fin r) (Fin r) ℂ} (hS : IsUnit S)
    (hg : MemJointL2 π g) : tangentProj π X W g ∈ tangentSpace π X S W := by
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hS
  let dS : Matrix (Fin r) (Fin r) ℂ :=
    Matrix.of fun i j ↦ jointInner π g (fun x ξ ↦ X i x * W j ξ)
  let dX : Fin r → EuclideanSpace ℝ (Fin m) → ℂ := fun i x ↦
    ∑ j : Fin r, (partialInnerXi π g (W j) x - ∑ k : Fin r, X k x * dS k j) * S⁻¹ j i
  let dW : Fin r → EuclideanSpace ℝ (Fin n) → ℂ := fun j ξ ↦
    ∑ i : Fin r, S⁻¹ j i * (partialInnerX g (X i) ξ - ∑ k : Fin r, dS i k * W k ξ)
  have hdX_mem : ∀ i, MemLp (dX i) 2 volume := fun i ↦
    memLp_finsetSum Finset.univ fun j _ ↦
      ((memLp_partialInnerXi hπ hg (hW.memRandomL2 hπ j)).sub
        (memLp_finsetSum Finset.univ fun k _ ↦ (hX.memLp k).mul_const (dS k j))).mul_const
          (S⁻¹ j i)
  have hdW_mem : ∀ j, MemRandomL2 π (dW j) := fun j ↦
    memRandomL2_finset_sum Finset.univ fun i _ ↦
      ((memRandomL2_partialInnerX hπ hg (hX.memLp i)).sub
        (memRandomL2_finset_sum Finset.univ fun k _ ↦
          (hW.memRandomL2 hπ k).const_mul (dS i k))).const_mul (S⁻¹ j i)
  have hgauge : IsOrthogonalGauge π X W dX dW := by
    refine ⟨hdX_mem, hdW_mem, fun i l ↦ ?_, fun j l ↦ ?_⟩
    · let fX : Fin r → EuclideanSpace ℝ (Fin m) → ℂ := fun j x ↦
        (partialInnerXi π g (W j) x - ∑ k : Fin r, X k x * dS k j) * S⁻¹ j i
      have hfX_mem : ∀ j : Fin r, MemLp (fX j) 2 volume := fun j ↦
        ((memLp_partialInnerXi hπ hg (hW.memRandomL2 hπ j)).sub
          (memLp_finsetSum Finset.univ fun k _ ↦ (hX.memLp k).mul_const (dS k j))).mul_const
            (S⁻¹ j i)
      change spatialInner (fun x ↦ ∑ j : Fin r, fX j x) (X l) = 0
      rw [spatialInner_sum_left Finset.univ (fun j _ ↦ hfX_mem j) (hX.memLp l)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hsm : fX j =
          (S⁻¹ j i) • (partialInnerXi π g (W j) - fun x ↦ ∑ k : Fin r, dS k j * X k x) := by
        ext x; simp only [fX, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
        rw [mul_comm]
        congr 2
        exact Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsm, spatialInner_smul_left, spatialInner_sub_left
        (memLp_partialInnerXi hπ hg (hW.memRandomL2 hπ j))
        (memLp_finsetSum Finset.univ fun k _ ↦ (hX.memLp k).const_mul (dS k j)) (hX.memLp l),
        ← jointInner_mul_right_eq_spatialInner hπ hg (hX.memLp l) (hW.memRandomL2 hπ j),
        spatialInner_sum_mul_basis hX (fun k ↦ dS k j) l]
      simp [dS]
    · let fW : Fin r → EuclideanSpace ℝ (Fin n) → ℂ := fun i ξ ↦
        S⁻¹ j i * (partialInnerX g (X i) ξ - ∑ k : Fin r, dS i k * W k ξ)
      have hfW_mem : ∀ i : Fin r, MemRandomL2 π (fW i) := fun i ↦
        ((memRandomL2_partialInnerX hπ hg (hX.memLp i)).sub
          (memRandomL2_finset_sum Finset.univ fun k _ ↦
            (hW.memRandomL2 hπ k).const_mul (dS i k))).const_mul (S⁻¹ j i)
      change randomInner π (fun ξ ↦ ∑ i : Fin r, fW i ξ) (W l) = 0
      rw [randomInner_sum_left Finset.univ hπ (fun i _ ↦ hfW_mem i) (hW.memRandomL2 hπ l)]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hsm : fW i =
          (S⁻¹ j i) • (partialInnerX g (X i) - fun ξ ↦ ∑ k : Fin r, dS i k * W k ξ) := rfl
      rw [hsm, randomInner_smul_left, randomInner_sub_left hπ
        (memRandomL2_partialInnerX hπ hg (hX.memLp i))
        (memRandomL2_finset_sum Finset.univ fun k _ ↦ (hW.memRandomL2 hπ k).const_mul (dS i k))
        (hW.memRandomL2 hπ l),
        ← jointInner_mul_right_eq_randomInner hπ hg (hX.memLp i) (hW.memRandomL2 hπ l),
        randomInner_sum_mul_basis hπ hW (dS i) l]
      simp [dS]
  refine ⟨dX, dS, dW, hgauge, ?_⟩
  ext x ξ
  rw [tangentProj_eq_sum hπ hX hW hg x ξ, tangentEval_def]
  have hsumX : ∑ i : Fin r, ∑ j : Fin r, dX i x * S i j * W j ξ =
      ∑ j : Fin r, partialInnerXi π g (W j) x * W j ξ -
        ∑ i : Fin r, ∑ j : Fin r, dS i j * X i x * W j ξ := by
    have hrow : ∀ j : Fin r, ∑ i : Fin r, dX i x * S i j =
        partialInnerXi π g (W j) x - ∑ i : Fin r, X i x * dS i j := fun j ↦ by
      simp_rw [dX, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hcoll : ∀ k : Fin r,
          (∑ i : Fin r, (partialInnerXi π g (W k) x - ∑ l : Fin r, X l x * dS l k) *
            S⁻¹ k i * S i j) =
          (partialInnerXi π g (W k) x - ∑ l : Fin r, X l x * dS l k) * (S⁻¹ * S) k j :=
        fun k ↦ by simp_rw [Matrix.mul_apply, Finset.mul_sum, mul_assoc]
      simp_rw [hcoll, Matrix.nonsing_inv_mul S hSdet, Matrix.one_apply]; simp
    calc ∑ i : Fin r, ∑ j : Fin r, dX i x * S i j * W j ξ
        = ∑ j : Fin r, (∑ i : Fin r, dX i x * S i j) * W j ξ := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [Finset.sum_mul]
      _ = ∑ j : Fin r, (partialInnerXi π g (W j) x - ∑ i : Fin r, X i x * dS i j) * W j ξ := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [hrow j]
      _ = ∑ j : Fin r, partialInnerXi π g (W j) x * W j ξ -
            ∑ i : Fin r, ∑ j : Fin r, dS i j * X i x * W j ξ := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
          rw [Finset.sum_comm]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsumW : ∑ i : Fin r, ∑ j : Fin r, X i x * S i j * dW j ξ =
      ∑ i : Fin r, partialInnerX g (X i) ξ * X i x -
        ∑ i : Fin r, ∑ j : Fin r, dS i j * X i x * W j ξ := by
    have hcol : ∀ i : Fin r, ∑ j : Fin r, S i j * dW j ξ =
        partialInnerX g (X i) ξ - ∑ j : Fin r, dS i j * W j ξ := fun i ↦ by
      simp_rw [dW, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hcoll : ∀ k : Fin r,
          (∑ j : Fin r, S i j * (S⁻¹ j k * (partialInnerX g (X k) ξ -
            ∑ l : Fin r, dS k l * W l ξ))) =
          (S * S⁻¹) i k * (partialInnerX g (X k) ξ - ∑ l : Fin r, dS k l * W l ξ) :=
        fun k ↦ by simp_rw [Matrix.mul_apply, Finset.sum_mul, mul_assoc]
      simp_rw [hcoll, Matrix.mul_nonsing_inv S hSdet, Matrix.one_apply]; simp
    calc ∑ i : Fin r, ∑ j : Fin r, X i x * S i j * dW j ξ
        = ∑ i : Fin r, X i x * (∑ j : Fin r, S i j * dW j ξ) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : Fin r, X i x * (partialInnerX g (X i) ξ - ∑ j : Fin r, dS i j * W j ξ) := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [hcol i]
      _ = ∑ i : Fin r, partialInnerX g (X i) ξ * X i x -
            ∑ i : Fin r, ∑ j : Fin r, dS i j * X i x * W j ξ := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          congr 1
          · refine Finset.sum_congr rfl fun i _ ↦ by ring
          · refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsumS : ∑ i : Fin r, ∑ j : Fin r, X i x * dS i j * W j ξ =
      ∑ i : Fin r, ∑ j : Fin r, dS i j * X i x * W j ξ :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hsplit : ∑ i : Fin r, ∑ j : Fin r,
        (dX i x * S i j * W j ξ + X i x * dS i j * W j ξ + X i x * S i j * dW j ξ) =
      (∑ i : Fin r, ∑ j : Fin r, dX i x * S i j * W j ξ) +
        (∑ i : Fin r, ∑ j : Fin r, X i x * dS i j * W j ξ) +
        (∑ i : Fin r, ∑ j : Fin r, X i x * S i j * dW j ξ) := by
    simp only [← Finset.sum_add_distrib]
  rw [hsplit, hsumX, hsumS, hsumW]
  simp only [dS, Matrix.of_apply]; ring

/-- Every tangent vector `η ∈ tangentSpace π X S W` is fixed by `tangentProj π X W`. -/
theorem tangentProj_eq_of_mem_tangentSpace (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) {S : Matrix (Fin r) (Fin r) ℂ}
    {η : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hη : η ∈ tangentSpace π X S W) : tangentProj π X W η = η := by
  rcases hη with ⟨ηX, ηS, ηW, hg, rfl⟩
  have hmem := memJointL2_tangentEval hπ hX S hW hg.1 ηS hg.2.1
  ext x ξ
  rw [tangentProj_eq_sum hπ hX hW hmem x ξ]
  have hsumS : ∑ i : Fin r, ∑ j : Fin r,
      jointInner π (tangentEval X S W ηX ηS ηW) (fun y η' ↦ X i y * W j η') * X i x * W j ξ =
      ∑ i : Fin r, ∑ j : Fin r, X i x * ηS i j * W j ξ :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      rw [← tangent_unique_S hπ hX hW S hg ηS i j]; ring
  have hsumX : ∑ j : Fin r, partialInnerXi π (tangentEval X S W ηX ηS ηW) (W j) x * W j ξ =
      ∑ i : Fin r, ∑ j : Fin r, ηX i x * S i j * W j ξ +
        ∑ i : Fin r, ∑ j : Fin r, X i x * ηS i j * W j ξ := by
    have h1 : ∀ j : Fin r, partialInnerXi π (tangentEval X S W ηX ηS ηW) (W j) x =
        ∑ i : Fin r, ηX i x * S i j + ∑ i : Fin r, X i x * ηS i j := fun j ↦
      (sub_eq_iff_eq_add.mp (tangent_unique_X hπ hW S hg ηS j x).symm)
    simp_rw [h1, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_comm (s := Finset.univ)
      (f := fun j i ↦ X i x * ηS i j * W j ξ)]
  have hsumW : ∑ i : Fin r, partialInnerX (tangentEval X S W ηX ηS ηW) (X i) ξ * X i x =
      ∑ i : Fin r, ∑ j : Fin r, X i x * S i j * ηW j ξ +
        ∑ i : Fin r, ∑ j : Fin r, X i x * ηS i j * W j ξ := by
    have h1 : ∀ i : Fin r, partialInnerX (tangentEval X S W ηX ηS ηW) (X i) ξ =
        ∑ j : Fin r, S i j * ηW j ξ + ∑ j : Fin r, ηS i j * W j ξ := fun i ↦
      (sub_eq_iff_eq_add.mp (tangent_unique_W hX S hg ηS i ξ).symm)
    simp_rw [h1, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsumX, hsumS, hsumW, tangentEval_def]
  have hsplit : ∑ i : Fin r, ∑ j : Fin r,
        (ηX i x * S i j * W j ξ + X i x * ηS i j * W j ξ + X i x * S i j * ηW j ξ) =
      (∑ i : Fin r, ∑ j : Fin r, ηX i x * S i j * W j ξ) +
        (∑ i : Fin r, ∑ j : Fin r, X i x * ηS i j * W j ξ) +
        (∑ i : Fin r, ∑ j : Fin r, X i x * S i j * ηW j ξ) := by
    simp only [← Finset.sum_add_distrib]
  rw [hsplit]; ring

/-- Fixed-point characterization of `tangentSpace π X S W` on `MemJointL2 π`:
`η ∈ tangentSpace π X S W ↔ tangentProj π X W η = η`. -/
theorem mem_tangentSpace_iff_tangentProj_eq (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) {S : Matrix (Fin r) (Fin r) ℂ} (hS : IsUnit S)
    {η : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ} (hη : MemJointL2 π η) :
    η ∈ tangentSpace π X S W ↔ tangentProj π X W η = η :=
  ⟨tangentProj_eq_of_mem_tangentSpace hπ hX hW,
    fun hfix ↦ hfix ▸ tangentProj_mem_tangentSpace hπ hX hW hS hη⟩

/-- Galerkin orthogonality of the projection residual `g - tangentProj π X W g` against every
tangent vector `η ∈ tangentSpace π X S W`. -/
theorem jointInner_sub_tangentProj_eq_zero (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) {S : Matrix (Fin r) (Fin r) ℂ}
    (hg : MemJointL2 π g) {η : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hη : η ∈ tangentSpace π X S W) :
    jointInner π (fun x ξ ↦ g x ξ - tangentProj π X W g x ξ) η = 0 := by
  have hη_L2 := memJointL2_of_mem_tangentSpace hπ hX hW hη
  change jointInner π (g - tangentProj π X W g) η = 0
  rw [jointInner_sub_left hπ hg (memJointL2_tangentProj hπ hX hW hg) hη_L2,
    jointInner_tangentProj_left hπ hX hW hg hη_L2,
    tangentProj_eq_of_mem_tangentSpace hπ hX hW hη, sub_self]

/-- Least-squares optimality of `tangentProj π X W g` over `tangentSpace π X S W`. -/
theorem jointNorm_sub_tangentProj_le (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X)
    (hW : IsRandomOrthonormal π W) {S : Matrix (Fin r) (Fin r) ℂ} (hS : IsUnit S)
    (hg : MemJointL2 π g) {η : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hη : η ∈ tangentSpace π X S W) :
    jointNorm π (fun x ξ ↦ g x ξ - tangentProj π X W g x ξ) ≤
      jointNorm π (fun x ξ ↦ g x ξ - η x ξ) := by
  have hp_mem : tangentProj π X W g ∈ tangentSpace π X S W :=
    tangentProj_mem_tangentSpace hπ hX hW hS hg
  have hp_L2 := memJointL2_tangentProj hπ hX hW hg
  have hη_L2 := memJointL2_of_mem_tangentSpace hπ hX hW hη
  have hdiff : tangentProj π X W g - η ∈ tangentSpace π X S W :=
    sub_mem_tangentSpace hπ hX hW hp_mem hη
  have horth : jointInner π (g - tangentProj π X W g) (tangentProj π X W g - η) = 0 :=
    jointInner_sub_tangentProj_eq_zero hπ hX hW hg hdiff
  have hpyth := jointNorm_add_sq_of_orthog hπ (hg.sub hp_L2) (hp_L2.sub hη_L2) horth
  have hsplit :
      (fun x ξ ↦ g x ξ - η x ξ) = (g - tangentProj π X W g) + (tangentProj π X W g - η) := by
    ext x ξ; simp
  have hsq : jointNorm π (fun x ξ ↦ g x ξ - tangentProj π X W g x ξ) ^ 2 ≤
      jointNorm π (fun x ξ ↦ g x ξ - η x ξ) ^ 2 := by
    rw [hsplit, hpyth]; exact le_add_of_nonneg_right (sq_nonneg _)
  nlinarith [jointNorm_nonneg π (fun x ξ ↦ g x ξ - tangentProj π X W g x ξ),
    jointNorm_nonneg π (fun x ξ ↦ g x ξ - η x ξ)]

/-- Pointwise identity `tangentEval X S W dX dS dW = tangentProj π X W Fψ` whenever `(dX, dS, dW)`
satisfies the pointwise DLR factor equations. -/
theorem tangentEval_eq_tangentProj_of_factor_eqs {S dS : Matrix (Fin r) (Fin r) ℂ}
    {dX : Fin r → EuclideanSpace ℝ (Fin m) → ℂ} {dW : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
    {Fψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X) (hW : IsRandomOrthonormal π W)
    (hF : MemJointL2 π Fψ)
    (hdS : ∀ i j, dS i j = jointInner π Fψ (fun x ξ ↦ X i x * W j ξ))
    (hdW : ∀ i ξ, ∑ k : Fin r, S i k * dW k ξ =
      partialInnerX Fψ (X i) ξ - ∑ k : Fin r, dS i k * W k ξ)
    (hdX : ∀ j x, ∑ k : Fin r, dX k x * S k j =
      partialInnerXi π Fψ (W j) x - ∑ k : Fin r, X k x * dS k j) :
    tangentEval X S W dX dS dW = tangentProj π X W Fψ := by
  ext x ξ
  rw [tangentEval_def, tangentProj_eq_sum hπ hX hW hF x ξ]
  have hsplit : ∑ i : Fin r, ∑ j : Fin r,
        (dX i x * S i j * W j ξ + X i x * dS i j * W j ξ + X i x * S i j * dW j ξ) =
      (∑ i : Fin r, ∑ j : Fin r, dX i x * S i j * W j ξ) +
        (∑ i : Fin r, ∑ j : Fin r, X i x * dS i j * W j ξ) +
        (∑ i : Fin r, ∑ j : Fin r, X i x * S i j * dW j ξ) := by
    simp only [← Finset.sum_add_distrib]
  have h1 : ∑ i : Fin r, ∑ j : Fin r, dX i x * S i j * W j ξ =
      ∑ j : Fin r, partialInnerXi π Fψ (W j) x * W j ξ -
        ∑ i : Fin r, ∑ j : Fin r, dS i j * X i x * W j ξ := by
    calc ∑ i : Fin r, ∑ j : Fin r, dX i x * S i j * W j ξ
        = ∑ j : Fin r, (∑ i : Fin r, dX i x * S i j) * W j ξ := by
          rw [Finset.sum_comm]; simp_rw [Finset.sum_mul]
      _ = ∑ j : Fin r, (partialInnerXi π Fψ (W j) x - ∑ i : Fin r, X i x * dS i j) * W j ξ := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [hdX j x]
      _ = ∑ j : Fin r, partialInnerXi π Fψ (W j) x * W j ξ -
            ∑ i : Fin r, ∑ j : Fin r, dS i j * X i x * W j ξ := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
          rw [Finset.sum_comm (s := Finset.univ) (f := fun j i ↦ X i x * dS i j * W j ξ)]
          congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h2 : ∑ i : Fin r, ∑ j : Fin r, X i x * dS i j * W j ξ =
      ∑ i : Fin r, ∑ j : Fin r, dS i j * X i x * W j ξ :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have h3 : ∑ i : Fin r, ∑ j : Fin r, X i x * S i j * dW j ξ =
      ∑ i : Fin r, partialInnerX Fψ (X i) ξ * X i x -
        ∑ i : Fin r, ∑ j : Fin r, dS i j * X i x * W j ξ := by
    calc ∑ i : Fin r, ∑ j : Fin r, X i x * S i j * dW j ξ
        = ∑ i : Fin r, (∑ j : Fin r, S i j * dW j ξ) * X i x := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : Fin r, (partialInnerX Fψ (X i) ξ - ∑ j : Fin r, dS i j * W j ξ) * X i x := by
          refine Finset.sum_congr rfl fun i _ ↦ by rw [hdW i ξ]
      _ = ∑ i : Fin r, partialInnerX Fψ (X i) ξ * X i x -
            ∑ i : Fin r, ∑ j : Fin r, dS i j * X i x * W j ξ := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit, h1, h2, h3]
  simp only [hdS]; ring

/-- Almost-everywhere projection-form equivalence: under `IsOrthogonalGauge π X W dX dW`, Galerkin
orthogonality against `tangentSpace π X S W` is equivalent to
`tangentEval X S W dX dS dW =ᵐ[jointMeasure π] tangentProj π X W Fψ`. -/
theorem tangentEval_ae_eq_tangentProj_iff_galerkin {S dS : Matrix (Fin r) (Fin r) ℂ}
    {dX : Fin r → EuclideanSpace ℝ (Fin m) → ℂ} {dW : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
    {Fψ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℂ}
    (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X) (hW : IsRandomOrthonormal π W)
    (hS : IsUnit S) (hF : MemJointL2 π Fψ) (hd : IsOrthogonalGauge π X W dX dW) :
    (∀ η ∈ tangentSpace π X S W,
        jointInner π (fun x ξ ↦ tangentEval X S W dX dS dW x ξ - Fψ x ξ) η = 0) ↔
      Function.uncurry (tangentEval X S W dX dS dW) =ᵐ[jointMeasure π]
        Function.uncurry (tangentProj π X W Fψ) := by
  let dψ := tangentEval X S W dX dS dW
  let Pψ := tangentProj π X W Fψ
  have hdψ_T : dψ ∈ tangentSpace π X S W := ⟨dX, dS, dW, hd, rfl⟩
  have hdψ_L2 : MemJointL2 π dψ := memJointL2_tangentEval hπ hX S hW hd.1 dS hd.2.1
  have hPψ_T : Pψ ∈ tangentSpace π X S W := tangentProj_mem_tangentSpace hπ hX hW hS hF
  have hPψ_L2 : MemJointL2 π Pψ := memJointL2_tangentProj hπ hX hW hF
  refine ⟨fun hgal ↦ ?_, fun hae η hη ↦ ?_⟩
  · have horth := hgal (dψ - Pψ) (sub_mem_tangentSpace hπ hX hW hdψ_T hPψ_T)
    have hP_orth := jointInner_sub_tangentProj_eq_zero hπ hX hW hF
      (sub_mem_tangentSpace hπ hX hW hdψ_T hPψ_T)
    have hsum : jointInner π (dψ - Pψ) (dψ - Pψ) = 0 := by
      have hsub : (fun x ξ ↦ dψ x ξ - Fψ x ξ) - (fun x ξ ↦ Pψ x ξ - Fψ x ξ) = dψ - Pψ := by
        ext x ξ; simp
      have hP' : jointInner π (fun x ξ ↦ Pψ x ξ - Fψ x ξ) (dψ - Pψ) = 0 := by
        have hneg : (fun x ξ ↦ Pψ x ξ - Fψ x ξ) = -(fun x ξ ↦ Fψ x ξ - Pψ x ξ) := by
          ext x ξ; simp
        rw [hneg, jointInner_neg_left, hP_orth, neg_zero]
      nth_rw 1 [← hsub]
      rw [jointInner_sub_left (ψ₁ := fun x ξ ↦ dψ x ξ - Fψ x ξ)
        (ψ₂ := fun x ξ ↦ Pψ x ξ - Fψ x ξ) hπ (hdψ_L2.sub hF) (hPψ_L2.sub hF)
        (hdψ_L2.sub hPψ_L2), horth, hP', sub_zero]
    have hnorm0 : jointNorm π (dψ - Pψ) = 0 := by
      rw [jointNorm_def, hsum, Complex.zero_re, Real.sqrt_zero]
    have hae0 := (jointNorm_eq_zero_iff_ae hπ (hdψ_L2.sub hPψ_L2)).mp hnorm0
    exact hae0.mono fun p hp ↦ sub_eq_zero.mp hp
  · have hη_L2 := memJointL2_of_mem_tangentSpace hπ hX hW hη
    have heq_in : jointInner π dψ η = jointInner π Pψ η := by
      rw [jointInner_eq_integral_jointMeasure hπ, jointInner_eq_integral_jointMeasure hπ]
      refine integral_congr_ae (hae.mono fun p hp ↦ ?_)
      dsimp only
      exact congrArg (· * star (η p.1 p.2)) hp
    change jointInner π (dψ - Fψ) η = 0
    rw [jointInner_sub_left hπ hdψ_L2 hF hη_L2, heq_in,
      ← jointInner_sub_left hπ hPψ_L2 hF hη_L2]
    have hneg : Pψ - Fψ = -(fun x ξ ↦ Fψ x ξ - Pψ x ξ) := by ext x ξ; simp
    rw [hneg, jointInner_neg_left, jointInner_sub_tangentProj_eq_zero hπ hX hW hF hη, neg_zero]

/-- Specialization of `tangentEval_ae_eq_tangentProj_iff_galerkin` to
`schrodingerRHS ε V (lowRankEval X S W)`. -/
theorem schrodinger_dlr_eq_tangentProj_iff_ae {ε : ℝ}
    {V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {S dS : Matrix (Fin r) (Fin r) ℂ}
    {dX : Fin r → EuclideanSpace ℝ (Fin m) → ℂ} {dW : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
    (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X) (hW : IsRandomOrthonormal π W)
    (hS : IsUnit S) (hF : MemJointL2 π (schrodingerRHS ε V (lowRankEval X S W)))
    (hd : IsOrthogonalGauge π X W dX dW) :
    (∀ η ∈ tangentSpace π X S W, jointInner π (fun x ξ ↦
        tangentEval X S W dX dS dW x ξ - schrodingerRHS ε V (lowRankEval X S W) x ξ) η = 0) ↔
      Function.uncurry (tangentEval X S W dX dS dW) =ᵐ[jointMeasure π]
        Function.uncurry (tangentProj π X W (schrodingerRHS ε V (lowRankEval X S W))) :=
  tangentEval_ae_eq_tangentProj_iff_galerkin hπ hX hW hS hF hd

/-- Classical pointwise projection-form equivalence for continuous data and strictly positive
probability density `π`. -/
theorem schrodinger_dlr_eq_tangentProj_iff_pointwise {ε : ℝ}
    {V : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    {S dS : Matrix (Fin r) (Fin r) ℂ}
    {dX : Fin r → EuclideanSpace ℝ (Fin m) → ℂ} {dW : Fin r → EuclideanSpace ℝ (Fin n) → ℂ}
    (hπ : IsProbDensity π) (hX : IsSpatialOrthonormal X) (hW : IsRandomOrthonormal π W)
    (hS : IsUnit S) (hF : MemJointL2 π (schrodingerRHS ε V (lowRankEval X S W)))
    (hd : IsOrthogonalGauge π X W dX dW) (hπ_pos : ∀ ξ, 0 < π ξ)
    (hX_cont : ∀ i, Continuous (X i)) (hW_cont : ∀ j, Continuous (W j))
    (hdX_cont : ∀ i, Continuous (dX i)) (hdW_cont : ∀ j, Continuous (dW j))
    (hFX_cont : ∀ i, Continuous (partialInnerX (schrodingerRHS ε V (lowRankEval X S W)) (X i)))
    (hFW_cont : ∀ j, Continuous
      (partialInnerXi π (schrodingerRHS ε V (lowRankEval X S W)) (W j))) :
    (∀ η ∈ tangentSpace π X S W, jointInner π (fun x ξ ↦
        tangentEval X S W dX dS dW x ξ - schrodingerRHS ε V (lowRankEval X S W) x ξ) η = 0) ↔
      tangentEval X S W dX dS dW = tangentProj π X W (schrodingerRHS ε V (lowRankEval X S W)) := by
  rw [schrodinger_dlr_galerkin_iff_pointwise hπ hX hW hS hF hd hπ_pos hX_cont hW_cont hdX_cont
    hdW_cont hFX_cont hFW_cont]
  refine ⟨fun ⟨hdS, hdW, hdX⟩ ↦ tangentEval_eq_tangentProj_of_factor_eqs hπ hX hW hF hdS hdW hdX,
    fun heq ↦ ?_⟩
  have hae : Function.uncurry (tangentEval X S W dX dS dW) =ᵐ[jointMeasure π]
      Function.uncurry (tangentProj π X W (schrodingerRHS ε V (lowRankEval X S W))) :=
    Filter.Eventually.of_forall fun p ↦ congrArg (fun f ↦ f p.1 p.2) heq
  have hgal := (schrodinger_dlr_eq_tangentProj_iff_ae hπ hX hW hS hF hd).mpr hae
  exact (schrodinger_dlr_galerkin_iff_pointwise hπ hX hW hS hF hd hπ_pos hX_cont hW_cont hdX_cont
    hdW_cont hFX_cont hFW_cont).mp hgal

end ProjectorProperties

end Papers.arxiv_2602_06808
