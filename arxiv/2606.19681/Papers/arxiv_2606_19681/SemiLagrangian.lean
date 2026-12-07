module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, "A Moment-Based Eulerian
   Method for Variance-Based Finite-Time Lyapunov Exponent Computation in Stochastic Flows",
   arXiv:2606.19681v1, https://arxiv.org/abs/2606.19681. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SemiLagrangian.Interpolation
public import Papers.arxiv_2606_19681.DetFlow

import Mathlib.Analysis.Matrix.Order

/-!
# Semi-Lagrangian Componentwise and Finite-Stencil Covariance Transport

Formalization of Sections 4.1–4.2 of Shingyu Leung's preprint *A Moment-Based Eulerian Method for
Variance-Based Finite-Time Lyapunov Exponent Computation in Stochastic Flows*
(`arXiv:2606.19681v1`),
covering componentwise and finite-stencil semi-Lagrangian covariance transport, symmetry and
positive-semidefiniteness preservation under linear monotone interpolation, and positive
semidefiniteness violation under centered 4-point cubic Lagrange interpolation.

## Main declarations

- **Componentwise & finite-stencil interpolation**:
  `Papers.arxiv_2606_19681.entrywiseGridInterp`,
  `Papers.arxiv_2606_19681.isSymm_entrywiseGridInterp`,
  `Papers.arxiv_2606_19681.isHermitian_entrywiseGridInterp`,
  `Papers.arxiv_2606_19681.posSemidef_entrywiseGridInterp_of_isLinear_isMonotone`,
  `Papers.arxiv_2606_19681.posSemidef_entrywiseLinearGridInterp`,
  `Papers.arxiv_2606_19681.stencilMatrixInterp`,
  `Papers.arxiv_2606_19681.isSymm_stencilMatrixInterp`,
  `Papers.arxiv_2606_19681.posSemidef_stencilMatrixInterp`,
  `Papers.arxiv_2606_19681.entrywiseLinearGridInterp_eq_stencilMatrixInterp`.
- **1D & `d`-dimensional semi-Lagrangian transport & cubic PSD violation**:
  `Papers.arxiv_2606_19681.semiLagTransportStep1D`,
  `Papers.arxiv_2606_19681.semiLagTransportStep1D_self`,
  `Papers.arxiv_2606_19681.isSymm_semiLagTransportStep1D`,
  `Papers.arxiv_2606_19681.posSemidef_semiLagTransportStep1D_linear`,
  `Papers.arxiv_2606_19681.cartesianGridNode`,
  `Papers.arxiv_2606_19681.entrywiseCartesianGridInterp`,
  `Papers.arxiv_2606_19681.multilinearCartesianInterp`,
  `Papers.arxiv_2606_19681.posSemidef_entrywiseMultilinearCartesianInterp`,
  `Papers.arxiv_2606_19681.semiLagTransportStep`,
  `Papers.arxiv_2606_19681.semiLagTransportStep_self`,
  `Papers.arxiv_2606_19681.isSymm_semiLagTransportStep`,
  `Papers.arxiv_2606_19681.posSemidef_semiLagTransportStep_multilinear`,
  `Papers.arxiv_2606_19681.cubicPSDViolationField`,
  `Papers.arxiv_2606_19681.posSemidef_cubicPSDViolationField`,
  `Papers.arxiv_2606_19681.not_posSemidef_entrywiseCubicGridInterp`,
  `Papers.arxiv_2606_19681.not_posSemidef_entrywiseCartesianCubicInterp`.

## Source correspondence

- `moment_based_eulerian_vftle.tex`, Sections 4.1–4.2 (Eq. (4.1), lines 594–610).
-/

public section

open Filter Function Matrix Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2606_19681

/-! ### Semi-Lagrangian Componentwise and Finite-Stencil Transport -/

section SemiLagrangianTransport

variable {d : ℕ}

/-- Componentwise application of a 1D scalar grid interpolator `I : (ℤ → ℝ) → ℝ → ℝ` to a matrix
grid field `Q : ℤ → Matrix (Fin d) (Fin d) ℝ` at query location `y : ℝ`. -/
@[expose] def entrywiseGridInterp (I : (ℤ → ℝ) → ℝ → ℝ)
    (Q : ℤ → Matrix (Fin d) (Fin d) ℝ) (y : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ I (fun k ↦ Q k i j) y

/-- Unfolded definition of `Papers.arxiv_2606_19681.entrywiseGridInterp`. -/
theorem entrywiseGridInterp_def (I : (ℤ → ℝ) → ℝ → ℝ)
    (Q : ℤ → Matrix (Fin d) (Fin d) ℝ) (y : ℝ) :
    entrywiseGridInterp I Q y = Matrix.of fun i j ↦ I (fun k ↦ Q k i j) y := rfl

/-- Entrywise evaluation of `Papers.arxiv_2606_19681.entrywiseGridInterp`. -/
@[simp, grind =]
theorem entrywiseGridInterp_apply (I : (ℤ → ℝ) → ℝ → ℝ)
    (Q : ℤ → Matrix (Fin d) (Fin d) ℝ) (y : ℝ) (i j : Fin d) :
    entrywiseGridInterp I Q y i j = I (fun k ↦ Q k i j) y := rfl

/-- Componentwise grid interpolation preserves matrix symmetry for every scalar interpolator `I`. -/
theorem isSymm_entrywiseGridInterp (I : (ℤ → ℝ) → ℝ → ℝ)
    {Q : ℤ → Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ k : ℤ, (Q k).IsSymm) (y : ℝ) :
    (entrywiseGridInterp I Q y).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, entrywiseGridInterp_apply]
  have hfn : (fun k : ℤ ↦ Q k j i) = fun k : ℤ ↦ Q k i j :=
    funext fun k ↦ (hQ k).apply i j
  rw [hfn]

/-- Componentwise grid interpolation preserves Hermitian symmetry over `ℝ`. -/
theorem isHermitian_entrywiseGridInterp (I : (ℤ → ℝ) → ℝ → ℝ)
    {Q : ℤ → Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ k : ℤ, (Q k).IsSymm) (y : ℝ) :
    (entrywiseGridInterp I Q y).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_entrywiseGridInterp I hQ y)

private lemma isLinearGridInterpolator_zero {I : (ℤ → ℝ) → ℝ → ℝ}
    (hlin : NumericalAnalysis.IsLinearGridInterpolator I) (y : ℝ) : I 0 y = 0 := by
  have h0 : (0 : ℤ → ℝ) = (0 : ℝ) • (0 : ℤ → ℝ) + (0 : ℝ) • (0 : ℤ → ℝ) := by simp
  rw [h0, hlin 0 0 0 0 y]
  ring

private lemma isLinearGridInterpolator_finset_sum {ι : Type*} (s : Finset ι)
    {I : (ℤ → ℝ) → ℝ → ℝ} (hlin : NumericalAnalysis.IsLinearGridInterpolator I)
    (c : ι → ℝ) (f : ι → ℤ → ℝ) (y : ℝ) :
    ∑ p ∈ s, c p * I (f p) y = I (fun k ↦ ∑ p ∈ s, c p * f p k) y := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (isLinearGridInterpolator_zero hlin y).symm
  | @insert a s has ih =>
    rw [Finset.sum_insert has, ih]
    have hsum : (fun k ↦ ∑ p ∈ insert a s, c p * f p k) =
        c a • f a + (1 : ℝ) • (fun k ↦ ∑ p ∈ s, c p * f p k) := by
      ext k
      simp [Finset.sum_insert has]
    rw [hsum, hlin (c a) 1 (f a) _ y, one_mul]

/-- Any linear, monotone scalar grid interpolator `I` preserves positive semidefiniteness under
componentwise interpolation `Papers.arxiv_2606_19681.entrywiseGridInterp`. -/
theorem posSemidef_entrywiseGridInterp_of_isLinear_isMonotone {I : (ℤ → ℝ) → ℝ → ℝ}
    (hlin : NumericalAnalysis.IsLinearGridInterpolator I)
    (hmono : NumericalAnalysis.IsMonotoneGridInterpolator I)
    {Q : ℤ → Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ k : ℤ, (Q k).PosSemidef) (y : ℝ) :
    (entrywiseGridInterp I Q y).PosSemidef := by
  have hsym : (entrywiseGridInterp I Q y).IsHermitian :=
    isHermitian_entrywiseGridInterp I
      (fun k ↦ Matrix.isHermitian_iff_isSymm.mp (hQ k).isHermitian) y
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun x ↦ ?_
  have hquad : star x ⬝ᵥ (entrywiseGridInterp I Q y *ᵥ x) =
      ∑ p : Fin d × Fin d, (x p.1 * x p.2) * I (fun k ↦ Q k p.1 p.2) y := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, entrywiseGridInterp_apply,
      Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [hquad, isLinearGridInterpolator_finset_sum Finset.univ hlin]
  have h0 : (0 : ℤ → ℝ) ≤ fun k ↦ ∑ p : Fin d × Fin d, (x p.1 * x p.2) * Q k p.1 p.2 := by
    intro k
    have hqk : ∑ p : Fin d × Fin d, (x p.1 * x p.2) * Q k p.1 p.2 =
        star x ⬝ᵥ (Q k *ᵥ x) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    simp only [Pi.zero_apply]
    rw [hqk]
    exact (hQ k).dotProduct_mulVec_nonneg x
  simpa only [isLinearGridInterpolator_zero hlin y] using hmono h0 y

/-- Piecewise linear componentwise interpolation `NumericalAnalysis.linearGridInterp dx` preserves
positive semidefiniteness for every grid spacing `dx : ℝ` and query point `y : ℝ`. -/
theorem posSemidef_entrywiseLinearGridInterp (dx : ℝ)
    {Q : ℤ → Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ k : ℤ, (Q k).PosSemidef) (y : ℝ) :
    (entrywiseGridInterp (NumericalAnalysis.linearGridInterp dx) Q y).PosSemidef :=
  posSemidef_entrywiseGridInterp_of_isLinear_isMonotone
    (NumericalAnalysis.isLinearGridInterpolator_linearGridInterp dx)
    (NumericalAnalysis.isMonotoneGridInterpolator_linearGridInterp dx) hQ y

/-- Finite-stencil matrix interpolation `∑ k ∈ s, w k • Q k` over an arbitrary finite stencil
`s : Finset ι`, scalar weights `w : ι → ℝ`, and matrix values `Q : ι → Matrix (Fin d) (Fin d) ℝ`. -/
@[expose] def stencilMatrixInterp {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (Q : ι → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ k ∈ s, w k • Q k

/-- Unfolded definition of `Papers.arxiv_2606_19681.stencilMatrixInterp`. -/
theorem stencilMatrixInterp_def {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (Q : ι → Matrix (Fin d) (Fin d) ℝ) :
    stencilMatrixInterp s w Q = ∑ k ∈ s, w k • Q k := rfl

/-- Entrywise evaluation of `Papers.arxiv_2606_19681.stencilMatrixInterp`. -/
@[simp, grind =]
theorem stencilMatrixInterp_apply {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (Q : ι → Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    stencilMatrixInterp s w Q i j = ∑ k ∈ s, w k * Q k i j := by
  simp [stencilMatrixInterp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

/-- Finite-stencil matrix interpolation preserves symmetry whenever every stencil node is
symmetric. -/
theorem isSymm_stencilMatrixInterp {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    {Q : ι → Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ k ∈ s, (Q k).IsSymm) :
    (stencilMatrixInterp s w Q).IsSymm := by
  rw [stencilMatrixInterp_def, Matrix.IsSymm, Matrix.transpose_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Matrix.transpose_smul, (hQ k hk).eq]

/-- Finite-stencil matrix interpolation with nonnegative weights preserves positive semidefiniteness
whenever every stencil node is positive semidefinite. -/
theorem posSemidef_stencilMatrixInterp {ι : Type*} (s : Finset ι) {w : ι → ℝ}
    (hw : ∀ k ∈ s, 0 ≤ w k) {Q : ι → Matrix (Fin d) (Fin d) ℝ}
    (hQ : ∀ k ∈ s, (Q k).PosSemidef) :
    (stencilMatrixInterp s w Q).PosSemidef :=
  Matrix.posSemidef_sum s fun k hk ↦ (hQ k hk).smul (hw k hk)

/-- Piecewise linear componentwise interpolation agrees with the two-point finite stencil
`stencilMatrixInterp Finset.univ` on `{i, i + 1}` with convex weights `1 - θ` and `θ`. -/
theorem entrywiseLinearGridInterp_eq_stencilMatrixInterp (dx : ℝ)
    (Q : ℤ → Matrix (Fin d) (Fin d) ℝ) (y : ℝ) :
    entrywiseGridInterp (NumericalAnalysis.linearGridInterp dx) Q y =
      stencilMatrixInterp (Finset.univ : Finset (Fin 2))
        (fun k ↦ if k = 0 then 1 - NumericalAnalysis.gridLocalCoord dx y
          else NumericalAnalysis.gridLocalCoord dx y)
        (fun k ↦ if k = 0 then Q (NumericalAnalysis.gridCellIndex dx y)
          else Q (NumericalAnalysis.gridCellIndex dx y + 1)) := by
  ext i j
  rw [entrywiseGridInterp_apply, NumericalAnalysis.linearGridInterp_apply,
    stencilMatrixInterp_apply, Fin.sum_univ_two]
  simp

/-- One-dimensional semi-Lagrangian transport step updating the covariance tensor at uniform grid
node `x_i = i * dx` from `t₀` to `t₁` by interpolating `Q` at the backward departure point
`Papers.arxiv_2606_19681.backwardLabel u a b t₀ t₁ x_i`. -/
@[expose] noncomputable def semiLagTransportStep1D (I : (ℤ → ℝ) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
    (a b t₀ t₁ dx : ℝ) (Q : ℤ → Matrix (Fin d) (Fin d) ℝ) (i : ℤ) :
    Matrix (Fin d) (Fin d) ℝ :=
  entrywiseGridInterp I Q
    ((backwardLabel u a b t₀ t₁
      (WithLp.toLp 2 (fun _ : Fin 1 ↦ NumericalAnalysis.uniformGridNode dx i))) 0)

/-- Unfolded definition of `Papers.arxiv_2606_19681.semiLagTransportStep1D`. -/
theorem semiLagTransportStep1D_def (I : (ℤ → ℝ) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
    (a b t₀ t₁ dx : ℝ) (Q : ℤ → Matrix (Fin d) (Fin d) ℝ) (i : ℤ) :
    semiLagTransportStep1D I u a b t₀ t₁ dx Q i =
      entrywiseGridInterp I Q
        ((backwardLabel u a b t₀ t₁
          (WithLp.toLp 2 (fun _ : Fin 1 ↦ NumericalAnalysis.uniformGridNode dx i))) 0) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2606_19681.semiLagTransportStep1D`. -/
@[simp, grind =]
theorem semiLagTransportStep1D_apply (I : (ℤ → ℝ) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
    (a b t₀ t₁ dx : ℝ) (Q : ℤ → Matrix (Fin d) (Fin d) ℝ) (i : ℤ) (r c : Fin d) :
    semiLagTransportStep1D I u a b t₀ t₁ dx Q i r c =
      I (fun k ↦ Q k r c)
        ((backwardLabel u a b t₀ t₁
          (WithLp.toLp 2 (fun _ : Fin 1 ↦ NumericalAnalysis.uniformGridNode dx i))) 0) := rfl

/-- Zero-step consistency of `semiLagTransportStep1D`: for `t₀ ∈ [a, b]` and any nodal
interpolator `I`, transporting from `t₀` to `t₀` recovers `Q i` identically. -/
theorem semiLagTransportStep1D_self {I : (ℤ → ℝ) → ℝ → ℝ} {dx : ℝ}
    (hI : NumericalAnalysis.IsNodalGridInterpolator dx I)
    (u : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b) (Q : ℤ → Matrix (Fin d) (Fin d) ℝ) (i : ℤ) :
    semiLagTransportStep1D I u a b t₀ t₀ dx Q i = Q i := by
  ext r c
  rw [semiLagTransportStep1D_apply, backwardLabel_init u ht₀]
  exact hI (fun k ↦ Q k r c) i

/-- Symmetry preservation of `Papers.arxiv_2606_19681.semiLagTransportStep1D`. -/
theorem isSymm_semiLagTransportStep1D (I : (ℤ → ℝ) → ℝ → ℝ)
    (u : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
    (a b t₀ t₁ dx : ℝ) {Q : ℤ → Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ k : ℤ, (Q k).IsSymm)
    (i : ℤ) :
    (semiLagTransportStep1D I u a b t₀ t₁ dx Q i).IsSymm :=
  isSymm_entrywiseGridInterp I hQ _

/-- Positive semidefiniteness preservation of `Papers.arxiv_2606_19681.semiLagTransportStep1D`
under piecewise linear interpolation `NumericalAnalysis.linearGridInterp dx`. -/
theorem posSemidef_semiLagTransportStep1D_linear
    (u : EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
    (a b t₀ t₁ dx : ℝ) {Q : ℤ → Matrix (Fin d) (Fin d) ℝ}
    (hQ : ∀ k : ℤ, (Q k).PosSemidef) (i : ℤ) :
    (semiLagTransportStep1D (NumericalAnalysis.linearGridInterp dx)
      u a b t₀ t₁ dx Q i).PosSemidef :=
  posSemidef_entrywiseLinearGridInterp dx hQ _

/-- Explicit `2 × 2` symmetric PSD grid field (`0` at nodes `0, 1` and `1` elsewhere) showing that
componentwise 4-point cubic interpolation violates positive semidefiniteness. -/
def cubicPSDViolationField : ℤ → Matrix (Fin 2) (Fin 2) ℝ :=
  fun k ↦ if k = 0 ∨ k = 1 then 0 else 1

/-- Unfolded definition of `Papers.arxiv_2606_19681.cubicPSDViolationField`. -/
theorem cubicPSDViolationField_def (k : ℤ) :
    cubicPSDViolationField k = if k = 0 ∨ k = 1 then 0 else 1 := by rfl

/-- Every matrix in `Papers.arxiv_2606_19681.cubicPSDViolationField` is positive semidefinite. -/
theorem posSemidef_cubicPSDViolationField (k : ℤ) :
    (cubicPSDViolationField k).PosSemidef := by
  by_cases hk : k = 0 ∨ k = 1
  · simp [cubicPSDViolationField, hk, Matrix.PosSemidef.zero]
  · simp [cubicPSDViolationField, hk, Matrix.PosSemidef.one]

/-- **Sharpness counterexample**: for every `dx > 0`, componentwise centered 4-point cubic
Lagrange interpolation `NumericalAnalysis.cubicGridInterp dx` does **not** preserve positive
semidefiniteness; on `Papers.arxiv_2606_19681.cubicPSDViolationField`, evaluating at `dx / 2`
gives diagonal entry `-1 / 8 < 0`. -/
theorem not_posSemidef_entrywiseCubicGridInterp {dx : ℝ} (hdx : 0 < dx) :
    ∃ Q : ℤ → Matrix (Fin 2) (Fin 2) ℝ,
      (∀ k : ℤ, (Q k).PosSemidef) ∧
      ¬ (entrywiseGridInterp (NumericalAnalysis.cubicGridInterp dx) Q (dx / 2)).PosSemidef := by
  refine ⟨cubicPSDViolationField, posSemidef_cubicPSDViolationField, fun hpsd ↦ ?_⟩
  have hdiag : 0 ≤ entrywiseGridInterp (NumericalAnalysis.cubicGridInterp dx)
      cubicPSDViolationField (dx / 2) 0 0 := hpsd.diag_nonneg
  have hcell : NumericalAnalysis.gridCellIndex dx (dx / 2) = 0 := by
    rw [NumericalAnalysis.gridCellIndex_apply, div_div_cancel_left₀ hdx.ne', Int.floor_eq_iff]
    norm_num
  have hcoord : NumericalAnalysis.gridLocalCoord dx (dx / 2) = 1 / 2 := by
    rw [NumericalAnalysis.gridLocalCoord_apply, hcell, div_div_cancel_left₀ hdx.ne']
    norm_num
  rw [entrywiseGridInterp_apply, NumericalAnalysis.cubicGridInterp_apply, hcell, hcoord,
    NumericalAnalysis.cubicLagrangeWeightNeg1_apply, NumericalAnalysis.cubicLagrangeWeight0_apply,
    NumericalAnalysis.cubicLagrangeWeight1_apply, NumericalAnalysis.cubicLagrangeWeight2_apply]
    at hdiag
  simp only [cubicPSDViolationField] at hdiag
  norm_num at hdiag

end SemiLagrangianTransport

/-! ### d-Dimensional Cartesian Grid Semi-Lagrangian Transport -/

section CartesianSemiLagrangian

variable {d : ℕ}

/-- Spatial node `x_i` on a `d`-dimensional Cartesian grid `(Fin d → ℤ)` with axis spacings
`dx : Fin d → ℝ`, defined coordinatewise by `x_i(r) = (i r : ℝ) * dx r`. -/
@[expose] def cartesianGridNode (dx : Fin d → ℝ) (i : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun r : Fin d ↦ NumericalAnalysis.uniformGridNode (dx r) (i r)

/-- Unfolded definition of `Papers.arxiv_2606_19681.cartesianGridNode`. -/
theorem cartesianGridNode_def (dx : Fin d → ℝ) (i : Fin d → ℤ) :
    cartesianGridNode dx i =
      WithLp.toLp 2 fun r : Fin d ↦ NumericalAnalysis.uniformGridNode (dx r) (i r) := rfl

/-- Coordinatewise evaluation of `Papers.arxiv_2606_19681.cartesianGridNode`. -/
@[simp, grind =]
theorem cartesianGridNode_apply (dx : Fin d → ℝ) (i : Fin d → ℤ) (r : Fin d) :
    cartesianGridNode dx i r = (i r : ℝ) * dx r := rfl

/-- Componentwise application of a `d`-dimensional scalar grid interpolator
`I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ` to a matrix grid field
`Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ` at query location `y : EuclideanSpace ℝ (Fin d)`. -/
@[expose] def entrywiseCartesianGridInterp
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun r c ↦ I (fun k ↦ Q k r c) y

/-- Unfolded definition of `Papers.arxiv_2606_19681.entrywiseCartesianGridInterp`. -/
theorem entrywiseCartesianGridInterp_def
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    entrywiseCartesianGridInterp I Q y = Matrix.of fun r c ↦ I (fun k ↦ Q k r c) y := rfl

/-- Entrywise evaluation of `Papers.arxiv_2606_19681.entrywiseCartesianGridInterp`. -/
@[simp, grind =]
theorem entrywiseCartesianGridInterp_apply
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) (r c : Fin d) :
    entrywiseCartesianGridInterp I Q y r c = I (fun k ↦ Q k r c) y := rfl

/-- Nodality predicate for a `d`-dimensional scalar grid interpolator `I` with spacings `dx`. -/
def IsNodalCartesianInterp (dx : Fin d → ℝ)
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (f : (Fin d → ℤ) → ℝ) (i : Fin d → ℤ), I f (cartesianGridNode dx i) = f i

/-- Unfolded definition of `Papers.arxiv_2606_19681.IsNodalCartesianInterp`. -/
theorem isNodalCartesianInterp_def (dx : Fin d → ℝ)
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsNodalCartesianInterp dx I =
      (∀ (f : (Fin d → ℤ) → ℝ) (i : Fin d → ℤ), I f (cartesianGridNode dx i) = f i) := by rfl

/-- Characterization of `Papers.arxiv_2606_19681.IsNodalCartesianInterp`. -/
theorem isNodalCartesianInterp_iff (dx : Fin d → ℝ)
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsNodalCartesianInterp dx I ↔
      ∀ (f : (Fin d → ℤ) → ℝ) (i : Fin d → ℤ), I f (cartesianGridNode dx i) = f i := by
  exact Iff.rfl

/-- Linearity predicate for a `d`-dimensional scalar grid interpolator `I`. -/
def IsLinearCartesianInterp
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ (a b : ℝ) (f g : (Fin d → ℤ) → ℝ) (y : EuclideanSpace ℝ (Fin d)),
    I (a • f + b • g) y = a * I f y + b * I g y

/-- Unfolded definition of `Papers.arxiv_2606_19681.IsLinearCartesianInterp`. -/
theorem isLinearCartesianInterp_def
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLinearCartesianInterp I =
      (∀ (a b : ℝ) (f g : (Fin d → ℤ) → ℝ) (y : EuclideanSpace ℝ (Fin d)),
        I (a • f + b • g) y = a * I f y + b * I g y) := by rfl

/-- Characterization of `Papers.arxiv_2606_19681.IsLinearCartesianInterp`. -/
theorem isLinearCartesianInterp_iff
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsLinearCartesianInterp I ↔
      ∀ (a b : ℝ) (f g : (Fin d → ℤ) → ℝ) (y : EuclideanSpace ℝ (Fin d)),
        I (a • f + b • g) y = a * I f y + b * I g y := by exact Iff.rfl

/-- Monotonicity predicate for a `d`-dimensional scalar grid interpolator `I`. -/
def IsMonotoneCartesianInterp
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∀ ⦃f g : (Fin d → ℤ) → ℝ⦄, f ≤ g → ∀ y, I f y ≤ I g y

/-- Unfolded definition of `Papers.arxiv_2606_19681.IsMonotoneCartesianInterp`. -/
theorem isMonotoneCartesianInterp_def
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMonotoneCartesianInterp I =
      (∀ ⦃f g : (Fin d → ℤ) → ℝ⦄, f ≤ g → ∀ y, I f y ≤ I g y) := by rfl

/-- Characterization of `Papers.arxiv_2606_19681.IsMonotoneCartesianInterp`. -/
theorem isMonotoneCartesianInterp_iff
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) :
    IsMonotoneCartesianInterp I ↔
      ∀ ⦃f g : (Fin d → ℤ) → ℝ⦄, f ≤ g → ∀ y, I f y ≤ I g y := by exact Iff.rfl

/-- Componentwise Cartesian interpolation preserves matrix symmetry for every interpolator `I`. -/
theorem isSymm_entrywiseCartesianGridInterp
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    {Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ k, (Q k).IsSymm)
    (y : EuclideanSpace ℝ (Fin d)) :
    (entrywiseCartesianGridInterp I Q y).IsSymm := by
  ext r c
  rw [Matrix.transpose_apply, entrywiseCartesianGridInterp_apply,
    entrywiseCartesianGridInterp_apply]
  exact congrArg (fun f ↦ I f y) (funext fun k ↦ (hQ k).apply r c)

/-- Componentwise Cartesian interpolation preserves Hermitian symmetry over `ℝ`. -/
theorem isHermitian_entrywiseCartesianGridInterp
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    {Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ k, (Q k).IsSymm)
    (y : EuclideanSpace ℝ (Fin d)) :
    (entrywiseCartesianGridInterp I Q y).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_entrywiseCartesianGridInterp I hQ y)

private lemma isLinearCartesianInterp_zero
    {I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlin : IsLinearCartesianInterp I) (y : EuclideanSpace ℝ (Fin d)) : I 0 y = 0 := by
  have h := hlin 0 0 0 0 y
  simpa using h

private lemma isLinearCartesianInterp_finset_sum {ι : Type*} (s : Finset ι)
    {I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlin : IsLinearCartesianInterp I)
    (c : ι → ℝ) (f : ι → (Fin d → ℤ) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ∑ p ∈ s, c p * I (f p) y = I (fun k ↦ ∑ p ∈ s, c p * f p k) y := by
  classical
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty]
      exact (isLinearCartesianInterp_zero hlin y).symm
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ih]
      have hsum : (fun k ↦ ∑ p ∈ insert a s, c p * f p k) =
          (c a) • f a + (1 : ℝ) • fun k ↦ ∑ p ∈ s, c p * f p k := by
        ext k
        simp [Finset.sum_insert ha]
      rw [hsum, hlin, one_mul]

/-- Any linear, monotone `d`-dimensional scalar grid interpolator `I` preserves positive
semidefiniteness under `Papers.arxiv_2606_19681.entrywiseCartesianGridInterp`. -/
theorem posSemidef_entrywiseCartesianGridInterp_of_isLinear_isMonotone
    {I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hlin : IsLinearCartesianInterp I) (hmono : IsMonotoneCartesianInterp I)
    {Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ k, (Q k).PosSemidef)
    (y : EuclideanSpace ℝ (Fin d)) :
    (entrywiseCartesianGridInterp I Q y).PosSemidef := by
  have hsym : (entrywiseCartesianGridInterp I Q y).IsHermitian :=
    isHermitian_entrywiseCartesianGridInterp I
      (fun k ↦ Matrix.isHermitian_iff_isSymm.mp (hQ k).isHermitian) y
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hsym fun x ↦ ?_
  have hquad : star x ⬝ᵥ (entrywiseCartesianGridInterp I Q y *ᵥ x) =
      ∑ p : Fin d × Fin d, (x p.1 * x p.2) * I (fun k ↦ Q k p.1 p.2) y := by
    simp only [star_trivial, dotProduct, Matrix.mulVec, entrywiseCartesianGridInterp_apply,
      Finset.mul_sum]
    rw [← Fintype.sum_prod_type']
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    ring
  rw [hquad, isLinearCartesianInterp_finset_sum Finset.univ hlin]
  have h0 : (0 : (Fin d → ℤ) → ℝ) ≤
      fun k ↦ ∑ p : Fin d × Fin d, (x p.1 * x p.2) * Q k p.1 p.2 := by
    intro k
    have hqk : ∑ p : Fin d × Fin d, (x p.1 * x p.2) * Q k p.1 p.2 =
        star x ⬝ᵥ (Q k *ᵥ x) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    simp only [Pi.zero_apply]
    rw [hqk]
    exact (hQ k).dotProduct_mulVec_nonneg x
  simpa only [isLinearCartesianInterp_zero hlin y] using hmono h0 y

/-- Multilinear (`ℚ₁`) corner weight on the `d`-dimensional Cartesian grid cell containing `y`,
for corner selector `α : Fin d → Fin 2`. -/
@[expose] noncomputable def multilinearGridWeight (dx : Fin d → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (α : Fin d → Fin 2) : ℝ :=
  ∏ r : Fin d,
    if α r = 0 then 1 - NumericalAnalysis.gridLocalCoord (dx r) (y r)
    else NumericalAnalysis.gridLocalCoord (dx r) (y r)

/-- Multilinear (`ℚ₁`) corner grid index `k(α)_r = ⌊y_r / dx_r⌋ + α_r` on `Fin d → ℤ`. -/
@[expose] noncomputable def multilinearGridCorner (dx : Fin d → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (α : Fin d → Fin 2) : Fin d → ℤ :=
  fun r ↦ NumericalAnalysis.gridCellIndex (dx r) (y r) + if α r = 0 then 0 else 1

/-- Every multilinear (`ℚ₁`) corner weight is nonnegative. -/
theorem multilinearGridWeight_nonneg (dx : Fin d → ℝ) (y : EuclideanSpace ℝ (Fin d))
    (α : Fin d → Fin 2) : 0 ≤ multilinearGridWeight dx y α := by
  refine Finset.prod_nonneg fun r _ ↦ ?_
  have hmem := NumericalAnalysis.gridLocalCoord_mem_Ico (dx r) (y r)
  by_cases hα : α r = 0
  · simp only [hα, ↓reduceIte]; linarith [hmem.2]
  · simp only [hα, ↓reduceIte]; exact hmem.1

/-- The `2^d` multilinear (`ℚ₁`) corner weights sum to `1`. -/
theorem sum_multilinearGridWeight_eq_one (dx : Fin d → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ∑ α : Fin d → Fin 2, multilinearGridWeight dx y α = 1 := by
  have h := (Fintype.prod_sum (fun (r : Fin d) (b : Fin 2) ↦
    if b = 0 then 1 - NumericalAnalysis.gridLocalCoord (dx r) (y r)
    else NumericalAnalysis.gridLocalCoord (dx r) (y r))).symm
  rw [show (∑ α : Fin d → Fin 2, multilinearGridWeight dx y α) =
      ∑ α : Fin d → Fin 2, ∏ r : Fin d,
        (if α r = 0 then 1 - NumericalAnalysis.gridLocalCoord (dx r) (y r)
        else NumericalAnalysis.gridLocalCoord (dx r) (y r)) from rfl, h]
  refine Finset.prod_eq_one fun r _ ↦ ?_
  rw [Fin.sum_univ_two]
  simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
  ring

/-- `d`-dimensional tensor-product multilinear (`ℚ₁`) scalar grid interpolator on `Fin d → ℤ`. -/
@[expose] noncomputable def multilinearCartesianInterp (dx : Fin d → ℝ) (f : (Fin d → ℤ) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ α : Fin d → Fin 2, multilinearGridWeight dx y α * f (multilinearGridCorner dx y α)

/-- Unfolded definition of `Papers.arxiv_2606_19681.multilinearCartesianInterp`. -/
theorem multilinearCartesianInterp_def (dx : Fin d → ℝ) (f : (Fin d → ℤ) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    multilinearCartesianInterp dx f y =
      ∑ α : Fin d → Fin 2, multilinearGridWeight dx y α * f (multilinearGridCorner dx y α) := rfl

/-- `multilinearCartesianInterp` is nodal when every axis spacing `dx r` is nonzero. -/
theorem isNodalCartesianInterp_multilinearCartesianInterp {dx : Fin d → ℝ}
    (hdx : ∀ r, dx r ≠ 0) :
    IsNodalCartesianInterp dx (multilinearCartesianInterp dx) := by
  intro f i
  have hcell : ∀ r : Fin d,
      NumericalAnalysis.gridCellIndex (dx r) (cartesianGridNode dx i r) = i r := by
    intro r
    rw [NumericalAnalysis.gridCellIndex_apply, cartesianGridNode_apply,
      mul_div_cancel_right₀ _ (hdx r), Int.floor_intCast]
  have hcoord : ∀ r : Fin d,
      NumericalAnalysis.gridLocalCoord (dx r) (cartesianGridNode dx i r) = 0 := by
    intro r
    rw [NumericalAnalysis.gridLocalCoord_apply, hcell r, cartesianGridNode_apply,
      mul_div_cancel_right₀ _ (hdx r), sub_self]
  have hweight : ∀ α : Fin d → Fin 2,
      multilinearGridWeight dx (cartesianGridNode dx i) α = if α = 0 then 1 else 0 := by
    intro α
    by_cases hα : α = 0
    · subst hα
      simp only [↓reduceIte, multilinearGridWeight, Pi.zero_apply]
      exact Finset.prod_eq_one fun r _ ↦ by simp only [hcoord r, sub_zero]
    · simp only [hα, ↓reduceIte, multilinearGridWeight]
      have hne : ∃ r : Fin d, α r ≠ 0 := by
        by_contra h
        push Not at h
        exact hα (funext h)
      obtain ⟨r₀, hr₀⟩ := hne
      exact Finset.prod_eq_zero (Finset.mem_univ r₀) (by simp only [hr₀, ↓reduceIte, hcoord r₀])
  rw [multilinearCartesianInterp_def]
  simp_rw [hweight, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ↓reduceIte]
  congr 1
  ext r
  simp only [multilinearGridCorner, Pi.zero_apply, ↓reduceIte, add_zero, hcell r]

/-- `multilinearCartesianInterp dx` is linear in the grid values. -/
theorem isLinearCartesianInterp_multilinearCartesianInterp (dx : Fin d → ℝ) :
    IsLinearCartesianInterp (multilinearCartesianInterp dx) := by
  intro a b f g y
  simp only [multilinearCartesianInterp_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
    Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun α _ ↦ ?_ <;> ring

/-- `multilinearCartesianInterp dx` is order-monotone in the grid values. -/
theorem isMonotoneCartesianInterp_multilinearCartesianInterp (dx : Fin d → ℝ) :
    IsMonotoneCartesianInterp (multilinearCartesianInterp dx) := by
  intro f g hfg y
  refine Finset.sum_le_sum fun α _ ↦ ?_
  exact mul_le_mul_of_nonneg_left (hfg _) (multilinearGridWeight_nonneg dx y α)

/-- Componentwise `multilinearCartesianInterp` coincides with the `2^d`-point finite stencil
`stencilMatrixInterp Finset.univ` over the cell corners. -/
theorem entrywiseMultilinearCartesianInterp_eq_stencilMatrixInterp (dx : Fin d → ℝ)
    (Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    entrywiseCartesianGridInterp (multilinearCartesianInterp dx) Q y =
      stencilMatrixInterp Finset.univ (multilinearGridWeight dx y)
        (fun α ↦ Q (multilinearGridCorner dx y α)) := by
  ext r c
  rw [entrywiseCartesianGridInterp_apply, multilinearCartesianInterp_def, stencilMatrixInterp_apply]

/-- Componentwise multilinear (`ℚ₁`) Cartesian grid interpolation preserves positive
semidefiniteness in every dimension `d`. -/
theorem posSemidef_entrywiseMultilinearCartesianInterp (dx : Fin d → ℝ)
    {Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ k, (Q k).PosSemidef)
    (y : EuclideanSpace ℝ (Fin d)) :
    (entrywiseCartesianGridInterp (multilinearCartesianInterp dx) Q y).PosSemidef := by
  rw [entrywiseMultilinearCartesianInterp_eq_stencilMatrixInterp]
  exact posSemidef_stencilMatrixInterp Finset.univ
    (fun α _ ↦ multilinearGridWeight_nonneg dx y α) (fun α _ ↦ hQ _)

/-- General `d`-dimensional semi-Lagrangian transport step (Section 4.2, eq. `(4.1)`) updating
the covariance tensor at Cartesian grid node `x_i = cartesianGridNode dx i` from `t₀` to `t₁` by
interpolating `Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ` at the backward departure point
`Papers.arxiv_2606_19681.backwardLabel u a b t₀ t₁ x_i`. -/
@[expose] noncomputable def semiLagTransportStep
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b t₀ t₁ : ℝ) (dx : Fin d → ℝ)
    (Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ) (i : Fin d → ℤ) :
    Matrix (Fin d) (Fin d) ℝ :=
  entrywiseCartesianGridInterp I Q (backwardLabel u a b t₀ t₁ (cartesianGridNode dx i))

/-- Unfolded definition of `Papers.arxiv_2606_19681.semiLagTransportStep`. -/
theorem semiLagTransportStep_def
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b t₀ t₁ : ℝ) (dx : Fin d → ℝ)
    (Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ) (i : Fin d → ℤ) :
    semiLagTransportStep I u a b t₀ t₁ dx Q i =
      entrywiseCartesianGridInterp I Q (backwardLabel u a b t₀ t₁ (cartesianGridNode dx i)) := rfl

/-- Entrywise evaluation of `Papers.arxiv_2606_19681.semiLagTransportStep`. -/
@[simp, grind =]
theorem semiLagTransportStep_apply
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b t₀ t₁ : ℝ) (dx : Fin d → ℝ)
    (Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ) (i : Fin d → ℤ) (r c : Fin d) :
    semiLagTransportStep I u a b t₀ t₁ dx Q i r c =
      I (fun k ↦ Q k r c) (backwardLabel u a b t₀ t₁ (cartesianGridNode dx i)) := rfl

/-- Zero-step consistency of `semiLagTransportStep`: for `t₀ ∈ [a, b]` and any nodal Cartesian
interpolator `I`, transporting from `t₀` to `t₀` recovers `Q i` identically. -/
theorem semiLagTransportStep_self
    {I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ} {dx : Fin d → ℝ}
    (hI : IsNodalCartesianInterp dx I)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    {a b t₀ : ℝ} (ht₀ : t₀ ∈ Icc a b)
    (Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ) (i : Fin d → ℤ) :
    semiLagTransportStep I u a b t₀ t₀ dx Q i = Q i := by
  ext r c
  rw [semiLagTransportStep_apply, backwardLabel_init u ht₀]
  exact hI (fun k ↦ Q k r c) i

/-- Symmetry preservation of `Papers.arxiv_2606_19681.semiLagTransportStep`. -/
theorem isSymm_semiLagTransportStep
    (I : ((Fin d → ℤ) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b t₀ t₁ : ℝ) (dx : Fin d → ℝ)
    {Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ k, (Q k).IsSymm) (i : Fin d → ℤ) :
    (semiLagTransportStep I u a b t₀ t₁ dx Q i).IsSymm :=
  isSymm_entrywiseCartesianGridInterp I hQ _

/-- Positive semidefiniteness preservation of `Papers.arxiv_2606_19681.semiLagTransportStep`
under multilinear (`ℚ₁`) Cartesian interpolation in arbitrary dimension `d`. -/
theorem posSemidef_semiLagTransportStep_multilinear
    (u : EuclideanSpace ℝ (Fin d) → ℝ → EuclideanSpace ℝ (Fin d))
    (a b t₀ t₁ : ℝ) (dx : Fin d → ℝ)
    {Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ} (hQ : ∀ k, (Q k).PosSemidef) (i : Fin d → ℤ) :
    (semiLagTransportStep (multilinearCartesianInterp dx) u a b t₀ t₁ dx Q i).PosSemidef :=
  posSemidef_entrywiseMultilinearCartesianInterp dx hQ _

/-- `d`-dimensional coordinate-0 cubic Lagrange interpolator on `(Fin d → ℤ) → ℝ` (for
`[NeZero d]`), used to show that higher-order componentwise interpolation can violate PSD in any
positive dimension `d`. -/
noncomputable def cubicCoord0CartesianInterp [NeZero d] (dx : Fin d → ℝ)
    (f : (Fin d → ℤ) → ℝ) (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  NumericalAnalysis.cubicGridInterp (dx 0) (fun k ↦ f (fun r ↦ if r = 0 then k else 0)) (y 0)

/-- Unfolded definition of `Papers.arxiv_2606_19681.cubicCoord0CartesianInterp`. -/
theorem cubicCoord0CartesianInterp_def [NeZero d] (dx : Fin d → ℝ)
    (f : (Fin d → ℤ) → ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    cubicCoord0CartesianInterp dx f y =
      NumericalAnalysis.cubicGridInterp (dx 0)
        (fun k ↦ f (fun r ↦ if r = 0 then k else 0)) (y 0) := by rfl

/-- **Multi-dimensional cubic PSD counterexample**: in every positive dimension `d`, for any
positive axis spacings `dx`, componentwise cubic interpolation can map an everywhere-PSD
Cartesian grid field `Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ` to a matrix that fails to be
positive semidefinite. -/
theorem not_posSemidef_entrywiseCartesianCubicInterp [NeZero d] {dx : Fin d → ℝ}
    (hdx : 0 < dx 0) :
    ∃ Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ,
      (∀ k, (Q k).PosSemidef) ∧
      ¬ (entrywiseCartesianGridInterp (cubicCoord0CartesianInterp dx) Q
          (WithLp.toLp 2 fun r ↦ if r = 0 then dx 0 / 2 else 0)).PosSemidef := by
  let Q : (Fin d → ℤ) → Matrix (Fin d) (Fin d) ℝ :=
    fun k ↦ if k 0 = 0 ∨ k 0 = 1 then 0 else 1
  refine ⟨Q, fun k ↦ ?_, fun hpsd ↦ ?_⟩
  · by_cases hk : k 0 = 0 ∨ k 0 = 1
    · simp [Q, hk, Matrix.PosSemidef.zero]
    · simp [Q, hk, Matrix.PosSemidef.one]
  · have hdiag : 0 ≤ entrywiseCartesianGridInterp (cubicCoord0CartesianInterp dx) Q
        (WithLp.toLp 2 fun r ↦ if r = 0 then dx 0 / 2 else 0) 0 0 := hpsd.diag_nonneg
    have hcell : NumericalAnalysis.gridCellIndex (dx 0) (dx 0 / 2) = 0 := by
      rw [NumericalAnalysis.gridCellIndex_apply, div_div_cancel_left₀ hdx.ne', Int.floor_eq_iff]
      norm_num
    have hcoord : NumericalAnalysis.gridLocalCoord (dx 0) (dx 0 / 2) = 1 / 2 := by
      rw [NumericalAnalysis.gridLocalCoord_apply, hcell, div_div_cancel_left₀ hdx.ne']
      norm_num
    rw [entrywiseCartesianGridInterp_apply, cubicCoord0CartesianInterp] at hdiag
    change NumericalAnalysis.cubicGridInterp (dx 0)
      (fun k ↦ Q (fun r ↦ if r = 0 then k else 0) 0 0) (dx 0 / 2) ≥ 0 at hdiag
    rw [NumericalAnalysis.cubicGridInterp_apply, hcell, hcoord,
      NumericalAnalysis.cubicLagrangeWeightNeg1_apply,
      NumericalAnalysis.cubicLagrangeWeight0_apply,
      NumericalAnalysis.cubicLagrangeWeight1_apply,
      NumericalAnalysis.cubicLagrangeWeight2_apply] at hdiag
    simp only [Q, ↓reduceIte] at hdiag
    norm_num at hdiag

end CartesianSemiLagrangian

end Papers.arxiv_2606_19681
