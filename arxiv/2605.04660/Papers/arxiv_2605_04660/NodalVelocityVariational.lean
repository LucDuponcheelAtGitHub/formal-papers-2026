module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoteng Zhang, Xun Wang, Zhijun Shen, Chao
   Yang, "A third-order multi-moment cell-centered Lagrangian scheme for hydrodynamics with an
   accurate 2D nodal solver", arXiv:2605.04660, https://arxiv.org/abs/2605.04660. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_04660.CellEvolutionAndHLLC
public import Papers.arxiv_2605_04660.NodalSolver

/-!
# Variational Characterization of the Augmented Nodal Velocity Field

Formalization of Section 5.2 of Zhang, Wang, Shen, and Yang,
*A third-order multi-moment cell-centered Lagrangian scheme for hydrodynamics with an accurate 2D
nodal solver* (`main.tex`, `arXiv:2605.04660`).

## Main declarations

- **HLLC face velocity & global objectives**: `faceHLLCNormalVel`,
  `faceHLLCNormalVel_eq_hllcAcousticStarVel`, `euclhydGlobalVelObj`, `quadraticEdgeGlobalVelObj`,
  `linearEdgeGlobalVelObj`, `linearEdgeGlobalVelObj_eq_quadraticEdgeGlobalVelObj`,
  `linearEdgeGlobalVelObj_eq_split_inner`.
- **Algebraic splitting, uncoupling & completion of squares**: `simpson_midpoint_split_identity`,
  `faceDeltaVelApprox`, `uncoupledLinearGlobalVelObj`, `uncoupledFaceVelLeft`,
  `uncoupledFaceVelRight`, `reducedLinearGlobalVelObj`,
  `uncoupledLinearGlobalVelObj_eq_linear_of_exact_jump`,
  `reducedLinearGlobalVelObj_const_eq_euclhyd`, `uncoupledFaceQuad_eq_reduced_add_const`,
  `uncoupledLinearGlobalVelObj_eq_reduced_add_const`,
  `uncoupledLinearGlobalVelObj_minimizer_iff_reduced`.
- **Half-edge equivalence & vertexwise `ansVel` characterization**: `halfEdgeVertex`,
  `halfEdgeCornerVal`, `incidentHalfEdges`, `uncoupledFaceVelLeft_eq_ansNormalVel`,
  `uncoupledFaceVelRight_eq_ansNormalVel`, `ansNormalVel_swap_neg`,
  `reducedLinearGlobalVelObj_eq_sum_vertex_nodalLSQObj`,
  `uncoupledLinearGlobalVelObj_unique_minimizer_iff_ansVel`,
  `uncoupledLinearGlobalVelObj_ansVel_witness`.

## Source correspondence

- `main.tex`: Sec. 5.2 (eqs. 1629, 1716, 1724, 1734, 1745–1748,
  1751, 1754, 1764, 1774–1775, 1779, 1781) and Sec. 4.4 (eqs. 1405–1437).

## Formalization Notes

- None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_04660

namespace LagrangianMCV

/-! ### 1. Surface-Centered HLLC Normal Velocity and Global Objectives -/

section GlobalObjectives

/-- Surface-centered 1D HLLC normal contact velocity across a cell face from left (`+`) and right
(`-`) states along unit normal `n_f`. -/
@[expose]
def faceHLLCNormalVel (P_pos P_neg α_pos α_neg : ℝ)
    (v_pos v_neg n_f : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (α_pos * inner ℝ v_pos n_f + α_neg * inner ℝ v_neg n_f + P_pos - P_neg) / (α_pos + α_neg)

theorem faceHLLCNormalVel_def (P_pos P_neg α_pos α_neg : ℝ)
    (v_pos v_neg n_f : EuclideanSpace ℝ (Fin 2)) :
    faceHLLCNormalVel P_pos P_neg α_pos α_neg v_pos v_neg n_f =
      (α_pos * inner ℝ v_pos n_f + α_neg * inner ℝ v_neg n_f + P_pos - P_neg) /
        (α_pos + α_neg) := rfl

/-- Exact identification of `faceHLLCNormalVel` with the 1D acoustic Riemann contact velocity
`hllcAcousticStarVel` projected onto `n_f`. -/
theorem faceHLLCNormalVel_eq_hllcAcousticStarVel (P_pos P_neg α_pos α_neg : ℝ)
    (v_pos v_neg n_f : EuclideanSpace ℝ (Fin 2)) :
    faceHLLCNormalVel P_pos P_neg α_pos α_neg v_pos v_neg n_f =
      hllcAcousticStarVel α_pos α_neg (inner ℝ v_pos n_f) (inner ℝ v_neg n_f) P_pos P_neg := by
  rw [faceHLLCNormalVel_def, hllcAcousticStarVel_def]

/-- Global trapezoidal least-squares velocity objective (EUCCLHYD) summed over faces `F` with
endpoints `x₀ f` and `x₁ f`. -/
@[expose]
def euclhydGlobalVelObj {ι ν : Type*} (F : Finset ι) (x₀ x₁ : ι → ν)
    (L α₀_pm α₁_pm VStar₀ VStar₁ : ι → ℝ)
    (n : ι → EuclideanSpace ℝ (Fin 2)) (v : ν → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ f ∈ F, ((1 / 2 : ℝ) * L f * α₀_pm f * (inner ℝ (v (x₀ f)) (n f) - VStar₀ f) ^ 2 +
    (1 / 2 : ℝ) * L f * α₁_pm f * (inner ℝ (v (x₁ f)) (n f) - VStar₁ f) ^ 2)

theorem euclhydGlobalVelObj_def {ι ν : Type*} (F : Finset ι) (x₀ x₁ : ι → ν)
    (L α₀_pm α₁_pm VStar₀ VStar₁ : ι → ℝ)
    (n : ι → EuclideanSpace ℝ (Fin 2)) (v : ν → EuclideanSpace ℝ (Fin 2)) :
    euclhydGlobalVelObj F x₀ x₁ L α₀_pm α₁_pm VStar₀ VStar₁ n v =
      ∑ f ∈ F, ((1 / 2 : ℝ) * L f * α₀_pm f * (inner ℝ (v (x₀ f)) (n f) - VStar₀ f) ^ 2 +
        (1 / 2 : ℝ) * L f * α₁_pm f * (inner ℝ (v (x₁ f)) (n f) - VStar₁ f) ^ 2) := rfl

/-- Global Simpson least-squares velocity objective on quadratic edges with independent edge
midpoint velocities `v_mid` and endpoint/midpoint normals `n₀, n_m, n₁`. -/
@[expose]
def quadraticEdgeGlobalVelObj {ι ν : Type*} (F : Finset ι) (x₀ x₁ : ι → ν)
    (L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ : ι → ℝ)
    (n₀ n_m n₁ : ι → EuclideanSpace ℝ (Fin 2))
    (v : ν → EuclideanSpace ℝ (Fin 2)) (v_mid : ι → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ f ∈ F, ((1 / 6 : ℝ) * L f * α₀_pm f * (inner ℝ (v (x₀ f)) (n₀ f) - VStar₀ f) ^ 2 +
    (2 / 3 : ℝ) * L f * α_m_pm f * (inner ℝ (v_mid f) (n_m f) - VStar_m f) ^ 2 +
    (1 / 6 : ℝ) * L f * α₁_pm f * (inner ℝ (v (x₁ f)) (n₁ f) - VStar₁ f) ^ 2)

theorem quadraticEdgeGlobalVelObj_def {ι ν : Type*} (F : Finset ι) (x₀ x₁ : ι → ν)
    (L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ : ι → ℝ)
    (n₀ n_m n₁ : ι → EuclideanSpace ℝ (Fin 2))
    (v : ν → EuclideanSpace ℝ (Fin 2)) (v_mid : ι → EuclideanSpace ℝ (Fin 2)) :
    quadraticEdgeGlobalVelObj F x₀ x₁ L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ n₀ n_m n₁
        v v_mid =
      ∑ f ∈ F, ((1 / 6 : ℝ) * L f * α₀_pm f * (inner ℝ (v (x₀ f)) (n₀ f) - VStar₀ f) ^ 2 +
        (2 / 3 : ℝ) * L f * α_m_pm f * (inner ℝ (v_mid f) (n_m f) - VStar_m f) ^ 2 +
        (1 / 6 : ℝ) * L f * α₁_pm f * (inner ℝ (v (x₁ f)) (n₁ f) - VStar₁ f) ^ 2) := rfl

/-- Coupled straight-edge Simpson global least-squares velocity objective using the linear
edge-midpoint velocity `(1 / 2) • (v (x₀ f) + v (x₁ f))`. -/
@[expose]
def linearEdgeGlobalVelObj {ι ν : Type*} (F : Finset ι) (x₀ x₁ : ι → ν)
    (L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ : ι → ℝ)
    (n : ι → EuclideanSpace ℝ (Fin 2)) (v : ν → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ f ∈ F, ((1 / 6 : ℝ) * L f * α₀_pm f * (inner ℝ (v (x₀ f)) (n f) - VStar₀ f) ^ 2 +
    (2 / 3 : ℝ) * L f * α_m_pm f *
      (inner ℝ ((1 / 2 : ℝ) • (v (x₀ f) + v (x₁ f))) (n f) - VStar_m f) ^ 2 +
    (1 / 6 : ℝ) * L f * α₁_pm f * (inner ℝ (v (x₁ f)) (n f) - VStar₁ f) ^ 2)

theorem linearEdgeGlobalVelObj_def {ι ν : Type*} (F : Finset ι) (x₀ x₁ : ι → ν)
    (L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ : ι → ℝ)
    (n : ι → EuclideanSpace ℝ (Fin 2)) (v : ν → EuclideanSpace ℝ (Fin 2)) :
    linearEdgeGlobalVelObj F x₀ x₁ L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ n v =
      ∑ f ∈ F, ((1 / 6 : ℝ) * L f * α₀_pm f * (inner ℝ (v (x₀ f)) (n f) - VStar₀ f) ^ 2 +
        (2 / 3 : ℝ) * L f * α_m_pm f *
          (inner ℝ ((1 / 2 : ℝ) • (v (x₀ f) + v (x₁ f))) (n f) - VStar_m f) ^ 2 +
        (1 / 6 : ℝ) * L f * α₁_pm f * (inner ℝ (v (x₁ f)) (n f) - VStar₁ f) ^ 2) := rfl

/-- Specializing `quadraticEdgeGlobalVelObj` to constant face normals `n` and linear midpoint
velocities `v_mid f = (1 / 2) • (v (x₀ f) + v (x₁ f))` yields `linearEdgeGlobalVelObj`. -/
theorem linearEdgeGlobalVelObj_eq_quadraticEdgeGlobalVelObj {ι ν : Type*} (F : Finset ι)
    (x₀ x₁ : ι → ν) (L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ : ι → ℝ)
    (n : ι → EuclideanSpace ℝ (Fin 2)) (v : ν → EuclideanSpace ℝ (Fin 2)) :
    linearEdgeGlobalVelObj F x₀ x₁ L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ n v =
      quadraticEdgeGlobalVelObj F x₀ x₁ L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ n n n v
        (fun f ↦ (1 / 2 : ℝ) • (v (x₀ f) + v (x₁ f))) := rfl

/-- Expanded inner-product form of `linearEdgeGlobalVelObj` writing the midpoint term as
`(1 / 2) * ⟨v (x₀ f), n f⟩ + (1 / 2) * ⟨v (x₁ f), n f⟩ - VStar_m f`. -/
theorem linearEdgeGlobalVelObj_eq_split_inner {ι ν : Type*} (F : Finset ι) (x₀ x₁ : ι → ν)
    (L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ : ι → ℝ)
    (n : ι → EuclideanSpace ℝ (Fin 2)) (v : ν → EuclideanSpace ℝ (Fin 2)) :
    linearEdgeGlobalVelObj F x₀ x₁ L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ n v =
      ∑ f ∈ F, ((1 / 6 : ℝ) * L f * α₀_pm f * (inner ℝ (v (x₀ f)) (n f) - VStar₀ f) ^ 2 +
        (2 / 3 : ℝ) * L f * α_m_pm f * ((1 / 2 : ℝ) * inner ℝ (v (x₀ f)) (n f) +
          (1 / 2 : ℝ) * inner ℝ (v (x₁ f)) (n f) - VStar_m f) ^ 2 +
        (1 / 6 : ℝ) * L f * α₁_pm f * (inner ℝ (v (x₁ f)) (n f) - VStar₁ f) ^ 2) := by
  rw [linearEdgeGlobalVelObj_def]
  exact Finset.sum_congr rfl fun f _ ↦ by rw [real_inner_smul_left, inner_add_left, mul_add]

end GlobalObjectives

/-! ### 2. Algebraic Splitting, Uncoupled Objective, and Completion of Squares -/

section SplittingAndUncoupling

/-- Exact scalar Simpson midpoint splitting identity rewriting the coupled midpoint quadratic
`(2 / 3) ((1 / 2) u₀ + (1 / 2) u₁ - V_m)^2` into two terms with jump `u₁ - u₀`. -/
theorem simpson_midpoint_split_identity (u₀ u₁ Vm : ℝ) :
    (2 / 3 : ℝ) * (((1 / 2 : ℝ) * u₀ + (1 / 2 : ℝ) * u₁) - Vm) ^ 2 =
      (1 / 3 : ℝ) * (u₀ + (1 / 2 : ℝ) * (u₁ - u₀) - Vm) ^ 2 +
        (1 / 3 : ℝ) * (u₁ - (1 / 2 : ℝ) * (u₁ - u₀) - Vm) ^ 2 := by ring

/-- Acoustic-impedance-weighted approximation `δ\mathcal{V}^f` of the normal velocity jump
`(ṽ₁ - ṽ₀) · n^f` across a face from the cell-side edge jumps. -/
@[expose]
def faceDeltaVelApprox (α_m_pos α_m_neg : ℝ)
    (v₀_pos v₁_pos v₀_neg v₁_neg n_f : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  inner ℝ (α_m_pos • (v₁_pos - v₀_pos) + α_m_neg • (v₁_neg - v₀_neg)) n_f / (α_m_pos + α_m_neg)

theorem faceDeltaVelApprox_def (α_m_pos α_m_neg : ℝ)
    (v₀_pos v₁_pos v₀_neg v₁_neg n_f : EuclideanSpace ℝ (Fin 2)) :
    faceDeltaVelApprox α_m_pos α_m_neg v₀_pos v₁_pos v₀_neg v₁_neg n_f =
      inner ℝ (α_m_pos • (v₁_pos - v₀_pos) + α_m_neg • (v₁_neg - v₀_neg)) n_f /
        (α_m_pos + α_m_neg) := rfl

/-- Uncoupled global least-squares objective with prescribed normal velocity jump parameter `δV`
on each face. -/
@[expose]
def uncoupledLinearGlobalVelObj {ι ν : Type*} (F : Finset ι) (x₀ x₁ : ι → ν)
    (L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ δV : ι → ℝ)
    (n : ι → EuclideanSpace ℝ (Fin 2)) (v : ν → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ f ∈ F, ((1 / 6 : ℝ) * L f * α₀_pm f * (inner ℝ (v (x₀ f)) (n f) - VStar₀ f) ^ 2 +
    (1 / 3 : ℝ) * L f * α_m_pm f *
      (inner ℝ (v (x₀ f)) (n f) + (1 / 2 : ℝ) * δV f - VStar_m f) ^ 2 +
    (1 / 6 : ℝ) * L f * α₁_pm f * (inner ℝ (v (x₁ f)) (n f) - VStar₁ f) ^ 2 +
    (1 / 3 : ℝ) * L f * α_m_pm f *
      (inner ℝ (v (x₁ f)) (n f) - (1 / 2 : ℝ) * δV f - VStar_m f) ^ 2)

theorem uncoupledLinearGlobalVelObj_def {ι ν : Type*} (F : Finset ι) (x₀ x₁ : ι → ν)
    (L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ δV : ι → ℝ)
    (n : ι → EuclideanSpace ℝ (Fin 2)) (v : ν → EuclideanSpace ℝ (Fin 2)) :
    uncoupledLinearGlobalVelObj F x₀ x₁ L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ δV n v =
      ∑ f ∈ F, ((1 / 6 : ℝ) * L f * α₀_pm f * (inner ℝ (v (x₀ f)) (n f) - VStar₀ f) ^ 2 +
        (1 / 3 : ℝ) * L f * α_m_pm f *
          (inner ℝ (v (x₀ f)) (n f) + (1 / 2 : ℝ) * δV f - VStar_m f) ^ 2 +
        (1 / 6 : ℝ) * L f * α₁_pm f * (inner ℝ (v (x₁ f)) (n f) - VStar₁ f) ^ 2 +
        (1 / 3 : ℝ) * L f * α_m_pm f *
          (inner ℝ (v (x₁ f)) (n f) - (1 / 2 : ℝ) * δV f - VStar_m f) ^ 2) := rfl

/-- When `δV` equals the exact nodal normal-velocity jump `⟨v (x₁ f) - v (x₀ f), n f⟩`,
`uncoupledLinearGlobalVelObj` coincides identically with `linearEdgeGlobalVelObj`. -/
theorem uncoupledLinearGlobalVelObj_eq_linear_of_exact_jump {ι ν : Type*} (F : Finset ι)
    (x₀ x₁ : ι → ν) (L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ : ι → ℝ)
    (n : ι → EuclideanSpace ℝ (Fin 2)) (v : ν → EuclideanSpace ℝ (Fin 2)) :
    uncoupledLinearGlobalVelObj F x₀ x₁ L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁
        (fun f ↦ inner ℝ (v (x₁ f) - v (x₀ f)) (n f)) n v =
      linearEdgeGlobalVelObj F x₀ x₁ L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ n v := by
  rw [uncoupledLinearGlobalVelObj_def, linearEdgeGlobalVelObj_eq_split_inner]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  have hs := simpson_midpoint_split_identity
    (inner ℝ (v (x₀ f)) (n f)) (inner ℝ (v (x₁ f)) (n f)) (VStar_m f)
  rw [inner_sub_left]; linear_combination (L f * α_m_pm f) * hs

/-- Reduced target normal velocity at the `x₀` endpoint of face `f`. -/
@[expose]
def uncoupledFaceVelLeft (α₀_pm α_m_pm VStar₀ VStar_m δV : ℝ) : ℝ :=
  (α₀_pm * VStar₀ + 2 * α_m_pm * (VStar_m - (1 / 2 : ℝ) * δV)) / (α₀_pm + 2 * α_m_pm)

theorem uncoupledFaceVelLeft_def (α₀_pm α_m_pm VStar₀ VStar_m δV : ℝ) :
    uncoupledFaceVelLeft α₀_pm α_m_pm VStar₀ VStar_m δV =
      (α₀_pm * VStar₀ + 2 * α_m_pm * (VStar_m - (1 / 2 : ℝ) * δV)) /
        (α₀_pm + 2 * α_m_pm) := rfl

/-- Reduced target normal velocity at the `x₁` endpoint of face `f`. -/
@[expose]
def uncoupledFaceVelRight (α₁_pm α_m_pm VStar₁ VStar_m δV : ℝ) : ℝ :=
  (α₁_pm * VStar₁ + 2 * α_m_pm * (VStar_m + (1 / 2 : ℝ) * δV)) / (α₁_pm + 2 * α_m_pm)

theorem uncoupledFaceVelRight_def (α₁_pm α_m_pm VStar₁ VStar_m δV : ℝ) :
    uncoupledFaceVelRight α₁_pm α_m_pm VStar₁ VStar_m δV =
      (α₁_pm * VStar₁ + 2 * α_m_pm * (VStar_m + (1 / 2 : ℝ) * δV)) /
        (α₁_pm + 2 * α_m_pm) := rfl

/-- Reduced global least-squares velocity objective combining endpoint and midpoint contributions
into a single quadratic term at each half-face endpoint. -/
@[expose]
def reducedLinearGlobalVelObj {ι ν : Type*} (F : Finset ι) (x₀ x₁ : ι → ν)
    (L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ δV : ι → ℝ)
    (n : ι → EuclideanSpace ℝ (Fin 2)) (v : ν → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ∑ f ∈ F, (((1 / 6 : ℝ) * α₀_pm f + (1 / 3 : ℝ) * α_m_pm f) * L f *
      (inner ℝ (v (x₀ f)) (n f) -
        uncoupledFaceVelLeft (α₀_pm f) (α_m_pm f) (VStar₀ f) (VStar_m f) (δV f)) ^ 2 +
    ((1 / 6 : ℝ) * α₁_pm f + (1 / 3 : ℝ) * α_m_pm f) * L f *
      (inner ℝ (v (x₁ f)) (n f) -
        uncoupledFaceVelRight (α₁_pm f) (α_m_pm f) (VStar₁ f) (VStar_m f) (δV f)) ^ 2)

theorem reducedLinearGlobalVelObj_def {ι ν : Type*} (F : Finset ι) (x₀ x₁ : ι → ν)
    (L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ δV : ι → ℝ)
    (n : ι → EuclideanSpace ℝ (Fin 2)) (v : ν → EuclideanSpace ℝ (Fin 2)) :
    reducedLinearGlobalVelObj F x₀ x₁ L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ δV n v =
      ∑ f ∈ F, (((1 / 6 : ℝ) * α₀_pm f + (1 / 3 : ℝ) * α_m_pm f) * L f *
          (inner ℝ (v (x₀ f)) (n f) -
            uncoupledFaceVelLeft (α₀_pm f) (α_m_pm f) (VStar₀ f) (VStar_m f) (δV f)) ^ 2 +
        ((1 / 6 : ℝ) * α₁_pm f + (1 / 3 : ℝ) * α_m_pm f) * L f *
          (inner ℝ (v (x₁ f)) (n f) -
            uncoupledFaceVelRight (α₁_pm f) (α_m_pm f) (VStar₁ f) (VStar_m f) (δV f)) ^ 2) :=
  rfl

/-- Under spatially uniform impedances and Riemann velocities with vanishing jump `δV = 0`,
`reducedLinearGlobalVelObj` collapses to `euclhydGlobalVelObj`. -/
theorem reducedLinearGlobalVelObj_const_eq_euclhyd {ι ν : Type*} (F : Finset ι)
    (x₀ x₁ : ι → ν) (L α VStar : ι → ℝ) (hα : ∀ f ∈ F, α f ≠ 0)
    (n : ι → EuclideanSpace ℝ (Fin 2)) (v : ν → EuclideanSpace ℝ (Fin 2)) :
    reducedLinearGlobalVelObj F x₀ x₁ L α α α VStar VStar VStar (fun _ ↦ 0) n v =
      euclhydGlobalVelObj F x₀ x₁ L α α VStar VStar n v := by
  rw [reducedLinearGlobalVelObj_def, euclhydGlobalVelObj_def]
  refine Finset.sum_congr rfl fun f hf ↦ ?_
  have h3 : α f + 2 * α f = 3 * α f := by ring
  have hvl : uncoupledFaceVelLeft (α f) (α f) (VStar f) (VStar f) 0 = VStar f := by
    rw [uncoupledFaceVelLeft_def, h3]; field_simp [hα f hf]; ring
  have hvr : uncoupledFaceVelRight (α f) (α f) (VStar f) (VStar f) 0 = VStar f := by
    rw [uncoupledFaceVelRight_def, h3]; field_simp [hα f hf]; ring
  rw [hvl, hvr]; ring

/-- Pointwise completion-of-squares identity combining two quadratic residuals with weights
`a / 6` and `b / 3` into a single quadratic centered at `(a * A + 2 * b * B) / (a + 2 * b)` plus
a `u`-independent constant. -/
theorem uncoupledFaceQuad_eq_reduced_add_const {a b : ℝ} (hab : a + 2 * b ≠ 0) (u A B : ℝ) :
    (1 / 6 : ℝ) * a * (u - A) ^ 2 + (1 / 3 : ℝ) * b * (u - B) ^ 2 =
      ((1 / 6 : ℝ) * a + (1 / 3 : ℝ) * b) * (u - (a * A + 2 * b * B) / (a + 2 * b)) ^ 2 +
        a * b / (3 * (a + 2 * b)) * (A - B) ^ 2 := by
  have h1 : (a + 2 * b) * (u - (a * A + 2 * b * B) / (a + 2 * b)) =
      (a + 2 * b) * u - (a * A + 2 * b * B) := by rw [mul_sub, mul_div_cancel₀ _ hab]
  apply mul_right_cancel₀ (mul_ne_zero (by norm_num : (6 : ℝ) ≠ 0) hab)
  have h2 : ((1 / 6 : ℝ) * a + (1 / 3 : ℝ) * b) * (u - (a * A + 2 * b * B) / (a + 2 * b)) ^ 2 *
      (6 * (a + 2 * b)) = ((a + 2 * b) * u - (a * A + 2 * b * B)) ^ 2 := by rw [← h1]; ring
  have h3d : 3 * (a + 2 * b) ≠ 0 := mul_ne_zero (by norm_num) hab
  have h3 : a * b / (3 * (a + 2 * b)) * (A - B) ^ 2 * (6 * (a + 2 * b)) =
      2 * a * b * (A - B) ^ 2 := by
    calc a * b / (3 * (a + 2 * b)) * (A - B) ^ 2 * (6 * (a + 2 * b))
        = (a * b * (A - B) ^ 2) * (3 * (a + 2 * b)) / (3 * (a + 2 * b)) * 2 := by ring
      _ = 2 * a * b * (A - B) ^ 2 := by rw [mul_div_cancel_right₀ _ h3d]; ring
  linear_combination -h2 - h3

/-- Global completion-of-squares identity showing `uncoupledLinearGlobalVelObj` differs from
`reducedLinearGlobalVelObj` by a constant independent of the velocity field `v`. -/
theorem uncoupledLinearGlobalVelObj_eq_reduced_add_const {ι ν : Type*} (F : Finset ι)
    (x₀ x₁ : ι → ν) (L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ δV : ι → ℝ)
    (n : ι → EuclideanSpace ℝ (Fin 2))
    (h₀ : ∀ f ∈ F, α₀_pm f + 2 * α_m_pm f ≠ 0) (h₁ : ∀ f ∈ F, α₁_pm f + 2 * α_m_pm f ≠ 0) :
    let C : ℝ := ∑ f ∈ F,
      (L f * (α₀_pm f * α_m_pm f / (3 * (α₀_pm f + 2 * α_m_pm f)) *
         (VStar₀ f - (VStar_m f - (1 / 2 : ℝ) * δV f)) ^ 2) +
       L f * (α₁_pm f * α_m_pm f / (3 * (α₁_pm f + 2 * α_m_pm f)) *
         (VStar₁ f - (VStar_m f + (1 / 2 : ℝ) * δV f)) ^ 2))
    ∀ v : ν → EuclideanSpace ℝ (Fin 2),
      uncoupledLinearGlobalVelObj F x₀ x₁ L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ δV n v =
        reducedLinearGlobalVelObj F x₀ x₁ L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ δV n v +
          C := by
  intro C v; rw [uncoupledLinearGlobalVelObj_def, reducedLinearGlobalVelObj_def]; dsimp only [C]
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun f hf ↦ ?_
  have hL_split := uncoupledFaceQuad_eq_reduced_add_const (h₀ f hf)
    (inner ℝ (v (x₀ f)) (n f)) (VStar₀ f) (VStar_m f - (1 / 2 : ℝ) * δV f)
  have hR_split := uncoupledFaceQuad_eq_reduced_add_const (h₁ f hf)
    (inner ℝ (v (x₁ f)) (n f)) (VStar₁ f) (VStar_m f + (1 / 2 : ℝ) * δV f)
  rw [← uncoupledFaceVelLeft_def] at hL_split; rw [← uncoupledFaceVelRight_def] at hR_split
  linear_combination congrArg (L f * ·) hL_split + congrArg (L f * ·) hR_split

/-- Equivalence of global minimizers between `uncoupledLinearGlobalVelObj` and
`reducedLinearGlobalVelObj`. -/
theorem uncoupledLinearGlobalVelObj_minimizer_iff_reduced {ι ν : Type*} (F : Finset ι)
    (x₀ x₁ : ι → ν) (L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ δV : ι → ℝ)
    (n : ι → EuclideanSpace ℝ (Fin 2))
    (h₀ : ∀ f ∈ F, α₀_pm f + 2 * α_m_pm f ≠ 0) (h₁ : ∀ f ∈ F, α₁_pm f + 2 * α_m_pm f ≠ 0)
    (vStar : ν → EuclideanSpace ℝ (Fin 2)) :
    (∀ v, uncoupledLinearGlobalVelObj F x₀ x₁ L α₀_pm α_m_pm α₁_pm
        VStar₀ VStar_m VStar₁ δV n vStar ≤
      uncoupledLinearGlobalVelObj F x₀ x₁ L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ δV n v) ↔
    (∀ v, reducedLinearGlobalVelObj F x₀ x₁ L α₀_pm α_m_pm α₁_pm
        VStar₀ VStar_m VStar₁ δV n vStar ≤
      reducedLinearGlobalVelObj F x₀ x₁ L α₀_pm α_m_pm α₁_pm VStar₀ VStar_m VStar₁ δV n v) := by
  have hshift := uncoupledLinearGlobalVelObj_eq_reduced_add_const F x₀ x₁ L α₀_pm α_m_pm α₁_pm
    VStar₀ VStar_m VStar₁ δV n h₀ h₁
  dsimp only at hshift
  constructor <;> intro hmin v <;> have h1 := hshift vStar <;> have h2 := hshift v <;>
    have := hmin v <;> linarith

end SplittingAndUncoupling

/-! ### 3. Half-Edge Equivalences and Vertexwise `ansVel` Characterization -/

section HalfEdgeAndVertexwise

/-- Endpoint vertex associated with half-edge `e : ι × Fin 2` (`0` at `x₀`, `1` at `x₁`). -/
@[expose]
def halfEdgeVertex {ι ν : Type*} (x₀ x₁ : ι → ν) (e : ι × Fin 2) : ν :=
  if e.2 = 0 then x₀ e.1 else x₁ e.1

theorem halfEdgeVertex_def {ι ν : Type*} (x₀ x₁ : ι → ν) (e : ι × Fin 2) :
    halfEdgeVertex x₀ x₁ e = if e.2 = 0 then x₀ e.1 else x₁ e.1 := rfl
@[simp, grind =] theorem halfEdgeVertex_zero {ι ν : Type*} (x₀ x₁ : ι → ν) (f : ι) :
    halfEdgeVertex x₀ x₁ (f, 0) = x₀ f := rfl
@[simp, grind =] theorem halfEdgeVertex_one {ι ν : Type*} (x₀ x₁ : ι → ν) (f : ι) :
    halfEdgeVertex x₀ x₁ (f, 1) = x₁ f := rfl

/-- Endpoint-selected field value on half-edge `e : ι × Fin 2` (`a₀` on `e₀`, `a₁` on `e₁`). -/
@[expose]
def halfEdgeCornerVal {ι α : Type*} (a₀ a₁ : ι → α) (e : ι × Fin 2) : α :=
  if e.2 = 0 then a₀ e.1 else a₁ e.1

theorem halfEdgeCornerVal_def {ι α : Type*} (a₀ a₁ : ι → α) (e : ι × Fin 2) :
    halfEdgeCornerVal a₀ a₁ e = if e.2 = 0 then a₀ e.1 else a₁ e.1 := rfl
@[simp, grind =] theorem halfEdgeCornerVal_zero {ι α : Type*} (a₀ a₁ : ι → α) (f : ι) :
    halfEdgeCornerVal a₀ a₁ (f, 0) = a₀ f := rfl
@[simp, grind =] theorem halfEdgeCornerVal_one {ι α : Type*} (a₀ a₁ : ι → α) (f : ι) :
    halfEdgeCornerVal a₀ a₁ (f, 1) = a₁ f := rfl

/-- Finite set of half-edges `(f, k) ∈ F ×ˢ univ` incident to vertex `x`. -/
@[expose]
def incidentHalfEdges {ι ν : Type*} [DecidableEq ν] (F : Finset ι)
    (x₀ x₁ : ι → ν) (x : ν) : Finset (ι × Fin 2) :=
  (F ×ˢ (Finset.univ : Finset (Fin 2))).filter fun e ↦ halfEdgeVertex x₀ x₁ e = x

theorem incidentHalfEdges_def {ι ν : Type*} [DecidableEq ν] (F : Finset ι)
    (x₀ x₁ : ι → ν) (x : ν) :
    incidentHalfEdges F x₀ x₁ x =
      (F ×ˢ (Finset.univ : Finset (Fin 2))).filter fun e ↦ halfEdgeVertex x₀ x₁ e = x := rfl

/-- Exact identification of the reduced left half-face target normal velocity with
`ansNormalVel` on half-edge `e₀ = (x₀, x_{1/2})` using `ansEffPressure` and
`ansEffImpedance`. -/
theorem uncoupledFaceVelLeft_eq_ansNormalVel
    {P₀_pos P_m_pos P₀_neg P_m_neg α₀_pos α_m_pos α₀_neg α_m_neg : ℝ}
    (h0 : α₀_pos + α₀_neg ≠ 0) (hm : α_m_pos + α_m_neg ≠ 0)
    (v₀_pos v_m_pos v₁_pos v₀_neg v_m_neg v₁_neg n_f : EuclideanSpace ℝ (Fin 2)) :
    uncoupledFaceVelLeft (α₀_pos + α₀_neg) (α_m_pos + α_m_neg)
        (faceHLLCNormalVel P₀_pos P₀_neg α₀_pos α₀_neg v₀_pos v₀_neg n_f)
        (faceHLLCNormalVel P_m_pos P_m_neg α_m_pos α_m_neg v_m_pos v_m_neg n_f)
        (faceDeltaVelApprox α_m_pos α_m_neg v₀_pos v₁_pos v₀_neg v₁_neg n_f) =
      ansNormalVel
        (ansEffPressure P₀_pos P_m_pos α_m_pos v₀_pos v_m_pos v₁_pos n_f)
        (ansEffPressure P₀_neg P_m_neg α_m_neg v₀_neg v_m_neg v₁_neg (-n_f))
        (ansEffImpedance α₀_pos α_m_pos) (ansEffImpedance α₀_neg α_m_neg)
        v₀_pos v₀_neg n_f := by
  have hD : ansEffImpedance α₀_pos α_m_pos + ansEffImpedance α₀_neg α_m_neg =
      (α₀_pos + α₀_neg + 2 * (α_m_pos + α_m_neg)) / 3 := by
    rw [ansEffImpedance_def, ansEffImpedance_def]; ring
  have hN0 : (α₀_pos + α₀_neg) *
      faceHLLCNormalVel P₀_pos P₀_neg α₀_pos α₀_neg v₀_pos v₀_neg n_f =
      α₀_pos * inner ℝ v₀_pos n_f + α₀_neg * inner ℝ v₀_neg n_f + P₀_pos - P₀_neg := by
    rw [faceHLLCNormalVel_def, mul_div_cancel₀ _ h0]
  have hNm : (α_m_pos + α_m_neg) *
      faceHLLCNormalVel P_m_pos P_m_neg α_m_pos α_m_neg v_m_pos v_m_neg n_f =
      α_m_pos * inner ℝ v_m_pos n_f + α_m_neg * inner ℝ v_m_neg n_f + P_m_pos - P_m_neg := by
    rw [faceHLLCNormalVel_def, mul_div_cancel₀ _ hm]
  have hdv : (α_m_pos + α_m_neg) *
      faceDeltaVelApprox α_m_pos α_m_neg v₀_pos v₁_pos v₀_neg v₁_neg n_f =
      α_m_pos * (inner ℝ v₁_pos n_f - inner ℝ v₀_pos n_f) +
        α_m_neg * (inner ℝ v₁_neg n_f - inner ℝ v₀_neg n_f) := by
    rw [faceDeltaVelApprox_def, mul_div_cancel₀ _ hm, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, inner_sub_left, inner_sub_left]
  have hnum : (α₀_pos + α₀_neg) *
      faceHLLCNormalVel P₀_pos P₀_neg α₀_pos α₀_neg v₀_pos v₀_neg n_f +
      2 * (α_m_pos + α_m_neg) *
        (faceHLLCNormalVel P_m_pos P_m_neg α_m_pos α_m_neg v_m_pos v_m_neg n_f -
          (1 / 2 : ℝ) * faceDeltaVelApprox α_m_pos α_m_neg v₀_pos v₁_pos v₀_neg v₁_neg n_f) =
      3 * (ansEffImpedance α₀_pos α_m_pos * inner ℝ v₀_pos n_f +
        ansEffImpedance α₀_neg α_m_neg * inner ℝ v₀_neg n_f +
        ansEffPressure P₀_pos P_m_pos α_m_pos v₀_pos v_m_pos v₁_pos n_f -
        ansEffPressure P₀_neg P_m_neg α_m_neg v₀_neg v_m_neg v₁_neg (-n_f)) := by
    rw [ansEffImpedance_def, ansEffImpedance_def, ansEffPressure_def, ansEffPressure_def,
      ansVelCorrection_def, ansVelCorrection_def]
    simp only [inner_sub_left, real_inner_smul_left, inner_neg_right]
    linear_combination hN0 + 2 * hNm - hdv
  rw [uncoupledFaceVelLeft_def, ansNormalVel_def, hnum, hD, div_div_eq_mul_div, mul_comm _ 3]

/-- Exact identification of the reduced right half-face target normal velocity with
`ansNormalVel` on half-edge `e₁ = (x₁, x_{1/2})` using `ansEffPressure` and
`ansEffImpedance`. -/
theorem uncoupledFaceVelRight_eq_ansNormalVel
    {P₁_pos P_m_pos P₁_neg P_m_neg α₁_pos α_m_pos α₁_neg α_m_neg : ℝ}
    (h1 : α₁_pos + α₁_neg ≠ 0) (hm : α_m_pos + α_m_neg ≠ 0)
    (v₀_pos v_m_pos v₁_pos v₀_neg v_m_neg v₁_neg n_f : EuclideanSpace ℝ (Fin 2)) :
    uncoupledFaceVelRight (α₁_pos + α₁_neg) (α_m_pos + α_m_neg)
        (faceHLLCNormalVel P₁_pos P₁_neg α₁_pos α₁_neg v₁_pos v₁_neg n_f)
        (faceHLLCNormalVel P_m_pos P_m_neg α_m_pos α_m_neg v_m_pos v_m_neg n_f)
        (faceDeltaVelApprox α_m_pos α_m_neg v₀_pos v₁_pos v₀_neg v₁_neg n_f) =
      ansNormalVel
        (ansEffPressure P₁_pos P_m_pos α_m_pos v₁_pos v_m_pos v₀_pos n_f)
        (ansEffPressure P₁_neg P_m_neg α_m_neg v₁_neg v_m_neg v₀_neg (-n_f))
        (ansEffImpedance α₁_pos α_m_pos) (ansEffImpedance α₁_neg α_m_neg)
        v₁_pos v₁_neg n_f := by
  have hD : ansEffImpedance α₁_pos α_m_pos + ansEffImpedance α₁_neg α_m_neg =
      (α₁_pos + α₁_neg + 2 * (α_m_pos + α_m_neg)) / 3 := by
    rw [ansEffImpedance_def, ansEffImpedance_def]; ring
  have hN1 : (α₁_pos + α₁_neg) *
      faceHLLCNormalVel P₁_pos P₁_neg α₁_pos α₁_neg v₁_pos v₁_neg n_f =
      α₁_pos * inner ℝ v₁_pos n_f + α₁_neg * inner ℝ v₁_neg n_f + P₁_pos - P₁_neg := by
    rw [faceHLLCNormalVel_def, mul_div_cancel₀ _ h1]
  have hNm : (α_m_pos + α_m_neg) *
      faceHLLCNormalVel P_m_pos P_m_neg α_m_pos α_m_neg v_m_pos v_m_neg n_f =
      α_m_pos * inner ℝ v_m_pos n_f + α_m_neg * inner ℝ v_m_neg n_f + P_m_pos - P_m_neg := by
    rw [faceHLLCNormalVel_def, mul_div_cancel₀ _ hm]
  have hdv : (α_m_pos + α_m_neg) *
      faceDeltaVelApprox α_m_pos α_m_neg v₀_pos v₁_pos v₀_neg v₁_neg n_f =
      α_m_pos * (inner ℝ v₁_pos n_f - inner ℝ v₀_pos n_f) +
        α_m_neg * (inner ℝ v₁_neg n_f - inner ℝ v₀_neg n_f) := by
    rw [faceDeltaVelApprox_def, mul_div_cancel₀ _ hm, inner_add_left, real_inner_smul_left,
      real_inner_smul_left, inner_sub_left, inner_sub_left]
  have hnum : (α₁_pos + α₁_neg) *
      faceHLLCNormalVel P₁_pos P₁_neg α₁_pos α₁_neg v₁_pos v₁_neg n_f +
      2 * (α_m_pos + α_m_neg) *
        (faceHLLCNormalVel P_m_pos P_m_neg α_m_pos α_m_neg v_m_pos v_m_neg n_f +
          (1 / 2 : ℝ) * faceDeltaVelApprox α_m_pos α_m_neg v₀_pos v₁_pos v₀_neg v₁_neg n_f) =
      3 * (ansEffImpedance α₁_pos α_m_pos * inner ℝ v₁_pos n_f +
        ansEffImpedance α₁_neg α_m_neg * inner ℝ v₁_neg n_f +
        ansEffPressure P₁_pos P_m_pos α_m_pos v₁_pos v_m_pos v₀_pos n_f -
        ansEffPressure P₁_neg P_m_neg α_m_neg v₁_neg v_m_neg v₀_neg (-n_f)) := by
    rw [ansEffImpedance_def, ansEffImpedance_def, ansEffPressure_def, ansEffPressure_def,
      ansVelCorrection_def, ansVelCorrection_def]
    simp only [inner_sub_left, real_inner_smul_left, inner_neg_right]
    linear_combination hN1 + 2 * hNm + hdv
  rw [uncoupledFaceVelRight_def, ansNormalVel_def, hnum, hD, div_div_eq_mul_div, mul_comm _ 3]

/-- Reversing half-edge side orientation `(+, -, n) ↦ (-, +, -n)` negates `ansNormalVel`,
leaving squared normal-velocity residuals unchanged. -/
theorem ansNormalVel_swap_neg (P_ep P_em α_ep α_em : ℝ)
    (v_pos v_neg n_e : EuclideanSpace ℝ (Fin 2)) :
    ansNormalVel P_em P_ep α_em α_ep v_neg v_pos (-n_e) =
      -ansNormalVel P_ep P_em α_ep α_em v_pos v_neg n_e := by
  rw [ansNormalVel_def, ansNormalVel_def, inner_neg_right, inner_neg_right]; ring

/-- Vertexwise decomposition of `reducedLinearGlobalVelObj` into the sum over mesh vertices
`x ∈ V` of the local half-edge `nodalLSQObj` objectives centered at `ansNormalVel`. -/
theorem reducedLinearGlobalVelObj_eq_sum_vertex_nodalLSQObj
    {ι ν : Type*} [DecidableEq ν] (V : Finset ν) (F : Finset ι) (x₀ x₁ : ι → ν)
    (L : ι → ℝ) (n : ι → EuclideanSpace ℝ (Fin 2))
    (P₀_pos P_m_pos P₁_pos P₀_neg P_m_neg P₁_neg : ι → ℝ)
    (α₀_pos α_m_pos α₁_pos α₀_neg α_m_neg α₁_neg : ι → ℝ)
    (v₀_pos v_m_pos v₁_pos v₀_neg v_m_neg v₁_neg : ι → EuclideanSpace ℝ (Fin 2))
    (hx₀ : ∀ f ∈ F, x₀ f ∈ V) (hx₁ : ∀ f ∈ F, x₁ f ∈ V)
    (h0 : ∀ f ∈ F, α₀_pos f + α₀_neg f ≠ 0) (hm : ∀ f ∈ F, α_m_pos f + α_m_neg f ≠ 0)
    (h1 : ∀ f ∈ F, α₁_pos f + α₁_neg f ≠ 0) (v : ν → EuclideanSpace ℝ (Fin 2)) :
    let w : ι × Fin 2 → ℝ := fun e ↦ (1 / 2 : ℝ) * L e.1 *
      (ansEffImpedance (halfEdgeCornerVal α₀_pos α₁_pos e) (α_m_pos e.1) +
       ansEffImpedance (halfEdgeCornerVal α₀_neg α₁_neg e) (α_m_neg e.1))
    let c : ι × Fin 2 → ℝ := fun e ↦ ansNormalVel
      (ansEffPressure (halfEdgeCornerVal P₀_pos P₁_pos e) (P_m_pos e.1) (α_m_pos e.1)
        (halfEdgeCornerVal v₀_pos v₁_pos e) (v_m_pos e.1) (halfEdgeCornerVal v₁_pos v₀_pos e)
        (n e.1))
      (ansEffPressure (halfEdgeCornerVal P₀_neg P₁_neg e) (P_m_neg e.1) (α_m_neg e.1)
        (halfEdgeCornerVal v₀_neg v₁_neg e) (v_m_neg e.1) (halfEdgeCornerVal v₁_neg v₀_neg e)
        (-n e.1))
      (ansEffImpedance (halfEdgeCornerVal α₀_pos α₁_pos e) (α_m_pos e.1))
      (ansEffImpedance (halfEdgeCornerVal α₀_neg α₁_neg e) (α_m_neg e.1))
      (halfEdgeCornerVal v₀_pos v₁_pos e) (halfEdgeCornerVal v₀_neg v₁_neg e) (n e.1)
    ∑ x ∈ V, nodalLSQObj (incidentHalfEdges F x₀ x₁ x) w (fun e ↦ n e.1) c (v x) =
      reducedLinearGlobalVelObj F x₀ x₁ L
        (fun f ↦ α₀_pos f + α₀_neg f) (fun f ↦ α_m_pos f + α_m_neg f)
        (fun f ↦ α₁_pos f + α₁_neg f)
        (fun f ↦ faceHLLCNormalVel (P₀_pos f) (P₀_neg f) (α₀_pos f) (α₀_neg f)
          (v₀_pos f) (v₀_neg f) (n f))
        (fun f ↦ faceHLLCNormalVel (P_m_pos f) (P_m_neg f) (α_m_pos f) (α_m_neg f)
          (v_m_pos f) (v_m_neg f) (n f))
        (fun f ↦ faceHLLCNormalVel (P₁_pos f) (P₁_neg f) (α₁_pos f) (α₁_neg f)
          (v₁_pos f) (v₁_neg f) (n f))
        (fun f ↦ faceDeltaVelApprox (α_m_pos f) (α_m_neg f)
          (v₀_pos f) (v₁_pos f) (v₀_neg f) (v₁_neg f) (n f)) n v := by
  intro w c
  have hmaps : ∀ e ∈ F ×ˢ (Finset.univ : Finset (Fin 2)), halfEdgeVertex x₀ x₁ e ∈ V := by
    rintro ⟨f, k⟩ he; have hf : f ∈ F := (Finset.mem_product.mp he).1
    fin_cases k; { simpa using hx₀ f hf }; simpa using hx₁ f hf
  have hv_congr : ∀ x ∈ V, nodalLSQObj (incidentHalfEdges F x₀ x₁ x) w (fun e ↦ n e.1) c (v x) =
      ∑ e ∈ incidentHalfEdges F x₀ x₁ x,
        w e * (inner ℝ (v (halfEdgeVertex x₀ x₁ e)) (n e.1) - c e) ^ 2 := fun x _ ↦ by
    rw [nodalLSQObj_def]; refine Finset.sum_congr rfl fun e he ↦ ?_
    rw [incidentHalfEdges_def, Finset.mem_filter] at he; rw [he.2]
  rw [Finset.sum_congr rfl hv_congr]
  have hfib := Finset.sum_fiberwise_of_maps_to (s := F ×ˢ (Finset.univ : Finset (Fin 2)))
    (t := V) (g := halfEdgeVertex x₀ x₁) hmaps
    (fun e ↦ w e * (inner ℝ (v (halfEdgeVertex x₀ x₁ e)) (n e.1) - c e) ^ 2)
  simp only [← incidentHalfEdges_def] at hfib
  rw [hfib, Finset.sum_product, reducedLinearGlobalVelObj_def]
  refine Finset.sum_congr rfl fun f hf ↦ ?_; rw [Fin.sum_univ_two]
  have hw0 : w (f, 0) =
      ((1 / 6 : ℝ) * (α₀_pos f + α₀_neg f) + (1 / 3 : ℝ) * (α_m_pos f + α_m_neg f)) * L f := by
    dsimp only [w]; simp only [halfEdgeCornerVal_zero, ansEffImpedance_def]; ring
  have hw1 : w (f, 1) =
      ((1 / 6 : ℝ) * (α₁_pos f + α₁_neg f) + (1 / 3 : ℝ) * (α_m_pos f + α_m_neg f)) * L f := by
    dsimp only [w]; simp only [halfEdgeCornerVal_one, ansEffImpedance_def]; ring
  have hc0 : c (f, 0) = uncoupledFaceVelLeft (α₀_pos f + α₀_neg f) (α_m_pos f + α_m_neg f)
      (faceHLLCNormalVel (P₀_pos f) (P₀_neg f) (α₀_pos f) (α₀_neg f) (v₀_pos f) (v₀_neg f) (n f))
      (faceHLLCNormalVel (P_m_pos f) (P_m_neg f) (α_m_pos f) (α_m_neg f)
        (v_m_pos f) (v_m_neg f) (n f))
      (faceDeltaVelApprox (α_m_pos f) (α_m_neg f)
        (v₀_pos f) (v₁_pos f) (v₀_neg f) (v₁_neg f) (n f)) := by
    dsimp only [c]; simp only [halfEdgeCornerVal_zero]
    exact (uncoupledFaceVelLeft_eq_ansNormalVel (h0 f hf) (hm f hf)
      (v₀_pos f) (v_m_pos f) (v₁_pos f) (v₀_neg f) (v_m_neg f) (v₁_neg f) (n f)).symm
  have hc1 : c (f, 1) = uncoupledFaceVelRight (α₁_pos f + α₁_neg f) (α_m_pos f + α_m_neg f)
      (faceHLLCNormalVel (P₁_pos f) (P₁_neg f) (α₁_pos f) (α₁_neg f) (v₁_pos f) (v₁_neg f) (n f))
      (faceHLLCNormalVel (P_m_pos f) (P_m_neg f) (α_m_pos f) (α_m_neg f)
        (v_m_pos f) (v_m_neg f) (n f))
      (faceDeltaVelApprox (α_m_pos f) (α_m_neg f)
        (v₀_pos f) (v₁_pos f) (v₀_neg f) (v₁_neg f) (n f)) := by
    dsimp only [c]; simp only [halfEdgeCornerVal_one]
    exact (uncoupledFaceVelRight_eq_ansNormalVel (h1 f hf) (hm f hf)
      (v₀_pos f) (v_m_pos f) (v₁_pos f) (v₀_neg f) (v_m_neg f) (v₁_neg f) (n f)).symm
  simp only [halfEdgeVertex_zero, halfEdgeVertex_one, hw0, hw1, hc0, hc1]

/-- Unique characterization of global minimizers of the uncoupled linear-edge Simpson objective:
a velocity field minimizes `uncoupledLinearGlobalVelObj` if and only if at every mesh vertex
`x ∈ V`, `v x` equals the local augmented nodal solver velocity `ansVel`. -/
theorem uncoupledLinearGlobalVelObj_unique_minimizer_iff_ansVel
    {ι ν : Type*} [DecidableEq ν] (V : Finset ν) (F : Finset ι) (x₀ x₁ : ι → ν)
    (L : ι → ℝ) (n : ι → EuclideanSpace ℝ (Fin 2))
    (P₀_pos P_m_pos P₁_pos P₀_neg P_m_neg P₁_neg : ι → ℝ)
    (α₀_pos α_m_pos α₁_pos α₀_neg α_m_neg α₁_neg : ι → ℝ)
    (v₀_pos v_m_pos v₁_pos v₀_neg v_m_neg v₁_neg : ι → EuclideanSpace ℝ (Fin 2))
    (hx₀ : ∀ f ∈ F, x₀ f ∈ V) (hx₁ : ∀ f ∈ F, x₁ f ∈ V) (hL : ∀ f ∈ F, 0 < L f)
    (hα₀p : ∀ f ∈ F, 0 < α₀_pos f) (hαmp : ∀ f ∈ F, 0 < α_m_pos f)
    (hα₁p : ∀ f ∈ F, 0 < α₁_pos f) (hα₀n : ∀ f ∈ F, 0 < α₀_neg f)
    (hαmn : ∀ f ∈ F, 0 < α_m_neg f) (hα₁n : ∀ f ∈ F, 0 < α₁_neg f)
    (hnc : ∀ x ∈ V, ∃ e₁ ∈ incidentHalfEdges F x₀ x₁ x,
      ∃ e₂ ∈ incidentHalfEdges F x₀ x₁ x, n e₁.1 0 * n e₂.1 1 - n e₁.1 1 * n e₂.1 0 ≠ 0)
    (v : ν → EuclideanSpace ℝ (Fin 2)) :
    let vStar : ν → EuclideanSpace ℝ (Fin 2) := fun x ↦
      ansVel (incidentHalfEdges F x₀ x₁ x) (fun e ↦ (1 / 2 : ℝ) * L e.1) (fun e ↦ n e.1)
        (halfEdgeCornerVal P₀_pos P₁_pos) (fun e ↦ P_m_pos e.1)
        (halfEdgeCornerVal P₀_neg P₁_neg) (fun e ↦ P_m_neg e.1)
        (halfEdgeCornerVal α₀_pos α₁_pos) (fun e ↦ α_m_pos e.1)
        (halfEdgeCornerVal α₀_neg α₁_neg) (fun e ↦ α_m_neg e.1)
        (halfEdgeCornerVal v₀_pos v₁_pos) (fun e ↦ v_m_pos e.1) (halfEdgeCornerVal v₁_pos v₀_pos)
        (halfEdgeCornerVal v₀_neg v₁_neg) (fun e ↦ v_m_neg e.1) (halfEdgeCornerVal v₁_neg v₀_neg)
    let J := fun u ↦ uncoupledLinearGlobalVelObj F x₀ x₁ L
      (fun f ↦ α₀_pos f + α₀_neg f) (fun f ↦ α_m_pos f + α_m_neg f) (fun f ↦ α₁_pos f + α₁_neg f)
      (fun f ↦ faceHLLCNormalVel (P₀_pos f) (P₀_neg f) (α₀_pos f) (α₀_neg f)
        (v₀_pos f) (v₀_neg f) (n f))
      (fun f ↦ faceHLLCNormalVel (P_m_pos f) (P_m_neg f) (α_m_pos f) (α_m_neg f)
        (v_m_pos f) (v_m_neg f) (n f))
      (fun f ↦ faceHLLCNormalVel (P₁_pos f) (P₁_neg f) (α₁_pos f) (α₁_neg f)
        (v₁_pos f) (v₁_neg f) (n f))
      (fun f ↦ faceDeltaVelApprox (α_m_pos f) (α_m_neg f)
        (v₀_pos f) (v₁_pos f) (v₀_neg f) (v₁_neg f) (n f)) n u
    J vStar ≤ J v ∧ ((∀ w, J v ≤ J w) ↔ ∀ x ∈ V, v x = vStar x) := by
  intro vStar J
  have h0 : ∀ f ∈ F, α₀_pos f + α₀_neg f ≠ 0 := fun f hf ↦ (add_pos (hα₀p f hf) (hα₀n f hf)).ne'
  have hm : ∀ f ∈ F, α_m_pos f + α_m_neg f ≠ 0 := fun f hf ↦ (add_pos (hαmp f hf) (hαmn f hf)).ne'
  have h1 : ∀ f ∈ F, α₁_pos f + α₁_neg f ≠ 0 := fun f hf ↦ (add_pos (hα₁p f hf) (hα₁n f hf)).ne'
  have h0m : ∀ f ∈ F, (α₀_pos f + α₀_neg f) + 2 * (α_m_pos f + α_m_neg f) ≠ 0 :=
    fun f hf ↦ by linarith [hα₀p f hf, hα₀n f hf, hαmp f hf, hαmn f hf]
  have h1m : ∀ f ∈ F, (α₁_pos f + α₁_neg f) + 2 * (α_m_pos f + α_m_neg f) ≠ 0 :=
    fun f hf ↦ by linarith [hα₁p f hf, hα₁n f hf, hαmp f hf, hαmn f hf]
  let w : ι × Fin 2 → ℝ := fun e ↦ (1 / 2 : ℝ) * L e.1 *
    (ansEffImpedance (halfEdgeCornerVal α₀_pos α₁_pos e) (α_m_pos e.1) +
     ansEffImpedance (halfEdgeCornerVal α₀_neg α₁_neg e) (α_m_neg e.1))
  let c : ι × Fin 2 → ℝ := fun e ↦ ansNormalVel
    (ansEffPressure (halfEdgeCornerVal P₀_pos P₁_pos e) (P_m_pos e.1) (α_m_pos e.1)
      (halfEdgeCornerVal v₀_pos v₁_pos e) (v_m_pos e.1)
      (halfEdgeCornerVal v₁_pos v₀_pos e) (n e.1))
    (ansEffPressure (halfEdgeCornerVal P₀_neg P₁_neg e) (P_m_neg e.1) (α_m_neg e.1)
      (halfEdgeCornerVal v₀_neg v₁_neg e) (v_m_neg e.1)
      (halfEdgeCornerVal v₁_neg v₀_neg e) (-n e.1))
    (ansEffImpedance (halfEdgeCornerVal α₀_pos α₁_pos e) (α_m_pos e.1))
    (ansEffImpedance (halfEdgeCornerVal α₀_neg α₁_neg e) (α_m_neg e.1))
    (halfEdgeCornerVal v₀_pos v₁_pos e) (halfEdgeCornerVal v₀_neg v₁_neg e) (n e.1)
  let Jred := fun u ↦ reducedLinearGlobalVelObj F x₀ x₁ L
    (fun f ↦ α₀_pos f + α₀_neg f) (fun f ↦ α_m_pos f + α_m_neg f) (fun f ↦ α₁_pos f + α₁_neg f)
    (fun f ↦ faceHLLCNormalVel (P₀_pos f) (P₀_neg f) (α₀_pos f) (α₀_neg f)
      (v₀_pos f) (v₀_neg f) (n f))
    (fun f ↦ faceHLLCNormalVel (P_m_pos f) (P_m_neg f) (α_m_pos f) (α_m_neg f)
      (v_m_pos f) (v_m_neg f) (n f))
    (fun f ↦ faceHLLCNormalVel (P₁_pos f) (P₁_neg f) (α₁_pos f) (α₁_neg f)
      (v₁_pos f) (v₁_neg f) (n f))
    (fun f ↦ faceDeltaVelApprox (α_m_pos f) (α_m_neg f)
      (v₀_pos f) (v₁_pos f) (v₀_neg f) (v₁_neg f) (n f)) n u
  have hdecomp : ∀ u, ∑ x ∈ V, nodalLSQObj (incidentHalfEdges F x₀ x₁ x) w
      (fun e ↦ n e.1) c (u x) = Jred u := fun u ↦
    reducedLinearGlobalVelObj_eq_sum_vertex_nodalLSQObj V F x₀ x₁ L n
      P₀_pos P_m_pos P₁_pos P₀_neg P_m_neg P₁_neg α₀_pos α_m_pos α₁_pos α₀_neg α_m_neg α₁_neg
      v₀_pos v_m_pos v₁_pos v₀_neg v_m_neg v₁_neg hx₀ hx₁ h0 hm h1 u
  have hvx : ∀ x ∈ V, ∀ u : EuclideanSpace ℝ (Fin 2),
      nodalLSQObj (incidentHalfEdges F x₀ x₁ x) w (fun e ↦ n e.1) c (vStar x) ≤
        nodalLSQObj (incidentHalfEdges F x₀ x₁ x) w (fun e ↦ n e.1) c u ∧
      (nodalLSQObj (incidentHalfEdges F x₀ x₁ x) w (fun e ↦ n e.1) c u =
        nodalLSQObj (incidentHalfEdges F x₀ x₁ x) w (fun e ↦ n e.1) c (vStar x) ↔
          u = vStar x) := by
    intro x hx u
    have hinc : ∀ e ∈ incidentHalfEdges F x₀ x₁ x, e.1 ∈ F := fun e he ↦
      (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
    exact ansVel_lsq_min (fun e he ↦ mul_pos (by norm_num) (hL e.1 (hinc e he)))
      (fun ⟨f, k⟩ he ↦ by fin_cases k; { exact hα₀p f (hinc _ he) }; exact hα₁p f (hinc _ he))
      (fun e he ↦ hαmp e.1 (hinc e he))
      (fun ⟨f, k⟩ he ↦ by fin_cases k; { exact hα₀n f (hinc _ he) }; exact hα₁n f (hinc _ he))
      (fun e he ↦ hαmn e.1 (hinc e he)) (hnc x hx)
      (halfEdgeCornerVal v₀_pos v₁_pos) (fun e ↦ v_m_pos e.1) (halfEdgeCornerVal v₁_pos v₀_pos)
      (halfEdgeCornerVal v₀_neg v₁_neg) (fun e ↦ v_m_neg e.1) (halfEdgeCornerVal v₁_neg v₀_neg) u
  have hshift := uncoupledLinearGlobalVelObj_eq_reduced_add_const F x₀ x₁ L
    (fun f ↦ α₀_pos f + α₀_neg f) (fun f ↦ α_m_pos f + α_m_neg f) (fun f ↦ α₁_pos f + α₁_neg f)
    (fun f ↦ faceHLLCNormalVel (P₀_pos f) (P₀_neg f) (α₀_pos f) (α₀_neg f)
      (v₀_pos f) (v₀_neg f) (n f))
    (fun f ↦ faceHLLCNormalVel (P_m_pos f) (P_m_neg f) (α_m_pos f) (α_m_neg f)
      (v_m_pos f) (v_m_neg f) (n f))
    (fun f ↦ faceHLLCNormalVel (P₁_pos f) (P₁_neg f) (α₁_pos f) (α₁_neg f)
      (v₁_pos f) (v₁_neg f) (n f))
    (fun f ↦ faceDeltaVelApprox (α_m_pos f) (α_m_neg f)
      (v₀_pos f) (v₁_pos f) (v₀_neg f) (v₁_neg f) (n f)) n h0m h1m
  dsimp only at hshift
  have hminStar : ∀ q, J vStar ≤ J q := fun q ↦ by
    have hsum : Jred vStar ≤ Jred q := by
      rw [← hdecomp vStar, ← hdecomp q]; exact Finset.sum_le_sum fun x hx ↦ (hvx x hx (q x)).1
    linarith [hshift vStar, hshift q]
  refine ⟨hminStar v, ⟨fun hmin x hx ↦ ?_, fun heq q ↦ ?_⟩⟩
  · have hred_eq : Jred v = Jred vStar := by
      linarith [hmin vStar, hminStar v, hshift vStar, hshift v]
    rw [← hdecomp v, ← hdecomp vStar, ← sub_eq_zero, ← Finset.sum_sub_distrib] at hred_eq
    have hnonneg : ∀ y ∈ V, 0 ≤ nodalLSQObj (incidentHalfEdges F x₀ x₁ y) w (fun e ↦ n e.1)
        c (v y) - nodalLSQObj (incidentHalfEdges F x₀ x₁ y) w (fun e ↦ n e.1) c (vStar y) :=
      fun y hy ↦ sub_nonneg.mpr (hvx y hy (v y)).1
    exact (hvx x hx (v x)).2.mp
      (sub_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hred_eq x hx))
  · have hred_eq : Jred v = Jred vStar := by
      rw [← hdecomp v, ← hdecomp vStar]; exact Finset.sum_congr rfl fun x hx ↦ by rw [heq x hx]
    linarith [hshift v, hshift vStar, hminStar q]

end HalfEdgeAndVertexwise

/-! ### 4. Concrete Non-Degenerate 2x2 Periodic Witness -/

section Witness

/-- Concrete non-degenerate `2 × 2` periodic mesh witness (`4` vertices, `8` faces) verifying
`uncoupledLinearGlobalVelObj_unique_minimizer_iff_ansVel`, non-vanishing `faceDeltaVelApprox`,
strict optimality over zero velocity, and explicit `ansVel` recovery. -/
theorem uncoupledLinearGlobalVelObj_ansVel_witness :
    let V : Finset (Fin 4) := Finset.univ; let F : Finset (Fin 8) := Finset.univ
    let x₀ : Fin 8 → Fin 4 := ![0, 1, 2, 3, 0, 2, 1, 3]
    let x₁ : Fin 8 → Fin 4 := ![1, 0, 3, 2, 2, 0, 3, 1]
    let L : Fin 8 → ℝ := fun _ ↦ 1
    let n : Fin 8 → EuclideanSpace ℝ (Fin 2) := fun f ↦
      if (f : ℕ) < 4 then WithLp.toLp 2 ![0, 1] else WithLp.toLp 2 ![1, 0]
    let P₀_pos : Fin 8 → ℝ := fun f ↦ if f = 4 then 4 else 1
    let P_const : Fin 8 → ℝ := fun _ ↦ 1; let α_const : Fin 8 → ℝ := fun _ ↦ 1
    let v₀_pos : Fin 8 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let v_jump : Fin 8 → EuclideanSpace ℝ (Fin 2) :=
      fun f ↦ if f = 4 then WithLp.toLp 2 ![3, 0] else 0
    let v_neg : Fin 8 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    let vStar : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![WithLp.toLp 2 ![1 / 2, 0], 0, WithLp.toLp 2 ![1, 0], 0]
    let J := fun u ↦ uncoupledLinearGlobalVelObj F x₀ x₁ L
      (fun f ↦ α_const f + α_const f) (fun f ↦ α_const f + α_const f)
      (fun f ↦ α_const f + α_const f)
      (fun f ↦ faceHLLCNormalVel (P₀_pos f) (P_const f) (α_const f) (α_const f)
        (v₀_pos f) (v_neg f) (n f))
      (fun f ↦ faceHLLCNormalVel (P_const f) (P_const f) (α_const f) (α_const f)
        (v_jump f) (v_neg f) (n f))
      (fun f ↦ faceHLLCNormalVel (P_const f) (P_const f) (α_const f) (α_const f)
        (v_jump f) (v_neg f) (n f))
      (fun f ↦ faceDeltaVelApprox (α_const f) (α_const f)
        (v₀_pos f) (v_jump f) (v_neg f) (v_neg f) (n f)) n u
    faceDeltaVelApprox (α_const 4) (α_const 4) (v₀_pos 4) (v_jump 4)
        (v_neg 4) (v_neg 4) (n 4) = 3 / 2 ∧
      (∀ x ∈ V, vStar x = ansVel (incidentHalfEdges F x₀ x₁ x)
        (fun e ↦ (1 / 2 : ℝ) * L e.1) (fun e ↦ n e.1)
        (halfEdgeCornerVal P₀_pos P_const) (fun e ↦ P_const e.1)
        (halfEdgeCornerVal P_const P_const) (fun e ↦ P_const e.1)
        (halfEdgeCornerVal α_const α_const) (fun e ↦ α_const e.1)
        (halfEdgeCornerVal α_const α_const) (fun e ↦ α_const e.1)
        (halfEdgeCornerVal v₀_pos v_jump) (fun e ↦ v_jump e.1) (halfEdgeCornerVal v_jump v₀_pos)
        (halfEdgeCornerVal v_neg v_neg) (fun e ↦ v_neg e.1) (halfEdgeCornerVal v_neg v_neg)) ∧
      (∀ w, J vStar ≤ J w) ∧ J vStar < J (fun _ ↦ 0) := by
  intro V F x₀ x₁ L n P₀_pos P_const α_const v₀_pos v_jump v_neg vStar J
  have hdv : faceDeltaVelApprox (α_const 4) (α_const 4) (v₀_pos 4) (v_jump 4)
      (v_neg 4) (v_neg 4) (n 4) = 3 / 2 := by
    rw [faceDeltaVelApprox_def, PiLp.inner_apply, Fin.sum_univ_two]
    simp [α_const, v₀_pos, v_jump, v_neg, n]; norm_num
  have hnc : ∀ x ∈ V, ∃ e₁ ∈ incidentHalfEdges F x₀ x₁ x,
      ∃ e₂ ∈ incidentHalfEdges F x₀ x₁ x, n e₁.1 0 * n e₂.1 1 - n e₁.1 1 * n e₂.1 0 ≠ 0 := by
    intro x _; fin_cases x
    · refine ⟨(0, 0), ?_, (4, 0), ?_, by simp [n]⟩ <;> simp [incidentHalfEdges_def, F, x₀, x₁]
    · refine ⟨(1, 0), ?_, (6, 0), ?_, by simp [n]⟩ <;> simp [incidentHalfEdges_def, F, x₀, x₁]
    · refine ⟨(2, 0), ?_, (5, 0), ?_, by simp [n]⟩ <;> simp [incidentHalfEdges_def, F, x₀, x₁]
    · refine ⟨(3, 0), ?_, (7, 0), ?_, by simp [n]⟩ <;> simp [incidentHalfEdges_def, F, x₀, x₁]
  have hpos : ∀ f ∈ F, (0 : ℝ) < 1 := fun _ _ ↦ by norm_num
  have hαh : ∀ e : Fin 8 × Fin 2, e ∈ F ×ˢ (Finset.univ : Finset (Fin 2)) →
      0 < halfEdgeCornerVal α_const α_const e := fun ⟨f, k⟩ _ ↦ by fin_cases k <;> simp [α_const]
  have hmin_iff := uncoupledLinearGlobalVelObj_unique_minimizer_iff_ansVel V F x₀ x₁ L n
    P₀_pos P_const P_const P_const P_const P_const α_const α_const α_const α_const α_const α_const
    v₀_pos v_jump v_jump v_neg v_neg v_neg
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    hpos hpos hpos hpos hpos hpos hpos hnc vStar
  have hbal : ∀ x ∈ V, vStar x = ansVel (incidentHalfEdges F x₀ x₁ x)
      (fun e ↦ (1 / 2 : ℝ) * L e.1) (fun e ↦ n e.1)
      (halfEdgeCornerVal P₀_pos P_const) (fun e ↦ P_const e.1)
      (halfEdgeCornerVal P_const P_const) (fun e ↦ P_const e.1)
      (halfEdgeCornerVal α_const α_const) (fun e ↦ α_const e.1)
      (halfEdgeCornerVal α_const α_const) (fun e ↦ α_const e.1)
      (halfEdgeCornerVal v₀_pos v_jump) (fun e ↦ v_jump e.1) (halfEdgeCornerVal v_jump v₀_pos)
      (halfEdgeCornerVal v_neg v_neg) (fun e ↦ v_neg e.1) (halfEdgeCornerVal v_neg v_neg) := by
    intro x hx
    have hinc : ∀ e ∈ incidentHalfEdges F x₀ x₁ x, e.1 ∈ F := fun e he ↦
      (Finset.mem_product.mp (Finset.mem_filter.mp he).1).1
    rw [← ansBalance_iff_ansVel (fun e he ↦ mul_pos (by norm_num) (hpos e.1 (hinc e he)))
      (fun e he ↦ hαh e (Finset.mem_filter.mp he).1) (fun _ _ ↦ by norm_num)
      (fun e he ↦ hαh e (Finset.mem_filter.mp he).1) (fun _ _ ↦ by norm_num) (hnc x hx),
      ansBalance_def, incidentHalfEdges_def]
    ext i
    have hsum_e2 : ∀ (s : Finset (Fin 8 × Fin 2))
        (g : Fin 8 × Fin 2 → EuclideanSpace ℝ (Fin 2)) (k : Fin 2),
        (∑ e ∈ s, g e) k = ∑ e ∈ s, g e k := by
      intro s g k; classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsum_e2, Finset.sum_filter, Finset.sum_product]
    fin_cases x <;> fin_cases i <;>
      simp [F, Fin.sum_univ_eight, Fin.sum_univ_two, ansHalfPressureLeft_def,
        ansVelCorrection_def, PiLp.inner_apply, x₀, x₁, n, P₀_pos, P_const, α_const,
        v₀_pos, v_jump, v_neg, vStar] <;> norm_num
  have hmin_vStar : ∀ w, J vStar ≤ J w := hmin_iff.2.mpr hbal
  refine ⟨hdv, hbal, hmin_vStar, lt_of_le_of_ne (hmin_vStar _) fun heq ↦ ?_⟩
  have hzero_min : ∀ w, J (fun _ ↦ 0) ≤ J w := fun w ↦ by rw [← heq]; exact hmin_vStar w
  have hmin0 := (uncoupledLinearGlobalVelObj_unique_minimizer_iff_ansVel V F x₀ x₁ L n
    P₀_pos P_const P_const P_const P_const P_const α_const α_const α_const α_const α_const α_const
    v₀_pos v_jump v_jump v_neg v_neg v_neg
    (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
    hpos hpos hpos hpos hpos hpos hpos hnc (fun _ ↦ 0)).2.mp hzero_min
  have h0_eq : (0 : EuclideanSpace ℝ (Fin 2)) = vStar 0 := by
    rw [hmin0 0 (Finset.mem_univ 0), hbal 0 (Finset.mem_univ 0)]
  have hcoord := congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h0_eq
  simp [vStar] at hcoord

end Witness

end LagrangianMCV

end Papers.arxiv_2605_04660

end
