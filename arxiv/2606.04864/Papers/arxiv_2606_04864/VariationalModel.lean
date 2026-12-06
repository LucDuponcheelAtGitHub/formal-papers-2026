module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingjie Zhou, Shubin Fu, Eric Tsz Shun
   Chung, "An algebraic multiscale preconditioner for large sparse SPD matrices",
   arXiv:2606.04864, https://arxiv.org/abs/2606.04864v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.FiniteElement.StiffnessMatrix.Basic
public import PaperLib.NumericalAnalysis.LinearAlgebra.RitzProjection
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LaxMilgram
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-!
# SPD Linear Systems, Elliptic Variational Models, and Darcy Flux Discretizations

This module formalizes the foundational linear-algebraic, variational, finite-element, and
Darcy-flow discretization models under standard Lean axioms for *An algebraic multiscale
preconditioner for large sparse SPD matrices* (Yingjie Zhou, Shubin Fu, and Eric Tsz Shun Chung,
`arXiv:2606.04864`):

1. **Symmetric positive definite linear systems and quadratic energy minimization**:
   the inverse solution operator `spdSolution A f = A⁻¹ *ᵥ f`, unique solvability of `A *ᵥ u = f`
   for `A.PosDef`, the quadratic system energy
   `systemEnergy A f u = (1 / 2) * (u ⬝ᵥ A *ᵥ u) - f ⬝ᵥ u`, the exact completion-of-the-square
   identity, and unique global minimization of `systemEnergy`.
2. **Elliptic Hilbert-space variational problems and Galerkin discretization**:
   the Lax–Milgram solution operator `variationalSolution ha l` on a real Hilbert space `V`,
   unique solvability and `‖l‖ / α` stability, the discrete load vector `galerkinLoad l Φ`,
   symmetric positive definiteness of `Matrix.galerkinStiffness a.toLinearMap₁₂ Φ` for coercive
   symmetric forms and linearly independent bases, equivalence between the matrix system `A u = f`
   and the discrete Galerkin problem, Galerkin orthogonality, and Céa's best-approximation bound.
3. **Steady-state heterogeneous diffusion bilinear form on Euclidean domains**:
   the spatial gradient `spatialGrad u x`, the diffusion bilinear form
   `diffusionBilinear Ω κ p v = ∫ x in Ω, ∇p(x) ⬝ᵥ (κ(x) *ᵥ ∇v(x))`, the distributed source
   functional `diffusionSource Ω f v = ∫ x in Ω, f(x) v(x)`, symmetry, positive semidefiniteness,
   the two-sided contrast sandwich bound under uniform positive-definite permeability bounds
   `[κ_min, κ_max]`, and exact coordinate-gradient and volume evaluation on `unitCube3D`.
4. **Mixed saddle-point velocity elimination and algebraic Darcy conductance M-matrices**:
   the Schur-complement pressure matrix `mixedPressureMatrix M B = B * M⁻¹ * Bᵀ`, equivalence of
   the mixed Darcy saddle-point system with velocity elimination, positive definiteness under
   `M.PosDef` and `Function.Injective Bᵀ.mulVec`, and the two-point Darcy conductance stiffness
   matrix `darcyConductanceMatrix c b` with symmetry, nonpositive off-diagonals, row sums equal to
   boundary conductances `b`, exact edge-plus-boundary quadratic energy decomposition, positive
   semidefiniteness, and positive definiteness under positive boundary conductances or positive
   conductance-graph connectivity to an anchored boundary node.

## Main declarations

- **SPD linear systems and energy**:
  `Papers.arxiv_2606_04864.spdSolution`,
  `Papers.arxiv_2606_04864.mulVec_spdSolution`,
  `Papers.arxiv_2606_04864.mulVec_eq_iff_eq_spdSolution`,
  `Papers.arxiv_2606_04864.existsUnique_spd_linear_system`,
  `Papers.arxiv_2606_04864.systemEnergy`,
  `Papers.arxiv_2606_04864.systemEnergy_sub_spdSolution`,
  `Papers.arxiv_2606_04864.isLeast_systemEnergy_spdSolution`,
  `Papers.arxiv_2606_04864.systemEnergy_eq_min_iff`.
- **Elliptic variational problem and Galerkin discretization**:
  `Papers.arxiv_2606_04864.variationalSolution`,
  `Papers.arxiv_2606_04864.variationalSolution_spec`,
  `Papers.arxiv_2606_04864.existsUnique_variational_problem`,
  `Papers.arxiv_2606_04864.variationalSolution_eq_iff`,
  `Papers.arxiv_2606_04864.norm_variationalSolution_le`,
  `Papers.arxiv_2606_04864.galerkinLoad`,
  `Papers.arxiv_2606_04864.posDef_galerkinStiffness_of_isCoercive`,
  `Papers.arxiv_2606_04864.galerkinStiffness_mulVec_eq_galerkinLoad_iff`,
  `Papers.arxiv_2606_04864.galerkin_orthogonality`,
  `Papers.arxiv_2606_04864.cea_best_approximation`.
- **Heterogeneous diffusion on Euclidean domains**:
  `Papers.arxiv_2606_04864.spatialGrad`,
  `Papers.arxiv_2606_04864.diffusionBilinear`,
  `Papers.arxiv_2606_04864.diffusionSource`,
  `Papers.arxiv_2606_04864.diffusionBilinear_symm`,
  `Papers.arxiv_2606_04864.diffusionBilinear_self_nonneg`,
  `Papers.arxiv_2606_04864.diffusionBilinear_contrast_sandwich`,
  `Papers.arxiv_2606_04864.diffusionBilinear_contrast_sandwich_of_measurable`,
  `Papers.arxiv_2606_04864.unitCube3D`,
  `Papers.arxiv_2606_04864.spatialGrad_coord_zero`,
  `Papers.arxiv_2606_04864.unitCube3D_volume_eq_one`,
  `Papers.arxiv_2606_04864.diffusionBilinear_unitCube3D_coord_zero`.
- **Mixed saddle-point elimination and Darcy conductance M-matrices**:
  `Papers.arxiv_2606_04864.mixedPressureMatrix`,
  `Papers.arxiv_2606_04864.mixed_velocity_elimination_iff`,
  `Papers.arxiv_2606_04864.posDef_mixedPressureMatrix`,
  `Papers.arxiv_2606_04864.darcyConductanceMatrix`,
  `Papers.arxiv_2606_04864.isSymm_darcyConductanceMatrix`,
  `Papers.arxiv_2606_04864.darcyConductanceMatrix_offDiag_nonpos`,
  `Papers.arxiv_2606_04864.darcyConductanceMatrix_rowSum_eq`,
  `Papers.arxiv_2606_04864.darcyConductanceMatrix_rowSum_nonneg`,
  `Papers.arxiv_2606_04864.energyQuad_darcyConductanceMatrix`,
  `Papers.arxiv_2606_04864.posSemidef_darcyConductanceMatrix`,
  `Papers.arxiv_2606_04864.posDef_darcyConductanceMatrix_of_pos_boundary`,
  `Papers.arxiv_2606_04864.ConductanceAdj`,
  `Papers.arxiv_2606_04864.ConductanceConnected`,
  `Papers.arxiv_2606_04864.posDef_darcyConductanceMatrix_of_connected`,
  `Papers.arxiv_2606_04864.exists_darcyConductanceMatrix_connected_fin_three`.

## Source correspondence

- `main-text.tex`, Section 1 (Introduction, lines 156–168): SPD linear system `A u = f`,
  unique solvability, and associated quadratic energy minimization.
- `main-text.tex`, Section 2 (Problem setting, lines 237–276): Hilbert-space elliptic
  variational formulation, heterogeneous steady-state diffusion bilinear form and source
  functional, and Galerkin discretization to `A u = f`.
- `main-text.tex`, Section 5 (Numerical Experiments, lines 656–678): steady-state diffusion /
  Darcy flow on the unit cube `Ω = [0, 1]^3`, mixed saddle-point velocity elimination to the SPD
  pressure system, and two-point Darcy flux / conductance SPD M-matrices.

## Formalization Notes

None.
-/

public section

open scoped Matrix InnerProductSpace RealInnerProductSpace
open MeasureTheory

namespace Papers.arxiv_2606_04864

/-! ### 1. Symmetric Positive Definite Linear Systems and Quadratic Energy -/

section SpdLinearSystem

variable {I : Type*} [Fintype I]

private lemma isSymm_dotProduct_mulVec_comm {A : Matrix I I ℝ} (hA : A.IsSymm) (u v : I → ℝ) :
    dotProduct u (A *ᵥ v) = dotProduct v (A *ᵥ u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, hA.eq, dotProduct_comm]

section Decidable

variable [DecidableEq I]

/-- Solution map `u = A⁻¹ *ᵥ f` associated with a square real system matrix `A` and source vector
`f`. When `A` is symmetric positive definite, this is the unique solution of `A *ᵥ u = f`. -/
noncomputable def spdSolution (A : Matrix I I ℝ) (f : I → ℝ) : I → ℝ :=
  A⁻¹ *ᵥ f

/-- Definitional unfolding of `spdSolution`. -/
theorem spdSolution_def (A : Matrix I I ℝ) (f : I → ℝ) :
    spdSolution A f = A⁻¹ *ᵥ f := by
  rfl

/-- `spdSolution` maps the zero right-hand side vector to `0`. -/
@[simp, grind =]
theorem spdSolution_zero_right (A : Matrix I I ℝ) :
    spdSolution A 0 = 0 := by
  simp [spdSolution_def]

/-- `spdSolution` is additive in the right-hand side source vector `f`. -/
@[simp, grind =]
theorem spdSolution_add (A : Matrix I I ℝ) (f₁ f₂ : I → ℝ) :
    spdSolution A (f₁ + f₂) = spdSolution A f₁ + spdSolution A f₂ := by
  rw [spdSolution_def, spdSolution_def, spdSolution_def, Matrix.mulVec_add]

/-- `spdSolution` commutes with real scalar multiplication in the right-hand side vector `f`. -/
@[simp, grind =]
theorem spdSolution_smul (A : Matrix I I ℝ) (r : ℝ) (f : I → ℝ) :
    spdSolution A (r • f) = r • spdSolution A f := by
  rw [spdSolution_def, spdSolution_def, Matrix.mulVec_smul]

/-- `spdSolution` commutes with negation in the right-hand side vector `f`. -/
@[simp, grind =]
theorem spdSolution_neg (A : Matrix I I ℝ) (f : I → ℝ) :
    spdSolution A (-f) = -spdSolution A f := by
  rw [spdSolution_def, spdSolution_def, Matrix.mulVec_neg]

/-- For a symmetric positive definite matrix `A`, `spdSolution A f` satisfies `A *ᵥ u = f`. -/
@[simp, grind =]
theorem mulVec_spdSolution {A : Matrix I I ℝ} (hA : A.PosDef) (f : I → ℝ) :
    A *ᵥ spdSolution A f = f := by
  rw [spdSolution_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mulVec]

/-- Left-inverse identity `spdSolution A (A *ᵥ u) = u` for symmetric positive definite `A`. -/
@[simp, grind =]
theorem spdSolution_mulVec {A : Matrix I I ℝ} (hA : A.PosDef) (u : I → ℝ) :
    spdSolution A (A *ᵥ u) = u := by
  rw [spdSolution_def, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mulVec]

/-- Characterization of solutions to `A *ᵥ u = f` for a symmetric positive definite matrix `A`:
`A *ᵥ u = f` holds if and only if `u = spdSolution A f`. -/
theorem mulVec_eq_iff_eq_spdSolution {A : Matrix I I ℝ} (hA : A.PosDef) (u f : I → ℝ) :
    A *ᵥ u = f ↔ u = spdSolution A f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ mulVec_spdSolution hA f⟩
  rw [← h, spdSolution_mulVec hA]

end Decidable

/-- Unique solvability of the linear system `A *ᵥ u = f` for any symmetric positive definite
matrix `A`. -/
theorem existsUnique_spd_linear_system {A : Matrix I I ℝ} (hA : A.PosDef) (f : I → ℝ) :
    ∃! u : I → ℝ, A *ᵥ u = f := by
  classical
  refine ⟨spdSolution A f, mulVec_spdSolution hA f, fun u hu ↦ ?_⟩
  exact (mulVec_eq_iff_eq_spdSolution hA u f).mp hu

/-- Quadratic energy functional `J(u) = (1 / 2) * (u ⬝ᵥ A *ᵥ u) - f ⬝ᵥ u` associated with the
symmetric linear system `A *ᵥ u = f`. -/
noncomputable def systemEnergy (A : Matrix I I ℝ) (f u : I → ℝ) : ℝ :=
  (1 / 2 : ℝ) * Matrix.energyQuad A u - dotProduct f u

/-- Definitional unfolding of `systemEnergy`. -/
theorem systemEnergy_def (A : Matrix I I ℝ) (f u : I → ℝ) :
    systemEnergy A f u = (1 / 2 : ℝ) * Matrix.energyQuad A u - dotProduct f u := by
  rfl

/-- At the zero vector, `systemEnergy A f 0 = 0`. -/
@[simp, grind =]
theorem systemEnergy_zero (A : Matrix I I ℝ) (f : I → ℝ) :
    systemEnergy A f 0 = 0 := by
  rw [systemEnergy_def, Matrix.energyQuad_zero, dotProduct_zero, mul_zero, sub_self]

section EnergyMinimization

variable [DecidableEq I]

/-- Completion-of-the-square identity for `systemEnergy`: for a symmetric positive definite matrix
`A`, `systemEnergy A f v - systemEnergy A f (spdSolution A f)` equals
`(1 / 2) * Matrix.energyQuad A (v - spdSolution A f)`. -/
theorem systemEnergy_sub_spdSolution {A : Matrix I I ℝ} (hA : A.PosDef) (f v : I → ℝ) :
    systemEnergy A f v - systemEnergy A f (spdSolution A f) =
      (1 / 2 : ℝ) * Matrix.energyQuad A (v - spdSolution A f) := by
  let u := spdSolution A f
  have hAu : A *ᵥ u = f := mulVec_spdSolution hA f
  have hsym : A.IsSymm := hA.isHermitian.isSymm
  rw [systemEnergy_def, systemEnergy_def, Matrix.energyQuad_sub hsym v u]
  have hfv : dotProduct f v = dotProduct v (A *ᵥ u) := by
    rw [← hAu, dotProduct_comm]
  have hfu : dotProduct f u = Matrix.energyQuad A u := by
    rw [← hAu, dotProduct_comm, Matrix.energyQuad_apply]
  rw [hfv, hfu]
  ring

/-- Value of `systemEnergy` at the exact solution `spdSolution A f`:
`systemEnergy A f (spdSolution A f) = -(1 / 2) * Matrix.energyQuad A (spdSolution A f)`. -/
theorem systemEnergy_spdSolution {A : Matrix I I ℝ} (hA : A.PosDef) (f : I → ℝ) :
    systemEnergy A f (spdSolution A f) =
      -(1 / 2 : ℝ) * Matrix.energyQuad A (spdSolution A f) := by
  have h0 := systemEnergy_sub_spdSolution hA f 0
  rw [systemEnergy_zero, zero_sub, zero_sub, Matrix.energyQuad_neg] at h0
  linarith

/-- For a symmetric positive definite matrix `A`, `spdSolution A f` minimizes `systemEnergy A f`
over all vectors `v : I → ℝ`. -/
theorem systemEnergy_spdSolution_le {A : Matrix I I ℝ} (hA : A.PosDef) (f v : I → ℝ) :
    systemEnergy A f (spdSolution A f) ≤ systemEnergy A f v := by
  have hdiff := systemEnergy_sub_spdSolution hA f v
  have hnn : 0 ≤ Matrix.energyQuad A (v - spdSolution A f) := hA.energyQuad_nonneg _
  linarith

/-- `IsLeast` variational characterization of `spdSolution A f` as the global minimizer of the
quadratic energy `systemEnergy A f` over `I → ℝ`. -/
theorem isLeast_systemEnergy_spdSolution {A : Matrix I I ℝ} (hA : A.PosDef) (f : I → ℝ) :
    IsLeast (Set.range (systemEnergy A f)) (systemEnergy A f (spdSolution A f)) :=
  ⟨⟨spdSolution A f, rfl⟩, fun _ ⟨v, hv⟩ ↦ hv ▸ systemEnergy_spdSolution_le hA f v⟩

/-- Strict uniqueness of the energy minimizer: for symmetric positive definite `A`,
`systemEnergy A f v = systemEnergy A f (spdSolution A f)` holds if and only if
`v = spdSolution A f`. -/
theorem systemEnergy_eq_min_iff {A : Matrix I I ℝ} (hA : A.PosDef) (f v : I → ℝ) :
    systemEnergy A f v = systemEnergy A f (spdSolution A f) ↔ v = spdSolution A f := by
  refine ⟨fun heq ↦ ?_, fun hv ↦ by rw [hv]⟩
  have hdiff := systemEnergy_sub_spdSolution hA f v
  rw [heq, sub_self] at hdiff
  have hquad : Matrix.energyQuad A (v - spdSolution A f) = 0 := by linarith
  have hsub_zero : v - spdSolution A f = 0 := by
    by_contra hne
    exact (hA.energyQuad_pos hne).ne' hquad
  exact sub_eq_zero.mp hsub_zero

end EnergyMinimization

end SpdLinearSystem

/-! ### 2. Elliptic Variational Problem and Galerkin Discretization -/

section VariationalAndGalerkin

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section HilbertSpace

variable [CompleteSpace V] {a : V →L[ℝ] V →L[ℝ] ℝ}

/-- Lax–Milgram solution `p ∈ V` of the abstract elliptic variational problem
`∀ v : V, a p v = l v` for a coercive continuous bilinear form `a` and continuous linear functional
`l` on a real Hilbert space `V`. -/
noncomputable def variationalSolution (ha : IsCoercive a) (l : V →L[ℝ] ℝ) : V :=
  ha.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ V).symm l)

/-- Definitional unfolding of `variationalSolution`. -/
theorem variationalSolution_def (ha : IsCoercive a) (l : V →L[ℝ] ℝ) :
    variationalSolution ha l =
      ha.continuousLinearEquivOfBilin.symm ((InnerProductSpace.toDual ℝ V).symm l) := by
  rfl

/-- `variationalSolution ha l` satisfies the variational identity
`a (variationalSolution ha l) v = l v` for every test vector `v : V`. -/
@[simp, grind =]
theorem variationalSolution_spec (ha : IsCoercive a) (l : V →L[ℝ] ℝ) (v : V) :
    a (variationalSolution ha l) v = l v := by
  rw [variationalSolution_def, ← ha.continuousLinearEquivOfBilin_apply,
    ContinuousLinearEquiv.apply_symm_apply, InnerProductSpace.toDual_symm_apply]

/-- `variationalSolution ha` maps the zero functional to `0`. -/
@[simp, grind =]
theorem variationalSolution_zero (ha : IsCoercive a) :
    variationalSolution ha 0 = 0 := by
  simp [variationalSolution_def]

/-- `variationalSolution ha` is additive in the load functional `l`. -/
@[simp, grind =]
theorem variationalSolution_add (ha : IsCoercive a) (l₁ l₂ : V →L[ℝ] ℝ) :
    variationalSolution ha (l₁ + l₂) = variationalSolution ha l₁ + variationalSolution ha l₂ := by
  simp [variationalSolution_def]

/-- `variationalSolution ha` commutes with scalar multiplication in the load functional `l`. -/
@[simp, grind =]
theorem variationalSolution_smul (ha : IsCoercive a) (r : ℝ) (l : V →L[ℝ] ℝ) :
    variationalSolution ha (r • l) = r • variationalSolution ha l := by
  simp [variationalSolution_def]

/-- Characterization of the Lax–Milgram variational solution: `(∀ v : V, a p v = l v)` holds if and
only if `p = variationalSolution ha l`. -/
theorem variationalSolution_eq_iff (ha : IsCoercive a) (l : V →L[ℝ] ℝ) (p : V) :
    (∀ v : V, a p v = l v) ↔ p = variationalSolution ha l := by
  refine ⟨fun hp ↦ ?_, fun hp v ↦ hp ▸ variationalSolution_spec ha l v⟩
  have hkey : (InnerProductSpace.toDual ℝ V).symm l = ha.continuousLinearEquivOfBilin p := by
    refine ha.unique_continuousLinearEquivOfBilin fun w ↦ ?_
    rw [InnerProductSpace.toDual_symm_apply, hp w]
  rw [variationalSolution_def, hkey, ContinuousLinearEquiv.symm_apply_apply]

/-- Existence and uniqueness for the abstract elliptic variational problem `∀ v : V, a p v = l v`
under Lax–Milgram coercivity `IsCoercive a`. -/
theorem existsUnique_variational_problem (ha : IsCoercive a) (l : V →L[ℝ] ℝ) :
    ∃! p : V, ∀ v : V, a p v = l v :=
  ⟨variationalSolution ha l, variationalSolution_spec ha l,
    fun p hp ↦ (variationalSolution_eq_iff ha l p).mp hp⟩

/-- Elliptic `‖l‖ / α` stability estimate for `variationalSolution ha l` when `a` has coercivity
constant `α > 0` (`∀ v, α * ‖v‖ ^ 2 ≤ a v v`). -/
theorem norm_variationalSolution_le (ha : IsCoercive a) (l : V →L[ℝ] ℝ) {α : ℝ} (hα : 0 < α)
    (hcoer : ∀ v : V, α * ‖v‖ ^ 2 ≤ a v v) :
    ‖variationalSolution ha l‖ ≤ ‖l‖ / α := by
  let p := variationalSolution ha l
  by_cases hp : p = 0
  · simp [p, hp, div_nonneg (norm_nonneg l) hα.le]
  · have hp_pos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have h1 : α * ‖p‖ ^ 2 ≤ ‖l‖ * ‖p‖ := by
      calc α * ‖p‖ ^ 2 ≤ a p p := hcoer p
        _ = l p := variationalSolution_spec ha l p
        _ ≤ |l p| := le_abs_self _
        _ = ‖l p‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖l‖ * ‖p‖ := l.le_opNorm p
    have h2 : α * ‖p‖ ≤ ‖l‖ := by
      refine le_of_mul_le_mul_right ?_ hp_pos
      simpa [sq, mul_assoc] using h1
    rwa [le_div_iff₀ hα, mul_comm]

end HilbertSpace

section GalerkinDiscretization

variable {I : Type*}

/-- Discrete Galerkin load vector `f_i = l (Φ i)` associated with a continuous linear functional
`l : V →L[ℝ] ℝ` and basis family `Φ : I → V`. -/
def galerkinLoad (l : V →L[ℝ] ℝ) (Φ : I → V) : I → ℝ :=
  fun i ↦ l (Φ i)

/-- Definitional unfolding of `galerkinLoad`. -/
theorem galerkinLoad_def (l : V →L[ℝ] ℝ) (Φ : I → V) :
    galerkinLoad l Φ = fun i ↦ l (Φ i) := by
  rfl

/-- Coordinate evaluation of `galerkinLoad`. -/
@[simp, grind =]
theorem galerkinLoad_apply (l : V →L[ℝ] ℝ) (Φ : I → V) (i : I) :
    galerkinLoad l Φ i = l (Φ i) := by
  rfl

/-- `galerkinLoad` maps the zero functional to `0`. -/
@[simp, grind =]
theorem galerkinLoad_zero (Φ : I → V) :
    galerkinLoad (0 : V →L[ℝ] ℝ) Φ = 0 := by
  rfl

/-- `galerkinLoad` is additive in the functional `l`. -/
@[simp, grind =]
theorem galerkinLoad_add (l₁ l₂ : V →L[ℝ] ℝ) (Φ : I → V) :
    galerkinLoad (l₁ + l₂) Φ = galerkinLoad l₁ Φ + galerkinLoad l₂ Φ := by
  rfl

/-- `galerkinLoad` commutes with scalar multiplication in `l`. -/
@[simp, grind =]
theorem galerkinLoad_smul (r : ℝ) (l : V →L[ℝ] ℝ) (Φ : I → V) :
    galerkinLoad (r • l) Φ = r • galerkinLoad l Φ := by
  rfl

/-- If `a : V →L[ℝ] V →L[ℝ] ℝ` is symmetric and coercive (`IsCoercive a`) and `Φ : I → V` is a
finite linearly independent family over `ℝ`, then the Galerkin stiffness matrix
`Matrix.galerkinStiffness a.toLinearMap₁₂ Φ` is symmetric positive definite (`PosDef`). -/
theorem posDef_galerkinStiffness_of_isCoercive [Finite I] {a : V →L[ℝ] V →L[ℝ] ℝ} {Φ : I → V}
    (hsym : ∀ u v : V, a u v = a v u) (ha : IsCoercive a) (hli : LinearIndependent ℝ Φ) :
    (Matrix.galerkinStiffness a.toLinearMap₁₂ Φ).PosDef := by
  obtain ⟨α, hα, hcoer⟩ := ha
  refine Matrix.posDef_galerkinStiffness hli
    (fun u _ v _ ↦ hsym u v) hα (fun w _ ↦ ?_)
  simpa [sq, mul_assoc] using hcoer w

section FintypeGalerkin

variable [Fintype I]

/-- Equivalence between the discrete matrix linear system
`Matrix.galerkinStiffness a.toLinearMap₁₂ Φ *ᵥ u = galerkinLoad l Φ` and the Galerkin variational
equation `∀ v ∈ Submodule.span ℝ (Set.range Φ), a (∑ j, u j • Φ j) v = l v`. -/
theorem galerkinStiffness_mulVec_eq_galerkinLoad_iff (a : V →L[ℝ] V →L[ℝ] ℝ) (l : V →L[ℝ] ℝ)
    (Φ : I → V) (u : I → ℝ) :
    Matrix.galerkinStiffness a.toLinearMap₁₂ Φ *ᵥ u = galerkinLoad l Φ ↔
      ∀ v ∈ Submodule.span ℝ (Set.range Φ), a (∑ j, u j • Φ j) v = l v := by
  refine ⟨fun h v hv ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
    · rintro _ ⟨i, rfl⟩
      have hi := congrFun h i
      rw [Matrix.mulVec_galerkinStiffness_apply, galerkinLoad_apply] at hi
      exact hi
    · simp
    · intro x y _ _ hx hy
      rw [map_add, map_add, hx, hy]
    · intro r x _ hx
      rw [map_smul, map_smul, hx]
  · rw [Matrix.mulVec_galerkinStiffness_apply, galerkinLoad_apply]
    exact h (Φ i) (Submodule.subset_span ⟨i, rfl⟩)

/-- **Galerkin orthogonality**: when `u` solves the discrete Galerkin system
`Matrix.galerkinStiffness a.toLinearMap₁₂ Φ *ᵥ u = galerkinLoad l Φ`, the discretization error
`variationalSolution ha l - ∑ j, u j • Φ j` is `a`-orthogonal to
`Submodule.span ℝ (Set.range Φ)`. -/
theorem galerkin_orthogonality [CompleteSpace V] {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (l : V →L[ℝ] ℝ) (Φ : I → V) {u : I → ℝ}
    (hu : Matrix.galerkinStiffness a.toLinearMap₁₂ Φ *ᵥ u = galerkinLoad l Φ) :
    ∀ v ∈ Submodule.span ℝ (Set.range Φ),
      a (variationalSolution ha l - ∑ j, u j • Φ j) v = 0 := by
  intro v hv
  have hdisc := (galerkinStiffness_mulVec_eq_galerkinLoad_iff a l Φ u).mp hu v hv
  rw [ContinuousLinearMap.map_sub₂, variationalSolution_spec ha l v, hdisc, sub_self]

/-- **Céa's lemma (best-approximation bound)**: for any coercive continuous bilinear form `a` with
coercivity constant `α > 0` (`∀ w, α * ‖w‖ ^ 2 ≤ a w w`) and discrete Galerkin solution `u`,
`‖variationalSolution ha l - ∑ j, u j • Φ j‖ ≤ (‖a‖ / α) * ‖variationalSolution ha l - w‖`
for every approximation `w ∈ Submodule.span ℝ (Set.range Φ)`. -/
theorem cea_best_approximation [CompleteSpace V] {a : V →L[ℝ] V →L[ℝ] ℝ} (ha : IsCoercive a)
    (l : V →L[ℝ] ℝ) (Φ : I → V) {u : I → ℝ}
    (hu : Matrix.galerkinStiffness a.toLinearMap₁₂ Φ *ᵥ u = galerkinLoad l Φ)
    {α : ℝ} (hα : 0 < α) (hcoer : ∀ w : V, α * ‖w‖ ^ 2 ≤ a w w)
    {w : V} (hw : w ∈ Submodule.span ℝ (Set.range Φ)) :
    ‖variationalSolution ha l - ∑ j, u j • Φ j‖ ≤
      (‖a‖ / α) * ‖variationalSolution ha l - w‖ := by
  let p := variationalSolution ha l
  let p_h := ∑ j, u j • Φ j
  let e := p - p_h
  by_cases he : e = 0
  · have hnn : 0 ≤ (‖a‖ / α) * ‖p - w‖ :=
      mul_nonneg (div_nonneg (norm_nonneg a) hα.le) (norm_nonneg _)
    simpa [e, p, p_h, he] using hnn
  · have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
    have hp_h_mem : p_h ∈ Submodule.span ℝ (Set.range Φ) :=
      Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
    have hdiff_mem : w - p_h ∈ Submodule.span ℝ (Set.range Φ) :=
      Submodule.sub_mem _ hw hp_h_mem
    have horth : a e (w - p_h) = 0 := galerkin_orthogonality ha l Φ hu (w - p_h) hdiff_mem
    have ha_ee : a e e = a e (p - w) := by
      have hsplit : e = (p - w) + (w - p_h) := by simp [e]
      conv_lhs => rw [show a e e = a e ((p - w) + (w - p_h)) by rw [← hsplit]]
      rw [map_add, horth, add_zero]
    have h1 : α * ‖e‖ ^ 2 ≤ ‖a‖ * ‖e‖ * ‖p - w‖ := by
      calc α * ‖e‖ ^ 2 ≤ a e e := hcoer e
        _ = a e (p - w) := ha_ee
        _ ≤ |a e (p - w)| := le_abs_self _
        _ = ‖a e (p - w)‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖a‖ * ‖e‖ * ‖p - w‖ := a.le_opNorm₂ e (p - w)
    have h2 : α * ‖e‖ ≤ ‖a‖ * ‖p - w‖ := by
      refine le_of_mul_le_mul_right ?_ he_pos
      calc α * ‖e‖ * ‖e‖ = α * ‖e‖ ^ 2 := by ring
        _ ≤ ‖a‖ * ‖e‖ * ‖p - w‖ := h1
        _ = (‖a‖ * ‖p - w‖) * ‖e‖ := by ring
    calc ‖e‖ ≤ (‖a‖ * ‖p - w‖) / α := (le_div_iff₀ hα).mpr (by linarith)
      _ = (‖a‖ / α) * ‖p - w‖ := (div_mul_eq_mul_div _ _ _).symm

end FintypeGalerkin

end GalerkinDiscretization

end VariationalAndGalerkin

/-! ### 3. Steady-State Heterogeneous Diffusion Bilinear Form on Euclidean Domains -/

section HeterogeneousDiffusion

variable {d : ℕ}

/-- Spatial gradient vector `∇u(x) : Fin d → ℝ` of a scalar field
`u : EuclideanSpace ℝ (Fin d) → ℝ` at `x`, defined coordinatewise via the Fréchet derivative along
the standard orthonormal basis vectors `EuclideanSpace.single k 1`. -/
noncomputable def spatialGrad (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin d → ℝ :=
  fun k ↦ fderiv ℝ u x (EuclideanSpace.single k 1)

/-- Definitional unfolding of `spatialGrad`. -/
theorem spatialGrad_def (u : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad u x = fun k ↦ fderiv ℝ u x (EuclideanSpace.single k 1) := by
  rfl

/-- Coordinate formula `(∇u(x))_k = fderiv ℝ u x (EuclideanSpace.single k 1)`. -/
@[simp, grind =]
theorem spatialGrad_apply (u : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    spatialGrad u x k = fderiv ℝ u x (EuclideanSpace.single k 1) := by
  rfl

/-- The spatial gradient of the zero function vanishes identically. -/
@[simp, grind =]
theorem spatialGrad_zero (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad (0 : EuclideanSpace ℝ (Fin d) → ℝ) x = 0 := by
  ext k
  simp [spatialGrad_apply]

/-- Steady-state heterogeneous diffusion bilinear form
`a_Ω(p, v) = ∫ x in Ω, ∇p(x) ⬝ᵥ (κ(x) *ᵥ ∇v(x))` over a computational domain
`Ω : Set (EuclideanSpace ℝ (Fin d))` with spatially varying permeability / conductivity tensor
`κ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ`. -/
noncomputable def diffusionBilinear (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (κ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (p v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in Ω, dotProduct (spatialGrad p x) (κ x *ᵥ spatialGrad v x)

/-- Definitional unfolding of `diffusionBilinear`. -/
theorem diffusionBilinear_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (κ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (p v : EuclideanSpace ℝ (Fin d) → ℝ) :
    diffusionBilinear Ω κ p v =
      ∫ x in Ω, dotProduct (spatialGrad p x) (κ x *ᵥ spatialGrad v x) := by
  rfl

/-- Distributed source linear functional `l(v) = ∫ x in Ω, f(x) * v(x)` on a Euclidean domain
`Ω`. -/
noncomputable def diffusionSource (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f v : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  ∫ x in Ω, f x * v x

/-- Definitional unfolding of `diffusionSource`. -/
theorem diffusionSource_def (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f v : EuclideanSpace ℝ (Fin d) → ℝ) :
    diffusionSource Ω f v = ∫ x in Ω, f x * v x := by
  rfl

/-- Symmetry of `diffusionBilinear Ω κ` when `Ω` is measurable and the permeability tensor `κ x`
is symmetric at every point `x ∈ Ω`. -/
theorem diffusionBilinear_symm {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {κ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hκ : ∀ x ∈ Ω, (κ x).IsSymm) (p v : EuclideanSpace ℝ (Fin d) → ℝ) :
    diffusionBilinear Ω κ p v = diffusionBilinear Ω κ v p := by
  rw [diffusionBilinear_def, diffusionBilinear_def]
  refine setIntegral_congr_fun hΩ fun x hx ↦ ?_
  exact isSymm_dotProduct_mulVec_comm (hκ x hx) (spatialGrad p x) (spatialGrad v x)

/-- Nonnegativity `0 ≤ diffusionBilinear Ω κ v v` when `Ω` is measurable and `κ x` is positive
semidefinite for every `x ∈ Ω`. -/
theorem diffusionBilinear_self_nonneg {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : MeasurableSet Ω)
    {κ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (hκ : ∀ x ∈ Ω, (κ x).PosSemidef) (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    0 ≤ diffusionBilinear Ω κ v v := by
  rw [diffusionBilinear_def]
  refine setIntegral_nonneg hΩ fun x hx ↦ ?_
  simpa only [star_trivial] using (hκ x hx).dotProduct_mulVec_nonneg (spatialGrad v x)

private lemma measurable_spatialGrad (v : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (spatialGrad v) :=
  Measurable.of_eval fun k ↦ measurable_fderiv_apply_const ℝ v (EuclideanSpace.single k 1)

private lemma measurable_diffusionIntegrand
    {κ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hκ : Measurable κ)
    (p v : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measurable (fun x ↦ dotProduct (spatialGrad p x) (κ x *ᵥ spatialGrad v x)) := by
  simp only [dotProduct, Matrix.mulVec]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  refine ((measurable_spatialGrad p).eval).mul ?_
  refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
  exact (hκ.eval_matrix).mul ((measurable_spatialGrad v).eval)

/-- **Uniform positive-definite contrast sandwich bound** for the heterogeneous diffusion energy:
if `Ω` is measurable, `κ` satisfies uniform spectral contrast bounds `[κ_min, κ_max]` on `Ω`,
and both `x ↦ ∇v(x) ⬝ᵥ ∇v(x)` and `x ↦ ∇v(x) ⬝ᵥ (κ(x) *ᵥ ∇v(x))` are integrable on `Ω`, then
`diffusionBilinear Ω κ v v` lies in `[κ_min * ∫_Ω |∇v|², κ_max * ∫_Ω |∇v|²]`. -/
theorem diffusionBilinear_contrast_sandwich {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω)
    {κ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {κ_min κ_max : ℝ}
    (hκ_bounds : ∀ x ∈ Ω, ∀ g : Fin d → ℝ,
      κ_min * dotProduct g g ≤ dotProduct g (κ x *ᵥ g) ∧
        dotProduct g (κ x *ᵥ g) ≤ κ_max * dotProduct g g)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_int : IntegrableOn (fun x ↦ dotProduct (spatialGrad v x) (spatialGrad v x)) Ω)
    (hκv_int : IntegrableOn (fun x ↦ dotProduct (spatialGrad v x) (κ x *ᵥ spatialGrad v x)) Ω) :
    κ_min * (∫ x in Ω, dotProduct (spatialGrad v x) (spatialGrad v x)) ≤
        diffusionBilinear Ω κ v v ∧
      diffusionBilinear Ω κ v v ≤
        κ_max * (∫ x in Ω, dotProduct (spatialGrad v x) (spatialGrad v x)) := by
  rw [diffusionBilinear_def]
  refine ⟨?_, ?_⟩
  · rw [← integral_const_mul]
    exact setIntegral_mono_on (hv_int.const_mul κ_min) hκv_int hΩ
      fun x hx ↦ (hκ_bounds x hx (spatialGrad v x)).1
  · rw [← integral_const_mul]
    exact setIntegral_mono_on hκv_int (hv_int.const_mul κ_max) hΩ
      fun x hx ↦ (hκ_bounds x hx (spatialGrad v x)).2

/-- Measurable-permeability form of the uniform positive-definite contrast sandwich bound: if `Ω`
is measurable, `κ` is measurable with uniform spectral contrast bounds `[κ_min, κ_max]` on `Ω`
(`0 < κ_min`), and `x ↦ ∇v(x) ⬝ᵥ ∇v(x)` is integrable on `Ω`, then `x ↦ ∇v(x) ⬝ᵥ (κ(x) *ᵥ ∇v(x))`
is automatically integrable on `Ω` and `diffusionBilinear Ω κ v v` lies in
`[κ_min * ∫_Ω |∇v|², κ_max * ∫_Ω |∇v|²]`. -/
theorem diffusionBilinear_contrast_sandwich_of_measurable {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : MeasurableSet Ω)
    {κ : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ} (hκ_meas : Measurable κ)
    {κ_min κ_max : ℝ} (hκ_min : 0 < κ_min)
    (hκ_bounds : ∀ x ∈ Ω, ∀ g : Fin d → ℝ,
      κ_min * dotProduct g g ≤ dotProduct g (κ x *ᵥ g) ∧
        dotProduct g (κ x *ᵥ g) ≤ κ_max * dotProduct g g)
    {v : EuclideanSpace ℝ (Fin d) → ℝ}
    (hv_int : IntegrableOn (fun x ↦ dotProduct (spatialGrad v x) (spatialGrad v x)) Ω) :
    κ_min * (∫ x in Ω, dotProduct (spatialGrad v x) (spatialGrad v x)) ≤
        diffusionBilinear Ω κ v v ∧
      diffusionBilinear Ω κ v v ≤
        κ_max * (∫ x in Ω, dotProduct (spatialGrad v x) (spatialGrad v x)) := by
  refine diffusionBilinear_contrast_sandwich hΩ hκ_bounds hv_int ?_
  refine Integrable.mono' ((hv_int.const_mul (max |κ_min| |κ_max|)))
    ((measurable_diffusionIntegrand hκ_meas v v).aestronglyMeasurable) ?_
  refine (ae_restrict_iff' hΩ).mpr (Filter.Eventually.of_forall fun x hx ↦ ?_)
  have hb := hκ_bounds x hx (spatialGrad v x)
  have hgg_nn : 0 ≤ dotProduct (spatialGrad v x) (spatialGrad v x) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
  have hlo : 0 ≤ dotProduct (spatialGrad v x) (κ x *ᵥ spatialGrad v x) :=
    le_trans (mul_nonneg hκ_min.le hgg_nn) hb.1
  rw [Real.norm_of_nonneg hlo]
  calc dotProduct (spatialGrad v x) (κ x *ᵥ spatialGrad v x)
      ≤ κ_max * dotProduct (spatialGrad v x) (spatialGrad v x) := hb.2
    _ ≤ |κ_max| * dotProduct (spatialGrad v x) (spatialGrad v x) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hgg_nn
    _ ≤ max |κ_min| |κ_max| * dotProduct (spatialGrad v x) (spatialGrad v x) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hgg_nn

/-- Three-dimensional unit cube `Ω = [0, 1]^3` inside `EuclideanSpace ℝ (Fin 3)`. -/
def unitCube3D : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ k : Fin 3, x.ofLp k ∈ Set.Icc (0 : ℝ) 1}

/-- Definitional unfolding of `unitCube3D`. -/
theorem unitCube3D_def :
    unitCube3D = {x : EuclideanSpace ℝ (Fin 3) | ∀ k : Fin 3, x.ofLp k ∈ Set.Icc (0 : ℝ) 1} := by
  rfl

/-- Membership characterization for `unitCube3D`. -/
@[grind =]
theorem mem_unitCube3D_iff (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ unitCube3D ↔ ∀ k : Fin 3, 0 ≤ x.ofLp k ∧ x.ofLp k ≤ 1 := by
  exact Iff.rfl

/-- `unitCube3D` is a measurable subset of `EuclideanSpace ℝ (Fin 3)`. -/
theorem measurableSet_unitCube3D : MeasurableSet unitCube3D := by
  have heq : unitCube3D = ⋂ k : Fin 3, (EuclideanSpace.proj k) ⁻¹' Set.Icc (0 : ℝ) 1 := by
    ext x
    simp [unitCube3D_def]
  rw [heq]
  exact MeasurableSet.iInter fun k ↦
    measurableSet_Icc.preimage (EuclideanSpace.proj k).continuous.measurable

/-- The Lebesgue volume of `unitCube3D` is `1`. -/
theorem unitCube3D_volume_eq_one : volume unitCube3D = 1 := by
  have hpre : unitCube3D = WithLp.ofLp ⁻¹' Set.Icc (0 : Fin 3 → ℝ) 1 := by
    ext x
    simp only [unitCube3D_def, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc, Pi.le_def,
      Pi.zero_apply, Pi.one_apply, forall_and]
  rw [hpre, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    measurableSet_Icc.nullMeasurableSet, Real.volume_Icc_pi]
  simp

/-- The spatial gradient of the first linear coordinate function `x ↦ x.ofLp 0` on
`EuclideanSpace ℝ (Fin 3)` equals `Pi.single 0 1` at every point `x`. -/
@[simp, grind =]
theorem spatialGrad_coord_zero (x : EuclideanSpace ℝ (Fin 3)) :
    spatialGrad (fun y : EuclideanSpace ℝ (Fin 3) ↦ y.ofLp 0) x = Pi.single 0 1 := by
  have hfun : (fun y : EuclideanSpace ℝ (Fin 3) ↦ y.ofLp 0) =
      ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) := by rfl
  ext k
  rw [spatialGrad_apply, hfun, ContinuousLinearMap.fderiv]
  fin_cases k <;> simp

/-- On `unitCube3D` with isotropic conductivity `c • 1`, the diffusion energy of the linear
coordinate field `x ↦ x.ofLp 0` equals `c`. -/
theorem diffusionBilinear_unitCube3D_coord_zero (c : ℝ) :
    diffusionBilinear unitCube3D (fun _ ↦ c • (1 : Matrix (Fin 3) (Fin 3) ℝ))
      (fun y ↦ y.ofLp 0) (fun y ↦ y.ofLp 0) = c := by
  rw [diffusionBilinear_def]
  have hint : ∀ x : EuclideanSpace ℝ (Fin 3),
      dotProduct (spatialGrad (fun y : EuclideanSpace ℝ (Fin 3) ↦ y.ofLp 0) x)
        ((c • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ
          spatialGrad (fun y : EuclideanSpace ℝ (Fin 3) ↦ y.ofLp 0) x) = c := fun x ↦ by
    rw [spatialGrad_coord_zero, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul]
    simp [dotProduct, Fin.sum_univ_three]
  simp_rw [hint]
  rw [setIntegral_const, Measure.real_def, unitCube3D_volume_eq_one, ENNReal.toReal_one, one_smul]

end HeterogeneousDiffusion

/-! ### 4. Mixed Saddle-Point Velocity Elimination and Darcy Conductance M-Matrices -/

section MixedAndDarcy

section MixedVelocityElimination

variable {I E : Type*} [Fintype E] [DecidableEq E]

/-- Reduced pressure system matrix `A = B * M⁻¹ * Bᵀ` obtained by eliminating the Darcy flux /
velocity variable `q` from the mixed finite-element saddle-point system
`M *ᵥ q - Bᵀ *ᵥ p = 0`, `B *ᵥ q = f`. -/
noncomputable def mixedPressureMatrix (M : Matrix E E ℝ) (B : Matrix I E ℝ) : Matrix I I ℝ :=
  B * M⁻¹ * Bᵀ

/-- Definitional unfolding of `mixedPressureMatrix`. -/
theorem mixedPressureMatrix_def (M : Matrix E E ℝ) (B : Matrix I E ℝ) :
    mixedPressureMatrix M B = B * M⁻¹ * Bᵀ := by
  rfl

/-- Equivalence between the mixed Darcy saddle-point system `M *ᵥ q - Bᵀ *ᵥ p = 0 ∧ B *ᵥ q = f`
and velocity elimination `q = M⁻¹ *ᵥ (Bᵀ *ᵥ p) ∧ mixedPressureMatrix M B *ᵥ p = f` whenever the
velocity mass matrix `M` is nonsingular (`IsUnit M`). -/
theorem mixed_velocity_elimination_iff [Fintype I] {M : Matrix E E ℝ} (hM : IsUnit M)
    (B : Matrix I E ℝ) (q : E → ℝ) (p f : I → ℝ) :
    (M *ᵥ q - Bᵀ *ᵥ p = 0 ∧ B *ᵥ q = f) ↔
      (q = M⁻¹ *ᵥ (Bᵀ *ᵥ p) ∧ mixedPressureMatrix M B *ᵥ p = f) := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  have hq_iff : M *ᵥ q - Bᵀ *ᵥ p = 0 ↔ q = M⁻¹ *ᵥ (Bᵀ *ᵥ p) := by
    rw [sub_eq_zero]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rw [← h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hdet, Matrix.one_mulVec]
    · rw [h, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet, Matrix.one_mulVec]
  rw [hq_iff]
  refine ⟨fun ⟨hq, hf⟩ ↦ ⟨hq, ?_⟩, fun ⟨hq, hp⟩ ↦ ⟨hq, ?_⟩⟩
  · rw [mixedPressureMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← hq, hf]
  · rw [hq, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← mixedPressureMatrix_def, hp]

/-- Symmetric positive definiteness of the eliminated pressure matrix `mixedPressureMatrix M B`
when the velocity mass matrix `M` is symmetric positive definite and `Bᵀ.mulVec` is injective. -/
theorem posDef_mixedPressureMatrix [Fintype I] {M : Matrix E E ℝ} (hM : M.PosDef)
    {B : Matrix I E ℝ} (hB : Function.Injective Bᵀ.mulVec) :
    (mixedPressureMatrix M B).PosDef := by
  have hMinv : M⁻¹.PosDef := hM.inv
  have hsym : (mixedPressureMatrix M B).IsSymm := by
    rw [mixedPressureMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, hMinv.isHermitian.isSymm.eq, Matrix.mul_assoc]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr hsym) fun p hp ↦ ?_
  rw [star_trivial, mixedPressureMatrix_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hBp_ne : Bᵀ *ᵥ p ≠ 0 := fun h0 ↦ hp (hB (by simpa using h0))
  simpa only [star_trivial] using hMinv.dotProduct_mulVec_pos hBp_ne

end MixedVelocityElimination

section DarcyConductanceMatrix

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Algebraic two-point Darcy flux / conductance stiffness matrix `A` on degrees of freedom `I`
associated with inter-cell conductances `c : Matrix I I ℝ` and boundary conductances `b : I → ℝ`,
with diagonal entries `b j + ∑ l ∈ Finset.univ.erase j, c j l` and off-diagonal entries `-c j k`. -/
def darcyConductanceMatrix (c : Matrix I I ℝ) (b : I → ℝ) : Matrix I I ℝ :=
  Matrix.of fun j k ↦ if j = k then b j + ∑ l ∈ Finset.univ.erase j, c j l else -c j k

/-- Definitional unfolding of `darcyConductanceMatrix`. -/
theorem darcyConductanceMatrix_def (c : Matrix I I ℝ) (b : I → ℝ) :
    darcyConductanceMatrix c b =
      Matrix.of fun j k ↦ if j = k then b j + ∑ l ∈ Finset.univ.erase j, c j l else -c j k := by
  rfl

/-- General entry formula for `darcyConductanceMatrix`. -/
theorem darcyConductanceMatrix_apply (c : Matrix I I ℝ) (b : I → ℝ) (j k : I) :
    darcyConductanceMatrix c b j k =
      if j = k then b j + ∑ l ∈ Finset.univ.erase j, c j l else -c j k := by
  rfl

/-- Diagonal entry formula
`darcyConductanceMatrix c b j j = b j + ∑ l ∈ Finset.univ.erase j, c j l`. -/
@[simp, grind =]
theorem darcyConductanceMatrix_apply_diag (c : Matrix I I ℝ) (b : I → ℝ) (j : I) :
    darcyConductanceMatrix c b j j = b j + ∑ l ∈ Finset.univ.erase j, c j l := by
  simp [darcyConductanceMatrix_apply]

/-- Off-diagonal entry formula `darcyConductanceMatrix c b j k = -c j k` for `j ≠ k`. -/
@[simp, grind =]
theorem darcyConductanceMatrix_apply_offDiag (c : Matrix I I ℝ) (b : I → ℝ) {j k : I}
    (hjk : j ≠ k) :
    darcyConductanceMatrix c b j k = -c j k := by
  simp [darcyConductanceMatrix_apply, hjk]

/-- Symmetry of `darcyConductanceMatrix c b` when the conductance matrix `c` is symmetric. -/
theorem isSymm_darcyConductanceMatrix {c : Matrix I I ℝ} (hc : c.IsSymm) (b : I → ℝ) :
    (darcyConductanceMatrix c b).IsSymm := by
  refine Matrix.IsSymm.ext fun j k ↦ ?_
  by_cases hjk : j = k
  · subst hjk; rfl
  · rw [darcyConductanceMatrix_apply_offDiag c b hjk,
      darcyConductanceMatrix_apply_offDiag c b (Ne.symm hjk), hc.apply j k]

/-- Nonpositivity of all off-diagonal entries of `darcyConductanceMatrix c b` (the Z-matrix sign
property) when off-diagonal conductances are nonnegative. -/
theorem darcyConductanceMatrix_offDiag_nonpos {c : Matrix I I ℝ}
    (hc_nonneg : ∀ j k : I, j ≠ k → 0 ≤ c j k) (b : I → ℝ) {j k : I} (hjk : j ≠ k) :
    darcyConductanceMatrix c b j k ≤ 0 := by
  rw [darcyConductanceMatrix_apply_offDiag c b hjk]
  exact neg_nonpos.mpr (hc_nonneg j k hjk)

/-- Exact row-sum identity: row `j` of `darcyConductanceMatrix c b` sums to the boundary
conductance `b j`. -/
@[simp, grind =]
theorem darcyConductanceMatrix_rowSum_eq (c : Matrix I I ℝ) (b : I → ℝ) (j : I) :
    ∑ k : I, darcyConductanceMatrix c b j k = b j := by
  rw [← Finset.add_sum_erase Finset.univ (fun k ↦ darcyConductanceMatrix c b j k)
    (Finset.mem_univ j), darcyConductanceMatrix_apply_diag]
  have hoff : ∑ k ∈ Finset.univ.erase j, darcyConductanceMatrix c b j k =
      -∑ k ∈ Finset.univ.erase j, c j k := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact darcyConductanceMatrix_apply_offDiag c b (Finset.ne_of_mem_erase hk).symm
  rw [hoff]
  ring

/-- Nonnegative row sums (weak diagonal dominance) of `darcyConductanceMatrix c b` when boundary
conductances are nonnegative. -/
theorem darcyConductanceMatrix_rowSum_nonneg (c : Matrix I I ℝ) {b : I → ℝ}
    (hb : ∀ j : I, 0 ≤ b j) (j : I) :
    0 ≤ ∑ k : I, darcyConductanceMatrix c b j k := by
  rw [darcyConductanceMatrix_rowSum_eq]
  exact hb j

/-- **Edge-plus-boundary quadratic energy identity** for `darcyConductanceMatrix c b`: for any
symmetric conductance matrix `c` and vector `x : I → ℝ`,
`Matrix.energyQuad (darcyConductanceMatrix c b) x` decomposes into the boundary energy
`∑ j, b j * x j ^ 2` plus `(1 / 2) * ∑ j, ∑ k, (if j = k then 0 else c j k) * (x j - x k) ^ 2`. -/
theorem energyQuad_darcyConductanceMatrix {c : Matrix I I ℝ} (hc : c.IsSymm) (b : I → ℝ)
    (x : I → ℝ) :
    Matrix.energyQuad (darcyConductanceMatrix c b) x =
      (∑ j : I, b j * x j ^ 2) +
        (1 / 2 : ℝ) * ∑ j : I, ∑ k : I, (if j = k then 0 else c j k) * (x j - x k) ^ 2 := by
  let w : I → I → ℝ := fun j k ↦ if j = k then 0 else c j k
  have hw_symm : ∀ j k : I, w j k = w k j := fun j k ↦ by
    by_cases hjk : j = k
    · subst hjk; rfl
    · simp only [w, hjk, Ne.symm hjk, ↓reduceIte, hc.apply j k]
  have herase : ∀ j : I, ∑ l ∈ Finset.univ.erase j, c j l = ∑ k : I, w j k := fun j ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun k ↦ w j k) (Finset.mem_univ j)]
    simp only [w, ite_true, zero_add]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [(Finset.ne_of_mem_erase hk).symm, ↓reduceIte]
  have hrow : ∀ j : I, (darcyConductanceMatrix c b *ᵥ x) j =
      b j * x j + ∑ k : I, w j k * (x j - x k) := fun j ↦ by
    rw [Matrix.mulVec, dotProduct,
      ← Finset.add_sum_erase Finset.univ (fun k ↦ darcyConductanceMatrix c b j k * x k)
        (Finset.mem_univ j), darcyConductanceMatrix_apply_diag, herase j]
    have hoff : ∑ k ∈ Finset.univ.erase j, darcyConductanceMatrix c b j k * x k =
        -∑ k : I, w j k * x k := by
      rw [← Finset.add_sum_erase Finset.univ (fun k ↦ w j k * x k) (Finset.mem_univ j)]
      simp only [w, ite_true, zero_mul, zero_add, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
      rw [darcyConductanceMatrix_apply_offDiag c b hjk]
      simp only [hjk, ↓reduceIte, neg_mul]
    rw [hoff, add_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    have hsum : (∑ k : I, w j k * x j) + ∑ k : I, -(w j k * x k) =
        ∑ k : I, w j k * (x j - x k) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  have hquad_lhs : Matrix.energyQuad (darcyConductanceMatrix c b) x =
      (∑ j : I, b j * x j ^ 2) + ∑ j : I, ∑ k : I, w j k * x j * (x j - x k) := by
    rw [Matrix.energyQuad_apply, dotProduct]
    simp_rw [hrow]
    have h1 : ∀ j : I, x j * (b j * x j + ∑ k : I, w j k * (x j - x k)) =
        b j * x j ^ 2 + ∑ k : I, w j k * x j * (x j - x k) := fun j ↦ by
      rw [mul_add, Finset.mul_sum]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun k _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib]
  have hswap : ∑ j : I, ∑ k : I, w j k * x j * (x j - x k) =
      ∑ j : I, ∑ k : I, w j k * (-x k) * (x j - x k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hw_symm j k]
    ring
  have hdouble : 2 * ∑ j : I, ∑ k : I, w j k * x j * (x j - x k) =
      ∑ j : I, ∑ k : I, w j k * (x j - x k) ^ 2 := by
    calc 2 * ∑ j : I, ∑ k : I, w j k * x j * (x j - x k)
        = (∑ j : I, ∑ k : I, w j k * x j * (x j - x k)) +
            ∑ j : I, ∑ k : I, w j k * (-x k) * (x j - x k) := by rw [← hswap]; ring
      _ = ∑ j : I, ∑ k : I, (w j k * x j * (x j - x k) + w j k * (-x k) * (x j - x k)) := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_add_distrib).symm
      _ = ∑ j : I, ∑ k : I, w j k * (x j - x k) ^ 2 :=
            Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hquad_lhs]
  change (∑ j : I, b j * x j ^ 2) + ∑ j : I, ∑ k : I, w j k * x j * (x j - x k) =
    (∑ j : I, b j * x j ^ 2) + (1 / 2 : ℝ) * ∑ j : I, ∑ k : I, w j k * (x j - x k) ^ 2
  linarith

/-- Positive semidefiniteness of `darcyConductanceMatrix c b` for symmetric nonnegative inter-cell
conductances and nonnegative boundary conductances. -/
theorem posSemidef_darcyConductanceMatrix {c : Matrix I I ℝ} (hc : c.IsSymm)
    (hc_nonneg : ∀ j k : I, j ≠ k → 0 ≤ c j k) {b : I → ℝ} (hb : ∀ j : I, 0 ≤ b j) :
    (darcyConductanceMatrix c b).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_darcyConductanceMatrix hc b)) fun x ↦ ?_
  rw [star_trivial, ← Matrix.energyQuad_apply, energyQuad_darcyConductanceMatrix hc b x]
  refine add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hb j) (sq_nonneg _)) ?_
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ?_)
  by_cases hjk : j = k
  · simp [hjk]
  · simp only [hjk, ↓reduceIte]
    exact mul_nonneg (hc_nonneg j k hjk) (sq_nonneg _)

/-- Symmetric positive definiteness of `darcyConductanceMatrix c b` when every node has strictly
positive boundary conductance `0 < b j` and off-diagonal conductances are nonnegative. -/
theorem posDef_darcyConductanceMatrix_of_pos_boundary {c : Matrix I I ℝ} (hc : c.IsSymm)
    (hc_nonneg : ∀ j k : I, j ≠ k → 0 ≤ c j k) {b : I → ℝ} (hb : ∀ j : I, 0 < b j) :
    (darcyConductanceMatrix c b).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_darcyConductanceMatrix hc b)) fun x hx ↦ ?_
  rw [star_trivial, ← Matrix.energyQuad_apply, energyQuad_darcyConductanceMatrix hc b x]
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : I, x j₀ ≠ 0 := Function.ne_iff.mp hx
  have hterm_pos : 0 < b j₀ * x j₀ ^ 2 := mul_pos (hb j₀) (sq_pos_of_ne_zero hj₀)
  have hsum_b : 0 < ∑ j : I, b j * x j ^ 2 :=
    lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (hb j).le (sq_nonneg _)) (Finset.mem_univ j₀))
  have hsum_c : 0 ≤ (1 / 2 : ℝ) *
      ∑ j : I, ∑ k : I, (if j = k then 0 else c j k) * (x j - x k) ^ 2 := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ ?_)
    by_cases hjk : j = k
    · simp [hjk]
    · simp only [hjk, ↓reduceIte]
      exact mul_nonneg (hc_nonneg j k hjk) (sq_nonneg _)
  linarith

end DarcyConductanceMatrix

section ConductanceConnectivity

variable {I : Type*}

/-- Positive-conductance adjacency relation between distinct degrees of freedom `j ≠ k` with
`0 < c j k`. -/
def ConductanceAdj (c : Matrix I I ℝ) (j k : I) : Prop :=
  j ≠ k ∧ 0 < c j k

/-- Definitional unfolding of `ConductanceAdj`. -/
theorem conductanceAdj_def (c : Matrix I I ℝ) (j k : I) :
    ConductanceAdj c j k ↔ j ≠ k ∧ 0 < c j k := by
  exact Iff.rfl

/-- Reflexive-transitive connectivity along positive-conductance edges (`ConductanceAdj c`). -/
def ConductanceConnected (c : Matrix I I ℝ) (j k : I) : Prop :=
  Relation.ReflTransGen (ConductanceAdj c) j k

/-- Definitional unfolding of `ConductanceConnected`. -/
theorem conductanceConnected_def (c : Matrix I I ℝ) (j k : I) :
    ConductanceConnected c j k ↔ Relation.ReflTransGen (ConductanceAdj c) j k := by
  exact Iff.rfl

/-- **Connected-graph positive definiteness of `darcyConductanceMatrix c b` (SPD M-matrix
theorem)**: if `c` is symmetric with nonnegative off-diagonal conductances, `b` is nonnegative, and
every node `j : I` is connected via positive-conductance edges (`ConductanceConnected c j₀ j`) to
some anchored boundary node `j₀` with `0 < b j₀` (or `I` is empty), then
`darcyConductanceMatrix c b` is symmetric positive definite. -/
theorem posDef_darcyConductanceMatrix_of_connected [Fintype I] [DecidableEq I]
    {c : Matrix I I ℝ} (hc : c.IsSymm)
    (hc_nonneg : ∀ j k : I, j ≠ k → 0 ≤ c j k) {b : I → ℝ} (hb : ∀ j : I, 0 ≤ b j)
    {j₀ : I} (hb₀ : 0 < b j₀) (hconn : ∀ j : I, ConductanceConnected c j₀ j) :
    (darcyConductanceMatrix c b).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_darcyConductanceMatrix hc b)) fun x hx ↦ ?_
  rw [star_trivial, ← Matrix.energyQuad_apply]
  have hpsd := (posSemidef_darcyConductanceMatrix hc hc_nonneg hb).energyQuad_nonneg x
  refine lt_of_le_of_ne hpsd fun hzero ↦ hx ?_
  have henergy := (energyQuad_darcyConductanceMatrix hc b x).symm.trans hzero.symm
  have hb_sum_nn : 0 ≤ ∑ j : I, b j * x j ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ mul_nonneg (hb j) (sq_nonneg _)
  have hc_inner_nn : ∀ j k : I, 0 ≤ (if j = k then 0 else c j k) * (x j - x k) ^ 2 := fun j k ↦ by
    by_cases hjk : j = k
    · simp [hjk]
    · simp only [hjk, ↓reduceIte]
      exact mul_nonneg (hc_nonneg j k hjk) (sq_nonneg _)
  have hc_sum_nn : 0 ≤ ∑ j : I, ∑ k : I, (if j = k then 0 else c j k) * (x j - x k) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun k _ ↦ hc_inner_nn j k
  have hb_sum_zero : ∑ j : I, b j * x j ^ 2 = 0 := by linarith
  have hc_sum_zero : ∑ j : I, ∑ k : I, (if j = k then 0 else c j k) * (x j - x k) ^ 2 = 0 := by
    linarith
  have hx_j₀ : x j₀ = 0 := by
    have hj₀_le : b j₀ * x j₀ ^ 2 ≤ ∑ j : I, b j * x j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ mul_nonneg (hb j) (sq_nonneg _)) (Finset.mem_univ j₀)
    rw [hb_sum_zero] at hj₀_le
    have hsq_zero : x j₀ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hj₀_le hb₀) (sq_nonneg _)
    exact sq_eq_zero_iff.mp hsq_zero
  have hedge_eq : ∀ {j k : I}, ConductanceAdj c j k → x j = x k := by
    intro j k ⟨hjk, hcjk⟩
    have hrow_le : ∑ l : I, (if j = l then 0 else c j l) * (x j - x l) ^ 2 ≤
        ∑ m : I, ∑ l : I, (if m = l then 0 else c m l) * (x m - x l) ^ 2 :=
      Finset.single_le_sum (fun m _ ↦ Finset.sum_nonneg fun l _ ↦ hc_inner_nn m l)
        (Finset.mem_univ j)
    have hterm_le : (if j = k then 0 else c j k) * (x j - x k) ^ 2 ≤
        ∑ l : I, (if j = l then 0 else c j l) * (x j - x l) ^ 2 :=
      Finset.single_le_sum (fun l _ ↦ hc_inner_nn j l) (Finset.mem_univ k)
    have hle0 : c j k * (x j - x k) ^ 2 ≤ 0 := by
      simpa only [hjk, ↓reduceIte, hc_sum_zero] using hterm_le.trans hrow_le
    have hsq0 : (x j - x k) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hle0 hcjk) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  funext j
  have hpath : ConductanceConnected c j₀ j := hconn j
  rw [conductanceConnected_def] at hpath
  induction hpath with
  | refl => exact hx_j₀
  | tail _ hadj ih => exact (hedge_eq hadj).symm.trans ih

/-- Non-degenerate 3-cell Darcy network witness on `Fin 3` with arbitrary positive channel
permeability `κ_hi > 0`, anchored boundary conductance at cell `0` only (`b = ![1, 0, 0]`), and
interior cells `1, 2` with zero direct boundary conductance: `darcyConductanceMatrix c b` is
symmetric positive definite via `posDef_darcyConductanceMatrix_of_connected`. -/
theorem exists_darcyConductanceMatrix_connected_fin_three {κ_hi : ℝ} (hκ : 0 < κ_hi) :
    ∃ (c : Matrix (Fin 3) (Fin 3) ℝ) (b : Fin 3 → ℝ),
      c = !![0, 1, 0; 1, 0, κ_hi; 0, κ_hi, 0] ∧
      c 1 2 = κ_hi ∧
      c.IsSymm ∧
      (∀ j k : Fin 3, j ≠ k → 0 ≤ c j k) ∧
      b = ![1, 0, 0] ∧
      (∀ j : Fin 3, ConductanceConnected c 0 j) ∧
      (darcyConductanceMatrix c b).PosDef := by
  let c : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, κ_hi; 0, κ_hi, 0]
  let b : Fin 3 → ℝ := ![1, 0, 0]
  have hc_symm : c.IsSymm := by
    ext j k
    fin_cases j <;> fin_cases k <;> simp [c]
  have hc_nonneg : ∀ j k : Fin 3, j ≠ k → 0 ≤ c j k := by
    intro j k _
    fin_cases j <;> fin_cases k <;> simp [c, hκ.le]
  have hb_nonneg : ∀ j : Fin 3, 0 ≤ b j := by
    intro j
    fin_cases j <;> simp [b]
  have hb0 : 0 < b 0 := by simp [b]
  have hadj01 : ConductanceAdj c 0 1 := ⟨by decide, by simp [c]⟩
  have hadj12 : ConductanceAdj c 1 2 := ⟨by decide, by simpa [c] using hκ⟩
  have hconn : ∀ j : Fin 3, ConductanceConnected c 0 j := by
    intro j
    rw [conductanceConnected_def]
    fin_cases j
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single hadj01
    · exact (Relation.ReflTransGen.single hadj01).tail hadj12
  exact ⟨c, b, rfl, by simp [c], hc_symm, hc_nonneg, rfl, hconn,
    posDef_darcyConductanceMatrix_of_connected hc_symm hc_nonneg hb_nonneg hb0 hconn⟩

end ConductanceConnectivity

end MixedAndDarcy

end Papers.arxiv_2606_04864
