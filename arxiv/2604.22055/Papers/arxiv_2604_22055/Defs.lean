module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuyuan Wang, Donglin Han, "A Replica
   Exchange Markov Chain Monte Carlo Method for Disconnected Implicit Manifolds via Tubular
   Relaxation", arXiv:2604.22055 (v1), https://arxiv.org/abs/2604.22055. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.TwoStageSplitting.Constrained
public import PaperLib.Probability.MonteCarlo.HMC
public import PaperLib.Probability.MonteCarlo.MetropolisHastings
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.Comap
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.MetricSpace.Bounded
import TauCeti.Analysis.Calculus.FDeriv.Measurable

/-!
# Definitions for Disconnected Implicit Manifolds via Tubular Relaxation

Core definitions, regularity assumptions, geometric operators, HMC / RATTLE constrained dynamics
bridges, and target/relaxed probability measures for Section 3 and Section 4.1 of
`arXiv:2604.22055v1`.

## Main declarations

- `Papers.arxiv_2604_22055.implicitManifold`: Zero level set `{q | ξ q = 0}` in `ℝ^n`.
- `Papers.arxiv_2604_22055.ConstraintAssumptions`: Smoothness, uniform Gram lower bound, and
  uniform Hessian bound on the manifold.
- `Papers.arxiv_2604_22055.AmbientHessianAssumptions`: Uniform Hessian bound on a uniform
  tubular neighborhood (repaired hypothesis for the uniform global tubular domain).
- `Papers.arxiv_2604_22055.PotentialAssumptions`: Smoothness, lower bound, coercivity, and
  integrability of `exp (-V)`.
- `Papers.arxiv_2604_22055.normalGrad`, `Papers.arxiv_2604_22055.gramOp`,
  `Papers.arxiv_2604_22055.momentumProj`: Constraint normal operator, Gram operator, and
  cotangent orthogonal projection (with joint measurability `measurable_momentumProj_apply`).
- `Papers.arxiv_2604_22055.hamiltonian`, `Papers.arxiv_2604_22055.leapfrogStep`,
  `Papers.arxiv_2604_22055.IsRattleStep`, `Papers.arxiv_2604_22055.IsRattleTrajectory`:
  HMC separable Hamiltonian, Störmer–Verlet leapfrog, and RATTLE constrained integration
  bridged to `PaperLib.Probability.MonteCarlo.HMC` and
  `PaperLib.NumericalAnalysis.TimeIntegration.TwoStageSplitting.Constrained`.
- `Papers.arxiv_2604_22055.targetMeasure`, `Papers.arxiv_2604_22055.relaxedMeasure`:
  Surface Boltzmann target measure on `M` and quadratically penalized ambient relaxation `π_ε`.

## Source correspondence

- `Journal_of_Computational_and_Graphical_Statistics_template.tex`
  (`arXiv:2604.22055v1`), Section 3 Eq. (1) and Section 4.1 (tubular relaxation).

## Formalization Notes

None in this definitions module; see `README.md#formalization-notes` for statement
discrepancies in downstream theorems.
-/

public section

namespace Papers.arxiv_2604_22055

open MeasureTheory ProbabilityTheory Filter Topology Metric Set
open scoped ENNReal InnerProductSpace

section Geometry

variable {n m : ℕ}

/-- The implicit constraint manifold `M = {q ∈ ℝ^n : ξ(q) = 0}`. -/
def implicitManifold (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {q | ξ q = 0}

lemma implicitManifold_def (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    implicitManifold ξ = {q | ξ q = 0} := by
  rfl

@[simp]
lemma mem_implicitManifold_iff {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q : EuclideanSpace ℝ (Fin n)} :
    q ∈ implicitManifold ξ ↔ ξ q = 0 := by
  rfl

theorem isClosed_implicitManifold
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (hξ : Continuous ξ) :
    IsClosed (implicitManifold ξ) :=
  isClosed_singleton.preimage hξ

/-- The transpose Jacobian `∇ξ(q) : ℝ^m →L[ℝ] ℝ^n`, i.e. the Hilbert-space adjoint of
`fderiv ℝ ξ q`, mapping normal coordinates `v` to `∑ i, v i • ∇ξ_i(q)`. -/
noncomputable def normalGrad (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (fderiv ℝ ξ q).adjoint

lemma normalGrad_def (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) :
    normalGrad ξ q = (fderiv ℝ ξ q).adjoint := by
  rfl

@[simp]
lemma inner_normalGrad_left (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m))
    (w : EuclideanSpace ℝ (Fin n)) :
    ⟪normalGrad ξ q v, w⟫_ℝ = ⟪v, fderiv ℝ ξ q w⟫_ℝ := by
  rw [normalGrad_def, ContinuousLinearMap.adjoint_inner_left]

@[simp]
lemma inner_normalGrad_right (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin m)) :
    ⟪w, normalGrad ξ q v⟫_ℝ = ⟪fderiv ℝ ξ q w, v⟫_ℝ := by
  rw [normalGrad_def, ContinuousLinearMap.adjoint_inner_right]

/-- The `i`-th coordinate constraint `x ↦ ξ(x)_i` as a scalar function. -/
def coordConstraint (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ξ x i

@[simp]
lemma coordConstraint_apply (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (i : Fin m) (x : EuclideanSpace ℝ (Fin n)) :
    coordConstraint ξ i x = ξ x i := by
  rfl

/-- Coordinate expansion of `normalGrad ξ q v` as a linear combination of coordinate gradients
`∇ξ_i(q)` when `ξ` is differentiable at `q`. -/
theorem normalGrad_apply_eq_sum {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q : EuclideanSpace ℝ (Fin n)} (hξ : DifferentiableAt ℝ ξ q)
    (v : EuclideanSpace ℝ (Fin m)) :
    normalGrad ξ q v = ∑ i : Fin m, v i • gradient (coordConstraint ξ i) q := by
  apply ext_inner_right ℝ
  intro w
  rw [inner_normalGrad_left, EuclideanSpace.inner_eq_star_dotProduct, sum_inner]
  simp only [star_trivial, dotProduct, real_inner_smul_left]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcomp : HasFDerivAt (coordConstraint ξ i)
      ((EuclideanSpace.proj i) ∘L fderiv ℝ ξ q) q := by
    have h0 := (EuclideanSpace.proj i).hasFDerivAt.comp q hξ.hasFDerivAt
    convert h0 using 1
    ext x
    rfl
  have hderiv : fderiv ℝ ξ q w i = fderiv ℝ (coordConstraint ξ i) q w := by
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply]
    rfl
  rw [hderiv, ← inner_gradient_left]
  ring

/-- The normal space `N_q M = Range(∇ξ(q)) ⊆ ℝ^n`. -/
noncomputable def normalSpace (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.range (normalGrad ξ q).toLinearMap

/-- The cotangent space `T_q^* M = ker(∇ξ(q)^T) = ker(Dξ(q)) ⊆ ℝ^n`. -/
noncomputable def cotangentSpace (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  LinearMap.ker (fderiv ℝ ξ q).toLinearMap

lemma mem_normalSpace_iff {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q u : EuclideanSpace ℝ (Fin n)} :
    u ∈ normalSpace ξ q ↔ ∃ v : EuclideanSpace ℝ (Fin m), normalGrad ξ q v = u := by
  rfl

lemma mem_cotangentSpace_iff {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q w : EuclideanSpace ℝ (Fin n)} :
    w ∈ cotangentSpace ξ q ↔ fderiv ℝ ξ q w = 0 := by
  rfl

@[simp]
theorem orthogonal_normalSpace (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) :
    (normalSpace ξ q)ᗮ = cotangentSpace ξ q := by
  ext w
  simp only [Submodule.mem_orthogonal, mem_normalSpace_iff, mem_cotangentSpace_iff]
  constructor
  · intro hw
    apply ext_inner_left ℝ
    intro v
    rw [inner_zero_right, ← inner_normalGrad_left]
    exact hw (normalGrad ξ q v) ⟨v, rfl⟩
  · intro hw u hu
    rcases hu with ⟨v, rfl⟩
    rw [inner_normalGrad_left, hw, inner_zero_right]

@[simp]
theorem orthogonal_cotangentSpace (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) :
    (cotangentSpace ξ q)ᗮ = normalSpace ξ q := by
  rw [← orthogonal_normalSpace, Submodule.orthogonal_orthogonal]

theorem inner_eq_zero_of_mem_cotangentSpace_of_mem_normalSpace
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {q u w : EuclideanSpace ℝ (Fin n)}
    (hu : u ∈ cotangentSpace ξ q) (hw : w ∈ normalSpace ξ q) :
    ⟪u, w⟫_ℝ = 0 := by
  rw [← orthogonal_normalSpace] at hu
  rw [real_inner_comm]
  exact hu w hw

/-- The Gram operator `G(q) = ∇ξ(q)^T ∇ξ(q) = Dξ(q) ∘ (Dξ(q))^*` on `ℝ^m`. -/
noncomputable def gramOp (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  fderiv ℝ ξ q ∘L normalGrad ξ q

lemma gramOp_def (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) :
    gramOp ξ q = fderiv ℝ ξ q ∘L normalGrad ξ q := by
  rfl

lemma gramOp_apply (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    gramOp ξ q v = fderiv ℝ ξ q (normalGrad ξ q v) := by
  rfl

theorem inner_gramOp_eq (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) (u v : EuclideanSpace ℝ (Fin m)) :
    ⟪u, gramOp ξ q v⟫_ℝ = ⟪normalGrad ξ q u, normalGrad ξ q v⟫_ℝ := by
  rw [gramOp_apply, ← inner_normalGrad_left]

theorem inner_gramOp_self (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) :
    ⟪v, gramOp ξ q v⟫_ℝ = ‖normalGrad ξ q v‖ ^ 2 := by
  rw [inner_gramOp_eq, real_inner_self_eq_norm_sq]

theorem isSymmetric_gramOp (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) :
    (gramOp ξ q).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪gramOp ξ q u, v⟫_ℝ = ⟪u, gramOp ξ q v⟫_ℝ
  rw [real_inner_comm, inner_gramOp_eq, real_inner_comm, ← inner_gramOp_eq]

/-- Standard-basis matrix representation of `G(q) = ∇ξ(q)^T ∇ξ(q) ∈ ℝ^{m × m}`. -/
noncomputable def gramMatrix (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin m) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (gramOp ξ q).toLinearMap

lemma gramMatrix_def (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) :
    gramMatrix ξ q = LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin m) ℝ).toBasis (gramOp ξ q).toLinearMap := by
  rfl

theorem det_gramMatrix_eq (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) :
    (gramMatrix ξ q).det = (gramOp ξ q).toLinearMap.det :=
  LinearMap.det_toMatrix _ _

/-- Normal bundle inverse map `Φ⁻¹(q, v) = q + ∇ξ(q) v`. -/
noncomputable def normalBundleInv (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin n) :=
  p.1 + normalGrad ξ p.1 p.2

lemma normalBundleInv_def (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m)) :
    normalBundleInv ξ p = p.1 + normalGrad ξ p.1 p.2 := by
  rfl

@[simp]
lemma normalBundleInv_zero (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) :
    normalBundleInv ξ (q, 0) = q := by
  simp [normalBundleInv]

/-- The open `τ`-tubular neighborhood `T_τ(M) = {x ∈ ℝ^n : dist(x, M) < τ}`. -/
def tubularDomain (M : Set (EuclideanSpace ℝ (Fin n))) (τ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | infDist x M < τ}

lemma tubularDomain_def (M : Set (EuclideanSpace ℝ (Fin n))) (τ : ℝ) :
    tubularDomain M τ = {x | infDist x M < τ} := by
  rfl

@[simp]
lemma mem_tubularDomain_iff {M : Set (EuclideanSpace ℝ (Fin n))} {τ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ tubularDomain M τ ↔ infDist x M < τ := by
  rfl

theorem isOpen_tubularDomain (M : Set (EuclideanSpace ℝ (Fin n))) (τ : ℝ) :
    IsOpen (tubularDomain M τ) :=
  isOpen_lt (continuous_infDist_pt M) continuous_const

theorem measurableSet_tubularDomain (M : Set (EuclideanSpace ℝ (Fin n))) (τ : ℝ) :
    MeasurableSet (tubularDomain M τ) :=
  (isOpen_tubularDomain M τ).measurableSet

end Geometry

section Assumptions

variable {n m : ℕ}

/-- Assumption 3.1 on the constraint map `ξ : ℝ^n → ℝ^m`:
smoothness, uniform full column rank on `M`, and uniform Hessian bound on `M`. -/
structure ConstraintAssumptions
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop where
  /-- `ξ ∈ C^∞(ℝ^n, ℝ^m)`. -/
  smooth : ContDiff ℝ (⊤ : ℕ∞) ξ
  /-- Uniform lower bound `∇ξ(q)^T ∇ξ(q) ⪰ c I_m` on `M` with `c > 0`. -/
  exists_gram_lower_bound : ∃ c : ℝ, 0 < c ∧
    ∀ q ∈ implicitManifold ξ, ∀ v : EuclideanSpace ℝ (Fin m),
      c * ‖v‖ ^ 2 ≤ ‖normalGrad ξ q v‖ ^ 2
  /-- Uniform Hessian bound `‖∇^2 ξ_i(q)‖ ≤ C` on `M` with `C > 0`. -/
  exists_hessian_bound : ∃ C : ℝ, 0 < C ∧
    ∀ q ∈ implicitManifold ξ, ∀ i : Fin m,
      ‖fderiv ℝ (gradient (coordConstraint ξ i)) q‖ ≤ C

/-- Repaired ambient Hessian hypothesis for Proposition 4.1:
uniform Hessian bound on a uniform `R₀`-tubular neighborhood of `M` (automatically satisfied
when `M` is compact, or when `∇^2 ξ_i` is uniformly bounded on `ℝ^n`). -/
structure AmbientHessianAssumptions
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) : Prop where
  /-- Uniform neighborhood radius `R₀ > 0` and Hessian bound `C₁ > 0` on `T_{R₀}(M)`. -/
  exists_tube_hessian_bound : ∃ R₀ : ℝ, 0 < R₀ ∧ ∃ C₁ : ℝ, 0 < C₁ ∧
    ∀ x ∈ tubularDomain (implicitManifold ξ) R₀, ∀ i : Fin m,
      ‖fderiv ℝ (gradient (coordConstraint ξ i)) x‖ ≤ C₁

/-- Assumption 3.2 on the potential function `V : ℝ^n → ℝ`:
smoothness, lower bound, coercivity at infinity, and integrability of `exp (-V)`. -/
structure PotentialAssumptions (V : EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  /-- `V ∈ C^∞(ℝ^n, ℝ)`. -/
  smooth : ContDiff ℝ (⊤ : ℕ∞) V
  /-- `V` is bounded from below. -/
  bounded_below : ∃ C : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), C ≤ V x
  /-- `V(x) → ∞` as `‖x‖ → ∞`. -/
  coercive : Tendsto V (cocompact (EuclideanSpace ℝ (Fin n))) atTop
  /-- `∫ exp (-V(x)) dx < ∞`. -/
  integrable_exp : Integrable (fun x ↦ Real.exp (-V x)) volume

theorem PotentialAssumptions.tendsto_norm_atTop
    {V : EuclideanSpace ℝ (Fin n) → ℝ} (hV : PotentialAssumptions V) :
    ∀ M : ℝ, ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin n), R ≤ ‖x‖ → M ≤ V x := by
  intro M
  obtain ⟨R, hR⟩ := Metric.closedBall_compl_subset_of_mem_cocompact
    (hV.coercive (eventually_ge_atTop M)) (0 : EuclideanSpace ℝ (Fin n))
  refine ⟨max R 0 + 1, fun x hx ↦ hR ?_⟩
  simp only [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
  linarith [le_max_left R 0]

end Assumptions

section GramAndProjection

variable {n m : ℕ}

/-- Under `ConstraintAssumptions`, `normalGrad ξ q` is injective for every `q ∈ M`. -/
theorem injective_normalGrad_of_mem
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) :
    Function.Injective (normalGrad ξ q) := by
  obtain ⟨c, hc, hlb⟩ := hξ.exists_gram_lower_bound
  rw [injective_iff_map_eq_zero]
  intro v hv
  have hle := hlb q hq v
  rw [hv, norm_zero, zero_pow two_ne_zero] at hle
  have hv0 : ‖v‖ ^ 2 ≤ 0 := le_of_mul_le_mul_left (by simpa [mul_zero] using hle) hc
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hv0 (sq_nonneg _)))

/-- Under `ConstraintAssumptions`, `gramOp ξ q` is bijective and has positive definite quadratic
form for every `q ∈ M`. -/
theorem gramOp_pos_of_mem {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) :
    ∃ c > 0, ∀ v : EuclideanSpace ℝ (Fin m), c * ‖v‖ ^ 2 ≤ ⟪v, gramOp ξ q v⟫_ℝ := by
  obtain ⟨c, hc, hlb⟩ := hξ.exists_gram_lower_bound
  refine ⟨c, hc, fun v ↦ ?_⟩
  rw [inner_gramOp_self]
  exact hlb q hq v

theorem gramOp_bijective_of_mem {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) :
    Function.Bijective (gramOp ξ q) := by
  have hinj : Function.Injective (gramOp ξ q) := by
    obtain ⟨c, hc, hlb⟩ := hξ.exists_gram_lower_bound
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h0 : ⟪v, gramOp ξ q v⟫_ℝ = 0 := by rw [hv, inner_zero_right]
    rw [inner_gramOp_self] at h0
    have hle := hlb q hq v
    rw [h0] at hle
    have hv0 : ‖v‖ ^ 2 ≤ 0 := le_of_mul_le_mul_left (by simpa [mul_zero] using hle) hc
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hv0 (sq_nonneg _)))
  exact ⟨hinj, LinearMap.surjective_of_injective hinj⟩

/-- Continuous linear inverse `G(q)⁻¹` on `ℝ^m` (defined via `ContinuousLinearEquiv` when
`gramOp ξ q` is bijective, and `0` otherwise). -/
noncomputable def gramOpInv (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) := by
  classical
  exact if h : Function.Bijective (gramOp ξ q) then
    ((LinearEquiv.ofBijective (gramOp ξ q).toLinearMap
      h).symm.toContinuousLinearEquiv).toContinuousLinearMap
  else 0

theorem gramOp_comp_gramOpInv {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) :
    gramOp ξ q ∘L gramOpInv ξ q = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
  classical
  have hbij := gramOp_bijective_of_mem hξ hq
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hd : gramOpInv ξ q = ((LinearEquiv.ofBijective (gramOp ξ q).toLinearMap
      hbij).symm.toContinuousLinearEquiv).toContinuousLinearMap := by
    unfold gramOpInv
    split_ifs
    rfl
  rw [ContinuousLinearMap.comp_apply, hd, ContinuousLinearMap.id_apply]
  exact (LinearEquiv.ofBijective (gramOp ξ q).toLinearMap hbij).apply_symm_apply v

theorem gramOpInv_comp_gramOp {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) :
    gramOpInv ξ q ∘L gramOp ξ q = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)) := by
  classical
  have hbij := gramOp_bijective_of_mem hξ hq
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hd : gramOpInv ξ q = ((LinearEquiv.ofBijective (gramOp ξ q).toLinearMap
      hbij).symm.toContinuousLinearEquiv).toContinuousLinearMap := by
    unfold gramOpInv
    split_ifs
    rfl
  rw [ContinuousLinearMap.comp_apply, hd, ContinuousLinearMap.id_apply]
  exact (LinearEquiv.ofBijective (gramOp ξ q).toLinearMap hbij).symm_apply_apply v

@[simp]
theorem gramOp_gramOpInv_apply {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) (v : EuclideanSpace ℝ (Fin m)) :
    gramOp ξ q (gramOpInv ξ q v) = v :=
  DFunLike.congr_fun (gramOp_comp_gramOpInv hξ hq) v

@[simp]
theorem gramOpInv_gramOp_apply {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) (v : EuclideanSpace ℝ (Fin m)) :
    gramOpInv ξ q (gramOp ξ q v) = v :=
  DFunLike.congr_fun (gramOpInv_comp_gramOp hξ hq) v

theorem det_gramMatrix_pos_of_mem {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) :
    0 < (gramMatrix ξ q).det := by
  rw [det_gramMatrix_eq]
  have hsym := isSymmetric_gramOp ξ q
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  rw [hsym.det_eq_prod_eigenvalues hfin]
  refine Finset.prod_pos fun i _ ↦ ?_
  have heig := hsym.hasEigenvector_eigenvectorBasis hfin i
  have hev_ne : hsym.eigenvectorBasis hfin i ≠ 0 :=
    (hsym.eigenvectorBasis hfin).orthonormal.ne_zero i
  obtain ⟨c, hc, hlb⟩ := gramOp_pos_of_mem hξ hq
  have hmul := inner_product_apply_eigenvector heig.apply_eq_smul
  have hpos : 0 < ⟪hsym.eigenvectorBasis hfin i,
      (gramOp ξ q).toLinearMap (hsym.eigenvectorBasis hfin i)⟫_ℝ := by
    have hnorm : 0 < ‖hsym.eigenvectorBasis hfin i‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hev_ne)
    exact lt_of_lt_of_le (mul_pos hc hnorm) (hlb _)
  rw [hmul] at hpos
  exact pos_of_mul_pos_left hpos (sq_nonneg _)

/-- Cotangent space momentum projection (Algorithm 2, line 3):
`Π_q = I - ∇ξ(q) (∇ξ(q)^T ∇ξ(q))⁻¹ ∇ξ(q)^T`. -/
noncomputable def momentumProj (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
    normalGrad ξ q ∘L gramOpInv ξ q ∘L fderiv ℝ ξ q

lemma momentumProj_def (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) :
    momentumProj ξ q = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) -
      normalGrad ξ q ∘L gramOpInv ξ q ∘L fderiv ℝ ξ q := by
  rfl

lemma momentumProj_apply (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q p : EuclideanSpace ℝ (Fin n)) :
    momentumProj ξ q p = p - normalGrad ξ q (gramOpInv ξ q (fderiv ℝ ξ q p)) := by
  rfl

theorem fderiv_comp_momentumProj {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) (p : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ ξ q (momentumProj ξ q p) = 0 := by
  rw [momentumProj_apply, map_sub]
  have hG : fderiv ℝ ξ q (normalGrad ξ q (gramOpInv ξ q (fderiv ℝ ξ q p))) =
      gramOp ξ q (gramOpInv ξ q (fderiv ℝ ξ q p)) := rfl
  rw [hG, gramOp_gramOpInv_apply hξ hq, sub_self]

theorem momentumProj_mem_cotangentSpace {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) (p : EuclideanSpace ℝ (Fin n)) :
    momentumProj ξ q p ∈ cotangentSpace ξ q :=
  fderiv_comp_momentumProj hξ hq p

theorem momentumProj_idempotent {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) (p : EuclideanSpace ℝ (Fin n)) :
    momentumProj ξ q (momentumProj ξ q p) = momentumProj ξ q p := by
  rw [momentumProj_apply, fderiv_comp_momentumProj hξ hq, map_zero, map_zero, sub_zero]

theorem momentumProj_eq_self_iff {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) (p : EuclideanSpace ℝ (Fin n)) :
    momentumProj ξ q p = p ↔ p ∈ cotangentSpace ξ q := by
  constructor
  · intro hp
    rw [← hp]
    exact momentumProj_mem_cotangentSpace hξ hq p
  · intro hp
    rw [mem_cotangentSpace_iff] at hp
    rw [momentumProj_apply, hp, map_zero, map_zero, sub_zero]

theorem momentumProj_normalGrad {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) (v : EuclideanSpace ℝ (Fin m)) :
    momentumProj ξ q (normalGrad ξ q v) = 0 := by
  rw [momentumProj_apply]
  change normalGrad ξ q v - normalGrad ξ q (gramOpInv ξ q (gramOp ξ q v)) = 0
  rw [gramOpInv_gramOp_apply hξ hq, sub_self]

theorem momentumProj_eq_starProjection
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) (p : EuclideanSpace ℝ (Fin n)) :
    momentumProj ξ q p = (cotangentSpace ξ q).starProjection p := by
  symm
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (momentumProj_mem_cotangentSpace hξ hq p) ?_
  intro w hw
  have hsub : p - momentumProj ξ q p =
      normalGrad ξ q (gramOpInv ξ q (fderiv ℝ ξ q p)) := by
    rw [momentumProj_apply, sub_sub_cancel]
  rw [hsub, real_inner_comm]
  exact inner_eq_zero_of_mem_cotangentSpace_of_mem_normalSpace hw ⟨_, rfl⟩

private lemma normalGrad_coord_eq
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) (v : EuclideanSpace ℝ (Fin m)) (k : Fin n) :
    (normalGrad ξ q v) k = ⟪fderiv ℝ ξ q (EuclideanSpace.single k 1), v⟫_ℝ := by
  have hk : (normalGrad ξ q v) k = ⟪EuclideanSpace.single k (1 : ℝ), normalGrad ξ q v⟫_ℝ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ hjk
      simp [hjk]
    · simp
  rw [hk, normalGrad_def, ContinuousLinearMap.adjoint_inner_right]

private lemma measurable_normalGrad_apply
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      normalGrad ξ p.1 p.2 := by
  have hcoord : ∀ k : Fin n,
      Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        (normalGrad ξ p.1 p.2) k := fun k ↦ by
    have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        (normalGrad ξ p.1 p.2) k) =
        fun p ↦ ⟪fderiv ℝ ξ p.1 (EuclideanSpace.single k 1), p.2⟫_ℝ :=
      funext fun p ↦ normalGrad_coord_eq ξ p.1 p.2 k
    rw [heq]
    have hfd_k : Measurable fun q : EuclideanSpace ℝ (Fin n) ↦
        fderiv ℝ ξ q (EuclideanSpace.single k (1 : ℝ)) :=
      (TauCeti.measurable_fderiv_apply ℝ ξ).comp (measurable_id.prodMk measurable_const)
    exact continuous_inner.measurable.comp ((hfd_k.comp measurable_fst).prodMk measurable_snd)
  have heq_lp : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      normalGrad ξ p.1 p.2) =
      WithLp.toLp 2 ∘ fun p k ↦ (normalGrad ξ p.1 p.2) k :=
    funext fun p ↦ WithLp.ofLp_injective 2 rfl
  rw [heq_lp]
  have h_toLp : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
    WithLp.measurable_toLp 2 (Fin n → ℝ)
  exact h_toLp.comp (measurable_pi_iff.mpr hcoord)

private lemma measurable_gramMatrix
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Measurable (gramMatrix ξ) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  have hb : ∀ k : Fin m, (EuclideanSpace.basisFun (Fin m) ℝ).toBasis k =
      EuclideanSpace.single k (1 : ℝ) := fun k ↦ by
    ext r; simp [EuclideanSpace.basisFun_apply, PiLp.single_apply]
  have heq : (fun q ↦ gramMatrix ξ q i j) = fun q ↦
      ⟪normalGrad ξ q (EuclideanSpace.single j 1),
        normalGrad ξ q (EuclideanSpace.single i 1)⟫_ℝ := by
    ext q
    have hinner : ⟪EuclideanSpace.single i (1 : ℝ),
        gramOp ξ q (EuclideanSpace.single j 1)⟫_ℝ =
        gramOp ξ q (EuclideanSpace.single j 1) i := by
      rw [PiLp.inner_apply, Finset.sum_eq_single i]
      · simp
      · intro b _ hbi
        simp [hbi]
      · simp
    rw [gramMatrix_def, LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, hb j,
      ← hinner, inner_gramOp_eq, real_inner_comm]
  rw [heq]
  have hm_n : ∀ v : EuclideanSpace ℝ (Fin m), Measurable fun q ↦ normalGrad ξ q v := fun v ↦
    (measurable_normalGrad_apply ξ).comp (measurable_id.prodMk measurable_const)
  exact continuous_inner.measurable.comp ((hm_n _).prodMk (hm_n _))

private lemma gramOpInv_apply_eq_ite_det
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (q : EuclideanSpace ℝ (Fin n)) (w : EuclideanSpace ℝ (Fin m)) :
    gramOpInv ξ q w =
      if (gramMatrix ξ q).det = 0 then 0
      else WithLp.toLp 2 (Matrix.mulVec (gramMatrix ξ q)⁻¹ w.ofLp) := by
  classical
  let b := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  have hmulVec : ∀ u : EuclideanSpace ℝ (Fin m),
      (gramOp ξ q u).ofLp = Matrix.mulVec (gramMatrix ξ q) u.ofLp := fun u ↦ by
    ext i
    have hrepr : b.repr u = u.ofLp := by
      ext r; simp [b, EuclideanSpace.basisFun_repr]
    have hrepr_apply : b.repr (gramOp ξ q u) i = (gramOp ξ q u) i := by
      simp [b, EuclideanSpace.basisFun_repr]
    rw [← hrepr_apply]
    simpa [gramMatrix_def, b, hrepr] using
      (congrFun (LinearMap.toMatrix_mulVec_repr b b (gramOp ξ q).toLinearMap u) i).symm
  by_cases hdet : (gramMatrix ξ q).det = 0
  · rw [ite_eq_left hdet]
    have hnot : ¬ Function.Bijective (gramOp ξ q) := by
      intro hbij
      let e := LinearEquiv.ofBijective (gramOp ξ q).toLinearMap hbij
      have hcomp : (gramOp ξ q).toLinearMap.comp e.symm.toLinearMap = LinearMap.id :=
        LinearMap.ext fun x ↦ e.apply_symm_apply x
      have hdet_mul := congrArg LinearMap.det hcomp
      rw [LinearMap.det_comp, LinearMap.det_id] at hdet_mul
      have hdet_ne : (gramOp ξ q).toLinearMap.det ≠ 0 := by
        intro h0
        rw [h0, zero_mul] at hdet_mul
        exact zero_ne_one hdet_mul
      rw [det_gramMatrix_eq] at hdet
      exact hdet_ne hdet
    unfold gramOpInv
    rw [dite_eq_right hnot, zero_apply]
  · rw [ite_eq_right hdet]
    have hunit : IsUnit (gramMatrix ξ q).det := isUnit_iff_ne_zero.mpr hdet
    let gInv : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) :=
      fun x ↦ WithLp.toLp 2 (Matrix.mulVec (gramMatrix ξ q)⁻¹ x.ofLp)
    have hleft : ∀ u, gInv (gramOp ξ q u) = u := fun u ↦ by
      apply WithLp.ofLp_injective 2
      change Matrix.mulVec (gramMatrix ξ q)⁻¹ (gramOp ξ q u).ofLp = u.ofLp
      rw [hmulVec u, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]
    have hright : ∀ u, gramOp ξ q (gInv u) = u := fun u ↦ by
      apply WithLp.ofLp_injective 2
      rw [hmulVec (gInv u)]
      change Matrix.mulVec (gramMatrix ξ q) (Matrix.mulVec (gramMatrix ξ q)⁻¹ u.ofLp) = u.ofLp
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
    have hbij : Function.Bijective (gramOp ξ q) :=
      ⟨fun _ _ h ↦ by simpa [hleft] using congrArg gInv h, fun u ↦ ⟨gInv u, hright u⟩⟩
    have h_inv_eq : gramOpInv ξ q w = gInv w := by
      apply hbij.1
      have hhd : gramOpInv ξ q = ((LinearEquiv.ofBijective (gramOp ξ q).toLinearMap
          hbij).symm.toContinuousLinearEquiv).toContinuousLinearMap := by
        unfold gramOpInv; rw [dite_eq_left hbij]
      have h1 : gramOp ξ q (gramOpInv ξ q w) = w := by
        rw [hhd]
        exact (LinearEquiv.ofBijective (gramOp ξ q).toLinearMap hbij).apply_symm_apply w
      exact h1.trans (hright w).symm
    exact h_inv_eq

theorem measurable_momentumProj_apply
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      momentumProj ξ p.1 p.2 := by
  have hm_mat : Measurable fun q ↦ (gramMatrix ξ q : Fin m → Fin m → ℝ) :=
    measurable_gramMatrix ξ
  have hm_det : Measurable fun q ↦ (gramMatrix ξ q).det :=
    (Continuous.matrix_det (continuous_id :
      Continuous (id : (Fin m → Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ))).measurable.comp hm_mat
  have hm_adj : Measurable fun q ↦ ((gramMatrix ξ q).adjugate : Fin m → Fin m → ℝ) :=
    (Continuous.matrix_adjugate (continuous_id :
      Continuous (id : (Fin m → Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ))).measurable.comp hm_mat
  have hm_adj_ij : ∀ i j : Fin m, Measurable fun q ↦ (gramMatrix ξ q).adjugate i j := fun i j ↦
    measurable_pi_iff.mp (measurable_pi_iff.mp hm_adj i) j
  have hm_inv_ij : ∀ i j : Fin m, Measurable fun q ↦ (gramMatrix ξ q)⁻¹ i j := fun i j ↦ by
    have heq : (fun q ↦ (gramMatrix ξ q)⁻¹ i j) =
        fun q ↦ ((gramMatrix ξ q).det)⁻¹ * (gramMatrix ξ q).adjugate i j := by
      ext q
      rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
    rw [heq]
    exact hm_det.inv.mul (hm_adj_ij i j)
  have hm_ginv : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
      gramOpInv ξ p.1 p.2 := by
    have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        gramOpInv ξ p.1 p.2) =
        fun p ↦ if (gramMatrix ξ p.1).det = 0 then 0
          else WithLp.toLp 2 (Matrix.mulVec (gramMatrix ξ p.1)⁻¹ p.2.ofLp) :=
      funext fun p ↦ gramOpInv_apply_eq_ite_det ξ p.1 p.2
    rw [heq]
    have hmulVec : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        WithLp.toLp 2 (Matrix.mulVec (gramMatrix ξ p.1)⁻¹ p.2.ofLp) := by
      have h_toLp : Measurable (WithLp.toLp 2 : (Fin m → ℝ) → EuclideanSpace ℝ (Fin m)) :=
        WithLp.measurable_toLp 2 (Fin m → ℝ)
      refine h_toLp.comp (measurable_pi_iff.mpr fun i ↦ ?_)
      change Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        ∑ j : Fin m, (gramMatrix ξ p.1)⁻¹ i j * p.2 j
      refine Finset.measurable_sum Finset.univ fun j _ ↦ ?_
      have hj : Measurable fun x : EuclideanSpace ℝ (Fin m) ↦ x j :=
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ).continuous.measurable
      exact ((hm_inv_ij i j).comp measurable_fst).mul (hj.comp measurable_snd)
    exact Measurable.ite ((measurableSet_singleton 0).preimage (hm_det.comp measurable_fst))
      measurable_const hmulVec
  have hm_fd : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      fderiv ℝ ξ p.1 p.2 := TauCeti.measurable_fderiv_apply ℝ ξ
  have hm_term : Measurable fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      normalGrad ξ p.1 (gramOpInv ξ p.1 (fderiv ℝ ξ p.1 p.2)) :=
    (measurable_normalGrad_apply ξ).comp
      (measurable_fst.prodMk (hm_ginv.comp (measurable_fst.prodMk hm_fd)))
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      momentumProj ξ p.1 p.2) =
      fun p ↦ p.2 - normalGrad ξ p.1 (gramOpInv ξ p.1 (fderiv ℝ ξ p.1 p.2)) :=
    funext fun p ↦ momentumProj_apply ξ p.1 p.2
  rw [heq]
  exact measurable_snd.sub hm_term

end GramAndProjection

section DynamicsAndMeasures

variable {n m : ℕ}

/-- Hamiltonian `H(q, p) = V(q) + (1 / 2) ‖p‖²` (Section 3.1), bridged to
`ProbabilityTheory.separableHamiltonian` with identity mass matrix. -/
noncomputable abbrev hamiltonian (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (q p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ProbabilityTheory.separableHamiltonian (1 : Matrix (Fin n) (Fin n) ℝ) V (q, p)

lemma hamiltonian_def (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (q p : EuclideanSpace ℝ (Fin n)) :
    hamiltonian V q p = V q + (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
  rw [hamiltonian, ProbabilityTheory.separableHamiltonian_mk,
    ProbabilityTheory.hmcKineticEnergy_one]

/-- Single Störmer–Verlet (leapfrog) integration step, bridged to
`ProbabilityTheory.leapfrogStep` with identity mass matrix and drift `gradient V`. -/
noncomputable abbrev leapfrogStep (V : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (qp : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  ProbabilityTheory.leapfrogStep (1 : Matrix (Fin n) (Fin n) ℝ) (gradient V) ε qp

lemma leapfrogStep_def (V : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (q p : EuclideanSpace ℝ (Fin n)) :
    Papers.arxiv_2604_22055.leapfrogStep V ε (q, p) =
      let pHalf := p - (ε / 2) • gradient V q
      let qNext := q + ε • pHalf
      (qNext, pHalf - (ε / 2) • gradient V qNext) := by
  dsimp only [Papers.arxiv_2604_22055.leapfrogStep]
  rw [ProbabilityTheory.leapfrogStep_apply, ProbabilityTheory.momentumKick_mk,
    ProbabilityTheory.positionDrift_mk, ProbabilityTheory.momentumKick_mk, inv_one,
    Matrix.toLpLin_one, LinearMap.id_apply]

/-- Time-reversibility of the Störmer–Verlet leapfrog step under momentum flip `(q, p) ↦ (q, -p)`,
proved via `ProbabilityTheory.flippedLeapfrog_involutive`. -/
theorem leapfrogStep_time_reversible (V : EuclideanSpace ℝ (Fin n) → ℝ) (ε : ℝ)
    (q p : EuclideanSpace ℝ (Fin n)) :
    let (q', p') := Papers.arxiv_2604_22055.leapfrogStep V ε (q, p)
    let (q'', p'') := Papers.arxiv_2604_22055.leapfrogStep V ε (q', -p')
    (q'', -p'') = (q, p) := by
  have hinv := ProbabilityTheory.flippedLeapfrog_involutive
    (1 : Matrix (Fin n) (Fin n) ℝ) (gradient V) ε 1 (q, p)
  simpa only [ProbabilityTheory.flippedLeapfrog_apply, ProbabilityTheory.leapfrogTrajectory_one,
    ProbabilityTheory.momentumFlip_def] using hinv

/-- RATTLE constrained integration relation: `(q₁, p₁)` is a valid RATTLE
step from `(q₀, p₀)` with Lagrange multipliers `(lamHalf, lamFull)`, bridged directly to
`NumericalAnalysis.IsStandardRattleStep`. -/
abbrev IsRattleStep (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    (q₀ p₀ q₁ p₁ : EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ lamHalf lamFull : EuclideanSpace ℝ (Fin m),
    NumericalAnalysis.IsStandardRattleStep (ContinuousLinearMap.id ℝ _) (gradient V) ξ ε
      (q₀, p₀) (q₁, p₁) lamHalf lamFull

lemma isRattleStep_iff (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    (q₀ p₀ q₁ p₁ : EuclideanSpace ℝ (Fin n)) :
    IsRattleStep V ξ ε q₀ p₀ q₁ p₁ ↔
      ∃ lamHalf lamFull : EuclideanSpace ℝ (Fin m),
        let pHalf := p₀ - (ε / 2) • gradient V q₀ + normalGrad ξ q₀ lamHalf
        q₁ = q₀ + ε • pHalf ∧
        ξ q₁ = 0 ∧
        p₁ = pHalf - (ε / 2) • gradient V q₁ + normalGrad ξ q₁ lamFull ∧
        fderiv ℝ ξ q₁ p₁ = 0 := by
  simp only [IsRattleStep, NumericalAnalysis.isStandardRattleStep_iff,
    NumericalAnalysis.isGeneralizedRattleStep_iff, ContinuousLinearMap.id_apply, normalGrad_def]
  constructor <;> rintro ⟨lamHalf, lamFull, h1, h2, h3, h4⟩ <;>
    exact ⟨lamHalf, lamFull, h1, h3, h2, h4⟩

/-- Time-reversibility of the RATTLE integration relation under momentum flip `(q, p) ↦ (q, -p)`
whenever the initial state satisfies `ξ q₀ = 0` and `fderiv ℝ ξ q₀ p₀ = 0`, proved via
`NumericalAnalysis.IsGeneralizedRattleStep.reverse_velFlip`. -/
theorem isRattleStep_time_reversible {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {ε : ℝ}
    {q₀ p₀ q₁ p₁ : EuclideanSpace ℝ (Fin n)}
    (hq₀ : ξ q₀ = 0) (hp₀ : fderiv ℝ ξ q₀ p₀ = 0)
    (hstep : IsRattleStep V ξ ε q₀ p₀ q₁ p₁) :
    IsRattleStep V ξ ε q₁ (-p₁) q₀ (-p₀) := by
  rcases hstep with ⟨lamHalf, lamFull, hstd⟩
  have hz₀ : NumericalAnalysis.IsConstrainedState ξ (ContinuousLinearMap.id ℝ _) (q₀, p₀) :=
    (NumericalAnalysis.isConstrainedState_iff).mpr ⟨hq₀, hp₀⟩
  exact ⟨lamFull, lamHalf, hstd.reverse_velFlip hz₀⟩

/-- Multi-step (`L`-step) RATTLE constrained integration trajectory relation (Algorithm 2,
lines 5–8). -/
inductive IsRattleTrajectory (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (δ : ℝ) :
    ℕ → (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) →
    (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → Prop
  | zero (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
      IsRattleTrajectory V ξ δ 0 z z
  | succ {L : ℕ} {z₀ z₁ z₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
      IsRattleTrajectory V ξ δ L z₀ z₁ →
      IsRattleStep V ξ δ z₁.1 z₁.2 z₂.1 z₂.2 →
      IsRattleTrajectory V ξ δ (L + 1) z₀ z₂

private lemma isRattleTrajectory_cons {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {δ : ℝ} {L : ℕ}
    {z₀ z₁ z₂ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (h1 : IsRattleStep V ξ δ z₀.1 z₀.2 z₁.1 z₁.2)
    (hrest : IsRattleTrajectory V ξ δ L z₁ z₂) :
    IsRattleTrajectory V ξ δ (L + 1) z₀ z₂ := by
  induction hrest generalizing z₀ with
  | zero => exact IsRattleTrajectory.succ (IsRattleTrajectory.zero z₀) h1
  | succ _ hstep ih => exact IsRattleTrajectory.succ (ih h1) hstep

theorem isRattleTrajectory_constrained_final {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {δ : ℝ} {L : ℕ}
    {z₀ z₁ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hz₀ : NumericalAnalysis.IsConstrainedState ξ (ContinuousLinearMap.id ℝ _) z₀)
    (htraj : IsRattleTrajectory V ξ δ L z₀ z₁) :
    NumericalAnalysis.IsConstrainedState ξ (ContinuousLinearMap.id ℝ _) z₁ := by
  cases htraj with
  | zero => exact hz₀
  | succ _ hstep =>
    rcases hstep with ⟨_, _, hstd⟩
    exact hstd.state_final

/-- Multi-step time-reversibility of `IsRattleTrajectory` under momentum flip `(q, p) ↦ (q, -p)`. -/
theorem isRattleTrajectory_time_reversible {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} {δ : ℝ} {L : ℕ}
    {z₀ z₁ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hz₀ : NumericalAnalysis.IsConstrainedState ξ (ContinuousLinearMap.id ℝ _) z₀)
    (htraj : IsRattleTrajectory V ξ δ L z₀ z₁) :
    IsRattleTrajectory V ξ δ L (ProbabilityTheory.momentumFlip z₁)
      (ProbabilityTheory.momentumFlip z₀) := by
  induction htraj with
  | zero z => exact IsRattleTrajectory.zero (ProbabilityTheory.momentumFlip z)
  | @succ L' z₀ z₁ z₂ hprev hstep ih =>
    have hz₁ := isRattleTrajectory_constrained_final hz₀ hprev
    rw [NumericalAnalysis.isConstrainedState_iff, ContinuousLinearMap.id_apply] at hz₁
    have hrev : IsRattleStep V ξ δ (ProbabilityTheory.momentumFlip z₂).1
        (ProbabilityTheory.momentumFlip z₂).2 (ProbabilityTheory.momentumFlip z₁).1
        (ProbabilityTheory.momentumFlip z₁).2 :=
      isRattleStep_time_reversible hz₁.1 hz₁.2 hstep
    exact isRattleTrajectory_cons hrev (ih hz₀)

/-- Cotangent momentum projection `momentumProj ξ q pTilde` places `(q, p)` in
`NumericalAnalysis.IsConstrainedState` whenever `q ∈ implicitManifold ξ`. -/
theorem isConstrainedState_momentumProj
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : ConstraintAssumptions ξ) {q : EuclideanSpace ℝ (Fin n)}
    (hq : q ∈ implicitManifold ξ) (pTilde : EuclideanSpace ℝ (Fin n)) :
    NumericalAnalysis.IsConstrainedState ξ (ContinuousLinearMap.id ℝ _)
      (q, momentumProj ξ q pTilde) := by
  rw [NumericalAnalysis.isConstrainedState_iff, ContinuousLinearMap.id_apply]
  exact ⟨(mem_implicitManifold_iff).mp hq, fderiv_comp_momentumProj hξ hq pTilde⟩

/-- Surface measure `σ_M` on the `(n - m)`-dimensional implicit manifold `M ⊆ ℝ^n`,
given by Euclidean Hausdorff measure `μHE[n - m]` restricted to `M`. -/
noncomputable def surfaceMeasure (n m : ℕ)
    (M : Set (EuclideanSpace ℝ (Fin n))) : Measure (EuclideanSpace ℝ (Fin n)) :=
  (μHE[n - m]).restrict M

lemma surfaceMeasure_def (n m : ℕ) (M : Set (EuclideanSpace ℝ (Fin n))) :
    surfaceMeasure n m M = (μHE[n - m]).restrict M := by
  rfl

/-- Unnormalized density of the target measure on `M`: `q ↦ exp (-V(q))`. -/
noncomputable def targetWeight (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-V q))

lemma targetWeight_def (V : EuclideanSpace ℝ (Fin n) → ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    targetWeight V q = ENNReal.ofReal (Real.exp (-V q)) := by
  rfl

@[simp]
lemma targetWeight_pos (V : EuclideanSpace ℝ (Fin n) → ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    0 < targetWeight V q :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

@[simp]
lemma targetWeight_ne_top (V : EuclideanSpace ℝ (Fin n) → ℝ) (q : EuclideanSpace ℝ (Fin n)) :
    targetWeight V q ≠ ⊤ :=
  ENNReal.ofReal_ne_top

/-- Target probability measure `μ(dq) ∝ exp (-V(q)) σ_M(dq)`. -/
noncomputable def targetMeasure (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  normalizedDensityMeasure (surfaceMeasure n m (implicitManifold ξ)) (targetWeight V)

lemma targetMeasure_def (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    targetMeasure V ξ =
      normalizedDensityMeasure (surfaceMeasure n m (implicitManifold ξ)) (targetWeight V) := by
  rfl

/-- Target probability measure `μ` pulled back onto the manifold subtype `↥(implicitManifold ξ)`. -/
noncomputable def manifoldTargetMeasure
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Measure (↥(implicitManifold ξ)) :=
  Measure.comap Subtype.val (targetMeasure V ξ)

lemma manifoldTargetMeasure_def
    (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    manifoldTargetMeasure V ξ = Measure.comap Subtype.val (targetMeasure V ξ) := by
  rfl

theorem manifoldTargetMeasure_apply
    {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hξ : Continuous ξ) (S : Set (↥(implicitManifold ξ))) :
    manifoldTargetMeasure V ξ S = targetMeasure V ξ (Subtype.val '' S) := by
  have hemb : MeasurableEmbedding
      (Subtype.val : ↥(implicitManifold ξ) → EuclideanSpace ℝ (Fin n)) :=
    MeasurableEmbedding.subtype_coe (isClosed_implicitManifold hξ).measurableSet
  rw [manifoldTargetMeasure_def, hemb.comap_apply]

/-- Unnormalized density of the tubular relaxation `π_ε`:
`x ↦ exp (-V(x) - ‖ξ(x)‖² / ε)`. -/
noncomputable def relaxedWeight (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-V x - ‖ξ x‖ ^ 2 / ε))

lemma relaxedWeight_def (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    relaxedWeight V ξ ε x = ENNReal.ofReal (Real.exp (-V x - ‖ξ x‖ ^ 2 / ε)) := by
  rfl

@[simp]
lemma relaxedWeight_pos (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    0 < relaxedWeight V ξ ε x :=
  ENNReal.ofReal_pos.mpr (Real.exp_pos _)

@[simp]
lemma relaxedWeight_ne_top (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    relaxedWeight V ξ ε x ≠ ⊤ :=
  ENNReal.ofReal_ne_top

theorem measurable_relaxedWeight {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} (ε : ℝ)
    (hV : Continuous V) (hξ : Continuous ξ) :
    Measurable (relaxedWeight V ξ ε) := by
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
  exact (hV.neg.sub ((hξ.norm.pow 2).div_const ε)).measurable

/-- Tubular relaxed normalizing constant `Z_ε = ∫ exp (-V(x) - ‖ξ(x)‖² / ε) dx`. -/
noncomputable def relaxedNormalizer (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-V x - ‖ξ x‖ ^ 2 / ε)

lemma relaxedNormalizer_def (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    relaxedNormalizer V ξ ε =
      ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-V x - ‖ξ x‖ ^ 2 / ε) := by
  rfl

/-- Tubular relaxed probability measure `π_ε(dx) ∝ exp (-V(x) - ‖ξ(x)‖² / ε) dx`. -/
noncomputable def relaxedMeasure (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  normalizedDensityMeasure volume (relaxedWeight V ξ ε)

lemma relaxedMeasure_def (V : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (ε : ℝ) :
    relaxedMeasure V ξ ε = normalizedDensityMeasure volume (relaxedWeight V ξ ε) := by
  rfl

theorem isProbabilityMeasure_relaxedMeasure {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hV : PotentialAssumptions V) (hξ : Continuous ξ) {ε : ℝ} (hε : 0 < ε) :
    IsProbabilityMeasure (relaxedMeasure V ξ ε) := by
  rw [relaxedMeasure_def]
  refine isProbabilityMeasure_normalizedDensityMeasure ?_ ?_
  · rw [lintegral_pos_iff_support (measurable_relaxedWeight ε hV.smooth.continuous hξ)]
    have hsupp : Function.support (relaxedWeight V ξ ε) = univ := by
      ext x
      simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
      exact (relaxedWeight_pos V ξ ε x).ne'
    rw [hsupp]
    exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos)
      (measure_mono (subset_univ _))
  · have hle : ∀ x : EuclideanSpace ℝ (Fin n),
        relaxedWeight V ξ ε x ≤ ENNReal.ofReal (Real.exp (-V x)) := by
      intro x
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      linarith [div_nonneg (sq_nonneg ‖ξ x‖) hε.le]
    have hint : ∫⁻ x, ENNReal.ofReal (Real.exp (-V x)) ∂volume < ⊤ :=
      (hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun _ ↦
        (Real.exp_pos _).le)).mp hV.integrable_exp.hasFiniteIntegral
    exact ((lintegral_mono hle).trans_lt hint).ne

theorem relaxedNormalizer_pos {V : EuclideanSpace ℝ (Fin n) → ℝ}
    {ξ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hV : PotentialAssumptions V) (hξ : Continuous ξ) {ε : ℝ} (hε : 0 < ε) :
    0 < relaxedNormalizer V ξ ε := by
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-V x - ‖ξ x‖ ^ 2 / ε)) volume := by
    refine hV.integrable_exp.mono ?_ (Filter.Eventually.of_forall fun x ↦ ?_)
    · exact ((Real.continuous_exp.comp (hV.smooth.continuous.neg.sub
        ((hξ.norm.pow 2).div_const ε))).measurable).aestronglyMeasurable
    · simp only [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
      linarith [div_nonneg (sq_nonneg ‖ξ x‖) hε.le]
  rw [relaxedNormalizer_def,
    integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hint]
  have hsupp : Function.support (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-V x - ‖ξ x‖ ^ 2 / ε)) = univ := by
    ext x
    simp only [Function.mem_support, ne_eq, mem_univ, iff_true]
    exact (Real.exp_pos _).ne'
  rw [hsupp]
  exact lt_of_lt_of_le (Metric.measure_ball_pos volume (0 : EuclideanSpace ℝ (Fin n)) one_pos)
    (measure_mono (subset_univ _))

end DynamicsAndMeasures

end Papers.arxiv_2604_22055
