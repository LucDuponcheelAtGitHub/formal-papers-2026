module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Younghwan Cho, Richard Sowers, "Koopman
   Representations for Non-Vanishing Time Intervals: An Optimization Approach and Sampling
   Effects", arXiv:2604.11715 (v1), https://arxiv.org/abs/2604.11715. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Dynamics.KoopmanOperator.Basic
public import PaperLib.Dynamics.KoopmanOperator.ContinuousFlow
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.ODE.GlobalSolution

import PaperLib.Analysis.Matrix.HermitianRayleigh
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Koopman Operator Preliminaries and Optimization Problem Formulation

This module formalizes Section II (*Preliminaries*) and the optimization problem formulation in
Section III (*Problem formulation*) of Cho and Sowers (`arXiv:2604.11715v1`):

1. **Continuous-time flows and Koopman operator groups (Section II)**:
   - The integral flow equation Eq. (1) (`main.tex:128`) on `EuclideanSpace ℝ (Fin D)` and its
     equivalence with the differential initial-value problem `d/dt Φ_t(x) = V(Φ_t(x))`,
     `Φ_0(x) = x` for continuous vector fields `V`.
   - The Koopman composition operator family `{K_t}_{t ∈ ℝ}` acting on complex observables
     `f : X → ℂ` by `(K_t f)(x) = f(Φ_t(x))`, its group law under `IsFlowGroup`, canonical
     bridges to `_root_.Flow ℝ X`, `Flow.koopmanOp`, and `Flow.IsKoopmanEigenfunction`, and
     unitarity of `MeasureTheory.koopmanL2CLM` on `Lp ℂ 2 μ`.
   - Koopman eigenpairs `(eeig, lam)` satisfying Eq. (2) (`main.tex:131`,
     `eeig(Φ_t(x)) = e^{lam * t} eeig(x)`) and multiplicative/semigroup closure of the point
     spectrum under products, powers, and nonnegative integer linear combinations `n * γ + m * δ`.
2. **Empirical Koopman residual loss and Hermitian matrix formulation (Section III)**:
   - Sampled time intervals `Δt_n = t_{n+1} - t_n`, the empirical residual loss `L(φ, lam)`,
     nonnegativity, exact zero-loss characterization, and vanishing on
     true Koopman eigenpairs along sampled flow trajectories.
   - Dictionary observables `a† G(x) = star a ⬝ᵥ G(x)`, sample residual vectors, and the
     `M × M` covariance-like matrix `C(lam)`, together with the quadratic
     form identity `L(a† G, lam) = a† C(lam) a`.
   - The real-imaginary parameterization `lam = α + i β`, Hermiticity and positive
     semidefiniteness of `C(α, β)`, nonnegativity of its spectrum, and the Rayleigh-quotient
     reduction of the unit-norm constrained minimization problem Eq. (5) (both
     pointwise and jointly over `(α, β, a)`) to the smallest-eigenvalue problem
     Eq. (6) using canonical `Matrix.IsHermitian.minEigenvalue`.

## Main declarations

- `Papers.arxiv_2604_11715.IsIntegralFlow`, `Papers.arxiv_2604_11715.IsDifferentialFlow`,
  `Papers.arxiv_2604_11715.isIntegralFlow_iff_isDifferentialFlow`,
  `Papers.arxiv_2604_11715.IsFlowGroup`, `Papers.arxiv_2604_11715.toFlow`,
  `Papers.arxiv_2604_11715.globalSolutionFlow`,
  `Papers.arxiv_2604_11715.eq_globalSolution_of_isIntegralFlow`.
- `Papers.arxiv_2604_11715.koopmanOp`, `Papers.arxiv_2604_11715.IsKoopmanEigenpair`,
  `Papers.arxiv_2604_11715.isKoopmanEigenpair_iff_koopmanOp`,
  `Papers.arxiv_2604_11715.isKoopmanEigenpair_iff_flow_isKoopmanEigenfunction`,
  `Papers.arxiv_2604_11715.koopmanL2CLM_mem_unitary_of_isFlowGroup`,
  `Papers.arxiv_2604_11715.IsKoopmanEigenpair.pow_mul_pow`: Koopman operator action, `L²`
  unitarity, eigenpair equation Eq. (2), and polynomial eigenvalue closure.
- `Papers.arxiv_2604_11715.timeInterval`, `Papers.arxiv_2604_11715.empiricalKoopmanLoss`,
  `Papers.arxiv_2604_11715.empiricalKoopmanLoss_eq_zero_iff`,
  `Papers.arxiv_2604_11715.empiricalKoopmanLoss_eq_zero_of_isKoopmanEigenpair`: empirical loss
  and Eq. (3).
- `Papers.arxiv_2604_11715.dictObservable`,
  `Papers.arxiv_2604_11715.dictObservable_injective_of_linearIndependent`,
  `Papers.arxiv_2604_11715.dictResidual`, `Papers.arxiv_2604_11715.koopmanLossMatrix`,
  `Papers.arxiv_2604_11715.empiricalKoopmanLoss_dictObservable_eq`: dictionary observable,
  residual matrix Eq. (4), and quadratic form identity `L(a† G, lam) = a† C(lam) a`.
- `Papers.arxiv_2604_11715.matC`, `Papers.arxiv_2604_11715.paramLoss`,
  `Papers.arxiv_2604_11715.posSemidef_matC`, `Papers.arxiv_2604_11715.isHermitian_matC`,
  `Papers.arxiv_2604_11715.lambdaM`, `Papers.arxiv_2604_11715.uM`,
  `Papers.arxiv_2604_11715.star_dotProduct_uM`, `Papers.arxiv_2604_11715.mulVec_uM`,
  `Papers.arxiv_2604_11715.isLeast_paramLoss_unit_sphere`,
  `Papers.arxiv_2604_11715.isLeast_paramLoss_l2_unit_sphere`,
  `Papers.arxiv_2604_11715.isLeast_paramLoss_joint_iff`: properties of Eq. (5)
  and reduction to Eq. (6).

## Source correspondence

- `main.tex` (`arXiv:2604.11715v1`):
  - Section II, Eq. (1) (lines 125–129): `IsIntegralFlow`, `IsDifferentialFlow`,
    `isIntegralFlow_iff_isDifferentialFlow`, `toFlow`, `isDifferentialFlow_globalSolution`,
    `isIntegralFlow_globalSolution`, `isFlowGroup_globalSolution`, `globalSolutionFlow`,
    `eq_globalSolution_of_isIntegralFlow`, `koopmanOp`.
  - Section II, Eq. (2) (lines 130–133):
    `koopmanL2CLM_mem_unitary_of_isFlowGroup`, `IsKoopmanEigenpair`,
    `isKoopmanEigenpair_iff_koopmanOp`, `IsKoopmanEigenpair.mul`,
    `IsKoopmanEigenpair.pow`, `IsKoopmanEigenpair.pow_mul_pow`.
  - Section III, Eq. (3) (lines 136–144): `timeInterval`, `empiricalKoopmanLoss`,
    `empiricalKoopmanLoss_eq_zero_iff`, `empiricalKoopmanLoss_eq_zero_of_isKoopmanEigenpair`.
  - Section III, Eq. (4) (lines 149–164): `dictObservable`,
    `dictObservable_injective_of_linearIndependent`, `dictResidual`, `koopmanLossMatrix`,
    `empiricalKoopmanLoss_dictObservable_eq`, `ofReal_empiricalKoopmanLoss_dictObservable_eq`.
  - Section III, Eq. (5) and Eq. (6) (lines 173–189):
    `complexEig`, `matC`, `paramLoss`, `posSemidef_matC`, `isHermitian_matC`,
    `smallestUnitEigenvector`, `lambdaM`, `uM`, `norm_toLp_sq_eq_one_iff`,
    `star_dotProduct_uM`, `mulVec_uM`, `lambdaM_le_paramLoss_of_unit`, `paramLoss_uM`,
    `isLeast_paramLoss_unit_sphere`, `isLeast_paramLoss_l2_unit_sphere`,
    `sInf_paramLoss_unit_sphere_eq_sInf_lambdaM`, `isLeast_paramLoss_joint_iff`.

## Formalization Notes

See `README.md#formalization-notes` for source discrepancies recorded for Section III (line
180, `β`-symmetry for complex dictionaries) and the Section IV proof of Proposition 2 (lines
289–294, matrix expansion formula).
-/

public section

namespace Papers.arxiv_2604_11715

open Filter Function MeasureTheory Matrix Set
open scoped BigOperators ComplexConjugate ComplexOrder InnerProductSpace Matrix NNReal Topology

/-! ### 1. Continuous-Time Flows and Koopman Operator Groups (Section II) -/

section Preliminaries

variable {D : ℕ}

/-- A family of maps `Φ : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)` satisfies the
integral flow equation Eq. (1) (`main.tex:128`) for a vector field
`V : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)` if `s ↦ V (Φ s x)` is interval-integrable
on `[0, t]` and `Φ t x = x + ∫ s in 0..t, V (Φ s x)` for every `x` and `t`. -/
@[nolint defsWithUnderscore]
def IsIntegralFlow (V : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (Φ : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) : Prop :=
  ∀ (x : EuclideanSpace ℝ (Fin D)) (t : ℝ),
    IntervalIntegrable (fun s ↦ V (Φ s x)) volume 0 t ∧
      Φ t x = x + ∫ s in (0 : ℝ)..t, V (Φ s x)

/-- Definitional unfolding of `IsIntegralFlow`. -/
lemma isIntegralFlow_def (V : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (Φ : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) :
    IsIntegralFlow V Φ =
      (∀ (x : EuclideanSpace ℝ (Fin D)) (t : ℝ),
        IntervalIntegrable (fun s ↦ V (Φ s x)) volume 0 t ∧
          Φ t x = x + ∫ s in (0 : ℝ)..t, V (Φ s x)) := by
  rfl

/-- Logical characterization of `IsIntegralFlow`. -/
@[simp, grind =]
lemma isIntegralFlow_iff {V : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {Φ : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} :
    IsIntegralFlow V Φ ↔
      ∀ (x : EuclideanSpace ℝ (Fin D)) (t : ℝ),
        IntervalIntegrable (fun s ↦ V (Φ s x)) volume 0 t ∧
          Φ t x = x + ∫ s in (0 : ℝ)..t, V (Φ s x) :=
  Iff.rfl

/-- Any integral flow satisfies the initial condition `Φ 0 x = x`. -/
theorem IsIntegralFlow.apply_zero {V : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {Φ : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hΦ : IsIntegralFlow V Φ) (x : EuclideanSpace ℝ (Fin D)) :
    Φ 0 x = x := by
  have h := (hΦ x 0).2
  simpa using h

/-- Differential formulation of a continuous-time flow: `Φ 0 x = x` and
`d/dt Φ t x = V (Φ t x)` for all `x ∈ ℝ^D` and `t ∈ ℝ`. -/
@[nolint defsWithUnderscore]
def IsDifferentialFlow (V : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (Φ : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) : Prop :=
  ∀ x : EuclideanSpace ℝ (Fin D),
    Φ 0 x = x ∧ ∀ t : ℝ, HasDerivAt (fun s ↦ Φ s x) (V (Φ t x)) t

/-- Definitional unfolding of `IsDifferentialFlow`. -/
lemma isDifferentialFlow_def (V : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (Φ : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)) :
    IsDifferentialFlow V Φ =
      (∀ x : EuclideanSpace ℝ (Fin D),
        Φ 0 x = x ∧ ∀ t : ℝ, HasDerivAt (fun s ↦ Φ s x) (V (Φ t x)) t) := by
  rfl

/-- Logical characterization of `IsDifferentialFlow`. -/
@[simp, grind =]
lemma isDifferentialFlow_iff {V : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {Φ : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} :
    IsDifferentialFlow V Φ ↔
      ∀ x : EuclideanSpace ℝ (Fin D),
        Φ 0 x = x ∧ ∀ t : ℝ, HasDerivAt (fun s ↦ Φ s x) (V (Φ t x)) t :=
  Iff.rfl

/-- By the Fundamental Theorem of Calculus, any differential flow of a continuous vector field
`V` on `ℝ^D` satisfies the integral flow equation Eq. (1) (`main.tex:128`). -/
theorem IsDifferentialFlow.isIntegralFlow
    {V : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {Φ : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hV : Continuous V) (hΦ : IsDifferentialFlow V Φ) :
    IsIntegralFlow V Φ := by
  intro x t
  have hcont_Φ : Continuous fun s ↦ Φ s x :=
    continuous_iff_continuousAt.mpr fun s ↦ ((hΦ x).2 s).continuousAt
  have hcont_VΦ : Continuous fun s ↦ V (Φ s x) := hV.comp hcont_Φ
  have hint : IntervalIntegrable (fun s ↦ V (Φ s x)) volume 0 t :=
    hcont_VΦ.intervalIntegrable 0 t
  refine ⟨hint, ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ Φ s x) (f' := fun s ↦ V (Φ s x))
    (fun s _ ↦ (hΦ x).2 s) hint
  rw [hftc, (hΦ x).1, add_sub_cancel]

/-- Conversely, for a continuous vector field `V` and time-continuous trajectory family `Φ`,
the integral flow equation Eq. (1) (`main.tex:128`) implies the differential flow equation
`d/dt Φ t x = V (Φ t x)`. -/
theorem IsIntegralFlow.isDifferentialFlow
    {V : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {Φ : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hV : Continuous V) (hΦ_cont : ∀ x, Continuous fun t ↦ Φ t x)
    (hΦ : IsIntegralFlow V Φ) :
    IsDifferentialFlow V Φ := by
  intro x
  refine ⟨hΦ.apply_zero x, fun t ↦ ?_⟩
  have hcont_VΦ : Continuous fun s ↦ V (Φ s x) := hV.comp (hΦ_cont x)
  have hderiv_int :
      HasDerivAt (fun u ↦ ∫ s in (0 : ℝ)..u, V (Φ s x)) (V (Φ t x)) t :=
    (intervalIntegral.integral_hasStrictDerivAt_right
      (hcont_VΦ.intervalIntegrable 0 t)
      (hcont_VΦ.stronglyMeasurableAtFilter volume (𝓝 t))
      hcont_VΦ.continuousAt).hasDerivAt
  have hderiv_add :
      HasDerivAt (fun u ↦ x + ∫ s in (0 : ℝ)..u, V (Φ s x)) (0 + V (Φ t x)) t :=
    (hasDerivAt_const t x).add hderiv_int
  rw [zero_add] at hderiv_add
  exact hderiv_add.congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun u ↦ (hΦ x u).2)

/-- For a continuous vector field `V` and time-continuous family `Φ`, the integral flow equation
Eq. (1) (`main.tex:128`) is equivalent to the differential flow equation. -/
theorem isIntegralFlow_iff_isDifferentialFlow
    {V : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {Φ : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hV : Continuous V) (hΦ_cont : ∀ x, Continuous fun t ↦ Φ t x) :
    IsIntegralFlow V Φ ↔ IsDifferentialFlow V Φ :=
  ⟨hΦ_cont |> IsIntegralFlow.isDifferentialFlow hV, IsDifferentialFlow.isIntegralFlow hV⟩

/-- A family of maps `Φ : ℝ → X → X` forms a continuous-time **flow group** if `Φ 0 x = x` and
`Φ (s + t) x = Φ s (Φ t x)` for all `s, t ∈ ℝ` and `x ∈ X`. -/
@[nolint defsWithUnderscore]
def IsFlowGroup {X : Type*} (Φ : ℝ → X → X) : Prop :=
  (∀ x : X, Φ 0 x = x) ∧ ∀ (s t : ℝ) (x : X), Φ (s + t) x = Φ s (Φ t x)

/-- Definitional unfolding of `IsFlowGroup`. -/
lemma isFlowGroup_def {X : Type*} (Φ : ℝ → X → X) :
    IsFlowGroup Φ = ((∀ x : X, Φ 0 x = x) ∧ ∀ (s t : ℝ) (x : X), Φ (s + t) x = Φ s (Φ t x)) := by
  rfl

/-- Logical characterization of `IsFlowGroup`. -/
@[simp, grind =]
lemma isFlowGroup_iff {X : Type*} {Φ : ℝ → X → X} :
    IsFlowGroup Φ ↔ (∀ x : X, Φ 0 x = x) ∧ ∀ (s t : ℝ) (x : X), Φ (s + t) x = Φ s (Φ t x) :=
  Iff.rfl

/-- Identity law `Φ 0 x = x` of a flow group. -/
theorem IsFlowGroup.apply_zero {X : Type*} {Φ : ℝ → X → X} (hΦ : IsFlowGroup Φ) (x : X) :
    Φ 0 x = x :=
  hΦ.1 x

/-- Composition law `Φ (s + t) x = Φ s (Φ t x)` of a flow group. -/
theorem IsFlowGroup.apply_add {X : Type*} {Φ : ℝ → X → X} (hΦ : IsFlowGroup Φ)
    (s t : ℝ) (x : X) :
    Φ (s + t) x = Φ s (Φ t x) :=
  hΦ.2 s t x

/-- Along a flow group trajectory `x(t) = Φ_t(x₀)`, advancing from time `t₁` by `t₂ - t₁` reaches
`Φ_{t₂}(x₀)`. -/
theorem IsFlowGroup.step_sub {X : Type*} {Φ : ℝ → X → X} (hΦ : IsFlowGroup Φ)
    (t₁ t₂ : ℝ) (x₀ : X) :
    Φ (t₂ - t₁) (Φ t₁ x₀) = Φ t₂ x₀ := by
  rw [← hΦ.apply_add, sub_add_cancel]

/-- Any canonical `Mathlib` continuous flow `φ : Flow ℝ X` satisfies `IsFlowGroup ⇑φ`. -/
theorem IsFlowGroup.of_flow {X : Type*} [TopologicalSpace X] (φ : Flow ℝ X) :
    IsFlowGroup ⇑φ :=
  ⟨fun x ↦ congrFun φ.map_zero x, φ.map_add⟩

/-- Bundle a time-state continuous `IsFlowGroup` as a canonical `_root_.Flow ℝ X`. -/
@[nolint defsWithUnderscore]
def toFlow {X : Type*} [TopologicalSpace X] (Φ : ℝ → X → X) (hΦ : IsFlowGroup Φ)
    (hcont : Continuous (Function.uncurry Φ)) : Flow ℝ X where
  toFun := Φ
  cont' := hcont
  map_add' := hΦ.2
  map_zero' := hΦ.1

/-- Evaluation of `toFlow Φ hΦ hcont`. -/
@[simp, grind =]
lemma toFlow_apply {X : Type*} [TopologicalSpace X] (Φ : ℝ → X → X) (hΦ : IsFlowGroup Φ)
    (hcont : Continuous (Function.uncurry Φ)) (t : ℝ) (x : X) :
    toFlow Φ hΦ hcont t x = Φ t x := by
  rfl

/-- For a globally Lipschitz vector field `V : ℝ^D → ℝ^D`, the canonical global ODE solution
`ODE.globalSolution V hv` satisfies `IsDifferentialFlow V` (Section II, line 126). -/
theorem isDifferentialFlow_globalSolution {V : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {K : ℝ≥0} (hv : LipschitzWith K V) :
    IsDifferentialFlow V (fun t x ↦ ODE.globalSolution V hv x t) :=
  fun x ↦ ⟨ODE.globalSolution_zero V hv x, fun t ↦ ODE.hasDerivAt_globalSolution V hv x t⟩

/-- For a globally Lipschitz vector field `V : ℝ^D → ℝ^D`, `ODE.globalSolution V hv` solves the
integral flow equation Eq. (1) (`main.tex:128`) (Section II, lines 126–128). -/
theorem isIntegralFlow_globalSolution {V : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {K : ℝ≥0} (hv : LipschitzWith K V) :
    IsIntegralFlow V (fun t x ↦ ODE.globalSolution V hv x t) :=
  (isDifferentialFlow_globalSolution hv).isIntegralFlow hv.continuous

/-- For a globally Lipschitz vector field `V : ℝ^D → ℝ^D`, `ODE.globalSolution V hv` forms a
one-parameter flow group. -/
theorem isFlowGroup_globalSolution {V : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {K : ℝ≥0} (hv : LipschitzWith K V) :
    IsFlowGroup (fun t x ↦ ODE.globalSolution V hv x t) :=
  ⟨ODE.globalSolution_zero V hv,
    fun s t x ↦ by dsimp only; rw [add_comm, ODE.globalSolution_add]⟩

/-- The canonical `_root_.Flow ℝ (EuclideanSpace ℝ (Fin D))` generated by a globally Lipschitz
vector field `V` via `ODE.globalSolution`. -/
@[nolint defsWithUnderscore]
noncomputable def globalSolutionFlow {V : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {K : ℝ≥0} (hv : LipschitzWith K V) : Flow ℝ (EuclideanSpace ℝ (Fin D)) :=
  toFlow (fun t x ↦ ODE.globalSolution V hv x t) (isFlowGroup_globalSolution hv)
    (ODE.continuous_globalSolution V hv)

/-- Evaluation of `globalSolutionFlow`. -/
@[simp, grind =]
lemma globalSolutionFlow_apply {V : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    {K : ℝ≥0} (hv : LipschitzWith K V) (t : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    globalSolutionFlow hv t x = ODE.globalSolution V hv x t := by
  rfl

/-- Uniqueness of solutions to Eq. (1) (`main.tex:128`): if `V` is Lipschitz continuous and `Φ` is
time-continuous and solves `IsIntegralFlow V Φ`, then `Φ t x = ODE.globalSolution V hv x t`. -/
theorem eq_globalSolution_of_isIntegralFlow
    {V : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)} {K : ℝ≥0} (hv : LipschitzWith K V)
    {Φ : ℝ → EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)}
    (hΦ_cont : ∀ x, Continuous fun t ↦ Φ t x) (hΦ : IsIntegralFlow V Φ) (t : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    Φ t x = ODE.globalSolution V hv x t := by
  have hdiff := hΦ.isDifferentialFlow hv.continuous hΦ_cont
  have huniq := ODE.eq_globalSolution V hv (γ := fun s ↦ Φ s x) (fun s ↦ (hdiff x).2 s)
  rw [(hdiff x).1] at huniq
  exact congrFun huniq t

/-- The **Koopman composition operator** `K_t` associated with a flow map `Φ : ℝ → X → X` at time
`t ∈ ℝ`, acting `ℂ`-linearly on observables `f : X → ℂ` by `(K_t f)(x) = f(Φ_t(x))`. -/
@[nolint defsWithUnderscore]
def koopmanOp {X : Type*} (Φ : ℝ → X → X) (t : ℝ) : (X → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun f := f ∘ Φ t
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `koopmanOp`. -/
lemma koopmanOp_def {X : Type*} (Φ : ℝ → X → X) (t : ℝ) (f : X → ℂ) :
    koopmanOp Φ t f = f ∘ Φ t := by
  rfl

/-- Pointwise evaluation of `koopmanOp`: `(K_t f)(x) = f(Φ_t(x))`. -/
@[simp, grind =]
lemma koopmanOp_apply {X : Type*} (Φ : ℝ → X → X) (t : ℝ) (f : X → ℂ) (x : X) :
    koopmanOp Φ t f x = f (Φ t x) := by
  rfl

/-- The Koopman operator preserves pointwise products of observables. -/
@[simp]
lemma koopmanOp_mul {X : Type*} (Φ : ℝ → X → X) (t : ℝ) (f g : X → ℂ) :
    koopmanOp Φ t (f * g) = koopmanOp Φ t f * koopmanOp Φ t g := by
  rfl

/-- The Koopman operator fixes constant observables. -/
@[simp]
lemma koopmanOp_const {X : Type*} (Φ : ℝ → X → X) (t : ℝ) (c : ℂ) :
    koopmanOp Φ t (fun _ ↦ c) = fun _ ↦ c := by
  rfl

/-- For a flow group `Φ`, `K_0` is the identity operator on observables. -/
theorem IsFlowGroup.koopmanOp_zero {X : Type*} {Φ : ℝ → X → X} (hΦ : IsFlowGroup Φ) :
    koopmanOp Φ 0 = LinearMap.id := by
  ext f x
  simp [hΦ.apply_zero]

/-- For a flow group `Φ`, the Koopman family satisfies the one-parameter group law
`K_{s + t} = K_t ∘ K_s = K_s ∘ K_t`. -/
theorem IsFlowGroup.koopmanOp_add {X : Type*} {Φ : ℝ → X → X} (hΦ : IsFlowGroup Φ) (s t : ℝ) :
    koopmanOp Φ (s + t) = (koopmanOp Φ s).comp (koopmanOp Φ t) := by
  ext f x
  simp [← hΦ.apply_add, add_comm]

/-- Compatibility with canonical `Flow.koopmanOp` on continuous observables `C(X, ℂ)`. -/
theorem koopmanOp_eq_flow_koopmanOp {X : Type*} [TopologicalSpace X] (φ : Flow ℝ X) (t : ℝ)
    (f : C(X, ℂ)) :
    koopmanOp ⇑φ t (f : X → ℂ) = ⇑(φ.koopmanOp t f) := by
  rfl

/-- Bridge between the pointwise Koopman operator `koopmanOp` and the canonical `L²` Koopman
operator `MeasureTheory.koopmanL2CLM` when `Φ t` preserves a measure `μ`. -/
theorem coeFn_koopmanL2CLM_eq_koopmanOp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (Φ : ℝ → X → X) (t : ℝ) (hΦ : MeasurePreserving (Φ t) μ μ) (φ : Lp ℂ 2 μ) :
    ⇑(MeasureTheory.koopmanL2CLM (Φ t) hΦ φ) =ᵐ[μ] koopmanOp Φ t ⇑φ :=
  MeasureTheory.coeFn_koopmanL2 (Φ t) hΦ φ

/-- For a measure-preserving flow group `Φ`, the `L²` Koopman operator
`MeasureTheory.koopmanL2CLM (Φ t) ht` is unitary on `Lp ℂ 2 μ` with inverse generated by
`Φ (-t)` (Section II, line 130). -/
theorem koopmanL2CLM_mem_unitary_of_isFlowGroup {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Φ : ℝ → X → X} (hΦ : IsFlowGroup Φ) (t : ℝ) (ht : MeasurePreserving (Φ t) μ μ)
    (ht_neg : MeasurePreserving (Φ (-t)) μ μ) :
    MeasureTheory.koopmanL2CLM (Φ t) ht ∈ unitary (Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ) :=
  MeasureTheory.koopmanL2CLM_mem_unitary ht ht_neg
    (ae_of_all μ fun x ↦ by simp [← hΦ.apply_add, hΦ.apply_zero])

/-- For a measure-preserving flow group `Φ`, the spectrum of the unitary `L²` Koopman operator
lies on the unit circle `Metric.sphere (0 : ℂ) 1` (Section II, line 130). -/
theorem spectrum_koopmanL2CLM_subset_circle_of_isFlowGroup {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {Φ : ℝ → X → X} (hΦ : IsFlowGroup Φ) (t : ℝ)
    (ht : MeasurePreserving (Φ t) μ μ) (ht_neg : MeasurePreserving (Φ (-t)) μ μ) :
    spectrum ℂ (MeasureTheory.koopmanL2CLM (Φ t) ht) ⊆ Metric.sphere (0 : ℂ) 1 :=
  MeasureTheory.spectrum_koopmanL2CLM_subset_circle ht ht_neg
    (ae_of_all μ fun x ↦ by simp [← hΦ.apply_add, hΦ.apply_zero])

/-- A pair `(eeig, lam)` of an observable `eeig : X → ℂ` and complex scalar `lam ∈ ℂ` is a
**Koopman eigenpair** of a continuous-time flow `Φ : ℝ → X → X`
(equation Eq. (2) (`main.tex:131`)) if `eeig(Φ_t(x)) = e^{lam * t} eeig(x)` for all `t ∈ ℝ` and
`x ∈ X`. -/
@[nolint defsWithUnderscore]
def IsKoopmanEigenpair {X : Type*} (Φ : ℝ → X → X) (eeig : X → ℂ) (lam : ℂ) : Prop :=
  ∀ (t : ℝ) (x : X), eeig (Φ t x) = Complex.exp (lam * (t : ℂ)) * eeig x

/-- Definitional unfolding of `IsKoopmanEigenpair`. -/
lemma isKoopmanEigenpair_def {X : Type*} (Φ : ℝ → X → X) (eeig : X → ℂ) (lam : ℂ) :
    IsKoopmanEigenpair Φ eeig lam =
      (∀ (t : ℝ) (x : X), eeig (Φ t x) = Complex.exp (lam * (t : ℂ)) * eeig x) := by
  rfl

/-- Logical characterization of `IsKoopmanEigenpair`. -/
@[simp, grind =]
lemma isKoopmanEigenpair_iff {X : Type*} {Φ : ℝ → X → X} {eeig : X → ℂ} {lam : ℂ} :
    IsKoopmanEigenpair Φ eeig lam ↔
      ∀ (t : ℝ) (x : X), eeig (Φ t x) = Complex.exp (lam * (t : ℂ)) * eeig x :=
  Iff.rfl

/-- Equivalence between `IsKoopmanEigenpair` and the canonical `Flow.IsKoopmanEigenfunction`
predicate from `PaperLib.Dynamics.KoopmanOperator.ContinuousFlow`. -/
theorem isKoopmanEigenpair_iff_flow_isKoopmanEigenfunction {X : Type*} [TopologicalSpace X]
    (φ : Flow ℝ X) (eeig : X → ℂ) (lam : ℂ) :
    IsKoopmanEigenpair ⇑φ eeig lam ↔ φ.IsKoopmanEigenfunction eeig lam := by
  rw [isKoopmanEigenpair_iff, Flow.isKoopmanEigenfunction_iff]

/-- Equivalence between the pointwise eigenfunction equation Eq. (2) (`main.tex:131`)
(`eeig(Φ_t(x)) = e^{lam * t} eeig(x)`) and the Koopman operator equation
`K_t eeig = e^{lam * t} • eeig` (Section II, lines 130–131). -/
theorem isKoopmanEigenpair_iff_koopmanOp {X : Type*} (Φ : ℝ → X → X) (eeig : X → ℂ) (lam : ℂ) :
    IsKoopmanEigenpair Φ eeig lam ↔
      ∀ t : ℝ, koopmanOp Φ t eeig = Complex.exp (lam * (t : ℂ)) • eeig := by
  simp [IsKoopmanEigenpair, funext_iff]

/-- Any constant observable is a Koopman eigenfunction with eigenvalue `0`. -/
theorem isKoopmanEigenpair_const {X : Type*} (Φ : ℝ → X → X) (c : ℂ) :
    IsKoopmanEigenpair Φ (fun _ ↦ c) 0 := by
  intro t x
  simp

/-- Scaling a Koopman eigenfunction by a complex constant preserves the eigenvalue. -/
theorem IsKoopmanEigenpair.smul {X : Type*} {Φ : ℝ → X → X} {eeig : X → ℂ} {lam : ℂ}
    (h : IsKoopmanEigenpair Φ eeig lam) (c : ℂ) :
    IsKoopmanEigenpair Φ (c • eeig) lam := by
  intro t x
  simp only [Pi.smul_apply, smul_eq_mul, h t x]
  ring

/-- The product of two Koopman eigenfunctions with eigenvalues `lam₁` and `lam₂` is a Koopman
eigenfunction with eigenvalue `lam₁ + lam₂`. -/
theorem IsKoopmanEigenpair.mul {X : Type*} {Φ : ℝ → X → X} {eeig₁ eeig₂ : X → ℂ}
    {lam₁ lam₂ : ℂ} (h₁ : IsKoopmanEigenpair Φ eeig₁ lam₁)
    (h₂ : IsKoopmanEigenpair Φ eeig₂ lam₂) :
    IsKoopmanEigenpair Φ (eeig₁ * eeig₂) (lam₁ + lam₂) := by
  intro t x
  simp only [Pi.mul_apply, h₁ t x, h₂ t x, add_mul, Complex.exp_add]
  ring

/-- The `n`-th power of a Koopman eigenfunction with eigenvalue `lam` is a Koopman eigenfunction
with eigenvalue `n * lam`. -/
theorem IsKoopmanEigenpair.pow {X : Type*} {Φ : ℝ → X → X} {eeig : X → ℂ} {lam : ℂ}
    (h : IsKoopmanEigenpair Φ eeig lam) (n : ℕ) :
    IsKoopmanEigenpair Φ (fun x ↦ eeig x ^ n) ((n : ℂ) * lam) := by
  intro t x
  dsimp only
  rw [h t x, mul_pow, ← Complex.exp_nat_mul]
  ring_nf

/-- Monomial combinations `eeig₁(x)^n * eeig₂(x)^m` of two Koopman eigenfunctions with eigenvalues
`γ` and `δ` are Koopman eigenfunctions with eigenvalue `n * γ + m * δ` (Section V.A, line 451). -/
theorem IsKoopmanEigenpair.pow_mul_pow {X : Type*} {Φ : ℝ → X → X} {eeig₁ eeig₂ : X → ℂ}
    {γ δ : ℂ} (h₁ : IsKoopmanEigenpair Φ eeig₁ γ) (h₂ : IsKoopmanEigenpair Φ eeig₂ δ)
    (n m : ℕ) :
    IsKoopmanEigenpair Φ (fun x ↦ eeig₁ x ^ n * eeig₂ x ^ m) ((n : ℂ) * γ + (m : ℂ) * δ) :=
  (h₁.pow n).mul (h₂.pow m)

end Preliminaries

/-! ### 2. Empirical Koopman Residual Loss and Dictionary Matrix `C(λ)` (Section III) -/

section ProblemFormulation

variable {X : Type*} {N M : ℕ}

/-- The `n`-th sampling time interval `Δt_n = t_{n+1} - t_n` associated with a sequence of
`N + 1` observation timestamps `t : Fin (N + 1) → ℝ` (Section III, line 173). -/
@[nolint defsWithUnderscore]
def timeInterval (t : Fin (N + 1) → ℝ) (n : Fin N) : ℝ :=
  t n.succ - t n.castSucc

/-- Definitional unfolding of `timeInterval`. -/
@[simp, grind =]
lemma timeInterval_def (t : Fin (N + 1) → ℝ) (n : Fin N) :
    timeInterval t n = t n.succ - t n.castSucc := by
  rfl

/-- The empirical Koopman invariance residual loss
`L(φ, λ) = (1 / N) ∑_{n=1}^N |φ(x(t_{n+1})) - e^{λ (t_{n+1} - t_n)} φ(x(t_n))|^2`
(Section III, lines 139–142). -/
@[nolint defsWithUnderscore]
noncomputable def empiricalKoopmanLoss (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ)
    (φ : X → ℂ) (lam : ℂ) : ℝ :=
  (1 / (N : ℝ)) * ∑ n : Fin N,
    ‖φ (x n.succ) - Complex.exp (lam * (timeInterval t n : ℂ)) * φ (x n.castSucc)‖ ^ 2

/-- Definitional unfolding of `empiricalKoopmanLoss`. -/
lemma empiricalKoopmanLoss_def (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ)
    (φ : X → ℂ) (lam : ℂ) :
    empiricalKoopmanLoss x t φ lam =
      (1 / (N : ℝ)) * ∑ n : Fin N,
        ‖φ (x n.succ) - Complex.exp (lam * (timeInterval t n : ℂ)) * φ (x n.castSucc)‖ ^ 2 := by
  rfl

/-- The empirical Koopman loss is always nonnegative. -/
theorem empiricalKoopmanLoss_nonneg (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ)
    (φ : X → ℂ) (lam : ℂ) :
    0 ≤ empiricalKoopmanLoss x t φ lam :=
  mul_nonneg (div_nonneg zero_le_one (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Equivalence Eq. (3) (`main.tex:139`) (Section III, lines 137–139): for `N > 0`, the empirical
Koopman loss vanishes if and only if `φ(x(t_{n+1})) = e^{λ (t_{n+1} - t_n)} φ(x(t_n))` for every
sample transition `n ∈ {1, …, N}`. -/
theorem empiricalKoopmanLoss_eq_zero_iff [NeZero N] (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (φ : X → ℂ) (lam : ℂ) :
    empiricalKoopmanLoss x t φ lam = 0 ↔
      ∀ n : Fin N,
        φ (x n.succ) = Complex.exp (lam * (timeInterval t n : ℂ)) * φ (x n.castSucc) := by
  have hN : (1 / (N : ℝ)) ≠ 0 :=
     one_div_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne N))
  rw [empiricalKoopmanLoss_def, mul_eq_zero, or_iff_right hN,
    Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  refine ⟨fun h n ↦ sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (h n (Finset.mem_univ n)))),
    fun h n _ ↦ by rw [h n, sub_self, norm_zero, sq, mul_zero]⟩

/-- If `(eeig, lam)` is a Koopman eigenpair of `Φ` and the sampled states satisfy the flow
transitions `x(t_{n+1}) = Φ_{t_{n+1} - t_n}(x(t_n))`, then `L(eeig, lam) = 0`
(Section III, lines 136–143). -/
theorem empiricalKoopmanLoss_eq_zero_of_isKoopmanEigenpair {Φ : ℝ → X → X}
    {eeig : X → ℂ} {lam : ℂ} (heig : IsKoopmanEigenpair Φ eeig lam)
    (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ)
    (hx : ∀ n : Fin N, x n.succ = Φ (timeInterval t n) (x n.castSucc)) :
    empiricalKoopmanLoss x t eeig lam = 0 := by
  rw [empiricalKoopmanLoss_def]
  have hsum :
      ∑ n : Fin N,
        ‖eeig (x n.succ) - Complex.exp (lam * (timeInterval t n : ℂ)) * eeig (x n.castSucc)‖ ^ 2 =
      0 := by
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    rw [hx n, heig (timeInterval t n) (x n.castSucc), sub_self, norm_zero, sq, mul_zero]
  rw [hsum, mul_zero]

/-- In particular, if `x_n = Φ_{t_n}(x₀)` is sampled from a single trajectory of a flow group `Φ`,
then `L(eeig, lam) = 0` for any Koopman eigenpair `(eeig, lam)`. -/
theorem empiricalKoopmanLoss_eq_zero_of_trajectory {Φ : ℝ → X → X} (hΦ : IsFlowGroup Φ)
    {eeig : X → ℂ} {lam : ℂ} (heig : IsKoopmanEigenpair Φ eeig lam)
    (x₀ : X) (t : Fin (N + 1) → ℝ) :
    empiricalKoopmanLoss (fun k ↦ Φ (t k) x₀) t eeig lam = 0 :=
  empiricalKoopmanLoss_eq_zero_of_isKoopmanEigenpair heig _ t fun n ↦
    (hΦ.step_sub (t n.castSucc) (t n.succ) x₀).symm

/-- The linear combination observable `(a† G)(p) = ∑_{m=1}^M conj(a_m) g_m(p) = star a ⬝ᵥ G(p)`
spanned by a dictionary `G : X → Fin M → ℂ` with coefficient vector `a ∈ ℂ^M`
(Section III, lines 149–152). -/
@[nolint defsWithUnderscore]
def dictObservable (G : X → Fin M → ℂ) (a : Fin M → ℂ) (p : X) : ℂ :=
  star a ⬝ᵥ G p

/-- Definitional unfolding of `dictObservable`. -/
@[simp, grind =]
lemma dictObservable_apply (G : X → Fin M → ℂ) (a : Fin M → ℂ) (p : X) :
    dictObservable G a p = star a ⬝ᵥ G p := by
  rfl

/-- If the dictionary functions `{x ↦ G x m}_{m=1}^M` are `ℂ`-linearly independent, then
the coefficient parameterization `a ↦ a† G` is injective (Section III, lines 149–152). -/
theorem dictObservable_injective_of_linearIndependent {G : X → Fin M → ℂ}
    (hG : LinearIndependent ℂ (fun m (p : X) ↦ G p m)) :
    Function.Injective (dictObservable G) := by
  intro a b hab
  have hlin : (∑ m : Fin M, (star (a m) - star (b m)) • fun p : X ↦ G p m) = 0 := by
    ext p
    have hp := congrFun hab p
    simp only [dictObservable_apply, dotProduct, Pi.star_apply] at hp
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
      Finset.sum_sub_distrib, sub_eq_zero]
    exact hp
  have hzero := (linearIndependent_iff'.mp hG) Finset.univ (fun m ↦ star (a m) - star (b m)) hlin
  ext m
  have hm := hzero m (Finset.mem_univ m)
  rw [sub_eq_zero] at hm
  exact star_injective hm

/-- The dictionary residual vector
`G(x(t_{n+1})) - e^{λ (t_{n+1} - t_n)} G(x(t_n)) ∈ ℂ^M` at sample transition `n`
(Section III, lines 161–163). -/
@[nolint defsWithUnderscore]
noncomputable def dictResidual (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (lam : ℂ) (n : Fin N) : Fin M → ℂ :=
  G (x n.succ) - Complex.exp (lam * (timeInterval t n : ℂ)) • G (x n.castSucc)

/-- Definitional unfolding of `dictResidual`. -/
lemma dictResidual_def (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (lam : ℂ) (n : Fin N) :
    dictResidual G x t lam n =
      G (x n.succ) - Complex.exp (lam * (timeInterval t n : ℂ)) • G (x n.castSucc) := by
  rfl

/-- Componentwise evaluation of `dictResidual`. -/
@[simp, grind =]
lemma dictResidual_apply (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (lam : ℂ) (n : Fin N) (m : Fin M) :
    dictResidual G x t lam n m =
      G (x n.succ) m - Complex.exp (lam * (timeInterval t n : ℂ)) * G (x n.castSucc) m := by
  rfl

/-- The scalar residual of `a† G` at sample `n` equals `star a ⬝ᵥ dictResidual G x t lam n`. -/
lemma dictObservable_residual_eq_dotProduct (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (a : Fin M → ℂ) (lam : ℂ) (n : Fin N) :
    dictObservable G a (x n.succ) -
        Complex.exp (lam * (timeInterval t n : ℂ)) * dictObservable G a (x n.castSucc) =
      star a ⬝ᵥ dictResidual G x t lam n := by
  simp only [dictObservable_apply, dictResidual_def, dotProduct_sub, dotProduct_smul, smul_eq_mul]

/-- The `M × M` complex matrix `C(λ)` defined in Eq. (4) (`main.tex:160-163`):
`C(λ) = (1 / N) ∑_{n=1}^N r_n(λ) r_n(λ)†`, where
`r_n(λ) = G(x(t_{n+1})) - e^{λ (t_{n+1} - t_n)} G(x(t_n))`. -/
@[nolint defsWithUnderscore]
noncomputable def koopmanLossMatrix (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (lam : ℂ) : Matrix (Fin M) (Fin M) ℂ :=
  ((1 / (N : ℝ) : ℝ) : ℂ) • ∑ n : Fin N,
    Matrix.vecMulVec (dictResidual G x t lam n) (star (dictResidual G x t lam n))

/-- Definitional unfolding of `koopmanLossMatrix`. -/
lemma koopmanLossMatrix_def (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (lam : ℂ) :
    koopmanLossMatrix G x t lam =
      ((1 / (N : ℝ) : ℝ) : ℂ) • ∑ n : Fin N,
        Matrix.vecMulVec (dictResidual G x t lam n) (star (dictResidual G x t lam n)) := by
  rfl

/-- Entrywise evaluation of `koopmanLossMatrix`. -/
lemma koopmanLossMatrix_apply (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (lam : ℂ) (i j : Fin M) :
    koopmanLossMatrix G x t lam i j =
      ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ n : Fin N,
        dictResidual G x t lam n i * star (dictResidual G x t lam n j) := by
  simp [koopmanLossMatrix_def, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- Quadratic form identity `a† C(λ) a = L(a† G, λ)` in `ℂ` (Section III, lines 157–171). -/
theorem ofReal_empiricalKoopmanLoss_dictObservable_eq (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ) (a : Fin M → ℂ) (lam : ℂ) :
    (empiricalKoopmanLoss x t (dictObservable G a) lam : ℂ) =
      star a ⬝ᵥ (koopmanLossMatrix G x t lam *ᵥ a) := by
  rw [empiricalKoopmanLoss_def, koopmanLossMatrix_def, Matrix.smul_mulVec, dotProduct_smul,
    smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_sum]
  congr 1
  rw [Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [dictObservable_residual_eq_dotProduct, Matrix.vecMulVec_mulVec, dotProduct_smul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op]
  have hstar :
      star (dictResidual G x t lam n) ⬝ᵥ a = star (star a ⬝ᵥ dictResidual G x t lam n) := by
    rw [← star_dotProduct]
  rw [hstar, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Real quadratic form identity `L(a† G, λ) = Re(a† C(λ) a)` (Section III, lines 157–158). -/
theorem empiricalKoopmanLoss_dictObservable_eq (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ) (a : Fin M → ℂ) (lam : ℂ) :
    empiricalKoopmanLoss x t (dictObservable G a) lam =
      (star a ⬝ᵥ (koopmanLossMatrix G x t lam *ᵥ a)).re := by
  have h := congrArg Complex.re (ofReal_empiricalKoopmanLoss_dictObservable_eq G x t a lam)
  simpa using h

/-- For every `λ ∈ ℂ`, the matrix `C(λ)` is Hermitian positive semidefinite
(Section III, line 180). -/
theorem posSemidef_koopmanLossMatrix (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (lam : ℂ) :
    (koopmanLossMatrix G x t lam).PosSemidef := by
  have hsum :
      (∑ n : Fin N,
        Matrix.vecMulVec (dictResidual G x t lam n)
          (star (dictResidual G x t lam n))).PosSemidef :=
    Matrix.posSemidef_sum Finset.univ fun n _ ↦
      Matrix.posSemidef_vecMulVec_self_star (dictResidual G x t lam n)
  have h_real_smul :
      koopmanLossMatrix G x t lam =
        (1 / (N : ℝ)) • ∑ n : Fin N,
          Matrix.vecMulVec (dictResidual G x t lam n) (star (dictResidual G x t lam n)) := by
    ext i j
    simp [koopmanLossMatrix_def, Complex.real_smul]
  rw [h_real_smul]
  exact hsum.smul (div_nonneg zero_le_one (Nat.cast_nonneg N))

/-- For every `λ ∈ ℂ`, the matrix `C(λ)` is Hermitian (Section III, line 180). -/
theorem isHermitian_koopmanLossMatrix (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (lam : ℂ) :
    (koopmanLossMatrix G x t lam).IsHermitian :=
  (posSemidef_koopmanLossMatrix G x t lam).isHermitian

/-! ### 3. Parameterization `λ = α + i β`, Symmetry, and Eigenproblem Reduction (Section III) -/

/-- Complex eigenvalue parameterization `λ(α, β) = α + i β` for `α, β ∈ ℝ`
(Section III, line 173). -/
@[nolint defsWithUnderscore]
def complexEig (α β : ℝ) : ℂ :=
  (α : ℂ) + (β : ℂ) * Complex.I

/-- Definitional unfolding of `complexEig`. -/
@[simp, grind =]
lemma complexEig_def (α β : ℝ) :
    complexEig α β = (α : ℂ) + (β : ℂ) * Complex.I := by
  rfl

/-- Real part of `complexEig α β`. -/
lemma complexEig_re (α β : ℝ) : (complexEig α β).re = α := by
  simp [complexEig]

/-- Imaginary part of `complexEig α β`. -/
lemma complexEig_im (α β : ℝ) : (complexEig α β).im = β := by
  simp [complexEig]

/-- Complex conjugation of `complexEig α β` negates `β`. -/
lemma star_complexEig (α β : ℝ) : star (complexEig α β) = complexEig α (-β) := by
  apply Complex.ext <;> simp [complexEig]

/-- The parameterized Hermitian matrix `C(α, β) = C(α + i β)` (Section III, lines 173–180). -/
@[nolint defsWithUnderscore]
noncomputable def matC (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) : Matrix (Fin M) (Fin M) ℂ :=
  koopmanLossMatrix G x t (complexEig α β)

/-- Definitional unfolding of `matC`. -/
lemma matC_def (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) :
    matC G x t α β = koopmanLossMatrix G x t (complexEig α β) := by
  rfl

/-- Entrywise evaluation of `matC`. -/
lemma matC_apply (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) (i j : Fin M) :
    matC G x t α β i j = ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ n : Fin N,
      dictResidual G x t (complexEig α β) n i *
        star (dictResidual G x t (complexEig α β) n j) :=
  koopmanLossMatrix_apply G x t (complexEig α β) i j

/-- The parameterized loss `L(α, β, a) = L(a† G, α + i β)` in Eq. (5) (`main.tex:175-179`)
(Section III, lines 175–179). -/
@[nolint defsWithUnderscore]
noncomputable def paramLoss (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) (a : Fin M → ℂ) : ℝ :=
  empiricalKoopmanLoss x t (dictObservable G a) (complexEig α β)

/-- Definitional unfolding of `paramLoss`. -/
lemma paramLoss_def (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) (a : Fin M → ℂ) :
    paramLoss G x t α β a = empiricalKoopmanLoss x t (dictObservable G a) (complexEig α β) := by
  rfl

/-- Quadratic form representation of `paramLoss`: `L(α, β, a) = Re(a† C(α, β) a)`. -/
theorem paramLoss_eq_quadForm (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) (a : Fin M → ℂ) :
    paramLoss G x t α β a = (star a ⬝ᵥ (matC G x t α β *ᵥ a)).re :=
  empiricalKoopmanLoss_dictObservable_eq G x t a (complexEig α β)

/-- Complex quadratic form representation of `paramLoss`: `(L(α, β, a) : ℂ) = a† C(α, β) a`. -/
theorem ofReal_paramLoss_eq_quadForm (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) (a : Fin M → ℂ) :
    (paramLoss G x t α β a : ℂ) = star a ⬝ᵥ (matC G x t α β *ᵥ a) :=
  ofReal_empiricalKoopmanLoss_dictObservable_eq G x t a (complexEig α β)

/-- The matrix `C(α, β)` is positive semidefinite for all `α, β ∈ ℝ` (Section III, line 180). -/
theorem posSemidef_matC (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) :
    (matC G x t α β).PosSemidef :=
  posSemidef_koopmanLossMatrix G x t (complexEig α β)

/-- The matrix `C(α, β)` is Hermitian for all `α, β ∈ ℝ` (Section III, line 180). -/
theorem isHermitian_matC (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) :
    (matC G x t α β).IsHermitian :=
  isHermitian_koopmanLossMatrix G x t (complexEig α β)

/-- Every ascending eigenvalue of `C(α, β)` is real and nonnegative (Section III, line 183). -/
theorem eigenvaluesInc_matC_nonneg (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) (k : Fin (Fintype.card (Fin M))) :
    0 ≤ (isHermitian_matC G x t α β).eigenvaluesInc k :=
  (posSemidef_matC G x t α β).eigenvaluesInc_nonneg k

/-- Canonical unit eigenvector `u_M(A) ∈ ℂ^M` associated with the smallest eigenvalue
`hA.minEigenvalue` (`Matrix.IsHermitian.minEigenvalue`) of a Hermitian matrix `A`
(Section III, line 184). -/
@[nolint defsWithUnderscore]
noncomputable def smallestUnitEigenvector [NeZero M] {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) : Fin M → ℂ :=
  ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
    (⟨0, by rw [Fintype.card_fin]; exact NeZero.pos M⟩ :
      Fin (Fintype.card (Fin M))).rev).ofLp

/-- Definitional unfolding of `smallestUnitEigenvector`. -/
lemma smallestUnitEigenvector_def [NeZero M] {A : Matrix (Fin M) (Fin M) ℂ} (hA : A.IsHermitian) :
    smallestUnitEigenvector hA =
      ((isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis finrank_euclideanSpace
        (⟨0, by rw [Fintype.card_fin]; exact NeZero.pos M⟩ :
          Fin (Fintype.card (Fin M))).rev).ofLp := by
  rfl

/-- The vector `smallestUnitEigenvector hA` has unit Euclidean norm: `u_M(A)† u_M(A) = 1`. -/
theorem star_dotProduct_smallestUnitEigenvector [NeZero M] {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) :
    star (smallestUnitEigenvector hA) ⬝ᵥ smallestUnitEigenvector hA = 1 := by
  have hT := isSymmetric_toEuclideanLin_iff.mpr hA
  set b := hT.eigenvectorBasis finrank_euclideanSpace
  set idx : Fin (Fintype.card (Fin M)) :=
    (⟨0, by rw [Fintype.card_fin]; exact NeZero.pos M⟩ : Fin (Fintype.card (Fin M))).rev
  have hnorm : ‖b idx‖ = 1 := b.orthonormal.1 idx
  have hinner : ⟪b idx, b idx⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hnorm, RCLike.ofReal_one, one_pow]
  change star (b idx).ofLp ⬝ᵥ (b idx).ofLp = 1
  rw [← hinner, PiLp.inner_apply]
  simp only [dotProduct, Pi.star_apply, RCLike.inner_apply, Complex.star_def, mul_comm]

/-- The vector `smallestUnitEigenvector hA` is an eigenvector of `A` with eigenvalue
`hA.minEigenvalue`: `A *ᵥ u_M(A) = λ_min(A) • u_M(A)`. -/
theorem mulVec_smallestUnitEigenvector [NeZero M] {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) :
    A *ᵥ smallestUnitEigenvector hA =
      (hA.minEigenvalue : ℂ) • smallestUnitEigenvector hA := by
  set idx : Fin (Fintype.card (Fin M)) :=
    (⟨0, by rw [Fintype.card_fin]; exact NeZero.pos M⟩ : Fin (Fintype.card (Fin M))).rev
  have heig : A *ᵥ smallestUnitEigenvector hA =
      (hA.eigenvalues₀ idx : ℂ) • smallestUnitEigenvector hA :=
    congrArg WithLp.ofLp
      ((isSymmetric_toEuclideanLin_iff.mpr hA).apply_eigenvectorBasis finrank_euclideanSpace idx)
  have hlam : hA.eigenvalues₀ idx = hA.minEigenvalue := by
    rw [hA.minEigenvalue_eq_eigenvalues₀_last]
    exact congrArg hA.eigenvalues₀ (Fin.ext (by simp [idx]))
  rw [heig, hlam]

/-- For any Hermitian matrix `A ∈ ℂ^{M × M}` and unit vector `a ∈ ℂ^M` (`a† a = 1`),
`hA.minEigenvalue ≤ Re(a† A a)`, reusing `Matrix.IsHermitian.minEigenvalue_mul_sum_norm_sq_le`
from `PaperLib.Analysis.Matrix.HermitianRayleigh`. -/
theorem minEigenvalue_le_re_quadForm_of_unit [NeZero M] {A : Matrix (Fin M) (Fin M) ℂ}
    (hA : A.IsHermitian) {a : Fin M → ℂ} (ha : star a ⬝ᵥ a = 1) :
    hA.minEigenvalue ≤ (star a ⬝ᵥ (A *ᵥ a)).re := by
  have hsum : (∑ i : Fin M, ‖a i‖ ^ 2) = 1 := by
    have hc : ((∑ i : Fin M, ‖a i‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← ha]
      simp [dotProduct, Pi.star_apply, Complex.conj_mul']
    exact_mod_cast hc
  simpa only [hsum, mul_one, RCLike.re_to_complex] using hA.minEigenvalue_mul_sum_norm_sq_le a

/-- The objective function `λ_M(α, β) = λ_min(C(α, β))` of the reduced optimization problem
Eq. (6) (`main.tex:185-188`) (Section III, lines 185–189), defined via
`Matrix.IsHermitian.minEigenvalue`. Note that `main.tex` line 184 writes `λ_M : H(M) → ℂ`, while
line 183 establishes that the spectrum is real and nonnegative. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaM [NeZero M] (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) : ℝ :=
  (isHermitian_matC G x t α β).minEigenvalue

/-- Definitional unfolding of `lambdaM`. -/
lemma lambdaM_def [NeZero M] (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) :
    lambdaM G x t α β = (isHermitian_matC G x t α β).minEigenvalue := by
  rfl

/-- The unit eigenvector `u_M(α, β) = u_M(C(α, β))` associated with `λ_M(α, β)`
(Section III, lines 184–189). -/
@[nolint defsWithUnderscore]
noncomputable def uM [NeZero M] (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) : Fin M → ℂ :=
  smallestUnitEigenvector (isHermitian_matC G x t α β)

/-- Definitional unfolding of `uM`. -/
lemma uM_def [NeZero M] (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) :
    uM G x t α β = smallestUnitEigenvector (isHermitian_matC G x t α β) := by
  rfl

/-- Unit Euclidean norm equivalence `‖a‖₂² = 1 ↔ a† a = 1` on `ℂ^M`
(Eq. (5) (`main.tex:175-179`), Section III, line 178). -/
theorem norm_toLp_sq_eq_one_iff (a : Fin M → ℂ) :
    ‖(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin M))‖ ^ 2 = 1 ↔ star a ⬝ᵥ a = 1 := by
  rw [EuclideanSpace.norm_sq_eq]
  constructor
  · intro h
    have hc : ((∑ i : Fin M, ‖a i‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast h
    simpa [dotProduct, Pi.star_apply, Complex.conj_mul'] using hc
  · intro h
    have hc : ((∑ i : Fin M, ‖a i‖ ^ 2 : ℝ) : ℂ) = 1 := by
      simpa [dotProduct, Pi.star_apply, Complex.conj_mul'] using h
    exact_mod_cast hc

/-- The canonical unit eigenvector `uM G x t α β` satisfies `u_M† u_M = 1`. -/
theorem star_dotProduct_uM [NeZero M] (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) :
    star (uM G x t α β) ⬝ᵥ uM G x t α β = 1 :=
  star_dotProduct_smallestUnitEigenvector (isHermitian_matC G x t α β)

/-- The canonical eigenvector equation `C(α, β) u_M(α, β) = λ_M(α, β) u_M(α, β)`
(Section III, line 184). -/
theorem mulVec_uM [NeZero M] (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) :
    matC G x t α β *ᵥ uM G x t α β = (lambdaM G x t α β : ℂ) • uM G x t α β :=
  mulVec_smallestUnitEigenvector (isHermitian_matC G x t α β)

/-- `λ_M(α, β)` is always nonnegative. -/
theorem lambdaM_nonneg [NeZero M] (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) :
    0 ≤ lambdaM G x t α β :=
  (isHermitian_matC G x t α β).posSemidef_iff_minEigenvalue_nonneg.mp (posSemidef_matC G x t α β)

/-- For every unit coefficient vector `a ∈ ℂ^M` (`a† a = 1`), `λ_M(α, β) ≤ L(α, β, a)`
(Section III, lines 180–188). -/
theorem lambdaM_le_paramLoss_of_unit [NeZero M] (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ) (α β : ℝ)
    {a : Fin M → ℂ} (ha : star a ⬝ᵥ a = 1) :
    lambdaM G x t α β ≤ paramLoss G x t α β a := by
  rw [paramLoss_eq_quadForm]
  exact minEigenvalue_le_re_quadForm_of_unit (isHermitian_matC G x t α β) ha

/-- The unit eigenvector `u_M(α, β)` achieves the minimum value `L(α, β, u_M(α, β)) = λ_M(α, β)`
with `u_M(α, β)† u_M(α, β) = 1`. -/
theorem paramLoss_uM [NeZero M] (G : X → Fin M → ℂ) (x : Fin (N + 1) → X)
    (t : Fin (N + 1) → ℝ) (α β : ℝ) :
    paramLoss G x t α β (uM G x t α β) = lambdaM G x t α β := by
  rw [paramLoss_eq_quadForm, mulVec_uM, dotProduct_smul, star_dotProduct_uM, smul_eq_mul,
    mul_one, Complex.ofReal_re]

/-- Equivalence between the constrained inner minimization over `‖a‖₂² = 1` in Eq. (5)
(`main.tex:175-179`) and the smallest eigenvalue `λ_M(C(α, β))` in Eq. (6) (`main.tex:185-188`)
for fixed `(α, β)` (Section III, lines 180–188). -/
theorem isLeast_paramLoss_unit_sphere [NeZero M] (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ) (α β : ℝ) :
    IsLeast {r : ℝ | ∃ a : Fin M → ℂ, star a ⬝ᵥ a = 1 ∧ paramLoss G x t α β a = r}
      (lambdaM G x t α β) :=
  ⟨⟨uM G x t α β, star_dotProduct_uM G x t α β, paramLoss_uM G x t α β⟩,
    fun _ ⟨_, ha, hr⟩ ↦ hr ▸ lambdaM_le_paramLoss_of_unit G x t α β ha⟩

/-- Form of `isLeast_paramLoss_unit_sphere` expressed directly with the Euclidean norm constraint
`‖a‖₂² = 1` matching Eq. (5) (`main.tex:175-179`) (Section III, lines 176–188). -/
theorem isLeast_paramLoss_l2_unit_sphere [NeZero M] (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ) (α β : ℝ) :
    IsLeast {r : ℝ | ∃ a : Fin M → ℂ,
        ‖(WithLp.toLp 2 a : EuclideanSpace ℂ (Fin M))‖ ^ 2 = 1 ∧ paramLoss G x t α β a = r}
      (lambdaM G x t α β) := by
  simp_rw [norm_toLp_sq_eq_one_iff]
  exact isLeast_paramLoss_unit_sphere G x t α β

/-- Global infimum equality between Eq. (5) (`main.tex:175-179`) (jointly over `α, β ∈ ℝ` and
`‖a‖₂² = 1`) and Eq. (6) (`main.tex:185-188`) (jointly over `α, β ∈ ℝ`). -/
theorem sInf_paramLoss_unit_sphere_eq_sInf_lambdaM [NeZero M] (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ) :
    sInf {r : ℝ | ∃ (α β : ℝ) (a : Fin M → ℂ), star a ⬝ᵥ a = 1 ∧ paramLoss G x t α β a = r} =
      sInf {r : ℝ | ∃ (α β : ℝ), lambdaM G x t α β = r} := by
  set S₁ : Set ℝ :=
    {r : ℝ | ∃ (α β : ℝ) (a : Fin M → ℂ), star a ⬝ᵥ a = 1 ∧ paramLoss G x t α β a = r}
  set S₂ : Set ℝ := {r : ℝ | ∃ (α β : ℝ), lambdaM G x t α β = r}
  have hS₁_ne : S₁.Nonempty :=
    ⟨lambdaM G x t 0 0, 0, 0, uM G x t 0 0, star_dotProduct_smallestUnitEigenvector _,
      paramLoss_uM G x t 0 0⟩
  have hS₂_ne : S₂.Nonempty := ⟨lambdaM G x t 0 0, 0, 0, rfl⟩
  have hS₁_bdd : BddBelow S₁ :=
    ⟨0, fun _ ⟨_, _, _, _, hr⟩ ↦ hr ▸ empiricalKoopmanLoss_nonneg _ _ _ _⟩
  have hS₂_bdd : BddBelow S₂ := ⟨0, fun _ ⟨_, _, hr⟩ ↦ hr ▸ lambdaM_nonneg G x t _ _⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf hS₂_ne ?_
    rintro _ ⟨α, β, rfl⟩
    exact csInf_le hS₁_bdd
      (show lambdaM G x t α β ∈ S₁ from
        ⟨α, β, uM G x t α β, star_dotProduct_smallestUnitEigenvector _, paramLoss_uM G x t α β⟩)
  · refine le_csInf hS₁_ne ?_
    rintro _ ⟨α, β, a, ha, rfl⟩
    exact (csInf_le hS₂_bdd ⟨α, β, rfl⟩).trans (lambdaM_le_paramLoss_of_unit G x t α β ha)

/-- Global minimizer equivalence between Eq. (5) and Eq. (6) (`main.tex:175-188`):
`(α₀, β₀)` extends to a global minimizer `(α₀, β₀, a₀)` with `‖a₀‖₂² = 1` of `paramLoss` if and
only if `(α₀, β₀)` globally minimizes `lambdaM` over `ℝ × ℝ` (Section III, lines 175–188). -/
theorem isLeast_paramLoss_joint_iff [NeZero M] (G : X → Fin M → ℂ)
    (x : Fin (N + 1) → X) (t : Fin (N + 1) → ℝ) (α₀ β₀ : ℝ) :
    (∃ a₀ : Fin M → ℂ, star a₀ ⬝ᵥ a₀ = 1 ∧
      IsLeast {r : ℝ | ∃ (α β : ℝ) (a : Fin M → ℂ), star a ⬝ᵥ a = 1 ∧ paramLoss G x t α β a = r}
        (paramLoss G x t α₀ β₀ a₀)) ↔
      IsLeast {r : ℝ | ∃ (α β : ℝ), lambdaM G x t α β = r} (lambdaM G x t α₀ β₀) := by
  constructor
  · rintro ⟨a₀, ha₀, _, hle⟩
    have h_eq : paramLoss G x t α₀ β₀ a₀ = lambdaM G x t α₀ β₀ := by
      refine le_antisymm ?_ (lambdaM_le_paramLoss_of_unit G x t α₀ β₀ ha₀)
      exact hle ⟨α₀, β₀, uM G x t α₀ β₀, star_dotProduct_smallestUnitEigenvector _, rfl⟩ |>.trans_eq
        (paramLoss_uM G x t α₀ β₀)
    refine ⟨⟨α₀, β₀, rfl⟩, ?_⟩
    rintro _ ⟨α, β, rfl⟩
    calc lambdaM G x t α₀ β₀ = paramLoss G x t α₀ β₀ a₀ := h_eq.symm
      _ ≤ paramLoss G x t α β (uM G x t α β) :=
          hle ⟨α, β, uM G x t α β, star_dotProduct_smallestUnitEigenvector _, rfl⟩
      _ = lambdaM G x t α β := paramLoss_uM G x t α β
  · rintro ⟨_, hle⟩
    refine ⟨uM G x t α₀ β₀, star_dotProduct_smallestUnitEigenvector _,
      ⟨α₀, β₀, uM G x t α₀ β₀, star_dotProduct_smallestUnitEigenvector _, rfl⟩, ?_⟩
    rintro _ ⟨α, β, a, ha, rfl⟩
    rw [paramLoss_uM]
    exact (hle ⟨α, β, rfl⟩).trans (lambdaM_le_paramLoss_of_unit G x t α β ha)

end ProblemFormulation

end Papers.arxiv_2604_11715
