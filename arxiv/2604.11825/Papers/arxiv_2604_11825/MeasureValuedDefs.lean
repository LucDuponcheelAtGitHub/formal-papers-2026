module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from: Shi
Jin, Nana Liu, Maria Lukacova-Medvidova, and Yuhuan Yuan, "Quantum algorithms for Young measures
-- applications to nonlinear partial differential equations", arXiv:2604.11825 (v1),
https://arxiv.org/abs/2604.11825. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Analysis.CalculusOfVariations.YoungMeasure
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Weak, Measure-Valued, Density-LP, and Random Conservation Laws (`arXiv:2604.11825v1`)

This module formalizes the continuous PDE and Young-measure foundations of Sections 2 and 4.1 of
Shi Jin, Nana Liu, Maria Lukáčová-Medviďová, and Yuhuan Yuan, *"Quantum algorithms for Young
measures -- applications to nonlinear partial differential equations"* (`arXiv:2604.11825v1`):

1. **Test functions and differential pairings (Section 2, lines 229–257)**:
   `IsTestFunction`, `IsNonnegScalarTestFunction`, explicit `ContDiffBump` non-vacuity
   `exists_isNonnegScalarTestFunction_pos_integral`, space-time partial derivatives
   `timePartial`, `timePartialScalar`, `spaceGradMatrix`, `spaceGradScalar`, and matrix
   Hadamard/Frobenius contraction `frobeniusDot`.
2. **Weak and weak entropy solutions (Definition 2.1, Eq. (2.3), Eq. (2.4))**:
   `IsWeakSolution` and `IsWeakEntropySolution` (repairing the omitted `η` in Eq. (2.4)
   to match Eq. (2.2) and Eq. (2.7)).
3. **Measure-valued solutions and Dirac recovery (Definition 2.2, Eqs. (2.5)–(2.7), line 299)**:
   `IsMeasureValuedSolution`, `IsMeasureValuedEntropySolution`, and the equivalence theorems
   `isMeasureValuedSolution_dirac_iff` and `isMeasureValuedEntropySolution_dirac_iff`.
4. **Source Erratum 1 counterexample (`erratum1_weak_entropy_missing_eta_burgers`)**:
   proves on `d = 1`, `n = 1` for the smooth inviscid Burgers rarefaction wave `u(t, x) = x/(t+1)`
   on `(0, 1) × (1, 2)` with concave entropy `η(u) = -u^2` and entropy flux `q(u) = -(2/3) u^3`
   that `u` is a genuine weak and Dirac measure-valued entropy solution, while the un-repaired
   Eq. (2.4) integral is strictly positive for an explicit nonnegative `C^1_c` bump.
5. **Continuous density LP (Section 2.2, Eqs. (2.8)–(2.10)) and random conservation laws
   (Section 4.1, Definition 4.1, Eqs. (4.6)–(4.8))**:
   `IsYoungDensity`, `densityYoungMeasure`, `continuousEntropyLPObjective`,
   `IsContinuousDensityLPFeasible`, `IsRandomParameterDensity`, `IsRandomWeakSolution`,
   `IsRandomWeakEntropySolution`, `IsRandomMeasureValuedSolution`,
   `IsRandomMeasureValuedEntropySolution`, `isRandomMeasureValuedEntropySolution_dirac_iff`,
   `randomJointDensity`, `IsRandomJointDensity`, and `randomContinuousEntropyLPObjective`.

## Main declarations

- `Papers.arxiv_2604_11825.IsWeakSolution`, `Papers.arxiv_2604_11825.IsWeakEntropySolution`,
  `Papers.arxiv_2604_11825.IsMeasureValuedSolution`,
  `Papers.arxiv_2604_11825.IsMeasureValuedEntropySolution`,
  `Papers.arxiv_2604_11825.isMeasureValuedSolution_dirac_iff`,
  `Papers.arxiv_2604_11825.isMeasureValuedEntropySolution_dirac_iff`.
- `Papers.arxiv_2604_11825.IsYoungDensity`, `Papers.arxiv_2604_11825.densityYoungMeasure`,
  `Papers.arxiv_2604_11825.continuousEntropyLPObjective`,
  `Papers.arxiv_2604_11825.IsContinuousDensityLPFeasible`,
  `Papers.arxiv_2604_11825.isContinuousDensityLPFeasible_stationary`.
- `Papers.arxiv_2604_11825.IsRandomMeasureValuedSolution`,
  `Papers.arxiv_2604_11825.IsRandomMeasureValuedEntropySolution`,
  `Papers.arxiv_2604_11825.isRandomMeasureValuedEntropySolution_dirac_iff`,
  `Papers.arxiv_2604_11825.IsRandomJointDensity`,
  `Papers.arxiv_2604_11825.IsRandomContinuousDensityLPFeasible`,
  `Papers.arxiv_2604_11825.isRandomContinuousDensityLPFeasible_stationary`,
  `Papers.arxiv_2604_11825.randomContinuousEntropyLPObjective`.

## Source correspondence

- Definition 2.1, Eqs. (2.3)–(2.4) (lines 245–257): `IsWeakSolution`,
  `IsWeakEntropySolution`.
- Definition 2.2, Eqs. (2.5)–(2.7) (lines 279–299):
  `IsMeasureValuedSolution`, `IsMeasureValuedEntropySolution`,
  `isMeasureValuedEntropySolution_dirac_iff`.
- Eqs. (2.8)–(2.10) (lines 306–329): `IsYoungDensity`, `densityYoungMeasure`,
  `continuousEntropyLPObjective`, `IsContinuousDensityLPFeasible`,
  `isContinuousDensityLPFeasible_stationary`.
- Definition 4.1, Eqs. (4.3)–(4.8) (lines 688–726):
  `IsRandomMeasureValuedEntropySolution`, `isRandomMeasureValuedEntropySolution_dirac_iff`,
  `IsRandomJointDensity`, `IsRandomContinuousDensityLPFeasible`,
  `isRandomContinuousDensityLPFeasible_stationary`, `randomContinuousEntropyLPObjective`.

See `README.md#formalization-notes` (Note 1) for the `η(u(t, x))` integrand in
`IsWeakEntropySolution` and the Burgers rarefaction counterexample
`erratum1_weak_entropy_missing_eta_burgers`.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2604_11825

open scoped Matrix.Norms.Elementwise

/-- Scoped `ContinuousENorm` on real matrices aligned with `Matrix.Norms.Elementwise`. -/
@[instance_reducible]
def instContinuousENormMatrix {m n : Type*} [Fintype m] [Fintype n] :
    ContinuousENorm (Matrix m n ℝ) :=
  @ESeminormedAddMonoid.toContinuousENorm (Matrix m n ℝ)
    Matrix.seminormedAddCommGroup.toUniformSpace.toTopologicalSpace
    (@SeminormedAddGroup.toESeminormedAddMonoid (Matrix m n ℝ)
      Matrix.seminormedAddCommGroup.toSeminormedAddGroup)

attribute [scoped instance] instContinuousENormMatrix

/-! ### 1. Test Functions, Differential Pairings, and Bump Non-Vacuity -/

/-- Vector-valued `C^1_c((0, T) × Ω; ℝ^n)` test functions on space-time `(0, T) × Ω`. -/
def IsTestFunction {d n : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ψ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Set.Ioo 0 T ×ˢ Ω

/-- Definitional expansion of `IsTestFunction`. -/
theorem isTestFunction_def {d n : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ψ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    IsTestFunction T Ω ψ =
      (ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Set.Ioo 0 T ×ˢ Ω) := by rfl

/-- Simp characterization of `IsTestFunction`. -/
@[simp] theorem isTestFunction_iff {d n : ℕ} {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {ψ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} :
    IsTestFunction T Ω ψ ↔
      ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Set.Ioo 0 T ×ˢ Ω := by rfl

/-- Nonnegative scalar `C^1_c((0, T) × Ω)` test functions. -/
def IsNonnegScalarTestFunction {d : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧ tsupport ψ ⊆ Set.Ioo 0 T ×ˢ Ω ∧ ∀ p, 0 ≤ ψ p

/-- Definitional expansion of `IsNonnegScalarTestFunction`. -/
theorem isNonnegScalarTestFunction_def {d : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) :
    IsNonnegScalarTestFunction T Ω ψ =
      (ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
        tsupport ψ ⊆ Set.Ioo 0 T ×ˢ Ω ∧ ∀ p, 0 ≤ ψ p) := by rfl

/-- Simp characterization of `IsNonnegScalarTestFunction`. -/
@[simp] theorem isNonnegScalarTestFunction_iff {d : ℕ} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ} :
    IsNonnegScalarTestFunction T Ω ψ ↔
      ContDiff ℝ 1 ψ ∧ HasCompactSupport ψ ∧
        tsupport ψ ⊆ Set.Ioo 0 T ×ˢ Ω ∧ ∀ p, 0 ≤ ψ p := by rfl

/-- Explicit `ContDiffBump` non-vacuity of `IsNonnegScalarTestFunction` on nonempty open `Ω`
and positive time horizon `T > 0`. -/
theorem exists_isNonnegScalarTestFunction_pos_integral {d : ℕ} {T : ℝ} (hT : 0 < T)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty) :
    ∃ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
      IsNonnegScalarTestFunction T Ω ψ ∧ 0 < ∫ p in Set.Ioo 0 T ×ˢ Ω, ψ p := by
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  have hmem : (T / 2, x₀) ∈ Set.Ioo 0 T ×ˢ Ω := ⟨⟨by linarith, by linarith⟩, hx₀⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp (isOpen_Ioo.prod hΩ_open) (T / 2, x₀) hmem
  let b : ContDiffBump (T / 2, x₀) := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hb_out : b.rOut = r / 2 := rfl
  have htsupp : tsupport (b : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) ⊆ Set.Ioo 0 T ×ˢ Ω := by
    rw [b.tsupport_eq, hb_out]
    exact (Metric.closedBall_subset_ball (by linarith)).trans hr_sub
  refine ⟨b, ⟨b.contDiff, b.hasCompactSupport, htsupp, fun _ ↦ b.nonneg⟩, ?_⟩
  have hint : IntegrableOn (b : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (Set.Ioo 0 T ×ˢ Ω) volume :=
    (b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport).integrableOn
  rw [setIntegral_pos_iff_support_of_nonneg_ae (.of_forall fun _ ↦ b.nonneg) hint]
  have hsupp_sub : Function.support (b : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) ⊆
      Set.Ioo 0 T ×ˢ Ω := (subset_tsupport _).trans htsupp
  rw [Set.inter_eq_self_of_subset_left hsupp_sub, b.support_eq, hb_out]
  exact Metric.measure_ball_pos volume (T / 2, x₀) (by linarith)

/-- Time partial derivative `∂_t ψ(t, x)` of a vector-valued space-time test map. -/
noncomputable def timePartial {d n : ℕ}
    (ψ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin n) :=
  deriv (fun t ↦ ψ (t, p.2)) p.1

/-- Definitional formula for `timePartial`. -/
theorem timePartial_def {d n : ℕ} (ψ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : timePartial ψ p = deriv (fun t ↦ ψ (t, p.2)) p.1 := by
  rfl

/-- Time partial derivative `∂_t ψ̃(t, x)` of a scalar space-time test map. -/
noncomputable def timePartialScalar {d : ℕ}
    (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d)) : ℝ :=
  deriv (fun t ↦ ψ (t, p.2)) p.1

/-- Definitional formula for `timePartialScalar`. -/
theorem timePartialScalar_def {d : ℕ} (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    timePartialScalar ψ p = deriv (fun t ↦ ψ (t, p.2)) p.1 := by rfl

/-- Spatial Jacobian matrix `∇_x ψ(t, x) ∈ ℝ^{n × d}` with entries `∂_{x_i} ψ_a(t, x)`. -/
noncomputable def spaceGradMatrix {d n : ℕ}
    (ψ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun a i ↦ (fderiv ℝ (fun x ↦ ψ (p.1, x)) p.2 (EuclideanSpace.single i 1)).ofLp a

/-- Definitional formula for `spaceGradMatrix`. -/
theorem spaceGradMatrix_def {d n : ℕ}
    (ψ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    spaceGradMatrix ψ p = Matrix.of fun a i ↦
      (fderiv ℝ (fun x ↦ ψ (p.1, x)) p.2 (EuclideanSpace.single i 1)).ofLp a := by rfl

/-- Entrywise evaluation of `spaceGradMatrix`. -/
@[simp] theorem spaceGradMatrix_apply {d n : ℕ}
    (ψ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (a : Fin n) (i : Fin d) :
    spaceGradMatrix ψ p a i =
      (fderiv ℝ (fun x ↦ ψ (p.1, x)) p.2 (EuclideanSpace.single i 1)).ofLp a := by rfl

/-- Spatial gradient vector `∇_x ψ̃(t, x) ∈ ℝ^d` of a scalar space-time test map. -/
noncomputable def spaceGradScalar {d : ℕ} (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun i ↦ fderiv ℝ (fun x ↦ ψ (p.1, x)) p.2 (EuclideanSpace.single i 1)

/-- Definitional formula for `spaceGradScalar`. -/
theorem spaceGradScalar_def {d : ℕ} (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) :
    spaceGradScalar ψ p = WithLp.toLp 2 fun i ↦
      fderiv ℝ (fun x ↦ ψ (p.1, x)) p.2 (EuclideanSpace.single i 1) := by rfl

/-- Coordinate evaluation of `spaceGradScalar`. -/
@[simp] theorem spaceGradScalar_ofLp {d : ℕ} (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ)
    (p : ℝ × EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    (spaceGradScalar ψ p).ofLp i =
      fderiv ℝ (fun x ↦ ψ (p.1, x)) p.2 (EuclideanSpace.single i 1) := by rfl

/-- Entrywise Hadamard/Frobenius contraction `A : B = ∑_{a, i} A_{a, i} B_{a, i}`. -/
def frobeniusDot {n d : ℕ} (A B : Matrix (Fin n) (Fin d) ℝ) : ℝ := ∑ a, ∑ i, A a i * B a i

/-- Definitional double-sum formula for `frobeniusDot`. -/
theorem frobeniusDot_def {n d : ℕ} (A B : Matrix (Fin n) (Fin d) ℝ) :
    frobeniusDot A B = ∑ a, ∑ i, A a i * B a i := by rfl

/-- Left zero annihilation for `frobeniusDot`. -/
@[simp] theorem frobeniusDot_zero_left {n d : ℕ} (B : Matrix (Fin n) (Fin d) ℝ) :
    frobeniusDot 0 B = 0 := by simp [frobeniusDot_def]

/-- Right zero annihilation for `frobeniusDot`. -/
@[simp] theorem frobeniusDot_zero_right {n d : ℕ} (A : Matrix (Fin n) (Fin d) ℝ) :
    frobeniusDot A 0 = 0 := by simp [frobeniusDot_def]

/-- Symmetry of `frobeniusDot`. -/
theorem frobeniusDot_comm {n d : ℕ} (A B : Matrix (Fin n) (Fin d) ℝ) :
    frobeniusDot A B = frobeniusDot B A := by simp only [frobeniusDot_def, mul_comm]

/-- Trace representation `A : B = tr(Aᵀ B)` of the Frobenius contraction. -/
theorem frobeniusDot_eq_trace {n d : ℕ} (A B : Matrix (Fin n) (Fin d) ℝ) :
    frobeniusDot A B = Matrix.trace (A.transpose * B) := by
  rw [frobeniusDot_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

/-! ### 2. Weak and Weak Entropy Solutions (Definition 2.1) -/

/-- Weak solution `u` of the hyperbolic conservation law `∂_t u + div_x f(u) = 0` on
`(0, T) × Ω`. -/
def IsWeakSolution {d n : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Set.Ioo 0 T ×ˢ Ω)) ∧
    ∀ ψ, IsTestFunction T Ω ψ →
      IntegrableOn (fun p ↦ inner ℝ (timePartial ψ p) (u p) +
        frobeniusDot (spaceGradMatrix ψ p) (f (u p))) (Set.Ioo 0 T ×ˢ Ω) volume ∧
      ∫ p in Set.Ioo 0 T ×ˢ Ω, (inner ℝ (timePartial ψ p) (u p) +
        frobeniusDot (spaceGradMatrix ψ p) (f (u p))) = 0

/-- Definitional expansion of `IsWeakSolution`. -/
theorem isWeakSolution_def {d n : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ)
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    IsWeakSolution T Ω f u = (AEStronglyMeasurable u (volume.restrict (Set.Ioo 0 T ×ˢ Ω)) ∧
      ∀ ψ, IsTestFunction T Ω ψ →
        IntegrableOn (fun p ↦ inner ℝ (timePartial ψ p) (u p) +
          frobeniusDot (spaceGradMatrix ψ p) (f (u p))) (Set.Ioo 0 T ×ˢ Ω) volume ∧
        ∫ p in Set.Ioo 0 T ×ˢ Ω, (inner ℝ (timePartial ψ p) (u p) +
          frobeniusDot (spaceGradMatrix ψ p) (f (u p))) = 0) := by rfl

/-- Simp characterization of `IsWeakSolution`. -/
@[simp] theorem isWeakSolution_iff {d n : ℕ} {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} :
    IsWeakSolution T Ω f u ↔ AEStronglyMeasurable u (volume.restrict (Set.Ioo 0 T ×ˢ Ω)) ∧
      ∀ ψ, IsTestFunction T Ω ψ →
        IntegrableOn (fun p ↦ inner ℝ (timePartial ψ p) (u p) +
          frobeniusDot (spaceGradMatrix ψ p) (f (u p))) (Set.Ioo 0 T ×ˢ Ω) volume ∧
        ∫ p in Set.Ioo 0 T ×ˢ Ω, (inner ℝ (timePartial ψ p) (u p) +
          frobeniusDot (spaceGradMatrix ψ p) (f (u p))) = 0 := by rfl

/-- Weak entropy solution `u` of `∂_t u + div_x f(u) = 0` satisfying the distributional physical
entropy inequality `∂_t η(u) + div_x q(u) ≥ 0`. -/
def IsWeakEntropySolution {d n : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ) (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) : Prop :=
  IsWeakSolution T Ω f u ∧
    ∀ ψ, IsNonnegScalarTestFunction T Ω ψ →
      IntegrableOn (fun p ↦ timePartialScalar ψ p * η (u p) +
        inner ℝ (spaceGradScalar ψ p) (q (u p))) (Set.Ioo 0 T ×ˢ Ω) volume ∧
      ∫ p in Set.Ioo 0 T ×ˢ Ω, (timePartialScalar ψ p * η (u p) +
        inner ℝ (spaceGradScalar ψ p) (q (u p))) ≤ 0

/-- Definitional expansion of `IsWeakEntropySolution`. -/
theorem isWeakEntropySolution_def {d n : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ) (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)) :
    IsWeakEntropySolution T Ω f η q u = (IsWeakSolution T Ω f u ∧
      ∀ ψ, IsNonnegScalarTestFunction T Ω ψ →
        IntegrableOn (fun p ↦ timePartialScalar ψ p * η (u p) +
          inner ℝ (spaceGradScalar ψ p) (q (u p))) (Set.Ioo 0 T ×ˢ Ω) volume ∧
        ∫ p in Set.Ioo 0 T ×ˢ Ω, (timePartialScalar ψ p * η (u p) +
          inner ℝ (spaceGradScalar ψ p) (q (u p))) ≤ 0) := by rfl

/-- Simp characterization of `IsWeakEntropySolution`. -/
@[simp] theorem isWeakEntropySolution_iff {d n : ℕ} {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ} {η : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} :
    IsWeakEntropySolution T Ω f η q u ↔ IsWeakSolution T Ω f u ∧
      ∀ ψ, IsNonnegScalarTestFunction T Ω ψ →
        IntegrableOn (fun p ↦ timePartialScalar ψ p * η (u p) +
          inner ℝ (spaceGradScalar ψ p) (q (u p))) (Set.Ioo 0 T ×ˢ Ω) volume ∧
        ∫ p in Set.Ioo 0 T ×ˢ Ω, (timePartialScalar ψ p * η (u p) +
          inner ℝ (spaceGradScalar ψ p) (q (u p))) ≤ 0 := by rfl

/-! ### 3. Measure-Valued Young-Measure Solutions & Dirac Recovery (Definition 2.2) -/

/-- Measure-valued Young-measure solution `ν_{t, x} ∈ 𝒫(ℝ^n)` of `∂_t u + div_x f(u) = 0` with
initial Dirac trace `ν_{0, x} = δ_{u₀(x)}` for a.e. `x ∈ Ω`. -/
def IsMeasureValuedSolution {d n : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (ν : ℝ × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  MeasureTheory.IsYoungMeasure ν ∧
    (∀ᵐ x ∂(volume.restrict Ω), ν (0, x) = Measure.dirac (u₀ x)) ∧
    (∀ᵐ p ∂(volume.restrict (Set.Ioo 0 T ×ˢ Ω)),
      Integrable (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ν p) ∧
        Integrable f (ν p)) ∧
    ∀ ψ, IsTestFunction T Ω ψ →
      IntegrableOn (fun p ↦ inner ℝ (timePartial ψ p) (MeasureTheory.measureBarycenter (ν p)) +
        frobeniusDot (spaceGradMatrix ψ p) (∫ ξ, f ξ ∂(ν p))) (Set.Ioo 0 T ×ˢ Ω) volume ∧
      ∫ p in Set.Ioo 0 T ×ˢ Ω,
        (inner ℝ (timePartial ψ p) (MeasureTheory.measureBarycenter (ν p)) +
          frobeniusDot (spaceGradMatrix ψ p) (∫ ξ, f ξ ∂(ν p))) = 0

/-- Definitional expansion of `IsMeasureValuedSolution`. -/
theorem isMeasureValuedSolution_def {d n : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (ν : ℝ × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin n))) :
    IsMeasureValuedSolution T Ω f u₀ ν = (MeasureTheory.IsYoungMeasure ν ∧
      (∀ᵐ x ∂(volume.restrict Ω), ν (0, x) = Measure.dirac (u₀ x)) ∧
      (∀ᵐ p ∂(volume.restrict (Set.Ioo 0 T ×ˢ Ω)),
        Integrable (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ν p) ∧
          Integrable f (ν p)) ∧
      ∀ ψ, IsTestFunction T Ω ψ →
        IntegrableOn (fun p ↦ inner ℝ (timePartial ψ p) (MeasureTheory.measureBarycenter (ν p)) +
          frobeniusDot (spaceGradMatrix ψ p) (∫ ξ, f ξ ∂(ν p))) (Set.Ioo 0 T ×ˢ Ω) volume ∧
        ∫ p in Set.Ioo 0 T ×ˢ Ω,
          (inner ℝ (timePartial ψ p) (MeasureTheory.measureBarycenter (ν p)) +
            frobeniusDot (spaceGradMatrix ψ p) (∫ ξ, f ξ ∂(ν p))) = 0) := by rfl

/-- Simp characterization of `IsMeasureValuedSolution`. -/
@[simp] theorem isMeasureValuedSolution_iff {d n : ℕ} {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {ν : ℝ × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin n))} :
    IsMeasureValuedSolution T Ω f u₀ ν ↔ MeasureTheory.IsYoungMeasure ν ∧
      (∀ᵐ x ∂(volume.restrict Ω), ν (0, x) = Measure.dirac (u₀ x)) ∧
      (∀ᵐ p ∂(volume.restrict (Set.Ioo 0 T ×ˢ Ω)),
        Integrable (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ν p) ∧
          Integrable f (ν p)) ∧
      ∀ ψ, IsTestFunction T Ω ψ →
        IntegrableOn (fun p ↦ inner ℝ (timePartial ψ p) (MeasureTheory.measureBarycenter (ν p)) +
          frobeniusDot (spaceGradMatrix ψ p) (∫ ξ, f ξ ∂(ν p))) (Set.Ioo 0 T ×ˢ Ω) volume ∧
        ∫ p in Set.Ioo 0 T ×ˢ Ω,
          (inner ℝ (timePartial ψ p) (MeasureTheory.measureBarycenter (ν p)) +
            frobeniusDot (spaceGradMatrix ψ p) (∫ ξ, f ξ ∂(ν p))) = 0 := by rfl

/-- Measure-valued entropy solution `ν_{t, x} ∈ 𝒫(ℝ^n)` satisfying both the Young-measure
conservation law and the Young-measure entropy inequality. -/
def IsMeasureValuedEntropySolution {d n : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ) (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (ν : ℝ × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsMeasureValuedSolution T Ω f u₀ ν ∧
    (∀ᵐ p ∂(volume.restrict (Set.Ioo 0 T ×ˢ Ω)), Integrable η (ν p) ∧ Integrable q (ν p)) ∧
    ∀ ψ, IsNonnegScalarTestFunction T Ω ψ →
      IntegrableOn (fun p ↦ timePartialScalar ψ p * MeasureTheory.youngPairing (ν p) η +
        inner ℝ (spaceGradScalar ψ p) (∫ ξ, q ξ ∂(ν p))) (Set.Ioo 0 T ×ˢ Ω) volume ∧
      ∫ p in Set.Ioo 0 T ×ˢ Ω, (timePartialScalar ψ p * MeasureTheory.youngPairing (ν p) η +
        inner ℝ (spaceGradScalar ψ p) (∫ ξ, q ξ ∂(ν p))) ≤ 0

/-- Definitional expansion of `IsMeasureValuedEntropySolution`. -/
theorem isMeasureValuedEntropySolution_def {d n : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ) (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
    (ν : ℝ × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin n))) :
    IsMeasureValuedEntropySolution T Ω f η q u₀ ν = (IsMeasureValuedSolution T Ω f u₀ ν ∧
      (∀ᵐ p ∂(volume.restrict (Set.Ioo 0 T ×ˢ Ω)), Integrable η (ν p) ∧ Integrable q (ν p)) ∧
      ∀ ψ, IsNonnegScalarTestFunction T Ω ψ →
        IntegrableOn (fun p ↦ timePartialScalar ψ p * MeasureTheory.youngPairing (ν p) η +
          inner ℝ (spaceGradScalar ψ p) (∫ ξ, q ξ ∂(ν p))) (Set.Ioo 0 T ×ˢ Ω) volume ∧
        ∫ p in Set.Ioo 0 T ×ˢ Ω, (timePartialScalar ψ p * MeasureTheory.youngPairing (ν p) η +
          inner ℝ (spaceGradScalar ψ p) (∫ ξ, q ξ ∂(ν p))) ≤ 0) := by rfl

/-- Simp characterization of `IsMeasureValuedEntropySolution`. -/
@[simp] theorem isMeasureValuedEntropySolution_iff {d n : ℕ} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ}
    {η : EuclideanSpace ℝ (Fin n) → ℝ} {q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {ν : ℝ × EuclideanSpace ℝ (Fin d) → Measure (EuclideanSpace ℝ (Fin n))} :
    IsMeasureValuedEntropySolution T Ω f η q u₀ ν ↔ IsMeasureValuedSolution T Ω f u₀ ν ∧
      (∀ᵐ p ∂(volume.restrict (Set.Ioo 0 T ×ˢ Ω)), Integrable η (ν p) ∧ Integrable q (ν p)) ∧
      ∀ ψ, IsNonnegScalarTestFunction T Ω ψ →
        IntegrableOn (fun p ↦ timePartialScalar ψ p * MeasureTheory.youngPairing (ν p) η +
          inner ℝ (spaceGradScalar ψ p) (∫ ξ, q ξ ∂(ν p))) (Set.Ioo 0 T ×ˢ Ω) volume ∧
        ∫ p in Set.Ioo 0 T ×ˢ Ω, (timePartialScalar ψ p * MeasureTheory.youngPairing (ν p) η +
          inner ℝ (spaceGradScalar ψ p) (∫ ξ, q ξ ∂(ν p))) ≤ 0 := by rfl

/-- Dirac Young-measure property for measurable state profiles `u`. -/
private lemma isYoungMeasure_dirac_profile {d n : ℕ}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hu : Measurable u) :
    MeasureTheory.IsYoungMeasure (fun p ↦ Measure.dirac (u p)) :=
  MeasureTheory.isYoungMeasure_dirac hu

/-- Dirac recovery for the conservation law: for measurable `u`, `p ↦ δ_{u(p)}` is a
measure-valued solution iff `u(0, ·) = u₀` a.e. on `Ω` and `u` is a weak solution. -/
theorem isMeasureValuedSolution_dirac_iff {d n : ℕ} {T : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hu : Measurable u) :
    IsMeasureValuedSolution T Ω f u₀ (fun p ↦ Measure.dirac (u p)) ↔
      (∀ᵐ x ∂(volume.restrict Ω), u (0, x) = u₀ x) ∧ IsWeakSolution T Ω f u := by
  simp only [isMeasureValuedSolution_iff, isWeakSolution_iff, MeasureTheory.dirac_eq_dirac_iff,
    MeasureTheory.measureBarycenter_dirac, MeasureTheory.integral_dirac]
  refine ⟨fun ⟨_, hinit, _, hpde⟩ ↦ ⟨hinit, hu.aestronglyMeasurable, hpde⟩,
    fun ⟨hinit, _, hpde⟩ ↦ ⟨MeasureTheory.isYoungMeasure_dirac hu, hinit, ?_, hpde⟩⟩
  exact .of_forall fun _ ↦
    ⟨MeasureTheory.integrable_dirac (by simp), MeasureTheory.integrable_dirac (by simp)⟩

/-- **Dirac Recovery Theorem**: for any measurable profile `u`, `p ↦ δ_{u(p)}` satisfies
`IsMeasureValuedEntropySolution` if and only if `u(0, x) = u₀(x)` for a.e. `x ∈ Ω` and `u`
satisfies `IsWeakEntropySolution`. -/
theorem isMeasureValuedEntropySolution_dirac_iff {d n : ℕ} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ}
    {η : EuclideanSpace ℝ (Fin n) → ℝ} {q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)}
    {u : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n)} (hu : Measurable u) :
    IsMeasureValuedEntropySolution T Ω f η q u₀ (fun p ↦ Measure.dirac (u p)) ↔
      (∀ᵐ x ∂(volume.restrict Ω), u (0, x) = u₀ x) ∧ IsWeakEntropySolution T Ω f η q u := by
  rw [isMeasureValuedEntropySolution_iff, isMeasureValuedSolution_dirac_iff hu,
    isWeakEntropySolution_iff]
  simp only [MeasureTheory.youngPairing_dirac, MeasureTheory.integral_dirac]
  refine ⟨fun ⟨⟨hinit, hw⟩, _, hent⟩ ↦ ⟨hinit, hw, hent⟩,
    fun ⟨hinit, hw, hent⟩ ↦ ⟨⟨hinit, hw⟩, ?_, hent⟩⟩
  exact .of_forall fun _ ↦
    ⟨MeasureTheory.integrable_dirac (by simp), MeasureTheory.integrable_dirac (by simp)⟩

/-! ### 4. Source Erratum 1: Inviscid Burgers Rarefaction Counterexample -/

/-- Spatial interval domain `Ω = {x ∈ ℝ¹ | 1 < x₀ < 2}` for the Burgers rarefaction witness. -/
def burgersRarefactionDomain : Set (EuclideanSpace ℝ (Fin 1)) := {x | 1 < x.ofLp 0 ∧ x.ofLp 0 < 2}

/-- Inviscid Burgers flux `f(u) = [u₀² / 2]` on `ℝ¹`. -/
noncomputable def burgersRarefactionFlux (u : EuclideanSpace ℝ (Fin 1)) :
    Matrix (Fin 1) (Fin 1) ℝ :=
  Matrix.of fun _ _ ↦ (u.ofLp 0) ^ 2 / 2

/-- Strictly concave physical Burgers entropy `η(u) = -u₀²` on `ℝ¹`. -/
noncomputable def burgersConcaveEntropy (u : EuclideanSpace ℝ (Fin 1)) : ℝ := -(u.ofLp 0) ^ 2

/-- Physical entropy flux `q(u) = -(2/3) u₀³` paired with `η(u) = -u₀²`. -/
noncomputable def burgersConcaveEntropyFlux (u : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ -(2 / 3 : ℝ) * (u.ofLp 0) ^ 3

/-- Smooth centered rarefaction wave `u(t, x) = x₀ / (t + 1)` (for `t > -1/2`) on `ℝ × ℝ¹`. -/
noncomputable def burgersRarefactionSol (p : ℝ × EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ if -1 / 2 < p.1 then p.2.ofLp 0 / (p.1 + 1) else p.2.ofLp 0

private noncomputable def realToEuclid1 : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun z := WithLp.toLp 2 fun _ ↦ z
  map_add' _ _ := by ext i; fin_cases i; rfl
  map_smul' _ _ := by ext i; fin_cases i; rfl
  invFun x := x.ofLp 0
  left_inv _ := rfl
  right_inv x := by ext i; fin_cases i; rfl
  norm_map' z := by simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

private lemma burgersRarefactionDomain_isOpen : IsOpen burgersRarefactionDomain := by
  have hproj : Continuous (fun x : EuclideanSpace ℝ (Fin 1) ↦ x.ofLp 0) :=
    realToEuclid1.symm.continuous
  exact (isOpen_lt continuous_const hproj).inter (isOpen_lt hproj continuous_const)

private lemma burgersRarefactionDomain_nonempty : burgersRarefactionDomain.Nonempty :=
  ⟨realToEuclid1 (3 / 2), by constructor <;> norm_num [realToEuclid1]⟩

private lemma realToEuclid1_eq_smul (z : ℝ) :
    realToEuclid1 z = z • EuclideanSpace.single 0 (1 : ℝ) := by
  ext i; fin_cases i; simp [realToEuclid1]

private lemma hasDerivAt_fst_section (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t := by
  have h0 := (((ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin 1))).hasFDerivAt
    (x := t)).hasDerivAt).add_const ((0 : ℝ), x)
  simpa only [ContinuousLinearMap.inl_apply, Prod.mk_add_mk, add_zero, zero_add] using h0

private lemma hasDerivAt_snd_realToEuclid1 (t z : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (t, realToEuclid1 s)) (0, EuclideanSpace.single 0 1) z := by
  let L : ℝ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 1) :=
    (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 1))).comp
      realToEuclid1.toContinuousLinearEquiv.toContinuousLinearMap
  have h0 := ((L.hasFDerivAt (x := z)).hasDerivAt).add_const
    (t, (0 : EuclideanSpace ℝ (Fin 1)))
  have hL1 : L 1 = (0, EuclideanSpace.single 0 1) := by
    simp [L, realToEuclid1_eq_smul]
  rw [hL1] at h0
  simpa only [L, ContinuousLinearMap.comp_apply, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add,
    add_zero] using h0

private lemma timePartialScalar_eq_fderiv {φ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (p : ℝ × EuclideanSpace ℝ (Fin 1)) :
    timePartialScalar φ p = fderiv ℝ φ p (1, 0) :=
  (((hφ.differentiable one_ne_zero p).hasFDerivAt).comp_hasDerivAt p.1
    (hasDerivAt_fst_section p.1 p.2)).deriv

private lemma spaceGradScalar_zero_eq_fderiv {φ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (p : ℝ × EuclideanSpace ℝ (Fin 1)) :
    (spaceGradScalar φ p).ofLp 0 = fderiv ℝ φ p (0, EuclideanSpace.single 0 1) := by
  rw [spaceGradScalar_ofLp]
  have hinr : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ (p.1, x))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 1))) p.2 := by
    have h0 := ((ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 1))).hasFDerivAt
      (x := p.2)).add_const (p.1, (0 : EuclideanSpace ℝ (Fin 1)))
    simpa only [ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero] using h0
  have hfd := (((hφ.differentiable one_ne_zero p).hasFDerivAt).comp p.2 hinr).fderiv
  exact congrArg (fun L ↦ L (EuclideanSpace.single 0 1)) hfd

private lemma ibp_burgers_rect {φ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ}
    (hφ : ContDiff ℝ 1 φ) (htsupp : tsupport φ ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ burgersRarefactionDomain)
    {A A' B B' : ℝ × ℝ → ℝ}
    (hA_cont : ContinuousOn A (Set.Icc 0 1 ×ˢ Set.Icc 1 2))
    (hA'_cont : ContinuousOn A' (Set.Icc 0 1 ×ˢ Set.Icc 1 2))
    (hB_cont : ContinuousOn B (Set.Icc 0 1 ×ˢ Set.Icc 1 2))
    (hB'_cont : ContinuousOn B' (Set.Icc 0 1 ×ˢ Set.Icc 1 2))
    (hA_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Ioo (1 : ℝ) 2,
      HasDerivAt (fun s ↦ A (s, z)) (A' (t, z)) t)
    (hB_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ z ∈ Set.Icc (1 : ℝ) 2,
      HasDerivAt (fun s ↦ B (t, s)) (B' (t, z)) z) :
    IntegrableOn (fun p ↦ timePartialScalar φ p * A (p.1, p.2.ofLp 0) +
        (spaceGradScalar φ p).ofLp 0 * B (p.1, p.2.ofLp 0))
      (Set.Ioo (0 : ℝ) 1 ×ˢ burgersRarefactionDomain) volume ∧
    ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ burgersRarefactionDomain,
      (timePartialScalar φ p * A (p.1, p.2.ofLp 0) +
        (spaceGradScalar φ p).ofLp 0 * B (p.1, p.2.ofLp 0)) =
      -∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 2,
        φ (q.1, realToEuclid1 q.2) * (A' q + B' q) := by
  let mp : ℝ × ℝ → ℝ × EuclideanSpace ℝ (Fin 1) := Prod.map id realToEuclid1
  have hmp_pres : MeasurePreserving mp volume volume :=
    (MeasurePreserving.id volume).prod realToEuclid1.measurePreserving
  have hmp_emb : MeasurableEmbedding mp :=
    MeasurableEmbedding.id.prodMap realToEuclid1.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hmp_cont : Continuous mp := continuous_id.prodMap realToEuclid1.continuous
  have hpre : mp ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ burgersRarefactionDomain) =
      Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 2 := by
    ext ⟨t, z⟩; simp [mp, burgersRarefactionDomain, realToEuclid1]
  have hdt_cont : Continuous (timePartialScalar φ) := by
    have heq : timePartialScalar φ = fun p ↦ fderiv ℝ φ p (1, 0) :=
      funext (timePartialScalar_eq_fderiv hφ)
    rw [heq]; exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hdx_cont : Continuous (fun p ↦ (spaceGradScalar φ p).ofLp 0) := by
    simp_rw [spaceGradScalar_zero_eq_fderiv hφ]
    exact (hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hK : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (1 : ℝ) 2) := isCompact_Icc.prod isCompact_Icc
  have hsub : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 2 ⊆ Set.Icc 0 1 ×ˢ Set.Icc 1 2 :=
    Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  let g1 : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun p ↦ timePartialScalar φ p * A (p.1, p.2.ofLp 0)
  let g2 : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun p ↦ (spaceGradScalar φ p).ofLp 0 * B (p.1, p.2.ofLp 0)
  have hg1_2d : IntegrableOn (fun q ↦ g1 (mp q)) (Set.Ioo 0 1 ×ˢ Set.Ioo 1 2) volume :=
    (ContinuousOn.integrableOn_compact hK
      ((hdt_cont.comp hmp_cont).continuousOn.mul hA_cont)).mono_set hsub
  have hg2_2d : IntegrableOn (fun q ↦ g2 (mp q)) (Set.Ioo 0 1 ×ˢ Set.Ioo 1 2) volume :=
    (ContinuousOn.integrableOn_compact hK
      ((hdx_cont.comp hmp_cont).continuousOn.mul hB_cont)).mono_set hsub
  have hint_orig : IntegrableOn (fun p ↦ g1 p + g2 p)
      (Set.Ioo (0 : ℝ) 1 ×ˢ burgersRarefactionDomain) volume := by
    have hemb := hmp_emb.integrableOn_map_iff (μ := volume)
      (s := Set.Ioo (0 : ℝ) 1 ×ˢ burgersRarefactionDomain) (f := fun p ↦ g1 p + g2 p)
    rw [hmp_pres.map_eq, hpre] at hemb
    exact hemb.mpr (hg1_2d.add hg2_2d)
  refine ⟨hint_orig, ?_⟩
  have hpull := hmp_pres.setIntegral_preimage_emb hmp_emb (fun p ↦ g1 p + g2 p)
    (Set.Ioo (0 : ℝ) 1 ×ˢ burgersRarefactionDomain)
  rw [hpre] at hpull
  rw [← hpull, integral_add hg1_2d hg2_2d]
  have hzero_t0 : ∀ z, φ (0, realToEuclid1 z) = 0 := fun z ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ (htsupp h).1.1.false
  have hzero_t1 : ∀ z, φ (1, realToEuclid1 z) = 0 := fun z ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ (htsupp h).1.2.false
  have hzero_z1 : ∀ t, φ (t, realToEuclid1 1) = 0 := fun t ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ (lt_irrefl (1 : ℝ)) (htsupp h).2.1
  have hzero_z2 : ∀ t, φ (t, realToEuclid1 2) = 0 := fun t ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ (lt_irrefl (2 : ℝ)) (htsupp h).2.2
  have hg1_A' : IntegrableOn (fun q : ℝ × ℝ ↦ φ (mp q) * A' q)
      (Set.Ioo 0 1 ×ˢ Set.Ioo 1 2) volume :=
    (ContinuousOn.integrableOn_compact hK
      ((hφ.continuous.comp hmp_cont).continuousOn.mul hA'_cont)).mono_set hsub
  have hg2_B' : IntegrableOn (fun q : ℝ × ℝ ↦ φ (mp q) * B' q)
      (Set.Ioo 0 1 ×ˢ Set.Ioo 1 2) volume :=
    (ContinuousOn.integrableOn_compact hK
      ((hφ.continuous.comp hmp_cont).continuousOn.mul hB'_cont)).mono_set hsub
  have hterm1 : ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 2, g1 (mp q) =
      -∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 2, φ (mp q) * A' q := by
    have hs1 : IntegrableOn (fun z : ℝ × ℝ ↦ g1 (mp z.swap))
        (Set.Ioo 1 2 ×ˢ Set.Ioo 0 1) (volume.prod volume) := by
      simpa only [Measure.volume_eq_prod, Function.comp_def] using hg1_2d.swap
    have hs2 : IntegrableOn (fun z : ℝ × ℝ ↦ φ (mp z.swap) * A' z.swap)
        (Set.Ioo 1 2 ×ˢ Set.Ioo 0 1) (volume.prod volume) := by
      simpa only [Measure.volume_eq_prod, Function.comp_def] using hg1_A'.swap
    rw [Measure.volume_eq_prod, ← setIntegral_prod_swap, setIntegral_prod _ hs1,
      ← setIntegral_prod_swap _ _ (fun q ↦ φ (mp q) * A' q),
      setIntegral_prod _ hs2, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun z hz ↦ ?_
    simp only [Prod.swap_prod_mk]
    rw [← integral_neg, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
    have hi1 : IntervalIntegrable (fun t ↦ g1 (mp (t, z))) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact ((hdt_cont.comp (continuous_id.prodMk continuous_const)).continuousOn).mul
        (hA_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun t ht ↦ ⟨ht, Set.Ioo_subset_Icc_self hz⟩)
    have hi2 : IntervalIntegrable (fun t ↦ φ (mp (t, z)) * A' (t, z)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact ((hφ.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn).mul
        (hA'_cont.comp (continuousOn_id.prodMk continuousOn_const)
          fun t ht ↦ ⟨ht, Set.Ioo_subset_Icc_self hz⟩)
    have hftc : ∫ t in (0 : ℝ)..1, (g1 (mp (t, z)) + φ (mp (t, z)) * A' (t, z)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t ↦ φ (mp (t, z)) * A (t, z))]
      · simp [mp, hzero_t1 z, hzero_t0 z]
      · intro t ht
        rw [Set.uIcc_of_le zero_le_one] at ht
        have hdφ : HasDerivAt (fun s ↦ φ (s, realToEuclid1 z))
            (timePartialScalar φ (mp (t, z))) t := by
          rw [timePartialScalar_eq_fderiv hφ]
          exact ((hφ.differentiable one_ne_zero (mp (t, z))).hasFDerivAt).comp_hasDerivAt t
            (hasDerivAt_fst_section t (realToEuclid1 z))
        exact hdφ.mul (hA_deriv t ht z hz)
      · exact hi1.add hi2
    rw [intervalIntegral.integral_add hi1 hi2] at hftc
    rw [intervalIntegral.integral_neg]
    linarith
  have hterm2 : ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 2, g2 (mp q) =
      -∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 2, φ (mp q) * B' q := by
    rw [Measure.volume_eq_prod, setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using hg2_2d),
      setIntegral_prod _ (by simpa [Measure.volume_eq_prod] using hg2_B'), ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hle12 : (1 : ℝ) ≤ 2 := by norm_num
    rw [← integral_neg, ← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hle12, ← intervalIntegral.integral_of_le hle12]
    have hi1 : IntervalIntegrable (fun z ↦ g2 (mp (t, z))) volume 1 2 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hle12]
      exact ((hdx_cont.comp (continuous_const.prodMk realToEuclid1.continuous)).continuousOn).mul
        (hB_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun z hz ↦ ⟨Set.Ioo_subset_Icc_self ht, hz⟩)
    have hi2 : IntervalIntegrable (fun z ↦ φ (mp (t, z)) * B' (t, z)) volume 1 2 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hle12]
      exact ((hφ.continuous.comp
        (continuous_const.prodMk realToEuclid1.continuous)).continuousOn).mul
        (hB'_cont.comp (continuousOn_const.prodMk continuousOn_id)
          fun z hz ↦ ⟨Set.Ioo_subset_Icc_self ht, hz⟩)
    have hftc : ∫ z in (1 : ℝ)..2, (g2 (mp (t, z)) + φ (mp (t, z)) * B' (t, z)) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun z ↦ φ (mp (t, z)) * B (t, z))]
      · simp [mp, hzero_z2 t, hzero_z1 t]
      · intro z hz
        rw [Set.uIcc_of_le hle12] at hz
        have hdφ : HasDerivAt (fun s ↦ φ (t, realToEuclid1 s))
            ((spaceGradScalar φ (mp (t, z))).ofLp 0) z := by
          rw [spaceGradScalar_zero_eq_fderiv hφ]
          exact ((hφ.differentiable one_ne_zero (mp (t, z))).hasFDerivAt).comp_hasDerivAt z
            (hasDerivAt_snd_realToEuclid1 t z)
        exact hdφ.mul (hB_deriv t ht z hz)
      · exact hi1.add hi2
    rw [intervalIntegral.integral_add hi1 hi2] at hftc
    rw [intervalIntegral.integral_neg]
    linarith
  rw [hterm1, hterm2, ← neg_add, ← integral_add hg1_A' hg2_B']
  congr 1
  exact setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun ⟨t, z⟩ _ ↦ by
    dsimp [mp]; ring

private lemma measurable_burgersRarefactionSol : Measurable burgersRarefactionSol := by
  have heq : burgersRarefactionSol = fun p ↦
      realToEuclid1 (if -1 / 2 < p.1 then p.2.ofLp 0 / (p.1 + 1) else p.2.ofLp 0) := rfl
  rw [heq]
  exact realToEuclid1.continuous.measurable.comp (Measurable.ite
    (measurableSet_lt measurable_const measurable_fst)
    ((realToEuclid1.symm.continuous.measurable.comp measurable_snd).div
      (measurable_fst.add measurable_const))
    (realToEuclid1.symm.continuous.measurable.comp measurable_snd))

/-- **Smooth Burgers Rarefaction Counterexample to Omitted-Entropy Inequality**: on `d = 1, n = 1`,
`T = 1`, `Ω = (1, 2)` (`IsOpen Ω` and `Ω.Nonempty`), the smooth inviscid Burgers rarefaction wave
`u(t, x) = x / (t + 1)` with concave entropy `η(u) = -u²` and entropy flux `q(u) = -(2/3) u³`
satisfies `IsWeakEntropySolution` and Dirac `IsMeasureValuedEntropySolution`, whereas there exists
a nonnegative test function `ψ ∈ C^1_c((0, 1) × Ω)` for which the un-repaired integral (with `u` in
place of `η(u)`) is strictly positive. -/
theorem erratum1_weak_entropy_missing_eta_burgers :
    IsOpen burgersRarefactionDomain ∧
    burgersRarefactionDomain.Nonempty ∧
    IsWeakEntropySolution 1 burgersRarefactionDomain
      burgersRarefactionFlux burgersConcaveEntropy burgersConcaveEntropyFlux
      burgersRarefactionSol ∧
    IsMeasureValuedEntropySolution 1 burgersRarefactionDomain
      burgersRarefactionFlux burgersConcaveEntropy burgersConcaveEntropyFlux
      (fun x ↦ burgersRarefactionSol (0, x))
      (fun p ↦ Measure.dirac (burgersRarefactionSol p)) ∧
    ∃ ψ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ,
      IsNonnegScalarTestFunction 1 burgersRarefactionDomain ψ ∧
      0 < ∫ p in Set.Ioo (0 : ℝ) 1 ×ˢ burgersRarefactionDomain,
        (timePartialScalar ψ p * (burgersRarefactionSol p).ofLp 0 +
          inner ℝ (spaceGradScalar ψ p)
            (burgersConcaveEntropyFlux (burgersRarefactionSol p))) := by
  have hmeas_set : MeasurableSet (Set.Ioo (0 : ℝ) 1 ×ˢ burgersRarefactionDomain) :=
    measurableSet_Ioo.prod burgersRarefactionDomain_isOpen.measurableSet
  let rect : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 1 2
  have hc_u : ContinuousOn (fun q : ℝ × ℝ ↦ q.2 / (q.1 + 1)) rect := fun q hq ↦
    (by fun_prop (disch := linarith [hq.1.1]) : ContinuousAt _ q).continuousWithinAt
  have hc_du : ContinuousOn (fun q : ℝ × ℝ ↦ -q.2 / (q.1 + 1) ^ 2) rect := fun q hq ↦
    (by fun_prop (disch := exact pow_ne_zero 2 (by linarith [hq.1.1])) :
      ContinuousAt _ q).continuousWithinAt
  have hc_pdu : ContinuousOn (fun q : ℝ × ℝ ↦ q.2 / (q.1 + 1) ^ 2) rect := fun q hq ↦
    (by fun_prop (disch := exact pow_ne_zero 2 (by linarith [hq.1.1])) :
      ContinuousAt _ q).continuousWithinAt
  have hc_f : ContinuousOn (fun q : ℝ × ℝ ↦ (q.2 / (q.1 + 1)) ^ 2 / 2) rect := fun q hq ↦
    (by fun_prop (disch := linarith [hq.1.1]) : ContinuousAt _ q).continuousWithinAt
  have hc_eta : ContinuousOn (fun q : ℝ × ℝ ↦ -(q.2 / (q.1 + 1)) ^ 2) rect := fun q hq ↦
    (by fun_prop (disch := linarith [hq.1.1]) : ContinuousAt _ q).continuousWithinAt
  have hc_q : ContinuousOn (fun q : ℝ × ℝ ↦ -(2 / 3 : ℝ) * (q.2 / (q.1 + 1)) ^ 3) rect :=
    fun q hq ↦ (by fun_prop (disch := linarith [hq.1.1]) : ContinuousAt _ q).continuousWithinAt
  have hc_d2 : ContinuousOn (fun q : ℝ × ℝ ↦ 2 * q.2 ^ 2 / (q.1 + 1) ^ 3) rect := fun q hq ↦
    (by fun_prop (disch := exact pow_ne_zero 3 (by linarith [hq.1.1])) :
      ContinuousAt _ q).continuousWithinAt
  have hc_nd2 : ContinuousOn (fun q : ℝ × ℝ ↦ -2 * q.2 ^ 2 / (q.1 + 1) ^ 3) rect := fun q hq ↦
    (by fun_prop (disch := exact pow_ne_zero 3 (by linarith [hq.1.1])) :
      ContinuousAt _ q).continuousWithinAt
  have hd_t : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z : ℝ,
      HasDerivAt (fun s ↦ z / (s + 1)) (-z / (t + 1) ^ 2) t := fun t ht z ↦ by
    have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
    have hd1 : HasDerivAt (fun s : ℝ ↦ s + 1) 1 t := by
      simpa using (hasDerivAt_id' t).add_const (1 : ℝ)
    simp_rw [div_eq_mul_inv]
    convert (hd1.inv ht1).const_mul z using 1; ring
  have hd_z3 : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∀ z : ℝ,
      HasDerivAt (fun s ↦ -(2 / 3 : ℝ) * (s / (t + 1)) ^ 3) (-2 * z ^ 2 / (t + 1) ^ 3) z :=
    fun t ht z ↦ by
      have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
      have hd1 : HasDerivAt (fun s : ℝ ↦ s / (t + 1)) (1 / (t + 1)) z := by
        simpa using (hasDerivAt_id' z).div_const (t + 1)
      have hd3 : HasDerivAt (fun s : ℝ ↦ (s / (t + 1)) ^ 3)
          ((3 : ℕ) * (z / (t + 1)) ^ (3 - 1) * (1 / (t + 1))) z := by
        simpa only [Function.comp_def] using (hasDerivAt_pow 3 (z / (t + 1))).comp z hd1
      convert hd3.const_mul (-(2 / 3 : ℝ)) using 1
      norm_num; field_simp
  have hsol : IsWeakEntropySolution 1 burgersRarefactionDomain
      burgersRarefactionFlux burgersConcaveEntropy burgersConcaveEntropyFlux
      burgersRarefactionSol := by
    refine ⟨⟨measurable_burgersRarefactionSol.aestronglyMeasurable, fun ψ hψ ↦ ?_⟩, fun ψ hψ ↦ ?_⟩
    · let φ : ℝ × EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ (ψ p).ofLp 0
      have hφ_c1 : ContDiff ℝ 1 φ := realToEuclid1.symm.contDiff.comp hψ.1
      have htsupp : tsupport φ ⊆ Set.Ioo (0 : ℝ) 1 ×ˢ burgersRarefactionDomain := by
        refine (closure_mono fun p hp ↦ ?_).trans hψ.2.2
        rw [Function.mem_support] at hp ⊢
        exact fun h0 ↦ hp (by simp [φ, h0])
      have hibp := ibp_burgers_rect hφ_c1 htsupp hc_u hc_du hc_f hc_pdu
        (fun t ht z _ ↦ hd_t t ht z) (fun t ht z _ ↦ by
          have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
          have hd1 : HasDerivAt (fun s : ℝ ↦ s / (t + 1)) (1 / (t + 1)) z := by
            simpa using (hasDerivAt_id' z).div_const (t + 1)
          have hd2 : HasDerivAt (fun s : ℝ ↦ (s / (t + 1)) ^ 2)
              ((2 : ℕ) * (z / (t + 1)) ^ (2 - 1) * (1 / (t + 1))) z := by
            simpa only [Function.comp_def] using (hasDerivAt_pow 2 (z / (t + 1))).comp z hd1
          convert hd2.div_const 2 using 1
          norm_num; field_simp)
      have heq_on : Set.EqOn
          (fun p ↦ inner ℝ (timePartial ψ p) (burgersRarefactionSol p) +
            frobeniusDot (spaceGradMatrix ψ p) (burgersRarefactionFlux (burgersRarefactionSol p)))
          (fun p ↦ timePartialScalar φ p * (p.2.ofLp 0 / (p.1 + 1)) +
            (spaceGradScalar φ p).ofLp 0 * ((p.2.ofLp 0 / (p.1 + 1)) ^ 2 / 2))
          (Set.Ioo (0 : ℝ) 1 ×ˢ burgersRarefactionDomain) := by
        intro p hp
        have ht : -1 / 2 < p.1 := by linarith [hp.1.1]
        have hdt : (timePartial ψ p).ofLp 0 = timePartialScalar φ p := by
          have hd : DifferentiableAt ℝ (fun t ↦ ψ (t, p.2)) p.1 :=
            (hψ.1.differentiable one_ne_zero p).comp p.1
              (differentiableAt_id.prodMk (differentiableAt_const p.2))
          let L1 := realToEuclid1.symm.toContinuousLinearEquiv.toContinuousLinearMap
          exact ((L1.hasFDerivAt.comp_hasDerivAt p.1 hd.hasDerivAt).deriv).symm
        have hdx : spaceGradMatrix ψ p 0 0 = (spaceGradScalar φ p).ofLp 0 := by
          simp only [spaceGradMatrix_apply, spaceGradScalar_ofLp]
          have hd : DifferentiableAt ℝ (fun x ↦ ψ (p.1, x)) p.2 :=
            (hψ.1.differentiable one_ne_zero p).comp p.2
              ((differentiableAt_const p.1).prodMk differentiableAt_id)
          exact (congrArg (fun L ↦ L (EuclideanSpace.single 0 1))
            (realToEuclid1.symm.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
              p.2 hd.hasFDerivAt).fderiv).symm
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          Fin.sum_univ_one, frobeniusDot_def, burgersRarefactionSol, burgersRarefactionFlux,
          Matrix.of_apply, WithLp.ofLp_toLp, ht, ↓reduceIte, hdt, spaceGradScalar_ofLp] at hdx ⊢
        rw [hdx]; ring
      refine ⟨hibp.1.congr_fun_ae
        (heq_on.symm.eventuallyEq_of_mem (self_mem_ae_restrict hmeas_set)), ?_⟩
      rw [setIntegral_congr_fun hmeas_set heq_on, hibp.2]
      have hzero : ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 2,
          φ (q.1, realToEuclid1 q.2) * (-q.2 / (q.1 + 1) ^ 2 + q.2 / (q.1 + 1) ^ 2) = 0 := by
        rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
          (g := fun _ ↦ (0 : ℝ)) (fun _ _ ↦ by dsimp; ring)]; simp
      linarith
    · have hibp := ibp_burgers_rect hψ.1 hψ.2.2.1 hc_eta hc_d2 hc_q hc_nd2
        (fun t ht z _ ↦ by
          have ht1 : t + 1 ≠ 0 := by linarith [ht.1]
          have hd2 : HasDerivAt (fun s : ℝ ↦ (z / (s + 1)) ^ 2)
              ((2 : ℕ) * (z / (t + 1)) ^ (2 - 1) * (-z / (t + 1) ^ 2)) t := by
            simpa only [Function.comp_def] using
              (hasDerivAt_pow 2 (z / (t + 1))).comp t (hd_t t ht z)
          convert hd2.neg using 1
          norm_num; field_simp)
        (fun t ht z _ ↦ hd_z3 t ht z)
      have heq_on : Set.EqOn
          (fun p ↦ timePartialScalar ψ p * burgersConcaveEntropy (burgersRarefactionSol p) +
            inner ℝ (spaceGradScalar ψ p) (burgersConcaveEntropyFlux (burgersRarefactionSol p)))
          (fun p ↦ timePartialScalar ψ p * (-(p.2.ofLp 0 / (p.1 + 1)) ^ 2) +
            (spaceGradScalar ψ p).ofLp 0 * (-(2 / 3 : ℝ) * (p.2.ofLp 0 / (p.1 + 1)) ^ 3))
          (Set.Ioo (0 : ℝ) 1 ×ˢ burgersRarefactionDomain) := by
        intro p hp
        have ht : -1 / 2 < p.1 := by linarith [hp.1.1]
        simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
          Fin.sum_univ_one, burgersRarefactionSol, burgersConcaveEntropy,
          burgersConcaveEntropyFlux, WithLp.ofLp_toLp, ht, ↓reduceIte]
        ring
      refine ⟨hibp.1.congr_fun_ae
        (heq_on.symm.eventuallyEq_of_mem (self_mem_ae_restrict hmeas_set)), ?_⟩
      rw [setIntegral_congr_fun hmeas_set heq_on, hibp.2]
      have hzero : ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 2,
          ψ (q.1, realToEuclid1 q.2) *
            (2 * q.2 ^ 2 / (q.1 + 1) ^ 3 + -2 * q.2 ^ 2 / (q.1 + 1) ^ 3) = 0 := by
        rw [setIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo)
          (g := fun _ ↦ (0 : ℝ)) (fun _ _ ↦ by dsimp; ring)]; simp
      linarith
  have hmv : IsMeasureValuedEntropySolution 1 burgersRarefactionDomain
      burgersRarefactionFlux burgersConcaveEntropy burgersConcaveEntropyFlux
      (fun x ↦ burgersRarefactionSol (0, x))
      (fun p ↦ Measure.dirac (burgersRarefactionSol p)) :=
    (isMeasureValuedEntropySolution_dirac_iff measurable_burgersRarefactionSol).mpr
      ⟨.of_forall fun _ ↦ rfl, hsol⟩
  refine ⟨burgersRarefactionDomain_isOpen, burgersRarefactionDomain_nonempty, hsol, hmv, ?_⟩
  obtain ⟨ψ, hψ, hψ_pos⟩ := exists_isNonnegScalarTestFunction_pos_integral zero_lt_one
    burgersRarefactionDomain_isOpen burgersRarefactionDomain_nonempty
  refine ⟨ψ, hψ, ?_⟩
  have hibp := ibp_burgers_rect hψ.1 hψ.2.2.1 hc_u hc_du hc_q hc_nd2
    (fun t ht z _ ↦ hd_t t ht z) (fun t ht z _ ↦ hd_z3 t ht z)
  have heq_on : Set.EqOn
      (fun p ↦ timePartialScalar ψ p * (burgersRarefactionSol p).ofLp 0 +
        inner ℝ (spaceGradScalar ψ p) (burgersConcaveEntropyFlux (burgersRarefactionSol p)))
      (fun p ↦ timePartialScalar ψ p * (p.2.ofLp 0 / (p.1 + 1)) +
        (spaceGradScalar ψ p).ofLp 0 * (-(2 / 3 : ℝ) * (p.2.ofLp 0 / (p.1 + 1)) ^ 3))
      (Set.Ioo (0 : ℝ) 1 ×ˢ burgersRarefactionDomain) := by
    intro p hp
    have ht : -1 / 2 < p.1 := by linarith [hp.1.1]
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_one, burgersRarefactionSol, burgersConcaveEntropyFlux, WithLp.ofLp_toLp,
      ht, ↓reduceIte]
    ring
  rw [setIntegral_congr_fun hmeas_set heq_on, hibp.2, ← integral_neg]
  let mp : ℝ × ℝ → ℝ × EuclideanSpace ℝ (Fin 1) := Prod.map id realToEuclid1
  have hmp_pres : MeasurePreserving mp volume volume :=
    (MeasurePreserving.id volume).prod realToEuclid1.measurePreserving
  have hmp_emb : MeasurableEmbedding mp :=
    MeasurableEmbedding.id.prodMap realToEuclid1.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hpre : mp ⁻¹' (Set.Ioo (0 : ℝ) 1 ×ˢ burgersRarefactionDomain) =
      Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 2 := by
    ext ⟨t, z⟩; simp [mp, burgersRarefactionDomain, realToEuclid1]
  have hpull := hmp_pres.setIntegral_preimage_emb hmp_emb ψ
    (Set.Ioo (0 : ℝ) 1 ×ˢ burgersRarefactionDomain)
  rw [hpre] at hpull
  have hK : IsCompact rect := isCompact_Icc.prod isCompact_Icc
  have hsub : Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 2 ⊆ rect :=
    Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
  have hφ2d : ContinuousOn (fun q : ℝ × ℝ ↦ ψ (mp q)) rect :=
    (hψ.1.continuous.comp (continuous_id.prodMap realToEuclid1.continuous)).continuousOn
  have hint_lhs : IntegrableOn (fun q : ℝ × ℝ ↦ (1 / 4 : ℝ) * ψ (mp q))
      (Set.Ioo 0 1 ×ˢ Set.Ioo 1 2) volume :=
    (ContinuousOn.integrableOn_compact hK
      ((continuous_const.mul (hψ.1.continuous.comp
        (continuous_id.prodMap realToEuclid1.continuous))).continuousOn)).mono_set hsub
  have hint_rhs : IntegrableOn
      (fun q : ℝ × ℝ ↦ -(ψ (q.1, realToEuclid1 q.2) *
        (-q.2 / (q.1 + 1) ^ 2 + -2 * q.2 ^ 2 / (q.1 + 1) ^ 3)))
      (Set.Ioo 0 1 ×ˢ Set.Ioo 1 2) volume := by
    refine (ContinuousOn.integrableOn_compact hK (fun q hq ↦ ?_)).mono_set hsub
    have h1 := hφ2d q hq
    have h2 := hc_du q hq
    have h3 := hc_nd2 q hq
    exact (h1.mul (h2.add h3)).neg
  have hmono : ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 2, (1 / 4 : ℝ) * ψ (mp q) ≤
      ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 2,
        -(ψ (q.1, realToEuclid1 q.2) *
          (-q.2 / (q.1 + 1) ^ 2 + -2 * q.2 ^ 2 / (q.1 + 1) ^ 3)) := by
    refine setIntegral_mono_on hint_lhs hint_rhs (measurableSet_Ioo.prod measurableSet_Ioo) ?_
    intro ⟨t, z⟩ ⟨ht, hz⟩
    have ht1 : 0 < t + 1 := by linarith [ht.1]
    have ht2 : (t + 1) ^ 2 < 4 := by nlinarith [ht.1, ht.2]
    have h14 : (1 / 4 : ℝ) ≤ z / (t + 1) ^ 2 := by
      rw [div_le_div_iff₀ (by norm_num) (pow_pos ht1 2)]; nlinarith [hz.1, ht2]
    have hnonneg2 : 0 ≤ 2 * z ^ 2 / (t + 1) ^ 3 := div_nonneg (by positivity) (pow_nonneg ht1.le 3)
    have hcoef : (1 / 4 : ℝ) ≤ -(-z / (t + 1) ^ 2 + -2 * z ^ 2 / (t + 1) ^ 3) := by
      have heq : -(-z / (t + 1) ^ 2 + -2 * z ^ 2 / (t + 1) ^ 3) =
          z / (t + 1) ^ 2 + 2 * z ^ 2 / (t + 1) ^ 3 := by ring
      linarith
    calc (1 / 4 : ℝ) * ψ (mp (t, z))
        = ψ (t, realToEuclid1 z) * (1 / 4 : ℝ) := by simp [mp, mul_comm]
      _ ≤ ψ (t, realToEuclid1 z) * (-(-z / (t + 1) ^ 2 + -2 * z ^ 2 / (t + 1) ^ 3)) :=
          mul_le_mul_of_nonneg_left hcoef (hψ.2.2.2 (t, realToEuclid1 z))
      _ = -(ψ (t, realToEuclid1 z) * (-z / (t + 1) ^ 2 + -2 * z ^ 2 / (t + 1) ^ 3)) := by ring
  have hpos_lhs : 0 < ∫ q in Set.Ioo (0 : ℝ) 1 ×ˢ Set.Ioo (1 : ℝ) 2, (1 / 4 : ℝ) * ψ (mp q) := by
    rw [integral_const_mul, hpull]; positivity
  exact hpos_lhs.trans_le hmono

/-! ### 5. Continuous Density LP (Section 2.2) & Random Conservation Laws (Section 4.1) -/

/-- Probability density parameterization `F : α → ℝ^n → [0, ∞)` of a Young measure with joint
measurability, nonnegativity, and fiberwise unit mass. -/
def IsYoungDensity {α : Type*} [MeasurableSpace α] {n : ℕ}
    (F : α → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Measurable (Function.uncurry F) ∧ (∀ p ξ, 0 ≤ F p ξ) ∧
    ∀ p, Integrable (F p) volume ∧ ∫ ξ, F p ξ = 1

/-- Definitional expansion of `IsYoungDensity`. -/
theorem isYoungDensity_def {α : Type*} [MeasurableSpace α] {n : ℕ}
    (F : α → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsYoungDensity F = (Measurable (Function.uncurry F) ∧ (∀ p ξ, 0 ≤ F p ξ) ∧
      ∀ p, Integrable (F p) volume ∧ ∫ ξ, F p ξ = 1) := by rfl

/-- Simp characterization of `IsYoungDensity`. -/
@[simp] theorem isYoungDensity_iff {α : Type*} [MeasurableSpace α] {n : ℕ}
    {F : α → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsYoungDensity F ↔ Measurable (Function.uncurry F) ∧ (∀ p ξ, 0 ≤ F p ξ) ∧
      ∀ p, Integrable (F p) volume ∧ ∫ ξ, F p ξ = 1 := by rfl

/-- Fiberwise absolutely continuous measure `ν_p = F(p, ·) dξ` generated by a density `F`. -/
noncomputable def densityYoungMeasure {α : Type*} {n : ℕ}
    (F : α → EuclideanSpace ℝ (Fin n) → ℝ) (p : α) : Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity fun ξ ↦ ENNReal.ofReal (F p ξ)

/-- Definitional formula for `densityYoungMeasure`. -/
theorem densityYoungMeasure_def {α : Type*} {n : ℕ}
    (F : α → EuclideanSpace ℝ (Fin n) → ℝ) (p : α) :
    densityYoungMeasure F p = volume.withDensity fun ξ ↦ ENNReal.ofReal (F p ξ) := by rfl

/-- Every `IsYoungDensity F` generates a genuine `MeasureTheory.IsYoungMeasure`. -/
theorem isYoungMeasure_densityYoungMeasure {α : Type*} [MeasurableSpace α] {n : ℕ}
    {F : α → EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsYoungDensity F) :
    MeasureTheory.IsYoungMeasure (densityYoungMeasure F) := by
  refine ⟨fun p ↦ ⟨?_⟩, fun s hs ↦ ?_⟩
  · rw [densityYoungMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (hF.2.2 p).1 (.of_forall (hF.2.1 p)),
      (hF.2.2 p).2, ENNReal.ofReal_one]
  · simp_rw [densityYoungMeasure_def, withDensity_apply _ hs]
    exact Measurable.lintegral_prod_right (ENNReal.measurable_ofReal.comp hF.1)

/-- Young duality pairing of `densityYoungMeasure F p` against any observable `η` reduces to the
Lebesgue phase-space integral `∫ ξ, η ξ * F p ξ`. -/
theorem youngPairing_densityYoungMeasure {α : Type*} [MeasurableSpace α] {n : ℕ}
    {F : α → EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsYoungDensity F) (p : α)
    (η : EuclideanSpace ℝ (Fin n) → ℝ) :
    MeasureTheory.youngPairing (densityYoungMeasure F p) η = ∫ ξ, η ξ * F p ξ := by
  have hm : Measurable fun ξ ↦ ENNReal.ofReal (F p ξ) :=
    ENNReal.measurable_ofReal.comp hF.1.of_uncurry_left
  rw [MeasureTheory.youngPairing_apply, densityYoungMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hm (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (hF.2.1 p ξ), smul_eq_mul, mul_comm]

/-- Barycenter of `densityYoungMeasure F p` as the first moment `∫ ξ, F p ξ • ξ`. -/
theorem measureBarycenter_densityYoungMeasure {α : Type*} [MeasurableSpace α] {n : ℕ}
    {F : α → EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsYoungDensity F) (p : α) :
    MeasureTheory.measureBarycenter (densityYoungMeasure F p) = ∫ ξ, F p ξ • ξ := by
  have hm : Measurable fun ξ ↦ ENNReal.ofReal (F p ξ) :=
    ENNReal.measurable_ofReal.comp hF.1.of_uncurry_left
  rw [MeasureTheory.measureBarycenter_def, densityYoungMeasure_def,
    integral_withDensity_eq_integral_toReal_smul hm (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (hF.2.1 p ξ)]

/-- Continuous entropy-maximization LP objective `∫_{Ω} ∫_{ℝ^n} η(ξ) F(t, x, ξ) dξ dx`. -/
noncomputable def continuousEntropyLPObjective {d n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, ∫ ξ, η ξ * F (t, x) ξ

/-- Definitional formula for `continuousEntropyLPObjective`. -/
theorem continuousEntropyLPObjective_def {d n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    continuousEntropyLPObjective Ω η F t = ∫ x in Ω, ∫ ξ, η ξ * F (t, x) ξ := by rfl

/-- For any `IsYoungDensity F`, `continuousEntropyLPObjective` equals the spatial integral of the
Young-measure entropy pairing `⟨𝒱_{t, x}, η⟩`. -/
theorem continuousEntropyLPObjective_eq_youngPairing {d n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (η : EuclideanSpace ℝ (Fin n) → ℝ)
    {F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ} (hF : IsYoungDensity F)
    (t : ℝ) :
    continuousEntropyLPObjective Ω η F t =
      ∫ x in Ω, MeasureTheory.youngPairing (densityYoungMeasure F (t, x)) η := by
  simp_rw [continuousEntropyLPObjective_def, youngPairing_densityYoungMeasure hF]

/-- Continuous density LP normalization and first-moment transport constraints. -/
def IsContinuousDensityLPFeasible {d n : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ)
    (F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsYoungDensity F ∧
    ∀ p ∈ Set.Ioo 0 T ×ˢ Ω,
      (∀ ξ, DifferentiableAt ℝ (fun t ↦ F (t, p.2) ξ) p.1 ∧
        DifferentiableAt ℝ (fun x ↦ F (p.1, x) ξ) p.2) ∧
      Integrable (fun ξ ↦ timePartialScalar (fun r ↦ F r ξ) p • ξ +
        WithLp.toLp 2 (Matrix.mulVec (f ξ) (spaceGradScalar (fun r ↦ F r ξ) p).ofLp)) volume ∧
      ∫ ξ, (timePartialScalar (fun r ↦ F r ξ) p • ξ +
        WithLp.toLp 2 (Matrix.mulVec (f ξ) (spaceGradScalar (fun r ↦ F r ξ) p).ofLp)) = 0

/-- Definitional expansion of `IsContinuousDensityLPFeasible`. -/
theorem isContinuousDensityLPFeasible_def {d n : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ)
    (F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsContinuousDensityLPFeasible T Ω f F = (IsYoungDensity F ∧
      ∀ p ∈ Set.Ioo 0 T ×ˢ Ω,
        (∀ ξ, DifferentiableAt ℝ (fun t ↦ F (t, p.2) ξ) p.1 ∧
          DifferentiableAt ℝ (fun x ↦ F (p.1, x) ξ) p.2) ∧
        Integrable (fun ξ ↦ timePartialScalar (fun r ↦ F r ξ) p • ξ +
          WithLp.toLp 2 (Matrix.mulVec (f ξ) (spaceGradScalar (fun r ↦ F r ξ) p).ofLp)) volume ∧
        ∫ ξ, (timePartialScalar (fun r ↦ F r ξ) p • ξ +
          WithLp.toLp 2 (Matrix.mulVec (f ξ) (spaceGradScalar (fun r ↦ F r ξ) p).ofLp)) = 0) := by
  rfl

/-- Simp characterization of `IsContinuousDensityLPFeasible`. -/
@[simp] theorem isContinuousDensityLPFeasible_iff {d n : ℕ} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ}
    {F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n) → ℝ} :
    IsContinuousDensityLPFeasible T Ω f F ↔ IsYoungDensity F ∧
      ∀ p ∈ Set.Ioo 0 T ×ˢ Ω,
        (∀ ξ, DifferentiableAt ℝ (fun t ↦ F (t, p.2) ξ) p.1 ∧
          DifferentiableAt ℝ (fun x ↦ F (p.1, x) ξ) p.2) ∧
        Integrable (fun ξ ↦ timePartialScalar (fun r ↦ F r ξ) p • ξ +
          WithLp.toLp 2 (Matrix.mulVec (f ξ) (spaceGradScalar (fun r ↦ F r ξ) p).ofLp)) volume ∧
        ∫ ξ, (timePartialScalar (fun r ↦ F r ξ) p • ξ +
          WithLp.toLp 2 (Matrix.mulVec (f ξ) (spaceGradScalar (fun r ↦ F r ξ) p).ofLp)) = 0 := by
  rfl

/-- Every space-time-homogeneous probability density `g : ℝ^n → ℝ` (`g ≥ 0`, `∫ g = 1`)
satisfies `IsContinuousDensityLPFeasible`. -/
theorem isContinuousDensityLPFeasible_stationary {d n : ℕ} (T : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ ξ, 0 ≤ g ξ)
    (hg_int : Integrable g volume) (hg_one : ∫ ξ, g ξ = 1) :
    IsContinuousDensityLPFeasible T Ω f (fun _ ξ ↦ g ξ) := by
  refine ⟨⟨hg_meas.comp measurable_snd, fun _ ξ ↦ hg_nn ξ, fun _ ↦ ⟨hg_int, hg_one⟩⟩, fun p _ ↦ ?_⟩
  have hdt : ∀ ξ, timePartialScalar (fun _ : ℝ × EuclideanSpace ℝ (Fin d) ↦ g ξ) p = 0 :=
    fun ξ ↦ by simp [timePartialScalar_def]
  have hdx : ∀ ξ, (spaceGradScalar (fun _ : ℝ × EuclideanSpace ℝ (Fin d) ↦ g ξ) p).ofLp = 0 :=
    fun ξ ↦ by ext i; simp [spaceGradScalar_ofLp]
  refine ⟨fun ξ ↦ ⟨differentiableAt_const _, differentiableAt_const _⟩, ?_⟩
  simp [hdt, hdx]

/-- Random-parameter probability density `p(ω)` on `D ⊆ ℝ^m`. -/
def IsRandomParameterDensity {m : ℕ} (D : Set (EuclideanSpace ℝ (Fin m)))
    (p_ω : EuclideanSpace ℝ (Fin m) → ℝ) : Prop :=
  MeasurableSet D ∧ (∀ ω ∈ D, 0 ≤ p_ω ω) ∧ IntegrableOn p_ω D volume ∧ ∫ ω in D, p_ω ω = 1

/-- Definitional expansion of `IsRandomParameterDensity`. -/
theorem isRandomParameterDensity_def {m : ℕ} (D : Set (EuclideanSpace ℝ (Fin m)))
    (p_ω : EuclideanSpace ℝ (Fin m) → ℝ) :
    IsRandomParameterDensity D p_ω = (MeasurableSet D ∧ (∀ ω ∈ D, 0 ≤ p_ω ω) ∧
      IntegrableOn p_ω D volume ∧ ∫ ω in D, p_ω ω = 1) := by rfl

/-- Simp characterization of `IsRandomParameterDensity`. -/
@[simp] theorem isRandomParameterDensity_iff {m : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    {p_ω : EuclideanSpace ℝ (Fin m) → ℝ} :
    IsRandomParameterDensity D p_ω ↔ MeasurableSet D ∧ (∀ ω ∈ D, 0 ≤ p_ω ω) ∧
      IntegrableOn p_ω D volume ∧ ∫ ω in D, p_ω ω = 1 := by rfl

/-- Random weak solution `u(t, x, ω)` tested against `ψ ∈ C^1_c((0, T) × Ω; ℝ^n)` and `φ`
continuous on `D` weighted by `p(ω)` on `D`. -/
def IsRandomWeakSolution {d m n : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (D : Set (EuclideanSpace ℝ (Fin m))) (p_ω : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ)
    (u : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n)) : Prop :=
  IsRandomParameterDensity D p_ω ∧
    AEStronglyMeasurable u (volume.restrict ((Set.Ioo 0 T ×ˢ Ω) ×ˢ D)) ∧
    ∀ (ψ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
      (φ : EuclideanSpace ℝ (Fin m) → ℝ), IsTestFunction T Ω ψ → ContinuousOn φ D →
        IntegrableOn (fun r ↦ (inner ℝ (timePartial ψ r.1) (u r) +
          frobeniusDot (spaceGradMatrix ψ r.1) (f (u r))) * φ r.2 * p_ω r.2)
          ((Set.Ioo 0 T ×ˢ Ω) ×ˢ D) volume ∧
        ∫ r in (Set.Ioo 0 T ×ˢ Ω) ×ˢ D, (inner ℝ (timePartial ψ r.1) (u r) +
          frobeniusDot (spaceGradMatrix ψ r.1) (f (u r))) * φ r.2 * p_ω r.2 = 0

/-- Simp characterization of `IsRandomWeakSolution`. -/
@[simp] theorem isRandomWeakSolution_iff {d m n : ℕ} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {D : Set (EuclideanSpace ℝ (Fin m))}
    {p_ω : EuclideanSpace ℝ (Fin m) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ}
    {u : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n)} :
    IsRandomWeakSolution T Ω D p_ω f u ↔
      IsRandomParameterDensity D p_ω ∧
        AEStronglyMeasurable u (volume.restrict ((Set.Ioo 0 T ×ˢ Ω) ×ˢ D)) ∧
        ∀ (ψ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
          (φ : EuclideanSpace ℝ (Fin m) → ℝ), IsTestFunction T Ω ψ → ContinuousOn φ D →
            IntegrableOn (fun r ↦ (inner ℝ (timePartial ψ r.1) (u r) +
              frobeniusDot (spaceGradMatrix ψ r.1) (f (u r))) * φ r.2 * p_ω r.2)
              ((Set.Ioo 0 T ×ˢ Ω) ×ˢ D) volume ∧
            ∫ r in (Set.Ioo 0 T ×ˢ Ω) ×ˢ D, (inner ℝ (timePartial ψ r.1) (u r) +
              frobeniusDot (spaceGradMatrix ψ r.1) (f (u r))) * φ r.2 * p_ω r.2 = 0 := by rfl

/-- Random weak entropy solution `u(t, x, ω)` on `(0, T) × Ω × D`. -/
def IsRandomWeakEntropySolution {d m n : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (D : Set (EuclideanSpace ℝ (Fin m))) (p_ω : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ) (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (u : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n)) : Prop :=
  IsRandomWeakSolution T Ω D p_ω f u ∧
    ∀ (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (φ : EuclideanSpace ℝ (Fin m) → ℝ),
      IsNonnegScalarTestFunction T Ω ψ → ContinuousOn φ D → (∀ ω ∈ D, 0 ≤ φ ω) →
        IntegrableOn (fun r ↦ (timePartialScalar ψ r.1 * η (u r) +
          inner ℝ (spaceGradScalar ψ r.1) (q (u r))) * φ r.2 * p_ω r.2)
          ((Set.Ioo 0 T ×ˢ Ω) ×ˢ D) volume ∧
        ∫ r in (Set.Ioo 0 T ×ˢ Ω) ×ˢ D, (timePartialScalar ψ r.1 * η (u r) +
          inner ℝ (spaceGradScalar ψ r.1) (q (u r))) * φ r.2 * p_ω r.2 ≤ 0

/-- Simp characterization of `IsRandomWeakEntropySolution`. -/
@[simp] theorem isRandomWeakEntropySolution_iff {d m n : ℕ} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {D : Set (EuclideanSpace ℝ (Fin m))}
    {p_ω : EuclideanSpace ℝ (Fin m) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ}
    {η : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {u : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n)} :
    IsRandomWeakEntropySolution T Ω D p_ω f η q u ↔
      IsRandomWeakSolution T Ω D p_ω f u ∧
        ∀ (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (φ : EuclideanSpace ℝ (Fin m) → ℝ),
          IsNonnegScalarTestFunction T Ω ψ → ContinuousOn φ D → (∀ ω ∈ D, 0 ≤ φ ω) →
            IntegrableOn (fun r ↦ (timePartialScalar ψ r.1 * η (u r) +
              inner ℝ (spaceGradScalar ψ r.1) (q (u r))) * φ r.2 * p_ω r.2)
              ((Set.Ioo 0 T ×ˢ Ω) ×ˢ D) volume ∧
            ∫ r in (Set.Ioo 0 T ×ˢ Ω) ×ˢ D, (timePartialScalar ψ r.1 * η (u r) +
              inner ℝ (spaceGradScalar ψ r.1) (q (u r))) * φ r.2 * p_ω r.2 ≤ 0 := by rfl

/-- Random measure-valued Young-measure solution `𝒱_{t, x, ω} ∈ 𝒫(ℝ^n)` with initial Dirac trace
`𝒱_{0, x, ω} = δ_{u₀(x, ω)}` for a.e. `(x, ω) ∈ Ω × D`, using `inner ℝ` for the vector pairing
`∂_t ψ(t, x) · ∫ u d𝒱_{t,x,ω}`. -/
def IsRandomMeasureValuedSolution {d m n : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (D : Set (EuclideanSpace ℝ (Fin m))) (p_ω : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ν_rand : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) →
      Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsRandomParameterDensity D p_ω ∧ MeasureTheory.IsYoungMeasure ν_rand ∧
    (∀ᵐ xω ∂(volume.restrict (Ω ×ˢ D)), ν_rand ((0, xω.1), xω.2) = Measure.dirac (u₀ xω)) ∧
    (∀ᵐ r ∂(volume.restrict ((Set.Ioo 0 T ×ˢ Ω) ×ˢ D)),
      Integrable (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ν_rand r) ∧
        Integrable f (ν_rand r)) ∧
    ∀ (ψ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
      (φ : EuclideanSpace ℝ (Fin m) → ℝ), IsTestFunction T Ω ψ → ContinuousOn φ D →
        IntegrableOn
          (fun r ↦ (inner ℝ (timePartial ψ r.1) (MeasureTheory.measureBarycenter (ν_rand r)) +
            frobeniusDot (spaceGradMatrix ψ r.1) (∫ ξ, f ξ ∂(ν_rand r))) * φ r.2 * p_ω r.2)
          ((Set.Ioo 0 T ×ˢ Ω) ×ˢ D) volume ∧
        ∫ r in (Set.Ioo 0 T ×ˢ Ω) ×ˢ D,
          (inner ℝ (timePartial ψ r.1) (MeasureTheory.measureBarycenter (ν_rand r)) +
            frobeniusDot (spaceGradMatrix ψ r.1) (∫ ξ, f ξ ∂(ν_rand r))) * φ r.2 * p_ω r.2 = 0

/-- Simp characterization of `IsRandomMeasureValuedSolution`. -/
@[simp] theorem isRandomMeasureValuedSolution_iff {d m n : ℕ} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {D : Set (EuclideanSpace ℝ (Fin m))}
    {p_ω : EuclideanSpace ℝ (Fin m) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ}
    {u₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ν_rand : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) →
      Measure (EuclideanSpace ℝ (Fin n))} :
    IsRandomMeasureValuedSolution T Ω D p_ω f u₀ ν_rand ↔
      IsRandomParameterDensity D p_ω ∧ MeasureTheory.IsYoungMeasure ν_rand ∧
        (∀ᵐ xω ∂(volume.restrict (Ω ×ˢ D)), ν_rand ((0, xω.1), xω.2) = Measure.dirac (u₀ xω)) ∧
        (∀ᵐ r ∂(volume.restrict ((Set.Ioo 0 T ×ˢ Ω) ×ˢ D)),
          Integrable (id : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (ν_rand r) ∧
            Integrable f (ν_rand r)) ∧
        ∀ (ψ : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin n))
          (φ : EuclideanSpace ℝ (Fin m) → ℝ), IsTestFunction T Ω ψ → ContinuousOn φ D →
            IntegrableOn
              (fun r ↦ (inner ℝ (timePartial ψ r.1) (MeasureTheory.measureBarycenter (ν_rand r)) +
                frobeniusDot (spaceGradMatrix ψ r.1) (∫ ξ, f ξ ∂(ν_rand r))) * φ r.2 * p_ω r.2)
              ((Set.Ioo 0 T ×ˢ Ω) ×ˢ D) volume ∧
            ∫ r in (Set.Ioo 0 T ×ˢ Ω) ×ˢ D,
              (inner ℝ (timePartial ψ r.1) (MeasureTheory.measureBarycenter (ν_rand r)) +
                frobeniusDot (spaceGradMatrix ψ r.1) (∫ ξ, f ξ ∂(ν_rand r))) * φ r.2 * p_ω r.2 =
                  0 := by rfl

/-- Random measure-valued entropy solution `𝒱_{t, x, ω} ∈ 𝒫(ℝ^n)` on `(0, T) × Ω × D`. -/
def IsRandomMeasureValuedEntropySolution {d m n : ℕ} (T : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (D : Set (EuclideanSpace ℝ (Fin m))) (p_ω : EuclideanSpace ℝ (Fin m) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ) (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (u₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ν_rand : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) →
      Measure (EuclideanSpace ℝ (Fin n))) : Prop :=
  IsRandomMeasureValuedSolution T Ω D p_ω f u₀ ν_rand ∧
    (∀ᵐ r ∂(volume.restrict ((Set.Ioo 0 T ×ˢ Ω) ×ˢ D)),
      Integrable η (ν_rand r) ∧ Integrable q (ν_rand r)) ∧
    ∀ (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (φ : EuclideanSpace ℝ (Fin m) → ℝ),
      IsNonnegScalarTestFunction T Ω ψ → ContinuousOn φ D → (∀ ω ∈ D, 0 ≤ φ ω) →
        IntegrableOn
          (fun r ↦ (timePartialScalar ψ r.1 * MeasureTheory.youngPairing (ν_rand r) η +
            inner ℝ (spaceGradScalar ψ r.1) (∫ ξ, q ξ ∂(ν_rand r))) * φ r.2 * p_ω r.2)
          ((Set.Ioo 0 T ×ˢ Ω) ×ˢ D) volume ∧
        ∫ r in (Set.Ioo 0 T ×ˢ Ω) ×ˢ D,
          (timePartialScalar ψ r.1 * MeasureTheory.youngPairing (ν_rand r) η +
            inner ℝ (spaceGradScalar ψ r.1) (∫ ξ, q ξ ∂(ν_rand r))) * φ r.2 * p_ω r.2 ≤ 0

/-- Definitional expansion of `IsRandomMeasureValuedEntropySolution`. -/
theorem isRandomMeasureValuedEntropySolution_def {d m n : ℕ} (T : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : Set (EuclideanSpace ℝ (Fin m)))
    (p_ω : EuclideanSpace ℝ (Fin m) → ℝ) (f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ)
    (η : EuclideanSpace ℝ (Fin n) → ℝ) (q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (u₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ν_rand : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) →
      Measure (EuclideanSpace ℝ (Fin n))) :
    IsRandomMeasureValuedEntropySolution T Ω D p_ω f η q u₀ ν_rand =
      (IsRandomMeasureValuedSolution T Ω D p_ω f u₀ ν_rand ∧
        (∀ᵐ r ∂(volume.restrict ((Set.Ioo 0 T ×ˢ Ω) ×ˢ D)),
          Integrable η (ν_rand r) ∧ Integrable q (ν_rand r)) ∧
        ∀ (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (φ : EuclideanSpace ℝ (Fin m) → ℝ),
          IsNonnegScalarTestFunction T Ω ψ → ContinuousOn φ D → (∀ ω ∈ D, 0 ≤ φ ω) →
            IntegrableOn
              (fun r ↦ (timePartialScalar ψ r.1 * MeasureTheory.youngPairing (ν_rand r) η +
                inner ℝ (spaceGradScalar ψ r.1) (∫ ξ, q ξ ∂(ν_rand r))) * φ r.2 * p_ω r.2)
              ((Set.Ioo 0 T ×ˢ Ω) ×ˢ D) volume ∧
            ∫ r in (Set.Ioo 0 T ×ˢ Ω) ×ˢ D,
              (timePartialScalar ψ r.1 * MeasureTheory.youngPairing (ν_rand r) η +
                inner ℝ (spaceGradScalar ψ r.1) (∫ ξ, q ξ ∂(ν_rand r))) * φ r.2 * p_ω r.2 ≤
                  0) := by rfl

/-- Simp characterization of `IsRandomMeasureValuedEntropySolution`. -/
@[simp] theorem isRandomMeasureValuedEntropySolution_iff {d m n : ℕ} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {D : Set (EuclideanSpace ℝ (Fin m))}
    {p_ω : EuclideanSpace ℝ (Fin m) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ}
    {η : EuclideanSpace ℝ (Fin n) → ℝ}
    {q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ν_rand : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) →
      Measure (EuclideanSpace ℝ (Fin n))} :
    IsRandomMeasureValuedEntropySolution T Ω D p_ω f η q u₀ ν_rand ↔
      IsRandomMeasureValuedSolution T Ω D p_ω f u₀ ν_rand ∧
        (∀ᵐ r ∂(volume.restrict ((Set.Ioo 0 T ×ˢ Ω) ×ˢ D)),
          Integrable η (ν_rand r) ∧ Integrable q (ν_rand r)) ∧
        ∀ (ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ) (φ : EuclideanSpace ℝ (Fin m) → ℝ),
          IsNonnegScalarTestFunction T Ω ψ → ContinuousOn φ D → (∀ ω ∈ D, 0 ≤ φ ω) →
            IntegrableOn
              (fun r ↦ (timePartialScalar ψ r.1 * MeasureTheory.youngPairing (ν_rand r) η +
                inner ℝ (spaceGradScalar ψ r.1) (∫ ξ, q ξ ∂(ν_rand r))) * φ r.2 * p_ω r.2)
              ((Set.Ioo 0 T ×ˢ Ω) ×ˢ D) volume ∧
            ∫ r in (Set.Ioo 0 T ×ˢ Ω) ×ˢ D,
              (timePartialScalar ψ r.1 * MeasureTheory.youngPairing (ν_rand r) η +
                inner ℝ (spaceGradScalar ψ r.1) (∫ ξ, q ξ ∂(ν_rand r))) * φ r.2 * p_ω r.2 ≤
                  0 := by rfl

/-- **Random Dirac Recovery Theorem**: for any measurable random state profile `u`,
`r ↦ δ_{u(r)}` satisfies `IsRandomMeasureValuedEntropySolution` if and only if
`u((0, x), ω) = u₀(x, ω)` for a.e. `(x, ω) ∈ Ω × D` and `u` satisfies
`IsRandomWeakEntropySolution`. -/
theorem isRandomMeasureValuedEntropySolution_dirac_iff {d m n : ℕ} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {D : Set (EuclideanSpace ℝ (Fin m))}
    {p_ω : EuclideanSpace ℝ (Fin m) → ℝ} {f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ}
    {η : EuclideanSpace ℝ (Fin n) → ℝ} {q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {u₀ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {u : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (hu : Measurable u) :
    IsRandomMeasureValuedEntropySolution T Ω D p_ω f η q u₀ (fun r ↦ Measure.dirac (u r)) ↔
      (∀ᵐ xω ∂(volume.restrict (Ω ×ˢ D)), u ((0, xω.1), xω.2) = u₀ xω) ∧
        IsRandomWeakEntropySolution T Ω D p_ω f η q u := by
  simp only [isRandomMeasureValuedEntropySolution_iff, isRandomMeasureValuedSolution_iff,
    isRandomWeakEntropySolution_iff, isRandomWeakSolution_iff, MeasureTheory.dirac_eq_dirac_iff,
    MeasureTheory.measureBarycenter_dirac, MeasureTheory.youngPairing_dirac,
    MeasureTheory.integral_dirac]
  refine ⟨fun ⟨⟨hp, _, hinit, _, hpde⟩, _, hent⟩ ↦
      ⟨hinit, ⟨hp, hu.aestronglyMeasurable, hpde⟩, hent⟩,
    fun ⟨hinit, ⟨hp, _, hpde⟩, hent⟩ ↦
      ⟨⟨hp, MeasureTheory.isYoungMeasure_dirac hu, hinit, ?_, hpde⟩, ?_, hent⟩⟩
  · exact .of_forall fun _ ↦
      ⟨MeasureTheory.integrable_dirac (by simp), MeasureTheory.integrable_dirac (by simp)⟩
  · exact .of_forall fun _ ↦
      ⟨MeasureTheory.integrable_dirac (by simp), MeasureTheory.integrable_dirac (by simp)⟩

/-- Joint random-phase density `F(t, x, ω, ξ) = f_cond(t, x, ω, ξ) p(ω)`. -/
def randomJointDensity {d m n : ℕ}
    (f_cond : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) → ℝ)
    (p_ω : EuclideanSpace ℝ (Fin m) → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d))
    (ω : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f_cond (p, ω) ξ * p_ω ω

/-- Definitional formula for `randomJointDensity`. -/
theorem randomJointDensity_def {d m n : ℕ}
    (f_cond : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) → ℝ)
    (p_ω : EuclideanSpace ℝ (Fin m) → ℝ) (p : ℝ × EuclideanSpace ℝ (Fin d))
    (ω : EuclideanSpace ℝ (Fin m)) (ξ : EuclideanSpace ℝ (Fin n)) :
    randomJointDensity f_cond p_ω p ω ξ = f_cond (p, ω) ξ * p_ω ω := by rfl

/-- Joint random-phase normalization predicate: `F ≥ 0` on `D × ℝ^n` and
`∫_D ∫_{ℝ^n} F(t, x, ω, ξ) dξ dω = 1`. -/
def IsRandomJointDensity {d m n : ℕ} (D : Set (EuclideanSpace ℝ (Fin m)))
    (F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  (∀ p, ∀ ω ∈ D, ∀ ξ, 0 ≤ F p ω ξ) ∧
    ∀ p, (∀ ω ∈ D, Integrable (F p ω) volume) ∧
      IntegrableOn (fun ω ↦ ∫ ξ, F p ω ξ) D volume ∧ ∫ ω in D, ∫ ξ, F p ω ξ = 1

/-- Definitional expansion of `IsRandomJointDensity`. -/
theorem isRandomJointDensity_def {d m n : ℕ} (D : Set (EuclideanSpace ℝ (Fin m)))
    (F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) → ℝ) :
    IsRandomJointDensity D F = ((∀ p, ∀ ω ∈ D, ∀ ξ, 0 ≤ F p ω ξ) ∧
      ∀ p, (∀ ω ∈ D, Integrable (F p ω) volume) ∧
        IntegrableOn (fun ω ↦ ∫ ξ, F p ω ξ) D volume ∧ ∫ ω in D, ∫ ξ, F p ω ξ = 1) := by rfl

/-- Simp characterization of `IsRandomJointDensity`. -/
@[simp] theorem isRandomJointDensity_iff {d m n : ℕ} {D : Set (EuclideanSpace ℝ (Fin m))}
    {F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) → ℝ} :
    IsRandomJointDensity D F ↔ (∀ p, ∀ ω ∈ D, ∀ ξ, 0 ≤ F p ω ξ) ∧
      ∀ p, (∀ ω ∈ D, Integrable (F p ω) volume) ∧
        IntegrableOn (fun ω ↦ ∫ ξ, F p ω ξ) D volume ∧ ∫ ω in D, ∫ ξ, F p ω ξ = 1 := by rfl

/-- Any conditional Young density `f_cond` paired with a random-parameter probability density `p_ω`
satisfies the joint normalization `∫_D ∫_{ℝ^n} F(t, x, ω, ξ) dξ dω = 1`. -/
theorem isRandomJointDensity_randomJointDensity {d m n : ℕ}
    {D : Set (EuclideanSpace ℝ (Fin m))} {p_ω : EuclideanSpace ℝ (Fin m) → ℝ}
    {f_cond : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsYoungDensity f_cond) (hp : IsRandomParameterDensity D p_ω) :
    IsRandomJointDensity D (randomJointDensity f_cond p_ω) := by
  refine ⟨fun p ω hω ξ ↦ mul_nonneg (hf.2.1 (p, ω) ξ) (hp.2.1 ω hω), fun p ↦ ?_⟩
  have hinner : (fun ω ↦ ∫ ξ, randomJointDensity f_cond p_ω p ω ξ) = p_ω := by
    ext ω
    simp_rw [randomJointDensity_def]
    rw [integral_mul_const, (hf.2.2 (p, ω)).2, one_mul]
  refine ⟨fun ω _ ↦ (hf.2.2 (p, ω)).1.mul_const (p_ω ω), ?_, ?_⟩
  · rw [hinner]; exact hp.2.2.1
  · rw [hinner]; exact hp.2.2.2

/-- Continuous random density LP normalization and first-moment transport constraints on
`(0, T) × Ω × D`. -/
def IsRandomContinuousDensityLPFeasible {d m n : ℕ} (T : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ)
    (F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsRandomJointDensity D F ∧
    ∀ p ∈ Set.Ioo 0 T ×ˢ Ω, ∀ ω ∈ D,
      (∀ ξ, DifferentiableAt ℝ (fun t ↦ F (t, p.2) ω ξ) p.1 ∧
        DifferentiableAt ℝ (fun x ↦ F (p.1, x) ω ξ) p.2) ∧
      Integrable (fun ξ ↦ timePartialScalar (fun r ↦ F r ω ξ) p • ξ +
        WithLp.toLp 2 (Matrix.mulVec (f ξ) (spaceGradScalar (fun r ↦ F r ω ξ) p).ofLp)) volume ∧
      ∫ ξ, (timePartialScalar (fun r ↦ F r ω ξ) p • ξ +
        WithLp.toLp 2 (Matrix.mulVec (f ξ) (spaceGradScalar (fun r ↦ F r ω ξ) p).ofLp)) = 0

/-- Definitional expansion of `IsRandomContinuousDensityLPFeasible`. -/
theorem isRandomContinuousDensityLPFeasible_def {d m n : ℕ} (T : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : Set (EuclideanSpace ℝ (Fin m)))
    (f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ)
    (F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) → ℝ) :
    IsRandomContinuousDensityLPFeasible T Ω D f F = (IsRandomJointDensity D F ∧
      ∀ p ∈ Set.Ioo 0 T ×ˢ Ω, ∀ ω ∈ D,
        (∀ ξ, DifferentiableAt ℝ (fun t ↦ F (t, p.2) ω ξ) p.1 ∧
          DifferentiableAt ℝ (fun x ↦ F (p.1, x) ω ξ) p.2) ∧
        Integrable (fun ξ ↦ timePartialScalar (fun r ↦ F r ω ξ) p • ξ +
          WithLp.toLp 2 (Matrix.mulVec (f ξ) (spaceGradScalar (fun r ↦ F r ω ξ) p).ofLp)) volume ∧
        ∫ ξ, (timePartialScalar (fun r ↦ F r ω ξ) p • ξ +
          WithLp.toLp 2 (Matrix.mulVec (f ξ) (spaceGradScalar (fun r ↦ F r ω ξ) p).ofLp)) = 0) := by
  rfl

/-- Simp characterization of `IsRandomContinuousDensityLPFeasible`. -/
@[simp] theorem isRandomContinuousDensityLPFeasible_iff {d m n : ℕ} {T : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {D : Set (EuclideanSpace ℝ (Fin m))}
    {f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ}
    {F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) → ℝ} :
    IsRandomContinuousDensityLPFeasible T Ω D f F ↔ IsRandomJointDensity D F ∧
      ∀ p ∈ Set.Ioo 0 T ×ˢ Ω, ∀ ω ∈ D,
        (∀ ξ, DifferentiableAt ℝ (fun t ↦ F (t, p.2) ω ξ) p.1 ∧
          DifferentiableAt ℝ (fun x ↦ F (p.1, x) ω ξ) p.2) ∧
        Integrable (fun ξ ↦ timePartialScalar (fun r ↦ F r ω ξ) p • ξ +
          WithLp.toLp 2 (Matrix.mulVec (f ξ) (spaceGradScalar (fun r ↦ F r ω ξ) p).ofLp)) volume ∧
        ∫ ξ, (timePartialScalar (fun r ↦ F r ω ξ) p • ξ +
          WithLp.toLp 2 (Matrix.mulVec (f ξ) (spaceGradScalar (fun r ↦ F r ω ξ) p).ofLp)) = 0 := by
  rfl

/-- Any space-time-homogeneous conditional probability density `f_cond ((t, x), ω) ξ = g ω ξ`
paired with `IsRandomParameterDensity D p_ω` satisfies `IsRandomContinuousDensityLPFeasible`. -/
theorem isRandomContinuousDensityLPFeasible_stationary {d m n : ℕ} (T : ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d))) {D : Set (EuclideanSpace ℝ (Fin m))}
    {p_ω : EuclideanSpace ℝ (Fin m) → ℝ}
    (f : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin d) ℝ)
    {g : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IsYoungDensity g) (hp : IsRandomParameterDensity D p_ω) :
    IsRandomContinuousDensityLPFeasible T Ω D f
      (randomJointDensity (fun r ξ ↦ g r.2 ξ) p_ω) := by
  have hf_cond : IsYoungDensity
      (fun (r : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m)) ξ ↦ g r.2 ξ) :=
    ⟨hg.1.comp (measurable_snd.comp measurable_fst |>.prodMk measurable_snd),
      fun r ξ ↦ hg.2.1 r.2 ξ, fun r ↦ hg.2.2 r.2⟩
  refine ⟨isRandomJointDensity_randomJointDensity hf_cond hp, fun p _ ω _ ↦ ?_⟩
  have hdt : ∀ ξ, timePartialScalar
      (fun r : ℝ × EuclideanSpace ℝ (Fin d) ↦ g ω ξ * p_ω ω) p = 0 :=
    fun ξ ↦ by simp [timePartialScalar_def]
  have hdx : ∀ ξ, (spaceGradScalar
      (fun r : ℝ × EuclideanSpace ℝ (Fin d) ↦ g ω ξ * p_ω ω) p).ofLp = 0 :=
    fun ξ ↦ by ext i; simp [spaceGradScalar_ofLp]
  refine ⟨fun ξ ↦ ⟨by simp [randomJointDensity_def], by simp [randomJointDensity_def]⟩, ?_⟩
  simp [randomJointDensity_def, hdt, hdx]

/-- Random continuous entropy-maximization LP objective
`∫_Ω ∫_D ∫_{ℝ^n} η(ξ) F(t, x, ω, ξ) dξ dω dx`. -/
noncomputable def randomContinuousEntropyLPObjective {d m n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : Set (EuclideanSpace ℝ (Fin m)))
    (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) : ℝ :=
  ∫ x in Ω, ∫ ω in D, ∫ ξ, η ξ * F (t, x) ω ξ

/-- Definitional formula for `randomContinuousEntropyLPObjective`. -/
theorem randomContinuousEntropyLPObjective_def {d m n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : Set (EuclideanSpace ℝ (Fin m)))
    (η : EuclideanSpace ℝ (Fin n) → ℝ)
    (F : ℝ × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) → ℝ) (t : ℝ) :
    randomContinuousEntropyLPObjective Ω D η F t =
      ∫ x in Ω, ∫ ω in D, ∫ ξ, η ξ * F (t, x) ω ξ := by rfl

/-- For `F = randomJointDensity f_cond p_ω`, the random LP objective equals the `p(ω)`-weighted
expectation over `Ω × D` of the fiberwise Young pairing `⟨𝒱_{t,x,ω}, η⟩`. -/
theorem randomContinuousEntropyLPObjective_randomJointDensity {d m n : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : Set (EuclideanSpace ℝ (Fin m)))
    (η : EuclideanSpace ℝ (Fin n) → ℝ) {p_ω : EuclideanSpace ℝ (Fin m) → ℝ}
    {f_cond : (ℝ × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin m) →
      EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : IsYoungDensity f_cond) (t : ℝ) :
    randomContinuousEntropyLPObjective Ω D η (randomJointDensity f_cond p_ω) t =
      ∫ x in Ω, ∫ ω in D,
        MeasureTheory.youngPairing (densityYoungMeasure f_cond ((t, x), ω)) η * p_ω ω := by
  simp only [randomContinuousEntropyLPObjective_def, randomJointDensity_def, ← mul_assoc,
    integral_mul_const, youngPairing_densityYoungMeasure hf]

end Papers.arxiv_2604_11825
