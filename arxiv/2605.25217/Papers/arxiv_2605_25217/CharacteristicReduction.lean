module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Camil Belhadjoudja, "Backstepping
   Control of First-Order Hyperbolic Equations in Arbitrary Dimensions with Non-Trapping
   Characteristics", arXiv:2605.25217 (v3), https://arxiv.org/abs/2605.25217. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_25217.Characteristics

import PaperLib.Geometry.SmoothBoundary.C1Normals
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Classical Solutions, Characteristic Reduction, and Characteristic Solutions

This module formalizes Sections 2.2 and 3 of Belhadjoudja (`arXiv:2605.25217v3`): the
multidimensional first-order hyperbolic PDE problem with recirculation and downstream arc-length
terms, classical solutions, the characteristic coordinate reduction (Theorem 1), characteristic
solutions (Definition 2), and a witness showing that characteristic solutions strictly extend
classical solutions.

## Main declarations

* `Papers.arxiv_2605_25217.downstreamIntegral`,
  `Papers.arxiv_2605_25217.classicalPdeRhs`,
  `Papers.arxiv_2605_25217.IsClassicalSolution`: multidimensional first-order hyperbolic PDE
  and classical solutions (Section 2.2, Definition 1).
* `Papers.arxiv_2605_25217.charTransformedState`,
  `Papers.arxiv_2605_25217.charRecoveredState`,
  `Papers.arxiv_2605_25217.transformedLambda`,
  `Papers.arxiv_2605_25217.transformedG`,
  `Papers.arxiv_2605_25217.transformedF`,
  `Papers.arxiv_2605_25217.reducedPdeRhs`,
  `Papers.arxiv_2605_25217.SatisfiesReducedSystem`: characteristic state change of variables and
  decoupled continuum of 1D hyperbolic PDEs (Section 3.1, Equations Eq. (14),
  Eqs. (15)–(16)).
* `Papers.arxiv_2605_25217.classical_to_characteristic_reduction`,
  `Papers.arxiv_2605_25217.characteristic_to_classical_reduction`: forward and converse
  directions of Theorem 1.
* `Papers.arxiv_2605_25217.InitialDataRegularAlongCharacteristics`,
  `Papers.arxiv_2605_25217.IsCharacteristicSolution`,
  `Papers.arxiv_2605_25217.isCharacteristicSolution_of_isClassicalSolution`,
  `Papers.arxiv_2605_25217.isClassicalSolution_of_isCharacteristicSolution`,
  `Papers.arxiv_2605_25217.exists_nonclassical_characteristicSolution`: characteristic solutions
  (Definition 2), equivalence with classical solutions under $C^1(\Omega \times (0,
  \infty))$ regularity, and an explicit non-classical characteristic solution witness.

## Source correspondence

* `Paper_1.tex` (`arXiv:2605.25217v3`):
  - Section 2.2, Equations Eqs. (6)–(10) (lines 318–355):
    `downstreamIntegral`, `classicalPdeRhs`.
  - Section 3, Definition 1 (lines 369–378): `IsClassicalSolution`,
    `IsClassicalSolution.continuousOn_initial`.
  - Section 3.1, Equation Eq. (14) and Theorem 1 (lines 427–593):
    `charTransformedState`, `charRecoveredState`, `transformedLambda`, `transformedG`,
    `transformedF`, `reducedPdeRhs`, `SatisfiesReducedSystem`,
    `classical_to_characteristic_reduction`, `characteristic_to_classical_reduction`.
  - Section 3.2, Definition 2 and Remark (lines 610–625):
    `InitialDataRegularAlongCharacteristics`, `IsCharacteristicSolution`,
    `isCharacteristicSolution_of_isClassicalSolution`,
    `isClassicalSolution_of_isCharacteristicSolution`,
    `exists_nonclassical_characteristicSolution`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace NNReal Real

namespace Papers.arxiv_2605_25217

/-! ### Classical Hyperbolic PDE Problem (Section 2.2 & Definition 1') -/

section ClassicalPDE

variable {n : ℕ}

/-- The downstream arc-length integral $\int_{D(x)} f(x, y) v(y, t) \, d\ell(y) =
\int_{\tau^-(x)}^0 f(x, \phi(s; x)) v(\phi(s; x), t) |a(\phi(s; x))| \, ds$ along the
downstream characteristic segment $D(x)$. -/
@[nolint defsWithUnderscore]
def downstreamIntegral (D : NonTrappingDomain n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  ∫ s in (exitTime D.Ω D.a x)..0,
    f x (charFlow D.a s x) * v (charFlow D.a s x) t * ‖D.a (charFlow D.a s x)‖

/-- Definitional unfolding of `downstreamIntegral`. -/
theorem downstreamIntegral_def (D : NonTrappingDomain n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    downstreamIntegral D f v x t =
      ∫ s in (exitTime D.Ω D.a x)..0,
        f x (charFlow D.a s x) * v (charFlow D.a s x) t * ‖D.a (charFlow D.a s x)‖ := by
  rw [downstreamIntegral]

/-- The right-hand side $a(x) \cdot \nabla_x v(x, t) + \lambda(x) v(x, t) + g(x) v(\rho(x), t)
+ \int_{D(x)} f(x, y) v(y, t) \, d\ell(y)$ of the multidimensional hyperbolic PDE. -/
@[nolint defsWithUnderscore]
def classicalPdeRhs (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  inner ℝ (D.a x) (gradient (fun y ↦ v y t) x) +
    lam x * v x t +
    g x * v (recirculationPoint D.Ω D.a x) t +
    downstreamIntegral D f v x t

/-- Definitional unfolding of `classicalPdeRhs`. -/
theorem classicalPdeRhs_def (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    classicalPdeRhs D lam g f v x t =
      inner ℝ (D.a x) (gradient (fun y ↦ v y t) x) +
        lam x * v x t +
        g x * v (recirculationPoint D.Ω D.a x) t +
        downstreamIntegral D f v x t := by
  rw [classicalPdeRhs]

/-- A **classical solution** (Definition 1) to the multidimensional
first-order hyperbolic boundary-value problem starting from $v_o$:
$v \in C((\bar{\Omega} \setminus \Gamma^o) \times [0, +\infty)) \cap
C^1(\Omega \times (0, +\infty))$ solving the PDE on $\Omega \times (0, +\infty)$, the inflow
boundary condition $v(z, t) = U(v(\cdot, t), z)$ on $\Gamma^+ \times [0, +\infty)$, and the
initial condition $v(x, 0) = v_o(x)$ on $\bar{\Omega} \setminus \Gamma^o$. -/
structure IsClassicalSolution (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (v₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop where
  /-- Continuity of $v$ on $(\bar{\Omega} \setminus \Gamma^o) \times [0, +\infty)$. -/
  continuousOn_state :
    ContinuousOn (Function.uncurry v)
      ((closure D.Ω \ tangentialBoundary D.Ω D.a) ×ˢ Set.Ici (0 : ℝ))
  /-- Continuous differentiability of $v$ on $\Omega \times (0, +\infty)$. -/
  contDiffOn_state :
    ContDiffOn ℝ 1 (Function.uncurry v) (D.Ω ×ˢ Set.Ioi (0 : ℝ))
  /-- Pointwise satisfaction of the multidimensional hyperbolic PDE on
  $\Omega \times (0, +\infty)$. -/
  pde :
    ∀ x ∈ D.Ω, ∀ t ∈ Set.Ioi (0 : ℝ),
      deriv (fun s ↦ v x s) t = classicalPdeRhs D lam g f v x t
  /-- Inflow boundary condition $v(z, t) = U(v(\cdot, t), z)$ on $\Gamma^+ \times [0, +\infty)$. -/
  bc :
    ∀ z ∈ inflowBoundary D.Ω D.a, ∀ t ∈ Set.Ici (0 : ℝ),
      v z t = U (fun y ↦ v y t) z
  /-- Initial condition $v(x, 0) = v_o(x)$ on $\bar{\Omega} \setminus \Gamma^o$. -/
  ic :
    ∀ x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a,
      v x 0 = v₀ x

/-- Every classical solution has continuous initial datum $v_o$ on
$\bar{\Omega} \setminus \Gamma^o$. -/
theorem IsClassicalSolution.continuousOn_initial {D : NonTrappingDomain n}
    {lam g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ}
    {v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hv : IsClassicalSolution D lam g f U v₀ v) :
    ContinuousOn v₀ (closure D.Ω \ tangentialBoundary D.Ω D.a) := by
  have h0 : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ v x 0)
      (closure D.Ω \ tangentialBoundary D.Ω D.a) :=
    hv.continuousOn_state.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun _ hx ↦ ⟨hx, Set.mem_Ici.mpr le_rfl⟩)
  exact h0.congr fun x hx ↦ (hv.ic x hx).symm

end ClassicalPDE

/-! ### Characteristic State Transformation and Reduced 1D System (Section 3.1) -/

section ReducedSystem

variable {n : ℕ}

/-- The **transformed state** $u(\sigma, \rho, t) = v(\Psi^{-1}(\sigma, \rho), t) =
v(\phi(\sigma; \rho), t)$ along characteristic coordinates $(\sigma, \rho)$ (Eq. (14)). -/
@[nolint defsWithUnderscore]
def charTransformedState (D : NonTrappingDomain n)
    (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (σ : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  v (charFlow D.a σ ρ) t

/-- Definitional unfolding of `charTransformedState`. -/
theorem charTransformedState_def (D : NonTrappingDomain n)
    (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (σ : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    charTransformedState D v σ ρ t = v (charFlow D.a σ ρ) t := by
  rw [charTransformedState]

/-- Recovery $v = u \circ \Psi$ of a physical state on $\bar{\Omega} \setminus \Gamma^o$ from
characteristic coordinates: $v(x, t) = u(\sigma(x), \rho(x), t)$ for
$x \in \bar{\Omega} \setminus \Gamma^o$, and `0` otherwise. -/
@[nolint defsWithUnderscore]
def charRecoveredState (D : NonTrappingDomain n)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ := by
  classical
  exact if x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a then
    u (timeToExit D.Ω D.a x) (recirculationPoint D.Ω D.a x) t
  else 0

/-- Definitional unfolding of `charRecoveredState`. -/
theorem charRecoveredState_def (D : NonTrappingDomain n)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    charRecoveredState D u x t = by
      classical
      exact if x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a then
        u (timeToExit D.Ω D.a x) (recirculationPoint D.Ω D.a x) t
      else 0 := by
  rw [charRecoveredState]

/-- On $\bar{\Omega} \setminus \Gamma^o$, `charRecoveredState` evaluates $u(\sigma(x), \rho(x), t)$.
-/
@[simp]
theorem charRecoveredState_of_mem (D : NonTrappingDomain n)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a) (t : ℝ) :
    charRecoveredState D u x t = u (timeToExit D.Ω D.a x) (recirculationPoint D.Ω D.a x) t := by
  classical
  rw [charRecoveredState_def, ite_eq_left hx]

/-- Recovering a state from its characteristic transform returns the original state on
$\bar{\Omega} \setminus \Gamma^o$. -/
theorem charRecoveredState_charTransformedState (D : NonTrappingDomain n)
    (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a) (t : ℝ) :
    charRecoveredState D (charTransformedState D v) x t = v x t := by
  rw [charRecoveredState_of_mem D _ hx, charTransformedState_def,
    charFlow_timeToExit_recirculationPoint D x]

/-- Evaluating the characteristic transform of a recovered state at
$(\sigma, \rho) \in \hat{\Omega}$ returns $u(\sigma, \rho, t)$. -/
@[simp]
theorem charTransformedState_charRecoveredState (D : NonTrappingDomain n)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    {ρ : EuclideanSpace ℝ (Fin n)} (hρ : ρ ∈ outflowBoundary D.Ω D.a)
    {σ : ℝ} (hσ : σ ∈ Set.Icc 0 (transitTime D.Ω D.a ρ)) (t : ℝ) :
    charTransformedState D (charRecoveredState D u) σ ρ t = u σ ρ t := by
  have hρ' : ρ ∈ closure D.Ω \ tangentialBoundary D.Ω D.a :=
    ⟨frontier_subset_closure (mem_outflowBoundary_iff.mp hρ).1,
      Set.disjoint_left.mp (outflowBoundary_disjoint_tangentialBoundary D.Ω D.a) hρ⟩
  have hσ' : σ ∈ Set.Icc (exitTime D.Ω D.a ρ) (entryTime D.Ω D.a ρ) := by
    rwa [exitTime_eq_zero_of_mem_outflowBoundary D hρ,
      ← transitTime_eq_entryTime_of_mem_outflowBoundary D hρ]
  have hx : charFlow D.a σ ρ ∈ closure D.Ω \ tangentialBoundary D.Ω D.a :=
    charFlow_mem_closure_sub_tangential D hρ' hσ'
  rw [charTransformedState_def, charRecoveredState_of_mem D u hx,
    timeToExit_charFlow D hρ hσ, recirculationPoint_charFlow D hρ hσ]

/-- Transformed reaction coefficient $\hat{\lambda}(\sigma, \rho) = \lambda(\phi(\sigma; \rho))$. -/
@[nolint defsWithUnderscore]
def transformedLambda (D : NonTrappingDomain n)
    (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  lam (charFlow D.a σ ρ)

/-- Definitional unfolding of `transformedLambda`. -/
theorem transformedLambda_def (D : NonTrappingDomain n)
    (lam : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) :
    transformedLambda D lam σ ρ = lam (charFlow D.a σ ρ) := by
  rw [transformedLambda]

/-- Transformed recirculation coefficient $\hat{g}(\sigma, \rho) = g(\phi(\sigma; \rho))$. -/
@[nolint defsWithUnderscore]
def transformedG (D : NonTrappingDomain n)
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  g (charFlow D.a σ ρ)

/-- Definitional unfolding of `transformedG`. -/
theorem transformedG_def (D : NonTrappingDomain n)
    (g : EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) :
    transformedG D g σ ρ = g (charFlow D.a σ ρ) := by
  rw [transformedG]

/-- Transformed nonlocal kernel $\hat{f}(\sigma, \rho, \sigma') =
f(\phi(\sigma; \rho), \phi(\sigma'; \rho)) |a(\phi(\sigma'; \rho))|$. -/
@[nolint defsWithUnderscore]
def transformedF (D : NonTrappingDomain n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) (σ' : ℝ) : ℝ :=
  f (charFlow D.a σ ρ) (charFlow D.a σ' ρ) * ‖D.a (charFlow D.a σ' ρ)‖

/-- Definitional unfolding of `transformedF`. -/
theorem transformedF_def (D : NonTrappingDomain n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (σ : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) (σ' : ℝ) :
    transformedF D f σ ρ σ' =
      f (charFlow D.a σ ρ) (charFlow D.a σ' ρ) * ‖D.a (charFlow D.a σ' ρ)‖ := by
  rw [transformedF]

/-- Under Assumption 4, the transformed coefficients $\hat{\lambda}(\cdot, \rho)$,
$\hat{g}(\cdot, \rho)$, and $\hat{f}(\cdot, \rho, \cdot)$ are continuous on $[0, T(\rho)]$ and
$[0, T(\rho)]^2$, respectively, for every $\rho \in \Gamma^-$. -/
theorem continuousOn_transformedCoeffs {D : NonTrappingDomain n}
    {lam g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hcoeff : ContinuityAlongCharacteristics D lam g f)
    {ρ : EuclideanSpace ℝ (Fin n)} (hρ : ρ ∈ outflowBoundary D.Ω D.a) :
    ContinuousOn (fun σ ↦ transformedLambda D lam σ ρ)
      (Set.Icc 0 (transitTime D.Ω D.a ρ)) ∧
    ContinuousOn (fun σ ↦ transformedG D g σ ρ)
      (Set.Icc 0 (transitTime D.Ω D.a ρ)) ∧
    ContinuousOn (fun p : ℝ × ℝ ↦ transformedF D f p.1 ρ p.2)
      (Set.Icc 0 (transitTime D.Ω D.a ρ) ×ˢ Set.Icc 0 (transitTime D.Ω D.a ρ)) := by
  rw [continuityAlongCharacteristics_def] at hcoeff
  obtain ⟨hlam, hg, hf⟩ := hcoeff ρ hρ
  rw [← transitTime_eq_entryTime_of_mem_outflowBoundary D hρ] at hlam hg hf
  refine ⟨?_, ?_, ?_⟩
  · simpa only [transformedLambda_def] using hlam
  · simpa only [transformedG_def] using hg
  · have hspeed : Continuous (fun s : ℝ ↦ ‖D.a (charFlow D.a s ρ)‖) := by
      simp only [charFlow_def]
      exact (D.ha.continuous.comp (ODE.continuous_odeFlow_fst D.ha ρ)).norm
    simp only [transformedF_def]
    exact hf.mul (hspeed.comp continuous_snd).continuousOn

/-- The right-hand side $\partial_\sigma u(\sigma, \rho, t) + \hat{\lambda}(\sigma, \rho)
u(\sigma, \rho, t) + \hat{g}(\sigma, \rho) u(0, \rho, t) + \int_0^\sigma \hat{f}(\sigma, \rho,
\sigma') u(\sigma', \rho, t) \, d\sigma'$ of the reduced 1D hyperbolic PDE Eq. (15). -/
@[nolint defsWithUnderscore]
def reducedPdeRhs (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (σ : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) (t : ℝ) : ℝ :=
  deriv (fun s ↦ u s ρ t) σ +
    transformedLambda D lam σ ρ * u σ ρ t +
    transformedG D g σ ρ * u 0 ρ t +
    ∫ σ' in (0 : ℝ)..σ, transformedF D f σ ρ σ' * u σ' ρ t

/-- Definitional unfolding of `reducedPdeRhs`. -/
theorem reducedPdeRhs_def (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (σ : ℝ) (ρ : EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    reducedPdeRhs D lam g f u σ ρ t =
      deriv (fun s ↦ u s ρ t) σ +
        transformedLambda D lam σ ρ * u σ ρ t +
        transformedG D g σ ρ * u 0 ρ t +
        ∫ σ' in (0 : ℝ)..σ, transformedF D f σ ρ σ' * u σ' ρ t := by
  show reducedPdeRhs D lam g f u σ ρ t = _
  rw [reducedPdeRhs]

/-- Satisfaction of the continuum of reduced 1D hyperbolic boundary-value problems
Eqs. (15)–(16) along every characteristic leaf $\rho \in \Gamma^-$. -/
structure SatisfiesReducedSystem (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (v₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop where
  /-- Leafwise continuity of $(\sigma, t) \mapsto u(\sigma, \rho, t)$ on
  $[0, T(\rho)] \times [0, +\infty)$. -/
  continuousOn_leaf :
    ∀ ρ ∈ outflowBoundary D.Ω D.a,
      ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 ρ p.2)
        (Set.Icc 0 (transitTime D.Ω D.a ρ) ×ˢ Set.Ici (0 : ℝ))
  /-- Leafwise $C^1$ regularity of $(\sigma, t) \mapsto u(\sigma, \rho, t)$ on
  $(0, T(\rho)) \times (0, +\infty)$. -/
  contDiffOn_leaf :
    ∀ ρ ∈ outflowBoundary D.Ω D.a,
      ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ u p.1 ρ p.2)
        (Set.Ioo 0 (transitTime D.Ω D.a ρ) ×ˢ Set.Ioi (0 : ℝ))
  /-- Reduced 1D hyperbolic PDE Eq. (15) on $(0, T(\rho)) \times (0, +\infty)$. -/
  pde :
    ∀ ρ ∈ outflowBoundary D.Ω D.a,
      ∀ σ ∈ Set.Ioo 0 (transitTime D.Ω D.a ρ), ∀ t ∈ Set.Ioi (0 : ℝ),
        deriv (fun τ ↦ u σ ρ τ) t = reducedPdeRhs D lam g f u σ ρ t
  /-- Reduced inflow boundary condition Eq. (16) at $\sigma = T(\rho)$. -/
  bc :
    ∀ ρ ∈ outflowBoundary D.Ω D.a, ∀ t ∈ Set.Ici (0 : ℝ),
      u (transitTime D.Ω D.a ρ) ρ t =
        U (fun y ↦ charRecoveredState D u y t) (charFlow D.a (transitTime D.Ω D.a ρ) ρ)
  /-- Initial condition $u(\sigma, \rho, 0) = v_o(\phi(\sigma; \rho))$ on $\hat{\Omega}$. -/
  ic :
    ∀ ρ ∈ outflowBoundary D.Ω D.a, ∀ σ ∈ Set.Icc 0 (transitTime D.Ω D.a ρ),
      u σ ρ 0 = v₀ (charFlow D.a σ ρ)

end ReducedSystem

/-! ### Calculus Along Characteristics and Theorem 1 -/

section Theorem1

variable {n : ℕ}

/-- Every trajectory $s \mapsto \phi(s; x)$ of a globally Lipschitz vector field $a$ is of class
$C^1$ on $\mathbb{R}$. -/
private lemma contDiff_charFlow_fst (D : NonTrappingDomain n) (x : EuclideanSpace ℝ (Fin n)) :
    ContDiff ℝ 1 (fun s : ℝ ↦ charFlow D.a s x) := by
  simp only [charFlow_def]
  rw [contDiff_one_iff_deriv]
  refine ⟨fun s ↦ ODE.differentiableAt_odeFlow_fst D.ha x s, ?_⟩
  have hderiv : deriv (fun s : ℝ ↦ ODE.odeFlow D.a s x) =
      fun s : ℝ ↦ D.a (ODE.odeFlow D.a s x) := by
    funext s
    exact (ODE.hasDerivAt_odeFlow D.ha x s).deriv
  rw [hderiv]
  exact D.ha.continuous.comp (ODE.continuous_odeFlow_fst D.ha x)

/-- At any interior point $(x, t) \in \Omega \times (0, +\infty)$ where $v$ is $C^1$, the partial
time derivative $\partial_t v(x, t)$ equals the Fréchet derivative $Dv(x, t)(0, 1)$. -/
private lemma deriv_time_eq_fderiv {D : NonTrappingDomain n}
    {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 (Function.uncurry v) (D.Ω ×ˢ Set.Ioi (0 : ℝ)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D.Ω) {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    deriv (fun s ↦ v x s) t =
      fderiv ℝ (Function.uncurry v) (x, t) ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) := by
  have hopen : IsOpen (D.Ω ×ˢ Set.Ioi (0 : ℝ)) := D.hΩ.isOpen.prod isOpen_Ioi
  have hdiff : DifferentiableAt ℝ (Function.uncurry v) (x, t) :=
    (hv.contDiffAt (hopen.mem_nhds ⟨hx, ht⟩)).differentiableAt one_ne_zero
  have hline : HasDerivAt (fun s : ℝ ↦ (x, s)) ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ)) t :=
    (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
  have hcomp : HasDerivAt (fun s ↦ v x s)
      (fderiv ℝ (Function.uncurry v) (x, t) ((0 : EuclideanSpace ℝ (Fin n)), (1 : ℝ))) t := by
    simpa only [Function.comp_def, Function.uncurry, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hdiff.hasFDerivAt.comp t hline.hasFDerivAt).hasDerivAt
  exact hcomp.deriv

/-- At any interior point $(x, t) \in \Omega \times (0, +\infty)$ where $v$ is $C^1$, the
directional derivative $a(x) \cdot \nabla_x v(x, t)$ equals $Dv(x, t)(a(x), 0)$. -/
private lemma inner_a_gradient_eq_fderiv {D : NonTrappingDomain n}
    {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 (Function.uncurry v) (D.Ω ×ˢ Set.Ioi (0 : ℝ)))
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ D.Ω) {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    inner ℝ (D.a x) (gradient (fun y ↦ v y t) x) =
      fderiv ℝ (Function.uncurry v) (x, t) (D.a x, (0 : ℝ)) := by
  have hopen : IsOpen (D.Ω ×ˢ Set.Ioi (0 : ℝ)) := D.hΩ.isOpen.prod isOpen_Ioi
  have hdiff : DifferentiableAt ℝ (Function.uncurry v) (x, t) :=
    (hv.contDiffAt (hopen.mem_nhds ⟨hx, ht⟩)).differentiableAt one_ne_zero
  let inl : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) × ℝ :=
    ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin n)) ℝ
  have hx_fderiv : HasFDerivAt (fun y ↦ v y t)
      ((fderiv ℝ (Function.uncurry v) (x, t)).comp inl) x := by
    have hinl : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y, t)) inl x :=
      (hasFDerivAt_id x).prodMk (hasFDerivAt_const t x)
    exact hdiff.hasFDerivAt.comp x hinl
  have hgrad : HasGradientAt (fun y ↦ v y t) (gradient (fun y ↦ v y t) x) x :=
    hx_fderiv.differentiableAt.hasGradientAt
  have hfd_eq : fderiv ℝ (fun y ↦ v y t) x =
      (fderiv ℝ (Function.uncurry v) (x, t)).comp inl := hx_fderiv.fderiv
  have hgrad_fd := hasGradientAt_iff_hasFDerivAt.mp hgrad
  have happly := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ ↦ L (D.a x))
    (hgrad_fd.fderiv.symm.trans hfd_eq)
  simpa [InnerProductSpace.toDual_apply_apply, real_inner_comm, inl] using happly

/-- Along any interior characteristic point $\phi(\sigma; \rho) \in \Omega$ with $t > 0$,
$\partial_\sigma (v(\phi(\sigma; \rho), t)) = a(\phi(\sigma; \rho)) \cdot
\nabla_x v(\phi(\sigma; \rho), t)$. -/
private lemma deriv_along_charFlow {D : NonTrappingDomain n}
    {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hv : ContDiffOn ℝ 1 (Function.uncurry v) (D.Ω ×ˢ Set.Ioi (0 : ℝ)))
    {ρ : EuclideanSpace ℝ (Fin n)} (hρ : ρ ∈ outflowBoundary D.Ω D.a)
    {σ : ℝ} (hσ : σ ∈ Set.Ioo 0 (transitTime D.Ω D.a ρ))
    {t : ℝ} (ht : t ∈ Set.Ioi (0 : ℝ)) :
    deriv (fun s ↦ v (charFlow D.a s ρ) t) σ =
      inner ℝ (D.a (charFlow D.a σ ρ)) (gradient (fun y ↦ v y t) (charFlow D.a σ ρ)) := by
  have hρ' : ρ ∈ closure D.Ω \ tangentialBoundary D.Ω D.a :=
    ⟨frontier_subset_closure (mem_outflowBoundary_iff.mp hρ).1,
      Set.disjoint_left.mp (outflowBoundary_disjoint_tangentialBoundary D.Ω D.a) hρ⟩
  have hσ' : σ ∈ Set.Ioo (exitTime D.Ω D.a ρ) (entryTime D.Ω D.a ρ) := by
    rwa [exitTime_eq_zero_of_mem_outflowBoundary D hρ,
      ← transitTime_eq_entryTime_of_mem_outflowBoundary D hρ]
  have hx : charFlow D.a σ ρ ∈ D.Ω := charFlow_mem_domain_of_mem_Ioo D hρ' hσ'
  have hopen : IsOpen (D.Ω ×ˢ Set.Ioi (0 : ℝ)) := D.hΩ.isOpen.prod isOpen_Ioi
  have hdiff : DifferentiableAt ℝ (Function.uncurry v) (charFlow D.a σ ρ, t) :=
    (hv.contDiffAt (hopen.mem_nhds ⟨hx, ht⟩)).differentiableAt one_ne_zero
  have hflow_d : HasDerivAt (fun s : ℝ ↦ charFlow D.a s ρ) (D.a (charFlow D.a σ ρ)) σ := by
    simpa only [charFlow_def] using ODE.hasDerivAt_odeFlow D.ha ρ σ
  have hcurve : HasDerivAt (fun s : ℝ ↦ (charFlow D.a s ρ, t))
      (D.a (charFlow D.a σ ρ), (0 : ℝ)) σ :=
    hflow_d.prodMk (hasDerivAt_const σ t)
  have hcomp : HasDerivAt (fun s ↦ v (charFlow D.a s ρ) t)
      (fderiv ℝ (Function.uncurry v) (charFlow D.a σ ρ, t)
        (D.a (charFlow D.a σ ρ), (0 : ℝ))) σ := by
    simpa only [Function.comp_def, Function.uncurry, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
      (hdiff.hasFDerivAt.comp σ hcurve.hasFDerivAt).hasDerivAt
  rw [hcomp.deriv, inner_a_gradient_eq_fderiv hv hx ht]

/-- Change of variables $\sigma' = s + \sigma$ transforming the downstream arc-length integral at
$x = \phi(\sigma; \rho)$ into the Volterra integral $\int_0^\sigma \hat{f}(\sigma, \rho, \sigma')
v(\phi(\sigma'; \rho), t) \, d\sigma'$. -/
private lemma downstreamIntegral_charFlow (D : NonTrappingDomain n)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    {ρ : EuclideanSpace ℝ (Fin n)} (hρ : ρ ∈ outflowBoundary D.Ω D.a)
    {σ : ℝ} (hσ : σ ∈ Set.Icc 0 (transitTime D.Ω D.a ρ)) (t : ℝ) :
    downstreamIntegral D f v (charFlow D.a σ ρ) t =
      ∫ σ' in (0 : ℝ)..σ, transformedF D f σ ρ σ' * v (charFlow D.a σ' ρ) t := by
  rw [downstreamIntegral_def, exitTime_charFlow_of_mem_outflowBoundary D hρ hσ]
  have hsemigroup :
      (fun s : ℝ ↦
        f (charFlow D.a σ ρ) (charFlow D.a s (charFlow D.a σ ρ)) *
          v (charFlow D.a s (charFlow D.a σ ρ)) t *
          ‖D.a (charFlow D.a s (charFlow D.a σ ρ))‖) =
      fun s : ℝ ↦
        transformedF D f σ ρ (s + σ) * v (charFlow D.a (s + σ) ρ) t := by
    ext s
    simp only [charFlow_def, ← ODE.odeFlow_add D.ha s σ ρ, transformedF_def]
    ring
  rw [hsemigroup, intervalIntegral.integral_comp_add_right
    (fun σ' : ℝ ↦ transformedF D f σ ρ σ' * v (charFlow D.a σ' ρ) t) σ]
  simp

/-- **Theorem 1 (Forward direction, Section 3.1)**: if $v$ is a classical solution to
Eqs. (6)–(10) starting from $v_o$, and the feedback law $U$ depends only on values
of the state on $\bar{\Omega} \setminus \Gamma^o$, then $u(\sigma, \rho, t) =
v(\phi(\sigma; \rho), t)$ solves the continuum of reduced 1D hyperbolic PDEs
Eqs. (15)–(16) starting from $v_o(\phi(\sigma; \rho))$. -/
theorem classical_to_characteristic_reduction {D : NonTrappingDomain n}
    {lam g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ}
    {v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hv : IsClassicalSolution D lam g f U v₀ v)
    (hU : ∀ v₁ v₂ z,
      (∀ y ∈ closure D.Ω \ tangentialBoundary D.Ω D.a, v₁ y = v₂ y) →
      z ∈ inflowBoundary D.Ω D.a → U v₁ z = U v₂ z) :
    SatisfiesReducedSystem D lam g f U v₀ (charTransformedState D v) where
  continuousOn_leaf ρ hρ := by
    have hρ' : ρ ∈ closure D.Ω \ tangentialBoundary D.Ω D.a :=
      ⟨frontier_subset_closure (mem_outflowBoundary_iff.mp hρ).1,
        Set.disjoint_left.mp (outflowBoundary_disjoint_tangentialBoundary D.Ω D.a) hρ⟩
    have hflow_cont : Continuous (fun s : ℝ ↦ charFlow D.a s ρ) := by
      simpa only [charFlow_def] using ODE.continuous_odeFlow_fst D.ha ρ
    have hmap : Continuous (fun p : ℝ × ℝ ↦ (charFlow D.a p.1 ρ, p.2)) :=
      (hflow_cont.comp continuous_fst).prodMk continuous_snd
    have hmapsTo : Set.MapsTo (fun p : ℝ × ℝ ↦ (charFlow D.a p.1 ρ, p.2))
        (Set.Icc 0 (transitTime D.Ω D.a ρ) ×ˢ Set.Ici (0 : ℝ))
        ((closure D.Ω \ tangentialBoundary D.Ω D.a) ×ˢ Set.Ici (0 : ℝ)) := by
      rintro ⟨σ, t⟩ ⟨hσ, ht⟩
      have hσ' : σ ∈ Set.Icc (exitTime D.Ω D.a ρ) (entryTime D.Ω D.a ρ) := by
        rwa [exitTime_eq_zero_of_mem_outflowBoundary D hρ,
          ← transitTime_eq_entryTime_of_mem_outflowBoundary D hρ]
      exact ⟨charFlow_mem_closure_sub_tangential D hρ' hσ', ht⟩
    have hcomp := hv.continuousOn_state.comp hmap.continuousOn hmapsTo
    simpa only [charTransformedState_def, Function.comp_def, Function.uncurry] using hcomp
  contDiffOn_leaf ρ hρ := by
    have hρ' : ρ ∈ closure D.Ω \ tangentialBoundary D.Ω D.a :=
      ⟨frontier_subset_closure (mem_outflowBoundary_iff.mp hρ).1,
        Set.disjoint_left.mp (outflowBoundary_disjoint_tangentialBoundary D.Ω D.a) hρ⟩
    have hmap_cd : ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (charFlow D.a p.1 ρ, p.2)) :=
      ((contDiff_charFlow_fst D ρ).comp contDiff_fst).prodMk contDiff_snd
    have hmapsTo : Set.MapsTo (fun p : ℝ × ℝ ↦ (charFlow D.a p.1 ρ, p.2))
        (Set.Ioo 0 (transitTime D.Ω D.a ρ) ×ˢ Set.Ioi (0 : ℝ))
        (D.Ω ×ˢ Set.Ioi (0 : ℝ)) := by
      rintro ⟨σ, t⟩ ⟨hσ, ht⟩
      have hσ' : σ ∈ Set.Ioo (exitTime D.Ω D.a ρ) (entryTime D.Ω D.a ρ) := by
        rwa [exitTime_eq_zero_of_mem_outflowBoundary D hρ,
          ← transitTime_eq_entryTime_of_mem_outflowBoundary D hρ]
      exact ⟨charFlow_mem_domain_of_mem_Ioo D hρ' hσ', ht⟩
    have hcomp := hv.contDiffOn_state.comp hmap_cd.contDiffOn hmapsTo
    simpa only [charTransformedState_def, Function.comp_def, Function.uncurry] using hcomp
  pde ρ hρ σ hσ t ht := by
    have hρ' : ρ ∈ closure D.Ω \ tangentialBoundary D.Ω D.a :=
      ⟨frontier_subset_closure (mem_outflowBoundary_iff.mp hρ).1,
        Set.disjoint_left.mp (outflowBoundary_disjoint_tangentialBoundary D.Ω D.a) hρ⟩
    have hσ_Ioo : σ ∈ Set.Ioo (exitTime D.Ω D.a ρ) (entryTime D.Ω D.a ρ) := by
      rwa [exitTime_eq_zero_of_mem_outflowBoundary D hρ,
        ← transitTime_eq_entryTime_of_mem_outflowBoundary D hρ]
    have hx : charFlow D.a σ ρ ∈ D.Ω := charFlow_mem_domain_of_mem_Ioo D hρ' hσ_Ioo
    have hσ_Icc : σ ∈ Set.Icc 0 (transitTime D.Ω D.a ρ) := Set.Ioo_subset_Icc_self hσ
    simp only [charTransformedState_def, reducedPdeRhs_def, transformedLambda_def,
      transformedG_def, transformedF_def]
    rw [hv.pde (charFlow D.a σ ρ) hx t ht, classicalPdeRhs_def,
      ← deriv_along_charFlow hv.contDiffOn_state hρ hσ ht,
      recirculationPoint_charFlow D hρ hσ_Icc, charFlow_zero,
      downstreamIntegral_charFlow D f v hρ hσ_Icc t]
    simp only [transformedF_def]
  bc ρ hρ t ht := by
    have hz : charFlow D.a (transitTime D.Ω D.a ρ) ρ ∈ inflowBoundary D.Ω D.a := by
      rw [transitTime_eq_entryTime_of_mem_outflowBoundary D hρ]
      have hρ' : ρ ∈ closure D.Ω \ tangentialBoundary D.Ω D.a :=
        ⟨frontier_subset_closure (mem_outflowBoundary_iff.mp hρ).1,
          Set.disjoint_left.mp (outflowBoundary_disjoint_tangentialBoundary D.Ω D.a) hρ⟩
      exact charFlow_entryTime_mem_inflowBoundary D hρ'
    rw [charTransformedState_def, hv.bc _ hz t ht]
    exact hU (fun y ↦ v y t) (fun y ↦ charRecoveredState D (charTransformedState D v) y t) _
      (fun y hy ↦ (charRecoveredState_charTransformedState D v hy t).symm) hz
  ic ρ hρ σ hσ := by
    have hρ' : ρ ∈ closure D.Ω \ tangentialBoundary D.Ω D.a :=
      ⟨frontier_subset_closure (mem_outflowBoundary_iff.mp hρ).1,
        Set.disjoint_left.mp (outflowBoundary_disjoint_tangentialBoundary D.Ω D.a) hρ⟩
    have hσ' : σ ∈ Set.Icc (exitTime D.Ω D.a ρ) (entryTime D.Ω D.a ρ) := by
      rwa [exitTime_eq_zero_of_mem_outflowBoundary D hρ,
        ← transitTime_eq_entryTime_of_mem_outflowBoundary D hρ]
    rw [charTransformedState_def,
      hv.ic (charFlow D.a σ ρ) (charFlow_mem_closure_sub_tangential D hρ' hσ')]

/-- **Theorem 1 (Converse direction, Section 3.1)**: if $u$ satisfies the reduced 1D system
Eqs. (15)–(16) on every characteristic leaf $\rho \in \Gamma^-$, and the recovered
function $v = u \circ \Psi$ belongs to $C((\bar{\Omega} \setminus \Gamma^o) \times [0, +\infty))
\cap C^1(\Omega \times (0, +\infty))$, then $v$ is a classical solution to
Eqs. (6)–(10) starting from $v_o$. -/
theorem characteristic_to_classical_reduction {D : NonTrappingDomain n}
    {lam g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ}
    {v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hu : SatisfiesReducedSystem D lam g f U v₀ u)
    (hv_cont : ContinuousOn (Function.uncurry (charRecoveredState D u))
      ((closure D.Ω \ tangentialBoundary D.Ω D.a) ×ˢ Set.Ici (0 : ℝ)))
    (hv_c1 : ContDiffOn ℝ 1 (Function.uncurry (charRecoveredState D u))
      (D.Ω ×ˢ Set.Ioi (0 : ℝ))) :
    IsClassicalSolution D lam g f U v₀ (charRecoveredState D u) where
  continuousOn_state := hv_cont
  contDiffOn_state := hv_c1
  pde x hx t ht := by
    have hx' : x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a :=
      mem_closure_sub_tangential_of_mem D hx
    set ρ : EuclideanSpace ℝ (Fin n) := recirculationPoint D.Ω D.a x
    set σ : ℝ := timeToExit D.Ω D.a x
    have hρ : ρ ∈ outflowBoundary D.Ω D.a := recirculationPoint_mem_outflowBoundary D hx'
    have hσ_pos : 0 < σ := timeToExit_pos_of_mem D hx
    have hσ_lt : σ < transitTime D.Ω D.a ρ := by
      rw [transitTime_recirculationPoint D hx']
      dsimp [σ]
      rw [timeToExit_def, transitTime_def]
      linarith [entryTime_pos_of_mem D hx]
    have hσ_Ioo : σ ∈ Set.Ioo 0 (transitTime D.Ω D.a ρ) := ⟨hσ_pos, hσ_lt⟩
    have hσ_Icc : σ ∈ Set.Icc 0 (transitTime D.Ω D.a ρ) := Set.Ioo_subset_Icc_self hσ_Ioo
    have hx_eq : charFlow D.a σ ρ = x := charFlow_timeToExit_recirculationPoint D x
    have htime_eq : (fun τ ↦ charRecoveredState D u x τ) = fun τ ↦ u σ ρ τ := by
      ext τ
      exact charRecoveredState_of_mem D u hx' τ
    have hρ' : ρ ∈ closure D.Ω \ tangentialBoundary D.Ω D.a :=
      ⟨frontier_subset_closure (mem_outflowBoundary_iff.mp hρ).1,
        Set.disjoint_left.mp (outflowBoundary_disjoint_tangentialBoundary D.Ω D.a) hρ⟩
    have hspace_ev :
        (fun s ↦ charRecoveredState D u (charFlow D.a s ρ) t) =ᶠ[𝓝 σ] fun s ↦ u s ρ t := by
      filter_upwards [Ioo_mem_nhds hσ_pos hσ_lt] with s hs
      have hs' : s ∈ Set.Icc (exitTime D.Ω D.a ρ) (entryTime D.Ω D.a ρ) := by
        rw [exitTime_eq_zero_of_mem_outflowBoundary D hρ,
          ← transitTime_eq_entryTime_of_mem_outflowBoundary D hρ]
        exact Set.Ioo_subset_Icc_self hs
      rw [charRecoveredState_of_mem D u (charFlow_mem_closure_sub_tangential D hρ' hs'),
        timeToExit_charFlow D hρ (Set.Ioo_subset_Icc_self hs),
        recirculationPoint_charFlow D hρ (Set.Ioo_subset_Icc_self hs)]
    have hderiv_σ : deriv (fun s ↦ u s ρ t) σ =
        inner ℝ (D.a x) (gradient (fun y ↦ charRecoveredState D u y t) x) := by
      rw [← hspace_ev.deriv_eq, deriv_along_charFlow hv_c1 hρ hσ_Ioo ht, hx_eq]
    have hu0 : u 0 ρ t = charRecoveredState D u ρ t := by
      have h0' : (0 : ℝ) ∈ Set.Icc (exitTime D.Ω D.a ρ) (entryTime D.Ω D.a ρ) := by
        rw [exitTime_eq_zero_of_mem_outflowBoundary D hρ,
          ← transitTime_eq_entryTime_of_mem_outflowBoundary D hρ]
        exact ⟨le_rfl, (transitTime_pos D hρ').le⟩
      rw [charRecoveredState_of_mem D u
          (by simpa using charFlow_mem_closure_sub_tangential D hρ' h0'),
        timeToExit_eq_zero_of_mem_outflowBoundary D hρ,
        recirculationPoint_eq_self_of_mem_outflowBoundary D hρ]
    have hnonlocal :
        (∫ σ' in (0 : ℝ)..σ,
          transformedF D f σ ρ σ' * u σ' ρ t) =
        downstreamIntegral D f (charRecoveredState D u) x t := by
      have hint_congr :
          (∫ σ' in (0 : ℝ)..σ, transformedF D f σ ρ σ' * u σ' ρ t) =
          ∫ σ' in (0 : ℝ)..σ,
            transformedF D f σ ρ σ' * charRecoveredState D u (charFlow D.a σ' ρ) t := by
        refine intervalIntegral.integral_congr fun σ' hσ' ↦ ?_
        rw [Set.uIcc_of_le hσ_pos.le] at hσ'
        have hσ'_in : σ' ∈ Set.Icc 0 (transitTime D.Ω D.a ρ) :=
          ⟨hσ'.1, hσ'.2.trans hσ_lt.le⟩
        have hσ'_flow : σ' ∈ Set.Icc (exitTime D.Ω D.a ρ) (entryTime D.Ω D.a ρ) := by
          rwa [exitTime_eq_zero_of_mem_outflowBoundary D hρ,
            ← transitTime_eq_entryTime_of_mem_outflowBoundary D hρ]
        rw [charRecoveredState_of_mem D u (charFlow_mem_closure_sub_tangential D hρ' hσ'_flow),
          timeToExit_charFlow D hρ hσ'_in, recirculationPoint_charFlow D hρ hσ'_in]
      rw [hint_congr, ← downstreamIntegral_charFlow D f (charRecoveredState D u) hρ hσ_Icc t,
        hx_eq]
    rw [htime_eq, hu.pde ρ hρ σ hσ_Ioo t ht, reducedPdeRhs_def, classicalPdeRhs_def,
      hderiv_σ, transformedLambda_def, transformedG_def, hx_eq, hu0, hnonlocal,
      charRecoveredState_of_mem D u hx' t]
  bc z hz t ht := by
    have hz' : z ∈ closure D.Ω \ tangentialBoundary D.Ω D.a :=
      ⟨frontier_subset_closure (mem_inflowBoundary_iff.mp hz).1,
        Set.disjoint_left.mp (inflowBoundary_disjoint_tangentialBoundary D.Ω D.a) hz⟩
    set ρ : EuclideanSpace ℝ (Fin n) := recirculationPoint D.Ω D.a z
    have hρ : ρ ∈ outflowBoundary D.Ω D.a := recirculationPoint_mem_outflowBoundary D hz'
    have hT : transitTime D.Ω D.a ρ = timeToExit D.Ω D.a z := by
      rw [transitTime_recirculationPoint D hz', transitTime_def,
        entryTime_eq_zero_of_mem_inflowBoundary D hz, timeToExit_def, zero_sub]
    have hflow_T : charFlow D.a (transitTime D.Ω D.a ρ) ρ = z := by
      rw [hT]
      exact charFlow_timeToExit_recirculationPoint D z
    rw [charRecoveredState_of_mem D u hz' t, ← hT, hu.bc ρ hρ t ht, hflow_T]
  ic x hx := by
    rw [charRecoveredState_of_mem D u hx 0,
      hu.ic (recirculationPoint D.Ω D.a x) (recirculationPoint_mem_outflowBoundary D hx)
        (timeToExit D.Ω D.a x) (timeToExit_mem_Icc D hx),
      charFlow_timeToExit_recirculationPoint D x]

end Theorem1

/-! ### Characteristic Solutions and Strict Extension Witness (Section 3.2, Definition 1) -/

section CharacteristicSolutions

variable {n : ℕ}

/-- Leafwise regularity hypothesis on the initial datum $v_o$: for every $\rho \in \Gamma^-$,
$\sigma \mapsto v_o(\phi(\sigma; \rho))$ belongs to $C([0, T(\rho)]) \cap C^1(0, T(\rho))$
(Definition 2). -/
@[nolint defsWithUnderscore]
def InitialDataRegularAlongCharacteristics (D : NonTrappingDomain n)
    (v₀ : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ ρ ∈ outflowBoundary D.Ω D.a,
    ContinuousOn (fun σ : ℝ ↦ v₀ (charFlow D.a σ ρ))
      (Set.Icc 0 (transitTime D.Ω D.a ρ)) ∧
    ContDiffOn ℝ 1 (fun σ : ℝ ↦ v₀ (charFlow D.a σ ρ))
      (Set.Ioo 0 (transitTime D.Ω D.a ρ))

/-- Definitional unfolding of `InitialDataRegularAlongCharacteristics`. -/
theorem initialDataRegularAlongCharacteristics_def (D : NonTrappingDomain n)
    (v₀ : EuclideanSpace ℝ (Fin n) → ℝ) :
    InitialDataRegularAlongCharacteristics D v₀ =
      (∀ ρ ∈ outflowBoundary D.Ω D.a,
        ContinuousOn (fun σ : ℝ ↦ v₀ (charFlow D.a σ ρ))
          (Set.Icc 0 (transitTime D.Ω D.a ρ)) ∧
        ContDiffOn ℝ 1 (fun σ : ℝ ↦ v₀ (charFlow D.a σ ρ))
          (Set.Ioo 0 (transitTime D.Ω D.a ρ))) := by
  rw [InitialDataRegularAlongCharacteristics]

/-- A **characteristic solution** (Definition 2) to Eqs. (6)–(10)
starting from $v_o$: a function $v$ agreeing on $(\bar{\Omega} \setminus \Gamma^o) \times
[0, +\infty)$ with $u \circ \Psi$ for some $u$ belonging leafwise to $C([0, T(\rho)] \times
[0, +\infty)) \cap C^1((0, T(\rho)) \times (0, +\infty))$ and solving the reduced 1D hyperbolic
system Eqs. (15)–(16) starting from $v_o(\phi(\sigma; \rho))$. -/
structure IsCharacteristicSolution (D : NonTrappingDomain n)
    (lam g : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (U : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ)
    (v₀ : EuclideanSpace ℝ (Fin n) → ℝ)
    (v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ) : Prop where
  /-- Leafwise continuity and $C^1$ regularity of the initial datum $v_o(\phi(\cdot; \rho))$. -/
  initial_regular : InitialDataRegularAlongCharacteristics D v₀
  /-- Existence of a leafwise $C^1$ characteristic state $u$ solving Eqs. (15)–(16)
  with $v = u \circ \Psi$ on $(\bar{\Omega} \setminus \Gamma^o) \times [0, +\infty)$. -/
  exists_charState :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin n) → ℝ → ℝ,
      (∀ x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a, ∀ t ∈ Set.Ici (0 : ℝ),
        v x t = charRecoveredState D u x t) ∧
      SatisfiesReducedSystem D lam g f U v₀ u

/-- Every classical solution with leafwise $C^1$ initial datum is a characteristic solution. -/
theorem isCharacteristicSolution_of_isClassicalSolution {D : NonTrappingDomain n}
    {lam g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ}
    {v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hv : IsClassicalSolution D lam g f U v₀ v)
    (hv₀ : InitialDataRegularAlongCharacteristics D v₀)
    (hU : ∀ v₁ v₂ z,
      (∀ y ∈ closure D.Ω \ tangentialBoundary D.Ω D.a, v₁ y = v₂ y) →
      z ∈ inflowBoundary D.Ω D.a → U v₁ z = U v₂ z) :
    IsCharacteristicSolution D lam g f U v₀ v where
  initial_regular := hv₀
  exists_charState :=
    ⟨charTransformedState D v,
      fun _ hx t _ ↦ (charRecoveredState_charTransformedState D v hx t).symm,
      classical_to_characteristic_reduction hv hU⟩

/-- Every characteristic solution that additionally belongs to
$C((\bar{\Omega} \setminus \Gamma^o) \times [0, +\infty)) \cap C^1(\Omega \times (0, +\infty))$
is a classical solution (Remark after Definition 2). -/
theorem isClassicalSolution_of_isCharacteristicSolution {D : NonTrappingDomain n}
    {lam g : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ}
    {U : (EuclideanSpace ℝ (Fin n) → ℝ) → EuclideanSpace ℝ (Fin n) → ℝ}
    {v₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {v : EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    (hv : IsCharacteristicSolution D lam g f U v₀ v)
    (hv_cont : ContinuousOn (Function.uncurry v)
      ((closure D.Ω \ tangentialBoundary D.Ω D.a) ×ˢ Set.Ici (0 : ℝ)))
    (hv_c1 : ContDiffOn ℝ 1 (Function.uncurry v) (D.Ω ×ˢ Set.Ioi (0 : ℝ)))
    (hU : ∀ v₁ v₂ z,
      (∀ y ∈ closure D.Ω \ tangentialBoundary D.Ω D.a, v₁ y = v₂ y) →
      z ∈ inflowBoundary D.Ω D.a → U v₁ z = U v₂ z) :
    IsClassicalSolution D lam g f U v₀ v := by
  obtain ⟨u, hvu, hu_sys⟩ := hv.exists_charState
  have hrec_cont : ContinuousOn (Function.uncurry (charRecoveredState D u))
      ((closure D.Ω \ tangentialBoundary D.Ω D.a) ×ˢ Set.Ici (0 : ℝ)) := by
    refine hv_cont.congr fun p hp ↦ ?_
    dsimp [Function.uncurry]
    exact (hvu p.1 hp.1 p.2 hp.2).symm
  have hrec_c1 : ContDiffOn ℝ 1 (Function.uncurry (charRecoveredState D u))
      (D.Ω ×ˢ Set.Ioi (0 : ℝ)) := by
    refine hv_c1.congr fun p hp ↦ ?_
    dsimp [Function.uncurry]
    exact (hvu p.1 (mem_closure_sub_tangential_of_mem D hp.1) p.2 (le_of_lt hp.2)).symm
  have hcl := characteristic_to_classical_reduction hu_sys hrec_cont hrec_c1
  refine
    { continuousOn_state := hv_cont
      contDiffOn_state := hv_c1
      pde := fun x hx t ht ↦ ?_
      bc := fun z hz t ht ↦ ?_
      ic := fun x hx ↦ ?_ }
  · have htime : (fun s ↦ v x s) =ᶠ[𝓝 t] fun s ↦ charRecoveredState D u x s := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact hvu x (mem_closure_sub_tangential_of_mem D hx) s (le_of_lt hs)
    have hgrad : (fun y ↦ v y t) =ᶠ[𝓝 x] fun y ↦ charRecoveredState D u y t := by
      filter_upwards [D.hΩ.isOpen.mem_nhds hx] with y hy
      exact hvu y (mem_closure_sub_tangential_of_mem D hy) t (le_of_lt ht)
    have hdown :
        downstreamIntegral D f v x t =
          downstreamIntegral D f (charRecoveredState D u) x t := by
      rw [downstreamIntegral_def, downstreamIntegral_def]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le (exitTime_nonpos D (mem_closure_sub_tangential_of_mem D hx))] at hs
      have hs' : s ∈ Set.Icc (exitTime D.Ω D.a x) (entryTime D.Ω D.a x) :=
        ⟨hs.1, hs.2.trans (entryTime_nonneg D (mem_closure_sub_tangential_of_mem D hx))⟩
      rw [hvu (charFlow D.a s x)
        (charFlow_mem_closure_sub_tangential D (mem_closure_sub_tangential_of_mem D hx) hs')
        t (le_of_lt ht)]
    have hrec_mem :
        recirculationPoint D.Ω D.a x ∈ closure D.Ω \ tangentialBoundary D.Ω D.a := by
      have hout := recirculationPoint_mem_outflowBoundary D (mem_closure_sub_tangential_of_mem D hx)
      exact ⟨frontier_subset_closure (mem_outflowBoundary_iff.mp hout).1,
        Set.disjoint_left.mp (outflowBoundary_disjoint_tangentialBoundary D.Ω D.a) hout⟩
    rw [htime.deriv_eq, hcl.pde x hx t ht, classicalPdeRhs_def, classicalPdeRhs_def,
      hgrad.gradient_eq, hvu x (mem_closure_sub_tangential_of_mem D hx) t (le_of_lt ht),
      hvu (recirculationPoint D.Ω D.a x) hrec_mem t (le_of_lt ht),
      hdown]
  · have hz' : z ∈ closure D.Ω \ tangentialBoundary D.Ω D.a :=
      ⟨frontier_subset_closure (mem_inflowBoundary_iff.mp hz).1,
        Set.disjoint_left.mp (inflowBoundary_disjoint_tangentialBoundary D.Ω D.a) hz⟩
    rw [hvu z hz' t ht, hcl.bc z hz t ht]
    exact hU (fun y ↦ charRecoveredState D u y t) (fun y ↦ v y t) z
      (fun y hy ↦ (hvu y hy t ht).symm) hz
  · rw [hvu x hx 0 (Set.mem_Ici.mpr le_rfl), hcl.ic x hx]

/-! ### Explicit Non-Classical Characteristic Solution Witness -/

section Witness

private def diskDomain2D : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.ball 0 1

private def diskVel2D : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ ↦ EuclideanSpace.single (0 : Fin 2) 1

private lemma norm_sq_euclid2 (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity), Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

private lemma diskVel2D_charFlow (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    charFlow diskVel2D s x = x + s • EuclideanSpace.single (0 : Fin 2) 1 := by
  rw [charFlow_def]
  exact ODE.odeFlow_const _ s x

private lemma diskVel2D_charFlow_zero (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    charFlow diskVel2D s x 0 = x 0 + s := by
  rw [diskVel2D_charFlow]
  simp

private lemma diskVel2D_charFlow_one (s : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    charFlow diskVel2D s x 1 = x 1 := by
  rw [diskVel2D_charFlow]
  simp

private lemma disk_mem_inflow_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ inflowBoundary diskDomain2D diskVel2D ↔ ‖x‖ = 1 ∧ 0 < x 0 := by
  rw [mem_inflowBoundary_iff]
  dsimp [diskDomain2D, diskVel2D]
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.mem_sphere, dist_zero_right]
  refine ⟨fun ⟨hx, hpos⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hpos⟩ ↦ ⟨hx, ?_⟩⟩
  · rw [EuclideanDomain.boundaryOutwardUnitNormal_ball_of_pos zero_lt_one (by simpa using hx),
      sub_zero, inv_one, one_smul, EuclideanSpace.inner_single_right] at hpos
    simpa using hpos
  · rw [EuclideanDomain.boundaryOutwardUnitNormal_ball_of_pos zero_lt_one (by simpa using hx),
      sub_zero, inv_one, one_smul, EuclideanSpace.inner_single_right]
    simpa using hpos

private lemma disk_mem_outflow_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ outflowBoundary diskDomain2D diskVel2D ↔ ‖x‖ = 1 ∧ x 0 < 0 := by
  rw [mem_outflowBoundary_iff]
  dsimp [diskDomain2D, diskVel2D]
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.mem_sphere, dist_zero_right]
  refine ⟨fun ⟨hx, hneg⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, hneg⟩ ↦ ⟨hx, ?_⟩⟩
  · rw [EuclideanDomain.boundaryOutwardUnitNormal_ball_of_pos zero_lt_one (by simpa using hx),
      sub_zero, inv_one, one_smul, EuclideanSpace.inner_single_right] at hneg
    simpa using hneg
  · rw [EuclideanDomain.boundaryOutwardUnitNormal_ball_of_pos zero_lt_one (by simpa using hx),
      sub_zero, inv_one, one_smul, EuclideanSpace.inner_single_right]
    simpa using hneg

private lemma disk_mem_tangential_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ tangentialBoundary diskDomain2D diskVel2D ↔ ‖x‖ = 1 ∧ x 0 = 0 := by
  rw [mem_tangentialBoundary_iff]
  dsimp [diskDomain2D, diskVel2D]
  rw [frontier_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero, Metric.mem_sphere, dist_zero_right]
  refine ⟨fun ⟨hx, h0⟩ ↦ ⟨hx, ?_⟩, fun ⟨hx, h0⟩ ↦ ⟨hx, ?_⟩⟩
  · rw [EuclideanDomain.boundaryOutwardUnitNormal_ball_of_pos zero_lt_one (by simpa using hx),
      sub_zero, inv_one, one_smul, EuclideanSpace.inner_single_right] at h0
    simpa using h0
  · rw [EuclideanDomain.boundaryOutwardUnitNormal_ball_of_pos zero_lt_one (by simpa using hx),
      sub_zero, inv_one, one_smul, EuclideanSpace.inner_single_right]
    simpa using h0

private lemma disk_one_sub_sq_pos {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closure diskDomain2D \ tangentialBoundary diskDomain2D diskVel2D) :
    0 < 1 - x 1 ^ 2 := by
  have hcl : ‖x‖ ≤ 1 := by
    have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simpa [diskDomain2D, closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero] using hx.1
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  have hsq : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
    rw [← norm_sq_euclid2]
    nlinarith [norm_nonneg x]
  by_contra hle
  push Not at hle
  have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0)]
  have hx1 : x 1 ^ 2 = 1 := by nlinarith [sq_nonneg (x 0)]
  have hnorm : ‖x‖ = 1 := by
    have hnsq : ‖x‖ ^ 2 = 1 := by rw [norm_sq_euclid2, hx0, hx1]; ring
    nlinarith [norm_nonneg x]
  exact hx.2 (disk_mem_tangential_iff.mpr ⟨hnorm, hx0⟩)

private lemma disk_inflow_hit_eq {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closure diskDomain2D \ tangentialBoundary diskDomain2D diskVel2D) :
    {s : ℝ | 0 ≤ s ∧ charFlow diskVel2D s x ∈ inflowBoundary diskDomain2D diskVel2D} =
      {Real.sqrt (1 - x 1 ^ 2) - x 0} := by
  have hpos : 0 < 1 - x 1 ^ 2 := disk_one_sub_sq_pos hx
  set r : ℝ := Real.sqrt (1 - x 1 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_sq : r ^ 2 = 1 - x 1 ^ 2 := Real.sq_sqrt hpos.le
  have hcl : ‖x‖ ≤ 1 := by
    have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simpa [diskDomain2D, closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero] using hx.1
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  have hx0_bound : x 0 ^ 2 ≤ r ^ 2 := by
    have hsq : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
      rw [← norm_sq_euclid2]
      nlinarith [norm_nonneg x]
    linarith
  have hx0_le_r : x 0 ≤ r := by nlinarith
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, disk_mem_inflow_iff,
    diskVel2D_charFlow_zero]
  constructor
  · rintro ⟨_, hnorm, hgt⟩
    have hnsq : (x 0 + s) ^ 2 = r ^ 2 := by
      have h1 : ‖charFlow diskVel2D s x‖ ^ 2 = 1 := by rw [hnorm]; norm_num
      rw [norm_sq_euclid2, diskVel2D_charFlow_zero, diskVel2D_charFlow_one] at h1
      linarith
    have hcases : x 0 + s = r ∨ x 0 + s = -r := sq_eq_sq_iff_eq_or_eq_neg.mp hnsq
    rcases hcases with h1 | h2
    · linarith
    · linarith
  · rintro rfl
    refine ⟨sub_nonneg.mpr hx0_le_r, ?_, by linarith⟩
    have hnsq : ‖charFlow diskVel2D (r - x 0) x‖ ^ 2 = 1 := by
      rw [norm_sq_euclid2, diskVel2D_charFlow_zero, diskVel2D_charFlow_one]
      have : x 0 + (r - x 0) = r := by ring
      rw [this, hr_sq]
      ring
    nlinarith [norm_nonneg (charFlow diskVel2D (r - x 0) x)]

private lemma disk_outflow_hit_eq {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ closure diskDomain2D \ tangentialBoundary diskDomain2D diskVel2D) :
    {s : ℝ | s ≤ 0 ∧ charFlow diskVel2D s x ∈ outflowBoundary diskDomain2D diskVel2D} =
      {-Real.sqrt (1 - x 1 ^ 2) - x 0} := by
  have hpos : 0 < 1 - x 1 ^ 2 := disk_one_sub_sq_pos hx
  set r : ℝ := Real.sqrt (1 - x 1 ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
  have hr_sq : r ^ 2 = 1 - x 1 ^ 2 := Real.sq_sqrt hpos.le
  have hcl : ‖x‖ ≤ 1 := by
    have hmem : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
      simpa [diskDomain2D, closure_ball (0 : EuclideanSpace ℝ (Fin 2)) one_ne_zero] using hx.1
    simpa [Metric.mem_closedBall, dist_zero_right] using hmem
  have hx0_bound : x 0 ^ 2 ≤ r ^ 2 := by
    have hsq : x 0 ^ 2 + x 1 ^ 2 ≤ 1 := by
      rw [← norm_sq_euclid2]
      nlinarith [norm_nonneg x]
    linarith
  have hneg_r_le_x0 : -r ≤ x 0 := by nlinarith
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, disk_mem_outflow_iff,
    diskVel2D_charFlow_zero]
  constructor
  · rintro ⟨_, hnorm, hlt⟩
    have hnsq : (x 0 + s) ^ 2 = r ^ 2 := by
      have h1 : ‖charFlow diskVel2D s x‖ ^ 2 = 1 := by rw [hnorm]; norm_num
      rw [norm_sq_euclid2, diskVel2D_charFlow_zero, diskVel2D_charFlow_one] at h1
      linarith
    have hcases : x 0 + s = r ∨ x 0 + s = -r := sq_eq_sq_iff_eq_or_eq_neg.mp hnsq
    rcases hcases with h1 | h2
    · linarith
    · linarith
  · rintro rfl
    refine ⟨by linarith, ?_, by linarith⟩
    have hnsq : ‖charFlow diskVel2D (-r - x 0) x‖ ^ 2 = 1 := by
      rw [norm_sq_euclid2, diskVel2D_charFlow_zero, diskVel2D_charFlow_one]
      have : x 0 + (-r - x 0) = -r := by ring
      rw [this]
      nlinarith
    nlinarith [norm_nonneg (charFlow diskVel2D (-r - x 0) x)]

private def diskNonTrapping2D : NonTrappingDomain 2 where
  hn := by norm_num
  Ω := diskDomain2D
  a := diskVel2D
  lipschitzConst := 0
  hΩ := EuclideanDomain.isC1ConnectedDomain_ball 0 zero_lt_one
  ha := LipschitzWith.const _
  hNonTrapping := by
    refine ⟨fun x hx ↦ ?_, ⟨2, ?_⟩⟩
    · have hin_set := disk_inflow_hit_eq hx
      have hout_set := disk_outflow_hit_eq hx
      have hentry : entryTime diskDomain2D diskVel2D x = Real.sqrt (1 - x 1 ^ 2) - x 0 := by
        rw [entryTime_def, hin_set, csInf_singleton]
      have hexit : exitTime diskDomain2D diskVel2D x = -Real.sqrt (1 - x 1 ^ 2) - x 0 := by
        rw [exitTime_def, hout_set, csSup_singleton]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [hin_set]; exact Set.singleton_nonempty _
      · rw [hout_set]; exact Set.singleton_nonempty _
      · rw [hentry]
        have hmem : Real.sqrt (1 - x 1 ^ 2) - x 0 ∈
            {s : ℝ | 0 ≤ s ∧ charFlow diskVel2D s x ∈ inflowBoundary diskDomain2D diskVel2D} := by
          rw [hin_set]; exact Set.mem_singleton _
        exact hmem.2
      · rw [hexit]
        have hmem : -Real.sqrt (1 - x 1 ^ 2) - x 0 ∈
            {s : ℝ | s ≤ 0 ∧ charFlow diskVel2D s x ∈ outflowBoundary diskDomain2D diskVel2D} := by
          rw [hout_set]; exact Set.mem_singleton _
        exact hmem.2
      · intro s hs
        rw [hentry, hexit, Set.mem_Ioo] at hs
        have hpos : 0 < 1 - x 1 ^ 2 := disk_one_sub_sq_pos hx
        set r : ℝ := Real.sqrt (1 - x 1 ^ 2)
        have hr_sq : r ^ 2 = 1 - x 1 ^ 2 := Real.sq_sqrt hpos.le
        have hlt_sq : (x 0 + s) ^ 2 < r ^ 2 := by nlinarith [hs.1, hs.2]
        have hnsq : ‖charFlow diskVel2D s x‖ ^ 2 < 1 := by
          rw [norm_sq_euclid2, diskVel2D_charFlow_zero, diskVel2D_charFlow_one]
          linarith
        dsimp [diskDomain2D]
        rw [Metric.mem_ball, dist_zero_right]
        nlinarith [norm_nonneg (charFlow diskVel2D s x)]
    · rintro T ⟨y, hy, rfl⟩
      rw [transitTime_def, entryTime_def, exitTime_def, disk_inflow_hit_eq hy,
        disk_outflow_hit_eq hy, csInf_singleton, csSup_singleton]
      have hpos : 0 < 1 - y 1 ^ 2 := disk_one_sub_sq_pos hy
      have hr_le : Real.sqrt (1 - y 1 ^ 2) ≤ 1 := by
        rw [Real.sqrt_le_iff]
        refine ⟨zero_le_one, ?_⟩
        nlinarith [sq_nonneg (y 1)]
      linarith

end Witness

/-- **Strict expressiveness of characteristic solutions (Section 3.2)**: there exists a
non-trapping domain $D$ and a characteristic solution $v$ (`IsCharacteristicSolution`) that is
not a classical solution (`¬ IsClassicalSolution`). Specifically, on the 2D unit disk with
velocity $a = (1, 0)$, the profile $v(x, t) = |x_2|$ is constant and smooth along every
characteristic curve yet fails to be differentiable across $\{x_2 = 0\} \subset \Omega$. -/
theorem exists_nonclassical_characteristicSolution :
    ∃ (D : NonTrappingDomain 2)
      (lam g : EuclideanSpace ℝ (Fin 2) → ℝ)
      (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (U : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ)
      (v₀ : EuclideanSpace ℝ (Fin 2) → ℝ)
      (v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ),
      IsCharacteristicSolution D lam g f U v₀ v ∧
      ¬ IsClassicalSolution D lam g f U v₀ v := by
  let lam : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 0
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 0
  let U : (EuclideanSpace ℝ (Fin 2) → ℝ) → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ z ↦ |z 1|
  let v₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ |x 1|
  let v : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun x _ ↦ |x 1|
  let u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ ρ _ ↦ |ρ 1|
  refine ⟨diskNonTrapping2D, lam, g, f, U, v₀, v, ?_, ?_⟩
  · refine
      { initial_regular := fun ρ _ ↦ ?_
        exists_charState := ⟨u, fun x hx t _ ↦ ?_, ?_⟩ }
    · have hconst : (fun σ : ℝ ↦ v₀ (charFlow diskNonTrapping2D.a σ ρ)) = fun _ ↦ |ρ 1| := by
        ext σ
        dsimp [v₀, diskNonTrapping2D]
        rw [diskVel2D_charFlow_one]
      rw [hconst]
      exact ⟨continuousOn_const, contDiffOn_const⟩
    · rw [charRecoveredState_of_mem diskNonTrapping2D u hx t]
      dsimp [v, u, diskNonTrapping2D]
      rw [recirculationPoint_def, diskVel2D_charFlow_one]
    · refine
        { continuousOn_leaf := fun _ _ ↦ continuousOn_const
          contDiffOn_leaf := fun _ _ ↦ contDiffOn_const
          pde := fun ρ _ σ _ t _ ↦ ?_
          bc := fun ρ _ t _ ↦ ?_
          ic := fun ρ _ σ _ ↦ ?_ }
      · simp [u, reducedPdeRhs, transformedLambda, transformedG, transformedF, lam, g, f]
      · dsimp [u, U, diskNonTrapping2D]
        rw [diskVel2D_charFlow_one]
      · dsimp [u, v₀, diskNonTrapping2D]
        rw [diskVel2D_charFlow_one]
  · intro hv_cl
    have h0_mem : ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) ∈
        diskNonTrapping2D.Ω ×ˢ Set.Ioi (0 : ℝ) := by
      refine ⟨?_, zero_lt_one⟩
      dsimp [diskNonTrapping2D, diskDomain2D]
      simp
    have hopen : IsOpen (diskNonTrapping2D.Ω ×ˢ Set.Ioi (0 : ℝ)) :=
      diskNonTrapping2D.hΩ.isOpen.prod isOpen_Ioi
    have hdiff : DifferentiableAt ℝ (Function.uncurry v)
        ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) :=
      (hv_cl.contDiffOn_state.contDiffAt (hopen.mem_nhds h0_mem)).differentiableAt one_ne_zero
    let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
    have hdiff' : DifferentiableAt ℝ (Function.uncurry v) ((0 : ℝ) • e₁, (1 : ℝ)) := by
      simpa using hdiff
    have hline : DifferentiableAt ℝ (fun r : ℝ ↦ (r • e₁, (1 : ℝ))) 0 :=
      (((hasDerivAt_id (0 : ℝ)).smul_const e₁).differentiableAt).prodMk
        (differentiableAt_const (1 : ℝ))
    have habs : DifferentiableAt ℝ abs (0 : ℝ) := by
      have hcomp : DifferentiableAt ℝ
          (Function.uncurry v ∘ fun r : ℝ ↦ (r • e₁, (1 : ℝ))) 0 :=
        hdiff'.comp (0 : ℝ) hline
      have heq : (Function.uncurry v ∘ fun r : ℝ ↦ (r • e₁, (1 : ℝ))) = abs := by
        ext r
        simp [v, e₁]
      rwa [heq] at hcomp
    exact not_differentiableAt_abs_zero habs

end CharacteristicSolutions

end Papers.arxiv_2605_25217

end
