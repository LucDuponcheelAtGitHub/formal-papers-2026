module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Jalil Ahmad, Animikh Biswas,
   Kathleen Hoffman, "A Data-Assimilation-Augmented Optimization Framework for Parameter
   Estimation in Dynamical Systems", arXiv:2606.29291, https://arxiv.org/abs/2606.29291. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Dynamics.InfiniteDimensional.DeterminingModes
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Structural and Practical Identifiability and Continuous Data Assimilation for ODEs

This module formalizes the finite-dimensional parameter-estimation and continuous
data-assimilation (nudging) framework of Ahmad, Biswas, and Hoffman (`arXiv:2606.29291v1`,
Sections 2.1–2.3 and 3.1–3.2) under standard Lean axioms, covering parameterized ODE output,
local/global structural identifiability and non-identifiability, the Wu et al. multi-time-point
implicit-function-theorem rank criterion, inverse-map modulus-of-continuity stability, average
relative error (ARE) practical identifiability, orthogonal-projection feedback nudging,
determining linear operators (`Dynamics.Semigroup.IsDeterminingObserver`), the time-delayed cost
functional, and intended-domain identifiability benchmarks.

## Main declarations

- `IsParamTrajectoryOutput`, `IsStructurallyLocallyIdentifiableAt`,
  `IsStructurallyLocallyIdentifiable`, `IsStructurallyGloballyIdentifiableAt`,
  `IsStructurallyGloballyIdentifiable`, `IsStructurallyNonIdentifiable`.
- `multiTimeIdentificationMap`, `exists_open_nhds_eq_of_contDiffAt_injective_fderiv`,
  `exists_open_nhds_eq_of_multiTimeIdentificationMap_rank`,
  `exists_open_nhds_eq_of_multiTimeIdentificationMap_det_ne_zero`.
- `IsInverseMapStableWith`, `avgRelativeError`, `IsPracticallyIdentifiableAt`,
  `generalNudgedField`, `IsDeterminingLinearOperator`,
  `isDeterminingLinearOperator_iff_isDeterminingObserver`, `generalDelayedCost`,
  `quadParamObs`, `sumParamObs`.

## Source correspondence

- `arXiv:2606.29291v1`, `main.tex`:
  - Section 2.1 (`\label{eq15}`, Wu et al.
    multi-time IFT rank criterion): `IsParamTrajectoryOutput`, `continuousOn_paramOutput`,
    `IsParamTrajectoryOutput.continuousOn_obs`, `IsStructurallyLocallyIdentifiableAt`,
    `IsStructurallyLocallyIdentifiable`, `IsStructurallyGloballyIdentifiableAt`,
    `IsStructurallyGloballyIdentifiable`, `IsStructurallyGloballyIdentifiableAt.locally`,
    `IsStructurallyGloballyIdentifiable.locally`, `IsStructurallyNonIdentifiable`,
    `isStructurallyNonIdentifiable_iff_not_locally`, `multiTimeIdentificationMap`,
    `finrank_range_eq_iff_injective`, `det_toLinearMap_ne_zero_iff_injective`,
    `exists_open_nhds_eq_of_hasStrictFDerivAt_injective`,
    `exists_open_nhds_eq_of_contDiffAt_injective_fderiv`,
    `exists_open_nhds_eq_of_multiTimeIdentificationMap`,
    `exists_open_nhds_eq_of_multiTimeIdentificationMap_rank`,
    `exists_open_nhds_eq_of_contDiffAt_det_fderiv_ne_zero`,
    `exists_open_nhds_eq_of_multiTimeIdentificationMap_det_ne_zero`.
  - Section 2.2 (inverse-map stability): `IsInverseMapStableWith`,
    `IsInverseMapStableWith.injOn`, `IsInverseMapStableWith.exists_pos_norm_sub_lt`,
    `IsInverseMapStableWith.isStructurallyGloballyIdentifiable`.
  - Section 2.3 (ARE): `avgRelativeError`, `avgRelativeError_nonneg`,
    `avgRelativeError_eq_zero_iff`, `IsPracticallyIdentifiableAt`,
    `isPracticallyIdentifiableAt_zero_iff`.
  - Section 3.1: `generalNudgedField`, `generalNudgedField_linearObs`,
    `starProjection_adjoint_eq_self`, `starProjection_comp_self`,
    `starProjection_adjoint_comp_self`, `starProjection_feedback_sub`,
    `generalNudgedField_starProjection`, `IsDeterminingLinearOperator`,
    `isDeterminingLinearOperator_iff_isDeterminingObserver`.
  - Section 3.2: `generalDelayedCost`, `generalDelayedCost_nonneg`,
    `generalDelayedCost_eq_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_29291

open Filter MeasureTheory Set
open scoped Topology NNReal

/-! ### Section 2.1: Parameterized ODE Output and Structural Identifiability -/

section TrajectoryOutput

variable {n p q : ℕ}

/-- A state curve $x : \mathbb{R} \to \mathbb{R}^n$ and output curve
$\mathcal{O} : \mathbb{R} \to \mathbb{R}^q$ form a trajectory-output pair of $\dot{x}(t) =
f(x(t), \theta)$, $x(0) = x_0$, $\mathcal{O}(t) = g(x(t), \theta)$ on $I \subseteq \mathbb{R}$. -/
def IsParamTrajectoryOutput
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q))
    (x₀ : EuclideanSpace ℝ (Fin n)) (I : Set ℝ) (θ : EuclideanSpace ℝ (Fin p))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (O : ℝ → EuclideanSpace ℝ (Fin q)) : Prop :=
  x 0 = x₀ ∧ (∀ t ∈ I, HasDerivWithinAt x (f (x t) θ) I t) ∧ ∀ t ∈ I, O t = g (x t) θ
theorem isParamTrajectoryOutput_def :
    IsParamTrajectoryOutput (n := n) (p := p) (q := q) = fun f g x₀ I θ x O ↦
      x 0 = x₀ ∧ (∀ t ∈ I, HasDerivWithinAt x (f (x t) θ) I t) ∧ ∀ t ∈ I, O t = g (x t) θ := rfl
@[simp, grind =]
theorem isParamTrajectoryOutput_iff
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {I : Set ℝ} {θ : EuclideanSpace ℝ (Fin p)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {O : ℝ → EuclideanSpace ℝ (Fin q)} :
    IsParamTrajectoryOutput f g x₀ I θ x O ↔
      x 0 = x₀ ∧ (∀ t ∈ I, HasDerivWithinAt x (f (x t) θ) I t) ∧ ∀ t ∈ I, O t = g (x t) θ :=
  Iff.rfl

/-- If $g(\cdot, \theta)$ is continuous and $x$ is continuous on $I$, then
$t \mapsto g(x(t), \theta)$ is continuous on $I$. -/
theorem continuousOn_paramOutput
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    {I : Set ℝ} {θ : EuclideanSpace ℝ (Fin p)} {x : ℝ → EuclideanSpace ℝ (Fin n)}
    (hg : Continuous fun z ↦ g z θ) (hx : ContinuousOn x I) :
    ContinuousOn (fun t ↦ g (x t) θ) I := hg.comp_continuousOn hx

/-- Every trajectory satisfying `IsParamTrajectoryOutput` on $I$ has continuous output
$\mathcal{O}$ on $I$ whenever $g(\cdot, \theta)$ is continuous. -/
theorem IsParamTrajectoryOutput.continuousOn_obs
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {I : Set ℝ} {θ : EuclideanSpace ℝ (Fin p)}
    {x : ℝ → EuclideanSpace ℝ (Fin n)} {O : ℝ → EuclideanSpace ℝ (Fin q)}
    (h : IsParamTrajectoryOutput f g x₀ I θ x O) (hg : Continuous fun z ↦ g z θ) :
    ContinuousOn O I :=
  (continuousOn_paramOutput hg fun _ ht ↦ (h.2.1 _ ht).continuousWithinAt).congr
    fun _ ht ↦ h.2.2 _ ht

end TrajectoryOutput

section StructuralIdentifiability

variable {p q : ℕ} {Θ : Set (EuclideanSpace ℝ (Fin p))} {I : Set ℝ}
  {O : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin q)}

/-- Coordinate $i$ is structurally locally identifiable on $\Theta \subseteq \mathbb{R}^p$ over
$I$ if for Lebesgue-almost-every $\theta_1 \in \Theta$ there exists a neighborhood $B \in
\mathcal{N}(\theta_1)$ on which output agreement on $I$ within $\Theta \cap B$ forces
$\theta_2^{(i)} = \theta_1^{(i)}$. -/
def IsStructurallyLocallyIdentifiableAt (Θ : Set (EuclideanSpace ℝ (Fin p))) (I : Set ℝ)
    (O : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin q)) (i : Fin p) : Prop :=
  ∀ᵐ θ₁ ∂MeasureTheory.volume, θ₁ ∈ Θ →
    ∃ B ∈ 𝓝 θ₁, ∀ θ₂ ∈ Θ ∩ B, (∀ t ∈ I, O θ₁ t = O θ₂ t) → θ₂ i = θ₁ i
theorem isStructurallyLocallyIdentifiableAt_def :
    IsStructurallyLocallyIdentifiableAt (p := p) (q := q) = fun Θ I O i ↦
      ∀ᵐ θ₁ ∂MeasureTheory.volume, θ₁ ∈ Θ →
        ∃ B ∈ 𝓝 θ₁, ∀ θ₂ ∈ Θ ∩ B, (∀ t ∈ I, O θ₁ t = O θ₂ t) → θ₂ i = θ₁ i := rfl
@[simp, grind =]
theorem isStructurallyLocallyIdentifiableAt_iff {i : Fin p} :
    IsStructurallyLocallyIdentifiableAt Θ I O i ↔ ∀ᵐ θ₁ ∂MeasureTheory.volume, θ₁ ∈ Θ →
      ∃ B ∈ 𝓝 θ₁, ∀ θ₂ ∈ Θ ∩ B, (∀ t ∈ I, O θ₁ t = O θ₂ t) → θ₂ i = θ₁ i := Iff.rfl

/-- A parameter-to-output map $\mathcal{O}$ is structurally locally identifiable on $\Theta$ over
$I$ if every coordinate $i \in \{0, \ldots, p - 1\}$ is structurally locally identifiable. -/
def IsStructurallyLocallyIdentifiable (Θ : Set (EuclideanSpace ℝ (Fin p))) (I : Set ℝ)
    (O : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin q)) : Prop :=
  ∀ i : Fin p, IsStructurallyLocallyIdentifiableAt Θ I O i
theorem isStructurallyLocallyIdentifiable_def :
    IsStructurallyLocallyIdentifiable (p := p) (q := q) =
      fun Θ I O ↦ ∀ i : Fin p, IsStructurallyLocallyIdentifiableAt Θ I O i := rfl
@[simp, grind =]
theorem isStructurallyLocallyIdentifiable_iff :
    IsStructurallyLocallyIdentifiable Θ I O ↔
      ∀ i : Fin p, IsStructurallyLocallyIdentifiableAt Θ I O i := Iff.rfl

/-- Coordinate $i$ is structurally globally identifiable on $\Theta \subseteq \mathbb{R}^p$ over
$I$ if for Lebesgue-almost-every $\theta_1 \in \Theta$ and every $\theta_2 \in \Theta$, output
agreement on $I$ forces $\theta_2^{(i)} = \theta_1^{(i)}$. -/
def IsStructurallyGloballyIdentifiableAt (Θ : Set (EuclideanSpace ℝ (Fin p))) (I : Set ℝ)
    (O : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin q)) (i : Fin p) : Prop :=
  ∀ᵐ θ₁ ∂MeasureTheory.volume, θ₁ ∈ Θ → ∀ θ₂ ∈ Θ, (∀ t ∈ I, O θ₁ t = O θ₂ t) → θ₂ i = θ₁ i
theorem isStructurallyGloballyIdentifiableAt_def :
    IsStructurallyGloballyIdentifiableAt (p := p) (q := q) = fun Θ I O i ↦
      ∀ᵐ θ₁ ∂MeasureTheory.volume, θ₁ ∈ Θ → ∀ θ₂ ∈ Θ, (∀ t ∈ I, O θ₁ t = O θ₂ t) → θ₂ i = θ₁ i :=
  rfl
@[simp, grind =]
theorem isStructurallyGloballyIdentifiableAt_iff {i : Fin p} :
    IsStructurallyGloballyIdentifiableAt Θ I O i ↔ ∀ᵐ θ₁ ∂MeasureTheory.volume, θ₁ ∈ Θ →
      ∀ θ₂ ∈ Θ, (∀ t ∈ I, O θ₁ t = O θ₂ t) → θ₂ i = θ₁ i := Iff.rfl

/-- A parameter-to-output map $\mathcal{O}$ is structurally globally identifiable on $\Theta$ over
$I$ if every coordinate $i \in \{0, \ldots, p - 1\}$ is structurally globally identifiable. -/
def IsStructurallyGloballyIdentifiable (Θ : Set (EuclideanSpace ℝ (Fin p))) (I : Set ℝ)
    (O : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin q)) : Prop :=
  ∀ i : Fin p, IsStructurallyGloballyIdentifiableAt Θ I O i
theorem isStructurallyGloballyIdentifiable_def :
    IsStructurallyGloballyIdentifiable (p := p) (q := q) =
      fun Θ I O ↦ ∀ i : Fin p, IsStructurallyGloballyIdentifiableAt Θ I O i := rfl
@[simp, grind =]
theorem isStructurallyGloballyIdentifiable_iff :
    IsStructurallyGloballyIdentifiable Θ I O ↔
      ∀ i : Fin p, IsStructurallyGloballyIdentifiableAt Θ I O i := Iff.rfl

/-- Structural global identifiability of coordinate $i$ implies its structural local
identifiability. -/
theorem IsStructurallyGloballyIdentifiableAt.locally {i : Fin p}
    (h : IsStructurallyGloballyIdentifiableAt Θ I O i) :
    IsStructurallyLocallyIdentifiableAt Θ I O i := by
  filter_upwards [h] with θ₁ hθ₁ hmem
  exact ⟨Set.univ, Filter.univ_mem, fun θ₂ hθ₂ hO ↦ hθ₁ hmem θ₂ hθ₂.1 hO⟩

/-- Structural global identifiability implies structural local identifiability. -/
theorem IsStructurallyGloballyIdentifiable.locally
    (h : IsStructurallyGloballyIdentifiable Θ I O) :
    IsStructurallyLocallyIdentifiable Θ I O := fun i ↦ (h i).locally

/-- Injectivity of the restricted trajectory map $\theta \mapsto \mathcal{O}_\theta|_I$ on
$\Theta$ implies structural global identifiability on $\Theta$. -/
theorem isStructurallyGloballyIdentifiable_of_injOn
    (hinj : Set.InjOn (fun θ ↦ I.domRestrict (O θ)) Θ) :
    IsStructurallyGloballyIdentifiable Θ I O := fun i ↦
  Filter.Eventually.of_forall fun _ hθ₁ _ hθ₂ hO ↦
    congr_arg (fun v : EuclideanSpace ℝ (Fin p) ↦ v i)
      (hinj hθ₁ hθ₂ (funext fun t ↦ hO t.1 t.2)).symm

/-- A parameter-to-output map $\mathcal{O}$ is structurally non-identifiable on $\Theta$ over $I$
if at least one parameter component fails to be structurally locally identifiable. -/
def IsStructurallyNonIdentifiable (Θ : Set (EuclideanSpace ℝ (Fin p))) (I : Set ℝ)
    (O : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin q)) : Prop :=
  ∃ i : Fin p, ¬ IsStructurallyLocallyIdentifiableAt Θ I O i
theorem isStructurallyNonIdentifiable_def :
    IsStructurallyNonIdentifiable (p := p) (q := q) =
      fun Θ I O ↦ ∃ i : Fin p, ¬ IsStructurallyLocallyIdentifiableAt Θ I O i := rfl
@[simp, grind =]
theorem isStructurallyNonIdentifiable_iff :
    IsStructurallyNonIdentifiable Θ I O ↔
      ∃ i : Fin p, ¬ IsStructurallyLocallyIdentifiableAt Θ I O i := Iff.rfl

/-- Structural non-identifiability is equivalent to the negation of structural local
identifiability. -/
theorem isStructurallyNonIdentifiable_iff_not_locally :
    IsStructurallyNonIdentifiable Θ I O ↔ ¬ IsStructurallyLocallyIdentifiable Θ I O := by simp

end StructuralIdentifiability

/-! ### Section 2.1: Multi-Time-Point Identification Map and Full-Rank Local Uniqueness -/

section MultiTimeIdentification

variable {p J m : ℕ}

/-- The Wu et al. multi-time-point identification map $\Phi(\theta; Y^*) \in \mathbb{R}^J$ formed
by evaluating a scalar input-output relation $h(Y_j^*, \theta)$ at $J$ observation jets
$Y_1^*, \ldots, Y_J^* \in \mathbb{R}^m$. -/
def multiTimeIdentificationMap (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p) → ℝ)
    (Y : Fin J → EuclideanSpace ℝ (Fin m)) (θ : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin J) := WithLp.toLp 2 fun j ↦ h (Y j) θ
theorem multiTimeIdentificationMap_def
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p) → ℝ)
    (Y : Fin J → EuclideanSpace ℝ (Fin m)) :
    multiTimeIdentificationMap h Y = fun θ ↦ WithLp.toLp 2 fun j ↦ h (Y j) θ := rfl
@[simp, grind =]
theorem multiTimeIdentificationMap_apply
    (h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p) → ℝ)
    (Y : Fin J → EuclideanSpace ℝ (Fin m)) (θ : EuclideanSpace ℝ (Fin p)) (j : Fin J) :
    multiTimeIdentificationMap h Y θ j = h (Y j) θ := rfl

@[simp]
theorem multiTimeIdentificationMap_eq_zero_iff
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Y : Fin J → EuclideanSpace ℝ (Fin m)} {θ : EuclideanSpace ℝ (Fin p)} :
    multiTimeIdentificationMap h Y θ = 0 ↔ ∀ j : Fin J, h (Y j) θ = 0 :=
  ⟨fun hzero j ↦ by simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin J) ↦ v j) hzero,
    fun hj ↦ by ext j; simp [hj j]⟩

/-- A linear map $L : \mathbb{R}^p \to \mathbb{R}^J$ has full column rank $p$ iff it is
injective. -/
theorem finrank_range_eq_iff_injective
    (L : EuclideanSpace ℝ (Fin p) →ₗ[ℝ] EuclideanSpace ℝ (Fin J)) :
    Module.finrank ℝ (LinearMap.range L) = p ↔ Function.Injective L := by
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  rw [finrank_euclideanSpace_fin] at hrn
  rw [← LinearMap.ker_eq_bot, ← Submodule.finrank_eq_zero]; omega

/-- A continuous linear endomorphism $L : \mathbb{R}^p \to_L \mathbb{R}^p$ has nonzero determinant
iff it is injective. -/
theorem det_toLinearMap_ne_zero_iff_injective
    (L : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p)) :
    LinearMap.det L.toLinearMap ≠ 0 ↔ Function.Injective L := by
  rw [ne_eq, LinearMap.det_eq_zero_iff_ker_ne_bot, not_not, LinearMap.ker_eq_bot]; rfl

/-- Strict Fréchet differentiability at $\theta_0 \in \mathbb{R}^p$ with injective derivative
$D\Phi$ implies local uniqueness on an open neighborhood $U$ of $\theta_0$. -/
theorem exists_open_nhds_eq_of_hasStrictFDerivAt_injective
    {Φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin J)}
    {DΦ : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin J)} {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hΦ : HasStrictFDerivAt Φ DΦ θ₀) (hinj : Function.Injective DΦ) :
    ∃ U ∈ 𝓝 θ₀, IsOpen U ∧ θ₀ ∈ U ∧ ∀ θ ∈ U, Φ θ = Φ θ₀ → θ = θ₀ := by
  obtain ⟨K, hKpos, hanti⟩ := (LinearMap.injective_iff_antilipschitz DΦ.toLinearMap).mp hinj
  obtain ⟨s, hs, happrox⟩ :=
    hΦ.approximates_deriv_on_nhds (Or.inr (div_pos (inv_pos.mpr hKpos) two_pos))
  obtain ⟨U, hUs, hUopen, hθ₀U⟩ := mem_nhds_iff.mp hs
  refine ⟨U, hUopen.mem_nhds hθ₀U, hUopen, hθ₀U, fun θ hθ hΦeq ↦ ?_⟩
  have hbound : ‖DΦ (θ - θ₀)‖ ≤ (K⁻¹ / 2 : ℝ≥0) * ‖θ - θ₀‖ := by
    have h1 := happrox θ (hUs hθ) θ₀ (hUs hθ₀U)
    rwa [hΦeq, sub_self, zero_sub, norm_neg] at h1
  have hlow : ‖θ - θ₀‖ ≤ K * ‖DΦ (θ - θ₀)‖ := by
    simpa [dist_eq_norm] using hanti.le_mul_dist θ θ₀
  have hK0 : (K : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hKpos.ne'
  have hhalf : ‖θ - θ₀‖ ≤ (1 / 2 : ℝ) * ‖θ - θ₀‖ := calc
    ‖θ - θ₀‖ ≤ (K : ℝ) * ‖DΦ (θ - θ₀)‖ := hlow
    _ ≤ (K : ℝ) * (((K : ℝ)⁻¹ / 2) * ‖θ - θ₀‖) := by
      gcongr; simpa [NNReal.coe_div, NNReal.coe_inv] using hbound
    _ = (1 / 2 : ℝ) * ‖θ - θ₀‖ := by field_simp [hK0]
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (le_antisymm (by linarith [norm_nonneg (θ - θ₀)]) (norm_nonneg _)))

/-- If $\Phi : \mathbb{R}^p \to \mathbb{R}^J$ is $C^1$ at $\theta_0$ with injective Fréchet
derivative, then $\theta_0$ is locally unique in $\Phi^{-1}(\Phi(\theta_0))$ on an open
neighborhood $U$ of $\theta_0$. -/
theorem exists_open_nhds_eq_of_contDiffAt_injective_fderiv
    {Φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin J)} {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hΦ : ContDiffAt ℝ 1 Φ θ₀) (hinj : Function.Injective (fderiv ℝ Φ θ₀)) :
    ∃ U ∈ 𝓝 θ₀, IsOpen U ∧ θ₀ ∈ U ∧ ∀ θ ∈ U, Φ θ = Φ θ₀ → θ = θ₀ :=
  exists_open_nhds_eq_of_hasStrictFDerivAt_injective
    (hΦ.hasStrictFDerivAt_fderiv one_ne_zero) hinj

/-- Local parameter uniqueness for `multiTimeIdentificationMap` at $\theta_0$ when the Jacobian
$D_\theta \Phi(\theta_0; Y^*)$ is injective. -/
theorem exists_open_nhds_eq_of_multiTimeIdentificationMap
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Y : Fin J → EuclideanSpace ℝ (Fin m)} {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hΦ : ContDiffAt ℝ 1 (multiTimeIdentificationMap h Y) θ₀)
    (hinj : Function.Injective (fderiv ℝ (multiTimeIdentificationMap h Y) θ₀)) :
    ∃ U ∈ 𝓝 θ₀, IsOpen U ∧ θ₀ ∈ U ∧ ∀ θ ∈ U,
      multiTimeIdentificationMap h Y θ = multiTimeIdentificationMap h Y θ₀ → θ = θ₀ :=
  exists_open_nhds_eq_of_contDiffAt_injective_fderiv hΦ hinj

/-- Full-rank criterion $\mathrm{rank}\, D_\theta \Phi(\theta_0; Y^*) = p$ for local parameter
uniqueness of `multiTimeIdentificationMap`. -/
theorem exists_open_nhds_eq_of_multiTimeIdentificationMap_rank
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Y : Fin J → EuclideanSpace ℝ (Fin m)} {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hΦ : ContDiffAt ℝ 1 (multiTimeIdentificationMap h Y) θ₀)
    (hrank : Module.finrank ℝ
      (LinearMap.range (fderiv ℝ (multiTimeIdentificationMap h Y) θ₀).toLinearMap) = p) :
    ∃ U ∈ 𝓝 θ₀, IsOpen U ∧ θ₀ ∈ U ∧ ∀ θ ∈ U,
      multiTimeIdentificationMap h Y θ = multiTimeIdentificationMap h Y θ₀ → θ = θ₀ :=
  exists_open_nhds_eq_of_multiTimeIdentificationMap hΦ
    ((finrank_range_eq_iff_injective _).mp hrank)

/-- Square-system ($J = p$) nonzero-determinant criterion $\det D_\theta \Phi(\theta_0) \ne 0$ for
local uniqueness on an open neighborhood $U$ of $\theta_0$. -/
theorem exists_open_nhds_eq_of_contDiffAt_det_fderiv_ne_zero
    {Φ : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hΦ : ContDiffAt ℝ 1 Φ θ₀) (hdet : LinearMap.det (fderiv ℝ Φ θ₀).toLinearMap ≠ 0) :
    ∃ U ∈ 𝓝 θ₀, IsOpen U ∧ θ₀ ∈ U ∧ ∀ θ ∈ U, Φ θ = Φ θ₀ → θ = θ₀ :=
  exists_open_nhds_eq_of_contDiffAt_injective_fderiv hΦ
    ((det_toLinearMap_ne_zero_iff_injective _).mp hdet)

/-- Square-system ($J = p$) nonzero-determinant criterion for local parameter uniqueness of
`multiTimeIdentificationMap`. -/
theorem exists_open_nhds_eq_of_multiTimeIdentificationMap_det_ne_zero
    {h : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p) → ℝ}
    {Y : Fin p → EuclideanSpace ℝ (Fin m)} {θ₀ : EuclideanSpace ℝ (Fin p)}
    (hΦ : ContDiffAt ℝ 1 (multiTimeIdentificationMap h Y) θ₀)
    (hdet : LinearMap.det (fderiv ℝ (multiTimeIdentificationMap h Y) θ₀).toLinearMap ≠ 0) :
    ∃ U ∈ 𝓝 θ₀, IsOpen U ∧ θ₀ ∈ U ∧ ∀ θ ∈ U,
      multiTimeIdentificationMap h Y θ = multiTimeIdentificationMap h Y θ₀ → θ = θ₀ :=
  exists_open_nhds_eq_of_contDiffAt_det_fderiv_ne_zero hΦ hdet

end MultiTimeIdentification

/-! ### Sections 2.2 and 2.3: Inverse-Map Stability and Practical Identifiability (ARE) -/

section InverseStabilityAndPracticalIdentifiability

variable {p q M : ℕ}

/-- The parameter-to-observation map $\mathrm{obs} : \mathbb{R}^p \to \mathcal{B}$ has a stable
inverse on $\Theta \subseteq \mathbb{R}^p$ with modulus of continuity $\omega : \mathbb{R} \to
\mathbb{R}$ if $\omega(0) = 0$, $\omega$ is continuous at $0$, and
$\|\theta_1 - \theta_2\| \le \omega(\|\mathrm{obs}(\theta_1) - \mathrm{obs}(\theta_2)\|)$ for all
$\theta_1, \theta_2 \in \Theta$. -/
def IsInverseMapStableWith {B : Type*} [SeminormedAddCommGroup B]
    (Θ : Set (EuclideanSpace ℝ (Fin p))) (obs : EuclideanSpace ℝ (Fin p) → B)
    (ω : ℝ → ℝ) : Prop :=
  ω 0 = 0 ∧ ContinuousAt ω 0 ∧ ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ‖θ₁ - θ₂‖ ≤ ω ‖obs θ₁ - obs θ₂‖
theorem isInverseMapStableWith_def {B : Type*} [SeminormedAddCommGroup B]
    (Θ : Set (EuclideanSpace ℝ (Fin p))) (obs : EuclideanSpace ℝ (Fin p) → B) (ω : ℝ → ℝ) :
    IsInverseMapStableWith Θ obs ω =
      (ω 0 = 0 ∧ ContinuousAt ω 0 ∧ ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ‖θ₁ - θ₂‖ ≤ ω ‖obs θ₁ - obs θ₂‖) := rfl
@[simp, grind =]
theorem isInverseMapStableWith_iff {B : Type*} [SeminormedAddCommGroup B]
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {obs : EuclideanSpace ℝ (Fin p) → B} {ω : ℝ → ℝ} :
    IsInverseMapStableWith Θ obs ω ↔
      ω 0 = 0 ∧ ContinuousAt ω 0 ∧ ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ‖θ₁ - θ₂‖ ≤ ω ‖obs θ₁ - obs θ₂‖ := Iff.rfl

/-- Modulus-of-continuity stability of the inverse map implies injectivity of $\mathrm{obs}$ on
$\Theta$. -/
theorem IsInverseMapStableWith.injOn {B : Type*} [SeminormedAddCommGroup B]
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {obs : EuclideanSpace ℝ (Fin p) → B} {ω : ℝ → ℝ}
    (h : IsInverseMapStableWith Θ obs ω) : Set.InjOn obs Θ := fun θ₁ hθ₁ θ₂ hθ₂ heq ↦ by
  have hle := h.2.2 θ₁ hθ₁ θ₂ hθ₂
  rw [heq, sub_self, norm_zero, h.1] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))

/-- Quantitative uniform continuity of the data-to-parameter inverse map on $\Theta$: for every
$\varepsilon > 0$ there exists $\delta > 0$ such that observation discrepancy below $\delta$
forces parameter error below $\varepsilon$. -/
theorem IsInverseMapStableWith.exists_pos_norm_sub_lt {B : Type*} [SeminormedAddCommGroup B]
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {obs : EuclideanSpace ℝ (Fin p) → B} {ω : ℝ → ℝ}
    (h : IsInverseMapStableWith Θ obs ω) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ‖obs θ₁ - obs θ₂‖ < δ → ‖θ₁ - θ₂‖ < ε := by
  obtain ⟨δ, hδ, hω⟩ := Metric.continuousAt_iff.mp h.2.1 ε hε
  refine ⟨δ, hδ, fun θ₁ hθ₁ θ₂ hθ₂ hlt ↦ (h.2.2 θ₁ hθ₁ θ₂ hθ₂).trans_lt ?_⟩
  have hdist : |ω ‖obs θ₁ - obs θ₂‖ - 0| < ε := by
    rw [← h.1, ← Real.dist_eq]; exact hω (by simpa [Real.dist_eq] using hlt)
  exact (le_abs_self _).trans_lt (by simpa using hdist)

/-- When observations on $I$ take values in a seminormed space $\mathcal{B}$ of curves on $I$,
inverse-map stability on $\Theta$ implies global structural identifiability on $\Theta$. -/
theorem IsInverseMapStableWith.isStructurallyGloballyIdentifiable {B : Type*}
    [SeminormedAddCommGroup B] {I : Set ℝ} [FunLike B I (EuclideanSpace ℝ (Fin q))]
    {Θ : Set (EuclideanSpace ℝ (Fin p))} {obs : EuclideanSpace ℝ (Fin p) → B}
    {O : EuclideanSpace ℝ (Fin p) → ℝ → EuclideanSpace ℝ (Fin q)} {ω : ℝ → ℝ}
    (h : IsInverseMapStableWith Θ obs ω) (hcompat : ∀ θ ∈ Θ, ∀ t : I, O θ t = obs θ t) :
    IsStructurallyGloballyIdentifiable Θ I O := by
  refine isStructurallyGloballyIdentifiable_of_injOn fun θ₁ hθ₁ θ₂ hθ₂ hrest ↦
    h.injOn hθ₁ hθ₂ (DFunLike.ext _ _ fun t ↦ ?_)
  rw [← hcompat θ₁ hθ₁ t, ← hcompat θ₂ hθ₂ t]; exact congr_fun hrest t

/-- Percentage average relative error (ARE) of $M$ Monte Carlo parameter estimates
$(\theta_j)_{j=1}^M$ relative to the true $k$-th parameter coordinate $\theta^{*(k)}$. -/
noncomputable def avgRelativeError (θTrue : EuclideanSpace ℝ (Fin p))
    (θEst : Fin M → EuclideanSpace ℝ (Fin p)) (k : Fin p) : ℝ :=
  (100 / (M : ℝ)) * ∑ j : Fin M, |θTrue k - θEst j k| / |θTrue k|
theorem avgRelativeError_def :
    avgRelativeError (p := p) (M := M) =
      fun θTrue θEst k ↦ (100 / (M : ℝ)) * ∑ j : Fin M, |θTrue k - θEst j k| / |θTrue k| := rfl
@[simp, grind =]
theorem avgRelativeError_apply (θTrue : EuclideanSpace ℝ (Fin p))
    (θEst : Fin M → EuclideanSpace ℝ (Fin p)) (k : Fin p) :
    avgRelativeError θTrue θEst k =
      (100 / (M : ℝ)) * ∑ j : Fin M, |θTrue k - θEst j k| / |θTrue k| := rfl

/-- Average relative error is always nonnegative. -/
theorem avgRelativeError_nonneg (θTrue : EuclideanSpace ℝ (Fin p))
    (θEst : Fin M → EuclideanSpace ℝ (Fin p)) (k : Fin p) :
    0 ≤ avgRelativeError θTrue θEst k :=
  mul_nonneg (div_nonneg (by norm_num) (Nat.cast_nonneg M))
    (Finset.sum_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) (abs_nonneg _))

/-- For $M > 0$ replicates and nonzero true coordinate $\theta^{*(k)} \ne 0$, the average relative
error vanishes if and only if every replicate recovers $\theta^{*(k)}$ exactly. -/
theorem avgRelativeError_eq_zero_iff (hM : 0 < M)
    {θTrue : EuclideanSpace ℝ (Fin p)} {θEst : Fin M → EuclideanSpace ℝ (Fin p)}
    {k : Fin p} (hθ : θTrue k ≠ 0) :
    avgRelativeError θTrue θEst k = 0 ↔ ∀ j : Fin M, θEst j k = θTrue k := by
  have hM' : (100 : ℝ) / (M : ℝ) ≠ 0 := div_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hM.ne')
  have habs : 0 < |θTrue k| := abs_pos.mpr hθ
  rw [avgRelativeError_apply, mul_eq_zero, or_iff_right hM',
    Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ div_nonneg (abs_nonneg _) (abs_nonneg _)]
  refine forall_congr' fun j ↦ ?_
  rw [iff_true_intro (Finset.mem_univ j), true_imp_iff, div_eq_zero_iff,
    or_iff_left habs.ne', abs_eq_zero, sub_eq_zero, eq_comm]

/-- Practical identifiability of the $k$-th parameter component at noise threshold $\varepsilon$
across $M > 0$ Monte Carlo replicates for a nonzero true parameter $\theta^{*(k)} \ne 0$: the
average relative error does not exceed $\varepsilon$. -/
def IsPracticallyIdentifiableAt (θTrue : EuclideanSpace ℝ (Fin p))
    (θEst : Fin M → EuclideanSpace ℝ (Fin p)) (ε : ℝ) (k : Fin p) : Prop :=
  0 < M ∧ θTrue k ≠ 0 ∧ avgRelativeError θTrue θEst k ≤ ε
theorem isPracticallyIdentifiableAt_def (θTrue : EuclideanSpace ℝ (Fin p))
    (θEst : Fin M → EuclideanSpace ℝ (Fin p)) (ε : ℝ) (k : Fin p) :
    IsPracticallyIdentifiableAt θTrue θEst ε k =
      (0 < M ∧ θTrue k ≠ 0 ∧ avgRelativeError θTrue θEst k ≤ ε) := rfl
@[simp, grind =]
theorem isPracticallyIdentifiableAt_iff {θTrue : EuclideanSpace ℝ (Fin p)}
    {θEst : Fin M → EuclideanSpace ℝ (Fin p)} {ε : ℝ} {k : Fin p} :
    IsPracticallyIdentifiableAt θTrue θEst ε k ↔
      0 < M ∧ θTrue k ≠ 0 ∧ avgRelativeError θTrue θEst k ≤ ε := Iff.rfl

/-- Practical identifiability at threshold $\varepsilon = 0$ holds if and only if $M > 0$,
$\theta^{*(k)} \ne 0$, and every Monte Carlo estimate equals $\theta^{*(k)}$. -/
theorem isPracticallyIdentifiableAt_zero_iff {θTrue : EuclideanSpace ℝ (Fin p)}
    {θEst : Fin M → EuclideanSpace ℝ (Fin p)} {k : Fin p} :
    IsPracticallyIdentifiableAt θTrue θEst 0 k ↔
      0 < M ∧ θTrue k ≠ 0 ∧ ∀ j : Fin M, θEst j k = θTrue k := by
  rw [isPracticallyIdentifiableAt_iff]
  refine and_congr_right fun hM ↦ and_congr_right fun hθ ↦
    ⟨fun hle ↦ (avgRelativeError_eq_zero_iff hM hθ).mp
      (le_antisymm hle (avgRelativeError_nonneg θTrue θEst k)),
      fun hall ↦ ((avgRelativeError_eq_zero_iff hM hθ).mpr hall).le⟩

end InverseStabilityAndPracticalIdentifiability

/-! ### Sections 3.1 and 3.2: Continuous Data Assimilation, Determining Operators, Delayed Cost -/

section NudgingAndDelayedCost

variable {n p q : ℕ}

/-- Right-hand side $F(\tilde{x}, \theta) + \mathcal{B}(\mathcal{O}(t) - H\tilde{x})$ of the
general continuous data-assimilation (nudged) system driven by observations $\mathcal{O}(t) \in
\mathbb{R}^q$ through linear observation operator $H : \mathbb{R}^n \to_L \mathbb{R}^q$ and linear
feedback operator $\mathcal{B} : \mathbb{R}^q \to_L \mathbb{R}^n$. -/
def generalNudgedField
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (obs : ℝ → EuclideanSpace ℝ (Fin q)) (θ : EuclideanSpace ℝ (Fin p))
    (t : ℝ) (xTilde : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  F xTilde θ + B (obs t - H xTilde)
theorem generalNudgedField_def :
    generalNudgedField (n := n) (p := p) (q := q) =
      fun F B H obs θ t xTilde ↦ F xTilde θ + B (obs t - H xTilde) := rfl
@[simp, grind =]
theorem generalNudgedField_apply
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (obs : ℝ → EuclideanSpace ℝ (Fin q)) (θ : EuclideanSpace ℝ (Fin p))
    (t : ℝ) (xTilde : EuclideanSpace ℝ (Fin n)) :
    generalNudgedField F B H obs θ t xTilde = F xTilde θ + B (obs t - H xTilde) := rfl

/-- Under noise-free linear observations $\mathcal{O}(t) = H x(t)$, the nudging feedback acts
linearly on the state synchronization error $x(t) - \tilde{x}$. -/
theorem generalNudgedField_linearObs
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (B : EuclideanSpace ℝ (Fin q) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (x : ℝ → EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p))
    (t : ℝ) (xTilde : EuclideanSpace ℝ (Fin n)) :
    generalNudgedField F B H (fun s ↦ H (x s)) θ t xTilde =
      F xTilde θ + B (H (x t - xTilde)) := by rw [generalNudgedField_apply, ← H.map_sub]

/-- Self-adjointness $P^\top = P$ of the orthogonal projection $P = K.\mathrm{starProjection}$
onto a subspace $K \le \mathbb{R}^n$. -/
theorem starProjection_adjoint_eq_self (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    ContinuousLinearMap.adjoint K.starProjection = K.starProjection :=
  (isSelfAdjoint_starProjection K).star_eq

/-- Idempotence $P \circ P = P$ of the orthogonal projection $P = K.\mathrm{starProjection}$ onto
a subspace $K \le \mathbb{R}^n$. -/
theorem starProjection_comp_self (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    K.starProjection.comp K.starProjection = K.starProjection :=
  Submodule.starProjection_comp_starProjection_of_le le_rfl

/-- Orthogonal projection factorization $P^\top P = P$ on $\mathbb{R}^n$. -/
theorem starProjection_adjoint_comp_self (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    (ContinuousLinearMap.adjoint K.starProjection).comp K.starProjection = K.starProjection := by
  rw [starProjection_adjoint_eq_self, starProjection_comp_self]

/-- Orthogonal projection feedback identity: for $P = K.\mathrm{starProjection}$ and gain
$\mathcal{B} = \mu P$, $\mathcal{B}(P x(t) - P \tilde{x}(t)) = \mu P(x(t) - \tilde{x}(t))$. -/
theorem starProjection_feedback_sub (K : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (μ : ℝ) (x xTilde : ℝ → EuclideanSpace ℝ (Fin n)) (t : ℝ) :
    (μ • K.starProjection) (K.starProjection (x t) - K.starProjection (xTilde t)) =
      μ • K.starProjection (x t - xTilde t) := by
  rw [smul_apply, ← map_sub, ← ContinuousLinearMap.comp_apply, starProjection_comp_self]

/-- Specialization of `generalNudgedField` when the observation operator is an orthogonal
projection $P = K.\mathrm{starProjection}$ and the feedback is $\mathcal{B} = \mu P^\top$. -/
theorem generalNudgedField_starProjection
    (F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin n))
    (K : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (μ : ℝ)
    (x xTilde : ℝ → EuclideanSpace ℝ (Fin n)) (θ : EuclideanSpace ℝ (Fin p)) (t : ℝ) :
    generalNudgedField F (μ • ContinuousLinearMap.adjoint K.starProjection) K.starProjection
        (fun s ↦ K.starProjection (x s)) θ t (xTilde t) =
      F (xTilde t) θ + μ • K.starProjection (x t - xTilde t) := by
  rw [generalNudgedField_apply, starProjection_adjoint_eq_self, starProjection_feedback_sub]

/-- A continuous linear observation operator $H : \mathbb{R}^n \to_L \mathbb{R}^q$ is determining
for a flow $S : \mathbb{R} \to \mathbb{R}^n \to \mathbb{R}^n$ if $\|H(S(t)u_0 - S(t)v_0)\| \to 0$
as $t \to +\infty$ implies $\|S(t)u_0 - S(t)v_0\| \to 0$ for all $u_0, v_0 \in \mathbb{R}^n$. -/
def IsDeterminingLinearOperator
    (S : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin q)) : Prop :=
  ∀ u₀ v₀ : EuclideanSpace ℝ (Fin n),
    Filter.Tendsto (fun t ↦ ‖H (S t u₀ - S t v₀)‖) Filter.atTop (𝓝 0) →
      Filter.Tendsto (fun t ↦ ‖S t u₀ - S t v₀‖) Filter.atTop (𝓝 0)
theorem isDeterminingLinearOperator_def :
    IsDeterminingLinearOperator (n := n) (q := q) = fun S H ↦ ∀ u₀ v₀ : EuclideanSpace ℝ (Fin n),
      Filter.Tendsto (fun t ↦ ‖H (S t u₀ - S t v₀)‖) Filter.atTop (𝓝 0) →
        Filter.Tendsto (fun t ↦ ‖S t u₀ - S t v₀‖) Filter.atTop (𝓝 0) := rfl
@[simp, grind =]
theorem isDeterminingLinearOperator_iff
    {S : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin q)} :
    IsDeterminingLinearOperator S H ↔ ∀ u₀ v₀ : EuclideanSpace ℝ (Fin n),
      Filter.Tendsto (fun t ↦ ‖H (S t u₀ - S t v₀)‖) Filter.atTop (𝓝 0) →
        Filter.Tendsto (fun t ↦ ‖S t u₀ - S t v₀‖) Filter.atTop (𝓝 0) := Iff.rfl

/-- `IsDeterminingLinearOperator` coincides with `Dynamics.Semigroup.IsDeterminingObserver` on the
full state space `Set.univ`. -/
theorem isDeterminingLinearOperator_iff_isDeterminingObserver
    {S : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin q)} :
    IsDeterminingLinearOperator S H ↔ Dynamics.Semigroup.IsDeterminingObserver S Set.univ H := by
  rw [isDeterminingLinearOperator_iff, Dynamics.Semigroup.isDeterminingObserver_iff]
  refine forall₂_congr fun u₀ v₀ ↦ ?_
  simp only [Set.mem_univ, forall_true_left, dist_eq_norm, ← map_sub]

/-- Time-delayed, time-averaged squared observation-mismatch cost functional
$C = \frac{1}{T} \int_\tau^{\tau + T} \|\mathcal{O}(t) - H\tilde{x}(t)\|^2\,dt$ over window
$[\tau, \tau + T]$. -/
noncomputable def generalDelayedCost
    (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (obs : ℝ → EuclideanSpace ℝ (Fin q)) (xTilde : ℝ → EuclideanSpace ℝ (Fin n)) (τ T : ℝ) : ℝ :=
  (1 / T) * ∫ t in τ..(τ + T), ‖obs t - H (xTilde t)‖ ^ 2
theorem generalDelayedCost_def :
    generalDelayedCost (n := n) (q := q) = fun H obs xTilde τ T ↦
      (1 / T) * ∫ t in τ..(τ + T), ‖obs t - H (xTilde t)‖ ^ 2 := rfl
@[simp, grind =]
theorem generalDelayedCost_apply (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (obs : ℝ → EuclideanSpace ℝ (Fin q)) (xTilde : ℝ → EuclideanSpace ℝ (Fin n)) (τ T : ℝ) :
    generalDelayedCost H obs xTilde τ T =
      (1 / T) * ∫ t in τ..(τ + T), ‖obs t - H (xTilde t)‖ ^ 2 := rfl

/-- For positive averaging window $T > 0$, `generalDelayedCost` is nonnegative. -/
theorem generalDelayedCost_nonneg (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin q))
    (obs : ℝ → EuclideanSpace ℝ (Fin q))
    (xTilde : ℝ → EuclideanSpace ℝ (Fin n)) (τ : ℝ) {T : ℝ} (hT : 0 < T) :
    0 ≤ generalDelayedCost H obs xTilde τ T :=
  mul_nonneg (one_div_pos.mpr hT).le
    (intervalIntegral.integral_nonneg (by linarith) fun _ _ ↦ sq_nonneg _)

private lemma eq_zero_on_Icc_of_ae_restrict_Ioc {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hae : f =ᵐ[MeasureTheory.volume.restrict (Set.Ioc a b)] 0) :
    ∀ t ∈ Set.Icc a b, f t = 0 := by
  intro t₀ ht₀
  by_contra hne
  obtain ⟨δ, hδ, hcont⟩ :=
    Metric.continuousOn_iff.mp hf t₀ ht₀ (|f t₀| / 2) (half_pos (abs_pos.mpr hne))
  let l := max a (t₀ - δ / 2)
  let r := min b (t₀ + δ / 2)
  have hlr : l < r := by
    simp only [l, r, lt_min_iff, max_lt_iff]
    exact ⟨⟨hab, by linarith [ht₀.2]⟩, ⟨by linarith [ht₀.1], by linarith⟩⟩
  have hsub : Set.Ioc l r ⊆ Set.Ioc a b ∩ {s | f s ≠ 0} := fun s hs ↦ by
    have hsa : a < s := (le_max_left _ _).trans_lt hs.1
    have hsb : s ≤ b := hs.2.trans (min_le_left _ _)
    refine ⟨⟨hsa, hsb⟩, fun hfs ↦ ?_⟩
    have hdist : dist s t₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [(le_max_right a (t₀ - δ / 2)).trans_lt hs.1],
        by linarith [hs.2.trans (min_le_right b (t₀ + δ / 2))]⟩
    have hlt := hcont s ⟨hsa.le, hsb⟩ hdist
    rw [Real.dist_eq, hfs, zero_sub, abs_neg] at hlt
    linarith [abs_pos.mpr hne]
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc] at hae
  have hcompl : Set.Ioc a b ∩ {s | f s ≠ 0} ⊆ {s | ¬(s ∈ Set.Ioc a b → f s = 0)} :=
    fun s ⟨hs1, hs2⟩ h ↦ hs2 (h hs1)
  have hvol : MeasureTheory.volume (Set.Ioc l r) = 0 :=
    measure_mono_null hsub (measure_mono_null hcompl (ae_iff.mp hae))
  rw [Real.volume_Ioc, ENNReal.ofReal_eq_zero] at hvol
  linarith

/-- For $T > 0$ and continuous curves $\mathrm{obs}$ and $\tilde{x}$ on $[\tau, \tau + T]$,
`generalDelayedCost` vanishes iff $H\tilde{x}(t) = \mathrm{obs}(t)$ on $[\tau, \tau + T]$. -/
theorem generalDelayedCost_eq_zero_iff
    {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin q)}
    {obs : ℝ → EuclideanSpace ℝ (Fin q)} {xTilde : ℝ → EuclideanSpace ℝ (Fin n)} {τ T : ℝ}
    (hT : 0 < T) (hobs : ContinuousOn obs (Set.Icc τ (τ + T)))
    (hx : ContinuousOn xTilde (Set.Icc τ (τ + T))) :
    generalDelayedCost H obs xTilde τ T = 0 ↔
      ∀ t ∈ Set.Icc τ (τ + T), H (xTilde t) = obs t := by
  let f : ℝ → ℝ := fun t ↦ ‖obs t - H (xTilde t)‖ ^ 2
  have hle : τ ≤ τ + T := by linarith
  have hf_cont : ContinuousOn f (Set.Icc τ (τ + T)) :=
    ((hobs.sub (H.continuous.comp_continuousOn hx)).norm).pow 2
  refine ⟨fun hzero t ht ↦ ?_, fun hmatch ↦ ?_⟩
  · rw [generalDelayedCost_apply, mul_eq_zero, or_iff_right (one_div_ne_zero hT.ne')] at hzero
    have hae : f =ᵐ[MeasureTheory.volume.restrict (Set.Ioc τ (τ + T))] 0 :=
      (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hle
        (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
        (hf_cont.intervalIntegrable_of_Icc hle)).mp hzero
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
      (eq_zero_on_Icc_of_ae_restrict_Ioc (by linarith) hf_cont hae t ht)))).symm
  · rw [generalDelayedCost_apply, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ))
      (by rw [Set.uIcc_of_le hle]; intro t ht; simp [hmatch t ht]),
      intervalIntegral.integral_zero, mul_zero]

end NudgingAndDelayedCost

/-! ### Intended-Domain Benchmarks for Local, Global, and Failed Structural Identifiability -/

section Benchmarks

/-- Scalar quadratic parameter-to-output map $\mathcal{O}_\theta(t) = (\theta_0)^2$. -/
def quadParamObs (θ : EuclideanSpace ℝ (Fin 1)) (_t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ (θ 0) ^ 2
theorem quadParamObs_def : quadParamObs = fun θ _t ↦ WithLp.toLp 2 fun _ ↦ (θ 0) ^ 2 := rfl
@[simp, grind =]
theorem quadParamObs_apply (θ : EuclideanSpace ℝ (Fin 1)) (t : ℝ) (i : Fin 1) :
    quadParamObs θ t i = (θ 0) ^ 2 := rfl

/-- `quadParamObs` arises as the trajectory output of $\dot{x} = 0$, $x(0) = 0$, $g(x,\theta) =
\theta^2$. -/
theorem isParamTrajectoryOutput_quadParamObs (I : Set ℝ) (θ : EuclideanSpace ℝ (Fin 1)) :
    IsParamTrajectoryOutput (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      (fun _ θ' ↦ WithLp.toLp 2 fun _ ↦ (θ' 0) ^ 2) 0 I θ (fun _ ↦ 0) (quadParamObs θ) :=
  ⟨rfl, fun t _ ↦ hasDerivWithinAt_const t I 0, fun _ _ ↦ rfl⟩

/-- On $\Theta = \mathbb{R}^1$ and $I = [0, 1]$, $\mathcal{O}_\theta(t) = \theta^2$ is
structurally locally identifiable: away from $\{0\}$, each $\theta_1$ has a sign-preserving open
ball on which $\theta_2^2 = \theta_1^2$ forces $\theta_2 = \theta_1$. -/
theorem isStructurallyLocallyIdentifiable_quadParamObs :
    IsStructurallyLocallyIdentifiable Set.univ (Set.Icc (0 : ℝ) 1) quadParamObs := by
  intro i; fin_cases i; rw [isStructurallyLocallyIdentifiableAt_iff]
  have hae : ∀ᵐ θ₁ : EuclideanSpace ℝ (Fin 1) ∂MeasureTheory.volume, θ₁ ≠ 0 := by
    have hset : {θ₁ : EuclideanSpace ℝ (Fin 1) | ¬ θ₁ ≠ 0} = {0} := by ext θ; simp
    exact ae_iff.mpr (hset ▸ measure_singleton 0)
  filter_upwards [hae] with θ₁ hθ₁ _
  have hθ₁0 : θ₁ 0 ≠ 0 := fun h0 ↦ hθ₁ (by ext j; fin_cases j; exact h0)
  refine ⟨Metric.ball θ₁ |θ₁ 0|, Metric.ball_mem_nhds θ₁ (abs_pos.mpr hθ₁0), fun θ₂ hθ₂ hO ↦ ?_⟩
  have hsq : (θ₁ 0) ^ 2 = (θ₂ 0) ^ 2 := by
    simpa using congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) (hO 0 ⟨le_rfl, zero_le_one⟩)
  have hdist : ‖θ₂ - θ₁‖ < |θ₁ 0| := by simpa [dist_eq_norm] using Metric.mem_ball.mp hθ₂.2
  have hball : |θ₂ 0 - θ₁ 0| < |θ₁ 0| := (PiLp.norm_apply_le (θ₂ - θ₁) 0).trans_lt hdist
  have hsum_ne : θ₂ 0 + θ₁ 0 ≠ 0 := fun hsum ↦ by
    have heq : θ₂ 0 - θ₁ 0 = -(2 * θ₁ 0) := by linarith
    rw [heq, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hball
    linarith [abs_pos.mpr hθ₁0]
  have hmul : (θ₂ 0 - θ₁ 0) * (θ₂ 0 + θ₁ 0) = 0 := by linarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hsum_ne)

/-- On $\Theta = \mathbb{R}^1$ and $I = [0, 1]$, $\mathcal{O}_\theta(t) = \theta^2$ is not
structurally globally identifiable since $\{\theta_1 \mid \theta_1^{(0)} > 0\}$ has positive
Lebesgue measure and $-\theta_1 \ne \theta_1$ yields the same output. -/
theorem not_isStructurallyGloballyIdentifiable_quadParamObs :
    ¬ IsStructurallyGloballyIdentifiable Set.univ (Set.Icc (0 : ℝ) 1) quadParamObs := by
  intro hglob
  have hnull := ae_iff.mp (isStructurallyGloballyIdentifiableAt_iff.mp (hglob 0))
  let U : Set (EuclideanSpace ℝ (Fin 1)) := {θ | 0 < θ 0}
  have hUopen : IsOpen U := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)
  have hUne : U.Nonempty := ⟨WithLp.toLp 2 fun _ ↦ 1, by simp [U]⟩
  have hsub : U ⊆ {θ₁ | ¬(θ₁ ∈ Set.univ → ∀ θ₂ ∈ Set.univ,
      (∀ t ∈ Set.Icc (0 : ℝ) 1, quadParamObs θ₁ t = quadParamObs θ₂ t) → θ₂ 0 = θ₁ 0)} := by
    intro θ₁ hθ₁ hgood
    have h1 : 0 < θ₁ 0 := hθ₁
    have heq : (-θ₁) 0 = θ₁ 0 := hgood (Set.mem_univ θ₁) (-θ₁) (Set.mem_univ _) fun _ _ ↦ by
      ext j; fin_cases j; simp
    simp only [PiLp.neg_apply] at heq; linarith
  exact (hUopen.measure_ne_zero MeasureTheory.volume hUne) (measure_mono_null hsub hnull)

/-- Additive output $\mathcal{O}_{(\theta_1, \theta_2)}(t) = \theta_1 + \theta_2$. -/
def sumParamObs (θ : EuclideanSpace ℝ (Fin 2)) (_t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ θ 0 + θ 1
theorem sumParamObs_def : sumParamObs = fun θ _t ↦ WithLp.toLp 2 fun _ ↦ θ 0 + θ 1 := rfl
@[simp, grind =]
theorem sumParamObs_apply (θ : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 1) :
    sumParamObs θ t i = θ 0 + θ 1 := rfl

/-- `sumParamObs` arises as the trajectory output of $\dot{x} = 0$, $x(0) = 0$, $g(x,\theta) =
\theta_0 + \theta_1$. -/
theorem isParamTrajectoryOutput_sumParamObs (I : Set ℝ) (θ : EuclideanSpace ℝ (Fin 2)) :
    IsParamTrajectoryOutput (fun _ _ ↦ (0 : EuclideanSpace ℝ (Fin 1)))
      (fun _ θ' ↦ WithLp.toLp 2 fun _ ↦ θ' 0 + θ' 1) 0 I θ (fun _ ↦ 0) (sumParamObs θ) :=
  ⟨rfl, fun t _ ↦ hasDerivWithinAt_const t I 0, fun _ _ ↦ rfl⟩

/-- On $\Theta = \mathbb{R}^2$ and any $I \subseteq \mathbb{R}$, $\mathcal{O}_{(\theta_1,
\theta_2)}(t) = \theta_1 + \theta_2$ is structurally non-identifiable: every neighborhood of every
$\theta$ contains $(\theta_1 + \delta, \theta_2 - \delta)$ with identical output and distinct
first coordinate. -/
theorem isStructurallyNonIdentifiable_sumParamObs (I : Set ℝ) :
    IsStructurallyNonIdentifiable Set.univ I sumParamObs := by
  refine ⟨0, fun hloc ↦ ?_⟩
  have hnull := ae_iff.mp (isStructurallyLocallyIdentifiableAt_iff.mp hloc)
  have hsub : (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ⊆ {θ₁ | ¬(θ₁ ∈ Set.univ →
      ∃ B ∈ 𝓝 θ₁, ∀ θ₂ ∈ Set.univ ∩ B, (∀ t ∈ I, sumParamObs θ₁ t = sumParamObs θ₂ t) →
        θ₂ 0 = θ₁ 0)} := by
    intro θ₁ _ hgood
    obtain ⟨B, hB, hBuniq⟩ := hgood (Set.mem_univ θ₁)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hB
    let v : EuclideanSpace ℝ (Fin 2) := !₂[r / 3, -(r / 3)]
    have hvnorm : ‖v‖ < r := by
      have hsq : ‖v‖ ^ 2 = 2 * (r / 3) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [v, abs_of_pos hr]; ring
      nlinarith [norm_nonneg v, sq_pos_of_pos hr]
    have hmem : θ₁ + v ∈ Set.univ ∩ B :=
      ⟨Set.mem_univ _, hball (by simpa [dist_eq_norm] using hvnorm)⟩
    have hsame : ∀ t ∈ I, sumParamObs θ₁ t = sumParamObs (θ₁ + v) t := fun _ _ ↦ by
      ext j; fin_cases j; simp [v]; ring
    have heq := hBuniq (θ₁ + v) hmem hsame
    simp only [PiLp.add_apply, v, Matrix.cons_val_zero] at heq; linarith
  exact (isOpen_univ.measure_ne_zero MeasureTheory.volume Set.univ_nonempty)
    (measure_mono_null hsub hnull)

end Benchmarks

end Papers.arxiv_2606_29291
