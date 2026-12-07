module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feida Jiang and Haokun Sui,
   "Near Field Refraction Problem With Loss of Energy in Negative Refractive Index Material",
   arXiv:2603.10483 (v1), https://arxiv.org/abs/2603.10483 (2026). Original paper copyright (c)
   2026 Feida Jiang and Haokun Sui, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2603_10483.Defs
public import Papers.arxiv_2603_10483.SnellLaw
public import Papers.arxiv_2603_10483.SphereRegularity

/-!
# Fresnel Coefficients, Refractor Measure, and Weak Solution Definitions

This module defines the critical $\kappa = -1$ semi-hyperboloid refractors, the singular set and
canonical unit normal of a radial refractor, the Fresnel reflection and transmission coefficients,
the refractor measure $G_{\mathcal{R}}$, the weak solution predicates with energy loss, and the
discrete polyhedral-oval envelopes from Sections 4, 5, and 6 of Feida Jiang and Haokun Sui, *Near
Field Refraction Problem With Loss of Energy in Negative Refractive Index Material*,
`arXiv:2603.10483v1`.

## Main declarations

* `Papers.arxiv_2603_10483.semiHyperboloidProfile`,
  `Papers.arxiv_2603_10483.semiHyperboloid`,
  `Papers.arxiv_2603_10483.IsSupportingSemiHyperboloid`,
  `Papers.arxiv_2603_10483.IsNearFieldRefractorEqNegOne`: refracting semi-hyperboloids
  $\mathcal{E}(P, b)$ and near-field refractors for the critical case $\kappa = -1$.
* `Papers.arxiv_2603_10483.refractorSingularSet`,
  `Papers.arxiv_2603_10483.refractorUnitNormal`,
  `Papers.arxiv_2603_10483.snellRefractedVector`,
  `Papers.arxiv_2603_10483.refractedRayDir`: singular set, outward unit normal, and refracted ray
  direction of a radial refractor.
* `Papers.arxiv_2603_10483.fresnelP`, `Papers.arxiv_2603_10483.fresnelQ`,
  `Papers.arxiv_2603_10483.fresnelPsi`,
  `Papers.arxiv_2603_10483.fresnelReflectionCoeff`,
  `Papers.arxiv_2603_10483.fresnelTransmissionCoeff`,
  `Papers.arxiv_2603_10483.refractorReflection`,
  `Papers.arxiv_2603_10483.refractorTransmission`,
  `Papers.arxiv_2603_10483.fresnelUpperBound`: Fresnel reflection and transmission functions and
  explicit reflection upper bound $C_\varepsilon$.
* `Papers.arxiv_2603_10483.refractorMeasureValLtNegOne`,
  `Papers.arxiv_2603_10483.refractorMeasureValGtNegOne`,
  `Papers.arxiv_2603_10483.IsWeakSolutionLtNegOne`,
  `Papers.arxiv_2603_10483.IsWeakSolutionGtNegOne`,
  `Papers.arxiv_2603_10483.discreteRefractorProfileLtNegOne`,
  `Papers.arxiv_2603_10483.discreteRefractorProfileGtNegOne`: refractor measure values
  $G_{\mathcal{R}}(F)$, weak solutions with energy loss, and discrete oval envelopes.

## Source correspondence

* `(4.9)`, `(4.10)`, `(4.11)`, `Remark 4.1`, `Remark 4.2`:
  `fresnelReflectionCoeff`, `fresnelTransmissionCoeff`, `fresnelP`, `fresnelQ`, `fresnelPsi`,
  `refractorUnitNormal`, `refractedRayDir`, `refractorReflection`, `refractorTransmission`.
* `(5.1)`, `Definition 5.1`, `(5.2)`, `Definition 5.2`:
  `refractorMeasureValLtNegOne`, `refractorMeasureValGtNegOne`, `IsWeakSolutionLtNegOne`,
  `IsWeakSolutionGtNegOne`.
* `(6.2)`, `Remark 6.1`, `(6.9)`, `Remark 6.2`, `Definition 6.1`:
  `discreteRefractorProfileLtNegOne`, `discreteRefractorProfileGtNegOne`,
  `semiHyperboloidProfile`, `semiHyperboloid`, `IsNearFieldRefractorEqNegOne`.
-/

public section

namespace Papers.arxiv_2603_10483

noncomputable section

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

/-! ### Critical case $\kappa = -1$: refracting semi-hyperboloid -/

/-- The radial profile $h_{-1}(x, P, b) = \frac{b^2 - \|P\|^2}{2 (b - \langle x, P \rangle)}$ of
the refracting semi-hyperboloid $\mathcal{E}(P, b)$ for $\kappa = -1$. -/
def semiHyperboloidProfile {n : ℕ} (x P : EuclideanSpace ℝ (Fin n)) (b : ℝ) : ℝ :=
  (b ^ 2 - ‖P‖ ^ 2) / (2 * (b - ⟪x, P⟫_ℝ))

theorem semiHyperboloidProfile_def {n : ℕ} (x P : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    semiHyperboloidProfile x P b = (b ^ 2 - ‖P‖ ^ 2) / (2 * (b - ⟪x, P⟫_ℝ)) := by
  rw [semiHyperboloidProfile]

/-- The refracting semi-hyperboloid $\mathcal{E}(P, b) = \{h_{-1}(x, P, b) x : x \in S^{n-1},\;
\langle x, P \rangle > b\}$ for $\kappa = -1$. -/
def semiHyperboloid {n : ℕ} (P : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    b < ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ ∧
    z = semiHyperboloidProfile (x : EuclideanSpace ℝ (Fin n)) P b •
      (x : EuclideanSpace ℝ (Fin n))}

theorem semiHyperboloid_def {n : ℕ} (P : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    semiHyperboloid P b =
      {z | ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        b < ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ ∧
        z = semiHyperboloidProfile (x : EuclideanSpace ℝ (Fin n)) P b •
          (x : EuclideanSpace ℝ (Fin n))} := by
  rw [semiHyperboloid]

@[simp]
theorem mem_semiHyperboloid_iff {n : ℕ} {P z : EuclideanSpace ℝ (Fin n)} {b : ℝ} :
    z ∈ semiHyperboloid P b ↔
      ∃ x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        b < ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ ∧
        z = semiHyperboloidProfile (x : EuclideanSpace ℝ (Fin n)) P b •
          (x : EuclideanSpace ℝ (Fin n)) := by
  rw [semiHyperboloid]
  rfl

/-- Supporting semi-hyperboloid relation for $\kappa = -1$: $\mathcal{E}(P, b)$ with
$-\|P\| < b < \|P\|$ supports $\mathcal{R} = \{\rho(x)x : x \in \overline{\Omega}\}$ from above at
$\rho(x_0) x_0$ when $\langle x, P \rangle > b$ and $\rho(x) \le h_{-1}(x, P, b)$ on
$\overline{\Omega}$, with $\rho(x_0) = h_{-1}(x_0, P, b)$. -/
def IsSupportingSemiHyperboloid {n : ℕ}
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (P : EuclideanSpace ℝ (Fin n)) (b : ℝ) : Prop :=
  -‖P‖ < b ∧ b < ‖P‖ ∧
    (∀ x ∈ closure Ω, b < ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ) ∧
    (∀ x ∈ closure Ω, ρ x ≤ semiHyperboloidProfile (x : EuclideanSpace ℝ (Fin n)) P b) ∧
    ρ x₀ = semiHyperboloidProfile (x₀ : EuclideanSpace ℝ (Fin n)) P b

theorem isSupportingSemiHyperboloid_def {n : ℕ}
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    (P : EuclideanSpace ℝ (Fin n)) (b : ℝ) :
    IsSupportingSemiHyperboloid Ω ρ x₀ P b ↔
      -‖P‖ < b ∧ b < ‖P‖ ∧
        (∀ x ∈ closure Ω, b < ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ) ∧
        (∀ x ∈ closure Ω, ρ x ≤ semiHyperboloidProfile (x : EuclideanSpace ℝ (Fin n)) P b) ∧
        ρ x₀ = semiHyperboloidProfile (x₀ : EuclideanSpace ℝ (Fin n)) P b := by
  rw [IsSupportingSemiHyperboloid]

theorem isSupportingSemiHyperboloid_iff {n : ℕ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1}
    {P : EuclideanSpace ℝ (Fin n)} {b : ℝ} :
    IsSupportingSemiHyperboloid Ω ρ x₀ P b ↔
      -‖P‖ < b ∧ b < ‖P‖ ∧
        (∀ x ∈ closure Ω, b < ⟪(x : EuclideanSpace ℝ (Fin n)), P⟫_ℝ) ∧
        (∀ x ∈ closure Ω, ρ x ≤ semiHyperboloidProfile (x : EuclideanSpace ℝ (Fin n)) P b) ∧
        ρ x₀ = semiHyperboloidProfile (x₀ : EuclideanSpace ℝ (Fin n)) P b :=
  isSupportingSemiHyperboloid_def Ω ρ x₀ P b

/-- Near-field refractor predicate for the critical case $\kappa = -1$. -/
def IsNearFieldRefractorEqNegOne {n : ℕ} (r₀ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) : Prop :=
  (∀ x ∈ closure Ω, 0 < ρ x ∧ ρ x ≤ r₀) ∧
    ∀ x₀ ∈ closure Ω, ∃ P ∈ closure D, ∃ b : ℝ, IsSupportingSemiHyperboloid Ω ρ x₀ P b

theorem isNearFieldRefractorEqNegOne_def {n : ℕ} (r₀ : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    IsNearFieldRefractorEqNegOne r₀ Ω D ρ ↔
      (∀ x ∈ closure Ω, 0 < ρ x ∧ ρ x ≤ r₀) ∧
        ∀ x₀ ∈ closure Ω, ∃ P ∈ closure D, ∃ b : ℝ, IsSupportingSemiHyperboloid Ω ρ x₀ P b := by
  rw [IsNearFieldRefractorEqNegOne]

/-! ### Singular set, canonical unit normal, and Fresnel coefficients -/

/-- The singular set $E \subseteq \overline{\Omega}$ of a radial profile $\rho$ on $\Omega$,
consisting of boundary points $\overline{\Omega} \setminus \mathrm{int}(\Omega)$ together with
interior points where `sphereRadialExt ρ` fails to be Fréchet differentiable. -/
def refractorSingularSet {n : ℕ}
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :=
  {x ∈ closure Ω | x ∉ interior Ω ∨
    ¬ DifferentiableAt ℝ (sphereRadialExt ρ) (x : EuclideanSpace ℝ (Fin n))}

theorem refractorSingularSet_def {n : ℕ}
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    refractorSingularSet Ω ρ =
      {x ∈ closure Ω | x ∉ interior Ω ∨
        ¬ DifferentiableAt ℝ (sphereRadialExt ρ) (x : EuclideanSpace ℝ (Fin n))} := by
  rw [refractorSingularSet]

@[simp]
theorem mem_refractorSingularSet_iff {n : ℕ}
    {Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)}
    {ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ}
    {x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1} :
    x ∈ refractorSingularSet Ω ρ ↔
      x ∈ closure Ω ∧ (x ∉ interior Ω ∨
        ¬ DifferentiableAt ℝ (sphereRadialExt ρ) (x : EuclideanSpace ℝ (Fin n))) := by
  rw [refractorSingularSet]
  rfl

/-- Canonical outward unit normal $\nu(x)$ to the radial graph $\Sigma_\rho = \{\rho(y)y\}$ at a
regular point $x \in S^{n-1}$, defined via the Riesz gradient $g(x)$ of `sphereRadialExt ρ` at $x$
by normalizing $\rho(x) x - g(x)$. -/
def refractorUnitNormal {n : ℕ}
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    EuclideanSpace ℝ (Fin n) :=
  let g := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
    (fderiv ℝ (sphereRadialExt ρ) (x : EuclideanSpace ℝ (Fin n)))
  let N := ρ x • (x : EuclideanSpace ℝ (Fin n)) - g
  ‖N‖⁻¹ • N

theorem refractorUnitNormal_def {n : ℕ}
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    refractorUnitNormal ρ x =
      ‖ρ x • (x : EuclideanSpace ℝ (Fin n)) -
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
            (fderiv ℝ (sphereRadialExt ρ) (x : EuclideanSpace ℝ (Fin n)))‖⁻¹ •
        (ρ x • (x : EuclideanSpace ℝ (Fin n)) -
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
            (fderiv ℝ (sphereRadialExt ρ) (x : EuclideanSpace ℝ (Fin n)))) := by
  rw [refractorUnitNormal]

/-- Refracted ray vector determined via Snell's law $m = \kappa^{-1} (x - \Phi_\kappa(\langle x,
\nu \rangle) \nu)$ from an incident direction $x \in S^{n-1}$ and unit normal $\nu$. -/
def snellRefractedVector {n : ℕ} (κ : ℝ) (x ν : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  κ⁻¹ • (x - snellPhi κ ⟪x, ν⟫_ℝ • ν)

theorem snellRefractedVector_def {n : ℕ} (κ : ℝ) (x ν : EuclideanSpace ℝ (Fin n)) :
    snellRefractedVector κ x ν = κ⁻¹ • (x - snellPhi κ ⟪x, ν⟫_ℝ • ν) := by
  rw [snellRefractedVector]

/-- Refracted ray direction $m(x)$ at $x \in S^{n-1}$ induced by `refractorUnitNormal ρ x`. -/
def refractedRayDir {n : ℕ} (κ : ℝ)
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    EuclideanSpace ℝ (Fin n) :=
  snellRefractedVector κ (x : EuclideanSpace ℝ (Fin n)) (refractorUnitNormal ρ x)

theorem refractedRayDir_def {n : ℕ} (κ : ℝ)
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    refractedRayDir κ ρ x =
      snellRefractedVector κ (x : EuclideanSpace ℝ (Fin n)) (refractorUnitNormal ρ x) := by
  rw [refractedRayDir]

/-- Parallel-polarization rational Fresnel amplitude factor
$$p_{\kappa,\sigma}(t) = \frac{\sigma + \kappa - (1 + \kappa \sigma) t}
  {\sigma - \kappa + (1 - \kappa \sigma) t}.$$ -/
def fresnelP (κ σ t : ℝ) : ℝ :=
  (σ + κ - (1 + κ * σ) * t) / (σ - κ + (1 - κ * σ) * t)

theorem fresnelP_def (κ σ t : ℝ) :
    fresnelP κ σ t = (σ + κ - (1 + κ * σ) * t) / (σ - κ + (1 - κ * σ) * t) := by
  rw [fresnelP]

/-- Perpendicular-polarization rational Fresnel amplitude factor
$$q_{\kappa,\sigma}(t) = \frac{1 + \kappa \sigma - (\sigma + \kappa) t}
  {1 - \kappa \sigma + (\sigma - \kappa) t}.$$ -/
def fresnelQ (κ σ t : ℝ) : ℝ :=
  (1 + κ * σ - (σ + κ) * t) / (1 - κ * σ + (σ - κ) * t)

theorem fresnelQ_def (κ σ t : ℝ) :
    fresnelQ κ σ t = (1 + κ * σ - (σ + κ) * t) / (1 - κ * σ + (σ - κ) * t) := by
  rw [fresnelQ]

/-- Scalar Fresnel reflection function $\psi_{\kappa,\sigma,\alpha,\beta}(t) =
p_{\kappa,\sigma}(t)^2 \alpha + q_{\kappa,\sigma}(t)^2 \beta$ in terms of $t = \langle x, m
\rangle$, impedance ratio $\sigma = z_2 / z_1$, and polarization weights $\alpha, \beta$. -/
def fresnelPsi (κ σ α β t : ℝ) : ℝ :=
  fresnelP κ σ t ^ 2 * α + fresnelQ κ σ t ^ 2 * β

theorem fresnelPsi_def (κ σ α β t : ℝ) :
    fresnelPsi κ σ α β t = fresnelP κ σ t ^ 2 * α + fresnelQ κ σ t ^ 2 * β := by
  rw [fresnelPsi]

/-- Fresnel reflection coefficient formula in terms of relative refractive index $\kappa$, wave
impedances $z_1, z_2$, incident amplitude components $(A_\parallel, A_\perp)$, and inner product
$t = \langle x, m \rangle$. -/
def fresnelReflectionCoeff (κ z₁ z₂ A_par A_perp t : ℝ) : ℝ :=
  ((z₂ + κ * z₁ - (z₁ + κ * z₂) * t) / (z₂ - κ * z₁ + (z₁ - κ * z₂) * t)) ^ 2 *
      (A_par ^ 2 / (A_par ^ 2 + A_perp ^ 2)) +
    ((z₁ + κ * z₂ - (z₂ + κ * z₁) * t) / (z₁ - κ * z₂ + (z₂ - κ * z₁) * t)) ^ 2 *
      (A_perp ^ 2 / (A_par ^ 2 + A_perp ^ 2))

theorem fresnelReflectionCoeff_def (κ z₁ z₂ A_par A_perp t : ℝ) :
    fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t =
      ((z₂ + κ * z₁ - (z₁ + κ * z₂) * t) / (z₂ - κ * z₁ + (z₁ - κ * z₂) * t)) ^ 2 *
          (A_par ^ 2 / (A_par ^ 2 + A_perp ^ 2)) +
        ((z₁ + κ * z₂ - (z₂ + κ * z₁) * t) / (z₁ - κ * z₂ + (z₂ - κ * z₁) * t)) ^ 2 *
          (A_perp ^ 2 / (A_par ^ 2 + A_perp ^ 2)) := by
  rw [fresnelReflectionCoeff]

/-- Fresnel transmission coefficient $1 - r$ as a function of $t = \langle x, m \rangle$. -/
def fresnelTransmissionCoeff (κ z₁ z₂ A_par A_perp t : ℝ) : ℝ :=
  1 - fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t

theorem fresnelTransmissionCoeff_def (κ z₁ z₂ A_par A_perp t : ℝ) :
    fresnelTransmissionCoeff κ z₁ z₂ A_par A_perp t =
      1 - fresnelReflectionCoeff κ z₁ z₂ A_par A_perp t := by
  rw [fresnelTransmissionCoeff]

/-- Pointwise Fresnel reflection coefficient $r_{\mathcal{R}}(x)$ of a radial refractor profile
$\rho$ at $x \in S^{n-1}$. -/
def refractorReflection {n : ℕ} (κ z₁ z₂ A_par A_perp : ℝ)
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  fresnelReflectionCoeff κ z₁ z₂ A_par A_perp
    ⟪(x : EuclideanSpace ℝ (Fin n)), refractedRayDir κ ρ x⟫_ℝ

theorem refractorReflection_def {n : ℕ} (κ z₁ z₂ A_par A_perp : ℝ)
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    refractorReflection κ z₁ z₂ A_par A_perp ρ x =
      fresnelReflectionCoeff κ z₁ z₂ A_par A_perp
        ⟪(x : EuclideanSpace ℝ (Fin n)), refractedRayDir κ ρ x⟫_ℝ := by
  rw [refractorReflection]

/-- Pointwise Fresnel transmission coefficient $t_{\mathcal{R}}(x) = 1 - r_{\mathcal{R}}(x)$ of a
radial refractor profile $\rho$ at $x \in S^{n-1}$. -/
def refractorTransmission {n : ℕ} (κ z₁ z₂ A_par A_perp : ℝ)
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  1 - refractorReflection κ z₁ z₂ A_par A_perp ρ x

theorem refractorTransmission_def {n : ℕ} (κ z₁ z₂ A_par A_perp : ℝ)
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    refractorTransmission κ z₁ z₂ A_par A_perp ρ x =
      1 - refractorReflection κ z₁ z₂ A_par A_perp ρ x := by
  rw [refractorTransmission]

/-- Explicit upper bound $C_\varepsilon \in [0, 1)$ on the Fresnel reflection coefficient over
$t \in [t_0, 1]$, where $t_0 = \kappa^{-1} + \varepsilon$ (for $\kappa < -1$) or
$t_0 = \kappa + \varepsilon$ (for $-1 < \kappa < 0$). -/
def fresnelUpperBound (κ z₁ z₂ A_par A_perp t₀ : ℝ) : ℝ :=
  let σ := z₂ / z₁
  let α := A_par ^ 2 / (A_par ^ 2 + A_perp ^ 2)
  let β := A_perp ^ 2 / (A_par ^ 2 + A_perp ^ 2)
  max (fresnelP κ σ t₀ ^ 2) (fresnelP κ σ 1 ^ 2) * α +
    max (fresnelQ κ σ t₀ ^ 2) (fresnelQ κ σ 1 ^ 2) * β

theorem fresnelUpperBound_def (κ z₁ z₂ A_par A_perp t₀ : ℝ) :
    fresnelUpperBound κ z₁ z₂ A_par A_perp t₀ =
      max (fresnelP κ (z₂ / z₁) t₀ ^ 2) (fresnelP κ (z₂ / z₁) 1 ^ 2) *
          (A_par ^ 2 / (A_par ^ 2 + A_perp ^ 2)) +
        max (fresnelQ κ (z₂ / z₁) t₀ ^ 2) (fresnelQ κ (z₂ / z₁) 1 ^ 2) *
          (A_perp ^ 2 / (A_par ^ 2 + A_perp ^ 2)) := by
  rw [fresnelUpperBound]

/-! ### Refractor measure, weak solution, and discrete oval envelopes -/

/-- Real-valued refractor measure
$$G_{\mathcal{R}}(F) = \int_{\mathcal{T}_{\mathcal{R}}(F)} f(x) t_{\mathcal{R}}(x) \, d\sigma(x)$$
associated with a refractor profile $\rho$ and source intensity $f$ for $\kappa < -1$. -/
def refractorMeasureValLtNegOne {n : ℕ} (κ z₁ z₂ A_par A_perp : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (f ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ x in traceMapLtNegOne κ Ω D ρ F,
    f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x
      ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

theorem refractorMeasureValLtNegOne_def {n : ℕ} (κ z₁ z₂ A_par A_perp : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (f ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ F =
      ∫ x in traceMapLtNegOne κ Ω D ρ F,
        f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [refractorMeasureValLtNegOne]

/-- Real-valued refractor measure
$$G_{\mathcal{R}}(F) = \int_{\mathcal{T}_{\mathcal{R}}(F)} f(x) t_{\mathcal{R}}(x) \, d\sigma(x)$$
associated with a refractor profile $\rho$ and source intensity $f$ for $-1 < \kappa < 0$. -/
def refractorMeasureValGtNegOne {n : ℕ} (κ z₁ z₂ A_par A_perp : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (f ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  ∫ x in traceMapGtNegOne κ Ω D ρ F,
    f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x
      ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

theorem refractorMeasureValGtNegOne_def {n : ℕ} (κ z₁ z₂ A_par A_perp : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (f ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (F : Set (EuclideanSpace ℝ (Fin n))) :
    refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ F =
      ∫ x in traceMapGtNegOne κ Ω D ρ F,
        f x * refractorTransmission κ z₁ z₂ A_par A_perp ρ x
          ∂(MeasureTheory.volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [refractorMeasureValGtNegOne]

/-- Weak solution predicate for the near-field refraction problem with loss of energy in the case
$\kappa < -1$: $\rho$ defines a near-field refractor in $\mathcal{C}_{r_0}$ and for every Borel set
$\omega \subseteq \overline{D}$, $G_{\mathcal{R}}(\omega) \ge \mu(\omega)$. -/
def IsWeakSolutionLtNegOne {n : ℕ} (κ r₀ z₁ z₂ A_par A_perp : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) : Prop :=
  IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ ∧
    ∀ ω : Set (EuclideanSpace ℝ (Fin n)), ω ⊆ closure D → MeasurableSet ω →
      μ ω ≤ ENNReal.ofReal (refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ ω)

theorem isWeakSolutionLtNegOne_def {n : ℕ} (κ r₀ z₁ z₂ A_par A_perp : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    IsWeakSolutionLtNegOne κ r₀ z₁ z₂ A_par A_perp Ω D f μ ρ ↔
      IsNearFieldRefractorLtNegOne κ r₀ Ω D ρ ∧
        ∀ ω : Set (EuclideanSpace ℝ (Fin n)), ω ⊆ closure D → MeasurableSet ω →
          μ ω ≤ ENNReal.ofReal (refractorMeasureValLtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ ω) := by
  rw [IsWeakSolutionLtNegOne]

/-- Weak solution predicate for the near-field refraction problem with loss of energy in the case
$-1 < \kappa < 0$: $\rho$ defines a near-field refractor in $\mathcal{C}_{r_0}$ and for every Borel
set $\omega \subseteq \overline{D}$, $G_{\mathcal{R}}(\omega) \ge \mu(\omega)$. -/
def IsWeakSolutionGtNegOne {n : ℕ} (κ r₀ z₁ z₂ A_par A_perp : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) : Prop :=
  IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ ∧
    ∀ ω : Set (EuclideanSpace ℝ (Fin n)), ω ⊆ closure D → MeasurableSet ω →
      μ ω ≤ ENNReal.ofReal (refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ ω)

theorem isWeakSolutionGtNegOne_def {n : ℕ} (κ r₀ z₁ z₂ A_par A_perp : ℝ)
    (Ω : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))
    (D : Set (EuclideanSpace ℝ (Fin n)))
    (f : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ)
    (μ : Measure (EuclideanSpace ℝ (Fin n)))
    (ρ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) :
    IsWeakSolutionGtNegOne κ r₀ z₁ z₂ A_par A_perp Ω D f μ ρ ↔
      IsNearFieldRefractorGtNegOne κ r₀ Ω D ρ ∧
        ∀ ω : Set (EuclideanSpace ℝ (Fin n)), ω ⊆ closure D → MeasurableSet ω →
          μ ω ≤ ENNReal.ofReal (refractorMeasureValGtNegOne κ z₁ z₂ A_par A_perp Ω D f ρ ω) := by
  rw [IsWeakSolutionGtNegOne]

/-- Discrete oval-envelope profile $\rho_{\mathbf{b}}(x) = \max_{1 \le j \le m} h_\kappa(x, P_j,
b_j)$ over `Fin m` ($m \ge 1$) for $\kappa < -1$. -/
def discreteRefractorProfileLtNegOne {n m : ℕ} [NeZero m] (κ : ℝ)
    (P : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j ↦
    ovalProfileLtNegOne κ (x : EuclideanSpace ℝ (Fin n)) (P j) (b j)

theorem discreteRefractorProfileLtNegOne_def {n m : ℕ} [NeZero m] (κ : ℝ)
    (P : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    discreteRefractorProfileLtNegOne κ P b x =
      Finset.univ.sup' Finset.univ_nonempty fun j ↦
        ovalProfileLtNegOne κ (x : EuclideanSpace ℝ (Fin n)) (P j) (b j) := by
  rw [discreteRefractorProfileLtNegOne]

/-- Discrete oval-envelope profile $\rho_{\mathbf{b}}(x) = \min_{1 \le j \le m} h_\kappa(x, P_j,
b_j)$ over `Fin m` ($m \ge 1$) for $-1 < \kappa < 0$. -/
def discreteRefractorProfileGtNegOne {n m : ℕ} [NeZero m] (κ : ℝ)
    (P : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j ↦
    ovalProfileGtNegOne κ (x : EuclideanSpace ℝ (Fin n)) (P j) (b j)

theorem discreteRefractorProfileGtNegOne_def {n m : ℕ} [NeZero m] (κ : ℝ)
    (P : Fin m → EuclideanSpace ℝ (Fin n)) (b : Fin m → ℝ)
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    discreteRefractorProfileGtNegOne κ P b x =
      Finset.univ.inf' Finset.univ_nonempty fun j ↦
        ovalProfileGtNegOne κ (x : EuclideanSpace ℝ (Fin n)) (P j) (b j) := by
  rw [discreteRefractorProfileGtNegOne]

end

end Papers.arxiv_2603_10483
