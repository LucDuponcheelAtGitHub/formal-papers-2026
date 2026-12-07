module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abdullah Guvendi, Omar Mustafa Semra Gurtas
   Dogan, Hassan Hassanabadi, "Electromagnetic wave propagation in static black hole spacetimes:
   an effective refractive index description in Schwarzschild geometry", arXiv:2604.07371 (v2),
   https://arxiv.org/abs/2604.07371, DOI: https://doi.org/10.1088/1402-4896/ae8726. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lorentzian.Basic
public import PaperLib.Geometry.PseudoRiemannian.VolumeDensity
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Coordinate.Frame
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Nondegenerate.Existence
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Static Spherically Symmetric Spacetimes and Covariant Maxwell Equations

Formalizes the geometric and electromagnetic setup of Section 2 (`\label{sec:EM-settings}`,
Eqs. (2.1)--(2.5)) of Guvendi, Mustafa, Gurtas Dogan, and Hassanabadi (`arXiv:2604.07371v2`):

* The static, spherically symmetric exterior chart domain
  $\Omega_f = \{(t, r, \theta, \phi) : r > 0,\ f(r) > 0,\ \theta \in (0, \pi)\}$ equipped with a
  genuine `TauCeti.Manifold.ContMDiffNondegenerateMetric` of Lorentzian signature $(3, 1)$
  (`TauCeti.Manifold.IsLorentzianMetric 3`) and timelike Killing orientation $\partial_t$
  (`TauCeti.Manifold.TimeOrientation`).
* The coordinate metric $g_{\mu\nu} = \mathrm{diag}(-f(r), f(r)^{-1}, r^2, r^2 \sin^2\theta)$,
  inverse metric $g^{\mu\nu}$, determinant $\det g = -r^4 \sin^2\theta$, and volume density
  $\sqrt{-g} = r^2 \sin\theta$ (independent of $f$).
* The electromagnetic field strength $F_{\mu\nu} = \partial_\mu A_\nu - \partial_\nu A_\mu$, its
  antisymmetry, exact Bianchi identity $\partial_{[\lambda} F_{\mu\nu]} = 0$, and gauge invariance
  under $A_\mu \mapsto A_\mu + \partial_\mu \Lambda$.
* The general pseudo-Riemannian covariant divergence identity for antisymmetric $(2,0)$-tensors
  via `TauCeti.Manifold.ContMDiffNondegenerateMetric.leviCivitaConnection`,
  `mvfderiv_chartVolumeDensity_chartLocalFrame`, and `christoffelSymbol_comm`, yielding
  $\nabla_\mu F^{\mu\nu} = \frac{1}{\sqrt{-g}} \partial_\mu(\sqrt{-g}\, F^{\mu\nu})$.

## Main declarations

* `staticSphericalSet`, `staticSphericalDomain`, `staticMetricMatrix`, `staticInvMetricMatrix`,
  `det_staticMetricMatrix`, `sqrt_neg_det_staticMetricMatrix`, `staticSphericalMetric`,
  `isLorentzianMetric_staticSphericalMetric`, `staticTimeOrientation`.
* `partialCoord`, `partialCoord_comm`, `fieldStrength`, `bianchi_fieldStrength`,
  `fieldStrength_gauge`, `contravariantField`.
* `covariantDivAntisymChart`, `covariantDivAntisymChart_eq_density_div`,
  `maxwellDensityDiv`, `SatisfiesMaxwellEquations`.

## Source correspondence

Corresponds to `main.tex` Section `\label{sec:EM-settings}`:
Eq. (2.1), Eq. (2.2), Eq. (2.3),
Eq. (2.4), and Eq. (2.5).

## Formalization Notes

None in this module (Section 2 Eqs. (2.1)--(2.5) are reproduced verbatim).
-/

public section

noncomputable section

open Bundle FiberBundle Matrix Set TopologicalSpace
open scoped BigOperators ContDiff Manifold Topology

namespace Papers.arxiv_2604_07371

/-! ### 1. Coordinate Partial Derivatives and Clairaut Symmetry -/

section CoordinateCalculus

/-- Coordinate partial derivative $\partial_\mu u(x)$ of a map $u : (\mathrm{Fin}\ 4 \to \mathbb{R})
\to F$ into a real normed space $F$. -/
def partialCoord {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : (Fin 4 → ℝ) → F) (μ : Fin 4) (x : Fin 4 → ℝ) : F :=
  fderiv ℝ u x (Pi.single μ (1 : ℝ))

theorem partialCoord_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : (Fin 4 → ℝ) → F) (μ : Fin 4) :
    partialCoord u μ = fun x ↦ fderiv ℝ u x (Pi.single μ (1 : ℝ)) := by rfl

@[simp, grind =]
theorem partialCoord_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : (Fin 4 → ℝ) → F) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialCoord u μ x = fderiv ℝ u x (Pi.single μ (1 : ℝ)) := by rfl

/-- On differentiable functions, `partialCoord u μ x` equals the 1D `deriv` along the `μ`-th
coordinate line `s ↦ u (Function.update x μ s)`. -/
theorem partialCoord_eq_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : (Fin 4 → ℝ) → F} {μ : Fin 4} {x : Fin 4 → ℝ} (hu : DifferentiableAt ℝ u x) :
    partialCoord u μ x = deriv (fun s : ℝ ↦ u (Function.update x μ s)) (x μ) := by
  have hline : HasDerivAt (fun s : ℝ ↦ Function.update x μ s) (Pi.single μ (1 : ℝ)) (x μ) := by
    rw [hasDerivAt_pi]
    intro j
    by_cases hj : j = μ
    · subst hj
      simp only [Function.update_self, Pi.single_eq_same]
      exact hasDerivAt_id' (x j)
    · simpa [hj] using hasDerivAt_const (x μ) (x j)
  have hu' : HasFDerivAt u (fderiv ℝ u x) (Function.update x μ (x μ)) := by
    simpa only [Function.update_eq_self] using hu.hasFDerivAt
  have hcomp := hu'.comp_hasDerivAt (x μ) hline
  simpa only [partialCoord_apply, Function.comp_def] using hcomp.deriv.symm

/-- `partialCoord` depends only on the values of `u` on a neighborhood of `x`. -/
theorem partialCoord_congr_eventuallyEq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : (Fin 4 → ℝ) → F} {μ : Fin 4} {x : Fin 4 → ℝ} (huv : u =ᶠ[𝓝 x] v) :
    partialCoord u μ x = partialCoord v μ x := by
  simp only [partialCoord_apply, huv.fderiv_eq]

/-- Linearity of `partialCoord` under addition. -/
theorem partialCoord_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : (Fin 4 → ℝ) → F} {μ : Fin 4} {x : Fin 4 → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    partialCoord (fun y ↦ u y + v y) μ x = partialCoord u μ x + partialCoord v μ x := by
  have h : fderiv ℝ (fun y ↦ u y + v y) x = fderiv ℝ u x + fderiv ℝ v x :=
    (hu.hasFDerivAt.add hv.hasFDerivAt).fderiv
  simp only [partialCoord_apply, h, add_apply]

/-- Linearity of `partialCoord` under subtraction. -/
theorem partialCoord_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u v : (Fin 4 → ℝ) → F} {μ : Fin 4} {x : Fin 4 → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    partialCoord (fun y ↦ u y - v y) μ x = partialCoord u μ x - partialCoord v μ x := by
  have h : fderiv ℝ (fun y ↦ u y - v y) x = fderiv ℝ u x - fderiv ℝ v x :=
    (hu.hasFDerivAt.sub hv.hasFDerivAt).fderiv
  simp only [partialCoord_apply, h, sub_apply]

/-- Linearity of `partialCoord` under constant real scalar multiplication. -/
theorem partialCoord_const_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : ℝ) {u : (Fin 4 → ℝ) → F} (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialCoord (fun y ↦ c • u y) μ x = c • partialCoord u μ x := by
  have h := congrArg (fun D ↦ D x (Pi.single μ (1 : ℝ)))
    (fderiv_const_smul_field (𝕜 := ℝ) (f := u) c)
  change (fderiv ℝ (fun y ↦ c • u y) x) (Pi.single μ 1) = c • (fderiv ℝ u x) (Pi.single μ 1) at h
  simpa only [partialCoord_apply] using h

/-- Linearity of `partialCoord` under constant complex multiplication. -/
theorem partialCoord_const_mul (c : ℂ) {u : (Fin 4 → ℝ) → ℂ} (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialCoord (fun y ↦ c * u y) μ x = c * partialCoord u μ x := by
  have h := congrArg (fun D ↦ D x (Pi.single μ (1 : ℝ)))
    (fderiv_const_smul_field (𝕜 := ℝ) (f := u) c)
  change (fderiv ℝ (fun y ↦ c * u y) x) (Pi.single μ 1) = c * (fderiv ℝ u x) (Pi.single μ 1) at h
  simpa only [partialCoord_apply] using h

/-- Product rule for `partialCoord` on complex-valued functions. -/
theorem partialCoord_mul {u v : (Fin 4 → ℝ) → ℂ} {μ : Fin 4} {x : Fin 4 → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    partialCoord (fun y ↦ u y * v y) μ x =
      partialCoord u μ x * v x + u x * partialCoord v μ x := by
  have h : fderiv ℝ (fun y ↦ u y * v y) x = u x • fderiv ℝ v x + v x • fderiv ℝ u x :=
    (hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv
  simp only [partialCoord_apply, h, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Product rule for `partialCoord` on real-valued functions. -/
theorem partialCoord_mul_real {u v : (Fin 4 → ℝ) → ℝ} {μ : Fin 4} {x : Fin 4 → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    partialCoord (fun y ↦ u y * v y) μ x =
      partialCoord u μ x * v x + u x * partialCoord v μ x := by
  have h : fderiv ℝ (fun y ↦ u y * v y) x = u x • fderiv ℝ v x + v x • fderiv ℝ u x :=
    (hu.hasFDerivAt.mul hv.hasFDerivAt).fderiv
  simp only [partialCoord_apply, h, add_apply, smul_apply, smul_eq_mul]
  ring

/-- Vanishing of `partialCoord` on a constant map. -/
theorem partialCoord_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (c : F) (μ : Fin 4) (x : Fin 4 → ℝ) :
    partialCoord (fun _ ↦ c) μ x = 0 := by
  simp [partialCoord_apply]

/-- **Clairaut's theorem** for `partialCoord`: second mixed partial derivatives commute at any
point where `u` is $C^2$. -/
theorem partialCoord_comm {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : (Fin 4 → ℝ) → F} {x : Fin 4 → ℝ} (hu : ContDiffAt ℝ 2 u x) (μ ν : Fin 4) :
    partialCoord (partialCoord u ν) μ x = partialCoord (partialCoord u μ) ν x := by
  have hsymm := hu.isSymmSndFDerivAt (by simp)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ u) x :=
    (hu.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hderiv (α : Fin 4) :
      fderiv ℝ (fun y ↦ fderiv ℝ u y (Pi.single α (1 : ℝ))) x =
        (ContinuousLinearMap.apply ℝ F (Pi.single α (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ u) x) := by
    have hc := ((ContinuousLinearMap.apply ℝ F (Pi.single α (1 : ℝ))).hasFDerivAt.comp x
      hdiff.hasFDerivAt).fderiv
    simpa only [Function.comp_def, ContinuousLinearMap.apply_apply] using hc
  simp only [partialCoord_apply, partialCoord_def]
  rw [hderiv ν, hderiv μ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.apply_apply]
  exact hsymm.eq (Pi.single μ 1) (Pi.single ν 1)

end CoordinateCalculus

/-! ### 2. Static Spherically Symmetric Spacetime Metric and Lorentzian Structure -/

section SpacetimeMetric

/-- Coordinate exterior domain $\{(t, r, \theta, \phi) \in \mathbb{R}^4 :
r > 0,\ f(r) > 0,\ \theta \in (0, \pi)\}$ (Eqs. (2.2)--(2.5)). -/
def staticSphericalSet (f : ℝ → ℝ) : Set (Fin 4 → ℝ) :=
  {x | 0 < x 1 ∧ 0 < f (x 1) ∧ x 2 ∈ Set.Ioo (0 : ℝ) Real.pi}

theorem staticSphericalSet_def (f : ℝ → ℝ) :
    staticSphericalSet f = {x | 0 < x 1 ∧ 0 < f (x 1) ∧ x 2 ∈ Set.Ioo (0 : ℝ) Real.pi} := by rfl

@[simp, grind =]
theorem mem_staticSphericalSet_iff {f : ℝ → ℝ} {x : Fin 4 → ℝ} :
    x ∈ staticSphericalSet f ↔ 0 < x 1 ∧ 0 < f (x 1) ∧ x 2 ∈ Set.Ioo (0 : ℝ) Real.pi :=
  Iff.rfl

/-- Open submanifold $\Omega_f \subseteq \mathbb{R}^4$ on which $r > 0$, $f(r) > 0$, and
$\theta \in (0, \pi)$. -/
def staticSphericalDomain (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ioi 0)) :
    TopologicalSpace.Opens (Fin 4 → ℝ) where
  carrier := staticSphericalSet f
  is_open' := by
    have h1 : IsOpen {x : Fin 4 → ℝ | 0 < x 1} := isOpen_Ioi.preimage (continuous_apply 1)
    have h2 : IsOpen {x : Fin 4 → ℝ | x 2 ∈ Set.Ioo (0 : ℝ) Real.pi} :=
      isOpen_Ioo.preimage (continuous_apply 2)
    have h12 : IsOpen {x : Fin 4 → ℝ | 0 < x 1 ∧ 0 < f (x 1)} := by
      have hsub : IsOpen {r : ℝ | 0 < r ∧ 0 < f r} := by
        rw [show {r : ℝ | 0 < r ∧ 0 < f r} = Set.Ioi 0 ∩ f ⁻¹' Set.Ioi 0 from rfl]
        exact hf.isOpen_inter_preimage isOpen_Ioi isOpen_Ioi
      exact hsub.preimage (continuous_apply 1 : Continuous fun x : Fin 4 → ℝ ↦ x 1)
    rw [show staticSphericalSet f =
        {x : Fin 4 → ℝ | 0 < x 1 ∧ 0 < f (x 1)} ∩
          {x : Fin 4 → ℝ | x 2 ∈ Set.Ioo (0 : ℝ) Real.pi} by
      ext x; simp [and_assoc]]
    exact h12.inter h2

@[simp, grind =]
theorem mem_staticSphericalDomain_iff {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Ioi 0))
    {x : Fin 4 → ℝ} :
    x ∈ staticSphericalDomain f hf ↔ 0 < x 1 ∧ 0 < f (x 1) ∧ x 2 ∈ Set.Ioo (0 : ℝ) Real.pi :=
  Iff.rfl

@[simp]
theorem coe_staticSphericalDomain (f : ℝ → ℝ) (hf : ContinuousOn f (Set.Ioi 0)) :
    (staticSphericalDomain f hf : Set (Fin 4 → ℝ)) = staticSphericalSet f := by rfl

/-- Coordinate matrix $g_{\mu\nu} = \mathrm{diag}(-f(r), f(r)^{-1}, r^2, r^2 \sin^2\theta)$ of
the static spherically symmetric line element Eq. (2.3). -/
def staticMetricMatrix (f : ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-f (x 1), (f (x 1))⁻¹, x 1 ^ 2, x 1 ^ 2 * Real.sin (x 2) ^ 2]

theorem staticMetricMatrix_def (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    staticMetricMatrix f x =
      Matrix.diagonal ![-f (x 1), (f (x 1))⁻¹, x 1 ^ 2, x 1 ^ 2 * Real.sin (x 2) ^ 2] := by rfl

@[simp, grind =] theorem staticMetricMatrix_00 (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    staticMetricMatrix f x 0 0 = -f (x 1) := by rfl
@[simp, grind =] theorem staticMetricMatrix_11 (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    staticMetricMatrix f x 1 1 = (f (x 1))⁻¹ := by rfl
@[simp, grind =] theorem staticMetricMatrix_22 (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    staticMetricMatrix f x 2 2 = x 1 ^ 2 := by rfl
@[simp, grind =] theorem staticMetricMatrix_33 (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    staticMetricMatrix f x 3 3 = x 1 ^ 2 * Real.sin (x 2) ^ 2 := by rfl

/-- Inverse coordinate matrix $g^{\mu\nu} = \mathrm{diag}(-f(r)^{-1}, f(r), r^{-2},
r^{-2} \sin^{-2}\theta)$ (Eq. (2.4)). -/
def staticInvMetricMatrix (f : ℝ → ℝ) (x : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal
    ![-(f (x 1))⁻¹, f (x 1), (x 1 ^ 2)⁻¹, (x 1 ^ 2 * Real.sin (x 2) ^ 2)⁻¹]

theorem staticInvMetricMatrix_def (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    staticInvMetricMatrix f x =
      Matrix.diagonal
        ![-(f (x 1))⁻¹, f (x 1), (x 1 ^ 2)⁻¹, (x 1 ^ 2 * Real.sin (x 2) ^ 2)⁻¹] := by rfl

@[simp, grind =] theorem staticInvMetricMatrix_00 (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    staticInvMetricMatrix f x 0 0 = -(f (x 1))⁻¹ := by rfl
@[simp, grind =] theorem staticInvMetricMatrix_11 (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    staticInvMetricMatrix f x 1 1 = f (x 1) := by rfl
@[simp, grind =] theorem staticInvMetricMatrix_22 (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    staticInvMetricMatrix f x 2 2 = (x 1 ^ 2)⁻¹ := by rfl
@[simp, grind =] theorem staticInvMetricMatrix_33 (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    staticInvMetricMatrix f x 3 3 = (x 1 ^ 2 * Real.sin (x 2) ^ 2)⁻¹ := by rfl

/-- Symmetry of `staticMetricMatrix` and `staticInvMetricMatrix`. -/
theorem isSymm_staticMetricMatrix (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    (staticMetricMatrix f x).IsSymm :=
  Matrix.isSymm_diagonal _

theorem isSymm_staticInvMetricMatrix (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    (staticInvMetricMatrix f x).IsSymm :=
  Matrix.isSymm_diagonal _

/-- Off-diagonal entries of `staticInvMetricMatrix` vanish. -/
theorem staticInvMetricMatrix_of_ne (f : ℝ → ℝ) (x : Fin 4 → ℝ) {μ ν : Fin 4} (h : μ ≠ ν) :
    staticInvMetricMatrix f x μ ν = 0 :=
  Matrix.diagonal_apply_ne _ h

/-- Exact metric determinant $\det g = -r^4 \sin^2\theta$, independent of $f(r)$ (Eq. (2.5)). -/
theorem det_staticMetricMatrix {f : ℝ → ℝ} {x : Fin 4 → ℝ} (hf : f (x 1) ≠ 0) :
    (staticMetricMatrix f x).det = -(x 1 ^ 4 * Real.sin (x 2) ^ 2) := by
  rw [staticMetricMatrix_def, Matrix.det_diagonal, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp [hf]

/-- Exact volume density $\sqrt{-g} = r^2 \sin\theta$ on `staticSphericalSet f` (Eq. (2.5)). -/
theorem sqrt_neg_det_staticMetricMatrix {f : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ staticSphericalSet f) :
    Real.sqrt (-(staticMetricMatrix f x).det) = x 1 ^ 2 * Real.sin (x 2) := by
  have hr : 0 < x 1 := hx.1
  have hf : f (x 1) ≠ 0 := hx.2.1.ne'
  have hsin : 0 < Real.sin (x 2) := Real.sin_pos_of_mem_Ioo hx.2.2
  rw [det_staticMetricMatrix hf, neg_neg,
    show x 1 ^ 4 * Real.sin (x 2) ^ 2 = (x 1 ^ 2 * Real.sin (x 2)) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]

/-- Right-inverse matrix identity $g_{\mu\alpha} g^{\alpha\nu} = \delta_\mu^\nu$ on
`staticSphericalSet f`. -/
theorem staticMetricMatrix_mul_inv {f : ℝ → ℝ} {x : Fin 4 → ℝ} (hx : x ∈ staticSphericalSet f) :
    staticMetricMatrix f x * staticInvMetricMatrix f x = 1 := by
  have hr : x 1 ≠ 0 := hx.1.ne'
  have hf : f (x 1) ≠ 0 := hx.2.1.ne'
  have hsin : Real.sin (x 2) ≠ 0 := (Real.sin_pos_of_mem_Ioo hx.2.2).ne'
  rw [staticMetricMatrix_def, staticInvMetricMatrix_def, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hf, hr]
  field_simp [hr, hsin]

/-- Left-inverse matrix identity $g^{\mu\alpha} g_{\alpha\nu} = \delta^\mu_\nu$ on
`staticSphericalSet f`. -/
theorem staticInvMetricMatrix_mul {f : ℝ → ℝ} {x : Fin 4 → ℝ} (hx : x ∈ staticSphericalSet f) :
    staticInvMetricMatrix f x * staticMetricMatrix f x = 1 := by
  have h := congrArg Matrix.transpose (staticMetricMatrix_mul_inv hx)
  rwa [Matrix.transpose_mul, Matrix.transpose_one,
    (isSymm_staticInvMetricMatrix f x).eq, (isSymm_staticMetricMatrix f x).eq] at h

private def coordBilinForm (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj i).smulRight (ContinuousLinearMap.proj i)

@[simp]
private theorem coordBilinForm_apply (i : Fin 4) (v w : Fin 4 → ℝ) :
    coordBilinForm i v w = v i * w i := by
  simp [coordBilinForm]

private def staticCoordBilin (f : ℝ → ℝ) (x : Fin 4 → ℝ) :
    (Fin 4 → ℝ) →L[ℝ] (Fin 4 → ℝ) →L[ℝ] ℝ :=
  (-f (x 1)) • coordBilinForm 0 +
    (f (x 1))⁻¹ • coordBilinForm 1 +
    (x 1 ^ 2) • coordBilinForm 2 +
    (x 1 ^ 2 * Real.sin (x 2) ^ 2) • coordBilinForm 3

private theorem staticCoordBilin_apply (f : ℝ → ℝ) (x v w : Fin 4 → ℝ) :
    staticCoordBilin f x v w =
      -f (x 1) * (v 0 * w 0) + (f (x 1))⁻¹ * (v 1 * w 1) +
        x 1 ^ 2 * (v 2 * w 2) + x 1 ^ 2 * Real.sin (x 2) ^ 2 * (v 3 * w 3) := by
  simp [staticCoordBilin]

private theorem contDiffOn_staticCoordBilin {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) :
    ContDiffOn ℝ ∞ (staticCoordBilin f) (staticSphericalSet f) := by
  intro x hx
  have hx1 : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ y 1) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 1).contDiff.contDiffAt
  have hx2 : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ y 2) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) 2).contDiff.contDiffAt
  have hf_at : ContDiffAt ℝ ∞ f (x 1) :=
    (hf (x 1) hx.1).contDiffAt (isOpen_Ioi.mem_nhds hx.1)
  have hf_comp : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ f (y 1)) x := hf_at.comp x hx1
  have h0 : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ (-f (y 1)) • coordBilinForm 0) x :=
    hf_comp.neg.smul contDiffAt_const
  have h1 : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ (f (y 1))⁻¹ • coordBilinForm 1) x :=
    (hf_comp.inv hx.2.1.ne').smul contDiffAt_const
  have h2 : ContDiffAt ℝ ∞ (fun y : Fin 4 → ℝ ↦ (y 1 ^ 2) • coordBilinForm 2) x :=
    (hx1.pow 2).smul contDiffAt_const
  have h3 : ContDiffAt ℝ ∞
      (fun y : Fin 4 → ℝ ↦ (y 1 ^ 2 * Real.sin (y 2) ^ 2) • coordBilinForm 3) x :=
    ((hx1.pow 2).mul ((Real.contDiff_sin.contDiffAt.comp x hx2).pow 2)).smul contDiffAt_const
  exact (((h0.add h1).add h2).add h3).contDiffWithinAt

private def staticAmbientBilin (f : ℝ → ℝ) (y : Fin 4 → ℝ) :
    TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y →L[ℝ] ℝ :=
  let e := NormedSpace.fromTangentSpace y
  e.symm.arrowCongr (e.symm.arrowCongr (ContinuousLinearEquiv.refl ℝ ℝ)) (staticCoordBilin f y)

private theorem staticAmbientBilin_apply (f : ℝ → ℝ) (y : Fin 4 → ℝ)
    (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y) :
    staticAmbientBilin f y v w =
      staticCoordBilin f y (NormedSpace.fromTangentSpace y v)
        (NormedSpace.fromTangentSpace y w) := by rfl

/-- The static, spherically symmetric metric Eq. (2.3) packaged as a genuine smooth nondegenerate
metric `TauCeti.Manifold.ContMDiffNondegenerateMetric` on `staticSphericalDomain f`. -/
def staticSphericalMetric (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := staticSphericalDomain f hf.continuousOn) where
  toContMDiffSection :=
    { toFun := TauCeti.Manifold.restrictOpenTangentSpaceBilinear (staticAmbientBilin f)
        (staticSphericalDomain f hf.continuousOn)
      contMDiff_toFun := fun x₀ ↦ by
        apply TauCeti.Manifold.contMDiffAt_restrictOpenTangentSpaceBilinear
        rw [contMDiffAt_section_iff]
        have hbil : ContDiffAt ℝ ∞ (staticCoordBilin f) x₀.1 :=
          (contDiffOn_staticCoordBilin hf x₀.1 x₀.2).contDiffAt
            ((staticSphericalDomain f hf.continuousOn).isOpen.mem_nhds x₀.2)
        refine hbil.contMDiffAt.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
        ext v w
        have hybase :
            y ∈ (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀.1).baseSet := by
          simp
        simp only [hom_trivializationAt_apply]
        rw [inCoordinates_apply_eq₂ hybase hybase (by simp)]
        have heq_symm (u : Fin 4 → ℝ) :
            NormedSpace.fromTangentSpace y
              ((trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀.1).symm y u) =
              u := by
          have h :=
            (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀.1).symm_apply_apply_mk
              hybase (u : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) y)
          rw [trivializationAt_model_space_apply] at h
          exact congrArg (NormedSpace.fromTangentSpace y) h
        simp only [staticAmbientBilin_apply, Trivial.fiberBundle_trivializationAt',
          Trivial.linearMapAt_trivialization, LinearMap.id_apply, heq_symm] }
  symm x := ⟨fun v w ↦ by
    change TauCeti.Manifold.restrictOpenTangentSpaceBilinear (staticAmbientBilin f) _ x v w =
      TauCeti.Manifold.restrictOpenTangentSpaceBilinear (staticAmbientBilin f) _ x w v
    simp only [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply, staticAmbientBilin_apply,
      staticCoordBilin_apply]
    ring⟩
  nondegenerate x := by
    have hr : x.1 1 ≠ 0 := x.2.1.ne'
    have hfpos : f (x.1 1) ≠ 0 := x.2.2.1.ne'
    have hsin : Real.sin (x.1 2) ≠ 0 := (Real.sin_pos_of_mem_Ioo x.2.2.2).ne'
    let e := (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).trans
      (NormedSpace.fromTangentSpace x.1)
    have hker : ∀ v : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x,
        (∀ w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x,
          TauCeti.Manifold.restrictOpenTangentSpaceBilinear (staticAmbientBilin f)
            (staticSphericalDomain f hf.continuousOn) x v w = 0) →
        v = 0 := by
      intro v hv
      apply e.injective; rw [map_zero]
      ext i
      have hi := hv (e.symm (Pi.single i 1))
      simp only [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
        staticAmbientBilin_apply] at hi
      change staticCoordBilin f x.1 (e v) (e (e.symm (Pi.single i 1))) = 0 at hi
      rw [ContinuousLinearEquiv.apply_symm_apply] at hi
      fin_cases i
      · have h : -f (x.1 1) * e v 0 = 0 := by simpa [staticCoordBilin_apply] using hi
        exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr hfpos)
      · have h : (f (x.1 1))⁻¹ * e v 1 = 0 := by simpa [staticCoordBilin_apply] using hi
        exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero hfpos)
      · have h : x.1 1 ^ 2 * e v 2 = 0 := by simpa [staticCoordBilin_apply] using hi
        exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hr)
      · have h : x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2 * e v 3 = 0 := by
          simpa [staticCoordBilin_apply] using hi
        exact (mul_eq_zero.mp h).resolve_left
          (mul_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 2 hsin))
    refine ⟨hker, fun w hw ↦ hker w fun v ↦ ?_⟩
    have h := hw v
    change TauCeti.Manifold.restrictOpenTangentSpaceBilinear (staticAmbientBilin f)
      (staticSphericalDomain f hf.continuousOn) x v w = 0 at h
    change TauCeti.Manifold.restrictOpenTangentSpaceBilinear (staticAmbientBilin f)
      (staticSphericalDomain f hf.continuousOn) x w v = 0
    simp only [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply,
      staticAmbientBilin_apply, staticCoordBilin_apply] at h ⊢
    linear_combination h

@[simp, grind =]
theorem staticSphericalMetric_apply {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (x : staticSphericalDomain f hf.continuousOn)
    (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    staticSphericalMetric f hf x v w =
      let v' := NormedSpace.fromTangentSpace x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v);
      let w' := NormedSpace.fromTangentSpace x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x w);
      -f (x.1 1) * (v' 0 * w' 0) + (f (x.1 1))⁻¹ * (v' 1 * w' 1) +
        x.1 1 ^ 2 * (v' 2 * w' 2) + x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2 * (v' 3 * w' 3) := by
  change TauCeti.Manifold.restrictOpenTangentSpaceBilinear (staticAmbientBilin f) _ x v w = _
  rw [TauCeti.Manifold.restrictOpenTangentSpaceBilinear_apply, staticAmbientBilin_apply,
    staticCoordBilin_apply]

/-- The matrix of `staticSphericalMetric f hf` on the coordinate basis `Pi.single i 1` equals
`staticMetricMatrix f x.1`. -/
theorem staticSphericalMetric_coordMatrix {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (x : staticSphericalDomain f hf.continuousOn) (i j : Fin 4) :
    staticSphericalMetric f hf x
      ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).symm
        ((NormedSpace.fromTangentSpace x.1).symm (Pi.single i 1)))
      ((TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).symm
        ((NormedSpace.fromTangentSpace x.1).symm (Pi.single j 1))) =
      staticMetricMatrix f x.1 i j := by
  rw [staticSphericalMetric_apply]
  dsimp only
  simp only [ContinuousLinearEquiv.apply_symm_apply]
  fin_cases i <;> fin_cases j <;> simp [staticMetricMatrix_def]

/-- **Lorentzian signature `(3, 1)`**: `staticSphericalMetric f hf` is a genuine 4D Lorentzian
metric (`IsLorentzianMetric 3`). -/
theorem isLorentzianMetric_staticSphericalMetric {f : ℝ → ℝ} (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) :
    TauCeti.Manifold.IsLorentzianMetric 3 (staticSphericalMetric f hf) := by
  rw [TauCeti.Manifold.isLorentzianMetric_iff]
  intro x
  have hr : 0 < x.1 1 := x.2.1
  have hfpos : 0 < f (x.1 1) := x.2.2.1
  have hsin : 0 < Real.sin (x.1 2) := Real.sin_pos_of_mem_Ioo x.2.2.2
  let c : Fin 4 → ℝ :=
    ![Real.sqrt (f (x.1 1)), (Real.sqrt (f (x.1 1)))⁻¹, x.1 1, x.1 1 * Real.sin (x.1 2)]
  have hc_ne : ∀ i, c i ≠ 0 := fun i ↦ by
    fin_cases i
    · exact (Real.sqrt_pos.mpr hfpos).ne'
    · exact inv_ne_zero (Real.sqrt_pos.mpr hfpos).ne'
    · exact hr.ne'
    · exact (mul_pos hr hsin).ne'
  let eOpen : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x ≃L[ℝ] (Fin 4 → ℝ) :=
    (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).trans
      (NormedSpace.fromTangentSpace x.1)
  let scale : (Fin 4 → ℝ) ≃ₗ[ℝ] (Fin 4 → ℝ) :=
    { toFun := fun v i ↦ c i * v i
      map_add' := fun u v ↦ funext fun i ↦ mul_add (c i) (u i) (v i)
      map_smul' := fun r u ↦ funext fun i ↦ by simp; ring
      invFun := fun v i ↦ (c i)⁻¹ * v i
      left_inv := fun v ↦ funext fun i ↦ by simp [hc_ne i]
      right_inv := fun v ↦ funext fun i ↦ by simp [hc_ne i] }
  let L : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x ≃ₗ[ℝ] (Fin 4 → ℝ) := eOpen.toLinearEquiv.trans scale
  let isoProd : (Fin 4 → ℝ) ≃ₗ[ℝ] ℝ × (Fin 3 → ℝ) :=
    { toFun := fun v ↦ (v 0, ![v 1, v 2, v 3])
      map_add' := fun u v ↦ Prod.ext rfl (funext fun i ↦ by fin_cases i <;> rfl)
      map_smul' := fun r u ↦ Prod.ext rfl (funext fun i ↦ by fin_cases i <;> rfl)
      invFun := fun p ↦ ![p.1, p.2 0, p.2 1, p.2 2]
      left_inv := fun v ↦ funext fun i ↦ by fin_cases i <;> rfl
      right_inv := fun p ↦ Prod.ext rfl (funext fun i ↦ by fin_cases i <;> rfl) }
  let Qstd : QuadraticForm ℝ (ℝ × (Fin 3 → ℝ)) :=
    (-(QuadraticMap.sq (R := ℝ))).prod (QuadraticMap.weightedSumSquares ℝ ![1, 1, 1])
  have heq1 : ((staticSphericalMetric f hf x).toBilinForm.toQuadraticMap).IsometryEquiv Qstd :=
    { toLinearEquiv := L.trans isoProd
      map_app' := fun v ↦ by
        have hsq : Real.sqrt (f (x.1 1)) ^ 2 = f (x.1 1) := Real.sq_sqrt hfpos.le
        have hmap : (L.trans isoProd) v =
            (c 0 * eOpen v 0, ![c 1 * eOpen v 1, c 2 * eOpen v 2, c 3 * eOpen v 3]) := rfl
        change Qstd ((L.trans isoProd) v) = staticSphericalMetric f hf x v v
        rw [hmap]
        dsimp only [Qstd]
        simp only [QuadraticMap.prod_apply, neg_apply, QuadraticMap.sq_apply,
          QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          one_smul, c]
        rw [staticSphericalMetric_apply]
        dsimp only
        have hinv : (Real.sqrt (f (x.1 1)))⁻¹ * (Real.sqrt (f (x.1 1)))⁻¹ = (f (x.1 1))⁻¹ := by
          rw [← mul_inv, ← sq, hsq]
        have hm0 : Real.sqrt (f (x.1 1)) * Real.sqrt (f (x.1 1)) = f (x.1 1) := by
          rw [← sq, hsq]
        have h0 : -(Real.sqrt (f (x.1 1)) * eOpen v 0 * (Real.sqrt (f (x.1 1)) * eOpen v 0)) =
            -f (x.1 1) * (eOpen v 0 * eOpen v 0) := by
          linear_combination -(eOpen v 0 * eOpen v 0) * hm0
        have h1 : (Real.sqrt (f (x.1 1)))⁻¹ * eOpen v 1 *
              ((Real.sqrt (f (x.1 1)))⁻¹ * eOpen v 1) =
            (f (x.1 1))⁻¹ * (eOpen v 1 * eOpen v 1) := by
          linear_combination (eOpen v 1 * eOpen v 1) * hinv
        change -(Real.sqrt (f (x.1 1)) * eOpen v 0 * (Real.sqrt (f (x.1 1)) * eOpen v 0)) +
            ((Real.sqrt (f (x.1 1)))⁻¹ * eOpen v 1 *
                ((Real.sqrt (f (x.1 1)))⁻¹ * eOpen v 1) +
              x.1 1 * eOpen v 2 * (x.1 1 * eOpen v 2) +
              x.1 1 * Real.sin (x.1 2) * eOpen v 3 *
                (x.1 1 * Real.sin (x.1 2) * eOpen v 3)) =
          -f (x.1 1) * (eOpen v 0 * eOpen v 0) + (f (x.1 1))⁻¹ * (eOpen v 1 * eOpen v 1) +
            x.1 1 ^ 2 * (eOpen v 2 * eOpen v 2) +
            x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2 * (eOpen v 3 * eOpen v 3)
        rw [h0, h1]
        ring }
  let Qsq : QuadraticForm ℝ ℝ := QuadraticMap.sq (R := ℝ)
  have hpd_sq : Qsq.PosDef := fun r hr0 ↦ by
    simpa [Qsq, QuadraticMap.sq_apply] using mul_self_pos.mpr hr0
  have hneg1 : sigNeg Qsq = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd_sq).1
  have hpos1 : sigPos Qsq = 1 := by
    have hnd : Qsq.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Qsq).mp hpd_sq).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Qsq hnd
    rw [hneg1, Module.finrank_self] at hsum; omega
  let Q3 : QuadraticForm ℝ (Fin 3 → ℝ) := QuadraticMap.weightedSumSquares ℝ ![1, 1, 1]
  have hpd3 : Q3.PosDef := fun v hv ↦ by
    simp only [Q3, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_smul]
    have hne : v 0 ≠ 0 ∨ v 1 ≠ 0 ∨ v 2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext fun i ↦ by fin_cases i <;> tauto)
    rcases hne with h0 | h1 | h2
    · nlinarith [mul_self_pos.mpr h0, sq_nonneg (v 1), sq_nonneg (v 2)]
    · nlinarith [mul_self_pos.mpr h1, sq_nonneg (v 0), sq_nonneg (v 2)]
    · nlinarith [mul_self_pos.mpr h2, sq_nonneg (v 0), sq_nonneg (v 1)]
  have hneg3 : sigNeg Q3 = 0 :=
    ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q3).mp hpd3).1
  have hpos3 : sigPos Q3 = 3 := by
    have hnd : Q3.Nondegenerate := QuadraticMap.nondegenerate_iff_radical_eq_bot.mpr
      ((QuadraticForm.posDef_iff_sigNeg_eq_zero_and_radical_eq_bot Q3).mp hpd3).2
    have hsum := QuadraticForm.sigPos_add_sigNeg_of_nondegenerate Q3 hnd
    rw [hneg3, Module.finrank_fin_fun] at hsum; omega
  refine Prod.ext ?_ ?_
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_fst,
      QuadraticMap.Equivalent.sigPos_eq ⟨heq1⟩, QuadraticForm.sigPos_prod,
      sigPos_neg, hneg1, hpos3]
  · rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.signature_snd,
      QuadraticMap.Equivalent.sigNeg_eq ⟨heq1⟩, QuadraticForm.sigNeg_prod,
      sigNeg_neg, hpos1, hneg3]

private def staticTimeFieldFun (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (x : staticSphericalDomain f hf.continuousOn) : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x :=
  (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).symm
    ((NormedSpace.fromTangentSpace x.1).symm ![1, 0, 0, 0])

private theorem contMDiff_staticTimeFieldFun (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) :
    ContMDiff 𝓘(ℝ, Fin 4 → ℝ) (𝓘(ℝ, Fin 4 → ℝ).prod 𝓘(ℝ, Fin 4 → ℝ)) ∞
      (T% (staticTimeFieldFun f hf)) := by
  intro x₀
  rw [contMDiffAt_section_iff x₀]
  refine (contMDiffAt_const (c := (![1, 0, 0, 0] : Fin 4 → ℝ))).congr_of_eventuallyEq ?_
  have hbase : x₀ ∈ (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀).baseSet :=
    mem_baseSet_trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀
  filter_upwards [
    (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀).open_baseSet.mem_nhds hbase,
    TauCeti.Manifold.eventually_tangentSpaceOpenEquiv_symmL_trivializationAt_eq
      (I := 𝓘(ℝ, Fin 4 → ℝ)) x₀] with y hyU hy
  have hmodel :
      (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀.1).symmL ℝ
        y.1 ![1, 0, 0, 0] = (NormedSpace.fromTangentSpace y.1).symm ![1, 0, 0, 0] := by
    have hybase : (y.1 : Fin 4 → ℝ) ∈
        (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀.1).baseSet := by
      simp
    rw [Trivialization.symmL_apply _ hybase]
    have h :=
      (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀.1).symm_apply_apply_mk
        hybase ((NormedSpace.fromTangentSpace y.1).symm ![1, 0, 0, 0])
    rw [trivializationAt_model_space_apply] at h
    exact h
  have hsymm :
      (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀).symm y ![1, 0, 0, 0] =
        staticTimeFieldFun f hf y := by
    have := hy ![1, 0, 0, 0]
    rw [Trivialization.symmL_apply _ hyU] at this
    apply (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) y).injective
    rw [staticTimeFieldFun, ContinuousLinearEquiv.apply_symm_apply, this, hmodel]
  change ((trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀)
    ⟨y, staticTimeFieldFun f hf y⟩).2 = ![1, 0, 0, 0]
  rw [← hsymm,
    (trivializationAt (Fin 4 → ℝ) (TangentSpace 𝓘(ℝ, Fin 4 → ℝ)) x₀).apply_mk_symm
      hyU ![1, 0, 0, 0]]

private def staticTimeField (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) :
    Cₛ^∞⟮𝓘(ℝ, Fin 4 → ℝ); Fin 4 → ℝ,
      fun x : staticSphericalDomain f hf.continuousOn ↦ TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x⟯ :=
  ⟨staticTimeFieldFun f hf, contMDiff_staticTimeFieldFun f hf⟩

private theorem staticTimeField_apply (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (x : staticSphericalDomain f hf.continuousOn) :
    staticTimeField f hf x =
      (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x).symm
        ((NormedSpace.fromTangentSpace x.1).symm ![1, 0, 0, 0]) := by rfl

/-- Canonical future time orientation $\partial_t = (1, 0, 0, 0)$ on `staticSphericalDomain f`. -/
def staticTimeOrientation (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) :
    TauCeti.Manifold.TimeOrientation (staticSphericalMetric f hf) where
  timeField := staticTimeField f hf
  timelike x := by
    rw [staticSphericalMetric_apply, staticTimeField_apply]
    dsimp only
    simp only [ContinuousLinearEquiv.apply_symm_apply]
    norm_num [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact x.2.2.1

end SpacetimeMetric

/-! ### 3. Electromagnetic Field Strength, Bianchi Identity, Gauge Invariance, and Divergence -/

section MaxwellCovariant

/-- Antisymmetric electromagnetic field-strength tensor $F_{\mu\nu} = \partial_\mu A_\nu -
\partial_\nu A_\mu$ (Eq. (2.1)). -/
def fieldStrength (A : (Fin 4 → ℝ) → Fin 4 → ℂ) (x : Fin 4 → ℝ) (μ ν : Fin 4) : ℂ :=
  partialCoord (fun y ↦ A y ν) μ x - partialCoord (fun y ↦ A y μ) ν x

theorem fieldStrength_def (A : (Fin 4 → ℝ) → Fin 4 → ℂ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    fieldStrength A x μ ν =
      partialCoord (fun y ↦ A y ν) μ x - partialCoord (fun y ↦ A y μ) ν x := by rfl

theorem fieldStrength_antisymm (A : (Fin 4 → ℝ) → Fin 4 → ℂ) (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    fieldStrength A x μ ν = -fieldStrength A x ν μ := by
  simp only [fieldStrength_def]; ring

@[simp, grind =]
theorem fieldStrength_self (A : (Fin 4 → ℝ) → Fin 4 → ℂ) (x : Fin 4 → ℝ) (μ : Fin 4) :
    fieldStrength A x μ μ = 0 := by
  simp only [fieldStrength_def, sub_self]

/-- **Bianchi identity** $\partial_\lambda F_{\mu\nu} + \partial_\mu F_{\nu\lambda} +
\partial_\nu F_{\lambda\mu} = 0$ for any $C^2$ four-potential $A_\mu$ (Eq. (2.1)). -/
theorem bianchi_fieldStrength {A : (Fin 4 → ℝ) → Fin 4 → ℂ} {x : Fin 4 → ℝ}
    (hA : ∀ α : Fin 4, ContDiffAt ℝ 2 (fun y ↦ A y α) x) (lam μ ν : Fin 4) :
    partialCoord (fun y ↦ fieldStrength A y μ ν) lam x +
      partialCoord (fun y ↦ fieldStrength A y ν lam) μ x +
      partialCoord (fun y ↦ fieldStrength A y lam μ) ν x = 0 := by
  have hdiff (α β : Fin 4) : DifferentiableAt ℝ (partialCoord (fun y ↦ A y α) β) x := by
    have h1 : ContDiffAt ℝ 1 (fun y ↦ fderiv ℝ (fun z ↦ A z α) y) x :=
      (hA α).fderiv_right (m := 1) le_rfl
    change DifferentiableAt ℝ
      ((ContinuousLinearMap.apply ℝ ℂ (Pi.single β (1 : ℝ))) ∘
        fun y ↦ fderiv ℝ (fun z ↦ A z α) y) x
    exact ((ContinuousLinearMap.apply ℝ ℂ (Pi.single β (1 : ℝ))).contDiff.contDiffAt.comp x
      h1).differentiableAt one_ne_zero
  have hd (α β γ : Fin 4) :
      partialCoord (fun y ↦ fieldStrength A y α β) γ x =
        partialCoord (partialCoord (fun y ↦ A y β) α) γ x -
          partialCoord (partialCoord (fun y ↦ A y α) β) γ x :=
    partialCoord_sub (hdiff β α) (hdiff α β)
  rw [hd μ ν lam, hd ν lam μ, hd lam μ ν,
    partialCoord_comm (hA ν) lam μ, partialCoord_comm (hA μ) ν lam,
    partialCoord_comm (hA lam) μ ν]
  ring

/-- **Gauge invariance** of $F_{\mu\nu}$ under $A_\mu \mapsto A_\mu + \partial_\mu \Lambda$ for
any $C^2$ gauge function $\Lambda$ (Eq. (2.1)). -/
theorem fieldStrength_gauge {A : (Fin 4 → ℝ) → Fin 4 → ℂ} {lam : (Fin 4 → ℝ) → ℂ}
    {x : Fin 4 → ℝ} (hA : ∀ α : Fin 4, DifferentiableAt ℝ (fun y ↦ A y α) x)
    (hlam : ContDiffAt ℝ 2 lam x) (μ ν : Fin 4) :
    fieldStrength (fun y α ↦ A y α + partialCoord lam α y) x μ ν =
      fieldStrength A x μ ν := by
  have hdlam (α : Fin 4) : DifferentiableAt ℝ (partialCoord lam α) x := by
    change DifferentiableAt ℝ
      ((ContinuousLinearMap.apply ℝ ℂ (Pi.single α (1 : ℝ))) ∘ fderiv ℝ lam) x
    exact ((ContinuousLinearMap.apply ℝ ℂ (Pi.single α (1 : ℝ))).contDiff.contDiffAt.comp x
      (hlam.fderiv_right (m := 1) le_rfl)).differentiableAt one_ne_zero
  simp only [fieldStrength_def]
  rw [partialCoord_add (hA ν) (hdlam ν), partialCoord_add (hA μ) (hdlam μ),
    partialCoord_comm hlam μ ν]
  ring

/-- Contravariant field strength $F^{\mu\nu} = g^{\mu\alpha} g^{\nu\beta} F_{\alpha\beta}$
with respect to the inverse metric `staticInvMetricMatrix f x` (Eqs. (2.1), (2.4)). -/
def contravariantField (f : ℝ → ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℂ)
    (x : Fin 4 → ℝ) (μ ν : Fin 4) : ℂ :=
  ∑ α : Fin 4, ∑ β : Fin 4,
    (staticInvMetricMatrix f x μ α : ℂ) * (staticInvMetricMatrix f x ν β : ℂ) *
      fieldStrength A x α β

theorem contravariantField_def (f : ℝ → ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℂ)
    (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    contravariantField f A x μ ν = ∑ α : Fin 4, ∑ β : Fin 4,
      (staticInvMetricMatrix f x μ α : ℂ) * (staticInvMetricMatrix f x ν β : ℂ) *
        fieldStrength A x α β := by rfl

/-- Because `staticInvMetricMatrix f x` is diagonal, $F^{\mu\nu} = g^{\mu\mu} g^{\nu\nu}
F_{\mu\nu}$ (no summation). -/
@[simp, grind =]
theorem contravariantField_apply (f : ℝ → ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℂ)
    (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    contravariantField f A x μ ν =
      (staticInvMetricMatrix f x μ μ : ℂ) * (staticInvMetricMatrix f x ν ν : ℂ) *
        fieldStrength A x μ ν := by
  rw [contravariantField_def, Finset.sum_eq_single μ]
  · rw [Finset.sum_eq_single ν]
    · intro β _ hβ
      rw [staticInvMetricMatrix_of_ne f x hβ.symm, Complex.ofReal_zero, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ ν) h
  · intro α _ hα
    refine Finset.sum_eq_zero fun β _ ↦ ?_
    rw [staticInvMetricMatrix_of_ne f x hα.symm, Complex.ofReal_zero, zero_mul, zero_mul]
  · intro h; exact absurd (Finset.mem_univ μ) h

/-- Antisymmetry of the contravariant field strength $F^{\mu\nu} = -F^{\nu\mu}$. -/
theorem contravariantField_antisymm (f : ℝ → ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℂ)
    (x : Fin 4 → ℝ) (μ ν : Fin 4) :
    contravariantField f A x μ ν = -contravariantField f A x ν μ := by
  simp only [contravariantField_apply]
  rw [fieldStrength_antisymm]
  ring

/-- **Covariant divergence of an antisymmetric `(2,0)`-tensor in chart frame** on any smooth
pseudo-Riemannian manifold `(M, g)` (`TauCeti.Manifold.ContMDiffNondegenerateMetric`):
$\nabla_\mu F^{\mu\nu} = \sum_\mu \partial_\mu F^{\mu\nu} +
\sum_{\mu,\lambda} \Gamma^\mu_{\mu\lambda} F^{\lambda\nu} +
\sum_{\mu,\lambda} \Gamma^\nu_{\mu\lambda} F^{\mu\lambda}$ in the chart
local frame at `α`. -/
def covariantDivAntisymChart
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (α : M) (F : M → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℂ)
    (x : M) (ν : Fin (Module.finrank ℝ E)) : ℂ :=
  let e := trivializationAt E (TangentSpace I) α
  let b := Module.finBasis ℝ E
  ∑ μ : Fin (Module.finrank ℝ E),
    (mvfderiv I (fun z ↦ (F z μ ν).re) x
      (Riemannian.Tensor.chartLocalFrame (I := I) α μ x) : ℂ) +
  ∑ μ : Fin (Module.finrank ℝ E),
    Complex.I *
      (mvfderiv I (fun z ↦ (F z μ ν).im) x
        (Riemannian.Tensor.chartLocalFrame (I := I) α μ x) : ℂ) +
  ∑ μ : Fin (Module.finrank ℝ E), ∑ lam : Fin (Module.finrank ℝ E),
    ((TauCeti.Manifold.christoffelSymbol I b e g.leviCivitaConnection μ lam μ x : ℝ) : ℂ) *
      F x lam ν +
  ∑ μ : Fin (Module.finrank ℝ E), ∑ lam : Fin (Module.finrank ℝ E),
    ((TauCeti.Manifold.christoffelSymbol I b e g.leviCivitaConnection μ lam ν x : ℝ) : ℂ) *
      F x μ lam

/-- **Covariant divergence equals density divergence** (Eq. (2.1)): for any smooth
pseudo-Riemannian metric `g : ContMDiffNondegenerateMetric`, any antisymmetric `C^1` tensor field
`F^{μν} = -F^{νμ}` satisfies
$$\nabla_\mu F^{\mu\nu} = \frac{1}{\rho_\alpha} \sum_\mu \partial_\mu(\rho_\alpha F^{\mu\nu})$$
because $\sum_{\mu,\lambda} \Gamma^\nu_{\mu\lambda} F^{\mu\lambda} = 0$ by torsion-freeness
($\Gamma^\nu_{\mu\lambda} = \Gamma^\nu_{\lambda\mu}$) and $\partial_\lambda \rho_\alpha =
\rho_\alpha \sum_\mu \Gamma^\mu_{\mu\lambda}$ (`mvfderiv_chartVolumeDensity_chartLocalFrame`). -/
theorem covariantDivAntisymChart_eq_density_div
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (g : TauCeti.Manifold.ContMDiffNondegenerateMetric (I := I) (M := M))
    (α : M) {x : M} (hx : x ∈ (trivializationAt E (TangentSpace I) α).baseSet)
    {F : M → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℂ}
    (hF_anti : ∀ μ ν, F x μ ν = -F x ν μ)
    (hF_diff : ∀ μ ν, MDiffAt (fun z ↦ (F z μ ν).re) x ∧ MDiffAt (fun z ↦ (F z μ ν).im) x)
    (ν : Fin (Module.finrank ℝ E)) :
    covariantDivAntisymChart g α F x ν =
      ((g.chartVolumeDensity α x : ℝ) : ℂ)⁻¹ *
        ∑ μ : Fin (Module.finrank ℝ E),
          ((mvfderiv I (fun z ↦ g.chartVolumeDensity α z * (F z μ ν).re) x
              (Riemannian.Tensor.chartLocalFrame (I := I) α μ x) : ℂ) +
            Complex.I *
              (mvfderiv I (fun z ↦ g.chartVolumeDensity α z * (F z μ ν).im) x
                (Riemannian.Tensor.chartLocalFrame (I := I) α μ x) : ℂ)) := by
  let _ : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le (n := ∞) (by simp)
  have ht : g.leviCivitaConnection.IsTorsionFree :=
    (CovariantDerivative.isTorsionFree_iff_torsion_eq_zero _).2
      g.isLeviCivitaConnection_leviCivitaConnection.torsion
  have hx_src : x ∈ (extChartAt I α).source := by simpa using hx
  let Γ : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → M → ℝ :=
    TauCeti.Manifold.christoffelSymbol I (Module.finBasis ℝ E)
      (trivializationAt E (TangentSpace I) α) g.leviCivitaConnection
  -- Torsion-free symmetry Γ^ν_{μλ} = Γ^ν_{λμ} kills the contraction against antisymmetric F^{μλ}.
  have hsymm_kill :
      ∑ μ, ∑ lam, (Γ μ lam ν x : ℂ) * F x μ lam = 0 := by
    have hswap :
        ∑ μ, ∑ lam, (Γ μ lam ν x : ℂ) * F x μ lam =
          -∑ μ, ∑ lam, (Γ μ lam ν x : ℂ) * F x μ lam := by
      calc
        ∑ μ, ∑ lam, (Γ μ lam ν x : ℂ) * F x μ lam
            = ∑ lam, ∑ μ, (Γ μ lam ν x : ℂ) * F x μ lam := Finset.sum_comm
        _ = ∑ lam, ∑ μ, (Γ lam μ ν x : ℂ) * (-F x lam μ) := by
          refine Finset.sum_congr rfl fun lam _ ↦ Finset.sum_congr rfl fun μ _ ↦ ?_
          dsimp only [Γ]
          rw [TauCeti.Manifold.christoffelSymbol_comm ht (Module.finBasis ℝ E) α hx_src μ lam ν,
            hF_anti μ lam]
        _ = -∑ lam, ∑ μ, (Γ lam μ ν x : ℂ) * F x lam μ := by
          simp only [mul_neg, Finset.sum_neg_distrib]
    linear_combination hswap / 2
  have hρ_diff : MDiffAt (g.chartVolumeDensity α) x :=
    (((g.contMDiffOn_chartVolumeDensity α).of_le (by simp)).contMDiffAt
      ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hx)).mdifferentiableAt
        one_ne_zero
  have hρ_pos : (g.chartVolumeDensity α x : ℝ) ≠ 0 := (g.chartVolumeDensity_pos α hx).ne'
  have hρ_deriv (lam : Fin (Module.finrank ℝ E)) :
      mvfderiv I (g.chartVolumeDensity α) x (Riemannian.Tensor.chartLocalFrame (I := I) α lam x) =
        g.chartVolumeDensity α x * ∑ k, Γ k lam k x :=
    g.mvfderiv_chartVolumeDensity_chartLocalFrame α hx lam
  -- Product rule on ρ * F.re and ρ * F.im in each direction μ.
  have hprod_re (μ : Fin (Module.finrank ℝ E)) :
      mvfderiv I (fun z ↦ g.chartVolumeDensity α z * (F z μ ν).re) x
          (Riemannian.Tensor.chartLocalFrame (I := I) α μ x) =
        g.chartVolumeDensity α x *
          mvfderiv I (fun z ↦ (F z μ ν).re) x
            (Riemannian.Tensor.chartLocalFrame (I := I) α μ x) +
          (F x μ ν).re *
            (g.chartVolumeDensity α x * ∑ k, Γ k μ k x) := by
    have h := congrArg (fun L ↦ L (Riemannian.Tensor.chartLocalFrame (I := I) α μ x))
      (mvfderiv_mul hρ_diff (hF_diff μ ν).1)
    change mvfderiv I (fun z ↦ g.chartVolumeDensity α z * (F z μ ν).re) x _ = _ at h
    rw [h, add_apply, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul, hρ_deriv μ]
  have hprod_im (μ : Fin (Module.finrank ℝ E)) :
      mvfderiv I (fun z ↦ g.chartVolumeDensity α z * (F z μ ν).im) x
          (Riemannian.Tensor.chartLocalFrame (I := I) α μ x) =
        g.chartVolumeDensity α x *
          mvfderiv I (fun z ↦ (F z μ ν).im) x
            (Riemannian.Tensor.chartLocalFrame (I := I) α μ x) +
          (F x μ ν).im *
            (g.chartVolumeDensity α x * ∑ k, Γ k μ k x) := by
    have h := congrArg (fun L ↦ L (Riemannian.Tensor.chartLocalFrame (I := I) α μ x))
      (mvfderiv_mul hρ_diff (hF_diff μ ν).2)
    change mvfderiv I (fun z ↦ g.chartVolumeDensity α z * (F z μ ν).im) x _ = _ at h
    rw [h, add_apply, smul_apply, smul_eq_mul, smul_apply, smul_eq_mul, hρ_deriv μ]
  rw [covariantDivAntisymChart, hsymm_kill, add_zero]
  simp only [hprod_re, hprod_im, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum]
  have hCρ : ((g.chartVolumeDensity α x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos
  have hsum_F (lam : Fin (Module.finrank ℝ E)) :
      ((F x lam ν).re : ℂ) + Complex.I * ((F x lam ν).im : ℂ) = F x lam ν := by
    simpa [add_comm, mul_comm] using Complex.re_add_im (F x lam ν)
  have hswap_gamma :
      (∑ μ, ∑ lam, (Γ μ lam μ x : ℂ) * F x lam ν) =
        ∑ lam, F x lam ν * ∑ k, (Γ k lam k x : ℂ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun lam _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_comm]
  rw [hswap_gamma]
  calc
    ∑ μ, (mvfderiv I (fun z ↦ (F z μ ν).re) x
        (Riemannian.Tensor.chartLocalFrame (I := I) α μ x) : ℂ) +
      ∑ μ, Complex.I * (mvfderiv I (fun z ↦ (F z μ ν).im) x
        (Riemannian.Tensor.chartLocalFrame (I := I) α μ x) : ℂ) +
      ∑ lam, F x lam ν * ∑ k, (Γ k lam k x : ℂ)
        = ((g.chartVolumeDensity α x : ℝ) : ℂ)⁻¹ *
            (((g.chartVolumeDensity α x : ℝ) : ℂ) *
              (∑ μ, ((mvfderiv I (fun z ↦ (F z μ ν).re) x
                  (Riemannian.Tensor.chartLocalFrame (I := I) α μ x) : ℂ) +
                Complex.I * (mvfderiv I (fun z ↦ (F z μ ν).im) x
                  (Riemannian.Tensor.chartLocalFrame (I := I) α μ x) : ℂ)) +
               ∑ μ, F x μ ν * ∑ k, (Γ k μ k x : ℂ))) := by
      rw [← mul_assoc, inv_mul_cancel₀ hCρ, one_mul, Finset.sum_add_distrib]
    _ = ((g.chartVolumeDensity α x : ℝ) : ℂ)⁻¹ *
          ∑ μ, ((((g.chartVolumeDensity α x : ℝ) : ℂ) *
              (mvfderiv I (fun z ↦ (F z μ ν).re) x
                (Riemannian.Tensor.chartLocalFrame (I := I) α μ x) : ℂ) +
              ((F x μ ν).re : ℂ) *
                (((g.chartVolumeDensity α x : ℝ) : ℂ) * ∑ k, (Γ k μ k x : ℂ))) +
            Complex.I * (((g.chartVolumeDensity α x : ℝ) : ℂ) *
              (mvfderiv I (fun z ↦ (F z μ ν).im) x
                (Riemannian.Tensor.chartLocalFrame (I := I) α μ x) : ℂ) +
              ((F x μ ν).im : ℂ) *
                (((g.chartVolumeDensity α x : ℝ) : ℂ) * ∑ k, (Γ k μ k x : ℂ)))) := by
      congr 1
      rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ ↦ ?_
      nth_rw 1 [← hsum_F μ]
      ring

/-- Coordinate Maxwell divergence $\frac{1}{\sqrt{-g}} \partial_\mu(\sqrt{-g}\, F^{\mu\nu})$ with
$\sqrt{-g} = r^2 \sin\theta$ in static spherically symmetric coordinates (Eq. (2.1)). -/
def maxwellDensityDiv (f : ℝ → ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℂ)
    (x : Fin 4 → ℝ) (ν : Fin 4) : ℂ :=
  ((x 1 ^ 2 * Real.sin (x 2) : ℝ) : ℂ)⁻¹ *
    ∑ μ : Fin 4,
      partialCoord (fun y ↦ ((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) * contravariantField f A y μ ν) μ x

theorem maxwellDensityDiv_def (f : ℝ → ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℂ)
    (x : Fin 4 → ℝ) (ν : Fin 4) :
    maxwellDensityDiv f A x ν = ((x 1 ^ 2 * Real.sin (x 2) : ℝ) : ℂ)⁻¹ *
      ∑ μ : Fin 4,
        partialCoord (fun y ↦ ((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) *
          contravariantField f A y μ ν) μ x := by rfl

/-- Source-free curved-spacetime Maxwell equations $\nabla_\mu F^{\mu\nu} = 0$ in the static
spherically symmetric coordinate chart (Eq. (2.1)). -/
def SatisfiesMaxwellEquations (f : ℝ → ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℂ)
    (x : Fin 4 → ℝ) : Prop :=
  ∀ ν : Fin 4, maxwellDensityDiv f A x ν = 0

theorem satisfiesMaxwellEquations_def (f : ℝ → ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℂ)
    (x : Fin 4 → ℝ) :
    SatisfiesMaxwellEquations f A x = (∀ ν : Fin 4, maxwellDensityDiv f A x ν = 0) := by rfl

@[simp, grind =]
theorem satisfiesMaxwellEquations_iff (f : ℝ → ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℂ)
    (x : Fin 4 → ℝ) :
    SatisfiesMaxwellEquations f A x ↔ ∀ ν : Fin 4, maxwellDensityDiv f A x ν = 0 := by rfl

/-- On `staticSphericalSet f`, `SatisfiesMaxwellEquations f A x` holds iff the conserved flux
sum $\sum_\mu \partial_\mu (r^2 \sin\theta\, F^{\mu\nu})$ vanishes for all $\nu$. -/
theorem satisfiesMaxwellEquations_iff_sum_partialCoord {f : ℝ → ℝ}
    {A : (Fin 4 → ℝ) → Fin 4 → ℂ} {x : Fin 4 → ℝ} (hx : x ∈ staticSphericalSet f) :
    SatisfiesMaxwellEquations f A x ↔
      ∀ ν : Fin 4,
        ∑ μ : Fin 4,
          partialCoord (fun y ↦ ((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) *
            contravariantField f A y μ ν) μ x = 0 := by
  have hρ_pos : 0 < x 1 ^ 2 * Real.sin (x 2) :=
    mul_pos (sq_pos_of_pos hx.1) (Real.sin_pos_of_mem_Ioo hx.2.2)
  have hC : ((x 1 ^ 2 * Real.sin (x 2) : ℝ) : ℂ)⁻¹ ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr hρ_pos.ne')
  simp only [satisfiesMaxwellEquations_iff, maxwellDensityDiv_def, mul_eq_zero, hC, false_or]

end MaxwellCovariant

end Papers.arxiv_2604_07371
