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

public import PaperLib.Geometry.GeometricFlowsMinMax.HawkingMass
public import Papers.arxiv_2604_07371.Spacetime
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Schwarzschild Exterior Spacetime, Effective Potential, and Optical Refractive Index

Formalizes Sections 3 and 4 (`\label{sec:Schwarzschild}` and `\label{sec:refractive-index}`,
Eqs. (3.1)--(4.11)) of Guvendi, Mustafa, Gurtas Dogan, and Hassanabadi (`arXiv:2604.07371v2`):

* **Schwarzschild exterior spacetime**: smoothness, positivity, and derivatives of
  `TauCeti.schwarzschildMetricCoeff M r = 1 - 2 * M / r`, together with the exterior Lorentzian
  manifold `(schwSpacetimeDomain M, schwMetric M, schwTimeOrientation M)` built on
  `staticSphericalDomain` and `staticSphericalMetric`.
* **Effective potential**: `emEffectivePotential f ℓ r` (Eq. 3.2) and
  `schwEffectivePotential M ℓ r` (Eq. 3.3 and expanded form), together with flat-space $r^{-2}$
  asymptotics at $\infty$ and horizon divergence
  $(r - 2M)^2 V_{\mathrm{EM}}^{\mathrm{Schw}}(r) \to -1/4$ as $r \to 2M^+$.
* **Effective refractive index & Helmholtz bridge**: `effectiveRefractiveIndexSq`,
  `schwRefractiveIndexSq`, `schwRefractiveIndex`, and equivalence with the radial Helmholtz form.
* **Near-horizon & far-field optics**: exact near-horizon limit
  $(r - 2M)^2 n_{\mathrm{Schw}}^2 \to 4M^2 + 1/(4\omega^2)$, exact lapse integral
  $\int_{r_0}^R f(r)^{-1}\,dr$, divergence of optical path length as $r_0 \to 2M^+$, and the
  sharp far-field expansion $n_{\mathrm{Schw}}(r,\omega) = 1 + 2M/r + (4M^2 - \ell(\ell+1)/
  (2\omega^2))/r^2 + \mathcal{O}(r^{-3})$ (recovering $1 - \ell(\ell+1)/(2\omega^2 r^2) +
  \mathcal{O}(r^{-3})$ at $M = 0$).
* **Propagation regimes, turning points, & linear expansion**: exact sign criteria
  $n^2 > 0 \iff \omega^2 > f(r)^2 V_{\mathrm{EM}}(r)$, low-frequency evanescent limit,
  high-frequency geometric-optics limit, turning-point polynomial `turningPointPoly`, existence
  of two turning points straddling $r = 3M$ at low frequency, global positivity above the
  photon-sphere barrier threshold, and $\mathcal{O}((r - r_t)^2)$ linear expansion at turning
  points.

## Main declarations

* `schwarzschildMetricCoeff_pos`, `hasDerivAt_schwarzschildMetricCoeff`,
  `hasDerivAt_deriv_schwarzschildMetricCoeff`, `contDiffOn_schwarzschildMetricCoeff`,
  `schwSpacetimeDomain`, `schwMetric`, `isLorentzianMetric_schwMetric`, `schwTimeOrientation`.
* `emEffectivePotential`, `schwEffectivePotential`, `emEffectivePotential_schwarzschild`,
  `schwEffectivePotential_eq_expanded`, `tendsto_sq_mul_schwEffectivePotential_atTop`,
  `tendsto_sub_sq_mul_schwEffectivePotential_horizon`, `tendsto_schwEffectivePotential_horizon`.
* `effectiveRefractiveIndexSq`, `schwRefractiveIndexSq`, `schwRefractiveIndex`,
  `effectiveRefractiveIndexSq_schwarzschild`, `helmholtz_coeff_eq_omega_sq_mul_refractiveIndexSq`,
  `helmholtz_iff_master_ode`.
* `tendsto_sub_sq_mul_schwRefractiveIndexSq_horizon`,
  `tendsto_lapse_mul_schwRefractiveIndex_horizon`, `integral_inv_schwarzschildMetricCoeff`,
  `tendsto_opticalPathLength_horizon`.
* `tendsto_schwRefractiveIndex_atTop`, `schwRefractiveIndex_isBigO_atTop`,
  `schwRefractiveIndex_zero_mass_isBigO_atTop`.
* `effectiveRefractiveIndexSq_pos_iff`, `effectiveRefractiveIndexSq_neg_iff`,
  `tendsto_low_freq_evanescent`, `tendsto_schwRefractiveIndex_high_freq`.
* `turningPointPoly`, `schwRefractiveIndexSq_eq_turningPointPoly_div`,
  `schwRefractiveIndexSq_eq_zero_iff`, `exists_two_turningPoints`,
  `schwRefractiveIndexSq_pos_of_large_freq`, `hasDerivAt_schwRefractiveIndexSq`,
  `schwRefractiveIndexSq_linear_expansion_turningPoint`.

## Source correspondence

Corresponds to `main.tex` Sections `\label{sec:Schwarzschild}`
(Eqs. (3.1)--(3.5)) and `\label{sec:refractive-index}` (Eqs. (4.1)--(4.11), Figure
`\label{fig:ref-index-SCHW}`) of `arXiv:2604.07371v2`.

## Formalization Notes

* Section 4 (L410): claims curvature terms scale more weakly than $\epsilon^{-2}$ near $r = 2M^+$,
  concluding $n_{\mathrm{Schw}} \simeq 1/f(r)$; repaired to
  $(r - 2M)^2 n_{\mathrm{Schw}}^2 \to 4M^2 + 1/(4\omega^2)$ and
  $f(r) n_{\mathrm{Schw}} \to \sqrt{1 + 1/(16 M^2 \omega^2)}$.
* Section 4, Eq. (4.6) (L428--435): omits $+2M/r + 4M^2/r^2$ in the $r \to \infty$ expansion;
  repaired in `schwRefractiveIndex_isBigO_atTop`.
* Section 4, Eqs. (4.7)--(4.8) (L437--443): states $\omega^2 \gtrless V_{\mathrm{EM}}(r)$
  instead of $\omega^2 \gtrless f(r)^2 V_{\mathrm{EM}}(r)$; repaired in
  `effectiveRefractiveIndexSq_pos_iff` and `effectiveRefractiveIndexSq_neg_iff`.
-/

public section

noncomputable section

open Asymptotics Filter Set
open scoped Topology

namespace Papers.arxiv_2604_07371

/-! ### 1. Schwarzschild Lapse Function and Exterior Lorentzian Spacetime -/

section SchwarzschildSpacetime

open scoped ContDiff Manifold

/-- For nonnegative mass `M` and `r > 2 * M`, the Schwarzschild metric coefficient
`1 - 2 * M / r` is strictly positive. -/
theorem schwarzschildMetricCoeff_pos {M r : ℝ} (hM : 0 ≤ M) (hr : 2 * M < r) :
    0 < TauCeti.schwarzschildMetricCoeff M r := by
  have hr0 : 0 < r := by linarith
  rw [TauCeti.schwarzschildMetricCoeff_apply, sub_pos, div_lt_one hr0]
  exact hr

/-- Rewrites `TauCeti.schwarzschildMetricCoeff M r` as `(r - 2 * M) / r` for `r ≠ 0`. -/
theorem schwarzschildMetricCoeff_eq_sub_div (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    TauCeti.schwarzschildMetricCoeff M r = (r - 2 * M) / r := by
  rw [TauCeti.schwarzschildMetricCoeff_apply]
  field_simp [hr]

/-- For `r ≠ 0`, `TauCeti.schwarzschildMetricCoeff M r ≠ 0` iff `r - 2 * M ≠ 0`. -/
theorem schwarzschildMetricCoeff_ne_zero_iff {M r : ℝ} (hr : r ≠ 0) :
    TauCeti.schwarzschildMetricCoeff M r ≠ 0 ↔ r - 2 * M ≠ 0 := by
  rw [schwarzschildMetricCoeff_eq_sub_div M hr, div_ne_zero_iff]
  simp [hr]

/-- First derivative of `TauCeti.schwarzschildMetricCoeff M`:
$f'(r) = 2M / r^2$ for $r \neq 0$. -/
theorem hasDerivAt_schwarzschildMetricCoeff (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (TauCeti.schwarzschildMetricCoeff M) (2 * M / r ^ 2) r := by
  have hinv := (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_inv hr).const_mul (2 * M))
  rw [show (0 : ℝ) - 2 * M * -(r ^ 2)⁻¹ = 2 * M / r ^ 2 by ring] at hinv
  refine hinv.congr_of_eventuallyEq ?_
  filter_upwards with s
  change TauCeti.schwarzschildMetricCoeff M s = 1 - 2 * M * s⁻¹
  rw [TauCeti.schwarzschildMetricCoeff_apply, div_eq_mul_inv]

/-- Pointwise `deriv` of `TauCeti.schwarzschildMetricCoeff M` at `r ≠ 0`. -/
theorem deriv_schwarzschildMetricCoeff (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (TauCeti.schwarzschildMetricCoeff M) r = 2 * M / r ^ 2 :=
  (hasDerivAt_schwarzschildMetricCoeff M hr).deriv

/-- Second derivative of `TauCeti.schwarzschildMetricCoeff M`:
$f''(r) = -4M / r^3$ for $r \neq 0$. -/
theorem hasDerivAt_deriv_schwarzschildMetricCoeff (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    HasDerivAt (deriv (TauCeti.schwarzschildMetricCoeff M)) (-4 * M / r ^ 3) r := by
  have hsq : HasDerivAt (fun s : ℝ ↦ 2 * M * (s ^ 2)⁻¹) (-4 * M / r ^ 3) r := by
    convert ((hasDerivAt_pow 2 r).inv (pow_ne_zero 2 hr)).const_mul (2 * M) using 1
    field_simp [hr]
    ring
  refine hsq.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_compl_singleton.mem_nhds hr] with s hs
  rw [deriv_schwarzschildMetricCoeff M hs, div_eq_mul_inv]

/-- Pointwise second `deriv` of `TauCeti.schwarzschildMetricCoeff M` at `r ≠ 0`. -/
theorem deriv_deriv_schwarzschildMetricCoeff (M : ℝ) {r : ℝ} (hr : r ≠ 0) :
    deriv (deriv (TauCeti.schwarzschildMetricCoeff M)) r = -4 * M / r ^ 3 :=
  (hasDerivAt_deriv_schwarzschildMetricCoeff M hr).deriv

/-- `TauCeti.schwarzschildMetricCoeff M` is $C^\infty$ on $(0, \infty)$. -/
theorem contDiffOn_schwarzschildMetricCoeff (M : ℝ) :
    ContDiffOn ℝ ∞ (TauCeti.schwarzschildMetricCoeff M) (Set.Ioi 0) := by
  have heq : TauCeti.schwarzschildMetricCoeff M = fun r : ℝ ↦ 1 - 2 * M / r := by
    ext r; exact TauCeti.schwarzschildMetricCoeff_apply M r
  rw [heq]
  exact contDiffOn_const.sub (contDiffOn_const.div contDiffOn_id fun _ hx ↦ ne_of_gt hx)

/-- Exterior Schwarzschild coordinate domain $\{(t, r, \theta, \phi) : r > 0,\ 1 - 2M/r > 0,\
\theta \in (0, \pi)\}$. -/
@[expose] def schwSpacetimeDomain (M : ℝ) : TopologicalSpace.Opens (Fin 4 → ℝ) :=
  staticSphericalDomain (TauCeti.schwarzschildMetricCoeff M)
    (contDiffOn_schwarzschildMetricCoeff M).continuousOn

theorem schwSpacetimeDomain_def (M : ℝ) :
    schwSpacetimeDomain M =
      staticSphericalDomain (TauCeti.schwarzschildMetricCoeff M)
        (contDiffOn_schwarzschildMetricCoeff M).continuousOn := by rfl

@[simp, grind =]
theorem mem_schwSpacetimeDomain_iff (M : ℝ) {x : Fin 4 → ℝ} :
    x ∈ schwSpacetimeDomain M ↔
      0 < x 1 ∧ 0 < TauCeti.schwarzschildMetricCoeff M (x 1) ∧
        x 2 ∈ Set.Ioo (0 : ℝ) Real.pi := by
  rw [schwSpacetimeDomain_def, mem_staticSphericalDomain_iff]

/-- For `M ≥ 0`, membership in `schwSpacetimeDomain M` simplifies to $r > 2M$ and
$\theta \in (0, \pi)$. -/
theorem mem_schwSpacetimeDomain_iff_of_nonneg {M : ℝ} (hM : 0 ≤ M) {x : Fin 4 → ℝ} :
    x ∈ schwSpacetimeDomain M ↔ 2 * M < x 1 ∧ x 2 ∈ Set.Ioo (0 : ℝ) Real.pi := by
  rw [mem_schwSpacetimeDomain_iff]
  constructor
  · rintro ⟨hr, hf, hθ⟩
    rw [TauCeti.schwarzschildMetricCoeff_apply, sub_pos, div_lt_one hr] at hf
    exact ⟨hf, hθ⟩
  · rintro ⟨hr, hθ⟩
    exact ⟨by linarith, schwarzschildMetricCoeff_pos hM hr, hθ⟩

theorem coe_schwSpacetimeDomain (M : ℝ) :
    (schwSpacetimeDomain M : Set (Fin 4 → ℝ)) =
      staticSphericalSet (TauCeti.schwarzschildMetricCoeff M) := by
  rw [schwSpacetimeDomain_def, coe_staticSphericalDomain]

/-- Exterior Schwarzschild Lorentzian metric packaged as a genuine
`TauCeti.Manifold.ContMDiffNondegenerateMetric` on `schwSpacetimeDomain M`. -/
@[expose] def schwMetric (M : ℝ) :
    TauCeti.Manifold.ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, Fin 4 → ℝ)) (M := schwSpacetimeDomain M) :=
  staticSphericalMetric (TauCeti.schwarzschildMetricCoeff M)
    (contDiffOn_schwarzschildMetricCoeff M)

theorem schwMetric_def (M : ℝ) :
    schwMetric M =
      staticSphericalMetric (TauCeti.schwarzschildMetricCoeff M)
        (contDiffOn_schwarzschildMetricCoeff M) := by rfl

@[simp, grind =]
theorem schwMetric_apply (M : ℝ) (x : schwSpacetimeDomain M)
    (v w : TangentSpace 𝓘(ℝ, Fin 4 → ℝ) x) :
    schwMetric M x v w =
      let v' := NormedSpace.fromTangentSpace x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x v);
      let w' := NormedSpace.fromTangentSpace x.1
        (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(ℝ, Fin 4 → ℝ)) x w);
      -TauCeti.schwarzschildMetricCoeff M (x.1 1) * (v' 0 * w' 0) +
        (TauCeti.schwarzschildMetricCoeff M (x.1 1))⁻¹ * (v' 1 * w' 1) +
        x.1 1 ^ 2 * (v' 2 * w' 2) + x.1 1 ^ 2 * Real.sin (x.1 2) ^ 2 * (v' 3 * w' 3) := by
  exact staticSphericalMetric_apply (contDiffOn_schwarzschildMetricCoeff M) x v w

/-- `schwMetric M` is a genuine 4D Lorentzian metric of signature `(3, 1)`. -/
theorem isLorentzianMetric_schwMetric (M : ℝ) :
    TauCeti.Manifold.IsLorentzianMetric 3 (schwMetric M) :=
  isLorentzianMetric_staticSphericalMetric (contDiffOn_schwarzschildMetricCoeff M)

/-- Canonical future time orientation $\partial_t$ on `(schwSpacetimeDomain M, schwMetric M)`. -/
@[expose] def schwTimeOrientation (M : ℝ) : TauCeti.Manifold.TimeOrientation (schwMetric M) :=
  staticTimeOrientation (TauCeti.schwarzschildMetricCoeff M)
    (contDiffOn_schwarzschildMetricCoeff M)

theorem schwTimeOrientation_def (M : ℝ) :
    schwTimeOrientation M =
      staticTimeOrientation (TauCeti.schwarzschildMetricCoeff M)
        (contDiffOn_schwarzschildMetricCoeff M) := by rfl

end SchwarzschildSpacetime

/-! ### 2. Electromagnetic Effective Potential and Schwarzschild Asymptotics -/

section EffectivePotential

/-- Electromagnetic effective potential $V_{\mathrm{EM}}(r) = \frac{\ell(\ell+1)}{r^2 f(r)} -
\frac{f'(r)^2}{4 f(r)^2} + \frac{f''(r)}{2 f(r)}$ (Eq. (3.2)). -/
def emEffectivePotential (f : ℝ → ℝ) (ℓ : ℕ) (r : ℝ) : ℝ :=
  ((ℓ : ℝ) * (ℓ + 1)) / (r ^ 2 * f r) - deriv f r ^ 2 / (4 * f r ^ 2) +
    deriv (deriv f) r / (2 * f r)

theorem emEffectivePotential_def (f : ℝ → ℝ) (ℓ : ℕ) :
    emEffectivePotential f ℓ = fun r ↦
      ((ℓ : ℝ) * (ℓ + 1)) / (r ^ 2 * f r) - deriv f r ^ 2 / (4 * f r ^ 2) +
        deriv (deriv f) r / (2 * f r) := by rfl

@[simp, grind =]
theorem emEffectivePotential_apply (f : ℝ → ℝ) (ℓ : ℕ) (r : ℝ) :
    emEffectivePotential f ℓ r =
      ((ℓ : ℝ) * (ℓ + 1)) / (r ^ 2 * f r) - deriv f r ^ 2 / (4 * f r ^ 2) +
        deriv (deriv f) r / (2 * f r) := by rfl

/-- Schwarzschild electromagnetic effective potential $V_{\mathrm{EM}}^{\mathrm{Schw}}(r)$
in Eq. (3.3). -/
def schwEffectivePotential (M : ℝ) (ℓ : ℕ) (r : ℝ) : ℝ :=
  ((ℓ : ℝ) * (ℓ + 1)) / (r ^ 2 * TauCeti.schwarzschildMetricCoeff M r) -
    M ^ 2 / (r ^ 4 * TauCeti.schwarzschildMetricCoeff M r ^ 2) -
    (2 * M) / (r ^ 3 * TauCeti.schwarzschildMetricCoeff M r)

theorem schwEffectivePotential_def (M : ℝ) (ℓ : ℕ) :
    schwEffectivePotential M ℓ = fun r ↦
      ((ℓ : ℝ) * (ℓ + 1)) / (r ^ 2 * TauCeti.schwarzschildMetricCoeff M r) -
        M ^ 2 / (r ^ 4 * TauCeti.schwarzschildMetricCoeff M r ^ 2) -
        (2 * M) / (r ^ 3 * TauCeti.schwarzschildMetricCoeff M r) := by rfl

@[simp, grind =]
theorem schwEffectivePotential_apply (M : ℝ) (ℓ : ℕ) (r : ℝ) :
    schwEffectivePotential M ℓ r =
      ((ℓ : ℝ) * (ℓ + 1)) / (r ^ 2 * TauCeti.schwarzschildMetricCoeff M r) -
        M ^ 2 / (r ^ 4 * TauCeti.schwarzschildMetricCoeff M r ^ 2) -
        (2 * M) / (r ^ 3 * TauCeti.schwarzschildMetricCoeff M r) := by rfl

/-- Specialization of `emEffectivePotential` to `TauCeti.schwarzschildMetricCoeff M` gives
`schwEffectivePotential M` whenever `0 < r` and `TauCeti.schwarzschildMetricCoeff M r ≠ 0`. -/
theorem emEffectivePotential_schwarzschild {M r : ℝ} (ℓ : ℕ) (hr : 0 < r)
    (hf : TauCeti.schwarzschildMetricCoeff M r ≠ 0) :
    emEffectivePotential (TauCeti.schwarzschildMetricCoeff M) ℓ r =
      schwEffectivePotential M ℓ r := by
  rw [emEffectivePotential_apply, schwEffectivePotential_apply,
    deriv_schwarzschildMetricCoeff M hr.ne', deriv_deriv_schwarzschildMetricCoeff M hr.ne']
  field_simp [hr.ne', hf]
  ring

/-- Expanded Schwarzschild effective potential as a rational function of $r$ and $r - 2M$. -/
theorem schwEffectivePotential_eq_expanded {M r : ℝ} (ℓ : ℕ) (hr : r ≠ 0)
    (hrM : r - 2 * M ≠ 0) :
    schwEffectivePotential M ℓ r =
      (r * (r - 2 * M) * ((ℓ : ℝ) * (ℓ + 1))) / (r ^ 2 * (r - 2 * M) ^ 2) -
        M ^ 2 / (r ^ 2 * (r - 2 * M) ^ 2) -
        (2 * M) / (r ^ 2 * (r - 2 * M)) := by
  rw [schwEffectivePotential_apply, schwarzschildMetricCoeff_eq_sub_div M hr]
  field_simp [hr, hrM]

private theorem tendsto_sub_const_atTop (c : ℝ) :
    Filter.Tendsto (fun r : ℝ ↦ r - c) Filter.atTop Filter.atTop :=
  Filter.tendsto_atTop.2 fun b ↦ eventually_atTop.2 ⟨b + c, fun _ hr ↦ by linarith⟩

/-- Asymptotic flat-space centrifugal barrier: $r^2 V_{\mathrm{EM}}^{\mathrm{Schw}}(r) \to
\ell(\ell+1)$ as $r \to \infty$. -/
theorem tendsto_sq_mul_schwEffectivePotential_atTop (M : ℝ) (ℓ : ℕ) :
    Filter.Tendsto (fun r ↦ r ^ 2 * schwEffectivePotential M ℓ r) Filter.atTop
      (𝓝 ((ℓ : ℝ) * (ℓ + 1))) := by
  have hev : (fun r ↦ r ^ 2 * schwEffectivePotential M ℓ r) =ᶠ[Filter.atTop]
      (fun r ↦ ((ℓ : ℝ) * (ℓ + 1)) / (1 - 2 * M / r) - M ^ 2 / (r - 2 * M) ^ 2 -
        (2 * M) / (r - 2 * M)) := by
    filter_upwards [eventually_gt_atTop (max 0 (2 * M))] with r hr
    have hr0 : r ≠ 0 := (lt_of_le_of_lt (le_max_left _ _) hr).ne'
    have hrM : r - 2 * M ≠ 0 := sub_ne_zero.mpr (lt_of_le_of_lt (le_max_right _ _) hr).ne'
    rw [schwEffectivePotential_eq_expanded ℓ hr0 hrM]
    field_simp [hr0, hrM]
  have hden : Filter.Tendsto (fun r : ℝ ↦ 1 - 2 * M / r) Filter.atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := 2 * M)).div_atTop tendsto_id)
  have hsub := tendsto_sub_const_atTop (2 * M)
  have hsub_sq := (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hsub
  have hlim : Filter.Tendsto
      (fun r : ℝ ↦ ((ℓ : ℝ) * (ℓ + 1)) / (1 - 2 * M / r) - M ^ 2 / (r - 2 * M) ^ 2 -
        (2 * M) / (r - 2 * M))
      Filter.atTop (𝓝 ((ℓ : ℝ) * (ℓ + 1))) := by
    have h1 := (tendsto_const_nhds (x := (ℓ : ℝ) * (ℓ + 1))).div hden one_ne_zero
    have h2 := (tendsto_const_nhds (x := M ^ 2)).div_atTop hsub_sq
    have h3 := (tendsto_const_nhds (x := 2 * M)).div_atTop hsub
    simpa using (h1.sub h2).sub h3
  exact hlim.congr' hev.symm

/-- Near-horizon scaling of the effective potential:
$(r - 2M)^2 V_{\mathrm{EM}}^{\mathrm{Schw}}(r) \to -1/4$ as $r \to 2M^+$ for $M > 0$. -/
theorem tendsto_sub_sq_mul_schwEffectivePotential_horizon {M : ℝ} (hM : 0 < M) (ℓ : ℕ) :
    Filter.Tendsto (fun r ↦ (r - 2 * M) ^ 2 * schwEffectivePotential M ℓ r)
      (𝓝[>] (2 * M)) (𝓝 (-1 / 4 : ℝ)) := by
  have hev : (fun r ↦ (r - 2 * M) ^ 2 * schwEffectivePotential M ℓ r) =ᶠ[𝓝[>] (2 * M)]
      (fun r ↦ ((ℓ : ℝ) * (ℓ + 1)) * (r - 2 * M) / r - M ^ 2 / r ^ 2 -
        2 * M * (r - 2 * M) / r ^ 2) := by
    filter_upwards [eventually_mem_nhdsWithin] with r (hr : 2 * M < r)
    have hr0 : r ≠ 0 := by linarith
    have hrM : r - 2 * M ≠ 0 := sub_ne_zero.mpr hr.ne'
    rw [schwEffectivePotential_eq_expanded ℓ hr0 hrM]
    field_simp [hr0, hrM]
  have h2M : (2 * M : ℝ) ≠ 0 := by positivity
  have hc : ContinuousAt
      (fun r : ℝ ↦ ((ℓ : ℝ) * (ℓ + 1)) * (r - 2 * M) / r - M ^ 2 / r ^ 2 -
        2 * M * (r - 2 * M) / r ^ 2) (2 * M) := by
    fun_prop (disch := first | exact h2M | exact pow_ne_zero 2 h2M)
  have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (2 * M)))
  rw [show ((ℓ : ℝ) * (ℓ + 1)) * (2 * M - 2 * M) / (2 * M) - M ^ 2 / (2 * M) ^ 2 -
      2 * M * (2 * M - 2 * M) / (2 * M) ^ 2 = -1 / 4 by
    field_simp [hM.ne']; ring] at hlim
  exact hlim.congr' hev.symm

/-- Near-horizon divergence of the effective potential:
$V_{\mathrm{EM}}^{\mathrm{Schw}}(r) \to -\infty$ as $r \to 2M^+$ for $M > 0$. -/
theorem tendsto_schwEffectivePotential_horizon {M : ℝ} (hM : 0 < M) (ℓ : ℕ) :
    Filter.Tendsto (schwEffectivePotential M ℓ) (𝓝[>] (2 * M)) Filter.atBot := by
  have hev : schwEffectivePotential M ℓ =ᶠ[𝓝[>] (2 * M)]
      (fun r ↦ ((r - 2 * M) ^ 2 * schwEffectivePotential M ℓ r) * ((r - 2 * M) ^ 2)⁻¹) := by
    filter_upwards [eventually_mem_nhdsWithin] with r (hr : 2 * M < r)
    have hrM : r - 2 * M ≠ 0 := sub_ne_zero.mpr hr.ne'
    field_simp [hrM]
  have hsub : Filter.Tendsto (fun r : ℝ ↦ (r - 2 * M) ^ 2) (𝓝[>] (2 * M)) (𝓝[>] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, eventually_mem_nhdsWithin.mono fun _ hr ↦ sq_pos_of_pos (sub_pos.2 hr)⟩
    have hc : ContinuousAt (fun r : ℝ ↦ (r - 2 * M) ^ 2) (2 * M) := by fun_prop
    simpa [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hinv : Filter.Tendsto (fun r : ℝ ↦ ((r - 2 * M) ^ 2)⁻¹) (𝓝[>] (2 * M)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub
  have hprod := (tendsto_sub_sq_mul_schwEffectivePotential_horizon hM ℓ).neg_mul_atTop
    (by norm_num : (-1 / 4 : ℝ) < 0) hinv
  exact hprod.congr' hev.symm

end EffectivePotential

/-! ### 3. Effective Refractive Index and Helmholtz Bridge -/

section RefractiveIndexDef

/-- Effective refractive index squared $n^2(r, \omega) = f(r)^{-2} - V_{\mathrm{EM}}(r)/\omega^2$
(Eq. (4.2)). -/
def effectiveRefractiveIndexSq (f : ℝ → ℝ) (ℓ : ℕ) (ω r : ℝ) : ℝ :=
  1 / f r ^ 2 - emEffectivePotential f ℓ r / ω ^ 2

theorem effectiveRefractiveIndexSq_def (f : ℝ → ℝ) (ℓ : ℕ) :
    effectiveRefractiveIndexSq f ℓ =
      fun ω r ↦ 1 / f r ^ 2 - emEffectivePotential f ℓ r / ω ^ 2 := by rfl

@[simp, grind =]
theorem effectiveRefractiveIndexSq_apply (f : ℝ → ℝ) (ℓ : ℕ) (ω r : ℝ) :
    effectiveRefractiveIndexSq f ℓ ω r =
      1 / f r ^ 2 - emEffectivePotential f ℓ r / ω ^ 2 := by rfl

/-- Schwarzschild effective refractive index squared $n_{\mathrm{Schw}}^2(r, \omega)$
(Eq. (4.3)). -/
def schwRefractiveIndexSq (M : ℝ) (ℓ : ℕ) (ω r : ℝ) : ℝ :=
  1 / TauCeti.schwarzschildMetricCoeff M r ^ 2 - schwEffectivePotential M ℓ r / ω ^ 2

theorem schwRefractiveIndexSq_def (M : ℝ) (ℓ : ℕ) :
    schwRefractiveIndexSq M ℓ = fun ω r ↦
      1 / TauCeti.schwarzschildMetricCoeff M r ^ 2 -
        schwEffectivePotential M ℓ r / ω ^ 2 := by rfl

@[simp, grind =]
theorem schwRefractiveIndexSq_apply (M : ℝ) (ℓ : ℕ) (ω r : ℝ) :
    schwRefractiveIndexSq M ℓ ω r =
      1 / TauCeti.schwarzschildMetricCoeff M r ^ 2 -
        schwEffectivePotential M ℓ r / ω ^ 2 := by rfl

/-- Real refractive index $n_{\mathrm{Schw}}(r, \omega) = \sqrt{n_{\mathrm{Schw}}^2(r,\omega)}$
(vanishing on evanescent regions $n_{\mathrm{Schw}}^2 \le 0$). -/
def schwRefractiveIndex (M : ℝ) (ℓ : ℕ) (ω r : ℝ) : ℝ :=
  Real.sqrt (schwRefractiveIndexSq M ℓ ω r)

theorem schwRefractiveIndex_def (M : ℝ) (ℓ : ℕ) :
    schwRefractiveIndex M ℓ = fun ω r ↦ Real.sqrt (schwRefractiveIndexSq M ℓ ω r) := by rfl

@[simp, grind =]
theorem schwRefractiveIndex_apply (M : ℝ) (ℓ : ℕ) (ω r : ℝ) :
    schwRefractiveIndex M ℓ ω r = Real.sqrt (schwRefractiveIndexSq M ℓ ω r) := by rfl

/-- Specialization of `effectiveRefractiveIndexSq` to `TauCeti.schwarzschildMetricCoeff M`
yields `schwRefractiveIndexSq M` for `r > 0` and `TauCeti.schwarzschildMetricCoeff M r ≠ 0`. -/
theorem effectiveRefractiveIndexSq_schwarzschild {M r : ℝ} (ℓ : ℕ) (ω : ℝ) (hr : 0 < r)
    (hf : TauCeti.schwarzschildMetricCoeff M r ≠ 0) :
    effectiveRefractiveIndexSq (TauCeti.schwarzschildMetricCoeff M) ℓ ω r =
      schwRefractiveIndexSq M ℓ ω r := by
  rw [effectiveRefractiveIndexSq_apply, schwRefractiveIndexSq_apply,
    emEffectivePotential_schwarzschild ℓ hr hf]

/-- Algebraic Helmholtz bridge (Eqs. (3.2) and (4.1)--(4.2)): for `ω ≠ 0`,
$\omega^2 / f(r)^2 - V_{\mathrm{EM}}(r) = \omega^2 n^2(r, \omega)$. -/
theorem helmholtz_coeff_eq_omega_sq_mul_refractiveIndexSq (f : ℝ → ℝ) (ℓ : ℕ) {ω : ℝ}
    (hω : ω ≠ 0) (r : ℝ) :
    ω ^ 2 / f r ^ 2 - emEffectivePotential f ℓ r =
      ω ^ 2 * effectiveRefractiveIndexSq f ℓ ω r := by
  rw [effectiveRefractiveIndexSq_apply]
  field_simp [hω]

/-- Equivalence between the master radial ODE
$\chi'' + (\omega^2 / f^2 - V_{\mathrm{EM}})\chi = 0$ and the Helmholtz equation
$\chi'' + \omega^2 n^2 \chi = 0$ (Eq. (4.1)). -/
theorem helmholtz_iff_master_ode (f : ℝ → ℝ) (ℓ : ℕ) {ω : ℝ} (hω : ω ≠ 0)
    (χ : ℝ → ℝ) (r : ℝ) :
    deriv (deriv χ) r + (ω ^ 2 / f r ^ 2 - emEffectivePotential f ℓ r) * χ r = 0 ↔
      deriv (deriv χ) r + ω ^ 2 * effectiveRefractiveIndexSq f ℓ ω r * χ r = 0 := by
  rw [helmholtz_coeff_eq_omega_sq_mul_refractiveIndexSq f ℓ hω r]

end RefractiveIndexDef

/-! ### 4. Near-Horizon Regime and Optical Path Length Divergence -/

section NearHorizon

/-- Exact near-horizon leading coefficient of $n_{\mathrm{Schw}}^2$ (repaired Eq. (4.4)):
$(r - 2M)^2 n_{\mathrm{Schw}}^2(r, \omega) \to 4M^2 + 1 / (4\omega^2)$ as $r \to 2M^+$. -/
theorem tendsto_sub_sq_mul_schwRefractiveIndexSq_horizon {M ω : ℝ} (hM : 0 < M) (hω : ω ≠ 0)
    (ℓ : ℕ) :
    Filter.Tendsto (fun r ↦ (r - 2 * M) ^ 2 * schwRefractiveIndexSq M ℓ ω r)
      (𝓝[>] (2 * M)) (𝓝 (4 * M ^ 2 + 1 / (4 * ω ^ 2))) := by
  have hev : (fun r ↦ (r - 2 * M) ^ 2 * schwRefractiveIndexSq M ℓ ω r) =ᶠ[𝓝[>] (2 * M)]
      (fun r ↦ r ^ 2 - ((r - 2 * M) ^ 2 * schwEffectivePotential M ℓ r) / ω ^ 2) := by
    filter_upwards [eventually_mem_nhdsWithin] with r (hr : 2 * M < r)
    have hr0 : r ≠ 0 := by linarith
    have hrM : r - 2 * M ≠ 0 := sub_ne_zero.mpr hr.ne'
    rw [schwRefractiveIndexSq_apply, schwarzschildMetricCoeff_eq_sub_div M hr0]
    field_simp [hr0, hrM, hω]
  have hr2 : Filter.Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[>] (2 * M)) (𝓝 (4 * M ^ 2)) := by
    have hc : ContinuousAt (fun r : ℝ ↦ r ^ 2) (2 * M) := by fun_prop
    simpa [show (2 * M) ^ 2 = 4 * M ^ 2 by ring] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have hpot := (tendsto_sub_sq_mul_schwEffectivePotential_horizon hM ℓ).div_const (ω ^ 2)
  have hlim := hr2.sub hpot
  rw [show 4 * M ^ 2 - (-1 / 4 : ℝ) / ω ^ 2 = 4 * M ^ 2 + 1 / (4 * ω ^ 2) by
    field_simp [hω]; ring] at hlim
  exact hlim.congr' hev.symm

/-- Exact near-horizon product
$f(r) n_{\mathrm{Schw}}(r, \omega) \to \sqrt{1 + 1/(16 M^2 \omega^2)}$ as $r \to 2M^+$. -/
theorem tendsto_lapse_mul_schwRefractiveIndex_horizon {M ω : ℝ} (hM : 0 < M) (hω : ω ≠ 0)
    (ℓ : ℕ) :
    Filter.Tendsto
      (fun r ↦ TauCeti.schwarzschildMetricCoeff M r * schwRefractiveIndex M ℓ ω r)
      (𝓝[>] (2 * M)) (𝓝 (Real.sqrt (1 + 1 / (16 * M ^ 2 * ω ^ 2)))) := by
  have hev : (fun r ↦ TauCeti.schwarzschildMetricCoeff M r * schwRefractiveIndex M ℓ ω r)
      =ᶠ[𝓝[>] (2 * M)]
      (fun r ↦ Real.sqrt (((r - 2 * M) ^ 2 * schwRefractiveIndexSq M ℓ ω r) / r ^ 2)) := by
    filter_upwards [eventually_mem_nhdsWithin] with r (hr : 2 * M < r)
    have hr0 : 0 < r := by linarith
    have hf : 0 ≤ TauCeti.schwarzschildMetricCoeff M r :=
      (schwarzschildMetricCoeff_pos hM.le hr).le
    rw [schwRefractiveIndex_apply, ← Real.sqrt_sq hf, ← Real.sqrt_mul (sq_nonneg _),
      schwarzschildMetricCoeff_eq_sub_div M hr0.ne']
    congr 1
    ring
  have hr2 : Filter.Tendsto (fun r : ℝ ↦ r ^ 2) (𝓝[>] (2 * M)) (𝓝 (4 * M ^ 2)) := by
    have hc : ContinuousAt (fun r : ℝ ↦ r ^ 2) (2 * M) := by fun_prop
    simpa [show (2 * M) ^ 2 = 4 * M ^ 2 by ring] using hc.tendsto.mono_left nhdsWithin_le_nhds
  have h4M : (4 * M ^ 2 : ℝ) ≠ 0 := by positivity
  have hq := (tendsto_sub_sq_mul_schwRefractiveIndexSq_horizon hM hω ℓ).div hr2 h4M
  rw [show (4 * M ^ 2 + 1 / (4 * ω ^ 2)) / (4 * M ^ 2) = 1 + 1 / (16 * M ^ 2 * ω ^ 2) by
    field_simp [hM.ne', hω]; ring] at hq
  exact (Real.continuous_sqrt.continuousAt.tendsto.comp hq).congr' hev.symm

/-- Exact radial tortoise integral of $f(r)^{-1} = (1 - 2M/r)^{-1}$ on $[r_0, R]$
(Eq. (4.5)): $\int_{r_0}^R (1 - 2M/r)^{-1}\,dr = (R - r_0) + 2M \ln\frac{R - 2M}{r_0 - 2M}$. -/
theorem integral_inv_schwarzschildMetricCoeff {M r₀ R : ℝ} (hM : 0 ≤ M) (hr₀ : 2 * M < r₀)
    (hR : r₀ ≤ R) :
    ∫ r in r₀..R, (TauCeti.schwarzschildMetricCoeff M r)⁻¹ =
      (R - r₀) + 2 * M * Real.log ((R - 2 * M) / (r₀ - 2 * M)) := by
  let F : ℝ → ℝ := fun r ↦ r + 2 * M * Real.log (r - 2 * M)
  have hderiv : ∀ r ∈ Set.Icc r₀ R,
      HasDerivAt F ((TauCeti.schwarzschildMetricCoeff M r)⁻¹) r := by
    intro r hr
    have hrm : 0 < r - 2 * M := by linarith [hr.1]
    have hr0 : r ≠ 0 := by linarith [hr.1]
    have hlog := (((hasDerivAt_id r).sub_const (2 * M)).log hrm.ne').const_mul (2 * M)
    have hd : HasDerivAt F (1 + 2 * M * (1 * (r - 2 * M)⁻¹)) r := (hasDerivAt_id r).add hlog
    rw [show 1 + 2 * M * (1 * (r - 2 * M)⁻¹) = (TauCeti.schwarzschildMetricCoeff M r)⁻¹ by
      rw [schwarzschildMetricCoeff_eq_sub_div M hr0]; field_simp [hr0, hrm.ne']; ring] at hd
    exact hd
  have hcont_F : ContinuousOn F (Set.Icc r₀ R) :=
    continuousOn_id.add (continuousOn_const.mul
      ((continuousOn_id.sub continuousOn_const).log fun r hr ↦ by
        change r - 2 * M ≠ 0
        linarith [hr₀, hr.1]))
  have hsub_pos : Set.Icc r₀ R ⊆ Set.Ioi 0 := fun r hr ↦ by
    change 0 < r; linarith [hM, hr₀, hr.1]
  have hcont_inv : ContinuousOn (fun r ↦ (TauCeti.schwarzschildMetricCoeff M r)⁻¹)
      (Set.Icc r₀ R) :=
    ContinuousOn.inv₀ ((contDiffOn_schwarzschildMetricCoeff M).continuousOn.mono hsub_pos)
      fun r hr ↦ (schwarzschildMetricCoeff_pos hM (lt_of_lt_of_le hr₀ hr.1)).ne'
  have hint : IntervalIntegrable (fun r ↦ (TauCeti.schwarzschildMetricCoeff M r)⁻¹)
      MeasureTheory.volume r₀ R :=
    hcont_inv.intervalIntegrable_of_Icc hR
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR hcont_F
    (fun r hr ↦ hderiv r (Ioo_subset_Icc_self hr)) hint]
  have hR2 : 0 < R - 2 * M := by linarith
  have hr₀2 : 0 < r₀ - 2 * M := by linarith
  dsimp only [F]
  rw [Real.log_div hR2.ne' hr₀2.ne']
  ring

private theorem continuousOn_schwRefractiveIndex_Ioi {M : ℝ} (hM : 0 ≤ M) (ω : ℝ) (ℓ : ℕ) :
    ContinuousOn (schwRefractiveIndex M ℓ ω) (Set.Ioi (2 * M)) := by
  have hsq : ContinuousOn (schwRefractiveIndexSq M ℓ ω) (Set.Ioi (2 * M)) := by
    intro r (hr : 2 * M < r)
    have hr0 : r ≠ 0 := by linarith
    have hf : TauCeti.schwarzschildMetricCoeff M r ≠ 0 := (schwarzschildMetricCoeff_pos hM hr).ne'
    have hf_cont : ContinuousAt (TauCeti.schwarzschildMetricCoeff M) r :=
      ((contDiffOn_schwarzschildMetricCoeff M).continuousOn.continuousAt
        (isOpen_Ioi.mem_nhds (by linarith : 0 < r)))
    have h0 : ContinuousAt (fun s : ℝ ↦ 1 / TauCeti.schwarzschildMetricCoeff M s ^ 2) r :=
      continuousAt_const.div (hf_cont.pow 2) (pow_ne_zero 2 hf)
    have h1 : ContinuousAt
        (fun s : ℝ ↦ ((ℓ : ℝ) * (ℓ + 1)) / (s ^ 2 * TauCeti.schwarzschildMetricCoeff M s)) r :=
      continuousAt_const.div ((continuousAt_id.pow 2).mul hf_cont)
        (mul_ne_zero (pow_ne_zero 2 hr0) hf)
    have h2 : ContinuousAt
        (fun s : ℝ ↦ M ^ 2 / (s ^ 4 * TauCeti.schwarzschildMetricCoeff M s ^ 2)) r :=
      continuousAt_const.div ((continuousAt_id.pow 4).mul (hf_cont.pow 2))
        (mul_ne_zero (pow_ne_zero 4 hr0) (pow_ne_zero 2 hf))
    have h3 : ContinuousAt
        (fun s : ℝ ↦ (2 * M) / (s ^ 3 * TauCeti.schwarzschildMetricCoeff M s)) r :=
      continuousAt_const.div ((continuousAt_id.pow 3).mul hf_cont)
        (mul_ne_zero (pow_ne_zero 3 hr0) hf)
    have heq : schwRefractiveIndexSq M ℓ ω = fun s : ℝ ↦
        1 / TauCeti.schwarzschildMetricCoeff M s ^ 2 -
          (((ℓ : ℝ) * (ℓ + 1)) / (s ^ 2 * TauCeti.schwarzschildMetricCoeff M s) -
            M ^ 2 / (s ^ 4 * TauCeti.schwarzschildMetricCoeff M s ^ 2) -
            (2 * M) / (s ^ 3 * TauCeti.schwarzschildMetricCoeff M s)) / ω ^ 2 := by
      ext s; rw [schwRefractiveIndexSq_apply, schwEffectivePotential_apply]
    rw [heq]
    exact (h0.sub (((h1.sub h2).sub h3).div_const (ω ^ 2))).continuousWithinAt
  exact Real.continuous_sqrt.comp_continuousOn hsq

/-- Divergence of the optical path length $\mathcal{L}_{\mathrm{opt}}(r_0 \to R) =
\int_{r_0}^R n_{\mathrm{Schw}}(r, \omega)\,dr \to +\infty$ as $r_0 \to 2M^+$ (Eq. (4.5)). -/
theorem tendsto_opticalPathLength_horizon {M R ω : ℝ} (hM : 0 < M) (hR : 2 * M < R)
    (hω : ω ≠ 0) (ℓ : ℕ) :
    Filter.Tendsto (fun r₀ ↦ ∫ r in r₀..R, schwRefractiveIndex M ℓ ω r)
      (𝓝[>] (2 * M)) Filter.atTop := by
  have hL : 1 < Real.sqrt (1 + 1 / (16 * M ^ 2 * ω ^ 2)) := by
    rw [Real.lt_sqrt zero_le_one, one_pow]
    linarith [show (0 : ℝ) < 1 / (16 * M ^ 2 * ω ^ 2) by positivity]
  have hev_ge : ∀ᶠ r : ℝ in 𝓝[>] (2 * M),
      1 ≤ TauCeti.schwarzschildMetricCoeff M r * schwRefractiveIndex M ℓ ω r :=
    (tendsto_lapse_mul_schwRefractiveIndex_horizon hM hω ℓ).eventually (eventually_ge_nhds hL)
  rw [eventually_nhdsWithin_iff] at hev_ge
  rcases Metric.mem_nhds_iff.mp hev_ge with ⟨δ, hδ, hsub_ball⟩
  let r₁ : ℝ := min R (2 * M + δ / 2)
  have hr₁_gt : 2 * M < r₁ := lt_min hR (by linarith)
  have hr₁_le : r₁ ≤ R := min_le_left _ _
  have hr₁_ltδ : r₁ < 2 * M + δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hcont_n := continuousOn_schwRefractiveIndex_Ioi hM.le ω ℓ
  have hdom : ∀ r ∈ Set.Icc (2 * M) r₁, 2 * M < r →
      (TauCeti.schwarzschildMetricCoeff M r)⁻¹ ≤ schwRefractiveIndex M ℓ ω r := by
    intro r hr hgt
    have hball : r ∈ Metric.ball (2 * M) δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.2 hgt)]
      linarith [hr.2]
    have hmul := hsub_ball hball hgt
    have hfpos := schwarzschildMetricCoeff_pos hM.le hgt
    calc
      (TauCeti.schwarzschildMetricCoeff M r)⁻¹
          = (TauCeti.schwarzschildMetricCoeff M r)⁻¹ * 1 := (mul_one _).symm
      _ ≤ (TauCeti.schwarzschildMetricCoeff M r)⁻¹ *
            (TauCeti.schwarzschildMetricCoeff M r * schwRefractiveIndex M ℓ ω r) := by gcongr
      _ = schwRefractiveIndex M ℓ ω r := by
        rw [← mul_assoc, inv_mul_cancel₀ hfpos.ne', one_mul]
  let C : ℝ := ∫ r in r₁..R, schwRefractiveIndex M ℓ ω r
  have hlower : ∀ᶠ r₀ : ℝ in 𝓝[>] (2 * M),
      ((r₁ - r₀) + 2 * M * Real.log ((r₁ - 2 * M) / (r₀ - 2 * M)) + C) ≤
        ∫ r in r₀..R, schwRefractiveIndex M ℓ ω r := by
    filter_upwards [Ioo_mem_nhdsGT hr₁_gt] with r₀ hr₀
    have hsub1 : Set.Icc r₀ r₁ ⊆ Set.Ioi (2 * M) := fun r hr ↦ lt_of_lt_of_le hr₀.1 hr.1
    have hsub2 : Set.Icc r₁ R ⊆ Set.Ioi (2 * M) := fun r hr ↦ lt_of_lt_of_le hr₁_gt hr.1
    have hsub_pos : Set.Icc r₀ r₁ ⊆ Set.Ioi 0 := fun r hr ↦ by
      change 0 < r; linarith [hM, hr₀.1, hr.1]
    have hint1 : IntervalIntegrable (schwRefractiveIndex M ℓ ω) MeasureTheory.volume r₀ r₁ :=
      (hcont_n.mono hsub1).intervalIntegrable_of_Icc hr₀.2.le
    have hint2 : IntervalIntegrable (schwRefractiveIndex M ℓ ω) MeasureTheory.volume r₁ R :=
      (hcont_n.mono hsub2).intervalIntegrable_of_Icc hr₁_le
    have hint_inv : IntervalIntegrable (fun r ↦ (TauCeti.schwarzschildMetricCoeff M r)⁻¹)
        MeasureTheory.volume r₀ r₁ := by
      have hcont_inv : ContinuousOn (fun r ↦ (TauCeti.schwarzschildMetricCoeff M r)⁻¹)
          (Set.Icc r₀ r₁) :=
        ContinuousOn.inv₀ ((contDiffOn_schwarzschildMetricCoeff M).continuousOn.mono hsub_pos)
          fun r hr ↦ (schwarzschildMetricCoeff_pos hM.le (lt_of_lt_of_le hr₀.1 hr.1)).ne'
      exact hcont_inv.intervalIntegrable_of_Icc hr₀.2.le
    have hsplit : (∫ r in r₀..R, schwRefractiveIndex M ℓ ω r) =
        (∫ r in r₀..r₁, schwRefractiveIndex M ℓ ω r) + C :=
      (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have hmono := intervalIntegral.integral_mono_on hr₀.2.le hint_inv hint1 fun r hr ↦
      hdom r ⟨hr₀.1.le.trans hr.1, hr.2⟩ (lt_of_lt_of_le hr₀.1 hr.1)
    rw [integral_inv_schwarzschildMetricCoeff hM.le hr₀.1 hr₀.2.le] at hmono
    linarith [hsplit, hmono]
  have hlog_top : Filter.Tendsto (fun r₀ : ℝ ↦ Real.log ((r₁ - 2 * M) / (r₀ - 2 * M)))
      (𝓝[>] (2 * M)) Filter.atTop := by
    have hsub : Filter.Tendsto (fun r₀ : ℝ ↦ r₀ - 2 * M) (𝓝[>] (2 * M)) (𝓝[>] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_mem_nhdsWithin.mono fun _ hr ↦ sub_pos.2 hr⟩
      have hc : ContinuousAt (fun r₀ : ℝ ↦ r₀ - 2 * M) (2 * M) := by fun_prop
      simpa [sub_self] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hinv := tendsto_inv_nhdsGT_zero.comp hsub
    have hmul : Filter.Tendsto (fun r₀ : ℝ ↦ (r₁ - 2 * M) / (r₀ - 2 * M))
        (𝓝[>] (2 * M)) Filter.atTop := by
      simpa [div_eq_mul_inv] using hinv.const_mul_atTop (sub_pos.2 hr₁_gt)
    exact Real.tendsto_log_atTop.comp hmul
  have hlin : Filter.Tendsto (fun r₀ : ℝ ↦ r₁ - r₀) (𝓝[>] (2 * M)) (𝓝 (r₁ - 2 * M)) := by
    have hc : ContinuousAt (fun r₀ : ℝ ↦ r₁ - r₀) (2 * M) := by fun_prop
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hsum := (hlin.add_atTop (hlog_top.const_mul_atTop (mul_pos zero_lt_two hM))).atTop_add
    (tendsto_const_nhds (x := C))
  exact Filter.tendsto_atTop_mono' (𝓝[>] (2 * M)) hlower hsum

end NearHorizon

/-! ### 5. Asymptotic Flatness and Far-Field Expansion -/

section FarField

private theorem isBigO_zpow_le_atTop {a b : ℤ} (h : a ≤ b) :
    (fun r : ℝ ↦ r ^ a) =O[Filter.atTop] (fun r : ℝ ↦ r ^ b) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr
  have hr0 : 0 < r := by linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, abs_of_pos (zpow_pos hr0 a),
    abs_of_pos (zpow_pos hr0 b)]
  exact zpow_le_zpow_right₀ hr h

private theorem isBigO_const_div_pow_atTop (c : ℝ) (k : ℕ) :
    (fun r : ℝ ↦ c / r ^ k) =O[Filter.atTop] (fun r : ℝ ↦ r ^ (-(k : ℤ))) := by
  have h := (isBigO_refl (fun r : ℝ ↦ r ^ (-(k : ℤ))) Filter.atTop).const_mul_left c
  refine h.congr' ?_ (Eventually.of_forall fun _ ↦ rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r _
  rw [div_eq_mul_inv, zpow_neg, zpow_natCast]

private theorem isBigO_inv_sub_atTop (c : ℝ) :
    (fun r : ℝ ↦ (r - c)⁻¹) =O[Filter.atTop] (fun r : ℝ ↦ r ^ (-1 : ℤ)) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (2 * |c|))] with r hr
  have hrc : 2 * |c| ≤ r := le_trans (le_max_right _ _) hr
  have hhalf : r / 2 ≤ r - c := by linarith [le_abs_self c, neg_le_abs c]
  have hpos : 0 < r / 2 := by linarith [le_max_left (1 : ℝ) (2 * |c|)]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, zpow_neg_one, abs_inv, abs_inv,
    abs_of_pos (lt_of_lt_of_le hpos hhalf), abs_of_pos (by linarith)]
  calc
    (r - c)⁻¹ ≤ (r / 2)⁻¹ := inv_anti₀ hpos hhalf
    _ = 2 * r⁻¹ := by ring

private theorem isBigO_inv_rpow_atTop (c : ℝ) :
    (fun r : ℝ ↦ (r - c)⁻¹ * r ^ (-2 : ℤ)) =O[Filter.atTop] (fun r : ℝ ↦ r ^ (-3 : ℤ)) := by
  have h := (isBigO_inv_sub_atTop c).mul (isBigO_refl (fun r : ℝ ↦ r ^ (-2 : ℤ)) Filter.atTop)
  refine h.congr' (Eventually.of_forall fun _ ↦ rfl) ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [← zpow_add₀ hr.ne']
  norm_num

private theorem tendsto_schwRefractiveIndexSq_atTop (M : ℝ) (ℓ : ℕ) (ω : ℝ) :
    Filter.Tendsto (schwRefractiveIndexSq M ℓ ω) Filter.atTop (𝓝 1) := by
  have hf : Filter.Tendsto (TauCeti.schwarzschildMetricCoeff M) Filter.atTop (𝓝 1) := by
    have hev : TauCeti.schwarzschildMetricCoeff M = fun r ↦ 1 - 2 * M / r := by
      ext r; exact TauCeti.schwarzschildMetricCoeff_apply M r
    rw [hev]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := 2 * M)).div_atTop tendsto_id)
  have hf2 : Filter.Tendsto (fun r ↦ 1 / TauCeti.schwarzschildMetricCoeff M r ^ 2)
      Filter.atTop (𝓝 1) := by
    simpa [one_div] using (hf.pow 2).inv₀ (by norm_num)
  have hr2_inv : Filter.Tendsto (fun r : ℝ ↦ (r ^ 2)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
  have hV : Filter.Tendsto (schwEffectivePotential M ℓ) Filter.atTop (𝓝 0) := by
    have hev : schwEffectivePotential M ℓ =ᶠ[Filter.atTop]
        (fun r ↦ (r ^ 2 * schwEffectivePotential M ℓ r) * (r ^ 2)⁻¹) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      field_simp [hr.ne']
    simpa using ((tendsto_sq_mul_schwEffectivePotential_atTop M ℓ).mul hr2_inv).congr' hev.symm
  have hsq_eq : schwRefractiveIndexSq M ℓ ω = fun r ↦
      1 / TauCeti.schwarzschildMetricCoeff M r ^ 2 - schwEffectivePotential M ℓ r / ω ^ 2 := by
    ext r; exact schwRefractiveIndexSq_apply M ℓ ω r
  rw [hsq_eq]
  simpa using hf2.sub (hV.div_const (ω ^ 2))

/-- Sharp far-field asymptotic expansion of $n_{\mathrm{Schw}}(r, \omega)$ at $r \to \infty$
(repaired Eq. (4.6)):
$n_{\mathrm{Schw}}(r,\omega) = 1 + \frac{2M}{r} +
\frac{4M^2 - \ell(\ell+1)/(2\omega^2)}{r^2} + \mathcal{O}(r^{-3})$. -/
theorem schwRefractiveIndex_isBigO_atTop (M : ℝ) (ℓ : ℕ) {ω : ℝ} (hω : ω ≠ 0) :
    (fun r ↦ schwRefractiveIndex M ℓ ω r -
      (1 + 2 * M / r + (4 * M ^ 2 - (ℓ : ℝ) * (ℓ + 1) / (2 * ω ^ 2)) / r ^ 2))
      =O[Filter.atTop] (fun r : ℝ ↦ r ^ (-3 : ℤ)) := by
  let u : ℝ → ℝ := fun r ↦ schwRefractiveIndexSq M ℓ ω r - 1
  let c₁ : ℝ := 4 * M
  let c₂ : ℝ := 12 * M ^ 2 - (ℓ : ℝ) * (ℓ + 1) / ω ^ 2
  let L : ℝ := (ℓ : ℝ) * (ℓ + 1)
  have hu_lim : Filter.Tendsto u Filter.atTop (𝓝 0) := by
    simpa [u] using
      (tendsto_schwRefractiveIndexSq_atTop M ℓ ω).sub (tendsto_const_nhds (x := (1 : ℝ)))
  have hu_exp : (fun r ↦ u r - (c₁ / r + c₂ / r ^ 2)) =O[Filter.atTop]
      (fun r : ℝ ↦ r ^ (-3 : ℤ)) := by
    have hev : (fun r ↦ u r - (c₁ / r + c₂ / r ^ 2)) =ᶠ[Filter.atTop]
        (fun r ↦ (32 * M ^ 3 - (2 * M * L - 2 * M) / ω ^ 2) *
            ((r - 2 * M)⁻¹ * r ^ (-2 : ℤ)) +
          (16 * M ^ 4 + M ^ 2 / ω ^ 2) *
            (((r - 2 * M)⁻¹ * r ^ (-2 : ℤ)) * (r - 2 * M)⁻¹)) := by
      filter_upwards [eventually_gt_atTop (max 0 (2 * M))] with r hr
      have hr0 : r ≠ 0 := (lt_of_le_of_lt (le_max_left _ _) hr).ne'
      have hrM : r - 2 * M ≠ 0 := sub_ne_zero.mpr (lt_of_le_of_lt (le_max_right _ _) hr).ne'
      dsimp only [u, c₁, c₂, L]
      rw [schwRefractiveIndexSq_apply, schwEffectivePotential_eq_expanded ℓ hr0 hrM,
        schwarzschildMetricCoeff_eq_sub_div M hr0,
        show r ^ (-2 : ℤ) = (r ^ 2)⁻¹ by
          rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]]
      field_simp [hr0, hrM, hω]
      ring
    have hO1 := isBigO_inv_rpow_atTop (2 * M)
    have hbd : (fun r : ℝ ↦ (r - 2 * M)⁻¹) =O[Filter.atTop] (fun _ : ℝ ↦ (1 : ℝ)) := by
      refine (isBigO_inv_sub_atTop (2 * M)).trans ?_
      simpa using isBigO_zpow_le_atTop (by decide : (-1 : ℤ) ≤ 0)
    have hO2 : (fun r : ℝ ↦ ((r - 2 * M)⁻¹ * r ^ (-2 : ℤ)) * (r - 2 * M)⁻¹) =O[Filter.atTop]
        (fun r : ℝ ↦ r ^ (-3 : ℤ)) := by simpa using hO1.mul hbd
    exact ((hO1.const_mul_left _).add (hO2.const_mul_left _)).congr'
      hev.symm (Eventually.of_forall fun _ ↦ rfl)
  have hu1 : u =O[Filter.atTop] (fun r : ℝ ↦ r ^ (-1 : ℤ)) := by
    have hc1 := isBigO_const_div_pow_atTop c₁ 1
    have hc2 := (isBigO_const_div_pow_atTop c₂ 2).trans
      (isBigO_zpow_le_atTop (by decide : (-2 : ℤ) ≤ -1))
    have hO3 := hu_exp.trans (isBigO_zpow_le_atTop (by decide : (-3 : ℤ) ≤ -1))
    simpa [pow_one] using hO3.add (hc1.add hc2)
  have hsqrt : (fun r ↦ Real.sqrt (1 + u r) - (1 + u r / 2 - u r ^ 2 / 8))
      =O[Filter.atTop] (fun r : ℝ ↦ r ^ (-3 : ℤ)) := by
    have hu3 : (fun r ↦ u r ^ 3) =O[Filter.atTop] (fun r : ℝ ↦ r ^ (-3 : ℤ)) := by
      refine ((hu1.mul hu1).mul hu1).congr' (Eventually.of_forall fun _ ↦ by ring) ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [← zpow_add₀ hr.ne', ← zpow_add₀ hr.ne']
      norm_num
    have hrel : (fun r ↦ Real.sqrt (1 + u r) - (1 + u r / 2 - u r ^ 2 / 8))
        =O[Filter.atTop] (fun r ↦ u r ^ 3) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨1, ?_⟩
      have hball : ∀ᶠ r : ℝ in Filter.atTop, |u r| ≤ 1 / 2 :=
        (hu_lim.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))).mono
          fun _ hx ↦ by simpa [Real.dist_eq] using le_of_lt hx
      filter_upwards [hball] with r hu
      have hnonneg : 0 ≤ 1 + u r := by linarith [abs_le.mp hu]
      let p : ℝ := 1 + u r / 2 - u r ^ 2 / 8
      have hp_ge : (23 / 32 : ℝ) ≤ p := by
        have husq : u r ^ 2 ≤ 1 / 4 := by nlinarith [abs_le.mp hu]
        dsimp only [p]
        linarith [abs_le.mp hu]
      have hden_pos : 0 < Real.sqrt (1 + u r) + p := by linarith [Real.sqrt_nonneg (1 + u r)]
      have hnum : (Real.sqrt (1 + u r) - p) * (Real.sqrt (1 + u r) + p) =
          u r ^ 3 * (8 - u r) / 64 := by
        have hs : Real.sqrt (1 + u r) ^ 2 = 1 + u r := Real.sq_sqrt hnonneg
        have hdiff : (1 + u r) - p ^ 2 = u r ^ 3 * (8 - u r) / 64 := by dsimp only [p]; ring
        nlinarith [hs, hdiff]
      have habs_8 : |8 - u r| ≤ 9 := by rw [abs_le]; constructor <;> linarith [abs_le.mp hu]
      rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul]
      calc
        |Real.sqrt (1 + u r) - p|
            = |u r ^ 3 * (8 - u r) / 64| / (Real.sqrt (1 + u r) + p) := by
          rw [eq_div_iff hden_pos.ne', ← abs_of_pos hden_pos, ← abs_mul, hnum]
        _ ≤ (|u r ^ 3| * 9 / 64) / (23 / 32) := by
          gcongr
          · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 64), abs_mul]; gcongr
          · linarith [Real.sqrt_nonneg (1 + u r)]
        _ ≤ |u r ^ 3| := by nlinarith [abs_nonneg (u r ^ 3)]
    exact hrel.trans hu3
  have hu2_err : (fun r ↦ u r ^ 2 - c₁ ^ 2 / r ^ 2) =O[Filter.atTop]
      (fun r : ℝ ↦ r ^ (-3 : ℤ)) := by
    have hdiff : (fun r ↦ u r - c₁ / r) =O[Filter.atTop] (fun r : ℝ ↦ r ^ (-2 : ℤ)) := by
      have hc2' := isBigO_const_div_pow_atTop c₂ 2
      have hO3' := hu_exp.trans (isBigO_zpow_le_atTop (by decide : (-3 : ℤ) ≤ -2))
      simpa [sub_add_eq_sub_sub] using hO3'.add hc2'
    have hsum_u := hu1.add (by simpa [pow_one] using isBigO_const_div_pow_atTop c₁ 1)
    refine (hdiff.mul hsum_u).congr' (Eventually.of_forall fun _ ↦ by ring) ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    rw [← zpow_add₀ hr.ne']
    norm_num
  have htot := (hsqrt.add (hu_exp.const_mul_left (1 / 2))).sub (hu2_err.const_mul_left (1 / 8))
  refine htot.congr' (Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  dsimp only [u, c₁, c₂]
  rw [schwRefractiveIndex_apply,
    show 1 + (schwRefractiveIndexSq M ℓ ω r - 1) = schwRefractiveIndexSq M ℓ ω r by ring]
  ring

/-- Asymptotic flatness at spatial infinity:
$n_{\mathrm{Schw}}(r, \omega) \to 1$ as $r \to \infty$. -/
theorem tendsto_schwRefractiveIndex_atTop (M : ℝ) (ℓ : ℕ) {ω : ℝ} (hω : ω ≠ 0) :
    Filter.Tendsto (schwRefractiveIndex M ℓ ω) Filter.atTop (𝓝 1) := by
  have hr3 : Filter.Tendsto (fun r : ℝ ↦ r ^ (-3 : ℤ)) Filter.atTop (𝓝 0) := by
    have hev : (fun r : ℝ ↦ r ^ (-3 : ℤ)) = (fun r : ℝ ↦ (r ^ 3)⁻¹) := by
      ext r; rw [show (-3 : ℤ) = -(3 : ℕ) by rfl, zpow_neg, zpow_natCast]
    rw [hev]
    exact tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 3 ≠ 0))
  have hdiff : Filter.Tendsto
      (fun r ↦ schwRefractiveIndex M ℓ ω r -
        (1 + 2 * M / r + (4 * M ^ 2 - (ℓ : ℝ) * (ℓ + 1) / (2 * ω ^ 2)) / r ^ 2))
      Filter.atTop (𝓝 0) :=
    (schwRefractiveIndex_isBigO_atTop M ℓ hω).trans_tendsto hr3
  have hbase : Filter.Tendsto
      (fun r ↦ 1 + 2 * M / r + (4 * M ^ 2 - (ℓ : ℝ) * (ℓ + 1) / (2 * ω ^ 2)) / r ^ 2)
      Filter.atTop (𝓝 1) := by
    have h1 := (tendsto_const_nhds (x := 2 * M)).div_atTop tendsto_id
    have h2 := (tendsto_const_nhds (x := 4 * M ^ 2 - (ℓ : ℝ) * (ℓ + 1) / (2 * ω ^ 2))).div_atTop
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add h1).add h2
  simpa only [sub_add_cancel, zero_add] using hdiff.add hbase

/-- Zero-mass ($M = 0$) specialization of `schwRefractiveIndex_isBigO_atTop`, recovering the
flat-space angular-momentum expansion
$1 - \frac{\ell(\ell+1)}{2\omega^2 r^2} + \mathcal{O}(r^{-3})$ in Eq. (4.6). -/
theorem schwRefractiveIndex_zero_mass_isBigO_atTop (ℓ : ℕ) {ω : ℝ} (hω : ω ≠ 0) :
    (fun r ↦ schwRefractiveIndex 0 ℓ ω r -
      (1 - (ℓ : ℝ) * (ℓ + 1) / (2 * ω ^ 2 * r ^ 2)))
      =O[Filter.atTop] (fun r : ℝ ↦ r ^ (-3 : ℤ)) := by
  have h := schwRefractiveIndex_isBigO_atTop 0 ℓ hω
  refine h.congr' (Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun _ ↦ rfl)
  ring_nf

end FarField

/-! ### 6. Sign Criteria and Frequency Limits -/

section SignAndFrequency

/-- Exact propagation threshold (repaired Eq. (4.7)): for `f r ≠ 0` and `ω ≠ 0`,
$n^2(r, \omega) > 0 \iff f(r)^2 V_{\mathrm{EM}}(r) < \omega^2$. -/
theorem effectiveRefractiveIndexSq_pos_iff {f : ℝ → ℝ} {ℓ : ℕ} {ω r : ℝ} (hf : f r ≠ 0)
    (hω : ω ≠ 0) :
    0 < effectiveRefractiveIndexSq f ℓ ω r ↔ f r ^ 2 * emEffectivePotential f ℓ r < ω ^ 2 := by
  have hden : 0 < f r ^ 2 * ω ^ 2 := mul_pos (sq_pos_iff.mpr hf) (sq_pos_iff.mpr hω)
  have heq : effectiveRefractiveIndexSq f ℓ ω r =
      (ω ^ 2 - f r ^ 2 * emEffectivePotential f ℓ r) / (f r ^ 2 * ω ^ 2) := by
    rw [effectiveRefractiveIndexSq_apply]
    field_simp [hf, hω]
  rw [heq, div_pos_iff_of_pos_right hden, sub_pos]

/-- Exact evanescence threshold (repaired Eq. (4.8)): for `f r ≠ 0` and `ω ≠ 0`,
$n^2(r, \omega) < 0 \iff \omega^2 < f(r)^2 V_{\mathrm{EM}}(r)$. -/
theorem effectiveRefractiveIndexSq_neg_iff {f : ℝ → ℝ} {ℓ : ℕ} {ω r : ℝ} (hf : f r ≠ 0)
    (hω : ω ≠ 0) :
    effectiveRefractiveIndexSq f ℓ ω r < 0 ↔ ω ^ 2 < f r ^ 2 * emEffectivePotential f ℓ r := by
  have hden : 0 < f r ^ 2 * ω ^ 2 := mul_pos (sq_pos_iff.mpr hf) (sq_pos_iff.mpr hω)
  have heq : effectiveRefractiveIndexSq f ℓ ω r =
      (ω ^ 2 - f r ^ 2 * emEffectivePotential f ℓ r) / (f r ^ 2 * ω ^ 2) := by
    rw [effectiveRefractiveIndexSq_apply]
    field_simp [hf, hω]
  rw [heq, div_neg_iff]
  simp only [not_lt.mpr hden.le, and_false, false_or, and_iff_left hden, sub_neg]

/-- Low-frequency evanescent limit (Eq. (4.9)): whenever $f(r) \neq 0$ and
$V_{\mathrm{EM}}(r) > 0$, as $\omega \to 0^+$ we eventually have $n^2(r, \omega) < 0$ and
$\omega \sqrt{-n^2(r, \omega)} \to \sqrt{V_{\mathrm{EM}}(r)}$. -/
theorem tendsto_low_freq_evanescent {f : ℝ → ℝ} {ℓ : ℕ} {r : ℝ} (hf : f r ≠ 0)
    (hV : 0 < emEffectivePotential f ℓ r) :
    (∀ᶠ ω : ℝ in 𝓝[>] (0 : ℝ), effectiveRefractiveIndexSq f ℓ ω r < 0) ∧
      Filter.Tendsto (fun ω ↦ ω * Real.sqrt (-effectiveRefractiveIndexSq f ℓ ω r))
        (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt (emEffectivePotential f ℓ r))) := by
  let thresh : ℝ := Real.sqrt (f r ^ 2 * emEffectivePotential f ℓ r)
  have hthresh_pos : 0 < thresh := Real.sqrt_pos.2 (mul_pos (sq_pos_iff.mpr hf) hV)
  refine ⟨?_, ?_⟩
  · filter_upwards [Ioo_mem_nhdsGT hthresh_pos] with ω hω
    rw [effectiveRefractiveIndexSq_neg_iff hf hω.1.ne']
    have hsq : ω ^ 2 < thresh ^ 2 := sq_lt_sq' (by linarith [hω.1, hthresh_pos]) hω.2
    rwa [Real.sq_sqrt (mul_nonneg (sq_nonneg _) hV.le)] at hsq
  · have hev : (fun ω ↦ ω * Real.sqrt (-effectiveRefractiveIndexSq f ℓ ω r)) =ᶠ[𝓝[>] (0 : ℝ)]
        (fun ω ↦ Real.sqrt (emEffectivePotential f ℓ r - ω ^ 2 / f r ^ 2)) := by
      filter_upwards [eventually_mem_nhdsWithin] with ω (hω : 0 < ω)
      calc
        ω * Real.sqrt (-effectiveRefractiveIndexSq f ℓ ω r)
            = Real.sqrt (ω ^ 2) * Real.sqrt (-effectiveRefractiveIndexSq f ℓ ω r) := by
          rw [Real.sqrt_sq hω.le]
        _ = Real.sqrt (ω ^ 2 * (-effectiveRefractiveIndexSq f ℓ ω r)) :=
          (Real.sqrt_mul (sq_nonneg ω) _).symm
        _ = Real.sqrt (emEffectivePotential f ℓ r - ω ^ 2 / f r ^ 2) := by
          rw [effectiveRefractiveIndexSq_apply]
          congr 1
          field_simp [hf, hω.ne']
          ring
    have hinner : Filter.Tendsto (fun ω : ℝ ↦ emEffectivePotential f ℓ r - ω ^ 2 / f r ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (emEffectivePotential f ℓ r)) := by
      have hc : ContinuousAt (fun ω : ℝ ↦ emEffectivePotential f ℓ r - ω ^ 2 / f r ^ 2) 0 := by
        fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact (Real.continuous_sqrt.continuousAt.tendsto.comp hinner).congr' hev.symm

/-- High-frequency geometric-optics limit (Eq. (4.10)): for fixed `0 ≤ M` and `r > 2 * M`,
$n_{\mathrm{Schw}}(r, \omega) \to f(r)^{-1}$ as $\omega \to \infty$. -/
theorem tendsto_schwRefractiveIndex_high_freq {M r : ℝ} (hM : 0 ≤ M) (hr : 2 * M < r)
    (ℓ : ℕ) :
    Filter.Tendsto (fun ω ↦ schwRefractiveIndex M ℓ ω r) Filter.atTop
      (𝓝 ((TauCeti.schwarzschildMetricCoeff M r)⁻¹)) := by
  have hfpos := schwarzschildMetricCoeff_pos hM hr
  have hsq : Filter.Tendsto (fun ω ↦ schwRefractiveIndexSq M ℓ ω r) Filter.atTop
      (𝓝 ((1 : ℝ) / TauCeti.schwarzschildMetricCoeff M r ^ 2)) := by
    have hω2 : Filter.Tendsto (fun ω : ℝ ↦ ω ^ 2) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have h := (tendsto_const_nhds (x := (1 : ℝ) / TauCeti.schwarzschildMetricCoeff M r ^ 2)).sub
      ((tendsto_const_nhds (x := schwEffectivePotential M ℓ r)).div_atTop hω2)
    simpa [schwRefractiveIndexSq_apply] using h
  have hroot : Real.sqrt ((1 : ℝ) / TauCeti.schwarzschildMetricCoeff M r ^ 2) =
      (TauCeti.schwarzschildMetricCoeff M r)⁻¹ := by
    rw [one_div, ← inv_pow, Real.sqrt_sq (inv_pos.2 hfpos).le]
  have heq : (fun ω ↦ schwRefractiveIndex M ℓ ω r) =
      (fun x ↦ Real.sqrt x) ∘ (fun ω ↦ schwRefractiveIndexSq M ℓ ω r) := by
    ext ω; exact schwRefractiveIndex_apply M ℓ ω r
  rw [heq, ← hroot]
  exact Real.continuous_sqrt.continuousAt.tendsto.comp hsq

end SignAndFrequency

/-! ### 7. Turning Points and Local Linear Expansion -/

section TurningPoints

/-- Quartic turning-point numerator polynomial $P(r) = \omega^2 r^4 - \ell(\ell+1) r(r - 2M) +
M^2 + 2M(r - 2M)$ governing $n_{\mathrm{Schw}}^2(r, \omega) = 0$ (Eq. (4.11)). -/
def turningPointPoly (M : ℝ) (ℓ : ℕ) (ω r : ℝ) : ℝ :=
  ω ^ 2 * r ^ 4 - (ℓ : ℝ) * (ℓ + 1) * r * (r - 2 * M) + M ^ 2 + 2 * M * (r - 2 * M)

theorem turningPointPoly_def (M : ℝ) (ℓ : ℕ) :
    turningPointPoly M ℓ = fun ω r ↦
      ω ^ 2 * r ^ 4 - (ℓ : ℝ) * (ℓ + 1) * r * (r - 2 * M) +
        M ^ 2 + 2 * M * (r - 2 * M) := by rfl

@[simp, grind =]
theorem turningPointPoly_apply (M : ℝ) (ℓ : ℕ) (ω r : ℝ) :
    turningPointPoly M ℓ ω r =
      ω ^ 2 * r ^ 4 - (ℓ : ℝ) * (ℓ + 1) * r * (r - 2 * M) +
        M ^ 2 + 2 * M * (r - 2 * M) := by rfl

/-- Exact rational factorization $n_{\mathrm{Schw}}^2(r, \omega) = P(r) / (\omega^2 r^2
(r - 2M)^2)$. -/
theorem schwRefractiveIndexSq_eq_turningPointPoly_div {M ω r : ℝ} (ℓ : ℕ)
    (hr : r ≠ 0) (hrM : r - 2 * M ≠ 0) (hω : ω ≠ 0) :
    schwRefractiveIndexSq M ℓ ω r =
      turningPointPoly M ℓ ω r / (ω ^ 2 * r ^ 2 * (r - 2 * M) ^ 2) := by
  rw [schwRefractiveIndexSq_apply, schwEffectivePotential_eq_expanded ℓ hr hrM,
    schwarzschildMetricCoeff_eq_sub_div M hr, turningPointPoly_apply]
  field_simp [hr, hrM, hω]
  ring

/-- Turning-point equivalence: $n_{\mathrm{Schw}}^2(r, \omega) = 0$ iff
`turningPointPoly M ℓ ω r = 0` for $r \neq 0$, $r \neq 2M$, $\omega \neq 0$. -/
theorem schwRefractiveIndexSq_eq_zero_iff {M ω r : ℝ} (ℓ : ℕ)
    (hr : r ≠ 0) (hrM : r - 2 * M ≠ 0) (hω : ω ≠ 0) :
    schwRefractiveIndexSq M ℓ ω r = 0 ↔ turningPointPoly M ℓ ω r = 0 := by
  have hden : ω ^ 2 * r ^ 2 * (r - 2 * M) ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hω) (pow_ne_zero 2 hr)) (pow_ne_zero 2 hrM)
  rw [schwRefractiveIndexSq_eq_turningPointPoly_div ℓ hr hrM hω, div_eq_zero_iff,
    or_iff_left hden]

private theorem continuous_turningPointPoly (M : ℝ) (ℓ : ℕ) (ω : ℝ) :
    Continuous (turningPointPoly M ℓ ω) := by
  have heq : turningPointPoly M ℓ ω = fun r : ℝ ↦
      ω ^ 2 * r ^ 4 - (ℓ : ℝ) * (ℓ + 1) * r * (r - 2 * M) + M ^ 2 + 2 * M * (r - 2 * M) := by
    ext r; exact turningPointPoly_apply M ℓ ω r
  rw [heq]
  fun_prop

/-- **Existence of two turning points**: for $M > 0$ and low frequency
$0 < \omega^2 < (\ell(\ell+1) - 1) / (27 M^2)$ (which forces $\ell \ge 1$), there exist an inner
turning point $r_1 \in (2M, 3M)$ and an outer turning point $r_2 > 3M$. -/
theorem exists_two_turningPoints {M ω : ℝ} {ℓ : ℕ} (hM : 0 < M) (hω : 0 < ω)
    (hbound : ω ^ 2 < ((ℓ : ℝ) * (ℓ + 1) - 1) / (27 * M ^ 2)) :
    ∃ r₁ ∈ Set.Ioo (2 * M) (3 * M), ∃ r₂ ∈ Set.Ioi (3 * M),
      schwRefractiveIndexSq M ℓ ω r₁ = 0 ∧ schwRefractiveIndexSq M ℓ ω r₂ = 0 := by
  have hcont := continuous_turningPointPoly M ℓ ω
  have h2M_pos : 0 < turningPointPoly M ℓ ω (2 * M) := by
    rw [turningPointPoly_apply, show ω ^ 2 * (2 * M) ^ 4 -
        (ℓ : ℝ) * (ℓ + 1) * (2 * M) * (2 * M - 2 * M) + M ^ 2 +
        2 * M * (2 * M - 2 * M) = 16 * ω ^ 2 * M ^ 4 + M ^ 2 by ring]
    positivity
  have h3M_neg : turningPointPoly M ℓ ω (3 * M) < 0 := by
    rw [turningPointPoly_apply]
    have hmul : 27 * M ^ 2 * ω ^ 2 < (ℓ : ℝ) * (ℓ + 1) - 1 := by
      rwa [lt_div_iff₀' (by positivity)] at hbound
    rw [show ω ^ 2 * (3 * M) ^ 4 - (ℓ : ℝ) * (ℓ + 1) * (3 * M) * (3 * M - 2 * M) + M ^ 2 +
        2 * M * (3 * M - 2 * M) =
        3 * M ^ 2 * (27 * M ^ 2 * ω ^ 2 - ((ℓ : ℝ) * (ℓ + 1) - 1)) by ring]
    exact mul_neg_of_pos_of_neg (by positivity) (sub_neg.2 hmul)
  have htop : Filter.Tendsto (turningPointPoly M ℓ ω) Filter.atTop Filter.atTop := by
    have hev : turningPointPoly M ℓ ω =ᶠ[Filter.atTop]
        (fun r ↦ r ^ 4 * (ω ^ 2 - (ℓ : ℝ) * (ℓ + 1) * (r - 2 * M) / r ^ 3 + M ^ 2 / r ^ 4 +
          2 * M * (r - 2 * M) / r ^ 4)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [turningPointPoly_apply]
      field_simp [hr.ne']
    have hrk_inv (k : ℕ) (hk : k ≠ 0) :
        Filter.Tendsto (fun r : ℝ ↦ (r ^ k)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop hk)
    have ht1 : Filter.Tendsto (fun r : ℝ ↦ (r - 2 * M) / r ^ 3) Filter.atTop (𝓝 0) := by
      have heq : (fun r : ℝ ↦ (r - 2 * M) / r ^ 3) =ᶠ[Filter.atTop]
          (fun r ↦ (r ^ 2)⁻¹ - 2 * M * (r ^ 3)⁻¹) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr; field_simp [hr.ne']
      have hsub := (hrk_inv 2 (by norm_num)).sub ((hrk_inv 3 (by norm_num)).const_mul (2 * M))
      simpa using hsub.congr' heq.symm
    have ht2 : Filter.Tendsto (fun r : ℝ ↦ (r - 2 * M) / r ^ 4) Filter.atTop (𝓝 0) := by
      have heq : (fun r : ℝ ↦ (r - 2 * M) / r ^ 4) =ᶠ[Filter.atTop]
          (fun r ↦ (r ^ 3)⁻¹ - 2 * M * (r ^ 4)⁻¹) := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr; field_simp [hr.ne']
      have hsub := (hrk_inv 3 (by norm_num)).sub ((hrk_inv 4 (by norm_num)).const_mul (2 * M))
      simpa using hsub.congr' heq.symm
    have hcoeff : Filter.Tendsto
        (fun r : ℝ ↦ ω ^ 2 - (ℓ : ℝ) * (ℓ + 1) * (r - 2 * M) / r ^ 3 + M ^ 2 / r ^ 4 +
          2 * M * (r - 2 * M) / r ^ 4)
        Filter.atTop (𝓝 (ω ^ 2)) := by
      have h1 := (tendsto_const_nhds (x := ω ^ 2)).sub (ht1.const_mul ((ℓ : ℝ) * (ℓ + 1)))
      have h2 := (tendsto_const_nhds (x := M ^ 2)).mul (hrk_inv 4 (by norm_num))
      simpa [div_eq_mul_inv, mul_assoc] using (h1.add h2).add (ht2.const_mul (2 * M))
    exact ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).atTop_mul_pos (sq_pos_of_pos hω)
      hcoeff).congr' hev.symm
  rcases ((htop.eventually_gt_atTop (0 : ℝ)).and (eventually_gt_atTop (3 * M))).exists with
    ⟨R, hPR, hR3M⟩
  rcases intermediate_value_Ioo' (by linarith : 2 * M ≤ 3 * M) hcont.continuousOn
      ⟨h3M_neg, h2M_pos⟩ with ⟨r₁, hr₁_mem, hr₁_zero⟩
  rcases intermediate_value_Ioo hR3M.le hcont.continuousOn ⟨h3M_neg, hPR⟩ with
      ⟨r₂, hr₂_mem, hr₂_zero⟩
  refine ⟨r₁, hr₁_mem, r₂, hr₂_mem.1, ?_, ?_⟩
  · exact (schwRefractiveIndexSq_eq_zero_iff ℓ (by linarith [hr₁_mem.1])
      (sub_ne_zero.mpr hr₁_mem.1.ne') hω.ne').2 hr₁_zero
  · exact (schwRefractiveIndexSq_eq_zero_iff ℓ (by linarith [hr₂_mem.1])
      (sub_ne_zero.mpr (by linarith [hr₂_mem.1] : r₂ ≠ 2 * M)) hω.ne').2 hr₂_zero

/-- Above the photon-sphere barrier threshold $\ell(\ell+1)/(27 M^2) \le \omega^2$, the
refractive index squared is strictly positive throughout the entire exterior $r > 2M$. -/
theorem schwRefractiveIndexSq_pos_of_large_freq {M ω : ℝ} {ℓ : ℕ} (hM : 0 < M) (hω : ω ≠ 0)
    (hbound : ((ℓ : ℝ) * (ℓ + 1)) / (27 * M ^ 2) ≤ ω ^ 2) :
    ∀ r > 2 * M, 0 < schwRefractiveIndexSq M ℓ ω r := by
  intro r hr
  have hr_pos : 0 < r := by linarith
  have hr0 : r ≠ 0 := hr_pos.ne'
  have hrM : r - 2 * M ≠ 0 := sub_ne_zero.mpr hr.ne'
  rw [schwRefractiveIndexSq_eq_turningPointPoly_div ℓ hr0 hrM hω]
  refine div_pos ?_ (mul_pos (mul_pos (sq_pos_iff.mpr hω) (sq_pos_iff.mpr hr0))
    (sq_pos_iff.mpr hrM))
  have hid : r ^ 3 - 27 * M ^ 2 * (r - 2 * M) = (r - 3 * M) ^ 2 * (r + 6 * M) := by ring
  have hcube : 27 * M ^ 2 * (r - 2 * M) ≤ r ^ 3 := by
    have hnonneg : 0 ≤ (r - 3 * M) ^ 2 * (r + 6 * M) :=
      mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have hmul_bd : (ℓ : ℝ) * (ℓ + 1) * r * (r - 2 * M) ≤ ω ^ 2 * r ^ 4 := by
    have h1 : (ℓ : ℝ) * (ℓ + 1) * r * (r - 2 * M) ≤
        ((ℓ : ℝ) * (ℓ + 1) / (27 * M ^ 2)) * r ^ 4 := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have hpos_r : 0 ≤ (ℓ : ℝ) * (ℓ + 1) * r := by positivity
      calc
        (ℓ : ℝ) * (ℓ + 1) * r * (r - 2 * M) * (27 * M ^ 2)
            = ((ℓ : ℝ) * (ℓ + 1) * r) * (27 * M ^ 2 * (r - 2 * M)) := by ring
        _ ≤ ((ℓ : ℝ) * (ℓ + 1) * r) * r ^ 3 := mul_le_mul_of_nonneg_left hcube hpos_r
        _ = (ℓ : ℝ) * (ℓ + 1) * r ^ 4 := by ring
    exact h1.trans (mul_le_mul_of_nonneg_right hbound (by positivity))
  have htail : 0 < M ^ 2 + 2 * M * (r - 2 * M) := by
    have : 0 < 2 * M * (r - 2 * M) := mul_pos (mul_pos zero_lt_two hM) (sub_pos.2 hr)
    linarith [sq_pos_of_pos hM]
  rw [turningPointPoly_apply]
  linarith

/-- Explicit derivative of $n_{\mathrm{Schw}}^2(r, \omega)$ with respect to $r$. -/
theorem hasDerivAt_schwRefractiveIndexSq {M ω r : ℝ} (ℓ : ℕ) (hr : r ≠ 0)
    (hrM : r - 2 * M ≠ 0) (hω : ω ≠ 0) :
    HasDerivAt (schwRefractiveIndexSq M ℓ ω)
      ((-4 * M * ω ^ 2 * r ^ 4 + 2 * (ℓ : ℝ) * (ℓ + 1) * r * (r - M) * (r - 2 * M) -
        2 * M * (3 * r ^ 2 - 8 * M * r + 6 * M ^ 2)) /
        (ω ^ 2 * r ^ 3 * (r - 2 * M) ^ 3)) r := by
  let P : ℝ → ℝ := turningPointPoly M ℓ ω
  let D : ℝ → ℝ := fun s ↦ ω ^ 2 * s ^ 2 * (s - 2 * M) ^ 2
  have hP : HasDerivAt P
      (4 * ω ^ 2 * r ^ 3 - (ℓ : ℝ) * (ℓ + 1) * (2 * r - 2 * M) + 2 * M) r := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ω ^ 2 * s ^ 4) (ω ^ 2 * (4 * r ^ 3)) r := by
      simpa using (hasDerivAt_pow 4 r).const_mul (ω ^ 2)
    have h2 := ((hasDerivAt_id r).const_mul ((ℓ : ℝ) * (ℓ + 1))).mul
      ((hasDerivAt_id r).sub_const (2 * M))
    have h3 := (hasDerivAt_const r (M ^ 2)).add
      (((hasDerivAt_id r).sub_const (2 * M)).const_mul (2 * M))
    have hsum := (h1.sub h2).add h3
    have heq_P : ((fun s : ℝ ↦ ω ^ 2 * s ^ 4) -
        (fun s : ℝ ↦ (ℓ : ℝ) * (ℓ + 1) * id s) * (fun s : ℝ ↦ id s - 2 * M)) +
        ((fun _ : ℝ ↦ M ^ 2) + fun s : ℝ ↦ 2 * M * (id s - 2 * M)) = P := by
      ext s; dsimp [P]; rw [turningPointPoly_apply]; ring
    have heq_d : ω ^ 2 * (4 * r ^ 3) -
        ((ℓ : ℝ) * (ℓ + 1) * 1 * (id r - 2 * M) + (ℓ : ℝ) * (ℓ + 1) * id r * 1) +
        (0 + 2 * M * 1) =
        4 * ω ^ 2 * r ^ 3 - (ℓ : ℝ) * (ℓ + 1) * (2 * r - 2 * M) + 2 * M := by
      dsimp; ring
    rw [heq_P, heq_d] at hsum
    exact hsum
  have hD : HasDerivAt D (4 * ω ^ 2 * r * (r - M) * (r - 2 * M)) r := by
    have h1 : HasDerivAt (fun s : ℝ ↦ ω ^ 2 * s ^ 2) (ω ^ 2 * (2 * r)) r := by
      simpa using (hasDerivAt_pow 2 r).const_mul (ω ^ 2)
    have h2 := ((hasDerivAt_id r).sub_const (2 * M)).pow 2
    convert h1.mul h2 using 1
    · ext s; rfl
    · dsimp; ring
  have hD_ne : D r ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hω) (pow_ne_zero 2 hr)) (pow_ne_zero 2 hrM)
  have hquot := hP.div hD hD_ne
  have hval :
      ((4 * ω ^ 2 * r ^ 3 - (ℓ : ℝ) * (ℓ + 1) * (2 * r - 2 * M) + 2 * M) * D r -
        P r * (4 * ω ^ 2 * r * (r - M) * (r - 2 * M))) / D r ^ 2 =
      (-4 * M * ω ^ 2 * r ^ 4 + 2 * (ℓ : ℝ) * (ℓ + 1) * r * (r - M) * (r - 2 * M) -
        2 * M * (3 * r ^ 2 - 8 * M * r + 6 * M ^ 2)) /
        (ω ^ 2 * r ^ 3 * (r - 2 * M) ^ 3) := by
    dsimp only [P, D]
    rw [turningPointPoly_apply]
    field_simp [hr, hrM, hω]
    ring
  rw [hval] at hquot
  refine hquot.congr_of_eventuallyEq ?_
  have hopen : IsOpen ({s : ℝ | s ≠ 0 ∧ s - 2 * M ≠ 0}) :=
    isOpen_compl_singleton.inter (isOpen_compl_singleton.preimage (continuous_sub_right (2 * M)))
  filter_upwards [hopen.mem_nhds ⟨hr, hrM⟩] with s hs
  exact schwRefractiveIndexSq_eq_turningPointPoly_div ℓ hs.1 hs.2 hω

/-- Local linear expansion around a turning point $r_t > 2M$ with
$n_{\mathrm{Schw}}^2(r_t,\omega) = 0$ (Eq. (4.11)):
$n_{\mathrm{Schw}}^2(r, \omega) = (n_{\mathrm{Schw}}^2)'(r_t, \omega)(r - r_t) +
\mathcal{O}((r - r_t)^2)$ as $r \to r_t$. -/
theorem schwRefractiveIndexSq_linear_expansion_turningPoint {M ω r_t : ℝ} {ℓ : ℕ} (hM : 0 ≤ M)
    (hr : 2 * M < r_t) (hω : ω ≠ 0) (hturn : schwRefractiveIndexSq M ℓ ω r_t = 0) :
    (fun r ↦ schwRefractiveIndexSq M ℓ ω r -
      deriv (schwRefractiveIndexSq M ℓ ω) r_t * (r - r_t))
      =O[𝓝 r_t] (fun r ↦ (r - r_t) ^ 2) := by
  have hr0 : r_t ≠ 0 := by linarith
  have hrM : r_t - 2 * M ≠ 0 := sub_ne_zero.mpr hr.ne'
  have hP0 : turningPointPoly M ℓ ω r_t = 0 :=
    (schwRefractiveIndexSq_eq_zero_iff ℓ hr0 hrM hω).1 hturn
  let D : ℝ → ℝ := fun s ↦ ω ^ 2 * s ^ 2 * (s - 2 * M) ^ 2
  have hD_ne : D r_t ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hω) (pow_ne_zero 2 hr0)) (pow_ne_zero 2 hrM)
  let P' : ℝ := 4 * ω ^ 2 * r_t ^ 3 - (ℓ : ℝ) * (ℓ + 1) * (2 * r_t - 2 * M) + 2 * M
  have hderiv_eq : deriv (schwRefractiveIndexSq M ℓ ω) r_t = P' / D r_t := by
    rw [(hasDerivAt_schwRefractiveIndexSq ℓ hr0 hrM hω).deriv]
    dsimp only [D, P']
    have hd3 : ω ^ 2 * r_t ^ 3 * (r_t - 2 * M) ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hω) (pow_ne_zero 3 hr0)) (pow_ne_zero 3 hrM)
    rw [div_eq_div_iff hd3 (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hω) (pow_ne_zero 2 hr0))
      (pow_ne_zero 2 hrM))]
    have hp := hP0
    rw [turningPointPoly_apply] at hp
    linear_combination -4 * ω ^ 2 * r_t ^ 2 * (r_t - M) * (r_t - 2 * M) ^ 2 * hp
  let Q : ℝ → ℝ := fun r ↦
    ω ^ 2 * (r ^ 2 + 2 * r * r_t + 3 * r_t ^ 2) - (ℓ : ℝ) * (ℓ + 1)
  let R : ℝ → ℝ := fun r ↦
    ω ^ 2 * ((r + r_t) * (r - 2 * M) ^ 2 + r_t ^ 2 * (r + r_t - 4 * M))
  let K : ℝ → ℝ := fun r ↦ Q r / D r - P' * R r / (D r * D r_t)
  have hK_cont : ContinuousAt K r_t := by
    have hD_cont : ContinuousAt D r_t := by fun_prop
    have hQ_cont : ContinuousAt Q r_t := by fun_prop
    have hR_cont : ContinuousAt R r_t := by fun_prop
    exact (hQ_cont.div hD_cont hD_ne).sub
      ((continuousAt_const.mul hR_cont).div (hD_cont.mul continuousAt_const)
        (mul_ne_zero hD_ne hD_ne))
  have hO_sq : (fun r ↦ K r * (r - r_t) ^ 2) =O[𝓝 r_t] (fun r ↦ (r - r_t) ^ 2) := by
    simpa using hK_cont.isBigO.mul (isBigO_refl (fun r ↦ (r - r_t) ^ 2) (𝓝 r_t))
  have hev : (fun r ↦ schwRefractiveIndexSq M ℓ ω r -
        deriv (schwRefractiveIndexSq M ℓ ω) r_t * (r - r_t)) =ᶠ[𝓝 r_t]
      (fun r ↦ K r * (r - r_t) ^ 2) := by
    have hopen : IsOpen ({s : ℝ | s ≠ 0 ∧ s - 2 * M ≠ 0}) :=
      isOpen_compl_singleton.inter
        (isOpen_compl_singleton.preimage (continuous_sub_right (2 * M)))
    filter_upwards [hopen.mem_nhds ⟨hr0, hrM⟩] with r hs
    have hDr_ne : D r ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hω) (pow_ne_zero 2 hs.1)) (pow_ne_zero 2 hs.2)
    rw [schwRefractiveIndexSq_eq_turningPointPoly_div ℓ hs.1 hs.2 hω, hderiv_eq]
    have hP_sub : turningPointPoly M ℓ ω r - P' * (r - r_t) = Q r * (r - r_t) ^ 2 := by
      have hp := hP0
      rw [turningPointPoly_apply] at hp ⊢
      dsimp only [P', Q]
      linear_combination hp
    have hD_sub : D r_t - D r = -R r * (r - r_t) := by dsimp only [D, R]; ring
    dsimp only [K]
    calc
      turningPointPoly M ℓ ω r / D r - (P' / D r_t) * (r - r_t)
          = (turningPointPoly M ℓ ω r - P' * (r - r_t)) / D r +
              P' * (r - r_t) * (1 / D r - 1 / D r_t) := by
        field_simp [hDr_ne, hD_ne]; ring
      _ = Q r * (r - r_t) ^ 2 / D r +
            P' * (r - r_t) * ((D r_t - D r) / (D r * D r_t)) := by
        rw [hP_sub]
        field_simp [hDr_ne, hD_ne]
      _ = (Q r / D r - P' * R r / (D r * D r_t)) * (r - r_t) ^ 2 := by
        rw [hD_sub]; ring
  exact hO_sq.congr' hev.symm (Eventually.of_forall fun _ ↦ rfl)

end TurningPoints

end Papers.arxiv_2604_07371
