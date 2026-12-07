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

public import Papers.arxiv_2604_07371.PolarSector
public import Papers.arxiv_2604_07371.CovariantBridge
public import Papers.arxiv_2604_07371.SchwarzschildOptics
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Helmholtz Liouville Reduction, Isospectrality, and Schwarzschild Optical Bridge

Formalizes the Liouville field redefinition $\psi(r) = b(r) = \chi(r)/\sqrt{f(r)}$ yielding the
Helmholtz-like master equation Eq. (2.11), axial--polar isospectrality (Section 2.2), and the
end-to-end equivalence between the intrinsic covariant Maxwell divergence on
`(schwSpacetimeDomain M, schwMetric M)` and the Schwarzschild refractive-index Helmholtz equation
$\chi''(r) + \omega^2 n_{\mathrm{Schw}}^2(r, \omega)\chi(r) = 0$ (Sections 3--4) of Guvendi,
Mustafa, Gurtas Dogan, and Hassanabadi (`arXiv:2604.07371v2`).

## Main declarations

* `helmholtzWaveNumberSq`, `helmholtzODE`: local wave number squared $k^2(r, \omega)$ and
  Helmholtz master equation $\chi''(r) + k^2(r, \omega)\chi(r) = 0$ (Eq. (2.11)).
* `axialRadialODE_liouville_iff_of_eventuallyEq`, `axialRadialODE_liouville_iff`,
  `polarRadialODE_liouville_iff_of_eventuallyEq`, `polarRadialODE_liouville_iff`,
  `axial_polar_isospectral_helmholtz`: Liouville reduction and exact axial--polar isospectrality.
* `helmholtzWaveNumberSq_eq_omega_sq_mul_refractiveIndexSq`,
  `helmholtzODE_iff_effectiveRefractiveIndexSq`, `helmholtzWaveNumberSq_schwarzschild`,
  `helmholtzODE_schwarzschild_iff`: identification of $k^2(r, \omega)$ with
  $\omega^2 n^2(r, \omega)$ and $\omega^2 n_{\mathrm{Schw}}^2(r, \omega)$.
* `axialPotential_harmonic_satisfiesMaxwellEquations_schw_iff`,
  `axialPotential_harmonic_covariantDiv_schw_iff`,
  `polarPotential_covariantDiv_schw_decouples_to_helmholtzODE`: full end-to-end equivalence on
  `(schwSpacetimeDomain M, schwMetric M)` linking intrinsic Levi-Civita Maxwell divergence to the
  Schwarzschild refractive-index Helmholtz equation.

## Source correspondence

Corresponds to `main.tex` Eqs. (2.11) (L255--271), Section 2.2
(L319--328), Section `\label{sec:Schwarzschild}` (L344--352), and Section
`\label{sec:refractive-index}` (Eqs. (4.1)--(4.3), L380--409) of `arXiv:2604.07371v2`.

## Formalization Notes

None in this module (uses the repaired Eq. (2.9) and repaired Eq. (2.14) from `AxialSector` and
`PolarSector`).
-/

public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2604_07371

section Helpers

private lemma cd_two_deriv_props_h {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {r : ℝ} (hg : ContDiffAt ℝ 2 g r) :
    (∀ᶠ ρ in 𝓝 r, DifferentiableAt ℝ g ρ) ∧ DifferentiableAt ℝ (deriv g) r :=
  ⟨(hg.eventually (by simp)).mono fun _ hρ ↦ hρ.differentiableAt two_ne_zero,
   ((ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.contDiffAt.comp r
     (hg.fderiv_right (m := 1) le_rfl)).differentiableAt one_ne_zero⟩

private lemma iff_zero_of_mul_ne_h {c A B : ℂ} (hc : c ≠ 0) (h : B = c * A) : A = 0 ↔ B = 0 := by
  rw [h, mul_eq_zero, or_iff_right hc]

end Helpers

/-! ### 1. Helmholtz Wave Number and Liouville Isospectrality (Eq. 2.11) -/

section Helmholtz

/-- Effective **Helmholtz local wave number squared** $k^2(r, \omega)$ (Eq. (2.11)):
$k^2(r, \omega) = \frac{\omega^2}{f(r)^2} - \frac{\ell(\ell+1)}{r^2 f(r)} +
\frac{f'(r)^2}{4 f(r)^2} - \frac{f''(r)}{2 f(r)}$. -/
def helmholtzWaveNumberSq (f : ℝ → ℝ) (ℓ : ℕ) (ω r : ℝ) : ℝ :=
  ω ^ 2 / f r ^ 2 - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / (r ^ 2 * f r) +
    deriv f r ^ 2 / (4 * f r ^ 2) - deriv (deriv f) r / (2 * f r)

theorem helmholtzWaveNumberSq_def (f : ℝ → ℝ) (ℓ : ℕ) (ω r : ℝ) :
    helmholtzWaveNumberSq f ℓ ω r = ω ^ 2 / f r ^ 2 - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / (r ^ 2 * f r) +
      deriv f r ^ 2 / (4 * f r ^ 2) - deriv (deriv f) r / (2 * f r) := by rfl

@[simp, grind =]
theorem helmholtzWaveNumberSq_apply (f : ℝ → ℝ) (ℓ : ℕ) (ω r : ℝ) :
    helmholtzWaveNumberSq f ℓ ω r = ω ^ 2 / f r ^ 2 - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / (r ^ 2 * f r) +
      deriv f r ^ 2 / (4 * f r ^ 2) - deriv (deriv f) r / (2 * f r) := by rfl

/-- **Helmholtz-like radial master equation** (Eq. (2.11)):
$\chi''(r) + k^2(r, \omega)\,\chi(r) = 0$. -/
def helmholtzODE (f : ℝ → ℝ) (ℓ : ℕ) (ω : ℝ) (χ : ℝ → ℂ) (r : ℝ) : Prop :=
  deriv (deriv χ) r + (helmholtzWaveNumberSq f ℓ ω r : ℂ) * χ r = 0

theorem helmholtzODE_def (f : ℝ → ℝ) (ℓ : ℕ) (ω : ℝ) (χ : ℝ → ℂ) (r : ℝ) :
    helmholtzODE f ℓ ω χ r =
      (deriv (deriv χ) r + (helmholtzWaveNumberSq f ℓ ω r : ℂ) * χ r = 0) := by rfl

@[simp, grind =]
theorem helmholtzODE_iff (f : ℝ → ℝ) (ℓ : ℕ) (ω : ℝ) (χ : ℝ → ℂ) (r : ℝ) :
    helmholtzODE f ℓ ω χ r ↔
      deriv (deriv χ) r + (helmholtzWaveNumberSq f ℓ ω r : ℂ) * χ r = 0 := by
  rw [helmholtzODE_def]

private lemma liouville_f_mul_deriv_eq {f : ℝ → ℝ} {χ R : ℝ → ℂ} {r : ℝ} (hf_pos : 0 < f r)
    (hf : ContDiffAt ℝ 2 f r) (hχ : ContDiffAt ℝ 2 χ r)
    (hR : R =ᶠ[𝓝 r] fun ρ ↦ χ ρ / (Real.sqrt (f ρ) : ℂ)) :
    ContDiffAt ℝ 2 R r ∧ deriv (fun ρ ↦ (f ρ : ℂ) * deriv R ρ) r =
      (Real.sqrt (f r) : ℂ) * (deriv (deriv χ) r + ((deriv f r ^ 2 / (4 * f r ^ 2) -
        deriv (deriv f) r / (2 * f r) : ℝ) : ℂ) * χ r) := by
  obtain ⟨hf_ev, hf'_d⟩ := cd_two_deriv_props_h hf
  obtain ⟨hχ_ev, hχ'_d⟩ := cd_two_deriv_props_h hχ
  have hs_ne_r := (Real.sqrt_pos.mpr hf_pos).ne'
  have hs_drv {ρ : ℝ} (hp : 0 < f ρ) (hfp : DifferentiableAt ℝ f ρ) :
      HasDerivAt (fun u ↦ (Real.sqrt (f u) : ℂ))
        ((deriv f ρ / (2 * Real.sqrt (f ρ)) : ℝ) : ℂ) ρ :=
    ((Real.hasDerivAt_sqrt hp.ne').comp ρ hfp.hasDerivAt).ofReal_comp.congr_deriv
      (by push_cast; ring)
  have hfd_ev : (fun ρ ↦ (f ρ : ℂ) * deriv R ρ) =ᶠ[𝓝 r] fun ρ ↦ (Real.sqrt (f ρ) : ℂ) *
      deriv χ ρ - ((deriv f ρ / (2 * Real.sqrt (f ρ)) : ℝ) : ℂ) * χ ρ := by
    filter_upwards [hf_ev, hχ_ev, hf.continuousAt.tendsto.eventually
      (isOpen_Ioi.eventually_mem hf_pos), hR.eventually_nhds] with ρ hfp hχp hpos hRp
    have hs_ne := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hpos).ne'
    rw [Filter.EventuallyEq.deriv_eq hRp, (hχp.hasDerivAt.fun_div (hs_drv hpos hfp) hs_ne).deriv]
    field_simp [hs_ne]; rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
  have hs_d_r : HasDerivAt (fun u ↦ Real.sqrt (f u)) (1 / (2 * Real.sqrt (f r)) * deriv f r) r :=
    (Real.hasDerivAt_sqrt hf_pos.ne').comp r (hf.differentiableAt two_ne_zero).hasDerivAt
  have hsub := ((hs_drv hf_pos (hf.differentiableAt two_ne_zero)).fun_mul
    hχ'_d.hasDerivAt).fun_sub ((hf'_d.hasDerivAt.fun_div (hs_d_r.const_mul 2)
    (mul_ne_zero two_ne_zero hs_ne_r)).ofReal_comp.fun_mul
    (hχ.differentiableAt two_ne_zero).hasDerivAt)
  refine ⟨(hχ.mul ((Complex.ofRealCLM.contDiff.contDiffAt.comp r ((Real.contDiffAt_sqrt
    hf_pos.ne').comp r hf)).inv (Complex.ofReal_ne_zero.mpr hs_ne_r))).congr_of_eventuallyEq
    (hR.mono fun _ hy ↦ by rw [hy]; exact div_eq_mul_inv _ _), ?_⟩
  rw [hfd_ev.deriv_eq, hsub.deriv]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hs_ne_r, Complex.ofReal_ne_zero.mpr hf_pos.ne']
  rw [show (Real.sqrt (f r) : ℂ) ^ 4 = ((Real.sqrt (f r) : ℂ) ^ 2) ^ 2 by ring,
    ← Complex.ofReal_pow, Real.sq_sqrt hf_pos.le]; ring

/-- **Liouville transformation for the axial radial ODE**
(Eq. (2.10) $\leftrightarrow$ Eq. (2.11)): if $f(r) > 0$, $f$ and $\chi$ are $C^2$ at $r$, and
$R = \chi / \sqrt{f}$ near $r$, then `axialRadialODE f ℓ ω R r ↔ helmholtzODE f ℓ ω χ r`. -/
theorem axialRadialODE_liouville_iff_of_eventuallyEq
    {f : ℝ → ℝ} {χ R : ℝ → ℂ} {ℓ : ℕ} {ω r : ℝ}
    (hf_pos : 0 < f r) (hf : ContDiffAt ℝ 2 f r) (hχ : ContDiffAt ℝ 2 χ r)
    (hR : R =ᶠ[𝓝 r] fun ρ ↦ χ ρ / (Real.sqrt (f ρ) : ℂ)) :
    axialRadialODE f ℓ ω R r ↔ helmholtzODE f ℓ ω χ r := by
  obtain ⟨hR_cont, hfd⟩ := liouville_f_mul_deriv_eq hf_pos hf hχ hR
  have hsC := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hf_pos).ne'
  have hfrC := Complex.ofReal_ne_zero.mpr hf_pos.ne'
  rw [axialRadialODE_iff, helmholtzODE_iff]
  refine (iff_zero_of_mul_ne_h hfrC (lapse_mul_axialRadialODE_eq hf_pos.ne'
    (hf.differentiableAt two_ne_zero) hR_cont).symm).trans (iff_zero_of_mul_ne_h hsC ?_).symm
  rw [hfd, hR.eq_of_nhds, helmholtzWaveNumberSq_apply]; push_cast; field_simp [hsC, hfrC]
  rw [← Complex.ofReal_pow, Real.sq_sqrt hf_pos.le]; ring

/-- **Liouville transformation for the axial radial ODE** (canonical form for
$R(r) = \chi(r) / \sqrt{f(r)}$). -/
theorem axialRadialODE_liouville_iff
    {f : ℝ → ℝ} {χ : ℝ → ℂ} {ℓ : ℕ} {ω r : ℝ}
    (hf_pos : 0 < f r) (hf : ContDiffAt ℝ 2 f r) (hχ : ContDiffAt ℝ 2 χ r) :
    axialRadialODE f ℓ ω (fun ρ ↦ χ ρ / (Real.sqrt (f ρ) : ℂ)) r ↔
      helmholtzODE f ℓ ω χ r :=
  axialRadialODE_liouville_iff_of_eventuallyEq hf_pos hf hχ Filter.EventuallyEq.rfl

/-- **Liouville transformation for the polar radial ODE** (repaired Eq. (2.14) $\leftrightarrow$
Eq. (2.11)): if $f(r) > 0$, $f$ and $\chi$ are $C^2$ at $r$, and $B = \chi / \sqrt{f}$ near $r$,
then `polarRadialODE f ℓ ω B r ↔ helmholtzODE f ℓ ω χ r`. -/
theorem polarRadialODE_liouville_iff_of_eventuallyEq
    {f : ℝ → ℝ} {χ B : ℝ → ℂ} {ℓ : ℕ} {ω r : ℝ}
    (hf_pos : 0 < f r) (hf : ContDiffAt ℝ 2 f r) (hχ : ContDiffAt ℝ 2 χ r)
    (hB : B =ᶠ[𝓝 r] fun ρ ↦ χ ρ / (Real.sqrt (f ρ) : ℂ)) :
    polarRadialODE f ℓ ω B r ↔ helmholtzODE f ℓ ω χ r :=
  (axialRadialODE_iff_polarRadialODE hf_pos.ne' (hf.differentiableAt two_ne_zero)
    (liouville_f_mul_deriv_eq hf_pos hf hχ hB).1).symm.trans
    (axialRadialODE_liouville_iff_of_eventuallyEq hf_pos hf hχ hB)

/-- **Liouville transformation for the polar radial ODE** (canonical form for
$B(r) = \chi(r) / \sqrt{f(r)}$). -/
theorem polarRadialODE_liouville_iff
    {f : ℝ → ℝ} {χ : ℝ → ℂ} {ℓ : ℕ} {ω r : ℝ}
    (hf_pos : 0 < f r) (hf : ContDiffAt ℝ 2 f r) (hχ : ContDiffAt ℝ 2 χ r) :
    polarRadialODE f ℓ ω (fun ρ ↦ χ ρ / (Real.sqrt (f ρ) : ℂ)) r ↔ helmholtzODE f ℓ ω χ r :=
  polarRadialODE_liouville_iff_of_eventuallyEq hf_pos hf hχ Filter.EventuallyEq.rfl

/-- **Electromagnetic axial--polar isospectrality** (Eqs. (2.10)--(2.11), (2.14)): under the
Liouville transform $\psi(r) = b(r) = \chi(r)/\sqrt{f(r)}$, both axial and polar radial equations
reduce to the identical Helmholtz equation `helmholtzODE f ℓ ω χ r`, and the two radial ODEs
coincide pointwise for every $C^2$ profile. -/
theorem axial_polar_isospectral_helmholtz
    {f : ℝ → ℝ} {χ : ℝ → ℂ} {ℓ : ℕ} {ω r : ℝ}
    (hf_pos : 0 < f r) (hf : ContDiffAt ℝ 2 f r) (hχ : ContDiffAt ℝ 2 χ r) :
    (axialRadialODE f ℓ ω (fun ρ ↦ χ ρ / (Real.sqrt (f ρ) : ℂ)) r ↔ helmholtzODE f ℓ ω χ r) ∧
    (polarRadialODE f ℓ ω (fun ρ ↦ χ ρ / (Real.sqrt (f ρ) : ℂ)) r ↔ helmholtzODE f ℓ ω χ r) ∧
    (axialRadialODE f ℓ ω (fun ρ ↦ χ ρ / (Real.sqrt (f ρ) : ℂ)) r ↔
      polarRadialODE f ℓ ω (fun ρ ↦ χ ρ / (Real.sqrt (f ρ) : ℂ)) r) :=
  ⟨axialRadialODE_liouville_iff hf_pos hf hχ, polarRadialODE_liouville_iff hf_pos hf hχ,
    (axialRadialODE_liouville_iff hf_pos hf hχ).trans
      (polarRadialODE_liouville_iff hf_pos hf hχ).symm⟩

end Helmholtz

/-! ### 2. Identification with Effective Refractive Index and Schwarzschild Bridge -/

section RefractiveBridge

/-- Identification of the Helmholtz local wave number squared $k^2(r, \omega)$ with
$\omega^2 n^2(r, \omega)$ (Eqs. (2.11), (3.2), (4.1)--(4.2)). -/
theorem helmholtzWaveNumberSq_eq_omega_sq_mul_refractiveIndexSq
    (f : ℝ → ℝ) (ℓ : ℕ) {ω : ℝ} (hω : ω ≠ 0) (r : ℝ) :
    helmholtzWaveNumberSq f ℓ ω r = ω ^ 2 * effectiveRefractiveIndexSq f ℓ ω r := by
  rw [helmholtzWaveNumberSq_apply, ← helmholtz_coeff_eq_omega_sq_mul_refractiveIndexSq f ℓ hω r,
    emEffectivePotential_apply]
  ring

/-- Equivalence of `helmholtzODE f ℓ ω χ r` with the effective refractive-index Helmholtz
equation $\chi''(r) + \omega^2 n^2(r, \omega)\chi(r) = 0$ (Eq. (4.1)). -/
theorem helmholtzODE_iff_effectiveRefractiveIndexSq
    (f : ℝ → ℝ) (ℓ : ℕ) {ω : ℝ} (hω : ω ≠ 0) (χ : ℝ → ℂ) (r : ℝ) :
    helmholtzODE f ℓ ω χ r ↔
      deriv (deriv χ) r + ((ω ^ 2 * effectiveRefractiveIndexSq f ℓ ω r : ℝ) : ℂ) * χ r = 0 := by
  rw [helmholtzODE_iff, helmholtzWaveNumberSq_eq_omega_sq_mul_refractiveIndexSq f ℓ hω r]

/-- Specialization of `helmholtzWaveNumberSq` to `TauCeti.schwarzschildMetricCoeff M` equals
$\omega^2 n_{\mathrm{Schw}}^2(r, \omega)$ (Eq. (4.3)). -/
theorem helmholtzWaveNumberSq_schwarzschild {M ω r : ℝ} (ℓ : ℕ) (hr : 0 < r)
    (hf : TauCeti.schwarzschildMetricCoeff M r ≠ 0) (hω : ω ≠ 0) :
    helmholtzWaveNumberSq (TauCeti.schwarzschildMetricCoeff M) ℓ ω r =
      ω ^ 2 * schwRefractiveIndexSq M ℓ ω r := by
  rw [helmholtzWaveNumberSq_eq_omega_sq_mul_refractiveIndexSq _ ℓ hω r,
    effectiveRefractiveIndexSq_schwarzschild ℓ ω hr hf]

/-- Specialization of `helmholtzODE` to Schwarzschild spacetime equals
$\chi''(r) + \omega^2 n_{\mathrm{Schw}}^2(r, \omega)\chi(r) = 0$. -/
theorem helmholtzODE_schwarzschild_iff {M ω r : ℝ} (ℓ : ℕ) (hr : 0 < r)
    (hf : TauCeti.schwarzschildMetricCoeff M r ≠ 0) (hω : ω ≠ 0) (χ : ℝ → ℂ) :
    helmholtzODE (TauCeti.schwarzschildMetricCoeff M) ℓ ω χ r ↔
      deriv (deriv χ) r + ((ω ^ 2 * schwRefractiveIndexSq M ℓ ω r : ℝ) : ℂ) * χ r = 0 := by
  rw [helmholtzODE_iff, helmholtzWaveNumberSq_schwarzschild ℓ hr hf hω]

private lemma contDiffAt_harmonic_liouville {f : ℝ → ℝ} {χ : ℝ → ℂ} {ω r t : ℝ}
    (hf_pos : 0 < f r) (hf : ContDiffAt ℝ 2 f r) (hχ : ContDiffAt ℝ 2 χ r) :
    ContDiffAt ℝ 2 (Function.uncurry
      (fun ρ s : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) *
        (χ ρ / (Real.sqrt (f ρ) : ℂ)))) (r, t) := by
  have h1 : ContDiffAt ℝ 2
      (fun p : ℝ × ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (p.2 : ℂ))) (r, t) :=
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp).contDiffAt
  have hf_p : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ f p.1) (r, t) := by
    have h := hf.comp (r, t) (contDiffAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    exact h
  have hsqrt : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ (Real.sqrt (f p.1) : ℂ)) (r, t) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (r, t)
      ((Real.contDiffAt_sqrt hf_pos.ne').comp (r, t) hf_p)
  have hχ_p : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ χ p.1) (r, t) := by
    have h := hχ.comp (r, t) (contDiffAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ))
    exact h
  have hR : ContDiffAt ℝ 2 (fun p : ℝ × ℝ ↦ χ p.1 / (Real.sqrt (f p.1) : ℂ)) (r, t) :=
    (hχ_p.mul (hsqrt.inv (Complex.ofReal_ne_zero.mpr
      (Real.sqrt_pos.mpr hf_pos).ne'))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)
  exact h1.mul hR

private lemma schw_coeff_contDiffAt {M r : ℝ} (hr0 : 0 < r) :
    ContDiffAt ℝ 2 (TauCeti.schwarzschildMetricCoeff M) r :=
  ((contDiffOn_schwarzschildMetricCoeff M r hr0).contDiffAt
    (isOpen_Ioi.mem_nhds hr0)).of_le (by simp)

private lemma contDiffAt_liouville_div_sqrt {f : ℝ → ℝ} {χ : ℝ → ℂ} {r : ℝ}
    (hf_pos : 0 < f r) (hf_cd : ContDiffAt ℝ 2 f r) (hχ : ContDiffAt ℝ 2 χ r) :
    ContDiffAt ℝ 2 (fun ρ ↦ χ ρ / (Real.sqrt (f ρ) : ℂ)) r :=
  let hsqrt_cd : ContDiffAt ℝ 2 (fun ρ : ℝ ↦ (Real.sqrt (f ρ) : ℂ)) r :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp r ((Real.contDiffAt_sqrt hf_pos.ne').comp r hf_cd)
  (hχ.mul (hsqrt_cd.inv (Complex.ofReal_ne_zero.mpr
    (Real.sqrt_pos.mpr hf_pos).ne'))).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ (div_eq_mul_inv _ _).symm)

private lemma mem_staticSphericalSet_of_schw {M : ℝ} (x : schwSpacetimeDomain M) :
    x.1 ∈ staticSphericalSet (TauCeti.schwarzschildMetricCoeff M) :=
  (mem_staticSphericalSet_iff).mpr ((mem_staticSphericalDomain_iff
    (contDiffOn_schwarzschildMetricCoeff M).continuousOn).1 x.2)

/-- **End-to-end Schwarzschild axial Maxwell--Helmholtz theorem**: for $M \ge 0$, $r > 2M$,
$\theta \in (0, \pi)$, $\omega \neq 0$, a $C^2$ radial amplitude $\chi$, and an angular harmonic
mode $Y$ with nonzero gradient at $(\theta, \phi)$, the axial harmonic potential with
$\psi(r, t) = e^{-i\omega t} \chi(r) / \sqrt{1 - 2M/r}$ satisfies the Schwarzschild source-free
Maxwell equations at `(t, r, θ, φ)` iff $\chi$ solves the Schwarzschild Helmholtz equation
$\chi''(r) + \omega^2 n_{\mathrm{Schw}}^2(r, \omega)\chi(r) = 0$. -/
theorem axialPotential_harmonic_satisfiesMaxwellEquations_schw_iff
    {M ω t r θ φ : ℝ} {ℓ : ℕ} {χ : ℝ → ℂ} {Y : ℝ → ℝ → ℂ}
    (hM : 0 ≤ M) (hr : 2 * M < r) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) (hω : ω ≠ 0)
    (hχ : ContDiffAt ℝ 2 χ r) (hY : IsAngularHarmonicMode ℓ Y)
    (hgrad : deriv (fun φ' ↦ Y θ φ') φ ≠ 0 ∨ deriv (fun θ' ↦ Y θ' φ) θ ≠ 0) :
    let f := TauCeti.schwarzschildMetricCoeff M
    let ψ : ℝ → ℝ → ℂ := fun ρ s ↦
      Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) * (χ ρ / (Real.sqrt (f ρ) : ℂ))
    SatisfiesMaxwellEquations f (axialPotential ψ Y) ![t, r, θ, φ] ↔
      deriv (deriv χ) r + ((ω ^ 2 * schwRefractiveIndexSq M ℓ ω r : ℝ) : ℂ) * χ r = 0 := by
  intro f ψ
  have hr0 : 0 < r := by linarith
  have hf_pos : 0 < f r := schwarzschildMetricCoeff_pos hM hr
  have hf_cd : ContDiffAt ℝ 2 f r := schw_coeff_contDiffAt hr0
  have hf_diff : DifferentiableAt ℝ f r := hf_cd.differentiableAt two_ne_zero
  have hR_cd := contDiffAt_liouville_div_sqrt hf_pos hf_cd hχ
  have hψ_cd := contDiffAt_harmonic_liouville (ω := ω) (t := t) hf_pos hf_cd hχ
  rw [axialPotential_satisfiesMaxwellEquations_iff hr0 hf_pos hθ hf_diff hψ_cd hY hgrad,
    axialMasterPDE_harmonic_iff hf_pos.ne' hf_diff hR_cd,
    axialRadialODE_liouville_iff hf_pos hf_cd hχ,
    helmholtzODE_schwarzschild_iff ℓ hr0 hf_pos.ne' hω χ]

/-- **Intrinsic Lorentzian Schwarzschild axial bridge**: under the hypotheses of
`axialPotential_harmonic_satisfiesMaxwellEquations_schw_iff`, vanishing of the intrinsic Levi-Civita
covariant divergence `covariantDivAntisymChart (schwMetric M)` on `schwSpacetimeDomain M` is
equivalent to $\chi''(r) + \omega^2 n_{\mathrm{Schw}}^2(r, \omega)\chi(r) = 0$. -/
theorem axialPotential_harmonic_covariantDiv_schw_iff
    {M ω t r θ φ : ℝ} {ℓ : ℕ} {χ : ℝ → ℂ} {Y : ℝ → ℝ → ℂ}
    (hM : 0 ≤ M) (hr : 2 * M < r) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) (hω : ω ≠ 0)
    (hχ : ContDiffAt ℝ 2 χ r) (hY : IsAngularHarmonicMode ℓ Y)
    (hgrad : deriv (fun φ' ↦ Y θ φ') φ ≠ 0 ∨ deriv (fun θ' ↦ Y θ' φ) θ ≠ 0)
    (α : schwSpacetimeDomain M) :
    let f := TauCeti.schwarzschildMetricCoeff M
    let ψ : ℝ → ℝ → ℂ := fun ρ s ↦
      Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) * (χ ρ / (Real.sqrt (f ρ) : ℂ))
    let x : schwSpacetimeDomain M :=
      ⟨![t, r, θ, φ], (mem_schwSpacetimeDomain_iff_of_nonneg hM).mpr ⟨hr, hθ⟩⟩
    (∀ b, covariantDivAntisymChart (schwMetric M) α
        (fun z ↦ contravariantFieldInFrame f (axialPotential ψ Y) z.1) x b = 0) ↔
      deriv (deriv χ) r + ((ω ^ 2 * schwRefractiveIndexSq M ℓ ω r : ℝ) : ℂ) * χ r = 0 := by
  intro f ψ x
  have hψ_cd := contDiffAt_harmonic_liouville (ω := ω) (t := t)
    (schwarzschildMetricCoeff_pos hM hr) (schw_coeff_contDiffAt (by linarith)) hχ
  have hF : ∀ μ ν, DifferentiableAt ℝ (fun y ↦ contravariantField f (axialPotential ψ Y) y μ ν)
      x.1 := fun μ ν ↦ differentiableAt_contravariantField_of_fieldStrength
    (contDiffOn_schwarzschildMetricCoeff M) (mem_staticSphericalSet_of_schw x)
    (differentiableAt_fieldStrength_axialPotential hθ hψ_cd hY) μ ν
  have h_bridge := satisfiesMaxwellEquations_iff_covariantDivAntisymChart
    (contDiffOn_schwarzschildMetricCoeff M) α x hF
  exact h_bridge.symm.trans
    (axialPotential_harmonic_satisfiesMaxwellEquations_schw_iff hM hr hθ hω hχ hY hgrad)

/-- **Intrinsic Lorentzian Schwarzschild polar Maxwell equivalence**: vanishing of the intrinsic
Levi-Civita covariant divergence `covariantDivAntisymChart (schwMetric M)` for
`polarPotential Q₁ Q₂ K Y` on `schwSpacetimeDomain M` is equivalent to `polarMaxwellSystem`. -/
theorem polarPotential_covariantDiv_schw_iff_polarMaxwellSystem
    {M t r θ φ : ℝ} {ℓ : ℕ} {Q₁ Q₂ K Y : ℝ → ℝ → ℂ}
    (hM : 0 ≤ M) (hr : 2 * M < r) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi)
    (hQ₁ : ContDiffAt ℝ 2 (Function.uncurry Q₁) (r, t))
    (hQ₂ : ContDiffAt ℝ 2 (Function.uncurry Q₂) (r, t))
    (hK : ContDiffAt ℝ 2 (Function.uncurry K) (r, t))
    (hY : IsAngularHarmonicMode ℓ Y) (hY0 : Y θ φ ≠ 0)
    (hgrad : deriv (fun θ' ↦ Y θ' φ) θ ≠ 0 ∨ deriv (fun φ' ↦ Y θ φ') φ ≠ 0)
    (α : schwSpacetimeDomain M) :
    let f := TauCeti.schwarzschildMetricCoeff M
    let x : schwSpacetimeDomain M :=
      ⟨![t, r, θ, φ], (mem_schwSpacetimeDomain_iff_of_nonneg hM).mpr ⟨hr, hθ⟩⟩
    (∀ b, covariantDivAntisymChart (schwMetric M) α
        (fun z ↦ contravariantFieldInFrame f (polarPotential Q₁ Q₂ K Y) z.1) x b = 0) ↔
      polarMaxwellSystem f ℓ Q₁ Q₂ K r t := by
  intro f x
  have hf_diff : DifferentiableAt ℝ f r :=
    (schw_coeff_contDiffAt (M := M) (by linarith)).differentiableAt two_ne_zero
  have hF : ∀ μ ν, DifferentiableAt ℝ (fun y ↦ contravariantField f (polarPotential Q₁ Q₂ K Y)
      y μ ν) x.1 := fun μ ν ↦ differentiableAt_contravariantField_of_fieldStrength
    (contDiffOn_schwarzschildMetricCoeff M) (mem_staticSphericalSet_of_schw x)
    (differentiableAt_fieldStrength_polarPotential hθ hQ₁ hQ₂ hK hY) μ ν
  have h_bridge := satisfiesMaxwellEquations_iff_covariantDivAntisymChart
    (contDiffOn_schwarzschildMetricCoeff M) α x hF
  exact h_bridge.symm.trans
    (polarPotential_satisfiesMaxwellEquations_iff (by linarith) (schwarzschildMetricCoeff_pos hM hr)
      hθ hf_diff hQ₁ hQ₂ hK hY hY0 hgrad)

private lemma axialMasterPDE_congr_eventuallyEq {f : ℝ → ℝ} {ℓ : ℕ} {b₁ b₂ : ℝ → ℝ → ℂ}
    {r t : ℝ} (hb : Function.uncurry b₁ =ᶠ[𝓝 (r, t)] Function.uncurry b₂) :
    axialMasterPDE f ℓ b₁ r t ↔ axialMasterPDE f ℓ b₂ r t := by
  have hval : b₁ r t = b₂ r t := hb.eq_of_nhds
  have ht_t : Filter.Tendsto (fun s : ℝ ↦ (r, s)) (𝓝 t) (𝓝 (r, t)) :=
    (continuousAt_const.prodMk (continuousAt_id (x := t))).tendsto
  have hr_t : Filter.Tendsto (fun ρ : ℝ ↦ (ρ, t)) (𝓝 r) (𝓝 (r, t)) :=
    ((continuousAt_id (x := r)).prodMk continuousAt_const).tendsto
  have ht_ev : (fun s : ℝ ↦ b₁ r s) =ᶠ[𝓝 t] fun s : ℝ ↦ b₂ r s := ht_t.eventually hb
  have hr_ev : (fun ρ : ℝ ↦ b₁ ρ t) =ᶠ[𝓝 r] fun ρ : ℝ ↦ b₂ ρ t := hr_t.eventually hb
  have ht2 : deriv (fun s ↦ deriv (fun u ↦ b₁ r u) s) t =
      deriv (fun s ↦ deriv (fun u ↦ b₂ r u) s) t :=
    ht_ev.deriv.deriv_eq
  have hr2 : deriv (fun ρ ↦ (f ρ : ℂ) * deriv (fun u ↦ b₁ u t) ρ) r =
      deriv (fun ρ ↦ (f ρ : ℂ) * deriv (fun u ↦ b₂ u t) ρ) r :=
    Filter.EventuallyEq.deriv_eq (hr_ev.deriv.mono fun ρ hρ ↦ congrArg ((f ρ : ℂ) * ·) hρ)
  rw [axialMasterPDE_iff, axialMasterPDE_iff, hval, ht2, hr2]

/-- **End-to-end Schwarzschild polar Maxwell--Helmholtz theorem**: if a polar ansatz
`polarPotential Q₁ Q₂ K Y` with $C^2$ radial-temporal amplitudes $(Q_1, Q_2, K)$ and degree-$\ell$
($\ell \ge 1$) harmonic $Y$ satisfies the intrinsic Levi-Civita covariant divergence equations
`covariantDivAntisymChart (schwMetric M)` near `(t, r, θ, φ)` and its gauge-invariant master
variable satisfies $b(\rho, s) = e^{-i\omega s} \chi(\rho) / \sqrt{f(\rho)}$ near `(r, t)`,
then $\chi$ solves the Schwarzschild Helmholtz equation
$\chi''(r) + \omega^2 n_{\mathrm{Schw}}^2(r, \omega)\chi(r) = 0$. -/
theorem polarPotential_covariantDiv_schw_decouples_to_helmholtzODE
    {M ω t r θ φ : ℝ} {ℓ : ℕ} {χ : ℝ → ℂ} {Q₁ Q₂ K Y : ℝ → ℝ → ℂ}
    (hM : 0 ≤ M) (hr : 2 * M < r) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) (hω : ω ≠ 0)
    (hℓ : 1 ≤ ℓ) (hχ : ContDiffAt ℝ 2 χ r)
    (hQ₁ : ContDiffAt ℝ 2 (Function.uncurry Q₁) (r, t))
    (hQ₂ : ContDiffAt ℝ 2 (Function.uncurry Q₂) (r, t))
    (hK : ContDiffAt ℝ 2 (Function.uncurry K) (r, t))
    (hY : IsAngularHarmonicMode ℓ Y) (hY0 : Y θ φ ≠ 0)
    (hgrad : deriv (fun θ' ↦ Y θ' φ) θ ≠ 0 ∨ deriv (fun φ' ↦ Y θ φ') φ ≠ 0)
    (α : schwSpacetimeDomain M)
    (hdiv : ∀ᶠ p : ℝ × ℝ in 𝓝 (r, t), ∀ hp : 2 * M < p.1, ∀ b,
      covariantDivAntisymChart (schwMetric M) α
        (fun z ↦ contravariantFieldInFrame (TauCeti.schwarzschildMetricCoeff M)
          (polarPotential Q₁ Q₂ K Y) z.1)
        ⟨![p.2, p.1, θ, φ], (mem_schwSpacetimeDomain_iff_of_nonneg hM).mpr ⟨hp, hθ⟩⟩ b = 0)
    (hb : Function.uncurry (polarMasterVar ℓ Q₁ Q₂) =ᶠ[𝓝 (r, t)]
      fun p ↦ Complex.exp (-Complex.I * (ω : ℂ) * (p.2 : ℂ)) *
        (χ p.1 / (Real.sqrt (TauCeti.schwarzschildMetricCoeff M p.1) : ℂ))) :
    deriv (deriv χ) r + ((ω ^ 2 * schwRefractiveIndexSq M ℓ ω r : ℝ) : ℂ) * χ r = 0 := by
  let f := TauCeti.schwarzschildMetricCoeff M
  have hr0 : 0 < r := by linarith
  have hf_pos : 0 < f r := schwarzschildMetricCoeff_pos hM hr
  have hf_cd : ContDiffAt ℝ 2 f r := schw_coeff_contDiffAt hr0
  have hf_diff : DifferentiableAt ℝ f r := hf_cd.differentiableAt two_ne_zero
  have hmax : ∀ᶠ p : ℝ × ℝ in 𝓝 (r, t), polarMaxwellSystem f ℓ Q₁ Q₂ K p.1 p.2 := by
    filter_upwards [hdiv, continuousAt_fst.tendsto.eventually (isOpen_Ioi.eventually_mem hr),
      hQ₁.eventually (by simp), hQ₂.eventually (by simp), hK.eventually (by simp)]
      with p hdp hp h1 h2 hk
    exact (polarPotential_covariantDiv_schw_iff_polarMaxwellSystem hM hp hθ h1 h2 hk hY hY0 hgrad
      α).mp (hdp hp)
  have hpde : axialMasterPDE f ℓ (polarMasterVar ℓ Q₁ Q₂) r t :=
    polarMaxwellSystem_decouples_to_axialMasterPDE hℓ hr0.ne' hf_pos.ne' hf_cd.continuousAt
      hQ₁ hQ₂ hK hmax
  rw [axialMasterPDE_congr_eventuallyEq (b₂ := fun ρ s ↦
      Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) * (χ ρ / (Real.sqrt (f ρ) : ℂ))) hb] at hpde
  have hR_cd := contDiffAt_liouville_div_sqrt hf_pos hf_cd hχ
  rw [axialMasterPDE_harmonic_iff hf_pos.ne' hf_diff hR_cd,
    axialRadialODE_liouville_iff hf_pos hf_cd hχ,
    helmholtzODE_schwarzschild_iff ℓ hr0 hf_pos.ne' hω χ] at hpde
  exact hpde

/-- In the $K = 0$ gauge, setting $Q_1(r, t) = -f(r)\,\partial_r b(r, t)$ and
$Q_2(r, t) = -f(r)^{-1}\,\partial_t b(r, t)$ solves `polarFirstOrderSystem f Q₁ Q₂ 0 b r t`
whenever $f(r) \neq 0$. -/
theorem polarFirstOrderSystem_of_K_zero {f : ℝ → ℝ} {b : ℝ → ℝ → ℂ} {r t : ℝ} (hf0 : f r ≠ 0) :
    polarFirstOrderSystem f (fun ρ s ↦ -(f ρ : ℂ) * deriv (fun u ↦ b u s) ρ)
      (fun ρ s ↦ -((f ρ : ℂ)⁻¹) * deriv (fun u ↦ b ρ u) s) (fun _ _ ↦ 0) b r t := by
  have hfrC := Complex.ofReal_ne_zero.mpr hf0
  rw [polarFirstOrderSystem_iff]
  simp only [deriv_const']
  refine ⟨by ring, ?_⟩
  field_simp [hfrC]
  ring

/-- When $b$ solves `axialMasterPDE f ℓ b r t` with $1 \le \ell$ and $r \neq 0$, the $K = 0$
gauge potentials $Q_1 = -f\partial_r b$, $Q_2 = -f^{-1}\partial_t b$ recover
`polarMasterVar ℓ Q₁ Q₂ r t = b r t`. -/
theorem polarMasterVar_of_K_zero {f : ℝ → ℝ} {b : ℝ → ℝ → ℂ} {ℓ : ℕ} {r t : ℝ}
    (hℓ : 1 ≤ ℓ) (hr : r ≠ 0) (hb : ContDiffAt ℝ 2 (Function.uncurry b) (r, t))
    (hpde : axialMasterPDE f ℓ b r t) :
    polarMasterVar ℓ (fun ρ s ↦ -(f ρ : ℂ) * deriv (fun u ↦ b u s) ρ)
      (fun ρ s ↦ -((f ρ : ℂ)⁻¹) * deriv (fun u ↦ b ρ u) s) r t = b r t := by
  have hℓ1 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hℓ2 : (ℓ : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero ℓ
  have hrC := Complex.ofReal_ne_zero.mpr hr
  have hderiv_t : deriv (fun s ↦ -((f r : ℂ)⁻¹) * deriv (fun u ↦ b r u) s) t =
      -((f r : ℂ)⁻¹) * deriv (fun s ↦ deriv (fun u ↦ b r u) s) t := by
    have ht_cd : ContDiffAt ℝ 2 (fun u ↦ b r u) t :=
      hb.comp t (contDiffAt_const.prodMk contDiffAt_id)
    exact deriv_const_mul _ (cd_two_deriv_props_h ht_cd).2
  have hderiv_r : deriv (fun ρ ↦ -(f ρ : ℂ) * deriv (fun u ↦ b u t) ρ) r =
      -deriv (fun ρ ↦ (f ρ : ℂ) * deriv (fun u ↦ b u t) ρ) r := by
    rw [show (fun ρ ↦ -(f ρ : ℂ) * deriv (fun u ↦ b u t) ρ) =
      fun ρ ↦ -((f ρ : ℂ) * deriv (fun u ↦ b u t) ρ) from funext fun _ ↦ by ring,
      deriv.fun_neg]
  have hpde' := (axialMasterPDE_iff f ℓ b r t).mp hpde
  have hcalc : deriv (fun ρ ↦ -(f ρ : ℂ) * deriv (fun u ↦ b u t) ρ) r -
      deriv (fun s ↦ -((f r : ℂ)⁻¹) * deriv (fun u ↦ b r u) s) t =
      -(((ℓ : ℂ) * ((ℓ : ℂ) + 1)) / (r : ℂ) ^ 2) * b r t := by
    rw [hderiv_r, hderiv_t]
    push_cast at hpde'
    linear_combination -hpde'
  rw [polarMasterVar_apply, hcalc]
  field_simp [hℓ1, hℓ2, hrC]

/-- **Polar $K = 0$ gauge solution theorem**: if $b$ is $C^2$ near `(r, t)` and solves
`axialMasterPDE f ℓ b` on a neighborhood of `(r, t)` with $1 \le \ell$, $r \neq 0$,
$f(r) \neq 0$, and $f$ continuous at $r$, then $(Q_1, Q_2, 0) = (-f\partial_r b,
-f^{-1}\partial_t b, 0)$ satisfies `polarMaxwellSystem f ℓ Q₁ Q₂ 0 r t`. -/
theorem polarMaxwellSystem_of_K_zero_axialMasterPDE {f : ℝ → ℝ} {b : ℝ → ℝ → ℂ} {ℓ : ℕ}
    {r t : ℝ} (hℓ : 1 ≤ ℓ) (hr : r ≠ 0) (hf0 : f r ≠ 0) (hf : ContinuousAt f r)
    (hb : ContDiffAt ℝ 2 (Function.uncurry b) (r, t))
    (hpde : ∀ᶠ p : ℝ × ℝ in 𝓝 (r, t), axialMasterPDE f ℓ b p.1 p.2) :
    polarMaxwellSystem f ℓ (fun ρ s ↦ -(f ρ : ℂ) * deriv (fun u ↦ b u s) ρ)
      (fun ρ s ↦ -((f ρ : ℂ)⁻¹) * deriv (fun u ↦ b ρ u) s) (fun _ _ ↦ 0) r t := by
  let Q₁ : ℝ → ℝ → ℂ := fun ρ s ↦ -(f ρ : ℂ) * deriv (fun u ↦ b u s) ρ
  let Q₂ : ℝ → ℝ → ℂ := fun ρ s ↦ -((f ρ : ℂ)⁻¹) * deriv (fun u ↦ b ρ u) s
  have hℓ1 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hℓ2 : (ℓ : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero ℓ
  have hfrC := Complex.ofReal_ne_zero.mpr hf0
  have hrC := Complex.ofReal_ne_zero.mpr hr
  have hb_r : ContDiffAt ℝ 2 (fun ρ ↦ b ρ t) r :=
    hb.comp r (contDiffAt_id.prodMk contDiffAt_const)
  have hb_t : ContDiffAt ℝ 2 (fun s ↦ b r s) t :=
    hb.comp t (contDiffAt_const.prodMk contDiffAt_id)
  have hr_ev : (fun ρ : ℝ ↦ ((ρ : ℂ) ^ 2) * (deriv (fun u ↦ Q₁ u t) ρ -
        deriv (fun u ↦ Q₂ ρ u) t)) =ᶠ[𝓝 r] fun ρ : ℝ ↦ -((ℓ : ℂ) * ((ℓ : ℂ) + 1)) * b ρ t := by
    have hr_t : Filter.Tendsto (fun ρ : ℝ ↦ (ρ, t)) (𝓝 r) (𝓝 (r, t)) :=
      ((continuousAt_id (x := r)).prodMk continuousAt_const).tendsto
    filter_upwards [isOpen_ne.eventually_mem hr, hr_t.eventually hpde,
      hr_t.eventually (hb.eventually (by simp))] with ρ hρ hpρ hbρ
    have hpm := polarMasterVar_of_K_zero hℓ hρ hbρ hpρ
    dsimp only [Q₁, Q₂] at hpm ⊢
    rw [polarMasterVar_apply] at hpm
    have hρC := Complex.ofReal_ne_zero.mpr hρ
    rw [show ((ρ : ℂ) ^ 2) * (deriv (fun u ↦ -(f u : ℂ) * deriv (fun v ↦ b v t) u) ρ -
        deriv (fun u ↦ -((f ρ : ℂ)⁻¹) * deriv (fun v ↦ b ρ v) u) t) =
      -((ℓ : ℂ) * ((ℓ : ℂ) + 1)) * (-((ρ : ℂ) ^ 2 / ((ℓ : ℂ) * ((ℓ : ℂ) + 1))) *
        (deriv (fun u ↦ -(f u : ℂ) * deriv (fun v ↦ b v t) u) ρ -
          deriv (fun u ↦ -((f ρ : ℂ)⁻¹) * deriv (fun v ↦ b ρ v) u) t)) by
      field_simp [hℓ1, hℓ2], hpm]
  have ht_ev : (fun s : ℝ ↦ deriv (fun u ↦ Q₂ r u) s - deriv (fun u ↦ Q₁ u s) r) =ᶠ[𝓝 t]
      fun s : ℝ ↦ (((ℓ : ℂ) * ((ℓ : ℂ) + 1)) / (r : ℂ) ^ 2) * b r s := by
    have ht_t : Filter.Tendsto (fun s : ℝ ↦ (r, s)) (𝓝 t) (𝓝 (r, t)) :=
      (continuousAt_const.prodMk (continuousAt_id (x := t))).tendsto
    filter_upwards [ht_t.eventually hpde, ht_t.eventually (hb.eventually (by simp))]
      with s hps hbs
    have hpm := polarMasterVar_of_K_zero hℓ hr hbs hps
    dsimp only [Q₁, Q₂] at hpm ⊢
    rw [polarMasterVar_apply] at hpm
    rw [show deriv (fun u ↦ -((f r : ℂ)⁻¹) * deriv (fun v ↦ b r v) u) s -
        deriv (fun u ↦ -(f u : ℂ) * deriv (fun v ↦ b v s) u) r =
      (((ℓ : ℂ) * ((ℓ : ℂ) + 1)) / (r : ℂ) ^ 2) *
        (-((r : ℂ) ^ 2 / ((ℓ : ℂ) * ((ℓ : ℂ) + 1))) *
          (deriv (fun u ↦ -(f u : ℂ) * deriv (fun v ↦ b v s) u) r -
            deriv (fun u ↦ -((f r : ℂ)⁻¹) * deriv (fun v ↦ b r v) u) s)) by
      field_simp [hℓ1, hℓ2, hrC]; ring, hpm]
  have hf_ne_ev : ∀ᶠ p : ℝ × ℝ in 𝓝 (r, t),
      polarFirstOrderSystem f Q₁ Q₂ (fun _ _ ↦ 0) b p.1 p.2 :=
    (continuousAt_fst.tendsto.eventually (hf.eventually_ne hf0)).mono fun p hp ↦
      polarFirstOrderSystem_of_K_zero hp
  have hang := polarFirstOrderSystem_implies_polarMaxwell_angular hb hf_ne_ev
  rw [polarMaxwellSystem_iff]
  refine ⟨?_, ?_, hang⟩
  · rw [hr_ev.deriv_eq, deriv_const_mul _ (hb_r.differentiableAt two_ne_zero)]
    simp only [deriv_const', zero_sub]
    push_cast
    field_simp [hfrC]
    ring
  · rw [ht_ev.deriv_eq, deriv_const_mul _ (hb_t.differentiableAt two_ne_zero)]
    simp only [deriv_const', zero_sub]
    push_cast
    field_simp [hfrC, hrC]
    ring

end RefractiveBridge

end Papers.arxiv_2604_07371
