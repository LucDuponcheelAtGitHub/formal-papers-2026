module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Puntini, Luigi Roberti, "A note
   on the lower boundary condition for Ekman flows", arXiv:2607.29261 (v2),
   https://arxiv.org/abs/2607.29261. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Governing Equations and Ekman Transport for Ekman-Type Flows

This module formalizes the $f$-plane Ekman-type governing differential equations, surface and
bottom boundary conditions, complex velocity reformulation, hydrostatic pressure relation, and
depth-integrated Ekman transport identity from Section 1.1 and Section 2 of Puntini and Roberti
(`arXiv:2607.29261v2`).

## Main declarations

- `IsRealEkmanSolution`: the real two-component vertical momentum system
  $(m u')' = -f \rho v$, $(m v')' = f \rho u$ on $(-H, 0)$.
- `IsComplexEkmanSolution`: the complex horizontal velocity equation
  $(m U')' = \mathrm{i} f \rho U$ on $(-H, 0)$ for $U = u + \mathrm{i} v$.
- `SatisfiesMidDepthStressFreeBVP`: the boundary-value problem on $(-H, 0)$ with surface
  wind-stress matching $m(0) U'(0) = \boldsymbol{\tau}$ and mid-depth stress-free condition
  $U'(-D) = 0$.
- `ekmanReal_iff_ekmanComplex`: exact equivalence between the real two-component system and the
  complex formulation under $U = u + \mathrm{i} v$ and
  $\boldsymbol{\tau} = \tau_x + \mathrm{i} \tau_y$.
- `hydrostaticPressure`, `hasDerivAt_hydrostaticPressure`: hydrostatic pressure profile
  $p(z) = p_{\mathrm{atm}} + g \int_z^0 \rho(s)\,\mathrm{d}s$ and $p'(z) = -g \rho(z)$.
- `ekmanTransportReal`, `ekmanTransportComplex`, `ekmanTransportReal_eq`,
  `ekmanTransport_inner_windStress`: exact boundary evaluation of the depth-integrated Ekman
  transport $\mathrm{M_E} = \int_{-H}^0 \rho(z)(u(z), v(z))\,\mathrm{d}z$ and its inner product
  with the wind stress $\boldsymbol{\tau}$.

## Source correspondence

- `manuscript.tex`, Section 1.1 (Eq. (1) at `manuscript.tex:135-140`, Eq. (4) at
  `manuscript.tex:153-155`, Eq. (5) at `manuscript.tex:161-167`, Eq. (7) at
  `manuscript.tex:176-178`, Eq. (8) at `manuscript.tex:180-182`, Eq. (9) at
  `manuscript.tex:184-186`) and Section 2 (Eq. (11) at `manuscript.tex:199-205`).
-/

public section

namespace Papers.arxiv_2607_29261

open Complex MeasureTheory Set intervalIntegral

/-- Real two-component horizontal Ekman momentum equations on $(-H, 0)$:
$(m(z) u'(z))' = -f \rho(z) v(z)$ and $(m(z) v'(z))' = f \rho(z) u(z)$. -/
@[expose] def IsRealEkmanSolution (H f : ℝ) (m ρ u v : ℝ → ℝ) : Prop :=
  (∀ z ∈ Ioo (-H) 0, HasDerivAt u (deriv u z) z) ∧
  (∀ z ∈ Ioo (-H) 0, HasDerivAt v (deriv v z) z) ∧
  (∀ z ∈ Ioo (-H) 0, HasDerivAt (fun s ↦ m s * deriv u s) (-f * ρ z * v z) z) ∧
  (∀ z ∈ Ioo (-H) 0, HasDerivAt (fun s ↦ m s * deriv v s) (f * ρ z * u z) z)

/-- Unfolding characterization of `IsRealEkmanSolution`. -/
theorem isRealEkmanSolution_def (H f : ℝ) (m ρ u v : ℝ → ℝ) :
    IsRealEkmanSolution H f m ρ u v ↔
      (∀ z ∈ Ioo (-H) 0, HasDerivAt u (deriv u z) z) ∧
      (∀ z ∈ Ioo (-H) 0, HasDerivAt v (deriv v z) z) ∧
      (∀ z ∈ Ioo (-H) 0, HasDerivAt (fun s ↦ m s * deriv u s) (-f * ρ z * v z) z) ∧
      (∀ z ∈ Ioo (-H) 0, HasDerivAt (fun s ↦ m s * deriv v s) (f * ρ z * u z) z) :=
  Iff.rfl

/-- Complex horizontal Ekman momentum equation $(m(z) U'(z))' = \mathrm{i} f \rho(z) U(z)$
on $(-H, 0)$. -/
@[expose] def IsComplexEkmanSolution (H f : ℝ) (m ρ : ℝ → ℝ) (U : ℝ → ℂ) : Prop :=
  (∀ z ∈ Ioo (-H) 0, HasDerivAt U (deriv U z) z) ∧
  (∀ z ∈ Ioo (-H) 0,
    HasDerivAt (fun s ↦ (m s : ℂ) * deriv U s) (I * (f : ℂ) * (ρ z : ℂ) * U z) z)

/-- Unfolding characterization of `IsComplexEkmanSolution`. -/
theorem isComplexEkmanSolution_def (H f : ℝ) (m ρ : ℝ → ℝ) (U : ℝ → ℂ) :
    IsComplexEkmanSolution H f m ρ U ↔
      (∀ z ∈ Ioo (-H) 0, HasDerivAt U (deriv U z) z) ∧
      (∀ z ∈ Ioo (-H) 0,
        HasDerivAt (fun s ↦ (m s : ℂ) * deriv U s) (I * (f : ℂ) * (ρ z : ℂ) * U z) z) :=
  Iff.rfl

/-- Complex boundary-value problem for Ekman flows with surface wind stress matching
$m(0) U'(0) = \boldsymbol{\tau}$ and mid-depth stress-free boundary condition $U'(-D) = 0$. -/
@[expose] def SatisfiesMidDepthStressFreeBVP
    (H D f : ℝ) (m ρ : ℝ → ℝ) (τ : ℂ) (U : ℝ → ℂ) : Prop :=
  IsComplexEkmanSolution H f m ρ U ∧
  (m 0 : ℂ) * deriv U 0 = τ ∧
  deriv U (-D) = 0

/-- Unfolding characterization of `SatisfiesMidDepthStressFreeBVP`. -/
theorem satisfiesMidDepthStressFreeBVP_def
    (H D f : ℝ) (m ρ : ℝ → ℝ) (τ : ℂ) (U : ℝ → ℂ) :
    SatisfiesMidDepthStressFreeBVP H D f m ρ τ U ↔
      IsComplexEkmanSolution H f m ρ U ∧
      (m 0 : ℂ) * deriv U 0 = τ ∧
      deriv U (-D) = 0 :=
  Iff.rfl

/-- Complex velocity field $U(z) = u(z) + \mathrm{i} v(z)$ formed from real horizontal velocity
components $u, v : \mathbb{R} \to \mathbb{R}$. -/
@[expose] noncomputable def complexVelocity (u v : ℝ → ℝ) (z : ℝ) : ℂ :=
  (u z : ℂ) + I * (v z : ℂ)

/-- Evaluation lemma for `complexVelocity`. -/
@[simp]
theorem complexVelocity_apply (u v : ℝ → ℝ) (z : ℝ) :
    complexVelocity u v z = (u z : ℂ) + I * (v z : ℂ) :=
  rfl

/-- Complex wind stress $\boldsymbol{\tau} = \tau_x + \mathrm{i} \tau_y$ formed from real
surface stress components $(\tau_x, \tau_y)$. -/
@[expose] noncomputable def complexWindStress (τx τy : ℝ) : ℂ :=
  (τx : ℂ) + I * (τy : ℂ)

/-- Evaluation lemma for `complexWindStress`. -/
@[simp]
theorem complexWindStress_apply (τx τy : ℝ) :
    complexWindStress τx τy = (τx : ℂ) + I * (τy : ℂ) :=
  rfl

private theorem hasDerivAt_complexVelocity {u v : ℝ → ℝ} {u' v' z : ℝ}
    (hu : HasDerivAt u u' z) (hv : HasDerivAt v v' z) :
    HasDerivAt (complexVelocity u v) ((u' : ℂ) + I * (v' : ℂ)) z :=
  (hu.ofReal_comp).add ((hv.ofReal_comp).const_mul I)

private theorem deriv_complexVelocity {u v : ℝ → ℝ} {z : ℝ}
    (hu : HasDerivAt u (deriv u z) z) (hv : HasDerivAt v (deriv v z) z) :
    deriv (complexVelocity u v) z = (↑(deriv u z) : ℂ) + I * (↑(deriv v z) : ℂ) :=
  (hasDerivAt_complexVelocity hu hv).deriv

/-- Equivalence between the real two-component Ekman boundary-value problem
(`(m u')' = -f ρ v`, `(m v')' = f ρ u`, `m(0)(u'(0), v'(0)) = (τx, τy)`,
`(u'(-D), v'(-D)) = (0, 0)`) and the complex formulation `(m U')' = i f ρ U`,
`m(0) U'(0) = τ`, `U'(-D) = 0` under `U = u + i v` and `τ = τx + i τy`. -/
theorem ekmanReal_iff_ekmanComplex (H D f τx τy : ℝ) (m ρ u v : ℝ → ℝ)
    (hu0 : HasDerivAt u (deriv u 0) 0) (hv0 : HasDerivAt v (deriv v 0) 0)
    (huD : HasDerivAt u (deriv u (-D)) (-D)) (hvD : HasDerivAt v (deriv v (-D)) (-D)) :
    (IsRealEkmanSolution H f m ρ u v ∧
      (m 0 * deriv u 0 = τx ∧ m 0 * deriv v 0 = τy) ∧
      (deriv u (-D) = 0 ∧ deriv v (-D) = 0)) ↔
    SatisfiesMidDepthStressFreeBVP H D f m ρ (complexWindStress τx τy) (complexVelocity u v) := by
  constructor
  · rintro ⟨⟨hu, hv, hmu, hmv⟩, ⟨hsurf_x, hsurf_y⟩, ⟨hbot_x, hbot_y⟩⟩
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · intro z hz
      rw [deriv_complexVelocity (hu z hz) (hv z hz)]
      exact hasDerivAt_complexVelocity (hu z hz) (hv z hz)
    · intro z hz
      have h1 : HasDerivAt (fun s ↦ ((m s * deriv u s : ℝ) : ℂ) + I * ((m s * deriv v s : ℝ) : ℂ))
          (((-f * ρ z * v z : ℝ) : ℂ) + I * ((f * ρ z * u z : ℝ) : ℂ)) z :=
        ((hmu z hz).ofReal_comp).add (((hmv z hz).ofReal_comp).const_mul I)
      have heq : EqOn (fun s ↦ (m s : ℂ) * deriv (complexVelocity u v) s)
          (fun s ↦ ((m s * deriv u s : ℝ) : ℂ) + I * ((m s * deriv v s : ℝ) : ℂ)) (Ioo (-H) 0) := by
        intro s hs
        dsimp only
        rw [deriv_complexVelocity (hu s hs) (hv s hs)]
        push_cast
        ring
      have h2 := h1.congr_of_eventuallyEq (heq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz))
      convert h2 using 1
      simp only [complexVelocity_apply]
      push_cast
      calc
        I * (f : ℂ) * (ρ z : ℂ) * ((u z : ℂ) + I * (v z : ℂ))
            = (f : ℂ) * (ρ z : ℂ) * (I * (u z : ℂ) + I * I * (v z : ℂ)) := by ring
        _ = (f : ℂ) * (ρ z : ℂ) * (I * (u z : ℂ) - (v z : ℂ)) := by rw [I_mul_I]; ring
        _ = -↑f * ↑(ρ z) * ↑(v z) + I * (↑f * ↑(ρ z) * ↑(u z)) := by ring
    · rw [deriv_complexVelocity hu0 hv0, complexWindStress_apply]
      have hx : ((m 0 * deriv u 0 : ℝ) : ℂ) = (τx : ℂ) := by exact_mod_cast hsurf_x
      have hy : ((m 0 * deriv v 0 : ℝ) : ℂ) = (τy : ℂ) := by exact_mod_cast hsurf_y
      calc
        (m 0 : ℂ) * (↑(deriv u 0) + I * ↑(deriv v 0))
            = ((m 0 * deriv u 0 : ℝ) : ℂ) + I * ((m 0 * deriv v 0 : ℝ) : ℂ) := by push_cast; ring
        _ = (τx : ℂ) + I * (τy : ℂ) := by rw [hx, hy]
    · rw [deriv_complexVelocity huD hvD, hbot_x, hbot_y]
      simp
  · rintro ⟨⟨hU, hmU⟩, hsurf, hbot⟩
    have hu : ∀ z ∈ Ioo (-H) 0, HasDerivAt u (deriv u z) z := by
      intro z hz
      have hre : HasDerivAt (fun s ↦ (complexVelocity u v s).re)
          (deriv (complexVelocity u v) z).re z :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt z (hU z hz)
      have hre_eq : (fun s ↦ (complexVelocity u v s).re) = u := by
        ext s; simp [complexVelocity]
      rw [hre_eq] at hre
      rwa [hre.deriv]
    have hv : ∀ z ∈ Ioo (-H) 0, HasDerivAt v (deriv v z) z := by
      intro z hz
      have him : HasDerivAt (fun s ↦ (complexVelocity u v s).im)
          (deriv (complexVelocity u v) z).im z :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt z (hU z hz)
      have him_eq : (fun s ↦ (complexVelocity u v s).im) = v := by
        ext s; simp [complexVelocity]
      rw [him_eq] at him
      rwa [him.deriv]
    refine ⟨⟨hu, hv, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro z hz
      have hre := Complex.reCLM.hasFDerivAt.comp_hasDerivAt z (hmU z hz)
      have heq : EqOn (fun s ↦ ((m s : ℂ) * deriv (complexVelocity u v) s).re)
          (fun s ↦ m s * deriv u s) (Ioo (-H) 0) := by
        intro s hs
        dsimp only
        rw [deriv_complexVelocity (hu s hs) (hv s hs)]
        simp
      have h2 := hre.congr_of_eventuallyEq (heq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz)).symm
      convert h2 using 1
      simp [complexVelocity_apply]
    · intro z hz
      have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt z (hmU z hz)
      have heq : EqOn (fun s ↦ ((m s : ℂ) * deriv (complexVelocity u v) s).im)
          (fun s ↦ m s * deriv v s) (Ioo (-H) 0) := by
        intro s hs
        dsimp only
        rw [deriv_complexVelocity (hu s hs) (hv s hs)]
        simp
      have h2 := him.congr_of_eventuallyEq (heq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hz)).symm
      convert h2 using 1
      simp [complexVelocity_apply]
    · rw [deriv_complexVelocity hu0 hv0, complexWindStress_apply] at hsurf
      have h := congr_arg Complex.re hsurf
      simpa using h
    · rw [deriv_complexVelocity hu0 hv0, complexWindStress_apply] at hsurf
      have h := congr_arg Complex.im hsurf
      simpa using h
    · rw [deriv_complexVelocity huD hvD] at hbot
      have h := congr_arg Complex.re hbot
      simpa using h
    · rw [deriv_complexVelocity huD hvD] at hbot
      have h := congr_arg Complex.im hbot
      simpa using h

/-- Hydrostatic pressure profile $p(z) = p_{\mathrm{atm}} + g \int_z^0 \rho(s)\,\mathrm{d}s$. -/
@[expose] noncomputable def hydrostaticPressure (pAtm g : ℝ) (ρ : ℝ → ℝ) (z : ℝ) : ℝ :=
  pAtm + g * ∫ s in z..0, ρ s

/-- Unfolding lemma for `hydrostaticPressure`. -/
theorem hydrostaticPressure_def (pAtm g : ℝ) (ρ : ℝ → ℝ) (z : ℝ) :
    hydrostaticPressure pAtm g ρ z = pAtm + g * ∫ s in z..0, ρ s :=
  rfl

/-- At the flat surface $z = 0$, the hydrostatic pressure equals atmospheric pressure
$p_{\mathrm{atm}}$. -/
@[simp]
theorem hydrostaticPressure_zero (pAtm g : ℝ) (ρ : ℝ → ℝ) :
    hydrostaticPressure pAtm g ρ 0 = pAtm := by
  simp [hydrostaticPressure]

/-- Hydrostatic balance $\frac{\mathrm{d}p}{\mathrm{d}z}(z) = -g \rho(z)$ for continuous
density $\rho$. -/
theorem hasDerivAt_hydrostaticPressure (pAtm g : ℝ) {ρ : ℝ → ℝ} (hρ : Continuous ρ) (z : ℝ) :
    HasDerivAt (hydrostaticPressure pAtm g ρ) (-g * ρ z) z := by
  have hint : ∀ a b, IntervalIntegrable ρ volume a b := fun a b ↦ hρ.intervalIntegrable a b
  have h1 : HasDerivAt (fun x ↦ ∫ s in (0 : ℝ)..x, ρ s) (ρ z) z :=
    integral_hasDerivAt_right (hint 0 z) (hρ.stronglyMeasurableAtFilter volume (nhds z))
      hρ.continuousAt
  have h2 : HasDerivAt (fun x ↦ -(∫ s in (0 : ℝ)..x, ρ s)) (-ρ z) z := h1.neg
  have heq : hydrostaticPressure pAtm g ρ =
      (fun x ↦ pAtm + g * -(∫ s in (0 : ℝ)..x, ρ s)) := by
    ext x
    simp [hydrostaticPressure, integral_symm 0 x]
  have h3 : HasDerivAt (fun x ↦ pAtm + g * -(∫ s in (0 : ℝ)..x, ρ s)) (g * (-ρ z)) z :=
    (h2.const_mul g).const_add pAtm
  rw [heq]
  convert h3 using 1
  ring

/-- Depth-integrated real Ekman transport vector
$\mathrm{M_E} = \int_{-H}^0 \rho(z)(u(z), v(z))\,\mathrm{d}z$. -/
@[expose] noncomputable def ekmanTransportReal (H : ℝ) (ρ u v : ℝ → ℝ) : ℝ × ℝ :=
  (∫ z in (-H)..0, ρ z * u z, ∫ z in (-H)..0, ρ z * v z)

/-- Unfolding lemma for `ekmanTransportReal`. -/
theorem ekmanTransportReal_def (H : ℝ) (ρ u v : ℝ → ℝ) :
    ekmanTransportReal H ρ u v = (∫ z in (-H)..0, ρ z * u z, ∫ z in (-H)..0, ρ z * v z) :=
  rfl

/-- Depth-integrated complex Ekman transport
$M_E^{\mathbb{C}} = \int_{-H}^0 \rho(z) U(z)\,\mathrm{d}z$. -/
@[expose] noncomputable def ekmanTransportComplex (H : ℝ) (ρ : ℝ → ℝ) (U : ℝ → ℂ) : ℂ :=
  ∫ z in (-H)..0, (ρ z : ℂ) * U z

/-- Unfolding lemma for `ekmanTransportComplex`. -/
theorem ekmanTransportComplex_def (H : ℝ) (ρ : ℝ → ℝ) (U : ℝ → ℂ) :
    ekmanTransportComplex H ρ U = ∫ z in (-H)..0, (ρ z : ℂ) * U z :=
  rfl

/-- Boundary evaluation of the complex Ekman transport:
$M_E^{\mathbb{C}} = \frac{1}{\mathrm{i} f}\bigl(\boldsymbol{\tau} - m(-H) U'(-H)\bigr)$
for $f \neq 0$ and surface condition $m(0) U'(0) = \boldsymbol{\tau}$. -/
theorem ekmanTransportComplex_eq {H f : ℝ} (hf : f ≠ 0) (hH : 0 < H)
    {m ρ : ℝ → ℝ} {U : ℝ → ℂ} {τ : ℂ}
    (hsol : IsComplexEkmanSolution H f m ρ U)
    (hsurf : (m 0 : ℂ) * deriv U 0 = τ)
    (hcont_mU' : ContinuousOn (fun z ↦ (m z : ℂ) * deriv U z) (Icc (-H) 0))
    (hint : IntervalIntegrable (fun z ↦ (ρ z : ℂ) * U z) volume (-H) 0) :
    ekmanTransportComplex H ρ U =
      (1 / (I * (f : ℂ))) * (τ - (m (-H) : ℂ) * deriv U (-H)) := by
  have hle : -H ≤ 0 := by linarith
  have hftc : ∫ z in (-H)..0, I * (f : ℂ) * (ρ z : ℂ) * U z =
      (m 0 : ℂ) * deriv U 0 - (m (-H) : ℂ) * deriv U (-H) := by
    apply integral_eq_sub_of_hasDerivAt_of_le hle hcont_mU'
    · intro z hz
      exact hsol.2 z hz
    · have hint' : IntervalIntegrable (fun z ↦ (I * (f : ℂ)) * ((ρ z : ℂ) * U z)) volume (-H) 0 :=
        hint.const_mul (I * (f : ℂ))
      convert hint' using 1
      ext z; ring
  have hlin : ∫ z in (-H)..0, I * (f : ℂ) * (ρ z : ℂ) * U z =
      (I * (f : ℂ)) * ekmanTransportComplex H ρ U := by
    rw [ekmanTransportComplex_def, ← intervalIntegral.integral_const_mul]
    congr 1; ext z; ring
  have hne : I * (f : ℂ) ≠ 0 := mul_ne_zero I_ne_zero (ofReal_ne_zero.mpr hf)
  rw [hlin, hsurf] at hftc
  calc
    ekmanTransportComplex H ρ U
        = (1 / (I * (f : ℂ))) * ((I * (f : ℂ)) * ekmanTransportComplex H ρ U) := by
            rw [one_div, inv_mul_cancel_left₀ hne]
    _ = (1 / (I * (f : ℂ))) * (τ - (m (-H) : ℂ) * deriv U (-H)) := by rw [hftc]

/-- Componentwise Ekman transport formula (Section 1.1, Eq. (5), `manuscript.tex:161-167`):
$\mathrm{M_E} = \frac{1}{f}\bigl((\tau_y, -\tau_x) - m(-H)(v'(-H), -u'(-H))\bigr)$. -/
theorem ekmanTransportReal_eq {H f τx τy : ℝ} (hf : f ≠ 0) (hH : 0 < H)
    {m ρ u v : ℝ → ℝ}
    (hsol : IsRealEkmanSolution H f m ρ u v)
    (hsurf_x : m 0 * deriv u 0 = τx) (hsurf_y : m 0 * deriv v 0 = τy)
    (hcont_mu' : ContinuousOn (fun z ↦ m z * deriv u z) (Icc (-H) 0))
    (hcont_mv' : ContinuousOn (fun z ↦ m z * deriv v z) (Icc (-H) 0))
    (hint_u : IntervalIntegrable (fun z ↦ ρ z * u z) volume (-H) 0)
    (hint_v : IntervalIntegrable (fun z ↦ ρ z * v z) volume (-H) 0) :
    ekmanTransportReal H ρ u v =
      ((1 / f) * (τy - m (-H) * deriv v (-H)),
       (1 / f) * (-τx + m (-H) * deriv u (-H))) := by
  have hle : -H ≤ 0 := by linarith
  have hftc_v : ∫ z in (-H)..0, f * ρ z * u z = m 0 * deriv v 0 - m (-H) * deriv v (-H) := by
    apply integral_eq_sub_of_hasDerivAt_of_le hle hcont_mv'
    · intro z hz; exact hsol.2.2.2 z hz
    · convert hint_u.const_mul f using 1; ext z; ring
  have hftc_u : ∫ z in (-H)..0, -f * ρ z * v z = m 0 * deriv u 0 - m (-H) * deriv u (-H) := by
    apply integral_eq_sub_of_hasDerivAt_of_le hle hcont_mu'
    · intro z hz; exact hsol.2.2.1 z hz
    · convert hint_v.const_mul (-f) using 1; ext z; ring
  have hmul_u : ∫ z in (-H)..0, f * ρ z * u z = f * ∫ z in (-H)..0, ρ z * u z := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext z; ring
  have hmul_v : ∫ z in (-H)..0, -f * ρ z * v z = -f * ∫ z in (-H)..0, ρ z * v z := by
    rw [← intervalIntegral.integral_const_mul]; congr 1; ext z; ring
  rw [hmul_u, hsurf_y] at hftc_v
  rw [hmul_v, hsurf_x] at hftc_u
  ext
  · simp only [ekmanTransportReal_def]
    calc
      ∫ z in (-H)..0, ρ z * u z = (1 / f) * (f * ∫ z in (-H)..0, ρ z * u z) := by
          field_simp [hf]
      _ = (1 / f) * (τy - m (-H) * deriv v (-H)) := by rw [hftc_v]
  · simp only [ekmanTransportReal_def]
    calc
      ∫ z in (-H)..0, ρ z * v z = (1 / f) * (-((-f) * ∫ z in (-H)..0, ρ z * v z)) := by
          field_simp [hf]
      _ = (1 / f) * (-(τx - m (-H) * deriv u (-H))) := by rw [hftc_u]
      _ = (1 / f) * (-τx + m (-H) * deriv u (-H)) := by ring

/-- Exact inner product of the Ekman transport $\mathrm{M_E}$ with the wind stress
$\boldsymbol{\tau} = (\tau_x, \tau_y)$:
$\mathrm{M_E} \cdot \boldsymbol{\tau} = -\frac{m(-H)}{f} (v'(-H)\tau_x - u'(-H)\tau_y)$. -/
theorem ekmanTransport_inner_windStress {H f τx τy : ℝ} (hf : f ≠ 0) (hH : 0 < H)
    {m ρ u v : ℝ → ℝ}
    (hsol : IsRealEkmanSolution H f m ρ u v)
    (hsurf_x : m 0 * deriv u 0 = τx) (hsurf_y : m 0 * deriv v 0 = τy)
    (hcont_mu' : ContinuousOn (fun z ↦ m z * deriv u z) (Icc (-H) 0))
    (hcont_mv' : ContinuousOn (fun z ↦ m z * deriv v z) (Icc (-H) 0))
    (hint_u : IntervalIntegrable (fun z ↦ ρ z * u z) volume (-H) 0)
    (hint_v : IntervalIntegrable (fun z ↦ ρ z * v z) volume (-H) 0) :
    (ekmanTransportReal H ρ u v).1 * τx + (ekmanTransportReal H ρ u v).2 * τy =
      -(m (-H) / f) * (deriv v (-H) * τx - deriv u (-H) * τy) := by
  rw [ekmanTransportReal_eq hf hH hsol hsurf_x hsurf_y hcont_mu' hcont_mv' hint_u hint_v]
  ring

/-- Under a stress-free bottom condition $(u'(-H), v'(-H)) = (0, 0)$
(Section 1.1, Eq. (8), `manuscript.tex:180-182`),
the Ekman transport is strictly perpendicular to the wind stress. -/
theorem ekmanTransport_perp_of_stressFree {H f τx τy : ℝ} (hf : f ≠ 0) (hH : 0 < H)
    {m ρ u v : ℝ → ℝ}
    (hsol : IsRealEkmanSolution H f m ρ u v)
    (hsurf_x : m 0 * deriv u 0 = τx) (hsurf_y : m 0 * deriv v 0 = τy)
    (hbot_x : deriv u (-H) = 0) (hbot_y : deriv v (-H) = 0)
    (hcont_mu' : ContinuousOn (fun z ↦ m z * deriv u z) (Icc (-H) 0))
    (hcont_mv' : ContinuousOn (fun z ↦ m z * deriv v z) (Icc (-H) 0))
    (hint_u : IntervalIntegrable (fun z ↦ ρ z * u z) volume (-H) 0)
    (hint_v : IntervalIntegrable (fun z ↦ ρ z * v z) volume (-H) 0) :
    (ekmanTransportReal H ρ u v).1 * τx + (ekmanTransportReal H ρ u v).2 * τy = 0 := by
  rw [ekmanTransport_inner_windStress hf hH hsol hsurf_x hsurf_y hcont_mu' hcont_mv' hint_u hint_v,
    hbot_x, hbot_y]
  ring

end Papers.arxiv_2607_29261
