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

public import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Harmonics
public import PaperLib.Geometry.Sphere.ColatitudeChart
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Analysis.SpecialFunctions.SphericalHarmonics.Legendre
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Physics-Convention Spherical Harmonics, Parity Symmetry, and Sector Ansätze

Formalizes the angular harmonics, parity transformation, and axial/polar electromagnetic
four-potential ansätze of Section 2 (`\label{sec:EM-settings}`, Eqs. (2.6)--(2.7)) of Guvendi,
Mustafa, Gurtas Dogan, and Hassanabadi (`arXiv:2604.07371v2`):

* `sphericalHarmonicPhys ℓ m θ φ`: re-indexing of `SphericalHarmonic.sphericalHarmonic` to the
  physics convention with colatitude `θ ∈ (0, π)` first and azimuth `φ ∈ ℝ` second.
* `angularLaplacian` and `IsAngularHarmonicMode`: complex spherical Laplace--Beltrami operator on
  $S^2$, proved to agree with `Geometry.Sphere.colatLaplacian` on real and imaginary parts,
  together with smoothness (`ContDiffAt ℝ ∞`) and the exact eigenvalue equation
  $\Delta_{S^2} Y^{\ell m} = -\ell(\ell + 1) Y^{\ell m}$ on $(0, \pi) \times \mathbb{R}$.
* `parityAngles` and `sphericalHarmonicPhys_parity`: parity transformation
  $(\theta, \phi) \mapsto (\pi - \theta, \phi + \pi)$ scaling $Y^{\ell m}$ by $(-1)^\ell$, plus
  non-vanishing concrete witnesses for $\ell = 1$.
* `axialPotential` (Eq. (2.6)) and `polarPotential` (Eq. (2.7)): the odd-parity and even-parity
  four-potential ansätze and their opposite covector pullback parity signs $(-1)^{\ell+1}$ vs.
  $(-1)^\ell$ under $d\theta \mapsto -d\theta$, $d\phi \mapsto d\phi$.

## Main declarations

* `sphericalHarmonicPhys`, `angularLaplacian`, `angularLaplacian_eq_ofReal_colatLaplacian`,
  `IsAngularHarmonicMode`, `contDiffAt_sphericalHarmonicPhys`,
  `angularLaplacian_sphericalHarmonicPhys`, `isAngularHarmonicMode_sphericalHarmonicPhys`,
  `colatLaplacian_sphericalHarmonicRe`, `colatLaplacian_sphericalHarmonicIm`.
* `parityAngles`, `sphericalHarmonicPhys_parity`, `sphericalHarmonicPhys_one_zero_zero_ne_zero`,
  `sphericalHarmonicPhys_one_one_ne_zero`.
* `axialPotential`, `polarPotential`, `parityCoord`, `parityPullbackCovector`,
  `axialPotential_parityPullback`, `polarPotential_parityPullback`.

## Source correspondence

Corresponds to `main.tex` Section `\label{sec:EM-settings}`:
parity transformation (L172--176), axial ansatz Eq. (2.6), and polar ansatz
Eq. (2.7).

## Formalization Notes

None in this module (Eqs. (2.6)--(2.7) and the parity eigenvalues match standard conventions).
-/

@[expose] public section

noncomputable section

open scoped ContDiff Polynomial Real Topology

namespace Papers.arxiv_2604_07371

/-! ### 1. Physics-Convention Spherical Harmonics and Angular Eigenvalue Equation -/

section SphericalHarmonics

/-- Physics-convention spherical harmonic $Y^{\ell m}(\theta, \phi)$ with colatitude $\theta$
first and azimuth $\phi$ second, defined from `SphericalHarmonic.sphericalHarmonic`. -/
def sphericalHarmonicPhys (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) : ℂ :=
  SphericalHarmonic.sphericalHarmonic ℓ m φ θ

theorem sphericalHarmonicPhys_def (ℓ : ℕ) (m : ℤ) :
    sphericalHarmonicPhys ℓ m = fun θ φ ↦ SphericalHarmonic.sphericalHarmonic ℓ m φ θ := rfl

@[grind =]
theorem sphericalHarmonicPhys_apply (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) :
    sphericalHarmonicPhys ℓ m θ φ = SphericalHarmonic.sphericalHarmonic ℓ m φ θ := rfl

/-- Vanishing of `sphericalHarmonicPhys ℓ m` whenever $|m| > \ell$. -/
theorem sphericalHarmonicPhys_eq_zero_of_abs_gt {ℓ : ℕ} {m : ℤ} (hm : (ℓ : ℤ) < |m|)
    (θ φ : ℝ) :
    sphericalHarmonicPhys ℓ m θ φ = 0 := by
  rw [sphericalHarmonicPhys_apply]
  rcases lt_or_ge m 0 with hm0 | hm0
  · exact SphericalHarmonic.sphericalHarmonic_eq_zero_of_lt
      (by rw [abs_of_neg hm0] at hm; omega) φ θ
  · exact SphericalHarmonic.sphericalHarmonic_eq_zero_of_gt
      (by rw [abs_of_nonneg hm0] at hm; omega) φ θ

/-- Azimuthal derivative `HasDerivAt` of `sphericalHarmonicPhys`:
$\partial_\phi Y^{\ell m}(\theta, \phi) = i m Y^{\ell m}(\theta, \phi)$. -/
theorem hasDerivAt_sphericalHarmonicPhys_phi (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) :
    HasDerivAt (fun s ↦ sphericalHarmonicPhys ℓ m θ s)
      (Complex.I * (m : ℂ) * sphericalHarmonicPhys ℓ m θ φ) φ :=
  SphericalHarmonic.hasDerivAt_sphericalHarmonic_theta ℓ m φ θ

/-- Azimuthal `deriv` of `sphericalHarmonicPhys`:
$\partial_\phi Y^{\ell m}(\theta, \phi) = i m Y^{\ell m}(\theta, \phi)$. -/
theorem deriv_sphericalHarmonicPhys_phi (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) :
    deriv (fun s ↦ sphericalHarmonicPhys ℓ m θ s) φ =
      Complex.I * (m : ℂ) * sphericalHarmonicPhys ℓ m θ φ :=
  (hasDerivAt_sphericalHarmonicPhys_phi ℓ m θ φ).deriv

/-- Second azimuthal derivative `HasDerivAt` of `sphericalHarmonicPhys`:
$\partial_\phi^2 Y^{\ell m}(\theta, \phi) = -m^2 Y^{\ell m}(\theta, \phi)$. -/
theorem hasDerivAt_deriv_sphericalHarmonicPhys_phi (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) :
    HasDerivAt (fun s ↦ deriv (fun u ↦ sphericalHarmonicPhys ℓ m θ u) s)
      (-((m : ℂ) ^ 2) * sphericalHarmonicPhys ℓ m θ φ) φ := by
  have hfun : (fun s ↦ deriv (fun u ↦ sphericalHarmonicPhys ℓ m θ u) s) =
      fun s ↦ (Complex.I * (m : ℂ)) * sphericalHarmonicPhys ℓ m θ s := by
    ext s; exact deriv_sphericalHarmonicPhys_phi ℓ m θ s
  rw [hfun]
  refine ((hasDerivAt_sphericalHarmonicPhys_phi ℓ m θ φ).const_mul _).congr_deriv ?_
  calc
    (Complex.I * (m : ℂ)) * (Complex.I * (m : ℂ) * sphericalHarmonicPhys ℓ m θ φ)
      = (Complex.I ^ 2) * ((m : ℂ) ^ 2) * sphericalHarmonicPhys ℓ m θ φ := by ring
    _ = -((m : ℂ) ^ 2) * sphericalHarmonicPhys ℓ m θ φ := by rw [Complex.I_sq]; ring

/-- Second azimuthal `deriv` of `sphericalHarmonicPhys`:
$\partial_\phi^2 Y^{\ell m}(\theta, \phi) = -m^2 Y^{\ell m}(\theta, \phi)$. -/
theorem deriv_deriv_sphericalHarmonicPhys_phi (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) :
    deriv (fun s ↦ deriv (fun u ↦ sphericalHarmonicPhys ℓ m θ u) s) φ =
      -((m : ℂ) ^ 2) * sphericalHarmonicPhys ℓ m θ φ :=
  (hasDerivAt_deriv_sphericalHarmonicPhys_phi ℓ m θ φ).deriv

/-- Colatitude ladder derivative `HasDerivAt` of `sphericalHarmonicPhys` on $\theta \in (0, \pi)$
for $-\ell \le m$. -/
theorem hasDerivAt_sphericalHarmonicPhys_theta {ℓ : ℕ} {m : ℤ} (hm : -(ℓ : ℤ) ≤ m)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) (φ : ℝ) :
    HasDerivAt (fun t ↦ sphericalHarmonicPhys ℓ m t φ)
      ((m : ℂ) * ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * sphericalHarmonicPhys ℓ m θ φ +
        ((Real.sqrt (((ℓ : ℝ) - (m : ℝ)) * ((ℓ : ℝ) + (m : ℝ) + 1)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (φ : ℂ)) * sphericalHarmonicPhys ℓ (m + 1) θ φ) θ :=
  SphericalHarmonic.hasDerivAt_sphericalHarmonic_phi hm φ hθ

/-- On the polar-angle open interval `(0, π)`, `sphericalHarmonicPhys ℓ m` agrees with a smooth
trigonometric-polynomial formula without fractional powers. -/
private lemma sphericalHarmonicPhys_eq_smooth_on (ℓ : ℕ) (m : ℤ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) (φ : ℝ) :
    let k := m.natAbs
    let c : ℝ := SphericalHarmonic.normFactor ℓ m *
      if 0 ≤ m then (-1 : ℝ) ^ k else ((ℓ - k).factorial : ℝ) / ((ℓ + k).factorial : ℝ)
    let Q : ℝ[X] := (Polynomial.derivative^[k]) (Polynomial.legendre ℓ)
    sphericalHarmonicPhys ℓ m θ φ =
      ((c * Real.sin θ ^ k * Q.eval (Real.cos θ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
  dsimp only
  rw [sphericalHarmonicPhys_apply, SphericalHarmonic.sphericalHarmonic_def,
    Real.assocLegendre_cos ℓ m (Set.Ioo_subset_Icc_self hθ)]
  congr 1; congr 1; ring

/-- Smoothness (`C^∞`) of `(θ, φ) ↦ sphericalHarmonicPhys ℓ m θ φ` at every `(θ, φ)` with
`θ ∈ (0, π)`. -/
theorem contDiffAt_sphericalHarmonicPhys (ℓ : ℕ) (m : ℤ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) (φ : ℝ) :
    ContDiffAt ℝ ∞ (Function.uncurry (sphericalHarmonicPhys ℓ m)) (θ, φ) := by
  let k := m.natAbs
  let c : ℝ := SphericalHarmonic.normFactor ℓ m *
    if 0 ≤ m then (-1 : ℝ) ^ k else ((ℓ - k).factorial : ℝ) / ((ℓ + k).factorial : ℝ)
  let Q : ℝ[X] := (Polynomial.derivative^[k]) (Polynomial.legendre ℓ)
  let F : ℝ × ℝ → ℂ := fun p ↦
    ((c * Real.sin p.1 ^ k * Q.eval (Real.cos p.1) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (m : ℂ) * (p.2 : ℂ))
  have hQ : ContDiff ℝ ∞ (fun t : ℝ ↦ Q.eval t) := by
    simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
      Q.contDiff_aeval (𝕜 := ℝ) (n := ∞)
  have hθ_part : ContDiff ℝ ∞ (fun t : ℝ ↦ c * Real.sin t ^ k * Q.eval (Real.cos t)) :=
    (contDiff_const.mul (Real.contDiff_sin.pow k)).mul (hQ.comp Real.contDiff_cos)
  have hF1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦
      ((c * Real.sin p.1 ^ k * Q.eval (Real.cos p.1) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (hθ_part.comp contDiff_fst)
  have hF2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ Complex.exp (Complex.I * (m : ℂ) * (p.2 : ℂ))) :=
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).cexp)
  have hF : ContDiffAt ℝ ∞ F (θ, φ) := (hF1.mul hF2).contDiffAt
  have hev : Function.uncurry (sphericalHarmonicPhys ℓ m) =ᶠ[𝓝 (θ, φ)] F := by
    filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds ⟨hθ, Set.mem_univ φ⟩] with p hp
    exact sphericalHarmonicPhys_eq_smooth_on ℓ m hp.1 p.2
  exact hF.congr_of_eventuallyEq hev

/-- Spherical Laplace--Beltrami operator in colatitude-azimuth coordinates $(\theta, \phi)$ on
complex-valued angular functions:
$\Delta_{S^2} Y = \frac{1}{\sin\theta}\partial_\theta(\sin\theta\,\partial_\theta Y)
+ \frac{1}{\sin^2\theta}\partial_\phi^2 Y$. -/
def angularLaplacian (Y : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  (Real.sin θ : ℂ)⁻¹ * deriv (fun θ' ↦ (Real.sin θ' : ℂ) * deriv (fun s ↦ Y s φ) θ') θ +
    ((Real.sin θ ^ 2 : ℝ) : ℂ)⁻¹ * deriv (fun φ' ↦ deriv (fun s ↦ Y θ s) φ') φ

theorem angularLaplacian_def (Y : ℝ → ℝ → ℂ) :
    angularLaplacian Y = fun θ φ ↦
      (Real.sin θ : ℂ)⁻¹ * deriv (fun θ' ↦ (Real.sin θ' : ℂ) * deriv (fun s ↦ Y s φ) θ') θ +
        ((Real.sin θ ^ 2 : ℝ) : ℂ)⁻¹ * deriv (fun φ' ↦ deriv (fun s ↦ Y θ s) φ') φ := rfl

@[grind =]
theorem angularLaplacian_apply (Y : ℝ → ℝ → ℂ) (θ φ : ℝ) :
    angularLaplacian Y θ φ =
      (Real.sin θ : ℂ)⁻¹ * deriv (fun θ' ↦ (Real.sin θ' : ℂ) * deriv (fun s ↦ Y s φ) θ') θ +
        ((Real.sin θ ^ 2 : ℝ) : ℂ)⁻¹ * deriv (fun φ' ↦ deriv (fun s ↦ Y θ s) φ') φ := rfl

private lemma deriv_complex_split {f : ℝ → ℂ} {t : ℝ} (hf : DifferentiableAt ℝ f t) :
    deriv f t =
      ((deriv (fun s ↦ (f s).re) t : ℝ) : ℂ) +
        Complex.I * ((deriv (fun s ↦ (f s).im) t : ℝ) : ℂ) := by
  have hd : HasDerivAt f (deriv f t) t := hf.hasDerivAt
  have hre : HasDerivAt (fun s ↦ (f s).re) (deriv f t).re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
  have him : HasDerivAt (fun s ↦ (f s).im) (deriv f t).im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
  calc
    deriv f t = ((deriv f t).re : ℂ) + ((deriv f t).im : ℂ) * Complex.I :=
      (Complex.re_add_im (deriv f t)).symm
    _ = ((deriv (fun s ↦ (f s).re) t : ℝ) : ℂ) +
        Complex.I * ((deriv (fun s ↦ (f s).im) t : ℝ) : ℂ) := by
      rw [hre.deriv, him.deriv, mul_comm Complex.I]

private lemma differentiableAt_deriv_of_contDiffAt_complex {g : ℝ → ℂ} {x : ℝ}
    (hg : ContDiffAt ℝ 2 g x) :
    (∀ᶠ t in nhds x, DifferentiableAt ℝ g t) ∧ DifferentiableAt ℝ (deriv g) x := by
  have hev : ∀ᶠ t in nhds x, DifferentiableAt ℝ g t := by
    filter_upwards [hg.eventually (by simp)] with t ht
    exact ht.differentiableAt two_ne_zero
  have hfderiv : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hderiv : DifferentiableAt ℝ (deriv g) x := by
    have hfun : deriv g = fun t ↦ fderiv ℝ g t 1 := rfl
    rw [hfun]
    exact (ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).differentiableAt.comp x hfderiv
  exact ⟨hev, hderiv⟩

/-- Exact real-and-imaginary splitting of `angularLaplacian Y θ φ` in terms of
`Geometry.Sphere.colatLaplacian` whenever `Y` is $C^2$ near `(θ, φ)`. -/
theorem angularLaplacian_eq_ofReal_colatLaplacian {Y : ℝ → ℝ → ℂ} {θ φ : ℝ}
    (hY : ContDiffAt ℝ 2 (Function.uncurry Y) (θ, φ)) :
    angularLaplacian Y θ φ =
      (Geometry.Sphere.colatLaplacian (fun θ' φ' ↦ (Y θ' φ').re) θ φ : ℂ) +
        Complex.I * (Geometry.Sphere.colatLaplacian (fun θ' φ' ↦ (Y θ' φ').im) θ φ : ℂ) := by
  have hYθ : ContDiffAt ℝ 2 (fun θ' ↦ Y θ' φ) θ :=
    hY.comp θ (contDiffAt_id.prodMk contDiffAt_const)
  have hYφ : ContDiffAt ℝ 2 (fun φ' ↦ Y θ φ') φ :=
    hY.comp φ (contDiffAt_const.prodMk contDiffAt_id)
  obtain ⟨hθ_ev, hθ_d⟩ := differentiableAt_deriv_of_contDiffAt_complex hYθ
  obtain ⟨hφ_ev, hφ_d⟩ := differentiableAt_deriv_of_contDiffAt_complex hYφ
  have h_prod :
      (fun θ' ↦ (Real.sin θ' : ℂ) * deriv (fun s ↦ Y s φ) θ') =ᶠ[nhds θ]
        fun θ' ↦ ((Real.sin θ' * deriv (fun s ↦ (Y s φ).re) θ' : ℝ) : ℂ) +
          Complex.I * ((Real.sin θ' * deriv (fun s ↦ (Y s φ).im) θ' : ℝ) : ℂ) := by
    filter_upwards [hθ_ev] with θ' hθ'
    rw [deriv_complex_split hθ']
    push_cast; ring
  have h_prod_diff :
      DifferentiableAt ℝ (fun θ' ↦ (Real.sin θ' : ℂ) * deriv (fun s ↦ Y s φ) θ') θ :=
    (Real.differentiableAt_sin.hasDerivAt.ofReal_comp.differentiableAt).mul hθ_d
  have hd_prod :
      deriv (fun θ' ↦ (Real.sin θ' : ℂ) * deriv (fun s ↦ Y s φ) θ') θ =
        ((deriv (fun θ' ↦ Real.sin θ' * deriv (fun s ↦ (Y s φ).re) θ') θ : ℝ) : ℂ) +
          Complex.I *
            ((deriv (fun θ' ↦ Real.sin θ' * deriv (fun s ↦ (Y s φ).im) θ') θ : ℝ) : ℂ) := by
    have hsplit := deriv_complex_split h_prod_diff
    have hre_ev :
        (fun θ' ↦ ((Real.sin θ' : ℂ) * deriv (fun s ↦ Y s φ) θ').re) =ᶠ[nhds θ]
          fun θ' ↦ Real.sin θ' * deriv (fun s ↦ (Y s φ).re) θ' := by
      filter_upwards [h_prod] with θ' hθ'
      rw [hθ', Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]; ring
    have him_ev :
        (fun θ' ↦ ((Real.sin θ' : ℂ) * deriv (fun s ↦ Y s φ) θ').im) =ᶠ[nhds θ]
          fun θ' ↦ Real.sin θ' * deriv (fun s ↦ (Y s φ).im) θ' := by
      filter_upwards [h_prod] with θ' hθ'
      rw [hθ', Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re]; ring
    rw [hre_ev.deriv_eq, him_ev.deriv_eq] at hsplit
    exact hsplit
  have h_phi_ev :
      (fun φ' ↦ deriv (fun s ↦ Y θ s) φ') =ᶠ[nhds φ]
        fun φ' ↦ ((deriv (fun s ↦ (Y θ s).re) φ' : ℝ) : ℂ) +
          Complex.I * ((deriv (fun s ↦ (Y θ s).im) φ' : ℝ) : ℂ) := by
    filter_upwards [hφ_ev] with φ' hφ'; exact deriv_complex_split hφ'
  have hd_phi :
      deriv (fun φ' ↦ deriv (fun s ↦ Y θ s) φ') φ =
        ((deriv (fun φ' ↦ deriv (fun s ↦ (Y θ s).re) φ') φ : ℝ) : ℂ) +
          Complex.I * ((deriv (fun φ' ↦ deriv (fun s ↦ (Y θ s).im) φ') φ : ℝ) : ℂ) := by
    have hsplit := deriv_complex_split hφ_d
    have hre_ev :
        (fun φ' ↦ (deriv (fun s ↦ Y θ s) φ').re) =ᶠ[nhds φ]
          fun φ' ↦ deriv (fun s ↦ (Y θ s).re) φ' := by
      filter_upwards [h_phi_ev] with φ' hφ'
      rw [hφ', Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.I_im, Complex.ofReal_im]; ring
    have him_ev :
        (fun φ' ↦ (deriv (fun s ↦ Y θ s) φ').im) =ᶠ[nhds φ]
          fun φ' ↦ deriv (fun s ↦ (Y θ s).im) φ' := by
      filter_upwards [h_phi_ev] with φ' hφ'
      rw [hφ', Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
        Complex.I_im, Complex.ofReal_re]; ring
    rw [hre_ev.deriv_eq, him_ev.deriv_eq] at hsplit
    exact hsplit
  rw [angularLaplacian_apply, hd_prod, hd_phi,
    Geometry.Sphere.colatLaplacian_def, Geometry.Sphere.colatLaplacian_def]
  push_cast; ring

/-- Expanded second-derivative formula for `angularLaplacian Y θ φ` when `Y` is $C^2$ near
`(θ, φ)` and `Real.sin θ ≠ 0`. -/
theorem angularLaplacian_eq {Y : ℝ → ℝ → ℂ} {θ φ : ℝ} (hsin : Real.sin θ ≠ 0)
    (hY : ContDiffAt ℝ 2 (Function.uncurry Y) (θ, φ)) :
    angularLaplacian Y θ φ =
      deriv (fun θ' ↦ deriv (fun s ↦ Y s φ) θ') θ +
        ((Real.cos θ / Real.sin θ : ℝ) : ℂ) * deriv (fun s ↦ Y s φ) θ +
        ((Real.sin θ ^ 2 : ℝ) : ℂ)⁻¹ * deriv (fun φ' ↦ deriv (fun s ↦ Y θ s) φ') φ := by
  have hYθ : ContDiffAt ℝ 2 (fun θ' ↦ Y θ' φ) θ :=
    hY.comp θ (contDiffAt_id.prodMk contDiffAt_const)
  obtain ⟨_, hθ_d⟩ := differentiableAt_deriv_of_contDiffAt_complex hYθ
  have hd_sin : HasDerivAt (fun θ' ↦ (Real.sin θ' : ℂ)) (Real.cos θ : ℂ) θ :=
    (Real.hasDerivAt_sin θ).ofReal_comp
  have hd_prod :
      HasDerivAt (fun θ' ↦ (Real.sin θ' : ℂ) * deriv (fun s ↦ Y s φ) θ')
        ((Real.cos θ : ℂ) * deriv (fun s ↦ Y s φ) θ +
          (Real.sin θ : ℂ) * deriv (fun θ' ↦ deriv (fun s ↦ Y s φ) θ') θ) θ :=
    hd_sin.mul hθ_d.hasDerivAt
  have hsinC : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsin
  rw [angularLaplacian_apply, hd_prod.deriv, Complex.ofReal_pow, Complex.ofReal_div]
  field_simp [hsinC]
  ring

/-- An angular function `Y : ℝ → ℝ → ℂ` is a degree-`ℓ` angular harmonic mode if it is $C^2$ on
`(0, π) × ℝ` and satisfies the spherical eigenvalue PDE
$\Delta_{S^2} Y = -\ell(\ell + 1) Y$ on `(0, π) × ℝ`. -/
def IsAngularHarmonicMode (ℓ : ℕ) (Y : ℝ → ℝ → ℂ) : Prop :=
  (∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, ∀ φ : ℝ,
      ContDiffAt ℝ 2 (Function.uncurry Y) (θ, φ)) ∧
    ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, ∀ φ : ℝ,
      angularLaplacian Y θ φ = -((ℓ : ℂ) * ((ℓ : ℂ) + 1)) * Y θ φ

theorem isAngularHarmonicMode_def (ℓ : ℕ) (Y : ℝ → ℝ → ℂ) :
    IsAngularHarmonicMode ℓ Y =
      ((∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, ∀ φ : ℝ,
          ContDiffAt ℝ 2 (Function.uncurry Y) (θ, φ)) ∧
        ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, ∀ φ : ℝ,
          angularLaplacian Y θ φ = -((ℓ : ℂ) * ((ℓ : ℂ) + 1)) * Y θ φ) := rfl

@[simp, grind =]
theorem isAngularHarmonicMode_iff (ℓ : ℕ) (Y : ℝ → ℝ → ℂ) :
    IsAngularHarmonicMode ℓ Y ↔
      (∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, ∀ φ : ℝ,
          ContDiffAt ℝ 2 (Function.uncurry Y) (θ, φ)) ∧
        ∀ θ ∈ Set.Ioo (0 : ℝ) Real.pi, ∀ φ : ℝ,
          angularLaplacian Y θ φ = -((ℓ : ℂ) * ((ℓ : ℂ) + 1)) * Y θ φ := Iff.rfl

private lemma legendre_polar_sturm_liouville (ℓ k : ℕ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) :
    let Q := fun j t ↦ ((Polynomial.derivative^[j]) (Polynomial.legendre ℓ)).eval (Real.cos t)
    let u : ℝ → ℝ := fun t ↦ Real.sin t ^ k * Q k t
    (Real.sin θ)⁻¹ * deriv (fun θ' ↦ Real.sin θ' * deriv u θ') θ -
        ((k : ℝ) ^ 2 / Real.sin θ ^ 2) * u θ =
      -((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * u θ := by
  dsimp only
  set P : ℕ → ℝ[X] := fun j ↦ (Polynomial.derivative^[j]) (Polynomial.legendre ℓ)
  set Q : ℕ → ℝ → ℝ := fun j t ↦ (P j).eval (Real.cos t)
  set u : ℝ → ℝ := fun t ↦ Real.sin t ^ k * Q k t
  set w : ℝ → ℝ := fun t ↦
    (k : ℝ) * (Real.sin t ^ k * Real.cos t) * Q k t - Real.sin t ^ (k + 2) * Q (k + 1) t
  have hsin_ne : Real.sin θ ≠ 0 := (Real.sin_pos_of_mem_Ioo hθ).ne'
  have hdQ (j : ℕ) (t : ℝ) : HasDerivAt (Q j) (-(Real.sin t) * Q (j + 1) t) t := by
    have hp : HasDerivAt (fun x ↦ (P j).eval x) ((P (j + 1)).eval (Real.cos t)) (Real.cos t) := by
      have h := (P j).hasDerivAt (Real.cos t)
      rwa [show Polynomial.derivative (P j) = P (j + 1) by
        simp [P, Function.iterate_succ_apply']] at h
    refine (hp.comp t (Real.hasDerivAt_cos t)).congr_deriv ?_
    simp [Q]; ring
  have hdu (t : ℝ) :
      HasDerivAt u ((k : ℝ) * Real.sin t ^ (k - 1) * Real.cos t * Q k t -
        Real.sin t ^ (k + 1) * Q (k + 1) t) t := by
    have hs : HasDerivAt (fun s ↦ Real.sin s ^ k)
        ((k : ℝ) * Real.sin t ^ (k - 1) * Real.cos t) t :=
      (Real.hasDerivAt_sin t).pow k
    refine (hs.mul (hdQ k t)).congr_deriv ?_
    rw [pow_succ]; ring
  have hsin_w : (fun θ' ↦ Real.sin θ' * deriv u θ') = w := by
    ext t
    rw [(hdu t).deriv]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp [w, pow_succ]; ring
    · have hpow : Real.sin t * Real.sin t ^ (k - 1) = Real.sin t ^ k := by
        rw [← pow_succ', Nat.sub_add_cancel hk]
      simp only [w, pow_add, pow_two, pow_one]
      linear_combination (k : ℝ) * Real.cos t * Q k t * hpow
  have hdw :
      HasDerivAt w
        ((k : ℝ) * ((k : ℝ) * Real.sin θ ^ (k - 1) * Real.cos θ ^ 2 -
            Real.sin θ ^ (k + 1)) * Q k θ -
          (2 * (k : ℝ) + 2) * Real.sin θ ^ (k + 1) * Real.cos θ * Q (k + 1) θ +
          Real.sin θ ^ (k + 3) * Q (k + 2) θ) θ := by
    have hs1 : HasDerivAt (fun t ↦ Real.sin t ^ k * Real.cos t)
        ((k : ℝ) * Real.sin θ ^ (k - 1) * Real.cos θ ^ 2 - Real.sin θ ^ (k + 1)) θ := by
      have hs : HasDerivAt (fun t ↦ Real.sin t ^ k)
          ((k : ℝ) * Real.sin θ ^ (k - 1) * Real.cos θ) θ :=
        (Real.hasDerivAt_sin θ).pow k
      refine (hs.mul (Real.hasDerivAt_cos θ)).congr_deriv ?_
      rw [pow_succ]; ring
    have ht1 : HasDerivAt (fun t ↦ (k : ℝ) * (Real.sin t ^ k * Real.cos t) * Q k t)
        ((k : ℝ) * ((k : ℝ) * Real.sin θ ^ (k - 1) * Real.cos θ ^ 2 - Real.sin θ ^ (k + 1)) *
            Q k θ -
          (k : ℝ) * Real.sin θ ^ (k + 1) * Real.cos θ * Q (k + 1) θ) θ := by
      refine ((hs1.const_mul (k : ℝ)).mul (hdQ k θ)).congr_deriv ?_
      rw [pow_succ]; ring
    have hs2 : HasDerivAt (fun t ↦ Real.sin t ^ (k + 2))
        (((k + 2 : ℕ) : ℝ) * Real.sin θ ^ (k + 1) * Real.cos θ) θ := by
      refine ((Real.hasDerivAt_sin θ).pow (k + 2)).congr_deriv ?_
      simp
    have ht2 : HasDerivAt (fun t ↦ Real.sin t ^ (k + 2) * Q (k + 1) t)
        (((k + 2 : ℕ) : ℝ) * Real.sin θ ^ (k + 1) * Real.cos θ * Q (k + 1) θ -
          Real.sin θ ^ (k + 3) * Q (k + 2) θ) θ := by
      refine (hs2.mul (hdQ (k + 1) θ)).congr_deriv ?_
      rw [show k + 3 = (k + 2) + 1 by ring, pow_succ]; ring
    refine (ht1.sub ht2).congr_deriv ?_
    push_cast; ring
  have hode := Polynomial.iterate_derivative_legendre_eval_ode ℓ k (Real.cos θ)
  rw [show 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 by linarith [Real.sin_sq_add_cos_sq θ]] at hode
  have hcos_sq : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  rw [hsin_w, hdw.deriv]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.cast_zero, zero_mul, sub_zero, zero_add, pow_zero, one_mul, pow_one,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div]
    rw [show Real.sin θ ^ 3 = Real.sin θ * Real.sin θ ^ 2 by ring]
    field_simp [hsin_ne]
    simp only [zero_add] at hode
    linear_combination Real.sin θ * hode
  · have hkill : Real.sin θ ^ (k - 1) * Real.sin θ = Real.sin θ ^ k := by
      rw [← pow_succ, Nat.sub_add_cancel hk]
    have h1 :
        Real.sin θ * ((k : ℝ) * ((k : ℝ) * Real.sin θ ^ (k - 1) * Real.cos θ ^ 2 -
            Real.sin θ ^ (k + 1)) * Q k θ) =
          (k : ℝ) ^ 2 * Real.sin θ ^ k * Real.cos θ ^ 2 * Q k θ -
            (k : ℝ) * Real.sin θ ^ (k + 2) * Q k θ := by
      rw [show Real.sin θ ^ (k + 2) = Real.sin θ * Real.sin θ ^ (k + 1) by rw [pow_succ']]
      linear_combination (k : ℝ) ^ 2 * Real.cos θ ^ 2 * Q k θ * hkill
    have h2 : Real.sin θ ^ (k + 1) = Real.sin θ ^ k * Real.sin θ := by rw [pow_succ]
    have h3 : Real.sin θ ^ (k + 2) = Real.sin θ ^ k * Real.sin θ ^ 2 := by rw [pow_add]
    have h4 : Real.sin θ ^ (k + 3) = Real.sin θ ^ k * Real.sin θ ^ 3 := by rw [pow_add]
    field_simp [hsin_ne]
    rw [mul_add, mul_sub, h1, h2, h3, h4, hcos_sq]
    linear_combination Real.sin θ ^ k * Real.sin θ ^ 2 * hode

/-- **Spherical harmonic eigenvalue PDE**: for all `ℓ : ℕ`, `m : ℤ`, `θ ∈ (0, π)`, and `φ : ℝ`,
$\Delta_{S^2} Y^{\ell m}(\theta, \phi) = -\ell(\ell + 1) Y^{\ell m}(\theta, \phi)$. -/
theorem angularLaplacian_sphericalHarmonicPhys (ℓ : ℕ) (m : ℤ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) (φ : ℝ) :
    angularLaplacian (sphericalHarmonicPhys ℓ m) θ φ =
      -((ℓ : ℂ) * ((ℓ : ℂ) + 1)) * sphericalHarmonicPhys ℓ m θ φ := by
  let k := m.natAbs
  let c : ℝ := SphericalHarmonic.normFactor ℓ m *
    if 0 ≤ m then (-1 : ℝ) ^ k else ((ℓ - k).factorial : ℝ) / ((ℓ + k).factorial : ℝ)
  let Q : ℝ[X] := (Polynomial.derivative^[k]) (Polynomial.legendre ℓ)
  let u : ℝ → ℝ := fun t ↦ Real.sin t ^ k * Q.eval (Real.cos t)
  let e : ℂ := Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))
  have hθ_ev :
      (fun t ↦ sphericalHarmonicPhys ℓ m t φ) =ᶠ[𝓝 θ]
        fun t ↦ ((c * u t : ℝ) : ℂ) * e := by
    filter_upwards [Ioo_mem_nhds hθ.1 hθ.2] with t ht
    rw [sphericalHarmonicPhys_eq_smooth_on ℓ m ht φ, mul_assoc]
  have hu_diff (t : ℝ) : DifferentiableAt ℝ u t :=
    ((Real.differentiableAt_sin.pow k).mul
      (((Q.hasDerivAt (Real.cos t)).comp t (Real.hasDerivAt_cos t)).differentiableAt))
  have h_d1_ev :
      (fun θ' ↦ (Real.sin θ' : ℂ) * deriv (fun s ↦ sphericalHarmonicPhys ℓ m s φ) θ') =ᶠ[𝓝 θ]
        fun θ' ↦ ((c : ℂ) * e) * ((Real.sin θ' * deriv u θ' : ℝ) : ℂ) := by
    filter_upwards [hθ_ev.eventually_nhds] with θ' hθ'
    have hθ'_eq :
        (fun s ↦ sphericalHarmonicPhys ℓ m s φ) =ᶠ[𝓝 θ'] fun s ↦ ((c * u s : ℝ) : ℂ) * e :=
      hθ'
    have h_mul : (fun s ↦ ((c * u s : ℝ) : ℂ) * e) =
        fun s ↦ ((c : ℂ) * e) * (u s : ℂ) := by
      ext s; push_cast; ring
    have hd : HasDerivAt (fun s ↦ ((c : ℂ) * e) * (u s : ℂ))
        (((c : ℂ) * e) * ((deriv u θ' : ℝ) : ℂ)) θ' :=
      ((hu_diff θ').hasDerivAt.ofReal_comp).const_mul ((c : ℂ) * e)
    rw [hθ'_eq.deriv_eq, h_mul, hd.deriv]
    push_cast; ring
  have h_d2_theta :
      deriv (fun θ' ↦ (Real.sin θ' : ℂ) * deriv (fun s ↦ sphericalHarmonicPhys ℓ m s φ) θ') θ =
        ((c : ℂ) * e) * ((deriv (fun θ' ↦ Real.sin θ' * deriv u θ') θ : ℝ) : ℂ) := by
    have h_sm_diff : DifferentiableAt ℝ (fun θ' ↦ Real.sin θ' * deriv u θ') θ := by
      have hQp : ContDiff ℝ 2 (fun x : ℝ ↦ Q.eval x) := by
        simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using
          Q.contDiff_aeval (𝕜 := ℝ) (n := 2)
      have hu_smooth : ContDiffAt ℝ 2 u θ :=
        ((Real.contDiff_sin.pow k).contDiffAt).mul (hQp.comp Real.contDiff_cos).contDiffAt
      have hf : DifferentiableAt ℝ (fderiv ℝ u) θ :=
        (hu_smooth.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
      have hdu_diff : DifferentiableAt ℝ (deriv u) θ := by
        change DifferentiableAt ℝ (fun t ↦ fderiv ℝ u t 1) θ
        exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp θ hf
      exact Real.differentiableAt_sin.mul hdu_diff
    have hd := (h_sm_diff.hasDerivAt.ofReal_comp).const_mul ((c : ℂ) * e)
    rw [h_d1_ev.deriv_eq, hd.deriv]
  have hm_sq : ((m : ℂ) ^ 2) = ((k : ℂ) ^ 2) := by
    have hkm : (k : ℤ) ^ 2 = m ^ 2 := by simp [k, sq_abs]
    exact_mod_cast hkm.symm
  have hsl := legendre_polar_sturm_liouville ℓ k hθ
  have hY_eq : sphericalHarmonicPhys ℓ m θ φ = ((c : ℂ) * e) * (u θ : ℂ) := by
    rw [sphericalHarmonicPhys_eq_smooth_on ℓ m hθ φ, mul_assoc]
    dsimp only [u, c, Q, k, e]
    push_cast; ring
  have hsinC : (Real.sin θ : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_mem_Ioo hθ).ne'
  rw [angularLaplacian_apply, h_d2_theta, deriv_deriv_sphericalHarmonicPhys_phi, hY_eq, hm_sq]
  have hslC := congrArg (fun r : ℝ ↦ (r : ℂ)) hsl
  simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_inv,
    Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_neg] at hslC
  simp only [Complex.ofReal_pow]
  field_simp [hsinC]
  field_simp [hsinC] at hslC
  dsimp only [u]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]
  linear_combination ((c : ℂ) * e) * hslC

/-- Every `sphericalHarmonicPhys ℓ m` is a genuine `IsAngularHarmonicMode ℓ`. -/
theorem isAngularHarmonicMode_sphericalHarmonicPhys (ℓ : ℕ) (m : ℤ) :
    IsAngularHarmonicMode ℓ (sphericalHarmonicPhys ℓ m) := by
  refine ⟨fun θ hθ φ ↦ ?_, fun θ hθ φ ↦ angularLaplacian_sphericalHarmonicPhys ℓ m hθ φ⟩
  exact (contDiffAt_sphericalHarmonicPhys ℓ m hθ φ).of_le (by simp)

/-- Real-part spherical harmonic eigenvalue equation on `Geometry.Sphere.colatLaplacian`:
$\Delta_{S^2} X_\ell^m(\phi, \theta) = -\ell(\ell + 1) X_\ell^m(\phi, \theta)$ for
$\theta \in (0, \pi)$. -/
theorem colatLaplacian_sphericalHarmonicRe (ℓ : ℕ) (m : ℤ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) (φ : ℝ) :
    Geometry.Sphere.colatLaplacian
        (fun θ' φ' ↦ SphericalHarmonic.sphericalHarmonicRe ℓ m φ' θ') θ φ =
      -((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * SphericalHarmonic.sphericalHarmonicRe ℓ m φ θ := by
  have hsmooth : ContDiffAt ℝ 2 (Function.uncurry (sphericalHarmonicPhys ℓ m)) (θ, φ) :=
    (contDiffAt_sphericalHarmonicPhys ℓ m hθ φ).of_le (by simp)
  have h := angularLaplacian_sphericalHarmonicPhys ℓ m hθ φ
  rw [angularLaplacian_eq_ofReal_colatLaplacian hsmooth] at h
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im, neg_mul] at hre
  have hfn : (fun θ' φ' ↦ (sphericalHarmonicPhys ℓ m θ' φ').re) =
      fun θ' φ' ↦ SphericalHarmonic.sphericalHarmonicRe ℓ m φ' θ' := rfl
  rw [hfn] at hre
  simpa [SphericalHarmonic.sphericalHarmonicRe_def, sphericalHarmonicPhys_apply] using hre

/-- Imaginary-part spherical harmonic eigenvalue equation on `Geometry.Sphere.colatLaplacian`:
$\Delta_{S^2} Z_\ell^m(\phi, \theta) = -\ell(\ell + 1) Z_\ell^m(\phi, \theta)$ for
$\theta \in (0, \pi)$. -/
theorem colatLaplacian_sphericalHarmonicIm (ℓ : ℕ) (m : ℤ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) (φ : ℝ) :
    Geometry.Sphere.colatLaplacian
        (fun θ' φ' ↦ SphericalHarmonic.sphericalHarmonicIm ℓ m φ' θ') θ φ =
      -((ℓ : ℝ) * ((ℓ : ℝ) + 1)) * SphericalHarmonic.sphericalHarmonicIm ℓ m φ θ := by
  have hsmooth : ContDiffAt ℝ 2 (Function.uncurry (sphericalHarmonicPhys ℓ m)) (θ, φ) :=
    (contDiffAt_sphericalHarmonicPhys ℓ m hθ φ).of_le (by simp)
  have h := angularLaplacian_sphericalHarmonicPhys ℓ m hθ φ
  rw [angularLaplacian_eq_ofReal_colatLaplacian hsmooth] at h
  have him := congrArg Complex.im h
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.ofReal_re,
    mul_zero, Complex.I_im, one_mul, zero_add, Complex.neg_im, Complex.natCast_im,
    Complex.one_im, Complex.mul_re, Complex.natCast_re, neg_mul] at him
  have hfn : (fun θ' φ' ↦ (sphericalHarmonicPhys ℓ m θ' φ').im) =
      fun θ' φ' ↦ SphericalHarmonic.sphericalHarmonicIm ℓ m φ' θ' := rfl
  rw [hfn] at him
  simpa [SphericalHarmonic.sphericalHarmonicIm_def, sphericalHarmonicPhys_apply] using him

end SphericalHarmonics

/-! ### 2. Parity Transformation and Non-Vanishing Witnesses -/

section Parity

/-- Angular parity involution $(\theta, \phi) \mapsto (\pi - \theta, \phi + \pi)$ on $S^2$
(Section 2, L173--175). -/
def parityAngles (θ φ : ℝ) : ℝ × ℝ := (Real.pi - θ, φ + Real.pi)

theorem parityAngles_def : parityAngles = fun θ φ ↦ (Real.pi - θ, φ + Real.pi) := rfl

@[simp, grind =]
theorem parityAngles_apply (θ φ : ℝ) : parityAngles θ φ = (Real.pi - θ, φ + Real.pi) := rfl

theorem parityAngles_sin_fst (θ φ : ℝ) : Real.sin (parityAngles θ φ).1 = Real.sin θ := by
  simp [Real.sin_pi_sub]

theorem parityAngles_cos_fst (θ φ : ℝ) : Real.cos (parityAngles θ φ).1 = -Real.cos θ := by
  simp [Real.cos_pi_sub]

theorem parityAngles_involutive_sin (θ φ : ℝ) :
    Real.sin (parityAngles (parityAngles θ φ).1 (parityAngles θ φ).2).2 = Real.sin φ := by
  simp only [parityAngles_apply, add_assoc, ← two_mul, Real.sin_add_two_pi]

theorem parityAngles_involutive_cos (θ φ : ℝ) :
    Real.cos (parityAngles (parityAngles θ φ).1 (parityAngles θ φ).2).2 = Real.cos φ := by
  simp only [parityAngles_apply, add_assoc, ← two_mul, Real.cos_add_two_pi]

theorem parityAngles_mem_Ioo_iff {θ : ℝ} :
    Real.pi - θ ∈ Set.Ioo (0 : ℝ) Real.pi ↔ θ ∈ Set.Ioo (0 : ℝ) Real.pi := by
  constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩

/-- **Spherical harmonic parity theorem**:
$Y^{\ell m}(\pi - \theta, \phi + \pi) = (-1)^\ell Y^{\ell m}(\theta, \phi)$ for all
$\ell \in \mathbb{N}$, $m \in \mathbb{Z}$, and $(\theta, \phi) \in \mathbb{R}^2$. -/
theorem sphericalHarmonicPhys_parity (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) :
    sphericalHarmonicPhys ℓ m (Real.pi - θ) (φ + Real.pi) =
      (-1 : ℂ) ^ ℓ * sphericalHarmonicPhys ℓ m θ φ := by
  rw [sphericalHarmonicPhys_apply, SphericalHarmonic.sphericalHarmonic_def,
    sphericalHarmonicPhys_apply, SphericalHarmonic.sphericalHarmonic_def,
    Real.cos_pi_sub, Real.assocLegendre_neg]
  have hexp :
      Complex.exp (Complex.I * (m : ℂ) * ((φ + Real.pi : ℝ) : ℂ)) =
        (-1 : ℂ) ^ m * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add,
      show Complex.I * (m : ℂ) * (Real.pi : ℂ) = (m : ℂ) * ((Real.pi : ℂ) * Complex.I) by ring,
      Complex.exp_int_mul, Complex.exp_pi_mul_I, mul_comm]
  have hsign : (-1 : ℂ) ^ m.natAbs * (-1 : ℂ) ^ m = 1 := by
    rcases le_or_gt 0 m with hm | hm
    · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
      simp only [Int.natAbs_natCast, zpow_natCast, ← mul_pow]; norm_num
    · obtain ⟨k, rfl⟩ : ∃ k : ℕ, m = -(k : ℤ) := ⟨(-m).toNat, by omega⟩
      simp only [Int.natAbs_neg, Int.natAbs_natCast, zpow_neg, zpow_natCast]
      exact mul_inv_cancel₀ (pow_ne_zero k (by norm_num))
  rw [hexp]
  push_cast
  rw [pow_add]
  linear_combination
    (SphericalHarmonic.normFactor ℓ m : ℂ) * (Real.assocLegendre ℓ m (Real.cos θ) : ℂ) *
      Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) * ((-1 : ℂ) ^ ℓ * hsign)

theorem sphericalHarmonicPhys_parityAngles (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) :
    sphericalHarmonicPhys ℓ m (parityAngles θ φ).1 (parityAngles θ φ).2 =
      (-1 : ℂ) ^ ℓ * sphericalHarmonicPhys ℓ m θ φ :=
  sphericalHarmonicPhys_parity ℓ m θ φ

theorem sphericalHarmonicPhys_parityAngles_involutive (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) :
    sphericalHarmonicPhys ℓ m (parityAngles (parityAngles θ φ).1 (parityAngles θ φ).2).1
        (parityAngles (parityAngles θ φ).1 (parityAngles θ φ).2).2 =
      sphericalHarmonicPhys ℓ m θ φ := by
  rw [sphericalHarmonicPhys_parityAngles, sphericalHarmonicPhys_parityAngles, ← mul_assoc,
    ← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Parity transformation of the azimuthal derivative $\partial_\phi Y^{\ell m}$:
$\partial_\phi Y^{\ell m}(\pi - \theta, \phi + \pi) =
(-1)^\ell \partial_\phi Y^{\ell m}(\theta, \phi)$. -/
theorem deriv_sphericalHarmonicPhys_parity_phi (ℓ : ℕ) (m : ℤ) (θ φ : ℝ) :
    deriv (fun φ' ↦ sphericalHarmonicPhys ℓ m (Real.pi - θ) φ') (φ + Real.pi) =
      (-1 : ℂ) ^ ℓ * deriv (fun φ' ↦ sphericalHarmonicPhys ℓ m θ φ') φ := by
  rw [deriv_sphericalHarmonicPhys_phi, deriv_sphericalHarmonicPhys_phi,
    sphericalHarmonicPhys_parity]
  ring

/-- Parity transformation of the colatitude derivative $\partial_\theta Y^{\ell m}$ on $(0, \pi)$:
$\partial_\theta Y^{\ell m}(\pi - \theta, \phi + \pi) =
-(-1)^\ell \partial_\theta Y^{\ell m}(\theta, \phi)$. -/
theorem deriv_sphericalHarmonicPhys_parity_theta (ℓ : ℕ) (m : ℤ) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) (φ : ℝ) :
    deriv (fun θ' ↦ sphericalHarmonicPhys ℓ m θ' (φ + Real.pi)) (Real.pi - θ) =
      -((-1 : ℂ) ^ ℓ * deriv (fun θ' ↦ sphericalHarmonicPhys ℓ m θ' φ) θ) := by
  have hpi : Real.pi - θ ∈ Set.Ioo (0 : ℝ) Real.pi := parityAngles_mem_Ioo_iff.mpr hθ
  have hdiff1 : DifferentiableAt ℝ (fun θ' ↦ sphericalHarmonicPhys ℓ m θ' (φ + Real.pi))
      (Real.pi - θ) :=
    ((contDiffAt_sphericalHarmonicPhys ℓ m hpi (φ + Real.pi)).comp (Real.pi - θ)
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hdiff2 : DifferentiableAt ℝ (fun θ' ↦ sphericalHarmonicPhys ℓ m θ' φ) θ :=
    ((contDiffAt_sphericalHarmonicPhys ℓ m hθ φ).comp θ
      (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by simp)
  have hsub : HasDerivAt (fun t : ℝ ↦ Real.pi - t) (-1 : ℝ) θ :=
    ((hasDerivAt_id θ).const_sub Real.pi).congr_deriv (by ring)
  have hL : HasDerivAt (fun t ↦ sphericalHarmonicPhys ℓ m (Real.pi - t) (φ + Real.pi))
      (-(deriv (fun θ' ↦ sphericalHarmonicPhys ℓ m θ' (φ + Real.pi)) (Real.pi - θ))) θ := by
    have hcomp : HasDerivAt
        ((fun θ' ↦ sphericalHarmonicPhys ℓ m θ' (φ + Real.pi)) ∘ (fun t ↦ Real.pi - t))
        ((-1 : ℝ) • deriv (fun θ' ↦ sphericalHarmonicPhys ℓ m θ' (φ + Real.pi)) (Real.pi - θ))
        θ :=
      hdiff1.hasDerivAt.scomp θ hsub
    exact hcomp.congr_deriv (by simp)
  have hR : HasDerivAt (fun t ↦ (-1 : ℂ) ^ ℓ * sphericalHarmonicPhys ℓ m t φ)
      ((-1 : ℂ) ^ ℓ * deriv (fun θ' ↦ sphericalHarmonicPhys ℓ m θ' φ) θ) θ :=
    hdiff2.hasDerivAt.const_mul ((-1 : ℂ) ^ ℓ)
  have heq_fun : (fun t ↦ sphericalHarmonicPhys ℓ m (Real.pi - t) (φ + Real.pi)) =
      fun t ↦ (-1 : ℂ) ^ ℓ * sphericalHarmonicPhys ℓ m t φ := by
    ext t; exact sphericalHarmonicPhys_parity ℓ m t φ
  rw [heq_fun] at hL
  have huniq := hL.unique hR
  linear_combination -huniq

/-- Non-vanishing witness at the north pole: $Y^{1,0}(0, 0) = \sqrt{3/(4\pi)} \neq 0$. -/
theorem sphericalHarmonicPhys_one_zero_zero_ne_zero :
    sphericalHarmonicPhys 1 0 0 0 ≠ 0 := by
  rw [sphericalHarmonicPhys_apply, SphericalHarmonic.sphericalHarmonic_zero_right]
  simp only [Nat.cast_one, Real.cos_zero, Polynomial.legendre_one, Polynomial.eval_X, mul_one,
    ne_eq, Complex.ofReal_eq_zero]
  exact (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Non-vanishing equator witness: $Y^{1,1}(\pi/2, 0) \neq 0$. -/
theorem sphericalHarmonicPhys_one_one_ne_zero :
    sphericalHarmonicPhys 1 1 (Real.pi / 2) 0 ≠ 0 := by
  rw [sphericalHarmonicPhys_apply, SphericalHarmonic.sphericalHarmonic_def,
    Real.assocLegendre_one_one_cos_pi_div_two]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, mul_neg,
    ne_eq, Complex.ofReal_eq_zero, neg_eq_zero]
  exact (SphericalHarmonic.normFactor_pos (n := 1) (m := 1) (by norm_num)).ne'

/-- Non-vacuity witness for `IsAngularHarmonicMode 1`: `sphericalHarmonicPhys 1 1` is an eigenmode
of $\Delta_{S^2}$ with eigenvalue $-2$ that does not vanish at $(\pi/2, 0)$. -/
theorem exists_nontrivial_angularHarmonicMode_one :
    ∃ Y : ℝ → ℝ → ℂ, IsAngularHarmonicMode 1 Y ∧ Y (Real.pi / 2) 0 ≠ 0 :=
  ⟨sphericalHarmonicPhys 1 1, isAngularHarmonicMode_sphericalHarmonicPhys 1 1,
    sphericalHarmonicPhys_one_one_ne_zero⟩

end Parity

/-! ### 3. Axial and Polar Four-Potential Ansätze and Parity Pullback -/

section SectorPotentials

/-- **Axial (odd-parity) electromagnetic four-potential ansatz** (Eq. (2.6)):
$A_t = 0$, $A_r = 0$, $A_\theta = \frac{\psi(r, t)}{\sin\theta} \partial_\phi Y(\theta, \phi)$,
$A_\phi = -\psi(r, t)\sin\theta\,\partial_\theta Y(\theta, \phi)$,
on coordinates $x = (t, r, \theta, \phi) : \mathrm{Fin}\ 4 \to \mathbb{R}$. -/
def axialPotential (ψ : ℝ → ℝ → ℂ) (Y : ℝ → ℝ → ℂ) (x : Fin 4 → ℝ) : Fin 4 → ℂ :=
  ![0, 0,
    (ψ (x 1) (x 0) / (Real.sin (x 2) : ℂ)) * deriv (fun φ' ↦ Y (x 2) φ') (x 3),
    -ψ (x 1) (x 0) * (Real.sin (x 2) : ℂ) * deriv (fun θ' ↦ Y θ' (x 3)) (x 2)]

theorem axialPotential_def (ψ : ℝ → ℝ → ℂ) (Y : ℝ → ℝ → ℂ) (x : Fin 4 → ℝ) :
    axialPotential ψ Y x =
      ![0, 0,
        (ψ (x 1) (x 0) / (Real.sin (x 2) : ℂ)) * deriv (fun φ' ↦ Y (x 2) φ') (x 3),
        -ψ (x 1) (x 0) * (Real.sin (x 2) : ℂ) * deriv (fun θ' ↦ Y θ' (x 3)) (x 2)] := rfl

@[simp, grind =]
theorem axialPotential_zero (ψ : ℝ → ℝ → ℂ) (Y : ℝ → ℝ → ℂ) (x : Fin 4 → ℝ) :
    axialPotential ψ Y x 0 = 0 := rfl

@[simp, grind =]
theorem axialPotential_one (ψ : ℝ → ℝ → ℂ) (Y : ℝ → ℝ → ℂ) (x : Fin 4 → ℝ) :
    axialPotential ψ Y x 1 = 0 := rfl

@[simp, grind =]
theorem axialPotential_two (ψ : ℝ → ℝ → ℂ) (Y : ℝ → ℝ → ℂ) (x : Fin 4 → ℝ) :
    axialPotential ψ Y x 2 =
      (ψ (x 1) (x 0) / (Real.sin (x 2) : ℂ)) * deriv (fun φ' ↦ Y (x 2) φ') (x 3) := rfl

@[simp, grind =]
theorem axialPotential_three (ψ : ℝ → ℝ → ℂ) (Y : ℝ → ℝ → ℂ) (x : Fin 4 → ℝ) :
    axialPotential ψ Y x 3 =
      -ψ (x 1) (x 0) * (Real.sin (x 2) : ℂ) * deriv (fun θ' ↦ Y θ' (x 3)) (x 2) := rfl

/-- **Polar (even-parity) electromagnetic four-potential ansatz** (Eq. (2.7)):
$A_t = Q_1(r, t) Y(\theta, \phi)$, $A_r = Q_2(r, t) Y(\theta, \phi)$,
$A_\theta = K(r, t)\,\partial_\theta Y(\theta, \phi)$,
$A_\phi = K(r, t)\,\partial_\phi Y(\theta, \phi)$,
on coordinates $x = (t, r, \theta, \phi) : \mathrm{Fin}\ 4 \to \mathbb{R}$. -/
def polarPotential (Q₁ Q₂ K : ℝ → ℝ → ℂ) (Y : ℝ → ℝ → ℂ) (x : Fin 4 → ℝ) : Fin 4 → ℂ :=
  ![Q₁ (x 1) (x 0) * Y (x 2) (x 3),
    Q₂ (x 1) (x 0) * Y (x 2) (x 3),
    K (x 1) (x 0) * deriv (fun θ' ↦ Y θ' (x 3)) (x 2),
    K (x 1) (x 0) * deriv (fun φ' ↦ Y (x 2) φ') (x 3)]

theorem polarPotential_def (Q₁ Q₂ K : ℝ → ℝ → ℂ) (Y : ℝ → ℝ → ℂ) (x : Fin 4 → ℝ) :
    polarPotential Q₁ Q₂ K Y x =
      ![Q₁ (x 1) (x 0) * Y (x 2) (x 3),
        Q₂ (x 1) (x 0) * Y (x 2) (x 3),
        K (x 1) (x 0) * deriv (fun θ' ↦ Y θ' (x 3)) (x 2),
        K (x 1) (x 0) * deriv (fun φ' ↦ Y (x 2) φ') (x 3)] := rfl

@[simp, grind =]
theorem polarPotential_zero (Q₁ Q₂ K : ℝ → ℝ → ℂ) (Y : ℝ → ℝ → ℂ) (x : Fin 4 → ℝ) :
    polarPotential Q₁ Q₂ K Y x 0 = Q₁ (x 1) (x 0) * Y (x 2) (x 3) := rfl

@[simp, grind =]
theorem polarPotential_one (Q₁ Q₂ K : ℝ → ℝ → ℂ) (Y : ℝ → ℝ → ℂ) (x : Fin 4 → ℝ) :
    polarPotential Q₁ Q₂ K Y x 1 = Q₂ (x 1) (x 0) * Y (x 2) (x 3) := rfl

@[simp, grind =]
theorem polarPotential_two (Q₁ Q₂ K : ℝ → ℝ → ℂ) (Y : ℝ → ℝ → ℂ) (x : Fin 4 → ℝ) :
    polarPotential Q₁ Q₂ K Y x 2 = K (x 1) (x 0) * deriv (fun θ' ↦ Y θ' (x 3)) (x 2) := rfl

@[simp, grind =]
theorem polarPotential_three (Q₁ Q₂ K : ℝ → ℝ → ℂ) (Y : ℝ → ℝ → ℂ) (x : Fin 4 → ℝ) :
    polarPotential Q₁ Q₂ K Y x 3 = K (x 1) (x 0) * deriv (fun φ' ↦ Y (x 2) φ') (x 3) := rfl

/-- Spacetime parity diffeomorphism $P(t, r, \theta, \phi) = (t, r, \pi - \theta, \phi + \pi)$. -/
def parityCoord (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![x 0, x 1, Real.pi - x 2, x 3 + Real.pi]

theorem parityCoord_def (x : Fin 4 → ℝ) :
    parityCoord x = ![x 0, x 1, Real.pi - x 2, x 3 + Real.pi] := rfl

@[simp, grind =]
theorem parityCoord_zero (x : Fin 4 → ℝ) : parityCoord x 0 = x 0 := rfl

@[simp, grind =]
theorem parityCoord_one (x : Fin 4 → ℝ) : parityCoord x 1 = x 1 := rfl

@[simp, grind =]
theorem parityCoord_two (x : Fin 4 → ℝ) : parityCoord x 2 = Real.pi - x 2 := rfl

@[simp, grind =]
theorem parityCoord_three (x : Fin 4 → ℝ) : parityCoord x 3 = x 3 + Real.pi := rfl

/-- Covector pullback $(P^* A)_\mu(x)$ under
$P(t, r, \theta, \phi) = (t, r, \pi - \theta, \phi + \pi)$, reflecting the $\theta$-covector
component via $d(\pi - \theta) = -d\theta$:
$(P^* A)(x) = (A_t(Px), A_r(Px), -A_\theta(Px), A_\phi(Px))$. -/
def parityPullbackCovector (A : (Fin 4 → ℝ) → Fin 4 → ℂ) (x : Fin 4 → ℝ) : Fin 4 → ℂ :=
  ![A (parityCoord x) 0, A (parityCoord x) 1, -A (parityCoord x) 2, A (parityCoord x) 3]

theorem parityPullbackCovector_def (A : (Fin 4 → ℝ) → Fin 4 → ℂ) (x : Fin 4 → ℝ) :
    parityPullbackCovector A x =
      ![A (parityCoord x) 0, A (parityCoord x) 1, -A (parityCoord x) 2,
        A (parityCoord x) 3] := rfl

@[simp, grind =]
theorem parityPullbackCovector_zero (A : (Fin 4 → ℝ) → Fin 4 → ℂ) (x : Fin 4 → ℝ) :
    parityPullbackCovector A x 0 = A (parityCoord x) 0 := rfl

@[simp, grind =]
theorem parityPullbackCovector_one (A : (Fin 4 → ℝ) → Fin 4 → ℂ) (x : Fin 4 → ℝ) :
    parityPullbackCovector A x 1 = A (parityCoord x) 1 := rfl

@[simp, grind =]
theorem parityPullbackCovector_two (A : (Fin 4 → ℝ) → Fin 4 → ℂ) (x : Fin 4 → ℝ) :
    parityPullbackCovector A x 2 = -A (parityCoord x) 2 := rfl

@[simp, grind =]
theorem parityPullbackCovector_three (A : (Fin 4 → ℝ) → Fin 4 → ℂ) (x : Fin 4 → ℝ) :
    parityPullbackCovector A x 3 = A (parityCoord x) 3 := rfl

/-- **Even parity of polar components** (Eq. (2.7)): $A_t, A_r, -A_\theta, A_\phi$ at
$P(x) = (t, r, \pi - \theta, \phi + \pi)$ each equal $(-1)^\ell$ times the unreflected
component. -/
theorem polarPotential_parity_zero (Q₁ Q₂ K : ℝ → ℝ → ℂ) (ℓ : ℕ) (m : ℤ) (x : Fin 4 → ℝ) :
    polarPotential Q₁ Q₂ K (sphericalHarmonicPhys ℓ m) (parityCoord x) 0 =
      (-1 : ℂ) ^ ℓ * polarPotential Q₁ Q₂ K (sphericalHarmonicPhys ℓ m) x 0 := by
  rw [polarPotential_zero, parityCoord_zero, parityCoord_one, parityCoord_two, parityCoord_three,
    sphericalHarmonicPhys_parity, polarPotential_zero]
  ring

theorem polarPotential_parity_one (Q₁ Q₂ K : ℝ → ℝ → ℂ) (ℓ : ℕ) (m : ℤ) (x : Fin 4 → ℝ) :
    polarPotential Q₁ Q₂ K (sphericalHarmonicPhys ℓ m) (parityCoord x) 1 =
      (-1 : ℂ) ^ ℓ * polarPotential Q₁ Q₂ K (sphericalHarmonicPhys ℓ m) x 1 := by
  rw [polarPotential_one, parityCoord_zero, parityCoord_one, parityCoord_two, parityCoord_three,
    sphericalHarmonicPhys_parity, polarPotential_one]
  ring

theorem polarPotential_parity_two (Q₁ Q₂ K : ℝ → ℝ → ℂ) (ℓ : ℕ) (m : ℤ) {x : Fin 4 → ℝ}
    (hx : x 2 ∈ Set.Ioo (0 : ℝ) Real.pi) :
    -polarPotential Q₁ Q₂ K (sphericalHarmonicPhys ℓ m) (parityCoord x) 2 =
      (-1 : ℂ) ^ ℓ * polarPotential Q₁ Q₂ K (sphericalHarmonicPhys ℓ m) x 2 := by
  rw [polarPotential_two, parityCoord_zero, parityCoord_one, parityCoord_two, parityCoord_three,
    deriv_sphericalHarmonicPhys_parity_theta ℓ m hx (x 3), polarPotential_two]
  ring

theorem polarPotential_parity_three (Q₁ Q₂ K : ℝ → ℝ → ℂ) (ℓ : ℕ) (m : ℤ) (x : Fin 4 → ℝ) :
    polarPotential Q₁ Q₂ K (sphericalHarmonicPhys ℓ m) (parityCoord x) 3 =
      (-1 : ℂ) ^ ℓ * polarPotential Q₁ Q₂ K (sphericalHarmonicPhys ℓ m) x 3 := by
  rw [polarPotential_three, parityCoord_zero, parityCoord_one, parityCoord_two, parityCoord_three,
    deriv_sphericalHarmonicPhys_parity_phi, polarPotential_three]
  ring

/-- **Even parity of the polar four-potential** (Eq. (2.7)): under parity pullback
$P^*(t, r, \theta, \phi) = (t, r, \pi - \theta, \phi + \pi)$, $d\theta \mapsto -d\theta$,
$d\phi \mapsto d\phi$, every component of `polarPotential` scales by $(-1)^\ell$. -/
theorem polarPotential_parityPullback (Q₁ Q₂ K : ℝ → ℝ → ℂ) (ℓ : ℕ) (m : ℤ)
    {x : Fin 4 → ℝ} (hx : x 2 ∈ Set.Ioo (0 : ℝ) Real.pi) :
    parityPullbackCovector (polarPotential Q₁ Q₂ K (sphericalHarmonicPhys ℓ m)) x =
      (-1 : ℂ) ^ ℓ • polarPotential Q₁ Q₂ K (sphericalHarmonicPhys ℓ m) x := by
  ext μ
  fin_cases μ
  · exact polarPotential_parity_zero Q₁ Q₂ K ℓ m x
  · exact polarPotential_parity_one Q₁ Q₂ K ℓ m x
  · exact polarPotential_parity_two Q₁ Q₂ K ℓ m hx
  · exact polarPotential_parity_three Q₁ Q₂ K ℓ m x

/-- **Odd parity of axial components** (Eq. (2.6)): $-A_\theta$ and $A_\phi$ at
$P(x) = (t, r, \pi - \theta, \phi + \pi)$ each equal $(-1)^{\ell + 1}$ times the unreflected
component, while $A_t = A_r = 0$. -/
theorem axialPotential_parity_two (ψ : ℝ → ℝ → ℂ) (ℓ : ℕ) (m : ℤ) (x : Fin 4 → ℝ) :
    -axialPotential ψ (sphericalHarmonicPhys ℓ m) (parityCoord x) 2 =
      (-1 : ℂ) ^ (ℓ + 1) * axialPotential ψ (sphericalHarmonicPhys ℓ m) x 2 := by
  rw [axialPotential_two, parityCoord_zero, parityCoord_one, parityCoord_two, parityCoord_three,
    Real.sin_pi_sub, deriv_sphericalHarmonicPhys_parity_phi, axialPotential_two, pow_succ]
  ring

theorem axialPotential_parity_three (ψ : ℝ → ℝ → ℂ) (ℓ : ℕ) (m : ℤ) {x : Fin 4 → ℝ}
    (hx : x 2 ∈ Set.Ioo (0 : ℝ) Real.pi) :
    axialPotential ψ (sphericalHarmonicPhys ℓ m) (parityCoord x) 3 =
      (-1 : ℂ) ^ (ℓ + 1) * axialPotential ψ (sphericalHarmonicPhys ℓ m) x 3 := by
  rw [axialPotential_three, parityCoord_zero, parityCoord_one, parityCoord_two, parityCoord_three,
    Real.sin_pi_sub, deriv_sphericalHarmonicPhys_parity_theta ℓ m hx (x 3),
    axialPotential_three, pow_succ]
  ring

/-- **Odd parity of the axial four-potential** (Eq. (2.6)): under parity pullback
$P^*(t, r, \theta, \phi) = (t, r, \pi - \theta, \phi + \pi)$, $d\theta \mapsto -d\theta$,
$d\phi \mapsto d\phi$, every component of `axialPotential` scales by $(-1)^{\ell + 1}$. -/
theorem axialPotential_parityPullback (ψ : ℝ → ℝ → ℂ) (ℓ : ℕ) (m : ℤ)
    {x : Fin 4 → ℝ} (hx : x 2 ∈ Set.Ioo (0 : ℝ) Real.pi) :
    parityPullbackCovector (axialPotential ψ (sphericalHarmonicPhys ℓ m)) x =
      (-1 : ℂ) ^ (ℓ + 1) • axialPotential ψ (sphericalHarmonicPhys ℓ m) x := by
  ext μ
  fin_cases μ
  · simp
  · simp
  · exact axialPotential_parity_two ψ ℓ m x
  · exact axialPotential_parity_three ψ ℓ m hx

/-- Parity-separation witness at `ℓ = 1`, `m = 1`, and `x = (0, 1, π/2, 0)`: the polar ansatz is
nonzero with parity eigenvalue `-1`, while the axial ansatz is nonzero with parity eigenvalue
`+1`. -/
theorem axial_vs_polar_parity_separation :
    let x : Fin 4 → ℝ := ![0, 1, Real.pi / 2, 0]
    let A_ax := axialPotential (fun _ _ ↦ 1) (sphericalHarmonicPhys 1 1)
    let A_pol := polarPotential (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0)
      (sphericalHarmonicPhys 1 1)
    A_ax x 2 ≠ 0 ∧ A_pol x 0 ≠ 0 ∧
      parityPullbackCovector A_ax x = (1 : ℂ) • A_ax x ∧
      parityPullbackCovector A_pol x = (-1 : ℂ) • A_pol x := by
  intro x A_ax A_pol
  have hx2 : x 2 = Real.pi / 2 := rfl
  have hx3 : x 3 = 0 := rfl
  have hx : x 2 ∈ Set.Ioo (0 : ℝ) Real.pi := by
    rw [hx2]; exact ⟨by positivity, by linarith [Real.pi_pos]⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [A_ax]
    rw [axialPotential_two, hx2, hx3, Real.sin_pi_div_two, Complex.ofReal_one, div_one, one_mul,
      deriv_sphericalHarmonicPhys_phi]
    simp only [Int.cast_one, mul_one]
    exact mul_ne_zero Complex.I_ne_zero sphericalHarmonicPhys_one_one_ne_zero
  · dsimp only [A_pol]
    rw [polarPotential_zero, hx2, hx3, one_mul]
    exact sphericalHarmonicPhys_one_one_ne_zero
  · simpa [A_ax] using axialPotential_parityPullback (fun _ _ ↦ 1) 1 1 hx
  · simpa [A_pol] using polarPotential_parityPullback
      (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 0) 1 1 hx

end SectorPotentials

end Papers.arxiv_2604_07371
