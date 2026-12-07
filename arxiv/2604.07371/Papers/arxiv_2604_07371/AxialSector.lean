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

public import Papers.arxiv_2604_07371.HarmonicsAndParity
public import Papers.arxiv_2604_07371.Spacetime
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Axial Electromagnetic Perturbation Sector and Master Wave Equation

Formalizes Subsection 2.1 (Eqs. (2.8)--(2.10)) of Guvendi, Mustafa, Gurtas Dogan, and
Hassanabadi (`arXiv:2604.07371v2`), together with the coordinate partial-derivative calculus
shared with the polar sector:

* **Coordinate partial-derivative calculus**: separation of `(r, t)` and `(θ, φ)` derivatives for
  `partialCoord`, neighborhood congruences on `staticSphericalSet`, and the angular spherical
  harmonic divergence identity `angular_div_of_rt_mul_gradY`.
* **Axial Maxwell equations (Eq. 2.8)**: `maxwellDensityDiv_zero_of_temporal_radial_zero`,
  `maxwellDensityDiv_one_of_temporal_radial_zero`,
  `maxwellDensityDiv_two_of_temporal_radial_zero`,
  `maxwellDensityDiv_three_of_temporal_radial_zero`, and `maxwellDensityDiv_axial_components`.
* **Axial master PDE & radial ODE (Eqs. 2.9--2.10)**: `axialMasterPDE`,
  `maxwellDensityDiv_axialPotential_zero`, `maxwellDensityDiv_axialPotential_one`,
  `maxwellDensityDiv_axialPotential_two`, `maxwellDensityDiv_axialPotential_three`,
  `axialPotential_satisfiesMaxwellEquations`, `axialPotential_satisfiesMaxwellEquations_iff`,
  `axialRadialODE`, `axialMasterPDE_harmonic_iff`, and `lapse_mul_axialRadialODE_eq`.

## Main declarations

* `partialCoord_rt`, `partialCoord_ang`, `partialCoord_sep`, `partialCoord_mul_of_zero`,
  `partialCoord_factor_coord`, `partialCoord_ang_nhds`, `staticSphericalSet_mem_nhds`,
  `static_ofReal_ne`, `angular_div_of_rt_mul_gradY`, `contravariant_diag_zero`.
* `maxwellDensityDiv_zero_of_temporal_radial_zero`,
  `maxwellDensityDiv_one_of_temporal_radial_zero`,
  `maxwellDensityDiv_two_of_temporal_radial_zero`,
  `maxwellDensityDiv_three_of_temporal_radial_zero`, `maxwellDensityDiv_axial_components`.
* `axialMasterPDE`, `maxwellDensityDiv_axialPotential_zero`,
  `maxwellDensityDiv_axialPotential_one`, `maxwellDensityDiv_axialPotential_two`,
  `maxwellDensityDiv_axialPotential_three`, `axialPotential_satisfiesMaxwellEquations`,
  `axialPotential_satisfiesMaxwellEquations_iff`, `axialRadialODE`,
  `axialMasterPDE_harmonic_iff`, `lapse_mul_axialRadialODE_eq`.

## Source correspondence

Corresponds to `main.tex` Subsection 2.1: Eqs. (2.8)--(2.10)
(L198--254) of `arXiv:2604.07371v2`.

## Formalization Notes

* Eq. (2.8), $\nu = \theta$ (L215): source prints $\partial_r f(r)\,\partial_r A_\phi$; covariant
  divergence gives $\partial_r(f(r)\,\partial_r A_\theta)$.
* Eq. (2.9) (L236): source omits $f(r)^{-1}$ on $-\partial_t^2\psi$; Eqs. (2.8) and (2.10)
  require $-f(r)^{-1}\partial_t^2\psi + \partial_r(f(r)\,\partial_r\psi) -
  \frac{\ell(\ell+1)}{r^2}\psi = 0$.
-/

public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2604_07371

/-! ### 1. Coordinate Partial-Derivative and Smoothness Calculus -/

section CoordinateCalculus

private lemma cd_proj {n : WithTop ℕ∞} (i : Fin 4) (x : Fin 4 → ℝ) :
    ContDiffAt ℝ n (fun y : Fin 4 → ℝ ↦ y i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).contDiff.contDiffAt

private lemma diff_proj (i : Fin 4) (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y i) x :=
  (cd_proj (n := 1) i x).differentiableAt one_ne_zero

private lemma continuousAt_rt (x : Fin 4 → ℝ) : ContinuousAt (fun y : Fin 4 → ℝ ↦ (y 1, y 0)) x :=
  (continuous_apply 1).continuousAt.prodMk (continuous_apply 0).continuousAt

private lemma diff_ofReal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ (f y : ℂ)) x :=
  Complex.ofRealCLM.differentiableAt.comp x hf

private lemma cd_ang {n : WithTop ℕ∞} {Y : ℝ → ℝ → ℂ} {x : Fin 4 → ℝ}
    (hY : ContDiffAt ℝ n (Function.uncurry Y) (x 2, x 3)) :
    ContDiffAt ℝ n (fun y : Fin 4 → ℝ ↦ Y (y 2) (y 3)) x :=
  hY.comp x ((cd_proj 2 x).prodMk (cd_proj 3 x))

private lemma diff_rt {u : ℝ → ℝ → ℂ} {x : Fin 4 → ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x 1, x 0)) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ u (y 1) (y 0)) x := by
  have h := hu.comp x ((diff_proj 1 x).prodMk (diff_proj 0 x))
  exact h

private lemma diff_ang {Y : ℝ → ℝ → ℂ} {x : Fin 4 → ℝ}
    (hY : DifferentiableAt ℝ (Function.uncurry Y) (x 2, x 3)) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ Y (y 2) (y 3)) x := by
  have h := hY.comp x ((diff_proj 2 x).prodMk (diff_proj 3 x))
  exact h

private lemma diff_r_slice {u : ℝ → ℝ → ℂ} {r t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (r, t)) :
    DifferentiableAt ℝ (fun ρ ↦ u ρ t) r := by
  have h := hu.comp r ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const t))
  exact h

private lemma diff_t_slice {u : ℝ → ℝ → ℂ} {r t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (r, t)) :
    DifferentiableAt ℝ (fun s ↦ u r s) t := by
  have h := hu.comp t ((differentiableAt_const r).prodMk (differentiableAt_id (𝕜 := ℝ)))
  exact h

private lemma partialCoord_const_update {u : (Fin 4 → ℝ) → ℂ} {μ : Fin 4} {x : Fin 4 → ℝ}
    (hu : DifferentiableAt ℝ u x) (hc : ∀ s, u (Function.update x μ s) = u x) :
    partialCoord u μ x = 0 := by
  rw [partialCoord_eq_deriv hu,
    show (fun s ↦ u (Function.update x μ s)) = fun _ ↦ u x from funext hc, deriv_const']

private lemma partialCoord_deriv_update {u : (Fin 4 → ℝ) → ℂ} {μ : Fin 4} {x : Fin 4 → ℝ}
    {g : ℝ → ℂ} (hu : DifferentiableAt ℝ u x) (hg : ∀ s, u (Function.update x μ s) = g s) :
    partialCoord u μ x = deriv g (x μ) := by
  rw [partialCoord_eq_deriv hu, show (fun s ↦ u (Function.update x μ s)) = g from funext hg]

/-- Coordinate partial derivatives of a radial-temporal map `u (y 1) (y 0)`. -/
theorem partialCoord_rt {u : ℝ → ℝ → ℂ} {x : Fin 4 → ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x 1, x 0)) :
    partialCoord (fun y ↦ u (y 1) (y 0)) 0 x = deriv (fun s ↦ u (x 1) s) (x 0) ∧
    partialCoord (fun y ↦ u (y 1) (y 0)) 1 x = deriv (fun ρ ↦ u ρ (x 0)) (x 1) ∧
    partialCoord (fun y ↦ u (y 1) (y 0)) 2 x = 0 ∧
    partialCoord (fun y ↦ u (y 1) (y 0)) 3 x = 0 :=
  have hd := diff_rt hu
  ⟨partialCoord_deriv_update hd fun _ ↦ by simp, partialCoord_deriv_update hd fun _ ↦ by simp,
   partialCoord_const_update hd fun _ ↦ by simp, partialCoord_const_update hd fun _ ↦ by simp⟩

/-- Coordinate partial derivatives of an angular map `Y (y 2) (y 3)`. -/
theorem partialCoord_ang {Y : ℝ → ℝ → ℂ} {x : Fin 4 → ℝ}
    (hY : DifferentiableAt ℝ (Function.uncurry Y) (x 2, x 3)) :
    partialCoord (fun y ↦ Y (y 2) (y 3)) 0 x = 0 ∧
    partialCoord (fun y ↦ Y (y 2) (y 3)) 1 x = 0 ∧
    partialCoord (fun y ↦ Y (y 2) (y 3)) 2 x = deriv (fun θ' ↦ Y θ' (x 3)) (x 2) ∧
    partialCoord (fun y ↦ Y (y 2) (y 3)) 3 x = deriv (fun φ' ↦ Y (x 2) φ') (x 3) :=
  have hd := diff_ang hY
  ⟨partialCoord_const_update hd fun _ ↦ by simp, partialCoord_const_update hd fun _ ↦ by simp,
   partialCoord_deriv_update hd fun _ ↦ by simp, partialCoord_deriv_update hd fun _ ↦ by simp⟩

/-- Coordinate partial derivatives of a separated product `u (y 1) (y 0) * V (y 2) (y 3)`. -/
theorem partialCoord_sep {u V : ℝ → ℝ → ℂ} {x : Fin 4 → ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x 1, x 0))
    (hV : DifferentiableAt ℝ (Function.uncurry V) (x 2, x 3)) :
    partialCoord (fun y ↦ u (y 1) (y 0) * V (y 2) (y 3)) 0 x =
      deriv (fun s ↦ u (x 1) s) (x 0) * V (x 2) (x 3) ∧
    partialCoord (fun y ↦ u (y 1) (y 0) * V (y 2) (y 3)) 1 x =
      deriv (fun ρ ↦ u ρ (x 0)) (x 1) * V (x 2) (x 3) ∧
    partialCoord (fun y ↦ u (y 1) (y 0) * V (y 2) (y 3)) 2 x =
      u (x 1) (x 0) * deriv (fun θ' ↦ V θ' (x 3)) (x 2) ∧
    partialCoord (fun y ↦ u (y 1) (y 0) * V (y 2) (y 3)) 3 x =
      u (x 1) (x 0) * deriv (fun φ' ↦ V (x 2) φ') (x 3) := by
  have hrt := partialCoord_rt hu; have hang := partialCoord_ang hV
  have hm (μ : Fin 4) := partialCoord_mul (diff_rt hu) (diff_ang hV) (μ := μ)
  simp only [hm 0, hm 1, hm 2, hm 3, hrt.1, hrt.2.1, hrt.2.2.1, hrt.2.2.2,
    hang.1, hang.2.1, hang.2.2.1, hang.2.2.2, zero_mul, mul_zero, zero_add, add_zero, and_self]

/-- Product rule for `partialCoord` when the first factor has vanishing `μ`-derivative at `x`. -/
theorem partialCoord_mul_of_zero {u v : (Fin 4 → ℝ) → ℂ} {μ : Fin 4} {x : Fin 4 → ℝ}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) (hu0 : partialCoord u μ x = 0) :
    partialCoord (fun y ↦ u y * v y) μ x = u x * partialCoord v μ x := by
  rw [partialCoord_mul hu hv, hu0, zero_mul, zero_add]

/-- Factoring a single-coordinate factor `g (y k)` out of `partialCoord _ μ x` for `μ ≠ k`. -/
theorem partialCoord_factor_coord {k : Fin 4} {g : ℝ → ℂ} {v : (Fin 4 → ℝ) → ℂ}
    {μ : Fin 4} {x : Fin 4 → ℝ} (hμ : μ ≠ k) (hg : DifferentiableAt ℝ g (x k))
    (hv : DifferentiableAt ℝ v x) :
    partialCoord (fun y ↦ g (y k) * v y) μ x = g (x k) * partialCoord v μ x :=
  partialCoord_mul_of_zero (hg.comp x (diff_proj k x)) hv (partialCoord_const_update
    (hg.comp x (diff_proj k x)) fun _ ↦ by simp [Function.update_of_ne hμ.symm])

private lemma diff_coord_sin (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ (Real.sin (y 2) : ℂ)) x :=
  diff_ofReal (Real.differentiableAt_sin.comp x (diff_proj 2 x))

private lemma diff_prod_f {f : ℝ → ℝ} {r t : ℝ} (hf : DifferentiableAt ℝ f r) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (f p.1 : ℂ)) (r, t) :=
  diff_ofReal (hf.comp (r, t) differentiableAt_fst)

private lemma diff_prod_sin (θ φ : ℝ) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (Real.sin p.1 : ℂ)) (θ, φ) :=
  diff_ofReal (Real.differentiableAt_sin.comp (θ, φ) differentiableAt_fst)

/-- Differentiability of `partialCoord u μ` at `x` from `C^2` regularity of `u`. -/
theorem differentiableAt_partialCoord_of_contDiffAt {u : (Fin 4 → ℝ) → ℂ} {x : Fin 4 → ℝ}
    (hu : ContDiffAt ℝ 2 u x) (μ : Fin 4) : DifferentiableAt ℝ (partialCoord u μ) x := by
  rw [show partialCoord u μ = (ContinuousLinearMap.apply ℝ ℂ (Pi.single μ (1 : ℝ))) ∘
    fun y ↦ fderiv ℝ u y from funext fun y ↦ partialCoord_apply u μ y]
  exact ((ContinuousLinearMap.apply ℝ ℂ (Pi.single μ (1 : ℝ))).contDiff.contDiffAt.comp x
    (hu.fderiv_right (m := 1) le_rfl)).differentiableAt one_ne_zero

private lemma cd_deriv_rt_fst {n : ℕ} {u : ℝ → ℝ → ℂ} {r t : ℝ}
    (hu : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry u) (r, t)) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ deriv (fun ρ ↦ u ρ p.2) p.1) (r, t) :=
  ((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp (r, t)
    (hu.fderiv_right (m := (n : WithTop ℕ∞)) (by norm_cast))).congr_of_eventuallyEq <|
    (hu.eventually (by simp)).mono fun p hp ↦ by simpa [Function.comp_def] using
      ((hp.differentiableAt (by positivity)).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv

private lemma cd_deriv_rt_snd {n : ℕ} {u : ℝ → ℝ → ℂ} {r t : ℝ}
    (hu : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry u) (r, t)) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.1 s) p.2) (r, t) :=
  ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.comp (r, t)
    (hu.fderiv_right (m := (n : WithTop ℕ∞)) (by norm_cast))).congr_of_eventuallyEq <|
    (hu.eventually (by simp)).mono fun p hp ↦ by simpa [Function.comp_def] using
      ((hp.differentiableAt (by positivity)).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv

private lemma diff_rt_fst {u : ℝ → ℝ → ℂ} {r t : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (r, t)) :
    DifferentiableAt ℝ (Function.uncurry fun ρ s ↦ deriv (fun v ↦ u v s) ρ) (r, t) :=
  (cd_deriv_rt_fst (n := 1) hu).differentiableAt one_ne_zero

private lemma diff_rt_snd {u : ℝ → ℝ → ℂ} {r t : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (r, t)) :
    DifferentiableAt ℝ (Function.uncurry fun ρ s ↦ deriv (fun v ↦ u ρ v) s) (r, t) :=
  (cd_deriv_rt_snd (n := 1) hu).differentiableAt one_ne_zero

private lemma diff_deriv_rt {u : ℝ → ℝ → ℂ} {a b : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (a, b)) :
    DifferentiableAt ℝ (fun ρ ↦ deriv (fun s ↦ u s b) ρ) a ∧
    DifferentiableAt ℝ (fun s ↦ deriv (fun v ↦ u a v) s) b ∧
    DifferentiableAt ℝ (fun s ↦ deriv (fun ρ ↦ u ρ s) a) b ∧
    DifferentiableAt ℝ (fun ρ ↦ deriv (fun s ↦ u ρ s) b) a :=
  ⟨diff_r_slice (u := fun ρ s ↦ deriv (fun v ↦ u v s) ρ) (diff_rt_fst hu),
   diff_t_slice (u := fun ρ s ↦ deriv (fun v ↦ u ρ v) s) (diff_rt_snd hu),
   diff_t_slice (u := fun ρ s ↦ deriv (fun v ↦ u v s) ρ) (diff_rt_fst hu),
   diff_r_slice (u := fun ρ s ↦ deriv (fun v ↦ u ρ v) s) (diff_rt_snd hu)⟩

private lemma deriv_rt_comm {u : ℝ → ℝ → ℂ} {r t : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (r, t)) :
    deriv (fun ρ ↦ deriv (fun s ↦ u ρ s) t) r = deriv (fun s ↦ deriv (fun ρ ↦ u ρ s) r) t := by
  let x : Fin 4 → ℝ := ![t, r, 0, 0]
  have hcomm := partialCoord_comm (show ContDiffAt ℝ 2 (fun y ↦ u (y 1) (y 0)) x from
    hu.comp x ((cd_proj 1 x).prodMk (cd_proj 0 x))) 1 0
  have hev := ((continuousAt_rt x).tendsto.eventually (hu.eventually (by simp))).mono fun _ h ↦
    partialCoord_rt (h.differentiableAt two_ne_zero)
  rwa [partialCoord_congr_eventuallyEq (hev.mono fun _ h ↦ h.1),
    partialCoord_congr_eventuallyEq (hev.mono fun _ h ↦ h.2.1),
    partialCoord_deriv_update (diff_rt (diff_rt_snd hu))
      (g := fun ρ ↦ deriv (fun s ↦ u ρ s) t) (fun _ ↦ by simp [x]),
    partialCoord_deriv_update (diff_rt (diff_rt_fst hu))
      (g := fun s ↦ deriv (fun ρ ↦ u ρ s) r) (fun _ ↦ by simp [x])] at hcomm

/-- On a neighborhood of `x` with `x 2 ∈ (0, π)`, the angular `partialCoord` of an
`IsAngularHarmonicMode` matches the 1D `deriv` expressions. -/
theorem partialCoord_ang_nhds {Y : ℝ → ℝ → ℂ} {ℓ : ℕ} {x : Fin 4 → ℝ}
    (hxθ : x 2 ∈ Set.Ioo (0 : ℝ) Real.pi) (hY : IsAngularHarmonicMode ℓ Y) :
    (partialCoord (fun w ↦ Y (w 2) (w 3)) 2 =ᶠ[𝓝 x] fun y ↦ deriv (fun θ' ↦ Y θ' (y 3)) (y 2)) ∧
    (partialCoord (fun w ↦ Y (w 2) (w 3)) 3 =ᶠ[𝓝 x] fun y ↦ deriv (fun φ' ↦ Y (y 2) φ') (y 3)) :=
  let hθ := ((continuous_apply 2).continuousAt (x := x)).tendsto.eventually
    (isOpen_Ioo.eventually_mem hxθ)
  let hd (y : Fin 4 → ℝ) (hy : y 2 ∈ Set.Ioo (0 : ℝ) Real.pi) := partialCoord_ang
    ((((isAngularHarmonicMode_iff ℓ Y).mp hY).1 (y 2) hy (y 3)).differentiableAt two_ne_zero)
  ⟨hθ.mono fun y hy ↦ (hd y hy).2.2.1, hθ.mono fun y hy ↦ (hd y hy).2.2.2⟩

private lemma cd_two_deriv_props {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : ℝ → E} {r : ℝ} (hg : ContDiffAt ℝ 2 g r) :
    (∀ᶠ ρ in 𝓝 r, DifferentiableAt ℝ g ρ) ∧ DifferentiableAt ℝ (deriv g) r :=
  ⟨(hg.eventually (by simp)).mono fun _ hρ ↦ hρ.differentiableAt two_ne_zero,
   ((ContinuousLinearMap.apply ℝ E (1 : ℝ)).contDiff.contDiffAt.comp r
     (hg.fderiv_right (m := 1) le_rfl)).differentiableAt one_ne_zero⟩

/-- A point in `staticSphericalSet f` remains inside `staticSphericalSet f` on a neighborhood
when `f` is differentiable at `x 1`. -/
theorem staticSphericalSet_mem_nhds {f : ℝ → ℝ} {x : Fin 4 → ℝ}
    (hx : x ∈ staticSphericalSet f) (hf : DifferentiableAt ℝ f (x 1)) :
    ∀ᶠ y in 𝓝 x, y ∈ staticSphericalSet f := by
  have hx' := mem_staticSphericalSet_iff.mp hx
  have h1 := ((continuous_apply 1).continuousAt (x := x)).tendsto
  filter_upwards [h1.eventually (isOpen_Ioi.eventually_mem hx'.1),
    (hf.continuousAt.tendsto.comp h1).eventually (isOpen_Ioi.eventually_mem hx'.2.1),
    ((continuous_apply 2).continuousAt (x := x)).tendsto.eventually
      (isOpen_Ioo.eventually_mem hx'.2.2)] with _ a b c
  exact mem_staticSphericalSet_iff.mpr ⟨a, b, c⟩

/-- Nonvanishing complex casts of `r`, `sin θ`, and `f(r)` on `staticSphericalSet f`. -/
theorem static_ofReal_ne {f : ℝ → ℝ} {y : Fin 4 → ℝ} (hy : y ∈ staticSphericalSet f) :
    (y 1 : ℂ) ≠ 0 ∧ (Real.sin (y 2) : ℂ) ≠ 0 ∧ (f (y 1) : ℂ) ≠ 0 :=
  have hy' := mem_staticSphericalSet_iff.mp hy
  ⟨Complex.ofReal_ne_zero.mpr hy'.1.ne',
   Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_mem_Ioo hy'.2.2).ne',
   Complex.ofReal_ne_zero.mpr hy'.2.1.ne'⟩

/-- Differentiability of `(θ, φ) ↦ sin θ * Y θ φ` for an angular harmonic mode `Y`. -/
theorem differentiableAt_sin_mul_angularHarmonic {Y : ℝ → ℝ → ℂ} {ℓ : ℕ} {θ φ : ℝ}
    (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi) (hY : IsAngularHarmonicMode ℓ Y) :
    DifferentiableAt ℝ (Function.uncurry fun θ' φ' ↦ (Real.sin θ' : ℂ) * Y θ' φ') (θ, φ) :=
  (diff_prod_sin θ φ).fun_mul
    ((((isAngularHarmonicMode_iff ℓ Y).mp hY).1 θ hθ φ).differentiableAt two_ne_zero)

/-- Spherical divergence identity for `c(r, t) * ∇_{S^2} Y`: evaluates the `θ` and `φ` flux
divergence to `-ℓ(ℓ + 1) sin θ * c(r, t) * Y(θ, φ)`. -/
theorem angular_div_of_rt_mul_gradY {c Y : ℝ → ℝ → ℂ} {ℓ : ℕ} {x : Fin 4 → ℝ}
    (hxθ : x 2 ∈ Set.Ioo (0 : ℝ) Real.pi)
    (hc : DifferentiableAt ℝ (Function.uncurry c) (x 1, x 0)) (hY : IsAngularHarmonicMode ℓ Y) :
    let g : (Fin 4 → ℝ) → ℂ := fun y ↦ Y (y 2) (y 3)
    partialCoord (fun y ↦ c (y 1) (y 0) * ((Real.sin (y 2) : ℂ) * partialCoord g 2 y)) 2 x +
        partialCoord (fun y ↦ c (y 1) (y 0) * ((Real.sin (y 2) : ℂ)⁻¹ * partialCoord g 3 y)) 3 x =
      -((ℓ : ℂ) * ((ℓ : ℂ) + 1)) * (Real.sin (x 2) : ℂ) * c (x 1) (x 0) * Y (x 2) (x 3) := by
  intro g; have hY' := (isAngularHarmonicMode_iff ℓ Y).mp hY
  have hg := cd_ang (hY'.1 (x 2) hxθ (x 3))
  have h2_d := (diff_coord_sin x).fun_mul (differentiableAt_partialCoord_of_contDiffAt hg 2)
  have hg3_d := differentiableAt_partialCoord_of_contDiffAt hg 3
  have hsin_ne := Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_mem_Ioo hxθ).ne'
  obtain ⟨h2_ev0, h3_ev⟩ := partialCoord_ang_nhds hxθ hY
  have h2_ev : (fun y : Fin 4 → ℝ ↦ (Real.sin (y 2) : ℂ) * partialCoord g 2 y) =ᶠ[𝓝 x]
      fun y ↦ (Real.sin (y 2) : ℂ) * deriv (fun θ' ↦ Y θ' (y 3)) (y 2) :=
    h2_ev0.mono fun y hy ↦ congrArg ((Real.sin (y 2) : ℂ) * ·) hy
  have heig := hY'.2 (x 2) hxθ (x 3); rw [angularLaplacian_apply, Complex.ofReal_pow] at heig
  rw [partialCoord_mul_of_zero (diff_rt hc) h2_d (partialCoord_rt hc).2.2.1,
    partialCoord_mul_of_zero (diff_rt hc) (((diff_coord_sin x).fun_inv hsin_ne).fun_mul hg3_d)
      (partialCoord_rt hc).2.2.2, partialCoord_congr_eventuallyEq h2_ev,
    partialCoord_deriv_update (h2_d.congr_of_eventuallyEq h2_ev.symm)
      (g := fun θ' ↦ (Real.sin θ' : ℂ) * deriv (fun s ↦ Y s (x 3)) θ')
      (fun _ ↦ by simp [-Complex.ofReal_sin]),
    partialCoord_factor_coord (k := 2) (by decide)
      ((Real.hasDerivAt_sin (x 2)).ofReal_comp.differentiableAt.fun_inv hsin_ne) hg3_d,
    partialCoord_congr_eventuallyEq h3_ev,
    partialCoord_deriv_update (hg3_d.congr_of_eventuallyEq h3_ev.symm)
      (g := fun φ' ↦ deriv (fun s ↦ Y (x 2) s) φ') (fun _ ↦ by simp)]
  field_simp [hsin_ne] at heig ⊢; linear_combination c (x 1) (x 0) * heig

private lemma iff_zero_of_mul_ne {c A B : ℂ} (hc : c ≠ 0) (h : B = c * A) : A = 0 ↔ B = 0 := by
  rw [h, mul_eq_zero, or_iff_right hc]

end CoordinateCalculus

/-! ### 2. Axial Maxwell Component Equations (Eq. 2.8) -/

section AxialMaxwell

private lemma partialCoord_const_zero {A : (Fin 4 → ℝ) → Fin 4 → ℂ} {α : Fin 4}
    (hAα : ∀ y, A y α = 0) (μ : Fin 4) (y : Fin 4 → ℝ) :
    partialCoord (fun z ↦ A z α) μ y = 0 := by
  rw [show (fun z ↦ A z α) = fun _ ↦ (0 : ℂ) from funext hAα, partialCoord_const]

private lemma contravariant_01_zero {f : ℝ → ℝ} {A : (Fin 4 → ℝ) → Fin 4 → ℂ}
    (hA0 : ∀ y, A y 0 = 0) (hA1 : ∀ y, A y 1 = 0) (μ ν : Fin 4) (hμ : μ = 0 ∨ μ = 1)
    (hν : ν = 0 ∨ ν = 1) :
    (fun y ↦ ((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) * contravariantField f A y μ ν) = fun _ ↦ 0 :=
  funext fun y ↦ by
    rcases hμ with rfl | rfl <;> rcases hν with rfl | rfl <;> simp only [
      contravariantField_apply, fieldStrength_def, partialCoord_const_zero hA0,
      partialCoord_const_zero hA1, sub_self, mul_zero]

/-- Diagonal contravariant density-flux components vanish identically by antisymmetry. -/
theorem contravariant_diag_zero (f : ℝ → ℝ) (A : (Fin 4 → ℝ) → Fin 4 → ℂ) (μ : Fin 4) :
    (fun y ↦ ((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) * contravariantField f A y μ μ) = fun _ ↦ 0 :=
  funext fun y ↦ by simp only [contravariantField_apply, fieldStrength_self, mul_zero]

private lemma maxwellDensityDiv_rt_tr_aux {f : ℝ → ℝ} {A : (Fin 4 → ℝ) → Fin 4 → ℂ}
    {x : Fin 4 → ℝ} {ν : Fin 4} {c : ℝ → ℂ} (hν : ν = 0 ∨ ν = 1) (hx : x ∈ staticSphericalSet f)
    (hf : DifferentiableAt ℝ f (x 1)) (hc : DifferentiableAt ℝ c (x 1))
    (hcn : ∀ y, -(staticInvMetricMatrix f y ν ν : ℂ) = c (y 1))
    (h2d : DifferentiableAt ℝ
      (fun y : Fin 4 → ℝ ↦ (Real.sin (y 2) : ℂ) * partialCoord (fun z ↦ A z 2) ν y) x)
    (h3d : DifferentiableAt ℝ
      (fun y : Fin 4 → ℝ ↦ (Real.sin (y 2) : ℂ)⁻¹ * partialCoord (fun z ↦ A z 3) ν y) x)
    (hA0 : ∀ y, A y 0 = 0) (hA1 : ∀ y, A y 1 = 0) :
    maxwellDensityDiv f A x ν = ((x 1 ^ 2 * Real.sin (x 2) : ℝ) : ℂ)⁻¹ * c (x 1) *
      (partialCoord (fun y ↦ (Real.sin (y 2) : ℂ) * partialCoord (fun z ↦ A z 2) ν y) 2 x +
        partialCoord (fun y ↦ (Real.sin (y 2) : ℂ)⁻¹ *
          partialCoord (fun z ↦ A z 3) ν y) 3 x) := by
  have h23 : ∀ᶠ y in 𝓝 x, (((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) * contravariantField f A y 2 ν =
        c (y 1) * ((Real.sin (y 2) : ℂ) * partialCoord (fun z ↦ A z 2) ν y)) ∧
      (((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) * contravariantField f A y 3 ν =
        c (y 1) * ((Real.sin (y 2) : ℂ)⁻¹ * partialCoord (fun z ↦ A z 3) ν y)) := by
    filter_upwards [staticSphericalSet_mem_nhds hx hf] with y hy
    obtain ⟨hrC, hsinC, _⟩ := static_ofReal_ne hy; rw [← hcn y]
    rcases hν with rfl | rfl <;> refine ⟨?_, ?_⟩ <;>
    · simp only [contravariantField_apply, staticInvMetricMatrix_22, staticInvMetricMatrix_33,
        fieldStrength_def, partialCoord_const_zero hA0, partialCoord_const_zero hA1, zero_sub,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]; field_simp [hrC, hsinC]
  rw [maxwellDensityDiv_def, Fin.sum_univ_four, contravariant_01_zero hA0 hA1 0 ν (Or.inl rfl) hν,
    contravariant_01_zero hA0 hA1 1 ν (Or.inr rfl) hν, partialCoord_const, partialCoord_const,
    partialCoord_congr_eventuallyEq (h23.mono fun _ h ↦ h.1),
    partialCoord_congr_eventuallyEq (h23.mono fun _ h ↦ h.2),
    partialCoord_factor_coord (k := 1) (by decide) hc h2d,
    partialCoord_factor_coord (k := 1) (by decide) hc h3d]
  simp only [zero_add]; ring

/-- Temporal Maxwell divergence component ($\nu = t$) of Eq. (2.8) for any $C^2$ four-potential
with $A_t = A_r = 0$. -/
theorem maxwellDensityDiv_zero_of_temporal_radial_zero
    {f : ℝ → ℝ} {A : (Fin 4 → ℝ) → Fin 4 → ℂ} {x : Fin 4 → ℝ}
    (hx : x ∈ staticSphericalSet f) (hf : DifferentiableAt ℝ f (x 1))
    (hA : ∀ α : Fin 4, ContDiffAt ℝ 2 (fun y ↦ A y α) x)
    (hA0 : ∀ y, A y 0 = 0) (hA1 : ∀ y, A y 1 = 0) :
    maxwellDensityDiv f A x 0 = ((x 1 ^ 2 * Real.sin (x 2) * f (x 1) : ℝ) : ℂ)⁻¹ *
      (partialCoord (fun y ↦ (Real.sin (y 2) : ℂ) * partialCoord (fun z ↦ A z 2) 0 y) 2 x +
        partialCoord (fun y ↦ (Real.sin (y 2) : ℂ)⁻¹ *
          partialCoord (fun z ↦ A z 3) 0 y) 3 x) := by
  obtain ⟨hxr, hxs, hfr⟩ := static_ofReal_ne hx
  rw [maxwellDensityDiv_rt_tr_aux (Or.inl rfl) hx hf (c := fun ρ ↦ (f ρ : ℂ)⁻¹)
    ((diff_ofReal hf).inv hfr) (fun y ↦ by simp [staticInvMetricMatrix_00])
    ((diff_coord_sin x).fun_mul (differentiableAt_partialCoord_of_contDiffAt (hA 2) 0))
    (((diff_coord_sin x).fun_inv hxs).fun_mul
      (differentiableAt_partialCoord_of_contDiffAt (hA 3) 0)) hA0 hA1]
  push_cast; field_simp [hfr, hxr, hxs]

/-- Radial Maxwell divergence component ($\nu = r$) of Eq. (2.8) for any $C^2$ four-potential
with $A_t = A_r = 0$. -/
theorem maxwellDensityDiv_one_of_temporal_radial_zero
    {f : ℝ → ℝ} {A : (Fin 4 → ℝ) → Fin 4 → ℂ} {x : Fin 4 → ℝ}
    (hx : x ∈ staticSphericalSet f) (hf : DifferentiableAt ℝ f (x 1))
    (hA : ∀ α : Fin 4, ContDiffAt ℝ 2 (fun y ↦ A y α) x)
    (hA0 : ∀ y, A y 0 = 0) (hA1 : ∀ y, A y 1 = 0) :
    maxwellDensityDiv f A x 1 = -(((x 1 ^ 2 * Real.sin (x 2) : ℝ) : ℂ)⁻¹ * (f (x 1) : ℂ)) *
      (partialCoord (fun y ↦ (Real.sin (y 2) : ℂ) * partialCoord (fun z ↦ A z 2) 1 y) 2 x +
        partialCoord (fun y ↦ (Real.sin (y 2) : ℂ)⁻¹ *
          partialCoord (fun z ↦ A z 3) 1 y) 3 x) := by
  rw [maxwellDensityDiv_rt_tr_aux (Or.inr rfl) hx hf (c := fun ρ ↦ -(f ρ : ℂ))
    (diff_ofReal hf).neg (fun y ↦ by simp [staticInvMetricMatrix_11])
    ((diff_coord_sin x).fun_mul (differentiableAt_partialCoord_of_contDiffAt (hA 2) 1))
    (((diff_coord_sin x).fun_inv (static_ofReal_ne hx).2.1).fun_mul
      (differentiableAt_partialCoord_of_contDiffAt (hA 3) 1)) hA0 hA1]
  ring

private lemma maxwell_ang_01_terms {f : ℝ → ℝ} {A : (Fin 4 → ℝ) → Fin 4 → ℂ} {x : Fin 4 → ℝ}
    {ν : Fin 4} {s : ℝ → ℂ} (hx : x ∈ staticSphericalSet f) (hf : DifferentiableAt ℝ f (x 1))
    (hs : DifferentiableAt ℝ s (x 2)) (hsg : ∀ y ∈ staticSphericalSet f,
      ((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) * (staticInvMetricMatrix f y ν ν : ℂ) = s (y 2))
    (hA0 : ∀ y, A y 0 = 0) (hA1 : ∀ y, A y 1 = 0)
    (hν0 : DifferentiableAt ℝ (partialCoord (fun z ↦ A z ν) 0) x)
    (hν1 : DifferentiableAt ℝ (partialCoord (fun z ↦ A z ν) 1) x) :
    partialCoord (fun y ↦ ((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) * contravariantField f A y 0 ν)
        0 x = s (x 2) * (-(f (x 1) : ℂ)⁻¹ * partialCoord (partialCoord (fun z ↦ A z ν) 0) 0 x) ∧
    partialCoord (fun y ↦ ((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) * contravariantField f A y 1 ν)
        1 x = s (x 2) * partialCoord (fun y ↦ (f (y 1) : ℂ) *
          partialCoord (fun z ↦ A z ν) 1 y) 1 x := by
  have hfr := (static_ofReal_ne hx).2.2
  have hfx : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ (f (y 1) : ℂ)) x :=
    diff_ofReal (hf.comp x (diff_proj 1 x))
  have h01 : ∀ᶠ y in 𝓝 x, (((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) * contravariantField f A y 0 ν =
        s (y 2) * (-(f (y 1) : ℂ)⁻¹ * partialCoord (fun z ↦ A z ν) 0 y)) ∧
      (((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) * contravariantField f A y 1 ν =
        s (y 2) * ((f (y 1) : ℂ) * partialCoord (fun z ↦ A z ν) 1 y)) := by
    filter_upwards [staticSphericalSet_mem_nhds hx hf] with y hy
    simp only [contravariantField_apply, fieldStrength_def, partialCoord_const_zero hA0,
      partialCoord_const_zero hA1, sub_zero, staticInvMetricMatrix_00, staticInvMetricMatrix_11,
      Complex.ofReal_neg, Complex.ofReal_inv]
    exact ⟨by linear_combination (-(f (y 1) : ℂ)⁻¹ * partialCoord (fun z ↦ A z ν) 0 y) * hsg y hy,
      by linear_combination ((f (y 1) : ℂ) * partialCoord (fun z ↦ A z ν) 1 y) * hsg y hy⟩
  exact ⟨by rw [partialCoord_congr_eventuallyEq (h01.mono fun _ h ↦ h.1),
      partialCoord_factor_coord (k := 2) (by decide) hs ((hfx.fun_inv hfr).fun_neg.fun_mul hν0),
      partialCoord_factor_coord (k := 1) (by decide) ((diff_ofReal hf).fun_inv hfr).fun_neg hν0],
    by rw [partialCoord_congr_eventuallyEq (h01.mono fun _ h ↦ h.2),
      partialCoord_factor_coord (k := 2) (by decide) hs (hfx.fun_mul hν1)]⟩

private lemma maxwellDensityDiv_two_tr_aux {f : ℝ → ℝ} {A : (Fin 4 → ℝ) → Fin 4 → ℂ}
    {x : Fin 4 → ℝ} (hx : x ∈ staticSphericalSet f) (hf : DifferentiableAt ℝ f (x 1))
    (hA20_d : DifferentiableAt ℝ (partialCoord (fun z ↦ A z 2) 0) x)
    (hA21_d : DifferentiableAt ℝ (partialCoord (fun z ↦ A z 2) 1) x)
    (h3sub_d : DifferentiableAt ℝ
      (fun y : Fin 4 → ℝ ↦ partialCoord (fun z ↦ A z 2) 3 y -
        partialCoord (fun z ↦ A z 3) 2 y) x)
    (hA0 : ∀ y, A y 0 = 0) (hA1 : ∀ y, A y 1 = 0) :
    maxwellDensityDiv f A x 2 = ((x 1 ^ 2 : ℝ) : ℂ)⁻¹ *
      (-(f (x 1) : ℂ)⁻¹ * partialCoord (partialCoord (fun z ↦ A z 2) 0) 0 x +
        partialCoord (fun y ↦ (f (y 1) : ℂ) * partialCoord (fun z ↦ A z 2) 1 y) 1 x +
        ((x 1 ^ 2 * Real.sin (x 2) ^ 2 : ℝ) : ℂ)⁻¹ * partialCoord
          (fun y ↦ partialCoord (fun z ↦ A z 2) 3 y -
            partialCoord (fun z ↦ A z 3) 2 y) 3 x) := by
  have hx' := mem_staticSphericalSet_iff.mp hx; obtain ⟨hxr, hxs, _⟩ := static_ofReal_ne hx
  have hsin_r := (Real.hasDerivAt_sin (x 2)).ofReal_comp.differentiableAt
  obtain ⟨h0, h1⟩ := maxwell_ang_01_terms hx hf hsin_r (fun y hy ↦ by
    simp only [staticInvMetricMatrix_22, Complex.ofReal_mul, Complex.ofReal_pow,
      Complex.ofReal_inv]; field_simp [(static_ofReal_ne hy).1]) hA0 hA1 hA20_d hA21_d
  have h3 : ∀ᶠ y in 𝓝 x, ((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) * contravariantField f A y 3 2 =
      (Real.sin (y 2) : ℂ) * (((y 1 ^ 2 * Real.sin (y 2) ^ 2 : ℝ) : ℂ)⁻¹ * (partialCoord (fun z ↦
        A z 2) 3 y - partialCoord (fun z ↦ A z 3) 2 y)) := by
    filter_upwards [staticSphericalSet_mem_nhds hx hf] with y hy
    obtain ⟨hrC, hsinC, _⟩ := static_ofReal_ne hy
    simp only [contravariantField_apply, staticInvMetricMatrix_22, staticInvMetricMatrix_33,
      fieldStrength_def, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
    field_simp [hrC, hsinC]
  have hr2s2 : DifferentiableAt ℝ
      (fun y : Fin 4 → ℝ ↦ ((y 1 ^ 2 * Real.sin (y 2) ^ 2 : ℝ) : ℂ)⁻¹) x :=
    (diff_ofReal (((diff_proj 1 x).pow 2).mul
      ((Real.differentiableAt_sin.comp x (diff_proj 2 x)).pow 2))).inv
      (Complex.ofReal_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hx'.1.ne')
        (pow_ne_zero 2 (Real.sin_pos_of_mem_Ioo hx'.2.2).ne')))
  rw [maxwellDensityDiv_def, Fin.sum_univ_four, h0, h1, contravariant_diag_zero,
    partialCoord_const, partialCoord_congr_eventuallyEq h3,
    partialCoord_factor_coord (k := 2) (by decide) hsin_r (hr2s2.fun_mul h3sub_d),
    partialCoord_mul_of_zero hr2s2 h3sub_d (partialCoord_const_update hr2s2 fun _ ↦ by simp)]
  simp only [add_zero, Complex.ofReal_mul]; field_simp [hxs, pow_ne_zero 2 hxr]

/-- Polar-angle Maxwell divergence component ($\nu = \theta$) of Eq. (2.8) with repaired middle
term $\partial_r(f(r)\,\partial_r A_\theta)$ for any $C^2$ four-potential with $A_t = A_r = 0$. -/
theorem maxwellDensityDiv_two_of_temporal_radial_zero
    {f : ℝ → ℝ} {A : (Fin 4 → ℝ) → Fin 4 → ℂ} {x : Fin 4 → ℝ}
    (hx : x ∈ staticSphericalSet f) (hf : DifferentiableAt ℝ f (x 1))
    (hA : ∀ α : Fin 4, ContDiffAt ℝ 2 (fun y ↦ A y α) x)
    (hA0 : ∀ y, A y 0 = 0) (hA1 : ∀ y, A y 1 = 0) :
    maxwellDensityDiv f A x 2 = ((x 1 ^ 2 : ℝ) : ℂ)⁻¹ *
      (-(f (x 1) : ℂ)⁻¹ * partialCoord (partialCoord (fun z ↦ A z 2) 0) 0 x +
        partialCoord (fun y ↦ (f (y 1) : ℂ) * partialCoord (fun z ↦ A z 2) 1 y) 1 x +
        ((x 1 ^ 2 * Real.sin (x 2) ^ 2 : ℝ) : ℂ)⁻¹ * partialCoord
          (fun y ↦ partialCoord (fun z ↦ A z 2) 3 y -
            partialCoord (fun z ↦ A z 3) 2 y) 3 x) :=
  maxwellDensityDiv_two_tr_aux hx hf (differentiableAt_partialCoord_of_contDiffAt (hA 2) 0)
    (differentiableAt_partialCoord_of_contDiffAt (hA 2) 1)
    ((differentiableAt_partialCoord_of_contDiffAt (hA 2) 3).sub
      (differentiableAt_partialCoord_of_contDiffAt (hA 3) 2)) hA0 hA1

private lemma maxwellDensityDiv_three_tr_aux {f : ℝ → ℝ} {A : (Fin 4 → ℝ) → Fin 4 → ℂ}
    {x : Fin 4 → ℝ} (hx : x ∈ staticSphericalSet f) (hf : DifferentiableAt ℝ f (x 1))
    (hA30_d : DifferentiableAt ℝ (partialCoord (fun z ↦ A z 3) 0) x)
    (hA31_d : DifferentiableAt ℝ (partialCoord (fun z ↦ A z 3) 1) x)
    (hA0 : ∀ y, A y 0 = 0) (hA1 : ∀ y, A y 1 = 0) :
    maxwellDensityDiv f A x 3 = ((x 1 ^ 2 * Real.sin (x 2) ^ 2 : ℝ) : ℂ)⁻¹ *
      (-(f (x 1) : ℂ)⁻¹ * partialCoord (partialCoord (fun z ↦ A z 3) 0) 0 x +
        partialCoord (fun y ↦ (f (y 1) : ℂ) * partialCoord (fun z ↦ A z 3) 1 y) 1 x +
        (Real.sin (x 2) : ℂ) * partialCoord
          (fun y ↦ ((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ)⁻¹ * (partialCoord (fun z ↦ A z 3) 2 y -
            partialCoord (fun z ↦ A z 2) 3 y)) 2 x) := by
  obtain ⟨hxr, hxs, _⟩ := static_ofReal_ne hx
  obtain ⟨h0, h1⟩ := maxwell_ang_01_terms hx hf
    ((Real.hasDerivAt_sin (x 2)).ofReal_comp.differentiableAt.fun_inv hxs) (fun y hy ↦ by
      obtain ⟨hrC, hsinC, _⟩ := static_ofReal_ne hy
      simp only [staticInvMetricMatrix_33, Complex.ofReal_mul, Complex.ofReal_pow,
        Complex.ofReal_inv]
      field_simp [hrC, hsinC]) hA0 hA1 hA30_d hA31_d
  have h2 : ∀ᶠ y in 𝓝 x, ((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) * contravariantField f A y 2 3 =
      ((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ)⁻¹ * (partialCoord (fun z ↦ A z 3) 2 y -
        partialCoord (fun z ↦ A z 2) 3 y) := by
    filter_upwards [staticSphericalSet_mem_nhds hx hf] with y hy
    obtain ⟨hrC, hsinC, _⟩ := static_ofReal_ne hy
    simp only [contravariantField_apply, staticInvMetricMatrix_22, staticInvMetricMatrix_33,
      fieldStrength_def, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv]
    field_simp [hrC, hsinC]
  rw [maxwellDensityDiv_def, Fin.sum_univ_four, h0, h1, partialCoord_congr_eventuallyEq h2,
    contravariant_diag_zero, partialCoord_const]
  simp only [add_zero, Complex.ofReal_mul, Complex.ofReal_pow]; field_simp [hxs, hxr]

/-- Azimuthal Maxwell divergence component ($\nu = \phi$) of Eq. (2.8) for any $C^2$
four-potential with $A_t = A_r = 0$. -/
theorem maxwellDensityDiv_three_of_temporal_radial_zero
    {f : ℝ → ℝ} {A : (Fin 4 → ℝ) → Fin 4 → ℂ} {x : Fin 4 → ℝ}
    (hx : x ∈ staticSphericalSet f) (hf : DifferentiableAt ℝ f (x 1))
    (hA : ∀ α : Fin 4, ContDiffAt ℝ 2 (fun y ↦ A y α) x)
    (hA0 : ∀ y, A y 0 = 0) (hA1 : ∀ y, A y 1 = 0) :
    maxwellDensityDiv f A x 3 = ((x 1 ^ 2 * Real.sin (x 2) ^ 2 : ℝ) : ℂ)⁻¹ *
      (-(f (x 1) : ℂ)⁻¹ * partialCoord (partialCoord (fun z ↦ A z 3) 0) 0 x +
        partialCoord (fun y ↦ (f (y 1) : ℂ) * partialCoord (fun z ↦ A z 3) 1 y) 1 x +
        (Real.sin (x 2) : ℂ) * partialCoord (fun y ↦ ((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ)⁻¹ *
          (partialCoord (fun z ↦ A z 3) 2 y - partialCoord (fun z ↦ A z 2) 3 y)) 2 x) :=
  maxwellDensityDiv_three_tr_aux hx hf (differentiableAt_partialCoord_of_contDiffAt (hA 3) 0)
    (differentiableAt_partialCoord_of_contDiffAt (hA 3) 1) hA0 hA1

/-- Complete Eq. (2.8) reduction at `(t, r, θ, φ)` for any $C^2$ potential $A$ with
$A_t = A_r = 0$. -/
theorem maxwellDensityDiv_axial_components
    {f : ℝ → ℝ} {A : (Fin 4 → ℝ) → Fin 4 → ℂ} {t r θ φ : ℝ}
    (hr : 0 < r) (hf_pos : 0 < f r) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi)
    (hf : DifferentiableAt ℝ f r)
    (hA : ∀ α : Fin 4, ContDiffAt ℝ 2 (fun y ↦ A y α) ![t, r, θ, φ])
    (hA0 : ∀ y, A y 0 = 0) (hA1 : ∀ y, A y 1 = 0) :
    let x : Fin 4 → ℝ := ![t, r, θ, φ]
    maxwellDensityDiv f A x 0 = ((r ^ 2 * Real.sin θ * f r : ℝ) : ℂ)⁻¹ *
      (partialCoord (fun y ↦ (Real.sin (y 2) : ℂ) * partialCoord (fun z ↦ A z 2) 0 y) 2 x +
        partialCoord (fun y ↦ (Real.sin (y 2) : ℂ)⁻¹ *
          partialCoord (fun z ↦ A z 3) 0 y) 3 x) ∧
    maxwellDensityDiv f A x 1 = -(((r ^ 2 * Real.sin θ : ℝ) : ℂ)⁻¹ * (f r : ℂ)) *
      (partialCoord (fun y ↦ (Real.sin (y 2) : ℂ) * partialCoord (fun z ↦ A z 2) 1 y) 2 x +
        partialCoord (fun y ↦ (Real.sin (y 2) : ℂ)⁻¹ *
          partialCoord (fun z ↦ A z 3) 1 y) 3 x) ∧
    maxwellDensityDiv f A x 2 = ((r ^ 2 : ℝ) : ℂ)⁻¹ *
      (-(f r : ℂ)⁻¹ * partialCoord (partialCoord (fun z ↦ A z 2) 0) 0 x +
        partialCoord (fun y ↦ (f (y 1) : ℂ) * partialCoord (fun z ↦ A z 2) 1 y) 1 x +
        ((r ^ 2 * Real.sin θ ^ 2 : ℝ) : ℂ)⁻¹ * partialCoord
          (fun y ↦ partialCoord (fun z ↦ A z 2) 3 y -
            partialCoord (fun z ↦ A z 3) 2 y) 3 x) ∧
    maxwellDensityDiv f A x 3 = ((r ^ 2 * Real.sin θ ^ 2 : ℝ) : ℂ)⁻¹ *
      (-(f r : ℂ)⁻¹ * partialCoord (partialCoord (fun z ↦ A z 3) 0) 0 x +
        partialCoord (fun y ↦ (f (y 1) : ℂ) * partialCoord (fun z ↦ A z 3) 1 y) 1 x +
        (Real.sin θ : ℂ) * partialCoord (fun y ↦ ((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ)⁻¹ *
          (partialCoord (fun z ↦ A z 3) 2 y - partialCoord (fun z ↦ A z 2) 3 y)) 2 x) :=
  have hx := (mem_staticSphericalSet_iff (x := ![t, r, θ, φ])).mpr ⟨hr, hf_pos, hθ⟩
  ⟨maxwellDensityDiv_zero_of_temporal_radial_zero hx hf hA hA0 hA1,
   maxwellDensityDiv_one_of_temporal_radial_zero hx hf hA hA0 hA1,
   maxwellDensityDiv_two_of_temporal_radial_zero hx hf hA hA0 hA1,
   maxwellDensityDiv_three_of_temporal_radial_zero hx hf hA hA0 hA1⟩

end AxialMaxwell

/-! ### 3. Axial Master PDE and Harmonic Radial ODE (Eqs. 2.9--2.10) -/

section AxialMaster

/-- Repaired **axial master wave equation** (Eq. (2.9)):
$-f(r)^{-1}\partial_t^2\psi(r, t) + \partial_r(f(r)\,\partial_r\psi(r, t))
- \frac{\ell(\ell+1)}{r^2}\psi(r, t) = 0$. -/
def axialMasterPDE (f : ℝ → ℝ) (ℓ : ℕ) (ψ : ℝ → ℝ → ℂ) (r t : ℝ) : Prop :=
  -((f r : ℂ)⁻¹) * deriv (fun s ↦ deriv (fun u ↦ ψ r u) s) t +
    deriv (fun ρ ↦ (f ρ : ℂ) * deriv (fun u ↦ ψ u t) ρ) r -
    (((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 : ℝ) : ℂ) * ψ r t = 0

theorem axialMasterPDE_def (f : ℝ → ℝ) (ℓ : ℕ) (ψ : ℝ → ℝ → ℂ) (r t : ℝ) :
    axialMasterPDE f ℓ ψ r t = (-((f r : ℂ)⁻¹) * deriv (fun s ↦ deriv (fun u ↦ ψ r u) s) t +
      deriv (fun ρ ↦ (f ρ : ℂ) * deriv (fun u ↦ ψ u t) ρ) r -
      (((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 : ℝ) : ℂ) * ψ r t = 0) := by rfl

@[simp, grind =]
theorem axialMasterPDE_iff (f : ℝ → ℝ) (ℓ : ℕ) (ψ : ℝ → ℝ → ℂ) (r t : ℝ) :
    axialMasterPDE f ℓ ψ r t ↔ -((f r : ℂ)⁻¹) * deriv (fun s ↦ deriv (fun u ↦ ψ r u) s) t +
      deriv (fun ρ ↦ (f ρ : ℂ) * deriv (fun u ↦ ψ u t) ρ) r -
      (((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 : ℝ) : ℂ) * ψ r t = 0 := by
  rw [axialMasterPDE_def]

private def axialAngTwo (Y : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  (Real.sin θ : ℂ)⁻¹ * deriv (fun φ' ↦ Y θ φ') φ

private def axialAngThree (Y : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ :=
  -(Real.sin θ : ℂ) * deriv (fun θ' ↦ Y θ' φ) θ

private lemma diff_axialAng {Y : ℝ → ℝ → ℂ} {ℓ : ℕ} {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi)
    (φ : ℝ) (hY : IsAngularHarmonicMode ℓ Y) :
    DifferentiableAt ℝ (Function.uncurry (axialAngTwo Y)) (θ, φ) ∧
    DifferentiableAt ℝ (Function.uncurry (axialAngThree Y)) (θ, φ) :=
  have hYθφ := ((isAngularHarmonicMode_iff ℓ Y).mp hY).1 θ hθ φ
  ⟨((diff_prod_sin θ φ).fun_inv (Complex.ofReal_ne_zero.mpr
    (Real.sin_pos_of_mem_Ioo hθ).ne')).fun_mul (diff_rt_snd hYθφ),
   (diff_prod_sin θ φ).fun_neg.fun_mul (diff_rt_fst hYθφ)⟩

private lemma axialPotential_partials_nhds {ψ Y : ℝ → ℝ → ℂ} {ℓ : ℕ} {x : Fin 4 → ℝ}
    (hxθ : x 2 ∈ Set.Ioo (0 : ℝ) Real.pi) (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (x 1, x 0))
    (hY : IsAngularHarmonicMode ℓ Y) :
    (∀ᶠ y in 𝓝 x, partialCoord (fun z ↦ axialPotential ψ Y z 2) 0 y =
      deriv (fun s ↦ ψ (y 1) s) (y 0) * axialAngTwo Y (y 2) (y 3)) ∧
    (∀ᶠ y in 𝓝 x, partialCoord (fun z ↦ axialPotential ψ Y z 3) 0 y =
      deriv (fun s ↦ ψ (y 1) s) (y 0) * axialAngThree Y (y 2) (y 3)) ∧
    (∀ᶠ y in 𝓝 x, partialCoord (fun z ↦ axialPotential ψ Y z 2) 1 y =
      deriv (fun ρ ↦ ψ ρ (y 0)) (y 1) * axialAngTwo Y (y 2) (y 3)) ∧
    (∀ᶠ y in 𝓝 x, partialCoord (fun z ↦ axialPotential ψ Y z 3) 1 y =
      deriv (fun ρ ↦ ψ ρ (y 0)) (y 1) * axialAngThree Y (y 2) (y 3)) ∧
    (∀ᶠ y in 𝓝 x, partialCoord (fun z ↦ axialPotential ψ Y z 2) 3 y -
        partialCoord (fun z ↦ axialPotential ψ Y z 3) 2 y =
      -((ℓ : ℂ) * ((ℓ : ℂ) + 1)) * ψ (y 1) (y 0) * (Real.sin (y 2) : ℂ) * Y (y 2) (y 3)) := by
  have h2_eq : (fun z ↦ axialPotential ψ Y z 2) = fun z ↦ ψ (z 1) (z 0) * axialAngTwo Y (z 2)
      (z 3) := funext fun _ ↦ by simp only [axialPotential_two, axialAngTwo, div_eq_mul_inv]; ring
  have h3_eq : (fun z ↦ axialPotential ψ Y z 3) = fun z ↦ ψ (z 1) (z 0) * axialAngThree Y (z 2)
      (z 3) := funext fun _ ↦ by simp only [axialPotential_three, axialAngThree]; ring
  simp only [← Filter.eventually_and]
  filter_upwards [(continuousAt_rt x).tendsto.eventually (hψ.eventually (by simp)),
    ((continuous_apply 2).continuousAt (x := x)).tendsto.eventually
      (isOpen_Ioo.eventually_mem hxθ)] with y hψy hyθ
  have hA2 := partialCoord_sep (hψy.differentiableAt two_ne_zero) (diff_axialAng hyθ (y 3) hY).1
  have hA3 := partialCoord_sep (hψy.differentiableAt two_ne_zero) (diff_axialAng hyθ (y 3) hY).2
  have heig := ((isAngularHarmonicMode_iff ℓ Y).mp hY).2 (y 2) hyθ (y 3)
  rw [angularLaplacian_apply, Complex.ofReal_pow] at heig
  refine ⟨by rw [h2_eq, hA2.1], by rw [h3_eq, hA3.1], by rw [h2_eq, hA2.2.1],
    by rw [h3_eq, hA3.2.1], ?_⟩
  rw [h2_eq, h3_eq, hA2.2.2.2, hA3.2.2.1]; dsimp only [axialAngTwo, axialAngThree]
  simp_rw [neg_mul]; rw [deriv.fun_neg, deriv_const_mul_field]
  have hsin := Complex.ofReal_ne_zero.mpr (Real.sin_pos_of_mem_Ioo hyθ).ne'
  field_simp [hsin] at heig ⊢; linear_combination ψ (y 1) (y 0) * heig

private lemma axial_clairaut_vanish {f : ℝ → ℝ} {ψ Y : ℝ → ℝ → ℂ} {ℓ : ℕ} {x : Fin 4 → ℝ}
    {c : ℝ → ℝ → ℂ} {k : Fin 4} (hx : x ∈ staticSphericalSet f) (hf : DifferentiableAt ℝ f (x 1))
    (hY : IsAngularHarmonicMode ℓ Y) (hc : DifferentiableAt ℝ (Function.uncurry c) (x 1, x 0))
    (hk2 : ∀ᶠ y in 𝓝 x, partialCoord (fun z ↦ axialPotential ψ Y z 2) k y =
      c (y 1) (y 0) * axialAngTwo Y (y 2) (y 3))
    (hk3 : ∀ᶠ y in 𝓝 x, partialCoord (fun z ↦ axialPotential ψ Y z 3) k y =
      c (y 1) (y 0) * axialAngThree Y (y 2) (y 3)) :
    (partialCoord (fun y ↦ (Real.sin (y 2) : ℂ) *
        partialCoord (fun z ↦ axialPotential ψ Y z 2) k y) 2 x +
      partialCoord (fun y ↦ (Real.sin (y 2) : ℂ)⁻¹ *
        partialCoord (fun z ↦ axialPotential ψ Y z 3) k y) 3 x = 0) ∧
    DifferentiableAt ℝ (fun y ↦ (Real.sin (y 2) : ℂ) *
      partialCoord (fun z ↦ axialPotential ψ Y z 2) k y) x ∧
    DifferentiableAt ℝ (fun y ↦ (Real.sin (y 2) : ℂ)⁻¹ *
      partialCoord (fun z ↦ axialPotential ψ Y z 3) k y) x := by
  have hx' := mem_staticSphericalSet_iff.mp hx; let g : (Fin 4 → ℝ) → ℂ := fun w ↦ Y (w 2) (w 3)
  have hg := cd_ang (((isAngularHarmonicMode_iff ℓ Y).mp hY).1 (x 2) hx'.2.2 (x 3))
  obtain ⟨hg2, hg3⟩ := partialCoord_ang_nhds hx'.2.2 hY
  have h23 : ∀ᶠ y in 𝓝 x, ((Real.sin (y 2) : ℂ) * partialCoord (fun z ↦
        axialPotential ψ Y z 2) k y = c (y 1) (y 0) * partialCoord g 3 y) ∧
      ((Real.sin (y 2) : ℂ)⁻¹ * partialCoord (fun z ↦ axialPotential ψ Y z 3) k y =
        -(c (y 1) (y 0)) * partialCoord g 2 y) := by
    filter_upwards [staticSphericalSet_mem_nhds hx hf, hk2, hk3, hg2, hg3] with y hy hy2 hy3 g2 g3
    have hsin := (static_ofReal_ne hy).2.1
    simp only [g, hy2, hy3, axialAngTwo, axialAngThree, g2, g3, mul_neg, neg_mul]
    exact ⟨by rw [mul_left_comm, mul_inv_cancel_left₀ hsin],
      by rw [mul_left_comm, inv_mul_cancel_left₀ hsin]⟩
  have hcd := diff_rt hc; have hg3d := differentiableAt_partialCoord_of_contDiffAt hg 3
  have hg2d := differentiableAt_partialCoord_of_contDiffAt hg 2
  refine ⟨?_, (hcd.fun_mul hg3d).congr_of_eventuallyEq (h23.mono fun _ h ↦ h.1),
    (hcd.fun_neg.fun_mul hg2d).congr_of_eventuallyEq (h23.mono fun _ h ↦ h.2)⟩
  rw [partialCoord_congr_eventuallyEq (h23.mono fun _ h ↦ h.1),
    partialCoord_congr_eventuallyEq (h23.mono fun _ h ↦ h.2),
    partialCoord_mul_of_zero hcd hg3d (partialCoord_rt hc).2.2.1,
    partialCoord_mul_of_zero hcd.fun_neg hg2d
      (partialCoord_const_update hcd.fun_neg fun _ ↦ by simp),
    partialCoord_comm hg 2 3]
  ring

/-- Temporal Maxwell divergence component ($\nu = t$) vanishes identically for the axial ansatz
`axialPotential ψ Y` by Clairaut's theorem on $Y$. -/
theorem maxwellDensityDiv_axialPotential_zero
    {f : ℝ → ℝ} {ψ Y : ℝ → ℝ → ℂ} {ℓ : ℕ} {x : Fin 4 → ℝ}
    (hx : x ∈ staticSphericalSet f) (hf : DifferentiableAt ℝ f (x 1))
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (x 1, x 0)) (hY : IsAngularHarmonicMode ℓ Y) :
    maxwellDensityDiv f (axialPotential ψ Y) x 0 = 0 := by
  obtain ⟨h02, h03, _⟩ :=
    axialPotential_partials_nhds (mem_staticSphericalSet_iff.mp hx).2.2 hψ hY
  obtain ⟨hsum, h2d, h3d⟩ := axial_clairaut_vanish hx hf hY (diff_rt_snd hψ) h02 h03
  rw [maxwellDensityDiv_rt_tr_aux (Or.inl rfl) hx hf (c := fun ρ ↦ (f ρ : ℂ)⁻¹)
    ((diff_ofReal hf).inv (static_ofReal_ne hx).2.2) (fun y ↦ by simp [staticInvMetricMatrix_00])
    h2d h3d (axialPotential_zero ψ Y) (axialPotential_one ψ Y), hsum, mul_zero]

/-- Radial Maxwell divergence component ($\nu = r$) vanishes identically for the axial ansatz
`axialPotential ψ Y` by Clairaut's theorem on $Y$. -/
theorem maxwellDensityDiv_axialPotential_one
    {f : ℝ → ℝ} {ψ Y : ℝ → ℝ → ℂ} {ℓ : ℕ} {x : Fin 4 → ℝ}
    (hx : x ∈ staticSphericalSet f) (hf : DifferentiableAt ℝ f (x 1))
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (x 1, x 0)) (hY : IsAngularHarmonicMode ℓ Y) :
    maxwellDensityDiv f (axialPotential ψ Y) x 1 = 0 := by
  obtain ⟨_, _, h12, h13, _⟩ :=
    axialPotential_partials_nhds (mem_staticSphericalSet_iff.mp hx).2.2 hψ hY
  obtain ⟨hsum, h2d, h3d⟩ := axial_clairaut_vanish hx hf hY (diff_rt_fst hψ) h12 h13
  rw [maxwellDensityDiv_rt_tr_aux (Or.inr rfl) hx hf (c := fun ρ ↦ -(f ρ : ℂ))
    (diff_ofReal hf).neg (fun y ↦ by simp [staticInvMetricMatrix_11]) h2d h3d
    (axialPotential_zero ψ Y) (axialPotential_one ψ Y), hsum, mul_zero]

/-- Exact factorization of the polar-angle ($\nu = \theta$) Maxwell equation for
`axialPotential ψ Y` in terms of $\partial_\phi Y$ and the repaired Eq. (2.9) master operator. -/
theorem maxwellDensityDiv_axialPotential_two
    {f : ℝ → ℝ} {ψ Y : ℝ → ℝ → ℂ} {ℓ : ℕ} {x : Fin 4 → ℝ}
    (hx : x ∈ staticSphericalSet f) (hf : DifferentiableAt ℝ f (x 1))
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (x 1, x 0)) (hY : IsAngularHarmonicMode ℓ Y) :
    maxwellDensityDiv f (axialPotential ψ Y) x 2 =
      ((x 1 ^ 2 * Real.sin (x 2) : ℝ) : ℂ)⁻¹ * deriv (fun φ' ↦ Y (x 2) φ') (x 3) *
        (-((f (x 1) : ℂ)⁻¹) * deriv (fun s ↦ deriv (fun u ↦ ψ (x 1) u) s) (x 0) +
          deriv (fun ρ ↦ (f ρ : ℂ) * deriv (fun u ↦ ψ u (x 0)) ρ) (x 1) -
          (((ℓ : ℝ) * ((ℓ : ℝ) + 1) / x 1 ^ 2 : ℝ) : ℂ) * ψ (x 1) (x 0)) := by
  have hx' := mem_staticSphericalSet_iff.mp hx; obtain ⟨hxr, hxs, _⟩ := static_ofReal_ne hx
  obtain ⟨h02, _, h12, _, h32⟩ := axialPotential_partials_nhds hx'.2.2 hψ hY
  have hV2d := (diff_axialAng hx'.2.2 (x 3) hY).1
  let u2 : ℝ → ℝ → ℂ := fun r' s' ↦ -((ℓ : ℂ) * ((ℓ : ℂ) + 1)) * ψ r' s'
  have h12' := h12.mono fun y hy ↦ (congrArg ((f (y 1) : ℂ) * ·) hy).trans (mul_assoc _ _ _).symm
  have h3sub : (fun y ↦ partialCoord (fun z ↦ axialPotential ψ Y z 2) 3 y -
      partialCoord (fun z ↦ axialPotential ψ Y z 3) 2 y) =ᶠ[𝓝 x]
      fun y ↦ u2 (y 1) (y 0) * ((Real.sin (y 2) : ℂ) * Y (y 2) (y 3)) :=
    h32.mono fun _ hy ↦ by dsimp only [u2]; rw [hy]; ring
  rw [maxwellDensityDiv_two_tr_aux hx hf (((diff_rt (diff_rt_snd hψ)).fun_mul
      (diff_ang hV2d)).congr_of_eventuallyEq h02) (((diff_rt (diff_rt_fst hψ)).fun_mul
      (diff_ang hV2d)).congr_of_eventuallyEq h12) (((diff_rt ((hψ.differentiableAt
      two_ne_zero).const_mul _)).fun_mul (diff_ang (differentiableAt_sin_mul_angularHarmonic
      hx'.2.2 hY))).congr_of_eventuallyEq h3sub) (axialPotential_zero ψ Y)
      (axialPotential_one ψ Y),
    partialCoord_congr_eventuallyEq h02, partialCoord_congr_eventuallyEq h12',
    partialCoord_congr_eventuallyEq h3sub, (partialCoord_sep (diff_rt_snd hψ) hV2d).1,
    (partialCoord_sep (u := fun r' s' ↦ (f r' : ℂ) * deriv (fun ρ ↦ ψ ρ s') r')
      ((diff_prod_f hf).fun_mul (diff_rt_fst hψ)) hV2d).2.1,
    (partialCoord_sep (u := u2) ((hψ.differentiableAt two_ne_zero).const_mul _)
      (differentiableAt_sin_mul_angularHarmonic hx'.2.2 hY)).2.2.2, deriv_const_mul_field]
  simp only [axialAngTwo, u2, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]; field_simp [hxs, hxr]; ring

/-- Exact factorization of the azimuthal ($\nu = \phi$) Maxwell equation for
`axialPotential ψ Y` in terms of $\partial_\theta Y$ and the repaired Eq. (2.9)
master operator. -/
theorem maxwellDensityDiv_axialPotential_three
    {f : ℝ → ℝ} {ψ Y : ℝ → ℝ → ℂ} {ℓ : ℕ} {x : Fin 4 → ℝ}
    (hx : x ∈ staticSphericalSet f) (hf : DifferentiableAt ℝ f (x 1))
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (x 1, x 0)) (hY : IsAngularHarmonicMode ℓ Y) :
    maxwellDensityDiv f (axialPotential ψ Y) x 3 =
      -((x 1 ^ 2 * Real.sin (x 2) : ℝ) : ℂ)⁻¹ * deriv (fun θ' ↦ Y θ' (x 3)) (x 2) *
        (-((f (x 1) : ℂ)⁻¹) * deriv (fun s ↦ deriv (fun u ↦ ψ (x 1) u) s) (x 0) +
          deriv (fun ρ ↦ (f ρ : ℂ) * deriv (fun u ↦ ψ u (x 0)) ρ) (x 1) -
          (((ℓ : ℝ) * ((ℓ : ℝ) + 1) / x 1 ^ 2 : ℝ) : ℂ) * ψ (x 1) (x 0)) := by
  have hx' := mem_staticSphericalSet_iff.mp hx; obtain ⟨hxr, hxs, _⟩ := static_ofReal_ne hx
  obtain ⟨_, h03, _, h13, h32⟩ := axialPotential_partials_nhds hx'.2.2 hψ hY
  have hV3d := (diff_axialAng hx'.2.2 (x 3) hY).2
  have h2u_d := (diff_prod_f ((differentiableAt_const (𝕜 := ℝ) ((ℓ : ℝ) * ((ℓ : ℝ) + 1))).fun_div
    ((differentiableAt_id (𝕜 := ℝ)).fun_pow 2) (pow_ne_zero 2 hx'.1.ne'))).fun_mul
    (hψ.differentiableAt two_ne_zero)
  have h13' := h13.mono fun y hy ↦ (congrArg ((f (y 1) : ℂ) * ·) hy).trans (mul_assoc _ _ _).symm
  have h2eq : (fun y ↦ ((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ)⁻¹ * (partialCoord (fun z ↦
      axialPotential ψ Y z 3) 2 y - partialCoord (fun z ↦ axialPotential ψ Y z 2) 3 y)) =ᶠ[𝓝 x]
      fun y ↦ ((((ℓ : ℝ) * ((ℓ : ℝ) + 1) / y 1 ^ 2 : ℝ) : ℂ) * ψ (y 1) (y 0)) *
        Y (y 2) (y 3) := by
    filter_upwards [staticSphericalSet_mem_nhds hx hf, h32] with y hy hy32
    obtain ⟨hrC, hsinC, _⟩ := static_ofReal_ne hy
    simp only [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_pow]; field_simp [hrC, hsinC]; linear_combination -hy32
  rw [maxwellDensityDiv_three_tr_aux hx hf (((diff_rt (diff_rt_snd hψ)).fun_mul
      (diff_ang hV3d)).congr_of_eventuallyEq h03) (((diff_rt (diff_rt_fst hψ)).fun_mul
      (diff_ang hV3d)).congr_of_eventuallyEq h13) (axialPotential_zero ψ Y)
      (axialPotential_one ψ Y), partialCoord_congr_eventuallyEq h03,
    partialCoord_congr_eventuallyEq h13', partialCoord_congr_eventuallyEq h2eq,
    (partialCoord_sep (diff_rt_snd hψ) hV3d).1, (partialCoord_sep (u := fun r' s' ↦
      (f r' : ℂ) * deriv (fun ρ ↦ ψ ρ s') r') ((diff_prod_f hf).fun_mul (diff_rt_fst hψ))
      hV3d).2.1, (partialCoord_sep (u := fun r' s' ↦ (((ℓ : ℝ) * ((ℓ : ℝ) + 1) / r' ^ 2 : ℝ) : ℂ)
      * ψ r' s') h2u_d ((((isAngularHarmonicMode_iff ℓ Y).mp hY).1 (x 2) hx'.2.2
      (x 3)).differentiableAt two_ne_zero)).2.2.1]
  simp only [axialAngThree, Complex.ofReal_mul, Complex.ofReal_pow]; field_simp [hxs, hxr]; ring

/-- **Axial Maxwell reduction theorem** (Eqs. (2.8)--(2.9)): for any angular harmonic mode $Y$ of
degree $\ell$ and any $C^2$ master field $\psi(r, t)$ solving `axialMasterPDE f ℓ ψ r t`, the
axial potential `axialPotential ψ Y` satisfies the curved-spacetime source-free Maxwell equations
at `(t, r, θ, φ)`. -/
theorem axialPotential_satisfiesMaxwellEquations
    {f : ℝ → ℝ} {ψ Y : ℝ → ℝ → ℂ} {ℓ : ℕ} {t r θ φ : ℝ}
    (hr : 0 < r) (hf_pos : 0 < f r) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi)
    (hf : DifferentiableAt ℝ f r) (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (r, t))
    (hY : IsAngularHarmonicMode ℓ Y) (hPDE : axialMasterPDE f ℓ ψ r t) :
    SatisfiesMaxwellEquations f (axialPotential ψ Y) ![t, r, θ, φ] := by
  have hx := (mem_staticSphericalSet_iff (x := ![t, r, θ, φ])).mpr ⟨hr, hf_pos, hθ⟩
  have hPDE' := (axialMasterPDE_iff f ℓ ψ r t).mp hPDE
  rw [satisfiesMaxwellEquations_iff]; intro ν; fin_cases ν <;> dsimp <;> first
    | exact maxwellDensityDiv_axialPotential_zero hx hf hψ hY
    | exact maxwellDensityDiv_axialPotential_one hx hf hψ hY
    | rw [maxwellDensityDiv_axialPotential_two hx hf hψ hY]
    | rw [maxwellDensityDiv_axialPotential_three hx hf hψ hY]
  all_goals simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hPDE', mul_zero]

/-- If the angular gradient $(\partial_\theta Y, \partial_\phi Y)$ is nonzero at $(\theta, \phi)$,
then `axialPotential ψ Y` satisfies the Maxwell equations iff `axialMasterPDE f ℓ ψ r t`
holds. -/
theorem axialPotential_satisfiesMaxwellEquations_iff
    {f : ℝ → ℝ} {ψ Y : ℝ → ℝ → ℂ} {ℓ : ℕ} {t r θ φ : ℝ}
    (hr : 0 < r) (hf_pos : 0 < f r) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi)
    (hf : DifferentiableAt ℝ f r) (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (r, t))
    (hY : IsAngularHarmonicMode ℓ Y)
    (hgrad : deriv (fun φ' ↦ Y θ φ') φ ≠ 0 ∨ deriv (fun θ' ↦ Y θ' φ) θ ≠ 0) :
    SatisfiesMaxwellEquations f (axialPotential ψ Y) ![t, r, θ, φ] ↔
      axialMasterPDE f ℓ ψ r t := by
  refine ⟨fun hmax ↦ ?_, axialPotential_satisfiesMaxwellEquations hr hf_pos hθ hf hψ hY⟩
  have hx := (mem_staticSphericalSet_iff (x := ![t, r, θ, φ])).mpr ⟨hr, hf_pos, hθ⟩
  have hmax' := (satisfiesMaxwellEquations_iff _ _ _).mp hmax
  have hs := (Real.sin_pos_of_mem_Ioo hθ).ne'
  rw [axialMasterPDE_iff]; rcases hgrad with hφ | hθd
  · exact (mul_eq_zero.mp ((maxwellDensityDiv_axialPotential_two hx hf hψ hY).symm.trans
      (hmax' 2))).resolve_left (by simp [-Complex.ofReal_sin, hr.ne', hs, hφ])
  · exact (mul_eq_zero.mp ((maxwellDensityDiv_axialPotential_three hx hf hψ hY).symm.trans
      (hmax' 3))).resolve_left (by simp [-Complex.ofReal_sin, hr.ne', hs, hθd])

/-- **Axial radial ODE** (Eq. (2.10)) after harmonic time separation $\psi(r, t) = e^{-i\omega t}
R(r)$: $\left(\partial_r^2 + \frac{f'(r)}{f(r)}\partial_r + \frac{\omega^2}{f(r)^2} -
\frac{\ell(\ell+1)}{r^2 f(r)}\right) R(r) = 0$. -/
def axialRadialODE (f : ℝ → ℝ) (ℓ : ℕ) (ω : ℝ) (ψ : ℝ → ℂ) (r : ℝ) : Prop :=
  deriv (deriv ψ) r + ((deriv f r / f r : ℝ) : ℂ) * deriv ψ r +
    (((ω ^ 2 / f r ^ 2 - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / (r ^ 2 * f r) : ℝ) : ℂ)) * ψ r = 0

theorem axialRadialODE_def (f : ℝ → ℝ) (ℓ : ℕ) (ω : ℝ) (ψ : ℝ → ℂ) (r : ℝ) :
    axialRadialODE f ℓ ω ψ r = (deriv (deriv ψ) r + ((deriv f r / f r : ℝ) : ℂ) * deriv ψ r +
      (((ω ^ 2 / f r ^ 2 - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / (r ^ 2 * f r) : ℝ) : ℂ)) * ψ r = 0) := by
  rfl

@[simp, grind =]
theorem axialRadialODE_iff (f : ℝ → ℝ) (ℓ : ℕ) (ω : ℝ) (ψ : ℝ → ℂ) (r : ℝ) :
    axialRadialODE f ℓ ω ψ r ↔ deriv (deriv ψ) r + ((deriv f r / f r : ℝ) : ℂ) * deriv ψ r +
      (((ω ^ 2 / f r ^ 2 - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / (r ^ 2 * f r) : ℝ) : ℂ)) * ψ r = 0 := by
  rw [axialRadialODE_def]

private lemma harmonic_time_second_deriv (ω t : ℝ) (c : ℂ) :
    deriv (fun s : ℝ ↦ deriv (fun u : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (u : ℂ)) * c) s) t =
      -((ω : ℂ) ^ 2) * (Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) * c) := by
  have hd (s : ℝ) : HasDerivAt (fun u : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (u : ℂ)))
      (Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) * (-Complex.I * (ω : ℂ))) s := by
    simpa [mul_assoc] using
      ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-Complex.I * (ω : ℂ))).cexp
  rw [show (fun s : ℝ ↦ deriv (fun u : ℝ ↦ Complex.exp (-Complex.I * (ω : ℂ) * (u : ℂ)) * c) s) =
      fun s : ℝ ↦ (-Complex.I * (ω : ℂ) * c) * Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) from
      funext fun s ↦ by rw [((hd s).mul_const c).deriv]; ring, ((hd t).const_mul _).deriv]
  linear_combination ((ω : ℂ) ^ 2 * (Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) * c)) *
    Complex.I_sq

/-- Product-rule expansion of $\partial_r(f(r)\,\partial_r R(r))$ at a point where $f$ is
differentiable and $R$ is $C^2$. -/
theorem deriv_lapse_mul_deriv {f : ℝ → ℝ} {R : ℝ → ℂ} {r : ℝ}
    (hf : DifferentiableAt ℝ f r) (hR : ContDiffAt ℝ 2 R r) :
    deriv (fun ρ ↦ (f ρ : ℂ) * deriv R ρ) r =
      ((deriv f r : ℝ) : ℂ) * deriv R r + (f r : ℂ) * deriv (deriv R) r :=
  (hf.hasDerivAt.ofReal_comp.mul (cd_two_deriv_props hR).2.hasDerivAt).deriv

/-- Algebraic identity relating $f(r)$ times the `axialRadialODE` expression to the
self-adjoint radial operator $\partial_r(f(r)\,\partial_r B(r)) +
(\omega^2 / f(r) - \ell(\ell+1)/r^2) B(r)$. -/
theorem lapse_mul_axialRadialODE_eq {f : ℝ → ℝ} {B : ℝ → ℂ} {ℓ : ℕ} {ω r : ℝ} (hf0 : f r ≠ 0)
    (hf : DifferentiableAt ℝ f r) (hB : ContDiffAt ℝ 2 B r) :
    (f r : ℂ) * (deriv (deriv B) r + ((deriv f r / f r : ℝ) : ℂ) * deriv B r +
        (((ω ^ 2 / f r ^ 2 - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / (r ^ 2 * f r) : ℝ) : ℂ)) * B r) =
      deriv (fun ρ ↦ (f ρ : ℂ) * deriv B ρ) r +
        (((ω ^ 2 / f r - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 : ℝ) : ℂ)) * B r := by
  rw [deriv_lapse_mul_deriv hf hB]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hf0]
  ring

/-- **Harmonic reduction of the axial master PDE** (Eq. (2.9) $\leftrightarrow$ Eq. (2.10)):
for $f(r) \neq 0$, $f$ differentiable at $r$, and $R \in C^2$ near $r$,
$\psi(r, t) = e^{-i\omega t} R(r)$ solves `axialMasterPDE f ℓ ψ r t` iff
`axialRadialODE f ℓ ω R r` holds. -/
theorem axialMasterPDE_harmonic_iff
    {f : ℝ → ℝ} {R : ℝ → ℂ} {ℓ : ℕ} {ω r t : ℝ}
    (hf0 : f r ≠ 0) (hf : DifferentiableAt ℝ f r) (hR : ContDiffAt ℝ 2 R r) :
    axialMasterPDE f ℓ (fun ρ s ↦ Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) * R ρ) r t ↔
      axialRadialODE f ℓ ω R r := by
  set e : ℂ := Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ))
  have hfr := Complex.ofReal_ne_zero.mpr hf0
  rw [axialMasterPDE_iff, axialRadialODE_iff, harmonic_time_second_deriv,
    show (fun ρ ↦ (f ρ : ℂ) * deriv (fun u ↦ e * R u) ρ) =
      fun ρ ↦ e * ((f ρ : ℂ) * deriv R ρ) from
      funext fun _ ↦ by rw [deriv_const_mul_field]; ring,
    deriv_const_mul_field, deriv_lapse_mul_deriv hf hR]
  exact (iff_zero_of_mul_ne (c := e * (f r : ℂ)) (mul_ne_zero (Complex.exp_ne_zero _) hfr)
    (by dsimp only [e]; push_cast; field_simp [hfr]; ring)).symm

/-- Differentiability of every field-strength component `fieldStrength (axialPotential ψ Y) _ μ ν`
at `x` from `C^2` regularity of `ψ` and `IsAngularHarmonicMode ℓ Y` (without `C^3` on `Y`). -/
theorem differentiableAt_fieldStrength_axialPotential
    {ψ Y : ℝ → ℝ → ℂ} {ℓ : ℕ} {x : Fin 4 → ℝ}
    (hxθ : x 2 ∈ Set.Ioo (0 : ℝ) Real.pi)
    (hψ : ContDiffAt ℝ 2 (Function.uncurry ψ) (x 1, x 0))
    (hY : IsAngularHarmonicMode ℓ Y) (μ ν : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ fieldStrength (axialPotential ψ Y) y μ ν) x := by
  let A := axialPotential ψ Y
  obtain ⟨h02, h03, h12, h13, h23sub⟩ := axialPotential_partials_nhds hxθ hψ hY
  have hA2 := diff_ang (diff_axialAng hxθ (x 3) hY).1
  have hA3 := diff_ang (diff_axialAng hxθ (x 3) hY).2
  have hψt := diff_rt (diff_rt_snd hψ)
  have hψr := diff_rt (diff_rt_fst hψ)
  have hfs01 : (fun y ↦ fieldStrength A y 0 1) = fun _ ↦ 0 := funext fun y ↦ by
    simp only [fieldStrength_def, A, partialCoord_const_zero (axialPotential_zero ψ Y),
      partialCoord_const_zero (axialPotential_one ψ Y), sub_self]
  have hfs02 : (fun y ↦ fieldStrength A y 0 2) =ᶠ[𝓝 x]
      fun y ↦ deriv (fun s ↦ ψ (y 1) s) (y 0) * axialAngTwo Y (y 2) (y 3) :=
    h02.mono fun y hy ↦ by
      dsimp only
      rw [fieldStrength_def, hy, partialCoord_const_zero (axialPotential_zero ψ Y), sub_zero]
  have hfs03 : (fun y ↦ fieldStrength A y 0 3) =ᶠ[𝓝 x]
      fun y ↦ deriv (fun s ↦ ψ (y 1) s) (y 0) * axialAngThree Y (y 2) (y 3) :=
    h03.mono fun y hy ↦ by
      dsimp only
      rw [fieldStrength_def, hy, partialCoord_const_zero (axialPotential_zero ψ Y), sub_zero]
  have hfs12 : (fun y ↦ fieldStrength A y 1 2) =ᶠ[𝓝 x]
      fun y ↦ deriv (fun ρ ↦ ψ ρ (y 0)) (y 1) * axialAngTwo Y (y 2) (y 3) :=
    h12.mono fun y hy ↦ by
      dsimp only
      rw [fieldStrength_def, hy, partialCoord_const_zero (axialPotential_one ψ Y), sub_zero]
  have hfs13 : (fun y ↦ fieldStrength A y 1 3) =ᶠ[𝓝 x]
      fun y ↦ deriv (fun ρ ↦ ψ ρ (y 0)) (y 1) * axialAngThree Y (y 2) (y 3) :=
    h13.mono fun y hy ↦ by
      dsimp only
      rw [fieldStrength_def, hy, partialCoord_const_zero (axialPotential_one ψ Y), sub_zero]
  have hfs32 : (fun y ↦ fieldStrength A y 3 2) =ᶠ[𝓝 x]
      fun y ↦ (-((ℓ : ℂ) * ((ℓ : ℂ) + 1)) * ψ (y 1) (y 0)) *
        ((Real.sin (y 2) : ℂ) * Y (y 2) (y 3)) :=
    h23sub.mono fun y hy ↦ by dsimp only; rw [fieldStrength_def, hy]; ring
  have d01 : DifferentiableAt ℝ (fun y ↦ fieldStrength A y 0 1) x := by
    rw [hfs01]; exact differentiableAt_const 0
  have d02 : DifferentiableAt ℝ (fun y ↦ fieldStrength A y 0 2) x :=
    (hψt.fun_mul hA2).congr_of_eventuallyEq hfs02
  have d03 : DifferentiableAt ℝ (fun y ↦ fieldStrength A y 0 3) x :=
    (hψt.fun_mul hA3).congr_of_eventuallyEq hfs03
  have d12 : DifferentiableAt ℝ (fun y ↦ fieldStrength A y 1 2) x :=
    (hψr.fun_mul hA2).congr_of_eventuallyEq hfs12
  have d13 : DifferentiableAt ℝ (fun y ↦ fieldStrength A y 1 3) x :=
    (hψr.fun_mul hA3).congr_of_eventuallyEq hfs13
  have d32 : DifferentiableAt ℝ (fun y ↦ fieldStrength A y 3 2) x :=
    (((diff_rt (hψ.differentiableAt two_ne_zero)).const_mul _).fun_mul
      (diff_ang (differentiableAt_sin_mul_angularHarmonic hxθ hY))).congr_of_eventuallyEq hfs32
  have swap {a b : Fin 4} (h : DifferentiableAt ℝ (fun y ↦ fieldStrength A y a b) x) :
      DifferentiableAt ℝ (fun y ↦ fieldStrength A y b a) x := by
    rw [show (fun y ↦ fieldStrength A y b a) = fun y ↦ -fieldStrength A y a b from
      funext fun y ↦ fieldStrength_antisymm A y b a]
    exact h.neg
  fin_cases μ <;> fin_cases ν
  · simp [fieldStrength_self]
  · exact d01
  · exact d02
  · exact d03
  · exact swap d01
  · simp [fieldStrength_self]
  · exact d12
  · exact d13
  · exact swap d02
  · exact swap d12
  · simp [fieldStrength_self]
  · exact swap d32
  · exact swap d03
  · exact swap d13
  · exact d32
  · simp [fieldStrength_self]

end AxialMaster

end Papers.arxiv_2604_07371
