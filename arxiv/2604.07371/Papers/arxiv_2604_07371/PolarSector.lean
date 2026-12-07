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

public import Papers.arxiv_2604_07371.AxialSector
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
# Polar Electromagnetic Perturbation Sector, Gauge Invariance, and Decoupling

Formalizes Subsection 2.2 (Eqs. (2.12)--(2.14)) of Guvendi, Mustafa, Gurtas Dogan, and
Hassanabadi (`arXiv:2604.07371v2`):

* **Polar Maxwell system (Eq. 2.12)**: `polarMaxwellSystem`,
  `maxwellDensityDiv_polarPotential_zero`, `maxwellDensityDiv_polarPotential_one`,
  `maxwellDensityDiv_polarPotential_two`, `maxwellDensityDiv_polarPotential_three`,
  `polarPotential_satisfiesMaxwellEquations`, and `polarPotential_satisfiesMaxwellEquations_iff`.
* **Gauge-invariant master variable & decoupling (Eqs. 2.13--2.14)**: `polarMasterVar`,
  `polarPotential_gauge_shift`, `polarGauge_dtK_sub_Q₁`, `polarGauge_drK_sub_Q₂`,
  `polarMasterVar_gauge_invariant`, `polarFirstOrderSystem`,
  `polarFirstOrderSystem_gauge_invariant`, `polarMaxwellSystem_gauge_invariant`,
  `polarFirstOrderSystem_iff_polarMaxwell_temporal_radial`,
  `polarFirstOrderSystem_implies_polarMaxwell_angular`,
  `polarFirstOrderSystem_implies_polarMaxwellSystem`,
  `polarFirstOrderSystem_decouples_to_axialMasterPDE`,
  `polarMaxwellSystem_decouples_to_axialMasterPDE`, `polarRadialODE`,
  `axialRadialODE_iff_polarRadialODE`, and `axialMasterPDE_harmonic_polar_iff`.

## Main declarations

* `polarMaxwellSystem`, `maxwellDensityDiv_polarPotential_zero`,
  `maxwellDensityDiv_polarPotential_one`, `maxwellDensityDiv_polarPotential_two`,
  `maxwellDensityDiv_polarPotential_three`, `polarPotential_satisfiesMaxwellEquations`,
  `polarPotential_satisfiesMaxwellEquations_iff`.
* `polarMasterVar`, `polarPotential_gauge_shift`, `polarGauge_dtK_sub_Q₁`,
  `polarGauge_drK_sub_Q₂`, `polarMasterVar_gauge_invariant`, `polarFirstOrderSystem`,
  `polarFirstOrderSystem_gauge_invariant`, `polarMaxwellSystem_gauge_invariant`.
* `polarFirstOrderSystem_iff_polarMaxwell_temporal_radial`,
  `polarFirstOrderSystem_implies_polarMaxwell_angular`,
  `polarFirstOrderSystem_implies_polarMaxwellSystem`,
  `polarFirstOrderSystem_decouples_to_axialMasterPDE`,
  `polarMaxwellSystem_decouples_to_axialMasterPDE`, `polarRadialODE`,
  `axialRadialODE_iff_polarRadialODE`, `axialMasterPDE_harmonic_polar_iff`.

## Source correspondence

Corresponds to `main.tex` Subsection 2.2: Eqs. (2.12)--(2.14)
(L273--329) of `arXiv:2604.07371v2`.

## Formalization Notes

* Eq. (2.14) (L315): source prints $+\frac{\ell(\ell+1)}{r^2}$; decoupling (2.13) gives
  $-\frac{\ell(\ell+1)}{r^2}$, matching `axialRadialODE` and Eq. (2.11).
-/

public section

noncomputable section

open scoped Topology

namespace Papers.arxiv_2604_07371

/-! ### 1. Local Regularity and Mixed-Partial Helpers -/

section PolarCalculusHelpers

private lemma cd_proj_p {n : WithTop ℕ∞} (i : Fin 4) (x : Fin 4 → ℝ) :
    ContDiffAt ℝ n (fun y : Fin 4 → ℝ ↦ y i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 ↦ ℝ) i).contDiff.contDiffAt

private lemma diff_proj_p (i : Fin 4) (x : Fin 4 → ℝ) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ y i) x :=
  (cd_proj_p (n := 1) i x).differentiableAt one_ne_zero

private lemma continuousAt_rt_p (x : Fin 4 → ℝ) :
    ContinuousAt (fun y : Fin 4 → ℝ ↦ (y 1, y 0)) x :=
  (continuous_apply 1).continuousAt.prodMk (continuous_apply 0).continuousAt

private lemma diff_ofReal_p {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) :
    DifferentiableAt ℝ (fun y ↦ (f y : ℂ)) x :=
  Complex.ofRealCLM.differentiableAt.comp x hf

private lemma cd_ang_p {n : WithTop ℕ∞} {Y : ℝ → ℝ → ℂ} {x : Fin 4 → ℝ}
    (hY : ContDiffAt ℝ n (Function.uncurry Y) (x 2, x 3)) :
    ContDiffAt ℝ n (fun y : Fin 4 → ℝ ↦ Y (y 2) (y 3)) x :=
  hY.comp x ((cd_proj_p 2 x).prodMk (cd_proj_p 3 x))

private lemma diff_rt_p {u : ℝ → ℝ → ℂ} {x : Fin 4 → ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (x 1, x 0)) :
    DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ u (y 1) (y 0)) x := by
  have h := hu.comp x ((diff_proj_p 1 x).prodMk (diff_proj_p 0 x))
  exact h

private lemma diff_r_slice_p {u : ℝ → ℝ → ℂ} {r t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (r, t)) :
    DifferentiableAt ℝ (fun ρ ↦ u ρ t) r := by
  have h := hu.comp r ((differentiableAt_id (𝕜 := ℝ)).prodMk (differentiableAt_const t))
  exact h

private lemma diff_t_slice_p {u : ℝ → ℝ → ℂ} {r t : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (r, t)) :
    DifferentiableAt ℝ (fun s ↦ u r s) t := by
  have h := hu.comp t ((differentiableAt_const r).prodMk (differentiableAt_id (𝕜 := ℝ)))
  exact h

private lemma diff_prod_f_p {f : ℝ → ℝ} {r t : ℝ} (hf : DifferentiableAt ℝ f r) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (f p.1 : ℂ)) (r, t) :=
  diff_ofReal_p (hf.comp (r, t) differentiableAt_fst)

private lemma diff_prod_sin_p (θ φ : ℝ) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (Real.sin p.1 : ℂ)) (θ, φ) :=
  diff_ofReal_p (Real.differentiableAt_sin.comp (θ, φ) differentiableAt_fst)

private lemma cd_deriv_rt_fst_p {n : ℕ} {u : ℝ → ℝ → ℂ} {r t : ℝ}
    (hu : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry u) (r, t)) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ deriv (fun ρ ↦ u ρ p.2) p.1) (r, t) :=
  ((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).contDiff.contDiffAt.comp (r, t)
    (hu.fderiv_right (m := (n : WithTop ℕ∞)) (by norm_cast))).congr_of_eventuallyEq <|
    (hu.eventually (by simp)).mono fun p hp ↦ by simpa [Function.comp_def] using
      ((hp.differentiableAt (by positivity)).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv

private lemma cd_deriv_rt_snd_p {n : ℕ} {u : ℝ → ℝ → ℂ} {r t : ℝ}
    (hu : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (Function.uncurry u) (r, t)) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (fun p : ℝ × ℝ ↦ deriv (fun s ↦ u p.1 s) p.2) (r, t) :=
  ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).contDiff.contDiffAt.comp (r, t)
    (hu.fderiv_right (m := (n : WithTop ℕ∞)) (by norm_cast))).congr_of_eventuallyEq <|
    (hu.eventually (by simp)).mono fun p hp ↦ by simpa [Function.comp_def] using
      ((hp.differentiableAt (by positivity)).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv

private lemma diff_rt_fst_p {u : ℝ → ℝ → ℂ} {r t : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (r, t)) :
    DifferentiableAt ℝ (Function.uncurry fun ρ s ↦ deriv (fun v ↦ u v s) ρ) (r, t) :=
  (cd_deriv_rt_fst_p (n := 1) hu).differentiableAt one_ne_zero

private lemma diff_rt_snd_p {u : ℝ → ℝ → ℂ} {r t : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (r, t)) :
    DifferentiableAt ℝ (Function.uncurry fun ρ s ↦ deriv (fun v ↦ u ρ v) s) (r, t) :=
  (cd_deriv_rt_snd_p (n := 1) hu).differentiableAt one_ne_zero

private lemma diff_deriv_rt_p {u : ℝ → ℝ → ℂ} {a b : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (a, b)) :
    DifferentiableAt ℝ (fun ρ ↦ deriv (fun s ↦ u s b) ρ) a ∧
    DifferentiableAt ℝ (fun s ↦ deriv (fun v ↦ u a v) s) b ∧
    DifferentiableAt ℝ (fun s ↦ deriv (fun ρ ↦ u ρ s) a) b ∧
    DifferentiableAt ℝ (fun ρ ↦ deriv (fun s ↦ u ρ s) b) a :=
  ⟨diff_r_slice_p (u := fun ρ s ↦ deriv (fun v ↦ u v s) ρ) (diff_rt_fst_p hu),
   diff_t_slice_p (u := fun ρ s ↦ deriv (fun v ↦ u ρ v) s) (diff_rt_snd_p hu),
   diff_t_slice_p (u := fun ρ s ↦ deriv (fun v ↦ u v s) ρ) (diff_rt_fst_p hu),
   diff_r_slice_p (u := fun ρ s ↦ deriv (fun v ↦ u ρ v) s) (diff_rt_snd_p hu)⟩

private lemma deriv_rt_comm_p {u : ℝ → ℝ → ℂ} {r t : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (r, t)) :
    deriv (fun ρ ↦ deriv (fun s ↦ u ρ s) t) r = deriv (fun s ↦ deriv (fun ρ ↦ u ρ s) r) t := by
  let x : Fin 4 → ℝ := ![t, r, 0, 0]
  have hcomm := partialCoord_comm (show ContDiffAt ℝ 2 (fun y ↦ u (y 1) (y 0)) x from
    hu.comp x ((cd_proj_p 1 x).prodMk (cd_proj_p 0 x))) 1 0
  have hev := ((continuousAt_rt_p x).tendsto.eventually (hu.eventually (by simp))).mono fun _ h ↦
    partialCoord_rt (h.differentiableAt two_ne_zero)
  have h01 := partialCoord_rt (x := x) (diff_rt_snd_p hu)
  have h10 := partialCoord_rt (x := x) (diff_rt_fst_p hu)
  rw [partialCoord_congr_eventuallyEq (hev.mono fun _ h ↦ h.1),
    partialCoord_congr_eventuallyEq (hev.mono fun _ h ↦ h.2.1)] at hcomm
  rw [h01.2.1, h10.1] at hcomm
  simpa [x] using hcomm

end PolarCalculusHelpers

/-! ### 2. Polar Maxwell System and Gauge Invariance (Eqs. 2.12--2.14) -/

section PolarSector

/-- Coupled **polar Maxwell PDE system** (Eq. (2.12)) for $(Q_1, Q_2, K)$. -/
def polarMaxwellSystem (f : ℝ → ℝ) (ℓ : ℕ) (Q₁ Q₂ K : ℝ → ℝ → ℂ) (r t : ℝ) : Prop :=
  (deriv (fun ρ : ℝ ↦ ((ρ : ℂ) ^ 2) *
      (deriv (fun u ↦ Q₁ u t) ρ - deriv (fun u ↦ Q₂ ρ u) t)) r +
    (((ℓ : ℝ) * ((ℓ : ℝ) + 1) / f r : ℝ) : ℂ) * (deriv (fun s ↦ K r s) t - Q₁ r t) = 0) ∧
  (-deriv (fun s : ℝ ↦ deriv (fun u ↦ Q₂ r u) s - deriv (fun u ↦ Q₁ u s) r) t +
    (((f r * (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 : ℝ) : ℂ)) *
      (deriv (fun ρ ↦ K ρ t) r - Q₂ r t) = 0) ∧
  (deriv (fun s : ℝ ↦ Q₁ r s - deriv (fun u ↦ K r u) s) t +
    (f r : ℂ) * deriv (fun ρ ↦ (f ρ : ℂ) * (deriv (fun u ↦ K u t) ρ - Q₂ ρ t)) r = 0)

theorem polarMaxwellSystem_def (f : ℝ → ℝ) (ℓ : ℕ) (Q₁ Q₂ K : ℝ → ℝ → ℂ) (r t : ℝ) :
    polarMaxwellSystem f ℓ Q₁ Q₂ K r t =
      ((deriv (fun ρ : ℝ ↦ ((ρ : ℂ) ^ 2) * (deriv (fun u ↦ Q₁ u t) ρ -
          deriv (fun u ↦ Q₂ ρ u) t)) r + (((ℓ : ℝ) * ((ℓ : ℝ) + 1) / f r : ℝ) : ℂ) *
            (deriv (fun s ↦ K r s) t - Q₁ r t) = 0) ∧
      (-deriv (fun s : ℝ ↦ deriv (fun u ↦ Q₂ r u) s - deriv (fun u ↦ Q₁ u s) r) t +
        (((f r * (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 : ℝ) : ℂ)) *
          (deriv (fun ρ ↦ K ρ t) r - Q₂ r t) = 0) ∧
      (deriv (fun s : ℝ ↦ Q₁ r s - deriv (fun u ↦ K r u) s) t + (f r : ℂ) *
        deriv (fun ρ ↦ (f ρ : ℂ) * (deriv (fun u ↦ K u t) ρ - Q₂ ρ t)) r = 0)) := by rfl

@[simp, grind =]
theorem polarMaxwellSystem_iff (f : ℝ → ℝ) (ℓ : ℕ) (Q₁ Q₂ K : ℝ → ℝ → ℂ) (r t : ℝ) :
    polarMaxwellSystem f ℓ Q₁ Q₂ K r t ↔
      (deriv (fun ρ : ℝ ↦ ((ρ : ℂ) ^ 2) * (deriv (fun u ↦ Q₁ u t) ρ -
          deriv (fun u ↦ Q₂ ρ u) t)) r + (((ℓ : ℝ) * ((ℓ : ℝ) + 1) / f r : ℝ) : ℂ) *
            (deriv (fun s ↦ K r s) t - Q₁ r t) = 0) ∧
      (-deriv (fun s : ℝ ↦ deriv (fun u ↦ Q₂ r u) s - deriv (fun u ↦ Q₁ u s) r) t +
        (((f r * (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 : ℝ) : ℂ)) *
          (deriv (fun ρ ↦ K ρ t) r - Q₂ r t) = 0) ∧
      (deriv (fun s : ℝ ↦ Q₁ r s - deriv (fun u ↦ K r u) s) t + (f r : ℂ) *
        deriv (fun ρ ↦ (f ρ : ℂ) * (deriv (fun u ↦ K u t) ρ - Q₂ ρ t)) r = 0) := by
  rw [polarMaxwellSystem_def]

private def polarAngTwo (Y : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ := deriv (fun θ' ↦ Y θ' φ) θ
private def polarAngThree (Y : ℝ → ℝ → ℂ) (θ φ : ℝ) : ℂ := deriv (fun φ' ↦ Y θ φ') φ

private lemma diff_polarAng {Y : ℝ → ℝ → ℂ} {ℓ : ℕ} {θ : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi)
    (φ : ℝ) (hY : IsAngularHarmonicMode ℓ Y) :
    DifferentiableAt ℝ (Function.uncurry (polarAngTwo Y)) (θ, φ) ∧
    DifferentiableAt ℝ (Function.uncurry (polarAngThree Y)) (θ, φ) :=
  have h := ((isAngularHarmonicMode_iff ℓ Y).mp hY).1 θ hθ φ
  ⟨diff_rt_fst_p h, diff_rt_snd_p h⟩

private lemma polarPotential_fieldStrength_nhds {Q₁ Q₂ K Y : ℝ → ℝ → ℂ} {ℓ : ℕ} {x : Fin 4 → ℝ}
    (hxθ : x 2 ∈ Set.Ioo (0 : ℝ) Real.pi)
    (hQ₁ : ContDiffAt ℝ 2 (Function.uncurry Q₁) (x 1, x 0))
    (hQ₂ : ContDiffAt ℝ 2 (Function.uncurry Q₂) (x 1, x 0))
    (hK : ContDiffAt ℝ 2 (Function.uncurry K) (x 1, x 0)) (hY : IsAngularHarmonicMode ℓ Y) :
    let A := polarPotential Q₁ Q₂ K Y
    ∀ᶠ y in 𝓝 x, fieldStrength A y 1 0 = (deriv (fun u ↦ Q₁ u (y 0)) (y 1) -
        deriv (fun u ↦ Q₂ (y 1) u) (y 0)) * Y (y 2) (y 3) ∧
      fieldStrength A y 2 0 = (Q₁ (y 1) (y 0) - deriv (fun s ↦ K (y 1) s) (y 0)) *
        polarAngTwo Y (y 2) (y 3) ∧
      fieldStrength A y 3 0 = (Q₁ (y 1) (y 0) - deriv (fun s ↦ K (y 1) s) (y 0)) *
        polarAngThree Y (y 2) (y 3) ∧
      fieldStrength A y 2 1 = (Q₂ (y 1) (y 0) - deriv (fun ρ ↦ K ρ (y 0)) (y 1)) *
        polarAngTwo Y (y 2) (y 3) ∧
      fieldStrength A y 3 1 = (Q₂ (y 1) (y 0) - deriv (fun ρ ↦ K ρ (y 0)) (y 1)) *
        polarAngThree Y (y 2) (y 3) ∧ fieldStrength A y 3 2 = 0 := by
  intro A; have hY' := (isAngularHarmonicMode_iff ℓ Y).mp hY
  let rt := (continuousAt_rt_p x).tendsto
  have hA0 := funext (polarPotential_zero Q₁ Q₂ K Y)
  have hA1 := funext (polarPotential_one Q₁ Q₂ K Y)
  have hA2 : (fun z ↦ A z 2) = fun z ↦ K (z 1) (z 0) * polarAngTwo Y (z 2) (z 3) :=
    funext (polarPotential_two Q₁ Q₂ K Y)
  have hA3 : (fun z ↦ A z 3) = fun z ↦ K (z 1) (z 0) * polarAngThree Y (z 2) (z 3) :=
    funext (polarPotential_three Q₁ Q₂ K Y)
  obtain ⟨hg2, hg3⟩ := partialCoord_ang_nhds hxθ hY
  filter_upwards [rt.eventually (hQ₁.eventually (by simp)), rt.eventually (hQ₂.eventually
    (by simp)), rt.eventually (hK.eventually (by simp)), ((continuous_apply 2).continuousAt
    (x := x)).tendsto.eventually (isOpen_Ioo.eventually_mem hxθ), (hg2.mono fun z hz ↦
    (polarPotential_two Q₁ Q₂ K Y z).trans (congrArg _ hz.symm)).eventually_nhds, (hg3.mono
    fun z hz ↦ (polarPotential_three Q₁ Q₂ K Y z).trans (congrArg _ hz.symm)).eventually_nhds]
    with y h1 h2 hk hyθ ha2 ha3
  have hYy := hY'.1 (y 2) hyθ (y 3); have hKd := hk.differentiableAt two_ne_zero
  have hYd := hYy.differentiableAt two_ne_zero
  have hS1 := partialCoord_sep (h1.differentiableAt two_ne_zero) hYd
  have hS2 := partialCoord_sep (h2.differentiableAt two_ne_zero) hYd
  have hSK2 := partialCoord_sep hKd (diff_polarAng hyθ (y 3) hY).1
  have hSK3 := partialCoord_sep hKd (diff_polarAng hyθ (y 3) hY).2
  simp only [fieldStrength_def]
  refine ⟨by rw [hA0, hA1, hS1.2.1, hS2.1]; ring,
    by rw [hA0, hA2, hS1.2.2.1, hSK2.1]; dsimp [polarAngTwo]; ring,
    by rw [hA0, hA3, hS1.2.2.2, hSK3.1]; dsimp [polarAngThree]; ring,
    by rw [hA1, hA2, hS2.2.2.1, hSK2.2.1]; dsimp [polarAngTwo]; ring,
    by rw [hA1, hA3, hS2.2.2.2, hSK3.2.1]; dsimp [polarAngThree]; ring, ?_⟩
  rw [partialCoord_congr_eventuallyEq ha2, partialCoord_congr_eventuallyEq ha3,
    partialCoord_mul_of_zero (diff_rt_p hKd) (differentiableAt_partialCoord_of_contDiffAt
      (cd_ang_p hYy) 2) (partialCoord_rt hKd).2.2.2,
    partialCoord_mul_of_zero (diff_rt_p hKd) (differentiableAt_partialCoord_of_contDiffAt
      (cd_ang_p hYy) 3) (partialCoord_rt hKd).2.2.1,
    partialCoord_comm (cd_ang_p hYy) 3 2, sub_self]

private lemma maxwellDensityDiv_polarPotential_tr_aux {f : ℝ → ℝ} {Q₁ Q₂ K Y : ℝ → ℝ → ℂ}
    {ℓ : ℕ} {x : Fin 4 → ℝ} {ν μ_rt : Fin 4} {u c : ℝ → ℝ → ℂ} (hx : x ∈ staticSphericalSet f)
    (hf : DifferentiableAt ℝ f (x 1)) (hQ₁ : ContDiffAt ℝ 2 (Function.uncurry Q₁) (x 1, x 0))
    (hQ₂ : ContDiffAt ℝ 2 (Function.uncurry Q₂) (x 1, x 0))
    (hK : ContDiffAt ℝ 2 (Function.uncurry K) (x 1, x 0)) (hY : IsAngularHarmonicMode ℓ Y)
    (hνμ : (ν = 0 ∧ μ_rt = 1 ∧ u = (fun (ρ s : ℝ) ↦ ((ρ : ℂ) ^ 2) *
        (deriv (fun w ↦ Q₁ w s) ρ - deriv (fun w ↦ Q₂ ρ w) s)) ∧ c = fun ρ s ↦
        (f ρ : ℂ)⁻¹ * (deriv (fun w ↦ K ρ w) s - Q₁ ρ s)) ∨
      (ν = 1 ∧ μ_rt = 0 ∧ u = (fun (ρ s : ℝ) ↦ ((ρ : ℂ) ^ 2) * (deriv (fun w ↦ Q₂ ρ w) s -
        deriv (fun w ↦ Q₁ w s) ρ)) ∧ c = fun ρ s ↦
        -(f ρ : ℂ) * (deriv (fun w ↦ K w s) ρ - Q₂ ρ s))) :
    maxwellDensityDiv f (polarPotential Q₁ Q₂ K Y) x ν =
      ((x 1 ^ 2 * Real.sin (x 2) : ℝ) : ℂ)⁻¹ * (-partialCoord (fun y ↦ u (y 1) (y 0) *
          ((Real.sin (y 2) : ℂ) * Y (y 2) (y 3))) μ_rt x -
        ((ℓ : ℂ) * ((ℓ : ℂ) + 1)) * (Real.sin (x 2) : ℂ) * c (x 1) (x 0) * Y (x 2) (x 3)) := by
  have hx' := mem_staticSphericalSet_iff.mp hx; obtain ⟨_, _, hfr⟩ := static_ofReal_ne hx
  obtain ⟨hg2, hg3⟩ := partialCoord_ang_nhds hx'.2.2 hY
  have h23u : ∀ᶠ y in 𝓝 x, (((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) * contravariantField f
        (polarPotential Q₁ Q₂ K Y) y 2 ν = c (y 1) (y 0) * ((Real.sin (y 2) : ℂ) *
          partialCoord (fun w ↦ Y (w 2) (w 3)) 2 y)) ∧
      (((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) * contravariantField f (polarPotential Q₁ Q₂ K Y)
        y 3 ν = c (y 1) (y 0) * ((Real.sin (y 2) : ℂ)⁻¹ * partialCoord (fun w ↦ Y (w 2) (w 3))
          3 y)) ∧
      (((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) * contravariantField f (polarPotential Q₁ Q₂ K Y)
        y μ_rt ν = (-1 : ℂ) * (u (y 1) (y 0) * ((Real.sin (y 2) : ℂ) * Y (y 2) (y 3)))) := by
    filter_upwards [staticSphericalSet_mem_nhds hx hf,
      polarPotential_fieldStrength_nhds hx'.2.2 hQ₁ hQ₂ hK hY, hg2, hg3] with y hy hyF hgy2 hgy3
    obtain ⟨hrC, hsinC, hfrC⟩ := static_ofReal_ne hy
    rcases hνμ with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
    · simp only [contravariantField_apply, staticInvMetricMatrix_00, staticInvMetricMatrix_11,
        staticInvMetricMatrix_22, staticInvMetricMatrix_33, hgy2, hgy3, Complex.ofReal_mul,
        Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_neg]
      try rw [fieldStrength_antisymm _ y 0 1]
      simp only [hyF.1, hyF.2.1, hyF.2.2.1, hyF.2.2.2.1, hyF.2.2.2.2.1, polarAngTwo,
        polarAngThree]
      exact ⟨by field_simp [hrC]; ring, by field_simp [hrC, hsinC]; ring, by
        first | (field_simp [hrC, hsinC, hfrC]; done) | (field_simp [hrC, hsinC, hfrC]; ring)⟩
  have hcd : DifferentiableAt ℝ (Function.uncurry c) (x 1, x 0) := by
    rcases hνμ with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · exact ((diff_prod_f_p hf).fun_inv hfr).fun_mul
        ((diff_rt_snd_p hK).fun_sub (hQ₁.differentiableAt two_ne_zero))
    · exact (diff_prod_f_p hf).fun_neg.fun_mul
        ((diff_rt_fst_p hK).fun_sub (hQ₂.differentiableAt two_ne_zero))
  rw [maxwellDensityDiv_def, Fin.sum_univ_four]
  rcases hνμ with ⟨rfl, rfl, _, _⟩ | ⟨rfl, rfl, _, _⟩ <;>
  · rw [contravariant_diag_zero, partialCoord_const]; simp only [zero_add, add_zero, add_assoc]
    rw [partialCoord_congr_eventuallyEq (h23u.mono fun _ h ↦ h.2.2), partialCoord_const_mul (-1),
      partialCoord_congr_eventuallyEq (h23u.mono fun _ h ↦ h.1),
      partialCoord_congr_eventuallyEq (h23u.mono fun _ h ↦ h.2.1),
      angular_div_of_rt_mul_gradY hx'.2.2 hcd hY]
    ring

/-- Temporal Maxwell divergence component ($\nu = t$) of `polarPotential Q₁ Q₂ K Y` equals
$-\frac{Y(\theta,\phi)}{r^2}$ times the first equation of Eq. (2.12). -/
theorem maxwellDensityDiv_polarPotential_zero
    {f : ℝ → ℝ} {Q₁ Q₂ K Y : ℝ → ℝ → ℂ} {ℓ : ℕ} {x : Fin 4 → ℝ}
    (hx : x ∈ staticSphericalSet f) (hf : DifferentiableAt ℝ f (x 1))
    (hQ₁ : ContDiffAt ℝ 2 (Function.uncurry Q₁) (x 1, x 0))
    (hQ₂ : ContDiffAt ℝ 2 (Function.uncurry Q₂) (x 1, x 0))
    (hK : ContDiffAt ℝ 2 (Function.uncurry K) (x 1, x 0)) (hY : IsAngularHarmonicMode ℓ Y) :
    maxwellDensityDiv f (polarPotential Q₁ Q₂ K Y) x 0 =
      -((x 1 ^ 2 : ℝ) : ℂ)⁻¹ * Y (x 2) (x 3) *
        (deriv (fun ρ : ℝ ↦ ((ρ : ℂ) ^ 2) * (deriv (fun u ↦ Q₁ u (x 0)) ρ -
          deriv (fun u ↦ Q₂ ρ u) (x 0))) (x 1) +
          (((ℓ : ℝ) * ((ℓ : ℝ) + 1) / f (x 1) : ℝ) : ℂ) *
            (deriv (fun s ↦ K (x 1) s) (x 0) - Q₁ (x 1) (x 0))) := by
  have hx' := mem_staticSphericalSet_iff.mp hx; obtain ⟨hxr, hxs, hfr⟩ := static_ofReal_ne hx
  let u1 : ℝ → ℝ → ℂ := fun ρ s ↦
    ((ρ : ℂ) ^ 2) * (deriv (fun u ↦ Q₁ u s) ρ - deriv (fun u ↦ Q₂ ρ u) s)
  rw [maxwellDensityDiv_polarPotential_tr_aux (u := u1) (c := fun ρ s ↦ (f ρ : ℂ)⁻¹ *
      (deriv (fun u ↦ K ρ u) s - Q₁ ρ s)) hx hf hQ₁ hQ₂ hK hY (Or.inl ⟨rfl, rfl, rfl, rfl⟩),
    (partialCoord_sep (u := u1) (((diff_prod_f_p (f := id) (differentiableAt_id
      (𝕜 := ℝ))).fun_pow 2).fun_mul ((diff_rt_fst_p hQ₁).fun_sub (diff_rt_snd_p hQ₂)))
      (differentiableAt_sin_mul_angularHarmonic hx'.2.2 hY)).2.1]
  simp only [u1, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]; field_simp [hxs, hxr, hfr]; ring

/-- Radial Maxwell divergence component ($\nu = r$) of `polarPotential Q₁ Q₂ K Y` equals
$Y(\theta,\phi)$ times the second equation of Eq. (2.12). -/
theorem maxwellDensityDiv_polarPotential_one
    {f : ℝ → ℝ} {Q₁ Q₂ K Y : ℝ → ℝ → ℂ} {ℓ : ℕ} {x : Fin 4 → ℝ}
    (hx : x ∈ staticSphericalSet f) (hf : DifferentiableAt ℝ f (x 1))
    (hQ₁ : ContDiffAt ℝ 2 (Function.uncurry Q₁) (x 1, x 0))
    (hQ₂ : ContDiffAt ℝ 2 (Function.uncurry Q₂) (x 1, x 0))
    (hK : ContDiffAt ℝ 2 (Function.uncurry K) (x 1, x 0)) (hY : IsAngularHarmonicMode ℓ Y) :
    maxwellDensityDiv f (polarPotential Q₁ Q₂ K Y) x 1 =
      Y (x 2) (x 3) *
        (-deriv (fun s : ℝ ↦ deriv (fun u ↦ Q₂ (x 1) u) s -
            deriv (fun u ↦ Q₁ u s) (x 1)) (x 0) +
          (((f (x 1) * (ℓ : ℝ) * ((ℓ : ℝ) + 1) / x 1 ^ 2 : ℝ) : ℂ)) *
            (deriv (fun ρ ↦ K ρ (x 0)) (x 1) - Q₂ (x 1) (x 0))) := by
  have hx' := mem_staticSphericalSet_iff.mp hx; obtain ⟨hxr, hxs, _⟩ := static_ofReal_ne hx
  let u0 : ℝ → ℝ → ℂ := fun ρ s ↦
    ((ρ : ℂ) ^ 2) * (deriv (fun u ↦ Q₂ ρ u) s - deriv (fun u ↦ Q₁ u s) ρ)
  rw [maxwellDensityDiv_polarPotential_tr_aux (u := u0) (c := fun ρ s ↦ -(f ρ : ℂ) *
      (deriv (fun u ↦ K u s) ρ - Q₂ ρ s)) hx hf hQ₁ hQ₂ hK hY (Or.inr ⟨rfl, rfl, rfl, rfl⟩),
    (partialCoord_sep (u := u0) (((diff_prod_f_p (f := id) (differentiableAt_id
      (𝕜 := ℝ))).fun_pow 2).fun_mul ((diff_rt_snd_p hQ₂).fun_sub (diff_rt_fst_p hQ₁)))
      (differentiableAt_sin_mul_angularHarmonic hx'.2.2 hY)).1]
  dsimp only [u0]; rw [deriv_const_mul_field]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_natCast,
    Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_pow]; field_simp [hxs, hxr]; ring

private lemma maxwellDensityDiv_polarPotential_ang_aux {f : ℝ → ℝ} {Q₁ Q₂ K Y : ℝ → ℝ → ℂ}
    {ℓ : ℕ} {x : Fin 4 → ℝ} {ν : Fin 4} {V : ℝ → ℝ → ℂ} (hx : x ∈ staticSphericalSet f)
    (hf : DifferentiableAt ℝ f (x 1)) (hQ₁ : ContDiffAt ℝ 2 (Function.uncurry Q₁) (x 1, x 0))
    (hQ₂ : ContDiffAt ℝ 2 (Function.uncurry Q₂) (x 1, x 0))
    (hK : ContDiffAt ℝ 2 (Function.uncurry K) (x 1, x 0)) (hY : IsAngularHarmonicMode ℓ Y)
    (hν23 : (ν = 2 ∧ V = fun θ φ ↦ (Real.sin θ : ℂ) * polarAngTwo Y θ φ) ∨
      (ν = 3 ∧ V = fun θ φ ↦ (Real.sin θ : ℂ)⁻¹ * polarAngThree Y θ φ)) :
    maxwellDensityDiv f (polarPotential Q₁ Q₂ K Y) x ν =
      ((x 1 ^ 2 * Real.sin (x 2) * f (x 1) : ℝ) : ℂ)⁻¹ * V (x 2) (x 3) *
        (deriv (fun s ↦ Q₁ (x 1) s - deriv (fun u ↦ K (x 1) u) s) (x 0) + (f (x 1) : ℂ) *
          deriv (fun ρ ↦ (f ρ : ℂ) * (deriv (fun u ↦ K u (x 0)) ρ - Q₂ ρ (x 0))) (x 1)) := by
  have hx' := mem_staticSphericalSet_iff.mp hx; obtain ⟨hxr, hxs, hfr⟩ := static_ofReal_ne hx
  let u0 : ℝ → ℝ → ℂ := fun ρ s ↦ (f ρ : ℂ)⁻¹ * (Q₁ ρ s - deriv (fun u ↦ K ρ u) s)
  let u1 : ℝ → ℝ → ℂ := fun ρ s ↦ (f ρ : ℂ) * (deriv (fun u ↦ K u s) ρ - Q₂ ρ s)
  have h0123 : ∀ᶠ y in 𝓝 x, (((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) * contravariantField f
        (polarPotential Q₁ Q₂ K Y) y 0 ν = u0 (y 1) (y 0) * V (y 2) (y 3)) ∧
      (((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) * contravariantField f (polarPotential Q₁ Q₂ K Y)
        y 1 ν = u1 (y 1) (y 0) * V (y 2) (y 3)) ∧ (((y 1 ^ 2 * Real.sin (y 2) : ℝ) : ℂ) *
        contravariantField f (polarPotential Q₁ Q₂ K Y) y 2 ν = 0) ∧ (((y 1 ^ 2 * Real.sin (y 2) :
        ℝ) : ℂ) * contravariantField f (polarPotential Q₁ Q₂ K Y) y 3 ν = 0) := by
    filter_upwards [staticSphericalSet_mem_nhds hx hf,
      polarPotential_fieldStrength_nhds hx'.2.2 hQ₁ hQ₂ hK hY] with y hy hyF
    obtain ⟨hrC, hsinC, _⟩ := static_ofReal_ne hy
    rcases hν23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [contravariantField_apply, staticInvMetricMatrix_00, staticInvMetricMatrix_11,
        staticInvMetricMatrix_22, staticInvMetricMatrix_33, fieldStrength_self, mul_zero,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv, Complex.ofReal_neg, u0, u1]
      try rw [fieldStrength_antisymm _ y 2 3]
      rw [fieldStrength_antisymm _ y 0 _, fieldStrength_antisymm _ y 1 _]
      simp only [hyF.2.1, hyF.2.2.1, hyF.2.2.2.1, hyF.2.2.2.2.1, hyF.2.2.2.2.2]
      exact ⟨by field_simp [hrC, hsinC], by field_simp [hrC, hsinC]; ring, by simp, by simp⟩
  have hV : DifferentiableAt ℝ (Function.uncurry V) (x 2, x 3) := by
    rcases hν23 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact (diff_prod_sin_p (x 2) (x 3)).fun_mul (diff_polarAng hx'.2.2 (x 3) hY).1
    · exact ((diff_prod_sin_p (x 2) (x 3)).fun_inv hxs).fun_mul
        (diff_polarAng hx'.2.2 (x 3) hY).2
  rw [maxwellDensityDiv_def, Fin.sum_univ_four,
    partialCoord_congr_eventuallyEq (h0123.mono fun _ h ↦ h.1),
    partialCoord_congr_eventuallyEq (h0123.mono fun _ h ↦ h.2.1),
    partialCoord_congr_eventuallyEq (h0123.mono fun _ h ↦ h.2.2.1),
    partialCoord_congr_eventuallyEq (h0123.mono fun _ h ↦ h.2.2.2), partialCoord_const,
    partialCoord_const, add_zero, add_zero, (partialCoord_sep (u := u0) (((diff_prod_f_p
      hf).fun_inv hfr).fun_mul ((hQ₁.differentiableAt two_ne_zero).fun_sub (diff_rt_snd_p hK)))
      hV).1,
    (partialCoord_sep (u := u1) ((diff_prod_f_p hf).fun_mul ((diff_rt_fst_p hK).fun_sub
      (hQ₂.differentiableAt two_ne_zero))) hV).2.1]
  dsimp only [u0, u1]; rw [deriv_const_mul_field]
  simp only [Complex.ofReal_mul, Complex.ofReal_pow]; field_simp [hxs, hxr, hfr]

/-- Polar-angle Maxwell divergence component ($\nu = \theta$) of `polarPotential Q₁ Q₂ K Y`
equals $\frac{\partial_\theta Y}{r^2 f(r)}$ times the third equation of Eq. (2.12). -/
theorem maxwellDensityDiv_polarPotential_two
    {f : ℝ → ℝ} {Q₁ Q₂ K Y : ℝ → ℝ → ℂ} {ℓ : ℕ} {x : Fin 4 → ℝ}
    (hx : x ∈ staticSphericalSet f) (hf : DifferentiableAt ℝ f (x 1))
    (hQ₁ : ContDiffAt ℝ 2 (Function.uncurry Q₁) (x 1, x 0))
    (hQ₂ : ContDiffAt ℝ 2 (Function.uncurry Q₂) (x 1, x 0))
    (hK : ContDiffAt ℝ 2 (Function.uncurry K) (x 1, x 0)) (hY : IsAngularHarmonicMode ℓ Y) :
    maxwellDensityDiv f (polarPotential Q₁ Q₂ K Y) x 2 =
      ((x 1 ^ 2 * f (x 1) : ℝ) : ℂ)⁻¹ * deriv (fun θ' ↦ Y θ' (x 3)) (x 2) *
        (deriv (fun s : ℝ ↦ Q₁ (x 1) s - deriv (fun u ↦ K (x 1) u) s) (x 0) + (f (x 1) : ℂ) *
          deriv (fun ρ ↦ (f ρ : ℂ) * (deriv (fun u ↦ K u (x 0)) ρ - Q₂ ρ (x 0))) (x 1)) := by
  obtain ⟨hxr, hxs, hfr⟩ := static_ofReal_ne hx
  rw [maxwellDensityDiv_polarPotential_ang_aux hx hf hQ₁ hQ₂ hK hY (Or.inl ⟨rfl, rfl⟩)]
  simp only [polarAngTwo, Complex.ofReal_mul, Complex.ofReal_pow]; field_simp [hxs, hxr, hfr]

/-- Azimuthal Maxwell divergence component ($\nu = \phi$) of `polarPotential Q₁ Q₂ K Y`
equals $\frac{\partial_\phi Y}{r^2 \sin^2\theta f(r)}$ times the third equation of Eq. (2.12). -/
theorem maxwellDensityDiv_polarPotential_three
    {f : ℝ → ℝ} {Q₁ Q₂ K Y : ℝ → ℝ → ℂ} {ℓ : ℕ} {x : Fin 4 → ℝ}
    (hx : x ∈ staticSphericalSet f) (hf : DifferentiableAt ℝ f (x 1))
    (hQ₁ : ContDiffAt ℝ 2 (Function.uncurry Q₁) (x 1, x 0))
    (hQ₂ : ContDiffAt ℝ 2 (Function.uncurry Q₂) (x 1, x 0))
    (hK : ContDiffAt ℝ 2 (Function.uncurry K) (x 1, x 0)) (hY : IsAngularHarmonicMode ℓ Y) :
    maxwellDensityDiv f (polarPotential Q₁ Q₂ K Y) x 3 =
      ((x 1 ^ 2 * Real.sin (x 2) ^ 2 * f (x 1) : ℝ) : ℂ)⁻¹ *
        deriv (fun φ' ↦ Y (x 2) φ') (x 3) *
        (deriv (fun s : ℝ ↦ Q₁ (x 1) s - deriv (fun u ↦ K (x 1) u) s) (x 0) + (f (x 1) : ℂ) *
          deriv (fun ρ ↦ (f ρ : ℂ) * (deriv (fun u ↦ K u (x 0)) ρ - Q₂ ρ (x 0))) (x 1)) := by
  obtain ⟨hxr, hxs, hfr⟩ := static_ofReal_ne hx
  rw [maxwellDensityDiv_polarPotential_ang_aux hx hf hQ₁ hQ₂ hK hY (Or.inr ⟨rfl, rfl⟩)]
  simp only [polarAngThree, Complex.ofReal_mul, Complex.ofReal_pow]; field_simp [hxs, hxr, hfr]

/-- **Polar Maxwell reduction theorem** (Eq. (2.12)): for any degree-$\ell$ angular harmonic $Y$
and $C^2$ radial-temporal amplitudes $(Q_1, Q_2, K)$ solving `polarMaxwellSystem`, the polar
ansatz `polarPotential Q₁ Q₂ K Y` satisfies the source-free Maxwell equations at
`(t, r, θ, φ)`. -/
theorem polarPotential_satisfiesMaxwellEquations
    {f : ℝ → ℝ} {Q₁ Q₂ K Y : ℝ → ℝ → ℂ} {ℓ : ℕ} {t r θ φ : ℝ}
    (hr : 0 < r) (hf_pos : 0 < f r) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi)
    (hf : DifferentiableAt ℝ f r) (hQ₁ : ContDiffAt ℝ 2 (Function.uncurry Q₁) (r, t))
    (hQ₂ : ContDiffAt ℝ 2 (Function.uncurry Q₂) (r, t))
    (hK : ContDiffAt ℝ 2 (Function.uncurry K) (r, t))
    (hY : IsAngularHarmonicMode ℓ Y) (hsys : polarMaxwellSystem f ℓ Q₁ Q₂ K r t) :
    SatisfiesMaxwellEquations f (polarPotential Q₁ Q₂ K Y) ![t, r, θ, φ] := by
  have hx := (mem_staticSphericalSet_iff (x := ![t, r, θ, φ])).mpr ⟨hr, hf_pos, hθ⟩
  obtain ⟨h0, h1, h2⟩ := (polarMaxwellSystem_iff f ℓ Q₁ Q₂ K r t).mp hsys
  rw [satisfiesMaxwellEquations_iff]; intro ν; fin_cases ν <;> dsimp <;> first
    | rw [maxwellDensityDiv_polarPotential_zero hx hf hQ₁ hQ₂ hK hY]
    | rw [maxwellDensityDiv_polarPotential_one hx hf hQ₁ hQ₂ hK hY]
    | rw [maxwellDensityDiv_polarPotential_two hx hf hQ₁ hQ₂ hK hY]
    | rw [maxwellDensityDiv_polarPotential_three hx hf hQ₁ hQ₂ hK hY]
  all_goals simp only [Matrix.cons_val_zero, Matrix.cons_val_one, h0, h1, h2, mul_zero]

/-- If $Y(\theta,\phi) \neq 0$ and $(\partial_\theta Y, \partial_\phi Y) \neq (0, 0)$, then
`polarPotential Q₁ Q₂ K Y` satisfies the Maxwell equations iff
`polarMaxwellSystem f ℓ Q₁ Q₂ K r t` holds. -/
theorem polarPotential_satisfiesMaxwellEquations_iff
    {f : ℝ → ℝ} {Q₁ Q₂ K Y : ℝ → ℝ → ℂ} {ℓ : ℕ} {t r θ φ : ℝ}
    (hr : 0 < r) (hf_pos : 0 < f r) (hθ : θ ∈ Set.Ioo (0 : ℝ) Real.pi)
    (hf : DifferentiableAt ℝ f r) (hQ₁ : ContDiffAt ℝ 2 (Function.uncurry Q₁) (r, t))
    (hQ₂ : ContDiffAt ℝ 2 (Function.uncurry Q₂) (r, t))
    (hK : ContDiffAt ℝ 2 (Function.uncurry K) (r, t))
    (hY : IsAngularHarmonicMode ℓ Y) (hY0 : Y θ φ ≠ 0)
    (hgrad : deriv (fun θ' ↦ Y θ' φ) θ ≠ 0 ∨ deriv (fun φ' ↦ Y θ φ') φ ≠ 0) :
    SatisfiesMaxwellEquations f (polarPotential Q₁ Q₂ K Y) ![t, r, θ, φ] ↔
      polarMaxwellSystem f ℓ Q₁ Q₂ K r t := by
  refine ⟨fun hmax ↦ ?_, polarPotential_satisfiesMaxwellEquations hr hf_pos hθ hf hQ₁ hQ₂ hK hY⟩
  have hx := (mem_staticSphericalSet_iff (x := ![t, r, θ, φ])).mpr ⟨hr, hf_pos, hθ⟩
  have hmax' := (satisfiesMaxwellEquations_iff _ _ _).mp hmax
  have hs := (Real.sin_pos_of_mem_Ioo hθ).ne'
  rw [polarMaxwellSystem_iff]; refine ⟨?_, ?_, ?_⟩
  · have h0 := hmax' 0; rw [maxwellDensityDiv_polarPotential_zero hx hf hQ₁ hQ₂ hK hY] at h0
    exact (mul_eq_zero.mp h0).resolve_left (by simp [hr.ne', hY0])
  · have h1 := hmax' 1; rw [maxwellDensityDiv_polarPotential_one hx hf hQ₁ hQ₂ hK hY] at h1
    exact (mul_eq_zero.mp h1).resolve_left hY0
  · rcases hgrad with hθd | hφd
    · have h2 := hmax' 2; rw [maxwellDensityDiv_polarPotential_two hx hf hQ₁ hQ₂ hK hY] at h2
      exact (mul_eq_zero.mp h2).resolve_left (by simp [hr.ne', hf_pos.ne', hθd])
    · have h3 := hmax' 3; rw [maxwellDensityDiv_polarPotential_three hx hf hQ₁ hQ₂ hK hY] at h3
      exact (mul_eq_zero.mp h3).resolve_left
        (by simp [-Complex.ofReal_sin, hr.ne', hs, hf_pos.ne', hφd])

/-- Gauge-invariant **polar master variable** (Section 2.2):
$b(r, t) = -\frac{r^2}{\ell(\ell+1)}(\partial_r Q_1 - \partial_t Q_2)$. -/
def polarMasterVar (ℓ : ℕ) (Q₁ Q₂ : ℝ → ℝ → ℂ) (r t : ℝ) : ℂ :=
  -((r : ℂ) ^ 2 / ((ℓ : ℂ) * ((ℓ : ℂ) + 1))) *
    (deriv (fun s ↦ Q₁ s t) r - deriv (fun s ↦ Q₂ r s) t)

theorem polarMasterVar_def (ℓ : ℕ) (Q₁ Q₂ : ℝ → ℝ → ℂ) (r t : ℝ) :
    polarMasterVar ℓ Q₁ Q₂ r t = -((r : ℂ) ^ 2 / ((ℓ : ℂ) * ((ℓ : ℂ) + 1))) *
      (deriv (fun s ↦ Q₁ s t) r - deriv (fun s ↦ Q₂ r s) t) := by rfl

@[simp, grind =]
theorem polarMasterVar_apply (ℓ : ℕ) (Q₁ Q₂ : ℝ → ℝ → ℂ) (r t : ℝ) :
    polarMasterVar ℓ Q₁ Q₂ r t = -((r : ℂ) ^ 2 / ((ℓ : ℂ) * ((ℓ : ℂ) + 1))) *
      (deriv (fun s ↦ Q₁ s t) r - deriv (fun s ↦ Q₂ r s) t) := by
  rw [polarMasterVar_def]

/-- Gauge transformation $(Q_1, Q_2, K) \mapsto (Q_1 + \partial_t\Lambda, Q_2 + \partial_r\Lambda,
K + \Lambda)$ induces the spacetime four-potential gauge shift $A_\mu \mapsto A_\mu +
\partial_\mu(\Lambda Y)$. -/
theorem polarPotential_gauge_shift
    (Q₁ Q₂ K Λ Y : ℝ → ℝ → ℂ) {x : Fin 4 → ℝ}
    (hΛ : DifferentiableAt ℝ (Function.uncurry Λ) (x 1, x 0))
    (hY : DifferentiableAt ℝ (Function.uncurry Y) (x 2, x 3)) (μ : Fin 4) :
    polarPotential (fun r t ↦ Q₁ r t + deriv (fun s ↦ Λ r s) t)
        (fun r t ↦ Q₂ r t + deriv (fun ρ ↦ Λ ρ t) r) (fun r t ↦ K r t + Λ r t) Y x μ =
      polarPotential Q₁ Q₂ K Y x μ +
        partialCoord (fun y ↦ Λ (y 1) (y 0) * Y (y 2) (y 3)) μ x := by
  have hs := partialCoord_sep hΛ hY; fin_cases μ <;> dsimp <;>
    (first | rw [hs.1] | rw [hs.2.1] | rw [hs.2.2.1] | rw [hs.2.2.2]) <;> ring

/-- Gauge invariance of $\partial_t K - Q_1$ under
$(Q_1, K) \mapsto (Q_1 + \partial_t \Lambda, K + \Lambda)$. -/
theorem polarGauge_dtK_sub_Q₁ {Q₁ K Λ : ℝ → ℝ → ℂ} {r t : ℝ}
    (hK : DifferentiableAt ℝ (fun s ↦ K r s) t) (hΛ : DifferentiableAt ℝ (fun s ↦ Λ r s) t) :
    deriv (fun s ↦ K r s + Λ r s) t - (Q₁ r t + deriv (fun s ↦ Λ r s) t) =
      deriv (fun s ↦ K r s) t - Q₁ r t := by rw [deriv_fun_add hK hΛ]; ring

/-- Gauge invariance of $\partial_r K - Q_2$ under
$(Q_2, K) \mapsto (Q_2 + \partial_r \Lambda, K + \Lambda)$. -/
theorem polarGauge_drK_sub_Q₂ {Q₂ K Λ : ℝ → ℝ → ℂ} {r t : ℝ}
    (hK : DifferentiableAt ℝ (fun ρ ↦ K ρ t) r) (hΛ : DifferentiableAt ℝ (fun ρ ↦ Λ ρ t) r) :
    deriv (fun ρ ↦ K ρ t + Λ ρ t) r - (Q₂ r t + deriv (fun ρ ↦ Λ ρ t) r) =
      deriv (fun ρ ↦ K ρ t) r - Q₂ r t := by rw [deriv_fun_add hK hΛ]; ring

/-- **Gauge invariance of `polarMasterVar`**: for any $C^2$ gauge function $\Lambda(r, t)$,
shifting $(Q_1, Q_2) \mapsto (Q_1 + \partial_t\Lambda, Q_2 + \partial_r\Lambda)$ leaves
`polarMasterVar ℓ Q₁ Q₂ r t` invariant by Clairaut's theorem. -/
theorem polarMasterVar_gauge_invariant (ℓ : ℕ) {Q₁ Q₂ Λ : ℝ → ℝ → ℂ} {r t : ℝ}
    (hQ₁ : DifferentiableAt ℝ (fun ρ ↦ Q₁ ρ t) r)
    (hQ₂ : DifferentiableAt ℝ (fun s ↦ Q₂ r s) t)
    (hΛ : ContDiffAt ℝ 2 (Function.uncurry Λ) (r, t)) :
    polarMasterVar ℓ (fun ρ s ↦ Q₁ ρ s + deriv (fun u ↦ Λ ρ u) s)
        (fun ρ s ↦ Q₂ ρ s + deriv (fun u ↦ Λ u s) ρ) r t =
      polarMasterVar ℓ Q₁ Q₂ r t := by
  rw [polarMasterVar_apply, polarMasterVar_apply,
    deriv_fun_add hQ₁ (diff_deriv_rt_p hΛ).2.2.2,
    deriv_fun_add hQ₂ (diff_deriv_rt_p hΛ).2.2.1, deriv_rt_comm_p hΛ]
  ring

/-- First-order **polar master system** (Eq. (2.13)):
$f(r)\,\partial_r b(r, t) - (\partial_t K - Q_1) = 0$ and
$\partial_t b(r, t) - f(r)\,(\partial_r K - Q_2) = 0$. -/
def polarFirstOrderSystem (f : ℝ → ℝ) (Q₁ Q₂ K b : ℝ → ℝ → ℂ) (r t : ℝ) : Prop :=
  ((f r : ℂ) * deriv (fun ρ ↦ b ρ t) r - (deriv (fun s ↦ K r s) t - Q₁ r t) = 0) ∧
  (deriv (fun s ↦ b r s) t - (f r : ℂ) * (deriv (fun ρ ↦ K ρ t) r - Q₂ r t) = 0)

theorem polarFirstOrderSystem_def (f : ℝ → ℝ) (Q₁ Q₂ K b : ℝ → ℝ → ℂ) (r t : ℝ) :
    polarFirstOrderSystem f Q₁ Q₂ K b r t =
      (((f r : ℂ) * deriv (fun ρ ↦ b ρ t) r - (deriv (fun s ↦ K r s) t - Q₁ r t) = 0) ∧
        (deriv (fun s ↦ b r s) t - (f r : ℂ) * (deriv (fun ρ ↦ K ρ t) r - Q₂ r t) = 0)) := by
  rfl

@[simp, grind =]
theorem polarFirstOrderSystem_iff (f : ℝ → ℝ) (Q₁ Q₂ K b : ℝ → ℝ → ℂ) (r t : ℝ) :
    polarFirstOrderSystem f Q₁ Q₂ K b r t ↔
      ((f r : ℂ) * deriv (fun ρ ↦ b ρ t) r - (deriv (fun s ↦ K r s) t - Q₁ r t) = 0) ∧
        (deriv (fun s ↦ b r s) t - (f r : ℂ) * (deriv (fun ρ ↦ K ρ t) r - Q₂ r t) = 0) := by
  rw [polarFirstOrderSystem_def]

/-- **Gauge invariance of `polarFirstOrderSystem`** under
$(Q_1, Q_2, K) \mapsto (Q_1 + \partial_t\Lambda, Q_2 + \partial_r\Lambda, K + \Lambda)$. -/
theorem polarFirstOrderSystem_gauge_invariant (f : ℝ → ℝ) (Q₁ Q₂ K b Λ : ℝ → ℝ → ℂ) {r t : ℝ}
    (hK : ContDiffAt ℝ 1 (Function.uncurry K) (r, t))
    (hΛ : ContDiffAt ℝ 1 (Function.uncurry Λ) (r, t)) :
    polarFirstOrderSystem f (fun ρ s ↦ Q₁ ρ s + deriv (fun u ↦ Λ ρ u) s)
        (fun ρ s ↦ Q₂ ρ s + deriv (fun u ↦ Λ u s) ρ) (fun ρ s ↦ K ρ s + Λ ρ s) b r t ↔
      polarFirstOrderSystem f Q₁ Q₂ K b r t := by
  have hKd := hK.differentiableAt one_ne_zero
  have hΛd := hΛ.differentiableAt one_ne_zero
  rw [polarFirstOrderSystem_iff, polarFirstOrderSystem_iff,
    polarGauge_dtK_sub_Q₁ (diff_t_slice_p hKd) (diff_t_slice_p hΛd),
    polarGauge_drK_sub_Q₂ (diff_r_slice_p hKd) (diff_r_slice_p hΛd)]

/-- **Gauge invariance of `polarMaxwellSystem`** under
$(Q_1, Q_2, K) \mapsto (Q_1 + \partial_t\Lambda, Q_2 + \partial_r\Lambda, K + \Lambda)$
for any $C^3$ gauge field $\Lambda$ and $C^2$ potentials $(Q_1, Q_2, K)$ near `(r, t)`. -/
theorem polarMaxwellSystem_gauge_invariant (f : ℝ → ℝ) (ℓ : ℕ) (Q₁ Q₂ K Λ : ℝ → ℝ → ℂ)
    {r t : ℝ} (hQ₁ : ContDiffAt ℝ 2 (Function.uncurry Q₁) (r, t))
    (hQ₂ : ContDiffAt ℝ 2 (Function.uncurry Q₂) (r, t))
    (hK : ContDiffAt ℝ 2 (Function.uncurry K) (r, t))
    (hΛ : ContDiffAt ℝ 3 (Function.uncurry Λ) (r, t)) :
    polarMaxwellSystem f ℓ (fun ρ s ↦ Q₁ ρ s + deriv (fun u ↦ Λ ρ u) s)
        (fun ρ s ↦ Q₂ ρ s + deriv (fun u ↦ Λ u s) ρ) (fun ρ s ↦ K ρ s + Λ ρ s) r t ↔
      polarMaxwellSystem f ℓ Q₁ Q₂ K r t := by
  have hdt : (fun ρ : ℝ ↦ ((ρ : ℂ) ^ 2) * (deriv (fun u ↦ Q₁ u t + deriv (fun v ↦ Λ u v) t) ρ -
        deriv (fun u ↦ Q₂ ρ u + deriv (fun v ↦ Λ v u) ρ) t)) =ᶠ[𝓝 r]
      fun ρ : ℝ ↦ ((ρ : ℂ) ^ 2) * (deriv (fun u ↦ Q₁ u t) ρ - deriv (fun u ↦ Q₂ ρ u) t) := by
    have hr : Filter.Tendsto (fun ρ : ℝ ↦ (ρ, t)) (𝓝 r) (𝓝 (r, t)) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto
    filter_upwards [hr.eventually (hQ₁.eventually (by simp)),
      hr.eventually (hQ₂.eventually (by simp)),
      hr.eventually (hΛ.eventually (by simp))] with ρ h1 h2 hlam
    have hlam2 : ContDiffAt ℝ 2 (Function.uncurry Λ) (ρ, t) := hlam.of_le (by norm_num)
    rw [deriv_fun_add (diff_r_slice_p (h1.differentiableAt two_ne_zero))
        (diff_deriv_rt_p hlam2).2.2.2,
      deriv_fun_add (diff_t_slice_p (h2.differentiableAt two_ne_zero))
        (diff_deriv_rt_p hlam2).2.2.1,
      deriv_rt_comm_p hlam2]
    ring
  have hdr : (fun s : ℝ ↦ deriv (fun u ↦ Q₂ r u + deriv (fun v ↦ Λ v u) r) s -
        deriv (fun u ↦ Q₁ u s + deriv (fun v ↦ Λ u v) s) r) =ᶠ[𝓝 t]
      fun s : ℝ ↦ deriv (fun u ↦ Q₂ r u) s - deriv (fun u ↦ Q₁ u s) r := by
    have ht : Filter.Tendsto (fun s : ℝ ↦ (r, s)) (𝓝 t) (𝓝 (r, t)) :=
      (continuousAt_const.prodMk continuousAt_id).tendsto
    filter_upwards [ht.eventually (hQ₁.eventually (by simp)),
      ht.eventually (hQ₂.eventually (by simp)),
      ht.eventually (hΛ.eventually (by simp))] with s h1 h2 hlam
    have hlam2 : ContDiffAt ℝ 2 (Function.uncurry Λ) (r, s) := hlam.of_le (by norm_num)
    rw [deriv_fun_add (diff_t_slice_p (h2.differentiableAt two_ne_zero))
        (diff_deriv_rt_p hlam2).2.2.1,
      deriv_fun_add (diff_r_slice_p (h1.differentiableAt two_ne_zero))
        (diff_deriv_rt_p hlam2).2.2.2,
      deriv_rt_comm_p hlam2]
    ring
  have hang_t : (fun s : ℝ ↦ Q₁ r s + deriv (fun u ↦ Λ r u) s -
        deriv (fun u ↦ K r u + Λ r u) s) =ᶠ[𝓝 t]
      fun s : ℝ ↦ Q₁ r s - deriv (fun u ↦ K r u) s := by
    have ht : Filter.Tendsto (fun s : ℝ ↦ (r, s)) (𝓝 t) (𝓝 (r, t)) :=
      (continuousAt_const.prodMk continuousAt_id).tendsto
    filter_upwards [ht.eventually (hK.eventually (by simp)),
      ht.eventually (hΛ.eventually (by simp))] with s hk hlam
    rw [deriv_fun_add (diff_t_slice_p (hk.differentiableAt two_ne_zero))
      (diff_t_slice_p (hlam.differentiableAt (by norm_num)))]
    ring
  have hang_r : (fun ρ : ℝ ↦ (f ρ : ℂ) * (deriv (fun u ↦ K u t + Λ u t) ρ -
        (Q₂ ρ t + deriv (fun u ↦ Λ u t) ρ))) =ᶠ[𝓝 r]
      fun ρ : ℝ ↦ (f ρ : ℂ) * (deriv (fun u ↦ K u t) ρ - Q₂ ρ t) := by
    have hr : Filter.Tendsto (fun ρ : ℝ ↦ (ρ, t)) (𝓝 r) (𝓝 (r, t)) :=
      (continuousAt_id.prodMk continuousAt_const).tendsto
    filter_upwards [hr.eventually (hK.eventually (by simp)),
      hr.eventually (hΛ.eventually (by simp))] with ρ hk hlam
    rw [deriv_fun_add (diff_r_slice_p (hk.differentiableAt two_ne_zero))
      (diff_r_slice_p (hlam.differentiableAt (by norm_num)))]
    ring
  have hKd := hK.differentiableAt two_ne_zero
  have hΛd := hΛ.differentiableAt (by norm_num)
  rw [polarMaxwellSystem_iff, polarMaxwellSystem_iff, hdt.deriv_eq, hdr.deriv_eq,
    hang_t.deriv_eq, hang_r.deriv_eq,
    polarGauge_dtK_sub_Q₁ (diff_t_slice_p hKd) (diff_t_slice_p hΛd),
    polarGauge_drK_sub_Q₂ (diff_r_slice_p hKd) (diff_r_slice_p hΛd)]

/-- Equivalence of `polarFirstOrderSystem` (Eq. (2.13)) with the first two equations of
`polarMaxwellSystem` (Eq. (2.12)) for $b = \mathrm{polarMasterVar}\ \ell\ Q_1\ Q_2$ and
$1 \le \ell$. -/
theorem polarFirstOrderSystem_iff_polarMaxwell_temporal_radial
    {f : ℝ → ℝ} {Q₁ Q₂ K : ℝ → ℝ → ℂ} {ℓ : ℕ} {r t : ℝ}
    (hℓ : 1 ≤ ℓ) (hr : r ≠ 0) (hf0 : f r ≠ 0)
    (hQ₁ : ContDiffAt ℝ 2 (Function.uncurry Q₁) (r, t))
    (hQ₂ : ContDiffAt ℝ 2 (Function.uncurry Q₂) (r, t)) :
    polarFirstOrderSystem f Q₁ Q₂ K (polarMasterVar ℓ Q₁ Q₂) r t ↔
      (deriv (fun ρ : ℝ ↦ ((ρ : ℂ) ^ 2) *
          (deriv (fun u ↦ Q₁ u t) ρ - deriv (fun u ↦ Q₂ ρ u) t)) r +
          (((ℓ : ℝ) * ((ℓ : ℝ) + 1) / f r : ℝ) : ℂ) * (deriv (fun s ↦ K r s) t - Q₁ r t) = 0) ∧
        (-deriv (fun s : ℝ ↦ deriv (fun u ↦ Q₂ r u) s - deriv (fun u ↦ Q₁ u s) r) t +
          (((f r * (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 : ℝ) : ℂ)) *
            (deriv (fun ρ ↦ K ρ t) r - Q₂ r t) = 0) := by
  let b := polarMasterVar ℓ Q₁ Q₂
  have hℓ1 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hℓ2 : (ℓ : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero ℓ
  have hfrC := Complex.ofReal_ne_zero.mpr hf0; have hrC := Complex.ofReal_ne_zero.mpr hr
  have hr_id : (fun ρ : ℝ ↦ ((ρ : ℂ) ^ 2) * (deriv (fun u ↦ Q₁ u t) ρ -
      deriv (fun u ↦ Q₂ ρ u) t)) = fun ρ ↦ -((ℓ : ℂ) * ((ℓ : ℂ) + 1)) * b ρ t :=
    funext fun _ ↦ by simp only [b, polarMasterVar_apply]; field_simp [hℓ1, hℓ2]
  have ht_id : (fun s : ℝ ↦ deriv (fun u ↦ Q₂ r u) s - deriv (fun u ↦ Q₁ u s) r) =
      fun s ↦ (((ℓ : ℂ) * ((ℓ : ℂ) + 1)) / (r : ℂ) ^ 2) * b r s :=
    funext fun _ ↦ by simp only [b, polarMasterVar_apply]; field_simp [hℓ1, hℓ2, hrC]; ring
  have hdiff_r : DifferentiableAt ℝ (fun ρ ↦ b ρ t) r :=
    (((Complex.ofRealCLM.differentiableAt.pow 2).div_const _).neg).mul
      ((diff_deriv_rt_p hQ₁).1.sub (diff_deriv_rt_p hQ₂).2.2.2)
  have hdiff_t : DifferentiableAt ℝ (fun s ↦ b r s) t :=
    ((diff_deriv_rt_p hQ₁).2.2.1.sub (diff_deriv_rt_p hQ₂).2.1).const_mul _
  rw [polarFirstOrderSystem_iff, hr_id, ht_id, deriv_const_mul _ hdiff_r,
    deriv_const_mul _ hdiff_t,
    show -((ℓ : ℂ) * ((ℓ : ℂ) + 1)) * deriv (fun ρ ↦ b ρ t) r +
      (((ℓ : ℝ) * ((ℓ : ℝ) + 1) / f r : ℝ) : ℂ) * (deriv (fun s ↦ K r s) t - Q₁ r t) =
      -(((ℓ : ℂ) * ((ℓ : ℂ) + 1)) / (f r : ℂ)) * ((f r : ℂ) * deriv (fun ρ ↦ b ρ t) r -
        (deriv (fun s ↦ K r s) t - Q₁ r t)) by push_cast; field_simp [hfrC]; ring,
    show -((((ℓ : ℂ) * ((ℓ : ℂ) + 1)) / (r : ℂ) ^ 2) * deriv (fun s ↦ b r s) t) + (((f r *
      (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 : ℝ) : ℂ)) * (deriv (fun ρ ↦ K ρ t) r - Q₂ r t) =
      -(((ℓ : ℂ) * ((ℓ : ℂ) + 1)) / (r : ℂ) ^ 2) * (deriv (fun s ↦ b r s) t - (f r : ℂ) *
        (deriv (fun ρ ↦ K ρ t) r - Q₂ r t)) by push_cast; field_simp [hrC]; ring,
    mul_eq_zero, mul_eq_zero, or_iff_right (by simp [hℓ1, hℓ2, hfrC]),
    or_iff_right (by simp [hℓ1, hℓ2, hrC])]

/-- **Bianchi compatibility** of Eq. (2.13) with the angular Eq. (2.12): any $C^2$ solution of
`polarFirstOrderSystem` in a neighborhood of `(r, t)` automatically satisfies the $(\theta, \phi)$
equation of `polarMaxwellSystem`. -/
theorem polarFirstOrderSystem_implies_polarMaxwell_angular
    {f : ℝ → ℝ} {Q₁ Q₂ K b : ℝ → ℝ → ℂ} {r t : ℝ}
    (hb : ContDiffAt ℝ 2 (Function.uncurry b) (r, t))
    (hsys : ∀ᶠ p : ℝ × ℝ in 𝓝 (r, t), polarFirstOrderSystem f Q₁ Q₂ K b p.1 p.2) :
    deriv (fun s : ℝ ↦ Q₁ r s - deriv (fun u ↦ K r u) s) t +
      (f r : ℂ) * deriv (fun ρ ↦ (f ρ : ℂ) * (deriv (fun u ↦ K u t) ρ - Q₂ ρ t)) r = 0 := by
  have hev_t : (fun s ↦ Q₁ r s - deriv (fun u ↦ K r u) s) =ᶠ[𝓝 t]
      fun s ↦ -(f r : ℂ) * deriv (fun ρ ↦ b ρ s) r :=
    ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually hsys).mono fun _ h ↦ by
      dsimp at h; linear_combination ((polarFirstOrderSystem_iff _ _ _ _ _ _ _).mp h).1
  have hev_r : (fun ρ ↦ (f ρ : ℂ) * (deriv (fun u ↦ K u t) ρ - Q₂ ρ t)) =ᶠ[𝓝 r]
      fun ρ ↦ deriv (fun s ↦ b ρ s) t :=
    ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually hsys).mono fun _ h ↦ by
      dsimp at h; linear_combination -((polarFirstOrderSystem_iff _ _ _ _ _ _ _).mp h).2
  rw [hev_t.deriv_eq, hev_r.deriv_eq, deriv_const_mul _ (diff_deriv_rt_p hb).2.2.1,
    deriv_rt_comm_p hb]
  ring

/-- Complete implication from Eq. (2.13) to Eq. (2.12): for $1 \le \ell$, $r \neq 0$,
$f(r) \neq 0$, and $C^3$ $(Q_1, Q_2)$, local solutions of `polarFirstOrderSystem` with
$b = \mathrm{polarMasterVar}\ \ell\ Q_1\ Q_2$ satisfy `polarMaxwellSystem`. -/
theorem polarFirstOrderSystem_implies_polarMaxwellSystem
    {f : ℝ → ℝ} {Q₁ Q₂ K : ℝ → ℝ → ℂ} {ℓ : ℕ} {r t : ℝ}
    (hℓ : 1 ≤ ℓ) (hr : r ≠ 0) (hf0 : f r ≠ 0)
    (hQ₁ : ContDiffAt ℝ 3 (Function.uncurry Q₁) (r, t))
    (hQ₂ : ContDiffAt ℝ 3 (Function.uncurry Q₂) (r, t))
    (hsys : ∀ᶠ p : ℝ × ℝ in 𝓝 (r, t),
      polarFirstOrderSystem f Q₁ Q₂ K (polarMasterVar ℓ Q₁ Q₂) p.1 p.2) :
    polarMaxwellSystem f ℓ Q₁ Q₂ K r t := by
  have hb : ContDiffAt ℝ 2 (Function.uncurry (polarMasterVar ℓ Q₁ Q₂)) (r, t) :=
    ((((Complex.ofRealCLM.contDiff.contDiffAt.comp (r, t) contDiffAt_fst).pow 2).div_const
      _).neg).mul ((cd_deriv_rt_fst_p (n := 2) hQ₁).sub (cd_deriv_rt_snd_p (n := 2) hQ₂))
  obtain ⟨h0, h1⟩ := (polarFirstOrderSystem_iff_polarMaxwell_temporal_radial hℓ hr hf0
    (hQ₁.of_le (by norm_num)) (hQ₂.of_le (by norm_num))).mp hsys.self_of_nhds
  exact (polarMaxwellSystem_iff _ _ _ _ _ _ _).mpr
    ⟨h0, h1, polarFirstOrderSystem_implies_polarMaxwell_angular hb hsys⟩

/-- **Polar decoupling theorem from Eq. (2.13)**: cross-differentiation of
`polarFirstOrderSystem` decouples $b = \mathrm{polarMasterVar}\ \ell\ Q_1\ Q_2$ to the repaired
master wave equation `axialMasterPDE f ℓ b r t`. -/
theorem polarFirstOrderSystem_decouples_to_axialMasterPDE
    {f : ℝ → ℝ} {Q₁ Q₂ K : ℝ → ℝ → ℂ} {ℓ : ℕ} {r t : ℝ}
    (hℓ : 1 ≤ ℓ) (hr : r ≠ 0) (hf0 : f r ≠ 0)
    (hQ₁ : ContDiffAt ℝ 2 (Function.uncurry Q₁) (r, t))
    (hQ₂ : ContDiffAt ℝ 2 (Function.uncurry Q₂) (r, t))
    (hK : ContDiffAt ℝ 2 (Function.uncurry K) (r, t))
    (hsys : ∀ᶠ p : ℝ × ℝ in 𝓝 (r, t),
      polarFirstOrderSystem f Q₁ Q₂ K (polarMasterVar ℓ Q₁ Q₂) p.1 p.2) :
    axialMasterPDE f ℓ (polarMasterVar ℓ Q₁ Q₂) r t := by
  have hℓ1 : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hℓ2 : (ℓ : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero ℓ
  have hev_r : (fun ρ ↦ (f ρ : ℂ) * deriv (fun u ↦ polarMasterVar ℓ Q₁ Q₂ u t) ρ) =ᶠ[𝓝 r]
      fun ρ ↦ deriv (fun s ↦ K ρ s) t - Q₁ ρ t :=
    ((continuousAt_id.prodMk continuousAt_const).tendsto.eventually hsys).mono fun _ h ↦ by
      dsimp at h; linear_combination ((polarFirstOrderSystem_iff _ _ _ _ _ _ _).mp h).1
  have hev_t : (fun s ↦ deriv (fun u ↦ polarMasterVar ℓ Q₁ Q₂ r u) s) =ᶠ[𝓝 t]
      fun s ↦ (f r : ℂ) * (deriv (fun ρ ↦ K ρ s) r - Q₂ r s) :=
    ((continuousAt_const.prodMk continuousAt_id).tendsto.eventually hsys).mono fun _ h ↦ by
      dsimp at h; linear_combination ((polarFirstOrderSystem_iff _ _ _ _ _ _ _).mp h).2
  have hQ₂t := diff_t_slice_p (hQ₂.differentiableAt two_ne_zero)
  rw [axialMasterPDE_iff, hev_r.deriv_eq, hev_t.deriv_eq,
    deriv_fun_sub (diff_deriv_rt_p hK).2.2.2 (diff_r_slice_p (hQ₁.differentiableAt two_ne_zero)),
    deriv_const_mul (f r : ℂ) ((diff_deriv_rt_p hK).2.2.1.fun_sub hQ₂t),
    deriv_fun_sub (diff_deriv_rt_p hK).2.2.1 hQ₂t, deriv_rt_comm_p hK, polarMasterVar_apply]
  push_cast
  field_simp [Complex.ofReal_ne_zero.mpr hf0, Complex.ofReal_ne_zero.mpr hr, hℓ1, hℓ2]
  ring

/-- **Polar decoupling theorem from Eq. (2.12)**: solutions $(Q_1, Q_2, K)$ of
`polarMaxwellSystem` in a neighborhood of `(r, t)` decouple so that `b = polarMasterVar ℓ Q₁ Q₂`
satisfies `axialMasterPDE f ℓ b r t`. -/
theorem polarMaxwellSystem_decouples_to_axialMasterPDE
    {f : ℝ → ℝ} {Q₁ Q₂ K : ℝ → ℝ → ℂ} {ℓ : ℕ} {r t : ℝ}
    (hℓ : 1 ≤ ℓ) (hr : r ≠ 0) (hf0 : f r ≠ 0) (hf_cont : ContinuousAt f r)
    (hQ₁ : ContDiffAt ℝ 2 (Function.uncurry Q₁) (r, t))
    (hQ₂ : ContDiffAt ℝ 2 (Function.uncurry Q₂) (r, t))
    (hK : ContDiffAt ℝ 2 (Function.uncurry K) (r, t))
    (hmax : ∀ᶠ p : ℝ × ℝ in 𝓝 (r, t), polarMaxwellSystem f ℓ Q₁ Q₂ K p.1 p.2) :
    axialMasterPDE f ℓ (polarMasterVar ℓ Q₁ Q₂) r t := by
  refine polarFirstOrderSystem_decouples_to_axialMasterPDE hℓ hr hf0 hQ₁ hQ₂ hK ?_
  filter_upwards [hmax, continuousAt_fst.tendsto.eventually (isOpen_ne.eventually_mem hr),
    (hf_cont.tendsto.comp continuousAt_fst.tendsto).eventually (isOpen_ne.eventually_mem hf0),
    hQ₁.eventually (by simp), hQ₂.eventually (by simp)] with p hp hpr hpfr h1 h2
  have hm := (polarMaxwellSystem_iff _ _ _ _ _ _ _).mp hp
  exact (polarFirstOrderSystem_iff_polarMaxwell_temporal_radial
    hℓ hpr hpfr h1 h2).mpr ⟨hm.1, hm.2.1⟩

/-- Repaired **polar radial ODE** (Eq. (2.14)) after harmonic time separation
$b(r, t) = e^{-i\omega t} B(r)$:
$\partial_r(f(r)\,\partial_r B(r)) + \left[\frac{\omega^2}{f(r)} - \frac{\ell(\ell+1)}{r^2}\right]
B(r) = 0$ (correcting the printed angular sign from $+$ to $-$). -/
def polarRadialODE (f : ℝ → ℝ) (ℓ : ℕ) (ω : ℝ) (B : ℝ → ℂ) (r : ℝ) : Prop :=
  deriv (fun ρ ↦ (f ρ : ℂ) * deriv B ρ) r +
    (((ω ^ 2 / f r - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 : ℝ) : ℂ)) * B r = 0

theorem polarRadialODE_def (f : ℝ → ℝ) (ℓ : ℕ) (ω : ℝ) (B : ℝ → ℂ) (r : ℝ) :
    polarRadialODE f ℓ ω B r = (deriv (fun ρ ↦ (f ρ : ℂ) * deriv B ρ) r +
      (((ω ^ 2 / f r - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 : ℝ) : ℂ)) * B r = 0) := by rfl

@[simp, grind =]
theorem polarRadialODE_iff (f : ℝ → ℝ) (ℓ : ℕ) (ω : ℝ) (B : ℝ → ℂ) (r : ℝ) :
    polarRadialODE f ℓ ω B r ↔ deriv (fun ρ ↦ (f ρ : ℂ) * deriv B ρ) r +
      (((ω ^ 2 / f r - (ℓ : ℝ) * ((ℓ : ℝ) + 1) / r ^ 2 : ℝ) : ℂ)) * B r = 0 := by
  rw [polarRadialODE_def]

/-- Exact equivalence of the axial and polar radial ODEs (Eq. (2.10) $\leftrightarrow$ repaired
Eq. (2.14)) for any $C^2$ radial profile $B$ when $f(r) \neq 0$ and $f$ is differentiable at
$r$. -/
theorem axialRadialODE_iff_polarRadialODE
    {f : ℝ → ℝ} {B : ℝ → ℂ} {ℓ : ℕ} {ω r : ℝ}
    (hf0 : f r ≠ 0) (hf : DifferentiableAt ℝ f r) (hB : ContDiffAt ℝ 2 B r) :
    axialRadialODE f ℓ ω B r ↔ polarRadialODE f ℓ ω B r := by
  rw [axialRadialODE_iff, polarRadialODE_iff, ← lapse_mul_axialRadialODE_eq hf0 hf hB,
    mul_eq_zero, or_iff_right (Complex.ofReal_ne_zero.mpr hf0)]

/-- Harmonic time reduction of `axialMasterPDE` directly to repaired Eq. (2.14)
`polarRadialODE` under $b(r, t) = e^{-i\omega t} B(r)$. -/
theorem axialMasterPDE_harmonic_polar_iff
    {f : ℝ → ℝ} {B : ℝ → ℂ} {ℓ : ℕ} {ω r t : ℝ}
    (hf0 : f r ≠ 0) (hf : DifferentiableAt ℝ f r) (hB : ContDiffAt ℝ 2 B r) :
    axialMasterPDE f ℓ (fun ρ s ↦ Complex.exp (-Complex.I * (ω : ℂ) * (s : ℂ)) * B ρ) r t ↔
      polarRadialODE f ℓ ω B r :=
  (axialMasterPDE_harmonic_iff hf0 hf hB).trans (axialRadialODE_iff_polarRadialODE hf0 hf hB)

/-- Differentiability of every field-strength component
`fieldStrength (polarPotential Q₁ Q₂ K Y) _ μ ν` at `x` from `C^2` regularity of `(Q₁, Q₂, K)`
and `IsAngularHarmonicMode ℓ Y` (without `C^3` on `Y`). -/
theorem differentiableAt_fieldStrength_polarPotential
    {Q₁ Q₂ K Y : ℝ → ℝ → ℂ} {ℓ : ℕ} {x : Fin 4 → ℝ}
    (hxθ : x 2 ∈ Set.Ioo (0 : ℝ) Real.pi)
    (hQ₁ : ContDiffAt ℝ 2 (Function.uncurry Q₁) (x 1, x 0))
    (hQ₂ : ContDiffAt ℝ 2 (Function.uncurry Q₂) (x 1, x 0))
    (hK : ContDiffAt ℝ 2 (Function.uncurry K) (x 1, x 0))
    (hY : IsAngularHarmonicMode ℓ Y) (μ ν : Fin 4) :
    DifferentiableAt ℝ (fun y ↦ fieldStrength (polarPotential Q₁ Q₂ K Y) y μ ν) x := by
  let A := polarPotential Q₁ Q₂ K Y
  have hF := polarPotential_fieldStrength_nhds hxθ hQ₁ hQ₂ hK hY
  have hY_d : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ Y (y 2) (y 3)) x := by
    have h := ((((isAngularHarmonicMode_iff ℓ Y).mp hY).1 (x 2) hxθ
      (x 3)).differentiableAt two_ne_zero).comp x ((diff_proj_p 2 x).prodMk (diff_proj_p 3 x))
    exact h
  have hP2_d : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ polarAngTwo Y (y 2) (y 3)) x := by
    have h := (diff_polarAng hxθ (x 3) hY).1.comp x ((diff_proj_p 2 x).prodMk (diff_proj_p 3 x))
    exact h
  have hP3_d : DifferentiableAt ℝ (fun y : Fin 4 → ℝ ↦ polarAngThree Y (y 2) (y 3)) x := by
    have h := (diff_polarAng hxθ (x 3) hY).2.comp x ((diff_proj_p 2 x).prodMk (diff_proj_p 3 x))
    exact h
  have h10 : DifferentiableAt ℝ (fun y ↦ fieldStrength A y 1 0) x :=
    (((diff_rt_p (diff_rt_fst_p hQ₁)).fun_sub
      (diff_rt_p (diff_rt_snd_p hQ₂))).fun_mul hY_d).congr_of_eventuallyEq
      (hF.mono fun _ hy ↦ hy.1)
  have h20 : DifferentiableAt ℝ (fun y ↦ fieldStrength A y 2 0) x :=
    (((diff_rt_p (hQ₁.differentiableAt two_ne_zero)).fun_sub
      (diff_rt_p (diff_rt_snd_p hK))).fun_mul hP2_d).congr_of_eventuallyEq
      (hF.mono fun _ hy ↦ hy.2.1)
  have h30 : DifferentiableAt ℝ (fun y ↦ fieldStrength A y 3 0) x :=
    (((diff_rt_p (hQ₁.differentiableAt two_ne_zero)).fun_sub
      (diff_rt_p (diff_rt_snd_p hK))).fun_mul hP3_d).congr_of_eventuallyEq
      (hF.mono fun _ hy ↦ hy.2.2.1)
  have h21 : DifferentiableAt ℝ (fun y ↦ fieldStrength A y 2 1) x :=
    (((diff_rt_p (hQ₂.differentiableAt two_ne_zero)).fun_sub
      (diff_rt_p (diff_rt_fst_p hK))).fun_mul hP2_d).congr_of_eventuallyEq
      (hF.mono fun _ hy ↦ hy.2.2.2.1)
  have h31 : DifferentiableAt ℝ (fun y ↦ fieldStrength A y 3 1) x :=
    (((diff_rt_p (hQ₂.differentiableAt two_ne_zero)).fun_sub
      (diff_rt_p (diff_rt_fst_p hK))).fun_mul hP3_d).congr_of_eventuallyEq
      (hF.mono fun _ hy ↦ hy.2.2.2.2.1)
  have h32 : DifferentiableAt ℝ (fun y ↦ fieldStrength A y 3 2) x :=
    (differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq (hF.mono fun _ hy ↦ hy.2.2.2.2.2)
  have swap {a b : Fin 4} (h : DifferentiableAt ℝ (fun y ↦ fieldStrength A y a b) x) :
      DifferentiableAt ℝ (fun y ↦ fieldStrength A y b a) x := by
    rw [show (fun y ↦ fieldStrength A y b a) = fun y ↦ -fieldStrength A y a b from
      funext fun y ↦ fieldStrength_antisymm A y b a]
    exact h.neg
  fin_cases μ <;> fin_cases ν
  · simp [fieldStrength_self]
  · exact swap h10
  · exact swap h20
  · exact swap h30
  · exact h10
  · simp [fieldStrength_self]
  · exact swap h21
  · exact swap h31
  · exact h20
  · exact h21
  · simp [fieldStrength_self]
  · exact swap h32
  · exact h30
  · exact h31
  · exact h32
  · simp [fieldStrength_self]

end PolarSector

end Papers.arxiv_2604_07371
