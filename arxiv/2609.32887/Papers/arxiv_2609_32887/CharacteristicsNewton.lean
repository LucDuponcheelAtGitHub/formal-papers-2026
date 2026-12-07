module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Imre Fekete, Ferenc Izsák, Vendel P.
   Kupás, "Neural Network-Assisted Refinement of Traditional Schemes for One-Dimensional Scalar
   Conservation Laws", arXiv:2609.32887v1, https://arxiv.org/abs/2609.32887v1, DOI:
   https://doi.org/10.1007/s10444-026-10357-w. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.PeriodicBurgers
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Implicit Characteristic Solver, Newton Iteration, and Training Initial Profiles

This module formalizes the analytical method-of-characteristics reference solver, its Newton
root-finding iteration, and the three parametric families of training initial profiles (Riemann,
piecewise-linear, and trigonometric) for one-dimensional scalar conservation laws from Fekete,
Izsák, and Kupás (`arXiv:2609.32887`), building on `PaperLib.Analysis.PDE.PeriodicBurgers`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2609_32887`:

* **Implicit characteristic residual and Newton iteration**:
  `conservationCharResidual`, `burgersCharResidual`, `conservationCharResidual_id`,
  `burgersNewtonStep`, `hasDerivAt_burgersCharResidual`, `deriv_burgersCharResidual`,
  `burgersNewtonStep_eq_sub_div_deriv`, `burgersNewtonStep_fixedPoint_iff`,
  `eq_burgersClassicalSol_iff_implicit`, `existsUnique_implicit_of_bijective_charMap`,
  `bijective_charMap_prebreaking`, `existsUnique_implicit_prebreaking`,
  `burgersClassicalSol_mem_range`, `abs_burgersClassicalSol_le`.
* **Trigonometric initial profile, critical breaking time, and stationary shock symmetry**:
  `trigInitProfile`, `trigInitDeriv`, `hasDerivAt_trigInitProfile`, `deriv_trigInitProfile`,
  `periodic_trigInitProfile`, `integral_trigInitProfile_neg_one_one`, `sInf_range_trigInitDeriv`,
  `range_trigInitProfile`, `burgersNewtonStep_trigInitProfile`,
  `surjective_charMap_trigInitProfile`, `strictMono_charMap_trigInitProfile`,
  `bijective_charMap_trigInitProfile`, `existsUnique_implicit_trigInitProfile`,
  `burgersClassicalSol_trigInitProfile_mem_Icc`,
  `isClassicalConservationSolution_trigInitProfile`,
  `periodicMass_burgersClassicalSol_trigInitProfile`, `not_injective_charMap_trigInitProfile`,
  `trigBreakingTime_experiment_mem_Ioo`, `bijective_charMap_trigInitProfile_experiment_init`,
  `not_injective_charMap_trigInitProfile_experiment_final`, `trigShockCenter`,
  `trigInitProfile_symm`, `burgersClassicalSol_trigInitProfile_symm`,
  `rankineHugoniotSpeed_burgersFlux_neg`, `isStrictLaxShock_burgersFlux_stationary`.
* **Riemann and piecewise-linear training profiles**:
  `riemannInitProfile`, `riemannInitProfile_of_lt`, `riemannInitProfile_of_gt`,
  `riemannInitProfile_self`, `riemannInitProfile_mem_uIcc`, `piecewiseLinearInitProfile`,
  `piecewiseLinearInitProfile_of_le`, `piecewiseLinearInitProfile_of_ge`,
  `piecewiseLinearInitProfile_of_gt`, `piecewiseLinearInitProfile_of_mem_Ioo`,
  `continuous_piecewiseLinearInitProfile`, `piecewiseLinearInitProfile_mem_uIcc`.

## Source correspondence

- Source file: `main.tex`.
- Appendix `\label{secA1}`, `\eqref{impl_char2}` (lines 1621–1641): `conservationCharResidual`,
  `burgersCharResidual`, `conservationCharResidual_id`, `burgersNewtonStep`,
  `hasDerivAt_burgersCharResidual`, `burgersNewtonStep_eq_sub_div_deriv`,
  `burgersNewtonStep_fixedPoint_iff`, `eq_burgersClassicalSol_iff_implicit`,
  `bijective_charMap_prebreaking`, `existsUnique_implicit_prebreaking`,
  `burgersClassicalSol_mem_range`, `abs_burgersClassicalSol_le`.
- Appendix `\label{secA1}` trigonometric analysis & stationary shock (lines 1642–1663) and
  `\label{learning_G_sect}` (lines 1217–1220): `trigInitProfile`, `trigInitDeriv`,
  `hasDerivAt_trigInitProfile`, `periodic_trigInitProfile`,
  `integral_trigInitProfile_neg_one_one`, `sInf_range_trigInitDeriv`, `range_trigInitProfile`,
  `burgersNewtonStep_trigInitProfile`, `strictMono_charMap_trigInitProfile`,
  `bijective_charMap_trigInitProfile`, `existsUnique_implicit_trigInitProfile`,
  `burgersClassicalSol_trigInitProfile_mem_Icc`,
  `isClassicalConservationSolution_trigInitProfile`,
  `periodicMass_burgersClassicalSol_trigInitProfile`,
  `not_injective_charMap_trigInitProfile`, `trigBreakingTime_experiment_mem_Ioo`,
  `bijective_charMap_trigInitProfile_experiment_init`,
  `not_injective_charMap_trigInitProfile_experiment_final`, `trigShockCenter`,
  `trigInitProfile_symm`, `burgersClassicalSol_trigInitProfile_symm`,
  `rankineHugoniotSpeed_burgersFlux_neg`, `isStrictLaxShock_burgersFlux_stationary`.
- Training dataset initial profiles (lines 1132–1161): `riemannInitProfile`,
  `riemannInitProfile_of_lt`, `riemannInitProfile_of_gt`, `riemannInitProfile_mem_uIcc`,
  `piecewiseLinearInitProfile`, `piecewiseLinearInitProfile_of_le`,
  `piecewiseLinearInitProfile_of_ge`, `piecewiseLinearInitProfile_of_gt`,
  `piecewiseLinearInitProfile_of_mem_Ioo`, `continuous_piecewiseLinearInitProfile`,
  `piecewiseLinearInitProfile_mem_uIcc`.
-/

@[expose] public section

namespace Papers.arxiv_2609_32887

open Set Filter Topology MeasureTheory

/-! ### Implicit characteristic equation and Newton iteration -/

section ImplicitCharacteristics

/-- Implicit characteristic residual $F(u) = g(x - f'(u) t) - u$ for a one-dimensional scalar
conservation law $\partial_t u + \partial_x(f(u)) = 0$ with initial profile `g` and characteristic
speed `f'`. -/
def conservationCharResidual (g f' : ℝ → ℝ) (t x u : ℝ) : ℝ :=
  g (x - f' u * t) - u

theorem conservationCharResidual_def (g f' : ℝ → ℝ) (t x u : ℝ) :
    conservationCharResidual g f' t x u = g (x - f' u * t) - u := rfl

/-- Implicit characteristic residual $F(u) = g(x - t u) - u$ for inviscid Burgers' equation
$\partial_t u + \partial_x(u^2 / 2) = 0$ with initial profile `g`. -/
def burgersCharResidual (g : ℝ → ℝ) (t x u : ℝ) : ℝ :=
  g (x - t * u) - u

theorem burgersCharResidual_def (g : ℝ → ℝ) (t x u : ℝ) :
    burgersCharResidual g t x u = g (x - t * u) - u := rfl

/-- For the inviscid Burgers characteristic speed `f' = id`, `conservationCharResidual` reduces to
`burgersCharResidual`. -/
@[simp, grind =]
theorem conservationCharResidual_id (g : ℝ → ℝ) (t x u : ℝ) :
    conservationCharResidual g id t x u = burgersCharResidual g t x u := by
  rw [conservationCharResidual_def, burgersCharResidual_def, id_eq, mul_comm]

@[simp, grind =]
theorem burgersCharResidual_zero_time (g : ℝ → ℝ) (x u : ℝ) :
    burgersCharResidual g 0 x u = g x - u := by
  rw [burgersCharResidual_def, zero_mul, sub_zero]

@[grind =]
theorem burgersCharResidual_eq_zero_iff (g : ℝ → ℝ) (t x u : ℝ) :
    burgersCharResidual g t x u = 0 ↔ u = g (x - t * u) := by
  rw [burgersCharResidual_def, sub_eq_zero, eq_comm]

/-- Single Newton iteration step $u \mapsto u + \frac{g(x - t u) - u}{t g'(x - t u) + 1}$ for
approximating the root of `burgersCharResidual g t x`. -/
noncomputable def burgersNewtonStep (g g' : ℝ → ℝ) (t x u : ℝ) : ℝ :=
  u + (g (x - t * u) - u) / (t * g' (x - t * u) + 1)

theorem burgersNewtonStep_def (g g' : ℝ → ℝ) (t x u : ℝ) :
    burgersNewtonStep g g' t x u = u + (g (x - t * u) - u) / (t * g' (x - t * u) + 1) := rfl

@[simp, grind =]
theorem burgersNewtonStep_zero_time (g g' : ℝ → ℝ) (x u : ℝ) :
    burgersNewtonStep g g' 0 x u = g x := by
  rw [burgersNewtonStep_def, zero_mul, sub_zero, zero_mul, zero_add, div_one, add_sub_cancel]

/-- Derivative of the Burgers characteristic residual $u \mapsto g(x - t u) - u$: if `g` has
derivative `g' (x - t * u)` at `x - t * u`, then `burgersCharResidual g t x` has derivative
`-(t * g' (x - t * u) + 1)` at `u`. -/
theorem hasDerivAt_burgersCharResidual {g g' : ℝ → ℝ} {t x u : ℝ}
    (hg : HasDerivAt g (g' (x - t * u)) (x - t * u)) :
    HasDerivAt (burgersCharResidual g t x) (-(t * g' (x - t * u) + 1)) u := by
  have hin : HasDerivAt (fun v : ℝ ↦ x - t * v) (-t) u :=
    ((hasDerivAt_const u x).sub ((hasDerivAt_id u).const_mul t)).congr_deriv (by ring)
  exact (((hg.comp u hin).sub (hasDerivAt_id u)).congr_of_eventuallyEq
    (Eventually.of_forall fun v ↦ (burgersCharResidual_def g t x v).symm)).congr_deriv (by ring)

/-- Explicit formula for `deriv (burgersCharResidual g t x) u` when `g` has derivative
`g' (x - t * u)` at `x - t * u`. -/
theorem deriv_burgersCharResidual {g g' : ℝ → ℝ} {t x u : ℝ}
    (hg : HasDerivAt g (g' (x - t * u)) (x - t * u)) :
    deriv (burgersCharResidual g t x) u = -(t * g' (x - t * u) + 1) :=
  (hasDerivAt_burgersCharResidual hg).deriv

/-- Equivalence between `burgersNewtonStep` and the standard Newton update
$u - F(u) / F'(u)$ whenever $t g'(x - t u) + 1 \neq 0$ and `g` is differentiable at
`x - t * u`. -/
theorem burgersNewtonStep_eq_sub_div_deriv {g g' : ℝ → ℝ} {t x u : ℝ}
    (hne : t * g' (x - t * u) + 1 ≠ 0)
    (hg : HasDerivAt g (g' (x - t * u)) (x - t * u)) :
    burgersNewtonStep g g' t x u =
      u - burgersCharResidual g t x u / deriv (burgersCharResidual g t x) u := by
  rw [burgersNewtonStep_def, burgersCharResidual_def, deriv_burgersCharResidual hg]
  have hneg : -(t * g' (x - t * u) + 1) ≠ 0 := neg_ne_zero.mpr hne
  field_simp [hne, hneg]
  ring

/-- Fixed-point characterization of `burgersNewtonStep`: when the Newton denominator
`t * g' (x - t * u) + 1` is nonzero, `u` is a fixed point of `burgersNewtonStep g g' t x` if and
only if `u = g (x - t * u)`. -/
theorem burgersNewtonStep_fixedPoint_iff {g g' : ℝ → ℝ} {t x u : ℝ}
    (hne : t * g' (x - t * u) + 1 ≠ 0) :
    burgersNewtonStep g g' t x u = u ↔ u = g (x - t * u) := by
  rw [burgersNewtonStep_def, add_eq_left, div_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl (by linarith)⟩
  linarith [h.resolve_right hne]

/-- Characterization of the classical Burgers solution via the implicit characteristic equation:
when `TauCeti.PDE.charMap g t` is bijective, `u = g (x - t * u)` if and only if
`u = TauCeti.PDE.burgersClassicalSol g t x`. -/
theorem eq_burgersClassicalSol_iff_implicit {g : ℝ → ℝ} {t : ℝ}
    (hbij : Function.Bijective (TauCeti.PDE.charMap g t)) (x u : ℝ) :
    u = g (x - t * u) ↔ u = TauCeti.PDE.burgersClassicalSol g t x := by
  refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
  · set ξ : ℝ := x - t * u
    have hchar : ξ + t * g ξ = x := by
      have hu' : g ξ = u := hu.symm
      rw [hu']
      dsimp [ξ]
      ring
    have hfoot : TauCeti.PDE.burgersFoot g t x = ξ := by
      rw [← hchar]
      exact TauCeti.PDE.burgersFoot_charMap hbij.1 ξ
    rw [TauCeti.PDE.burgersClassicalSol_def, hfoot, ← hu]
  · rw [hu]
    exact TauCeti.PDE.burgersClassicalSol_implicit hbij.2 x

/-- Unique solvability of the implicit Burgers characteristic equation `u = g (x - t * u)` at
every spatial point `x` whenever `TauCeti.PDE.charMap g t` is bijective. -/
theorem existsUnique_implicit_of_bijective_charMap {g : ℝ → ℝ} {t : ℝ}
    (hbij : Function.Bijective (TauCeti.PDE.charMap g t)) (x : ℝ) :
    ∃! u : ℝ, u = g (x - t * u) := by
  refine ⟨TauCeti.PDE.burgersClassicalSol g t x,
    TauCeti.PDE.burgersClassicalSol_implicit hbij.2 x, fun u hu ↦ ?_⟩
  exact (eq_burgersClassicalSol_iff_implicit hbij x u).mp hu

/-- Pre-breaking global bijectivity of `TauCeti.PDE.charMap g t` for `0 ≤ t < 1 / M` when `g'` is
bounded below by `-M` (`M > 0`). -/
theorem bijective_charMap_prebreaking {g g' : ℝ → ℝ} {M t : ℝ}
    (hg : ∀ ξ, HasDerivAt g (g' ξ) ξ) (hM : 0 < M) (hlow : ∀ ξ, -M ≤ g' ξ)
    (ht0 : 0 ≤ t) (ht : t < 1 / M) :
    Function.Bijective (TauCeti.PDE.charMap g t) :=
  TauCeti.PDE.bijective_charMap_of_lt_inv_neg_inf hg hlow (neg_lt_zero.mpr hM) ht0
    (by simpa [div_neg, neg_div] using ht)

/-- Pre-breaking unique solvability of the implicit characteristic equation `u = g (x - t * u)`
for `0 ≤ t < 1 / M` when `g'` is bounded below by `-M` (`M > 0`). -/
theorem existsUnique_implicit_prebreaking {g g' : ℝ → ℝ} {M t : ℝ}
    (hg : ∀ ξ, HasDerivAt g (g' ξ) ξ) (hM : 0 < M) (hlow : ∀ ξ, -M ≤ g' ξ)
    (ht0 : 0 ≤ t) (ht : t < 1 / M) (x : ℝ) :
    ∃! u : ℝ, u = g (x - t * u) :=
  existsUnique_implicit_of_bijective_charMap (bijective_charMap_prebreaking hg hM hlow ht0 ht) x

/-- Range preservation for `TauCeti.PDE.burgersClassicalSol`: every value of
`burgersClassicalSol g t` belongs to `Set.range g`. -/
theorem burgersClassicalSol_mem_range (g : ℝ → ℝ) (t x : ℝ) :
    TauCeti.PDE.burgersClassicalSol g t x ∈ Set.range g :=
  ⟨TauCeti.PDE.burgersFoot g t x, (TauCeti.PDE.burgersClassicalSol_def g t x).symm⟩

/-- Uniform $L^\infty$ amplitude preservation for `TauCeti.PDE.burgersClassicalSol`: if
`|g ξ| ≤ B` for all `ξ ∈ ℝ`, then `|burgersClassicalSol g t x| ≤ B` for all `t, x ∈ ℝ`. -/
theorem abs_burgersClassicalSol_le {g : ℝ → ℝ} {B : ℝ} (hB : ∀ ξ, |g ξ| ≤ B) (t x : ℝ) :
    |TauCeti.PDE.burgersClassicalSol g t x| ≤ B := by
  rw [TauCeti.PDE.burgersClassicalSol_def]
  exact hB (TauCeti.PDE.burgersFoot g t x)

end ImplicitCharacteristics

/-! ### Trigonometric initial profile, critical breaking time, and stationary shock -/

section TrigonometricProfile

/-- Trigonometric training initial profile $g(x) = r_3 \sin(\pi x + r_2)$. -/
noncomputable def trigInitProfile (r₂ r₃ x : ℝ) : ℝ :=
  r₃ * Real.sin (Real.pi * x + r₂)

theorem trigInitProfile_def (r₂ r₃ x : ℝ) :
    trigInitProfile r₂ r₃ x = r₃ * Real.sin (Real.pi * x + r₂) := rfl

/-- Spatial derivative $g'(x) = \pi r_3 \cos(\pi x + r_2)$ of `trigInitProfile r₂ r₃`. -/
noncomputable def trigInitDeriv (r₂ r₃ x : ℝ) : ℝ :=
  Real.pi * r₃ * Real.cos (Real.pi * x + r₂)

theorem trigInitDeriv_def (r₂ r₃ x : ℝ) :
    trigInitDeriv r₂ r₃ x = Real.pi * r₃ * Real.cos (Real.pi * x + r₂) := rfl

@[simp, grind =]
theorem trigInitProfile_zero_amp (r₂ x : ℝ) : trigInitProfile r₂ 0 x = 0 := by
  rw [trigInitProfile_def, zero_mul]

@[simp, grind =]
theorem trigInitDeriv_zero_amp (r₂ x : ℝ) : trigInitDeriv r₂ 0 x = 0 := by
  rw [trigInitDeriv_def, mul_zero, zero_mul]

/-- Pointwise derivative `HasDerivAt (trigInitProfile r₂ r₃) (trigInitDeriv r₂ r₃ x) x`. -/
theorem hasDerivAt_trigInitProfile (r₂ r₃ x : ℝ) :
    HasDerivAt (trigInitProfile r₂ r₃) (trigInitDeriv r₂ r₃ x) x := by
  have hin : HasDerivAt (fun y : ℝ ↦ Real.pi * y + r₂) Real.pi x :=
    (((hasDerivAt_id x).const_mul Real.pi).add_const r₂).congr_deriv (by ring)
  exact ((((Real.hasDerivAt_sin (Real.pi * x + r₂)).comp x hin).const_mul
    r₃).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (trigInitProfile_def r₂ r₃ y).symm)).congr_deriv
        (by rw [trigInitDeriv_def]; ring)

/-- Derivative evaluation `deriv (trigInitProfile r₂ r₃) x = trigInitDeriv r₂ r₃ x`. -/
@[simp]
theorem deriv_trigInitProfile (r₂ r₃ x : ℝ) :
    deriv (trigInitProfile r₂ r₃) x = trigInitDeriv r₂ r₃ x :=
  (hasDerivAt_trigInitProfile r₂ r₃ x).deriv

/-- Continuity of `trigInitProfile r₂ r₃` on `ℝ`. -/
theorem continuous_trigInitProfile (r₂ r₃ : ℝ) : Continuous (trigInitProfile r₂ r₃) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_trigInitProfile r₂ r₃ x).continuousAt

/-- Spatial `2`-periodicity of `trigInitProfile r₂ r₃` (a full sine wave over `[-1, 1]`). -/
theorem periodic_trigInitProfile (r₂ r₃ : ℝ) :
    Function.Periodic (trigInitProfile r₂ r₃) 2 := fun x ↦ by
  rw [trigInitProfile_def, trigInitProfile_def,
    show Real.pi * (x + 2) + r₂ = Real.pi * x + r₂ + 2 * Real.pi by ring,
    Real.sin_add_two_pi]

/-- Zero total mass of `trigInitProfile r₂ r₃` over one full period `[-1, 1]`. -/
theorem integral_trigInitProfile_neg_one_one (r₂ r₃ : ℝ) :
    (∫ x in (-1 : ℝ)..1, trigInitProfile r₂ r₃ x) = 0 := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  let F : ℝ → ℝ := fun x ↦ -(r₃ / Real.pi) * Real.cos (Real.pi * x + r₂)
  have hF : ∀ x ∈ uIcc (-1 : ℝ) 1, HasDerivAt F (trigInitProfile r₂ r₃ x) x := fun x _ ↦ by
    have hin : HasDerivAt (fun y : ℝ ↦ Real.pi * y + r₂) Real.pi x :=
      (((hasDerivAt_id x).const_mul Real.pi).add_const r₂).congr_deriv (by ring)
    refine (((Real.hasDerivAt_cos (Real.pi * x + r₂)).comp x hin).const_mul
      (-(r₃ / Real.pi))).congr_deriv ?_
    rw [trigInitProfile_def]
    field_simp [hpi]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((continuous_trigInitProfile r₂ r₃).intervalIntegrable _ _)]
  dsimp [F]
  rw [show Real.pi * 1 + r₂ = Real.pi * (-1) + r₂ + 2 * Real.pi by ring, Real.cos_add_two_pi,
    sub_self]

/-- Stationary shock center $x_s = (\pi - r_2) / \pi$ of `trigInitProfile r₂ r₃`. -/
noncomputable def trigShockCenter (r₂ : ℝ) : ℝ :=
  (Real.pi - r₂) / Real.pi

theorem trigShockCenter_def (r₂ : ℝ) :
    trigShockCenter r₂ = (Real.pi - r₂) / Real.pi := rfl

private lemma pi_mul_trigShockCenter_add (r₂ : ℝ) :
    Real.pi * trigShockCenter r₂ + r₂ = Real.pi := by
  rw [trigShockCenter_def, mul_div_cancel₀ _ Real.pi_pos.ne', sub_add_cancel]

@[simp, grind =]
theorem trigInitProfile_trigShockCenter (r₂ r₃ : ℝ) :
    trigInitProfile r₂ r₃ (trigShockCenter r₂) = 0 := by
  rw [trigInitProfile_def, pi_mul_trigShockCenter_add, Real.sin_pi, mul_zero]

@[simp, grind =]
theorem trigInitDeriv_trigShockCenter (r₂ r₃ : ℝ) :
    trigInitDeriv r₂ r₃ (trigShockCenter r₂) = -Real.pi * r₃ := by
  rw [trigInitDeriv_def, pi_mul_trigShockCenter_add, Real.cos_pi]
  ring

/-- Exact infimum $\inf_{x \in \mathbb{R}} g'(x) = -\pi r_3$ for `trigInitDeriv r₂ r₃` when
`0 ≤ r₃`. -/
theorem sInf_range_trigInitDeriv {r₃ : ℝ} (hr₃ : 0 ≤ r₃) (r₂ : ℝ) :
    sInf (Set.range (trigInitDeriv r₂ r₃)) = -Real.pi * r₃ := by
  refine IsLeast.csInf_eq ⟨⟨trigShockCenter r₂, trigInitDeriv_trigShockCenter r₂ r₃⟩, ?_⟩
  rintro _ ⟨x, rfl⟩
  rw [trigInitDeriv_def]
  have hmul := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (Real.pi * x + r₂))
    (mul_nonneg Real.pi_pos.le hr₃)
  linarith

/-- Exact spatial range `Set.range (trigInitProfile r₂ r₃) = [-r₃, r₃]` when `0 ≤ r₃`. -/
theorem range_trigInitProfile {r₃ : ℝ} (hr₃ : 0 ≤ r₃) (r₂ : ℝ) :
    Set.range (trigInitProfile r₂ r₃) = Set.Icc (-r₃) r₃ := by
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  refine Subset.antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨x, rfl⟩
    rw [trigInitProfile_def]
    exact ⟨by linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_sin (Real.pi * x + r₂)) hr₃],
      by linarith [mul_le_mul_of_nonneg_left (Real.sin_le_one (Real.pi * x + r₂)) hr₃]⟩
  · set x₁ : ℝ := (-Real.pi / 2 - r₂) / Real.pi
    set x₂ : ℝ := (Real.pi / 2 - r₂) / Real.pi
    have hx₁₂ : x₁ ≤ x₂ := div_le_div_of_nonneg_right (by linarith [Real.pi_pos]) Real.pi_pos.le
    have hv₁ : trigInitProfile r₂ r₃ x₁ = -r₃ := by
      rw [trigInitProfile_def]
      have harg : Real.pi * x₁ + r₂ = -(Real.pi / 2) := by dsimp [x₁]; field_simp [hpi]; ring
      rw [harg, Real.sin_neg, Real.sin_pi_div_two]
      ring
    have hv₂ : trigInitProfile r₂ r₃ x₂ = r₃ := by
      rw [trigInitProfile_def]
      have harg : Real.pi * x₂ + r₂ = Real.pi / 2 := by dsimp [x₂]; field_simp [hpi]; ring
      rw [harg, Real.sin_pi_div_two, mul_one]
    obtain ⟨x, _, hx⟩ := intermediate_value_Icc hx₁₂
      (continuous_trigInitProfile r₂ r₃).continuousOn (by rwa [hv₁, hv₂])
    exact ⟨x, hx⟩

/-- Explicit Newton step formula for the trigonometric profile `trigInitProfile r₂ r₃`. -/
theorem burgersNewtonStep_trigInitProfile (r₂ r₃ t x u : ℝ) :
    burgersNewtonStep (trigInitProfile r₂ r₃) (trigInitDeriv r₂ r₃) t x u =
      u + (r₃ * Real.sin (Real.pi * (x - t * u) + r₂) - u) /
        (t * Real.pi * r₃ * Real.cos (Real.pi * (x - t * u) + r₂) + 1) := by
  rw [burgersNewtonStep_def, trigInitProfile_def, trigInitDeriv_def]
  congr 2
  ring

/-- Global surjectivity of `TauCeti.PDE.charMap (trigInitProfile r₂ r₃) t` for all `r₂, r₃, t`
by boundedness of `trigInitProfile r₂ r₃`. -/
theorem surjective_charMap_trigInitProfile (r₂ r₃ t : ℝ) :
    Function.Surjective (TauCeti.PDE.charMap (trigInitProfile r₂ r₃) t) := fun y ↦ by
  set B : ℝ := |t * r₃|
  have hB : 0 ≤ B := abs_nonneg _
  have habs : ∀ ξ, |t * trigInitProfile r₂ r₃ ξ| ≤ B := fun ξ ↦ by
    rw [trigInitProfile_def, ← mul_assoc, abs_mul]
    exact mul_le_of_le_one_right hB (Real.abs_sin_le_one _)
  have hlo : TauCeti.PDE.charMap (trigInitProfile r₂ r₃) t (y - B) ≤ y := by
    rw [TauCeti.PDE.charMap_apply]
    linarith [le_abs_self (t * trigInitProfile r₂ r₃ (y - B)), habs (y - B)]
  have hhi : y ≤ TauCeti.PDE.charMap (trigInitProfile r₂ r₃) t (y + B) := by
    rw [TauCeti.PDE.charMap_apply]
    linarith [neg_le_abs (t * trigInitProfile r₂ r₃ (y + B)), habs (y + B)]
  have hcont : Continuous (TauCeti.PDE.charMap (trigInitProfile r₂ r₃) t) :=
    continuous_iff_continuousAt.mpr fun ξ ↦
      (TauCeti.PDE.hasDerivAt_charMap_space (hasDerivAt_trigInitProfile r₂ r₃ ξ)).continuousAt
  obtain ⟨ξ, _, hξ⟩ := intermediate_value_Icc (by linarith : y - B ≤ y + B)
    hcont.continuousOn ⟨hlo, hhi⟩
  exact ⟨ξ, hξ⟩

/-- Non-crossing characteristics up to and including the critical breaking time
$t \le 1 / (\pi r_3)$: `TauCeti.PDE.charMap (trigInitProfile r₂ r₃) t` is strictly increasing on
`ℝ` whenever `0 < r₃` and `0 ≤ t ≤ 1 / (Real.pi * r₃)`. -/
theorem strictMono_charMap_trigInitProfile (r₂ : ℝ) {r₃ t : ℝ}
    (hr₃ : 0 < r₃) (ht0 : 0 ≤ t) (ht : t ≤ 1 / (Real.pi * r₃)) :
    StrictMono (TauCeti.PDE.charMap (trigInitProfile r₂ r₃) t) := fun ξ₁ ξ₂ hξ ↦ by
  rw [TauCeti.PDE.charMap_apply, TauCeti.PDE.charMap_apply, trigInitProfile_def,
    trigInitProfile_def]
  rcases eq_or_lt_of_le ht0 with rfl | htpos
  · simpa using hξ
  · set δ : ℝ := Real.pi * (ξ₂ - ξ₁) / 2
    set μ : ℝ := (Real.pi * ξ₁ + r₂ + (Real.pi * ξ₂ + r₂)) / 2
    have hδ : 0 < δ := by dsimp [δ]; exact div_pos (mul_pos Real.pi_pos (sub_pos.mpr hξ)) two_pos
    have hdiff_sin : Real.sin (Real.pi * ξ₁ + r₂) - Real.sin (Real.pi * ξ₂ + r₂) =
        -2 * Real.cos μ * Real.sin δ := by
      rw [show Real.pi * ξ₁ + r₂ = μ - δ by dsimp [μ, δ]; ring,
        show Real.pi * ξ₂ + r₂ = μ + δ by dsimp [μ, δ]; ring, Real.sin_sub, Real.sin_add]
      ring
    have habs_sin : |Real.sin (Real.pi * ξ₁ + r₂) - Real.sin (Real.pi * ξ₂ + r₂)| <
        Real.pi * (ξ₂ - ξ₁) := by
      calc |Real.sin (Real.pi * ξ₁ + r₂) - Real.sin (Real.pi * ξ₂ + r₂)|
          = 2 * |Real.cos μ| * |Real.sin δ| := by
              rw [hdiff_sin, abs_mul, abs_mul, abs_neg, abs_of_pos two_pos]
        _ ≤ 2 * 1 * |Real.sin δ| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one μ) two_pos.le) (abs_nonneg _)
        _ < 2 * 1 * |δ| :=
              mul_lt_mul_of_pos_left (Real.abs_sin_lt_abs hδ.ne') (by norm_num)
        _ = Real.pi * (ξ₂ - ξ₁) := by rw [abs_of_pos hδ]; dsimp [δ]; ring
    have htr₃_pos : 0 < t * r₃ := mul_pos htpos hr₃
    have hpir₃_pos : 0 < Real.pi * r₃ := mul_pos Real.pi_pos hr₃
    have ht_prod : t * (Real.pi * r₃) ≤ 1 := by
      have h := mul_le_mul_of_nonneg_right ht hpir₃_pos.le
      rwa [one_div_mul_cancel hpir₃_pos.ne'] at h
    have hstep1 : t * r₃ * (Real.sin (Real.pi * ξ₁ + r₂) - Real.sin (Real.pi * ξ₂ + r₂)) <
        t * r₃ * (Real.pi * (ξ₂ - ξ₁)) :=
      (mul_le_mul_of_nonneg_left (le_abs_self _) htr₃_pos.le).trans_lt
        (mul_lt_mul_of_pos_left habs_sin htr₃_pos)
    have hstep2 : t * r₃ * (Real.pi * (ξ₂ - ξ₁)) ≤ ξ₂ - ξ₁ := by
      calc t * r₃ * (Real.pi * (ξ₂ - ξ₁))
          = t * (Real.pi * r₃) * (ξ₂ - ξ₁) := by ring
        _ ≤ 1 * (ξ₂ - ξ₁) := mul_le_mul_of_nonneg_right ht_prod (sub_pos.mpr hξ).le
        _ = ξ₂ - ξ₁ := one_mul _
    linarith

/-- Global bijectivity of `TauCeti.PDE.charMap (trigInitProfile r₂ r₃) t` for all
`0 ≤ t ≤ 1 / (Real.pi * r₃)` (`0 < r₃`), including the critical breaking time
$t = 1 / (\pi r_3)$. -/
theorem bijective_charMap_trigInitProfile (r₂ : ℝ) {r₃ t : ℝ}
    (hr₃ : 0 < r₃) (ht0 : 0 ≤ t) (ht : t ≤ 1 / (Real.pi * r₃)) :
    Function.Bijective (TauCeti.PDE.charMap (trigInitProfile r₂ r₃) t) :=
  ⟨(strictMono_charMap_trigInitProfile r₂ hr₃ ht0 ht).injective,
    surjective_charMap_trigInitProfile r₂ r₃ t⟩

/-- Unique solvability of the implicit characteristic equation
`u = trigInitProfile r₂ r₃ (x - t * u)` for all `0 ≤ t ≤ 1 / (Real.pi * r₃)` (`0 < r₃`). -/
theorem existsUnique_implicit_trigInitProfile (r₂ : ℝ) {r₃ t : ℝ}
    (hr₃ : 0 < r₃) (ht0 : 0 ≤ t) (ht : t ≤ 1 / (Real.pi * r₃)) (x : ℝ) :
    ∃! u : ℝ, u = trigInitProfile r₂ r₃ (x - t * u) :=
  existsUnique_implicit_of_bijective_charMap (bijective_charMap_trigInitProfile r₂ hr₃ ht0 ht) x

/-- Every value of `TauCeti.PDE.burgersClassicalSol (trigInitProfile r₂ r₃) t` lies in
`Set.Icc (-r₃) r₃` when `0 ≤ r₃`. -/
theorem burgersClassicalSol_trigInitProfile_mem_Icc (r₂ : ℝ) {r₃ : ℝ}
    (hr₃ : 0 ≤ r₃) (t x : ℝ) :
    TauCeti.PDE.burgersClassicalSol (trigInitProfile r₂ r₃) t x ∈ Set.Icc (-r₃) r₃ := by
  rw [← range_trigInitProfile hr₃ r₂]
  exact burgersClassicalSol_mem_range (trigInitProfile r₂ r₃) t x

/-- Classical inviscid Burgers PDE satisfaction on `[0, 1 / (π r₃)) × ℝ` for the trigonometric
initial profile `trigInitProfile r₂ r₃` (`0 < r₃`). -/
theorem isClassicalConservationSolution_trigInitProfile (r₂ : ℝ) {r₃ : ℝ} (hr₃ : 0 < r₃) :
    TauCeti.PDE.IsClassicalConservationSolution TauCeti.PDE.burgersFlux
      (Set.Ico 0 (1 / (Real.pi * r₃))) Set.univ
      (fun q ↦ TauCeti.PDE.burgersClassicalSol (trigInitProfile r₂ r₃) q.1 q.2) := by
  have hpir₃ : 0 < Real.pi * r₃ := mul_pos Real.pi_pos hr₃
  exact TauCeti.PDE.isClassicalConservationSolution_burgersClassicalSol
    (hasDerivAt_trigInitProfile r₂ r₃) hpir₃
    (fun ξ ↦ by
      rw [trigInitDeriv_def]
      linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (Real.pi * ξ + r₂)) hpir₃.le])
    ⟨Real.pi * r₃, forall_mem_range.2 fun ξ ↦ by
      rw [trigInitDeriv_def]
      linarith [mul_le_mul_of_nonneg_left (Real.cos_le_one (Real.pi * ξ + r₂)) hpir₃.le]⟩

/-- Zero `[-1, 1]` periodic mass of `TauCeti.PDE.burgersClassicalSol (trigInitProfile r₂ r₃) t`
throughout the pre-breaking interval `t ∈ Set.Ico 0 (1 / (Real.pi * r₃))` (`0 < r₃`). -/
theorem periodicMass_burgersClassicalSol_trigInitProfile (r₂ : ℝ) {r₃ t : ℝ}
    (hr₃ : 0 < r₃) (ht : t ∈ Set.Ico 0 (1 / (Real.pi * r₃))) :
    TauCeti.PDE.periodicMass (-1) 2
      (TauCeti.PDE.burgersClassicalSol (trigInitProfile r₂ r₃) t) = 0 := by
  have hpir₃ : 0 < Real.pi * r₃ := mul_pos Real.pi_pos hr₃
  have hcont' : Continuous (trigInitDeriv r₂ r₃) := by
    rw [show trigInitDeriv r₂ r₃ = fun x ↦ Real.pi * r₃ * Real.cos (Real.pi * x + r₂) from
      funext (trigInitDeriv_def r₂ r₃)]
    fun_prop
  rw [TauCeti.PDE.periodicMass_burgersClassicalSol_eq (hasDerivAt_trigInitProfile r₂ r₃) hcont'
    (periodic_trigInitProfile r₂ r₃) two_ne_zero hpir₃
    (fun ξ ↦ by
      rw [trigInitDeriv_def]
      linarith [mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (Real.pi * ξ + r₂)) hpir₃.le])
    (-1) ht, TauCeti.PDE.periodicMass_def, show (-1 : ℝ) + 2 = 1 by norm_num]
  exact integral_trigInitProfile_neg_one_one r₂ r₃

/-- Post-breaking characteristic crossing: for `0 < r₃` and `1 / (Real.pi * r₃) < t`,
`TauCeti.PDE.charMap (trigInitProfile r₂ r₃) t` is not injective. -/
theorem not_injective_charMap_trigInitProfile (r₂ : ℝ) {r₃ t : ℝ}
    (hr₃ : 0 < r₃) (ht : 1 / (Real.pi * r₃) < t) :
    ¬ Function.Injective (TauCeti.PDE.charMap (trigInitProfile r₂ r₃) t) := by
  have hpir₃ : 0 < Real.pi * r₃ := mul_pos Real.pi_pos hr₃
  have ht_pos : 0 < t := (one_div_pos.mpr hpir₃).trans ht
  have hd : HasDerivAt (trigInitProfile r₂ r₃) (-Real.pi * r₃) (trigShockCenter r₂) :=
    (trigInitDeriv_trigShockCenter r₂ r₃) ▸
      hasDerivAt_trigInitProfile r₂ r₃ (trigShockCenter r₂)
  have hlt : -Real.pi * r₃ < -1 / t := by
    rw [lt_div_iff₀ ht_pos]
    have hmul := mul_lt_mul_of_pos_right ht hpir₃
    rw [one_div_mul_cancel hpir₃.ne'] at hmul
    linarith
  exact TauCeti.PDE.not_injective_charMap_of_periodic (continuous_trigInitProfile r₂ r₃)
    (periodic_trigInitProfile r₂ r₃) two_ne_zero hd ht_pos hlt

/-- For the trigonometric test amplitude `r₃ = 0.62`, the exact shock formation time
`1 / (Real.pi * 0.62)` lies strictly inside the simulation window `(0.4375, 0.6875)`. -/
theorem trigBreakingTime_experiment_mem_Ioo :
    1 / (Real.pi * (0.62 : ℝ)) ∈ Set.Ioo (0.4375 : ℝ) 0.6875 := by
  have hden : 0 < Real.pi * (0.62 : ℝ) := mul_pos Real.pi_pos (by norm_num)
  refine ⟨?_, ?_⟩
  · rw [lt_div_iff₀ hden]
    linarith [Real.pi_lt_d2]
  · rw [div_lt_iff₀ hden]
    linarith [Real.pi_gt_d2]

/-- At the initial simulation time `t₀ = 0.4375` for `u₀(x) = 0.62 * sin(π x + 2.27)`,
`TauCeti.PDE.charMap` is globally bijective (pre-shock regime). -/
theorem bijective_charMap_trigInitProfile_experiment_init :
    Function.Bijective (TauCeti.PDE.charMap (trigInitProfile 2.27 0.62) 0.4375) :=
  bijective_charMap_trigInitProfile 2.27 (by norm_num) (by norm_num)
    trigBreakingTime_experiment_mem_Ioo.1.le

/-- At the final simulation time `t_end = 0.6875` for `u₀(x) = 0.62 * sin(π x + 2.27)`,
`TauCeti.PDE.charMap` is not injective (post-shock regime). -/
theorem not_injective_charMap_trigInitProfile_experiment_final :
    ¬ Function.Injective (TauCeti.PDE.charMap (trigInitProfile 2.27 0.62) 0.6875) :=
  not_injective_charMap_trigInitProfile 2.27 (by norm_num)
    trigBreakingTime_experiment_mem_Ioo.2

/-- Odd reflection symmetry of `trigInitProfile r₂ r₃` with respect to `(trigShockCenter r₂, 0)`. -/
theorem trigInitProfile_symm (r₂ r₃ y : ℝ) :
    trigInitProfile r₂ r₃ (trigShockCenter r₂ + y) =
      -trigInitProfile r₂ r₃ (trigShockCenter r₂ - y) := by
  rw [trigInitProfile_def, trigInitProfile_def]
  have hadd : Real.pi * (trigShockCenter r₂ + y) + r₂ = Real.pi * y + Real.pi := by
    linear_combination pi_mul_trigShockCenter_add r₂
  have hsub : Real.pi * (trigShockCenter r₂ - y) + r₂ = Real.pi - Real.pi * y := by
    linear_combination pi_mul_trigShockCenter_add r₂
  rw [hadd, hsub, Real.sin_add_pi, Real.sin_pi_sub]
  ring

/-- Odd reflection symmetry of `TauCeti.PDE.burgersClassicalSol (trigInitProfile r₂ r₃) t` about
`trigShockCenter r₂` whenever `TauCeti.PDE.charMap (trigInitProfile r₂ r₃) t` is bijective. -/
theorem burgersClassicalSol_trigInitProfile_symm {r₂ r₃ t : ℝ}
    (hbij : Function.Bijective (TauCeti.PDE.charMap (trigInitProfile r₂ r₃) t)) (y : ℝ) :
    TauCeti.PDE.burgersClassicalSol (trigInitProfile r₂ r₃) t (trigShockCenter r₂ + y) =
      -TauCeti.PDE.burgersClassicalSol (trigInitProfile r₂ r₃) t (trigShockCenter r₂ - y) := by
  set uM : ℝ := TauCeti.PDE.burgersClassicalSol (trigInitProfile r₂ r₃) t (trigShockCenter r₂ - y)
  symm
  refine (eq_burgersClassicalSol_iff_implicit hbij (trigShockCenter r₂ + y) (-uM)).mp ?_
  rw [show trigShockCenter r₂ + y - t * -uM = trigShockCenter r₂ + (y + t * uM) by ring,
    trigInitProfile_symm,
    show trigShockCenter r₂ - (y + t * uM) = trigShockCenter r₂ - y - t * uM by ring,
    ← TauCeti.PDE.burgersClassicalSol_implicit hbij.2 (trigShockCenter r₂ - y)]

/-- Stationary Rankine–Hugoniot speed for symmetric left and right Burgers states `(uL, -uL)`. -/
@[grind =]
theorem rankineHugoniotSpeed_burgersFlux_neg (uL : ℝ) :
    TauCeti.PDE.rankineHugoniotSpeed TauCeti.PDE.burgersFlux uL (-uL) = 0 := by
  simp

/-- Symmetric compressive states `(uL, -uL)` with `0 < uL` form a stationary strict Lax entropy
shock for the inviscid Burgers flux. -/
theorem isStrictLaxShock_burgersFlux_stationary {uL : ℝ} (huL : 0 < uL) :
    TauCeti.PDE.IsStrictLaxShock TauCeti.PDE.burgersFlux uL (-uL) := by
  rw [TauCeti.PDE.isStrictLaxShock_burgersFlux_iff]
  linarith

end TrigonometricProfile

/-! ### Riemann and piecewise-linear training profiles -/

section TrainingProfiles

/-- Riemann-type training initial profile equal to `uL` for `x < x₀`, `uR` for `x > x₀`, and the
arithmetic midpoint `(uL + uR) / 2` at `x = x₀`. -/
noncomputable def riemannInitProfile (x₀ uL uR x : ℝ) : ℝ :=
  if x < x₀ then uL else if x₀ < x then uR else (uL + uR) / 2

theorem riemannInitProfile_def (x₀ uL uR x : ℝ) :
    riemannInitProfile x₀ uL uR x =
      if x < x₀ then uL else if x₀ < x then uR else (uL + uR) / 2 := rfl

@[simp, grind =]
theorem riemannInitProfile_of_lt {x₀ x : ℝ} (hx : x < x₀) (uL uR : ℝ) :
    riemannInitProfile x₀ uL uR x = uL := by
  rw [riemannInitProfile_def, ite_eq_left hx]

@[simp, grind =]
theorem riemannInitProfile_of_gt {x₀ x : ℝ} (hx : x₀ < x) (uL uR : ℝ) :
    riemannInitProfile x₀ uL uR x = uR := by
  rw [riemannInitProfile_def, ite_eq_right (not_lt_of_gt hx), ite_eq_left hx]

@[simp, grind =]
theorem riemannInitProfile_self (x₀ uL uR : ℝ) :
    riemannInitProfile x₀ uL uR x₀ = (uL + uR) / 2 := by
  rw [riemannInitProfile_def, ite_eq_right (lt_irrefl _), ite_eq_right (lt_irrefl _)]

/-- Every value of `riemannInitProfile x₀ uL uR` lies in the unordered interval `uIcc uL uR`. -/
theorem riemannInitProfile_mem_uIcc (x₀ uL uR x : ℝ) :
    riemannInitProfile x₀ uL uR x ∈ uIcc uL uR := by
  rw [riemannInitProfile_def]
  split_ifs
  · exact left_mem_uIcc
  · exact right_mem_uIcc
  · rw [mem_uIcc]
    rcases le_total uL uR with h | h
    · exact Or.inl ⟨by linarith, by linarith⟩
    · exact Or.inr ⟨by linarith, by linarith⟩

/-- Piecewise-linear training initial profile equal to `uL` for `x ≤ x₁`, `uR` for `x₂ ≤ x`, and
linearly interpolating between `(x₁, uL)` and `(x₂, uR)` on `(x₁, x₂)`. -/
noncomputable def piecewiseLinearInitProfile (x₁ x₂ uL uR x : ℝ) : ℝ :=
  if x ≤ x₁ then uL else if x₂ ≤ x then uR else uL + (uR - uL) / (x₂ - x₁) * (x - x₁)

theorem piecewiseLinearInitProfile_def (x₁ x₂ uL uR x : ℝ) :
    piecewiseLinearInitProfile x₁ x₂ uL uR x =
      if x ≤ x₁ then uL else if x₂ ≤ x then uR else uL + (uR - uL) / (x₂ - x₁) * (x - x₁) := rfl

@[simp, grind =]
theorem piecewiseLinearInitProfile_of_le {x₁ x : ℝ} (hx : x ≤ x₁) (x₂ uL uR : ℝ) :
    piecewiseLinearInitProfile x₁ x₂ uL uR x = uL := by
  rw [piecewiseLinearInitProfile_def, ite_eq_left hx]

/-- Right-plateau evaluation of `piecewiseLinearInitProfile` for `x₂ ≤ x` when `x₁ < x₂`. -/
@[simp, grind =]
theorem piecewiseLinearInitProfile_of_ge {x₁ x₂ x : ℝ} (hx₁₂ : x₁ < x₂) (hx : x₂ ≤ x)
    (uL uR : ℝ) :
    piecewiseLinearInitProfile x₁ x₂ uL uR x = uR := by
  rw [piecewiseLinearInitProfile_def, ite_eq_right (not_le.mpr (hx₁₂.trans_le hx)), ite_eq_left hx]

/-- Strict right-plateau evaluation of `piecewiseLinearInitProfile` for `x₂ < x` under the weak
endpoint order `x₁ ≤ x₂` (including the degenerate step limit `x₁ = x₂`). -/
theorem piecewiseLinearInitProfile_of_gt {x₁ x₂ x : ℝ} (hx₁₂ : x₁ ≤ x₂) (hx : x₂ < x)
    (uL uR : ℝ) :
    piecewiseLinearInitProfile x₁ x₂ uL uR x = uR := by
  rw [piecewiseLinearInitProfile_def, ite_eq_right (not_le.mpr (hx₁₂.trans_lt hx)),
    ite_eq_left hx.le]

@[simp, grind =]
theorem piecewiseLinearInitProfile_of_mem_Ioo {x₁ x₂ x : ℝ} (hx : x ∈ Set.Ioo x₁ x₂)
    (uL uR : ℝ) :
    piecewiseLinearInitProfile x₁ x₂ uL uR x =
      uL + (uR - uL) / (x₂ - x₁) * (x - x₁) := by
  rw [piecewiseLinearInitProfile_def, ite_eq_right (not_le.mpr hx.1),
    ite_eq_right (not_le.mpr hx.2)]

private lemma piecewiseLinearInitProfile_eq_clamp {x₁ x₂ : ℝ} (hx₁₂ : x₁ < x₂) (uL uR x : ℝ) :
    piecewiseLinearInitProfile x₁ x₂ uL uR x =
      uL + (uR - uL) / (x₂ - x₁) * (max x₁ (min x₂ x) - x₁) := by
  have hne : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx₁₂.ne'
  rcases le_or_gt x x₁ with h1 | h1
  · rw [piecewiseLinearInitProfile_of_le h1, min_eq_right (h1.trans hx₁₂.le), max_eq_left h1,
      sub_self, mul_zero, add_zero]
  · rcases le_or_gt x₂ x with h2 | h2
    · rw [piecewiseLinearInitProfile_of_ge hx₁₂ h2, min_eq_left h2, max_eq_right hx₁₂.le,
        div_mul_cancel₀ _ hne, add_sub_cancel]
    · rw [piecewiseLinearInitProfile_of_mem_Ioo ⟨h1, h2⟩, min_eq_right h2.le, max_eq_right h1.le]

/-- Global continuity of `piecewiseLinearInitProfile x₁ x₂ uL uR` on `ℝ` when `x₁ < x₂`. -/
theorem continuous_piecewiseLinearInitProfile {x₁ x₂ : ℝ} (hx₁₂ : x₁ < x₂) (uL uR : ℝ) :
    Continuous (piecewiseLinearInitProfile x₁ x₂ uL uR) := by
  rw [funext (piecewiseLinearInitProfile_eq_clamp hx₁₂ uL uR)]
  fun_prop

/-- Every value of `piecewiseLinearInitProfile x₁ x₂ uL uR` lies in the unordered interval
`uIcc uL uR`. -/
theorem piecewiseLinearInitProfile_mem_uIcc (x₁ x₂ uL uR x : ℝ) :
    piecewiseLinearInitProfile x₁ x₂ uL uR x ∈ uIcc uL uR := by
  rw [piecewiseLinearInitProfile_def]
  split_ifs with h1 h2
  · exact left_mem_uIcc
  · exact right_mem_uIcc
  · have hx₁ : x₁ < x := not_le.mp h1
    have hx₂ : x < x₂ := not_le.mp h2
    have hden : 0 < x₂ - x₁ := sub_pos.mpr (hx₁.trans hx₂)
    set θ : ℝ := (x - x₁) / (x₂ - x₁)
    have hθ0 : 0 < θ := div_pos (sub_pos.mpr hx₁) hden
    have hθ1 : θ < 1 := (div_lt_one hden).mpr (by linarith)
    have hconv : uL + (uR - uL) / (x₂ - x₁) * (x - x₁) = (1 - θ) * uL + θ * uR := by
      dsimp [θ]
      field_simp [hden.ne']
      ring
    rw [hconv, mem_uIcc]
    rcases le_total uL uR with h | h
    · exact Or.inl ⟨by nlinarith, by nlinarith⟩
    · exact Or.inr ⟨by nlinarith, by nlinarith⟩

end TrainingProfiles

end Papers.arxiv_2609_32887
