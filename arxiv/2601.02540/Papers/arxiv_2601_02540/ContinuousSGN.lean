module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Collin Wittenstein, Vincent Marks, Mario
   Ricchiuto, Hendrik Ranocha, "GPU-Accelerated Energy-Conserving Methods for the
   Two-Dimensional Hyperbolized Serre-Green-Naghdi Equations", arXiv:2601.02540 (v2),
   https://arxiv.org/abs/2601.02540. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2601_02540.Defs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Order.Field

/-!
# Continuous Shallow-Water and Serre--Green--Naghdi Conservation Laws

Continuous PDE formulations, split-form equivalences, exact energy conservation laws, and
relaxation equilibrium relations for Sections 2.1, 3.1, and 3.2 of `arXiv:2601.02540v2` under
standard Lean axioms:

1. **1D shallow-water split form and energy conservation** (`Hyp_SGN_2D__arXiv.tex:324-357`,
   Eq. (2.1)--Eq. (2.4)): equivalence of conservative and split forms, local conservation
   $E_t + F_x = 0$, and integrated conservation
   $\frac{\mathrm{d}}{\mathrm{d}t} \int_a^b E(t, x)\,\mathrm{d}x = 0$ for periodic or reflecting
   boundaries.
2. **Classical 2D SGN system** (`Hyp_SGN_2D__arXiv.tex:485-522`, Eq. (3.1)):
   material derivatives, classical energy and pressure, and continuous energy conservation over
   variable bathymetry.
3. **Hyperbolic 2D SGN approximation and relaxation limit** (`Hyp_SGN_2D__arXiv.tex:554-588`,
   Eq. (3.5), Eq. (3.7)): continuous energy conservation, $O(|\lambda|^{-1})$ relaxation bound and
   $\lambda \to \infty$ convergence $\eta_\lambda \to h$, and formal equilibrium relation for $w$
   when $\eta = h$.
-/

public section

namespace Papers.arxiv_2601_02540

open MeasureTheory Set

/-! ### Continuous 1D Shallow-Water Split Form and Energy Conservation -/

/-- Energy density $E = \frac{1}{2} g h^2 + \frac{1}{2} h u^2$ of the 1D shallow-water system. -/
noncomputable def shallowWater1DEnergy (g h u : ℝ) : ℝ :=
  (1 / 2 : ℝ) * g * h ^ 2 + (1 / 2 : ℝ) * h * u ^ 2

theorem shallowWater1DEnergy_def (g h u : ℝ) :
    shallowWater1DEnergy g h u = (1 / 2 : ℝ) * g * h ^ 2 + (1 / 2 : ℝ) * h * u ^ 2 := by rfl

/-- Energy flux $F = g h^2 u + \frac{1}{2} h u^3$ of the 1D shallow-water system. -/
noncomputable def shallowWater1DFlux (g h u : ℝ) : ℝ :=
  g * h ^ 2 * u + (1 / 2 : ℝ) * h * u ^ 3

theorem shallowWater1DFlux_def (g h u : ℝ) :
    shallowWater1DFlux g h u = g * h ^ 2 * u + (1 / 2 : ℝ) * h * u ^ 3 := by rfl

/-- Pointwise conservative form of the classical 1D shallow-water system at $(t, x)$. -/
def SatisfiesClassicalSW1DAt (g : ℝ) (h u : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  ∃ ht hux hut momx : ℝ,
    HasDerivAt (fun τ ↦ h τ x) ht t ∧ HasDerivAt (fun ξ ↦ h t ξ * u t ξ) hux x ∧
    HasDerivAt (fun τ ↦ h τ x * u τ x) hut t ∧
    HasDerivAt (fun ξ ↦ h t ξ * (u t ξ) ^ 2 + (1 / 2 : ℝ) * g * (h t ξ) ^ 2) momx x ∧
    ht + hux = 0 ∧ hut + momx = 0

@[simp, grind =]
theorem satisfiesClassicalSW1DAt_iff (g : ℝ) (h u : ℝ → ℝ → ℝ) (t x : ℝ) :
    SatisfiesClassicalSW1DAt g h u t x ↔
      ∃ ht hux hut momx : ℝ,
        HasDerivAt (fun τ ↦ h τ x) ht t ∧ HasDerivAt (fun ξ ↦ h t ξ * u t ξ) hux x ∧
        HasDerivAt (fun τ ↦ h τ x * u τ x) hut t ∧
        HasDerivAt (fun ξ ↦ h t ξ * (u t ξ) ^ 2 + (1 / 2 : ℝ) * g * (h t ξ) ^ 2) momx x ∧
        ht + hux = 0 ∧ hut + momx = 0 := Iff.rfl

/-- Pointwise split form of the 1D shallow-water system at $(t, x)$. -/
def SatisfiesSplitSW1DAt (g : ℝ) (h u : ℝ → ℝ → ℝ) (t x : ℝ) : Prop :=
  ∃ ht hx ut ux h2x u2x hux : ℝ,
    HasDerivAt (fun τ ↦ h τ x) ht t ∧ HasDerivAt (h t) hx x ∧
    HasDerivAt (fun τ ↦ u τ x) ut t ∧ HasDerivAt (u t) ux x ∧
    HasDerivAt (fun ξ ↦ (h t ξ) ^ 2) h2x x ∧ HasDerivAt (fun ξ ↦ (u t ξ) ^ 2) u2x x ∧
    HasDerivAt (fun ξ ↦ h t ξ * u t ξ) hux x ∧
    ht + hx * u t x + h t x * ux = 0 ∧
    h t x * ut + g * h2x - g * h t x * hx +
      (1 / 2 : ℝ) * h t x * u2x - (1 / 2 : ℝ) * hx * (u t x) ^ 2 +
      (1 / 2 : ℝ) * hux * u t x - (1 / 2 : ℝ) * h t x * u t x * ux = 0

@[simp, grind =]
theorem satisfiesSplitSW1DAt_iff (g : ℝ) (h u : ℝ → ℝ → ℝ) (t x : ℝ) :
    SatisfiesSplitSW1DAt g h u t x ↔
      ∃ ht hx ut ux h2x u2x hux : ℝ,
        HasDerivAt (fun τ ↦ h τ x) ht t ∧ HasDerivAt (h t) hx x ∧
        HasDerivAt (fun τ ↦ u τ x) ut t ∧ HasDerivAt (u t) ux x ∧
        HasDerivAt (fun ξ ↦ (h t ξ) ^ 2) h2x x ∧ HasDerivAt (fun ξ ↦ (u t ξ) ^ 2) u2x x ∧
        HasDerivAt (fun ξ ↦ h t ξ * u t ξ) hux x ∧
        ht + hx * u t x + h t x * ux = 0 ∧
        h t x * ut + g * h2x - g * h t x * hx +
          (1 / 2 : ℝ) * h t x * u2x - (1 / 2 : ℝ) * hx * (u t x) ^ 2 +
          (1 / 2 : ℝ) * hux * u t x - (1 / 2 : ℝ) * h t x * u t x * ux = 0 := Iff.rfl

private theorem hasDerivAt_sq_fun {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ (f s) ^ 2) (2 * f x * f') x := by
  convert hf.mul hf using 1
  · ext s; simp only [Pi.mul_apply]; ring
  · ring

private theorem hasDerivAt_cube_fun {f : ℝ → ℝ} {f' x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun s ↦ (f s) ^ 3) (3 * (f x) ^ 2 * f') x := by
  convert (hasDerivAt_sq_fun hf).mul hf using 1
  · ext s; simp only [Pi.mul_apply]; ring
  · ring

/-- Every solution of the split-form 1D shallow-water system satisfies the conservative form. -/
theorem SatisfiesSplitSW1DAt.toClassical {g : ℝ} {h u : ℝ → ℝ → ℝ} {t x : ℝ}
    (hsw : SatisfiesSplitSW1DAt g h u t x) : SatisfiesClassicalSW1DAt g h u t x := by
  rcases hsw with ⟨ht, hx, ut, ux, h2x, u2x, hux, hht, hhx, hut, hux_d, hh2, hu2, hhux, eq1, eq2⟩
  have hh2_eq := hh2.unique (hasDerivAt_sq_fun hhx)
  have hu2_eq := hu2.unique (hasDerivAt_sq_fun hux_d)
  have hhux_eq := hhux.unique (hhx.mul hux_d)
  refine ⟨ht, hux, ht * u t x + h t x * ut,
    (hx * (u t x) ^ 2 + h t x * u2x) + (1 / 2 : ℝ) * g * h2x,
    hht, hhux, hht.mul hut, (hhx.mul hu2).add (hh2.const_mul ((1 / 2 : ℝ) * g)), ?_, ?_⟩
  · linarith [hhux_eq, eq1]
  · subst hh2_eq hu2_eq hhux_eq; linear_combination u t x * eq1 + eq2

/-- Equivalence of the conservative and split-form 1D shallow-water systems for differentiable
fields $(h, u)$. -/
theorem satisfiesClassicalSW1DAt_iff_split (g : ℝ) (h u : ℝ → ℝ → ℝ) (t x : ℝ)
    (hht : DifferentiableAt ℝ (fun τ ↦ h τ x) t) (hhx : DifferentiableAt ℝ (h t) x)
    (hut : DifferentiableAt ℝ (fun τ ↦ u τ x) t) (hux : DifferentiableAt ℝ (u t) x) :
    SatisfiesClassicalSW1DAt g h u t x ↔ SatisfiesSplitSW1DAt g h u t x := by
  refine ⟨fun hcl ↦ ?_, SatisfiesSplitSW1DAt.toClassical⟩
  rcases hcl with ⟨ht, hux_v, hut_v, momx, hht', hhux', hhut', hmom', eq1, eq2⟩
  have dht := hht.hasDerivAt; have dhx := hhx.hasDerivAt
  have dut := hut.hasDerivAt; have dux := hux.hasDerivAt
  have dh2 := hasDerivAt_sq_fun dhx; have du2 := hasDerivAt_sq_fun dux
  have dhux := dhx.mul dux
  have e_ht := hht'.unique dht; have e_hux := hhux'.unique dhux
  have e_hut := hhut'.unique (dht.mul dut)
  have e_mom := hmom'.unique ((dhx.mul du2).add (dh2.const_mul ((1 / 2 : ℝ) * g)))
  refine ⟨_, _, _, _, _, _, _, dht, dhx, dut, dux, dh2, du2, dhux, ?_, ?_⟩
  · linarith [e_ht, e_hux, eq1]
  · subst e_ht e_hux e_hut e_mom; linear_combination -u t x * eq1 + eq2

/-- Local PDE energy conservation law $E_t + F_x = 0$ for smooth solutions of the split-form 1D
shallow-water equations. -/
theorem shallowWater1D_local_energy_conservation (g : ℝ) (h u : ℝ → ℝ → ℝ) (t x : ℝ)
    (hsw : SatisfiesSplitSW1DAt g h u t x) :
    ∃ Et Fx : ℝ,
      HasDerivAt (fun τ ↦ shallowWater1DEnergy g (h τ x) (u τ x)) Et t ∧
      HasDerivAt (fun ξ ↦ shallowWater1DFlux g (h t ξ) (u t ξ)) Fx x ∧ Et + Fx = 0 := by
  rcases hsw with ⟨ht, hx, ut, ux, h2x, u2x, hux, hht, hhx, hut, hux_d, hh2, hu2, hhux, eq1, eq2⟩
  have hh2_eq := hh2.unique (hasDerivAt_sq_fun hhx)
  have hu2_eq := hu2.unique (hasDerivAt_sq_fun hux_d)
  have hhux_eq := hhux.unique (hhx.mul hux_d)
  have hd_E : HasDerivAt (fun τ ↦ shallowWater1DEnergy g (h τ x) (u τ x))
      ((1 / 2 : ℝ) * g * (2 * h t x * ht) +
        (1 / 2 : ℝ) * (ht * (u t x) ^ 2 + h t x * (2 * u t x * ut))) t := by
    have h1 := ((hasDerivAt_sq_fun hht).const_mul ((1 / 2 : ℝ) * g)).add
      ((hht.mul (hasDerivAt_sq_fun hut)).const_mul (1 / 2 : ℝ))
    convert h1 using 1; ext τ; simp only [shallowWater1DEnergy_def, Pi.add_apply, Pi.mul_apply]
    ring
  have hd_F : HasDerivAt (fun ξ ↦ shallowWater1DFlux g (h t ξ) (u t ξ))
      (g * (h2x * u t x + (h t x) ^ 2 * ux) +
        (1 / 2 : ℝ) * (hx * (u t x) ^ 3 + h t x * (3 * (u t x) ^ 2 * ux))) x := by
    have h1 := ((hh2.mul hux_d).const_mul g).add
      ((hhx.mul (hasDerivAt_cube_fun hux_d)).const_mul (1 / 2 : ℝ))
    convert h1 using 1; ext ξ; simp only [shallowWater1DFlux_def, Pi.add_apply, Pi.mul_apply]
    ring
  refine ⟨_, _, hd_E, hd_F, ?_⟩
  subst hh2_eq hu2_eq hhux_eq
  linear_combination (g * h t x + (1 / 2 : ℝ) * (u t x) ^ 2) * eq1 + u t x * eq2

/-- Integrated energy conservation
$\frac{\mathrm{d}}{\mathrm{d}t} \int_a^b E(t, x)\,\mathrm{d}x = 0$ for $C^1$ solutions of the 1D
shallow-water equations under periodic or reflecting wall boundary values. -/
theorem shallowWater1D_integral_energy_conservation (g a b t : ℝ) (h u : ℝ → ℝ → ℝ)
    (hh : ContDiff ℝ 1 (Function.uncurry h)) (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hsw : ∀ x ∈ uIcc a b, SatisfiesSplitSW1DAt g h u t x)
    (hbc : (h t a = h t b ∧ u t a = u t b) ∨ (u t a = 0 ∧ u t b = 0)) :
    HasDerivAt (fun τ ↦ ∫ x in a..b, shallowWater1DEnergy g (h τ x) (u τ x)) 0 t := by
  let E : ℝ → ℝ → ℝ := fun τ x ↦ shallowWater1DEnergy g (h τ x) (u τ x)
  let Eswap : ℝ → ℝ → ℝ := fun x τ ↦ E τ x
  let F : ℝ → ℝ := fun x ↦ shallowWater1DFlux g (h t x) (u t x)
  have hE_cd : ContDiff ℝ 1 (Function.uncurry E) := by
    change ContDiff ℝ 1 (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * g * (Function.uncurry h p) ^ 2 +
      (1 / 2 : ℝ) * Function.uncurry h p * (Function.uncurry u p) ^ 2)
    exact (contDiff_const.mul (hh.pow 2)).add ((contDiff_const.mul hh).mul (hu.pow 2))
  have hEs_cd : ContDiff ℝ 1 (Function.uncurry Eswap) :=
    hE_cd.comp (contDiff_snd.prodMk contDiff_fst)
  have hfderiv := (intervalIntegral.hasFDerivAt_integral_of_contDiffOn
    (μ := volume) (a := a) (b := b) (x₀ := t) Filter.univ_mem hE_cd.contDiffOn).hasDerivAt
  have hφ_cont : Continuous (fun x ↦ fderiv ℝ (fun τ ↦ E τ x) t) :=
    (hEs_cd.fderiv (n := 0) (g := fun _ : ℝ ↦ t) contDiff_const (by norm_num)).continuous
  rw [ContinuousLinearMap.intervalIntegral_apply (hφ_cont.intervalIntegrable a b) 1] at hfderiv
  have hFx_cont : Continuous (deriv F) := by
    have hh_t : ContDiff ℝ 1 (h t) := hh.comp ((contDiff_const (c := t)).prodMk contDiff_id)
    have hu_t : ContDiff ℝ 1 (u t) := hu.comp ((contDiff_const (c := t)).prodMk contDiff_id)
    have hF_cd : ContDiff ℝ 1 F := by
      change ContDiff ℝ 1 (fun x ↦ g * (h t x) ^ 2 * u t x + (1 / 2 : ℝ) * h t x * (u t x) ^ 3)
      exact ((contDiff_const.mul (hh_t.pow 2)).mul hu_t).add
        ((contDiff_const.mul hh_t).mul (hu_t.pow 3))
    exact hF_cd.continuous_deriv_one
  have hint_eq : (∫ x in a..b, fderiv ℝ (fun τ ↦ E τ x) t 1) = ∫ x in a..b, -deriv F x := by
    refine intervalIntegral.integral_congr (fun x hx ↦ ?_)
    rcases shallowWater1D_local_energy_conservation g h u t x (hsw x hx) with
      ⟨Et, Fx, hdE, hdF, hsum⟩
    have h1 : fderiv ℝ (fun τ ↦ E τ x) t 1 = Et := by rw [← deriv, hdE.deriv]
    rw [h1, hdF.deriv]; linarith
  have hftc : (∫ x in a..b, -deriv F x) = -(F b - F a) := by
    rw [intervalIntegral.integral_neg,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F) (f' := deriv F)]
    · intro x hx
      rcases shallowWater1D_local_energy_conservation g h u t x (hsw x hx) with ⟨_, _, _, hdF, _⟩
      rwa [hdF.deriv]
    · exact hFx_cont.intervalIntegrable a b
  have hba : -(F b - F a) = 0 := by
    rcases hbc with ⟨hh_ab, hu_ab⟩ | ⟨hua, hub⟩ <;> simp [F, shallowWater1DFlux_def, *]
  rw [hint_eq, hftc, hba] at hfderiv; exact hfderiv

/-! ### Classical 2D Serre--Green--Naghdi Equations with Variable Bathymetry -/

private theorem diffAt_t {f : ℝ × ℝ × ℝ → ℝ} {t x y : ℝ} (hf : DifferentiableAt ℝ f (t, x, y)) :
    DifferentiableAt ℝ (fun τ ↦ f (τ, x, y)) t :=
  hf.comp t (differentiableAt_id.prodMk (differentiableAt_const (x, y)))

private theorem diffAt_x {f : ℝ × ℝ × ℝ → ℝ} {t x y : ℝ} (hf : DifferentiableAt ℝ f (t, x, y)) :
    DifferentiableAt ℝ (fun ξ ↦ f (t, ξ, y)) x :=
  hf.comp x ((differentiableAt_const t).prodMk
    (differentiableAt_id.prodMk (differentiableAt_const y)))

private theorem diffAt_y {f : ℝ × ℝ × ℝ → ℝ} {t x y : ℝ} (hf : DifferentiableAt ℝ f (t, x, y)) :
    DifferentiableAt ℝ (fun ζ ↦ f (t, x, ζ)) y :=
  hf.comp y ((differentiableAt_const t).prodMk
    ((differentiableAt_const x).prodMk differentiableAt_id))

private theorem diffAt_mul1 {f g : ℝ → ℝ} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (hg : DifferentiableAt ℝ g s) :
    DifferentiableAt ℝ (fun r ↦ f r * g r) s := hf.mul hg

private theorem deriv_mom_split {h1 u1 P1 : ℝ → ℝ} {s : ℝ}
    (dh : DifferentiableAt ℝ h1 s) (du : DifferentiableAt ℝ u1 s)
    (dP : DifferentiableAt ℝ P1 s) :
    deriv (fun r ↦ h1 r * (u1 r) ^ 2 + P1 r) s =
      deriv (fun r ↦ h1 r * u1 r * u1 r) s + deriv P1 s := by
  have h1 : DifferentiableAt ℝ (fun r ↦ h1 r * (u1 r) ^ 2) s := dh.mul (du.pow 2)
  rw [deriv_fun_add h1 dP]; congr 2; ext r; ring

private theorem deriv_flux_split {h1 Φ1 P1 u1 : ℝ → ℝ} {s : ℝ}
    (dh : DifferentiableAt ℝ h1 s) (dΦ : DifferentiableAt ℝ Φ1 s)
    (dP : DifferentiableAt ℝ P1 s) (du : DifferentiableAt ℝ u1 s) :
    deriv (fun r ↦ (h1 r * Φ1 r + P1 r) * u1 r) s =
      deriv (fun r ↦ h1 r * Φ1 r * u1 r) s + (deriv P1 s * u1 s + P1 s * deriv u1 s) := by
  have heq : (fun r ↦ (h1 r * Φ1 r + P1 r) * u1 r) =
      fun r ↦ h1 r * Φ1 r * u1 r + P1 r * u1 r := by ext r; ring
  have h1 : DifferentiableAt ℝ (fun r ↦ h1 r * Φ1 r * u1 r) s := (dh.mul dΦ).mul du
  rw [heq, deriv_fun_add h1 (diffAt_mul1 dP du), deriv_fun_mul dP du]

/-- Material derivative $\dot{f} = \partial_t f + u \partial_x f + v \partial_y f$. -/
noncomputable def materialDeriv (u v f : ℝ × ℝ × ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun p ↦ deriv (fun τ ↦ f (τ, p.2.1, p.2.2)) p.1 +
    u p * deriv (fun ξ ↦ f (p.1, ξ, p.2.2)) p.2.1 +
    v p * deriv (fun ζ ↦ f (p.1, p.2.1, ζ)) p.2.2

theorem materialDeriv_def (u v f : ℝ × ℝ × ℝ → ℝ) :
    materialDeriv u v f = fun p ↦ deriv (fun τ ↦ f (τ, p.2.1, p.2.2)) p.1 +
      u p * deriv (fun ξ ↦ f (p.1, ξ, p.2.2)) p.2.1 +
      v p * deriv (fun ζ ↦ f (p.1, p.2.1, ζ)) p.2.2 := by rfl

@[simp, grind =]
theorem materialDeriv_apply (u v f : ℝ × ℝ × ℝ → ℝ) (t x y : ℝ) :
    materialDeriv u v f (t, x, y) = deriv (fun τ ↦ f (τ, x, y)) t +
      u (t, x, y) * deriv (fun ξ ↦ f (t, ξ, y)) x +
      v (t, x, y) * deriv (fun ζ ↦ f (t, x, ζ)) y := by rfl

/-- Second material derivative $\ddot{f}$ along $(u, v)$. -/
noncomputable def secondMaterialDeriv (u v f : ℝ × ℝ × ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  materialDeriv u v (materialDeriv u v f)

theorem secondMaterialDeriv_def (u v f : ℝ × ℝ × ℝ → ℝ) :
    secondMaterialDeriv u v f = materialDeriv u v (materialDeriv u v f) := by rfl

@[simp, grind =]
theorem secondMaterialDeriv_apply (u v f : ℝ × ℝ × ℝ → ℝ) (t x y : ℝ) :
    secondMaterialDeriv u v f (t, x, y) = materialDeriv u v (materialDeriv u v f) (t, x, y) := by
  rfl

private theorem contDiff_materialDeriv {m n : WithTop ℕ∞} {u v f : ℝ × ℝ × ℝ → ℝ}
    (hu : ContDiff ℝ n u) (hv : ContDiff ℝ n v) (hf : ContDiff ℝ m f) (hmn : n + 1 ≤ m) :
    ContDiff ℝ n (materialDeriv u v f) := by
  have hm0 : m ≠ 0 := fun h0 ↦ by simp [h0] at hmn
  have ht : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ ↦ deriv (fun τ ↦ f (τ, p.2.1, p.2.2)) p.1) := by
    have heq : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun τ ↦ f (τ, p.2.1, p.2.2)) p.1) =
        fun p ↦ ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) (fderiv ℝ f p) := by
      ext ⟨t, x, y⟩
      exact ((hf.differentiable hm0 (t, x, y)).hasFDerivAt.comp_hasDerivAt t
        ((hasDerivAt_id t).prodMk (hasDerivAt_const t (x, y)))).deriv
    rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp (hf.fderiv_right hmn)
  have hx : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ ↦ deriv (fun ξ ↦ f (p.1, ξ, p.2.2)) p.2.1) := by
    have heq : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun ξ ↦ f (p.1, ξ, p.2.2)) p.2.1) =
        fun p ↦ ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), ((1 : ℝ), (0 : ℝ))) (fderiv ℝ f p) := by
      ext ⟨t, x, y⟩
      exact ((hf.differentiable hm0 (t, x, y)).hasFDerivAt.comp_hasDerivAt x
        ((hasDerivAt_const x t).prodMk ((hasDerivAt_id x).prodMk (hasDerivAt_const x y)))).deriv
    rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp (hf.fderiv_right hmn)
  have hy : ContDiff ℝ n (fun p : ℝ × ℝ × ℝ ↦ deriv (fun ζ ↦ f (p.1, p.2.1, ζ)) p.2.2) := by
    have heq : (fun p : ℝ × ℝ × ℝ ↦ deriv (fun ζ ↦ f (p.1, p.2.1, ζ)) p.2.2) =
        fun p ↦ ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), ((0 : ℝ), (1 : ℝ))) (fderiv ℝ f p) := by
      ext ⟨t, x, y⟩
      exact ((hf.differentiable hm0 (t, x, y)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y t).prodMk ((hasDerivAt_const y x).prodMk (hasDerivAt_id y)))).deriv
    rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ _).contDiff.comp (hf.fderiv_right hmn)
  rw [materialDeriv_def]; exact (ht.add (hu.mul hx)).add (hv.mul hy)

private theorem transport_identity {h u v φ : ℝ × ℝ × ℝ → ℝ} {t x y : ℝ}
    (hh : DifferentiableAt ℝ h (t, x, y)) (hu : DifferentiableAt ℝ u (t, x, y))
    (hv : DifferentiableAt ℝ v (t, x, y)) (hφ : DifferentiableAt ℝ φ (t, x, y)) :
    deriv (fun τ ↦ h (τ, x, y) * φ (τ, x, y)) t +
      deriv (fun ξ ↦ h (t, ξ, y) * φ (t, ξ, y) * u (t, ξ, y)) x +
      deriv (fun ζ ↦ h (t, x, ζ) * φ (t, x, ζ) * v (t, x, ζ)) y =
    (deriv (fun τ ↦ h (τ, x, y)) t + deriv (fun ξ ↦ h (t, ξ, y) * u (t, ξ, y)) x +
      deriv (fun ζ ↦ h (t, x, ζ) * v (t, x, ζ)) y) * φ (t, x, y) +
      h (t, x, y) * materialDeriv u v φ (t, x, y) := by
  have hx_eq : (fun ξ ↦ h (t, ξ, y) * φ (t, ξ, y) * u (t, ξ, y)) =
      fun ξ ↦ (h (t, ξ, y) * u (t, ξ, y)) * φ (t, ξ, y) := by ext ξ; ring
  have hy_eq : (fun ζ ↦ h (t, x, ζ) * φ (t, x, ζ) * v (t, x, ζ)) =
      fun ζ ↦ (h (t, x, ζ) * v (t, x, ζ)) * φ (t, x, ζ) := by ext ζ; ring
  rw [hx_eq, hy_eq, deriv_fun_mul (diffAt_t hh) (diffAt_t hφ),
    deriv_fun_mul (diffAt_mul1 (diffAt_x hh) (diffAt_x hu)) (diffAt_x hφ),
    deriv_fun_mul (diffAt_mul1 (diffAt_y hh) (diffAt_y hv)) (diffAt_y hφ), materialDeriv_apply]
  ring

private theorem continuity_div_identity {h u v : ℝ × ℝ × ℝ → ℝ} {t x y : ℝ}
    (hh : DifferentiableAt ℝ h (t, x, y)) (hu : DifferentiableAt ℝ u (t, x, y))
    (hv : DifferentiableAt ℝ v (t, x, y)) :
    deriv (fun τ ↦ h (τ, x, y)) t + deriv (fun ξ ↦ h (t, ξ, y) * u (t, ξ, y)) x +
      deriv (fun ζ ↦ h (t, x, ζ) * v (t, x, ζ)) y =
    materialDeriv u v h (t, x, y) +
      h (t, x, y) * (deriv (fun ξ ↦ u (t, ξ, y)) x + deriv (fun ζ ↦ v (t, x, ζ)) y) := by
  rw [deriv_fun_mul (diffAt_x hh) (diffAt_x hu), deriv_fun_mul (diffAt_y hh) (diffAt_y hv),
    materialDeriv_apply]
  ring

/-- Specific energy $\mathcal{E} = \frac{u^2 + v^2}{2} + g(\frac{h}{2} + b) +
\frac{1}{6}(\dot{h} + \frac{3}{2}\dot{b})^2 + \frac{1}{8}\dot{b}^2$ of the classical 2D SGN
equations. -/
noncomputable def classicalSGNEnergy (g : ℝ) (u v b h : ℝ × ℝ × ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun p ↦ ((u p) ^ 2 + (v p) ^ 2) / 2 + g * (h p / 2 + b p) +
    (1 / 6 : ℝ) * (materialDeriv u v h p + (3 / 2 : ℝ) * materialDeriv u v b p) ^ 2 +
    (1 / 8 : ℝ) * (materialDeriv u v b p) ^ 2

theorem classicalSGNEnergy_def (g : ℝ) (u v b h : ℝ × ℝ × ℝ → ℝ) :
    classicalSGNEnergy g u v b h = fun p ↦ ((u p) ^ 2 + (v p) ^ 2) / 2 + g * (h p / 2 + b p) +
      (1 / 6 : ℝ) * (materialDeriv u v h p + (3 / 2 : ℝ) * materialDeriv u v b p) ^ 2 +
      (1 / 8 : ℝ) * (materialDeriv u v b p) ^ 2 := by rfl

@[simp, grind =]
theorem classicalSGNEnergy_apply (g : ℝ) (u v b h : ℝ × ℝ × ℝ → ℝ) (t x y : ℝ) :
    classicalSGNEnergy g u v b h (t, x, y) =
      ((u (t, x, y)) ^ 2 + (v (t, x, y)) ^ 2) / 2 + g * (h (t, x, y) / 2 + b (t, x, y)) +
        (1 / 6 : ℝ) *
          (materialDeriv u v h (t, x, y) + (3 / 2 : ℝ) * materialDeriv u v b (t, x, y)) ^ 2 +
        (1 / 8 : ℝ) * (materialDeriv u v b (t, x, y)) ^ 2 := by rfl

/-- Total pressure
$P_{\mathrm{cl}} = \frac{g h^2}{2} + \frac{h^2}{3}(\ddot{h} + \frac{3}{2}\ddot{b})$
of the classical 2D SGN equations. -/
noncomputable def classicalSGNPressure (g : ℝ) (u v b h : ℝ × ℝ × ℝ → ℝ) : ℝ × ℝ × ℝ → ℝ :=
  fun p ↦ g * (h p) ^ 2 / 2 +
    (h p) ^ 2 / 3 * (secondMaterialDeriv u v h p + (3 / 2 : ℝ) * secondMaterialDeriv u v b p)

theorem classicalSGNPressure_def (g : ℝ) (u v b h : ℝ × ℝ × ℝ → ℝ) :
    classicalSGNPressure g u v b h = fun p ↦ g * (h p) ^ 2 / 2 +
      (h p) ^ 2 / 3 * (secondMaterialDeriv u v h p + (3 / 2 : ℝ) * secondMaterialDeriv u v b p) :=
  by rfl

@[simp, grind =]
theorem classicalSGNPressure_apply (g : ℝ) (u v b h : ℝ × ℝ × ℝ → ℝ) (t x y : ℝ) :
    classicalSGNPressure g u v b h (t, x, y) = g * (h (t, x, y)) ^ 2 / 2 +
      (h (t, x, y)) ^ 2 / 3 * (secondMaterialDeriv u v h (t, x, y) +
        (3 / 2 : ℝ) * secondMaterialDeriv u v b (t, x, y)) := by rfl

/-- Pointwise classical 2D Serre--Green--Naghdi system with variable bathymetry at $(t, x, y)$. -/
def SatisfiesClassical2DSGNAt (g : ℝ) (b h u v : ℝ × ℝ × ℝ → ℝ) (t x y : ℝ) : Prop :=
  deriv (fun τ ↦ h (τ, x, y)) t + deriv (fun ξ ↦ h (t, ξ, y) * u (t, ξ, y)) x +
      deriv (fun ζ ↦ h (t, x, ζ) * v (t, x, ζ)) y = 0 ∧
    deriv (fun τ ↦ h (τ, x, y) * u (τ, x, y)) t +
      deriv (fun ξ ↦ h (t, ξ, y) * (u (t, ξ, y)) ^ 2 +
        classicalSGNPressure g u v b h (t, ξ, y)) x +
      deriv (fun ζ ↦ h (t, x, ζ) * u (t, x, ζ) * v (t, x, ζ)) y +
      (g * h (t, x, y) + h (t, x, y) * (secondMaterialDeriv u v b (t, x, y) +
        (1 / 2 : ℝ) * secondMaterialDeriv u v h (t, x, y))) * deriv (fun ξ ↦ b (t, ξ, y)) x = 0 ∧
    deriv (fun τ ↦ h (τ, x, y) * v (τ, x, y)) t +
      deriv (fun ξ ↦ h (t, ξ, y) * v (t, ξ, y) * u (t, ξ, y)) x +
      deriv (fun ζ ↦ h (t, x, ζ) * (v (t, x, ζ)) ^ 2 +
        classicalSGNPressure g u v b h (t, x, ζ)) y +
      (g * h (t, x, y) + h (t, x, y) * (secondMaterialDeriv u v b (t, x, y) +
        (1 / 2 : ℝ) * secondMaterialDeriv u v h (t, x, y))) * deriv (fun ζ ↦ b (t, x, ζ)) y = 0

@[simp, grind =]
theorem satisfiesClassical2DSGNAt_iff (g : ℝ) (b h u v : ℝ × ℝ × ℝ → ℝ) (t x y : ℝ) :
    SatisfiesClassical2DSGNAt g b h u v t x y ↔
      deriv (fun τ ↦ h (τ, x, y)) t + deriv (fun ξ ↦ h (t, ξ, y) * u (t, ξ, y)) x +
          deriv (fun ζ ↦ h (t, x, ζ) * v (t, x, ζ)) y = 0 ∧
        deriv (fun τ ↦ h (τ, x, y) * u (τ, x, y)) t +
          deriv (fun ξ ↦ h (t, ξ, y) * (u (t, ξ, y)) ^ 2 +
            classicalSGNPressure g u v b h (t, ξ, y)) x +
          deriv (fun ζ ↦ h (t, x, ζ) * u (t, x, ζ) * v (t, x, ζ)) y +
          (g * h (t, x, y) + h (t, x, y) * (secondMaterialDeriv u v b (t, x, y) +
            (1 / 2 : ℝ) * secondMaterialDeriv u v h (t, x, y))) *
            deriv (fun ξ ↦ b (t, ξ, y)) x = 0 ∧
        deriv (fun τ ↦ h (τ, x, y) * v (τ, x, y)) t +
          deriv (fun ξ ↦ h (t, ξ, y) * v (t, ξ, y) * u (t, ξ, y)) x +
          deriv (fun ζ ↦ h (t, x, ζ) * (v (t, x, ζ)) ^ 2 +
            classicalSGNPressure g u v b h (t, x, ζ)) y +
          (g * h (t, x, y) + h (t, x, y) * (secondMaterialDeriv u v b (t, x, y) +
            (1 / 2 : ℝ) * secondMaterialDeriv u v h (t, x, y))) *
            deriv (fun ζ ↦ b (t, x, ζ)) y = 0 := Iff.rfl

private theorem deriv_classicalSGNEnergy_1d (g : ℝ) {u1 v1 b1 h1 dh1 db1 : ℝ → ℝ} {s : ℝ}
    (du : DifferentiableAt ℝ u1 s) (dv : DifferentiableAt ℝ v1 s)
    (db : DifferentiableAt ℝ b1 s) (dh : DifferentiableAt ℝ h1 s)
    (ddh : DifferentiableAt ℝ dh1 s) (ddb : DifferentiableAt ℝ db1 s) :
    deriv (fun r ↦ ((u1 r) ^ 2 + (v1 r) ^ 2) / 2 + g * (h1 r / 2 + b1 r) +
        (1 / 6 : ℝ) * (dh1 r + (3 / 2 : ℝ) * db1 r) ^ 2 + (1 / 8 : ℝ) * (db1 r) ^ 2) s =
      u1 s * deriv u1 s + v1 s * deriv v1 s + g * (deriv h1 s / 2 + deriv b1 s) +
        (1 / 3 : ℝ) * (dh1 s + (3 / 2 : ℝ) * db1 s) *
          (deriv dh1 s + (3 / 2 : ℝ) * deriv db1 s) + (1 / 4 : ℝ) * db1 s * deriv db1 s := by
  have hd := (((hasDerivAt_sq_fun du.hasDerivAt).add
      (hasDerivAt_sq_fun dv.hasDerivAt)).div_const (2 : ℝ)).add
    (((dh.hasDerivAt.div_const (2 : ℝ)).add db.hasDerivAt).const_mul g) |>.add
    ((hasDerivAt_sq_fun (ddh.hasDerivAt.add (ddb.hasDerivAt.const_mul (3 / 2 : ℝ)))).const_mul
      (1 / 6 : ℝ)) |>.add
    ((hasDerivAt_sq_fun ddb.hasDerivAt).const_mul (1 / 8 : ℝ))
  refine Eq.trans (congrArg (fun f ↦ deriv f s) ?_) (hd.deriv.trans ?_)
  · ext r; simp only [Pi.add_apply]
  · simp only [Pi.add_apply]; ring

/-- Exact continuous energy conservation law
$(h \mathcal{E})_t + \partial_x ((h \mathcal{E} + P_{\mathrm{cl}}) u) +
\partial_y ((h \mathcal{E} + P_{\mathrm{cl}}) v) = 0$
for $C^3$ solutions of the classical 2D SGN system over time-independent bathymetry. -/
theorem classical2DSGN_energy_conservation (g : ℝ) (b h u v : ℝ × ℝ × ℝ → ℝ) (t x y : ℝ)
    (hb : ContDiff ℝ 3 b) (hh : ContDiff ℝ 3 h) (hu : ContDiff ℝ 3 u) (hv : ContDiff ℝ 3 v)
    (hbt : deriv (fun τ ↦ b (τ, x, y)) t = 0)
    (hsgn : SatisfiesClassical2DSGNAt g b h u v t x y) :
    deriv (fun τ ↦ h (τ, x, y) * classicalSGNEnergy g u v b h (τ, x, y)) t +
      deriv (fun ξ ↦ (h (t, ξ, y) * classicalSGNEnergy g u v b h (t, ξ, y) +
        classicalSGNPressure g u v b h (t, ξ, y)) * u (t, ξ, y)) x +
      deriv (fun ζ ↦ (h (t, x, ζ) * classicalSGNEnergy g u v b h (t, x, ζ) +
        classicalSGNPressure g u v b h (t, x, ζ)) * v (t, x, ζ)) y = 0 := by
  have hu2 := hu.of_le (m := 2) (by norm_num); have hv2 := hv.of_le (m := 2) (by norm_num)
  have hu1 := hu.of_le (m := 1) (by norm_num); have hv1 := hv.of_le (m := 1) (by norm_num)
  have hh1 := hh.of_le (m := 1) (by norm_num); have hb1 := hb.of_le (m := 1) (by norm_num)
  have hdh2 := contDiff_materialDeriv hu2 hv2 hh (by norm_num)
  have hdb2 := contDiff_materialDeriv hu2 hv2 hb (by norm_num)
  have hdh1 := hdh2.of_le (m := 1) (by norm_num); have hdb1 := hdb2.of_le (m := 1) (by norm_num)
  have hddh1 := contDiff_materialDeriv hu1 hv1 hdh2 (by norm_num)
  have hddb1 := contDiff_materialDeriv hu1 hv1 hdb2 (by norm_num)
  have hE1 : ContDiff ℝ 1 (classicalSGNEnergy g u v b h) := by
    rw [classicalSGNEnergy_def]
    exact (((((hu1.pow 2).add (hv1.pow 2)).div_const (2 : ℝ)).add
      ((contDiff_const (c := g)).mul ((hh1.div_const (2 : ℝ)).add hb1))).add
      ((contDiff_const (c := (1 / 6 : ℝ))).mul
        ((hdh1.add ((contDiff_const (c := (3 / 2 : ℝ))).mul hdb1)).pow 2))).add
      ((contDiff_const (c := (1 / 8 : ℝ))).mul (hdb1.pow 2))
  have hP1 : ContDiff ℝ 1 (classicalSGNPressure g u v b h) := by
    rw [classicalSGNPressure_def]
    exact (((contDiff_const (c := g)).mul (hh1.pow 2)).div_const (2 : ℝ)).add
      (((hh1.pow 2).div_const (3 : ℝ)).mul
        (hddh1.add ((contDiff_const (c := (3 / 2 : ℝ))).mul hddb1)))
  have d_h := hh1.differentiable (by norm_num) (t, x, y)
  have d_b := hb1.differentiable (by norm_num) (t, x, y)
  have d_u := hu1.differentiable (by norm_num) (t, x, y)
  have d_v := hv1.differentiable (by norm_num) (t, x, y)
  have d_dh := hdh1.differentiable (by norm_num) (t, x, y)
  have d_db := hdb1.differentiable (by norm_num) (t, x, y)
  have d_E := hE1.differentiable (by norm_num) (t, x, y)
  have d_P := hP1.differentiable (by norm_num) (t, x, y)
  rcases hsgn with ⟨hcont, hmomx, hmomy⟩
  have hcont_div := continuity_div_identity d_h d_u d_v
  have htr_u := transport_identity d_h d_u d_v d_u
  have htr_v := transport_identity d_h d_u d_v d_v
  have htr_E := transport_identity d_h d_u d_v d_E
  rw [deriv_mom_split (diffAt_x d_h) (diffAt_x d_u) (diffAt_x d_P)] at hmomx
  rw [deriv_mom_split (diffAt_y d_h) (diffAt_y d_v) (diffAt_y d_P)] at hmomy
  rw [deriv_flux_split (diffAt_x d_h) (diffAt_x d_E) (diffAt_x d_P) (diffAt_x d_u),
    deriv_flux_split (diffAt_y d_h) (diffAt_y d_E) (diffAt_y d_P) (diffAt_y d_v)]
  have hdE : materialDeriv u v (classicalSGNEnergy g u v b h) (t, x, y) =
      u (t, x, y) * materialDeriv u v u (t, x, y) + v (t, x, y) * materialDeriv u v v (t, x, y) +
        g * ((1 / 2 : ℝ) * materialDeriv u v h (t, x, y) + materialDeriv u v b (t, x, y)) +
        (1 / 3 : ℝ) *
          (materialDeriv u v h (t, x, y) + (3 / 2 : ℝ) * materialDeriv u v b (t, x, y)) *
          (secondMaterialDeriv u v h (t, x, y) +
            (3 / 2 : ℝ) * secondMaterialDeriv u v b (t, x, y)) +
        (1 / 4 : ℝ) * materialDeriv u v b (t, x, y) * secondMaterialDeriv u v b (t, x, y) := by
    rw [materialDeriv_apply]; simp only [classicalSGNEnergy_apply]
    rw [deriv_classicalSGNEnergy_1d g (diffAt_t d_u) (diffAt_t d_v) (diffAt_t d_b)
        (diffAt_t d_h) (diffAt_t d_dh) (diffAt_t d_db),
      deriv_classicalSGNEnergy_1d g (diffAt_x d_u) (diffAt_x d_v) (diffAt_x d_b)
        (diffAt_x d_h) (diffAt_x d_dh) (diffAt_x d_db),
      deriv_classicalSGNEnergy_1d g (diffAt_y d_u) (diffAt_y d_v) (diffAt_y d_b)
        (diffAt_y d_h) (diffAt_y d_dh) (diffAt_y d_db)]
    simp only [secondMaterialDeriv_apply, materialDeriv_apply]; ring
  have hdb_eq : materialDeriv u v b (t, x, y) =
      u (t, x, y) * deriv (fun ξ ↦ b (t, ξ, y)) x + v (t, x, y) * deriv (fun ζ ↦ b (t, x, ζ)) y :=
    by rw [materialDeriv_apply, hbt, zero_add]
  rw [classicalSGNPressure_apply] at *
  linear_combination htr_E + h (t, x, y) * hdE + u (t, x, y) * hmomx - u (t, x, y) * htr_u +
    v (t, x, y) * hmomy - v (t, x, y) * htr_v +
    (classicalSGNEnergy g u v b h (t, x, y) - u (t, x, y) ^ 2 - v (t, x, y) ^ 2 +
      g * h (t, x, y) / 2 + h (t, x, y) / 3 * (secondMaterialDeriv u v h (t, x, y) +
        (3 / 2 : ℝ) * secondMaterialDeriv u v b (t, x, y))) * hcont -
    (g * h (t, x, y) / 2 + h (t, x, y) / 3 * (secondMaterialDeriv u v h (t, x, y) +
      (3 / 2 : ℝ) * secondMaterialDeriv u v b (t, x, y))) * hcont_div +
    (g * h (t, x, y) + h (t, x, y) * (secondMaterialDeriv u v b (t, x, y) +
      (1 / 2 : ℝ) * secondMaterialDeriv u v h (t, x, y))) * hdb_eq

/-! ### Hyperbolic 2D SGN Approximation with Variable Bathymetry -/

/-- Pointwise hyperbolic 2D Serre--Green--Naghdi system with variable bathymetry at $(t, x, y)$. -/
def SatisfiesHyperbolic2DSGNAt (g lam : ℝ) (b h u v w η : ℝ × ℝ × ℝ → ℝ) (t x y : ℝ) : Prop :=
  deriv (fun τ ↦ h (τ, x, y)) t + deriv (fun ξ ↦ h (t, ξ, y) * u (t, ξ, y)) x +
      deriv (fun ζ ↦ h (t, x, ζ) * v (t, x, ζ)) y = 0 ∧
    deriv (fun τ ↦ h (τ, x, y) * u (τ, x, y)) t +
      deriv (fun ξ ↦ h (t, ξ, y) * (u (t, ξ, y)) ^ 2 +
        ((1 / 2 : ℝ) * g * (h (t, ξ, y)) ^ 2 +
          h (t, ξ, y) * sgnPressure lam (h (t, ξ, y)) (η (t, ξ, y)))) x +
      deriv (fun ζ ↦ h (t, x, ζ) * u (t, x, ζ) * v (t, x, ζ)) y +
      (g * h (t, x, y) + (3 / 2 : ℝ) * (h (t, x, y) / η (t, x, y)) *
        sgnPressure lam (h (t, x, y)) (η (t, x, y))) * deriv (fun ξ ↦ b (t, ξ, y)) x = 0 ∧
    deriv (fun τ ↦ h (τ, x, y) * v (τ, x, y)) t +
      deriv (fun ξ ↦ h (t, ξ, y) * v (t, ξ, y) * u (t, ξ, y)) x +
      deriv (fun ζ ↦ h (t, x, ζ) * (v (t, x, ζ)) ^ 2 +
        ((1 / 2 : ℝ) * g * (h (t, x, ζ)) ^ 2 +
          h (t, x, ζ) * sgnPressure lam (h (t, x, ζ)) (η (t, x, ζ)))) y +
      (g * h (t, x, y) + (3 / 2 : ℝ) * (h (t, x, y) / η (t, x, y)) *
        sgnPressure lam (h (t, x, y)) (η (t, x, y))) * deriv (fun ζ ↦ b (t, x, ζ)) y = 0 ∧
    deriv (fun τ ↦ h (τ, x, y) * η (τ, x, y)) t +
      deriv (fun ξ ↦ h (t, ξ, y) * η (t, ξ, y) * u (t, ξ, y)) x +
      deriv (fun ζ ↦ h (t, x, ζ) * η (t, x, ζ) * v (t, x, ζ)) y +
      (3 / 2 : ℝ) * h (t, x, y) *
        (u (t, x, y) * deriv (fun ξ ↦ b (t, ξ, y)) x +
          v (t, x, y) * deriv (fun ζ ↦ b (t, x, ζ)) y) = h (t, x, y) * w (t, x, y) ∧
    deriv (fun τ ↦ h (τ, x, y) * w (τ, x, y)) t +
      deriv (fun ξ ↦ h (t, ξ, y) * w (t, ξ, y) * u (t, ξ, y)) x +
      deriv (fun ζ ↦ h (t, x, ζ) * w (t, x, ζ) * v (t, x, ζ)) y =
      lam * (1 - η (t, x, y) / h (t, x, y)) ∧
    deriv (fun τ ↦ b (τ, x, y)) t = 0

@[simp, grind =]
theorem satisfiesHyperbolic2DSGNAt_iff (g lam : ℝ)
    (b h u v w η : ℝ × ℝ × ℝ → ℝ) (t x y : ℝ) :
    SatisfiesHyperbolic2DSGNAt g lam b h u v w η t x y ↔
      deriv (fun τ ↦ h (τ, x, y)) t + deriv (fun ξ ↦ h (t, ξ, y) * u (t, ξ, y)) x +
          deriv (fun ζ ↦ h (t, x, ζ) * v (t, x, ζ)) y = 0 ∧
        deriv (fun τ ↦ h (τ, x, y) * u (τ, x, y)) t +
          deriv (fun ξ ↦ h (t, ξ, y) * (u (t, ξ, y)) ^ 2 +
            ((1 / 2 : ℝ) * g * (h (t, ξ, y)) ^ 2 +
              h (t, ξ, y) * sgnPressure lam (h (t, ξ, y)) (η (t, ξ, y)))) x +
          deriv (fun ζ ↦ h (t, x, ζ) * u (t, x, ζ) * v (t, x, ζ)) y +
          (g * h (t, x, y) + (3 / 2 : ℝ) * (h (t, x, y) / η (t, x, y)) *
            sgnPressure lam (h (t, x, y)) (η (t, x, y))) * deriv (fun ξ ↦ b (t, ξ, y)) x = 0 ∧
        deriv (fun τ ↦ h (τ, x, y) * v (τ, x, y)) t +
          deriv (fun ξ ↦ h (t, ξ, y) * v (t, ξ, y) * u (t, ξ, y)) x +
          deriv (fun ζ ↦ h (t, x, ζ) * (v (t, x, ζ)) ^ 2 +
            ((1 / 2 : ℝ) * g * (h (t, x, ζ)) ^ 2 +
              h (t, x, ζ) * sgnPressure lam (h (t, x, ζ)) (η (t, x, ζ)))) y +
          (g * h (t, x, y) + (3 / 2 : ℝ) * (h (t, x, y) / η (t, x, y)) *
            sgnPressure lam (h (t, x, y)) (η (t, x, y))) * deriv (fun ζ ↦ b (t, x, ζ)) y = 0 ∧
        deriv (fun τ ↦ h (τ, x, y) * η (τ, x, y)) t +
          deriv (fun ξ ↦ h (t, ξ, y) * η (t, ξ, y) * u (t, ξ, y)) x +
          deriv (fun ζ ↦ h (t, x, ζ) * η (t, x, ζ) * v (t, x, ζ)) y +
          (3 / 2 : ℝ) * h (t, x, y) *
            (u (t, x, y) * deriv (fun ξ ↦ b (t, ξ, y)) x +
              v (t, x, y) * deriv (fun ζ ↦ b (t, x, ζ)) y) = h (t, x, y) * w (t, x, y) ∧
        deriv (fun τ ↦ h (τ, x, y) * w (τ, x, y)) t +
          deriv (fun ξ ↦ h (t, ξ, y) * w (t, ξ, y) * u (t, ξ, y)) x +
          deriv (fun ζ ↦ h (t, x, ζ) * w (t, x, ζ) * v (t, x, ζ)) y =
          lam * (1 - η (t, x, y) / h (t, x, y)) ∧
        deriv (fun τ ↦ b (τ, x, y)) t = 0 := Iff.rfl

private theorem deriv_sgnHydro_1d (g lam : ℝ) {h1 η1 : ℝ → ℝ} {s : ℝ}
    (dh : DifferentiableAt ℝ h1 s) (dη : DifferentiableAt ℝ η1 s) (hh0 : h1 s ≠ 0) :
    DifferentiableAt ℝ (fun r ↦ (1 / 2 : ℝ) * g * (h1 r) ^ 2 +
        h1 r * sgnPressure lam (h1 r) (η1 r)) s ∧
      deriv (fun r ↦ (1 / 2 : ℝ) * g * (h1 r) ^ 2 + h1 r * sgnPressure lam (h1 r) (η1 r)) s =
        deriv (fun r ↦ sgnFluxPressure g lam (h1 r) (η1 r)) s := by
  have hq := dη.hasDerivAt.div dh.hasDerivAt hh0
  have hd1 := ((hasDerivAt_sq_fun dh.hasDerivAt).const_mul ((1 / 2 : ℝ) * g)).add
    (dh.hasDerivAt.mul ((hq.const_mul (lam / 3)).mul ((hasDerivAt_const s (1 : ℝ)).sub hq)))
  have hd2 := (((hasDerivAt_sq_fun dh.hasDerivAt).const_mul g).div_const (2 : ℝ)).add
    ((dη.hasDerivAt.const_mul (lam / 3)).mul ((hasDerivAt_const s (1 : ℝ)).sub hq))
  have hd1' : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * g * (h1 r) ^ 2 +
      h1 r * sgnPressure lam (h1 r) (η1 r)) _ s :=
    hd1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
      simp only [sgnPressure_def, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply])
  have hd2' : HasDerivAt (fun r ↦ sgnFluxPressure g lam (h1 r) (η1 r)) _ s :=
    hd2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun r ↦ by
      simp only [sgnFluxPressure_def, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.div_apply])
  refine ⟨hd1'.differentiableAt, ?_⟩
  rw [hd1'.deriv, hd2'.deriv]
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.div_apply]
  field_simp [hh0]; ring

private theorem deriv_sgnPhi_1d (g lam : ℝ) {b1 h1 u1 v1 w1 η1 : ℝ → ℝ} {s : ℝ}
    (db : DifferentiableAt ℝ b1 s) (dh : DifferentiableAt ℝ h1 s)
    (du : DifferentiableAt ℝ u1 s) (dv : DifferentiableAt ℝ v1 s)
    (dw : DifferentiableAt ℝ w1 s) (dη : DifferentiableAt ℝ η1 s) (hh0 : h1 s ≠ 0) :
    deriv (fun r ↦ ((u1 r) ^ 2 + (v1 r) ^ 2) / 2 +
        ((1 / 6 : ℝ) * (w1 r) ^ 2 + (g / 2) * (h1 r + 2 * b1 r) +
          (lam / 6) * (η1 r / h1 r - 1) ^ 2)) s =
      u1 s * deriv u1 s + v1 s * deriv v1 s + (1 / 3 : ℝ) * w1 s * deriv w1 s +
        (g / 2) * (deriv h1 s + 2 * deriv b1 s) +
        (lam / 3) * (η1 s / h1 s - 1) * ((deriv η1 s * h1 s - η1 s * deriv h1 s) / (h1 s) ^ 2) := by
  have hq := dη.hasDerivAt.div dh.hasDerivAt hh0
  have hd := (((hasDerivAt_sq_fun du.hasDerivAt).add
      (hasDerivAt_sq_fun dv.hasDerivAt)).div_const (2 : ℝ)).add
    ((((hasDerivAt_sq_fun dw.hasDerivAt).const_mul (1 / 6 : ℝ)).add
      ((dh.hasDerivAt.add (db.hasDerivAt.const_mul (2 : ℝ))).const_mul (g / 2))).add
      ((hasDerivAt_sq_fun (hq.sub (hasDerivAt_const s (1 : ℝ)))).const_mul (lam / 6)))
  refine Eq.trans (congrArg (fun f ↦ deriv f s) ?_) (hd.deriv.trans ?_)
  · ext r; simp only [Pi.add_apply, Pi.sub_apply, Pi.div_apply]
  · simp only [Pi.sub_apply, Pi.div_apply]; ring

/-- Exact continuous energy conservation law
$\partial_t E + \partial_x ((E + P) u) + \partial_y ((E + P) v) = 0$
for differentiable solutions of the hyperbolic 2D SGN system with $h \neq 0$ and $\eta \neq 0$. -/
theorem hyperbolic2DSGN_energy_conservation (g lam : ℝ)
    (b h u v w η : ℝ × ℝ × ℝ → ℝ) (t x y : ℝ)
    (hb : DifferentiableAt ℝ b (t, x, y)) (hh : DifferentiableAt ℝ h (t, x, y))
    (hu : DifferentiableAt ℝ u (t, x, y)) (hv : DifferentiableAt ℝ v (t, x, y))
    (hw : DifferentiableAt ℝ w (t, x, y)) (hη : DifferentiableAt ℝ η (t, x, y))
    (hh0 : h (t, x, y) ≠ 0) (hη0 : η (t, x, y) ≠ 0)
    (hsgn : SatisfiesHyperbolic2DSGNAt g lam b h u v w η t x y) :
    deriv (fun τ ↦ sgnPointEnergy g lam (b (τ, x, y)) (h (τ, x, y))
        (u (τ, x, y)) (v (τ, x, y)) (w (τ, x, y)) (η (τ, x, y))) t +
      deriv (fun ξ ↦ (sgnPointEnergy g lam (b (t, ξ, y)) (h (t, ξ, y))
          (u (t, ξ, y)) (v (t, ξ, y)) (w (t, ξ, y)) (η (t, ξ, y)) +
        sgnFluxPressure g lam (h (t, ξ, y)) (η (t, ξ, y))) * u (t, ξ, y)) x +
      deriv (fun ζ ↦ (sgnPointEnergy g lam (b (t, x, ζ)) (h (t, x, ζ))
          (u (t, x, ζ)) (v (t, x, ζ)) (w (t, x, ζ)) (η (t, x, ζ)) +
        sgnFluxPressure g lam (h (t, x, ζ)) (η (t, x, ζ))) * v (t, x, ζ)) y = 0 := by
  let Φ : ℝ × ℝ × ℝ → ℝ := fun p ↦ ((u p) ^ 2 + (v p) ^ 2) / 2 +
    ((1 / 6 : ℝ) * (w p) ^ 2 + (g / 2) * (h p + 2 * b p) + (lam / 6) * (η p / h p - 1) ^ 2)
  let P : ℝ × ℝ × ℝ → ℝ := fun p ↦ sgnFluxPressure g lam (h p) (η p)
  have d_rat : DifferentiableAt ℝ (fun p ↦ η p / h p) (t, x, y) := by
    simp only [div_eq_mul_inv]; exact hη.mul ((differentiableAt_inv hh0).comp (t, x, y) hh)
  have d_Φ : DifferentiableAt ℝ Φ (t, x, y) := by
    have heq : Φ = fun p ↦ (1 / 2 : ℝ) * ((u p) ^ 2 + (v p) ^ 2) +
        ((1 / 6 : ℝ) * (w p) ^ 2 + (g / 2) * (h p + 2 * b p) +
          (lam / 6) * (η p / h p - 1) ^ 2) := by ext p; simp only [Φ]; ring
    rw [heq]
    exact (((hu.pow 2).add (hv.pow 2)).const_mul (1 / 2 : ℝ)).add
      ((((hw.pow 2).const_mul (1 / 6 : ℝ)).add
        ((hh.add (hb.const_mul (2 : ℝ))).const_mul (g / 2))).add
        (((d_rat.sub_const (1 : ℝ)).pow 2).const_mul (lam / 6)))
  have d_P : DifferentiableAt ℝ P (t, x, y) := by
    have heq : P = fun p ↦ (g / 2) * (h p) ^ 2 + (lam / 3) * η p * (1 - η p / h p) := by
      ext p; simp only [P, sgnFluxPressure_def]; ring
    rw [heq]
    exact ((hh.pow 2).const_mul (g / 2)).add
      ((hη.const_mul (lam / 3)).mul ((differentiableAt_const (1 : ℝ)).sub d_rat))
  rcases deriv_sgnHydro_1d g lam (diffAt_x hh) (diffAt_x hη) hh0 with ⟨hd_hpx, hhp_x⟩
  rcases deriv_sgnHydro_1d g lam (diffAt_y hh) (diffAt_y hη) hh0 with ⟨hd_hpy, hhp_y⟩
  rcases hsgn with ⟨hcont, hmomx, hmomy, hηbal, hwbal, hbt⟩
  have htr_u := transport_identity hh hu hv hu
  have htr_v := transport_identity hh hu hv hv
  have htr_η := transport_identity hh hu hv hη
  have htr_w := transport_identity hh hu hv hw
  have htr_Φ := transport_identity hh hu hv d_Φ
  have hcont_div := continuity_div_identity hh hu hv
  rw [deriv_mom_split (diffAt_x hh) (diffAt_x hu) hd_hpx, hhp_x] at hmomx
  rw [deriv_mom_split (diffAt_y hh) (diffAt_y hv) hd_hpy, hhp_y] at hmomy
  have hdΦ : materialDeriv u v Φ (t, x, y) =
      u (t, x, y) * materialDeriv u v u (t, x, y) +
        v (t, x, y) * materialDeriv u v v (t, x, y) +
        (1 / 3 : ℝ) * w (t, x, y) * materialDeriv u v w (t, x, y) +
        (g / 2) * (materialDeriv u v h (t, x, y) + 2 * materialDeriv u v b (t, x, y)) +
        (lam / 3) * (η (t, x, y) / h (t, x, y) - 1) *
          ((materialDeriv u v η (t, x, y) * h (t, x, y) -
            η (t, x, y) * materialDeriv u v h (t, x, y)) / (h (t, x, y)) ^ 2) := by
    rw [materialDeriv_apply]; dsimp only [Φ]
    rw [deriv_sgnPhi_1d g lam (diffAt_t hb) (diffAt_t hh) (diffAt_t hu) (diffAt_t hv)
        (diffAt_t hw) (diffAt_t hη) hh0,
      deriv_sgnPhi_1d g lam (diffAt_x hb) (diffAt_x hh) (diffAt_x hu) (diffAt_x hv)
        (diffAt_x hw) (diffAt_x hη) hh0,
      deriv_sgnPhi_1d g lam (diffAt_y hb) (diffAt_y hh) (diffAt_y hu) (diffAt_y hv)
        (diffAt_y hw) (diffAt_y hη) hh0]
    simp only [materialDeriv_apply]; ring
  simp_rw [sgnPointEnergy_def]
  change deriv (fun τ ↦ h (τ, x, y) * Φ (τ, x, y)) t +
      deriv (fun ξ ↦ (h (t, ξ, y) * Φ (t, ξ, y) + P (t, ξ, y)) * u (t, ξ, y)) x +
      deriv (fun ζ ↦ (h (t, x, ζ) * Φ (t, x, ζ) + P (t, x, ζ)) * v (t, x, ζ)) y = 0
  rw [deriv_flux_split (diffAt_x hh) (diffAt_x d_Φ) (diffAt_x d_P) (diffAt_x hu),
    deriv_flux_split (diffAt_y hh) (diffAt_y d_Φ) (diffAt_y d_P) (diffAt_y hv)]
  have hdb_eq : materialDeriv u v b (t, x, y) =
      u (t, x, y) * deriv (fun ξ ↦ b (t, ξ, y)) x + v (t, x, y) * deriv (fun ζ ↦ b (t, x, ζ)) y :=
    by rw [materialDeriv_apply, hbt, zero_add]
  have hp_src : (3 / 2 : ℝ) * (h (t, x, y) / η (t, x, y)) *
      sgnPressure lam (h (t, x, y)) (η (t, x, y)) =
      (lam / 2) * (1 - η (t, x, y) / h (t, x, y)) := by
    rw [sgnPressure_def]; field_simp [hh0, hη0]
  rw [hp_src] at hmomx hmomy
  have hP_val : P (t, x, y) =
      g * (h (t, x, y)) ^ 2 / 2 + (lam / 3) * η (t, x, y) * (1 - η (t, x, y) / h (t, x, y)) := by
    dsimp only [P]; rw [sgnFluxPressure_def]
  rw [hP_val]
  rw [hcont, zero_mul, zero_add] at htr_u htr_v htr_η htr_w htr_Φ
  have hcont0 : materialDeriv u v h (t, x, y) +
      h (t, x, y) * (deriv (fun ξ ↦ u (t, ξ, y)) x + deriv (fun ζ ↦ v (t, x, ζ)) y) = 0 := by
    linarith [hcont, hcont_div]
  apply mul_left_cancel₀ hh0; rw [mul_zero]
  have hrat_simp : h (t, x, y) * (h (t, x, y) *
      (lam / 3 * (η (t, x, y) / h (t, x, y) - 1) *
        ((materialDeriv u v η (t, x, y) * h (t, x, y) -
            η (t, x, y) * materialDeriv u v h (t, x, y)) / h (t, x, y) ^ 2))) =
      (lam / 3) * (η (t, x, y) / h (t, x, y) - 1) *
        (materialDeriv u v η (t, x, y) * h (t, x, y) -
          η (t, x, y) * materialDeriv u v h (t, x, y)) := by field_simp [hh0]
  linear_combination h (t, x, y) * htr_Φ + (h (t, x, y)) ^ 2 * hdΦ + hrat_simp +
    h (t, x, y) * u (t, x, y) * (hmomx - htr_u) +
    h (t, x, y) * v (t, x, y) * (hmomy - htr_v) +
    (1 / 3 : ℝ) * h (t, x, y) * w (t, x, y) * (hwbal - htr_w) +
    (lam / 3) * (η (t, x, y) / h (t, x, y) - 1) * (hηbal - htr_η) +
    (g * (h (t, x, y)) ^ 2 / 2 +
      (lam / 3) * η (t, x, y) * (1 - η (t, x, y) / h (t, x, y))) * hcont0 +
    g * (h (t, x, y)) ^ 2 * hdb_eq

/-- Pointwise relaxation residual identity and $O(|\lambda|^{-1})$ modulus relation: for any
solution of the hyperbolic 2D SGN system at $(t, x, y)$ with $\lambda \neq 0$ and
$h(t, x, y) \neq 0$, the auxiliary variable satisfies
$\eta(t, x, y) - h(t, x, y) = -(h(t, x, y) / \lambda)
(\partial_t(hw) + \partial_x(hwu) + \partial_y(hwv))$. -/
theorem hyperbolic2DSGN_eta_relaxation_bound (g lam : ℝ)
    (b h u v w η : ℝ × ℝ × ℝ → ℝ) (t x y : ℝ)
    (hlam : lam ≠ 0) (hh0 : h (t, x, y) ≠ 0)
    (hsgn : SatisfiesHyperbolic2DSGNAt g lam b h u v w η t x y) :
    η (t, x, y) - h (t, x, y) =
      -(h (t, x, y) / lam) *
        (deriv (fun τ ↦ h (τ, x, y) * w (τ, x, y)) t +
          deriv (fun ξ ↦ h (t, ξ, y) * w (t, ξ, y) * u (t, ξ, y)) x +
          deriv (fun ζ ↦ h (t, x, ζ) * w (t, x, ζ) * v (t, x, ζ)) y) ∧
      |η (t, x, y) - h (t, x, y)| =
        |h (t, x, y)| *
          |deriv (fun τ ↦ h (τ, x, y) * w (τ, x, y)) t +
            deriv (fun ξ ↦ h (t, ξ, y) * w (t, ξ, y) * u (t, ξ, y)) x +
            deriv (fun ζ ↦ h (t, x, ζ) * w (t, x, ζ) * v (t, x, ζ)) y| / |lam| := by
  rcases hsgn with ⟨_, _, _, _, hwbal, _⟩
  have heq : η (t, x, y) - h (t, x, y) =
      -(h (t, x, y) / lam) *
        (deriv (fun τ ↦ h (τ, x, y) * w (τ, x, y)) t +
          deriv (fun ξ ↦ h (t, ξ, y) * w (t, ξ, y) * u (t, ξ, y)) x +
          deriv (fun ζ ↦ h (t, x, ζ) * w (t, x, ζ) * v (t, x, ζ)) y) := by
    rw [hwbal]; field_simp [hlam, hh0]; ring
  refine ⟨heq, ?_⟩
  rw [heq, abs_mul, abs_neg, abs_div]; ring

/-- Relaxation limit $\eta_\lambda(t, x, y) \to h(t, x, y)$ as $\lambda \to \infty$ whenever a
$\lambda$-indexed family satisfies the hyperbolic 2D SGN system at $(t, x, y)$ with
$h(t, x, y) \neq 0$ and uniformly bounded $w$-flux divergence
$|\partial_t(h w_\lambda) + \partial_x(h w_\lambda u_\lambda) +
\partial_y(h w_\lambda v_\lambda)| \le M$ eventually as $\lambda \to \infty$. -/
theorem hyperbolic2DSGN_eta_tendsto_h (g M : ℝ)
    (b : ℝ → ℝ × ℝ × ℝ → ℝ) (h : ℝ × ℝ × ℝ → ℝ) (u v w η : ℝ → ℝ × ℝ × ℝ → ℝ) (t x y : ℝ)
    (hh0 : h (t, x, y) ≠ 0)
    (hsgn : ∀ᶠ lam in Filter.atTop,
      SatisfiesHyperbolic2DSGNAt g lam (b lam) h (u lam) (v lam) (w lam) (η lam) t x y)
    (hbdd : ∀ᶠ lam in Filter.atTop,
      |deriv (fun τ ↦ h (τ, x, y) * w lam (τ, x, y)) t +
        deriv (fun ξ ↦ h (t, ξ, y) * w lam (t, ξ, y) * u lam (t, ξ, y)) x +
        deriv (fun ζ ↦ h (t, x, ζ) * w lam (t, x, ζ) * v lam (t, x, ζ)) y| ≤ M) :
    Filter.Tendsto (fun lam ↦ η lam (t, x, y)) Filter.atTop (nhds (h (t, x, y))) := by
  let N : ℝ → ℝ := fun lam ↦ -h (t, x, y) *
    (deriv (fun τ ↦ h (τ, x, y) * w lam (τ, x, y)) t +
      deriv (fun ξ ↦ h (t, ξ, y) * w lam (t, ξ, y) * u lam (t, ξ, y)) x +
      deriv (fun ζ ↦ h (t, x, ζ) * w lam (t, x, ζ) * v lam (t, x, ζ)) y)
  have hN_bdd : ∀ᶠ lam in Filter.atTop, |N lam| ≤ |h (t, x, y)| * M :=
    hbdd.mono fun lam hlam ↦ by
      simp only [N, abs_mul, abs_neg]
      exact mul_le_mul_of_nonneg_left hlam (abs_nonneg _)
  have hdiv0 : Filter.Tendsto (fun lam ↦ N lam / lam) Filter.atTop (nhds 0) :=
    tendsto_bdd_div_atTop_nhds_zero
      (hN_bdd.mono fun _ hle ↦ (abs_le.mp hle).1)
      (hN_bdd.mono fun _ hle ↦ (abs_le.mp hle).2) Filter.tendsto_id
  have hlim : Filter.Tendsto (fun lam ↦ h (t, x, y) + N lam / lam)
      Filter.atTop (nhds (h (t, x, y))) := by
    simpa only [add_zero] using tendsto_const_nhds.add hdiv0
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ), hsgn] with lam hpos hsgn_lam
  have heq := (hyperbolic2DSGN_eta_relaxation_bound g lam (b lam) h (u lam) (v lam)
    (w lam) (η lam) t x y hpos.ne' hh0 hsgn_lam).1
  dsimp only [N]
  linarith [show -(h (t, x, y) / lam) *
      (deriv (fun τ ↦ h (τ, x, y) * w lam (τ, x, y)) t +
        deriv (fun ξ ↦ h (t, ξ, y) * w lam (t, ξ, y) * u lam (t, ξ, y)) x +
        deriv (fun ζ ↦ h (t, x, ζ) * w lam (t, x, ζ) * v lam (t, x, ζ)) y) = N lam / lam by
    dsimp only [N]; ring]

/-- Formal $\lambda \to \infty$ relaxation equilibrium relation: when $\eta = h$ and
$h(t, x, y) \neq 0$, the continuity and $\eta$-balance equations imply
$w = -h (\partial_x u + \partial_y v) + \frac{3}{2} (u \partial_x b + v \partial_y b)$. -/
theorem hyperbolic2DSGN_equilibrium_w
    (b h u v w η : ℝ × ℝ × ℝ → ℝ) (t x y : ℝ)
    (hh : DifferentiableAt ℝ h (t, x, y)) (hu : DifferentiableAt ℝ u (t, x, y))
    (hv : DifferentiableAt ℝ v (t, x, y)) (hh0 : h (t, x, y) ≠ 0) (hη_eq : η = h)
    (hcont : deriv (fun τ ↦ h (τ, x, y)) t + deriv (fun ξ ↦ h (t, ξ, y) * u (t, ξ, y)) x +
      deriv (fun ζ ↦ h (t, x, ζ) * v (t, x, ζ)) y = 0)
    (hη_bal : deriv (fun τ ↦ h (τ, x, y) * η (τ, x, y)) t +
      deriv (fun ξ ↦ h (t, ξ, y) * η (t, ξ, y) * u (t, ξ, y)) x +
      deriv (fun ζ ↦ h (t, x, ζ) * η (t, x, ζ) * v (t, x, ζ)) y +
      (3 / 2 : ℝ) * h (t, x, y) *
        (u (t, x, y) * deriv (fun ξ ↦ b (t, ξ, y)) x +
          v (t, x, y) * deriv (fun ζ ↦ b (t, x, ζ)) y) = h (t, x, y) * w (t, x, y)) :
    w (t, x, y) =
      -h (t, x, y) * (deriv (fun ξ ↦ u (t, ξ, y)) x + deriv (fun ζ ↦ v (t, x, ζ)) y) +
        (3 / 2 : ℝ) * (u (t, x, y) * deriv (fun ξ ↦ b (t, ξ, y)) x +
          v (t, x, y) * deriv (fun ζ ↦ b (t, x, ζ)) y) := by
  rw [hη_eq] at hη_bal
  have htr := transport_identity hh hu hv hh
  have hdiv := continuity_div_identity hh hu hv
  rw [hcont, zero_mul, zero_add] at htr; rw [htr] at hη_bal
  apply mul_left_cancel₀ hh0
  linear_combination -hη_bal + h (t, x, y) * (hdiv.symm.trans hcont)

end Papers.arxiv_2601_02540
