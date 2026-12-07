module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Artem Alexandrov, "Duck hunting with
   quantum mechanics", arXiv:2608.00579 (v3), https://arxiv.org/abs/2608.00579v3. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00579.Defs
public import PaperLib.Analysis.ODE.Floquet
public import PaperLib.Dynamics.Circle.TranslationQuasimorphism

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import TauCeti.Analysis.ODE.ScalarLinear
import TauCeti.LinearAlgebra.Matrix.Charpoly.FinTwo
import TauCeti.LinearAlgebra.Matrix.Trace.FinTwo

/-!
# Schrödinger Gauge Equivalence, Floquet Monodromy, and Circle Poincaré Dynamics

Formalization of the dynamical-systems-to-quantum-mechanics equivalence chain for the RSJ model
in `main.tex` (`arXiv:2608.00579v3`, Sections 1.2, 2, 3, 4.5, 5,
Appendix A, and Appendix E):

1. **Gauge equivalence**: regular planar linear system ↔ Riccati equation ↔ semiclassical
   Schrödinger equation `-ω² ψ'' + (V₀ + ω² U) ψ = 0` via `x = √|f₊| · ψ` on `f₊ ≠ 0` (covering
   both `f₊ > 0` and `f₊ < 0`), plus the inverse-square singularity `(τ - τ₀)² U(τ) → 3 / 4` at
   simple zeros of `f₊`.
2. **RSJ monodromy & Hill discriminant**: `det M = 1`, characteristic polynomial, Cayley–Hamilton
   identity, band stability (`|Δ| < 2`), gap hyperbolic splitting and growth (`2 < |Δ|`),
   periodic/antiperiodic edge solutions (`Δ = ±2`), and band-center period-doubling (`Δ = 0`).
3. **Global torus flow, Poincaré circle map & QM–classical correspondence**: global lifted flow
   `rsjTorusFlow` and unshifted flow `rsjOriginalTorusFlow`, degree-1 lift `rsjPoincareLift`,
   circle homeomorphism `rsjPoincareMap`, and rotation-number quantization (`tab:QM-classical`).
-/

public section

noncomputable section

namespace Papers.arxiv_2608_00579

open Filter Polynomial Set intervalIntegral
open scoped Matrix Matrix.Norms.Operator Real Topology

/-! ### 1. Gauge equivalence: regular linear system, Riccati, and Schrödinger -/

/-- Componentwise characterization of `Y' = rsjLinearMatrix A B ω τ *ᵥ Y τ` on `S`. -/
theorem rsjLinearODE_iff_components {A B ω τ : ℝ} {S : Set ℝ} {Y : ℝ → Fin 2 → ℝ} :
    HasDerivWithinAt Y (rsjLinearMatrix A B ω τ *ᵥ Y τ) S τ ↔
      HasDerivWithinAt (fun t ↦ Y t 0) (rsjFPlus A B τ / ω * Y τ 1) S τ ∧
        HasDerivWithinAt (fun t ↦ Y t 1) (rsjFMinus A B τ / ω * Y τ 0) S τ := by
  rw [hasDerivWithinAt_pi, Fin.forall_fin_two]
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, rsjLinearMatrix_zero_zero,
    rsjLinearMatrix_zero_one, rsjLinearMatrix_one_zero, rsjLinearMatrix_one_one,
    zero_mul, zero_add, add_zero]

/-- Conversion from the regular `2 × 2` linear ODE to the Riccati equation via `Φ = -Y₁ / Y₀`. -/
theorem rsjLinearODE_to_riccati {A B ω : ℝ} {S : Set ℝ} {Y : ℝ → Fin 2 → ℝ}
    (hY : ∀ τ ∈ S, HasDerivWithinAt Y (rsjLinearMatrix A B ω τ *ᵥ Y τ) S τ)
    (hx : ∀ τ ∈ S, Y τ 0 ≠ 0) :
    ODE.IsRiccatiSolOn (fun τ ↦ -rsjFMinus A B τ / ω) 0 (fun τ ↦ rsjFPlus A B τ / ω)
      (fun τ ↦ -Y τ 1 / Y τ 0) S := by
  rw [ODE.isRiccatiSolOn_iff]
  intro τ hτ
  have ⟨h0, h1⟩ := rsjLinearODE_iff_components.mp (hY τ hτ)
  refine (h1.fun_neg.div h0 (hx τ hτ)).congr_deriv ?_
  simp only [Pi.zero_apply, zero_mul, add_zero]
  field_simp [hx τ hτ]; ring

private lemma exists_rsjFPlus_sign_nhds {A B : ℝ} {S : Set ℝ} (hS : IsOpen S)
    (hf : ∀ τ ∈ S, rsjFPlus A B τ ≠ 0) {τ : ℝ} (hτ : τ ∈ S) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∃ S' : Set ℝ, IsOpen S' ∧ τ ∈ S' ∧ S' ⊆ S ∧
        (∀ t ∈ S', 0 < σ * rsjFPlus A B t) ∧
        (∀ t ∈ S', |rsjFPlus A B t| = σ * rsjFPlus A B t) := by
  let σ : ℝ := if 0 < rsjFPlus A B τ then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by dsimp only [σ]; split_ifs <;> simp
  have hσ_abs : |σ| = 1 := by rcases hσ with h1 | h1 <;> simp [h1]
  have hτ_pos : 0 < σ * rsjFPlus A B τ := by
    dsimp only [σ]
    split_ifs with h
    · linarith
    · have hlt : rsjFPlus A B τ < 0 := lt_of_le_of_ne (not_lt.mp h) (hf τ hτ)
      linarith
  let S' : Set ℝ := S ∩ {t | 0 < σ * rsjFPlus A B t}
  have hS' : IsOpen S' :=
    hS.inter (isOpen_lt continuous_const (continuous_const.mul (contDiff_rsjFPlus A B).continuous))
  refine ⟨σ, hσ, S', hS', ⟨hτ, hτ_pos⟩, Set.inter_subset_left, fun _ ht ↦ ht.2, ?_⟩
  intro t ht
  rw [← one_mul |rsjFPlus A B t|, ← hσ_abs, ← abs_mul, abs_of_pos ht.2]

private lemma rsjGauge_hasDerivAt_schrodinger_sign {A B ω σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hω : ω ≠ 0) {S : Set ℝ} (hS : IsOpen S) (hf : ∀ τ ∈ S, 0 < σ * rsjFPlus A B τ)
    {Y : ℝ → Fin 2 → ℝ}
    (hY : ∀ τ ∈ S, HasDerivWithinAt Y (rsjLinearMatrix A B ω τ *ᵥ Y τ) S τ)
    {τ : ℝ} (hτ : τ ∈ S) :
    let ψ : ℝ → ℝ := fun t ↦ Y t 0 / Real.sqrt (σ * rsjFPlus A B t)
    HasDerivAt ψ (σ * Real.sqrt (σ * rsjFPlus A B τ) / ω * Y τ 1 -
      (-(A / 2) * Real.sin τ / (2 * rsjFPlus A B τ)) * ψ τ) τ := by
  have ⟨h0, _⟩ := rsjLinearODE_iff_components.mp (hY τ hτ)
  have hfp := hf τ hτ
  have hfτ : rsjFPlus A B τ ≠ 0 := right_ne_zero_of_mul hfp.ne'
  have hsne : Real.sqrt (σ * rsjFPlus A B τ) ≠ 0 := (Real.sqrt_pos.mpr hfp).ne'
  refine ((h0.hasDerivAt (hS.mem_nhds hτ)).div
    (((hasDerivAt_rsjFPlus A B τ).const_mul σ).sqrt hfp.ne') hsne).congr_deriv ?_
  dsimp only
  rw [Real.sq_sqrt hfp.le]
  field_simp [hω, hfp.ne', hfτ, hsne]
  simp_rw [mul_comm (rsjFPlus A B τ) σ, Real.sq_sqrt hfp.le]
  rcases hσ with rfl | rfl <;> ring

private lemma rsjGauge_schrodinger_of_linearODE_sign {A B ω σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {S : Set ℝ} (hS : IsOpen S) (hω : ω ≠ 0) (hf : ∀ τ ∈ S, 0 < σ * rsjFPlus A B τ)
    {Y : ℝ → Fin 2 → ℝ}
    (hY : ∀ τ ∈ S, HasDerivWithinAt Y (rsjLinearMatrix A B ω τ *ᵥ Y τ) S τ) :
    let ψ : ℝ → ℝ := fun τ ↦ Y τ 0 / Real.sqrt (σ * rsjFPlus A B τ)
    ∀ τ ∈ S, DifferentiableAt ℝ ψ τ ∧ DifferentiableAt ℝ (deriv ψ) τ ∧
      -ω ^ 2 * deriv (deriv ψ) τ + rsjPotential A B ω τ * ψ τ = 0 := by
  intro ψ τ hτ
  have hψd (t : ℝ) (ht : t ∈ S) := rsjGauge_hasDerivAt_schrodinger_sign hσ hω hS hf hY ht
  refine ⟨(hψd τ hτ).differentiableAt, ?_⟩
  let f' : ℝ → ℝ := fun t ↦ -(A / 2) * Real.sin t
  let g : ℝ → ℝ := fun t ↦
    σ * Real.sqrt (σ * rsjFPlus A B t) / ω * Y t 1 - (f' t / (2 * rsjFPlus A B t)) * ψ t
  have heq : deriv ψ =ᶠ[𝓝 τ] g :=
    Filter.eventuallyEq_of_mem (hS.mem_nhds hτ) fun t ht ↦ (hψd t ht).deriv
  have hfp := hf τ hτ
  have hfτ : rsjFPlus A B τ ≠ 0 := right_ne_zero_of_mul hfp.ne'
  have hsne : Real.sqrt (σ * rsjFPlus A B τ) ≠ 0 := (Real.sqrt_pos.mpr hfp).ne'
  have ⟨_, h1⟩ := rsjLinearODE_iff_components.mp (hY τ hτ)
  have ht1 := (((((hasDerivAt_rsjFPlus A B τ).const_mul σ).sqrt hfp.ne').const_mul
    σ).div_const ω).mul (h1.hasDerivAt (hS.mem_nhds hτ))
  have hq := ((Real.hasDerivAt_sin τ).const_mul (-(A / 2))).div
    ((hasDerivAt_rsjFPlus A B τ).const_mul 2) (mul_ne_zero two_ne_zero hfτ)
  have ht2 := hq.mul (hψd τ hτ)
  have hg : HasDerivAt g ((rsjPotential A B ω τ / ω ^ 2) * ψ τ) τ := by
    refine (ht1.sub ht2).congr_deriv ?_
    rw [rsjPotential_apply, rsjPotentialZero_def, rsjGaugePotential_def]
    dsimp only [ψ, Pi.div_apply]; rw [deriv_rsjFPlus, deriv_deriv_rsjFPlus]
    field_simp [hω, hfτ, hsne]; rw [Real.sq_sqrt hfp.le]
    rcases hσ with rfl | rfl <;> ring
  have hd2 := hg.congr_of_eventuallyEq heq
  refine ⟨hd2.differentiableAt, ?_⟩
  rw [hd2.deriv]; field_simp [hω]; ring

/-- Gauge equivalence (forward): `ψ = Y₀ / √|f₊|` solves `-ω² ψ'' + V ψ = 0` on open `S`
where `f₊ ≠ 0`. -/
theorem rsjGauge_schrodinger_of_linearODE {A B ω : ℝ} {S : Set ℝ} {Y : ℝ → Fin 2 → ℝ}
    (hS : IsOpen S) (hω : ω ≠ 0) (hf : ∀ τ ∈ S, rsjFPlus A B τ ≠ 0)
    (hY : ∀ τ ∈ S, HasDerivWithinAt Y (rsjLinearMatrix A B ω τ *ᵥ Y τ) S τ) :
    let ψ : ℝ → ℝ := fun τ ↦ Y τ 0 / Real.sqrt |rsjFPlus A B τ|
    ∀ τ ∈ S, DifferentiableAt ℝ ψ τ ∧ DifferentiableAt ℝ (deriv ψ) τ ∧
      -ω ^ 2 * deriv (deriv ψ) τ + rsjPotential A B ω τ * ψ τ = 0 := by
  intro ψ τ hτ
  obtain ⟨σ, hσ, S', hS', hτ', hsub, hpos, habs⟩ := exists_rsjFPlus_sign_nhds hS hf hτ
  have hY' : ∀ t ∈ S', HasDerivWithinAt Y (rsjLinearMatrix A B ω t *ᵥ Y t) S' t :=
    fun t ht ↦ (hY t (hsub ht)).mono hsub
  have hmain := rsjGauge_schrodinger_of_linearODE_sign hσ hS' hω hpos hY' τ hτ'
  dsimp only at hmain
  let ψσ : ℝ → ℝ := fun t ↦ Y t 0 / Real.sqrt (σ * rsjFPlus A B t)
  have heq : ψ =ᶠ[𝓝 τ] ψσ := Filter.eventuallyEq_of_mem (hS'.mem_nhds hτ') fun t ht ↦ by
    dsimp only [ψ, ψσ]; rw [habs t ht]
  have hψτ : ψ τ = ψσ τ := by dsimp only [ψ, ψσ]; rw [habs τ hτ']
  refine ⟨heq.differentiableAt_iff.mpr hmain.1,
    heq.deriv.differentiableAt_iff.mpr hmain.2.1, ?_⟩
  rw [heq.deriv.deriv_eq, hψτ]
  exact hmain.2.2

private lemma rsjGauge_linearODE_of_schrodinger_sign {A B ω σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    {S : Set ℝ} (hS : IsOpen S) (hω : ω ≠ 0) (hf : ∀ τ ∈ S, 0 < σ * rsjFPlus A B τ)
    {ψ : ℝ → ℝ} (hψ₁ : ∀ τ ∈ S, DifferentiableAt ℝ ψ τ)
    (hψ₂ : ∀ τ ∈ S, DifferentiableAt ℝ (deriv ψ) τ)
    (hode : ∀ τ ∈ S, -ω ^ 2 * deriv (deriv ψ) τ + rsjPotential A B ω τ * ψ τ = 0) :
    let x : ℝ → ℝ := fun τ ↦ Real.sqrt (σ * rsjFPlus A B τ) * ψ τ
    let y : ℝ → ℝ := fun τ ↦ (ω / rsjFPlus A B τ) * deriv x τ
    let Y : ℝ → Fin 2 → ℝ := fun τ ↦ ![x τ, y τ]
    ∀ τ ∈ S, HasDerivWithinAt Y (rsjLinearMatrix A B ω τ *ᵥ Y τ) S τ := by
  intro x y Y τ hτ
  rw [rsjLinearODE_iff_components]
  let f' : ℝ → ℝ := fun t ↦ -(A / 2) * Real.sin t
  have hxd (t : ℝ) (ht : t ∈ S) :
      HasDerivAt x ((σ * f' t / (2 * Real.sqrt (σ * rsjFPlus A B t))) * ψ t +
        Real.sqrt (σ * rsjFPlus A B t) * deriv ψ t) t :=
    (((hasDerivAt_rsjFPlus A B t).const_mul σ).sqrt (hf t ht).ne').mul (hψ₁ t ht).hasDerivAt
  have hfp := hf τ hτ
  have hfτ : rsjFPlus A B τ ≠ 0 := right_ne_zero_of_mul hfp.ne'
  have hsne : Real.sqrt (σ * rsjFPlus A B τ) ≠ 0 := (Real.sqrt_pos.mpr hfp).ne'
  refine ⟨((hxd τ hτ).hasDerivWithinAt (s := S)).congr_deriv ?_, ?_⟩
  · dsimp only [Y, y]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [(hxd τ hτ).deriv]
    field_simp [hω, hfτ]
  · let u : ℝ → ℝ := fun t ↦ Real.sqrt (σ * rsjFPlus A B t)
    let ye : ℝ → ℝ :=
      fun t ↦ (ω / rsjFPlus A B t) * (σ * f' t / (2 * u t) * ψ t + u t * deriv ψ t)
    have heq : y =ᶠ[𝓝 τ] ye := Filter.eventuallyEq_of_mem (hS.mem_nhds hτ) fun t ht ↦ by
      dsimp only [y, ye, u]; rw [(hxd t ht).deriv]
    have hu := ((hasDerivAt_rsjFPlus A B τ).const_mul σ).sqrt hfp.ne'
    have hu' :=
      (((Real.hasDerivAt_sin τ).const_mul (-(A / 2))).const_mul σ).div (hu.const_mul 2)
        (mul_ne_zero two_ne_zero hsne)
    have hψ'' : HasDerivAt (deriv ψ) ((rsjPotential A B ω τ / ω ^ 2) * ψ τ) τ :=
      (hψ₂ τ hτ).hasDerivAt.congr_deriv (by have h0 := hode τ hτ; field_simp [hω]; linarith)
    have hc := ((hasDerivAt_const τ ω).div (hasDerivAt_rsjFPlus A B τ) hfτ).congr_deriv
      (by ring : _ = -(ω * f' τ) / rsjFPlus A B τ ^ 2)
    have hye : HasDerivAt ye (rsjFMinus A B τ / ω * x τ) τ := by
      refine (hc.mul ((hu'.mul (hψ₁ τ hτ).hasDerivAt).add (hu.mul hψ''))).congr_deriv ?_
      rw [rsjPotential_apply, rsjPotentialZero_def, rsjGaugePotential_def]
      simp only [Pi.add_apply, Pi.mul_apply, Pi.div_apply]
      dsimp only [x, u, f']; rw [deriv_rsjFPlus, deriv_deriv_rsjFPlus]
      have hsne' : Real.sqrt (rsjFPlus A B τ * σ) ≠ 0 := by rw [mul_comm]; exact hsne
      have hsq : Real.sqrt (σ * rsjFPlus A B τ) ^ 2 = σ * rsjFPlus A B τ := Real.sq_sqrt hfp.le
      have hsq4 : Real.sqrt (σ * rsjFPlus A B τ) ^ 4 = rsjFPlus A B τ ^ 2 := by
        rw [show (4 : ℕ) = 2 + 2 from rfl, pow_add, hsq]
        rcases hσ with rfl | rfl <;> ring
      field_simp [hω, hfτ, hsne']
      simp_rw [mul_comm (rsjFPlus A B τ) σ, hsq4, hsq]
      rcases hσ with rfl | rfl <;> ring
    exact (hye.congr_of_eventuallyEq heq).hasDerivWithinAt

/-- Gauge equivalence (converse): a solution `ψ` of `-ω² ψ'' + V ψ = 0` on open `S` (`f₊ ≠ 0`)
lifts via `x = √|f₊| · ψ` and `y = (ω / f₊) x'` to a solution of `Y' = rsjLinearMatrix *ᵥ Y`. -/
theorem rsjGauge_linearODE_of_schrodinger {A B ω : ℝ} {S : Set ℝ} {ψ : ℝ → ℝ}
    (hS : IsOpen S) (hω : ω ≠ 0) (hf : ∀ τ ∈ S, rsjFPlus A B τ ≠ 0)
    (hψ₁ : ∀ τ ∈ S, DifferentiableAt ℝ ψ τ) (hψ₂ : ∀ τ ∈ S, DifferentiableAt ℝ (deriv ψ) τ)
    (hode : ∀ τ ∈ S, -ω ^ 2 * deriv (deriv ψ) τ + rsjPotential A B ω τ * ψ τ = 0) :
    let x : ℝ → ℝ := fun τ ↦ Real.sqrt |rsjFPlus A B τ| * ψ τ
    let y : ℝ → ℝ := fun τ ↦ (ω / rsjFPlus A B τ) * deriv x τ
    let Y : ℝ → Fin 2 → ℝ := fun τ ↦ ![x τ, y τ]
    ∀ τ ∈ S, HasDerivWithinAt Y (rsjLinearMatrix A B ω τ *ᵥ Y τ) S τ := by
  intro x y Y τ hτ
  obtain ⟨σ, hσ, S', hS', hτ', hsub, hpos, habs⟩ := exists_rsjFPlus_sign_nhds hS hf hτ
  have hmain := rsjGauge_linearODE_of_schrodinger_sign hσ hS' hω hpos
    (fun t ht ↦ hψ₁ t (hsub ht)) (fun t ht ↦ hψ₂ t (hsub ht))
    (fun t ht ↦ hode t (hsub ht)) τ hτ'
  dsimp only at hmain
  let xσ : ℝ → ℝ := fun t ↦ Real.sqrt (σ * rsjFPlus A B t) * ψ t
  let yσ : ℝ → ℝ := fun t ↦ (ω / rsjFPlus A B t) * deriv xσ t
  let Yσ : ℝ → Fin 2 → ℝ := fun t ↦ ![xσ t, yσ t]
  have hx_eq (t : ℝ) (ht : t ∈ S') : x t = xσ t := by
    dsimp only [x, xσ]; rw [habs t ht]
  have hdx_eq (t : ℝ) (ht : t ∈ S') : deriv x t = deriv xσ t :=
    (Filter.eventuallyEq_of_mem (hS'.mem_nhds ht) hx_eq).deriv_eq
  have hY_eq : Y =ᶠ[𝓝 τ] Yσ := Filter.eventuallyEq_of_mem (hS'.mem_nhds hτ') fun t ht ↦ by
    dsimp only [Y, Yσ, y, yσ]; rw [hx_eq t ht, hdx_eq t ht]
  have hYτ : Yσ τ = Y τ := by
    dsimp only [Y, Yσ, y, yσ]; rw [hx_eq τ hτ', hdx_eq τ hτ']
  have hda : HasDerivAt Y (rsjLinearMatrix A B ω τ *ᵥ Y τ) τ := by
    rw [← hYτ]
    exact (hmain.hasDerivAt (hS'.mem_nhds hτ')).congr_of_eventuallyEq hY_eq
  exact hda.hasDerivWithinAt

/-- Inverse-square singularity `(τ - τ₀)² U(τ) → 3 / 4` at a simple zero `τ₀` of `f₊`. -/
theorem rsjGaugePotential_singularity_limit {A B τ₀ : ℝ} (hf₀ : rsjFPlus A B τ₀ = 0)
    (hsin : A * Real.sin τ₀ ≠ 0) :
    Tendsto (fun τ ↦ (τ - τ₀) ^ 2 * rsjGaugePotential A B τ) (𝓝[≠] τ₀) (𝓝 (3 / 4)) := by
  have ⟨hA, hs0⟩ := mul_ne_zero_iff.mp hsin
  have hd : Tendsto (fun τ ↦ rsjFPlus A B τ / (τ - τ₀)) (𝓝[≠] τ₀)
      (𝓝 (-(A / 2) * Real.sin τ₀)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_rsjFPlus A B τ₀)).congr fun τ ↦ by
      rw [slope_def_field, hf₀, sub_zero, div_eq_inv_mul]
  have hinv : Tendsto (fun τ ↦ (τ - τ₀) / rsjFPlus A B τ) (𝓝[≠] τ₀)
      (𝓝 ((-2 : ℝ) / (A * Real.sin τ₀))) := by
    have hi := hd.inv₀ (fun h ↦ hsin (by linarith))
    rw [show (-(A / 2) * Real.sin τ₀)⁻¹ = (-2 : ℝ) / (A * Real.sin τ₀) by
      field_simp [hA, hs0]] at hi
    exact hi.congr (fun τ ↦ inv_div _ _)
  have hsin_t : Tendsto (fun τ ↦ A * Real.sin τ) (𝓝[≠] τ₀) (𝓝 (A * Real.sin τ₀)) :=
    (continuous_const.mul Real.continuous_sin).continuousWithinAt
  have hcos_t : Tendsto (fun τ ↦ (τ - τ₀) * (A * Real.cos τ / 4)) (𝓝[≠] τ₀) (𝓝 0) := by
    have hc : Continuous (fun τ ↦ (τ - τ₀) * (A * Real.cos τ / 4)) := by fun_prop
    simpa using (hc.tendsto τ₀).mono_left nhdsWithin_le_nhds
  have hlim1 := (((tendsto_const_nhds (x := (3 / 16 : ℝ))).mul
    (hsin_t.pow 2)).mul (hinv.pow 2)).add (hcos_t.mul hinv)
  rw [show (3 / 16 : ℝ) * (A * Real.sin τ₀) ^ 2 * ((-2 : ℝ) / (A * Real.sin τ₀)) ^ 2 +
      0 * ((-2 : ℝ) / (A * Real.sin τ₀)) = 3 / 4 by field_simp [hA, hs0]; ring] at hlim1
  exact hlim1.congr fun τ ↦ by rw [rsjGaugePotential_eq_trig]; simp only [div_pow, mul_add]; ring

/-! ### 2. RSJ monodromy matrix and Hill discriminant -/

private lemma rsjLinearMatrix_integral_trace (A B ω : ℝ) :
    ∫ s in (0 : ℝ)..(2 * π), (rsjLinearMatrix A B ω s).trace = 0 := by simp

/-- Fundamental monodromy matrix `M = Ψ(2π)` of the `2π`-periodic RSJ linear system. -/
def rsjMonodromy (A B ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  TauCeti.dysonSeriesLeft (rsjLinearMatrix A B ω) (2 * π)

theorem rsjMonodromy_def : rsjMonodromy =
    fun A B ω ↦ TauCeti.dysonSeriesLeft (rsjLinearMatrix A B ω) (2 * π) := by
  unfold rsjMonodromy; rfl

theorem rsjMonodromy_apply (A B ω : ℝ) :
    rsjMonodromy A B ω = TauCeti.dysonSeriesLeft (rsjLinearMatrix A B ω) (2 * π) := by
  unfold rsjMonodromy; rfl

/-- Hill discriminant `Δ = tr M` of the RSJ monodromy matrix over period `2π`. -/
def rsjHillDiscriminant (A B ω : ℝ) : ℝ :=
  TauCeti.hillDiscriminant (rsjLinearMatrix A B ω) (2 * π)

theorem rsjHillDiscriminant_def : rsjHillDiscriminant =
    fun A B ω ↦ TauCeti.hillDiscriminant (rsjLinearMatrix A B ω) (2 * π) := by
  unfold rsjHillDiscriminant; rfl

theorem rsjHillDiscriminant_apply (A B ω : ℝ) :
    rsjHillDiscriminant A B ω = TauCeti.hillDiscriminant (rsjLinearMatrix A B ω) (2 * π) := by
  unfold rsjHillDiscriminant; rfl

/-- Relation `rsjHillDiscriminant = (rsjMonodromy).trace`. -/
theorem rsjHillDiscriminant_eq_trace (A B ω : ℝ) :
    rsjHillDiscriminant A B ω = (rsjMonodromy A B ω).trace := by
  rw [rsjHillDiscriminant_apply, rsjMonodromy_apply, TauCeti.hillDiscriminant_def]

/-- Paper discriminant `D = (tr M) / 2 = rsjHillDiscriminant / 2` from Appendix E. -/
def rsjPaperDiscriminant (A B ω : ℝ) : ℝ := rsjHillDiscriminant A B ω / 2

theorem rsjPaperDiscriminant_def :
    rsjPaperDiscriminant = fun A B ω ↦ rsjHillDiscriminant A B ω / 2 := by
  unfold rsjPaperDiscriminant; rfl

/-- Evaluation of `rsjPaperDiscriminant` in terms of the monodromy trace. -/
theorem rsjPaperDiscriminant_eq (A B ω : ℝ) :
    rsjPaperDiscriminant A B ω = (rsjMonodromy A B ω).trace / 2 := by
  rw [rsjPaperDiscriminant_def]; dsimp only; rw [rsjHillDiscriminant_eq_trace]

/-- Unimodularity of the RSJ monodromy matrix: `det M = 1`. -/
theorem rsjMonodromy_det (A B ω : ℝ) : (rsjMonodromy A B ω).det = 1 := by
  rw [rsjMonodromy_apply]
  exact TauCeti.det_dysonSeriesLeft_eq_one_of_integral_trace_eq_zero
    (continuous_rsjLinearMatrix A B ω) (rsjLinearMatrix_integral_trace A B ω)

/-- Characteristic polynomial `X² - Δ X + 1` of the RSJ monodromy matrix. -/
theorem rsjMonodromy_charpoly (A B ω : ℝ) :
    (rsjMonodromy A B ω).charpoly = X ^ 2 - C (rsjHillDiscriminant A B ω) * X + 1 := by
  rw [rsjMonodromy_apply, rsjHillDiscriminant_apply]
  exact TauCeti.charpoly_dysonSeriesLeft_eq_of_integral_trace_eq_zero
    (continuous_rsjLinearMatrix A B ω) (rsjLinearMatrix_integral_trace A B ω)

/-- Cayley–Hamilton identity `M² - Δ M + I = 0` for the RSJ monodromy matrix. -/
theorem rsjMonodromy_sq_sub (A B ω : ℝ) :
    rsjMonodromy A B ω ^ 2 - rsjHillDiscriminant A B ω • rsjMonodromy A B ω + 1 = 0 := by
  rw [rsjMonodromy_apply, rsjHillDiscriminant_apply]
  exact TauCeti.sq_dysonSeriesLeft_sub_hillDiscriminant_smul_add_one
    (continuous_rsjLinearMatrix A B ω) (rsjLinearMatrix_integral_trace A B ω)

/-- Band stability (`|Δ| < 2`, i.e., `|D| < 1`): every global solution of the RSJ linear system
satisfies `‖Y τ‖ ≤ C * ‖Y 0‖`. -/
theorem rsjBand_bounded {A B ω : ℝ} (hΔ : |rsjHillDiscriminant A B ω| < 2) :
    ∃ C > 0, ∀ Y : ℝ → Fin 2 → ℝ, (∀ τ, HasDerivAt Y (rsjLinearMatrix A B ω τ *ᵥ Y τ) τ) →
      ∀ τ : ℝ, ‖Y τ‖ ≤ C * ‖Y 0‖ := by
  rw [rsjHillDiscriminant_apply] at hΔ
  exact TauCeti.exists_pos_forall_norm_le_of_abs_hillDiscriminant_lt_two
    (continuous_rsjLinearMatrix A B ω) Real.two_pi_pos (rsjLinearMatrix_periodic A B ω)
    (rsjLinearMatrix_integral_trace A B ω) hΔ

/-- Gap instability (`2 < |Δ|`, i.e., `1 < |D|`): `rsjMonodromy` has two distinct reciprocal real
eigenvalues with `|μ| > 1` and `|μ'| < 1`, and the linear ODE admits an exponentially growing
global solution. -/
theorem rsjGap_eigenvalues_and_exp_growth {A B ω : ℝ} (hΔ : 2 < |rsjHillDiscriminant A B ω|) :
    let Δ := rsjHillDiscriminant A B ω
    let μplus := (Δ + Real.sqrt (Δ ^ 2 - 4)) / 2
    let μminus := (Δ - Real.sqrt (Δ ^ 2 - 4)) / 2
    (μplus ≠ μminus ∧ μplus * μminus = 1 ∧
      (∃ v : Fin 2 → ℝ, v ≠ 0 ∧ rsjMonodromy A B ω *ᵥ v = μplus • v) ∧
      (∃ w : Fin 2 → ℝ, w ≠ 0 ∧ rsjMonodromy A B ω *ᵥ w = μminus • w) ∧
      (2 < Δ → 1 < |μplus| ∧ |μminus| < 1) ∧
      (Δ < -2 → 1 < |μminus| ∧ |μplus| < 1)) ∧
    ∃ Y : ℝ → Fin 2 → ℝ, (∀ τ, HasDerivAt Y (rsjLinearMatrix A B ω τ *ᵥ Y τ) τ) ∧
      (∃ lam > 0, ∃ c > 0,
        ∀ k : ℕ, c * Real.exp (lam * (k * (2 * π))) ≤ ‖Y (k * (2 * π))‖) ∧
      ∀ K : ℝ, ∃ τ ≥ 0, K < ‖Y τ‖ := by
  intro Δ μplus μminus
  have hΔ' : 2 < |TauCeti.hillDiscriminant (rsjLinearMatrix A B ω) (2 * π)| := by
    rwa [← rsjHillDiscriminant_apply]
  have heig := TauCeti.exists_eigenvalues_of_two_lt_abs_hillDiscriminant
    (continuous_rsjLinearMatrix A B ω) (rsjLinearMatrix_integral_trace A B ω) hΔ'
  have hexp := TauCeti.exists_exp_growth_of_two_lt_abs_hillDiscriminant
    (continuous_rsjLinearMatrix A B ω) Real.two_pi_pos (rsjLinearMatrix_periodic A B ω)
    (rsjLinearMatrix_integral_trace A B ω) hΔ'
  have hsq : 4 ≤ Δ ^ 2 := by
    have h2 : (2 : ℝ) ^ 2 ≤ |Δ| ^ 2 := sq_le_sq.2 (by simpa using hΔ.le)
    rw [sq_abs] at h2; linarith
  have hprod : μplus * μminus = 1 := by
    dsimp [μplus, μminus]; nlinarith [Real.sq_sqrt (sub_nonneg.mpr hsq)]
  dsimp only [Δ, μplus, μminus]; rw [rsjMonodromy_apply, rsjHillDiscriminant_apply]
  exact ⟨⟨heig.1, hprod, heig.2.1, heig.2.2.1, heig.2.2.2.1, heig.2.2.2.2⟩, hexp⟩

/-- Band-gap edge characterizations: `Δ = 2` iff `2π`-periodic and `Δ = -2` iff
`2π`-antiperiodic. -/
theorem rsjEdge_periodic_or_antiperiodic (A B ω : ℝ) :
    (rsjHillDiscriminant A B ω = 2 ↔ ∃ Y : ℝ → Fin 2 → ℝ, Y ≠ 0 ∧
      (∀ τ, HasDerivAt Y (rsjLinearMatrix A B ω τ *ᵥ Y τ) τ) ∧ Function.Periodic Y (2 * π)) ∧
    (rsjHillDiscriminant A B ω = -2 ↔ ∃ Y : ℝ → Fin 2 → ℝ, Y ≠ 0 ∧
      (∀ τ, HasDerivAt Y (rsjLinearMatrix A B ω τ *ᵥ Y τ) τ) ∧
        ∀ τ, Y (τ + 2 * π) = -Y τ) := by
  rw [rsjHillDiscriminant_apply]
  exact ⟨TauCeti.hillDiscriminant_eq_two_iff (continuous_rsjLinearMatrix A B ω)
      (rsjLinearMatrix_periodic A B ω) (rsjLinearMatrix_integral_trace A B ω),
    TauCeti.hillDiscriminant_eq_neg_two_iff (continuous_rsjLinearMatrix A B ω)
      (rsjLinearMatrix_periodic A B ω) (rsjLinearMatrix_integral_trace A B ω)⟩

/-- Band center (`Δ = 0`, duck that never jumps): `M² = -1` and `Y(τ + 4π) = -Y(τ)`. -/
theorem rsjCenter_sq_eq_neg_one {A B ω : ℝ} (hΔ : rsjHillDiscriminant A B ω = 0) :
    rsjMonodromy A B ω ^ 2 = -1 ∧
      ∀ Y : ℝ → Fin 2 → ℝ, (∀ τ, HasDerivAt Y (rsjLinearMatrix A B ω τ *ᵥ Y τ) τ) →
        ∀ τ : ℝ, Y (τ + 4 * π) = -Y τ := by
  have hsq : rsjMonodromy A B ω ^ 2 = -1 := by
    have h := rsjMonodromy_sq_sub A B ω
    rwa [hΔ, zero_smul, sub_zero, add_eq_zero_iff_eq_neg] at h
  refine ⟨hsq, fun Y hY τ ↦ ?_⟩
  have hcont := continuous_rsjLinearMatrix A B ω
  have hper := rsjLinearMatrix_periodic A B ω
  have h1 := TauCeti.eq_dysonSeriesLeft_mulVec hcont hY ((τ + 2 * π) + 2 * π)
  have h2 := TauCeti.eq_dysonSeriesLeft_mulVec hcont hY τ
  rw [TauCeti.dysonSeriesLeft_add_of_periodic hcont hper,
    TauCeti.dysonSeriesLeft_add_of_periodic hcont hper, Matrix.mul_assoc, ← sq,
    ← rsjMonodromy_apply, hsq, mul_neg, mul_one, Matrix.neg_mulVec, ← h2] at h1
  rwa [show τ + 2 * π + 2 * π = τ + 4 * π by ring] at h1

/-! ### 3. Global shifted torus flow and Poincaré circle map -/

private lemma polar_unit_ne_zero (θ : ℝ) : (![Real.cos θ, -Real.sin θ] : Fin 2 → ℝ) ≠ 0 := by
  intro h0
  have h1 := Real.cos_sq_add_sin_sq θ
  have hc := congrFun h0 0; have hs := congrFun h0 1
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply, neg_eq_zero] at hc hs
  rw [hc, hs] at h1; norm_num at h1

/-- Fundamental trajectory `Y(τ) = Ψ(τ) *ᵥ ![cos(φ₀/2), -sin(φ₀/2)]` of the RSJ linear system. -/
def rsjTorusVec (A B ω τ φ₀ : ℝ) : Fin 2 → ℝ :=
  TauCeti.dysonSeriesLeft (rsjLinearMatrix A B ω) τ *ᵥ
    ![Real.cos (φ₀ / 2), -Real.sin (φ₀ / 2)]

theorem rsjTorusVec_def : rsjTorusVec = fun A B ω τ φ₀ ↦
    TauCeti.dysonSeriesLeft (rsjLinearMatrix A B ω) τ *ᵥ
      ![Real.cos (φ₀ / 2), -Real.sin (φ₀ / 2)] := by
  unfold rsjTorusVec; rfl

theorem rsjTorusVec_apply (A B ω τ φ₀ : ℝ) : rsjTorusVec A B ω τ φ₀ =
    TauCeti.dysonSeriesLeft (rsjLinearMatrix A B ω) τ *ᵥ
      ![Real.cos (φ₀ / 2), -Real.sin (φ₀ / 2)] := by
  unfold rsjTorusVec; rfl

@[simp] theorem rsjTorusVec_zero (A B ω φ₀ : ℝ) :
    rsjTorusVec A B ω 0 φ₀ = ![Real.cos (φ₀ / 2), -Real.sin (φ₀ / 2)] := by
  simp [rsjTorusVec_apply]

private lemma rsjTorusVec_normSq_pos (A B ω τ φ₀ : ℝ) :
    0 < rsjTorusVec A B ω τ φ₀ 0 ^ 2 + rsjTorusVec A B ω τ φ₀ 1 ^ 2 := by
  have hne : rsjTorusVec A B ω τ φ₀ ≠ 0 := fun h0 ↦ polar_unit_ne_zero (φ₀ / 2) <| by
    have hinv := congrArg (TauCeti.dysonSeries (-rsjLinearMatrix A B ω) τ *ᵥ ·) h0
    simpa [rsjTorusVec_apply, Matrix.mulVec_mulVec,
      TauCeti.dysonSeries_neg_mul_dysonSeriesLeft (continuous_rsjLinearMatrix A B ω) τ] using hinv
  by_contra! hle
  apply hne
  ext i
  fin_cases i
  · exact sq_eq_zero_iff.mp (by dsimp; nlinarith [sq_nonneg (rsjTorusVec A B ω τ φ₀ 1)])
  · exact sq_eq_zero_iff.mp (by dsimp; nlinarith [sq_nonneg (rsjTorusVec A B ω τ φ₀ 0)])

private def rsjTorusRate (A B ω s φ₀ : ℝ) : ℝ :=
  (rsjFPlus A B s * rsjTorusVec A B ω s φ₀ 1 ^ 2 -
    rsjFMinus A B s * rsjTorusVec A B ω s φ₀ 0 ^ 2) /
    (ω * (rsjTorusVec A B ω s φ₀ 0 ^ 2 + rsjTorusVec A B ω s φ₀ 1 ^ 2))

private lemma continuous_rsjTorusVec (A B ω : ℝ) :
    Continuous (fun q : ℝ × ℝ ↦ rsjTorusVec A B ω q.2 q.1) := by
  rw [show (fun q : ℝ × ℝ ↦ rsjTorusVec A B ω q.2 q.1) = fun q ↦
    TauCeti.dysonSeriesLeft (rsjLinearMatrix A B ω) q.2 *ᵥ
      ![Real.cos (q.1 / 2), -Real.sin (q.1 / 2)] from funext fun q ↦ rsjTorusVec_apply _ _ _ _ _]
  refine ((TauCeti.continuous_dysonSeriesLeft
    (continuous_rsjLinearMatrix A B ω)).comp continuous_snd).matrix_mulVec ?_
  exact continuous_pi fun i ↦ by fin_cases i <;> fun_prop

private lemma continuous_rsjTorusRate (A B ω : ℝ) :
    Continuous (Function.uncurry fun φ₀ s : ℝ ↦ rsjTorusRate A B ω s φ₀) := by
  by_cases hω : ω = 0
  · subst hω
    exact (continuous_const (y := (0 : ℝ))).congr fun q ↦ by
      simp [Function.uncurry, rsjTorusRate]
  have hv := continuous_rsjTorusVec A B ω
  refine Continuous.div ?_ ?_ (fun q ↦
      mul_ne_zero hω (rsjTorusVec_normSq_pos A B ω q.2 q.1).ne')
  · exact (((contDiff_rsjFPlus A B).continuous.comp continuous_snd).mul
        (((continuous_apply 1).comp hv).pow 2)).sub
      (((contDiff_rsjFMinus A B).continuous.comp continuous_snd).mul
        (((continuous_apply 0).comp hv).pow 2))
  · exact continuous_const.mul
      ((((continuous_apply 0).comp hv).pow 2).add (((continuous_apply 1).comp hv).pow 2))

/-- Global lifted flow `τ ↦ φ(τ)` of the shifted torus ODE `ω φ' = -cos φ + B + A cos τ` with
initial condition `φ(0) = φ₀`. -/
def rsjTorusFlow (A B ω τ φ₀ : ℝ) : ℝ :=
  φ₀ + 2 * ∫ s in (0 : ℝ)..τ,
    (rsjFPlus A B s * rsjTorusVec A B ω s φ₀ 1 ^ 2 -
      rsjFMinus A B s * rsjTorusVec A B ω s φ₀ 0 ^ 2) /
      (ω * (rsjTorusVec A B ω s φ₀ 0 ^ 2 + rsjTorusVec A B ω s φ₀ 1 ^ 2))

theorem rsjTorusFlow_def : rsjTorusFlow = fun A B ω τ φ₀ ↦
    φ₀ + 2 * ∫ s in (0 : ℝ)..τ,
      (rsjFPlus A B s * rsjTorusVec A B ω s φ₀ 1 ^ 2 -
        rsjFMinus A B s * rsjTorusVec A B ω s φ₀ 0 ^ 2) /
        (ω * (rsjTorusVec A B ω s φ₀ 0 ^ 2 + rsjTorusVec A B ω s φ₀ 1 ^ 2)) := by
  unfold rsjTorusFlow; rfl

theorem rsjTorusFlow_apply (A B ω τ φ₀ : ℝ) :
    rsjTorusFlow A B ω τ φ₀ = φ₀ + 2 * ∫ s in (0 : ℝ)..τ,
      (rsjFPlus A B s * rsjTorusVec A B ω s φ₀ 1 ^ 2 -
        rsjFMinus A B s * rsjTorusVec A B ω s φ₀ 0 ^ 2) /
        (ω * (rsjTorusVec A B ω s φ₀ 0 ^ 2 + rsjTorusVec A B ω s φ₀ 1 ^ 2)) := by
  unfold rsjTorusFlow; rfl

@[simp] theorem rsjTorusFlow_zero (A B ω φ₀ : ℝ) : rsjTorusFlow A B ω 0 φ₀ = φ₀ := by
  simp [rsjTorusFlow_apply]

private lemma hasDerivAt_rsjTorusVec (A B ω φ₀ τ : ℝ) :
    HasDerivAt (fun t ↦ rsjTorusVec A B ω t φ₀)
      (rsjLinearMatrix A B ω τ *ᵥ rsjTorusVec A B ω τ φ₀) τ := by
  simpa only [rsjTorusVec_apply] using TauCeti.hasDerivAt_dysonSeriesLeft_mulVec
    (continuous_rsjLinearMatrix A B ω) ![Real.cos (φ₀ / 2), -Real.sin (φ₀ / 2)] τ

private lemma hasDerivAt_rsjTorusFlow_raw {A B ω : ℝ} (φ₀ τ : ℝ) :
    HasDerivAt (fun t ↦ rsjTorusFlow A B ω t φ₀) (2 * rsjTorusRate A B ω τ φ₀) τ := by
  have hint : Continuous (fun s ↦ rsjTorusRate A B ω s φ₀) :=
    (continuous_rsjTorusRate A B ω).comp (continuous_const.prodMk continuous_id)
  rw [show (fun t ↦ rsjTorusFlow A B ω t φ₀) = fun t ↦ φ₀ + 2 * ∫ s in (0 : ℝ)..t,
    rsjTorusRate A B ω s φ₀ from funext fun t ↦ rsjTorusFlow_apply A B ω t φ₀]
  exact (((hint.integral_hasStrictDerivAt 0 τ).hasDerivAt.const_mul 2).const_add φ₀).congr_deriv
    (by ring)

/-- Exact polar representation linking `rsjTorusVec` to `rsjTorusFlow`:
`Y₀ = r cos(φ/2)` and `Y₁ = -r sin(φ/2)` with `r = √(Y₀² + Y₁²) > 0`. -/
theorem rsjTorusVec_eq_polar {A B ω : ℝ} (hω : ω ≠ 0) (τ φ₀ : ℝ) :
    0 < Real.sqrt (rsjTorusVec A B ω τ φ₀ 0 ^ 2 + rsjTorusVec A B ω τ φ₀ 1 ^ 2) ∧
      rsjTorusVec A B ω τ φ₀ 0 =
        Real.sqrt (rsjTorusVec A B ω τ φ₀ 0 ^ 2 + rsjTorusVec A B ω τ φ₀ 1 ^ 2) *
          Real.cos (rsjTorusFlow A B ω τ φ₀ / 2) ∧
      rsjTorusVec A B ω τ φ₀ 1 =
        -Real.sqrt (rsjTorusVec A B ω τ φ₀ 0 ^ 2 + rsjTorusVec A B ω τ φ₀ 1 ^ 2) *
          Real.sin (rsjTorusFlow A B ω τ φ₀ / 2) := by
  let Y : ℝ → Fin 2 → ℝ := fun t ↦ rsjTorusVec A B ω t φ₀
  let θ : ℝ → ℝ := fun t ↦ rsjTorusFlow A B ω t φ₀ / 2
  let z₁ : ℝ → ℝ := fun t ↦ Y t 0 * Real.sin (θ t) + Y t 1 * Real.cos (θ t)
  let z₂ : ℝ → ℝ := fun t ↦ Y t 0 * Real.cos (θ t) - Y t 1 * Real.sin (θ t)
  let c : ℝ → ℝ := fun t ↦ Y t 0 * Y t 1 / (ω * (Y t 0 ^ 2 + Y t 1 ^ 2))
  have hθd (t : ℝ) : HasDerivAt θ (rsjTorusRate A B ω t φ₀) t :=
    ((hasDerivAt_rsjTorusFlow_raw φ₀ t).div_const 2).congr_deriv (by ring)
  have hz₁d (t : ℝ) : HasDerivAt z₁ (c t • z₁ t) t := by
    have ⟨h0, h1⟩ := rsjLinearODE_iff_components.mp
      ((hasDerivAt_rsjTorusVec A B ω φ₀ t).hasDerivWithinAt (s := univ))
    rw [hasDerivWithinAt_univ] at h0 h1
    refine ((h0.mul (hθd t).sin).add (h1.mul (hθd t).cos)).congr_deriv ?_
    have hsum1 : rsjTorusVec A B ω t φ₀ 0 ^ 2 + rsjTorusVec A B ω t φ₀ 1 ^ 2 ≠ 0 :=
      (rsjTorusVec_normSq_pos A B ω t φ₀).ne'
    have hfm : rsjFMinus A B t = 1 - rsjFPlus A B t := by linarith [rsjFPlus_add_rsjFMinus A B t]
    dsimp only [c, z₁, θ, Y, rsjTorusRate, smul_eq_mul]
    rw [hfm]; field_simp [hω, hsum1]; ring
  have hYc : Continuous Y :=
    (continuous_rsjTorusVec A B ω).comp (continuous_const.prodMk continuous_id)
  have hc_cont : Continuous c := Continuous.div
    (((continuous_apply 0).comp hYc).mul ((continuous_apply 1).comp hYc))
    (continuous_const.mul ((((continuous_apply 0).comp hYc).pow 2).add
      (((continuous_apply 1).comp hYc).pow 2)))
    (fun t ↦ mul_ne_zero hω (rsjTorusVec_normSq_pos A B ω t φ₀).ne')
  have hz₁_zero (t : ℝ) : z₁ t = 0 := by
    have h := TauCeti.eq_exp_integral_smul_of_hasDerivWithinAt_smul ordConnected_univ
      hc_cont.continuousOn (fun u _ ↦ (hz₁d u).hasDerivWithinAt) (mem_univ 0) (mem_univ t)
    have hz₁0 : z₁ 0 = 0 := by
      dsimp only [z₁, θ, Y]
      simp only [rsjTorusVec_zero, rsjTorusFlow_zero, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring
    rwa [hz₁0, smul_zero] at h
  have hz_sq (t : ℝ) : z₁ t ^ 2 + z₂ t ^ 2 = Y t 0 ^ 2 + Y t 1 ^ 2 := by
    dsimp only [z₁, z₂]; linear_combination (Y t 0 ^ 2 + Y t 1 ^ 2) * Real.sin_sq_add_cos_sq (θ t)
  have hz₂_cont : Continuous z₂ :=
    (((continuous_apply 0).comp hYc).mul (Real.continuous_cos.comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hθd t).continuousAt))).sub
    (((continuous_apply 1).comp hYc).mul (Real.continuous_sin.comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hθd t).continuousAt)))
  have hz₂_pos : 0 < z₂ τ := by
    by_contra! hle
    have hz₂0 : z₂ 0 = 1 := by
      dsimp only [z₂, θ, Y]
      simp only [rsjTorusVec_zero, rsjTorusFlow_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
        neg_mul, sub_neg_eq_add]
      simpa [sq] using Real.cos_sq_add_sin_sq (φ₀ / 2)
    obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hz₂_cont.continuousOn
      (Set.mem_uIcc.mpr (Or.inr ⟨hle, hz₂0 ▸ zero_le_one⟩))
    have hsq := hz_sq s; rw [hz₁_zero s, hs] at hsq
    linarith [rsjTorusVec_normSq_pos A B ω s φ₀]
  have hr_eq : Real.sqrt (Y τ 0 ^ 2 + Y τ 1 ^ 2) = z₂ τ := by
    have h := hz_sq τ; rw [hz₁_zero τ, zero_pow two_ne_zero, zero_add] at h
    rw [← h, Real.sqrt_sq hz₂_pos.le]
  have hz1 : Y τ 0 * Real.sin (θ τ) + Y τ 1 * Real.cos (θ τ) = 0 := hz₁_zero τ
  have hsc := Real.sin_sq_add_cos_sq (θ τ)
  refine ⟨Real.sqrt_pos.mpr (rsjTorusVec_normSq_pos A B ω τ φ₀), ?_, ?_⟩
  · change Y τ 0 = Real.sqrt (Y τ 0 ^ 2 + Y τ 1 ^ 2) * Real.cos (θ τ)
    rw [hr_eq]; dsimp only [z₂]
    linear_combination -Y τ 0 * hsc + Real.sin (θ τ) * hz1
  · change Y τ 1 = -Real.sqrt (Y τ 0 ^ 2 + Y τ 1 ^ 2) * Real.sin (θ τ)
    rw [hr_eq]; dsimp only [z₂]
    linear_combination -Y τ 1 * hsc + Real.cos (θ τ) * hz1

private lemma rsjTorusVec_polar_exists {A B ω : ℝ} (hω : ω ≠ 0) (τ φ₀ : ℝ) :
    ∃ r : ℝ, 0 < r ∧ rsjTorusVec A B ω τ φ₀ =
      r • ![Real.cos (rsjTorusFlow A B ω τ φ₀ / 2),
        -Real.sin (rsjTorusFlow A B ω τ φ₀ / 2)] := by
  obtain ⟨hr, h0, h1⟩ := rsjTorusVec_eq_polar hω τ φ₀
  refine ⟨_, hr, ?_⟩
  ext i; fin_cases i
  · exact h0
  · exact h1.trans (by simp)

/-- `rsjTorusFlow` solves the shifted torus ODE `ω φ' = -cos φ + B + A cos τ` globally on `ℝ`. -/
theorem hasDerivAt_rsjTorusFlow {A B ω : ℝ} (hω : ω ≠ 0) (τ φ₀ : ℝ) :
    HasDerivAt (fun t ↦ rsjTorusFlow A B ω t φ₀)
      (rsjTorusRHS A B (rsjTorusFlow A B ω τ φ₀) τ / ω) τ := by
  refine (hasDerivAt_rsjTorusFlow_raw φ₀ τ).congr_deriv ?_
  obtain ⟨r, hr, hvec⟩ := rsjTorusVec_polar_exists hω τ φ₀
  dsimp only [rsjTorusRate]
  rw [hvec, rsjTorusRHS_def, rsjFPlus_eq_force, rsjFMinus_eq_force]
  have hcos : Real.cos (rsjTorusFlow A B ω τ φ₀) =
      Real.cos (rsjTorusFlow A B ω τ φ₀ / 2) ^ 2 -
        Real.sin (rsjTorusFlow A B ω τ φ₀ / 2) ^ 2 := by
    conv_lhs => rw [show rsjTorusFlow A B ω τ φ₀ = 2 * (rsjTorusFlow A B ω τ φ₀ / 2) by ring]
    exact Real.cos_two_mul' _
  have hsc := Real.sin_sq_add_cos_sq (rsjTorusFlow A B ω τ φ₀ / 2)
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [show (r * Real.cos (rsjTorusFlow A B ω τ φ₀ / 2)) ^ 2 +
      (r * -Real.sin (rsjTorusFlow A B ω τ φ₀ / 2)) ^ 2 = r ^ 2 by
    linear_combination r ^ 2 * hsc]
  rw [hcos]; field_simp [hω, hr.ne']
  linear_combination rsjForce A B τ * hsc

/-- Global lifted flow for the unshifted RSJ model `ω φ' = -sin φ + B + A cos τ`. -/
def rsjOriginalTorusFlow (A B ω τ ψ₀ : ℝ) : ℝ :=
  rsjTorusFlow A B ω τ (ψ₀ - π / 2) + π / 2

theorem rsjOriginalTorusFlow_def :
    rsjOriginalTorusFlow = fun A B ω τ ψ₀ ↦ rsjTorusFlow A B ω τ (ψ₀ - π / 2) + π / 2 := by
  unfold rsjOriginalTorusFlow; rfl

theorem rsjOriginalTorusFlow_apply (A B ω τ ψ₀ : ℝ) :
    rsjOriginalTorusFlow A B ω τ ψ₀ = rsjTorusFlow A B ω τ (ψ₀ - π / 2) + π / 2 := by
  unfold rsjOriginalTorusFlow; rfl

@[simp] theorem rsjOriginalTorusFlow_zero (A B ω ψ₀ : ℝ) :
    rsjOriginalTorusFlow A B ω 0 ψ₀ = ψ₀ := by
  simp [rsjOriginalTorusFlow_apply]

/-- `rsjOriginalTorusFlow` solves `ω ψ' = -sin ψ + B + A cos τ` globally on `ℝ`. -/
theorem hasDerivAt_rsjOriginalTorusFlow {A B ω : ℝ} (hω : ω ≠ 0) (τ ψ₀ : ℝ) :
    HasDerivAt (fun t ↦ rsjOriginalTorusFlow A B ω t ψ₀)
      (rsjOriginalTorusRHS A B (rsjOriginalTorusFlow A B ω τ ψ₀) τ / ω) τ := by
  refine ((hasDerivAt_rsjTorusFlow (A := A) (B := B) hω τ
    (ψ₀ - π / 2)).add_const (π / 2)).congr_deriv ?_
  rw [rsjOriginalTorusFlow_apply, rsjOriginalTorusRHS_def, rsjTorusRHS_def]
  dsimp only; rw [Real.sin_add_pi_div_two]

/-- `2π`-equivariance of `rsjTorusFlow` in the initial phase: `φ(τ; φ₀ + 2π) = φ(τ; φ₀) + 2π`. -/
theorem rsjTorusFlow_add_two_pi (A B ω τ φ₀ : ℝ) :
    rsjTorusFlow A B ω τ (φ₀ + 2 * π) = rsjTorusFlow A B ω τ φ₀ + 2 * π := by
  have hvec (s : ℝ) : rsjTorusVec A B ω s (φ₀ + 2 * π) = -rsjTorusVec A B ω s φ₀ := by
    have hv : (![Real.cos ((φ₀ + 2 * π) / 2), -Real.sin ((φ₀ + 2 * π) / 2)] : Fin 2 → ℝ) =
        -![Real.cos (φ₀ / 2), -Real.sin (φ₀ / 2)] := by
      ext i; fin_cases i <;>
        simp [add_div, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.cos_add_pi, Real.sin_add_pi]
    rw [rsjTorusVec_apply, hv, Matrix.mulVec_neg, ← rsjTorusVec_apply]
  rw [rsjTorusFlow_apply, rsjTorusFlow_apply]; simp only [hvec, Pi.neg_apply, neg_sq]; ring

private lemma rsjTorusFlow_add_two_pi_time (A B ω τ φ₀ : ℝ) :
    rsjTorusFlow A B ω (τ + 2 * π) φ₀ =
      rsjTorusFlow A B ω τ (rsjTorusFlow A B ω (2 * π) φ₀) := by
  by_cases hω : ω = 0
  · subst hω; simp [rsjTorusFlow_apply]
  set φ₁ := rsjTorusFlow A B ω (2 * π) φ₀
  obtain ⟨r₁, hr₁, hv⟩ := rsjTorusVec_polar_exists hω (2 * π) φ₀
  have hvec (s : ℝ) : rsjTorusVec A B ω (s + 2 * π) φ₀ = r₁ • rsjTorusVec A B ω s φ₁ := by
    have hM := TauCeti.dysonSeriesLeft_add_of_periodic (continuous_rsjLinearMatrix A B ω)
      (rsjLinearMatrix_periodic A B ω) s
    rw [rsjTorusVec_apply, hM, ← Matrix.mulVec_mulVec, ← rsjTorusVec_apply, hv,
      Matrix.mulVec_smul, ← rsjTorusVec_apply]
  have hint : Continuous (fun s ↦ rsjTorusRate A B ω s φ₀) :=
    (continuous_rsjTorusRate A B ω).comp (continuous_const.prodMk continuous_id)
  change φ₀ + 2 * ∫ s in (0 : ℝ)..(τ + 2 * π), rsjTorusRate A B ω s φ₀ = _
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint.intervalIntegrable 0 (2 * π)) (hint.intervalIntegrable (2 * π) (τ + 2 * π)),
    mul_add, ← add_assoc]
  change φ₁ + 2 * ∫ s in (2 * π)..(τ + 2 * π), rsjTorusRate A B ω s φ₀ = _
  have hshift := intervalIntegral.integral_comp_add_right (f := fun s ↦ rsjTorusRate A B ω s φ₀)
    (2 * π) (a := 0) (b := τ)
  rw [zero_add] at hshift
  rw [← hshift, rsjTorusFlow_apply]
  congr 2; refine intervalIntegral.integral_congr fun s _ ↦ ?_
  dsimp only [rsjTorusRate]
  rw [rsjFPlus_periodic A B s, rsjFMinus_periodic A B s, hvec s]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]
  field_simp [hω, hr₁.ne', (rsjTorusVec_normSq_pos A B ω s φ₁).ne']

/-- Continuity of `φ₀ ↦ rsjTorusFlow A B ω τ φ₀` on `ℝ`. -/
theorem continuous_rsjTorusFlow (A B ω τ : ℝ) :
    Continuous (fun φ₀ ↦ rsjTorusFlow A B ω τ φ₀) := by
  have hint := intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (continuous_rsjTorusRate A B ω) 0 τ (μ := MeasureTheory.volume)
  rw [show (fun φ₀ ↦ rsjTorusFlow A B ω τ φ₀) = fun φ₀ ↦ φ₀ + 2 * _ from
    funext fun φ₀ ↦ rsjTorusFlow_apply A B ω τ φ₀]
  exact continuous_id.add (continuous_const.mul hint)

/-- Exact derivative of `rsjTorusFlow` with respect to initial angle: `∂φ/∂φ₀ = 1 / ‖Y(τ)‖²`. -/
theorem hasDerivAt_rsjTorusFlow_init {A B ω : ℝ} (hω : ω ≠ 0) (τ φ₀ : ℝ) :
    HasDerivAt (fun φ ↦ rsjTorusFlow A B ω τ φ)
      (1 / (rsjTorusVec A B ω τ φ₀ 0 ^ 2 + rsjTorusVec A B ω τ φ₀ 1 ^ 2)) φ₀ := by
  let M := TauCeti.dysonSeriesLeft (rsjLinearMatrix A B ω) τ
  let θ : ℝ → ℝ := fun φ ↦ rsjTorusFlow A B ω τ φ / 2
  let a : ℝ → ℝ := fun φ ↦ rsjTorusVec A B ω τ φ 0
  let b : ℝ → ℝ := fun φ ↦ -rsjTorusVec A B ω τ φ 1
  let num : ℝ → ℝ := fun φ ↦ a φ₀ * b φ - b φ₀ * a φ
  let den : ℝ → ℝ := fun φ ↦ a φ₀ * a φ + b φ₀ * b φ
  have heq : θ =ᶠ[𝓝 φ₀] fun φ ↦ θ φ₀ + Real.arctan (num φ / den φ) := by
    have hnear : ∀ᶠ φ in 𝓝 φ₀, |θ φ - θ φ₀| < π / 2 :=
      ((((continuous_rsjTorusFlow A B ω τ).div_const 2).sub
        continuous_const).abs.continuousAt).eventually
        (eventually_lt_nhds (by dsimp [θ]; rw [sub_self, abs_zero]; exact Real.pi_div_two_pos))
    refine hnear.mono fun φ hφ ↦ ?_
    obtain ⟨r₀, hr₀, hv₀⟩ := rsjTorusVec_polar_exists (A := A) (B := B) hω τ φ₀
    obtain ⟨r, hr, hv⟩ := rsjTorusVec_polar_exists (A := A) (B := B) hω τ φ
    have hcos_pos : 0 < Real.cos (θ φ - θ φ₀) := Real.cos_pos_of_mem_Ioo (abs_lt.mp hφ)
    have htan : num φ / den φ = Real.tan (θ φ - θ φ₀) := by
      have hc₀ : a φ₀ = r₀ * Real.cos (θ φ₀) := by
        dsimp only [a, θ]; rw [hv₀]; simp
      have hs₀ : b φ₀ = r₀ * Real.sin (θ φ₀) := by
        dsimp only [b, θ]; rw [hv₀]; simp
      have hc₁ : a φ = r * Real.cos (θ φ) := by
        dsimp only [a, θ]; rw [hv]; simp
      have hs₁ : b φ = r * Real.sin (θ φ) := by
        dsimp only [b, θ]; rw [hv]; simp
      have hnum : num φ = r₀ * r * Real.sin (θ φ - θ φ₀) := by
        dsimp only [num]; rw [hc₀, hs₀, hc₁, hs₁, Real.sin_sub]; ring
      have hden : den φ = r₀ * r * Real.cos (θ φ - θ φ₀) := by
        dsimp only [den]; rw [hc₀, hs₀, hc₁, hs₁, Real.cos_sub]; ring
      rw [hnum, hden, Real.tan_eq_sin_div_cos]
      field_simp [mul_ne_zero hr₀.ne' hr.ne', hcos_pos.ne']
    dsimp only; rw [htan, Real.arctan_tan (abs_lt.mp hφ).1 (abs_lt.mp hφ).2]; ring
  have hc := (Real.hasDerivAt_cos (φ₀ / 2)).comp_of_eq φ₀ ((hasDerivAt_id' φ₀).div_const 2) rfl
  have hs :=
    ((Real.hasDerivAt_sin (φ₀ / 2)).comp_of_eq φ₀ ((hasDerivAt_id' φ₀).div_const 2) rfl).neg
  have hcoord (i : Fin 2) : HasDerivAt (fun φ ↦ rsjTorusVec A B ω τ φ i)
      (M i 0 * (-Real.sin (φ₀ / 2) * (1 / 2)) + M i 1 * (-(Real.cos (φ₀ / 2) * (1 / 2)))) φ₀ := by
    rw [show (fun φ ↦ rsjTorusVec A B ω τ φ i) = fun φ ↦ M i 0 * Real.cos (φ / 2) +
      M i 1 * (-Real.sin (φ / 2)) from funext fun φ ↦ by
        simp [rsjTorusVec_apply, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two]]
    exact (hc.const_mul (M i 0)).add (hs.const_mul (M i 1))
  have ha := hcoord 0; have hb := (hcoord 1).neg
  have hdet : M.det = 1 := by
    rw [TauCeti.det_dysonSeriesLeft_matrix (continuous_rsjLinearMatrix A B ω) τ]
    simp [rsjLinearMatrix_trace]
  have hcross : a φ₀ * (-(M 1 0 * (-Real.sin (φ₀ / 2) * (1 / 2)) +
      M 1 1 * (-(Real.cos (φ₀ / 2) * (1 / 2))))) - b φ₀ *
      (M 0 0 * (-Real.sin (φ₀ / 2) * (1 / 2)) +
        M 0 1 * (-(Real.cos (φ₀ / 2) * (1 / 2)))) = 1 / 2 := by
    calc _ = M.det * (1 / 2 * (Real.sin (φ₀ / 2) ^ 2 + Real.cos (φ₀ / 2) ^ 2)) := by
            dsimp only [a, b]
            simp only [rsjTorusVec_apply, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.det_fin_two]; ring
      _ = 1 / 2 := by rw [hdet, Real.sin_sq_add_cos_sq]; ring
  have hden0 : den φ₀ = rsjTorusVec A B ω τ φ₀ 0 ^ 2 + rsjTorusVec A B ω τ φ₀ 1 ^ 2 := by
    dsimp only [den, a, b]; ring
  have hden_ne : den φ₀ ≠ 0 := hden0 ▸ (rsjTorusVec_normSq_pos A B ω τ φ₀).ne'
  have hnum0 : num φ₀ = 0 := by dsimp only [num]; ring
  have hquot : HasDerivAt (fun φ ↦ num φ / den φ) ((1 / 2) / den φ₀) φ₀ := by
    refine ((((hb.const_mul (a φ₀)).sub (ha.const_mul (b φ₀))).congr_deriv hcross).div
      ((ha.const_mul (a φ₀)).add (hb.const_mul (b φ₀))) hden_ne).congr_deriv ?_
    change (1 / 2 * den φ₀ - num φ₀ * _) / den φ₀ ^ 2 = 1 / 2 / den φ₀
    rw [hnum0, zero_mul, sub_zero, sq]
    field_simp [hden_ne]
  have ha0 := ((Real.hasDerivAt_arctan (num φ₀ / den φ₀)).comp φ₀ hquot).const_add (θ φ₀)
  rw [hnum0, zero_div, zero_pow two_ne_zero, add_zero, div_one, one_mul] at ha0
  have hp_d : HasDerivAt (fun φ ↦ 2 * θ φ) (1 / den φ₀) φ₀ :=
    ((ha0.congr_of_eventuallyEq heq).const_mul 2).congr_deriv (by ring)
  rw [hden0] at hp_d
  exact hp_d.congr_of_eventuallyEq (Eventually.of_forall fun φ ↦ by dsimp only [θ]; ring)

/-- Strict monotonicity of `φ₀ ↦ rsjTorusFlow A B ω τ φ₀` on `ℝ`. -/
theorem strictMono_rsjTorusFlow (A B ω τ : ℝ) :
    StrictMono (fun φ₀ ↦ rsjTorusFlow A B ω τ φ₀) := by
  by_cases hω : ω = 0
  · subst hω; exact fun _ _ h ↦ by simpa [rsjTorusFlow_apply] using h
  refine strictMono_of_deriv_pos fun φ₀ ↦ ?_
  rw [(hasDerivAt_rsjTorusFlow_init hω τ φ₀).deriv]
  exact div_pos one_pos (rsjTorusVec_normSq_pos A B ω τ φ₀)

/-- Circle Poincaré degree-1 lift of the `2π`-period shifted RSJ torus flow, rescaled to `ℝ/ℤ`. -/
def rsjPoincareLift (A B ω : ℝ) : Units CircleDeg1Lift :=
  let F : CircleDeg1Lift :=
    { toFun := fun u ↦ rsjTorusFlow A B ω (2 * π) (2 * π * u) / (2 * π)
      monotone' := fun _ _ hxy ↦ div_le_div_of_nonneg_right
        ((strictMono_rsjTorusFlow A B ω (2 * π)).monotone
          (mul_le_mul_of_nonneg_left hxy Real.two_pi_pos.le)) Real.two_pi_pos.le
      map_add_one' := fun u ↦ by
        rw [mul_add, mul_one, rsjTorusFlow_add_two_pi, add_div, div_self Real.two_pi_pos.ne'] }
  have hFcont : Continuous F :=
    ((continuous_rsjTorusFlow A B ω (2 * π)).comp
      (continuous_const.mul continuous_id)).div_const (2 * π)
  have hFstrict : StrictMono F := fun _ _ hxy ↦
    div_lt_div_of_pos_right ((strictMono_rsjTorusFlow A B ω (2 * π))
      (mul_lt_mul_of_pos_left hxy Real.two_pi_pos)) Real.two_pi_pos
  (CircleDeg1Lift.isUnit_iff_bijective.mpr ⟨hFstrict.injective,
    F.continuous_iff_surjective.mp hFcont⟩).unit

theorem rsjPoincareLift_apply (A B ω u : ℝ) :
    (rsjPoincareLift A B ω : CircleDeg1Lift) u =
      rsjTorusFlow A B ω (2 * π) (2 * π * u) / (2 * π) := by
  unfold rsjPoincareLift; rfl

/-- Orientation-preserving circle Poincaré homeomorphism `S¹ ≃ₜ S¹` of the RSJ model. -/
def rsjPoincareMap (A B ω : ℝ) : UnitAddCircle ≃ₜ UnitAddCircle :=
  CircleDeg1Lift.toUnitAddCircleHomeo (rsjPoincareLift A B ω)

theorem rsjPoincareMap_def (A B ω : ℝ) :
    rsjPoincareMap A B ω = CircleDeg1Lift.toUnitAddCircleHomeo (rsjPoincareLift A B ω) := by
  unfold rsjPoincareMap; rfl

theorem rsjPoincareMap_coe (A B ω u : ℝ) :
    rsjPoincareMap A B ω (u : UnitAddCircle) =
      (((rsjPoincareLift A B ω : CircleDeg1Lift) u : ℝ) : UnitAddCircle) := by
  unfold rsjPoincareMap; rfl

/-- Iterate formula for `rsjPoincareLift` in terms of `rsjTorusFlow`. -/
theorem rsjPoincareLift_iterate_apply (A B ω : ℝ) (n : ℕ) (u : ℝ) :
    ((rsjPoincareLift A B ω : CircleDeg1Lift)^[n] u) =
      rsjTorusFlow A B ω (2 * π * n) (2 * π * u) / (2 * π) := by
  induction n generalizing u with
  | zero => simp [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih, rsjPoincareLift_apply,
      mul_div_cancel₀ _ Real.two_pi_pos.ne',
      show 2 * π * ((n + 1 : ℕ) : ℝ) = 2 * π * n + 2 * π by push_cast; ring,
      rsjTorusFlow_add_two_pi_time]

/-- Asymptotic torus rotation rate equals the Poincaré translation number, whose fractional part
equals `Dynamics.circleRotationNumber (rsjPoincareMap A B ω)`. -/
theorem rsjPoincare_limit_eq_rotationNumber (A B ω φ₀ : ℝ) :
    Tendsto (fun n : ℕ ↦ (rsjTorusFlow A B ω (2 * π * n) φ₀ - φ₀) / (2 * π * n))
        atTop (𝓝 (CircleDeg1Lift.unitTranslationNumber (rsjPoincareLift A B ω))) ∧
      Int.fract (CircleDeg1Lift.unitTranslationNumber (rsjPoincareLift A B ω)) =
        Dynamics.circleRotationNumber (rsjPoincareMap A B ω) := by
  refine ⟨?_, by
    rw [rsjPoincareMap_def, CircleDeg1Lift.circleRotationNumber_toUnitAddCircleHomeo]⟩
  have hlim := (rsjPoincareLift A B ω : CircleDeg1Lift).tendsto_translationNumber (φ₀ / (2 * π))
  rw [← CircleDeg1Lift.unitTranslationNumber_apply] at hlim
  refine hlim.congr fun n ↦ ?_
  rw [CircleDeg1Lift.coe_pow, rsjPoincareLift_iterate_apply,
    mul_div_cancel₀ _ Real.two_pi_pos.ne']
  by_cases hn : n = 0
  · subst hn; simp
  · field_simp [Real.two_pi_pos.ne', Nat.cast_ne_zero.mpr hn]

/-! ### 4. QM–classical monodromy correspondence (`tab:QM-classical`) -/

private lemma vec_polar_of_ne_zero (v : Fin 2 → ℝ) (hv : v ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∃ φ₀ : ℝ, v = r • ![Real.cos (φ₀ / 2), -Real.sin (φ₀ / 2)] := by
  let z : ℂ := ⟨v 0, -v 1⟩
  have hz : z ≠ 0 := fun h0 ↦ hv (by
    ext i; fin_cases i
    · simpa [z] using congrArg Complex.re h0
    · simpa [z] using neg_eq_zero.mp (congrArg Complex.im h0))
  refine ⟨‖z‖, norm_pos_iff.mpr hz, 2 * Complex.arg z, ?_⟩
  ext i; fin_cases i
  · simp [z, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Complex.cos_arg hz,
      mul_div_cancel₀ _ (norm_pos_iff.mpr hz).ne']
  · simp [z, mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Complex.sin_arg z,
      mul_div_cancel₀ _ (norm_pos_iff.mpr hz).ne']

private lemma eq_add_two_pi_int_of_polar {θ₁ θ₂ : ℝ}
    (hc : Real.cos θ₁ = Real.cos θ₂) (hs : Real.sin θ₁ = Real.sin θ₂) :
    ∃ m : ℤ, θ₁ = θ₂ + 2 * π * m := by
  have hexp : Complex.exp (θ₁ * Complex.I) = Complex.exp (θ₂ * Complex.I) := by
    rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, ← Complex.ofReal_sin, hc, hs]
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  rw [show (m : ℂ) * (2 * ↑π * Complex.I) = ((2 * π * m : ℝ) : ℂ) * Complex.I by
    push_cast; ring] at hm
  have him := congrArg Complex.im hm
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero] at him
  exact ⟨m, him⟩

private lemma eigenvector_to_poincareLift_fixedPt {A B ω μ : ℝ} (hω : ω ≠ 0)
    {v : Fin 2 → ℝ} (hv : v ≠ 0) (heig : rsjMonodromy A B ω *ᵥ v = μ • v) :
    μ ≠ 0 ∧ ∃ u : ℝ, ∃ k : ℤ,
      (rsjPoincareLift A B ω : CircleDeg1Lift) u = u + k ∧
      (0 < μ → Even k) ∧ (μ < 0 → Odd k) ∧
      HasDerivAt (rsjPoincareLift A B ω : CircleDeg1Lift) (1 / μ ^ 2) u ∧
      rsjMonodromy A B ω *ᵥ ![Real.cos (π * u), -Real.sin (π * u)] =
        μ • ![Real.cos (π * u), -Real.sin (π * u)] := by
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by
    subst h0; rw [zero_smul] at heig
    linarith [Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv, heig⟩, rsjMonodromy_det A B ω]
  obtain ⟨r, hr, φ₀, rfl⟩ := vec_polar_of_ne_zero v hv
  have heig' : rsjMonodromy A B ω *ᵥ ![Real.cos (φ₀ / 2), -Real.sin (φ₀ / 2)] =
      μ • ![Real.cos (φ₀ / 2), -Real.sin (φ₀ / 2)] := by
    ext i; have h := congrFun heig i; rw [Matrix.mulVec_smul] at h
    simp only [Pi.smul_apply, smul_eq_mul] at h ⊢; exact mul_left_cancel₀ hr.ne' (by linarith)
  obtain ⟨r₁, hr₁, hv₁⟩ := rsjTorusVec_polar_exists hω (2 * π) φ₀
  have hY : r₁ • ![Real.cos (rsjTorusFlow A B ω (2 * π) φ₀ / 2),
      -Real.sin (rsjTorusFlow A B ω (2 * π) φ₀ / 2)] =
      μ • ![Real.cos (φ₀ / 2), -Real.sin (φ₀ / 2)] := by
    rwa [← hv₁, rsjTorusVec_apply, ← rsjMonodromy_apply]
  have heq0 : μ * Real.cos (φ₀ / 2) = r₁ * Real.cos (rsjTorusFlow A B ω (2 * π) φ₀ / 2) := by
    simpa using (congrFun hY 0).symm
  have heq1 : μ * (-Real.sin (φ₀ / 2)) = -r₁ * Real.sin (rsjTorusFlow A B ω (2 * π) φ₀ / 2) := by
    simpa using (congrFun hY 1).symm
  have hr₁_sq : r₁ ^ 2 = μ ^ 2 := calc
    r₁ ^ 2 = (r₁ * Real.cos (rsjTorusFlow A B ω (2 * π) φ₀ / 2)) ^ 2 +
          (-r₁ * Real.sin (rsjTorusFlow A B ω (2 * π) φ₀ / 2)) ^ 2 := by
        linear_combination -r₁ ^ 2 * Real.cos_sq_add_sin_sq (rsjTorusFlow A B ω (2 * π) φ₀ / 2)
    _ = (μ * Real.cos (φ₀ / 2)) ^ 2 + (μ * (-Real.sin (φ₀ / 2))) ^ 2 := by rw [← heq0, ← heq1]
    _ = μ ^ 2 := by linear_combination μ ^ 2 * Real.cos_sq_add_sin_sq (φ₀ / 2)
  have hu_d : HasDerivAt (rsjPoincareLift A B ω : CircleDeg1Lift) (1 / μ ^ 2) (φ₀ / (2 * π)) := by
    rw [show (⇑(rsjPoincareLift A B ω : CircleDeg1Lift)) =
      fun u ↦ rsjTorusFlow A B ω (2 * π) (2 * π * u) / (2 * π) from
        funext (rsjPoincareLift_apply A B ω)]
    have hcomp := (hasDerivAt_rsjTorusFlow_init (A := A) (B := B) hω (2 * π) φ₀).comp_of_eq
      (φ₀ / (2 * π)) ((hasDerivAt_id' (φ₀ / (2 * π))).const_mul (2 * π))
      (mul_div_cancel₀ _ Real.two_pi_pos.ne').symm
    refine (hcomp.div_const (2 * π)).congr_deriv ?_
    have hnorm : rsjTorusVec A B ω (2 * π) φ₀ 0 ^ 2 +
        rsjTorusVec A B ω (2 * π) φ₀ 1 ^ 2 = μ ^ 2 := by
      rw [hv₁]; simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
      have hsc := Real.cos_sq_add_sin_sq (rsjTorusFlow A B ω (2 * π) φ₀ / 2)
      rw [show (r₁ * Real.cos (rsjTorusFlow A B ω (2 * π) φ₀ / 2)) ^ 2 +
          (r₁ * -Real.sin (rsjTorusFlow A B ω (2 * π) φ₀ / 2)) ^ 2 = r₁ ^ 2 by
        linear_combination r₁ ^ 2 * hsc, hr₁_sq]
    rw [hnorm]; field_simp [Real.two_pi_pos.ne']
  have hpi' : π * (φ₀ / (2 * π)) = φ₀ / 2 := by field_simp [Real.pi_ne_zero]
  rcases lt_or_gt_of_ne hμ_ne with hμ_neg | hμ_pos
  · have hr₁_eq : r₁ = -μ := by nlinarith
    have hc : Real.cos (rsjTorusFlow A B ω (2 * π) φ₀ / 2) = Real.cos (φ₀ / 2 + π) := by
      rw [Real.cos_add_pi]; rw [hr₁_eq] at heq0
      exact mul_left_cancel₀ hμ_neg.ne (by linarith : μ * Real.cos _ = μ * (-Real.cos _))
    have hs : Real.sin (rsjTorusFlow A B ω (2 * π) φ₀ / 2) = Real.sin (φ₀ / 2 + π) := by
      rw [Real.sin_add_pi]; rw [hr₁_eq] at heq1
      exact (mul_left_cancel₀ hμ_neg.ne (by linarith : μ * (-Real.sin _) = μ * Real.sin _)).symm
    obtain ⟨m, hm⟩ := eq_add_two_pi_int_of_polar hc hs
    refine ⟨hμ_ne, φ₀ / (2 * π), 2 * m + 1, ?_, fun h ↦ absurd h hμ_neg.not_gt,
      fun _ ↦ ⟨m, by omega⟩, hu_d, by rwa [hpi']⟩
    rw [rsjPoincareLift_apply, mul_div_cancel₀ _ Real.two_pi_pos.ne',
      show rsjTorusFlow A B ω (2 * π) φ₀ = φ₀ + 2 * π * ((2 * m + 1 : ℤ) : ℝ) by
        push_cast; linarith,
      add_div, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  · have hr₁_eq : r₁ = μ := by nlinarith
    have hc : Real.cos (rsjTorusFlow A B ω (2 * π) φ₀ / 2) = Real.cos (φ₀ / 2) := by
      rw [hr₁_eq] at heq0; exact mul_left_cancel₀ hμ_pos.ne' heq0.symm
    have hs : Real.sin (rsjTorusFlow A B ω (2 * π) φ₀ / 2) = Real.sin (φ₀ / 2) := by
      rw [hr₁_eq] at heq1; exact mul_left_cancel₀ hμ_pos.ne' (by linarith)
    obtain ⟨m, hm⟩ := eq_add_two_pi_int_of_polar hc hs
    refine ⟨hμ_ne, φ₀ / (2 * π), 2 * m, ?_, fun _ ↦ ⟨m, by omega⟩,
      fun h ↦ absurd h hμ_pos.not_gt, hu_d, by rwa [hpi']⟩
    rw [rsjPoincareLift_apply, mul_div_cancel₀ _ Real.two_pi_pos.ne',
      show rsjTorusFlow A B ω (2 * π) φ₀ = φ₀ + 2 * π * ((2 * m : ℤ) : ℝ) by push_cast; linarith,
      add_div, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

private lemma poincareLift_fixedPt_to_eigenvector {A B ω : ℝ} (hω : ω ≠ 0) {u : ℝ} {k : ℤ}
    (hfix : (rsjPoincareLift A B ω : CircleDeg1Lift) u = u + k) :
    let v : Fin 2 → ℝ := ![Real.cos (π * u), -Real.sin (π * u)]
    v ≠ 0 ∧ ∃ r : ℝ, 0 < r ∧ rsjMonodromy A B ω *ᵥ v = ((-1 : ℝ) ^ k * r) • v := by
  intro v
  set φ₀ := 2 * π * u
  have hflow : rsjTorusFlow A B ω (2 * π) φ₀ = φ₀ + 2 * π * k := by
    have h := congrArg (2 * π * ·) hfix
    rw [rsjPoincareLift_apply, mul_div_cancel₀ _ Real.two_pi_pos.ne'] at h; linarith
  obtain ⟨r₁, hr₁, hv₁⟩ := rsjTorusVec_polar_exists (A := A) (B := B) hω (2 * π) φ₀
  refine ⟨polar_unit_ne_zero (π * u), r₁, hr₁, ?_⟩
  have harg : rsjTorusFlow A B ω (2 * π) φ₀ / 2 = π * u + k * π := by
    rw [hflow]; dsimp only [φ₀]; ring
  have hM : rsjMonodromy A B ω *ᵥ v = rsjTorusVec A B ω (2 * π) φ₀ := by
    rw [rsjTorusVec_apply, rsjMonodromy_apply, show φ₀ / 2 = π * u by dsimp only [φ₀]; ring]
  rw [hM, hv₁, mul_comm ((-1 : ℝ) ^ k) r₁, ← smul_smul]; congr 1
  ext i; fin_cases i
  · simp [harg, Real.cos_add_int_mul_pi, v]
  · simp [harg, Real.sin_add_int_mul_pi, v]

private lemma rsjPoincareMap_coe_fixed {A B ω u : ℝ} {k : ℤ}
    (h : (rsjPoincareLift A B ω : CircleDeg1Lift) u = u + k) :
    rsjPoincareMap A B ω (u : UnitAddCircle) = (u : UnitAddCircle) := by
  rw [rsjPoincareMap_coe, h]
  exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mpr ⟨k, by ring⟩

/-- Gap correspondence (`2 < |Δ|`, hyperbolic): `rsjPoincareMap` has both an attracting (`Λ₁ < 1`)
and a repelling (`1 < Λ₂`) fixed point on `UnitAddCircle`, integer `unitTranslationNumber`, and
`Dynamics.circleRotationNumber = 0`. -/
theorem rsjGap_poincare_quantized {A B ω : ℝ} (hω : ω ≠ 0)
    (hΔ : 2 < |rsjHillDiscriminant A B ω|) :
    ∃ u₁ u₂ : ℝ, ∃ k : ℤ, ∃ Λ₁ Λ₂ : ℝ,
      0 < Λ₁ ∧ Λ₁ < 1 ∧ 1 < Λ₂ ∧
      (rsjPoincareLift A B ω : CircleDeg1Lift) u₁ = u₁ + k ∧
      (rsjPoincareLift A B ω : CircleDeg1Lift) u₂ = u₂ + k ∧
      HasDerivAt (rsjPoincareLift A B ω : CircleDeg1Lift) Λ₁ u₁ ∧
      HasDerivAt (rsjPoincareLift A B ω : CircleDeg1Lift) Λ₂ u₂ ∧
      (u₁ : UnitAddCircle) ≠ (u₂ : UnitAddCircle) ∧
      rsjPoincareMap A B ω (u₁ : UnitAddCircle) = (u₁ : UnitAddCircle) ∧
      rsjPoincareMap A B ω (u₂ : UnitAddCircle) = (u₂ : UnitAddCircle) ∧
      CircleDeg1Lift.unitTranslationNumber (rsjPoincareLift A B ω) = k ∧
      Dynamics.circleRotationNumber (rsjPoincareMap A B ω) = 0 := by
  obtain ⟨⟨hμ_ne, hprod, ⟨v₁, hv₁, hv₁e⟩, ⟨v₂, hv₂, hv₂e⟩, hgt, hlt⟩, _⟩ :=
    rsjGap_eigenvalues_and_exp_growth hΔ
  obtain ⟨_, u_p, k_p, hfp_p, _, _, hd_p, heig_p⟩ :=
    eigenvector_to_poincareLift_fixedPt hω hv₁ hv₁e
  obtain ⟨_, u_m, k_m, hfp_m, _, _, hd_m, heig_m⟩ :=
    eigenvector_to_poincareLift_fixedPt hω hv₂ hv₂e
  have hk_eq : k_p = k_m := Int.cast_injective
    ((CircleDeg1Lift.unitTranslationNumber_eq_of_exists_map_eq_add_int ⟨u_p, hfp_p⟩).symm.trans
      (CircleDeg1Lift.unitTranslationNumber_eq_of_exists_map_eq_add_int ⟨u_m, hfp_m⟩))
  subst hk_eq
  have hdistinct : (u_p : UnitAddCircle) ≠ (u_m : UnitAddCircle) := fun hcoe ↦ by
    obtain ⟨j, hj⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub u_p u_m).mp hcoe
    have harg : π * u_p = π * u_m + j * π := by rw [← hj]; ring
    have hv_rel : ![Real.cos (π * u_p), -Real.sin (π * u_p)] =
        (-1 : ℝ) ^ j • ![Real.cos (π * u_m), -Real.sin (π * u_m)] := by
      ext i; fin_cases i <;> simp [harg, Real.cos_add_int_mul_pi, Real.sin_add_int_mul_pi]
    rw [hv_rel, Matrix.mulVec_smul, heig_m, smul_smul, smul_smul] at heig_p
    have hzero : (((rsjHillDiscriminant A B ω + Real.sqrt (rsjHillDiscriminant A B ω ^ 2 - 4)) /
        2 - (rsjHillDiscriminant A B ω - Real.sqrt (rsjHillDiscriminant A B ω ^ 2 - 4)) / 2) *
        (-1 : ℝ) ^ j) • ![Real.cos (π * u_m), -Real.sin (π * u_m)] = 0 := by
      have h1 : (((rsjHillDiscriminant A B ω + Real.sqrt (rsjHillDiscriminant A B ω ^ 2 - 4)) /
          2 - (rsjHillDiscriminant A B ω - Real.sqrt (rsjHillDiscriminant A B ω ^ 2 - 4)) / 2) *
          (-1 : ℝ) ^ j) =
          (rsjHillDiscriminant A B ω + Real.sqrt (rsjHillDiscriminant A B ω ^ 2 - 4)) / 2 *
            (-1 : ℝ) ^ j -
          (-1 : ℝ) ^ j *
            ((rsjHillDiscriminant A B ω - Real.sqrt (rsjHillDiscriminant A B ω ^ 2 - 4)) / 2) := by
        ring
      rw [h1, sub_smul, ← heig_p, sub_self]
    rcases smul_eq_zero.mp hzero with hscal | hvec
    · rcases mul_eq_zero.mp hscal with hdiff | hpow
      · exact hμ_ne (sub_eq_zero.mp hdiff)
      · exact zpow_ne_zero j (by norm_num) hpow
    · exact polar_unit_ne_zero (π * u_m) hvec
  have hτ : CircleDeg1Lift.unitTranslationNumber (rsjPoincareLift A B ω) = k_p :=
    CircleDeg1Lift.unitTranslationNumber_eq_of_exists_map_eq_add_int ⟨u_p, hfp_p⟩
  have hrot : Dynamics.circleRotationNumber (rsjPoincareMap A B ω) = 0 := by
    rw [rsjPoincareMap_def, CircleDeg1Lift.circleRotationNumber_toUnitAddCircleHomeo, hτ,
      Int.fract_intCast]
  obtain ⟨μ₁, μ₂, u₁, u₂, hgt1, hlt1, hprod', hfp1, hfp2, hd1, hd2, hne⟩ :
      ∃ μ₁ μ₂ u₁ u₂ : ℝ, 1 < |μ₁| ∧ |μ₂| < 1 ∧ μ₁ * μ₂ = 1 ∧
        (rsjPoincareLift A B ω : CircleDeg1Lift) u₁ = u₁ + k_p ∧
        (rsjPoincareLift A B ω : CircleDeg1Lift) u₂ = u₂ + k_p ∧
        HasDerivAt (rsjPoincareLift A B ω : CircleDeg1Lift) (1 / μ₁ ^ 2) u₁ ∧
        HasDerivAt (rsjPoincareLift A B ω : CircleDeg1Lift) (1 / μ₂ ^ 2) u₂ ∧
        (u₁ : UnitAddCircle) ≠ (u₂ : UnitAddCircle) := by
    rcases lt_abs.mp hΔ with hpos | hneg
    · obtain ⟨hp1, hm1⟩ := hgt hpos
      exact ⟨_, _, u_p, u_m, hp1, hm1, hprod, hfp_p, hfp_m, hd_p, hd_m, hdistinct⟩
    · obtain ⟨hm1, hp1⟩ := hlt (by linarith)
      exact ⟨_, _, u_m, u_p, hm1, hp1, by rw [mul_comm, hprod], hfp_m, hfp_p, hd_m, hd_p,
        hdistinct.symm⟩
  have hμ₂_ne : μ₂ ≠ 0 := fun h0 ↦ by rw [h0, mul_zero] at hprod'; norm_num at hprod'
  have hsq1 : 1 < μ₁ ^ 2 := by rcases lt_abs.mp hgt1 with h | h <;> nlinarith
  have hsq2 : μ₂ ^ 2 < 1 := by rcases abs_lt.mp hlt1 with ⟨h1, h2⟩; nlinarith
  exact ⟨u₁, u₂, k_p, 1 / μ₁ ^ 2, 1 / μ₂ ^ 2, by positivity,
    (div_lt_one (sq_pos_of_ne_zero (abs_ne_zero.mp (by linarith)))).mpr hsq1,
    (one_lt_div (sq_pos_of_ne_zero hμ₂_ne)).mpr hsq2, hfp1, hfp2, hd1, hd2, hne,
    rsjPoincareMap_coe_fixed hfp1, rsjPoincareMap_coe_fixed hfp2, hτ, hrot⟩

/-- Band-gap edge correspondence (`|Δ| = 2`, parabolic, balanced canard): `rsjPoincareMap` has a
neutral fixed point (`Λ = 1`), integer lifted translation number (`Even` at `Δ = 2`, `Odd` at
`Δ = -2`), and `circleRotationNumber = 0`. -/
theorem rsjEdge_poincare_neutral {A B ω : ℝ} (hω : ω ≠ 0) (hΔ : |rsjHillDiscriminant A B ω| = 2) :
    ∃ u : ℝ, ∃ k : ℤ,
      (rsjPoincareLift A B ω : CircleDeg1Lift) u = u + k ∧
      rsjPoincareMap A B ω (u : UnitAddCircle) = (u : UnitAddCircle) ∧
      HasDerivAt (rsjPoincareLift A B ω : CircleDeg1Lift) 1 u ∧
      CircleDeg1Lift.unitTranslationNumber (rsjPoincareLift A B ω) = k ∧
      Dynamics.circleRotationNumber (rsjPoincareMap A B ω) = 0 ∧
      (rsjHillDiscriminant A B ω = 2 → Even k) ∧
      (rsjHillDiscriminant A B ω = -2 → Odd k) := by
  have hdet := rsjMonodromy_det A B ω
  obtain ⟨μ, hμsq, v, hv, heig, hev_imp, hodd_imp⟩ :
      ∃ μ : ℝ, μ ^ 2 = 1 ∧ ∃ v : Fin 2 → ℝ, v ≠ 0 ∧ rsjMonodromy A B ω *ᵥ v = μ • v ∧
        (rsjHillDiscriminant A B ω = 2 → 0 < μ) ∧ (rsjHillDiscriminant A B ω = -2 → μ < 0) := by
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 2) |>.mp hΔ with h2 | hm2
    · have hdet0 : (1 - rsjMonodromy A B ω).det = 0 := by
        rw [Matrix.det_one_sub_eq_two_sub_trace_of_det_eq_one hdet,
          ← rsjHillDiscriminant_eq_trace, h2, sub_self]
      obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv0
      exact ⟨1, by norm_num, v, hv, by rw [one_smul, ← hv0], fun _ ↦ zero_lt_one,
        fun h ↦ by linarith⟩
    · have hdet0 : (1 + rsjMonodromy A B ω).det = 0 := by
        rw [Matrix.det_one_add_eq_two_add_trace_of_det_eq_one hdet,
          ← rsjHillDiscriminant_eq_trace, hm2, add_neg_cancel]
      obtain ⟨v, hv, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
      rw [Matrix.add_mulVec, Matrix.one_mulVec, add_eq_zero_iff_eq_neg] at hv0
      exact ⟨-1, by norm_num, v, hv, by rw [neg_one_smul]; exact neg_eq_iff_eq_neg.mp hv0.symm,
        fun h ↦ by linarith, fun _ ↦ by norm_num⟩
  obtain ⟨_, u, k, hfp, hev, hodd, hd, _⟩ := eigenvector_to_poincareLift_fixedPt hω hv heig
  have hτ := CircleDeg1Lift.unitTranslationNumber_eq_of_exists_map_eq_add_int ⟨u, hfp⟩
  rw [hμsq, div_one] at hd
  exact ⟨u, k, hfp, rsjPoincareMap_coe_fixed hfp, hd, hτ, by
      rw [rsjPoincareMap_def, CircleDeg1Lift.circleRotationNumber_toUnitAddCircleHomeo, hτ,
        Int.fract_intCast],
    fun h ↦ hev (hev_imp h), fun h ↦ hodd (hodd_imp h)⟩

/-- Band correspondence (`|Δ| < 2`, elliptic): `rsjPoincareMap` has no fixed point on `S¹`,
`unitTranslationNumber` is not an integer, and `circleRotationNumber ≠ 0`. -/
theorem rsjBand_poincare_no_fixedPt {A B ω : ℝ} (hω : ω ≠ 0)
    (hΔ : |rsjHillDiscriminant A B ω| < 2) :
    (∀ x : ℝ, ∀ k : ℤ, (rsjPoincareLift A B ω : CircleDeg1Lift) x ≠ x + k) ∧
    (∀ z : UnitAddCircle, rsjPoincareMap A B ω z ≠ z) ∧
    (∀ k : ℤ, CircleDeg1Lift.unitTranslationNumber (rsjPoincareLift A B ω) ≠ k) ∧
    Dynamics.circleRotationNumber (rsjPoincareMap A B ω) ≠ 0 := by
  have hno : ∀ x : ℝ, ∀ k : ℤ, (rsjPoincareLift A B ω : CircleDeg1Lift) x ≠ x + k := by
    intro x k hfix
    obtain ⟨hv, r, _, heig⟩ := poincareLift_fixedPt_to_eigenvector hω hfix
    set μ := (-1 : ℝ) ^ k * r
    have hdet0 : (rsjMonodromy A B ω - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨![Real.cos (π * x), -Real.sin (π * x)], hv, by
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig, sub_self]⟩
    have hp := TauCeti.Matrix.det_smul_sub_smul_one_fin_two (rsjMonodromy A B ω) 1 μ
    simp only [one_smul, rsjMonodromy_det, one_pow, one_mul, ← rsjHillDiscriminant_eq_trace] at hp
    rw [hdet0] at hp
    have hsq : 4 ≤ rsjHillDiscriminant A B ω ^ 2 := by
      nlinarith [sq_nonneg (2 * μ - rsjHillDiscriminant A B ω)]
    have hlt : rsjHillDiscriminant A B ω ^ 2 < 4 := by nlinarith [abs_lt.mp hΔ]
    linarith
  have hno_z : ∀ z : UnitAddCircle, rsjPoincareMap A B ω z ≠ z := fun z hz ↦ by
    induction z using QuotientAddGroup.induction_on with | H x =>
    rw [rsjPoincareMap_coe] at hz
    obtain ⟨k, hk⟩ := (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ x).mp hz
    exact hno x k (by linarith)
  have hno_int : ∀ k : ℤ, CircleDeg1Lift.unitTranslationNumber (rsjPoincareLift A B ω) ≠ k :=
    fun k hk ↦ let ⟨x, hx⟩ := (CircleDeg1Lift.unitTranslationNumber_eq_int_iff _ k).mp hk
      hno x k hx
  refine ⟨hno, hno_z, hno_int, fun h0 ↦ ?_⟩
  rw [rsjPoincareMap_def, CircleDeg1Lift.circleRotationNumber_toUnitAddCircleHomeo,
    Int.fract_eq_zero_iff] at h0
  obtain ⟨k, hk⟩ := h0
  exact hno_int k hk.symm

/-- Band center correspondence (`Δ = 0`, duck that never jumps): `P²` shifts by an odd integer
`2m + 1`, giving `unitTranslationNumber = m + 1/2`, `circleRotationNumber = 1/2`, and period-2
orbits with no fixed points. -/
theorem rsjCenter_poincare_half_integer {A B ω : ℝ} (hω : ω ≠ 0)
    (hΔ : rsjHillDiscriminant A B ω = 0) :
    ∃ m : ℤ,
      (∀ x : ℝ, ((rsjPoincareLift A B ω ^ 2 : Units CircleDeg1Lift) : CircleDeg1Lift) x =
        x + (2 * m + 1 : ℤ)) ∧
      CircleDeg1Lift.unitTranslationNumber (rsjPoincareLift A B ω) = (m : ℝ) + 1 / 2 ∧
      Dynamics.circleRotationNumber (rsjPoincareMap A B ω) = 1 / 2 ∧
      ∀ z : UnitAddCircle, rsjPoincareMap A B ω (rsjPoincareMap A B ω z) = z ∧
        rsjPoincareMap A B ω z ≠ z := by
  have hsq : rsjMonodromy A B ω ^ 2 = -1 := (rsjCenter_sq_eq_neg_one hΔ).1
  have hodd (x : ℝ) : ∃ k : ℤ,
      ((rsjPoincareLift A B ω ^ 2 : Units CircleDeg1Lift) : CircleDeg1Lift) x =
        x + (2 * k + 1 : ℤ) := by
    set φ₀ := 2 * π * x
    have hY4 : rsjTorusVec A B ω (2 * π * 2) φ₀ = -![Real.cos (φ₀ / 2), -Real.sin (φ₀ / 2)] := by
      rw [rsjTorusVec_apply, show (2 * π * 2 : ℝ) = ((2 : ℕ) : ℝ) * (2 * π) by push_cast; ring,
        TauCeti.dysonSeriesLeft_natCast_mul_of_periodic (continuous_rsjLinearMatrix A B ω)
          (rsjLinearMatrix_periodic A B ω) 2, ← rsjMonodromy_apply, hsq, Matrix.neg_mulVec,
        Matrix.one_mulVec]
    obtain ⟨r₂, hr₂_pos, hv₂⟩ := rsjTorusVec_polar_exists hω (2 * π * 2) φ₀
    rw [hY4] at hv₂
    have h0 := congrFun hv₂ 0; have h1 := congrFun hv₂ 1
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
      Pi.neg_apply] at h0 h1
    have hr₂_sq : r₂ ^ 2 = 1 := calc
      r₂ ^ 2 = (r₂ * Real.cos (rsjTorusFlow A B ω (2 * π * 2) φ₀ / 2)) ^ 2 +
            (r₂ * (-Real.sin (rsjTorusFlow A B ω (2 * π * 2) φ₀ / 2))) ^ 2 := by
          linear_combination -r₂ ^ 2 *
            Real.cos_sq_add_sin_sq (rsjTorusFlow A B ω (2 * π * 2) φ₀ / 2)
      _ = (-Real.cos (φ₀ / 2)) ^ 2 + (- -Real.sin (φ₀ / 2)) ^ 2 := by rw [← h0, ← h1]
      _ = 1 := by linear_combination Real.cos_sq_add_sin_sq (φ₀ / 2)
    have hr₂ : r₂ = 1 := by nlinarith
    rw [hr₂, one_mul] at h0 h1
    have hc : Real.cos (rsjTorusFlow A B ω (2 * π * 2) φ₀ / 2) = Real.cos (φ₀ / 2 + π) := by
      rw [Real.cos_add_pi]; exact h0.symm
    have hs : Real.sin (rsjTorusFlow A B ω (2 * π * 2) φ₀ / 2) = Real.sin (φ₀ / 2 + π) := by
      rw [Real.sin_add_pi]; linarith
    obtain ⟨k, hk⟩ := eq_add_two_pi_int_of_polar hc hs
    refine ⟨k, ?_⟩
    rw [Units.val_pow_eq_pow_val, CircleDeg1Lift.coe_pow]
    have h4pi : 2 * π * ((rsjPoincareLift A B ω : CircleDeg1Lift)^[2] x) =
        rsjTorusFlow A B ω (2 * π * 2) φ₀ := by
      rw [rsjPoincareLift_iterate_apply, mul_div_cancel₀ _ Real.two_pi_pos.ne']; rfl
    exact mul_left_cancel₀ Real.two_pi_pos.ne'
      (by rw [h4pi]; dsimp only [φ₀]; push_cast; linarith)
  obtain ⟨N, hN⟩ := CircleDeg1Lift.exists_int_of_continuous_of_forall_mem_zmultiples
    ((CircleDeg1Lift.continuous_units (rsjPoincareLift A B ω ^ 2)).sub continuous_id) fun x ↦ by
      obtain ⟨k, hk⟩ := hodd x
      simpa only [Pi.sub_apply, id_eq, hk, add_sub_cancel_left, AddCircle.coe_zero] using
        (UnitAddCircle.coe_eq_coe_iff_exists_int_sub ((2 * k + 1 : ℤ) : ℝ) 0).mpr
          ⟨2 * k + 1, by ring⟩
  obtain ⟨m, hm0⟩ := hodd 0
  have hN_eq : N = 2 * m + 1 := Int.cast_injective (α := ℝ) (by
    have h0 := hN 0; simp only [Pi.sub_apply, id_eq, hm0, zero_add, sub_zero] at h0
    exact h0.symm)
  have hall (x : ℝ) :
      ((rsjPoincareLift A B ω ^ 2 : Units CircleDeg1Lift) : CircleDeg1Lift) x =
        x + (2 * m + 1 : ℤ) := by
    have hx := hN x; simp only [Pi.sub_apply, id_eq, hN_eq] at hx; linarith
  have hτ2 : ((rsjPoincareLift A B ω : CircleDeg1Lift) ^ 2).translationNumber = 2 * m + 1 := by
    have h := CircleDeg1Lift.translationNumber_of_eq_add_int
      (f := (rsjPoincareLift A B ω : CircleDeg1Lift) ^ 2)
      (by rw [← Units.val_pow_eq_pow_val]; exact hall 0)
    push_cast at h; exact h
  have hτ : CircleDeg1Lift.unitTranslationNumber (rsjPoincareLift A B ω) = (m : ℝ) + 1 / 2 := by
    rw [CircleDeg1Lift.unitTranslationNumber_apply]
    rw [CircleDeg1Lift.translationNumber_pow] at hτ2; norm_num at hτ2; linarith
  have hrot : Dynamics.circleRotationNumber (rsjPoincareMap A B ω) = 1 / 2 := by
    rw [rsjPoincareMap_def, CircleDeg1Lift.circleRotationNumber_toUnitAddCircleHomeo, hτ,
      add_comm, Int.fract_add_intCast]; norm_num
  have hno := (rsjBand_poincare_no_fixedPt hω (by rw [hΔ, abs_zero]; norm_num)).2.1
  refine ⟨m, hall, hτ, hrot, fun z ↦ ⟨?_, hno z⟩⟩
  induction z using QuotientAddGroup.induction_on with | H x =>
  rw [rsjPoincareMap_coe, rsjPoincareMap_coe, ← CircleDeg1Lift.mul_apply, ← sq,
    ← Units.val_pow_eq_pow_val, hall x]
  exact (UnitAddCircle.coe_eq_coe_iff_exists_int_sub _ _).mpr ⟨2 * m + 1, by ring⟩

end Papers.arxiv_2608_00579

end
