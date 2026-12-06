module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. Escobedo, J. J. L. Velázquez, "On the onset of correlations in Wave Turbulence close to
singularities", arXiv:2605.02540 (v1), https://arxiv.org/abs/2605.02540. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2605_02540.GaussianInit

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Hierarchy Closure and Cumulant Contractions in Fourier Space

Formalizes Section 3.1 (and cubic collision polynomial) of M. Escobedo and J. J. L. Velázquez,
*On the onset of correlations in Wave Turbulence close to singularities* (`arXiv:2605.02540v1`),
expressing every Dirac-measure contraction on `Vec3 := EuclideanSpace ℝ (Fin 3)` via unimodular
momentum shears:
- **Cubic collision polynomial (`wtCollisionKernel`)**: pair-swap antisymmetry, symmetries,
  diagonal/constant vanishing, and Rayleigh–Jeans equilibria `1 / (a + b ‖k‖²)` on resonance;
- **Proposition 3.1 (`\label{S2E7}`–`\label{S3E2}`)**: `f11DiagPairing` and
  `f11TensorPairing`, shear pullbacks `pullbackF22Right_integral_eq` and
  `pullbackF22Left_integral_eq`, reductions `prop31Term1_eq`–`prop31Term4_eq`, Fubini swap
  `prop31Term4_eq_prop31Term2`, cancellation `prop3_1_gaussian_part_cancel`, dispersion vanishing
  `prop3_1_dispersion_vanish` and `f22_gaussian_dispersion_vanish`, and `prop3_1_f11_evol`;

## Source correspondence & errata

- `PaperHierarchies4CC_copia_5.tex`, Section 3.1 (lines 903–1254).
- Minor slips in Section 3.1 (`arXiv:2605.02540v1`): `\label{S2E79}` (line 926) prints
  `k_j - ξ_{σ(j)}` and `n_0(k_j)` for `k_1 - ξ_1` and `n_0(k_1)`; `\label{S2E8a}` (lines 981,
  986) prints `(k_1, k_2; ξ_1, ξ_1)` for `(k_1, k_2; ξ_1, ξ_2)`; lines 1210–1214 repeat the
  dispersion factor twice before evaluating to `0`.
-/

public section

namespace Papers.arxiv_2605_02540

open Filter MeasureTheory Set Topology
open scoped BigOperators

/-! ### Cubic wave-turbulence collision polynomial -/

section CollisionKernel

/-- The cubic four-wave collision polynomial
`K[n](k₁, k₂; ξ₁, ξ₂) = (n(k₁) + n(k₂)) n(ξ₁) n(ξ₂) - n(k₁) n(k₂) (n(ξ₁) + n(ξ₂))`. -/
def wtCollisionKernel {𝕜 : Type*} [Ring 𝕜] (n : Vec3 → 𝕜) (k₁ k₂ ξ₁ ξ₂ : Vec3) : 𝕜 :=
  (n k₁ + n k₂) * n ξ₁ * n ξ₂ - n k₁ * n k₂ * (n ξ₁ + n ξ₂)

/-- Unfolding lemma for `wtCollisionKernel`. -/
theorem wtCollisionKernel_def {𝕜 : Type*} [Ring 𝕜] (n : Vec3 → 𝕜) (k₁ k₂ ξ₁ ξ₂ : Vec3) :
    wtCollisionKernel n k₁ k₂ ξ₁ ξ₂ =
      (n k₁ + n k₂) * n ξ₁ * n ξ₂ - n k₁ * n k₂ * (n ξ₁ + n ξ₂) := by rw [wtCollisionKernel]

@[simp, grind =]
theorem wtCollisionKernel_apply {𝕜 : Type*} [Ring 𝕜] (n : Vec3 → 𝕜) (k₁ k₂ ξ₁ ξ₂ : Vec3) :
    wtCollisionKernel n k₁ k₂ ξ₁ ξ₂ =
      (n k₁ + n k₂) * n ξ₁ * n ξ₂ - n k₁ * n k₂ * (n ξ₁ + n ξ₂) := by rw [wtCollisionKernel]

/-- Swapping the incoming and outgoing momentum pairs negates `wtCollisionKernel`. -/
theorem wtCollisionKernel_swap {𝕜 : Type*} [CommRing 𝕜] (n : Vec3 → 𝕜) (k₁ k₂ ξ₁ ξ₂ : Vec3) :
    wtCollisionKernel n ξ₁ ξ₂ k₁ k₂ = -wtCollisionKernel n k₁ k₂ ξ₁ ξ₂ := by
  rw [wtCollisionKernel_def, wtCollisionKernel_def]; ring

/-- `wtCollisionKernel` is symmetric in `(k₁, k₂)`. -/
theorem wtCollisionKernel_symm_left {𝕜 : Type*} [CommRing 𝕜] (n : Vec3 → 𝕜) (k₁ k₂ ξ₁ ξ₂ : Vec3) :
    wtCollisionKernel n k₂ k₁ ξ₁ ξ₂ = wtCollisionKernel n k₁ k₂ ξ₁ ξ₂ := by
  rw [wtCollisionKernel_def, wtCollisionKernel_def]; ring

/-- `wtCollisionKernel` is symmetric in `(ξ₁, ξ₂)`. -/
theorem wtCollisionKernel_symm_right {𝕜 : Type*} [CommRing 𝕜] (n : Vec3 → 𝕜) (k₁ k₂ ξ₁ ξ₂ : Vec3) :
    wtCollisionKernel n k₁ k₂ ξ₂ ξ₁ = wtCollisionKernel n k₁ k₂ ξ₁ ξ₂ := by
  rw [wtCollisionKernel_def, wtCollisionKernel_def]; ring

/-- `wtCollisionKernel` vanishes on the direct diagonal `(ξ₁, ξ₂) = (k₁, k₂)`. -/
theorem wtCollisionKernel_diag_left {𝕜 : Type*} [CommRing 𝕜] (n : Vec3 → 𝕜) (k₁ k₂ : Vec3) :
    wtCollisionKernel n k₁ k₂ k₁ k₂ = 0 := by rw [wtCollisionKernel_def]; ring

/-- `wtCollisionKernel` vanishes on the exchanged diagonal `(ξ₁, ξ₂) = (k₂, k₁)`. -/
theorem wtCollisionKernel_diag_right {𝕜 : Type*} [CommRing 𝕜] (n : Vec3 → 𝕜) (k₁ k₂ : Vec3) :
    wtCollisionKernel n k₁ k₂ k₂ k₁ = 0 := by rw [wtCollisionKernel_def]; ring

/-- Any constant spectrum `n(k) = c` is a stationary zero of `wtCollisionKernel`. -/
theorem wtCollisionKernel_const {𝕜 : Type*} [CommRing 𝕜] (c : 𝕜) (k₁ k₂ ξ₁ ξ₂ : Vec3) :
    wtCollisionKernel (fun _ ↦ c) k₁ k₂ ξ₁ ξ₂ = 0 := by rw [wtCollisionKernel_def]; ring

/-- Every Rayleigh–Jeans spectrum `n(k) = 1 / (a + b ‖k‖²)` with nonvanishing denominators
annihilates `wtCollisionKernel` on the resonant manifold `‖k₁‖² + ‖k₂‖² = ‖ξ₁‖² + ‖ξ₂‖²`. -/
theorem wtCollisionKernel_rayleighJeans {a b : ℝ} {k₁ k₂ ξ₁ ξ₂ : Vec3}
    (hk₁ : a + b * ‖k₁‖ ^ 2 ≠ 0) (hk₂ : a + b * ‖k₂‖ ^ 2 ≠ 0)
    (hξ₁ : a + b * ‖ξ₁‖ ^ 2 ≠ 0) (hξ₂ : a + b * ‖ξ₂‖ ^ 2 ≠ 0)
    (hres : ‖k₁‖ ^ 2 + ‖k₂‖ ^ 2 = ‖ξ₁‖ ^ 2 + ‖ξ₂‖ ^ 2) :
    wtCollisionKernel (fun k ↦ 1 / (a + b * ‖k‖ ^ 2)) k₁ k₂ ξ₁ ξ₂ = 0 := by
  have hb : b * ‖k₂‖ ^ 2 = b * (‖ξ₁‖ ^ 2 + ‖ξ₂‖ ^ 2) - b * ‖k₁‖ ^ 2 := by rw [← hres]; ring
  rw [wtCollisionKernel_def]; field_simp; rw [hb]; ring

/-- Positive-parameter Rayleigh–Jeans equilibrium (`a > 0`, `b ≥ 0`) on the resonant manifold. -/
theorem wtCollisionKernel_rayleighJeans_of_pos {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    {k₁ k₂ ξ₁ ξ₂ : Vec3} (hres : ‖k₁‖ ^ 2 + ‖k₂‖ ^ 2 = ‖ξ₁‖ ^ 2 + ‖ξ₂‖ ^ 2) :
    wtCollisionKernel (fun k ↦ 1 / (a + b * ‖k‖ ^ 2)) k₁ k₂ ξ₁ ξ₂ = 0 :=
  wtCollisionKernel_rayleighJeans
    (by positivity) (by positivity) (by positivity) (by positivity) hres

end CollisionKernel

/-! ### Measure-preserving shear transformations on `(ℝ³)³` and `(ℝ³)⁴` -/

section ShearHelpers

private lemma measurePreserving_of_lintegral_eq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (e : X ≃ᵐ X) (h : ∀ s : Set X, MeasurableSet s →
      (∫⁻ x, s.indicator 1 (e x) ∂μ) = ∫⁻ x, s.indicator 1 x ∂μ) :
    MeasurePreserving e μ μ := by
  refine ⟨e.measurable, Measure.ext fun s hs ↦ ?_⟩
  rw [Measure.map_apply e.measurable hs, ← MeasureTheory.lintegral_indicator_one hs,
    ← MeasureTheory.lintegral_indicator_one (e.measurable hs), ← h s hs]; rfl

private def shearFirst {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (g : X → Vec3) (hg : Continuous g) : (Vec3 × X) ≃ᵐ (Vec3 × X) :=
  (Homeomorph.mk
    { toFun := fun p ↦ (p.1 + g p.2, p.2), invFun := fun p ↦ (p.1 - g p.2, p.2)
      left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by dsimp; abel) rfl
      right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by dsimp; abel) rfl }
    (by fun_prop) (by fun_prop)).toMeasurableEquiv

private lemma measurePreserving_shearFirst {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) [SFinite μ] (g : X → Vec3) (hg : Continuous g) :
    MeasurePreserving (shearFirst g hg) ((volume : Measure Vec3).prod μ)
      ((volume : Measure Vec3).prod μ) := by
  let e := shearFirst g hg
  refine measurePreserving_of_lintegral_eq _ e fun s hs ↦ ?_
  have hf : Measurable (s.indicator (1 : Vec3 × X → ENNReal)) := measurable_const.indicator hs
  rw [MeasureTheory.lintegral_prod_symm (fun x ↦ s.indicator 1 (e x))
      (hf.comp e.measurable).aemeasurable,
    MeasureTheory.lintegral_prod_symm _ hf.aemeasurable]
  exact MeasureTheory.lintegral_congr fun q ↦
    MeasureTheory.lintegral_add_right_eq_self (fun x ↦ s.indicator 1 (x, q)) (g q)

private def equivSwap23 : (Vec3 × Vec3 × Vec3) ≃ᵐ (Vec3 × Vec3 × Vec3) :=
  MeasurableEquiv.prodCongr (MeasurableEquiv.refl Vec3) MeasurableEquiv.prodComm

private lemma measurePreserving_equivSwap23 : MeasurePreserving equivSwap23 volume volume := by
  have h := (MeasurePreserving.id (volume : Measure Vec3)).prod
    (MeasureTheory.Measure.measurePreserving_swap (μ := (volume : Measure Vec3))
      (ν := (volume : Measure Vec3)))
  have hfn : (⇑equivSwap23 : Vec3 × Vec3 × Vec3 → Vec3 × Vec3 × Vec3) =
      Prod.map id (⇑(MeasurableEquiv.prodComm : Vec3 × Vec3 ≃ᵐ Vec3 × Vec3)) := by
    ext ⟨_, _, _⟩ <;> rfl
  rw [Measure.volume_eq_prod, Measure.volume_eq_prod, hfn]; exact h

private def equivSwap13 : (Vec3 × Vec3 × Vec3) ≃ᵐ (Vec3 × Vec3 × Vec3) :=
  (MeasurableEquiv.prodAssoc.symm.trans MeasurableEquiv.prodComm).trans equivSwap23

private lemma measurePreserving_equivSwap13 : MeasurePreserving equivSwap13 volume volume :=
  measurePreserving_equivSwap23.comp
    (MeasureTheory.Measure.measurePreserving_swap.comp
      MeasureTheory.volume_preserving_prodAssoc.symm)

private def equivSwap12 : (Vec3 × Vec3 × Vec3) ≃ᵐ (Vec3 × Vec3 × Vec3) :=
  (equivSwap13.trans equivSwap23).trans equivSwap13

private lemma measurePreserving_equivSwap12 : MeasurePreserving equivSwap12 volume volume :=
  measurePreserving_equivSwap13.comp
    (measurePreserving_equivSwap23.comp measurePreserving_equivSwap13)

private def equivShearRight3 : (Vec3 × Vec3 × Vec3) ≃ᵐ (Vec3 × Vec3 × Vec3) :=
  (shearFirst (fun q : Vec3 × Vec3 ↦ q.1 - q.2) (by fun_prop)).trans equivSwap12

private lemma measurePreserving_equivShearRight3 :
    MeasurePreserving equivShearRight3 volume volume :=
  measurePreserving_equivSwap12.comp (by
    simpa [Measure.volume_eq_prod] using
      measurePreserving_shearFirst (volume : Measure (Vec3 × Vec3))
        (fun q : Vec3 × Vec3 ↦ q.1 - q.2) (by fun_prop))

private def equivShearLeft4 : (Vec3 × Vec3 × Vec3 × Vec3) ≃ᵐ (Vec3 × Vec3 × Vec3 × Vec3) :=
  (shearFirst (fun q : Vec3 × Vec3 × Vec3 ↦ -q.2.1 + q.2.2) (by fun_prop)).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Vec3) equivSwap12)

private lemma measurePreserving_equivShearLeft4 :
    MeasurePreserving equivShearLeft4 volume volume := by
  have h1 : MeasurePreserving
      (shearFirst (fun q : Vec3 × Vec3 × Vec3 ↦ -q.2.1 + q.2.2) (by fun_prop)) volume volume := by
    simpa [Measure.volume_eq_prod] using
      measurePreserving_shearFirst (volume : Measure (Vec3 × Vec3 × Vec3)) _ (by fun_prop)
  have hfn : (⇑(MeasurableEquiv.prodCongr (MeasurableEquiv.refl Vec3) equivSwap12) :
      Vec3 × Vec3 × Vec3 × Vec3 → Vec3 × Vec3 × Vec3 × Vec3) = Prod.map id ⇑equivSwap12 := by
    ext ⟨_, _, _, _⟩ <;> rfl
  have h2 : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Vec3) equivSwap12) volume volume := by
    simpa [Measure.volume_eq_prod, hfn] using
      (MeasurePreserving.id (volume : Measure Vec3)).prod measurePreserving_equivSwap12
  exact h2.comp h1

private lemma integral_triple_eq_prod (h : Vec3 → Vec3 → Vec3 → ℂ)
    (hh : Integrable (fun p : Vec3 × Vec3 × Vec3 ↦ h p.1 p.2.1 p.2.2)) :
    (∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, h a b c) =
      ∫ p : Vec3 × Vec3 × Vec3, h p.1 p.2.1 p.2.2 := by
  have hh' : Integrable (fun p : Vec3 × Vec3 × Vec3 ↦ h p.1 p.2.1 p.2.2)
      ((volume : Measure Vec3).prod (volume : Measure (Vec3 × Vec3))) := by
    simpa [Measure.volume_eq_prod] using hh
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hh']
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hh'.prod_right_ae] with a ha
  have ha' : Integrable (fun q : Vec3 × Vec3 ↦ h a q.1 q.2)
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
    simpa [Measure.volume_eq_prod] using ha
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ ha']

private lemma integral_quad_eq_prod (h : Vec3 → Vec3 → Vec3 → Vec3 → ℂ)
    (hh : Integrable (fun p : Vec3 × Vec3 × Vec3 × Vec3 ↦ h p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    (∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, ∫ d : Vec3, h a b c d) =
      ∫ p : Vec3 × Vec3 × Vec3 × Vec3, h p.1 p.2.1 p.2.2.1 p.2.2.2 := by
  have hh' : Integrable (fun p : Vec3 × Vec3 × Vec3 × Vec3 ↦ h p.1 p.2.1 p.2.2.1 p.2.2.2)
      ((volume : Measure Vec3).prod (volume : Measure (Vec3 × Vec3 × Vec3))) := by
    simpa [Measure.volume_eq_prod] using hh
  rw [Measure.volume_eq_prod, MeasureTheory.integral_prod _ hh']
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hh'.prod_right_ae] with a ha
  exact integral_triple_eq_prod (h a) ha

private lemma integral_triple_congr {f g : Vec3 → Vec3 → Vec3 → ℂ}
    (h : ∀ a b c : Vec3, f a b c = g a b c) :
    (∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, f a b c) =
      ∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, g a b c := by simp_rw [h]

end ShearHelpers

/-! ### Proposition 3.1: Cancellation of the Gaussian part in the `F̂_{1,1}` equation -/

section Proposition31

/-- Distributional pairing of `F̂_{1,1}(k₁; ξ₁) = (2π)^{3/2} δ(k₁ - ξ₁) n(k₁)`
against a 2-variable test function `φ`. -/
noncomputable def f11DiagPairing (n : Vec3 → ℂ) (φ : Vec3 → Vec3 → ℂ) : ℂ :=
  ((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) • ∫ k₁ : Vec3, n k₁ * φ k₁ k₁

/-- Unfolding lemma for `f11DiagPairing`. -/
theorem f11DiagPairing_def (n : Vec3 → ℂ) (φ : Vec3 → Vec3 → ℂ) :
    f11DiagPairing n φ = ((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) • ∫ k₁ : Vec3, n k₁ * φ k₁ k₁ := by
  rw [f11DiagPairing]

@[simp, grind =]
theorem f11DiagPairing_apply (n : Vec3 → ℂ) (φ : Vec3 → Vec3 → ℂ) :
    f11DiagPairing n φ = ((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) • ∫ k₁ : Vec3, n k₁ * φ k₁ k₁ := by
  rw [f11DiagPairing]

/-- Distributional pairing of `(F̂_{1,1} ⊗ F̂_{1,1})(a, b; c, d) = (2π)³ δ(a - c) δ(b - d)`
`× n(a) n(b)` against a 4-variable test kernel `Φ`. -/
noncomputable def f11TensorPairing (n : Vec3 → ℂ) (Φ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) : ℂ :=
  ((2 * Real.pi) ^ (3 : ℕ) : ℝ) • ∫ a : Vec3, ∫ b : Vec3, n a * n b * Φ a b a b

/-- Unfolding lemma for `f11TensorPairing`. -/
theorem f11TensorPairing_def (n : Vec3 → ℂ) (Φ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) :
    f11TensorPairing n Φ =
      ((2 * Real.pi) ^ (3 : ℕ) : ℝ) • ∫ a : Vec3, ∫ b : Vec3, n a * n b * Φ a b a b := by
  rw [f11TensorPairing]

@[simp, grind =]
theorem f11TensorPairing_apply (n : Vec3 → ℂ) (Φ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) :
    f11TensorPairing n Φ =
      ((2 * Real.pi) ^ (3 : ℕ) : ℝ) • ∫ a : Vec3, ∫ b : Vec3, n a * n b * Φ a b a b := by
  rw [f11TensorPairing]

/-- Direct Gaussian pairing `F̂_{1,1}(a; c) F̂_{1,1}(b; d)` against `Φ`. -/
noncomputable def f22GaussianDirectPairing (n : Vec3 → ℂ)
    (Φ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) : ℂ := f11TensorPairing n Φ

/-- Unfolding lemma for `f22GaussianDirectPairing`. -/
theorem f22GaussianDirectPairing_def (n : Vec3 → ℂ) (Φ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) :
    f22GaussianDirectPairing n Φ = f11TensorPairing n Φ := by rw [f22GaussianDirectPairing]

@[simp, grind =]
theorem f22GaussianDirectPairing_apply (n : Vec3 → ℂ) (Φ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) :
    f22GaussianDirectPairing n Φ =
      ((2 * Real.pi) ^ (3 : ℕ) : ℝ) • ∫ a : Vec3, ∫ b : Vec3, n a * n b * Φ a b a b := by
  rw [f22GaussianDirectPairing, f11TensorPairing]

/-- Exchanged Gaussian pairing `F̂_{1,1}(a; d) F̂_{1,1}(b; c)` against `Φ`. -/
noncomputable def f22GaussianExchPairing (n : Vec3 → ℂ)
    (Φ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) : ℂ := f11TensorPairing n (fun a b c d ↦ Φ a b d c)

/-- Unfolding lemma for `f22GaussianExchPairing`. -/
theorem f22GaussianExchPairing_def (n : Vec3 → ℂ) (Φ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) :
    f22GaussianExchPairing n Φ = f11TensorPairing n (fun a b c d ↦ Φ a b d c) := by
  rw [f22GaussianExchPairing]

@[simp, grind =]
theorem f22GaussianExchPairing_apply (n : Vec3 → ℂ) (Φ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) :
    f22GaussianExchPairing n Φ =
      ((2 * Real.pi) ^ (3 : ℕ) : ℝ) • ∫ a : Vec3, ∫ b : Vec3, n a * n b * Φ a b b a := by
  rw [f22GaussianExchPairing, f11TensorPairing]

/-- Right-contraction pullback `φ(a, c - b + d)`. -/
def pullbackF22Right (φ : Vec3 → Vec3 → ℂ) (a b c d : Vec3) : ℂ := φ a (c - b + d)

@[simp, grind =]
theorem pullbackF22Right_apply (φ : Vec3 → Vec3 → ℂ) (a b c d : Vec3) :
    pullbackF22Right φ a b c d = φ a (c - b + d) := by rw [pullbackF22Right]

/-- Left-contraction pullback `φ(a + b - d, c)`. -/
def pullbackF22Left (φ : Vec3 → Vec3 → ℂ) (a b c d : Vec3) : ℂ := φ (a + b - d) c

@[simp, grind =]
theorem pullbackF22Left_apply (φ : Vec3 → Vec3 → ℂ) (a b c d : Vec3) :
    pullbackF22Left φ a b c d = φ (a + b - d) c := by rw [pullbackF22Left]

/-- **First-principles justification of `pullbackF22Right`** via unimodular momentum shear. -/
theorem pullbackF22Right_integral_eq (G : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (φ : Vec3 → Vec3 → ℂ)
    (hG : Integrable (fun p : Vec3 × Vec3 × Vec3 × Vec3 ↦
      G p.1 p.2.1 p.2.2.1 p.2.2.2 * pullbackF22Right φ p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    (∫ k₁ : Vec3, ∫ ξ₁ : Vec3,
        φ k₁ ξ₁ * (∫ kbar : Vec3, ∫ xibar : Vec3, G k₁ kbar (ξ₁ + kbar - xibar) xibar)) =
      ∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, ∫ d : Vec3,
        G a b c d * pullbackF22Right φ a b c d := by
  have hG' : Integrable (fun p : Vec3 × (Vec3 × Vec3 × Vec3) ↦
      G p.1 p.2.1 p.2.2.1 p.2.2.2 * pullbackF22Right φ p.1 p.2.1 p.2.2.1 p.2.2.2)
      ((volume : Measure Vec3).prod (volume : Measure (Vec3 × Vec3 × Vec3))) := by
    simpa [Measure.volume_eq_prod] using hG
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hG'.prod_right_ae] with k₁ hk₁
  have hpull : ∀ p : Vec3 × Vec3 × Vec3,
      (fun q : Vec3 × Vec3 × Vec3 ↦
          G k₁ q.1 q.2.1 q.2.2 * pullbackF22Right φ k₁ q.1 q.2.1 q.2.2) (equivShearRight3 p) =
        φ k₁ p.1 * G k₁ p.2.1 (p.1 + p.2.1 - p.2.2) p.2.2 := fun ⟨ξ₁, b, d⟩ ↦ by
    have he : equivShearRight3 (ξ₁, b, d) = (b, ξ₁ + (b - d), d) := rfl
    dsimp only; rw [he]; dsimp only; rw [pullbackF22Right_apply]
    rw [show ξ₁ + (b - d) = ξ₁ + b - d by abel, show ξ₁ + b - d - b + d = ξ₁ by abel, mul_comm]
  have hk₁_comp : Integrable (fun p : Vec3 × Vec3 × Vec3 ↦
      φ k₁ p.1 * G k₁ p.2.1 (p.1 + p.2.1 - p.2.2) p.2.2) :=
    ((measurePreserving_equivShearRight3.integrable_comp_emb
      equivShearRight3.measurableEmbedding).mpr hk₁).congr (Filter.Eventually.of_forall hpull)
  have hlhs : (∫ ξ₁ : Vec3,
        φ k₁ ξ₁ * (∫ kbar : Vec3, ∫ xibar : Vec3, G k₁ kbar (ξ₁ + kbar - xibar) xibar)) =
      ∫ ξ₁ : Vec3, ∫ kbar : Vec3, ∫ xibar : Vec3,
        φ k₁ ξ₁ * G k₁ kbar (ξ₁ + kbar - xibar) xibar :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ₁ ↦ by
      dsimp only; rw [← MeasureTheory.integral_const_mul]
      congr 1 with kbar; rw [← MeasureTheory.integral_const_mul])
  rw [hlhs, integral_triple_eq_prod _ hk₁_comp, integral_triple_eq_prod _ hk₁]
  exact (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ (hpull p).symm)).trans
    (measurePreserving_equivShearRight3.integral_comp'
      (g := fun q : Vec3 × Vec3 × Vec3 ↦
        G k₁ q.1 q.2.1 q.2.2 * pullbackF22Right φ k₁ q.1 q.2.1 q.2.2))

/-- **First-principles justification of `pullbackF22Left`** via unimodular momentum shear. -/
theorem pullbackF22Left_integral_eq (G : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (φ : Vec3 → Vec3 → ℂ)
    (hG : Integrable (fun p : Vec3 × Vec3 × Vec3 × Vec3 ↦
      G p.1 p.2.1 p.2.2.1 p.2.2.2 * pullbackF22Left φ p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    (∫ k₁ : Vec3, ∫ ξ₁ : Vec3,
        φ k₁ ξ₁ * (∫ kbar : Vec3, ∫ xibar : Vec3, G (k₁ - kbar + xibar) kbar ξ₁ xibar)) =
      ∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, ∫ d : Vec3,
        G a b c d * pullbackF22Left φ a b c d := by
  have hpull : ∀ p : Vec3 × Vec3 × Vec3 × Vec3,
      (fun q : Vec3 × Vec3 × Vec3 × Vec3 ↦
          G q.1 q.2.1 q.2.2.1 q.2.2.2 * pullbackF22Left φ q.1 q.2.1 q.2.2.1 q.2.2.2)
          (equivShearLeft4 p) =
        φ p.1 p.2.1 * G (p.1 - p.2.2.1 + p.2.2.2) p.2.2.1 p.2.1 p.2.2.2 :=
    fun ⟨k₁, ξ₁, b, d⟩ ↦ by
      have he : equivShearLeft4 (k₁, ξ₁, b, d) = (k₁ + (-b + d), b, ξ₁, d) := rfl
      dsimp only; rw [he]; dsimp only; rw [pullbackF22Left_apply]
      rw [show k₁ + (-b + d) = k₁ - b + d by abel, show k₁ - b + d + b - d = k₁ by abel, mul_comm]
  have hG_comp : Integrable (fun p : Vec3 × Vec3 × Vec3 × Vec3 ↦
      φ p.1 p.2.1 * G (p.1 - p.2.2.1 + p.2.2.2) p.2.2.1 p.2.1 p.2.2.2) :=
    ((measurePreserving_equivShearLeft4.integrable_comp_emb
      equivShearLeft4.measurableEmbedding).mpr hG).congr (Filter.Eventually.of_forall hpull)
  have hlhs : (∫ k₁ : Vec3, ∫ ξ₁ : Vec3,
        φ k₁ ξ₁ * (∫ kbar : Vec3, ∫ xibar : Vec3, G (k₁ - kbar + xibar) kbar ξ₁ xibar)) =
      ∫ k₁ : Vec3, ∫ ξ₁ : Vec3, ∫ kbar : Vec3, ∫ xibar : Vec3,
        φ k₁ ξ₁ * G (k₁ - kbar + xibar) kbar ξ₁ xibar :=
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k₁ ↦
      MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun ξ₁ ↦ by
        dsimp only; rw [← MeasureTheory.integral_const_mul]
        congr 1 with kbar; rw [← MeasureTheory.integral_const_mul]))
  rw [hlhs, integral_quad_eq_prod _ hG_comp, integral_quad_eq_prod _ hG]
  exact (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun p ↦ (hpull p).symm)).trans
    (measurePreserving_equivShearLeft4.integral_comp'
      (g := fun q : Vec3 × Vec3 × Vec3 × Vec3 ↦
        G q.1 q.2.1 q.2.2.1 q.2.2.2 * pullbackF22Left φ q.1 q.2.1 q.2.2.1 q.2.2.2))

/-- First Gaussian contraction term in the `(1, 1)` hierarchy equation. -/
noncomputable def prop31Term1 (n : Vec3 → ℂ) (φ : Vec3 → Vec3 → ℂ) : ℂ :=
  f22GaussianDirectPairing n (pullbackF22Right φ)

/-- Second Gaussian contraction term in the `(1, 1)` hierarchy equation. -/
noncomputable def prop31Term2 (n : Vec3 → ℂ) (φ : Vec3 → Vec3 → ℂ) : ℂ :=
  f22GaussianExchPairing n (pullbackF22Right φ)

/-- Third Gaussian contraction term in the `(1, 1)` hierarchy equation. -/
noncomputable def prop31Term3 (n : Vec3 → ℂ) (φ : Vec3 → Vec3 → ℂ) : ℂ :=
  f22GaussianDirectPairing n (pullbackF22Left φ)

/-- Fourth Gaussian contraction term in the `(1, 1)` hierarchy equation. -/
noncomputable def prop31Term4 (n : Vec3 → ℂ) (φ : Vec3 → Vec3 → ℂ) : ℂ :=
  f22GaussianExchPairing n (pullbackF22Left φ)

/-- Dirac-pullback reduction of `prop31Term1`: `φ(a, a - b + b) = φ(a, a)`. -/
theorem prop31Term1_eq (n : Vec3 → ℂ) (φ : Vec3 → Vec3 → ℂ) :
    prop31Term1 n φ =
      ((2 * Real.pi) ^ (3 : ℕ) : ℝ) • ∫ a : Vec3, ∫ b : Vec3, n a * n b * φ a a := by
  simp only [prop31Term1, f22GaussianDirectPairing_apply, pullbackF22Right_apply, sub_add_cancel]

/-- Dirac-pullback reduction of `prop31Term2`: `φ(a, b - b + a) = φ(a, a)`. -/
theorem prop31Term2_eq (n : Vec3 → ℂ) (φ : Vec3 → Vec3 → ℂ) :
    prop31Term2 n φ =
      ((2 * Real.pi) ^ (3 : ℕ) : ℝ) • ∫ a : Vec3, ∫ b : Vec3, n a * n b * φ a a := by
  simp only [prop31Term2, f22GaussianExchPairing_apply, pullbackF22Right_apply, sub_self, zero_add]

/-- Dirac-pullback reduction of `prop31Term3`: `φ(a + b - b, a) = φ(a, a)`. -/
theorem prop31Term3_eq (n : Vec3 → ℂ) (φ : Vec3 → Vec3 → ℂ) :
    prop31Term3 n φ =
      ((2 * Real.pi) ^ (3 : ℕ) : ℝ) • ∫ a : Vec3, ∫ b : Vec3, n a * n b * φ a a := by
  simp only [prop31Term3, f22GaussianDirectPairing_apply, pullbackF22Left_apply,
    add_sub_cancel_right]

/-- Dirac-pullback reduction of `prop31Term4`: `φ(a + b - a, b) = φ(b, b)`. -/
theorem prop31Term4_eq (n : Vec3 → ℂ) (φ : Vec3 → Vec3 → ℂ) :
    prop31Term4 n φ =
      ((2 * Real.pi) ^ (3 : ℕ) : ℝ) • ∫ a : Vec3, ∫ b : Vec3, n a * n b * φ b b := by
  rw [prop31Term4, f22GaussianExchPairing_apply]
  simp_rw [show ∀ a b : Vec3, pullbackF22Left φ a b b a = φ b b from fun a b ↦ by
    rw [pullbackF22Left_apply]; congr 1; abel]

/-- Dummy-variable swap `prop31Term4 n φ = prop31Term2 n φ` via Fubini's theorem on
`Vec3 × Vec3`. -/
theorem prop31Term4_eq_prop31Term2 (n : Vec3 → ℂ) (φ : Vec3 → Vec3 → ℂ)
    (hint : Integrable (fun p : Vec3 × Vec3 ↦ n p.1 * n p.2 * φ p.1 p.1)) :
    prop31Term4 n φ = prop31Term2 n φ := by
  rw [prop31Term4_eq, prop31Term2_eq]; congr 1
  have hint' : Integrable (fun q : Vec3 × Vec3 ↦ n q.1 * n q.2 * φ q.1 q.1)
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
    simpa [Measure.volume_eq_prod] using hint
  have hswap : (∫ a : Vec3, ∫ b : Vec3, n a * n b * φ a a) =
      ∫ b : Vec3, ∫ a : Vec3, n a * n b * φ a a := MeasureTheory.integral_integral_swap hint'
  rw [hswap]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a ↦
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun b ↦ by ring))

/-- **Gaussian-part cancellation in the `(1, 1)` closure**:
the four Gaussian `F̂_{1,1} ⊗ F̂_{1,1}` contractions cancel identically. -/
theorem prop3_1_gaussian_part_cancel (n : Vec3 → ℂ) (φ : Vec3 → Vec3 → ℂ)
    (hint : Integrable (fun p : Vec3 × Vec3 ↦ n p.1 * n p.2 * φ p.1 p.1)) :
    prop31Term1 n φ + prop31Term2 n φ - prop31Term3 n φ - prop31Term4 n φ = 0 := by
  rw [prop31Term1_eq, prop31Term3_eq, prop31Term4_eq_prop31Term2 n φ hint]; ring

/-- **Vanishing of the linear dispersion term on `F̂_{1,1}`**. -/
theorem prop3_1_dispersion_vanish (n : Vec3 → ℂ) (φ : Vec3 → Vec3 → ℂ) :
    f11DiagPairing n
      (fun k₁ ξ₁ ↦ (((1 / 2 : ℝ) * (-‖k₁‖ ^ 2 + ‖ξ₁‖ ^ 2) : ℝ) : ℂ) * φ k₁ ξ₁) = 0 := by simp

/-- Distributional pairing of the `(2, 2)` cumulant contraction `(2π)³ (stepRight - stepLeft)`
applied to `Ghat : Vec3 → Vec3 → Vec3 → Vec3 → ℂ` against a 2-variable test function `φ`:
`∫ k₁ ∫ ξ₁ φ(k₁, ξ₁) ∫ k̄ ∫ ξ̄ (Ghat(k₁, k̄; ξ₁ + k̄ - ξ̄, ξ̄) - Ghat(k₁ - k̄ + ξ̄, k̄; ξ₁, ξ̄))`.
-/
noncomputable def g22ContractionPairing (Ghat : Vec3 → Vec3 → Vec3 → Vec3 → ℂ)
    (φ : Vec3 → Vec3 → ℂ) : ℂ :=
  ∫ k₁ : Vec3, ∫ ξ₁ : Vec3, φ k₁ ξ₁ *
    ∫ kbar : Vec3, ∫ xibar : Vec3,
      (Ghat k₁ kbar (ξ₁ + kbar - xibar) xibar - Ghat (k₁ - kbar + xibar) kbar ξ₁ xibar)

/-- Unfolding lemma for `g22ContractionPairing`. -/
theorem g22ContractionPairing_def (Ghat : Vec3 → Vec3 → Vec3 → Vec3 → ℂ)
    (φ : Vec3 → Vec3 → ℂ) :
    g22ContractionPairing Ghat φ =
      ∫ k₁ : Vec3, ∫ ξ₁ : Vec3, φ k₁ ξ₁ *
        ∫ kbar : Vec3, ∫ xibar : Vec3,
          (Ghat k₁ kbar (ξ₁ + kbar - xibar) xibar - Ghat (k₁ - kbar + xibar) kbar ξ₁ xibar) := by
  rw [g22ContractionPairing]

/-- **Shear-pullback representation of `g22ContractionPairing`**:
under integrability against `pullbackF22Right φ` and `pullbackF22Left φ`,
`g22ContractionPairing Ghat φ` equals the difference of the 4-variable pullback pairings
`∫ Ghat · pullbackF22Right φ - ∫ Ghat · pullbackF22Left φ`. -/
theorem g22ContractionPairing_eq_pullback (Ghat : Vec3 → Vec3 → Vec3 → Vec3 → ℂ)
    (φ : Vec3 → Vec3 → ℂ)
    (hGR : Integrable (fun p : Vec3 × Vec3 × Vec3 × Vec3 ↦
      Ghat p.1 p.2.1 p.2.2.1 p.2.2.2 * pullbackF22Right φ p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hGL : Integrable (fun p : Vec3 × Vec3 × Vec3 × Vec3 ↦
      Ghat p.1 p.2.1 p.2.2.1 p.2.2.2 * pullbackF22Left φ p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    g22ContractionPairing Ghat φ =
      (∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, ∫ d : Vec3,
          Ghat a b c d * pullbackF22Right φ a b c d) -
        (∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, ∫ d : Vec3,
          Ghat a b c d * pullbackF22Left φ a b c d) := by
  have hpullR : ∀ p : Vec3 × Vec3 × Vec3 × Vec3,
      φ p.1 p.2.1 * Ghat p.1 p.2.2.1 (p.2.1 + p.2.2.1 - p.2.2.2) p.2.2.2 =
        (fun q : Vec3 × Vec3 × Vec3 × Vec3 ↦
          Ghat q.1 q.2.1 q.2.2.1 q.2.2.2 * pullbackF22Right φ q.1 q.2.1 q.2.2.1 q.2.2.2)
            (p.1, equivShearRight3 (p.2.1, p.2.2.1, p.2.2.2)) := fun ⟨k₁, ξ₁, b, d⟩ ↦ by
    have he : equivShearRight3 (ξ₁, b, d) = (b, ξ₁ + (b - d), d) := rfl
    dsimp only; rw [he]; dsimp only; rw [pullbackF22Right_apply]
    rw [show ξ₁ + (b - d) = ξ₁ + b - d by abel, show ξ₁ + b - d - b + d = ξ₁ by abel, mul_comm]
  have he4_mp : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Vec3) equivShearRight3) volume volume := by
    have hfn : (⇑(MeasurableEquiv.prodCongr (MeasurableEquiv.refl Vec3) equivShearRight3) :
        Vec3 × Vec3 × Vec3 × Vec3 → Vec3 × Vec3 × Vec3 × Vec3) =
        Prod.map id ⇑equivShearRight3 := by ext ⟨_, _, _, _⟩ <;> rfl
    simpa [Measure.volume_eq_prod, hfn] using
      (MeasurePreserving.id (volume : Measure Vec3)).prod measurePreserving_equivShearRight3
  have hR_int : Integrable (fun p : Vec3 × Vec3 × Vec3 × Vec3 ↦
      φ p.1 p.2.1 * Ghat p.1 p.2.2.1 (p.2.1 + p.2.2.1 - p.2.2.2) p.2.2.2) :=
    ((he4_mp.integrable_comp_emb
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl Vec3)
        equivShearRight3).measurableEmbedding).mpr
      hGR).congr (.of_forall fun p ↦ (hpullR p).symm)
  have hL_int : Integrable (fun p : Vec3 × Vec3 × Vec3 × Vec3 ↦
      φ p.1 p.2.1 * Ghat (p.1 - p.2.2.1 + p.2.2.2) p.2.2.1 p.2.1 p.2.2.2) := by
    have hpullL : ∀ p : Vec3 × Vec3 × Vec3 × Vec3,
        (fun q : Vec3 × Vec3 × Vec3 × Vec3 ↦
            Ghat q.1 q.2.1 q.2.2.1 q.2.2.2 * pullbackF22Left φ q.1 q.2.1 q.2.2.1 q.2.2.2)
            (equivShearLeft4 p) =
          φ p.1 p.2.1 * Ghat (p.1 - p.2.2.1 + p.2.2.2) p.2.2.1 p.2.1 p.2.2.2 :=
      fun ⟨k₁, ξ₁, b, d⟩ ↦ by
        have he : equivShearLeft4 (k₁, ξ₁, b, d) = (k₁ + (-b + d), b, ξ₁, d) := rfl
        dsimp only; rw [he]; dsimp only; rw [pullbackF22Left_apply]
        rw [show k₁ + (-b + d) = k₁ - b + d by abel, show k₁ - b + d + b - d = k₁ by abel, mul_comm]
    exact ((measurePreserving_equivShearLeft4.integrable_comp_emb
      equivShearLeft4.measurableEmbedding).mpr hGL).congr (.of_forall hpullL)
  have hR' : Integrable (fun p : Vec3 × (Vec3 × (Vec3 × Vec3)) ↦
      φ p.1 p.2.1 * Ghat p.1 p.2.2.1 (p.2.1 + p.2.2.1 - p.2.2.2) p.2.2.2)
      ((volume : Measure Vec3).prod ((volume : Measure Vec3).prod
        ((volume : Measure Vec3).prod (volume : Measure Vec3)))) := by
    simpa [Measure.volume_eq_prod] using hR_int
  have hL' : Integrable (fun p : Vec3 × (Vec3 × (Vec3 × Vec3)) ↦
      φ p.1 p.2.1 * Ghat (p.1 - p.2.2.1 + p.2.2.2) p.2.2.1 p.2.1 p.2.2.2)
      ((volume : Measure Vec3).prod ((volume : Measure Vec3).prod
        ((volume : Measure Vec3).prod (volume : Measure Vec3)))) := by
    simpa [Measure.volume_eq_prod] using hL_int
  let eAssoc : (Vec3 × Vec3) × (Vec3 × Vec3) ≃ᵐ Vec3 × (Vec3 × (Vec3 × Vec3)) :=
    MeasurableEquiv.prodAssoc
  have hmp_assoc : MeasurePreserving eAssoc
      (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod
        ((volume : Measure Vec3).prod (volume : Measure Vec3)))
      ((volume : Measure Vec3).prod ((volume : Measure Vec3).prod
        ((volume : Measure Vec3).prod (volume : Measure Vec3)))) := by
    simpa [Measure.volume_eq_prod] using
      (MeasureTheory.volume_preserving_prodAssoc :
        MeasurePreserving (MeasurableEquiv.prodAssoc :
          (Vec3 × Vec3) × (Vec3 × Vec3) ≃ᵐ Vec3 × Vec3 × Vec3 × Vec3) volume volume)
  have hR_assoc : Integrable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) ↦
      φ p.1.1 p.1.2 * Ghat p.1.1 p.2.1 (p.1.2 + p.2.1 - p.2.2) p.2.2)
      (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod
        ((volume : Measure Vec3).prod (volume : Measure Vec3))) :=
    (hmp_assoc.integrable_comp_of_integrable hR').congr (.of_forall fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl)
  have hL_assoc : Integrable (fun p : (Vec3 × Vec3) × (Vec3 × Vec3) ↦
      φ p.1.1 p.1.2 * Ghat (p.1.1 - p.2.1 + p.2.2) p.2.1 p.1.2 p.2.2)
      (((volume : Measure Vec3).prod (volume : Measure Vec3)).prod
        ((volume : Measure Vec3).prod (volume : Measure Vec3))) :=
    (hmp_assoc.integrable_comp_of_integrable hL').congr (.of_forall fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl)
  have h2R : Integrable (fun q : Vec3 × Vec3 ↦
      φ q.1 q.2 * ∫ kbar : Vec3, ∫ xibar : Vec3, Ghat q.1 kbar (q.2 + kbar - xibar) xibar)
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
    refine hR_assoc.integral_prod_left.congr ?_
    filter_upwards [hR_assoc.prod_right_ae] with ⟨k₁, ξ₁⟩ hk
    dsimp only
    rw [MeasureTheory.integral_prod _ hk, ← MeasureTheory.integral_const_mul]
    congr 1 with kbar; rw [← MeasureTheory.integral_const_mul]
  have h2L : Integrable (fun q : Vec3 × Vec3 ↦
      φ q.1 q.2 * ∫ kbar : Vec3, ∫ xibar : Vec3, Ghat (q.1 - kbar + xibar) kbar q.2 xibar)
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
    refine hL_assoc.integral_prod_left.congr ?_
    filter_upwards [hL_assoc.prod_right_ae] with ⟨k₁, ξ₁⟩ hk
    dsimp only
    rw [MeasureTheory.integral_prod _ hk, ← MeasureTheory.integral_const_mul]
    congr 1 with kbar; rw [← MeasureTheory.integral_const_mul]
  have hlhs_sub : g22ContractionPairing Ghat φ =
      (∫ k₁ : Vec3, ∫ ξ₁ : Vec3,
          φ k₁ ξ₁ * ∫ kbar : Vec3, ∫ xibar : Vec3, Ghat k₁ kbar (ξ₁ + kbar - xibar) xibar) -
        (∫ k₁ : Vec3, ∫ ξ₁ : Vec3,
          φ k₁ ξ₁ * ∫ kbar : Vec3, ∫ xibar : Vec3, Ghat (k₁ - kbar + xibar) kbar ξ₁ xibar) := by
    have haeR_k : ∀ᵐ k₁ : Vec3 ∂volume,
        Integrable (fun p : Vec3 × (Vec3 × Vec3) ↦
          φ k₁ p.1 * Ghat k₁ p.2.1 (p.1 + p.2.1 - p.2.2) p.2.2)
          ((volume : Measure Vec3).prod ((volume : Measure Vec3).prod (volume : Measure Vec3))) :=
      hR'.prod_right_ae
    have haeL_k : ∀ᵐ k₁ : Vec3 ∂volume,
        Integrable (fun p : Vec3 × (Vec3 × Vec3) ↦
          φ k₁ p.1 * Ghat (k₁ - p.2.1 + p.2.2) p.2.1 p.1 p.2.2)
          ((volume : Measure Vec3).prod ((volume : Measure Vec3).prod (volume : Measure Vec3))) :=
      hL'.prod_right_ae
    have heq_k : ∀ᵐ k₁ : Vec3 ∂volume,
        (∫ ξ₁ : Vec3, φ k₁ ξ₁ * ∫ kbar : Vec3, ∫ xibar : Vec3,
            (Ghat k₁ kbar (ξ₁ + kbar - xibar) xibar -
              Ghat (k₁ - kbar + xibar) kbar ξ₁ xibar)) =
          (∫ ξ₁ : Vec3, φ k₁ ξ₁ * ∫ kbar : Vec3, ∫ xibar : Vec3,
              Ghat k₁ kbar (ξ₁ + kbar - xibar) xibar) -
            (∫ ξ₁ : Vec3, φ k₁ ξ₁ * ∫ kbar : Vec3, ∫ xibar : Vec3,
              Ghat (k₁ - kbar + xibar) kbar ξ₁ xibar) := by
      filter_upwards [haeR_k, haeL_k, h2R.prod_right_ae, h2L.prod_right_ae] with
        k₁ hkR hkL hR1 hL1
      have heq_xi : ∀ᵐ ξ₁ : Vec3 ∂volume,
          (φ k₁ ξ₁ * ∫ kbar : Vec3, ∫ xibar : Vec3,
              (Ghat k₁ kbar (ξ₁ + kbar - xibar) xibar -
                Ghat (k₁ - kbar + xibar) kbar ξ₁ xibar)) =
            (φ k₁ ξ₁ * ∫ kbar : Vec3, ∫ xibar : Vec3,
                Ghat k₁ kbar (ξ₁ + kbar - xibar) xibar) -
              (φ k₁ ξ₁ * ∫ kbar : Vec3, ∫ xibar : Vec3,
                Ghat (k₁ - kbar + xibar) kbar ξ₁ xibar) := by
        filter_upwards [hkR.prod_right_ae, hkL.prod_right_ae] with ξ₁ hR2 hL2
        by_cases hφ0 : φ k₁ ξ₁ = 0
        · simp [hφ0]
        · have hR2' : Integrable (fun r : Vec3 × Vec3 ↦ Ghat k₁ r.1 (ξ₁ + r.1 - r.2) r.2)
              ((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
            have := hR2.const_mul (φ k₁ ξ₁)⁻¹
            refine this.congr (.of_forall fun r ↦ ?_)
            dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hφ0, one_mul]
          have hL2' : Integrable (fun r : Vec3 × Vec3 ↦ Ghat (k₁ - r.1 + r.2) r.1 ξ₁ r.2)
              ((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
            have := hL2.const_mul (φ k₁ ξ₁)⁻¹
            refine this.congr (.of_forall fun r ↦ ?_)
            dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hφ0, one_mul]
          have hsub_bar : ∀ᵐ kbar : Vec3 ∂volume,
              (∫ xibar : Vec3,
                  (Ghat k₁ kbar (ξ₁ + kbar - xibar) xibar -
                    Ghat (k₁ - kbar + xibar) kbar ξ₁ xibar)) =
                (∫ xibar : Vec3, Ghat k₁ kbar (ξ₁ + kbar - xibar) xibar) -
                  (∫ xibar : Vec3, Ghat (k₁ - kbar + xibar) kbar ξ₁ xibar) := by
            filter_upwards [hR2'.prod_right_ae, hL2'.prod_right_ae] with kbar hkR' hkL'
            exact MeasureTheory.integral_sub hkR' hkL'
          rw [MeasureTheory.integral_congr_ae hsub_bar,
            MeasureTheory.integral_sub hR2'.integral_prod_left hL2'.integral_prod_left, mul_sub]
      rw [MeasureTheory.integral_congr_ae heq_xi]
      exact MeasureTheory.integral_sub hR1 hL1
    rw [g22ContractionPairing_def, MeasureTheory.integral_congr_ae heq_k]
    exact MeasureTheory.integral_sub h2R.integral_prod_left h2L.integral_prod_left
  rw [hlhs_sub, pullbackF22Right_integral_eq Ghat φ hGR, pullbackF22Left_integral_eq Ghat φ hGL]

/-- Full contraction pairing of the Gaussian+cumulant decomposition
`F̂_{2,2} = F̂_{1,1} ⊗ F̂_{1,1} + (F̂_{1,1} ⊗ F̂_{1,1})_{exch} + Ĝ_{2,2}` against `φ`. -/
noncomputable def f22DecompositionContractionPairing (n : Vec3 → ℂ)
    (Ghat : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (φ : Vec3 → Vec3 → ℂ) : ℂ :=
  prop31Term1 n φ + prop31Term2 n φ - prop31Term3 n φ - prop31Term4 n φ +
    g22ContractionPairing Ghat φ

/-- **Exact cancellation of the Gaussian+cumulant decomposition pairing**:
for any integrable density `n` and test function `φ`,
`f22DecompositionContractionPairing n Ghat φ = g22ContractionPairing Ghat φ`. -/
theorem f22DecompositionContractionPairing_eq_g22 (n : Vec3 → ℂ)
    (Ghat : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (φ : Vec3 → Vec3 → ℂ)
    (hint : Integrable (fun p : Vec3 × Vec3 ↦ n p.1 * n p.2 * φ p.1 p.1)) :
    f22DecompositionContractionPairing n Ghat φ = g22ContractionPairing Ghat φ := by
  rw [f22DecompositionContractionPairing, prop3_1_gaussian_part_cancel n φ hint, zero_add]

/-- **Unconditional operator reduction for the `(1, 1)` hierarchy equation**:
under the `F̂_{1,1}` ansatz and `F̂_{2,2}` cumulant decomposition, the full dispersion plus
`(ε / (2π)³) × f22DecompositionContractionPairing` operator reduces unconditionally to
`(ε / (2π)³) × g22ContractionPairing` (and equivalently to the shear pullback difference). -/
theorem prop3_1_rhs_eq_g22_pullback (ε : ℝ) (n : Vec3 → ℂ)
    (Ghat : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (φ : Vec3 → Vec3 → ℂ)
    (hint_gauss : Integrable (fun p : Vec3 × Vec3 ↦ n p.1 * n p.2 * φ p.1 p.1))
    (hGR : Integrable (fun p : Vec3 × Vec3 × Vec3 × Vec3 ↦
      Ghat p.1 p.2.1 p.2.2.1 p.2.2.2 * pullbackF22Right φ p.1 p.2.1 p.2.2.1 p.2.2.2))
    (hGL : Integrable (fun p : Vec3 × Vec3 × Vec3 × Vec3 ↦
      Ghat p.1 p.2.1 p.2.2.1 p.2.2.2 * pullbackF22Left φ p.1 p.2.1 p.2.2.1 p.2.2.2)) :
    f11DiagPairing n
        (fun k₁ ξ₁ ↦ (((1 / 2 : ℝ) * (-‖k₁‖ ^ 2 + ‖ξ₁‖ ^ 2) : ℝ) : ℂ) * φ k₁ ξ₁) +
      ((ε / (2 * Real.pi) ^ (3 : ℕ) : ℝ) : ℂ) *
        f22DecompositionContractionPairing n Ghat φ =
    ((ε / (2 * Real.pi) ^ (3 : ℕ) : ℝ) : ℂ) *
      ((∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, ∫ d : Vec3,
          Ghat a b c d * pullbackF22Right φ a b c d) -
        (∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, ∫ d : Vec3,
          Ghat a b c d * pullbackF22Left φ a b c d)) := by
  rw [prop3_1_dispersion_vanish, zero_add,
    f22DecompositionContractionPairing_eq_g22 n Ghat φ hint_gauss,
    g22ContractionPairing_eq_pullback Ghat φ hGR hGL]

/-- Differentiating `t ↦ f11DiagPairing (n · t) φ` under the integral sign yields
`f11DiagPairing (∂_t n · t₀) φ`. -/
theorem hasDerivAt_f11DiagPairing {n n' : Vec3 → ℝ → ℂ} {φ : Vec3 → Vec3 → ℂ}
    {t₀ : ℝ} {s : Set ℝ} {bound : Vec3 → ℝ} (hs : s ∈ 𝓝 t₀)
    (hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun k₁ ↦ n k₁ t * φ k₁ k₁) volume)
    (hF_int : Integrable (fun k₁ ↦ n k₁ t₀ * φ k₁ k₁) volume)
    (hF'_meas : AEStronglyMeasurable (fun k₁ ↦ n' k₁ t₀ * φ k₁ k₁) volume)
    (h_bound : ∀ᵐ k₁ ∂volume, ∀ t ∈ s, ‖n' k₁ t * φ k₁ k₁‖ ≤ bound k₁)
    (h_bound_int : Integrable bound volume)
    (h_diff : ∀ᵐ k₁ ∂volume, ∀ t ∈ s, HasDerivAt (fun τ ↦ n k₁ τ) (n' k₁ t) t) :
    HasDerivAt (fun t ↦ f11DiagPairing (fun k₁ ↦ n k₁ t) φ)
      (f11DiagPairing (fun k₁ ↦ n' k₁ t₀) φ) t₀ := by
  have hmul : ∀ᵐ k₁ ∂volume, ∀ t ∈ s,
      HasDerivAt (fun τ ↦ n k₁ τ * φ k₁ k₁) (n' k₁ t * φ k₁ k₁) t := by
    filter_upwards [h_diff] with k₁ hk₁ t ht; exact (hk₁ t ht).mul_const (φ k₁ k₁)
  have ⟨_, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hs hF_meas hF_int hF'_meas h_bound h_bound_int hmul
  have hfn : (fun t ↦ f11DiagPairing (fun k₁ ↦ n k₁ t) φ) =
      (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) • fun t ↦ ∫ k₁ : Vec3, n k₁ t * φ k₁ k₁) := by
    ext t; exact f11DiagPairing_def _ _
  rw [hfn, f11DiagPairing_def]
  exact hderiv.const_smul (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ))

/-- **Evolution equations for `F̂_{1,1}` and `n`**:
reduces both `i ∂_t ⟨F̂_{1,1}(t), φ⟩` and `i (2π)^{3/2} ∫ dk₁ ∂_t n(k₁, t₀) φ(k₁, k₁)`
to `(ε / (2π)³) g22ContractionPairing (Ghat t₀) φ` whenever the `(1, 1)` hierarchy holds under the
`F̂_{2,2}` decomposition. -/
theorem prop3_1_f11_evol {ε : ℝ} {n n' : Vec3 → ℝ → ℂ} {φ : Vec3 → Vec3 → ℂ}
    {Ghat : ℝ → Vec3 → Vec3 → Vec3 → Vec3 → ℂ} {t₀ : ℝ} {s : Set ℝ} {bound : Vec3 → ℝ}
    (hs : s ∈ 𝓝 t₀)
    (hF_meas : ∀ᶠ t in 𝓝 t₀, AEStronglyMeasurable (fun k₁ ↦ n k₁ t * φ k₁ k₁) volume)
    (hF_int : Integrable (fun k₁ ↦ n k₁ t₀ * φ k₁ k₁) volume)
    (hF'_meas : AEStronglyMeasurable (fun k₁ ↦ n' k₁ t₀ * φ k₁ k₁) volume)
    (h_bound : ∀ᵐ k₁ ∂volume, ∀ t ∈ s, ‖n' k₁ t * φ k₁ k₁‖ ≤ bound k₁)
    (h_bound_int : Integrable bound volume)
    (h_diff : ∀ᵐ k₁ ∂volume, ∀ t ∈ s, HasDerivAt (fun τ ↦ n k₁ τ) (n' k₁ t) t)
    (hint_gauss : Integrable (fun p : Vec3 × Vec3 ↦ n p.1 t₀ * n p.2 t₀ * φ p.1 p.1))
    (hevol : Complex.I * deriv (fun t ↦ f11DiagPairing (fun k₁ ↦ n k₁ t) φ) t₀ =
      f11DiagPairing (fun k₁ ↦ n k₁ t₀)
          (fun k₁ ξ₁ ↦ (((1 / 2 : ℝ) * (-‖k₁‖ ^ 2 + ‖ξ₁‖ ^ 2) : ℝ) : ℂ) * φ k₁ ξ₁) +
        ((ε / (2 * Real.pi) ^ (3 : ℕ) : ℝ) : ℂ) *
          f22DecompositionContractionPairing (fun k₁ ↦ n k₁ t₀) (Ghat t₀) φ) :
    Complex.I * deriv (fun t ↦ f11DiagPairing (fun k₁ ↦ n k₁ t) φ) t₀ =
        ((ε / (2 * Real.pi) ^ (3 : ℕ) : ℝ) : ℂ) * g22ContractionPairing (Ghat t₀) φ ∧
      Complex.I * (((2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) •
          ∫ k₁ : Vec3, n' k₁ t₀ * φ k₁ k₁) =
        ((ε / (2 * Real.pi) ^ (3 : ℕ) : ℝ) : ℂ) * g22ContractionPairing (Ghat t₀) φ := by
  have hd := hasDerivAt_f11DiagPairing hs hF_meas hF_int hF'_meas h_bound h_bound_int h_diff
  have hrhs : Complex.I * deriv (fun t ↦ f11DiagPairing (fun k₁ ↦ n k₁ t) φ) t₀ =
      ((ε / (2 * Real.pi) ^ (3 : ℕ) : ℝ) : ℂ) * g22ContractionPairing (Ghat t₀) φ := by
    rw [hevol, prop3_1_dispersion_vanish, zero_add,
      f22DecompositionContractionPairing_eq_g22 (fun k₁ ↦ n k₁ t₀) (Ghat t₀) φ hint_gauss]
  exact ⟨hrhs, by rw [← f11DiagPairing_def, ← hd.deriv]; exact hrhs⟩

/-- **Pointwise vanishing of the `F̂_{2,2}` Gaussian dispersion factor**
on `{k₁ = ξ₁ ∧ k₂ = ξ₂} ∪ {k₁ = ξ₂ ∧ k₂ = ξ₁}`. -/
theorem f22_gaussian_dispersion_vanish_pointwise {k₁ k₂ ξ₁ ξ₂ : Vec3}
    (h : (k₁ = ξ₁ ∧ k₂ = ξ₂) ∨ (k₁ = ξ₂ ∧ k₂ = ξ₁)) :
    (1 / 2 : ℝ) * (-(‖k₁‖ ^ 2 + ‖k₂‖ ^ 2) + (‖ξ₁‖ ^ 2 + ‖ξ₂‖ ^ 2)) = 0 := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> ring

/-- **Distributional vanishing of the `F̂_{2,2}` Gaussian dispersion term**
in both direct and exchanged pairings. -/
theorem f22_gaussian_dispersion_vanish (n : Vec3 → ℂ) (Φ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) :
    f22GaussianDirectPairing n (fun k₁ k₂ ξ₁ ξ₂ ↦
        (((1 / 2 : ℝ) * (-(‖k₁‖ ^ 2 + ‖k₂‖ ^ 2) + (‖ξ₁‖ ^ 2 + ‖ξ₂‖ ^ 2)) : ℝ) : ℂ) *
          Φ k₁ k₂ ξ₁ ξ₂) = 0 ∧
      f22GaussianExchPairing n (fun k₁ k₂ ξ₁ ξ₂ ↦
        (((1 / 2 : ℝ) * (-(‖k₁‖ ^ 2 + ‖k₂‖ ^ 2) + (‖ξ₁‖ ^ 2 + ‖ξ₂‖ ^ 2)) : ℝ) : ℂ) *
          Φ k₁ k₂ ξ₁ ξ₂) = 0 := by
  have h1 : ∀ a b : Vec3, (1 / 2 : ℝ) * (-(‖a‖ ^ 2 + ‖b‖ ^ 2) + (‖a‖ ^ 2 + ‖b‖ ^ 2)) = 0 :=
    fun _ _ ↦ f22_gaussian_dispersion_vanish_pointwise (Or.inl ⟨rfl, rfl⟩)
  have h2 : ∀ a b : Vec3, (1 / 2 : ℝ) * (-(‖a‖ ^ 2 + ‖b‖ ^ 2) + (‖b‖ ^ 2 + ‖a‖ ^ 2)) = 0 :=
    fun _ _ ↦ f22_gaussian_dispersion_vanish_pointwise (Or.inr ⟨rfl, rfl⟩)
  rw [f22GaussianDirectPairing_apply, f22GaussianExchPairing_apply]; simp_rw [h1, h2]; simp

end Proposition31

private lemma integrable_cube_of_integrable {𝕜 : Type*} [RCLike 𝕜] {n : Vec3 → 𝕜}
    (hn : Integrable n) :
    Integrable (fun p : Vec3 × Vec3 × Vec3 ↦ n p.1 * n p.2.1 * n p.2.2) := by
  have hn2 : Integrable (fun q : Vec3 × Vec3 ↦ n q.1 * n q.2) := by
    simpa [Measure.volume_eq_prod, smul_eq_mul] using MeasureTheory.Integrable.smul_prod hn hn
  have hn3 : Integrable (fun p : Vec3 × (Vec3 × Vec3) ↦ n p.1 * (n p.2.1 * n p.2.2)) := by
    simpa [Measure.volume_eq_prod, smul_eq_mul] using MeasureTheory.Integrable.smul_prod hn hn2
  exact hn3.congr (Filter.Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)

private lemma integrable_exp_neg_norm_sq_vec3 :
    Integrable (fun k : Vec3 ↦ Real.exp (-‖k‖ ^ 2)) := by
  refine ((TauCeti.integrable_exp_neg_mul_norm (E := Vec3) volume one_pos).const_mul
    (Real.exp 1)).mono' (by fun_prop) (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (‖k‖ - 1 / 2)])

local instance instIsAddHaarMeasure_vec3 : (volume : Measure Vec3).IsAddHaarMeasure := by
  rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).addHaar_eq_volume]; infer_instance

private lemma isOpenPosMeasure_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X) (ν : Measure Y) [SFinite ν]
    [μ.IsOpenPosMeasure] [ν.IsOpenPosMeasure] : (μ.prod ν).IsOpenPosMeasure :=
  ⟨fun U hUo ⟨⟨x, y⟩, hxy⟩ ↦ by
    obtain ⟨u, v, hu, hv, hxu, hyv, huv⟩ := isOpen_prod_iff.mp hUo x y hxy
    exact ne_of_gt (lt_of_lt_of_le (by
      rw [Measure.prod_prod]
      exact ENNReal.mul_pos (hu.measure_ne_zero μ ⟨x, hxu⟩) (hv.measure_ne_zero ν ⟨y, hyv⟩))
      (measure_mono huv))⟩

local instance instIsOpenPosMeasure_vec3Pair :
    (volume : Measure (Vec3 × Vec3)).IsOpenPosMeasure := by
  rw [Measure.volume_eq_prod]; exact isOpenPosMeasure_prod volume volume

local instance instIsOpenPosMeasure_vec3Triple :
    (volume : Measure (Vec3 × Vec3 × Vec3)).IsOpenPosMeasure := by
  rw [Measure.volume_eq_prod]; exact isOpenPosMeasure_prod volume volume

local instance instIsOpenPosMeasure_vec3Quad :
    (volume : Measure (Vec3 × Vec3 × Vec3 × Vec3)).IsOpenPosMeasure := by
  rw [Measure.volume_eq_prod]; exact isOpenPosMeasure_prod volume volume

/-- **Non-vacuity witness for the `(1, 1)` cumulant contraction closure**:
constructs an explicit Gaussian density `n`, asymmetric test function `φ`, and non-zero
integrable cumulant `Ghat` satisfying all integrability hypotheses of
`prop3_1_rhs_eq_g22_pullback` with a strictly non-zero `g22ContractionPairing`. -/
theorem exists_nonzero_prop3_1_g22_witness (ε : ℝ) (hε : ε ≠ 0) :
    let n : Vec3 → ℂ := fun k ↦ (Real.exp (-‖k‖ ^ 2) : ℂ)
    let φ : Vec3 → Vec3 → ℂ := fun k ξ ↦ (Real.exp (-‖k‖ ^ 2 - 2 * ‖ξ‖ ^ 2) : ℂ)
    let Ghat : Vec3 → Vec3 → Vec3 → Vec3 → ℂ := fun a b c d ↦
      (Real.exp (-‖a‖ ^ 2 - ‖b‖ ^ 2 - ‖c‖ ^ 2 - ‖d‖ ^ 2) : ℂ) *
        (pullbackF22Right φ a b c d - pullbackF22Left φ a b c d)
    Integrable (fun p : Vec3 × Vec3 ↦ n p.1 * n p.2 * φ p.1 p.1) ∧
    Integrable (fun p : Vec3 × Vec3 × Vec3 × Vec3 ↦
      Ghat p.1 p.2.1 p.2.2.1 p.2.2.2 * pullbackF22Right φ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
    Integrable (fun p : Vec3 × Vec3 × Vec3 × Vec3 ↦
      Ghat p.1 p.2.1 p.2.2.1 p.2.2.2 * pullbackF22Left φ p.1 p.2.1 p.2.2.1 p.2.2.2) ∧
    ((ε / (2 * Real.pi) ^ (3 : ℕ) : ℝ) : ℂ) *
        f22DecompositionContractionPairing n Ghat φ =
      ((ε / (2 * Real.pi) ^ (3 : ℕ) : ℝ) : ℂ) * g22ContractionPairing Ghat φ ∧
    ((ε / (2 * Real.pi) ^ (3 : ℕ) : ℝ) : ℂ) * g22ContractionPairing Ghat φ ≠ 0 := by
  intro n φ Ghat
  let gR : Vec3 → ℝ := fun k ↦ Real.exp (-‖k‖ ^ 2)
  let φR : Vec3 → Vec3 → ℝ := fun k ξ ↦ Real.exp (-‖k‖ ^ 2 - 2 * ‖ξ‖ ^ 2)
  have hg1 : ∀ k : Vec3, gR k ≤ 1 := fun k ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖k‖])
  have hφ_nonneg : ∀ k ξ : Vec3, 0 ≤ φR k ξ := fun _ _ ↦ Real.exp_nonneg _
  have hφ_le_one : ∀ k ξ : Vec3, φR k ξ ≤ 1 := fun k ξ ↦
    Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖k‖, sq_nonneg ‖ξ‖])
  have hφ_norm : ∀ k ξ : Vec3, ‖φ k ξ‖ = φR k ξ := fun k ξ ↦ by
    dsimp [φ, φR]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hφ_norm_le : ∀ k ξ : Vec3, ‖φ k ξ‖ ≤ 1 := fun k ξ ↦ (hφ_norm k ξ).symm ▸ hφ_le_one k ξ
  have hnR : Integrable gR := integrable_exp_neg_norm_sq_vec3
  have hn2 : Integrable (fun p : Vec3 × Vec3 ↦ gR p.1 * gR p.2) := by
    simpa [Measure.volume_eq_prod, smul_eq_mul] using MeasureTheory.Integrable.smul_prod hnR hnR
  have hgauss_int : Integrable (fun p : Vec3 × Vec3 ↦ n p.1 * n p.2 * φ p.1 p.1) := by
    refine hn2.mono' (by dsimp [n, φ]; exact (by fun_prop : Continuous _).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p ↦ ?_)
    have hg0 : 0 ≤ gR p.1 * gR p.2 := mul_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)
    rw [norm_mul, norm_mul,
      show ‖n p.1‖ = gR p.1 from by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)],
      show ‖n p.2‖ = gR p.2 from by rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]]
    calc gR p.1 * gR p.2 * ‖φ p.1 p.1‖
      _ ≤ gR p.1 * gR p.2 * 1 := mul_le_mul_of_nonneg_left (hφ_norm_le p.1 p.1) hg0
      _ = gR p.1 * gR p.2 := mul_one _
  have hprod4 : ∀ a b c d : Vec3, 0 ≤ gR a * gR b * gR c * gR d := fun _ _ _ _ ↦ by
    dsimp [gR]; positivity
  have hn4 : Integrable (fun p : Vec3 × Vec3 × Vec3 × Vec3 ↦
      gR p.1 * gR p.2.1 * gR p.2.2.1 * gR p.2.2.2) := by
    have h4' : Integrable (fun p : Vec3 × (Vec3 × Vec3 × Vec3) ↦
        gR p.1 * (gR p.2.1 * gR p.2.2.1 * gR p.2.2.2)) := by
      simpa [Measure.volume_eq_prod, smul_eq_mul] using
        MeasureTheory.Integrable.smul_prod hnR (integrable_cube_of_integrable hnR)
    exact h4'.congr (.of_forall fun _ ↦ by ring)
  have hGhat_eq_prod : ∀ a b c d : Vec3,
      (Real.exp (-‖a‖ ^ 2 - ‖b‖ ^ 2 - ‖c‖ ^ 2 - ‖d‖ ^ 2) : ℂ) =
        ((gR a * gR b * gR c * gR d : ℝ) : ℂ) := fun a b c d ↦ by
    dsimp [gR]
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 2
  have hGhat_norm : ∀ a b c d : Vec3, ‖Ghat a b c d‖ ≤ 2 * (gR a * gR b * gR c * gR d) :=
    fun a b c d ↦ by
      dsimp [Ghat]
      rw [hGhat_eq_prod, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hprod4 a b c d)]
      have hdiff : ‖pullbackF22Right φ a b c d - pullbackF22Left φ a b c d‖ ≤ 2 := by
        calc ‖pullbackF22Right φ a b c d - pullbackF22Left φ a b c d‖
          _ ≤ ‖pullbackF22Right φ a b c d‖ + ‖pullbackF22Left φ a b c d‖ := norm_sub_le _ _
          _ ≤ 1 + 1 := add_le_add (hφ_norm_le _ _) (hφ_norm_le _ _)
          _ = 2 := by norm_num
      nlinarith [hprod4 a b c d]
  have hGR_cont : Continuous (fun p : Vec3 × Vec3 × Vec3 × Vec3 ↦
      Ghat p.1 p.2.1 p.2.2.1 p.2.2.2 * pullbackF22Right φ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    simp only [Ghat, pullbackF22Right, pullbackF22Left, φ]; fun_prop
  have hGL_cont : Continuous (fun p : Vec3 × Vec3 × Vec3 × Vec3 ↦
      Ghat p.1 p.2.1 p.2.2.1 p.2.2.2 * pullbackF22Left φ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    simp only [Ghat, pullbackF22Right, pullbackF22Left, φ]; fun_prop
  have hGR : Integrable (fun p : Vec3 × Vec3 × Vec3 × Vec3 ↦
      Ghat p.1 p.2.1 p.2.2.1 p.2.2.2 * pullbackF22Right φ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    refine (hn4.const_mul 2).mono' hGR_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul]
    calc ‖Ghat p.1 p.2.1 p.2.2.1 p.2.2.2‖ * ‖pullbackF22Right φ p.1 p.2.1 p.2.2.1 p.2.2.2‖
      _ ≤ ‖Ghat p.1 p.2.1 p.2.2.1 p.2.2.2‖ * 1 :=
          mul_le_mul_of_nonneg_left (hφ_norm_le _ _) (norm_nonneg _)
      _ = ‖Ghat p.1 p.2.1 p.2.2.1 p.2.2.2‖ := mul_one _
      _ ≤ 2 * (gR p.1 * gR p.2.1 * gR p.2.2.1 * gR p.2.2.2) := hGhat_norm _ _ _ _
  have hGL : Integrable (fun p : Vec3 × Vec3 × Vec3 × Vec3 ↦
      Ghat p.1 p.2.1 p.2.2.1 p.2.2.2 * pullbackF22Left φ p.1 p.2.1 p.2.2.1 p.2.2.2) := by
    refine (hn4.const_mul 2).mono' hGL_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul]
    calc ‖Ghat p.1 p.2.1 p.2.2.1 p.2.2.2‖ * ‖pullbackF22Left φ p.1 p.2.1 p.2.2.1 p.2.2.2‖
      _ ≤ ‖Ghat p.1 p.2.1 p.2.2.1 p.2.2.2‖ * 1 :=
          mul_le_mul_of_nonneg_left (hφ_norm_le _ _) (norm_nonneg _)
      _ = ‖Ghat p.1 p.2.1 p.2.2.1 p.2.2.2‖ := mul_one _
      _ ≤ 2 * (gR p.1 * gR p.2.1 * gR p.2.2.1 * gR p.2.2.2) := hGhat_norm _ _ _ _
  have hcancel : ((ε / (2 * Real.pi) ^ (3 : ℕ) : ℝ) : ℂ) *
        f22DecompositionContractionPairing n Ghat φ =
      ((ε / (2 * Real.pi) ^ (3 : ℕ) : ℝ) : ℂ) * g22ContractionPairing Ghat φ := by
    rw [f22DecompositionContractionPairing_eq_g22 n Ghat φ hgauss_int]
  refine ⟨hgauss_int, hGR, hGL, hcancel, ?_⟩
  let F : Vec3 × Vec3 × Vec3 × Vec3 → ℝ := fun p ↦
    (gR p.1 * gR p.2.1 * gR p.2.2.1 * gR p.2.2.2) *
      (φR p.1 (p.2.2.1 - p.2.1 + p.2.2.2) - φR (p.1 + p.2.1 - p.2.2.2) p.2.2.1) ^ 2
  have hF_eq : ∀ a b c d : Vec3,
      Ghat a b c d * pullbackF22Right φ a b c d - Ghat a b c d * pullbackF22Left φ a b c d =
        ((F (a, b, c, d) : ℝ) : ℂ) := fun a b c d ↦ by
    have hpR : pullbackF22Right φ a b c d = ((φR a (c - b + d) : ℝ) : ℂ) := rfl
    have hpL : pullbackF22Left φ a b c d = ((φR (a + b - d) c : ℝ) : ℂ) := rfl
    dsimp only [Ghat, F]
    rw [hGhat_eq_prod, hpR, hpL]
    push_cast; ring
  have hF_int_c : Integrable (fun p : Vec3 × Vec3 × Vec3 × Vec3 ↦ ((F p : ℝ) : ℂ)) :=
    (hGR.sub hGL).congr (.of_forall fun p ↦ hF_eq p.1 p.2.1 p.2.2.1 p.2.2.2)
  have hF_int : Integrable F := by simpa using Complex.reCLM.integrable_comp hF_int_c
  have hF_cont : Continuous F := by dsimp [F, gR, φR]; fun_prop
  have hF_nonneg : 0 ≤ F := fun p ↦
    mul_nonneg (hprod4 p.1 p.2.1 p.2.2.1 p.2.2.2) (sq_nonneg _)
  let e₀ : Vec3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hF_nz : F (0, 0, 0, e₀) ≠ 0 := by
    have hdiff_ne : φR 0 ((0 : Vec3) - 0 + e₀) - φR ((0 : Vec3) + 0 - e₀) 0 ≠ 0 := by
      simp only [φR, add_zero, sub_zero, zero_add, zero_sub, norm_zero, norm_neg, he₀_norm]
      exact sub_ne_zero.mpr (ne_of_lt (Real.exp_lt_exp.mpr (by norm_num)))
    exact ne_of_gt (mul_pos (by dsimp [gR]; positivity) (sq_pos_of_ne_zero hdiff_ne))
  have hI_pos : 0 < ∫ p : Vec3 × Vec3 × Vec3 × Vec3, F p :=
    MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hF_cont hF_int hF_nonneg hF_nz
  have hpair_eq : g22ContractionPairing Ghat φ =
      ((∫ p : Vec3 × Vec3 × Vec3 × Vec3, F p : ℝ) : ℂ) := by
    rw [g22ContractionPairing_eq_pullback Ghat φ hGR hGL,
      integral_quad_eq_prod _ hGR, integral_quad_eq_prod _ hGL,
      ← MeasureTheory.integral_sub hGR hGL]
    refine (MeasureTheory.integral_congr_ae (.of_forall fun p ↦ ?_)).trans integral_ofReal
    exact hF_eq p.1 p.2.1 p.2.2.1 p.2.2.2
  rw [hpair_eq, ← Complex.ofReal_mul]
  have hpref_ne : ε / (2 * Real.pi) ^ (3 : ℕ) ≠ 0 :=
    div_ne_zero hε (pow_ne_zero 3 (by positivity))
  exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hpref_ne hI_pos.ne')


end Papers.arxiv_2605_02540
