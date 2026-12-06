module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
M. Escobedo, J. J. L. Velázquez, "On the onset of correlations in Wave Turbulence close to
singularities", arXiv:2605.02540 (v1), https://arxiv.org/abs/2605.02540. Original paper
copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2605_02540.Closure

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Six-Permutation Closure of `F̂_{3,3}` and Cubic Collision Source `Ξ̃`

Formalizes Section 3.2 of M. Escobedo and J. J. L. Velázquez, *On the onset of correlations in
Wave Turbulence close to singularities* (`arXiv:2605.02540v1`), continuing `Closure.lean`:
- **Six-permutation contraction (`\label{F3fact}`, `\label{T2E1}`–`\label{T2E4}`)**: `Equiv.Perm
  (Fin 3)` pairing `f33FactPairing` linked to
  `gaussianInitCorrDiag_three`, algebraic contraction sums `pullbackC1_sum`–`pullbackC4_sum`,
  evaluations `f33Contraction1_eval`–`f33Contraction4_eval`, `prop3_2_integral_identity`, and
  `prop3_2_xiTilde`;
- **Integrability discharge & witness**: `prop3_2_integrable_bundle_of_bounded`,
  `prop3_2_integral_identity_of_bounded_integrable`, `prop3_2_xiTilde_of_bounded_integrable`,
  `prop3_2_prefactor_discrepancy`, and nonzero witness `exists_nonzero_prop3_2_xiTilde`.

## Main declarations

- `sum_perm_fin3_apply`, `gaussianInitCorrDiag_three`, `f33FactPairing`, `f33FactPairing_eq_six_sum`
- `pullbackC1`, `pullbackC2`, `pullbackC3`, `pullbackC4`
- `f33Contraction1`, `f33Contraction2`, `f33Contraction3`, `f33Contraction4`
- `f33Contraction1_eval`, `f33Contraction2_eval`, `f33Contraction3_eval`, `f33Contraction4_eval`
- `prop3_2_integral_identity`, `prop3_2_xiTilde`, `prop3_2_integrable_bundle_of_bounded`
- `prop3_2_integral_identity_of_bounded_integrable`, `prop3_2_xiTilde_of_bounded_integrable`
- `prop3_2_prefactor_discrepancy`, `exists_nonzero_prop3_2_xiTilde`

## Source correspondence & errata

- `PaperHierarchies4CC_copia_5.tex`, Section 3.2 (lines 1255–2107).
- Section 3.2, Proposition 3.2 (line 1293) and `\label{S4E7}` (line 2129): `Ξ` in `\label{S3E4B}`
  carries `ε / (2π)³`, giving `Ξ̃ = 2 (2π)^{3/2} ε […] δ`, whereas `\label{S4E6}` writes the
  unscaled `2 (2π)^{9/2}` and `\label{S4E7}` omits `(2π)⁻³` (`prop3_2_prefactor_discrepancy`).
-/

public section

namespace Papers.arxiv_2605_02540

open Filter MeasureTheory Set Topology
open scoped BigOperators

section ContractionHelpers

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


private lemma integral_triple_congr {f g : Vec3 → Vec3 → Vec3 → ℂ}
    (h : ∀ a b c : Vec3, f a b c = g a b c) :
    (∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, f a b c) =
      ∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, g a b c := by simp_rw [h]

end ContractionHelpers


/-! ### Proposition 3.2: Exact 6-permutation contraction of `F̂_{3,3}` -/

section Proposition32

private lemma univ_perm_fin3 :
    (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
      {1, Equiv.swap 1 2, Equiv.swap 0 1, Equiv.swap 0 1 * Equiv.swap 1 2,
       Equiv.swap 0 1 * Equiv.swap 0 2, Equiv.swap 0 2} := by decide

/-- Summing `f (![k₁, k₂, k₃] (σ 0)) (![k₁, k₂, k₃] (σ 1)) (![k₁, k₂, k₃] (σ 2))` over
`σ : Equiv.Perm (Fin 3)` yields the 6-term permutation expansion. -/
theorem sum_perm_fin3_apply {M : Type*} [AddCommMonoid M]
    (f : Vec3 → Vec3 → Vec3 → M) (k₁ k₂ k₃ : Vec3) :
    (∑ σ : Equiv.Perm (Fin 3),
        f (![k₁, k₂, k₃] (σ 0)) (![k₁, k₂, k₃] (σ 1)) (![k₁, k₂, k₃] (σ 2))) =
      f k₁ k₂ k₃ + f k₁ k₃ k₂ + f k₂ k₁ k₃ + f k₂ k₃ k₁ + f k₃ k₁ k₂ + f k₃ k₂ k₁ := by
  rw [univ_perm_fin3, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]
  simp only [Equiv.Perm.coe_one, id_eq, Equiv.Perm.coe_mul, Function.comp_apply,
    Equiv.swap_apply_def, Fin.isValue, ↓reduceIte, one_ne_zero,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 1 by decide, show (0 : Fin 3) ≠ 2 by decide,
    show (1 : Fin 3) ≠ 2 by decide,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  abel

/-- Explicit `(3, 3)` expansion of `gaussianInitCorrDiag`. -/
theorem gaussianInitCorrDiag_three (N₀ : Vec3 → ℝ) (x y : Fin 3 → Vec3) :
    gaussianInitCorrDiag N₀ 3 x y =
      (N₀ (x 0 - y 0) : ℂ) * (N₀ (x 1 - y 1) : ℂ) * (N₀ (x 2 - y 2) : ℂ) +
      (N₀ (x 0 - y 0) : ℂ) * (N₀ (x 1 - y 2) : ℂ) * (N₀ (x 2 - y 1) : ℂ) +
      (N₀ (x 0 - y 1) : ℂ) * (N₀ (x 1 - y 0) : ℂ) * (N₀ (x 2 - y 2) : ℂ) +
      (N₀ (x 0 - y 1) : ℂ) * (N₀ (x 1 - y 2) : ℂ) * (N₀ (x 2 - y 0) : ℂ) +
      (N₀ (x 0 - y 2) : ℂ) * (N₀ (x 1 - y 0) : ℂ) * (N₀ (x 2 - y 1) : ℂ) +
      (N₀ (x 0 - y 2) : ℂ) * (N₀ (x 1 - y 1) : ℂ) * (N₀ (x 2 - y 0) : ℂ) := by
  have hy : ∀ j : Fin 3, ![y 0, y 1, y 2] j = y j := fun j ↦ by fin_cases j <;> simp
  rw [gaussianInitCorrDiag_def]
  simp_rw [show ∀ σ : Equiv.Perm (Fin 3), (∏ j : Fin 3, (N₀ (x j - y (σ j)) : ℂ)) =
      (N₀ (x 0 - ![y 0, y 1, y 2] (σ 0)) : ℂ) * (N₀ (x 1 - ![y 0, y 1, y 2] (σ 1)) : ℂ) *
        (N₀ (x 2 - ![y 0, y 1, y 2] (σ 2)) : ℂ) from fun _ ↦ by
          rw [Fin.prod_univ_three, hy, hy, hy]]
  simpa [hy] using sum_perm_fin3_apply
    (fun b₀ b₁ b₂ ↦ (N₀ (x 0 - b₀) : ℂ) * (N₀ (x 1 - b₁) : ℂ) * (N₀ (x 2 - b₂) : ℂ))
    (y 0) (y 1) (y 2)

/-- Distributional pairing of the 6-permutation Gaussian factorization of
`F̂_{3,3}` against a 6-variable test kernel `Ψ` via `Equiv.Perm (Fin 3)`. -/
noncomputable def f33FactPairing (n : Vec3 → ℂ)
    (Ψ : Vec3 → Vec3 → Vec3 → Vec3 → Vec3 → Vec3 → ℂ) : ℂ :=
  ((2 * Real.pi) ^ ((9 : ℝ) / 2) : ℝ) • ∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ k₃ : Vec3,
    n k₁ * n k₂ * n k₃ * ∑ σ : Equiv.Perm (Fin 3),
      Ψ k₁ k₂ k₃ (![k₁, k₂, k₃] (σ 0)) (![k₁, k₂, k₃] (σ 1)) (![k₁, k₂, k₃] (σ 2))

/-- Unfolding lemma for `f33FactPairing`. -/
theorem f33FactPairing_def (n : Vec3 → ℂ) (Ψ : Vec3 → Vec3 → Vec3 → Vec3 → Vec3 → Vec3 → ℂ) :
    f33FactPairing n Ψ =
      ((2 * Real.pi) ^ ((9 : ℝ) / 2) : ℝ) • ∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ k₃ : Vec3,
        n k₁ * n k₂ * n k₃ * ∑ σ : Equiv.Perm (Fin 3),
          Ψ k₁ k₂ k₃ (![k₁, k₂, k₃] (σ 0)) (![k₁, k₂, k₃] (σ 1)) (![k₁, k₂, k₃] (σ 2)) := by
  rw [f33FactPairing]

@[simp, grind =]
theorem f33FactPairing_apply (n : Vec3 → ℂ) (Ψ : Vec3 → Vec3 → Vec3 → Vec3 → Vec3 → Vec3 → ℂ) :
    f33FactPairing n Ψ =
      ((2 * Real.pi) ^ ((9 : ℝ) / 2) : ℝ) • ∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ k₃ : Vec3,
        n k₁ * n k₂ * n k₃ * ∑ σ : Equiv.Perm (Fin 3),
          Ψ k₁ k₂ k₃ (![k₁, k₂, k₃] (σ 0)) (![k₁, k₂, k₃] (σ 1)) (![k₁, k₂, k₃] (σ 2)) := by
  rw [f33FactPairing]

/-- Explicit 6-term expansion of `f33FactPairing`. -/
theorem f33FactPairing_eq_six_sum (n : Vec3 → ℂ)
    (Ψ : Vec3 → Vec3 → Vec3 → Vec3 → Vec3 → Vec3 → ℂ) :
    f33FactPairing n Ψ =
      ((2 * Real.pi) ^ ((9 : ℝ) / 2) : ℝ) • ∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ k₃ : Vec3,
        n k₁ * n k₂ * n k₃ * (Ψ k₁ k₂ k₃ k₁ k₂ k₃ + Ψ k₁ k₂ k₃ k₁ k₃ k₂ +
          Ψ k₁ k₂ k₃ k₂ k₁ k₃ + Ψ k₁ k₂ k₃ k₂ k₃ k₁ +
          Ψ k₁ k₂ k₃ k₃ k₁ k₂ + Ψ k₁ k₂ k₃ k₃ k₂ k₁) := by
  rw [f33FactPairing_def]; congr 1
  exact integral_triple_congr fun k₁ k₂ k₃ ↦ by rw [sum_perm_fin3_apply (Ψ k₁ k₂ k₃) k₁ k₂ k₃]

/-- Pullback kernel for the first contraction `ψ(a₁, a₂, b₁ - a₃ + b₃, b₂)`. -/
def pullbackC1 (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (a₁ a₂ a₃ b₁ b₂ b₃ : Vec3) : ℂ :=
  ψ a₁ a₂ (b₁ - a₃ + b₃) b₂

@[simp, grind =]
theorem pullbackC1_apply (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (a₁ a₂ a₃ b₁ b₂ b₃ : Vec3) :
    pullbackC1 ψ a₁ a₂ a₃ b₁ b₂ b₃ = ψ a₁ a₂ (b₁ - a₃ + b₃) b₂ := by rw [pullbackC1]

/-- Pullback kernel for the second contraction `ψ(a₁ + a₃ - b₃, a₂, b₁, b₂)`. -/
def pullbackC2 (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (a₁ a₂ a₃ b₁ b₂ b₃ : Vec3) : ℂ :=
  ψ (a₁ + a₃ - b₃) a₂ b₁ b₂

@[simp, grind =]
theorem pullbackC2_apply (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (a₁ a₂ a₃ b₁ b₂ b₃ : Vec3) :
    pullbackC2 ψ a₁ a₂ a₃ b₁ b₂ b₃ = ψ (a₁ + a₃ - b₃) a₂ b₁ b₂ := by rw [pullbackC2]

/-- Pullback kernel for the third contraction `ψ(a₁, a₂, b₁, b₂ - a₃ + b₃)`. -/
def pullbackC3 (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (a₁ a₂ a₃ b₁ b₂ b₃ : Vec3) : ℂ :=
  ψ a₁ a₂ b₁ (b₂ - a₃ + b₃)

@[simp, grind =]
theorem pullbackC3_apply (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (a₁ a₂ a₃ b₁ b₂ b₃ : Vec3) :
    pullbackC3 ψ a₁ a₂ a₃ b₁ b₂ b₃ = ψ a₁ a₂ b₁ (b₂ - a₃ + b₃) := by rw [pullbackC3]

/-- Pullback kernel for the fourth contraction `ψ(a₁, a₂ + a₃ - b₃, b₁, b₂)`. -/
def pullbackC4 (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (a₁ a₂ a₃ b₁ b₂ b₃ : Vec3) : ℂ :=
  ψ a₁ (a₂ + a₃ - b₃) b₁ b₂

@[simp, grind =]
theorem pullbackC4_apply (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (a₁ a₂ a₃ b₁ b₂ b₃ : Vec3) :
    pullbackC4 ψ a₁ a₂ a₃ b₁ b₂ b₃ = ψ a₁ (a₂ + a₃ - b₃) b₁ b₂ := by rw [pullbackC4]

/-- First contraction evaluated on a test function `ψ`. -/
noncomputable def f33Contraction1 (n : Vec3 → ℂ) (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) : ℂ :=
  f33FactPairing n (pullbackC1 ψ)

/-- Unfolding lemma for `f33Contraction1`. -/
theorem f33Contraction1_def (n : Vec3 → ℂ) (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) :
    f33Contraction1 n ψ = f33FactPairing n (pullbackC1 ψ) := by rw [f33Contraction1]

@[simp, grind =]
theorem f33Contraction1_apply (n : Vec3 → ℂ) (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) :
    f33Contraction1 n ψ = f33FactPairing n (pullbackC1 ψ) := by rw [f33Contraction1]

/-- Second contraction evaluated on a test function `ψ`. -/
noncomputable def f33Contraction2 (n : Vec3 → ℂ) (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) : ℂ :=
  f33FactPairing n (pullbackC2 ψ)

/-- Unfolding lemma for `f33Contraction2`. -/
theorem f33Contraction2_def (n : Vec3 → ℂ) (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) :
    f33Contraction2 n ψ = f33FactPairing n (pullbackC2 ψ) := by rw [f33Contraction2]

@[simp, grind =]
theorem f33Contraction2_apply (n : Vec3 → ℂ) (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) :
    f33Contraction2 n ψ = f33FactPairing n (pullbackC2 ψ) := by rw [f33Contraction2]

/-- Third contraction evaluated on a test function `ψ`. -/
noncomputable def f33Contraction3 (n : Vec3 → ℂ) (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) : ℂ :=
  f33FactPairing n (pullbackC3 ψ)

/-- Unfolding lemma for `f33Contraction3`. -/
theorem f33Contraction3_def (n : Vec3 → ℂ) (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) :
    f33Contraction3 n ψ = f33FactPairing n (pullbackC3 ψ) := by rw [f33Contraction3]

@[simp, grind =]
theorem f33Contraction3_apply (n : Vec3 → ℂ) (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) :
    f33Contraction3 n ψ = f33FactPairing n (pullbackC3 ψ) := by rw [f33Contraction3]

/-- Fourth contraction evaluated on a test function `ψ`. -/
noncomputable def f33Contraction4 (n : Vec3 → ℂ) (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) : ℂ :=
  f33FactPairing n (pullbackC4 ψ)

/-- Unfolding lemma for `f33Contraction4`. -/
theorem f33Contraction4_def (n : Vec3 → ℂ) (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) :
    f33Contraction4 n ψ = f33FactPairing n (pullbackC4 ψ) := by rw [f33Contraction4]

@[simp, grind =]
theorem f33Contraction4_apply (n : Vec3 → ℂ) (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) :
    f33Contraction4 n ψ = f33FactPairing n (pullbackC4 ψ) := by rw [f33Contraction4]

/-- Exact algebraic reduction of the six permutations in the first contraction. -/
theorem pullbackC1_sum (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (k₁ k₂ k₃ : Vec3) :
    pullbackC1 ψ k₁ k₂ k₃ k₁ k₂ k₃ + pullbackC1 ψ k₁ k₂ k₃ k₁ k₃ k₂ +
    pullbackC1 ψ k₁ k₂ k₃ k₂ k₁ k₃ + pullbackC1 ψ k₁ k₂ k₃ k₂ k₃ k₁ +
    pullbackC1 ψ k₁ k₂ k₃ k₃ k₁ k₂ + pullbackC1 ψ k₁ k₂ k₃ k₃ k₂ k₁ =
      2 * (ψ k₁ k₂ k₁ k₂ + ψ k₁ k₂ k₂ k₁ + ψ k₁ k₂ (k₁ + k₂ - k₃) k₃) := by
  simp only [pullbackC1_apply, sub_add_cancel]
  rw [show k₁ - k₃ + k₂ = k₁ + k₂ - k₃ by abel, show k₂ - k₃ + k₁ = k₁ + k₂ - k₃ by abel,
    show k₃ - k₃ + k₂ = k₂ by abel, show k₃ - k₃ + k₁ = k₁ by abel]; ring

/-- Exact algebraic reduction of the six permutations in the third contraction. -/
theorem pullbackC3_sum (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (k₁ k₂ k₃ : Vec3) :
    pullbackC3 ψ k₁ k₂ k₃ k₁ k₂ k₃ + pullbackC3 ψ k₁ k₂ k₃ k₁ k₃ k₂ +
    pullbackC3 ψ k₁ k₂ k₃ k₂ k₁ k₃ + pullbackC3 ψ k₁ k₂ k₃ k₂ k₃ k₁ +
    pullbackC3 ψ k₁ k₂ k₃ k₃ k₁ k₂ + pullbackC3 ψ k₁ k₂ k₃ k₃ k₂ k₁ =
      2 * (ψ k₁ k₂ k₁ k₂ + ψ k₁ k₂ k₂ k₁ + ψ k₁ k₂ k₃ (k₁ + k₂ - k₃)) := by
  simp only [pullbackC3_apply, sub_add_cancel]
  rw [show k₁ - k₃ + k₂ = k₁ + k₂ - k₃ by abel, show k₂ - k₃ + k₁ = k₁ + k₂ - k₃ by abel,
    show k₃ - k₃ + k₂ = k₂ by abel, show k₃ - k₃ + k₁ = k₁ by abel]; ring

/-- Exact algebraic reduction of the six permutations in the second contraction. -/
theorem pullbackC2_sum (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (k₁ k₂ k₃ : Vec3) :
    pullbackC2 ψ k₁ k₂ k₃ k₁ k₂ k₃ + pullbackC2 ψ k₁ k₂ k₃ k₁ k₃ k₂ +
    pullbackC2 ψ k₁ k₂ k₃ k₂ k₁ k₃ + pullbackC2 ψ k₁ k₂ k₃ k₂ k₃ k₁ +
    pullbackC2 ψ k₁ k₂ k₃ k₃ k₁ k₂ + pullbackC2 ψ k₁ k₂ k₃ k₃ k₂ k₁ =
      (ψ k₁ k₂ k₁ k₂ + ψ k₃ k₂ k₃ k₂) + (ψ k₁ k₂ k₂ k₁ + ψ k₃ k₂ k₂ k₃) +
        (ψ (k₁ + k₃ - k₂) k₂ k₁ k₃ + ψ (k₁ + k₃ - k₂) k₂ k₃ k₁) := by
  simp only [pullbackC2_apply, add_sub_cancel_right]
  rw [show k₁ + k₃ - k₁ = k₃ by abel]; ring

/-- Exact algebraic reduction of the six permutations in the fourth contraction. -/
theorem pullbackC4_sum (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (k₁ k₂ k₃ : Vec3) :
    pullbackC4 ψ k₁ k₂ k₃ k₁ k₂ k₃ + pullbackC4 ψ k₁ k₂ k₃ k₁ k₃ k₂ +
    pullbackC4 ψ k₁ k₂ k₃ k₂ k₁ k₃ + pullbackC4 ψ k₁ k₂ k₃ k₂ k₃ k₁ +
    pullbackC4 ψ k₁ k₂ k₃ k₃ k₁ k₂ + pullbackC4 ψ k₁ k₂ k₃ k₃ k₂ k₁ =
      (ψ k₁ k₂ k₁ k₂ + ψ k₁ k₃ k₁ k₃) + (ψ k₁ k₂ k₂ k₁ + ψ k₁ k₃ k₃ k₁) +
        (ψ k₁ (k₂ + k₃ - k₁) k₂ k₃ + ψ k₁ (k₂ + k₃ - k₁) k₃ k₂) := by
  simp only [pullbackC4_apply, add_sub_cancel_right]
  rw [show k₂ + k₃ - k₂ = k₃ by abel]; ring

private lemma triple_integral_swap13 (f : Vec3 → Vec3 → Vec3 → ℂ)
    (hf : Integrable (fun p : Vec3 × Vec3 × Vec3 ↦ f p.1 p.2.1 p.2.2)) :
    (∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, f c b a) =
      ∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, f a b c := by
  have he_apply : ∀ p : Vec3 × Vec3 × Vec3, equivSwap13 p = (p.2.2, p.2.1, p.1) :=
    fun ⟨_, _, _⟩ ↦ rfl
  have hf_comp : Integrable (fun p : Vec3 × Vec3 × Vec3 ↦ f p.2.2 p.2.1 p.1) :=
    ((measurePreserving_equivSwap13.integrable_comp_emb
      equivSwap13.measurableEmbedding).mpr hf).congr
      (Filter.Eventually.of_forall fun p ↦ by simp [Function.comp_apply, he_apply])
  rw [integral_triple_eq_prod (fun a b c ↦ f c b a) hf_comp, integral_triple_eq_prod f hf]
  simpa [he_apply] using measurePreserving_equivSwap13.integral_comp'
    (g := fun p : Vec3 × Vec3 × Vec3 ↦ f p.1 p.2.1 p.2.2)

private lemma triple_integral_swap23 (f : Vec3 → Vec3 → Vec3 → ℂ)
    (hf : Integrable (fun p : Vec3 × Vec3 × Vec3 ↦ f p.1 p.2.1 p.2.2)) :
    (∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, f a c b) =
      ∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, f a b c := by
  have hf' : Integrable (fun p : Vec3 × Vec3 × Vec3 ↦ f p.1 p.2.1 p.2.2)
      ((volume : Measure Vec3).prod (volume : Measure (Vec3 × Vec3))) := by
    simpa [Measure.volume_eq_prod] using hf
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hf'.prod_right_ae] with a ha
  have ha' : Integrable (fun q : Vec3 × Vec3 ↦ f a q.1 q.2)
      ((volume : Measure Vec3).prod (volume : Measure Vec3)) := by
    simpa [Measure.volume_eq_prod] using ha
  exact (MeasureTheory.integral_integral_swap ha').symm

private lemma triple_integral_shift_c3 (f : Vec3 → Vec3 → Vec3 → ℂ) :
    (∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ k₃ : Vec3, f k₁ k₂ (k₁ + k₂ - k₃)) =
      ∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ ξ₁ : Vec3, f k₁ k₂ ξ₁ :=
  MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k₁ ↦
    MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun k₂ ↦
      MeasureTheory.integral_sub_left_eq_self (f k₁ k₂) volume (k₁ + k₂)))

private lemma triple_integral_shift_c2 (g : Vec3 → Vec3 → Vec3 → ℂ)
    (hg : Integrable (fun p : Vec3 × Vec3 × Vec3 ↦ g p.1 p.2.1 p.2.2)) :
    (∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, g (a + c - b) b a) =
      ∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ ξ₁ : Vec3, g k₁ k₂ ξ₁ := by
  have hshift_c : ∀ a b : Vec3, (∫ c : Vec3, g (a + c - b) b a) = ∫ k₁ : Vec3, g k₁ b a := by
    intro a b
    rw [show (fun c : Vec3 ↦ g (a + c - b) b a) = fun c : Vec3 ↦ g (c + (a - b)) b a by
      ext c; congr 1; abel]
    exact MeasureTheory.integral_add_right_eq_self (fun k₁ ↦ g k₁ b a) (a - b)
  simp_rw [hshift_c]; exact triple_integral_swap13 g hg

private lemma triple_integral_shift_c4 (g : Vec3 → Vec3 → Vec3 → ℂ)
    (hg : Integrable (fun p : Vec3 × Vec3 × Vec3 ↦ g p.1 p.2.1 p.2.2)) :
    (∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, g a (b + c - a) b) =
      ∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ ξ₁ : Vec3, g k₁ k₂ ξ₁ := by
  have hshift_c : ∀ a b : Vec3, (∫ c : Vec3, g a (b + c - a) b) = ∫ k₂ : Vec3, g a k₂ b := by
    intro a b
    rw [show (fun c : Vec3 ↦ g a (b + c - a) b) = fun c : Vec3 ↦ g a (c + (b - a)) b by
      ext c; congr 1; abel]
    exact MeasureTheory.integral_add_right_eq_self (fun k₂ ↦ g a k₂ b) (b - a)
  simp_rw [hshift_c]; exact triple_integral_swap23 g hg

private lemma integrable_triple_add {f g : Vec3 → Vec3 → Vec3 → ℂ}
    (hf : Integrable (fun p : Vec3 × Vec3 × Vec3 ↦ f p.1 p.2.1 p.2.2))
    (hg : Integrable (fun p : Vec3 × Vec3 × Vec3 ↦ g p.1 p.2.1 p.2.2)) :
    (∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, (f a b c + g a b c)) =
      (∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, f a b c) +
      (∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, g a b c) := by
  rw [integral_triple_eq_prod (fun a b c ↦ f a b c + g a b c) (hf.add hg),
    integral_triple_eq_prod f hf, integral_triple_eq_prod g hg]
  exact MeasureTheory.integral_add hf hg

/-- Evaluation of `f33Contraction1` on `n` and `ψ`. -/
theorem f33Contraction1_eval (n : Vec3 → ℂ) (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ)
    (h1 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦ n p.1 * n p.2.1 * n p.2.2 * ψ p.1 p.2.1 p.1 p.2.1)
    (h2 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦ n p.1 * n p.2.1 * n p.2.2 * ψ p.1 p.2.1 p.2.1 p.1)
    (h3 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ p.1 p.2.1 (p.1 + p.2.1 - p.2.2) p.2.2) :
    f33Contraction1 n ψ =
      ((2 * Real.pi) ^ ((9 : ℝ) / 2) : ℝ) •
        (2 * ((∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, n a * n b * n c * ψ a b a b) +
          (∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, n a * n b * n c * ψ a b b a) +
          (∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ ξ₁ : Vec3,
            n k₁ * n k₂ * n (k₁ + k₂ - ξ₁) * ψ k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁)))) := by
  rw [f33Contraction1_def, f33FactPairing_eq_six_sum]; congr 1; simp_rw [pullbackC1_sum]
  simp_rw [show ∀ k₁ k₂ k₃ : Vec3,
      n k₁ * n k₂ * n k₃ * (2 * (ψ k₁ k₂ k₁ k₂ + ψ k₁ k₂ k₂ k₁ + ψ k₁ k₂ (k₁ + k₂ - k₃) k₃)) =
        2 * (n k₁ * n k₂ * n k₃ * ψ k₁ k₂ k₁ k₂ + n k₁ * n k₂ * n k₃ * ψ k₁ k₂ k₂ k₁ +
          n k₁ * n k₂ * n k₃ * ψ k₁ k₂ (k₁ + k₂ - k₃) k₃) from fun _ _ _ ↦ by ring,
    MeasureTheory.integral_const_mul]; congr 1
  rw [integrable_triple_add (h1.add h2) h3, integrable_triple_add h1 h2]; congr 1
  have htmp := triple_integral_shift_c3
    (fun k₁ k₂ ξ₁ ↦ n k₁ * n k₂ * n (k₁ + k₂ - ξ₁) * ψ k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁))
  simpa [show ∀ k₁ k₂ k₃ : Vec3, k₁ + k₂ - (k₁ + k₂ - k₃) = k₃ from fun _ _ _ ↦ by abel] using htmp

/-- Evaluation of `f33Contraction2` on `n` and `ψ`. -/
theorem f33Contraction2_eval (n : Vec3 → ℂ) (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ)
    (h1 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦ n p.1 * n p.2.1 * n p.2.2 * ψ p.1 p.2.1 p.1 p.2.1)
    (h2 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦ n p.1 * n p.2.1 * n p.2.2 * ψ p.1 p.2.1 p.2.1 p.1)
    (h5 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ (p.1 + p.2.2 - p.2.1) p.2.1 p.1 p.2.2)
    (h6 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ (p.1 + p.2.2 - p.2.1) p.2.1 p.2.2 p.1)
    (hB : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.2.1 * n p.2.2 * n (p.1 + p.2.1 - p.2.2) * ψ p.1 p.2.1 p.2.2 (p.1 + p.2.1 - p.2.2)) :
    f33Contraction2 n ψ =
      ((2 * Real.pi) ^ ((9 : ℝ) / 2) : ℝ) •
        (2 * ((∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, n a * n b * n c * ψ a b a b) +
          (∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, n a * n b * n c * ψ a b b a) +
          (∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ ξ₁ : Vec3,
            n k₂ * n ξ₁ * n (k₁ + k₂ - ξ₁) * ψ k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁)))) := by
  have he13 : ∀ p : Vec3 × Vec3 × Vec3, equivSwap13 p = (p.2.2, p.2.1, p.1) := fun ⟨_, _, _⟩ ↦ rfl
  have h1_s13 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ p.2.2 p.2.1 p.2.2 p.2.1 :=
    ((measurePreserving_equivSwap13.integrable_comp_emb equivSwap13.measurableEmbedding).mpr
      h1).congr (Filter.Eventually.of_forall fun ⟨_, _, _⟩ ↦ by
        simp only [Function.comp_apply, he13]; ring)
  have h2_s13 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ p.2.2 p.2.1 p.2.1 p.2.2 :=
    ((measurePreserving_equivSwap13.integrable_comp_emb equivSwap13.measurableEmbedding).mpr
      h2).congr (Filter.Eventually.of_forall fun ⟨_, _, _⟩ ↦ by
        simp only [Function.comp_apply, he13]; ring)
  rw [f33Contraction2_def, f33FactPairing_eq_six_sum]; congr 1; simp_rw [pullbackC2_sum]
  simp_rw [show ∀ k₁ k₂ k₃ : Vec3,
      n k₁ * n k₂ * n k₃ * ((ψ k₁ k₂ k₁ k₂ + ψ k₃ k₂ k₃ k₂) + (ψ k₁ k₂ k₂ k₁ + ψ k₃ k₂ k₂ k₃) +
        (ψ (k₁ + k₃ - k₂) k₂ k₁ k₃ + ψ (k₁ + k₃ - k₂) k₂ k₃ k₁)) =
      ((n k₁ * n k₂ * n k₃ * ψ k₁ k₂ k₁ k₂ + n k₁ * n k₂ * n k₃ * ψ k₃ k₂ k₃ k₂) +
        (n k₁ * n k₂ * n k₃ * ψ k₁ k₂ k₂ k₁ + n k₁ * n k₂ * n k₃ * ψ k₃ k₂ k₂ k₃)) +
        (n k₁ * n k₂ * n k₃ * ψ (k₁ + k₃ - k₂) k₂ k₁ k₃ +
          n k₁ * n k₂ * n k₃ * ψ (k₁ + k₃ - k₂) k₂ k₃ k₁) from fun _ _ _ ↦ by ring]
  rw [integrable_triple_add ((h1.add h1_s13).add (h2.add h2_s13)) (h5.add h6),
    integrable_triple_add (h1.add h1_s13) (h2.add h2_s13),
    integrable_triple_add h1 h1_s13, integrable_triple_add h2 h2_s13, integrable_triple_add h5 h6]
  have hD1' := (integral_triple_congr fun a b c ↦
    (show n a * n b * n c * ψ c b c b = n c * n b * n a * ψ c b c b by ring)).trans
    (triple_integral_swap13 (fun a b c ↦ n a * n b * n c * ψ a b a b) h1)
  have hD2' := (integral_triple_congr fun a b c ↦
    (show n a * n b * n c * ψ c b b c = n c * n b * n a * ψ c b b c by ring)).trans
    (triple_integral_swap13 (fun a b c ↦ n a * n b * n c * ψ a b b a) h2)
  have hM3a : (∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, n a * n b * n c * ψ (a + c - b) b a c) =
      ∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ ξ₁ : Vec3,
        n k₂ * n ξ₁ * n (k₁ + k₂ - ξ₁) * ψ k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁) := by
    rw [← triple_integral_shift_c2
      (fun k₁ k₂ ξ₁ ↦ n k₂ * n ξ₁ * n (k₁ + k₂ - ξ₁) * ψ k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁)) hB]
    exact integral_triple_congr fun a b c ↦ by rw [show a + c - b + b - a = c by abel]; ring
  have hM3b : (∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, n a * n b * n c * ψ (a + c - b) b c a) =
      ∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ ξ₁ : Vec3,
        n k₂ * n ξ₁ * n (k₁ + k₂ - ξ₁) * ψ k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁) := by
    rw [integral_triple_congr fun a b c ↦ (show n a * n b * n c * ψ (a + c - b) b c a =
      n c * n b * n a * ψ (c + a - b) b c a by rw [show c + a - b = a + c - b by abel]; ring),
      triple_integral_swap13 (fun a b c ↦ n a * n b * n c * ψ (a + c - b) b a c) h5, hM3a]
  rw [hD1', hD2', hM3a, hM3b]; ring

/-- Evaluation of `f33Contraction3` on `n` and `ψ`. -/
theorem f33Contraction3_eval (n : Vec3 → ℂ) (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ)
    (h1 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦ n p.1 * n p.2.1 * n p.2.2 * ψ p.1 p.2.1 p.1 p.2.1)
    (h2 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦ n p.1 * n p.2.1 * n p.2.2 * ψ p.1 p.2.1 p.2.1 p.1)
    (h4 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ p.1 p.2.1 p.2.2 (p.1 + p.2.1 - p.2.2)) :
    f33Contraction3 n ψ =
      ((2 * Real.pi) ^ ((9 : ℝ) / 2) : ℝ) •
        (2 * ((∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, n a * n b * n c * ψ a b a b) +
          (∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, n a * n b * n c * ψ a b b a) +
          (∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ ξ₁ : Vec3,
            n k₁ * n k₂ * n ξ₁ * ψ k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁)))) := by
  rw [f33Contraction3_def, f33FactPairing_eq_six_sum]; congr 1; simp_rw [pullbackC3_sum]
  simp_rw [show ∀ k₁ k₂ k₃ : Vec3,
      n k₁ * n k₂ * n k₃ * (2 * (ψ k₁ k₂ k₁ k₂ + ψ k₁ k₂ k₂ k₁ + ψ k₁ k₂ k₃ (k₁ + k₂ - k₃))) =
        2 * (n k₁ * n k₂ * n k₃ * ψ k₁ k₂ k₁ k₂ + n k₁ * n k₂ * n k₃ * ψ k₁ k₂ k₂ k₁ +
          n k₁ * n k₂ * n k₃ * ψ k₁ k₂ k₃ (k₁ + k₂ - k₃)) from fun _ _ _ ↦ by ring,
    MeasureTheory.integral_const_mul]; congr 1
  rw [integrable_triple_add (h1.add h2) h4, integrable_triple_add h1 h2]

/-- Evaluation of `f33Contraction4` on `n` and `ψ`. -/
theorem f33Contraction4_eval (n : Vec3 → ℂ) (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ)
    (h1 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦ n p.1 * n p.2.1 * n p.2.2 * ψ p.1 p.2.1 p.1 p.2.1)
    (h2 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦ n p.1 * n p.2.1 * n p.2.2 * ψ p.1 p.2.1 p.2.1 p.1)
    (h7 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ p.1 (p.2.1 + p.2.2 - p.1) p.2.1 p.2.2)
    (h8 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ p.1 (p.2.1 + p.2.2 - p.1) p.2.2 p.2.1)
    (hC : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.2 * n (p.1 + p.2.1 - p.2.2) * ψ p.1 p.2.1 p.2.2 (p.1 + p.2.1 - p.2.2)) :
    f33Contraction4 n ψ =
      ((2 * Real.pi) ^ ((9 : ℝ) / 2) : ℝ) •
        (2 * ((∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, n a * n b * n c * ψ a b a b) +
          (∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, n a * n b * n c * ψ a b b a) +
          (∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ ξ₁ : Vec3,
            n k₁ * n ξ₁ * n (k₁ + k₂ - ξ₁) * ψ k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁)))) := by
  have he23 : ∀ p : Vec3 × Vec3 × Vec3, equivSwap23 p = (p.1, p.2.2, p.2.1) := fun ⟨_, _, _⟩ ↦ rfl
  have h1_s23 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ p.1 p.2.2 p.1 p.2.2 :=
    ((measurePreserving_equivSwap23.integrable_comp_emb equivSwap23.measurableEmbedding).mpr
      h1).congr (Filter.Eventually.of_forall fun ⟨_, _, _⟩ ↦ by
        simp only [Function.comp_apply, he23]; ring)
  have h2_s23 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ p.1 p.2.2 p.2.2 p.1 :=
    ((measurePreserving_equivSwap23.integrable_comp_emb equivSwap23.measurableEmbedding).mpr
      h2).congr (Filter.Eventually.of_forall fun ⟨_, _, _⟩ ↦ by
        simp only [Function.comp_apply, he23]; ring)
  rw [f33Contraction4_def, f33FactPairing_eq_six_sum]; congr 1; simp_rw [pullbackC4_sum]
  simp_rw [show ∀ k₁ k₂ k₃ : Vec3,
      n k₁ * n k₂ * n k₃ * ((ψ k₁ k₂ k₁ k₂ + ψ k₁ k₃ k₁ k₃) + (ψ k₁ k₂ k₂ k₁ + ψ k₁ k₃ k₃ k₁) +
        (ψ k₁ (k₂ + k₃ - k₁) k₂ k₃ + ψ k₁ (k₂ + k₃ - k₁) k₃ k₂)) =
      ((n k₁ * n k₂ * n k₃ * ψ k₁ k₂ k₁ k₂ + n k₁ * n k₂ * n k₃ * ψ k₁ k₃ k₁ k₃) +
        (n k₁ * n k₂ * n k₃ * ψ k₁ k₂ k₂ k₁ + n k₁ * n k₂ * n k₃ * ψ k₁ k₃ k₃ k₁)) +
        (n k₁ * n k₂ * n k₃ * ψ k₁ (k₂ + k₃ - k₁) k₂ k₃ +
          n k₁ * n k₂ * n k₃ * ψ k₁ (k₂ + k₃ - k₁) k₃ k₂) from fun _ _ _ ↦ by ring]
  rw [integrable_triple_add ((h1.add h1_s23).add (h2.add h2_s23)) (h7.add h8),
    integrable_triple_add (h1.add h1_s23) (h2.add h2_s23),
    integrable_triple_add h1 h1_s23, integrable_triple_add h2 h2_s23, integrable_triple_add h7 h8]
  have hD1' := (integral_triple_congr fun a b c ↦
    (show n a * n b * n c * ψ a c a c = n a * n c * n b * ψ a c a c by ring)).trans
    (triple_integral_swap23 (fun a b c ↦ n a * n b * n c * ψ a b a b) h1)
  have hD2' := (integral_triple_congr fun a b c ↦
    (show n a * n b * n c * ψ a c c a = n a * n c * n b * ψ a c c a by ring)).trans
    (triple_integral_swap23 (fun a b c ↦ n a * n b * n c * ψ a b b a) h2)
  have hM4a : (∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, n a * n b * n c * ψ a (b + c - a) b c) =
      ∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ ξ₁ : Vec3,
        n k₁ * n ξ₁ * n (k₁ + k₂ - ξ₁) * ψ k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁) := by
    rw [← triple_integral_shift_c4
      (fun k₁ k₂ ξ₁ ↦ n k₁ * n ξ₁ * n (k₁ + k₂ - ξ₁) * ψ k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁)) hC]
    exact integral_triple_congr fun a b c ↦ by rw [show a + (b + c - a) - b = c by abel]
  have hM4b : (∫ a : Vec3, ∫ b : Vec3, ∫ c : Vec3, n a * n b * n c * ψ a (b + c - a) c b) =
      ∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ ξ₁ : Vec3,
        n k₁ * n ξ₁ * n (k₁ + k₂ - ξ₁) * ψ k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁) := by
    rw [integral_triple_congr fun a b c ↦ (show n a * n b * n c * ψ a (b + c - a) c b =
      n a * n c * n b * ψ a (c + b - a) c b by rw [show c + b - a = b + c - a by abel]; ring),
      triple_integral_swap23 (fun a b c ↦ n a * n b * n c * ψ a (b + c - a) b c) h7, hM4a]
  rw [hD1', hD2', hM4a, hM4b]; ring

/-- **Exact 4-term contraction identity for the factorized `(3, 3)` correlation**:
all sixteen diagonal contributions cancel, leaving the cubic wave-turbulence collision source. -/
theorem prop3_2_integral_identity (n : Vec3 → ℂ) (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ)
    (h1 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦ n p.1 * n p.2.1 * n p.2.2 * ψ p.1 p.2.1 p.1 p.2.1)
    (h2 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦ n p.1 * n p.2.1 * n p.2.2 * ψ p.1 p.2.1 p.2.1 p.1)
    (h3 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ p.1 p.2.1 (p.1 + p.2.1 - p.2.2) p.2.2)
    (h4 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ p.1 p.2.1 p.2.2 (p.1 + p.2.1 - p.2.2))
    (h5 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ (p.1 + p.2.2 - p.2.1) p.2.1 p.1 p.2.2)
    (h6 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ (p.1 + p.2.2 - p.2.1) p.2.1 p.2.2 p.1)
    (h7 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ p.1 (p.2.1 + p.2.2 - p.1) p.2.1 p.2.2)
    (h8 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ p.1 (p.2.1 + p.2.2 - p.1) p.2.2 p.2.1)
    (hA : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n (p.1 + p.2.1 - p.2.2) * ψ p.1 p.2.1 p.2.2 (p.1 + p.2.1 - p.2.2))
    (hB : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.2.1 * n p.2.2 * n (p.1 + p.2.1 - p.2.2) * ψ p.1 p.2.1 p.2.2 (p.1 + p.2.1 - p.2.2))
    (hC : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.2 * n (p.1 + p.2.1 - p.2.2) * ψ p.1 p.2.1 p.2.2 (p.1 + p.2.1 - p.2.2)) :
    f33Contraction1 n ψ + f33Contraction3 n ψ - f33Contraction2 n ψ - f33Contraction4 n ψ =
      (2 * (2 * Real.pi) ^ ((9 : ℝ) / 2) : ℝ) •
        ∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ ξ₁ : Vec3,
          (n k₁ * n k₂ * (n ξ₁ + n (k₁ + k₂ - ξ₁)) -
            (n k₁ + n k₂) * n ξ₁ * n (k₁ + k₂ - ξ₁)) * ψ k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁) := by
  rw [f33Contraction1_eval n ψ h1 h2 h3, f33Contraction3_eval n ψ h1 h2 h4,
    f33Contraction2_eval n ψ h1 h2 h5 h6 hB, f33Contraction4_eval n ψ h1 h2 h7 h8 hC]
  simp_rw [show ∀ k₁ k₂ ξ₁ : Vec3,
      (n k₁ * n k₂ * (n ξ₁ + n (k₁ + k₂ - ξ₁)) -
          (n k₁ + n k₂) * n ξ₁ * n (k₁ + k₂ - ξ₁)) * ψ k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁) =
        (n k₁ * n k₂ * n ξ₁ * ψ k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁) +
          n k₁ * n k₂ * n (k₁ + k₂ - ξ₁) * ψ k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁)) +
        (-(n k₁ * n ξ₁ * n (k₁ + k₂ - ξ₁) * ψ k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁)) +
          -(n k₂ * n ξ₁ * n (k₁ + k₂ - ξ₁) * ψ k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁))) from fun _ _ _ ↦ by ring]
  rw [integrable_triple_add (h4.add hA) (hC.neg.add hB.neg),
    integrable_triple_add h4 hA, integrable_triple_add hC.neg hB.neg]
  simp only [MeasureTheory.integral_neg, Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_ofNat]
  ring

/-- **Rescaled cubic collision source `Ξ̃` with the `ε / (2π)³` hierarchy prefactor**. -/
theorem prop3_2_xiTilde (ε : ℝ) (n : Vec3 → ℂ) (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ)
    (h1 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦ n p.1 * n p.2.1 * n p.2.2 * ψ p.1 p.2.1 p.1 p.2.1)
    (h2 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦ n p.1 * n p.2.1 * n p.2.2 * ψ p.1 p.2.1 p.2.1 p.1)
    (h3 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ p.1 p.2.1 (p.1 + p.2.1 - p.2.2) p.2.2)
    (h4 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ p.1 p.2.1 p.2.2 (p.1 + p.2.1 - p.2.2))
    (h5 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ (p.1 + p.2.2 - p.2.1) p.2.1 p.1 p.2.2)
    (h6 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ (p.1 + p.2.2 - p.2.1) p.2.1 p.2.2 p.1)
    (h7 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ p.1 (p.2.1 + p.2.2 - p.1) p.2.1 p.2.2)
    (h8 : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ p.1 (p.2.1 + p.2.2 - p.1) p.2.2 p.2.1)
    (hA : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n (p.1 + p.2.1 - p.2.2) * ψ p.1 p.2.1 p.2.2 (p.1 + p.2.1 - p.2.2))
    (hB : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.2.1 * n p.2.2 * n (p.1 + p.2.1 - p.2.2) * ψ p.1 p.2.1 p.2.2 (p.1 + p.2.1 - p.2.2))
    (hC : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.2 * n (p.1 + p.2.1 - p.2.2) * ψ p.1 p.2.1 p.2.2 (p.1 + p.2.1 - p.2.2)) :
    ((ε / (2 * Real.pi) ^ (3 : ℕ) : ℝ)) •
        (f33Contraction1 n ψ + f33Contraction3 n ψ - f33Contraction2 n ψ - f33Contraction4 n ψ) =
      (2 * ε * (2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) •
        ∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ ξ₁ : Vec3,
          (n k₁ * n k₂ * (n ξ₁ + n (k₁ + k₂ - ξ₁)) -
            (n k₁ + n k₂) * n ξ₁ * n (k₁ + k₂ - ξ₁)) * ψ k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁) := by
  rw [prop3_2_integral_identity n ψ h1 h2 h3 h4 h5 h6 h7 h8 hA hB hC, smul_smul]; congr 1
  have hpow : (2 * Real.pi) ^ ((9 : ℝ) / 2) / (2 * Real.pi) ^ (3 : ℕ) =
      (2 * Real.pi) ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast (2 * Real.pi) 3, ← Real.rpow_sub (by positivity)]; congr 1; norm_num
  calc ε / (2 * Real.pi) ^ (3 : ℕ) * (2 * (2 * Real.pi) ^ ((9 : ℝ) / 2))
      = 2 * ε * ((2 * Real.pi) ^ ((9 : ℝ) / 2) / (2 * Real.pi) ^ (3 : ℕ)) := by ring
    _ = 2 * ε * (2 * Real.pi) ^ ((3 : ℝ) / 2) := by rw [hpow]

/-! ### Bounded-test integrability discharge and concrete nonzero Gaussian witness -/

private def equivShearA : (Vec3 × Vec3 × Vec3) ≃ᵐ (Vec3 × Vec3 × Vec3) :=
  (Homeomorph.mk
    { toFun := fun p ↦ (p.1, p.2.1, p.1 + p.2.1 - p.2.2)
      invFun := fun q ↦ (q.1, q.2.1, q.1 + q.2.1 - q.2.2)
      left_inv := fun ⟨_, _, _⟩ ↦ Prod.ext rfl (Prod.ext rfl (by dsimp; abel))
      right_inv := fun ⟨_, _, _⟩ ↦ Prod.ext rfl (Prod.ext rfl (by dsimp; abel)) }
    (by fun_prop) (by fun_prop)).toMeasurableEquiv

private lemma measurePreserving_equivShearA : MeasurePreserving equivShearA volume volume := by
  refine measurePreserving_of_lintegral_eq volume equivShearA fun s hs ↦ ?_
  have hf : Measurable (s.indicator (1 : Vec3 × Vec3 × Vec3 → ENNReal)) :=
    measurable_const.indicator hs
  rw [Measure.volume_eq_prod,
    MeasureTheory.lintegral_prod (fun x ↦ s.indicator 1 (equivShearA x))
      (hf.comp equivShearA.measurable).aemeasurable,
    MeasureTheory.lintegral_prod _ hf.aemeasurable]
  refine MeasureTheory.lintegral_congr fun a ↦ ?_
  rw [Measure.volume_eq_prod,
    MeasureTheory.lintegral_prod (fun p : Vec3 × Vec3 ↦ s.indicator 1 (equivShearA (a, p)))
      ((hf.comp equivShearA.measurable).comp (measurable_const.prodMk measurable_id)).aemeasurable,
    MeasureTheory.lintegral_prod (fun p : Vec3 × Vec3 ↦ s.indicator 1 (a, p))
      (hf.comp (measurable_const.prodMk measurable_id)).aemeasurable]
  exact MeasureTheory.lintegral_congr fun b ↦
    MeasureTheory.lintegral_sub_left_eq_self (fun c ↦ s.indicator 1 (a, b, c)) (a + b)

private lemma integrable_cube_of_integrable {𝕜 : Type*} [RCLike 𝕜] {n : Vec3 → 𝕜}
    (hn : Integrable n) :
    Integrable (fun p : Vec3 × Vec3 × Vec3 ↦ n p.1 * n p.2.1 * n p.2.2) := by
  have hn2 : Integrable (fun q : Vec3 × Vec3 ↦ n q.1 * n q.2) := by
    simpa [Measure.volume_eq_prod, smul_eq_mul] using MeasureTheory.Integrable.smul_prod hn hn
  have hn3 : Integrable (fun p : Vec3 × (Vec3 × Vec3) ↦ n p.1 * (n p.2.1 * n p.2.2)) := by
    simpa [Measure.volume_eq_prod, smul_eq_mul] using MeasureTheory.Integrable.smul_prod hn hn2
  exact hn3.congr (Filter.Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)

private lemma integrable_triple_bdd_mul {F G : Vec3 × Vec3 × Vec3 → ℂ} {C : ℝ}
    (hF : Integrable F) (hG_meas : Measurable G) (hG_bdd : ∀ p, ‖G p‖ ≤ C) :
    Integrable (fun p ↦ F p * G p) :=
  (hF.norm.mul_const C).mono' (hF.aestronglyMeasurable.mul hG_meas.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun p ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hG_bdd p) (norm_nonneg _))

/-- Any `L¹` density `n` and measurable bounded test function `ψ` satisfy all eleven
integrability hypotheses `h1`–`hC` of `prop3_2_integral_identity` and `prop3_2_xiTilde`. -/
theorem prop3_2_integrable_bundle_of_bounded {n : Vec3 → ℂ}
    {ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ} (hn : Integrable n)
    (hψ_meas : Measurable (fun q : Vec3 × Vec3 × Vec3 × Vec3 ↦ ψ q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hψ_bdd : ∃ C : ℝ, ∀ k₁ k₂ ξ₁ ξ₂ : Vec3, ‖ψ k₁ k₂ ξ₁ ξ₂‖ ≤ C) :
    (Integrable fun p : Vec3 × Vec3 × Vec3 ↦ n p.1 * n p.2.1 * n p.2.2 * ψ p.1 p.2.1 p.1 p.2.1) ∧
    (Integrable fun p : Vec3 × Vec3 × Vec3 ↦ n p.1 * n p.2.1 * n p.2.2 * ψ p.1 p.2.1 p.2.1 p.1) ∧
    (Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ p.1 p.2.1 (p.1 + p.2.1 - p.2.2) p.2.2) ∧
    (Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ p.1 p.2.1 p.2.2 (p.1 + p.2.1 - p.2.2)) ∧
    (Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ (p.1 + p.2.2 - p.2.1) p.2.1 p.1 p.2.2) ∧
    (Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ (p.1 + p.2.2 - p.2.1) p.2.1 p.2.2 p.1) ∧
    (Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ p.1 (p.2.1 + p.2.2 - p.1) p.2.1 p.2.2) ∧
    (Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n p.2.2 * ψ p.1 (p.2.1 + p.2.2 - p.1) p.2.2 p.2.1) ∧
    (Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n (p.1 + p.2.1 - p.2.2) * ψ p.1 p.2.1 p.2.2 (p.1 + p.2.1 - p.2.2)) ∧
    (Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.2.1 * n p.2.2 * n (p.1 + p.2.1 - p.2.2) * ψ p.1 p.2.1 p.2.2 (p.1 + p.2.1 - p.2.2)) ∧
    (Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.2 * n (p.1 + p.2.1 - p.2.2) * ψ p.1 p.2.1 p.2.2 (p.1 + p.2.1 - p.2.2)) := by
  obtain ⟨C, hbdd⟩ := hψ_bdd
  have hn3 := integrable_cube_of_integrable hn
  have mk8 : ∀ g : Vec3 × Vec3 × Vec3 → Vec3 × Vec3 × Vec3 × Vec3, Continuous g →
      Integrable fun p : Vec3 × Vec3 × Vec3 ↦
        n p.1 * n p.2.1 * n p.2.2 * ψ (g p).1 (g p).2.1 (g p).2.2.1 (g p).2.2.2 :=
    fun g hg ↦ integrable_triple_bdd_mul hn3 (hψ_meas.comp hg.measurable)
      (fun p ↦ hbdd (g p).1 (g p).2.1 (g p).2.2.1 (g p).2.2.2)
  have h3 := mk8 (fun p ↦ (p.1, p.2.1, p.1 + p.2.1 - p.2.2, p.2.2)) (by fun_prop)
  have hA : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.1 * n (p.1 + p.2.1 - p.2.2) * ψ p.1 p.2.1 p.2.2 (p.1 + p.2.1 - p.2.2) :=
    ((measurePreserving_equivShearA.integrable_comp_emb equivShearA.measurableEmbedding).mpr
      h3).congr (Filter.Eventually.of_forall fun ⟨a, b, c⟩ ↦ by
        dsimp [equivShearA]; rw [show a + b - (a + b - c) = c by abel])
  have hB_cube : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.2.1 * n p.2.2 * n (p.1 + p.2.1 - p.2.2) :=
    ((measurePreserving_equivShearRight3.integrable_comp_emb
      equivShearRight3.measurableEmbedding).mpr hn3).congr
      (Filter.Eventually.of_forall fun ⟨a, b, c⟩ ↦ by
        have he : equivShearRight3 (a, b, c) = (b, a + (b - c), c) := rfl
        dsimp only [Function.comp_apply]; rw [he]; dsimp only
        rw [show a + (b - c) = a + b - c by abel]; ring)
  let eC : (Vec3 × Vec3 × Vec3) ≃ᵐ (Vec3 × Vec3 × Vec3) := equivSwap12.trans equivShearRight3
  have eC_mp : MeasurePreserving eC volume volume :=
    measurePreserving_equivShearRight3.comp measurePreserving_equivSwap12
  have hC_cube : Integrable fun p : Vec3 × Vec3 × Vec3 ↦
      n p.1 * n p.2.2 * n (p.1 + p.2.1 - p.2.2) :=
    ((eC_mp.integrable_comp_emb eC.measurableEmbedding).mpr hn3).congr
      (Filter.Eventually.of_forall fun ⟨a, b, c⟩ ↦ by
        have heC : eC (a, b, c) = (a, b + (a - c), c) := rfl
        dsimp only [Function.comp_apply]; rw [heC]; dsimp only
        rw [show b + (a - c) = a + b - c by abel]; ring)
  have g4_meas : Measurable (fun p : Vec3 × Vec3 × Vec3 ↦
      ψ p.1 p.2.1 p.2.2 (p.1 + p.2.1 - p.2.2)) :=
    hψ_meas.comp (Continuous.measurable (by fun_prop : Continuous fun p : Vec3 × Vec3 × Vec3 ↦
      (p.1, p.2.1, p.2.2, p.1 + p.2.1 - p.2.2)))
  exact ⟨mk8 (fun p ↦ (p.1, p.2.1, p.1, p.2.1)) (by fun_prop),
    mk8 (fun p ↦ (p.1, p.2.1, p.2.1, p.1)) (by fun_prop), h3,
    mk8 (fun p ↦ (p.1, p.2.1, p.2.2, p.1 + p.2.1 - p.2.2)) (by fun_prop),
    mk8 (fun p ↦ (p.1 + p.2.2 - p.2.1, p.2.1, p.1, p.2.2)) (by fun_prop),
    mk8 (fun p ↦ (p.1 + p.2.2 - p.2.1, p.2.1, p.2.2, p.1)) (by fun_prop),
    mk8 (fun p ↦ (p.1, p.2.1 + p.2.2 - p.1, p.2.1, p.2.2)) (by fun_prop),
    mk8 (fun p ↦ (p.1, p.2.1 + p.2.2 - p.1, p.2.2, p.2.1)) (by fun_prop), hA,
    integrable_triple_bdd_mul hB_cube g4_meas (fun p ↦ hbdd p.1 p.2.1 p.2.2 (p.1 + p.2.1 - p.2.2)),
    integrable_triple_bdd_mul hC_cube g4_meas (fun p ↦ hbdd p.1 p.2.1 p.2.2 (p.1 + p.2.1 - p.2.2))⟩

/-- **Exact 4-term contraction identity for `L¹` densities and bounded measurable test functions**,
expressing the collision polynomial via `-wtCollisionKernel`. -/
theorem prop3_2_integral_identity_of_bounded_integrable (n : Vec3 → ℂ)
    (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (hn : Integrable n)
    (hψ_meas : Measurable (fun q : Vec3 × Vec3 × Vec3 × Vec3 ↦ ψ q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hψ_bdd : ∃ C : ℝ, ∀ k₁ k₂ ξ₁ ξ₂ : Vec3, ‖ψ k₁ k₂ ξ₁ ξ₂‖ ≤ C) :
    f33Contraction1 n ψ + f33Contraction3 n ψ - f33Contraction2 n ψ - f33Contraction4 n ψ =
      (2 * (2 * Real.pi) ^ ((9 : ℝ) / 2) : ℝ) •
        ∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ ξ₁ : Vec3,
          (-wtCollisionKernel n k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁)) * ψ k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hA, hB, hC⟩ :=
    prop3_2_integrable_bundle_of_bounded hn hψ_meas hψ_bdd
  rw [prop3_2_integral_identity n ψ h1 h2 h3 h4 h5 h6 h7 h8 hA hB hC]; congr 1
  exact integral_triple_congr fun k₁ k₂ ξ₁ ↦ by rw [wtCollisionKernel_def]; ring

/-- **Rescaled cubic collision source `Ξ̃` for `L¹` densities and bounded measurable test
functions**. -/
theorem prop3_2_xiTilde_of_bounded_integrable (ε : ℝ) (n : Vec3 → ℂ)
    (ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ) (hn : Integrable n)
    (hψ_meas : Measurable (fun q : Vec3 × Vec3 × Vec3 × Vec3 ↦ ψ q.1 q.2.1 q.2.2.1 q.2.2.2))
    (hψ_bdd : ∃ C : ℝ, ∀ k₁ k₂ ξ₁ ξ₂ : Vec3, ‖ψ k₁ k₂ ξ₁ ξ₂‖ ≤ C) :
    ((ε / (2 * Real.pi) ^ (3 : ℕ) : ℝ)) •
        (f33Contraction1 n ψ + f33Contraction3 n ψ - f33Contraction2 n ψ - f33Contraction4 n ψ) =
      (2 * ε * (2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) •
        ∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ ξ₁ : Vec3,
          (n k₁ * n k₂ * (n ξ₁ + n (k₁ + k₂ - ξ₁)) -
            (n k₁ + n k₂) * n ξ₁ * n (k₁ + k₂ - ξ₁)) * ψ k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, hA, hB, hC⟩ :=
    prop3_2_integrable_bundle_of_bounded hn hψ_meas hψ_bdd
  exact prop3_2_xiTilde ε n ψ h1 h2 h3 h4 h5 h6 h7 h8 hA hB hC

/-- **Prefactor discrepancy for the rescaled cubic collision source**:
`2 ε (2π)^{3/2} ≠ 2 ε (2π)^{9/2}` for every `ε > 0`. -/
theorem prop3_2_prefactor_discrepancy {ε : ℝ} (hε : 0 < ε) :
    2 * ε * (2 * Real.pi) ^ ((3 : ℝ) / 2) ≠ 2 * ε * (2 * Real.pi) ^ ((9 : ℝ) / 2) := by
  have h1 : (1 : ℝ) < 2 * Real.pi := by linarith [Real.two_le_pi]
  have hlt : (2 * Real.pi) ^ ((3 : ℝ) / 2) < (2 * Real.pi) ^ ((9 : ℝ) / 2) :=
    Real.rpow_lt_rpow_of_exponent_lt h1 (by norm_num)
  exact ne_of_lt (mul_lt_mul_of_pos_left hlt (by positivity))

private lemma integrable_exp_neg_norm_sq_vec3 :
    Integrable (fun k : Vec3 ↦ Real.exp (-‖k‖ ^ 2)) := by
  refine ((TauCeti.integrable_exp_neg_mul_norm (E := Vec3) volume one_pos).const_mul
    (Real.exp 1)).mono' (by fun_prop) (Filter.Eventually.of_forall fun k ↦ ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_add]
  exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (‖k‖ - 1 / 2)])

local instance instIsAddHaarMeasure_vec3_cc : (volume : Measure Vec3).IsAddHaarMeasure := by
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

local instance instIsOpenPosMeasure_vec3Pair_cc :
    (volume : Measure (Vec3 × Vec3)).IsOpenPosMeasure := by
  rw [Measure.volume_eq_prod]; exact isOpenPosMeasure_prod volume volume

local instance instIsOpenPosMeasure_vec3Triple_cc :
    (volume : Measure (Vec3 × Vec3 × Vec3)).IsOpenPosMeasure := by
  rw [Measure.volume_eq_prod]; exact isOpenPosMeasure_prod volume volume

local instance instIsOpenPosMeasure_vec3Quad_cc :
    (volume : Measure (Vec3 × Vec3 × Vec3 × Vec3)).IsOpenPosMeasure := by
  rw [Measure.volume_eq_prod]; exact isOpenPosMeasure_prod volume volume

/-- **Non-vacuity and strict non-degeneracy of the `Ξ̃` contraction**:
for `n(k) = exp(-‖k‖²)` and any `ε ≠ 0`, there exists a smooth, bounded, `L¹((ℝ³)⁴)` test
function `ψ` satisfying `Integrable n` and all eleven integrability hypotheses of `prop3_2_xiTilde`
with strictly nonzero cubic wave-turbulence collision pairing. -/
theorem exists_nonzero_prop3_2_xiTilde {ε : ℝ} (hε : ε ≠ 0) :
    let n : Vec3 → ℂ := fun k ↦ (Real.exp (-‖k‖ ^ 2) : ℂ)
    ∃ ψ : Vec3 → Vec3 → Vec3 → Vec3 → ℂ,
      Integrable n ∧
      Continuous (fun q : Vec3 × Vec3 × Vec3 × Vec3 ↦ ψ q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
      Integrable (fun q : Vec3 × Vec3 × Vec3 × Vec3 ↦ ψ q.1 q.2.1 q.2.2.1 q.2.2.2) ∧
      (∃ C : ℝ, ∀ k₁ k₂ ξ₁ ξ₂ : Vec3, ‖ψ k₁ k₂ ξ₁ ξ₂‖ ≤ C) ∧
      ((ε / (2 * Real.pi) ^ (3 : ℕ) : ℝ)) •
          (f33Contraction1 n ψ + f33Contraction3 n ψ - f33Contraction2 n ψ - f33Contraction4 n ψ) =
        (2 * ε * (2 * Real.pi) ^ ((3 : ℝ) / 2) : ℝ) •
          ∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ ξ₁ : Vec3,
            (n k₁ * n k₂ * (n ξ₁ + n (k₁ + k₂ - ξ₁)) -
              (n k₁ + n k₂) * n ξ₁ * n (k₁ + k₂ - ξ₁)) * ψ k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁) ∧
      ((ε / (2 * Real.pi) ^ (3 : ℕ) : ℝ)) •
          (f33Contraction1 n ψ + f33Contraction3 n ψ -
            f33Contraction2 n ψ - f33Contraction4 n ψ) ≠ 0 := by
  intro n
  let gR : Vec3 → ℝ := fun k ↦ Real.exp (-‖k‖ ^ 2)
  let polyR (k₁ k₂ ξ₁ ξ₂ : Vec3) : ℝ :=
    gR k₁ * gR k₂ * (gR ξ₁ + gR ξ₂) - (gR k₁ + gR k₂) * gR ξ₁ * gR ξ₂
  let ψ (k₁ k₂ ξ₁ ξ₂ : Vec3) : ℂ :=
    ((polyR k₁ k₂ ξ₁ ξ₂ * (gR k₁ * gR k₂ * gR ξ₁ * gR ξ₂) : ℝ) : ℂ)
  have hg0 : ∀ k : Vec3, 0 ≤ gR k := fun _ ↦ Real.exp_nonneg _
  have hg1 : ∀ k : Vec3, gR k ≤ 1 := fun k ↦ Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖k‖])
  have hn : Integrable n := Complex.ofRealCLM.integrable_comp integrable_exp_neg_norm_sq_vec3
  have hpoly_abs : ∀ a b c d : Vec3, |polyR a b c d| ≤ 2 := fun a b c d ↦ by
    have hab : 0 ≤ gR a * gR b ∧ gR a * gR b ≤ 1 :=
      ⟨mul_nonneg (hg0 a) (hg0 b), by nlinarith [hg0 a, hg0 b, hg1 a, hg1 b]⟩
    have hcd : 0 ≤ gR c * gR d ∧ gR c * gR d ≤ 1 :=
      ⟨mul_nonneg (hg0 c) (hg0 d), by nlinarith [hg0 c, hg0 d, hg1 c, hg1 d]⟩
    have hA : 0 ≤ gR a * gR b * (gR c + gR d) ∧ gR a * gR b * (gR c + gR d) ≤ 2 :=
      ⟨by have := hab.1; have := hg0 c; have := hg0 d; positivity,
        by nlinarith [hab.1, hab.2, hg0 c, hg0 d, hg1 c, hg1 d]⟩
    have hB : 0 ≤ (gR a + gR b) * (gR c * gR d) ∧ (gR a + gR b) * (gR c * gR d) ≤ 2 :=
      ⟨by have := hcd.1; have := hg0 a; have := hg0 b; positivity,
        by nlinarith [hcd.1, hcd.2, hg0 a, hg0 b, hg1 a, hg1 b]⟩
    exact abs_le.mpr ⟨by dsimp [polyR]; rw [mul_assoc (gR a + gR b)]; linarith,
      by dsimp [polyR]; rw [mul_assoc (gR a + gR b)]; linarith⟩
  have hprod4 : ∀ a b c d : Vec3, 0 ≤ gR a * gR b * gR c * gR d ∧ gR a * gR b * gR c * gR d ≤ 1 :=
    fun a b c d ↦ ⟨by have := hg0 a; have := hg0 b; have := hg0 c; have := hg0 d; positivity, by
      have hab : gR a * gR b ≤ 1 := by nlinarith [hg0 a, hg0 b, hg1 a, hg1 b]
      have hcd : gR c * gR d ≤ 1 := by nlinarith [hg0 c, hg0 d, hg1 c, hg1 d]
      have hab0 : 0 ≤ gR a * gR b := mul_nonneg (hg0 a) (hg0 b)
      have hcd0 : 0 ≤ gR c * gR d := mul_nonneg (hg0 c) (hg0 d)
      nlinarith⟩
  have hψ_bdd : ∀ a b c d : Vec3, ‖ψ a b c d‖ ≤ 2 := fun a b c d ↦ by
    dsimp [ψ]; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hprod4 a b c d).1]
    nlinarith [hpoly_abs a b c d, abs_nonneg (polyR a b c d), (hprod4 a b c d).2]
  have hψ_cont : Continuous (fun q : Vec3 × Vec3 × Vec3 × Vec3 ↦ ψ q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    dsimp [ψ, polyR, gR]; fun_prop
  have hψ_int : Integrable (fun q : Vec3 × Vec3 × Vec3 × Vec3 ↦ ψ q.1 q.2.1 q.2.2.1 q.2.2.2) := by
    have hn4 : Integrable (fun q : Vec3 × (Vec3 × Vec3 × Vec3) ↦
        gR q.1 * (gR q.2.1 * gR q.2.2.1 * gR q.2.2.2)) := by
      simpa [Measure.volume_eq_prod, smul_eq_mul] using MeasureTheory.Integrable.smul_prod
        integrable_exp_neg_norm_sq_vec3
        (integrable_cube_of_integrable integrable_exp_neg_norm_sq_vec3)
    refine (hn4.const_mul 2).mono' hψ_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp [ψ]; rw [Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hprod4 q.1 q.2.1 q.2.2.1 q.2.2.2).1]
    nlinarith [hpoly_abs q.1 q.2.1 q.2.2.1 q.2.2.2, (hprod4 q.1 q.2.1 q.2.2.1 q.2.2.2).1]
  have hxi := prop3_2_xiTilde_of_bounded_integrable ε n ψ hn hψ_cont.measurable ⟨2, hψ_bdd⟩
  refine ⟨ψ, hn, hψ_cont, hψ_int, ⟨2, hψ_bdd⟩, hxi, ?_⟩
  rw [hxi]
  obtain ⟨_, _, _, h4, _, _, _, _, hA, hB, hC⟩ :=
    prop3_2_integrable_bundle_of_bounded hn hψ_cont.measurable ⟨2, hψ_bdd⟩
  let F : Vec3 × Vec3 × Vec3 → ℝ := fun p ↦
    (polyR p.1 p.2.1 p.2.2 (p.1 + p.2.1 - p.2.2)) ^ 2 *
      (gR p.1 * gR p.2.1 * gR p.2.2 * gR (p.1 + p.2.1 - p.2.2))
  have hF_eq : ∀ k₁ k₂ ξ₁ : Vec3,
      (n k₁ * n k₂ * (n ξ₁ + n (k₁ + k₂ - ξ₁)) -
          (n k₁ + n k₂) * n ξ₁ * n (k₁ + k₂ - ξ₁)) * ψ k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁) =
        ((F (k₁, k₂, ξ₁) : ℝ) : ℂ) := fun k₁ k₂ ξ₁ ↦ by
    change ((gR k₁ : ℂ) * (gR k₂ : ℂ) * ((gR ξ₁ : ℂ) + (gR (k₁ + k₂ - ξ₁) : ℂ)) -
        ((gR k₁ : ℂ) + (gR k₂ : ℂ)) * (gR ξ₁ : ℂ) * (gR (k₁ + k₂ - ξ₁) : ℂ)) *
      ψ k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁) = ((F (k₁, k₂, ξ₁) : ℝ) : ℂ)
    dsimp only [ψ, polyR, F]; push_cast; ring
  have hF_int_c : Integrable (fun p : Vec3 × Vec3 × Vec3 ↦ ((F p : ℝ) : ℂ)) :=
    ((h4.add hA).sub (hC.add hB)).congr (Filter.Eventually.of_forall fun p ↦ by
      dsimp only [Pi.add_apply, Pi.sub_apply]; rw [← hF_eq p.1 p.2.1 p.2.2]; ring)
  have hF_int : Integrable F := by simpa using Complex.reCLM.integrable_comp hF_int_c
  have hF_cont : Continuous F := by dsimp [F, polyR, gR]; fun_prop
  have hF_nonneg : 0 ≤ F := fun p ↦
    mul_nonneg (sq_nonneg _) (hprod4 p.1 p.2.1 p.2.2 (p.1 + p.2.1 - p.2.2)).1
  let e₀ : Vec3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hF_nz : F ((0 : Vec3), (0 : Vec3), e₀) ≠ 0 := by
    have hg_zero : gR 0 = 1 := by simp [gR]
    have hg_e : gR e₀ = Real.exp (-1) := by simp [gR, he₀_norm]
    have hg_m : gR ((0 : Vec3) + 0 - e₀) = Real.exp (-1) := by simp [gR, he₀_norm]
    have hpoly_pos : 0 < polyR 0 0 e₀ ((0 : Vec3) + 0 - e₀) := by
      dsimp [polyR]; rw [hg_zero, hg_e, hg_m]
      nlinarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0), Real.exp_pos (-1)]
    exact ne_of_gt (mul_pos (sq_pos_of_pos hpoly_pos)
      (by dsimp; rw [hg_zero, hg_e, hg_m]; positivity))
  have hI_pos : 0 < ∫ p : Vec3 × Vec3 × Vec3, F p :=
    MeasureTheory.integral_pos_of_integrable_nonneg_ne_zero hF_cont hF_int hF_nonneg hF_nz
  have htriple : (∫ k₁ : Vec3, ∫ k₂ : Vec3, ∫ ξ₁ : Vec3,
        (n k₁ * n k₂ * (n ξ₁ + n (k₁ + k₂ - ξ₁)) -
          (n k₁ + n k₂) * n ξ₁ * n (k₁ + k₂ - ξ₁)) * ψ k₁ k₂ ξ₁ (k₁ + k₂ - ξ₁)) =
      ((∫ p : Vec3 × Vec3 × Vec3, F p : ℝ) : ℂ) := by
    simp_rw [hF_eq]
    rw [integral_triple_eq_prod (fun a b c ↦ ((F (a, b, c) : ℝ) : ℂ)) hF_int_c]
    exact integral_ofReal
  rw [htriple, Complex.real_smul, ← Complex.ofReal_mul]
  have hpref_nz : 2 * ε * (2 * Real.pi) ^ ((3 : ℝ) / 2) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hε) (ne_of_gt (Real.rpow_pos_of_pos (by positivity) _))
  exact Complex.ofReal_ne_zero.mpr (mul_ne_zero hpref_nz (ne_of_gt hI_pos))

end Proposition32

end Papers.arxiv_2605_02540
