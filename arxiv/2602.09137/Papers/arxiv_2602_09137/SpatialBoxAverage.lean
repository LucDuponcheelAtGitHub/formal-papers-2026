module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dušan Božić, Anubhav Dwivedi, Mihailo R.
   Jovanović, "From oblique-wave forcing to streak reinforcement: A perturbation-based
   frequency-response framework", arXiv:2602.09137 (v3), https://arxiv.org/abs/2602.09137, DOI:
   https://doi.org/10.1103/sgrw-g148. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09137.HigherOrderCascadeAndDns
public import Papers.arxiv_2602_09137.PerturbationHierarchy

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spatial Fourier Fields and Rectangular `(x, z)` Box Averaging (`app.mean-higher-order`)

Formalization of Fourier-mode real fields, Fourier cross-interaction operators `fourierNlCross`,
and rectangular `(x, z)`-box averaging `xzBoxAvg` used in Appendix L of Dušan Božić, Anubhav
Dwivedi, and Mihailo R. Jovanović (`arXiv:2602.09137v3`), under standard Lean axioms.

## Main declarations

* `fourierNlCross`, `realPartField`, `modePeriodLen`, `xzBoxAvg`,
  `xzBoxAvg_nlCross_realPartField`, `xzBoxAvg_nlSelf_realPartField`.

## Source correspondence

* Appendix L (`\label{app.mean-higher-order}`) of `arXiv:2602.09137v3`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_09137

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped Real Topology

section SpatialBoxAverage

/-- Fourier-space quadratic cross-interaction operator
`Ñ₂(u₁, u₂) = -(u₁ · ∇_{k₂}) u₂ - (u₂ · ∇_{k₁}) u₁`. -/
def fourierNlCross (k₁ k₂ : ℝ × ℝ) (u₁ u₂ : ℝ → Fin 3 → ℂ) (y : ℝ) : Fin 3 → ℂ :=
  -fourierConvect k₂ u₁ u₂ y - fourierConvect k₁ u₂ u₁ y

/-- Evaluation of `fourierNlCross` at component `j`. -/
@[simp, grind =]
theorem fourierNlCross_apply (k₁ k₂ : ℝ × ℝ) (u₁ u₂ : ℝ → Fin 3 → ℂ) (y : ℝ) (j : Fin 3) :
    fourierNlCross k₁ k₂ u₁ u₂ y j =
      -fourierConvect k₂ u₁ u₂ y j - fourierConvect k₁ u₂ u₁ y j := rfl

/-- Symmetry of `fourierNlCross` under exchanging `(k₁, u₁)` and `(k₂, u₂)`. -/
theorem fourierNlCross_comm (k₁ k₂ : ℝ × ℝ) (u₁ u₂ : ℝ → Fin 3 → ℂ) (y : ℝ) :
    fourierNlCross k₁ k₂ u₁ u₂ y = fourierNlCross k₂ k₁ u₂ u₁ y := by
  ext j
  simp only [fourierNlCross_apply]
  abel

/-- Real-valued single spatial harmonic field `x ↦ Re(a(y) exp(i (k_x x + k_z z)))` on
`EuclideanSpace ℝ (Fin 3)`. -/
def realPartField (k : ℝ × ℝ) (a : ℝ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j ↦
    (a (x 1) j * Complex.exp (Complex.I * (k.1 * x 0 + k.2 * x 2 : ℂ))).re

/-- Coordinate evaluation of `realPartField`. -/
@[simp, grind =]
theorem realPartField_apply (k : ℝ × ℝ) (a : ℝ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    realPartField k a x j =
      (a (x 1) j * Complex.exp (Complex.I * (k.1 * x 0 + k.2 * x 2 : ℂ))).re := rfl

/-- Fundamental averaging period `2π / κ` for nonzero wavenumber `κ`, or `1` when `κ = 0`. -/
def modePeriodLen (κ : ℝ) : ℝ :=
  if κ = 0 then 1 else 2 * Real.pi / κ

/-- Rectangular streamwise-spanwise box average
`(Lx⁻¹ * Lz⁻¹) • ∫₀^{Lx} ∫₀^{Lz} f(x, y, z) dz dx` at wall-normal height `y`. -/
def xzBoxAvg (Lx Lz : ℝ) (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (Lx⁻¹ * Lz⁻¹) • ∫ x in (0 : ℝ)..Lx, ∫ z in (0 : ℝ)..Lz, f !₂[x, y, z]

/-- Evaluation formula for `xzBoxAvg`. -/
theorem xzBoxAvg_apply (Lx Lz : ℝ) (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (y : ℝ) :
    xzBoxAvg Lx Lz f y =
      (Lx⁻¹ * Lz⁻¹) • ∫ x in (0 : ℝ)..Lx, ∫ z in (0 : ℝ)..Lz, f !₂[x, y, z] := rfl

private lemma modePeriodLen_ne_zero (κ : ℝ) : modePeriodLen κ ≠ 0 := by
  dsimp [modePeriodLen]
  split_ifs with h
  · norm_num
  · exact div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) h

private lemma ofReal_realPartField_apply (k : ℝ × ℝ) (a : ℝ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    (realPartField k a x j : ℂ) =
      (1 / 2 : ℂ) *
        (fourierMode k a x j + fourierMode (-k) (fun s i ↦ star (a s i)) x j) := by
  rw [realPartField_apply, fourierMode_apply, fourierMode_apply]
  have hexp_conj :
      Complex.exp (Complex.I * (((-k).1 : ℝ) * x 0 + ((-k).2 : ℝ) * x 2 : ℂ)) =
        star (Complex.exp (Complex.I * (k.1 * x 0 + k.2 * x 2 : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp only [Prod.fst_neg, Prod.snd_neg, map_mul, Complex.conj_I, map_add, Complex.conj_ofReal]
    push_cast
    ring
  rw [hexp_conj, mul_comm (star (a (x 1) j)), ← star_mul, Complex.star_def, Complex.add_conj]
  push_cast
  ring

private lemma differentiableAt_star_profile {a : ℝ → Fin 3 → ℂ} {y : ℝ}
    (ha : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ a s j) y) (j : Fin 3) :
    DifferentiableAt ℝ (fun s ↦ star (a s j)) y :=
  Complex.conjCLE.differentiableAt.comp y (ha j)

private lemma hasFDerivAt_realPartField (k : ℝ × ℝ) (a : ℝ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3))
    (ha : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ a s j) (x 1)) :
    HasFDerivAt (realPartField k a)
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun j ↦
          ((1 / 2 : ℝ) • Complex.reCLM).comp
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).comp
              (fderiv ℝ (fourierMode k a) x +
               fderiv ℝ (fourierMode (-k) (fun s i ↦ star (a s i))) x)))) x := by
  have h1 := (differentiableAt_fourierMode k a x ha).hasFDerivAt
  have h2 := (differentiableAt_fourierMode (-k) (fun s i ↦ star (a s i)) x
    (differentiableAt_star_profile ha)).hasFDerivAt
  have hsum := h1.add h2
  have hre : HasFDerivAt (fun w (j : Fin 3) ↦ realPartField k a w j)
      (ContinuousLinearMap.pi fun j ↦
        ((1 / 2 : ℝ) • Complex.reCLM).comp
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).comp
            (fderiv ℝ (fourierMode k a) x +
             fderiv ℝ (fourierMode (-k) (fun s i ↦ star (a s i))) x))) x := by
    rw [hasFDerivAt_pi]
    intro j
    have hj := ((1 / 2 : ℝ) • Complex.reCLM).hasFDerivAt.comp x
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℂ) j).hasFDerivAt.comp x hsum)
    refine hj.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
    have hof := ofReal_realPartField_apply k a w j
    have hre_of := congrArg Complex.re hof
    rw [Complex.ofReal_re] at hre_of
    dsimp only
    rw [hre_of]
    simp only [Function.comp_apply, smul_apply, Complex.reCLM_apply,
      smul_eq_mul, ContinuousLinearMap.proj_apply, Pi.add_apply]
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [h12, Complex.re_ofReal_mul]
  have hwrap : realPartField k a =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm ∘
        fun w (j : Fin 3) ↦ realPartField k a w j := by
    ext w j
    rfl
  rw [hwrap]
  exact (PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt.comp x hre

lemma differentiableAt_realPartField (k : ℝ × ℝ) (a : ℝ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3))
    (ha : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ a s j) (x 1)) :
    DifferentiableAt ℝ (realPartField k a) x :=
  (hasFDerivAt_realPartField k a x ha).differentiableAt

lemma fderiv_realPartField_single_ofReal (k : ℝ × ℝ) (a : ℝ → Fin 3 → ℂ)
    (x : EuclideanSpace ℝ (Fin 3))
    (ha : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ a s j) (x 1)) (m j : Fin 3) :
    ((fderiv ℝ (realPartField k a) x (EuclideanSpace.single m (1 : ℝ)) j : ℝ) : ℂ) =
      (1 / 2 : ℂ) *
        (fderiv ℝ (fourierMode k a) x (EuclideanSpace.single m (1 : ℝ)) j +
         fderiv ℝ (fourierMode (-k) (fun s i ↦ star (a s i))) x
           (EuclideanSpace.single m (1 : ℝ)) j) := by
  have haConj := differentiableAt_star_profile ha
  have hfd := (hasFDerivAt_realPartField k a x ha).fderiv
  have hcoord : fderiv ℝ (realPartField k a) x (EuclideanSpace.single m (1 : ℝ)) j =
      (1 / 2 : ℝ) *
        (fderiv ℝ (fourierMode k a) x (EuclideanSpace.single m (1 : ℝ)) j +
         fderiv ℝ (fourierMode (-k) (fun s i ↦ star (a s i))) x
           (EuclideanSpace.single m (1 : ℝ)) j).re := by
    rw [hfd]
    rfl
  rw [hcoord]
  have hsum_real :
      fderiv ℝ (fourierMode (-k) (fun s i ↦ star (a s i))) x (EuclideanSpace.single m (1 : ℝ)) j =
        star (fderiv ℝ (fourierMode k a) x (EuclideanSpace.single m (1 : ℝ)) j) := by
    rw [fderiv_fourierMode_single (-k) (fun s i ↦ star (a s i)) x haConj m j,
      fderiv_fourierMode_single k a x ha m j, star_mul]
    have hexp_c : Complex.exp (Complex.I * ((-k).1 * x 0 + (-k).2 * x 2 : ℂ)) =
        star (Complex.exp (Complex.I * (k.1 * x 0 + k.2 * x 2 : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [Prod.fst_neg, Prod.snd_neg, map_mul, Complex.conj_I, map_add, Complex.conj_ofReal]
      push_cast
      ring
    have hds : deriv (fun s ↦ starRingEnd ℂ (a s j)) (x 1) =
        starRingEnd ℂ (deriv (fun s ↦ a s j) (x 1)) := by
      change deriv (⇑Complex.conjCLE ∘ fun s ↦ a s j) (x 1) = _
      rw [(Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (x 1) (ha j).hasDerivAt).deriv]
      rfl
    rw [hexp_c]
    fin_cases m
    · dsimp [fourierGrad_apply]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
    · dsimp [fourierGrad_apply]
      simp only [hds]
      ring
    · dsimp [fourierGrad_apply]
      simp only [map_mul, Complex.conj_I, Complex.conj_ofReal]
      push_cast; ring
  rw [hsum_real, Complex.star_def, Complex.add_conj, Complex.ofReal_re]
  push_cast
  ring

lemma euclidean_eq_sum_single (v : EuclideanSpace ℝ (Fin 3)) :
    v = ∑ m : Fin 3, v m • EuclideanSpace.single m (1 : ℝ) := by
  ext i
  fin_cases i <;> simp [Fin.sum_univ_three]

private lemma directionalConvection_realPartField_ofReal (k₁ k₂ : ℝ × ℝ)
    (a b : ℝ → Fin 3 → ℂ) (x : EuclideanSpace ℝ (Fin 3))
    (hb : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ b s j) (x 1)) (j : Fin 3) :
    (TauCeti.PDE.directionalConvection (realPartField k₁ a) (realPartField k₂ b) x j : ℂ) =
      (1 / 4 : ℂ) *
        (fourierMode (k₁.1 + k₂.1, k₁.2 + k₂.2) (fourierConvect k₂ a b) x j +
         fourierMode (k₁.1 - k₂.1, k₁.2 - k₂.2)
           (fourierConvect (-k₂) a (fun s i ↦ star (b s i))) x j +
         fourierMode (-k₁.1 + k₂.1, -k₁.2 + k₂.2)
           (fourierConvect k₂ (fun s i ↦ star (a s i)) b) x j +
         fourierMode (-k₁.1 - k₂.1, -k₁.2 - k₂.2)
           (fourierConvect (-k₂) (fun s i ↦ star (a s i)) (fun s i ↦ star (b s i))) x j) := by
  have hbConj := differentiableAt_star_profile hb
  rw [TauCeti.PDE.directionalConvection_apply]
  conv_lhs =>
    rw [euclidean_eq_sum_single (realPartField k₁ a x), map_sum]
    simp only [map_smul]
  have hsum3 : ∀ (f : Fin 3 → EuclideanSpace ℝ (Fin 3)),
      ((∑ m : Fin 3, f m) j : ℂ) = ∑ m : Fin 3, (f m j : ℂ) := fun f ↦ by
    simp only [Fin.sum_univ_three, PiLp.add_apply, Complex.ofReal_add]
  rw [hsum3]
  have hcomp : ∀ u₁ u₂ : ℝ → Fin 3 → ℂ, ∀ κ₁ κ₂ : ℝ × ℝ,
      (∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ u₂ s i) (x 1)) →
      (∑ m : Fin 3, fourierMode κ₁ u₁ x m *
        fderiv ℝ (fourierMode κ₂ u₂) x (EuclideanSpace.single m (1 : ℝ)) j) =
      fourierMode (κ₁.1 + κ₂.1, κ₁.2 + κ₂.2) (fourierConvect κ₂ u₁ u₂) x j := by
    intro u₁ u₂ κ₁ κ₂ hu2
    have hm := congrFun (complexConvection_fourierMode κ₁ κ₂ u₁ u₂ x hu2) j
    simpa [complexConvection_apply, Finset.sum_apply, smul_eq_mul] using hm
  have h1 := hcomp a b k₁ k₂ hb
  have h2 := hcomp a (fun s i ↦ star (b s i)) k₁ (-k₂) hbConj
  have h3 := hcomp (fun s i ↦ star (a s i)) b (-k₁) k₂ hb
  have h4 := hcomp (fun s i ↦ star (a s i)) (fun s i ↦ star (b s i)) (-k₁) (-k₂) hbConj
  simp only [Prod.fst_neg, Prod.snd_neg, ← sub_eq_add_neg] at h2 h3 h4
  have hterm : ∀ m : Fin 3,
      ((realPartField k₁ a x m •
        fderiv ℝ (realPartField k₂ b) x (EuclideanSpace.single m (1 : ℝ))) j : ℂ) =
      ((1 / 2 : ℂ) * (fourierMode k₁ a x m +
        fourierMode (-k₁) (fun s i ↦ star (a s i)) x m)) *
      ((1 / 2 : ℂ) * (fderiv ℝ (fourierMode k₂ b) x (EuclideanSpace.single m (1 : ℝ)) j +
        fderiv ℝ (fourierMode (-k₂) (fun s i ↦ star (b s i))) x
          (EuclideanSpace.single m (1 : ℝ)) j)) := fun m ↦ by
    rw [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, ofReal_realPartField_apply,
      fderiv_realPartField_single_ofReal k₂ b x hb]
  simp_rw [hterm]
  calc ∑ m : Fin 3, ((1 / 2 : ℂ) * (fourierMode k₁ a x m +
          fourierMode (-k₁) (fun s i ↦ star (a s i)) x m)) *
          ((1 / 2 : ℂ) * (fderiv ℝ (fourierMode k₂ b) x (EuclideanSpace.single m 1) j +
          fderiv ℝ (fourierMode (-k₂) (fun s i ↦ star (b s i))) x
            (EuclideanSpace.single m 1) j))
      = (1 / 4 : ℂ) *
          ((∑ m : Fin 3, fourierMode k₁ a x m *
              fderiv ℝ (fourierMode k₂ b) x (EuclideanSpace.single m 1) j) +
           (∑ m : Fin 3, fourierMode k₁ a x m *
              fderiv ℝ (fourierMode (-k₂) (fun s i ↦ star (b s i))) x
                (EuclideanSpace.single m 1) j) +
           (∑ m : Fin 3, fourierMode (-k₁) (fun s i ↦ star (a s i)) x m *
              fderiv ℝ (fourierMode k₂ b) x (EuclideanSpace.single m 1) j) +
           (∑ m : Fin 3, fourierMode (-k₁) (fun s i ↦ star (a s i)) x m *
              fderiv ℝ (fourierMode (-k₂) (fun s i ↦ star (b s i))) x
                (EuclideanSpace.single m 1) j)) := by
        simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        ring
    _ = (1 / 4 : ℂ) *
          (fourierMode (k₁.1 + k₂.1, k₁.2 + k₂.2) (fourierConvect k₂ a b) x j +
           fourierMode (k₁.1 - k₂.1, k₁.2 - k₂.2)
             (fourierConvect (-k₂) a (fun s i ↦ star (b s i))) x j +
           fourierMode (-k₁.1 + k₂.1, -k₁.2 + k₂.2)
             (fourierConvect k₂ (fun s i ↦ star (a s i)) b) x j +
           fourierMode (-k₁.1 - k₂.1, -k₁.2 - k₂.2)
             (fourierConvect (-k₂) (fun s i ↦ star (a s i)) (fun s i ↦ star (b s i))) x j) := by
        rw [h1, h2, h3, h4]

private lemma intervalIntegral_exp_complex_mul (ω L : ℝ) (hL : L ≠ 0)
    (hperiod : ω = 0 ∨ ∃ m : ℤ, m ≠ 0 ∧ ω * L = 2 * Real.pi * m) :
    L⁻¹ * ∫ t in (0 : ℝ)..L, Complex.exp (Complex.I * (ω : ℂ) * t) =
      if ω = 0 then (1 : ℂ) else 0 := by
  rcases hperiod with rfl | ⟨m, hm, hper⟩
  · simp [hL]
  · have hω : ω ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hper
      exact mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
        (Int.cast_ne_zero.mpr hm) hper.symm
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hω)]
    have hc : Complex.I * (ω : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
    rw [integral_exp_mul_complex hc]
    have hperC : Complex.I * (ω : ℂ) * (L : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) := by
      have hc2 : (ω : ℂ) * (L : ℂ) = (2 * Real.pi * (m : ℝ) : ℂ) := by exact_mod_cast hper
      calc Complex.I * (ω : ℂ) * (L : ℂ) = Complex.I * ((ω : ℂ) * (L : ℂ)) := by ring
        _ = Complex.I * (2 * Real.pi * (m : ℝ) : ℂ) := by rw [hc2]
        _ = (m : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; ring
    rw [hperC, Complex.exp_int_mul_two_pi_mul_I]
    simp

lemma integral_re_exp_2d (Lz : ℝ) (c : ℂ) (κx κz : ℝ) (x : ℝ) :
    ∫ z in (0 : ℝ)..Lz, (c * Complex.exp (Complex.I * ((κx : ℂ) * x + (κz : ℂ) * z))).re =
      (c * Complex.exp (Complex.I * (κx : ℂ) * x) *
        ∫ z in (0 : ℝ)..Lz, Complex.exp (Complex.I * (κz : ℂ) * z)).re := by
  have hi : IntervalIntegrable
      (fun z : ℝ ↦ c * Complex.exp (Complex.I * ((κx : ℂ) * x + (κz : ℂ) * z))) volume 0 Lz :=
    (by fun_prop : Continuous _).intervalIntegrable 0 Lz
  change ∫ z in (0 : ℝ)..Lz,
    Complex.reCLM (c * Complex.exp (Complex.I * ((κx : ℂ) * x + (κz : ℂ) * z))) = _
  rw [Complex.reCLM.intervalIntegral_comp_comm hi, Complex.reCLM_apply]
  congr 1
  have hs : ∀ z : ℝ, c * Complex.exp (Complex.I * ((κx : ℂ) * x + (κz : ℂ) * z)) =
      (c * Complex.exp (Complex.I * (κx : ℂ) * x)) *
        Complex.exp (Complex.I * (κz : ℂ) * z) := fun z ↦ by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  simp_rw [hs, intervalIntegral.integral_const_mul]

lemma boxAvg_single_mode (Lx Lz : ℝ) (hLx : Lx ≠ 0) (hLz : Lz ≠ 0)
    (κ : ℝ × ℝ) (c : ℂ)
    (hx : κ.1 = 0 ∨ ∃ m : ℤ, m ≠ 0 ∧ κ.1 * Lx = 2 * Real.pi * m)
    (hz : κ.2 = 0 ∨ ∃ m : ℤ, m ≠ 0 ∧ κ.2 * Lz = 2 * Real.pi * m) :
    (Lx⁻¹ * Lz⁻¹ : ℝ) *
        ∫ x in (0 : ℝ)..Lx, ∫ z in (0 : ℝ)..Lz,
          (c * Complex.exp (Complex.I * (κ.1 * x + κ.2 * z : ℂ))).re =
      if κ.1 = 0 ∧ κ.2 = 0 then c.re else 0 := by
  simp_rw [integral_re_exp_2d Lz c κ.1 κ.2]
  set Iz : ℂ := ∫ z in (0 : ℝ)..Lz, Complex.exp (Complex.I * (κ.2 : ℂ) * z)
  have hi_x : IntervalIntegrable
      (fun x : ℝ ↦ c * Complex.exp (Complex.I * (κ.1 : ℂ) * x) * Iz) volume 0 Lx :=
    (by fun_prop : Continuous _).intervalIntegrable 0 Lx
  change (Lx⁻¹ * Lz⁻¹ : ℝ) * ∫ x in (0 : ℝ)..Lx,
    Complex.reCLM (c * Complex.exp (Complex.I * (κ.1 : ℂ) * x) * Iz) = _
  rw [Complex.reCLM.intervalIntegral_comp_comm hi_x, Complex.reCLM_apply]
  have hmul : ∀ x : ℝ, c * Complex.exp (Complex.I * (κ.1 : ℂ) * x) * Iz =
      (c * Iz) * Complex.exp (Complex.I * (κ.1 : ℂ) * x) := fun _ ↦ by ring
  simp_rw [hmul, intervalIntegral.integral_const_mul]
  have hs : ((Lx⁻¹ * Lz⁻¹ : ℝ) : ℂ) * (c * Iz * ∫ x in (0 : ℝ)..Lx,
        Complex.exp (Complex.I * (κ.1 : ℂ) * x)) =
      c * (((Lx⁻¹ : ℝ) : ℂ) * ∫ x in (0 : ℝ)..Lx, Complex.exp (Complex.I * (κ.1 : ℂ) * x)) *
        (((Lz⁻¹ : ℝ) : ℂ) * Iz) := by
    push_cast; ring
  rw [← Complex.re_ofReal_mul, hs, intervalIntegral_exp_complex_mul κ.1 Lx hLx hx,
    intervalIntegral_exp_complex_mul κ.2 Lz hLz hz]
  split_ifs with h1 h2 h3 <;> simp_all

private lemma period_cond_of_mode (k : ℝ × ℝ) (s : ℤ) (hs : s ≠ 0) :
    (s : ℝ) * k.1 = 0 ∨
      ∃ m : ℤ, m ≠ 0 ∧ ((s : ℝ) * k.1) * modePeriodLen k.1 = 2 * Real.pi * m := by
  by_cases hk : k.1 = 0
  · left; simp [hk]
  · right
    refine ⟨s, hs, ?_⟩
    rw [modePeriodLen, ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
    field_simp [hk]

lemma period_cond_of_int_mul (p : ℤ) (kx : ℝ) (hkx : kx ≠ 0) :
    (p : ℝ) * kx = 0 ∨
      ∃ m : ℤ, m ≠ 0 ∧ ((p : ℝ) * kx) * (2 * Real.pi / kx) = 2 * Real.pi * m := by
  rcases eq_or_ne p 0 with rfl | hp
  · left; simp
  · right; refine ⟨p, hp, ?_⟩; field_simp [hkx]

/-- Iterated `(x, z)`-box interval integrability at wall-normal height `y` over `[0, Lx] × [0, Lz]`.
-/
def IsXZBoxIntegrable (Lx Lz y : ℝ)
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ x : ℝ, IntervalIntegrable (fun z ↦ f !₂[x, y, z]) volume 0 Lz) ∧
  IntervalIntegrable (fun x ↦ ∫ z in (0 : ℝ)..Lz, f !₂[x, y, z]) volume 0 Lx

lemma isXZBoxIntegrable_add {Lx Lz y : ℝ}
    {f g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : IsXZBoxIntegrable Lx Lz y f) (hg : IsXZBoxIntegrable Lx Lz y g) :
    IsXZBoxIntegrable Lx Lz y (f + g) := by
  refine ⟨fun x ↦ (hf.1 x).add (hg.1 x), ?_⟩
  have hsum : (fun x ↦ ∫ z in (0 : ℝ)..Lz, (f + g) !₂[x, y, z]) =
      fun x ↦ (∫ z in (0 : ℝ)..Lz, f !₂[x, y, z]) + ∫ z in (0 : ℝ)..Lz, g !₂[x, y, z] := by
    funext x
    exact intervalIntegral.integral_add (hf.1 x) (hg.1 x)
  rw [hsum]
  exact hf.2.add hg.2

private lemma isXZBoxIntegrable_smul {Lx Lz y : ℝ} (c : ℝ)
    {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : IsXZBoxIntegrable Lx Lz y f) :
    IsXZBoxIntegrable Lx Lz y (c • f) := by
  refine ⟨fun x ↦ (hf.1 x).smul c, ?_⟩
  have hsm : (fun x ↦ ∫ z in (0 : ℝ)..Lz, (c • f) !₂[x, y, z]) =
      fun x ↦ c • ∫ z in (0 : ℝ)..Lz, f !₂[x, y, z] := by
    funext x
    exact intervalIntegral.integral_smul c fun z ↦ f !₂[x, y, z]
  rw [hsm]
  exact hf.2.smul c

private lemma isXZBoxIntegrable_congr {Lx Lz y : ℝ}
    {f g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : ∀ x z : ℝ, f !₂[x, y, z] = g !₂[x, y, z])
    (hf : IsXZBoxIntegrable Lx Lz y f) : IsXZBoxIntegrable Lx Lz y g := by
  refine ⟨fun x ↦ (hf.1 x).congr fun z _ ↦ h x z, ?_⟩
  exact hf.2.congr fun x _ ↦ intervalIntegral.integral_congr fun z _ ↦ h x z

lemma xzBoxAvg_add {Lx Lz y : ℝ}
    {f g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : IsXZBoxIntegrable Lx Lz y f) (hg : IsXZBoxIntegrable Lx Lz y g) :
    xzBoxAvg Lx Lz (f + g) y = xzBoxAvg Lx Lz f y + xzBoxAvg Lx Lz g y := by
  simp only [xzBoxAvg, Pi.add_apply]
  have hz : ∀ x : ℝ, ∫ z in (0 : ℝ)..Lz, (f !₂[x, y, z] + g !₂[x, y, z]) =
      (∫ z in (0 : ℝ)..Lz, f !₂[x, y, z]) + ∫ z in (0 : ℝ)..Lz, g !₂[x, y, z] :=
    fun x ↦ intervalIntegral.integral_add (hf.1 x) (hg.1 x)
  simp_rw [hz]
  rw [intervalIntegral.integral_add hf.2 hg.2, smul_add]

lemma xzBoxAvg_congr {Lx Lz y : ℝ}
    {f g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : ∀ x z : ℝ, f !₂[x, y, z] = g !₂[x, y, z]) :
    xzBoxAvg Lx Lz f y = xzBoxAvg Lx Lz g y := by
  simp only [xzBoxAvg]
  congr 1
  exact intervalIntegral.integral_congr fun x _ ↦
    intervalIntegral.integral_congr fun z _ ↦ h x z

private lemma directionalConvection_realPartField_coord (k₁ k₂ : ℝ × ℝ)
    (a b : ℝ → Fin 3 → ℂ) (y x z : ℝ)
    (hb : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ b s j) y) (j : Fin 3) :
    TauCeti.PDE.directionalConvection (realPartField k₁ a) (realPartField k₂ b) !₂[x, y, z] j =
      ((1 / 4 : ℂ) * fourierConvect k₂ a b y j *
        Complex.exp (Complex.I * ((k₁.1 + k₂.1) * x + (k₁.2 + k₂.2) * z : ℂ))).re +
      ((1 / 4 : ℂ) * fourierConvect (-k₂) a (fun s i ↦ star (b s i)) y j *
        Complex.exp (Complex.I * ((k₁.1 - k₂.1) * x + (k₁.2 - k₂.2) * z : ℂ))).re +
      ((1 / 4 : ℂ) * fourierConvect k₂ (fun s i ↦ star (a s i)) b y j *
        Complex.exp (Complex.I * ((-k₁.1 + k₂.1) * x + (-k₁.2 + k₂.2) * z : ℂ))).re +
      ((1 / 4 : ℂ) * fourierConvect (-k₂)
        (fun s i ↦ star (a s i)) (fun s i ↦ star (b s i)) y j *
        Complex.exp (Complex.I * ((-k₁.1 - k₂.1) * x + (-k₁.2 - k₂.2) * z : ℂ))).re := by
  have hy : !₂[x, y, z] 1 = y := rfl
  have hof := directionalConvection_realPartField_ofReal k₁ k₂ a b !₂[x, y, z] (hy ▸ hb) j
  have hre := congrArg Complex.re hof
  rw [Complex.ofReal_re] at hre
  rw [hre]
  simp only [mul_add, Complex.add_re, fourierMode_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_neg]
  simp only [← mul_assoc]

private lemma intervalIntegral_add4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ f₃ f₄ : ℝ → E} {a b : ℝ}
    (h₁ : IntervalIntegrable f₁ volume a b) (h₂ : IntervalIntegrable f₂ volume a b)
    (h₃ : IntervalIntegrable f₃ volume a b) (h₄ : IntervalIntegrable f₄ volume a b) :
    ∫ t in a..b, (f₁ t + f₂ t + f₃ t + f₄ t) =
      (∫ t in a..b, f₁ t) + (∫ t in a..b, f₂ t) + (∫ t in a..b, f₃ t) +
        (∫ t in a..b, f₄ t) := by
  rw [intervalIntegral.integral_add ((h₁.add h₂).add h₃) h₄,
    intervalIntegral.integral_add (h₁.add h₂) h₃, intervalIntegral.integral_add h₁ h₂]

private lemma intervalIntegral_dc_realPartField_z (Lz y : ℝ) (k₁ k₂ : ℝ × ℝ)
    (a b : ℝ → Fin 3 → ℂ) (hb : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ b s j) y)
    (j : Fin 3) (x : ℝ) :
    ∫ z in (0 : ℝ)..Lz, TauCeti.PDE.directionalConvection
        (realPartField k₁ a) (realPartField k₂ b) !₂[x, y, z] j =
      (∫ z in (0 : ℝ)..Lz, ((1 / 4 : ℂ) * fourierConvect k₂ a b y j *
        Complex.exp (Complex.I * ((k₁.1 + k₂.1) * x + (k₁.2 + k₂.2) * z : ℂ))).re) +
      (∫ z in (0 : ℝ)..Lz, ((1 / 4 : ℂ) *
        fourierConvect (-k₂) a (fun s i ↦ star (b s i)) y j *
        Complex.exp (Complex.I * ((k₁.1 - k₂.1) * x + (k₁.2 - k₂.2) * z : ℂ))).re) +
      (∫ z in (0 : ℝ)..Lz, ((1 / 4 : ℂ) *
        fourierConvect k₂ (fun s i ↦ star (a s i)) b y j *
        Complex.exp (Complex.I * ((-k₁.1 + k₂.1) * x + (-k₁.2 + k₂.2) * z : ℂ))).re) +
      (∫ z in (0 : ℝ)..Lz, ((1 / 4 : ℂ) *
        fourierConvect (-k₂) (fun s i ↦ star (a s i)) (fun s i ↦ star (b s i)) y j *
        Complex.exp (Complex.I * ((-k₁.1 - k₂.1) * x + (-k₁.2 - k₂.2) * z : ℂ))).re) := by
  have hcoord : (fun z : ℝ ↦ TauCeti.PDE.directionalConvection
      (realPartField k₁ a) (realPartField k₂ b) !₂[x, y, z] j) =
      fun z : ℝ ↦
        ((1 / 4 : ℂ) * fourierConvect k₂ a b y j *
          Complex.exp (Complex.I * ((k₁.1 + k₂.1) * x + (k₁.2 + k₂.2) * z : ℂ))).re +
        ((1 / 4 : ℂ) * fourierConvect (-k₂) a (fun s i ↦ star (b s i)) y j *
          Complex.exp (Complex.I * ((k₁.1 - k₂.1) * x + (k₁.2 - k₂.2) * z : ℂ))).re +
        ((1 / 4 : ℂ) * fourierConvect k₂ (fun s i ↦ star (a s i)) b y j *
          Complex.exp (Complex.I * ((-k₁.1 + k₂.1) * x + (-k₁.2 + k₂.2) * z : ℂ))).re +
        ((1 / 4 : ℂ) * fourierConvect (-k₂)
          (fun s i ↦ star (a s i)) (fun s i ↦ star (b s i)) y j *
          Complex.exp (Complex.I * ((-k₁.1 - k₂.1) * x + (-k₁.2 - k₂.2) * z : ℂ))).re :=
    funext fun z ↦ directionalConvection_realPartField_coord k₁ k₂ a b y x z hb j
  rw [hcoord]
  exact intervalIntegral_add4
    ((by fun_prop : Continuous _).intervalIntegrable 0 Lz)
    ((by fun_prop : Continuous _).intervalIntegrable 0 Lz)
    ((by fun_prop : Continuous _).intervalIntegrable 0 Lz)
    ((by fun_prop : Continuous _).intervalIntegrable 0 Lz)

private lemma isXZBoxIntegrable_dc_realPartField (Lx Lz y : ℝ) (k₁ k₂ : ℝ × ℝ)
    (a b : ℝ → Fin 3 → ℂ) (hb : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ b s j) y) :
    IsXZBoxIntegrable Lx Lz y
      (TauCeti.PDE.directionalConvection (realPartField k₁ a) (realPartField k₂ b)) := by
  have hcont_j : ∀ j : Fin 3, ∀ x : ℝ, Continuous fun z : ℝ ↦
      TauCeti.PDE.directionalConvection (realPartField k₁ a) (realPartField k₂ b) !₂[x, y, z] j :=
    fun j x ↦ by
      have hcoord : (fun z : ℝ ↦ TauCeti.PDE.directionalConvection
          (realPartField k₁ a) (realPartField k₂ b) !₂[x, y, z] j) =
          fun z : ℝ ↦
            ((1 / 4 : ℂ) * fourierConvect k₂ a b y j *
              Complex.exp (Complex.I * ((k₁.1 + k₂.1) * x + (k₁.2 + k₂.2) * z : ℂ))).re +
            ((1 / 4 : ℂ) * fourierConvect (-k₂) a (fun s i ↦ star (b s i)) y j *
              Complex.exp (Complex.I * ((k₁.1 - k₂.1) * x + (k₁.2 - k₂.2) * z : ℂ))).re +
            ((1 / 4 : ℂ) * fourierConvect k₂ (fun s i ↦ star (a s i)) b y j *
              Complex.exp (Complex.I * ((-k₁.1 + k₂.1) * x + (-k₁.2 + k₂.2) * z : ℂ))).re +
            ((1 / 4 : ℂ) * fourierConvect (-k₂)
              (fun s i ↦ star (a s i)) (fun s i ↦ star (b s i)) y j *
              Complex.exp (Complex.I * ((-k₁.1 - k₂.1) * x + (-k₁.2 - k₂.2) * z : ℂ))).re :=
        funext fun z ↦ directionalConvection_realPartField_coord k₁ k₂ a b y x z hb j
      rw [hcoord]
      fun_prop
  have hcont_z : ∀ x : ℝ, Continuous fun z : ℝ ↦
      TauCeti.PDE.directionalConvection (realPartField k₁ a) (realPartField k₂ b) !₂[x, y, z] :=
    fun x ↦ (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun j ↦ hcont_j j x)
  refine ⟨fun x ↦ (hcont_z x).intervalIntegrable 0 Lz, ?_⟩
  have hcont_x_j : ∀ j : Fin 3, Continuous fun x : ℝ ↦
      (∫ z in (0 : ℝ)..Lz, TauCeti.PDE.directionalConvection
        (realPartField k₁ a) (realPartField k₂ b) !₂[x, y, z]) j := by
    intro j
    have hcomm : ∀ x : ℝ,
        (∫ z in (0 : ℝ)..Lz, TauCeti.PDE.directionalConvection
          (realPartField k₁ a) (realPartField k₂ b) !₂[x, y, z]) j =
        ∫ z in (0 : ℝ)..Lz, TauCeti.PDE.directionalConvection
          (realPartField k₁ a) (realPartField k₂ b) !₂[x, y, z] j := fun x ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) j).intervalIntegral_comp_comm
        ((hcont_z x).intervalIntegrable 0 Lz)).symm
    simp_rw [hcomm, intervalIntegral_dc_realPartField_z Lz y k₁ k₂ a b hb j,
      ← Complex.ofReal_neg, ← Complex.ofReal_add, ← Complex.ofReal_sub, integral_re_exp_2d]
    fun_prop
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp
    (continuous_pi hcont_x_j)).intervalIntegrable 0 Lx

lemma isXZBoxIntegrable_nlCross_realPartField (Lx Lz y : ℝ) (k₁ k₂ : ℝ × ℝ)
    (a b : ℝ → Fin 3 → ℂ)
    (ha : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ a s j) y)
    (hb : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ b s j) y) :
    IsXZBoxIntegrable Lx Lz y (nlCross (realPartField k₁ a) (realPartField k₂ b)) := by
  have h1 :=
    isXZBoxIntegrable_smul (-1 : ℝ) (isXZBoxIntegrable_dc_realPartField Lx Lz y k₁ k₂ a b hb)
  have h2 :=
    isXZBoxIntegrable_smul (-1 : ℝ) (isXZBoxIntegrable_dc_realPartField Lx Lz y k₂ k₁ b a ha)
  refine isXZBoxIntegrable_congr (fun x z ↦ ?_) (isXZBoxIntegrable_add h1 h2)
  ext j
  simp only [Pi.add_apply, neg_smul, one_smul, PiLp.add_apply, Pi.neg_apply, PiLp.neg_apply,
    nlCross_apply, PiLp.sub_apply]
  ring

lemma isXZBoxIntegrable_nlSelf_realPartField (Lx Lz y : ℝ) (k : ℝ × ℝ)
    (a : ℝ → Fin 3 → ℂ) (ha : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ a s j) y) :
    IsXZBoxIntegrable Lx Lz y (nlSelf (realPartField k a)) := by
  refine isXZBoxIntegrable_congr (fun x z ↦ ?_)
    (isXZBoxIntegrable_smul (1 / 2 : ℝ)
      (isXZBoxIntegrable_nlCross_realPartField Lx Lz y k k a a ha ha))
  have hs := nlCross_self (realPartField k a) !₂[x, y, z]
  ext j
  have hsj := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v j) hs
  simp only [PiLp.smul_apply, smul_eq_mul] at hsj
  simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
  linarith

private lemma period_cond_congr {a b L : ℝ} (h : a = b) :
    (a = 0 ∨ ∃ m : ℤ, m ≠ 0 ∧ a * L = 2 * Real.pi * m) →
      (b = 0 ∨ ∃ m : ℤ, m ≠ 0 ∧ b * L = 2 * Real.pi * m) := by
  subst h
  exact id

private lemma directionalConvection_realPartField_boxAvg (Lx Lz y : ℝ)
    (hLx : Lx ≠ 0) (hLz : Lz ≠ 0) (u₁ u₂ : ℝ → Fin 3 → ℂ) (κ₁ κ₂ : ℝ × ℝ)
    (hu2 : ∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ u₂ s i) y)
    (p1x : κ₁.1 + κ₂.1 = 0 ∨ ∃ m : ℤ, m ≠ 0 ∧ (κ₁.1 + κ₂.1) * Lx = 2 * Real.pi * m)
    (p1z : κ₁.2 + κ₂.2 = 0 ∨ ∃ m : ℤ, m ≠ 0 ∧ (κ₁.2 + κ₂.2) * Lz = 2 * Real.pi * m)
    (p2x : κ₁.1 - κ₂.1 = 0 ∨ ∃ m : ℤ, m ≠ 0 ∧ (κ₁.1 - κ₂.1) * Lx = 2 * Real.pi * m)
    (p2z : κ₁.2 - κ₂.2 = 0 ∨ ∃ m : ℤ, m ≠ 0 ∧ (κ₁.2 - κ₂.2) * Lz = 2 * Real.pi * m)
    (p3x : -κ₁.1 + κ₂.1 = 0 ∨ ∃ m : ℤ, m ≠ 0 ∧ (-κ₁.1 + κ₂.1) * Lx = 2 * Real.pi * m)
    (p3z : -κ₁.2 + κ₂.2 = 0 ∨ ∃ m : ℤ, m ≠ 0 ∧ (-κ₁.2 + κ₂.2) * Lz = 2 * Real.pi * m)
    (p4x : -κ₁.1 - κ₂.1 = 0 ∨ ∃ m : ℤ, m ≠ 0 ∧ (-κ₁.1 - κ₂.1) * Lx = 2 * Real.pi * m)
    (p4z : -κ₁.2 - κ₂.2 = 0 ∨ ∃ m : ℤ, m ≠ 0 ∧ (-κ₁.2 - κ₂.2) * Lz = 2 * Real.pi * m)
    (padd : κ₁.1 + κ₂.1 ≠ 0 ∨ κ₁.2 + κ₂.2 ≠ 0) (j : Fin 3) :
    (Lx⁻¹ * Lz⁻¹) * ∫ x in (0 : ℝ)..Lx, ∫ z in (0 : ℝ)..Lz,
      TauCeti.PDE.directionalConvection (realPartField κ₁ u₁) (realPartField κ₂ u₂)
        !₂[x, y, z] j =
    if κ₁.1 - κ₂.1 = 0 ∧ κ₁.2 - κ₂.2 = 0 then
      ((1 / 4 : ℂ) * fourierConvect (-κ₂) u₁ (fun s i ↦ star (u₂ s i)) y j).re +
      ((1 / 4 : ℂ) * fourierConvect κ₂ (fun s i ↦ star (u₁ s i)) u₂ y j).re
    else 0 := by
  simp_rw [intervalIntegral_dc_realPartField_z Lz y κ₁ κ₂ u₁ u₂ hu2 j]
  have hx_i : ∀ (c : ℂ) (κx κz : ℝ), IntervalIntegrable (fun x : ℝ ↦ ∫ z in (0 : ℝ)..Lz,
      (c * Complex.exp (Complex.I * (κx * x + κz * z : ℂ))).re) volume 0 Lx :=
    fun c κx κz ↦ by
      simp_rw [integral_re_exp_2d Lz c κx κz]
      exact (by fun_prop : Continuous _).intervalIntegrable 0 Lx
  have hx1 := hx_i ((1 / 4 : ℂ) * fourierConvect κ₂ u₁ u₂ y j) (κ₁.1 + κ₂.1) (κ₁.2 + κ₂.2)
  have hx2 := hx_i ((1 / 4 : ℂ) * fourierConvect (-κ₂) u₁ (fun s i ↦ star (u₂ s i)) y j)
    (κ₁.1 - κ₂.1) (κ₁.2 - κ₂.2)
  have hx3 := hx_i ((1 / 4 : ℂ) * fourierConvect κ₂ (fun s i ↦ star (u₁ s i)) u₂ y j)
    (-κ₁.1 + κ₂.1) (-κ₁.2 + κ₂.2)
  have hx4 := hx_i ((1 / 4 : ℂ) * fourierConvect (-κ₂)
    (fun s i ↦ star (u₁ s i)) (fun s i ↦ star (u₂ s i)) y j) (-κ₁.1 - κ₂.1) (-κ₁.2 - κ₂.2)
  simp_rw [← Complex.ofReal_neg, ← Complex.ofReal_add, ← Complex.ofReal_sub]
  rw [intervalIntegral_add4 hx1 hx2 hx3 hx4, mul_add, mul_add, mul_add]
  rw [boxAvg_single_mode Lx Lz hLx hLz (κ₁.1 + κ₂.1, κ₁.2 + κ₂.2) _ p1x p1z,
    boxAvg_single_mode Lx Lz hLx hLz (κ₁.1 - κ₂.1, κ₁.2 - κ₂.2) _ p2x p2z,
    boxAvg_single_mode Lx Lz hLx hLz (-κ₁.1 + κ₂.1, -κ₁.2 + κ₂.2) _ p3x p3z,
    boxAvg_single_mode Lx Lz hLx hLz (-κ₁.1 - κ₂.1, -κ₁.2 - κ₂.2) _ p4x p4z]
  have h1_neg : ¬ (κ₁.1 + κ₂.1 = 0 ∧ κ₁.2 + κ₂.2 = 0) := fun ⟨ha0, hb0⟩ ↦
    padd.elim (fun h ↦ h ha0) (fun h ↦ h hb0)
  have h4_neg : ¬ (-κ₁.1 - κ₂.1 = 0 ∧ -κ₁.2 - κ₂.2 = 0) := by
    rintro ⟨ha0, hb0⟩
    exact padd.elim (fun h ↦ h (by linarith)) (fun h ↦ h (by linarith))
  have h3_eq : (-κ₁.1 + κ₂.1 = 0 ∧ -κ₁.2 + κ₂.2 = 0) ↔
      (κ₁.1 - κ₂.1 = 0 ∧ κ₁.2 - κ₂.2 = 0) := by
    constructor <;> rintro ⟨hx0, hz0⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1_neg),
    ite_eq_right_iff.mpr (fun h ↦ absurd h h4_neg), if_congr h3_eq rfl rfl]
  split_ifs <;> ring

lemma realPartField_nlCross_boxAvg_of_periods (Lx Lz : ℝ) (hLx : Lx ≠ 0) (hLz : Lz ≠ 0)
    (k₁ k₂ : ℝ × ℝ) (a b : ℝ → Fin 3 → ℂ) (y : ℝ)
    (ha : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ a s j) y)
    (hb : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ b s j) y)
    (h1x : (k₁.1 + k₂.1) = 0 ∨ ∃ m : ℤ, m ≠ 0 ∧ (k₁.1 + k₂.1) * Lx = 2 * Real.pi * m)
    (h1z : (k₁.2 + k₂.2) = 0 ∨ ∃ m : ℤ, m ≠ 0 ∧ (k₁.2 + k₂.2) * Lz = 2 * Real.pi * m)
    (h2x : (k₁.1 - k₂.1) = 0 ∨ ∃ m : ℤ, m ≠ 0 ∧ (k₁.1 - k₂.1) * Lx = 2 * Real.pi * m)
    (h2z : (k₁.2 - k₂.2) = 0 ∨ ∃ m : ℤ, m ≠ 0 ∧ (k₁.2 - k₂.2) * Lz = 2 * Real.pi * m)
    (hadd_ne : k₁.1 + k₂.1 ≠ 0 ∨ k₁.2 + k₂.2 ≠ 0) :
    xzBoxAvg Lx Lz (nlCross (realPartField k₁ a) (realPartField k₂ b)) y =
      if k₁.1 - k₂.1 = 0 ∧ k₁.2 - k₂.2 = 0 then
        (1 / 4 : ℝ) • WithLp.toLp 2 fun j ↦
          (fourierNlCross k₁ (-k₁) a (fun s i ↦ star (b s i)) y j +
           fourierNlCross k₁ (-k₁) b (fun s i ↦ star (a s i)) y j).re
      else 0 := by
  have hneg_p : ∀ {a L : ℝ},
      (a = 0 ∨ ∃ m : ℤ, m ≠ 0 ∧ a * L = 2 * Real.pi * m) →
      (-a = 0 ∨ ∃ m : ℤ, m ≠ 0 ∧ -a * L = 2 * Real.pi * m) := by
    rintro a L (h | ⟨m, hm, heq⟩)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨-m, neg_ne_zero.mpr hm, by push_cast; linarith⟩
  have h3x : (-k₁.1 + k₂.1) = 0 ∨ ∃ m : ℤ, m ≠ 0 ∧ (-k₁.1 + k₂.1) * Lx = 2 * Real.pi * m :=
    period_cond_congr (by ring) (hneg_p h2x)
  have h3z : (-k₁.2 + k₂.2) = 0 ∨ ∃ m : ℤ, m ≠ 0 ∧ (-k₁.2 + k₂.2) * Lz = 2 * Real.pi * m :=
    period_cond_congr (by ring) (hneg_p h2z)
  have h4x : (-k₁.1 - k₂.1) = 0 ∨ ∃ m : ℤ, m ≠ 0 ∧ (-k₁.1 - k₂.1) * Lx = 2 * Real.pi * m :=
    period_cond_congr (by ring) (hneg_p h1x)
  have h4z : (-k₁.2 - k₂.2) = 0 ∨ ∃ m : ℤ, m ≠ 0 ∧ (-k₁.2 - k₂.2) * Lz = 2 * Real.pi * m :=
    period_cond_congr (by ring) (hneg_p h1z)
  have hid1 := isXZBoxIntegrable_dc_realPartField Lx Lz y k₁ k₂ a b hb
  have hid2 := isXZBoxIntegrable_dc_realPartField Lx Lz y k₂ k₁ b a ha
  have hin := isXZBoxIntegrable_nlCross_realPartField Lx Lz y k₁ k₂ a b ha hb
  ext j
  simp only [xzBoxAvg, PiLp.smul_apply, smul_eq_mul]
  change Lx⁻¹ * Lz⁻¹ * (EuclideanSpace.proj (𝕜 := ℝ) j)
      (∫ x in (0 : ℝ)..Lx, ∫ z in (0 : ℝ)..Lz,
        nlCross (realPartField k₁ a) (realPartField k₂ b) !₂[x, y, z]) = _
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) j).intervalIntegral_comp_comm hin.2]
  have hz_eq : ∀ x : ℝ,
      (EuclideanSpace.proj (𝕜 := ℝ) j)
        (∫ z in (0 : ℝ)..Lz, nlCross (realPartField k₁ a) (realPartField k₂ b) !₂[x, y, z]) =
      -(∫ z in (0 : ℝ)..Lz, TauCeti.PDE.directionalConvection
          (realPartField k₁ a) (realPartField k₂ b) !₂[x, y, z] j) -
        (∫ z in (0 : ℝ)..Lz, TauCeti.PDE.directionalConvection
          (realPartField k₂ b) (realPartField k₁ a) !₂[x, y, z] j) := by
    intro x
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) j).intervalIntegral_comp_comm (hin.1 x)]
    have h1j : IntervalIntegrable (fun z ↦ -(TauCeti.PDE.directionalConvection
        (realPartField k₁ a) (realPartField k₂ b) !₂[x, y, z] j)) volume 0 Lz :=
      ⟨((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (hid1.1 x).1).neg,
       ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (hid1.1 x).2).neg⟩
    have h2j : IntervalIntegrable (fun z ↦ TauCeti.PDE.directionalConvection
        (realPartField k₂ b) (realPartField k₁ a) !₂[x, y, z] j) volume 0 Lz :=
      ⟨(EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (hid2.1 x).1,
       (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp (hid2.1 x).2⟩
    change ∫ z in (0 : ℝ)..Lz, nlCross (realPartField k₁ a) (realPartField k₂ b) !₂[x, y, z] j = _
    simp only [nlCross_apply, PiLp.sub_apply, PiLp.neg_apply]
    exact (intervalIntegral.integral_sub h1j h2j).trans (by rw [intervalIntegral.integral_neg])
  simp_rw [hz_eq]
  have hx_i : ∀ {f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)},
      IsXZBoxIntegrable Lx Lz y f →
      IntervalIntegrable (fun x ↦ ∫ z in (0 : ℝ)..Lz, f !₂[x, y, z] j) volume 0 Lx := by
    intro f hf
    have h : IntervalIntegrable (fun x ↦ (EuclideanSpace.proj (𝕜 := ℝ) j)
        (∫ z in (0 : ℝ)..Lz, f !₂[x, y, z])) volume 0 Lx :=
      ⟨(EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hf.2.1,
       (EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp hf.2.2⟩
    exact h.congr fun x _ ↦
      ((EuclideanSpace.proj (𝕜 := ℝ) j).intervalIntegral_comp_comm (hf.1 x)).symm
  have hx1j : IntervalIntegrable
      (fun x ↦ -(∫ z in (0 : ℝ)..Lz, TauCeti.PDE.directionalConvection
        (realPartField k₁ a) (realPartField k₂ b) !₂[x, y, z] j)) volume 0 Lx :=
    (hx_i hid1).neg
  have hsub_eq : (∫ x in (0 : ℝ)..Lx,
      (-∫ z in (0 : ℝ)..Lz, TauCeti.PDE.directionalConvection
          (realPartField k₁ a) (realPartField k₂ b) !₂[x, y, z] j) -
        ∫ z in (0 : ℝ)..Lz, TauCeti.PDE.directionalConvection
          (realPartField k₂ b) (realPartField k₁ a) !₂[x, y, z] j) =
      (-∫ x in (0 : ℝ)..Lx, ∫ z in (0 : ℝ)..Lz, TauCeti.PDE.directionalConvection
          (realPartField k₁ a) (realPartField k₂ b) !₂[x, y, z] j) -
        ∫ x in (0 : ℝ)..Lx, ∫ z in (0 : ℝ)..Lz, TauCeti.PDE.directionalConvection
          (realPartField k₂ b) (realPartField k₁ a) !₂[x, y, z] j := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_sub hx1j (hx_i hid2)
  rw [hsub_eq, mul_sub, mul_neg]
  have h1 := directionalConvection_realPartField_boxAvg Lx Lz y hLx hLz a b k₁ k₂ hb
    h1x h1z h2x h2z h3x h3z h4x h4z hadd_ne j
  have h2 := directionalConvection_realPartField_boxAvg Lx Lz y hLx hLz b a k₂ k₁ ha
    (period_cond_congr (by ring) h1x) (period_cond_congr (by ring) h1z)
    (period_cond_congr (by ring) h3x) (period_cond_congr (by ring) h3z)
    (period_cond_congr (by ring) h2x) (period_cond_congr (by ring) h2z)
    (period_cond_congr (by ring) h4x) (period_cond_congr (by ring) h4z)
    (by rcases hadd_ne with ha0 | hb0
        · left; intro h; exact ha0 (by linarith)
        · right; intro h; exact hb0 (by linarith)) j
  rw [h1, h2]
  have hswap : (k₂.1 - k₁.1 = 0 ∧ k₂.2 - k₁.2 = 0) ↔ (k₁.1 - k₂.1 = 0 ∧ k₁.2 - k₂.2 = 0) := by
    constructor <;> rintro ⟨hx0, hz0⟩ <;> exact ⟨by linarith, by linarith⟩
  rw [if_congr hswap rfl rfl]
  split_ifs with hdiff
  · have hk_eq : k₂ = k₁ := by ext <;> linarith [hdiff.1, hdiff.2]
    subst hk_eq
    have hre14 : ∀ z : ℂ, ((1 / 4 : ℂ) * z).re = (1 / 4 : ℝ) * z.re := fun z ↦ by
      have : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
      rw [this, Complex.re_ofReal_mul]
    simp only [PiLp.smul_apply, smul_eq_mul, fourierNlCross_apply, Complex.add_re,
      Complex.sub_re, Complex.neg_re, hre14]
    ring
  · simp

/-- Exact streamwise-spanwise period average of `nlCross (realPartField k a) (realPartField k b)`
over the fundamental mode box (`k.1 ≠ 0` or `k.2 ≠ 0`), matching the `(1, 3)` cross-interaction
terms in the fourth-order mean-flow equation. -/
theorem xzBoxAvg_nlCross_realPartField (k : ℝ × ℝ) (hk : k.1 ≠ 0 ∨ k.2 ≠ 0)
    (a b : ℝ → Fin 3 → ℂ) (y : ℝ)
    (ha : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ a s j) y)
    (hb : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ b s j) y) :
    xzBoxAvg (modePeriodLen k.1) (modePeriodLen k.2)
        (nlCross (realPartField k a) (realPartField k b)) y =
      (1 / 4 : ℝ) • WithLp.toLp 2 fun j ↦
        (fourierNlCross k (-k) a (fun s i ↦ star (b s i)) y j +
         fourierNlCross k (-k) b (fun s i ↦ star (a s i)) y j).re := by
  have h1x : k.1 + k.1 = 0 ∨
      ∃ m : ℤ, m ≠ 0 ∧ (k.1 + k.1) * modePeriodLen k.1 = 2 * Real.pi * m := by
    simpa [two_mul] using period_cond_of_mode k 2 (by norm_num)
  have h1z : k.2 + k.2 = 0 ∨
      ∃ m : ℤ, m ≠ 0 ∧ (k.2 + k.2) * modePeriodLen k.2 = 2 * Real.pi * m := by
    simpa [two_mul] using period_cond_of_mode (k.2, k.1) 2 (by norm_num)
  have h := realPartField_nlCross_boxAvg_of_periods (modePeriodLen k.1) (modePeriodLen k.2)
    (modePeriodLen_ne_zero k.1) (modePeriodLen_ne_zero k.2) k k a b y ha hb
    h1x h1z (Or.inl (sub_self k.1)) (Or.inl (sub_self k.2)) (by
      rcases hk with hx | hz
      · left; intro heq; exact hx (by linarith)
      · right; intro heq; exact hz (by linarith))
  simpa [sub_self] using h

/-- Exact streamwise-spanwise period average of `nlSelf (realPartField k a)` over the
fundamental mode box (`k.1 ≠ 0` or `k.2 ≠ 0`), yielding the `1/4` Reynolds-stress forcing factor.
-/
theorem xzBoxAvg_nlSelf_realPartField (k : ℝ × ℝ) (hk : k.1 ≠ 0 ∨ k.2 ≠ 0)
    (a : ℝ → Fin 3 → ℂ) (y : ℝ)
    (ha : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ a s j) y) :
    xzBoxAvg (modePeriodLen k.1) (modePeriodLen k.2)
        (nlSelf (realPartField k a)) y =
      (1 / 4 : ℝ) • WithLp.toLp 2 fun j ↦
        (fourierNlCross k (-k) a (fun s i ↦ star (a s i)) y j).re := by
  have hself : nlSelf (realPartField k a) =
      (1 / 2 : ℝ) • nlCross (realPartField k a) (realPartField k a) := by
    ext x j
    have hs := congrFun (congrArg WithLp.ofLp (nlCross_self (realPartField k a) x)) j
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul] at hs ⊢
    linarith
  rw [hself]
  have hcomm : xzBoxAvg (modePeriodLen k.1) (modePeriodLen k.2)
      ((1 / 2 : ℝ) • nlCross (realPartField k a) (realPartField k a)) y =
      (1 / 2 : ℝ) • xzBoxAvg (modePeriodLen k.1) (modePeriodLen k.2)
        (nlCross (realPartField k a) (realPartField k a)) y := by
    simp only [xzBoxAvg, Pi.smul_apply]
    have hi : ∀ x : ℝ, ∫ z in (0 : ℝ)..modePeriodLen k.2, (1 / 2 : ℝ) •
        nlCross (realPartField k a) (realPartField k a) !₂[x, y, z] =
        (1 / 2 : ℝ) • ∫ z in (0 : ℝ)..modePeriodLen k.2,
          nlCross (realPartField k a) (realPartField k a) !₂[x, y, z] :=
      fun x ↦ intervalIntegral.integral_smul _ _
    simp_rw [hi]
    rw [intervalIntegral.integral_smul, smul_comm]
  rw [hcomm, xzBoxAvg_nlCross_realPartField k hk a a y ha ha]
  ext j
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.add_re]
  ring

end SpatialBoxAverage

end Papers.arxiv_2602_09137

end
