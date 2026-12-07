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

public import Papers.arxiv_2602_09137.SpatialBoxAverage

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Second- and Fourth-Order Mean-Flow Forcing (`app.mean-higher-order`)

Formalization of Appendix L (`\label{app.mean-higher-order}`) of Dušan Božić, Anubhav Dwivedi,
and Mihailo R. Jovanović (`arXiv:2602.09137v3`), under standard Lean axioms:

1. Combined two-mode `O(ε²)` mean-flow forcing `o2MeanForcing` and
   `xzBoxAvg_pertForcing_two_o2Mean` (`PRF2026:3169–3181`), proving exact cancellation of
   `(k_x, k_z)` vs `(-k_x, k_z)` cross-interactions.
2. Second-order mean-flow deformation field `meanFlowSecondOrderField` (`u_{(0,0)}^{(2)}(y)`
   from `\eqref{eq.u-eps2}` line 733), vanishing self-convection
   (`nlSelf_meanFlowSecondOrderField`), and vanishing rectangular box-average cross-interactions
   against nonzero harmonics.
3. Full fourth-order `(0, 0)` mean-flow forcing (`\label{eq.o4mean}`): `o4MeanForcing`,
   `xzBoxAvg_o4MeanForcing`, and `xzBoxAvg_pertForcing_four_o4Mean` including `u_{(0,0)}^{(2)}`.

## Main declarations

* `meanFlowSecondOrderField`, `isClassicalDivergenceFreeOn_meanFlowSecondOrderField`,
  `nlSelf_meanFlowSecondOrderField`, `obliqueFirstOrderField`, `o2MeanForcing`,
  `xzBoxAvg_pertForcing_two_o2Mean`, `harmonicSecondOrderField`, `secondOrderVelocityField`,
  `obliqueThirdOrderPrincipalField`, `o4MeanForcing`, `xzBoxAvg_o4MeanForcing`,
  `xzBoxAvg_pertForcing_four_o4Mean`.

## Source correspondence

* Section 3.1 (`\label{eq.u-eps2}`, line 733) and Appendix L (`\label{app.mean-higher-order}`,
  `\label{eq.o4mean}`) of `arXiv:2602.09137v3`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2602_09137

open Complex Filter MeasureTheory Set TopologicalSpace intervalIntegral
open scoped Real Topology

section MeanFlowForcing

/-- Second-order `(0, 0)` mean-flow deformation field `u_{(0,0)}^{(2)}(y) = (u_{2,0}(y), 0, 0)`
(`eq.u-eps2`, line 733), matching a divergence-free wall-normal-only streamwise modification
(`v_{(0,0)}^{(2)} = w_{(0,0)}^{(2)} = 0`). -/
def meanFlowSecondOrderField (u2Mean : ℝ → ℝ) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  laminarBaseFlow u2Mean

/-- Coordinate evaluation of `meanFlowSecondOrderField`. -/
@[simp, grind =]
theorem meanFlowSecondOrderField_apply (u2Mean : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (j : Fin 3) :
    meanFlowSecondOrderField u2Mean x j = if j = 0 then u2Mean (x 1) else 0 :=
  laminarBaseFlow_apply u2Mean x j

/-- `meanFlowSecondOrderField` is classically divergence-free everywhere for differentiable
`u_{(0,0)}^{(2)}`. -/
theorem isClassicalDivergenceFreeOn_meanFlowSecondOrderField {u2Mean : ℝ → ℝ}
    (hu : Differentiable ℝ u2Mean) (Ω : Set (EuclideanSpace ℝ (Fin 3))) :
    TauCeti.PDE.IsClassicalDivergenceFreeOn Ω (meanFlowSecondOrderField u2Mean) :=
  isClassicalDivergenceFreeOn_laminarBaseFlow hu Ω

/-- Self-interaction of the `O(ε²)` mean-flow deformation vanishes identically:
`N₁(u_{(0,0)}^{(2)}) = 0` (`PRF2026:3196–3230`). -/
theorem nlSelf_meanFlowSecondOrderField {u2Mean : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hu : DifferentiableAt ℝ u2Mean (x 1)) :
    nlSelf (meanFlowSecondOrderField u2Mean) x = 0 := by
  rw [nlSelf_apply, meanFlowSecondOrderField, directionalConvection_laminarBaseFlow_self hu,
    neg_zero]

/-- Real-valued first-order oblique-wave spatial field at `(±k_x, k_z)`. -/
def obliqueFirstOrderField (kx kz : ℝ) (u1Plus u1Minus : ℝ → Fin 3 → ℂ) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  realPartField (kx, kz) u1Plus + realPartField (-kx, kz) u1Minus

/-- Combined `O(ε²)` `(0, 0)` mean-flow forcing expression (`App. L`, `PRF2026:3169–3181`):
`(1/4) (Ñ₂(u_{(k_x, k_z)}^{(1)}, \bar{u}_{(k_x, k_z)}^{(1)}) +
Ñ₂(u_{(-k_x, k_z)}^{(1)}, \bar{u}_{(-k_x, k_z)}^{(1)}))`. -/
def o2MeanForcing (kx kz : ℝ) (u1Plus u1Minus : ℝ → Fin 3 → ℂ) (y : ℝ) : Fin 3 → ℂ :=
  (1 / 4 : ℂ) •
    (fourierNlCross (kx, kz) (-kx, -kz) u1Plus (fun s i ↦ star (u1Plus s i)) y +
     fourierNlCross (-(-kx, kz)) (-kx, kz) (fun s i ↦ star (u1Minus s i)) u1Minus y)

/-- Real-valued second-order nonzero-harmonic spatial field combining `(0, 2k_z)`, `(2k_x, 0)`,
and `(±2k_x, 2k_z)`. -/
def harmonicSecondOrderField (kx kz : ℝ)
    (u2Streak u2TwoD u2OblPlus u2OblMinus : ℝ → Fin 3 → ℂ) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  realPartField (0, 2 * kz) u2Streak + realPartField (2 * kx, 0) u2TwoD +
    realPartField (2 * kx, 2 * kz) u2OblPlus + realPartField (-2 * kx, 2 * kz) u2OblMinus

/-- Full `O(ε²)` spatial velocity field (`eq.u-eps2`, line 733), combining the mean-flow
deformation `u_{(0,0)}^{(2)}(y)` with the four nonzero harmonics `(0, 2k_z)`, `(2k_x, 0)`, and
`(±2k_x, 2k_z)`. -/
def secondOrderVelocityField (kx kz : ℝ) (u2Mean : ℝ → ℝ)
    (u2Streak u2TwoD u2OblPlus u2OblMinus : ℝ → Fin 3 → ℂ) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  meanFlowSecondOrderField u2Mean +
    harmonicSecondOrderField kx kz u2Streak u2TwoD u2OblPlus u2OblMinus

/-- Real-valued third-order principal oblique-wave spatial field at `(±k_x, k_z)`. -/
def obliqueThirdOrderPrincipalField (kx kz : ℝ) (u3Plus u3Minus : ℝ → Fin 3 → ℂ) :
    EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
  realPartField (kx, kz) u3Plus + realPartField (-kx, kz) u3Minus

/-- Fourth-order `(0, 0)` mean-flow forcing expression combining streamwise-constant `O(ε²)` streak
self-interaction, streamwise-varying `O(ε²)` harmonic self-interactions, and `(O(ε), O(ε³))`
oblique-wave cross-interactions (`eq.o4mean`). -/
def o4MeanForcing (kx kz : ℝ)
    (u1Plus u1Minus u2Streak u2TwoD u2OblPlus u2OblMinus u3Plus u3Minus : ℝ → Fin 3 → ℂ)
    (y : ℝ) : Fin 3 → ℂ :=
  (1 / 4 : ℂ) •
    (fourierNlCross (0, 2 * kz) (0, -(2 * kz)) u2Streak (fun s i ↦ star (u2Streak s i)) y +
     fourierNlCross (2 * kx, 0) (-(2 * kx), 0) u2TwoD (fun s i ↦ star (u2TwoD s i)) y +
     fourierNlCross (2 * kx, 2 * kz) (-(2 * kx), -(2 * kz))
       u2OblPlus (fun s i ↦ star (u2OblPlus s i)) y +
     fourierNlCross (-2 * kx, 2 * kz) (-(-2 * kx), -(2 * kz))
       u2OblMinus (fun s i ↦ star (u2OblMinus s i)) y +
     fourierNlCross (kx, kz) (-kx, -kz) u1Plus (fun s i ↦ star (u3Plus s i)) y +
     fourierNlCross (-(-kx, kz)) (-kx, kz) (fun s i ↦ star (u1Minus s i)) u3Minus y +
     fourierNlCross (kx, kz) (-kx, -kz) u3Plus (fun s i ↦ star (u1Plus s i)) y +
     fourierNlCross (-(-kx, kz)) (-kx, kz) (fun s i ↦ star (u3Minus s i)) u1Minus y)

private lemma nlSelf_add {u v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hu : DifferentiableAt ℝ u x) (hv : DifferentiableAt ℝ v x) :
    nlSelf (u + v) x = nlSelf u x + nlCross u v x + nlSelf v x := by
  simp only [nlSelf_apply, nlCross_apply, directionalConvection_add_left,
    directionalConvection_add_right hu hv]
  abel

private lemma nlCross_add_left {u₁ u₂ v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hu₁ : DifferentiableAt ℝ u₁ x) (hu₂ : DifferentiableAt ℝ u₂ x) :
    nlCross (u₁ + u₂) v x = nlCross u₁ v x + nlCross u₂ v x := by
  simp only [nlCross_apply, directionalConvection_add_left,
    directionalConvection_add_right hu₁ hu₂]
  abel

private lemma nlCross_add_right {u v₁ v₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {x : EuclideanSpace ℝ (Fin 3)}
    (hv₁ : DifferentiableAt ℝ v₁ x) (hv₂ : DifferentiableAt ℝ v₂ x) :
    nlCross u (v₁ + v₂) x = nlCross u v₁ x + nlCross u v₂ x := by
  simp only [nlCross_apply, directionalConvection_add_right hv₁ hv₂,
    directionalConvection_add_left]
  abel

private lemma differentiableAt_meanFlowSecondOrderField {u2Mean : ℝ → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} (hu : DifferentiableAt ℝ u2Mean (x 1)) :
    DifferentiableAt ℝ (meanFlowSecondOrderField u2Mean) x := by
  change DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 3) ↦
    u2Mean (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3) z) •
      EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) x
  exact (hu.comp x (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).differentiableAt).smul_const _

private lemma nlCross_meanFlowSecondOrder_realPartField_coord (u2Mean : ℝ → ℝ)
    (k : ℝ × ℝ) (a : ℝ → Fin 3 → ℂ) (y x z : ℝ)
    (hu2 : DifferentiableAt ℝ u2Mean y)
    (ha : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ a s j) y) (j : Fin 3) :
    nlCross (meanFlowSecondOrderField u2Mean) (realPartField k a) !₂[x, y, z] j =
      ((-(u2Mean y : ℂ) * Complex.I * (k.1 : ℂ) * a y j -
          (if j = 0 then ((deriv u2Mean y : ℝ) : ℂ) * a y 1 else 0)) *
        Complex.exp (Complex.I * (k.1 * x + k.2 * z : ℂ))).re := by
  set p := !₂[x, y, z]
  have hp0 : p 0 = x := rfl
  have hp1 : p 1 = y := rfl
  have hp2 : p 2 = z := rfl
  have hu2p : DifferentiableAt ℝ u2Mean (p 1) := hp1 ▸ hu2
  have hap : ∀ i : Fin 3, DifferentiableAt ℝ (fun s ↦ a s i) (p 1) := hp1 ▸ ha
  have h1 : TauCeti.PDE.directionalConvection (meanFlowSecondOrderField u2Mean)
      (realPartField k a) p j =
      u2Mean y * (fderiv ℝ (realPartField k a) p (EuclideanSpace.single (0 : Fin 3) 1) j) := by
    rw [TauCeti.PDE.directionalConvection_apply,
      euclidean_eq_sum_single (meanFlowSecondOrderField u2Mean p), map_sum, Fin.sum_univ_three]
    simp only [map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      meanFlowSecondOrderField_apply, hp1]
    simp
  have h2 : TauCeti.PDE.directionalConvection (realPartField k a)
      (meanFlowSecondOrderField u2Mean) p j =
      if j = 0 then realPartField k a p 1 * deriv u2Mean y else 0 := by
    rw [TauCeti.PDE.directionalConvection_apply, meanFlowSecondOrderField,
      fderiv_laminarBaseFlow hu2p p rfl]
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply, EuclideanSpace.proj,
      smul_eq_mul, PiLp.smul_apply, hp1]
    fin_cases j <;> simp [mul_comm]
  have h1c : ((TauCeti.PDE.directionalConvection (meanFlowSecondOrderField u2Mean)
      (realPartField k a) p j : ℝ) : ℂ) =
      (1 / 2 : ℂ) * ((u2Mean y : ℂ) * Complex.I * (k.1 : ℂ) * a y j *
        Complex.exp (Complex.I * (k.1 * x + k.2 * z : ℂ)) +
      star ((u2Mean y : ℂ) * Complex.I * (k.1 : ℂ) * a y j *
        Complex.exp (Complex.I * (k.1 * x + k.2 * z : ℂ)))) := by
    rw [h1, Complex.ofReal_mul, fderiv_realPartField_single_ofReal k a p hap 0 j,
      fderiv_fourierMode_single k a p hap 0 j,
      fderiv_fourierMode_single (-k) (fun s i ↦ star (a s i)) p
        (fun i ↦ Complex.conjCLE.differentiableAt.comp y (hap i)) 0 j]
    have hexp_conj :
        Complex.exp (Complex.I * (((-k.1 : ℝ) : ℂ) * ↑x + ((-k.2 : ℝ) : ℂ) * ↑z)) =
        star (Complex.exp (Complex.I * (k.1 * x + k.2 * z : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_mul, Complex.conj_I, map_add, Complex.conj_ofReal]
      push_cast; ring
    have hf0 : fourierGrad k (fun s ↦ a s j) y 0 = Complex.I * (k.1 : ℂ) * a y j := rfl
    have hf1 : fourierGrad (-k) (fun s ↦ star (a s j)) y 0 =
        Complex.I * ((-k.1 : ℝ) : ℂ) * star (a y j) := rfl
    simp only [hp0, hp1, hp2]
    rw [hf0, hf1]
    simp only [Prod.fst_neg, Prod.snd_neg]
    rw [hexp_conj]
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    push_cast; ring
  have h1re : TauCeti.PDE.directionalConvection (meanFlowSecondOrderField u2Mean)
      (realPartField k a) p j =
      ((u2Mean y : ℂ) * Complex.I * (k.1 : ℂ) * a y j *
        Complex.exp (Complex.I * (k.1 * x + k.2 * z : ℂ))).re := by
    have hr := congrArg Complex.re h1c
    have h12 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [Complex.ofReal_re, h12, Complex.re_ofReal_mul, Complex.add_re, Complex.star_def,
      Complex.conj_re] at hr
    linarith
  have h2re : TauCeti.PDE.directionalConvection (realPartField k a)
      (meanFlowSecondOrderField u2Mean) p j =
      ((if j = 0 then ((deriv u2Mean y : ℝ) : ℂ) * a y 1 else 0) *
        Complex.exp (Complex.I * (k.1 * x + k.2 * z : ℂ))).re := by
    rw [h2]
    by_cases hj : j = 0
    · subst hj
      simp only [↓reduceIte, realPartField_apply, hp0, hp1, hp2]
      rw [mul_comm _ (deriv u2Mean y), ← Complex.re_ofReal_mul]
      congr 1; ring
    · simp [hj]
  rw [nlCross_apply, PiLp.sub_apply, PiLp.neg_apply, h1re, h2re, ← Complex.neg_re,
    ← Complex.sub_re]
  congr 1; ring

private lemma isXZBoxIntegrable_nlCross_meanFlowSecondOrder_realPartField (Lx Lz y : ℝ)
    (u2Mean : ℝ → ℝ) (k : ℝ × ℝ) (a : ℝ → Fin 3 → ℂ)
    (hu2 : DifferentiableAt ℝ u2Mean y)
    (ha : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ a s j) y) :
    IsXZBoxIntegrable Lx Lz y
      (nlCross (meanFlowSecondOrderField u2Mean) (realPartField k a)) := by
  have hcont_z : ∀ x : ℝ, Continuous fun z : ℝ ↦
      nlCross (meanFlowSecondOrderField u2Mean) (realPartField k a) !₂[x, y, z] := by
    intro x
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp
      (continuous_pi fun j ↦ ?_)
    have hcoord : (fun z : ℝ ↦
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ))
          (nlCross (meanFlowSecondOrderField u2Mean) (realPartField k a) !₂[x, y, z])) j) =
        fun z : ℝ ↦
          ((-(u2Mean y : ℂ) * Complex.I * (k.1 : ℂ) * a y j -
              (if j = 0 then ((deriv u2Mean y : ℝ) : ℂ) * a y 1 else 0)) *
            Complex.exp (Complex.I * (k.1 * x + k.2 * z : ℂ))).re := funext fun z ↦
      nlCross_meanFlowSecondOrder_realPartField_coord u2Mean k a y x z hu2 ha j
    change Continuous fun z : ℝ ↦
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ))
        (nlCross (meanFlowSecondOrderField u2Mean) (realPartField k a) !₂[x, y, z])) j
    rw [hcoord]
    fun_prop
  refine ⟨fun x ↦ (hcont_z x).intervalIntegrable 0 Lz, ?_⟩
  have hcont_x_j : ∀ j : Fin 3, Continuous fun x : ℝ ↦
      (∫ z in (0 : ℝ)..Lz,
        nlCross (meanFlowSecondOrderField u2Mean) (realPartField k a) !₂[x, y, z]) j := by
    intro j
    have hcomm : ∀ x : ℝ,
        (∫ z in (0 : ℝ)..Lz,
          nlCross (meanFlowSecondOrderField u2Mean) (realPartField k a) !₂[x, y, z]) j =
        ∫ z in (0 : ℝ)..Lz,
          nlCross (meanFlowSecondOrderField u2Mean) (realPartField k a) !₂[x, y, z] j :=
      fun x ↦ ((EuclideanSpace.proj (𝕜 := ℝ) j).intervalIntegral_comp_comm
        ((hcont_z x).intervalIntegrable 0 Lz)).symm
    have hcoord : ∀ x z : ℝ,
        nlCross (meanFlowSecondOrderField u2Mean) (realPartField k a) !₂[x, y, z] j =
          ((-(u2Mean y : ℂ) * Complex.I * (k.1 : ℂ) * a y j -
              (if j = 0 then ((deriv u2Mean y : ℝ) : ℂ) * a y 1 else 0)) *
            Complex.exp (Complex.I * (k.1 * x + k.2 * z : ℂ))).re :=
      fun x z ↦ nlCross_meanFlowSecondOrder_realPartField_coord u2Mean k a y x z hu2 ha j
    simp_rw [hcomm, hcoord, integral_re_exp_2d]
    fun_prop
  exact ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.continuous.comp
    (continuous_pi hcont_x_j)).intervalIntegrable 0 Lx

private lemma xzBoxAvg_nlCross_meanFlowSecondOrder_int (kx kz : ℝ) (hkx : kx ≠ 0) (hkz : kz ≠ 0)
    (u2Mean : ℝ → ℝ) (p q : ℤ) (a : ℝ → Fin 3 → ℂ) (y : ℝ)
    (hu2 : DifferentiableAt ℝ u2Mean y)
    (ha : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ a s j) y)
    (hpq : p ≠ 0 ∨ q ≠ 0) :
    xzBoxAvg (2 * Real.pi / kx) (2 * Real.pi / kz)
        (nlCross (meanFlowSecondOrderField u2Mean)
          (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) a)) y = 0 := by
  let Lx : ℝ := 2 * Real.pi / kx
  let Lz : ℝ := 2 * Real.pi / kz
  have hLx : Lx ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hkx
  have hLz : Lz ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hkz
  have hin := isXZBoxIntegrable_nlCross_meanFlowSecondOrder_realPartField Lx Lz y u2Mean
    ((p : ℝ) * kx, (q : ℝ) * kz) a hu2 ha
  have hpx := period_cond_of_int_mul p kx hkx
  have hpz := period_cond_of_int_mul q kz hkz
  have hne : ¬ ((p : ℝ) * kx = 0 ∧ (q : ℝ) * kz = 0) := by
    rintro ⟨hx0, hz0⟩
    rcases hpq with hp | hq
    · exact hp (Int.cast_eq_zero.mp ((mul_eq_zero.mp hx0).resolve_right hkx))
    · exact hq (Int.cast_eq_zero.mp ((mul_eq_zero.mp hz0).resolve_right hkz))
  ext j
  rw [xzBoxAvg_apply]
  simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
  change Lx⁻¹ * Lz⁻¹ * (EuclideanSpace.proj (𝕜 := ℝ) j)
      (∫ x in (0 : ℝ)..Lx, ∫ z in (0 : ℝ)..Lz,
        nlCross (meanFlowSecondOrderField u2Mean)
          (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) a) !₂[x, y, z]) = 0
  rw [← (EuclideanSpace.proj (𝕜 := ℝ) j).intervalIntegral_comp_comm hin.2]
  have hz_eq : ∀ x : ℝ,
      (EuclideanSpace.proj (𝕜 := ℝ) j) (∫ z in (0 : ℝ)..Lz,
        nlCross (meanFlowSecondOrderField u2Mean)
          (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) a) !₂[x, y, z]) =
      ∫ z in (0 : ℝ)..Lz,
        ((-(u2Mean y : ℂ) * Complex.I * (((p : ℝ) * kx : ℝ) : ℂ) * a y j -
            (if j = 0 then ((deriv u2Mean y : ℝ) : ℂ) * a y 1 else 0)) *
          Complex.exp (Complex.I * (((p : ℝ) * kx) * x + ((q : ℝ) * kz) * z : ℂ))).re := by
    intro x
    rw [← (EuclideanSpace.proj (𝕜 := ℝ) j).intervalIntegral_comp_comm (hin.1 x)]
    refine intervalIntegral.integral_congr fun z _ ↦ ?_
    simpa [EuclideanSpace.proj] using
      nlCross_meanFlowSecondOrder_realPartField_coord u2Mean ((p : ℝ) * kx, (q : ℝ) * kz) a
        y x z hu2 ha j
  simp_rw [hz_eq]
  have hbox := boxAvg_single_mode Lx Lz hLx hLz ((p : ℝ) * kx, (q : ℝ) * kz)
    (-(u2Mean y : ℂ) * Complex.I * (((p : ℝ) * kx : ℝ) : ℂ) * a y j -
      (if j = 0 then ((deriv u2Mean y : ℝ) : ℂ) * a y 1 else 0)) hpx hpz
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)] at hbox
  simpa using hbox

private lemma xzBoxAvg_int_pair (kx kz : ℝ) (hkx : kx ≠ 0) (hkz : kz ≠ 0)
    (p₁ q₁ p₂ q₂ : ℤ) (a b : ℝ → Fin 3 → ℂ) (y : ℝ)
    (ha : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ a s j) y)
    (hb : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ b s j) y)
    (hadd : p₁ + p₂ ≠ 0 ∨ q₁ + q₂ ≠ 0) :
    xzBoxAvg (2 * Real.pi / kx) (2 * Real.pi / kz)
        (nlCross (realPartField ((p₁ : ℝ) * kx, (q₁ : ℝ) * kz) a)
          (realPartField ((p₂ : ℝ) * kx, (q₂ : ℝ) * kz) b)) y =
      if p₁ = p₂ ∧ q₁ = q₂ then
        (1 / 4 : ℝ) • WithLp.toLp 2 fun j ↦
          (fourierNlCross ((p₁ : ℝ) * kx, (q₁ : ℝ) * kz)
            (-((p₁ : ℝ) * kx), -((q₁ : ℝ) * kz)) a (fun s i ↦ star (b s i)) y j +
           fourierNlCross ((p₁ : ℝ) * kx, (q₁ : ℝ) * kz)
            (-((p₁ : ℝ) * kx), -((q₁ : ℝ) * kz)) b (fun s i ↦ star (a s i)) y j).re
      else 0 := by
  have hLx : 2 * Real.pi / kx ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hkx
  have hLz : 2 * Real.pi / kz ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hkz
  have h1x := period_cond_of_int_mul (p₁ + p₂) kx hkx
  have h1z := period_cond_of_int_mul (q₁ + q₂) kz hkz
  have h2x := period_cond_of_int_mul (p₁ - p₂) kx hkx
  have h2z := period_cond_of_int_mul (q₁ - q₂) kz hkz
  push_cast at h1x h1z h2x h2z
  have hadd' : (p₁ : ℝ) * kx + (p₂ : ℝ) * kx ≠ 0 ∨
      (q₁ : ℝ) * kz + (q₂ : ℝ) * kz ≠ 0 := by
    rcases hadd with hp | hq
    · left
      rw [show (p₁ : ℝ) * kx + (p₂ : ℝ) * kx = ((p₁ + p₂ : ℤ) : ℝ) * kx by push_cast; ring]
      exact mul_ne_zero (Int.cast_ne_zero.mpr hp) hkx
    · right
      rw [show (q₁ : ℝ) * kz + (q₂ : ℝ) * kz = ((q₁ + q₂ : ℤ) : ℝ) * kz by push_cast; ring]
      exact mul_ne_zero (Int.cast_ne_zero.mpr hq) hkz
  have h1x' : (p₁ : ℝ) * kx + (p₂ : ℝ) * kx = 0 ∨
      ∃ m : ℤ, m ≠ 0 ∧ ((p₁ : ℝ) * kx + (p₂ : ℝ) * kx) * (2 * Real.pi / kx) =
        2 * Real.pi * m := by
    simpa [add_mul] using h1x
  have h1z' : (q₁ : ℝ) * kz + (q₂ : ℝ) * kz = 0 ∨
      ∃ m : ℤ, m ≠ 0 ∧ ((q₁ : ℝ) * kz + (q₂ : ℝ) * kz) * (2 * Real.pi / kz) =
        2 * Real.pi * m := by
    simpa [add_mul] using h1z
  have h2x' : (p₁ : ℝ) * kx - (p₂ : ℝ) * kx = 0 ∨
      ∃ m : ℤ, m ≠ 0 ∧ ((p₁ : ℝ) * kx - (p₂ : ℝ) * kx) * (2 * Real.pi / kx) =
        2 * Real.pi * m := by
    simpa [sub_mul] using h2x
  have h2z' : (q₁ : ℝ) * kz - (q₂ : ℝ) * kz = 0 ∨
      ∃ m : ℤ, m ≠ 0 ∧ ((q₁ : ℝ) * kz - (q₂ : ℝ) * kz) * (2 * Real.pi / kz) =
        2 * Real.pi * m := by
    simpa [sub_mul] using h2z
  have h := realPartField_nlCross_boxAvg_of_periods (2 * Real.pi / kx) (2 * Real.pi / kz)
    hLx hLz ((p₁ : ℝ) * kx, (q₁ : ℝ) * kz) ((p₂ : ℝ) * kx, (q₂ : ℝ) * kz) a b y ha hb
    h1x' h1z' h2x' h2z' hadd'
  have hcond : ((p₁ : ℝ) * kx - (p₂ : ℝ) * kx = 0 ∧ (q₁ : ℝ) * kz - (q₂ : ℝ) * kz = 0) ↔
      (p₁ = p₂ ∧ q₁ = q₂) := by
    constructor
    · rintro ⟨hx0, hz0⟩
      have hx' : ((p₁ - p₂ : ℤ) : ℝ) * kx = 0 := by push_cast; linarith
      have hz' : ((q₁ - q₂ : ℤ) : ℝ) * kz = 0 := by push_cast; linarith
      have hp : p₁ - p₂ = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp hx').resolve_right hkx)
      have hq : q₁ - q₂ = 0 := Int.cast_eq_zero.mp ((mul_eq_zero.mp hz').resolve_right hkz)
      exact ⟨sub_eq_zero.mp hp, sub_eq_zero.mp hq⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨sub_self _, sub_self _⟩
  rw [h]
  exact if_congr hcond rfl rfl

private lemma xzBoxAvg_int_pair_eq (kx kz : ℝ) (hkx : kx ≠ 0) (hkz : kz ≠ 0)
    (p q : ℤ) (a b : ℝ → Fin 3 → ℂ) (y : ℝ)
    (ha : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ a s j) y)
    (hb : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ b s j) y)
    (hpq : p ≠ 0 ∨ q ≠ 0) :
    xzBoxAvg (2 * Real.pi / kx) (2 * Real.pi / kz)
        (nlCross (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) a)
          (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) b)) y =
      (1 / 4 : ℝ) • WithLp.toLp 2 fun j ↦
        (fourierNlCross ((p : ℝ) * kx, (q : ℝ) * kz)
          (-((p : ℝ) * kx), -((q : ℝ) * kz)) a (fun s i ↦ star (b s i)) y j +
         fourierNlCross ((p : ℝ) * kx, (q : ℝ) * kz)
          (-((p : ℝ) * kx), -((q : ℝ) * kz)) b (fun s i ↦ star (a s i)) y j).re := by
  have hadd : p + p ≠ 0 ∨ q + q ≠ 0 := by rcases hpq with h | h <;> [left; right] <;> omega
  rw [xzBoxAvg_int_pair kx kz hkx hkz p q p q a b y ha hb hadd]
  simp only [and_self, ↓reduceIte]

private lemma xzBoxAvg_int_pair_ne (kx kz : ℝ) (hkx : kx ≠ 0) (hkz : kz ≠ 0)
    (p₁ q₁ p₂ q₂ : ℤ) (a b : ℝ → Fin 3 → ℂ) (y : ℝ)
    (ha : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ a s j) y)
    (hb : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ b s j) y)
    (hadd : p₁ + p₂ ≠ 0 ∨ q₁ + q₂ ≠ 0) (hne : ¬ (p₁ = p₂ ∧ q₁ = q₂)) :
    xzBoxAvg (2 * Real.pi / kx) (2 * Real.pi / kz)
        (nlCross (realPartField ((p₁ : ℝ) * kx, (q₁ : ℝ) * kz) a)
          (realPartField ((p₂ : ℝ) * kx, (q₂ : ℝ) * kz) b)) y = 0 := by
  rw [xzBoxAvg_int_pair kx kz hkx hkz p₁ q₁ p₂ q₂ a b y ha hb hadd]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hne

private lemma xzBoxAvg_int_self (kx kz : ℝ) (hkx : kx ≠ 0) (hkz : kz ≠ 0)
    (p q : ℤ) (a : ℝ → Fin 3 → ℂ) (y : ℝ)
    (ha : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ a s j) y)
    (hpq : p ≠ 0 ∨ q ≠ 0) :
    xzBoxAvg (2 * Real.pi / kx) (2 * Real.pi / kz)
        (nlSelf (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) a)) y =
      (1 / 4 : ℝ) • WithLp.toLp 2 fun j ↦
        (fourierNlCross ((p : ℝ) * kx, (q : ℝ) * kz)
          (-((p : ℝ) * kx), -((q : ℝ) * kz)) a (fun s i ↦ star (a s i)) y j).re := by
  have hadd : p + p ≠ 0 ∨ q + q ≠ 0 := by
    rcases hpq with hp | hq
    · left; omega
    · right; omega
  have hself : nlSelf (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) a) =
      (1 / 2 : ℝ) • nlCross (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) a)
        (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) a) := by
    ext x j
    have hs := congrFun (congrArg WithLp.ofLp
      (nlCross_self (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) a) x)) j
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul] at hs ⊢
    linarith
  have hcomm : xzBoxAvg (2 * Real.pi / kx) (2 * Real.pi / kz)
      ((1 / 2 : ℝ) • nlCross (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) a)
        (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) a)) y =
      (1 / 2 : ℝ) • xzBoxAvg (2 * Real.pi / kx) (2 * Real.pi / kz)
        (nlCross (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) a)
          (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) a)) y := by
    rw [xzBoxAvg_apply, xzBoxAvg_apply]
    simp only [Pi.smul_apply]
    have hi : ∀ x : ℝ, ∫ z in (0 : ℝ)..(2 * Real.pi / kz), (1 / 2 : ℝ) •
        nlCross (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) a)
          (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) a) !₂[x, y, z] =
        (1 / 2 : ℝ) • ∫ z in (0 : ℝ)..(2 * Real.pi / kz),
          nlCross (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) a)
            (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) a) !₂[x, y, z] :=
      fun x ↦ intervalIntegral.integral_smul _ _
    simp_rw [hi]
    rw [intervalIntegral.integral_smul, smul_comm]
  rw [hself, hcomm, xzBoxAvg_int_pair kx kz hkx hkz p q p q a a y ha ha hadd]
  simp only [and_self, ↓reduceIte]
  ext j
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.add_re]
  ring

/-- **Combined two-mode `O(ε²)` mean-flow forcing theorem (`App. L`, `PRF2026:3169–3181`)**:
when `u 1 (t, ·) = obliqueFirstOrderField kx kz u1Plus u1Minus` combines both oblique modes
`(k_x, k_z)` and `(-k_x, k_z)`, their cross-interaction vanishes under `(x, z)`-averaging and
`pertForcing d₁ (u · (t, ·)) 2` averages to
`(1/4) (Ñ₂(u_{(k_x, k_z)}^{(1)}, \bar{u}_{(k_x, k_z)}^{(1)}) +
Ñ₂(u_{(-k_x, k_z)}^{(1)}, \bar{u}_{(-k_x, k_z)}^{(1)})).re`. -/
theorem xzBoxAvg_pertForcing_two_o2Mean
    (d₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (u : ℕ → ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (kx kz : ℝ) (hkx : kx ≠ 0) (hkz : kz ≠ 0)
    (u1Plus u1Minus : ℝ → Fin 3 → ℂ) (y : ℝ)
    (hu1 : (fun x ↦ u 1 (t, x)) = obliqueFirstOrderField kx kz u1Plus u1Minus)
    (hu1p : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ u1Plus s j) y)
    (hu1m : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ u1Minus s j) y) :
    xzBoxAvg (2 * Real.pi / kx) (2 * Real.pi / kz)
        (pertForcing d₁ (fun k x ↦ u k (t, x)) 2) y =
      WithLp.toLp 2 fun j ↦ (o2MeanForcing kx kz u1Plus u1Minus y j).re := by
  let Lx : ℝ := 2 * Real.pi / kx
  let Lz : ℝ := 2 * Real.pi / kz
  let g1 := realPartField ((1 : ℤ) * kx, (1 : ℤ) * kz) u1Plus
  let g2 := realPartField ((-1 : ℤ) * kx, (1 : ℤ) * kz) u1Minus
  have hpert : ∀ x z : ℝ,
      pertForcing d₁ (fun k x' ↦ u k (t, x')) 2 !₂[x, y, z] =
        (nlSelf g1 !₂[x, y, z] + nlSelf g2 !₂[x, y, z]) + nlCross g1 g2 !₂[x, y, z] := by
    intro x z
    set p := !₂[x, y, z]
    have hp1 : p 1 = y := rfl
    have dg1 : DifferentiableAt ℝ g1 p := differentiableAt_realPartField _ _ p (hp1 ▸ hu1p)
    have dg2 : DifferentiableAt ℝ g2 p := differentiableAt_realPartField _ _ p (hp1 ▸ hu1m)
    rw [pertForcing_two]
    change nlSelf (fun y' ↦ u 1 (t, y')) p = _
    rw [hu1]
    have hu1_eq : obliqueFirstOrderField kx kz u1Plus u1Minus = g1 + g2 := by
      simp [obliqueFirstOrderField, g1, g2]
    rw [hu1_eq, nlSelf_add dg1 dg2]
    abel
  have is1 := isXZBoxIntegrable_nlSelf_realPartField Lx Lz y ((1 : ℤ) * kx, (1 : ℤ) * kz)
    u1Plus hu1p
  have is2 := isXZBoxIntegrable_nlSelf_realPartField Lx Lz y ((-1 : ℤ) * kx, (1 : ℤ) * kz)
    u1Minus hu1m
  have ic12 := isXZBoxIntegrable_nlCross_realPartField Lx Lz y ((1 : ℤ) * kx, (1 : ℤ) * kz)
    ((-1 : ℤ) * kx, (1 : ℤ) * kz) u1Plus u1Minus hu1p hu1m
  rw [xzBoxAvg_congr (g := (nlSelf g1 + nlSelf g2) + nlCross g1 g2) hpert,
    xzBoxAvg_add (isXZBoxIntegrable_add is1 is2) ic12, xzBoxAvg_add is1 is2]
  have hs1 := xzBoxAvg_int_self kx kz hkx hkz 1 1 u1Plus y hu1p (by omega)
  have hs2 := xzBoxAvg_int_self kx kz hkx hkz (-1) 1 u1Minus y hu1m (by omega)
  have hc12 := xzBoxAvg_int_pair_ne kx kz hkx hkz 1 1 (-1) 1 u1Plus u1Minus y hu1p hu1m
    (by omega) (by decide)
  dsimp only [Lx, Lz, g1, g2] at hs1 hs2 hc12 ⊢
  simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul] at hs1 hs2 hc12 ⊢
  rw [hs1, hs2, hc12, add_zero]
  ext j
  have hm : fourierNlCross (-kx, kz) (-(-kx), -kz) u1Minus (fun s i ↦ star (u1Minus s i)) y j =
      fourierNlCross (-(-kx, kz)) (-kx, kz) (fun s i ↦ star (u1Minus s i)) u1Minus y j := by
    have h := congrFun (fourierNlCross_comm (-kx, kz) (-(-kx), -kz) u1Minus
      (fun s i ↦ star (u1Minus s i)) y) j
    simpa [Prod.neg_mk] using h
  have h14 : ∀ z : ℂ, ((1 / 4 : ℂ) * z).re = (1 / 4 : ℝ) * z.re := fun z ↦ by
    have : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.re_ofReal_mul]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, o2MeanForcing, Pi.smul_apply,
    Pi.add_apply, h14, Complex.add_re]
  rw [hm]
  ring

/-- Exact period-average identity for the fourth-order mean-flow forcing in `eq.o4mean`,
incorporating the full `O(ε²)` field `secondOrderVelocityField` (`u_{(0,0)}^{(2)}(y)` together
with all four nonzero harmonics `(0, 2k_z)`, `(2k_x, 0)`, `(±2k_x, 2k_z)`). Both
`N₁(u_{(0,0)}^{(2)})` and all `N₂(u_{(0,0)}^{(2)}, ·)` cross-terms with nonzero harmonics vanish
in the rectangular `(x, z)`-average. -/
theorem xzBoxAvg_o4MeanForcing (kx kz : ℝ) (hkx : kx ≠ 0) (hkz : kz ≠ 0)
    (u1Plus u1Minus : ℝ → Fin 3 → ℂ) (u2Mean : ℝ → ℝ)
    (u2Streak u2TwoD u2OblPlus u2OblMinus u3Plus u3Minus : ℝ → Fin 3 → ℂ)
    (y : ℝ)
    (hu1p : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ u1Plus s j) y)
    (hu1m : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ u1Minus s j) y)
    (hu2m : DifferentiableAt ℝ u2Mean y)
    (hu2s : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ u2Streak s j) y)
    (hu2d : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ u2TwoD s j) y)
    (hu2op : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ u2OblPlus s j) y)
    (hu2om : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ u2OblMinus s j) y)
    (hu3p : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ u3Plus s j) y)
    (hu3m : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ u3Minus s j) y) :
    xzBoxAvg (2 * Real.pi / kx) (2 * Real.pi / kz)
        (fun x ↦ nlSelf (secondOrderVelocityField kx kz u2Mean
            u2Streak u2TwoD u2OblPlus u2OblMinus) x +
          nlCross (obliqueFirstOrderField kx kz u1Plus u1Minus)
            (obliqueThirdOrderPrincipalField kx kz u3Plus u3Minus) x) y =
      WithLp.toLp 2 fun j ↦
        (o4MeanForcing kx kz u1Plus u1Minus u2Streak u2TwoD u2OblPlus u2OblMinus
          u3Plus u3Minus y j).re := by
  let Lx : ℝ := 2 * Real.pi / kx
  let Lz : ℝ := 2 * Real.pi / kz
  let f0 := meanFlowSecondOrderField u2Mean
  let f1 := realPartField ((0 : ℤ) * kx, (2 : ℤ) * kz) u2Streak
  let f2 := realPartField ((2 : ℤ) * kx, (0 : ℤ) * kz) u2TwoD
  let f3 := realPartField ((2 : ℤ) * kx, (2 : ℤ) * kz) u2OblPlus
  let f4 := realPartField ((-2 : ℤ) * kx, (2 : ℤ) * kz) u2OblMinus
  let g1 := realPartField ((1 : ℤ) * kx, (1 : ℤ) * kz) u1Plus
  let g2 := realPartField ((-1 : ℤ) * kx, (1 : ℤ) * kz) u1Minus
  let h1 := realPartField ((1 : ℤ) * kx, (1 : ℤ) * kz) u3Plus
  let h2 := realPartField ((-1 : ℤ) * kx, (1 : ℤ) * kz) u3Minus
  have hu2_eq : secondOrderVelocityField kx kz u2Mean u2Streak u2TwoD u2OblPlus u2OblMinus =
      f0 + (((f1 + f2) + f3) + f4) := by
    simp [secondOrderVelocityField, harmonicSecondOrderField, f0, f1, f2, f3, f4]
  have hu1_eq : obliqueFirstOrderField kx kz u1Plus u1Minus = g1 + g2 := by
    simp [obliqueFirstOrderField, g1, g2]
  have hu3_eq : obliqueThirdOrderPrincipalField kx kz u3Plus u3Minus = h1 + h2 := by
    simp [obliqueThirdOrderPrincipalField, h1, h2]
  have hexpand : ∀ x z : ℝ,
      nlSelf (secondOrderVelocityField kx kz u2Mean u2Streak u2TwoD u2OblPlus u2OblMinus)
          !₂[x, y, z] +
        nlCross (obliqueFirstOrderField kx kz u1Plus u1Minus)
          (obliqueThirdOrderPrincipalField kx kz u3Plus u3Minus) !₂[x, y, z] =
      (((((((((((((((((nlCross f0 f1 !₂[x, y, z] + nlCross f0 f2 !₂[x, y, z]) +
        nlCross f0 f3 !₂[x, y, z]) + nlCross f0 f4 !₂[x, y, z]) +
        nlSelf f1 !₂[x, y, z]) + nlSelf f2 !₂[x, y, z]) + nlSelf f3 !₂[x, y, z]) +
        nlSelf f4 !₂[x, y, z]) + nlCross f1 f2 !₂[x, y, z]) +
        nlCross f1 f3 !₂[x, y, z]) + nlCross f2 f3 !₂[x, y, z]) +
        nlCross f1 f4 !₂[x, y, z]) + nlCross f2 f4 !₂[x, y, z]) +
        nlCross f3 f4 !₂[x, y, z]) + nlCross g1 h1 !₂[x, y, z]) +
        nlCross g2 h2 !₂[x, y, z]) + nlCross g1 h2 !₂[x, y, z]) +
        nlCross g2 h1 !₂[x, y, z]) := by
    intro x z
    set p := !₂[x, y, z]
    have hp1 : p 1 = y := rfl
    have df0 : DifferentiableAt ℝ f0 p :=
      differentiableAt_meanFlowSecondOrderField (hp1 ▸ hu2m)
    have df1 : DifferentiableAt ℝ f1 p := differentiableAt_realPartField _ _ p (hp1 ▸ hu2s)
    have df2 : DifferentiableAt ℝ f2 p := differentiableAt_realPartField _ _ p (hp1 ▸ hu2d)
    have df3 : DifferentiableAt ℝ f3 p := differentiableAt_realPartField _ _ p (hp1 ▸ hu2op)
    have df4 : DifferentiableAt ℝ f4 p := differentiableAt_realPartField _ _ p (hp1 ▸ hu2om)
    have dg1 : DifferentiableAt ℝ g1 p := differentiableAt_realPartField _ _ p (hp1 ▸ hu1p)
    have dg2 : DifferentiableAt ℝ g2 p := differentiableAt_realPartField _ _ p (hp1 ▸ hu1m)
    have dh1 : DifferentiableAt ℝ h1 p := differentiableAt_realPartField _ _ p (hp1 ▸ hu3p)
    have dh2 : DifferentiableAt ℝ h2 p := differentiableAt_realPartField _ _ p (hp1 ▸ hu3m)
    have h0self : nlSelf f0 p = 0 := nlSelf_meanFlowSecondOrderField (hp1 ▸ hu2m)
    rw [hu2_eq, hu1_eq, hu3_eq]
    rw [nlSelf_add df0 (((df1.add df2).add df3).add df4), h0self, zero_add]
    rw [nlCross_add_right ((df1.add df2).add df3) df4,
      nlCross_add_right (df1.add df2) df3, nlCross_add_right df1 df2]
    rw [nlSelf_add ((df1.add df2).add df3) df4, nlSelf_add (df1.add df2) df3, nlSelf_add df1 df2]
    rw [nlCross_add_left (df1.add df2) df3, nlCross_add_left df1 df2, nlCross_add_left df1 df2]
    rw [nlCross_add_left dg1 dg2, nlCross_add_right dh1 dh2, nlCross_add_right dh1 dh2]
    abel
  have ic0 : ∀ (p q : ℤ) (a : ℝ → Fin 3 → ℂ),
      (∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ a s j) y) → (p ≠ 0 ∨ q ≠ 0) →
      IsXZBoxIntegrable Lx Lz y
        (nlCross f0 (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) a)) ∧
      xzBoxAvg Lx Lz (nlCross f0 (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) a)) y = 0 :=
    fun p q a ha hpq ↦
      ⟨isXZBoxIntegrable_nlCross_meanFlowSecondOrder_realPartField Lx Lz y u2Mean _ a hu2m ha,
       xzBoxAvg_nlCross_meanFlowSecondOrder_int kx kz hkx hkz u2Mean p q a y hu2m ha hpq⟩
  have isH : ∀ (p q : ℤ) (a : ℝ → Fin 3 → ℂ),
      (∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ a s j) y) → (p ≠ 0 ∨ q ≠ 0) →
      IsXZBoxIntegrable Lx Lz y (nlSelf (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) a)) ∧
      xzBoxAvg Lx Lz (nlSelf (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) a)) y =
        (1 / 4 : ℝ) • WithLp.toLp 2 fun j ↦
          (fourierNlCross ((p : ℝ) * kx, (q : ℝ) * kz)
            (-((p : ℝ) * kx), -((q : ℝ) * kz)) a (fun s i ↦ star (a s i)) y j).re :=
    fun p q a ha hpq ↦
      ⟨isXZBoxIntegrable_nlSelf_realPartField Lx Lz y ((p : ℝ) * kx, (q : ℝ) * kz) a ha,
       xzBoxAvg_int_self kx kz hkx hkz p q a y ha hpq⟩
  have ipNe : ∀ (p₁ q₁ p₂ q₂ : ℤ) (a b : ℝ → Fin 3 → ℂ),
      (∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ a s j) y) →
      (∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ b s j) y) →
      (p₁ + p₂ ≠ 0 ∨ q₁ + q₂ ≠ 0) → ¬ (p₁ = p₂ ∧ q₁ = q₂) →
      IsXZBoxIntegrable Lx Lz y
        (nlCross (realPartField ((p₁ : ℝ) * kx, (q₁ : ℝ) * kz) a)
          (realPartField ((p₂ : ℝ) * kx, (q₂ : ℝ) * kz) b)) ∧
      xzBoxAvg Lx Lz
        (nlCross (realPartField ((p₁ : ℝ) * kx, (q₁ : ℝ) * kz) a)
          (realPartField ((p₂ : ℝ) * kx, (q₂ : ℝ) * kz) b)) y = 0 :=
    fun p₁ q₁ p₂ q₂ a b ha hb hadd hne ↦
      ⟨isXZBoxIntegrable_nlCross_realPartField Lx Lz y
        ((p₁ : ℝ) * kx, (q₁ : ℝ) * kz) ((p₂ : ℝ) * kx, (q₂ : ℝ) * kz) a b ha hb,
       xzBoxAvg_int_pair_ne kx kz hkx hkz p₁ q₁ p₂ q₂ a b y ha hb hadd hne⟩
  have ipEq : ∀ (p q : ℤ) (a b : ℝ → Fin 3 → ℂ),
      (∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ a s j) y) →
      (∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ b s j) y) → (p ≠ 0 ∨ q ≠ 0) →
      IsXZBoxIntegrable Lx Lz y
        (nlCross (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) a)
          (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) b)) ∧
      xzBoxAvg Lx Lz
        (nlCross (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) a)
          (realPartField ((p : ℝ) * kx, (q : ℝ) * kz) b)) y =
        (1 / 4 : ℝ) • WithLp.toLp 2 fun j ↦
          (fourierNlCross ((p : ℝ) * kx, (q : ℝ) * kz)
            (-((p : ℝ) * kx), -((q : ℝ) * kz)) a (fun s i ↦ star (b s i)) y j +
           fourierNlCross ((p : ℝ) * kx, (q : ℝ) * kz)
            (-((p : ℝ) * kx), -((q : ℝ) * kz)) b (fun s i ↦ star (a s i)) y j).re :=
    fun p q a b ha hb hpq ↦
      ⟨isXZBoxIntegrable_nlCross_realPartField Lx Lz y
        ((p : ℝ) * kx, (q : ℝ) * kz) ((p : ℝ) * kx, (q : ℝ) * kz) a b ha hb,
       xzBoxAvg_int_pair_eq kx kz hkx hkz p q a b y ha hb hpq⟩
  obtain ⟨ic01, hc01⟩ := ic0 0 2 u2Streak hu2s (by omega)
  obtain ⟨ic02, hc02⟩ := ic0 2 0 u2TwoD hu2d (by omega)
  obtain ⟨ic03, hc03⟩ := ic0 2 2 u2OblPlus hu2op (by omega)
  obtain ⟨ic04, hc04⟩ := ic0 (-2) 2 u2OblMinus hu2om (by omega)
  obtain ⟨is1, hs1⟩ := isH 0 2 u2Streak hu2s (by omega)
  obtain ⟨is2, hs2⟩ := isH 2 0 u2TwoD hu2d (by omega)
  obtain ⟨is3, hs3⟩ := isH 2 2 u2OblPlus hu2op (by omega)
  obtain ⟨is4, hs4⟩ := isH (-2) 2 u2OblMinus hu2om (by omega)
  obtain ⟨ic12, hc12⟩ := ipNe 0 2 2 0 u2Streak u2TwoD hu2s hu2d (by omega) (by decide)
  obtain ⟨ic13, hc13⟩ := ipNe 0 2 2 2 u2Streak u2OblPlus hu2s hu2op (by omega) (by decide)
  obtain ⟨ic23, hc23⟩ := ipNe 2 0 2 2 u2TwoD u2OblPlus hu2d hu2op (by omega) (by decide)
  obtain ⟨ic14, hc14⟩ := ipNe 0 2 (-2) 2 u2Streak u2OblMinus hu2s hu2om (by omega) (by decide)
  obtain ⟨ic24, hc24⟩ := ipNe 2 0 (-2) 2 u2TwoD u2OblMinus hu2d hu2om (by omega) (by decide)
  obtain ⟨ic34, hc34⟩ := ipNe 2 2 (-2) 2 u2OblPlus u2OblMinus hu2op hu2om (by omega) (by decide)
  obtain ⟨ig11, hg11⟩ := ipEq 1 1 u1Plus u3Plus hu1p hu3p (by omega)
  obtain ⟨ig22, hg22⟩ := ipEq (-1) 1 u1Minus u3Minus hu1m hu3m (by omega)
  obtain ⟨ig12, hg12⟩ := ipNe 1 1 (-1) 1 u1Plus u3Minus hu1p hu3m (by omega) (by decide)
  obtain ⟨ig21, hg21⟩ := ipNe (-1) 1 1 1 u1Minus u3Plus hu1m hu3p (by omega) (by decide)
  rw [xzBoxAvg_congr (g :=
    (((((((((((((((((nlCross f0 f1 + nlCross f0 f2) + nlCross f0 f3) + nlCross f0 f4) +
      nlSelf f1) + nlSelf f2) + nlSelf f3) + nlSelf f4) + nlCross f1 f2) +
      nlCross f1 f3) + nlCross f2 f3) + nlCross f1 f4) + nlCross f2 f4) +
      nlCross f3 f4) + nlCross g1 h1) + nlCross g2 h2) + nlCross g1 h2) + nlCross g2 h1))
    hexpand]
  let i02 := isXZBoxIntegrable_add ic01 ic02
  let i03 := isXZBoxIntegrable_add i02 ic03
  let i04 := isXZBoxIntegrable_add i03 ic04
  let i11 := isXZBoxIntegrable_add i04 is1
  let i12 := isXZBoxIntegrable_add i11 is2
  let i13 := isXZBoxIntegrable_add i12 is3
  let i14 := isXZBoxIntegrable_add i13 is4
  let i15 := isXZBoxIntegrable_add i14 ic12
  let i16 := isXZBoxIntegrable_add i15 ic13
  let i17 := isXZBoxIntegrable_add i16 ic23
  let i18 := isXZBoxIntegrable_add i17 ic14
  let i19 := isXZBoxIntegrable_add i18 ic24
  let i20 := isXZBoxIntegrable_add i19 ic34
  let i21 := isXZBoxIntegrable_add i20 ig11
  let i22 := isXZBoxIntegrable_add i21 ig22
  let i23 := isXZBoxIntegrable_add i22 ig12
  rw [xzBoxAvg_add i23 ig21, xzBoxAvg_add i22 ig12, xzBoxAvg_add i21 ig22,
    xzBoxAvg_add i20 ig11, xzBoxAvg_add i19 ic34, xzBoxAvg_add i18 ic24,
    xzBoxAvg_add i17 ic14, xzBoxAvg_add i16 ic23, xzBoxAvg_add i15 ic13,
    xzBoxAvg_add i14 ic12, xzBoxAvg_add i13 is4, xzBoxAvg_add i12 is3,
    xzBoxAvg_add i11 is2, xzBoxAvg_add i04 is1, xzBoxAvg_add i03 ic04,
    xzBoxAvg_add i02 ic03, xzBoxAvg_add ic01 ic02]
  dsimp only [Lx, Lz, f0, f1, f2, f3, f4, g1, g2, h1, h2]
  simp only [Int.cast_zero, zero_mul, Int.cast_one, Int.cast_ofNat, Int.cast_neg, one_mul,
    neg_mul] at ⊢
  simp only [Int.cast_zero, zero_mul, Int.cast_ofNat, Int.cast_neg,
    neg_mul] at hc01 hc02 hc03 hc04 hs1 hs2 hs3 hs4 hc12 hc13 hc23 hc14 hc24 hc34
  simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul] at hg11 hg22 hg12 hg21
  rw [hc01, hc02, hc03, hc04, hs1, hs2, hs3, hs4, hc12, hc13, hc23, hc14, hc24, hc34,
    hg11, hg22, hg12, hg21]
  ext j
  have hm1 : fourierNlCross (-kx, kz) (-(-kx), -kz) u1Minus (fun s i ↦ star (u3Minus s i)) y j =
      fourierNlCross (-(-kx, kz)) (-kx, kz) (fun s i ↦ star (u3Minus s i)) u1Minus y j := by
    have h := congrFun (fourierNlCross_comm (-kx, kz) (-(-kx), -kz) u1Minus
      (fun s i ↦ star (u3Minus s i)) y) j
    simpa [Prod.neg_mk] using h
  have hm2 : fourierNlCross (-kx, kz) (-(-kx), -kz) u3Minus (fun s i ↦ star (u1Minus s i)) y j =
      fourierNlCross (-(-kx, kz)) (-kx, kz) (fun s i ↦ star (u1Minus s i)) u3Minus y j := by
    have h := congrFun (fourierNlCross_comm (-kx, kz) (-(-kx), -kz) u3Minus
      (fun s i ↦ star (u1Minus s i)) y) j
    simpa [Prod.neg_mk] using h
  have h14 : ∀ z : ℂ, ((1 / 4 : ℂ) * z).re = (1 / 4 : ℝ) * z.re := fun z ↦ by
    have : (1 / 4 : ℂ) = ((1 / 4 : ℝ) : ℂ) := by norm_num
    rw [this, Complex.re_ofReal_mul]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_zero, zero_add,
    o4MeanForcing, Pi.smul_apply, Pi.add_apply, h14, Complex.add_re]
  rw [hm1, hm2]
  simp only [Prod.neg_mk, neg_neg]
  ring_nf

/-- Perturbation-hierarchy connection for `eq.o4mean`: for any expansion sequence `u` whose
orders `1, 2, 3` at time `t` match `obliqueFirstOrderField`, `secondOrderVelocityField`
(including `u_{(0,0)}^{(2)}`), and `obliqueThirdOrderPrincipalField`, the fourth-order effective
forcing `pertForcing d₁ (u · (t, ·)) 4` has exact rectangular period average equal to
`(o4MeanForcing ...).re`. -/
theorem xzBoxAvg_pertForcing_four_o4Mean
    (d₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (u : ℕ → ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (kx kz : ℝ) (hkx : kx ≠ 0) (hkz : kz ≠ 0)
    (u1Plus u1Minus : ℝ → Fin 3 → ℂ) (u2Mean : ℝ → ℝ)
    (u2Streak u2TwoD u2OblPlus u2OblMinus u3Plus u3Minus : ℝ → Fin 3 → ℂ)
    (y : ℝ)
    (hu1 : (fun x ↦ u 1 (t, x)) = obliqueFirstOrderField kx kz u1Plus u1Minus)
    (hu2 : (fun x ↦ u 2 (t, x)) =
      secondOrderVelocityField kx kz u2Mean u2Streak u2TwoD u2OblPlus u2OblMinus)
    (hu3 : (fun x ↦ u 3 (t, x)) = obliqueThirdOrderPrincipalField kx kz u3Plus u3Minus)
    (hu1p : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ u1Plus s j) y)
    (hu1m : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ u1Minus s j) y)
    (hu2m : DifferentiableAt ℝ u2Mean y)
    (hu2s : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ u2Streak s j) y)
    (hu2d : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ u2TwoD s j) y)
    (hu2op : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ u2OblPlus s j) y)
    (hu2om : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ u2OblMinus s j) y)
    (hu3p : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ u3Plus s j) y)
    (hu3m : ∀ j : Fin 3, DifferentiableAt ℝ (fun s ↦ u3Minus s j) y) :
    xzBoxAvg (2 * Real.pi / kx) (2 * Real.pi / kz)
        (pertForcing d₁ (fun k x ↦ u k (t, x)) 4) y =
      WithLp.toLp 2 fun j ↦
        (o4MeanForcing kx kz u1Plus u1Minus u2Streak u2TwoD u2OblPlus u2OblMinus
          u3Plus u3Minus y j).re := by
  have hpert : pertForcing d₁ (fun k x ↦ u k (t, x)) 4 =
      fun x ↦ nlSelf (secondOrderVelocityField kx kz u2Mean
          u2Streak u2TwoD u2OblPlus u2OblMinus) x +
        nlCross (obliqueFirstOrderField kx kz u1Plus u1Minus)
          (obliqueThirdOrderPrincipalField kx kz u3Plus u3Minus) x := by
    ext x j
    rw [pertForcing_four d₁ (fun k y' ↦ u k (t, y')) x]
    change (nlSelf (fun y' ↦ u 2 (t, y')) x +
      nlCross (fun y' ↦ u 1 (t, y')) (fun y' ↦ u 3 (t, y')) x) j = _
    rw [hu1, hu2, hu3]
  rw [hpert]
  exact xzBoxAvg_o4MeanForcing kx kz hkx hkz u1Plus u1Minus u2Mean u2Streak u2TwoD
    u2OblPlus u2OblMinus u3Plus u3Minus y hu1p hu1m hu2m hu2s hu2d hu2op hu2om hu3p hu3m

end MeanFlowForcing

end Papers.arxiv_2602_09137

end
