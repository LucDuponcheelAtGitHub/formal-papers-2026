module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Z. Ali, Yu. L. Sachkov, "The Lorentzian
   Problem on the Group $SU(2)$", arXiv:2607.11592, https://arxiv.org/abs/2607.11592. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Geometry.Manifold.LocalDiffeomorph
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2607_11592.Extremals

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.Geometry.Manifold.Immersion.Differential
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic

/-!
# The Lorentzian Problem on $SU(2)$: Exponential Map and Jacobian Determinant

Normal exponential map from `1 : SU2`, its coordinate representation in the identity hemisphere
chart $(y_1, x_2, y_2)$, explicit partial derivatives, factored chart Jacobian determinant,
intrinsic Pauli-frame differential determinant, and periodic conjugate-point series
$t_k = 2k\pi / \sqrt{\cosh(2\theta_0)}$ from `arXiv:2607.11592` under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.11592».normalExpSU2`, `Papers.«arxiv-2607.11592».normalExpChart`
* `Papers.«arxiv-2607.11592».conjugateFactorF`, `Papers.«arxiv-2607.11592».conjugateFactorG`
* `Papers.«arxiv-2607.11592».normalExpChartJacobian`
* `Papers.«arxiv-2607.11592».det_normalExpChartJacobian`
* `Papers.«arxiv-2607.11592».IsConjugateTime`, `Papers.«arxiv-2607.11592».det_normalExpPauliLinear`
* `Papers.«arxiv-2607.11592».isConjugateTime_iff`, `Papers.«arxiv-2607.11592».conjugateSeriesTime`

## Source correspondence

* `main.tex`, Section 4.3 (Proposition 2, `main.tex:914--921`;
  Corollary 2, `main.tex:1052--1055`).

## Formalization notes

In `main.tex` (Section 4.3), Proposition 2 (`main.tex:914--921`) computes the
Jacobian determinant in the hemisphere chart $(y_1, x_2, y_2)$, which degenerates along the equator
$x_1 = 0$. Here `conjugateFactorG` equals $\sqrt{\cosh(2\theta_0)}\,x_1$
(`conjugateFactorG_eq_mul_x1`), while the intrinsic differential `normalExpPauliLinear` on `SU2`
has determinant proportional solely to $\sin(\frac{t}{2}\sqrt{\cosh(2\theta_0)})\,f(t)$
(`det_normalExpPauliLinear`), with no `conjugateFactorG` factor.
-/

public section

open Bundle Filter Function Manifold Metric Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace Papers.arxiv_2607_11592

open TauCeti TauCeti.Lie TauCeti.Manifold
open scoped Papers.arxiv_2607_11592

/-! ### 1. Normal Exponential Map on `SU2` and in the Identity Hemisphere Chart -/

/-- Normal exponential map $\mathbb{R}^3 \to \mathrm{SU}(2)$ from `1 : SU2`, sending
`p = ![t, θ₀, φ₀]` to `normalExtremalSU2 θ₀ φ₀ 1 t`. -/
def normalExpSU2 (p : Fin 3 → ℝ) : SU2 := normalExtremalSU2 (p 1) (p 2) 1 (p 0)

/-- Definitional unfolding of `normalExpSU2`. -/
theorem normalExpSU2_def (p : Fin 3 → ℝ) :
    normalExpSU2 p = normalExtremalSU2 (p 1) (p 2) 1 (p 0) := by rw [normalExpSU2]

@[simp] theorem normalExpSU2_vecCons (t θ₀ φ₀ : ℝ) :
    normalExpSU2 ![t, θ₀, φ₀] = normalExtremalSU2 θ₀ φ₀ 1 t := by rw [normalExpSU2_def]; rfl

/-- Evaluation of `normalExpSU2` at $t = 0$ yields `1 : SU2`. -/
theorem normalExpSU2_zero_time (θ₀ φ₀ : ℝ) : normalExpSU2 ![0, θ₀, φ₀] = 1 := by simp

private theorem contDiff_normalParamM : ContDiff ℝ ∞ normalParamM := by
  rw [funext normalParamM_def, contDiff_iff_contDiffAt]
  exact fun θ₀ ↦ ((Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id)).contDiffAt).sqrt
    (Real.cosh_pos (2 * θ₀)).ne'

private theorem contDiff_normalExpSU2_entry (i j : Fin 2) :
    ContDiff ℝ ∞ (fun p : Fin 3 → ℝ ↦ (normalExpSU2 p).1 i j) := by
  have hent (p : Fin 3 → ℝ) : (normalExpSU2 p).1 =
      extremalFactorMatrix (-Real.cosh (p 1)) (Real.sin (p 2) * Real.sinh (p 1))
        (Real.cos (p 2) * Real.sinh (p 1)) (normalParamM (p 1)) (p 0) := by
    rw [normalExpSU2_def, coe_normalExtremalSU2]; exact Matrix.one_mul _
  simp_rw [hent, extremalFactorMatrix_def]
  have hp (k : Fin 3) : ContDiff ℝ ∞ (fun p : Fin 3 → ℝ ↦ p k) :=
    contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) k
  have hm := contDiff_normalParamM.comp (hp 1)
  have hm_ne (p : Fin 3 → ℝ) : normalParamM (p 1) ≠ 0 := normalParamM_ne_zero (p 1)
  have hh1 := (Real.contDiff_cosh.comp (hp 1)).neg
  have ha := (Real.contDiff_sin.comp (hp 2)).mul (Real.contDiff_sinh.comp (hp 1))
  have hc := (Real.contDiff_cos.comp (hp 2)).mul (Real.contDiff_sinh.comp (hp 1))
  have hc1 := Real.contDiff_cos.comp (hh1.mul (hp 0))
  have hs1 := Real.contDiff_sin.comp (hh1.mul (hp 0))
  have hc2 := Real.contDiff_cos.comp (((hp 0).div_const 2).mul hm)
  have hs2 := Real.contDiff_sin.comp (((hp 0).div_const 2).mul hm)
  have hα1 : ContDiff ℝ ∞
      (fun p : Fin 3 → ℝ ↦ extremalAlpha1 (-Real.cosh (p 1)) (normalParamM (p 1)) (p 0)) :=
    (funext fun _ ↦ extremalAlpha1_def _ _ _) ▸ hc1.mul hc2
  have hα2 : ContDiff ℝ ∞
      (fun p : Fin 3 → ℝ ↦ extremalAlpha2 (-Real.cosh (p 1)) (normalParamM (p 1)) (p 0)) :=
    (funext fun _ ↦ extremalAlpha2_def _ _ _) ▸ hs1.mul hs2
  have hα3 : ContDiff ℝ ∞
      (fun p : Fin 3 → ℝ ↦ extremalAlpha3 (-Real.cosh (p 1)) (normalParamM (p 1)) (p 0)) :=
    (funext fun _ ↦ extremalAlpha3_def _ _ _) ▸ hc1.mul hs2
  have hα4 : ContDiff ℝ ∞
      (fun p : Fin 3 → ℝ ↦ extremalAlpha4 (-Real.cosh (p 1)) (normalParamM (p 1)) (p 0)) :=
    (funext fun _ ↦ extremalAlpha4_def _ _ _) ▸ hs1.mul hc2
  have hmk {f g : (Fin 3 → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
      ContDiff ℝ ∞ (fun p : Fin 3 → ℝ ↦ (⟨f p, g p⟩ : ℂ)) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (hf.prodMk hg)
  have hz0 := hmk (hα1.add ((hh1.div hm hm_ne).mul hα2))
    ((((ha.div hm hm_ne).mul hα3).add ((hc.div hm hm_ne).mul hα2)).neg)
  have hz1 := hmk (((ha.div hm hm_ne).mul hα2).sub ((hc.div hm hm_ne).mul hα3))
    (hα4.sub ((hh1.div hm hm_ne).mul hα3))
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one,
    su2MatrixOfPair_apply_zero_zero, su2MatrixOfPair_apply_zero_one,
    su2MatrixOfPair_apply_one_zero, su2MatrixOfPair_apply_one_one] <;>
    [exact hz0; exact hz1; exact (Complex.conjCLE.toContinuousLinearMap.contDiff.comp hz1).neg;
     exact Complex.conjCLE.toContinuousLinearMap.contDiff.comp hz0]

/-- Global $C^\infty$ smoothness of `normalExpSU2` as a map from $\mathbb{R}^3$ to `SU2`. -/
theorem contMDiff_normalExpSU2 : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ normalExpSU2 :=
  (contMDiff_su2_iff_entries le_rfl).mpr fun i j ↦
    contMDiff_iff_contDiff.mpr (contDiff_normalExpSU2_entry i j)

/-- Explicit real-coordinate formulas $(x_1, y_1, x_2, y_2)$ for normal extremals from `1 : SU2`. -/
theorem normalExpSU2_realCoords_one (t θ₀ φ₀ : ℝ) :
    let q := normalExpSU2 ![t, θ₀, φ₀]; let m := normalParamM θ₀
    ![(q.1 0 0).re, (q.1 0 0).im, (q.1 0 1).re, (q.1 0 1).im] =
      ![Real.cos (Real.cosh θ₀ * t) * Real.cos (t / 2 * m) +
          (Real.cosh θ₀ / m) * Real.sin (Real.cosh θ₀ * t) * Real.sin (t / 2 * m),
        -(Real.sin φ₀ * Real.sinh θ₀ / m) * Real.cos (Real.cosh θ₀ * t) * Real.sin (t / 2 * m) +
          (Real.cos φ₀ * Real.sinh θ₀ / m) * Real.sin (Real.cosh θ₀ * t) * Real.sin (t / 2 * m),
        -(Real.sin φ₀ * Real.sinh θ₀ / m) * Real.sin (Real.cosh θ₀ * t) * Real.sin (t / 2 * m) -
          (Real.cos φ₀ * Real.sinh θ₀ / m) * Real.cos (Real.cosh θ₀ * t) * Real.sin (t / 2 * m),
        -Real.sin (Real.cosh θ₀ * t) * Real.cos (t / 2 * m) +
          (Real.cosh θ₀ / m) * Real.cos (Real.cosh θ₀ * t) * Real.sin (t / 2 * m)] := by
  dsimp only; rw [normalExpSU2_vecCons]
  have hcoords := normalExtremalSU2_realCoords θ₀ φ₀ 1 t; dsimp only at hcoords
  rw [hcoords, show ((1 : SU2).1 0 0).re = 1 by simp, show ((1 : SU2).1 0 0).im = 0 by simp,
    show ((1 : SU2).1 0 1).re = 0 by simp, show ((1 : SU2).1 0 1).im = 0 by simp,
    normalExtremalRealCoords_def, extremalRealCoordsOfParams_def]
  simp only [extremalAlpha1_def, extremalAlpha2_def, extremalAlpha3_def, extremalAlpha4_def,
    neg_mul, Real.cos_neg, Real.sin_neg]
  ext k; fin_cases k <;> simp <;> ring

/-- Coordinate representation $(y_1, x_2, y_2)$ of `normalExpSU2` in `su2RealChartCoord`. -/
def normalExpChart (p : Fin 3 → ℝ) : Fin 3 → ℝ := su2RealChartCoord (normalExpSU2 p)

/-- Definitional unfolding of `normalExpChart`. -/
theorem normalExpChart_def (p : Fin 3 → ℝ) :
    normalExpChart p = su2RealChartCoord (normalExpSU2 p) := by rw [normalExpChart]

/-- Explicit coordinate formula for `normalExpChart ![t, θ₀, φ₀]`. -/
theorem normalExpChart_eq (t θ₀ φ₀ : ℝ) :
    normalExpChart ![t, θ₀, φ₀] =
      let m := normalParamM θ₀
      ![-(Real.sin φ₀ * Real.sinh θ₀ / m) * Real.cos (Real.cosh θ₀ * t) * Real.sin (t / 2 * m) +
          (Real.cos φ₀ * Real.sinh θ₀ / m) * Real.sin (Real.cosh θ₀ * t) * Real.sin (t / 2 * m),
        -(Real.sin φ₀ * Real.sinh θ₀ / m) * Real.sin (Real.cosh θ₀ * t) * Real.sin (t / 2 * m) -
          (Real.cos φ₀ * Real.sinh θ₀ / m) * Real.cos (Real.cosh θ₀ * t) * Real.sin (t / 2 * m),
        -Real.sin (Real.cosh θ₀ * t) * Real.cos (t / 2 * m) +
          (Real.cosh θ₀ / m) * Real.cos (Real.cosh θ₀ * t) * Real.sin (t / 2 * m)] := by
  have hc := normalExpSU2_realCoords_one t θ₀ φ₀; dsimp only at hc ⊢
  have h1 := congrFun hc 1; have h2 := congrFun hc 2; have h3 := congrFun hc 3
  simp only [Matrix.cons_val_one, Matrix.cons_val] at h1 h2 h3
  rw [normalExpChart_def, su2RealChartCoord_def, h1, h2, h3]

/-- Global $C^\infty$ smoothness of `normalExpChart` on $\mathbb{R}^3$. -/
theorem contDiff_normalExpChart : ContDiff ℝ ∞ normalExpChart :=
  contMDiff_iff_contDiff.mp (contMDiff_su2RealChartCoord.comp contMDiff_normalExpSU2)

/-! ### 2. Factor Functions, Partial Derivatives, and Chart Jacobian Matrix -/

/-- Intrinsic conjugate-point factor
$f(t) = \sqrt{\cosh(2\theta_0)}\sinh^2\theta_0\,t\cos(\frac{t}{2}\sqrt{\cosh(2\theta_0)})
+ \sin(\frac{t}{2}\sqrt{\cosh(2\theta_0)})$. -/
def conjugateFactorF (θ₀ t : ℝ) : ℝ :=
  normalParamM θ₀ * Real.sinh θ₀ ^ 2 * t * Real.cos (t / 2 * normalParamM θ₀) +
    Real.sin (t / 2 * normalParamM θ₀)

/-- Definitional unfolding of `conjugateFactorF`. -/
theorem conjugateFactorF_def (θ₀ t : ℝ) :
    conjugateFactorF θ₀ t =
      normalParamM θ₀ * Real.sinh θ₀ ^ 2 * t * Real.cos (t / 2 * normalParamM θ₀) +
        Real.sin (t / 2 * normalParamM θ₀) := by rw [conjugateFactorF]

/-- Chart-equator factor
$g(t) = \sqrt{\cosh(2\theta_0)}\cos(t\cosh\theta_0)\cos(\frac{t}{2}\sqrt{\cosh(2\theta_0)})
+ \cosh\theta_0\sin(t\cosh\theta_0)\sin(\frac{t}{2}\sqrt{\cosh(2\theta_0)})$. -/
def conjugateFactorG (θ₀ t : ℝ) : ℝ :=
  normalParamM θ₀ * Real.cos (t * Real.cosh θ₀) * Real.cos (t / 2 * normalParamM θ₀) +
    Real.cosh θ₀ * Real.sin (t * Real.cosh θ₀) * Real.sin (t / 2 * normalParamM θ₀)

/-- Definitional unfolding of `conjugateFactorG`. -/
theorem conjugateFactorG_def (θ₀ t : ℝ) :
    conjugateFactorG θ₀ t =
      normalParamM θ₀ * Real.cos (t * Real.cosh θ₀) * Real.cos (t / 2 * normalParamM θ₀) +
        Real.cosh θ₀ * Real.sin (t * Real.cosh θ₀) * Real.sin (t / 2 * normalParamM θ₀) := by
  rw [conjugateFactorG]

/-- Geometric identity identifying `conjugateFactorG θ₀ t` with `normalParamM θ₀ * x₁`. -/
theorem conjugateFactorG_eq_mul_x1 (θ₀ φ₀ t : ℝ) :
    conjugateFactorG θ₀ t = normalParamM θ₀ * ((normalExpSU2 ![t, θ₀, φ₀]).1 0 0).re := by
  have hx1 := congrFun (normalExpSU2_realCoords_one t θ₀ φ₀) 0
  simp only [Matrix.cons_val_zero] at hx1
  rw [hx1, conjugateFactorG_def, show t * Real.cosh θ₀ = Real.cosh θ₀ * t by ring]
  field_simp [normalParamM_ne_zero θ₀]

private theorem hasDerivAt_vec3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun s ↦ ![f₀ s, f₁ s, f₂ s]) ![d₀, d₁, d₂] t := by
  rw [hasDerivAt_pi]; intro i; fin_cases i <;> [exact h₀; exact h₁; exact h₂]

private theorem hasDerivAt_cos_linear (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (a * s)) (-Real.sin (a * t) * a) t :=
  (Real.hasDerivAt_cos (a * t)).comp t (by simpa using (hasDerivAt_id' t).const_mul a)

private theorem hasDerivAt_sin_linear (a t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (a * s)) (Real.cos (a * t) * a) t :=
  (Real.hasDerivAt_sin (a * t)).comp t (by simpa using (hasDerivAt_id' t).const_mul a)

private theorem hasDerivAt_cos_half_mul (m t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.cos (s / 2 * m)) (-Real.sin (t / 2 * m) * (m / 2)) t := by
  have ha : HasDerivAt (fun s : ℝ ↦ s / 2 * m) (m / 2) t :=
    (((hasDerivAt_id' t).div_const 2).mul_const m).congr_deriv (by ring)
  exact (Real.hasDerivAt_cos (t / 2 * m)).comp t ha

private theorem hasDerivAt_sin_half_mul (m t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.sin (s / 2 * m)) (Real.cos (t / 2 * m) * (m / 2)) t := by
  have ha : HasDerivAt (fun s : ℝ ↦ s / 2 * m) (m / 2) t :=
    (((hasDerivAt_id' t).div_const 2).mul_const m).congr_deriv (by ring)
  exact (Real.hasDerivAt_sin (t / 2 * m)).comp t ha

private theorem hasDerivAt_normalParamM (θ₀ : ℝ) :
    HasDerivAt normalParamM (Real.sinh (2 * θ₀) / normalParamM θ₀) θ₀ := by
  have ha : HasDerivAt (fun θ : ℝ ↦ 2 * θ) 2 θ₀ := by simpa using (hasDerivAt_id' θ₀).const_mul 2
  have h2 : HasDerivAt (fun θ : ℝ ↦ Real.cosh (2 * θ)) (2 * Real.sinh (2 * θ₀)) θ₀ :=
    ((Real.hasDerivAt_cosh (2 * θ₀)).comp θ₀ ha).congr_deriv (by ring)
  have hsq : HasDerivAt (fun θ : ℝ ↦ √(Real.cosh (2 * θ)))
      (Real.sinh (2 * θ₀) / normalParamM θ₀) θ₀ :=
    (h2.sqrt (Real.cosh_pos (2 * θ₀)).ne').congr_deriv (by rw [normalParamM_def]; ring)
  exact hsq.congr_of_eventuallyEq (Filter.Eventually.of_forall normalParamM_def)

private theorem hasDerivAt_cosh_div_normalParamM (θ₀ : ℝ) :
    HasDerivAt (fun θ : ℝ ↦ Real.cosh θ / normalParamM θ)
      (-Real.sinh θ₀ / normalParamM θ₀ ^ 3) θ₀ := by
  refine ((Real.hasDerivAt_cosh θ₀).div (hasDerivAt_normalParamM θ₀)
    (normalParamM_ne_zero θ₀)).congr_deriv ?_
  have hm2 : normalParamM θ₀ ^ 2 = 2 * Real.cosh θ₀ ^ 2 - 1 := by
    rw [normalParamM_sq, Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq θ₀]
  rw [Real.sinh_two_mul]; field_simp [normalParamM_ne_zero θ₀]
  linear_combination Real.sinh θ₀ * hm2

private theorem hasDerivAt_sinh_div_normalParamM (θ₀ : ℝ) :
    HasDerivAt (fun θ : ℝ ↦ Real.sinh θ / normalParamM θ)
      (Real.cosh θ₀ / normalParamM θ₀ ^ 3) θ₀ := by
  refine ((Real.hasDerivAt_sinh θ₀).div (hasDerivAt_normalParamM θ₀)
    (normalParamM_ne_zero θ₀)).congr_deriv ?_
  have hm2 : normalParamM θ₀ ^ 2 = 1 + 2 * Real.sinh θ₀ ^ 2 := by
    rw [normalParamM_sq, Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq θ₀]
  rw [Real.sinh_two_mul]; field_simp [normalParamM_ne_zero θ₀]
  linear_combination hm2

/-- Partial derivative $\partial_t x_1(t, \theta_0, \varphi_0)$ of entry `(0, 0)`. -/
theorem hasDerivAt_normalExp_x1_t (t θ₀ φ₀ : ℝ) :
    HasDerivAt (fun s ↦ ((normalExpSU2 ![s, θ₀, φ₀]).1 0 0).re)
      (-((-Real.cosh θ₀) / 2) * extremalAlpha4 (-Real.cosh θ₀) (normalParamM θ₀) t +
        ((-Real.cosh θ₀) ^ 2 / normalParamM θ₀ - normalParamM θ₀ / 2) *
          extremalAlpha3 (-Real.cosh θ₀) (normalParamM θ₀) t) t := by
  have hfn (s : ℝ) : ((normalExpSU2 ![s, θ₀, φ₀]).1 0 0).re =
      Real.cos (Real.cosh θ₀ * s) * Real.cos (s / 2 * normalParamM θ₀) +
        (Real.cosh θ₀ / normalParamM θ₀) * Real.sin (Real.cosh θ₀ * s) *
          Real.sin (s / 2 * normalParamM θ₀) := by
    simpa only [Matrix.cons_val_zero] using congrFun (normalExpSU2_realCoords_one s θ₀ φ₀) 0
  simp_rw [hfn]
  refine (((hasDerivAt_cos_linear (Real.cosh θ₀) t).mul
    (hasDerivAt_cos_half_mul (normalParamM θ₀) t)).add
    (((hasDerivAt_sin_linear (Real.cosh θ₀) t).const_mul (Real.cosh θ₀ / normalParamM θ₀)).mul
      (hasDerivAt_sin_half_mul (normalParamM θ₀) t))).congr_deriv ?_
  simp only [extremalAlpha3_def, extremalAlpha4_def, neg_mul, Real.cos_neg, Real.sin_neg]
  field_simp [normalParamM_ne_zero θ₀]; ring

/-- Vector representing $\partial_t (y_1, x_2, y_2)$ in terms of `extremalAlpha1..4`. -/
def normalExpChartDerivT (t θ₀ φ₀ : ℝ) : Fin 3 → ℝ :=
  let h₁ := -Real.cosh θ₀; let m := normalParamM θ₀
  let a := Real.sin φ₀ * Real.sinh θ₀; let c := Real.cos φ₀ * Real.sinh θ₀
  ![-(a / 2) * extremalAlpha1 h₁ m t + a * h₁ / m * extremalAlpha2 h₁ m t -
      c * h₁ / m * extremalAlpha3 h₁ m t - c / 2 * extremalAlpha4 h₁ m t,
    -(c / 2) * extremalAlpha1 h₁ m t + c * h₁ / m * extremalAlpha2 h₁ m t +
      a * h₁ / m * extremalAlpha3 h₁ m t + a / 2 * extremalAlpha4 h₁ m t,
    h₁ / 2 * extremalAlpha1 h₁ m t + (h₁ ^ 2 / m - m / 2) * extremalAlpha2 h₁ m t]

/-- Partial derivative $\partial_t (y_1, x_2, y_2)$ of `normalExpChart` with respect to `t`. -/
theorem hasDerivAt_normalExpChart_t (t θ₀ φ₀ : ℝ) :
    HasDerivAt (fun s ↦ normalExpChart ![s, θ₀, φ₀]) (normalExpChartDerivT t θ₀ φ₀) t := by
  simp_rw [normalExpChart_eq, normalExpChartDerivT]
  have hc1 := hasDerivAt_cos_linear (Real.cosh θ₀) t
  have hs1 := hasDerivAt_sin_linear (Real.cosh θ₀) t
  have hc2 := hasDerivAt_cos_half_mul (normalParamM θ₀) t
  have hs2 := hasDerivAt_sin_half_mul (normalParamM θ₀) t
  refine hasDerivAt_vec3 ?_ ?_ ?_
  · refine (((hc1.const_mul (-(Real.sin φ₀ * Real.sinh θ₀ / normalParamM θ₀))).mul hs2).add
      ((hs1.const_mul (Real.cos φ₀ * Real.sinh θ₀ / normalParamM θ₀)).mul hs2)).congr_deriv ?_
    simp only [extremalAlpha1_def, extremalAlpha2_def, extremalAlpha3_def, extremalAlpha4_def,
      neg_mul, Real.cos_neg, Real.sin_neg]; field_simp [normalParamM_ne_zero θ₀]; ring
  · refine (((hs1.const_mul (-(Real.sin φ₀ * Real.sinh θ₀ / normalParamM θ₀))).mul hs2).sub
      ((hc1.const_mul (Real.cos φ₀ * Real.sinh θ₀ / normalParamM θ₀)).mul hs2)).congr_deriv ?_
    simp only [extremalAlpha1_def, extremalAlpha2_def, extremalAlpha3_def, extremalAlpha4_def,
      neg_mul, Real.cos_neg, Real.sin_neg]; field_simp [normalParamM_ne_zero θ₀]; ring
  · refine ((hs1.neg.mul hc2).add
      ((hc1.const_mul (Real.cosh θ₀ / normalParamM θ₀)).mul hs2)).congr_deriv ?_
    simp only [Pi.neg_apply, extremalAlpha1_def, extremalAlpha2_def, neg_mul, Real.cos_neg,
      Real.sin_neg]; field_simp [normalParamM_ne_zero θ₀]; ring

/-- Partial derivative $\partial_{\varphi_0} x_1(t, \theta_0, \varphi_0) = 0$. -/
theorem hasDerivAt_normalExp_x1_phi (t θ₀ φ₀ : ℝ) :
    HasDerivAt (fun φ ↦ ((normalExpSU2 ![t, θ₀, φ]).1 0 0).re) 0 φ₀ := by
  have hfn (φ : ℝ) : ((normalExpSU2 ![t, θ₀, φ]).1 0 0).re =
      Real.cos (Real.cosh θ₀ * t) * Real.cos (t / 2 * normalParamM θ₀) +
        (Real.cosh θ₀ / normalParamM θ₀) * Real.sin (Real.cosh θ₀ * t) *
          Real.sin (t / 2 * normalParamM θ₀) := by
    simpa only [Matrix.cons_val_zero] using congrFun (normalExpSU2_realCoords_one t θ₀ φ) 0
  simp_rw [hfn]; exact hasDerivAt_const φ₀ _

/-- Vector representing $\partial_{\varphi_0} (y_1, x_2, y_2)$ in `extremalAlpha2..3`. -/
def normalExpChartDerivPhi (t θ₀ φ₀ : ℝ) : Fin 3 → ℝ :=
  let h₁ := -Real.cosh θ₀; let m := normalParamM θ₀
  let a := Real.sin φ₀ * Real.sinh θ₀; let c := Real.cos φ₀ * Real.sinh θ₀
  ![-(c / m) * extremalAlpha3 h₁ m t + a / m * extremalAlpha2 h₁ m t,
    c / m * extremalAlpha2 h₁ m t + a / m * extremalAlpha3 h₁ m t, 0]

/-- Partial derivative $\partial_{\varphi_0} (y_1, x_2, y_2)$ of `normalExpChart`. -/
theorem hasDerivAt_normalExpChart_phi (t θ₀ φ₀ : ℝ) :
    HasDerivAt (fun φ ↦ normalExpChart ![t, θ₀, φ]) (normalExpChartDerivPhi t θ₀ φ₀) φ₀ := by
  simp_rw [normalExpChart_eq, normalExpChartDerivPhi]
  have hsp : HasDerivAt (fun φ : ℝ ↦ -(Real.sin φ * Real.sinh θ₀ / normalParamM θ₀))
      (-(Real.cos φ₀ * Real.sinh θ₀ / normalParamM θ₀)) φ₀ :=
    (((Real.hasDerivAt_sin φ₀).mul_const
      (Real.sinh θ₀ / normalParamM θ₀)).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun φ ↦ by simp only [Pi.neg_apply]; ring)).congr_deriv (by ring)
  have hcp : HasDerivAt (fun φ : ℝ ↦ Real.cos φ * Real.sinh θ₀ / normalParamM θ₀)
      (-(Real.sin φ₀ * Real.sinh θ₀ / normalParamM θ₀)) φ₀ :=
    (((Real.hasDerivAt_cos φ₀).mul_const
      (Real.sinh θ₀ / normalParamM θ₀)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun φ ↦ by ring)).congr_deriv (by ring)
  refine hasDerivAt_vec3 ?_ ?_ (hasDerivAt_const φ₀ _)
  · refine (((hsp.mul_const _).mul_const _).add ((hcp.mul_const _).mul_const _)).congr_deriv ?_
    simp only [extremalAlpha2_def, extremalAlpha3_def, neg_mul, Real.cos_neg, Real.sin_neg]; ring
  · refine (((hsp.mul_const _).mul_const _).sub ((hcp.mul_const _).mul_const _)).congr_deriv ?_
    simp only [extremalAlpha2_def, extremalAlpha3_def, neg_mul, Real.cos_neg, Real.sin_neg]; ring

private theorem hasDerivAt_cos_cosh_mul (t θ₀ : ℝ) :
    HasDerivAt (fun θ ↦ Real.cos (Real.cosh θ * t))
      (-t * Real.sinh θ₀ * Real.sin (Real.cosh θ₀ * t)) θ₀ := by
  refine ((Real.hasDerivAt_cos (Real.cosh θ₀ * t)).comp θ₀
    ((Real.hasDerivAt_cosh θ₀).mul_const t)).congr_deriv ?_; ring

private theorem hasDerivAt_sin_cosh_mul (t θ₀ : ℝ) :
    HasDerivAt (fun θ ↦ Real.sin (Real.cosh θ * t))
      (t * Real.sinh θ₀ * Real.cos (Real.cosh θ₀ * t)) θ₀ := by
  refine ((Real.hasDerivAt_sin (Real.cosh θ₀ * t)).comp θ₀
    ((Real.hasDerivAt_cosh θ₀).mul_const t)).congr_deriv ?_; ring

private theorem hasDerivAt_cos_half_paramM (t θ₀ : ℝ) :
    HasDerivAt (fun θ ↦ Real.cos (t / 2 * normalParamM θ))
      (-t * Real.sinh θ₀ * Real.cosh θ₀ / normalParamM θ₀ *
        Real.sin (t / 2 * normalParamM θ₀)) θ₀ := by
  refine ((Real.hasDerivAt_cos (t / 2 * normalParamM θ₀)).comp θ₀
    ((hasDerivAt_normalParamM θ₀).const_mul (t / 2))).congr_deriv ?_
  rw [Real.sinh_two_mul]; field_simp [normalParamM_ne_zero θ₀]

private theorem hasDerivAt_sin_half_paramM (t θ₀ : ℝ) :
    HasDerivAt (fun θ ↦ Real.sin (t / 2 * normalParamM θ))
      (t * Real.sinh θ₀ * Real.cosh θ₀ / normalParamM θ₀ *
        Real.cos (t / 2 * normalParamM θ₀)) θ₀ := by
  refine ((Real.hasDerivAt_sin (t / 2 * normalParamM θ₀)).comp θ₀
    ((hasDerivAt_normalParamM θ₀).const_mul (t / 2))).congr_deriv ?_
  rw [Real.sinh_two_mul]; field_simp [normalParamM_ne_zero θ₀]

/-- Partial derivative $\partial_{\theta_0} x_1(t, \theta_0, \varphi_0)$. -/
theorem hasDerivAt_normalExp_x1_theta (t θ₀ φ₀ : ℝ) :
    HasDerivAt (fun θ ↦ ((normalExpSU2 ![t, θ, φ₀]).1 0 0).re)
      (t * Real.sinh θ₀ ^ 3 / normalParamM θ₀ ^ 2 *
          extremalAlpha4 (-Real.cosh θ₀) (normalParamM θ₀) t +
        Real.sinh θ₀ / normalParamM θ₀ ^ 3 *
          extremalAlpha2 (-Real.cosh θ₀) (normalParamM θ₀) t) θ₀ := by
  have hfn (θ : ℝ) : ((normalExpSU2 ![t, θ, φ₀]).1 0 0).re =
      Real.cos (Real.cosh θ * t) * Real.cos (t / 2 * normalParamM θ) +
        (Real.cosh θ / normalParamM θ) * Real.sin (Real.cosh θ * t) *
          Real.sin (t / 2 * normalParamM θ) := by
    simpa only [Matrix.cons_val_zero] using congrFun (normalExpSU2_realCoords_one t θ φ₀) 0
  simp_rw [hfn]
  refine (((hasDerivAt_cos_cosh_mul t θ₀).mul (hasDerivAt_cos_half_paramM t θ₀)).add
    (((hasDerivAt_cosh_div_normalParamM θ₀).mul (hasDerivAt_sin_cosh_mul t θ₀)).mul
      (hasDerivAt_sin_half_paramM t θ₀))).congr_deriv ?_
  simp only [Pi.mul_apply, extremalAlpha2_def, extremalAlpha4_def, neg_mul, Real.sin_neg]
  have hm2 : normalParamM θ₀ ^ 2 = Real.cosh θ₀ ^ 2 + Real.sinh θ₀ ^ 2 := by
    rw [normalParamM_sq, Real.cosh_two_mul]
  generalize Real.sin (Real.cosh θ₀ * t) = s₁; generalize Real.cos (Real.cosh θ₀ * t) = c₁
  generalize Real.sin (t / 2 * normalParamM θ₀) = s₂
  generalize Real.cos (t / 2 * normalParamM θ₀) = c₂
  field_simp [normalParamM_ne_zero θ₀]
  linear_combination -t * Real.sinh θ₀ * s₁ * c₂ * normalParamM θ₀ * hm2

/-- Vector representing $\partial_{\theta_0} (y_1, x_2, y_2)$ in terms of `extremalAlpha1..4`. -/
def normalExpChartDerivTheta (t θ₀ φ₀ : ℝ) : Fin 3 → ℝ :=
  let h₁ := -Real.cosh θ₀; let m := normalParamM θ₀
  let a := Real.sin φ₀ * Real.sinh θ₀; let c := Real.cos φ₀ * Real.sinh θ₀
  let α₁ := extremalAlpha1 h₁ m t; let α₂ := extremalAlpha2 h₁ m t
  let α₃ := extremalAlpha3 h₁ m t; let α₄ := extremalAlpha4 h₁ m t
  ![-t * (a * Real.tanh (2 * θ₀) / 2) * α₁ -
      (t * a * Real.sinh θ₀ / m - Real.cos φ₀ * h₁ / m ^ 3) * α₂ +
      (Real.sin φ₀ * h₁ / m ^ 3 + t * c * Real.sinh θ₀ / m) * α₃ -
      t * (c * Real.tanh (2 * θ₀) / 2) * α₄,
    -t * (c * Real.tanh (2 * θ₀) / 2) * α₁ +
      (-Real.sin φ₀ * h₁ / m ^ 3 - t * c * Real.sinh θ₀ / m) * α₂ -
      (t * a * Real.sinh θ₀ / m - Real.cos φ₀ * h₁ / m ^ 3) * α₃ +
      t * (a * Real.tanh (2 * θ₀) / 2) * α₄,
    -t * (Real.sinh θ₀ ^ 3 / m ^ 2) * α₁ - Real.sinh θ₀ / m ^ 3 * α₃]

/-- Partial derivative $\partial_{\theta_0} (y_1, x_2, y_2)$ of `normalExpChart`. -/
theorem hasDerivAt_normalExpChart_theta (t θ₀ φ₀ : ℝ) :
    HasDerivAt (fun θ ↦ normalExpChart ![t, θ, φ₀]) (normalExpChartDerivTheta t θ₀ φ₀) θ₀ := by
  simp_rw [normalExpChart_eq, normalExpChartDerivTheta]
  have hsa : HasDerivAt (fun θ : ℝ ↦ -(Real.sin φ₀ * Real.sinh θ / normalParamM θ))
      (-(Real.sin φ₀ * (Real.cosh θ₀ / normalParamM θ₀ ^ 3))) θ₀ :=
    (((hasDerivAt_sinh_div_normalParamM θ₀).const_mul (Real.sin φ₀)).neg.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun θ ↦ by simp only [Pi.neg_apply]; ring))
  have hsc : HasDerivAt (fun θ : ℝ ↦ Real.cos φ₀ * Real.sinh θ / normalParamM θ)
      (Real.cos φ₀ * (Real.cosh θ₀ / normalParamM θ₀ ^ 3)) θ₀ :=
    ((hasDerivAt_sinh_div_normalParamM θ₀).const_mul (Real.cos φ₀)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun θ ↦ by ring)
  have hth : Real.tanh (2 * θ₀) = 2 * Real.sinh θ₀ * Real.cosh θ₀ / normalParamM θ₀ ^ 2 := by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul, normalParamM_sq]
  have hm2 : normalParamM θ₀ ^ 2 = Real.cosh θ₀ ^ 2 + Real.sinh θ₀ ^ 2 := by
    rw [normalParamM_sq, Real.cosh_two_mul]
  refine hasDerivAt_vec3 ?_ ?_ ?_
  · refine (((hsa.mul (hasDerivAt_cos_cosh_mul t θ₀)).mul (hasDerivAt_sin_half_paramM t θ₀)).add
      ((hsc.mul (hasDerivAt_sin_cosh_mul t θ₀)).mul
        (hasDerivAt_sin_half_paramM t θ₀))).congr_deriv ?_
    simp only [Pi.mul_apply, extremalAlpha1_def, extremalAlpha2_def, extremalAlpha3_def,
      extremalAlpha4_def, neg_mul, Real.cos_neg, Real.sin_neg, hth]
    field_simp [normalParamM_ne_zero θ₀]; ring
  · refine (((hsa.mul (hasDerivAt_sin_cosh_mul t θ₀)).mul (hasDerivAt_sin_half_paramM t θ₀)).sub
      ((hsc.mul (hasDerivAt_cos_cosh_mul t θ₀)).mul
        (hasDerivAt_sin_half_paramM t θ₀))).congr_deriv ?_
    simp only [Pi.mul_apply, extremalAlpha1_def, extremalAlpha2_def, extremalAlpha3_def,
      extremalAlpha4_def, neg_mul, Real.cos_neg, Real.sin_neg, hth]
    field_simp [normalParamM_ne_zero θ₀]; ring
  · refine (((hasDerivAt_sin_cosh_mul t θ₀).neg.mul (hasDerivAt_cos_half_paramM t θ₀)).add
      (((hasDerivAt_cosh_div_normalParamM θ₀).mul (hasDerivAt_cos_cosh_mul t θ₀)).mul
        (hasDerivAt_sin_half_paramM t θ₀))).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.mul_apply, extremalAlpha1_def, extremalAlpha3_def, neg_mul,
      Real.cos_neg]
    generalize Real.cos (Real.cosh θ₀ * t) = c₁; generalize Real.sin (Real.cosh θ₀ * t) = s₁
    generalize Real.cos (t / 2 * normalParamM θ₀) = c₂
    generalize Real.sin (t / 2 * normalParamM θ₀) = s₂
    field_simp [normalParamM_ne_zero θ₀]
    linear_combination -t * Real.sinh θ₀ * c₁ * c₂ * normalParamM θ₀ * hm2

/-- The $3 \times 3$ Jacobian matrix of `normalExpChart` at `![t, θ₀, φ₀]`. -/
def normalExpChartJacobian (t θ₀ φ₀ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3))
    (fderiv ℝ normalExpChart ![t, θ₀, φ₀]).toLinearMap

/-- Definitional unfolding of `normalExpChartJacobian`. -/
theorem normalExpChartJacobian_def (t θ₀ φ₀ : ℝ) :
    normalExpChartJacobian t θ₀ φ₀ =
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3))
        (fderiv ℝ normalExpChart ![t, θ₀, φ₀]).toLinearMap := by rw [normalExpChartJacobian]

/-- Entry `(i, j)` of `normalExpChartJacobian` equals the directional derivative along `e_j`. -/
theorem normalExpChartJacobian_apply (t θ₀ φ₀ : ℝ) (i j : Fin 3) :
    normalExpChartJacobian t θ₀ φ₀ i j =
      fderiv ℝ normalExpChart ![t, θ₀, φ₀] (Pi.single j 1) i := by
  rw [normalExpChartJacobian_def, LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
  rfl

/-- Determinant bridge between `fderiv ℝ normalExpChart` and `normalExpChartJacobian`. -/
theorem det_fderiv_normalExpChart_eq_det_jacobian (t θ₀ φ₀ : ℝ) :
    LinearMap.det (fderiv ℝ normalExpChart ![t, θ₀, φ₀]).toLinearMap =
      (normalExpChartJacobian t θ₀ φ₀).det := by
  rw [normalExpChartJacobian_def, LinearMap.det_toMatrix]

private theorem fderiv_normalExpChart_line {γ : ℝ → Fin 3 → ℝ} {v : Fin 3 → ℝ} {s₀ : ℝ}
    (hγ : HasDerivAt γ v s₀) {w : Fin 3 → ℝ} (hw : HasDerivAt (fun s ↦ normalExpChart (γ s)) w s₀) :
    fderiv ℝ normalExpChart (γ s₀) v = w := by
  have hd : DifferentiableAt ℝ normalExpChart (γ s₀) :=
    contDiff_normalExpChart.differentiable (by simp) (γ s₀)
  have hcomp := HasFDerivAt.comp_hasDerivAt s₀ hd.hasFDerivAt hγ
  change HasDerivAt (fun s ↦ normalExpChart (γ s)) _ s₀ at hcomp; exact hcomp.unique hw

private theorem fderiv_normalExpChart_single_zero (t θ₀ φ₀ : ℝ) :
    fderiv ℝ normalExpChart ![t, θ₀, φ₀] (Pi.single 0 1) = normalExpChartDerivT t θ₀ φ₀ := by
  have heq : (![1, 0, 0] : Fin 3 → ℝ) = Pi.single 0 1 := by ext k; fin_cases k <;> rfl
  exact fderiv_normalExpChart_line (γ := fun s ↦ ![s, θ₀, φ₀])
    (heq ▸ hasDerivAt_vec3 (hasDerivAt_id' t) (hasDerivAt_const t θ₀) (hasDerivAt_const t φ₀))
    (hasDerivAt_normalExpChart_t t θ₀ φ₀)

private theorem fderiv_normalExpChart_single_one (t θ₀ φ₀ : ℝ) :
    fderiv ℝ normalExpChart ![t, θ₀, φ₀] (Pi.single 1 1) = normalExpChartDerivTheta t θ₀ φ₀ := by
  have heq : (![0, 1, 0] : Fin 3 → ℝ) = Pi.single 1 1 := by ext k; fin_cases k <;> rfl
  exact fderiv_normalExpChart_line (γ := fun s ↦ ![t, s, φ₀])
    (heq ▸ hasDerivAt_vec3 (hasDerivAt_const θ₀ t) (hasDerivAt_id' θ₀) (hasDerivAt_const θ₀ φ₀))
    (hasDerivAt_normalExpChart_theta t θ₀ φ₀)

private theorem fderiv_normalExpChart_single_two (t θ₀ φ₀ : ℝ) :
    fderiv ℝ normalExpChart ![t, θ₀, φ₀] (Pi.single 2 1) = normalExpChartDerivPhi t θ₀ φ₀ := by
  have heq : (![0, 0, 1] : Fin 3 → ℝ) = Pi.single 2 1 := by ext k; fin_cases k <;> rfl
  exact fderiv_normalExpChart_line (γ := fun s ↦ ![t, θ₀, s])
    (heq ▸ hasDerivAt_vec3 (hasDerivAt_const φ₀ t) (hasDerivAt_const φ₀ θ₀) (hasDerivAt_id' φ₀))
    (hasDerivAt_normalExpChart_phi t θ₀ φ₀)

/-- Vanishing of the bottom-right entry $\partial_{\varphi_0} y_2 = 0$. -/
@[simp] theorem normalExpChartJacobian_two_two (t θ₀ φ₀ : ℝ) :
    normalExpChartJacobian t θ₀ φ₀ 2 2 = 0 := by
  rw [normalExpChartJacobian_apply, fderiv_normalExpChart_single_two, normalExpChartDerivPhi]; rfl

/-! ### 3. Factored Jacobian Determinant in the Hemisphere Chart -/

private theorem normalExpChartJacobian_minor_theta_phi (t θ₀ φ₀ : ℝ) :
    let J := normalExpChartJacobian t θ₀ φ₀
    J 0 1 * J 1 2 - J 1 1 * J 0 2 =
      -(Real.cosh θ₀ * Real.sinh θ₀ * Real.sin (t / 2 * normalParamM θ₀) /
          normalParamM θ₀ ^ 4) * conjugateFactorF θ₀ t := by
  dsimp only; simp only [normalExpChartJacobian_apply, fderiv_normalExpChart_single_one,
    fderiv_normalExpChart_single_two, normalExpChartDerivTheta, normalExpChartDerivPhi,
    Matrix.cons_val_zero, Matrix.cons_val_one, conjugateFactorF_def, extremalAlpha1_def,
    extremalAlpha2_def, extremalAlpha3_def, extremalAlpha4_def, neg_mul, Real.cos_neg, Real.sin_neg]
  rw [show Real.tanh (2 * θ₀) = 2 * Real.sinh θ₀ * Real.cosh θ₀ / normalParamM θ₀ ^ 2 by
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_two_mul, normalParamM_sq]]
  have hscφ := Real.sin_sq_add_cos_sq φ₀; have hsc1 := Real.cos_sq_add_sin_sq (Real.cosh θ₀ * t)
  set m := normalParamM θ₀
  generalize Real.sin φ₀ = sp at hscφ ⊢; generalize Real.cos φ₀ = cp at hscφ ⊢
  generalize Real.cos (Real.cosh θ₀ * t) = c₁ at hsc1 ⊢
  generalize Real.sin (Real.cosh θ₀ * t) = s₁ at hsc1 ⊢
  generalize Real.cos (t / 2 * m) = c₂; generalize Real.sin (t / 2 * m) = s₂
  field_simp [show m ≠ 0 from normalParamM_ne_zero θ₀]
  linear_combination -Real.cosh θ₀ * Real.sinh θ₀ * s₂ *
    (m * Real.sinh θ₀ ^ 2 * t * c₂ + s₂) * ((sp ^ 2 + cp ^ 2) * hsc1 + hscφ)

private theorem normalExpChartJacobian_minor_t_phi (t θ₀ φ₀ : ℝ) :
    let J := normalExpChartJacobian t θ₀ φ₀
    J 0 0 * J 1 2 - J 1 0 * J 0 2 =
      -(Real.sinh θ₀ ^ 2 * Real.cos (t / 2 * normalParamM θ₀) *
          Real.sin (t / 2 * normalParamM θ₀)) / (2 * normalParamM θ₀) := by
  dsimp only; simp only [normalExpChartJacobian_apply, fderiv_normalExpChart_single_zero,
    fderiv_normalExpChart_single_two, normalExpChartDerivT, normalExpChartDerivPhi,
    Matrix.cons_val_zero, Matrix.cons_val_one, extremalAlpha1_def, extremalAlpha2_def,
    extremalAlpha3_def, extremalAlpha4_def, neg_mul, Real.cos_neg, Real.sin_neg]
  have hscφ := Real.sin_sq_add_cos_sq φ₀; have hsc1 := Real.cos_sq_add_sin_sq (Real.cosh θ₀ * t)
  set m := normalParamM θ₀
  generalize Real.sin φ₀ = sp at hscφ ⊢; generalize Real.cos φ₀ = cp at hscφ ⊢
  generalize Real.cos (Real.cosh θ₀ * t) = c₁ at hsc1 ⊢
  generalize Real.sin (Real.cosh θ₀ * t) = s₁ at hsc1 ⊢
  generalize Real.cos (t / 2 * m) = c₂; generalize Real.sin (t / 2 * m) = s₂
  field_simp [show m ≠ 0 from normalParamM_ne_zero θ₀]
  linear_combination -Real.sinh θ₀ ^ 2 * c₂ * s₂ * m * ((sp ^ 2 + cp ^ 2) * hsc1 + hscφ)

/-- Factored determinant of `normalExpChartJacobian` in the $(y_1, x_2, y_2)$ hemisphere chart. -/
theorem det_normalExpChartJacobian (t θ₀ φ₀ : ℝ) :
    (normalExpChartJacobian t θ₀ φ₀).det =
      Real.sin (t / 2 * normalParamM θ₀) *
        (Real.sinh θ₀ / (2 * Real.cosh (2 * θ₀) ^ 2 * normalParamM θ₀)) *
        conjugateFactorF θ₀ t * conjugateFactorG θ₀ t := by
  let J := normalExpChartJacobian t θ₀ φ₀
  have hexp : J.det =
      J 2 0 * (J 0 1 * J 1 2 - J 1 1 * J 0 2) - J 2 1 * (J 0 0 * J 1 2 - J 1 0 * J 0 2) := by
    rw [Matrix.det_fin_three]; have h22 : J 2 2 = 0 := normalExpChartJacobian_two_two t θ₀ φ₀
    rw [h22]; ring
  change J.det = _
  rw [hexp, normalExpChartJacobian_minor_theta_phi, normalExpChartJacobian_minor_t_phi]
  have h20 : J 2 0 =
      -(Real.cosh θ₀ / 2) * Real.cos (t * Real.cosh θ₀) * Real.cos (t / 2 * normalParamM θ₀) -
        (1 / (2 * normalParamM θ₀)) * Real.sin (t * Real.cosh θ₀) *
          Real.sin (t / 2 * normalParamM θ₀) := by
    change normalExpChartJacobian t θ₀ φ₀ 2 0 = _
    rw [normalExpChartJacobian_apply, fderiv_normalExpChart_single_zero, normalExpChartDerivT]
    simp only [Matrix.cons_val, extremalAlpha1_def, extremalAlpha2_def, neg_mul, Real.cos_neg,
      Real.sin_neg, show Real.cosh θ₀ * t = t * Real.cosh θ₀ by ring]
    have hm2 : normalParamM θ₀ ^ 2 = 2 * Real.cosh θ₀ ^ 2 - 1 := by
      rw [normalParamM_sq, Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq θ₀]
    set m := normalParamM θ₀
    generalize Real.cos (t * Real.cosh θ₀) = c₁; generalize Real.sin (t * Real.cosh θ₀) = s₁
    generalize Real.cos (t / 2 * m) = c₂; generalize Real.sin (t / 2 * m) = s₂
    field_simp [show m ≠ 0 from normalParamM_ne_zero θ₀]; linear_combination s₁ * s₂ * hm2
  have h21 : J 2 1 =
      -t * (Real.sinh θ₀ ^ 3 / normalParamM θ₀ ^ 2) * Real.cos (t * Real.cosh θ₀) *
          Real.cos (t / 2 * normalParamM θ₀) -
        Real.sinh θ₀ / normalParamM θ₀ ^ 3 * Real.cos (t * Real.cosh θ₀) *
          Real.sin (t / 2 * normalParamM θ₀) := by
    change normalExpChartJacobian t θ₀ φ₀ 2 1 = _
    rw [normalExpChartJacobian_apply, fderiv_normalExpChart_single_one, normalExpChartDerivTheta]
    simp only [Matrix.cons_val, extremalAlpha1_def, extremalAlpha3_def, neg_mul, Real.cos_neg,
      show Real.cosh θ₀ * t = t * Real.cosh θ₀ by ring]; ring
  rw [h20, h21, ← normalParamM_sq θ₀, conjugateFactorF_def, conjugateFactorG_def]
  have hcsh := Real.cosh_sq_sub_sinh_sq θ₀; set m := normalParamM θ₀
  generalize Real.cos (t * Real.cosh θ₀) = c₁; generalize Real.sin (t * Real.cosh θ₀) = s₁
  generalize Real.cos (t / 2 * m) = c₂; generalize Real.sin (t / 2 * m) = s₂
  field_simp [show m ≠ 0 from normalParamM_ne_zero θ₀]
  linear_combination s₂ * Real.sinh θ₀ * (m * Real.sinh θ₀ ^ 2 * t * c₂ + s₂) * m * c₁ * c₂ * hcsh

/-! ### 4. Intrinsic Pauli-Frame Jacobian, Conjugate Times, and Periodic Series -/

/-- Intrinsic conjugate-time predicate on `SU2`: `t` is conjugate along `(θ₀, φ₀)` iff the manifold
differential of `normalExpSU2` at `![t, θ₀, φ₀]` fails to be bijective. -/
def IsConjugateTime (θ₀ φ₀ t : ℝ) : Prop :=
  ¬ Function.Bijective (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) normalExpSU2 ![t, θ₀, φ₀])

/-- Definitional unfolding of `IsConjugateTime`. -/
theorem isConjugateTime_def (θ₀ φ₀ t : ℝ) :
    IsConjugateTime θ₀ φ₀ t ↔
      ¬ Function.Bijective (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) normalExpSU2 ![t, θ₀, φ₀]) :=
  Iff.rfl

/-- `IsConjugateTime θ₀ φ₀ t` holds iff `normalExpSU2` fails to be a local smooth diffeomorphism at
`![t, θ₀, φ₀]`. -/
theorem isConjugateTime_iff_not_isLocalDiffeomorphAt (θ₀ φ₀ t : ℝ) :
    IsConjugateTime θ₀ φ₀ t ↔
      ¬ IsLocalDiffeomorphAt 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) ∞ normalExpSU2 ![t, θ₀, φ₀] := by
  rw [isConjugateTime_def, not_iff_not]
  refine ⟨fun hbij ↦ TauCeti.isLocalDiffeomorphAt_of_injective_mfderiv
    contMDiff_normalExpSU2.contMDiffOn isOpen_univ (mem_univ _)
    BoundarylessManifold.isInteriorPoint (by simp) hbij.injective rfl, fun hloc ↦ ?_⟩
  rw [← hloc.mfderivToContinuousLinearEquiv_coe (by simp)]
  exact (hloc.mfderivToContinuousLinearEquiv (by simp)).bijective

/-- Linear endomorphism of $\mathbb{R}^3$ representing the differential of `normalExpSU2` at
`![t, θ₀, φ₀]` in the left-invariant Pauli frame `pauliCoordAt`. -/
def normalExpPauliLinear (t θ₀ φ₀ : ℝ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  (pauliCoordAt (normalExpSU2 ![t, θ₀, φ₀])).toLinearMap.comp
    ((mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) normalExpSU2 ![t, θ₀, φ₀]).toLinearMap.comp
      (NormedSpace.fromTangentSpace (![t, θ₀, φ₀] : Fin 3 → ℝ)).symm.toLinearMap)

/-- Definitional unfolding of `normalExpPauliLinear`. -/
theorem normalExpPauliLinear_def (t θ₀ φ₀ : ℝ) :
    normalExpPauliLinear t θ₀ φ₀ =
      (pauliCoordAt (normalExpSU2 ![t, θ₀, φ₀])).toLinearMap.comp
        ((mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) normalExpSU2 ![t, θ₀, φ₀]).toLinearMap.comp
          (NormedSpace.fromTangentSpace (![t, θ₀, φ₀] : Fin 3 → ℝ)).symm.toLinearMap) := by
  rw [normalExpPauliLinear]

private def pauliCoordLinearEquiv (q : SU2) :
    TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q ≃ₗ[ℝ] (Fin 3 → ℝ) :=
  ⟨(pauliCoordAt q).toLinearMap, fun x ↦ pauliVectorField x q,
    pauliVectorField_pauliCoordAt q, pauliCoordAt_pauliVectorField q⟩

private def chartPauliLinear (q : SU2) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  ((NormedSpace.fromTangentSpace (su2RealChartCoord q)).toLinearMap.comp
    (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) su2RealChartCoord q).toLinearMap).comp
    (pauliCoordLinearEquiv q).symm.toLinearMap

private theorem bijective_iff_det_ne_zero (f : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ)) :
    Function.Bijective f ↔ LinearMap.det f ≠ 0 := by
  let e := LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ (Fin 3))
  rw [← Module.End.isUnit_iff, ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3)),
    ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  exact (MulEquiv.isUnit_map e.toMulEquiv).symm

private theorem mfderiv_su2RealChartCoord_pauliVectorField (q : SU2) (u : Fin 3 → ℝ) :
    NormedSpace.fromTangentSpace (su2RealChartCoord q)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) su2RealChartCoord q (pauliVectorField u q)) =
      ![(-u 2 * (q.1 0 0).re - u 0 * (q.1 0 1).re + u 1 * (q.1 0 1).im) / 2,
        (-u 1 * (q.1 0 0).re + u 0 * (q.1 0 0).im - u 2 * (q.1 0 1).im) / 2,
        (-u 0 * (q.1 0 0).re - u 1 * (q.1 0 0).im + u 2 * (q.1 0 1).re) / 2] := by
  let ι : SU2 → (Fin 2 → Fin 2 → ℂ) := fun g i j ↦ g.1 i j
  let πChart : (Fin 2 → Fin 2 → ℂ) →L[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun B ↦ ![(B 0 0).im, (B 0 1).re, (B 0 1).im]
      map_add' := fun A B ↦ by ext k; fin_cases k <;> simp
      map_smul' := fun c A ↦ by ext k; fin_cases k <;> simp
      cont := continuous_pi fun k ↦ by
        fin_cases k <;>
          [exact Complex.continuous_im.comp ((continuous_apply 0).comp (continuous_apply 0));
           exact Complex.continuous_re.comp ((continuous_apply 1).comp (continuous_apply 0));
           exact Complex.continuous_im.comp ((continuous_apply 1).comp (continuous_apply 0))] }
  have hcomp : su2RealChartCoord = πChart ∘ ι := funext su2RealChartCoord_def
  have hmf := mfderiv_comp (I := 𝓘(ℝ, Fin 3 → ℝ)) (I' := 𝓘(ℝ, Fin 2 → Fin 2 → ℂ))
    (I'' := 𝓘(ℝ, Fin 3 → ℝ)) q
    (((πChart.contDiff.contMDiff (n := ∞)).mdifferentiable (by simp)).mdifferentiableAt)
    ((isSmoothEmbedding_su2Entries.contMDiff.mdifferentiable (by simp)).mdifferentiableAt)
  have hv : mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) su2RealChartCoord q (pauliVectorField u q) =
      mfderiv 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) 𝓘(ℝ, Fin 3 → ℝ) πChart (ι q)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ι q (pauliVectorField u q)) := by
    rw [hcomp, hmf, ContinuousLinearMap.comp_apply]
  rw [hv, mfderiv_entries_pauliVectorField, mfderiv_eq_fderiv, πChart.fderiv]
  change πChart (fun i j : Fin 2 ↦ (q.1 * ((-Complex.I / 2) • pauli u)) i j) = _
  ext k; fin_cases k <;>
    simp [πChart, Matrix.mul_apply, Fin.sum_univ_two, pauli_apply,
      Complex.mul_re, Complex.mul_im] <;> ring

private theorem det_chartPauliLinear (q : SU2) :
    LinearMap.det (chartPauliLinear q) = (q.1 0 0).re / 8 := by
  rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3)), Matrix.det_fin_three]
  have hL (i j : Fin 3) :
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3)) (chartPauliLinear q) i j =
        NormedSpace.fromTangentSpace (su2RealChartCoord q)
          (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) su2RealChartCoord q
            (pauliVectorField (Pi.single j 1) q)) i := by
    rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]; rfl
  simp only [hL, mfderiv_su2RealChartCoord_pauliVectorField, Pi.single_apply, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  set x₁ := (q.1 0 0).re; set y₁ := (q.1 0 0).im; set x₂ := (q.1 0 1).re; set y₂ := (q.1 0 1).im
  have hnorm : x₁ ^ 2 + y₁ ^ 2 + x₂ ^ 2 + y₂ ^ 2 = 1 := by
    simpa [x₁, y₁, x₂, y₂, Complex.normSq_apply, pow_two, add_assoc] using
      (mem_specialUnitaryGroup_iff_entries.mp q.2).2.2
  norm_num; linear_combination (x₁ / 8) * hnorm

private theorem det_fderiv_normalExpChart_eq_mul_pauli (t θ₀ φ₀ : ℝ) :
    LinearMap.det (fderiv ℝ normalExpChart ![t, θ₀, φ₀]).toLinearMap =
      ((normalExpSU2 ![t, θ₀, φ₀]).1 0 0).re / 8 *
        LinearMap.det (normalExpPauliLinear t θ₀ φ₀) := by
  let p : Fin 3 → ℝ := ![t, θ₀, φ₀]; let q : SU2 := normalExpSU2 p
  have hcomp_mf := mfderiv_comp (I := 𝓘(ℝ, Fin 3 → ℝ)) (I' := 𝓘(ℝ, Fin 3 → ℝ))
    (I'' := 𝓘(ℝ, Fin 3 → ℝ)) p
    ((contMDiff_su2RealChartCoord.mdifferentiable (by simp)).mdifferentiableAt (x := q))
    ((contMDiff_normalExpSU2.mdifferentiable (by simp)).mdifferentiableAt (x := p))
  rw [mfderiv_eq_fderiv] at hcomp_mf
  have hfn : su2RealChartCoord ∘ normalExpSU2 = normalExpChart :=
    funext fun x ↦ (normalExpChart_def x).symm
  have hlin : (fderiv ℝ normalExpChart p).toLinearMap =
      (chartPauliLinear q).comp (normalExpPauliLinear t θ₀ φ₀) := by
    rw [← hfn]; apply LinearMap.ext; intro v
    have h1 := congrArg
      (fun M : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p →L[ℝ]
          TangentSpace 𝓘(ℝ, Fin 3 → ℝ) ((su2RealChartCoord ∘ normalExpSU2) p) ↦
        NormedSpace.fromTangentSpace ((su2RealChartCoord ∘ normalExpSU2) p)
          (M ((NormedSpace.fromTangentSpace p).symm v))) hcomp_mf
    simp only [Function.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.coe_coe] at h1
    change (fderiv ℝ (su2RealChartCoord ∘ normalExpSU2) p) v =
      NormedSpace.fromTangentSpace (su2RealChartCoord q)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) su2RealChartCoord q
          (pauliVectorField (pauliCoordAt q
            (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) normalExpSU2 p
              ((NormedSpace.fromTangentSpace p).symm v))) q))
    rw [pauliVectorField_pauliCoordAt, h1]
  rw [hlin, LinearMap.det_comp, det_chartPauliLinear]

private theorem pauliCoordAt_eq_of_entries (q : SU2) (v : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) q) :
    pauliCoordAt q v =
      let A := star q.1 * Matrix.of (NormedSpace.fromTangentSpace (𝕜 := ℝ)
        (fun i j : Fin 2 ↦ q.1 i j)
        (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) (fun g : SU2 ↦ (g.1 · ·)) q v))
      ![-2 * (A 0 1).im, -2 * (A 0 1).re, -2 * (A 0 0).im] := by
  dsimp only; set u := pauliCoordAt q v
  rw [(pauliVectorField_pauliCoordAt q v).symm, mfderiv_entries_pauliVectorField]
  have hD : Matrix.of (NormedSpace.fromTangentSpace (𝕜 := ℝ) (fun i j : Fin 2 ↦ q.1 i j)
      (fun i j : Fin 2 ↦ (q.1 * ((-Complex.I / 2) • pauli u)) i j)) =
      q.1 * ((-Complex.I / 2) • pauli u) := by ext i j; rfl
  rw [hD, ← Matrix.mul_assoc, q.2.1.1, Matrix.one_mul]
  ext k; fin_cases k <;> simp [pauli_apply, Complex.mul_re, Complex.mul_im] <;> ring

private theorem continuous_det_normalExpPauliLinear (θ₀ φ₀ : ℝ) :
    Continuous (fun t : ℝ ↦ LinearMap.det (normalExpPauliLinear t θ₀ φ₀)) := by
  let ι : SU2 → (Fin 2 → Fin 2 → ℂ) := fun g i j ↦ g.1 i j
  have hfderiv_cont : Continuous (fderiv ℝ (ι ∘ normalExpSU2)) :=
    (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦
      contDiff_normalExpSU2_entry i j).continuous_fderiv (by simp)
  have hp_cont : Continuous (fun t : ℝ ↦ (![t, θ₀, φ₀] : Fin 3 → ℝ)) :=
    continuous_pi fun k ↦ by
      fin_cases k <;> [exact continuous_id; exact continuous_const; exact continuous_const]
  have hcol_cont (j : Fin 3) :
      Continuous (fun t : ℝ ↦ normalExpPauliLinear t θ₀ φ₀ (Pi.single j 1)) := by
    let A (t : ℝ) := star (normalExpSU2 ![t, θ₀, φ₀]).1 *
      Matrix.of (fderiv ℝ (ι ∘ normalExpSU2) ![t, θ₀, φ₀] (Pi.single j 1))
    have hformula (t : ℝ) : normalExpPauliLinear t θ₀ φ₀ (Pi.single j 1) =
        ![-2 * (A t 0 1).im, -2 * (A t 0 1).re, -2 * (A t 0 0).im] := by
      let p : Fin 3 → ℝ := ![t, θ₀, φ₀]
      have hmf := mfderiv_comp (I := 𝓘(ℝ, Fin 3 → ℝ)) (I' := 𝓘(ℝ, Fin 3 → ℝ))
        (I'' := 𝓘(ℝ, Fin 2 → Fin 2 → ℂ)) p
        ((isSmoothEmbedding_su2Entries.contMDiff.mdifferentiable (by simp)).mdifferentiableAt)
        ((contMDiff_normalExpSU2.mdifferentiable (by simp)).mdifferentiableAt)
      rw [mfderiv_eq_fderiv] at hmf
      have hv := congrArg
        (fun M : TangentSpace 𝓘(ℝ, Fin 3 → ℝ) p →L[ℝ]
            TangentSpace 𝓘(ℝ, Fin 2 → Fin 2 → ℂ) ((ι ∘ normalExpSU2) p) ↦
          NormedSpace.fromTangentSpace (𝕜 := ℝ) ((ι ∘ normalExpSU2) p)
            (M ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).symm (Pi.single j 1)))) hmf
      dsimp only [ι, Function.comp_apply] at hv
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.coe_coe] at hv
      change pauliCoordAt (normalExpSU2 p) (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) normalExpSU2 p
        ((NormedSpace.fromTangentSpace p).symm (Pi.single j 1))) = _
      rw [pauliCoordAt_eq_of_entries]; dsimp only [A]; rw [← hv]
    simp_rw [hformula]
    have hD_cont (a b : Fin 2) :
        Continuous (fun t : ℝ ↦ fderiv ℝ (ι ∘ normalExpSU2) ![t, θ₀, φ₀] (Pi.single j 1) a b) :=
      ((continuous_apply b).comp ((continuous_apply a).comp
        ((ContinuousLinearMap.apply ℝ (Fin 2 → Fin 2 → ℂ)
          (Pi.single j (1 : ℝ))).continuous.comp (hfderiv_cont.comp hp_cont)))).congr fun _ ↦ rfl
    have hQ_cont (a b : Fin 2) :
        Continuous (fun t : ℝ ↦ (star (normalExpSU2 ![t, θ₀, φ₀]).1) a b) :=
      (continuous_star.comp ((contDiff_normalExpSU2_entry b a).continuous.comp hp_cont)).congr
        fun _ ↦ (Matrix.star_apply _ _ _).symm
    have hA_cont (a b : Fin 2) : Continuous (fun t : ℝ ↦ A t a b) := by
      dsimp only [A]; simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two]
      exact ((hQ_cont a 0).mul (hD_cont 0 b)).add ((hQ_cont a 1).mul (hD_cont 1 b))
    refine continuous_pi fun k ↦ ?_
    fin_cases k <;>
      [exact continuous_const.mul (Complex.continuous_im.comp (hA_cont 0 1));
       exact continuous_const.mul (Complex.continuous_re.comp (hA_cont 0 1));
       exact continuous_const.mul (Complex.continuous_im.comp (hA_cont 0 0))]
  have hdet_eq (t : ℝ) : LinearMap.det (normalExpPauliLinear t θ₀ φ₀) =
      (LinearMap.toMatrix (Pi.basisFun ℝ (Fin 3)) (Pi.basisFun ℝ (Fin 3))
        (normalExpPauliLinear t θ₀ φ₀)).det :=
    (LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 3)) (normalExpPauliLinear t θ₀ φ₀)).symm
  simp_rw [hdet_eq, Matrix.det_fin_three, LinearMap.toMatrix_apply, Pi.basisFun_apply,
    Pi.basisFun_repr]
  have hent (i j : Fin 3) :
      Continuous (fun t : ℝ ↦ normalExpPauliLinear t θ₀ φ₀ (Pi.single j 1) i) :=
    (continuous_apply i).comp (hcol_cont j)
  fun_prop

private theorem dense_conjugateFactorG_ne_zero (θ₀ : ℝ) :
    Dense {t : ℝ | conjugateFactorG θ₀ t ≠ 0} := by
  rw [Metric.dense_iff]; intro t₀ ε hε; by_contra hnot
  have hg_ball (t : ℝ) (ht : t ∈ Metric.ball t₀ ε) : conjugateFactorG θ₀ t = 0 := by
    by_contra hne; exact hnot ⟨t, ht, hne⟩
  let c := Real.cosh θ₀; let m := normalParamM θ₀; let u := c - m / 2; let v := c + m / 2
  have hc_pos : 0 < c := Real.cosh_pos θ₀; have hm_pos : 0 < m := normalParamM_pos θ₀
  have hu_pos : 0 < u := by
    have hm2 : m ^ 2 = 2 * c ^ 2 - 1 := by
      dsimp [m, c]; rw [normalParamM_sq, Real.cosh_two_mul]; linarith [Real.cosh_sq_sub_sinh_sq θ₀]
    dsimp [u]; linarith [show m < 2 * c by nlinarith]
  have hvu_pos : 0 < v ^ 2 - u ^ 2 := by
    rw [show v ^ 2 - u ^ 2 = 2 * c * m by dsimp [u, v]; ring]; positivity
  have hg_sum (t : ℝ) : conjugateFactorG θ₀ t =
      (m + c) / 2 * Real.cos (u * t) + (m - c) / 2 * Real.cos (v * t) := by
    rw [conjugateFactorG_def, show u * t = t * c - (t / 2 * m) by dsimp [u, c, m]; ring,
      show v * t = t * c + (t / 2 * m) by dsimp [v, c, m]; ring, Real.cos_sub, Real.cos_add]
    dsimp [c, m]; ring
  let g₁ (t : ℝ) := -((m + c) / 2 * u) * Real.sin (u * t) - ((m - c) / 2 * v) * Real.sin (v * t)
  let g₂ (t : ℝ) :=
    -((m + c) / 2 * u ^ 2) * Real.cos (u * t) - ((m - c) / 2 * v ^ 2) * Real.cos (v * t)
  let g₃ (t : ℝ) :=
    ((m + c) / 2 * u ^ 3) * Real.sin (u * t) + ((m - c) / 2 * v ^ 3) * Real.sin (v * t)
  have hd0 (t : ℝ) : HasDerivAt (conjugateFactorG θ₀) (g₁ t) t :=
    ((((hasDerivAt_cos_linear u t).const_mul ((m + c) / 2)).add
      ((hasDerivAt_cos_linear v t).const_mul ((m - c) / 2))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp [hg_sum s])).congr_deriv (by dsimp [g₁]; ring)
  have hd1 (t : ℝ) : HasDerivAt g₁ (g₂ t) t :=
    (((hasDerivAt_sin_linear u t).const_mul (-((m + c) / 2 * u))).sub
      ((hasDerivAt_sin_linear v t).const_mul ((m - c) / 2 * v))).congr_deriv (by dsimp [g₂]; ring)
  have hd2 : HasDerivAt g₂ (g₃ t₀) t₀ :=
    (((hasDerivAt_cos_linear u t₀).const_mul (-((m + c) / 2 * u ^ 2))).sub
      ((hasDerivAt_cos_linear v t₀).const_mul ((m - c) / 2 * v ^ 2))).congr_deriv
      (by dsimp [g₃]; ring)
  have hzero {f f' : ℝ → ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
      (hf : ∀ t ∈ Metric.ball t₀ ε, f t = 0) (t : ℝ) (ht : t ∈ Metric.ball t₀ ε) : f' t = 0 :=
    (hd t).unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds ht) hf))
  have hg1_ball := hzero hd0 hg_ball; have hg2_ball := hzero hd1 hg1_ball
  have ht0 : t₀ ∈ Metric.ball t₀ ε := Metric.mem_ball_self hε
  have hg3_zero : g₃ t₀ = 0 := hd2.unique ((hasDerivAt_const t₀ (0 : ℝ)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds ht0) hg2_ball))
  have hcos_rel : (v ^ 2 - u ^ 2) * ((m + c) / 2) * Real.cos (u * t₀) = 0 := by
    calc (v ^ 2 - u ^ 2) * ((m + c) / 2) * Real.cos (u * t₀)
        = v ^ 2 * conjugateFactorG θ₀ t₀ + g₂ t₀ := by rw [hg_sum t₀]; dsimp [g₂]; ring
      _ = 0 := by rw [hg_ball t₀ ht0, hg2_ball t₀ ht0]; ring
  have hsin_rel : -u * (v ^ 2 - u ^ 2) * ((m + c) / 2) * Real.sin (u * t₀) = 0 := by
    calc -u * (v ^ 2 - u ^ 2) * ((m + c) / 2) * Real.sin (u * t₀)
        = v ^ 2 * g₁ t₀ + g₃ t₀ := by dsimp [g₁, g₃]; ring
      _ = 0 := by rw [hg1_ball t₀ ht0, hg3_zero]; ring
  have hmc_ne : (m + c) / 2 ≠ 0 := by positivity
  have hcos0 := (mul_eq_zero.mp hcos_rel).resolve_left (mul_ne_zero hvu_pos.ne' hmc_ne)
  have hsin0 := (mul_eq_zero.mp hsin_rel).resolve_left
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hu_pos.ne') hvu_pos.ne') hmc_ne)
  have h1 := Real.cos_sq_add_sin_sq (u * t₀); rw [hcos0, hsin0] at h1; norm_num at h1

/-- Exact determinant of the intrinsic Pauli-frame differential `normalExpPauliLinear t θ₀ φ₀`,
free of the chart-equator factor `conjugateFactorG`. -/
theorem det_normalExpPauliLinear (t θ₀ φ₀ : ℝ) :
    LinearMap.det (normalExpPauliLinear t θ₀ φ₀) =
      4 * Real.sin (t / 2 * normalParamM θ₀) *
        (Real.sinh θ₀ / Real.cosh (2 * θ₀) ^ 2) * conjugateFactorF θ₀ t := by
  let lhs (s : ℝ) := LinearMap.det (normalExpPauliLinear s θ₀ φ₀)
  let rhs (s : ℝ) := 4 * Real.sin (s / 2 * normalParamM θ₀) *
    (Real.sinh θ₀ / Real.cosh (2 * θ₀) ^ 2) * conjugateFactorF θ₀ s
  have hcont_rhs : Continuous rhs := by dsimp [rhs]; simp_rw [conjugateFactorF_def]; fun_prop
  have heq_dense : Set.EqOn lhs rhs {s : ℝ | conjugateFactorG θ₀ s ≠ 0} := fun s hs ↦ by
    have hx1_ne : ((normalExpSU2 ![s, θ₀, φ₀]).1 0 0).re ≠ 0 := fun hz ↦
      hs (by rw [conjugateFactorG_eq_mul_x1 θ₀ φ₀ s, hz, mul_zero])
    have hchart := (det_fderiv_normalExpChart_eq_mul_pauli s θ₀ φ₀).symm.trans
      ((det_fderiv_normalExpChart_eq_det_jacobian s θ₀ φ₀).trans
        (det_normalExpChartJacobian s θ₀ φ₀))
    rw [conjugateFactorG_eq_mul_x1 θ₀ φ₀ s] at hchart
    dsimp [lhs, rhs]; apply mul_left_cancel₀ hx1_ne
    field_simp [normalParamM_ne_zero θ₀, (Real.cosh_pos (2 * θ₀)).ne'] at hchart ⊢; linarith
  exact congrFun (Continuous.ext_on (dense_conjugateFactorG_ne_zero θ₀)
    (continuous_det_normalExpPauliLinear θ₀ φ₀) hcont_rhs heq_dense) t

private theorem isConjugateTime_iff_det_normalExpPauliLinear_eq_zero (θ₀ φ₀ t : ℝ) :
    IsConjugateTime θ₀ φ₀ t ↔ LinearMap.det (normalExpPauliLinear t θ₀ φ₀) = 0 := by
  rw [isConjugateTime_def]
  let p : Fin 3 → ℝ := ![t, θ₀, φ₀]; let q : SU2 := normalExpSU2 p
  have hfn : (normalExpPauliLinear t θ₀ φ₀ : (Fin 3 → ℝ) → (Fin 3 → ℝ)) =
      (pauliCoordLinearEquiv q) ∘ ((mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) normalExpSU2 p) ∘
        (NormedSpace.fromTangentSpace p).symm) := rfl
  have hbij_eq : Function.Bijective (normalExpPauliLinear t θ₀ φ₀) ↔
      Function.Bijective (mfderiv 𝓘(ℝ, Fin 3 → ℝ) 𝓘(ℝ, Fin 3 → ℝ) normalExpSU2 p) := by
    rw [hfn, (pauliCoordLinearEquiv q).bijective.of_comp_iff' _,
      Function.Bijective.of_comp_iff _ (NormedSpace.fromTangentSpace p).symm.bijective]
  rw [← hbij_eq, bijective_iff_det_ne_zero, not_not]

/-- At $\theta_0 = 0$, every $t \in \mathbb{R}$ satisfies `IsConjugateTime 0 φ₀ t`. -/
theorem isConjugateTime_zero_theta (φ₀ t : ℝ) : IsConjugateTime 0 φ₀ t := by
  rw [isConjugateTime_iff_det_normalExpPauliLinear_eq_zero, det_normalExpPauliLinear]; simp

/-- Intrinsic conjugate-time criterion for $\theta_0 \ne 0$: `IsConjugateTime θ₀ φ₀ t` holds iff
$\sin(\frac{t}{2}\sqrt{\cosh(2\theta_0)}) = 0$ or `conjugateFactorF θ₀ t = 0`. -/
theorem isConjugateTime_iff {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0) (φ₀ t : ℝ) :
    IsConjugateTime θ₀ φ₀ t ↔
      Real.sin (t / 2 * normalParamM θ₀) = 0 ∨ conjugateFactorF θ₀ t = 0 := by
  rw [isConjugateTime_iff_det_normalExpPauliLinear_eq_zero, det_normalExpPauliLinear]
  have hsinh_ne : Real.sinh θ₀ / Real.cosh (2 * θ₀) ^ 2 ≠ 0 :=
    div_ne_zero (Real.sinh_ne_zero.mpr hθ₀) (pow_ne_zero 2 (Real.cosh_pos _).ne')
  refine ⟨fun hz ↦ ?_, fun h ↦ ?_⟩
  · rcases mul_eq_zero.mp hz with h1 | hf
    · rcases mul_eq_zero.mp h1 with h2 | hbad
      · exact Or.inl ((mul_eq_zero.mp h2).resolve_left (by norm_num))
      · exact (hsinh_ne hbad).elim
    · exact Or.inr hf
  · rcases h with hs | hf <;> [rw [hs]; rw [hf]] <;> ring

/-- Periodic conjugate times $t_k = (2 k \pi) / \sqrt{\cosh(2\theta_0)}$. -/
def conjugateSeriesTime (θ₀ : ℝ) (k : ℕ) : ℝ := (2 * (k : ℝ) * Real.pi) / normalParamM θ₀

/-- Definitional unfolding of `conjugateSeriesTime`. -/
theorem conjugateSeriesTime_def (θ₀ : ℝ) (k : ℕ) :
    conjugateSeriesTime θ₀ k = (2 * (k : ℝ) * Real.pi) / normalParamM θ₀ := by
  rw [conjugateSeriesTime]

/-- Strict positivity of `conjugateSeriesTime θ₀ k` for $k \ge 1$. -/
theorem conjugateSeriesTime_pos (θ₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    0 < conjugateSeriesTime θ₀ k := by
  rw [conjugateSeriesTime_def]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  exact div_pos (mul_pos (mul_pos two_pos hk_pos) Real.pi_pos) (normalParamM_pos θ₀)

@[simp] theorem sin_half_mul_normalParamM_conjugateSeriesTime (θ₀ : ℝ) (k : ℕ) :
    Real.sin (conjugateSeriesTime θ₀ k / 2 * normalParamM θ₀) = 0 := by
  rw [conjugateSeriesTime_def, show (2 * (k : ℝ) * Real.pi) / normalParamM θ₀ / 2 *
    normalParamM θ₀ = (k : ℝ) * Real.pi by field_simp [normalParamM_ne_zero θ₀]]
  exact Real.sin_nat_mul_pi k

/-- Vanishing of `(normalExpChartJacobian (conjugateSeriesTime θ₀ k) θ₀ φ₀).det`. -/
theorem det_normalExpChartJacobian_conjugateSeriesTime (θ₀ φ₀ : ℝ) (k : ℕ) :
    (normalExpChartJacobian (conjugateSeriesTime θ₀ k) θ₀ φ₀).det = 0 := by
  rw [det_normalExpChartJacobian, sin_half_mul_normalParamM_conjugateSeriesTime, zero_mul,
    zero_mul, zero_mul]

/-- Every $t_k = (2 k \pi) / \sqrt{\cosh(2\theta_0)}$ is an intrinsic conjugate time on `SU2`. -/
theorem isConjugateTime_conjugateSeriesTime (θ₀ φ₀ : ℝ) (k : ℕ) :
    IsConjugateTime θ₀ φ₀ (conjugateSeriesTime θ₀ k) := by
  by_cases hθ₀ : θ₀ = 0
  · subst hθ₀; exact isConjugateTime_zero_theta φ₀ _
  · exact (isConjugateTime_iff hθ₀ φ₀ _).mpr
      (Or.inl (sin_half_mul_normalParamM_conjugateSeriesTime θ₀ k))

end Papers.arxiv_2607_11592

end
