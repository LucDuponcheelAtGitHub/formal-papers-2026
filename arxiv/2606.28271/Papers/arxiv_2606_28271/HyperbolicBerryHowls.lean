module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Inês Aniceto, Job Feldbrugge, Christopher
   J. Howls, "Which Saddles Contribute? The South-East Rule for Multidimensional Integrals",
   arXiv:2606.28271 (v2), https://arxiv.org/abs/2606.28271. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_28271.Defs
public import Papers.arxiv_2606_28271.UmbilicCatastrophes

import Papers.arxiv_2606_28271.RootLocalization
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Berry--Howls One-Dimensional Reduction for the Hyperbolic Umbilic ($D_4^+$)

This module formalizes the quartic critical-point elimination, Ferrari critical-point and Borel
reduction at $z = 1$, and Berry--Howls' exact 2D-to-1D Gaussian reduction and 2-to-1 critical-point
symmetry for the hyperbolic umbilic ($D_4^+$) diffraction integral in Section 6.3 of
`arXiv:2606.28271v2` under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2606.28271».isHolomorphicCriticalPoint_catastropheD4Plus_elim_iff`,
  `Papers.«arxiv-2606.28271».catastropheD4Plus_zOne_quad_eval`, and
  `Papers.«arxiv-2606.28271».hyperbolicPade_zOne_region1_critical_points_borel` through
  `Papers.«arxiv-2606.28271».hyperbolicPade_zOne_region4_critical_points_borel`: elimination of
  $v = -(3 u^2 + x)/z$ reducing $D_4^+$ critical points to the depressed quartic
  $27 u^4 + 18 x u^2 + z^3 u + (3 x^2 + z^2 y) = 0$, together with Ferrari factorization, exact
  Borel-value and Hessian-determinant reduction at $z = 1$, and per-region Padé saddle
  localization.
- `Papers.«arxiv-2606.28271».hyperbolic1DBerryHowlsPrefactor`,
  `Papers.«arxiv-2606.28271».hyperbolic1DBerryHowlsPhase`,
  `Papers.«arxiv-2606.28271».catastropheD4Plus_berryHowls_phase_eq`,
  `Papers.«arxiv-2606.28271».integral_cexp_hyperbolic_transverse_gaussian`,
  `Papers.«arxiv-2606.28271».integral_cexp_hyperbolic_2d_to_1d_fubini`, and
  `Papers.«arxiv-2606.28271».hyperbolic_berryHowls_1d_reduction_integrand`: completing-the-square,
  2D Lebesgue change of variables `(u, v) = (a + b, a - b)` with Jacobian `2` via Fubini, and
  transverse Gaussian evaluation recovering Berry--Howls' 1D representation.
- `Papers.«arxiv-2606.28271».hyperbolic1DBerryHowlsPhase_neg`,
  `Papers.«arxiv-2606.28271».singulant_hyperbolic1DBerryHowlsPhase_neg_self`,
  `Papers.«arxiv-2606.28271».hasDerivAt_hyperbolic1DBerryHowlsPhase`,
  `Papers.«arxiv-2606.28271».deriv_hyperbolic1DBerryHowlsPhase`,
  `Papers.«arxiv-2606.28271».deriv_hyperbolic1DBerryHowlsPhase_neg`,
  `Papers.«arxiv-2606.28271».hyperbolic1DBerryHowls_critical_iff_catastropheD4Plus`,
  `Papers.«arxiv-2606.28271».hyperbolic1DBerryHowls_ray_pi_div_twelve_re`, and
  `Papers.«arxiv-2606.28271».hyperbolic1DBerryHowls_ray_five_pi_div_twelve_re`: 2-to-1 critical
  symmetry, vanishing singulant between $\pm w$, and contour valley decay along $\pi / 12$ and
  $5 \pi / 12$.

## Source correspondence

- Section 6.3, Eqs. (60) and (61) (`main.tex` lines 1277--1310): hyperbolic umbilic critical
  elimination and Berry--Howls 1D integral representation and 2-to-1 critical symmetry.
-/

public section

namespace Papers.arxiv_2606_28271

open MeasureTheory WithLp

noncomputable section

/-- Critical-point elimination for $D_4^+$: when $z \neq 0$, $(u, v)$ is a holomorphic critical
point of $u^3 + v^3 + z u v + x u + y v$ iff $v = -(3 u^2 + x) / z$ and
$27 u^4 + 18 x u^2 + z^3 u + (3 x^2 + z^2 y) = 0$. -/
theorem isHolomorphicCriticalPoint_catastropheD4Plus_elim_iff (x y : ℂ) {z : ℂ} (hz : z ≠ 0)
    (p : EuclideanSpace ℂ (Fin 2)) :
    IsHolomorphicCriticalPoint (catastropheD4Plus x y z) p ↔
      p 1 = -(3 * (p 0) ^ 2 + x) / z ∧
        27 * (p 0) ^ 4 + 18 * x * (p 0) ^ 2 + z ^ 3 * p 0 + (3 * x ^ 2 + z ^ 2 * y) = 0 := by
  rw [isHolomorphicCriticalPoint_catastropheD4Plus_iff]
  have hid : 3 * (-(3 * (p 0) ^ 2 + x) / z) ^ 2 + y + z * p 0 =
      (27 * (p 0) ^ 4 + 18 * x * (p 0) ^ 2 + z ^ 3 * p 0 + (3 * x ^ 2 + z ^ 2 * y)) / z ^ 2 := by
    field_simp [hz]; ring
  refine ⟨fun ⟨h1, h2⟩ ↦ ?_, fun ⟨hv, hq⟩ ↦ ?_⟩
  · have hv : p 1 = -(3 * (p 0) ^ 2 + x) / z := by rw [eq_div_iff hz]; linear_combination h1
    rw [hv, hid, div_eq_zero_iff] at h2
    exact ⟨hv, h2.resolve_right (pow_ne_zero 2 hz)⟩
  · refine ⟨by have := (eq_div_iff hz).mp hv; linear_combination this, ?_⟩
    rw [hv, hid, hq, zero_div]

/-- Berry--Howls 1D reduction prefactor
$\sqrt{8 \pi k / 3} \exp(i k ((x + y) z / 6 + z^3 / 27) + i \pi / 4)$. -/
def hyperbolic1DBerryHowlsPrefactor (x y z : ℂ) (k : ℝ) : ℂ :=
  (8 * Real.pi * (k : ℂ) / 3) ^ (1 / 2 : ℂ) *
    Complex.exp (Complex.I * (k : ℂ) * ((1 / 6 : ℂ) * (x + y) * z + z ^ 3 / 27) +
      Complex.I * ((Real.pi / 4 : ℝ) : ℂ))

/-- Unapplied definitional form of `hyperbolic1DBerryHowlsPrefactor`. -/
theorem hyperbolic1DBerryHowlsPrefactor_def (x y z : ℂ) (k : ℝ) :
    hyperbolic1DBerryHowlsPrefactor x y z k =
      (8 * Real.pi * (k : ℂ) / 3) ^ (1 / 2 : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * ((1 / 6 : ℂ) * (x + y) * z + z ^ 3 / 27) +
          Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by rfl

/-- Pointwise evaluation of `hyperbolic1DBerryHowlsPrefactor`. -/
@[simp, grind =]
theorem hyperbolic1DBerryHowlsPrefactor_apply (x y z : ℂ) (k : ℝ) :
    hyperbolic1DBerryHowlsPrefactor x y z k =
      (8 * Real.pi * (k : ℂ) / 3) ^ (1 / 2 : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * ((1 / 6 : ℂ) * (x + y) * z + z ^ 3 / 27) +
          Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) := by rfl

/-- Berry--Howls 1D effective phase
$\phi_{\mathrm{BH}}(w) = 2 w^6 + 2 z w^4 + (z^2 / 2 + x + y) w^2 - (x - y)^2 / (24 w^2)$. -/
def hyperbolic1DBerryHowlsPhase (x y z w : ℂ) : ℂ :=
  2 * w ^ 6 + 2 * z * w ^ 4 + ((1 / 2 : ℂ) * z ^ 2 + x + y) * w ^ 2 -
    (x - y) ^ 2 / (24 * w ^ 2)

/-- Unapplied definitional form of `hyperbolic1DBerryHowlsPhase`. -/
theorem hyperbolic1DBerryHowlsPhase_def (x y z : ℂ) :
    hyperbolic1DBerryHowlsPhase x y z = fun w ↦
      2 * w ^ 6 + 2 * z * w ^ 4 + ((1 / 2 : ℂ) * z ^ 2 + x + y) * w ^ 2 -
        (x - y) ^ 2 / (24 * w ^ 2) := by rfl

/-- Pointwise evaluation of `hyperbolic1DBerryHowlsPhase`. -/
@[simp, grind =]
theorem hyperbolic1DBerryHowlsPhase_apply (x y z w : ℂ) :
    hyperbolic1DBerryHowlsPhase x y z w =
      2 * w ^ 6 + 2 * z * w ^ 4 + ((1 / 2 : ℂ) * z ^ 2 + x + y) * w ^ 2 -
        (x - y) ^ 2 / (24 * w ^ 2) := by rfl

/-- Exact algebraic completing-the-square identity underlying Berry--Howls' 2D-to-1D reduction
of the hyperbolic umbilic ($D_4^+$) phase. -/
theorem catastropheD4Plus_berryHowls_phase_eq (x y z : ℂ) {w : ℂ} (hw : w ≠ 0) (b : ℂ) :
    catastropheD4Plus x y z (toLp 2 ![w ^ 2 + z / 6 + b, w ^ 2 + z / 6 - b]) =
      ((1 / 6 : ℂ) * (x + y) * z + z ^ 3 / 27) +
        hyperbolic1DBerryHowlsPhase x y z w + 6 * w ^ 2 * (b + (x - y) / (12 * w ^ 2)) ^ 2 := by
  simp only [catastropheD4Plus_apply, hyperbolic1DBerryHowlsPhase_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  field_simp [hw]; ring

/-- Exact Gaussian evaluation of the transverse $b$-integral in Berry--Howls' 2D-to-1D reduction
of $D_4^+$ whenever $k > 0$ and $\mathrm{Im}(w^2) > 0$. -/
theorem integral_cexp_hyperbolic_transverse_gaussian (x y z : ℂ) {k : ℝ} (hk : 0 < k)
    {w : ℂ} (hw2 : 0 < (w ^ 2).im) :
    (∫ b : ℝ, Complex.exp (Complex.I * (k : ℂ) *
      catastropheD4Plus x y z
        (toLp 2 ![w ^ 2 + z / 6 + (b : ℂ), w ^ 2 + z / 6 - (b : ℂ)]))) =
      (2 * Real.pi * Complex.I / (12 * (k : ℂ) * w ^ 2)) ^ (1 / 2 : ℂ) *
        Complex.exp (Complex.I * (k : ℂ) * (((1 / 6 : ℂ) * (x + y) * z + z ^ 3 / 27) +
          hyperbolic1DBerryHowlsPhase x y z w)) := by
  have hw : w ≠ 0 := fun h ↦ by simp [h] at hw2
  have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  let bq : ℂ := Complex.I * (k : ℂ) * (6 * w ^ 2)
  let cl : ℂ := Complex.I * (k : ℂ) * (x - y)
  let dc : ℂ := Complex.I * (k : ℂ) * (((1 / 6 : ℂ) * (x + y) * z + z ^ 3 / 27) +
    hyperbolic1DBerryHowlsPhase x y z w + (x - y) ^ 2 / (24 * w ^ 2))
  have hbq : bq.re < 0 := by
    dsimp only [bq]; rw [show Complex.I * (k : ℂ) * (6 * w ^ 2) =
      ((6 * k : ℝ) : ℂ) * (Complex.I * w ^ 2) by push_cast; ring]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    nlinarith
  have hfun : (fun b : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) *
      catastropheD4Plus x y z
        (toLp 2 ![w ^ 2 + z / 6 + (b : ℂ), w ^ 2 + z / 6 - (b : ℂ)]))) =
      fun b : ℝ ↦ Complex.exp (bq * (b : ℂ) ^ 2 + cl * (b : ℂ) + dc) := by
    ext b; rw [catastropheD4Plus_berryHowls_phase_eq x y z hw (b : ℂ)]
    congr 1; dsimp only [bq, cl, dc]; field_simp [hw]; ring
  rw [hfun, integral_cexp_quadratic hbq cl dc]
  congr 2
  · dsimp only [bq]; field_simp [hk_c, hw, Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
  · dsimp only [bq, cl, dc]; field_simp [hk_c, hw, Complex.I_ne_zero]; ring_nf

private lemma volume_preserving_fin2_bh :
    MeasurePreserving
      ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow)
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]
  exact (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).trans
    (MeasureTheory.measurePreserving_finTwoArrow volume)

private lemma integral_prod_add_sub_eq {F : ℝ × ℝ → ℂ} (hF : Integrable F)
    (hH : Integrable (fun p : ℝ × ℝ ↦ F (p.1, p.2 - p.1))) :
    (∫ p : ℝ × ℝ, F p) = 2 * ∫ a : ℝ, ∫ b : ℝ, F (a + b, a - b) := by
  have h1 : (∫ p : ℝ × ℝ, F p) = ∫ u : ℝ, ∫ v : ℝ, F (u, v) := by
    rw [Measure.volume_eq_prod] at hF ⊢
    exact MeasureTheory.integral_prod F hF
  have h2 : (∫ u : ℝ, ∫ v : ℝ, F (u, v)) = ∫ u : ℝ, ∫ w : ℝ, F (u, w - u) := by
    congr 1; ext u
    exact (MeasureTheory.integral_sub_right_eq_self (fun v : ℝ ↦ F (u, v)) u).symm
  have h3 : (∫ u : ℝ, ∫ w : ℝ, F (u, w - u)) = ∫ w : ℝ, ∫ u : ℝ, F (u, w - u) := by
    rw [Measure.volume_eq_prod] at hH
    exact MeasureTheory.integral_integral_swap hH
  have h4 : (∫ w : ℝ, ∫ u : ℝ, F (u, w - u)) =
      2 * ∫ a : ℝ, ∫ u : ℝ, F (u, 2 * a - u) := by
    have hmul := MeasureTheory.Measure.integral_comp_mul_left
      (fun w : ℝ ↦ ∫ u : ℝ, F (u, w - u)) (2 : ℝ)
    have habs : |(2 : ℝ)⁻¹| = (2 : ℝ)⁻¹ := abs_of_pos (by norm_num)
    rw [habs, Complex.real_smul] at hmul
    push_cast at hmul
    linear_combination -2 * hmul
  have h5 : (∫ a : ℝ, ∫ u : ℝ, F (u, 2 * a - u)) =
      ∫ a : ℝ, ∫ b : ℝ, F (a + b, a - b) := by
    congr 1; ext a
    rw [← MeasureTheory.integral_add_right_eq_self (fun u : ℝ ↦ F (u, 2 * a - u)) a]
    congr 1; ext b
    congr 1; exact Prod.ext (by ring) (by ring)
  rw [h1, h2, h3, h4, h5]

/-- **2D-to-1D Berry--Howls Fubini Reduction for $D_4^+$ (`main.tex:1301--1306`)**: for real
parameters `x, y, z : ℝ`, `k > 0`, and any upper-half-plane shift `ε > 0`, the shifted 2D
integrand on `EuclideanSpace ℝ (Fin 2)` is Lebesgue integrable and, under the change of variables
`(u, v) = (a + b, a - b)` of Jacobian `2`, reduces by Fubini's theorem and
`integral_cexp_hyperbolic_transverse_gaussian` to a 1D Lebesgue integral over `a : ℝ`. -/
theorem integral_cexp_hyperbolic_2d_to_1d_fubini (x y z : ℝ) {k ε : ℝ} (hk : 0 < k) (hε : 0 < ε) :
    (∫ p : EuclideanSpace ℝ (Fin 2),
      Complex.exp (Complex.I * (k : ℂ) *
        catastropheD4Plus (x : ℂ) (y : ℂ) (z : ℂ)
          (toLp 2 ![(p 0 : ℂ) + Complex.I * (ε : ℂ), (p 1 : ℂ) + Complex.I * (ε : ℂ)]))) =
      2 * ∫ a : ℝ,
        (2 * Real.pi * Complex.I /
          (12 * (k : ℂ) * (((a - z / 6 : ℝ) : ℂ) + Complex.I * (ε : ℂ)))) ^ (1 / 2 : ℂ) *
          Complex.exp (Complex.I * (k : ℂ) *
            (((1 / 6 : ℂ) * ((x : ℂ) + (y : ℂ)) * (z : ℂ) + (z : ℂ) ^ 3 / 27) +
              hyperbolic1DBerryHowlsPhase (x : ℂ) (y : ℂ) (z : ℂ)
                ((((a - z / 6 : ℝ) : ℂ) + Complex.I * (ε : ℂ)) ^ (1 / 2 : ℂ)))) := by
  let F : ℝ × ℝ → ℂ := fun uv ↦
    Complex.exp (Complex.I * (k : ℂ) *
      catastropheD4Plus (x : ℂ) (y : ℂ) (z : ℂ)
        (toLp 2 ![(uv.1 : ℂ) + Complex.I * (ε : ℂ), (uv.2 : ℂ) + Complex.I * (ε : ℂ)]))
  have hnorm : ∀ u v : ℝ,
      ‖F (u, v)‖ =
        Real.exp (-k * (3 * ε * (u ^ 2 + v ^ 2) + ε * (z * (u + v) + x + y - 2 * ε ^ 2))) := by
    intro u v
    dsimp only [F]
    rw [Complex.norm_exp]
    congr 1
    simp only [catastropheD4Plus_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hF_cont : Continuous F := by
    dsimp only [F]
    simp only [catastropheD4Plus_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    fun_prop
  have hF_int : Integrable F := by
    have hc : 0 < 3 * k * ε / 2 := by positivity
    let C₁ : ℝ := -k * ε * (x + y - 2 * ε ^ 2 - z ^ 2 / 3)
    have hprod : Integrable (fun uv : ℝ × ℝ ↦
        (Real.exp C₁ * Real.exp (-(3 * k * ε / 2) * uv.1 ^ 2)) *
          Real.exp (-(3 * k * ε / 2) * uv.2 ^ 2)) (volume : Measure (ℝ × ℝ)) := by
      rw [Measure.volume_eq_prod]
      exact ((integrable_exp_neg_mul_sq hc).const_mul (Real.exp C₁)).mul_prod
        (integrable_exp_neg_mul_sq hc)
    refine hprod.mono hF_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨u, v⟩ ↦ ?_)
    rw [hnorm u v, Real.norm_of_nonneg (by positivity), ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hq : (3 * ε / 2) * u ^ 2 + (3 * ε / 2) * v ^ 2 + ε * (x + y - 2 * ε ^ 2 - z ^ 2 / 3) ≤
        3 * ε * (u ^ 2 + v ^ 2) + ε * (z * (u + v) + x + y - 2 * ε ^ 2) := by
      nlinarith [sq_nonneg (u + z / 3), sq_nonneg (v + z / 3)]
    dsimp only [C₁]
    nlinarith
  have hH_int : Integrable (fun p : ℝ × ℝ ↦ F (p.1, p.2 - p.1)) := by
    have hc₂ : 0 < 3 * k * ε / 5 := by positivity
    have hc₃ : 0 < 3 * k * ε / 10 := by positivity
    let C₂ : ℝ := -k * ε * (x + y - 2 * ε ^ 2 - 5 * z ^ 2 / 6)
    have hprod : Integrable (fun p : ℝ × ℝ ↦
        (Real.exp C₂ * Real.exp (-(3 * k * ε / 5) * p.1 ^ 2)) *
          Real.exp (-(3 * k * ε / 10) * p.2 ^ 2)) (volume : Measure (ℝ × ℝ)) := by
      rw [Measure.volume_eq_prod]
      exact ((integrable_exp_neg_mul_sq hc₂).const_mul (Real.exp C₂)).mul_prod
        (integrable_exp_neg_mul_sq hc₃)
    have hH_cont : Continuous (fun p : ℝ × ℝ ↦ F (p.1, p.2 - p.1)) :=
      hF_cont.comp (continuous_fst.prodMk (continuous_snd.sub continuous_fst))
    refine hprod.mono hH_cont.aestronglyMeasurable (Filter.Eventually.of_forall fun ⟨u, w⟩ ↦ ?_)
    rw [hnorm u (w - u), Real.norm_of_nonneg (by positivity), ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hq1 : (1 / 5 : ℝ) * (u ^ 2 + w ^ 2) ≤ u ^ 2 + (w - u) ^ 2 := by
      nlinarith [sq_nonneg (3 * u - 5 * w / 3), sq_nonneg w]
    have hq2 : (3 * ε / 5) * u ^ 2 + (3 * ε / 10) * w ^ 2 +
        ε * (x + y - 2 * ε ^ 2 - 5 * z ^ 2 / 6) ≤
        3 * ε * (u ^ 2 + (w - u) ^ 2) + ε * (z * (u + (w - u)) + x + y - 2 * ε ^ 2) := by
      nlinarith [sq_nonneg (w + 5 * z / 3)]
    dsimp only [C₂]
    nlinarith
  have hpull : (∫ p : EuclideanSpace ℝ (Fin 2),
      Complex.exp (Complex.I * (k : ℂ) *
        catastropheD4Plus (x : ℂ) (y : ℂ) (z : ℂ)
          (toLp 2 ![(p 0 : ℂ) + Complex.I * (ε : ℂ), (p 1 : ℂ) + Complex.I * (ε : ℂ)]))) =
      ∫ q : ℝ × ℝ, F q := by
    have hcomp := volume_preserving_fin2_bh.integral_comp
      ((MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
        MeasurableEquiv.finTwoArrow).measurableEmbedding F
    exact hcomp
  rw [hpull, integral_prod_add_sub_eq hF_int hH_int]
  congr 1; congr 1; ext a
  let ζ : ℂ := ((a - z / 6 : ℝ) : ℂ) + Complex.I * (ε : ℂ)
  let w : ℂ := ζ ^ (1 / 2 : ℂ)
  have hw_sq : w ^ 2 = ζ := by simp [w, one_div]
  have hw2_im : 0 < (w ^ 2).im := by rw [hw_sq]; simp [ζ, hε]
  have hshift : w ^ 2 + (z : ℂ) / 6 = (a : ℂ) + Complex.I * (ε : ℂ) := by
    rw [hw_sq]; dsimp only [ζ]; push_cast; ring
  have hinner : (fun b : ℝ ↦ F (a + b, a - b)) =
      fun b : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) *
        catastropheD4Plus (x : ℂ) (y : ℂ) (z : ℂ)
          (toLp 2 ![w ^ 2 + (z : ℂ) / 6 + (b : ℂ), w ^ 2 + (z : ℂ) / 6 - (b : ℂ)])) := by
    ext b; dsimp only [F]; congr 3; ext i; fin_cases i
    · simp only [hshift]; push_cast; ring
    · simp only [hshift]; push_cast; ring
  rw [hinner, integral_cexp_hyperbolic_transverse_gaussian (x : ℂ) (y : ℂ) (z : ℂ) hk hw2_im,
    hw_sq]

/-- Combining the $u,v \mapsto (a,b)$ Jacobian $2$, the $a = w^2 + z/6$ differential $2w$, and
the transverse Gaussian integral recovers Berry--Howls' 1D prefactor and phase. -/
theorem hyperbolic_berryHowls_1d_reduction_integrand (x y z : ℂ) {k : ℝ} (hk : 0 < k)
    {w : ℂ} (hw_re : 0 < w.re) (hw_im : 0 < w.im) :
    4 * (k : ℂ) * w * (2 * Real.pi * Complex.I / (12 * (k : ℂ) * w ^ 2)) ^ (1 / 2 : ℂ) *
      Complex.exp (Complex.I * (k : ℂ) * (((1 / 6 : ℂ) * (x + y) * z + z ^ 3 / 27) +
        hyperbolic1DBerryHowlsPhase x y z w)) =
      hyperbolic1DBerryHowlsPrefactor x y z k *
        Complex.exp (Complex.I * (k : ℂ) * hyperbolic1DBerryHowlsPhase x y z w) := by
  have hw : w ≠ 0 := fun h ↦ by simp [h] at hw_re
  have hk_c : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk.ne'
  let ζ : ℂ := 2 * Real.pi * Complex.I / (12 * (k : ℂ) * w ^ 2)
  let s : ℂ := ζ ^ (1 / 2 : ℂ)
  let r : ℝ := (8 * Real.pi * k / 3) ^ (1 / 2 : ℝ)
  let e4 : ℂ := Complex.exp (Complex.I * ((Real.pi / 4 : ℝ) : ℂ))
  have hs_sq : s ^ 2 = ζ := by simp [s, one_div]
  have hr_pos : 0 < r := Real.rpow_pos_of_pos (by positivity) _
  have hr_cast : (8 * Real.pi * (k : ℂ) / 3) ^ (1 / 2 : ℂ) = (r : ℂ) := by
    rw [show (8 * Real.pi * (k : ℂ) / 3) = ((8 * Real.pi * k / 3 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow (by positivity)]
  have hr_sq : r ^ 2 = 8 * Real.pi * k / 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have he4_eq : e4 = (Real.cos (Real.pi / 4) : ℂ) + (Real.sin (Real.pi / 4) : ℂ) * Complex.I := by
    dsimp only [e4]; rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have he4_sq : e4 ^ 2 = Complex.I := by
    dsimp only [e4]; rw [← Complex.exp_nat_mul,
      show (2 : ℕ) * (Complex.I * ((Real.pi / 4 : ℝ) : ℂ)) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
        push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two, Real.sin_pi_div_two]; simp
  have hsq_eq : (4 * (k : ℂ) * w * s) ^ 2 = ((r : ℂ) * e4) ^ 2 := by
    calc (4 * (k : ℂ) * w * s) ^ 2 = 16 * (k : ℂ) ^ 2 * w ^ 2 * s ^ 2 := by ring
      _ = (8 * Real.pi * (k : ℂ) / 3) * Complex.I := by
          rw [hs_sq]; dsimp only [ζ]; field_simp [hk_c, hw]; ring
      _ = ((r ^ 2 : ℝ) : ℂ) * Complex.I := by rw [hr_sq]; push_cast; ring
      _ = ((r : ℂ) * e4) ^ 2 := by rw [mul_pow, ← Complex.ofReal_pow, he4_sq]
  have hpref : 4 * (k : ℂ) * w * s = (r : ℂ) * e4 := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq_eq with hpos | hneg
    · exact hpos
    · exfalso
      have hw2_im : 0 < (w ^ 2).im := by simp only [sq, Complex.mul_im]; nlinarith
      have hζ_re : 0 < ζ.re := by
        have hζ_eq : ζ = ((Real.pi / (6 * k) : ℝ) : ℂ) * (Complex.I * (w ^ 2)⁻¹) := by
          dsimp only [ζ]; push_cast; field_simp [hk_c, hw]; ring
        rw [hζ_eq]; simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
          Complex.I_im, Complex.inv_im, zero_mul, sub_zero, zero_sub, one_mul, neg_div, neg_neg]
        exact mul_pos (by positivity) (div_pos hw2_im (Complex.normSq_pos.mpr (pow_ne_zero 2 hw)))
      have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hζ_re))
      have hs_re : 0 < s.re := by
        dsimp only [s]
        rw [Complex.cpow_def_of_ne_zero (fun h ↦ by simp [h] at hζ_re), Complex.exp_re]
        have him : (Complex.log ζ * (1 / 2 : ℂ)).im = ζ.arg / 2 := by
          rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.log_im]; ring
        rw [him]; exact mul_pos (Real.exp_pos _)
          (Real.cos_pos_of_mem_Ioo ⟨by linarith [harg.1], by linarith [harg.2]⟩)
      have hlhs : 0 < w.re * (4 * (k : ℂ) * w * s).re + w.im * (4 * (k : ℂ) * w * s).im := by
        have hre : (4 * (k : ℂ) * w * s).re = 4 * k * (w.re * s.re - w.im * s.im) := by
          simp [Complex.mul_re, Complex.mul_im]; ring
        have him : (4 * (k : ℂ) * w * s).im = 4 * k * (w.re * s.im + w.im * s.re) := by
          simp [Complex.mul_re, Complex.mul_im]; ring
        rw [hre, him]
        have : w.re * (4 * k * (w.re * s.re - w.im * s.im)) +
            w.im * (4 * k * (w.re * s.im + w.im * s.re)) =
            4 * k * (w.re ^ 2 + w.im ^ 2) * s.re := by ring
        rw [this]; positivity
      have hrhs : w.re * (-((r : ℂ) * e4)).re + w.im * (-((r : ℂ) * e4)).im < 0 := by
        have hr2 : 0 < r * (√2 / 2) := by positivity
        rw [he4_eq]; simp; nlinarith
      rw [hneg] at hlhs; linarith
  calc 4 * (k : ℂ) * w * s * Complex.exp (Complex.I * (k : ℂ) *
        (((1 / 6 : ℂ) * (x + y) * z + z ^ 3 / 27) + hyperbolic1DBerryHowlsPhase x y z w))
      = ((r : ℂ) * e4) *
          (Complex.exp (Complex.I * (k : ℂ) * ((1 / 6 : ℂ) * (x + y) * z + z ^ 3 / 27)) *
            Complex.exp (Complex.I * (k : ℂ) * hyperbolic1DBerryHowlsPhase x y z w)) := by
        rw [hpref, ← Complex.exp_add]; congr 2; ring
    _ = ((r : ℂ) * (Complex.exp (Complex.I * (k : ℂ) *
          ((1 / 6 : ℂ) * (x + y) * z + z ^ 3 / 27)) * e4)) *
          Complex.exp (Complex.I * (k : ℂ) * hyperbolic1DBerryHowlsPhase x y z w) := by ring
    _ = hyperbolic1DBerryHowlsPrefactor x y z k *
          Complex.exp (Complex.I * (k : ℂ) * hyperbolic1DBerryHowlsPhase x y z w) := by
        rw [hyperbolic1DBerryHowlsPrefactor_apply, hr_cast, ← Complex.exp_add]

/-- Even symmetry $\phi_{\mathrm{BH}}(-w) = \phi_{\mathrm{BH}}(w)$ of Berry--Howls' 1D phase. -/
theorem hyperbolic1DBerryHowlsPhase_neg (x y z w : ℂ) :
    hyperbolic1DBerryHowlsPhase x y z (-w) = hyperbolic1DBerryHowlsPhase x y z w := by
  simp only [hyperbolic1DBerryHowlsPhase_apply]; ring

/-- Opposite 1D saddles $\pm w$ share the same Borel height, yielding vanishing singulant
$F_{w, -w} = 0$. -/
theorem singulant_hyperbolic1DBerryHowlsPhase_neg_self (x y z w : ℂ) :
    singulant (fun q : EuclideanSpace ℂ (Fin 1) ↦ hyperbolic1DBerryHowlsPhase x y z (q 0))
      (toLp 2 ![-w]) (toLp 2 ![w]) = 0 := by
  rw [singulant_def]; simp only [Matrix.cons_val_zero]
  rw [hyperbolic1DBerryHowlsPhase_neg, sub_self, mul_zero]

/-- Complex derivative of `hyperbolic1DBerryHowlsPhase x y z` at any $w \neq 0$. -/
theorem hasDerivAt_hyperbolic1DBerryHowlsPhase (x y z : ℂ) {w : ℂ} (hw : w ≠ 0) :
    HasDerivAt (hyperbolic1DBerryHowlsPhase x y z)
      (12 * w ^ 5 + 8 * z * w ^ 3 + (z ^ 2 + 2 * (x + y)) * w + (x - y) ^ 2 / (12 * w ^ 3)) w := by
  have h1 := ((hasDerivAt_pow 6 w).const_mul (2 : ℂ)).add
    (((hasDerivAt_pow 4 w).const_mul (2 * z)).add
      ((hasDerivAt_pow 2 w).const_mul ((1 / 2 : ℂ) * z ^ 2 + x + y)))
  have hinv := (hasDerivAt_pow 2 w).inv (pow_ne_zero 2 hw)
  have hlast : HasDerivAt (fun u : ℂ ↦ (x - y) ^ 2 / (24 * u ^ 2))
      (((x - y) ^ 2 / 24) * (-(↑2 * w ^ (2 - 1)) / (w ^ 2) ^ 2)) w :=
    (hinv.const_mul ((x - y) ^ 2 / 24)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by simp only [Pi.inv_apply]; ring)
  refine ((h1.sub hlast).congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ ?_)).congr_deriv
    ?_
  · simp only [hyperbolic1DBerryHowlsPhase_apply, Pi.sub_apply, Pi.add_apply]; ring
  · push_cast; field_simp [hw]; ring

/-- Derivative formula for `hyperbolic1DBerryHowlsPhase x y z` at any $w \neq 0$. -/
theorem deriv_hyperbolic1DBerryHowlsPhase (x y z : ℂ) {w : ℂ} (hw : w ≠ 0) :
    deriv (hyperbolic1DBerryHowlsPhase x y z) w =
      12 * w ^ 5 + 8 * z * w ^ 3 + (z ^ 2 + 2 * (x + y)) * w + (x - y) ^ 2 / (12 * w ^ 3) :=
  (hasDerivAt_hyperbolic1DBerryHowlsPhase x y z hw).deriv

/-- Odd symmetry $\phi_{\mathrm{BH}}'(-w) = -\phi_{\mathrm{BH}}'(w)$ of the 1D derivative. -/
theorem deriv_hyperbolic1DBerryHowlsPhase_neg (x y z : ℂ) {w : ℂ} (hw : w ≠ 0) :
    deriv (hyperbolic1DBerryHowlsPhase x y z) (-w) =
      -deriv (hyperbolic1DBerryHowlsPhase x y z) w := by
  rw [deriv_hyperbolic1DBerryHowlsPhase x y z (neg_ne_zero.mpr hw),
    deriv_hyperbolic1DBerryHowlsPhase x y z hw]
  field_simp [hw]; ring

/-- **2-to-1 Saddle Equivalence for $D_4^+$**: for $w \neq 0$, $w$ is a critical point of the
Berry--Howls 1D phase $\phi_{\mathrm{BH}}$ if and only if $(w^2 + z/6 - (x-y)/(12 w^2),
w^2 + z/6 + (x-y)/(12 w^2))$ is a critical point of the 2D $D_4^+$ phase. -/
theorem hyperbolic1DBerryHowls_critical_iff_catastropheD4Plus (x y z : ℂ) {w : ℂ} (hw : w ≠ 0) :
    deriv (hyperbolic1DBerryHowlsPhase x y z) w = 0 ↔
      IsHolomorphicCriticalPoint (catastropheD4Plus x y z)
        (toLp 2 ![w ^ 2 + z / 6 - (x - y) / (12 * w ^ 2),
          w ^ 2 + z / 6 + (x - y) / (12 * w ^ 2)]) := by
  rw [deriv_hyperbolic1DBerryHowlsPhase x y z hw, isHolomorphicCriticalPoint_catastropheD4Plus_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  have h1 : 3 * (w ^ 2 + z / 6 - (x - y) / (12 * w ^ 2)) ^ 2 + x +
      z * (w ^ 2 + z / 6 + (x - y) / (12 * w ^ 2)) =
      (12 * w ^ 5 + 8 * z * w ^ 3 + (z ^ 2 + 2 * (x + y)) * w + (x - y) ^ 2 / (12 * w ^ 3)) /
        (4 * w) := by field_simp [hw]; ring
  have h2 : 3 * (w ^ 2 + z / 6 + (x - y) / (12 * w ^ 2)) ^ 2 + y +
      z * (w ^ 2 + z / 6 - (x - y) / (12 * w ^ 2)) =
      (12 * w ^ 5 + 8 * z * w ^ 3 + (z ^ 2 + 2 * (x + y)) * w + (x - y) ^ 2 / (12 * w ^ 3)) /
        (4 * w) := by field_simp [hw]; ring
  rw [h1, h2, and_self, div_eq_zero_iff]
  exact ⟨Or.inl, fun h ↦ h.resolve_right (mul_ne_zero (by norm_num) hw)⟩

/-- Exponential valley decay along the lower contour ray $w = \rho e^{i \pi / 12}$:
$\mathrm{Re}(2 i w^6) = -2 \rho^6$. -/
theorem hyperbolic1DBerryHowls_ray_pi_div_twelve_re (ρ : ℝ) :
    (Complex.I * 2 * ((ρ : ℂ) * Complex.exp (Complex.I * ((Real.pi / 12 : ℝ) : ℂ))) ^ 6).re =
      -2 * ρ ^ 6 := by
  rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul,
    show (6 : ℕ) * (Complex.I * ((Real.pi / 12 : ℝ) : ℂ)) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul]
  have : Complex.I * 2 * (((ρ ^ 6 : ℝ) : ℂ) * Complex.I) = ((-2 * ρ ^ 6 : ℝ) : ℂ) := by
    push_cast; linear_combination 2 * (ρ : ℂ) ^ 6 * Complex.I_sq
  rw [this, Complex.ofReal_re]

/-- Exponential valley decay along the upper contour ray $w = \rho e^{5 i \pi / 12}$:
$\mathrm{Re}(2 i w^6) = -2 \rho^6$. -/
theorem hyperbolic1DBerryHowls_ray_five_pi_div_twelve_re (ρ : ℝ) :
    (Complex.I * 2 * ((ρ : ℂ) * Complex.exp (Complex.I * ((5 * Real.pi / 12 : ℝ) : ℂ))) ^ 6).re =
      -2 * ρ ^ 6 := by
  rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul,
    show (6 : ℕ) * (Complex.I * ((5 * Real.pi / 12 : ℝ) : ℂ)) =
      ((5 * Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    show 5 * Real.pi / 2 = Real.pi / 2 + 2 * Real.pi by ring,
    Real.cos_add_two_pi, Real.sin_add_two_pi, Real.cos_pi_div_two, Real.sin_pi_div_two]
  simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_add, one_mul]
  have : Complex.I * 2 * (((ρ ^ 6 : ℝ) : ℂ) * Complex.I) = ((-2 * ρ ^ 6 : ℝ) : ℂ) := by
    push_cast; linear_combination 2 * (ρ : ℂ) ^ 6 * Complex.I_sq
  rw [this, Complex.ofReal_re]

/-- Linear reduction of the Borel value and complex Hessian determinant of `catastropheD4Plus x y 1`
at any critical point whose first coordinate solves a real quadratic `u ^ 2 + b * u + d = 0`. -/
theorem catastropheD4Plus_zOne_quad_eval {x y b d : ℝ} {u : ℂ}
    (hcrit : IsHolomorphicCriticalPoint (catastropheD4Plus (x : ℂ) (y : ℂ) 1)
      (toLp 2 ![u, -(3 * u ^ 2 + (x : ℂ))]))
    (hq : u ^ 2 + (b : ℂ) * u + (d : ℂ) = 0) :
    let p : EuclideanSpace ℂ (Fin 2) := toLp 2 ![u, -(3 * u ^ 2 + (x : ℂ))]
    (borelValue (catastropheD4Plus (x : ℂ) (y : ℂ) 1) p).re =
        (d - b ^ 2 + 2 * y * b + x / 3) * u.im ∧
      (borelValue (catastropheD4Plus (x : ℂ) (y : ℂ) 1) p).im =
        -((d - b ^ 2 + 2 * y * b + x / 3) * u.re + (2 * y * d - b * d - 2 * x * y / 3)) ∧
      (complexHessian (catastropheD4Plus (x : ℂ) (y : ℂ) 1) p).det =
        (((-108 * (b ^ 2 - d) - 36 * x : ℝ) : ℂ) * u + ((-108 * b * d - 1 : ℝ) : ℂ)) := by
  intro p
  obtain ⟨hc1, hc2⟩ := (isHolomorphicCriticalPoint_catastropheD4Plus_iff _ _ _ p).mp hcrit
  have hf : catastropheD4Plus (x : ℂ) (y : ℂ) 1 p =
      (((d - b ^ 2 + 2 * y * b + x / 3 : ℝ) : ℂ) * u +
        ((2 * y * d - b * d - 2 * x * y / 3 : ℝ) : ℂ)) := by
    have h3f : catastropheD4Plus (x : ℂ) (y : ℂ) 1 p =
        -u ^ 3 - 2 * (y : ℂ) * u ^ 2 + ((x : ℂ) / 3) * u - (2 / 3 : ℂ) * (x : ℂ) * (y : ℂ) := by
      simp only [p, catastropheD4Plus_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hc1 hc2 ⊢
      linear_combination (u / 3) * hc1 - ((3 * u ^ 2 + (x : ℂ)) / 3) * hc2
    rw [h3f, quadratic_cube_eq hq, quadratic_sq_eq hq]; push_cast; ring
  refine ⟨by rw [borelValue_re, hf, ofReal_mul_add_ofReal_im],
    by rw [borelValue_im, hf, ofReal_mul_add_ofReal_re], ?_⟩
  rw [complexHessian_catastropheD4Plus_det]; simp only [p, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  rw [show 36 * u * -(3 * u ^ 2 + (x : ℂ)) - 1 ^ 2 = -108 * u ^ 3 - 36 * (x : ℂ) * u - 1 by ring,
    quadratic_cube_eq hq]; push_cast; ring

private lemma catastropheD4Plus_zOne_ferrari_setup {x y wlo whi slo shi : ℝ}
    (hwlo : 0 < wlo) (hwhi : wlo < whi) (hslo : 0 < slo) (hshi : 0 < shi)
    (hs1 : slo ^ 2 < wlo) (hs2 : whi < shi ^ 2)
    (hRlo : wlo ^ 3 + 2 * (18 * x / 27) * wlo ^ 2 +
      ((18 * x / 27) ^ 2 - 4 * ((3 * x ^ 2 + y) / 27)) * wlo - (1 / 27 : ℝ) ^ 2 < 0)
    (hRhi : 0 < whi ^ 3 + 2 * (18 * x / 27) * whi ^ 2 +
      ((18 * x / 27) ^ 2 - 4 * ((3 * x ^ 2 + y) / 27)) * whi - (1 / 27 : ℝ) ^ 2) :
    ∃ w ∈ Set.Ioo wlo whi, let s := Real.sqrt w
      let p := (w + 18 * x / 27 - (1 / 27) / s) / 2
      let q := (w + 18 * x / 27 + (1 / 27) / s) / 2
      s ^ 2 = w ∧ slo < s ∧ s < shi ∧ 1 / shi < 1 / s ∧ 1 / s < 1 / slo ∧
        ∀ r : EuclideanSpace ℂ (Fin 2),
          IsHolomorphicCriticalPoint (catastropheD4Plus (x : ℂ) (y : ℂ) 1) r ↔
            r = toLp 2 ![r 0, -(3 * (r 0) ^ 2 + (x : ℂ))] ∧
              (r 0 ^ 2 + (s : ℂ) * r 0 + (p : ℂ) = 0 ∨
                r 0 ^ 2 + ((-s : ℝ) : ℂ) * r 0 + (q : ℂ) = 0) := by
  obtain ⟨w, hw_mem, hw_pos, hw_res⟩ :=
    exists_ferrari_resolvent_root hwlo.le hwhi (Or.inl ⟨hRlo, hRhi⟩)
  refine ⟨w, hw_mem, ?_⟩
  dsimp only
  have hs_pos : 0 < Real.sqrt w := Real.sqrt_pos.mpr hw_pos
  have hs_sq : Real.sqrt w ^ 2 = w := Real.sq_sqrt hw_pos.le
  have hs_lo : slo < Real.sqrt w := by nlinarith only [hw_mem.1, hs1, hs_sq, hslo, hs_pos]
  have hs_hi : Real.sqrt w < shi := by nlinarith only [hw_mem.2, hs2, hs_sq, hshi, hs_pos]
  refine ⟨hs_sq, hs_lo, hs_hi,
    div_lt_div_of_pos_left zero_lt_one hs_pos hs_hi,
    div_lt_div_of_pos_left zero_lt_one hslo hs_lo, fun r ↦ ?_⟩
  rw [isHolomorphicCriticalPoint_catastropheD4Plus_elim_iff _ _ one_ne_zero]
  have hqiff := depressedQuartic_eq_zero_iff (c₄ := 27) (c₂ := 18 * x) (c₁ := 1)
    (c₀ := 3 * x ^ 2 + y) (by norm_num) hw_pos hw_res (r 0)
  have hpoly : (27 : ℂ) * (r 0) ^ 4 + 18 * (x : ℂ) * (r 0) ^ 2 + 1 ^ 3 * r 0 +
      (3 * (x : ℂ) ^ 2 + 1 ^ 2 * (y : ℂ)) =
      ((27 : ℝ) : ℂ) * (r 0) ^ 4 + ((18 * x : ℝ) : ℂ) * (r 0) ^ 2 + ((1 : ℝ) : ℂ) * r 0 +
        ((3 * x ^ 2 + y : ℝ) : ℂ) := by push_cast; ring
  rw [hpoly, hqiff, div_one]
  have hq2 : (r 0) ^ 2 - (Real.sqrt w : ℂ) * r 0 =
      (r 0) ^ 2 + ((-Real.sqrt w : ℝ) : ℂ) * r 0 := by push_cast; ring
  rw [hq2]
  constructor
  · rintro ⟨hr1, hdisj⟩
    exact ⟨by ext i; fin_cases i <;> simp [hr1], hdisj⟩
  · rintro ⟨hreq, hdisj⟩
    exact ⟨by have := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hreq; simpa using this,
      hdisj⟩

private def fin4Pts (p0 p1 p2 p3 : EuclideanSpace ℂ (Fin 2)) :
    Fin 4 → EuclideanSpace ℂ (Fin 2)
  | ⟨0, _⟩ => p0
  | ⟨1, _⟩ => p1
  | ⟨2, _⟩ => p2
  | ⟨3, _⟩ => p3

private lemma catastropheD4Plus_zOne_two_real_two_cplx {x y s p q : ℝ} (hΔp : 0 < s ^ 2 - 4 * p)
    (hΔq : (-s) ^ 2 - 4 * q < 0)
    (hcrit_iff : ∀ r : EuclideanSpace ℂ (Fin 2),
      IsHolomorphicCriticalPoint (catastropheD4Plus (x : ℂ) (y : ℂ) 1) r ↔
        r = toLp 2 ![r 0, -(3 * (r 0) ^ 2 + (x : ℂ))] ∧
          (r 0 ^ 2 + (s : ℂ) * r 0 + (p : ℂ) = 0 ∨
            r 0 ^ 2 + ((-s : ℝ) : ℂ) * r 0 + (q : ℂ) = 0)) :
    let rr : ℝ := Real.sqrt (s ^ 2 / 4 - p)
    let ω : ℝ := Real.sqrt (q - (-s) ^ 2 / 4)
    let u₀ : ℝ := -(s / 2) + rr
    let u₁ : ℝ := -(s / 2) - rr
    let u₂ : ℂ := ↑(s / 2) - Complex.I * ↑ω
    let u₃ : ℂ := ↑(s / 2) + Complex.I * ↑ω
    let pts : Fin 4 → EuclideanSpace ℂ (Fin 2) :=
      fin4Pts (toLp 2 ![(u₀ : ℂ), -(3 * (u₀ : ℂ) ^ 2 + (x : ℂ))])
        (toLp 2 ![(u₁ : ℂ), -(3 * (u₁ : ℂ) ^ 2 + (x : ℂ))])
        (toLp 2 ![u₂, -(3 * u₂ ^ 2 + (x : ℂ))])
        (toLp 2 ![u₃, -(3 * u₃ ^ 2 + (x : ℂ))])
    let Ap : ℝ := p - s ^ 2 + 2 * y * s + x / 3
    let Bp : ℝ := 2 * y * p - s * p - 2 * x * y / 3
    let Aq : ℝ := q - s ^ 2 - 2 * y * s + x / 3
    let Bq : ℝ := 2 * y * q + s * q - 2 * x * y / 3
    let t := fun i ↦ borelValue (catastropheD4Plus (x : ℂ) (y : ℂ) 1) (pts i)
    0 < rr ∧ rr ^ 2 = s ^ 2 / 4 - p ∧ 0 < ω ∧ ω ^ 2 = q - s ^ 2 / 4 ∧
      Function.Injective pts ∧
      (∀ i, IsHolomorphicCriticalPoint (catastropheD4Plus (x : ℂ) (y : ℂ) 1) (pts i)) ∧
      (∀ r, IsHolomorphicCriticalPoint (catastropheD4Plus (x : ℂ) (y : ℂ) 1) r →
        ∃ i, r = pts i) ∧
      (t 0).re = 0 ∧ (t 1).re = 0 ∧ (t 2).re = -(Aq * ω) ∧ (t 3).re = Aq * ω ∧
      (t 0).im = -(Ap * u₀ + Bp) ∧ (t 1).im = -(Ap * u₁ + Bp) ∧
      (t 2).im = -(Aq * (s / 2) + Bq) ∧ (t 3).im = -(Aq * (s / 2) + Bq) ∧
      ((complexHessian (catastropheD4Plus (x : ℂ) (y : ℂ) 1) (pts 0)).det).re =
        (-108 * (s ^ 2 - p) - 36 * x) * u₀ + (-108 * s * p - 1) ∧
      ((complexHessian (catastropheD4Plus (x : ℂ) (y : ℂ) 1) (pts 1)).det).re =
        (-108 * (s ^ 2 - p) - 36 * x) * u₁ + (-108 * s * p - 1) ∧
      ((complexHessian (catastropheD4Plus (x : ℂ) (y : ℂ) 1) (pts 2)).det).im =
        -((-108 * (s ^ 2 - q) - 36 * x) * ω) ∧
      ((complexHessian (catastropheD4Plus (x : ℂ) (y : ℂ) 1) (pts 3)).det).im =
        (-108 * (s ^ 2 - q) - 36 * x) * ω := by
  intro rr ω u₀ u₁ u₂ u₃ pts Ap Bp Aq Bq t
  have hrr : 0 < rr := Real.sqrt_pos.mpr (by linarith)
  have hrr2 : rr ^ 2 = s ^ 2 / 4 - p := Real.sq_sqrt (by linarith)
  have hω : 0 < ω := Real.sqrt_pos.mpr (by linarith)
  have hω2 : ω ^ 2 = q - s ^ 2 / 4 := by
    dsimp only [ω]; rw [Real.sq_sqrt (by linarith)]; ring
  have hu0 : (u₀ : ℂ) ^ 2 + (s : ℂ) * (u₀ : ℂ) + (p : ℂ) = 0 :=
    (quadratic_eq_zero_iff_pos_disc hΔp.le _).mpr (Or.inl rfl)
  have hu1 : (u₁ : ℂ) ^ 2 + (s : ℂ) * (u₁ : ℂ) + (p : ℂ) = 0 :=
    (quadratic_eq_zero_iff_pos_disc hΔp.le _).mpr (Or.inr rfl)
  have hu2_eq : u₂ = ↑(-((-s) / 2)) - Complex.I * ↑ω := by
    dsimp only [u₂]; congr 2; ring
  have hu3_eq : u₃ = ↑(-((-s) / 2)) + Complex.I * ↑ω := by
    dsimp only [u₃]; congr 2; ring
  have hu2 : u₂ ^ 2 + ((-s : ℝ) : ℂ) * u₂ + (q : ℂ) = 0 := by
    rw [hu2_eq]; exact (quadratic_eq_zero_iff_neg_disc hΔq _).mpr (Or.inr rfl)
  have hu3 : u₃ ^ 2 + ((-s : ℝ) : ℂ) * u₃ + (q : ℂ) = 0 := by
    rw [hu3_eq]; exact (quadratic_eq_zero_iff_neg_disc hΔq _).mpr (Or.inl rfl)
  have hinj : Function.Injective pts := by
    intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hij
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> decide
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      simp only [pts, fin4Pts, Matrix.cons_val_zero] at h0
    · rfl
    · exact absurd h0 (quadratic_pos_disc_roots_ne hΔp)
    · exact absurd (congrArg Complex.im h0) (by simp [u₂]; linarith)
    · exact absurd (congrArg Complex.im h0) (by simp [u₃]; linarith)
    · exact absurd h0.symm (quadratic_pos_disc_roots_ne hΔp)
    · rfl
    · exact absurd (congrArg Complex.im h0) (by simp [u₂]; linarith)
    · exact absurd (congrArg Complex.im h0) (by simp [u₃]; linarith)
    · exact absurd (congrArg Complex.im h0) (by simp [u₂]; linarith)
    · exact absurd (congrArg Complex.im h0) (by simp [u₂]; linarith)
    · rfl
    · exact absurd (by rw [← hu2_eq, ← hu3_eq]; exact h0.symm) (quadratic_neg_disc_roots_ne hΔq)
    · exact absurd (congrArg Complex.im h0) (by simp [u₃]; linarith)
    · exact absurd (congrArg Complex.im h0) (by simp [u₃]; linarith)
    · exact absurd (by rw [← hu2_eq, ← hu3_eq]; exact h0) (quadratic_neg_disc_roots_ne hΔq)
    · rfl
  have hcrit : ∀ i, IsHolomorphicCriticalPoint (catastropheD4Plus (x : ℂ) (y : ℂ) 1) (pts i) := by
    intro i; rw [hcrit_iff]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp only [pts, fin4Pts, Matrix.cons_val_zero, hu0, hu1, hu2, hu3, true_or, or_true,
        and_true]
  have hexh : ∀ r, IsHolomorphicCriticalPoint (catastropheD4Plus (x : ℂ) (y : ℂ) 1) r →
      ∃ i, r = pts i := by
    intro r hr
    obtain ⟨hreq, hdisj⟩ := (hcrit_iff r).mp hr
    rcases hdisj with hp | hq
    · rcases (quadratic_eq_zero_iff_pos_disc hΔp.le (r 0)).mp hp with h | h
      · exact ⟨0, by rw [hreq, h]; rfl⟩
      · exact ⟨1, by rw [hreq, h]; rfl⟩
    · rcases (quadratic_eq_zero_iff_neg_disc hΔq (r 0)).mp hq with h | h
      · exact ⟨3, by rw [hreq, h, ← hu3_eq]; rfl⟩
      · exact ⟨2, by rw [hreq, h, ← hu2_eq]; rfl⟩
  have h0 := catastropheD4Plus_zOne_quad_eval (hcrit 0) hu0
  have h1 := catastropheD4Plus_zOne_quad_eval (hcrit 1) hu1
  have h2 := catastropheD4Plus_zOne_quad_eval (hcrit 2) hu2
  have h3 := catastropheD4Plus_zOne_quad_eval (hcrit 3) hu3
  refine ⟨hrr, hrr2, hω, hω2, hinj, hcrit, hexh,
    by simpa [t, pts, fin4Pts] using h0.1, by simpa [t, pts, fin4Pts] using h1.1,
    by dsimp only [t, pts, fin4Pts, Aq]; rw [h2.1, show u₂.im = -ω by simp [u₂]]; ring,
    by dsimp only [t, pts, fin4Pts, Aq]; rw [h3.1, show u₃.im = ω by simp [u₃]]; ring,
    by simpa [t, pts, fin4Pts, Ap, Bp] using h0.2.1,
    by simpa [t, pts, fin4Pts, Ap, Bp] using h1.2.1,
    by dsimp only [t, pts, fin4Pts, Aq, Bq]; rw [h2.2.1, show u₂.re = s / 2 by simp [u₂]]; ring,
    by dsimp only [t, pts, fin4Pts, Aq, Bq]; rw [h3.2.1, show u₃.re = s / 2 by simp [u₃]]; ring,
    by dsimp only [pts, fin4Pts]; rw [h0.2.2, ofReal_mul_add_ofReal_re]; simp,
    by dsimp only [pts, fin4Pts]; rw [h1.2.2, ofReal_mul_add_ofReal_re]; simp,
    by dsimp only [pts, fin4Pts]; rw [h2.2.2, ofReal_mul_add_ofReal_im]; simp [u₂],
    by dsimp only [pts, fin4Pts]; rw [h3.2.2, ofReal_mul_add_ofReal_im]; simp [u₃]⟩

private lemma catastropheD4Plus_zOne_four_cplx {x y s p q : ℝ} (hs : 0 < s) (hΔp : s ^ 2 -
    4 * p < 0)
    (hΔq : (-s) ^ 2 - 4 * q < 0)
    (hcrit_iff : ∀ r : EuclideanSpace ℂ (Fin 2),
      IsHolomorphicCriticalPoint (catastropheD4Plus (x : ℂ) (y : ℂ) 1) r ↔
        r = toLp 2 ![r 0, -(3 * (r 0) ^ 2 + (x : ℂ))] ∧
          (r 0 ^ 2 + (s : ℂ) * r 0 + (p : ℂ) = 0 ∨
            r 0 ^ 2 + ((-s : ℝ) : ℂ) * r 0 + (q : ℂ) = 0)) :
    let ωp : ℝ := Real.sqrt (p - s ^ 2 / 4)
    let ωq : ℝ := Real.sqrt (q - (-s) ^ 2 / 4)
    let u₀ : ℂ := ↑(-(s / 2)) - Complex.I * ↑ωp
    let u₁ : ℂ := ↑(-(s / 2)) + Complex.I * ↑ωp
    let u₂ : ℂ := ↑(s / 2) - Complex.I * ↑ωq
    let u₃ : ℂ := ↑(s / 2) + Complex.I * ↑ωq
    let pts : Fin 4 → EuclideanSpace ℂ (Fin 2) :=
      fin4Pts (toLp 2 ![u₀, -(3 * u₀ ^ 2 + (x : ℂ))]) (toLp 2 ![u₁, -(3 * u₁ ^ 2 + (x : ℂ))])
        (toLp 2 ![u₂, -(3 * u₂ ^ 2 + (x : ℂ))]) (toLp 2 ![u₃, -(3 * u₃ ^ 2 + (x : ℂ))])
    let Ap : ℝ := p - s ^ 2 + 2 * y * s + x / 3
    let Bp : ℝ := 2 * y * p - s * p - 2 * x * y / 3
    let Aq : ℝ := q - s ^ 2 - 2 * y * s + x / 3
    let Bq : ℝ := 2 * y * q + s * q - 2 * x * y / 3
    let t := fun i ↦ borelValue (catastropheD4Plus (x : ℂ) (y : ℂ) 1) (pts i)
    0 < ωp ∧ ωp ^ 2 = p - s ^ 2 / 4 ∧ 0 < ωq ∧ ωq ^ 2 = q - s ^ 2 / 4 ∧
      Function.Injective pts ∧
      (∀ i, IsHolomorphicCriticalPoint (catastropheD4Plus (x : ℂ) (y : ℂ) 1) (pts i)) ∧
      (∀ r, IsHolomorphicCriticalPoint (catastropheD4Plus (x : ℂ) (y : ℂ) 1) r →
        ∃ i, r = pts i) ∧
      (t 0).re = -(Ap * ωp) ∧ (t 1).re = Ap * ωp ∧ (t 2).re = -(Aq * ωq) ∧ (t 3).re = Aq * ωq ∧
      (t 0).im = -(Ap * (-(s / 2)) + Bp) ∧ (t 1).im = -(Ap * (-(s / 2)) + Bp) ∧
      (t 2).im = -(Aq * (s / 2) + Bq) ∧ (t 3).im = -(Aq * (s / 2) + Bq) ∧
      ((complexHessian (catastropheD4Plus (x : ℂ) (y : ℂ) 1) (pts 0)).det).im =
        -((-108 * (s ^ 2 - p) - 36 * x) * ωp) ∧
      ((complexHessian (catastropheD4Plus (x : ℂ) (y : ℂ) 1) (pts 1)).det).im =
        (-108 * (s ^ 2 - p) - 36 * x) * ωp ∧
      ((complexHessian (catastropheD4Plus (x : ℂ) (y : ℂ) 1) (pts 2)).det).im =
        -((-108 * (s ^ 2 - q) - 36 * x) * ωq) ∧
      ((complexHessian (catastropheD4Plus (x : ℂ) (y : ℂ) 1) (pts 3)).det).im =
        (-108 * (s ^ 2 - q) - 36 * x) * ωq := by
  intro ωp ωq u₀ u₁ u₂ u₃ pts Ap Bp Aq Bq t
  have hωp : 0 < ωp := Real.sqrt_pos.mpr (by linarith)
  have hωp2 : ωp ^ 2 = p - s ^ 2 / 4 := Real.sq_sqrt (by linarith)
  have hωq : 0 < ωq := Real.sqrt_pos.mpr (by linarith)
  have hωq2 : ωq ^ 2 = q - s ^ 2 / 4 := by
    dsimp only [ωq]; rw [Real.sq_sqrt (by linarith)]; ring
  have hu0 : u₀ ^ 2 + (s : ℂ) * u₀ + (p : ℂ) = 0 :=
    (quadratic_eq_zero_iff_neg_disc hΔp _).mpr (Or.inr rfl)
  have hu1 : u₁ ^ 2 + (s : ℂ) * u₁ + (p : ℂ) = 0 :=
    (quadratic_eq_zero_iff_neg_disc hΔp _).mpr (Or.inl rfl)
  have hu2_eq : u₂ = ↑(-((-s) / 2)) - Complex.I * ↑ωq := by
    dsimp only [u₂]; congr 2; ring
  have hu3_eq : u₃ = ↑(-((-s) / 2)) + Complex.I * ↑ωq := by
    dsimp only [u₃]; congr 2; ring
  have hu2 : u₂ ^ 2 + ((-s : ℝ) : ℂ) * u₂ + (q : ℂ) = 0 := by
    rw [hu2_eq]; exact (quadratic_eq_zero_iff_neg_disc hΔq _).mpr (Or.inr rfl)
  have hu3 : u₃ ^ 2 + ((-s : ℝ) : ℂ) * u₃ + (q : ℂ) = 0 := by
    rw [hu3_eq]; exact (quadratic_eq_zero_iff_neg_disc hΔq _).mpr (Or.inl rfl)
  have hinj : Function.Injective pts := by
    intro i j hij
    have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hij
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> decide
    rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl <;>
      simp only [pts, fin4Pts, Matrix.cons_val_zero] at h0
    · rfl
    · exact absurd h0.symm (quadratic_neg_disc_roots_ne hΔp)
    · exact absurd (congrArg Complex.re h0) (by simp [u₀, u₂]; linarith)
    · exact absurd (congrArg Complex.re h0) (by simp [u₀, u₃]; linarith)
    · exact absurd h0 (quadratic_neg_disc_roots_ne hΔp)
    · rfl
    · exact absurd (congrArg Complex.re h0) (by simp [u₁, u₂]; linarith)
    · exact absurd (congrArg Complex.re h0) (by simp [u₁, u₃]; linarith)
    · exact absurd (congrArg Complex.re h0) (by simp [u₀, u₂]; linarith)
    · exact absurd (congrArg Complex.re h0) (by simp [u₁, u₂]; linarith)
    · rfl
    · exact absurd (by rw [← hu2_eq, ← hu3_eq]; exact h0.symm) (quadratic_neg_disc_roots_ne hΔq)
    · exact absurd (congrArg Complex.re h0) (by simp [u₀, u₃]; linarith)
    · exact absurd (congrArg Complex.re h0) (by simp [u₁, u₃]; linarith)
    · exact absurd (by rw [← hu2_eq, ← hu3_eq]; exact h0) (quadratic_neg_disc_roots_ne hΔq)
    · rfl
  have hcrit : ∀ i, IsHolomorphicCriticalPoint (catastropheD4Plus (x : ℂ) (y : ℂ) 1) (pts i) := by
    intro i; rw [hcrit_iff]
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl | rfl <;>
      simp only [pts, fin4Pts, Matrix.cons_val_zero, hu0, hu1, hu2, hu3, true_or, or_true,
        and_true]
  have hexh : ∀ r, IsHolomorphicCriticalPoint (catastropheD4Plus (x : ℂ) (y : ℂ) 1) r →
      ∃ i, r = pts i := by
    intro r hr
    obtain ⟨hreq, hdisj⟩ := (hcrit_iff r).mp hr
    rcases hdisj with hp | hq
    · rcases (quadratic_eq_zero_iff_neg_disc hΔp (r 0)).mp hp with h | h
      · exact ⟨1, by rw [hreq, h]; rfl⟩
      · exact ⟨0, by rw [hreq, h]; rfl⟩
    · rcases (quadratic_eq_zero_iff_neg_disc hΔq (r 0)).mp hq with h | h
      · exact ⟨3, by rw [hreq, h, ← hu3_eq]; rfl⟩
      · exact ⟨2, by rw [hreq, h, ← hu2_eq]; rfl⟩
  have h0 := catastropheD4Plus_zOne_quad_eval (hcrit 0) hu0
  have h1 := catastropheD4Plus_zOne_quad_eval (hcrit 1) hu1
  have h2 := catastropheD4Plus_zOne_quad_eval (hcrit 2) hu2
  have h3 := catastropheD4Plus_zOne_quad_eval (hcrit 3) hu3
  refine ⟨hωp, hωp2, hωq, hωq2, hinj, hcrit, hexh,
    by dsimp only [t, pts, fin4Pts, Ap]; rw [h0.1]; simp [u₀],
    by dsimp only [t, pts, fin4Pts, Ap]; rw [h1.1]; simp [u₁],
    by dsimp only [t, pts, fin4Pts, Aq]; rw [h2.1, show u₂.im = -ωq by simp [u₂]]; ring,
    by dsimp only [t, pts, fin4Pts, Aq]; rw [h3.1, show u₃.im = ωq by simp [u₃]]; ring,
    by dsimp only [t, pts, fin4Pts]; rw [h0.2.1]; simp [u₀, Ap, Bp],
    by dsimp only [t, pts, fin4Pts]; rw [h1.2.1]; simp [u₁, Ap, Bp],
    by dsimp only [t, pts, fin4Pts, Aq, Bq]; rw [h2.2.1, show u₂.re = s / 2 by simp [u₂]]; ring,
    by dsimp only [t, pts, fin4Pts, Aq, Bq]; rw [h3.2.1, show u₃.re = s / 2 by simp [u₃]]; ring,
    by dsimp only [pts, fin4Pts]; rw [h0.2.2, ofReal_mul_add_ofReal_im]; simp [u₀],
    by dsimp only [pts, fin4Pts]; rw [h1.2.2, ofReal_mul_add_ofReal_im]; simp [u₁],
    by dsimp only [pts, fin4Pts]; rw [h2.2.2, ofReal_mul_add_ofReal_im]; simp [u₂],
    by dsimp only [pts, fin4Pts]; rw [h3.2.2, ofReal_mul_add_ofReal_im]; simp [u₃]⟩

/-- Region 1 (`x = 1/10, y = -1/10, z = 1`) complete 4-saddle Borel localization for
`fig:hyperbolic_pade` (a). -/
theorem hyperbolicPade_zOne_region1_critical_points_borel :
    ∃ p : Fin 4 → EuclideanSpace ℂ (Fin 2), Function.Injective p ∧
      (∀ i, IsNondegenerateHolomorphicSaddle (catastropheD4Plus (1 / 10 : ℂ) (-(1 / 10 : ℂ)) 1)
        (p i)) ∧
      (∀ q, IsHolomorphicCriticalPoint (catastropheD4Plus (1 / 10 : ℂ) (-(1 / 10 : ℂ)) 1) q →
        ∃ i, q = p i) ∧
      let t := fun i ↦ borelValue (catastropheD4Plus (1 / 10 : ℂ) (-(1 / 10 : ℂ)) 1) (p i)
      (t 0).re = 0 ∧ (t 1).re = 0 ∧ (t 2).re < 0 ∧ 0 < (t 3).re ∧ (t 2).re = -(t 3).re ∧
      (t 1).im < (t 3).im ∧ (t 3).im < (t 0).im ∧ (t 2).im = (t 3).im ∧
      IsStrictSouthEast (t 0) (t 3) ∧ ¬ IsStrictSouthEast (t 1) (t 3) := by
  have hcast : catastropheD4Plus (Complex.ofReal (1 / 10)) (Complex.ofReal (-(1 / 10))) 1 =
      catastropheD4Plus (1 / 10 : ℂ) (-(1 / 10 : ℂ)) 1 := by push_cast; rfl
  rw [← hcast]
  have nzRe : ∀ {z : ℂ}, z.re ≠ 0 → z ≠ 0 := fun h hz ↦ h (by simp [hz])
  have nzIm : ∀ {z : ℂ}, z.im ≠ 0 → z ≠ 0 := fun h hz ↦ h (by simp [hz])
  obtain ⟨w, hw, hs2, hslo, hshi, hinv1, hinv2, hiff⟩ := catastropheD4Plus_zOne_ferrari_setup
    (x := 1 / 10) (y := -(1 / 10)) (wlo := 27 / 500) (whi := 11 / 200)
    (slo := 29 / 125) (shi := 47 / 200) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set s := Real.sqrt w
  set p := (w + 18 * (1 / 10 : ℝ) / 27 - (1 / 27) / s) / 2
  set q := (w + 18 * (1 / 10 : ℝ) / 27 + (1 / 27) / s) / 2
  have hp_eq : p = (w + 1 / 15 - (1 / 27) * (1 / s)) / 2 := by dsimp [p]; ring
  have hq_eq : q = (w + 1 / 15 + (1 / 27) * (1 / s)) / 2 := by dsimp [q]; ring
  have hp : -(1 / 50 : ℝ) < p ∧ p < -(17 / 1000 : ℝ) :=
    ⟨by linarith [hw.1, hinv2, hp_eq], by linarith [hw.2, hinv1, hp_eq]⟩
  have hq : (139 / 1000 : ℝ) < q ∧ q < (141 / 1000 : ℝ) :=
    ⟨by linarith [hw.1, hinv1, hq_eq], by linarith [hw.2, hinv2, hq_eq]⟩
  obtain ⟨hrr, hrr2, hω, _, hinj, hcrit, hexh, hr0, hr1, hr2, hr3, hi0, hi1, hi2, hi3,
    hd0, hd1, hd2, hd3⟩ := catastropheD4Plus_zOne_two_real_two_cplx
      (by nlinarith only [hs2, hw.1, hp.2]) (by nlinarith only [hs2, hw.2, hq.1]) hiff
  have hrr_b : (174 / 1000 : ℝ) < Real.sqrt (s ^ 2 / 4 - p) ∧
      Real.sqrt (s ^ 2 / 4 - p) < (184 / 1000 : ℝ) :=
    ⟨by nlinarith only [hrr, hrr2, hs2, hw.1, hp.2],
     by nlinarith only [hrr, hrr2, hs2, hw.2, hp.1]⟩
  have hnd : ∀ i, IsNondegenerateHolomorphicSaddle
      (catastropheD4Plus (Complex.ofReal (1 / 10)) (Complex.ofReal (-(1 / 10))) 1) _ := fun i ↦ by
    refine ⟨hcrit i, ?_⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl | rfl
    · exact nzRe (by rw [hd0]; nlinarith only [hs2, hw.1, hw.2, hslo, hshi, hp.1, hp.2, hrr_b.1,
        hrr_b.2])
    · exact nzRe (by rw [hd1]; nlinarith only [hs2, hw.1, hw.2, hslo, hshi, hp.1, hp.2, hrr_b.1,
        hrr_b.2])
    · exact nzIm (by rw [hd2]; nlinarith only [hs2, hw.1, hw.2, hq.1, hq.2, hω])
    · exact nzIm (by rw [hd3]; nlinarith only [hs2, hw.1, hw.2, hq.1, hq.2, hω])
  refine ⟨_, hinj, hnd, hexh, hr0, hr1,
    by rw [hr2]; nlinarith only [hs2, hw.1, hw.2, hslo, hshi, hq.1, hq.2, hω],
    by rw [hr3]; nlinarith only [hs2, hw.1, hw.2, hslo, hshi, hq.1, hq.2, hω],
    by rw [hr2, hr3],
    by rw [hi1, hi3]; nlinarith only [hs2, hw.1, hw.2, hslo, hshi, hp.1, hp.2, hq.1, hq.2,
      hrr_b.1, hrr_b.2],
    by rw [hi3, hi0]; nlinarith only [hs2, hw.1, hw.2, hslo, hshi, hp.1, hp.2, hq.1, hq.2,
      hrr_b.1, hrr_b.2],
    hi2.trans hi3.symm,
    by rw [isStrictSouthEast_iff]; simp only [Complex.sub_re, Complex.sub_im]
       rw [hr0, hr3, hi0, hi3]
       exact ⟨by nlinarith only [hs2, hw.1, hw.2, hslo, hshi, hq.1, hq.2, hω],
        by nlinarith only [hs2, hw.1, hw.2, hslo, hshi, hp.1, hp.2, hq.1, hq.2, hrr_b.1, hrr_b.2]⟩,
    by rw [isStrictSouthEast_iff]; simp only [Complex.sub_im]
       rintro ⟨_, h⟩; rw [hi1, hi3] at h
       nlinarith only [h, hs2, hw.1, hw.2, hslo, hshi, hp.1, hp.2, hq.1, hq.2, hrr_b.1, hrr_b.2]⟩

/-- Region 2 (`x = 0, y = -1/2, z = 1`) complete 4-saddle Borel localization for
`fig:hyperbolic_pade` (b). -/
theorem hyperbolicPade_zOne_region2_critical_points_borel :
    ∃ p : Fin 4 → EuclideanSpace ℂ (Fin 2), Function.Injective p ∧
      (∀ i, IsNondegenerateHolomorphicSaddle (catastropheD4Plus 0 (-(1 / 2 : ℂ)) 1) (p i)) ∧
      (∀ q, IsHolomorphicCriticalPoint (catastropheD4Plus 0 (-(1 / 2 : ℂ)) 1) q →
        ∃ i, q = p i) ∧
      let t := fun i ↦ borelValue (catastropheD4Plus 0 (-(1 / 2 : ℂ)) 1) (p i)
      (t 0).re = 0 ∧ (t 1).re = 0 ∧ (t 2).re < 0 ∧ 0 < (t 3).re ∧ (t 2).re = -(t 3).re ∧
      (t 1).im < (t 0).im ∧ (t 0).im < 0 ∧ 0 < (t 3).im ∧ (t 2).im = (t 3).im := by
  have hcast : catastropheD4Plus (Complex.ofReal 0) (Complex.ofReal (-(1 / 2))) 1 =
      catastropheD4Plus 0 (-(1 / 2 : ℂ)) 1 := by push_cast; rfl
  rw [← hcast]
  have nzRe : ∀ {z : ℂ}, z.re ≠ 0 → z ≠ 0 := fun h hz ↦ h (by simp [hz])
  have nzIm : ∀ {z : ℂ}, z.im ≠ 0 → z ≠ 0 := fun h hz ↦ h (by simp [hz])
  obtain ⟨w, hw, hs2, hslo, hshi, hinv1, hinv2, hiff⟩ := catastropheD4Plus_zOne_ferrari_setup
    (x := 0) (y := -(1 / 2)) (wlo := 9 / 500) (whi := 19 / 1000)
    (slo := 67 / 500) (shi := 69 / 500) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set s := Real.sqrt w
  set p := (w + 18 * (0 : ℝ) / 27 - (1 / 27) / s) / 2
  set q := (w + 18 * (0 : ℝ) / 27 + (1 / 27) / s) / 2
  have hp_eq : p = (w - (1 / 27) * (1 / s)) / 2 := by dsimp [p]; ring
  have hq_eq : q = (w + (1 / 27) * (1 / s)) / 2 := by dsimp [q]; ring
  have hp : -(13 / 100 : ℝ) < p ∧ p < -(124 / 1000 : ℝ) :=
    ⟨by linarith [hw.1, hinv2, hp_eq], by linarith [hw.2, hinv1, hp_eq]⟩
  have hq : (143 / 1000 : ℝ) < q ∧ q < (148 / 1000 : ℝ) :=
    ⟨by linarith [hw.1, hinv1, hq_eq], by linarith [hw.2, hinv2, hq_eq]⟩
  obtain ⟨hrr, hrr2, hω, _, hinj, hcrit, hexh, hr0, hr1, hr2, hr3, hi0, hi1, hi2, hi3,
    hd0, hd1, hd2, hd3⟩ := catastropheD4Plus_zOne_two_real_two_cplx
      (by nlinarith only [hs2, hw.1, hp.2]) (by nlinarith only [hs2, hw.2, hq.1]) hiff
  have hrr_b : (358 / 1000 : ℝ) < Real.sqrt (s ^ 2 / 4 - p) ∧
      Real.sqrt (s ^ 2 / 4 - p) < (368 / 1000 : ℝ) :=
    ⟨by nlinarith only [hrr, hrr2, hs2, hw.1, hp.2],
     by nlinarith only [hrr, hrr2, hs2, hw.2, hp.1]⟩
  have hnd : ∀ i, IsNondegenerateHolomorphicSaddle
      (catastropheD4Plus (Complex.ofReal 0) (Complex.ofReal (-(1 / 2))) 1) _ := fun i ↦ by
    refine ⟨hcrit i, ?_⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl | rfl
    · exact nzRe (by rw [hd0]; nlinarith only [hs2, hw.1, hw.2, hslo, hshi, hp.1, hp.2, hrr_b.1,
        hrr_b.2])
    · exact nzRe (by rw [hd1]; nlinarith only [hs2, hw.1, hw.2, hslo, hshi, hp.1, hp.2, hrr_b.1,
        hrr_b.2])
    · exact nzIm (by rw [hd2]; nlinarith only [hs2, hw.1, hw.2, hq.1, hq.2, hω])
    · exact nzIm (by rw [hd3]; nlinarith only [hs2, hw.1, hw.2, hq.1, hq.2, hω])
  refine ⟨_, hinj, hnd, hexh, hr0, hr1,
    by rw [hr2]; nlinarith only [hs2, hw.1, hw.2, hslo, hshi, hq.1, hq.2, hω],
    by rw [hr3]; nlinarith only [hs2, hw.1, hw.2, hslo, hshi, hq.1, hq.2, hω],
    by rw [hr2, hr3],
    by rw [hi1, hi0]; nlinarith only [hs2, hw.1, hw.2, hslo, hshi, hp.1, hp.2, hrr_b.1, hrr_b.2],
    by rw [hi0]; nlinarith only [hs2, hw.1, hw.2, hslo, hshi, hp.1, hp.2, hrr_b.1, hrr_b.2],
    by rw [hi3]; nlinarith only [hs2, hw.1, hw.2, hslo, hshi, hq.1, hq.2],
    hi2.trans hi3.symm⟩

/-- Region 3 (`x = 1/2, y = 2/5, z = 1`) complete 4-saddle Borel localization for
`fig:hyperbolic_pade` (c). -/
theorem hyperbolicPade_zOne_region3_critical_points_borel :
    ∃ p : Fin 4 → EuclideanSpace ℂ (Fin 2), Function.Injective p ∧
      (∀ i, IsNondegenerateHolomorphicSaddle (catastropheD4Plus (1 / 2 : ℂ) (2 / 5 : ℂ) 1)
        (p i)) ∧
      (∀ q, IsHolomorphicCriticalPoint (catastropheD4Plus (1 / 2 : ℂ) (2 / 5 : ℂ) 1) q →
        ∃ i, q = p i) ∧
      let t := fun i ↦ borelValue (catastropheD4Plus (1 / 2 : ℂ) (2 / 5 : ℂ) 1) (p i)
      (t 0).re < (t 2).re ∧ (t 2).re < 0 ∧ 0 < (t 3).re ∧ (t 3).re < (t 1).re ∧
      (t 0).re = -(t 1).re ∧ (t 2).re = -(t 3).re ∧
      (t 2).im = (t 3).im ∧ (t 3).im < 0 ∧ 0 < (t 1).im ∧ (t 0).im = (t 1).im := by
  have hcast : catastropheD4Plus (Complex.ofReal (1 / 2)) (Complex.ofReal (2 / 5)) 1 =
      catastropheD4Plus (1 / 2 : ℂ) (2 / 5 : ℂ) 1 := by push_cast; rfl
  rw [← hcast]
  have nzIm : ∀ {z : ℂ}, z.im ≠ 0 → z ≠ 0 := fun h hz ↦ h (by simp [hz])
  obtain ⟨w, hw, hs2, hslo, hshi, hinv1, hinv2, hiff⟩ := catastropheD4Plus_zOne_ferrari_setup
    (x := 1 / 2) (y := 2 / 5) (wlo := 12 / 125) (whi := 97 / 1000)
    (slo := 309 / 1000) (shi := 39 / 125) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set s := Real.sqrt w
  set p := (w + 18 * (1 / 2 : ℝ) / 27 - (1 / 27) / s) / 2
  set q := (w + 18 * (1 / 2 : ℝ) / 27 + (1 / 27) / s) / 2
  have hp_eq : p = (w + 1 / 3 - (1 / 27) * (1 / s)) / 2 := by dsimp [p]; ring
  have hq_eq : q = (w + 1 / 3 + (1 / 27) * (1 / s)) / 2 := by dsimp [q]; ring
  have hp : (154 / 1000 : ℝ) < p ∧ p < (156 / 1000 : ℝ) :=
    ⟨by linarith [hw.1, hinv2, hp_eq], by linarith [hw.2, hinv1, hp_eq]⟩
  have hq : (274 / 1000 : ℝ) < q ∧ q < (276 / 1000 : ℝ) :=
    ⟨by linarith [hw.1, hinv1, hq_eq], by linarith [hw.2, hinv2, hq_eq]⟩
  obtain ⟨hωp, hωp2, hωq, hωq2, hinj, hcrit, hexh, hr0, hr1, hr2, hr3, hi0, hi1, hi2, hi3,
    hd0, hd1, hd2, hd3⟩ := catastropheD4Plus_zOne_four_cplx (by linarith only [hslo])
      (by nlinarith only [hs2, hw.2, hp.1]) (by nlinarith only [hs2, hw.2, hq.1]) hiff
  have hωp_b : (36 / 100 : ℝ) < Real.sqrt (p - s ^ 2 / 4) ∧
      Real.sqrt (p - s ^ 2 / 4) < (37 / 100 : ℝ) :=
    ⟨by nlinarith only [hωp, hωp2, hs2, hw.2, hp.1],
     by nlinarith only [hωp, hωp2, hs2, hw.1, hp.2]⟩
  have hωq_b : (49 / 100 : ℝ) < Real.sqrt (q - (-s) ^ 2 / 4) ∧
      Real.sqrt (q - (-s) ^ 2 / 4) < (51 / 100 : ℝ) :=
    ⟨by nlinarith only [hωq, hωq2, hs2, hw.2, hq.1],
     by nlinarith only [hωq, hωq2, hs2, hw.1, hq.2]⟩
  have hAp : (47 / 100 : ℝ) < p - s ^ 2 + 2 * (2 / 5) * s + (1 / 2) / 3 := by
    linarith [hs2, hw.2, hslo, hp.1]
  have hAq : (9 / 100 : ℝ) < q - s ^ 2 - 2 * (2 / 5) * s + (1 / 2) / 3 ∧
      q - s ^ 2 - 2 * (2 / 5) * s + (1 / 2) / 3 < (10 / 100 : ℝ) :=
    ⟨by linarith [hs2, hw.2, hshi, hq.1], by linarith [hs2, hw.1, hslo, hq.2]⟩
  have hnd : ∀ i, IsNondegenerateHolomorphicSaddle
      (catastropheD4Plus (Complex.ofReal (1 / 2)) (Complex.ofReal (2 / 5)) 1) _ := fun i ↦ by
    refine ⟨hcrit i, ?_⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl | rfl
    · exact nzIm (by rw [hd0]; nlinarith only [hs2, hw.1, hw.2, hp.1, hp.2, hωp])
    · exact nzIm (by rw [hd1]; nlinarith only [hs2, hw.1, hw.2, hp.1, hp.2, hωp])
    · exact nzIm (by rw [hd2]; nlinarith only [hs2, hw.1, hw.2, hq.1, hq.2, hωq])
    · exact nzIm (by rw [hd3]; nlinarith only [hs2, hw.1, hw.2, hq.1, hq.2, hωq])
  refine ⟨_, hinj, hnd, hexh,
    by rw [hr0, hr2]; nlinarith only [hAp, hAq.1, hAq.2, hωp_b.1, hωq_b.1, hωq_b.2],
    by rw [hr2]; nlinarith only [hAq.1, hωq],
    by rw [hr3]; nlinarith only [hAq.1, hωq],
    by rw [hr3, hr1]; nlinarith only [hAp, hAq.1, hAq.2, hωp_b.1, hωq_b.1, hωq_b.2],
    by rw [hr0, hr1], by rw [hr2, hr3], hi2.trans hi3.symm,
    by rw [hi3]; nlinarith only [hs2, hw.1, hw.2, hslo, hshi, hq.1, hq.2],
    by rw [hi1]; nlinarith only [hs2, hw.1, hw.2, hslo, hshi, hp.1, hp.2],
    hi0.trans hi1.symm⟩

/-- Region 4 (`x = 1, y = -1/2, z = 1`) complete 4-saddle Borel localization for
`fig:hyperbolic_pade` (d). -/
theorem hyperbolicPade_zOne_region4_critical_points_borel :
    ∃ p : Fin 4 → EuclideanSpace ℂ (Fin 2), Function.Injective p ∧
      (∀ i, IsNondegenerateHolomorphicSaddle (catastropheD4Plus 1 (-(1 / 2 : ℂ)) 1) (p i)) ∧
      (∀ q, IsHolomorphicCriticalPoint (catastropheD4Plus 1 (-(1 / 2 : ℂ)) 1) q →
        ∃ i, q = p i) ∧
      let t := fun i ↦ borelValue (catastropheD4Plus 1 (-(1 / 2 : ℂ)) 1) (p i)
      (t 2).re < (t 0).re ∧ (t 0).re < 0 ∧ 0 < (t 1).re ∧ (t 1).re < (t 3).re ∧
      (t 0).re = -(t 1).re ∧ (t 2).re = -(t 3).re ∧
      (t 0).im = (t 1).im ∧ (t 1).im < 0 ∧ 0 < (t 3).im ∧ (t 2).im = (t 3).im := by
  have hcast : catastropheD4Plus (Complex.ofReal 1) (Complex.ofReal (-(1 / 2))) 1 =
      catastropheD4Plus 1 (-(1 / 2 : ℂ)) 1 := by push_cast; rfl
  rw [← hcast]
  have nzIm : ∀ {z : ℂ}, z.im ≠ 0 → z ≠ 0 := fun h hz ↦ h (by simp [hz])
  obtain ⟨w, hw, hs2, hslo, hshi, hinv1, hinv2, hiff⟩ := catastropheD4Plus_zOne_ferrari_setup
    (x := 1) (y := -(1 / 2)) (wlo := 7 / 500) (whi := 3 / 200)
    (slo := 59 / 500) (shi := 123 / 1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  set s := Real.sqrt w
  set p := (w + 18 * (1 : ℝ) / 27 - (1 / 27) / s) / 2
  set q := (w + 18 * (1 : ℝ) / 27 + (1 / 27) / s) / 2
  have hp_eq : p = (w + 2 / 3 - (1 / 27) * (1 / s)) / 2 := by dsimp [p]; ring
  have hq_eq : q = (w + 2 / 3 + (1 / 27) * (1 / s)) / 2 := by dsimp [q]; ring
  have hp : (183 / 1000 : ℝ) < p ∧ p < (191 / 1000 : ℝ) :=
    ⟨by linarith [hw.1, hinv2, hp_eq], by linarith [hw.2, hinv1, hp_eq]⟩
  have hq : (49 / 100 : ℝ) < q ∧ q < (50 / 100 : ℝ) :=
    ⟨by linarith [hw.1, hinv1, hq_eq], by linarith [hw.2, hinv2, hq_eq]⟩
  obtain ⟨hωp, hωp2, hωq, hωq2, hinj, hcrit, hexh, hr0, hr1, hr2, hr3, hi0, hi1, hi2, hi3,
    hd0, hd1, hd2, hd3⟩ := catastropheD4Plus_zOne_four_cplx (by linarith only [hslo])
      (by nlinarith only [hs2, hw.2, hp.1]) (by nlinarith only [hs2, hw.2, hq.1]) hiff
  have hωp_b : (42 / 100 : ℝ) < Real.sqrt (p - s ^ 2 / 4) ∧
      Real.sqrt (p - s ^ 2 / 4) < (44 / 100 : ℝ) :=
    ⟨by nlinarith only [hωp, hωp2, hs2, hw.2, hp.1],
     by nlinarith only [hωp, hωp2, hs2, hw.1, hp.2]⟩
  have hωq_b : (69 / 100 : ℝ) < Real.sqrt (q - (-s) ^ 2 / 4) ∧
      Real.sqrt (q - (-s) ^ 2 / 4) < (71 / 100 : ℝ) :=
    ⟨by nlinarith only [hωq, hωq2, hs2, hw.2, hq.1],
     by nlinarith only [hωq, hωq2, hs2, hw.1, hq.2]⟩
  have hAp : (37 / 100 : ℝ) < p - s ^ 2 + 2 * (-(1 / 2)) * s + 1 / 3 ∧
      p - s ^ 2 + 2 * (-(1 / 2)) * s + 1 / 3 < (40 / 100 : ℝ) :=
    ⟨by linarith [hs2, hw.2, hshi, hp.1], by linarith [hs2, hw.1, hslo, hp.2]⟩
  have hAq : (92 / 100 : ℝ) < q - s ^ 2 - 2 * (-(1 / 2)) * s + 1 / 3 := by
    linarith [hs2, hw.2, hslo, hq.1]
  have hnd : ∀ i, IsNondegenerateHolomorphicSaddle
      (catastropheD4Plus (Complex.ofReal 1) (Complex.ofReal (-(1 / 2))) 1) _ := fun i ↦ by
    refine ⟨hcrit i, ?_⟩
    have hi : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
    rcases hi with rfl | rfl | rfl | rfl
    · exact nzIm (by rw [hd0]; nlinarith only [hs2, hw.1, hw.2, hp.1, hp.2, hωp])
    · exact nzIm (by rw [hd1]; nlinarith only [hs2, hw.1, hw.2, hp.1, hp.2, hωp])
    · exact nzIm (by rw [hd2]; nlinarith only [hs2, hw.1, hw.2, hq.1, hq.2, hωq])
    · exact nzIm (by rw [hd3]; nlinarith only [hs2, hw.1, hw.2, hq.1, hq.2, hωq])
  refine ⟨_, hinj, hnd, hexh,
    by rw [hr2, hr0]; nlinarith only [hAp.1, hAp.2, hAq, hωp_b.1, hωp_b.2, hωq_b.1],
    by rw [hr0]; nlinarith only [hAp.1, hωp],
    by rw [hr1]; nlinarith only [hAp.1, hωp],
    by rw [hr1, hr3]; nlinarith only [hAp.1, hAp.2, hAq, hωp_b.1, hωp_b.2, hωq_b.1],
    by rw [hr0, hr1], by rw [hr2, hr3], hi0.trans hi1.symm,
    by rw [hi1]; nlinarith only [hs2, hw.1, hw.2, hslo, hshi, hp.1, hp.2],
    by rw [hi3]; nlinarith only [hs2, hw.1, hw.2, hslo, hshi, hq.1, hq.2],
    hi2.trans hi3.symm⟩

end

end Papers.arxiv_2606_28271
