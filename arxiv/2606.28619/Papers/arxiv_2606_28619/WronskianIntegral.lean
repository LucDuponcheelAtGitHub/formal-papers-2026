module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Axel Schulze-Halberg, "Derivative of the
   Jacobi polynomials with respect to their order and applications to indefinite integration",
   arXiv:2606.28619 (v1), https://arxiv.org/abs/2606.28619. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Papers.arxiv_2606_28619.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Wronskian Integral Formula and Jacobi Liouville Gauge

Formalizes the general parametric Wronskian differentiation and indefinite integral identity
together with the Liouville Schrödinger gauge reduction of the Jacobi differential equation from
Section 3 of `arXiv:2606.28619v1` (`jac_par.tex`, lines 245–318).

## Main declarations

- `Papers.arxiv_2606_28619.deriv_paramWronskian_eq`: spatial derivative
  $\partial_x W_{\partial_\mu u, u}(x, \mu) = \partial_\mu V(x, \mu)\, u(x, \mu)^2$ for solutions
  of $u_{xx} + V(x, \mu) u = 0$.
- `Papers.arxiv_2606_28619.wronskian_integral_formula`: definite/indefinite integral identity
  $\int_{x_0}^x \partial_\mu V(t, \mu)\, u(t, \mu)^2\, dt =
  W_{\partial_\mu u, u}(x, \mu) - W_{\partial_\mu u, u}(x_0, \mu)$.
- `Papers.arxiv_2606_28619.hasDerivAt_jacobiOrderExt_x` and
  `Papers.arxiv_2606_28619.jacobiOrderExt_ode`: spatial derivative and second-order Jacobi ODE
  for `jacobiOrderExt`.
- `Papers.arxiv_2606_28619.deriv_jacobiSchrodingerSol_x`,
  `Papers.arxiv_2606_28619.deriv_jacobiSchrodingerSol_mu`,
  `Papers.arxiv_2606_28619.jacobiSchrodingerSol_ode`, and
  `Papers.arxiv_2606_28619.deriv_jacobiSchrodingerPotential_mu`: derivatives and Schrödinger
  equation for the Liouville gauge-transformed Jacobi solution and potential.

## Source correspondence

- `jac_par.tex` (`arXiv:2606.28619v1`, Section 3, lines 245–318):
  - Schrödinger equation (Equation (14)) and integral identity (Equation (15)) (lines 248–255).
  - Jacobi ODE (line 262) and Liouville gauge `u`, `V` (lines 267–286).
  - Wronskian components Equation (19) and Equation (20) (lines 296–312).

## Formalization Notes

- In `jac_par.tex` (Section 3, line 280), the numerator of the $4(x - 1)$ term in $V(x, \mu)$
  carries `-2\mu(1+a+b)-2\mu^2` instead of `+2\mu(1+a+b)+2\mu^2`.
- In `jac_par.tex` (Section 3, line 310), the first bracket in $\partial_x u$ has
  `(x^2 - 1)` instead of `(1 - x^2)`. `deriv_jacobiSchrodingerSol_x` uses the corrected factor
  `(1 - x^2)`.
-/

public section

namespace Papers.arxiv_2606_28619

open scoped BigOperators Nat Topology
open Filter Finset Real Hypergeometric MeasureTheory

/-! ### 1. General Wronskian Derivative and Indefinite Integral Formula -/

/-- Spatial derivative of the parametric Wronskian `paramWronskian u t μ` for a solution `u` of the
one-dimensional Schrödinger equation `u_{xx} + V(x, μ) u = 0`. -/
theorem deriv_paramWronskian_eq {u V : ℝ → ℝ → ℝ} {I J : Set ℝ} {x μ : ℝ}
    (hx : x ∈ I) (hJ : IsOpen J) (hμ : μ ∈ J)
    (hode : ∀ t ∈ I, ∀ ν ∈ J,
      deriv (fun r ↦ deriv (fun s ↦ u s ν) r) t + V t ν * u t ν = 0)
    (hu_x : DifferentiableAt ℝ (fun t ↦ u t μ) x)
    (hu_xx : DifferentiableAt ℝ (fun t ↦ deriv (fun s ↦ u s μ) t) x)
    (hu_μ : DifferentiableAt ℝ (fun ν ↦ u x ν) μ)
    (hu_μx : DifferentiableAt ℝ (fun t ↦ deriv (fun ν ↦ u t ν) μ) x)
    (hu_μxx : DifferentiableAt ℝ (fun t ↦ deriv (fun s ↦ deriv (fun ν ↦ u s ν) μ) t) x)
    (hu_xxμ : DifferentiableAt ℝ (fun ν ↦ deriv (fun t ↦ deriv (fun s ↦ u s ν) t) x) μ)
    (hV_μ : DifferentiableAt ℝ (fun ν ↦ V x ν) μ)
    (hmix : deriv (fun t ↦ deriv (fun s ↦ deriv (fun ν ↦ u s ν) μ) t) x =
      deriv (fun ν ↦ deriv (fun t ↦ deriv (fun s ↦ u s ν) t) x) μ) :
    deriv (fun t ↦ paramWronskian u t μ) x = deriv (fun ν ↦ V x ν) μ * (u x μ) ^ 2 := by
  have hW_deriv : HasDerivAt (fun t ↦ paramWronskian u t μ)
      (deriv (fun t ↦ deriv (fun ν ↦ u t ν) μ) x * deriv (fun s ↦ u s μ) x +
        deriv (fun ν ↦ u x ν) μ * deriv (fun t ↦ deriv (fun s ↦ u s μ) t) x -
        (deriv (fun t ↦ u t μ) x * deriv (fun s ↦ deriv (fun ν ↦ u s ν) μ) x +
          u x μ * deriv (fun t ↦ deriv (fun s ↦ deriv (fun ν ↦ u s ν) μ) t) x)) x := by
    have hfun : (fun t ↦ paramWronskian u t μ) = fun t ↦
        deriv (fun ν ↦ u t ν) μ * deriv (fun s ↦ u s μ) t -
          u t μ * deriv (fun s ↦ deriv (fun ν ↦ u s ν) μ) t := by
      ext t; exact paramWronskian_def u t μ
    rw [hfun]
    exact (hu_μx.hasDerivAt.fun_mul hu_xx.hasDerivAt).fun_sub
      (hu_x.hasDerivAt.fun_mul hu_μxx.hasDerivAt)
  have hode_ev : (fun ν ↦ deriv (fun t ↦ deriv (fun s ↦ u s ν) t) x + V x ν * u x ν) =ᶠ[𝓝 μ]
      0 := by
    filter_upwards [hJ.mem_nhds hμ] with ν hν
    exact hode x hx ν hν
  have hode_d_eq : deriv (fun ν ↦ deriv (fun t ↦ deriv (fun s ↦ u s ν) t) x) μ +
      (deriv (fun ν ↦ V x ν) μ * u x μ + V x μ * deriv (fun ν ↦ u x ν) μ) = 0 := by
    have hd := hu_xxμ.hasDerivAt.fun_add (hV_μ.hasDerivAt.fun_mul hu_μ.hasDerivAt)
    have h0 : deriv (fun ν ↦ deriv (fun t ↦ deriv (fun s ↦ u s ν) t) x + V x ν * u x ν) μ = 0 := by
      rw [hode_ev.deriv_eq]; exact deriv_const μ (0 : ℝ)
    rwa [hd.deriv] at h0
  have hode_xμ : deriv (fun t ↦ deriv (fun s ↦ u s μ) t) x + V x μ * u x μ = 0 :=
    hode x hx μ hμ
  rw [hW_deriv.deriv, hmix]
  linear_combination
    deriv (fun ν ↦ u x ν) μ * hode_xμ - u x μ * hode_d_eq

/-- Parametric Wronskian indefinite integral formula: on a convex open interval `I`,
`∫ t in x₀..x, deriv (fun ν ↦ V t ν) μ * (u t μ) ^ 2 =
  paramWronskian u x μ - paramWronskian u x₀ μ`. -/
theorem wronskian_integral_formula {u V : ℝ → ℝ → ℝ} {I J : Set ℝ} {x₀ x μ : ℝ}
    (hI : Convex ℝ I) (hx₀ : x₀ ∈ I) (hx : x ∈ I) (hJ : IsOpen J) (hμ : μ ∈ J)
    (hode : ∀ t ∈ I, ∀ ν ∈ J,
      deriv (fun r ↦ deriv (fun s ↦ u s ν) r) t + V t ν * u t ν = 0)
    (hu_x : ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ u s μ) t)
    (hu_xx : ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ u r μ) s) t)
    (hu_μ : ∀ t ∈ I, DifferentiableAt ℝ (fun ν ↦ u t ν) μ)
    (hu_μx : ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ deriv (fun ν ↦ u s ν) μ) t)
    (hu_μxx : ∀ t ∈ I, DifferentiableAt ℝ (fun s ↦ deriv (fun r ↦ deriv (fun ν ↦ u r ν) μ) s) t)
    (hu_xxμ : ∀ t ∈ I, DifferentiableAt ℝ (fun ν ↦ deriv (fun s ↦ deriv (fun r ↦ u r ν) s) t) μ)
    (hV_μ : ∀ t ∈ I, DifferentiableAt ℝ (fun ν ↦ V t ν) μ)
    (hmix : ∀ t ∈ I, deriv (fun s ↦ deriv (fun r ↦ deriv (fun ν ↦ u r ν) μ) s) t =
      deriv (fun ν ↦ deriv (fun s ↦ deriv (fun r ↦ u r ν) s) t) μ)
    (hint : ContinuousOn (fun t ↦ deriv (fun ν ↦ V t ν) μ * (u t μ) ^ 2) I) :
    ∫ t in x₀..x, deriv (fun ν ↦ V t ν) μ * (u t μ) ^ 2 =
      paramWronskian u x μ - paramWronskian u x₀ μ := by
  have hsub : Set.uIcc x₀ x ⊆ I := hI.ordConnected.uIcc_subset hx₀ hx
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t ↦ paramWronskian u t μ) (fun t ht ↦ ?_) ((hint.mono hsub).intervalIntegrable)
  have htI : t ∈ I := hsub ht
  have hdiff : DifferentiableAt ℝ (fun s ↦ paramWronskian u s μ) t := by
    have hfun : (fun s ↦ paramWronskian u s μ) = fun s ↦
        deriv (fun ν ↦ u s ν) μ * deriv (fun r ↦ u r μ) s -
          u s μ * deriv (fun r ↦ deriv (fun ν ↦ u r ν) μ) s := by
      ext s; exact paramWronskian_def u s μ
    rw [hfun]
    exact ((hu_μx t htI).fun_mul (hu_xx t htI)).fun_sub ((hu_x t htI).fun_mul (hu_μxx t htI))
  have hd := hdiff.hasDerivAt
  rw [deriv_paramWronskian_eq htI hJ hμ hode (hu_x t htI) (hu_xx t htI) (hu_μ t htI)
    (hu_μx t htI) (hu_μxx t htI) (hu_xxμ t htI) (hV_μ t htI) (hmix t htI)] at hd
  exact hd

/-! ### 2. Spatial Derivatives and ODE of `jacobiOrderExt` -/

private lemma abs_one_sub_div_two_lt_one {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 3) :
    |(1 - x) / 2| < 1 := by
  rw [abs_lt]
  constructor <;> linarith [hx.1, hx.2]

private lemma shifted_avoid_neg_natCast {c : ℝ} (hc : ∀ m : ℕ, c ≠ -(m : ℝ)) (k : ℕ) :
    ∀ m : ℕ, (c + (k : ℝ)) ≠ -(m : ℝ) := by
  intro m h
  apply hc (k + m)
  push_cast
  linarith

/-- Spatial derivative of the real-order Jacobi extension `jacobiOrderExt a b μ x` on `(-1, 3)`. -/
theorem hasDerivAt_jacobiOrderExt_x (a b μ : ℝ) (ha : ∀ m : ℕ, a + 1 ≠ -(m : ℝ))
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 3) :
    HasDerivAt (fun t ↦ jacobiOrderExt a b μ t)
      ((a + b + μ + 1) / 2 * jacobiOrderExt (a + 1) (b + 1) (μ - 1) x) x := by
  have hz : ‖(1 - x) / 2‖ < 1 := by
    rw [Real.norm_eq_abs]
    exact abs_one_sub_div_two_lt_one hx
  have hc : ∀ m : ℕ, (a + 1) + (m : ℝ) ≠ 0 := fun m h ↦ ha m (by linarith)
  have hF : HasDerivAt (ordinaryHypergeometric (-μ) (a + b + μ + 1) (a + 1))
      ((-μ) * (a + b + μ + 1) / (a + 1) *
        ordinaryHypergeometric (-μ + 1) (a + b + μ + 2) (a + 2) ((1 - x) / 2))
      ((1 - x) / 2) := by
    simpa only [add_assoc, one_add_one_eq_two] using
      hasDerivAt_ordinaryHypergeometric (-μ) (a + b + μ + 1) hc hz
  have hlin : HasDerivAt (fun t : ℝ ↦ (1 - t) / 2) (-(1 / 2)) x := by
    simpa using (((hasDerivAt_id x).const_sub (1 : ℝ)).div_const (2 : ℝ)).congr_deriv (by ring)
  have hcomp := (hF.comp x hlin).const_mul
    (Real.Gamma (a + μ + 1) / (Real.Gamma (μ + 1) * Real.Gamma (a + 1)))
  have hfun : (fun t ↦ jacobiOrderExt a b μ t) = fun t ↦
      Real.Gamma (a + μ + 1) / (Real.Gamma (μ + 1) * Real.Gamma (a + 1)) *
        ordinaryHypergeometric (-μ) (a + b + μ + 1) (a + 1) ((1 - t) / 2) := by
    ext t; exact jacobiOrderExt_def a b μ t
  rw [hfun]
  refine hcomp.congr_deriv ?_
  rw [jacobiOrderExt_def]
  have harg1 : -(μ - 1) = -μ + 1 := by ring
  have harg2 : (a + 1) + (b + 1) + (μ - 1) + 1 = a + b + μ + 2 := by ring
  have harg3 : (a + 1) + 1 = a + 2 := by ring
  have harg4 : (a + 1) + (μ - 1) + 1 = a + μ + 1 := by ring
  have harg5 : (μ - 1) + 1 = μ := by ring
  rw [harg1, harg2, harg3, harg4, harg5]
  rcases eq_or_ne μ 0 with rfl | hμ0
  · simp
  · have ha1 : a + 1 ≠ 0 := by simpa using ha 0
    have hGa : Real.Gamma (a + 2) = (a + 1) * Real.Gamma (a + 1) := by
      rw [← harg3]; exact Real.Gamma_add_one ha1
    have hGμ : Real.Gamma (μ + 1) = μ * Real.Gamma μ := Real.Gamma_add_one hμ0
    rw [hGa, hGμ]
    rcases eq_or_ne (Real.Gamma μ) 0 with hG0 | hGne
    · simp [hG0]
    · rcases eq_or_ne (Real.Gamma (a + 1)) 0 with hGa0 | hGane
      · simp [hGa0]
      · field_simp [hμ0, ha1, hGne, hGane]

/-- Second-order Jacobi differential equation satisfied by `jacobiOrderExt a b μ` on `(-1, 3)`. -/
theorem jacobiOrderExt_ode (a b μ : ℝ) (ha : ∀ m : ℕ, a + 1 ≠ -(m : ℝ))
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 3) :
    (1 - x ^ 2) * deriv (fun t ↦ deriv (fun s ↦ jacobiOrderExt a b μ s) t) x +
      (b - a - (a + b + 2) * x) * deriv (fun t ↦ jacobiOrderExt a b μ t) x +
      μ * (μ + a + b + 1) * jacobiOrderExt a b μ x = 0 := by
  have hd1 : ∀ t ∈ Set.Ioo (-1 : ℝ) 3, deriv (fun s ↦ jacobiOrderExt a b μ s) t =
      (a + b + μ + 1) / 2 * jacobiOrderExt (a + 1) (b + 1) (μ - 1) t := fun t ht ↦
    (hasDerivAt_jacobiOrderExt_x a b μ ha ht).deriv
  have hd1_ev : (fun t ↦ deriv (fun s ↦ jacobiOrderExt a b μ s) t) =ᶠ[𝓝 x]
      fun t ↦ (a + b + μ + 1) / 2 * jacobiOrderExt (a + 1) (b + 1) (μ - 1) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht; exact hd1 t ht
  have ha1 : ∀ m : ℕ, (a + 1) + 1 ≠ -(m : ℝ) := by
    simpa [add_assoc, one_add_one_eq_two] using shifted_avoid_neg_natCast ha 1
  have hd2 : deriv (fun t ↦ deriv (fun s ↦ jacobiOrderExt a b μ s) t) x =
      (a + b + μ + 1) / 2 * ((a + b + μ + 2) / 2 *
        jacobiOrderExt (a + 2) (b + 2) (μ - 2) x) := by
    rw [hd1_ev.deriv_eq]
    have hstep := (hasDerivAt_jacobiOrderExt_x (a + 1) (b + 1) (μ - 1) ha1 hx).const_mul
      ((a + b + μ + 1) / 2)
    rw [hstep.deriv, show a + 1 + (b + 1) + (μ - 1) + 1 = a + b + μ + 2 by ring,
      show a + 1 + 1 = a + 2 by ring, show b + 1 + 1 = b + 2 by ring,
      show μ - 1 - 1 = μ - 2 by ring]
  rw [hd2, hd1 x hx, jacobiOrderExt_def a b μ x, jacobiOrderExt_def (a + 1) (b + 1) (μ - 1) x,
    jacobiOrderExt_def (a + 2) (b + 2) (μ - 2) x]
  have hz : ‖(1 - x) / 2‖ < 1 := by rw [Real.norm_eq_abs]; exact abs_one_sub_div_two_lt_one hx
  have hc : ∀ m : ℕ, (a + 1) + (m : ℝ) ≠ 0 := fun m h ↦ ha m (by linarith)
  have hc1 : ∀ m : ℕ, (a + 2) + (m : ℝ) ≠ 0 := fun m h ↦ ha1 m (by linarith)
  have hF_ode := ordinaryHypergeometric_ode (-μ) (a + b + μ + 1) hc hz
  have hF1_ev : deriv (ordinaryHypergeometric (-μ) (a + b + μ + 1) (a + 1)) =ᶠ[𝓝 ((1 - x) / 2)]
      fun z ↦ (-μ) * (a + b + μ + 1) / (a + 1) *
        ordinaryHypergeometric (-μ + 1) (a + b + μ + 2) (a + 2) z := by
    have hmem : (1 - x) / 2 ∈ Metric.ball (0 : ℝ) 1 := by
      simpa [Metric.mem_ball, dist_zero_right] using hz
    filter_upwards [Metric.isOpen_ball.mem_nhds hmem] with z hz'
    rw [Metric.mem_ball, dist_zero_right] at hz'
    simpa only [add_assoc, one_add_one_eq_two] using
      deriv_ordinaryHypergeometric (-μ) (a + b + μ + 1) hc hz'
  have hF1 : deriv (ordinaryHypergeometric (-μ) (a + b + μ + 1) (a + 1)) ((1 - x) / 2) =
      (-μ) * (a + b + μ + 1) / (a + 1) *
        ordinaryHypergeometric (-μ + 1) (a + b + μ + 2) (a + 2) ((1 - x) / 2) := by
    simpa only [add_assoc, one_add_one_eq_two] using
      deriv_ordinaryHypergeometric (-μ) (a + b + μ + 1) hc hz
  have hF2 : deriv (deriv (ordinaryHypergeometric (-μ) (a + b + μ + 1) (a + 1))) ((1 - x) / 2) =
      (-μ) * (a + b + μ + 1) / (a + 1) *
        ((-μ + 1) * (a + b + μ + 2) / (a + 2) *
          ordinaryHypergeometric (-μ + 2) (a + b + μ + 3) (a + 3) ((1 - x) / 2)) := by
    rw [hF1_ev.deriv_eq]
    have hd := (hasDerivAt_ordinaryHypergeometric (-μ + 1) (a + b + μ + 2) hc1 hz).const_mul
      ((-μ) * (a + b + μ + 1) / (a + 1))
    rw [hd.deriv]; congr 2; ring_nf
  rw [hF2, hF1] at hF_ode
  set F0 := ordinaryHypergeometric (-μ) (a + b + μ + 1) (a + 1) ((1 - x) / 2)
  set F1 := ordinaryHypergeometric (-μ + 1) (a + b + μ + 2) (a + 2) ((1 - x) / 2)
  set F2 := ordinaryHypergeometric (-μ + 2) (a + b + μ + 3) (a + 3) ((1 - x) / 2)
  have harg1 : -(μ - 1) = -μ + 1 := by ring
  have harg2 : (a + 1) + (b + 1) + (μ - 1) + 1 = a + b + μ + 2 := by ring
  have harg3 : (a + 1) + 1 = a + 2 := by ring
  have harg4 : (a + 1) + (μ - 1) + 1 = a + μ + 1 := by ring
  have harg5 : (μ - 1) + 1 = μ := by ring
  have harg6 : -(μ - 2) = -μ + 2 := by ring
  have harg7 : (a + 2) + (b + 2) + (μ - 2) + 1 = a + b + μ + 3 := by ring
  have harg8 : (a + 2) + 1 = a + 3 := by ring
  have harg9 : (a + 2) + (μ - 2) + 1 = a + μ + 1 := by ring
  have harg10 : (μ - 2) + 1 = μ - 1 := by ring
  rw [harg1, harg2, harg3, harg4, harg5, harg6, harg7, harg8, harg9, harg10]
  have ha1_ne : a + 1 ≠ 0 := by simpa using ha 0
  have ha2_ne : a + 2 ≠ 0 := by rw [← harg3]; simpa using ha1 0
  have hGa2 : Real.Gamma (a + 2) = (a + 1) * Real.Gamma (a + 1) := by
    rw [← harg3]; exact Real.Gamma_add_one ha1_ne
  have hGa3 : Real.Gamma (a + 3) = (a + 2) * ((a + 1) * Real.Gamma (a + 1)) := by
    rw [← harg8, Real.Gamma_add_one ha2_ne, hGa2]
  have hGm1 : Real.Gamma (-1) = 0 := by
    have h := Real.Gamma_add_one (by norm_num : (-1 : ℝ) ≠ 0); norm_num at h; linarith
  rcases eq_or_ne μ 0 with rfl | hμ0
  · norm_num [hGm1]
  rcases eq_or_ne (μ - 1) 0 with hμ1 | hμ1
  · have hμ_eq : μ = 1 := sub_eq_zero.mp hμ1
    subst hμ_eq
    have hG21 : Real.Gamma (1 - 1) = 0 := by norm_num
    have hG11 : Real.Gamma 1 = 1 := by norm_num
    have hG12 : Real.Gamma ((1 : ℝ) + 1) = 1 := by norm_num
    have hGa11 : Real.Gamma (a + 1 + 1) = (a + 1) * Real.Gamma (a + 1) := by
      rw [show a + 1 + 1 = a + 2 by ring]; exact hGa2
    rw [hG21, hG11, hG12, hGa11, hGa2]
    rcases eq_or_ne (Real.Gamma (a + 1)) 0 with hGa0 | hGane
    · simp [hGa0]
    · have hF_ode' : (a + 1 - (-1 + (a + b + 1 + 1) + 1) * ((1 - x) / 2)) *
          (-1 * (a + b + 1 + 1) / (a + 1) * F1) - -1 * (a + b + 1 + 1) * F0 = 0 := by
        simpa [show (-1 : ℝ) + 1 = 0 by norm_num] using hF_ode
      have hfold1 : ordinaryHypergeometric (-1 + 1) (a + b + 1 + 2) (a + 2) ((1 - x) / 2) = F1 :=
        rfl
      rw [hfold1]
      field_simp [ha1_ne, hGane] at hF_ode' ⊢
      linear_combination 2 * hF_ode'
  · have hGμ : Real.Gamma μ = (μ - 1) * Real.Gamma (μ - 1) := by
      have h := Real.Gamma_add_one hμ1; rwa [sub_add_cancel] at h
    have hGμ1 : Real.Gamma (μ + 1) = μ * ((μ - 1) * Real.Gamma (μ - 1)) := by
      rw [Real.Gamma_add_one hμ0, hGμ]
    rw [hGa2, hGa3, hGμ1, hGμ]
    rcases eq_or_ne (Real.Gamma (μ - 1)) 0 with hG0 | hGne
    · simp [hG0]
    · rcases eq_or_ne (Real.Gamma (a + 1)) 0 with hGa0 | hGane
      · simp [hGa0]
      · have hfold1 : ordinaryHypergeometric (-μ + 1) (a + b + μ + 2) (a + 2) ((1 - x) / 2) = F1 :=
          rfl
        have hfold2 : ordinaryHypergeometric (-μ + 2) (a + b + μ + 3) (a + 3) ((1 - x) / 2) = F2 :=
          rfl
        rw [hfold1, hfold2]
        apply mul_left_cancel₀ hμ0
        rw [mul_zero]
        field_simp [hμ0, hμ1, ha1_ne, ha2_ne, hGne, hGane] at hF_ode ⊢
        linear_combination Real.Gamma (a + μ + 1) * hF_ode

/-! ### 3. Liouville Gauge Transformation and Potential Derivative -/

private lemma jacobiWeight_factor_split {y : ℝ} (hy : y ≠ 0) (c : ℝ) :
    y ^ ((c + 1) / 2) = y ^ ((c - 1) / 2) * y := by
  rw [show (c + 1) / 2 = (c - 1) / 2 + 1 by ring, Real.rpow_add_one hy]

private lemma hasDerivAt_jacobiWeight_half (a b : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) ^ ((a + 1) / 2) * (1 + t) ^ ((b + 1) / 2))
      ((1 / 2) * (1 - x) ^ ((a - 1) / 2) * (1 + x) ^ ((b - 1) / 2) *
        (-(a + 1) * (1 + x) + (b + 1) * (1 - x))) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ ((a + 1) / 2))
      (-((a + 1) / 2) * (1 - x) ^ ((a - 1) / 2)) x := by
    have h := (Real.hasDerivAt_rpow_const (p := (a + 1) / 2) (Or.inl h1x.ne')).comp x
      ((hasDerivAt_id x).const_sub (1 : ℝ))
    refine h.congr_deriv ?_
    rw [show (a + 1) / 2 - 1 = (a - 1) / 2 by ring]
    ring
  have hd2 : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ ((b + 1) / 2))
      (((b + 1) / 2) * (1 + x) ^ ((b - 1) / 2)) x := by
    have h := (Real.hasDerivAt_rpow_const (p := (b + 1) / 2) (Or.inl hx1.ne')).comp x
      ((hasDerivAt_id x).const_add (1 : ℝ))
    refine h.congr_deriv ?_
    rw [show (b + 1) / 2 - 1 = (b - 1) / 2 by ring]
    ring
  refine (hd1.mul hd2).congr_deriv ?_
  rw [jacobiWeight_factor_split h1x.ne' a, jacobiWeight_factor_split hx1.ne' b]
  ring

private lemma hasDerivAt_jacobiWeight_half_log (a b : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (fun t : ℝ ↦ (1 - t) ^ ((a + 1) / 2) * (1 + t) ^ ((b + 1) / 2))
      ((-(a + 1) / (2 * (1 - x)) + (b + 1) / (2 * (1 + x))) *
        ((1 - x) ^ ((a + 1) / 2) * (1 + x) ^ ((b + 1) / 2))) x := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  refine (hasDerivAt_jacobiWeight_half a b hx).congr_deriv ?_
  rw [jacobiWeight_factor_split h1x.ne' a, jacobiWeight_factor_split hx1.ne' b]
  field_simp [h1x.ne', hx1.ne']

/-- Spatial derivative (Equation (20), with corrected `(1 - x ^ 2)` factor) of the Liouville
gauge-transformed Jacobi wavefunction `jacobiSchrodingerSol a b μ` on `(-1, 1)`. -/
theorem deriv_jacobiSchrodingerSol_x (a b μ : ℝ) (ha : ∀ m : ℕ, a + 1 ≠ -(m : ℝ))
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (fun t ↦ jacobiSchrodingerSol a b μ t) x =
      (1 / 2) * (1 - x) ^ ((a - 1) / 2) * (1 + x) ^ ((b - 1) / 2) *
        ((1 + a + b + μ) * (1 - x ^ 2) * jacobiOrderExt (a + 1) (b + 1) (μ - 1) x -
          (a - b + (2 + a + b) * x) * jacobiOrderExt a b μ x) := by
  have hx' : x ∈ Set.Ioo (-1 : ℝ) 3 := ⟨hx.1, lt_trans hx.2 (by norm_num)⟩
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  have hw := hasDerivAt_jacobiWeight_half a b hx
  have hy := hasDerivAt_jacobiOrderExt_x a b μ ha hx'
  have hfun : (fun t ↦ jacobiSchrodingerSol a b μ t) = fun t ↦
      ((1 - t) ^ ((a + 1) / 2) * (1 + t) ^ ((b + 1) / 2)) * jacobiOrderExt a b μ t := by
    ext t; exact jacobiSchrodingerSol_def a b μ t
  rw [hfun, (hw.fun_mul hy).deriv, jacobiWeight_factor_split h1x.ne' a,
    jacobiWeight_factor_split hx1.ne' b]
  ring

/-- Parameter derivative (Equation (19)) of `jacobiSchrodingerSol a b ν x` with respect to `ν`. -/
theorem deriv_jacobiSchrodingerSol_mu (a b μ x : ℝ) :
    deriv (fun ν ↦ jacobiSchrodingerSol a b ν x) μ =
      (1 - x) ^ ((a + 1) / 2) * (1 + x) ^ ((b + 1) / 2) *
        deriv (fun ν ↦ jacobiOrderExt a b ν x) μ := by
  have hfun : (fun ν ↦ jacobiSchrodingerSol a b ν x) = fun ν ↦
      ((1 - x) ^ ((a + 1) / 2) * (1 + x) ^ ((b + 1) / 2)) * jacobiOrderExt a b ν x := by
    ext ν; exact jacobiSchrodingerSol_def a b ν x
  rw [hfun, deriv_const_mul_field]

/-- Liouville gauge Schrödinger equation `u_{xx} + V(x, μ) u = 0` satisfied by
`jacobiSchrodingerSol` and `jacobiSchrodingerPotential` on `(-1, 1)`. -/
theorem jacobiSchrodingerSol_ode (a b μ : ℝ) (ha : ∀ m : ℕ, a + 1 ≠ -(m : ℝ))
    {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) 1) :
    deriv (fun t ↦ deriv (fun s ↦ jacobiSchrodingerSol a b μ s) t) x +
      jacobiSchrodingerPotential a b μ x * jacobiSchrodingerSol a b μ x = 0 := by
  have hx' : x ∈ Set.Ioo (-1 : ℝ) 3 := ⟨hx.1, lt_trans hx.2 (by norm_num)⟩
  have h1x : 0 < 1 - x := sub_pos.mpr hx.2
  have hx1 : 0 < 1 + x := by linarith [hx.1]
  have hx_ne1 : x - 1 ≠ 0 := by linarith
  have hx_ne_neg1 : x + 1 ≠ 0 := by linarith
  have h1x2_ne : 1 - x ^ 2 ≠ 0 := by nlinarith
  set w : ℝ → ℝ := fun t ↦ (1 - t) ^ ((a + 1) / 2) * (1 + t) ^ ((b + 1) / 2)
  set y : ℝ → ℝ := fun t ↦ jacobiOrderExt a b μ t
  have hw_ev : ∀ᶠ t in 𝓝 x, HasDerivAt w
      ((-(a + 1) / (2 * (1 - t)) + (b + 1) / (2 * (1 + t))) * w t) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with t ht
    exact hasDerivAt_jacobiWeight_half_log a b ht
  have hy_ev : ∀ᶠ t in 𝓝 x, HasDerivAt y (deriv y t) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx'] with t ht
    exact (hasDerivAt_jacobiOrderExt_x a b μ ha ht).differentiableAt.hasDerivAt
  have hu_ev : (fun t ↦ deriv (fun s ↦ jacobiSchrodingerSol a b μ s) t) =ᶠ[𝓝 x]
      fun t ↦ (-(a + 1) / (2 * (1 - t)) + (b + 1) / (2 * (1 + t))) * w t * y t +
        w t * deriv y t := by
    filter_upwards [hw_ev, hy_ev] with t hwt hyt
    have hfun : (fun s ↦ jacobiSchrodingerSol a b μ s) = fun s ↦ w s * y s := by
      ext s; exact jacobiSchrodingerSol_def a b μ s
    rw [hfun]
    exact (hwt.mul hyt).deriv
  have hphi : HasDerivAt (fun t ↦ -(a + 1) / (2 * (1 - t)) + (b + 1) / (2 * (1 + t)))
      (-(a + 1) / (2 * (1 - x) ^ 2) - (b + 1) / (2 * (1 + x) ^ 2)) x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ 2 * (1 - t)) (-2) x := by
      simpa using (((hasDerivAt_id x).const_sub (1 : ℝ)).const_mul (2 : ℝ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ 2 * (1 + t)) 2 x := by
      simpa using (((hasDerivAt_id x).const_add (1 : ℝ)).const_mul (2 : ℝ)).congr_deriv (by ring)
    refine (((h1.inv (mul_ne_zero two_ne_zero h1x.ne')).const_mul (-(a + 1))).add
      ((h2.inv (mul_ne_zero two_ne_zero hx1.ne')).const_mul (b + 1))).congr_deriv ?_
    simp only [div_eq_mul_inv]; field_simp [h1x.ne', hx1.ne']; ring
  have ha1 : ∀ m : ℕ, (a + 1) + 1 ≠ -(m : ℝ) := by
    simpa [add_assoc, one_add_one_eq_two] using shifted_avoid_neg_natCast ha 1
  have hy1_ev : deriv y =ᶠ[𝓝 x]
      fun t ↦ (a + b + μ + 1) / 2 * jacobiOrderExt (a + 1) (b + 1) (μ - 1) t := by
    filter_upwards [isOpen_Ioo.mem_nhds hx'] with t ht
    exact (hasDerivAt_jacobiOrderExt_x a b μ ha ht).deriv
  have hy2 : HasDerivAt (deriv y) (deriv (deriv y) x) x := by
    have hd : DifferentiableAt ℝ (deriv y) x := by
      rw [hy1_ev.differentiableAt_iff]
      exact ((hasDerivAt_jacobiOrderExt_x (a + 1) (b + 1) (μ - 1) ha1 hx').const_mul
        _).differentiableAt
    exact hd.hasDerivAt
  have hprod_deriv := ((hphi.fun_mul hw_ev.self_of_nhds).fun_mul hy_ev.self_of_nhds).fun_add
    (hw_ev.self_of_nhds.fun_mul hy2)
  rw [hu_ev.deriv_eq, hprod_deriv.deriv, jacobiSchrodingerPotential_def, jacobiSchrodingerSol_def]
  have hy_ode := jacobiOrderExt_ode a b μ ha hx'
  change (1 - x ^ 2) * deriv (deriv y) x + (b - a - (a + b + 2) * x) * deriv y x +
    μ * (μ + a + b + 1) * y x = 0 at hy_ode
  change _ + _ * (w x * y x) = 0
  have hy2_eq : deriv (deriv y) x =
      -((b - a - (a + b + 2) * x) * deriv y x + μ * (μ + a + b + 1) * y x) / (1 - x ^ 2) := by
    rw [eq_div_iff h1x2_ne]; linear_combination hy_ode
  rw [hy2_eq]
  field_simp [h1x.ne', hx1.ne', hx_ne1, hx_ne_neg1, h1x2_ne]
  ring

/-- Derivative of the Schrödinger potential `jacobiSchrodingerPotential a b ν x` with respect to
the order parameter `ν` at `ν = μ` (`HasDerivAt` form). -/
theorem hasDerivAt_jacobiSchrodingerPotential_mu (a b μ : ℝ)
    {x : ℝ} (hx1 : x ≠ 1) (hx2 : x ≠ -1) :
    HasDerivAt (fun ν ↦ jacobiSchrodingerPotential a b ν x)
      ((1 + a + b + 2 * μ) / (1 - x ^ 2)) μ := by
  have hx_sub : x - 1 ≠ 0 := sub_ne_zero.mpr hx1
  have hx_add : x + 1 ≠ 0 := by intro h; exact hx2 (by linarith)
  have h1x2 : 1 - x ^ 2 ≠ 0 := by
    have : (1 - x) * (1 + x) ≠ 0 :=
      mul_ne_zero (by intro h; exact hx1 (by linarith)) (by intro h; exact hx2 (by linarith))
    intro h; apply this; linear_combination h
  have hpoly : HasDerivAt (fun ν : ℝ ↦ 2 * ν * (1 + a + b) + 2 * ν ^ 2)
      (2 * (1 + a + b) + 2 * (2 * μ)) μ := by
    have h1 : HasDerivAt (fun ν : ℝ ↦ 2 * ν * (1 + a + b)) (2 * (1 + a + b)) μ := by
      simpa using ((hasDerivAt_id μ).const_mul (2 : ℝ)).mul_const (1 + a + b)
    have h2 : HasDerivAt (fun ν : ℝ ↦ 2 * ν ^ 2) (2 * (2 * μ)) μ := by
      simpa using (hasDerivAt_pow 2 μ).const_mul (2 : ℝ)
    exact h1.add h2
  have hfun : (fun ν ↦ jacobiSchrodingerPotential a b ν x) = fun ν ↦
      (1 - a ^ 2) / (4 * (x - 1) ^ 2) + (1 - b ^ 2) / (4 * (1 + x) ^ 2) -
        ((1 + a) * (1 + b) + (2 * ν * (1 + a + b) + 2 * ν ^ 2)) / (4 * (x - 1)) +
        ((a + 1) * (b + 1) + (2 * ν * (1 + a + b) + 2 * ν ^ 2)) / (4 * (x + 1)) := by
    ext ν; rw [jacobiSchrodingerPotential_def]; ring
  rw [hfun]
  refine (((hasDerivAt_const μ _).fun_sub ((hpoly.const_add _).div_const _)).fun_add
    ((hpoly.const_add _).div_const _)).congr_deriv ?_
  field_simp [hx_sub, hx_add, h1x2]
  ring

/-- Derivative of the Schrödinger potential `jacobiSchrodingerPotential a b ν x` with respect to
the order parameter `ν` at `ν = μ`. -/
theorem deriv_jacobiSchrodingerPotential_mu (a b μ : ℝ) {x : ℝ} (hx1 : x ≠ 1) (hx2 : x ≠ -1) :
    deriv (fun ν ↦ jacobiSchrodingerPotential a b ν x) μ =
      (1 + a + b + 2 * μ) / (1 - x ^ 2) :=
  (hasDerivAt_jacobiSchrodingerPotential_mu a b μ hx1 hx2).deriv

end Papers.arxiv_2606_28619
