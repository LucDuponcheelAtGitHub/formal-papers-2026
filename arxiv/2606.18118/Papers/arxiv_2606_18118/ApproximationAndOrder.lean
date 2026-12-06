module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolae Suciu, "Programming with Chebfun.
   Case study: Richards equation", arXiv:2606.18118, https://arxiv.org/abs/2606.18118. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.BoundedVariationRates
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.JacksonRates
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.LebesgueConstant
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevRates.ZeroLebesgue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Orthogonality

import PaperLib.Analysis.Approximation.Jackson.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Chebyshev Approximation Rates, Bernstein-Ellipse Analyticity, and C-Order Convergence

This module formalizes the approximation-theoretic results and $C$-order convergence classification
from Section 1 (Introduction, lines 86--119) of Nicolae Suciu, *"Programming with Chebfun.
Case study: Richards equation"*, `arXiv:2606.18118v3`, under standard Lean axioms:

1. **Chebyshev series, algebraic Clenshaw--Curtis rates, and Bernstein-ellipse analyticity**:
   - Normalized Chebyshev coefficients `chebyshevSeriesCoeff`, closed-form weighted inner-product
     formulas wrt `Polynomial.Chebyshev.measureT`, uniqueness of uniformly convergent Chebyshev
     series on $[-1, 1]$, and unique absolutely/uniformly convergent Chebyshev series for Lipschitz
     functions on $[-1, 1]$.
   - Algebraic Clenshaw--Curtis rates $\mathcal{O}(n^{-\nu})$ for $\nu$-times differentiable
     functions with bounded-variation $\nu$-th derivative (`nu = 1` covering Lipschitz functions)
     and Hölder rates on $C^{m,\alpha}([-1, 1])$.
   - Direct and inverse Bernstein-ellipse theorems: holomorphic boundedness on
     `Complex.bernsteinEllipse ρ` ($\rho > 1$) implies $\mathcal{O}(\rho^{-n})$ Clenshaw--Curtis
     decay (`geometric_clenshawCurtis_rate_of_bernsteinEllipse`), conversely $\mathcal{O}(C^{-n})$
     ($C > 1$) polynomial or Clenshaw--Curtis decay implies bounded holomorphic extension to every
     `Complex.bernsteinEllipse ρ` with $1 < \rho < C$
     (`bernsteinEllipse_of_geometric_bestUniformError`,
     `bernsteinEllipse_of_geometric_clenshawCurtis`), yielding the exact `"if and only if"`
     characterization `exists_geometric_clenshawCurtis_iff_bernsteinEllipse`, and instantiated on
     the Runge function $f(x) = (1 + 25 x^2)^{-1}$ (`exists_geometric_clenshawCurtis_runge`).
2. **Geometric mesh refinement and classical $C$-order classification**:
   - Geometric mesh refinement $h_n = h_0 r^{-n}$ ($r > 1$) recasting algebraic discretization
     errors $|e_n| \le K h_n^\alpha$ as $K h_0^\alpha C^{-n}$ with $C = r^\alpha > 1$.
   - Classical $C$-order `HasCOrder`, exact ratio identity for $e_s = C^{-s}$, sharp trichotomy for
     $p = 1$, $p > 1$, and $p < 1$ when $C > 1$, characterization of $Q_1 = C^{-1} < 1$
     (`hasCOrder_geomError_one_and_lt_one_iff`), and sharpness witnesses at $C = 1$ and $C = 1 / 2$.

For Section 1's nonlinear two-point BVP formulation, Fréchet Newton linearization, stopping
criteria, and Birkisson--Driscoll benchmark (lines 121--151), see
`Papers.arxiv_2606_18118.NonlinearBVP`.

## Main declarations

* `Papers.arxiv_2606_18118.chebyshevSeriesCoeff`,
  `Papers.arxiv_2606_18118.chebyshevSeriesCoeff_zero_eq_integral_measureT`,
  `Papers.arxiv_2606_18118.chebyshevSeriesCoeff_eq_integral_measureT`,
  `Papers.arxiv_2606_18118.eq_chebyshevSeriesCoeff_of_hasSum`,
  `Papers.arxiv_2606_18118.existsUnique_chebyshevSeries_of_lipschitzOnWith`
* `Papers.arxiv_2606_18118.algebraic_clenshawCurtis_rate_of_boundedVariation`,
  `Papers.arxiv_2606_18118.algebraic_clenshawCurtis_rate_of_holder`,
  `Papers.arxiv_2606_18118.geometric_clenshawCurtis_rate_of_bernsteinEllipse`,
  `Papers.arxiv_2606_18118.bernsteinEllipse_of_geometric_bestUniformError`,
  `Papers.arxiv_2606_18118.bernsteinEllipse_of_geometric_clenshawCurtis`,
  `Papers.arxiv_2606_18118.exists_geometric_clenshawCurtis_iff_bernsteinEllipse`
* `Papers.arxiv_2606_18118.rungeFun`, `Papers.arxiv_2606_18118.rungeContinuousMap`,
  `Papers.arxiv_2606_18118.complexRungeFun`,
  `Papers.arxiv_2606_18118.one_add_twentyFive_mul_sq_ne_zero_of_norm_im_lt`,
  `Papers.arxiv_2606_18118.exists_geometric_clenshawCurtis_runge_of_lt`,
  `Papers.arxiv_2606_18118.exists_geometric_clenshawCurtis_runge`
* `Papers.arxiv_2606_18118.refinedMesh`, `Papers.arxiv_2606_18118.geomError`,
  `Papers.arxiv_2606_18118.discretization_error_geometric_recast`,
  `Papers.arxiv_2606_18118.HasCOrder`, `Papers.arxiv_2606_18118.geomError_ratio_rpow`,
  `Papers.arxiv_2606_18118.hasCOrder_geomError_one`,
  `Papers.arxiv_2606_18118.tendsto_geomError_ratio_atTop_of_one_lt`,
  `Papers.arxiv_2606_18118.tendsto_geomError_ratio_zero_of_lt_one`,
  `Papers.arxiv_2606_18118.exists_pos_tendsto_geomError_ratio_iff`,
  `Papers.arxiv_2606_18118.hasCOrder_geomError_one_and_lt_one_iff`,
  `Papers.arxiv_2606_18118.hasCOrder_geomError_base_one`,
  `Papers.arxiv_2606_18118.hasCOrder_geomError_base_half`

## Source correspondence

`ProgammingChebfun_v3.tex`, Section 1 (Introduction, lines 86--119):
* Lines 92--93: `chebyshevSeriesCoeff`, `chebyshevSeriesCoeff_zero_eq_integral_measureT`,
  `chebyshevSeriesCoeff_eq_integral_measureT`, `eq_chebyshevSeriesCoeff_of_hasSum`,
  `existsUnique_chebyshevSeries_of_lipschitzOnWith`.
* Lines 95--99:
  `algebraic_clenshawCurtis_rate_of_boundedVariation`, `algebraic_clenshawCurtis_rate_of_holder`,
  `geometric_clenshawCurtis_rate_of_bernsteinEllipse`,
  `bernsteinEllipse_of_geometric_bestUniformError`,
  `bernsteinEllipse_of_geometric_clenshawCurtis`,
  `exists_geometric_clenshawCurtis_iff_bernsteinEllipse`, `rungeFun`, `rungeContinuousMap`,
  `complexRungeFun`, `one_add_twentyFive_mul_sq_ne_zero_of_norm_im_lt`,
  `exists_geometric_clenshawCurtis_runge_of_lt`, `exists_geometric_clenshawCurtis_runge`.
* Lines 101--108: `refinedMesh`, `geomError`,
  `discretization_error_geometric_recast`, `HasCOrder`, `geomError_ratio_rpow`,
  `hasCOrder_geomError_one`, `tendsto_geomError_ratio_atTop_of_one_lt`,
  `tendsto_geomError_ratio_zero_of_lt_one`, `exists_pos_tendsto_geomError_ratio_iff`,
  `hasCOrder_geomError_one_and_lt_one_iff`, `hasCOrder_geomError_base_one`,
  `hasCOrder_geomError_base_half`.

## Formalization Notes

None (minor typographical notations in Equation (1)—such as the dummy index $n$ for $s$ and
using the standing condition $C > 1$ from lines 98 and 101 in $Q_1 = C^{-1} < 1$—are formalized
directly under their intended mathematical meaning).
-/

public section

open Filter MeasureTheory Set Topology
open scoped Polynomial NNReal ENNReal

namespace Papers.arxiv_2606_18118

/-! ### Part 1: Chebyshev Series, Algebraic Rates, Bernstein Ellipses, and the Runge Benchmark -/

/-- The normalized $k$-th Chebyshev series coefficient $a_k(f)$ of $f : \mathbb{R} \to \mathbb{R}$
on $[-1, 1]$, defined by $a_0(f) = c_0(f) / 2$ and $a_k(f) = c_k(f)$ for $k \ge 1$, where
$c_k(f) = \frac{2}{\pi} \int_0^\pi f(\cos \theta) \cos(k\theta)\,\mathrm{d}\theta$ is
`Polynomial.Chebyshev.chebyshevCosCoeff`. -/
noncomputable def chebyshevSeriesCoeff (f : ℝ → ℝ) (k : ℕ) : ℝ :=
  if k = 0 then Polynomial.Chebyshev.chebyshevCosCoeff f 0 / 2
  else Polynomial.Chebyshev.chebyshevCosCoeff f k

/-- Explicit conditional formula for `chebyshevSeriesCoeff`. -/
theorem chebyshevSeriesCoeff_def (f : ℝ → ℝ) (k : ℕ) :
    chebyshevSeriesCoeff f k =
      if k = 0 then Polynomial.Chebyshev.chebyshevCosCoeff f 0 / 2
      else Polynomial.Chebyshev.chebyshevCosCoeff f k := by rfl

/-- Zeroth Chebyshev series coefficient $a_0(f) = c_0(f) / 2$. -/
@[simp, grind =] theorem chebyshevSeriesCoeff_zero (f : ℝ → ℝ) :
    chebyshevSeriesCoeff f 0 = Polynomial.Chebyshev.chebyshevCosCoeff f 0 / 2 := by rfl

/-- Positive-index Chebyshev series coefficient $a_{k+1}(f) = c_{k+1}(f)$. -/
@[simp, grind =] theorem chebyshevSeriesCoeff_succ (f : ℝ → ℝ) (k : ℕ) :
    chebyshevSeriesCoeff f (k + 1) = Polynomial.Chebyshev.chebyshevCosCoeff f (k + 1) := by
  simp [chebyshevSeriesCoeff]

/-- Closed-form Chebyshev weighted inner-product formula for $a_0(f)$ in terms of $T_0$ and
`Polynomial.Chebyshev.measureT`:
$a_0(f) = \frac{1}{\pi} \int_{-1}^1 f(x) T_0(x) (1 - x^2)^{-1/2}\,\mathrm{d}x$. -/
theorem chebyshevSeriesCoeff_zero_eq_integral_measureT (f : ℝ → ℝ) :
    chebyshevSeriesCoeff f 0 =
      (1 / Real.pi) *
        ∫ x, f x * (Polynomial.Chebyshev.T ℝ 0).eval x ∂Polynomial.Chebyshev.measureT := by
  rw [chebyshevSeriesCoeff_zero, Polynomial.Chebyshev.chebyshevCosCoeff_def,
    Polynomial.Chebyshev.integral_measureT_eq_integral_cos]
  have hcongr : (∫ θ in (0 : ℝ)..Real.pi, f (Real.cos θ) * Real.cos (((0 : ℕ) : ℝ) * θ)) =
      ∫ θ in (0 : ℝ)..Real.pi,
        f (Real.cos θ) * (Polynomial.Chebyshev.T ℝ 0).eval (Real.cos θ) :=
    intervalIntegral.integral_congr fun θ _ ↦ by simp
  rw [hcongr]; ring

/-- Closed-form Chebyshev weighted inner-product formula for $a_k(f)$ ($k \ge 1$) in terms of $T_k$
and `Polynomial.Chebyshev.measureT`:
$a_k(f) = \frac{2}{\pi} \int_{-1}^1 f(x) T_k(x) (1 - x^2)^{-1/2}\,\mathrm{d}x$. -/
theorem chebyshevSeriesCoeff_eq_integral_measureT (f : ℝ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    chebyshevSeriesCoeff f k =
      (2 / Real.pi) *
        ∫ x, f x * (Polynomial.Chebyshev.T ℝ k).eval x ∂Polynomial.Chebyshev.measureT := by
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  rw [chebyshevSeriesCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk0,
    Polynomial.Chebyshev.chebyshevCosCoeff_def,
    Polynomial.Chebyshev.integral_measureT_eq_integral_cos]
  congr 1
  exact intervalIntegral.integral_congr fun θ _ ↦ by
    rw [Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]

private noncomputable def chebyshevInnerCLM (m : ℕ) : C(Set.Icc (-1 : ℝ) 1, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun g := ∫ θ in (0 : ℝ)..Real.pi,
        g ⟨Real.cos θ, Real.neg_one_le_cos θ, Real.cos_le_one θ⟩ * Real.cos ((m : ℝ) * θ)
      map_add' g₁ g₂ := by
        have hi₁ : IntervalIntegrable
            (fun θ : ℝ ↦ g₁ ⟨Real.cos θ, Real.neg_one_le_cos θ, Real.cos_le_one θ⟩ *
              Real.cos ((m : ℝ) * θ)) volume 0 Real.pi :=
          (by fun_prop : Continuous _).intervalIntegrable _ _
        have hi₂ : IntervalIntegrable
            (fun θ : ℝ ↦ g₂ ⟨Real.cos θ, Real.neg_one_le_cos θ, Real.cos_le_one θ⟩ *
              Real.cos ((m : ℝ) * θ)) volume 0 Real.pi :=
          (by fun_prop : Continuous _).intervalIntegrable _ _
        simp_rw [ContinuousMap.add_apply, add_mul]
        exact intervalIntegral.integral_add hi₁ hi₂
      map_smul' c g := by
        simp_rw [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc,
          intervalIntegral.integral_const_mul, RingHom.id_apply] }
    Real.pi fun g ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hpt : ∀ θ ∈ Set.uIoc (0 : ℝ) Real.pi,
          ‖g ⟨Real.cos θ, Real.neg_one_le_cos θ, Real.cos_le_one θ⟩ * Real.cos ((m : ℝ) * θ)‖ ≤
            ‖g‖ := fun θ _ ↦ by
        rw [norm_mul, Real.norm_eq_abs (Real.cos _)]
        exact (mul_le_mul (ContinuousMap.norm_coe_le_norm g _) (Real.abs_cos_le_one _)
          (abs_nonneg _) (norm_nonneg g)).trans_eq (mul_one _)
      exact (intervalIntegral.norm_integral_le_of_norm_le_const hpt).trans_eq <| by
        rw [sub_zero, abs_of_pos Real.pi_pos, mul_comm]

private lemma chebyshevInnerCLM_T (m k : ℕ) :
    chebyshevInnerCLM m ((Polynomial.Chebyshev.T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
      if k = m then (if m = 0 then Real.pi else Real.pi / 2) else 0 := by
  have heq : chebyshevInnerCLM m
      ((Polynomial.Chebyshev.T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) =
      ∫ x, (Polynomial.Chebyshev.T ℝ k).eval x * (Polynomial.Chebyshev.T ℝ m).eval x
        ∂Polynomial.Chebyshev.measureT := by
    rw [Polynomial.Chebyshev.integral_measureT_eq_integral_cos]
    exact intervalIntegral.integral_congr fun θ _ ↦ by simp [Polynomial.Chebyshev.T_real_cos]
  rw [heq]
  by_cases hkm : k = m
  · subst hkm; simp only [↓reduceIte]
    by_cases hk0 : k = 0
    · subst hk0; simpa using Polynomial.Chebyshev.integral_eval_T_real_mul_self_measureT_zero
    · simp only [hk0, ↓reduceIte]
      exact Polynomial.Chebyshev.integral_T_real_mul_self_measureT_of_ne_zero hk0
  · simp only [hkm, ↓reduceIte]
    exact Polynomial.Chebyshev.integral_eval_T_real_mul_eval_T_real_measureT_of_ne hkm

/-- **Uniqueness of Chebyshev series coefficients**: if $\sum_{k=0}^\infty a_k T_k$ converges
uniformly on $[-1, 1]$ to $f \in C([-1, 1], \mathbb{R})$ and $F : \mathbb{R} \to \mathbb{R}$
extends $f$, then $a_k = a_k(F)$ (`chebyshevSeriesCoeff F k`) for all $k \in \mathbb{N}$. -/
theorem eq_chebyshevSeriesCoeff_of_hasSum {f : C(Set.Icc (-1 : ℝ) 1, ℝ)} {a : ℕ → ℝ}
    (hsum : HasSum (fun k : ℕ ↦
      a k • (Polynomial.Chebyshev.T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) f)
    {F : ℝ → ℝ} (hF : ∀ x : Set.Icc (-1 : ℝ) 1, F x.1 = f x) (m : ℕ) :
    a m = chebyshevSeriesCoeff F m := by
  have hmap := hsum.map (chebyshevInnerCLM m) (chebyshevInnerCLM m).continuous
  have hmap' : HasSum (fun k : ℕ ↦
      if k = m then a m * (if m = 0 then Real.pi else Real.pi / 2) else 0)
      (chebyshevInnerCLM m f) := by
    refine hmap.congr_fun fun k ↦ ?_
    simp only [Function.comp_apply, map_smul, smul_eq_mul, chebyshevInnerCLM_T]
    by_cases hkm : k = m
    · subst hkm; simp
    · simp [hkm]
  have hlhs : a m * (if m = 0 then Real.pi else Real.pi / 2) = chebyshevInnerCLM m f :=
    (hasSum_ite_eq m (a m * if m = 0 then Real.pi else Real.pi / 2)).unique hmap'
  have hrhs : chebyshevInnerCLM m f =
      (Real.pi / 2) * Polynomial.Chebyshev.chebyshevCosCoeff F m := by
    have hcongr : (∫ θ in (0 : ℝ)..Real.pi,
        f ⟨Real.cos θ, Real.neg_one_le_cos θ, Real.cos_le_one θ⟩ * Real.cos ((m : ℝ) * θ)) =
        ∫ θ in (0 : ℝ)..Real.pi, F (Real.cos θ) * Real.cos ((m : ℝ) * θ) :=
      intervalIntegral.integral_congr fun θ _ ↦ by
        rw [hF ⟨Real.cos θ, Real.neg_one_le_cos θ, Real.cos_le_one θ⟩]
    change (∫ θ in (0 : ℝ)..Real.pi,
        f ⟨Real.cos θ, Real.neg_one_le_cos θ, Real.cos_le_one θ⟩ * Real.cos ((m : ℝ) * θ)) = _
    rw [hcongr, Polynomial.Chebyshev.chebyshevCosCoeff_def]
    field_simp [Real.pi_ne_zero]
  rw [hrhs] at hlhs
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [↓reduceIte, chebyshevSeriesCoeff_zero] at hlhs ⊢
    exact mul_right_cancel₀ Real.pi_ne_zero (by linarith)
  · simp only [hm0, ↓reduceIte, chebyshevSeriesCoeff_def] at hlhs ⊢
    exact mul_right_cancel₀ (by positivity : (Real.pi / 2 : ℝ) ≠ 0) (by linarith)

private lemma fourierCoeff_liftPeriodic_cos {T : ℝ} [Fact (0 < T)] (hT : T = 2 * Real.pi)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1)) (m : ℤ) :
    fourierCoeff
      (AddCircle.liftPeriodic (T := T) (fun θ ↦ (f (Real.cos θ) : ℂ))
        (fun θ ↦ by subst hT; simp [Real.cos_periodic θ])
        (Complex.continuous_ofReal.comp (hf.comp_continuous Real.continuous_cos
          fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩))) m =
      ((Polynomial.Chebyshev.chebyshevCosCoeff f m.natAbs / 2 : ℝ) : ℂ) := by
  subst hT
  let G : ℝ → ℂ := fun θ ↦ (f (Real.cos θ) : ℂ)
  have hG_per : Function.Periodic G (2 * Real.pi) := fun θ ↦ by simp [G, Real.cos_periodic θ]
  have hG_cont : Continuous G := Complex.continuous_ofReal.comp
    (hf.comp_continuous Real.continuous_cos fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
  set g := AddCircle.liftPeriodic (T := 2 * Real.pi) G hG_per hG_cont
  rw [fourierCoeff_eq_intervalIntegral (⇑g) m (-Real.pi),
    show -Real.pi + 2 * Real.pi = Real.pi by ring]
  set h_int : ℝ → ℂ := fun x ↦ fourier (-m) (x : AddCircle (2 * Real.pi)) • G x
  have hint_cont : Continuous h_int :=
    ((fourier (-m)).continuous.comp (AddCircle.continuous_mk' _)).smul hG_cont
  have hg_int : (∫ x in (-Real.pi)..Real.pi,
      fourier (-m) (x : AddCircle (2 * Real.pi)) • g (x : AddCircle (2 * Real.pi))) =
      ∫ x in (-Real.pi)..Real.pi, h_int x :=
    intervalIntegral.integral_congr fun x _ ↦ by
      dsimp only [h_int, g]; rw [AddCircle.liftPeriodic_coe]
  have hsplit_int : ∫ x in (-Real.pi)..Real.pi, h_int x =
      ∫ θ in (0 : ℝ)..Real.pi, (h_int (-θ) + h_int θ) := by
    have hneg_int : ∫ x in (-Real.pi)..(0 : ℝ), h_int x = ∫ θ in (0 : ℝ)..Real.pi, h_int (-θ) := by
      have hc := intervalIntegral.integral_comp_neg (a := 0) (b := Real.pi) h_int
      simp only [neg_zero] at hc; exact hc.symm
    have hfun_neg : Continuous (fun θ : ℝ ↦ h_int (-θ)) := hint_cont.comp continuous_neg
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hint_cont.intervalIntegrable (-Real.pi) 0) (hint_cont.intervalIntegrable 0 Real.pi),
      hneg_int, ← intervalIntegral.integral_add (hfun_neg.intervalIntegrable 0 Real.pi)
        (hint_cont.intervalIntegrable 0 Real.pi)]
  rw [hg_int, hsplit_int]
  have hpair : ∀ θ : ℝ, h_int (-θ) + h_int θ =
      ((2 * (f (Real.cos θ) * Real.cos ((m.natAbs : ℝ) * θ)) : ℝ) : ℂ) := fun θ ↦ by
    simp only [h_int, G, Real.cos_neg, smul_eq_mul, ← add_mul, fourier_coe_apply]
    have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
    set ψ : ℂ := (((m : ℝ) * θ : ℝ) : ℂ)
    have he1 : 2 * ↑Real.pi * Complex.I * ↑(-m) * ↑(-θ) / ↑(2 * Real.pi) = ψ * Complex.I := by
      dsimp only [ψ]; push_cast; field_simp [hpi]
    have he2 : 2 * ↑Real.pi * Complex.I * ↑(-m) * ↑θ / ↑(2 * Real.pi) = -ψ * Complex.I := by
      dsimp only [ψ]; push_cast; field_simp [hpi]
    have hcos_abs : Real.cos ((m : ℝ) * θ) = Real.cos ((m.natAbs : ℝ) * θ) := by
      rcases le_or_gt 0 m with hm0 | hm0
      · rw [show (m.natAbs : ℝ) = ((m.natAbs : ℤ) : ℝ) from (Int.cast_natCast _).symm,
          Int.natAbs_of_nonneg hm0]
      · rw [show (m.natAbs : ℝ) = ((m.natAbs : ℤ) : ℝ) from (Int.cast_natCast _).symm,
          Int.ofNat_natAbs_of_nonpos hm0.le, Int.cast_neg, neg_mul, Real.cos_neg]
    rw [he1, he2, show Complex.exp (ψ * Complex.I) + Complex.exp (-ψ * Complex.I) =
      2 * Complex.cos ψ by rw [Complex.cos]; ring,
      show ψ = (((m : ℝ) * θ : ℝ) : ℂ) from rfl, ← Complex.ofReal_cos, hcos_abs]
    push_cast; ring
  simp_rw [hpair, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul,
    Polynomial.Chebyshev.chebyshevCosCoeff_def, Complex.real_smul]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- Bernstein's dyadic Parseval--Cauchy--Schwarz summability bound: every Lipschitz function on
$[-1, 1]$ has absolutely summable Chebyshev cosine coefficients. -/
private lemma summable_abs_chebyshevCosCoeff_of_lipschitzOnWith {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzOnWith K f (Set.Icc (-1 : ℝ) 1)) :
    Summable (fun k : ℕ ↦ |Polynomial.Chebyshev.chebyshevCosCoeff f k|) := by
  let hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1) := hf.continuousOn
  let G : ℝ → ℂ := fun θ ↦ (f (Real.cos θ) : ℂ)
  have hG_per : Function.Periodic G (2 * Real.pi) := fun θ ↦ by simp [G, Real.cos_periodic θ]
  have hG_cont : Continuous G := Complex.continuous_ofReal.comp
    (hf_cont.comp_continuous Real.continuous_cos fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
  set g : C(AddCircle (2 * Real.pi), ℂ) :=
    AddCircle.liftPeriodic (T := 2 * Real.pi) G hG_per hG_cont
  have hG_lip : ∀ θ h : ℝ, ‖G (θ + h) - G θ‖ ≤ (K : ℝ) * |h| := fun θ h ↦ by
    dsimp only [G]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |f (Real.cos (θ + h)) - f (Real.cos θ)| ≤
        (K : ℝ) * |Real.cos (θ + h) - Real.cos θ| := by
      simpa [Real.dist_eq] using hf.dist_le_mul (Real.cos (θ + h))
        ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩ (Real.cos θ)
        ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
    have h2 : |Real.cos (θ + h) - Real.cos θ| ≤ |h| := by
      simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul (θ + h) θ
    exact h1.trans (mul_le_mul_of_nonneg_left h2 K.coe_nonneg)
  have hbessel : ∀ (h : ℝ) (S : Finset ℕ),
      ∑ k ∈ S, Real.sin ((k : ℝ) * h / 2) ^ 2 * |Polynomial.Chebyshev.chebyshevCosCoeff f k| ^ 2 ≤
        (K : ℝ) ^ 2 * h ^ 2 := by
    intro h S
    set hbar : AddCircle (2 * Real.pi) := (h : AddCircle (2 * Real.pi))
    let gh : C(AddCircle (2 * Real.pi), ℂ) :=
      ⟨fun x ↦ g (x + hbar) - g x, by fun_prop⟩
    have hgh_bd : ∀ x : AddCircle (2 * Real.pi), ‖gh x‖ ^ 2 ≤ (K : ℝ) ^ 2 * h ^ 2 := fun x ↦ by
      obtain ⟨θ, rfl⟩ := QuotientAddGroup.mk'_surjective _ x
      change ‖g ((θ : AddCircle (2 * Real.pi)) + hbar) - g (θ : AddCircle (2 * Real.pi))‖ ^ 2 ≤ _
      rw [← AddCircle.coe_add]
      change ‖AddCircle.liftPeriodic G hG_per hG_cont ((θ + h : ℝ) : AddCircle (2 * Real.pi)) -
          AddCircle.liftPeriodic G hG_per hG_cont (θ : AddCircle (2 * Real.pi))‖ ^ 2 ≤ _
      rw [AddCircle.liftPeriodic_coe, AddCircle.liftPeriodic_coe]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hG_lip θ h) 2).trans_eq (by rw [mul_pow, sq_abs])
    have hfc_gh : ∀ k : ℕ, ‖fourierCoeff (⇑gh) (k : ℤ)‖ ^ 2 =
        Real.sin ((k : ℝ) * h / 2) ^ 2 * |Polynomial.Chebyshev.chebyshevCosCoeff f k| ^ 2 := by
      intro k
      have hint_g : Integrable (⇑g) (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
        g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint_tr : Integrable (fun x ↦ g (x + hbar))
          (AddCircle.haarAddCircle (T := 2 * Real.pi)) :=
        (by fun_prop : Continuous fun x ↦ g (x + hbar)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have htr : fourierCoeff (fun x ↦ g (x + hbar)) (k : ℤ) =
          fourier (k : ℤ) hbar * fourierCoeff (⇑g) (k : ℤ) := by
        rw [fourierCoeff, ← integral_sub_right_eq_self
          (fun x : AddCircle (2 * Real.pi) ↦ fourier (-(k : ℤ)) x • g (x + hbar)) hbar]
        have hcongr : (fun x : AddCircle (2 * Real.pi) ↦
            fourier (-(k : ℤ)) (x - hbar) • g (x - hbar + hbar)) =
            fun x ↦ fourier (k : ℤ) hbar * (fourier (-(k : ℤ)) x • g x) := by
          ext x
          have hf_sub : fourier (-(k : ℤ)) (x - hbar) =
              fourier (k : ℤ) hbar * fourier (-(k : ℤ)) x := by
            have h2 : fourier (-(k : ℤ)) (x - hbar) =
                fourier (-(k : ℤ)) x * fourier (-(k : ℤ)) (-hbar) := by
              rw [sub_eq_add_neg, fourier_apply, smul_add, AddCircle.toCircle_add, Circle.coe_mul,
                ← fourier_apply, ← fourier_apply]
            have h3 : fourier (-(k : ℤ)) (-hbar) = fourier (k : ℤ) hbar := by
              rw [fourier_apply, neg_smul, smul_neg, neg_neg, ← fourier_apply]
            rw [h2, h3, mul_comm]
          rw [sub_add_cancel, hf_sub, smul_eq_mul, smul_eq_mul, mul_assoc]
        rw [hcongr, integral_const_mul, ← fourierCoeff]
      have hsub_fn : (⇑gh : AddCircle (2 * Real.pi) → ℂ) = (fun x ↦ g (x + hbar)) + -(⇑g) := by
        ext x; exact sub_eq_add_neg _ _
      have hfc_diff : fourierCoeff (⇑gh) (k : ℤ) =
          (fourier (k : ℤ) hbar - 1) * fourierCoeff (⇑g) (k : ℤ) := by
        rw [hsub_fn, congrFun (fourierCoeff.add hint_tr hint_g.neg) (k : ℤ), Pi.add_apply, htr]
        have hneg : fourierCoeff (-(⇑g)) (k : ℤ) = -fourierCoeff (⇑g) (k : ℤ) := by
          simpa using fourierCoeff.const_smul (⇑g) (-1 : ℂ) (k : ℤ)
        rw [hneg]; ring
      have hnorm_exp : ‖fourier (k : ℤ) hbar - 1‖ ^ 2 = 4 * Real.sin ((k : ℝ) * h / 2) ^ 2 := by
        have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
        have hexp : fourier (k : ℤ) hbar = Complex.exp ((((k : ℝ) * h : ℝ) : ℂ) * Complex.I) := by
          rw [fourier_coe_apply]; congr 1; push_cast; field_simp [hpi]
        rw [hexp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
          ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
          Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
          Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im, zero_add, Complex.one_im,
          sub_zero]
        set α : ℝ := (k : ℝ) * h / 2
        have h2α : (k : ℝ) * h = 2 * α := by dsimp only [α]; ring
        rw [h2α, Real.cos_two_mul, Real.sin_two_mul]
        have hpyth := Real.sin_sq_add_cos_sq α
        nlinarith [sq_nonneg (Real.sin α), sq_nonneg (Real.cos α)]
      rw [hfc_diff, norm_mul, mul_pow, hnorm_exp,
        show fourierCoeff (⇑g) (k : ℤ) =
          ((Polynomial.Chebyshev.chebyshevCosCoeff f k / 2 : ℝ) : ℂ) by
          simpa using fourierCoeff_liftPeriodic_cos rfl hf_cont (k : ℤ),
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
      ring
    let ghLp := ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ gh
    have hparseval : HasSum (fun i : ℤ ↦ ‖fourierCoeff (⇑gh) i‖ ^ 2)
        (∫ t : AddCircle (2 * Real.pi), ‖ghLp t‖ ^ 2 ∂AddCircle.haarAddCircle) :=
      (hasSum_sq_fourierCoeff ghLp).congr_fun fun i ↦ by
        dsimp only [ghLp]; rw [fourierCoeff_toLp]
    have hsum_S : ∑ k ∈ S, ‖fourierCoeff (⇑gh) (k : ℤ)‖ ^ 2 ≤
        ∫ t : AddCircle (2 * Real.pi), ‖ghLp t‖ ^ 2 ∂AddCircle.haarAddCircle := by
      have himg : ∑ k ∈ S, ‖fourierCoeff (⇑gh) (k : ℤ)‖ ^ 2 =
          ∑ i ∈ S.image (Nat.cast : ℕ → ℤ), ‖fourierCoeff (⇑gh) i‖ ^ 2 :=
        (Finset.sum_image (f := fun i : ℤ ↦ ‖fourierCoeff (⇑gh) i‖ ^ 2)
          fun _ _ _ _ hij ↦ Nat.cast_injective hij).symm
      rw [himg]
      exact sum_le_hasSum _ (fun _ _ ↦ sq_nonneg _) hparseval
    have hint_le : (∫ t : AddCircle (2 * Real.pi), ‖ghLp t‖ ^ 2 ∂AddCircle.haarAddCircle) ≤
        (K : ℝ) ^ 2 * h ^ 2 := by
      have hcoe : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 2 * Real.pi), ghLp t = gh t :=
        ContinuousMap.coeFn_toAEEqFun (AddCircle.haarAddCircle (T := 2 * Real.pi)) gh
      have hae : ∀ᵐ t ∂AddCircle.haarAddCircle (T := 2 * Real.pi),
          ‖ghLp t‖ ^ 2 ≤ (K : ℝ) ^ 2 * h ^ 2 := by
        filter_upwards [hcoe] with t ht
        rw [ht]; exact hgh_bd t
      have hint_ghLp : Integrable (fun t ↦ ‖ghLp t‖ ^ 2)
          (AddCircle.haarAddCircle (T := 2 * Real.pi)) := by
        refine (gh.continuous.norm.pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _) |>.congr ?_
        filter_upwards [hcoe] with t ht
        change ‖gh t‖ ^ 2 = ‖ghLp t‖ ^ 2
        rw [ht]
      exact (integral_mono_ae hint_ghLp (integrable_const _) hae).trans_eq (by simp)
    simp_rw [← hfc_gh]; exact hsum_S.trans hint_le
  have hblock : ∀ m : ℕ,
      ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)), |Polynomial.Chebyshev.chebyshevCosCoeff f k| ≤
        (K : ℝ) * Real.pi * (1 / Real.sqrt 2) ^ m := by
    intro m
    set Sm := Finset.Ico (2 ^ m) (2 ^ (m + 1))
    set hm : ℝ := Real.pi / (2 : ℝ) ^ (m + 1)
    have hsin_sq : ∀ k ∈ Sm, (1 / 2 : ℝ) ≤ Real.sin ((k : ℝ) * hm / 2) ^ 2 := fun k hk ↦ by
      obtain ⟨hk_lo, hk_hi⟩ := Finset.mem_Ico.mp hk
      have hang_lo : Real.pi / 4 ≤ (k : ℝ) * hm / 2 := by
        dsimp only [hm]
        have hkR : (2 : ℝ) ^ m ≤ (k : ℝ) := by exact_mod_cast hk_lo
        have hpos : (0 : ℝ) < (2 : ℝ) ^ m * 4 := by positivity
        rw [pow_succ]
        calc Real.pi / 4 = (2 : ℝ) ^ m * Real.pi / ((2 : ℝ) ^ m * 4) := by field_simp
          _ ≤ (k : ℝ) * Real.pi / ((2 : ℝ) ^ m * 4) := by gcongr
          _ = (k : ℝ) * (Real.pi / ((2 : ℝ) ^ m * 2)) / 2 := by ring
      have hang_hi : (k : ℝ) * hm / 2 ≤ Real.pi / 2 := by
        dsimp only [hm]
        have hkR : (k : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hk_hi.le
        calc (k : ℝ) * (Real.pi / (2 : ℝ) ^ (m + 1)) / 2
            = (k : ℝ) * Real.pi / ((2 : ℝ) ^ (m + 1) * 2) := by ring
          _ ≤ (2 : ℝ) ^ (m + 1) * Real.pi / ((2 : ℝ) ^ (m + 1) * 2) := by gcongr
          _ = Real.pi / 2 := by field_simp
      have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) hang_hi hang_lo
      rw [Real.sin_pi_div_four] at hmono
      have hsq := pow_le_pow_left₀ (by positivity) hmono 2
      have hval : (Real.sqrt 2 / 2) ^ 2 = (1 / 2 : ℝ) := by
        rw [div_pow, Real.sq_sqrt two_pos.le]; norm_num
      linarith
    have hsq_sum : ∑ k ∈ Sm, |Polynomial.Chebyshev.chebyshevCosCoeff f k| ^ 2 ≤
        2 * (K : ℝ) ^ 2 * hm ^ 2 := by
      have hb := hbessel hm Sm
      have hle : ∑ k ∈ Sm, (1 / 2 : ℝ) * |Polynomial.Chebyshev.chebyshevCosCoeff f k| ^ 2 ≤
          ∑ k ∈ Sm, Real.sin ((k : ℝ) * hm / 2) ^ 2 *
            |Polynomial.Chebyshev.chebyshevCosCoeff f k| ^ 2 :=
        Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right (hsin_sq k hk) (sq_nonneg _)
      rw [← Finset.mul_sum] at hle; linarith
    have hcs : (∑ k ∈ Sm, (1 : ℝ) * |Polynomial.Chebyshev.chebyshevCosCoeff f k|) ^ 2 ≤
        (∑ _ ∈ Sm, (1 : ℝ) ^ 2) * ∑ k ∈ Sm, |Polynomial.Chebyshev.chebyshevCosCoeff f k| ^ 2 :=
      Finset.sum_mul_sq_le_sq_mul_sq Sm _ _
    have hcard : (∑ _ ∈ Sm, (1 : ℝ) ^ 2) = (2 : ℝ) ^ m := by
      simp only [Sm, one_pow, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      rw [show 2 ^ (m + 1) - 2 ^ m = 2 ^ m by rw [pow_succ]; omega, Nat.cast_pow, Nat.cast_ofNat]
    simp only [one_mul, hcard] at hcs
    have hrhs_sq : (2 : ℝ) ^ m * (2 * (K : ℝ) ^ 2 * hm ^ 2) ≤
        ((K : ℝ) * Real.pi * (1 / Real.sqrt 2) ^ m) ^ 2 := by
      dsimp only [hm]
      have hsq2 : ((1 / Real.sqrt 2) ^ m) ^ 2 = ((2 : ℝ) ^ m)⁻¹ := by
        rw [← pow_mul, mul_comm m 2, pow_mul, div_pow, one_pow, Real.sq_sqrt two_pos.le, one_div,
          inv_pow]
      rw [mul_pow ((K : ℝ) * Real.pi), mul_pow (K : ℝ) Real.pi, hsq2, div_pow,
        pow_succ (2 : ℝ) m, mul_pow ((2 : ℝ) ^ m) 2 2]
      have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hdiff : (K : ℝ) ^ 2 * Real.pi ^ 2 * ((2 : ℝ) ^ m)⁻¹ -
          (2 : ℝ) ^ m * (2 * (K : ℝ) ^ 2 * (Real.pi ^ 2 / (((2 : ℝ) ^ m) ^ 2 * 2 ^ 2))) =
          (K : ℝ) ^ 2 * Real.pi ^ 2 / (2 * (2 : ℝ) ^ m) := by
        field_simp [h2m_pos.ne']; ring
      have hnn : 0 ≤ (K : ℝ) ^ 2 * Real.pi ^ 2 / (2 * (2 : ℝ) ^ m) := by positivity
      linarith
    have htot_sq : (∑ k ∈ Sm, |Polynomial.Chebyshev.chebyshevCosCoeff f k|) ^ 2 ≤
        ((K : ℝ) * Real.pi * (1 / Real.sqrt 2) ^ m) ^ 2 :=
      hcs.trans ((mul_le_mul_of_nonneg_left hsq_sum (by positivity)).trans hrhs_sq)
    have hsqrt_le := Real.sqrt_le_sqrt htot_sq
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _),
      Real.sqrt_sq (by positivity)] at hsqrt_le
  have hr_lt : (1 / Real.sqrt 2 : ℝ) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr two_pos)]
    exact Real.sqrt_one ▸ Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have hgeom : Summable (fun m : ℕ ↦ (K : ℝ) * Real.pi * (1 / Real.sqrt 2) ^ m) :=
    (summable_geometric_of_lt_one (by positivity) hr_lt).mul_left ((K : ℝ) * Real.pi)
  refine summable_of_sum_range_le (fun _ ↦ abs_nonneg _)
    (c := |Polynomial.Chebyshev.chebyshevCosCoeff f 0| +
      ∑' m : ℕ, (K : ℝ) * Real.pi * (1 / Real.sqrt 2) ^ m) fun N ↦ ?_
  have hdyadic : ∀ M : ℕ,
      ∑ k ∈ Finset.range (2 ^ M), |Polynomial.Chebyshev.chebyshevCosCoeff f k| =
        |Polynomial.Chebyshev.chebyshevCosCoeff f 0| +
          ∑ m ∈ Finset.range M,
            ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
              |Polynomial.Chebyshev.chebyshevCosCoeff f k| := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ _ M, ← add_assoc, ← ih]
      have hdisj : Finset.range (2 ^ (M + 1)) =
          Finset.range (2 ^ M) ∪ Finset.Ico (2 ^ M) (2 ^ (M + 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
      rw [hdisj, Finset.sum_union]
      rw [Finset.disjoint_left]; intro k hk1 hk2
      have := Finset.mem_range.mp hk1; have := (Finset.mem_Ico.mp hk2).1; omega
  calc ∑ k ∈ Finset.range N, |Polynomial.Chebyshev.chebyshevCosCoeff f k|
      ≤ ∑ k ∈ Finset.range (2 ^ N), |Polynomial.Chebyshev.chebyshevCosCoeff f k| :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono Nat.lt_two_pow_self.le)
            (fun _ _ _ ↦ abs_nonneg _)
    _ = |Polynomial.Chebyshev.chebyshevCosCoeff f 0| +
          ∑ m ∈ Finset.range N,
            ∑ k ∈ Finset.Ico (2 ^ m) (2 ^ (m + 1)),
              |Polynomial.Chebyshev.chebyshevCosCoeff f k| := hdyadic N
    _ ≤ |Polynomial.Chebyshev.chebyshevCosCoeff f 0| +
          ∑ m ∈ Finset.range N, (K : ℝ) * Real.pi * (1 / Real.sqrt 2) ^ m :=
          add_le_add le_rfl (Finset.sum_le_sum fun m _ ↦ hblock m)
    _ ≤ |Polynomial.Chebyshev.chebyshevCosCoeff f 0| +
          ∑' m : ℕ, (K : ℝ) * Real.pi * (1 / Real.sqrt 2) ^ m :=
          add_le_add le_rfl (hgeom.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity)

private lemma hasSum_chebyshevSeriesCoeff_of_summable_cosCoeff {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Set.Icc (-1 : ℝ) 1))
    (hsum_cos : Summable (fun k : ℕ ↦ |Polynomial.Chebyshev.chebyshevCosCoeff f k|)) :
    let f_cont : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
      ⟨fun x ↦ f x.1, hf_cont.comp_continuous continuous_subtype_val fun x ↦ x.2⟩
    Summable (fun k : ℕ ↦ |chebyshevSeriesCoeff f k|) ∧
      HasSum (fun k : ℕ ↦
        chebyshevSeriesCoeff f k •
          (Polynomial.Chebyshev.T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) f_cont := by
  intro f_cont
  have hsum_ser : Summable (fun k : ℕ ↦ |chebyshevSeriesCoeff f k|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_) hsum_cos
    rw [chebyshevSeriesCoeff_def]; split_ifs with hk
    · subst hk; rw [abs_div, abs_two]
      linarith [abs_nonneg (Polynomial.Chebyshev.chebyshevCosCoeff f 0)]
    · exact le_rfl
  let hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let G : ℝ → ℂ := fun θ ↦ (f (Real.cos θ) : ℂ)
  have hG_per : Function.Periodic G (2 * Real.pi) := fun θ ↦ by simp [G, Real.cos_periodic θ]
  have hG_cont : Continuous G := Complex.continuous_ofReal.comp
    (hf_cont.comp_continuous Real.continuous_cos fun θ ↦ ⟨Real.neg_one_le_cos θ, Real.cos_le_one θ⟩)
  let g : C(AddCircle (2 * Real.pi), ℂ) :=
    AddCircle.liftPeriodic (T := 2 * Real.pi) G hG_per hG_cont
  have hfc : ∀ m : ℤ, fourierCoeff (⇑g) m =
      ((Polynomial.Chebyshev.chebyshevCosCoeff f m.natAbs / 2 : ℝ) : ℂ) :=
    fourierCoeff_liftPeriodic_cos rfl hf_cont
  have hsum_fc : Summable (fourierCoeff (⇑g)) := by
    refine Summable.of_norm (Summable.of_nat_of_neg_add_one ?_ ?_)
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hsum_cos.div_const 2)
      rw [hfc (k : ℤ), Int.natAbs_natCast, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
    · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
        (((summable_nat_add_iff 1).mpr hsum_cos).div_const 2)
      rw [hfc (-((k : ℤ) + 1)), show (-((k : ℤ) + 1)).natAbs = k + 1 by omega,
        Complex.norm_real, Real.norm_eq_abs, abs_div, abs_two]
  have ha_sum : Summable (fun k : ℕ ↦
      chebyshevSeriesCoeff f k •
        (Polynomial.Chebyshev.T ℝ k).toContinuousMapOn (Set.Icc (-1) 1)) := by
    refine Summable.of_norm_bounded hsum_ser fun k ↦ ?_
    rw [norm_smul, Real.norm_eq_abs]
    refine mul_le_of_le_one_right (abs_nonneg _)
      ((ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ ?_)
    rw [Real.norm_eq_abs, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
      ← Real.cos_arccos x.2.1 x.2.2, Polynomial.Chebyshev.T_real_cos]
    exact Real.abs_cos_le_one _
  have hf_series : HasSum (fun k : ℕ ↦
      chebyshevSeriesCoeff f k •
        (Polynomial.Chebyshev.T ℝ k).toContinuousMapOn (Set.Icc (-1) 1)) f_cont := by
    have htsum_eq : (∑' k : ℕ, chebyshevSeriesCoeff f k •
        (Polynomial.Chebyshev.T ℝ k).toContinuousMapOn (Set.Icc (-1) 1)) = f_cont := by
      ext x
      have heval := (ha_sum.hasSum.map (ContinuousMap.evalCLM ℝ x)
        (ContinuousMap.evalCLM ℝ x).continuous).tsum_eq
      rw [ContinuousMap.evalCLM_apply] at heval; rw [← heval]
      set θ : ℝ := Real.arccos x.1
      have hcosθ : Real.cos θ = x.1 := Real.cos_arccos x.2.1 x.2.2
      have hpt := has_pointwise_sum_fourier_series_of_summable hsum_fc (θ : AddCircle (2 * Real.pi))
      have hpos : Summable (fun k : ℕ ↦
          fourierCoeff (⇑g) k • fourier (k : ℤ) (θ : AddCircle (2 * Real.pi))) := by
        refine Summable.of_norm_bounded (hsum_fc.norm.comp_injective Nat.cast_injective) fun k ↦ ?_
        rw [norm_smul, Function.comp_apply]
        exact mul_le_of_le_one_right (norm_nonneg _)
          ((ContinuousMap.norm_coe_le_norm (fourier (k : ℤ)) _).trans_eq (fourier_norm (k : ℤ)))
      let negSucc : ℕ → ℤ := fun k ↦ -((k : ℤ) + 1)
      have hneg_inj : Function.Injective negSucc := fun i j hij ↦ by dsimp [negSucc] at hij; omega
      have hneg0 : Summable (fun k : ℕ ↦
          fourierCoeff (⇑g) (negSucc k) •
            fourier (negSucc k) (θ : AddCircle (2 * Real.pi))) := by
        refine Summable.of_norm_bounded (hsum_fc.norm.comp_injective hneg_inj) fun k ↦ ?_
        rw [norm_smul, Function.comp_apply]
        exact mul_le_of_le_one_right (norm_nonneg _) ((ContinuousMap.norm_coe_le_norm
          (fourier (negSucc k)) _).trans_eq (fourier_norm (negSucc k)))
      have hneg : HasSum (fun k : ℕ ↦ if k = 0 then (0 : ℂ) else
          fourierCoeff (⇑g) (-(k : ℤ)) • fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)))
          (∑' k : ℕ, fourierCoeff (⇑g) (negSucc k) •
            fourier (negSucc k) (θ : AddCircle (2 * Real.pi))) := by
        rw [← hasSum_nat_add_iff' 1]
        simp only [Finset.sum_range_one, ↓reduceIte, sub_zero, Nat.add_eq_zero_iff, one_ne_zero,
          and_false]
        exact hneg0.hasSum.congr_fun fun m ↦ by dsimp only [negSucc]; push_cast; rfl
      have hcomb := hpos.hasSum.add hneg
      have htot := HasSum.of_nat_of_neg_add_one
        (f := fun n : ℤ ↦ fourierCoeff (⇑g) n • fourier n (θ : AddCircle (2 * Real.pi)))
        hpos.hasSum (hneg0.hasSum.congr_fun fun k ↦ by dsimp only [negSucc])
      rw [htot.unique hpt, show g (θ : AddCircle (2 * Real.pi)) = G θ from
        AddCircle.liftPeriodic_coe G hG_per hG_cont θ] at hcomb
      have hre := hcomb.map Complex.reCLM Complex.reCLM.continuous
      simp only [G, hcosθ, Complex.reCLM_apply, Complex.ofReal_re] at hre
      refine Eq.trans ?_ hre.tsum_eq
      congr 1 with k
      simp only [Function.comp_def, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
        smul_eq_mul, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
        Complex.reCLM_apply, ← hcosθ, Polynomial.Chebyshev.T_real_cos, Int.cast_natCast]
      have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
      rcases eq_or_ne k 0 with rfl | hk0
      · simp [chebyshevSeriesCoeff_def, hfc 0]
      · simp only [chebyshevSeriesCoeff_def, hk0, ↓reduceIte, hfc (k : ℤ), hfc (-(k : ℤ)),
          Int.natAbs_natCast, Int.natAbs_neg, fourier_coe_apply]
        set ψ : ℂ := (((k : ℝ) * θ : ℝ) : ℂ)
        have he1 : 2 * ↑Real.pi * Complex.I * ↑(k : ℤ) * ↑θ / ↑(2 * Real.pi) = ψ * Complex.I := by
          dsimp only [ψ]; push_cast; field_simp [hpi]
        have he2 : 2 * ↑Real.pi * Complex.I * ↑(-(k : ℤ)) * ↑θ / ↑(2 * Real.pi) =
            -ψ * Complex.I := by dsimp only [ψ]; push_cast; field_simp [hpi]
        rw [he1, he2, ← mul_add,
          show Complex.exp (ψ * Complex.I) + Complex.exp (-ψ * Complex.I) = 2 * Complex.cos ψ by
            rw [Complex.cos]; ring,
          show ψ = (((k : ℝ) * θ : ℝ) : ℂ) from rfl, ← Complex.ofReal_cos]
        have hsimpl : ((Polynomial.Chebyshev.chebyshevCosCoeff f k / 2 : ℝ) : ℂ) *
              (2 * ↑(Real.cos (↑k * θ))) =
            ((Polynomial.Chebyshev.chebyshevCosCoeff f k * Real.cos (↑k * θ) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hsimpl, Complex.ofReal_re]
    exact htsum_eq ▸ ha_sum.hasSum
  exact ⟨hsum_ser, hf_series⟩

/-- **Lipschitz Chebyshev series theorem**: every Lipschitz continuous function $f$ on $[-1, 1]$
has a unique uniformly convergent Chebyshev series representation
$f(x) = \sum_{k=0}^\infty a_k T_k(x)$ in $C([-1, 1], \mathbb{R})$, whose coefficients equal
`chebyshevSeriesCoeff f` and are absolutely summable ($\sum_{k=0}^\infty |a_k| < \infty$). -/
theorem existsUnique_chebyshevSeries_of_lipschitzOnWith {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzOnWith K f (Set.Icc (-1 : ℝ) 1)) :
    let f_cont : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
      ⟨fun x ↦ f x.1, hf.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2⟩
    Summable (fun k : ℕ ↦ |chebyshevSeriesCoeff f k|) ∧
      HasSum (fun k : ℕ ↦
        chebyshevSeriesCoeff f k •
          (Polynomial.Chebyshev.T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) f_cont ∧
      ∃! a : ℕ → ℝ, HasSum (fun k : ℕ ↦
        a k • (Polynomial.Chebyshev.T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) f_cont := by
  intro f_cont
  obtain ⟨hsum_ser, hf_series⟩ := hasSum_chebyshevSeriesCoeff_of_summable_cosCoeff hf.continuousOn
    (summable_abs_chebyshevCosCoeff_of_lipschitzOnWith hf)
  refine ⟨hsum_ser, hf_series, chebyshevSeriesCoeff f, hf_series, fun b hb ↦ ?_⟩
  ext k
  exact eq_chebyshevSeriesCoeff_of_hasSum hb (fun _ ↦ rfl) k

/-- **Algebraic Clenshaw--Curtis interpolation rate for bounded-variation $\nu$-th derivatives**:
for every smoothness order $\nu \ge 1$, there exists $C > 0$ such that every
$f \in C^{\nu - 1}([-1, 1])$ whose $(\nu - 1)$-th within-interval derivative has everywhere
within-interval derivative $f^{(\nu)}$ of total variation at most $V \ge 0$ satisfies
$\|f - L_n^{\mathrm{CC}} f\|_{C([-1, 1])} \le C V n^{-\nu}$ for all $n > \nu$. -/
theorem algebraic_clenshawCurtis_rate_of_boundedVariation {ν : ℕ} (hν : 1 ≤ ν) :
    ∃ C > 0, ∀ (f : ℝ → ℝ) (V : ℝ), 0 ≤ V →
      (hf : ContDiffOn ℝ (ν - 1) f (Set.Icc (-1) 1)) →
      (∀ x ∈ Set.Icc (-1) 1,
        HasDerivWithinAt (iteratedDerivWithin (ν - 1) f (Set.Icc (-1) 1))
          (iteratedDerivWithin ν f (Set.Icc (-1) 1) x) (Set.Icc (-1) 1) x) →
      eVariationOn (iteratedDerivWithin ν f (Set.Icc (-1) 1)) (Set.Icc (-1) 1) ≤
        ENNReal.ofReal V →
      ∀ n : ℕ, ν < n →
        ‖(⟨fun x ↦ f x.1,
            hf.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2⟩ :
              C(Set.Icc (-1 : ℝ) 1, ℝ)) -
          Polynomial.Chebyshev.clenshawCurtisProjector n
            ⟨fun x ↦ f x.1,
              hf.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2⟩‖ ≤
          C * V * (n : ℝ) ^ (-(ν : ℤ)) := by
  obtain ⟨C, hC, hrate⟩ :=
    Polynomial.Chebyshev.exists_norm_sub_clenshawCurtisProjector_le_of_boundedVariation hν
  refine ⟨C, hC, fun f V hV hf hderiv hvar n hνn ↦ ?_⟩
  refine (hrate f V hV hf hderiv hvar n hνn).trans_eq ?_
  rw [zpow_neg, zpow_natCast, div_eq_mul_inv]

/-- **Algebraic Clenshaw--Curtis interpolation rate on $C^{m,\alpha}([-1, 1])$**: for every
$m \in \mathbb{N}$ and $\alpha > 0$, there exists $C > 0$ such that every $f \in C^m([-1, 1])$
with $\alpha$-Hölder $m$-th within-interval derivative of constant $\kappa \ge 0$ satisfies
$\|f - L_n^{\mathrm{CC}} f\|_{C([-1, 1])} \le C \kappa (1 + \log n) / n^{m + \alpha}$ for all
$n \ge \max(1, m)$. -/
theorem algebraic_clenshawCurtis_rate_of_holder (m : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ C > 0, ∀ (f : ℝ → ℝ) (κ : ℝ), 0 ≤ κ →
      (hf : ContDiffOn ℝ m f (Set.Icc (-1) 1)) →
      (∀ z ∈ Set.Icc (-1) 1, ∀ z' ∈ Set.Icc (-1) 1,
        |iteratedDerivWithin m f (Set.Icc (-1) 1) z -
          iteratedDerivWithin m f (Set.Icc (-1) 1) z'| ≤ κ * |z - z'| ^ α) →
      ∀ n : ℕ, max 1 m ≤ n →
        ‖(⟨fun x ↦ f x.1,
            hf.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2⟩ :
              C(Set.Icc (-1 : ℝ) 1, ℝ)) -
          Polynomial.Chebyshev.clenshawCurtisProjector n
            ⟨fun x ↦ f x.1,
              hf.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2⟩‖ ≤
          C * κ * (1 + Real.log n) / (n : ℝ) ^ ((m : ℝ) + α) :=
  Polynomial.Chebyshev.exists_norm_sub_clenshawCurtisProjector_le_of_holder m hα

/-- **Bernstein-ellipse geometric Chebyshev series and Clenshaw--Curtis rate**: if
$f \in C([-1, 1], \mathbb{R})$ extends holomorphically to `Complex.bernsteinEllipse ρ` ($\rho > 1$)
with $|F(w)| \le M$ on $\mathcal{E}_\rho$, then $f$ admits a uniformly convergent Chebyshev series
with $|a_0| \le M$ and $|a_k| \le 2 M \rho^{-k}$ ($k \ge 1$), and its Clenshaw--Curtis interpolants
satisfy $\|f - L_n^{\mathrm{CC}} f\|_{C([-1, 1])} \le \frac{4 M}{\rho - 1} \rho^{-n}$ for all
$n \ge 1$. -/
theorem geometric_clenshawCurtis_rate_of_bernsteinEllipse {ρ M : ℝ} (hρ : 1 < ρ)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_ext : ∀ x : Set.Icc (-1 : ℝ) 1, F (x.1 : ℂ) = (f x : ℂ))
    (hF_bound : ∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) :
    (∃ a : ℕ → ℝ, |a 0| ≤ M ∧ (∀ k : ℕ, 1 ≤ k → |a k| ≤ 2 * M * ρ ^ (-(k : ℤ))) ∧
      HasSum (fun k : ℕ ↦
        a k • (Polynomial.Chebyshev.T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) f) ∧
      ∀ {n : ℕ}, 1 ≤ n →
        ‖f - Polynomial.Chebyshev.clenshawCurtisProjector n f‖ ≤
          (4 * M / (ρ - 1)) * ρ ^ (-(n : ℤ)) :=
  ⟨Polynomial.Chebyshev.exists_chebyshevSeries_of_differentiableOn_bernsteinEllipse
    hρ f hF_diff hF_ext hF_bound, fun hn ↦
    (Polynomial.Chebyshev.norm_sub_clenshawCurtisProjector_le
      hρ f hF_diff hF_ext hF_bound hn).trans_eq (by ring)⟩

private lemma X_pow_mem_span_T (d : ℕ) :
    (Polynomial.X : ℝ[X]) ^ d ∈
      Submodule.span ℝ ((fun r : ℕ ↦ Polynomial.Chebyshev.T ℝ r) '' ↑(Finset.range (d + 1))) := by
  induction d with
  | zero =>
    rw [pow_zero]
    exact Submodule.subset_span ⟨0, by simp, by simp⟩
  | succ d ih =>
    rw [pow_succ']
    let V : Submodule ℝ ℝ[X] :=
      Submodule.span ℝ ((fun r : ℕ ↦ Polynomial.Chebyshev.T ℝ r) '' ↑(Finset.range (d + 2)))
    suffices hle :
        Submodule.span ℝ ((fun r : ℕ ↦ Polynomial.Chebyshev.T ℝ r) '' ↑(Finset.range (d + 1))) ≤
          V.comap (LinearMap.mulLeft ℝ Polynomial.X) from hle ih
    rw [Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    rw [Finset.mem_coe, Finset.mem_range] at hr
    change Polynomial.X * Polynomial.Chebyshev.T ℝ r ∈ V
    rcases r with _ | s
    · simp only [Nat.cast_zero, Polynomial.Chebyshev.T_zero, mul_one]
      exact Submodule.subset_span ⟨1, by simp, by simp⟩
    · have h1 := Polynomial.Chebyshev.T_add_one ℝ ((s : ℤ) + 1)
      rw [show (s : ℤ) + 1 + 1 = ((s + 2 : ℕ) : ℤ) by omega,
        show (s : ℤ) + 1 - 1 = (s : ℤ) by omega] at h1
      have h2 : (2 : ℝ) • (Polynomial.X * Polynomial.Chebyshev.T ℝ ((s + 1 : ℕ) : ℤ)) =
          Polynomial.Chebyshev.T ℝ ((s + 2 : ℕ) : ℤ) + Polynomial.Chebyshev.T ℝ (s : ℤ) := by
        rw [Polynomial.smul_eq_C_mul, Polynomial.C_ofNat]
        push_cast at h1 ⊢
        linear_combination -h1
      have hrec : Polynomial.X * Polynomial.Chebyshev.T ℝ ((s + 1 : ℕ) : ℤ) =
          (2⁻¹ : ℝ) • Polynomial.Chebyshev.T ℝ ((s + 2 : ℕ) : ℤ) +
            (2⁻¹ : ℝ) • Polynomial.Chebyshev.T ℝ (s : ℤ) := by
        rw [← smul_add, ← h2, inv_smul_smul₀ two_ne_zero]
      rw [hrec]
      exact V.add_mem
        (V.smul_mem _ (Submodule.subset_span ⟨s + 2, by simp; omega, rfl⟩))
        (V.smul_mem _ (Submodule.subset_span ⟨s, by simp; omega, rfl⟩))

private lemma chebyshevInnerCLM_toContinuousMapOn_eq_zero_of_mem_degreeLE {n k : ℕ}
    (hnk : n < k) {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ n) :
    chebyshevInnerCLM k (p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = 0 := by
  let L : ℝ[X] →ₗ[ℝ] ℝ :=
    (chebyshevInnerCLM k).toLinearMap.comp
      (Polynomial.toContinuousMapOnAlgHom (Set.Icc (-1 : ℝ) 1)).toLinearMap
  change p ∈ LinearMap.ker L
  have hspan_T :
      Submodule.span ℝ ((fun r : ℕ ↦ Polynomial.Chebyshev.T ℝ r) '' ↑(Finset.range (n + 1))) ≤
        LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨r, hr, rfl⟩
    rw [Finset.mem_coe, Finset.mem_range] at hr
    have hrk : r ≠ k := by omega
    change chebyshevInnerCLM k
      ((Polynomial.Chebyshev.T ℝ r).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) = 0
    rw [chebyshevInnerCLM_T, ite_eq_right_iff.mpr fun h ↦ absurd h hrk]
  rw [Polynomial.degreeLE_eq_span_X_pow, Finset.coe_image] at hp
  refine (Submodule.span_le.mpr ?_) hp
  rintro _ ⟨m, hm, rfl⟩
  rw [Finset.mem_coe, Finset.mem_range] at hm
  refine hspan_T ((Submodule.span_mono ?_) (X_pow_mem_span_T m))
  exact Set.image_mono (Finset.coe_subset.mpr (Finset.range_mono (by omega)))

private lemma norm_eval_T_le_pow_of_mem_bernsteinEllipse {ρ : ℝ} (hρ : 1 < ρ) (k : ℕ)
    {w : ℂ} (hw : w ∈ Complex.bernsteinEllipse ρ) :
    ‖(Polynomial.Chebyshev.T ℂ k).eval w‖ ≤ ρ ^ k := by
  rw [Complex.bernsteinEllipse_def] at hw
  rcases hw with ⟨z, ⟨hz1, hz2⟩, rfl⟩
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hz_pos : 0 < ‖z‖ := (inv_pos.mpr hρ0).trans hz1
  have hz0 : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hz_inv_lt : ‖z‖⁻¹ < ρ := (inv_lt_comm₀ hρ0 hz_pos).mp hz1
  rw [Complex.eval_chebyshevT_joukowsky hz0 k, zpow_natCast, zpow_neg, zpow_natCast,
    norm_div, Complex.norm_ofNat]
  have h1 : ‖z ^ k‖ ≤ ρ ^ k := by
    rw [norm_pow]; exact pow_le_pow_left₀ hz_pos.le hz2.le k
  have h2 : ‖(z ^ k)⁻¹‖ ≤ ρ ^ k := by
    rw [norm_inv, norm_pow, ← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hz_pos.le) hz_inv_lt.le k
  have hsum := (norm_add_le (z ^ k) (z ^ k)⁻¹).trans (add_le_add h1 h2)
  linarith

private lemma bestUniformError_le_norm_sub_clenshawCurtisProjector (n : ℕ)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    Polynomial.bestUniformError (-1) 1 n f ≤
      ‖f - Polynomial.Chebyshev.clenshawCurtisProjector n f‖ := by
  let p : ℝ[X] := Lagrange.interpolate Finset.univ (Polynomial.Chebyshev.clenshawCurtisNode n)
    (fun j ↦ f ⟨Polynomial.Chebyshev.clenshawCurtisNode n j,
      Polynomial.Chebyshev.clenshawCurtisNode_mem_Icc n j⟩)
  have hp_deg : p ∈ Polynomial.degreeLE ℝ n := by
    rw [← Polynomial.degreeLT_succ_eq_degreeLE, Polynomial.mem_degreeLT]
    have hlt : p.degree < ↑(Finset.univ : Finset (Fin (n + 1))).card :=
      Lagrange.degree_interpolate_lt _
        (Polynomial.Chebyshev.injective_clenshawCurtisNode n).injOn
    rw [Finset.card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hlt
    exact hlt
  have hp_eq : p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1) =
      Polynomial.Chebyshev.clenshawCurtisProjector n f := by
    rw [Polynomial.Chebyshev.clenshawCurtisProjector_def, Lagrange.nodalProjector_def]
  exact hp_eq ▸ Polynomial.bestUniformError_le_of_mem_degreeLE f hp_deg

/-- **Bernstein inverse theorem (analyticity from geometric polynomial approximation)**: if
$f \in C([-1, 1], \mathbb{R})$ satisfies
$E_n(f) = \inf_{\deg p \le n} \|f - p\|_{C([-1, 1])} \le K C^{-n}$ for all $n \ge 1$ with $C > 1$,
then for every $1 < \rho < C$, $f$ extends to a bounded holomorphic function $F$ on
`Complex.bernsteinEllipse ρ`. -/
theorem bernsteinEllipse_of_geometric_bestUniformError {C K : ℝ} (hC : 1 < C)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (herr : ∀ n : ℕ, 1 ≤ n → Polynomial.bestUniformError (-1) 1 n f ≤ K * C ^ (-(n : ℤ)))
    {ρ : ℝ} (hρ_gt : 1 < ρ) (hρ_lt : ρ < C) :
    ∃ M ≥ 0, ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ) ∧
      (∀ x : Set.Icc (-1 : ℝ) 1, F (x.1 : ℂ) = (f x : ℂ)) ∧
      (∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) := by
  have hC0 : 0 < C := zero_lt_one.trans hC
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ_gt
  have hK0 : 0 ≤ K :=
    (mul_nonneg_iff_of_pos_right (zpow_pos hC0 (-1 : ℤ))).mp
      ((Polynomial.bestUniformError_nonneg (-1) 1 1 f).trans (herr 1 le_rfl))
  let f_ext : ℝ → ℝ := fun x ↦ f (Set.projIcc (-1) 1 (by norm_num) x)
  have hf_ext_cont : Continuous f_ext := f.continuous.comp continuous_projIcc
  have hf_ext_eq : ∀ x : Set.Icc (-1 : ℝ) 1, f_ext x.1 = f x := fun x ↦
    congrArg f (Set.projIcc_of_mem (by norm_num) x.2)
  have hcoeff_bd : ∀ m : ℕ, 2 ≤ m →
      |Polynomial.Chebyshev.chebyshevCosCoeff f_ext m| ≤ 2 * K * C * (C⁻¹) ^ m := by
    intro m hm
    obtain ⟨p, hp_deg, hp_err⟩ := Polynomial.exists_bestUniformApproximant (-1) 1 (m - 1) f
    have horth := chebyshevInnerCLM_toContinuousMapOn_eq_zero_of_mem_degreeLE (k := m)
      (by omega) hp_deg
    have hinner_eq : chebyshevInnerCLM m f =
        (Real.pi / 2) * Polynomial.Chebyshev.chebyshevCosCoeff f_ext m := by
      have hcongr : (∫ θ in (0 : ℝ)..Real.pi,
          f ⟨Real.cos θ, Real.neg_one_le_cos θ, Real.cos_le_one θ⟩ * Real.cos ((m : ℝ) * θ)) =
          ∫ θ in (0 : ℝ)..Real.pi, f_ext (Real.cos θ) * Real.cos ((m : ℝ) * θ) :=
        intervalIntegral.integral_congr fun θ _ ↦ by
          rw [hf_ext_eq ⟨Real.cos θ, Real.neg_one_le_cos θ, Real.cos_le_one θ⟩]
      change (∫ θ in (0 : ℝ)..Real.pi,
          f ⟨Real.cos θ, Real.neg_one_le_cos θ, Real.cos_le_one θ⟩ * Real.cos ((m : ℝ) * θ)) = _
      rw [hcongr, Polynomial.Chebyshev.chebyshevCosCoeff_def]
      field_simp [Real.pi_ne_zero]
    have hsub_eq : chebyshevInnerCLM m f =
        chebyshevInnerCLM m (f - p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) := by
      rw [map_sub, horth, sub_zero]
    have hnorm_inner : |chebyshevInnerCLM m f| ≤
        Real.pi * (K * C ^ (-((m - 1 : ℕ) : ℤ))) := by
      rw [hsub_eq, ← Real.norm_eq_abs]
      calc ‖chebyshevInnerCLM m (f - p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1))‖
          ≤ ‖chebyshevInnerCLM m‖ * ‖f - p.toContinuousMapOn (Set.Icc (-1 : ℝ) 1)‖ :=
            (chebyshevInnerCLM m).le_opNorm _
        _ ≤ Real.pi * Polynomial.bestUniformError (-1) 1 (m - 1) f := by
            rw [hp_err]
            exact mul_le_mul_of_nonneg_right
              (LinearMap.mkContinuous_norm_le _ Real.pi_pos.le _)
              (Polynomial.bestUniformError_nonneg (-1) 1 (m - 1) f)
        _ ≤ Real.pi * (K * C ^ (-((m - 1 : ℕ) : ℤ))) :=
            mul_le_mul_of_nonneg_left (herr (m - 1) (by omega)) Real.pi_pos.le
    have hzpow : C ^ (-((m - 1 : ℕ) : ℤ)) = C * (C⁻¹) ^ m := by
      have hm1 : (-((m - 1 : ℕ) : ℤ)) = 1 - (m : ℤ) := by omega
      rw [hm1, zpow_sub₀ hC0.ne', zpow_one, zpow_natCast, div_eq_mul_inv, inv_pow]
    rw [hinner_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2), hzpow]
      at hnorm_inner
    exact le_of_mul_le_mul_left (a := Real.pi / 2) (by linarith) (by positivity)
  have hinv_lt : C⁻¹ < 1 := inv_lt_one_of_one_lt₀ hC
  have hsum_cos : Summable (fun k : ℕ ↦ |Polynomial.Chebyshev.chebyshevCosCoeff f_ext k|) := by
    rw [← summable_nat_add_iff 2]
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun j ↦ hcoeff_bd (j + 2) (by omega)) ?_
    exact (summable_nat_add_iff 2).mpr
      ((summable_geometric_of_lt_one (inv_nonneg.mpr hC0.le) hinv_lt).mul_left (2 * K * C))
  obtain ⟨_, hf_series_ext⟩ :=
    hasSum_chebyshevSeriesCoeff_of_summable_cosCoeff hf_ext_cont.continuousOn hsum_cos
  have hf_series : HasSum (fun k : ℕ ↦
      chebyshevSeriesCoeff f_ext k •
        (Polynomial.Chebyshev.T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) f := by
    convert hf_series_ext using 1
    ext x
    exact (hf_ext_eq x).symm
  set a : ℕ → ℝ := chebyshevSeriesCoeff f_ext
  let u : ℕ → ℝ := fun k ↦ |a k| * ρ ^ k
  have hu_sum : Summable u := by
    rw [← summable_nat_add_iff 2]
    have hmaj : Summable (fun j : ℕ ↦ 2 * K * C * (ρ / C) ^ (j + 2)) :=
      (summable_nat_add_iff 2).mpr
        ((summable_geometric_of_lt_one (div_nonneg hρ0.le hC0.le)
          ((div_lt_one hC0).mpr hρ_lt)).mul_left (2 * K * C))
    refine Summable.of_nonneg_of_le
      (fun j ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hρ0.le _)) (fun j ↦ ?_) hmaj
    dsimp only [u, a]
    rw [chebyshevSeriesCoeff_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega : j + 2 ≠ 0)]
    calc |Polynomial.Chebyshev.chebyshevCosCoeff f_ext (j + 2)| * ρ ^ (j + 2)
        ≤ (2 * K * C * (C⁻¹) ^ (j + 2)) * ρ ^ (j + 2) :=
          mul_le_mul_of_nonneg_right (hcoeff_bd (j + 2) (by omega)) (pow_nonneg hρ0.le _)
      _ = 2 * K * C * (ρ / C) ^ (j + 2) := by
          rw [div_eq_mul_inv, mul_pow]; ring
  let term : ℕ → ℂ → ℂ := fun k w ↦ (a k : ℂ) * (Polynomial.Chebyshev.T ℂ k).eval w
  let F : ℂ → ℂ := fun w ↦ ∑' k : ℕ, term k w
  let M : ℝ := ∑' k : ℕ, u k
  have hM0 : 0 ≤ M := tsum_nonneg fun k ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hρ0.le k)
  have hterm_diff : ∀ k : ℕ, DifferentiableOn ℂ (term k) (Complex.bernsteinEllipse ρ) := by
    intro k
    have heq : term k = fun w ↦ (Polynomial.C (a k : ℂ) * Polynomial.Chebyshev.T ℂ k).eval w := by
      ext w; simp [term]
    rw [heq]
    exact (Polynomial.C (a k : ℂ) * Polynomial.Chebyshev.T ℂ k).differentiableOn
  have hterm_le : ∀ (k : ℕ) (w : ℂ), w ∈ Complex.bernsteinEllipse ρ → ‖term k w‖ ≤ u k := by
    intro k w hw
    dsimp only [term, u]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_eval_T_le_pow_of_mem_bernsteinEllipse hρ_gt k hw)
      (abs_nonneg _)
  refine ⟨M, hM0, F,
    Complex.differentiableOn_tsum_of_summable_norm hu_sum hterm_diff
      (Complex.isOpen_bernsteinEllipse hρ_gt) hterm_le,
    fun x ↦ ?_, fun w hw ↦ ?_⟩
  · have heval := (hf_series.map (ContinuousMap.evalCLM ℝ x)
      (ContinuousMap.evalCLM ℝ x).continuous).map Complex.ofRealCLM Complex.ofRealCLM.continuous
    have hcongr : HasSum (fun k : ℕ ↦ term k (x.1 : ℂ)) (f x : ℂ) := by
      refine heval.congr_fun fun k ↦ ?_
      simp only [Function.comp_apply, ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
        smul_eq_mul, Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
        Complex.ofRealCLM_apply, Complex.ofReal_mul, term, a,
        Polynomial.Chebyshev.complex_ofReal_eval_T]
    exact hcongr.tsum_eq
  · have hnorm_w : Summable (fun k : ℕ ↦ ‖term k w‖) :=
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ hterm_le k w hw) hu_sum
    exact (norm_tsum_le_tsum_norm hnorm_w).trans
      (hnorm_w.tsum_le_tsum (fun k ↦ hterm_le k w hw) hu_sum)

/-- **Bernstein inverse theorem for Clenshaw--Curtis interpolation**: if
$f \in C([-1, 1], \mathbb{R})$ satisfies $\|f - L_n^{\mathrm{CC}} f\|_{C([-1, 1])} \le K C^{-n}$ for
all $n \ge 1$ with $C > 1$, then for every $1 < \rho < C$, $f$ extends to a bounded holomorphic
function $F$ on `Complex.bernsteinEllipse ρ`. -/
theorem bernsteinEllipse_of_geometric_clenshawCurtis {C K : ℝ} (hC : 1 < C)
    (f : C(Set.Icc (-1 : ℝ) 1, ℝ))
    (herr : ∀ n : ℕ, 1 ≤ n →
      ‖f - Polynomial.Chebyshev.clenshawCurtisProjector n f‖ ≤ K * C ^ (-(n : ℤ)))
    {ρ : ℝ} (hρ_gt : 1 < ρ) (hρ_lt : ρ < C) :
    ∃ M ≥ 0, ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ) ∧
      (∀ x : Set.Icc (-1 : ℝ) 1, F (x.1 : ℂ) = (f x : ℂ)) ∧
      (∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M) :=
  bernsteinEllipse_of_geometric_bestUniformError hC f
    (fun n hn ↦ (bestUniformError_le_norm_sub_clenshawCurtisProjector n f).trans (herr n hn))
    hρ_gt hρ_lt

/-- **Equivalence of geometric Clenshaw--Curtis accuracy and Bernstein-ellipse analyticity**: for
any $f \in C([-1, 1], \mathbb{R})$, the Clenshaw--Curtis interpolants $L_n^{\mathrm{CC}} f$ converge
at a geometric rate $\mathcal{O}(C^{-n})$ ($C > 1$) if and only if $f$ extends to a bounded
holomorphic function on an open Bernstein ellipse `Complex.bernsteinEllipse ρ` ($\rho > 1$). -/
theorem exists_geometric_clenshawCurtis_iff_bernsteinEllipse (f : C(Set.Icc (-1 : ℝ) 1, ℝ)) :
    (∃ C > 1, ∃ K ≥ 0, ∀ n : ℕ, 1 ≤ n →
      ‖f - Polynomial.Chebyshev.clenshawCurtisProjector n f‖ ≤ K * C ^ (-(n : ℤ))) ↔
    (∃ ρ > 1, ∃ M ≥ 0, ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ) ∧
      (∀ x : Set.Icc (-1 : ℝ) 1, F (x.1 : ℂ) = (f x : ℂ)) ∧
      (∀ w ∈ Complex.bernsteinEllipse ρ, ‖F w‖ ≤ M)) := by
  constructor
  · rintro ⟨C, hC, K, -, herr⟩
    obtain ⟨M, hM, F, hF_diff, hF_ext, hF_bd⟩ :=
      bernsteinEllipse_of_geometric_clenshawCurtis hC f herr
        (ρ := (1 + C) / 2) (by linarith) (by linarith)
    exact ⟨(1 + C) / 2, by linarith, M, hM, F, hF_diff, hF_ext, hF_bd⟩
  · rintro ⟨ρ, hρ, M, hM, F, hF_diff, hF_ext, hF_bd⟩
    exact ⟨ρ, hρ, 4 * M / (ρ - 1), div_nonneg (by positivity) (sub_pos.mpr hρ).le,
      fun n hn ↦ (geometric_clenshawCurtis_rate_of_bernsteinEllipse hρ f hF_diff hF_ext hF_bd).2 hn⟩

/-! #### The Runge Function Benchmark on $[-1, 1]$ -/

/-- The real Runge benchmark function $f(x) = (1 + 25 x^2)^{-1}$. -/
noncomputable def rungeFun (x : ℝ) : ℝ := (1 + 25 * x ^ 2)⁻¹

/-- Function-level definitional equation for `rungeFun`. -/
theorem rungeFun_def : rungeFun = fun x : ℝ ↦ (1 + 25 * x ^ 2)⁻¹ := by rfl

/-- Pointwise evaluation formula for `rungeFun`. -/
@[simp, grind =] theorem rungeFun_apply (x : ℝ) : rungeFun x = (1 + 25 * x ^ 2)⁻¹ := by rfl

/-- `rungeFun` is infinitely differentiable on $\mathbb{R}$. -/
theorem contDiff_rungeFun : ContDiff ℝ (⊤ : ℕ∞) rungeFun := by
  rw [rungeFun_def]
  exact (contDiff_const.add (contDiff_const.mul (contDiff_id.pow 2))).inv fun x ↦ by positivity

/-- The continuous restriction of `rungeFun` to $[-1, 1]$ in `C(Set.Icc (-1 : ℝ) 1, ℝ)`. -/
noncomputable def rungeContinuousMap : C(Set.Icc (-1 : ℝ) 1, ℝ) :=
  ⟨fun x ↦ rungeFun x.1, contDiff_rungeFun.continuous.comp continuous_subtype_val⟩

/-- Definitional equation for `rungeContinuousMap`. -/
theorem rungeContinuousMap_def :
    rungeContinuousMap =
      ⟨fun x ↦ rungeFun x.1, contDiff_rungeFun.continuous.comp continuous_subtype_val⟩ := by rfl

/-- Pointwise evaluation of `rungeContinuousMap` on $[-1, 1]$. -/
@[simp, grind =] theorem rungeContinuousMap_apply (x : Set.Icc (-1 : ℝ) 1) :
    rungeContinuousMap x = (1 + 25 * x.1 ^ 2)⁻¹ := by rfl

/-- The complex extension $F(z) = (1 + 25 z^2)^{-1}$ of the Runge function. -/
noncomputable def complexRungeFun (z : ℂ) : ℂ := (1 + 25 * z ^ 2)⁻¹

/-- Function-level definitional equation for `complexRungeFun`. -/
theorem complexRungeFun_def : complexRungeFun = fun z : ℂ ↦ (1 + 25 * z ^ 2)⁻¹ := by rfl

/-- Pointwise evaluation formula for `complexRungeFun`. -/
@[simp, grind =] theorem complexRungeFun_apply (z : ℂ) :
    complexRungeFun z = (1 + 25 * z ^ 2)⁻¹ := by rfl

/-- `complexRungeFun` restricts to `rungeContinuousMap` on $[-1, 1] \subset \mathbb{C}$. -/
theorem complexRungeFun_ofReal_Icc (x : Set.Icc (-1 : ℝ) 1) :
    complexRungeFun (x.1 : ℂ) = (rungeContinuousMap x : ℂ) := by
  simp [complexRungeFun_apply, rungeContinuousMap_apply]

/-- The denominator $1 + 25 z^2$ of `complexRungeFun` vanishes precisely at $z = \pm i / 5$. -/
theorem one_add_twentyFive_mul_sq_eq_zero_iff (z : ℂ) :
    1 + 25 * z ^ 2 = 0 ↔ z = Complex.I / 5 ∨ z = -Complex.I / 5 := by
  have hfac : (1 + 25 * z ^ 2 : ℂ) = 25 * (z - Complex.I / 5) * (z + Complex.I / 5) := by
    have hI2 : (Complex.I / 5) ^ 2 = -(1 / 25 : ℂ) := by
      rw [div_pow, Complex.I_sq]; norm_num
    calc (1 + 25 * z ^ 2 : ℂ) = 25 * z ^ 2 - 25 * (Complex.I / 5) ^ 2 := by rw [hI2]; ring
      _ = 25 * (z - Complex.I / 5) * (z + Complex.I / 5) := by ring
  rw [hfac, mul_eq_zero, mul_eq_zero]
  simp [sub_eq_zero, add_eq_zero_iff_eq_neg, neg_div]

/-- On the horizontal strip $\|\mathrm{Im}\,z\| < 1 / 5$, the denominator $1 + 25 z^2$ is strictly
bounded away from zero in real part and hence never vanishes. -/
theorem one_add_twentyFive_mul_sq_ne_zero_of_norm_im_lt {z : ℂ} (hz : ‖z.im‖ < 1 / 5) :
    1 + 25 * z ^ 2 ≠ 0 := by
  intro h0
  have hre : (1 + 25 * z ^ 2).re = 1 + 25 * z.re ^ 2 - 25 * z.im ^ 2 := by simp [sq]; ring
  rw [Real.norm_eq_abs] at hz
  have him_sq : z.im ^ 2 < (1 / 5 : ℝ) ^ 2 := by
    rw [← sq_abs]; exact pow_lt_pow_left₀ hz (abs_nonneg _) two_ne_zero
  have hpos : 0 < (1 + 25 * z ^ 2).re := by rw [hre]; nlinarith [sq_nonneg z.re]
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- For every Bernstein parameter $1 < \rho < (1 + \sqrt{26}) / 5$, `complexRungeFun` is
holomorphic and uniformly bounded on `Complex.bernsteinEllipse ρ`. -/
theorem differentiableOn_and_bounded_complexRungeFun {ρ : ℝ} (hρ_gt : 1 < ρ)
    (hρ_lt : ρ < (1 + Real.sqrt 26) / 5) :
    DifferentiableOn ℂ complexRungeFun (Complex.bernsteinEllipse ρ) ∧
      0 < (1 - 25 * Complex.bernsteinSemiMinor ρ ^ 2)⁻¹ ∧
      ∀ w ∈ Complex.bernsteinEllipse ρ,
        ‖complexRungeFun w‖ ≤ (1 - 25 * Complex.bernsteinSemiMinor ρ ^ 2)⁻¹ := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ_gt
  have hb_pos : 0 < Complex.bernsteinSemiMinor ρ := Complex.bernsteinSemiMinor_pos hρ_gt
  have hb_lt : Complex.bernsteinSemiMinor ρ < 1 / 5 := by
    rw [Complex.bernsteinSemiMinor_def, div_lt_iff₀ two_pos]
    have hsq : (5 * ρ - 1) ^ 2 < 26 := by
      calc (5 * ρ - 1) ^ 2 < (Real.sqrt 26) ^ 2 :=
            pow_lt_pow_left₀ (by linarith) (by linarith) two_ne_zero
        _ = 26 := Real.sq_sqrt (by norm_num)
    have hquad : 5 * ρ ^ 2 - 5 < 2 * ρ := by nlinarith
    have hdiff : 1 / 5 * 2 - (ρ - ρ⁻¹) = (2 * ρ - (5 * ρ ^ 2 - 5)) / (5 * ρ) := by
      field_simp [hρ0.ne']
    have hpos_diff : 0 < (2 * ρ - (5 * ρ ^ 2 - 5)) / (5 * ρ) :=
      div_pos (by linarith) (by positivity)
    linarith
  have hgap : 0 < 1 - 25 * Complex.bernsteinSemiMinor ρ ^ 2 := by
    have hsq := pow_lt_pow_left₀ hb_lt hb_pos.le two_ne_zero
    nlinarith
  have hw_im : ∀ w ∈ Complex.bernsteinEllipse ρ, |w.im| < Complex.bernsteinSemiMinor ρ := by
    intro w hw
    rw [Complex.mem_bernsteinEllipse_iff hρ_gt] at hw
    have him_div : (w.im / Complex.bernsteinSemiMinor ρ) ^ 2 < 1 ^ 2 := by
      nlinarith [sq_nonneg (w.re / Complex.bernsteinSemiMajor ρ)]
    have habs_div : |w.im / Complex.bernsteinSemiMinor ρ| < 1 := by
      simpa using sq_lt_sq.mp him_div
    rwa [abs_div, abs_of_pos hb_pos, div_lt_one hb_pos] at habs_div
  refine ⟨fun w hw ↦ ?_, inv_pos.mpr hgap, fun w hw ↦ ?_⟩
  · have hne : 1 + 25 * w ^ 2 ≠ 0 :=
      one_add_twentyFive_mul_sq_ne_zero_of_norm_im_lt
        (by rw [Real.norm_eq_abs]; exact (hw_im w hw).trans hb_lt)
    exact ((differentiableAt_const (1 : ℂ)).add
      ((differentiableAt_const (25 : ℂ)).mul (differentiableAt_id.pow 2))).inv hne
      |>.differentiableWithinAt
  · have hw_sq : w.im ^ 2 ≤ Complex.bernsteinSemiMinor ρ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hw_im w hw).le 2
    have hre_ge : 1 - 25 * Complex.bernsteinSemiMinor ρ ^ 2 ≤ (1 + 25 * w ^ 2).re := by
      have hre : (1 + 25 * w ^ 2).re = 1 + 25 * w.re ^ 2 - 25 * w.im ^ 2 := by simp [sq]; ring
      rw [hre]; nlinarith [sq_nonneg w.re]
    rw [complexRungeFun_apply, norm_inv]
    exact inv_anti₀ hgap (hre_ge.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))

/-- **Sharp Bernstein-ellipse Clenshaw--Curtis decay for the Runge function**: for every
$1 < \rho < (1 + \sqrt{26}) / 5$, there exists $K > 0$ such that
$\|f_{\mathrm{Runge}} - L_n^{\mathrm{CC}} f_{\mathrm{Runge}}\|_{C([-1, 1])} \le K \rho^{-n}$ for
all $n \ge 1$. -/
theorem exists_geometric_clenshawCurtis_runge_of_lt {ρ : ℝ} (hρ_gt : 1 < ρ)
    (hρ_lt : ρ < (1 + Real.sqrt 26) / 5) :
    ∃ K > 0, ∀ n : ℕ, 1 ≤ n →
      ‖rungeContinuousMap - Polynomial.Chebyshev.clenshawCurtisProjector n rungeContinuousMap‖ ≤
        K * ρ ^ (-(n : ℤ)) := by
  obtain ⟨hdiff, hM_pos, hbd⟩ := differentiableOn_and_bounded_complexRungeFun hρ_gt hρ_lt
  set M : ℝ := (1 - 25 * Complex.bernsteinSemiMinor ρ ^ 2)⁻¹
  exact ⟨4 * M / (ρ - 1), div_pos (by positivity) (sub_pos.mpr hρ_gt), fun n hn ↦
    (geometric_clenshawCurtis_rate_of_bernsteinEllipse hρ_gt rungeContinuousMap hdiff
      complexRungeFun_ofReal_Icc hbd).2 hn⟩

/-- **Concrete geometric Clenshaw--Curtis bound for the Runge function at $\rho = 11 / 10$**:
there exists $K > 0$ such that for all $n \ge 1$,
$\|f_{\mathrm{Runge}} - L_n^{\mathrm{CC}} f_{\mathrm{Runge}}\|_{C([-1, 1])} \le
K (11 / 10)^{-n}$. -/
theorem exists_geometric_clenshawCurtis_runge :
    ∃ K > 0, ∀ n : ℕ, 1 ≤ n →
      ‖rungeContinuousMap - Polynomial.Chebyshev.clenshawCurtisProjector n rungeContinuousMap‖ ≤
        K * (11 / 10 : ℝ) ^ (-(n : ℤ)) := by
  apply exists_geometric_clenshawCurtis_runge_of_lt (by norm_num)
  have h5 : (5 : ℝ) < Real.sqrt 26 := by
    rw [show (5 : ℝ) = Real.sqrt (5 ^ 2) from (Real.sqrt_sq (by norm_num)).symm]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-! ### Part 2: Geometric Mesh Refinement and Classical $C$-Order Classification -/

/-- Geometric mesh refinement $h_n = h_0 r^{-n}$ starting from initial mesh size $h_0$ with
refinement ratio $r$. -/
noncomputable def refinedMesh (h₀ r : ℝ) (n : ℕ) : ℝ := h₀ * r ^ (-(n : ℤ))

/-- Explicit formula for `refinedMesh`. -/
theorem refinedMesh_def (h₀ r : ℝ) (n : ℕ) : refinedMesh h₀ r n = h₀ * r ^ (-(n : ℤ)) := by rfl

/-- Pointwise evaluation of `refinedMesh`. -/
@[simp, grind =] theorem refinedMesh_apply (h₀ r : ℝ) (n : ℕ) :
    refinedMesh h₀ r n = h₀ * r ^ (-(n : ℤ)) := by rfl

/-- Initial mesh size `refinedMesh h₀ r 0 = h₀`. -/
theorem refinedMesh_zero (h₀ r : ℝ) : refinedMesh h₀ r 0 = h₀ := by simp

/-- One-step mesh refinement recurrence `refinedMesh h₀ r (n + 1) = refinedMesh h₀ r n * r⁻¹`
for $r \neq 0$. -/
theorem refinedMesh_succ (h₀ : ℝ) {r : ℝ} (hr : r ≠ 0) (n : ℕ) :
    refinedMesh h₀ r (n + 1) = refinedMesh h₀ r n * r⁻¹ := by
  rw [refinedMesh_def, refinedMesh_def, Nat.cast_succ, neg_add, zpow_add₀ hr, zpow_neg_one,
    mul_assoc]

/-- The pure geometric error model $e_s = C^{-s}$ ($s \in \mathbb{N}$). -/
noncomputable def geomError (C : ℝ) (s : ℕ) : ℝ := C ^ (-(s : ℤ))

/-- Explicit formula for `geomError`. -/
theorem geomError_def (C : ℝ) (s : ℕ) : geomError C s = C ^ (-(s : ℤ)) := by rfl

/-- Pointwise evaluation of `geomError`. -/
@[simp, grind =] theorem geomError_apply (C : ℝ) (s : ℕ) : geomError C s = C ^ (-(s : ℤ)) := by rfl

/-- Initial geometric error `geomError C 0 = 1`. -/
theorem geomError_zero (C : ℝ) : geomError C 0 = 1 := by simp

/-- One-step recurrence `geomError C (s + 1) = geomError C s * C⁻¹` for $C \neq 0$. -/
theorem geomError_succ {C : ℝ} (hC : C ≠ 0) (s : ℕ) :
    geomError C (s + 1) = geomError C s * C⁻¹ := by
  simpa [refinedMesh_def, geomError_def] using refinedMesh_succ 1 hC s

/-- Algebraic powers of a geometrically refined mesh equal a scaled geometric sequence:
for $h_0 \ge 0$ and $r > 0$, $(h_0 r^{-n})^\alpha = h_0^\alpha (r^\alpha)^{-n}$. -/
theorem refinedMesh_rpow_eq_geomError {h₀ r : ℝ} (hh₀ : 0 ≤ h₀) (hr : 0 < r) (α : ℝ) (n : ℕ) :
    (refinedMesh h₀ r n) ^ α = h₀ ^ α * geomError (r ^ α) n := by
  rw [refinedMesh_def, geomError_def, Real.mul_rpow hh₀ (zpow_nonneg hr.le _), ← Real.rpow_intCast,
    ← Real.rpow_mul hr.le, mul_comm (((-(n : ℤ)) : ℤ) : ℝ) α, Real.rpow_mul hr.le,
    Real.rpow_intCast]

/-- **Geometric recasting of algebraic mesh discretization errors**: if $|e_n| \le K h_n^\alpha$
along $h_n = h_0 r^{-n}$ with $h_0 > 0$, $r > 1$, $\alpha > 0$, and $K \ge 0$, then
$C = r^\alpha > 1$, $K h_0^\alpha \ge 0$, and $|e_n| \le K h_0^\alpha C^{-n}$ for all
$n \in \mathbb{N}$. -/
theorem discretization_error_geometric_recast {e : ℕ → ℝ} {h₀ r α K : ℝ}
    (hh₀ : 0 < h₀) (hr : 1 < r) (hα : 0 < α) (hK : 0 ≤ K)
    (he : ∀ n : ℕ, |e n| ≤ K * (refinedMesh h₀ r n) ^ α) :
    1 < r ^ α ∧ 0 ≤ K * h₀ ^ α ∧ ∀ n : ℕ, |e n| ≤ K * h₀ ^ α * (r ^ α) ^ (-(n : ℤ)) := by
  refine ⟨Real.one_lt_rpow hr hα, mul_nonneg hK (Real.rpow_nonneg hh₀.le α), fun n ↦ ?_⟩
  refine (he n).trans_eq ?_
  rw [refinedMesh_rpow_eq_geomError hh₀.le (zero_lt_one.trans hr) α n, geomError_def, mul_assoc]

/-- **Classical $C$-order of convergence**: a sequence $e : \mathbb{N} \to \mathbb{R}$ converges
with classical $C$-order $p > 0$ and asymptotic error constant $Q > 0$ if
$\lim_{s \to \infty} e_{s+1} / e_s^p = Q$. -/
def HasCOrder (e : ℕ → ℝ) (p Q : ℝ) : Prop :=
  0 < p ∧ 0 < Q ∧ Tendsto (fun s : ℕ ↦ e (s + 1) / (e s) ^ p) atTop (𝓝 Q)

/-- Definitional unfolding of `HasCOrder`. -/
theorem hasCOrder_def (e : ℕ → ℝ) (p Q : ℝ) :
    HasCOrder e p Q =
      (0 < p ∧ 0 < Q ∧ Tendsto (fun s : ℕ ↦ e (s + 1) / (e s) ^ p) atTop (𝓝 Q)) := by rfl

/-- Logical characterization of `HasCOrder`. -/
@[simp, grind =] theorem hasCOrder_iff (e : ℕ → ℝ) (p Q : ℝ) :
    HasCOrder e p Q ↔
      0 < p ∧ 0 < Q ∧ Tendsto (fun s : ℕ ↦ e (s + 1) / (e s) ^ p) atTop (𝓝 Q) := Iff.rfl

/-- For a fixed order $p$, the asymptotic constant $Q$ in `HasCOrder e p Q` is unique. -/
theorem HasCOrder.unique_const {e : ℕ → ℝ} {p Q₁ Q₂ : ℝ}
    (h₁ : HasCOrder e p Q₁) (h₂ : HasCOrder e p Q₂) : Q₁ = Q₂ :=
  tendsto_nhds_unique h₁.2.2 h₂.2.2

private lemma rpow_neg_succ_div_rpow {C : ℝ} (hC : 0 < C) (p : ℝ) (s : ℝ) :
    C ^ (-(s + 1)) / (C ^ (-s)) ^ p = C ^ (s * (p - 1) - 1) := by
  rw [← Real.rpow_mul hC.le, ← Real.rpow_sub hC]; congr 1; ring

/-- Exact sequence ratio identity for `geomError C`: for $C > 0$, $p \in \mathbb{R}$, and
$s \in \mathbb{N}$, `geomError C (s + 1) / (geomError C s) ^ p = C ^ ((s : ℝ) * (p - 1) - 1)`. -/
theorem geomError_ratio_rpow {C : ℝ} (hC : 0 < C) (p : ℝ) (s : ℕ) :
    geomError C (s + 1) / (geomError C s) ^ p = C ^ ((s : ℝ) * (p - 1) - 1) := by
  rw [geomError_def, geomError_def, ← Real.rpow_intCast, ← Real.rpow_intCast]; push_cast
  simpa [neg_add_rev, add_comm] using rpow_neg_succ_div_rpow hC p (s : ℝ)

/-- For every $C > 0$, `geomError C` has classical $C$-order $p = 1$ with $Q_1 = C^{-1}$. -/
theorem hasCOrder_geomError_one_of_pos {C : ℝ} (hC : 0 < C) : HasCOrder (geomError C) 1 C⁻¹ := by
  rw [hasCOrder_iff]; refine ⟨zero_lt_one, inv_pos.mpr hC, ?_⟩
  have hconst : (fun s : ℕ ↦ geomError C (s + 1) / (geomError C s) ^ (1 : ℝ)) = fun _ ↦ C⁻¹ := by
    ext s; rw [geomError_ratio_rpow hC 1 s]; simp [Real.rpow_neg_one]
  rw [hconst]; exact tendsto_const_nhds

/-- **(a) Linear $C$-order for $C > 1$ and $p = 1$**: `HasCOrder (geomError C) 1 C⁻¹` holds and
$C^{-1} \in (0, 1)$. -/
theorem hasCOrder_geomError_one {C : ℝ} (hC : 1 < C) :
    HasCOrder (geomError C) 1 C⁻¹ ∧ C⁻¹ ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨hasCOrder_geomError_one_of_pos (zero_lt_one.trans hC),
    inv_pos.mpr (zero_lt_one.trans hC), inv_lt_one_of_one_lt₀ hC⟩

/-- **(b) Divergence to $+\infty$ for $C > 1$ and $p > 1$**: the ratio
`geomError C (s + 1) / (geomError C s) ^ p` tends to `atTop`. -/
theorem tendsto_geomError_ratio_atTop_of_one_lt {C p : ℝ} (hC : 1 < C) (hp : 1 < p) :
    Tendsto (fun s : ℕ ↦ geomError C (s + 1) / (geomError C s) ^ p) atTop atTop := by
  have hC0 : 0 < C := zero_lt_one.trans hC
  have heq : (fun s : ℕ ↦ geomError C (s + 1) / (geomError C s) ^ p) =
      fun s : ℕ ↦ Real.exp (Real.log C * (p - 1) * (s : ℝ) - Real.log C) := by
    ext s; rw [geomError_ratio_rpow hC0 p s, Real.rpow_def_of_pos hC0]; congr 1; ring
  rw [heq]
  exact Real.tendsto_exp_atTop.comp
    ((Tendsto.const_mul_atTop (mul_pos (Real.log_pos hC) (sub_pos.mpr hp))
      tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)

/-- When $C > 1$ and $p > 1$, no finite limit $Q \in \mathbb{R}$ exists for the $C$-order ratio. -/
theorem not_exists_tendsto_geomError_ratio_of_one_lt {C p : ℝ} (hC : 1 < C) (hp : 1 < p) :
    ¬ ∃ Q : ℝ, Tendsto (fun s : ℕ ↦ geomError C (s + 1) / (geomError C s) ^ p) atTop (𝓝 Q) := by
  rintro ⟨Q, hQ⟩
  have hev1 := hQ.eventually (gt_mem_nhds (lt_add_one Q))
  have hev2 := (tendsto_geomError_ratio_atTop_of_one_lt hC hp).eventually
    (eventually_gt_atTop (Q + 1))
  obtain ⟨s, hs1, hs2⟩ := (hev1.and hev2).exists
  exact lt_asymm hs1 hs2

/-- **(c) Convergence to $0$ for $C > 1$ and $p < 1$**: the ratio
`geomError C (s + 1) / (geomError C s) ^ p` tends to $0$. -/
theorem tendsto_geomError_ratio_zero_of_lt_one {C p : ℝ} (hC : 1 < C) (hp : p < 1) :
    Tendsto (fun s : ℕ ↦ geomError C (s + 1) / (geomError C s) ^ p) atTop (𝓝 0) := by
  have hC0 : 0 < C := zero_lt_one.trans hC
  have heq : (fun s : ℕ ↦ geomError C (s + 1) / (geomError C s) ^ p) =
      fun s : ℕ ↦ Real.exp (-(Real.log C * (1 - p) * (s : ℝ)) - Real.log C) := by
    ext s; rw [geomError_ratio_rpow hC0 p s, Real.rpow_def_of_pos hC0]; congr 1; ring
  rw [heq]
  have hlin : Tendsto (fun s : ℕ ↦ Real.log C * (1 - p) * (s : ℝ)) atTop atTop :=
    Tendsto.const_mul_atTop (mul_pos (Real.log_pos hC) (sub_pos.mpr hp)) tendsto_natCast_atTop_atTop
  exact Real.tendsto_exp_atBot.comp
    ((tendsto_neg_atTop_atBot.comp hlin).atBot_add tendsto_const_nhds)

/-- **(d) Sharp $C$-order classification for geometric decay ($C > 1$)**: a positive finite limit
$Q = \lim_{s \to \infty} C^{-(s+1)} / (C^{-s})^p \in (0, \infty)$ exists if and only if $p = 1$,
in which case $Q = C^{-1} \in (0, 1)$. -/
theorem exists_pos_tendsto_geomError_ratio_iff {C : ℝ} (hC : 1 < C) (p : ℝ) :
    (∃ Q > 0, Tendsto (fun s : ℕ ↦ geomError C (s + 1) / (geomError C s) ^ p) atTop (𝓝 Q)) ↔
      p = 1 := by
  constructor
  · rintro ⟨Q, hQ_pos, hQ_lim⟩
    rcases lt_trichotomy p 1 with hp_lt | rfl | hp_gt
    · linarith [tendsto_nhds_unique hQ_lim (tendsto_geomError_ratio_zero_of_lt_one hC hp_lt)]
    · rfl
    · exact False.elim (not_exists_tendsto_geomError_ratio_of_one_lt hC hp_gt ⟨Q, hQ_lim⟩)
  · rintro rfl
    exact ⟨C⁻¹, (hasCOrder_geomError_one hC).2.1,
      ((hasCOrder_iff _ _ _).mp (hasCOrder_geomError_one hC).1).2.2⟩

/-- Equivalent `HasCOrder` characterization for `geomError C` ($C > 1$):
`HasCOrder (geomError C) p Q ↔ p = 1 ∧ Q = C⁻¹`. -/
theorem hasCOrder_geomError_iff {C : ℝ} (hC : 1 < C) (p Q : ℝ) :
    HasCOrder (geomError C) p Q ↔ p = 1 ∧ Q = C⁻¹ := by
  constructor
  · intro h
    have hp1 : p = 1 :=
      (exists_pos_tendsto_geomError_ratio_iff hC p).mp
        ⟨Q, ((hasCOrder_iff _ _ _).mp h).2.1, ((hasCOrder_iff _ _ _).mp h).2.2⟩
    subst hp1
    exact ⟨rfl, h.unique_const (hasCOrder_geomError_one hC).1⟩
  · rintro ⟨rfl, rfl⟩
    exact (hasCOrder_geomError_one hC).1

/-- For $C > 0$, `geomError C` has $C$-order $p = 1$ with asymptotic error constant $Q < 1$ if and
only if $C > 1$ and $Q = C^{-1}$. -/
theorem hasCOrder_geomError_one_and_lt_one_iff {C : ℝ} (hC : 0 < C) (Q : ℝ) :
    (HasCOrder (geomError C) 1 Q ∧ Q < 1) ↔ 1 < C ∧ Q = C⁻¹ := by
  constructor
  · rintro ⟨hord, hQ1⟩
    have hQ : Q = C⁻¹ := hord.unique_const (hasCOrder_geomError_one_of_pos hC)
    exact ⟨(inv_lt_one₀ hC).mp (hQ ▸ hQ1), hQ⟩
  · rintro ⟨hC1, rfl⟩
    exact ⟨(hasCOrder_geomError_one hC1).1, (hasCOrder_geomError_one hC1).2.2⟩

/-- Counterexample at $C = 1 \in (0, 1]$: `geomError 1` has $C$-order $p = 1$ with
$Q_1 = 1 \not< 1$. -/
theorem hasCOrder_geomError_base_one :
    HasCOrder (geomError 1) 1 1 ∧ ¬ ((1 : ℝ)⁻¹ < 1) :=
  ⟨by simpa only [inv_one] using hasCOrder_geomError_one_of_pos zero_lt_one, by norm_num⟩

/-- Counterexample at $C = 1 / 2 \in (0, 1)$: `geomError (1 / 2)` has $C$-order $p = 1$ with
$Q_1 = 2 > 1$, confirming that $C > 1$ is necessary for $Q_1 = C^{-1} < 1$. -/
theorem hasCOrder_geomError_base_half :
    HasCOrder (geomError (1 / 2)) 1 2 ∧ (1 : ℝ) < (1 / 2 : ℝ)⁻¹ := by
  refine ⟨?_, by norm_num⟩
  have h := hasCOrder_geomError_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rwa [show ((1 / 2 : ℝ)⁻¹) = 2 by norm_num] at h

end Papers.arxiv_2606_18118

end
