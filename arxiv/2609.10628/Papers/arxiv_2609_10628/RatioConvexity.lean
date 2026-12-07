module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Feng Qi, "Convexity of a ratio function
   involving polygamma functions and monotonicity of the sectional curvature of the Fisher--Rao
   manifold", arXiv:2609.10628 (v2), https://arxiv.org/abs/2609.10628. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Strict Convexity of a Shifted Ratio Function

This module formalizes the general strict convexity criterion for the shifted ratio function
$F_a(x) = \frac{1}{1 - f(x + a) / f(x)}$ on $(0, \infty)$ under standard Lean axioms, together
with the monotonicity properties of $\coth z$ and $z \coth z$ on $(0, \infty)$ and the two
counterexamples $f(x) = x^{-1/2}$ and $f(x) = x^{-1}$ showing sharpness of the upper bound
$H'(x) < 1$ where $H(x) = -f(x) / f'(x)$.
-/

public section

open Filter Set
open scoped ContDiff Interval Topology

namespace Papers.arxiv_2609_10628

/-! ### Shifted ratio definition -/

/-- The shifted ratio function $F_a(x) = \frac{1}{1 - f(x + a) / f(x)}$ associated to a real
function $f$ and shift $a$. -/
@[expose] noncomputable def shiftedRatio (f : ℝ → ℝ) (a x : ℝ) : ℝ :=
  1 / (1 - f (x + a) / f x)

/-- Definitional unfolding of `shiftedRatio`. -/
theorem shiftedRatio_def (f : ℝ → ℝ) (a x : ℝ) :
    shiftedRatio f a x = 1 / (1 - f (x + a) / f x) :=
  rfl

/-- Pointwise evaluation of `shiftedRatio`. -/
@[simp, grind =]
theorem shiftedRatio_apply (f : ℝ → ℝ) (a x : ℝ) :
    shiftedRatio f a x = 1 / (1 - f (x + a) / f x) :=
  rfl

/-! ### Monotonicity of hyperbolic cotangent functions on `(0, ∞)` -/

/-- Elementary strict inequality $z < \sinh z \cosh z$ for $0 < z$. -/
private lemma self_lt_sinh_mul_cosh {z : ℝ} (hz : 0 < z) :
    z < Real.sinh z * Real.cosh z := by
  let g : ℝ → ℝ := fun t ↦ Real.sinh t * Real.cosh t - t
  have hcont : ContinuousOn g (Icc 0 z) := by fun_prop
  have hderiv : ∀ t ∈ interior (Icc 0 z), 0 < deriv g t := by
    intro t ht
    rw [interior_Icc] at ht
    have hgt : HasDerivAt g (2 * Real.sinh t ^ 2) t := by
      convert ((Real.hasDerivAt_sinh t).mul (Real.hasDerivAt_cosh t)).sub (hasDerivAt_id' t)
        using 1
      have hpyth := Real.cosh_sq_sub_sinh_sq t
      linarith
    rw [hgt.deriv]
    exact mul_pos two_pos (sq_pos_of_pos (Real.sinh_pos_iff.mpr ht.1))
  have hmono : StrictMonoOn g (Icc 0 z) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 z) hcont hderiv
  have h0 : g 0 < g z := hmono (left_mem_Icc.mpr hz.le) (right_mem_Icc.mpr hz.le) hz
  simpa [g] using h0

/-- The function $G(z) = z \coth z$ is strictly increasing on $(0, \infty)$. -/
theorem strictMonoOn_mul_coth_Ioi :
    StrictMonoOn (fun z : ℝ ↦ z * Real.coth z) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro z hz
    exact (continuousAt_id.mul (Real.continuousAt_coth hz.ne')).continuousWithinAt
  · intro z hz
    rw [interior_Ioi] at hz
    have hd : HasDerivAt (fun t : ℝ ↦ t * Real.coth t)
        (1 * Real.coth z + z * (-1 / Real.sinh z ^ 2)) z :=
      (hasDerivAt_id' z).mul (Real.hasDerivAt_coth hz.ne')
    rw [hd.deriv, Real.coth_def]
    have hsh : Real.sinh z ≠ 0 := Real.sinh_ne_zero.mpr hz.ne'
    have hpos : 0 < (Real.sinh z * Real.cosh z - z) / Real.sinh z ^ 2 :=
      div_pos (sub_pos.mpr (self_lt_sinh_mul_cosh hz)) (sq_pos_of_pos (Real.sinh_pos_iff.mpr hz))
    convert hpos using 1
    field_simp [hsh]
    ring

/-- The hyperbolic cotangent $\coth z$ is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_coth_Ioi : StrictAntiOn Real.coth (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro z hz
    exact (Real.continuousAt_coth hz.ne').continuousWithinAt
  · intro z hz
    rw [interior_Ioi] at hz
    rw [Real.deriv_coth hz.ne']
    exact div_neg_of_neg_of_pos (by norm_num) (sq_pos_of_pos (Real.sinh_pos_iff.mpr hz))

/-! ### Half-angle exponential identity for `Real.coth` -/

private lemma coth_half_eq {u : ℝ} (hu : u ≠ 0) :
    Real.coth (u / 2) = (Real.exp u + 1) / (Real.exp u - 1) := by
  have hu2 : u / 2 ≠ 0 := div_ne_zero hu two_ne_zero
  have hsh : Real.sinh (u / 2) ≠ 0 := Real.sinh_ne_zero.mpr hu2
  have hexp_mul : Real.exp (u / 2) * Real.exp (u / 2) = Real.exp u := by
    rw [← Real.exp_add, add_halves]
  have hexp_neg : Real.exp (-(u / 2)) * Real.exp (u / 2) = 1 := by
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hexp_sub : Real.exp u - 1 ≠ 0 := by
    rcases lt_or_gt_of_ne hu with hlt | hgt
    · have := Real.exp_lt_one_iff.mpr hlt; linarith
    · have := Real.one_lt_exp_iff.mpr hgt; linarith
  rw [Real.coth_def, eq_div_iff hexp_sub, div_mul_eq_mul_div, div_eq_iff hsh,
    Real.cosh_eq, Real.sinh_eq]
  have hnum : (Real.exp (u / 2) + Real.exp (-(u / 2))) / 2 * (2 * Real.exp (u / 2)) =
      Real.exp u + 1 := by linear_combination hexp_mul + hexp_neg
  have hden : (Real.exp (u / 2) - Real.exp (-(u / 2))) / 2 * (2 * Real.exp (u / 2)) =
      Real.exp u - 1 := by linear_combination hexp_mul - hexp_neg
  apply mul_right_cancel₀ (mul_ne_zero two_ne_zero (Real.exp_ne_zero (u / 2)))
  calc ((Real.exp (u / 2) + Real.exp (-(u / 2))) / 2 * (Real.exp u - 1)) * (2 * Real.exp (u / 2))
      = ((Real.exp (u / 2) + Real.exp (-(u / 2))) / 2 * (2 * Real.exp (u / 2))) *
          (Real.exp u - 1) := by ring
    _ = (Real.exp u + 1) * (Real.exp u - 1) := by rw [hnum]
    _ = (Real.exp u + 1) * ((Real.exp (u / 2) - Real.exp (-(u / 2))) / 2 *
          (2 * Real.exp (u / 2))) := by rw [hden]
    _ = (Real.exp u + 1) * ((Real.exp (u / 2) - Real.exp (-(u / 2))) / 2) *
          (2 * Real.exp (u / 2)) := by ring

/-! ### General strict convexity theorem for `shiftedRatio` -/

/-- Strict convexity criterion for the shifted ratio $F_a(x) = 1 / (1 - f(x + a) / f(x))$ on
$(0, \infty)$: if $f$ is $C^3$ on $(0, \infty)$ with $f > 0$, $f' < 0$, $0 < H' < 1$, and
$H'' \ge 0$ for $H(x) = -f(x) / f'(x)$, then $F_a$ is strictly convex on $(0, \infty)$ for every
$a > 0$. -/
theorem strictConvexOn_shiftedRatio
    {f : ℝ → ℝ} (hf3 : ContDiffOn ℝ 3 f (Ioi 0))
    (hf_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < f x)
    (hf'_neg : ∀ x ∈ Ioi (0 : ℝ), deriv f x < 0)
    (hH'_mem : ∀ x ∈ Ioi (0 : ℝ), deriv (fun t ↦ -f t / deriv f t) x ∈ Ioo 0 1)
    (hH''_nonneg : ∀ x ∈ Ioi (0 : ℝ),
      0 ≤ iteratedDeriv 2 (fun t ↦ -f t / deriv f t) x)
    {a : ℝ} (ha : 0 < a) :
    StrictConvexOn ℝ (Ioi 0) (shiftedRatio f a) := by
  let H : ℝ → ℝ := fun t ↦ -f t / deriv f t
  let Λ : ℝ → ℝ := fun x ↦ Real.log (f x / f (x + a))
  let L : ℝ → ℝ := fun x ↦ Real.log (H (x + a) / H x)
  have hdf2 : ContDiffOn ℝ 2 (deriv f) (Ioi 0) :=
    hf3.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hH2 : ContDiffOn ℝ 2 H (Ioi 0) :=
    (hf3.neg.of_le (by norm_num)).div hdf2 fun x hx ↦ (hf'_neg x hx).ne
  have hdH1 : ContDiffOn ℝ 1 (deriv H) (Ioi 0) :=
    hH2.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hf_da : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ f x := fun x hx ↦
    (hf3.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by norm_num)
  have hH_da : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ H x := fun x hx ↦
    (hH2.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by norm_num)
  have hdH_da : ∀ x ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (deriv H) x := fun x hx ↦
    (hdH1.contDiffAt (isOpen_Ioi.mem_nhds hx)).differentiableAt (by norm_num)
  have hH_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < H x := fun x hx ↦
    div_pos_of_neg_of_neg (neg_lt_zero.mpr (hf_pos x hx)) (hf'_neg x hx)
  have hH_mono : StrictMonoOn H (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
      (fun x hx ↦ (hH_da x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ by rw [interior_Ioi] at hx; exact (hH'_mem x hx).1)
  have hdH_mono : MonotoneOn (deriv H) (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ))
      (fun x hx ↦ (hdH_da x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ by rw [interior_Ioi] at hx; exact (hdH_da x hx).differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Ioi] at hx
        rw [show deriv (deriv H) x = iteratedDeriv 2 H x by
          (rw [iteratedDeriv_succ, iteratedDeriv_one])]
        exact hH''_nonneg x hx)
  have hf_anti : StrictAntiOn f (Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi (0 : ℝ))
      (fun x hx ↦ (hf_da x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ by rw [interior_Ioi] at hx; exact hf'_neg x hx)
  have hΛ_pos_all : ∀ x ∈ Ioi (0 : ℝ), 0 < Λ x := fun x hx ↦ by
    have hxa : x + a ∈ Ioi (0 : ℝ) := add_pos hx ha
    dsimp only [Λ]
    exact Real.log_pos ((one_lt_div (hf_pos (x + a) hxa)).mpr (hf_anti hx hxa (by linarith)))
  have hΛ_hd1 : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt Λ (1 / H (x + a) - 1 / H x) x := by
    intro x hx
    have hxa : x + a ∈ Ioi (0 : ℝ) := add_pos hx ha
    have hlog_eq : Λ =ᶠ[𝓝 x] fun t ↦ Real.log (f t) - Real.log (f (t + a)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      dsimp only [Λ]
      rw [Real.log_div (hf_pos t ht).ne' (hf_pos (t + a) (add_pos ht ha)).ne']
    have hd1 : HasDerivAt (fun t ↦ Real.log (f t)) (-1 / H x) x := by
      convert (hf_da x hx).hasDerivAt.log (hf_pos x hx).ne' using 1
      dsimp only [H]; field_simp [(hf_pos x hx).ne', (hf'_neg x hx).ne]
    have hd2 : HasDerivAt (fun t ↦ Real.log (f (t + a))) (-1 / H (x + a)) x := by
      have hshift : HasDerivAt (fun t ↦ f (t + a)) (deriv f (x + a)) x :=
        ((hf_da (x + a) hxa).hasDerivAt.comp x
          ((hasDerivAt_id' x).add_const a)).congr_deriv (mul_one _)
      convert hshift.log (hf_pos (x + a) hxa).ne' using 1
      dsimp only [H]; field_simp [(hf_pos (x + a) hxa).ne', (hf'_neg (x + a) hxa).ne]
    exact (hd1.sub hd2).congr_of_eventuallyEq hlog_eq |>.congr_deriv (by ring)
  have hΛ'_eq : ∀ x ∈ Ioi (0 : ℝ), deriv Λ x = 1 / H (x + a) - 1 / H x := fun x hx ↦
    (hΛ_hd1 x hx).deriv
  have hΛ'_neg : ∀ x ∈ Ioi (0 : ℝ), deriv Λ x < 0 := fun x hx ↦ by
    rw [hΛ'_eq x hx, sub_lt_zero]
    exact one_div_lt_one_div_of_lt (hH_pos x hx) (hH_mono hx (add_pos hx ha) (by linarith))
  have hΛ_hd2 : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (deriv Λ) (deriv H x / H x ^ 2 - deriv H (x + a) / H (x + a) ^ 2) x := by
    intro x hx
    have hxa : x + a ∈ Ioi (0 : ℝ) := add_pos hx ha
    have heq : deriv Λ =ᶠ[𝓝 x] fun t ↦ 1 / H (t + a) - 1 / H t := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact hΛ'_eq t ht
    have hd1 : HasDerivAt (fun t ↦ 1 / H t) (-deriv H x / H x ^ 2) x := by
      convert (hasDerivAt_const x (1 : ℝ)).div (hH_da x hx).hasDerivAt (hH_pos x hx).ne' using 1
      ring
    have hd2 : HasDerivAt (fun t ↦ 1 / H (t + a)) (-deriv H (x + a) / H (x + a) ^ 2) x := by
      have hshift : HasDerivAt (fun t ↦ H (t + a)) (deriv H (x + a)) x :=
        ((hH_da (x + a) hxa).hasDerivAt.comp (h₂ := H) x
          ((hasDerivAt_id' x).add_const a)).congr_deriv (mul_one _)
      convert (hasDerivAt_const x (1 : ℝ)).div hshift (hH_pos (x + a) hxa).ne' using 1
      ring
    exact (hd2.sub hd1).congr_of_eventuallyEq heq |>.congr_deriv (by ring)
  have hkey : ∀ x ∈ Ioi (0 : ℝ),
      iteratedDeriv 2 Λ x / deriv Λ x ^ 2 < Real.coth (Λ x / 2) := by
    intro x hx
    have hxa : x + a ∈ Ioi (0 : ℝ) := add_pos hx ha
    have hHx : 0 < H x := hH_pos x hx
    have hHxa : 0 < H (x + a) := hH_pos (x + a) hxa
    have hH_lt : H x < H (x + a) := hH_mono hx hxa (by linarith)
    have hH_sub_pos : 0 < H (x + a) - H x := sub_pos.mpr hH_lt
    have hdH_le : deriv H x ≤ deriv H (x + a) := hdH_mono hx hxa (by linarith)
    have hdHx_mem : deriv H x ∈ Ioo 0 1 := hH'_mem x hx
    have hΛ_pos : 0 < Λ x := hΛ_pos_all x hx
    have hL_pos : 0 < L x := by
      dsimp only [L]; exact Real.log_pos ((one_lt_div hHx).mpr hH_lt)
    have hcothL : Real.coth (L x / 2) = (H (x + a) + H x) / (H (x + a) - H x) := by
      rw [coth_half_eq hL_pos.ne']
      dsimp only [L]; rw [Real.exp_log (div_pos hHxa hHx)]
      field_simp [hHx.ne', hH_sub_pos.ne']
    have hΛ''_eq : iteratedDeriv 2 Λ x =
        deriv H x / H x ^ 2 - deriv H (x + a) / H (x + a) ^ 2 := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, (hΛ_hd2 x hx).deriv]
    have hbound1 : iteratedDeriv 2 Λ x / deriv Λ x ^ 2 ≤
        deriv H x * Real.coth (L x / 2) := by
      have hnum : deriv H x * H (x + a) ^ 2 - deriv H (x + a) * H x ^ 2 ≤
          deriv H x * (H (x + a) ^ 2 - H x ^ 2) := by nlinarith [sq_nonneg (H x)]
      have hdiv1 := div_le_div_of_nonneg_right hnum (sq_nonneg (H (x + a) - H x))
      have hlhs : iteratedDeriv 2 Λ x / deriv Λ x ^ 2 =
          (deriv H x * H (x + a) ^ 2 - deriv H (x + a) * H x ^ 2) /
            (H (x + a) - H x) ^ 2 := by
        rw [hΛ''_eq, hΛ'_eq x hx]
        have hden_eq : (1 / H (x + a) - 1 / H x) ^ 2 =
            (H (x + a) - H x) ^ 2 / (H x ^ 2 * H (x + a) ^ 2) := by
          field_simp [hHx.ne', hHxa.ne']; ring
        rw [hden_eq]; field_simp [hHx.ne', hHxa.ne', hH_sub_pos.ne']
      have hrhs : deriv H x * Real.coth (L x / 2) =
          (deriv H x * (H (x + a) ^ 2 - H x ^ 2)) / (H (x + a) - H x) ^ 2 := by
        rw [hcothL, show H (x + a) ^ 2 - H x ^ 2 = (H (x + a) - H x) * (H (x + a) + H x) by ring]
        field_simp [hH_sub_pos.ne']
      rw [hlhs, hrhs]; exact hdiv1
    have hint_Λ : ∫ t in x..(x + a), 1 / H t = Λ x := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ -Real.log (f t)) (f' := fun t ↦ 1 / H t) (a := x) (b := x + a)
        (fun t ht ↦ by
          rw [uIcc_of_le (by linarith)] at ht
          have ht_pos : t ∈ Ioi (0 : ℝ) := lt_of_lt_of_le hx ht.1
          convert ((hf_da t ht_pos).hasDerivAt.log (hf_pos t ht_pos).ne').neg using 1
          dsimp only [H]; field_simp [(hf_pos t ht_pos).ne', (hf'_neg t ht_pos).ne])
        (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le (by linarith)]; intro t ht
          have ht_pos : t ∈ Ioi (0 : ℝ) := lt_of_lt_of_le hx ht.1
          exact (continuousAt_const.div (hH_da t ht_pos).continuousAt
            (hH_pos t ht_pos).ne').continuousWithinAt))
      rw [hftc]; dsimp only [Λ]
      rw [Real.log_div (hf_pos x hx).ne' (hf_pos (x + a) hxa).ne']; ring
    have hint_L : ∫ t in x..(x + a), deriv H t / H t = L x := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t ↦ Real.log (H t)) (f' := fun t ↦ deriv H t / H t) (a := x) (b := x + a)
        (fun t ht ↦ by
          rw [uIcc_of_le (by linarith)] at ht
          have ht_pos : t ∈ Ioi (0 : ℝ) := lt_of_lt_of_le hx ht.1
          exact (hH_da t ht_pos).hasDerivAt.log (hH_pos t ht_pos).ne')
        (ContinuousOn.intervalIntegrable (by
          rw [uIcc_of_le (by linarith)]; intro t ht
          have ht_pos : t ∈ Ioi (0 : ℝ) := lt_of_lt_of_le hx ht.1
          exact ((hdH_da t ht_pos).continuousAt.div (hH_da t ht_pos).continuousAt
            (hH_pos t ht_pos).ne').continuousWithinAt))
      rw [hftc]; dsimp only [L]; rw [Real.log_div hHxa.ne' hHx.ne']
    have hLL : Λ x / 2 ≤ L x / (2 * deriv H x) := by
      have hmono_int : ∫ t in x..(x + a), deriv H x / H t ≤
          ∫ t in x..(x + a), deriv H t / H t := by
        refine intervalIntegral.integral_mono_on (by linarith)
          (ContinuousOn.intervalIntegrable (by
            rw [uIcc_of_le (by linarith)]; intro t ht'
            have ht_pos : t ∈ Ioi (0 : ℝ) := lt_of_lt_of_le hx ht'.1
            exact (continuousAt_const.div (hH_da t ht_pos).continuousAt
              (hH_pos t ht_pos).ne').continuousWithinAt))
          (ContinuousOn.intervalIntegrable (by
            rw [uIcc_of_le (by linarith)]; intro t ht'
            have ht_pos : t ∈ Ioi (0 : ℝ) := lt_of_lt_of_le hx ht'.1
            exact ((hdH_da t ht_pos).continuousAt.div (hH_da t ht_pos).continuousAt
              (hH_pos t ht_pos).ne').continuousWithinAt))
          fun t ht ↦ ?_
        have ht_pos : t ∈ Ioi (0 : ℝ) := lt_of_lt_of_le hx ht.1
        exact div_le_div_of_nonneg_right (hdH_mono hx ht_pos ht.1) (hH_pos t ht_pos).le
      have hmul_int : deriv H x * Λ x ≤ L x := by
        calc deriv H x * Λ x = deriv H x * ∫ t in x..(x + a), 1 / H t := by rw [hint_Λ]
          _ = ∫ t in x..(x + a), deriv H x * (1 / H t) := by
              rw [← intervalIntegral.integral_const_mul]
          _ = ∫ t in x..(x + a), deriv H x / H t :=
              intervalIntegral.integral_congr fun t _ ↦ by ring
          _ ≤ ∫ t in x..(x + a), deriv H t / H t := hmono_int
          _ = L x := hint_L
      rw [div_le_div_iff₀ two_pos (mul_pos two_pos hdHx_mem.1)]; nlinarith
    have hz1_pos : 0 < L x / 2 := half_pos hL_pos
    have hz1_lt : L x / 2 < L x / (2 * deriv H x) := by
      rw [div_lt_div_iff₀ two_pos (mul_pos two_pos hdHx_mem.1)]
      nlinarith [hdHx_mem.1, hdHx_mem.2]
    have hG_lt := strictMonoOn_mul_coth_Ioi hz1_pos (lt_trans hz1_pos hz1_lt) hz1_lt
    have hcoth_lt1 : deriv H x * Real.coth (L x / 2) <
        Real.coth (L x / (2 * deriv H x)) := by
      have hmul := mul_lt_mul_of_pos_left hG_lt
        (div_pos (mul_pos two_pos hdHx_mem.1) hL_pos)
      convert hmul using 1 <;> field_simp [hL_pos.ne', hdHx_mem.1.ne']
    have hcoth_le2 : Real.coth (L x / (2 * deriv H x)) ≤ Real.coth (Λ x / 2) :=
      strictAntiOn_coth_Ioi.antitoneOn (half_pos hΛ_pos)
        (lt_of_lt_of_le (half_pos hΛ_pos) hLL) hLL
    exact lt_of_le_of_lt hbound1 (lt_of_lt_of_le hcoth_lt1 hcoth_le2)
  have hF_eq : ∀ x ∈ Ioi (0 : ℝ), shiftedRatio f a x = 1 / (1 - Real.exp (-Λ x)) := by
    intro x hx
    have hxa : x + a ∈ Ioi (0 : ℝ) := add_pos hx ha
    have hexp : Real.exp (-Λ x) = f (x + a) / f x := by
      dsimp only [Λ]
      rw [Real.exp_neg, Real.exp_log (div_pos (hf_pos x hx) (hf_pos (x + a) hxa)), inv_div]
    rw [shiftedRatio_apply, hexp]
  have hF_hd1 : ∀ x ∈ Ioi (0 : ℝ),
      HasDerivAt (shiftedRatio f a)
        (-Real.exp (-Λ x) * deriv Λ x / (1 - Real.exp (-Λ x)) ^ 2) x := by
    intro x hx
    have hden_ne : 1 - Real.exp (-Λ x) ≠ 0 := by
      have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (hΛ_pos_all x hx)); linarith
    have heq : shiftedRatio f a =ᶠ[𝓝 x] fun t ↦ 1 / (1 - Real.exp (-Λ t)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht; exact hF_eq t ht
    have hd_exp : HasDerivAt (fun t ↦ Real.exp (-Λ t)) (-Real.exp (-Λ x) * deriv Λ x) x := by
      convert (hΛ_hd1 x hx).neg.exp using 1
      rw [hΛ'_eq x hx]; simp only [Pi.neg_apply, one_div]; ring
    have hd_den : HasDerivAt (fun t ↦ 1 - Real.exp (-Λ t)) (Real.exp (-Λ x) * deriv Λ x) x := by
      convert (hasDerivAt_const x (1 : ℝ)).sub hd_exp using 1; ring
    exact ((hasDerivAt_const x (1 : ℝ)).div hd_den hden_ne).congr_of_eventuallyEq heq
      |>.congr_deriv (by ring)
  have hF_deriv2_pos : ∀ x ∈ Ioi (0 : ℝ), 0 < (deriv^[2] (shiftedRatio f a)) x := by
    intro x hx
    have hΛ_pos : 0 < Λ x := hΛ_pos_all x hx
    have hq_pos : 0 < Real.exp (-Λ x) := Real.exp_pos _
    have hden_ne : 1 - Real.exp (-Λ x) ≠ 0 := by
      have := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hΛ_pos); linarith
    have heq : deriv (shiftedRatio f a) =ᶠ[𝓝 x]
        fun t ↦ -Real.exp (-Λ t) * deriv Λ t / (1 - Real.exp (-Λ t)) ^ 2 := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht; exact (hF_hd1 t ht).deriv
    have hd_exp : HasDerivAt (fun t ↦ Real.exp (-Λ t)) (-Real.exp (-Λ x) * deriv Λ x) x := by
      convert (hΛ_hd1 x hx).neg.exp using 1
      rw [hΛ'_eq x hx]; simp only [Pi.neg_apply, one_div]; ring
    have hd_num : HasDerivAt (fun t ↦ -Real.exp (-Λ t) * deriv Λ t)
        (Real.exp (-Λ x) * (deriv Λ x ^ 2 - iteratedDeriv 2 Λ x)) x := by
      have hd_Λ' : HasDerivAt (deriv Λ) (iteratedDeriv 2 Λ x) x := by
        convert hΛ_hd2 x hx using 1
        rw [iteratedDeriv_succ, iteratedDeriv_one, (hΛ_hd2 x hx).deriv]
      convert (hd_exp.neg.mul hd_Λ') using 1; simp only [Pi.neg_apply]; ring
    have hd_den_sq : HasDerivAt (fun t ↦ (1 - Real.exp (-Λ t)) ^ 2)
        (2 * (1 - Real.exp (-Λ x)) * (Real.exp (-Λ x) * deriv Λ x)) x := by
      have hd_den : HasDerivAt (fun t ↦ 1 - Real.exp (-Λ t)) (Real.exp (-Λ x) * deriv Λ x) x := by
        convert (hasDerivAt_const x (1 : ℝ)).sub hd_exp using 1; ring
      convert hd_den.pow 2 using 1; ring
    have hd2 := (hd_num.div hd_den_sq (pow_ne_zero 2 hden_ne)).congr_of_eventuallyEq heq
    have hcothΛ : Real.coth (Λ x / 2) = (1 + Real.exp (-Λ x)) / (1 - Real.exp (-Λ x)) := by
      rw [coth_half_eq hΛ_pos.ne', Real.exp_neg (Λ x)]
      have hexp_sub : Real.exp (Λ x) - 1 ≠ 0 := by
        have := Real.one_lt_exp_iff.mpr hΛ_pos; linarith
      field_simp [Real.exp_ne_zero (Λ x), hexp_sub, hden_ne]
    have hF''_eq : (deriv^[2] (shiftedRatio f a)) x =
        (Real.exp (-Λ x) * deriv Λ x ^ 2 / (1 - Real.exp (-Λ x)) ^ 2) *
          (Real.coth (Λ x / 2) - iteratedDeriv 2 Λ x / deriv Λ x ^ 2) := by
      rw [Function.iterate_succ_apply, Function.iterate_one, hd2.deriv, hcothΛ]
      have hΛ'_ne : deriv Λ x ≠ 0 := (hΛ'_neg x hx).ne
      field_simp [hden_ne, hΛ'_ne]
      ring
    rw [hF''_eq]
    exact mul_pos
      (div_pos (mul_pos hq_pos (sq_pos_of_neg (hΛ'_neg x hx))) (sq_pos_of_ne_zero hden_ne))
      (sub_pos.mpr (hkey x hx))
  refine strictConvexOn_of_deriv2_pos (convex_Ioi (0 : ℝ)) ?_ ?_
  · intro x hx
    exact (hF_hd1 x hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    exact hF_deriv2_pos x hx

/-! ### Necessity of the upper bound `H'(x) < 1` -/

/-- Exact rationalized form of the shifted ratio for $f(t) = 1 / \sqrt{t}$ on $(0, \infty)$. -/
theorem shiftedRatio_inv_sqrt_eq {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    shiftedRatio (fun t ↦ 1 / Real.sqrt t) a x =
      (x + a + Real.sqrt (x * (x + a))) / a := by
  have hxa : 0 < x + a := add_pos hx ha
  have hsx : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have hsxa : 0 < Real.sqrt (x + a) := Real.sqrt_pos.mpr hxa
  have hsub_pos : 0 < Real.sqrt (x + a) - Real.sqrt x :=
    sub_pos.mpr (Real.sqrt_lt_sqrt hx.le (by linarith))
  have hsq_diff : (Real.sqrt (x + a) - Real.sqrt x) * (Real.sqrt (x + a) + Real.sqrt x) = a := by
    calc (Real.sqrt (x + a) - Real.sqrt x) * (Real.sqrt (x + a) + Real.sqrt x)
        = Real.sqrt (x + a) ^ 2 - Real.sqrt x ^ 2 := by ring
      _ = (x + a) - x := by rw [Real.sq_sqrt hxa.le, Real.sq_sqrt hx.le]
      _ = a := add_sub_cancel_left x a
  rw [shiftedRatio_apply, Real.sqrt_mul hx.le]
  have hrat : (1 : ℝ) / (1 - (1 / Real.sqrt (x + a)) / (1 / Real.sqrt x)) =
      Real.sqrt (x + a) / (Real.sqrt (x + a) - Real.sqrt x) := by
    field_simp [hsx.ne', hsxa.ne', hsub_pos.ne']
  rw [hrat, eq_div_iff ha.ne', div_mul_eq_mul_div, div_eq_iff hsub_pos.ne']
  calc Real.sqrt (x + a) * a
      = Real.sqrt (x + a) *
          ((Real.sqrt (x + a) - Real.sqrt x) * (Real.sqrt (x + a) + Real.sqrt x)) := by
        rw [hsq_diff]
    _ = (Real.sqrt (x + a) ^ 2 + Real.sqrt x * Real.sqrt (x + a)) *
          (Real.sqrt (x + a) - Real.sqrt x) := by ring
    _ = (x + a + Real.sqrt x * Real.sqrt (x + a)) *
          (Real.sqrt (x + a) - Real.sqrt x) := by rw [Real.sq_sqrt hxa.le]

/-- Second derivative of the shifted ratio for $f(t) = 1 / \sqrt{t}$, which is strictly negative
for $a > 0$ and $x > 0$. -/
theorem deriv2_shiftedRatio_inv_sqrt_neg {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    iteratedDeriv 2 (shiftedRatio (fun t ↦ 1 / Real.sqrt t) a) x =
      -a / (4 * (x * (x + a)) ^ ((3 : ℝ) / 2)) := by
  let g : ℝ → ℝ := fun t ↦ (t + a + Real.sqrt (t * (t + a))) / a
  have heq : shiftedRatio (fun t ↦ 1 / Real.sqrt t) a =ᶠ[𝓝 x] g := by
    filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
    exact shiftedRatio_inv_sqrt_eq ha ht
  have hd1 : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivAt g ((1 + (2 * t + a) / (2 * Real.sqrt (t * (t + a)))) / a) t := by
    intro t ht
    have hta : 0 < t + a := add_pos ht ha
    have hprod : 0 < t * (t + a) := mul_pos ht hta
    have hd_prod : HasDerivAt (fun u ↦ u * (u + a)) (2 * t + a) t := by
      convert ((hasDerivAt_id' t).mul ((hasDerivAt_id' t).add_const a)) using 1
      ring
    have hd_sqrt : HasDerivAt (fun u ↦ Real.sqrt (u * (u + a)))
        ((2 * t + a) / (2 * Real.sqrt (t * (t + a)))) t :=
      HasDerivAt.sqrt hd_prod hprod.ne'
    exact (((hasDerivAt_id' t).add_const a).add hd_sqrt).div_const a
  have hxa : 0 < x + a := add_pos hx ha
  have hprod_x : 0 < x * (x + a) := mul_pos hx hxa
  have hs_x : 0 < Real.sqrt (x * (x + a)) := Real.sqrt_pos.mpr hprod_x
  have hd2 : HasDerivAt (deriv g)
      (-a / (4 * (x * (x + a)) * Real.sqrt (x * (x + a)))) x := by
    have heq' : deriv g =ᶠ[𝓝 x]
        fun t ↦ (1 + (2 * t + a) / (2 * Real.sqrt (t * (t + a)))) / a := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact (hd1 t ht).deriv
    have hd_num : HasDerivAt (fun u ↦ 2 * u + a) 2 x := by
      convert ((hasDerivAt_id' x).const_mul (2 : ℝ)).add_const a using 1
      ring
    have hd_prod : HasDerivAt (fun u ↦ u * (u + a)) (2 * x + a) x := by
      convert ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).add_const a)) using 1
      ring
    have hd_den : HasDerivAt (fun u ↦ 2 * Real.sqrt (u * (u + a)))
        (2 * ((2 * x + a) / (2 * Real.sqrt (x * (x + a))))) x :=
      (HasDerivAt.sqrt hd_prod hprod_x.ne').const_mul (2 : ℝ)
    have hd_quot := ((hasDerivAt_const x (1 : ℝ)).add
      (hd_num.div hd_den (mul_ne_zero two_ne_zero hs_x.ne'))).div_const a
    refine hd_quot.congr_of_eventuallyEq heq' |>.congr_deriv ?_
    have hsq : Real.sqrt (x * (x + a)) ^ 2 = x * (x + a) := Real.sq_sqrt hprod_x.le
    field_simp [ha.ne', hs_x.ne']
    nlinarith
  have hrpow : (x * (x + a)) ^ ((3 : ℝ) / 2) =
      (x * (x + a)) * Real.sqrt (x * (x + a)) := by
    have hsplit : ((3 : ℝ) / 2) = 1 + (1 : ℝ) / 2 := by norm_num
    rw [hsplit, Real.rpow_add hprod_x, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [heq.iteratedDeriv_eq, iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv, hrpow]
  ring

/-- Failure of strict convexity of `shiftedRatio (fun t ↦ 1 / Real.sqrt t) a` on `(0, ∞)`, showing
that the strict upper bound `H'(x) < 1` cannot be relaxed even to `H'(x) ≤ 1`. -/
theorem not_strictConvexOn_shiftedRatio_inv_sqrt {a : ℝ} (ha : 0 < a) :
    ¬ StrictConvexOn ℝ (Ioi 0) (shiftedRatio (fun t ↦ 1 / Real.sqrt t) a) := by
  intro hconv
  have hx : a ∈ Ioi (0 : ℝ) := ha
  have hy : 2 * a ∈ Ioi (0 : ℝ) := mul_pos two_pos ha
  have hxy : a ≠ 2 * a := by linarith
  have hmid_eq : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (2 * a) = 3 * a / 2 := by
    rw [smul_eq_mul, smul_eq_mul]
    ring
  have hmid_pos : 0 < 3 * a / 2 := by linarith
  have hstrict := hconv.2 hx hy hxy (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  rw [hmid_eq, smul_eq_mul, smul_eq_mul, shiftedRatio_inv_sqrt_eq ha hmid_pos,
    shiftedRatio_inv_sqrt_eq ha hx, shiftedRatio_inv_sqrt_eq ha hy] at hstrict
  set u : ℝ := Real.sqrt (a * (a + a))
  set v : ℝ := Real.sqrt (2 * a * (2 * a + a))
  set w : ℝ := Real.sqrt (3 * a / 2 * (3 * a / 2 + a))
  have hu_pos : 0 < u := Real.sqrt_pos.mpr (mul_pos ha (by linarith))
  have hv_pos : 0 < v := Real.sqrt_pos.mpr (mul_pos (by linarith) (by linarith))
  have hw_pos : 0 < w := Real.sqrt_pos.mpr (mul_pos hmid_pos (by linarith))
  have hu_sq : u ^ 2 = 2 * a ^ 2 := by
    dsimp only [u]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hv_sq : v ^ 2 = 6 * a ^ 2 := by
    dsimp only [v]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hw_sq : w ^ 2 = 15 * a ^ 2 / 4 := by
    dsimp only [w]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have huv_lt : u * v < 7 * a ^ 2 / 2 := by
    have hsq_lt : (u * v) ^ 2 < (7 * a ^ 2 / 2) ^ 2 := by
      calc (u * v) ^ 2 = u ^ 2 * v ^ 2 := by ring
        _ = 12 * a ^ 4 := by rw [hu_sq, hv_sq]; ring
        _ < 49 * a ^ 4 / 4 := by nlinarith [pow_pos ha 4]
        _ = (7 * a ^ 2 / 2) ^ 2 := by ring
    nlinarith [pow_pos ha 2, mul_pos hu_pos hv_pos]
  have hw_gt : (u + v) / 2 < w := by
    have hexp : ((u + v) / 2) ^ 2 = (u ^ 2 + 2 * (u * v) + v ^ 2) / 4 := by ring
    have hsq_lt : ((u + v) / 2) ^ 2 < w ^ 2 := by linarith
    nlinarith
  rw [div_lt_iff₀ ha] at hstrict
  have hmul := mul_lt_mul_of_pos_right hstrict ha
  have hcancel : ((1 / 2 * ((a + a + u) / a) + 1 / 2 * ((2 * a + a + v) / a)) * a) =
      5 * a / 2 + (u + v) / 2 := by
    field_simp [ha.ne']
    ring
  have hleft : (3 * a / 2 + a + w) * a = (5 * a / 2 + w) * a := by ring
  rw [hcancel, hleft] at hmul
  nlinarith

/-- Exact affine formula for the shifted ratio of $f(t) = 1 / t$ on $(0, \infty)$, where
$H(t) = t$ and $H'(t) = 1$. -/
theorem shiftedRatio_inv_eq {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    shiftedRatio (fun t ↦ 1 / t) a x = (x + a) / a := by
  have hxa : x + a ≠ 0 := (add_pos hx ha).ne'
  rw [shiftedRatio_apply]
  field_simp [ha.ne', hx.ne', hxa]
  ring

/-- Failure of strict convexity of `shiftedRatio (fun t ↦ 1 / t) a` on `(0, ∞)`, showing that the
strict inequality $H'(x) < 1$ cannot be weakened to $H'(x) \le 1$. -/
theorem not_strictConvexOn_shiftedRatio_inv {a : ℝ} (ha : 0 < a) :
    ¬ StrictConvexOn ℝ (Ioi 0) (shiftedRatio (fun t ↦ 1 / t) a) := by
  intro hconv
  have hx : a ∈ Ioi (0 : ℝ) := ha
  have hy : 2 * a ∈ Ioi (0 : ℝ) := mul_pos two_pos ha
  have hxy : a ≠ 2 * a := by linarith
  have hmid_eq : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • (2 * a) = 3 * a / 2 := by
    rw [smul_eq_mul, smul_eq_mul]
    ring
  have hstrict := hconv.2 hx hy hxy (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num)
  rw [hmid_eq, smul_eq_mul, smul_eq_mul, shiftedRatio_inv_eq ha (by linarith),
    shiftedRatio_inv_eq ha hx, shiftedRatio_inv_eq ha hy] at hstrict
  field_simp [ha.ne'] at hstrict
  linarith

end Papers.arxiv_2609_10628
