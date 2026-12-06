module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge P. Arpasi, "The importance of the
   change-of-variables integration technique in deriving the PDFs of important probability
   distributions", arXiv:2609.30529 (v1), https://arxiv.org/abs/2609.30529. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2609_30529.ChangeOfVariables
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# The Gamma and Beta Functions via the Trapezoidal Change of Variables

Formalization of Section 3 (`change.tex:181-291`) of Jorge Pedraza Arpasi, *The importance of the
change-of-variables integration technique in deriving the PDFs of important probability
distributions* (`arXiv:2609.30529v1`).

All results are proved in Lean 4 under standard Lean axioms.

## Main declarations and source correspondence

- Gamma integral and integration-by-parts recurrence (`eq:gamma`, `eq:gamma1`,
  `change.tex:184-213`): `gammaIntegral`, `gammaIntegral_def`, `gammaIntegral_apply`,
  `gammaIntegral_eq_Real_Gamma`, `gammaIntegral_add_one_by_parts`, `gamma_one_eq_one`,
  `gamma_two_eq_one`, `gamma_three_eq_two`, `gamma_four_eq_six`, `gamma_five_eq_twentyFour`,
  `gamma_succ_eq_factorial`.
- Beta integral (`eq:beta`, `change.tex:216-220`): `betaIntegralReal`, `betaIntegralReal_def`,
  `betaIntegralReal_apply`, `betaIntegralReal_eq_beta`.
- Trapezoidal transformation and Figure 2 geometry (`eq:trapezoid`, `fig:beta`,
  `change.tex:239-265`) with ray-label erratum: `trapezoidMap`, `trapezoidMap_def`,
  `trapezoidMap_apply`, `trapezoidInv`, `trapezoidInv_def`, `trapezoidInv_apply`,
  `trapezoidMap_mapsTo`, `trapezoidInv_mapsTo`, `trapezoidInv_trapezoidMap`,
  `trapezoidMap_trapezoidInv`, `trapezoidMap_bijOn`, `fderivTrapezoidMap`,
  `fderivTrapezoidMap_def`, `fderivTrapezoidMap_apply`, `hasFDerivAt_trapezoidMap`,
  `fderiv_trapezoidMap`, `det_fderiv_trapezoidMap`, `abs_det_fderiv_trapezoidMap`,
  `trapezoidMap_image_Icc`, `trapezoidMap_bottom_ray`, `trapezoidMap_top_ray`,
  `trapezoidMap_bottom_ray_counterexample`.
- Beta-Gamma identity via planar change of variables (`eq:beta_gamma`, `change.tex:224-273`):
  `gamma_mul_gamma_eq_gamma_add_mul_beta_via_trapezoid`,
  `betaIntegralReal_eq_gamma_mul_div_gamma`.
- Half-integer Gamma evaluations (`change.tex:275-291`): `beta_half_half_eq_gamma_half_sq`,
  `beta_half_half_eq_pi`, `gamma_one_half_eq_sqrt_pi_via_beta`, `gamma_three_halves_eq`,
  `gamma_half_add_one`.
-/

public section

namespace Papers.arxiv_2609_30529

noncomputable section

open MeasureTheory Measure ProbabilityTheory Set Filter
open scoped Nat Topology Interval

/-! ## Gamma Function and Integration-by-Parts Recurrence -/

/-- Euler's integral representation `∫ t in (0, ∞), t ^ (a - 1) * exp (-t)` of the Gamma
function. -/
@[nolint defsWithUnderscore]
def gammaIntegral (a : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-t)

theorem gammaIntegral_def :
    gammaIntegral = fun a ↦ ∫ t in Set.Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-t) := by rfl

@[simp]
theorem gammaIntegral_apply (a : ℝ) :
    gammaIntegral a = ∫ t in Set.Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-t) := by rfl

/-- For `0 < a`, `gammaIntegral a` agrees with `Real.Gamma a`. -/
theorem gammaIntegral_eq_Real_Gamma {a : ℝ} (ha : 0 < a) :
    gammaIntegral a = Real.Gamma a := by
  rw [gammaIntegral_apply, Real.Gamma_eq_integral ha]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [mul_comm]

private theorem gammaIntegrand_integrableOn {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t)) (Set.Ioi 0) := by
  refine (Real.GammaIntegral_convergent ha).congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
  rw [mul_comm]

private theorem hasDerivAt_rpow_mul_exp_neg {a t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ ↦ x ^ a * Real.exp (-x))
      (a * t ^ (a - 1) * Real.exp (-t) - t ^ a * Real.exp (-t)) t := by
  have h1 : HasDerivAt (fun x : ℝ ↦ x ^ a) (a * t ^ (a - 1)) t :=
    Real.hasDerivAt_rpow_const (Or.inl ht.ne')
  have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (Real.exp (-t) * (-1)) t :=
    (hasDerivAt_neg t).exp
  refine (h1.mul h2).congr_deriv ?_
  ring

/-- Integration-by-parts recurrence `gammaIntegral (a + 1) = a * gammaIntegral a` for `0 < a`,
derived via the fundamental theorem of calculus on `[ε, R]` followed by `R → ∞` and
`ε → 0⁺`. -/
theorem gammaIntegral_add_one_by_parts {a : ℝ} (ha : 0 < a) :
    gammaIntegral (a + 1) = a * gammaIntegral a := by
  have ha_int : IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t)) (Set.Ioi 0) :=
    gammaIntegrand_integrableOn ha
  have ha1_int : IntegrableOn (fun t : ℝ ↦ t ^ a * Real.exp (-t)) (Set.Ioi 0) := by
    simpa [add_sub_cancel_right] using gammaIntegrand_integrableOn (by positivity : 0 < a + 1)
  have h_ftc : ∀ ε R : ℝ, 0 < ε → ε ≤ R →
      a * (∫ t in ε..R, t ^ (a - 1) * Real.exp (-t)) - (∫ t in ε..R, t ^ a * Real.exp (-t)) =
        R ^ a * Real.exp (-R) - ε ^ a * Real.exp (-ε) := by
    intro ε R hε hεR
    have h_int1 : IntervalIntegrable (fun t : ℝ ↦ t ^ (a - 1) * Real.exp (-t)) volume ε R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hεR).mpr
        (ha_int.mono_set fun _ ht ↦ lt_trans hε ht.1)
    have h_int2 : IntervalIntegrable (fun t : ℝ ↦ t ^ a * Real.exp (-t)) volume ε R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hεR).mpr
        (ha1_int.mono_set fun _ ht ↦ lt_trans hε ht.1)
    have h_deriv : ∀ t ∈ Set.uIcc ε R,
        HasDerivAt (fun x : ℝ ↦ x ^ a * Real.exp (-x))
          (a * t ^ (a - 1) * Real.exp (-t) - t ^ a * Real.exp (-t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hεR] at ht
      exact hasDerivAt_rpow_mul_exp_neg (hε.trans_le ht.1)
    have h_int_diff :
        IntervalIntegrable
          (fun t : ℝ ↦ a * t ^ (a - 1) * Real.exp (-t) - t ^ a * Real.exp (-t))
          volume ε R := by
      have h_eq :
          (fun t : ℝ ↦ a * t ^ (a - 1) * Real.exp (-t) - t ^ a * Real.exp (-t)) =
            fun t : ℝ ↦ a * (t ^ (a - 1) * Real.exp (-t)) - t ^ a * Real.exp (-t) := by
        ext t; ring
      rw [h_eq]
      exact (h_int1.const_mul a).sub h_int2
    have h_eval := intervalIntegral.integral_eq_sub_of_hasDerivAt h_deriv h_int_diff
    have h_lhs :
        ∫ t in ε..R, (a * t ^ (a - 1) * Real.exp (-t) - t ^ a * Real.exp (-t)) =
          a * (∫ t in ε..R, t ^ (a - 1) * Real.exp (-t)) -
            (∫ t in ε..R, t ^ a * Real.exp (-t)) := by
      have h_eq :
          (fun t : ℝ ↦ a * t ^ (a - 1) * Real.exp (-t) - t ^ a * Real.exp (-t)) =
            fun t : ℝ ↦ a * (t ^ (a - 1) * Real.exp (-t)) - t ^ a * Real.exp (-t) := by
        ext t; ring
      rw [h_eq, intervalIntegral.integral_sub (h_int1.const_mul a) h_int2,
        intervalIntegral.integral_const_mul]
    rw [← h_lhs, h_eval]
  have h_eps : ∀ ε : ℝ, 0 < ε →
      a * (∫ t in Set.Ioi ε, t ^ (a - 1) * Real.exp (-t)) -
          (∫ t in Set.Ioi ε, t ^ a * Real.exp (-t)) =
        -(ε ^ a * Real.exp (-ε)) := by
    intro ε hε
    have h_lim1 :
        Tendsto (fun R ↦ ∫ t in ε..R, t ^ (a - 1) * Real.exp (-t)) atTop
          (𝓝 (∫ t in Set.Ioi ε, t ^ (a - 1) * Real.exp (-t))) :=
      intervalIntegral_tendsto_integral_Ioi ε (ha_int.mono_set (Set.Ioi_subset_Ioi hε.le))
        tendsto_id
    have h_lim2 :
        Tendsto (fun R ↦ ∫ t in ε..R, t ^ a * Real.exp (-t)) atTop
          (𝓝 (∫ t in Set.Ioi ε, t ^ a * Real.exp (-t))) :=
      intervalIntegral_tendsto_integral_Ioi ε (ha1_int.mono_set (Set.Ioi_subset_Ioi hε.le))
        tendsto_id
    have h_lhs :
        Tendsto (fun R ↦ a * (∫ t in ε..R, t ^ (a - 1) * Real.exp (-t)) -
            (∫ t in ε..R, t ^ a * Real.exp (-t))) atTop
          (𝓝 (a * (∫ t in Set.Ioi ε, t ^ (a - 1) * Real.exp (-t)) -
            (∫ t in Set.Ioi ε, t ^ a * Real.exp (-t)))) :=
      (h_lim1.const_mul a).sub h_lim2
    have h_rhs0 : Tendsto (fun R : ℝ ↦ R ^ a * Real.exp (-R)) atTop (𝓝 0) := by
      simpa [neg_one_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero a 1 zero_lt_one
    have h_rhs :
        Tendsto (fun R : ℝ ↦ R ^ a * Real.exp (-R) - ε ^ a * Real.exp (-ε)) atTop
          (𝓝 (-(ε ^ a * Real.exp (-ε)))) := by
      simpa using h_rhs0.sub_const (ε ^ a * Real.exp (-ε))
    have h_eq :
        (fun R ↦ a * (∫ t in ε..R, t ^ (a - 1) * Real.exp (-t)) -
            (∫ t in ε..R, t ^ a * Real.exp (-t))) =ᶠ[atTop]
          fun R ↦ R ^ a * Real.exp (-R) - ε ^ a * Real.exp (-ε) := by
      filter_upwards [eventually_ge_atTop ε] with R hR
      exact h_ftc ε R hε hR
    exact tendsto_nhds_unique (h_lhs.congr' h_eq) h_rhs
  have h_top1 :
      Tendsto (fun ε ↦ ∫ t in Set.Ioi ε, t ^ (a - 1) * Real.exp (-t)) (𝓝[>] 0)
        (𝓝 (∫ t in Set.Ioi (0 : ℝ), t ^ (a - 1) * Real.exp (-t))) :=
    (ha_int.continuousWithinAt_Ici_primitive_Ioi).tendsto.mono_left
      (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have h_top2 :
      Tendsto (fun ε ↦ ∫ t in Set.Ioi ε, t ^ a * Real.exp (-t)) (𝓝[>] 0)
        (𝓝 (∫ t in Set.Ioi (0 : ℝ), t ^ a * Real.exp (-t))) :=
    (ha1_int.continuousWithinAt_Ici_primitive_Ioi).tendsto.mono_left
      (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)
  have h_lhs0 :
      Tendsto (fun ε ↦ a * (∫ t in Set.Ioi ε, t ^ (a - 1) * Real.exp (-t)) -
          (∫ t in Set.Ioi ε, t ^ a * Real.exp (-t))) (𝓝[>] 0)
        (𝓝 (a * gammaIntegral a - gammaIntegral (a + 1))) := by
    have h_eq : gammaIntegral (a + 1) = ∫ t in Set.Ioi (0 : ℝ), t ^ a * Real.exp (-t) := by
      simp only [gammaIntegral_apply, add_sub_cancel_right]
    rw [gammaIntegral_apply, h_eq]
    exact (h_top1.const_mul a).sub h_top2
  have h_rhs0 : Tendsto (fun ε : ℝ ↦ -(ε ^ a * Real.exp (-ε))) (𝓝[>] 0) (𝓝 0) := by
    have h_cont : Continuous (fun ε : ℝ ↦ -(ε ^ a * Real.exp (-ε))) :=
      ((continuous_id.rpow_const fun _ ↦ Or.inr ha.le).mul continuous_neg.rexp).neg
    have h0 : -((0 : ℝ) ^ a * Real.exp (-(0 : ℝ))) = 0 := by
      rw [Real.zero_rpow ha.ne', zero_mul, neg_zero]
    conv_rhs => rw [← h0]
    exact (h_cont.tendsto 0).mono_left nhdsWithin_le_nhds
  have h_ev :
      (fun ε ↦ a * (∫ t in Set.Ioi ε, t ^ (a - 1) * Real.exp (-t)) -
          (∫ t in Set.Ioi ε, t ^ a * Real.exp (-t))) =ᶠ[𝓝[>] 0]
        fun ε ↦ -(ε ^ a * Real.exp (-ε)) := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    exact h_eps ε hε
  have h_diff : a * gammaIntegral a - gammaIntegral (a + 1) = 0 :=
    tendsto_nhds_unique (h_lhs0.congr' h_ev) h_rhs0
  linarith

/-- Evaluation `Real.Gamma 1 = 1` from `∫ t in (0, ∞), exp (-t) = 1`. -/
theorem gamma_one_eq_one : Real.Gamma 1 = 1 := by
  rw [← gammaIntegral_eq_Real_Gamma zero_lt_one, gammaIntegral_apply]
  have h :
      (fun t : ℝ ↦ t ^ ((1 : ℝ) - 1) * Real.exp (-t)) = fun t : ℝ ↦ Real.exp (-t) := by
    ext t
    rw [sub_self, Real.rpow_zero, one_mul]
  rw [h, integral_exp_neg_Ioi_zero]

/-- General factorial identity `Real.Gamma (n + 1) = n!` proved by induction from `Gamma 1 = 1`
and the integration-by-parts recurrence. -/
theorem gamma_succ_eq_factorial (n : ℕ) : Real.Gamma ((n : ℝ) + 1) = (n ! : ℝ) := by
  induction n with
  | zero => rw [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, gamma_one_eq_one]
  | succ n ih =>
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    rw [Nat.cast_succ,
      ← gammaIntegral_eq_Real_Gamma (show (0 : ℝ) < (n : ℝ) + 1 + 1 by positivity),
      gammaIntegral_add_one_by_parts hn, gammaIntegral_eq_Real_Gamma hn, ih,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]

/-- Evaluation `Real.Gamma 2 = 1`. -/
theorem gamma_two_eq_one : Real.Gamma 2 = 1 := by
  rw [show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, gamma_succ_eq_factorial 1]
  norm_num [Nat.factorial]

/-- Evaluation `Real.Gamma 3 = 2`. -/
theorem gamma_three_eq_two : Real.Gamma 3 = 2 := by
  rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, gamma_succ_eq_factorial 2]
  norm_num [Nat.factorial]

/-- Evaluation `Real.Gamma 4 = 6`. -/
theorem gamma_four_eq_six : Real.Gamma 4 = 6 := by
  rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, gamma_succ_eq_factorial 3]
  norm_num [Nat.factorial]

/-- Evaluation `Real.Gamma 5 = 24`. -/
theorem gamma_five_eq_twentyFour : Real.Gamma 5 = 24 := by
  rw [show (5 : ℝ) = ((4 : ℕ) : ℝ) + 1 by norm_num, gamma_succ_eq_factorial 4]
  norm_num [Nat.factorial]

/-! ## The Beta Function -/

/-- Euler's integral definition `∫ t in (0, 1), t ^ (a - 1) * (1 - t) ^ (b - 1)` of the Beta
function over `(0, 1)`. -/
@[nolint defsWithUnderscore]
def betaIntegralReal (a b : ℝ) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1)

theorem betaIntegralReal_def :
    betaIntegralReal = fun a b ↦ ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1) := by
  rfl

@[simp]
theorem betaIntegralReal_apply (a b : ℝ) :
    betaIntegralReal a b = ∫ t in Set.Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1) := by rfl

/-- For `0 < a` and `0 < b`, `betaIntegralReal a b` equals `ProbabilityTheory.beta a b`. -/
theorem betaIntegralReal_eq_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaIntegralReal a b = ProbabilityTheory.beta a b := by
  rw [betaIntegralReal_apply, setIntegral_congr_set (Ioo_ae_eq_Ioc (a := (0 : ℝ)) (b := 1)),
    ← intervalIntegral.integral_of_le zero_le_one]
  exact TauCeti.integral_rpow_mul_one_sub_rpow ha hb

/-! ## The Trapezoidal Transformation and Figure Geometry -/

/-- The trapezoidal coordinate transformation `T(u, v) = (u * v, u * (1 - v))`. -/
@[nolint defsWithUnderscore]
def trapezoidMap (u v : ℝ) : ℝ × ℝ :=
  (u * v, u * (1 - v))

theorem trapezoidMap_def :
    trapezoidMap = fun u v ↦ (u * v, u * (1 - v)) := by rfl

@[simp]
theorem trapezoidMap_apply (u v : ℝ) :
    trapezoidMap u v = (u * v, u * (1 - v)) := by rfl

/-- The inverse trapezoidal coordinate transformation `T⁻¹(x, y) = (x + y, x / (x + y))`. -/
@[nolint defsWithUnderscore]
def trapezoidInv (x y : ℝ) : ℝ × ℝ :=
  (x + y, x / (x + y))

theorem trapezoidInv_def :
    trapezoidInv = fun x y ↦ (x + y, x / (x + y)) := by rfl

@[simp]
theorem trapezoidInv_apply (x y : ℝ) :
    trapezoidInv x y = (x + y, x / (x + y)) := by rfl

/-- `trapezoidMap` maps `(0, ∞) × (0, 1)` into `(0, ∞) × (0, ∞)`. -/
theorem trapezoidMap_mapsTo :
    Set.MapsTo (Function.uncurry trapezoidMap)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) := by
  rintro ⟨u, v⟩ ⟨hu, hv0, hv1⟩
  exact ⟨mul_pos hu hv0, mul_pos hu (sub_pos.mpr hv1)⟩

/-- `trapezoidInv` maps `(0, ∞) × (0, ∞)` into `(0, ∞) × (0, 1)`. -/
theorem trapezoidInv_mapsTo :
    Set.MapsTo (Function.uncurry trapezoidInv)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) := by
  rintro ⟨x, y⟩ ⟨hx, hy⟩
  change 0 < x at hx
  change 0 < y at hy
  have hxy : 0 < x + y := add_pos hx hy
  exact ⟨hxy, div_pos hx hxy, (div_lt_one hxy).mpr (lt_add_of_pos_right x hy)⟩

/-- `trapezoidInv` is a left inverse to `trapezoidMap` on `(0, ∞) × (0, 1)`. -/
theorem trapezoidInv_trapezoidMap {p : ℝ × ℝ}
    (hp : p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) :
    Function.uncurry trapezoidInv (Function.uncurry trapezoidMap p) = p := by
  rcases p with ⟨u, v⟩
  have hu : u ≠ 0 := hp.1.ne'
  simp only [Function.uncurry_apply_pair, trapezoidMap_apply, trapezoidInv_apply]
  have hsum : u * v + u * (1 - v) = u := by ring
  rw [hsum]
  ext <;> [rfl; field_simp]

/-- `trapezoidMap` is a left inverse to `trapezoidInv` on `(0, ∞) × (0, ∞)`. -/
theorem trapezoidMap_trapezoidInv {q : ℝ × ℝ}
    (hq : q ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :
    Function.uncurry trapezoidMap (Function.uncurry trapezoidInv q) = q := by
  rcases q with ⟨x, y⟩
  have hsum : x + y ≠ 0 := (add_pos hq.1 hq.2).ne'
  simp only [Function.uncurry_apply_pair, trapezoidInv_apply, trapezoidMap_apply]
  ext
  · field_simp
  · field_simp; ring

/-- `Function.uncurry trapezoidMap` is a bijection from `(0, ∞) × (0, 1)` onto `(0, ∞) × (0, ∞)`.
-/
theorem trapezoidMap_bijOn :
    Set.BijOn (Function.uncurry trapezoidMap)
      (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) (Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ)) :=
  Set.InvOn.bijOn
    ⟨fun _ hp ↦ trapezoidInv_trapezoidMap hp, fun _ hq ↦ trapezoidMap_trapezoidInv hq⟩
    trapezoidMap_mapsTo trapezoidInv_mapsTo

/-- Fréchet derivative of `Function.uncurry trapezoidMap` at `(u, v)`. -/
@[nolint defsWithUnderscore]
def fderivTrapezoidMap (u v : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (v • ContinuousLinearMap.fst ℝ ℝ ℝ + u • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    ((1 - v) • ContinuousLinearMap.fst ℝ ℝ ℝ - u • ContinuousLinearMap.snd ℝ ℝ ℝ)

theorem fderivTrapezoidMap_def :
    fderivTrapezoidMap = fun u v ↦
      (v • ContinuousLinearMap.fst ℝ ℝ ℝ + u • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
        ((1 - v) • ContinuousLinearMap.fst ℝ ℝ ℝ - u • ContinuousLinearMap.snd ℝ ℝ ℝ) := by
  rfl

@[simp]
theorem fderivTrapezoidMap_apply (u v : ℝ) (d : ℝ × ℝ) :
    fderivTrapezoidMap u v d = (v * d.1 + u * d.2, (1 - v) * d.1 - u * d.2) := by
  rw [fderivTrapezoidMap_def]
  simp [smul_eq_mul]

/-- Fréchet differentiability of `Function.uncurry trapezoidMap`. -/
theorem hasFDerivAt_trapezoidMap (u v : ℝ) :
    HasFDerivAt (Function.uncurry trapezoidMap) (fderivTrapezoidMap u v) (u, v) := by
  have h1 :
      HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * p.2)
        (v • ContinuousLinearMap.fst ℝ ℝ ℝ + u • ContinuousLinearMap.snd ℝ ℝ ℝ) (u, v) := by
    have hmul := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u, v))).mul
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u, v)))
    refine hmul.congr_fderiv ?_
    exact ContinuousLinearMap.ext fun d ↦ by simp [smul_eq_mul]; ring
  have h2 :
      HasFDerivAt (fun p : ℝ × ℝ ↦ p.1 * (1 - p.2))
        ((1 - v) • ContinuousLinearMap.fst ℝ ℝ ℝ - u • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (u, v) := by
    have hmul := (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u, v))).mul
      ((hasFDerivAt_const (1 : ℝ) (u, v)).sub
        (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := (u, v))))
    refine hmul.congr_fderiv ?_
    exact ContinuousLinearMap.ext fun d ↦ by simp [smul_eq_mul]; ring
  have heq : Function.uncurry trapezoidMap = fun p : ℝ × ℝ ↦ (p.1 * p.2, p.1 * (1 - p.2)) := by
    ext ⟨_, _⟩ <;> rfl
  rw [heq, fderivTrapezoidMap_def]
  exact h1.prodMk h2

/-- Exact `fderiv` of `Function.uncurry trapezoidMap`. -/
theorem fderiv_trapezoidMap (u v : ℝ) :
    fderiv ℝ (Function.uncurry trapezoidMap) (u, v) = fderivTrapezoidMap u v :=
  (hasFDerivAt_trapezoidMap u v).fderiv

/-- Jacobian determinant of the trapezoidal transformation: `det DT(u, v) = -u`. -/
theorem det_fderiv_trapezoidMap (u v : ℝ) :
    (fderiv ℝ (Function.uncurry trapezoidMap) (u, v)).det = -u := by
  rw [fderiv_trapezoidMap u v]
  have hmat :
      fderivTrapezoidMap u v =
        (Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![v, u; 1 - v, -u]).toContinuousLinearMap
        := by
    refine ContinuousLinearMap.ext fun d ↦ Prod.ext ?_ ?_
    · simp [Matrix.toLin_finTwoProd_apply]
    · simp [Matrix.toLin_finTwoProd_apply, sub_eq_add_neg]
  rw [hmat, LinearMap.det_toContinuousLinearMap, LinearMap.det_toLin, Matrix.det_fin_two_of]
  ring

/-- Absolute Jacobian determinant `|det DT(u, v)| = u` for `0 ≤ u`. -/
theorem abs_det_fderiv_trapezoidMap {u : ℝ} (hu : 0 ≤ u) (v : ℝ) :
    |(fderiv ℝ (Function.uncurry trapezoidMap) (u, v)).det| = u := by
  rw [det_fderiv_trapezoidMap, abs_neg, abs_of_nonneg hu]

/-- Image of a rectangle `[u₁, u₂] × [v₁, v₂] ⊆ (0, ∞) × (0, 1)` under the trapezoidal
transformation is the trapezoid bounded by `u₁ ≤ x + y ≤ u₂` and the rays
`y = ((1 - v₂) / v₂) * x` and `y = ((1 - v₁) / v₁) * x`. -/
theorem trapezoidMap_image_Icc {u₁ u₂ v₁ v₂ : ℝ} (hu₁ : 0 < u₁)
    (hv₁ : 0 < v₁) (hv : v₁ ≤ v₂) (hv₂ : v₂ < 1) :
    (Function.uncurry trapezoidMap) '' (Set.Icc u₁ u₂ ×ˢ Set.Icc v₁ v₂) =
      {p : ℝ × ℝ | 0 < p.1 ∧ 0 < p.2 ∧ u₁ ≤ p.1 + p.2 ∧ p.1 + p.2 ≤ u₂ ∧
        (1 - v₂) / v₂ * p.1 ≤ p.2 ∧ p.2 ≤ (1 - v₁) / v₁ * p.1} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, ⟨hv1, hv2'⟩⟩, hxy⟩
    simp only [Function.uncurry_apply_pair, trapezoidMap_apply] at hxy
    rcases Prod.ext_iff.mp hxy with ⟨rfl, rfl⟩
    have hu_pos : 0 < u := hu₁.trans_le hu1
    have hv_pos : 0 < v := hv₁.trans_le hv1
    have hv_lt1 : v < 1 := hv2'.trans_lt hv₂
    have hv2_pos : 0 < v₂ := hv₁.trans_le hv
    refine ⟨mul_pos hu_pos hv_pos, mul_pos hu_pos (sub_pos.mpr hv_lt1), ?_, ?_, ?_, ?_⟩
    · linarith [show u * v + u * (1 - v) = u by ring]
    · linarith [show u * v + u * (1 - v) = u by ring]
    · rw [div_mul_eq_mul_div, div_le_iff₀ hv2_pos]
      nlinarith
    · rw [div_mul_eq_mul_div, le_div_iff₀ hv₁]
      nlinarith
  · rintro ⟨hx, hy, hsum1, hsum2, hlow, hhigh⟩
    have hxy : 0 < x + y := add_pos hx hy
    have hv2_pos : 0 < v₂ := hv₁.trans_le hv
    refine ⟨(x + y, x / (x + y)), ⟨⟨hsum1, hsum2⟩, ⟨?_, ?_⟩⟩, ?_⟩
    · rw [le_div_iff₀ hxy]
      rw [div_mul_eq_mul_div, le_div_iff₀ hv₁] at hhigh
      nlinarith
    · rw [div_le_iff₀ hxy]
      rw [div_mul_eq_mul_div, div_le_iff₀ hv2_pos] at hlow
      nlinarith
    · simp only [Function.uncurry_apply_pair, trapezoidMap_apply]
      ext
      · field_simp [hxy.ne']
      · field_simp [hxy.ne']; ring

/-- Exact bottom boundary ray at `v = 1 / 4`: `y = 3 * x`. -/
theorem trapezoidMap_bottom_ray (u : ℝ) :
    (trapezoidMap u (1 / 4)).2 = 3 * (trapezoidMap u (1 / 4)).1 := by
  simp only [trapezoidMap_apply]
  ring

/-- Exact top boundary ray at `v = 3 / 4`: `y = x / 3`. -/
theorem trapezoidMap_top_ray (u : ℝ) :
    (trapezoidMap u (3 / 4)).2 = (trapezoidMap u (3 / 4)).1 / 3 := by
  simp only [trapezoidMap_apply]
  ring

/-- Erratum counterexample for the mislabeled boundary ray `y = 4 * x / 3` on `v = 1 / 4`: for
every `u ≠ 0`, `(trapezoidMap u (1 / 4)).2 ≠ 4 / 3 * (trapezoidMap u (1 / 4)).1`. -/
theorem trapezoidMap_bottom_ray_counterexample :
    ∀ u : ℝ, u ≠ 0 → (trapezoidMap u (1 / 4)).2 ≠ (4 : ℝ) / 3 * (trapezoidMap u (1 / 4)).1 := by
  intro u hu h
  rw [trapezoidMap_bottom_ray] at h
  simp only [trapezoidMap_apply] at h
  exact hu (by linarith)

/-! ## Beta-Gamma Identity via Trapezoidal Change of Variables -/

/-- Product identity `gammaIntegral a * gammaIntegral b = gammaIntegral (a + b) *
betaIntegralReal a b` proved via the planar change of variables `trapezoidMap` on
`(0, ∞) × (0, 1)`. -/
theorem gamma_mul_gamma_eq_gamma_add_mul_beta_via_trapezoid (a b : ℝ) :
    gammaIntegral a * gammaIntegral b = gammaIntegral (a + b) * betaIntegralReal a b := by
  let g : ℝ × ℝ → ℝ := fun q ↦ q.1 ^ (a - 1) * q.2 ^ (b - 1) * Real.exp (-(q.1 + q.2))
  have h_prod_lhs :
      gammaIntegral a * gammaIntegral b =
        ∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.Ioi (0 : ℝ), g q := by
    rw [gammaIntegral_apply, gammaIntegral_apply, Measure.volume_eq_prod ℝ ℝ,
      ← setIntegral_prod_mul (fun x : ℝ ↦ x ^ (a - 1) * Real.exp (-x))
        (fun y : ℝ ↦ y ^ (b - 1) * Real.exp (-y)) (Set.Ioi 0) (Set.Ioi 0)]
    refine setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioi) fun q _ ↦ ?_
    dsimp only [g]
    calc q.1 ^ (a - 1) * Real.exp (-q.1) * (q.2 ^ (b - 1) * Real.exp (-q.2))
        = q.1 ^ (a - 1) * q.2 ^ (b - 1) * (Real.exp (-q.1) * Real.exp (-q.2)) := by ring
      _ = q.1 ^ (a - 1) * q.2 ^ (b - 1) * Real.exp (-(q.1 + q.2)) := by
        rw [← Real.exp_add, neg_add]
  have hS : MeasurableSet (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) :=
    measurableSet_Ioi.prod measurableSet_Ioo
  have hDT :
      ∀ p ∈ Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1,
        HasFDerivWithinAt (Function.uncurry trapezoidMap) (fderivTrapezoidMap p.1 p.2)
          (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) p :=
    fun p _ ↦ (hasFDerivAt_trapezoidMap p.1 p.2).hasFDerivWithinAt
  have h_chg := changeOfVariables_planar hS hDT trapezoidMap_bijOn.injOn g
  rw [trapezoidMap_bijOn.image_eq] at h_chg
  have h_congr :
      Set.EqOn
        (fun p : ℝ × ℝ ↦ |(fderivTrapezoidMap p.1 p.2).det| • g (Function.uncurry trapezoidMap p))
        (fun p : ℝ × ℝ ↦
          (p.1 ^ (a + b - 1) * Real.exp (-p.1)) * (p.2 ^ (a - 1) * (1 - p.2) ^ (b - 1)))
        (Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) := by
    rintro ⟨u, v⟩ ⟨hu, hv0, hv1⟩
    have h1mv : 0 < 1 - v := sub_pos.mpr hv1
    have hdet : |(fderivTrapezoidMap u v).det| = u := by
      rw [← fderiv_trapezoidMap u v, abs_det_fderiv_trapezoidMap hu.le v]
    have hsum : u * v + u * (1 - v) = u := by ring
    have hrpow : u * (u ^ (a - 1) * u ^ (b - 1)) = u ^ (a + b - 1) := by
      calc u * (u ^ (a - 1) * u ^ (b - 1))
          = u ^ (1 : ℝ) * (u ^ (a - 1) * u ^ (b - 1)) := by rw [Real.rpow_one]
        _ = u ^ (1 : ℝ) * u ^ (a - 1 + (b - 1)) := by rw [Real.rpow_add hu]
        _ = u ^ (1 + (a - 1 + (b - 1))) := by rw [← Real.rpow_add hu]
        _ = u ^ (a + b - 1) := by ring_nf
    simp only [smul_eq_mul, hdet, Function.uncurry_apply_pair, trapezoidMap_apply, g]
    rw [Real.mul_rpow hu.le hv0.le, Real.mul_rpow hu.le h1mv.le, hsum]
    calc u * (u ^ (a - 1) * v ^ (a - 1) * (u ^ (b - 1) * (1 - v) ^ (b - 1)) * Real.exp (-u))
        = (u * (u ^ (a - 1) * u ^ (b - 1))) * Real.exp (-u) *
            (v ^ (a - 1) * (1 - v) ^ (b - 1)) := by ring
      _ = (u ^ (a + b - 1) * Real.exp (-u)) * (v ^ (a - 1) * (1 - v) ^ (b - 1)) := by
        rw [hrpow]
  have h_prod_rhs :
      ∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.Ioo (0 : ℝ) 1,
          (p.1 ^ (a + b - 1) * Real.exp (-p.1)) * (p.2 ^ (a - 1) * (1 - p.2) ^ (b - 1)) =
        gammaIntegral (a + b) * betaIntegralReal a b := by
    rw [Measure.volume_eq_prod ℝ ℝ,
      setIntegral_prod_mul (fun u : ℝ ↦ u ^ (a + b - 1) * Real.exp (-u))
        (fun v : ℝ ↦ v ^ (a - 1) * (1 - v) ^ (b - 1)) (Set.Ioi 0) (Set.Ioo 0 1)]
    simp only [gammaIntegral_apply, betaIntegralReal_apply]
  rw [h_prod_lhs, h_chg, setIntegral_congr_fun hS h_congr, h_prod_rhs]

/-- Classical Gamma quotient formula `betaIntegralReal a b = Γ(a) * Γ(b) / Γ(a + b)` for
`0 < a` and `0 < b`. -/
theorem betaIntegralReal_eq_gamma_mul_div_gamma {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    betaIntegralReal a b = Real.Gamma a * Real.Gamma b / Real.Gamma (a + b) := by
  have hab : 0 < a + b := add_pos ha hb
  have h := gamma_mul_gamma_eq_gamma_add_mul_beta_via_trapezoid a b
  rw [gammaIntegral_eq_Real_Gamma ha, gammaIntegral_eq_Real_Gamma hb,
    gammaIntegral_eq_Real_Gamma hab] at h
  exact (eq_div_iff (Real.Gamma_pos_of_pos hab).ne').mpr (by linarith)

/-! ## Half-Integer Gamma Evaluations -/

/-- Evaluation `betaIntegralReal (1 / 2) (1 / 2) = (Real.Gamma (1 / 2)) ^ 2`. -/
theorem beta_half_half_eq_gamma_half_sq :
    betaIntegralReal (1 / 2) (1 / 2) = (Real.Gamma (1 / 2)) ^ 2 := by
  rw [betaIntegralReal_eq_gamma_mul_div_gamma (by norm_num) (by norm_num)]
  have h1 : (1 : ℝ) / 2 + 1 / 2 = 1 := by norm_num
  rw [h1, gamma_one_eq_one, div_one, sq]

/-- Evaluation `betaIntegralReal (1 / 2) (1 / 2) = π` derived from the substitution evaluation
`example1_integral_Ioo`. -/
theorem beta_half_half_eq_pi : betaIntegralReal (1 / 2) (1 / 2) = Real.pi := by
  rw [betaIntegralReal_apply]
  have h_congr :
      Set.EqOn
        (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2 - 1) * (1 - t) ^ ((1 : ℝ) / 2 - 1))
        (fun t : ℝ ↦ (Real.sqrt (t * (1 - t)))⁻¹) (Set.Ioo (0 : ℝ) 1) := by
    intro t ht
    dsimp only
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hexp : (1 : ℝ) / 2 - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [hexp, Real.rpow_neg ht.1.le, Real.rpow_neg h1t.le, ← Real.sqrt_eq_rpow,
      ← Real.sqrt_eq_rpow, ← mul_inv, ← Real.sqrt_mul ht.1.le]
  rw [setIntegral_congr_fun measurableSet_Ioo h_congr]
  exact example1_integral_Ioo

/-- Evaluation `Real.Gamma (1 / 2) = √π` via `betaIntegralReal (1 / 2) (1 / 2)`. -/
theorem gamma_one_half_eq_sqrt_pi_via_beta : Real.Gamma (1 / 2) = Real.sqrt Real.pi := by
  have h_sq : (Real.Gamma (1 / 2)) ^ 2 = Real.pi := by
    rw [← beta_half_half_eq_gamma_half_sq, beta_half_half_eq_pi]
  have h_nn : 0 ≤ Real.Gamma (1 / 2) := by
    rw [← gammaIntegral_eq_Real_Gamma (by norm_num), gammaIntegral_apply]
    exact setIntegral_nonneg measurableSet_Ioi fun t ht ↦
      mul_nonneg (Real.rpow_nonneg ht.le _) (Real.exp_pos _).le
  rw [← Real.sqrt_sq h_nn, h_sq]

/-- Evaluation `Real.Gamma (3 / 2) = √π / 2`. -/
theorem gamma_three_halves_eq : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
  have h32 : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
  rw [h32, ← gammaIntegral_eq_Real_Gamma (by norm_num),
    gammaIntegral_add_one_by_parts (by norm_num), gammaIntegral_eq_Real_Gamma (by norm_num),
    gamma_one_half_eq_sqrt_pi_via_beta]
  ring

/-- Recurrence `Real.Gamma ((n + 2) / 2) = (n / 2) * Real.Gamma (n / 2)` for `0 < n`. -/
theorem gamma_half_add_one {n : ℝ} (hn : 0 < n) :
    Real.Gamma ((n + 2) / 2) = (n / 2) * Real.Gamma (n / 2) := by
  have h_eq : (n + 2) / 2 = n / 2 + 1 := by ring
  rw [h_eq, ← gammaIntegral_eq_Real_Gamma (by positivity),
    gammaIntegral_add_one_by_parts (by positivity), gammaIntegral_eq_Real_Gamma (by positivity)]

end

end Papers.arxiv_2609_30529

end
