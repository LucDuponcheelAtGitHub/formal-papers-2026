module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Robles, Alexandru Zaharescu, Dirk
   Zeindler, "On the exponential sum over squarefree integers", arXiv:2609.03961v1,
   https://arxiv.org/abs/2609.03961. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_03961.BruedernPerelliDefs

import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
import PaperLib.NumberTheory.Farey.Mediant
import PaperLib.NumberTheory.Farey.Sequence
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds

/-!
# Cubic Reduction and Unconditional Major-Arc Main Term for Three Squarefree Summands

This module formalizes the cubic circle-method reduction and the unconditional Farey major-arc
main-term asymptotic for the ternary squarefree representation count $r_3(N)$ in Section 6
(`sec:three`) of Nicolas Robles, Alexandru Zaharescu, and Dirk Zeindler, *On the exponential sum
over squarefree integers* (`arXiv:2609.03961v1`), in Lean with standard axioms.

## Source correspondence

- `squarefree_rzz_arxiv.tex` (Section 6, `sec:three`, `cor:r3`):
  - Cubic reduction (`[BP, (38)]`): `intervalIntegrable_majorArcDiscrepancy`,
    `intervalIntegrable_norm_majorArcApprox_sq_mul_norm_majorArcDiscrepancy`,
    `intervalIntegrable_norm_majorArcDiscrepancy_cube`,
    `norm_exp_neg_one_mul_sqfreeRepCount_three_sub_majorArcApprox_le`.
  - Main-term asymptotic (`[BP, (45) and p. 610]`):
    `exists_integral_majorArcApprox_cube_sub_singularSeriesThree_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_03961

open Complex Filter MeasureTheory Real Set
open scoped ArithmeticFunction.Moebius BigOperators Topology

/-! ### Part 1: Error integrability and cubic reduction -/

section CubicReduction

private lemma norm_majorArcApprox_le_two_mul_aux {N : ℝ} (hN : 1 ≤ N) (α : ℝ) :
    ‖majorArcApprox N α‖ ≤ 2 * N := by
  have hNpos : 0 < N := by linarith only [hN]
  have hq : (1 : ℝ) ≤ (fareyCenter N α).den := by exact_mod_cast (fareyCenter N α).den_pos
  have hden : (1 : ℝ) ≤ 1 + N * |Int.fract α - (fareyCenter N α : ℝ)| := by
    linarith [mul_nonneg hNpos.le (abs_nonneg (Int.fract α - (fareyCenter N α : ℝ)))]
  exact (norm_majorArcApprox_le_on_arc hN α).trans ((div_le_div₀ (by positivity)
    (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hNpos.le zero_lt_one hq) zero_le_two)
    zero_lt_one hden).trans_eq (by ring))

private lemma norm_majorArcDiscrepancy_le_three_mul {N : ℝ} (hN : 1 ≤ N) (α : ℝ) :
    ‖majorArcDiscrepancy N α‖ ≤ 3 * N := by
  rw [majorArcDiscrepancy_def]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_abelSqfreeExpSum_le α (by linarith only [hN]))
    (norm_majorArcApprox_le_two_mul_aux hN α)).trans_eq (by ring))

/-- Interval integrability of `majorArcDiscrepancy N` on $[0, 1]$ for $1 \le N$. -/
theorem intervalIntegrable_majorArcDiscrepancy {N : ℝ} (hN : 1 ≤ N) :
    IntervalIntegrable (majorArcDiscrepancy N) MeasureTheory.volume 0 1 := by
  rw [funext (majorArcDiscrepancy_def N)]
  exact ((continuous_abelSqfreeExpSum N).intervalIntegrable 0 1).sub
    (intervalIntegrable_majorArcApprox hN)

/-- Interval integrability of $\|\tilde S^*(\alpha; N)\|^2 \|\Xi(\alpha; N)\|$ on $[0, 1]$. -/
theorem intervalIntegrable_norm_majorArcApprox_sq_mul_norm_majorArcDiscrepancy {N : ℝ}
    (hN : 1 ≤ N) :
    IntervalIntegrable (fun α : ℝ ↦ ‖majorArcApprox N α‖ ^ 2 * ‖majorArcDiscrepancy N α‖)
      MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hS := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegrable_majorArcApprox hN)).aestronglyMeasurable
  have hX := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegrable_majorArcDiscrepancy hN)).aestronglyMeasurable
  refine (integrableOn_const (C := 12 * N ^ 3) (hs := measure_Ioc_lt_top.ne)).mono'
    ((hS.norm.pow 2).mul hX.norm) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with α _
  rw [Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_majorArcApprox_le_two_mul_aux hN α) 2)
    (norm_majorArcDiscrepancy_le_three_mul hN α) (norm_nonneg _) (by positivity)).trans_eq (by ring)

/-- Interval integrability of $\|\Xi(\alpha; N)\|^3$ on $[0, 1]$ for $1 \le N$. -/
theorem intervalIntegrable_norm_majorArcDiscrepancy_cube {N : ℝ} (hN : 1 ≤ N) :
    IntervalIntegrable (fun α : ℝ ↦ ‖majorArcDiscrepancy N α‖ ^ 3) MeasureTheory.volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hX := ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
    (intervalIntegrable_majorArcDiscrepancy hN)).aestronglyMeasurable
  refine (integrableOn_const (C := 27 * N ^ 3) (hs := measure_Ioc_lt_top.ne)).mono'
    (hX.norm.pow 3) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with α _
  rw [Real.norm_of_nonneg (by positivity)]
  exact (pow_le_pow_left₀ (norm_nonneg _)
    (norm_majorArcDiscrepancy_le_three_mul hN α) 3).trans_eq (by ring)

private lemma cubic_discrepancy_real_ineq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 ≤ 5 * a ^ 2 * b + 4 * b ^ 3 := by
  linarith [mul_nonneg hb (sq_nonneg (a - b)), mul_nonneg ha (sq_nonneg b), pow_nonneg hb 3,
    show b * (a - b) ^ 2 = a ^ 2 * b - 2 * a * b ^ 2 + b ^ 3 by ring]

/-- Cubic circle-method reduction: for every integer $N \ge 1$, the difference between
$e^{-1} r_3(N)$ and $\int_0^1 \tilde S^*(\alpha; N)^3 e(-\alpha N)\,d\alpha$ is bounded by
$5 \int_0^1 \|\tilde S^*(\alpha; N)\|^2 \|\Xi(\alpha; N)\|\,d\alpha
  + 4 \int_0^1 \|\Xi(\alpha; N)\|^3\,d\alpha$. -/
theorem norm_exp_neg_one_mul_sqfreeRepCount_three_sub_majorArcApprox_le {N : ℕ} (hN : 1 ≤ N) :
    ‖(Real.exp (-1) : ℂ) * (sqfreeRepCount 3 N : ℂ) -
        ∫ α in (0 : ℝ)..1, majorArcApprox N α ^ 3 * CircleMethod.stdExp (-α * N)‖ ≤
      5 * (∫ α in (0 : ℝ)..1, ‖majorArcApprox N α‖ ^ 2 * ‖majorArcDiscrepancy N α‖) +
        4 * (∫ α in (0 : ℝ)..1, ‖majorArcDiscrepancy N α‖ ^ 3) := by
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hint_abel : IntervalIntegrable
      (fun α : ℝ ↦ abelSqfreeExpSum α N ^ 3 * CircleMethod.stdExp (-α * N)) volume 0 1 :=
    Continuous.intervalIntegrable (Continuous.mul ((continuous_abelSqfreeExpSum N).pow 3)
      (CircleMethod.continuous_stdExp.comp (continuous_id.neg.mul continuous_const))) 0 1
  have hint_star := intervalIntegrable_majorArcApprox_pow_mul_stdExp hNR 3 N
  have hint_E4 := intervalIntegrable_norm_majorArcApprox_sq_mul_norm_majorArcDiscrepancy hNR
  have hint_E5 := intervalIntegrable_norm_majorArcDiscrepancy_cube hNR
  have hint_rhs := (hint_E4.const_mul 5).add (hint_E5.const_mul 4)
  rw [← integral_abelSqfreeExpSum_pow_mul_stdExp 3 hN,
    ← intervalIntegral.integral_sub hint_abel hint_star,
    intervalIntegral.integral_of_le zero_le_one]
  have hpt : ∀ α : ℝ, ‖abelSqfreeExpSum α N ^ 3 * CircleMethod.stdExp (-α * N) -
        majorArcApprox N α ^ 3 * CircleMethod.stdExp (-α * N)‖ ≤
      5 * (‖majorArcApprox N α‖ ^ 2 * ‖majorArcDiscrepancy N α‖) +
        4 * ‖majorArcDiscrepancy N α‖ ^ 3 := fun α ↦ by
    set S := majorArcApprox N α; set X := majorArcDiscrepancy N α
    have hsum : abelSqfreeExpSum α N = S + X := by simp [S, X, majorArcDiscrepancy_def]
    rw [show abelSqfreeExpSum α N ^ 3 * CircleMethod.stdExp (-α * N) -
          S ^ 3 * CircleMethod.stdExp (-α * N) =
        (3 * S ^ 2 * X + 3 * S * X ^ 2 + X ^ 3) * CircleMethod.stdExp (-α * N) by rw [hsum]; ring,
      norm_mul, CircleMethod.norm_stdExp, mul_one]
    have htri : ‖3 * S ^ 2 * X + 3 * S * X ^ 2 + X ^ 3‖ ≤
        3 * ‖S‖ ^ 2 * ‖X‖ + 3 * ‖S‖ * ‖X‖ ^ 2 + ‖X‖ ^ 3 :=
      ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans_eq
        (by simp [norm_pow])
    exact htri.trans (by
      simpa [mul_assoc] using cubic_discrepancy_real_ineq (norm_nonneg S) (norm_nonneg X))
  refine (norm_integral_le_integral_norm _).trans ((setIntegral_mono_on
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (hint_abel.sub hint_star)).norm
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_rhs)
    measurableSet_Ioc (fun α _ ↦ hpt α)).trans_eq ?_)
  rw [← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_add (hint_E4.const_mul 5) (hint_E5.const_mul 4),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]

end CubicReduction

/-! ### Part 2: Unconditional major-arc main-term asymptotic -/

section MajorArcMainTerm

private noncomputable def majorArcKernel (N β : ℝ) : ℂ :=
  ((1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ)) ^ (-3 : ℤ) * CircleMethod.stdExp (-β * N)

private lemma continuous_majorArcKernel {N : ℝ} (hN : 0 < N) : Continuous (majorArcKernel N) := by
  refine (Continuous.zpow₀ (by fun_prop) _ fun β ↦ Or.inl fun h ↦ ?_).mul
    (CircleMethod.continuous_stdExp.comp (continuous_id.neg.mul continuous_const))
  have hre := congrArg Complex.re h
  simp only [Complex.sub_re, one_div, Complex.inv_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.normSq_ofReal, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, Complex.I_re,
    mul_zero, Complex.I_im, mul_one, sub_zero, mul_im, Complex.zero_re, zero_mul] at hre
  have hpos : 0 < N / (N * N) := by positivity
  linarith

private lemma integrable_majorArcKernel {N : ℝ} (hN : 0 < N) : Integrable (majorArcKernel N) := by
  let c : ℝ := min (1 / N) (2 * Real.pi)
  have hc : 0 < c := lt_min (one_div_pos.mpr hN) (by positivity)
  refine (integrable_inv_one_add_sq.const_mul (c⁻¹ ^ 3)).mono'
    (continuous_majorArcKernel hN).aestronglyMeasurable (Eventually.of_forall fun β ↦ ?_)
  dsimp [majorArcKernel]
  rw [norm_mul, CircleMethod.norm_stdExp, mul_one, norm_zpow, zpow_neg, zpow_ofNat]
  have hnsq : ‖(1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ)‖ ^ 2 =
      (1 / N) ^ 2 + (2 * Real.pi * β) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq]; simp [Complex.normSq_apply]; ring
  have hc_sq : c ^ 2 * (1 + β ^ 2) ≤ ‖(1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ)‖ ^ 2 := by
    rw [hnsq]; have h1 : c ^ 2 ≤ (1 / N) ^ 2 := pow_le_pow_left₀ hc.le (min_le_left _ _) 2
    have h2 : c ^ 2 * β ^ 2 ≤ (2 * Real.pi * β) ^ 2 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hc.le (min_le_right _ _) 2) (sq_nonneg β)
    linarith
  have hsq6 : (c ^ 3 * (1 + β ^ 2)) ^ 2 ≤
      (‖(1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ)‖ ^ 3) ^ 2 := by
    calc (c ^ 3 * (1 + β ^ 2)) ^ 2 ≤ (c ^ 2 * (1 + β ^ 2)) ^ 3 := by
          nlinarith [sq_nonneg β, pow_nonneg hc.le 6]
      _ ≤ (‖(1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ)‖ ^ 2) ^ 3 :=
          pow_le_pow_left₀ (by positivity) hc_sq 3
      _ = (‖(1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ)‖ ^ 3) ^ 2 := by ring
  exact (inv_anti₀ (by positivity) (abs_le_of_sq_le_sq' hsq6 (by positivity)).2).trans_eq
    (by rw [mul_inv, inv_pow])

private lemma norm_integral_majorArcKernel_sub_intervalIntegral_le {N a b δ : ℝ}
    (hN : 0 < N) (hδ : 0 < δ) (ha : a ≤ -δ) (hb : δ ≤ b) :
    ‖(∫ β : ℝ, majorArcKernel N β) - ∫ β in a..b, majorArcKernel N β‖ ≤ 1 / δ ^ 2 := by
  have hker_bd : ∀ {β : ℝ}, β ≠ 0 → ‖majorArcKernel N β‖ ≤ |β| ^ (-3 : ℝ) := fun {β} hβ ↦ by
    have hβ_pos : 0 < |β| := abs_pos.mpr hβ
    dsimp [majorArcKernel]
    rw [norm_mul, CircleMethod.norm_stdExp, mul_one, norm_zpow, zpow_neg, zpow_ofNat]
    have him : |((1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ)).im| = 2 * Real.pi * |β| := by
      simp [abs_mul, abs_of_pos Real.pi_pos]
    have hge : |β| ≤ ‖(1 / (N : ℂ)) - 2 * Real.pi * Complex.I * (β : ℂ)‖ :=
      (by nlinarith [Real.two_le_pi, hβ_pos] : |β| ≤ 2 * Real.pi * |β|).trans
        (him ▸ Complex.abs_im_le_norm _)
    refine (inv_anti₀ (pow_pos hβ_pos 3) (pow_le_pow_left₀ hβ_pos.le hge 3)).trans_eq ?_
    rw [Real.rpow_neg hβ_pos.le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hab : a ≤ b := by linarith
  have hint := integrable_majorArcKernel hN
  have hdiff : (∫ β : ℝ, majorArcKernel N β) - ∫ β in a..b, majorArcKernel N β =
      (∫ β in Set.Iic a, majorArcKernel N β) + ∫ β in Set.Ioi b, majorArcKernel N β := by
    rw [(intervalIntegral.integral_Iic_add_Ioi hint.integrableOn hint.integrableOn).symm,
      ← Set.Iic_union_Ioc_eq_Iic hab,
      setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc hint.integrableOn
        hint.integrableOn, intervalIntegral.integral_of_le hab]; ring
  have hrpow_int := integrableOn_Ioi_rpow_of_lt (a := -3) (by norm_num) hδ
  have hrpow_val : ∫ t in Set.Ioi δ, t ^ (-3 : ℝ) = 1 / (2 * δ ^ 2) := by
    rw [integral_Ioi_rpow_of_lt (by norm_num) hδ, show (-3 : ℝ) + 1 = -2 by norm_num,
      Real.rpow_neg hδ.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    field_simp [hδ.ne']
  have hright : ‖∫ β in Set.Ioi b, majorArcKernel N β‖ ≤ 1 / (2 * δ ^ 2) :=
    (norm_integral_le_integral_norm _).trans <|
      (setIntegral_mono_set hint.norm.integrableOn (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall (Set.Ioi_subset_Ioi hb))).trans <|
      (setIntegral_mono_on hint.norm.integrableOn hrpow_int measurableSet_Ioi fun β hβ ↦ by
        have hpos := lt_trans hδ hβ
        simpa [abs_of_pos hpos] using hker_bd hpos.ne').trans_eq hrpow_val
  have hleft_flip : ∫ β in Set.Iic a, ‖majorArcKernel N β‖ =
      ∫ t in Set.Ioi (-a), ‖majorArcKernel N (-t)‖ := by
    rw [← integral_indicator measurableSet_Iic, ← MeasureTheory.integral_neg_eq_self]
    have hind : (fun t : ℝ ↦ Set.indicator (Set.Iic a) (fun x ↦ ‖majorArcKernel N x‖) (-t)) =
        Set.indicator (Set.Ici (-a)) (fun t ↦ ‖majorArcKernel N (-t)‖) := by
      ext t; by_cases ht : -t ≤ a
      · simp [Set.indicator_of_mem, Set.mem_Iic.mpr ht, Set.mem_Ici.mpr (by linarith : -a ≤ t)]
      · simp [Set.indicator_of_notMem, ht, (by linarith : ¬ (-a ≤ t))]
    rw [hind, integral_indicator measurableSet_Ici]; exact setIntegral_congr_set Ioi_ae_eq_Ici.symm
  have hneg_int : Integrable (fun t : ℝ ↦ ‖majorArcKernel N (-t)‖) := hint.norm.comp_neg
  have hleft : ‖∫ β in Set.Iic a, majorArcKernel N β‖ ≤ 1 / (2 * δ ^ 2) :=
    (norm_integral_le_integral_norm _).trans <| hleft_flip.trans_le <|
      (setIntegral_mono_set hneg_int.integrableOn (Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Eventually.of_forall (Set.Ioi_subset_Ioi (by linarith : δ ≤ -a)))).trans <|
      (setIntegral_mono_on hneg_int.integrableOn hrpow_int measurableSet_Ioi fun t ht ↦ by
        have hpos := lt_trans hδ ht
        simpa [abs_neg, abs_of_pos hpos] using
          hker_bd (neg_ne_zero.mpr hpos.ne')).trans_eq hrpow_val
  rw [hdiff]; exact (norm_add_le _ _).trans ((add_le_add hleft hright).trans_eq (by ring))

private noncomputable def fareyShiftedLeft (M₀ : ℕ) (r : ℚ) : ℝ :=
  if r = 0 then -1 / ((M₀ : ℝ) + 1) else (Rat.fareyLeftCut M₀ r : ℝ) - (r : ℝ)

private noncomputable def fareyShiftedRight (M₀ : ℕ) (r : ℚ) : ℝ :=
  (Rat.fareyRightCut M₀ r : ℝ) - (r : ℝ)

private lemma integral_majorArcApprox_cube_eq_sum_fareyHalfOpen {N : ℕ} (hN : 1 ≤ N) :
    ∫ α in (0 : ℝ)..1, majorArcApprox N α ^ 3 * CircleMethod.stdExp (-α * N) =
      ∑ r ∈ Rat.fareyHalfOpenFinset ⌊Real.sqrt N⌋₊,
        (((6 / Real.pi ^ 2) ^ 3 * bpMultG r.den ^ 3 : ℝ) : ℂ) * CircleMethod.stdExp (-(r : ℝ) * N) *
          ∫ β in (fareyShiftedLeft ⌊Real.sqrt N⌋₊ r)..(fareyShiftedRight ⌊Real.sqrt N⌋₊ r),
            majorArcKernel N β := by
  set M₀ : ℕ := ⌊Real.sqrt N⌋₊
  have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < N := by positivity
  have hM₀ : 1 ≤ M₀ := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr hNR)
  have harc : ∀ r ∈ Rat.fareyFinset M₀,
      ∫ α in (Rat.fareyLeftCut M₀ r : ℝ)..(Rat.fareyRightCut M₀ r : ℝ),
          majorArcApprox N α ^ 3 * CircleMethod.stdExp (-α * N) =
        (((6 / Real.pi ^ 2) ^ 3 * bpMultG r.den ^ 3 : ℝ) : ℂ) * CircleMethod.stdExp (-(r : ℝ) * N) *
          ∫ β in ((Rat.fareyLeftCut M₀ r : ℝ) - (r : ℝ))..((Rat.fareyRightCut M₀ r : ℝ) - (r : ℝ)),
            majorArcKernel N β := fun r hr ↦ by
    set a : ℝ := (Rat.fareyLeftCut M₀ r : ℝ); set b : ℝ := (Rat.fareyRightCut M₀ r : ℝ)
    have hab : a ≤ b := Rat.cast_le.mpr
      ((Rat.fareyLeftCut_le_self hr).trans (Rat.self_le_fareyRightCut hr))
    let c : ℂ := (((6 / Real.pi ^ 2) ^ 3 * bpMultG r.den ^ 3 : ℝ) : ℂ) *
      CircleMethod.stdExp (-(r : ℝ) * N)
    have hneb : ∀ᵐ α ∂MeasureTheory.volume, α ≠ b := by
      rw [ae_iff, show {α : ℝ | ¬ α ≠ b} = {b} by ext α; simp]; exact measure_singleton _
    have hcongr : ∫ α in a..b, majorArcApprox N α ^ 3 * CircleMethod.stdExp (-α * N) =
        ∫ α in a..b, c * majorArcKernel N (α - (r : ℝ)) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [hneb] with α hαb hαI
      rw [Set.uIoc_of_le hab] at hαI
      have hIoo : α ∈ Set.Ioo a b := ⟨hαI.1, lt_of_le_of_ne hαI.2 hαb⟩
      have hIcc := Rat.fareyArc_subset_Icc hr (Rat.mem_fareyArc.mpr (Set.Ioo_subset_Icc_self hIoo))
      have hb_le1 : b ≤ 1 := (Rat.fareyArc_subset_Icc hr (Rat.mem_fareyArc.mpr ⟨hab, le_rfl⟩)).2
      have hcent := fareyCenter_eq_of_mem_Ioo hNR hr hIoo
      have hfract := Int.fract_eq_self.mpr ⟨hIcc.1, lt_of_lt_of_le hIoo.2 hb_le1⟩
      have hexp : CircleMethod.stdExp (-α * N) =
          CircleMethod.stdExp (-(r : ℝ) * N) * CircleMethod.stdExp (-(α - (r : ℝ)) * N) := by
        rw [← CircleMethod.stdExp_add]; congr 1; ring
      simp only [majorArcApprox_def, hNR, ↓reduceIte, hcent, hfract, hexp, c, majorArcKernel,
        zpow_neg, zpow_ofNat, mul_pow, ← inv_pow]; push_cast; ring
    rw [hcongr, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_right (majorArcKernel N) (r : ℝ)]
  rw [Rat.intervalIntegral_volume_zero_one_eq_sum_fareyCut hM₀
      (intervalIntegrable_majorArcApprox_pow_mul_stdExp hNR 3 N), Finset.sum_congr rfl harc,
    Rat.fareyFinset_eq_insert_one hM₀, Finset.sum_insert (Rat.not_one_mem_fareyHalfOpenFinset M₀)]
  have h0_mem := Rat.zero_mem_fareyHalfOpenFinset hM₀
  rw [← Finset.insert_erase h0_mem, Finset.sum_insert (Finset.notMem_erase 0 _),
    Finset.sum_insert (Finset.notMem_erase 0 _), ← add_assoc]
  congr 1
  · have hden1 : (1 : ℚ).den = 1 := rfl; have hden0 : (0 : ℚ).den = 1 := rfl
    have hexp1 : CircleMethod.stdExp (-((1 : ℚ) : ℝ) * N) = 1 := by
      simpa using CircleMethod.stdExp_intCast (-(N : ℤ))
    have hL1 : (Rat.fareyLeftCut M₀ 1 : ℝ) - ((1 : ℚ) : ℝ) = fareyShiftedLeft M₀ 0 := by
      rw [Rat.fareyLeftCut_one_right hM₀]; simp only [fareyShiftedLeft, ↓reduceIte]; push_cast
      field_simp [(by positivity : (M₀ : ℝ) + 1 ≠ 0)]; ring
    rw [hden1, hden0, hexp1, show CircleMethod.stdExp (-((0 : ℚ) : ℝ) * N) = 1 by simp, hL1,
      show (Rat.fareyRightCut M₀ 1 : ℝ) - ((1 : ℚ) : ℝ) = 0 by simp,
      show (Rat.fareyLeftCut M₀ 0 : ℝ) - ((0 : ℚ) : ℝ) = 0 by simp,
      show (Rat.fareyRightCut M₀ 0 : ℝ) - ((0 : ℚ) : ℝ) = fareyShiftedRight M₀ 0 by
        simp [fareyShiftedRight], mul_one, ← mul_add,
      intervalIntegral.integral_add_adjacent_intervals
        ((continuous_majorArcKernel hN_pos).intervalIntegrable _ _)
        ((continuous_majorArcKernel hN_pos).intervalIntegrable _ _)]
  · exact Finset.sum_congr rfl fun r hr ↦ by
      simp only [fareyShiftedLeft, fareyShiftedRight, (Finset.mem_erase.mp hr).1, ↓reduceIte]

private lemma fareyShifted_bounds {N : ℕ} (hN : 1 ≤ N) {r : ℚ}
    (hr : r ∈ Rat.fareyHalfOpenFinset ⌊Real.sqrt N⌋₊) :
    fareyShiftedLeft ⌊Real.sqrt N⌋₊ r ≤ -1 / (2 * (r.den : ℝ) * Real.sqrt N) ∧
      1 / (2 * (r.den : ℝ) * Real.sqrt N) ≤ fareyShiftedRight ⌊Real.sqrt N⌋₊ r := by
  set M₀ : ℕ := ⌊Real.sqrt N⌋₊; have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hM₀ : 1 ≤ M₀ := Nat.floor_pos.mpr (Real.one_le_sqrt.mpr hNR)
  have hM₀_le := Nat.floor_le (Real.sqrt_nonneg N)
  have hr_fin := Rat.fareyHalfOpenFinset_subset_fareyFinset M₀ hr
  obtain ⟨⟨hr_nn, hr_lt1⟩, hr_den⟩ := Rat.mem_fareyHalfOpenFinset.mp hr
  have hr_denR := (Nat.cast_le (α := ℝ).mpr hr_den).trans hM₀_le
  have hq_pos := Nat.cast_pos (α := ℝ).mpr r.den_pos
  by_cases hr0 : r = 0
  · subst hr0; have hden0 : ((0 : ℚ).den : ℝ) = 1 := by norm_num
    have hwidth : 1 / (2 * Real.sqrt N) ≤ 1 / ((M₀ : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith [Real.one_le_sqrt.mpr hNR])
    refine ⟨by simp only [fareyShiftedLeft, ↓reduceIte, hden0, mul_one, neg_div]; linarith, ?_⟩
    simp only [fareyShiftedRight, Rat.fareyRightCut_zero_right hM₀, Rat.cast_zero, sub_zero,
      hden0, mul_one]; push_cast; exact hwidth
  · have hr_pos := lt_of_le_of_ne hr_nn (Ne.symm hr0)
    have hwidth : 1 / (2 * (r.den : ℝ) * Real.sqrt N) ≤ 1 / ((r.den : ℝ) * ((r.den : ℝ) + M₀)) :=
      one_div_le_one_div_of_le (by positivity) ((mul_le_mul_of_nonneg_left
        (by linarith : (r.den : ℝ) + M₀ ≤ 2 * Real.sqrt N) hq_pos.le).trans_eq (by ring))
    have hL_rat := Rat.cast_le (K := ℝ).mpr (Rat.le_sub_fareyLeftCut hr_fin hr_pos)
    have hR_rat := Rat.cast_le (K := ℝ).mpr (Rat.le_fareyRightCut_sub hr_fin hr_lt1)
    push_cast at hL_rat hR_rat
    refine ⟨?_, by simp only [fareyShiftedRight]; exact hwidth.trans hR_rat⟩
    simp only [fareyShiftedLeft, hr0, ↓reduceIte]
    have h1 := hwidth.trans hL_rat; rw [neg_div]; linarith

private lemma den_natCast_div_eq {q a : ℕ} (hq : 1 ≤ q) (hcop : a.Coprime q) :
    ((a : ℚ) / (q : ℚ)).den = q := Int.ofNat_inj.mp <| by
  simpa using Rat.den_div_eq_of_isCoprime (a := (a : ℤ)) (b := (q : ℤ)) (by exact_mod_cast hq)
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop))

private lemma sum_fareyHalfOpenFinset_eq_sum_coprime {E : Type*} [AddCommMonoid E]
    (M₀ : ℕ) (Φ : ℚ → E) : ∑ r ∈ Rat.fareyHalfOpenFinset M₀, Φ r =
      ∑ q ∈ Finset.Icc 1 M₀, ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
        Φ ((a : ℚ) / (q : ℚ)) := by
  rw [Rat.fareyHalfOpenFinset_def, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Finset.mem_Icc.mp hq).1)
    exact Finset.sum_image fun a₁ _ a₂ _ h ↦ Nat.cast_inj.mp ((div_left_inj₀ hq_ne).mp h)
  · intro q₁ hq₁ q₂ hq₂ hne; refine Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦ hne ?_
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hr₁
    obtain ⟨a₂, ha₂, heq⟩ := Finset.mem_image.mp hr₂
    have hd₁ := den_natCast_div_eq (Finset.mem_Icc.mp hq₁).1 (Finset.mem_filter.mp ha₁).2
    have hd₂ := den_natCast_div_eq (Finset.mem_Icc.mp hq₂).1 (Finset.mem_filter.mp ha₂).2
    rw [heq] at hd₂; exact hd₁.symm.trans hd₂

private lemma sum_fareyHalfOpen_den_stdExp (M₀ N : ℕ) (g : ℕ → ℂ) :
    ∑ r ∈ Rat.fareyHalfOpenFinset M₀, g r.den * CircleMethod.stdExp (-(r : ℝ) * N) =
      ∑ q ∈ Finset.Icc 1 M₀, g q * (ZMod.intRamanujanSum q (-N) : ℂ) := by
  rw [sum_fareyHalfOpenFinset_eq_sum_coprime M₀]; refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq1 := (Finset.mem_Icc.mp hq).1; have : NeZero q := ⟨Nat.ne_of_gt hq1⟩
  have hcongr : ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
        g ((a : ℚ) / (q : ℚ)).den * CircleMethod.stdExp (-((((a : ℚ) / (q : ℚ) : ℚ) : ℝ)) * N) =
      ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q),
        g q * ZMod.stdAddChar (((-(N : ℤ) : ℤ) : ZMod q) * (a : ZMod q)) :=
    Finset.sum_congr rfl fun a ha ↦ by
      rw [den_natCast_div_eq hq1 (Finset.mem_filter.mp ha).2,
        show -((((a : ℚ) / (q : ℚ) : ℚ) : ℝ)) * (N : ℝ) =
          (((-(N : ℤ) * (a : ℤ) : ℤ) : ℝ) / (q : ℝ)) by push_cast; ring,
        CircleMethod.stdExp_div_eq_stdAddChar]; congr 2; push_cast; rfl
  rw [hcongr, ← Finset.mul_sum, ← ZMod.ramanujanSum_eq_sum_coprime,
    ZMod.ramanujanSum_intCast_eq_intRamanujanSum q (-(N : ℤ))]

private lemma sum_fareyHalfOpen_den_le (M₀ : ℕ) {g : ℕ → ℝ} (hg : ∀ q, 0 ≤ g q) :
    ∑ r ∈ Rat.fareyHalfOpenFinset M₀, g r.den ≤ ∑ q ∈ Finset.Icc 1 M₀, (q : ℝ) * g q := by
  rw [sum_fareyHalfOpenFinset_eq_sum_coprime M₀]; refine Finset.sum_le_sum fun q hq ↦ ?_
  have hq1 := (Finset.mem_Icc.mp hq).1
  have hcard : (((Finset.range q).filter (Nat.Coprime · q)).card : ℝ) ≤ q := by
    exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range q)
  have hcongr : ∑ a ∈ (Finset.range q).filter (Nat.Coprime · q), g ((a : ℚ) / (q : ℚ)).den =
      ∑ _a ∈ (Finset.range q).filter (Nat.Coprime · q), g q :=
    Finset.sum_congr rfl fun a ha ↦ by rw [den_natCast_div_eq hq1 (Finset.mem_filter.mp ha).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hcard (hg q)

private lemma sum_le_of_injOn {α β : Type*} {S : Finset α} {T : Finset β}
    {f : α → ℝ} {g : β → ℝ} (φ : α → β) (hinj : Set.InjOn φ S)
    (hg : ∀ y ∈ T, 0 ≤ g y) (h : ∀ x ∈ S, φ x ∈ T ∧ f x ≤ g (φ x)) :
    ∑ x ∈ S, f x ≤ ∑ y ∈ T, g y := by
  classical
  exact (Finset.sum_le_sum fun x hx ↦ (h x hx).2).trans <|
    (Finset.sum_image (f := g) hinj).symm.trans_le <| Finset.sum_le_sum_of_subset_of_nonneg
      (fun y hy ↦ by obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy; exact (h x hx).1)
      fun y hy _ ↦ hg y hy

private lemma sum_Icc_inv_sq_le_two (K : ℕ) :
    ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 := by
  rcases K with _ | n
  · simp
  · suffices h : ∑ m ∈ Finset.Icc 1 (n + 1), (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 - 1 / ((n : ℝ) + 1) from
      h.trans (by linarith [show (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) by positivity])
    induction n with
    | zero => simp; norm_num
    | succ k ih =>
      rw [show Finset.Icc 1 (k + 2) = insert (k + 2) (Finset.Icc 1 (k + 1)) by ext m; simp; omega,
        Finset.sum_insert (by simp)]
      have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
      have hstep : 1 / ((k : ℝ) + 2) ^ 2 ≤ 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
        rw [div_sub_div _ _ hk1.ne' hk2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      push_cast at ih ⊢; rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]; linarith

private lemma mul_rpow_quarter {x : ℝ} (hx : 0 < x) : x * x ^ (1 / 4 : ℝ) = x ^ (5 / 4 : ℝ) := by
  calc x * x ^ (1 / 4 : ℝ) = x ^ (1 : ℝ) * x ^ (1 / 4 : ℝ) := by rw [Real.rpow_one]
    _ = x ^ (5 / 4 : ℝ) := by rw [← Real.rpow_add hx]; norm_num

private lemma eq_cubeFree_of_bpMultG_ne_zero {q : ℕ} (hq : bpMultG q ≠ 0) :
    q = cubeFreePart₁ q * cubeFreePart₂ q ^ 2 ∧
      |bpMultG q| ≤ (Real.pi ^ 2 / 6) / ((cubeFreePart₁ q : ℝ) * cubeFreePart₂ q) ^ 2 :=
  (abs_bpMultG_le_cubeFree (by rintro rfl; exact hq (by simp))).resolve_left hq

private lemma sum_bpMultG_cube_mul_cube_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ q ∈ Finset.Icc 1 ⌊Real.sqrt N⌋₊, |bpMultG q| ^ 3 * (q : ℝ) ^ 3 ≤
      2 * (Real.pi ^ 2 / 6) ^ 3 * (N : ℝ) ^ (1 / 4 : ℝ) := by
  set M₀ : ℕ := ⌊Real.sqrt N⌋₊; set M₂ : ℕ := ⌊(N : ℝ) ^ (1 / 4 : ℝ)⌋₊
  let S : Finset ℕ := (Finset.Icc 1 M₀).filter (fun q ↦ bpMultG q ≠ 0)
  have hfilt : ∑ q ∈ Finset.Icc 1 M₀, |bpMultG q| ^ 3 * (q : ℝ) ^ 3 =
      ∑ q ∈ S, |bpMultG q| ^ 3 * (q : ℝ) ^ 3 := by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun q _ ↦ by by_cases h0 : bpMultG q = 0 <;> simp [h0]
  rw [hfilt]
  let φ : ℕ → ℕ × ℕ := fun q ↦ (cubeFreePart₁ q, cubeFreePart₂ q)
  have hφ_inj : Set.InjOn φ S := fun a ha b hb hab ↦ by
    have ha_eq := (eq_cubeFree_of_bpMultG_ne_zero (Finset.mem_filter.mp ha).2).1
    have hb_eq := (eq_cubeFree_of_bpMultG_ne_zero (Finset.mem_filter.mp hb).2).1
    have h1 : cubeFreePart₁ a = cubeFreePart₁ b := congrArg Prod.fst hab
    have h2 : cubeFreePart₂ a = cubeFreePart₂ b := congrArg Prod.snd hab
    rw [ha_eq, hb_eq, h1, h2]
  have hS_prop : ∀ q ∈ S, φ q ∈ Finset.Icc 1 M₀ ×ˢ Finset.Icc 1 M₂ ∧
      |bpMultG q| ^ 3 * (q : ℝ) ^ 3 ≤ (Real.pi ^ 2 / 6) ^ 3 * ((1 : ℝ) / ((φ q).1 : ℝ) ^ 2) :=
    fun q hqS ↦ by
      obtain ⟨hqI, hqnz⟩ := Finset.mem_filter.mp hqS; have hqM₀ := (Finset.mem_Icc.mp hqI).2
      obtain ⟨hq_eq, hbd⟩ := eq_cubeFree_of_bpMultG_ne_zero hqnz
      have hq₁_pos := cubeFreePart₁_pos q; have hq₂_pos := cubeFreePart₂_pos q
      have hq₁_le : cubeFreePart₁ q ≤ M₀ := by
        have h1 := Nat.le_mul_of_pos_right (cubeFreePart₁ q) (pow_pos hq₂_pos 2)
        rw [← hq_eq] at h1; exact h1.trans hqM₀
      have hq₂_le : cubeFreePart₂ q ≤ M₂ := by
        have h1 := Nat.le_mul_of_pos_left (cubeFreePart₂ q ^ 2) hq₁_pos; rw [← hq_eq] at h1
        have hsq_le : (cubeFreePart₂ q : ℝ) ^ 2 ≤ Real.sqrt N :=
          (by exact_mod_cast h1.trans hqM₀ : (cubeFreePart₂ q : ℝ) ^ 2 ≤ M₀).trans
            (Nat.floor_le (Real.sqrt_nonneg _))
        have hrpow_sq : ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt N := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (Nat.cast_nonneg N),
            show (1 / 4 : ℝ) * ((2 : ℕ) : ℝ) = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
        exact Nat.le_floor ((abs_le_of_sq_le_sq' (hsq_le.trans_eq hrpow_sq.symm) (by positivity)).2)
      have hq₁R : (1 : ℝ) ≤ cubeFreePart₁ q := by exact_mod_cast hq₁_pos
      have hq₁_ne := Nat.cast_ne_zero (R := ℝ).mpr (Nat.ne_of_gt hq₁_pos)
      have hq₂_ne := Nat.cast_ne_zero (R := ℝ).mpr (Nat.ne_of_gt hq₂_pos)
      have hqR : (q : ℝ) = (cubeFreePart₁ q : ℝ) * (cubeFreePart₂ q : ℝ) ^ 2 := mod_cast hq_eq
      refine ⟨Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hq₁_pos, hq₁_le⟩,
        Finset.mem_Icc.mpr ⟨hq₂_pos, hq₂_le⟩⟩, ?_⟩
      calc |bpMultG q| ^ 3 * (q : ℝ) ^ 3
          ≤ ((Real.pi ^ 2 / 6) / ((cubeFreePart₁ q : ℝ) * cubeFreePart₂ q) ^ 2) ^ 3 *
              ((cubeFreePart₁ q : ℝ) * (cubeFreePart₂ q : ℝ) ^ 2) ^ 3 := by
            rw [← hqR]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hbd 3) (by positivity)
        _ = (Real.pi ^ 2 / 6) ^ 3 * ((1 : ℝ) / (cubeFreePart₁ q : ℝ) ^ 3) := by
            field_simp [hq₁_ne, hq₂_ne]
        _ ≤ (Real.pi ^ 2 / 6) ^ 3 * ((1 : ℝ) / (cubeFreePart₁ q : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
              (by nlinarith [sq_nonneg (cubeFreePart₁ q : ℝ)])) (by positivity)
  calc ∑ q ∈ S, |bpMultG q| ^ 3 * (q : ℝ) ^ 3
      ≤ ∑ p ∈ Finset.Icc 1 M₀ ×ˢ Finset.Icc 1 M₂,
          (Real.pi ^ 2 / 6) ^ 3 * ((1 : ℝ) / (p.1 : ℝ) ^ 2) :=
        sum_le_of_injOn φ hφ_inj (fun _ _ ↦ by positivity) hS_prop
    _ = (Real.pi ^ 2 / 6) ^ 3 * (M₂ : ℝ) * (∑ q₁ ∈ Finset.Icc 1 M₀, (1 : ℝ) / (q₁ : ℝ) ^ 2) := by
        rw [Finset.sum_product]; dsimp only
        simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        simp_rw [← mul_assoc]; rw [← Finset.mul_sum]; ring
    _ ≤ 2 * (Real.pi ^ 2 / 6) ^ 3 * (N : ℝ) ^ (1 / 4 : ℝ) :=
        (mul_le_mul (mul_le_mul_of_nonneg_left (Nat.floor_le (by positivity)) (by positivity))
          (sum_Icc_inv_sq_le_two M₀) (Finset.sum_nonneg fun _ _ ↦ by positivity)
          (by positivity)).trans_eq (by ring)

private lemma dvd_gcd_mul_gcd_sq {d q₁ q₂ : ℕ} (hd : d ∣ q₁ * q₂ ^ 2) :
    d ∣ Nat.gcd d q₁ * Nat.gcd d q₂ ^ 2 := by
  have step : ∀ {x y : ℕ}, d ∣ x * y → d ∣ Nat.gcd d x * y := fun {x y} hxy ↦ by
    have h1 := Nat.dvd_gcd (dvd_mul_right d y) hxy; rwa [Nat.gcd_mul_right] at h1
  have h1 : d ∣ q₂ * (q₂ * Nat.gcd d q₁) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      step (show d ∣ q₁ * (q₂ * q₂) by simpa [sq] using hd)
  have h2 : d ∣ q₂ * (Nat.gcd d q₁ * Nat.gcd d q₂) := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using step h1
  simpa [sq, mul_comm, mul_left_comm, mul_assoc] using step h2

private lemma abs_intRamanujanSum_le_sum_divisors {N : ℕ} (hN : 1 ≤ N) (q : ℕ) :
    |(ZMod.intRamanujanSum q (-N) : ℝ)| ≤ ∑ d ∈ N.divisors, if d ∣ q then (d : ℝ) else 0 := by
  have hN0 := Nat.ne_of_gt hN
  rw [ZMod.intRamanujanSum_neg_right, ZMod.intRamanujanSum_def, Int.gcd_natCast_natCast N q]
  have hdiv_eq : (Nat.gcd N q).divisors = N.divisors.filter (· ∣ q) := by
    ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, ne_eq,
      Nat.gcd_eq_zero_iff, hN0, false_and, not_false_eq_true, and_true]
  rw [hdiv_eq, Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun d _ ↦ ?_).trans_eq
    (Finset.sum_filter _ _)
  push_cast; rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg d)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg d)
    (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one)

private lemma tsum_tail_bpMultG_cube_dvd_le {N d : ℕ} (hN : 1 ≤ N) (hd : d ∈ N.divisors) :
    Summable (fun q : ℕ ↦ if ⌊Real.sqrt N⌋₊ < q ∧ d ∣ q then |bpMultG q| ^ 3 * (d : ℝ) else 0) ∧
      (∑' q : ℕ, if ⌊Real.sqrt N⌋₊ < q ∧ d ∣ q then |bpMultG q| ^ 3 * (d : ℝ) else 0) ≤
        4 * (Real.pi ^ 2 / 6) ^ 3 * (N.divisors.card : ℝ) ^ 2 / (N : ℝ) := by
  set M₀ : ℕ := ⌊Real.sqrt N⌋₊; have hN0 := Nat.ne_of_gt hN
  have hN_pos := Nat.cast_pos (α := ℝ).mpr hN; have hd_dvd_N := (Nat.mem_divisors.mp hd).1
  let g : ℕ → ℝ := fun q ↦ if M₀ < q ∧ d ∣ q then |bpMultG q| ^ 3 * (d : ℝ) else 0
  have hg_sum : Summable g := by
    refine Summable.of_nonneg_of_le (fun q ↦ by dsimp [g]; split_ifs <;> positivity) (fun q ↦ ?_)
      (summable_inv_nat_sq.mul_left ((Real.pi ^ 2 / 6) ^ 3 * (d : ℝ)))
    dsimp [g]; split_ifs with hq
    · have hq1 : 1 ≤ q := by omega
      have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq1
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (abs_bpMultG_le hq1) 3)
        (Nat.cast_nonneg d)).trans <| (by ring :
          ((Real.pi ^ 2 / 6) / (q : ℝ)) ^ 3 * (d : ℝ) =
            ((Real.pi ^ 2 / 6) ^ 3 * (d : ℝ)) * ((1 : ℝ) / (q : ℝ) ^ 3)).trans_le
        (mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
          (by nlinarith [sq_nonneg (q : ℝ)])) (by positivity))
    · positivity
  refine ⟨hg_sum, hg_sum.tsum_le_of_sum_range_le fun K ↦ ?_⟩
  let S : Finset ℕ := (Finset.range K).filter (fun q ↦ (M₀ < q ∧ d ∣ q) ∧ bpMultG q ≠ 0)
  have hS_eq : ∑ q ∈ Finset.range K, g q = ∑ q ∈ S, |bpMultG q| ^ 3 * (d : ℝ) := by
    dsimp [g, S]; rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases h1 : M₀ < q ∧ d ∣ q
    · by_cases h2 : bpMultG q = 0 <;> simp [h1, h2]
    · simp [h1]
  rw [hS_eq]
  let Φ : ℕ → (ℕ × ℕ) × (ℕ × ℕ) := fun q ↦
    let q₁ := cubeFreePart₁ q; let q₂ := cubeFreePart₂ q
    ((Nat.gcd d q₁, Nat.gcd d q₂), (q₁ / Nat.gcd d q₁, q₂ / Nat.gcd d q₂))
  have hΦ_inj : Set.InjOn Φ S := fun a ha b hb hab ↦ by
    have ha_eq := (eq_cubeFree_of_bpMultG_ne_zero (Finset.mem_filter.mp ha).2.2).1
    have hb_eq := (eq_cubeFree_of_bpMultG_ne_zero (Finset.mem_filter.mp hb).2.2).1
    have hd1 : Nat.gcd d (cubeFreePart₁ a) = Nat.gcd d (cubeFreePart₁ b) := congrArg (·.1.1) hab
    have hd2 : Nat.gcd d (cubeFreePart₂ a) = Nat.gcd d (cubeFreePart₂ b) := congrArg (·.1.2) hab
    have hm1 : cubeFreePart₁ a / Nat.gcd d (cubeFreePart₁ a) =
        cubeFreePart₁ b / Nat.gcd d (cubeFreePart₁ b) := congrArg (·.2.1) hab
    have hm2 : cubeFreePart₂ a / Nat.gcd d (cubeFreePart₂ a) =
        cubeFreePart₂ b / Nat.gcd d (cubeFreePart₂ b) := congrArg (·.2.2) hab
    have hq1 : cubeFreePart₁ a = cubeFreePart₁ b := by
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right d (cubeFreePart₁ a)), hm1, hd1,
        Nat.mul_div_cancel' (Nat.gcd_dvd_right d (cubeFreePart₁ b))]
    have hq2 : cubeFreePart₂ a = cubeFreePart₂ b := by
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right d (cubeFreePart₂ a)), hm2, hd2,
        Nat.mul_div_cancel' (Nat.gcd_dvd_right d (cubeFreePart₂ b))]
    rw [ha_eq, hb_eq, hq1, hq2]
  have hS_prop : ∀ q ∈ S, Φ q ∈ (N.divisors ×ˢ N.divisors) ×ˢ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K) ∧
      |bpMultG q| ^ 3 * (d : ℝ) ≤ ((Real.pi ^ 2 / 6) ^ 3 / (N : ℝ)) *
        (((1 : ℝ) / ((Φ q).2.1 : ℝ) ^ 2) * ((1 : ℝ) / ((Φ q).2.2 : ℝ) ^ 2)) := fun q hqS ↦ by
    obtain ⟨hqK, ⟨hqM, hdq⟩, hqnz⟩ := Finset.mem_filter.mp hqS
    obtain ⟨hq_eq, hbd⟩ := eq_cubeFree_of_bpMultG_ne_zero hqnz
    set q₁ := cubeFreePart₁ q; set q₂ := cubeFreePart₂ q
    set d₁ := Nat.gcd d q₁; set d₂ := Nat.gcd d q₂; set m₁ := q₁ / d₁; set m₂ := q₂ / d₂
    have hq₁_pos := cubeFreePart₁_pos q; have hq₂_pos := cubeFreePart₂_pos q
    have hd_pos := Nat.pos_of_mem_divisors hd; have hd₁_pos := Nat.gcd_pos_of_pos_left q₁ hd_pos
    have hd₂_pos := Nat.gcd_pos_of_pos_left q₂ hd_pos; have hq_le_K := (Finset.mem_range.mp hqK).le
    have hd₁_mem := Nat.mem_divisors.mpr ⟨(Nat.gcd_dvd_left d q₁).trans hd_dvd_N, hN0⟩
    have hd₂_mem := Nat.mem_divisors.mpr ⟨(Nat.gcd_dvd_left d q₂).trans hd_dvd_N, hN0⟩
    have hq₁_fac : d₁ * m₁ = q₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d q₁)
    have hq₂_fac : d₂ * m₂ = q₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d q₂)
    have hm₁_pos : 0 < m₁ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hq₁_fac; omega
    have hm₂_pos : 0 < m₂ := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hq₂_fac; omega
    have hq₁_le_K : q₁ ≤ K := by
      have h1 := Nat.le_mul_of_pos_right q₁ (pow_pos hq₂_pos 2)
      rw [← hq_eq] at h1; exact h1.trans hq_le_K
    have hq₂_le_K : q₂ ≤ K := by
      have h1 := Nat.le_mul_of_pos_left (q₂ ^ 2) hq₁_pos
      rw [← hq_eq] at h1; exact ((by nlinarith : q₂ ≤ q₂ ^ 2).trans h1).trans hq_le_K
    have hmem : Φ q ∈ (N.divisors ×ˢ N.divisors) ×ˢ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K) :=
      Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hd₁_mem, hd₂_mem⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hm₁_pos, (Nat.div_le_self _ _).trans hq₁_le_K⟩,
          Finset.mem_Icc.mpr ⟨hm₂_pos, (Nat.div_le_self _ _).trans hq₂_le_K⟩⟩⟩
    have hsqrt_lt : Real.sqrt N < (q : ℝ) :=
      (Nat.lt_floor_add_one (Real.sqrt N)).trans_le (by exact_mod_cast (by omega : M₀ + 1 ≤ q))
    have h1_le_q2N : 1 ≤ (q : ℝ) ^ 2 / (N : ℝ) := (one_le_div hN_pos).mpr <| by
      have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg N) hsqrt_lt.le 2
      rwa [Real.sq_sqrt hN_pos.le] at hsq
    have hd_le : (d : ℝ) ≤ (d₁ : ℝ) * (d₂ : ℝ) ^ 2 := by
      exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hd₁_pos (pow_pos hd₂_pos 2))
        (dvd_gcd_mul_gcd_sq (hq_eq ▸ hdq))
    have hqR : (q : ℝ) = ((d₁ : ℝ) * m₁) * ((d₂ : ℝ) * m₂) ^ 2 := by
      have := hq_eq; rw [← hq₁_fac, ← hq₂_fac] at this; exact_mod_cast this
    have hq12R : (q₁ : ℝ) * (q₂ : ℝ) = ((d₁ : ℝ) * m₁) * ((d₂ : ℝ) * m₂) := by
      rw [← hq₁_fac, ← hq₂_fac]; push_cast; rfl
    have hd₁R : (1 : ℝ) ≤ d₁ := by exact_mod_cast hd₁_pos
    have hm₁R : (1 : ℝ) ≤ m₁ := by exact_mod_cast hm₁_pos
    have hd₁_ne : (d₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₁_pos.ne'
    have hm₁_ne : (m₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm₁_pos.ne'
    have hd₂_ne : (d₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd₂_pos.ne'
    have hm₂_ne : (m₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm₂_pos.ne'
    refine ⟨hmem, ?_⟩
    calc |bpMultG q| ^ 3 * (d : ℝ)
        ≤ |bpMultG q| ^ 3 * ((q : ℝ) ^ 2 / (N : ℝ)) * (d : ℝ) :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) h1_le_q2N)
            (Nat.cast_nonneg d)
      _ ≤ ((Real.pi ^ 2 / 6) / ((q₁ : ℝ) * q₂) ^ 2) ^ 3 *
            ((q : ℝ) ^ 2 / (N : ℝ)) * ((d₁ : ℝ) * (d₂ : ℝ) ^ 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hbd 3)
            (by positivity)) hd_le (Nat.cast_nonneg d) (by positivity)
      _ = ((Real.pi ^ 2 / 6) ^ 3 / (N : ℝ)) *
            ((1 : ℝ) / ((d₁ : ℝ) ^ 3 * (m₁ : ℝ) ^ 4 * (m₂ : ℝ) ^ 2)) := by
          rw [hqR, hq12R]; field_simp [hN_pos.ne', hd₁_ne, hm₁_ne, hd₂_ne, hm₂_ne]
      _ ≤ ((Real.pi ^ 2 / 6) ^ 3 / (N : ℝ)) *
            (((1 : ℝ) / (m₁ : ℝ) ^ 2) * ((1 : ℝ) / (m₂ : ℝ) ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [one_div_mul_one_div]; refine one_div_le_one_div_of_le (by positivity) ?_
          have hge1 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hd₁R (n := 3))
            (one_le_pow₀ hm₁R (n := 2))
          exact (one_mul _).symm.trans_le
            ((mul_le_mul_of_nonneg_right hge1 (by positivity)).trans_eq (by ring))
  calc ∑ q ∈ S, |bpMultG q| ^ 3 * (d : ℝ)
      ≤ ∑ x ∈ (N.divisors ×ˢ N.divisors) ×ˢ (Finset.Icc 1 K ×ˢ Finset.Icc 1 K),
          ((Real.pi ^ 2 / 6) ^ 3 / (N : ℝ)) *
            (((1 : ℝ) / (x.2.1 : ℝ) ^ 2) * ((1 : ℝ) / (x.2.2 : ℝ) ^ 2)) :=
        sum_le_of_injOn Φ hΦ_inj (fun _ _ ↦ by positivity) hS_prop
    _ = ((Real.pi ^ 2 / 6) ^ 3 / (N : ℝ)) * (N.divisors.card : ℝ) ^ 2 *
          (∑ m₁ ∈ Finset.Icc 1 K, (1 : ℝ) / (m₁ : ℝ) ^ 2) *
          (∑ m₂ ∈ Finset.Icc 1 K, (1 : ℝ) / (m₂ : ℝ) ^ 2) := by
        rw [Finset.sum_product]; dsimp only
        rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Finset.sum_product]; dsimp only
        simp_rw [← mul_assoc]; simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, ← Finset.mul_sum]; push_cast; ring
    _ ≤ 4 * (Real.pi ^ 2 / 6) ^ 3 * (N.divisors.card : ℝ) ^ 2 / (N : ℝ) := by
        have h2 := sum_Icc_inv_sq_le_two K
        exact (mul_le_mul (mul_le_mul_of_nonneg_left h2 (by positivity)) h2
          (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)).trans_eq (by ring)

/-- Unconditional major-arc main-term asymptotic: there exists an absolute constant $C > 0$ such
that for every integer $N \ge 1$,
$$\left\|\int_0^1 \tilde S^*(\alpha; N)^3 e(-\alpha N)\,d\alpha
  - \frac{N^2}{2 e}\left(\frac{6}{\pi^2}\right)^3 \mathfrak{S}_3(N)\right\|
  \le C N^{5/4}.$$ -/
theorem exists_integral_majorArcApprox_cube_sub_singularSeriesThree_le :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 1 ≤ N →
      ‖(∫ α in (0 : ℝ)..1, majorArcApprox N α ^ 3 * CircleMethod.stdExp (-α * N)) -
          (((N : ℝ) ^ 2 / (2 * Real.exp 1) * (6 / Real.pi ^ 2) ^ 3 *
            singularSeriesThree N : ℝ) : ℂ)‖ ≤ C * (N : ℝ) ^ (5 / 4 : ℝ) := by
  obtain ⟨C_div, hC_div, hdiv⟩ :=
    TauCeti.exists_pos_card_divisors_le_rpow (ε := 1 / 12) (by norm_num)
  refine ⟨8 + 2 * C_div ^ 3, by positivity, fun {N} hN ↦ ?_⟩
  set M₀ : ℕ := ⌊Real.sqrt N⌋₊; have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let f : ℕ → ℝ := fun q ↦ bpMultG q ^ 3 * (ZMod.intRamanujanSum q (-N) : ℝ)
  let P_M : ℝ := ∑ q ∈ Finset.Icc 1 M₀, f q
  let K_N : ℝ := (N : ℝ) ^ 2 / (2 * Real.exp 1) * (6 / Real.pi ^ 2) ^ 3
  have hK_nn : 0 ≤ K_N := by dsimp [K_N]; positivity
  have hpi_cancel : (6 / Real.pi ^ 2) ^ 3 * (Real.pi ^ 2 / 6) ^ 3 = 1 := by
    rw [← mul_pow]; field_simp [Real.pi_ne_zero]
  let I_approx : ℂ := ∫ α in (0 : ℝ)..1, majorArcApprox N α ^ 3 * CircleMethod.stdExp (-α * N)
  have h1 : ‖I_approx - ((K_N * P_M : ℝ) : ℂ)‖ ≤ 8 * (N : ℝ) ^ (5 / 4 : ℝ) := by
    let I_full : ℂ := (((N : ℝ) ^ 2 / (2 * Real.exp 1) : ℝ) : ℂ)
    have hI_eq : ∫ β : ℝ, majorArcKernel N β = I_full :=
      integral_inv_sub_two_pi_mul_I_cube_mul_stdExp hN_pos
    have hcomp : ((K_N * P_M : ℝ) : ℂ) = ∑ r ∈ Rat.fareyHalfOpenFinset M₀,
        (((6 / Real.pi ^ 2) ^ 3 * bpMultG r.den ^ 3 : ℝ) : ℂ) *
          CircleMethod.stdExp (-(r : ℝ) * N) * I_full := by
      rw [← Finset.sum_mul, sum_fareyHalfOpen_den_stdExp M₀ N
        (fun q ↦ (((6 / Real.pi ^ 2) ^ 3 * bpMultG q ^ 3 : ℝ) : ℂ))]
      dsimp [K_N, P_M, f, I_full]; push_cast; rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    dsimp [I_approx]
    rw [integral_majorArcApprox_cube_eq_sum_fareyHalfOpen hN, hcomp, ← Finset.sum_sub_distrib]
    have hterm_bd : ∀ r ∈ Rat.fareyHalfOpenFinset M₀,
        ‖(((6 / Real.pi ^ 2) ^ 3 * bpMultG r.den ^ 3 : ℝ) : ℂ) *
              CircleMethod.stdExp (-(r : ℝ) * N) *
              (∫ β in (fareyShiftedLeft M₀ r)..(fareyShiftedRight M₀ r), majorArcKernel N β) -
            (((6 / Real.pi ^ 2) ^ 3 * bpMultG r.den ^ 3 : ℝ) : ℂ) *
              CircleMethod.stdExp (-(r : ℝ) * N) * I_full‖ ≤
          4 * (6 / Real.pi ^ 2) ^ 3 * (N : ℝ) * (|bpMultG r.den| ^ 3 * (r.den : ℝ) ^ 2) :=
      fun r hr ↦ by
        rw [← mul_sub, norm_mul, norm_mul, CircleMethod.norm_stdExp, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (6 / Real.pi ^ 2) ^ 3),
          abs_pow, norm_sub_rev, ← hI_eq]
        set δ : ℝ := 1 / (2 * (r.den : ℝ) * Real.sqrt N)
        have hq_pos := Nat.cast_pos (α := ℝ).mpr r.den_pos
        have hsqrt_pos := Real.sqrt_pos.mpr hN_pos; obtain ⟨hL, hR⟩ := fareyShifted_bounds hN hr
        have hL' : fareyShiftedLeft M₀ r ≤ -δ := by
          rw [show -δ = -1 / (2 * (r.den : ℝ) * Real.sqrt N) by dsimp [δ]; ring]; exact hL
        have htail := norm_integral_majorArcKernel_sub_intervalIntegral_le hN_pos
          (by dsimp [δ]; positivity : 0 < δ) hL' hR
        rw [show 1 / δ ^ 2 = 4 * (r.den : ℝ) ^ 2 * (N : ℝ) by
          dsimp [δ]; field_simp [hq_pos.ne', hsqrt_pos.ne']; rw [Real.sq_sqrt hN_pos.le]; ring]
          at htail
        exact (mul_le_mul_of_nonneg_left htail (show 0 ≤ (6 / Real.pi ^ 2) ^ 3 * |bpMultG r.den| ^ 3
          by positivity)).trans_eq (by ring)
    have hsum_err : ∑ r ∈ Rat.fareyHalfOpenFinset M₀,
          4 * (6 / Real.pi ^ 2) ^ 3 * (N : ℝ) * (|bpMultG r.den| ^ 3 * (r.den : ℝ) ^ 2) ≤
        4 * (6 / Real.pi ^ 2) ^ 3 * (N : ℝ) *
          ∑ q ∈ Finset.Icc 1 M₀, |bpMultG q| ^ 3 * (q : ℝ) ^ 3 := by
      refine (sum_fareyHalfOpen_den_le M₀
        (g := fun q ↦ 4 * (6 / Real.pi ^ 2) ^ 3 * (N : ℝ) * (|bpMultG q| ^ 3 * (q : ℝ) ^ 2))
        (fun _ ↦ by positivity)).trans_eq ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    exact ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm_bd)).trans <|
      (hsum_err.trans (mul_le_mul_of_nonneg_left (sum_bpMultG_cube_mul_cube_le hN)
        (by positivity))).trans_eq <| by
        rw [show 4 * (6 / Real.pi ^ 2) ^ 3 * (N : ℝ) *
            (2 * (Real.pi ^ 2 / 6) ^ 3 * (N : ℝ) ^ (1 / 4 : ℝ)) =
          8 * ((6 / Real.pi ^ 2) ^ 3 * (Real.pi ^ 2 / 6) ^ 3) * ((N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ))
          by ring, hpi_cancel, mul_one, mul_rpow_quarter hN_pos]
  have htail : |P_M - singularSeriesThree N| ≤
      4 * (Real.pi ^ 2 / 6) ^ 3 * (N.divisors.card : ℝ) ^ 3 / (N : ℝ) := by
    have hf_sum := summable_bpMultG_pow_three_mul_intRamanujanSum N
    have hpref : ∑ q ∈ Finset.range (M₀ + 1), f q = P_M := by
      rw [show Finset.range (M₀ + 1) = insert 0 (Finset.Icc 1 M₀) by ext q; simp; omega,
        Finset.sum_insert (by simp), show f 0 = 0 by simp [f], zero_add]
    have hdiff : |P_M - singularSeriesThree N| = |∑' k : ℕ, f (k + (M₀ + 1))| := by
      rw [← (hasSum_bpMultG_pow_three_mul_intRamanujanSum N).tsum_eq,
        ← hf_sum.sum_add_tsum_nat_add (M₀ + 1), hpref,
        show P_M - (P_M + ∑' k : ℕ, f (k + (M₀ + 1))) = -(∑' k : ℕ, f (k + (M₀ + 1))) by ring,
        abs_neg]
    have hf_shift := (summable_nat_add_iff (M₀ + 1)).mpr hf_sum
    let G : ℕ → ℕ → ℝ := fun d q ↦ if M₀ < q ∧ d ∣ q then |bpMultG q| ^ 3 * (d : ℝ) else 0
    have hG_sum (d : ℕ) (hd : d ∈ N.divisors) := (tsum_tail_bpMultG_cube_dvd_le hN hd).1
    have hG_shift (d : ℕ) (hd : d ∈ N.divisors) :=
      (summable_nat_add_iff (M₀ + 1)).mpr (hG_sum d hd)
    have hpt : ∀ k : ℕ, ‖f (k + (M₀ + 1))‖ ≤ ∑ d ∈ N.divisors, G d (k + (M₀ + 1)) := fun k ↦ by
      set q := k + (M₀ + 1); have hMq : M₀ < q := by omega
      rw [Real.norm_eq_abs, show |f q| = |bpMultG q| ^ 3 * |(ZMod.intRamanujanSum q (-N) : ℝ)| by
        dsimp [f]; rw [abs_mul, abs_pow]]
      refine (mul_le_mul_of_nonneg_left (abs_intRamanujanSum_le_sum_divisors hN q)
        (by positivity)).trans_eq ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ ↦ by dsimp [G]; by_cases hdq : d ∣ q <;> simp [hMq, hdq]
    have hshift_le_tsum : ∀ d ∈ N.divisors, (∑' k : ℕ, G d (k + (M₀ + 1))) ≤
        4 * (Real.pi ^ 2 / 6) ^ 3 * (N.divisors.card : ℝ) ^ 2 / (N : ℝ) := fun d hd ↦ by
      have heq := ((hG_sum d hd).sum_add_tsum_nat_add (M₀ + 1)).symm
      have hnn : 0 ≤ ∑ q ∈ Finset.range (M₀ + 1), G d q :=
        Finset.sum_nonneg fun q _ ↦ by dsimp [G]; split_ifs <;> positivity
      exact (by linarith : ∑' k, G d (k + (M₀ + 1)) ≤ ∑' q, G d q).trans
        (tsum_tail_bpMultG_cube_dvd_le hN hd).2
    rw [hdiff]
    exact (norm_tsum_le_tsum_norm hf_shift.norm).trans <|
      (hf_shift.norm.tsum_le_tsum hpt (summable_sum hG_shift)).trans <|
      (Summable.tsum_finsetSum hG_shift).trans_le <|
      (Finset.sum_le_sum hshift_le_tsum).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]; ring)
  have hexp_ge1 : (1 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hdiv_cube : (N.divisors.card : ℝ) ^ 3 ≤ C_div ^ 3 * (N : ℝ) ^ (1 / 4 : ℝ) :=
    (pow_le_pow_left₀ (Nat.cast_nonneg _) (hdiv N) 3).trans_eq <| (mul_pow _ _ 3).trans <| by
      congr 1; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hN_pos.le]; norm_num
  have h2 : ‖((K_N * P_M : ℝ) : ℂ) - ((K_N * singularSeriesThree N : ℝ) : ℂ)‖ ≤
      2 * C_div ^ 3 * (N : ℝ) ^ (5 / 4 : ℝ) := by
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul,
      abs_of_nonneg hK_nn]
    calc K_N * |P_M - singularSeriesThree N|
        ≤ K_N * (4 * (Real.pi ^ 2 / 6) ^ 3 * (N.divisors.card : ℝ) ^ 3 / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left htail hK_nn
      _ = (2 / Real.exp 1) * ((6 / Real.pi ^ 2) ^ 3 * (Real.pi ^ 2 / 6) ^ 3) *
            (N : ℝ) * (N.divisors.card : ℝ) ^ 3 := by
          dsimp [K_N]; field_simp [hN_pos.ne', (Real.exp_pos 1).ne']; ring
      _ = (2 / Real.exp 1) * (N : ℝ) * (N.divisors.card : ℝ) ^ 3 := by rw [hpi_cancel, mul_one]
      _ ≤ 2 * (N : ℝ) * (C_div ^ 3 * (N : ℝ) ^ (1 / 4 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (div_le_self zero_le_two hexp_ge1) hN_pos.le)
            hdiv_cube (by positivity) (by positivity)
      _ = 2 * C_div ^ 3 * (N : ℝ) ^ (5 / 4 : ℝ) := by
          rw [show 2 * (N : ℝ) * (C_div ^ 3 * (N : ℝ) ^ (1 / 4 : ℝ)) =
            2 * C_div ^ 3 * ((N : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ)) by ring, mul_rpow_quarter hN_pos]
  rw [show I_approx - ((K_N * singularSeriesThree N : ℝ) : ℂ) =
    (I_approx - ((K_N * P_M : ℝ) : ℂ)) +
      (((K_N * P_M : ℝ) : ℂ) - ((K_N * singularSeriesThree N : ℝ) : ℂ)) by ring]
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

end MajorArcMainTerm

end Papers.arxiv_2609_03961
