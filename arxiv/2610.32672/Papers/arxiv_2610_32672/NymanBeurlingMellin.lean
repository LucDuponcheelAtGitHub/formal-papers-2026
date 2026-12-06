module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: SeungJu Lee, "The Hardy-Littlewood
   asymptotic for prime pairs of fixed even difference from a uniform zeta-ratios conjecture",
   arXiv:2610.32672, https://arxiv.org/abs/2610.32672. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32672.NymanBeurling

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Mellin Transform of the Nyman--Beurling Residual (`(8.3)`)

This module formalizes equation `(8.3)` (`\eqref{eq:residual-mellin}`) in Section 8
(`\label{sec:NB}`) of SeungJu Lee, *The Hardy--Littlewood asymptotic for prime pairs of fixed even
difference from a uniform zeta-ratios conjecture* (`arXiv:2610.32672`):

For every integer `N ≥ 2` and every `s ∈ ℂ` in the critical strip `0 < Re s < 1`, the Mellin
transform of the Bettin--Conrey--Farmer Nyman--Beurling residual `r_N(t)` converges absolutely on
`(0, ∞)` and satisfies
`∫_0^∞ r_N(t) t^{s - 1} dt = (1 - ζ(s) V_N(s)) / s`.

## Main declarations

- `Papers.«arxiv-2610.32672».integral_Ioi_fract_mul_cpow`: evaluation
  `∫_0^∞ {v} v^{-s - 1} dv = -ζ(s) / s` for `0 < Re s < 1`.
- `Papers.«arxiv-2610.32672».nymanBeurlingResidual_mellin`: Mellin transform identity `(8.3)` for
  `nymanBeurlingResidual N`.

## Source correspondence

- `prime_pairs_fixed_even_difference.tex`, Section 8
  (`\label{sec:NB}`, `\eqref{eq:residual-def}`, `\eqref{eq:residual-mellin}`).

## Formalization notes

None.
-/

@[expose] public section

open Complex Real Filter Set MeasureTheory Topology
open scoped BigOperators Interval

namespace Papers.arxiv_2610_32672

private lemma integral_Ioc_fract_mul_cpow {s : ℂ} (hs_hi : s.re < 1) :
    IntegrableOn (fun v : ℝ ↦ ((Int.fract v : ℝ) : ℂ) * (v : ℂ) ^ (-s - 1)) (Set.Ioc 0 1) ∧
      ∫ v in Set.Ioc (0 : ℝ) 1, ((Int.fract v : ℝ) : ℂ) * (v : ℂ) ^ (-s - 1) = 1 / (1 - s) := by
  have hre : -1 < (-s).re := by simp; linarith
  have hint_cpow : IntervalIntegrable (fun v : ℝ ↦ (v : ℂ) ^ (-s)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_cpow' hre
  have hIoc_cpow : IntegrableOn (fun v : ℝ ↦ (v : ℂ) ^ (-s)) (Set.Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint_cpow
  have hIoo_cpow : IntegrableOn (fun v : ℝ ↦ (v : ℂ) ^ (-s)) (Set.Ioo 0 1) :=
    Iff.mp integrableOn_Ioc_iff_integrableOn_Ioo hIoc_cpow
  have heq :
      Set.EqOn (fun v : ℝ ↦ ((Int.fract v : ℝ) : ℂ) * (v : ℂ) ^ (-s - 1))
        (fun v : ℝ ↦ (v : ℂ) ^ (-s)) (Set.Ioo 0 1) := by
    intro v hv
    dsimp only
    have hv0 : 0 < v := hv.1
    rw [Int.fract_eq_self.mpr ⟨hv0.le, hv.2⟩]
    have hvc : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv0.ne'
    conv_lhs => arg 1; rw [← Complex.cpow_one (v : ℂ)]
    rw [← Complex.cpow_add _ _ hvc]
    congr 1
    ring
  have hIoo_fract :
      IntegrableOn (fun v : ℝ ↦ ((Int.fract v : ℝ) : ℂ) * (v : ℂ) ^ (-s - 1)) (Set.Ioo 0 1) :=
    hIoo_cpow.congr_fun heq.symm measurableSet_Ioo
  have hIoc_fract :
      IntegrableOn (fun v : ℝ ↦ ((Int.fract v : ℝ) : ℂ) * (v : ℂ) ^ (-s - 1)) (Set.Ioc 0 1) :=
    Iff.mpr integrableOn_Ioc_iff_integrableOn_Ioo hIoo_fract
  refine ⟨hIoc_fract, ?_⟩
  rw [integral_Ioc_eq_integral_Ioo, setIntegral_congr_fun measurableSet_Ioo heq,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    integral_cpow (Or.inl hre)]
  have hns1 : -s + 1 ≠ 0 := by
    intro h0
    have hre0 := congrArg Complex.re h0
    simp at hre0
    linarith
  rw [Complex.ofReal_one, Complex.ofReal_zero, Complex.one_cpow, Complex.zero_cpow hns1, sub_zero]
  congr 1
  ring

private lemma integral_Ioi_one_fract_mul_cpow {s : ℂ} (hs_lo : 0 < s.re) (hs_hi : s.re < 1) :
    IntegrableOn (fun v : ℝ ↦ ((Int.fract v : ℝ) : ℂ) * (v : ℂ) ^ (-s - 1)) (Set.Ioi 1) ∧
      ∫ v in Set.Ioi (1 : ℝ), ((Int.fract v : ℝ) : ℂ) * (v : ℂ) ^ (-s - 1) =
        1 / (s - 1) - riemannZeta s / s := by
  have hmaj : IntegrableOn (fun v : ℝ ↦ v ^ (-(s.re + 1))) (Set.Ioi (1 : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) zero_lt_one
  have haesm :
      AEStronglyMeasurable (fun v : ℝ ↦ ((Int.fract v : ℝ) : ℂ) * (v : ℂ) ^ (-s - 1))
        (volume.restrict (Set.Ioi 1)) :=
    ((Complex.continuous_ofReal.measurable.comp measurable_fract).mul
      (Complex.measurable_ofReal.pow_const _)).aestronglyMeasurable
  have hint :
      IntegrableOn (fun v : ℝ ↦ ((Int.fract v : ℝ) : ℂ) * (v : ℂ) ^ (-s - 1)) (Set.Ioi 1) := by
    refine hmaj.mono' haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    have hv0 : 0 < v := zero_lt_one.trans hv
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Int.fract_nonneg v),
      Complex.norm_cpow_eq_rpow_re_of_pos hv0]
    simp only [sub_re, neg_re, one_re]
    rw [show -s.re - 1 = -(s.re + 1) by ring]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hv0.le _) (Int.fract_lt_one v).le
  refine ⟨hint, ?_⟩
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_lo
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs_hi
  have hzeta := Complex.riemannZeta_eq_sub_integral_fract hs_lo hs1
  have hexp :
      (fun v : ℝ ↦ ((Int.fract v : ℝ) : ℂ) * (v : ℂ) ^ (-s - 1)) =
        fun t : ℝ ↦ ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
    ext v
    rw [show -s - 1 = -(s + 1) by ring]
  rw [hexp]
  have hmul :
      s * ∫ t : ℝ in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1)) =
        s / (s - 1) - riemannZeta s := by
    linear_combination hzeta
  calc
    ∫ t : ℝ in Set.Ioi (1 : ℝ), ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))
        = (s * ∫ t : ℝ in Set.Ioi (1 : ℝ),
            ((Int.fract t : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) / s :=
          (mul_div_cancel_left₀ _ hs0).symm
    _ = (s / (s - 1) - riemannZeta s) / s := by rw [hmul]
    _ = 1 / (s - 1) - riemannZeta s / s := by
          have hsub1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
          field_simp [hs0, hsub1]

/-- For `0 < Re s < 1`, the fractional-part Mellin integral `∫_0^∞ {v} v^{-s - 1} dv` converges
absolutely on `(0, ∞)` and equals `-ζ(s) / s`. -/
theorem integral_Ioi_fract_mul_cpow {s : ℂ} (hs_lo : 0 < s.re) (hs_hi : s.re < 1) :
    IntegrableOn (fun v : ℝ ↦ ((Int.fract v : ℝ) : ℂ) * (v : ℂ) ^ (-s - 1)) (Set.Ioi 0) ∧
      ∫ v in Set.Ioi (0 : ℝ), ((Int.fract v : ℝ) : ℂ) * (v : ℂ) ^ (-s - 1) =
        -riemannZeta s / s := by
  obtain ⟨hIoc_int, hIoc_val⟩ := integral_Ioc_fract_mul_cpow hs_hi
  obtain ⟨hIoi_int, hIoi_val⟩ := integral_Ioi_one_fract_mul_cpow hs_lo hs_hi
  refine ⟨?_, ?_⟩
  · rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact hIoc_int.union hIoi_int
  · rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi hIoc_int hIoi_int,
      hIoc_val, hIoi_val]
    have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_lo
    have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs_hi
    have h1ms : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    have hsm1 : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
    field_simp [hs0, h1ms, hsm1]
    ring

private lemma integral_Ioi_indicator_Ioc_mul_cpow {s : ℂ} (hs_lo : 0 < s.re) :
    IntegrableOn
        (fun t : ℝ ↦ Set.indicator (Set.Ioc 0 1) (fun _ ↦ (1 : ℂ)) t * (t : ℂ) ^ (s - 1))
        (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ),
          Set.indicator (Set.Ioc 0 1) (fun _ ↦ (1 : ℂ)) t * (t : ℂ) ^ (s - 1) = 1 / s := by
  have hre : -1 < (s - 1).re := by simp; linarith
  have hIoc_cpow : IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (s - 1)) (Set.Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_cpow' hre)
  have heq :
      (fun t : ℝ ↦ Set.indicator (Set.Ioc 0 1) (fun _ ↦ (1 : ℂ)) t * (t : ℂ) ^ (s - 1)) =
        Set.indicator (Set.Ioc 0 1) (fun t : ℝ ↦ (t : ℂ) ^ (s - 1)) := by
    ext t
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1 <;> simp [ht]
  have hint_full :
      Integrable (Set.indicator (Set.Ioc 0 1) (fun t : ℝ ↦ (t : ℂ) ^ (s - 1))) volume :=
    hIoc_cpow.integrable_indicator measurableSet_Ioc
  refine ⟨by rw [heq]; exact hint_full.integrableOn, ?_⟩
  rw [heq, setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_cpow (Or.inl hre)]
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_lo
  rw [sub_add_cancel, Complex.ofReal_one, Complex.ofReal_zero, Complex.one_cpow,
    Complex.zero_cpow hs0, sub_zero]

private lemma integral_Ioi_fract_div_mul_cpow {d : ℕ} (hd : 1 ≤ d) {s : ℂ}
    (hs_lo : 0 < s.re) (hs_hi : s.re < 1) :
    IntegrableOn
        (fun t : ℝ ↦ ((Int.fract (1 / ((d : ℝ) * t)) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1))
        (Set.Ioi 0) ∧
      ∫ t in Set.Ioi (0 : ℝ),
          ((Int.fract (1 / ((d : ℝ) * t)) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) =
        (d : ℂ) ^ (-s) * (-riemannZeta s / s) := by
  let φ : ℝ → ℂ := fun v ↦ ((Int.fract v : ℝ) : ℂ)
  obtain ⟨hfrac_int, hfrac_val⟩ := integral_Ioi_fract_mul_cpow hs_lo hs_hi
  have hmc_neg : MellinConvergent φ (-s) := by
    rw [MellinConvergent]
    refine hfrac_int.congr_fun (fun v _ ↦ ?_) measurableSet_Ioi
    simp [φ, smul_eq_mul, mul_comm]
  have hmc_rpow : MellinConvergent (fun u ↦ φ (u ^ (-1 : ℝ))) s := by
    rw [MellinConvergent.comp_rpow (a := -1) (by norm_num)]
    have hdiv : s / ((-1 : ℝ) : ℂ) = -s := by simp [div_neg]
    rwa [hdiv]
  have hmc_inv : MellinConvergent (fun u ↦ φ u⁻¹) s := by
    rw [MellinConvergent] at hmc_rpow ⊢
    refine hmc_rpow.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
    dsimp only
    rw [Real.rpow_neg_one]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hmc_dil : MellinConvergent (fun t ↦ φ (((d : ℝ) * t)⁻¹)) s :=
    (MellinConvergent.comp_mul_left (f := fun u ↦ φ u⁻¹) (s := s) hd_pos).mpr hmc_inv
  have hint_dil :
      IntegrableOn
        (fun t : ℝ ↦ ((Int.fract (1 / ((d : ℝ) * t)) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1))
        (Set.Ioi 0) := by
    rw [MellinConvergent] at hmc_dil
    refine hmc_dil.congr_fun (fun t _ ↦ ?_) measurableSet_Ioi
    simp [φ, one_div, smul_eq_mul, mul_comm]
  refine ⟨hint_dil, ?_⟩
  have hmellin_eq :
      ∫ t in Set.Ioi (0 : ℝ),
          ((Int.fract (1 / ((d : ℝ) * t)) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1) =
        mellin (fun t ↦ φ (((d : ℝ) * t)⁻¹)) s := by
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    simp [φ, one_div, smul_eq_mul, mul_comm]
  have hmellin_neg :
      mellin φ (-s) =
        ∫ v in Set.Ioi (0 : ℝ), ((Int.fract v : ℝ) : ℂ) * (v : ℂ) ^ (-s - 1) := by
    rw [mellin]
    refine setIntegral_congr_fun measurableSet_Ioi fun v _ ↦ ?_
    simp [φ, smul_eq_mul, mul_comm]
  rw [hmellin_eq, mellin_comp_mul_left (fun u ↦ φ u⁻¹) s hd_pos, mellin_comp_inv φ s,
    hmellin_neg, hfrac_val, smul_eq_mul, Complex.ofReal_natCast]

/-- **Mellin transform of the Nyman--Beurling residual (`(8.3)`)**: for every `N : ℕ` (in particular
`N ≥ 2`) and every `s ∈ ℂ` with `0 < Re s < 1`, `r_N(t) t^{s - 1}` is integrable on `(0, ∞)` and
`∫_0^∞ r_N(t) t^{s - 1} dt = (1 - ζ(s) V_N(s)) / s`. -/
theorem nymanBeurlingResidual_mellin {N : ℕ} {s : ℂ}
    (hs_lo : 0 < s.re) (hs_hi : s.re < 1) :
    IntegrableOn (fun t : ℝ ↦ (nymanBeurlingResidual N t : ℂ) * (t : ℂ) ^ (s - 1))
        (Set.Ioi 0) ∧
      mellinTransform (fun t ↦ (nymanBeurlingResidual N t : ℂ)) s =
        (1 - riemannZeta s * bcfPoly N s) / s := by
  have hexpand : ∀ t : ℝ,
      (nymanBeurlingResidual N t : ℂ) * (t : ℂ) ^ (s - 1) =
        Set.indicator (Set.Ioc 0 1) (fun _ ↦ (1 : ℂ)) t * (t : ℂ) ^ (s - 1) +
          ∑ d ∈ Finset.Icc 1 N,
            (bcfCoeff N d : ℂ) *
              (((Int.fract (1 / ((d : ℝ) * t)) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)) := by
    intro t
    rw [nymanBeurlingResidual_def]
    push_cast
    have hind : ((Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℝ)) t : ℝ) : ℂ) =
        Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ ↦ (1 : ℂ)) t := by
      by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1 <;> simp [ht]
    rw [hind, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    ring
  obtain ⟨h0_int, h0_val⟩ := integral_Ioi_indicator_Ioc_mul_cpow hs_lo
  have hg_int :
      ∀ d ∈ Finset.Icc 1 N,
        IntegrableOn
          (fun t : ℝ ↦
            (bcfCoeff N d : ℂ) *
              (((Int.fract (1 / ((d : ℝ) * t)) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)))
          (Set.Ioi 0) := by
    intro d hd
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    exact ((integral_Ioi_fract_div_mul_cpow hd1 hs_lo hs_hi).1).const_mul (bcfCoeff N d : ℂ)
  have hsum_int :
      IntegrableOn
        (fun t : ℝ ↦
          ∑ d ∈ Finset.Icc 1 N,
            (bcfCoeff N d : ℂ) *
              (((Int.fract (1 / ((d : ℝ) * t)) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1)))
        (Set.Ioi 0) :=
    integrable_finsetSum (Finset.Icc 1 N) hg_int
  have hfull_int :
      IntegrableOn (fun t : ℝ ↦ (nymanBeurlingResidual N t : ℂ) * (t : ℂ) ^ (s - 1))
        (Set.Ioi 0) :=
    (h0_int.add hsum_int).congr_fun (fun t _ ↦ (hexpand t).symm) measurableSet_Ioi
  refine ⟨hfull_int, ?_⟩
  rw [mellinTransform_def, setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ hexpand t,
    integral_add h0_int hsum_int, integral_finsetSum (Finset.Icc 1 N) hg_int, h0_val]
  have hsum_val :
      (∑ d ∈ Finset.Icc 1 N,
          ∫ t in Set.Ioi (0 : ℝ),
            (bcfCoeff N d : ℂ) *
              (((Int.fract (1 / ((d : ℝ) * t)) : ℝ) : ℂ) * (t : ℂ) ^ (s - 1))) =
        bcfPoly N s * (-riemannZeta s / s) := by
    rw [bcfPoly_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
    have hgd := (integral_Ioi_fract_div_mul_cpow hd1 hs_lo hs_hi).2
    rw [MeasureTheory.integral_const_mul, hgd]
    ring
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hs_lo
  rw [hsum_val]
  field_simp [hs0]
  ring

end Papers.arxiv_2610_32672
