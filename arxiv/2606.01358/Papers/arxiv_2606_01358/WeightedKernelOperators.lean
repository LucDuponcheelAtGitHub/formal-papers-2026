module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierre Germain, Joonhyun La, Angeliki
   Menegaki, "A review on the kinetic theory of oscillator chains", arXiv:2606.01358 (v1),
   https://arxiv.org/abs/2606.01358. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01358.Prerequisites.Analysis.PDE.PhononBoltzmann
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Papers.arxiv_2606_01358.LinearizedOperator
public import Papers.arxiv_2606_01358.LinearizedOperatorL2

import PaperLib.Analysis.IntegralEquation.Compact
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2606_01358.CollisionalInvariants
import Papers.arxiv_2606_01358.CollisionFreqAsymptotics
import Papers.arxiv_2606_01358.DenominatorMinusBounds
import Papers.arxiv_2606_01358.KineticWaveProperties
import Papers.arxiv_2606_01358.NearestNeighborBranchCalculus
import Papers.arxiv_2606_01358.ResonantSets
import Papers.arxiv_2606_01358.WeightedCollisionBounds

/-!
# Weighted Linearized Operators $a^{-1/2} K_2 a^{-1/2}$ and Symmetric $K_1$ Representation

Formalizes negative-power integrability of $\omega_{\mathrm{FPUT}}$, the bounded self-adjoint
square-root multiplier $a^{1/2}$ on $L^2(\mathbb{T})$, Lemma 8.4 (compactness of
$a^{-1/2} K_2 a^{-1/2}$ via Hilbert–Schmidt kernel membership in $L^2(\mathbb{T}^2)$) together with
weighted $L^2 \to L^4$ and $L^4 \to L^\infty$ regularity bounds, the exact symmetric kernel
`fputK1SymKernel` and $2$-to-$1$ branch formula for $K_1$, and the counterexample for the
missing factor of $2$ in `\eqref{chardonneret}` (Section 8.3 of `arXiv:2606.01358v1`, lines
2744–2784), under standard Lean axioms.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2606_01358

private abbrev T := AddCircle (2 * Real.pi)
local notation "μB" => brillouinMeasure
local instance instFactTwoPiPosWko : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance instFactOneLeTwoWko : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### 1. Negative-Power Integrability of `fputDispersion` -/

section DispersionIntegrability

private lemma setLIntegral_Ioo_rpow_wko {a r : ℝ} (ha : 0 ≤ a) (hr : -1 < r) :
    ∫⁻ x in Ioo 0 a, ENNReal.ofReal (x ^ r) ∂volume = ENNReal.ofReal (a ^ (r + 1) / (r + 1)) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp [Real.zero_rpow (by linarith : r + 1 ≠ 0)]
  · have hi : IntegrableOn (fun x : ℝ ↦ x ^ r) (Ioc 0 a) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le ha_pos.le).1
        (intervalIntegral.intervalIntegrable_rpow' hr)
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi
      ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ Real.rpow_nonneg hx.1.le _),
      ← intervalIntegral.integral_of_le ha_pos.le, integral_rpow (Or.inl hr),
      Real.zero_rpow (by linarith), sub_zero]

/-- Sub-level integral bound for negative powers `fputDispersion ^ r` (`-1 < r ≤ 0`). -/
theorem lintegral_fputDispersion_rpow_le_set_le {r R : ℝ} (hr0 : r ≤ 0) (hr1 : -1 < r)
    (hR : 0 ≤ R) :
    ∫⁻ ξ in {ξ : AddCircle (2 * Real.pi) | fputDispersion ξ ≤ R},
        ENNReal.ofReal (fputDispersion ξ ^ r) ∂brillouinMeasure ≤
      ENNReal.ofReal (2 * Real.pi * (min Real.pi (Real.pi * R)) ^ (r + 1) / (r + 1)) := by
  set L := min Real.pi (Real.pi * R)
  have hL_nn : 0 ≤ L := le_min Real.pi_pos.le (mul_nonneg Real.pi_pos.le hR)
  have hSm : MeasurableSet {ξ : T | fputDispersion ξ ≤ R} :=
    measurableSet_le measurable_fputDispersion measurable_const
  rw [← lintegral_indicator hSm, lintegral_brillouinMeasure_eq_setLIntegral_Ioo _ 0, zero_add]
  have hsplit : Ioo 0 (2 * Real.pi) ⊆ Ioo 0 Real.pi ∪ ({Real.pi} ∪ Ioo Real.pi (2 * Real.pi)) :=
    fun x hx ↦ by
      rcases lt_trichotomy x Real.pi with h1 | rfl | h2
      exacts [Or.inl ⟨hx.1, h1⟩, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨h2, hx.2⟩)]
  have hhalf : ∫⁻ x in Ioo 0 Real.pi,
      ({ξ : T | fputDispersion ξ ≤ R}.indicator (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ ^ r))
        (x : T)) ∂volume ≤
      ENNReal.ofReal (Real.pi ^ (-r) * (L ^ (r + 1) / (r + 1))) := by
    calc _ ≤ ∫⁻ x in Ioc 0 L, ENNReal.ofReal (Real.pi ^ (-r)) * ENNReal.ofReal (x ^ r) ∂volume := by
          rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioc]
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ Ioo 0 Real.pi
          · rw [indicator_of_mem hx]
            by_cases hxS : (x : T) ∈ {ξ : T | fputDispersion ξ ≤ R}
            · have hx2pi : x ∈ Ioo 0 (2 * Real.pi) :=
                ⟨hx.1, hx.2.trans (by linarith [Real.pi_pos])⟩
              have hsin : Real.sin (x / 2) ≤ R := by
                rwa [mem_ofPred_eq, fputDispersion_coe_Ioo hx2pi] at hxS
              have hlin := Real.mul_le_sin (x := x / 2) (by linarith [hx.1]) (by linarith [hx.2])
              have hx_le : x ≤ L := le_min hx.2.le (by
                have h1 := mul_le_mul_of_nonneg_left (hlin.trans hsin) Real.pi_pos.le
                rwa [show Real.pi * (2 / Real.pi * (x / 2)) = x by
                  field_simp [Real.pi_pos.ne']] at h1)
              rw [indicator_of_mem hxS, indicator_of_mem (⟨hx.1, hx_le⟩ : x ∈ Ioc 0 L),
                fputDispersion_coe_Ioo hx2pi,
                ← ENNReal.ofReal_mul (Real.rpow_nonneg Real.pi_pos.le _)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hxb : x / Real.pi ≤ Real.sin (x / 2) := by
                rwa [show 2 / Real.pi * (x / 2) = x / Real.pi by
                  field_simp [Real.pi_pos.ne']] at hlin
              have hpow := Real.rpow_le_rpow_of_nonpos (div_pos hx.1 Real.pi_pos) hxb hr0
              calc Real.sin (x / 2) ^ r
                  ≤ (x / Real.pi) ^ r := hpow
                _ = x ^ r * (Real.pi ^ r)⁻¹ := by
                    rw [Real.div_rpow hx.1.le Real.pi_pos.le, div_eq_mul_inv]
                _ = Real.pi ^ (-r) * x ^ r := by
                    rw [← Real.rpow_neg Real.pi_pos.le, mul_comm]
            · rw [indicator_of_notMem hxS]; exact zero_le
          · rw [indicator_of_notMem hx]; exact zero_le
      _ = ENNReal.ofReal (Real.pi ^ (-r)) *
            ∫⁻ x in Ioo 0 L, ENNReal.ofReal (x ^ r) ∂volume := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      _ = ENNReal.ofReal (Real.pi ^ (-r) * (L ^ (r + 1) / (r + 1))) := by
          rw [setLIntegral_Ioo_rpow_wko hL_nn hr1,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg Real.pi_pos.le _)]
  have href : ∫⁻ x in Ioo Real.pi (2 * Real.pi),
      ({ξ : T | fputDispersion ξ ≤ R}.indicator (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ ^ r))
        (x : T)) ∂volume =
      ∫⁻ x in Ioo 0 Real.pi,
        ({ξ : T | fputDispersion ξ ≤ R}.indicator (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ ^ r))
          (x : T)) ∂volume := by
    have hsub := setLIntegral_const_sub_Ioo (2 * Real.pi) 0 Real.pi
      (fun x ↦ {ξ : T | fputDispersion ξ ≤ R}.indicator
        (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ ^ r)) (x : T))
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] at hsub; rw [← hsub]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    rw [show ((2 * Real.pi - x : ℝ) : T) = -(x : T) by
      rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub]]
    simp only [indicator_apply, Set.mem_ofPred_eq, fputDispersion_neg]
  have hright : ∫⁻ x in ({Real.pi} : Set ℝ) ∪ Ioo Real.pi (2 * Real.pi),
      ({ξ : T | fputDispersion ξ ≤ R}.indicator (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ ^ r))
        (x : T)) ∂volume ≤
      ENNReal.ofReal (Real.pi ^ (-r) * (L ^ (r + 1) / (r + 1))) :=
    (lintegral_union_le _ _ _).trans (by
      rw [Measure.restrict_singleton', lintegral_zero_measure, zero_add, href]; exact hhalf)
  have hrp_pos : 0 < r + 1 := by linarith
  have hpi_neg : Real.pi ^ (-r) ≤ Real.pi := by
    calc Real.pi ^ (-r) ≤ Real.pi ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi]) (by linarith)
      _ = Real.pi := Real.rpow_one _
  refine (lintegral_mono_set hsplit).trans ((lintegral_union_le _ _ _).trans
    ((add_le_add hhalf hright).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  calc Real.pi ^ (-r) * (L ^ (r + 1) / (r + 1)) + Real.pi ^ (-r) * (L ^ (r + 1) / (r + 1))
      = 2 * Real.pi ^ (-r) * L ^ (r + 1) / (r + 1) := by ring
    _ ≤ 2 * Real.pi * L ^ (r + 1) / (r + 1) := by gcongr

/-- Super-level integral bound for steep negative powers `fputDispersion ^ s` (`s < -1`). -/
theorem lintegral_fputDispersion_rpow_gt_set_le {s R : ℝ} (hs : s < -1) (hR : 0 < R) :
    ∫⁻ ξ in {ξ : AddCircle (2 * Real.pi) | R < fputDispersion ξ},
        ENNReal.ofReal (fputDispersion ξ ^ s) ∂brillouinMeasure ≤
      ENNReal.ofReal (2 * Real.pi ^ (-s) * (2 * R) ^ (s + 1) / (-(s + 1))) := by
  have hs0 : s ≤ 0 := by linarith
  have hs1_neg : 0 < -(s + 1) := by linarith
  have hSm : MeasurableSet {ξ : T | R < fputDispersion ξ} :=
    measurableSet_lt measurable_const measurable_fputDispersion
  rw [← lintegral_indicator hSm, lintegral_brillouinMeasure_eq_setLIntegral_Ioo _ 0, zero_add]
  have hsplit : Ioo 0 (2 * Real.pi) ⊆ Ioo 0 Real.pi ∪ ({Real.pi} ∪ Ioo Real.pi (2 * Real.pi)) :=
    fun x hx ↦ by
      rcases lt_trichotomy x Real.pi with h1 | rfl | h2
      exacts [Or.inl ⟨hx.1, h1⟩, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨h2, hx.2⟩)]
  have hhalf : ∫⁻ x in Ioo 0 Real.pi,
      ({ξ : T | R < fputDispersion ξ}.indicator (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ ^ s))
        (x : T)) ∂volume ≤
      ENNReal.ofReal (Real.pi ^ (-s) * ((2 * R) ^ (s + 1) / (-(s + 1)))) := by
    by_cases h2R : Real.pi ≤ 2 * R
    · have h0 : ∫⁻ x in Ioo 0 Real.pi,
          ({ξ : T | R < fputDispersion ξ}.indicator
            (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ ^ s)) (x : T)) ∂volume = 0 := by
        calc _ = ∫⁻ _ in Ioo 0 Real.pi, (0 : ℝ≥0∞) ∂volume := by
              refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
              have hx2pi : x ∈ Ioo 0 (2 * Real.pi) :=
                ⟨hx.1, hx.2.trans (by linarith [Real.pi_pos])⟩
              have hnot : (x : T) ∉ {ξ : T | R < fputDispersion ξ} := by
                rw [mem_ofPred_eq, fputDispersion_coe_Ioo hx2pi, not_lt]
                exact (Real.sin_le (by linarith [hx.1])).trans (by linarith [hx.2, h2R])
              simp [hnot]
          _ = 0 := by simp
      rw [h0]; exact zero_le
    · push Not at h2R
      have hi : IntegrableOn (fun x : ℝ ↦ x ^ s) (Ioc (2 * R) Real.pi) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le h2R.le).1
          (intervalIntegral.intervalIntegrable_rpow (Or.inr (by
            rw [uIcc_of_le h2R.le]; rintro ⟨h1, _⟩; linarith)))
      have hint_eq : ∫⁻ x in Ioo (2 * R) Real.pi, ENNReal.ofReal (x ^ s) ∂volume =
          ENNReal.ofReal ((Real.pi ^ (s + 1) - (2 * R) ^ (s + 1)) / (s + 1)) := by
        rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi
          ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦
            Real.rpow_nonneg (by linarith [hx.1, hR]) _),
          ← intervalIntegral.integral_of_le h2R.le, integral_rpow (Or.inr ⟨by linarith, by
            rw [uIcc_of_le h2R.le]; rintro ⟨h1, _⟩; linarith⟩)]
      calc
        _ ≤ ∫⁻ x in Ioo (2 * R) Real.pi,
              ENNReal.ofReal (Real.pi ^ (-s)) * ENNReal.ofReal (x ^ s) ∂volume := by
          rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
          refine lintegral_mono fun x ↦ ?_
          by_cases hx : x ∈ Ioo 0 Real.pi
          · rw [indicator_of_mem hx]
            by_cases hxS : (x : T) ∈ {ξ : T | R < fputDispersion ξ}
            · have hx2pi : x ∈ Ioo 0 (2 * Real.pi) :=
                ⟨hx.1, hx.2.trans (by linarith [Real.pi_pos])⟩
              have hsin : R < Real.sin (x / 2) := by
                rwa [mem_ofPred_eq, fputDispersion_coe_Ioo hx2pi] at hxS
              have hx_gt : 2 * R < x := by linarith [Real.sin_le (by linarith [hx.1] : 0 ≤ x / 2)]
              rw [indicator_of_mem hxS, indicator_of_mem (⟨hx_gt, hx.2⟩ : x ∈ Ioo (2 * R) Real.pi),
                fputDispersion_coe_Ioo hx2pi,
                ← ENNReal.ofReal_mul (Real.rpow_nonneg Real.pi_pos.le _)]
              refine ENNReal.ofReal_le_ofReal ?_
              have hlin := Real.mul_le_sin (x := x / 2) (by linarith [hx.1]) (by linarith [hx.2])
              have hxb : x / Real.pi ≤ Real.sin (x / 2) := by
                rwa [show 2 / Real.pi * (x / 2) = x / Real.pi by
                  field_simp [Real.pi_pos.ne']] at hlin
              have hpow := Real.rpow_le_rpow_of_nonpos (div_pos hx.1 Real.pi_pos) hxb hs0
              calc Real.sin (x / 2) ^ s
                  ≤ (x / Real.pi) ^ s := hpow
                _ = x ^ s * (Real.pi ^ s)⁻¹ := by
                    rw [Real.div_rpow hx.1.le Real.pi_pos.le, div_eq_mul_inv]
                _ = Real.pi ^ (-s) * x ^ s := by
                    rw [← Real.rpow_neg Real.pi_pos.le, mul_comm]
            · rw [indicator_of_notMem hxS]; exact zero_le
          · rw [indicator_of_notMem hx]; exact zero_le
        _ = ENNReal.ofReal (Real.pi ^ (-s)) *
              ∫⁻ x in Ioo (2 * R) Real.pi, ENNReal.ofReal (x ^ s) ∂volume :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (Real.pi ^ (-s) * ((2 * R) ^ (s + 1) / (-(s + 1)))) := by
            rw [hint_eq, ← ENNReal.ofReal_mul (Real.rpow_nonneg Real.pi_pos.le _)]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
              (Real.rpow_nonneg Real.pi_pos.le _))
            rw [show (Real.pi ^ (s + 1) - (2 * R) ^ (s + 1)) / (s + 1) =
                (2 * R) ^ (s + 1) / (-(s + 1)) - Real.pi ^ (s + 1) / (-(s + 1)) by
                  field_simp [hs1_neg.ne']; ring]
            linarith [div_nonneg (Real.rpow_nonneg Real.pi_pos.le (s + 1)) hs1_neg.le]
  have href : ∫⁻ x in Ioo Real.pi (2 * Real.pi),
      ({ξ : T | R < fputDispersion ξ}.indicator (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ ^ s))
        (x : T)) ∂volume =
      ∫⁻ x in Ioo 0 Real.pi,
        ({ξ : T | R < fputDispersion ξ}.indicator (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ ^ s))
          (x : T)) ∂volume := by
    have hsub := setLIntegral_const_sub_Ioo (2 * Real.pi) 0 Real.pi
      (fun x ↦ {ξ : T | R < fputDispersion ξ}.indicator
        (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ ^ s)) (x : T))
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] at hsub; rw [← hsub]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    rw [show ((2 * Real.pi - x : ℝ) : T) = -(x : T) by
      rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub]]
    simp only [indicator_apply, Set.mem_ofPred_eq, fputDispersion_neg]
  have hright : ∫⁻ x in ({Real.pi} : Set ℝ) ∪ Ioo Real.pi (2 * Real.pi),
      ({ξ : T | R < fputDispersion ξ}.indicator (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ ^ s))
        (x : T)) ∂volume ≤
      ENNReal.ofReal (Real.pi ^ (-s) * ((2 * R) ^ (s + 1) / (-(s + 1)))) :=
    (lintegral_union_le _ _ _).trans (by
      rw [Measure.restrict_singleton', lintegral_zero_measure, zero_add, href]; exact hhalf)
  refine (lintegral_mono_set hsplit).trans ((lintegral_union_le _ _ _).trans
    ((add_le_add hhalf hright).trans ?_))
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- Integrability of `fputDispersion ξ ^ r` on $\mathbb{T}$ for every `r > -1`. -/
theorem integrable_fputDispersion_rpow {r : ℝ} (hr : -1 < r) :
    Integrable (fun ξ : AddCircle (2 * Real.pi) ↦ fputDispersion ξ ^ r) brillouinMeasure := by
  have hm : Measurable (fun ξ : T ↦ fputDispersion ξ ^ r) :=
    measurable_fputDispersion.pow_const r
  rcases le_or_gt 0 r with hr0 | hr0
  · refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (fputDispersion_nonneg ξ) r)]
    exact Real.rpow_le_one (fputDispersion_nonneg ξ) (fputDispersion_le_one ξ) hr0
  · refine ⟨hm.aestronglyMeasurable, ?_⟩
    have huniv : {ξ : T | fputDispersion ξ ≤ 1} = Set.univ :=
      Set.eq_univ_iff_forall.mpr fputDispersion_le_one
    have hlt := lintegral_fputDispersion_rpow_le_set_le hr0.le hr zero_le_one
    rw [huniv, setLIntegral_univ] at hlt
    have hfin : ∫⁻ ξ : T, ‖fputDispersion ξ ^ r‖ₑ ∂μB ≤
        ENNReal.ofReal (2 * Real.pi * (min Real.pi (Real.pi * 1)) ^ (r + 1) / (r + 1)) := by
      refine (lintegral_mono fun ξ ↦ ?_).trans hlt
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (fputDispersion_nonneg ξ) r)]
    exact hfin.trans_lt ENNReal.ofReal_lt_top

/-- Membership of `fputDispersion ^ r` in `Lp ℝ p brillouinMeasure` whenever `-1 < r * p.toReal`. -/
theorem memLp_fputDispersion_rpow {r : ℝ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hp_top : p ≠ ⊤)
    (hr : -1 < r * p.toReal) :
    MemLp (fun ξ : AddCircle (2 * Real.pi) ↦ fputDispersion ξ ^ r) p brillouinMeasure := by
  have hp_pos : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
  have hm : Measurable (fun ξ : T ↦ fputDispersion ξ ^ r) :=
    measurable_fputDispersion.pow_const r
  have hfin : ∫⁻ a : T, ‖fputDispersion a ^ r‖ₑ ^ p.toReal ∂μB < ⊤ := by
    have hi := integrable_fputDispersion_rpow hr
    have h_eq : (fun ξ : T ↦ ‖fputDispersion ξ ^ r‖ₑ ^ p.toReal) =
        fun ξ : T ↦ ENNReal.ofReal (fputDispersion ξ ^ (r * p.toReal)) := funext fun ξ ↦ by
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (fputDispersion_nonneg ξ) r),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (fputDispersion_nonneg ξ) r) hp_pos.le,
        ← Real.rpow_mul (fputDispersion_nonneg ξ)]
    rw [h_eq]
    have hlt := hi.2
    refine (lintegral_mono fun ξ ↦ ?_).trans_lt hlt
    rw [Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (Real.rpow_nonneg (fputDispersion_nonneg ξ) (r * p.toReal))]
  exact (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hp0 hp_top hm.aestronglyMeasurable).2 hfin

end DispersionIntegrability

/-! ### 2. Bounded Self-Adjoint Square-Root Multiplier $a^{1/2}$ and $a^{-1/2}$ -/

section SqrtMultOp

/-- Square root of the linearized collision frequency $a(\xi)^{1/2}$. -/
def fputSqrtFreq (β γ : ℝ) (ξ : AddCircle (2 * Real.pi)) : ℝ :=
  Real.sqrt (fputCollisionFreq β γ ξ)

theorem fputSqrtFreq_def (β γ : ℝ) (ξ : AddCircle (2 * Real.pi)) :
    fputSqrtFreq β γ ξ = Real.sqrt (fputCollisionFreq β γ ξ) := by rfl

theorem fputSqrtFreq_nonneg (β γ : ℝ) (ξ : AddCircle (2 * Real.pi)) :
    0 ≤ fputSqrtFreq β γ ξ := Real.sqrt_nonneg _

@[simp, grind =] theorem fputSqrtFreq_zero (β γ : ℝ) : fputSqrtFreq β γ 0 = 0 := by
  simp [fputSqrtFreq]

@[simp, grind =] theorem fputSqrtFreq_neg (β γ : ℝ) (ξ : AddCircle (2 * Real.pi)) :
    fputSqrtFreq β γ (-ξ) = fputSqrtFreq β γ ξ := by simp [fputSqrtFreq]

theorem fputSqrtFreq_pos_iff {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (ξ : AddCircle (2 * Real.pi)) : 0 < fputSqrtFreq β γ ξ ↔ ξ ≠ 0 := by
  rw [fputSqrtFreq_def, Real.sqrt_pos, fputCollisionFreq_pos_iff hpos]

theorem continuous_fputSqrtFreq {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    Continuous (fputSqrtFreq β γ) :=
  (fputCollisionFreq_continuous hpos).sqrt

/-- Two-sided asymptotics $c_1 \omega(\xi)^{5/6} \le a(\xi)^{1/2} \le C_1 \omega(\xi)^{5/6}$. -/
theorem exists_fputSqrtFreq_asymptotics {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ ξ : AddCircle (2 * Real.pi),
      c * fputDispersion ξ ^ (5 / 6 : ℝ) ≤ fputSqrtFreq β γ ξ ∧
        fputSqrtFreq β γ ξ ≤ C * fputDispersion ξ ^ (5 / 6 : ℝ) := by
  obtain ⟨c₀, C₀, hc₀, hle, hbd⟩ := exists_fputCollisionFreq_asymptotics hpos
  refine ⟨Real.sqrt c₀, Real.sqrt C₀, Real.sqrt_pos.2 hc₀, Real.sqrt_le_sqrt hle, fun ξ ↦ ?_⟩
  have hpow : Real.sqrt (fputDispersion ξ ^ (5 / 3 : ℝ)) = fputDispersion ξ ^ (5 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (fputDispersion_nonneg ξ)]; norm_num
  have h1 := Real.sqrt_le_sqrt (hbd ξ).1
  have h2 := Real.sqrt_le_sqrt (hbd ξ).2
  rw [Real.sqrt_mul hc₀.le, hpow] at h1
  rw [Real.sqrt_mul (hc₀.le.trans hle), hpow] at h2
  exact ⟨h1, h2⟩

/-- Inverse square root $a(\xi)^{-1/2}$ (totalized to $0$ at $\xi = 0$). -/
def fputInvSqrtFreq (β γ : ℝ) (ξ : AddCircle (2 * Real.pi)) : ℝ :=
  (fputSqrtFreq β γ ξ)⁻¹

theorem fputInvSqrtFreq_def (β γ : ℝ) (ξ : AddCircle (2 * Real.pi)) :
    fputInvSqrtFreq β γ ξ = (fputSqrtFreq β γ ξ)⁻¹ := by rfl

theorem fputInvSqrtFreq_nonneg (β γ : ℝ) (ξ : AddCircle (2 * Real.pi)) :
    0 ≤ fputInvSqrtFreq β γ ξ := inv_nonneg.2 (fputSqrtFreq_nonneg β γ ξ)

@[simp, grind =] theorem fputInvSqrtFreq_zero (β γ : ℝ) : fputInvSqrtFreq β γ 0 = 0 := by
  simp [fputInvSqrtFreq]

@[simp, grind =] theorem fputInvSqrtFreq_neg (β γ : ℝ) (ξ : AddCircle (2 * Real.pi)) :
    fputInvSqrtFreq β γ (-ξ) = fputInvSqrtFreq β γ ξ := by simp [fputInvSqrtFreq]

theorem fputInvSqrtFreq_mul_sqrt {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    {ξ : AddCircle (2 * Real.pi)} (hξ : ξ ≠ 0) :
    fputInvSqrtFreq β γ ξ * fputSqrtFreq β γ ξ = 1 :=
  inv_mul_cancel₀ ((fputSqrtFreq_pos_iff hpos ξ).2 hξ).ne'

theorem measurable_fputInvSqrtFreq {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    Measurable (fputInvSqrtFreq β γ) :=
  (continuous_fputSqrtFreq hpos).measurable.inv

/-- Sharp upper bound $a(\xi)^{-1/2} \le C \omega(\xi)^{-5/6}$. -/
theorem exists_fputInvSqrtFreq_bound {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ : AddCircle (2 * Real.pi),
      fputInvSqrtFreq β γ ξ ≤ C * fputDispersion ξ ^ (-(5 / 6 : ℝ)) := by
  obtain ⟨c, _, hc, _, hbd⟩ := exists_fputSqrtFreq_asymptotics hpos
  refine ⟨c⁻¹, inv_pos.2 hc, fun ξ ↦ ?_⟩
  by_cases h₀ : ξ = 0
  · subst h₀; simp [Real.zero_rpow (by norm_num : -(5 / 6 : ℝ) ≠ 0)]
  · have hω : 0 < fputDispersion ξ := (fputDispersion_pos_iff ξ).2 h₀
    have hpow_pos : 0 < fputDispersion ξ ^ (5 / 6 : ℝ) := Real.rpow_pos_of_pos hω _
    rw [fputInvSqrtFreq_def, Real.rpow_neg hω.le, ← mul_inv]
    exact inv_anti₀ (mul_pos hc hpow_pos) (hbd ξ).1

theorem integrable_fputInvSqrtFreq {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    Integrable (fputInvSqrtFreq β γ) brillouinMeasure := by
  obtain ⟨C, _, hC⟩ := exists_fputInvSqrtFreq_bound hpos
  exact ((integrable_fputDispersion_rpow (by norm_num : (-1 : ℝ) < -(5 / 6 : ℝ))).const_mul
    C).mono' (measurable_fputInvSqrtFreq hpos).aestronglyMeasurable
    (Eventually.of_forall fun ξ ↦ by
      rw [Real.norm_of_nonneg (fputInvSqrtFreq_nonneg β γ ξ)]; exact hC ξ)

private lemma memLp_fputSqrtFreq_mul {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (u : Lp ℝ 2 μB) : MemLp (fun ξ ↦ fputSqrtFreq β γ ξ * (u : T → ℝ) ξ) 2 μB := by
  obtain ⟨Ca, hCa, ha_bd⟩ := exists_bound_fputCollisionFreq hpos
  have hm : AEStronglyMeasurable (fun ξ ↦ fputSqrtFreq β γ ξ * (u : T → ℝ) ξ) μB :=
    (continuous_fputSqrtFreq hpos).aestronglyMeasurable.mul (Lp.aestronglyMeasurable u)
  exact ((Lp.memLp u).norm.const_smul (Real.sqrt Ca)).mono' hm (Eventually.of_forall fun ξ ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (fputSqrtFreq_nonneg β γ ξ), Pi.smul_apply,
      smul_eq_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (ha_bd ξ)) (abs_nonneg _))

/-- Bounded self-adjoint square-root multiplier $u \mapsto a^{1/2} u$ on $L^2(\mathbb{T})$. -/
def fputSqrtMultOpLp (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    Lp ℝ 2 brillouinMeasure →L[ℝ] Lp ℝ 2 brillouinMeasure :=
  let Ca := (exists_bound_fputCollisionFreq hpos).choose
  LinearMap.mkContinuous
    { toFun u := (memLp_fputSqrtFreq_mul hpos u).toLp (fun ξ ↦ fputSqrtFreq β γ ξ * u ξ)
      map_add' u v := by
        rw [← MemLp.toLp_add]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_add u v] with ξ hξ
        simp only [Pi.add_apply] at hξ ⊢; rw [hξ, mul_add]
      map_smul' c u := by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]; refine MemLp.toLp_congr _ _ ?_
        filter_upwards [Lp.coeFn_smul c u] with ξ hξ
        simp only [Pi.smul_apply, smul_eq_mul] at hξ ⊢; rw [hξ]; ring }
    (Real.sqrt Ca) fun u ↦ by
      have hspec := (exists_bound_fputCollisionFreq hpos).choose_spec
      refine (Lp.norm_toLp _ (memLp_fputSqrtFreq_mul hpos u)).trans_le ?_
      have he : eLpNorm (fun ξ ↦ fputSqrtFreq β γ ξ * (u : T → ℝ) ξ) 2 μB ≤
          eLpNorm (Real.sqrt Ca • (u : T → ℝ)) 2 μB :=
        eLpNorm_mono_ae (memLp_fputSqrtFreq_mul hpos u).aestronglyMeasurable
          (Eventually.of_forall fun ξ ↦ by
            rw [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul,
              abs_of_nonneg (fputSqrtFreq_nonneg β γ ξ), abs_of_nonneg (Real.sqrt_nonneg Ca)]
            exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hspec.2 ξ)) (abs_nonneg _))
      calc (eLpNorm (fun ξ ↦ fputSqrtFreq β γ ξ * (u : T → ℝ) ξ) 2 μB).toReal
          ≤ (eLpNorm (Real.sqrt Ca • (u : T → ℝ)) 2 μB).toReal :=
            ENNReal.toReal_mono ((Lp.memLp u).const_smul (Real.sqrt Ca)).eLpNorm_lt_top.ne he
        _ = Real.sqrt Ca * ‖u‖ := by
            rw [eLpNorm_const_smul, ENNReal.toReal_mul,
              Real.eNorm_eq_ofReal (Real.sqrt_nonneg Ca),
              ENNReal.toReal_ofReal (Real.sqrt_nonneg Ca)]
            rfl

theorem fputSqrtMultOpLp_coeFn (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (u : Lp ℝ 2 brillouinMeasure) :
    (fputSqrtMultOpLp β γ hpos u : AddCircle (2 * Real.pi) → ℝ) =ᵐ[brillouinMeasure]
      fun ξ ↦ fputSqrtFreq β γ ξ * u ξ :=
  MemLp.coeFn_toLp (memLp_fputSqrtFreq_mul hpos u)

theorem isSelfAdjoint_fputSqrtMultOpLp (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    IsSelfAdjoint (fputSqrtMultOpLp β γ hpos) := by
  refine LinearMap.IsSymmetric.isSelfAdjoint fun u v ↦ ?_
  rw [MeasureTheory.L2.inner_def, MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fputSqrtMultOpLp_coeFn β γ hpos u, fputSqrtMultOpLp_coeFn β γ hpos v] with
    ξ hu hv
  simp only [ContinuousLinearMap.coe_coe, RCLike.inner_apply, conj_trivial, hu, hv]; ring

theorem fputSqrtMultOpLp_comp_self (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    (fputSqrtMultOpLp β γ hpos).comp (fputSqrtMultOpLp β γ hpos) =
      fputLinearizedMultOpLp β γ hpos := by
  ext1 u; rw [ContinuousLinearMap.comp_apply, Lp.ext_iff]
  filter_upwards [fputSqrtMultOpLp_coeFn β γ hpos (fputSqrtMultOpLp β γ hpos u),
    fputSqrtMultOpLp_coeFn β γ hpos u, fputLinearizedMultOpLp_coeFn β γ hpos u] with
    ξ hSu hu hAu
  rw [hSu, hu, hAu, fputLinearizedMultOp_apply, ← mul_assoc, fputSqrtFreq_def,
    Real.mul_self_sqrt (fputCollisionFreq_nonneg hpos ξ)]

theorem inner_fputSqrtMultOpLp_self (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (u : Lp ℝ 2 brillouinMeasure) :
    ⟪fputSqrtMultOpLp β γ hpos u, fputSqrtMultOpLp β γ hpos u⟫_ℝ =
      ∫ ξ, fputCollisionFreq β γ ξ * (u ξ) ^ 2 ∂brillouinMeasure := by
  rw [MeasureTheory.L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [fputSqrtMultOpLp_coeFn β γ hpos u] with ξ hξ
  rw [RCLike.inner_apply, conj_trivial, hξ]
  have hsq : fputSqrtFreq β γ ξ * fputSqrtFreq β γ ξ = fputCollisionFreq β γ ξ := by
    rw [fputSqrtFreq_def, Real.mul_self_sqrt (fputCollisionFreq_nonneg hpos ξ)]
  calc fputSqrtFreq β γ ξ * u ξ * (fputSqrtFreq β γ ξ * u ξ)
      = (fputSqrtFreq β γ ξ * fputSqrtFreq β γ ξ) * (u ξ) ^ 2 := by ring
    _ = fputCollisionFreq β γ ξ * (u ξ) ^ 2 := by rw [hsq]

theorem injective_fputSqrtMultOpLp (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    Function.Injective (fputSqrtMultOpLp β γ hpos) := by
  rw [injective_iff_map_eq_zero]
  intro u hu; rw [Lp.ext_iff]
  filter_upwards [fputSqrtMultOpLp_coeFn β γ hpos u, ae_ne_zero_brillouinMeasure,
    Lp.coeFn_zero ℝ 2 μB, (Lp.ext_iff.mp hu)] with ξ hSu hξ0 hz h0
  rw [h0, hz, Pi.zero_apply] at hSu
  have hu0 : (u : T → ℝ) ξ = 0 :=
    eq_zero_of_ne_zero_of_mul_left_eq_zero ((fputSqrtFreq_pos_iff hpos ξ).2 hξ0).ne' hSu.symm
  rw [hu0, hz, Pi.zero_apply]

end SqrtMultOp

/-! ### 3. Weighted Operator $a^{-1/2} K_2 a^{-1/2}$ and Lemma 8.4 (Hilbert–Schmidt) -/

section WeightedK2Operator

private lemma measurable_fputResonantMap_uncurry_wko :
    Measurable (Function.uncurry fputResonantMap) :=
  measurable_uncurry_fputResonantMap

private lemma measurable_fputFourthFreq_uncurry_wko :
    Measurable (Function.uncurry fputFourthFreq) :=
  (show Function.uncurry fputFourthFreq = Function.uncurry fputResonantMap ∘ Prod.swap from
    funext fun p ↦ fputFourthFreq_eq_swap p.1 p.2) ▸
    measurable_fputResonantMap_uncurry_wko.comp measurable_swap

private lemma measurable_fputResonantWeight_uncurry_wko :
    Measurable (Function.uncurry fputResonantWeight) := by
  have hm1 := measurable_fputResonantMap_uncurry_wko
  have hm3 := measurable_fputFourthFreq_uncurry_wko
  have hden : Measurable (Function.uncurry fputDenominatorPlus) := by
    have hm0 : Measurable (fun p : T × T ↦ toIcoTwoPi p.1 / 2) :=
      (measurable_toIcoTwoPi.comp measurable_fst).div_const 2
    have hm2 : Measurable (fun p : T × T ↦ toIcoTwoPi p.2 / 2) :=
      (measurable_toIcoTwoPi.comp measurable_snd).div_const 2
    rw [show Function.uncurry fputDenominatorPlus = fun p : T × T ↦
        (Real.cos (toIcoTwoPi p.1 / 2) + Real.cos (toIcoTwoPi p.2 / 2)) ^ 2 +
          4 * Real.sin (toIcoTwoPi p.1 / 2) * Real.sin (toIcoTwoPi p.2 / 2) from
      funext fun ⟨_, _⟩ ↦ fputDenominatorPlus_def _ _]
    fun_prop
  have hmω := measurable_fputDispersion
  change Measurable fun p : T × T ↦ fputResonantWeight p.1 p.2
  simp_rw [fputResonantWeight_def]
  fun_prop

/-- Weighted $K_2$ integral kernel $\widetilde{K}_2(\xi_0, \xi_2) =
a(\xi_0)^{-1/2} K_2(\xi_0, \xi_2) a(\xi_2)^{-1/2}$. -/
def fputWeightedK2Kernel (β γ : ℝ) (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) : ℝ :=
  fputInvSqrtFreq β γ ξ₀ * fputK2Kernel β γ ξ₀ ξ₂ * fputInvSqrtFreq β γ ξ₂

theorem fputWeightedK2Kernel_def (β γ : ℝ) (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputWeightedK2Kernel β γ ξ₀ ξ₂ =
      fputInvSqrtFreq β γ ξ₀ * fputK2Kernel β γ ξ₀ ξ₂ * fputInvSqrtFreq β γ ξ₂ := by rfl

theorem fputWeightedK2Kernel_symm (β γ : ℝ) (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputWeightedK2Kernel β γ ξ₀ ξ₂ = fputWeightedK2Kernel β γ ξ₂ ξ₀ := by
  rw [fputWeightedK2Kernel_def, fputWeightedK2Kernel_def, fputK2Kernel_symm]; ring

theorem fputWeightedK2Kernel_nonneg {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) : 0 ≤ fputWeightedK2Kernel β γ ξ₀ ξ₂ :=
  mul_nonneg (mul_nonneg (fputInvSqrtFreq_nonneg β γ ξ₀) (fputK2Kernel_nonneg hpos ξ₀ ξ₂))
    (fputInvSqrtFreq_nonneg β γ ξ₂)

theorem fputWeightedK2Kernel_neg (β γ : ℝ) (ξ₀ ξ₂ : AddCircle (2 * Real.pi)) :
    fputWeightedK2Kernel β γ (-ξ₀) (-ξ₂) = fputWeightedK2Kernel β γ ξ₀ ξ₂ := by
  simp only [fputWeightedK2Kernel_def, fputInvSqrtFreq_neg, fputK2Kernel_neg]

theorem measurable_fputWeightedK2Kernel {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    Measurable (Function.uncurry (fputWeightedK2Kernel β γ)) := by
  have hi_m := measurable_fputInvSqrtFreq hpos
  have hf_m := (rayleighJeans_fput_continuous hpos).measurable
  have hk_m : Measurable (Function.uncurry (fputK2Kernel β γ)) := by
    rw [show Function.uncurry (fputK2Kernel β γ) = fun p : T × T ↦ fputResonantWeight p.1 p.2 *
        (rayleighJeans fputDispersion β γ (fputResonantMap p.1 p.2) *
          rayleighJeans fputDispersion β γ (fputFourthFreq p.1 p.2)) from
      funext fun p ↦ by rw [Function.uncurry_apply_pair, fputK2Kernel_def, fputResonantWeight_def]]
    exact measurable_fputResonantWeight_uncurry_wko.mul
      ((hf_m.comp measurable_fputResonantMap_uncurry_wko).mul
        (hf_m.comp measurable_fputFourthFreq_uncurry_wko))
  exact ((hi_m.comp measurable_fst).mul hk_m).mul (hi_m.comp measurable_snd)

/-- Symmetric Hilbert–Schmidt kernel bound
$\widetilde{K}_2(\xi_0, \xi_2) \lesssim \omega(\xi_0)^{-1/3} \omega(\xi_2)^{-1/3}$
(Section 8.3, Lemma 8.4 proof, line 2781). -/
theorem exists_fputWeightedK2Kernel_pointwise_bound {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ₀ ξ₂ : AddCircle (2 * Real.pi),
      fputWeightedK2Kernel β γ ξ₀ ξ₂ ≤
        C * fputDispersion ξ₀ ^ (-(1 / 3 : ℝ)) * fputDispersion ξ₂ ^ (-(1 / 3 : ℝ)) := by
  obtain ⟨_, Cf, hcf, hle, hfb⟩ := exists_bounds_rayleighJeans_fput hpos
  have hCf : 0 < Cf := hcf.trans_le hle
  obtain ⟨Ci, hCi, hCi_bd⟩ := exists_fputInvSqrtFreq_bound hpos
  refine ⟨Ci ^ 2 * (Cf ^ 2 / 2), by positivity, fun ξ₀ ξ₂ ↦ ?_⟩
  by_cases h₀ : ξ₀ = 0
  · subst h₀; simp [fputWeightedK2Kernel_def]
  · by_cases h₂ : ξ₂ = 0
    · subst h₂; simp [fputWeightedK2Kernel_def]
    · set ω₀ := fputDispersion ξ₀; set ω₂ := fputDispersion ξ₂
      have hω₀ : 0 < ω₀ := (fputDispersion_pos_iff ξ₀).2 h₀
      have hω₂ : 0 < ω₂ := (fputDispersion_pos_iff ξ₂).2 h₂
      have hrt : 0 < Real.sqrt (ω₀ * ω₂) := Real.sqrt_pos.2 (mul_pos hω₀ hω₂)
      have hK2_le : fputK2Kernel β γ ξ₀ ξ₂ ≤
          (Cf ^ 2 / 2) * ω₀ ^ (1 / 2 : ℝ) * ω₂ ^ (1 / 2 : ℝ) := by
        have hw_le : fputResonantWeight ξ₀ ξ₂ ≤ (1 / 2 : ℝ) * Real.sqrt (ω₀ * ω₂) := by
          rw [fputResonantWeight_def]
          have hnum : ω₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) * ω₂ *
              fputDispersion (fputFourthFreq ξ₀ ξ₂) ≤ ω₀ * ω₂ := by
            have h13 : fputDispersion (fputResonantMap ξ₀ ξ₂) *
                fputDispersion (fputFourthFreq ξ₀ ξ₂) ≤ 1 :=
              (mul_le_mul (fputDispersion_le_one _) (fputDispersion_le_one _)
                (fputDispersion_nonneg _) zero_le_one).trans_eq (one_mul 1)
            calc ω₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) * ω₂ *
                  fputDispersion (fputFourthFreq ξ₀ ξ₂)
                = (ω₀ * ω₂) * (fputDispersion (fputResonantMap ξ₀ ξ₂) *
                    fputDispersion (fputFourthFreq ξ₀ ξ₂)) := by ring
              _ ≤ (ω₀ * ω₂) * 1 := mul_le_mul_of_nonneg_left h13 (mul_nonneg hω₀.le hω₂.le)
              _ = ω₀ * ω₂ := mul_one _
          calc ω₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) * ω₂ *
                fputDispersion (fputFourthFreq ξ₀ ξ₂) / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)
              ≤ (ω₀ * ω₂) / (2 * Real.sqrt (ω₀ * ω₂)) :=
                div_le_div₀ (mul_nonneg hω₀.le hω₂.le) hnum (by positivity)
                  (two_mul_sqrt_disp_le_sqrt_fputDenominatorPlus ξ₀ ξ₂)
            _ = (1 / 2 : ℝ) * Real.sqrt (ω₀ * ω₂) := by
                nth_rw 1 [← Real.mul_self_sqrt (mul_nonneg hω₀.le hω₂.le)]
                field_simp [hrt.ne']
        have hf13 : rayleighJeans fputDispersion β γ (fputResonantMap ξ₀ ξ₂) *
            rayleighJeans fputDispersion β γ (fputFourthFreq ξ₀ ξ₂) ≤ Cf ^ 2 :=
          (mul_le_mul (hfb _).2 (hfb _).2 (rayleighJeans_fput_pos hpos _).le hCf.le).trans_eq
            (sq Cf).symm
        rw [fputK2Kernel_def]; dsimp only; rw [← fputResonantWeight_def]
        calc fputResonantWeight ξ₀ ξ₂ *
              (rayleighJeans fputDispersion β γ (fputResonantMap ξ₀ ξ₂) *
                rayleighJeans fputDispersion β γ (fputFourthFreq ξ₀ ξ₂))
            ≤ ((1 / 2 : ℝ) * Real.sqrt (ω₀ * ω₂)) * Cf ^ 2 :=
              mul_le_mul hw_le hf13
                (mul_nonneg (rayleighJeans_fput_pos hpos _).le (rayleighJeans_fput_pos hpos _).le)
                (by positivity)
          _ = (Cf ^ 2 / 2) * ω₀ ^ (1 / 2 : ℝ) * ω₂ ^ (1 / 2 : ℝ) := by
              rw [Real.sqrt_mul hω₀.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow]; ring
      rw [fputWeightedK2Kernel_def]
      calc fputInvSqrtFreq β γ ξ₀ * fputK2Kernel β γ ξ₀ ξ₂ * fputInvSqrtFreq β γ ξ₂
          ≤ (Ci * ω₀ ^ (-(5 / 6 : ℝ))) * ((Cf ^ 2 / 2) * ω₀ ^ (1 / 2 : ℝ) * ω₂ ^ (1 / 2 : ℝ)) *
              (Ci * ω₂ ^ (-(5 / 6 : ℝ))) :=
            mul_le_mul (mul_le_mul (hCi_bd ξ₀) hK2_le
                (fputK2Kernel_nonneg hpos _ _) (by positivity))
              (hCi_bd ξ₂) (fputInvSqrtFreq_nonneg β γ ξ₂) (by positivity)
        _ = (Ci ^ 2 * (Cf ^ 2 / 2)) * (ω₀ ^ (-(5 / 6 : ℝ)) * ω₀ ^ (1 / 2 : ℝ)) *
              (ω₂ ^ (1 / 2 : ℝ) * ω₂ ^ (-(5 / 6 : ℝ))) := by ring
        _ = (Ci ^ 2 * (Cf ^ 2 / 2)) * ω₀ ^ (-(1 / 3 : ℝ)) * ω₂ ^ (-(1 / 3 : ℝ)) := by
            rw [← Real.rpow_add hω₀, ← Real.rpow_add hω₂]; norm_num

/-- Asymmetric $K_2$ weighted bound $\widetilde{K}_2(\xi_0, \xi_2) \lesssim
\omega(\xi_0)^{2/3} \omega(\xi_2)^{-4/3}$ for $L^2 \to L^4$ and $L^4 \to L^\infty$. -/
theorem exists_fputWeightedK2Kernel_asymmetric_bound {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ₀ ξ₂ : AddCircle (2 * Real.pi),
      fputWeightedK2Kernel β γ ξ₀ ξ₂ ≤
        C * fputDispersion ξ₀ ^ (2 / 3 : ℝ) * fputDispersion ξ₂ ^ (-(4 / 3 : ℝ)) := by
  obtain ⟨_, Cf, hcf, hle, hfb⟩ := exists_bounds_rayleighJeans_fput hpos
  have hCf : 0 < Cf := hcf.trans_le hle
  obtain ⟨Ci, hCi, hCi_bd⟩ := exists_fputInvSqrtFreq_bound hpos
  refine ⟨Ci ^ 2 * (2 * Cf ^ 2), by positivity, fun ξ₀ ξ₂ ↦ ?_⟩
  by_cases h₀ : ξ₀ = 0
  · subst h₀; simp [fputWeightedK2Kernel_def]
  · by_cases h₂ : ξ₂ = 0
    · subst h₂; simp [fputWeightedK2Kernel_def]
    · set ω₀ := fputDispersion ξ₀; set ω₂ := fputDispersion ξ₂
      have hω₀ : 0 < ω₀ := (fputDispersion_pos_iff ξ₀).2 h₀
      have hω₂ : 0 < ω₂ := (fputDispersion_pos_iff ξ₂).2 h₂
      have hrt : 0 < Real.sqrt (ω₀ * ω₂) := Real.sqrt_pos.2 (mul_pos hω₀ hω₂)
      have hK2_le : fputK2Kernel β γ ξ₀ ξ₂ ≤
          (2 * Cf ^ 2) * ω₀ ^ (3 / 2 : ℝ) * ω₂ ^ (-(1 / 2 : ℝ)) := by
        have hw_le : fputResonantWeight ξ₀ ξ₂ ≤ 2 * ω₀ ^ (3 / 2 : ℝ) * ω₂ ^ (-(1 / 2 : ℝ)) := by
          rw [fputResonantWeight_def]
          have hnum : ω₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) * ω₂ *
              fputDispersion (fputFourthFreq ξ₀ ξ₂) ≤ 4 * ω₀ ^ 2 := by
            nlinarith [fputDispersion_triple_le ξ₀ ξ₂]
          calc ω₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) * ω₂ *
                fputDispersion (fputFourthFreq ξ₀ ξ₂) / Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)
              ≤ (4 * ω₀ ^ 2) / (2 * Real.sqrt (ω₀ * ω₂)) :=
                div_le_div₀ (by positivity) hnum (by positivity)
                  (two_mul_sqrt_disp_le_sqrt_fputDenominatorPlus ξ₀ ξ₂)
            _ = 2 * ω₀ ^ (3 / 2 : ℝ) * ω₂ ^ (-(1 / 2 : ℝ)) := by
                rw [Real.sqrt_mul hω₀.le, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
                  Real.rpow_neg hω₂.le, div_eq_mul_inv, mul_inv, mul_inv]
                have hω0_sq : ω₀ ^ 2 = ω₀ ^ (3 / 2 : ℝ) * ω₀ ^ (1 / 2 : ℝ) := by
                  rw [← Real.rpow_add hω₀, show (3 / 2 : ℝ) + 1 / 2 = (2 : ℕ) by norm_num,
                    Real.rpow_natCast]
                rw [hω0_sq]
                have hnz : ω₀ ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hω₀ _).ne'
                field_simp [hnz]; norm_num
        have hf13 : rayleighJeans fputDispersion β γ (fputResonantMap ξ₀ ξ₂) *
            rayleighJeans fputDispersion β γ (fputFourthFreq ξ₀ ξ₂) ≤ Cf ^ 2 :=
          (mul_le_mul (hfb _).2 (hfb _).2 (rayleighJeans_fput_pos hpos _).le hCf.le).trans_eq
            (sq Cf).symm
        rw [fputK2Kernel_def]; dsimp only; rw [← fputResonantWeight_def]
        calc fputResonantWeight ξ₀ ξ₂ *
              (rayleighJeans fputDispersion β γ (fputResonantMap ξ₀ ξ₂) *
                rayleighJeans fputDispersion β γ (fputFourthFreq ξ₀ ξ₂))
            ≤ (2 * ω₀ ^ (3 / 2 : ℝ) * ω₂ ^ (-(1 / 2 : ℝ))) * Cf ^ 2 :=
              mul_le_mul hw_le hf13
                (mul_nonneg (rayleighJeans_fput_pos hpos _).le (rayleighJeans_fput_pos hpos _).le)
                (by positivity)
          _ = (2 * Cf ^ 2) * ω₀ ^ (3 / 2 : ℝ) * ω₂ ^ (-(1 / 2 : ℝ)) := by ring
      rw [fputWeightedK2Kernel_def]
      calc fputInvSqrtFreq β γ ξ₀ * fputK2Kernel β γ ξ₀ ξ₂ * fputInvSqrtFreq β γ ξ₂
          ≤ (Ci * ω₀ ^ (-(5 / 6 : ℝ))) *
              ((2 * Cf ^ 2) * ω₀ ^ (3 / 2 : ℝ) * ω₂ ^ (-(1 / 2 : ℝ))) *
              (Ci * ω₂ ^ (-(5 / 6 : ℝ))) :=
            mul_le_mul (mul_le_mul (hCi_bd ξ₀) hK2_le
                (fputK2Kernel_nonneg hpos _ _) (by positivity))
              (hCi_bd ξ₂) (fputInvSqrtFreq_nonneg β γ ξ₂) (by positivity)
        _ = (Ci ^ 2 * (2 * Cf ^ 2)) * (ω₀ ^ (-(5 / 6 : ℝ)) * ω₀ ^ (3 / 2 : ℝ)) *
              (ω₂ ^ (-(1 / 2 : ℝ)) * ω₂ ^ (-(5 / 6 : ℝ))) := by ring
        _ = (Ci ^ 2 * (2 * Cf ^ 2)) * ω₀ ^ (2 / 3 : ℝ) * ω₂ ^ (-(4 / 3 : ℝ)) := by
            rw [← Real.rpow_add hω₀, ← Real.rpow_add hω₂]; norm_num

/-- Hilbert–Schmidt kernel membership `fputWeightedK2Kernel ∈ L²(T × T)`. -/
theorem memLp_fputWeightedK2Kernel_prod {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    MemLp (Function.uncurry (fputWeightedK2Kernel β γ)) 2
      (Measure.prod brillouinMeasure brillouinMeasure) := by
  obtain ⟨C, hC, hbd⟩ := exists_fputWeightedK2Kernel_pointwise_bound hpos
  have h2_int : ∫⁻ ξ : T, ENNReal.ofReal (fputDispersion ξ ^ (-(2 / 3 : ℝ))) ∂μB < ⊤ := by
    have hi := (integrable_fputDispersion_rpow (by norm_num : (-1 : ℝ) < -(2 / 3 : ℝ))).2
    refine (lintegral_mono fun ξ ↦ ?_).trans_lt hi
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (Real.rpow_nonneg (fputDispersion_nonneg ξ) _)]
  have hprod_lt : ∫⁻ p : T × T, ‖Function.uncurry (fputWeightedK2Kernel β γ) p‖ₑ ^ (2 : ℝ)
      ∂(Measure.prod μB μB) < ⊤ := by
    have hmono : ∀ p : T × T,
        ‖Function.uncurry (fputWeightedK2Kernel β γ) p‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (C ^ 2) *
            (ENNReal.ofReal (fputDispersion p.1 ^ (-(2 / 3 : ℝ))) *
              ENNReal.ofReal (fputDispersion p.2 ^ (-(2 / 3 : ℝ)))) := fun p ↦ by
      rw [Function.uncurry_apply_pair, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (fputWeightedK2Kernel_nonneg hpos p.1 p.2),
        ENNReal.ofReal_rpow_of_nonneg (fputWeightedK2Kernel_nonneg hpos p.1 p.2) zero_le_two,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (fputDispersion_nonneg p.1) _),
        ← ENNReal.ofReal_mul (sq_nonneg C)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq := pow_le_pow_left₀ (fputWeightedK2Kernel_nonneg hpos p.1 p.2) (hbd p.1 p.2) 2
      have hp1 : (fputDispersion p.1 ^ (-(1 / 3 : ℝ))) ^ 2 =
          fputDispersion p.1 ^ (-(2 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast (fputDispersion p.1 ^ (-(1 / 3 : ℝ))) 2,
          ← Real.rpow_mul (fputDispersion_nonneg p.1)]; norm_num
      have hp2 : (fputDispersion p.2 ^ (-(1 / 3 : ℝ))) ^ 2 =
          fputDispersion p.2 ^ (-(2 / 3 : ℝ)) := by
        rw [← Real.rpow_natCast (fputDispersion p.2 ^ (-(1 / 3 : ℝ))) 2,
          ← Real.rpow_mul (fputDispersion_nonneg p.2)]; norm_num
      rw [Real.rpow_two]
      calc fputWeightedK2Kernel β γ p.1 p.2 ^ 2
          ≤ (C * fputDispersion p.1 ^ (-(1 / 3 : ℝ)) * fputDispersion p.2 ^ (-(1 / 3 : ℝ))) ^ 2 :=
            hsq
        _ = C ^ 2 * (fputDispersion p.1 ^ (-(1 / 3 : ℝ))) ^ 2 *
              (fputDispersion p.2 ^ (-(1 / 3 : ℝ))) ^ 2 := by ring
        _ = C ^ 2 * (fputDispersion p.1 ^ (-(2 / 3 : ℝ)) *
              fputDispersion p.2 ^ (-(2 / 3 : ℝ))) := by rw [hp1, hp2]; ring
    refine (lintegral_mono hmono).trans_lt ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_prod _ (by
      exact ((ENNReal.measurable_ofReal.comp
        ((measurable_fputDispersion.comp measurable_fst).pow_const _)).mul
        (ENNReal.measurable_ofReal.comp
          ((measurable_fputDispersion.comp measurable_snd).pow_const _))).aemeasurable)]
    have hsep : ∫⁻ ξ₀ : T, ∫⁻ ξ₂ : T, ENNReal.ofReal (fputDispersion ξ₀ ^ (-(2 / 3 : ℝ))) *
          ENNReal.ofReal (fputDispersion ξ₂ ^ (-(2 / 3 : ℝ))) ∂μB ∂μB =
        (∫⁻ ξ₀ : T, ENNReal.ofReal (fputDispersion ξ₀ ^ (-(2 / 3 : ℝ))) ∂μB) ^ 2 := by
      have hm_exp : Measurable fun ξ : T ↦ ENNReal.ofReal (fputDispersion ξ ^ (-(2 / 3 : ℝ))) :=
        ENNReal.measurable_ofReal.comp (measurable_fputDispersion.pow_const _)
      simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [lintegral_mul_const _ hm_exp, sq]
    rw [hsep]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.pow_lt_top h2_int)
  exact (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num)
    (measurable_fputWeightedK2Kernel hpos).aestronglyMeasurable).2 (by
      simpa only [ENNReal.toReal_ofNat] using hprod_lt)

/-- Weighted integral operator $\widetilde{K}_2 = a^{-1/2} K_2 a^{-1/2}$ on $L^2(\mathbb{T})$. -/
def fputWeightedK2Lp (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    Lp ℝ 2 brillouinMeasure →L[ℝ] Lp ℝ 2 brillouinMeasure :=
  MeasureTheory.hilbertSchmidtIntegralCLM
    ((memLp_fputWeightedK2Kernel_prod hpos).toLp (Function.uncurry (fputWeightedK2Kernel β γ)))

theorem fputWeightedK2Lp_coeFn (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (u : Lp ℝ 2 brillouinMeasure) :
    (fputWeightedK2Lp β γ hpos u : AddCircle (2 * Real.pi) → ℝ) =ᵐ[brillouinMeasure]
      fun ξ₀ ↦ ∫ ξ₂, fputWeightedK2Kernel β γ ξ₀ ξ₂ * u ξ₂ ∂brillouinMeasure := by
  have hk_ae := Measure.ae_ae_of_ae_prod
    ((memLp_fputWeightedK2Kernel_prod hpos).coeFn_toLp
      (f := Function.uncurry (fputWeightedK2Kernel β γ)))
  dsimp only [fputWeightedK2Lp]
  filter_upwards [MeasureTheory.coeFn_hilbertSchmidtIntegralCLM
    ((memLp_fputWeightedK2Kernel_prod hpos).toLp (Function.uncurry (fputWeightedK2Kernel β γ)))
    u, hk_ae] with ξ₀ hξ₀ hslice
  rw [hξ₀]
  refine integral_congr_ae (hslice.mono fun ξ₂ hξ₂ ↦ ?_)
  dsimp only [Function.uncurry] at hξ₂ ⊢
  rw [hξ₂]

theorem isSelfAdjoint_fputWeightedK2Lp (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    IsSelfAdjoint (fputWeightedK2Lp β γ hpos) := by
  refine MeasureTheory.isSelfAdjoint_hilbertSchmidtIntegralCLM_of_adjointKernelL2_eq ?_
  rw [MeasureTheory.adjointKernelL2_eq_iff]
  have h1 := (memLp_fputWeightedK2Kernel_prod hpos).coeFn_toLp
    (f := Function.uncurry (fputWeightedK2Kernel β γ))
  have h2 := Measure.measurePreserving_swap (μ := μB) (ν := μB) |>.quasiMeasurePreserving.ae_eq_comp
    h1
  filter_upwards [h1, h2] with q hq1 hq2
  simp only [starRingEnd_apply, star_trivial, Function.comp_apply] at hq1 hq2 ⊢
  rw [hq1, hq2, Function.uncurry_apply_pair, Function.uncurry_apply_pair, Prod.fst_swap,
    Prod.snd_swap, fputWeightedK2Kernel_symm]

/-- **Lemma 8.4** (Section 8.3, line 2774): for $\beta, \gamma > 0$,
$a^{-1/2} K_2 a^{-1/2}$ is compact on $L^2(\mathbb{T})$. -/
theorem isCompactOperator_fputWeightedK2Lp (β γ : ℝ)
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    IsCompactOperator (fputWeightedK2Lp β γ hpos) :=
  MeasureTheory.isCompactOperator_hilbertSchmidtIntegralCLM _

/-- Conjugation identity $a^{1/2} \widetilde{K}_2 a^{1/2} = K_2$ on $L^2(\mathbb{T})$. -/
theorem fputWeightedK2Lp_conj_eq (β γ : ℝ) (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    (fputSqrtMultOpLp β γ hpos).comp
        ((fputWeightedK2Lp β γ hpos).comp (fputSqrtMultOpLp β γ hpos)) =
      fputLinearizedK2Lp β γ hpos := by
  ext1 u
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, Lp.ext_iff]
  have hae2 := Measure.ae_ae_of_ae_prod
    ((Measure.quasiMeasurePreserving_snd (μ := μB) (ν := μB)).ae
      ((fputSqrtMultOpLp_coeFn β γ hpos u).and ae_ne_zero_brillouinMeasure))
  filter_upwards [fputSqrtMultOpLp_coeFn β γ hpos
      (fputWeightedK2Lp β γ hpos (fputSqrtMultOpLp β γ hpos u)),
    fputWeightedK2Lp_coeFn β γ hpos (fputSqrtMultOpLp β γ hpos u),
    fputLinearizedK2Lp_coeFn β γ hpos u, ae_ne_zero_brillouinMeasure, hae2]
    with ξ₀ hS hK2L hL2 hξ₀ hslice
  rw [hS, hK2L, hL2, fputLinearizedK2_def, ← smul_eq_mul (fputSqrtFreq β γ ξ₀), ← integral_smul]
  refine integral_congr_ae (hslice.mono fun ξ₂ ⟨hSu, hξ₂⟩ ↦ ?_)
  dsimp only
  rw [smul_eq_mul, fputWeightedK2Kernel_def, hSu]
  have h0 : fputSqrtFreq β γ ξ₀ * fputInvSqrtFreq β γ ξ₀ = 1 := by
    rw [mul_comm]; exact fputInvSqrtFreq_mul_sqrt hpos hξ₀
  have h2 : fputInvSqrtFreq β γ ξ₂ * fputSqrtFreq β γ ξ₂ = 1 :=
    fputInvSqrtFreq_mul_sqrt hpos hξ₂
  calc fputSqrtFreq β γ ξ₀ *
        (fputInvSqrtFreq β γ ξ₀ * fputK2Kernel β γ ξ₀ ξ₂ * fputInvSqrtFreq β γ ξ₂ *
          (fputSqrtFreq β γ ξ₂ * (u : T → ℝ) ξ₂))
      = (fputSqrtFreq β γ ξ₀ * fputInvSqrtFreq β γ ξ₀) * fputK2Kernel β γ ξ₀ ξ₂ *
          (fputInvSqrtFreq β γ ξ₂ * fputSqrtFreq β γ ξ₂) * (u : T → ℝ) ξ₂ := by ring
    _ = fputK2Kernel β γ ξ₀ ξ₂ * (u : T → ℝ) ξ₂ := by rw [h0, h2, one_mul, mul_one]

private lemma lintegral_fputWeightedK2Kernel_rpow_le {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) {p : ℝ} (hp1 : (3 / 4 : ℝ) < p)
    (hp2 : p < 3) :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ₀ : T, ξ₀ ≠ 0 →
      ∫⁻ ξ₂ : T, ENNReal.ofReal (fputWeightedK2Kernel β γ ξ₀ ξ₂ ^ p) ∂μB ≤
        ENNReal.ofReal (C * fputDispersion ξ₀ ^ (1 - 2 * p / 3)) := by
  obtain ⟨Cs, hCs, hs_bd⟩ := exists_fputWeightedK2Kernel_pointwise_bound hpos
  obtain ⟨Ca, hCa, ha_bd⟩ := exists_fputWeightedK2Kernel_asymmetric_bound hpos
  have hp_pos : 0 < p := by linarith
  have h1p3_pos : 0 < 1 - p / 3 := by linarith
  have h4p3_pos : 0 < 4 * p / 3 - 1 := by linarith
  set C₁ := Cs ^ p * (2 * Real.pi * Real.pi ^ (1 - p / 3) / (1 - p / 3))
  set C₂ := Ca ^ p * (2 * Real.pi ^ (4 * p / 3) * (2 : ℝ) ^ (1 - 4 * p / 3) / (4 * p / 3 - 1))
  have hC₁_pos : 0 < C₁ := by positivity
  have hC₂_pos : 0 < C₂ := by positivity
  refine ⟨C₁ + C₂, by positivity, fun ξ₀ hξ₀ ↦ ?_⟩
  set ω₀ := fputDispersion ξ₀
  have hω₀ : 0 < ω₀ := (fputDispersion_pos_iff ξ₀).2 hξ₀
  set S₁ := {ξ₂ : T | fputDispersion ξ₂ ≤ ω₀}
  set S₂ := {ξ₂ : T | ω₀ < fputDispersion ξ₂}
  have hsub : (Set.univ : Set T) ⊆ S₁ ∪ S₂ := fun ξ₂ _ ↦ le_or_gt (fputDispersion ξ₂) ω₀
  have hI₁ : ∫⁻ ξ₂ in S₁, ENNReal.ofReal (fputWeightedK2Kernel β γ ξ₀ ξ₂ ^ p) ∂μB ≤
      ENNReal.ofReal (C₁ * ω₀ ^ (1 - 2 * p / 3)) := by
    have hpt : ∀ ξ₂, fputWeightedK2Kernel β γ ξ₀ ξ₂ ^ p ≤
        (Cs ^ p * ω₀ ^ (-(p / 3))) * fputDispersion ξ₂ ^ (-(p / 3)) := fun ξ₂ ↦ by
      have h1 := Real.rpow_le_rpow (fputWeightedK2Kernel_nonneg hpos ξ₀ ξ₂) (hs_bd ξ₀ ξ₂)
        hp_pos.le
      rw [Real.mul_rpow (mul_nonneg hCs.le (Real.rpow_nonneg hω₀.le _))
          (Real.rpow_nonneg (fputDispersion_nonneg ξ₂) _),
        Real.mul_rpow hCs.le (Real.rpow_nonneg hω₀.le _),
        ← Real.rpow_mul hω₀.le, ← Real.rpow_mul (fputDispersion_nonneg ξ₂)] at h1
      simpa only [show -(1 / 3 : ℝ) * p = -(p / 3) by ring] using h1
    have hsub1 := lintegral_fputDispersion_rpow_le_set_le (r := -(p / 3)) (R := ω₀)
      (by linarith) (by linarith) hω₀.le
    have hmin_le : min Real.pi (Real.pi * ω₀) ≤ Real.pi * ω₀ := min_le_right _ _
    have hmin_pow : (min Real.pi (Real.pi * ω₀)) ^ (1 - p / 3) ≤
        (Real.pi * ω₀) ^ (1 - p / 3) :=
      Real.rpow_le_rpow (le_min Real.pi_pos.le (by positivity)) hmin_le h1p3_pos.le
    calc ∫⁻ ξ₂ in S₁, ENNReal.ofReal (fputWeightedK2Kernel β γ ξ₀ ξ₂ ^ p) ∂μB
        ≤ ∫⁻ ξ₂ in S₁, ENNReal.ofReal (Cs ^ p * ω₀ ^ (-(p / 3))) *
            ENNReal.ofReal (fputDispersion ξ₂ ^ (-(p / 3))) ∂μB := by
          refine setLIntegral_mono' (measurableSet_le measurable_fputDispersion measurable_const)
            fun ξ₂ _ ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hpt ξ₂)
      _ = ENNReal.ofReal (Cs ^ p * ω₀ ^ (-(p / 3))) *
            ∫⁻ ξ₂ in S₁, ENNReal.ofReal (fputDispersion ξ₂ ^ (-(p / 3))) ∂μB :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Cs ^ p * ω₀ ^ (-(p / 3))) *
            ENNReal.ofReal (2 * Real.pi * (Real.pi * ω₀) ^ (1 - p / 3) / (1 - p / 3)) := by
          refine mul_le_mul_of_nonneg_left (hsub1.trans (ENNReal.ofReal_le_ofReal ?_)) zero_le
          rw [show -(p / 3) + 1 = 1 - p / 3 by ring]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmin_pow (by positivity))
            h1p3_pos.le
      _ = ENNReal.ofReal (C₁ * ω₀ ^ (1 - 2 * p / 3)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [Real.mul_rpow Real.pi_pos.le hω₀.le]
          have hpow_add : ω₀ ^ (-(p / 3)) * ω₀ ^ (1 - p / 3) = ω₀ ^ (1 - 2 * p / 3) := by
            rw [← Real.rpow_add hω₀]; congr 1; ring
          calc Cs ^ p * ω₀ ^ (-(p / 3)) *
                (2 * Real.pi * (Real.pi ^ (1 - p / 3) * ω₀ ^ (1 - p / 3)) / (1 - p / 3))
              = (Cs ^ p * (2 * Real.pi * Real.pi ^ (1 - p / 3) / (1 - p / 3))) *
                  (ω₀ ^ (-(p / 3)) * ω₀ ^ (1 - p / 3)) := by ring
            _ = C₁ * ω₀ ^ (1 - 2 * p / 3) := by rw [hpow_add]
  have hI₂ : ∫⁻ ξ₂ in S₂, ENNReal.ofReal (fputWeightedK2Kernel β γ ξ₀ ξ₂ ^ p) ∂μB ≤
      ENNReal.ofReal (C₂ * ω₀ ^ (1 - 2 * p / 3)) := by
    have hpt : ∀ ξ₂, fputWeightedK2Kernel β γ ξ₀ ξ₂ ^ p ≤
        (Ca ^ p * ω₀ ^ (2 * p / 3)) * fputDispersion ξ₂ ^ (-(4 * p / 3)) := fun ξ₂ ↦ by
      have h1 := Real.rpow_le_rpow (fputWeightedK2Kernel_nonneg hpos ξ₀ ξ₂) (ha_bd ξ₀ ξ₂)
        hp_pos.le
      rw [Real.mul_rpow (mul_nonneg hCa.le (Real.rpow_nonneg hω₀.le _))
          (Real.rpow_nonneg (fputDispersion_nonneg ξ₂) _),
        Real.mul_rpow hCa.le (Real.rpow_nonneg hω₀.le _),
        ← Real.rpow_mul hω₀.le, ← Real.rpow_mul (fputDispersion_nonneg ξ₂)] at h1
      simpa only [show (2 / 3 : ℝ) * p = 2 * p / 3 by ring,
        show -(4 / 3 : ℝ) * p = -(4 * p / 3) by ring] using h1
    have hsub2 := lintegral_fputDispersion_rpow_gt_set_le (s := -(4 * p / 3)) (R := ω₀)
      (by linarith) hω₀
    calc ∫⁻ ξ₂ in S₂, ENNReal.ofReal (fputWeightedK2Kernel β γ ξ₀ ξ₂ ^ p) ∂μB
        ≤ ∫⁻ ξ₂ in S₂, ENNReal.ofReal (Ca ^ p * ω₀ ^ (2 * p / 3)) *
            ENNReal.ofReal (fputDispersion ξ₂ ^ (-(4 * p / 3))) ∂μB := by
          refine setLIntegral_mono' (measurableSet_lt measurable_const measurable_fputDispersion)
            fun ξ₂ _ ↦ ?_
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (hpt ξ₂)
      _ = ENNReal.ofReal (Ca ^ p * ω₀ ^ (2 * p / 3)) *
            ∫⁻ ξ₂ in S₂, ENNReal.ofReal (fputDispersion ξ₂ ^ (-(4 * p / 3))) ∂μB :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (Ca ^ p * ω₀ ^ (2 * p / 3)) *
            ENNReal.ofReal (2 * Real.pi ^ (-(-(4 * p / 3))) * (2 * ω₀) ^ (-(4 * p / 3) + 1) /
              (-(-(4 * p / 3) + 1))) :=
          mul_le_mul_of_nonneg_left hsub2 zero_le
      _ = ENNReal.ofReal (C₂ * ω₀ ^ (1 - 2 * p / 3)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          have h2w : (2 * ω₀) ^ (-(4 * p / 3) + 1) =
              (2 : ℝ) ^ (1 - 4 * p / 3) * ω₀ ^ (1 - 4 * p / 3) := by
            rw [Real.mul_rpow zero_le_two hω₀.le, show -(4 * p / 3) + 1 = 1 - 4 * p / 3 by ring]
          have hpow_add : ω₀ ^ (2 * p / 3) * ω₀ ^ (1 - 4 * p / 3) = ω₀ ^ (1 - 2 * p / 3) := by
            rw [← Real.rpow_add hω₀]; congr 1; ring
          rw [neg_neg, h2w, show -(-(4 * p / 3) + 1) = 4 * p / 3 - 1 by ring]
          calc Ca ^ p * ω₀ ^ (2 * p / 3) * (2 * Real.pi ^ (4 * p / 3) *
                ((2 : ℝ) ^ (1 - 4 * p / 3) * ω₀ ^ (1 - 4 * p / 3)) / (4 * p / 3 - 1))
              = (Ca ^ p * (2 * Real.pi ^ (4 * p / 3) * (2 : ℝ) ^ (1 - 4 * p / 3) /
                  (4 * p / 3 - 1))) * (ω₀ ^ (2 * p / 3) * ω₀ ^ (1 - 4 * p / 3)) := by ring
            _ = C₂ * ω₀ ^ (1 - 2 * p / 3) := by rw [hpow_add]
  refine ((setLIntegral_univ _).symm.trans_le ((lintegral_mono_set hsub).trans
    ((lintegral_union_le _ _ _).trans (add_le_add hI₁ hI₂)))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- Pointwise $L^2 \to \omega^{-1/6} L^\infty$ mapping bound for $\widetilde{K}_2$. -/
theorem exists_fputWeightedK2Lp_l2_to_weighted_linfty {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Lp ℝ 2 brillouinMeasure,
      ∀ᵐ ξ₀ ∂brillouinMeasure,
        |(fputWeightedK2Lp β γ hpos u : AddCircle (2 * Real.pi) → ℝ) ξ₀| ≤
          C * fputDispersion ξ₀ ^ (-(1 / 6 : ℝ)) * ‖u‖ := by
  obtain ⟨C₂, hC₂, hI2⟩ := lintegral_fputWeightedK2Kernel_rpow_le hpos (p := 2)
    (by norm_num) (by norm_num)
  refine ⟨Real.sqrt C₂, Real.sqrt_pos.2 hC₂, fun u ↦ ?_⟩
  filter_upwards [fputWeightedK2Lp_coeFn β γ hpos u, ae_ne_zero_brillouinMeasure] with ξ₀ hK₂ hξ₀
  set ω₀ := fputDispersion ξ₀
  have hω₀ : 0 < ω₀ := (fputDispersion_pos_iff ξ₀).2 hξ₀
  have hm_K : Measurable (fputWeightedK2Kernel β γ ξ₀) :=
    (measurable_fputWeightedK2Kernel hpos).comp (measurable_const.prodMk measurable_id)
  have hho := ENNReal.lintegral_mul_le_Lp_mul_Lq μB Real.HolderConjugate.two_two
    (ENNReal.measurable_ofReal.comp hm_K).aemeasurable (Lp.aestronglyMeasurable u).eNorm
  have hk_sq : (∫⁻ ξ₂ : T, ENNReal.ofReal (fputWeightedK2Kernel β γ ξ₀ ξ₂) ^ (2 : ℝ) ∂μB) ^
        (1 / 2 : ℝ) ≤
      ENNReal.ofReal (Real.sqrt C₂ * ω₀ ^ (-(1 / 6 : ℝ))) := by
    have hpow2 : ∀ ξ₂, ENNReal.ofReal (fputWeightedK2Kernel β γ ξ₀ ξ₂) ^ (2 : ℝ) =
        ENNReal.ofReal (fputWeightedK2Kernel β γ ξ₀ ξ₂ ^ (2 : ℝ)) := fun ξ₂ ↦
      ENNReal.ofReal_rpow_of_nonneg (fputWeightedK2Kernel_nonneg hpos ξ₀ ξ₂) zero_le_two
    simp_rw [hpow2]
    refine (ENNReal.rpow_le_rpow (hI2 ξ₀ hξ₀) (by norm_num)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      show (1 - 2 * (2 : ℝ) / 3 : ℝ) = -(1 / 3 : ℝ) by norm_num, Real.mul_rpow hC₂.le
      (Real.rpow_nonneg hω₀.le _), ← Real.rpow_mul hω₀.le, ← Real.sqrt_eq_rpow]
    exact ENNReal.ofReal_le_ofReal (le_of_eq (by congr 2; norm_num))
  have hu_norm : (∫⁻ ξ₂ : T, ‖(u : T → ℝ) ξ₂‖ₑ ^ (2 : ℝ) ∂μB) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal ‖u‖ := by
    have h1 := eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
      (Lp.aestronglyMeasurable u)
    rw [ofReal_norm, Lp.eNorm_def, h1, eLpNorm'_eq_lintegral_eNorm]
    simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← Real.eNorm_eq_ofReal_abs, hK₂]
  calc ‖∫ ξ₂ : T, fputWeightedK2Kernel β γ ξ₀ ξ₂ * (u : T → ℝ) ξ₂ ∂μB‖ₑ
      ≤ ∫⁻ ξ₂ : T, ‖fputWeightedK2Kernel β γ ξ₀ ξ₂ * (u : T → ℝ) ξ₂‖ₑ ∂μB :=
          eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ ξ₂ : T, (ENNReal.ofReal ∘ fputWeightedK2Kernel β γ ξ₀ *
            fun x : T ↦ ‖(u : T → ℝ) x‖ₑ) ξ₂ ∂μB := by
          refine lintegral_congr fun ξ₂ ↦ ?_
          dsimp only [Pi.mul_apply, Function.comp_apply]
          rw [eNorm_mul, Real.eNorm_eq_ofReal (fputWeightedK2Kernel_nonneg hpos ξ₀ ξ₂)]
    _ ≤ (∫⁻ ξ₂ : T, ENNReal.ofReal (fputWeightedK2Kernel β γ ξ₀ ξ₂) ^ (2 : ℝ) ∂μB) ^ (1 / 2 : ℝ) *
          (∫⁻ ξ₂ : T, ‖(u : T → ℝ) ξ₂‖ₑ ^ (2 : ℝ) ∂μB) ^ (1 / 2 : ℝ) := hho
    _ ≤ ENNReal.ofReal (Real.sqrt C₂ * ω₀ ^ (-(1 / 6 : ℝ))) * ENNReal.ofReal ‖u‖ :=
          mul_le_mul' hk_sq hu_norm.le
    _ = ENNReal.ofReal (Real.sqrt C₂ * ω₀ ^ (-(1 / 6 : ℝ)) * ‖u‖) :=
          (ENNReal.ofReal_mul (by positivity)).symm

/-- `fputWeightedK2Lp` maps $L^2(\mathbb{T})$ into $L^4(\mathbb{T})$. -/
theorem memLp_four_fputWeightedK2Lp {β γ : ℝ} (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ)
    (u : Lp ℝ 2 brillouinMeasure) :
    MemLp (fputWeightedK2Lp β γ hpos u : AddCircle (2 * Real.pi) → ℝ) 4 brillouinMeasure := by
  obtain ⟨C, hC, hbd⟩ := exists_fputWeightedK2Lp_l2_to_weighted_linfty hpos
  have hmem := (memLp_fputDispersion_rpow (r := -(1 / 6 : ℝ)) (p := 4)
    (by norm_num) (by norm_num) (by norm_num)).const_mul (C * ‖u‖)
  refine hmem.mono' (Lp.aestronglyMeasurable _) ?_
  filter_upwards [hbd u] with ξ₀ hξ₀
  rw [Real.norm_eq_abs]
  exact hξ₀.trans_eq (by ring)

/-- `fputWeightedK2Lp` maps $L^4(\mathbb{T}) \cap L^2(\mathbb{T})$ into $L^\infty(\mathbb{T})$. -/
theorem exists_fputWeightedK2Lp_l4_to_linfty {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Lp ℝ 2 brillouinMeasure,
      MemLp (u : AddCircle (2 * Real.pi) → ℝ) 4 brillouinMeasure →
        ∀ᵐ ξ₀ ∂brillouinMeasure,
          |(fputWeightedK2Lp β γ hpos u : AddCircle (2 * Real.pi) → ℝ) ξ₀| ≤
            C * (eLpNorm (u : AddCircle (2 * Real.pi) → ℝ) 4 brillouinMeasure).toReal := by
  obtain ⟨Cq, hCq, hIq⟩ := lintegral_fputWeightedK2Kernel_rpow_le hpos (p := 4 / 3)
    (by norm_num) (by norm_num)
  refine ⟨Cq ^ (3 / 4 : ℝ), Real.rpow_pos_of_pos hCq _, fun u hu4 ↦ ?_⟩
  filter_upwards [fputWeightedK2Lp_coeFn β γ hpos u, ae_ne_zero_brillouinMeasure] with ξ₀ hK₂ hξ₀
  set ω₀ := fputDispersion ξ₀
  have hω₀ : 0 < ω₀ := (fputDispersion_pos_iff ξ₀).2 hξ₀
  have hm_K : Measurable (fputWeightedK2Kernel β γ ξ₀) :=
    (measurable_fputWeightedK2Kernel hpos).comp (measurable_const.prodMk measurable_id)
  have hconj : (4 / 3 : ℝ).HolderConjugate 4 :=
    Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
  have hho := ENNReal.lintegral_mul_le_Lp_mul_Lq μB hconj
    (ENNReal.measurable_ofReal.comp hm_K).aemeasurable (Lp.aestronglyMeasurable u).eNorm
  have hk_q : (∫⁻ ξ₂ : T, ENNReal.ofReal (fputWeightedK2Kernel β γ ξ₀ ξ₂) ^ (4 / 3 : ℝ) ∂μB) ^
        (3 / 4 : ℝ) ≤
      ENNReal.ofReal (Cq ^ (3 / 4 : ℝ)) := by
    have hpowq : ∀ ξ₂, ENNReal.ofReal (fputWeightedK2Kernel β γ ξ₀ ξ₂) ^ (4 / 3 : ℝ) =
        ENNReal.ofReal (fputWeightedK2Kernel β γ ξ₀ ξ₂ ^ (4 / 3 : ℝ)) := fun ξ₂ ↦
      ENNReal.ofReal_rpow_of_nonneg (fputWeightedK2Kernel_nonneg hpos ξ₀ ξ₂) (by norm_num)
    simp_rw [hpowq]
    have h1 : Cq * ω₀ ^ (1 - 2 * (4 / 3 : ℝ) / 3) ≤ Cq := by
      have hp1 : ω₀ ^ (1 / 9 : ℝ) ≤ 1 :=
        Real.rpow_le_one hω₀.le (fputDispersion_le_one _) (by norm_num)
      simpa only [show (1 - 2 * (4 / 3 : ℝ) / 3 : ℝ) = 1 / 9 by norm_num, mul_one] using
        mul_le_mul_of_nonneg_left hp1 hCq.le
    refine (ENNReal.rpow_le_rpow ((hIq ξ₀ hξ₀).trans (ENNReal.ofReal_le_ofReal h1))
      (by norm_num)).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg hCq.le (by norm_num)]
  have hu_4 : (∫⁻ ξ₂ : T, ‖(u : T → ℝ) ξ₂‖ₑ ^ (4 : ℝ) ∂μB) ^ (1 / 4 : ℝ) =
      ENNReal.ofReal (eLpNorm (u : T → ℝ) 4 μB).toReal := by
    have h1 := eLpNorm_eq_eLpNorm' (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num : (4 : ℝ≥0∞) ≠ ⊤)
      (Lp.aestronglyMeasurable u)
    rw [ENNReal.ofReal_toReal hu4.eLpNorm_lt_top.ne, h1, eLpNorm'_eq_lintegral_eNorm]
    simp only [ENNReal.toReal_ofNat, one_div]
  rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← Real.eNorm_eq_ofReal_abs, hK₂]
  calc ‖∫ ξ₂ : T, fputWeightedK2Kernel β γ ξ₀ ξ₂ * (u : T → ℝ) ξ₂ ∂μB‖ₑ
      ≤ ∫⁻ ξ₂ : T, ‖fputWeightedK2Kernel β γ ξ₀ ξ₂ * (u : T → ℝ) ξ₂‖ₑ ∂μB :=
          eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ ξ₂ : T, (ENNReal.ofReal ∘ fputWeightedK2Kernel β γ ξ₀ *
            fun x : T ↦ ‖(u : T → ℝ) x‖ₑ) ξ₂ ∂μB := by
          refine lintegral_congr fun ξ₂ ↦ ?_
          dsimp only [Pi.mul_apply, Function.comp_apply]
          rw [eNorm_mul, Real.eNorm_eq_ofReal (fputWeightedK2Kernel_nonneg hpos ξ₀ ξ₂)]
    _ ≤ (∫⁻ ξ₂ : T, ENNReal.ofReal (fputWeightedK2Kernel β γ ξ₀ ξ₂) ^ (4 / 3 : ℝ) ∂μB) ^
            (1 / (4 / 3 : ℝ)) * (∫⁻ ξ₂ : T, ‖(u : T → ℝ) ξ₂‖ₑ ^ (4 : ℝ) ∂μB) ^ (1 / 4 : ℝ) := hho
    _ ≤ ENNReal.ofReal (Cq ^ (3 / 4 : ℝ)) * ENNReal.ofReal (eLpNorm (u : T → ℝ) 4 μB).toReal := by
          rw [show (1 : ℝ) / (4 / 3 : ℝ) = 3 / 4 by norm_num]
          exact mul_le_mul' hk_q hu_4.le
    _ = ENNReal.ofReal (Cq ^ (3 / 4 : ℝ) * (eLpNorm (u : T → ℝ) 4 μB).toReal) :=
          (ENNReal.ofReal_mul (by positivity)).symm

end WeightedK2Operator

end Papers.arxiv_2606_01358

end
end

