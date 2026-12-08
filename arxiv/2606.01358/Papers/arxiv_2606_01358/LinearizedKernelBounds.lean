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
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Papers.arxiv_2606_01358.LinearizedOperator

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2606_01358.CollisionalInvariants
import Papers.arxiv_2606_01358.DenominatorMinusBounds
import Papers.arxiv_2606_01358.WeightedCollisionBounds

/-!
# Pointwise and $L^2 \to L^\infty$ Bounds on the Linearized FPUT Collision Kernels

Formalizes the $K_1$ cutoff splitting and $K_2$ $L^2(\mathbb{T}) \to L^\infty(\mathbb{T})$
estimates from Section 8.4 (`\label{lem: Step 1 of the iteration}`, lines 3084–3125) of
Pierre Germain, Joonhyun La, and Angeliki Menegaki, *A review on the kinetic theory of oscillator
chains* (`arXiv:2606.01358v1`), under standard Lean axioms.
-/

public section
noncomputable section

open Set Filter Topology MeasureTheory PhononBoltzmann
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_01358

private abbrev T := AddCircle (2 * Real.pi)
local instance instFactTwoPiPosKernelBounds : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
local instance instFactOneLeTwoKernelBounds : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### 1. $K_1$ Cutoff-to-$L^\infty + L^2$ and Small-$F^-$ Bounds -/

section KernelK1Bounds

private lemma setLIntegral_Ioo_rpow_eq {a r : ℝ} (ha : 0 ≤ a) (hr : -1 < r) :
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

private lemma setLIntegral_Ioo_inv_eq {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∫⁻ x in Ioo a b, ENNReal.ofReal (x⁻¹) ∂volume = ENNReal.ofReal (Real.log (b / a)) := by
  have hi : IntegrableOn (fun x : ℝ ↦ x⁻¹) (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).1
      (intervalIntegral.intervalIntegrable_inv (fun x hx ↦
        (lt_of_lt_of_le ha (uIcc_of_le hab ▸ hx).1).ne') continuousOn_id)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hi
    ((ae_restrict_mem measurableSet_Ioc).mono fun x hx ↦ inv_nonneg.2 (ha.trans hx.1).le),
    ← intervalIntegral.integral_of_le hab, integral_inv_of_pos ha (ha.trans_le hab)]

private lemma setLIntegral_sep_Ioo_eq {a b : ℝ} {P : ℝ → Prop}
    (hP : MeasurableSet {x | P x}) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in {x ∈ Ioo a b | P x}, f x ∂volume =
      ∫⁻ x in Ioo a b, ({x | P x}.indicator f) x ∂volume := by
  classical
  rw [show {x ∈ Ioo a b | P x} = Ioo a b ∩ {x | P x} from rfl,
    ← lintegral_indicator (measurableSet_Ioo.inter hP), ← lintegral_indicator measurableSet_Ioo]
  exact lintegral_congr fun x ↦ by
    by_cases hx : x ∈ Ioo a b <;> by_cases hp : P x <;> simp [hx, hp]

private lemma setLIntegral_sep_const_sub_Ioo (c a b : ℝ) (P : ℝ → Prop)
    (hP : MeasurableSet {x | P x}) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in {x ∈ Ioo (c - b) (c - a) | P x}, f x ∂volume =
      ∫⁻ u in {u ∈ Ioo a b | P (c - u)}, f (c - u) ∂volume := by
  classical
  have hPm : MeasurableSet {u | P (c - u)} := (measurable_const.sub measurable_id) hP
  rw [setLIntegral_sep_Ioo_eq hP, setLIntegral_sep_Ioo_eq (P := fun u ↦ P (c - u)) hPm,
    ← setLIntegral_const_sub_Ioo c a b]
  exact setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
    simp only [indicator_apply, Set.mem_ofPred_eq]

private lemma setLIntegral_sep_add_left_Ioo (c a b : ℝ) (P : ℝ → Prop)
    (hP : MeasurableSet {x | P x}) (f : ℝ → ℝ≥0∞) :
    ∫⁻ x in {x ∈ Ioo (c + a) (c + b) | P x}, f x ∂volume =
      ∫⁻ u in {u ∈ Ioo a b | P (c + u)}, f (c + u) ∂volume := by
  classical
  have hPm : MeasurableSet {u | P (c + u)} := (measurable_const.add measurable_id) hP
  rw [setLIntegral_sep_Ioo_eq hP, setLIntegral_sep_Ioo_eq (P := fun u ↦ P (c + u)) hPm,
    ← setLIntegral_add_left_Ioo c a b]
  exact setLIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by
    simp only [indicator_apply, Set.mem_ofPred_eq]

private lemma lintegral_piece_small_phi {ψ : ℝ → ℝ} {L ω₀ r : ℝ} (hL : 0 < L) (hω₀ : 0 < ω₀)
    (hr : 0 ≤ r) (hlb : ∀ u ∈ Ioo 0 L, 2 * ω₀ * u ≤ ψ u) :
    ∫⁻ u in {u ∈ Ioo 0 L | ψ u ≤ r * ω₀}, (ENNReal.ofReal (Real.sqrt (ψ u)))⁻¹ ∂volume ≤
      ENNReal.ofReal (Real.sqrt (r / ω₀)) := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · have hEmpty : {u ∈ Ioo 0 L | ψ u ≤ 0 * ω₀} = ∅ := by
      ext u; simp only [zero_mul, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
        not_le]
      intro hu; exact lt_of_lt_of_le (mul_pos (mul_pos zero_lt_two hω₀) hu.1) (hlb u hu)
    rw [hEmpty, Measure.restrict_empty, lintegral_zero_measure]; exact bot_le
  · set a := min L (r / 2); have ha_pos : 0 < a := lt_min hL (half_pos hr_pos)
    have hsub : {u ∈ Ioo 0 L | ψ u ≤ r * ω₀} ⊆ Ioc 0 a := fun u hu ↦
      ⟨hu.1.1, le_min hu.1.2.le (le_of_mul_le_mul_left ((hlb u hu.1).trans
        (by linarith [hu.2])) (mul_pos zero_lt_two hω₀))⟩
    refine (lintegral_mono_set hsub).trans ?_
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    calc ∫⁻ u in Ioo 0 a, (ENNReal.ofReal (Real.sqrt (ψ u)))⁻¹ ∂volume
        ≤ ∫⁻ u in Ioo 0 a, ENNReal.ofReal ((2 * ω₀) ^ (-(1 / 2 : ℝ))) *
            ENNReal.ofReal (u ^ (-(1 / 2 : ℝ))) ∂volume := by
          refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun u hu ↦ ?_)
          have huL : u ∈ Ioo 0 L := ⟨hu.1, hu.2.trans_le (min_le_left _ _)⟩
          have hpos : 0 < 2 * ω₀ * u := mul_pos (mul_pos zero_lt_two hω₀) hu.1
          rw [← ENNReal.ofReal_inv_of_pos (Real.sqrt_pos.2 (hpos.trans_le (hlb u huL))),
            ← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg zero_le_two hω₀.le) _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hid : (2 * ω₀) ^ (-(1 / 2 : ℝ)) * u ^ (-(1 / 2 : ℝ)) =
              (Real.sqrt (2 * ω₀ * u))⁻¹ := by
            rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le,
              Real.mul_rpow (mul_nonneg zero_le_two hω₀.le) hu.1.le]
          rw [hid]; exact inv_anti₀ (Real.sqrt_pos.2 hpos) (Real.sqrt_le_sqrt (hlb u huL))
      _ = ENNReal.ofReal ((2 * ω₀) ^ (-(1 / 2 : ℝ))) *
            ENNReal.ofReal (a ^ (-(1 / 2 : ℝ) + 1) / (-(1 / 2 : ℝ) + 1)) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            setLIntegral_Ioo_rpow_eq ha_pos.le (by norm_num)]
      _ ≤ ENNReal.ofReal (Real.sqrt (r / ω₀)) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (mul_nonneg zero_le_two hω₀.le) _)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h_le : a ^ (1 / 2 : ℝ) ≤ (r / 2) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow ha_pos.le (min_le_right _ _) (by norm_num)
          rw [show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num]
          calc (2 * ω₀) ^ (-(1 / 2 : ℝ)) * (a ^ (1 / 2 : ℝ) / (1 / 2))
              ≤ (2 * ω₀) ^ (-(1 / 2 : ℝ)) * (2 * (r / 2) ^ (1 / 2 : ℝ)) := by gcongr; linarith
            _ = Real.sqrt (r / ω₀) := by
                rw [Real.sqrt_eq_rpow, Real.rpow_neg (mul_nonneg zero_le_two hω₀.le),
                  Real.mul_rpow (by norm_num) hω₀.le, Real.div_rpow hr_pos.le (by norm_num),
                  Real.div_rpow hr_pos.le hω₀.le]
                have h2sq : (2 : ℝ) ^ (1 / 2 : ℝ) * (2 : ℝ) ^ (1 / 2 : ℝ) = 2 := by
                  rw [← Real.rpow_add (by norm_num), show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
                    Real.rpow_one]
                field_simp [(Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) _).ne',
                  (Real.rpow_pos_of_pos hω₀ _).ne']; nlinarith [h2sq]

private lemma lintegral_piece_large_inv_phi {ψ : ℝ → ℝ} (hψm : Measurable ψ)
    {L ω₀ r : ℝ} (hL_le : L ≤ 2 * Real.pi) (hω₀ : 0 < ω₀) (hr : r ∈ Ioc (0 : ℝ) 1)
    (hlb : ∀ u ∈ Ioo 0 L, 2 * ω₀ * u ≤ ψ u) :
    ∫⁻ u in {u ∈ Ioo 0 L | r * ω₀ < ψ u}, (ENNReal.ofReal (ψ u))⁻¹ ∂volume ≤
      ENNReal.ofReal ((1 + Real.log (4 * Real.pi) + |Real.log r|) / (2 * ω₀)) := by
  set S := {u ∈ Ioo 0 L | r * ω₀ < ψ u}
  have hS_meas : MeasurableSet (S ∩ Ioc 0 (r / 2)) :=
    (measurableSet_Ioo.inter (measurableSet_lt measurable_const hψm)).inter measurableSet_Ioc
  have hsub : S ⊆ (S ∩ Ioc 0 (r / 2)) ∪ Ioo (r / 2) L := fun u hu ↦
    (le_or_gt u (r / 2)).elim (fun hle ↦ Or.inl ⟨hu, ⟨hu.1.1, hle⟩⟩)
      fun hgt ↦ Or.inr ⟨hgt, hu.1.2⟩
  have hrω₀_pos : 0 < r * ω₀ := mul_pos hr.1 hω₀
  have h2ω₀_pos : 0 < 2 * ω₀ := mul_pos zero_lt_two hω₀
  have h1 : ∫⁻ u in S ∩ Ioc 0 (r / 2), (ENNReal.ofReal (ψ u))⁻¹ ∂volume ≤
      ENNReal.ofReal ((2 * ω₀)⁻¹) := by
    calc _ ≤ ∫⁻ _ in S ∩ Ioc 0 (r / 2), ENNReal.ofReal ((r * ω₀)⁻¹) ∂volume :=
          setLIntegral_mono_ae' hS_meas (ae_of_all _ fun u hu ↦ by
            rw [← ENNReal.ofReal_inv_of_pos (hrω₀_pos.trans hu.1.2)]
            exact ENNReal.ofReal_le_ofReal (inv_anti₀ hrω₀_pos hu.1.2.le))
      _ = ENNReal.ofReal ((r * ω₀)⁻¹) * volume (S ∩ Ioc 0 (r / 2)) := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ENNReal.ofReal ((r * ω₀)⁻¹) * volume (Ioc 0 (r / 2)) :=
          mul_le_mul_of_nonneg_left (measure_mono inter_subset_right) zero_le
      _ = ENNReal.ofReal ((2 * ω₀)⁻¹) := by
          rw [Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (inv_nonneg.2 hrω₀_pos.le)]
          congr 1; field_simp [hr.1.ne', hω₀.ne']
  have h2 : ∫⁻ u in Ioo (r / 2) L, (ENNReal.ofReal (ψ u))⁻¹ ∂volume ≤
      ENNReal.ofReal ((Real.log (4 * Real.pi) + |Real.log r|) / (2 * ω₀)) := by
    by_cases hLr : L ≤ r / 2
    · rw [Ioo_eq_empty_of_le hLr, Measure.restrict_empty, lintegral_zero_measure]; exact bot_le
    · push Not at hLr
      calc _ ≤ ∫⁻ u in Ioo (r / 2) L,
            ENNReal.ofReal ((2 * ω₀)⁻¹) * ENNReal.ofReal (u⁻¹) ∂volume := by
            refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun u hu ↦ ?_)
            have hpos : 0 < 2 * ω₀ * u := mul_pos h2ω₀_pos ((half_pos hr.1).trans hu.1)
            rw [← ENNReal.ofReal_inv_of_pos
                (hpos.trans_le (hlb u ⟨(half_pos hr.1).trans hu.1, hu.2⟩)),
              ← ENNReal.ofReal_mul (inv_nonneg.2 h2ω₀_pos.le)]
            exact ENNReal.ofReal_le_ofReal ((inv_anti₀ hpos (hlb u ⟨(half_pos hr.1).trans hu.1,
              hu.2⟩)).trans_eq (mul_inv _ _))
        _ = ENNReal.ofReal ((2 * ω₀)⁻¹) * ENNReal.ofReal (Real.log (L / (r / 2))) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              setLIntegral_Ioo_inv_eq (half_pos hr.1) hLr.le]
        _ ≤ ENNReal.ofReal ((Real.log (4 * Real.pi) + |Real.log r|) / (2 * ω₀)) := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.2 h2ω₀_pos.le)]
            refine ENNReal.ofReal_le_ofReal ?_
            have hdiv_le : L / (r / 2) ≤ (4 * Real.pi) / r := by
              rw [show L / (r / 2) = (2 * L) / r by ring]
              exact div_le_div_of_nonneg_right (by linarith) hr.1.le
            have h1 := Real.log_le_log (div_pos ((half_pos hr.1).trans hLr) (half_pos hr.1)) hdiv_le
            rw [Real.log_div (by positivity) hr.1.ne'] at h1
            rw [show (Real.log (4 * Real.pi) + |Real.log r|) / (2 * ω₀) =
                (2 * ω₀)⁻¹ * (Real.log (4 * Real.pi) + |Real.log r|) by ring]
            refine mul_le_mul_of_nonneg_left (h1.trans ?_) (inv_nonneg.2 h2ω₀_pos.le)
            linarith [abs_of_nonpos (Real.log_nonpos hr.1.le hr.2)]
  refine (lintegral_mono_set hsub).trans ((lintegral_union_le _ _ _).trans ((add_le_add h1 h2).trans
    ?_))
  have hlog4pi : 0 ≤ Real.log (4 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  rw [← ENNReal.ofReal_add (inv_nonneg.2 h2ω₀_pos.le) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

private lemma setLIntegral_phiMinus_pieces {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo 0 (2 * Real.pi))
    {P : ℝ → Prop} (hPm : MeasurableSet {x | P x}) (hpos : ∀ x, P x → 0 < phiMinus x₀ x)
    (F : ℝ → ℝ≥0∞) :
    ∃ x₁' x₁'', 0 < x₁' ∧ x₁' ≤ 2 * Real.pi ∧ 0 < 2 * Real.pi - x₁'' ∧
      2 * Real.pi - x₁'' ≤ 2 * Real.pi ∧
      (∀ u ∈ Ioo 0 x₁', 2 * fputDispersion (x₀ : T) * u ≤ phiMinus x₀ (x₁' - u)) ∧
      (∀ u ∈ Ioo 0 (2 * Real.pi - x₁''),
        2 * fputDispersion (x₀ : T) * u ≤ phiMinus x₀ (x₁'' + u)) ∧
      ∫⁻ x₁ in {x₁ ∈ Ioo 0 (2 * Real.pi) | P x₁}, F x₁ ∂volume ≤
        ∫⁻ u in {u ∈ Ioo 0 x₁' | P (x₁' - u)}, F (x₁' - u) ∂volume +
          ∫⁻ u in {u ∈ Ioo 0 (2 * Real.pi - x₁'') | P (x₁'' + u)}, F (x₁'' + u) ∂volume := by
  obtain ⟨x₁', x₁'', h1, h2, h3, h4, hz1, hz2, hlb1, _, hneg, _, hlb2⟩ :=
    phiMinus_roots_and_lower_bound hx₀
  have hω₀ : fputDispersion (x₀ : T) = Real.sin (x₀ / 2) := fputDispersion_coe_Ioo hx₀
  have hsub : {x₁ ∈ Ioo 0 (2 * Real.pi) | P x₁} ⊆
      {x₁ ∈ Ioo 0 x₁' | P x₁} ∪ {x₁ ∈ Ioo x₁'' (2 * Real.pi) | P x₁} := fun x₁ hx₁ ↦ by
    have hp := hpos x₁ hx₁.2
    rcases lt_or_ge x₁ x₁' with hlt1 | hge1
    · exact Or.inl ⟨⟨hx₁.1.1, hlt1⟩, hx₁.2⟩
    · rcases le_or_gt x₁ x₁'' with hle2 | hgt2
      · exfalso; rcases eq_or_lt_of_le hge1 with rfl | hl
        · linarith [hz1]
        · rcases eq_or_lt_of_le hle2 with rfl | hr2
          · linarith [hz2]
          · exact absurd hp (not_lt.mpr (hneg x₁ ⟨hl, hr2⟩).le)
      · exact Or.inr ⟨⟨hgt2, hx₁.1.2⟩, hx₁.2⟩
  refine ⟨x₁', x₁'', h1, by linarith, sub_pos.mpr h4, by linarith,
    fun u hu ↦ ?_, fun u hu ↦ ?_, ?_⟩
  · rw [hω₀]; exact (hlb1 (x₁' - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).trans_eq' (by ring)
  · rw [hω₀]; exact (hlb2 (x₁'' + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩).trans_eq' (by ring)
  · have hcov1 := setLIntegral_sep_const_sub_Ioo x₁' 0 x₁' P hPm F
    have hcov2 := setLIntegral_sep_add_left_Ioo x₁'' 0 (2 * Real.pi - x₁'') P hPm F
    simp only [sub_self, sub_zero, add_zero, add_sub_cancel] at hcov1 hcov2
    exact (lintegral_mono_set hsub).trans
      ((lintegral_union_le _ _ _).trans_eq (by rw [hcov1, hcov2]))

private lemma setLIntegral_small_phiMinus {x₀ r : ℝ} (hx₀ : x₀ ∈ Ioo 0 (2 * Real.pi))
    (hr : 0 ≤ r) :
    ∫⁻ x₁ in {x₁ ∈ Ioo 0 (2 * Real.pi) |
        0 < phiMinus x₀ x₁ ∧ phiMinus x₀ x₁ ≤ r * fputDispersion (x₀ : T)},
      (ENNReal.ofReal (Real.sqrt (phiMinus x₀ x₁)))⁻¹ ∂volume ≤
      ENNReal.ofReal (2 * Real.sqrt (r / fputDispersion (x₀ : T))) := by
  have hω₀_pos : 0 < fputDispersion (x₀ : T) := (fputDispersion_pos_iff (x₀ : T)).2 (by
    rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem ⟨hx₀.1.le, hx₀.2⟩]; exact hx₀.1)
  have hPm : MeasurableSet
      {x₁ | 0 < phiMinus x₀ x₁ ∧ phiMinus x₀ x₁ ≤ r * fputDispersion (x₀ : T)} :=
    (measurableSet_lt measurable_const (continuous_phiMinus x₀).measurable).inter
      (measurableSet_le (continuous_phiMinus x₀).measurable measurable_const)
  obtain ⟨x₁', x₁'', h1, _, h4, _, hlb1, hlb2, hle⟩ := setLIntegral_phiMinus_pieces hx₀ hPm
    (fun _ h ↦ h.1) (fun x₁ ↦ (ENNReal.ofReal (Real.sqrt (phiMinus x₀ x₁)))⁻¹)
  have hS₁ : ∫⁻ u in {u ∈ Ioo 0 x₁' | 0 < phiMinus x₀ (x₁' - u) ∧
      phiMinus x₀ (x₁' - u) ≤ r * fputDispersion (x₀ : T)},
      (ENNReal.ofReal (Real.sqrt (phiMinus x₀ (x₁' - u))))⁻¹ ∂volume ≤
      ENNReal.ofReal (Real.sqrt (r / fputDispersion (x₀ : T))) := by
    refine (lintegral_mono_set ?_).trans (lintegral_piece_small_phi h1 hω₀_pos hr hlb1)
    rintro u ⟨hu1, _, hu3⟩; exact ⟨hu1, hu3⟩
  have hS₂ : ∫⁻ u in {u ∈ Ioo 0 (2 * Real.pi - x₁'') | 0 < phiMinus x₀ (x₁'' + u) ∧
      phiMinus x₀ (x₁'' + u) ≤ r * fputDispersion (x₀ : T)},
      (ENNReal.ofReal (Real.sqrt (phiMinus x₀ (x₁'' + u))))⁻¹ ∂volume ≤
      ENNReal.ofReal (Real.sqrt (r / fputDispersion (x₀ : T))) := by
    refine (lintegral_mono_set ?_).trans (lintegral_piece_small_phi h4 hω₀_pos hr hlb2)
    rintro u ⟨hu1, _, hu3⟩; exact ⟨hu1, hu3⟩
  refine hle.trans ((add_le_add hS₁ hS₂).trans_eq ?_)
  rw [← ENNReal.ofReal_add (Real.sqrt_nonneg _) (Real.sqrt_nonneg _), ← two_mul]

private lemma setLIntegral_large_inv_phiMinus {x₀ r : ℝ} (hx₀ : x₀ ∈ Ioo 0 (2 * Real.pi))
    (hr : r ∈ Ioc (0 : ℝ) 1) :
    ∫⁻ x₁ in {x₁ ∈ Ioo 0 (2 * Real.pi) | r * fputDispersion (x₀ : T) < phiMinus x₀ x₁},
      (ENNReal.ofReal (phiMinus x₀ x₁))⁻¹ ∂volume ≤
      ENNReal.ofReal ((1 + Real.log (4 * Real.pi) + |Real.log r|) / fputDispersion (x₀ : T)) := by
  have hω₀_pos : 0 < fputDispersion (x₀ : T) := (fputDispersion_pos_iff (x₀ : T)).2 (by
    rw [← toIcoTwoPi_pos_iff, toIcoTwoPi_coe_of_mem ⟨hx₀.1.le, hx₀.2⟩]; exact hx₀.1)
  have hφm : Measurable (phiMinus x₀) := (continuous_phiMinus x₀).measurable
  obtain ⟨x₁', x₁'', _, h1le, _, h4le, hlb1, hlb2, hle⟩ := setLIntegral_phiMinus_pieces hx₀
    (measurableSet_lt measurable_const hφm) (fun _ h ↦ (mul_pos hr.1 hω₀_pos).trans h)
    (fun x₁ ↦ (ENNReal.ofReal (phiMinus x₀ x₁))⁻¹)
  have hS₁ := lintegral_piece_large_inv_phi (hφm.comp (measurable_const.sub measurable_id))
    h1le hω₀_pos hr hlb1
  have hS₂ := lintegral_piece_large_inv_phi (hφm.comp (measurable_const.add measurable_id))
    h4le hω₀_pos hr hlb2
  refine hle.trans ((add_le_add hS₁ hS₂).trans ?_)
  have hlog4pi : 0 ≤ Real.log (4 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by field_simp [hω₀_pos.ne']; ring))

private lemma lintegral_enorm_sq_Lp (u : Lp ℝ 2 brillouinMeasure) :
    (∫⁻ ξ, ‖(u : T → ℝ) ξ‖ₑ ^ (2 : ℝ) ∂brillouinMeasure) ^ (1 / 2 : ℝ) = ENNReal.ofReal ‖u‖ := by
  have h1 := eLpNorm_eq_eLpNorm' (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)
    (Lp.aestronglyMeasurable u)
  rw [ofReal_norm, Lp.eNorm_def, h1, eLpNorm'_eq_lintegral_eNorm]
  simp only [ENNReal.toReal_ofNat, one_div]

/-- Cutoff $L^\infty + L^2(\mathbb{T})$ bound for `fputLinearizedK1`, together with integrability
at every wavenumber $\xi_0 \in \mathbb{T}$. -/
theorem exists_fputLinearizedK1_split_bound {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Lp ℝ 2 brillouinMeasure) {M r : ℝ},
      0 ≤ M → (∀ᵐ ξ ∂brillouinMeasure, |(u : AddCircle (2 * Real.pi) → ℝ) ξ| ≤ M) →
      r ∈ Ioc (0 : ℝ) 1 → ∀ ξ₀ : AddCircle (2 * Real.pi),
        Integrable (fun ξ₂ ↦ (fputDispersion ξ₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) *
            fputDispersion ξ₂ * fputDispersion (fputFourthFreq ξ₀ ξ₂) /
            Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) *
          (rayleighJeans fputDispersion β γ ξ₂ *
            rayleighJeans fputDispersion β γ (fputFourthFreq ξ₀ ξ₂)) *
          (u : AddCircle (2 * Real.pi) → ℝ) (fputResonantMap ξ₀ ξ₂)) brillouinMeasure ∧
        |fputLinearizedK1 β γ u ξ₀| ≤
          C * fputDispersion ξ₀ ^ (3 / 2 : ℝ) *
            (Real.sqrt r * M +
              Real.sqrt (1 + Real.log (4 * Real.pi) + |Real.log r|) * ‖u‖) := by
  obtain ⟨_, Cf, hcf, hle, hb⟩ := exists_bounds_rayleighJeans_fput hpos
  have hCf : 0 < Cf := hcf.trans_le hle
  refine ⟨32 * Cf ^ 2, by positivity, fun u M r hM hae_M hr ξ₀ ↦ ?_⟩
  by_cases h₀ : ξ₀ = 0
  · subst h₀
    have h0 : (fun ξ₂ ↦ (fputDispersion 0 * fputDispersion (fputResonantMap 0 ξ₂) *
        fputDispersion ξ₂ * fputDispersion (fputFourthFreq 0 ξ₂) /
        Real.sqrt (fputDenominatorPlus 0 ξ₂)) * (rayleighJeans fputDispersion β γ ξ₂ *
        rayleighJeans fputDispersion β γ (fputFourthFreq 0 ξ₂)) *
        (u : T → ℝ) (fputResonantMap 0 ξ₂)) = 0 := by ext ξ₂; simp
    refine ⟨h0 ▸ integrable_zero _ _ _, ?_⟩
    rw [fputLinearizedK1_def]; dsimp only
    rw [h0, Pi.zero_def, integral_zero, abs_zero, fputDispersion_zero,
      Real.zero_rpow (by norm_num)]; positivity
  · set ω₀ := fputDispersion ξ₀; have hω₀ : 0 < ω₀ := (fputDispersion_pos_iff ξ₀).2 h₀
    set x₀ := toIcoTwoPi ξ₀
    have hx₀ : x₀ ∈ Ioo 0 (2 * Real.pi) := ⟨(toIcoTwoPi_pos_iff ξ₀).2 h₀, toIcoTwoPi_lt_two_pi ξ₀⟩
    have hx₀_coe : (x₀ : T) = ξ₀ := coe_toIcoTwoPi ξ₀
    let F : T → ℝ := fun ξ₂ ↦ fputResonantWeight ξ₀ ξ₂ * (rayleighJeans fputDispersion β γ ξ₂ *
      rayleighJeans fputDispersion β γ (fputFourthFreq ξ₀ ξ₂)) *
      (u : T → ℝ) (fputResonantMap ξ₀ ξ₂)
    have hf_m := (rayleighJeans_fput_continuous hpos).measurable
    have h3_m : Measurable (fputFourthFreq ξ₀) :=
      (show fputFourthFreq ξ₀ = fun ξ₂ ↦ ξ₀ + fputResonantMap ξ₀ ξ₂ - ξ₂ from
        funext (fputFourthFreq_def ξ₀)) ▸
        ((measurable_const.add (measurable_fputResonantMap_fst ξ₀)).sub measurable_id)
    have hFm : AEStronglyMeasurable F brillouinMeasure :=
      ((measurable_fputResonantWeight_fst ξ₀).mul
        (hf_m.mul (hf_m.comp h3_m))).aestronglyMeasurable.mul
        ((Lp.aestronglyMeasurable u).comp_quasiMeasurePreserving
          (quasiMeasurePreserving_fputResonantMap_fst h₀))
    let G : T → ℝ≥0∞ := fun ξ ↦ ‖(u : T → ℝ) ξ‖ₑ
    have hpt : ∀ ξ₂, ‖F ξ₂‖ₑ ≤ ENNReal.ofReal (Cf ^ 2) *
        (ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) * G (fputResonantMap ξ₀ ξ₂)) := fun ξ₂ ↦ by
      dsimp only [F, G]
      rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
        ← ENNReal.ofReal_mul (fputResonantWeight_nonneg ξ₀ ξ₂), ← ENNReal.ofReal_mul (sq_nonneg Cf)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hf2 := hb ξ₂; have hf3 := hb (fputFourthFreq ξ₀ ξ₂)
      have hnn2 := (hcf.trans_le hf2.1).le; have hnn3 := (hcf.trans_le hf3.1).le
      rw [abs_mul, abs_mul, abs_of_nonneg (fputResonantWeight_nonneg ξ₀ ξ₂),
        abs_of_nonneg (mul_nonneg hnn2 hnn3)]
      have hprod : rayleighJeans fputDispersion β γ ξ₂ *
          rayleighJeans fputDispersion β γ (fputFourthFreq ξ₀ ξ₂) ≤ Cf ^ 2 :=
        (mul_le_mul hf2.2 hf3.2 hnn3 hCf.le).trans_eq (sq Cf).symm
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod
        (fputResonantWeight_nonneg ξ₀ ξ₂)) (abs_nonneg _)).trans_eq (by ring)
    have hcov := fputK1_lintegral_le_setLIntegral_phiMinus G hx₀; rw [hx₀_coe] at hcov
    set S_pos := {x₁ ∈ Ioo 0 (2 * Real.pi) | 0 < phiMinus x₀ x₁}
    set S_sm := {x₁ ∈ Ioo 0 (2 * Real.pi) | 0 < phiMinus x₀ x₁ ∧ phiMinus x₀ x₁ ≤ r * ω₀}
    set S_lg := {x₁ ∈ Ioo 0 (2 * Real.pi) | r * ω₀ < phiMinus x₀ x₁}
    have hsub_pos : S_pos ⊆ S_sm ∪ S_lg := fun x₁ hx₁ ↦ (le_or_gt (phiMinus x₀ x₁) (r * ω₀)).elim
      (fun h ↦ Or.inl ⟨hx₁.1, hx₁.2, h⟩) fun h ↦ Or.inr ⟨hx₁.1, h⟩
    have hae_Ioo : ∀ᵐ x₁ : ℝ ∂volume.restrict (Ioo 0 (2 * Real.pi)),
        G (x₁ : T) ≤ ENNReal.ofReal M :=
      (measurePreserving_coe_Ioo.quasiMeasurePreserving.ae hae_M).mono fun x₁ hx₁ ↦ by
        simpa [G, Real.eNorm_eq_ofReal_abs] using ENNReal.ofReal_le_ofReal hx₁
    have hae_sm : ∀ᵐ x₁ : ℝ ∂volume.restrict S_sm, G (x₁ : T) ≤ ENNReal.ofReal M :=
      hae_Ioo.filter_mono
        (ae_mono (Measure.restrict_mono (sep_subset (Ioo 0 (2 * Real.pi)) _) le_rfl))
    have hsm : ∫⁻ x₁ in S_sm, G (x₁ : T) / ENNReal.ofReal (Real.sqrt (phiMinus x₀ x₁)) ∂volume ≤
        ENNReal.ofReal (2 * M * Real.sqrt (r / ω₀)) := by
      calc _ ≤ ∫⁻ x₁ in S_sm, ENNReal.ofReal M *
              (ENNReal.ofReal (Real.sqrt (phiMinus x₀ x₁)))⁻¹ ∂volume :=
            lintegral_mono_ae (hae_sm.mono fun x₁ hx₁ ↦ by
              rw [ENNReal.div_eq_inv_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hx₁ zero_le)
        _ = ENNReal.ofReal M * ∫⁻ x₁ in S_sm,
              (ENNReal.ofReal (Real.sqrt (phiMinus x₀ x₁)))⁻¹ ∂volume :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal M * ENNReal.ofReal (2 * Real.sqrt (r / ω₀)) :=
            mul_le_mul_of_nonneg_left
              (by simpa only [hx₀_coe] using setLIntegral_small_phiMinus hx₀ hr.1.le) zero_le
        _ = ENNReal.ofReal (2 * M * Real.sqrt (r / ω₀)) := by
            rw [← ENNReal.ofReal_mul hM]; congr 1; ring
    have hS_lg_m : MeasurableSet S_lg :=
      measurableSet_Ioo.inter
        (measurableSet_lt measurable_const (continuous_phiMinus x₀).measurable)
    have hf1_m : AEMeasurable (fun x₁ : ℝ ↦ G (x₁ : T)) (volume.restrict S_lg) :=
      ((Lp.aestronglyMeasurable u).eNorm.comp_quasiMeasurePreserving
        measurePreserving_coe_Ioo.quasiMeasurePreserving).mono_measure
        (Measure.restrict_mono (sep_subset _ _) le_rfl)
    have hf2_m : AEMeasurable (fun x₁ : ℝ ↦ (ENNReal.ofReal (Real.sqrt (phiMinus x₀ x₁)))⁻¹)
        (volume.restrict S_lg) := (ENNReal.measurable_ofReal.comp
      (Real.continuous_sqrt.measurable.comp (continuous_phiMinus x₀).measurable)).inv.aemeasurable
    have h_u2 : (∫⁻ x₁ in S_lg, G (x₁ : T) ^ (2 : ℝ) ∂volume) ^ (1 / 2 : ℝ) ≤
        ENNReal.ofReal ‖u‖ := by
      have hfull : ∫⁻ x₁ in Ioo 0 (2 * Real.pi), G (x₁ : T) ^ (2 : ℝ) ∂volume =
          ∫⁻ ξ, G ξ ^ (2 : ℝ) ∂brillouinMeasure := by
        rw [lintegral_brillouinMeasure_eq_setLIntegral_Ioo (fun ξ ↦ G ξ ^ (2 : ℝ)) 0, zero_add]
      exact (ENNReal.rpow_le_rpow ((lintegral_mono_set (sep_subset _ _)).trans_eq hfull)
        (by norm_num)).trans_eq (lintegral_enorm_sq_Lp u)
    set Llog := 1 + Real.log (4 * Real.pi) + |Real.log r|
    have hLlog : 0 ≤ Llog := by
      have : 0 ≤ Real.log (4 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
      positivity
    have h_phi2 : (∫⁻ x₁ in S_lg, ((ENNReal.ofReal (Real.sqrt (phiMinus x₀ x₁)))⁻¹) ^ (2 : ℝ)
          ∂volume) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (Real.sqrt (Llog / ω₀)) := by
      have hae_eq : ∀ᵐ x₁ ∂volume.restrict S_lg,
          ((ENNReal.ofReal (Real.sqrt (phiMinus x₀ x₁)))⁻¹) ^ (2 : ℝ) =
            (ENNReal.ofReal (phiMinus x₀ x₁))⁻¹ :=
        (ae_restrict_mem hS_lg_m).mono fun x₁ hx₁ ↦ by
          rw [ENNReal.inv_rpow, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
            ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
            Real.sq_sqrt ((mul_pos hr.1 hω₀).trans hx₁.2).le]
      refine (ENNReal.rpow_le_rpow ((lintegral_congr_ae hae_eq).trans_le
        (by simpa only [hx₀_coe] using setLIntegral_large_inv_phiMinus hx₀ hr))
        (by norm_num)).trans_eq ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (div_nonneg hLlog hω₀.le) (by norm_num),
        ← Real.sqrt_eq_rpow]
    have hlg : ∫⁻ x₁ in S_lg, G (x₁ : T) / ENNReal.ofReal (Real.sqrt (phiMinus x₀ x₁)) ∂volume ≤
        ENNReal.ofReal (Real.sqrt (Llog / ω₀) * ‖u‖) := by
      rw [show (fun x₁ : ℝ ↦ G (x₁ : T) / ENNReal.ofReal (Real.sqrt (phiMinus x₀ x₁))) =
          (fun x₁ : ℝ ↦ G (x₁ : T)) *
            (fun x₁ : ℝ ↦ (ENNReal.ofReal (Real.sqrt (phiMinus x₀ x₁)))⁻¹) from
        funext fun x₁ ↦ by simp only [Pi.mul_apply, ENNReal.div_eq_inv_mul, mul_comm]]
      refine (ENNReal.lintegral_mul_le_Lp_mul_Lq (volume.restrict S_lg)
        (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ : (2 : ℝ).HolderConjugate 2)
        hf1_m hf2_m).trans ((mul_le_mul' h_u2 h_phi2).trans_eq ?_)
      rw [← ENNReal.ofReal_mul (norm_nonneg _), mul_comm ‖u‖]
    set B := 32 * Cf ^ 2 * ω₀ ^ (3 / 2 : ℝ) * (Real.sqrt r * M + Real.sqrt Llog * ‖u‖)
    have hB_nn : 0 ≤ B := by positivity
    have hB_le : Cf ^ 2 * (16 * ω₀ ^ 2 *
        (2 * M * Real.sqrt (r / ω₀) + Real.sqrt (Llog / ω₀) * ‖u‖)) ≤ B := by
      rw [Real.sqrt_div hr.1.le, Real.sqrt_div hLlog]
      have hpow : ω₀ ^ 2 / Real.sqrt ω₀ = ω₀ ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ω₀ 2, ← Real.rpow_sub hω₀]; norm_num
      calc Cf ^ 2 * (16 * ω₀ ^ 2 * (2 * M * (Real.sqrt r / Real.sqrt ω₀) +
              Real.sqrt Llog / Real.sqrt ω₀ * ‖u‖))
          = 16 * Cf ^ 2 * (ω₀ ^ 2 / Real.sqrt ω₀) *
              (2 * M * Real.sqrt r + Real.sqrt Llog * ‖u‖) := by ring
        _ = 16 * Cf ^ 2 * ω₀ ^ (3 / 2 : ℝ) * (2 * M * Real.sqrt r + Real.sqrt Llog * ‖u‖) := by
            rw [hpow]
        _ ≤ 16 * Cf ^ 2 * ω₀ ^ (3 / 2 : ℝ) * (2 * (Real.sqrt r * M + Real.sqrt Llog * ‖u‖)) :=
            mul_le_mul_of_nonneg_left
              (by nlinarith [Real.sqrt_nonneg Llog, norm_nonneg u]) (by positivity)
        _ = B := by ring
    have hint_enorm : ∫⁻ ξ₂, ‖F ξ₂‖ₑ ∂brillouinMeasure ≤ ENNReal.ofReal B := by
      refine (lintegral_mono hpt).trans ?_
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_of_nonneg_left (hcov.trans (mul_le_mul_of_nonneg_left
        ((lintegral_mono_set hsub_pos).trans
          ((lintegral_union_le _ _ _).trans (add_le_add hsm hlg)))
        zero_le)) zero_le).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg Cf)]
      exact ENNReal.ofReal_le_ofReal hB_le
    have heqF : F = fun ξ₂ ↦ (ω₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) *
        fputDispersion ξ₂ * fputDispersion (fputFourthFreq ξ₀ ξ₂) /
        Real.sqrt (fputDenominatorPlus ξ₀ ξ₂)) * (rayleighJeans fputDispersion β γ ξ₂ *
        rayleighJeans fputDispersion β γ (fputFourthFreq ξ₀ ξ₂)) *
        (u : T → ℝ) (fputResonantMap ξ₀ ξ₂) := by
      ext ξ₂; dsimp only [F]; rw [fputResonantWeight_def]
    refine ⟨heqF ▸ ⟨hFm, lt_of_le_of_lt hint_enorm ENNReal.ofReal_lt_top⟩, ?_⟩
    rw [fputLinearizedK1_def]; dsimp only
    rw [← heqF, ← ENNReal.ofReal_le_ofReal_iff hB_nn, ← Real.eNorm_eq_ofReal_abs]
    exact (eNorm_integral_le_lintegral_eNorm F).trans hint_enorm

end KernelK1Bounds

/-! ### 2. $L^2(\mathbb{T}) \to L^\infty(\mathbb{T})$ Logarithmic and Power Bounds for $K_2$ -/

section KernelK2Bounds

private lemma brillouinMeasure_disp_le {r : ℝ} (hr : 0 ≤ r) :
    brillouinMeasure {ξ : T | fputDispersion ξ ≤ r} ≤ ENNReal.ofReal (2 * Real.pi * r) := by
  have hm : MeasurableSet {ξ : T | fputDispersion ξ ≤ r} :=
    measurableSet_le measurable_fputDispersion measurable_const
  rw [← measurePreserving_coe_Ioo.measure_preimage hm.nullMeasurableSet,
    Measure.restrict_apply (QuotientAddGroup.continuous_mk.measurable hm)]
  have hsub : ((↑) : ℝ → T) ⁻¹' {ξ : T | fputDispersion ξ ≤ r} ∩ Ioo 0 (2 * Real.pi) ⊆
      Ioc 0 (Real.pi * r) ∪ Ico (2 * Real.pi - Real.pi * r) (2 * Real.pi) := fun x ⟨hx1, hx2⟩ ↦ by
    have hsin : Real.sin (x / 2) ≤ r := by
      have h := hx1; simp only [mem_preimage, Set.mem_ofPred_eq] at h
      rwa [fputDispersion_coe_Ioo hx2] at h
    rcases le_or_gt x Real.pi with hle | hgt
    · refine Or.inl ⟨hx2.1, ?_⟩
      have h1 := mul_le_mul_of_nonneg_left ((Real.mul_le_sin (by linarith [hx2.1])
        (by linarith)).trans hsin) Real.pi_pos.le
      rwa [show Real.pi * (2 / Real.pi * (x / 2)) = x by field_simp [Real.pi_pos.ne']] at h1
    · refine Or.inr ⟨?_, hx2.2⟩
      have hsin' : Real.sin ((2 * Real.pi - x) / 2) ≤ r := by
        rwa [show (2 * Real.pi - x) / 2 = Real.pi - x / 2 by ring, Real.sin_pi_sub]
      have h1 := mul_le_mul_of_nonneg_left ((Real.mul_le_sin (by linarith [hx2.2])
        (by linarith)).trans hsin') Real.pi_pos.le
      rw [show Real.pi * (2 / Real.pi * ((2 * Real.pi - x) / 2)) = 2 * Real.pi - x by
        field_simp [Real.pi_pos.ne']] at h1
      linarith
  refine (measure_mono hsub).trans ((measure_union_le _ _).trans ?_)
  rw [Real.volume_Ioc, Real.volume_Ico, sub_zero, sub_sub_cancel,
    ← ENNReal.ofReal_add (mul_nonneg Real.pi_pos.le hr) (mul_nonneg Real.pi_pos.le hr), ← two_mul]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

private lemma lintegral_inv_fputDispersion_gt {ω₀ : ℝ} (hω₀ : 0 < ω₀) (hω₀_le : ω₀ ≤ 1) :
    ∫⁻ ξ₂ in {ξ₂ : T | ω₀ < fputDispersion ξ₂}, ENNReal.ofReal (fputDispersion ξ₂)⁻¹
      ∂brillouinMeasure ≤ ENNReal.ofReal (2 * Real.pi * Real.log (2 / ω₀)) := by
  set S := {ξ₂ : T | ω₀ < fputDispersion ξ₂}
  have hS : MeasurableSet S := measurableSet_lt measurable_const measurable_fputDispersion
  rw [← lintegral_indicator hS, lintegral_brillouinMeasure_eq_setLIntegral_Ioo _ 0, zero_add]
  have hsplit : Ioo 0 (2 * Real.pi) ⊆ Ioo 0 Real.pi ∪ ({Real.pi} ∪ Ioo Real.pi (2 * Real.pi)) :=
    fun x hx ↦ by
      rcases lt_trichotomy x Real.pi with h1 | rfl | h2
      exacts [Or.inl ⟨hx.1, h1⟩, Or.inr (Or.inl rfl), Or.inr (Or.inr ⟨h2, hx.2⟩)]
  have hlog_nn : 0 ≤ Real.log (2 / ω₀) := Real.log_nonneg (by rw [le_div_iff₀ hω₀]; linarith)
  have hhalf : ∫⁻ x in Ioo 0 Real.pi, S.indicator (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ)⁻¹)
      (x : T) ∂volume ≤ ENNReal.ofReal (Real.pi * Real.log (2 / ω₀)) := by
    by_cases hpi : Real.pi ≤ 2 * ω₀
    · refine le_trans ((setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_).trans
        lintegral_zero).le bot_le
      have hnot : (x : T) ∉ S := by
        simp only [S, Set.mem_ofPred_eq, not_lt]
        rw [fputDispersion_coe_Ioo ⟨hx.1, hx.2.trans (by linarith [Real.pi_pos])⟩]
        exact (Real.sin_le (by linarith [hx.1])).trans (by linarith [hx.2])
      simp [hnot]
    · push Not at hpi
      calc _ ≤ ∫⁻ x in Ioo (2 * ω₀) Real.pi, ENNReal.ofReal Real.pi * ENNReal.ofReal x⁻¹
              ∂volume := by
            rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
            refine lintegral_mono fun x ↦ ?_
            by_cases hx : x ∈ Ioo 0 Real.pi
            · rw [indicator_of_mem hx]
              by_cases hxS : (x : T) ∈ S
              · have hx2pi : x ∈ Ioo 0 (2 * Real.pi) :=
                  ⟨hx.1, hx.2.trans (by linarith [Real.pi_pos])⟩
                have hsin_gt : ω₀ < Real.sin (x / 2) := by
                  simpa [S, fputDispersion_coe_Ioo hx2pi] using hxS
                have hx_gt : 2 * ω₀ < x :=
                  by linarith [Real.sin_le (by linarith [hx.1] : 0 ≤ x / 2)]
                rw [indicator_of_mem hxS,
                  indicator_of_mem (⟨hx_gt, hx.2⟩ : x ∈ Ioo (2 * ω₀) Real.pi),
                  fputDispersion_coe_Ioo hx2pi, ← ENNReal.ofReal_mul Real.pi_pos.le]
                refine ENNReal.ofReal_le_ofReal ?_
                have hlb := Real.mul_le_sin (x := x / 2) (by linarith [hx.1]) (by linarith [hx.2])
                rw [show (2 / Real.pi) * (x / 2) = x / Real.pi by
                  field_simp [Real.pi_pos.ne']] at hlb
                have hsin_pos : 0 < Real.sin (x / 2) := hω₀.trans hsin_gt
                rw [inv_le_iff_one_le_mul₀ hsin_pos]
                calc (1 : ℝ) = x⁻¹ * x := (inv_mul_cancel₀ hx.1.ne').symm
                  _ = (Real.pi * x⁻¹) * (x / Real.pi) := by field_simp [Real.pi_pos.ne']
                  _ ≤ (Real.pi * x⁻¹) * Real.sin (x / 2) :=
                      mul_le_mul_of_nonneg_left hlb
                        (mul_nonneg Real.pi_pos.le (inv_nonneg.2 hx.1.le))
              · rw [indicator_of_notMem hxS]; exact zero_le
            · rw [indicator_of_notMem hx]; exact zero_le
        _ = ENNReal.ofReal Real.pi * ENNReal.ofReal (Real.log (Real.pi / (2 * ω₀))) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              setLIntegral_Ioo_inv_eq (mul_pos zero_lt_two hω₀) hpi.le]
        _ ≤ ENNReal.ofReal (Real.pi * Real.log (2 / ω₀)) := by
            rw [← ENNReal.ofReal_mul Real.pi_pos.le]
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
              (Real.log_le_log (div_pos Real.pi_pos (mul_pos zero_lt_two hω₀)) ?_)
              Real.pi_pos.le)
            rw [div_le_div_iff₀ (mul_pos zero_lt_two hω₀) hω₀]; nlinarith [Real.pi_lt_four]
  have href : ∫⁻ x in Ioo Real.pi (2 * Real.pi),
      S.indicator (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ)⁻¹) (x : T) ∂volume =
      ∫⁻ x in Ioo 0 Real.pi,
        S.indicator (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ)⁻¹) (x : T) ∂volume := by
    have hsub := setLIntegral_const_sub_Ioo (2 * Real.pi) 0 Real.pi
      (fun x ↦ S.indicator (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ)⁻¹) (x : T))
    rw [show 2 * Real.pi - Real.pi = Real.pi by ring, sub_zero] at hsub; rw [← hsub]
    refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
    rw [show ((2 * Real.pi - x : ℝ) : T) = -(x : T) by
      rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub]]
    dsimp only [S]
    simp only [indicator_apply, Set.mem_ofPred_eq, fputDispersion_neg]
  have hright : ∫⁻ x in ({Real.pi} : Set ℝ) ∪ Ioo Real.pi (2 * Real.pi),
      S.indicator (fun ξ ↦ ENNReal.ofReal (fputDispersion ξ)⁻¹) (x : T) ∂volume ≤
      ENNReal.ofReal (Real.pi * Real.log (2 / ω₀)) :=
    (lintegral_union_le _ _ _).trans (by
      rw [Measure.restrict_singleton', lintegral_zero_measure, zero_add, href]; exact hhalf)
  refine (lintegral_mono_set hsplit).trans ((lintegral_union_le _ _ _).trans ?_)
  refine (add_le_add hhalf hright).trans ?_
  rw [← ENNReal.ofReal_add (mul_nonneg Real.pi_pos.le hlog_nn) (mul_nonneg Real.pi_pos.le hlog_nn)]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

private lemma lintegral_fputResonantWeight_sq_le {ξ₀ : T} (h₀ : ξ₀ ≠ 0) :
    ∫⁻ ξ₂, ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂ ^ 2) ∂brillouinMeasure ≤
      ENNReal.ofReal (8 * Real.pi * fputDispersion ξ₀ ^ 3 *
        (1 + Real.log (2 / fputDispersion ξ₀))) := by
  set ω₀ := fputDispersion ξ₀
  have hω₀ : 0 < ω₀ := (fputDispersion_pos_iff ξ₀).2 h₀
  have hω₀_le : ω₀ ≤ 1 := fputDispersion_le_one ξ₀
  have hlog_nn : 0 ≤ Real.log (2 / ω₀) := Real.log_nonneg (by rw [le_div_iff₀ hω₀]; linarith)
  set S₁ := {ξ₂ : T | fputDispersion ξ₂ ≤ ω₀}; set S₂ := {ξ₂ : T | ω₀ < fputDispersion ξ₂}
  have hS₁ : MeasurableSet S₁ := measurableSet_le measurable_fputDispersion measurable_const
  have hS₂ : MeasurableSet S₂ := measurableSet_lt measurable_const measurable_fputDispersion
  have hI₁ : ∫⁻ ξ₂ in S₁, ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂ ^ 2) ∂brillouinMeasure ≤
      ENNReal.ofReal ((Real.pi / 2) * ω₀ ^ 3) := by
    have hpt₁ : ∀ ξ₂ ∈ S₁, fputResonantWeight ξ₀ ξ₂ ^ 2 ≤ (1 / 4 : ℝ) * ω₀ ^ 2 := fun ξ₂ hξ₂ ↦ by
      have hle : fputResonantWeight ξ₀ ξ₂ ≤ (1 / 2 : ℝ) * ω₀ := by
        by_cases h₂ : ξ₂ = 0
        · subst h₂
          rw [fputResonantWeight_def, fputDispersion_zero, mul_zero, zero_mul, zero_div]
          linarith
        · have hω₂ : 0 < fputDispersion ξ₂ := (fputDispersion_pos_iff ξ₂).2 h₂
          have hden := two_mul_sqrt_disp_le_sqrt_fputDenominatorPlus ξ₀ ξ₂
          have hrt_pos : 0 < Real.sqrt (ω₀ * fputDispersion ξ₂) :=
            Real.sqrt_pos.2 (mul_pos hω₀ hω₂)
          have h1 : fputResonantWeight ξ₀ ξ₂ ≤ (ω₀ * fputDispersion ξ₂) /
              (2 * Real.sqrt (ω₀ * fputDispersion ξ₂)) := by
            rw [fputResonantWeight_def]
            have h13 : fputDispersion (fputResonantMap ξ₀ ξ₂) *
                fputDispersion (fputFourthFreq ξ₀ ξ₂) ≤ 1 :=
              (mul_le_mul (fputDispersion_le_one _) (fputDispersion_le_one _)
                (fputDispersion_nonneg _) zero_le_one).trans_eq (one_mul 1)
            have hnum : ω₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
                fputDispersion (fputFourthFreq ξ₀ ξ₂) ≤ ω₀ * fputDispersion ξ₂ := by
              rw [show ω₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
                  fputDispersion (fputFourthFreq ξ₀ ξ₂) = (ω₀ * fputDispersion ξ₂) *
                  (fputDispersion (fputResonantMap ξ₀ ξ₂) *
                    fputDispersion (fputFourthFreq ξ₀ ξ₂)) by ring]
              exact (mul_le_mul_of_nonneg_left h13 (mul_nonneg hω₀.le hω₂.le)).trans_eq (mul_one _)
            exact (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)).trans
              (div_le_div_of_nonneg_left (mul_nonneg hω₀.le hω₂.le) (by positivity) hden)
          have h2 : (ω₀ * fputDispersion ξ₂) / (2 * Real.sqrt (ω₀ * fputDispersion ξ₂)) =
              (1 / 2 : ℝ) * Real.sqrt (ω₀ * fputDispersion ξ₂) := by
            nth_rw 1 [← Real.mul_self_sqrt (mul_nonneg hω₀.le hω₂.le)]
            field_simp [hrt_pos.ne']
          have h3 : Real.sqrt (ω₀ * fputDispersion ξ₂) ≤ ω₀ := by
            simpa [← sq, Real.sqrt_sq hω₀.le] using
              Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hξ₂ hω₀.le)
          linarith
      nlinarith [fputResonantWeight_nonneg ξ₀ ξ₂]
    calc _ ≤ ∫⁻ _ in S₁, ENNReal.ofReal ((1 / 4 : ℝ) * ω₀ ^ 2) ∂brillouinMeasure :=
          setLIntegral_mono_ae' hS₁
            (ae_of_all _ fun ξ₂ hξ₂ ↦ ENNReal.ofReal_le_ofReal (hpt₁ ξ₂ hξ₂))
      _ = ENNReal.ofReal ((1 / 4 : ℝ) * ω₀ ^ 2) * brillouinMeasure S₁ := by
          rw [setLIntegral_const, mul_comm]
      _ ≤ ENNReal.ofReal ((1 / 4 : ℝ) * ω₀ ^ 2) * ENNReal.ofReal (2 * Real.pi * ω₀) :=
          mul_le_mul_of_nonneg_left (brillouinMeasure_disp_le hω₀.le) zero_le
      _ = ENNReal.ofReal ((Real.pi / 2) * ω₀ ^ 3) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hI₂ : ∫⁻ ξ₂ in S₂, ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂ ^ 2) ∂brillouinMeasure ≤
      ENNReal.ofReal (8 * Real.pi * ω₀ ^ 3 * Real.log (2 / ω₀)) := by
    have hpt₂ : ∀ ξ₂ ∈ S₂, fputResonantWeight ξ₀ ξ₂ ^ 2 ≤ 4 * ω₀ ^ 3 * (fputDispersion ξ₂)⁻¹ :=
      fun ξ₂ hξ₂ ↦ by
        have hω₂ : 0 < fputDispersion ξ₂ := hω₀.trans hξ₂
        have h1 := fputDispersion_triple_le ξ₀ ξ₂
        have hden := two_mul_sqrt_disp_le_sqrt_fputDenominatorPlus ξ₀ ξ₂
        have hrt_pos : 0 < Real.sqrt (ω₀ * fputDispersion ξ₂) := Real.sqrt_pos.2 (mul_pos hω₀ hω₂)
        have hw_le : fputResonantWeight ξ₀ ξ₂ ≤
            2 * ω₀ ^ 2 / Real.sqrt (ω₀ * fputDispersion ξ₂) := by
          rw [fputResonantWeight_def]
          have hnum : ω₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
              fputDispersion (fputFourthFreq ξ₀ ξ₂) ≤ 4 * ω₀ ^ 2 := by
            have := mul_le_mul_of_nonneg_left h1 hω₀.le
            linarith [show ω₀ * (fputDispersion (fputResonantMap ξ₀ ξ₂) * fputDispersion ξ₂ *
              fputDispersion (fputFourthFreq ξ₀ ξ₂)) = ω₀ * fputDispersion (fputResonantMap ξ₀ ξ₂) *
              fputDispersion ξ₂ * fputDispersion (fputFourthFreq ξ₀ ξ₂) by ring]
          refine (div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)).trans
            ((div_le_div_of_nonneg_left (by positivity) (by positivity) hden).trans_eq ?_)
          ring
        have hsq := pow_le_pow_left₀ (fputResonantWeight_nonneg ξ₀ ξ₂) hw_le 2
        refine hsq.trans_eq ?_
        rw [div_pow, Real.sq_sqrt (mul_nonneg hω₀.le hω₂.le)]
        field_simp [hω₀.ne', hω₂.ne']; ring
    calc _ ≤ ∫⁻ ξ₂ in S₂, ENNReal.ofReal (4 * ω₀ ^ 3) * ENNReal.ofReal (fputDispersion ξ₂)⁻¹
            ∂brillouinMeasure := setLIntegral_mono_ae' hS₂ (ae_of_all _ fun ξ₂ hξ₂ ↦ by
          rw [← ENNReal.ofReal_mul (by positivity)]; exact ENNReal.ofReal_le_ofReal (hpt₂ ξ₂ hξ₂))
      _ = ENNReal.ofReal (4 * ω₀ ^ 3) *
            ∫⁻ ξ₂ in S₂, ENNReal.ofReal (fputDispersion ξ₂)⁻¹ ∂brillouinMeasure :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (4 * ω₀ ^ 3) * ENNReal.ofReal (2 * Real.pi * Real.log (2 / ω₀)) :=
          mul_le_mul_of_nonneg_left (lintegral_inv_fputDispersion_gt hω₀ hω₀_le) zero_le
      _ = ENNReal.ofReal (8 * Real.pi * ω₀ ^ 3 * Real.log (2 / ω₀)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hsub_u : (univ : Set T) ⊆ S₁ ∪ S₂ := fun ξ _ ↦ le_or_gt (fputDispersion ξ) ω₀
  refine ((setLIntegral_univ _).symm.trans_le ((lintegral_mono_set hsub_u).trans
    ((lintegral_union_le _ _ _).trans (add_le_add hI₁ hI₂)))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have : Real.pi / 2 ≤ 8 * Real.pi := by linarith [Real.pi_pos]
  nlinarith [pow_nonneg hω₀.le 3]

/-- Logarithmic $L^2(\mathbb{T}) \to L^\infty(\mathbb{T})$ estimate for `fputLinearizedK2`,
together with integrability at every wavenumber $\xi_0 \in \mathbb{T}$. -/
theorem exists_fputLinearizedK2_l2_to_linfty_bound {β γ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Lp ℝ 2 brillouinMeasure) (ξ₀ : AddCircle (2 * Real.pi)),
      Integrable (fun ξ₂ ↦ fputK2Kernel β γ ξ₀ ξ₂ * (u : AddCircle (2 * Real.pi) → ℝ) ξ₂)
        brillouinMeasure ∧
      |fputLinearizedK2 β γ u ξ₀| ≤
        C * fputDispersion ξ₀ ^ (3 / 2 : ℝ) *
          (1 + Real.sqrt (Real.log (2 / fputDispersion ξ₀))) * ‖u‖ := by
  obtain ⟨CK, _, hCK⟩ := exists_bound_fputK2Kernel hpos
  obtain ⟨_, Cf, hcf, hle, hb⟩ := exists_bounds_rayleighJeans_fput hpos
  have hCf : 0 < Cf := hcf.trans_le hle
  refine ⟨Cf ^ 2 * Real.sqrt (8 * Real.pi), by positivity, fun u ξ₀ ↦ ?_⟩
  have hf_m := (rayleighJeans_fput_continuous hpos).measurable
  have h3_m : Measurable (fputFourthFreq ξ₀) :=
    (show fputFourthFreq ξ₀ = fun ξ₂ ↦ ξ₀ + fputResonantMap ξ₀ ξ₂ - ξ₂ from
      funext (fputFourthFreq_def ξ₀)) ▸
      ((measurable_const.add (measurable_fputResonantMap_fst ξ₀)).sub measurable_id)
  have hK_m : Measurable (fputK2Kernel β γ ξ₀) := by
    rw [show fputK2Kernel β γ ξ₀ = fun ξ₂ ↦ fputResonantWeight ξ₀ ξ₂ *
        (rayleighJeans fputDispersion β γ (fputResonantMap ξ₀ ξ₂) *
          rayleighJeans fputDispersion β γ (fputFourthFreq ξ₀ ξ₂)) from
      funext fun ξ₂ ↦ by rw [fputK2Kernel_def, fputResonantWeight_def]]
    exact (measurable_fputResonantWeight_fst ξ₀).mul
      ((hf_m.comp (measurable_fputResonantMap_fst ξ₀)).mul (hf_m.comp h3_m))
  have hu_int : Integrable (u : T → ℝ) brillouinMeasure :=
    (Lp.memLp u).integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hint : Integrable (fun ξ₂ ↦ fputK2Kernel β γ ξ₀ ξ₂ * (u : T → ℝ) ξ₂) brillouinMeasure := by
    refine (hu_int.norm.const_mul CK).mono' (hK_m.aestronglyMeasurable.mul hu_int.1)
      (Eventually.of_forall fun ξ₂ ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (fputK2Kernel_nonneg hpos ξ₀ ξ₂)]
    exact mul_le_mul_of_nonneg_right (hCK ξ₀ ξ₂) (abs_nonneg _)
  refine ⟨hint, ?_⟩
  by_cases h₀ : ξ₀ = 0
  · subst h₀
    have hk0 : (fun ξ₂ ↦ fputK2Kernel β γ 0 ξ₂ * (u : T → ℝ) ξ₂) = 0 := by
      ext ξ₂; simp [fputK2Kernel_def]
    rw [fputLinearizedK2_def, hk0, Pi.zero_def, integral_zero, abs_zero, fputDispersion_zero,
      Real.zero_rpow (by norm_num)]; positivity
  · set ω₀ := fputDispersion ξ₀
    have hω₀ : 0 < ω₀ := (fputDispersion_pos_iff ξ₀).2 h₀
    have hlog_nn : 0 ≤ Real.log (2 / ω₀) :=
      Real.log_nonneg (by rw [le_div_iff₀ hω₀]; linarith [fputDispersion_le_one ξ₀])
    have hpt : ∀ ξ₂, ‖fputK2Kernel β γ ξ₀ ξ₂ * (u : T → ℝ) ξ₂‖ₑ ≤
        ENNReal.ofReal (Cf ^ 2) * (ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) * ‖(u : T → ℝ) ξ₂‖ₑ) :=
      fun ξ₂ ↦ by
        rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
          ← ENNReal.ofReal_mul (fputResonantWeight_nonneg ξ₀ ξ₂),
          ← ENNReal.ofReal_mul (sq_nonneg Cf)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [fputK2Kernel_def]; dsimp only; rw [← fputResonantWeight_def]
        have hf1 := hb (fputResonantMap ξ₀ ξ₂); have hf3 := hb (fputFourthFreq ξ₀ ξ₂)
        have hnn1 := (hcf.trans_le hf1.1).le; have hnn3 := (hcf.trans_le hf3.1).le
        rw [abs_mul, abs_mul, abs_of_nonneg (fputResonantWeight_nonneg ξ₀ ξ₂),
          abs_of_nonneg (mul_nonneg hnn1 hnn3)]
        have hprod : rayleighJeans fputDispersion β γ (fputResonantMap ξ₀ ξ₂) *
            rayleighJeans fputDispersion β γ (fputFourthFreq ξ₀ ξ₂) ≤ Cf ^ 2 :=
          (mul_le_mul hf1.2 hf3.2 hnn3 hCf.le).trans_eq (sq Cf).symm
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod
          (fputResonantWeight_nonneg ξ₀ ξ₂)) (abs_nonneg _)).trans_eq (by ring)
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq brillouinMeasure
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ : (2 : ℝ).HolderConjugate 2)
      (ENNReal.measurable_ofReal.comp (measurable_fputResonantWeight_fst ξ₀)).aemeasurable
      (Lp.aestronglyMeasurable u).eNorm
    have hw_sq : (∫⁻ ξ₂, ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) ^ (2 : ℝ) ∂brillouinMeasure) ^
          (1 / 2 : ℝ) ≤
        ENNReal.ofReal (Real.sqrt (8 * Real.pi) * ω₀ ^ (3 / 2 : ℝ) *
          (1 + Real.sqrt (Real.log (2 / ω₀)))) := by
      have hsq_eq : ∀ ξ₂, ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂) ^ (2 : ℝ) =
          ENNReal.ofReal (fputResonantWeight ξ₀ ξ₂ ^ 2) := fun ξ₂ ↦ by
        rw [ENNReal.ofReal_rpow_of_nonneg (fputResonantWeight_nonneg ξ₀ ξ₂) (by norm_num),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      simp_rw [hsq_eq]
      refine (ENNReal.rpow_le_rpow (lintegral_fputResonantWeight_sq_le h₀) (by norm_num)).trans ?_
      rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← Real.sqrt_eq_rpow]
      refine ENNReal.ofReal_le_ofReal ?_
      have hrt_pow : Real.sqrt (ω₀ ^ 3) = ω₀ ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ω₀ 3, ← Real.rpow_mul hω₀.le]; norm_num
      have hrt_log : Real.sqrt (1 + Real.log (2 / ω₀)) ≤ 1 + Real.sqrt (Real.log (2 / ω₀)) := by
        nlinarith [Real.sqrt_nonneg (1 + Real.log (2 / ω₀)), Real.sqrt_nonneg (Real.log (2 / ω₀)),
          Real.sq_sqrt (by linarith : 0 ≤ 1 + Real.log (2 / ω₀)), Real.sq_sqrt hlog_nn]
      rw [show 8 * Real.pi * ω₀ ^ 3 * (1 + Real.log (2 / ω₀)) =
          (8 * Real.pi) * ω₀ ^ 3 * (1 + Real.log (2 / ω₀)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), hrt_pow]
      exact mul_le_mul_of_nonneg_left hrt_log (by positivity)
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), ← Real.eNorm_eq_ofReal_abs,
      fputLinearizedK2_def]
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono hpt).trans ?_)
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_of_nonneg_left (hholder.trans (mul_le_mul' hw_sq
      (le_of_eq (lintegral_enorm_sq_Lp u)))) zero_le).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (sq_nonneg Cf)]
    congr 1; ring

/-- Power-weighted $L^2(\mathbb{T}) \to L^\infty(\mathbb{T})$ estimate for `fputLinearizedK2`
with arbitrarily small loss $\kappa > 0$. -/
theorem exists_fputLinearizedK2_rpow_l2_bound {β γ κ : ℝ}
    (hpos : ∀ ξ, 0 < β * fputDispersion ξ + γ) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (u : Lp ℝ 2 brillouinMeasure) (ξ₀ : AddCircle (2 * Real.pi)),
      |fputLinearizedK2 β γ u ξ₀| ≤ C * fputDispersion ξ₀ ^ (3 / 2 - κ) * ‖u‖ := by
  obtain ⟨C₀, hC₀, hK2⟩ := exists_fputLinearizedK2_l2_to_linfty_bound hpos
  set A := Real.sqrt ((2 * κ)⁻¹ * (2 : ℝ) ^ (2 * κ))
  refine ⟨C₀ * (1 + A), by positivity, fun u ξ₀ ↦ ?_⟩
  by_cases h₀ : ξ₀ = 0
  · subst h₀
    have hk0 : (fun ξ₂ ↦ fputK2Kernel β γ 0 ξ₂ * (u : T → ℝ) ξ₂) = 0 := by
      ext ξ₂; simp [fputK2Kernel_def]
    rw [fputLinearizedK2_def, hk0, Pi.zero_def, integral_zero, abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg (fputDispersion_nonneg _) _))
      (norm_nonneg _)
  · set ω₀ := fputDispersion ξ₀
    have hω₀ : 0 < ω₀ := (fputDispersion_pos_iff ξ₀).2 h₀
    have h1_le : (1 : ℝ) ≤ ω₀ ^ (-κ) := by
      simpa using Real.rpow_le_rpow_of_exponent_ge hω₀ (fputDispersion_le_one ξ₀)
        (by linarith : -κ ≤ 0)
    have hlog_le : Real.log (2 / ω₀) ≤ (2 * κ)⁻¹ * (2 : ℝ) ^ (2 * κ) * ω₀ ^ (-(2 * κ)) := by
      have hpos_q : 0 < 2 / ω₀ := div_pos zero_lt_two hω₀
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hpos_q (2 * κ))
      rw [Real.log_rpow hpos_q, Real.div_rpow zero_le_two hω₀.le,
        div_eq_mul_inv (2 ^ (2 * κ)), ← Real.rpow_neg hω₀.le] at h1
      have h2 := mul_le_mul_of_nonneg_left (by linarith : 2 * κ * Real.log (2 / ω₀) ≤
        (2 : ℝ) ^ (2 * κ) * ω₀ ^ (-(2 * κ))) (inv_nonneg.2 (by positivity : 0 ≤ 2 * κ))
      rw [← mul_assoc, inv_mul_cancel₀ (by positivity : 2 * κ ≠ 0), one_mul] at h2
      exact h2.trans_eq (mul_assoc _ _ _).symm
    have hrt_le : Real.sqrt (Real.log (2 / ω₀)) ≤ A * ω₀ ^ (-κ) := by
      refine (Real.sqrt_le_sqrt hlog_le).trans_eq ?_
      rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (ω₀ ^ (-(2 * κ))),
        ← Real.rpow_mul hω₀.le, show -(2 * κ) * (1 / 2 : ℝ) = -κ by ring]
    have hfac : 1 + Real.sqrt (Real.log (2 / ω₀)) ≤ (1 + A) * ω₀ ^ (-κ) := by
      nlinarith [h1_le, hrt_le]
    refine (hK2 u ξ₀).2.trans ?_
    calc C₀ * ω₀ ^ (3 / 2 : ℝ) * (1 + Real.sqrt (Real.log (2 / ω₀))) * ‖u‖
        ≤ C₀ * ω₀ ^ (3 / 2 : ℝ) * ((1 + A) * ω₀ ^ (-κ)) * ‖u‖ := by gcongr
      _ = C₀ * (1 + A) * ω₀ ^ (3 / 2 - κ) * ‖u‖ := by
          rw [show ω₀ ^ (3 / 2 - κ) = ω₀ ^ (3 / 2 : ℝ) * ω₀ ^ (-κ) by
            rw [← Real.rpow_add hω₀, sub_eq_add_neg]]
          ring

end KernelK2Bounds

end Papers.arxiv_2606_01358

end
end
