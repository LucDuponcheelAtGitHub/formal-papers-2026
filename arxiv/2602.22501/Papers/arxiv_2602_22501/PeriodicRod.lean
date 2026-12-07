module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Omar E. Ortiz, Javier Peraza, "Periodic
   Analogs of Multiple Black Holes Solutions", arXiv:2602.22501 (v2),
   https://arxiv.org/abs/2602.22501v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.AxisymmetricHarmonic.Basic

import Papers.arxiv_2602_22501.WlpMetric
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Single-Rod Weyl Potential, Integral Representation, and Harmonicity

Constructs the single-rod Weyl potential `rodPot` centered at the origin with half-length `m` and
its bipolar radii `rodRPlus`, `rodRMinus`. Proves the exact interval integral formula
`rodPot_eq_intervalIntegral`, axial $z$-reflection evenness, positivity, $O(1/s^3)$ far-field
dipole approximation, $C^\infty$ smoothness, first and second partial derivatives, and axisymmetric
harmonicity on `meridionalHalfPlane`.

## Main declarations

* `Papers.arxiv_2602_22501.rodRPlus`, `rodRMinus`, `rodPot`: single-rod bipolar radii and Weyl
  potential $\ln\frac{R_+ + z + m}{R_- + z - m}$.
* `Papers.arxiv_2602_22501.rodPot_eq_intervalIntegral`, `rodPot_neg_z`, `rodPot_pos`: integral
  representation $\int_{z-m}^{z+m} (\rho^2 + t^2)^{-1/2}\,dt$, $z$-evenness, and positivity.
* `Papers.arxiv_2602_22501.contDiffOn_rodPot`, `partialRho_rodPot`, `partialZ_rodPot`,
  `isAxisymmetricHarmonicOn_rodPot`: regularity, explicit partial derivatives, and axisymmetric
  harmonicity of `rodPot`.

## Source correspondence

* `double_periodic_Kerr.tex:225-251`, `:502-516`: building-block single-rod Schwarzschild
  potential used for periodic multi-horizon series and non-vacuity constructions.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_22501

open Filter MeasureTheory Set TauCeti.PDE
open scoped Interval Topology

/-! ### 1. Single-Rod Weyl Potential and Integral Representation -/

section RodPotential

/-- Upper bipolar radius $\sqrt{\rho^2 + (z + m)^2}$. -/
def rodRPlus (m : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (p.1 ^ 2 + (p.2 + m) ^ 2)

theorem rodRPlus_def (m : ℝ) (p : ℝ × ℝ) :
    rodRPlus m p = Real.sqrt (p.1 ^ 2 + (p.2 + m) ^ 2) := by rfl

/-- Lower bipolar radius $\sqrt{\rho^2 + (z - m)^2}$. -/
def rodRMinus (m : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (p.1 ^ 2 + (p.2 - m) ^ 2)

theorem rodRMinus_def (m : ℝ) (p : ℝ × ℝ) :
    rodRMinus m p = Real.sqrt (p.1 ^ 2 + (p.2 - m) ^ 2) := by rfl

/-- Single-rod Weyl potential centered at $(0, 0)$ with half-length $m$:
$\ln\frac{R_+ + z + m}{R_- + z - m}$. -/
def rodPot (m : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.log ((rodRPlus m p + (p.2 + m)) / (rodRMinus m p + (p.2 - m)))

theorem rodPot_def (m : ℝ) (p : ℝ × ℝ) :
    rodPot m p = Real.log ((rodRPlus m p + (p.2 + m)) / (rodRMinus m p + (p.2 - m))) := by rfl

theorem rodRPlus_pos {m : ℝ} {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    0 < rodRPlus m p := by
  rw [rodRPlus_def, Real.sqrt_pos]
  have hp1 : 0 < p.1 := hp
  positivity

theorem rodRMinus_pos {m : ℝ} {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    0 < rodRMinus m p := by
  rw [rodRMinus_def, Real.sqrt_pos]
  have hp1 : 0 < p.1 := hp
  positivity

theorem rodRPlus_sq (m : ℝ) (p : ℝ × ℝ) : rodRPlus m p ^ 2 = p.1 ^ 2 + (p.2 + m) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem rodRMinus_sq (m : ℝ) (p : ℝ × ℝ) : rodRMinus m p ^ 2 = p.1 ^ 2 + (p.2 - m) ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem abs_add_lt_rodRPlus {m : ℝ} {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    |p.2 + m| < rodRPlus m p := by
  have hp1 : 0 < p.1 := hp
  have hsq : |p.2 + m| ^ 2 < rodRPlus m p ^ 2 := by
    rw [sq_abs, rodRPlus_sq]; linarith [sq_pos_of_pos hp1]
  nlinarith [abs_nonneg (p.2 + m), Real.sqrt_nonneg (p.1 ^ 2 + (p.2 + m) ^ 2), rodRPlus_def m p]

theorem abs_sub_lt_rodRMinus {m : ℝ} {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    |p.2 - m| < rodRMinus m p := by
  have hp1 : 0 < p.1 := hp
  have hsq : |p.2 - m| ^ 2 < rodRMinus m p ^ 2 := by
    rw [sq_abs, rodRMinus_sq]; linarith [sq_pos_of_pos hp1]
  nlinarith [abs_nonneg (p.2 - m), Real.sqrt_nonneg (p.1 ^ 2 + (p.2 - m) ^ 2), rodRMinus_def m p]

theorem rodRPlus_add_pos {m : ℝ} {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    0 < rodRPlus m p + (p.2 + m) := by
  linarith [(abs_lt.mp (abs_add_lt_rodRPlus (m := m) hp)).1]

theorem rodRPlus_sub_pos {m : ℝ} {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    0 < rodRPlus m p - (p.2 + m) := by
  linarith [(abs_lt.mp (abs_add_lt_rodRPlus (m := m) hp)).2]

theorem rodRMinus_add_pos {m : ℝ} {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    0 < rodRMinus m p + (p.2 - m) := by
  linarith [(abs_lt.mp (abs_sub_lt_rodRMinus (m := m) hp)).1]

theorem rodRMinus_sub_pos {m : ℝ} {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    0 < rodRMinus m p - (p.2 - m) := by
  linarith [(abs_lt.mp (abs_sub_lt_rodRMinus (m := m) hp)).2]

private lemma sqrt_add_sq_add_pos {ρ t : ℝ} (hρ : 0 < ρ) :
    0 < Real.sqrt (ρ ^ 2 + t ^ 2) + t := by
  have hsq : |t| ^ 2 < Real.sqrt (ρ ^ 2 + t ^ 2) ^ 2 := by
    rw [sq_abs, Real.sq_sqrt (by positivity)]
    linarith [sq_pos_of_pos hρ]
  have habs : |t| < Real.sqrt (ρ ^ 2 + t ^ 2) := by
    nlinarith [abs_nonneg t, Real.sqrt_nonneg (ρ ^ 2 + t ^ 2)]
  linarith [(abs_lt.mp habs).1]

private lemma hasDerivAt_log_sqrt_add {ρ t : ℝ} (hρ : 0 < ρ) :
    HasDerivAt (fun s : ℝ ↦ Real.log (Real.sqrt (ρ ^ 2 + s ^ 2) + s))
      (Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹ t := by
  have hR_pos : 0 < Real.sqrt (ρ ^ 2 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsum_pos : 0 < Real.sqrt (ρ ^ 2 + t ^ 2) + t := sqrt_add_sq_add_pos hρ
  have hsqrt : HasDerivAt (fun s : ℝ ↦ Real.sqrt (ρ ^ 2 + s ^ 2))
      (t / Real.sqrt (ρ ^ 2 + t ^ 2)) t := by
    have hinner : HasDerivAt (fun s : ℝ ↦ ρ ^ 2 + s ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_const t (ρ ^ 2)).fun_add (hasDerivAt_pow 2 t)
    refine (hinner.sqrt (by positivity)).congr_deriv ?_
    field_simp [hR_pos.ne']
  have harg : HasDerivAt (fun s : ℝ ↦ Real.sqrt (ρ ^ 2 + s ^ 2) + s)
      (t / Real.sqrt (ρ ^ 2 + t ^ 2) + 1) t :=
    hsqrt.fun_add (hasDerivAt_id t)
  convert harg.log hsum_pos.ne' using 1
  field_simp [hR_pos.ne', hsum_pos.ne']
  ring

/-- Exact integral representation:
`rodPot m (ρ, z) = ∫ t in (z - m)..(z + m), (Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹`. -/
theorem rodPot_eq_intervalIntegral {m ρ z : ℝ} (hρ : 0 < ρ) :
    rodPot m (ρ, z) = ∫ t in (z - m)..(z + m), (Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹ := by
  have hcont : Continuous (fun t : ℝ ↦ (Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹) := by
    refine Continuous.inv₀ (Continuous.sqrt (by fun_prop)) fun t ↦ ?_
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := z - m) (b := z + m)
    (fun t _ ↦ hasDerivAt_log_sqrt_add (t := t) hρ) (hcont.intervalIntegrable _ _)
  rw [hftc, rodPot_def, rodRPlus_def, rodRMinus_def]
  dsimp only
  exact Real.log_div (sqrt_add_sq_add_pos (t := z + m) hρ).ne'
    (sqrt_add_sq_add_pos (t := z - m) hρ).ne'

theorem rodPot_neg_z {m ρ z : ℝ} (hρ : 0 < ρ) :
    rodPot m (ρ, -z) = rodPot m (ρ, z) := by
  rw [rodPot_eq_intervalIntegral hρ, rodPot_eq_intervalIntegral hρ]
  have hcomp := intervalIntegral.integral_comp_neg
    (fun t : ℝ ↦ (Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹) (a := z - m) (b := z + m)
  simp only [neg_sq] at hcomp
  rw [show -(z + m) = -z - m by ring, show -(z - m) = -z + m by ring] at hcomp
  exact hcomp.symm

theorem rodPot_pos {m ρ z : ℝ} (hm : 0 < m) (hρ : 0 < ρ) : 0 < rodPot m (ρ, z) := by
  rw [rodPot_eq_intervalIntegral hρ]
  refine intervalIntegral.integral_pos (by linarith) ?_ ?_ ?_
  · exact Continuous.continuousOn
      (Continuous.inv₀ (Continuous.sqrt (by fun_prop)) fun t ↦
        (Real.sqrt_pos.mpr (by positivity)).ne')
  · intro t _; positivity
  · exact ⟨z, ⟨by linarith, by linarith⟩, by positivity⟩

theorem rodPot_nonneg {m ρ z : ℝ} (hm : 0 ≤ m) (hρ : 0 < ρ) : 0 ≤ rodPot m (ρ, z) := by
  rcases hm.eq_or_lt with rfl | hm'
  · rw [rodPot_eq_intervalIntegral hρ]; simp
  · exact (rodPot_pos hm' hρ).le

theorem abs_rodPot_sub_two_mul_div_le {m ρ s : ℝ}
    (hm : 0 < m) (hρ : 0 < ρ) (hs : 2 * m ≤ s) :
    |rodPot m (ρ, s) - 2 * m / s| ≤ (8 * m * ρ ^ 2 + 4 * m ^ 3) / s ^ 3 := by
  have hs0 : 0 < s := by linarith
  have hle : s - m ≤ s + m := by linarith
  rw [rodPot_eq_intervalIntegral hρ]
  have hconst : 2 * m / s = ∫ _t in (s - m)..(s + m), s⁻¹ := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
    field_simp [hs0.ne']; ring
  have hint_R : IntervalIntegrable (fun t : ℝ ↦ (Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹)
      volume (s - m) (s + m) := by
    refine Continuous.intervalIntegrable ?_ _ _
    exact Continuous.inv₀ (Continuous.sqrt (by fun_prop)) fun t ↦
      (Real.sqrt_pos.mpr (by positivity)).ne'
  have hint_t : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume (s - m) (s + m) := by
    refine ContinuousOn.intervalIntegrable_of_Icc hle ?_
    refine continuousOn_id.inv₀ fun t ht ↦ ?_
    change t ≠ 0; linarith [ht.1]
  have hdecomp : (∫ t in (s - m)..(s + m), (Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹) - 2 * m / s =
      (∫ t in (s - m)..(s + m), ((Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹ - t⁻¹)) +
        (∫ t in (s - m)..(s + m), (t⁻¹ - s⁻¹)) := by
    rw [hconst, intervalIntegral.integral_sub hint_R hint_t,
      intervalIntegral.integral_sub hint_t intervalIntegrable_const]
    ring
  have hbound1 : |∫ t in (s - m)..(s + m), ((Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹ - t⁻¹)| ≤
      (8 * m * ρ ^ 2) / s ^ 3 := by
    have hpt : ∀ t ∈ Ioc (s - m) (s + m),
        ‖(Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹ - t⁻¹‖ ≤ (4 * ρ ^ 2) / s ^ 3 := by
      intro t ht
      have ht_lo : s / 2 ≤ t := by linarith [ht.1]
      have ht_pos : 0 < t := by linarith
      have hRt_gt : t < Real.sqrt (ρ ^ 2 + t ^ 2) := by
        have hsq : t ^ 2 < Real.sqrt (ρ ^ 2 + t ^ 2) ^ 2 := by
          rw [Real.sq_sqrt (by positivity)]; linarith [sq_pos_of_pos hρ]
        nlinarith [Real.sqrt_nonneg (ρ ^ 2 + t ^ 2)]
      have hdiff_eq : t⁻¹ - (Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹ =
          ρ ^ 2 / (t * Real.sqrt (ρ ^ 2 + t ^ 2) * (Real.sqrt (ρ ^ 2 + t ^ 2) + t)) := by
        have hsum_sq : (Real.sqrt (ρ ^ 2 + t ^ 2) - t) * (Real.sqrt (ρ ^ 2 + t ^ 2) + t) =
            ρ ^ 2 := by
          nlinarith [Real.sq_sqrt (by positivity : 0 ≤ ρ ^ 2 + t ^ 2)]
        have hR0 : Real.sqrt (ρ ^ 2 + t ^ 2) ≠ 0 := (ht_pos.trans hRt_gt).ne'
        have hsum0 : Real.sqrt (ρ ^ 2 + t ^ 2) + t ≠ 0 := by linarith
        field_simp [ht_pos.ne', hR0, hsum0]
        linarith
      have hnonneg : 0 ≤ t⁻¹ - (Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹ := by
        rw [hdiff_eq]; positivity
      have hden : s ^ 3 / 4 ≤
          t * Real.sqrt (ρ ^ 2 + t ^ 2) * (Real.sqrt (ρ ^ 2 + t ^ 2) + t) := by
        have h1 : s / 2 ≤ Real.sqrt (ρ ^ 2 + t ^ 2) := ht_lo.trans hRt_gt.le
        have h2 : s ≤ Real.sqrt (ρ ^ 2 + t ^ 2) + t := by linarith
        have h12 : (s / 2) * (s / 2) ≤ t * Real.sqrt (ρ ^ 2 + t ^ 2) :=
          mul_le_mul ht_lo h1 (by positivity) ht_pos.le
        have h123 := mul_le_mul h12 h2 hs0.le (by positivity)
        linarith
      rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg hnonneg, hdiff_eq,
        div_le_div_iff₀ (by linarith [pow_pos hs0 3]) (pow_pos hs0 3)]
      have hmul := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ 4 * ρ ^ 2)
      linarith
    have hni := intervalIntegral.norm_integral_le_of_norm_le_const (a := s - m) (b := s + m)
      fun t ht ↦ hpt t (by rwa [uIoc_of_le hle] at ht)
    rw [Real.norm_eq_abs, show s + m - (s - m) = 2 * m by ring,
      abs_of_pos (show 0 < 2 * m by linarith)] at hni
    calc |∫ t in (s - m)..(s + m), ((Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹ - t⁻¹)|
        ≤ (4 * ρ ^ 2) / s ^ 3 * (2 * m) := hni
      _ = (8 * m * ρ ^ 2) / s ^ 3 := by ring
  have hbound2 : |∫ t in (s - m)..(s + m), (t⁻¹ - s⁻¹)| ≤ (4 * m ^ 3) / s ^ 3 := by
    have hshift : ∫ t in (s - m)..(s + m), (t⁻¹ - s⁻¹) =
        ∫ u in (-m)..m, ((s + u)⁻¹ - s⁻¹) := by
      have h1 := intervalIntegral.integral_comp_add_right
        (fun t : ℝ ↦ t⁻¹ - s⁻¹) s (a := -m) (b := m)
      rw [show -m + s = s - m by ring, show m + s = s + m by ring] at h1
      simpa [add_comm] using h1.symm
    have hsplit : ∫ u in (-m)..m, ((s + u)⁻¹ - s⁻¹) =
        (∫ u in (-m)..0, ((s + u)⁻¹ - s⁻¹)) + (∫ u in (0 : ℝ)..m, ((s + u)⁻¹ - s⁻¹)) := by
      have hi : IntervalIntegrable (fun u : ℝ ↦ (s + u)⁻¹ - s⁻¹) volume (-m) m := by
        refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
        refine (ContinuousOn.inv₀ (continuous_const.add continuous_id).continuousOn ?_).sub
          continuousOn_const
        intro u hu; change s + u ≠ 0; linarith [hu.1]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hi.mono_set (uIcc_subset_uIcc_left (mem_uIcc.mpr (Or.inl ⟨by linarith, hm.le⟩))))
        (hi.mono_set (uIcc_subset_uIcc_right (mem_uIcc.mpr (Or.inl ⟨by linarith, hm.le⟩))))).symm
    have hneg_part : ∫ u in (-m)..0, ((s + u)⁻¹ - s⁻¹) =
        ∫ u in (0 : ℝ)..m, ((s - u)⁻¹ - s⁻¹) := by
      have hcomp := intervalIntegral.integral_comp_neg
        (fun u : ℝ ↦ (s + u)⁻¹ - s⁻¹) (a := (0 : ℝ)) (b := m)
      simpa [sub_eq_add_neg, neg_zero] using hcomp.symm
    have hint0m_p : IntervalIntegrable (fun u : ℝ ↦ (s + u)⁻¹ - s⁻¹) volume 0 m := by
      refine ContinuousOn.intervalIntegrable_of_Icc hm.le ?_
      refine (ContinuousOn.inv₀ (continuous_const.add continuous_id).continuousOn ?_).sub
        continuousOn_const
      intro u hu; change s + u ≠ 0; linarith [hu.1]
    have hint0m_m : IntervalIntegrable (fun u : ℝ ↦ (s - u)⁻¹ - s⁻¹) volume 0 m := by
      refine ContinuousOn.intervalIntegrable_of_Icc hm.le ?_
      refine (ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn ?_).sub
        continuousOn_const
      intro u hu; change s - u ≠ 0; linarith [hu.2]
    have hcomb : ∫ u in (-m)..m, ((s + u)⁻¹ - s⁻¹) =
        ∫ u in (0 : ℝ)..m, ((s - u)⁻¹ + (s + u)⁻¹ - 2 * s⁻¹) := by
      rw [hsplit, hneg_part, ← intervalIntegral.integral_add hint0m_m hint0m_p]
      refine intervalIntegral.integral_congr fun u _ ↦ by ring
    rw [hshift, hcomb]
    have hpt2 : ∀ u ∈ Ioc (0 : ℝ) m, ‖(s - u)⁻¹ + (s + u)⁻¹ - 2 * s⁻¹‖ ≤ 4 * m ^ 2 / s ^ 3 := by
      intro u hu
      have hu0 : 0 ≤ u := hu.1.le
      have hum : u ≤ m := hu.2
      have hsmu : 0 < s - u := by linarith
      have hspu : 0 < s + u := by linarith
      have hid : (s - u)⁻¹ + (s + u)⁻¹ - 2 * s⁻¹ = 2 * u ^ 2 / (s * (s - u) * (s + u)) := by
        field_simp [hs0.ne', hsmu.ne', hspu.ne']; ring
      have hnn : 0 ≤ (s - u)⁻¹ + (s + u)⁻¹ - 2 * s⁻¹ := by rw [hid]; positivity
      have hden : 3 / 4 * s ^ 3 ≤ s * (s - u) * (s + u) := by
        have hsq_u : u ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hu0 hum 2
        have hsq_m : 4 * m ^ 2 ≤ s ^ 2 := by nlinarith
        have hsu : (s - u) * (s + u) = s ^ 2 - u ^ 2 := by ring
        have hlo : 3 / 4 * s ^ 2 ≤ s ^ 2 - u ^ 2 := by linarith
        nlinarith [mul_le_mul_of_nonneg_left hlo hs0.le]
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, hid,
        div_le_div_iff₀ (by positivity) (pow_pos hs0 3)]
      have hsq_u : u ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hu0 hum 2
      have h1 : 2 * u ^ 2 * s ^ 3 ≤ 2 * m ^ 2 * s ^ 3 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_u zero_le_two)
          (pow_nonneg hs0.le 3)
      have h2 : 2 * m ^ 2 * s ^ 3 ≤ 4 * m ^ 2 * (3 / 4 * s ^ 3) := by
        linarith [mul_nonneg (sq_nonneg m) (pow_nonneg hs0.le 3)]
      have h3 : 4 * m ^ 2 * (3 / 4 * s ^ 3) ≤ 4 * m ^ 2 * (s * (s - u) * (s + u)) :=
        mul_le_mul_of_nonneg_left hden (by positivity)
      linarith
    have hni2 := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := m)
      fun u hu ↦ hpt2 u (by rwa [uIoc_of_le hm.le] at hu)
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos hm] at hni2
    calc |∫ u in (0 : ℝ)..m, ((s - u)⁻¹ + (s + u)⁻¹ - 2 * s⁻¹)|
        ≤ (4 * m ^ 2 / s ^ 3) * m := hni2
      _ = 4 * m ^ 3 / s ^ 3 := by ring
  rw [hdecomp]
  calc |(∫ t in (s - m)..(s + m), ((Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹ - t⁻¹)) +
          (∫ t in (s - m)..(s + m), (t⁻¹ - s⁻¹))|
      ≤ |∫ t in (s - m)..(s + m), ((Real.sqrt (ρ ^ 2 + t ^ 2))⁻¹ - t⁻¹)| +
          |∫ t in (s - m)..(s + m), (t⁻¹ - s⁻¹)| := abs_add_le _ _
    _ ≤ (8 * m * ρ ^ 2) / s ^ 3 + (4 * m ^ 3) / s ^ 3 := add_le_add hbound1 hbound2
    _ = (8 * m * ρ ^ 2 + 4 * m ^ 3) / s ^ 3 := by ring

theorem rodPot_tendsto_zero_atTop {m ρ z : ℝ} (hm : 0 < m) (hρ : 0 < ρ) {L : ℝ} (hL : 0 < L) :
    Tendsto (fun n : ℕ ↦ rodPot m (ρ, z + (n : ℝ) * L)) atTop (𝓝 0) ∧
      Tendsto (fun n : ℕ ↦ rodPot m (ρ, z - (n : ℝ) * L)) atTop (𝓝 0) := by
  have hgen : ∀ z₀ : ℝ, Tendsto (fun n : ℕ ↦ rodPot m (ρ, z₀ + (n : ℝ) * L)) atTop (𝓝 0) := by
    intro z₀
    have h0 : Tendsto (fun n : ℕ ↦
        (2 * m / (z₀ + (n : ℝ) * L) + (8 * m * ρ ^ 2 + 4 * m ^ 3) / (z₀ + (n : ℝ) * L) ^ 3))
        atTop (𝓝 0) := by
      have hlin : Tendsto (fun n : ℕ ↦ z₀ + (n : ℝ) * L) atTop atTop :=
        tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hL)
      have h1 : Tendsto (fun n : ℕ ↦ 2 * m / (z₀ + (n : ℝ) * L)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlin
      have h2 : Tendsto (fun n : ℕ ↦ (8 * m * ρ ^ 2 + 4 * m ^ 3) / (z₀ + (n : ℝ) * L) ^ 3)
          atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num)).comp hlin)
      simpa using h1.add h2
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0 ?_ ?_
    · exact Eventually.of_forall fun n ↦ (rodPot_pos hm hρ).le
    · obtain ⟨N, hN⟩ := exists_nat_gt ((2 * m - z₀) / L)
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have hge : 2 * m ≤ z₀ + (n : ℝ) * L := by
        have hN' : (2 * m - z₀) / L < n := hN.trans_le (Nat.cast_le.mpr hn)
        have := (div_lt_iff₀ hL).mp hN'
        linarith
      have hbd := abs_rodPot_sub_two_mul_div_le hm hρ hge
      linarith [(abs_le.mp hbd).2]
  refine ⟨hgen z, ?_⟩
  have heq : (fun n : ℕ ↦ rodPot m (ρ, z - (n : ℝ) * L)) =
      fun n : ℕ ↦ rodPot m (ρ, -z + (n : ℝ) * L) := by
    ext n
    rw [← rodPot_neg_z (m := m) (ρ := ρ) hρ]
    congr 1; ext <;> simp; ring
  rw [heq]
  exact hgen (-z)

/-! ### 2. Derivatives and Harmonicity of `rodPot` -/

private lemma hasFDerivAt_rodRPlus (m : ℝ) {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    HasFDerivAt (rodRPlus m)
      ((p.1 / rodRPlus m p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((p.2 + m) / rodRPlus m p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hp1 : 0 < p.1 := hp
  have hR : 0 < rodRPlus m p := rodRPlus_pos hp
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2 + (q.2 + m) ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * p.2 + 2 * m) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hfst := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2
    have hsnd := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).add_const m).pow 2
    refine (hfst.fun_add hsnd).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    ring
  refine ((Real.hasDerivAt_sqrt (by positivity : p.1 ^ 2 + (p.2 + m) ^ 2 ≠ 0)).comp_hasFDerivAt p
    h1).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, rodRPlus_def]
  field_simp [hR.ne']

private lemma hasFDerivAt_rodRMinus (m : ℝ) {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    HasFDerivAt (rodRMinus m)
      ((p.1 / rodRMinus m p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((p.2 - m) / rodRMinus m p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hp1 : 0 < p.1 := hp
  have hR : 0 < rodRMinus m p := rodRMinus_pos hp
  have h1 : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2 + (q.2 - m) ^ 2)
      ((2 * p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (2 * p.2 - 2 * m) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hfst := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).pow 2
    have hsnd := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub_const m).pow 2
    refine (hfst.fun_add hsnd).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    ring
  refine ((Real.hasDerivAt_sqrt (by positivity : p.1 ^ 2 + (p.2 - m) ^ 2 ≠ 0)).comp_hasFDerivAt p
    h1).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
  simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    smul_eq_mul, rodRMinus_def]
  field_simp [hR.ne']

private lemma rodRPlus_mul_sub (m : ℝ) (p : ℝ × ℝ) :
    (rodRPlus m p + (p.2 + m)) * (rodRPlus m p - (p.2 + m)) = p.1 ^ 2 := by
  nlinarith [rodRPlus_sq m p]

private lemma rodRMinus_mul_sub (m : ℝ) (p : ℝ × ℝ) :
    (rodRMinus m p + (p.2 - m)) * (rodRMinus m p - (p.2 - m)) = p.1 ^ 2 := by
  nlinarith [rodRMinus_sq m p]

theorem hasFDerivAt_rodPot (m : ℝ) {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    HasFDerivAt (rodPot m)
      ((((p.2 - m) / rodRMinus m p - (p.2 + m) / rodRPlus m p) / p.1) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((rodRPlus m p)⁻¹ - (rodRMinus m p)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hp1 : 0 < p.1 := hp
  have hRp : 0 < rodRPlus m p := rodRPlus_pos hp
  have hRm : 0 < rodRMinus m p := rodRMinus_pos hp
  have hap : 0 < rodRPlus m p + (p.2 + m) := rodRPlus_add_pos hp
  have ham : 0 < rodRMinus m p + (p.2 - m) := rodRMinus_add_pos hp
  have hlog_p : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.log (rodRPlus m q + (q.2 + m)))
      ((p.1 / (rodRPlus m p * (rodRPlus m p + (p.2 + m)))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((rodRPlus m p)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hsum := (hasFDerivAt_rodRPlus m hp).fun_add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).add_const m)
    refine ((Real.hasDerivAt_log hap.ne').comp_hasFDerivAt p hsum).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    field_simp [hRp.ne', hap.ne']; ring
  have hlog_m : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.log (rodRMinus m q + (q.2 - m)))
      ((p.1 / (rodRMinus m p * (rodRMinus m p + (p.2 - m)))) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((rodRMinus m p)⁻¹) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hsum := (hasFDerivAt_rodRMinus m hp).fun_add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub_const m)
    refine ((Real.hasDerivAt_log ham.ne').comp_hasFDerivAt p hsum).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    field_simp [hRm.ne', ham.ne']; ring
  have hev : (fun q : ℝ × ℝ ↦ Real.log (rodRPlus m q + (q.2 + m)) -
      Real.log (rodRMinus m q + (q.2 - m))) =ᶠ[𝓝 p] rodPot m :=
    Filter.eventually_of_mem (isOpen_meridionalHalfPlane.mem_nhds hp) fun q hq ↦ by
      rw [rodPot_def, Real.log_div (rodRPlus_add_pos hq).ne' (rodRMinus_add_pos hq).ne']
  refine ((hlog_p.fun_sub hlog_m).congr_of_eventuallyEq hev.symm).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
  simp only [sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  have hp_eq : p.1 / (rodRPlus m p * (rodRPlus m p + (p.2 + m))) =
      (1 - (p.2 + m) / rodRPlus m p) / p.1 := by
    have hm1 : (rodRPlus m p + (p.2 + m)) * (rodRPlus m p - (p.2 + m)) = p.1 ^ 2 :=
      rodRPlus_mul_sub m p
    field_simp [hp1.ne', hRp.ne', hap.ne']
    linarith
  have hm_eq : p.1 / (rodRMinus m p * (rodRMinus m p + (p.2 - m))) =
      (1 - (p.2 - m) / rodRMinus m p) / p.1 := by
    have hm2 : (rodRMinus m p + (p.2 - m)) * (rodRMinus m p - (p.2 - m)) = p.1 ^ 2 :=
      rodRMinus_mul_sub m p
    field_simp [hp1.ne', hRm.ne', ham.ne']
    linarith
  rw [hp_eq, hm_eq]
  ring

theorem partialRho_rodPot (m : ℝ) {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialRho (rodPot m) p =
      ((p.2 - m) / rodRMinus m p - (p.2 + m) / rodRPlus m p) / p.1 := by
  simpa [partialRho_def] using partialRho_of_hasFDerivAt (hasFDerivAt_rodPot m hp)

theorem partialZ_rodPot (m : ℝ) {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialZ (rodPot m) p = (rodRPlus m p)⁻¹ - (rodRMinus m p)⁻¹ := by
  simpa [partialZ_def] using partialZ_of_hasFDerivAt (hasFDerivAt_rodPot m hp)

theorem contDiffOn_rodPot (m : ℝ) (n : WithTop ℕ∞) :
    ContDiffOn ℝ n (rodPot m) meridionalHalfPlane := by
  intro p hp
  have hp1 : 0 < p.1 := hp
  have h1 : ContDiffAt ℝ n (rodRPlus m) p :=
    (Real.contDiffAt_sqrt (by positivity : 0 < p.1 ^ 2 + (p.2 + m) ^ 2).ne').comp p
      ((contDiff_fst.pow 2).add ((contDiff_snd.add contDiff_const).pow 2)).contDiffAt
  have h2 : ContDiffAt ℝ n (rodRMinus m) p :=
    (Real.contDiffAt_sqrt (by positivity : 0 < p.1 ^ 2 + (p.2 - m) ^ 2).ne').comp p
      ((contDiff_fst.pow 2).add ((contDiff_snd.sub contDiff_const).pow 2)).contDiffAt
  have hnum : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ rodRPlus m q + (q.2 + m)) p :=
    h1.add (contDiffAt_snd.add contDiffAt_const)
  have hden : ContDiffAt ℝ n (fun q : ℝ × ℝ ↦ rodRMinus m q + (q.2 - m)) p :=
    h2.add (contDiffAt_snd.sub contDiffAt_const)
  have hdiv : ContDiffAt ℝ n
      (fun q : ℝ × ℝ ↦ (rodRPlus m q + (q.2 + m)) / (rodRMinus m q + (q.2 - m))) p :=
    hnum.div hden (rodRMinus_add_pos hp).ne'
  have hpos : 0 < (rodRPlus m p + (p.2 + m)) / (rodRMinus m p + (p.2 - m)) :=
    div_pos (rodRPlus_add_pos hp) (rodRMinus_add_pos hp)
  exact ((Real.contDiffAt_log.mpr hpos.ne').comp p hdiv).contDiffWithinAt

theorem hasFDerivAt_partialZ_rodPot (m : ℝ) {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    HasFDerivAt (partialZ (rodPot m))
      ((-p.1 / rodRPlus m p ^ 3 + p.1 / rodRMinus m p ^ 3) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(p.2 + m) / rodRPlus m p ^ 3 + (p.2 - m) / rodRMinus m p ^ 3) •
          ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hRp : 0 < rodRPlus m p := rodRPlus_pos hp
  have hRm : 0 < rodRMinus m p := rodRMinus_pos hp
  have hinv_p : HasFDerivAt (fun q : ℝ × ℝ ↦ (rodRPlus m q)⁻¹)
      ((-p.1 / rodRPlus m p ^ 3) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(p.2 + m) / rodRPlus m p ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hi := (hasDerivAt_inv hRp.ne').comp_hasFDerivAt p (hasFDerivAt_rodRPlus m hp)
    refine hi.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    field_simp [hRp.ne']; ring
  have hinv_m : HasFDerivAt (fun q : ℝ × ℝ ↦ (rodRMinus m q)⁻¹)
      ((-p.1 / rodRMinus m p ^ 3) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(p.2 - m) / rodRMinus m p ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hi := (hasDerivAt_inv hRm.ne').comp_hasFDerivAt p (hasFDerivAt_rodRMinus m hp)
    refine hi.congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul]
    field_simp [hRm.ne']; ring
  have hev : (fun q : ℝ × ℝ ↦ (rodRPlus m q)⁻¹ - (rodRMinus m q)⁻¹) =ᶠ[𝓝 p]
      partialZ (rodPot m) :=
    Filter.eventually_of_mem (isOpen_meridionalHalfPlane.mem_nhds hp) fun q hq ↦
      (partialZ_rodPot m hq).symm
  refine ((hinv_p.fun_sub hinv_m).congr_of_eventuallyEq hev.symm).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
  simp only [sub_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
  ring

theorem partialZ_partialZ_rodPot (m : ℝ) {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialZ (partialZ (rodPot m)) p =
      -(p.2 + m) / rodRPlus m p ^ 3 + (p.2 - m) / rodRMinus m p ^ 3 := by
  simpa [partialZ_def] using partialZ_of_hasFDerivAt (hasFDerivAt_partialZ_rodPot m hp)

theorem partialRho_partialZ_rodPot (m : ℝ) {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialRho (partialZ (rodPot m)) p =
      -p.1 / rodRPlus m p ^ 3 + p.1 / rodRMinus m p ^ 3 := by
  simpa [partialRho_def] using partialRho_of_hasFDerivAt (hasFDerivAt_partialZ_rodPot m hp)

theorem hasFDerivAt_partialRho_rodPot (m : ℝ) {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    HasFDerivAt (partialRho (rodPot m))
      ((-((p.2 - m) / rodRMinus m p - (p.2 + m) / rodRPlus m p) / p.1 ^ 2 +
          (p.2 + m) / rodRPlus m p ^ 3 - (p.2 - m) / rodRMinus m p ^ 3) •
          ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-p.1 / rodRPlus m p ^ 3 + p.1 / rodRMinus m p ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  have hp1 : 0 < p.1 := hp
  have hRp : 0 < rodRPlus m p := rodRPlus_pos hp
  have hRm : 0 < rodRMinus m p := rodRMinus_pos hp
  have hdiv_p : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.2 + m) / rodRPlus m q)
      ((-p.1 * (p.2 + m) / rodRPlus m p ^ 3) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.1 ^ 2 / rodRPlus m p ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hfd := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).add_const m).fun_mul
      ((hasDerivAt_inv hRp.ne').comp_hasFDerivAt p (hasFDerivAt_rodRPlus m hp))
    refine (show HasFDerivAt (fun q : ℝ × ℝ ↦ (q.2 + m) / rodRPlus m q) _ p from hfd).congr_fderiv
      ?_
    apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, Function.comp_apply]
    field_simp [hRp.ne']
    rw [rodRPlus_sq m p]; ring
  have hdiv_m : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.2 - m) / rodRMinus m q)
      ((-p.1 * (p.2 - m) / rodRMinus m p ^ 3) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (p.1 ^ 2 / rodRMinus m p ^ 3) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have hfd := ((hasFDerivAt_snd (𝕜 := ℝ) (p := p)).sub_const m).fun_mul
      ((hasDerivAt_inv hRm.ne').comp_hasFDerivAt p (hasFDerivAt_rodRMinus m hp))
    refine (show HasFDerivAt (fun q : ℝ × ℝ ↦ (q.2 - m) / rodRMinus m q) _ p from
      hfd).congr_fderiv ?_
    apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
    simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
      smul_eq_mul, Function.comp_apply]
    field_simp [hRm.ne']
    rw [rodRMinus_sq m p]; ring
  have hnum := hdiv_m.fun_sub hdiv_p
  have hfull := hnum.fun_mul ((hasDerivAt_inv hp1.ne').comp_hasFDerivAt p
    (hasFDerivAt_fst (𝕜 := ℝ) (p := p)))
  have hev : (fun q : ℝ × ℝ ↦
      ((q.2 - m) / rodRMinus m q - (q.2 + m) / rodRPlus m q) * q.1⁻¹) =ᶠ[𝓝 p]
      partialRho (rodPot m) :=
    Filter.eventually_of_mem (isOpen_meridionalHalfPlane.mem_nhds hp) fun q hq ↦ by
      dsimp only
      rw [← div_eq_mul_inv, partialRho_rodPot m hq]
  refine (hfull.congr_of_eventuallyEq hev.symm).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨a, b⟩
  simp only [add_apply, sub_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul, Function.comp_apply]
  field_simp [hp1.ne', hRp.ne', hRm.ne']
  ring

theorem partialRho_partialRho_rodPot (m : ℝ) {p : ℝ × ℝ} (hp : p ∈ meridionalHalfPlane) :
    partialRho (partialRho (rodPot m)) p =
      -((p.2 - m) / rodRMinus m p - (p.2 + m) / rodRPlus m p) / p.1 ^ 2 +
        (p.2 + m) / rodRPlus m p ^ 3 - (p.2 - m) / rodRMinus m p ^ 3 := by
  simpa [partialRho_def] using partialRho_of_hasFDerivAt (hasFDerivAt_partialRho_rodPot m hp)

theorem isAxisymmetricHarmonicOn_rodPot (m : ℝ) :
    IsAxisymmetricHarmonicOn (rodPot m) meridionalHalfPlane := fun p hp ↦ by
  have hp1 : 0 < p.1 := hp
  rw [axisymmetricLaplacian_def, partialRho_partialRho_rodPot m hp,
    partialRho_rodPot m hp, partialZ_partialZ_rodPot m hp]
  field_simp [hp1.ne']
  ring

end RodPotential

end Papers.arxiv_2602_22501

end
