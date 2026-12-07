module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Gomez, Joshua B. Plotkin,
   "Prevalence and the rate of antigenic evolution are jointly determined in an eco-evolutionary
   SIR model", arXiv:2609.30515 (v1), https://arxiv.org/abs/2609.30515v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2609_30515.Defs

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Papers.arxiv_2609_30515.AsymptoticPulse
import Papers.arxiv_2609_30515.ModelReduction
import Papers.arxiv_2609_30515.SmallMRegime

/-!
# Kernel Assumption Clarifications and Counterexamples (`arXiv:2609.30515v1`)

Formalizes two explicit counterexamples exhibiting tacit cross-immunity kernel assumptions
beyond conditions `i.)–iii.)` (`arxiv-submission-01.tex:149–156`) in Gomez and Plotkin:
1. **`counterexampleK1` (`L305–307`)**: satisfies `IsNormalizedKernel counterexampleK1` and
   `counterexampleK1 z → 1` as `z → +∞`, yet `counterexampleK1Deriv (1 / 10) = 25 / 9 > 1`, so
   `pulseG1_deriv_zero_bounds` (`0 < g₁'(0) ≤ R₀ R_e`) fails without assuming `K'(z) ≤ 1`.
2. **`counterexampleK2` (`L150, 282, 299, 775, 780`)**: satisfies `IsNormalizedKernel
   counterexampleK2` with `counterexampleK2 z → 1 / 2` as `z → +∞`, falsifying both
   `g₁(u) → R₀(1 - I_e) - 1` (`L282, 299`) and `ζ K(ζ) → 1` as `ζ → 0⁺` (`L775, 780`) when
   `lim_{z → +∞} K(z) = 1` is not assumed.

## Main declarations

* `Papers.arxiv_2609_30515.counterexampleK1`, `counterexampleK1Deriv`, `counterexampleR1`,
  `isNormalizedKernel_counterexampleK1`, `erratum_L305_counterexampleR1_regularity`,
  `erratum_L305_pulseG1_deriv_counterexample`:
  Counterexample showing `0 < g₁'(0) ≤ R₀ R_e` requires `K'(z) ≤ 1` on `(0, ∞)`.
* `Papers.arxiv_2609_30515.counterexampleK2`, `isNormalizedKernel_counterexampleK2`,
  `erratum_L282_pulseG1_atTop_counterexample`, `erratum_L775_smallM_nonlinear_counterexample`:
  Counterexample showing `g₁(+∞) = R₀(1 - I_e) - 1` and `lim_{ζ → 0⁺} ζ K(ζ) = 1` require
  `lim_{z → +∞} K(z) = 1`.

## Source correspondence

Corresponds to `arxiv-submission-01.tex` (§1.1 `i.)–iii.)`, §2, and Appendix B, lines 149–156,
282, 299, 303–307, 775, and 780, `arXiv:2609.30515v1`).
-/

namespace Papers.arxiv_2609_30515

public section

open Filter MeasureTheory Set
open scoped Topology

/-! ### Double-Exponential Helpers -/

private lemma integrableOn_exp_neg_abs_Ioi :
    IntegrableOn (fun v : ℝ ↦ Real.exp (-|v|)) (Set.Ioi 0) :=
  (integrableOn_exp_mul_Ioi (a := (-1 : ℝ)) (by norm_num) 0).congr_fun
    (fun v (hv : (0 : ℝ) < v) ↦ by dsimp only; rw [abs_of_pos hv, neg_one_mul])
    measurableSet_Ioi

private lemma integral_exp_neg_abs_Ioi :
    ∫ v in Set.Ioi (0 : ℝ), Real.exp (-|v|) = 1 := by
  have h1 : ∫ v in Set.Ioi (0 : ℝ), Real.exp (-|v|) =
      ∫ v in Set.Ioi (0 : ℝ), Real.exp ((-1 : ℝ) * v) :=
    setIntegral_congr_fun measurableSet_Ioi fun v (hv : (0 : ℝ) < v) ↦ by
      rw [abs_of_pos hv, neg_one_mul]
  rw [h1, integral_exp_mul_Ioi (by norm_num) 0, mul_zero, Real.exp_zero]; norm_num

private lemma integrable_exp_neg_abs :
    Integrable (fun v : ℝ ↦ Real.exp (-|v|)) := by
  have h_ind_pos : Integrable ((Set.Ioi (0 : ℝ)).indicator (fun v ↦ Real.exp (-|v|))) :=
    integrableOn_exp_neg_abs_Ioi.integrable_indicator measurableSet_Ioi
  have hae : ∀ᵐ v : ℝ, v ≠ 0 := by rw [ae_iff]; simp
  have h_ind_neg : Integrable ((Set.Iic (0 : ℝ)).indicator (fun v ↦ Real.exp (-|v|))) := by
    refine h_ind_pos.comp_neg.congr ?_
    filter_upwards [hae] with v hv
    simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_Ioi, neg_pos]
    rcases lt_or_gt_of_ne hv with hlt | hgt
    · simp [hlt.le, hlt, abs_neg]
    · simp [not_le.mpr hgt, not_lt.mpr hgt.le]
  have h_sum : (fun v : ℝ ↦ Real.exp (-|v|)) =
      fun v ↦ (Set.Ioi (0 : ℝ)).indicator (fun x ↦ Real.exp (-|x|)) v +
        (Set.Iic (0 : ℝ)).indicator (fun x ↦ Real.exp (-|x|)) v := by
    ext v
    by_cases hv : (0 : ℝ) < v
    · simp [hv, not_le.mpr hv]
    · simp [hv, not_lt.mp hv]
  rw [h_sum]
  exact h_ind_pos.add h_ind_neg

private lemma integral_exp_neg_abs :
    ∫ v : ℝ, Real.exp (-|v|) = 2 := by
  have hint := integrable_exp_neg_abs
  have hadd := integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint
  rw [← hadd]
  have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := by ext v; simp
  rw [hcompl, integral_exp_neg_abs_Ioi, integral_Iic_eq_integral_Iio,
    ← integral_indicator measurableSet_Iio]
  have hneg_eq : (fun v : ℝ ↦ (Set.Iio (0 : ℝ)).indicator (fun x ↦ Real.exp (-|x|)) v) =
      fun v ↦ (Set.Ioi (0 : ℝ)).indicator (fun x ↦ Real.exp (-|x|)) (-v) := by
    ext v
    simp only [Set.indicator_apply, Set.mem_Iio, Set.mem_Ioi, neg_pos]
    split_ifs <;> simp [abs_neg]
  rw [hneg_eq, MeasureTheory.integral_neg_eq_self _ volume, integral_indicator measurableSet_Ioi,
    integral_exp_neg_abs_Ioi]
  norm_num

/-! ### Counterexample `K₁` (`arxiv-submission-01.tex:305–307`) -/

/-- Counterexample normalized kernel `K₁(z) = 1 - 1 / (1 + z + 100 z³)` (`z > 0`), `0`
(`z ≤ 0`), having `K₁'(1 / 10) = 25 / 9 > 1` (`L305–307`). -/
noncomputable def counterexampleK1 (z : ℝ) : ℝ :=
  if 0 < z then 1 - 1 / (1 + z + 100 * z ^ 3) else 0

/-- Unfolding formula for `counterexampleK1`. -/
theorem counterexampleK1_def :
    counterexampleK1 = fun z ↦ if 0 < z then 1 - 1 / (1 + z + 100 * z ^ 3) else 0 := by rfl

/-- Pointwise evaluation formula for `counterexampleK1`. -/
@[simp] theorem counterexampleK1_apply (z : ℝ) :
    counterexampleK1 z = if 0 < z then 1 - 1 / (1 + z + 100 * z ^ 3) else 0 := by rfl

/-- Derivative formula `(1 + 300 z²) / (1 + z + 100 z³)²` of `counterexampleK1` on `z > 0`. -/
noncomputable def counterexampleK1Deriv (z : ℝ) : ℝ :=
  (1 + 300 * z ^ 2) / (1 + z + 100 * z ^ 3) ^ 2

/-- Unfolding formula for `counterexampleK1Deriv`. -/
theorem counterexampleK1Deriv_def :
    counterexampleK1Deriv = fun z ↦ (1 + 300 * z ^ 2) / (1 + z + 100 * z ^ 3) ^ 2 := by rfl

/-- Pointwise evaluation formula for `counterexampleK1Deriv`. -/
@[simp] theorem counterexampleK1Deriv_apply (z : ℝ) :
    counterexampleK1Deriv z = (1 + 300 * z ^ 2) / (1 + z + 100 * z ^ 3) ^ 2 := by rfl

/-- Smooth positive integrable recovered density concentrated near `-1 / 10` with mass `< 1 / 2`
for `K₁` (`L305`). -/
noncomputable def counterexampleR1 (v : ℝ) : ℝ :=
  (1 / 1000 : ℝ) * Real.exp (-v ^ 2) + 200 * Real.exp (-1000000 * (v + 1 / 10) ^ 2)

/-- Unfolding formula for `counterexampleR1`. -/
theorem counterexampleR1_def :
    counterexampleR1 = fun v ↦
      (1 / 1000 : ℝ) * Real.exp (-v ^ 2) + 200 * Real.exp (-1000000 * (v + 1 / 10) ^ 2) := by
  rfl

/-- Pointwise evaluation formula for `counterexampleR1`. -/
@[simp] theorem counterexampleR1_apply (v : ℝ) :
    counterexampleR1 v =
      (1 / 1000 : ℝ) * Real.exp (-v ^ 2) + 200 * Real.exp (-1000000 * (v + 1 / 10) ^ 2) := by
  rfl

/-- `counterexampleK1` satisfies `IsNormalizedKernel`, `K₁(z) → 1` as `z → +∞`, and
`HasDerivAt K₁ (K₁'(z)) z` for all `z > 0`, yet `K₁'(1 / 10) = 25 / 9 > 1`. -/
theorem isNormalizedKernel_counterexampleK1 :
    IsNormalizedKernel counterexampleK1 ∧ Tendsto counterexampleK1 atTop (𝓝 1) ∧
      (∀ z > 0, HasDerivAt counterexampleK1 (counterexampleK1Deriv z) z) ∧
      1 < counterexampleK1Deriv (1 / 10) := by
  have hpoly_gt : ∀ z > (0 : ℝ), 1 < 1 + z + 100 * z ^ 3 := fun z hz ↦ by
    have : 0 < 100 * z ^ 3 := by positivity
    linarith
  have hnorm : IsNormalizedKernel counterexampleK1 := by
    rw [isNormalizedKernel_iff, isCrossImmunityKernel_iff]
    refine ⟨fun z hz ↦ by simp [counterexampleK1_apply, not_lt.mpr hz],
      fun z hz ↦ ?_, fun x y hxy ↦ ?_, zero_lt_one, ?_⟩
    · rw [counterexampleK1_apply, ite_eq_left_iff.mpr (fun h ↦ (h hz).elim)]
      have h1 := hpoly_gt z hz
      have hdiv_pos : 0 < 1 / (1 + z + 100 * z ^ 3) := by positivity
      have hdiv_lt : 1 / (1 + z + 100 * z ^ 3) < 1 := (div_lt_one (by linarith)).mpr h1
      exact ⟨sub_pos.mpr hdiv_lt, by linarith⟩
    · rw [counterexampleK1_apply, counterexampleK1_apply]
      split_ifs with hx hy hy
      · have hx1 : 0 < 1 + x + 100 * x ^ 3 := by positivity
        have hpoly_le : 1 + x + 100 * x ^ 3 ≤ 1 + y + 100 * y ^ 3 := by
          have : x ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hx.le hxy 3
          linarith
        linarith [one_div_le_one_div_of_le hx1 hpoly_le]
      · exact (not_lt.mpr (hxy.trans (not_lt.mp hy)) hx).elim
      · exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (hpoly_gt y hy).le)
      · exact le_rfl
    · let g : ℝ → ℝ := fun z ↦ (1 + 100 * z ^ 2) / (1 + z + 100 * z ^ 3)
      have hg_cont : ContinuousAt g 0 := ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num)
      have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 1) := by
        simpa [g] using hg_cont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      refine hg_lim.congr' (eventually_of_mem self_mem_nhdsWithin fun z (hz : 0 < z) ↦ ?_)
      dsimp only [g]
      rw [counterexampleK1_apply, ite_eq_left_iff.mpr (fun h ↦ (h hz).elim)]
      have hden : 1 + z + 100 * z ^ 3 ≠ 0 := by positivity
      field_simp [hz.ne', hden]; ring
  have htop : Tendsto counterexampleK1 atTop (𝓝 1) := by
    have hpoly_top : Tendsto (fun z : ℝ ↦ 1 + z + 100 * z ^ 3) atTop atTop := by
      refine tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun z hz ↦ ?_)
        tendsto_id
      dsimp only [id]
      have : 0 ≤ 100 * z ^ 3 := by positivity
      linarith
    have hlim : Tendsto (fun z : ℝ ↦ 1 - 1 / (1 + z + 100 * z ^ 3)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hpoly_top)
    rw [sub_zero] at hlim
    refine hlim.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun z (hz : 0 < z) ↦ ?_)
    rw [counterexampleK1_apply, ite_eq_left_iff.mpr (fun h ↦ (h hz).elim)]
  have hderiv : ∀ z > 0, HasDerivAt counterexampleK1 (counterexampleK1Deriv z) z := by
    intro z hz
    have hev : counterexampleK1 =ᶠ[𝓝 z] fun x ↦ 1 - (1 + x + 100 * x ^ 3)⁻¹ :=
      eventually_of_mem (Ioi_mem_nhds hz) fun x (hx : 0 < x) ↦ by
        rw [counterexampleK1_apply, ite_eq_left_iff.mpr (fun h ↦ (h hx).elim), one_div]
    have hq_ne : 1 + z + 100 * z ^ 3 ≠ 0 := by positivity
    have hpoly : HasDerivAt (fun x : ℝ ↦ 1 + x + 100 * x ^ 3) (1 + 300 * z ^ 2) z := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 z := (hasDerivAt_id' z).const_add 1
      have h2 : HasDerivAt (fun x : ℝ ↦ 100 * x ^ 3) (100 * (3 * z ^ 2)) z := by
        simpa using ((hasDerivAt_pow 3 z).const_mul (100 : ℝ))
      convert h1.add h2 using 1; ring
    have hd := (hpoly.inv hq_ne).const_sub 1
    refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
    rw [counterexampleK1Deriv_apply]; ring
  have hgt1 : 1 < counterexampleK1Deriv (1 / 10) := by
    rw [counterexampleK1Deriv_apply]; norm_num
  exact ⟨hnorm, htop, hderiv, hgt1⟩

private lemma integrable_counterexampleR1_terms :
    Integrable (fun v : ℝ ↦ Real.exp (-v ^ 2)) ∧
      Integrable (fun v : ℝ ↦ Real.exp (-1000000 * (v + 1 / 10) ^ 2)) := by
  have h1 : Integrable (fun v : ℝ ↦ Real.exp (-v ^ 2)) :=
    (integrable_exp_neg_mul_sq one_pos).congr (ae_of_all _ fun v ↦ by ring_nf)
  have h2_base : Integrable (fun v : ℝ ↦ Real.exp (-1000000 * v ^ 2)) :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1000000)).congr
      (ae_of_all _ fun v ↦ by ring_nf)
  exact ⟨h1, h2_base.comp_add_right (1 / 10)⟩

private lemma integral_counterexampleR1_eq :
    ∫ v : ℝ, counterexampleR1 v = (201 / 1000 : ℝ) * Real.sqrt Real.pi := by
  obtain ⟨h1, h2⟩ := integrable_counterexampleR1_terms
  have hi1 : ∫ v : ℝ, Real.exp (-v ^ 2) = Real.sqrt Real.pi := by
    have h := integral_gaussian (1 : ℝ)
    simp only [div_one] at h
    simpa [neg_one_mul] using h
  have hi2 : ∫ v : ℝ, Real.exp (-1000000 * (v + 1 / 10) ^ 2) = Real.sqrt Real.pi / 1000 := by
    rw [integral_add_right_eq_self (fun v : ℝ ↦ Real.exp (-1000000 * v ^ 2)) (1 / 10)]
    have h := integral_gaussian (1000000 : ℝ)
    have heq : (fun v : ℝ ↦ Real.exp (-1000000 * v ^ 2)) =
        fun v : ℝ ↦ Real.exp (-(1000000 : ℝ) * v ^ 2) := by
      ext v; ring_nf
    rw [heq, h, Real.sqrt_div Real.pi_pos.le,
      show Real.sqrt (1000000 : ℝ) = 1000 by
        rw [show (1000000 : ℝ) = 1000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  rw [counterexampleR1_def, integral_add (h1.const_mul _) (h2.const_mul _),
    integral_const_mul, integral_const_mul, hi1, hi2]
  ring

/-- Regularity, decay, and proportion-mass bound for `counterexampleR1`: `counterexampleR1` is
`C^∞` smooth, strictly positive, decays to `0` at `±∞`, and has total integral `< 1 / 2`
(allowing `S_e + I_e + R_e = 1` with `S_e, I_e, R_e > 0`). -/
theorem erratum_L305_counterexampleR1_regularity :
    ContDiff ℝ ⊤ counterexampleR1 ∧
      Tendsto counterexampleR1 atTop (𝓝 0) ∧
      Tendsto counterexampleR1 atBot (𝓝 0) ∧
      ∫ v, counterexampleR1 v < 1 / 2 := by
  have hsmooth : ContDiff ℝ ⊤ counterexampleR1 := by
    rw [counterexampleR1_def]; fun_prop
  have hquad_top : ∀ a c : ℝ, 0 < a →
      Tendsto (fun v : ℝ ↦ Real.exp (-a * (v + c) ^ 2)) atTop (𝓝 0) := fun a c ha ↦ by
    refine Real.tendsto_exp_atBot.comp ?_
    have hneg : Tendsto (fun v : ℝ ↦ -(a * (v + c) ^ 2)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp
        ((((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp
          (tendsto_id.atTop_add tendsto_const_nhds))).const_mul_atTop ha)
    exact hneg.congr fun v ↦ by ring
  have hquad_bot : ∀ a c : ℝ, 0 < a →
      Tendsto (fun v : ℝ ↦ Real.exp (-a * (v + c) ^ 2)) atBot (𝓝 0) := fun a c ha ↦ by
    refine Real.tendsto_exp_atBot.comp ?_
    have hsq : Tendsto (fun v : ℝ ↦ (v + c) ^ 2) atBot atTop := by
      have hlin : Tendsto (fun v : ℝ ↦ -(v + c)) atBot atTop :=
        tendsto_neg_atBot_atTop.comp (tendsto_id.atBot_add tendsto_const_nhds)
      exact ((tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).comp hlin).congr
        fun v ↦ by dsimp only [Function.comp_apply]; ring
    have hneg : Tendsto (fun v : ℝ ↦ -(a * (v + c) ^ 2)) atBot atBot :=
      tendsto_neg_atTop_atBot.comp (hsq.const_mul_atTop ha)
    exact hneg.congr fun v ↦ by ring
  have htop : Tendsto counterexampleR1 atTop (𝓝 0) := by
    rw [counterexampleR1_def, show (0 : ℝ) = (1 / 1000 : ℝ) * 0 + 200 * 0 by norm_num]
    refine (Tendsto.const_mul _ ?_).add (Tendsto.const_mul _ (hquad_top 1000000 (1 / 10)
      (by norm_num)))
    exact (hquad_top 1 0 one_pos).congr fun v ↦ by ring_nf
  have hbot : Tendsto counterexampleR1 atBot (𝓝 0) := by
    rw [counterexampleR1_def, show (0 : ℝ) = (1 / 1000 : ℝ) * 0 + 200 * 0 by norm_num]
    refine (Tendsto.const_mul _ ?_).add (Tendsto.const_mul _ (hquad_bot 1000000 (1 / 10)
      (by norm_num)))
    exact (hquad_bot 1 0 one_pos).congr fun v ↦ by ring_nf
  have hsqrt_lt : Real.sqrt Real.pi < 18 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]
    linarith [Real.pi_lt_d2]
  have hmass : ∫ v, counterexampleR1 v < 1 / 2 := by
    rw [integral_counterexampleR1_eq]
    nlinarith
  exact ⟨hsmooth, htop, hbot, hmass⟩

/-- Counterexample at `arxiv-submission-01.tex:305–307`: `counterexampleK1` satisfies
`IsNormalizedKernel` and `K₁(∞) = 1`, `counterexampleR1 > 0` is `C^∞` integrable with
`∫ counterexampleR1 < 1 / 2`, yet `g₁'(0) > R₀ R_e`. -/
theorem erratum_L305_pulseG1_deriv_counterexample {R₀ : ℝ} (hR₀ : 0 < R₀) (S_e : ℝ) :
    Integrable counterexampleR1 ∧ (∀ v, 0 < counterexampleR1 v) ∧
      HasDerivAt (pulseG1 R₀ S_e counterexampleK1 counterexampleR1)
        (R₀ * ∫ v in Set.Iic 0, counterexampleK1Deriv (0 - v) * counterexampleR1 v) 0 ∧
      R₀ * ∫ v, counterexampleR1 v <
        deriv (pulseG1 R₀ S_e counterexampleK1 counterexampleR1) 0 := by
  obtain ⟨hK_norm, _, hK_deriv, _⟩ := isNormalizedKernel_counterexampleK1
  have hK := (isNormalizedKernel_iff counterexampleK1).mp hK_norm
  have hK_cont : Continuous counterexampleK1 :=
    isCrossImmunityKernel_continuous_of_hasDerivAt hK hK_deriv
  have hK'_bdd : ∀ z > 0, ‖counterexampleK1Deriv z‖ ≤ (301 : ℝ) := by
    intro z hz
    have hnn : 0 ≤ counterexampleK1Deriv z := by
      rw [counterexampleK1Deriv_apply]; positivity
    rw [Real.norm_of_nonneg hnn, counterexampleK1Deriv_apply]
    rcases le_or_gt z 1 with hz1 | hz1
    · have hnum : 1 + 300 * z ^ 2 ≤ 301 := by nlinarith [sq_nonneg z]
      have hden : (1 : ℝ) ≤ (1 + z + 100 * z ^ 3) ^ 2 := by
        have : (1 : ℝ) ≤ 1 + z + 100 * z ^ 3 := by
          have : 0 ≤ 100 * z ^ 3 := by positivity
          linarith
        nlinarith
      exact div_le_div₀ (by positivity) hnum (by norm_num) hden |>.trans (by norm_num)
    · have hnum : 1 + 300 * z ^ 2 ≤ 301 * z ^ 2 := by nlinarith
      have hz_le_cube : z ≤ z ^ 3 := by nlinarith
      have hden_rt : 100 * z ≤ 1 + z + 100 * z ^ 3 := by linarith
      have hden : 10000 * z ^ 2 ≤ (1 + z + 100 * z ^ 3) ^ 2 := by
        have : (100 * z) ^ 2 ≤ (1 + z + 100 * z ^ 3) ^ 2 := by nlinarith
        linarith
      have hdiv : (1 + 300 * z ^ 2) / (1 + z + 100 * z ^ 3) ^ 2 ≤
          (301 * z ^ 2) / (10000 * z ^ 2) :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      have hsimp : (301 * z ^ 2) / (10000 * z ^ 2) = 301 / 10000 := by
        field_simp [hz.ne']
      linarith
  obtain ⟨h1_int, h2_int⟩ := integrable_counterexampleR1_terms
  have hr_int : Integrable counterexampleR1 := by
    rw [counterexampleR1_def]; exact (h1_int.const_mul _).add (h2_int.const_mul _)
  have hr_pos : ∀ v, 0 < counterexampleR1 v := fun v ↦ by
    rw [counterexampleR1_apply]; positivity
  have hderiv0 : HasDerivAt (pulseG1 R₀ S_e counterexampleK1 counterexampleR1)
      (R₀ * ∫ v in Set.Iic 0, counterexampleK1Deriv (0 - v) * counterexampleR1 v) 0 :=
    hasDerivAt_pulseG1 (fun z hz ↦ hK.eq_zero_of_nonpos hz) hK_cont
      (fun z ↦ by rw [Real.norm_of_nonneg (hK.nonneg z)]; exact hK.le_one z)
      hK_deriv hK'_bdd hr_int 0
  have hint_R1_lt : ∫ v, counterexampleR1 v < 37 / 100 := by
    rw [integral_counterexampleR1_eq]
    have hsqrt_lt : Real.sqrt Real.pi < 18 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [Real.pi_lt_d2]
    nlinarith
  have hIic_int : IntegrableOn
      (fun v ↦ counterexampleK1Deriv (0 - v) * counterexampleR1 v) (Set.Iic 0) := by
    have hmeas : AEStronglyMeasurable
        (fun v ↦ counterexampleK1Deriv (0 - v) * counterexampleR1 v)
        (volume.restrict (Set.Iic 0)) := by
      have hm1 : Measurable (fun v : ℝ ↦ counterexampleK1Deriv (0 - v)) := by
        simp only [counterexampleK1Deriv_def]; fun_prop
      exact (hm1.aestronglyMeasurable.mul hr_int.aestronglyMeasurable).restrict
    refine (hr_int.norm.const_mul 301).integrableOn.mono' hmeas ?_
    rw [ae_restrict_iff' measurableSet_Iic]
    exact Eventually.of_forall fun v (hv : v ≤ 0) ↦ by
      rw [norm_mul]
      rcases hv.eq_or_lt with rfl | hlt
      · have h0 : ‖counterexampleK1Deriv (0 - 0)‖ ≤ 301 := by
          rw [sub_zero, counterexampleK1Deriv_apply]; norm_num
        exact mul_le_mul_of_nonneg_right h0 (norm_nonneg _)
      · exact mul_le_mul_of_nonneg_right (hK'_bdd (0 - v) (sub_pos.mpr hlt)) (norm_nonneg _)
  let S : Set ℝ := Set.Ioc (-1005 / 10000 : ℝ) (-995 / 10000)
  have hS_sub : S ⊆ Set.Iic 0 := fun v hv ↦ le_trans hv.2 (by norm_num)
  have hlow_S : (375 / 1000 : ℝ) ≤
      ∫ v in S, counterexampleK1Deriv (0 - v) * counterexampleR1 v := by
    have hlow := MeasureTheory.setIntegral_ge_of_const_le_real measurableSet_Ioc
      measure_Ioc_lt_top.ne (c := (375 : ℝ)) (fun v hv ↦ by
        have hz_lo : 995 / 10000 ≤ 0 - v := by linarith [hv.2]
        have hz_hi : 0 - v ≤ 1005 / 10000 := by linarith [hv.1]
        have hK'_ge : 5 / 2 ≤ counterexampleK1Deriv (0 - v) := by
          rw [counterexampleK1Deriv_apply, le_div_iff₀ (by positivity)]
          have h1 : (397 / 100 : ℝ) ≤ 1 + 300 * (0 - v) ^ 2 := by nlinarith
          have h2 : 0 - v + 100 * (0 - v) ^ 3 ≤ 1005 / 10000 + 100 * (1005 / 10000) ^ 3 := by
            have hc : (0 - v) ^ 3 ≤ (1005 / 10000 : ℝ) ^ 3 :=
              pow_le_pow_left₀ (by linarith) hz_hi 3
            linarith
          have hden : (1 + (0 - v) + 100 * (0 - v) ^ 3) ^ 2 ≤ (1203 / 1000 : ℝ) ^ 2 := by
            have h0 : 0 ≤ 1 + (0 - v) + 100 * (0 - v) ^ 3 := by positivity
            nlinarith
          nlinarith
        have hR_ge : (150 : ℝ) ≤ counterexampleR1 v := by
          rw [counterexampleR1_apply]
          have hsq_le : (v + 1 / 10) ^ 2 ≤ (5 / 10000 : ℝ) ^ 2 := by
            have habs : |v + 1 / 10| ≤ 5 / 10000 :=
              abs_le.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩
            nlinarith [sq_abs (v + 1 / 10)]
          have hexp_ge : (3 / 4 : ℝ) ≤ Real.exp (-1000000 * (v + 1 / 10) ^ 2) := by
            have hlin := Real.add_one_le_exp (-1 / 4 : ℝ)
            have hexp_mono : Real.exp (-1 / 4 : ℝ) ≤ Real.exp (-1000000 * (v + 1 / 10) ^ 2) :=
              Real.exp_le_exp.mpr (by nlinarith)
            linarith
          have ht1 : 0 ≤ (1 / 1000 : ℝ) * Real.exp (-v ^ 2) := by positivity
          linarith
        nlinarith) (hIic_int.mono_set hS_sub)
    rw [Real.volume_real_Ioc_of_le (by norm_num)] at hlow
    dsimp [S]; linarith
  have hIic_ge : (375 / 1000 : ℝ) ≤
      ∫ v in Set.Iic 0, counterexampleK1Deriv (0 - v) * counterexampleR1 v := by
    refine hlow_S.trans (MeasureTheory.setIntegral_mono_set hIic_int ?_ hS_sub.eventuallySubset)
    exact ae_of_all _ fun v ↦ mul_nonneg
      (by rw [counterexampleK1Deriv_apply]; positivity) (hr_pos v).le
  refine ⟨hr_int, hr_pos, hderiv0, ?_⟩
  rw [hderiv0.deriv]
  nlinarith

/-! ### Counterexample `K₂` (`arxiv-submission-01.tex:150, 282, 299, 775, 780`) -/

/-- Counterexample normalized kernel `K₂(z) = (1 - exp (-2 z)) / 2` (`z > 0`), `0` (`z ≤ 0`),
satisfying `i.)–iii.)` yet converging to `1 / 2` instead of `1` as `z → +∞`. -/
noncomputable def counterexampleK2 (z : ℝ) : ℝ :=
  if 0 < z then (1 - Real.exp (-2 * z)) / 2 else 0

/-- Unfolding formula for `counterexampleK2`. -/
theorem counterexampleK2_def :
    counterexampleK2 = fun z ↦ if 0 < z then (1 - Real.exp (-2 * z)) / 2 else 0 := by rfl

/-- Pointwise evaluation formula for `counterexampleK2`. -/
@[simp] theorem counterexampleK2_apply (z : ℝ) :
    counterexampleK2 z = if 0 < z then (1 - Real.exp (-2 * z)) / 2 else 0 := by rfl

/-- `counterexampleK2` satisfies `IsNormalizedKernel`, `K₂(z) → 1 / 2` as `z → +∞`, and
`K₂(z) ≤ 1 / 2` for all `z : ℝ`. -/
theorem isNormalizedKernel_counterexampleK2 :
    IsNormalizedKernel counterexampleK2 ∧ Tendsto counterexampleK2 atTop (𝓝 (1 / 2)) ∧
      ∀ z, counterexampleK2 z ≤ 1 / 2 := by
  have hle : ∀ z, counterexampleK2 z ≤ 1 / 2 := fun z ↦ by
    rw [counterexampleK2_apply]
    split_ifs with hz
    · linarith [Real.exp_pos (-2 * z)]
    · norm_num
  have hnorm : IsNormalizedKernel counterexampleK2 := by
    rw [isNormalizedKernel_iff, isCrossImmunityKernel_iff]
    refine ⟨fun z hz ↦ by simp [counterexampleK2_apply, not_lt.mpr hz],
      fun z hz ↦ ?_, fun x y hxy ↦ ?_, zero_lt_one, ?_⟩
    · rw [counterexampleK2_apply, ite_eq_left_iff.mpr (fun h ↦ (h hz).elim)]
      have hexp1 : Real.exp (-2 * z) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      exact ⟨by linarith, by linarith [Real.exp_pos (-2 * z)]⟩
    · rw [counterexampleK2_apply, counterexampleK2_apply]
      split_ifs with hx hy hy
      · linarith [Real.exp_le_exp.mpr (by linarith : -2 * y ≤ -2 * x)]
      · exact (not_lt.mpr (hxy.trans (not_lt.mp hy)) hx).elim
      · linarith [Real.exp_le_one_iff.mpr (by linarith : -2 * y ≤ 0)]
      · exact le_rfl
    · have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * u)) (-2 : ℝ) 0 := by
        have hl : HasDerivAt (fun u : ℝ ↦ -2 * u) (-2) 0 := by
          simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (-2 : ℝ)
        simpa using hl.exp
      have hd : HasDerivAt (fun u : ℝ ↦ (1 - Real.exp (-2 * u)) / 2) 1 0 := by
        have hsub := h1.const_sub 1
        simpa using (hsub.div_const 2).congr_deriv (by norm_num)
      have hslope := hd.tendsto_slope_zero_right
      refine hslope.congr' (eventually_of_mem self_mem_nhdsWithin fun z (hz : 0 < z) ↦ ?_)
      simp [counterexampleK2_apply, hz, smul_eq_mul, div_eq_inv_mul]
  have htop : Tendsto counterexampleK2 atTop (𝓝 (1 / 2)) := by
    have hexp : Tendsto (fun z : ℝ ↦ Real.exp (-2 * z)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp
        ((tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop zero_lt_two)).congr
          (fun z ↦ by simp))
    have hlim : Tendsto (fun z : ℝ ↦ (1 - Real.exp (-2 * z)) / 2) atTop (𝓝 ((1 - 0) / 2)) :=
      (tendsto_const_nhds.sub hexp).div_const 2
    rw [sub_zero] at hlim
    refine hlim.congr' (eventually_gt_atTop (0 : ℝ) |>.mono fun z (hz : 0 < z) ↦ ?_)
    rw [counterexampleK2_apply, ite_eq_left_iff.mpr (fun h ↦ (h hz).elim)]
  exact ⟨hnorm, htop, hle⟩

/-- Counterexample at `arxiv-submission-01.tex:282, 299`: for `K₂` (`K₂(∞) = 1 / 2`),
`R₀ = 2`, `S_e = 1 / 3`, `I_e = 1 / 3`, and `r_e(v) = 1 / 6 * exp(-|v|)` satisfy
`S_e + I_e + ∫ r_e = 1`, yet `g₁(u) ≤ 0` everywhere and `g₁` does not tend to
`R₀(1 - I_e) - 1 = 1 / 3`. -/
theorem erratum_L282_pulseG1_atTop_counterexample :
    let r_e : ℝ → ℝ := fun v ↦ (1 / 6) * Real.exp (-|v|)
    Integrable r_e ∧ (∀ v, 0 < r_e v) ∧ (1 / 3 : ℝ) + 1 / 3 + ∫ v, r_e v = 1 ∧
      (∀ u, pulseG1 2 (1 / 3) counterexampleK2 r_e u ≤ 0) ∧
      ¬ Tendsto (pulseG1 2 (1 / 3) counterexampleK2 r_e) atTop (𝓝 (2 * (1 - 1 / 3) - 1)) := by
  intro r_e
  have hK2 := (isNormalizedKernel_iff counterexampleK2).mp isNormalizedKernel_counterexampleK2.1
  have hr_int : Integrable r_e := integrable_exp_neg_abs.const_mul (1 / 6)
  have hr_pos : ∀ v, 0 < r_e v := fun v ↦ by dsimp [r_e]; positivity
  have hint_eq : ∫ v, r_e v = 1 / 3 := by
    dsimp [r_e]; rw [integral_const_mul, integral_exp_neg_abs]; norm_num
  have hcons : (1 / 3 : ℝ) + 1 / 3 + ∫ v, r_e v = 1 := by linarith
  have hK2_le := isNormalizedKernel_counterexampleK2.2.2
  have hg_le : ∀ u, pulseG1 2 (1 / 3) counterexampleK2 r_e u ≤ 0 := fun u ↦ by
    rw [pulseG1_apply]
    have h1 : ∫ v in Set.Iic u, counterexampleK2 (u - v) * r_e v ≤
        ∫ v in Set.Iic u, (1 / 2 : ℝ) * r_e v := by
      refine setIntegral_mono_on ?_ (hr_int.const_mul (1 / 2)).integrableOn measurableSet_Iic
        fun v _ ↦ mul_le_mul_of_nonneg_right (hK2_le _) (hr_pos v).le
      have hm : Measurable (fun v : ℝ ↦ counterexampleK2 (u - v)) :=
        Measurable.ite (measurableSet_lt measurable_const (measurable_const.sub measurable_id))
          (by fun_prop) measurable_const
      refine (hr_int.norm.const_mul 1).integrableOn.mono'
        ((hm.aestronglyMeasurable.mul hr_int.aestronglyMeasurable).restrict) ?_
      exact Eventually.of_forall fun v ↦ by
        rw [norm_mul, Real.norm_of_nonneg (hK2.nonneg _), one_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hK2.le_one _)
    have h2 : ∫ v in Set.Iic u, (1 / 2 : ℝ) * r_e v ≤ (1 / 2 : ℝ) * ∫ v, r_e v := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left
        (setIntegral_le_integral hr_int (Eventually.of_forall fun v ↦ (hr_pos v).le))
        (by norm_num)
    linarith [h1.trans h2]
  have hnot_lim :
      ¬ Tendsto (pulseG1 2 (1 / 3) counterexampleK2 r_e) atTop (𝓝 (2 * (1 - 1 / 3) - 1)) := by
    intro hlim
    have hle := le_of_tendsto hlim (Eventually.of_forall hg_le)
    norm_num at hle
  exact ⟨hr_int, hr_pos, hcons, hg_le, hnot_lim⟩

/-- Counterexample at `arxiv-submission-01.tex:150, 775, 780`: since `K₂(z) ≤ 1 / 2`,
`2 ≤ ζ * smallMFuncK K₂ ζ` for every `ζ > 0`, so `ζ K₂(ζ)` does not tend to `1` as `ζ → 0⁺`
and `ζ K₂(ζ) = (R₀ - w) / (1 - w)` has no root for `(R₀, w) = (3 / 2, 0)`. -/
theorem erratum_L775_smallM_nonlinear_counterexample :
    (∀ ζ > (0 : ℝ), 2 ≤ ζ * smallMFuncK counterexampleK2 ζ) ∧
      ¬ Tendsto (fun ζ : ℝ ↦ ζ * smallMFuncK counterexampleK2 ζ) (𝓝[>] 0) (𝓝 1) ∧
      ¬ ∃ ζ > (0 : ℝ), ζ * smallMFuncK counterexampleK2 ζ = (3 / 2 - 0) / (1 - 0) := by
  have hK2 := (isNormalizedKernel_iff counterexampleK2).mp isNormalizedKernel_counterexampleK2.1
  have hle := isNormalizedKernel_counterexampleK2.2.2
  have hge2 : ∀ ζ > (0 : ℝ), 2 ≤ ζ * smallMFuncK counterexampleK2 ζ := fun ζ hζ ↦ by
    rw [mul_smallMFuncK_eq_integral_div counterexampleK2 hζ]
    have hint1 : IntegrableOn (fun u : ℝ ↦ Real.exp (-u / 2)) (Set.Ioi 0) :=
      (integrableOn_exp_mul_Ioi (a := (-1 / 2 : ℝ)) (by norm_num) 0).congr_fun
        (fun u _ ↦ by dsimp only; ring_nf) measurableSet_Ioi
    have hint2 : IntegrableOn (fun u : ℝ ↦ Real.exp (-∫ z in (0 : ℝ)..u, counterexampleK2 (z / ζ)))
        (Set.Ioi 0) := by
      have hm := (integrableOn_Ioi_comp_mul_left_iff
        (fun v ↦ Real.exp (-ζ * ∫ w in (0 : ℝ)..v, counterexampleK2 w)) 0 (inv_pos.mpr hζ)).mpr
        (by simpa [mul_zero] using
          integrableOn_smallMFuncK isNormalizedKernel_counterexampleK2.1 hζ)
      refine hm.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
      have hdiv := intervalIntegral.integral_comp_div (f := counterexampleK2) (a := (0 : ℝ))
        (b := u) hζ.ne'
      rw [zero_div, smul_eq_mul] at hdiv
      dsimp only; rw [inv_mul_eq_div, neg_mul, ← hdiv]
    have hval : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u / 2) = 2 := by
      have h1 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u / 2) =
          ∫ u in Set.Ioi (0 : ℝ), Real.exp ((-1 / 2 : ℝ) * u) :=
        setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by ring_nf
      rw [h1, integral_exp_mul_Ioi (by norm_num) 0, mul_zero, Real.exp_zero]; norm_num
    rw [← hval]
    refine MeasureTheory.setIntegral_mono_on hint1 hint2 measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    refine Real.exp_le_exp.mpr ?_
    have hΦ : ∫ z in (0 : ℝ)..u, counterexampleK2 (z / ζ) ≤ ∫ _ in (0 : ℝ)..u, (1 / 2 : ℝ) :=
      intervalIntegral.integral_mono_on hu.le
        ((hK2.monotone.comp fun _ _ h ↦ div_le_div_of_nonneg_right h hζ.le).intervalIntegrable)
        intervalIntegrable_const fun z _ ↦ hle _
    have hΦ' : ∫ z in (0 : ℝ)..u, counterexampleK2 (z / ζ) ≤ u / 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hΦ
      linarith
    linarith
  refine ⟨hge2, fun hlim ↦ ?_, ?_⟩
  · have h2le1 : (2 : ℝ) ≤ 1 :=
      ge_of_tendsto hlim (eventually_of_mem self_mem_nhdsWithin fun ζ hζ ↦ hge2 ζ hζ)
    norm_num at h2le1
  · rintro ⟨ζ, hζ, heq⟩
    have := hge2 ζ hζ
    linarith

end

end Papers.arxiv_2609_30515
