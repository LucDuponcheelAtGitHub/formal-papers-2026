module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masakazu Kato, Hiroyuki Takamura, Kyouhei
   Wakasa, "A revisit via slicing method on a quadratic semilinear wave equation in two space
   dimensions", arXiv:2605.07290 (v2), https://arxiv.org/abs/2605.07290. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_07290.FrameAndLinear

import PaperLib.MeasureTheory.Integral.MovingBoundaryLeibniz
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Slicing Iteration Estimates for 2D Quadratic Semilinear Waves

This module formalizes the Section 2 slicing iteration argument from Kato–Takamura–Wakasa,
"A revisit via slicing method on a quadratic semilinear wave equation in two space dimensions"
(`arXiv:2605.07290v2`), establishing the first logarithmic iteration step,
the inductive step on nested sliced domains, and
the doubly-exponential lower bound on the limiting sliced domain `Σ_∞`, under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2605_07290.slicingConstE` and `Papers.arxiv_2605_07290.firstIterConst`:
  the recurrence constant `E = min(1, √2 D / (2⁵ · 3))` and initial constant
  `C₁ = (√2 D B² / 9) ε²`.
* `Papers.arxiv_2605_07290.integral_sub_div_eq_integral_log` and
  `Papers.arxiv_2605_07290.first_step_estimate`: integration-by-parts identity for the
  characteristic `β`-integral and the first sliced spherical-mean lower bound.
* `Papers.arxiv_2605_07290.inductive_step_single` and
  `Papers.arxiv_2605_07290.inductive_step_estimate`: single-step slicing upgrade
  and inductive spherical-mean lower bound on `Σ_j` for all `j ≥ 1`.
* `Papers.arxiv_2605_07290.slicingFunctional`,
  `Papers.arxiv_2605_07290.limit_domain_pow_estimate`, and
  `Papers.arxiv_2605_07290.limit_domain_estimate`: the blow-up functional `I(r, t)` and the
  doubly-exponential lower bound on `Σ_∞`.

## Source correspondence

* `Japan-Spain_KTW_arxiv_revised.tex` (`arXiv:2605.07290v2`):
  `\label{est:1}`, `\label{j+1}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_07290

open PlanarWave TauCeti MeasureTheory Metric Set Filter Topology

/-! ### Iteration constants `E` and `C₁` -/

section IterationConstants

/-- The slicing recurrence constant `E = min(1, √2 D / (2⁵ · 3))`. -/
def slicingConstE : ℝ := min 1 (Real.sqrt 2 * slicingConstD / (2 ^ 5 * 3))

/-- Definitional unfolding of `slicingConstE`. -/
theorem slicingConstE_def :
    slicingConstE = min 1 (Real.sqrt 2 * slicingConstD / (2 ^ 5 * 3)) := by rfl

/-- Positivity of `slicingConstE`. -/
theorem slicingConstE_pos : 0 < slicingConstE := by
  rw [slicingConstE_def]
  refine lt_min zero_lt_one ?_
  have hD : 0 < slicingConstD := slicingConstD_pos
  positivity

/-- `slicingConstE` is bounded above by `1`. -/
theorem slicingConstE_le_one : slicingConstE ≤ 1 := by
  rw [slicingConstE_def]
  exact min_le_left _ _

/-- `slicingConstE` is bounded above by `√2 D / (2⁵ · 3)`. -/
theorem slicingConstE_le_div :
    slicingConstE ≤ Real.sqrt 2 * slicingConstD / (2 ^ 5 * 3) := by
  rw [slicingConstE_def]
  exact min_le_right _ _

/-- The initial iteration constant `C₁ = (√2 D B² / 9) ε²`. -/
def firstIterConst (B ε : ℝ) : ℝ :=
  (Real.sqrt 2 * slicingConstD * B ^ 2 / 9) * ε ^ 2

/-- Unapplied definitional equality for `firstIterConst`. -/
theorem firstIterConst_def :
    firstIterConst = fun B ε ↦ (Real.sqrt 2 * slicingConstD * B ^ 2 / 9) * ε ^ 2 := by rfl

/-- Pointwise evaluation of `firstIterConst`. -/
@[simp]
theorem firstIterConst_apply (B ε : ℝ) :
    firstIterConst B ε = (Real.sqrt 2 * slicingConstD * B ^ 2 / 9) * ε ^ 2 := by rfl

/-- Positivity of `firstIterConst B ε` for `B > 0` and `ε > 0`. -/
theorem firstIterConst_pos {B ε : ℝ} (hB : 0 < B) (hε : 0 < ε) :
    0 < firstIterConst B ε := by
  rw [firstIterConst_apply]
  have hD : 0 < slicingConstD := slicingConstD_pos
  positivity

end IterationConstants

/-! ### Characteristic slice geometry and integral helpers -/

section CharacteristicHelpers

private lemma characteristicPoint_mem_slicedDomain {M T r t α β : ℝ} {j : ℕ}
    (hM : 0 < M) (hp : (r, t) ∈ slicedDomain M T j)
    (hβ : β ∈ Set.Icc (slicer j * M) (t - r))
    (hα : α ∈ Set.Icc (2 * (t - r) + β) (3 * (t - r))) :
    ((α - β) / 2, (α + β) / 2) ∈ slicedDomain M T j := by
  simp only [mem_slicedDomain] at hp ⊢
  rcases hp with ⟨hr_pos, ht0, htT, hlj_le, htr_le_r⟩
  have hlj1 : 1 ≤ slicer j := slicer_ge_one j
  have hljM_pos : 0 < slicer j * M := by positivity
  have hβ_pos : 0 < β := hljM_pos.trans_le hβ.1
  refine ⟨by linarith [hα.1], by linarith [hα.1, hβ_pos], ?_,
    by linarith [hβ.1], by linarith [hα.1, hβ.2]⟩
  linarith [hα.2, hβ.2, htr_le_r]

private lemma inner_inv_integral_ge {y β : ℝ} (hy : 0 < y) (hβ0 : 0 ≤ β) (hβy : β ≤ y) :
    (y - β) / (3 * y) ≤ ∫ α in (2 * y + β)..(3 * y), α⁻¹ := by
  have hlow_pos : 0 < 2 * y + β := by linarith
  have hle : 2 * y + β ≤ 3 * y := by linarith
  have hcont : ContinuousOn (fun α : ℝ ↦ α⁻¹) (Set.Icc (2 * y + β) (3 * y)) :=
    continuousOn_inv₀.mono fun α hα ↦ (hlow_pos.trans_le hα.1).ne'
  have hmono : ∫ _α in (2 * y + β)..(3 * y), (3 * y)⁻¹ ≤ ∫ α in (2 * y + β)..(3 * y), α⁻¹ :=
    intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (hcont.intervalIntegrable_of_Icc hle) fun α hα ↦ inv_anti₀ (hlow_pos.trans_le hα.1) hα.2
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  exact (show (y - β) / (3 * y) = (3 * y - (2 * y + β)) * (3 * y)⁻¹ by ring).trans_le hmono

private lemma slicing_frame_beta_reduction {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    {ε T k M r t : ℝ} {j : ℕ} {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} {w : ℝ → ℝ}
    (hk : 1 ≤ k) (hkM : 2 * k ≤ M) (hε : 0 < ε)
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g) (hu : IsQuadraticWaveSol f g ε T u)
    (hlin0 : 0 ≤ TauCeti.sphericalMean (fun y ↦ PlanarWave.wavePoisson2D f g t y) r 0)
    (hp : (r, t) ∈ slicedDomain M T j)
    (hw_cont : ContinuousOn w (Set.Icc (slicer j * M) (t - r)))
    (hw_nn : ∀ β ∈ Set.Icc (slicer j * M) (t - r), 0 ≤ w β)
    (hw_le : ∀ β ∈ Set.Icc (slicer j * M) (t - r),
      ∀ α ∈ Set.Icc (2 * (t - r) + β) (3 * (t - r)),
        w β * α⁻¹ ≤
          TauCeti.sphericalMean (fun y ↦ u y ((α + β) / 2)) ((α - β) / 2) 0 ^ 2) :
    (Real.sqrt 2 * slicingConstD / (3 * Real.sqrt (t + r) * Real.sqrt (t - r))) *
        ∫ β in (slicer j * M)..(t - r), (t - r - β) * w β ≤
      TauCeti.sphericalMean (fun y ↦ u y t) r 0 := by
  have hM_pos : 0 < M := by linarith
  have hframe := slicing_frame_ineq hk hkM hε hf hg hu hlin0 hp
  simp only [mem_slicedDomain] at hp
  rcases hp with ⟨hr_pos, ht0, htT, hlj_le, htr_le_r⟩
  have hlj1 : 1 ≤ slicer j := slicer_ge_one j
  have hljM_pos : 0 < slicer j * M := by positivity
  have htr_pos : 0 < t - r := hljM_pos.trans_le hlj_le
  have h3tr_le : 3 * (t - r) ≤ t + r := by linarith
  let Φ : ℝ × ℝ → ℝ := fun p ↦ TauCeti.sphericalMean (fun y ↦ u y p.2) p.1 0 ^ 2
  have hΦ_cont : ContinuousOn Φ (Set.Icc 0 (t + r) ×ˢ Set.Icc 0 t) :=
    (continuousOn_sphericalMean_of_isQuadraticWaveSol hu htT).pow 2
  let G : ℝ → ℝ → ℝ := fun α β ↦ Real.sqrt (α - β) * Φ ((α - β) / 2, (α + β) / 2)
  let Rect : Set (ℝ × ℝ) :=
    Set.Icc (2 * (t - r) + slicer j * M) (3 * (t - r)) ×ˢ Set.Icc (slicer j * M) (t - r)
  have hG_cont : ContinuousOn (Function.uncurry G) Rect := by
    have hmap : ContinuousOn (fun q : ℝ × ℝ ↦ ((q.1 - q.2) / 2, (q.1 + q.2) / 2)) Rect :=
      (((continuous_fst.sub continuous_snd).div_const 2).prodMk
        ((continuous_fst.add continuous_snd).div_const 2)).continuousOn
    refine (Real.continuous_sqrt.comp (continuous_fst.sub continuous_snd)).continuousOn.mul
      (hΦ_cont.comp hmap fun ⟨α, β⟩ ⟨hα, hβ⟩ ↦ ?_)
    exact ⟨⟨by linarith [hα.1, hβ.2], by linarith [hα.2, hβ.1, h3tr_le]⟩,
      ⟨by linarith [hα.1, hβ.1], by linarith [hα.2, hβ.2, htr_le_r]⟩⟩
  have hlow_map : MapsTo (fun β : ℝ ↦ 2 * (t - r) + β) (Set.Icc (slicer j * M) (t - r))
      (Set.Icc (2 * (t - r) + slicer j * M) (3 * (t - r))) :=
    fun β hβ ↦ ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  have hH_cont : ContinuousOn (fun β ↦ ∫ α in (2 * (t - r) + β)..(3 * (t - r)), G α β)
      (Set.Icc (slicer j * M) (t - r)) :=
    intervalIntegral.continuousOn_integral_of_continuousOn hG_cont
      (continuous_const.add continuous_id).continuousOn continuousOn_const hlow_map
      (fun _ _ ↦ ⟨by linarith [hlj_le], le_rfl⟩)
  let L_inner : ℝ → ℝ := fun β ↦
    (Real.sqrt 2 / (3 * Real.sqrt (t - r))) * ((t - r - β) * w β)
  have hL_cont : ContinuousOn L_inner (Set.Icc (slicer j * M) (t - r)) :=
    continuousOn_const.mul (((continuous_const.sub continuous_id).continuousOn).mul hw_cont)
  have houter_ge : ∫ β in (slicer j * M)..(t - r), L_inner β ≤
      ∫ β in (slicer j * M)..(t - r), ∫ α in (2 * (t - r) + β)..(3 * (t - r)), G α β := by
    refine intervalIntegral.integral_mono_on hlj_le
      (hL_cont.intervalIntegrable_of_Icc hlj_le)
      (hH_cont.intervalIntegrable_of_Icc hlj_le) fun β hβ ↦ ?_
    have hβ_pos : 0 < β := hljM_pos.trans_le hβ.1
    have hα_le : 2 * (t - r) + β ≤ 3 * (t - r) := by linarith [hβ.2]
    have hα_pos : ∀ α ∈ Set.Icc (2 * (t - r) + β) (3 * (t - r)), 0 < α :=
      fun α hα ↦ by linarith [hα.1]
    have hlow_int : IntervalIntegrable
        (fun α : ℝ ↦ (Real.sqrt (2 * (t - r)) * w β) * α⁻¹)
        volume (2 * (t - r) + β) (3 * (t - r)) :=
      ((continuousOn_inv₀.mono fun α hα ↦ (hα_pos α hα).ne').const_mul
        _).intervalIntegrable_of_Icc hα_le
    have hG_slice : IntervalIntegrable (fun α ↦ G α β) volume (2 * (t - r) + β) (3 * (t - r)) :=
      intervalIntegral.intervalIntegrable_slice_left hG_cont (hlow_map hβ)
        ⟨by linarith [hlj_le], le_rfl⟩ hβ
    have hinner_pt : ∫ α in (2 * (t - r) + β)..(3 * (t - r)),
          (Real.sqrt (2 * (t - r)) * w β) * α⁻¹ ≤
        ∫ α in (2 * (t - r) + β)..(3 * (t - r)), G α β := by
      refine intervalIntegral.integral_mono_on hα_le hlow_int hG_slice fun α hα ↦ ?_
      have hα_pos' : 0 < α := hα_pos α hα
      have hsqrt_ge : Real.sqrt (2 * (t - r)) ≤ Real.sqrt (α - β) :=
        Real.sqrt_le_sqrt (by linarith [hα.1])
      calc (Real.sqrt (2 * (t - r)) * w β) * α⁻¹
          = Real.sqrt (2 * (t - r)) * (w β * α⁻¹) := by ring
        _ ≤ Real.sqrt (α - β) * Φ ((α - β) / 2, (α + β) / 2) :=
            mul_le_mul hsqrt_ge (hw_le β hβ α hα)
              (mul_nonneg (hw_nn β hβ) (inv_nonneg.mpr hα_pos'.le)) (Real.sqrt_nonneg _)
    rw [intervalIntegral.integral_const_mul] at hinner_pt
    have hinv := inner_inv_integral_ge htr_pos hβ_pos.le hβ.2
    have hstep : L_inner β ≤ (Real.sqrt (2 * (t - r)) * w β) *
        ∫ α in (2 * (t - r) + β)..(3 * (t - r)), α⁻¹ := by
      have h1 : L_inner β =
          (Real.sqrt (2 * (t - r)) * w β) * ((t - r - β) / (3 * (t - r))) := by
        dsimp only [L_inner]
        have hsqrt2 : Real.sqrt (2 * (t - r)) = Real.sqrt 2 * Real.sqrt (t - r) :=
          Real.sqrt_mul zero_le_two (t - r)
        have hsr : Real.sqrt (t - r) ≠ 0 := (Real.sqrt_pos.mpr htr_pos).ne'
        have hsq : Real.sqrt (t - r) ^ 2 = t - r := Real.sq_sqrt htr_pos.le
        rw [hsqrt2]
        field_simp [htr_pos.ne', hsr]
        linear_combination (w β * (t - r - β)) * hsq.symm
      rw [h1]
      exact mul_le_mul_of_nonneg_left hinv (mul_nonneg (Real.sqrt_nonneg _) (hw_nn β hβ))
    exact hstep.trans hinner_pt
  have hL_pull : ∫ β in (slicer j * M)..(t - r), L_inner β =
      (Real.sqrt 2 / (3 * Real.sqrt (t - r))) *
        ∫ β in (slicer j * M)..(t - r), (t - r - β) * w β := by
    dsimp only [L_inner]
    exact intervalIntegral.integral_const_mul _ _
  have hD_nn : 0 ≤ slicingConstD := slicingConstD_pos.le
  calc (Real.sqrt 2 * slicingConstD / (3 * Real.sqrt (t + r) * Real.sqrt (t - r))) *
          ∫ β in (slicer j * M)..(t - r), (t - r - β) * w β
      = (slicingConstD / Real.sqrt (t + r)) *
          ((Real.sqrt 2 / (3 * Real.sqrt (t - r))) *
            ∫ β in (slicer j * M)..(t - r), (t - r - β) * w β) := by ring
    _ = (slicingConstD / Real.sqrt (t + r)) *
          ∫ β in (slicer j * M)..(t - r), L_inner β := by rw [← hL_pull]
    _ ≤ (slicingConstD / Real.sqrt (t + r)) *
          ∫ β in (slicer j * M)..(t - r),
            ∫ α in (2 * (t - r) + β)..(3 * (t - r)), G α β :=
        mul_le_mul_of_nonneg_left houter_ge (by positivity)
    _ ≤ TauCeti.sphericalMean (fun y ↦ u y t) r 0 := hframe

/-- Integration-by-parts identity for the characteristic `β`-integral: for `a > 0` and `b > 0`,
`∫ β in a..b, (b - β) / β = ∫ β in a..b, log (β / a)`. -/
theorem integral_sub_div_eq_integral_log {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ β in a..b, (b - β) / β = ∫ β in a..b, Real.log (β / a) := by
  have hpos : ∀ β ∈ Set.uIcc a b, 0 < β := fun β hβ ↦
    (lt_min ha hb).trans_le hβ.1
  have hu : ∀ β ∈ Set.uIcc a b, HasDerivAt (fun x ↦ b - x) (-1) β := by
    intro β _
    rw [show (-1 : ℝ) = 0 - 1 by norm_num]
    exact (hasDerivAt_const β b).sub (hasDerivAt_id' β)
  have hv : ∀ β ∈ Set.uIcc a b, HasDerivAt (fun x ↦ Real.log (x / a)) β⁻¹ β := by
    intro β hβ
    have hβ_pos : 0 < β := hpos β hβ
    have hd : HasDerivAt (fun x ↦ x / a) (1 / a) β := (hasDerivAt_id' β).div_const a
    have hlog := hd.log (div_pos hβ_pos ha).ne'
    convert hlog using 1
    field_simp [ha.ne', hβ_pos.ne']
  have hu' : IntervalIntegrable (fun _ : ℝ ↦ (-1 : ℝ)) volume a b := intervalIntegrable_const
  have hv' : IntervalIntegrable (fun β : ℝ ↦ β⁻¹) volume a b :=
    (continuousOn_inv₀.mono fun β hβ ↦ (hpos β hβ).ne').intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu' hv'
  have hcongr : ∫ β in a..b, (b - β) / β = ∫ β in a..b, (b - β) * β⁻¹ :=
    intervalIntegral.integral_congr fun β _ ↦ div_eq_mul_inv (b - β) β
  rw [hcongr, hibp, sub_self, zero_mul, div_self ha.ne', Real.log_one, mul_zero, sub_zero]
  simp [neg_mul]

end CharacteristicHelpers

/-! ### First iteration step -/

section FirstStep

private lemma first_step_beta_integral_ge {M y : ℝ} (hM : 0 < M) (hy : slicer 1 * M ≤ y) :
    (1 - slicer 0 / slicer 1) * y * Real.log (y / (slicer 1 * M)) ≤
      ∫ β in (slicer 0 * M)..y, (y - β) / β := by
  have hl0 : slicer 0 = 1 := slicer_zero
  have hl1 : slicer 1 = 3 / 2 := by rw [slicer_succ, slicer_zero]; norm_num
  have ha : 0 < slicer 0 * M := by rw [hl0]; linarith
  have hy_pos : 0 < y := by nlinarith
  rw [integral_sub_div_eq_integral_log ha hy_pos]
  set β₀ : ℝ := slicer 0 * y / slicer 1
  have hβ₀_ge : slicer 0 * M ≤ β₀ := by
    dsimp only [β₀]; have hy' : (3 / 2 : ℝ) * M ≤ y := by rwa [hl1] at hy
    rw [hl0, hl1]; linarith
  have hβ₀_le : β₀ ≤ y := by dsimp only [β₀]; rw [hl0, hl1]; linarith
  have hlog_cont : ContinuousOn (fun β : ℝ ↦ Real.log (β / (slicer 0 * M)))
      (Set.Icc (slicer 0 * M) y) :=
    ContinuousOn.log (continuous_id.div_const _).continuousOn fun β hβ ↦
      (div_pos (ha.trans_le hβ.1) ha).ne'
  have hlog_nn : ∀ β ∈ Set.Icc (slicer 0 * M) y, 0 ≤ Real.log (β / (slicer 0 * M)) :=
    fun _ hβ ↦ Real.log_nonneg ((one_le_div ha).mpr hβ.1)
  have hslice : ∫ β in β₀..y, Real.log (β / (slicer 0 * M)) ≤
      ∫ β in (slicer 0 * M)..y, Real.log (β / (slicer 0 * M)) :=
    intervalIntegral.integral_mono_interval hβ₀_ge hβ₀_le le_rfl
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with β hβ
          exact hlog_nn β (Ioc_subset_Icc_self hβ))
      (hlog_cont.intervalIntegrable_of_Icc (hβ₀_ge.trans hβ₀_le))
  have hconst_le : ∫ _β in β₀..y, Real.log (y / (slicer 1 * M)) ≤
      ∫ β in β₀..y, Real.log (β / (slicer 0 * M)) := by
    refine intervalIntegral.integral_mono_on hβ₀_le intervalIntegrable_const
      ((hlog_cont.mono (Icc_subset_Icc_left hβ₀_ge)).intervalIntegrable_of_Icc hβ₀_le)
      fun β hβ ↦ Real.log_le_log (div_pos hy_pos (by positivity)) ?_
    calc y / (slicer 1 * M) = (slicer 0 * y / slicer 1) / (slicer 0 * M) := by
          rw [hl0, hl1]; field_simp [hM.ne']
      _ ≤ β / (slicer 0 * M) := div_le_div_of_nonneg_right hβ.1 ha.le
  rw [intervalIntegral.integral_const, smul_eq_mul] at hconst_le
  have hlen : y - β₀ = (1 - slicer 0 / slicer 1) * y := by dsimp only [β₀]; ring
  rw [hlen] at hconst_le
  exact hconst_le.trans hslice

/-- First slicing iteration estimate: under the free linear spherical-mean lower bound on `Σ₀`,
any classical solution `u` of the 2D quadratic wave IVP satisfies
`(C₁ / √(t + r)) ((t - r) / (l₁ M))^{1/2} log((t - r) / (l₁ M)) ≤ ũ(r, t)` on `Σ₁`. -/
theorem first_step_estimate {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {ε T k M B r t : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hk : 1 ≤ k) (hkM : 2 * k ≤ M) (hB : 0 < B)
    (hε : 0 < ε) (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g)
    (hu : IsQuadraticWaveSol f g ε T u)
    (hlin : ∀ r' t' : ℝ, (r', t') ∈ slicedDomain M T 0 →
      B / (Real.sqrt (t' + r') * Real.sqrt (t' - r')) ≤
        TauCeti.sphericalMean (fun y ↦ PlanarWave.wavePoisson2D f g t' y) r' 0)
    (hp : (r, t) ∈ slicedDomain M T 1) :
    (firstIterConst B ε / Real.sqrt (t + r)) *
        ((t - r) / (slicer 1 * M)) ^ (1 / 2 : ℝ) *
        Real.log ((t - r) / (slicer 1 * M)) ≤
      TauCeti.sphericalMean (fun y ↦ u y t) r 0 := by
  have hM2 : 2 ≤ M := by linarith
  have hM_pos : 0 < M := by linarith
  have hp0 : (r, t) ∈ slicedDomain M T 0 := slicedDomain_succ_subset hM_pos.le 0 hp
  simp only [mem_slicedDomain] at hp
  rcases hp with ⟨hr_pos, ht0, htT, hl1_le, htr_le_r⟩
  have hl0 : slicer 0 = 1 := slicer_zero
  have hl1 : slicer 1 = 3 / 2 := by
    rw [slicer_succ, slicer_zero]
    norm_num
  have hl0M_pos : 0 < slicer 0 * M := by rw [hl0]; linarith
  have hk_le_l0M : k ≤ slicer 0 * M := by rw [hl0]; linarith
  have htr_pos : 0 < t - r := by nlinarith
  have htr_add_pos : 0 < t + r := by linarith
  have hlin_rt : 0 ≤ TauCeti.sphericalMean (fun y ↦ PlanarWave.wavePoisson2D f g t y) r 0 :=
    (div_nonneg hB.le (by positivity)).trans (hlin r t hp0)
  let w : ℝ → ℝ := fun β ↦ B ^ 2 * ε ^ 2 / β
  have hw_cont : ContinuousOn w (Set.Icc (slicer 0 * M) (t - r)) :=
    continuousOn_const.div continuousOn_id fun β hβ ↦ (hl0M_pos.trans_le hβ.1).ne'
  have hw_nn : ∀ β ∈ Set.Icc (slicer 0 * M) (t - r), 0 ≤ w β := fun β hβ ↦
    div_nonneg (by positivity) (hl0M_pos.le.trans hβ.1)
  have hw_le : ∀ β ∈ Set.Icc (slicer 0 * M) (t - r),
      ∀ α ∈ Set.Icc (2 * (t - r) + β) (3 * (t - r)),
        w β * α⁻¹ ≤
          TauCeti.sphericalMean (fun y ↦ u y ((α + β) / 2)) ((α - β) / 2) 0 ^ 2 := by
    intro β hβ α hα
    have hβ_pos : 0 < β := hl0M_pos.trans_le hβ.1
    have hα_pos : 0 < α := by linarith [hα.1]
    have hmem0 := characteristicPoint_mem_slicedDomain hM_pos hp0 hβ hα
    have hlin_pt := hlin ((α - β) / 2) ((α + β) / 2) hmem0
    have hsum : (α + β) / 2 + (α - β) / 2 = α := by ring
    have hdiff : (α + β) / 2 - (α - β) / 2 = β := by ring
    rw [hsum, hdiff] at hlin_pt
    have htriv := trivial_linear_lower_bound hk hf hg hu
      (by rw [hdiff]; exact hk_le_l0M.trans hβ.1)
      (by linarith [hα.1, hβ.2])
      ⟨by linarith [hα.1, hβ_pos], by linarith [hα.2, hβ.2, htr_le_r, htT]⟩
    have hu_ge : ε * (B / (Real.sqrt α * Real.sqrt β)) ≤
        TauCeti.sphericalMean (fun y ↦ u y ((α + β) / 2)) ((α - β) / 2) 0 :=
      (mul_le_mul_of_nonneg_left hlin_pt hε.le).trans htriv
    have h1 : (ε * (B / (Real.sqrt α * Real.sqrt β))) ^ 2 = w β * α⁻¹ := by
      dsimp only [w]
      rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt hα_pos.le, Real.sq_sqrt hβ_pos.le]
      field_simp [hα_pos.ne', hβ_pos.ne']
    rw [← h1]
    exact pow_le_pow_left₀ (by positivity) hu_ge 2
  have hred := slicing_frame_beta_reduction hk hkM hε hf hg hu hlin_rt hp0 hw_cont hw_nn hw_le
  have hpull : ∫ β in (slicer 0 * M)..(t - r), (t - r - β) * w β =
      B ^ 2 * ε ^ 2 * ∫ β in (slicer 0 * M)..(t - r), (t - r - β) / β := by
    have hfun : (fun β ↦ (t - r - β) * w β) =
        fun β ↦ (B ^ 2 * ε ^ 2) * ((t - r - β) / β) := by
      ext β; dsimp only [w]; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  have hbeta := first_step_beta_integral_ge hM_pos hl1_le
  have hl1M_ge_one : 1 ≤ slicer 1 * M := by rw [hl1]; linarith
  have hquot_ge_one : 1 ≤ (t - r) / (slicer 1 * M) :=
    (one_le_div (by positivity)).mpr hl1_le
  have hlog_nn : 0 ≤ Real.log ((t - r) / (slicer 1 * M)) := Real.log_nonneg hquot_ge_one
  have hrpow_le : ((t - r) / (slicer 1 * M)) ^ (1 / 2 : ℝ) ≤ Real.sqrt (t - r) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_sqrt (div_le_self htr_pos.le hl1M_ge_one)
  have hD_nn : 0 ≤ slicingConstD := slicingConstD_pos.le
  have halg : (Real.sqrt 2 * slicingConstD / (3 * Real.sqrt (t + r) * Real.sqrt (t - r))) *
        (B ^ 2 * ε ^ 2 * ((1 - slicer 0 / slicer 1) * (t - r) *
          Real.log ((t - r) / (slicer 1 * M)))) =
      (firstIterConst B ε / Real.sqrt (t + r)) * Real.sqrt (t - r) *
        Real.log ((t - r) / (slicer 1 * M)) := by
    have h13 : 1 - slicer 0 / slicer 1 = 1 / 3 := by rw [hl0, hl1]; norm_num
    rw [firstIterConst_apply, h13]
    have hsr : Real.sqrt (t - r) ≠ 0 := (Real.sqrt_pos.mpr htr_pos).ne'
    have hst : Real.sqrt (t + r) ≠ 0 := (Real.sqrt_pos.mpr htr_add_pos).ne'
    have hsq : Real.sqrt (t - r) ^ 2 = t - r := Real.sq_sqrt htr_pos.le
    field_simp [hsr, hst]
    rw [hsq]
    ring
  calc (firstIterConst B ε / Real.sqrt (t + r)) *
          ((t - r) / (slicer 1 * M)) ^ (1 / 2 : ℝ) *
          Real.log ((t - r) / (slicer 1 * M))
      ≤ (firstIterConst B ε / Real.sqrt (t + r)) * Real.sqrt (t - r) *
          Real.log ((t - r) / (slicer 1 * M)) := by
        refine mul_le_mul_of_nonneg_right ?_ hlog_nn
        exact mul_le_mul_of_nonneg_left hrpow_le
          (div_nonneg (firstIterConst_pos hB hε).le (Real.sqrt_nonneg _))
    _ = (Real.sqrt 2 * slicingConstD / (3 * Real.sqrt (t + r) * Real.sqrt (t - r))) *
          (B ^ 2 * ε ^ 2 * ((1 - slicer 0 / slicer 1) * (t - r) *
            Real.log ((t - r) / (slicer 1 * M)))) := halg.symm
    _ ≤ (Real.sqrt 2 * slicingConstD / (3 * Real.sqrt (t + r) * Real.sqrt (t - r))) *
          ∫ β in (slicer 0 * M)..(t - r), (t - r - β) * w β := by
        rw [hpull]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hbeta (by positivity)) (by positivity)
    _ ≤ TauCeti.sphericalMean (fun y ↦ u y t) r 0 := hred

end FirstStep

/-! ### Inductive slicing step -/

section InductiveStep

private lemma integral_sub_linear (β₀ y : ℝ) :
    ∫ β in β₀..y, (y - β) = (y - β₀) ^ 2 / 2 := by
  have hd : ∀ β ∈ Set.uIcc β₀ y,
      HasDerivAt (fun x : ℝ ↦ -(y * y / 2 - y * x + x * x / 2)) (y - β) β := by
    intro β _
    have hx : HasDerivAt (fun x : ℝ ↦ x) 1 β := hasDerivAt_id' β
    have hyx : HasDerivAt (fun x : ℝ ↦ y * x) (y * 1) β := hx.const_mul y
    have hxx : HasDerivAt (fun x : ℝ ↦ x * x) (1 * β + β * 1) β := hx.fun_mul hx
    have hcomb := (((hasDerivAt_const β (y * y / 2)).sub hyx).add (hxx.div_const 2)).neg
    convert hcomb using 1
    ring
  have hint : IntervalIntegrable (fun β : ℝ ↦ y - β) volume β₀ y :=
    (continuous_const.sub continuous_id).intervalIntegrable β₀ y
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  ring

private lemma inductive_beta_integral_ge {M y a b : ℝ} {j : ℕ}
    (hM : 0 < M) (ha : 0 ≤ a) (hb : 0 ≤ b) (hy : slicer (j + 1) * M ≤ y) :
    (y ^ 2 / 2 ^ (2 * j + 5)) * (y / (slicer (j + 1) * M)) ^ (2 * a) *
        (Real.log (y / (slicer (j + 1) * M))) ^ (2 * b) ≤
      ∫ β in (slicer j * M)..y,
        (y - β) * (β / (slicer j * M)) ^ (2 * a) *
          (Real.log (β / (slicer j * M))) ^ (2 * b) := by
  have hlj1 : 1 ≤ slicer j := slicer_ge_one j
  have hljs1 : 1 ≤ slicer (j + 1) := slicer_ge_one (j + 1)
  have hlj_pos : 0 < slicer j := zero_lt_one.trans_le hlj1
  have hljs_pos : 0 < slicer (j + 1) := zero_lt_one.trans_le hljs1
  have hljM_pos : 0 < slicer j * M := mul_pos hlj_pos hM
  have hljsM_pos : 0 < slicer (j + 1) * M := mul_pos hljs_pos hM
  have hy_pos : 0 < y := hljsM_pos.trans_le hy
  set β₀ : ℝ := slicer j * y / slicer (j + 1)
  have hβ₀_ge : slicer j * M ≤ β₀ := by
    dsimp only [β₀]; rw [le_div_iff₀ hljs_pos]
    calc slicer j * M * slicer (j + 1) = slicer j * (slicer (j + 1) * M) := by ring
      _ ≤ slicer j * y := mul_le_mul_of_nonneg_left hy hlj_pos.le
  have hβ₀_le : β₀ ≤ y := by
    dsimp only [β₀]; rw [div_le_iff₀ hljs_pos, mul_comm y]
    exact mul_le_mul_of_nonneg_right (slicer_mono (Nat.le_succ j)) hy_pos.le
  let F : ℝ → ℝ := fun β ↦
    (y - β) * (β / (slicer j * M)) ^ (2 * a) * (Real.log (β / (slicer j * M))) ^ (2 * b)
  have h2a : 0 ≤ 2 * a := by positivity
  have h2b : 0 ≤ 2 * b := by positivity
  have hF_cont : ContinuousOn F (Set.Icc (slicer j * M) y) := by
    have hlog_c : ContinuousOn (fun β : ℝ ↦ Real.log (β / (slicer j * M)))
        (Set.Icc (slicer j * M) y) :=
      ContinuousOn.log (continuous_id.div_const _).continuousOn fun β hβ ↦
        (div_pos (hljM_pos.trans_le hβ.1) hljM_pos).ne'
    exact ((continuous_const.sub continuous_id).continuousOn.mul
      (((Real.continuous_rpow_const h2a).comp (continuous_id.div_const _)).continuousOn)).mul
      ((Real.continuous_rpow_const h2b).comp_continuousOn hlog_c)
  have hF_nn : ∀ β ∈ Set.Icc (slicer j * M) y, 0 ≤ F β := fun β hβ ↦
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hβ.2)
      (Real.rpow_nonneg (div_nonneg (hljM_pos.le.trans hβ.1) hljM_pos.le) _))
      (Real.rpow_nonneg (Real.log_nonneg ((one_le_div hljM_pos).mpr hβ.1)) _)
  have hslice : ∫ β in β₀..y, F β ≤ ∫ β in (slicer j * M)..y, F β :=
    intervalIntegral.integral_mono_interval hβ₀_ge hβ₀_le le_rfl
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with β hβ
          exact hF_nn β (Ioc_subset_Icc_self hβ))
      (hF_cont.intervalIntegrable_of_Icc (hβ₀_ge.trans hβ₀_le))
  set K : ℝ := (y / (slicer (j + 1) * M)) ^ (2 * a) *
    (Real.log (y / (slicer (j + 1) * M))) ^ (2 * b)
  have hq1 : 1 ≤ y / (slicer (j + 1) * M) := (one_le_div hljsM_pos).mpr hy
  have hK_nn : 0 ≤ K := mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hq1) _)
    (Real.rpow_nonneg (Real.log_nonneg hq1) _)
  have hconst_le : ∫ β in β₀..y, K * (y - β) ≤ ∫ β in β₀..y, F β := by
    refine intervalIntegral.integral_mono_on hβ₀_le
      ((continuous_const.mul (continuous_const.sub continuous_id)).intervalIntegrable β₀ y)
      ((hF_cont.mono (Icc_subset_Icc_left hβ₀_ge)).intervalIntegrable_of_Icc hβ₀_le)
      fun β hβ ↦ ?_
    have hq_le : y / (slicer (j + 1) * M) ≤ β / (slicer j * M) := by
      calc y / (slicer (j + 1) * M) = β₀ / (slicer j * M) := by
            dsimp only [β₀]; field_simp [hlj_pos.ne', hljs_pos.ne', hM.ne']
        _ ≤ β / (slicer j * M) := div_le_div_of_nonneg_right hβ.1 hljM_pos.le
    have hK_le : K ≤ (β / (slicer j * M)) ^ (2 * a) *
        (Real.log (β / (slicer j * M))) ^ (2 * b) :=
      mul_le_mul (Real.rpow_le_rpow (zero_le_one.trans hq1) hq_le h2a)
        (Real.rpow_le_rpow (Real.log_nonneg hq1)
          (Real.log_le_log (zero_lt_one.trans_le hq1) hq_le) h2b)
        (Real.rpow_nonneg (Real.log_nonneg hq1) _)
        (Real.rpow_nonneg (zero_le_one.trans (hq1.trans hq_le)) _)
    calc K * (y - β) ≤ ((β / (slicer j * M)) ^ (2 * a) *
          (Real.log (β / (slicer j * M))) ^ (2 * b)) * (y - β) :=
          mul_le_mul_of_nonneg_right hK_le (sub_nonneg.mpr hβ.2)
      _ = F β := by dsimp only [F]; ring
  rw [intervalIntegral.integral_const_mul, integral_sub_linear] at hconst_le
  have hdiff : y - β₀ = (1 - slicer j / slicer (j + 1)) * y := by dsimp only [β₀]; ring
  have hpow_le : y ^ 2 / 2 ^ (2 * j + 5) ≤ (y - β₀) ^ 2 / 2 := by
    rw [hdiff, mul_pow]
    have hsq_ge : (1 / 2 ^ (j + 2) : ℝ) ^ 2 ≤ (1 - slicer j / slicer (j + 1)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (one_sub_slicer_div_succ_ge j) 2
    have hp : ((2 : ℝ) ^ (j + 2)) ^ 2 * 2 = (2 : ℝ) ^ (2 * j + 5) := by
      rw [← pow_mul, ← pow_succ]; congr 1; omega
    have hpow_id : (1 / 2 ^ (j + 2) : ℝ) ^ 2 * y ^ 2 / 2 = y ^ 2 / 2 ^ (2 * j + 5) := by
      rw [one_div, inv_pow, ← hp]; field_simp
    rw [← hpow_id]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq_ge (sq_nonneg y)) zero_le_two
  calc (y ^ 2 / 2 ^ (2 * j + 5)) * (y / (slicer (j + 1) * M)) ^ (2 * a) *
          (Real.log (y / (slicer (j + 1) * M))) ^ (2 * b)
      = K * (y ^ 2 / 2 ^ (2 * j + 5)) := by dsimp only [K]; ring
    _ ≤ K * ((y - β₀) ^ 2 / 2) := mul_le_mul_of_nonneg_left hpow_le hK_nn
    _ ≤ ∫ β in β₀..y, F β := hconst_le
    _ ≤ ∫ β in (slicer j * M)..y, F β := hslice

/-- Single-step slicing upgrade: an estimate with exponents `(a, b)` and constant `C` on `Σ_j`
upgrades on `Σ_{j+1}` to exponent `(2a + 3/2, 2b)` with prefactor
`√2 D C² / (2^{2j+5} · 3)`. -/
theorem inductive_step_single {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {ε T k M a b C r t : ℝ}
    {j : ℕ} {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hk : 1 ≤ k) (hkM : 2 * k ≤ M)
    (hε : 0 < ε) (ha : 0 ≤ a) (hb : 0 ≤ b) (hC : 0 ≤ C)
    (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g) (hu : IsQuadraticWaveSol f g ε T u)
    (hlin0 : 0 ≤ TauCeti.sphericalMean (fun y ↦ PlanarWave.wavePoisson2D f g t y) r 0)
    (hIH : ∀ r' t' : ℝ, (r', t') ∈ slicedDomain M T j →
      (C / Real.sqrt (t' + r')) * ((t' - r') / (slicer j * M)) ^ a *
        (Real.log ((t' - r') / (slicer j * M))) ^ b ≤
        TauCeti.sphericalMean (fun y ↦ u y t') r' 0)
    (hp : (r, t) ∈ slicedDomain M T (j + 1)) :
    (Real.sqrt 2 * slicingConstD * C ^ 2 / (2 ^ (2 * j + 5) * 3 * Real.sqrt (t + r))) *
        ((t - r) / (slicer (j + 1) * M)) ^ (2 * a + 3 / 2) *
        (Real.log ((t - r) / (slicer (j + 1) * M))) ^ (2 * b) ≤
      TauCeti.sphericalMean (fun y ↦ u y t) r 0 := by
  have hM2 : 2 ≤ M := by linarith
  have hM_pos : 0 < M := by linarith
  have hpj : (r, t) ∈ slicedDomain M T j := slicedDomain_succ_subset hM_pos.le j hp
  simp only [mem_slicedDomain] at hp
  rcases hp with ⟨hr_pos, ht0, htT, hljs_le, htr_le_r⟩
  have hlj1 : 1 ≤ slicer j := slicer_ge_one j
  have hljs1 : 1 ≤ slicer (j + 1) := slicer_ge_one (j + 1)
  have hljM_pos : 0 < slicer j * M := by positivity
  have hljsM_pos : 0 < slicer (j + 1) * M := by positivity
  have htr_pos : 0 < t - r := hljsM_pos.trans_le hljs_le
  let W : ℝ → ℝ := fun β ↦
    (β / (slicer j * M)) ^ (2 * a) * (Real.log (β / (slicer j * M))) ^ (2 * b)
  let w : ℝ → ℝ := fun β ↦ C ^ 2 * W β
  have hW_cont : ContinuousOn W (Set.Icc (slicer j * M) (t - r)) := by
    have hlog_c : ContinuousOn (fun β : ℝ ↦ Real.log (β / (slicer j * M)))
        (Set.Icc (slicer j * M) (t - r)) :=
      ContinuousOn.log (continuous_id.div_const _).continuousOn fun β hβ ↦
        (div_pos (hljM_pos.trans_le hβ.1) hljM_pos).ne'
    exact (((Real.continuous_rpow_const (by positivity : 0 ≤ 2 * a)).comp
      (continuous_id.div_const _)).continuousOn).mul
      ((Real.continuous_rpow_const (by positivity : 0 ≤ 2 * b)).comp_continuousOn hlog_c)
  have hw_cont : ContinuousOn w (Set.Icc (slicer j * M) (t - r)) :=
    continuousOn_const.mul hW_cont
  have hw_nn : ∀ β ∈ Set.Icc (slicer j * M) (t - r), 0 ≤ w β := by
    intro β hβ
    have hq_nn : 0 ≤ β / (slicer j * M) := div_nonneg (hljM_pos.le.trans hβ.1) hljM_pos.le
    have hlog_nn : 0 ≤ Real.log (β / (slicer j * M)) :=
      Real.log_nonneg ((one_le_div hljM_pos).mpr hβ.1)
    exact mul_nonneg (sq_nonneg C)
      (mul_nonneg (Real.rpow_nonneg hq_nn _) (Real.rpow_nonneg hlog_nn _))
  have hw_le : ∀ β ∈ Set.Icc (slicer j * M) (t - r),
      ∀ α ∈ Set.Icc (2 * (t - r) + β) (3 * (t - r)),
        w β * α⁻¹ ≤
          TauCeti.sphericalMean (fun y ↦ u y ((α + β) / 2)) ((α - β) / 2) 0 ^ 2 := by
    intro β hβ α hα
    have hα_pos : 0 < α := by linarith [hα.1, hljM_pos.trans_le hβ.1]
    have hq_nn : 0 ≤ β / (slicer j * M) := div_nonneg (hljM_pos.le.trans hβ.1) hljM_pos.le
    have hlog_nn : 0 ≤ Real.log (β / (slicer j * M)) :=
      Real.log_nonneg ((one_le_div hljM_pos).mpr hβ.1)
    have hmemj := characteristicPoint_mem_slicedDomain hM_pos hpj hβ hα
    have hih_pt := hIH ((α - β) / 2) ((α + β) / 2) hmemj
    have hsum : (α + β) / 2 + (α - β) / 2 = α := by ring
    have hdiff : (α + β) / 2 - (α - β) / 2 = β := by ring
    rw [hsum, hdiff] at hih_pt
    have hlhs_nn : 0 ≤ (C / Real.sqrt α) * (β / (slicer j * M)) ^ a *
        (Real.log (β / (slicer j * M))) ^ b :=
      mul_nonneg (mul_nonneg (div_nonneg hC (Real.sqrt_nonneg _)) (Real.rpow_nonneg hq_nn _))
        (Real.rpow_nonneg hlog_nn _)
    have h1 : ((C / Real.sqrt α) * (β / (slicer j * M)) ^ a *
        (Real.log (β / (slicer j * M))) ^ b) ^ 2 = w β * α⁻¹ := by
      dsimp only [w, W]
      rw [mul_pow, mul_pow, div_pow, Real.sq_sqrt hα_pos.le,
        ← Real.rpow_mul_natCast hq_nn a 2, ← Real.rpow_mul_natCast hlog_nn b 2]
      push_cast
      rw [mul_comm a 2, mul_comm b 2]
      field_simp [hα_pos.ne']
    rw [← h1]
    exact pow_le_pow_left₀ hlhs_nn hih_pt 2
  have hred := slicing_frame_beta_reduction hk hkM hε hf hg hu hlin0 hpj hw_cont hw_nn hw_le
  have hpull : ∫ β in (slicer j * M)..(t - r), (t - r - β) * w β =
      C ^ 2 * ∫ β in (slicer j * M)..(t - r),
        (t - r - β) * (β / (slicer j * M)) ^ (2 * a) *
          (Real.log (β / (slicer j * M))) ^ (2 * b) := by
    have hfun : (fun β ↦ (t - r - β) * w β) = fun β ↦
        C ^ 2 * ((t - r - β) * (β / (slicer j * M)) ^ (2 * a) *
          (Real.log (β / (slicer j * M))) ^ (2 * b)) := by
      ext β; dsimp only [w, W]; ring
    rw [hfun, intervalIntegral.integral_const_mul]
  have hbeta := inductive_beta_integral_ge hM_pos ha hb hljs_le
  have hljsM_ge_one : 1 ≤ slicer (j + 1) * M := by nlinarith
  have hq_pos : 0 < (t - r) / (slicer (j + 1) * M) := div_pos htr_pos hljsM_pos
  have hq_ge_one : 1 ≤ (t - r) / (slicer (j + 1) * M) := (one_le_div hljsM_pos).mpr hljs_le
  have hq_le_tr : (t - r) / (slicer (j + 1) * M) ≤ t - r := div_le_self htr_pos.le hljsM_ge_one
  have hrpow_32 : ((t - r) / (slicer (j + 1) * M)) ^ (3 / 2 : ℝ) ≤
      (t - r) ^ 2 / Real.sqrt (t - r) := by
    have h1 : ((t - r) / (slicer (j + 1) * M)) ^ (3 / 2 : ℝ) ≤ (t - r) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow hq_pos.le hq_le_tr (by norm_num)
    have h2 : (t - r) ^ (3 / 2 : ℝ) = (t - r) ^ 2 / Real.sqrt (t - r) := by
      rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add htr_pos, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
      have hsr : Real.sqrt (t - r) ≠ 0 := (Real.sqrt_pos.mpr htr_pos).ne'
      have hsq : Real.sqrt (t - r) ^ 2 = t - r := Real.sq_sqrt htr_pos.le
      field_simp [hsr]; rw [hsq]
    exact h1.trans_eq h2
  have hD_nn : 0 ≤ slicingConstD := slicingConstD_pos.le
  have hlog_rpow_nn : 0 ≤ (Real.log ((t - r) / (slicer (j + 1) * M))) ^ (2 * b) :=
    Real.rpow_nonneg (Real.log_nonneg hq_ge_one) _
  have hqa_nn : 0 ≤ ((t - r) / (slicer (j + 1) * M)) ^ (2 * a) :=
    Real.rpow_nonneg hq_pos.le _
  calc (Real.sqrt 2 * slicingConstD * C ^ 2 / (2 ^ (2 * j + 5) * 3 * Real.sqrt (t + r))) *
          ((t - r) / (slicer (j + 1) * M)) ^ (2 * a + 3 / 2) *
          (Real.log ((t - r) / (slicer (j + 1) * M))) ^ (2 * b)
      = (Real.sqrt 2 * slicingConstD * C ^ 2 / (2 ^ (2 * j + 5) * 3 * Real.sqrt (t + r))) *
          (((t - r) / (slicer (j + 1) * M)) ^ (3 / 2 : ℝ) *
            ((t - r) / (slicer (j + 1) * M)) ^ (2 * a)) *
          (Real.log ((t - r) / (slicer (j + 1) * M))) ^ (2 * b) := by
        rw [Real.rpow_add hq_pos, mul_comm (((t - r) / (slicer (j + 1) * M)) ^ (2 * a))]
    _ ≤ (Real.sqrt 2 * slicingConstD * C ^ 2 / (2 ^ (2 * j + 5) * 3 * Real.sqrt (t + r))) *
          (((t - r) ^ 2 / Real.sqrt (t - r)) *
            ((t - r) / (slicer (j + 1) * M)) ^ (2 * a)) *
          (Real.log ((t - r) / (slicer (j + 1) * M))) ^ (2 * b) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrpow_32 hqa_nn) (by positivity))
          hlog_rpow_nn
    _ = (Real.sqrt 2 * slicingConstD / (3 * Real.sqrt (t + r) * Real.sqrt (t - r))) *
          (C ^ 2 * (((t - r) ^ 2 / 2 ^ (2 * j + 5)) *
            ((t - r) / (slicer (j + 1) * M)) ^ (2 * a) *
            (Real.log ((t - r) / (slicer (j + 1) * M))) ^ (2 * b))) := by ring
    _ ≤ (Real.sqrt 2 * slicingConstD / (3 * Real.sqrt (t + r) * Real.sqrt (t - r))) *
          ∫ β in (slicer j * M)..(t - r), (t - r - β) * w β := by
        rw [hpull]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hbeta (sq_nonneg C)) (by positivity)
    _ ≤ TauCeti.sphericalMean (fun y ↦ u y t) r 0 := hred

/-- Inductive slicing estimate: for all `j ≥ 1` and `(r, t) ∈ Σ_j`,
`(C_j / √(t + r)) ((t - r) / (l_j M))^{a_j} (log((t - r) / (l_j M)))^{b_j} ≤ ũ(r, t)`. -/
theorem inductive_step_estimate {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {ε T k M B r t : ℝ}
    {j : ℕ} {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hk : 1 ≤ k) (hkM : 2 * k ≤ M)
    (hB : 0 < B) (hε : 0 < ε) (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g)
    (hu : IsQuadraticWaveSol f g ε T u)
    (hlin : ∀ r' t' : ℝ, (r', t') ∈ slicedDomain M T 0 →
      B / (Real.sqrt (t' + r') * Real.sqrt (t' - r')) ≤
        TauCeti.sphericalMean (fun y ↦ PlanarWave.wavePoisson2D f g t' y) r' 0)
    (hj : 1 ≤ j) (hp : (r, t) ∈ slicedDomain M T j) :
    (iterConst slicingConstE (firstIterConst B ε) j / Real.sqrt (t + r)) *
        ((t - r) / (slicer j * M)) ^ iterExpA j *
        (Real.log ((t - r) / (slicer j * M))) ^ iterExpB j ≤
      TauCeti.sphericalMean (fun y ↦ u y t) r 0 := by
  revert r t
  induction j, hj using Nat.le_induction with
  | base =>
    intro r t hp
    rw [iterConst_one, iterExpA_one, iterExpB_one, Real.rpow_one]
    exact first_step_estimate hk hkM hB hε hf hg hu hlin hp
  | succ m hm ih =>
    intro r t hp
    have hM_nn : 0 ≤ M := by linarith
    have hp0 : (r, t) ∈ slicedDomain M T 0 :=
      slicedDomain_antitone hM_nn (Nat.zero_le (m + 1)) hp
    have hlin0 : 0 ≤ TauCeti.sphericalMean (fun y ↦ PlanarWave.wavePoisson2D f g t y) r 0 :=
      (div_nonneg hB.le (by positivity)).trans (hlin r t hp0)
    have ha_nn : 0 ≤ iterExpA m := by
      rw [iterExpA_def]
      have h2m : (2 : ℝ) ≤ (2 : ℝ) ^ m := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm
      linarith
    have hb_nn : 0 ≤ iterExpB m := by rw [iterExpB_def]; positivity
    have hC_nn : 0 ≤ iterConst slicingConstE (firstIterConst B ε) m :=
      (iterConst_pos slicingConstE_pos (firstIterConst_pos hB hε) hm).le
    have hstep := inductive_step_single hk hkM hε ha_nn hb_nn hC_nn hf hg hu hlin0
      (fun r' t' hp' ↦ ih hp') hp
    rw [iterConst_succ slicingConstE (firstIterConst B ε) hm, iterExpA_succ, iterExpB_succ hm]
    have hM_pos : 0 < M := by linarith
    have hljs1 : 1 ≤ slicer (m + 1) := slicer_ge_one (m + 1)
    have hljs_le : slicer (m + 1) * M ≤ t - r := (mem_slicedDomain.mp hp).2.2.2.1
    have hq_ge_one : 1 ≤ (t - r) / (slicer (m + 1) * M) :=
      (one_le_div (by positivity)).mpr hljs_le
    have hconst_le :
        (slicingConstE / 4 ^ m * iterConst slicingConstE (firstIterConst B ε) m ^ 2) /
            Real.sqrt (t + r) ≤
          Real.sqrt 2 * slicingConstD * iterConst slicingConstE (firstIterConst B ε) m ^ 2 /
            (2 ^ (2 * m + 5) * 3 * Real.sqrt (t + r)) := by
      have hp2 : (2 : ℝ) ^ (2 * m + 5) * 3 = 4 ^ m * (2 ^ 5 * 3) := by
        rw [pow_add, pow_mul]; norm_num; ring
      have hrew :
          Real.sqrt 2 * slicingConstD * iterConst slicingConstE (firstIterConst B ε) m ^ 2 /
              (2 ^ (2 * m + 5) * 3 * Real.sqrt (t + r)) =
            ((Real.sqrt 2 * slicingConstD / (2 ^ 5 * 3)) / 4 ^ m *
              iterConst slicingConstE (firstIterConst B ε) m ^ 2) / Real.sqrt (t + r) := by
        rw [hp2]; ring
      rw [hrew]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right slicingConstE_le_div (by positivity)) (sq_nonneg _))
        (Real.sqrt_nonneg _)
    refine (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hconst_le
        (Real.rpow_nonneg (zero_le_one.trans hq_ge_one) _))
      (Real.rpow_nonneg (Real.log_nonneg hq_ge_one) _)).trans hstep

end InductiveStep

/-! ### Limiting sliced domain estimate -/

section LimitDomain

/-- The blow-up functional `I(r, t) = (E C₁ / 16) ((t - r) / (2M))² log((t - r) / (2M))` on the
limiting sliced domain `Σ_∞` (where `S = 4`, so `4^{S/2} = 16`). -/
def slicingFunctional (B M ε r t : ℝ) : ℝ :=
  (slicingConstE * firstIterConst B ε / 16) *
    ((t - r) / (2 * M)) ^ 2 * Real.log ((t - r) / (2 * M))

/-- Unapplied definitional equality for `slicingFunctional`. -/
theorem slicingFunctional_def :
    slicingFunctional = fun B M ε r t ↦
      (slicingConstE * firstIterConst B ε / 16) *
        ((t - r) / (2 * M)) ^ 2 * Real.log ((t - r) / (2 * M)) := by rfl

/-- Pointwise evaluation of `slicingFunctional`. -/
@[simp]
theorem slicingFunctional_apply (B M ε r t : ℝ) :
    slicingFunctional B M ε r t =
      (slicingConstE * firstIterConst B ε / 16) *
        ((t - r) / (2 * M)) ^ 2 * Real.log ((t - r) / (2 * M)) := by rfl

/-- Nonnegativity of `slicingFunctional B M ε r t` when `M > 0` and `2M ≤ t - r`. -/
theorem slicingFunctional_nonneg {B M ε r t : ℝ} (hM : 0 < M) (htr : 2 * M ≤ t - r) :
    0 ≤ slicingFunctional B M ε r t := by
  rw [slicingFunctional_apply, firstIterConst_apply]
  have hE : 0 < slicingConstE := slicingConstE_pos
  have hD : 0 < slicingConstD := slicingConstD_pos
  have hlog : 0 ≤ Real.log ((t - r) / (2 * M)) :=
    Real.log_nonneg ((one_le_div (by positivity)).mpr htr)
  positivity

/-- Strict positivity of `slicingFunctional B M ε r t` when `B > 0`, `M > 0`, `ε > 0`, and
`2M < t - r`. -/
theorem slicingFunctional_pos {B M ε r t : ℝ} (hB : 0 < B) (hM : 0 < M) (hε : 0 < ε)
    (htr : 2 * M < t - r) :
    0 < slicingFunctional B M ε r t := by
  rw [slicingFunctional_apply]
  have hE : 0 < slicingConstE := slicingConstE_pos
  have hC₁ : 0 < firstIterConst B ε := firstIterConst_pos hB hε
  have hq : 1 < (t - r) / (2 * M) := (one_lt_div (by positivity)).mpr htr
  have hlog : 0 < Real.log ((t - r) / (2 * M)) := Real.log_pos hq
  positivity

/-- Power-form lower bound on the limiting sliced domain `Σ_∞`: for every `j ∈ ℕ` and
`(r, t) ∈ Σ_∞`, `(E⁻¹ / √(t + r)) ((t - r) / (2M))^{-3/2} I(r, t)^{2^j} ≤ ũ(r, t)`. -/
theorem limit_domain_pow_estimate {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {ε T k M B r t : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hk : 1 ≤ k) (hkM : 2 * k ≤ M) (hB : 0 < B)
    (hε : 0 < ε) (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g)
    (hu : IsQuadraticWaveSol f g ε T u)
    (hlin : ∀ r' t' : ℝ, (r', t') ∈ slicedDomain M T 0 →
      B / (Real.sqrt (t' + r') * Real.sqrt (t' - r')) ≤
        TauCeti.sphericalMean (fun y ↦ PlanarWave.wavePoisson2D f g t' y) r' 0)
    (hp : (r, t) ∈ limitSlicedDomain M T) (j : ℕ) :
    (slicingConstE⁻¹ / Real.sqrt (t + r)) * ((t - r) / (2 * M)) ^ (-3 / 2 : ℝ) *
        slicingFunctional B M ε r t ^ (2 ^ j) ≤
      TauCeti.sphericalMean (fun y ↦ u y t) r 0 := by
  have hM_pos : 0 < M := by linarith
  have hpj : (r, t) ∈ slicedDomain M T (j + 1) :=
    limitSlicedDomain_subset_slicedDomain hM_pos.le (j + 1) hp
  have hind := inductive_step_estimate hk hkM hB hε hf hg hu hlin
    (by omega : 1 ≤ j + 1) hpj
  simp only [mem_limitSlicedDomain] at hp
  rcases hp with ⟨hr_pos, _, _, h2M_le, _⟩
  have htr_pos : 0 < t - r := by linarith
  have hE_pos : 0 < slicingConstE := slicingConstE_pos
  have hC₁_pos : 0 < firstIterConst B ε := firstIterConst_pos hB hε
  have hCj_pos : 0 < iterConst slicingConstE (firstIterConst B ε) (j + 1) :=
    iterConst_pos hE_pos hC₁_pos (by omega)
  have hljs_pos : 0 < slicer (j + 1) := zero_lt_one.trans_le (slicer_ge_one (j + 1))
  have hljs_lt : slicer (j + 1) < 2 := slicer_lt_two (j + 1)
  set q : ℝ := (t - r) / (2 * M)
  set q_j : ℝ := (t - r) / (slicer (j + 1) * M)
  have hq_ge_one : 1 ≤ q := (one_le_div (by positivity)).mpr h2M_le
  have hq_pos : 0 < q := zero_lt_one.trans_le hq_ge_one
  have hq_le : q ≤ q_j := by
    dsimp only [q, q_j]
    refine div_le_div_of_nonneg_left htr_pos.le (by positivity) ?_
    exact mul_le_mul_of_nonneg_right hljs_lt.le hM_pos.le
  have hA_nn : 0 ≤ iterExpA (j + 1) := by
    rw [iterExpA_def]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (j + 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 1 ≤ j + 1)
    linarith
  have hqa_le : q ^ iterExpA (j + 1) ≤ q_j ^ iterExpA (j + 1) :=
    Real.rpow_le_rpow hq_pos.le hq_le hA_nn
  have hB_eq : iterExpB (j + 1) = ((2 ^ j : ℕ) : ℝ) := by rw [iterExpB_def]; simp
  have hlog_le : (Real.log q) ^ (2 ^ j) ≤ (Real.log q_j) ^ iterExpB (j + 1) := by
    rw [hB_eq, Real.rpow_natCast]
    exact pow_le_pow_left₀ (Real.log_nonneg hq_ge_one)
      (Real.log_le_log hq_pos hq_le) (2 ^ j)
  have hC_ge := iterConst_ge hE_pos.le hC₁_pos.le j
  have hC_id : slicingConstE ^ (2 ^ j - 1) * firstIterConst B ε ^ (2 ^ j) /
        (4 : ℝ) ^ (2 ^ (j + 1)) =
      slicingConstE⁻¹ * (slicingConstE * firstIterConst B ε / 16) ^ (2 ^ j) := by
    have h1 : slicingConstE ^ (2 ^ j) = slicingConstE * slicingConstE ^ (2 ^ j - 1) := by
      have hp2 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      conv_lhs => rw [show 2 ^ j = 1 + (2 ^ j - 1) by omega, pow_add, pow_one]
    have h4 : (4 : ℝ) ^ (2 ^ (j + 1)) = (16 : ℝ) ^ (2 ^ j) := by rw [pow_succ', pow_mul]; norm_num
    rw [h4, div_pow, mul_pow, h1]; field_simp [hE_pos.ne']
  have hqa_split : q ^ iterExpA (j + 1) = q ^ (-3 / 2 : ℝ) * (q ^ 2) ^ (2 ^ j) := by
    have hexp : iterExpA (j + 1) = (-3 / 2 : ℝ) + ((2 * 2 ^ j : ℕ) : ℝ) := by
      rw [iterExpA_def, pow_succ']; push_cast; ring
    rw [hexp, Real.rpow_add hq_pos, Real.rpow_natCast, pow_mul]
  calc (slicingConstE⁻¹ / Real.sqrt (t + r)) * q ^ (-3 / 2 : ℝ) *
          slicingFunctional B M ε r t ^ (2 ^ j)
      = ((slicingConstE⁻¹ * (slicingConstE * firstIterConst B ε / 16) ^ (2 ^ j)) /
            Real.sqrt (t + r)) *
          q ^ iterExpA (j + 1) * (Real.log q) ^ (2 ^ j) := by
        rw [slicingFunctional_apply, mul_pow, mul_pow, hqa_split]; dsimp only [q]; ring
    _ = ((slicingConstE ^ (2 ^ j - 1) * firstIterConst B ε ^ (2 ^ j) /
            (4 : ℝ) ^ (2 ^ (j + 1))) / Real.sqrt (t + r)) *
          q ^ iterExpA (j + 1) * (Real.log q) ^ (2 ^ j) := by rw [hC_id]
    _ ≤ (iterConst slicingConstE (firstIterConst B ε) (j + 1) / Real.sqrt (t + r)) *
          q_j ^ iterExpA (j + 1) * (Real.log q_j) ^ iterExpB (j + 1) := by
        have h1 := div_le_div_of_nonneg_right hC_ge (Real.sqrt_nonneg (t + r))
        have h2 := mul_le_mul h1 hqa_le (Real.rpow_nonneg hq_pos.le _)
          (div_nonneg hCj_pos.le (Real.sqrt_nonneg _))
        exact mul_le_mul h2 hlog_le (pow_nonneg (Real.log_nonneg hq_ge_one) _)
          (mul_nonneg (div_nonneg hCj_pos.le (Real.sqrt_nonneg _))
            (Real.rpow_nonneg (hq_pos.le.trans hq_le) _))
    _ ≤ TauCeti.sphericalMean (fun y ↦ u y t) r 0 := hind

/-- Doubly-exponential lower bound on the limiting sliced domain `Σ_∞`: whenever `(r, t) ∈ Σ_∞`
and `I(r, t) > 0`, for every `j ∈ ℕ`,
`(E⁻¹ / √(t + r)) ((t - r) / (2M))^{-3/2} exp(2^j log I(r, t)) ≤ ũ(r, t)`. -/
theorem limit_domain_estimate {f g : EuclideanSpace ℝ (Fin 2) → ℝ} {ε T k M B r t : ℝ}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ} (hk : 1 ≤ k) (hkM : 2 * k ≤ M) (hB : 0 < B)
    (hε : 0 < ε) (hf : ContDiff ℝ 3 f) (hg : ContDiff ℝ 2 g)
    (hu : IsQuadraticWaveSol f g ε T u)
    (hlin : ∀ r' t' : ℝ, (r', t') ∈ slicedDomain M T 0 →
      B / (Real.sqrt (t' + r') * Real.sqrt (t' - r')) ≤
        TauCeti.sphericalMean (fun y ↦ PlanarWave.wavePoisson2D f g t' y) r' 0)
    (hp : (r, t) ∈ limitSlicedDomain M T) (hI : 0 < slicingFunctional B M ε r t) (j : ℕ) :
    (slicingConstE⁻¹ / Real.sqrt (t + r)) * ((t - r) / (2 * M)) ^ (-3 / 2 : ℝ) *
        Real.exp ((2 : ℝ) ^ j * Real.log (slicingFunctional B M ε r t)) ≤
      TauCeti.sphericalMean (fun y ↦ u y t) r 0 := by
  have hexp : Real.exp ((2 : ℝ) ^ j * Real.log (slicingFunctional B M ε r t)) =
      slicingFunctional B M ε r t ^ (2 ^ j) := by
    rw [show (2 : ℝ) ^ j = ((2 ^ j : ℕ) : ℝ) by norm_cast, Real.exp_nat_mul, Real.exp_log hI]
  rw [hexp]
  exact limit_domain_pow_estimate hk hkM hB hε hf hg hu hlin hp j

end LimitDomain

end Papers.arxiv_2605_07290
