module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Luca Avena, Diego Garlaschelli, Rajat Subhra Hazra, Frank den Hollander, "Renormalisation of
   Inhomogeneous Random Graphs", arXiv:2607.12459 (v1, 2026-07-14),
   https://arxiv.org/abs/2607.12459. Original paper copyright (c) 2026 the authors, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2607_12459.RelativeEntropy
public import Papers.arxiv_2607_12459.StableAttraction

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Moments.Pi

/-!
# Heavy-Tailed Counterexample Without Lower-Tail Regularity Near Zero

This module constructs an explicit absolutely continuous probability distribution
`logCuspHeavyMeasure` on `[0, ∞)` with density `1 / (2 * x * (log x) ^ 2)` on `(0, exp (-1))` and
`(1 / 4) * x ^ (-3 / 2)` on `[1, ∞)` that satisfies all literal hypotheses of Theorem `thm2`
(`RIHRG-final-14072026.tex`, Section 1.4 L414–430) with `α = 1 / 2 < β = 1`, `A = 1 / 2`,
`B = C = K^{≠} = K^{=} = 1`, and invariant product intensities `g^{≠}(x, y) = x * y` and
`g^{=}(x) = x`, yet lacks polynomial lower-tail regularity near `0` and causes the expected
specific relative entropy in `thm2` and `lem:approx2` to diverge to `⊤` uniformly over all
couplings:
for every block size `m ≥ 2`, every renormalisation scale `ℓ : ℕ`, every `δ > 0`, `η ≥ 0`, and
every family of probability-space couplings `(X, Y)` between i.i.d. `logCuspHeavyMeasure`
microscopic weights and i.i.d. `stdPosStableMeasure (1 / 2)` block weights,
`⨆ (L : ℕ) (_ : ℓ ≤ L), ∫⁻ ω, totalSpecificKLENNReal ... ∂P = ⊤`.
(For these exact product intensities `g^{≠}(x, y) = x * y` and `g^{=}(x) = x`, the renormalised
and block-power models coincide identically, so the `lem:approx1` discrepancy is identically `0` on
this witness; unrepaired `lem:approx1` fails similarly on `logCuspHeavyMeasure` for nonzero bounded
perturbations such as `g^{≠}(x, y) = x * y + 1`.)

## Main declarations

* `Papers.arxiv_2607_12459.logCuspHeavyDensity`,
  `Papers.arxiv_2607_12459.logCuspHeavyMeasure`: explicit absolutely continuous probability
  measure with logarithmic cusp near `0` and `x ^ (-1 / 2)` upper tail.
* `Papers.arxiv_2607_12459.logCuspHeavyMeasure_real_Iic`,
  `Papers.arxiv_2607_12459.logCuspHeavyMeasure_real_Ioi`,
  `Papers.arxiv_2607_12459.hasPowerLawTail_logCuspHeavyMeasure`,
  `Papers.arxiv_2607_12459.not_hasPolyLowerTail_logCuspHeavyMeasure`: exact lower and upper tail
  formulas, power-law tail verification, and failure of `HasPolyLowerTail`.
* `Papers.arxiv_2607_12459.ofReal_mul_exp_neg_sub_two_le_binaryKL_expConnProb`: pointwise lower
  bound `ENNReal.ofReal (c * exp (-a) - 2) ≤ binaryKL (expConnProb a) (expConnProb c)`.
* `Papers.arxiv_2607_12459.eventually_le_lintegral_specificEdgeKLENNReal_logCusp`,
  `Papers.arxiv_2607_12459.iSup_lintegral_specificEdgeKLENNReal_logCusp_eq_top`,
  `Papers.arxiv_2607_12459.iSup_lintegral_totalSpecificKLENNReal_logCusp_eq_top`,
  `Papers.arxiv_2607_12459.thm2_unrepaired_counterexample`: coupling-independent divergence of
  specific relative entropy under the literal hypotheses of `thm2`.

## Source correspondence

* `RIHRG-final-14072026.tex` Theorem `thm2` (L414–430) and Lemma `lem:approx2` (L1324–1339).

## Formalization Notes

Documents `thm2_unrepaired_counterexample`, a genuine mathematical counterexample that directly
refutes the unrepaired heavy-tailed theorem `thm2` and intermediate lemma `lem:approx2` in
`arXiv:2607.12459v1` when no lower-tail condition near `0` is imposed on `X_1` (on exact product
intensities `g^{≠}(x, y) = x * y`, `g^{=}(x) = x`, the `lem:approx1` discrepancy vanishes
identically); see `README.md#formalization-notes`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2607_12459

/-! ### Explicit logarithmic-cusp heavy-tailed weight law -/

section LogCuspMeasure

/-- Explicit probability density with a logarithmic cusp `1 / (2 x (log x) ^ 2)` on
`(0, exp (-1))` and a heavy power-law tail `(1 / 4) x ^ (-3 / 2)` on `[1, ∞)`. -/
def logCuspHeavyDensity (x : ℝ) : ℝ :=
  if x ∈ Set.Ioo 0 (Real.exp (-1)) then 1 / (2 * x * (Real.log x) ^ 2)
  else if 1 ≤ x then (1 / 4) * x ^ (-(3 / 2 : ℝ))
  else 0

/-- Unapplied definitional unfolding of `logCuspHeavyDensity`. -/
lemma logCuspHeavyDensity_def :
    logCuspHeavyDensity = fun x : ℝ ↦
      if x ∈ Set.Ioo 0 (Real.exp (-1)) then 1 / (2 * x * (Real.log x) ^ 2)
      else if 1 ≤ x then (1 / 4) * x ^ (-(3 / 2 : ℝ))
      else 0 := (rfl)

/-- Pointwise evaluation of `logCuspHeavyDensity`. -/
@[simp, grind =]
lemma logCuspHeavyDensity_apply (x : ℝ) :
    logCuspHeavyDensity x =
      if x ∈ Set.Ioo 0 (Real.exp (-1)) then 1 / (2 * x * (Real.log x) ^ 2)
      else if 1 ≤ x then (1 / 4) * x ^ (-(3 / 2 : ℝ))
      else 0 := (rfl)

/-- Nonnegativity of `logCuspHeavyDensity`. -/
lemma logCuspHeavyDensity_nonneg (x : ℝ) : 0 ≤ logCuspHeavyDensity x := by
  rw [logCuspHeavyDensity_apply]
  split_ifs with h₁ h₂
  · have hx0 : 0 ≤ x := h₁.1.le
    positivity
  · have hx0 : 0 ≤ x := zero_le_one.trans h₂
    positivity
  · exact le_rfl

/-- Measurability of `logCuspHeavyDensity`. -/
lemma measurable_logCuspHeavyDensity : Measurable logCuspHeavyDensity := by
  rw [logCuspHeavyDensity_def]
  exact Measurable.ite measurableSet_Ioo (by fun_prop)
    (Measurable.ite measurableSet_Ici (by fun_prop) measurable_const)

/-- Explicit absolutely continuous measure on `ℝ` with density `logCuspHeavyDensity`. -/
def logCuspHeavyMeasure : Measure ℝ :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (logCuspHeavyDensity x))

/-- Definitional unfolding of `logCuspHeavyMeasure`. -/
lemma logCuspHeavyMeasure_def :
    logCuspHeavyMeasure = volume.withDensity (fun x ↦ ENNReal.ofReal (logCuspHeavyDensity x)) :=
  (rfl)

/-- `logCuspHeavyMeasure` is absolutely continuous with respect to Lebesgue measure. -/
lemma logCuspHeavyMeasure_ac : logCuspHeavyMeasure ≪ volume := by
  rw [logCuspHeavyMeasure_def]
  exact withDensity_absolutelyContinuous volume _

/-- `logCuspHeavyMeasure` assigns measure zero to `(-∞, 0]`. -/
lemma logCuspHeavyMeasure_Iic_zero : logCuspHeavyMeasure (Set.Iic 0) = 0 := by
  rw [logCuspHeavyMeasure_def, withDensity_apply _ measurableSet_Iic]
  have hcongr : ∫⁻ x in Set.Iic (0 : ℝ), ENNReal.ofReal (logCuspHeavyDensity x) =
      ∫⁻ _x in Set.Iic (0 : ℝ), 0 :=
    setLIntegral_congr_fun measurableSet_Iic fun x hx ↦ by
      have h1 : x ∉ Set.Ioo 0 (Real.exp (-1)) := fun h ↦ hx.out.not_gt h.1
      simp [logCuspHeavyDensity_apply, h1, show ¬ (1 ≤ x) by linarith [hx.out]]
  rw [hcongr, lintegral_zero]

/-- `logCuspHeavyMeasure` assigns measure zero to `(-∞, 0)`. -/
lemma logCuspHeavyMeasure_Iio_zero : logCuspHeavyMeasure (Set.Iio 0) = 0 :=
  measure_mono_null Set.Iio_subset_Iic_self logCuspHeavyMeasure_Iic_zero

private lemma hasDerivAt_logCuspAntideriv {x : ℝ} (hx0 : 0 < x) (hx1 : Real.log x ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ -1 / (2 * Real.log y)) (1 / (2 * x * (Real.log x) ^ 2)) x := by
  have hd : HasDerivAt (fun y : ℝ ↦ -(2⁻¹ * (Real.log y)⁻¹))
      (-(2⁻¹ * (-x⁻¹ / (Real.log x) ^ 2))) x :=
    (((Real.hasDerivAt_log hx0.ne').inv hx1).const_mul (2⁻¹ : ℝ)).neg
  have hfun : (fun y : ℝ ↦ -(2⁻¹ * (Real.log y)⁻¹)) = fun y : ℝ ↦ -1 / (2 * Real.log y) := by
    ext y; ring
  have hval : -(2⁻¹ * (-x⁻¹ / (Real.log x) ^ 2)) = 1 / (2 * x * (Real.log x) ^ 2) := by
    field_simp [hx0.ne', hx1]
  rwa [hfun, hval] at hd

private lemma lintegral_Ioc_logCusp {a t : ℝ} (ha0 : 0 < a) (hat : a < t)
    (ht1 : t ≤ Real.exp (-1)) :
    ∫⁻ x in Set.Ioc a t, ENNReal.ofReal (1 / (2 * x * (Real.log x) ^ 2)) =
      ENNReal.ofReal (-1 / (2 * Real.log t) - -1 / (2 * Real.log a)) := by
  have hlog_neg : ∀ x ∈ Set.Icc a t, Real.log x < 0 := fun x hx ↦
    (Real.log_le_log (ha0.trans_le hx.1) (hx.2.trans ht1)).trans_lt
      (by rw [Real.log_exp]; norm_num)
  have hcont : ContinuousOn (fun x : ℝ ↦ 1 / (2 * x * (Real.log x) ^ 2)) (Set.Icc a t) := by
    refine ContinuousOn.div continuousOn_const
      ((continuousOn_const.mul continuousOn_id).mul
        ((Real.continuousOn_log.mono fun y (hy : y ∈ Set.Icc a t) ↦
          (ha0.trans_le hy.1).ne').pow 2))
      fun x hx ↦ mul_ne_zero (mul_ne_zero two_ne_zero (ha0.trans_le hx.1).ne')
        (pow_ne_zero 2 (hlog_neg x hx).ne)
  have hint_Ioc : IntegrableOn (fun x : ℝ ↦ 1 / (2 * x * (Real.log x) ^ 2)) (Set.Ioc a t) :=
    hcont.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioc a t)] fun x : ℝ ↦ 1 / (2 * x * (Real.log x) ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hx0 : 0 ≤ x := (ha0.trans hx.1).le
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint_Ioc hnn,
    ← intervalIntegral.integral_of_le hat.le]
  congr 1
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun y : ℝ ↦ -1 / (2 * Real.log y))
    (fun x hx ↦ ?_) ((intervalIntegrable_iff_integrableOn_Ioc_of_le hat.le).mpr hint_Ioc)
  rw [Set.uIcc_of_le hat.le] at hx
  exact hasDerivAt_logCuspAntideriv (ha0.trans_le hx.1) (hlog_neg x hx).ne

/-- Exact lower-tail `ℝ≥0∞` measure of `logCuspHeavyMeasure` on `(-∞, t]` for
`t ∈ (0, exp (-1)]`. -/
theorem logCuspHeavyMeasure_Iic {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ Real.exp (-1)) :
    logCuspHeavyMeasure (Set.Iic t) = ENNReal.ofReal (-1 / (2 * Real.log t)) := by
  have hunion : Set.Iic t ⊆ Set.Iic 0 ∪ (Set.Ioo 0 t ∪ {t}) := fun x hxt ↦ by
    rcases le_or_gt x 0 with hx0 | hx0
    · exact Or.inl hx0
    · exact Or.inr (hxt.lt_or_eq.imp (fun hlt ↦ ⟨hx0, hlt⟩) id)
  have hsing : logCuspHeavyMeasure {t} = 0 := logCuspHeavyMeasure_ac (measure_singleton t)
  have hsub : logCuspHeavyMeasure (Set.Iic t) = logCuspHeavyMeasure (Set.Ioo 0 t) := by
    refine le_antisymm ?_ (measure_mono fun x hx ↦ hx.2.le)
    calc logCuspHeavyMeasure (Set.Iic t)
        ≤ logCuspHeavyMeasure (Set.Iic 0) +
            (logCuspHeavyMeasure (Set.Ioo 0 t) + logCuspHeavyMeasure {t}) :=
          (measure_mono hunion).trans
            ((measure_union_le _ _).trans (add_le_add_right (measure_union_le _ _) _))
      _ = logCuspHeavyMeasure (Set.Ioo 0 t) := by
          rw [logCuspHeavyMeasure_Iic_zero, hsing, add_zero, zero_add]
  rw [hsub, logCuspHeavyMeasure_def, withDensity_apply _ measurableSet_Ioo]
  have hcongr : ∫⁻ x in Set.Ioo 0 t, ENNReal.ofReal (logCuspHeavyDensity x) =
      ∫⁻ x in Set.Ioo 0 t, ENNReal.ofReal (1 / (2 * x * (Real.log x) ^ 2)) :=
    setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ by
      have hmem : x ∈ Set.Ioo 0 (Real.exp (-1)) := ⟨hx.1, hx.2.trans_le ht1⟩
      simp [logCuspHeavyDensity_apply, hmem]
  rw [hcongr, Measure.restrict_congr_set (Ioo_ae_eq_Ioc : (Set.Ioo 0 t : Set ℝ) =ᵐ[volume] _)]
  let a : ℕ → ℝ := fun n ↦ t / ((n : ℝ) + 2)
  have ha_pos : ∀ n, 0 < a n := fun n ↦ div_pos ht0 (by positivity)
  have ha_lt : ∀ n, a n < t := fun n ↦ div_lt_self ht0 (by linarith)
  have ha_anti : Antitone a := fun m n hmn ↦
    div_le_div_of_nonneg_left ht0.le (by positivity)
      (by exact_mod_cast Nat.add_le_add_right hmn 2)
  let g : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (1 / (2 * x * (Real.log x) ^ 2))
  have hiUnion : (⋃ n : ℕ, Set.Ioc (a n) t) = Set.Ioc 0 t := by
    ext x; simp only [Set.mem_iUnion, Set.mem_Ioc]
    refine ⟨fun ⟨n, han, hxt⟩ ↦ ⟨(ha_pos n).trans han, hxt⟩, fun ⟨hx0, hxt⟩ ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (t / x)
    exact ⟨n, (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr
      (((div_lt_iff₀ hx0).mp (by linarith)).trans_eq (mul_comm ((n : ℝ) + 2) x)), hxt⟩
  have hind : (fun x ↦ Set.indicator (Set.Ioc 0 t) g x) =
      fun x ↦ ⨆ n : ℕ, Set.indicator (Set.Ioc (a n) t) g x := by
    ext x; rw [← hiUnion]
    by_cases hx : x ∈ ⋃ n : ℕ, Set.Ioc (a n) t
    · rcases Set.mem_iUnion.mp hx with ⟨n₀, hn₀⟩
      exact (Set.indicator_of_mem hx g).trans (le_antisymm
        (le_iSup_of_le n₀ (by rw [Set.indicator_of_mem hn₀]))
        (iSup_le fun n ↦ Set.indicator_le_self _ _ x))
    · rw [Set.indicator_of_notMem hx]
      exact (iSup_eq_bot.mpr fun n ↦ Set.indicator_of_notMem
        (fun h ↦ hx (Set.mem_iUnion.mpr ⟨n, h⟩)) g).symm
  rw [← lintegral_indicator measurableSet_Ioc, hind,
    lintegral_iSup (fun n ↦ (by fun_prop : Measurable g).indicator measurableSet_Ioc)
      (fun m n hmn x ↦ Set.indicator_le_indicator_of_subset
        (Set.Ioc_subset_Ioc_left (ha_anti hmn)) (fun _ ↦ by positivity) x)]
  have hstep : ∀ n : ℕ, ∫⁻ x, Set.indicator (Set.Ioc (a n) t) g x =
      ENNReal.ofReal (-1 / (2 * Real.log t) - -1 / (2 * Real.log (a n))) := fun n ↦ by
    rw [lintegral_indicator measurableSet_Ioc]
    exact lintegral_Ioc_logCusp (ha_pos n) (ha_lt n) ht1
  simp_rw [hstep]
  have hmono_val : Monotone (fun n : ℕ ↦
      ENNReal.ofReal (-1 / (2 * Real.log t) - -1 / (2 * Real.log (a n)))) := fun m n hmn ↦ by
    refine ENNReal.ofReal_le_ofReal (sub_le_sub_left ?_ _)
    have hlog_m : Real.log (a m) < 0 := by
      have h1 : Real.log (a m) < Real.log t := Real.log_lt_log (ha_pos m) (ha_lt m)
      have h2 : Real.log t ≤ -1 := by simpa [Real.log_exp] using Real.log_le_log ht0 ht1
      linarith
    have hlog_le : Real.log (a n) ≤ Real.log (a m) := Real.log_le_log (ha_pos n) (ha_anti hmn)
    calc -1 / (2 * Real.log (a n)) = 1 / (-2 * Real.log (a n)) := by ring
      _ ≤ 1 / (-2 * Real.log (a m)) := one_div_le_one_div_of_le (by linarith) (by linarith)
      _ = -1 / (2 * Real.log (a m)) := by ring
  have ha_tend0 : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a
      (by simpa [a, div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul t)
      (Filter.Eventually.of_forall ha_pos)
  have hsub_tend : Tendsto (fun n : ℕ ↦ -1 / (2 * Real.log (a n))) atTop (𝓝 0) := by
    simpa [neg_div, one_div] using (tendsto_inv_atBot_zero.comp
      ((Real.tendsto_log_nhdsGT_zero.comp ha_tend0).const_mul_atBot zero_lt_two)).neg
  have htend : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal (-1 / (2 * Real.log t) - -1 / (2 * Real.log (a n)))) atTop
      (𝓝 (ENNReal.ofReal (-1 / (2 * Real.log t)))) := by
    simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_const_nhds.sub hsub_tend)
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_val) htend

/-- Exact real lower-tail CDF of `logCuspHeavyMeasure` on `(0, exp (-1)]`:
`logCuspHeavyMeasure.real (Iic t) = -1 / (2 * log t)`. -/
theorem logCuspHeavyMeasure_real_Iic {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ Real.exp (-1)) :
    logCuspHeavyMeasure.real (Set.Iic t) = -1 / (2 * Real.log t) := by
  have hlog : Real.log t < 0 :=
    (Real.log_le_log ht0 ht1).trans_lt (by rw [Real.log_exp]; norm_num)
  have hnn : 0 ≤ -1 / (2 * Real.log t) := by
    rw [show -1 / (2 * Real.log t) = 1 / (-2 * Real.log t) by ring]
    exact div_nonneg zero_le_one (by linarith)
  rw [measureReal_def, logCuspHeavyMeasure_Iic ht0 ht1, ENNReal.toReal_ofReal hnn]

/-- Exact upper-tail `ℝ≥0∞` measure of `logCuspHeavyMeasure` on `(x, ∞)` for `x ≥ 1`. -/
theorem logCuspHeavyMeasure_Ioi {x : ℝ} (hx : 1 ≤ x) :
    logCuspHeavyMeasure (Set.Ioi x) = ENNReal.ofReal ((1 / 2) * x ^ (-(1 / 2 : ℝ))) := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  rw [logCuspHeavyMeasure_def, withDensity_apply _ measurableSet_Ioi]
  have hcongr : ∫⁻ y in Set.Ioi x, ENNReal.ofReal (logCuspHeavyDensity y) =
      ∫⁻ y in Set.Ioi x, ENNReal.ofReal ((1 / 4) * y ^ (-(3 / 2 : ℝ))) :=
    setLIntegral_congr_fun measurableSet_Ioi fun y hy ↦ by
      have hy1 : 1 ≤ y := hx.trans hy.out.le
      have hnot : y ∉ Set.Ioo 0 (Real.exp (-1)) := fun h ↦ (h.2.trans hexp_lt).not_ge hy1
      simp [logCuspHeavyDensity_apply, hnot, hy1]
  rw [hcongr]
  have hint : IntegrableOn (fun y : ℝ ↦ (1 / 4) * y ^ (-(3 / 2 : ℝ))) (Set.Ioi x) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) hx0).const_mul (1 / 4)
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioi x)] fun y : ℝ ↦ (1 / 4) * y ^ (-(3 / 2 : ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 ≤ y := (hx0.trans hy).le
    positivity
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) hx0]
  congr 1
  rw [show -(3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num]
  ring

/-- `logCuspHeavyMeasure` is a probability measure (`1 / 2` mass on `(0, exp (-1))` plus `1 / 2`
mass on `[1, ∞)`). -/
instance instIsProbabilityMeasureLogCuspHeavyMeasure :
    IsProbabilityMeasure logCuspHeavyMeasure := by
  refine ⟨?_⟩
  have hexp_pos : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hmid : logCuspHeavyMeasure (Set.Ioo (Real.exp (-1)) 1) = 0 := by
    rw [logCuspHeavyMeasure_def, withDensity_apply _ measurableSet_Ioo,
      setLIntegral_congr_fun measurableSet_Ioo (g := fun _ ↦ 0) fun y hy ↦ by
        have h1 : y ∉ Set.Ioo 0 (Real.exp (-1)) := fun h ↦ hy.1.not_gt h.2
        simp [logCuspHeavyDensity_apply, h1, not_le.mpr hy.2],
      lintegral_zero]
  have hIci1 : logCuspHeavyMeasure (Set.Ici 1) = logCuspHeavyMeasure (Set.Ioi 1) := by
    have hu : Set.Ici (1 : ℝ) = {1} ∪ Set.Ioi 1 := by ext y; simp [le_iff_eq_or_lt, eq_comm]
    rw [hu, measure_union (Set.disjoint_singleton_left.mpr (lt_irrefl 1)) measurableSet_Ioi,
      logCuspHeavyMeasure_ac (measure_singleton 1), zero_add]
  have huniv : (Set.univ : Set ℝ) =
      Set.Iic (Real.exp (-1)) ∪ (Set.Ioo (Real.exp (-1)) 1 ∪ Set.Ici 1) := by
    ext y; simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioo, Set.mem_Ici, true_iff]
    exact (le_or_gt y (Real.exp (-1))).imp_right fun hgt ↦
      (lt_or_ge y 1).imp_left fun hlt ↦ ⟨hgt, hlt⟩
  have hdisj1 : Disjoint (Set.Ioo (Real.exp (-1)) 1) (Set.Ici 1) :=
    Set.disjoint_left.mpr fun _y hy1 hy2 ↦ hy1.2.not_ge hy2
  have hdisj2 : Disjoint (Set.Iic (Real.exp (-1)))
      (Set.Ioo (Real.exp (-1)) 1 ∪ Set.Ici 1) :=
    Set.disjoint_left.mpr fun _y hy1 hy2 ↦
      hy2.elim (fun h ↦ hy1.not_gt h.1) (fun h ↦ (hy1.trans_lt hexp_lt).not_ge h)
  rw [huniv, measure_union hdisj2 (measurableSet_Ioo.union measurableSet_Ici),
    measure_union hdisj1 measurableSet_Ici, logCuspHeavyMeasure_Iic hexp_pos le_rfl,
    hmid, zero_add, hIci1, logCuspHeavyMeasure_Ioi le_rfl, Real.log_exp, Real.one_rpow,
    show (-1 / (2 * (-1 : ℝ)) : ℝ) = 1 / 2 by norm_num, show (1 / 2 : ℝ) * 1 = 1 / 2 by norm_num,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Exact real upper-tail survival function of `logCuspHeavyMeasure` for `x ≥ 1`:
`logCuspHeavyMeasure.real (Ioi x) = (1 / 2) * x ^ (-1 / 2)`. -/
theorem logCuspHeavyMeasure_real_Ioi {x : ℝ} (hx : 1 ≤ x) :
    logCuspHeavyMeasure.real (Set.Ioi x) = (1 / 2) * x ^ (-(1 / 2 : ℝ)) := by
  have hx0 : 0 ≤ x := zero_le_one.trans hx
  rw [measureReal_def, logCuspHeavyMeasure_Ioi hx, ENNReal.toReal_ofReal (by positivity)]

/-- `logCuspHeavyMeasure` satisfies the exact power-law tail condition `HasPowerLawTail` with
prefactor `A = 1 / 2` and exponent `α = 1 / 2`. -/
theorem hasPowerLawTail_logCuspHeavyMeasure :
    HasPowerLawTail logCuspHeavyMeasure (1 / 2) (1 / 2) := by
  rw [hasPowerLawTail_def]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [logCuspHeavyMeasure_real_Ioi hx, mul_left_comm, ← Real.rpow_add hx0,
    add_neg_cancel, Real.rpow_zero, mul_one]

/-- `logCuspHeavyMeasure` violates `HasPolyLowerTail` for every positive exponent `κ > 0` due to
its `(-2 * log t)⁻¹` cusp at `0`. -/
theorem not_hasPolyLowerTail_logCuspHeavyMeasure {κ : ℝ} (hκ : 0 < κ) :
    ¬ HasPolyLowerTail logCuspHeavyMeasure κ := by
  rw [hasPolyLowerTail_def]
  rintro ⟨x₀, hx₀, C₀, _hC₀, hbd⟩
  let t : ℝ := max (max 1 (-Real.log x₀)) (4 * C₀ / κ ^ 2 + 1)
  have ht1 : 1 ≤ t := (le_max_left 1 (-Real.log x₀)).trans (le_max_left _ _)
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1
  have ht_log : -Real.log x₀ ≤ t := (le_max_right 1 (-Real.log x₀)).trans (le_max_left _ _)
  have ht_large : 4 * C₀ / κ ^ 2 + 1 ≤ t := le_max_right _ _
  let x : ℝ := Real.exp (-t)
  have hx_le_x0 : x ≤ x₀ := (Real.exp_log hx₀) ▸ Real.exp_le_exp.mpr (by linarith)
  have hle := hbd x ⟨Real.exp_pos (-t), hx_le_x0⟩
  rw [logCuspHeavyMeasure_real_Iic (Real.exp_pos (-t)) (Real.exp_le_exp.mpr (by linarith)),
    Real.log_exp, show -1 / (2 * -t) = 1 / (2 * t) by ring, ← Real.exp_mul,
    show -t * κ = -(κ * t) by ring, Real.exp_neg] at hle
  have hexp_le : Real.exp (κ * t) ≤ 2 * C₀ * t := by
    have hexp_pos : 0 < Real.exp (κ * t) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 * t)) hexp_pos.le
    have hlhs : 2 * t * (1 / (2 * t)) * Real.exp (κ * t) = Real.exp (κ * t) := by
      field_simp [ht_pos.ne']
    have hrhs : 2 * t * (C₀ * (Real.exp (κ * t))⁻¹) * Real.exp (κ * t) = 2 * C₀ * t := by
      field_simp [hexp_pos.ne']
    linarith
  have hquad : (κ * t) ^ 2 / 2 ≤ Real.exp (κ * t) := by
    have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg hκ.le ht_pos.le) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hsum
    linarith [mul_nonneg hκ.le ht_pos.le]
  have hκ2 : 0 < κ ^ 2 := sq_pos_of_pos hκ
  have hgt : 4 * C₀ < κ ^ 2 * t := calc
    4 * C₀ = κ ^ 2 * (4 * C₀ / κ ^ 2) := by field_simp [hκ2.ne']
    _ < κ ^ 2 * (4 * C₀ / κ ^ 2 + 1) := by nlinarith
    _ ≤ κ ^ 2 * t := mul_le_mul_of_nonneg_left ht_large hκ2.le
  nlinarith [ht_pos]

end LogCuspMeasure

/-! ### Pointwise lower bound on `binaryKL` for exponential intensities -/

section BinaryKLLowerBound

/-- Universal pointwise lower bound on binary KL divergence for exponential connection
probabilities: for every `a ≥ 0` and `c > 0`,
`ENNReal.ofReal (c * exp (-a) - 2) ≤ binaryKL (expConnProb a) (expConnProb c)`. -/
theorem ofReal_mul_exp_neg_sub_two_le_binaryKL_expConnProb {a c : ℝ} (ha : 0 ≤ a) (hc : 0 < c) :
    ENNReal.ofReal (c * Real.exp (-a) - 2) ≤ binaryKL (expConnProb a) (expConnProb c) := by
  have hq := coe_expConnProb_mem_Ioo_of_pos hc
  rw [binaryKL_of_pos_of_lt_one (expConnProb a) hq.1 hq.2]
  refine ENNReal.ofReal_le_ofReal ?_
  have hp_sub : 1 - (expConnProb a : ℝ) = Real.exp (-a) := one_sub_coe_expConnProb_of_nonneg ha
  have hq_sub : 1 - (expConnProb c : ℝ) = Real.exp (-c) := one_sub_coe_expConnProb_of_nonneg hc.le
  have hterm1 : -1 ≤ (expConnProb a : ℝ) * Real.log ((expConnProb a : ℝ) / expConnProb c) := by
    rcases (expConnProb a).2.1.eq_or_lt with hp0 | hp0
    · rw [← hp0]; norm_num
    · have hlog_le : Real.log (expConnProb a : ℝ) ≤
          Real.log ((expConnProb a : ℝ) / expConnProb c) :=
        Real.log_le_log hp0 (le_div_self hp0.le hq.1 hq.2.le)
      have hlog_inv : -Real.log (expConnProb a : ℝ) ≤ (expConnProb a : ℝ)⁻¹ - 1 := by
        simpa using Real.log_le_sub_one_of_pos (inv_pos.mpr hp0)
      have hp_log : -1 ≤ (expConnProb a : ℝ) * Real.log (expConnProb a : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left (by linarith : 1 - (expConnProb a : ℝ)⁻¹ ≤
          Real.log (expConnProb a : ℝ)) hp0.le
        have hsimp : (expConnProb a : ℝ) * (1 - (expConnProb a : ℝ)⁻¹) =
            (expConnProb a : ℝ) - 1 := by field_simp [hp0.ne']
        linarith [hp0]
      exact hp_log.trans (mul_le_mul_of_nonneg_left hlog_le hp0.le)
  have hterm2 : c * Real.exp (-a) - 1 ≤
      (1 - (expConnProb a : ℝ)) *
        Real.log ((1 - (expConnProb a : ℝ)) / (1 - expConnProb c)) := by
    rw [hp_sub, hq_sub, ← Real.exp_sub, Real.log_exp, sub_neg_eq_add]
    have ha_exp : a * Real.exp (-a) ≤ 1 := by
      calc a * Real.exp (-a) ≤ Real.exp a * Real.exp (-a) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp a]) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  linarith

end BinaryKLLowerBound

/-! ### Coupling-independent divergence of expected specific relative entropy -/

section CouplingIndependentDivergence

private lemma ofReal_sum_le {α : Type*} (s : Finset α) (f : α → ℝ) :
    ENNReal.ofReal (∑ a ∈ s, f a) ≤ ∑ a ∈ s, ENNReal.ofReal (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ENNReal.ofReal_add_le.trans (add_le_add_right ih _)

private lemma sum_ordered_le_two_mul_sum_nonDiagPairs {N : ℕ} (g : Sym2 (Fin N) → ℝ≥0∞)
    (A : Finset (Fin N)) :
    ∑ J : Fin N, ∑ I ∈ A.erase J, g s(I, J) ≤ 2 * ∑ e ∈ nonDiagPairs (Fin N), g e := by
  have hsub : ∑ J : Fin N, ∑ I ∈ A.erase J, g s(I, J) ≤
      ∑ J : Fin N, ∑ I ∈ Finset.univ.erase J, g s(I, J) :=
    Finset.sum_le_sum fun J _ ↦
      Finset.sum_le_sum_of_subset (Finset.erase_subset_erase J (Finset.subset_univ A))
  refine hsub.trans_eq ?_
  let O : Finset (Fin N × Fin N) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p ↦ p.1 ≠ p.2)
  have hO_eq : ∑ J : Fin N, ∑ I ∈ Finset.univ.erase J, g s(I, J) =
      ∑ p ∈ O, g s(p.1, p.2) := by
    rw [Finset.sum_filter, Finset.sum_product_right]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    rw [← Finset.sum_filter]
    congr 1; ext I; simp [Finset.mem_erase, and_comm]
  rw [hO_eq, ← Finset.sum_fiberwise_of_maps_to (s := O) (t := nonDiagPairs (Fin N))
    (g := fun p ↦ s(p.1, p.2)) (fun p hp ↦ by
      simp only [O, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      exact mem_nonDiagPairs_iff.mpr (by simpa [Sym2.mk_isDiag_iff] using hp)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with | _ u v =>
  have huv : u ≠ v := by simpa [Sym2.mk_isDiag_iff] using mem_nonDiagPairs_iff.mp he
  have hji : (u, v) ≠ (v, u) := fun h ↦ huv (congrArg Prod.fst h)
  have hfib : O.filter (fun p ↦ s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
    ext ⟨p₁, p₂⟩
    simp only [O, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Sym2.eq_iff, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, rfl⟩]
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact ⟨huv, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨huv.symm, Or.inr ⟨rfl, rfl⟩⟩
  rw [hfib, Finset.sum_pair hji, Sym2.eq_swap, two_mul]

private lemma renormConnProb_logCusp_eq (m L ℓ : ℕ) (hℓ : ℓ ≤ L) (hm : 2 ≤ m)
    (x : Fin (m ^ L) → ℝ) :
    renormConnProb (blockAgg m L ℓ hℓ hm)
        (invEdgeIntensity (((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / (1 / 2 : ℝ)))))
        (invEdgeIntensity_symm (((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / (1 / 2 : ℝ)))))
        (invLoopIntensity (((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / (1 / 2 : ℝ))))) x =
      connProbOfIntensity (invEdgeIntensity 1) (invEdgeIntensity_symm 1) (invLoopIntensity 1)
        (fun I ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-2 : ℝ) *
          blockWeightSum (blockAgg m L ℓ hℓ hm) x I) := by
  have hk_pos : (0 : ℝ) < (m ^ ℓ : ℕ) := Nat.cast_pos.mpr (pow_pos (by omega) ℓ)
  have hexp1 : -(1 / (1 / 2 : ℝ)) = (-2 : ℝ) := by norm_num
  have hexp2 : ((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / (1 / 2 : ℝ))) =
      (((m ^ ℓ : ℕ) : ℝ) ^ (-2 : ℝ)) ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
    congr 1; norm_num
  funext e'
  induction e' using Sym2.ind with | _ I J =>
  by_cases hIJ : I = J
  · subst hIJ
    rw [renormConnProb_diag, connProbOfIntensity_def, pairIntensity_diag,
      renormEdgeIntensity_inv, renormLoopIntensity_inv]
    congr 1
    simp only [invEdgeIntensity_def, invLoopIntensity_def, hexp1, hexp2]
    ring
  · rw [renormConnProb_mk_of_ne _ _ _ _ _ hIJ, connProbOfIntensity_def,
      pairIntensity_mk_of_ne _ _ _ _ hIJ, renormEdgeIntensity_inv]
    congr 1
    simp only [invEdgeIntensity_def, hexp2]
    ring

private lemma pointwise_specificEdgeKLENNReal_ge {N k : ℕ} (hN : 2 ≤ N) {δ η : ℝ} (hδ : 0 < δ)
    {xhat y : Fin N → ℝ}
    (hcard : (N : ℝ) * (1 / (6 * Real.log N)) ^ k / 2 ≤
      ((Finset.univ.filter (fun I : Fin N ↦ xhat I ≤ (N : ℝ) ^ (-3 : ℝ))).card : ℝ))
    (htwo : 2 ≤ (N : ℝ) * (1 / (6 * Real.log N)) ^ k / 2)
    (hx_nn : ∀ I : Fin N, 0 ≤ xhat I)
    (hx_ub : ∀ J : Fin N, xhat J ≤ (N : ℝ) ^ 3)
    (hy_lb : ∀ I : Fin N, 1 / (8 * Real.log N) ≤ y I)
    (hy_sum : (N : ℝ) ^ 2 ≤ ∑ J : Fin N, y J) :
    ENNReal.ofReal ((δ * Real.exp (-1) / (32 * (6 : ℝ) ^ k)) *
        ((N : ℝ) / Real.log N ^ (k + 1)) - 2) ≤
      specificEdgeKLENNReal (Fin N)
        (connProbOfIntensity (invEdgeIntensity 1) (invEdgeIntensity_symm 1)
          (invLoopIntensity 1) xhat)
        (connProbOfIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
          (invLoopIntensity η) y) := by
  let p := connProbOfIntensity (invEdgeIntensity 1) (invEdgeIntensity_symm 1)
    (invLoopIntensity 1) xhat
  let q := connProbOfIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
    (invLoopIntensity η) y
  let A : Finset (Fin N) := Finset.univ.filter (fun I : Fin N ↦ xhat I ≤ (N : ℝ) ^ (-3 : ℝ))
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  have hA2 : 2 ≤ (A.card : ℝ) := htwo.trans hcard
  have hA2_nat : 2 ≤ A.card := by exact_mod_cast hA2
  let αN : ℝ := δ * Real.exp (-1) / (8 * Real.log N)
  have hαN_pos : 0 < αN := by positivity
  have hpair : ∀ J : Fin N, ∀ I ∈ A.erase J,
      ENNReal.ofReal (αN * y J - 2) ≤ binaryKL (p s(I, J)) (q s(I, J)) := by
    intro J I hI
    have hIJ : I ≠ J := Finset.ne_of_mem_erase hI
    have hIA : xhat I ≤ (N : ℝ) ^ (-3 : ℝ) :=
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hI)).2
    have hp_eq : p s(I, J) = expConnProb (xhat I * xhat J) := by
      simp [p, connProbOfIntensity_def, pairIntensity_mk_of_ne _ _ _ _ hIJ, invEdgeIntensity_def]
    have hq_eq : q s(I, J) = expConnProb (δ * y I * y J) := by
      simp [q, connProbOfIntensity_def, pairIntensity_mk_of_ne _ _ _ _ hIJ, invEdgeIntensity_def]
    have hyI_pos : 0 < y I := (by positivity : 0 < 1 / (8 * Real.log N)).trans_le (hy_lb I)
    have hyJ_pos : 0 < y J := (by positivity : 0 < 1 / (8 * Real.log N)).trans_le (hy_lb J)
    have hprod_le : xhat I * xhat J ≤ 1 := by
      calc xhat I * xhat J ≤ (N : ℝ) ^ (-3 : ℝ) * (N : ℝ) ^ 3 :=
            mul_le_mul hIA (hx_ub J) (hx_nn J) (by positivity)
        _ = 1 := by
            rw [← Real.rpow_natCast, ← Real.rpow_add hN_pos]
            norm_num
    have hexp_ge : Real.exp (-1) ≤ Real.exp (-(xhat I * xhat J)) :=
      Real.exp_le_exp.mpr (by linarith)
    rw [hp_eq, hq_eq]
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      (ofReal_mul_exp_neg_sub_two_le_binaryKL_expConnProb
        (mul_nonneg (hx_nn I) (hx_nn J)) (by positivity))
    have hmul1 : δ * (1 / (8 * Real.log N)) * y J * Real.exp (-1) ≤
        δ * y I * y J * Real.exp (-(xhat I * xhat J)) :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hy_lb I) hδ.le) hyJ_pos.le)
        hexp_ge (Real.exp_pos _).le (by positivity)
    have hα_eq : αN * y J = δ * (1 / (8 * Real.log N)) * y J * Real.exp (-1) := by
      dsimp [αN]; ring
    linarith
  have hsum_real : (N : ℝ) ^ 2 *
      ((δ * Real.exp (-1) / (32 * (6 : ℝ) ^ k)) * ((N : ℝ) / Real.log N ^ (k + 1)) - 2) ≤
      ∑ J : Fin N, ∑ _I ∈ A.erase J, (αN * y J - 2) := by
    have hJ : ∀ J : Fin N, (A.card : ℝ) / 2 * αN * y J - 2 * (N : ℝ) ≤
        ∑ _I ∈ A.erase J, (αN * y J - 2) := fun J ↦ by
      rw [Finset.sum_const, nsmul_eq_mul]
      have herase_lb : (A.card : ℝ) / 2 ≤ ((A.erase J).card : ℝ) := by
        by_cases hJA : J ∈ A
        · have hc := Finset.card_erase_of_mem hJA
          have h1 : (A.card : ℝ) - 1 ≤ ((A.erase J).card : ℝ) := by
            rw [hc, Nat.cast_sub (by omega : 1 ≤ A.card)]; simp
          linarith
        · rw [Finset.erase_eq_of_notMem hJA]; linarith
      have herase_ub : ((A.erase J).card : ℝ) ≤ (N : ℝ) := by
        calc ((A.erase J).card : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast Finset.card_erase_le
          _ ≤ (Fintype.card (Fin N) : ℝ) := by exact_mod_cast Finset.card_le_univ A
          _ = (N : ℝ) := by simp
      have hyJ_pos : 0 < y J := (by positivity : 0 < 1 / (8 * Real.log N)).trans_le (hy_lb J)
      have hm1 : (A.card : ℝ) / 2 * (αN * y J) ≤ ((A.erase J).card : ℝ) * (αN * y J) :=
        mul_le_mul_of_nonneg_right herase_lb (by positivity)
      linarith
    calc (N : ℝ) ^ 2 *
          ((δ * Real.exp (-1) / (32 * (6 : ℝ) ^ k)) * ((N : ℝ) / Real.log N ^ (k + 1)) - 2)
        = ((N : ℝ) * (1 / (6 * Real.log N)) ^ k / 2) / 2 * αN * (N : ℝ) ^ 2 - 2 * (N : ℝ) ^ 2 := by
          dsimp [αN]; rw [one_div_pow, mul_pow, pow_succ]; field_simp [hlogN_pos.ne']; ring
      _ ≤ (A.card : ℝ) / 2 * αN * (∑ J : Fin N, y J) - 2 * (N : ℝ) ^ 2 := by
          have h1 : ((N : ℝ) * (1 / (6 * Real.log N)) ^ k / 2) / 2 * αN ≤
              (A.card : ℝ) / 2 * αN :=
            mul_le_mul_of_nonneg_right (by linarith) hαN_pos.le
          have h2 : ((N : ℝ) * (1 / (6 * Real.log N)) ^ k / 2) / 2 * αN * (N : ℝ) ^ 2 ≤
              (A.card : ℝ) / 2 * αN * (∑ J : Fin N, y J) :=
            mul_le_mul h1 hy_sum (by positivity) (by positivity)
          linarith
      _ = ∑ J : Fin N, ((A.card : ℝ) / 2 * αN * y J - 2 * (N : ℝ)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_fin,
            nsmul_eq_mul]; ring
      _ ≤ ∑ J : Fin N, ∑ _I ∈ A.erase J, (αN * y J - 2) := Finset.sum_le_sum fun J _ ↦ hJ J
  let B : ℝ := (δ * Real.exp (-1) / (32 * (6 : ℝ) ^ k)) * ((N : ℝ) / Real.log N ^ (k + 1)) - 2
  rcases le_or_gt B 0 with hB | hB
  · rw [ENNReal.ofReal_eq_zero.mpr hB]; exact bot_le
  have hsum_step : ∑ J : Fin N, ENNReal.ofReal (∑ _I ∈ A.erase J, (αN * y J - 2)) ≤
      ∑ J : Fin N, ∑ I ∈ A.erase J, binaryKL (p s(I, J)) (q s(I, J)) :=
    Finset.sum_le_sum fun J _ ↦ (ofReal_sum_le (A.erase J) _).trans
      (Finset.sum_le_sum fun I hI ↦ hpair J I hI)
  have h2sum : ENNReal.ofReal ((N : ℝ) ^ 2 * B) ≤
      2 * ∑ e ∈ nonDiagPairs (Fin N), binaryKL (p e) (q e) :=
    (ENNReal.ofReal_le_ofReal hsum_real).trans <|
      (ofReal_sum_le Finset.univ _).trans <|
        hsum_step.trans (sum_ordered_le_two_mul_sum_nonDiagPairs (fun e ↦ binaryKL (p e) (q e)) A)
  have hch_pos : 0 < N.choose 2 := Nat.choose_pos hN
  have hch_le : 2 * (N.choose 2 : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hmul : 2 * N.choose 2 = N * (N - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self N).two_dvd]
    have hle_nat : 2 * N.choose 2 ≤ N ^ 2 := by
      rw [sq]; exact hmul.trans_le (Nat.mul_le_mul_left N (Nat.sub_le N 1))
    exact_mod_cast hle_nat
  have hinv_ge : ((N : ℝ) ^ 2)⁻¹ ≤ 2⁻¹ * ((N.choose 2 : ℝ)⁻¹) := by
    rw [← mul_inv]; exact inv_anti₀ (by positivity) hch_le
  rw [specificEdgeKLENNReal_def, Fintype.card_fin, klDiv_edgeGraphLaw_eq_sum]
  calc ENNReal.ofReal B
      = ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) ^ 2 * B)) := by
          congr 1; field_simp [hN_pos.ne']
    _ ≤ ENNReal.ofReal ((2⁻¹ * ((N.choose 2 : ℝ)⁻¹)) * ((N : ℝ) ^ 2 * B)) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hinv_ge (by positivity))
    _ = ENNReal.ofReal (2⁻¹ * ((N.choose 2 : ℝ)⁻¹)) * ENNReal.ofReal ((N : ℝ) ^ 2 * B) :=
          ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (2⁻¹ * ((N.choose 2 : ℝ)⁻¹)) *
          (ENNReal.ofReal 2 * ∑ e ∈ nonDiagPairs (Fin N), binaryKL (p e) (q e)) := by
          rw [ENNReal.ofReal_ofNat]; exact mul_le_mul_of_nonneg_left h2sum zero_le
    _ = ENNReal.ofReal ((N.choose 2 : ℝ)⁻¹) *
          ∑ e ∈ nonDiagPairs (Fin N), binaryKL (p e) (q e) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2; ring

private lemma map_rescaledBlockWeightSum_pi (m L ℓ : ℕ) (hℓ : ℓ ≤ L) (hm : 2 ≤ m)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    (Measure.pi fun _ : Fin (m ^ L) ↦ μ).map
        (fun x I ↦ c * blockWeightSum (blockAgg m L ℓ hℓ hm) x I) =
      Measure.pi fun _ : Fin (m ^ (L - ℓ)) ↦
        (Measure.pi fun _ : Fin (m ^ ℓ) ↦ μ).map (fun y ↦ c * ∑ j, y j) := by
  let π := blockAgg m L ℓ hℓ hm
  let W := Fin (m ^ (L - ℓ))
  let k := m ^ ℓ
  let equivFib (I : W) : {v : Fin (m ^ L) // π v = I} ≃ Fin k :=
    Fintype.equivFinOfCardEq
      ((Fintype.card_subtype _).trans (card_blockAgg_fiber m L ℓ hℓ hm I))
  let eV : (Σ _ : W, Fin k) ≃ Fin (m ^ L) :=
    (Equiv.sigmaCongrRight fun I ↦ (equivFib I).symm).trans (Equiv.sigmaFiberEquiv π)
  let Φ : (Fin (m ^ L) → ℝ) ≃ᵐ (∀ _ : W, Fin k → ℝ) :=
    (MeasurableEquiv.piCongrLeft (fun _ : Σ _ : W, Fin k ↦ ℝ) eV.symm).trans
      (MeasurableEquiv.piCurry fun _ _ ↦ ℝ)
  have hΦ_mp : MeasurePreserving Φ (Measure.pi fun _ : Fin (m ^ L) ↦ μ)
      (Measure.pi fun _ : W ↦ Measure.pi fun _ : Fin k ↦ μ) :=
    (TauCeti.measurePreserving_piCurry (fun (_ : W) (_ : Fin k) ↦ μ)).comp
      (measurePreserving_piCongrLeft (fun _ : Σ _ : W, Fin k ↦ μ) eV.symm)
  have hsum_eq : (fun x : Fin (m ^ L) → ℝ ↦ fun I : W ↦ c * blockWeightSum π x I) =
      (fun z : (∀ _ : W, Fin k → ℝ) ↦ fun I : W ↦ c * ∑ j : Fin k, z I j) ∘ Φ := by
    funext x I
    simp only [Function.comp_apply, blockWeightSum_def]
    congr 1
    refine (Finset.sum_bij (fun (j : Fin k) _ ↦ ((equivFib I).symm j).1)
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((equivFib I).symm j).2⟩)
      (fun j₁ _ j₂ _ h ↦ (equivFib I).symm.injective (Subtype.ext h))
      (fun v hv ↦ ⟨equivFib I ⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, by simp⟩)
      fun j _ ↦ ?_).symm
    simp only [Φ, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCurry, Sigma.curry,
      MeasurableEquiv.coe_piCongrLeft]
    rw [← eV.symm_apply_apply ⟨I, j⟩, Equiv.piCongrLeft_apply_apply]
    rfl
  have hinner : Measurable (fun y : Fin k → ℝ ↦ c * ∑ j : Fin k, y j) := by fun_prop
  have houter : Measurable (fun z : (∀ _ : W, Fin k → ℝ) ↦ fun I : W ↦ c * ∑ j : Fin k, z I j) :=
    measurable_pi_iff.mpr fun I ↦ hinner.comp (measurable_pi_apply I)
  rw [hsum_eq, ← Measure.map_map houter Φ.measurable, hΦ_mp.map_eq,
    Measure.pi_map_pi fun _ ↦ hinner.aemeasurable]

private lemma event1_compl_prob_le (m L ℓ : ℕ) (hℓ : ℓ ≤ L) (hm : 2 ≤ m)
    (hN : 2 ≤ m ^ (L - ℓ)) :
    (Measure.pi fun _ : Fin (m ^ L) ↦ logCuspHeavyMeasure)
        {x | ((Finset.univ.filter (fun I : Fin (m ^ (L - ℓ)) ↦
          ((m ^ ℓ : ℕ) : ℝ) ^ (-2 : ℝ) * blockWeightSum (blockAgg m L ℓ hℓ hm) x I ≤
            ((m ^ (L - ℓ) : ℕ) : ℝ) ^ (-3 : ℝ))).card : ℝ) <
          ((m ^ (L - ℓ) : ℕ) : ℝ) *
            (1 / (6 * Real.log (m ^ (L - ℓ) : ℕ))) ^ (m ^ ℓ) / 2} ≤
      ENNReal.ofReal ((6 : ℝ) ^ (2 * m ^ ℓ) *
        (Real.log (m ^ (L - ℓ) : ℕ) ^ (2 * m ^ ℓ) / (m ^ (L - ℓ) : ℕ))) := by
  let k := m ^ ℓ
  let N := m ^ (L - ℓ)
  have hk_pos : 0 < k := pow_pos (by omega) ℓ
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk_pos
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let ε : ℝ := (N : ℝ) ^ (-3 : ℝ)
  have hε_pos : 0 < ε := Real.rpow_pos_of_pos hN_pos (-3)
  have hε_le_e : ε ≤ Real.exp (-1) := by
    have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN
    have hε_le_8 : ε ≤ 1 / 8 := by
      calc (N : ℝ) ^ (-3 : ℝ) ≤ (2 : ℝ) ^ (-3 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos zero_lt_two h2N (by norm_num)
        _ = 1 / 8 := by norm_num
    have he_ge_4 : 1 / 4 ≤ Real.exp (-1) := by
      have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
      calc (1 / 4 : ℝ) = (1 / 2) * (1 / 2) := by norm_num
        _ ≤ Real.exp (-(1 / 2 : ℝ)) * Real.exp (-(1 / 2 : ℝ)) :=
            mul_le_mul hhalf hhalf (by norm_num) (Real.exp_pos _).le
        _ = Real.exp (-1) := by rw [← Real.exp_add]; norm_num
    linarith
  let νk : Measure ℝ :=
    (Measure.pi fun _ : Fin k ↦ logCuspHeavyMeasure).map
      (fun y : Fin k → ℝ ↦ (k : ℝ) ^ (-2 : ℝ) * ∑ j, y j)
  let _ : IsProbabilityMeasure νk := (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr
    inferInstance
  have hq_ge : (1 / (6 * Real.log N)) ^ k ≤ νk.real (Set.Iic ε) := by
    have hsub : Set.univ.pi (fun _ : Fin k ↦ Set.Iic ε) ⊆
        (fun y : Fin k → ℝ ↦ (k : ℝ) ^ (-2 : ℝ) * ∑ j, y j) ⁻¹' Set.Iic ε := by
      intro y hy
      simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Iic, Set.mem_preimage] at hy ⊢
      have hsum : ∑ j : Fin k, y j ≤ (k : ℝ) ^ 2 * ε := by
        have hk_le_sq : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
          simpa [sq] using mul_le_mul_of_nonneg_left hk1 (Nat.cast_nonneg k)
        calc ∑ j : Fin k, y j ≤ ∑ _j : Fin k, ε := Finset.sum_le_sum fun j _ ↦ hy j
          _ = (k : ℝ) * ε := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (k : ℝ) ^ 2 * ε := mul_le_mul_of_nonneg_right hk_le_sq hε_pos.le
      calc (k : ℝ) ^ (-2 : ℝ) * ∑ j, y j ≤ (k : ℝ) ^ (-2 : ℝ) * ((k : ℝ) ^ 2 * ε) :=
            mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (Nat.cast_nonneg k) _)
        _ = ε := by
            rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add (by positivity : (0 : ℝ) < k)]
            norm_num
    rw [map_measureReal_apply (by fun_prop) measurableSet_Iic]
    refine (?_ : (1 / (6 * Real.log N)) ^ k ≤
        (Measure.pi fun _ : Fin k ↦ logCuspHeavyMeasure).real
          (Set.univ.pi fun _ ↦ Set.Iic ε)).trans (measureReal_mono hsub)
    rw [measureReal_def, Measure.pi_pi, Finset.prod_const, Finset.card_fin, ENNReal.toReal_pow,
      ← measureReal_def, logCuspHeavyMeasure_real_Iic hε_pos hε_le_e]
    have hlogε : -1 / (2 * Real.log ε) = 1 / (6 * Real.log N) := by
      dsimp [ε]; rw [Real.log_rpow hN_pos]; ring
    rw [hlogε]
  let f : ℝ → ℝ := Set.indicator (Set.Iic ε) 1
  have hmean : ∫ a, f a ∂νk = νk.real (Set.Iic ε) := integral_indicator_one measurableSet_Iic
  have hq_pos : 0 < νk.real (Set.Iic ε) := (pow_pos (by positivity) k).trans_le hq_ge
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  let T : Set (Fin N → ℝ) :=
    {z | ((Finset.univ.filter (fun I : Fin N ↦ z I ≤ ε)).card : ℝ) <
      (N : ℝ) * (1 / (6 * Real.log N)) ^ k / 2}
  have hT_meas : MeasurableSet T := by
    have hsum_f : (fun z : Fin N → ℝ ↦
        ((Finset.univ.filter (fun I : Fin N ↦ z I ≤ ε)).card : ℝ)) =
        fun z ↦ ∑ I : Fin N, f (z I) := by
      ext z; simp [f, Set.indicator_apply, Finset.sum_boole]
    exact measurableSet_lt (by rw [hsum_f]; exact Finset.measurable_sum _ fun I _ ↦
      (measurable_one.indicator measurableSet_Iic).comp (measurable_pi_apply I)) measurable_const
  have hT_sub : T ⊆
      {z : Fin N → ℝ | νk.real (Set.Iic ε) / 2 ≤
        |(∑ I : Fin N, f (z I)) / Fintype.card (Fin N) - ∫ a, f a ∂νk|} := by
    intro z hz
    simp only [T, Set.mem_ofPred_eq] at hz
    have hcard_eq : (∑ I : Fin N, f (z I)) =
        ((Finset.univ.filter (fun I : Fin N ↦ z I ≤ ε)).card : ℝ) := by
      simp [f, Set.indicator_apply, Finset.sum_boole]
    rw [Set.mem_ofPred_eq, hcard_eq, Fintype.card_fin, hmean]
    have hlt : ((Finset.univ.filter (fun I : Fin N ↦ z I ≤ ε)).card : ℝ) / (N : ℝ) <
        νk.real (Set.Iic ε) / 2 := by
      rw [div_lt_iff₀ hN_pos]
      calc ((Finset.univ.filter (fun I : Fin N ↦ z I ≤ ε)).card : ℝ)
          < (N : ℝ) * (1 / (6 * Real.log N)) ^ k / 2 := hz
        _ ≤ (N : ℝ) * (νk.real (Set.Iic ε) / 2) := by
            have := mul_le_mul_of_nonneg_left hq_ge hN_pos.le; linarith
        _ = νk.real (Set.Iic ε) / 2 * (N : ℝ) := by ring
    exact (by linarith : νk.real (Set.Iic ε) / 2 ≤
      -( ((Finset.univ.filter (fun I ↦ z I ≤ ε)).card : ℝ) / N - νk.real (Set.Iic ε))).trans
      (neg_le_abs _)
  have hdev := TauCeti.measureReal_pi_deviation_le (ι := Fin N) (ν := νk) (f := f)
    (measurable_one.indicator measurableSet_Iic).aemeasurable
    (Filter.Eventually.of_forall fun x ↦ by by_cases hx : x ∈ Set.Iic ε <;> simp [f, hx])
    (half_pos hq_pos)
  have hT_real : (Measure.pi fun _ : Fin N ↦ νk).real T ≤
      (6 : ℝ) ^ (2 * k) * (Real.log N ^ (2 * k) / N) := by
    refine (measureReal_mono hT_sub).trans (hdev.trans ?_)
    rw [Fintype.card_fin]
    have hsimp : 1 / 4 / ((N : ℝ) * (νk.real (Set.Iic ε) / 2) ^ 2) =
        1 / ((N : ℝ) * νk.real (Set.Iic ε) ^ 2) := by
      field_simp [hN_pos.ne', hq_pos.ne']; ring
    rw [hsimp]
    have hq2 : (1 / (6 * Real.log N)) ^ (2 * k) ≤ νk.real (Set.Iic ε) ^ 2 := by
      have h1 : ((1 / (6 * Real.log N)) ^ k) ^ 2 ≤ νk.real (Set.Iic ε) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hq_ge 2
      rwa [← pow_mul, mul_comm k 2] at h1
    calc 1 / ((N : ℝ) * νk.real (Set.Iic ε) ^ 2)
        ≤ 1 / ((N : ℝ) * (1 / (6 * Real.log N)) ^ (2 * k)) :=
          one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hq2 hN_pos.le)
      _ = (6 : ℝ) ^ (2 * k) * (Real.log N ^ (2 * k) / N) := by
          rw [one_div_pow, mul_pow]; field_simp [hN_pos.ne', hlogN_pos.ne']
  have hmap := map_rescaledBlockWeightSum_pi m L ℓ hℓ hm logCuspHeavyMeasure
    (((m ^ ℓ : ℕ) : ℝ) ^ (-2 : ℝ))
  have hmeas_agg : Measurable (fun x : Fin (m ^ L) → ℝ ↦ fun I : Fin N ↦
      ((m ^ ℓ : ℕ) : ℝ) ^ (-2 : ℝ) * blockWeightSum (blockAgg m L ℓ hℓ hm) x I) := by
    refine measurable_pi_iff.mpr fun I ↦ measurable_const.mul ?_
    simp_rw [blockWeightSum_def]
    exact Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hpre_eq : (Measure.pi fun _ : Fin (m ^ L) ↦ logCuspHeavyMeasure)
      ((fun x : Fin (m ^ L) → ℝ ↦ fun I : Fin N ↦
        ((m ^ ℓ : ℕ) : ℝ) ^ (-2 : ℝ) * blockWeightSum (blockAgg m L ℓ hℓ hm) x I) ⁻¹' T) =
      (Measure.pi fun _ : Fin N ↦ νk) T := by
    rw [← Measure.map_apply hmeas_agg hT_meas, hmap]
  rw [show {x : Fin (m ^ L) → ℝ | ((Finset.univ.filter (fun I : Fin N ↦
        ((m ^ ℓ : ℕ) : ℝ) ^ (-2 : ℝ) * blockWeightSum (blockAgg m L ℓ hℓ hm) x I ≤ ε)).card : ℝ) <
        (N : ℝ) * (1 / (6 * Real.log N)) ^ k / 2} =
      (fun x : Fin (m ^ L) → ℝ ↦ fun I : Fin N ↦
        ((m ^ ℓ : ℕ) : ℝ) ^ (-2 : ℝ) * blockWeightSum (blockAgg m L ℓ hℓ hm) x I) ⁻¹' T from rfl,
    hpre_eq, ← ENNReal.ofReal_toReal (measure_ne_top _ _)]
  exact ENNReal.ofReal_le_ofReal hT_real

private lemma event2_compl_prob_le (m L ℓ : ℕ) (hℓ : ℓ ≤ L) (hm : 2 ≤ m)
    (hN : 1 ≤ m ^ (L - ℓ)) :
    (Measure.pi fun _ : Fin (m ^ L) ↦ logCuspHeavyMeasure)
        {x | ¬ ∀ i : Fin (m ^ L), 0 ≤ x i ∧
          x i ≤ ((m ^ ℓ : ℕ) : ℝ) * ((m ^ (L - ℓ) : ℕ) : ℝ) ^ 3} ≤
      ENNReal.ofReal ((1 / 2) * ((m ^ ℓ : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
        ((m ^ (L - ℓ) : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
  let k := m ^ ℓ
  let N := m ^ (L - ℓ)
  let M : ℝ := (k : ℝ) * (N : ℝ) ^ 3
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (pow_pos (by omega) ℓ)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hM1 : 1 ≤ M := by
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (pow_pos (by omega : 0 < m) ℓ)
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    exact one_le_mul_of_one_le_of_one_le hk1 (one_le_pow₀ hN1)
  have hset : {x : Fin (m ^ L) → ℝ | ¬ ∀ i : Fin (m ^ L), 0 ≤ x i ∧ x i ≤ M} ⊆
      ⋃ i : Fin (m ^ L), (fun x : Fin (m ^ L) → ℝ ↦ x i) ⁻¹' (Set.Iio 0 ∪ Set.Ioi M) := by
    intro x hx
    simp only [Set.mem_ofPred_eq, not_forall, not_and_or, not_le] at hx
    rcases hx with ⟨i, hi⟩
    exact Set.mem_iUnion.mpr ⟨i, hi⟩
  have hsingle : ∀ i : Fin (m ^ L),
      (Measure.pi fun _ : Fin (m ^ L) ↦ logCuspHeavyMeasure)
          ((fun x : Fin (m ^ L) → ℝ ↦ x i) ⁻¹' (Set.Iio 0 ∪ Set.Ioi M)) ≤
        ENNReal.ofReal ((1 / 2) * M ^ (-(1 / 2 : ℝ))) := fun i ↦ by
    rw [(measurePreserving_eval (fun _ : Fin (m ^ L) ↦ logCuspHeavyMeasure) i).measure_preimage
      (measurableSet_Iio.union measurableSet_Ioi).nullMeasurableSet]
    exact (measure_union_le _ _).trans_eq (by
      rw [logCuspHeavyMeasure_Iio_zero, zero_add, logCuspHeavyMeasure_Ioi hM1])
  have hpow_eq : (m ^ L : ℕ) = k * N := by
    dsimp [k, N]; rw [← pow_add, Nat.add_sub_of_le hℓ]
  calc (Measure.pi fun _ : Fin (m ^ L) ↦ logCuspHeavyMeasure)
        {x | ¬ ∀ i : Fin (m ^ L), 0 ≤ x i ∧ x i ≤ M}
      ≤ ∑ i : Fin (m ^ L), (Measure.pi fun _ : Fin (m ^ L) ↦ logCuspHeavyMeasure)
          ((fun x : Fin (m ^ L) → ℝ ↦ x i) ⁻¹' (Set.Iio 0 ∪ Set.Ioi M)) :=
        (measure_mono hset).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _i : Fin (m ^ L), ENNReal.ofReal ((1 / 2) * M ^ (-(1 / 2 : ℝ))) :=
        Finset.sum_le_sum fun i _ ↦ hsingle i
    _ = ENNReal.ofReal ((1 / 2) * (k : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _), hpow_eq, Nat.cast_mul]
        congr 1; dsimp [M]
        rw [Real.mul_rpow hk_pos.le (by positivity), ← Real.rpow_natCast (N : ℝ) 3,
          ← Real.rpow_mul hN_pos.le]
        have hk_split : (k : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) = (k : ℝ) ^ (1 / 2 : ℝ) := by
          calc (k : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ))
              = (k : ℝ) ^ (1 : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
            _ = (k : ℝ) ^ ((1 : ℝ) + -(1 / 2 : ℝ)) := (Real.rpow_add hk_pos _ _).symm
            _ = (k : ℝ) ^ (1 / 2 : ℝ) := by norm_num
        have hN_split : (N : ℝ) * (N : ℝ) ^ ((3 : ℕ) * -(1 / 2 : ℝ)) =
            (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
          calc (N : ℝ) * (N : ℝ) ^ ((3 : ℕ) * -(1 / 2 : ℝ))
              = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ ((3 : ℕ) * -(1 / 2 : ℝ)) := by rw [Real.rpow_one]
            _ = (N : ℝ) ^ ((1 : ℝ) + (3 : ℕ) * -(1 / 2 : ℝ)) := (Real.rpow_add hN_pos _ _).symm
            _ = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by norm_num
        calc (k : ℝ) * (N : ℝ) * (1 / 2 * ((k : ℝ) ^ (-(1 / 2 : ℝ)) *
              (N : ℝ) ^ ((3 : ℕ) * -(1 / 2 : ℝ))))
            = (1 / 2) * ((k : ℝ) * (k : ℝ) ^ (-(1 / 2 : ℝ))) *
                ((N : ℝ) * (N : ℝ) ^ ((3 : ℕ) * -(1 / 2 : ℝ))) := by ring
          _ = (1 / 2) * (k : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
              rw [hk_split, hN_split]

private lemma stdPosStableMeasure_half_Iic_le {t : ℝ} (ht : 0 < t) :
    stdPosStableMeasure (1 / 2) (Set.Iic t) ≤ ENNReal.ofReal (Real.exp (-1 / (4 * t))) := by
  let ν := stdPosStableMeasure (1 / 2)
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_stdPosStableMeasure
    (by norm_num) (by norm_num)
  let lam : ℝ := (2 * t)⁻¹ ^ 2
  have hlam_pos : 0 < lam := by positivity
  have hae_nn : ∀ᵐ y ∂ν, 0 ≤ y :=
    (ae_pos_stdPosStableMeasure (by norm_num) (by norm_num)).mono fun _ hy ↦ hy.le
  have hint : Integrable (fun y : ℝ ↦ Real.exp (-(lam * y))) ν := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) (hae_nn.mono fun y hy ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith)
  have hmarkov : ν.real (Set.Iic t) * Real.exp (-(lam * t)) ≤
      ∫ y, Real.exp (-(lam * y)) ∂ν := calc
    ν.real (Set.Iic t) * Real.exp (-(lam * t))
        = ∫ _y in Set.Iic t, Real.exp (-(lam * t)) ∂ν := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ y in Set.Iic t, Real.exp (-(lam * y)) ∂ν :=
          setIntegral_mono_on (integrableOn_const (measure_ne_top _ _)) hint.integrableOn
            measurableSet_Iic fun y hy ↦ Real.exp_le_exp.mpr (by nlinarith [hy.out])
      _ ≤ ∫ y, Real.exp (-(lam * y)) ∂ν :=
          setIntegral_le_integral hint (Filter.Eventually.of_forall fun y ↦ (Real.exp_pos _).le)
  rw [laplace_stdPosStableMeasure (by norm_num) (by norm_num) hlam_pos.le] at hmarkov
  have hreal : ν.real (Set.Iic t) ≤ Real.exp (-1 / (4 * t)) := by
    have hmul := mul_le_mul_of_nonneg_right hmarkov (Real.exp_pos (lam * t)).le
    rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one,
      ← Real.exp_add] at hmul
    have hexp_eq : -(lam ^ (1 / 2 : ℝ)) + lam * t = -1 / (4 * t) := by
      dsimp [lam]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num; field_simp [ht.ne']; ring
    rwa [hexp_eq] at hmul
  rw [← ENNReal.ofReal_toReal (measure_ne_top ν _)]
  exact ENNReal.ofReal_le_ofReal hreal

private lemma event3_compl_prob_le {N : ℕ} (hN : 2 ≤ N) :
    (Measure.pi fun _ : Fin N ↦ stdPosStableMeasure (1 / 2))
        {y | ¬ ∀ I : Fin N, 1 / (8 * Real.log N) ≤ y I} ≤
      ENNReal.ofReal ((N : ℝ)⁻¹) := by
  let _ : IsProbabilityMeasure (stdPosStableMeasure (1 / 2)) :=
    isProbabilityMeasure_stdPosStableMeasure (by norm_num) (by norm_num)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let t : ℝ := 1 / (8 * Real.log N)
  have ht_pos : 0 < t := by positivity
  have hset : {y : Fin N → ℝ | ¬ ∀ I : Fin N, t ≤ y I} ⊆
      ⋃ I : Fin N, (fun y : Fin N → ℝ ↦ y I) ⁻¹' Set.Iic t := by
    intro y hy
    simp only [Set.mem_ofPred_eq, not_forall, not_le] at hy
    rcases hy with ⟨I, hI⟩
    exact Set.mem_iUnion.mpr ⟨I, hI.le⟩
  have hexp_t : Real.exp (-1 / (4 * t)) = (N : ℝ) ^ (-2 : ℝ) := by
    have h1 : -1 / (4 * t) = -2 * Real.log N := by
      dsimp [t]; field_simp [hlogN_pos.ne']; ring
    rw [h1, Real.rpow_def_of_pos hN_pos, mul_comm]
  calc (Measure.pi fun _ : Fin N ↦ stdPosStableMeasure (1 / 2))
        {y | ¬ ∀ I : Fin N, t ≤ y I}
      ≤ ∑ I : Fin N, (Measure.pi fun _ : Fin N ↦ stdPosStableMeasure (1 / 2))
          ((fun y : Fin N → ℝ ↦ y I) ⁻¹' Set.Iic t) :=
        (measure_mono hset).trans (measure_iUnion_fintype_le _ _)
    _ ≤ ∑ _I : Fin N, ENNReal.ofReal ((N : ℝ) ^ (-2 : ℝ)) := by
        refine Finset.sum_le_sum fun I _ ↦ ?_
        rw [(measurePreserving_eval (fun _ : Fin N ↦ stdPosStableMeasure (1 / 2))
          I).measure_preimage measurableSet_Iic.nullMeasurableSet, ← hexp_t]
        exact stdPosStableMeasure_half_Iic_le ht_pos
    _ = ENNReal.ofReal ((N : ℝ)⁻¹) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        calc (N : ℝ) * (N : ℝ) ^ (-2 : ℝ)
            = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-2 : ℝ) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ ((1 : ℝ) + (-2 : ℝ)) := (Real.rpow_add hN_pos _ _).symm
          _ = (N : ℝ) ^ (-1 : ℝ) := by norm_num
          _ = (N : ℝ)⁻¹ := Real.rpow_neg_one (N : ℝ)

private lemma stdPosStableMeasure_half_real_Ici_one_pos :
    0 < (stdPosStableMeasure (1 / 2)).real (Set.Ici 1) := by
  let _ : IsProbabilityMeasure (stdPosStableMeasure (1 / 2)) :=
    isProbabilityMeasure_stdPosStableMeasure (by norm_num) (by norm_num)
  have htail := hasPowerLawTail_stdPosStableMeasure
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  rw [hasPowerLawTail_def] at htail
  have hlim_pos : 0 < (Real.Gamma (1 - 1 / 2))⁻¹ / 2 :=
    half_pos (inv_pos.mpr (Real.Gamma_pos_of_pos (by norm_num)))
  have hlt_lim : (Real.Gamma (1 - 1 / 2))⁻¹ / 2 < (Real.Gamma (1 - 1 / 2))⁻¹ :=
    half_lt_self (inv_pos.mpr (Real.Gamma_pos_of_pos (by norm_num)))
  rcases Filter.eventually_atTop.mp (htail.eventually (eventually_gt_nhds hlt_lim)) with ⟨x₀, hx₀⟩
  let x₁ : ℝ := max x₀ 1
  have hx₁_pos : 0 < x₁ := lt_of_lt_of_le one_pos (le_max_right x₀ 1)
  have hpos_Ioi : 0 < (stdPosStableMeasure (1 / 2)).real (Set.Ioi x₁) :=
    pos_of_mul_pos_right (hlim_pos.trans (hx₀ x₁ (le_max_left x₀ 1)))
      (Real.rpow_nonneg hx₁_pos.le _)
  exact hpos_Ioi.trans_le
    (measureReal_mono (fun y hy ↦ (le_max_right x₀ 1).trans hy.out.le))

private lemma event4_prob_eq {N : ℕ} (hN : 0 < N) :
    (Measure.pi fun _ : Fin N ↦ stdPosStableMeasure (1 / 2))
        {y | (N : ℝ) ^ 2 ≤ ∑ J : Fin N, y J} =
      ENNReal.ofReal ((stdPosStableMeasure (1 / 2)).real (Set.Ici 1)) := by
  let _ : IsProbabilityMeasure (stdPosStableMeasure (1 / 2)) :=
    isProbabilityMeasure_stdPosStableMeasure (by norm_num) (by norm_num)
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hrescale := stdPosStableMeasure_map_sum_rescale
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hN
  have hpre : (fun y : Fin N → ℝ ↦ (N : ℝ) ^ (-(1 / (1 / 2 : ℝ))) * ∑ J, y J) ⁻¹' Set.Ici 1 =
      {y : Fin N → ℝ | (N : ℝ) ^ 2 ≤ ∑ J : Fin N, y J} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_Ici, Set.mem_ofPred_eq,
      show -(1 / (1 / 2 : ℝ)) = (-2 : ℝ) by norm_num]
    constructor
    · intro h
      have hm := mul_le_mul_of_nonneg_left h (sq_nonneg (N : ℝ))
      have h1 : (N : ℝ) ^ 2 * ((N : ℝ) ^ (-2 : ℝ) * ∑ J, y J) = ∑ J, y J := by
        rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hN_pos]; norm_num
      linarith
    · intro h
      have hm := mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hN_pos.le (-2 : ℝ))
      have h1 : (N : ℝ) ^ (-2 : ℝ) * (N : ℝ) ^ 2 = 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hN_pos]; norm_num
      linarith
  rw [← hpre, ← Measure.map_apply (by fun_prop) measurableSet_Ici, hrescale,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

/-- **Uniform-in-coupling large-`L` divergence**: for every `m ≥ 2`, `ℓ : ℕ`, `δ > 0`, `η ≥ 0`,
and `M : ℝ`, there exists `L₀ ≥ ℓ` (depending only on `m, ℓ, δ, M` and independent of the
coupling) such that for all `L ≥ L₀` and every probability space `(Ω, P)` supporting
`X ~ Measure.pi (fun _ : Fin (m ^ L) ↦ logCuspHeavyMeasure)` and
`Y ~ Measure.pi (fun _ : Fin (m ^ (L - ℓ)) ↦ stdPosStableMeasure (1 / 2))`,
`ENNReal.ofReal M ≤ ∫⁻ ω, specificEdgeKLENNReal ... ∂P`. -/
theorem eventually_le_lintegral_specificEdgeKLENNReal_logCusp (m ℓ : ℕ) (hm : 2 ≤ m)
    {δ η : ℝ} (hδ : 0 < δ) (_hη : 0 ≤ η) (M : ℝ) :
    ∃ L₀ : ℕ, ℓ ≤ L₀ ∧ ∀ (L : ℕ) (hℓ : ℓ ≤ L), L₀ ≤ L →
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → Fin (m ^ L) → ℝ) (Y : Ω → Fin (m ^ (L - ℓ)) → ℝ),
      AEMeasurable X P → AEMeasurable Y P →
      P.map X = (Measure.pi fun _ : Fin (m ^ L) ↦ logCuspHeavyMeasure) →
      P.map Y = (Measure.pi fun _ : Fin (m ^ (L - ℓ)) ↦ stdPosStableMeasure (1 / 2)) →
      ENNReal.ofReal M ≤
        ∫⁻ ω, specificEdgeKLENNReal (Fin (m ^ (L - ℓ)))
          (renormConnProb (blockAgg m L ℓ hℓ hm)
            (invEdgeIntensity (((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / (1 / 2 : ℝ)))))
            (invEdgeIntensity_symm (((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / (1 / 2 : ℝ)))))
            (invLoopIntensity (((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / (1 / 2 : ℝ))))) (X ω))
          (connProbOfIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
            (invLoopIntensity η) (Y ω)) ∂P := by
  let k := m ^ ℓ
  let c₀ : ℝ := (stdPosStableMeasure (1 / 2)).real (Set.Ici 1)
  have hc₀_pos : 0 < c₀ := stdPosStableMeasure_half_real_Ici_one_pos
  have hlog_div : ∀ r : ℕ, Tendsto (fun x : ℝ ↦ Real.log x ^ r / x) atTop (𝓝 0) := fun r ↦ by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 r one_ne_zero
  have hN_atTop : Tendsto (fun d : ℕ ↦ ((m ^ d : ℕ) : ℝ)) atTop atTop := by
    have hmR : (1 : ℝ) < m := by exact_mod_cast (show 1 < m by omega)
    simpa using tendsto_pow_atTop_atTop_of_one_lt hmR
  have he1_tend : Tendsto (fun d : ℕ ↦ (6 : ℝ) ^ (2 * k) *
      (Real.log (m ^ d : ℕ) ^ (2 * k) / (m ^ d : ℕ))) atTop (𝓝 0) := by
    simpa using ((hlog_div (2 * k)).comp hN_atTop).const_mul ((6 : ℝ) ^ (2 * k))
  have he2_tend : Tendsto (fun d : ℕ ↦ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) *
      ((m ^ d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      hN_atTop).const_mul ((1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ))
  have he3_tend : Tendsto (fun d : ℕ ↦ (((m ^ d : ℕ) : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hN_atTop
  have hsum_err : Tendsto (fun d : ℕ ↦
      (6 : ℝ) ^ (2 * k) * (Real.log (m ^ d : ℕ) ^ (2 * k) / (m ^ d : ℕ)) +
      (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) * ((m ^ d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) +
      (((m ^ d : ℕ) : ℝ))⁻¹) atTop (𝓝 0) := by
    simpa using (he1_tend.add he2_tend).add he3_tend
  have hdiv_top : ∀ r : ℕ,
      Tendsto (fun d : ℕ ↦ ((m ^ d : ℕ) : ℝ) / Real.log (m ^ d : ℕ) ^ r) atTop atTop := by
    intro r
    have hpos : ∀ᶠ x : ℝ in atTop, 0 < Real.log x ^ r / x := by
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      have hlog : 0 < Real.log x := Real.log_pos hx; positivity
    have hinv : Tendsto (fun x : ℝ ↦ (Real.log x ^ r / x)⁻¹) atTop atTop :=
      Filter.Tendsto.inv_tendsto_nhdsGT_zero
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hlog_div r) hpos)
    refine (hinv.comp hN_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d _hd
    simp [Function.comp_apply, inv_div]
  have hcard_top : Tendsto (fun d : ℕ ↦
      ((m ^ d : ℕ) : ℝ) * (1 / (6 * Real.log (m ^ d : ℕ))) ^ k / 2) atTop atTop := by
    have hc_pos : (0 : ℝ) < (2 * (6 : ℝ) ^ k)⁻¹ := by positivity
    refine ((hdiv_top k).const_mul_atTop hc_pos).congr' ?_
    filter_upwards [eventually_ge_atTop 1] with d hd
    have hlog_ne : Real.log (m ^ d : ℕ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (Nat.one_lt_pow (by omega : d ≠ 0) (by omega : 1 < m)))).ne'
    rw [one_div_pow, mul_pow]; field_simp [hlog_ne]
  have hB_top : Tendsto (fun d : ℕ ↦
      (c₀ / 2) * ((δ * Real.exp (-1) / (32 * (6 : ℝ) ^ k)) *
        (((m ^ d : ℕ) : ℝ) / Real.log (m ^ d : ℕ) ^ (k + 1)) - 2)) atTop atTop := by
    have hc1 : (0 : ℝ) < δ * Real.exp (-1) / (32 * (6 : ℝ) ^ k) := by positivity
    exact (((hdiv_top (k + 1)).const_mul_atTop hc1).atTop_add tendsto_const_nhds).const_mul_atTop
      (half_pos hc₀_pos)
  have hev : ∀ᶠ d : ℕ in atTop,
      1 ≤ d ∧
      ((6 : ℝ) ^ (2 * k) * (Real.log (m ^ d : ℕ) ^ (2 * k) / (m ^ d : ℕ)) +
        (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) * ((m ^ d : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) +
        (((m ^ d : ℕ) : ℝ))⁻¹ < c₀ / 2) ∧
      2 ≤ ((m ^ d : ℕ) : ℝ) * (1 / (6 * Real.log (m ^ d : ℕ))) ^ k / 2 ∧
      max M 1 ≤ (c₀ / 2) * ((δ * Real.exp (-1) / (32 * (6 : ℝ) ^ k)) *
        (((m ^ d : ℕ) : ℝ) / Real.log (m ^ d : ℕ) ^ (k + 1)) - 2) :=
    (eventually_ge_atTop 1).and <|
      (hsum_err.eventually (eventually_lt_nhds (half_pos hc₀_pos))).and <|
        (hcard_top.eventually (eventually_ge_atTop 2)).and
          (hB_top.eventually (eventually_ge_atTop (max M 1)))
  rcases Filter.eventually_atTop.mp hev with ⟨d₀, hd₀⟩
  refine ⟨ℓ + d₀, Nat.le_add_right ℓ d₀, ?_⟩
  intro L hℓ hL₀ Ω _ P _ X Y hX hY hX_law hY_law
  let d := L - ℓ
  have hd_ge : d₀ ≤ d := Nat.le_sub_of_add_le' hL₀
  rcases hd₀ d hd_ge with ⟨hd1, herr, htwo, hBM⟩
  let N := m ^ d
  have hN2 : 2 ≤ N := calc
    2 ≤ m ^ 1 := by simp [hm]
    _ ≤ m ^ d := Nat.pow_le_pow_right (by omega) hd1
  let xhat : (Fin (m ^ L) → ℝ) → Fin N → ℝ :=
    fun x I ↦ ((k : ℕ) : ℝ) ^ (-2 : ℝ) * blockWeightSum (blockAgg m L ℓ hℓ hm) x I
  let S₁ : Set (Fin (m ^ L) → ℝ) :=
    {x | (N : ℝ) * (1 / (6 * Real.log N)) ^ k / 2 ≤
      ((Finset.univ.filter (fun I : Fin N ↦ xhat x I ≤ (N : ℝ) ^ (-3 : ℝ))).card : ℝ)}
  let S₂ : Set (Fin (m ^ L) → ℝ) :=
    {x | ∀ i : Fin (m ^ L), 0 ≤ x i ∧ x i ≤ (k : ℝ) * (N : ℝ) ^ 3}
  let T₃ : Set (Fin N → ℝ) := {y | ∀ I : Fin N, 1 / (8 * Real.log N) ≤ y I}
  let T₄ : Set (Fin N → ℝ) := {y | (N : ℝ) ^ 2 ≤ ∑ J : Fin N, y J}
  have hS₁_meas : MeasurableSet S₁ := by
    have hcard_fun : (fun x : Fin (m ^ L) → ℝ ↦
        ((Finset.univ.filter (fun I : Fin N ↦ xhat x I ≤ (N : ℝ) ^ (-3 : ℝ))).card : ℝ)) =
        fun x ↦ ∑ I : Fin N, Set.indicator (Set.Iic ((N : ℝ) ^ (-3 : ℝ))) (1 : ℝ → ℝ)
          (xhat x I) := by
      ext x; simp [Set.indicator_apply, Finset.sum_boole]
    refine measurableSet_le measurable_const ?_
    rw [hcard_fun]
    refine Finset.measurable_sum _ fun I _ ↦
      (measurable_one.indicator measurableSet_Iic).comp (measurable_const.mul ?_)
    simp_rw [blockWeightSum_def]
    exact Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  have hS₂_meas : MeasurableSet S₂ := by
    rw [show S₂ = ⋂ i : Fin (m ^ L),
        {x : Fin (m ^ L) → ℝ | 0 ≤ x i} ∩ {x : Fin (m ^ L) → ℝ | x i ≤ (k : ℝ) * (N : ℝ) ^ 3} by
      ext x; simp [S₂]]
    exact MeasurableSet.iInter fun i ↦
      (measurableSet_le measurable_const (measurable_pi_apply i)).inter
        (measurableSet_le (measurable_pi_apply i) measurable_const)
  have hT₃_meas : MeasurableSet T₃ := by
    rw [show T₃ = ⋂ I : Fin N, {y : Fin N → ℝ | 1 / (8 * Real.log N) ≤ y I} by ext y; simp [T₃]]
    exact MeasurableSet.iInter fun I ↦ measurableSet_le measurable_const (measurable_pi_apply I)
  have hT₄_meas : MeasurableSet T₄ :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun J _ ↦ measurable_pi_apply J)
  let E : Set Ω := (X ⁻¹' S₁ ∩ X ⁻¹' S₂) ∩ (Y ⁻¹' T₃ ∩ Y ⁻¹' T₄)
  have hE_null : NullMeasurableSet E P :=
    ((hX.nullMeasurable hS₁_meas).inter (hX.nullMeasurable hS₂_meas)).inter
      ((hY.nullMeasurable hT₃_meas).inter (hY.nullMeasurable hT₄_meas))
  have hPE₁ : P (X ⁻¹' S₁ᶜ) ≤ ENNReal.ofReal
      ((6 : ℝ) ^ (2 * k) * (Real.log N ^ (2 * k) / N)) := by
    rw [← Measure.map_apply_of_aemeasurable hX hS₁_meas.compl, hX_law]
    simpa only [S₁, Set.compl_ofPred, not_le] using event1_compl_prob_le m L ℓ hℓ hm hN2
  have hPE₂ : P (X ⁻¹' S₂ᶜ) ≤
      ENNReal.ofReal ((1 / 2) * (k : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ))) := by
    rw [← Measure.map_apply_of_aemeasurable hX hS₂_meas.compl, hX_law]
    exact event2_compl_prob_le m L ℓ hℓ hm (Nat.le_trans (by decide : 1 ≤ 2) hN2)
  have hPE₃ : P (Y ⁻¹' T₃ᶜ) ≤ ENNReal.ofReal ((N : ℝ)⁻¹) := by
    rw [← Measure.map_apply_of_aemeasurable hY hT₃_meas.compl, hY_law]
    exact event3_compl_prob_le hN2
  have hPE₄ : P (Y ⁻¹' T₄) = ENNReal.ofReal c₀ := by
    rw [← Measure.map_apply_of_aemeasurable hY hT₄_meas, hY_law]
    exact event4_prob_eq (Nat.lt_of_lt_of_le Nat.zero_lt_two hN2)
  have hPE_ge : ENNReal.ofReal (c₀ / 2) ≤ P E := by
    have hcov : Y ⁻¹' T₄ ⊆ E ∪ (X ⁻¹' S₁ᶜ ∪ (X ⁻¹' S₂ᶜ ∪ Y ⁻¹' T₃ᶜ)) := fun ω hω4 ↦ by
      by_cases h1 : ω ∈ X ⁻¹' S₁
      · by_cases h2 : ω ∈ X ⁻¹' S₂
        · by_cases h3 : ω ∈ Y ⁻¹' T₃
          · exact Or.inl ⟨⟨h1, h2⟩, ⟨h3, hω4⟩⟩
          · exact Or.inr (Or.inr (Or.inr h3))
        · exact Or.inr (Or.inr (Or.inl h2))
      · exact Or.inr (Or.inl h1)
    have herr_le : P (X ⁻¹' S₁ᶜ) + (P (X ⁻¹' S₂ᶜ) + P (Y ⁻¹' T₃ᶜ)) ≤
        ENNReal.ofReal (c₀ / 2) := by
      have h1_nn : 0 ≤ (6 : ℝ) ^ (2 * k) * (Real.log N ^ (2 * k) / N) := by
        have hlog : 0 ≤ Real.log N := (Real.log_pos (by exact_mod_cast (show 1 < N by omega))).le
        positivity
      have h2_nn : 0 ≤ (1 / 2 : ℝ) * (k : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
        positivity
      have h3_nn : 0 ≤ ((N : ℝ))⁻¹ := by positivity
      calc P (X ⁻¹' S₁ᶜ) + (P (X ⁻¹' S₂ᶜ) + P (Y ⁻¹' T₃ᶜ))
          ≤ ENNReal.ofReal ((6 : ℝ) ^ (2 * k) * (Real.log N ^ (2 * k) / N)) +
              (ENNReal.ofReal ((1 / 2) * (k : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ))) +
                ENNReal.ofReal ((N : ℝ)⁻¹)) :=
            add_le_add hPE₁ (add_le_add hPE₂ hPE₃)
        _ = ENNReal.ofReal ((6 : ℝ) ^ (2 * k) * (Real.log N ^ (2 * k) / N) +
              (1 / 2) * (k : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) + (N : ℝ)⁻¹) := by
            rw [← ENNReal.ofReal_add h2_nn h3_nn, ← ENNReal.ofReal_add h1_nn (by positivity),
              add_assoc]
        _ ≤ ENNReal.ofReal (c₀ / 2) := ENNReal.ofReal_le_ofReal herr.le
    have hunion_le : ENNReal.ofReal c₀ ≤ P E + ENNReal.ofReal (c₀ / 2) := by
      rw [← hPE₄]
      calc P (Y ⁻¹' T₄)
          ≤ P (E ∪ (X ⁻¹' S₁ᶜ ∪ (X ⁻¹' S₂ᶜ ∪ Y ⁻¹' T₃ᶜ))) := measure_mono hcov
        _ ≤ P E + P (X ⁻¹' S₁ᶜ ∪ (X ⁻¹' S₂ᶜ ∪ Y ⁻¹' T₃ᶜ)) := measure_union_le _ _
        _ ≤ P E + (P (X ⁻¹' S₁ᶜ) + P (X ⁻¹' S₂ᶜ ∪ Y ⁻¹' T₃ᶜ)) :=
            add_le_add le_rfl (measure_union_le _ _)
        _ ≤ P E + (P (X ⁻¹' S₁ᶜ) + (P (X ⁻¹' S₂ᶜ) + P (Y ⁻¹' T₃ᶜ))) :=
            add_le_add le_rfl (add_le_add le_rfl (measure_union_le _ _))
        _ ≤ P E + ENNReal.ofReal (c₀ / 2) := add_le_add le_rfl herr_le
    have hsplit : ENNReal.ofReal c₀ = ENNReal.ofReal (c₀ / 2) + ENNReal.ofReal (c₀ / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity), add_halves]
    rw [hsplit] at hunion_le
    exact (ENNReal.add_le_add_iff_right (ENNReal.ofReal_ne_top (r := c₀ / 2))).mp hunion_le
  let B : ℝ := (δ * Real.exp (-1) / (32 * (6 : ℝ) ^ k)) * ((N : ℝ) / Real.log N ^ (k + 1)) - 2
  have hB_pos : 0 < B := pos_of_mul_pos_right ((lt_of_lt_of_le one_pos (le_max_right M 1)).trans_le
    hBM) (half_pos hc₀_pos).le
  have hpt : ∀ ω ∈ E, ENNReal.ofReal B ≤
      specificEdgeKLENNReal (Fin N)
        (renormConnProb (blockAgg m L ℓ hℓ hm)
          (invEdgeIntensity (((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / (1 / 2 : ℝ)))))
          (invEdgeIntensity_symm _)
          (invLoopIntensity (((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / (1 / 2 : ℝ))))) (X ω))
        (connProbOfIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
          (invLoopIntensity η) (Y ω)) := by
    rintro ω ⟨⟨hω1, hω2⟩, ⟨hω3, hω4⟩⟩
    rw [renormConnProb_logCusp_eq m L ℓ hℓ hm (X ω)]
    refine pointwise_specificEdgeKLENNReal_ge hN2 hδ hω1 htwo (fun I ↦ ?_) (fun J ↦ ?_) hω3 hω4
    · exact mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) _)
        (blockWeightSum_nonneg _ (fun i ↦ (hω2 i).1) I)
    · have hsum_ub : blockWeightSum (blockAgg m L ℓ hℓ hm) (X ω) J ≤
          (k : ℝ) ^ 2 * (N : ℝ) ^ 3 := by
        rw [blockWeightSum_def]
        calc ∑ i ∈ Finset.univ.filter (fun v ↦ blockAgg m L ℓ hℓ hm v = J), X ω i
            ≤ ∑ _i ∈ Finset.univ.filter (fun v ↦ blockAgg m L ℓ hℓ hm v = J),
                (k : ℝ) * (N : ℝ) ^ 3 :=
              Finset.sum_le_sum fun i _ ↦ (hω2 i).2
          _ = (k : ℝ) ^ 2 * (N : ℝ) ^ 3 := by
              rw [Finset.sum_const, card_blockAgg_fiber, nsmul_eq_mul]; dsimp [k]; ring
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (pow_pos (by omega) ℓ)
      calc xhat (X ω) J ≤ (k : ℝ) ^ (-2 : ℝ) * ((k : ℝ) ^ 2 * (N : ℝ) ^ 3) :=
            mul_le_mul_of_nonneg_left hsum_ub (Real.rpow_nonneg hk_pos.le _)
        _ = (N : ℝ) ^ 3 := by
            rw [← mul_assoc, ← Real.rpow_natCast, ← Real.rpow_add hk_pos]; norm_num
  calc ENNReal.ofReal M
      ≤ ENNReal.ofReal (max M 1) := ENNReal.ofReal_le_ofReal (le_max_left M 1)
    _ ≤ ENNReal.ofReal ((c₀ / 2) * B) := ENNReal.ofReal_le_ofReal hBM
    _ = ENNReal.ofReal B * ENNReal.ofReal (c₀ / 2) := by
        rw [mul_comm, ENNReal.ofReal_mul hB_pos.le]
    _ ≤ ENNReal.ofReal B * P E := mul_le_mul_of_nonneg_left hPE_ge zero_le
    _ = ∫⁻ _ω in E, ENNReal.ofReal B ∂P := (setLIntegral_const E (ENNReal.ofReal B)).symm
    _ = ∫⁻ ω, Set.indicator E (fun _ ↦ ENNReal.ofReal B) ω ∂P :=
        (lintegral_indicator₀ hE_null _).symm
    _ ≤ ∫⁻ ω, specificEdgeKLENNReal (Fin N)
          (renormConnProb (blockAgg m L ℓ hℓ hm)
            (invEdgeIntensity (((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / (1 / 2 : ℝ)))))
            (invEdgeIntensity_symm _)
            (invLoopIntensity (((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / (1 / 2 : ℝ))))) (X ω))
          (connProbOfIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
            (invLoopIntensity η) (Y ω)) ∂P :=
        lintegral_mono fun ω ↦ by
          by_cases hω : ω ∈ E
          · exact (Set.indicator_of_mem hω _).trans_le (hpt ω hω)
          · exact (Set.indicator_of_notMem hω _).trans_le zero_le

/-- **Supremum divergence of edge specific relative entropy**: for every `m ≥ 2`, `ℓ : ℕ`,
`δ > 0`, `η ≥ 0`, and every family of probability-space couplings `(Ω L, P L, X L, Y L)` over
`L ≥ ℓ`, the supremum over `L ≥ ℓ` of expected `specificEdgeKLENNReal` equals `⊤`. -/
theorem iSup_lintegral_specificEdgeKLENNReal_logCusp_eq_top (m ℓ : ℕ) (hm : 2 ≤ m)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (Ω : ∀ L : ℕ, ℓ ≤ L → Type*) [∀ L hℓ, MeasurableSpace (Ω L hℓ)]
    (P : ∀ L hℓ, Measure (Ω L hℓ)) [∀ L hℓ, IsProbabilityMeasure (P L hℓ)]
    (X : ∀ L (hℓ : ℓ ≤ L), Ω L hℓ → Fin (m ^ L) → ℝ)
    (Y : ∀ L (hℓ : ℓ ≤ L), Ω L hℓ → Fin (m ^ (L - ℓ)) → ℝ)
    (hX : ∀ L hℓ, AEMeasurable (X L hℓ) (P L hℓ))
    (hY : ∀ L hℓ, AEMeasurable (Y L hℓ) (P L hℓ))
    (hX_law : ∀ L hℓ, (P L hℓ).map (X L hℓ) =
      Measure.pi fun _ : Fin (m ^ L) ↦ logCuspHeavyMeasure)
    (hY_law : ∀ L hℓ, (P L hℓ).map (Y L hℓ) =
      Measure.pi fun _ : Fin (m ^ (L - ℓ)) ↦ stdPosStableMeasure (1 / 2)) :
    (⨆ (L : ℕ) (hℓ : ℓ ≤ L),
      ∫⁻ ω, specificEdgeKLENNReal (Fin (m ^ (L - ℓ)))
        (renormConnProb (blockAgg m L ℓ hℓ hm)
          (invEdgeIntensity (((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / (1 / 2 : ℝ)))))
          (invEdgeIntensity_symm (((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / (1 / 2 : ℝ)))))
          (invLoopIntensity (((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / (1 / 2 : ℝ))))) (X L hℓ ω))
        (connProbOfIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
          (invLoopIntensity η) (Y L hℓ ω)) ∂(P L hℓ)) = ⊤ := by
  rw [eq_top_iff]
  refine ENNReal.le_of_forall_pos_nnreal_lt fun r _hr _hrt ↦ ?_
  obtain ⟨L₀, hℓ₀, hbd⟩ := eventually_le_lintegral_specificEdgeKLENNReal_logCusp m ℓ hm hδ hη
    ((r : ℝ) + 1)
  have hlt : (r : ℝ≥0∞) < ENNReal.ofReal ((r : ℝ) + 1) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (lt_add_one _)
  exact (hlt.trans_le <| (hbd L₀ hℓ₀ le_rfl (Ω L₀ hℓ₀) (P L₀ hℓ₀) (X L₀ hℓ₀) (Y L₀ hℓ₀)
    (hX L₀ hℓ₀) (hY L₀ hℓ₀) (hX_law L₀ hℓ₀) (hY_law L₀ hℓ₀)).trans
    (le_iSup₂ (f := fun (L : ℕ) (hℓ : ℓ ≤ L) ↦
      ∫⁻ ω, specificEdgeKLENNReal (Fin (m ^ (L - ℓ)))
        (renormConnProb (blockAgg m L ℓ hℓ hm)
          (invEdgeIntensity (((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / (1 / 2 : ℝ)))))
          (invEdgeIntensity_symm _)
          (invLoopIntensity (((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / (1 / 2 : ℝ))))) (X L hℓ ω))
        (connProbOfIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
          (invLoopIntensity η) (Y L hℓ ω)) ∂(P L hℓ)) L₀ hℓ₀)).le

/-- **Supremum divergence of total specific relative entropy (`Δ`)**: for every `m ≥ 2`, `ℓ : ℕ`,
`δ > 0`, `η ≥ 0`, and every family of probability-space couplings `(Ω L, P L, X L, Y L)` over
`L ≥ ℓ`, `⨆ (L : ℕ) (hℓ : ℓ ≤ L), ∫⁻ ω, totalSpecificKLENNReal ... ∂(P L hℓ) = ⊤`. -/
theorem iSup_lintegral_totalSpecificKLENNReal_logCusp_eq_top (m ℓ : ℕ) (hm : 2 ≤ m)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 ≤ η)
    (Ω : ∀ L : ℕ, ℓ ≤ L → Type*) [∀ L hℓ, MeasurableSpace (Ω L hℓ)]
    (P : ∀ L hℓ, Measure (Ω L hℓ)) [∀ L hℓ, IsProbabilityMeasure (P L hℓ)]
    (X : ∀ L (hℓ : ℓ ≤ L), Ω L hℓ → Fin (m ^ L) → ℝ)
    (Y : ∀ L (hℓ : ℓ ≤ L), Ω L hℓ → Fin (m ^ (L - ℓ)) → ℝ)
    (hX : ∀ L hℓ, AEMeasurable (X L hℓ) (P L hℓ))
    (hY : ∀ L hℓ, AEMeasurable (Y L hℓ) (P L hℓ))
    (hX_law : ∀ L hℓ, (P L hℓ).map (X L hℓ) =
      Measure.pi fun _ : Fin (m ^ L) ↦ logCuspHeavyMeasure)
    (hY_law : ∀ L hℓ, (P L hℓ).map (Y L hℓ) =
      Measure.pi fun _ : Fin (m ^ (L - ℓ)) ↦ stdPosStableMeasure (1 / 2)) :
    (⨆ (L : ℕ) (hℓ : ℓ ≤ L),
      ∫⁻ ω, totalSpecificKLENNReal (Fin (m ^ (L - ℓ)))
        (renormConnProb (blockAgg m L ℓ hℓ hm)
          (invEdgeIntensity (((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / (1 / 2 : ℝ)))))
          (invEdgeIntensity_symm (((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / (1 / 2 : ℝ)))))
          (invLoopIntensity (((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / (1 / 2 : ℝ))))) (X L hℓ ω))
        (connProbOfIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
          (invLoopIntensity η) (Y L hℓ ω)) ∂(P L hℓ)) = ⊤ := by
  rw [eq_top_iff, ← iSup_lintegral_specificEdgeKLENNReal_logCusp_eq_top m ℓ hm hδ hη Ω P X Y
    hX hY hX_law hY_law]
  refine iSup₂_mono fun L hℓ ↦ lintegral_mono fun ω ↦ ?_
  rw [totalSpecificKLENNReal_def]
  exact le_self_add

private lemma renormConnProb_congr_intensity {V W : Type*} [Fintype V] [DecidableEq W]
    (π : V → W) {g₁ g₂ : ℝ → ℝ → ℝ} (hg : g₁ = g₂)
    (h₁ : ∀ a b, g₁ a b = g₁ b a) (h₂ : ∀ a b, g₂ a b = g₂ b a)
    {l₁ l₂ : ℝ → ℝ} (hl : l₁ = l₂) (x : V → ℝ) :
    renormConnProb π g₁ h₁ l₁ x = renormConnProb π g₂ h₂ l₂ x := by
  subst hg; subst hl; rfl

/-- **Genuine-carrier counterexample to unrepaired Theorem `thm2` (`RIHRG-final-14072026.tex`,
L414–430)**: `logCuspHeavyMeasure` with `(α, β) = (1 / 2, 1)`, `A = 1 / 2`,
`B = C = K^{≠} = K^{=} = 1`, `g^{≠}(x, y) = x * y`, and `g^{=}(x) = x` satisfies **all** standing
and local hypotheses of Theorem `thm2` (`(\blacksquare)`, `α < β`, absolute continuity of `X_1`,
and the exact attractor parameters `γ = α / β`, `δ = B (A Γ(1 - γ)) ^ (2 / γ)`,
`η = C (A Γ(1 - γ)) ^ (1 / γ)`), yet for **every** `m ≥ 2`, **every** `ℓ : ℕ`, and **every**
coupling space `(Ω, P)` of `(X, Y)`:
1. `⨆ (L : ℕ) (hℓ : ℓ ≤ L), ∫⁻ ω, totalSpecificKLENNReal ... ∂P = ⊤`, and
2. the real-valued expectations `∫ ω, totalSpecificKL ... ∂P` cannot simultaneously be integrable
   for all `L ≥ ℓ` and bounded above over `L ≥ ℓ`. -/
theorem thm2_unrepaired_counterexample :
    let μ : Measure ℝ := logCuspHeavyMeasure
    let α : ℝ := 1 / 2
    let β : ℝ := 1
    let A : ℝ := 1 / 2
    let B : ℝ := 1
    let C : ℝ := 1
    let KNeq : ℝ := 1
    let KEq : ℝ := 1
    let gNeq : ℝ → ℝ → ℝ := invEdgeIntensity 1
    let gEq : ℝ → ℝ := invLoopIntensity 1
    let γ : ℝ := α / β
    let δ : ℝ := B * (A * Real.Gamma (1 - γ)) ^ (2 / γ)
    let η : ℝ := C * (A * Real.Gamma (1 - γ)) ^ (1 / γ)
    IsProbabilityMeasure μ ∧
      μ (Set.Iio 0) = 0 ∧
      (μ ≪ volume) ∧
      0 < α ∧ 0 < β ∧ α < β ∧
      0 < A ∧ 0 < B ∧ 0 < C ∧ 0 < KNeq ∧ 0 < KEq ∧
      HasPowerLawTail μ A α ∧
      (∀ x y, gNeq x y = gNeq y x) ∧
      (∀ x y, 0 ≤ x → 0 ≤ y → 0 ≤ gNeq x y) ∧
      (∀ x, 0 ≤ x → 0 ≤ gEq x) ∧
      (∀ x y, 0 ≤ x → 0 ≤ y → |gNeq x y - B * (x * y) ^ β| ≤ KNeq) ∧
      (∀ x, 0 ≤ x → |gEq x - C * x ^ β| ≤ KEq) ∧
      ∀ (m ℓ : ℕ) (hm : 2 ≤ m) (Ω : Type*) [MeasurableSpace Ω]
        (P : Measure Ω) [IsProbabilityMeasure P]
        (X : ∀ L : ℕ, Ω → Fin (m ^ L) → ℝ)
        (Y : ∀ L : ℕ, ℓ ≤ L → Ω → Fin (m ^ (L - ℓ)) → ℝ),
        (∀ L, AEMeasurable (X L) P) →
        (∀ L hℓ, AEMeasurable (Y L hℓ) P) →
        (∀ L, P.map (X L) = Measure.pi fun _ : Fin (m ^ L) ↦ μ) →
        (∀ L hℓ, P.map (Y L hℓ) = Measure.pi fun _ : Fin (m ^ (L - ℓ)) ↦ stdPosStableMeasure γ) →
        (⨆ (L : ℕ) (hℓ : ℓ ≤ L),
          ∫⁻ ω, totalSpecificKLENNReal (Fin (m ^ (L - ℓ)))
            (renormConnProb (blockAgg m L ℓ hℓ hm)
              (fun x y ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / γ)) * gNeq x y)
              (fun x y ↦ by dsimp [gNeq]; rw [invEdgeIntensity_symm])
              (fun x ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / γ)) * gEq x) (X L ω))
            (connProbOfIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
              (invLoopIntensity η) (Y L hℓ ω)) ∂P) = ⊤ ∧
        ¬ ((∀ L (hℓ : ℓ ≤ L), Integrable (fun ω ↦ totalSpecificKL (Fin (m ^ (L - ℓ)))
              (renormConnProb (blockAgg m L ℓ hℓ hm)
                (fun x y ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / γ)) * gNeq x y)
                (fun x y ↦ by dsimp [gNeq]; rw [invEdgeIntensity_symm])
                (fun x ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / γ)) * gEq x) (X L ω))
              (connProbOfIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
                (invLoopIntensity η) (Y L hℓ ω))) P) ∧
          BddAbove (Set.range fun s : {L : ℕ // ℓ ≤ L} ↦
            ∫ ω, totalSpecificKL (Fin (m ^ (s.1 - ℓ)))
              (renormConnProb (blockAgg m s.1 ℓ s.2 hm)
                (fun x y ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / γ)) * gNeq x y)
                (fun x y ↦ by dsimp [gNeq]; rw [invEdgeIntensity_symm])
                (fun x ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / γ)) * gEq x) (X s.1 ω))
              (connProbOfIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
                (invLoopIntensity η) (Y s.1 s.2 ω)) ∂P)) := by
  intro μ α β A B C KNeq KEq gNeq gEq γ δ η
  have hγ : γ = 1 / 2 := by dsimp [γ, α, β]; norm_num
  have hG : 0 < Real.Gamma (1 - γ) := Real.Gamma_pos_of_pos (by rw [hγ]; norm_num)
  have hδ_pos : 0 < δ := by
    dsimp [δ, B, A]; exact mul_pos one_pos (Real.rpow_pos_of_pos (by positivity) _)
  have hη_nn : 0 ≤ η := by
    dsimp [η, C, A]; exact mul_nonneg zero_le_one (Real.rpow_nonneg (by positivity) _)
  refine ⟨inferInstance, logCuspHeavyMeasure_Iio_zero, logCuspHeavyMeasure_ac,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, hasPowerLawTail_logCuspHeavyMeasure, invEdgeIntensity_symm 1,
    fun x y hx hy ↦ invEdgeIntensity_nonneg zero_le_one hx hy,
    fun x hx ↦ invLoopIntensity_nonneg zero_le_one hx,
    fun x y _ _ ↦ by simp [gNeq, B, β, KNeq, invEdgeIntensity_def],
    fun x _ ↦ by simp [gEq, C, β, KEq, invLoopIntensity_def], ?_⟩
  intro m ℓ hm Ω _ P _ X Y hX hY hX_law hY_law
  have hgNeq_eq : (fun x y ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / γ)) * gNeq x y) =
      invEdgeIntensity (((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / (1 / 2 : ℝ)))) := by
    ext x y; simp [gNeq, hγ, invEdgeIntensity_def, mul_assoc]
  have hgEq_eq : (fun x ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / γ)) * gEq x) =
      invLoopIntensity (((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / (1 / 2 : ℝ)))) := by
    ext x; simp [gEq, hγ, invLoopIntensity_def]
  have htop : (⨆ (L : ℕ) (hℓ : ℓ ≤ L),
      ∫⁻ ω, totalSpecificKLENNReal (Fin (m ^ (L - ℓ)))
        (renormConnProb (blockAgg m L ℓ hℓ hm)
          (fun x y ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / γ)) * gNeq x y)
          (fun x y ↦ by dsimp [gNeq]; rw [invEdgeIntensity_symm])
          (fun x ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / γ)) * gEq x) (X L ω))
        (connProbOfIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
          (invLoopIntensity η) (Y L hℓ ω)) ∂P) = ⊤ := by
    have hcongr : ∀ (L : ℕ) (hℓ : ℓ ≤ L) (ω : Ω),
        renormConnProb (blockAgg m L ℓ hℓ hm)
          (fun x y ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / γ)) * gNeq x y)
          (fun x y ↦ by dsimp [gNeq]; rw [invEdgeIntensity_symm])
          (fun x ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / γ)) * gEq x) (X L ω) =
        renormConnProb (blockAgg m L ℓ hℓ hm)
          (invEdgeIntensity (((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / (1 / 2 : ℝ)))))
          (invEdgeIntensity_symm (((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / (1 / 2 : ℝ)))))
          (invLoopIntensity (((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / (1 / 2 : ℝ))))) (X L ω) := fun L hℓ ω ↦
      renormConnProb_congr_intensity (blockAgg m L ℓ hℓ hm) hgNeq_eq _ _ hgEq_eq (X L ω)
    simp_rw [hcongr]
    exact iSup_lintegral_totalSpecificKLENNReal_logCusp_eq_top m ℓ hm hδ_pos hη_nn
      (fun _ _ ↦ Ω) (fun _ _ ↦ P) (fun L _ ↦ X L) Y (fun L _ ↦ hX L) hY
      (fun L _ ↦ hX_law L) (fun L hℓ ↦ by simpa [hγ] using hY_law L hℓ)
  refine ⟨htop, ?_⟩
  rintro ⟨hint_all, ⟨M, hM⟩⟩
  have hle_M : (⨆ (L : ℕ) (hℓ : ℓ ≤ L),
      ∫⁻ ω, totalSpecificKLENNReal (Fin (m ^ (L - ℓ)))
        (renormConnProb (blockAgg m L ℓ hℓ hm)
          (fun x y ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / γ)) * gNeq x y)
          (fun x y ↦ by dsimp [gNeq]; rw [invEdgeIntensity_symm])
          (fun x ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / γ)) * gEq x) (X L ω))
        (connProbOfIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
          (invLoopIntensity η) (Y L hℓ ω)) ∂P) ≤ ENNReal.ofReal M := by
    refine iSup₂_le fun L hℓ ↦ ?_
    let _ : IsProbabilityMeasure (stdPosStableMeasure (1 / 2)) :=
      isProbabilityMeasure_stdPosStableMeasure (by norm_num) (by norm_num)
    have hae_posY : ∀ᵐ y ∂(Measure.pi fun _ : Fin (m ^ (L - ℓ)) ↦ stdPosStableMeasure (1 / 2)),
        ∀ I : Fin (m ^ (L - ℓ)), 0 < y I := by
      rw [ae_all_iff]; intro I
      exact (measurePreserving_eval _ I).quasiMeasurePreserving.ae
        (ae_pos_stdPosStableMeasure (by norm_num) (by norm_num))
    have hY_law' : P.map (Y L hℓ) =
        Measure.pi fun _ : Fin (m ^ (L - ℓ)) ↦ stdPosStableMeasure (1 / 2) := by
      simpa [hγ] using hY_law L hℓ
    have hae_ω : ∀ᵐ ω ∂P, ∀ I : Fin (m ^ (L - ℓ)), 0 < Y L hℓ ω I := by
      rw [← hY_law'] at hae_posY
      exact ae_of_ae_map (hY L hℓ) hae_posY
    have hae_eq : ∀ᵐ ω ∂P,
        totalSpecificKLENNReal (Fin (m ^ (L - ℓ)))
          (renormConnProb (blockAgg m L ℓ hℓ hm)
            (fun x y ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / γ)) * gNeq x y)
            (fun x y ↦ by dsimp [gNeq]; rw [invEdgeIntensity_symm])
            (fun x ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / γ)) * gEq x) (X L ω))
          (connProbOfIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
            (invLoopIntensity η) (Y L hℓ ω)) =
        ENNReal.ofReal (totalSpecificKL (Fin (m ^ (L - ℓ)))
          (renormConnProb (blockAgg m L ℓ hℓ hm)
            (fun x y ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(2 / γ)) * gNeq x y)
            (fun x y ↦ by dsimp [gNeq]; rw [invEdgeIntensity_symm])
            (fun x ↦ ((m ^ ℓ : ℕ) : ℝ) ^ (-(1 / γ)) * gEq x) (X L ω))
          (connProbOfIntensity (invEdgeIntensity δ) (invEdgeIntensity_symm δ)
            (invLoopIntensity η) (Y L hℓ ω))) := by
      filter_upwards [hae_ω] with ω hω
      refine totalSpecificKLENNReal_eq_ofReal _ _ _ (fun e he ↦ ?_) (fun v ↦ ?_)
      · induction e using Sym2.ind with | _ u w =>
        have huw : u ≠ w := by simpa [Sym2.mk_isDiag_iff] using he
        rw [connProbOfIntensity_def, pairIntensity_mk_of_ne _ _ _ _ huw, invEdgeIntensity_def]
        exact coe_expConnProb_mem_Ioo_of_pos (mul_pos (mul_pos hδ_pos (hω u)) (hω w))
      · rw [connProbOfIntensity_def, pairIntensity_diag, invEdgeIntensity_def, invLoopIntensity_def]
        have hv : 0 < Y L hℓ ω v := hω v
        exact coe_expConnProb_mem_Ioo_of_pos (by positivity)
    rw [lintegral_congr_ae hae_eq,
      ← ofReal_integral_eq_lintegral_ofReal (hint_all L hℓ)
        (Filter.Eventually.of_forall fun _ ↦ totalSpecificKL_nonneg _ _ _)]
    exact ENNReal.ofReal_le_ofReal (hM ⟨⟨L, hℓ⟩, rfl⟩)
  rw [htop] at hle_M
  exact ENNReal.ofReal_ne_top (top_le_iff.mp hle_M)

end CouplingIndependentDivergence

end Papers.arxiv_2607_12459
