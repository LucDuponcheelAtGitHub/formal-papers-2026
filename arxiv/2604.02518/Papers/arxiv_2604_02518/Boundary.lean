module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Platon Promyslov, "Viscosity solutions of the integro-differential equation for the
Cramér--Lundberg model with annuity payments and investments", arXiv:2604.02518 (v2),
https://arxiv.org/abs/2604.02518. Original paper copyright (c) 2026 Platon Promyslov, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_2604_02518.Model

import PaperLib.Probability.BrownianMotion.ParabolicSurvival.GrowthTubes
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.NNRat.Encodable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Asymptotic Boundary Behavior of the Survival Probability

Asymptotic properties of the survival probability $\Phi(u) = \mathbb{P}(\tau = \infty \mid X_0 = u)$
at the boundaries of $(0, \infty)$:
1. Accessibility of ruin at zero capital (`\label{lem:boundary_zero}`):
   $\lim_{u \to 0^+} \Phi(u) = 0$, making $\Phi$ right-continuous at $0$.
2. Asymptotic survival at infinite capital under the net profit condition
   (`\label{lem:boundary_inf}`): if $a > \sigma^2 / 2$, then $\lim_{u \to \infty} \Phi(u) = 1$.

## Main declarations

* `Papers.«arxiv-2604.02518».isBrownianReal_brownianDriver`
* `Papers.«arxiv-2604.02518».tendsto_survivalProb_nhdsGT_zero`
* `Papers.«arxiv-2604.02518».continuousWithinAt_survivalProb_Ici_zero`
* `Papers.«arxiv-2604.02518».tendsto_survivalProb_atTop`

## Source correspondence

* `Pro_VSandR_L_20260406_1.tex` (`\label{sec:model}`):
  - `\label{lem:boundary_zero}`: `tendsto_survivalProb_nhdsGT_zero`,
    `continuousWithinAt_survivalProb_Ici_zero`.
  - `\label{lem:boundary_inf}`: `tendsto_survivalProb_atTop`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2604_02518

/-- The coordinate Brownian driver `fun t ω ↦ brownianDriver ω t` is a standard
`IsBrownianReal` under `p.sampleMeasure`. -/
theorem isBrownianReal_brownianDriver (p : ModelParams) :
    IsBrownianReal (fun t ω ↦ brownianDriver ω t) p.sampleMeasure := by
  have : IsProbabilityMeasure (expMeasure p.lam) := isProbabilityMeasure_expMeasure p.lam_pos
  have hmp : MeasurePreserving (Prod.fst : SampleSpace → ℕ → C(unitInterval, ℝ))
      p.sampleMeasure stdWienerInfinitePi := by
    rw [ModelParams.sampleMeasure_def]
    exact measurePreserving_fst
  refine ⟨⟨fun I ↦ ?_⟩, Filter.Eventually.of_forall continuous_brownianDriver⟩
  have heq : (fun ω : SampleSpace ↦ I.restrict fun x ↦ brownianDriver ω x) =
      (fun x : ℕ → C(unitInterval, ℝ) ↦ I.restrict fun t ↦ gluedWienerProcess t x) ∘ Prod.fst :=
    funext fun ω ↦ by ext i; exact brownianDriver_def ω i
  rw [heq]
  exact (isBrownianReal_gluedWienerProcess.hasLaw I).comp hmp.hasLaw

/-- Measurability of `brownianDriver · t` on `SampleSpace`. -/
theorem measurable_brownianDriver (t : ℝ≥0) :
    Measurable (fun ω : SampleSpace ↦ brownianDriver ω t) := by
  have heq : (fun ω : SampleSpace ↦ brownianDriver ω t) =
      (fun x : ℕ → C(unitInterval, ℝ) ↦ gluedWienerProcess t x) ∘ Prod.fst :=
    funext fun ω ↦ brownianDriver_def ω t
  rw [heq]
  exact (measurable_gluedWienerProcess t).comp measurable_fst

/-- Measurability of `gbmFactor p s` on `SampleSpace`. -/
theorem measurable_gbmFactor (p : ModelParams) (s : ℝ) :
    Measurable (fun ω : SampleSpace ↦ gbmFactor p s ω) := by
  have heq : (fun ω : SampleSpace ↦ gbmFactor p s ω) =
      fun ω ↦ Real.exp ((p.a - p.σ ^ 2 / 2) * s + p.σ * brownianDriver ω s.toNNReal) :=
    funext fun ω ↦ gbmFactor_def p s ω
  rw [heq]
  exact Real.measurable_exp.comp
    (measurable_const.add (measurable_const.mul (measurable_brownianDriver s.toNNReal)))

/-- Joint measurability of `(s, ω) ↦ brownianDriver ω s.toNNReal` on `ℝ × SampleSpace`. -/
theorem measurable_uncurry_brownianDriver :
    Measurable (fun q : ℝ × SampleSpace ↦ brownianDriver q.2 q.1.toNNReal) := by
  let approx : ℕ → ℝ × SampleSpace → ℝ := fun n q ↦
    ∑ k ∈ Finset.range (n * 2 ^ n + 1),
      (Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n)).indicator
        (fun _ : ℝ ↦ brownianDriver q.2 (((k : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n)) q.1
  have happrox_meas : ∀ n : ℕ, Measurable (approx n) := by
    intro n
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    have hset : MeasurableSet
        ((Prod.fst : ℝ × SampleSpace → ℝ) ⁻¹'
          Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n)) :=
      measurableSet_Ico.preimage measurable_fst
    have heq : (fun q : ℝ × SampleSpace ↦
        (Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n)).indicator
          (fun _ : ℝ ↦ brownianDriver q.2 (((k : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n)) q.1) =
        ((Prod.fst : ℝ × SampleSpace → ℝ) ⁻¹'
          Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n)).indicator
          (fun q : ℝ × SampleSpace ↦ brownianDriver q.2 (((k : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n)) := by
      ext q
      by_cases hq : q.1 ∈ Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n)
      · simp [hq]
      · simp [hq]
    rw [heq]
    exact ((measurable_brownianDriver (((k : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n)).comp
      measurable_snd).indicator hset
  have hlim : ∀ q : ℝ × SampleSpace,
      Tendsto (fun n ↦ approx n q) atTop (𝓝 (brownianDriver q.2 q.1.toNNReal)) := by
    intro q
    by_cases hq : 0 ≤ q.1
    · obtain ⟨N, hN⟩ := exists_nat_gt q.1
      have hN_pos : 0 < N := by
        by_contra h0
        simp only [not_lt, nonpos_iff_eq_zero] at h0
        subst h0
        simp only [Nat.cast_zero] at hN
        linarith
      have h_eventually : ∀ᶠ n : ℕ in atTop,
          approx n q = brownianDriver q.2
            (((Nat.floor (q.1 * (2 : ℝ) ^ n) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n) := by
        filter_upwards [eventually_ge_atTop N] with n hn
        set k : ℕ := Nat.floor (q.1 * (2 : ℝ) ^ n)
        have hnonneg : 0 ≤ q.1 * (2 : ℝ) ^ n := mul_nonneg hq (by positivity)
        have hk_mem : k ∈ Finset.range (n * 2 ^ n + 1) := by
          rw [Finset.mem_range, Nat.lt_succ_iff]
          have hfl : (k : ℝ) ≤ q.1 * (2 : ℝ) ^ n := Nat.floor_le hnonneg
          have hn_le : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hmul : (k : ℝ) ≤ ((n * 2 ^ n : ℕ) : ℝ) := by
            push_cast
            nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n by positivity]
          exact_mod_cast hmul
        have hq_in_k : q.1 ∈ Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n) := by
          refine ⟨?_, ?_⟩
          · rw [div_le_iff₀ (by positivity)]
            exact Nat.floor_le hnonneg
          · rw [lt_div_iff₀ (by positivity)]
            exact Nat.lt_floor_add_one _
        dsimp only [approx]
        rw [Finset.sum_eq_single k]
        · simp [hq_in_k]
        · intro j _ hjk
          have hdisj : q.1 ∉ Ico ((j : ℝ) / (2 : ℝ) ^ n) (((j : ℝ) + 1) / (2 : ℝ) ^ n) := by
            rintro ⟨hj1, hj2⟩
            rw [div_le_iff₀ (by positivity)] at hj1
            rw [lt_div_iff₀ (by positivity)] at hj2
            have hjk_lt : j < k ∨ k < j := Nat.lt_or_gt_of_ne hjk
            rcases hjk_lt with hlt | hgt
            · have hle : (j : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
              linarith [hq_in_k.1, (div_le_iff₀ (by positivity)).mp hq_in_k.1]
            · have hle : (k : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
              linarith [hq_in_k.2, (lt_div_iff₀ (by positivity)).mp hq_in_k.2]
          simp [hdisj]
        · intro hk_not
          exact absurd hk_mem hk_not
      refine Tendsto.congr' (h_eventually.mono fun _ h ↦ h.symm) ?_
      refine ((continuous_brownianDriver q.2).tendsto q.1.toNNReal).comp ?_
      rw [NNReal.tendsto_coe.symm, Real.coe_toNNReal q.1 hq]
      have hlo : ∀ n : ℕ, q.1 - (1 / (2 : ℝ)) ^ n ≤
          (((Nat.floor (q.1 * (2 : ℝ) ^ n) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ) := fun n ↦ by
        push_cast
        have hnonneg : 0 ≤ q.1 * (2 : ℝ) ^ n := mul_nonneg hq (by positivity)
        have h1 : q.1 * (2 : ℝ) ^ n < (Nat.floor (q.1 * (2 : ℝ) ^ n) : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have h2 : (q.1 - (1 / (2 : ℝ)) ^ n) * (2 : ℝ) ^ n = q.1 * (2 : ℝ) ^ n - 1 := by
          rw [sub_mul, one_div_pow, one_div, inv_mul_cancel₀ (by positivity)]
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hhi : ∀ n : ℕ,
          (((Nat.floor (q.1 * (2 : ℝ) ^ n) : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n : ℝ) ≤ q.1 := fun n ↦ by
        push_cast
        rw [div_le_iff₀ (by positivity)]
        exact Nat.floor_le (mul_nonneg hq (by positivity))
      have hsub_tend : Tendsto (fun n : ℕ ↦ q.1 - (1 / (2 : ℝ)) ^ n) atTop (𝓝 q.1) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_pow_atTop_nhds_zero_of_lt_one
            (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le hsub_tend tendsto_const_nhds hlo hhi
    · push Not at hq
      have h0 : q.1.toNNReal = 0 := Real.toNNReal_of_nonpos hq.le
      have hconst : (fun n ↦ approx n q) = fun _ ↦ brownianDriver q.2 0 := by
        ext n
        dsimp only [approx]
        have hzero_sum : ∑ k ∈ Finset.range (n * 2 ^ n + 1),
            (Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n)).indicator
              (fun _ : ℝ ↦ brownianDriver q.2 (((k : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n)) q.1 = 0 := by
          refine Finset.sum_eq_zero fun k _ ↦ ?_
          have hnot : q.1 ∉ Ico ((k : ℝ) / (2 : ℝ) ^ n) (((k : ℝ) + 1) / (2 : ℝ) ^ n) := by
            rintro ⟨hge, _⟩
            have hnonneg : (0 : ℝ) ≤ (k : ℝ) / (2 : ℝ) ^ n := by positivity
            linarith
          simp [hnot]
        rw [hzero_sum, brownianDriver_apply, gluedWienerProcess_zero]
      rw [h0, hconst]
      exact tendsto_const_nhds
  exact measurable_of_tendsto_metrizable happrox_meas (tendsto_pi_nhds.mpr hlim)

/-- Measurability of the integrated inverse exponential factor
`ω ↦ ∫ s in (0 : ℝ)..t, (gbmFactor p s ω)⁻¹`. -/
theorem measurable_integral_inv_gbmFactor (p : ModelParams) (t : ℝ) :
    Measurable (fun ω : SampleSpace ↦ ∫ s in (0 : ℝ)..t, (gbmFactor p s ω)⁻¹) := by
  have hmeas_uncurry : Measurable (fun q : ℝ × SampleSpace ↦ (gbmFactor p q.1 q.2)⁻¹) := by
    have heq : (fun q : ℝ × SampleSpace ↦ (gbmFactor p q.1 q.2)⁻¹) =
        fun q ↦ (Real.exp ((p.a - p.σ ^ 2 / 2) * q.1 +
          p.σ * brownianDriver q.2 q.1.toNNReal))⁻¹ :=
      funext fun q ↦ by rw [gbmFactor_def]
    rw [heq]
    exact (Real.measurable_exp.comp
      ((measurable_const.mul measurable_fst).add
        (measurable_const.mul measurable_uncurry_brownianDriver))).inv
  have hmeas_uIoc : Measurable (fun ω : SampleSpace ↦
      ∫ s in uIoc 0 t, (gbmFactor p s ω)⁻¹) :=
    (hmeas_uncurry.stronglyMeasurable.integral_prod_left
      (μ := volume.restrict (uIoc 0 t))).measurable
  by_cases ht : 0 ≤ t
  · have heq : (fun ω : SampleSpace ↦ ∫ s in (0 : ℝ)..t, (gbmFactor p s ω)⁻¹) =
        fun ω ↦ ∫ s in uIoc 0 t, (gbmFactor p s ω)⁻¹ :=
      funext fun ω ↦ by rw [intervalIntegral.integral_of_le ht, uIoc_of_le ht]
    rw [heq]
    exact hmeas_uIoc
  · push Not at ht
    have heq : (fun ω : SampleSpace ↦ ∫ s in (0 : ℝ)..t, (gbmFactor p s ω)⁻¹) =
        fun ω ↦ -(∫ s in uIoc 0 t, (gbmFactor p s ω)⁻¹) :=
      funext fun ω ↦ by rw [intervalIntegral.integral_of_ge ht.le, uIoc_of_ge ht.le]
    rw [heq]
    exact hmeas_uIoc.neg

/-- The first raw exponential coordinate `ω ↦ ω.2.1 0` has law `expMeasure p.lam` under
`p.sampleMeasure`. -/
theorem hasLaw_firstInterarrivalRaw (p : ModelParams) :
    HasLaw (fun ω : SampleSpace ↦ ω.2.1 0) (expMeasure p.lam) p.sampleMeasure := by
  have : IsProbabilityMeasure (expMeasure p.lam) := isProbabilityMeasure_expMeasure p.lam_pos
  have hmp1 : MeasurePreserving (Prod.snd : SampleSpace → (ℕ → ℝ) × (ℕ → ℝ)) p.sampleMeasure
      ((Measure.infinitePi (fun _ : ℕ ↦ expMeasure p.lam)).prod
        (Measure.infinitePi (fun _ : ℕ ↦ p.jumpMeasure))) := by
    rw [ModelParams.sampleMeasure_def]
    exact measurePreserving_snd
  have hmp2 : MeasurePreserving (Prod.fst : (ℕ → ℝ) × (ℕ → ℝ) → ℕ → ℝ)
      ((Measure.infinitePi (fun _ : ℕ ↦ expMeasure p.lam)).prod
        (Measure.infinitePi (fun _ : ℕ ↦ p.jumpMeasure)))
      (Measure.infinitePi (fun _ : ℕ ↦ expMeasure p.lam)) :=
    measurePreserving_fst
  have hmp3 : MeasurePreserving (fun x : ℕ → ℝ ↦ x 0)
      (Measure.infinitePi (fun _ : ℕ ↦ expMeasure p.lam)) (expMeasure p.lam) :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ expMeasure p.lam) 0
  exact ((hmp3.comp hmp2).comp hmp1).hasLaw

/-- Measurability of `jumpSize · k` on `SampleSpace`. -/
theorem measurable_jumpSize (k : ℕ) :
    Measurable (fun ω : SampleSpace ↦ jumpSize ω k) := by
  have heq : (fun ω : SampleSpace ↦ jumpSize ω k) =
      (fun x : ℕ → ℝ ↦ x k) ∘ Prod.snd ∘ Prod.snd :=
    funext fun ω ↦ jumpSize_def ω k
  rw [heq]
  exact ((measurable_pi_apply k).comp measurable_snd).comp measurable_snd

/-- Each jump coordinate `jumpSize · k` has law `p.jumpMeasure` under `p.sampleMeasure`. -/
theorem hasLaw_jumpSize (p : ModelParams) (k : ℕ) :
    HasLaw (fun ω : SampleSpace ↦ jumpSize ω k) p.jumpMeasure p.sampleMeasure := by
  have : IsProbabilityMeasure (expMeasure p.lam) := isProbabilityMeasure_expMeasure p.lam_pos
  have hmp1 : MeasurePreserving (Prod.snd : SampleSpace → (ℕ → ℝ) × (ℕ → ℝ)) p.sampleMeasure
      ((Measure.infinitePi (fun _ : ℕ ↦ expMeasure p.lam)).prod
        (Measure.infinitePi (fun _ : ℕ ↦ p.jumpMeasure))) := by
    rw [ModelParams.sampleMeasure_def]
    exact measurePreserving_snd
  have hmp2 : MeasurePreserving (Prod.snd : (ℕ → ℝ) × (ℕ → ℝ) → ℕ → ℝ)
      ((Measure.infinitePi (fun _ : ℕ ↦ expMeasure p.lam)).prod
        (Measure.infinitePi (fun _ : ℕ ↦ p.jumpMeasure)))
      (Measure.infinitePi (fun _ : ℕ ↦ p.jumpMeasure)) :=
    measurePreserving_snd
  have hmp3 : MeasurePreserving (fun x : ℕ → ℝ ↦ x k)
      (Measure.infinitePi (fun _ : ℕ ↦ p.jumpMeasure)) p.jumpMeasure :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ p.jumpMeasure) k
  have heq : (fun ω : SampleSpace ↦ jumpSize ω k) =
      (fun x : ℕ → ℝ ↦ x k) ∘ Prod.snd ∘ Prod.snd :=
    funext fun ω ↦ jumpSize_def ω k
  rw [heq]
  exact ((hmp3.comp hmp2).comp hmp1).hasLaw

/-- Almost surely under `p.sampleMeasure`, all jump sizes `jumpSize ω k` are nonnegative. -/
theorem ae_forall_jumpSize_nonneg (p : ModelParams) :
    ∀ᵐ ω ∂p.sampleMeasure, ∀ k : ℕ, 0 ≤ jumpSize ω k := by
  rw [ae_all_iff]
  intro k
  have hlaw := hasLaw_jumpSize p k
  rw [ae_iff]
  have hsub : {ω : SampleSpace | ¬ 0 ≤ jumpSize ω k} ⊆
      (fun ω : SampleSpace ↦ jumpSize ω k) ⁻¹' Iic 0 := fun ω hω ↦
    le_of_not_ge hω
  refine measure_mono_null hsub ?_
  rw [← Measure.map_apply (measurable_jumpSize k) measurableSet_Iic, hlaw.map_eq,
    p.jumpMeasure_nonpos_eq_zero]

/-- The survival probability tends to `0` as initial capital `u → 0+`
(`\label{lem:boundary_zero}`). -/
theorem tendsto_survivalProb_nhdsGT_zero (p : ModelParams) :
    Tendsto (survivalProb p) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let q : ℝ := max (1 / 2) (1 - ε / 4)
  have hq_pos : 0 < q := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hq_lt_one : q < 1 := max_lt (by norm_num) (by linarith)
  let t : ℝ := -Real.log q / p.lam
  have ht_pos : 0 < t := div_pos (neg_pos.mpr (Real.log_neg hq_pos hq_lt_one)) p.lam_pos
  have hexp_t : 1 - Real.exp (-p.lam * t) < ε / 2 := by
    have hmul : -p.lam * t = Real.log q := by
      dsimp [t]
      field_simp [p.lam_pos.ne']
    rw [hmul, Real.exp_log hq_pos]
    have : 1 - ε / 4 ≤ q := le_max_right _ _
    linarith
  let A : ℕ → Set SampleSpace := fun n ↦
    {ω : SampleSpace | p.c * (∫ s in (0 : ℝ)..t, (gbmFactor p s ω)⁻¹) < 1 / ((n : ℝ) + 1)}
  have hA_meas : ∀ n : ℕ, MeasurableSet (A n) := fun n ↦
    measurableSet_lt (measurable_const.mul (measurable_integral_inv_gbmFactor p t)) measurable_const
  have hA_anti : Antitone A := fun m n hmn ω hω ↦ by
    have hdiv : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    exact lt_of_lt_of_le hω hdiv
  have hA_inter : (⋂ n : ℕ, A n) = ∅ := by
    ext ω
    simp only [mem_iInter, mem_empty_iff_false, iff_false, not_forall, A, mem_ofPred_eq, not_lt]
    have hinv_cont : Continuous (fun s : ℝ ↦ (gbmFactor p s ω)⁻¹) :=
      (continuous_gbmFactor p ω).inv₀ fun s ↦ (gbmFactor_pos p s ω).ne'
    have hint_pos : 0 < ∫ s in (0 : ℝ)..t, (gbmFactor p s ω)⁻¹ :=
      intervalIntegral.integral_pos ht_pos hinv_cont.continuousOn
        (fun s _ ↦ inv_nonneg.mpr (gbmFactor_pos p s ω).le)
        ⟨0, left_mem_Icc.mpr ht_pos.le, inv_pos.mpr (gbmFactor_pos p 0 ω)⟩
    have hc_pos : 0 < p.c * (∫ s in (0 : ℝ)..t, (gbmFactor p s ω)⁻¹) :=
      mul_pos p.c_pos hint_pos
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (p.c * (∫ s in (0 : ℝ)..t, (gbmFactor p s ω)⁻¹)))
    refine ⟨N, ?_⟩
    have hN1 : 1 / (p.c * (∫ s in (0 : ℝ)..t, (gbmFactor p s ω)⁻¹)) < (N : ℝ) + 1 :=
      lt_trans hN (lt_add_one _)
    rw [div_lt_iff₀ hc_pos] at hN1
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hA_tend : Tendsto (fun n : ℕ ↦ p.sampleMeasure.real (A n)) atTop (𝓝 0) := by
    have h1 := tendsto_measure_iInter_atTop (fun n ↦ (hA_meas n).nullMeasurableSet) hA_anti
      ⟨0, measure_ne_top p.sampleMeasure _⟩
    rw [hA_inter, measure_empty] at h1
    exact (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hA_tend) (ε / 2) (half_pos hε)
  have hAN_lt : p.sampleMeasure.real (A N) < ε / 2 := by
    have h := abs_lt.mp (by simpa [Real.dist_eq] using hN N le_rfl)
    linarith
  let δ : ℝ := 1 / ((N : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  filter_upwards [Ioo_mem_nhdsGT hδ_pos] with u hu
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (survivalProb_nonneg p u)]
  have hsub : {ω : SampleSpace | ruinTime p u ω = ⊤} ⊆
      {ω : SampleSpace | arrivalTime ω 0 ≤ t} ∪ A N := by
    intro ω hω
    by_cases hT : arrivalTime ω 0 ≤ t
    · exact Or.inl hT
    · right
      push Not at hT
      have hpos_t : 0 < capitalProcess p u t.toNNReal ω :=
        (ruinTime_eq_top_iff p u ω).mp hω t.toNNReal
      rw [Real.coe_toNNReal t ht_pos.le,
        capitalProcess_eq_jumpFreeProcess_of_lt_firstArrival p u t ω hT,
        jumpFreeProcess_def] at hpos_t
      have hsub_pos : 0 < u - p.c * (∫ s in (0 : ℝ)..t, (gbmFactor p s ω)⁻¹) :=
        pos_of_mul_pos_right hpos_t (gbmFactor_pos p t ω).le
      exact lt_trans (sub_pos.mp hsub_pos) hu.2
  have hT_meas : p.sampleMeasure.real {ω : SampleSpace | arrivalTime ω 0 ≤ t} =
      1 - Real.exp (-p.lam * t) := by
    have : IsProbabilityMeasure (expMeasure p.lam) := isProbabilityMeasure_expMeasure p.lam_pos
    have hset : {ω : SampleSpace | arrivalTime ω 0 ≤ t} =
        (fun ω : SampleSpace ↦ ω.2.1 0) ⁻¹' Iic t := by
      ext ω
      simp [arrivalTime_def, interarrivalTime_def, ht_pos.le]
    have hlaw := hasLaw_firstInterarrivalRaw p
    rw [hset, measureReal_def, ← Measure.map_apply (by fun_prop) measurableSet_Iic, hlaw.map_eq,
      ← measureReal_def, ← compl_Ioi, measureReal_compl measurableSet_Ioi, probReal_univ,
      measureReal_Ioi_expMeasure p.lam_pos t, ite_eq_left ht_pos.le]
    congr 2
    ring
  calc survivalProb p u
      = p.sampleMeasure.real {ω : SampleSpace | ruinTime p u ω = ⊤} := by
          simp only [survivalProb_def, hu.1, ↓reduceIte]
    _ ≤ p.sampleMeasure.real ({ω : SampleSpace | arrivalTime ω 0 ≤ t} ∪ A N) :=
          measureReal_mono hsub
    _ ≤ p.sampleMeasure.real {ω : SampleSpace | arrivalTime ω 0 ≤ t} +
          p.sampleMeasure.real (A N) :=
          measureReal_union_le _ _
    _ = (1 - Real.exp (-p.lam * t)) + p.sampleMeasure.real (A N) := by rw [hT_meas]
    _ < ε / 2 + ε / 2 := add_lt_add hexp_t hAN_lt
    _ = ε := add_halves ε

/-- Setting $\Phi(0) = 0$ makes $\Phi$ right-continuous at $u = 0$ (`\label{lem:boundary_zero}`). -/
theorem continuousWithinAt_survivalProb_Ici_zero (p : ModelParams) :
    ContinuousWithinAt (survivalProb p) (Ici 0) 0 := by
  rw [Metric.continuousWithinAt_iff, survivalProb_of_nonpos p le_rfl]
  intro ε hε
  have htend := Metric.tendsto_nhds.mp (tendsto_survivalProb_nhdsGT_zero p) ε hε
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp htend)
  refine ⟨δ, hδ_pos, fun y hy0 hdist ↦ ?_⟩
  rcases eq_or_lt_of_le (mem_Ici.mp hy0) with rfl | hy_pos
  · rw [survivalProb_of_nonpos p le_rfl, Real.dist_eq, sub_zero, abs_zero]
    exact hε
  · exact hδ_sub hdist hy_pos

/-- Under the net profit condition `a > σ^2 / 2`, the survival probability tends to `1` as
`u → ∞` (`\label{lem:boundary_inf}`). -/
theorem tendsto_survivalProb_atTop (p : ModelParams) (hnp : p.SatisfiesNetProfit) :
    Tendsto (survivalProb p) atTop (𝓝 1) := by
  have : IsProbabilityMeasure (expMeasure p.lam) := isProbabilityMeasure_expMeasure p.lam_pos
  have hprob : IsProbabilityMeasure p.sampleMeasure := by
    rw [ModelParams.sampleMeasure_def]
    infer_instance
  rw [ModelParams.satisfiesNetProfit_def] at hnp
  let δ : ℝ := (p.a - p.σ ^ 2 / 2) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let μ : ℝ := (p.a - δ - p.σ ^ 2 / 2) / p.σ
  have hμ_pos : 0 < μ := by
    refine div_pos ?_ p.σ_pos
    dsimp [δ]
    linarith
  let L : ℝ := p.c / δ
  have hL_pos : 0 < L := div_pos p.c_pos hδ_pos
  rw [Metric.tendsto_atTop]
  intro ε hε
  let η : ℝ := min (1 / 2) (ε / 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (half_pos hε)
  have hη_lt_one : η < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  let H : ℝ := max 1 (-Real.log η / (2 * μ))
  have hH_pos : 0 < H := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let u₀ : ℝ := L * Real.exp (p.σ * H) + 1
  refine ⟨u₀, fun u hu ↦ ?_⟩
  have hu_gt : L * Real.exp (p.σ * H) < u := by dsimp [u₀] at hu; linarith
  have hu_pos : 0 < u := lt_trans (mul_pos hL_pos (Real.exp_pos _)) hu_gt
  let h : ℝ := Real.log (u / L) / p.σ
  have hH_lt_h : H < h := by
    have hratio : Real.exp (p.σ * H) < u / L := by
      rw [lt_div_iff₀ hL_pos]
      linarith
    have hlog := Real.log_lt_log (Real.exp_pos _) hratio
    rw [Real.log_exp] at hlog
    dsimp [h]
    rw [lt_div_iff₀ p.σ_pos]
    linarith
  have hh_pos : 0 < h := lt_trans hH_pos hH_lt_h
  have hexp_h : Real.exp (-2 * μ * h) < ε := by
    have h1 : -2 * μ * h < -2 * μ * H := by nlinarith
    have h2 : -2 * μ * H ≤ Real.log η := by
      have hge : -Real.log η / (2 * μ) ≤ H := le_max_right _ _
      have hmul := (div_le_iff₀ (show (0 : ℝ) < 2 * μ by positivity)).mp hge
      linarith
    calc Real.exp (-2 * μ * h)
        < Real.exp (Real.log η) := Real.exp_lt_exp.mpr (lt_of_lt_of_le h1 h2)
      _ = η := Real.exp_log hη_pos
      _ ≤ ε / 2 := min_le_right _ _
      _ < ε := half_lt_self hε
  let E_bm : Set SampleSpace :=
    {ω : SampleSpace | ∃ s : ℝ≥0, brownianDriver ω s + μ * (s : ℝ) ≤ -h}
  let E_jump : Set SampleSpace :=
    {ω : SampleSpace | ¬ ∀ k : ℕ, 0 ≤ jumpSize ω k}
  have hcompl_sub : {ω : SampleSpace | ruinTime p u ω = ⊤}ᶜ ⊆ E_bm ∪ E_jump := by
    intro ω hω
    by_contra hnot
    simp only [mem_union, not_or, E_bm, E_jump, mem_ofPred_eq, not_exists, not_le,
      not_not] at hnot
    rcases hnot with ⟨hbm, hjump⟩
    apply hω
    change ruinTime p u ω = ⊤
    rw [ruinTime_eq_top_iff]
    intro t
    have hZ_lower : ∀ s : ℝ, 0 ≤ s → L < u * Real.exp (-δ * s) * gbmFactor p s ω := by
      intro s hs
      have hbm_s := hbm s.toNNReal
      rw [Real.coe_toNNReal s hs] at hbm_s
      have hexp_s : Real.exp (-p.σ * h) <
          Real.exp (p.σ * brownianDriver ω s.toNNReal + p.σ * μ * s) :=
        Real.exp_lt_exp.mpr (by nlinarith [p.σ_pos])
      have hexp_h_eq : Real.exp (-p.σ * h) = L / u := by
        have hmul : -p.σ * h = -Real.log (u / L) := by
          dsimp [h]
          field_simp [p.σ_pos.ne']
        rw [hmul, Real.exp_neg, Real.exp_log (div_pos hu_pos hL_pos), inv_div]
      have hprod_eq : u * Real.exp (-δ * s) * gbmFactor p s ω =
          u * Real.exp (p.σ * brownianDriver ω s.toNNReal + p.σ * μ * s) := by
        rw [gbmFactor_def, mul_assoc u, ← Real.exp_add]
        congr 2
        dsimp [μ]
        field_simp [p.σ_pos.ne']
        ring
      rw [hprod_eq]
      rw [hexp_h_eq, div_lt_iff₀ hu_pos] at hexp_s
      linarith
    let D : ℝ → ℝ := fun r ↦
      u * Real.exp (-δ * r) - (u - p.c * (∫ s in (0 : ℝ)..r, (gbmFactor p s ω)⁻¹))
    have hinv_cont : Continuous (fun s : ℝ ↦ (gbmFactor p s ω)⁻¹) :=
      (continuous_gbmFactor p ω).inv₀ fun s ↦ (gbmFactor_pos p s ω).ne'
    have hderiv_D : ∀ r : ℝ, HasDerivAt D
        (-δ * u * Real.exp (-δ * r) + p.c * (gbmFactor p r ω)⁻¹) r := by
      intro r
      have hd1 : HasDerivAt (fun x : ℝ ↦ u * Real.exp (-δ * x))
          (-δ * u * Real.exp (-δ * r)) r := by
        have hlin : HasDerivAt (fun x : ℝ ↦ -δ * x) (-δ) r := by
          simpa using (hasDerivAt_id r).const_mul (-δ)
        convert (hlin.exp).const_mul u using 1
        ring
      have hd2 : HasDerivAt (fun x : ℝ ↦ u - p.c * (∫ s in (0 : ℝ)..x, (gbmFactor p s ω)⁻¹))
          (-p.c * (gbmFactor p r ω)⁻¹) r := by
        have h := intervalIntegral.integral_hasDerivAt_right (hinv_cont.intervalIntegrable 0 r)
          hinv_cont.stronglyMeasurable.stronglyMeasurableAtFilter hinv_cont.continuousAt
        convert (h.const_mul p.c).const_sub u using 1
        ring
      convert hd1.sub hd2 using 1
      ring
    have hD_anti : AntitoneOn D (Icc (0 : ℝ) (t : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) (t : ℝ)) ?_ ?_ ?_
      · exact ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul continuous_id))).sub (continuous_const.sub
          (continuous_const.mul (intervalIntegral.continuous_primitive
            (fun a b ↦ hinv_cont.intervalIntegrable a b) 0)))).continuousOn
      · intro r _
        exact (hderiv_D r).differentiableAt.differentiableWithinAt
      · intro r hr
        have hr0 : 0 ≤ r := (interior_subset hr).1
        rw [(hderiv_D r).deriv]
        have hZ := hZ_lower r hr0
        have hc_lt : p.c < δ * (u * Real.exp (-δ * r) * gbmFactor p r ω) := by
          have hmul := mul_lt_mul_of_pos_left hZ hδ_pos
          have hc_eq : δ * L = p.c := by dsimp [L]; field_simp [hδ_pos.ne']
          linarith
        have hdiv := (div_lt_iff₀ (gbmFactor_pos p r ω)).mpr
          (by linarith [hc_lt] : p.c < (δ * u * Real.exp (-δ * r)) * gbmFactor p r ω)
        rw [div_eq_mul_inv] at hdiv
        linarith
    have hDt : D t ≤ D 0 := hD_anti (left_mem_Icc.mpr t.coe_nonneg)
      (right_mem_Icc.mpr t.coe_nonneg) t.coe_nonneg
    have hD0 : D 0 = 0 := by simp [D]
    rw [hD0] at hDt
    have hY_ge : u * Real.exp (-δ * (t : ℝ)) ≤
        u - p.c * (∫ s in (0 : ℝ)..(t : ℝ), (gbmFactor p s ω)⁻¹) := by
      dsimp [D] at hDt
      linarith
    have hY_pos : 0 < jumpFreeProcess p u (t : ℝ) ω := by
      rw [jumpFreeProcess_def]
      calc (0 : ℝ) < L := hL_pos
        _ < u * Real.exp (-δ * (t : ℝ)) * gbmFactor p (t : ℝ) ω := hZ_lower (t : ℝ) t.coe_nonneg
        _ = gbmFactor p (t : ℝ) ω * (u * Real.exp (-δ * (t : ℝ))) := by ring
        _ ≤ gbmFactor p (t : ℝ) ω *
              (u - p.c * (∫ s in (0 : ℝ)..(t : ℝ), (gbmFactor p s ω)⁻¹)) :=
            mul_le_mul_of_nonneg_left hY_ge (gbmFactor_pos p (t : ℝ) ω).le
    exact lt_of_lt_of_le hY_pos (jumpFreeProcess_le_capitalProcess p u (t : ℝ) ω hjump)
  have hE_jump_meas : MeasurableSet E_jump := by
    have heq : E_jump = (⋂ k : ℕ, {ω : SampleSpace | 0 ≤ jumpSize ω k})ᶜ := by
      ext ω
      simp [E_jump]
    rw [heq]
    exact (MeasurableSet.iInter fun k ↦
      measurableSet_le measurable_const (measurable_jumpSize k)).compl
  have hE_jump_zero : p.sampleMeasure.real E_jump = 0 := by
    rw [measureReal_def,
      measure_mono_null (fun ω hω ↦ hω) (ae_iff.mp (ae_forall_jumpSize_nonneg p)),
      ENNReal.toReal_zero]
  have hE_bm_meas : MeasurableSet E_bm := by
    have heq : E_bm = ⋃ N : ℕ, ⋂ n : ℕ, ⋃ (q : ℚ≥0) (_ : (q : ℝ) ≤ N),
        {ω : SampleSpace | brownianDriver ω q + μ * (q : ℝ) < -h + 1 / ((n : ℝ) + 1)} := by
      ext ω
      simp only [E_bm, mem_ofPred_eq, mem_iUnion, mem_iInter]
      constructor
      · rintro ⟨s, hs⟩
        obtain ⟨N, hN⟩ := exists_nat_gt (s : ℝ)
        refine ⟨N, fun n ↦ ?_⟩
        have hcont : ContinuousAt (fun r : ℝ≥0 ↦ brownianDriver ω r + μ * (r : ℝ)) s :=
          ((continuous_brownianDriver ω).add
            (continuous_const.mul NNReal.continuous_coe)).continuousAt
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.continuousAt_iff.mp hcont (1 / ((n : ℝ) + 1)) hpos
        obtain ⟨q_r, hsq, hqr⟩ := exists_rat_btwn
          (lt_min (lt_add_of_pos_right (s : ℝ) hρ_pos) hN)
        have hq_nn : (0 : ℚ) ≤ q_r := by exact_mod_cast (s.2.trans hsq.le)
        let q : ℚ≥0 := ⟨q_r, hq_nn⟩
        have hdist : dist (q : ℝ≥0) s < ρ := by
          rw [NNReal.dist_eq]
          change |(q_r : ℝ) - (s : ℝ)| < ρ
          rw [abs_of_pos (sub_pos.mpr hsq)]
          linarith [(lt_min_iff.mp hqr).1]
        have hclose := (abs_lt.mp (by simpa [Real.dist_eq] using hρ hdist)).2
        rw [← brownianDriver_def, ← brownianDriver_def] at hclose
        have hq_eq : ((q : ℝ≥0) : ℝ) = (q_r : ℝ) := rfl
        rw [hq_eq] at hclose
        refine ⟨q, (lt_min_iff.mp hqr).2.le, ?_⟩
        change brownianDriver ω q + μ * (q_r : ℝ) < -h + 1 / ((n : ℝ) + 1)
        rw [one_div]
        linarith
      · rintro ⟨N, hN⟩
        have hex : ∀ n : ℕ, ∃ q : ℚ≥0, (q : ℝ) ≤ N ∧
            brownianDriver ω q + μ * (q : ℝ) < -h + 1 / ((n : ℝ) + 1) := fun n ↦ by
          obtain ⟨q, hqN, hqf⟩ := hN n
          exact ⟨q, hqN, hqf⟩
        choose qs hqsN hqsf using hex
        have hmem_Icc : ∀ n : ℕ, (qs n : ℝ≥0) ∈ Icc (0 : ℝ≥0) ⟨N, Nat.cast_nonneg N⟩ :=
          fun n ↦ ⟨NNReal.coe_nonneg _,
            NNReal.coe_le_coe.mp (show ((qs n : ℝ≥0) : ℝ) ≤ (N : ℝ) by exact_mod_cast hqsN n)⟩
        obtain ⟨s, -, φ, hφ_mono, hφ_lim⟩ :=
          isCompact_Icc.tendsto_subseq hmem_Icc
        refine ⟨s, ?_⟩
        have hcont : Continuous (fun r : ℝ≥0 ↦ brownianDriver ω r + μ * (r : ℝ)) :=
          (continuous_brownianDriver ω).add (continuous_const.mul NNReal.continuous_coe)
        have hlim1 : Tendsto (fun k ↦ brownianDriver ω (qs (φ k)) + μ * (qs (φ k) : ℝ))
            atTop (𝓝 (brownianDriver ω s + μ * (s : ℝ))) :=
          (hcont.tendsto s).comp hφ_lim
        have hlim2 : Tendsto (fun k : ℕ ↦ -h + 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 (-h)) := by
          have h1 : Tendsto (fun k : ℕ ↦ 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
          simpa using tendsto_const_nhds.add h1
        exact le_of_tendsto_of_tendsto hlim1 hlim2
          (Filter.Eventually.of_forall fun k ↦ (hqsf (φ k)).le)
    rw [heq]
    refine MeasurableSet.iUnion fun N ↦ MeasurableSet.iInter fun n ↦
      MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun _ ↦ ?_
    exact measurableSet_lt ((measurable_brownianDriver q).add measurable_const) measurable_const
  have hE_bm_le : p.sampleMeasure.real E_bm ≤ Real.exp (-2 * μ * h) :=
    (isBrownianReal_brownianDriver p).measureReal_exists_linearDrift_le_le_exp hμ_pos hh_pos
  have hE_sub : (E_bm ∪ E_jump)ᶜ ⊆ {ω : SampleSpace | ruinTime p u ω = ⊤} := by
    intro ω hω
    by_contra hnot
    exact hω (hcompl_sub hnot)
  rw [Real.dist_eq, abs_of_nonpos (by linarith [survivalProb_le_one p u]), neg_sub]
  have hsurv_ge : 1 - p.sampleMeasure.real (E_bm ∪ E_jump) ≤ survivalProb p u := by
    simp only [survivalProb_def, hu_pos, ↓reduceIte]
    rw [← @probReal_univ _ _ _ hprob, ← measureReal_compl (hE_bm_meas.union hE_jump_meas)]
    exact measureReal_mono hE_sub
  have hunion_le : p.sampleMeasure.real (E_bm ∪ E_jump) ≤ Real.exp (-2 * μ * h) := by
    calc p.sampleMeasure.real (E_bm ∪ E_jump)
        ≤ p.sampleMeasure.real E_bm + p.sampleMeasure.real E_jump := measureReal_union_le _ _
      _ = p.sampleMeasure.real E_bm := by rw [hE_jump_zero, add_zero]
      _ ≤ Real.exp (-2 * μ * h) := hE_bm_le
  linarith

end Papers.arxiv_2604_02518
