module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Moltafet, Roy D. Yates, Marian
   Codreanu, Hamid R. Sadjadpour, "Age Dispersion and Higher-Order AoI in Status Update
   Systems", arXiv:2608.01006 (v1), https://arxiv.org/abs/2608.01006. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_01006.MG11Preemption
public import Papers.arxiv_2608_01006.MG11Thinning
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# M/G/1/1 Renewal Cycle Space, Thinning Coupling, and Single-Attempt Moments

Canonical measure-theoretic renewal cycle model for the M/G/1/1 queue with probabilistic
preemption from *Age Dispersion and Higher-Order AoI in Status Update Systems* (arXiv:2608.01006v1),
with the pushforward coupling from raw marked Poisson streams to the thinned cycle law,
single-attempt moments, and cycle almost-sure bounds, under standard Lean axioms.

## Main declarations

* `MG11Attempt`, `MG11Cycle`, `mg11AttemptLaw`, `mg11BusyLaw`, `mg11CycleLaw`,
  `mg11AttemptDuration`, `mg11PreemptionCount`, `mg11CycleIdle`, `mg11CycleBusy`,
  `mg11CycleSystemTime`, `mg11CycleInterdeparture`: renewal cycle space and observables.
* `mg11RawAttemptLaw`, `mg11ThinAttempt`, `map_mg11RawAttemptLaw_eq_mg11AttemptLaw`,
  `mg11RawBusyLaw`, `mg11RawCycleLaw`, `map_mg11RawCycleLaw_eq_mg11CycleLaw`: pushforward
  coupling from raw marked Poisson arrival streams to the thinned attempt and cycle laws.
* `measureReal_mg11Attempt_complete`, `measureReal_mg11Attempt_preempt`,
  `integral_mg11AttemptDuration`, `integral_mg11AttemptDuration_sq`,
  `integral_mg11Attempt_completed_service`, `integral_mg11Attempt_preempted_time`: single-attempt
  probabilities and moments.
* `busyCompleteEvent`, `ae_mg11BusyLaw_good`, `ae_nonneg_mg11CycleSystemTime`,
  `ae_nonneg_mg11CycleBusy`, `ae_systemTime_le_busy`, `ae_pos_mg11CycleInterdeparture`:
  busy-period completion partition and almost-sure cycle bounds.

## Source correspondence

* Section II-B (`Age_Dispersion.tex:253-293`), Eq. (9) ->
  `map_mg11RawAttemptLaw_eq_mg11AttemptLaw`, `map_mg11RawCycleLaw_eq_mg11CycleLaw`,
  `measureReal_mg11Attempt_complete`, `integral_mg11AttemptDuration`
* Section III, Theorem 1 (`Age_Dispersion.tex:462-473`), Eqs. (21)–(22) ->
  `integral_mg11AttemptDuration_sq`, `integral_mg11Attempt_completed_service`,
  `integral_mg11Attempt_preempted_time`

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real Function
open scoped Topology ENNReal

namespace Papers.arxiv_2608_01006

/-! ### Section 1: Single M/G/1/1 Renewal Cycle Space and Observables -/

/-- Sample space of a single service attempt $(S, E) \in \mathbb{R} \times \mathbb{R}$,
consisting of a service requirement $S$ and an exponential preemption clock $E$. -/
@[nolint defsWithUnderscore]
abbrev MG11Attempt := ℝ × ℝ

/-- Sample space of a single M/G/1/1 renewal cycle $(I, (S_m, E_m)_{m \ge 0})$,
consisting of an idle duration $I$ followed by independent service attempts. -/
@[nolint defsWithUnderscore]
abbrev MG11Cycle := ℝ × (ℕ → MG11Attempt)

/-- Joint distribution $\nu \otimes \mathrm{Exp}(\lambda\theta)$ of a single service attempt
$(S, E)$ under service-time law $\nu$, arrival rate $\lambda$, and preemption probability
$\theta$. -/
@[nolint defsWithUnderscore]
noncomputable def mg11AttemptLaw (ν : Measure ℝ) (lam theta : ℝ) : Measure MG11Attempt :=
  ν.prod (expMeasure (lam * theta))

/-- Definitional expansion of `mg11AttemptLaw`. -/
theorem mg11AttemptLaw_def (ν : Measure ℝ) (lam theta : ℝ) :
    mg11AttemptLaw ν lam theta = ν.prod (expMeasure (lam * theta)) := by rfl

/-- Product law on `ℕ → MG11Attempt` of an i.i.d. sequence of service attempts during a busy
period. -/
@[nolint defsWithUnderscore]
noncomputable def mg11BusyLaw (ν : Measure ℝ) (lam theta : ℝ) : Measure (ℕ → MG11Attempt) :=
  Measure.infinitePi (fun _ ↦ mg11AttemptLaw ν lam theta)

/-- Definitional expansion of `mg11BusyLaw`. -/
theorem mg11BusyLaw_def (ν : Measure ℝ) (lam theta : ℝ) :
    mg11BusyLaw ν lam theta = Measure.infinitePi (fun _ ↦ mg11AttemptLaw ν lam theta) := by rfl

/-- Joint probability measure $\mathrm{Exp}(\lambda) \otimes \mathrm{mg11BusyLaw}$ of a single
M/G/1/1 renewal cycle $(I, (S_m, E_m)_{m \ge 0})$. -/
@[nolint defsWithUnderscore]
noncomputable def mg11CycleLaw (ν : Measure ℝ) (lam theta : ℝ) : Measure MG11Cycle :=
  (expMeasure lam).prod (mg11BusyLaw ν lam theta)

/-- Definitional expansion of `mg11CycleLaw`. -/
theorem mg11CycleLaw_def (ν : Measure ℝ) (lam theta : ℝ) :
    mg11CycleLaw ν lam theta = (expMeasure lam).prod (mg11BusyLaw ν lam theta) := by rfl

/-- For a probability measure $\nu$ and $\lambda, \theta > 0$, `mg11AttemptLaw` is a probability
measure. -/
theorem isProbabilityMeasure_mg11AttemptLaw (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    IsProbabilityMeasure (mg11AttemptLaw ν lam theta) := by
  have : IsProbabilityMeasure (expMeasure (lam * theta)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (mul_pos hlam htheta)
  rw [mg11AttemptLaw_def]; infer_instance

/-- For a probability measure $\nu$ and $\lambda, \theta > 0$, `mg11BusyLaw` is a probability
measure. -/
theorem isProbabilityMeasure_mg11BusyLaw (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    IsProbabilityMeasure (mg11BusyLaw ν lam theta) := by
  have : IsProbabilityMeasure (mg11AttemptLaw ν lam theta) :=
    isProbabilityMeasure_mg11AttemptLaw ν hlam htheta
  rw [mg11BusyLaw_def]; infer_instance

/-- For a probability measure $\nu$ and $\lambda, \theta > 0$, `mg11CycleLaw` is a probability
measure. -/
theorem isProbabilityMeasure_mg11CycleLaw (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    IsProbabilityMeasure (mg11CycleLaw ν lam theta) := by
  have : IsProbabilityMeasure (expMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  have : IsProbabilityMeasure (mg11BusyLaw ν lam theta) :=
    isProbabilityMeasure_mg11BusyLaw ν hlam htheta
  rw [mg11CycleLaw_def]; infer_instance

/-- Duration $\min(S, E)$ of a single service attempt $a = (S, E)$. -/
@[nolint defsWithUnderscore]
def mg11AttemptDuration (a : MG11Attempt) : ℝ := min a.1 a.2

/-- Definitional expansion of `mg11AttemptDuration`. -/
theorem mg11AttemptDuration_def (a : MG11Attempt) :
    mg11AttemptDuration a = min a.1 a.2 := by rfl

/-- Number of preempted attempts before the first completed attempt ($S_m \le E_m$) in a busy
period sequence `seq : ℕ → MG11Attempt`. -/
@[nolint defsWithUnderscore]
noncomputable def mg11PreemptionCount (seq : ℕ → MG11Attempt) : ℕ :=
  sInf {m : ℕ | (seq m).1 ≤ (seq m).2}

/-- Definitional expansion of `mg11PreemptionCount`. -/
theorem mg11PreemptionCount_def (seq : ℕ → MG11Attempt) :
    mg11PreemptionCount seq = sInf {m : ℕ | (seq m).1 ≤ (seq m).2} := by rfl

/-- Idle period $I$ of a renewal cycle `c : MG11Cycle`. -/
@[nolint defsWithUnderscore]
def mg11CycleIdle (c : MG11Cycle) : ℝ := c.1

/-- Definitional expansion of `mg11CycleIdle`. -/
theorem mg11CycleIdle_def (c : MG11Cycle) : mg11CycleIdle c = c.1 := by rfl

/-- Busy period duration $B = \sum_{m=0}^{K} \min(S_m, E_m)$ of a renewal cycle `c : MG11Cycle`,
where $K = \mathrm{mg11PreemptionCount}(c.2)$. -/
@[nolint defsWithUnderscore]
noncomputable def mg11CycleBusy (c : MG11Cycle) : ℝ :=
  ∑ m ∈ Finset.range (mg11PreemptionCount c.2 + 1), mg11AttemptDuration (c.2 m)

/-- Definitional expansion of `mg11CycleBusy`. -/
theorem mg11CycleBusy_def (c : MG11Cycle) :
    mg11CycleBusy c =
      ∑ m ∈ Finset.range (mg11PreemptionCount c.2 + 1), mg11AttemptDuration (c.2 m) := by rfl

/-- System time $T = S_K$ of the delivered packet completing the renewal cycle `c : MG11Cycle`. -/
@[nolint defsWithUnderscore]
noncomputable def mg11CycleSystemTime (c : MG11Cycle) : ℝ :=
  (c.2 (mg11PreemptionCount c.2)).1

/-- Definitional expansion of `mg11CycleSystemTime`. -/
theorem mg11CycleSystemTime_def (c : MG11Cycle) :
    mg11CycleSystemTime c = (c.2 (mg11PreemptionCount c.2)).1 := by rfl

/-- Interdeparture time $Y = I + B$ of a renewal cycle `c : MG11Cycle`. -/
@[nolint defsWithUnderscore]
noncomputable def mg11CycleInterdeparture (c : MG11Cycle) : ℝ :=
  mg11CycleIdle c + mg11CycleBusy c

/-- Definitional expansion of `mg11CycleInterdeparture`. -/
theorem mg11CycleInterdeparture_def (c : MG11Cycle) :
    mg11CycleInterdeparture c = mg11CycleIdle c + mg11CycleBusy c := by rfl

/-- `mg11AttemptDuration` is measurable. -/
theorem measurable_mg11AttemptDuration : Measurable mg11AttemptDuration :=
  measurable_fst.min measurable_snd

/-- `mg11PreemptionCount` is measurable. -/
theorem measurable_mg11PreemptionCount : Measurable mg11PreemptionCount :=
  measurable_sInf_nat_set fun m ↦
    measurableSet_le (measurable_fst.comp (measurable_pi_apply m))
      (measurable_snd.comp (measurable_pi_apply m))

/-- `mg11CycleIdle` is measurable. -/
theorem measurable_mg11CycleIdle : Measurable mg11CycleIdle := measurable_fst

/-- `mg11CycleBusy` is measurable. -/
theorem measurable_mg11CycleBusy : Measurable mg11CycleBusy :=
  (measurable_finset_range_sum measurable_mg11PreemptionCount fun m ↦
    measurable_mg11AttemptDuration.comp (measurable_pi_apply m)).comp measurable_snd

/-- `mg11CycleSystemTime` is measurable. -/
theorem measurable_mg11CycleSystemTime : Measurable mg11CycleSystemTime :=
  (measurable_pi_eval_at measurable_mg11PreemptionCount fun m ↦
    measurable_fst.comp (measurable_pi_apply m)).comp measurable_snd

/-- `mg11CycleInterdeparture` is measurable. -/
theorem measurable_mg11CycleInterdeparture : Measurable mg11CycleInterdeparture :=
  measurable_mg11CycleIdle.add measurable_mg11CycleBusy

/-! ### Section 2: Raw Marked-Poisson-Stream Pushforward Coupling -/

private lemma map_prod_snd_eq {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] (μ : Measure α) [IsProbabilityMeasure μ]
    (η : Measure β) [IsProbabilityMeasure η] {f : β → γ} (hf : Measurable f) :
    (μ.prod η).map (fun p : α × β ↦ (p.1, f p.2)) = μ.prod (η.map f) := by
  have : IsProbabilityMeasure (η.map f) :=
    ⟨by rw [Measure.map_apply hf MeasurableSet.univ, preimage_univ, measure_univ]⟩
  have hmeas : Measurable (fun p : α × β ↦ (p.1, f p.2)) :=
    measurable_fst.prodMk (hf.comp measurable_snd)
  symm
  refine Measure.prod_eq fun s t hs ht ↦ ?_
  rw [Measure.map_apply hmeas (hs.prod ht)]
  have hpre : (fun p : α × β ↦ (p.1, f p.2)) ⁻¹' (s ×ˢ t) = s ×ˢ (f ⁻¹' t) := by ext p; simp
  rw [hpre, Measure.prod_prod, Measure.map_apply hf ht]

/-- Raw joint distribution $\nu \otimes \mathrm{mg11PreemptStreamLaw}(\lambda, \theta)$ of a
service attempt pairing a service requirement $S$ with the unthinned marked Poisson arrival
stream. -/
@[nolint defsWithUnderscore]
noncomputable def mg11RawAttemptLaw (ν : Measure ℝ) (lam theta : ℝ) :
    Measure (ℝ × (ℕ → ℝ × Bool)) :=
  ν.prod (mg11PreemptStreamLaw lam theta)

/-- Definitional expansion of `mg11RawAttemptLaw`. -/
theorem mg11RawAttemptLaw_def (ν : Measure ℝ) (lam theta : ℝ) :
    mg11RawAttemptLaw ν lam theta = ν.prod (mg11PreemptStreamLaw lam theta) := by rfl

/-- Thinning projection mapping a raw attempt $(S, u)$ to the effective attempt
$(S, \mathrm{mg11ThinnedClock}(u))$. -/
@[nolint defsWithUnderscore]
def mg11ThinAttempt (x : ℝ × (ℕ → ℝ × Bool)) : MG11Attempt :=
  (x.1, mg11ThinnedClock x.2)

/-- Definitional expansion of `mg11ThinAttempt`. -/
theorem mg11ThinAttempt_def (x : ℝ × (ℕ → ℝ × Bool)) :
    mg11ThinAttempt x = (x.1, mg11ThinnedClock x.2) := by rfl

/-- `mg11ThinAttempt` is measurable. -/
theorem measurable_mg11ThinAttempt : Measurable mg11ThinAttempt :=
  measurable_fst.prodMk (measurable_mg11ThinnedClock.comp measurable_snd)

/-- Pushing the raw marked-Poisson attempt law `mg11RawAttemptLaw ν lam theta` forward through
`mg11ThinAttempt` recovers the thinned single-attempt law `mg11AttemptLaw ν lam theta`. -/
theorem map_mg11RawAttemptLaw_eq_mg11AttemptLaw (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {lam theta : ℝ} (hlam : 0 < lam) (ht0 : 0 < theta) (ht1 : theta ≤ 1) :
    (mg11RawAttemptLaw ν lam theta).map mg11ThinAttempt = mg11AttemptLaw ν lam theta := by
  have : IsProbabilityMeasure (mg11PreemptStreamLaw lam theta) :=
    isProbabilityMeasure_mg11PreemptStreamLaw hlam ht0.le ht1
  rw [mg11RawAttemptLaw_def, mg11AttemptLaw_def,
    ← (hasLaw_mg11ThinnedClock_expMeasure hlam ht0 ht1).map_eq]
  exact map_prod_snd_eq ν (mg11PreemptStreamLaw lam theta) measurable_mg11ThinnedClock

/-- Product law on `ℕ → ℝ × (ℕ → ℝ × Bool)` of an i.i.d. sequence of raw marked-Poisson service
attempts during a busy period. -/
@[nolint defsWithUnderscore]
noncomputable def mg11RawBusyLaw (ν : Measure ℝ) (lam theta : ℝ) :
    Measure (ℕ → ℝ × (ℕ → ℝ × Bool)) :=
  Measure.infinitePi (fun _ ↦ mg11RawAttemptLaw ν lam theta)

/-- Definitional expansion of `mg11RawBusyLaw`. -/
theorem mg11RawBusyLaw_def (ν : Measure ℝ) (lam theta : ℝ) :
    mg11RawBusyLaw ν lam theta = Measure.infinitePi (fun _ ↦ mg11RawAttemptLaw ν lam theta) := by
  rfl

/-- Joint probability measure $\mathrm{Exp}(\lambda) \otimes \mathrm{mg11RawBusyLaw}$ of a single
raw M/G/1/1 renewal cycle before thinning each attempt's marked Poisson preemption stream. -/
@[nolint defsWithUnderscore]
noncomputable def mg11RawCycleLaw (ν : Measure ℝ) (lam theta : ℝ) :
    Measure (ℝ × (ℕ → ℝ × (ℕ → ℝ × Bool))) :=
  (expMeasure lam).prod (mg11RawBusyLaw ν lam theta)

/-- Definitional expansion of `mg11RawCycleLaw`. -/
theorem mg11RawCycleLaw_def (ν : Measure ℝ) (lam theta : ℝ) :
    mg11RawCycleLaw ν lam theta = (expMeasure lam).prod (mg11RawBusyLaw ν lam theta) := by rfl

/-- Pushing the raw marked-Poisson renewal cycle law `mg11RawCycleLaw ν lam theta` forward by
thinning every attempt's preemption stream recovers `mg11CycleLaw ν lam theta`. -/
theorem map_mg11RawCycleLaw_eq_mg11CycleLaw (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {lam theta : ℝ} (hlam : 0 < lam) (ht0 : 0 < theta) (ht1 : theta ≤ 1) :
    (mg11RawCycleLaw ν lam theta).map
      (fun c : ℝ × (ℕ → ℝ × (ℕ → ℝ × Bool)) ↦ (c.1, fun m ↦ mg11ThinAttempt (c.2 m))) =
      mg11CycleLaw ν lam theta := by
  have : IsProbabilityMeasure (expMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  have : IsProbabilityMeasure (mg11PreemptStreamLaw lam theta) :=
    isProbabilityMeasure_mg11PreemptStreamLaw hlam ht0.le ht1
  have : IsProbabilityMeasure (mg11RawAttemptLaw ν lam theta) := by
    rw [mg11RawAttemptLaw_def]; infer_instance
  have : IsProbabilityMeasure (mg11RawBusyLaw ν lam theta) := by
    rw [mg11RawBusyLaw_def]; infer_instance
  let thinBusy : (ℕ → ℝ × (ℕ → ℝ × Bool)) → (ℕ → MG11Attempt) :=
    fun seq m ↦ mg11ThinAttempt (seq m)
  have hmeas_thinBusy : Measurable thinBusy :=
    Measurable.of_eval fun m ↦ measurable_mg11ThinAttempt.comp (measurable_pi_apply m)
  have hmap_busy : (mg11RawBusyLaw ν lam theta).map thinBusy = mg11BusyLaw ν lam theta := by
    rw [mg11RawBusyLaw_def, mg11BusyLaw_def]
    have hind : iIndepFun (fun m (seq : ℕ → ℝ × (ℕ → ℝ × Bool)) ↦ mg11ThinAttempt (seq m))
        (Measure.infinitePi fun _ : ℕ ↦ mg11RawAttemptLaw ν lam theta) :=
      (TauCeti.Probability.iIndepFun_eval_infinitePi _).comp
        (fun _ ↦ mg11ThinAttempt) (fun _ ↦ measurable_mg11ThinAttempt)
    refine (hind.map_fun_eq_infinitePi_map
      (fun m ↦ measurable_mg11ThinAttempt.comp (measurable_pi_apply m))).trans ?_
    congr 1
    funext m
    rw [← Measure.map_map measurable_mg11ThinAttempt (measurable_pi_apply m),
      Measure.infinitePi_map_eval, map_mg11RawAttemptLaw_eq_mg11AttemptLaw ν hlam ht0 ht1]
  rw [mg11RawCycleLaw_def, mg11CycleLaw_def, ← hmap_busy]
  exact map_prod_snd_eq (expMeasure lam) (mg11RawBusyLaw ν lam theta) hmeas_thinBusy

/-! ### Section 3: Single-Attempt Completion Probability and Moments -/

private lemma measure_Ici_expMeasure_eq_Ioi (s x : ℝ) :
    expMeasure s (Ici x) = expMeasure s (Ioi x) := by
  have hIci : Ici x = {x} ∪ Ioi x := by ext y; simp [le_iff_eq_or_lt]
  have hnull : (expMeasure s) {x} = 0 :=
    TauCeti.Probability.nullSingletonClass_expMeasure s |>.measure_singleton x
  rw [hIci, measure_union (Set.disjoint_singleton_left.mpr (lt_irrefl x)) measurableSet_Ioi,
    hnull, zero_add]

private lemma integral_Ioi_expMeasure_density {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    (∫ y in Ioi x, s * Real.exp (-(s * y))) = Real.exp (-(s * x)) := by
  have : IsProbabilityMeasure (expMeasure s) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hs
  have h1 := TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hs
    ((Ioi x).indicator (fun _ : ℝ ↦ (1 : ℝ)))
  rw [integral_indicator_const (1 : ℝ) measurableSet_Ioi, smul_eq_mul, mul_one] at h1
  have hcongr : EqOn (fun y : ℝ ↦ (s * Real.exp (-(s * y))) • (Ioi x).indicator (fun _ ↦ (1 : ℝ)) y)
      ((Ioi x).indicator (fun y : ℝ ↦ s * Real.exp (-(s * y)))) (Ioi 0) := by
    intro y _; by_cases hy : y ∈ Ioi x <;> simp [hy]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Ioi_subset_Ioi hx)] at h1
  rw [← h1, TauCeti.Probability.measureReal_Ioi_expMeasure hs x, ite_eq_left hx]

private lemma integral_expMeasure_min_pow {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (k : ℕ) :
    ∫ y, min x y ^ k ∂expMeasure s =
      (∫ y in (0 : ℝ)..x, s * y ^ k * Real.exp (-(s * y))) + x ^ k * Real.exp (-(s * x)) := by
  have : IsProbabilityMeasure (expMeasure s) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hs
  have hint_min : Integrable (fun y : ℝ ↦ min x y ^ k) (expMeasure s) := by
    refine Integrable.mono'
      ((TauCeti.Probability.integrable_pow_expMeasure hs k).add (integrable_const (x ^ k)))
      ((measurable_const.min measurable_id).pow_const k).aestronglyMeasurable ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure s] with y hy
    rw [Real.norm_of_nonneg (pow_nonneg (le_min hx hy.le) k)]
    simp only [Pi.add_apply]
    rcases le_total x y with hxy | hyx
    · rw [min_eq_left hxy]; linarith [pow_nonneg hy.le k]
    · rw [min_eq_right hyx]; linarith [pow_nonneg hx k]
  have hion := (TauCeti.Probability.integrable_expMeasure_iff_integrableOn_Ioi hs
    (fun y : ℝ ↦ min x y ^ k)).mp hint_min
  rw [TauCeti.Probability.integral_expMeasure_eq_integral_Ioi hs, ← Ioc_union_Ioi_eq_Ioi hx,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hion.mono_set (Ioc_union_Ioi_eq_Ioi hx ▸ subset_union_left))
      (hion.mono_set (Ioc_union_Ioi_eq_Ioi hx ▸ subset_union_right))]
  congr 1
  · rw [← intervalIntegral.integral_of_le hx]
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [uIcc_of_le hx] at hy
    simp only [min_eq_right hy.2, smul_eq_mul]; ring
  · have hcongr : EqOn (fun y : ℝ ↦ (s * Real.exp (-(s * y))) • min x y ^ k)
        (fun y : ℝ ↦ x ^ k * (s * Real.exp (-(s * y)))) (Ioi x) := by
      intro y hy; dsimp only; rw [min_eq_left hy.le, smul_eq_mul]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
      integral_Ioi_expMeasure_density hs hx]

private lemma integral_expMeasure_min {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    ∫ y, min x y ∂expMeasure s = (1 - Real.exp (-s * x)) / s := by
  have hpow := integral_expMeasure_min_pow hs hx 1
  simp only [pow_one] at hpow
  rw [hpow]
  let F : ℝ → ℝ := fun y ↦ -(y + s⁻¹) * Real.exp (-(s * y))
  have hF : ∀ y ∈ uIcc (0 : ℝ) x, HasDerivAt F (s * y * Real.exp (-(s * y))) y := by
    intro y _
    refine ((((hasDerivAt_id y).add_const s⁻¹).neg).mul
      ((hasDerivAt_id y |>.const_mul s |>.neg).exp)).congr_deriv ?_
    simp only [Pi.neg_apply, id_eq]
    have hs0 : s ≠ 0 := hs.ne'
    field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) 0 x)]
  simp only [F, zero_add, mul_zero, neg_zero, Real.exp_zero, mul_one]
  have hs0 : s ≠ 0 := hs.ne'
  field_simp; ring

private lemma integral_expMeasure_min_sq {s x : ℝ} (hs : 0 < s) (hx : 0 ≤ x) :
    ∫ y, min x y ^ 2 ∂expMeasure s =
      2 * (1 - Real.exp (-s * x) - s * x * Real.exp (-s * x)) / s ^ 2 := by
  rw [integral_expMeasure_min_pow hs hx 2]
  let F : ℝ → ℝ := fun y ↦ -(y ^ 2 + 2 * s⁻¹ * y + 2 * s⁻¹ ^ 2) * Real.exp (-(s * y))
  have hF : ∀ y ∈ uIcc (0 : ℝ) x, HasDerivAt F (s * y ^ 2 * Real.exp (-(s * y))) y := by
    intro y _
    have hpoly : HasDerivAt (fun z : ℝ ↦ -(z ^ 2 + 2 * s⁻¹ * z + 2 * s⁻¹ ^ 2))
        (-(2 * y + 2 * s⁻¹)) y := by
      refine ((((hasDerivAt_pow 2 y).add ((hasDerivAt_id y).const_mul (2 * s⁻¹))).add_const
        (2 * s⁻¹ ^ 2)).neg).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
    refine (hpoly.mul ((hasDerivAt_id y |>.const_mul s |>.neg).exp)).congr_deriv ?_
    simp only [Pi.neg_apply, id_eq]
    have hs0 : s ≠ 0 := hs.ne'
    field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    (Continuous.intervalIntegrable (by fun_prop) 0 x)]
  simp only [F, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
    zero_add, neg_zero, Real.exp_zero, mul_one]
  have hs0 : s ≠ 0 := hs.ne'
  field_simp; ring

private lemma ae_mg11AttemptLaw_good (ν : Measure ℝ)
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    ∀ᵐ a ∂mg11AttemptLaw ν lam theta, 0 ≤ a.1 ∧ 0 < a.2 := by
  have : IsProbabilityMeasure (expMeasure (lam * theta)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (mul_pos hlam htheta)
  rw [mg11AttemptLaw_def]
  exact (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hν).and
    (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
      (TauCeti.Probability.ae_pos_expMeasure (lam * theta)))

private lemma integrable_mg11Attempt_snd_pow (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) (k : ℕ) :
    Integrable (fun a : MG11Attempt ↦ a.2 ^ k) (mg11AttemptLaw ν lam theta) := by
  have hs : 0 < lam * theta := mul_pos hlam htheta
  have : IsProbabilityMeasure (expMeasure (lam * theta)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hs
  rw [mg11AttemptLaw_def]
  exact (TauCeti.Probability.integrable_pow_expMeasure hs k).comp_snd (μ := ν)

private lemma integrable_mg11AttemptDuration (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    Integrable mg11AttemptDuration (mg11AttemptLaw ν lam theta) := by
  refine (by simpa using integrable_mg11Attempt_snd_pow ν hlam htheta 1 :
      Integrable (fun a : MG11Attempt ↦ a.2) _).mono'
    measurable_mg11AttemptDuration.aestronglyMeasurable ?_
  filter_upwards [ae_mg11AttemptLaw_good ν hν hlam htheta] with a ⟨hx, hy⟩
  rw [mg11AttemptDuration_def, Real.norm_of_nonneg (le_min hx hy.le)]
  exact min_le_right a.1 a.2

private lemma integrable_mg11Attempt_completed_service (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    Integrable (fun a : MG11Attempt ↦ if a.1 ≤ a.2 then a.1 else 0)
      (mg11AttemptLaw ν lam theta) := by
  refine (by simpa using integrable_mg11Attempt_snd_pow ν hlam htheta 1 :
      Integrable (fun a : MG11Attempt ↦ a.2) _).mono'
    (Measurable.ite (measurableSet_le measurable_fst measurable_snd)
      measurable_fst measurable_const).aestronglyMeasurable ?_
  filter_upwards [ae_mg11AttemptLaw_good ν hν hlam htheta] with a ⟨hx, hy⟩
  split_ifs with hle
  · rw [Real.norm_of_nonneg hx]; exact hle
  · simp [hy.le]

/-- Integrability of the squared single-attempt duration `fun a ↦ mg11AttemptDuration a ^ 2` under
`mg11AttemptLaw ν lam theta`. -/
theorem integrable_mg11AttemptDuration_sq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    Integrable (fun a : MG11Attempt ↦ mg11AttemptDuration a ^ 2) (mg11AttemptLaw ν lam theta) := by
  refine (integrable_mg11Attempt_snd_pow ν hlam htheta 2).mono'
    (measurable_mg11AttemptDuration.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [ae_mg11AttemptLaw_good ν hν hlam htheta] with a ⟨hx, hy⟩
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (le_min hx hy.le) (min_le_right a.1 a.2) 2

/-- The probability that a single service attempt
$(S, E) \sim \nu \otimes \mathrm{Exp}(\lambda\theta)$ completes without preemption ($S \le E$)
equals the service-time Laplace transform $L_S(\lambda\theta)$. -/
theorem measureReal_mg11Attempt_complete (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    (mg11AttemptLaw ν lam theta).real {a : MG11Attempt | a.1 ≤ a.2} =
      serviceLaplace ν (lam * theta) := by
  have hs : 0 < lam * theta := mul_pos hlam htheta
  have : IsProbabilityMeasure (expMeasure (lam * theta)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hs
  rw [mg11AttemptLaw_def, Measure.real,
    Measure.prod_apply (measurableSet_le measurable_fst measurable_snd)]
  have hsec : ∀ x : ℝ, expMeasure (lam * theta) (Prod.mk x ⁻¹' {a : MG11Attempt | a.1 ≤ a.2}) =
      ENNReal.ofReal ((expMeasure (lam * theta)).real (Ioi x)) := fun x ↦ by
    have hpre : Prod.mk x ⁻¹' {a : MG11Attempt | a.1 ≤ a.2} = Ici x := by ext y; simp
    rw [hpre, measure_Ici_expMeasure_eq_Ioi,
      TauCeti.Probability.measure_Ioi_expMeasure hs x,
      TauCeti.Probability.measureReal_Ioi_expMeasure hs x]
  have hint_s : Integrable (fun x : ℝ ↦ (expMeasure (lam * theta)).real (Ioi x)) ν := by
    refine Integrable.of_bound (Measurable.aestronglyMeasurable ?_) 1 (ae_of_all _ fun x ↦ ?_)
    · rw [show (fun x : ℝ ↦ (expMeasure (lam * theta)).real (Ioi x)) =
          fun x ↦ if 0 ≤ x then Real.exp (-(lam * theta * x)) else 1 from
        funext (TauCeti.Probability.measureReal_Ioi_expMeasure hs)]
      exact Measurable.ite measurableSet_Ici
        (Real.continuous_exp.measurable.comp (measurable_const.mul measurable_id).neg)
        measurable_const
    · rw [Real.norm_of_nonneg measureReal_nonneg]
      exact (measureReal_mono (subset_univ _) (measure_ne_top _ _)).trans probReal_univ.le
  simp_rw [hsec]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_s (ae_of_all _ fun _ ↦ measureReal_nonneg),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ measureReal_nonneg)]
  exact integral_measureReal_Ioi_expMeasure_eq_serviceLaplace ν hν hs

/-- The probability that a single service attempt is preempted ($E < S$) equals
$1 - L_S(\lambda\theta)$. -/
theorem measureReal_mg11Attempt_preempt (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    (mg11AttemptLaw ν lam theta).real {a : MG11Attempt | a.2 < a.1} =
      1 - serviceLaplace ν (lam * theta) := by
  have : IsProbabilityMeasure (mg11AttemptLaw ν lam theta) :=
    isProbabilityMeasure_mg11AttemptLaw ν hlam htheta
  have hcompl : {a : MG11Attempt | a.2 < a.1} = {a : MG11Attempt | a.1 ≤ a.2}ᶜ := by
    ext a; simp [not_le]
  rw [hcompl, Measure.real,
    measure_compl (measurableSet_le measurable_fst measurable_snd) (measure_ne_top _ _),
    measure_univ, ENNReal.toReal_sub_of_le prob_le_one (by simp), ENNReal.toReal_one,
    ← Measure.real, measureReal_mg11Attempt_complete ν hν hlam htheta]

/-- Expected duration $\mathbb{E}[\min(S, E)] = \frac{1 - L_S(\lambda\theta)}{\lambda\theta}$
of a single M/G/1/1 service attempt. -/
theorem integral_mg11AttemptDuration (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    ∫ a, mg11AttemptDuration a ∂mg11AttemptLaw ν lam theta =
      (1 - serviceLaplace ν (lam * theta)) / (lam * theta) := by
  have hs : 0 < lam * theta := mul_pos hlam htheta
  have : IsProbabilityMeasure (expMeasure (lam * theta)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hs
  have hint := integrable_mg11AttemptDuration ν hν hlam htheta
  rw [mg11AttemptLaw_def] at hint ⊢
  rw [integral_prod mg11AttemptDuration hint]
  simp_rw [mg11AttemptDuration_def]
  rw [integral_congr_ae (hν.mono fun x hx ↦ integral_expMeasure_min hs hx),
    integral_div, integral_sub (integrable_const 1)
      (integrable_exp_neg_mul_of_ae_nonneg ν hν hs.le)]
  simp [serviceLaplace_def]

/-- Second moment $\mathbb{E}[\min(S, E)^2] = \frac{2(1 - L_S(\lambda\theta) -
\lambda\theta L'_S(\lambda\theta))}{(\lambda\theta)^2}$ of a single M/G/1/1 service attempt. -/
theorem integral_mg11AttemptDuration_sq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    ∫ a, mg11AttemptDuration a ^ 2 ∂mg11AttemptLaw ν lam theta =
      2 * (1 - serviceLaplace ν (lam * theta) -
        lam * theta * serviceWeightedLaplace ν (lam * theta)) / (lam * theta) ^ 2 := by
  have hs : 0 < lam * theta := mul_pos hlam htheta
  have : IsProbabilityMeasure (expMeasure (lam * theta)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hs
  have hint := integrable_mg11AttemptDuration_sq ν hν hlam htheta
  rw [mg11AttemptLaw_def] at hint ⊢
  rw [integral_prod (fun a : MG11Attempt ↦ mg11AttemptDuration a ^ 2) hint]
  simp_rw [mg11AttemptDuration_def]
  rw [integral_congr_ae (hν.mono fun x hx ↦ integral_expMeasure_min_sq hs hx),
    integral_div, integral_const_mul]
  have hi1 : Integrable (fun _ : ℝ ↦ (1 : ℝ)) ν := integrable_const 1
  have hi2 := integrable_exp_neg_mul_of_ae_nonneg ν hν hs.le
  have hi12 : Integrable (fun x : ℝ ↦ 1 - Real.exp (-(lam * theta) * x)) ν := hi1.sub hi2
  have hmul : (fun x : ℝ ↦ (lam * theta) * x * Real.exp (-(lam * theta) * x)) =
      fun x : ℝ ↦ (lam * theta) * (x * Real.exp (-(lam * theta) * x)) := by ext x; ring
  have hi3 : Integrable (fun x : ℝ ↦ (lam * theta) * x * Real.exp (-(lam * theta) * x)) ν := by
    rw [hmul]; exact (integrable_mul_exp_neg_mul_of_ae_nonneg ν hν hs).const_mul (lam * theta)
  rw [integral_sub hi12 hi3, integral_sub hi1 hi2, hmul, integral_const_mul,
    serviceWeightedLaplace_def]
  simp [serviceLaplace_def]

/-- Expected completed service contribution $\mathbb{E}[S \mathbf{1}_{\{S \le E\}}] =
L'_S(\lambda\theta)$ of a single M/G/1/1 service attempt. -/
theorem integral_mg11Attempt_completed_service (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    ∫ a, (if a.1 ≤ a.2 then a.1 else 0) ∂mg11AttemptLaw ν lam theta =
      serviceWeightedLaplace ν (lam * theta) := by
  have hs : 0 < lam * theta := mul_pos hlam htheta
  have : IsProbabilityMeasure (expMeasure (lam * theta)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hs
  have hint := integrable_mg11Attempt_completed_service ν hν hlam htheta
  rw [mg11AttemptLaw_def] at hint ⊢
  rw [integral_prod (fun a : MG11Attempt ↦ if a.1 ≤ a.2 then a.1 else 0) hint]
  have hcongr : (fun x : ℝ ↦ ∫ y : ℝ, (if x ≤ y then x else 0) ∂expMeasure (lam * theta)) =ᵐ[ν]
      (fun x : ℝ ↦ x * Real.exp (-(lam * theta) * x)) := by
    filter_upwards [hν] with x hx
    rw [show (fun y : ℝ ↦ if x ≤ y then x else 0) = (Ici x).indicator (fun _ ↦ x) from
        funext fun y ↦ by simp [Set.indicator],
      integral_indicator measurableSet_Ici, setIntegral_const, smul_eq_mul, mul_comm,
      Measure.real, measure_Ici_expMeasure_eq_Ioi, ← Measure.real,
      TauCeti.Probability.measureReal_Ioi_expMeasure hs x, ite_eq_left hx]
    ring_nf
  rw [integral_congr_ae hcongr, serviceWeightedLaplace_def]

/-- Expected preempted service time $\mathbb{E}[E \mathbf{1}_{\{E < S\}}] =
\frac{1 - L_S(\lambda\theta)}{\lambda\theta} - L'_S(\lambda\theta)$ of a single M/G/1/1
service attempt. -/
theorem integral_mg11Attempt_preempted_time (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    ∫ a, (if a.2 < a.1 then a.2 else 0) ∂mg11AttemptLaw ν lam theta =
      (1 - serviceLaplace ν (lam * theta)) / (lam * theta) -
        serviceWeightedLaplace ν (lam * theta) := by
  have hsplit : (fun a : MG11Attempt ↦ if a.2 < a.1 then a.2 else 0) =
      fun a : MG11Attempt ↦ mg11AttemptDuration a - (if a.1 ≤ a.2 then a.1 else 0) := by
    ext a; by_cases hle : a.1 ≤ a.2
    · simp [mg11AttemptDuration_def, hle, not_lt.mpr hle]
    · simp [mg11AttemptDuration_def, hle, not_le.mp hle, (not_le.mp hle).le]
  rw [hsplit, integral_sub (integrable_mg11AttemptDuration ν hν hlam htheta)
      (integrable_mg11Attempt_completed_service ν hν hlam htheta),
    integral_mg11AttemptDuration ν hν hlam htheta,
    integral_mg11Attempt_completed_service ν hν hlam htheta]

/-! ### Section 4: Busy-Period Completion Events and Cycle Almost-Sure Properties -/

/-- Event that attempt `n` is the first completed attempt ($S_n \le E_n$) and all preceding
attempts $k < n$ are preempted ($E_k < S_k$). -/
@[nolint defsWithUnderscore]
def busyCompleteEvent (n : ℕ) : Set (ℕ → MG11Attempt) :=
  {seq | (seq n).1 ≤ (seq n).2 ∧ ∀ k < n, (seq k).2 < (seq k).1}

/-- Definitional expansion of `busyCompleteEvent`. -/
theorem busyCompleteEvent_def (n : ℕ) :
    busyCompleteEvent n = {seq | (seq n).1 ≤ (seq n).2 ∧ ∀ k < n, (seq k).2 < (seq k).1} := by rfl

/-- Membership characterization for `busyCompleteEvent`. -/
@[simp] theorem mem_busyCompleteEvent_iff {n : ℕ} {seq : ℕ → MG11Attempt} :
    seq ∈ busyCompleteEvent n ↔ (seq n).1 ≤ (seq n).2 ∧ ∀ k < n, (seq k).2 < (seq k).1 := by rfl

/-- `busyCompleteEvent n` is a measurable set. -/
theorem measurableSet_busyCompleteEvent (n : ℕ) : MeasurableSet (busyCompleteEvent n) := by
  rw [show busyCompleteEvent n = {seq : ℕ → MG11Attempt | (seq n).1 ≤ (seq n).2} ∩
      ⋂ k ∈ Finset.range n, {seq : ℕ → MG11Attempt | (seq k).2 < (seq k).1} from
    Set.ext fun seq ↦ by simp [Finset.mem_range]]
  exact (measurableSet_le (measurable_fst.comp (measurable_pi_apply n))
      (measurable_snd.comp (measurable_pi_apply n))).inter
    (Finset.measurableSet_biInter _ fun k _ ↦
      measurableSet_lt (measurable_snd.comp (measurable_pi_apply k))
        (measurable_fst.comp (measurable_pi_apply k)))

/-- The events `busyCompleteEvent n` are pairwise disjoint across `n : ℕ`. -/
theorem pairwise_disjoint_busyCompleteEvent : Pairwise (Disjoint on busyCompleteEvent) := by
  intro m n hmn
  rw [Function.onFun, Set.disjoint_left]
  intro seq hsm hsn
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · linarith [hsm.1, hsn.2 m hlt]
  · linarith [hsn.1, hsm.2 n hgt]

/-- On `busyCompleteEvent n`, the preemption count `mg11PreemptionCount seq` equals `n`. -/
theorem mg11PreemptionCount_eq_of_busyCompleteEvent {seq : ℕ → MG11Attempt} {n : ℕ}
    (hseq : seq ∈ busyCompleteEvent n) : mg11PreemptionCount seq = n := by
  rw [mg11PreemptionCount_def]
  refine le_antisymm (Nat.sInf_le hseq.1) (le_csInf ⟨n, hseq.1⟩ fun m hm ↦ ?_)
  by_contra hlt; push Not at hlt
  linarith [hseq.2 m hlt, show (seq m).1 ≤ (seq m).2 from hm]

/-- Under `mg11BusyLaw ν lam theta`, a service attempt almost surely completes in finite time. -/
theorem measure_compl_iUnion_busyCompleteEvent_eq_zero (ν : Measure ℝ)
    [IsProbabilityMeasure ν] (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ}
    (hlam : 0 < lam) (htheta : 0 < theta) :
    (mg11BusyLaw ν lam theta) (⋃ n : ℕ, busyCompleteEvent n)ᶜ = 0 := by
  have hs : 0 < lam * theta := mul_pos hlam htheta
  have : IsProbabilityMeasure (mg11AttemptLaw ν lam theta) :=
    isProbabilityMeasure_mg11AttemptLaw ν hlam htheta
  have : IsProbabilityMeasure (mg11BusyLaw ν lam theta) :=
    isProbabilityMeasure_mg11BusyLaw ν hlam htheta
  have hindep : iIndepFun (fun m (seq : ℕ → MG11Attempt) ↦ seq m) (mg11BusyLaw ν lam theta) := by
    rw [mg11BusyLaw_def]; exact TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hsub_all : (⋃ n : ℕ, busyCompleteEvent n)ᶜ ⊆
      ⋂ m : ℕ, (fun seq : ℕ → MG11Attempt ↦ seq m) ⁻¹' {a : MG11Attempt | a.2 < a.1} := by
    intro seq hseq
    simp only [mem_compl_iff, mem_iUnion, not_exists, mem_iInter, mem_preimage,
      mem_ofPred_eq] at hseq ⊢
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      by_cases hle : (seq m).1 ≤ (seq m).2
      · exfalso; exact hseq m ⟨hle, fun k hk ↦ ih k hk⟩
      · exact not_le.mp hle
  refine measure_mono_null hsub_all
    (measure_iInter_preimage_eq_zero_of_iIndepFun hindep
      (measurableSet_lt measurable_snd measurable_fst)
      (sub_nonneg.mpr (serviceLaplace_le_one ν hν hs.le))
      (sub_lt_self 1 (serviceLaplace_pos ν hν hs.le)) fun m ↦ ?_)
  rw [mg11BusyLaw_def, ← Measure.map_apply (measurable_pi_apply m)
    (measurableSet_lt measurable_snd measurable_fst),
    Measure.infinitePi_map_eval, ← ofReal_measureReal,
    measureReal_mg11Attempt_preempt ν hν hlam htheta]

/-- Almost every busy-period sequence under `mg11BusyLaw ν lam theta` has nonnegative service times,
strictly positive preemption clocks, and completes at some finite index `n`. -/
theorem ae_mg11BusyLaw_good (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    ∀ᵐ seq ∂mg11BusyLaw ν lam theta,
      (∀ m : ℕ, 0 ≤ (seq m).1 ∧ 0 < (seq m).2) ∧ (∃ n : ℕ, seq ∈ busyCompleteEvent n) := by
  have : IsProbabilityMeasure (mg11AttemptLaw ν lam theta) :=
    isProbabilityMeasure_mg11AttemptLaw ν hlam htheta
  have hae_coord : ∀ m : ℕ, ∀ᵐ seq ∂mg11BusyLaw ν lam theta, 0 ≤ (seq m).1 ∧ 0 < (seq m).2 := by
    intro m
    have hmap : (mg11BusyLaw ν lam theta).map (fun seq : ℕ → MG11Attempt ↦ seq m) =
        mg11AttemptLaw ν lam theta := by
      rw [mg11BusyLaw_def]; exact Measure.infinitePi_map_eval _ m
    have hae_att := ae_mg11AttemptLaw_good ν hν hlam htheta
    rw [← hmap] at hae_att
    exact ae_of_ae_map (measurable_pi_apply m).aemeasurable hae_att
  have hae_ev : ∀ᵐ seq ∂mg11BusyLaw ν lam theta, ∃ n : ℕ, seq ∈ busyCompleteEvent n := by
    rw [ae_iff]
    convert measure_compl_iUnion_busyCompleteEvent_eq_zero ν hν hlam htheta using 2
    ext seq; simp
  exact (ae_all_iff.mpr hae_coord).and hae_ev

private lemma ae_mg11CycleLaw_good (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    ∀ᵐ c ∂mg11CycleLaw ν lam theta,
      0 < c.1 ∧ (∀ m : ℕ, 0 ≤ (c.2 m).1 ∧ 0 < (c.2 m).2) ∧
        (∃ n : ℕ, c.2 ∈ busyCompleteEvent n) := by
  have : IsProbabilityMeasure (expMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  have : IsProbabilityMeasure (mg11BusyLaw ν lam theta) :=
    isProbabilityMeasure_mg11BusyLaw ν hlam htheta
  rw [mg11CycleLaw_def]
  exact (QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst (ν :=
    mg11BusyLaw ν lam theta))
    (TauCeti.Probability.ae_pos_expMeasure lam)).and
    (QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ := expMeasure lam))
      (ae_mg11BusyLaw_good ν hν hlam htheta))

/-- Under `mg11CycleLaw ν lam theta`, the delivered packet system time `mg11CycleSystemTime c` is
almost surely nonnegative. -/
theorem ae_nonneg_mg11CycleSystemTime (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    ∀ᵐ c ∂mg11CycleLaw ν lam theta, 0 ≤ mg11CycleSystemTime c := by
  filter_upwards [ae_mg11CycleLaw_good ν hν hlam htheta] with c ⟨_, hnonneg, _⟩
  rw [mg11CycleSystemTime_def]
  exact (hnonneg (mg11PreemptionCount c.2)).1

/-- Under `mg11CycleLaw ν lam theta`, the busy period duration `mg11CycleBusy c` is almost surely
nonnegative. -/
theorem ae_nonneg_mg11CycleBusy (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    ∀ᵐ c ∂mg11CycleLaw ν lam theta, 0 ≤ mg11CycleBusy c := by
  filter_upwards [ae_mg11CycleLaw_good ν hν hlam htheta] with c ⟨_, hnonneg, _⟩
  rw [mg11CycleBusy_def]
  exact Finset.sum_nonneg fun m _ ↦ le_min (hnonneg m).1 (hnonneg m).2.le

/-- Under `mg11CycleLaw ν lam theta`, the delivered packet system time never exceeds the busy
period duration (`mg11CycleSystemTime c ≤ mg11CycleBusy c`) almost surely. -/
theorem ae_systemTime_le_busy (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    ∀ᵐ c ∂mg11CycleLaw ν lam theta, mg11CycleSystemTime c ≤ mg11CycleBusy c := by
  filter_upwards [ae_mg11CycleLaw_good ν hν hlam htheta] with c ⟨_, hnonneg, n, hn⟩
  rw [mg11CycleSystemTime_def, mg11CycleBusy_def, mg11PreemptionCount_eq_of_busyCompleteEvent hn]
  have hterm : (c.2 n).1 = mg11AttemptDuration (c.2 n) := by
    rw [mg11AttemptDuration_def, min_eq_left hn.1]
  rw [hterm]
  exact Finset.single_le_sum (fun m _ ↦ le_min (hnonneg m).1 (hnonneg m).2.le)
    (Finset.mem_range.mpr (Nat.lt_succ_self n))

/-- Under `mg11CycleLaw ν lam theta`, the cycle interdeparture time `mg11CycleInterdeparture c`
is almost surely strictly positive. -/
theorem ae_pos_mg11CycleInterdeparture (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    ∀ᵐ c ∂mg11CycleLaw ν lam theta, 0 < mg11CycleInterdeparture c := by
  filter_upwards [ae_mg11CycleLaw_good ν hν hlam htheta,
    ae_nonneg_mg11CycleBusy ν hν hlam htheta] with c ⟨hi, _, _⟩ hb
  rw [mg11CycleInterdeparture_def, mg11CycleIdle_def]
  linarith

end Papers.arxiv_2608_01006
