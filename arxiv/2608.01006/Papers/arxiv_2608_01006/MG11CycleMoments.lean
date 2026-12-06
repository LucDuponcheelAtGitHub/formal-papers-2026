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

public import Papers.arxiv_2608_01006.MG11Cycle
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Exact Renewal-Cycle Moments and Stationary Average AoI for M/G/1/1

Exact first and second renewal-cycle moments on `mg11CycleLaw` for the M/G/1/1 queue with
probabilistic preemption from *Age Dispersion and Higher-Order AoI in Status Update Systems*
(arXiv:2608.01006v1), and their identity with `mg11MeanAoi`, under standard Lean axioms.

## Main declarations

* `integrable_mg11CycleSystemTime`, `integral_mg11CycleSystemTime`: system time $T$.
* `integrable_mg11CycleBusy`, `integral_mg11CycleBusy`, `integrable_mg11CycleBusy_sq`,
  `integral_mg11CycleBusy_sq`: first and second moments of the busy period $B$.
* `integrable_mg11CycleInterdeparture`, `integral_mg11CycleInterdeparture`,
  `integrable_mg11CycleInterdeparture_sq`, `integral_mg11CycleInterdeparture_sq`: first and second
  moments of the interdeparture time $Y = I + B$.
* `mg11Cycle_aoi_eq_mg11MeanAoi`: exact renewal-cycle derivation of `mg11MeanAoi`.

## Source correspondence

* Section II-B (`Age_Dispersion.tex:253-293`), Eq. (9) -> `integral_mg11CycleBusy`,
  `integral_mg11CycleInterdeparture`
* Section III, Theorem 1 (`Age_Dispersion.tex:462-473`), Eqs. (21)–(22) ->
  `integral_mg11CycleSystemTime`, `integral_mg11CycleBusy_sq`,
  `integral_mg11CycleInterdeparture_sq`, `mg11Cycle_aoi_eq_mg11MeanAoi`

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real Function
open scoped Topology ENNReal

namespace Papers.arxiv_2608_01006

/-! ### Busy-Period Coordinate Integrals and Completion-Event Factorizations -/

private lemma integrable_coord_snd_pow_busyLaw (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) (m k : ℕ) :
    Integrable (fun seq : ℕ → MG11Attempt ↦ (seq m).2 ^ k) (mg11BusyLaw ν lam theta) := by
  have hs : 0 < lam * theta := mul_pos hlam htheta
  have : IsProbabilityMeasure (expMeasure (lam * theta)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hs
  have : IsProbabilityMeasure (mg11AttemptLaw ν lam theta) :=
    isProbabilityMeasure_mg11AttemptLaw ν hlam htheta
  have hint_att : Integrable (fun a : MG11Attempt ↦ a.2 ^ k) (mg11AttemptLaw ν lam theta) := by
    rw [mg11AttemptLaw_def]
    exact (TauCeti.Probability.integrable_pow_expMeasure hs k).comp_snd (μ := ν)
  rw [← show (mg11BusyLaw ν lam theta).map (fun seq : ℕ → MG11Attempt ↦ seq m) =
      mg11AttemptLaw ν lam theta by rw [mg11BusyLaw_def]; exact Measure.infinitePi_map_eval _ m]
    at hint_att
  exact hint_att.comp_measurable (measurable_pi_apply m)

private lemma integrable_coord_snd_busyLaw (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) (m : ℕ) :
    Integrable (fun seq : ℕ → MG11Attempt ↦ (seq m).2) (mg11BusyLaw ν lam theta) := by
  simpa using integrable_coord_snd_pow_busyLaw ν hlam htheta m 1

private lemma ae_duration_bounds_busyLaw (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    ∀ᵐ seq ∂mg11BusyLaw ν lam theta,
      ∀ m : ℕ, 0 ≤ mg11AttemptDuration (seq m) ∧ mg11AttemptDuration (seq m) ≤ (seq m).2 :=
  (ae_mg11BusyLaw_good ν hν hlam htheta).mono fun seq ⟨hnonneg, _⟩ m ↦ by
    rw [mg11AttemptDuration_def]; exact ⟨le_min (hnonneg m).1 (hnonneg m).2.le, min_le_right _ _⟩

private lemma integral_ite_one_eq_measureReal {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {P : α → Prop} [DecidablePred P] (hP : MeasurableSet {a | P a}) :
    ∫ a : α, (if P a then (1 : ℝ) else 0) ∂μ = μ.real {a | P a} := by
  rw [show (fun a : α ↦ if P a then (1 : ℝ) else 0) = {a | P a}.indicator (fun _ ↦ (1 : ℝ)) from
      funext fun a ↦ by simp [Set.indicator],
    integral_indicator hP, setIntegral_const, smul_eq_mul, mul_one]

private lemma integral_ite_le_duration (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    ∫ a : MG11Attempt, (if a.1 ≤ a.2 then mg11AttemptDuration a else 0)
      ∂mg11AttemptLaw ν lam theta = serviceWeightedLaplace ν (lam * theta) := by
  rw [show (fun a : MG11Attempt ↦ if a.1 ≤ a.2 then mg11AttemptDuration a else 0) =
      fun a ↦ if a.1 ≤ a.2 then a.1 else 0 from
      funext fun a ↦ by split_ifs with hle <;> simp [mg11AttemptDuration_def, hle],
    integral_mg11Attempt_completed_service ν hν hlam htheta]

private lemma integral_ite_lt_duration (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    ∫ a : MG11Attempt, (if a.2 < a.1 then mg11AttemptDuration a else 0)
      ∂mg11AttemptLaw ν lam theta =
      (1 - serviceLaplace ν (lam * theta)) / (lam * theta) -
        serviceWeightedLaplace ν (lam * theta) := by
  rw [show (fun a : MG11Attempt ↦ if a.2 < a.1 then mg11AttemptDuration a else 0) =
      fun a ↦ if a.2 < a.1 then a.2 else 0 from
      funext fun a ↦ by split_ifs with hlt <;> [simp [mg11AttemptDuration_def, hlt.le]; rfl],
    integral_mg11Attempt_preempted_time ν hν hlam htheta]

private lemma integral_busyCompleteEvent_finset (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) (n : ℕ)
    {S : Finset ℕ} (hS : S ⊆ Finset.range n)
    {h : ℕ → MG11Attempt → ℝ} (hh : ∀ k, Measurable (h k)) :
    (∫ seq : ℕ → MG11Attempt,
      (busyCompleteEvent n).indicator (fun s ↦ (∏ k ∈ S, h k (s k)) * h n (s n)) seq
      ∂mg11BusyLaw ν lam theta) =
      (1 - serviceLaplace ν (lam * theta)) ^ (n - S.card) *
        (∏ k ∈ S, ∫ a : MG11Attempt, (if a.2 < a.1 then h k a else 0)
          ∂mg11AttemptLaw ν lam theta) *
        (∫ a : MG11Attempt, (if a.1 ≤ a.2 then h n a else 0) ∂mg11AttemptLaw ν lam theta) := by
  have : IsProbabilityMeasure (mg11AttemptLaw ν lam theta) :=
    isProbabilityMeasure_mg11AttemptLaw ν hlam htheta
  let g : ℕ → MG11Attempt → ℝ := fun k a ↦ if k = n ∨ k ∈ S then h k a else 1
  let f : ℕ → MG11Attempt → ℝ := fun k a ↦
    if k = n then (if a.1 ≤ a.2 then g n a else 0) else (if a.2 < a.1 then g k a else 0)
  have hprod : (busyCompleteEvent n).indicator
        (fun s : ℕ → MG11Attempt ↦ (∏ k ∈ S, h k (s k)) * h n (s n)) =
      fun seq : ℕ → MG11Attempt ↦ ∏ k ∈ Finset.range (n + 1), f k (seq k) := by
    ext seq; by_cases hn : seq ∈ busyCompleteEvent n
    · have hn' := mem_busyCompleteEvent_iff.mp hn
      rw [indicator_of_mem hn, Finset.prod_range_succ, ← Finset.prod_sdiff hS]
      have hout : ∏ k ∈ Finset.range n \ S, f k (seq k) = 1 := Finset.prod_eq_one fun k hk ↦ by
        rcases Finset.mem_sdiff.mp hk with ⟨hkn, hkS⟩
        have hlt := Finset.mem_range.mp hkn; simp [f, g, hlt.ne, hkS, hn'.2 k hlt]
      have hin : ∏ k ∈ S, f k (seq k) = ∏ k ∈ S, h k (seq k) := Finset.prod_congr rfl fun k hk ↦ by
        have hlt := Finset.mem_range.mp (hS hk); simp [f, g, hlt.ne, hk, hn'.2 k hlt]
      rw [hout, one_mul, hin]; simp [f, g, hn'.1]
    · rw [indicator_of_notMem hn]; symm; rw [Finset.prod_eq_zero_iff]
      by_cases hln : (seq n).1 ≤ (seq n).2
      · have ⟨k, hlt, hk⟩ : ∃ k < n, ¬ (seq k).2 < (seq k).1 := by
          by_contra hall; push Not at hall; exact hn (mem_busyCompleteEvent_iff.mpr ⟨hln, hall⟩)
        exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt hlt), by simp [f, hlt.ne, hk]⟩
      · exact ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), by simp [f, hln]⟩
  have hg_meas : ∀ k, Measurable (g k) := fun k ↦ by
    dsimp only [g]; split_ifs <;> [exact hh k; exact measurable_const]
  have hf_meas : ∀ k, Measurable (f k) := fun k ↦ by
    dsimp only [f]; split_ifs
    · exact Measurable.ite (measurableSet_le measurable_fst measurable_snd) (hg_meas n)
        measurable_const
    · exact Measurable.ite (measurableSet_lt measurable_snd measurable_fst) (hg_meas k)
        measurable_const
  rw [hprod, mg11BusyLaw_def, integral_finset_range_prod_infinitePi _ n hf_meas,
    Finset.prod_range_succ, ← Finset.prod_sdiff hS]
  have hout_int : (∏ k ∈ Finset.range n \ S, ∫ a : MG11Attempt, f k a ∂mg11AttemptLaw ν lam theta) =
      (1 - serviceLaplace ν (lam * theta)) ^ (n - S.card) := by
    have hcard : (Finset.range n \ S).card = n - S.card := by
      have hu := Finset.sum_sdiff hS (f := fun _ ↦ (1 : ℕ))
      simp at hu; omega
    have hterm : ∀ k ∈ Finset.range n \ S,
        (∫ a : MG11Attempt, f k a ∂mg11AttemptLaw ν lam theta) =
          1 - serviceLaplace ν (lam * theta) := fun k hk ↦ by
      rcases Finset.mem_sdiff.mp hk with ⟨hkn, hkS⟩
      simp only [f, g, (Finset.mem_range.mp hkn).ne, hkS, or_self, ↓reduceIte,
        integral_ite_one_eq_measureReal (measurableSet_lt measurable_snd measurable_fst),
        measureReal_mg11Attempt_preempt ν hν hlam htheta]
    rw [Finset.prod_congr rfl hterm, Finset.prod_const, hcard]
  have hin_int : (∏ k ∈ S, ∫ a : MG11Attempt, f k a ∂mg11AttemptLaw ν lam theta) =
      ∏ k ∈ S, ∫ a : MG11Attempt, (if a.2 < a.1 then h k a else 0) ∂mg11AttemptLaw ν lam theta :=
    Finset.prod_congr rfl fun k hk ↦ by simp [f, g, (Finset.mem_range.mp (hS hk)).ne, hk]
  rw [hout_int, hin_int]; simp [f, g]

private lemma integral_busyCompleteEvent_last (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) (n : ℕ)
    {h : MG11Attempt → ℝ} (hm : Measurable h) :
    (∫ seq : ℕ → MG11Attempt, (busyCompleteEvent n).indicator (fun s ↦ h (s n)) seq
      ∂mg11BusyLaw ν lam theta) =
      (1 - serviceLaplace ν (lam * theta)) ^ n *
        ∫ a : MG11Attempt, (if a.1 ≤ a.2 then h a else 0) ∂mg11AttemptLaw ν lam theta := by
  simpa using integral_busyCompleteEvent_finset ν hν hlam htheta n (Finset.empty_subset _)
    (h := fun _ ↦ h) (fun _ ↦ hm)

private lemma integral_busyCompleteEvent_prev (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) {m n : ℕ}
    (hmn : m < n) {h : MG11Attempt → ℝ} (hm : Measurable h) :
    (∫ seq : ℕ → MG11Attempt, (busyCompleteEvent n).indicator (fun s ↦ h (s m)) seq
      ∂mg11BusyLaw ν lam theta) =
      (1 - serviceLaplace ν (lam * theta)) ^ (n - 1) *
        (∫ a : MG11Attempt, (if a.2 < a.1 then h a else 0) ∂mg11AttemptLaw ν lam theta) *
        serviceLaplace ν (lam * theta) := by
  have hmS : ({m} : Finset ℕ) ⊆ Finset.range n := fun k hk ↦ by
    rw [Finset.mem_singleton.mp hk]; exact Finset.mem_range.mpr hmn
  have hres := integral_busyCompleteEvent_finset ν hν hlam htheta n hmS
    (h := fun k a ↦ if k = m then h a else 1)
    (fun k ↦ by split_ifs <;> [exact hm; exact measurable_const])
  simpa [hmn.ne', integral_ite_one_eq_measureReal (measurableSet_le measurable_fst measurable_snd),
    measureReal_mg11Attempt_complete ν hν hlam htheta] using hres

private lemma nonneg_preempted_time (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    0 ≤ (1 - serviceLaplace ν (lam * theta)) / (lam * theta) -
      serviceWeightedLaplace ν (lam * theta) := by
  have : IsProbabilityMeasure (expMeasure (lam * theta)) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure (mul_pos hlam htheta)
  rw [← integral_mg11Attempt_preempted_time ν hν hlam htheta, mg11AttemptLaw_def]
  exact integral_nonneg_of_ae ((QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
    (TauCeti.Probability.ae_pos_expMeasure (lam * theta))).mono fun a hy ↦ by
      simp only [Pi.zero_apply]; split_ifs <;> linarith)

/-! ### Cycle System-Time and Busy-Period Moments -/

private lemma cycle_snd_integrable_and_integral (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta)
    {g : (ℕ → MG11Attempt) → ℝ} (hg : Integrable g (mg11BusyLaw ν lam theta)) :
    Integrable (fun c : MG11Cycle ↦ g c.2) (mg11CycleLaw ν lam theta) ∧
      (∫ c : MG11Cycle, g c.2 ∂mg11CycleLaw ν lam theta) =
        ∫ s, g s ∂mg11BusyLaw ν lam theta := by
  have : IsProbabilityMeasure (expMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  have : IsProbabilityMeasure (mg11BusyLaw ν lam theta) :=
    isProbabilityMeasure_mg11BusyLaw ν hlam htheta
  rw [mg11CycleLaw_def]
  have hg' : Integrable (fun c : MG11Cycle ↦ g c.2)
      ((expMeasure lam).prod (mg11BusyLaw ν lam theta)) := hg.comp_snd (μ := expMeasure lam)
  exact ⟨hg', by rw [integral_prod (fun c : MG11Cycle ↦ g c.2) hg']; simp⟩

private lemma integrable_and_integral_busyLaw_systemTime (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    Integrable (fun seq : ℕ → MG11Attempt ↦ (seq (mg11PreemptionCount seq)).1)
      (mg11BusyLaw ν lam theta) ∧
      (∫ seq : ℕ → MG11Attempt, (seq (mg11PreemptionCount seq)).1 ∂mg11BusyLaw ν lam theta) =
        serviceWeightedLaplace ν (lam * theta) / serviceLaplace ν (lam * theta) := by
  have hs : 0 < lam * theta := mul_pos hlam htheta
  set P := mg11BusyLaw ν lam theta
  set p := serviceLaplace ν (lam * theta)
  set q := 1 - p
  set Ec := serviceWeightedLaplace ν (lam * theta)
  have hq0 : 0 ≤ q := sub_nonneg.mpr (serviceLaplace_le_one ν hν hs.le)
  have hq1 : q < 1 := sub_lt_self 1 (serviceLaplace_pos ν hν hs.le)
  let T : (ℕ → MG11Attempt) → ℝ := fun seq ↦ (seq (mg11PreemptionCount seq)).1
  have hTm : Measurable T :=
    measurable_pi_eval_at measurable_mg11PreemptionCount fun m ↦
      measurable_fst.comp (measurable_pi_apply m)
  have hT0 : ∀ᵐ seq ∂P, 0 ≤ T seq :=
    (ae_mg11BusyLaw_good ν hν hlam htheta).mono fun seq ⟨hnonneg, _⟩ ↦
      (hnonneg (mg11PreemptionCount seq)).1
  have hfi : ∀ n : ℕ, IntegrableOn T (busyCompleteEvent n) P := fun n ↦ by
    refine ((integrable_coord_snd_busyLaw ν hlam htheta n).integrableOn).mono'
      hTm.aestronglyMeasurable ?_
    rw [ae_restrict_iff' (measurableSet_busyCompleteEvent n)]
    filter_upwards [ae_mg11BusyLaw_good ν hν hlam htheta] with seq ⟨hnonneg, _⟩ hn
    rw [Real.norm_of_nonneg (hnonneg (mg11PreemptionCount seq)).1,
      mg11PreemptionCount_eq_of_busyCompleteEvent hn]
    exact (mem_busyCompleteEvent_iff.mp hn).1
  have hint_n : ∀ n : ℕ, ∫ seq in busyCompleteEvent n, T seq ∂P = q ^ n * Ec := fun n ↦ by
    rw [← integral_indicator (measurableSet_busyCompleteEvent n)]
    have hcongr : (busyCompleteEvent n).indicator T =
        (busyCompleteEvent n).indicator (fun s : ℕ → MG11Attempt ↦ (s n).1) := by
      ext seq; by_cases hn : seq ∈ busyCompleteEvent n
      · simp [T, hn, mg11PreemptionCount_eq_of_busyCompleteEvent hn]
      · simp [hn]
    rw [hcongr, integral_busyCompleteEvent_last ν hν hlam htheta n measurable_fst,
      integral_mg11Attempt_completed_service ν hν hlam htheta]
  have hEc0 : 0 ≤ Ec := serviceWeightedLaplace_nonneg ν hν (lam * theta)
  have hres := integrable_and_integral_eq_tsum_of_ae_nonneg measurableSet_busyCompleteEvent
    pairwise_disjoint_busyCompleteEvent
    (measure_compl_iUnion_busyCompleteEvent_eq_zero ν hν hlam htheta)
    hTm hT0 hfi (fun n ↦ by positivity)
    ((hasSum_geometric_of_lt_one hq0 hq1).mul_right Ec).summable hint_n
  refine ⟨hres.1, hres.2.trans ?_⟩
  rw [tsum_mul_right, tsum_geometric_of_lt_one hq0 hq1]
  have hp_eq : 1 - q = p := by simp [q]
  rw [hp_eq, div_eq_inv_mul, mul_comm]

/-- Integrability of the delivered packet system time `mg11CycleSystemTime` under
`mg11CycleLaw ν lam theta`. -/
theorem integrable_mg11CycleSystemTime (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    Integrable mg11CycleSystemTime (mg11CycleLaw ν lam theta) := by
  rw [show mg11CycleSystemTime = fun c : MG11Cycle ↦ (c.2 (mg11PreemptionCount c.2)).1 from
    funext mg11CycleSystemTime_def]
  exact (cycle_snd_integrable_and_integral ν hlam htheta
    (integrable_and_integral_busyLaw_systemTime ν hν hlam htheta).1).1

/-- Expected system time $\mathbb{E}[T] = \frac{L'_S(\lambda\theta)}{L_S(\lambda\theta)}$ of a
delivered packet in a single M/G/1/1 renewal cycle. -/
theorem integral_mg11CycleSystemTime (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    ∫ c, mg11CycleSystemTime c ∂mg11CycleLaw ν lam theta =
      serviceWeightedLaplace ν (lam * theta) / serviceLaplace ν (lam * theta) := by
  simp_rw [mg11CycleSystemTime_def]
  have h := integrable_and_integral_busyLaw_systemTime ν hν hlam htheta
  exact (cycle_snd_integrable_and_integral ν hlam htheta h.1).2.trans h.2

private lemma integrable_and_integral_busyLaw_busy (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    Integrable
      (fun seq : ℕ → MG11Attempt ↦
        ∑ m ∈ Finset.range (mg11PreemptionCount seq + 1), mg11AttemptDuration (seq m))
      (mg11BusyLaw ν lam theta) ∧
      (∫ seq : ℕ → MG11Attempt,
        (∑ m ∈ Finset.range (mg11PreemptionCount seq + 1), mg11AttemptDuration (seq m))
        ∂mg11BusyLaw ν lam theta) =
        ((1 - serviceLaplace ν (lam * theta)) / (lam * theta)) /
          serviceLaplace ν (lam * theta) := by
  have hs : 0 < lam * theta := mul_pos hlam htheta
  set P := mg11BusyLaw ν lam theta
  set p := serviceLaplace ν (lam * theta)
  set q := 1 - p
  set EA := (1 - p) / (lam * theta)
  set Ec := serviceWeightedLaplace ν (lam * theta)
  set Ep := EA - Ec
  have hp_pos : 0 < p := serviceLaplace_pos ν hν hs.le
  have hq0 : 0 ≤ q := sub_nonneg.mpr (serviceLaplace_le_one ν hν hs.le)
  have hq1 : q < 1 := sub_lt_self 1 hp_pos
  have hEp0 : 0 ≤ Ep := nonneg_preempted_time ν hν hlam htheta
  have hEc0 : 0 ≤ Ec := serviceWeightedLaplace_nonneg ν hν (lam * theta)
  let B : (ℕ → MG11Attempt) → ℝ := fun seq ↦
    ∑ m ∈ Finset.range (mg11PreemptionCount seq + 1), mg11AttemptDuration (seq m)
  have hBm : Measurable B :=
    measurable_finset_range_sum measurable_mg11PreemptionCount fun m ↦
      measurable_mg11AttemptDuration.comp (measurable_pi_apply m)
  have hB0 : ∀ᵐ seq ∂P, 0 ≤ B seq :=
    (ae_duration_bounds_busyLaw ν hν hlam htheta).mono fun seq hbd ↦
      Finset.sum_nonneg fun m _ ↦ (hbd m).1
  have hfi : ∀ n : ℕ, IntegrableOn B (busyCompleteEvent n) P := fun n ↦ by
    refine (integrable_finsetSum (Finset.range (n + 1)) fun m _ ↦
        integrable_coord_snd_busyLaw ν hlam htheta m).integrableOn.mono'
      hBm.aestronglyMeasurable ?_
    rw [ae_restrict_iff' (measurableSet_busyCompleteEvent n)]
    filter_upwards [ae_duration_bounds_busyLaw ν hν hlam htheta] with seq hbd hn
    dsimp only [B]
    rw [mg11PreemptionCount_eq_of_busyCompleteEvent hn,
      Real.norm_of_nonneg (Finset.sum_nonneg fun m _ ↦ (hbd m).1)]
    exact Finset.sum_le_sum fun m _ ↦ (hbd m).2
  have hint_n : ∀ n : ℕ, ∫ seq in busyCompleteEvent n, B seq ∂P =
      (n : ℝ) * q ^ (n - 1) * Ep * p + q ^ n * Ec := fun n ↦ by
    rw [← integral_indicator (measurableSet_busyCompleteEvent n)]
    have hind_sum : (busyCompleteEvent n).indicator B =
        fun seq : ℕ → MG11Attempt ↦ ∑ m ∈ Finset.range (n + 1),
          (busyCompleteEvent n).indicator (fun s ↦ mg11AttemptDuration (s m)) seq := by
      ext seq; by_cases hn : seq ∈ busyCompleteEvent n
      · simp [B, hn, mg11PreemptionCount_eq_of_busyCompleteEvent hn]
      · simp [hn]
    have hint_piece : ∀ m ∈ Finset.range (n + 1),
        Integrable ((busyCompleteEvent n).indicator
          (fun seq : ℕ → MG11Attempt ↦ mg11AttemptDuration (seq m))) P := fun m _ ↦ by
      refine (integrable_coord_snd_busyLaw ν hlam htheta m).mono'
        ((measurable_mg11AttemptDuration.comp (measurable_pi_apply m)).indicator
          (measurableSet_busyCompleteEvent n)).aestronglyMeasurable ?_
      filter_upwards [ae_duration_bounds_busyLaw ν hν hlam htheta] with seq hbd
      by_cases hn : seq ∈ busyCompleteEvent n
      · rw [indicator_of_mem hn, Real.norm_of_nonneg (hbd m).1]; exact (hbd m).2
      · simp [hn, (hbd m).1.trans (hbd m).2]
    rw [hind_sum, integral_finsetSum _ hint_piece, Finset.sum_range_succ,
      integral_busyCompleteEvent_last ν hν hlam htheta n measurable_mg11AttemptDuration,
      integral_ite_le_duration ν hν hlam htheta]
    have hprev : ∀ m ∈ Finset.range n,
        (∫ seq : ℕ → MG11Attempt,
          (busyCompleteEvent n).indicator (fun s ↦ mg11AttemptDuration (s m)) seq ∂P) =
          q ^ (n - 1) * Ep * p := fun m hm ↦ by
      rw [integral_busyCompleteEvent_prev ν hν hlam htheta (Finset.mem_range.mp hm)
        measurable_mg11AttemptDuration, integral_ite_lt_duration ν hν hlam htheta]
    rw [Finset.sum_congr rfl hprev, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have hs1 := (((hasSum_nat_mul_geom_pred hq0 hq1).mul_right Ep).mul_right p).summable
  have hs2 := ((hasSum_geometric_of_lt_one hq0 hq1).mul_right Ec).summable
  have hres := integrable_and_integral_eq_tsum_of_ae_nonneg measurableSet_busyCompleteEvent
    pairwise_disjoint_busyCompleteEvent
    (measure_compl_iUnion_busyCompleteEvent_eq_zero ν hν hlam htheta)
    hBm hB0 hfi (fun n ↦ by positivity) (hs1.add hs2) hint_n
  refine ⟨hres.1, hres.2.trans ?_⟩
  rw [hs1.tsum_add hs2, tsum_mul_right, tsum_mul_right, tsum_mul_right,
    (hasSum_nat_mul_geom_pred hq0 hq1).tsum_eq, tsum_geometric_of_lt_one hq0 hq1]
  have hp_eq : 1 - q = p := by simp [q]
  have hp0 : p ≠ 0 := hp_pos.ne'
  rw [hp_eq]; dsimp only [Ep, EA]; field_simp; ring

/-- Integrability of the busy period duration `mg11CycleBusy` under `mg11CycleLaw ν lam theta`. -/
theorem integrable_mg11CycleBusy (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    Integrable mg11CycleBusy (mg11CycleLaw ν lam theta) := by
  rw [show mg11CycleBusy = fun c : MG11Cycle ↦
      ∑ m ∈ Finset.range (mg11PreemptionCount c.2 + 1), mg11AttemptDuration (c.2 m) from
      funext mg11CycleBusy_def]
  exact (cycle_snd_integrable_and_integral ν hlam htheta
    (integrable_and_integral_busyLaw_busy ν hν hlam htheta).1).1

/-- Expected busy period duration
$\mathbb{E}[B] = \frac{(1 - L_S(\lambda\theta))/(\lambda\theta)}{L_S(\lambda\theta)}$
of a single M/G/1/1 renewal cycle. -/
theorem integral_mg11CycleBusy (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    ∫ c, mg11CycleBusy c ∂mg11CycleLaw ν lam theta =
      ((1 - serviceLaplace ν (lam * theta)) / (lam * theta)) /
        serviceLaplace ν (lam * theta) := by
  simp_rw [mg11CycleBusy_def]
  have h := integrable_and_integral_busyLaw_busy ν hν hlam htheta
  exact (cycle_snd_integrable_and_integral ν hlam htheta h.1).2.trans h.2

private lemma integrable_and_integral_busyLaw_busy_sq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    Integrable
      (fun seq : ℕ → MG11Attempt ↦
        (∑ m ∈ Finset.range (mg11PreemptionCount seq + 1), mg11AttemptDuration (seq m)) ^ 2)
      (mg11BusyLaw ν lam theta) ∧
      (∫ seq : ℕ → MG11Attempt,
        (∑ m ∈ Finset.range (mg11PreemptionCount seq + 1), mg11AttemptDuration (seq m)) ^ 2
        ∂mg11BusyLaw ν lam theta) =
        (2 * (1 - serviceLaplace ν (lam * theta) -
          lam * theta * serviceWeightedLaplace ν (lam * theta)) / (lam * theta) ^ 2 +
          2 * ((1 - serviceLaplace ν (lam * theta)) / (lam * theta) -
            serviceWeightedLaplace ν (lam * theta)) *
            (((1 - serviceLaplace ν (lam * theta)) / (lam * theta)) /
              serviceLaplace ν (lam * theta))) / serviceLaplace ν (lam * theta) := by
  have hs : 0 < lam * theta := mul_pos hlam htheta
  have : IsProbabilityMeasure (mg11AttemptLaw ν lam theta) :=
    isProbabilityMeasure_mg11AttemptLaw ν hlam htheta
  have : IsProbabilityMeasure (mg11BusyLaw ν lam theta) :=
    isProbabilityMeasure_mg11BusyLaw ν hlam htheta
  set P := mg11BusyLaw ν lam theta
  set p := serviceLaplace ν (lam * theta)
  set q := 1 - p
  set EA := (1 - p) / (lam * theta)
  set EA2 := 2 * (1 - p - lam * theta * serviceWeightedLaplace ν (lam * theta)) /
    (lam * theta) ^ 2
  set Ec := serviceWeightedLaplace ν (lam * theta)
  set Ep := EA - Ec
  set Ec2 := ∫ a : MG11Attempt, (if a.1 ≤ a.2 then mg11AttemptDuration a ^ 2 else 0)
    ∂mg11AttemptLaw ν lam theta
  set Ep2 := ∫ a : MG11Attempt, (if a.2 < a.1 then mg11AttemptDuration a ^ 2 else 0)
    ∂mg11AttemptLaw ν lam theta
  have hp_pos : 0 < p := serviceLaplace_pos ν hν hs.le
  have hq0 : 0 ≤ q := sub_nonneg.mpr (serviceLaplace_le_one ν hν hs.le)
  have hq1 : q < 1 := sub_lt_self 1 hp_pos
  have hEp0 : 0 ≤ Ep := nonneg_preempted_time ν hν hlam htheta
  have hEc0 : 0 ≤ Ec := serviceWeightedLaplace_nonneg ν hν (lam * theta)
  have hEc2_0 : 0 ≤ Ec2 := integral_nonneg fun a ↦ by split_ifs <;> positivity
  have hEp2_0 : 0 ≤ Ep2 := integral_nonneg fun a ↦ by split_ifs <;> positivity
  have hEp2_add_Ec2 : Ep2 + Ec2 = EA2 := by
    have hint_dur2 := integrable_mg11AttemptDuration_sq ν hν hlam htheta
    have hsplit : ∀ a : MG11Attempt, mg11AttemptDuration a ^ 2 =
        (if a.2 < a.1 then mg11AttemptDuration a ^ 2 else 0) +
          (if a.1 ≤ a.2 then mg11AttemptDuration a ^ 2 else 0) := fun a ↦ by
      by_cases hle : a.1 ≤ a.2
      · simp [hle, not_lt.mpr hle]
      · simp [hle, not_le.mp hle]
    have hint_c2 : Integrable
        (fun a : MG11Attempt ↦ if a.1 ≤ a.2 then mg11AttemptDuration a ^ 2 else 0)
        (mg11AttemptLaw ν lam theta) :=
      hint_dur2.mono' (Measurable.ite (measurableSet_le measurable_fst measurable_snd)
        (measurable_mg11AttemptDuration.pow_const 2) measurable_const).aestronglyMeasurable
        (ae_of_all _ fun a ↦ by split_ifs <;> simp [sq_nonneg])
    have hint_p2 : Integrable
        (fun a : MG11Attempt ↦ if a.2 < a.1 then mg11AttemptDuration a ^ 2 else 0)
        (mg11AttemptLaw ν lam theta) := by
      rw [show (fun a : MG11Attempt ↦ if a.2 < a.1 then mg11AttemptDuration a ^ 2 else 0) =
        fun a ↦ mg11AttemptDuration a ^ 2 -
          (if a.1 ≤ a.2 then mg11AttemptDuration a ^ 2 else 0) by
        ext a; linarith [hsplit a]]
      exact hint_dur2.sub hint_c2
    dsimp only [Ep2, Ec2, EA2, p]
    rw [← integral_mg11AttemptDuration_sq ν hν hlam htheta,
      show (fun a : MG11Attempt ↦ mg11AttemptDuration a ^ 2) = fun a ↦
        (if a.2 < a.1 then mg11AttemptDuration a ^ 2 else 0) +
          (if a.1 ≤ a.2 then mg11AttemptDuration a ^ 2 else 0) from funext hsplit,
      integral_add hint_p2 hint_c2]
  let B2 : (ℕ → MG11Attempt) → ℝ := fun seq ↦
    (∑ m ∈ Finset.range (mg11PreemptionCount seq + 1), mg11AttemptDuration (seq m)) ^ 2
  have hB2m : Measurable B2 :=
    (measurable_finset_range_sum measurable_mg11PreemptionCount fun m ↦
      measurable_mg11AttemptDuration.comp (measurable_pi_apply m)).pow_const 2
  have hindep_coord : iIndepFun (fun m (seq : ℕ → MG11Attempt) ↦ seq m) P := by
    change iIndepFun (fun m (seq : ℕ → MG11Attempt) ↦ seq m) (mg11BusyLaw ν lam theta)
    rw [mg11BusyLaw_def]; exact TauCeti.Probability.iIndepFun_eval_infinitePi _
  have hfi : ∀ n : ℕ, IntegrableOn B2 (busyCompleteEvent n) P := fun n ↦ by
    refine ((integrable_finsetSum (Finset.range (n + 1)) fun m _ ↦
        integrable_coord_snd_pow_busyLaw ν hlam htheta m 2).const_mul (n +
          1 : ℝ)).integrableOn.mono'
      hB2m.aestronglyMeasurable ?_
    rw [ae_restrict_iff' (measurableSet_busyCompleteEvent n)]
    filter_upwards [ae_duration_bounds_busyLaw ν hν hlam htheta] with seq hbd hn
    dsimp only [B2]
    rw [mg11PreemptionCount_eq_of_busyCompleteEvent hn, Real.norm_of_nonneg (sq_nonneg _)]
    calc (∑ m ∈ Finset.range (n + 1), mg11AttemptDuration (seq m)) ^ 2
        ≤ (∑ m ∈ Finset.range (n + 1), (seq m).2) ^ 2 :=
          pow_le_pow_left₀ (Finset.sum_nonneg fun m _ ↦ (hbd m).1)
            (Finset.sum_le_sum fun m _ ↦ (hbd m).2) 2
      _ ≤ ((Finset.range (n + 1)).card : ℝ) * ∑ m ∈ Finset.range (n + 1), (seq m).2 ^ 2 := by
          simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range (n + 1)) (f := fun m ↦ (seq m).2)
      _ = (n + 1 : ℝ) * ∑ m ∈ Finset.range (n + 1), (seq m).2 ^ 2 := by simp
  have hint_n : ∀ n : ℕ, ∫ seq in busyCompleteEvent n, B2 seq ∂P =
      (n : ℝ) * q ^ (n - 1) * Ep2 * p + q ^ n * Ec2 +
        2 * (((n * (n - 1) / 2 : ℕ) : ℝ) * q ^ (n - 2) * Ep ^ 2 * p +
          (n : ℝ) * q ^ (n - 1) * Ep * Ec) := fun n ↦ by
    rw [← integral_indicator (measurableSet_busyCompleteEvent n)]
    let d : ℕ → (ℕ → MG11Attempt) → ℝ := fun m seq ↦
      (busyCompleteEvent n).indicator (fun s ↦ mg11AttemptDuration (s m)) seq
    have hd_meas : ∀ m, Measurable (d m) := fun m ↦
      (measurable_mg11AttemptDuration.comp (measurable_pi_apply m)).indicator
        (measurableSet_busyCompleteEvent n)
    have hd_bound : ∀ m, ∀ᵐ seq ∂P, 0 ≤ d m seq ∧ d m seq ≤ (seq m).2 := fun m ↦ by
      filter_upwards [ae_duration_bounds_busyLaw ν hν hlam htheta] with seq hbd
      by_cases hn : seq ∈ busyCompleteEvent n
      · simp [d, hn, (hbd m).1, (hbd m).2]
      · simp [d, hn, (hbd m).1.trans (hbd m).2]
    have hd_sq_int : ∀ m, Integrable (fun seq ↦ d m seq ^ 2) P := fun m ↦ by
      refine (integrable_coord_snd_pow_busyLaw ν hlam htheta m 2).mono'
        ((hd_meas m).pow_const 2).aestronglyMeasurable ?_
      filter_upwards [hd_bound m] with seq ⟨h0, hle⟩
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ h0 hle 2
    have hd_prod_int : ∀ i j, i ≠ j → Integrable (fun seq ↦ d i seq * d j seq) P :=
        fun i j hij ↦ by
      have hind_ij := (hindep_coord.indepFun hij).comp measurable_snd measurable_snd
      refine (hind_ij.integrable_mul (integrable_coord_snd_busyLaw ν hlam htheta i)
          (integrable_coord_snd_busyLaw ν hlam htheta j)).mono'
        ((hd_meas i).mul (hd_meas j)).aestronglyMeasurable ?_
      filter_upwards [hd_bound i, hd_bound j] with seq ⟨hi0, hile⟩ ⟨hj0, hjle⟩
      rw [Real.norm_of_nonneg (mul_nonneg hi0 hj0)]
      exact mul_le_mul hile hjle hj0 (hi0.trans hile)
    have hind_sq : (busyCompleteEvent n).indicator B2 =
        fun seq ↦ (∑ m ∈ Finset.range (n + 1), d m seq ^ 2) +
          (∑ i ∈ Finset.range (n + 1), ∑ j ∈ (Finset.range (n + 1)).erase i,
            d i seq * d j seq) := by
      ext seq
      by_cases hn : seq ∈ busyCompleteEvent n
      · simp only [B2, d, hn, indicator_of_mem, mg11PreemptionCount_eq_of_busyCompleteEvent hn,
          sq, Finset.sum_mul_sum]
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i hi ↦ (Finset.add_sum_erase _ _ hi).symm
      · simp [B2, d, hn]
    have hd_sq_eq : ∀ m, (fun seq ↦ d m seq ^ 2) =
        (busyCompleteEvent n).indicator (fun s : ℕ → MG11Attempt ↦ mg11AttemptDuration (s m) ^ 2) :=
      fun m ↦ funext fun seq ↦ by by_cases hn : seq ∈ busyCompleteEvent n <;> simp [d, hn]
    have hint_diag : (∫ seq, (∑ m ∈ Finset.range (n + 1), d m seq ^ 2) ∂P) =
        (n : ℝ) * q ^ (n - 1) * Ep2 * p + q ^ n * Ec2 := by
      rw [integral_finsetSum _ fun m _ ↦ hd_sq_int m, Finset.sum_range_succ,
        hd_sq_eq n, integral_busyCompleteEvent_last ν hν hlam htheta n
          (measurable_mg11AttemptDuration.pow_const 2)]
      have hprev : ∀ m ∈ Finset.range n, (∫ seq, d m seq ^ 2 ∂P) = q ^ (n - 1) * Ep2 * p :=
        fun m hm ↦ by
          rw [hd_sq_eq m, integral_busyCompleteEvent_prev ν hν hlam htheta (Finset.mem_range.mp hm)
            (measurable_mg11AttemptDuration.pow_const 2)]
      rw [Finset.sum_congr rfl hprev, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hpair_last : ∀ j < n, (∫ seq, d j seq * d n seq ∂P) = q ^ (n - 1) * Ep * Ec :=
        fun j hjn ↦ by
      have hjS : ({j} : Finset ℕ) ⊆ Finset.range n := fun k hk ↦ by
        rw [Finset.mem_singleton.mp hk]; exact Finset.mem_range.mpr hjn
      have hres := integral_busyCompleteEvent_finset ν hν hlam htheta n hjS
        (h := fun _ ↦ mg11AttemptDuration) (fun _ ↦ measurable_mg11AttemptDuration)
      rw [show (fun seq ↦ d j seq * d n seq) = (busyCompleteEvent n).indicator
          (fun s : ℕ → MG11Attempt ↦ mg11AttemptDuration (s j) * mg11AttemptDuration (s n)) from
          funext fun seq ↦ by by_cases hn : seq ∈ busyCompleteEvent n <;> simp [d, hn]]
      simpa [integral_ite_lt_duration ν hν hlam htheta,
        integral_ite_le_duration ν hν hlam htheta] using hres
    have hint_off : (∫ seq, ∑ i ∈ Finset.range (n + 1), ∑ j ∈ (Finset.range (n + 1)).erase i,
        d i seq * d j seq ∂P) =
        2 * (((n * (n - 1) / 2 : ℕ) : ℝ) * q ^ (n - 2) * Ep ^ 2 * p +
          (n : ℝ) * q ^ (n - 1) * Ep * Ec) := by
      rw [integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j hj ↦
        hd_prod_int i j (Finset.ne_of_mem_erase hj).symm]
      simp_rw [integral_finsetSum _ fun j hj ↦ hd_prod_int _ j (Finset.ne_of_mem_erase hj).symm]
      have her : (Finset.range (n + 1)).erase n = Finset.range n := by
        rw [Finset.range_add_one, Finset.erase_insert Finset.notMem_range_self]
      rw [Finset.sum_range_succ, her]
      have h_last_row : (∑ j ∈ Finset.range n, ∫ seq, d n seq * d j seq ∂P) =
          (n : ℝ) * q ^ (n - 1) * Ep * Ec := by
        rw [Finset.sum_congr rfl fun j hj ↦ by
            simpa [mul_comm] using hpair_last j (Finset.mem_range.mp hj),
          Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      have hrow : ∀ i ∈ Finset.range n,
          (∑ j ∈ (Finset.range (n + 1)).erase i, ∫ seq, d i seq * d j seq ∂P) =
            q ^ (n - 1) * Ep * Ec + ((n - 1 : ℕ) : ℝ) * (q ^ (n - 2) * Ep ^ 2 * p) := fun i hi ↦ by
        have hin : i < n := Finset.mem_range.mp hi
        have hn_mem : n ∈ (Finset.range (n + 1)).erase i :=
          Finset.mem_erase.mpr ⟨hin.ne', Finset.mem_range.mpr (Nat.lt_succ_self n)⟩
        rw [← Finset.add_sum_erase _ _ hn_mem, hpair_last i hin,
          show ((Finset.range (n + 1)).erase i).erase n = (Finset.range n).erase i by
            ext j; simp only [Finset.mem_erase, Finset.mem_range]; omega]
        have hterm : ∀ j ∈ (Finset.range n).erase i,
            (∫ seq, d i seq * d j seq ∂P) = q ^ (n - 2) * Ep ^ 2 * p := fun j hj ↦ by
          rcases Finset.mem_erase.mp hj with ⟨hji, hjn⟩
          have hjn' : j < n := Finset.mem_range.mp hjn
          have hS : ({i, j} : Finset ℕ) ⊆ Finset.range n := by
            intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
            rcases hk with rfl | rfl <;> exact Finset.mem_range.mpr ‹_›
          have hcard_pair : ({i, j} : Finset ℕ).card = 2 := by
            rw [Finset.card_insert_of_notMem (by simp [hji.symm]), Finset.card_singleton]
          have hres := integral_busyCompleteEvent_finset ν hν hlam htheta n hS
            (h := fun k a ↦ if k = n then 1 else mg11AttemptDuration a)
            (fun k ↦ by
              split_ifs <;> [exact measurable_const; exact measurable_mg11AttemptDuration])
          rw [show (fun seq ↦ d i seq * d j seq) = (busyCompleteEvent n).indicator
              (fun s : ℕ → MG11Attempt ↦ mg11AttemptDuration (s i) * mg11AttemptDuration (s j))
              from funext fun seq ↦ by by_cases hn : seq ∈ busyCompleteEvent n <;> simp [d, hn]]
          simpa [Finset.prod_pair hji.symm, hcard_pair, hin.ne, hjn'.ne, sq,
            integral_ite_lt_duration ν hν hlam htheta,
            integral_ite_one_eq_measureReal (measurableSet_le measurable_fst measurable_snd),
            measureReal_mg11Attempt_complete ν hν hlam htheta] using hres
        rw [Finset.sum_congr rfl hterm, Finset.sum_const,
          Finset.card_erase_of_mem hi, Finset.card_range, nsmul_eq_mul]
      rw [h_last_row, Finset.sum_congr rfl hrow, Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      have hnat_nat : (n * (n - 1) / 2) * 2 = n * (n - 1) := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · rw [show (k + k) * (k + k - 1) = 2 * (k * (k + k - 1)) by ring]; omega
        · rw [Nat.add_sub_cancel, show (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) by ring]; omega
      have hnat : (((n * (n - 1) / 2 : ℕ) : ℝ) * 2) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
        exact_mod_cast hnat_nat
      have hmul : (n : ℝ) * (((n - 1 : ℕ) : ℝ) * (q ^ (n - 2) * Ep ^ 2 * p)) =
          2 * (((n * (n - 1) / 2 : ℕ) : ℝ) * q ^ (n - 2) * Ep ^ 2 * p) := by
        rw [← mul_assoc, ← hnat]; ring
      linarith
    rw [hind_sq,
      integral_add (integrable_finsetSum _ fun m _ ↦ hd_sq_int m)
        (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j hj ↦
          hd_prod_int i j (Finset.ne_of_mem_erase hj).symm),
      hint_diag, hint_off]
  have hs_diag1 := (((hasSum_nat_mul_geom_pred hq0 hq1).mul_right Ep2).mul_right p).summable
  have hs_diag2 := ((hasSum_geometric_of_lt_one hq0 hq1).mul_right Ec2).summable
  have hs_off1 :=
    (((hasSum_choose_two_mul_geom_sub_two hq0 hq1).mul_right (Ep ^ 2)).mul_right p).summable
  have hs_off2 := (((hasSum_nat_mul_geom_pred hq0 hq1).mul_right Ep).mul_right Ec).summable
  have hres := integrable_and_integral_eq_tsum_of_ae_nonneg measurableSet_busyCompleteEvent
    pairwise_disjoint_busyCompleteEvent
    (measure_compl_iUnion_busyCompleteEvent_eq_zero ν hν hlam htheta)
    hB2m (ae_of_all _ fun _ ↦ sq_nonneg _) hfi (fun n ↦ by positivity)
    ((hs_diag1.add hs_diag2).add ((hs_off1.add hs_off2).mul_left 2)) hint_n
  refine ⟨hres.1, hres.2.trans ?_⟩
  rw [(hs_diag1.add hs_diag2).tsum_add ((hs_off1.add hs_off2).mul_left 2),
    hs_diag1.tsum_add hs_diag2, tsum_mul_left, hs_off1.tsum_add hs_off2,
    tsum_mul_right, tsum_mul_right, tsum_mul_right, tsum_mul_right,
    tsum_mul_right, tsum_mul_right, tsum_mul_right,
    (hasSum_nat_mul_geom_pred hq0 hq1).tsum_eq, tsum_geometric_of_lt_one hq0 hq1,
    (hasSum_choose_two_mul_geom_sub_two hq0 hq1).tsum_eq]
  have hp_eq : 1 - q = p := by simp [q]
  have hp0 : p ≠ 0 := hp_pos.ne'
  rw [hp_eq, eq_sub_of_add_eq hEp2_add_Ec2]; dsimp only [Ep, EA]; field_simp; ring

/-- Integrability of the squared busy period duration `fun c ↦ mg11CycleBusy c ^ 2` under
`mg11CycleLaw ν lam theta`. -/
theorem integrable_mg11CycleBusy_sq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    Integrable (fun c : MG11Cycle ↦ mg11CycleBusy c ^ 2) (mg11CycleLaw ν lam theta) := by
  simp_rw [mg11CycleBusy_def]
  exact (cycle_snd_integrable_and_integral ν hlam htheta
    (integrable_and_integral_busyLaw_busy_sq ν hν hlam htheta).1).1

/-- Second moment
$\mathbb{E}[B^2] = (\mathbb{E}[A^2] + 2(\mathbb{E}[A] - L'_S(\lambda\theta))\mathbb{E}[B]) /
L_S(\lambda\theta)$ of the busy period duration in a single M/G/1/1 renewal cycle. -/
theorem integral_mg11CycleBusy_sq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    ∫ c, mg11CycleBusy c ^ 2 ∂mg11CycleLaw ν lam theta =
      (2 * (1 - serviceLaplace ν (lam * theta) -
        lam * theta * serviceWeightedLaplace ν (lam * theta)) / (lam * theta) ^ 2 +
        2 * ((1 - serviceLaplace ν (lam * theta)) / (lam * theta) -
          serviceWeightedLaplace ν (lam * theta)) *
          (((1 - serviceLaplace ν (lam * theta)) / (lam * theta)) /
            serviceLaplace ν (lam * theta))) / serviceLaplace ν (lam * theta) := by
  simp_rw [mg11CycleBusy_def]
  have h := integrable_and_integral_busyLaw_busy_sq ν hν hlam htheta
  exact (cycle_snd_integrable_and_integral ν hlam htheta h.1).2.trans h.2

/-! ### Cycle Interdeparture Moments and Stationary Average AoI -/

private lemma cycle_idle_pow (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) (k : ℕ) :
    Integrable (fun c : MG11Cycle ↦ c.1 ^ k) (mg11CycleLaw ν lam theta) ∧
      (∫ c : MG11Cycle, c.1 ^ k ∂mg11CycleLaw ν lam theta) = ∫ x, x ^ k ∂expMeasure lam := by
  have : IsProbabilityMeasure (expMeasure lam) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  have : IsProbabilityMeasure (mg11BusyLaw ν lam theta) :=
    isProbabilityMeasure_mg11BusyLaw ν hlam htheta
  rw [mg11CycleLaw_def]
  have hf' : Integrable (fun c : MG11Cycle ↦ c.1 ^ k)
      ((expMeasure lam).prod (mg11BusyLaw ν lam theta)) :=
    (TauCeti.Probability.integrable_pow_expMeasure hlam k).comp_fst (ν := mg11BusyLaw ν lam theta)
  exact ⟨hf', by rw [integral_prod (fun c : MG11Cycle ↦ c.1 ^ k) hf']; simp⟩

private lemma integrable_mg11CycleIdle (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    Integrable mg11CycleIdle (mg11CycleLaw ν lam theta) := by
  simpa [show mg11CycleIdle = fun c : MG11Cycle ↦ c.1 from funext mg11CycleIdle_def] using
    (cycle_idle_pow ν hlam htheta 1).1

private lemma integral_mg11CycleIdle (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    (∫ c, mg11CycleIdle c ∂mg11CycleLaw ν lam theta) = ∫ x, x ∂expMeasure lam := by
  simpa [mg11CycleIdle_def] using (cycle_idle_pow ν hlam htheta 1).2

private lemma integrable_mg11Cycle_cross (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    Integrable (fun c : MG11Cycle ↦ 2 * (c.1 * mg11CycleBusy c)) (mg11CycleLaw ν lam theta) := by
  have hint_id : Integrable id (expMeasure lam) := by
    convert TauCeti.Probability.integrable_pow_expMeasure hlam 1 using 1; ext x; simp
  simp_rw [mg11CycleBusy_def]
  rw [mg11CycleLaw_def]
  exact (hint_id.mul_prod (integrable_and_integral_busyLaw_busy ν hν hlam htheta).1).const_mul 2

/-- Integrability of the renewal cycle interdeparture time `mg11CycleInterdeparture` under
`mg11CycleLaw ν lam theta`. -/
theorem integrable_mg11CycleInterdeparture (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    Integrable mg11CycleInterdeparture (mg11CycleLaw ν lam theta) := by
  rw [show mg11CycleInterdeparture = fun c ↦ mg11CycleIdle c + mg11CycleBusy c from
    funext mg11CycleInterdeparture_def]
  exact (integrable_mg11CycleIdle ν hlam htheta).add (integrable_mg11CycleBusy ν hν hlam htheta)

/-- Expected interdeparture time $\mathbb{E}[Y] = \mathbb{E}[I] + \mathbb{E}[B] =
\mathrm{mg11MeanInterdeparture}\,\nu\,\lambda\,\theta$ of a single M/G/1/1 renewal cycle. -/
theorem integral_mg11CycleInterdeparture (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    ∫ c, mg11CycleInterdeparture c ∂mg11CycleLaw ν lam theta =
      mg11MeanInterdeparture ν lam theta := by
  simp_rw [mg11CycleInterdeparture_def]
  rw [integral_add (integrable_mg11CycleIdle ν hlam htheta)
      (integrable_mg11CycleBusy ν hν hlam htheta),
    integral_mg11CycleIdle ν hlam htheta, integral_mg11CycleBusy ν hν hlam htheta]
  exact mg11MeanInterdeparture_eq_idle_add_busy ν hlam htheta.ne'
    (serviceLaplace_pos ν hν (mul_pos hlam htheta).le).ne'

/-- Integrability of the squared interdeparture time `fun c ↦ mg11CycleInterdeparture c ^ 2`
under `mg11CycleLaw ν lam theta`. -/
theorem integrable_mg11CycleInterdeparture_sq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    Integrable (fun c : MG11Cycle ↦ mg11CycleInterdeparture c ^ 2) (mg11CycleLaw ν lam theta) := by
  have hsq : (fun c : MG11Cycle ↦ mg11CycleInterdeparture c ^ 2) = fun c ↦
      (c.1 ^ 2 + 2 * (c.1 * mg11CycleBusy c)) + mg11CycleBusy c ^ 2 := by
    ext c; rw [mg11CycleInterdeparture_def, mg11CycleIdle_def]; ring
  rw [hsq]
  exact (((cycle_idle_pow ν hlam htheta 2).1).add
    (integrable_mg11Cycle_cross ν hν hlam htheta)).add
    (integrable_mg11CycleBusy_sq ν hν hlam htheta)

/-- Second moment $\mathbb{E}[Y^2] = \mathbb{E}[I^2] + 2\mathbb{E}[I]\mathbb{E}[B] +
\mathbb{E}[B^2]$ of the interdeparture time in a single M/G/1/1 renewal cycle. -/
theorem integral_mg11CycleInterdeparture_sq (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    ∫ c, mg11CycleInterdeparture c ^ 2 ∂mg11CycleLaw ν lam theta =
      (∫ x, x ^ 2 ∂expMeasure lam) +
        2 * (∫ x, x ∂expMeasure lam) * (∫ c, mg11CycleBusy c ∂mg11CycleLaw ν lam theta) +
        (∫ c, mg11CycleBusy c ^ 2 ∂mg11CycleLaw ν lam theta) := by
  have hint12 : Integrable (fun c : MG11Cycle ↦ c.1 ^ 2 + 2 * (c.1 * mg11CycleBusy c))
      (mg11CycleLaw ν lam theta) :=
    (cycle_idle_pow ν hlam htheta 2).1.add (integrable_mg11Cycle_cross ν hν hlam htheta)
  have hsq : ∀ c : MG11Cycle, mg11CycleInterdeparture c ^ 2 =
      (c.1 ^ 2 + 2 * (c.1 * mg11CycleBusy c)) + mg11CycleBusy c ^ 2 := fun c ↦ by
    rw [mg11CycleInterdeparture_def, mg11CycleIdle_def]; ring
  simp_rw [hsq]
  rw [integral_add hint12 (integrable_mg11CycleBusy_sq ν hν hlam htheta),
    integral_add (cycle_idle_pow ν hlam htheta 2).1 (integrable_mg11Cycle_cross ν hν hlam htheta),
    (cycle_idle_pow ν hlam htheta 2).2, integral_const_mul]
  have hcross : (∫ c : MG11Cycle, c.1 * mg11CycleBusy c ∂mg11CycleLaw ν lam theta) =
      (∫ x, x ∂expMeasure lam) * (∫ c, mg11CycleBusy c ∂mg11CycleLaw ν lam theta) := by
    have : IsProbabilityMeasure (expMeasure lam) :=
      ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
    have : IsProbabilityMeasure (mg11BusyLaw ν lam theta) :=
      isProbabilityMeasure_mg11BusyLaw ν hlam htheta
    have hB := (integrable_and_integral_busyLaw_busy ν hν hlam htheta).1
    simp_rw [mg11CycleBusy_def]
    rw [(cycle_snd_integrable_and_integral ν hlam htheta hB).2, mg11CycleLaw_def]
    exact integral_prod_mul (μ := expMeasure lam) (ν := mg11BusyLaw ν lam theta)
      (fun x : ℝ ↦ x) (fun seq : ℕ → MG11Attempt ↦
        ∑ m ∈ Finset.range (mg11PreemptionCount seq + 1), mg11AttemptDuration (seq m))
  rw [hcross, mul_assoc]

/-- **Renewal-Cycle Derivation of Stationary Average AoI**:
Evaluating $\mathbb{E}[T] + \frac{\mathbb{E}[Y^2]}{2\mathbb{E}[Y]}$ on `mg11CycleLaw ν lam theta`
yields the closed-form formula `mg11MeanAoi ν lam theta`. -/
theorem mg11Cycle_aoi_eq_mg11MeanAoi (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, 0 ≤ x) {lam theta : ℝ} (hlam : 0 < lam) (htheta : 0 < theta) :
    (∫ c, mg11CycleSystemTime c ∂mg11CycleLaw ν lam theta) +
        (∫ c, mg11CycleInterdeparture c ^ 2 ∂mg11CycleLaw ν lam theta) /
          (2 * ∫ c, mg11CycleInterdeparture c ∂mg11CycleLaw ν lam theta) =
      mg11MeanAoi ν lam theta := by
  have hs : 0 < lam * theta := mul_pos hlam htheta
  have hL_pos : 0 < serviceLaplace ν (lam * theta) := serviceLaplace_pos ν hν hs.le
  have hL_le : serviceLaplace ν (lam * theta) ≤ 1 := serviceLaplace_le_one ν hν hs.le
  have hden : serviceLaplace ν (lam * theta) * (theta - 1) + 1 ≠ 0 := by nlinarith
  have hren := (mg11MeanAoi_eq_renewal_moments ν hlam htheta hL_pos.ne' hden).2
  rw [integral_mg11CycleSystemTime ν hν hlam htheta,
    integral_mg11CycleInterdeparture_sq ν hν hlam htheta,
    integral_mg11CycleInterdeparture ν hν hlam htheta,
    integral_mg11CycleBusy ν hν hlam htheta,
    integral_mg11CycleBusy_sq ν hν hlam htheta,
    ← mg11MeanInterdeparture_eq_idle_add_busy ν hlam htheta.ne' hL_pos.ne']
  exact hren

end Papers.arxiv_2608_01006
