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

public import Papers.arxiv_2608_01006.AgeDispersion
public import Papers.arxiv_2608_01006.HigherOrderAoi
public import Papers.arxiv_2608_01006.MG11CycleMoments
public import TauCeti.Probability.Ergodic.BernoulliShift
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Stationary Ergodic M/G/1/1 Renewal Process and Zero-Bridge Convergence Theorems

Canonical stationary ergodic M/G/1/1 status update process `mg11ProcessLaw ν lam theta` on
`Ω = ℕ → MG11Cycle` (and the non-preemptive $\theta = 0$ process `mg11NonPreemptiveProcessLaw`),
proving sample-path regularity, coordinate independence, shift equivariance, zero-bridge ensemble
identities, and almost-sure ergodic time-average convergence from arXiv:2608.01006v1, under
standard Lean axioms.

## Source correspondence

* Section II-B (`Age_Dispersion.tex:253-303`), Eqs. (7)–(10), Remark 1.
* Section III, Theorem 1 (`Age_Dispersion.tex:462-484`), Eqs. (21)–(23).

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Real Function
open scoped Topology
namespace Papers.arxiv_2608_01006

private lemma integrable_eval_pi {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Integrable f μ) (m : ℕ) :
    Integrable (fun ω : ℕ → α ↦ f (ω m)) (Measure.infinitePi fun _ : ℕ ↦ μ) := by
  rw [← Measure.infinitePi_map_eval (fun _ : ℕ ↦ μ) m] at hf
  exact hf.comp_measurable (measurable_pi_apply m)
private lemma integral_eval_pi {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f) (m : ℕ) :
    ∫ ω : ℕ → α, f (ω m) ∂(Measure.infinitePi fun _ : ℕ ↦ μ) = ∫ c, f c ∂μ := by
  calc ∫ ω : ℕ → α, f (ω m) ∂(Measure.infinitePi fun _ : ℕ ↦ μ)
      = ∫ c, f c ∂(Measure.infinitePi fun _ : ℕ ↦ μ).map (fun ω ↦ ω m) :=
        (integral_map (measurable_pi_apply m).aemeasurable
          (by rw [Measure.infinitePi_map_eval]; exact hf.aestronglyMeasurable)).symm
    _ = ∫ c, f c ∂μ := by rw [Measure.infinitePi_map_eval]
private lemma ae_all_eval_pi {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {P : α → Prop} (hP : ∀ᵐ c ∂μ, P c) :
    ∀ᵐ ω : ℕ → α ∂(Measure.infinitePi fun _ : ℕ ↦ μ), ∀ m, P (ω m) :=
  ae_all_iff.mpr fun m ↦ ae_of_ae_map (measurable_pi_apply m).aemeasurable
    (by rwa [Measure.infinitePi_map_eval])
private lemma indepFun_eval_succ_Iic {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (i : ℕ) :
    IndepFun (fun ω : ℕ → α ↦ ({i + 1} : Set ℕ).domRestrict ω)
      (fun ω : ℕ → α ↦ (Iic i).domRestrict ω) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
  TauCeti.Probability.indepFun_domRestrict_infinitePi (fun _ : ℕ ↦ μ)
    (by rw [Set.disjoint_singleton_left, mem_Iic]; omega)

/-! ### Section 1: Stationary Ergodic M/G/1/1 Process and Sample-Path Identities -/

/-- Canonical stationary ergodic M/G/1/1 renewal process law on `ℕ → MG11Cycle`. -/
@[nolint defsWithUnderscore]
noncomputable def mg11ProcessLaw (ν : Measure ℝ) (lam theta : ℝ) : Measure (ℕ → MG11Cycle) :=
  Measure.infinitePi (fun _ : ℕ ↦ mg11CycleLaw ν lam theta)
/-- Definitional expansion of `mg11ProcessLaw`. -/
theorem mg11ProcessLaw_def (ν : Measure ℝ) (lam theta : ℝ) :
    mg11ProcessLaw ν lam theta =
      Measure.infinitePi (fun _ : ℕ ↦ mg11CycleLaw ν lam theta) := by rfl
/-- Delivery timestamp $t'_n(\omega) = \sum_{m=0}^n Y_m(\omega)$ of the $n$-th delivered update. -/
@[nolint defsWithUnderscore]
noncomputable def mg11ProcessDelivTime (ω : ℕ → MG11Cycle) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), mg11CycleInterdeparture (ω m)
/-- Definitional expansion of `mg11ProcessDelivTime`. -/
theorem mg11ProcessDelivTime_def (ω : ℕ → MG11Cycle) (n : ℕ) :
    mg11ProcessDelivTime ω n = ∑ m ∈ Finset.range (n + 1), mg11CycleInterdeparture (ω m) := by rfl
/-- Generation timestamp $t_n(\omega) = t'_n(\omega) - T_n(\omega)$ of the $n$-th update. -/
@[nolint defsWithUnderscore]
noncomputable def mg11ProcessGenTime (ω : ℕ → MG11Cycle) (n : ℕ) : ℝ :=
  mg11ProcessDelivTime ω n - mg11CycleSystemTime (ω n)
/-- Definitional expansion of `mg11ProcessGenTime`. -/
theorem mg11ProcessGenTime_def (ω : ℕ → MG11Cycle) (n : ℕ) :
    mg11ProcessGenTime ω n = mg11ProcessDelivTime ω n - mg11CycleSystemTime (ω n) := by rfl
/-- Sample-path interdeparture time $Y_i(\omega) = t'_i(\omega) - t'_{i-1}(\omega)$. -/
@[nolint defsWithUnderscore]
noncomputable def mg11ProcessInterdeparture (ω : ℕ → MG11Cycle) (i : ℕ) : ℝ :=
  interdepartureTime (mg11ProcessDelivTime ω) i
/-- Definitional expansion of `mg11ProcessInterdeparture`. -/
theorem mg11ProcessInterdeparture_def (ω : ℕ → MG11Cycle) (i : ℕ) :
    mg11ProcessInterdeparture ω i = interdepartureTime (mg11ProcessDelivTime ω) i := by rfl
/-- Sample-path interarrival time $X_i(\omega) = t_i(\omega) - t_{i-1}(\omega)$. -/
@[nolint defsWithUnderscore]
noncomputable def mg11ProcessInterarrival (ω : ℕ → MG11Cycle) (i : ℕ) : ℝ :=
  interarrivalTime (mg11ProcessGenTime ω) i
/-- Definitional expansion of `mg11ProcessInterarrival`. -/
theorem mg11ProcessInterarrival_def (ω : ℕ → MG11Cycle) (i : ℕ) :
    mg11ProcessInterarrival ω i = interarrivalTime (mg11ProcessGenTime ω) i := by rfl
/-- Sample-path system time $T_i(\omega) = t'_i(\omega) - t_i(\omega)$. -/
@[nolint defsWithUnderscore]
noncomputable def mg11ProcessSystemTime (ω : ℕ → MG11Cycle) (i : ℕ) : ℝ :=
  systemTime (mg11ProcessGenTime ω) (mg11ProcessDelivTime ω) i
/-- Definitional expansion of `mg11ProcessSystemTime`. -/
theorem mg11ProcessSystemTime_def (ω : ℕ → MG11Cycle) (i : ℕ) :
    mg11ProcessSystemTime ω i =
      systemTime (mg11ProcessGenTime ω) (mg11ProcessDelivTime ω) i := by rfl

/-- For $i \ge 1$, $Y_i(\omega)$ equals `mg11CycleInterdeparture (ω i)`. -/
theorem mg11ProcessInterdeparture_eq (ω : ℕ → MG11Cycle) {i : ℕ} (hi : 1 ≤ i) :
    mg11ProcessInterdeparture ω i = mg11CycleInterdeparture (ω i) := by
  rw [mg11ProcessInterdeparture_def, interdepartureTime_def, mg11ProcessDelivTime_def,
    mg11ProcessDelivTime_def, Nat.sub_add_cancel hi, Finset.sum_range_succ, add_sub_cancel_left]
/-- For every $i \in \mathbb{N}$, $T_i(\omega)$ equals `mg11CycleSystemTime (ω i)`. -/
theorem mg11ProcessSystemTime_eq (ω : ℕ → MG11Cycle) (i : ℕ) :
    mg11ProcessSystemTime ω i = mg11CycleSystemTime (ω i) := by
  rw [mg11ProcessSystemTime_def, systemTime_def, mg11ProcessGenTime_def]; ring
/-- For $i \ge 1$, $X_i(\omega) = Y_i(\omega) + T_{i-1}(\omega) - T_i(\omega)$. -/
theorem mg11ProcessInterarrival_eq (ω : ℕ → MG11Cycle) {i : ℕ} (hi : 1 ≤ i) :
    mg11ProcessInterarrival ω i =
      mg11CycleInterdeparture (ω i) + mg11CycleSystemTime (ω (i - 1)) -
        mg11CycleSystemTime (ω i) := by
  rw [mg11ProcessInterarrival_def,
    interarrivalTime_eq_interdepartureTime_add_systemTime_sub _ (mg11ProcessDelivTime ω) i,
    ← mg11ProcessInterdeparture_def, ← mg11ProcessSystemTime_def, ← mg11ProcessSystemTime_def,
    mg11ProcessInterdeparture_eq ω hi, mg11ProcessSystemTime_eq, mg11ProcessSystemTime_eq]

/-! ### Section 2: Measurability, Shift Equivariance, Independence, and Regularity -/

/-- Measurability of `fun ω ↦ mg11ProcessDelivTime ω n`. -/
theorem measurable_mg11ProcessDelivTime (n : ℕ) :
    Measurable (fun ω : ℕ → MG11Cycle ↦ mg11ProcessDelivTime ω n) := by
  simp_rw [mg11ProcessDelivTime_def]
  exact Finset.measurable_sum _ fun m _ ↦
    measurable_mg11CycleInterdeparture.comp (measurable_pi_apply m)
/-- Measurability of `fun ω ↦ mg11ProcessGenTime ω n`. -/
theorem measurable_mg11ProcessGenTime (n : ℕ) :
    Measurable (fun ω : ℕ → MG11Cycle ↦ mg11ProcessGenTime ω n) := by
  simp_rw [mg11ProcessGenTime_def]
  exact (measurable_mg11ProcessDelivTime n).sub
    (measurable_mg11CycleSystemTime.comp (measurable_pi_apply n))
/-- Measurability of `fun ω ↦ mg11ProcessInterdeparture ω i`. -/
theorem measurable_mg11ProcessInterdeparture (i : ℕ) :
    Measurable (fun ω : ℕ → MG11Cycle ↦ mg11ProcessInterdeparture ω i) := by
  simp_rw [mg11ProcessInterdeparture_def, interdepartureTime_def]
  exact (measurable_mg11ProcessDelivTime i).sub (measurable_mg11ProcessDelivTime (i - 1))
/-- Measurability of `fun ω ↦ mg11ProcessInterarrival ω i`. -/
theorem measurable_mg11ProcessInterarrival (i : ℕ) :
    Measurable (fun ω : ℕ → MG11Cycle ↦ mg11ProcessInterarrival ω i) := by
  simp_rw [mg11ProcessInterarrival_def, interarrivalTime_def]
  exact (measurable_mg11ProcessGenTime i).sub (measurable_mg11ProcessGenTime (i - 1))
/-- Measurability of `fun ω ↦ mg11ProcessSystemTime ω i`. -/
theorem measurable_mg11ProcessSystemTime (i : ℕ) :
    Measurable (fun ω : ℕ → MG11Cycle ↦ mg11ProcessSystemTime ω i) := by
  simp_rw [mg11ProcessSystemTime_eq]
  exact measurable_mg11CycleSystemTime.comp (measurable_pi_apply i)

/-- Shift equivariance of `mg11ProcessInterdeparture` along `TauCeti.Probability.shift`. -/
theorem mg11ProcessInterdeparture_shift (ω : ℕ → MG11Cycle) {i : ℕ} (hi : 1 ≤ i) (m : ℕ) :
    mg11ProcessInterdeparture ω (i + m) =
      mg11ProcessInterdeparture ((TauCeti.Probability.shift MG11Cycle)^[m] ω) i := by
  rw [mg11ProcessInterdeparture_eq ω (by omega), mg11ProcessInterdeparture_eq _ hi,
    TauCeti.Probability.shift_iterate_apply]
/-- Shift equivariance of `mg11ProcessSystemTime` along `TauCeti.Probability.shift`. -/
theorem mg11ProcessSystemTime_shift (ω : ℕ → MG11Cycle) (i m : ℕ) :
    mg11ProcessSystemTime ω (i + m) =
      mg11ProcessSystemTime ((TauCeti.Probability.shift MG11Cycle)^[m] ω) i := by
  rw [mg11ProcessSystemTime_eq, mg11ProcessSystemTime_eq, TauCeti.Probability.shift_iterate_apply]
/-- Shift equivariance of `mg11ProcessInterarrival` along `TauCeti.Probability.shift`. -/
theorem mg11ProcessInterarrival_shift (ω : ℕ → MG11Cycle) {i : ℕ} (hi : 1 ≤ i) (m : ℕ) :
    mg11ProcessInterarrival ω (i + m) =
      mg11ProcessInterarrival ((TauCeti.Probability.shift MG11Cycle)^[m] ω) i := by
  rw [mg11ProcessInterarrival_eq ω (by omega), mg11ProcessInterarrival_eq _ hi,
    TauCeti.Probability.shift_iterate_apply, TauCeti.Probability.shift_iterate_apply,
    show i + m - 1 = i - 1 + m by omega]

section MG11ProcessTheory

variable (ν : Measure ℝ) [IsProbabilityMeasure ν] {lam theta : ℝ}

/-- `mg11ProcessLaw ν lam theta` is a probability measure for $\lambda, \theta > 0$. -/
theorem isProbabilityMeasure_mg11ProcessLaw (hlam : 0 < lam) (htheta : 0 < theta) :
    IsProbabilityMeasure (mg11ProcessLaw ν lam theta) := by
  have := isProbabilityMeasure_mg11CycleLaw ν hlam htheta; rw [mg11ProcessLaw_def]; infer_instance
/-- The left shift `TauCeti.Probability.shift MG11Cycle` is ergodic under `mg11ProcessLaw`. -/
theorem ergodic_shift_mg11ProcessLaw (hlam : 0 < lam) (htheta : 0 < theta) :
    Ergodic (TauCeti.Probability.shift MG11Cycle) (mg11ProcessLaw ν lam theta) := by
  have := isProbabilityMeasure_mg11CycleLaw ν hlam htheta; rw [mg11ProcessLaw_def]
  exact MeasureTheory.Measure.ergodic_shift_infinitePi_const (mg11CycleLaw ν lam theta)

private lemma indepFun_Y_succ_Iic (hlam : 0 < lam) (htheta : 0 < theta) (i : ℕ)
    {g : (↥(Iic i) → MG11Cycle) → ℝ} (hg : Measurable g) :
    IndepFun (fun ω ↦ mg11ProcessInterdeparture ω (i + 1))
      (fun ω ↦ g ((Iic i).domRestrict ω)) (mg11ProcessLaw ν lam theta) := by
  have := isProbabilityMeasure_mg11CycleLaw ν hlam htheta; rw [mg11ProcessLaw_def]
  exact ((indepFun_eval_succ_Iic (mg11CycleLaw ν lam theta) i).comp
    (measurable_mg11CycleInterdeparture.comp
      (measurable_pi_apply (⟨i + 1, Set.mem_singleton (i + 1)⟩ : ↥({i + 1} : Set ℕ)))) hg).congr
    (Eventually.of_forall fun ω ↦ by simp [mg11ProcessInterdeparture_eq ω (Nat.succ_pos i)])
    (Eventually.of_forall fun _ ↦ rfl)
/-- For $1 \le m \le i$, $Y_m$ and $Y_{i+1}$ are independent under `mg11ProcessLaw`. -/
theorem indepFun_mg11ProcessInterdeparture_succ (hlam : 0 < lam) (htheta : 0 < theta)
    {m i : ℕ} (hm : 1 ≤ m) (hmi : m ≤ i) :
    IndepFun (fun ω ↦ mg11ProcessInterdeparture ω m)
      (fun ω ↦ mg11ProcessInterdeparture ω (i + 1)) (mg11ProcessLaw ν lam theta) :=
  ((indepFun_Y_succ_Iic ν hlam htheta i (g := fun f ↦ mg11CycleInterdeparture (f ⟨m, hmi⟩))
      (measurable_mg11CycleInterdeparture.comp (measurable_pi_apply (⟨m, hmi⟩ : ↥(Iic i))))).congr
    (Eventually.of_forall fun _ ↦ rfl)
    (Eventually.of_forall fun ω ↦ by simp [mg11ProcessInterdeparture_eq ω hm])).symm
/-- For $m \le i$, $T_m$ and $Y_{i+1}$ are independent under `mg11ProcessLaw`. -/
theorem indepFun_mg11ProcessSystemTime_interdeparture_succ (hlam : 0 < lam) (htheta : 0 < theta)
    {m i : ℕ} (hmi : m ≤ i) :
    IndepFun (fun ω ↦ mg11ProcessSystemTime ω m)
      (fun ω ↦ mg11ProcessInterdeparture ω (i + 1)) (mg11ProcessLaw ν lam theta) :=
  ((indepFun_Y_succ_Iic ν hlam htheta i (g := fun f ↦ mg11CycleSystemTime (f ⟨m, hmi⟩))
      (measurable_mg11CycleSystemTime.comp (measurable_pi_apply (⟨m, hmi⟩ : ↥(Iic i))))).congr
    (Eventually.of_forall fun _ ↦ rfl)
    (Eventually.of_forall fun ω ↦ by simp [mg11ProcessSystemTime_eq])).symm
/-- For $1 \le m \le i$, $Y_{i+1}$ and $X_m$ are independent under `mg11ProcessLaw`. -/
theorem indepFun_mg11ProcessInterdeparture_succ_interarrival (hlam : 0 < lam) (htheta : 0 < theta)
    {m i : ℕ} (hm : 1 ≤ m) (hmi : m ≤ i) :
    IndepFun (fun ω ↦ mg11ProcessInterdeparture ω (i + 1))
      (fun ω ↦ mg11ProcessInterarrival ω m) (mg11ProcessLaw ν lam theta) := by
  have hp : m - 1 ≤ i := le_trans (Nat.sub_le m 1) hmi
  exact (indepFun_Y_succ_Iic ν hlam htheta i
    (g := fun f ↦ mg11CycleInterdeparture (f ⟨m, hmi⟩) + mg11CycleSystemTime (f ⟨m - 1, hp⟩) -
      mg11CycleSystemTime (f ⟨m, hmi⟩))
    (((measurable_mg11CycleInterdeparture.comp (measurable_pi_apply (⟨m, hmi⟩ : ↥(Iic i)))).add
      (measurable_mg11CycleSystemTime.comp (measurable_pi_apply (⟨m - 1, hp⟩ : ↥(Iic i))))).sub
      (measurable_mg11CycleSystemTime.comp (measurable_pi_apply (⟨m, hmi⟩ : ↥(Iic i)))))).congr
    (Eventually.of_forall fun _ ↦ rfl)
    (Eventually.of_forall fun ω ↦ by simp [mg11ProcessInterarrival_eq ω hm])

private lemma integrable_of_cycle_eq (hlam : 0 < lam) (htheta : 0 < theta)
    {f : (ℕ → MG11Cycle) → ℝ} {g : MG11Cycle → ℝ} {i : ℕ}
    (h : ∀ ω, f ω = g (ω i)) (hg : Integrable g (mg11CycleLaw ν lam theta)) :
    Integrable f (mg11ProcessLaw ν lam theta) := by
  have := isProbabilityMeasure_mg11CycleLaw ν hlam htheta
  rw [show f = fun ω ↦ g (ω i) from funext h, mg11ProcessLaw_def]; exact integrable_eval_pi _ hg i
private lemma integral_of_cycle_eq (hlam : 0 < lam) (htheta : 0 < theta)
    {f : (ℕ → MG11Cycle) → ℝ} {g : MG11Cycle → ℝ} {i : ℕ}
    (h : ∀ ω, f ω = g (ω i)) (hg : Measurable g) :
    ∫ ω, f ω ∂mg11ProcessLaw ν lam theta = ∫ c, g c ∂mg11CycleLaw ν lam theta := by
  have := isProbabilityMeasure_mg11CycleLaw ν hlam htheta
  rw [integral_congr_ae (Eventually.of_forall h), mg11ProcessLaw_def, integral_eval_pi _ hg i]

variable (hν : ∀ᵐ x ∂ν, 0 ≤ x) (hlam : 0 < lam) (htheta : 0 < theta)
include hν hlam htheta

private lemma ae_mg11ProcessLaw_cycles :
    ∀ᵐ ω ∂mg11ProcessLaw ν lam theta, ∀ m : ℕ,
      0 < mg11CycleIdle (ω m) ∧ 0 ≤ mg11CycleSystemTime (ω m) ∧
        mg11CycleSystemTime (ω m) ≤ mg11CycleBusy (ω m) ∧ 0 < mg11CycleInterdeparture (ω m) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  have := isProbabilityMeasure_mg11BusyLaw ν hlam htheta
  have := isProbabilityMeasure_mg11CycleLaw ν hlam htheta
  have hae_idle : ∀ᵐ c ∂mg11CycleLaw ν lam theta, 0 < mg11CycleIdle c := by
    rw [mg11CycleLaw_def]
    exact (QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst (ν :=
      mg11BusyLaw ν lam theta)) (TauCeti.Probability.ae_pos_expMeasure lam)).mono
      fun _ h ↦ by rw [mg11CycleIdle_def]; exact h
  rw [mg11ProcessLaw_def]
  exact ae_all_eval_pi _ (hae_idle.and ((ae_nonneg_mg11CycleSystemTime ν hν hlam htheta).and
    ((ae_systemTime_le_busy ν hν hlam htheta).and
      (ae_pos_mg11CycleInterdeparture ν hν hlam htheta))))

/-- Delivery timestamps $t'_n(\omega)$ are almost surely strictly increasing. -/
theorem ae_strictMono_mg11ProcessDelivTime :
    ∀ᵐ ω ∂mg11ProcessLaw ν lam theta, StrictMono (mg11ProcessDelivTime ω) :=
  (ae_mg11ProcessLaw_cycles ν hν hlam htheta).mono fun ω hω ↦ strictMono_nat_of_lt_succ fun n ↦ by
    rw [mg11ProcessDelivTime_def, mg11ProcessDelivTime_def, Finset.sum_range_succ _ (n + 1)]
    linarith [(hω (n + 1)).2.2.2]
/-- Generation timestamps $t_n(\omega)$ are almost surely strictly increasing. -/
theorem ae_strictMono_mg11ProcessGenTime :
    ∀ᵐ ω ∂mg11ProcessLaw ν lam theta, StrictMono (mg11ProcessGenTime ω) :=
  (ae_mg11ProcessLaw_cycles ν hν hlam htheta).mono fun ω hω ↦ strictMono_nat_of_lt_succ fun n ↦ by
    have h1 := mg11ProcessInterarrival_eq ω (i := n + 1) (Nat.succ_pos n)
    rw [mg11ProcessInterarrival_def, interarrivalTime_succ, Nat.add_sub_cancel,
      mg11CycleInterdeparture_def] at h1
    have ⟨hi, _, hle, _⟩ := hω (n + 1); linarith [(hω n).2.1]
/-- Generation timestamps $t_n(\omega)$ are almost surely monotone nondecreasing. -/
theorem ae_monotone_mg11ProcessGenTime :
    ∀ᵐ ω ∂mg11ProcessLaw ν lam theta, Monotone (mg11ProcessGenTime ω) :=
  (ae_strictMono_mg11ProcessGenTime ν hν hlam htheta).mono fun _ h ↦ h.monotone
/-- Causality $t_n(\omega) \le t'_n(\omega)$ holds for all $n \in \mathbb{N}$ almost surely. -/
theorem ae_mg11ProcessGenTime_le_delivTime :
    ∀ᵐ ω ∂mg11ProcessLaw ν lam theta,
      ∀ n : ℕ, mg11ProcessGenTime ω n ≤ mg11ProcessDelivTime ω n :=
  (ae_mg11ProcessLaw_cycles ν hν hlam htheta).mono fun ω hω n ↦ by
    rw [mg11ProcessGenTime_def]; linarith [(hω n).2.1]

/-- Integrability of `fun ω ↦ mg11ProcessInterdeparture ω i` ($i \ge 1$). -/
theorem integrable_mg11ProcessInterdeparture {i : ℕ} (hi : 1 ≤ i) :
    Integrable (fun ω ↦ mg11ProcessInterdeparture ω i) (mg11ProcessLaw ν lam theta) :=
  integrable_of_cycle_eq ν hlam htheta (fun ω ↦ mg11ProcessInterdeparture_eq ω hi)
    (integrable_mg11CycleInterdeparture ν hν hlam htheta)
/-- Integrability of `fun ω ↦ mg11ProcessInterdeparture ω i ^ 2` ($i \ge 1$). -/
theorem integrable_mg11ProcessInterdeparture_sq {i : ℕ} (hi : 1 ≤ i) :
    Integrable (fun ω ↦ mg11ProcessInterdeparture ω i ^ 2) (mg11ProcessLaw ν lam theta) :=
  integrable_of_cycle_eq ν hlam htheta (fun ω ↦ by rw [mg11ProcessInterdeparture_eq ω hi])
    (integrable_mg11CycleInterdeparture_sq ν hν hlam htheta)
/-- Integrability of `fun ω ↦ mg11ProcessSystemTime ω i`. -/
theorem integrable_mg11ProcessSystemTime (i : ℕ) :
    Integrable (fun ω ↦ mg11ProcessSystemTime ω i) (mg11ProcessLaw ν lam theta) :=
  integrable_of_cycle_eq ν hlam htheta (fun ω ↦ mg11ProcessSystemTime_eq ω i)
    (integrable_mg11CycleSystemTime ν hν hlam htheta)
/-- Integrability of `fun ω ↦ mg11ProcessInterarrival ω i` ($i \ge 1$). -/
theorem integrable_mg11ProcessInterarrival {i : ℕ} (hi : 1 ≤ i) :
    Integrable (fun ω ↦ mg11ProcessInterarrival ω i) (mg11ProcessLaw ν lam theta) := by
  rw [show (fun ω ↦ mg11ProcessInterarrival ω i) =
      fun ω ↦ (mg11ProcessInterdeparture ω i + mg11ProcessSystemTime ω (i - 1)) -
        mg11ProcessSystemTime ω i from
      funext fun ω ↦ interarrivalTime_eq_interdepartureTime_add_systemTime_sub _ _ i]
  exact ((integrable_mg11ProcessInterdeparture ν hν hlam htheta hi).add
    (integrable_mg11ProcessSystemTime ν hν hlam htheta (i - 1))).sub
    (integrable_mg11ProcessSystemTime ν hν hlam htheta i)

/-! ### Section 3: Zero-Bridge-Hypothesis Ensemble Theorems -/

/-- Expected interdeparture time $\mathbb{E}[Y_i]$ ($i \ge 1$) equals `mg11MeanInterdeparture`. -/
theorem integral_mg11ProcessInterdeparture {i : ℕ} (hi : 1 ≤ i) :
    ∫ ω, mg11ProcessInterdeparture ω i ∂mg11ProcessLaw ν lam theta =
      mg11MeanInterdeparture ν lam theta :=
  (integral_of_cycle_eq ν hlam htheta (fun ω ↦ mg11ProcessInterdeparture_eq ω hi)
    measurable_mg11CycleInterdeparture).trans (integral_mg11CycleInterdeparture ν hν hlam htheta)
/-- Expected system time $\mathbb{E}[T_i] = L'_S(\lambda\theta) / L_S(\lambda\theta)$. -/
theorem integral_mg11ProcessSystemTime (i : ℕ) :
    ∫ ω, mg11ProcessSystemTime ω i ∂mg11ProcessLaw ν lam theta =
      serviceWeightedLaplace ν (lam * theta) / serviceLaplace ν (lam * theta) :=
  (integral_of_cycle_eq ν hlam htheta (fun ω ↦ mg11ProcessSystemTime_eq ω i)
    measurable_mg11CycleSystemTime).trans (integral_mg11CycleSystemTime ν hν hlam htheta)
private lemma integral_Y_ne_zero {i : ℕ} (hi : 1 ≤ i) :
    ∫ ω, mg11ProcessInterdeparture ω i ∂mg11ProcessLaw ν lam theta ≠ 0 := by
  rw [integral_mg11ProcessInterdeparture ν hν hlam htheta hi]
  exact (mg11MeanInterdeparture_pos ν hlam htheta (serviceLaplace_pos ν hν (mul_pos hlam htheta).le)
    (serviceLaplace_le_one ν hν (mul_pos hlam htheta).le)).ne'
/-- Zero-bridge stationary average age dispersion for M/G/1/1 ($i \ge 1$). -/
theorem mg11Process_avgAgeDispersion_eq {i : ℕ} (hi : 1 ≤ i) :
    avgAgeDispersion (mg11ProcessLaw ν lam theta)
      (fun m ω ↦ mg11ProcessInterarrival ω m) (fun m ω ↦ mg11ProcessInterdeparture ω m) i =
      mg11MeanInterdeparture ν lam theta := by
  have hY := fun {m} hm ↦ integrable_mg11ProcessInterdeparture ν hν hlam htheta (i := m) hm
  have hT := integrable_mg11ProcessSystemTime ν hν hlam htheta
  rw [avgAgeDispersion_eq_integral_of_indepFun (T := fun m ω ↦ mg11ProcessSystemTime ω m)
      (fun ω ↦ interarrivalTime_eq_interdepartureTime_add_systemTime_sub _ _ i)
      (hY hi) (hY (Nat.succ_pos i)) (hT (i - 1)) (hT i)
      (indepFun_mg11ProcessInterdeparture_succ ν hlam htheta hi le_rfl)
      (indepFun_mg11ProcessSystemTime_interdeparture_succ ν hlam htheta (Nat.sub_le i 1))
      (indepFun_mg11ProcessSystemTime_interdeparture_succ ν hlam htheta le_rfl)
      (by simp [integral_mg11ProcessSystemTime ν hν hlam htheta])
      (integral_Y_ne_zero ν hν hlam htheta (Nat.succ_pos i)),
    integral_mg11ProcessInterdeparture ν hν hlam htheta hi]
/-- Zero-bridge stationary $(k-1)$-th order age dispersion for M/G/1/1
($k \ge 1$, $k - 1 \le i$, $i \ge 1$). -/
theorem mg11Process_avgKthAgeDispersion_eq {i : ℕ} (hi : 1 ≤ i) (k : ℕ)
    (hk : 1 ≤ k) (hik : k - 1 ≤ i) :
    avgKthAgeDispersion (mg11ProcessLaw ν lam theta)
      (fun m ω ↦ mg11ProcessInterarrival ω m) (fun m ω ↦ mg11ProcessInterdeparture ω m) (k - 1) i =
      ((k : ℝ) - 1) * mg11MeanInterdeparture ν lam theta := by
  have hY := fun {m} hm ↦ integrable_mg11ProcessInterdeparture ν hν hlam htheta (i := m) hm
  have hT := integrable_mg11ProcessSystemTime ν hν hlam htheta
  rw [avgKthAgeDispersion_eq_sub_one_mul_integral hk hik (T := fun m ω ↦ mg11ProcessSystemTime ω m)
      (hY (Nat.succ_pos i))
      (fun j hj ↦ indepFun_mg11ProcessInterdeparture_succ_interarrival ν hlam htheta
        (Nat.succ_pos _) (by have := (Finset.mem_Icc.mp hj).1; omega))
      (fun j _ ω ↦ interarrivalTime_eq_interdepartureTime_add_systemTime_sub _ _ (i - j + 1))
      (fun _ _ ↦ hY (Nat.succ_pos _)) (fun j _ ↦ hT (i - j + 1 - 1)) (fun j _ ↦ hT (i - j + 1))
      (fun _ _ ↦ by simp [integral_mg11ProcessSystemTime ν hν hlam htheta])
      (fun _ _ ↦ by rw [integral_mg11ProcessInterdeparture ν hν hlam htheta (Nat.succ_pos _),
        integral_mg11ProcessInterdeparture ν hν hlam htheta (Nat.succ_pos i)])
      (integral_Y_ne_zero ν hν hlam htheta (Nat.succ_pos i)),
    integral_mg11ProcessInterdeparture ν hν hlam htheta (Nat.succ_pos i)]
private lemma integrable_aoiIntegrand (i : ℕ) :
    Integrable (fun ω ↦ mg11ProcessSystemTime ω i * mg11ProcessInterdeparture ω (i + 1) +
        mg11ProcessInterdeparture ω (i + 1) ^ 2 / 2) (mg11ProcessLaw ν lam theta) :=
  ((indepFun_mg11ProcessSystemTime_interdeparture_succ ν hlam htheta le_rfl).integrable_mul
      (integrable_mg11ProcessSystemTime ν hν hlam htheta i)
      (integrable_mg11ProcessInterdeparture ν hν hlam htheta (Nat.succ_pos i))).add
    ((integrable_mg11ProcessInterdeparture_sq ν hν hlam htheta (Nat.succ_pos i)).div_const 2)
private lemma integrable_kthDispIntegrand {i : ℕ} (hi : 1 ≤ i) (k : ℕ) :
    Integrable (fun ω ↦ mg11ProcessInterdeparture ω (i + 1) *
        ∑ j ∈ Finset.Icc 1 (k - 1), mg11ProcessInterarrival ω (i - j + 1))
      (mg11ProcessLaw ν lam theta) :=
  integrable_mul_sum_of_decomp (T := fun m ω ↦ mg11ProcessSystemTime ω m)
    (X := fun m ω ↦ mg11ProcessInterarrival ω m) (Y := fun m ω ↦ mg11ProcessInterdeparture ω m)
    (k := k) (i := i) (integrable_mg11ProcessInterdeparture ν hν hlam htheta (Nat.succ_pos i))
    (fun j hj ↦ indepFun_mg11ProcessInterdeparture_succ_interarrival ν hlam htheta
      (Nat.succ_pos _) (by have := (Finset.mem_Icc.mp hj).1; omega))
    (fun j _ ω ↦ interarrivalTime_eq_interdepartureTime_add_systemTime_sub _ _ (i - j + 1))
    (fun _ _ ↦ integrable_mg11ProcessInterdeparture ν hν hlam htheta (Nat.succ_pos _))
    (fun j _ ↦ integrable_mg11ProcessSystemTime ν hν hlam htheta (i - j + 1 - 1))
    (fun j _ ↦ integrable_mg11ProcessSystemTime ν hν hlam htheta (i - j + 1))
/-- Zero-bridge stationary average AoI for M/G/1/1. -/
theorem mg11Process_avgAoi_eq (i : ℕ) :
    avgAoi (mg11ProcessLaw ν lam theta)
      (fun m ω ↦ mg11ProcessSystemTime ω m) (fun m ω ↦ mg11ProcessInterdeparture ω m) i =
      mg11MeanAoi ν lam theta := by
  have hind := indepFun_mg11ProcessSystemTime_interdeparture_succ ν hlam htheta (m := i) le_rfl
  have hT := integrable_mg11ProcessSystemTime ν hν hlam htheta i
  have hY := integrable_mg11ProcessInterdeparture ν hν hlam htheta (i :=
    i + 1) (Nat.le_add_left 1 i)
  have hY2 := integrable_mg11ProcessInterdeparture_sq ν hν hlam htheta (i := i + 1)
    (Nat.le_add_left 1 i)
  have hTY : Integrable (fun ω ↦ mg11ProcessSystemTime ω i * mg11ProcessInterdeparture ω (i + 1))
      (mg11ProcessLaw ν lam theta) := hind.integrable_mul hT hY
  have hmul : (∫ ω, mg11ProcessSystemTime ω i * mg11ProcessInterdeparture ω (i + 1)
        ∂mg11ProcessLaw ν lam theta) =
      (∫ ω, mg11ProcessSystemTime ω i ∂mg11ProcessLaw ν lam theta) *
        ∫ ω, mg11ProcessInterdeparture ω (i + 1) ∂mg11ProcessLaw ν lam theta :=
    hind.integral_mul_eq_mul_integral hT.aestronglyMeasurable hY.aestronglyMeasurable
  rw [avgAoi_def, integral_add hTY (hY2.div_const 2), hmul, integral_div, add_div,
    mul_div_cancel_right₀ _ (integral_Y_ne_zero ν hν hlam htheta (Nat.le_add_left 1 i)), div_div,
    integral_mg11ProcessSystemTime ν hν hlam htheta i,
    integral_of_cycle_eq ν hlam htheta
      (fun ω ↦ by rw [mg11ProcessInterdeparture_eq ω (Nat.le_add_left 1 i)])
      (measurable_mg11CycleInterdeparture.pow_const 2),
    integral_mg11ProcessInterdeparture ν hν hlam htheta (Nat.le_add_left 1 i),
    ← integral_mg11CycleSystemTime ν hν hlam htheta,
    ← integral_mg11CycleInterdeparture ν hν hlam htheta]
  exact mg11Cycle_aoi_eq_mg11MeanAoi ν hν hlam htheta
/-- Zero-bridge stationary average $k$-th order AoI for M/G/1/1
($k \ge 1$, $k - 1 \le i$, $i \ge 1$). -/
theorem mg11Process_avgKthAoi_eq {i : ℕ} (hi : 1 ≤ i) (k : ℕ) (hk : 1 ≤ k) (hik : k - 1 ≤ i) :
    avgKthAoi (mg11ProcessLaw ν lam theta)
      (fun m ω ↦ mg11ProcessSystemTime ω m) (fun m ω ↦ mg11ProcessInterarrival ω m)
      (fun m ω ↦ mg11ProcessInterdeparture ω m) k i = mg11MeanKthAoi ν lam theta k := by
  rw [avgKthAoi_eq_avgAoi_add_avgKthAgeDispersion (integrable_aoiIntegrand ν hν hlam htheta i)
      (integrable_kthDispIntegrand ν hν hlam htheta hi k),
    mg11Process_avgAoi_eq ν hν hlam htheta i,
    mg11Process_avgKthAgeDispersion_eq ν hν hlam htheta hi k hk hik,
    ← mg11MeanKthAoi_eq_of_one_le ν lam theta hk]

/-! ### Section 4: Zero-Bridge-Hypothesis Almost-Sure Ergodic Convergence -/

/-- Almost-sure ergodic convergence of $\overline{D}_n(\omega)$ to $\overline{D}$. -/
theorem mg11Process_ae_tendsto_timeAvgAgeDispersion :
    ∀ᵐ ω ∂mg11ProcessLaw ν lam theta,
      Tendsto (fun n ↦ timeAvgAgeDispersion (mg11ProcessGenTime ω) (mg11ProcessDelivTime ω) n)
        atTop (𝓝 (mg11MeanInterdeparture ν lam theta)) := by
  have := isProbabilityMeasure_mg11ProcessLaw ν hlam htheta
  have hlim := ae_tendsto_timeAvgAgeDispersion_of_ergodic
    (ergodic_shift_mg11ProcessLaw ν hlam htheta)
    (t := fun m ω ↦ mg11ProcessGenTime ω m) (t' := fun m ω ↦ mg11ProcessDelivTime ω m)
    (X := fun m ω ↦ mg11ProcessInterarrival ω m) (Y := fun m ω ↦ mg11ProcessInterdeparture ω m)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun m ω ↦ mg11ProcessInterarrival_shift ω (by decide) m)
    (fun m ω ↦ mg11ProcessInterdeparture_shift ω (by decide) m)
    (ae_strictMono_mg11ProcessDelivTime ν hν hlam htheta)
    ((indepFun_mg11ProcessInterdeparture_succ_interarrival ν hlam htheta (by decide)
      le_rfl).symm.integrable_mul
      (integrable_mg11ProcessInterarrival ν hν hlam htheta (by decide))
      (integrable_mg11ProcessInterdeparture ν hν hlam htheta (by decide)))
    (integrable_mg11ProcessInterdeparture ν hν hlam htheta (by decide))
    (integral_Y_ne_zero ν hν hlam htheta (by decide))
  rwa [mg11Process_avgAgeDispersion_eq ν hν hlam htheta (by decide)] at hlim
/-- Almost-sure ergodic convergence of $\overline{D}_n^{(k)}(\omega)$ to $k\overline{D}$. -/
theorem mg11Process_ae_tendsto_timeAvgKthAgeDispersion (k : ℕ) :
    ∀ᵐ ω ∂mg11ProcessLaw ν lam theta,
      Tendsto (fun n ↦ timeAvgKthAgeDispersion (mg11ProcessGenTime ω) (mg11ProcessDelivTime ω) k n)
        atTop (𝓝 ((k : ℝ) * mg11MeanInterdeparture ν lam theta)) := by
  have := isProbabilityMeasure_mg11ProcessLaw ν hlam htheta
  have hlim := ae_tendsto_timeAvgKthAgeDispersion_of_ergodic
    (ergodic_shift_mg11ProcessLaw ν hlam htheta)
    (t := fun m ω ↦ mg11ProcessGenTime ω m) (t' := fun m ω ↦ mg11ProcessDelivTime ω m)
    (X := fun m ω ↦ mg11ProcessInterarrival ω m) (Y := fun m ω ↦ mg11ProcessInterdeparture ω m)
    (k := k) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ m ω ↦ mg11ProcessInterarrival_shift ω (Nat.succ_pos _) m)
    (fun m ω ↦ mg11ProcessInterdeparture_shift ω (by omega) m)
    (ae_strictMono_mg11ProcessDelivTime ν hν hlam htheta)
    (by simpa [Nat.add_sub_cancel] using
      integrable_kthDispIntegrand ν hν hlam htheta (i := k + 1) (Nat.succ_pos k) (k + 1))
    (integrable_mg11ProcessInterdeparture ν hν hlam htheta (by omega))
    (integral_Y_ne_zero ν hν hlam htheta (by omega))
  have heq : avgKthAgeDispersion (mg11ProcessLaw ν lam theta)
      (fun m ω ↦ mg11ProcessInterarrival ω m) (fun m ω ↦ mg11ProcessInterdeparture ω m) k (k + 1) =
      (k : ℝ) * mg11MeanInterdeparture ν lam theta := by
    have h := mg11Process_avgKthAgeDispersion_eq ν hν hlam htheta (i := k + 1) (Nat.succ_pos k)
      (k + 1) (Nat.succ_pos k) (Nat.sub_le (k + 1) 1)
    simpa [Nat.add_sub_cancel] using h
  rwa [heq] at hlim
/-- Almost-sure ergodic convergence of $\overline{\Delta}_{k,n}(\omega)$ to $\Delta$. -/
theorem mg11Process_ae_tendsto_timeAvgAoiFrom (k : ℕ) :
    ∀ᵐ ω ∂mg11ProcessLaw ν lam theta,
      Tendsto (fun n ↦ timeAvgAoiFrom (mg11ProcessGenTime ω) (mg11ProcessDelivTime ω) k n)
        atTop (𝓝 (mg11MeanAoi ν lam theta)) := by
  have := isProbabilityMeasure_mg11ProcessLaw ν hlam htheta
  have hlim := ae_tendsto_timeAvgAoiFrom_of_ergodic (ergodic_shift_mg11ProcessLaw ν hlam htheta)
    (t := fun m ω ↦ mg11ProcessGenTime ω m) (t' := fun m ω ↦ mg11ProcessDelivTime ω m)
    (S := fun m ω ↦ mg11ProcessSystemTime ω m) (Y := fun m ω ↦ mg11ProcessInterdeparture ω m)
    (k := k) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun m ω ↦ mg11ProcessSystemTime_shift ω k m)
    (fun m ω ↦ mg11ProcessInterdeparture_shift ω (Nat.succ_pos k) m)
    (ae_strictMono_mg11ProcessDelivTime ν hν hlam htheta)
    (integrable_aoiIntegrand ν hν hlam htheta k)
    (integrable_mg11ProcessInterdeparture ν hν hlam htheta (Nat.succ_pos k))
    (integral_Y_ne_zero ν hν hlam htheta (Nat.succ_pos k))
  rwa [mg11Process_avgAoi_eq ν hν hlam htheta k] at hlim
/-- Almost-sure ergodic convergence of $\overline{\Delta}_n^{(k)}(\omega)$ ($k \ge 1$) to
$\Delta^{(k)}$. -/
theorem mg11Process_ae_tendsto_timeAvgKthAoi {k : ℕ} (hk : 1 ≤ k) :
    ∀ᵐ ω ∂mg11ProcessLaw ν lam theta,
      Tendsto (fun n ↦ timeAvgKthAoi (mg11ProcessGenTime ω) (mg11ProcessDelivTime ω) k n)
        atTop (𝓝 (mg11MeanKthAoi ν lam theta k)) := by
  have := isProbabilityMeasure_mg11ProcessLaw ν hlam htheta
  have hlim := ae_tendsto_timeAvgKthAoi_of_ergodic (ergodic_shift_mg11ProcessLaw ν hlam htheta) hk
    (t := fun m ω ↦ mg11ProcessGenTime ω m) (t' := fun m ω ↦ mg11ProcessDelivTime ω m)
    (S := fun m ω ↦ mg11ProcessSystemTime ω m) (X := fun m ω ↦ mg11ProcessInterarrival ω m)
    (Y := fun m ω ↦ mg11ProcessInterdeparture ω m) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun m ω ↦ mg11ProcessSystemTime_shift ω k m)
    (fun _ _ m ω ↦ mg11ProcessInterarrival_shift ω (Nat.succ_pos _) m)
    (fun m ω ↦ mg11ProcessInterdeparture_shift ω (Nat.succ_pos k) m)
    (ae_strictMono_mg11ProcessDelivTime ν hν hlam htheta)
    (integrable_aoiIntegrand ν hν hlam htheta k) (integrable_kthDispIntegrand ν hν hlam htheta hk k)
    (integrable_mg11ProcessInterdeparture ν hν hlam htheta (Nat.succ_pos k))
    (integral_Y_ne_zero ν hν hlam htheta (Nat.succ_pos k))
  rwa [mg11Process_avgKthAoi_eq ν hν hlam htheta hk k hk (Nat.sub_le k 1)] at hlim
end MG11ProcessTheory

/-! ### Section 5: Non-Preemptive ($\theta = 0$) Stationary Ergodic M/G/1/1 Process -/

/-- Single renewal cycle law $\mathrm{Exp}(\lambda) \otimes \nu$ of the non-preemptive queue. -/
@[nolint defsWithUnderscore]
noncomputable def mg11NonPreemptiveCycleLaw (ν : Measure ℝ) (lam : ℝ) : Measure (ℝ × ℝ) :=
  (expMeasure lam).prod ν
/-- Definitional expansion of `mg11NonPreemptiveCycleLaw`. -/
theorem mg11NonPreemptiveCycleLaw_def (ν : Measure ℝ) (lam : ℝ) :
    mg11NonPreemptiveCycleLaw ν lam = (expMeasure lam).prod ν := by rfl
/-- Canonical stationary ergodic process law on `ℕ → ℝ × ℝ` of i.i.d. non-preemptive cycles. -/
@[nolint defsWithUnderscore]
noncomputable def mg11NonPreemptiveProcessLaw (ν : Measure ℝ) (lam : ℝ) : Measure (ℕ → ℝ × ℝ) :=
  Measure.infinitePi (fun _ : ℕ ↦ mg11NonPreemptiveCycleLaw ν lam)
/-- Definitional expansion of `mg11NonPreemptiveProcessLaw`. -/
theorem mg11NonPreemptiveProcessLaw_def (ν : Measure ℝ) (lam : ℝ) :
    mg11NonPreemptiveProcessLaw ν lam =
      Measure.infinitePi (fun _ : ℕ ↦ mg11NonPreemptiveCycleLaw ν lam) := by rfl
/-- Delivery timestamps $t'_n(\omega) = \sum_{m=0}^n (I_m + S_m)$ of the non-preemptive process. -/
@[nolint defsWithUnderscore]
def mg11NonPreemptiveProcessDelivTime (ω : ℕ → ℝ × ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), ((ω m).1 + (ω m).2)
/-- Definitional expansion of `mg11NonPreemptiveProcessDelivTime`. -/
theorem mg11NonPreemptiveProcessDelivTime_def (ω : ℕ → ℝ × ℝ) (n : ℕ) :
    mg11NonPreemptiveProcessDelivTime ω n = ∑ m ∈ Finset.range (n + 1), ((ω m).1 + (ω m).2) := by
  rfl
/-- Generation timestamps $t_n(\omega) = t'_n(\omega) - S_n$ of the non-preemptive process. -/
@[nolint defsWithUnderscore]
def mg11NonPreemptiveProcessGenTime (ω : ℕ → ℝ × ℝ) (n : ℕ) : ℝ :=
  mg11NonPreemptiveProcessDelivTime ω n - (ω n).2
/-- Definitional expansion of `mg11NonPreemptiveProcessGenTime`. -/
theorem mg11NonPreemptiveProcessGenTime_def (ω : ℕ → ℝ × ℝ) (n : ℕ) :
    mg11NonPreemptiveProcessGenTime ω n = mg11NonPreemptiveProcessDelivTime ω n - (ω n).2 := by
  rfl

section NonPreemptive
variable (ν : Measure ℝ) [IsProbabilityMeasure ν] {lam : ℝ}

private lemma isProb_npCycle (hlam : 0 < lam) :
    IsProbabilityMeasure (mg11NonPreemptiveCycleLaw ν lam) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hlam
  rw [mg11NonPreemptiveCycleLaw_def]; infer_instance
/-- `mg11NonPreemptiveProcessLaw ν lam` is a probability measure for $\lambda > 0$. -/
theorem isProbabilityMeasure_mg11NonPreemptiveProcessLaw (hlam : 0 < lam) :
    IsProbabilityMeasure (mg11NonPreemptiveProcessLaw ν lam) := by
  have := isProb_npCycle ν hlam; rw [mg11NonPreemptiveProcessLaw_def]; infer_instance
/-- Left shift ergodicity of `mg11NonPreemptiveProcessLaw ν lam`. -/
theorem ergodic_shift_mg11NonPreemptiveProcessLaw (hlam : 0 < lam) :
    Ergodic (TauCeti.Probability.shift (ℝ × ℝ)) (mg11NonPreemptiveProcessLaw ν lam) := by
  have := isProb_npCycle ν hlam; rw [mg11NonPreemptiveProcessLaw_def]
  exact MeasureTheory.Measure.ergodic_shift_infinitePi_const _

private lemma np_Y_eq (ω : ℕ → ℝ × ℝ) {i : ℕ} (hi : 1 ≤ i) :
    interdepartureTime (mg11NonPreemptiveProcessDelivTime ω) i = (ω i).1 + (ω i).2 := by
  rw [interdepartureTime_def, mg11NonPreemptiveProcessDelivTime,
    mg11NonPreemptiveProcessDelivTime, Nat.sub_add_cancel hi, Finset.sum_range_succ,
    add_sub_cancel_left]
private lemma np_T_eq (ω : ℕ → ℝ × ℝ) (i : ℕ) :
    systemTime (mg11NonPreemptiveProcessGenTime ω) (mg11NonPreemptiveProcessDelivTime ω) i =
      (ω i).2 := by rw [systemTime_def, mg11NonPreemptiveProcessGenTime]; ring
private lemma np_X_eq (ω : ℕ → ℝ × ℝ) {i : ℕ} (hi : 1 ≤ i) :
    interarrivalTime (mg11NonPreemptiveProcessGenTime ω) i = (ω i).1 + (ω (i - 1)).2 := by
  rw [interarrivalTime_eq_interdepartureTime_add_systemTime_sub _
    (mg11NonPreemptiveProcessDelivTime ω) _, np_Y_eq ω hi, np_T_eq, np_T_eq]; ring
private lemma indepFun_np_succ (hlam : 0 < lam) (i : ℕ)
    {g : (↥(Iic i) → ℝ × ℝ) → ℝ} (hg : Measurable g) :
    IndepFun (fun ω ↦ interdepartureTime (mg11NonPreemptiveProcessDelivTime ω) (i + 1))
      (fun ω ↦ g ((Iic i).domRestrict ω)) (mg11NonPreemptiveProcessLaw ν lam) := by
  have := isProb_npCycle ν hlam; rw [mg11NonPreemptiveProcessLaw_def]
  exact ((indepFun_eval_succ_Iic (mg11NonPreemptiveCycleLaw ν lam) i).comp
    ((measurable_fst.add measurable_snd).comp
      (measurable_pi_apply (⟨i + 1, Set.mem_singleton (i + 1)⟩ : ↥({i + 1} : Set ℕ)))) hg).congr
    (Eventually.of_forall fun ω ↦ (np_Y_eq ω (Nat.succ_pos i)).symm)
    (Eventually.of_forall fun _ ↦ rfl)
private lemma np_moments (hν_int : Integrable id ν) (hlam : 0 < lam) {i : ℕ} (hi : 1 ≤ i) :
    let Y := fun m ω ↦ interdepartureTime (mg11NonPreemptiveProcessDelivTime ω) m
    let T := fun m ω ↦ systemTime (mg11NonPreemptiveProcessGenTime ω)
      (mg11NonPreemptiveProcessDelivTime ω) m
    let P := mg11NonPreemptiveProcessLaw ν lam
    Integrable (Y i) P ∧ (∀ m, Integrable (T m) P) ∧
      (∫ ω, Y i ω ∂P = mg11NonPreemptiveDispersion ν lam) ∧
      (∀ m, ∫ ω, T m ω ∂P = ∫ x, x ∂ν) := by
  intro Y T P
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hlam; have := isProb_npCycle ν hlam
  have h1 : Integrable (fun c : ℝ × ℝ ↦ c.1) ((expMeasure lam).prod ν) :=
    (by convert TauCeti.Probability.integrable_pow_expMeasure hlam 1 using 1; ext x; simp :
      Integrable id (expMeasure lam)).comp_fst (ν := ν)
  have h2 : Integrable (fun c : ℝ × ℝ ↦ c.2) ((expMeasure lam).prod ν) :=
    hν_int.comp_snd (μ := expMeasure lam)
  refine ⟨?_, fun m ↦ ?_, ?_, fun m ↦ ?_⟩
  · rw [show Y i = fun ω ↦ (ω i).1 + (ω i).2 from funext fun ω ↦ np_Y_eq ω hi]
    exact integrable_eval_pi (mg11NonPreemptiveCycleLaw ν lam)
      (by rw [mg11NonPreemptiveCycleLaw_def]; exact h1.add h2) i
  · rw [show T m = fun ω ↦ (ω m).2 from funext fun ω ↦ np_T_eq ω m]
    exact integrable_eval_pi (mg11NonPreemptiveCycleLaw ν lam)
      (by rw [mg11NonPreemptiveCycleLaw_def]; exact h2) m
  · rw [integral_congr_ae (Eventually.of_forall fun ω ↦ np_Y_eq ω hi),
      show P = Measure.infinitePi (fun _ : ℕ ↦ mg11NonPreemptiveCycleLaw ν lam) from rfl,
      integral_eval_pi (mg11NonPreemptiveCycleLaw ν lam) (f := fun c : ℝ × ℝ ↦ c.1 + c.2)
        (measurable_fst.add measurable_snd) i,
      mg11NonPreemptiveCycleLaw_def, integral_add h1 h2, integral_prod _ h1, integral_prod _ h2]
    simp [mg11NonPreemptiveDispersion_eq_service_add_idle ν hlam, add_comm]
  · rw [integral_congr_ae (Eventually.of_forall fun ω ↦ np_T_eq ω m),
      show P = Measure.infinitePi (fun _ : ℕ ↦ mg11NonPreemptiveCycleLaw ν lam) from rfl,
      integral_eval_pi (mg11NonPreemptiveCycleLaw ν lam) measurable_snd m,
      mg11NonPreemptiveCycleLaw_def, integral_prod _ h2]; simp

variable (hν : ∀ᵐ x ∂ν, 0 ≤ x) (hν_int : Integrable id ν) (hlam : 0 < lam)
include hν hν_int hlam

/-- Zero-bridge non-preemptive ($\theta = 0$) stationary average age dispersion ($i \ge 1$). -/
theorem mg11NonPreemptiveProcess_avgAgeDispersion_eq {i : ℕ} (hi : 1 ≤ i) :
    avgAgeDispersion (mg11NonPreemptiveProcessLaw ν lam)
      (fun m ω ↦ interarrivalTime (mg11NonPreemptiveProcessGenTime ω) m)
      (fun m ω ↦ interdepartureTime (mg11NonPreemptiveProcessDelivTime ω) m) i =
      mg11NonPreemptiveDispersion ν lam := by
  obtain ⟨hYi, hT, hEYi, hET⟩ := np_moments ν hν_int hlam hi
  obtain ⟨hY1, _, hEY1, _⟩ := np_moments ν hν_int hlam (Nat.succ_pos i)
  have hindT := fun m (hmi : m ≤ i) ↦ ((indepFun_np_succ ν hlam i
    (g := fun f ↦ (f ⟨m, mem_Iic.mpr hmi⟩).2)
    (measurable_snd.comp (measurable_pi_apply (⟨m, mem_Iic.mpr hmi⟩ : ↥(Iic i))))).congr
    (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun ω ↦ (np_T_eq ω m).symm)).symm
  have hindY := ((indepFun_np_succ ν hlam i
    (g := fun f ↦ (f ⟨i, mem_Iic.mpr le_rfl⟩).1 + (f ⟨i, mem_Iic.mpr le_rfl⟩).2)
    ((measurable_fst.add measurable_snd).comp
      (measurable_pi_apply (⟨i, mem_Iic.mpr le_rfl⟩ : ↥(Iic i))))).congr
    (Eventually.of_forall fun _ ↦ rfl) (Eventually.of_forall fun ω ↦ (np_Y_eq ω hi).symm)).symm
  rw [avgAgeDispersion_eq_integral_of_indepFun
      (T := fun m ω ↦ systemTime (mg11NonPreemptiveProcessGenTime ω)
        (mg11NonPreemptiveProcessDelivTime ω) m)
      (fun ω ↦ interarrivalTime_eq_interdepartureTime_add_systemTime_sub _ _ i)
      hYi hY1 (hT (i - 1)) (hT i) hindY (hindT (i - 1) (Nat.sub_le i 1)) (hindT i le_rfl)
      (by rw [hET (i - 1), hET i]) (by rw [hEY1, mg11NonPreemptiveDispersion_def]
                                       linarith [integral_nonneg_of_ae hν, one_div_pos.mpr hlam]),
    hEYi]
/-- Almost-sure ergodic convergence of time-average age dispersion in the non-preemptive queue. -/
theorem mg11NonPreemptiveProcess_ae_tendsto_timeAvgAgeDispersion :
    ∀ᵐ ω ∂mg11NonPreemptiveProcessLaw ν lam,
      Tendsto (fun n ↦ timeAvgAgeDispersion (mg11NonPreemptiveProcessGenTime ω)
        (mg11NonPreemptiveProcessDelivTime ω) n)
        atTop (𝓝 (mg11NonPreemptiveDispersion ν lam)) := by
  have := ProbabilityTheory.isProbabilityMeasure_expMeasure hlam; have := isProb_npCycle ν hlam
  have := isProbabilityMeasure_mg11NonPreemptiveProcessLaw ν hlam
  obtain ⟨hY2, hT, _, _⟩ := np_moments ν hν_int hlam (i := 2) (by decide)
  obtain ⟨hY3, _, hEY3, _⟩ := np_moments ν hν_int hlam (i := 3) (by decide)
  have hae_deliv : ∀ᵐ ω ∂mg11NonPreemptiveProcessLaw ν lam,
      StrictMono (mg11NonPreemptiveProcessDelivTime ω) := by
    have hae_c : ∀ᵐ c : ℝ × ℝ ∂mg11NonPreemptiveCycleLaw ν lam, 0 < c.1 + c.2 := by
      rw [mg11NonPreemptiveCycleLaw_def]
      exact ((QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_fst (ν := ν))
        (TauCeti.Probability.ae_pos_expMeasure lam)).and
        (QuasiMeasurePreserving.ae (Measure.quasiMeasurePreserving_snd (μ := expMeasure lam))
          hν)).mono fun c ⟨h1, h2⟩ ↦ by linarith
    rw [mg11NonPreemptiveProcessLaw_def]
    exact (ae_all_eval_pi _ hae_c).mono fun ω hω ↦ strictMono_nat_of_lt_succ fun n ↦ by
      rw [mg11NonPreemptiveProcessDelivTime, mg11NonPreemptiveProcessDelivTime,
        Finset.sum_range_succ _ (n + 1)]; linarith [hω (n + 1)]
  have hX2 : Integrable (fun ω ↦ interarrivalTime (mg11NonPreemptiveProcessGenTime ω) 2)
      (mg11NonPreemptiveProcessLaw ν lam) := by
    rw [show (fun ω ↦ interarrivalTime (mg11NonPreemptiveProcessGenTime ω) 2) =
        fun ω ↦ (interdepartureTime (mg11NonPreemptiveProcessDelivTime ω) 2 +
          systemTime (mg11NonPreemptiveProcessGenTime ω) (mg11NonPreemptiveProcessDelivTime ω) 1) -
          systemTime (mg11NonPreemptiveProcessGenTime ω) (mg11NonPreemptiveProcessDelivTime ω) 2
      from funext fun ω ↦ interarrivalTime_eq_interdepartureTime_add_systemTime_sub _ _ 2]
    exact (hY2.add (hT 1)).sub (hT 2)
  have hind23 := ((indepFun_np_succ ν hlam 2
      (g := fun f ↦ (f ⟨2, mem_Iic.mpr le_rfl⟩).1 + (f ⟨1, mem_Iic.mpr (by decide)⟩).2)
      ((measurable_fst.comp (measurable_pi_apply (⟨2, mem_Iic.mpr le_rfl⟩ : ↥(Iic 2)))).add
        (measurable_snd.comp (measurable_pi_apply (⟨1,
          mem_Iic.mpr (by decide)⟩ : ↥(Iic 2)))))).congr
    (Eventually.of_forall fun _ ↦ rfl)
      (Eventually.of_forall fun ω ↦ (np_X_eq ω (by decide)).symm)).symm
  have hlim := ae_tendsto_timeAvgAgeDispersion_of_ergodic
    (ergodic_shift_mg11NonPreemptiveProcessLaw ν hlam)
    (t := fun m ω ↦ mg11NonPreemptiveProcessGenTime ω m)
    (t' := fun m ω ↦ mg11NonPreemptiveProcessDelivTime ω m)
    (X := fun m ω ↦ interarrivalTime (mg11NonPreemptiveProcessGenTime ω) m)
    (Y := fun m ω ↦ interdepartureTime (mg11NonPreemptiveProcessDelivTime ω) m)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun m ω ↦ by rw [np_X_eq ω (by omega), np_X_eq _ (by decide),
      TauCeti.Probability.shift_iterate_apply, TauCeti.Probability.shift_iterate_apply,
      show 2 + m - 1 = 1 + m by omega])
    (fun m ω ↦ by rw [np_Y_eq ω (by omega), np_Y_eq _ (by decide),
      TauCeti.Probability.shift_iterate_apply])
    hae_deliv (hind23.integrable_mul hX2 hY3) hY3
    (by rw [hEY3, mg11NonPreemptiveDispersion_def]
        linarith [integral_nonneg_of_ae hν, one_div_pos.mpr hlam])
  rwa [mg11NonPreemptiveProcess_avgAgeDispersion_eq ν hν hν_int hlam (by decide)] at hlim
end NonPreemptive

end Papers.arxiv_2608_01006
