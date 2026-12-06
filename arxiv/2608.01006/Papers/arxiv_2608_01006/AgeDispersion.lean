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

public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Independence.Basic

import PaperLib.Dynamics.Birkhoff.BochnerErgodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Age Dispersion: Sample-Path and Stationary Ergodic Theory

This module formalizes the sample-path and stationary ergodic theory of first-order age dispersion
in single-source single-sink status update systems from arXiv:2608.01006 (v1) (Sections I, II-A,
and II-B). Higher-order age dispersion and higher-order Age of Information (Section III) are
formalized in `Papers.arxiv_2608_01006.HigherOrderAoi`.

- **Sample-path AoI and first-order age dispersion**: For delivered status updates with generation
  timestamps $t_i$ and delivery timestamps $t'_i$, we define the most recently received update
  index $N(\tau) = \sup\{i \in \mathbb{N} \mid t'_i \le \tau\}$, freshest timestamp
  $U(\tau) = t_{N(\tau)}$, AoI process $\Delta(\tau) = \tau - t_{N(\tau)}$, and age dispersion
  $D(\tau) = t_{N(\tau)} - t_{N(\tau)-1}$. We prove $\Delta(\tau) + D(\tau) = \tau - t_{N(\tau)-1}$,
  piecewise constancy $D(\tau) = X_i$ on $[t'_i, t'_{i+1})$, the parallelogram area identity
  $Q_i = \int_{t'_i}^{t'_{i+1}} D(\tau)\,\mathrm{d}\tau = X_i Y_{i+1}$, and the finite-horizon
  time-average partition formula
  $\overline{D}_n = (\sum_{i=2}^{n-1} X_i Y_{i+1}) / (\sum_{i=2}^{n-1} Y_{i+1})$.
- **Stationary ergodic average age dispersion and system-time decomposition**: We define the
  ensemble average age dispersion $\overline{D} = \mathbb{E}[X_i Y_{i+1}] / \mathbb{E}[Y_{i+1}]$,
  prove its shift invariance, establish pathwise Cesàro convergence and $P$-almost-everywhere
  convergence $\lim_{n \to \infty} \overline{D}_n = \overline{D}$ under an ergodic transformation
  via the Bochner–Birkhoff pointwise ergodic theorem, and prove $X_i = Y_i + T_{i-1} - T_i$
  together with $\overline{D} = \mathbb{E}[Y_i]$ under independence of $Y_{i+1}$ from
  $(Y_i, T_{i-1}, T_i)$ and $\mathbb{E}[T_{i-1}] = \mathbb{E}[T_i]$.

## Main declarations

- `Papers.arxiv_2608_01006.mostRecentIndex`, `Papers.arxiv_2608_01006.mostRecentTimestamp`,
  `Papers.arxiv_2608_01006.aoiProcess`, `Papers.arxiv_2608_01006.ageDispersion`:
  sample-path update index $N(\tau)$, timestamp $U(\tau)$, AoI $\Delta(\tau)$, and first-order
  age dispersion $D(\tau)$.
- `Papers.arxiv_2608_01006.interdepartureTime`, `Papers.arxiv_2608_01006.interarrivalTime`,
  `Papers.arxiv_2608_01006.dispersionParallelogramArea`,
  `Papers.arxiv_2608_01006.timeAvgAgeDispersion`,
  `Papers.arxiv_2608_01006.intervalIntegral_eq_of_const_on_Ioo`,
  `Papers.arxiv_2608_01006.dispersionParallelogramArea_eq`,
  `Papers.arxiv_2608_01006.timeAvgAgeDispersion_eq_sum_integral`,
  `Papers.arxiv_2608_01006.timeAvgAgeDispersion_eq_sum_area_div`,
  `Papers.arxiv_2608_01006.timeAvgAgeDispersion_eq_sum_mul_div_sum`:
  interdeparture times $Y_i$, interarrival times $X_i$, parallelogram areas $Q_i = X_i Y_{i+1}$,
  and closed-form partition formulas for $\overline{D}_n$.
- `Papers.arxiv_2608_01006.avgAgeDispersion`,
  `Papers.arxiv_2608_01006.tendsto_timeAvgAgeDispersion_of_cesaro`,
  `Papers.arxiv_2608_01006.ae_tendsto_timeAvgAgeDispersion_of_ergodic`,
  `Papers.arxiv_2608_01006.systemTime`,
  `Papers.arxiv_2608_01006.interarrivalTime_eq_interdepartureTime_add_systemTime_sub`,
  `Papers.arxiv_2608_01006.avgAgeDispersion_eq_of_interarrival_decomp`,
  `Papers.arxiv_2608_01006.avgAgeDispersion_eq_integral_of_indepFun`:
  ensemble average age dispersion $\overline{D}$, Cesàro and almost-sure ergodic limits, system
  time $T_i$, interarrival decomposition $X_i = Y_i + T_{i-1} - T_i$, and reduction to
  $\mathbb{E}[Y_i]$.

## Source correspondence

Corresponds to `Age_Dispersion.tex` (Sections I, II-A, II-B,
and Figure 2):

- System Model (Section I & Section II-A, `Age_Dispersion.tex:108-175`):
  `mostRecentTimestamp`, `aoiProcess`, `ageDispersion`, `aoiProcess_add_ageDispersion`,
  `sub_aoiProcess_eq_ageDispersion`, `ageDispersion_nonneg`.
- Eq. (1) (`Age_Dispersion.tex:165`):
  `mostRecentIndex`, `mostRecentIndex_def`, `mostRecentIndex_eq_of_le_of_forall_gt`,
  `mostRecentIndex_eq_of_mem_Ico`, `mostRecentIndex_eq_of_mem_Ioo`,
  `le_mostRecentIndex`, `delivery_mostRecentIndex_le`.
- Eq. (3) (`Age_Dispersion.tex:183`): `timeAvgAgeDispersion`, `timeAvgAgeDispersion_def`.
- Eq. (4) (`Age_Dispersion.tex:190`):
  `dispersionParallelogramArea`, `timeAvgAgeDispersion_eq_sum_integral`,
  `integral_aoiProcess_add_ageDispersion_sub_aoiProcess`.
- Eq. (5) (`Age_Dispersion.tex:199`):
  `interdepartureTime`, `interarrivalTime`, `dispersionParallelogramArea_eq`,
  `sub_delivery_two_eq_sum_interdepartureTime`, `timeAvgAgeDispersion_eq_sum_area_div`,
  `timeAvgAgeDispersion_eq_sum_mul_div_sum`.
- Eq. (6) (`Age_Dispersion.tex:214`):
  `avgAgeDispersion`, `avgAgeDispersion_shift_invariant`,
  `tendsto_timeAvgAgeDispersion_of_cesaro`, `ae_tendsto_timeAvgAgeDispersion_of_ergodic`.
- Eq. (7) (`Age_Dispersion.tex:259`):
  `systemTime`, `interarrivalTime_eq_interdepartureTime_add_systemTime_sub`.
- Eq. (8) (`Age_Dispersion.tex:265`):
  `avgAgeDispersion_eq_of_interarrival_decomp`, `avgAgeDispersion_eq_integral_of_indepFun`.

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2608_01006

/-! ### Section I & Section II-A: Sample-Path AoI and First-Order Age Dispersion -/

/-- The index $N(\tau) = \sup\{i \in \mathbb{N} \mid t'_i \le \tau\}$ of the most recently received
status update packet at time $\tau$, given delivery timestamps $t' : \mathbb{N} \to \mathbb{R}$. -/
@[nolint defsWithUnderscore]
noncomputable def mostRecentIndex (t' : ℕ → ℝ) (τ : ℝ) : ℕ := sSup {i : ℕ | t' i ≤ τ}

/-- Definitional expansion of `mostRecentIndex`. -/
theorem mostRecentIndex_def (t' : ℕ → ℝ) (τ : ℝ) :
    mostRecentIndex t' τ = sSup {i : ℕ | t' i ≤ τ} := by rfl

/-- If $t'_i \le \tau$ and $\tau < t'_m$ for all $m > i$, then $N(\tau) = i$. -/
theorem mostRecentIndex_eq_of_le_of_forall_gt {t' : ℕ → ℝ} {τ : ℝ} {i : ℕ}
    (hle : t' i ≤ τ) (hgt : ∀ m, i < m → τ < t' m) : mostRecentIndex t' τ = i := by
  rw [mostRecentIndex_def]
  have hbdd : BddAbove {m : ℕ | t' m ≤ τ} :=
    ⟨i, fun m hm ↦ not_lt.mp fun hlt ↦ (hgt m hlt).not_ge hm⟩
  exact le_antisymm
    (csSup_le ⟨i, hle⟩ fun m hm ↦ not_lt.mp fun hlt ↦ (hgt m hlt).not_ge hm) (le_csSup hbdd hle)

/-- Under strictly increasing delivery timestamps $t'$, $N(\tau) = i$ on $[t'_i, t'_{i+1})$. -/
theorem mostRecentIndex_eq_of_mem_Ico {t' : ℕ → ℝ} (ht' : StrictMono t') {i : ℕ} {τ : ℝ}
    (hτ : τ ∈ Set.Ico (t' i) (t' (i + 1))) : mostRecentIndex t' τ = i :=
  mostRecentIndex_eq_of_le_of_forall_gt hτ.1 fun _ hm ↦
    hτ.2.trans_le (ht'.monotone (Nat.succ_le_of_lt hm))

/-- Under strictly increasing delivery timestamps $t'$, $N(\tau) = i$ on $(t'_i, t'_{i+1})$. -/
theorem mostRecentIndex_eq_of_mem_Ioo {t' : ℕ → ℝ} (ht' : StrictMono t') {i : ℕ} {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (t' i) (t' (i + 1))) : mostRecentIndex t' τ = i :=
  mostRecentIndex_eq_of_mem_Ico ht' ⟨hτ.1.le, hτ.2⟩

/-- At the exact delivery instant $\tau = t'_i$ of a strictly increasing sequence $t'$,
$N(t'_i) = i$. -/
@[simp]
theorem mostRecentIndex_apply_self {t' : ℕ → ℝ} (ht' : StrictMono t') (i : ℕ) :
    mostRecentIndex t' (t' i) = i :=
  mostRecentIndex_eq_of_mem_Ico ht' ⟨le_rfl, ht' (Nat.lt_succ_self i)⟩

/-- If $t'_i \le \tau$ and $\{m \in \mathbb{N} \mid t'_m \le \tau\}$ is bounded above, then
$i \le N(\tau)$. -/
theorem le_mostRecentIndex {t' : ℕ → ℝ} {τ : ℝ} {i : ℕ}
    (hi : t' i ≤ τ) (hbdd : BddAbove {m : ℕ | t' m ≤ τ}) : i ≤ mostRecentIndex t' τ :=
  le_csSup hbdd hi

/-- If $t'_i \le \tau$ and $\{m \in \mathbb{N} \mid t'_m \le \tau\}$ is bounded above, then
$t'_{N(\tau)} \le \tau$. -/
theorem delivery_mostRecentIndex_le {t' : ℕ → ℝ} {τ : ℝ} {i : ℕ}
    (hi : t' i ≤ τ) (hbdd : BddAbove {m : ℕ | t' m ≤ τ}) : t' (mostRecentIndex t' τ) ≤ τ :=
  Nat.sSup_mem ⟨i, hi⟩ hbdd

/-- For strictly increasing delivery timestamps $t'$, if $\tau < t'_M$, then
$\{m \in \mathbb{N} \mid t'_m \le \tau\}$ is bounded above by $M$. -/
theorem bddAbove_setOf_delivery_le_of_strictMono {t' : ℕ → ℝ} (ht' : StrictMono t')
    {τ : ℝ} {M : ℕ} (hM : τ < t' M) : BddAbove {m : ℕ | t' m ≤ τ} :=
  ⟨M, fun _ hm ↦ not_lt.mp fun hlt ↦ (hM.trans (ht' hlt)).not_ge hm⟩

/-- For strictly increasing delivery timestamps $t'$, if $t'_i \le \tau < t'_M$, then
$i \le N(\tau)$. -/
theorem le_mostRecentIndex_of_strictMono {t' : ℕ → ℝ} (ht' : StrictMono t')
    {τ : ℝ} {i M : ℕ} (hi : t' i ≤ τ) (hM : τ < t' M) : i ≤ mostRecentIndex t' τ :=
  le_mostRecentIndex hi (bddAbove_setOf_delivery_le_of_strictMono ht' hM)

/-- For strictly increasing delivery timestamps $t'$, if $t'_i \le \tau < t'_M$, then
$t'_{N(\tau)} \le \tau$. -/
theorem delivery_mostRecentIndex_le_of_strictMono {t' : ℕ → ℝ} (ht' : StrictMono t')
    {τ : ℝ} {i M : ℕ} (hi : t' i ≤ τ) (hM : τ < t' M) : t' (mostRecentIndex t' τ) ≤ τ :=
  delivery_mostRecentIndex_le hi (bddAbove_setOf_delivery_le_of_strictMono ht' hM)

/-- The generation timestamp $U(\tau) = t_{N(\tau)}$ of the most recently received update. -/
@[nolint defsWithUnderscore]
noncomputable def mostRecentTimestamp (t t' : ℕ → ℝ) (τ : ℝ) : ℝ := t (mostRecentIndex t' τ)

/-- Definitional expansion of `mostRecentTimestamp`. -/
theorem mostRecentTimestamp_def (t t' : ℕ → ℝ) (τ : ℝ) :
    mostRecentTimestamp t t' τ = t (mostRecentIndex t' τ) := by rfl

/-- Under strictly increasing delivery timestamps $t'$, $U(\tau) = t_i$ on $[t'_i, t'_{i+1})$. -/
theorem mostRecentTimestamp_eq_of_mem_Ico {t t' : ℕ → ℝ} (ht' : StrictMono t') {i : ℕ} {τ : ℝ}
    (hτ : τ ∈ Set.Ico (t' i) (t' (i + 1))) : mostRecentTimestamp t t' τ = t i := by
  simp [mostRecentTimestamp, mostRecentIndex_eq_of_mem_Ico ht' hτ]

/-- Under strictly increasing delivery timestamps $t'$, $U(\tau) = t_i$ on $(t'_i, t'_{i+1})$. -/
theorem mostRecentTimestamp_eq_of_mem_Ioo {t t' : ℕ → ℝ} (ht' : StrictMono t') {i : ℕ} {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (t' i) (t' (i + 1))) : mostRecentTimestamp t t' τ = t i :=
  mostRecentTimestamp_eq_of_mem_Ico ht' ⟨hτ.1.le, hτ.2⟩

/-- The Age of Information (AoI) process $\Delta(\tau) = \tau - U(\tau) = \tau - t_{N(\tau)}$. -/
@[nolint defsWithUnderscore]
noncomputable def aoiProcess (t t' : ℕ → ℝ) (τ : ℝ) : ℝ := τ - t (mostRecentIndex t' τ)

/-- Definitional expansion of `aoiProcess`. -/
theorem aoiProcess_def (t t' : ℕ → ℝ) (τ : ℝ) :
    aoiProcess t t' τ = τ - t (mostRecentIndex t' τ) := by rfl

/-- The AoI process $\Delta(\tau)$ equals $\tau - U(\tau)$. -/
theorem aoiProcess_eq_sub_mostRecentTimestamp (t t' : ℕ → ℝ) (τ : ℝ) :
    aoiProcess t t' τ = τ - mostRecentTimestamp t t' τ := by
  rw [aoiProcess_def, mostRecentTimestamp_def]

/-- Under strictly increasing delivery timestamps $t'$, $\Delta(\tau) = \tau - t_i$ on
$[t'_i, t'_{i+1})$. -/
theorem aoiProcess_eq_of_mem_Ico {t t' : ℕ → ℝ} (ht' : StrictMono t') {i : ℕ} {τ : ℝ}
    (hτ : τ ∈ Set.Ico (t' i) (t' (i + 1))) : aoiProcess t t' τ = τ - t i := by
  simp [aoiProcess, mostRecentIndex_eq_of_mem_Ico ht' hτ]

/-- Under strictly increasing delivery timestamps $t'$, $\Delta(\tau) = \tau - t_i$ on
$(t'_i, t'_{i+1})$. -/
theorem aoiProcess_eq_of_mem_Ioo {t t' : ℕ → ℝ} (ht' : StrictMono t') {i : ℕ} {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (t' i) (t' (i + 1))) : aoiProcess t t' τ = τ - t i :=
  aoiProcess_eq_of_mem_Ico ht' ⟨hτ.1.le, hτ.2⟩

/-- The age dispersion process $D(\tau) = t_{N(\tau)} - t_{N(\tau)-1}$ at the sink. -/
@[nolint defsWithUnderscore]
noncomputable def ageDispersion (t t' : ℕ → ℝ) (τ : ℝ) : ℝ :=
  t (mostRecentIndex t' τ) - t (mostRecentIndex t' τ - 1)

/-- Definitional expansion of `ageDispersion`. -/
theorem ageDispersion_def (t t' : ℕ → ℝ) (τ : ℝ) :
    ageDispersion t t' τ = t (mostRecentIndex t' τ) - t (mostRecentIndex t' τ - 1) := by rfl

/-- Upper-envelope relation: $\Delta(\tau) + D(\tau) = \tau - t_{N(\tau)-1}$. -/
theorem aoiProcess_add_ageDispersion (t t' : ℕ → ℝ) (τ : ℝ) :
    aoiProcess t t' τ + ageDispersion t t' τ = τ - t (mostRecentIndex t' τ - 1) := by
  unfold aoiProcess ageDispersion; ring

/-- Age-difference characterization: $(\tau - t_{N(\tau)-1}) - \Delta(\tau) = D(\tau)$. -/
theorem sub_aoiProcess_eq_ageDispersion (t t' : ℕ → ℝ) (τ : ℝ) :
    (τ - t (mostRecentIndex t' τ - 1)) - aoiProcess t t' τ = ageDispersion t t' τ := by
  unfold aoiProcess ageDispersion; ring

/-- For nondecreasing generation timestamps $t$, $D(\tau) \ge 0$ for all $\tau \in \mathbb{R}$. -/
theorem ageDispersion_nonneg {t t' : ℕ → ℝ} (ht : Monotone t) (τ : ℝ) :
    0 ≤ ageDispersion t t' τ :=
  sub_nonneg.mpr (ht (Nat.sub_le (mostRecentIndex t' τ) 1))

/-- For nondecreasing generation timestamps $t$, $|(\tau - t_{N(\tau)-1}) - \Delta(\tau)| =
D(\tau)$. -/
theorem abs_age_diff_eq_ageDispersion {t t' : ℕ → ℝ} (ht : Monotone t) (τ : ℝ) :
    |(τ - t (mostRecentIndex t' τ - 1)) - aoiProcess t t' τ| = ageDispersion t t' τ := by
  rw [sub_aoiProcess_eq_ageDispersion, abs_of_nonneg (ageDispersion_nonneg ht τ)]

/-- The $i$-th interdeparture time $Y_i = t'_i - t'_{i-1}$ between deliveries $i - 1$ and $i$. -/
@[nolint defsWithUnderscore]
def interdepartureTime (t' : ℕ → ℝ) (i : ℕ) : ℝ := t' i - t' (i - 1)

/-- Definitional expansion of `interdepartureTime`. -/
theorem interdepartureTime_def (t' : ℕ → ℝ) (i : ℕ) :
    interdepartureTime t' i = t' i - t' (i - 1) := by rfl

/-- Evaluation of the $(i + 1)$-th interdeparture time $Y_{i+1} = t'_{i+1} - t'_i$. -/
@[simp, grind =]
theorem interdepartureTime_succ (t' : ℕ → ℝ) (i : ℕ) :
    interdepartureTime t' (i + 1) = t' (i + 1) - t' i := by
  rw [interdepartureTime_def, Nat.add_sub_cancel]

/-- For strictly increasing delivery timestamps $t'$, $Y_i > 0$ for $i \ge 1$. -/
theorem interdepartureTime_pos {t' : ℕ → ℝ} (ht' : StrictMono t') {i : ℕ} (hi : 1 ≤ i) :
    0 < interdepartureTime t' i :=
  sub_pos.mpr (ht' (Nat.sub_lt (Nat.pos_of_ne_zero (by omega)) Nat.zero_lt_one))

/-- The $i$-th interarrival time $X_i = t_i - t_{i-1}$ between generation of delivered updates
$i - 1$ and $i$. -/
@[nolint defsWithUnderscore]
def interarrivalTime (t : ℕ → ℝ) (i : ℕ) : ℝ := t i - t (i - 1)

/-- Definitional expansion of `interarrivalTime`. -/
theorem interarrivalTime_def (t : ℕ → ℝ) (i : ℕ) :
    interarrivalTime t i = t i - t (i - 1) := by rfl

/-- Evaluation of the $(i + 1)$-th interarrival time $X_{i+1} = t_{i+1} - t_i$. -/
@[simp, grind =]
theorem interarrivalTime_succ (t : ℕ → ℝ) (i : ℕ) :
    interarrivalTime t (i + 1) = t (i + 1) - t i := by
  rw [interarrivalTime_def, Nat.add_sub_cancel]

/-- For nondecreasing generation timestamps $t$, every interarrival time $X_i$ is nonnegative. -/
theorem interarrivalTime_nonneg {t : ℕ → ℝ} (ht : Monotone t) (i : ℕ) :
    0 ≤ interarrivalTime t i :=
  sub_nonneg.mpr (ht (Nat.sub_le i 1))

/-- Under strictly increasing delivery timestamps $t'$, $D(\tau) = X_i$ on $[t'_i, t'_{i+1})$. -/
theorem ageDispersion_eq_of_mem_Ico {t t' : ℕ → ℝ} (ht' : StrictMono t') {i : ℕ} {τ : ℝ}
    (hτ : τ ∈ Set.Ico (t' i) (t' (i + 1))) : ageDispersion t t' τ = interarrivalTime t i := by
  simp [ageDispersion, interarrivalTime, mostRecentIndex_eq_of_mem_Ico ht' hτ]

/-- Under strictly increasing delivery timestamps $t'$, $D(\tau) = X_i$ on $(t'_i, t'_{i+1})$. -/
theorem ageDispersion_eq_of_mem_Ioo {t t' : ℕ → ℝ} (ht' : StrictMono t') {i : ℕ} {τ : ℝ}
    (hτ : τ ∈ Set.Ioo (t' i) (t' (i + 1))) : ageDispersion t t' τ = interarrivalTime t i :=
  ageDispersion_eq_of_mem_Ico ht' ⟨hτ.1.le, hτ.2⟩

/-- The finite-horizon time-average age dispersion
$\overline{D}_n = \frac{1}{t'_n - t'_2} \int_{t'_2}^{t'_n} D(\tau)\,\mathrm{d}\tau$. -/
@[nolint defsWithUnderscore]
noncomputable def timeAvgAgeDispersion (t t' : ℕ → ℝ) (n : ℕ) : ℝ :=
  (1 / (t' n - t' 2)) * ∫ τ in t' 2..t' n, ageDispersion t t' τ

/-- Definitional expansion of `timeAvgAgeDispersion`. -/
theorem timeAvgAgeDispersion_def (t t' : ℕ → ℝ) (n : ℕ) :
    timeAvgAgeDispersion t t' n =
      (1 / (t' n - t' 2)) * ∫ τ in t' 2..t' n, ageDispersion t t' τ := by rfl

/-- The parallelogram area $Q_i = \int_{t'_i}^{t'_{i+1}} D(\tau)\,\mathrm{d}\tau$ over
$(t'_i, t'_{i+1})$. -/
@[nolint defsWithUnderscore]
noncomputable def dispersionParallelogramArea (t t' : ℕ → ℝ) (i : ℕ) : ℝ :=
  ∫ τ in t' i..t' (i + 1), ageDispersion t t' τ

/-- Definitional expansion of `dispersionParallelogramArea`. -/
theorem dispersionParallelogramArea_def (t t' : ℕ → ℝ) (i : ℕ) :
    dispersionParallelogramArea t t' i =
      ∫ τ in t' i..t' (i + 1), ageDispersion t t' τ := by rfl

/-- Geometric interpretation of $Q_i$ as the integral of $(\Delta(\tau) + D(\tau)) - \Delta(\tau)$
over $(t'_i, t'_{i+1})$. -/
theorem integral_aoiProcess_add_ageDispersion_sub_aoiProcess (t t' : ℕ → ℝ) (i : ℕ) :
    (∫ τ in t' i..t' (i + 1), ((aoiProcess t t' τ + ageDispersion t t' τ) - aoiProcess t t' τ)) =
      dispersionParallelogramArea t t' i := by simp [dispersionParallelogramArea]

/-! ### Measure-Theoretic and Telescoping Helpers -/

private lemma ae_uIoc_mem_Ioo {a b : ℝ} (hab : a ≤ b) :
    ∀ᵐ τ ∂(volume : Measure ℝ), τ ∈ Set.uIoc a b → τ ∈ Set.Ioo a b := by
  have hne : ∀ᵐ τ ∂(volume : Measure ℝ), τ ≠ b := by rw [ae_iff]; simp
  filter_upwards [hne] with τ hτb hτ
  rw [Set.uIoc_of_le hab] at hτ
  exact ⟨hτ.1, lt_of_le_of_ne hτ.2 hτb⟩

lemma intervalIntegrable_of_eq_on_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfg : ∀ τ ∈ Set.Ioo a b, f τ = g τ) (hg : IntervalIntegrable g volume a b) :
    IntervalIntegrable f volume a b := by
  refine hg.congr_ae ?_
  change ∀ᵐ τ ∂volume.restrict (Set.uIoc a b), g τ = f τ
  rw [ae_restrict_iff' measurableSet_uIoc]
  filter_upwards [ae_uIoc_mem_Ioo hab] with τ hτ hmem
  exact (hfg τ (hτ hmem)).symm

lemma intervalIntegral_eq_of_eq_on_Ioo {f g : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hfg : ∀ τ ∈ Set.Ioo a b, f τ = g τ) : (∫ τ in a..b, f τ) = ∫ τ in a..b, g τ := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [ae_uIoc_mem_Ioo hab] with τ hτ hmem
  exact hfg τ (hτ hmem)

lemma intervalIntegrable_of_const_on_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hfc : ∀ τ ∈ Set.Ioo a b, f τ = c) : IntervalIntegrable f volume a b :=
  intervalIntegrable_of_eq_on_Ioo hab hfc intervalIntegrable_const

lemma intervalIntegral_eq_of_const_on_Ioo {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b)
    (hfc : ∀ τ ∈ Set.Ioo a b, f τ = c) : (∫ τ in a..b, f τ) = (b - a) * c := by
  rw [intervalIntegral_eq_of_eq_on_Ioo hab hfc, intervalIntegral.integral_const, smul_eq_mul]

lemma intervalIntegrable_and_integral_eq_sum_Ico {t' : ℕ → ℝ} {f : ℝ → ℝ} {a b : ℕ}
    (hab : a ≤ b)
    (hf : ∀ i ∈ Finset.Ico a b, IntervalIntegrable f volume (t' i) (t' (i + 1))) :
    IntervalIntegrable f volume (t' a) (t' b) ∧
      (∫ τ in t' a..t' b, f τ) = ∑ i ∈ Finset.Ico a b, ∫ τ in t' i..t' (i + 1), f τ := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨IntervalIntegrable.refl, by simp⟩
  | succ m ham ihm =>
    obtain ⟨hint_am, hsum_am⟩ :=
      ihm fun i hi ↦ hf i (Finset.Ico_subset_Ico_right (Nat.le_succ m) hi)
    have hint_m := hf m (Finset.mem_Ico.mpr ⟨ham, Nat.lt_succ_self m⟩)
    refine ⟨hint_am.trans hint_m, ?_⟩
    rw [Finset.sum_Ico_succ_top ham, ← hsum_am,
      intervalIntegral.integral_add_adjacent_intervals hint_am hint_m]

lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ j ∈ s, IntervalIntegrable (f j) volume a b) :
    IntervalIntegrable (fun τ ↦ ∑ j ∈ s, f j τ) volume a b := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j₀ s hj₀ ih =>
    have hfn : (fun τ ↦ ∑ j ∈ insert j₀ s, f j τ) = fun τ ↦ f j₀ τ + ∑ j ∈ s, f j τ :=
      funext fun _ ↦ Finset.sum_insert hj₀
    rw [hfn]
    exact (hf j₀ (Finset.mem_insert_self j₀ s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ j ∈ s, IntervalIntegrable (f j) volume a b) :
    (∫ τ in a..b, ∑ j ∈ s, f j τ) = ∑ j ∈ s, ∫ τ in a..b, f j τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j₀ s hj₀ ih =>
    have hfn : (fun τ ↦ ∑ j ∈ insert j₀ s, f j τ) = fun τ ↦ f j₀ τ + ∑ j ∈ s, f j τ :=
      funext fun _ ↦ Finset.sum_insert hj₀
    have hs := intervalIntegrable_finset_sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [hfn, intervalIntegral.integral_add (hf j₀ (Finset.mem_insert_self j₀ s)) hs,
      Finset.sum_insert hj₀, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

lemma integrable_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ j ∈ s, Integrable (f j) P) :
    Integrable (fun ω ↦ ∑ j ∈ s, f j ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfn : (fun ω ↦ ∑ j ∈ insert a s, f j ω) = fun ω ↦ f a ω + ∑ j ∈ s, f j ω :=
      funext fun _ ↦ Finset.sum_insert ha
    rw [hfn]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

lemma integral_finset_sum' {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ j ∈ s, Integrable (f j) P) :
    (∫ ω, ∑ j ∈ s, f j ω ∂P) = ∑ j ∈ s, ∫ ω, f j ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hfn : (fun ω ↦ ∑ j ∈ insert a s, f j ω) = fun ω ↦ f a ω + ∑ j ∈ s, f j ω :=
      funext fun _ ↦ Finset.sum_insert ha
    have hs := integrable_finset_sum' s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [hfn, integral_add (hf a (Finset.mem_insert_self a s)) hs,
      Finset.sum_insert ha, ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

lemma integrable_mul_sum_of_decomp {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T X Y : ℕ → Ω → ℝ} {k i : ℕ} (hY : Integrable (Y (i + 1)) P)
    (hind : ∀ j ∈ Finset.Icc 1 (k - 1), IndepFun (Y (i + 1)) (X (i - j + 1)) P)
    (hX_decomp : ∀ j ∈ Finset.Icc 1 (k - 1), ∀ ω,
      X (i - j + 1) ω = Y (i - j + 1) ω + T (i - j + 1 - 1) ω - T (i - j + 1) ω)
    (hYm : ∀ j ∈ Finset.Icc 1 (k - 1), Integrable (Y (i - j + 1)) P)
    (hTprev : ∀ j ∈ Finset.Icc 1 (k - 1), Integrable (T (i - j + 1 - 1)) P)
    (hTcurr : ∀ j ∈ Finset.Icc 1 (k - 1), Integrable (T (i - j + 1)) P) :
    Integrable (fun ω ↦ Y (i + 1) ω * ∑ j ∈ Finset.Icc 1 (k - 1), X (i - j + 1) ω) P := by
  have hfn : (fun ω ↦ Y (i + 1) ω * ∑ j ∈ Finset.Icc 1 (k - 1), X (i - j + 1) ω) =
      fun ω ↦ ∑ j ∈ Finset.Icc 1 (k - 1), Y (i + 1) ω * X (i - j + 1) ω :=
    funext fun _ ↦ Finset.mul_sum _ _ _
  rw [hfn]
  refine integrable_finset_sum' (Finset.Icc 1 (k - 1)) fun j hj ↦ (hind j hj).integrable_mul hY ?_
  have hX : X (i - j + 1) =
      fun ω ↦ (Y (i - j + 1) ω + T (i - j + 1 - 1) ω) - T (i - j + 1) ω :=
    funext (hX_decomp j hj)
  rw [hX]; exact ((hYm j hj).add (hTprev j hj)).sub (hTcurr j hj)

private lemma indepFun_integrable_mul_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (h : IndepFun f g P)
    (hf : Integrable f P) (hg : Integrable g P) : Integrable (fun ω ↦ f ω * g ω) P :=
  h.integrable_mul hf hg

private lemma indepFun_integral_mul_apply {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} (h : IndepFun f g P)
    (hf : Integrable f P) (hg : Integrable g P) :
    (∫ ω, f ω * g ω ∂P) = (∫ ω, f ω ∂P) * ∫ ω, g ω ∂P :=
  h.integral_mul_eq_mul_integral hf.aestronglyMeasurable hg.aestronglyMeasurable

/-- Telescoping sum of interdeparture times: $t'_b - t'_a = \sum_{i=a}^{b-1} Y_{i+1}$. -/
theorem sub_delivery_eq_sum_interdepartureTime (t' : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    t' b - t' a = ∑ i ∈ Finset.Ico a b, interdepartureTime t' (i + 1) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m ham ihm => rw [Finset.sum_Ico_succ_top ham, ← ihm, interdepartureTime_succ]; ring

/-! ### Interval Integrability and Partition Formulas for First-Order Age Dispersion -/

/-- Under strictly increasing delivery timestamps $t'$, $D(\tau)$ is interval integrable on
$[t'_i, t'_{i+1}]$. -/
theorem intervalIntegrable_ageDispersion_step (t : ℕ → ℝ) {t' : ℕ → ℝ} (ht' : StrictMono t')
    (i : ℕ) : IntervalIntegrable (ageDispersion t t') volume (t' i) (t' (i + 1)) :=
  intervalIntegrable_of_const_on_Ioo (ht'.monotone (Nat.le_succ i))
    fun _ hτ ↦ ageDispersion_eq_of_mem_Ioo ht' hτ

/-- Under strictly increasing delivery timestamps $t'$, $D(\tau)$ is interval integrable between
any two delivery instants $t'_a$ and $t'_b$. -/
theorem intervalIntegrable_ageDispersion (t : ℕ → ℝ) {t' : ℕ → ℝ} (ht' : StrictMono t')
    (a b : ℕ) : IntervalIntegrable (ageDispersion t t') volume (t' a) (t' b) := by
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_and_integral_eq_sum_Ico hab
      fun i _ ↦ intervalIntegrable_ageDispersion_step t ht' i).1
  · exact (intervalIntegrable_and_integral_eq_sum_Ico hba
      fun i _ ↦ intervalIntegrable_ageDispersion_step t ht' i).1.symm

/-- Under strictly increasing delivery timestamps $t'$, $Q_i = X_i Y_{i+1}$. -/
theorem dispersionParallelogramArea_eq (t : ℕ → ℝ) {t' : ℕ → ℝ} (ht' : StrictMono t') (i : ℕ) :
    dispersionParallelogramArea t t' i =
      interarrivalTime t i * interdepartureTime t' (i + 1) := by
  rw [dispersionParallelogramArea_def,
    intervalIntegral_eq_of_const_on_Ioo (ht'.monotone (Nat.le_succ i))
      fun _ hτ ↦ ageDispersion_eq_of_mem_Ioo ht' hτ,
    interdepartureTime_succ, mul_comm]

/-- Partition identity for time-average age dispersion over $(t'_i, t'_{i+1})$ for $2 \le i < n$. -/
theorem timeAvgAgeDispersion_eq_sum_integral (t : ℕ → ℝ) {t' : ℕ → ℝ} (ht' : StrictMono t')
    {n : ℕ} (hn : 2 ≤ n) :
    timeAvgAgeDispersion t t' n =
      (1 / (t' n - t' 2)) *
        ∑ i ∈ Finset.Ico 2 n, ∫ τ in t' i..t' (i + 1), ageDispersion t t' τ := by
  rw [timeAvgAgeDispersion_def,
    (intervalIntegrable_and_integral_eq_sum_Ico hn
      fun i _ ↦ intervalIntegrable_ageDispersion_step t ht' i).2]

/-- Telescoping duration from $t'_2$ to $t'_n$: $t'_n - t'_2 = \sum_{i=2}^{n-1} Y_{i+1}$. -/
theorem sub_delivery_two_eq_sum_interdepartureTime (t' : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    t' n - t' 2 = ∑ i ∈ Finset.Ico 2 n, interdepartureTime t' (i + 1) :=
  sub_delivery_eq_sum_interdepartureTime t' hn

/-- Time-average age dispersion in terms of parallelogram areas:
$\overline{D}_n = (\sum_{i=2}^{n-1} Q_i) / (t'_n - t'_2)$ for $n \ge 2$. -/
theorem timeAvgAgeDispersion_eq_sum_area_div (t : ℕ → ℝ) {t' : ℕ → ℝ} (ht' : StrictMono t')
    {n : ℕ} (hn : 2 ≤ n) :
    timeAvgAgeDispersion t t' n =
      (∑ i ∈ Finset.Ico 2 n, dispersionParallelogramArea t t' i) / (t' n - t' 2) := by
  rw [timeAvgAgeDispersion_eq_sum_integral t ht' hn, one_div_mul_eq_div]; rfl

/-- Closed-form time-average age dispersion:
$\overline{D}_n = (\sum_{i=2}^{n-1} X_i Y_{i+1}) / (\sum_{i=2}^{n-1} Y_{i+1})$ for $n \ge 2$. -/
theorem timeAvgAgeDispersion_eq_sum_mul_div_sum (t : ℕ → ℝ) {t' : ℕ → ℝ} (ht' : StrictMono t')
    {n : ℕ} (hn : 2 ≤ n) :
    timeAvgAgeDispersion t t' n =
      (∑ i ∈ Finset.Ico 2 n, interarrivalTime t i * interdepartureTime t' (i + 1)) /
        (∑ i ∈ Finset.Ico 2 n, interdepartureTime t' (i + 1)) := by
  rw [timeAvgAgeDispersion_eq_sum_area_div t ht' hn,
    sub_delivery_two_eq_sum_interdepartureTime t' hn]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ dispersionParallelogramArea_eq t ht' i

/-! ### Stationary Ergodic Average Age Dispersion and Section II-B Decomposition -/

/-- The stationary ensemble average age dispersion
$\overline{D} = \mathbb{E}[X_i Y_{i+1}] / \mathbb{E}[Y_{i+1}]$ on $(\Omega, P)$. -/
@[nolint defsWithUnderscore]
noncomputable def avgAgeDispersion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : ℕ → Ω → ℝ) (i : ℕ) : ℝ :=
  (∫ ω, X i ω * Y (i + 1) ω ∂P) / (∫ ω, Y (i + 1) ω ∂P)

/-- Definitional expansion of `avgAgeDispersion`. -/
theorem avgAgeDispersion_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : ℕ → Ω → ℝ) (i : ℕ) :
    avgAgeDispersion P X Y i =
      (∫ ω, X i ω * Y (i + 1) ω ∂P) / (∫ ω, Y (i + 1) ω ∂P) := by rfl

/-- Shift-stationarity invariance of `avgAgeDispersion` under a measure-preserving map $T$. -/
theorem avgAgeDispersion_shift_invariant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T : Ω → Ω} (hT : MeasurePreserving T P P) {X Y : ℕ → Ω → ℝ} {i : ℕ}
    (hX : X (i + 1) = X i ∘ T) (hY : Y (i + 2) = Y (i + 1) ∘ T)
    (hXY_meas : AEStronglyMeasurable (fun ω ↦ X i ω * Y (i + 1) ω) P)
    (hY_meas : AEStronglyMeasurable (Y (i + 1)) P) :
    avgAgeDispersion P X Y (i + 1) = avgAgeDispersion P X Y i := by
  unfold avgAgeDispersion
  have h1 : (∫ ω, X (i + 1) ω * Y (i + 1 + 1) ω ∂P) = ∫ ω, X i ω * Y (i + 1) ω ∂P := by
    have hcongr : (fun ω ↦ X (i + 1) ω * Y (i + 1 + 1) ω) =
        fun ω ↦ X i (T ω) * Y (i + 1) (T ω) := by ext ω; simp [hX, hY]
    have hmap := (integral_map hT.measurable.aemeasurable
      (f := fun ω' ↦ X i ω' * Y (i + 1) ω') (by rwa [hT.map_eq])).symm
    rw [hcongr, hmap, hT.map_eq]
  have h2 : (∫ ω, Y (i + 1 + 1) ω ∂P) = ∫ ω, Y (i + 1) ω ∂P := by
    have hcongr : (fun ω ↦ Y (i + 1 + 1) ω) = fun ω ↦ Y (i + 1) (T ω) :=
      funext fun ω ↦ congrFun hY ω
    have hmap := (integral_map hT.measurable.aemeasurable
      (f := Y (i + 1)) (by rwa [hT.map_eq])).symm
    rw [hcongr, hmap, hT.map_eq]
  rw [h1, h2]

/-- **Pathwise Cesàro limit theorem for time-average age dispersion**: if the empirical averages
of $X_i Y_{i+1}$ and $Y_{i+1}$ over $2 \le i < n$ converge to $\mathbb{E}[X_{i_0} Y_{i_0+1}]$ and
$\mathbb{E}[Y_{i_0+1}] \ne 0$, then $\lim_{n \to \infty} \overline{D}_n = \overline{D}$. -/
theorem tendsto_timeAvgAgeDispersion_of_cesaro {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : ℕ → Ω → ℝ) (i₀ : ℕ) {t t' : ℕ → ℝ} (ht' : StrictMono t')
    (hnum : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 2)⁻¹ *
      ∑ i ∈ Finset.Ico 2 n, interarrivalTime t i * interdepartureTime t' (i + 1))
      atTop (𝓝 (∫ ω', X i₀ ω' * Y (i₀ + 1) ω' ∂P)))
    (hden : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 2)⁻¹ *
      ∑ i ∈ Finset.Ico 2 n, interdepartureTime t' (i + 1))
      atTop (𝓝 (∫ ω', Y (i₀ + 1) ω' ∂P)))
    (hden_ne : ∫ ω', Y (i₀ + 1) ω' ∂P ≠ 0) :
    Tendsto (fun n ↦ timeAvgAgeDispersion t t' n) atTop (𝓝 (avgAgeDispersion P X Y i₀)) := by
  refine (hnum.div hden hden_ne).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn2 : 2 ≤ n := by omega
  have hne : (n : ℝ) - 2 ≠ 0 := by have : (3 : ℝ) ≤ n := Nat.cast_le.mpr hn; linarith
  rw [Pi.div_apply, timeAvgAgeDispersion_eq_sum_mul_div_sum t ht' hn2,
    mul_div_mul_left _ _ (inv_ne_zero hne)]

/-- **Stationary ergodic almost-sure convergence of time-average age dispersion**: on a probability
space $(\Omega, P)$ with an ergodic transformation $T : \Omega \to \Omega$, if $X_i$ and $Y_i$ are
generated by shifting along $T$, delivery timestamps are a.s. strictly increasing, and
$X_2 Y_3, Y_3 \in L^1(P)$ with $\mathbb{E}[Y_3] \ne 0$, then
$\lim_{n \to \infty} \overline{D}_n(\omega) = \overline{D}$ for $P$-almost every $\omega$. -/
theorem ae_tendsto_timeAvgAgeDispersion_of_ergodic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → Ω} (hT : Ergodic T P)
    {t t' X Y : ℕ → Ω → ℝ}
    (hX_def : ∀ i ω, X i ω = interarrivalTime (t · ω) i)
    (hY_def : ∀ i ω, Y i ω = interdepartureTime (t' · ω) i)
    (hX_shift : ∀ m ω, X (2 + m) ω = X 2 (T^[m] ω))
    (hY_shift : ∀ m ω, Y (3 + m) ω = Y 3 (T^[m] ω))
    (ht' : ∀ᵐ ω ∂P, StrictMono (t' · ω))
    (hXY_int : Integrable (fun ω ↦ X 2 ω * Y 3 ω) P)
    (hY_int : Integrable (Y 3) P)
    (hY_ne : ∫ ω, Y 3 ω ∂P ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ timeAvgAgeDispersion (t · ω) (t' · ω) n)
      atTop (𝓝 (avgAgeDispersion P X Y 2)) := by
  filter_upwards [ht', hT.ae_tendsto_bochner_birkhoffAverage_integral hXY_int,
    hT.ae_tendsto_bochner_birkhoffAverage_integral hY_int] with ω hω_mono hω_XY hω_Y
  have hnum_sub := hω_XY.comp (tendsto_sub_atTop_nat 2)
  have hden_sub := hω_Y.comp (tendsto_sub_atTop_nat 2)
  refine (hnum_sub.div hden_sub hY_ne).congr' ?_
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hn2 : 2 ≤ n := by omega
  have hsub_ne : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [timeAvgAgeDispersion_eq_sum_mul_div_sum (t · ω) hω_mono hn2]
  have hsum_num :
      (∑ i ∈ Finset.Ico 2 n, interarrivalTime (t · ω) i * interdepartureTime (t' · ω) (i + 1)) =
        birkhoffSum T (fun ω' ↦ X 2 ω' * Y 3 ω') (n - 2) ω := by
    rw [Finset.sum_Ico_eq_sum_range, birkhoffSum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hidx : 2 + m + 1 = 3 + m := by omega
    rw [← hX_def, ← hY_def, hidx, hX_shift m ω, hY_shift m ω]
  have hsum_den :
      (∑ i ∈ Finset.Ico 2 n, interdepartureTime (t' · ω) (i + 1)) =
        birkhoffSum T (Y 3) (n - 2) ω := by
    rw [Finset.sum_Ico_eq_sum_range, birkhoffSum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hidx : 2 + m + 1 = 3 + m := by omega
    rw [← hY_def, hidx, hY_shift m ω]
  simp only [birkhoffAverage, smul_eq_mul, hsum_num, hsum_den]
  exact mul_div_mul_left _ _ (inv_ne_zero hsub_ne)

/-- The system time $T_i = t'_i - t_i$ of the $i$-th delivered status update packet. -/
@[nolint defsWithUnderscore]
def systemTime (t t' : ℕ → ℝ) (i : ℕ) : ℝ := t' i - t i

/-- Definitional expansion of `systemTime`. -/
theorem systemTime_def (t t' : ℕ → ℝ) (i : ℕ) : systemTime t t' i = t' i - t i := by rfl

/-- Sample-path decomposition of the $i$-th interarrival time: $X_i = Y_i + T_{i-1} - T_i$. -/
theorem interarrivalTime_eq_interdepartureTime_add_systemTime_sub (t t' : ℕ → ℝ) (i : ℕ) :
    interarrivalTime t i =
      interdepartureTime t' i + systemTime t t' (i - 1) - systemTime t t' i := by
  unfold interarrivalTime interdepartureTime systemTime; ring

/-- Substitution of $X_i = Y_i + T_{i-1} - T_i$ into the ensemble average age dispersion. -/
theorem avgAgeDispersion_eq_of_interarrival_decomp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y T : ℕ → Ω → ℝ} {i : ℕ}
    (hX : ∀ ω, X i ω = Y i ω + T (i - 1) ω - T i ω)
    (hYY : Integrable (fun ω ↦ Y i ω * Y (i + 1) ω) P)
    (hTY_prev : Integrable (fun ω ↦ T (i - 1) ω * Y (i + 1) ω) P)
    (hTY_curr : Integrable (fun ω ↦ T i ω * Y (i + 1) ω) P) :
    avgAgeDispersion P X Y i =
      ((∫ ω, Y i ω * Y (i + 1) ω ∂P) + (∫ ω, T (i - 1) ω * Y (i + 1) ω ∂P) -
        (∫ ω, T i ω * Y (i + 1) ω ∂P)) / (∫ ω, Y (i + 1) ω ∂P) := by
  unfold avgAgeDispersion
  congr 1
  have hcongr : (∫ ω, X i ω * Y (i + 1) ω ∂P) =
      ∫ ω, ((Y i ω * Y (i + 1) ω + T (i - 1) ω * Y (i + 1) ω) - T i ω * Y (i + 1) ω) ∂P :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by dsimp only; rw [hX ω]; ring)
  have hsum : Integrable (fun ω ↦ Y i ω * Y (i + 1) ω + T (i - 1) ω * Y (i + 1) ω) P :=
    hYY.add hTY_prev
  rw [hcongr, integral_sub hsum hTY_curr, integral_add hYY hTY_prev]

/-- When $X_i = Y_i + T_{i-1} - T_i$, $Y_{i+1}$ is independent of $Y_i$, $T_{i-1}$, and $T_i$,
and $\mathbb{E}[T_{i-1}] = \mathbb{E}[T_i]$, the average age dispersion simplifies to
$\overline{D} = \mathbb{E}[Y_i]$. -/
theorem avgAgeDispersion_eq_integral_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y T : ℕ → Ω → ℝ} {i : ℕ}
    (hX : ∀ ω, X i ω = Y i ω + T (i - 1) ω - T i ω)
    (hYi : Integrable (Y i) P) (hYi1 : Integrable (Y (i + 1)) P)
    (hTprev : Integrable (T (i - 1)) P) (hTcurr : Integrable (T i) P)
    (hind_YY : IndepFun (Y i) (Y (i + 1)) P)
    (hind_Tprev : IndepFun (T (i - 1)) (Y (i + 1)) P)
    (hind_Tcurr : IndepFun (T i) (Y (i + 1)) P)
    (hT_eq : ∫ ω, T (i - 1) ω ∂P = ∫ ω, T i ω ∂P)
    (hY_ne : ∫ ω, Y (i + 1) ω ∂P ≠ 0) :
    avgAgeDispersion P X Y i = ∫ ω, Y i ω ∂P := by
  rw [avgAgeDispersion_eq_of_interarrival_decomp hX (indepFun_integrable_mul_apply hind_YY hYi hYi1)
    (indepFun_integrable_mul_apply hind_Tprev hTprev hYi1)
    (indepFun_integrable_mul_apply hind_Tcurr hTcurr hYi1)]
  rw [indepFun_integral_mul_apply hind_YY hYi hYi1,
    indepFun_integral_mul_apply hind_Tprev hTprev hYi1,
    indepFun_integral_mul_apply hind_Tcurr hTcurr hYi1, hT_eq, add_sub_cancel_right,
    mul_div_cancel_right₀ _ hY_ne]

end Papers.arxiv_2608_01006

