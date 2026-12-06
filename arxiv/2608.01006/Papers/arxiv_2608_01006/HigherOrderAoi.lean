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

import PaperLib.Dynamics.Birkhoff.BochnerErgodic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.Integration

/-!
# Higher-Order Age Dispersion and Higher-Order AoI

This module formalizes Section III of arXiv:2608.01006 (v1), building on
`Papers.arxiv_2608_01006.AgeDispersion`:

- **Higher-order age dispersion**: $k$-th order age dispersion
  $D^{(k)}(\tau) = t_{N(\tau)} - t_{N(\tau)-k}$, prior age dispersion
  $D_j(\tau) = t_{N(\tau)-j+1} - t_{N(\tau)-j}$, telescoping sum
  $D^{(k)}(\tau) = \sum_{j=1}^k D_j(\tau)$, parallelogram areas
  $Q_i^j = \int_{t'_i}^{t'_{i+1}} D_j(\tau)\,\mathrm{d}\tau = Y_{i+1} X_{i-j+1}$, finite-horizon
  averages $\overline{D}_n^{(k)}$, and $P$-a.e. ergodic convergence to $\overline{D}^{(k)}$.
- **Higher-order AoI**: $k$-th order AoI $\Delta^{(k)}(\tau) = \tau - t_{N(\tau)-(k-1)}$,
  sample-path decomposition $\Delta^{(k)}(\tau) = \Delta(\tau) + D^{(k-1)}(\tau)$, finite-horizon
  averages $\overline{\Delta}_{k,n}$ and $\overline{\Delta}_n^{(k)}$, $P$-a.e. ergodic convergence
  to $\Delta$ and $\Delta^{(k)} = \Delta + \overline{D}^{(k-1)}$, and stationary reduction
  $\overline{D}^{(k-1)} = (k - 1)\mathbb{E}[Y]$.

## Main declarations

- Higher-order age dispersion: `kthAgeDispersion`, `timeAvgKthAgeDispersion`,
  `priorAgeDispersion`, `priorParallelogramArea`, `kthAgeDispersion_eq_sum_priorAgeDispersion`,
  `priorParallelogramArea_eq`, `timeAvgKthAgeDispersion_eq_integral_sum`,
  `timeAvgKthAgeDispersion_eq_sum_sum_integral`, `timeAvgKthAgeDispersion_eq_sum_mul_div_sum`,
  `avgKthAgeDispersion`, `tendsto_timeAvgKthAgeDispersion_of_cesaro`,
  `ae_tendsto_timeAvgKthAgeDispersion_of_ergodic`.
- Higher-order AoI: `kthAoiProcess`, `aoiProcess_nonneg`, `kthAoiProcess_nonneg`,
  `kthAoiProcess_eq_aoiProcess_add_kthAgeDispersion`, `timeAvgAoiFrom`, `timeAvgKthAoi`,
  `integral_aoiProcess_eq`, `timeAvgAoiFrom_eq_sum_div`,
  `timeAvgKthAoi_eq_timeAvgAoiFrom_add_timeAvgKthAgeDispersion`, `avgAoi`, `avgKthAoi`,
  `avgKthAoi_eq_avgAoi_add_avgKthAgeDispersion`, `avgAoi_le_avgKthAoi`,
  `avgKthAgeDispersion_le_avgKthAoi`, `ae_tendsto_timeAvgAoiFrom_of_ergodic`,
  `ae_tendsto_timeAvgKthAoi_of_ergodic`, `avgKthAgeDispersion_eq_sub_one_mul_integral`,
  `avgKthAoi_eq_avgAoi_add_sub_one_mul_integral`.

## Source correspondence

Corresponds to `Age_Dispersion.tex` (Section III, lines 322–484, Figure 3):
Eqs. (11)–(20) (`Age_Dispersion.tex:329-389`), Definition 1 (`Age_Dispersion.tex:424`),
Lemma 1 (`Age_Dispersion.tex:429`), Remark 2 (`Age_Dispersion.tex:439`), and
Eq. (23) (`Age_Dispersion.tex:476`).

## Formalization notes

None.
-/

public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2608_01006

/-! ### Section III: $k$-th Order Age Dispersion and Prior Age Dispersions -/

/-- The $k$-th order age dispersion $D^{(k)}(\tau) = t_{N(\tau)} - t_{N(\tau)-k}$ at time $\tau$. -/
@[nolint defsWithUnderscore]
noncomputable def kthAgeDispersion (t t' : ℕ → ℝ) (k : ℕ) (τ : ℝ) : ℝ :=
  t (mostRecentIndex t' τ) - t (mostRecentIndex t' τ - k)

/-- Definitional expansion of `kthAgeDispersion`. -/
theorem kthAgeDispersion_def (t t' : ℕ → ℝ) (k : ℕ) (τ : ℝ) :
    kthAgeDispersion t t' k τ = t (mostRecentIndex t' τ) - t (mostRecentIndex t' τ - k) := by rfl

/-- At order $k = 0$, the $0$-th order age dispersion is identically zero. -/
@[simp, grind =]
theorem kthAgeDispersion_zero (t t' : ℕ → ℝ) (τ : ℝ) :
    kthAgeDispersion t t' 0 τ = 0 := by simp [kthAgeDispersion]

/-- At order $k = 1$, $D^{(1)}(\tau) = D(\tau)$. -/
@[simp, grind =]
theorem kthAgeDispersion_one (t t' : ℕ → ℝ) (τ : ℝ) :
    kthAgeDispersion t t' 1 τ = ageDispersion t t' τ := by
  rw [kthAgeDispersion_def, ageDispersion_def]

/-- For nondecreasing generation timestamps $t$, $D^{(k)}(\tau) \ge 0$. -/
theorem kthAgeDispersion_nonneg {t t' : ℕ → ℝ} (ht : Monotone t) (k : ℕ) (τ : ℝ) :
    0 ≤ kthAgeDispersion t t' k τ :=
  sub_nonneg.mpr (ht (Nat.sub_le (mostRecentIndex t' τ) k))

/-- The finite-horizon time-average $k$-th order age dispersion
$\overline{D}_n^{(k)} = \frac{1}{t'_n - t'_{k+1}}
\int_{t'_{k+1}}^{t'_n} D^{(k)}(\tau)\,\mathrm{d}\tau$. -/
@[nolint defsWithUnderscore]
noncomputable def timeAvgKthAgeDispersion (t t' : ℕ → ℝ) (k n : ℕ) : ℝ :=
  (1 / (t' n - t' (k + 1))) * ∫ τ in t' (k + 1)..t' n, kthAgeDispersion t t' k τ

/-- Definitional expansion of `timeAvgKthAgeDispersion`. -/
theorem timeAvgKthAgeDispersion_def (t t' : ℕ → ℝ) (k n : ℕ) :
    timeAvgKthAgeDispersion t t' k n =
      (1 / (t' n - t' (k + 1))) * ∫ τ in t' (k + 1)..t' n, kthAgeDispersion t t' k τ := by rfl

/-- At order $k = 1$, $\overline{D}_n^{(1)} = \overline{D}_n$. -/
@[simp, grind =]
theorem timeAvgKthAgeDispersion_one (t t' : ℕ → ℝ) (n : ℕ) :
    timeAvgKthAgeDispersion t t' 1 n = timeAvgAgeDispersion t t' n := by
  rw [timeAvgKthAgeDispersion_def, timeAvgAgeDispersion_def]
  simp only [Nat.reduceAdd, kthAgeDispersion_one]

/-- The $j$-th prior age dispersion $D_j(\tau) = t_{N(\tau)-j+1} - t_{N(\tau)-j}$ at time $\tau$. -/
@[nolint defsWithUnderscore]
noncomputable def priorAgeDispersion (t t' : ℕ → ℝ) (j : ℕ) (τ : ℝ) : ℝ :=
  t (mostRecentIndex t' τ - j + 1) - t (mostRecentIndex t' τ - j)

/-- Definitional expansion of `priorAgeDispersion`. -/
theorem priorAgeDispersion_def (t t' : ℕ → ℝ) (j : ℕ) (τ : ℝ) :
    priorAgeDispersion t t' j τ =
      t (mostRecentIndex t' τ - j + 1) - t (mostRecentIndex t' τ - j) := by rfl

/-- Whenever $N(\tau) \ge 1$, the first prior age dispersion $D_1(\tau)$ equals $D(\tau)$. -/
theorem priorAgeDispersion_one {t t' : ℕ → ℝ} {τ : ℝ} (h : 1 ≤ mostRecentIndex t' τ) :
    priorAgeDispersion t t' 1 τ = ageDispersion t t' τ := by
  rw [priorAgeDispersion_def, ageDispersion_def, Nat.sub_add_cancel h]

/-- The parallelogram area $Q_i^j = \int_{t'_i}^{t'_{i+1}} D_j(\tau)\,\mathrm{d}\tau$ over
$(t'_i, t'_{i+1})$. -/
@[nolint defsWithUnderscore]
noncomputable def priorParallelogramArea (t t' : ℕ → ℝ) (i j : ℕ) : ℝ :=
  ∫ τ in t' i..t' (i + 1), priorAgeDispersion t t' j τ

/-- Definitional expansion of `priorParallelogramArea`. -/
theorem priorParallelogramArea_def (t t' : ℕ → ℝ) (i j : ℕ) :
    priorParallelogramArea t t' i j =
      ∫ τ in t' i..t' (i + 1), priorAgeDispersion t t' j τ := by rfl

/-- Telescoping decomposition $D^{(k)}(\tau) = \sum_{j=1}^k D_j(\tau)$ whenever $k \le N(\tau)$. -/
theorem kthAgeDispersion_eq_sum_priorAgeDispersion (t t' : ℕ → ℝ) {k : ℕ} {τ : ℝ}
    (hk : k ≤ mostRecentIndex t' τ) :
    kthAgeDispersion t t' k τ = ∑ j ∈ Finset.Icc 1 k, priorAgeDispersion t t' j τ := by
  induction k with
  | zero => simp
  | succ m ihm =>
    rw [Finset.sum_Icc_succ_top (Nat.le_add_left 1 m), ← ihm (Nat.le_of_succ_le hk)]
    unfold kthAgeDispersion priorAgeDispersion
    have hidx : mostRecentIndex t' τ - (m + 1) + 1 = mostRecentIndex t' τ - m := by omega
    rw [hidx]; ring

/-- Under strictly increasing delivery timestamps $t'$, if $t'_k \le \tau < t'_M$, then
$D^{(k)}(\tau) = \sum_{j=1}^k D_j(\tau)$. -/
theorem kthAgeDispersion_eq_sum_priorAgeDispersion_of_strictMono (t : ℕ → ℝ) {t' : ℕ → ℝ}
    (ht' : StrictMono t') {k M : ℕ} {τ : ℝ} (hτ : t' k ≤ τ) (hM : τ < t' M) :
    kthAgeDispersion t t' k τ = ∑ j ∈ Finset.Icc 1 k, priorAgeDispersion t t' j τ :=
  kthAgeDispersion_eq_sum_priorAgeDispersion t t' (le_mostRecentIndex_of_strictMono ht' hτ hM)

/-- Under strictly increasing delivery timestamps $t'$, for $j \le i$ and
$\tau \in [t'_i, t'_{i+1})$, $D_j(\tau) = X_{i-j+1}$. -/
theorem priorAgeDispersion_eq_of_mem_Ico (t : ℕ → ℝ) {t' : ℕ → ℝ} (ht' : StrictMono t')
    {i j : ℕ} (hji : j ≤ i) {τ : ℝ} (hτ : τ ∈ Set.Ico (t' i) (t' (i + 1))) :
    priorAgeDispersion t t' j τ = interarrivalTime t (i - j + 1) := by
  rw [priorAgeDispersion_def, mostRecentIndex_eq_of_mem_Ico ht' hτ, interarrivalTime_def]
  have hidx : i - j + 1 - 1 = i - j := by omega
  rw [hidx]

/-- Under strictly increasing delivery timestamps $t'$, for $j \le i$ and
$\tau \in (t'_i, t'_{i+1})$, $D_j(\tau) = X_{i-j+1}$. -/
theorem priorAgeDispersion_eq_of_mem_Ioo (t : ℕ → ℝ) {t' : ℕ → ℝ} (ht' : StrictMono t')
    {i j : ℕ} (hji : j ≤ i) {τ : ℝ} (hτ : τ ∈ Set.Ioo (t' i) (t' (i + 1))) :
    priorAgeDispersion t t' j τ = interarrivalTime t (i - j + 1) :=
  priorAgeDispersion_eq_of_mem_Ico t ht' hji ⟨hτ.1.le, hτ.2⟩

/-- Under strictly increasing delivery timestamps $t'$, $D_j(\tau)$ is interval integrable on
$[t'_i, t'_{i+1}]$. -/
theorem intervalIntegrable_priorAgeDispersion_step (t : ℕ → ℝ) {t' : ℕ → ℝ}
    (ht' : StrictMono t') (i j : ℕ) :
    IntervalIntegrable (priorAgeDispersion t t' j) volume (t' i) (t' (i + 1)) :=
  intervalIntegrable_of_const_on_Ioo (ht'.monotone (Nat.le_succ i))
    fun τ hτ ↦ by rw [priorAgeDispersion_def, mostRecentIndex_eq_of_mem_Ioo ht' hτ]

/-- Under strictly increasing $t'$, $D_j(\tau)$ is interval integrable on $[t'_a, t'_b]$. -/
theorem intervalIntegrable_priorAgeDispersion (t : ℕ → ℝ) {t' : ℕ → ℝ} (ht' : StrictMono t')
    (j a b : ℕ) : IntervalIntegrable (priorAgeDispersion t t' j) volume (t' a) (t' b) :=
  (le_total a b).elim
    (fun h ↦ (intervalIntegrable_and_integral_eq_sum_Ico h
      fun i _ ↦ intervalIntegrable_priorAgeDispersion_step t ht' i j).1)
    (fun h ↦ (intervalIntegrable_and_integral_eq_sum_Ico h
      fun i _ ↦ intervalIntegrable_priorAgeDispersion_step t ht' i j).1.symm)

/-- Under strictly increasing $t'$, $Q_i^j = Y_{i+1} X_{i-j+1}$ for $j \le i$. -/
theorem priorParallelogramArea_eq (t : ℕ → ℝ) {t' : ℕ → ℝ} (ht' : StrictMono t')
    {i j : ℕ} (hji : j ≤ i) :
    priorParallelogramArea t t' i j =
      interdepartureTime t' (i + 1) * interarrivalTime t (i - j + 1) := by
  rw [priorParallelogramArea_def,
    intervalIntegral_eq_of_const_on_Ioo (ht'.monotone (Nat.le_succ i))
      fun _ hτ ↦ priorAgeDispersion_eq_of_mem_Ioo t ht' hji hτ,
    interdepartureTime_succ]

/-- For $i \ge 1$ and strictly increasing delivery timestamps $t'$, $Q_i^1 = Q_i$. -/
theorem priorParallelogramArea_one (t : ℕ → ℝ) {t' : ℕ → ℝ} (ht' : StrictMono t')
    {i : ℕ} (hi : 1 ≤ i) :
    priorParallelogramArea t t' i 1 = dispersionParallelogramArea t t' i := by
  rw [priorParallelogramArea_eq t ht' hi, dispersionParallelogramArea_eq t ht' i,
    Nat.sub_add_cancel hi, mul_comm]

/-- Under strictly increasing $t'$, $D^{(k)}(\tau)$ is interval integrable on
$[t'_i, t'_{i+1}]$. -/
theorem intervalIntegrable_kthAgeDispersion_step (t : ℕ → ℝ) {t' : ℕ → ℝ}
    (ht' : StrictMono t') (k i : ℕ) :
    IntervalIntegrable (kthAgeDispersion t t' k) volume (t' i) (t' (i + 1)) :=
  intervalIntegrable_of_const_on_Ioo (ht'.monotone (Nat.le_succ i))
    fun τ hτ ↦ by rw [kthAgeDispersion_def, mostRecentIndex_eq_of_mem_Ioo ht' hτ]

/-- Under strictly increasing $t'$, $D^{(k)}(\tau)$ is interval integrable on $[t'_a, t'_b]$. -/
theorem intervalIntegrable_kthAgeDispersion (t : ℕ → ℝ) {t' : ℕ → ℝ} (ht' : StrictMono t')
    (k a b : ℕ) : IntervalIntegrable (kthAgeDispersion t t' k) volume (t' a) (t' b) :=
  (le_total a b).elim
    (fun h ↦ (intervalIntegrable_and_integral_eq_sum_Ico h
      fun i _ ↦ intervalIntegrable_kthAgeDispersion_step t ht' k i).1)
    (fun h ↦ (intervalIntegrable_and_integral_eq_sum_Ico h
      fun i _ ↦ intervalIntegrable_kthAgeDispersion_step t ht' k i).1.symm)

private lemma intervalIntegrable_sum_priorAgeDispersion_step (t : ℕ → ℝ) {t' : ℕ → ℝ}
    (ht' : StrictMono t') (k i : ℕ) :
    IntervalIntegrable (fun τ ↦ ∑ j ∈ Finset.Icc 1 k, priorAgeDispersion t t' j τ)
      volume (t' i) (t' (i + 1)) :=
  intervalIntegrable_finset_sum (Finset.Icc 1 k)
    fun j _ ↦ intervalIntegrable_priorAgeDispersion_step t ht' i j

private lemma integral_kthAgeDispersion_step_eq_integral_sum (t : ℕ → ℝ) {t' : ℕ → ℝ}
    (ht' : StrictMono t') {k i : ℕ} (hki : k ≤ i) :
    (∫ τ in t' i..t' (i + 1), kthAgeDispersion t t' k τ) =
      ∫ τ in t' i..t' (i + 1), ∑ j ∈ Finset.Icc 1 k, priorAgeDispersion t t' j τ :=
  intervalIntegral_eq_of_eq_on_Ioo (ht'.monotone (Nat.le_succ i)) fun _ hτ ↦
    kthAgeDispersion_eq_sum_priorAgeDispersion t t'
      (by rw [mostRecentIndex_eq_of_mem_Ioo ht' hτ]; exact hki)

/-- Telescoping integral representation of $\overline{D}_n^{(k)}$ for $n \ge k + 1$. -/
theorem timeAvgKthAgeDispersion_eq_integral_sum (t : ℕ → ℝ) {t' : ℕ → ℝ} (ht' : StrictMono t')
    {k n : ℕ} (hn : k + 1 ≤ n) :
    timeAvgKthAgeDispersion t t' k n =
      (1 / (t' n - t' (k + 1))) *
        ∫ τ in t' (k + 1)..t' n, ∑ j ∈ Finset.Icc 1 k, priorAgeDispersion t t' j τ := by
  rw [timeAvgKthAgeDispersion_def,
    (intervalIntegrable_and_integral_eq_sum_Ico hn
      fun i _ ↦ intervalIntegrable_kthAgeDispersion_step t ht' k i).2,
    (intervalIntegrable_and_integral_eq_sum_Ico hn
      fun i _ ↦ intervalIntegrable_sum_priorAgeDispersion_step t ht' k i).2]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ integral_kthAgeDispersion_step_eq_integral_sum t ht'
    (by have := (Finset.mem_Ico.mp hi).1; omega)

/-- Double-sum integral partition of $\overline{D}_n^{(k)}$ over $(t'_i, t'_{i+1})$ for
$k + 1 \le i < n$. -/
theorem timeAvgKthAgeDispersion_eq_sum_sum_integral (t : ℕ → ℝ) {t' : ℕ → ℝ}
    (ht' : StrictMono t') {k n : ℕ} (hn : k + 1 ≤ n) :
    timeAvgKthAgeDispersion t t' k n =
      (1 / (t' n - t' (k + 1))) *
        ∑ i ∈ Finset.Ico (k + 1) n,
          ∑ j ∈ Finset.Icc 1 k, ∫ τ in t' i..t' (i + 1), priorAgeDispersion t t' j τ := by
  rw [timeAvgKthAgeDispersion_eq_integral_sum t ht' hn,
    (intervalIntegrable_and_integral_eq_sum_Ico hn
      fun i _ ↦ intervalIntegrable_sum_priorAgeDispersion_step t ht' k i).2]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral_finset_sum (Finset.Icc 1 k)
    fun j _ ↦ intervalIntegrable_priorAgeDispersion_step t ht' i j

/-- Telescoping duration $t'_n - t'_{k+1} = \sum_{i=k+1}^{n-1} Y_{i+1}$ for $n \ge k + 1$. -/
theorem sub_delivery_succ_eq_sum_interdepartureTime (t' : ℕ → ℝ) {k n : ℕ} (hn : k + 1 ≤ n) :
    t' n - t' (k + 1) = ∑ i ∈ Finset.Ico (k + 1) n, interdepartureTime t' (i + 1) :=
  sub_delivery_eq_sum_interdepartureTime t' hn

/-- Closed-form expression of $\overline{D}_n^{(k)}$ for $n \ge k + 1$. -/
theorem timeAvgKthAgeDispersion_eq_sum_mul_div_sum (t : ℕ → ℝ) {t' : ℕ → ℝ}
    (ht' : StrictMono t') {k n : ℕ} (hn : k + 1 ≤ n) :
    timeAvgKthAgeDispersion t t' k n =
      (∑ i ∈ Finset.Ico (k + 1) n,
        ∑ j ∈ Finset.Icc 1 k, interdepartureTime t' (i + 1) * interarrivalTime t (i - j + 1)) /
      (∑ i ∈ Finset.Ico (k + 1) n, interdepartureTime t' (i + 1)) := by
  rw [timeAvgKthAgeDispersion_eq_sum_sum_integral t ht' hn, one_div_mul_eq_div,
    sub_delivery_succ_eq_sum_interdepartureTime t' hn]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦
    priorParallelogramArea_eq t ht'
      (by have := (Finset.mem_Ico.mp hi).1; have := (Finset.mem_Icc.mp hj).2; omega)

/-! ### Stationary Ergodic Average $k$-th Order Age Dispersion -/

/-- The stationary ensemble average $k$-th order age dispersion
$\overline{D}^{(k)} = \mathbb{E}[Y_{i+1} \sum_{j=1}^k X_{i-j+1}] / \mathbb{E}[Y_{i+1}]$. -/
@[nolint defsWithUnderscore]
noncomputable def avgKthAgeDispersion {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : ℕ → Ω → ℝ) (k i : ℕ) : ℝ :=
  (∫ ω, Y (i + 1) ω * (∑ j ∈ Finset.Icc 1 k, X (i - j + 1) ω) ∂P) / (∫ ω, Y (i + 1) ω ∂P)

/-- Definitional expansion of `avgKthAgeDispersion`. -/
theorem avgKthAgeDispersion_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : ℕ → Ω → ℝ) (k i : ℕ) :
    avgKthAgeDispersion P X Y k i =
      (∫ ω, Y (i + 1) ω * (∑ j ∈ Finset.Icc 1 k, X (i - j + 1) ω) ∂P) /
        (∫ ω, Y (i + 1) ω ∂P) := by rfl

/-- At order $k = 0$, $\overline{D}^{(0)} = 0$. -/
@[simp, grind =]
theorem avgKthAgeDispersion_zero {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : ℕ → Ω → ℝ) (i : ℕ) :
    avgKthAgeDispersion P X Y 0 i = 0 := by simp [avgKthAgeDispersion]

/-- At order $k = 1$ and $i \ge 1$, $\overline{D}^{(1)} = \overline{D}$. -/
@[simp]
theorem avgKthAgeDispersion_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : ℕ → Ω → ℝ) {i : ℕ} (hi : 1 ≤ i) :
    avgKthAgeDispersion P X Y 1 i = avgAgeDispersion P X Y i := by
  rw [avgKthAgeDispersion_def, avgAgeDispersion_def]; congr 1
  exact integral_congr_ae (Eventually.of_forall fun _ ↦ by simp [Nat.sub_add_cancel hi, mul_comm])

/-- **Pathwise Cesàro limit theorem for time-average $k$-th order age dispersion**. -/
theorem tendsto_timeAvgKthAgeDispersion_of_cesaro {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X Y : ℕ → Ω → ℝ) (k i₀ : ℕ) {t t' : ℕ → ℝ} (ht' : StrictMono t')
    (hnum : Tendsto (fun n : ℕ ↦ ((n : ℝ) - (k + 1 : ℝ))⁻¹ *
      ∑ i ∈ Finset.Ico (k + 1) n,
        ∑ j ∈ Finset.Icc 1 k, interdepartureTime t' (i + 1) * interarrivalTime t (i - j + 1))
      atTop (𝓝 (∫ ω', Y (i₀ + 1) ω' * (∑ j ∈ Finset.Icc 1 k, X (i₀ - j + 1) ω') ∂P)))
    (hden : Tendsto (fun n : ℕ ↦ ((n : ℝ) - (k + 1 : ℝ))⁻¹ *
      ∑ i ∈ Finset.Ico (k + 1) n, interdepartureTime t' (i + 1))
      atTop (𝓝 (∫ ω', Y (i₀ + 1) ω' ∂P)))
    (hden_ne : ∫ ω', Y (i₀ + 1) ω' ∂P ≠ 0) :
    Tendsto (fun n ↦ timeAvgKthAgeDispersion t t' k n)
      atTop (𝓝 (avgKthAgeDispersion P X Y k i₀)) := by
  refine (hnum.div hden hden_ne).congr' ?_
  filter_upwards [eventually_ge_atTop (k + 2)] with n hn
  have hne : (n : ℝ) - (k + 1 : ℝ) ≠ 0 := by
    have : ((k + 2 : ℕ) : ℝ) ≤ n := Nat.cast_le.mpr hn; push_cast at this; linarith
  rw [Pi.div_apply, timeAvgKthAgeDispersion_eq_sum_mul_div_sum t ht' (by omega),
    mul_div_mul_left _ _ (inv_ne_zero hne)]

/-- **Stationary ergodic almost-sure convergence of time-average $k$-th order age dispersion**. -/
theorem ae_tendsto_timeAvgKthAgeDispersion_of_ergodic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → Ω} (hT : Ergodic T P)
    {t t' X Y : ℕ → Ω → ℝ} {k : ℕ}
    (hX_def : ∀ i ω, X i ω = interarrivalTime (t · ω) i)
    (hY_def : ∀ i ω, Y i ω = interdepartureTime (t' · ω) i)
    (hX_shift : ∀ j ∈ Finset.Icc 1 k, ∀ m ω,
      X (k + 1 - j + 1 + m) ω = X (k + 1 - j + 1) (T^[m] ω))
    (hY_shift : ∀ m ω, Y (k + 2 + m) ω = Y (k + 2) (T^[m] ω))
    (ht' : ∀ᵐ ω ∂P, StrictMono (t' · ω))
    (hXY_int : Integrable
      (fun ω ↦ Y (k + 2) ω * ∑ j ∈ Finset.Icc 1 k, X (k + 1 - j + 1) ω) P)
    (hY_int : Integrable (Y (k + 2)) P)
    (hY_ne : ∫ ω, Y (k + 2) ω ∂P ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ timeAvgKthAgeDispersion (t · ω) (t' · ω) k n)
      atTop (𝓝 (avgKthAgeDispersion P X Y k (k + 1))) := by
  filter_upwards [ht', hT.ae_tendsto_bochner_birkhoffAverage_integral hXY_int,
    hT.ae_tendsto_bochner_birkhoffAverage_integral hY_int] with ω hω_mono hω_XY hω_Y
  refine ((hω_XY.comp (tendsto_sub_atTop_nat (k + 1))).div
    (hω_Y.comp (tendsto_sub_atTop_nat (k + 1))) hY_ne).congr' ?_
  filter_upwards [eventually_ge_atTop (k + 2)] with n hn
  have hsub_ne : ((n - (k + 1) : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [timeAvgKthAgeDispersion_eq_sum_mul_div_sum (t · ω) hω_mono (by omega)]
  have hsum_num :
      (∑ i ∈ Finset.Ico (k + 1) n, ∑ j ∈ Finset.Icc 1 k,
          interdepartureTime (t' · ω) (i + 1) * interarrivalTime (t · ω) (i - j + 1)) =
        birkhoffSum T (fun ω' ↦ Y (k + 2) ω' * ∑ j ∈ Finset.Icc 1 k, X (k + 1 - j + 1) ω')
          (n - (k + 1)) ω := by
    rw [Finset.sum_Ico_eq_sum_range, birkhoffSum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [← Finset.mul_sum, ← hY_def, show k + 1 + m + 1 = k + 2 + m by omega, hY_shift m ω]
    congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have := (Finset.mem_Icc.mp hj).2
    rw [← hX_def, show k + 1 + m - j + 1 = k + 1 - j + 1 + m by omega, hX_shift j hj m ω]
  have hsum_den :
      (∑ i ∈ Finset.Ico (k + 1) n, interdepartureTime (t' · ω) (i + 1)) =
        birkhoffSum T (Y (k + 2)) (n - (k + 1)) ω := by
    rw [Finset.sum_Ico_eq_sum_range, birkhoffSum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [← hY_def, show k + 1 + m + 1 = k + 2 + m by omega, hY_shift m ω]
  simp only [birkhoffAverage, smul_eq_mul, hsum_num, hsum_den]
  exact mul_div_mul_left _ _ (inv_ne_zero hsub_ne)

/-! ### $k$-th Order Age of Information, Fundamental Decomposition, and Stationary Reduction -/

/-- The $k$-th order Age of Information (AoI) process
$\Delta^{(k)}(\tau) = \tau - t_{N(\tau)-(k-1)}$ at time $\tau$. -/
@[nolint defsWithUnderscore]
noncomputable def kthAoiProcess (t t' : ℕ → ℝ) (k : ℕ) (τ : ℝ) : ℝ :=
  τ - t (mostRecentIndex t' τ - (k - 1))

/-- Definitional expansion of `kthAoiProcess`. -/
theorem kthAoiProcess_def (t t' : ℕ → ℝ) (k : ℕ) (τ : ℝ) :
    kthAoiProcess t t' k τ = τ - t (mostRecentIndex t' τ - (k - 1)) := by rfl

/-- At order $k = 1$, $\Delta^{(1)}(\tau) = \Delta(\tau)$. -/
@[simp, grind =]
theorem kthAoiProcess_one (t t' : ℕ → ℝ) (τ : ℝ) :
    kthAoiProcess t t' 1 τ = aoiProcess t t' τ := by
  rw [kthAoiProcess_def, aoiProcess_def, Nat.sub_self, Nat.sub_zero]

/-- Sample-path decomposition: $\Delta^{(k)}(\tau) = \Delta(\tau) + D^{(k-1)}(\tau)$. -/
theorem kthAoiProcess_eq_aoiProcess_add_kthAgeDispersion (t t' : ℕ → ℝ) (k : ℕ) (τ : ℝ) :
    kthAoiProcess t t' k τ = aoiProcess t t' τ + kthAgeDispersion t t' (k - 1) τ := by
  rw [kthAoiProcess_def, aoiProcess_def, kthAgeDispersion_def]; ring

/-- At order $k = 2$, $\Delta^{(2)}(\tau) = \Delta(\tau) + D(\tau)$. -/
theorem kthAoiProcess_two (t t' : ℕ → ℝ) (τ : ℝ) :
    kthAoiProcess t t' 2 τ = aoiProcess t t' τ + ageDispersion t t' τ := by
  rw [kthAoiProcess_eq_aoiProcess_add_kthAgeDispersion]
  exact congrArg (aoiProcess t t' τ + ·) (kthAgeDispersion_one t t' τ)

/-- Under causality $t_m \le t'_m$ and $t'_0 \le \tau$, the AoI satisfies
$\Delta(\tau) \ge 0$. -/
theorem aoiProcess_nonneg {t t' : ℕ → ℝ} (hca : ∀ m, t m ≤ t' m) {τ : ℝ} (h0 : t' 0 ≤ τ) :
    0 ≤ aoiProcess t t' τ := by
  rw [aoiProcess_def, sub_nonneg]
  by_cases hbdd : BddAbove {m : ℕ | t' m ≤ τ}
  · exact (hca _).trans (delivery_mostRecentIndex_le h0 hbdd)
  · rw [mostRecentIndex_def, Nat.sSup_of_not_bddAbove hbdd]; exact (hca 0).trans h0

/-- Under nondecreasing $t$, strictly increasing $t'$, causality $t_m \le t'_m$, and
$t'_{k-1} \le \tau$, the $k$-th order AoI satisfies $\Delta^{(k)}(\tau) \ge 0$. -/
theorem kthAoiProcess_nonneg {t t' : ℕ → ℝ} (ht : Monotone t) (ht' : StrictMono t')
    (hca : ∀ m, t m ≤ t' m) {k : ℕ} {τ : ℝ} (hk : t' (k - 1) ≤ τ) :
    0 ≤ kthAoiProcess t t' k τ := by
  rw [kthAoiProcess_eq_aoiProcess_add_kthAgeDispersion]
  exact add_nonneg (aoiProcess_nonneg hca ((ht'.monotone (Nat.zero_le _)).trans hk))
    (kthAgeDispersion_nonneg ht (k - 1) τ)

/-- Under strictly increasing delivery timestamps $t'$, $\Delta(\tau)$ is interval integrable on
$[t'_i, t'_{i+1}]$. -/
theorem intervalIntegrable_aoiProcess_step (t : ℕ → ℝ) {t' : ℕ → ℝ} (ht' : StrictMono t')
    (i : ℕ) : IntervalIntegrable (aoiProcess t t') volume (t' i) (t' (i + 1)) :=
  intervalIntegrable_of_eq_on_Ioo (ht'.monotone (Nat.le_succ i))
    (fun _ hτ ↦ aoiProcess_eq_of_mem_Ioo ht' hτ)
    ((Continuous.sub continuous_id' continuous_const).intervalIntegrable _ _)

/-- Under strictly increasing delivery timestamps $t'$, $\Delta(\tau)$ is interval integrable
between any two delivery instants $t'_a$ and $t'_b$. -/
theorem intervalIntegrable_aoiProcess (t : ℕ → ℝ) {t' : ℕ → ℝ} (ht' : StrictMono t')
    (a b : ℕ) : IntervalIntegrable (aoiProcess t t') volume (t' a) (t' b) := by
  rcases le_total a b with hab | hba
  · exact (intervalIntegrable_and_integral_eq_sum_Ico hab
      fun i _ ↦ intervalIntegrable_aoiProcess_step t ht' i).1
  · exact (intervalIntegrable_and_integral_eq_sum_Ico hba
      fun i _ ↦ intervalIntegrable_aoiProcess_step t ht' i).1.symm

/-- Trapezoid area formula for the integral of $\Delta(\tau)$ over $(t'_i, t'_{i+1})$:
$\int_{t'_i}^{t'_{i+1}} \Delta(\tau)\,\mathrm{d}\tau = T_i Y_{i+1} + \frac{1}{2} Y_{i+1}^2$. -/
theorem integral_aoiProcess_eq (t : ℕ → ℝ) {t' : ℕ → ℝ} (ht' : StrictMono t') (i : ℕ) :
    (∫ τ in t' i..t' (i + 1), aoiProcess t t' τ) =
      systemTime t t' i * interdepartureTime t' (i + 1) +
        interdepartureTime t' (i + 1) ^ 2 / 2 := by
  rw [intervalIntegral_eq_of_eq_on_Ioo (ht'.monotone (Nat.le_succ i))
    fun _ hτ ↦ aoiProcess_eq_of_mem_Ioo ht' hτ]
  have hderiv : ∀ x ∈ Set.uIcc (t' i) (t' (i + 1)),
      HasDerivAt (fun τ : ℝ ↦ (τ - t i) * (τ - t i) / 2) (x - t i) x := by
    intro x _
    have h1 : HasDerivAt (fun τ : ℝ ↦ τ - t i) 1 x := (hasDerivAt_id x).sub_const (t i)
    convert (h1.mul h1).div_const 2 using 1; ring
  have hint : IntervalIntegrable (fun τ : ℝ ↦ τ - t i) volume (t' i) (t' (i + 1)) :=
    (Continuous.sub continuous_id' continuous_const).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    systemTime_def, interdepartureTime_succ]
  ring

/-- The finite-horizon time-average AoI over $(t'_k, t'_n)$. -/
@[nolint defsWithUnderscore]
noncomputable def timeAvgAoiFrom (t t' : ℕ → ℝ) (k n : ℕ) : ℝ :=
  (1 / (t' n - t' k)) * ∫ τ in t' k..t' n, aoiProcess t t' τ

/-- Definitional expansion of `timeAvgAoiFrom`. -/
theorem timeAvgAoiFrom_def (t t' : ℕ → ℝ) (k n : ℕ) :
    timeAvgAoiFrom t t' k n =
      (1 / (t' n - t' k)) * ∫ τ in t' k..t' n, aoiProcess t t' τ := by rfl

/-- Closed-form expression of the finite-horizon time-average AoI $\overline{\Delta}_{k,n}$ over
$(t'_k, t'_n)$ in terms of system times $T_i$ and interdeparture times $Y_{i+1}$:
$\overline{\Delta}_{k,n} = \frac{\sum_{i=k}^{n-1} (T_i Y_{i+1} + Y_{i+1}^2 / 2)}
{\sum_{i=k}^{n-1} Y_{i+1}}$ for $k \le n$. -/
theorem timeAvgAoiFrom_eq_sum_div (t : ℕ → ℝ) {t' : ℕ → ℝ} (ht' : StrictMono t')
    {k n : ℕ} (hk : k ≤ n) :
    timeAvgAoiFrom t t' k n =
      (∑ i ∈ Finset.Ico k n,
        (systemTime t t' i * interdepartureTime t' (i + 1) +
          interdepartureTime t' (i + 1) ^ 2 / 2)) /
        (∑ i ∈ Finset.Ico k n, interdepartureTime t' (i + 1)) := by
  rw [timeAvgAoiFrom_def, one_div_mul_eq_div,
    (intervalIntegrable_and_integral_eq_sum_Ico hk
      fun i _ ↦ intervalIntegrable_aoiProcess_step t ht' i).2,
    sub_delivery_eq_sum_interdepartureTime t' hk]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ integral_aoiProcess_eq t ht' i

/-- The finite-horizon time-average $k$-th order AoI over $(t'_k, t'_n)$. -/
@[nolint defsWithUnderscore]
noncomputable def timeAvgKthAoi (t t' : ℕ → ℝ) (k n : ℕ) : ℝ :=
  (1 / (t' n - t' k)) * ∫ τ in t' k..t' n, kthAoiProcess t t' k τ

/-- Definitional expansion of `timeAvgKthAoi`. -/
theorem timeAvgKthAoi_def (t t' : ℕ → ℝ) (k n : ℕ) :
    timeAvgKthAoi t t' k n =
      (1 / (t' n - t' k)) * ∫ τ in t' k..t' n, kthAoiProcess t t' k τ := by rfl

/-- Finite-horizon time-average decomposition of the $k$-th order AoI for $k \ge 1$:
$\overline{\Delta}_n^{(k)} = \overline{\Delta}_{k,n} + \overline{D}_n^{(k-1)}$. -/
theorem timeAvgKthAoi_eq_timeAvgAoiFrom_add_timeAvgKthAgeDispersion (t : ℕ → ℝ) {t' : ℕ → ℝ}
    (ht' : StrictMono t') {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    timeAvgKthAoi t t' k n =
      timeAvgAoiFrom t t' k n + timeAvgKthAgeDispersion t t' (k - 1) n := by
  rw [timeAvgKthAoi_def, timeAvgAoiFrom_def, timeAvgKthAgeDispersion_def,
    Nat.sub_add_cancel hk]
  have hfn : kthAoiProcess t t' k =
      fun τ ↦ aoiProcess t t' τ + kthAgeDispersion t t' (k - 1) τ :=
    funext fun τ ↦ kthAoiProcess_eq_aoiProcess_add_kthAgeDispersion t t' k τ
  rw [hfn, intervalIntegral.integral_add (intervalIntegrable_aoiProcess t ht' k n)
    (intervalIntegrable_kthAgeDispersion t ht' (k - 1) k n), mul_add]

/-- The stationary ensemble average AoI
$\Delta = \mathbb{E}[T_i Y_{i+1} + Y_{i+1}^2 / 2] / \mathbb{E}[Y_{i+1}]$. -/
@[nolint defsWithUnderscore]
noncomputable def avgAoi {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T Y : ℕ → Ω → ℝ) (i : ℕ) : ℝ :=
  (∫ ω, (T i ω * Y (i + 1) ω + Y (i + 1) ω ^ 2 / 2) ∂P) / (∫ ω, Y (i + 1) ω ∂P)

/-- Definitional expansion of `avgAoi`. -/
theorem avgAoi_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T Y : ℕ → Ω → ℝ) (i : ℕ) :
    avgAoi P T Y i =
      (∫ ω, (T i ω * Y (i + 1) ω + Y (i + 1) ω ^ 2 / 2) ∂P) / (∫ ω, Y (i + 1) ω ∂P) := by rfl

/-- The stationary ensemble average $k$-th order AoI
$\Delta^{(k)} = \mathbb{E}[T_i Y_{i+1} + Y_{i+1}^2 / 2 + Y_{i+1} \sum_{j=1}^{k-1} X_{i-j+1}] /
\mathbb{E}[Y_{i+1}]$. -/
@[nolint defsWithUnderscore]
noncomputable def avgKthAoi {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T X Y : ℕ → Ω → ℝ) (k i : ℕ) : ℝ :=
  (∫ ω, (T i ω * Y (i + 1) ω + Y (i + 1) ω ^ 2 / 2 +
      Y (i + 1) ω * ∑ j ∈ Finset.Icc 1 (k - 1), X (i - j + 1) ω) ∂P) /
    (∫ ω, Y (i + 1) ω ∂P)

/-- Definitional expansion of `avgKthAoi`. -/
theorem avgKthAoi_def {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T X Y : ℕ → Ω → ℝ) (k i : ℕ) :
    avgKthAoi P T X Y k i =
      (∫ ω, (T i ω * Y (i + 1) ω + Y (i + 1) ω ^ 2 / 2 +
          Y (i + 1) ω * ∑ j ∈ Finset.Icc 1 (k - 1), X (i - j + 1) ω) ∂P) /
        (∫ ω, Y (i + 1) ω ∂P) := by rfl

/-- At order $k = 1$, $\Delta^{(1)} = \Delta$. -/
@[simp, grind =]
theorem avgKthAoi_one {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (T X Y : ℕ → Ω → ℝ) (i : ℕ) :
    avgKthAoi P T X Y 1 i = avgAoi P T Y i := by simp [avgKthAoi, avgAoi]

/-- **Fundamental decomposition of average $k$-th order AoI**:
$\Delta^{(k)} = \Delta + \overline{D}^{(k-1)}$. -/
theorem avgKthAoi_eq_avgAoi_add_avgKthAgeDispersion {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T X Y : ℕ → Ω → ℝ} {k i : ℕ}
    (hAoi : Integrable (fun ω ↦ T i ω * Y (i + 1) ω + Y (i + 1) ω ^ 2 / 2) P)
    (hDisp : Integrable
      (fun ω ↦ Y (i + 1) ω * ∑ j ∈ Finset.Icc 1 (k - 1), X (i - j + 1) ω) P) :
    avgKthAoi P T X Y k i = avgAoi P T Y i + avgKthAgeDispersion P X Y (k - 1) i := by
  unfold avgKthAoi avgAoi avgKthAgeDispersion
  rw [← add_div, ← integral_add hAoi hDisp]

/-- Ensemble AoI lower bound: when $Y_{i+1} \ge 0$ a.s., $X_{i-j+1} \ge 0$ a.s. for
$1 \le j \le k - 1$, and $\mathbb{E}[Y_{i+1}] \ge 0$, $\Delta \le \Delta^{(k)}$. -/
theorem avgAoi_le_avgKthAoi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T X Y : ℕ → Ω → ℝ} {k i : ℕ}
    (hAoi : Integrable (fun ω ↦ T i ω * Y (i + 1) ω + Y (i + 1) ω ^ 2 / 2) P)
    (hDisp : Integrable
      (fun ω ↦ Y (i + 1) ω * ∑ j ∈ Finset.Icc 1 (k - 1), X (i - j + 1) ω) P)
    (hY_pos : ∀ᵐ ω ∂P, 0 ≤ Y (i + 1) ω)
    (hX_nonneg : ∀ j ∈ Finset.Icc 1 (k - 1), ∀ᵐ ω ∂P, 0 ≤ X (i - j + 1) ω)
    (hY_int_pos : 0 ≤ ∫ ω, Y (i + 1) ω ∂P) :
    avgAoi P T Y i ≤ avgKthAoi P T X Y k i := by
  rw [avgKthAoi_eq_avgAoi_add_avgKthAgeDispersion hAoi hDisp, le_add_iff_nonneg_right,
    avgKthAgeDispersion_def]
  refine div_nonneg (integral_nonneg_of_ae ?_) hY_int_pos
  have hX_all : ∀ᵐ ω ∂P, ∀ j ∈ Finset.Icc 1 (k - 1), 0 ≤ X (i - j + 1) ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr hX_nonneg
  filter_upwards [hY_pos, hX_all] with ω hYω hXω
  exact mul_nonneg hYω (Finset.sum_nonneg hXω)

/-- Ensemble age-dispersion lower bound: when $T_i \ge 0$ a.s. and $Y_{i+1} \ge 0$ a.s.,
$\overline{D}^{(k-1)} \le \Delta^{(k)}$. -/
theorem avgKthAgeDispersion_le_avgKthAoi {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {T X Y : ℕ → Ω → ℝ} {k i : ℕ}
    (hAoi : Integrable (fun ω ↦ T i ω * Y (i + 1) ω + Y (i + 1) ω ^ 2 / 2) P)
    (hDisp : Integrable
      (fun ω ↦ Y (i + 1) ω * ∑ j ∈ Finset.Icc 1 (k - 1), X (i - j + 1) ω) P)
    (hT_nonneg : ∀ᵐ ω ∂P, 0 ≤ T i ω) (hY_nonneg : ∀ᵐ ω ∂P, 0 ≤ Y (i + 1) ω) :
    avgKthAgeDispersion P X Y (k - 1) i ≤ avgKthAoi P T X Y k i := by
  rw [avgKthAoi_eq_avgAoi_add_avgKthAgeDispersion hAoi hDisp, le_add_iff_nonneg_left, avgAoi_def]
  refine div_nonneg (integral_nonneg_of_ae ?_) (integral_nonneg_of_ae hY_nonneg)
  filter_upwards [hT_nonneg, hY_nonneg] with ω hTω hYω
  exact add_nonneg (mul_nonneg hTω hYω) (by positivity)

/-- Convergence of $\overline{\Delta}_n^{(k)}$ to $\Delta^{(k)} = \Delta + \overline{D}^{(k-1)}$
whenever $\overline{\Delta}_{k,n} \to \Delta$ and
$\overline{D}_n^{(k-1)} \to \overline{D}^{(k-1)}$. -/
theorem tendsto_timeAvgKthAoi_of_tendsto {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T X Y : ℕ → Ω → ℝ} {k i : ℕ} {t t' : ℕ → ℝ}
    (ht' : StrictMono t') (hk : 1 ≤ k)
    (hAoi : Integrable (fun ω ↦ T i ω * Y (i + 1) ω + Y (i + 1) ω ^ 2 / 2) P)
    (hDisp : Integrable
      (fun ω ↦ Y (i + 1) ω * ∑ j ∈ Finset.Icc 1 (k - 1), X (i - j + 1) ω) P)
    (hAoi_lim : Tendsto (fun n ↦ timeAvgAoiFrom t t' k n) atTop (𝓝 (avgAoi P T Y i)))
    (hDisp_lim : Tendsto (fun n ↦ timeAvgKthAgeDispersion t t' (k - 1) n)
      atTop (𝓝 (avgKthAgeDispersion P X Y (k - 1) i))) :
    Tendsto (fun n ↦ timeAvgKthAoi t t' k n) atTop (𝓝 (avgKthAoi P T X Y k i)) := by
  rw [avgKthAoi_eq_avgAoi_add_avgKthAgeDispersion hAoi hDisp]
  simp_rw [timeAvgKthAoi_eq_timeAvgAoiFrom_add_timeAvgKthAgeDispersion t ht' hk]
  exact hAoi_lim.add hDisp_lim

/-- **Stationary ergodic almost-sure convergence of time-average AoI**: on a probability space
$(\Omega, P)$ with an ergodic transformation $T : \Omega \to \Omega$, if $S_i$ and $Y_i$ are
generated by shifting along $T$, delivery timestamps are a.s. strictly increasing, and
$S_k Y_{k+1} + Y_{k+1}^2 / 2, Y_{k+1} \in L^1(P)$ with $\mathbb{E}[Y_{k+1}] \ne 0$, then
$\lim_{n \to \infty} \overline{\Delta}_{k,n}(\omega) = \Delta$ for $P$-almost every $\omega$. -/
theorem ae_tendsto_timeAvgAoiFrom_of_ergodic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → Ω} (hT : Ergodic T P)
    {t t' S Y : ℕ → Ω → ℝ} {k : ℕ}
    (hS_def : ∀ i ω, S i ω = systemTime (t · ω) (t' · ω) i)
    (hY_def : ∀ i ω, Y i ω = interdepartureTime (t' · ω) i)
    (hS_shift : ∀ m ω, S (k + m) ω = S k (T^[m] ω))
    (hY_shift : ∀ m ω, Y (k + 1 + m) ω = Y (k + 1) (T^[m] ω))
    (ht' : ∀ᵐ ω ∂P, StrictMono (t' · ω))
    (hAoi_int : Integrable (fun ω ↦ S k ω * Y (k + 1) ω + Y (k + 1) ω ^ 2 / 2) P)
    (hY_int : Integrable (Y (k + 1)) P)
    (hY_ne : ∫ ω, Y (k + 1) ω ∂P ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ timeAvgAoiFrom (t · ω) (t' · ω) k n)
      atTop (𝓝 (avgAoi P S Y k)) := by
  filter_upwards [ht', hT.ae_tendsto_bochner_birkhoffAverage_integral hAoi_int,
    hT.ae_tendsto_bochner_birkhoffAverage_integral hY_int] with ω hω_mono hω_Aoi hω_Y
  refine ((hω_Aoi.comp (tendsto_sub_atTop_nat k)).div
    (hω_Y.comp (tendsto_sub_atTop_nat k)) hY_ne).congr' ?_
  filter_upwards [eventually_ge_atTop (k + 1)] with n hn
  have hsub_ne : ((n - k : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Pi.div_apply, Function.comp_apply, Function.comp_apply,
    timeAvgAoiFrom_eq_sum_div (t · ω) hω_mono (Nat.le_of_succ_le hn)]
  have hsum_num :
      (∑ i ∈ Finset.Ico k n, (systemTime (t · ω) (t' · ω) i * interdepartureTime (t' · ω) (i + 1) +
          interdepartureTime (t' · ω) (i + 1) ^ 2 / 2)) =
        birkhoffSum T (fun ω' ↦ S k ω' * Y (k + 1) ω' + Y (k + 1) ω' ^ 2 / 2) (n - k) ω := by
    rw [Finset.sum_Ico_eq_sum_range, birkhoffSum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [← hS_def, ← hY_def, show k + m + 1 = k + 1 + m by omega, hS_shift m ω, hY_shift m ω]
  have hsum_den :
      (∑ i ∈ Finset.Ico k n, interdepartureTime (t' · ω) (i + 1)) =
        birkhoffSum T (Y (k + 1)) (n - k) ω := by
    rw [Finset.sum_Ico_eq_sum_range, birkhoffSum]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [← hY_def, show k + m + 1 = k + 1 + m by omega, hY_shift m ω]
  simp only [birkhoffAverage, smul_eq_mul, hsum_num, hsum_den]
  exact mul_div_mul_left _ _ (inv_ne_zero hsub_ne)

/-- **Stationary ergodic almost-sure convergence of time-average $k$-th order AoI**: for $k \ge 1$
and an ergodic shift $T$ on $(\Omega, P)$, $\lim_{n \to \infty} \overline{\Delta}_n^{(k)}(\omega)
= \Delta^{(k)}$ for $P$-almost every $\omega$. -/
theorem ae_tendsto_timeAvgKthAoi_of_ergodic {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {T : Ω → Ω} (hT : Ergodic T P)
    {t t' S X Y : ℕ → Ω → ℝ} {k : ℕ} (hk : 1 ≤ k)
    (hS_def : ∀ i ω, S i ω = systemTime (t · ω) (t' · ω) i)
    (hX_def : ∀ i ω, X i ω = interarrivalTime (t · ω) i)
    (hY_def : ∀ i ω, Y i ω = interdepartureTime (t' · ω) i)
    (hS_shift : ∀ m ω, S (k + m) ω = S k (T^[m] ω))
    (hX_shift : ∀ j ∈ Finset.Icc 1 (k - 1), ∀ m ω,
      X (k - j + 1 + m) ω = X (k - j + 1) (T^[m] ω))
    (hY_shift : ∀ m ω, Y (k + 1 + m) ω = Y (k + 1) (T^[m] ω))
    (ht' : ∀ᵐ ω ∂P, StrictMono (t' · ω))
    (hAoi_int : Integrable (fun ω ↦ S k ω * Y (k + 1) ω + Y (k + 1) ω ^ 2 / 2) P)
    (hXY_int : Integrable
      (fun ω ↦ Y (k + 1) ω * ∑ j ∈ Finset.Icc 1 (k - 1), X (k - j + 1) ω) P)
    (hY_int : Integrable (Y (k + 1)) P)
    (hY_ne : ∫ ω, Y (k + 1) ω ∂P ≠ 0) :
    ∀ᵐ ω ∂P, Tendsto (fun n ↦ timeAvgKthAoi (t · ω) (t' · ω) k n)
      atTop (𝓝 (avgKthAoi P S X Y k k)) := by
  have hAoi_lim := ae_tendsto_timeAvgAoiFrom_of_ergodic hT hS_def hY_def hS_shift hY_shift ht'
    hAoi_int hY_int hY_ne
  have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hk2 : k - 1 + 2 = k + 1 := by omega
  have hDisp_lim := ae_tendsto_timeAvgKthAgeDispersion_of_ergodic hT (k := k - 1) hX_def hY_def
    (by simpa [hk1] using hX_shift) (by simpa [hk2] using hY_shift) ht'
    (by simpa [hk1, hk2] using hXY_int) (by simpa [hk2] using hY_int) (by simpa [hk2] using hY_ne)
  filter_upwards [ht', hAoi_lim, hDisp_lim] with ω hω_mono hω_Aoi hω_Disp
  exact tendsto_timeAvgKthAoi_of_tendsto hω_mono hk hAoi_int hXY_int hω_Aoi
    (by simpa [hk1] using hω_Disp)

/-- Factorization of $\mathbb{E}[Y_{i+1} \sum_{j=1}^{k-1} X_{i-j+1}]$ into
$\mathbb{E}[Y_{i+1}] \mathbb{E}[\sum_{j=1}^{k-1} X_{i-j+1}]$ under independence. -/
theorem integral_mul_sum_eq_mul_integral_sum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℕ → Ω → ℝ} {k i : ℕ}
    (hY : Integrable (Y (i + 1)) P)
    (hX : ∀ j ∈ Finset.Icc 1 (k - 1), Integrable (X (i - j + 1)) P)
    (hind : ∀ j ∈ Finset.Icc 1 (k - 1), IndepFun (Y (i + 1)) (X (i - j + 1)) P) :
    (∫ ω, Y (i + 1) ω * (∑ j ∈ Finset.Icc 1 (k - 1), X (i - j + 1) ω) ∂P) =
      (∫ ω, Y (i + 1) ω ∂P) * ∫ ω, (∑ j ∈ Finset.Icc 1 (k - 1), X (i - j + 1) ω) ∂P := by
  rw [integral_congr_ae (Eventually.of_forall fun _ ↦ Finset.mul_sum _ _ _),
    integral_finset_sum' (Finset.Icc 1 (k - 1))
      (f := fun j ω ↦ Y (i + 1) ω * X (i - j + 1) ω)
      fun j hj ↦ (hind j hj).integrable_mul hY (hX j hj),
    Finset.sum_congr rfl fun j hj ↦ (hind j hj).integral_mul_eq_mul_integral
      hY.aestronglyMeasurable (hX j hj).aestronglyMeasurable |> fun h ↦ by simpa using h,
    ← Finset.mul_sum, integral_finset_sum' (Finset.Icc 1 (k - 1)) hX]

/-- When $Y_{i+1}$ is independent of $X_{i-j+1}$ ($1 \le j \le k - 1$),
$\overline{D}^{(k-1)} = (\mathbb{E}[Y_{i+1}] \mathbb{E}[\sum_{j=1}^{k-1} X_{i-j+1}]) /
\mathbb{E}[Y_{i+1}]$. -/
theorem avgKthAgeDispersion_eq_mul_integral_sum_div {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℕ → Ω → ℝ} {k i : ℕ} (hk : 1 ≤ k) (hik : k - 1 ≤ i)
    (hY : Integrable (Y (i + 1)) P)
    (hX : ∀ j ∈ Finset.Icc 1 (k - 1), Integrable (X (i - j + 1)) P)
    (hind : ∀ j ∈ Finset.Icc 1 (k - 1), IndepFun (Y (i + 1)) (X (i - j + 1)) P) :
    avgKthAgeDispersion P X Y (k - 1) i =
      ((∫ ω, Y (i + 1) ω ∂P) * ∫ ω, (∑ j ∈ Finset.Icc 1 (k - 1), X (i - j + 1) ω) ∂P) /
        (∫ ω, Y (i + 1) ω ∂P) := by
  have _ := hk; have _ := hik
  rw [avgKthAgeDispersion_def, integral_mul_sum_eq_mul_integral_sum hY hX hind]

/-- When $Y_{i+1}$ is independent of $X_{i-j+1}$ ($1 \le j \le k - 1$) and
$\mathbb{E}[Y_{i+1}] \ne 0$, $\overline{D}^{(k-1)} = \sum_{j=1}^{k-1} \mathbb{E}[X_{i-j+1}]$. -/
theorem avgKthAgeDispersion_eq_sum_integral_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y : ℕ → Ω → ℝ} {k i : ℕ} (hk : 1 ≤ k) (hik : k - 1 ≤ i)
    (hY : Integrable (Y (i + 1)) P)
    (hX : ∀ j ∈ Finset.Icc 1 (k - 1), Integrable (X (i - j + 1)) P)
    (hind : ∀ j ∈ Finset.Icc 1 (k - 1), IndepFun (Y (i + 1)) (X (i - j + 1)) P)
    (hY_ne : ∫ ω, Y (i + 1) ω ∂P ≠ 0) :
    avgKthAgeDispersion P X Y (k - 1) i =
      ∑ j ∈ Finset.Icc 1 (k - 1), ∫ ω, X (i - j + 1) ω ∂P := by
  rw [avgKthAgeDispersion_eq_mul_integral_sum_div hk hik hY hX hind,
    mul_div_cancel_left₀ _ hY_ne, integral_finset_sum' (Finset.Icc 1 (k - 1)) hX]

/-- Under $X_m = Y_m + T_{m-1} - T_m$ and $\mathbb{E}[T_{m-1}] = \mathbb{E}[T_m]$,
$\mathbb{E}[X_m] = \mathbb{E}[Y_m]$. -/
theorem integral_interarrival_eq_integral_interdeparture {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y T : ℕ → Ω → ℝ} {m : ℕ}
    (hX_decomp : ∀ ω, X m ω = Y m ω + T (m - 1) ω - T m ω)
    (hYm : Integrable (Y m) P)
    (hTprev : Integrable (T (m - 1)) P) (hTcurr : Integrable (T m) P)
    (hT_mean : ∫ ω, T (m - 1) ω ∂P = ∫ ω, T m ω ∂P) :
    (∫ ω, X m ω ∂P) = ∫ ω, Y m ω ∂P := by
  have hsum : Integrable (fun ω ↦ Y m ω + T (m - 1) ω) P := hYm.add hTprev
  rw [integral_congr_ae (Eventually.of_forall hX_decomp),
    integral_sub hsum hTcurr, integral_add hYm hTprev, hT_mean, add_sub_cancel_right]

/-- In a stationary bufferless system ($k \ge 1$, $k - 1 \le i$),
$\overline{D}^{(k-1)} = (k - 1)\mathbb{E}[Y]$. -/
theorem avgKthAgeDispersion_eq_sub_one_mul_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X Y T : ℕ → Ω → ℝ} {k i : ℕ} (hk : 1 ≤ k) (hik : k - 1 ≤ i)
    (hY : Integrable (Y (i + 1)) P)
    (hind : ∀ j ∈ Finset.Icc 1 (k - 1), IndepFun (Y (i + 1)) (X (i - j + 1)) P)
    (hX_decomp : ∀ j ∈ Finset.Icc 1 (k - 1), ∀ ω,
      X (i - j + 1) ω = Y (i - j + 1) ω + T (i - j + 1 - 1) ω - T (i - j + 1) ω)
    (hYm : ∀ j ∈ Finset.Icc 1 (k - 1), Integrable (Y (i - j + 1)) P)
    (hTprev : ∀ j ∈ Finset.Icc 1 (k - 1), Integrable (T (i - j + 1 - 1)) P)
    (hTcurr : ∀ j ∈ Finset.Icc 1 (k - 1), Integrable (T (i - j + 1)) P)
    (hT_mean : ∀ j ∈ Finset.Icc 1 (k - 1),
      ∫ ω, T (i - j + 1 - 1) ω ∂P = ∫ ω, T (i - j + 1) ω ∂P)
    (hY_mean : ∀ j ∈ Finset.Icc 1 (k - 1),
      ∫ ω, Y (i - j + 1) ω ∂P = ∫ ω, Y (i + 1) ω ∂P)
    (hY_ne : ∫ ω, Y (i + 1) ω ∂P ≠ 0) :
    avgKthAgeDispersion P X Y (k - 1) i = ((k : ℝ) - 1) * ∫ ω, Y (i + 1) ω ∂P := by
  have hX_int : ∀ j ∈ Finset.Icc 1 (k - 1), Integrable (X (i - j + 1)) P := fun j hj ↦ by
    rw [show X (i - j + 1) = fun ω ↦ (Y (i - j + 1) ω + T (i - j + 1 - 1) ω) - T (i - j + 1) ω
      from funext (hX_decomp j hj)]
    exact ((hYm j hj).add (hTprev j hj)).sub (hTcurr j hj)
  rw [avgKthAgeDispersion_eq_sum_integral_of_indepFun hk hik hY hX_int hind hY_ne,
    Finset.sum_congr rfl fun j hj ↦ by
      rw [integral_interarrival_eq_integral_interdeparture (hX_decomp j hj)
        (hYm j hj) (hTprev j hj) (hTcurr j hj) (hT_mean j hj), hY_mean j hj],
    Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
    Nat.cast_sub hk, Nat.cast_one]

/-- In a stationary bufferless status update system ($k \ge 1$, $k - 1 \le i$),
$\Delta^{(k)} = \Delta + (k - 1)\mathbb{E}[Y_{i+1}]$. -/
theorem avgKthAoi_eq_avgAoi_add_sub_one_mul_integral {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {T X Y : ℕ → Ω → ℝ} {k i : ℕ} (hk : 1 ≤ k) (hik : k - 1 ≤ i)
    (hAoi : Integrable (fun ω ↦ T i ω * Y (i + 1) ω + Y (i + 1) ω ^ 2 / 2) P)
    (hY : Integrable (Y (i + 1)) P)
    (hind : ∀ j ∈ Finset.Icc 1 (k - 1), IndepFun (Y (i + 1)) (X (i - j + 1)) P)
    (hX_decomp : ∀ j ∈ Finset.Icc 1 (k - 1), ∀ ω,
      X (i - j + 1) ω = Y (i - j + 1) ω + T (i - j + 1 - 1) ω - T (i - j + 1) ω)
    (hYm : ∀ j ∈ Finset.Icc 1 (k - 1), Integrable (Y (i - j + 1)) P)
    (hTprev : ∀ j ∈ Finset.Icc 1 (k - 1), Integrable (T (i - j + 1 - 1)) P)
    (hTcurr : ∀ j ∈ Finset.Icc 1 (k - 1), Integrable (T (i - j + 1)) P)
    (hT_mean : ∀ j ∈ Finset.Icc 1 (k - 1),
      ∫ ω, T (i - j + 1 - 1) ω ∂P = ∫ ω, T (i - j + 1) ω ∂P)
    (hY_mean : ∀ j ∈ Finset.Icc 1 (k - 1),
      ∫ ω, Y (i - j + 1) ω ∂P = ∫ ω, Y (i + 1) ω ∂P)
    (hY_ne : ∫ ω, Y (i + 1) ω ∂P ≠ 0) :
    avgKthAoi P T X Y k i =
      avgAoi P T Y i + ((k : ℝ) - 1) * ∫ ω, Y (i + 1) ω ∂P := by
  rw [avgKthAoi_eq_avgAoi_add_avgKthAgeDispersion hAoi
      (integrable_mul_sum_of_decomp hY hind hX_decomp hYm hTprev hTcurr),
    avgKthAgeDispersion_eq_sub_one_mul_integral hk hik hY hind hX_decomp hYm hTprev hTcurr
      hT_mean hY_mean hY_ne]

end Papers.arxiv_2608_01006
