module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julian Gootzen and Michelle S. Chong,
   "Secure estimator design for Lur'e-type systems with nonuniformly and synchronously sampled
   measurements under attacks [extended version]", arXiv:2604.23217 (v1),
   https://arxiv.org/abs/2604.23217. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors or copyright holders is implied. See README.md. -/

public import PaperLib.Dynamics.HybridSystem.TimeDomain
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.Matrix

/-!
# Continuous-Time Lur'e Systems, Incremental Sector Bounds, Attacks, and Sampling Schedules

This module formalizes the problem setup and standing assumptions (Section 3, Assumptions 1–3) of
Gootzen and Chong (2026), *"Secure estimator design for Lur'e-type systems with nonuniformly and
synchronously sampled measurements under attacks [extended version]"* (`arXiv:2604.23217v1`):

- **Continuous-time Lur'e-type plant** (`Papers.«arxiv-2604.23217».IsLurePlantTrajectory`,
  `Papers.«arxiv-2604.23217».lureMeasuredInput`, `Papers.«arxiv-2604.23217».lureOutput`): state
  trajectories $x : \mathbb{R}_{\ge 0} \to \mathbb{R}^{N_c}$ evolving via
  $\dot{x}(t) = A x(t) + B \phi(m(t))$ with $m(t) = C x(t) + u(t) + d(t)$ and corrupted sensor
  measurements $y(t) = m(t) + a(t) + \eta(t)$ on `EuclideanSpace ℝ (Fin Nc)`.
- **Incremental sector condition** (`Papers.«arxiv-2604.23217».IsIncrementalSectorBounded`):
  componentwise nonlinearity $\phi(m) = (\phi_1(m_1), \dots, \phi_{N_c}(m_{N_c}))$ with slopes
  $0 \le \frac{\phi_i(a) - \phi_i(b)}{a - b} \le \zeta_i$ ($\zeta_i > 0$), plus the mean-slope
  factorization `Papers.«arxiv-2604.23217».IsIncrementalSectorBounded.exists_sector_ratio` and
  global Lipschitz continuity `Papers.«arxiv-2604.23217».IsIncrementalSectorBounded.lipschitzWith`.
- **Constant-support sensor attacks** (`Papers.«arxiv-2604.23217».IsAttackBounded`): at most $N_a$
  sensors under attack with $2 N_a < N_c$ and $a_i(t) = 0$ on unattacked sensors for $t \ge 0$.
- **Nonuniform synchronous sampling schedules**
  (`Papers.«arxiv-2604.23217».IsBoundedSamplingSchedule`): increasing divergent schedules
  $t_0 = 0$ with bounded inter-sample intervals $t_{k+1} - t_k \in [\underline{T}, \bar{T}]$,
  bridged to `Dynamics.activeEpoch` via `Papers.«arxiv-2604.23217».sampleTime` and
  `Papers.«arxiv-2604.23217».samplingElapsed`.

## Main declarations

- `Papers.«arxiv-2604.23217».IsIncrementalSectorBounded`,
  `Papers.«arxiv-2604.23217».isIncrementalSectorBounded_def`,
  `Papers.«arxiv-2604.23217».isIncrementalSectorBounded_iff`,
  `Papers.«arxiv-2604.23217».IsIncrementalSectorBounded.exists_sector_ratio`,
  `Papers.«arxiv-2604.23217».IsIncrementalSectorBounded.lipschitzWith`.
- `Papers.«arxiv-2604.23217».IsAttackBounded`,
  `Papers.«arxiv-2604.23217».isAttackBounded_def`,
  `Papers.«arxiv-2604.23217».isAttackBounded_iff`.
- `Papers.«arxiv-2604.23217».IsBoundedSamplingSchedule`,
  `Papers.«arxiv-2604.23217».isBoundedSamplingSchedule_def`,
  `Papers.«arxiv-2604.23217».isBoundedSamplingSchedule_iff`,
  `Papers.«arxiv-2604.23217».sampleTime`,
  `Papers.«arxiv-2604.23217».samplingElapsed`.
- `Papers.«arxiv-2604.23217».lureMeasuredInput`,
  `Papers.«arxiv-2604.23217».lureOutput`,
  `Papers.«arxiv-2604.23217».IsLurePlantTrajectory`,
  `Papers.«arxiv-2604.23217».isLurePlantTrajectory_def`,
  `Papers.«arxiv-2604.23217».isLurePlantTrajectory_iff`.

## Source correspondence

- `main-v1.tex`, Section 3 (Eq. `(1)`, Assumption 1 / Eq. `(3)`, Assumption 2, Assumption 3).
-/

public section

open Filter Set
open scoped NNReal

namespace Papers.arxiv_2604_23217

open PaperLib

/-! ### 1. Incremental Sector Condition (Assumption 1) -/

section SectorCondition

/-- Componentwise incremental sector condition on `EuclideanSpace ℝ (Fin Nc)` (Assumption 1):
$\phi(m)_i = \phi_i(m_i)$ where each $\phi_i : \mathbb{R} \to \mathbb{R}$ satisfies
$0 \le (\phi_i(a) - \phi_i(b)) / (a - b) \le \zeta_i$ for all $a \neq b$, with $\zeta_i > 0$. -/
@[expose] def IsIncrementalSectorBounded {Nc : ℕ}
    (φ : EuclideanSpace ℝ (Fin Nc) → EuclideanSpace ℝ (Fin Nc))
    (ζ : Fin Nc → ℝ) : Prop :=
  ∃ φi : Fin Nc → ℝ → ℝ,
    (∀ m i, φ m i = φi i (m i)) ∧
    ∀ i, 0 < ζ i ∧ ∀ a b : ℝ, a ≠ b →
      0 ≤ (φi i a - φi i b) / (a - b) ∧ (φi i a - φi i b) / (a - b) ≤ ζ i

lemma isIncrementalSectorBounded_def {Nc : ℕ}
    (φ : EuclideanSpace ℝ (Fin Nc) → EuclideanSpace ℝ (Fin Nc)) (ζ : Fin Nc → ℝ) :
    IsIncrementalSectorBounded φ ζ =
      (∃ φi : Fin Nc → ℝ → ℝ,
        (∀ m i, φ m i = φi i (m i)) ∧
        ∀ i, 0 < ζ i ∧ ∀ a b : ℝ, a ≠ b →
          0 ≤ (φi i a - φi i b) / (a - b) ∧ (φi i a - φi i b) / (a - b) ≤ ζ i) :=
  rfl

@[grind =]
lemma isIncrementalSectorBounded_iff {Nc : ℕ}
    {φ : EuclideanSpace ℝ (Fin Nc) → EuclideanSpace ℝ (Fin Nc)} {ζ : Fin Nc → ℝ} :
    IsIncrementalSectorBounded φ ζ ↔
      ∃ φi : Fin Nc → ℝ → ℝ,
        (∀ m i, φ m i = φi i (m i)) ∧
        ∀ i, 0 < ζ i ∧ ∀ a b : ℝ, a ≠ b →
          0 ≤ (φi i a - φi i b) / (a - b) ∧ (φi i a - φi i b) / (a - b) ≤ ζ i :=
  Iff.rfl

namespace IsIncrementalSectorBounded

lemma zeta_pos {Nc : ℕ} {φ : EuclideanSpace ℝ (Fin Nc) → EuclideanSpace ℝ (Fin Nc)}
    {ζ : Fin Nc → ℝ} (hφ : IsIncrementalSectorBounded φ ζ) (i : Fin Nc) : 0 < ζ i := by
  obtain ⟨_, _, h⟩ := hφ
  exact (h i).1

/-- Componentwise mean-slope factorization $\phi(a) - \phi(b) = \varepsilon (a - b)$ with
$0 \le \varepsilon_i \le \zeta_i$ for every pair of vectors `a, b : EuclideanSpace ℝ (Fin Nc)`. -/
theorem exists_sector_ratio {Nc : ℕ}
    {φ : EuclideanSpace ℝ (Fin Nc) → EuclideanSpace ℝ (Fin Nc)} {ζ : Fin Nc → ℝ}
    (hφ : IsIncrementalSectorBounded φ ζ) (a b : EuclideanSpace ℝ (Fin Nc)) :
    ∃ ε : Fin Nc → ℝ,
      (∀ i, 0 ≤ ε i ∧ ε i ≤ ζ i) ∧ ∀ i, φ a i - φ b i = ε i * (a i - b i) := by
  classical
  obtain ⟨φi, hcomp, hsec⟩ := hφ
  refine ⟨fun i ↦ if a i = b i then 0 else (φi i (a i) - φi i (b i)) / (a i - b i), ?_, ?_⟩
  · intro i
    by_cases hab : a i = b i
    · simp [hab, (hsec i).1.le]
    · simp only [hab, ↓reduceIte]
      exact (hsec i).2 (a i) (b i) hab
  · intro i
    rw [hcomp a i, hcomp b i]
    by_cases hab : a i = b i
    · simp [hab]
    · simp only [hab, ↓reduceIte]
      have hne : a i - b i ≠ 0 := sub_ne_zero.mpr hab
      exact (div_mul_cancel₀ _ hne).symm

/-- Global Lipschitz bound on `EuclideanSpace ℝ (Fin Nc)` induced by the incremental sector
condition: `‖φ a - φ b‖ ≤ (∑ i, ζ i) * ‖a - b‖` (and `max_i ζ_i` when `0 < Nc`). -/
theorem norm_sub_le {Nc : ℕ}
    {φ : EuclideanSpace ℝ (Fin Nc) → EuclideanSpace ℝ (Fin Nc)} {ζ : Fin Nc → ℝ}
    (hφ : IsIncrementalSectorBounded φ ζ) (a b : EuclideanSpace ℝ (Fin Nc)) :
    ‖φ a - φ b‖ ≤ (∑ i, ζ i) * ‖a - b‖ := by
  obtain ⟨ε, hε, hfac⟩ := hφ.exists_sector_ratio a b
  have hsq : ‖φ a - φ b‖ ^ 2 ≤ (∑ i, ζ i) ^ 2 * ‖a - b‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    have hsum_nonneg : 0 ≤ ∑ i, ζ i := Finset.sum_nonneg fun i _ ↦ (hε i).1.trans (hε i).2
    calc
      ∑ i : Fin Nc, ‖(φ a - φ b) i‖ ^ 2
        = ∑ i : Fin Nc, (ε i * (a i - b i)) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Real.norm_eq_abs, sq_abs, ← hfac i]
            rfl
      _ ≤ ∑ i : Fin Nc, (ζ i) ^ 2 * ‖a i - b i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [mul_pow, Real.norm_eq_abs, sq_abs]
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            exact pow_le_pow_left₀ (hε i).1 (hε i).2 2
      _ ≤ ∑ i : Fin Nc, (∑ j, ζ j) ^ 2 * ‖a i - b i‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have hle : ζ i ≤ ∑ j, ζ j :=
              Finset.single_le_sum (fun j _ ↦ (hε j).1.trans (hε j).2) (Finset.mem_univ i)
            exact pow_le_pow_left₀ ((hε i).1.trans (hε i).2) hle 2
      _ = (∑ j, ζ j) ^ 2 * ∑ i : Fin Nc, ‖a i - b i‖ ^ 2 := by
            rw [← Finset.mul_sum]
  have hsum_nonneg : 0 ≤ ∑ i, ζ i :=
    Finset.sum_nonneg fun i _ ↦ (hφ.zeta_pos i).le
  have hrhs : 0 ≤ (∑ i, ζ i) * ‖a - b‖ := mul_nonneg hsum_nonneg (norm_nonneg _)
  nlinarith [norm_nonneg (φ a - φ b), sq_nonneg ((∑ i, ζ i) * ‖a - b‖ - ‖φ a - φ b‖)]

/-- Every incremental sector-bounded map `φ` is globally Lipschitz on
`EuclideanSpace ℝ (Fin Nc)`. -/
theorem lipschitzWith {Nc : ℕ}
    {φ : EuclideanSpace ℝ (Fin Nc) → EuclideanSpace ℝ (Fin Nc)} {ζ : Fin Nc → ℝ}
    (hφ : IsIncrementalSectorBounded φ ζ) :
    ∃ K : ℝ≥0, LipschitzWith K φ := by
  have hnn : 0 ≤ ∑ i, ζ i := Finset.sum_nonneg fun i _ ↦ (hφ.zeta_pos i).le
  refine ⟨⟨∑ i, ζ i, hnn⟩, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  exact hφ.norm_sub_le a b

end IsIncrementalSectorBounded

end SectorCondition

/-! ### 2. Sensor Attack Assumptions (Assumption 2) -/

section AttackAssumption

/-- Sensor attack model (Assumption 2): strictly fewer than half of the sensors are under attack
($2 N_a < N_c$), and there is a constant subset $S_{\mathrm{atk}} \subseteq \mathrm{Fin}\,N_c$ of
size at most $N_a$ outside which $a_i(t) = 0$ for all $t \ge 0$. -/
@[expose] def IsAttackBounded (Nc Na : ℕ) (a : ℝ → EuclideanSpace ℝ (Fin Nc)) : Prop :=
  2 * Na < Nc ∧ ∃ S_atk : Finset (Fin Nc), S_atk.card ≤ Na ∧
    ∀ i ∉ S_atk, ∀ t : ℝ, 0 ≤ t → a t i = 0

lemma isAttackBounded_def (Nc Na : ℕ) (a : ℝ → EuclideanSpace ℝ (Fin Nc)) :
    IsAttackBounded Nc Na a =
      (2 * Na < Nc ∧ ∃ S_atk : Finset (Fin Nc), S_atk.card ≤ Na ∧
        ∀ i ∉ S_atk, ∀ t : ℝ, 0 ≤ t → a t i = 0) :=
  rfl

@[grind =]
lemma isAttackBounded_iff {Nc Na : ℕ} {a : ℝ → EuclideanSpace ℝ (Fin Nc)} :
    IsAttackBounded Nc Na a ↔
      2 * Na < Nc ∧ ∃ S_atk : Finset (Fin Nc), S_atk.card ≤ Na ∧
        ∀ i ∉ S_atk, ∀ t : ℝ, 0 ≤ t → a t i = 0 :=
  Iff.rfl

end AttackAssumption

/-! ### 3. Nonuniform Synchronous Sampling Schedules (Assumption 3) -/

section SamplingSchedule

/-- Nonuniform synchronous sampling schedule (Assumption 3): $t_0 = 0$, strictly increasing,
diverging to $+\infty$, with $t_{k+1} - t_k \in [\underline{T}, \bar{T}]$ for some
$0 \le \underline{T} < \bar{T}$. -/
@[expose] def IsBoundedSamplingSchedule (t : ℕ → ℝ) (Tmin Tmax : ℝ) : Prop :=
  Dynamics.IsEventSchedule t ∧ StrictMono t ∧ Tendsto t atTop atTop ∧
    0 ≤ Tmin ∧ Tmin < Tmax ∧ ∀ k : ℕ, Tmin ≤ t (k + 1) - t k ∧ t (k + 1) - t k ≤ Tmax

lemma isBoundedSamplingSchedule_def (t : ℕ → ℝ) (Tmin Tmax : ℝ) :
    IsBoundedSamplingSchedule t Tmin Tmax =
      (Dynamics.IsEventSchedule t ∧ StrictMono t ∧ Tendsto t atTop atTop ∧
        0 ≤ Tmin ∧ Tmin < Tmax ∧ ∀ k : ℕ, Tmin ≤ t (k + 1) - t k ∧ t (k + 1) - t k ≤ Tmax) :=
  rfl

@[grind =]
lemma isBoundedSamplingSchedule_iff {t : ℕ → ℝ} {Tmin Tmax : ℝ} :
    IsBoundedSamplingSchedule t Tmin Tmax ↔
      Dynamics.IsEventSchedule t ∧ StrictMono t ∧ Tendsto t atTop atTop ∧
        0 ≤ Tmin ∧ Tmin < Tmax ∧ ∀ k : ℕ, Tmin ≤ t (k + 1) - t k ∧ t (k + 1) - t k ≤ Tmax :=
  Iff.rfl

/-- The most recent sampling instant $t_k \le s$ for $s \ge 0$, using `Dynamics.activeEpoch`. -/
@[expose] noncomputable def sampleTime (t : ℕ → ℝ) (s : ℝ) : ℝ :=
  t (Dynamics.activeEpoch t s)

lemma sampleTime_def (t : ℕ → ℝ) (s : ℝ) :
    sampleTime t s = t (Dynamics.activeEpoch t s) := rfl

/-- Elapsed time $\tau(s) = s - t_k$ since the most recent sampling instant. -/
@[expose] noncomputable def samplingElapsed (t : ℕ → ℝ) (s : ℝ) : ℝ :=
  s - sampleTime t s

lemma samplingElapsed_def (t : ℕ → ℝ) (s : ℝ) :
    samplingElapsed t s = s - sampleTime t s := rfl

namespace IsBoundedSamplingSchedule

variable {t : ℕ → ℝ} {Tmin Tmax : ℝ}

lemma zero_eq (ht : IsBoundedSamplingSchedule t Tmin Tmax) : t 0 = 0 := ht.1.zero_eq

lemma tmax_pos (ht : IsBoundedSamplingSchedule t Tmin Tmax) : 0 < Tmax :=
  lt_of_le_of_lt ht.2.2.2.1 ht.2.2.2.2.1

lemma step_le (ht : IsBoundedSamplingSchedule t Tmin Tmax) (k : ℕ) :
    t (k + 1) - t k ≤ Tmax := (ht.2.2.2.2.2 k).2

lemma le_step (ht : IsBoundedSamplingSchedule t Tmin Tmax) (k : ℕ) :
    Tmin ≤ t (k + 1) - t k := (ht.2.2.2.2.2 k).1

lemma sampleTime_le (ht : IsBoundedSamplingSchedule t Tmin Tmax) {s : ℝ} (hs : 0 ≤ s) :
    sampleTime t s ≤ s :=
  Dynamics.tau_activeEpoch_le ht.1 ht.2.2.1 hs

lemma lt_next_sampleTime (ht : IsBoundedSamplingSchedule t Tmin Tmax) (s : ℝ) :
    s < t (Dynamics.activeEpoch t s + 1) :=
  Dynamics.lt_tau_activeEpoch_succ ht.1 ht.2.2.1 s

lemma samplingElapsed_nonneg (ht : IsBoundedSamplingSchedule t Tmin Tmax) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ samplingElapsed t s :=
  sub_nonneg.mpr (ht.sampleTime_le hs)

lemma samplingElapsed_le (ht : IsBoundedSamplingSchedule t Tmin Tmax) {s : ℝ} :
    samplingElapsed t s ≤ Tmax := by
  have hlt := ht.lt_next_sampleTime s
  have hstep := ht.step_le (Dynamics.activeEpoch t s)
  rw [samplingElapsed_def, sampleTime_def]
  linarith

lemma sampleTime_nonneg (ht : IsBoundedSamplingSchedule t Tmin Tmax) (s : ℝ) :
    0 ≤ sampleTime t s :=
  ht.1.nonneg (Dynamics.activeEpoch t s)

lemma activeEpoch_eq_on_Ico (ht : IsBoundedSamplingSchedule t Tmin Tmax) {k : ℕ} {s : ℝ}
    (hs : s ∈ Ico (t k) (t (k + 1))) : Dynamics.activeEpoch t s = k := by
  have hlt : s < t (Dynamics.activeEpoch t s + 1) := ht.lt_next_sampleTime s
  have hle : t (Dynamics.activeEpoch t s) ≤ s :=
    ht.sampleTime_le ((ht.1.nonneg k).trans hs.1)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt_k | hgt_k
  · have hsucc : Dynamics.activeEpoch t s + 1 ≤ k := hlt_k
    have := ht.2.1.monotone hsucc
    linarith [hs.1]
  · have hsucc : k + 1 ≤ Dynamics.activeEpoch t s := hgt_k
    have := ht.2.1.monotone hsucc
    linarith [hs.2]

lemma sampleTime_eq_on_Ico (ht : IsBoundedSamplingSchedule t Tmin Tmax) {k : ℕ} {s : ℝ}
    (hs : s ∈ Ico (t k) (t (k + 1))) : sampleTime t s = t k := by
  rw [sampleTime_def, ht.activeEpoch_eq_on_Ico hs]

lemma samplingElapsed_eq_on_Ico (ht : IsBoundedSamplingSchedule t Tmin Tmax) {k : ℕ} {s : ℝ}
    (hs : s ∈ Ico (t k) (t (k + 1))) : samplingElapsed t s = s - t k := by
  rw [samplingElapsed_def, ht.sampleTime_eq_on_Ico hs]

lemma samplingElapsed_mem_Icc (ht : IsBoundedSamplingSchedule t Tmin Tmax) {s : ℝ} (hs : 0 ≤ s) :
    samplingElapsed t s ∈ Icc (0 : ℝ) Tmax :=
  ⟨ht.samplingElapsed_nonneg hs, ht.samplingElapsed_le⟩

lemma sampleTime_mem_Icc (ht : IsBoundedSamplingSchedule t Tmin Tmax) {s : ℝ} (hs : 0 ≤ s) :
    sampleTime t s ∈ Icc (0 : ℝ) s :=
  ⟨ht.sampleTime_nonneg s, ht.sampleTime_le hs⟩

lemma activeEpoch_sample (ht : IsBoundedSamplingSchedule t Tmin Tmax) (k : ℕ) :
    Dynamics.activeEpoch t (t k) = k :=
  ht.activeEpoch_eq_on_Ico ⟨le_rfl, ht.2.1 (Nat.lt_succ_self k)⟩

lemma sampleTime_sample (ht : IsBoundedSamplingSchedule t Tmin Tmax) (k : ℕ) :
    sampleTime t (t k) = t k := by
  rw [sampleTime_def, ht.activeEpoch_sample k]

lemma exists_epoch_le (ht : IsBoundedSamplingSchedule t Tmin Tmax) (T : ℝ) :
    ∃ K : ℕ, T ≤ t K := by
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (ht.2.2.1.eventually_ge_atTop T)
  exact ⟨K, hK K le_rfl⟩

end IsBoundedSamplingSchedule

end SamplingSchedule

/-! ### 4. Lur'e-Type Plant Dynamics (Equation (1)) -/

section LurePlant

/-- Internal nonlinearity input $m(t) = C x(t) + u(t) + d(t)$ in (1). -/
@[expose] noncomputable def lureMeasuredInput {Nc : ℕ} (C : Matrix (Fin Nc) (Fin Nc) ℝ)
    (u d x : ℝ → EuclideanSpace ℝ (Fin Nc)) (t : ℝ) : EuclideanSpace ℝ (Fin Nc) :=
  Matrix.toEuclideanLin C (x t) + u t + d t

lemma lureMeasuredInput_def {Nc : ℕ} (C : Matrix (Fin Nc) (Fin Nc) ℝ)
    (u d x : ℝ → EuclideanSpace ℝ (Fin Nc)) (t : ℝ) :
    lureMeasuredInput C u d x t = Matrix.toEuclideanLin C (x t) + u t + d t := rfl

/-- Corrupted sensor output $y(t) = m(t) + a(t) + \eta(t)$ in (1). -/
@[expose] noncomputable def lureOutput {Nc : ℕ} (C : Matrix (Fin Nc) (Fin Nc) ℝ)
    (u d a η x : ℝ → EuclideanSpace ℝ (Fin Nc)) (t : ℝ) : EuclideanSpace ℝ (Fin Nc) :=
  lureMeasuredInput C u d x t + a t + η t

lemma lureOutput_def {Nc : ℕ} (C : Matrix (Fin Nc) (Fin Nc) ℝ)
    (u d a η x : ℝ → EuclideanSpace ℝ (Fin Nc)) (t : ℝ) :
    lureOutput C u d a η x t = Matrix.toEuclideanLin C (x t) + u t + d t + a t + η t := rfl

/-- Continuous-time Lur'e-type plant trajectory $x : \mathbb{R}_{\ge 0} \to \mathbb{R}^{N_c}$
satisfying $\dot{x}(t) = A x(t) + B \phi(C x(t) + u(t) + d(t))$ for all $t \ge 0$. -/
@[expose] def IsLurePlantTrajectory {Nc : ℕ} (A B C : Matrix (Fin Nc) (Fin Nc) ℝ)
    (φ : EuclideanSpace ℝ (Fin Nc) → EuclideanSpace ℝ (Fin Nc))
    (u d x : ℝ → EuclideanSpace ℝ (Fin Nc)) : Prop :=
  ContinuousOn x (Ici 0) ∧
    ∀ t : ℝ, 0 ≤ t →
      HasDerivWithinAt x
        (Matrix.toEuclideanLin A (x t) +
          Matrix.toEuclideanLin B (φ (lureMeasuredInput C u d x t)))
        (Ici t) t

lemma isLurePlantTrajectory_def {Nc : ℕ} (A B C : Matrix (Fin Nc) (Fin Nc) ℝ)
    (φ : EuclideanSpace ℝ (Fin Nc) → EuclideanSpace ℝ (Fin Nc))
    (u d x : ℝ → EuclideanSpace ℝ (Fin Nc)) :
    IsLurePlantTrajectory A B C φ u d x =
      (ContinuousOn x (Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t →
          HasDerivWithinAt x
            (Matrix.toEuclideanLin A (x t) +
              Matrix.toEuclideanLin B (φ (lureMeasuredInput C u d x t)))
            (Ici t) t) :=
  rfl

@[grind =]
lemma isLurePlantTrajectory_iff {Nc : ℕ} {A B C : Matrix (Fin Nc) (Fin Nc) ℝ}
    {φ : EuclideanSpace ℝ (Fin Nc) → EuclideanSpace ℝ (Fin Nc)}
    {u d x : ℝ → EuclideanSpace ℝ (Fin Nc)} :
    IsLurePlantTrajectory A B C φ u d x ↔
      ContinuousOn x (Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t →
          HasDerivWithinAt x
            (Matrix.toEuclideanLin A (x t) +
              Matrix.toEuclideanLin B (φ (lureMeasuredInput C u d x t)))
            (Ici t) t :=
  Iff.rfl

end LurePlant

end Papers.arxiv_2604_23217
