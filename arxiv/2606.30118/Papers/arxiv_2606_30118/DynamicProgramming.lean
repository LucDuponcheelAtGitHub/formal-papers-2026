module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jung-hun Kim, Vianney Perchet, "Effective
   Horizons for Prophet Inequalities with Discounted I.I.D. Rewards", arXiv:2606.30118 (v2),
   https://arxiv.org/abs/2606.30118. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Process.Stopping
public import Papers.arxiv_2606_30118.Defs

import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.Integration
import Papers.arxiv_2606_30118.EffectiveHorizon

/-!
# Dynamic Programming Optimality via the Snell Envelope

This module formalizes Proposition 16 of
`arXiv:2606.30118v2` (Appendix A.6, `proof_DP.tex`), establishing finite-horizon optimality of the
backward-induction dynamic programming policy $\tau_{\mathrm{DP}}$ among all stopping times
adapted to the natural filtration of independent reward observations $(X_i)_{i < n}$:

- **Bellman recursion and scalar Snell envelope**: backward Bellman values `dpBellmanValue`
  ($V_i = \mathbb{E}[\max(X_i, V_{i+1})]$ for $i < n$, $V_i = 0$ for $i \ge n$), scalar Snell
  envelope process `dpSnellProcess` ($W_i = \max(X_i, V_{i+1})$ for $i < n$, $W_i = 0$ for
  $i \ge n$), and dynamic-programming stopping rule `dpStoppingTime`
  ($\tau_{\mathrm{DP}} = \min\{i < n : X_i \ge V_{i+1}\}$).
- **Natural-filtration adaptability and independence reduction**: `isStoppingTime_dpStoppingTime`
  showing $\tau_{\mathrm{DP}}$ is a stopping time for `Filtration.natural X hX_meas`, and
  `setIntegral_dpSnellProcess_succ_eq_mul` proving $\int_A W_{i+1}\,d\mu = \mu(A) V_{i+1}$ for
  every event $A \in \mathcal{F}_i$ from mutual independence (`ProbabilityTheory.iIndepFun`).
- **Snell domination, attainment, and DP optimality**: supermartingale domination
  `expectedStoppedReward_le_dpBellmanValue`, exact attainment
  `expectedStoppedReward_dpStoppingTime_eq_dpBellmanValue`, and optimality
  `expectedStoppedReward_le_dpStoppingTime` and `competitiveRatio_le_dpStoppingTime`.

## Main declarations

- `Papers.arxiv_2606_30118.dpBellmanAux`,
  `Papers.arxiv_2606_30118.dpBellmanValue`,
  `Papers.arxiv_2606_30118.dpSnellProcess`,
  `Papers.arxiv_2606_30118.dpStoppingTime`.
- `Papers.arxiv_2606_30118.isStoppingTime_dpStoppingTime`,
  `Papers.arxiv_2606_30118.measurableSet_lt_of_isStoppingTime`,
  `Papers.arxiv_2606_30118.setIntegral_dpSnellProcess_succ_eq_mul`.
- `Papers.arxiv_2606_30118.expectedStoppedReward_le_dpBellmanValue`,
  `Papers.arxiv_2606_30118.expectedStoppedReward_dpStoppingTime_eq_dpBellmanValue`,
  `Papers.arxiv_2606_30118.expectedStoppedReward_le_dpStoppingTime`,
  `Papers.arxiv_2606_30118.competitiveRatio_le_dpStoppingTime`.

## Source correspondence

- `proof_DP.tex` (Appendix A.6, Proposition 16):
  `dpBellmanAux`, `dpBellmanValue`, `dpSnellProcess`, `dpStoppingTime`,
  `isStoppingTime_dpStoppingTime`, `stoppedRewardAt_le_dpSnellProcess`,
  `stoppedRewardAt_dpStoppingTime_eq_dpSnellProcess`, `dpSnellProcess_min_eq_add_sum_indicator`,
  `setIntegral_dpSnellProcess_succ_eq_mul`, `expectedStoppedReward_le_dpBellmanValue`,
  `expectedStoppedReward_dpStoppingTime_eq_dpBellmanValue`,
  `expectedStoppedReward_le_dpStoppingTime`, `competitiveRatio_le_dpStoppingTime`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2606_30118

/-! ### Backward Bellman value recursion -/

/-- Auxiliary backward Bellman value recursion indexed by the number of remaining stages
$k = n - i$. -/
noncomputable def dpBellmanAux {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => ∫ ω, max (X (n - (k + 1)) ω) (dpBellmanAux μ X n k) ∂μ

@[simp]
theorem dpBellmanAux_zero {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) :
    dpBellmanAux μ X n 0 = 0 := by rfl

@[simp]
theorem dpBellmanAux_succ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (n k : ℕ) :
    dpBellmanAux μ X n (k + 1) =
      ∫ ω, max (X (n - (k + 1)) ω) (dpBellmanAux μ X n k) ∂μ := by rfl

/-- Backward Bellman value recursion $V_i = \mathbb{E}[\max(X_i, V_{i+1})]$ for $i < n$ with
terminal value $V_i = 0$ for $i \ge n$. -/
noncomputable def dpBellmanValue {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (n i : ℕ) : ℝ :=
  dpBellmanAux μ X n (n - i)

theorem dpBellmanValue_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (n i : ℕ) :
    dpBellmanValue μ X n i = dpBellmanAux μ X n (n - i) := by rfl

/-- Beyond the horizon $n$, the Bellman continuation value is $0$. -/
theorem dpBellmanValue_of_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) {n i : ℕ} (hi : n ≤ i) :
    dpBellmanValue μ X n i = 0 := by
  rw [dpBellmanValue_def, Nat.sub_eq_zero_of_le hi, dpBellmanAux_zero]

@[simp]
theorem dpBellmanValue_self {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) :
    dpBellmanValue μ X n n = 0 :=
  dpBellmanValue_of_ge μ X le_rfl

/-- Bellman recursion step $V_i = \int \max(X_i(\omega), V_{i+1})\,d\mu(\omega)$ for $i < n$. -/
theorem dpBellmanValue_of_lt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) {n i : ℕ} (hi : i < n) :
    dpBellmanValue μ X n i = ∫ ω, max (X i ω) (dpBellmanValue μ X n (i + 1)) ∂μ := by
  have hsub : n - i = (n - (i + 1)) + 1 := by omega
  have hidx : n - ((n - (i + 1)) + 1) = i := by omega
  rw [dpBellmanValue_def, hsub, dpBellmanAux_succ, hidx, ← dpBellmanValue_def]

/-- The Bellman continuation value $V_i$ is always nonnegative. -/
theorem dpBellmanValue_nonneg {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (n i : ℕ) :
    0 ≤ dpBellmanValue μ X n i := by
  rw [dpBellmanValue_def]
  generalize n - i = k
  induction k with
  | zero => simp [dpBellmanAux_zero]
  | succ k ih =>
    rw [dpBellmanAux_succ]
    exact integral_nonneg fun ω ↦ le_trans ih (le_max_right _ _)

/-- If future rewards $X_j$ ($i \le j < n$) are almost surely bounded above by $C \ge 0$ on a
probability space, then the Bellman continuation value satisfies $V_i \le C$. -/
theorem dpBellmanValue_le_const {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C) {n i : ℕ}
    (hX : ∀ j, i ≤ j → j < n → ∀ᵐ ω ∂μ, X j ω ≤ C) :
    dpBellmanValue μ X n i ≤ C := by
  suffices h : ∀ k j, n - j = k → (∀ r, j ≤ r → r < n → ∀ᵐ ω ∂μ, X r ω ≤ C) →
      dpBellmanValue μ X n j ≤ C from h (n - i) i rfl hX
  intro k
  induction k with
  | zero =>
    intro j hj _
    rw [dpBellmanValue_of_ge μ X (Nat.sub_eq_zero_iff_le.mp hj)]
    exact hC
  | succ k ih =>
    intro j hj hXr
    have hj_lt : j < n := by omega
    have hsucc : n - (j + 1) = k := by omega
    have ih_succ : dpBellmanValue μ X n (j + 1) ≤ C :=
      ih (j + 1) hsucc fun r hr1 hr2 ↦ hXr r (Nat.le_of_succ_le hr1) hr2
    rw [dpBellmanValue_of_lt μ X hj_lt]
    by_cases hInt : Integrable (fun ω ↦ max (X j ω) (dpBellmanValue μ X n (j + 1))) μ
    · have hae : ∀ᵐ ω ∂μ, max (X j ω) (dpBellmanValue μ X n (j + 1)) ≤ C := by
        filter_upwards [hXr j le_rfl hj_lt] with ω hω
        exact max_le hω ih_succ
      calc
        (∫ ω, max (X j ω) (dpBellmanValue μ X n (j + 1)) ∂μ)
          ≤ ∫ _ω : Ω, C ∂μ := integral_mono_ae hInt (integrable_const C) hae
        _ = C := by simp [measureReal_def]
    · rw [integral_undef hInt]
      exact hC

/-- For integrable reward $X_i$ on a finite measure space ($i < n$), the Bellman continuation
value $V_i$ is at least $\mathbb{E}[X_i]$. -/
theorem integral_le_dpBellmanValue_of_lt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} {n i : ℕ} (hi : i < n)
    (hInt : Integrable (X i) μ) :
    (∫ ω, X i ω ∂μ) ≤ dpBellmanValue μ X n i := by
  rw [dpBellmanValue_of_lt μ X hi]
  exact integral_mono hInt (hInt.sup (integrable_const _)) fun ω ↦ le_max_left _ _

/-- On a probability space, the Bellman continuation value is non-increasing in one stage step:
$V_{i+1} \le V_i$ whenever $i < n \implies \mathrm{Integrable}(X_i, \mu)$. -/
theorem dpBellmanValue_succ_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {n i : ℕ} (hInt : i < n → Integrable (X i) μ) :
    dpBellmanValue μ X n (i + 1) ≤ dpBellmanValue μ X n i := by
  by_cases hi : i < n
  · calc
      dpBellmanValue μ X n (i + 1)
        = ∫ _ω : Ω, dpBellmanValue μ X n (i + 1) ∂μ := by simp [measureReal_def]
      _ ≤ ∫ ω, max (X i ω) (dpBellmanValue μ X n (i + 1)) ∂μ :=
          integral_mono (integrable_const _) ((hInt hi).sup (integrable_const _))
            fun ω ↦ le_max_right _ _
      _ = dpBellmanValue μ X n i := (dpBellmanValue_of_lt μ X hi).symm
  · rw [dpBellmanValue_of_ge μ X (Nat.le_succ_of_le (Nat.le_of_not_lt hi))]
    exact dpBellmanValue_nonneg μ X n i

/-- On a probability space, if $X_i$ is integrable for all $i < n$, then `dpBellmanValue μ X n`
is antitone across stage indices. -/
theorem dpBellmanValue_antitone {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X : ℕ → Ω → ℝ} {n : ℕ} (hInt : ∀ i < n, Integrable (X i) μ) :
    Antitone (dpBellmanValue μ X n) :=
  antitone_nat_of_succ_le fun i ↦ dpBellmanValue_succ_le μ fun hi ↦ hInt i hi

/-- Monotonicity of the Bellman value in the reward sequence: if $X_j \le Y_j$ almost surely
for all $i \le j < n$ and each $X_j, Y_j$ is integrable, then $V_i(X) \le V_i(Y)$. -/
theorem dpBellmanValue_mono {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {X Y : ℕ → Ω → ℝ} {n i : ℕ}
    (hX_int : ∀ j, i ≤ j → j < n → Integrable (X j) μ)
    (hY_int : ∀ j, i ≤ j → j < n → Integrable (Y j) μ)
    (hle : ∀ j, i ≤ j → j < n → ∀ᵐ ω ∂μ, X j ω ≤ Y j ω) :
    dpBellmanValue μ X n i ≤ dpBellmanValue μ Y n i := by
  suffices h : ∀ k j, n - j = k →
      (∀ r, j ≤ r → r < n → Integrable (X r) μ) →
      (∀ r, j ≤ r → r < n → Integrable (Y r) μ) →
      (∀ r, j ≤ r → r < n → ∀ᵐ ω ∂μ, X r ω ≤ Y r ω) →
      dpBellmanValue μ X n j ≤ dpBellmanValue μ Y n j from
    h (n - i) i rfl hX_int hY_int hle
  intro k
  induction k with
  | zero =>
    intro j hj _ _ _
    have hge : n ≤ j := Nat.sub_eq_zero_iff_le.mp hj
    rw [dpBellmanValue_of_ge μ X hge, dpBellmanValue_of_ge μ Y hge]
  | succ k ih =>
    intro j hj hX_r hY_r hle_r
    have hj_lt : j < n := by omega
    have ih_succ : dpBellmanValue μ X n (j + 1) ≤ dpBellmanValue μ Y n (j + 1) :=
      ih (j + 1) (by omega)
        (fun r hr1 hr2 ↦ hX_r r (Nat.le_of_succ_le hr1) hr2)
        (fun r hr1 hr2 ↦ hY_r r (Nat.le_of_succ_le hr1) hr2)
        (fun r hr1 hr2 ↦ hle_r r (Nat.le_of_succ_le hr1) hr2)
    rw [dpBellmanValue_of_lt μ X hj_lt, dpBellmanValue_of_lt μ Y hj_lt]
    refine integral_mono_ae ((hX_r j le_rfl hj_lt).sup (integrable_const _))
      ((hY_r j le_rfl hj_lt).sup (integrable_const _)) ?_
    filter_upwards [hle_r j le_rfl hj_lt] with ω hω
    exact max_le_max hω ih_succ

/-! ### Scalar Snell envelope and dynamic-programming stopping rule -/

/-- Scalar Snell envelope process $W_i(\omega) = \max(X_i(\omega), V_{i+1})$ for $i < n$ and
$W_i(\omega) = 0$ for $i \ge n$. -/
noncomputable def dpSnellProcess {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (n i : ℕ) (ω : Ω) : ℝ :=
  if i < n then max (X i ω) (dpBellmanValue μ X n (i + 1)) else 0

theorem dpSnellProcess_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (n i : ℕ) (ω : Ω) :
    dpSnellProcess μ X n i ω =
      if i < n then max (X i ω) (dpBellmanValue μ X n (i + 1)) else 0 := by rfl

@[simp]
theorem dpSnellProcess_of_lt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) {n i : ℕ} (hi : i < n) (ω : Ω) :
    dpSnellProcess μ X n i ω = max (X i ω) (dpBellmanValue μ X n (i + 1)) := by
  simp [dpSnellProcess_def, hi]

@[simp]
theorem dpSnellProcess_of_ge {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) {n i : ℕ} (hi : n ≤ i) (ω : Ω) :
    dpSnellProcess μ X n i ω = 0 := by
  simp [dpSnellProcess_def, Nat.not_lt.mpr hi]

/-- At every stage $i < n$, the Snell envelope dominates the current observation $X_i(\omega)$. -/
theorem le_dpSnellProcess_of_lt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) {n i : ℕ} (hi : i < n) (ω : Ω) :
    X i ω ≤ dpSnellProcess μ X n i ω := by
  rw [dpSnellProcess_of_lt μ X hi]
  exact le_max_left _ _

/-- At every stage $i < n$, the Snell envelope dominates the continuation value $V_{i+1}$. -/
theorem dpBellmanValue_le_dpSnellProcess {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) {n i : ℕ} (hi : i < n) (ω : Ω) :
    dpBellmanValue μ X n (i + 1) ≤ dpSnellProcess μ X n i ω := by
  rw [dpSnellProcess_of_lt μ X hi]
  exact le_max_right _ _

/-- The expected value of the Snell envelope at stage $i$ equals the Bellman value $V_i$. -/
theorem integral_dpSnellProcess {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (n i : ℕ) :
    (∫ ω, dpSnellProcess μ X n i ω ∂μ) = dpBellmanValue μ X n i := by
  by_cases hi : i < n
  · simp [dpSnellProcess_of_lt μ X hi, dpBellmanValue_of_lt μ X hi]
  · have hge : n ≤ i := Nat.le_of_not_lt hi
    simp [dpSnellProcess_of_ge μ X hge, dpBellmanValue_of_ge μ X hge]

/-- Integrability of `dpSnellProcess μ X n i` on a finite measure space when $X_i$ is
integrable. -/
theorem integrable_dpSnellProcess {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {X : ℕ → Ω → ℝ} {n i : ℕ}
    (hInt : i < n → Integrable (X i) μ) :
    Integrable (dpSnellProcess μ X n i) μ := by
  by_cases hi : i < n
  · have heq : dpSnellProcess μ X n i = fun ω ↦ max (X i ω) (dpBellmanValue μ X n (i + 1)) := by
      ext ω; exact dpSnellProcess_of_lt μ X hi ω
    rw [heq]
    exact (hInt hi).sup (integrable_const _)
  · have heq : dpSnellProcess μ X n i = fun _ ↦ (0 : ℝ) := by
      ext ω; exact dpSnellProcess_of_ge μ X (Nat.le_of_not_lt hi) ω
    rw [heq]
    exact integrable_zero _ _ _

/-- Dynamic-programming stopping time
$\tau_{\mathrm{DP}}(\omega) = \min\{i < n : X_i(\omega) \ge V_{i+1}\}$ with default value $n$. -/
noncomputable def dpStoppingTime {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℕ :=
  firstAcceptTime (fun i ↦ {ω' | dpBellmanValue μ X n (i + 1) ≤ X i ω'}) n ω

theorem dpStoppingTime_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    dpStoppingTime μ X n ω =
      firstAcceptTime (fun i ↦ {ω' | dpBellmanValue μ X n (i + 1) ≤ X i ω'}) n ω := by rfl

/-- The DP stopping time over horizon $n$ is at most $n$. -/
theorem dpStoppingTime_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    dpStoppingTime μ X n ω ≤ n :=
  firstAcceptTime_le _ n ω

/-- For strongly measurable stage rewards $X_i$, `dpStoppingTime μ X n` is a stopping time
with respect to the natural filtration generated by $X$. -/
theorem isStoppingTime_dpStoppingTime {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : ℕ → Ω → ℝ} (hX : ∀ i, StronglyMeasurable (X i)) (n : ℕ) :
    IsStoppingTime (Filtration.natural X hX) (fun ω ↦ (dpStoppingTime μ X n ω : ℕ∞)) := by
  simp_rw [dpStoppingTime_def]
  exact isStoppingTime_firstAcceptTime (Filtration.natural X hX) fun i _ ↦
    (Filtration.stronglyAdapted_natural hX i).measurable measurableSet_Ici

/-- Pathwise Snell domination: for any stopping rule $\tau$, the stopped reward is bounded above
by the Snell envelope at $\min(\tau(\omega), n)$. -/
theorem stoppedRewardAt_le_dpSnellProcess {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) (τ : Ω → ℕ) (ω : Ω) :
    stoppedRewardAt X n τ ω ≤ dpSnellProcess μ X n (min (τ ω) n) ω := by
  rw [stoppedRewardAt_def]
  split_ifs with hlt
  · rw [Nat.min_eq_left (le_of_lt hlt)]
    exact le_dpSnellProcess_of_lt μ X hlt ω
  · rw [Nat.min_eq_right (Nat.le_of_not_lt hlt), dpSnellProcess_of_ge μ X le_rfl]

/-- Pathwise attainment: at the DP stopping time $\tau_{\mathrm{DP}}$, the stopped reward coincides
with the stopped Snell envelope $W_{\min(\tau_{\mathrm{DP}}, n)}$. -/
theorem stoppedRewardAt_dpStoppingTime_eq_dpSnellProcess {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    stoppedRewardAt X n (dpStoppingTime μ X n) ω =
      dpSnellProcess μ X n (min (dpStoppingTime μ X n ω) n) ω := by
  rw [stoppedRewardAt_def]
  split_ifs with hlt
  · rw [Nat.min_eq_left (le_of_lt hlt), dpSnellProcess_of_lt μ X hlt]
    have hlt' : firstAcceptTime (fun i ↦ {ω' | dpBellmanValue μ X n (i + 1) ≤ X i ω'}) n ω <
        n := by
      simpa [dpStoppingTime_def] using hlt
    have hmem := mem_of_firstAcceptTime_lt
      (fun i ↦ {ω' | dpBellmanValue μ X n (i + 1) ≤ X i ω'}) hlt'
    have hge : dpBellmanValue μ X n (dpStoppingTime μ X n ω + 1) ≤
        X (dpStoppingTime μ X n ω) ω := by
      simpa [dpStoppingTime_def] using mem_ofPred.mp hmem
    exact (max_eq_left hge).symm
  · have heq : dpStoppingTime μ X n ω = n :=
      le_antisymm (dpStoppingTime_le μ X n ω) (Nat.le_of_not_lt hlt)
    simp [heq]

/-- Before the DP stopping time ($i < \tau_{\mathrm{DP}}(\omega)$ with $i < n$), the Snell envelope
equals the continuation value $V_{i+1}$. -/
theorem dpSnellProcess_eq_dpBellmanValue_of_lt_dpStoppingTime {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (X : ℕ → Ω → ℝ) {n i : ℕ} (hi : i < n) {ω : Ω}
    (hlt : i < dpStoppingTime μ X n ω) :
    dpSnellProcess μ X n i ω = dpBellmanValue μ X n (i + 1) := by
  rw [dpSnellProcess_of_lt μ X hi]
  have hlt' : i < firstAcceptTime (fun k ↦ {ω' | dpBellmanValue μ X n (k + 1) ≤ X k ω'}) n ω := by
    simpa [dpStoppingTime_def] using hlt
  have hnot := notMem_of_lt_firstAcceptTime
    (fun k ↦ {ω' | dpBellmanValue μ X n (k + 1) ≤ X k ω'}) hi hlt'
  have hlt_val : X i ω < dpBellmanValue μ X n (i + 1) :=
    lt_of_not_ge fun hge ↦ hnot (mem_ofPred.mpr hge)
  exact max_eq_right (le_of_lt hlt_val)

/-- Telescoping identity for the Snell process stopped at $\min(\tau(\omega), n)$:
$W_{\min(\tau, n)} = W_0 + \sum_{i=0}^{n-1} (W_{i+1} - W_i) \mathbf{1}\{\tau > i\}$. -/
theorem dpSnellProcess_min_eq_add_sum_indicator {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : ℕ → Ω → ℝ) (n : ℕ) (τ : Ω → ℕ) (ω : Ω) :
    dpSnellProcess μ X n (min (τ ω) n) ω =
      dpSnellProcess μ X n 0 ω +
        ∑ i ∈ Finset.range n,
          ({ω' : Ω | i < τ ω'}.indicator
            (fun ω' ↦ dpSnellProcess μ X n (i + 1) ω' - dpSnellProcess μ X n i ω')) ω := by
  let W := dpSnellProcess μ X n
  have htele : ∀ m : ℕ,
      W (min (τ ω) m) ω =
        W 0 ω +
          ∑ i ∈ Finset.range m,
            ({ω' : Ω | i < τ ω'}.indicator (fun ω' ↦ W (i + 1) ω' - W i ω')) ω := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ← add_assoc, ← ih]
      by_cases hlt : m < τ ω
      · have hmem : ω ∈ {ω' : Ω | m < τ ω'} := mem_ofPred.mpr hlt
        rw [Set.indicator_of_mem hmem, Nat.min_eq_right (le_of_lt hlt),
          Nat.min_eq_right (Nat.succ_le_of_lt hlt)]
        ring
      · have hnot : ω ∉ {ω' : Ω | m < τ ω'} := fun h ↦ hlt (mem_ofPred.mp h)
        have hle : τ ω ≤ m := Nat.le_of_not_lt hlt
        rw [Set.indicator_of_notMem hnot, add_zero, Nat.min_eq_left hle,
          Nat.min_eq_left (le_trans hle (Nat.le_succ m))]
  exact htele n

/-! ### Natural-filtration independence and Proposition 16 (DP optimality) -/

/-- For any stopping time $\tau : \Omega \to \mathbb{N}$ with respect to a filtration
$\mathcal{F}$ on $\mathbb{N}$, the continuation event $\{i < \tau\}$ is
$\mathcal{F}_i$-measurable. -/
theorem measurableSet_lt_of_isStoppingTime {Ω : Type*} {m : MeasurableSpace Ω}
    {ℱ : Filtration ℕ m} {τ : Ω → ℕ} (hτ : IsStoppingTime ℱ (fun ω ↦ (τ ω : ℕ∞)))
    (i : ℕ) :
    MeasurableSet[ℱ i] {ω : Ω | i < τ ω} := by
  have heq : {ω : Ω | i < τ ω} = {ω : Ω | (i : ℕ∞) < (τ ω : ℕ∞)} := by
    ext ω; simp
  rw [heq]
  exact hτ.measurableSet_gt i

/-- By mutual independence of $(X_k)$, for every stage $i$ and every $\mathcal{F}_i$-measurable
event $A$, the set integral of the next-stage Snell envelope $W_{i+1}$ over $A$ factors as
$\int_A W_{i+1}\,d\mu = \mu(A) V_{i+1}$. -/
theorem setIntegral_dpSnellProcess_succ_eq_mul {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {X : ℕ → Ω → ℝ} (hX_meas : ∀ i, StronglyMeasurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ) (n i : ℕ)
    {A : Set Ω} (hA : MeasurableSet[Filtration.natural X hX_meas i] A) :
    (∫ ω in A, dpSnellProcess μ X n (i + 1) ω ∂μ) =
      μ.real A * dpBellmanValue μ X n (i + 1) := by
  let f : ℝ → ℝ := fun x ↦
    if i + 1 < n then max x (dpBellmanValue μ X n (i + 2)) else 0
  have hf_meas : Measurable f := by
    by_cases h : i + 1 < n
    · have heq : f = fun x ↦ max x (dpBellmanValue μ X n (i + 2)) := by
        ext x; simp [f, h]
      rw [heq]
      exact measurable_id.max measurable_const
    · have heq : f = fun _ ↦ (0 : ℝ) := by
        ext x; simp [f, h]
      rw [heq]
      exact measurable_const
  have hW_eq : ∀ ω, dpSnellProcess μ X n (i + 1) ω = f (X (i + 1) ω) := fun ω ↦ by
    dsimp only [f]
    rw [dpSnellProcess_def]
  have hindep :
      ProbabilityTheory.Indep (Filtration.natural X hX_meas i)
        (MeasurableSpace.comap (X (i + 1)) inferInstance) μ :=
    (hX_indep.indep_comap_natural_of_lt hX_meas (Nat.lt_succ_self i)).symm
  have hsplit := hindep.setIntegral_eq_mul ((Filtration.natural X hX_meas).le i)
    (hX_meas (i + 1)).measurable.aemeasurable hA hf_meas.aestronglyMeasurable
  have hfull : (∫ ω, f (X (i + 1) ω) ∂μ) = dpBellmanValue μ X n (i + 1) := by
    simp_rw [← hW_eq]
    exact integral_dpSnellProcess μ X n (i + 1)
  rw [hfull] at hsplit
  simpa [← hW_eq] using hsplit

/-- Supermartingale domination (Proposition 16, Part C): for independent strongly measurable
stage rewards $X_i$ integrable on $i < n$ and any stopping time $\tau$ adapted to the natural
filtration, $\mathbb{E}[X_\tau] \le V_0$. -/
theorem expectedStoppedReward_le_dpBellmanValue {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (n : ℕ) (τ : Ω → ℕ)
    (hX_meas : ∀ i, StronglyMeasurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hInt : ∀ i < n, Integrable (X i) μ)
    (hτ : IsStoppingTime (Filtration.natural X hX_meas) (fun ω ↦ (τ ω : ℕ∞))) :
    expectedStoppedReward μ X n τ ≤ dpBellmanValue μ X n 0 := by
  have hmeas : ∀ i, MeasurableSet {ω : Ω | i < τ ω} := fun i ↦
    (Filtration.natural X hX_meas).le i _ (measurableSet_lt_of_isStoppingTime hτ i)
  have hcond : ∀ i,
      (∫ ω in {ω' : Ω | i < τ ω'}, dpSnellProcess μ X n (i + 1) ω ∂μ) =
        μ.real {ω' : Ω | i < τ ω'} * dpBellmanValue μ X n (i + 1) := fun i ↦
    setIntegral_dpSnellProcess_succ_eq_mul μ hX_meas hX_indep n i
      (measurableSet_lt_of_isStoppingTime hτ i)
  have hW_int : ∀ i ≤ n, Integrable (dpSnellProcess μ X n i) μ := fun i _ ↦
    integrable_dpSnellProcess μ (fun hi ↦ hInt i hi)
  have hind_int : ∀ i ∈ Finset.range n,
      Integrable ({ω' : Ω | i < τ ω'}.indicator
        (fun ω' ↦ dpSnellProcess μ X n (i + 1) ω' - dpSnellProcess μ X n i ω')) μ := by
    intro i hi
    have hilt : i < n := Finset.mem_range.mp hi
    exact ((hW_int (i + 1) (Nat.succ_le_of_lt hilt)).sub
      (hW_int i (le_of_lt hilt))).indicator (hmeas i)
  have hW_stop_int : Integrable (fun ω ↦ dpSnellProcess μ X n (min (τ ω) n) ω) μ := by
    have hpt : (fun ω ↦ dpSnellProcess μ X n (min (τ ω) n) ω) =
        fun ω ↦ dpSnellProcess μ X n 0 ω +
          ∑ i ∈ Finset.range n,
            ({ω' : Ω | i < τ ω'}.indicator
              (fun ω' ↦ dpSnellProcess μ X n (i + 1) ω' - dpSnellProcess μ X n i ω')) ω := by
      ext ω; exact dpSnellProcess_min_eq_add_sum_indicator μ X n τ ω
    rw [hpt]
    exact (hW_int 0 (Nat.zero_le n)).add (integrable_finsetSum (Finset.range n) hind_int)
  have hstop_int : Integrable (stoppedRewardAt X n τ) μ := by
    have hpt : stoppedRewardAt X n τ =
        fun ω ↦ ∑ i ∈ Finset.range n, ({ω' : Ω | τ ω' = i}.indicator (X i)) ω := by
      ext ω; exact stoppedRewardAt_eq_sum_indicator X n τ ω
    rw [hpt]
    refine integrable_finsetSum (Finset.range n) fun i hi ↦ ?_
    have hilt : i < n := Finset.mem_range.mp hi
    have hset : {ω' : Ω | τ ω' = i} =
        {ω' : Ω | i < τ ω'}ᶜ ∩ ⋂ j ∈ Finset.range i, {ω' : Ω | j < τ ω'} := by
      ext ω'
      simp only [mem_inter_iff, mem_compl_iff, mem_iInter, Finset.mem_range, mem_ofPred]
      constructor
      · intro heq; rw [heq]; exact ⟨Nat.lt_irrefl i, fun j hj ↦ hj⟩
      · rintro ⟨hle, hgt⟩
        have h1 : τ ω' ≤ i := Nat.le_of_not_lt hle
        by_contra hne
        have hlt : τ ω' < i := lt_of_le_of_ne h1 hne
        exact Nat.lt_irrefl (τ ω') (hgt (τ ω') hlt)
    have hmeas_eq : MeasurableSet {ω' : Ω | τ ω' = i} := by
      rw [hset]
      refine (hmeas i).compl.inter ?_
      exact Finset.measurableSet_biInter (Finset.range i) fun j _ ↦ hmeas j
    exact (hInt i hilt).indicator hmeas_eq
  have hle1 : expectedStoppedReward μ X n τ ≤
      ∫ ω, dpSnellProcess μ X n (min (τ ω) n) ω ∂μ := by
    rw [expectedStoppedReward_def]
    exact integral_mono hstop_int hW_stop_int (stoppedRewardAt_le_dpSnellProcess μ X n τ)
  refine le_trans hle1 ?_
  have hpt : (fun ω ↦ dpSnellProcess μ X n (min (τ ω) n) ω) =
      fun ω ↦ dpSnellProcess μ X n 0 ω +
        ∑ i ∈ Finset.range n,
          ({ω' : Ω | i < τ ω'}.indicator
            (fun ω' ↦ dpSnellProcess μ X n (i + 1) ω' - dpSnellProcess μ X n i ω')) ω := by
    ext ω; exact dpSnellProcess_min_eq_add_sum_indicator μ X n τ ω
  rw [hpt, integral_add (hW_int 0 (Nat.zero_le n))
    (integrable_finsetSum (Finset.range n) hind_int),
    integral_dpSnellProcess μ X n 0, integral_finsetSum (Finset.range n) hind_int]
  suffices hsum_nonpos :
      ∑ i ∈ Finset.range n,
        (∫ ω, ({ω' : Ω | i < τ ω'}.indicator
          (fun ω' ↦ dpSnellProcess μ X n (i + 1) ω' - dpSnellProcess μ X n i ω')) ω ∂μ) ≤ 0 by
    linarith
  refine Finset.sum_nonpos fun i hi ↦ ?_
  have hilt : i < n := Finset.mem_range.mp hi
  rw [integral_indicator (hmeas i),
    integral_sub (hW_int (i + 1) (Nat.succ_le_of_lt hilt)).integrableOn
      (hW_int i (le_of_lt hilt)).integrableOn]
  have hlow : μ.real {ω' : Ω | i < τ ω'} * dpBellmanValue μ X n (i + 1) ≤
      ∫ ω in {ω' : Ω | i < τ ω'}, dpSnellProcess μ X n i ω ∂μ := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (measure_ne_top μ _))
      (hW_int i (le_of_lt hilt)).integrableOn (hmeas i)
      (fun ω _ ↦ dpBellmanValue_le_dpSnellProcess μ X hilt ω)
  linarith [hcond i]

/-- Exact Bellman value attainment by the DP stopping time $\tau_{\mathrm{DP}}$ (Proposition 16,
Part D): for independent strongly measurable stage rewards $X_i$ integrable on $i < n$,
$\mathbb{E}[X_{\tau_{\mathrm{DP}}}] = V_0$. -/
theorem expectedStoppedReward_dpStoppingTime_eq_dpBellmanValue {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (n : ℕ)
    (hX_meas : ∀ i, StronglyMeasurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hInt : ∀ i < n, Integrable (X i) μ) :
    expectedStoppedReward μ X n (dpStoppingTime μ X n) = dpBellmanValue μ X n 0 := by
  have hτ_dp : IsStoppingTime (Filtration.natural X hX_meas)
      (fun ω ↦ (dpStoppingTime μ X n ω : ℕ∞)) :=
    isStoppingTime_dpStoppingTime μ hX_meas n
  have hmeas : ∀ i, MeasurableSet {ω : Ω | i < dpStoppingTime μ X n ω} := fun i ↦
    (Filtration.natural X hX_meas).le i _ (measurableSet_lt_of_isStoppingTime hτ_dp i)
  have hcond : ∀ i,
      (∫ ω in {ω' : Ω | i < dpStoppingTime μ X n ω'}, dpSnellProcess μ X n (i + 1) ω ∂μ) =
        μ.real {ω' : Ω | i < dpStoppingTime μ X n ω'} * dpBellmanValue μ X n (i + 1) := fun i ↦
    setIntegral_dpSnellProcess_succ_eq_mul μ hX_meas hX_indep n i
      (measurableSet_lt_of_isStoppingTime hτ_dp i)
  have hW_int : ∀ i ≤ n, Integrable (dpSnellProcess μ X n i) μ := fun i _ ↦
    integrable_dpSnellProcess μ (fun hi ↦ hInt i hi)
  have hind_int : ∀ i ∈ Finset.range n,
      Integrable ({ω' : Ω | i < dpStoppingTime μ X n ω'}.indicator
        (fun ω' ↦ dpSnellProcess μ X n (i + 1) ω' - dpSnellProcess μ X n i ω')) μ := by
    intro i hi
    have hilt : i < n := Finset.mem_range.mp hi
    exact ((hW_int (i + 1) (Nat.succ_le_of_lt hilt)).sub
      (hW_int i (le_of_lt hilt))).indicator (hmeas i)
  rw [expectedStoppedReward_def]
  have hpt : stoppedRewardAt X n (dpStoppingTime μ X n) =
      fun ω ↦ dpSnellProcess μ X n 0 ω +
        ∑ i ∈ Finset.range n,
          ({ω' : Ω | i < dpStoppingTime μ X n ω'}.indicator
            (fun ω' ↦ dpSnellProcess μ X n (i + 1) ω' - dpSnellProcess μ X n i ω')) ω := by
    ext ω
    rw [stoppedRewardAt_dpStoppingTime_eq_dpSnellProcess,
      dpSnellProcess_min_eq_add_sum_indicator]
  rw [hpt, integral_add (hW_int 0 (Nat.zero_le n))
    (integrable_finsetSum (Finset.range n) hind_int),
    integral_dpSnellProcess μ X n 0, integral_finsetSum (Finset.range n) hind_int]
  suffices hsum_zero :
      ∑ i ∈ Finset.range n,
        (∫ ω, ({ω' : Ω | i < dpStoppingTime μ X n ω'}.indicator
          (fun ω' ↦ dpSnellProcess μ X n (i + 1) ω' - dpSnellProcess μ X n i ω')) ω ∂μ) = 0 by
    linarith
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hilt : i < n := Finset.mem_range.mp hi
  rw [integral_indicator (hmeas i),
    integral_sub (hW_int (i + 1) (Nat.succ_le_of_lt hilt)).integrableOn
      (hW_int i (le_of_lt hilt)).integrableOn, hcond i]
  have hWi_eq :
      (∫ ω in {ω' : Ω | i < dpStoppingTime μ X n ω'}, dpSnellProcess μ X n i ω ∂μ) =
        μ.real {ω' : Ω | i < dpStoppingTime μ X n ω'} * dpBellmanValue μ X n (i + 1) := by
    rw [← smul_eq_mul, ← setIntegral_const]
    refine setIntegral_congr_fun (hmeas i) fun ω hω ↦ ?_
    exact dpSnellProcess_eq_dpBellmanValue_of_lt_dpStoppingTime μ X hilt (mem_ofPred.mp hω)
  linarith

/-- Dynamic programming optimality theorem (Proposition 16):
for independent strongly measurable stage rewards $X_i$ integrable on $i < n$, the DP stopping time
$\tau_{\mathrm{DP}}$ maximizes expected stopped reward among all natural-filtration stopping
times $\tau$. -/
theorem expectedStoppedReward_le_dpStoppingTime {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (n : ℕ) (τ : Ω → ℕ)
    (hX_meas : ∀ i, StronglyMeasurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hInt : ∀ i < n, Integrable (X i) μ)
    (hτ : IsStoppingTime (Filtration.natural X hX_meas) (fun ω ↦ (τ ω : ℕ∞))) :
    expectedStoppedReward μ X n τ ≤ expectedStoppedReward μ X n (dpStoppingTime μ X n) := by
  rw [expectedStoppedReward_dpStoppingTime_eq_dpBellmanValue μ X n hX_meas hX_indep hInt]
  exact expectedStoppedReward_le_dpBellmanValue μ X n τ hX_meas hX_indep hInt hτ

/-- Dynamic programming competitive-ratio optimality: for independent strongly measurable stage
rewards $X_i$ integrable on $i < n$, $\mathrm{CR}_n(\tau) \le \mathrm{CR}_n(\tau_{\mathrm{DP}})$
for every natural-filtration stopping time $\tau$. -/
theorem competitiveRatio_le_dpStoppingTime {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : ℕ → Ω → ℝ) (n : ℕ) (τ : Ω → ℕ)
    (hX_meas : ∀ i, StronglyMeasurable (X i))
    (hX_indep : ProbabilityTheory.iIndepFun X μ)
    (hInt : ∀ i < n, Integrable (X i) μ)
    (hτ : IsStoppingTime (Filtration.natural X hX_meas) (fun ω ↦ (τ ω : ℕ∞))) :
    competitiveRatio μ X n τ ≤ competitiveRatio μ X n (dpStoppingTime μ X n) := by
  rw [competitiveRatio_def, competitiveRatio_def]
  have hnonneg : 0 ≤ expectedProphetMax μ X n := by
    rw [expectedProphetMax_def]
    exact integral_nonneg (show 0 ≤ prophetMax X n from prophetMax_nonneg X n)
  exact div_le_div_of_nonneg_right
    (expectedStoppedReward_le_dpStoppingTime μ X n τ hX_meas hX_indep hInt hτ)
    hnonneg

end Papers.arxiv_2606_30118
