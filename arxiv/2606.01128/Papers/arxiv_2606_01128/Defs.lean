module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tehila Dahan, Bassel Hamoud, Roie Reshef,
   Martin Jaggi, Kfir Y. Levy, "Local MixVR: Breaking the Communication-Sample Dependence in
   Distributed Learning", arXiv:2606.01128v1, https://arxiv.org/abs/2606.01128. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.MachineLearning.LossMinimization.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core definitions for Local MixVR (`arXiv:2606.01128v1`)

This module defines the synchronization schedule, budget-mixing split (`K_loc`, `K_avg`),
product probability space for `M` workers over `T` steps, Algorithms 1–3 (`μ²-SGD`,
accumulation and drift correction, and Local MixVR), and the paper's iterate accessors,
local stochastic errors `ε_t^(i)`, local/global optimality gaps `Δ_t^(i)` / `Δ_t`,
martingale-difference noise terms `v_τ^(i)` / `ṽ_{τ-1}^(i)`, and distance bounds `D̃_t^2`.

## Main definitions

* `Papers.arxiv_2606_01128.isSync`, `lastSync`, `numSyncs`: synchronization schedule.
* `Papers.arxiv_2606_01128.kLoc`, `kAvg`: budget-mixing split `⌊(1 - α) K⌋` and `⌈α K⌉`.
* `Papers.arxiv_2606_01128.SampleSpace`, `stepMeasure`, `sampleMeasure`: i.i.d. product
  probability space over steps, workers, and minibatch samples.
* `Papers.arxiv_2606_01128.mu2SgdStep`, `accumulationStep`, `localMixVRStep`, `localMixVRRun`:
  Algorithms 1, 2, and 3 from the paper.
* `Papers.arxiv_2606_01128.xIter`, `bxIter`, `dIter`, `xAvg`, `bxAvg`, `evalPoint`,
  `epsIter`, `deltaIter`, `deltaGlobal`, `vIter`, `vTildeIter`, `tildeDSq`, `tildeDSqPathwise`.

## Main results

* Basic combinatorial properties of `isSync`, `lastSync`, `numSyncs`, `kLoc`, and `kAvg`.
* One-step unfolding lemmas for `localMixVRRun` in both local and synchronization steps.
-/

public section

open MeasureTheory Finset

namespace Papers.arxiv_2606_01128

/-! ### Synchronization schedule and budget mixing -/

/-- Step `t ≥ 1` is a synchronization step when `(K_loc + 1) ∣ t` (each round consists of
`K_loc` local steps followed by one synchronization step). -/
@[expose] def isSync (K_loc t : ℕ) : Prop :=
  (K_loc + 1) ∣ t

instance instDecidableIsSync (K_loc t : ℕ) : Decidable (isSync K_loc t) :=
  inferInstanceAs (Decidable ((K_loc + 1) ∣ t))

/-- Number of completed synchronization steps up to iteration `t`. -/
@[expose] def numSyncs (K_loc t : ℕ) : ℕ :=
  t / (K_loc + 1)

/-- Last synchronization step at or before iteration `t` (`0` before the first sync). -/
@[expose] def lastSync (K_loc t : ℕ) : ℕ :=
  numSyncs K_loc t * (K_loc + 1)

/-- Local-step budget `K_loc = ⌊(1 - α) K⌋`. -/
@[expose] noncomputable def kLoc (α : ℝ) (K : ℕ) : ℕ :=
  ⌊(1 - α) * (K : ℝ)⌋₊

/-- Accumulation minibatch size `K_avg = ⌈α K⌉`. -/
@[expose] noncomputable def kAvg (α : ℝ) (K : ℕ) : ℕ :=
  ⌈α * (K : ℝ)⌉₊

/-- Default STORM momentum schedule `β_t = 1 / t`. -/
@[expose] noncomputable def betaSched (t : ℕ) : ℝ :=
  (t : ℝ)⁻¹

/-- Default anytime averaging weight `γ_t = 2 / (t + 2)`. -/
@[expose] noncomputable def gammaSched (t : ℕ) : ℝ :=
  2 / ((t : ℝ) + 2)

/-- Default linear step-size schedule `η_t = t · η`. -/
@[expose] def etaSched (η : ℝ) (t : ℕ) : ℝ :=
  (t : ℝ) * η

/-- Triangular weight `α_{1:t} = ∑_{τ=1}^t τ = t (t + 1) / 2`. -/
@[expose] noncomputable def alphaCum (t : ℕ) : ℝ :=
  (t : ℝ) * ((t : ℝ) + 1) / 2

theorem isSync_iff (K_loc t : ℕ) : isSync K_loc t ↔ (K_loc + 1) ∣ t := by
  rfl

theorem isSync_zero (t : ℕ) : isSync 0 t := by
  simp [isSync]

theorem numSyncs_eq_div (K_loc t : ℕ) : numSyncs K_loc t = t / (K_loc + 1) := by
  rfl

theorem numSyncs_zero (t : ℕ) : numSyncs 0 t = t := by
  simp [numSyncs]

theorem lastSync_eq (K_loc t : ℕ) : lastSync K_loc t = numSyncs K_loc t * (K_loc + 1) := by
  rfl

theorem lastSync_zero (t : ℕ) : lastSync 0 t = t := by
  simp [lastSync, numSyncs]

theorem lastSync_le (K_loc t : ℕ) : lastSync K_loc t ≤ t := by
  simpa [lastSync, numSyncs, Nat.mul_comm] using Nat.mul_div_le t (K_loc + 1)

theorem sub_lastSync_le (K_loc t : ℕ) : t - lastSync K_loc t ≤ K_loc := by
  have hdiv := Nat.div_add_mod t (K_loc + 1)
  have hmod : t % (K_loc + 1) < K_loc + 1 := Nat.mod_lt t (Nat.succ_pos K_loc)
  have hmul : lastSync K_loc t = (K_loc + 1) * (t / (K_loc + 1)) := by
    simp [lastSync, numSyncs, Nat.mul_comm]
  omega

theorem isSync_lastSync (K_loc t : ℕ) : isSync K_loc (lastSync K_loc t) := by
  exact dvd_mul_left (K_loc + 1) (numSyncs K_loc t)

theorem not_isSync_of_gt_lastSync {K_loc t τ : ℕ} (h1 : lastSync K_loc t < τ) (h2 : τ ≤ t) :
    ¬ isSync K_loc τ := by
  intro ⟨q, hq⟩
  have hqle : q ≤ numSyncs K_loc t := by
    have : (K_loc + 1) * q ≤ t := hq ▸ h2
    exact (Nat.le_div_iff_mul_le (Nat.succ_pos K_loc)).2 (by rwa [Nat.mul_comm])
  have hle : τ ≤ lastSync K_loc t := by
    calc τ = (K_loc + 1) * q := hq
      _ = q * (K_loc + 1) := Nat.mul_comm _ _
      _ ≤ numSyncs K_loc t * (K_loc + 1) := Nat.mul_le_mul_right _ hqle
  omega

theorem lastSync_eq_self_of_isSync {K_loc t : ℕ} (h : isSync K_loc t) : lastSync K_loc t = t := by
  rcases h with ⟨q, rfl⟩
  simp [lastSync, numSyncs, Nat.mul_comm]

theorem lastSync_pred_lt_of_not_isSync {K_loc t : ℕ} (h : ¬ isSync K_loc t) :
    lastSync K_loc t < t := by
  have hle := lastSync_le K_loc t
  have hne : lastSync K_loc t ≠ t := fun heq => h (heq ▸ isSync_lastSync K_loc t)
  omega

theorem lastSync_mono {K_loc s t : ℕ} (hst : s ≤ t) : lastSync K_loc s ≤ lastSync K_loc t := by
  exact Nat.mul_le_mul_right _ (Nat.div_le_div_right hst)

theorem numSyncs_mono {K_loc s t : ℕ} (hst : s ≤ t) : numSyncs K_loc s ≤ numSyncs K_loc t :=
  Nat.div_le_div_right hst

theorem card_filter_isSync_lastSync (K_loc t : ℕ) :
    ((Finset.Icc 1 (lastSync K_loc t)).filter (fun τ => isSync K_loc τ)).card =
      numSyncs K_loc t := by
  have hbij :
      (Finset.Icc 1 (lastSync K_loc t)).filter (fun τ => isSync K_loc τ) =
        (Finset.Icc 1 (numSyncs K_loc t)).image (fun r => r * (K_loc + 1)) := by
    ext τ
    rw [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    simp only [Finset.mem_Icc, isSync]
    constructor
    · rintro ⟨⟨h1, h2⟩, ⟨r, rfl⟩⟩
      refine ⟨r, ⟨?_, ?_⟩, Nat.mul_comm _ _⟩
      · by_contra hr0
        have : r = 0 := by omega
        subst this; omega
      · have h2' : (K_loc + 1) * r ≤ (K_loc + 1) * numSyncs K_loc t := by
          simpa [lastSync, Nat.mul_comm] using h2
        exact Nat.le_of_mul_le_mul_left h2' (Nat.succ_pos K_loc)
    · rintro ⟨r, ⟨hr1, hr2⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, ⟨r, Nat.mul_comm _ _⟩⟩
      · exact (Nat.le_mul_of_pos_right 1 (Nat.succ_pos K_loc)).trans
          (Nat.mul_le_mul_right _ hr1)
      · exact Nat.mul_le_mul_right _ hr2
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos K_loc) hab

theorem card_filter_not_isSync_lastSync (K_loc t : ℕ) :
    ((Finset.Icc 1 (lastSync K_loc t)).filter (fun τ => ¬ isSync K_loc τ)).card =
      numSyncs K_loc t * K_loc := by
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.Icc 1 (lastSync K_loc t))
    (p := fun τ => isSync K_loc τ)
  rw [card_filter_isSync_lastSync, Nat.card_Icc] at hsum
  have hlast : lastSync K_loc t = numSyncs K_loc t * K_loc + numSyncs K_loc t := by
    simp [lastSync, Nat.mul_add]
  omega

theorem kLoc_half (K : ℕ) : kLoc (1 / 2 : ℝ) K = K / 2 := by
  unfold kLoc
  rw [Nat.floor_eq_iff (by positivity)]
  have h1 : (K / 2 : ℕ) * 2 ≤ K := Nat.div_mul_le_self K 2
  have h2 : K < (K / 2 + 1) * 2 := by omega
  have h1' : ((K / 2 : ℕ) : ℝ) * 2 ≤ (K : ℝ) := by exact_mod_cast h1
  have h2' : (K : ℝ) < (((K / 2 : ℕ) : ℝ) + 1) * 2 := by exact_mod_cast h2
  constructor <;> linarith

theorem kAvg_half (K : ℕ) : kAvg (1 / 2 : ℝ) K = (K + 1) / 2 := by
  unfold kAvg
  by_cases hK : K = 0
  · subst hK; simp
  · rw [Nat.ceil_eq_iff (by omega)]
    have h1 : ((K + 1) / 2 - 1) * 2 < K := by omega
    have h2 : K ≤ ((K + 1) / 2) * 2 := by omega
    have h1' : (((K + 1) / 2 - 1 : ℕ) : ℝ) * 2 < (K : ℝ) := by exact_mod_cast h1
    have h2' : (K : ℝ) ≤ (((K + 1) / 2 : ℕ) : ℝ) * 2 := by exact_mod_cast h2
    constructor <;> linarith

theorem kLoc_half_pos_kAvg {K : ℕ} (hK : 1 ≤ K) : 0 < kAvg (1 / 2 : ℝ) K := by
  rw [kAvg_half]; omega

theorem kLoc_half_le_kAvg (K : ℕ) : kLoc (1 / 2 : ℝ) K ≤ kAvg (1 / 2 : ℝ) K := by
  rw [kLoc_half, kAvg_half]; omega

theorem kLoc_half_add_one_ge (K : ℕ) : (K : ℝ) / 2 ≤ (kLoc (1 / 2 : ℝ) K : ℝ) + 1 := by
  rw [kLoc_half]
  have h : K ≤ 2 * (K / 2) + 1 := by omega
  have h' : (K : ℝ) ≤ 2 * ((K / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast h
  linarith

theorem kLoc_half_le_half (K : ℕ) : (kLoc (1 / 2 : ℝ) K : ℝ) ≤ (K : ℝ) / 2 := by
  rw [kLoc_half]
  have h : 2 * (K / 2) ≤ K := by omega
  have h' : 2 * ((K / 2 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast h
  linarith

theorem kLoc_half_one : kLoc (1 / 2 : ℝ) 1 = 0 := by
  rw [kLoc_half]

theorem kAvg_half_one : kAvg (1 / 2 : ℝ) 1 = 1 := by
  rw [kAvg_half]

theorem betaSched_eq_inv (t : ℕ) : betaSched t = (t : ℝ)⁻¹ := rfl

theorem betaSched_one : betaSched 1 = 1 := by
  simp [betaSched]

theorem one_sub_betaSched_nonneg {t : ℕ} (ht : 1 ≤ t) : 0 ≤ 1 - betaSched t := by
  unfold betaSched
  have ht1 : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have : ((t : ℝ))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
  linarith

theorem one_sub_betaSched_le_one (t : ℕ) : 1 - betaSched t ≤ 1 := by
  unfold betaSched
  have : (0 : ℝ) ≤ ((t : ℝ))⁻¹ := by positivity
  linarith

theorem gammaSched_eq_div (t : ℕ) : gammaSched t = 2 / ((t : ℝ) + 2) := rfl

theorem gammaSched_pos (t : ℕ) : 0 < gammaSched t := by
  unfold gammaSched; positivity

theorem gammaSched_nonneg (t : ℕ) : 0 ≤ gammaSched t := (gammaSched_pos t).le

theorem one_sub_gammaSched_eq_div (t : ℕ) : 1 - gammaSched t = (t : ℝ) / ((t : ℝ) + 2) := by
  unfold gammaSched
  have hpos : (0 : ℝ) < (t : ℝ) + 2 := by positivity
  field_simp; ring

theorem one_sub_gammaSched_nonneg (t : ℕ) : 0 ≤ 1 - gammaSched t := by
  rw [one_sub_gammaSched_eq_div]; positivity

theorem etaSched_eq_mul (η : ℝ) (t : ℕ) : etaSched η t = (t : ℝ) * η := rfl

theorem etaSched_zero (t : ℕ) : etaSched 0 t = 0 := by
  simp [etaSched]

theorem alphaCum_eq_mul_div (t : ℕ) : alphaCum t = (t : ℝ) * ((t : ℝ) + 1) / 2 := rfl

theorem alphaCum_zero : alphaCum 0 = 0 := by
  simp [alphaCum]

theorem alphaCum_one : alphaCum 1 = 1 := by
  unfold alphaCum; norm_num

theorem alphaCum_succ (t : ℕ) : alphaCum (t + 1) = alphaCum t + (t + 1 : ℝ) := by
  unfold alphaCum
  push_cast
  ring

theorem alphaCum_pos {t : ℕ} (ht : 1 ≤ t) : 0 < alphaCum t := by
  unfold alphaCum
  have : (0 : ℝ) < t := by exact_mod_cast ht
  positivity

theorem gammaSched_eq_div_alphaCum (t : ℕ) :
    gammaSched t = ((t + 1 : ℕ) : ℝ) / alphaCum (t + 1) := by
  unfold gammaSched alphaCum
  push_cast
  have h1 : (t : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (t : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

theorem one_sub_gammaSched_eq_div_alphaCum (t : ℕ) :
    1 - gammaSched t = alphaCum t / alphaCum (t + 1) := by
  unfold gammaSched alphaCum
  push_cast
  have h1 : (t : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (t : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  ring

theorem sq_div_two_le_alphaCum (t : ℕ) : (t : ℝ) ^ 2 / 2 ≤ alphaCum t := by
  unfold alphaCum
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  nlinarith

/-! ### Product probability space for distributed i.i.d. samples -/

/-- Random samples drawn by all `M` workers at a single step (each worker has a minibatch of
size `K_avg`; local steps consume index `0`). -/
abbrev StepSample (M K_avg : ℕ) (Z : Type*) :=
  Fin M → Fin K_avg → Z

/-- Full i.i.d. sample space for `T` steps, `M` workers, and minibatch size `K_avg`. -/
abbrev SampleSpace (T M K_avg : ℕ) (Z : Type*) :=
  Fin T → StepSample M K_avg Z

/-- Product measure on a single step's samples across `M` workers and `K_avg` minibatch draws. -/
@[expose] noncomputable def stepMeasure (M K_avg : ℕ) {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) : Measure (StepSample M K_avg Z) :=
  Measure.pi fun _ : Fin M => Measure.pi fun _ : Fin K_avg => D

/-- Product measure on all `T` steps of i.i.d. samples. -/
@[expose] noncomputable def sampleMeasure (T M K_avg : ℕ) {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) : Measure (SampleSpace T M K_avg Z) :=
  Measure.pi fun _ : Fin T => stepMeasure M K_avg D

instance instIsProbabilityMeasureStepMeasure (M K_avg : ℕ) {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] :
    IsProbabilityMeasure (stepMeasure M K_avg D) := by
  unfold stepMeasure
  infer_instance

instance instIsProbabilityMeasureSampleMeasure (T M K_avg : ℕ) {Z : Type*} [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] :
    IsProbabilityMeasure (sampleMeasure T M K_avg D) := by
  unfold sampleMeasure
  infer_instance

/-! ### Algorithms 1, 2, and 3 (`μ²-SGD`, Accumulation, and Local MixVR) -/

section Algorithms

variable {E Z : Type*} [AddCommGroup E] [Module ℝ E]

/-- **Algorithm 1 (`μ²-SGD` step, `main.tex:384-396`)**: given `(bx_t, bx_{t-1}, x_t, d_{t-1})`,
stochastic gradient oracle `g`, sample `z`, and parameters `(η_t, β_t, γ_t)`, computes
`(bx_{t+1}, x_{t+1}, d_t)`. -/
@[expose] def mu2SgdStep (g : E → Z → E) (bx bxPrev x dPrev : E) (z : Z) (η β γ : ℝ) : E × E × E :=
  let gt := g bx z
  let tgt := g bxPrev z
  let dt := gt + (1 - β) • (dPrev - tgt)
  let xNext := x - η • dt
  let bxNext := γ • xNext + (1 - γ) • bx
  (bxNext, xNext, dt)

/-- **Algorithm 2 (Accumulation and drift correction for worker `i`, `main.tex:501-518`)**:
averages coupled stochastic gradients over a minibatch of size `K_avg` at the synchronized point
`bxSync` and previous local point `bxPrev`, returning the drift-corrected estimator `d̃_t^(i)`. -/
@[expose] noncomputable def accumulationStep {K_avg : ℕ} (g : E → Z → E) (bxSync bxPrev dPrev : E)
    (batch : Fin K_avg → Z) (β : ℝ) : E :=
  let gt := (K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg, g bxSync (batch k)
  let tgt := (K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg, g bxPrev (batch k)
  gt + (1 - β) • (dPrev - tgt)

/-- State of all `M` workers in **Algorithm 3 (Local MixVR, `main.tex:592-628`)**.
After `n` executed steps (i.e., at the start of iteration `t = n + 1`):
* `x i` is `x_{n+1}^(i)`,
* `bx i` is `x̄_{n+1}^(i)`,
* `prevBx i` is `x̄_n` if `n ∈ S` and `x̄_n^(i)` otherwise (line 604 of Algorithm 3),
* `dPrev i` is `d_n^(i)` (with `d_0^(i) = 0`). -/
@[ext]
structure LocalMixVRState (M : ℕ) (E : Type*) where
  /-- Current local iterates `x_t^(i)`. -/
  x : Fin M → E
  /-- Current anytime-averaged iterates `x̄_t^(i)`. -/
  bx : Fin M → E
  /-- Previous evaluation points `x̄_{t-1}^(i)` (reset to synchronized `x̄_{t-1}` after sync). -/
  prevBx : Fin M → E
  /-- Previous STORM gradient estimators `d_{t-1}^(i)`. -/
  dPrev : Fin M → E

/-- Initial state of Algorithm 3 (`main.tex:599`): `x_1^(i) = x̄_1^(i) = x₀`, `d_0^(i) = 0`. -/
@[expose] def LocalMixVRState.init (M : ℕ) (x₀ : E) : LocalMixVRState M E where
  x := fun _ => x₀
  bx := fun _ => x₀
  prevBx := fun _ => x₀
  dPrev := fun _ => 0

/-- Single iteration `t` (`1`-indexed) of **Algorithm 3 (Local MixVR, `main.tex:592-628`)**. -/
@[expose] noncomputable def localMixVRStep {M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η β γ : ℝ) (t : ℕ) (s : StepSample M K_avg Z) (st : LocalMixVRState M E) :
    LocalMixVRState M E :=
  if isSync K_loc t then
    let bxSync := (M : ℝ)⁻¹ • ∑ j : Fin M, st.bx j
    let xSync := (M : ℝ)⁻¹ • ∑ j : Fin M, st.x j
    let dTilde : Fin M → E := fun i =>
      accumulationStep g bxSync (st.prevBx i) (st.dPrev i) (s i) β
    let dSync := (M : ℝ)⁻¹ • ∑ j : Fin M, dTilde j
    let xNext := xSync - η • dSync
    let bxNext := γ • xNext + (1 - γ) • bxSync
    { x := fun _ => xNext
      bx := fun _ => bxNext
      prevBx := fun _ => bxSync
      dPrev := fun _ => dSync }
  else
    let res : Fin M → E × E × E := fun i =>
      mu2SgdStep g (st.bx i) (st.prevBx i) (st.x i) (st.dPrev i) (s i ⟨0, hKavg⟩) η β γ
    { x := fun i => (res i).2.1
      bx := fun i => (res i).1
      prevBx := fun i => st.bx i
      dPrev := fun i => (res i).2.2 }

/-- Execute `n` steps of **Algorithm 3 (Local MixVR)** on finite-horizon samples
`S : SampleSpace T M K_avg Z`. Steps beyond `T` leave the state unchanged. -/
@[expose] noncomputable def localMixVRRun {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) :
    ℕ → LocalMixVRState M E
  | 0 => LocalMixVRState.init M x₀
  | n + 1 =>
    let st := localMixVRRun g K_loc hKavg η_fn β_fn γ_fn x₀ S n
    if h : n < T then
      localMixVRStep g K_loc hKavg (η_fn (n + 1)) (β_fn (n + 1)) (γ_fn (n + 1)) (n + 1)
        (S ⟨n, h⟩) st
    else
      st

/-! ### 1-indexed iterate accessors matching `main.tex` notation -/

/-- Local iterate `x_t^(i)` (`1`-indexed: `t = 1` is `x₀`). -/
@[expose] noncomputable def xIter {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) (t : ℕ) (i : Fin M) : E :=
  (localMixVRRun g K_loc hKavg η_fn β_fn γ_fn x₀ S (t - 1)).x i

/-- Anytime-averaged local iterate `x̄_t^(i)` (`1`-indexed: `t = 1` is `x₀`). -/
@[expose] noncomputable def bxIter {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) (t : ℕ) (i : Fin M) : E :=
  (localMixVRRun g K_loc hKavg η_fn β_fn γ_fn x₀ S (t - 1)).bx i

/-- Previous reference point `x̄_{t-1}^(i)` (or synchronized `x̄_{t-1}` if `t - 1 ∈ S`). -/
@[expose] noncomputable def prevBxIter {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z)
    (t : ℕ) (i : Fin M) : E :=
  (localMixVRRun g K_loc hKavg η_fn β_fn γ_fn x₀ S (t - 1)).prevBx i

/-- Gradient estimator `d_t^(i)` computed at step `t` (`d_0^(i) = 0`). -/
@[expose] noncomputable def dIter {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) (t : ℕ) (i : Fin M) : E :=
  (localMixVRRun g K_loc hKavg η_fn β_fn γ_fn x₀ S t).dPrev i

/-- Global averaged iterate `x_t := (1 / M) ∑_i x_t^(i)`. -/
@[expose] noncomputable def xAvg {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) (t : ℕ) : E :=
  (M : ℝ)⁻¹ • ∑ i : Fin M, xIter g K_loc hKavg η_fn β_fn γ_fn x₀ S t i

/-- Global averaged momentum iterate `x̄_t := (1 / M) ∑_i x̄_t^(i)`. -/
@[expose] noncomputable def bxAvg {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) (t : ℕ) : E :=
  (M : ℝ)⁻¹ • ∑ i : Fin M, bxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S t i

/-- Evaluation point used at step `t` by worker `i`: `x̄_t` if `t ∈ S`, else `x̄_t^(i)`. -/
@[expose] noncomputable def evalPoint {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z)
    (t : ℕ) (i : Fin M) : E :=
  if isSync K_loc t then
    bxAvg g K_loc hKavg η_fn β_fn γ_fn x₀ S t
  else
    bxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S t i

/-- Local stochastic error `ε_t^(i)` (`main.tex:726-729`):
`d_t^(i) - ∇f(x̄_t)` if `t ∈ S`, and `d_t^(i) - ∇f(x̄_t^(i))` otherwise. -/
@[expose] noncomputable def epsIter {T M K_avg : ℕ} (g : E → Z → E) (gradF : E → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z)
    (t : ℕ) (i : Fin M) : E :=
  dIter g K_loc hKavg η_fn β_fn γ_fn x₀ S t i -
    gradF (evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S t i)

/-- Local optimality gap `Δ_t^(i)` (`main.tex:729-732`):
`f(x̄_t) - f(x⋆)` if `t ∈ S`, and `f(x̄_t^(i)) - f(x⋆)` otherwise. -/
@[expose] noncomputable def deltaIter {T M K_avg : ℕ} (g : E → Z → E) (f : E → ℝ) (xStar : E)
    (K_loc : ℕ) (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E)
    (S : SampleSpace T M K_avg Z) (t : ℕ) (i : Fin M) : ℝ :=
  f (evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S t i) - f xStar

/-- Global optimality gap `Δ_t := f(x̄_t) - f(x⋆)` (`main.tex:734,766`). -/
@[expose] noncomputable def deltaGlobal {T M K_avg : ℕ} (g : E → Z → E) (f : E → ℝ) (xStar : E)
    (K_loc : ℕ) (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E)
    (S : SampleSpace T M K_avg Z) (t : ℕ) : ℝ :=
  f (bxAvg g K_loc hKavg η_fn β_fn γ_fn x₀ S t) - f xStar

/-- Centered gradient noise `v_τ^(i)` from Lemma E.1 (`main.tex:1043-1046`). -/
@[expose] noncomputable def vIter {T M K_avg : ℕ} (g : E → Z → E) (gradF : E → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z)
    (τ : ℕ) (i : Fin M) : E :=
  if h : 0 < τ ∧ τ - 1 < T then
    let s := S ⟨τ - 1, h.2⟩
    let pt := evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i
    if isSync K_loc τ then
      (K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg, (g pt (s i k) - gradF pt)
    else
      g pt (s i ⟨0, hKavg⟩) - gradF pt
  else
    0

/-- Centered stale-point gradient noise `ṽ_{τ-1}^(i)` from Lemma E.1 (`main.tex:1047-1051`). -/
@[expose] noncomputable def vTildeIter {T M K_avg : ℕ} (g : E → Z → E) (gradF : E → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z)
    (τ : ℕ) (i : Fin M) : E :=
  if h : 0 < τ ∧ τ - 1 < T then
    let s := S ⟨τ - 1, h.2⟩
    let pt := prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i
    if isSync K_loc τ then
      (K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg, (g pt (s i k) - gradF pt)
    else
      g pt (s i ⟨0, hKavg⟩) - gradF pt
  else
    0

/-- Martingale-difference increment `ξ_τ^(i) := τ v_τ^(i) - (τ - 1) ṽ_{τ-1}^(i)`
(`main.tex:1053-1056`). -/
@[expose] noncomputable def xiIter {T M K_avg : ℕ} (g : E → Z → E) (gradF : E → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z)
    (τ : ℕ) (i : Fin M) : E :=
  (τ : ℝ) • vIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i -
    ((τ - 1 : ℕ) : ℝ) • vTildeIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i

/-! ### Step-by-step recurrence lemmas for `localMixVRRun` -/

theorem xIter_one {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) (i : Fin M) :
    xIter g K_loc hKavg η_fn β_fn γ_fn x₀ S 1 i = x₀ := by
  rfl

theorem bxIter_one {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) (i : Fin M) :
    bxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S 1 i = x₀ := by
  rfl

theorem dIter_zero {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) (i : Fin M) :
    dIter g K_loc hKavg η_fn β_fn γ_fn x₀ S 0 i = 0 := by
  rfl

theorem xAvg_one {T M K_avg : ℕ} (hM : 0 < M) (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) :
    xAvg g K_loc hKavg η_fn β_fn γ_fn x₀ S 1 = x₀ := by
  unfold xAvg
  simp only [xIter_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ M x₀, smul_smul]
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [inv_mul_cancel₀ hMr, one_smul]

theorem bxAvg_one {T M K_avg : ℕ} (hM : 0 < M) (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) :
    bxAvg g K_loc hKavg η_fn β_fn γ_fn x₀ S 1 = x₀ := by
  unfold bxAvg
  simp only [bxIter_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ M x₀, smul_smul]
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [inv_mul_cancel₀ hMr, one_smul]

theorem xIter_succ_of_not_isSync {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {t : ℕ} (ht1 : 1 ≤ t)
    (htT : t ≤ T) (hsync : ¬ isSync K_loc t) (i : Fin M) :
    xIter g K_loc hKavg η_fn β_fn γ_fn x₀ S (t + 1) i =
      xIter g K_loc hKavg η_fn β_fn γ_fn x₀ S t i -
        η_fn t • dIter g K_loc hKavg η_fn β_fn γ_fn x₀ S t i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  have hnT : n < T := by omega
  simp only [xIter, dIter, Nat.add_sub_cancel, localMixVRRun, hnT, dite_true,
    localMixVRStep, hsync, ite_false, mu2SgdStep]

theorem bxIter_succ_of_not_isSync {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {t : ℕ} (ht1 : 1 ≤ t)
    (htT : t ≤ T) (hsync : ¬ isSync K_loc t) (i : Fin M) :
    bxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S (t + 1) i =
      γ_fn t • xIter g K_loc hKavg η_fn β_fn γ_fn x₀ S (t + 1) i +
        (1 - γ_fn t) • bxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S t i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  have hnT : n < T := by omega
  simp only [bxIter, xIter, Nat.add_sub_cancel, localMixVRRun, hnT, dite_true,
    localMixVRStep, hsync, ite_false, mu2SgdStep]

theorem xIter_succ_of_isSync {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {t : ℕ} (ht1 : 1 ≤ t)
    (htT : t ≤ T) (hsync : isSync K_loc t) (i : Fin M) :
    xIter g K_loc hKavg η_fn β_fn γ_fn x₀ S (t + 1) i =
      xAvg g K_loc hKavg η_fn β_fn γ_fn x₀ S t -
        η_fn t • dIter g K_loc hKavg η_fn β_fn γ_fn x₀ S t i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  have hnT : n < T := by omega
  simp only [xIter, xAvg, dIter, Nat.add_sub_cancel, localMixVRRun, hnT, dite_true,
    localMixVRStep, hsync, ite_true]

theorem bxIter_succ_of_isSync {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {t : ℕ} (ht1 : 1 ≤ t)
    (htT : t ≤ T) (hsync : isSync K_loc t) (i : Fin M) :
    bxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S (t + 1) i =
      γ_fn t • xIter g K_loc hKavg η_fn β_fn γ_fn x₀ S (t + 1) i +
        (1 - γ_fn t) • bxAvg g K_loc hKavg η_fn β_fn γ_fn x₀ S t := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  have hnT : n < T := by omega
  simp only [bxIter, bxAvg, xIter, Nat.add_sub_cancel, localMixVRRun, hnT, dite_true,
    localMixVRStep, hsync, ite_true]

theorem dIter_eq_of_isSync {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {t : ℕ} (ht1 : 1 ≤ t)
    (htT : t ≤ T) (hsync : isSync K_loc t) (i j : Fin M) :
    dIter g K_loc hKavg η_fn β_fn γ_fn x₀ S t i =
      dIter g K_loc hKavg η_fn β_fn γ_fn x₀ S t j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  have hnT : n < T := by omega
  simp only [dIter, localMixVRRun, hnT, dite_true, localMixVRStep, hsync, ite_true]

theorem xIter_succ_eq_of_isSync {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {t : ℕ} (ht1 : 1 ≤ t)
    (htT : t ≤ T) (hsync : isSync K_loc t) (i j : Fin M) :
    xIter g K_loc hKavg η_fn β_fn γ_fn x₀ S (t + 1) i =
      xIter g K_loc hKavg η_fn β_fn γ_fn x₀ S (t + 1) j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  have hnT : n < T := by omega
  simp only [xIter, Nat.add_sub_cancel, localMixVRRun, hnT, dite_true, localMixVRStep, hsync,
    ite_true]

theorem bxIter_succ_eq_of_isSync {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {t : ℕ} (ht1 : 1 ≤ t)
    (htT : t ≤ T) (hsync : isSync K_loc t) (i j : Fin M) :
    bxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S (t + 1) i =
      bxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S (t + 1) j := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  have hnT : n < T := by omega
  simp only [bxIter, Nat.add_sub_cancel, localMixVRRun, hnT, dite_true, localMixVRStep, hsync,
    ite_true]

theorem bxIter_succ_eq_bxAvg_of_isSync {T M K_avg : ℕ} (hM : 0 < M) (g : E → Z → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {t : ℕ}
    (ht1 : 1 ≤ t) (htT : t ≤ T) (hsync : isSync K_loc t) (i : Fin M) :
    bxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S (t + 1) i =
      bxAvg g K_loc hKavg η_fn β_fn γ_fn x₀ S (t + 1) := by
  unfold bxAvg
  have hcongr : ∀ j : Fin M,
      bxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S (t + 1) j =
        bxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S (t + 1) i :=
    fun j => bxIter_succ_eq_of_isSync g K_loc hKavg η_fn β_fn γ_fn x₀ S ht1 htT hsync j i
  simp only [hcongr, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← Nat.cast_smul_eq_nsmul ℝ M _, smul_smul]
  have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  rw [inv_mul_cancel₀ hMr, one_smul]

theorem bxAvg_succ {T M K_avg : ℕ} (hM : 0 < M) (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {t : ℕ} (ht1 : 1 ≤ t)
    (htT : t ≤ T) :
    bxAvg g K_loc hKavg η_fn β_fn γ_fn x₀ S (t + 1) =
      γ_fn t • xAvg g K_loc hKavg η_fn β_fn γ_fn x₀ S (t + 1) +
        (1 - γ_fn t) • bxAvg g K_loc hKavg η_fn β_fn γ_fn x₀ S t := by
  unfold bxAvg xAvg
  by_cases hsync : isSync K_loc t
  · simp_rw [bxIter_succ_of_isSync g K_loc hKavg η_fn β_fn γ_fn x₀ S ht1 htT hsync]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ M _, smul_add, smul_comm (M : ℝ)⁻¹ (γ_fn t),
      smul_smul, smul_smul]
    have hMr : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
    congr 1
    rw [inv_mul_cancel₀ hMr, one_smul]
    rfl
  · simp_rw [bxIter_succ_of_not_isSync g K_loc hKavg η_fn β_fn γ_fn x₀ S ht1 htT hsync]
    rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum, smul_add,
      smul_comm (M : ℝ)⁻¹ (γ_fn t), smul_comm (M : ℝ)⁻¹ (1 - γ_fn t)]

theorem prevBxIter_succ {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {t : ℕ} (ht1 : 1 ≤ t)
    (htT : t ≤ T) (i : Fin M) :
    prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S (t + 1) i =
      evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S t i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' ht1
  have hnT : n < T := by omega
  by_cases hsync : isSync K_loc (n + 1)
  · simp only [prevBxIter, evalPoint, bxAvg, bxIter, Nat.add_sub_cancel, localMixVRRun, hnT,
      dite_true, localMixVRStep, hsync, ite_true]
  · simp only [prevBxIter, evalPoint, bxIter, Nat.add_sub_cancel, localMixVRRun, hnT,
      dite_true, localMixVRStep, hsync, ite_false]

/-! ### Semantic projection and characterization API for Algorithms 1–3 and accessors -/

omit [Module ℝ E] in
theorem LocalMixVRState.init_x (M : ℕ) (x₀ : E) (i : Fin M) :
    (LocalMixVRState.init M x₀).x i = x₀ := rfl

omit [Module ℝ E] in
theorem LocalMixVRState.init_bx (M : ℕ) (x₀ : E) (i : Fin M) :
    (LocalMixVRState.init M x₀).bx i = x₀ := rfl

omit [Module ℝ E] in
theorem LocalMixVRState.init_prevBx (M : ℕ) (x₀ : E) (i : Fin M) :
    (LocalMixVRState.init M x₀).prevBx i = x₀ := rfl

omit [Module ℝ E] in
theorem LocalMixVRState.init_dPrev (M : ℕ) (x₀ : E) (i : Fin M) :
    (LocalMixVRState.init M x₀).dPrev i = 0 := rfl

theorem mu2SgdStep_snd_snd (g : E → Z → E) (bx bxPrev x dPrev : E) (z : Z) (η β γ : ℝ) :
    (mu2SgdStep g bx bxPrev x dPrev z η β γ).2.2 =
      g bx z + (1 - β) • (dPrev - g bxPrev z) := rfl

theorem mu2SgdStep_snd_fst (g : E → Z → E) (bx bxPrev x dPrev : E) (z : Z) (η β γ : ℝ) :
    (mu2SgdStep g bx bxPrev x dPrev z η β γ).2.1 =
      x - η • (g bx z + (1 - β) • (dPrev - g bxPrev z)) := rfl

theorem mu2SgdStep_fst (g : E → Z → E) (bx bxPrev x dPrev : E) (z : Z) (η β γ : ℝ) :
    (mu2SgdStep g bx bxPrev x dPrev z η β γ).1 =
      γ • (x - η • (g bx z + (1 - β) • (dPrev - g bxPrev z))) + (1 - γ) • bx := rfl

theorem accumulationStep_eq_add {K_avg : ℕ} (g : E → Z → E) (bxSync bxPrev dPrev : E)
    (batch : Fin K_avg → Z) (β : ℝ) :
    accumulationStep g bxSync bxPrev dPrev batch β =
      (K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg, g bxSync (batch k) +
        (1 - β) • (dPrev - (K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg, g bxPrev (batch k)) := rfl

theorem localMixVRRun_zero {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) :
    localMixVRRun g K_loc hKavg η_fn β_fn γ_fn x₀ S 0 = LocalMixVRState.init M x₀ := rfl

theorem localMixVRRun_succ_of_lt {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {n : ℕ} (hn : n < T) :
    localMixVRRun g K_loc hKavg η_fn β_fn γ_fn x₀ S (n + 1) =
      localMixVRStep g K_loc hKavg (η_fn (n + 1)) (β_fn (n + 1)) (γ_fn (n + 1)) (n + 1)
        (S ⟨n, hn⟩) (localMixVRRun g K_loc hKavg η_fn β_fn γ_fn x₀ S n) := by
  simp [localMixVRRun, hn]

theorem localMixVRRun_succ_of_not_lt {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {n : ℕ}
    (hn : ¬ n < T) :
    localMixVRRun g K_loc hKavg η_fn β_fn γ_fn x₀ S (n + 1) =
      localMixVRRun g K_loc hKavg η_fn β_fn γ_fn x₀ S n := by
  simp [localMixVRRun, hn]

theorem localMixVRStep_dPrev_of_isSync {M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η β γ : ℝ) {t : ℕ} (hsync : isSync K_loc t)
    (s : StepSample M K_avg Z) (st : LocalMixVRState M E) (i : Fin M) :
    (localMixVRStep g K_loc hKavg η β γ t s st).dPrev i =
      (M : ℝ)⁻¹ • ∑ j : Fin M,
        accumulationStep g ((M : ℝ)⁻¹ • ∑ r : Fin M, st.bx r) (st.prevBx j) (st.dPrev j)
          (s j) β := by
  simp [localMixVRStep, hsync]

theorem localMixVRStep_x_of_isSync {M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η β γ : ℝ) {t : ℕ} (hsync : isSync K_loc t) (s : StepSample M K_avg Z)
    (st : LocalMixVRState M E) (i : Fin M) :
    (localMixVRStep g K_loc hKavg η β γ t s st).x i =
      (M : ℝ)⁻¹ • ∑ j : Fin M, st.x j -
        η • (localMixVRStep g K_loc hKavg η β γ t s st).dPrev i := by
  simp [localMixVRStep, hsync]

theorem localMixVRStep_bx_of_isSync {M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η β γ : ℝ) {t : ℕ} (hsync : isSync K_loc t) (s : StepSample M K_avg Z)
    (st : LocalMixVRState M E) (i : Fin M) :
    (localMixVRStep g K_loc hKavg η β γ t s st).bx i =
      γ • (localMixVRStep g K_loc hKavg η β γ t s st).x i +
        (1 - γ) • ((M : ℝ)⁻¹ • ∑ j : Fin M, st.bx j) := by
  simp [localMixVRStep, hsync]

theorem localMixVRStep_prevBx_of_isSync {M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η β γ : ℝ) {t : ℕ} (hsync : isSync K_loc t)
    (s : StepSample M K_avg Z) (st : LocalMixVRState M E) (i : Fin M) :
    (localMixVRStep g K_loc hKavg η β γ t s st).prevBx i =
      (M : ℝ)⁻¹ • ∑ j : Fin M, st.bx j := by
  simp [localMixVRStep, hsync]

theorem localMixVRStep_dPrev_of_not_isSync {M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η β γ : ℝ) {t : ℕ} (hsync : ¬ isSync K_loc t)
    (s : StepSample M K_avg Z) (st : LocalMixVRState M E) (i : Fin M) :
    (localMixVRStep g K_loc hKavg η β γ t s st).dPrev i =
      (mu2SgdStep g (st.bx i) (st.prevBx i) (st.x i) (st.dPrev i) (s i ⟨0, hKavg⟩) η β γ).2.2 := by
  simp [localMixVRStep, hsync]

theorem localMixVRStep_x_of_not_isSync {M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η β γ : ℝ) {t : ℕ} (hsync : ¬ isSync K_loc t)
    (s : StepSample M K_avg Z) (st : LocalMixVRState M E) (i : Fin M) :
    (localMixVRStep g K_loc hKavg η β γ t s st).x i =
      (mu2SgdStep g (st.bx i) (st.prevBx i) (st.x i) (st.dPrev i) (s i ⟨0, hKavg⟩) η β γ).2.1 := by
  simp [localMixVRStep, hsync]

theorem localMixVRStep_bx_of_not_isSync {M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η β γ : ℝ) {t : ℕ} (hsync : ¬ isSync K_loc t)
    (s : StepSample M K_avg Z) (st : LocalMixVRState M E) (i : Fin M) :
    (localMixVRStep g K_loc hKavg η β γ t s st).bx i =
      (mu2SgdStep g (st.bx i) (st.prevBx i) (st.x i) (st.dPrev i) (s i ⟨0, hKavg⟩) η β γ).1 := by
  simp [localMixVRStep, hsync]

theorem localMixVRStep_prevBx_of_not_isSync {M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η β γ : ℝ) {t : ℕ} (hsync : ¬ isSync K_loc t)
    (s : StepSample M K_avg Z) (st : LocalMixVRState M E) (i : Fin M) :
    (localMixVRStep g K_loc hKavg η β γ t s st).prevBx i = st.bx i := by
  simp [localMixVRStep, hsync]

theorem xIter_eq_run {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) (t : ℕ) (i : Fin M) :
    xIter g K_loc hKavg η_fn β_fn γ_fn x₀ S t i =
      (localMixVRRun g K_loc hKavg η_fn β_fn γ_fn x₀ S (t - 1)).x i := rfl

theorem bxIter_eq_run {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) (t : ℕ) (i : Fin M) :
    bxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S t i =
      (localMixVRRun g K_loc hKavg η_fn β_fn γ_fn x₀ S (t - 1)).bx i := rfl

theorem prevBxIter_eq_run {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) (t : ℕ) (i : Fin M) :
    prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S t i =
      (localMixVRRun g K_loc hKavg η_fn β_fn γ_fn x₀ S (t - 1)).prevBx i := rfl

theorem dIter_eq_run {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) (t : ℕ) (i : Fin M) :
    dIter g K_loc hKavg η_fn β_fn γ_fn x₀ S t i =
      (localMixVRRun g K_loc hKavg η_fn β_fn γ_fn x₀ S t).dPrev i := rfl

theorem xAvg_eq_avg {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) (t : ℕ) :
    xAvg g K_loc hKavg η_fn β_fn γ_fn x₀ S t =
      (M : ℝ)⁻¹ • ∑ i : Fin M, xIter g K_loc hKavg η_fn β_fn γ_fn x₀ S t i := rfl

theorem bxAvg_eq_avg {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) (t : ℕ) :
    bxAvg g K_loc hKavg η_fn β_fn γ_fn x₀ S t =
      (M : ℝ)⁻¹ • ∑ i : Fin M, bxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S t i := rfl

theorem evalPoint_of_isSync {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {t : ℕ}
    (hsync : isSync K_loc t) (i : Fin M) :
    evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S t i =
      bxAvg g K_loc hKavg η_fn β_fn γ_fn x₀ S t := by
  simp [evalPoint, hsync]

theorem evalPoint_of_not_isSync {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {t : ℕ}
    (hsync : ¬ isSync K_loc t) (i : Fin M) :
    evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S t i =
      bxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S t i := by
  simp [evalPoint, hsync]

theorem epsIter_eq_sub {T M K_avg : ℕ} (g : E → Z → E) (gradF : E → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z)
    (t : ℕ) (i : Fin M) :
    epsIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S t i =
      dIter g K_loc hKavg η_fn β_fn γ_fn x₀ S t i -
        gradF (evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S t i) := rfl

theorem deltaIter_eq_sub {T M K_avg : ℕ} (g : E → Z → E) (f : E → ℝ) (xStar : E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z)
    (t : ℕ) (i : Fin M) :
    deltaIter g f xStar K_loc hKavg η_fn β_fn γ_fn x₀ S t i =
      f (evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S t i) - f xStar := rfl

theorem deltaIter_of_isSync {T M K_avg : ℕ} (g : E → Z → E) (f : E → ℝ) (xStar : E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z)
    {t : ℕ} (hsync : isSync K_loc t) (i : Fin M) :
    deltaIter g f xStar K_loc hKavg η_fn β_fn γ_fn x₀ S t i =
      f (bxAvg g K_loc hKavg η_fn β_fn γ_fn x₀ S t) - f xStar := by
  simp [deltaIter, evalPoint, hsync]

theorem deltaIter_of_not_isSync {T M K_avg : ℕ} (g : E → Z → E) (f : E → ℝ) (xStar : E)
    (K_loc : ℕ) (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E)
    (S : SampleSpace T M K_avg Z) {t : ℕ} (hsync : ¬ isSync K_loc t) (i : Fin M) :
    deltaIter g f xStar K_loc hKavg η_fn β_fn γ_fn x₀ S t i =
      f (bxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S t i) - f xStar := by
  simp [deltaIter, evalPoint, hsync]

theorem deltaGlobal_eq_sub {T M K_avg : ℕ} (g : E → Z → E) (f : E → ℝ) (xStar : E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) (t : ℕ) :
    deltaGlobal g f xStar K_loc hKavg η_fn β_fn γ_fn x₀ S t =
      f (bxAvg g K_loc hKavg η_fn β_fn γ_fn x₀ S t) - f xStar := rfl

theorem vIter_of_isSync {T M K_avg : ℕ} (g : E → Z → E) (gradF : E → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z)
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτT : τ ≤ T) (hsync : isSync K_loc τ) (i : Fin M) :
    vIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i =
      (K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg,
        (g (evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i) (S ⟨τ - 1, by omega⟩ i k) -
          gradF (evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i)) := by
  have h1 : 0 < τ := hτ1
  have h2 : τ - 1 < T := by omega
  simp [vIter, h1, h2, hsync]

theorem vIter_of_not_isSync {T M K_avg : ℕ} (g : E → Z → E) (gradF : E → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z)
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτT : τ ≤ T) (hsync : ¬ isSync K_loc τ) (i : Fin M) :
    vIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i =
      g (evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i) (S ⟨τ - 1, by omega⟩ i ⟨0, hKavg⟩) -
        gradF (evalPoint g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i) := by
  have h1 : 0 < τ := hτ1
  have h2 : τ - 1 < T := by omega
  simp [vIter, h1, h2, hsync]

theorem vIter_of_out {T M K_avg : ℕ} (g : E → Z → E) (gradF : E → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z)
    {τ : ℕ} (hout : ¬ (0 < τ ∧ τ - 1 < T)) (i : Fin M) :
    vIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i = 0 := by
  simp [vIter, hout]

theorem vTildeIter_of_isSync {T M K_avg : ℕ} (g : E → Z → E) (gradF : E → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z)
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτT : τ ≤ T) (hsync : isSync K_loc τ) (i : Fin M) :
    vTildeIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i =
      (K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg,
        (g (prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i) (S ⟨τ - 1, by omega⟩ i k) -
          gradF (prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i)) := by
  have h1 : 0 < τ := hτ1
  have h2 : τ - 1 < T := by omega
  simp [vTildeIter, h1, h2, hsync]

theorem vTildeIter_of_not_isSync {T M K_avg : ℕ} (g : E → Z → E) (gradF : E → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z)
    {τ : ℕ} (hτ1 : 1 ≤ τ) (hτT : τ ≤ T) (hsync : ¬ isSync K_loc τ) (i : Fin M) :
    vTildeIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i =
      g (prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i) (S ⟨τ - 1, by omega⟩ i ⟨0, hKavg⟩) -
        gradF (prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S τ i) := by
  have h1 : 0 < τ := hτ1
  have h2 : τ - 1 < T := by omega
  simp [vTildeIter, h1, h2, hsync]

theorem vTildeIter_of_out {T M K_avg : ℕ} (g : E → Z → E) (gradF : E → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z)
    {τ : ℕ} (hout : ¬ (0 < τ ∧ τ - 1 < T)) (i : Fin M) :
    vTildeIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i = 0 := by
  simp [vTildeIter, hout]

theorem xiIter_eq_sub {T M K_avg : ℕ} (g : E → Z → E) (gradF : E → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z)
    (τ : ℕ) (i : Fin M) :
    xiIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i =
      (τ : ℝ) • vIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i -
        ((τ - 1 : ℕ) : ℝ) • vTildeIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S τ i := rfl

theorem dIter_succ_of_not_isSync {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {n : ℕ} (hn : n < T)
    (hsync : ¬ isSync K_loc (n + 1)) (i : Fin M) :
    dIter g K_loc hKavg η_fn β_fn γ_fn x₀ S (n + 1) i =
      g (bxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S (n + 1) i) (S ⟨n, hn⟩ i ⟨0, hKavg⟩) +
        (1 - β_fn (n + 1)) •
          (dIter g K_loc hKavg η_fn β_fn γ_fn x₀ S n i -
            g (prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S (n + 1) i)
              (S ⟨n, hn⟩ i ⟨0, hKavg⟩)) := by
  simp only [dIter, bxIter, prevBxIter, Nat.add_sub_cancel, localMixVRRun, hn, dite_true,
    localMixVRStep, hsync, ite_false, mu2SgdStep]

theorem dIter_succ_of_isSync {T M K_avg : ℕ} (g : E → Z → E) (K_loc : ℕ) (hKavg : 0 < K_avg)
    (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ : E) (S : SampleSpace T M K_avg Z) {n : ℕ} (hn : n < T)
    (hsync : isSync K_loc (n + 1)) (i : Fin M) :
    dIter g K_loc hKavg η_fn β_fn γ_fn x₀ S (n + 1) i =
      (M : ℝ)⁻¹ • ∑ j : Fin M,
        ((K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg,
            g (bxAvg g K_loc hKavg η_fn β_fn γ_fn x₀ S (n + 1)) (S ⟨n, hn⟩ j k) +
          (1 - β_fn (n + 1)) •
            (dIter g K_loc hKavg η_fn β_fn γ_fn x₀ S n j -
              (K_avg : ℝ)⁻¹ • ∑ k : Fin K_avg,
                g (prevBxIter g K_loc hKavg η_fn β_fn γ_fn x₀ S (n + 1) j)
                  (S ⟨n, hn⟩ j k))) := by
  simp only [dIter, bxAvg, bxIter, prevBxIter, Nat.add_sub_cancel, localMixVRRun, hn, dite_true,
    localMixVRStep, hsync, ite_true, accumulationStep]

end Algorithms

/-! ### Pathwise and expected distance bounds `D̃_t^2` (`main.tex:739,954`) -/

section DistanceBound

variable {E Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pathwise counterpart of `D̃_t^2` (without expectation, matching `main.tex:996`). -/
@[expose] noncomputable def tildeDSqPathwise {T M K_avg : ℕ} (g : E → Z → E) (gradF : E → E)
    (K_loc : ℕ) (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ xStar : E) (η : ℝ)
    (S : SampleSpace T M K_avg Z) (t : ℕ) : ℝ :=
  2 * ‖x₀ - xStar‖ ^ 2 +
    4 * η ^ 2 * (t : ℝ) / (M : ℝ) *
      ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
        (k : ℝ) ^ 2 * ‖epsIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S k i‖ ^ 2

/-- Expected distance bound `D̃_t^2 := 2 D_1^2 + (4 η^2 t / M) ∑_i ∑_{k=1}^t k^2 E‖ε_k^(i)‖^2`
(`main.tex:739,954`). -/
@[expose] noncomputable def tildeDSq {T M K_avg : ℕ} [MeasurableSpace Z] (D : Measure Z)
    (g : E → Z → E) (gradF : E → E) (K_loc : ℕ) (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ)
    (x₀ xStar : E) (η : ℝ) (t : ℕ) : ℝ :=
  2 * ‖x₀ - xStar‖ ^ 2 +
    4 * η ^ 2 * (t : ℝ) / (M : ℝ) *
      ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
        (k : ℝ) ^ 2 *
          ∫ S, ‖epsIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S k i‖ ^ 2
            ∂sampleMeasure T M K_avg D

theorem tildeDSq_mono {T M K_avg : ℕ} [MeasurableSpace Z] (D : Measure Z) (g : E → Z → E)
    (gradF : E → E) (K_loc : ℕ) (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ xStar : E)
    (η : ℝ) {s t : ℕ} (hst : s ≤ t) :
    tildeDSq (T := T) (M := M) (K_avg := K_avg) D g gradF K_loc hKavg η_fn β_fn γ_fn x₀ xStar η s ≤
      tildeDSq (T := T) (M := M) (K_avg := K_avg) D g gradF K_loc hKavg η_fn β_fn γ_fn
        x₀ xStar η t := by
  unfold tildeDSq
  have hstR : (s : ℝ) ≤ (t : ℝ) := Nat.cast_le.2 hst
  have hnonneg : ∀ (i : Fin M) (k : ℕ),
      0 ≤ (k : ℝ) ^ 2 *
        ∫ S, ‖epsIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S k i‖ ^ 2
          ∂sampleMeasure T M K_avg D := fun i k =>
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _ => sq_nonneg _)
  have hsum_le :
      (∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s,
          (k : ℝ) ^ 2 *
            ∫ S, ‖epsIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S k i‖ ^ 2
              ∂sampleMeasure T M K_avg D) ≤
        ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
          (k : ℝ) ^ 2 *
            ∫ S, ‖epsIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S k i‖ ^ 2
              ∂sampleMeasure T M K_avg D :=
    Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hst)
        fun k _ _ => hnonneg i k
  have hsum_nonneg :
      0 ≤ ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 s,
        (k : ℝ) ^ 2 *
          ∫ S, ‖epsIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S k i‖ ^ 2
            ∂sampleMeasure T M K_avg D :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun k _ => hnonneg i k
  gcongr

theorem tildeDSqPathwise_eq_add {T M K_avg : ℕ} (g : E → Z → E) (gradF : E → E) (K_loc : ℕ)
    (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ xStar : E) (η : ℝ)
    (S : SampleSpace T M K_avg Z) (t : ℕ) :
    tildeDSqPathwise g gradF K_loc hKavg η_fn β_fn γ_fn x₀ xStar η S t =
      2 * ‖x₀ - xStar‖ ^ 2 +
        4 * η ^ 2 * (t : ℝ) / (M : ℝ) *
          ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
            (k : ℝ) ^ 2 * ‖epsIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S k i‖ ^ 2 := rfl

theorem tildeDSq_eq_add {T M K_avg : ℕ} [MeasurableSpace Z] (D : Measure Z) (g : E → Z → E)
    (gradF : E → E) (K_loc : ℕ) (hKavg : 0 < K_avg) (η_fn β_fn γ_fn : ℕ → ℝ) (x₀ xStar : E)
    (η : ℝ) (t : ℕ) :
    tildeDSq (T := T) (M := M) (K_avg := K_avg) D g gradF K_loc hKavg η_fn β_fn γ_fn x₀ xStar η t =
      2 * ‖x₀ - xStar‖ ^ 2 +
        4 * η ^ 2 * (t : ℝ) / (M : ℝ) *
          ∑ i : Fin M, ∑ k ∈ Finset.Icc 1 t,
            (k : ℝ) ^ 2 *
              ∫ S, ‖epsIter g gradF K_loc hKavg η_fn β_fn γ_fn x₀ S k i‖ ^ 2
                ∂sampleMeasure T M K_avg D := rfl

end DistanceBound

end Papers.arxiv_2606_01128
