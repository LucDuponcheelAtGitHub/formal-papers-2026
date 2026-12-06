module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mallory E. Gaspard, Naomi Ehrich Leonard,
   "A Framework for Exploring Social Interactions in Multiagent Decision-Making for Two-Queue
   Systems", arXiv:2603.27972, https://arxiv.org/abs/2603.27972. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Probability.Kernel.Defs
public import Papers.arxiv_2603_27972.OpinionDynamics
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.MarkovChain.Filtered.Basic
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Agent-Based Opinion-Driven Two-Queue Markov Chain

This module formalizes the discrete-time Agent-Based Queueing Model (ABQM) Markov chain from
Section 2 of Gaspard and Leonard (`arXiv:2603.27972`) on $\mathcal{S}_0 := \mathbb{R}^N \times
\{W, A, B\}^N$ and its invariant box $\mathcal{S} = [-1, 1]^N \times \{W, A, B\}^N$.

## Main declarations

- `Papers.arxiv_2603_27972.ABQMState`: joint opinion-and-queue state space
  $\mathcal{S}_0 := \mathbb{R}^N \times \{W, A, B\}^N$ containing $\mathcal{S} = [-1, 1]^N
  \times \{W, A, B\}^N$.
- `Papers.arxiv_2603_27972.abqmOpinionBox`: invariant domain $[-1, 1]^N \times \{W, A, B\}^N$.
- `Papers.arxiv_2603_27972.nodGeneralVectorField`, `nodEulerStep`, `nodEulerIter`,
  `abqmNextOpinion`: general (possibly incomplete-information) explicit Euler integrator and
  exact continuous-time complete-information opinion update $\boldsymbol{z}^{k+1}$ via `nodFlow`.
- `Papers.arxiv_2603_27972.abqmAgentWeight`, `abqmTransitionProbOf`, `abqmKernelOf`,
  `abqmEulerKernel`, `abqmTransitionProb`, `abqmKernel`: general single-step Markov transition
  kernel for any measurable opinion-update scheme `stepOp : ABQMState N → Fin N → ℝ`, together
  with its explicit-Euler and exact-ODE specializations (`ProbabilityTheory.IsMarkovKernel`).
- `Papers.arxiv_2603_27972.abqmKernel_apply_snd_eq`: exact discrete transition mass to a target
  queue profile $\boldsymbol{\ell}'$ with updated opinion $\boldsymbol{z}'$.
- `Papers.arxiv_2603_27972.abqmChainLaw`,
  `Papers.arxiv_2603_27972.markovChainLaw_ae_mem_opinionBox`,
  `Papers.arxiv_2603_27972.abqmKernel_countW_nonincreasing`: path-space Markov chain law,
  almost-sure invariance of $[-1, 1]^N$ under `IsBoxInvariantFor`, and waiting-pool monotonicity.

## Source correspondence

- Section 2 (`conference_101719.tex:82-141`): `ABQMState`, `abqmOpinionBox`,
  `nodGeneralVectorField`, `nodEulerIter`, `abqmNextOpinion`, `abqmAgentWeight`,
  `abqmTransitionProbOf`, `abqmKernelOf`, `abqmEulerKernel`, `abqmTransitionProb`,
  `abqmKernel`, `abqmChainLaw`, `markovChainLaw_ae_mem_opinionBox`,
  `abqmKernel_countW_nonincreasing`.

## Formalization Notes

1. **General opinion-update kernel and explicit integration**: Section 2.2
   (`conference_101719.tex:136`) mentions using a time-explicit numerical integration scheme for
   Eq. (1), whereas Lemma 2 and Theorem 1 (`conference_101719.tex:209-291`) integrate the
   continuous-time NOD ODE directly using integrating factors. `abqmKernelOf` formalizes the
   Markov transition kernel on `ABQMState N` for an arbitrary measurable opinion-update map
   `stepOp : ABQMState N → Fin N → ℝ` (instantiated by `abqmEulerKernel` for iterated explicit
   Euler integration with possibly incomplete information $(\hat{z}, b_i)$, and by `abqmKernel`
   for exact continuous ODE integration `abqmNextOpinion` with $\hat{z} = z, b_k = \Delta Q_k$).
2. **Zero-service regime on $\mathcal{S}$**: Section 2 (`conference_101719.tex:86-92,136`) mentions
   Poisson server departures at rates $\mu_A, \mu_B$ while defining physical locations as
   $\ell_i \in \{0, \pm 1\}$ (`{W, A, B}`) and the Markov state space as
   $\mathcal{S} = [-1, 1]^N \times \{0, \pm 1\}^N$ without an exited/served state or an
   intra-interval service-switching coupling rule. Thus any Markov chain on $\mathcal{S}$
   preserving $N$ agents operates in the zero-service regime $\mu_A = \mu_B = 0$ analyzed in
   Sections 3–4 and simulated in Section 5 (`conference_101719.tex:296`).
-/

public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2603_27972

/-! ### State Space, Next-Step Opinion, and Single-Agent Transition Weights -/

section KernelDefs

/-- Unclamped carrier `(Fin N → ℝ) × (Fin N → QueueLoc)` for the ABQM Markov chain, containing the
forward-invariant opinion-and-queue state space $[-1, 1]^N \times \{W, A, B\}^N$. -/
@[nolint defsWithUnderscore]
abbrev ABQMState (N : ℕ) : Type := (Fin N → ℝ) × (Fin N → QueueLoc)

variable {N : ℕ}

/-- The paper's bounded state space $\mathcal{S} = [-1, 1]^N \times \{W, A, B\}^N$ inside
`ABQMState N`. -/
@[expose, nolint defsWithUnderscore]
def abqmOpinionBox (N : ℕ) : Set (ABQMState N) :=
  {s | ∀ i, |s.1 i| ≤ 1}

theorem abqmOpinionBox_def (N : ℕ) :
    abqmOpinionBox N = {s : ABQMState N | ∀ i, |s.1 i| ≤ 1} := rfl

theorem measurableSet_abqmOpinionBox (N : ℕ) : MeasurableSet (abqmOpinionBox N) := by
  have heq : abqmOpinionBox N = ⋂ i : Fin N, {s : ABQMState N | |s.1 i| ≤ 1} := by
    ext s
    simp [abqmOpinionBox_def]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦
    measurableSet_le
      ((continuous_abs.measurable).comp ((measurable_pi_apply i).comp measurable_fst))
      measurable_const

/-- Opinion vector $\boldsymbol{z}^{k+1}$ obtained by integrating the complete-information NOD
ODE (Eq. (1), `conference_101719.tex:100-102`) with constant input $b_k = \Delta Q_k$ over
$[0, \Delta t_D]$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def abqmNextOpinion (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N) :
    Fin N → ℝ :=
  nodFlow p (queueImbalance s.2 : ℝ) s.1 Δt_D

theorem abqmNextOpinion_def (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N) :
    abqmNextOpinion p Δt_D s = nodFlow p (queueImbalance s.2 : ℝ) s.1 Δt_D := rfl

lemma measurable_abqmNextOpinion (p : NODParams N) (Δt_D : ℝ) :
    Measurable (abqmNextOpinion p Δt_D) := by
  intro t ht
  have heq : abqmNextOpinion p Δt_D ⁻¹' t =
      ⋃ ℓ : Fin N → QueueLoc,
        ((fun z : Fin N → ℝ ↦ nodFlow p (queueImbalance ℓ : ℝ) z Δt_D) ⁻¹' t) ×ˢ {ℓ} := by
    ext ⟨z, ℓ⟩
    simp [abqmNextOpinion_def, Set.mem_iUnion]
  rw [heq]
  refine MeasurableSet.iUnion fun ℓ ↦ MeasurableSet.prod ?_ (measurableSet_singleton ℓ)
  exact ((continuous_nodFlow p (queueImbalance ℓ : ℝ)).comp
    (continuous_id.prodMk continuous_const)).measurable ht

/-- General (possibly incomplete-information, heterogeneous-input) NOD vector field at state
`z`, where agent $i$ uses its opinion estimate `zHat i` and environmental observation `envObs i`
(Eq. (1), `conference_101719.tex:100-105`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def nodGeneralVectorField (p : NODParams N) (envObs : Fin N → ℝ)
    (zHat : Fin N → Fin N → ℝ) (z : Fin N → ℝ) (i : Fin N) : ℝ :=
  nodVectorField p (envObs i) z (zHat i) i

theorem nodGeneralVectorField_def (p : NODParams N) (envObs : Fin N → ℝ)
    (zHat : Fin N → Fin N → ℝ) (z : Fin N → ℝ) (i : Fin N) :
    nodGeneralVectorField p envObs zHat z i = nodVectorField p (envObs i) z (zHat i) i := rfl

lemma continuous_nodGeneralVectorField (p : NODParams N) (envObs : Fin N → ℝ)
    {zHat : (Fin N → ℝ) → Fin N → Fin N → ℝ} (hzHat : Continuous zHat) :
    Continuous (fun z ↦ nodGeneralVectorField p envObs (zHat z) z) := by
  have htanh_cont : Continuous Real.tanh :=
    (Real.continuous_sinh.div Real.continuous_cosh fun x ↦ (Real.cosh_pos x).ne').congr
      fun x ↦ (Real.tanh_eq_sinh_div_cosh x).symm
  refine continuous_pi fun i ↦ ?_
  simp only [nodGeneralVectorField, nodVectorField_def, nodInput_def]
  have hz_i : Continuous (fun z : Fin N → ℝ ↦ z i) := continuous_apply i
  have hzHat_i : ∀ j, Continuous (fun z : Fin N → ℝ ↦ zHat z i j) := fun j ↦
    (continuous_apply j).comp ((continuous_apply i).comp hzHat)
  have hsum : Continuous (fun z : Fin N → ℝ ↦
      ∑ j ∈ Finset.univ.erase i, p.adj i j * zHat z i j) := by
    classical
    induction (Finset.univ.erase i) using Finset.induction_on with
    | empty => simp [continuous_const]
    | @insert j s hj ih =>
      simp_rw [Finset.sum_insert hj]
      exact (continuous_const.mul (hzHat_i j)).add ih
  have hatt : Continuous (fun z : Fin N → ℝ ↦ nodAttention p i (z i)) := by
    simp only [nodAttention_def]
    exact continuous_const.add (continuous_const.mul (hz_i.pow 2))
  have hin : Continuous (fun z : Fin N → ℝ ↦
      p.selfWeight i * nodAttention p i (z i) * z i +
        p.socialWeight i * ∑ j ∈ Finset.univ.erase i, p.adj i j * zHat z i j -
          p.envWeight i * envObs i) :=
    (((continuous_const.mul hatt).mul hz_i).add (continuous_const.mul hsum)).sub continuous_const
  exact (continuous_const.mul hz_i).add (htanh_cont.comp hin)

/-- Single time-explicit forward Euler integration step of size `h` for `nodGeneralVectorField`
(`conference_101719.tex:136`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def nodEulerStep (p : NODParams N) (h : ℝ) (envObs : Fin N → ℝ)
    (zHat : Fin N → Fin N → ℝ) (z : Fin N → ℝ) : Fin N → ℝ :=
  fun i ↦ z i + h * nodGeneralVectorField p envObs zHat z i

theorem nodEulerStep_def (p : NODParams N) (h : ℝ) (envObs : Fin N → ℝ)
    (zHat : Fin N → Fin N → ℝ) (z : Fin N → ℝ) :
    nodEulerStep p h envObs zHat z =
      fun i ↦ z i + h * nodGeneralVectorField p envObs zHat z i := rfl

/-- `m`-step time-explicit Euler numerical integration scheme over a decision interval
(`conference_101719.tex:136`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def nodEulerIter (p : NODParams N) (h : ℝ) (envObs : Fin N → ℝ)
    (zHat : (Fin N → ℝ) → Fin N → Fin N → ℝ) (m : ℕ) (z : Fin N → ℝ) : Fin N → ℝ :=
  (fun w ↦ nodEulerStep p h envObs (zHat w) w)^[m] z

theorem nodEulerIter_def (p : NODParams N) (h : ℝ) (envObs : Fin N → ℝ)
    (zHat : (Fin N → ℝ) → Fin N → Fin N → ℝ) (m : ℕ) (z : Fin N → ℝ) :
    nodEulerIter p h envObs zHat m z =
      (fun w ↦ nodEulerStep p h envObs (zHat w) w)^[m] z := rfl

lemma continuous_nodEulerStep (p : NODParams N) (h : ℝ) (envObs : Fin N → ℝ)
    {zHat : (Fin N → ℝ) → Fin N → Fin N → ℝ} (hzHat : Continuous zHat) :
    Continuous (fun z ↦ nodEulerStep p h envObs (zHat z) z) := by
  have hgen := continuous_nodGeneralVectorField p envObs hzHat
  have hv : ∀ i, Continuous (fun z ↦ nodGeneralVectorField p envObs (zHat z) z i) := fun i ↦ by
    change Continuous ((fun x : Fin N → ℝ ↦ x i) ∘
      fun z ↦ nodGeneralVectorField p envObs (zHat z) z)
    exact (continuous_apply i).comp hgen
  exact continuous_pi fun i ↦ (continuous_apply i).add (continuous_const.mul (hv i))

lemma continuous_nodEulerIter (p : NODParams N) (h : ℝ) (envObs : Fin N → ℝ)
    {zHat : (Fin N → ℝ) → Fin N → Fin N → ℝ} (hzHat : Continuous zHat) (m : ℕ) :
    Continuous (nodEulerIter p h envObs zHat m) :=
  (continuous_nodEulerStep p h envObs hzHat).iterate m

lemma measurable_nodEulerIter (p : NODParams N) (h : ℝ)
    (envObs : (Fin N → QueueLoc) → Fin N → ℝ)
    (zHat : (Fin N → QueueLoc) → (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (hzHat : ∀ ℓ, Continuous (zHat ℓ)) (m : ℕ) :
    Measurable (fun s : ABQMState N ↦ nodEulerIter p h (envObs s.2) (zHat s.2) m s.1) := by
  intro t ht
  have heq : (fun s : ABQMState N ↦ nodEulerIter p h (envObs s.2) (zHat s.2) m s.1) ⁻¹' t =
      ⋃ ℓ : Fin N → QueueLoc,
        (nodEulerIter p h (envObs ℓ) (zHat ℓ) m ⁻¹' t) ×ˢ {ℓ} := by
    ext ⟨z, ℓ⟩
    simp [Set.mem_iUnion]
  rw [heq]
  refine MeasurableSet.iUnion fun ℓ ↦ MeasurableSet.prod ?_ (measurableSet_singleton ℓ)
  exact (continuous_nodEulerIter p h (envObs ℓ) (hzHat ℓ) m).measurable ht

/-- Real-valued single-agent movement probability $\min(1, |z'|)$ on $[-1, 1]$ extended cleanly
across $\mathbb{R}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def clampProb (x : ℝ) : ℝ := min 1 |x|

theorem clampProb_def (x : ℝ) : clampProb x = min 1 |x| := rfl

lemma clampProb_nonneg (x : ℝ) : 0 ≤ clampProb x :=
  le_min zero_le_one (abs_nonneg x)

lemma clampProb_le_one (x : ℝ) : clampProb x ≤ 1 :=
  min_le_left 1 |x|

lemma clampProb_eq_abs {x : ℝ} (hx : |x| ≤ 1) : clampProb x = |x| :=
  min_eq_right hx

/-- Real-valued single-agent transition weight from physical location `oldLoc` to `newLoc`
under updated opinion coordinate `z'`. Matches Equations (2)–(3) of `arXiv:2603.27972` whenever
`|z'| ≤ 1`:
- from $W$: joins queue $A$ (resp. $B$) with probability $|z'|$ when $z' > 0$ (resp. $z' < 0$),
  else remains in $W$;
- from $A$: switches to $B$ with probability $|z'|$ when $z' < 0$, else remains in $A$;
- from $B$: switches to $A$ with probability $|z'|$ when $z' > 0$, else remains in $B$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def abqmAgentWeight (oldLoc newLoc : QueueLoc) (z' : ℝ) : ℝ :=
  let pr := clampProb z'
  match oldLoc, newLoc with
  | .W, .W => if z' = 0 then 1 else 1 - pr
  | .W, .A => if 0 < z' then pr else 0
  | .W, .B => if z' < 0 then pr else 0
  | .A, .W => 0
  | .A, .A => if z' < 0 then 1 - pr else 1
  | .A, .B => if z' < 0 then pr else 0
  | .B, .W => 0
  | .B, .A => if 0 < z' then pr else 0
  | .B, .B => if 0 < z' then 1 - pr else 1

theorem abqmAgentWeight_nonneg (oldLoc newLoc : QueueLoc) (z' : ℝ) :
    0 ≤ abqmAgentWeight oldLoc newLoc z' := by
  dsimp only [abqmAgentWeight]
  have h0 : 0 ≤ clampProb z' := clampProb_nonneg z'
  have h1 : clampProb z' ≤ 1 := clampProb_le_one z'
  cases oldLoc <;> cases newLoc <;> split_ifs <;> linarith

theorem abqmAgentWeight_le_one (oldLoc newLoc : QueueLoc) (z' : ℝ) :
    abqmAgentWeight oldLoc newLoc z' ≤ 1 := by
  dsimp only [abqmAgentWeight]
  have h0 : 0 ≤ clampProb z' := clampProb_nonneg z'
  have h1 : clampProb z' ≤ 1 := clampProb_le_one z'
  cases oldLoc <;> cases newLoc <;> split_ifs <;> linarith

@[simp, grind =]
theorem abqmAgentWeight_A_W (z' : ℝ) : abqmAgentWeight .A .W z' = 0 := rfl

@[simp, grind =]
theorem abqmAgentWeight_B_W (z' : ℝ) : abqmAgentWeight .B .W z' = 0 := rfl

@[simp, grind =]
theorem abqmAgentWeight_W_A (z' : ℝ) :
    abqmAgentWeight .W .A z' = if 0 < z' then clampProb z' else 0 := rfl

@[simp, grind =]
theorem abqmAgentWeight_W_B (z' : ℝ) :
    abqmAgentWeight .W .B z' = if z' < 0 then clampProb z' else 0 := rfl

@[simp, grind =]
theorem abqmAgentWeight_W_W (z' : ℝ) :
    abqmAgentWeight .W .W z' = if z' = 0 then 1 else 1 - clampProb z' := rfl

@[simp, grind =]
theorem abqmAgentWeight_A_B (z' : ℝ) :
    abqmAgentWeight .A .B z' = if z' < 0 then clampProb z' else 0 := rfl

@[simp, grind =]
theorem abqmAgentWeight_A_A (z' : ℝ) :
    abqmAgentWeight .A .A z' = if z' < 0 then 1 - clampProb z' else 1 := rfl

@[simp, grind =]
theorem abqmAgentWeight_B_A (z' : ℝ) :
    abqmAgentWeight .B .A z' = if 0 < z' then clampProb z' else 0 := rfl

@[simp, grind =]
theorem abqmAgentWeight_B_B (z' : ℝ) :
    abqmAgentWeight .B .B z' = if 0 < z' then 1 - clampProb z' else 1 := rfl

@[simp]
theorem sum_abqmAgentWeight (oldLoc : QueueLoc) (z' : ℝ) :
    (∑ newLoc : QueueLoc, abqmAgentWeight oldLoc newLoc z') = 1 := by
  have huniv : (Finset.univ : Finset QueueLoc) = {.W, .A, .B} := by decide
  have hWA : (QueueLoc.W : QueueLoc) ∉ ({QueueLoc.A, QueueLoc.B} : Finset QueueLoc) := by decide
  have hAB : (QueueLoc.A : QueueLoc) ∉ ({QueueLoc.B} : Finset QueueLoc) := by decide
  rw [huniv, Finset.sum_insert hWA, Finset.sum_insert hAB, Finset.sum_singleton]
  rcases lt_trichotomy z' 0 with hlt | heq | hgt
  · cases oldLoc <;> simp [hlt, hlt.ne, not_lt.mpr hlt.le]
  · cases oldLoc <;> simp [heq]
  · cases oldLoc <;> simp [hgt, hgt.ne', not_lt.mpr hgt.le]

private lemma measurable_abqmAgentWeight (oldLoc newLoc : QueueLoc) :
    Measurable (abqmAgentWeight oldLoc newLoc) := by
  have hpr : Measurable clampProb := measurable_const.min continuous_abs.measurable
  cases oldLoc <;> cases newLoc
  · exact Measurable.ite (measurableSet_singleton 0) measurable_const (measurable_const.sub hpr)
  · exact Measurable.ite measurableSet_Ioi hpr measurable_const
  · exact Measurable.ite measurableSet_Iio hpr measurable_const
  · exact measurable_const
  · exact Measurable.ite measurableSet_Iio (measurable_const.sub hpr) measurable_const
  · exact Measurable.ite measurableSet_Iio hpr measurable_const
  · exact measurable_const
  · exact Measurable.ite measurableSet_Ioi hpr measurable_const
  · exact Measurable.ite measurableSet_Ioi (measurable_const.sub hpr) measurable_const

/-- Joint discrete queue transition probability
$\prod_{i=1}^N w_i(\ell_i \to \ell'_i; \text{stepOp}(s)_i)$
for conditionally independent uniform draws $U_i^k \sim \mathrm{Unif}(0, 1)$ under an arbitrary
opinion-update map `stepOp : ABQMState N → Fin N → ℝ`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def abqmTransitionProbOf (stepOp : ABQMState N → Fin N → ℝ) (s : ABQMState N)
    (ℓ' : Fin N → QueueLoc) : ℝ :=
  ∏ i : Fin N, abqmAgentWeight (s.2 i) (ℓ' i) (stepOp s i)

theorem abqmTransitionProbOf_def (stepOp : ABQMState N → Fin N → ℝ) (s : ABQMState N)
    (ℓ' : Fin N → QueueLoc) :
    abqmTransitionProbOf stepOp s ℓ' =
      ∏ i : Fin N, abqmAgentWeight (s.2 i) (ℓ' i) (stepOp s i) := rfl

theorem abqmTransitionProbOf_nonneg (stepOp : ABQMState N → Fin N → ℝ) (s : ABQMState N)
    (ℓ' : Fin N → QueueLoc) :
    0 ≤ abqmTransitionProbOf stepOp s ℓ' :=
  Finset.prod_nonneg fun _ _ ↦ abqmAgentWeight_nonneg _ _ _

theorem abqmTransitionProbOf_le_one (stepOp : ABQMState N → Fin N → ℝ) (s : ABQMState N)
    (ℓ' : Fin N → QueueLoc) :
    abqmTransitionProbOf stepOp s ℓ' ≤ 1 := by
  rw [abqmTransitionProbOf_def]
  exact Finset.prod_le_one₀ (fun _ _ ↦ abqmAgentWeight_nonneg _ _ _)
    fun _ _ ↦ abqmAgentWeight_le_one _ _ _

@[simp]
theorem sum_abqmTransitionProbOf (stepOp : ABQMState N → Fin N → ℝ) (s : ABQMState N) :
    (∑ ℓ' : Fin N → QueueLoc, abqmTransitionProbOf stepOp s ℓ') = 1 := by
  simp_rw [abqmTransitionProbOf_def]
  rw [← Fintype.prod_sum fun i q ↦ abqmAgentWeight (s.2 i) q (stepOp s i)]
  simp

private lemma measurable_abqmTransitionProbOf (stepOp : ABQMState N → Fin N → ℝ)
    (hmeas : Measurable stepOp) (ℓ' : Fin N → QueueLoc) :
    Measurable (fun s : ABQMState N ↦ abqmTransitionProbOf stepOp s ℓ') := by
  simp_rw [abqmTransitionProbOf_def]
  have hfactor : ∀ i : Fin N,
      Measurable (fun s : ABQMState N ↦
        abqmAgentWeight (s.2 i) (ℓ' i) (stepOp s i)) := by
    intro i
    have hpi : Measurable fun s : ABQMState N ↦ stepOp s i :=
      (measurable_pi_apply i).comp hmeas
    have hW : Measurable fun s : ABQMState N ↦ abqmAgentWeight .W (ℓ' i) (stepOp s i) :=
      (measurable_abqmAgentWeight .W (ℓ' i)).comp hpi
    have hA : Measurable fun s : ABQMState N ↦ abqmAgentWeight .A (ℓ' i) (stepOp s i) :=
      (measurable_abqmAgentWeight .A (ℓ' i)).comp hpi
    have hB : Measurable fun s : ABQMState N ↦ abqmAgentWeight .B (ℓ' i) (stepOp s i) :=
      (measurable_abqmAgentWeight .B (ℓ' i)).comp hpi
    intro t ht
    have hpre : (fun s : ABQMState N ↦ abqmAgentWeight (s.2 i) (ℓ' i) (stepOp s i)) ⁻¹' t =
        (({s : ABQMState N | s.2 i = .W} ∩
            (fun s ↦ abqmAgentWeight .W (ℓ' i) (stepOp s i)) ⁻¹' t) ∪
          ({s : ABQMState N | s.2 i = .A} ∩
            (fun s ↦ abqmAgentWeight .A (ℓ' i) (stepOp s i)) ⁻¹' t)) ∪
          ({s : ABQMState N | s.2 i = .B} ∩
            (fun s ↦ abqmAgentWeight .B (ℓ' i) (stepOp s i)) ⁻¹' t) := by
      ext s
      cases hs : s.2 i <;> simp [hs]
    rw [hpre]
    have hm_coord : Measurable (fun s : ABQMState N ↦ s.2 i) :=
      (measurable_pi_apply i).comp measurable_snd
    refine (((hm_coord (measurableSet_singleton .W)).inter (hW ht)).union
      ((hm_coord (measurableSet_singleton .A)).inter (hA ht))).union
      ((hm_coord (measurableSet_singleton .B)).inter (hB ht))
  have hprod : ∀ t : Finset (Fin N),
      Measurable (fun s : ABQMState N ↦
        ∏ i ∈ t, abqmAgentWeight (s.2 i) (ℓ' i) (stepOp s i)) := by
    intro t
    classical
    induction t using Finset.induction_on with
    | empty => simp [measurable_const]
    | @insert i t hi ih =>
      simp_rw [Finset.prod_insert hi]
      exact (hfactor i).mul ih
  exact hprod Finset.univ

/-- Joint discrete queue transition probability $\prod_{i=1}^N w_i(\ell_i \to \ell'_i; z'_i)$
for the exact continuous-time complete-information opinion update `abqmNextOpinion`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def abqmTransitionProb (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N)
    (ℓ' : Fin N → QueueLoc) : ℝ :=
  abqmTransitionProbOf (abqmNextOpinion p Δt_D) s ℓ'

theorem abqmTransitionProb_def (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N)
    (ℓ' : Fin N → QueueLoc) :
    abqmTransitionProb p Δt_D s ℓ' =
      ∏ i : Fin N, abqmAgentWeight (s.2 i) (ℓ' i) (abqmNextOpinion p Δt_D s i) := rfl

theorem abqmTransitionProb_nonneg (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N)
    (ℓ' : Fin N → QueueLoc) :
    0 ≤ abqmTransitionProb p Δt_D s ℓ' :=
  abqmTransitionProbOf_nonneg (abqmNextOpinion p Δt_D) s ℓ'

theorem abqmTransitionProb_le_one (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N)
    (ℓ' : Fin N → QueueLoc) :
    abqmTransitionProb p Δt_D s ℓ' ≤ 1 :=
  abqmTransitionProbOf_le_one (abqmNextOpinion p Δt_D) s ℓ'

@[simp]
theorem sum_abqmTransitionProb (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N) :
    (∑ ℓ' : Fin N → QueueLoc, abqmTransitionProb p Δt_D s ℓ') = 1 :=
  sum_abqmTransitionProbOf (abqmNextOpinion p Δt_D) s

end KernelDefs

/-! ### ABQM Markov Transition Kernel and Path-Space Measure -/

section MarkovKernel

variable {N : ℕ}

/-- Underlying measure map for `abqmKernelOf`. -/
@[nolint defsWithUnderscore]
noncomputable def abqmKernelFunOf (stepOp : ABQMState N → Fin N → ℝ) (s : ABQMState N) :
    Measure (ABQMState N) :=
  ∑ ℓ' : Fin N → QueueLoc,
    ENNReal.ofReal (abqmTransitionProbOf stepOp s ℓ') • Measure.dirac (stepOp s, ℓ')

lemma measurable_abqmKernelFunOf (stepOp : ABQMState N → Fin N → ℝ) (hmeas : Measurable stepOp) :
    Measurable (abqmKernelFunOf stepOp) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  have heval : (fun s : ABQMState N ↦ abqmKernelFunOf stepOp s A) =
      fun s : ABQMState N ↦ ∑ ℓ' : Fin N → QueueLoc,
        ENNReal.ofReal (abqmTransitionProbOf stepOp s ℓ') *
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (stepOp s, ℓ') := by
    ext s
    simp [abqmKernelFunOf, hA, smul_eq_mul]
    rfl
  rw [heval]
  refine Finset.measurable_sum Finset.univ fun ℓ' _ ↦ Measurable.mul ?_ ?_
  · exact ENNReal.measurable_ofReal.comp (measurable_abqmTransitionProbOf stepOp hmeas ℓ')
  · exact (measurable_const.indicator hA).comp (hmeas.prodMk measurable_const)

/-- General one-step homogeneous ABQM Markov transition kernel for any measurable opinion-update
scheme `stepOp : ABQMState N → Fin N → ℝ` (covering both Section 2.2's explicit numerical
integration under incomplete information and the exact continuous-time ODE flow `nodFlow`). -/
@[nolint defsWithUnderscore]
noncomputable def abqmKernelOf (stepOp : ABQMState N → Fin N → ℝ) (hmeas : Measurable stepOp) :
    Kernel (ABQMState N) (ABQMState N) :=
  ⟨abqmKernelFunOf stepOp, measurable_abqmKernelFunOf stepOp hmeas⟩

theorem abqmKernelOf_apply (stepOp : ABQMState N → Fin N → ℝ) (hmeas : Measurable stepOp)
    (s : ABQMState N) {A : Set (ABQMState N)} (hA : MeasurableSet A) :
    abqmKernelOf stepOp hmeas s A = ∑ ℓ' : Fin N → QueueLoc,
      let _ : DecidablePred (· ∈ A) := Classical.decPred _
      if (stepOp s, ℓ') ∈ A then
        ENNReal.ofReal (abqmTransitionProbOf stepOp s ℓ') else 0 := by
  classical
  change abqmKernelFunOf stepOp s A = _
  simp [abqmKernelFunOf, hA, smul_eq_mul, Set.indicator_apply]

instance instIsMarkovKernelAbqmKernelOf (stepOp : ABQMState N → Fin N → ℝ)
    (hmeas : Measurable stepOp) : IsMarkovKernel (abqmKernelOf stepOp hmeas) where
  isProbabilityMeasure s := by
    refine ⟨?_⟩
    rw [abqmKernelOf_apply stepOp hmeas s MeasurableSet.univ]
    simp only [Set.mem_univ, ↓reduceIte]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun ℓ' _ ↦ abqmTransitionProbOf_nonneg stepOp s ℓ'),
      sum_abqmTransitionProbOf, ENNReal.ofReal_one]

/-- Time-explicit Euler ABQM Markov kernel from Section 2.2 (`conference_101719.tex:136`) with
general per-agent environmental observation `envObs`, continuous opinion estimate `zHat`, step size
`h`, and `m` substeps. -/
@[nolint defsWithUnderscore]
noncomputable def abqmEulerKernel (p : NODParams N) (h : ℝ) (m : ℕ)
    (envObs : (Fin N → QueueLoc) → Fin N → ℝ)
    (zHat : (Fin N → QueueLoc) → (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (hzHat : ∀ ℓ, Continuous (zHat ℓ)) : Kernel (ABQMState N) (ABQMState N) :=
  abqmKernelOf (fun s ↦ nodEulerIter p h (envObs s.2) (zHat s.2) m s.1)
    (measurable_nodEulerIter p h envObs zHat hzHat m)

theorem abqmEulerKernel_apply (p : NODParams N) (h : ℝ) (m : ℕ)
    (envObs : (Fin N → QueueLoc) → Fin N → ℝ)
    (zHat : (Fin N → QueueLoc) → (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (hzHat : ∀ ℓ, Continuous (zHat ℓ)) (s : ABQMState N)
    {A : Set (ABQMState N)} (hA : MeasurableSet A) :
    abqmEulerKernel p h m envObs zHat hzHat s A =
      ∑ ℓ' : Fin N → QueueLoc,
        let _ : DecidablePred (· ∈ A) := Classical.decPred _
        if (nodEulerIter p h (envObs s.2) (zHat s.2) m s.1, ℓ') ∈ A then
          ENNReal.ofReal (abqmTransitionProbOf
            (fun s' ↦ nodEulerIter p h (envObs s'.2) (zHat s'.2) m s'.1) s ℓ')
        else 0 :=
  abqmKernelOf_apply _ _ s hA

instance instIsMarkovKernelAbqmEulerKernel (p : NODParams N) (h : ℝ) (m : ℕ)
    (envObs : (Fin N → QueueLoc) → Fin N → ℝ)
    (zHat : (Fin N → QueueLoc) → (Fin N → ℝ) → Fin N → Fin N → ℝ)
    (hzHat : ∀ ℓ, Continuous (zHat ℓ)) :
    IsMarkovKernel (abqmEulerKernel p h m envObs zHat hzHat) :=
  instIsMarkovKernelAbqmKernelOf _ _

theorem abqmKernelOf_apply_snd_mem (stepOp : ABQMState N → Fin N → ℝ) (hmeas : Measurable stepOp)
    (s : ABQMState N) (L : Set (Fin N → QueueLoc)) :
    abqmKernelOf stepOp hmeas s {s' | s'.2 ∈ L} =
      ∑ ℓ' : Fin N → QueueLoc,
        let _ : DecidablePred (· ∈ L) := Classical.decPred _
        if ℓ' ∈ L then ENNReal.ofReal (abqmTransitionProbOf stepOp s ℓ') else 0 := by
  classical
  have hL : MeasurableSet (L : Set (Fin N → QueueLoc)) := MeasurableSet.of_discrete
  have hmeas_set : MeasurableSet {s' : ABQMState N | s'.2 ∈ L} := measurable_snd hL
  rw [abqmKernelOf_apply stepOp hmeas s hmeas_set]
  refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
  change (if (stepOp s, ℓ').2 ∈ L then
      ENNReal.ofReal (abqmTransitionProbOf stepOp s ℓ') else 0) =
    if ℓ' ∈ L then ENNReal.ofReal (abqmTransitionProbOf stepOp s ℓ') else 0
  rfl

theorem abqmKernelOf_countW_nonincreasing (stepOp : ABQMState N → Fin N → ℝ)
    (hmeas : Measurable stepOp) (s : ABQMState N) :
    abqmKernelOf stepOp hmeas s {s' | countW s'.2 ≤ countW s.2} = 1 := by
  have hm_gt : MeasurableSet {s' : ABQMState N | countW s.2 < countW s'.2} :=
    measurable_snd (MeasurableSet.of_discrete (s := {ℓ : Fin N → QueueLoc | countW s.2 < countW ℓ}))
  have hprob : abqmKernelOf stepOp hmeas s Set.univ = 1 := measure_univ
  have hzero : abqmKernelOf stepOp hmeas s {s' | countW s.2 < countW s'.2} = 0 := by
    rw [abqmKernelOf_apply stepOp hmeas s hm_gt]
    refine Finset.sum_eq_zero fun ℓ' _ ↦ ?_
    split_ifs with hgt
    · have hnot_sub : ¬ (Finset.univ.filter fun i ↦ ℓ' i = .W) ⊆
          Finset.univ.filter fun i ↦ s.2 i = .W := fun hsub ↦ by
        have hle := Finset.card_le_card hsub
        simp only [countW_def, Set.mem_ofPred_eq] at hgt hle
        exact (not_le.mpr hgt) hle
      rw [Finset.not_subset] at hnot_sub
      obtain ⟨i₀, hi₀_ℓ', hi₀_s⟩ := hnot_sub
      have hℓ'i₀ : ℓ' i₀ = .W := (Finset.mem_filter.mp hi₀_ℓ').2
      have hsi₀ : s.2 i₀ ≠ .W := fun hW ↦ hi₀_s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hW⟩)
      have hzero_wt : abqmAgentWeight (s.2 i₀) (ℓ' i₀) (stepOp s i₀) = 0 := by
        cases hcase : s.2 i₀
        · exact absurd hcase hsi₀
        · simp [hℓ'i₀]
        · simp [hℓ'i₀]
      have hprob0 : abqmTransitionProbOf stepOp s ℓ' = 0 := by
        rw [abqmTransitionProbOf_def]
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) hzero_wt
      rw [hprob0, ENNReal.ofReal_zero]
    · rfl
  have hcompl : {s' : ABQMState N | countW s'.2 ≤ countW s.2} =
      ({s' : ABQMState N | countW s.2 < countW s'.2}ᶜ) := by
    ext s'; simp [not_lt]
  rw [hcompl, measure_compl hm_gt (measure_ne_top _ _), hzero, hprob, tsub_zero]

theorem integral_abqmKernelOf_snd (stepOp : ABQMState N → Fin N → ℝ)
    (hmeas : Measurable stepOp) (s : ABQMState N) (f : (Fin N → QueueLoc) → ℝ) :
    ∫ s', f s'.2 ∂(abqmKernelOf stepOp hmeas s) =
      ∑ ℓ' : Fin N → QueueLoc, abqmTransitionProbOf stepOp s ℓ' * f ℓ' := by
  have heval : abqmKernelOf stepOp hmeas s = abqmKernelFunOf stepOp s := rfl
  have hf_meas : StronglyMeasurable (fun s' : ABQMState N ↦ f s'.2) :=
    ((measurable_of_countable f).comp measurable_snd).stronglyMeasurable
  rw [heval, abqmKernelFunOf, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
    rw [integral_smul_measure, ENNReal.toReal_ofReal (abqmTransitionProbOf_nonneg stepOp s ℓ'),
      integral_dirac' _ _ hf_meas, smul_eq_mul]
  · intro ℓ' _
    refine Integrable.smul_measure ?_ (by simp)
    exact integrable_dirac (by exact eNorm_lt_top)

theorem integral_abqmKernelOf_countW_sub (stepOp : ABQMState N → Fin N → ℝ)
    (hmeas : Measurable stepOp) (s : ABQMState N) :
    ∫ s', ((countW s'.2 : ℝ) - (countW s.2 : ℝ)) ∂(abqmKernelOf stepOp hmeas s) =
      -∑ i ∈ Finset.univ.filter (fun j ↦ s.2 j = .W), clampProb (stepOp s i) := by
  have hsub : ∫ s', ((countW s'.2 : ℝ) - (countW s.2 : ℝ)) ∂(abqmKernelOf stepOp hmeas s) =
      (∫ s', (countW s'.2 : ℝ) ∂(abqmKernelOf stepOp hmeas s)) - (countW s.2 : ℝ) := by
    have h1 : Integrable (fun s' : ABQMState N ↦ (countW s'.2 : ℝ))
        (abqmKernelOf stepOp hmeas s) := by
      refine Integrable.of_bound
        ((measurable_of_countable (fun ℓ : Fin N → QueueLoc ↦ (countW ℓ : ℝ))).comp
          measurable_snd).aestronglyMeasurable (N : ℝ) (ae_of_all _ fun s' ↦ ?_)
      rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast countW_le s'.2
    rw [integral_sub h1 (integrable_const _), integral_const, smul_eq_mul,
      show (abqmKernelOf stepOp hmeas s).real Set.univ = 1 by
        simp [Measure.real, measure_univ], one_mul]
  rw [hsub, integral_abqmKernelOf_snd stepOp hmeas s (fun ℓ' ↦ (countW ℓ' : ℝ))]
  have hcount : ∀ ℓ' : Fin N → QueueLoc,
      (countW ℓ' : ℝ) = ∑ i : Fin N, if ℓ' i = .W then (1 : ℝ) else 0 := fun ℓ' ↦ by
    rw [countW_def, Finset.sum_boole]
  have hrew : (∑ ℓ' : Fin N → QueueLoc, abqmTransitionProbOf stepOp s ℓ' * (countW ℓ' : ℝ)) =
      ∑ i : Fin N, ∑ ℓ' : Fin N → QueueLoc,
        abqmTransitionProbOf stepOp s ℓ' * (if ℓ' i = .W then (1 : ℝ) else 0) := by
    calc
      (∑ ℓ' : Fin N → QueueLoc, abqmTransitionProbOf stepOp s ℓ' * (countW ℓ' : ℝ))
        = ∑ ℓ' : Fin N → QueueLoc,
            abqmTransitionProbOf stepOp s ℓ' * ∑ i : Fin N, if ℓ' i = .W then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun ℓ' _ ↦ by rw [hcount ℓ']
      _ = ∑ ℓ' : Fin N → QueueLoc, ∑ i : Fin N,
            abqmTransitionProbOf stepOp s ℓ' * if ℓ' i = .W then (1 : ℝ) else 0 :=
          Finset.sum_congr rfl fun ℓ' _ ↦ Finset.mul_sum _ _ _
      _ = ∑ i : Fin N, ∑ ℓ' : Fin N → QueueLoc,
            abqmTransitionProbOf stepOp s ℓ' * if ℓ' i = .W then (1 : ℝ) else 0 := Finset.sum_comm
  rw [hrew]
  have hagent : ∀ i : Fin N,
      (∑ ℓ' : Fin N → QueueLoc,
        abqmTransitionProbOf stepOp s ℓ' * if ℓ' i = .W then (1 : ℝ) else 0) =
        abqmAgentWeight (s.2 i) .W (stepOp s i) := by
    intro i
    let f : Fin N → QueueLoc → ℝ := fun j q ↦ abqmAgentWeight (s.2 j) q (stepOp s j)
    let w : Fin N → QueueLoc → ℝ :=
      fun j q ↦ if j = i then (if q = .W then f j q else 0) else f j q
    have hprod_eq : ∀ ℓ' : Fin N → QueueLoc,
        abqmTransitionProbOf stepOp s ℓ' * (if ℓ' i = .W then (1 : ℝ) else 0) =
          ∏ j : Fin N, w j (ℓ' j) := by
      intro ℓ'
      rw [abqmTransitionProbOf_def]
      change (∏ j : Fin N, f j (ℓ' j)) * (if ℓ' i = .W then (1 : ℝ) else 0) =
        ∏ j : Fin N, w j (ℓ' j)
      rw [← Finset.prod_erase_mul Finset.univ (fun j ↦ f j (ℓ' j)) (Finset.mem_univ i),
        ← Finset.prod_erase_mul Finset.univ (fun j ↦ w j (ℓ' j)) (Finset.mem_univ i)]
      have herase : ∏ j ∈ Finset.univ.erase i, w j (ℓ' j) =
          ∏ j ∈ Finset.univ.erase i, f j (ℓ' j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          have hji : j ≠ i := (Finset.mem_erase.mp hj).1
          simp [w, hji]
      rw [herase]
      by_cases hi : ℓ' i = .W <;> simp [w, hi]
    have hsum_eq : (∑ ℓ' : Fin N → QueueLoc,
        abqmTransitionProbOf stepOp s ℓ' * if ℓ' i = .W then (1 : ℝ) else 0) =
        ∑ ℓ' : Fin N → QueueLoc, ∏ j : Fin N, w j (ℓ' j) :=
      Finset.sum_congr rfl fun ℓ' _ ↦ hprod_eq ℓ'
    rw [hsum_eq, ← Fintype.prod_sum w]
    rw [← Finset.prod_erase_mul Finset.univ (fun j ↦ ∑ q : QueueLoc, w j q) (Finset.mem_univ i)]
    have hother : ∏ j ∈ Finset.univ.erase i, (∑ q : QueueLoc, w j q) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      simp [w, hji, f]
    rw [hother, one_mul]
    have huniv : (Finset.univ : Finset QueueLoc) = {.W, .A, .B} := by decide
    have hWA : (QueueLoc.W : QueueLoc) ∉ ({QueueLoc.A, QueueLoc.B} : Finset QueueLoc) := by decide
    have hAB : (QueueLoc.A : QueueLoc) ∉ ({QueueLoc.B} : Finset QueueLoc) := by decide
    simp only [w, ↓reduceIte]
    rw [huniv, Finset.sum_insert hWA, Finset.sum_insert hAB, Finset.sum_singleton]
    simp [f]
  simp_rw [hagent]
  have hsplit : ∑ i : Fin N, abqmAgentWeight (s.2 i) .W (stepOp s i) =
      ∑ i ∈ Finset.univ.filter (fun j ↦ s.2 j = .W), (1 - clampProb (stepOp s i)) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ s.2 j = .W)]
    have hzero : ∑ i ∈ Finset.univ.filter (fun j ↦ ¬ s.2 j = .W),
        abqmAgentWeight (s.2 i) .W (stepOp s i) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hnot : s.2 i ≠ .W := (Finset.mem_filter.mp hi).2
      cases hs : s.2 i <;> simp_all
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hW : s.2 i = .W := (Finset.mem_filter.mp hi).2
    rw [hW, abqmAgentWeight_W_W]
    split_ifs with hz
    · simp [hz, clampProb_def]
    · rfl
  rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcard : ((Finset.univ.filter (fun j ↦ s.2 j = .W)).card : ℝ) = (countW s.2 : ℝ) := by
    rw [countW_def]
  rw [hcard]
  ring

/-- Underlying measure map for `abqmKernel`. -/
@[nolint defsWithUnderscore]
noncomputable def abqmKernelFun (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N) :
    Measure (ABQMState N) :=
  abqmKernelFunOf (abqmNextOpinion p Δt_D) s

/-- One-step homogeneous Markov transition kernel of the complete-information continuous-flow ABQM
Markov chain, updating $\boldsymbol{z}_{k+1} = \text{nodFlow}(\boldsymbol{z}_k, \Delta Q_k,
\Delta t_D)$ deterministically and drawing $\boldsymbol{\ell}_{k+1}$ from the product of
single-agent decision probabilities. -/
@[nolint defsWithUnderscore]
noncomputable def abqmKernel (p : NODParams N) (Δt_D : ℝ) : Kernel (ABQMState N) (ABQMState N) :=
  abqmKernelOf (abqmNextOpinion p Δt_D) (measurable_abqmNextOpinion p Δt_D)

theorem abqmKernel_apply (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N) {A : Set (ABQMState N)}
    (hA : MeasurableSet A) :
    abqmKernel p Δt_D s A = ∑ ℓ' : Fin N → QueueLoc,
      let _ : DecidablePred (· ∈ A) := Classical.decPred _
      if (abqmNextOpinion p Δt_D s, ℓ') ∈ A then
        ENNReal.ofReal (abqmTransitionProb p Δt_D s ℓ') else 0 :=
  abqmKernelOf_apply (abqmNextOpinion p Δt_D) (measurable_abqmNextOpinion p Δt_D) s hA

instance instIsMarkovKernelAbqmKernel (p : NODParams N) (Δt_D : ℝ) :
    IsMarkovKernel (abqmKernel p Δt_D) :=
  instIsMarkovKernelAbqmKernelOf _ _

/-- Transition probability to update queue configuration to a target set $L \subseteq \{W, A, B\}^N$
of queue configurations in one step from `s`. -/
theorem abqmKernel_apply_snd_mem (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N)
    (L : Set (Fin N → QueueLoc)) :
    abqmKernel p Δt_D s {s' | s'.2 ∈ L} =
      ∑ ℓ' : Fin N → QueueLoc,
        let _ : DecidablePred (· ∈ L) := Classical.decPred _
        if ℓ' ∈ L then ENNReal.ofReal (abqmTransitionProb p Δt_D s ℓ') else 0 :=
  abqmKernelOf_apply_snd_mem (abqmNextOpinion p Δt_D) (measurable_abqmNextOpinion p Δt_D) s L

/-- Exact one-step probability mass of jumping to queue profile $\boldsymbol{\ell}'$. -/
theorem abqmKernel_apply_snd_eq (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N)
    (ℓ' : Fin N → QueueLoc) :
    abqmKernel p Δt_D s {s' | s'.2 = ℓ'} = ENNReal.ofReal (abqmTransitionProb p Δt_D s ℓ') := by
  have heq : {s' : ABQMState N | s'.2 = ℓ'} = {s' : ABQMState N | s'.2 ∈ ({ℓ'} : Set _)} := by
    ext s'; simp
  rw [heq, abqmKernel_apply_snd_mem p Δt_D s {ℓ'}]
  simp

/-- Real-valued one-step transition probability to a measurable finite set $L$ of queue profiles. -/
theorem abqmKernel_real_apply_snd_mem (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N)
    (L : Finset (Fin N → QueueLoc)) :
    (abqmKernel p Δt_D s).real {s' | s'.2 ∈ L} =
      ∑ ℓ' ∈ L, abqmTransitionProb p Δt_D s ℓ' := by
  have heq : {s' : ABQMState N | s'.2 ∈ L} =
      {s' : ABQMState N | s'.2 ∈ (L : Set (Fin N → QueueLoc))} := rfl
  rw [Measure.real, heq, abqmKernel_apply_snd_mem p Δt_D s (L : Set (Fin N → QueueLoc)),
    ENNReal.toReal_sum (fun _ _ ↦ by split_ifs <;> simp)]
  have hsum : (∑ ℓ' : Fin N → QueueLoc,
      (let _ : DecidablePred (· ∈ (L : Set (Fin N → QueueLoc))) := Classical.decPred _
       if ℓ' ∈ (L : Set (Fin N → QueueLoc)) then
        ENNReal.ofReal (abqmTransitionProb p Δt_D s ℓ') else 0).toReal) =
      ∑ ℓ' : Fin N → QueueLoc, if ℓ' ∈ L then abqmTransitionProb p Δt_D s ℓ' else 0 := by
    refine Finset.sum_congr rfl fun ℓ' _ ↦ ?_
    by_cases h : ℓ' ∈ L <;>
      simp [h, ENNReal.toReal_ofReal (abqmTransitionProb_nonneg p Δt_D s ℓ')]
  rw [hsum, ← Finset.sum_filter (p := fun ℓ' ↦ ℓ' ∈ L)]
  congr 1
  ext ℓ'
  simp

/-- Path-space probability measure of the ABQM Markov chain started at state $s_0 \in
\mathrm{ABQMState}\,N$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def abqmChainLaw (p : NODParams N) (Δt_D : ℝ) (s₀ : ABQMState N) :
    Measure (ℕ → ABQMState N) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac s₀) (abqmKernel p Δt_D)

theorem abqmChainLaw_def (p : NODParams N) (Δt_D : ℝ) (s₀ : ABQMState N) :
    abqmChainLaw p Δt_D s₀ =
      TauCeti.Probability.markovChainLaw (Measure.dirac s₀) (abqmKernel p Δt_D) := rfl

instance instIsProbabilityMeasureAbqmChainLaw (p : NODParams N) (Δt_D : ℝ) (s₀ : ABQMState N) :
    IsProbabilityMeasure (abqmChainLaw p Δt_D s₀) := by
  rw [abqmChainLaw_def]
  infer_instance

/-- One-step forward invariance of `abqmOpinionBox N`: if $s \in [-1, 1]^N \times \{W, A, B\}^N$,
`IsBoxInvariantFor p (queueImbalance s.2 : ℝ)`, and $\Delta t_D \ge 0$, then the ABQM kernel jumps
into `abqmOpinionBox N` with probability $1$. -/
theorem abqmKernel_opinionBox_eq_one (p : NODParams N) (Δt_D : ℝ) {s : ABQMState N}
    (hinv : IsBoxInvariantFor p (queueImbalance s.2 : ℝ)) (hΔt : 0 ≤ Δt_D)
    (hs : s ∈ abqmOpinionBox N) :
    abqmKernel p Δt_D s (abqmOpinionBox N) = 1 := by
  rw [abqmKernel_apply p Δt_D s (measurableSet_abqmOpinionBox N)]
  have hbox : ∀ ℓ' : Fin N → QueueLoc, (abqmNextOpinion p Δt_D s, ℓ') ∈ abqmOpinionBox N :=
    fun ℓ' i ↦ abs_nodFlow_le_one p (queueImbalance s.2 : ℝ) hinv hs hΔt i
  simp only [hbox, ↓reduceIte]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun ℓ' _ ↦ abqmTransitionProb_nonneg p Δt_D s ℓ'),
    sum_abqmTransitionProb, ENNReal.ofReal_one]

/-- Along almost every sample path of the ABQM Markov chain started in $[-1, 1]^N$ with
`IsBoxInvariantFor p (queueImbalance ℓ : ℝ)` for every $\boldsymbol{\ell}$ and $\Delta t_D \ge 0$,
every iterate $\boldsymbol{z}_k$ remains in $[-1, 1]^N$. -/
theorem markovChainLaw_ae_mem_opinionBox (p : NODParams N) (Δt_D : ℝ)
    (hinv : ∀ ℓ : Fin N → QueueLoc, IsBoxInvariantFor p (queueImbalance ℓ : ℝ))
    (hΔt : 0 ≤ Δt_D) {s₀ : ABQMState N} (hs₀ : s₀ ∈ abqmOpinionBox N) :
    ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), ∀ k : ℕ, ω k ∈ abqmOpinionBox N := by
  rw [ae_all_iff]
  intro k
  have hSk : ((abqmKernel p Δt_D ^ k : Kernel (ABQMState N) (ABQMState N)) ∘ₘ Measure.dirac s₀)
      (abqmOpinionBox N) = 1 := by
    induction k with
    | zero =>
      rw [pow_zero, Kernel.one_def, Measure.id_comp,
        Measure.dirac_apply' s₀ (measurableSet_abqmOpinionBox N), Set.indicator_of_mem hs₀]
      rfl
    | succ k ih =>
      rw [add_comm, Kernel.pow_add, pow_one, ← Measure.comp_assoc,
        Measure.bind_apply (measurableSet_abqmOpinionBox N) (abqmKernel p Δt_D).aemeasurable]
      have hprob : IsProbabilityMeasure
          ((abqmKernel p Δt_D ^ k : Kernel (ABQMState N) (ABQMState N)) ∘ₘ Measure.dirac s₀) :=
        inferInstance
      have hnull :
          ((abqmKernel p Δt_D ^ k : Kernel (ABQMState N) (ABQMState N)) ∘ₘ Measure.dirac s₀)
            (abqmOpinionBox N)ᶜ = 0 := by
        rw [measure_compl (measurableSet_abqmOpinionBox N) (measure_ne_top _ _), ih,
          measure_univ, tsub_self]
      have hae : ∀ᵐ s ∂((abqmKernel p Δt_D ^ k : Kernel (ABQMState N) (ABQMState N)) ∘ₘ
          Measure.dirac s₀),
          abqmKernel p Δt_D s (abqmOpinionBox N) = 1 := by
        rw [ae_iff]
        have hsub : {a : ABQMState N | ¬ abqmKernel p Δt_D a (abqmOpinionBox N) = 1} ⊆
            (abqmOpinionBox N)ᶜ :=
          fun a ha hmem ↦ ha (abqmKernel_opinionBox_eq_one p Δt_D (hinv a.2) hΔt hmem)
        exact measure_mono_null hsub hnull
      calc ∫⁻ s, abqmKernel p Δt_D s (abqmOpinionBox N)
              ∂((abqmKernel p Δt_D ^ k : Kernel (ABQMState N) (ABQMState N)) ∘ₘ Measure.dirac s₀)
          = ∫⁻ _, (1 : ℝ≥0∞)
              ∂((abqmKernel p Δt_D ^ k : Kernel (ABQMState N) (ABQMState N)) ∘ₘ Measure.dirac s₀) :=
            lintegral_congr_ae hae
        _ = 1 := by simp
  have hmap : abqmChainLaw p Δt_D s₀ ((fun ω : ℕ → ABQMState N ↦ ω k) ⁻¹' abqmOpinionBox N) =
      1 := by
    change TauCeti.Probability.markovChainLaw (Measure.dirac s₀) (abqmKernel p Δt_D)
      ((fun ω : ℕ → ABQMState N ↦ ω k) ⁻¹' abqmOpinionBox N) = 1
    rw [← Measure.map_apply (measurable_pi_apply k) (measurableSet_abqmOpinionBox N),
      Measure.markovChainLaw_map_eval]
    exact hSk
  rw [ae_iff]
  have hpre_eq : {ω : ℕ → ABQMState N | ¬ ω k ∈ abqmOpinionBox N} =
      ((fun ω : ℕ → ABQMState N ↦ ω k) ⁻¹' abqmOpinionBox N)ᶜ := rfl
  rw [hpre_eq, measure_compl
      ((measurableSet_abqmOpinionBox N).preimage (measurable_pi_apply k)) (measure_ne_top _ _),
    hmap, measure_univ, tsub_self]

/-- In any single step of `abqmKernel`, no agent can enter the waiting pool $W$: every target state
$\boldsymbol{\ell}'$ where some agent previously outside $W$ moves to $W$ has transition weight $0$.
Hence $n_W^{k+1} \le n_W^k$ holds almost surely. -/
theorem abqmKernel_countW_nonincreasing (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N) :
    abqmKernel p Δt_D s {s' | countW s'.2 ≤ countW s.2} = 1 :=
  abqmKernelOf_countW_nonincreasing (abqmNextOpinion p Δt_D) (measurable_abqmNextOpinion p Δt_D) s

/-- One-step expectation identity for any real observable $f$ on queue locations under
`abqmKernel`: integrating $f(s'.2)$ against `abqmKernel p Δt_D s` gives the finite weighted sum
$\sum_{\boldsymbol{\ell}'} P(s \to \boldsymbol{\ell}') f(\boldsymbol{\ell}')$. -/
theorem integral_abqmKernel_snd (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N)
    (f : (Fin N → QueueLoc) → ℝ) :
    ∫ s', f s'.2 ∂(abqmKernel p Δt_D s) =
      ∑ ℓ' : Fin N → QueueLoc, abqmTransitionProb p Δt_D s ℓ' * f ℓ' :=
  integral_abqmKernelOf_snd (abqmNextOpinion p Δt_D) (measurable_abqmNextOpinion p Δt_D) s f

/-- Coordinatewise waiting-pool indicator sum identity: the expected change in $n_W$ in one step
from state $s$ equals $-\sum_{i \in W(s)} \min(1, |z'_i|)$. -/
theorem integral_abqmKernel_countW_sub (p : NODParams N) (Δt_D : ℝ) (s : ABQMState N) :
    ∫ s', ((countW s'.2 : ℝ) - (countW s.2 : ℝ)) ∂(abqmKernel p Δt_D s) =
      -∑ i ∈ Finset.univ.filter (fun j ↦ s.2 j = .W),
        clampProb (abqmNextOpinion p Δt_D s i) :=
  integral_abqmKernelOf_countW_sub (abqmNextOpinion p Δt_D) (measurable_abqmNextOpinion p Δt_D) s

end MarkovKernel

end Papers.arxiv_2603_27972
