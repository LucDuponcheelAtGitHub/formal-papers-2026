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

public import PaperLib.Probability.Martingale.OptionalStopping.DriftWaitingTime
public import Papers.arxiv_2603_27972.ABQMMarkovChain

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.MarkovChain.MarkovProperty

/-!
# Stopping Times, Wait-Pool Drift, and One-Step Nash Hitting Bound

This module formalizes the waiting-pool clearing stopping time $\tau_W$, the Nash configuration
band hitting time $\tau_{\mathcal{N}}$, the wait-pool drift bound $\mathbb{E}[\tau_W] \le N /
\zeta$, and the uniform one-step Nash hitting probability lower bound $p_{\mathcal{N}}$ from
Theorem 1 of Gaspard and Leonard (`arXiv:2603.27972`).

## Main declarations

- `Papers.arxiv_2603_27972.waitPoolClearTime`: first epoch $\tau_W$ at which $n_W = 0$.
- `Papers.arxiv_2603_27972.nashHitTime`: first epoch $\tau_{\mathcal{N}} \ge \tau_W$ at which
  $\mathcal{X}_k \in \mathcal{N}$.
- `Papers.arxiv_2603_27972.nashHitMinProb`: uniform one-step Nash transition lower bound
  $p_{\mathcal{N}} := \min_{1 \le q \le N} \min_{1 \le s \le q} \binom{q}{s} \beta^s
  (1 - \psi)^{q - s} \in (0, 1]$.
- `Papers.arxiv_2603_27972.waitPoolDriftProcess`,
  `Papers.arxiv_2603_27972.supermartingale_waitPoolDriftProcess`,
  `Papers.arxiv_2603_27972.lintegral_waitPoolClearTime_le`: waiting-pool clearing drift bound
  $\mathbb{E}[\tau_W] \le N / \zeta$ via `Supermartingale.toReal_lintegral_stoppingTime_le`.
- `Papers.arxiv_2603_27972.abqmKernel_inNashBand_ge`: one-step hitting lower bound
  $\mathbb{P}(\mathcal{X}_{k+1} \in \mathcal{N} \mid \mathcal{F}_k) \ge p_{\mathcal{N}}$ when
  $n_W^k = 0$ and $\mathcal{X}_k \notin \mathcal{N}$.

## Source correspondence

- Section 4, Theorem 1 Parts 1–2, Eq. (12)–(13) (`conference_101719.tex:241-291`):
  `waitPoolClearTime`, `nashHitTime`, `nashHitMinProb`, `waitPoolDriftProcess`,
  `supermartingale_waitPoolDriftProcess`, `lintegral_waitPoolClearTime_le`,
  `abqmKernel_inNashBand_ge`.

## Formalization Notes

Theorem 1 relies on Lemma 1 and Lemma 2 once $n_W^k = 0$ (which holds at and after $\tau_W$),
and implicitly requires the standing assumptions of Sections 2 and 4 ($\lambda_i > 0$ together with
`IsBoxInvariantFor` keeping opinions in $[-1, 1]^N$, $\omega_i, K, \alpha_i, \gamma_i \ge 0$,
$N \ge 1$, $|z^0_i| \le 1$, and $|u_{0_i}|$ in place of $u_{0_i}$ when $u_{0_i} < 0$; plus
$n_W^{k+1} \le n_W^k$ in the zero-service $\mu_A = \mu_B = 0$ setting on $\mathcal{S}$).
-/

public section

open Filter Finset MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace Papers.arxiv_2603_27972

/-! ### Stopping Times and Path-Space Filtration -/

section StoppingTimes

variable {N : ℕ}

/-- Target set $\{s \in \mathrm{ABQMState}\,N : n_W(s) = 0\}$ of empty waiting-pool states. -/
@[expose, nolint defsWithUnderscore]
def waitPoolEmptySet (N : ℕ) : Set (ABQMState N) :=
  {s | countW s.2 = 0}

lemma measurableSet_waitPoolEmptySet (N : ℕ) : MeasurableSet (waitPoolEmptySet N) :=
  measurable_snd (MeasurableSet.of_discrete (s := {ℓ : Fin N → QueueLoc | countW ℓ = 0}))

/-- Target set $\{s \in \mathrm{ABQMState}\,N : s.\boldsymbol{\ell} \in \mathcal{N}\}$ of Nash band
states. -/
@[expose, nolint defsWithUnderscore]
def nashBandStateSet (N : ℕ) : Set (ABQMState N) :=
  {s | inNashBand s.2}

lemma measurableSet_nashBandStateSet (N : ℕ) : MeasurableSet (nashBandStateSet N) :=
  measurable_snd (MeasurableSet.of_discrete (s := {ℓ : Fin N → QueueLoc | inNashBand ℓ}))

/-- Waiting-pool clearing stopping time $\tau_W := \inf\{k \ge 0 \mid n_W^k = 0\}$ on path space
`ℕ → ABQMState N`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def waitPoolClearTime (N : ℕ) (ω : ℕ → ABQMState N) : ℕ∞ :=
  hittingAfter (fun k (x : ℕ → ABQMState N) ↦ x k) (waitPoolEmptySet N) 0 ω

theorem waitPoolClearTime_def (N : ℕ) (ω : ℕ → ABQMState N) :
    waitPoolClearTime N ω =
      hittingAfter (fun k (x : ℕ → ABQMState N) ↦ x k) (waitPoolEmptySet N) 0 ω := rfl

private lemma measurable_piLE_eval (k : ℕ) :
    Measurable[Filtration.piLE k] (fun x : ℕ → ABQMState N ↦ x k) := by
  rw [Filtration.piLE_eq_comap_prefix]
  exact (measurable_pi_apply (Fin.last k)).comp
    (comap_measurable (fun (x : ℕ → ABQMState N) (i : Fin (k + 1)) ↦ x i.1))

lemma adapted_coord_piLE (N : ℕ) :
    Adapted (Filtration.piLE (ι := ℕ) (X := fun _ ↦ ABQMState N))
      (fun k (x : ℕ → ABQMState N) ↦ x k) :=
  fun k ↦ measurable_piLE_eval k

lemma isStoppingTime_waitPoolClearTime (N : ℕ) :
    IsStoppingTime (Filtration.piLE (ι := ℕ) (X := fun _ ↦ ABQMState N))
      (waitPoolClearTime N) :=
  (adapted_coord_piLE N).isStoppingTime_hittingAfter (measurableSet_waitPoolEmptySet N)

/-- Post-waiting-pool Nash band hitting time $\tau_{\mathcal{N}} := \inf\{k \ge \tau_W \mid
\mathcal{X}_k \in \mathcal{N}\}$, taking `⊤` when $\tau_W = ⊤$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def nashHitTime (N : ℕ) (ω : ℕ → ABQMState N) : ℕ∞ :=
  match waitPoolClearTime N ω with
  | ⊤ => ⊤
  | (j : ℕ) =>
    hittingAfter (fun k (x : ℕ → ABQMState N) ↦ x k) (nashBandStateSet N) j ω

theorem nashHitTime_def (N : ℕ) (ω : ℕ → ABQMState N) :
    nashHitTime N ω =
      match waitPoolClearTime N ω with
      | ⊤ => ⊤
      | (j : ℕ) =>
        hittingAfter (fun k (x : ℕ → ABQMState N) ↦ x k) (nashBandStateSet N) j ω :=
  rfl

lemma nashHitTime_of_top {ω : ℕ → ABQMState N}
    (h : waitPoolClearTime N ω = ⊤) : nashHitTime N ω = ⊤ := by
  rw [nashHitTime_def, h]; rfl

lemma nashHitTime_of_coe {ω : ℕ → ABQMState N} {j : ℕ}
    (h : waitPoolClearTime N ω = (j : ℕ)) :
    nashHitTime N ω =
      hittingAfter (fun k (x : ℕ → ABQMState N) ↦ x k) (nashBandStateSet N) j ω := by
  rw [nashHitTime_def, h]

lemma waitPoolClearTime_le_nashHitTime (ω : ℕ → ABQMState N) :
    waitPoolClearTime N ω ≤ nashHitTime N ω := by
  cases h : waitPoolClearTime N ω with
  | top => rw [nashHitTime_of_top h]
  | coe j =>
    rw [nashHitTime_of_coe h]
    exact le_hittingAfter ω

/-- On any path where `waitPoolClearTime N ω = (j : ℕ)` and `nashHitTime N ω > (j + m : ℕ∞)`,
the chain has `n_W = 0` and avoids $\mathcal{N}$ at every epoch $j, j + 1, \dots, j + m$. -/
lemma mem_waitPoolEmpty_and_not_inNashBand_of_nashHitTime_gt {ω : ℕ → ABQMState N} {j m : ℕ}
    (hτW : waitPoolClearTime N ω = (j : ℕ))
    (hmono : ∀ k, countW (ω (k + 1)).2 ≤ countW (ω k).2)
    (hgt : ((j + m : ℕ) : ℕ∞) < nashHitTime N ω) :
    countW (ω (j + m)).2 = 0 ∧ ¬ inNashBand (ω (j + m)).2 := by
  have hmem_j : ω j ∈ waitPoolEmptySet N := by
    have hne : hittingAfter (fun k (x : ℕ → ABQMState N) ↦ x k) (waitPoolEmptySet N) 0 ω ≠ ⊤ := by
      rw [← waitPoolClearTime_def, hτW]
      exact WithTop.natCast_ne_top j
    have hset := hittingAfter_mem_set_of_ne_top hne
    have huntop :
        (hittingAfter (fun k (x : ℕ → ABQMState N) ↦ x k) (waitPoolEmptySet N) 0 ω).untopA =
        j := by
      rw [← waitPoolClearTime_def, hτW]
      rfl
    simpa [huntop] using hset
  have hW_jm : countW (ω (j + m)).2 = 0 := by
    induction m with
    | zero => simpa [waitPoolEmptySet] using hmem_j
    | succ m ih =>
      have hle : countW (ω (j + m + 1)).2 ≤ countW (ω (j + m)).2 := hmono (j + m)
      have hgt' : ((j + m : ℕ) : ℕ∞) < nashHitTime N ω :=
        lt_of_le_of_lt (by exact_mod_cast Nat.le_succ (j + m)) hgt
      have h0 : countW (ω (j + m)).2 = 0 := ih hgt'
      rw [← Nat.add_assoc]
      omega
  have hnotN : ¬ inNashBand (ω (j + m)).2 := by
    rw [nashHitTime_of_coe hτW] at hgt
    exact notMem_of_lt_hittingAfter hgt (by omega)
  exact ⟨hW_jm, hnotN⟩

/-- Measurability of `{ω | waitPoolClearTime N ω = j ∧ j + m < nashHitTime N ω}` with respect to
`Filtration.piLE (j + m)`. -/
lemma measurableSet_waitPoolClear_eq_and_nashHit_gt (j m : ℕ) :
    MeasurableSet[Filtration.piLE (j + m)]
      {ω : ℕ → ABQMState N |
        waitPoolClearTime N ω = (j : ℕ) ∧ ((j + m : ℕ) : ℕ∞) < nashHitTime N ω} := by
  have heq : {ω : ℕ → ABQMState N | waitPoolClearTime N ω = (j : ℕ) ∧
      ((j + m : ℕ) : ℕ∞) < nashHitTime N ω} =
      {ω | waitPoolClearTime N ω = (j : ℕ)} ∩
        ({ω | hittingAfter (fun k x ↦ x k) (nashBandStateSet N) j ω ≤ ((j + m : ℕ) : ℕ∞)})ᶜ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff]
    constructor
    · rintro ⟨hW, hN⟩
      rw [nashHitTime_of_coe hW] at hN
      exact ⟨hW, not_le.mpr hN⟩
    · rintro ⟨hW, hN⟩
      refine ⟨hW, ?_⟩
      rw [nashHitTime_of_coe hW]
      exact not_le.mp hN
  rw [heq]
  have hτW_eq : MeasurableSet[Filtration.piLE j]
      {ω : ℕ → ABQMState N | waitPoolClearTime N ω = (j : ℕ)} :=
    (isStoppingTime_waitPoolClearTime N).measurableSet_eq j
  have hW_jm : MeasurableSet[Filtration.piLE (j + m)]
      {ω : ℕ → ABQMState N | waitPoolClearTime N ω = (j : ℕ)} :=
    (Filtration.piLE (ι := ℕ) (X := fun _ ↦ ABQMState N)).mono (Nat.le_add_right j m) _ hτW_eq
  have hhitN : IsStoppingTime (Filtration.piLE (ι := ℕ) (X := fun _ ↦ ABQMState N))
      (hittingAfter (fun k x ↦ x k) (nashBandStateSet N) j) :=
    (adapted_coord_piLE N).isStoppingTime_hittingAfter (measurableSet_nashBandStateSet N)
  exact hW_jm.inter (hhitN (j + m)).compl

lemma measurableSet_nashHitTime_gt (m : ℕ) :
    MeasurableSet {ω : ℕ → ABQMState N | ((m : ℕ∞) < nashHitTime N ω)} := by
  have heq : {ω : ℕ → ABQMState N | ((m : ℕ∞) < nashHitTime N ω)} =
      ({ω | waitPoolClearTime N ω = ⊤}) ∪
        ⋃ r : ℕ, ({ω | waitPoolClearTime N ω = (r : ℕ)} ∩
          ({ω | hittingAfter (fun k x ↦ x k) (nashBandStateSet N) r ω ≤ ((m : ℕ) : ℕ∞)})ᶜ) := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_compl_iff]
    cases hW : waitPoolClearTime N ω with
    | top =>
      rw [nashHitTime_of_top hW]
      simp
    | coe r =>
      rw [nashHitTime_of_coe hW]
      constructor
      · intro hN
        right
        exact ⟨r, rfl, not_le.mpr hN⟩
      · rintro (h | ⟨r', hr', hN⟩)
        · exact absurd h (WithTop.natCast_ne_top r)
        · have heqr : r = r' := by exact_mod_cast hr'
          subst heqr
          exact not_le.mp hN
  rw [heq]
  have hτW_stop := isStoppingTime_waitPoolClearTime N
  have htop : MeasurableSet {ω : ℕ → ABQMState N | waitPoolClearTime N ω = ⊤} := by
    have hc : {ω : ℕ → ABQMState N | waitPoolClearTime N ω = ⊤} =
        (⋃ k : ℕ, {ω | waitPoolClearTime N ω = (k : ℕ)})ᶜ := by
      ext ω
      cases h : waitPoolClearTime N ω <;> simp [h]
    rw [hc]
    exact (MeasurableSet.iUnion fun k ↦ (Filtration.le _ k) _ (hτW_stop.measurableSet_eq k)).compl
  refine htop.union (MeasurableSet.iUnion fun r ↦ ?_)
  have hr : MeasurableSet {ω : ℕ → ABQMState N | waitPoolClearTime N ω = (r : ℕ)} :=
    (Filtration.le _ r) _ (hτW_stop.measurableSet_eq r)
  have hhitN : IsStoppingTime (Filtration.piLE (ι := ℕ) (X := fun _ ↦ ABQMState N))
      (hittingAfter (fun k x ↦ x k) (nashBandStateSet N) r) :=
    (adapted_coord_piLE N).isStoppingTime_hittingAfter (measurableSet_nashBandStateSet N)
  exact hr.inter ((Filtration.le _ m) _ (hhitN m)).compl

lemma measurableSet_postWaitTime_gt (m : ℕ) :
    MeasurableSet {ω : ℕ → ABQMState N |
      ((m : ℕ∞) < nashHitTime N ω - waitPoolClearTime N ω)} := by
  have heq : {ω : ℕ → ABQMState N | (m : ℕ∞) < nashHitTime N ω - waitPoolClearTime N ω} =
      ⋃ j : ℕ, {ω | waitPoolClearTime N ω = (j : ℕ) ∧ ((j + m : ℕ) : ℕ∞) < nashHitTime N ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
    cases hW : waitPoolClearTime N ω with
    | top =>
      rw [nashHitTime_of_top hW]
      simp
    | coe j =>
      rw [nashHitTime_of_coe hW]
      constructor
      · intro hsub
        refine ⟨j, rfl, ?_⟩
        rw [Nat.cast_add]
        exact (lt_tsub_iff_left).mp hsub
      · rintro ⟨j', hj', hlt⟩
        have heqj : j = j' := by exact_mod_cast hj'
        subst heqj
        have hlt' : (j : ℕ∞) + (m : ℕ∞) <
            hittingAfter (fun k x ↦ x k) (nashBandStateSet N) j ω := by
          simpa [Nat.cast_add] using hlt
        exact lt_tsub_iff_left.mpr hlt'
  rw [heq]
  exact MeasurableSet.iUnion fun j ↦
    (Filtration.le _ (j + m)) _ (measurableSet_waitPoolClear_eq_and_nashHit_gt j m)

end StoppingTimes

/-! ### Path-Space Markov Integral Helpers and Almost-Sure Monotonicity -/

section MarkovStepHelpers

variable {N : ℕ}

/-- One-step Markov expectation identity on `abqmChainLaw`: for any `Filtration.piLE k`-measurable
event `B` and bounded measurable state observable `f`,
`∫ ω in B, f (ω (k + 1)) ∂P = ∫ ω in B, (∫ s', f s' ∂abqmKernel p Δt_D (ω k)) ∂P`. -/
lemma setIntegral_eval_succ_eq_abqmKernel (p : NODParams N) (Δt_D : ℝ) (s₀ : ABQMState N)
    (k : ℕ) {B : Set (ℕ → ABQMState N)} (hB : MeasurableSet[Filtration.piLE k] B)
    (f : ABQMState N → ℝ) (hf_meas : Measurable f) (C : ℝ) (hf_bd : ∀ a, |f a| ≤ C) :
    ∫ ω in B, f (ω (k + 1)) ∂(abqmChainLaw p Δt_D s₀) =
      ∫ ω in B, (∫ y, f y ∂(abqmKernel p Δt_D (ω k))) ∂(abqmChainLaw p Δt_D s₀) := by
  let P := abqmChainLaw p Δt_D s₀
  change ∫ ω in B, f (ω (k + 1)) ∂P =
    ∫ ω in B, (∫ y, f y ∂(abqmKernel p Δt_D (ω k))) ∂P
  have hjoint := TauCeti.Probability.markovChainLaw_map_prefix_succ_eq_compProd
    (Measure.dirac s₀) (abqmKernel p Δt_D) k
  rw [Filtration.piLE_eq_comap_prefix] at hB
  obtain ⟨A, hA, rfl⟩ := hB
  have hpre : Measurable fun x : ℕ → ABQMState N ↦ fun i : Fin (k + 1) ↦ x i.1 := by fun_prop
  have hpair : Measurable fun x : ℕ → ABQMState N ↦
      ((fun i : Fin (k + 1) ↦ x i.1), x (k + 1)) := by fun_prop
  let g : (Fin (k + 1) → ABQMState N) × ABQMState N → ℝ := fun q ↦ f q.2
  let M : Measure ((Fin (k + 1) → ABQMState N) × ABQMState N) :=
    (P.map fun x (i : Fin (k + 1)) ↦ x i.1) ⊗ₘ
      (abqmKernel p Δt_D).comap (fun w : Fin (k + 1) → ABQMState N ↦ w (Fin.last k))
        (measurable_pi_apply _)
  have hg_meas_M : AEStronglyMeasurable g M := (hf_meas.comp measurable_snd).aestronglyMeasurable
  have hg_meas_P : AEStronglyMeasurable g
      (P.map fun x ↦ ((fun i : Fin (k + 1) ↦ x i.1), x (k + 1))) :=
    (hf_meas.comp measurable_snd).aestronglyMeasurable
  have hM_prob : IsProbabilityMeasure M := inferInstance
  have hg_int_M : Integrable g M :=
    Integrable.of_bound hg_meas_M C (ae_of_all _ fun q ↦ hf_bd q.2)
  have hfib : (fun x : ℕ → ABQMState N ↦
      ((fun i : Fin (k + 1) ↦ x i.1), x (k + 1))) ⁻¹' (A ×ˢ Set.univ) =
      (fun (x : ℕ → ABQMState N) (i : Fin (k + 1)) ↦ x i.1) ⁻¹' A := by
    ext x; simp
  have hL : ∫ ω in (fun (x : ℕ → ABQMState N) (i : Fin (k + 1)) ↦ x i.1) ⁻¹' A,
      f (ω (k + 1)) ∂P =
      ∫ q in A ×ˢ Set.univ, g q
        ∂(P.map fun x ↦ ((fun i : Fin (k + 1) ↦ x i.1), x (k + 1))) := by
    rw [← hfib, ← setIntegral_map (hA.prod .univ) hg_meas_P hpair.aemeasurable]
  have hjoint' :
      P.map (fun x ↦ ((fun i : Fin (k + 1) ↦ x i.1), x (k + 1))) = M := by
    simpa [P, M, abqmChainLaw_def] using hjoint
  rw [hL, hjoint', Measure.setIntegral_compProd hA .univ hg_int_M.integrableOn]
  simp_rw [g, setIntegral_univ, Kernel.comap_apply]
  have hm_int : Integrable (fun w : Fin (k + 1) → ABQMState N ↦
      ∫ y, f y ∂abqmKernel p Δt_D (w (Fin.last k)))
      (P.map fun x (i : Fin (k + 1)) ↦ x i.1) := hg_int_M.integral_compProd
  rw [setIntegral_map hA hm_int.1 hpre.aemeasurable]
  simp [Fin.last]

/-- Along almost every sample path of `abqmChainLaw`, the waiting-pool count $n_W^k$ is globally
monotonically nonincreasing for all $k \in \mathbb{N}$. -/
theorem markovChainLaw_ae_countW_nonincreasing (p : NODParams N) (Δt_D : ℝ) (s₀ : ABQMState N) :
    ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), ∀ k : ℕ, countW (ω (k + 1)).2 ≤ countW (ω k).2 := by
  rw [ae_all_iff]
  intro k
  let P := abqmChainLaw p Δt_D s₀
  have hbad_null : ∀ ℓ₀ : Fin N → QueueLoc,
      P ({ω : ℕ → ABQMState N | (ω k).2 = ℓ₀} ∩
        (fun ω : ℕ → ABQMState N ↦ ω (k + 1)) ⁻¹' {s' : ABQMState N | countW ℓ₀ < countW s'.2}) =
      0 := by
    intro ℓ₀
    have hB : MeasurableSet[Filtration.piLE k] {ω : ℕ → ABQMState N | (ω k).2 = ℓ₀} := by
      have hm := measurable_piLE_eval (N := N) k
      exact (measurable_snd.comp hm) (MeasurableSet.of_discrete (s := {ℓ₀}))
    have hB_pi : MeasurableSet {ω : ℕ → ABQMState N | (ω k).2 = ℓ₀} :=
      (Filtration.le _ k) _ hB
    have hC : MeasurableSet {s' : ABQMState N | countW ℓ₀ < countW s'.2} :=
      measurable_snd
        (MeasurableSet.of_discrete (s := {ℓ : Fin N → QueueLoc | countW ℓ₀ < countW ℓ}))
    change TauCeti.Probability.markovChainLaw (Measure.dirac s₀) (abqmKernel p Δt_D)
      ({ω : ℕ → ABQMState N | (ω k).2 = ℓ₀} ∩
        (fun ω : ℕ → ABQMState N ↦ ω (k + 1)) ⁻¹'
          {s' : ABQMState N | countW ℓ₀ < countW s'.2}) =
      0
    rw [Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac s₀) (abqmKernel p Δt_D)
      k hB hC]
    have hzero : Set.EqOn
        (fun ω : ℕ → ABQMState N ↦
          abqmKernel p Δt_D (ω k) {s' : ABQMState N | countW ℓ₀ < countW s'.2})
        0 {ω : ℕ → ABQMState N | (ω k).2 = ℓ₀} := by
      intro ω hω
      have hω' : (ω k).2 = ℓ₀ := hω
      have h1 := abqmKernel_countW_nonincreasing p Δt_D (ω k)
      have hm_le : MeasurableSet {s' : ABQMState N | countW s'.2 ≤ countW (ω k).2} :=
        measurable_snd
          (MeasurableSet.of_discrete (s := {ℓ : Fin N → QueueLoc | countW ℓ ≤ countW (ω k).2}))
      have hcompl : {s' : ABQMState N | countW (ω k).2 < countW s'.2} =
          ({s' : ABQMState N | countW s'.2 ≤ countW (ω k).2}ᶜ) := by
        ext s'; simp [not_le]
      have h0 : abqmKernel p Δt_D (ω k) {s' : ABQMState N | countW (ω k).2 < countW s'.2} = 0 := by
        rw [hcompl, measure_compl hm_le (measure_ne_top _ _), h1, measure_univ, tsub_self]
      simpa [hω'] using h0
    rw [setLIntegral_congr_fun hB_pi hzero]
    simp
  have hsub : {ω : ℕ → ABQMState N | ¬ countW (ω (k + 1)).2 ≤ countW (ω k).2} ⊆
      ⋃ ℓ₀ : Fin N → QueueLoc,
        ({ω : ℕ → ABQMState N | (ω k).2 = ℓ₀} ∩
          (fun ω : ℕ → ABQMState N ↦ ω (k + 1)) ⁻¹'
            {s' : ABQMState N | countW ℓ₀ < countW s'.2}) := by
    intro ω hω
    simp only [Set.mem_ofPred_eq, not_le] at hω
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage]
    exact ⟨(ω k).2, rfl, hω⟩
  rw [ae_iff]
  exact measure_mono_null hsub (measure_iUnion_null hbad_null)

end MarkovStepHelpers

/-! ### Part 1: Waiting-Pool Clearing Drift Bound $\mathbb{E}[\tau_W] \le N / \zeta$ -/

section WaitPoolDrift

variable {N : ℕ}

private lemma condExp_le_of_forall_setIntegral_le {Ω : Type*} {m m0 : MeasurableSpace Ω}
    (hm : m ≤ m0) (P : Measure Ω) [IsFiniteMeasure P] {f g : Ω → ℝ}
    (hf : Integrable f P) (hg_meas : StronglyMeasurable[m] g) (hg : Integrable g P)
    (hle : ∀ s, MeasurableSet[m] s → ∫ ω in s, f ω ∂P ≤ ∫ ω in s, g ω ∂P) :
    P[f | m] ≤ᵐ[P] g := by
  let s : Set Ω := {ω | g ω < P[f | m] ω}
  have hm_ce : StronglyMeasurable[m] P[f | m] := stronglyMeasurable_condExp
  have hs_m : MeasurableSet[m] s := measurableSet_lt hg_meas.measurable hm_ce.measurable
  have hs : MeasurableSet s := hm _ hs_m
  have hdiff_int : IntegrableOn (fun ω ↦ P[f | m] ω - g ω) s P :=
    (integrable_condExp.sub hg).integrableOn
  have hdiff_nn : (0 : Ω → ℝ) ≤ᵐ[P.restrict s] fun ω ↦ P[f | m] ω - g ω := by
    rw [Filter.EventuallyLE, ae_restrict_iff' hs]
    exact ae_of_all _ fun ω hω ↦ sub_nonneg.mpr (le_of_lt hω)
  have hdiff_eq0 : ∫ ω in s, (P[f | m] ω - g ω) ∂P = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae hdiff_nn)
    rw [integral_sub integrable_condExp.integrableOn hg.integrableOn,
      setIntegral_condExp hm hf hs_m]
    exact sub_nonpos.mpr (hle s hs_m)
  have hae0 : ∀ᵐ ω ∂(P.restrict s), P[f | m] ω - g ω = 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nn hdiff_int).mp hdiff_eq0
  rw [ae_restrict_iff' hs] at hae0
  filter_upwards [hae0] with ω hω
  by_contra hlt
  rw [not_le] at hlt
  have h0 := hω hlt
  linarith

/-- Stopped waiting-pool process $W_k := n_W^{k \wedge \tau_W} + \zeta (k \wedge \tau_W)$
from the stopping-time inequalities of Theorem 1 Part 1 (`conference_101719.tex:260-266`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def waitPoolDriftProcess (N : ℕ) (ζ : ℝ) (k : ℕ) (ω : ℕ → ABQMState N) : ℝ :=
  (countW (ω (minStoppingTime (waitPoolClearTime N) k ω)).2 : ℝ) +
    ζ * (minStoppingTime (waitPoolClearTime N) k ω : ℝ)

theorem waitPoolDriftProcess_def (N : ℕ) (ζ : ℝ) (k : ℕ) (ω : ℕ → ABQMState N) :
    waitPoolDriftProcess N ζ k ω =
      (countW (ω (minStoppingTime (waitPoolClearTime N) k ω)).2 : ℝ) +
        ζ * (minStoppingTime (waitPoolClearTime N) k ω : ℝ) := rfl

private lemma measurable_minStoppingTime_waitPool (k : ℕ) :
    @Measurable (ℕ → ABQMState N) ℕ (Filtration.piLE k) inferInstance
      (minStoppingTime (waitPoolClearTime N) k) := by
  classical
  intro s _
  have hst := isStoppingTime_minStoppingTime (isStoppingTime_waitPoolClearTime N) k
  have hpre : minStoppingTime (waitPoolClearTime N) k ⁻¹' s =
      ⋃ m : Fin (k + 1), if m.1 ∈ s then
        {ω : ℕ → ABQMState N | (minStoppingTime (waitPoolClearTime N) k ω : ℕ∞) = (m.1 : ℕ∞)}
      else ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion]
    constructor
    · intro hmem
      have hle := minStoppingTime_le (waitPoolClearTime N) k ω
      refine ⟨⟨minStoppingTime (waitPoolClearTime N) k ω, Nat.lt_succ_of_le hle⟩, ?_⟩
      simp [hmem]
    · rintro ⟨m, hm⟩
      by_cases hms : m.1 ∈ s
      · simp only [hms, ↓reduceIte, Set.mem_ofPred_eq, ENat.natCast_inj] at hm
        rwa [hm]
      · simp [hms] at hm
  rw [hpre]
  refine @MeasurableSet.iUnion _ _ (Filtration.piLE k) _ _ fun m ↦ ?_
  by_cases hms : m.1 ∈ s
  · simp only [hms, ↓reduceIte]
    exact (Filtration.piLE (ι := ℕ) (X := fun _ ↦ ABQMState N)).mono (Nat.le_of_lt_succ m.2) _
      (hst.measurableSet_eq_of_countable m.1)
  · simp only [hms, ↓reduceIte]
    exact @MeasurableSet.empty _ (Filtration.piLE k)

private lemma measurable_stopped_countW (k : ℕ) :
    @Measurable (ℕ → ABQMState N) ℝ (Filtration.piLE k) inferInstance
      (fun ω : ℕ → ABQMState N ↦
        (countW (ω (minStoppingTime (waitPoolClearTime N) k ω)).2 : ℝ)) := by
  have heq : (fun ω : ℕ → ABQMState N ↦
      (countW (ω (minStoppingTime (waitPoolClearTime N) k ω)).2 : ℝ)) =
      fun ω ↦ ∑ m : Fin (k + 1),
        if minStoppingTime (waitPoolClearTime N) k ω = m.1 then
          (countW (ω m.1).2 : ℝ) else 0 := by
    ext ω
    have hle := minStoppingTime_le (waitPoolClearTime N) k ω
    let m₀ : Fin (k + 1) := ⟨minStoppingTime (waitPoolClearTime N) k ω, Nat.lt_succ_of_le hle⟩
    rw [Finset.sum_eq_single m₀]
    · simp [m₀]
    · intro m _ hm
      have hne : minStoppingTime (waitPoolClearTime N) k ω ≠ m.1 := fun h ↦
        hm (Fin.ext h.symm)
      simp [hne]
    · intro hnot; exact absurd (Finset.mem_univ m₀) hnot
  rw [heq]
  refine @Finset.measurable_sum ℝ (Fin (k + 1)) (ℕ → ABQMState N) _ _ _ (Filtration.piLE k) _
    Finset.univ fun m _ ↦ ?_
  have hm_eq : MeasurableSet[Filtration.piLE k]
      {ω : ℕ → ABQMState N | minStoppingTime (waitPoolClearTime N) k ω = m.1} :=
    measurable_minStoppingTime_waitPool k (MeasurableSet.of_discrete (s := {m.1}))
  have hm_ev : @Measurable (ℕ → ABQMState N) (ABQMState N) (Filtration.piLE k) inferInstance
      (fun ω ↦ ω m.1) :=
    (measurable_piLE_eval (N := N) m.1).mono
      ((Filtration.piLE (ι := ℕ) (X := fun _ ↦ ABQMState N)).mono (Nat.le_of_lt_succ m.2)) le_rfl
  have hm_cnt : @Measurable (ℕ → ABQMState N) ℝ (Filtration.piLE k) inferInstance
      (fun ω : ℕ → ABQMState N ↦ (countW (ω m.1).2 : ℝ)) :=
    ((measurable_of_countable (fun ℓ : Fin N → QueueLoc ↦ (countW ℓ : ℝ))).comp
      measurable_snd).comp hm_ev
  let _ : MeasurableSpace (ℕ → ABQMState N) := Filtration.piLE k
  exact Measurable.ite hm_eq hm_cnt measurable_const

private lemma stronglyAdapted_waitPoolDriftProcess (N : ℕ) (ζ : ℝ) :
    StronglyAdapted (Filtration.piLE (ι := ℕ) (X := fun _ ↦ ABQMState N))
      (waitPoolDriftProcess N ζ) := by
  intro k
  let _ : MeasurableSpace (ℕ → ABQMState N) := Filtration.piLE k
  have h1 := measurable_stopped_countW (N := N) k
  have h2 : Measurable (fun ω : ℕ → ABQMState N ↦
      ζ * (minStoppingTime (waitPoolClearTime N) k ω : ℝ)) :=
    ((measurable_of_countable (fun m : ℕ ↦ (m : ℝ))).comp
      (measurable_minStoppingTime_waitPool k)).const_mul ζ
  exact (h1.add h2).stronglyMeasurable

private lemma integrable_waitPoolDriftProcess (p : NODParams N) (Δt_D : ℝ) (s₀ : ABQMState N)
    (ζ : ℝ) (k : ℕ) :
    Integrable (waitPoolDriftProcess N ζ k) (abqmChainLaw p Δt_D s₀) := by
  have hm : AEStronglyMeasurable (waitPoolDriftProcess N ζ k) (abqmChainLaw p Δt_D s₀) :=
    ((stronglyAdapted_waitPoolDriftProcess N ζ k).mono (Filtration.le _ k)).aestronglyMeasurable
  refine Integrable.of_bound hm ((N : ℝ) + |ζ| * (k : ℝ)) (ae_of_all _ fun ω ↦ ?_)
  rw [waitPoolDriftProcess_def, Real.norm_eq_abs]
  have hW : (countW (ω (minStoppingTime (waitPoolClearTime N) k ω)).2 : ℝ) ≤ N := by
    exact_mod_cast countW_le _
  have hW0 : 0 ≤ (countW (ω (minStoppingTime (waitPoolClearTime N) k ω)).2 : ℝ) :=
    Nat.cast_nonneg _
  have hk : (minStoppingTime (waitPoolClearTime N) k ω : ℝ) ≤ k := by
    exact_mod_cast minStoppingTime_le (waitPoolClearTime N) k ω
  have hk0 : 0 ≤ (minStoppingTime (waitPoolClearTime N) k ω : ℝ) := Nat.cast_nonneg _
  have hmul : |ζ * (minStoppingTime (waitPoolClearTime N) k ω : ℝ)| ≤ |ζ| * (k : ℝ) := by
    rw [abs_mul, abs_of_nonneg hk0]
    exact mul_le_mul_of_nonneg_left hk (abs_nonneg ζ)
  exact (abs_add_le _ _).trans (add_le_add (by rwa [abs_of_nonneg hW0]) hmul)

private lemma minStoppingTime_succ_of_le {τ : (ℕ → ABQMState N) → ℕ∞} {k : ℕ}
    {ω : ℕ → ABQMState N} (hle : τ ω ≤ (k : ℕ∞)) :
    minStoppingTime τ (k + 1) ω = minStoppingTime τ k ω := by
  have hle1 : τ ω ≤ ((k + 1 : ℕ) : ℕ∞) := hle.trans (by exact_mod_cast Nat.le_succ k)
  rw [minStoppingTime_of_le hle1, minStoppingTime_of_le hle]

private lemma minStoppingTime_succ_of_lt {τ : (ℕ → ABQMState N) → ℕ∞} {k : ℕ}
    {ω : ℕ → ABQMState N} (hlt : (k : ℕ∞) < τ ω) :
    minStoppingTime τ k ω = k ∧ minStoppingTime τ (k + 1) ω = k + 1 := by
  have hge1 : ((k + 1 : ℕ) : ℕ∞) ≤ τ ω := by
    cases hτ : τ ω with
    | top => exact le_top
    | coe r =>
      rw [hτ] at hlt
      norm_cast at hlt ⊢
  exact ⟨minStoppingTime_of_ge hlt.le, minStoppingTime_of_ge hge1⟩

/-- When `ζ > 0` and at least one waiting-pool agent has `|z^{k+1}_i| ≥ ζ` whenever $n_W^k > 0$,
the stopped process $W_k = n_W^{k \wedge \tau_W} + \zeta (k \wedge \tau_W)$ is a supermartingale
(`abqmChainLaw`). -/
theorem supermartingale_waitPoolDriftProcess (p : NODParams N) (Δt_D : ℝ) (s₀ : ABQMState N)
    (ζ : ℝ)
    (hinv : ∀ ℓ : Fin N → QueueLoc, IsBoxInvariantFor p (queueImbalance ℓ : ℝ))
    (hΔt : 0 ≤ Δt_D) (hs₀ : s₀ ∈ abqmOpinionBox N)
    (hjoin : ∀ k : ℕ, ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), 0 < countW (ω k).2 →
      ∃ i : Fin N, (ω k).2 i = .W ∧ ζ ≤ |abqmNextOpinion p Δt_D (ω k) i|) :
    Supermartingale (waitPoolDriftProcess N ζ)
      (Filtration.piLE (ι := ℕ) (X := fun _ ↦ ABQMState N)) (abqmChainLaw p Δt_D s₀) := by
  let P := abqmChainLaw p Δt_D s₀
  refine supermartingale_nat (stronglyAdapted_waitPoolDriftProcess N ζ)
    (integrable_waitPoolDriftProcess p Δt_D s₀ ζ) fun k ↦ ?_
  have hm_cond : Integrable (waitPoolDriftProcess N ζ (k + 1)) P :=
    integrable_waitPoolDriftProcess p Δt_D s₀ ζ (k + 1)
  have hm_cur : Integrable (waitPoolDriftProcess N ζ k) P :=
    integrable_waitPoolDriftProcess p Δt_D s₀ ζ k
  refine condExp_le_of_forall_setIntegral_le (Filtration.le _ k) P hm_cond
    (stronglyAdapted_waitPoolDriftProcess N ζ k) hm_cur fun B hB ↦ ?_
  let B₁ : Set (ℕ → ABQMState N) := B ∩ {ω | (k : ℕ∞) < waitPoolClearTime N ω}
  let B₂ : Set (ℕ → ABQMState N) := B ∩ {ω | waitPoolClearTime N ω ≤ (k : ℕ∞)}
  have hlt_m : MeasurableSet[Filtration.piLE k]
      {ω : ℕ → ABQMState N | (k : ℕ∞) < waitPoolClearTime N ω} := by
    have heq : {ω : ℕ → ABQMState N | (k : ℕ∞) < waitPoolClearTime N ω} =
        {ω : ℕ → ABQMState N | waitPoolClearTime N ω ≤ (k : ℕ∞)}ᶜ := by
      ext ω; simp [not_le]
    rw [heq]
    exact (isStoppingTime_waitPoolClearTime N k).compl
  have hB₁_m : MeasurableSet[Filtration.piLE k] B₁ := hB.inter hlt_m
  have hB₁ : MeasurableSet B₁ := (Filtration.le _ k) _ hB₁_m
  have hB₂ : MeasurableSet B₂ :=
    (Filtration.le _ k) _ (hB.inter (isStoppingTime_waitPoolClearTime N k))
  have hdisj : Disjoint B₁ B₂ := by
    refine Set.disjoint_left.mpr fun ω h1 h2 ↦ ?_
    have hlt1 : (k : ℕ∞) < waitPoolClearTime N ω := h1.2
    have hle2 : waitPoolClearTime N ω ≤ (k : ℕ∞) := h2.2
    exact (not_le.mpr hlt1) hle2
  have hunion : B = B₁ ∪ B₂ := by
    ext ω
    by_cases hlt : (k : ℕ∞) < waitPoolClearTime N ω
    · simp [B₁, B₂, hlt, not_le.mpr hlt]
    · simp [B₁, B₂, hlt, not_lt.mp hlt]
  have hsplit₁ : ∫ ω in B, waitPoolDriftProcess N ζ (k + 1) ω ∂P =
      ∫ ω in B₁, waitPoolDriftProcess N ζ (k + 1) ω ∂P +
        ∫ ω in B₂, waitPoolDriftProcess N ζ (k + 1) ω ∂P := by
    conv_lhs => rw [hunion]
    exact setIntegral_union hdisj hB₂ hm_cond.integrableOn hm_cond.integrableOn
  have hsplit₂ : ∫ ω in B, waitPoolDriftProcess N ζ k ω ∂P =
      ∫ ω in B₁, waitPoolDriftProcess N ζ k ω ∂P +
        ∫ ω in B₂, waitPoolDriftProcess N ζ k ω ∂P := by
    conv_lhs => rw [hunion]
    exact setIntegral_union hdisj hB₂ hm_cur.integrableOn hm_cur.integrableOn
  have heq₂ : ∫ ω in B₂, waitPoolDriftProcess N ζ (k + 1) ω ∂P =
      ∫ ω in B₂, waitPoolDriftProcess N ζ k ω ∂P := by
    refine setIntegral_congr_fun hB₂ fun ω hω ↦ ?_
    simp only [waitPoolDriftProcess_def, minStoppingTime_succ_of_le hω.2]
  have hB₁_next : ∫ ω in B₁, waitPoolDriftProcess N ζ (k + 1) ω ∂P =
      ∫ ω in B₁, ((countW (ω (k + 1)).2 : ℝ) + ζ * ((k + 1 : ℕ) : ℝ)) ∂P := by
    refine setIntegral_congr_fun hB₁ fun ω hω ↦ ?_
    have ⟨_, h2⟩ := minStoppingTime_succ_of_lt hω.2
    simp [waitPoolDriftProcess_def, h2]
  have hB₁_cur : ∫ ω in B₁, waitPoolDriftProcess N ζ k ω ∂P =
      ∫ ω in B₁, ((countW (ω k).2 : ℝ) + ζ * (k : ℝ)) ∂P := by
    refine setIntegral_congr_fun hB₁ fun ω hω ↦ ?_
    have ⟨h1, _⟩ := minStoppingTime_succ_of_lt hω.2
    simp [waitPoolDriftProcess_def, h1]
  have hmeas_count : Measurable (fun s : ABQMState N ↦ (countW s.2 : ℝ)) :=
    (measurable_of_countable (fun ℓ : Fin N → QueueLoc ↦ (countW ℓ : ℝ))).comp measurable_snd
  have hmarkov := setIntegral_eval_succ_eq_abqmKernel p Δt_D s₀ k hB₁_m
    (fun s : ABQMState N ↦ (countW s.2 : ℝ)) hmeas_count (N : ℝ) fun s ↦ by
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      exact_mod_cast countW_le s.2
  have hint_succ : IntegrableOn (fun ω : ℕ → ABQMState N ↦ (countW (ω (k + 1)).2 : ℝ)) B₁ P :=
    (Integrable.of_bound
      (hmeas_count.comp (measurable_pi_apply (k + 1))).aestronglyMeasurable
      (N : ℝ) (ae_of_all _ fun ω ↦ by
        dsimp only [Function.comp_apply]
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast countW_le (ω (k + 1)).2)).integrableOn
  have hint_cur : IntegrableOn (fun ω : ℕ → ABQMState N ↦ (countW (ω k).2 : ℝ)) B₁ P :=
    (Integrable.of_bound
      (hmeas_count.comp (measurable_pi_apply k)).aestronglyMeasurable
      (N : ℝ) (ae_of_all _ fun ω ↦ by
        dsimp only [Function.comp_apply]
        rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast countW_le (ω k).2)).integrableOn
  have hint_ker : IntegrableOn
      (fun ω : ℕ → ABQMState N ↦ ∫ y, (countW y.2 : ℝ) ∂abqmKernel p Δt_D (ω k)) B₁ P := by
    refine (Integrable.of_bound ?_ (N : ℝ) (ae_of_all _ fun ω ↦ ?_)).integrableOn
    · have hm : StronglyMeasurable
          (fun s : ABQMState N ↦ ∫ y, (countW y.2 : ℝ) ∂abqmKernel p Δt_D s) :=
        StronglyMeasurable.integral_kernel_prod_left
          (f := fun (y _ : ABQMState N) ↦ (countW y.2 : ℝ))
          (hmeas_count.comp measurable_fst).stronglyMeasurable
      exact (hm.measurable.comp (measurable_pi_apply k)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      have hle1 : ∫ y, (countW y.2 : ℝ) ∂abqmKernel p Δt_D (ω k) ≤ (N : ℝ) := by
        have h1 : Integrable (fun y : ABQMState N ↦ (countW y.2 : ℝ)) (abqmKernel p Δt_D (ω k)) :=
          Integrable.of_bound hmeas_count.aestronglyMeasurable
            (N : ℝ) (ae_of_all _ fun y ↦ by
              rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast countW_le y.2)
        have hbd : ∫ y, (countW y.2 : ℝ) ∂abqmKernel p Δt_D (ω k) ≤
            ∫ _ : ABQMState N, (N : ℝ) ∂abqmKernel p Δt_D (ω k) :=
          integral_mono h1 (integrable_const _) fun y ↦ by exact_mod_cast countW_le y.2
        simpa [integral_const, measure_univ] using hbd
      have h0 : 0 ≤ ∫ y, (countW y.2 : ℝ) ∂abqmKernel p Δt_D (ω k) :=
        integral_nonneg fun y ↦ Nat.cast_nonneg _
      rwa [abs_of_nonneg h0]
  have hae_drift :
      (fun ω : ℕ → ABQMState N ↦
        (∫ y, (countW y.2 : ℝ) ∂abqmKernel p Δt_D (ω k)) + ζ * ((k + 1 : ℕ) : ℝ))
      ≤ᵐ[P.restrict B₁]
      fun ω : ℕ → ABQMState N ↦ (countW (ω k).2 : ℝ) + ζ * (k : ℝ) := by
    have hbox := markovChainLaw_ae_mem_opinionBox p Δt_D hinv hΔt hs₀
    have hj := hjoin k
    rw [Filter.EventuallyLE, ae_restrict_iff' hB₁]
    filter_upwards [hbox, hj] with ω hω_box hω_join hω_B₁
    have hnotW : (ω k).2 ∉ {ℓ : Fin N → QueueLoc | countW ℓ = 0} := by
      have h := notMem_of_lt_hittingAfter hω_B₁.2 (Nat.zero_le k)
      simpa [waitPoolEmptySet] using h
    have hpos : 0 < countW (ω k).2 := Nat.pos_of_ne_zero hnotW
    obtain ⟨i₀, hi₀_W, hi₀_lb⟩ := hω_join hpos
    have hi₀_box : |abqmNextOpinion p Δt_D (ω k) i₀| ≤ 1 := by
      simpa [abqmNextOpinion_def] using
        abs_nodFlow_le_one p (queueImbalance (ω k).2 : ℝ) (hinv (ω k).2) (hω_box k) hΔt i₀
    have hi₀_clamp : ζ ≤ clampProb (abqmNextOpinion p Δt_D (ω k) i₀) := by
      rwa [clampProb_eq_abs hi₀_box]
    have hsum_ge : ζ ≤ ∑ i ∈ Finset.univ.filter (fun j ↦ (ω k).2 j = .W),
        clampProb (abqmNextOpinion p Δt_D (ω k) i) :=
      hi₀_clamp.trans (Finset.single_le_sum (fun j _ ↦ clampProb_nonneg _)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀_W⟩))
    have hker_sub : ∫ y, ((countW y.2 : ℝ) - (countW (ω k).2 : ℝ)) ∂abqmKernel p Δt_D (ω k) =
        -∑ i ∈ Finset.univ.filter (fun j ↦ (ω k).2 j = .W),
          clampProb (abqmNextOpinion p Δt_D (ω k) i) :=
      integral_abqmKernel_countW_sub p Δt_D (ω k)
    have hker_int : Integrable (fun y : ABQMState N ↦ (countW y.2 : ℝ)) (abqmKernel p Δt_D (ω k)) :=
      Integrable.of_bound hmeas_count.aestronglyMeasurable
        (N : ℝ) (ae_of_all _ fun y ↦ by
          rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast countW_le y.2)
    have hsub_eq : ∫ y, ((countW y.2 : ℝ) - (countW (ω k).2 : ℝ)) ∂abqmKernel p Δt_D (ω k) =
        (∫ y, (countW y.2 : ℝ) ∂abqmKernel p Δt_D (ω k)) - (countW (ω k).2 : ℝ) := by
      rw [integral_sub hker_int (integrable_const _), integral_const, smul_eq_mul,
        show (abqmKernel p Δt_D (ω k)).real Set.univ = 1 by simp [Measure.real, measure_univ],
        one_mul]
    rw [hsub_eq] at hker_sub
    have hstep : (∫ y, (countW y.2 : ℝ) ∂abqmKernel p Δt_D (ω k)) + ζ ≤ (countW (ω k).2 : ℝ) := by
      linarith
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    linarith
  have hB₁_le : ∫ ω in B₁, waitPoolDriftProcess N ζ (k + 1) ω ∂P ≤
      ∫ ω in B₁, waitPoolDriftProcess N ζ k ω ∂P := by
    rw [hB₁_next, hB₁_cur,
      integral_add hint_succ (integrable_const _).integrableOn, hmarkov,
      ← integral_add hint_ker (integrable_const _).integrableOn]
    exact integral_mono_ae (hint_ker.add (integrable_const _).integrableOn)
      (hint_cur.add (integrable_const _).integrableOn) hae_drift
  rw [hsplit₁, hsplit₂, heq₂]
  linarith

/-- `ℝ≥0∞`-valued waiting-pool drift expectation bound $\mathbb{E}[\tau_W] \le N / \zeta$
from Part 1 of Theorem 1. -/
theorem lintegral_waitPoolClearTime_ennreal_le (p : NODParams N) (Δt_D : ℝ) (s₀ : ABQMState N)
    {ζ : ℝ} (hζ : 0 < ζ)
    (hinv : ∀ ℓ : Fin N → QueueLoc, IsBoxInvariantFor p (queueImbalance ℓ : ℝ))
    (hΔt : 0 ≤ Δt_D) (hs₀ : s₀ ∈ abqmOpinionBox N)
    (hjoin : ∀ k : ℕ, ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), 0 < countW (ω k).2 →
      ∃ i : Fin N, (ω k).2 i = .W ∧ ζ ≤ |abqmNextOpinion p Δt_D (ω k) i|) :
    ∫⁻ ω, (waitPoolClearTime N ω : ℝ≥0∞) ∂(abqmChainLaw p Δt_D s₀) ≤
      ENNReal.ofReal ((N : ℝ) / ζ) := by
  let P := abqmChainLaw p Δt_D s₀
  let Y : ℕ → (ℕ → ABQMState N) → ℝ := fun k ω ↦
    waitPoolDriftProcess N ζ k ω - ζ * (k : ℝ)
  have hM : Supermartingale (fun k ω ↦ Y k ω + ζ * (k : ℝ))
      (Filtration.piLE (ι := ℕ) (X := fun _ ↦ ABQMState N)) P := by
    have hsm := supermartingale_waitPoolDriftProcess p Δt_D s₀ ζ hinv hΔt hs₀ hjoin
    simpa [Y, sub_add_cancel] using hsm
  have hY : ∀ n : ℕ, 0 ≤ᵐ[P]
      stoppedValue Y (fun ω ↦ (minStoppingTime (waitPoolClearTime N) n ω : ℕ∞)) := by
    intro n
    refine ae_of_all P fun ω ↦ ?_
    let m : ℕ := minStoppingTime (waitPoolClearTime N) n ω
    have hm_le : (m : ℕ∞) ≤ waitPoolClearTime N ω := by
      rw [coe_minStoppingTime]
      exact min_le_left _ _
    have hm_self : minStoppingTime (waitPoolClearTime N) m ω = m :=
      minStoppingTime_of_ge hm_le
    change 0 ≤ Y m ω
    dsimp only [Y]
    rw [waitPoolDriftProcess_def, hm_self, add_sub_cancel_right]
    exact Nat.cast_nonneg _
  have hle := hM.lintegral_stoppingTime_le hζ (isStoppingTime_waitPoolClearTime N) hY
  have hY0 : ∫ ω, Y 0 ω ∂P ≤ (N : ℝ) := by
    have hpt : ∀ ω, Y 0 ω ≤ (N : ℝ) := fun ω ↦ by
      dsimp only [Y]
      rw [waitPoolDriftProcess_def, minStoppingTime_zero, Nat.cast_zero, mul_zero,
        add_zero, sub_zero]
      exact_mod_cast countW_le (ω 0).2
    have hintY0 : Integrable (Y 0) P :=
      (integrable_waitPoolDriftProcess p Δt_D s₀ ζ 0).sub (integrable_const _)
    have hbd := integral_mono hintY0 (integrable_const (N : ℝ)) hpt
    simpa [integral_const, measure_univ] using hbd
  refine hle.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hY0 (inv_nonneg.mpr hζ.le)

/-- **Part 1 of Theorem 1**: under the wait-pool clearing drift
assumption, $\tau_W$ is almost surely finite and $\mathbb{E}[\tau_W] \le N / \zeta < \infty$. -/
theorem lintegral_waitPoolClearTime_le (p : NODParams N) (Δt_D : ℝ) (s₀ : ABQMState N)
    {ζ : ℝ} (hζ : 0 < ζ)
    (hinv : ∀ ℓ : Fin N → QueueLoc, IsBoxInvariantFor p (queueImbalance ℓ : ℝ))
    (hΔt : 0 ≤ Δt_D) (hs₀ : s₀ ∈ abqmOpinionBox N)
    (hjoin : ∀ k : ℕ, ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), 0 < countW (ω k).2 →
      ∃ i : Fin N, (ω k).2 i = .W ∧ ζ ≤ |abqmNextOpinion p Δt_D (ω k) i|) :
    (∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), waitPoolClearTime N ω < ⊤) ∧
      (∫⁻ ω, (waitPoolClearTime N ω : ℝ≥0∞) ∂(abqmChainLaw p Δt_D s₀) ≠ ⊤) ∧
      (∫⁻ ω, (waitPoolClearTime N ω : ℝ≥0∞) ∂(abqmChainLaw p Δt_D s₀)).toReal ≤
        (N : ℝ) / ζ := by
  have henn := lintegral_waitPoolClearTime_ennreal_le p Δt_D s₀ hζ hinv hΔt hs₀ hjoin
  have hne : ∫⁻ ω, (waitPoolClearTime N ω : ℝ≥0∞) ∂(abqmChainLaw p Δt_D s₀) ≠ ⊤ :=
    (henn.trans_lt ENNReal.ofReal_lt_top).ne
  have hae : ∀ᵐ ω ∂(abqmChainLaw p Δt_D s₀), waitPoolClearTime N ω < ⊤ := by
    have hmeas := measurable_toENNReal_stoppingTime (isStoppingTime_waitPoolClearTime N)
    filter_upwards [ae_lt_top hmeas hne] with ω hω
    exact ENat.toENNReal_lt_top.mp hω
  refine ⟨hae, hne, ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top henn
  rwa [ENNReal.toReal_ofReal (div_nonneg (Nat.cast_nonneg N) hζ.le)] at hreal

end WaitPoolDrift

/-! ### Part 2: Uniform One-Step Nash Hitting Probability Bound $p_{\mathcal{N}}$ -/

section OneStepNashBound

variable {N : ℕ}

private noncomputable def nashHitInnerProb (q : ℕ) (hq : 1 ≤ q) (β ψ : ℝ) : ℝ :=
  (Finset.Icc 1 q).inf' (Finset.nonempty_Icc.mpr hq) fun s ↦
    (Nat.choose q s : ℝ) * β ^ s * (1 - ψ) ^ (q - s)

private lemma nashHitInnerProb_def (q : ℕ) (hq : 1 ≤ q) (β ψ : ℝ) :
    nashHitInnerProb q hq β ψ =
      (Finset.Icc 1 q).inf' (Finset.nonempty_Icc.mpr hq) fun s ↦
        (Nat.choose q s : ℝ) * β ^ s * (1 - ψ) ^ (q - s) := rfl

/-- Uniform one-step Nash hitting probability lower bound
$p_{\mathcal{N}} := \min_{1 \le q \le N} \min_{1 \le s \le q} \binom{q}{s} \beta^s
(1 - \psi)^{q - s}$ from Equation (13) of Theorem 1 (`conference_101719.tex:274`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def nashHitMinProb (N : ℕ) (hN : 1 ≤ N) (β ψ : ℝ) : ℝ :=
  (Finset.Icc 1 N).attach.inf'
    (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Icc.mpr hN))
    fun q ↦ (Finset.Icc 1 q.1).inf' (Finset.nonempty_Icc.mpr (Finset.mem_Icc.mp q.2).1) fun s ↦
      (Nat.choose q.1 s : ℝ) * β ^ s * (1 - ψ) ^ (q.1 - s)

theorem nashHitMinProb_def (N : ℕ) (hN : 1 ≤ N) (β ψ : ℝ) :
    nashHitMinProb N hN β ψ =
      (Finset.Icc 1 N).attach.inf'
        (Finset.attach_nonempty_iff.mpr (Finset.nonempty_Icc.mpr hN))
        fun q ↦ (Finset.Icc 1 q.1).inf' (Finset.nonempty_Icc.mpr (Finset.mem_Icc.mp q.2).1)
          fun s ↦ (Nat.choose q.1 s : ℝ) * β ^ s * (1 - ψ) ^ (q.1 - s) := rfl

lemma nashHitMinProb_le {N : ℕ} (hN : 1 ≤ N) {β ψ : ℝ} {q s : ℕ}
    (hq1 : 1 ≤ q) (hqN : q ≤ N) (hs1 : 1 ≤ s) (hsq : s ≤ q) :
    nashHitMinProb N hN β ψ ≤ (Nat.choose q s : ℝ) * β ^ s * (1 - ψ) ^ (q - s) := by
  have hmem_q : (⟨q, Finset.mem_Icc.mpr ⟨hq1, hqN⟩⟩ : {x // x ∈ Finset.Icc 1 N}) ∈
      (Finset.Icc 1 N).attach := Finset.mem_attach _ _
  have h1 : nashHitMinProb N hN β ψ ≤
      (Finset.Icc 1 q).inf' (Finset.nonempty_Icc.mpr hq1) fun k ↦
        (Nat.choose q k : ℝ) * β ^ k * (1 - ψ) ^ (q - k) := by
    rw [nashHitMinProb_def]
    exact Finset.inf'_le
      (fun q' : {x // x ∈ Finset.Icc 1 N} ↦
        (Finset.Icc 1 q'.1).inf' (Finset.nonempty_Icc.mpr (Finset.mem_Icc.mp q'.2).1) fun k ↦
          (Nat.choose q'.1 k : ℝ) * β ^ k * (1 - ψ) ^ (q'.1 - k))
      hmem_q
  have h2 :
      (Finset.Icc 1 q).inf' (Finset.nonempty_Icc.mpr hq1)
          (fun k ↦ (Nat.choose q k : ℝ) * β ^ k * (1 - ψ) ^ (q - k)) ≤
        (Nat.choose q s : ℝ) * β ^ s * (1 - ψ) ^ (q - s) :=
    Finset.inf'_le (fun k ↦ (Nat.choose q k : ℝ) * β ^ k * (1 - ψ) ^ (q - k))
      (Finset.mem_Icc.mpr ⟨hs1, hsq⟩)
  exact h1.trans h2

/-- Positivity $p_{\mathcal{N}} > 0$ whenever $\beta > 0$ and $\psi < 1$. -/
theorem nashHitMinProb_pos {N : ℕ} (hN : 1 ≤ N) {β ψ : ℝ} (hβ : 0 < β) (hψ : ψ < 1) :
    0 < nashHitMinProb N hN β ψ := by
  rw [nashHitMinProb_def, Finset.lt_inf'_iff]
  intro q _
  rw [Finset.lt_inf'_iff]
  intro s hs
  have hsq : s ≤ q.1 := (Finset.mem_Icc.mp hs).2
  have hch : (0 : ℝ) < (Nat.choose q.1 s : ℝ) := by
    exact_mod_cast Nat.choose_pos hsq
  have h1ψ : 0 < 1 - ψ := sub_pos.mpr hψ
  positivity

/-- Upper bound $p_{\mathcal{N}} \le 1$ whenever $\beta \le 1$. -/
theorem nashHitMinProb_le_one {N : ℕ} (hN : 1 ≤ N) {β ψ : ℝ} (hβ1 : β ≤ 1) :
    nashHitMinProb N hN β ψ ≤ 1 := by
  have hle := nashHitMinProb_le hN (β := β) (ψ := ψ) (q := 1) (s := 1) le_rfl hN le_rfl le_rfl
  simp only [Nat.choose_self, Nat.cast_one, pow_one, tsub_self, pow_zero, one_mul, mul_one] at hle
  exact hle.trans hβ1

private lemma countA_update_from_Finset {ℓ : Fin N → QueueLoc}
    {Qmaj S : Finset (Fin N)} (hQ_A : ∀ i, i ∈ Qmaj ↔ ℓ i = .A) (hS : S ⊆ Qmaj) :
    let ℓ' : Fin N → QueueLoc := fun i ↦ if i ∈ S then .B else ℓ i
    countW ℓ' = countW ℓ ∧ countA ℓ' + S.card = countA ℓ ∧ countB ℓ' = countB ℓ + S.card := by
  classical
  intro ℓ'
  have hW_eq : (Finset.univ.filter fun i ↦ ℓ' i = .W) = Finset.univ.filter fun i ↦ ℓ i = .W := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ℓ']
    by_cases hiS : i ∈ S
    · have hiA : ℓ i = .A := (hQ_A i).mp (hS hiS)
      simp [hiS, hiA]
    · simp [hiS]
  have hA_eq : Finset.univ.filter (fun i ↦ ℓ i = .A) =
      (Finset.univ.filter fun i ↦ ℓ' i = .A) ∪ S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ℓ']
    by_cases hiS : i ∈ S
    · have hiA : ℓ i = .A := (hQ_A i).mp (hS hiS)
      simp [hiS, hiA]
    · simp [hiS]
  have hA_disj : Disjoint (Finset.univ.filter fun i ↦ ℓ' i = .A) S := by
    rw [Finset.disjoint_left]
    intro i hi hiS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ℓ', hiS, ↓reduceIte] at hi
    exact absurd hi (by decide)
  have hB_eq : Finset.univ.filter (fun i ↦ ℓ' i = .B) =
      (Finset.univ.filter fun i ↦ ℓ i = .B) ∪ S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ℓ']
    by_cases hiS : i ∈ S <;> simp [hiS]
  have hB_disj : Disjoint (Finset.univ.filter fun i ↦ ℓ i = .B) S := by
    rw [Finset.disjoint_left]
    intro i hi hiS
    have hiA : ℓ i = .A := (hQ_A i).mp (hS hiS)
    have hiB : ℓ i = .B := (Finset.mem_filter.mp hi).2
    rw [hiA] at hiB
    exact absurd hiB (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [countW_def, countW_def, hW_eq]
  · rw [countA_def, countA_def, hA_eq, Finset.card_union_of_disjoint hA_disj]
  · rw [countB_def, countB_def, hB_eq, Finset.card_union_of_disjoint hB_disj]

private lemma countB_update_from_Finset {ℓ : Fin N → QueueLoc}
    {Qmaj S : Finset (Fin N)} (hQ_B : ∀ i, i ∈ Qmaj ↔ ℓ i = .B) (hS : S ⊆ Qmaj) :
    let ℓ' : Fin N → QueueLoc := fun i ↦ if i ∈ S then .A else ℓ i
    countW ℓ' = countW ℓ ∧ countB ℓ' + S.card = countB ℓ ∧ countA ℓ' = countA ℓ + S.card := by
  classical
  intro ℓ'
  have hW_eq : (Finset.univ.filter fun i ↦ ℓ' i = .W) = Finset.univ.filter fun i ↦ ℓ i = .W := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ℓ']
    by_cases hiS : i ∈ S
    · have hiB : ℓ i = .B := (hQ_B i).mp (hS hiS)
      simp [hiS, hiB]
    · simp [hiS]
  have hB_eq : Finset.univ.filter (fun i ↦ ℓ i = .B) =
      (Finset.univ.filter fun i ↦ ℓ' i = .B) ∪ S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ℓ']
    by_cases hiS : i ∈ S
    · have hiB : ℓ i = .B := (hQ_B i).mp (hS hiS)
      simp [hiS, hiB]
    · simp [hiS]
  have hB_disj : Disjoint (Finset.univ.filter fun i ↦ ℓ' i = .B) S := by
    rw [Finset.disjoint_left]
    intro i hi hiS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ℓ', hiS, ↓reduceIte] at hi
    exact absurd hi (by decide)
  have hA_eq : Finset.univ.filter (fun i ↦ ℓ' i = .A) =
      (Finset.univ.filter fun i ↦ ℓ i = .A) ∪ S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, ℓ']
    by_cases hiS : i ∈ S <;> simp [hiS]
  have hA_disj : Disjoint (Finset.univ.filter fun i ↦ ℓ i = .A) S := by
    rw [Finset.disjoint_left]
    intro i hi hiS
    have hiB : ℓ i = .B := (hQ_B i).mp (hS hiS)
    have hiA : ℓ i = .A := (Finset.mem_filter.mp hi).2
    rw [hiB] at hiA
    exact absurd hiA (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [countW_def, countW_def, hW_eq]
  · rw [countB_def, countB_def, hB_eq, Finset.card_union_of_disjoint hB_disj]
  · rw [countA_def, countA_def, hA_eq, Finset.card_union_of_disjoint hA_disj]

/-- **Part 2 of Theorem 1**: whenever $s \in \mathcal{S}$, $n_W(s)
= 0$, $s.\boldsymbol{\ell} \notin \mathcal{N}$, Lemma 2's conditions hold (giving uniform opinion
bound $\beta \in (0, 1)$), and every agent in the more expensive queue has $|z'_i| \le \psi \in (0,
1)$, the one-step Markov kernel hits $\mathcal{N}$ with probability at least $p_{\mathcal{N}}$. -/
theorem abqmKernel_inNashBand_ge (p : NODParams N) (hN_pos : 0 < N)
    (Δt_D : ℝ) (s : ABQMState N) (hs : s ∈ abqmOpinionBox N)
    (hW : countW s.2 = 0) (hnotN : ¬ inNashBand s.2)
    (hlam : ∀ i, 0 < p.damping i) (hinv : IsBoxInvariantFor p (queueImbalance s.2 : ℝ))
    (hω : ∀ i, 0 ≤ p.selfWeight i) (hK : 0 ≤ p.attnGain)
    (hα : ∀ i, 0 ≤ p.socialWeight i) (hγ : ∀ i, 0 ≤ p.envWeight i)
    {mBar ψ : ℝ} (hm : 0 < mBar)
    (hsuff : ∀ i, p.selfWeight i * (|p.basalAttn i| + p.attnGain) +
      p.socialWeight i * matrixLinftyNorm p.adj + mBar ≤ p.envWeight i * 2)
    (hdt : ∀ i, (1 / p.damping i) *
      Real.log ((p.damping i + Real.tanh mBar) / Real.tanh mBar) < Δt_D)
    (hψ_nn : 0 ≤ ψ) (hψ_lt : ψ < 1)
    (hupper : ∀ i,
      (if 0 < queueImbalance s.2 then s.2 i = .A else s.2 i = .B) →
        |abqmNextOpinion p Δt_D s i| ≤ ψ) :
    ENNReal.ofReal (nashHitMinProb N hN_pos (uniformOpinionLowerBound p hN_pos mBar Δt_D) ψ) ≤
      abqmKernel p Δt_D s (nashBandStateSet N) := by
  classical
  let β := uniformOpinionLowerBound p hN_pos mBar Δt_D
  let σ := cheaperQueueDirection s.2
  have hβ_props :=
    opinion_abs_ge_uniformLowerBound hN_pos hW hnotN hlam hinv hω hK hα hγ hm hsuff hdt hs
  have hβ_pos : 0 < β := hβ_props.1
  have hβ_lt : β < 1 := hβ_props.2.1
  have hdt_pos : 0 < Δt_D := by
    have : Nonempty (Fin N) := Fin.pos_iff_nonempty.mp hN_pos
    let i₀ : Fin N := Classical.arbitrary (Fin N)
    have hlam₀ : 0 < p.damping i₀ := hlam i₀
    have hν : 0 < Real.tanh mBar := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr hm) (Real.cosh_pos _)
    have hlog : 0 < Real.log ((p.damping i₀ + Real.tanh mBar) / Real.tanh mBar) :=
      Real.log_pos (by rw [one_lt_div hν]; linarith)
    exact lt_trans (mul_pos (one_div_pos.mpr hlam₀) hlog) (hdt i₀)
  have hz'_box : ∀ i, |abqmNextOpinion p Δt_D s i| ≤ 1 := fun i ↦ by
    simpa [abqmNextOpinion_def] using
      abs_nodFlow_le_one p (queueImbalance s.2 : ℝ) hinv hs hdt_pos.le i
  have hσz' : ∀ i, β ≤ σ * abqmNextOpinion p Δt_D s i := fun i ↦
    (hβ_props.2.2 i).1
  have hsum_AB : countA s.2 + countB s.2 = N := by
    have h := countW_add_countA_add_countB s.2
    omega
  have himb2 : 2 ≤ |queueImbalance s.2| :=
    two_le_abs_queueImbalance_of_countW_eq_zero_not_inNashBand hW hnotN
  let Qmaj : Finset (Fin N) :=
    if 0 < queueImbalance s.2 then Finset.univ.filter fun i ↦ s.2 i = .A
    else Finset.univ.filter fun i ↦ s.2 i = .B
  let Qmin : Finset (Fin N) :=
    if 0 < queueImbalance s.2 then Finset.univ.filter fun i ↦ s.2 i = .B
    else Finset.univ.filter fun i ↦ s.2 i = .A
  let minLoc : QueueLoc := if 0 < queueImbalance s.2 then .B else .A
  have hQ_disj : Disjoint Qmaj Qmin := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    dsimp only [Qmaj, Qmin] at hi1 hi2
    split_ifs at hi1 hi2 <;>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2 <;>
      rw [hi1] at hi2 <;> exact absurd hi2 (by decide)
  have hQ_union : Qmaj ∪ Qmin = Finset.univ := by
    ext i
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, Qmaj, Qmin]
    have hnotW : s.2 i ≠ .W := fun hWi ↦ by
      have : 0 < countW s.2 := by
        rw [countW_def, Finset.card_pos]
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hWi⟩⟩
      omega
    cases hsi : s.2 i
    · exact absurd hsi hnotW
    · split_ifs <;> simp [hsi]
    · split_ifs <;> simp [hsi]
  have himb_eq : queueImbalance s.2 = (countA s.2 : ℤ) - (countB s.2 : ℤ) := queueImbalance_def s.2
  have hQ_card : Qmaj.card > Qmin.card + 1 := by
    dsimp only [Qmaj, Qmin]
    have himb_cases : 2 ≤ (countA s.2 : ℤ) - (countB s.2 : ℤ) ∨
        (countA s.2 : ℤ) - (countB s.2 : ℤ) ≤ -2 := by
      have hlt : (1 : ℤ) < |queueImbalance s.2| := by omega
      rw [himb_eq, lt_abs] at hlt
      rcases hlt with h | h <;> [left; right] <;> omega
    split_ifs with hpos
    · rw [← countA_def, ← countB_def]
      rcases himb_cases with h | h <;> omega
    · rw [← countB_def, ← countA_def]
      rcases himb_cases with h | h <;> omega
  have hq1 : 1 ≤ Qmaj.card := by omega
  have hqN : Qmaj.card ≤ N := by
    simpa using Finset.card_le_univ Qmaj
  let s_sw : ℕ := (Qmaj.card - Qmin.card) / 2
  have hs_sw1 : 1 ≤ s_sw := by
    dsimp only [s_sw]; omega
  have hs_sw_q : s_sw ≤ Qmaj.card := by
    dsimp only [s_sw]; omega
  let targetOf : Finset (Fin N) → (Fin N → QueueLoc) := fun S i ↦
    if i ∈ S then minLoc else s.2 i
  have htarget_inj : ∀ S₁ ∈ Qmaj.powersetCard s_sw, ∀ S₂ ∈ Qmaj.powersetCard s_sw,
      targetOf S₁ = targetOf S₂ → S₁ = S₂ := by
    intro S₁ hS₁ S₂ hS₂ heq
    have hS₁_sub : S₁ ⊆ Qmaj := (Finset.mem_powersetCard.mp hS₁).1
    have hS₂_sub : S₂ ⊆ Qmaj := (Finset.mem_powersetCard.mp hS₂).1
    ext i
    have hi_eq := congrFun heq i
    dsimp only [targetOf] at hi_eq
    by_cases h1 : i ∈ S₁ <;> by_cases h2 : i ∈ S₂
    · exact iff_of_true h1 h2
    · exfalso
      have himaj : i ∈ Qmaj := hS₁_sub h1
      dsimp only [Qmaj, minLoc] at himaj hi_eq
      split_ifs at himaj hi_eq <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at himaj <;>
        rw [himaj] at hi_eq <;> exact absurd hi_eq (by decide)
    · exfalso
      have himaj : i ∈ Qmaj := hS₂_sub h2
      dsimp only [Qmaj, minLoc] at himaj hi_eq
      split_ifs at himaj hi_eq <;>
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at himaj <;>
        rw [himaj] at hi_eq <;> exact absurd hi_eq (by decide)
    · exact iff_of_false h1 h2
  have htarget_nash : ∀ S ∈ Qmaj.powersetCard s_sw, inNashBand (targetOf S) := by
    intro S hS
    have hS_sub : S ⊆ Qmaj := (Finset.mem_powersetCard.mp hS).1
    have hS_card : S.card = s_sw := (Finset.mem_powersetCard.mp hS).2
    by_cases hpos : 0 < queueImbalance s.2
    · have hQA : ∀ i, i ∈ Qmaj ↔ s.2 i = .A := by
        intro i; simp [Qmaj, hpos]
      have hc := countA_update_from_Finset hQA hS_sub
      have hℓeq : targetOf S = fun i ↦ if i ∈ S then .B else s.2 i := by
        ext i; simp [targetOf, minLoc, hpos]
      rw [hℓeq]
      have hcW : countW (fun i ↦ if i ∈ S then .B else s.2 i) = 0 := by omega
      refine ⟨hcW, (abs_queueImbalance_le_nashImbalanceBound_iff hcW).mpr ?_⟩
      rw [queueImbalance_def, abs_le]
      have hQm_A : Qmaj.card = countA s.2 := by simp [Qmaj, hpos, countA_def]
      have hQn_B : Qmin.card = countB s.2 := by simp [Qmin, hpos, countB_def]
      have hs_sw_eq : s_sw = (countA s.2 - countB s.2) / 2 := by
        dsimp only [s_sw]; rw [hQm_A, hQn_B]
      omega
    · have hQB : ∀ i, i ∈ Qmaj ↔ s.2 i = .B := by
        intro i; simp [Qmaj, hpos]
      have hc := countB_update_from_Finset hQB hS_sub
      have hℓeq : targetOf S = fun i ↦ if i ∈ S then .A else s.2 i := by
        ext i; simp [targetOf, minLoc, hpos]
      rw [hℓeq]
      have hcW : countW (fun i ↦ if i ∈ S then .A else s.2 i) = 0 := by omega
      refine ⟨hcW, (abs_queueImbalance_le_nashImbalanceBound_iff hcW).mpr ?_⟩
      rw [queueImbalance_def, abs_le]
      have hQm_B : Qmaj.card = countB s.2 := by simp [Qmaj, hpos, countB_def]
      have hQn_A : Qmin.card = countA s.2 := by simp [Qmin, hpos, countA_def]
      have hs_sw_eq : s_sw = (countB s.2 - countA s.2) / 2 := by
        dsimp only [s_sw]; rw [hQm_B, hQn_A]
      omega
  have hσ_sgn : if 0 < queueImbalance s.2 then σ = -1 else σ = 1 := by
    dsimp only [σ]
    rw [cheaperQueueDirection_def]
    split_ifs with hpos
    · have hcast : (0 : ℝ) < (queueImbalance s.2 : ℝ) := by exact_mod_cast hpos
      rw [Real.sign_of_pos hcast]
    · have hneg : queueImbalance s.2 < 0 := by
        rcases lt_trichotomy (queueImbalance s.2) 0 with hlt | heq | hgt
        · exact hlt
        · rw [heq] at himb2; norm_num at himb2
        · exact absurd hgt hpos
      have hcast : (queueImbalance s.2 : ℝ) < 0 := by exact_mod_cast hneg
      rw [Real.sign_of_neg hcast]; norm_num
  have hwt_min : ∀ i ∈ Qmin,
      abqmAgentWeight (s.2 i) (s.2 i) (abqmNextOpinion p Δt_D s i) = 1 := by
    intro i hi
    by_cases hpos : 0 < queueImbalance s.2
    · have hiB : s.2 i = .B := by simpa [Qmin, hpos] using hi
      have hσ_m1 : σ = -1 := by simpa [hpos] using hσ_sgn
      have hz'_neg : abqmNextOpinion p Δt_D s i < 0 := by
        have hle := hσz' i
        rw [hσ_m1] at hle
        linarith
      rw [hiB, abqmAgentWeight_B_B]
      simp [not_lt.mpr hz'_neg.le]
    · have hiA : s.2 i = .A := by simpa [Qmin, hpos] using hi
      have hσ_1 : σ = 1 := by simpa [hpos] using hσ_sgn
      have hz'_pos : 0 < abqmNextOpinion p Δt_D s i := by
        have hle := hσz' i
        rw [hσ_1, one_mul] at hle
        linarith
      rw [hiA, abqmAgentWeight_A_A]
      simp [not_lt.mpr hz'_pos.le]
  have hwt_sw : ∀ i ∈ Qmaj,
      β ≤ abqmAgentWeight (s.2 i) minLoc (abqmNextOpinion p Δt_D s i) := by
    intro i hi
    by_cases hpos : 0 < queueImbalance s.2
    · have hiA : s.2 i = .A := by simpa [Qmaj, hpos] using hi
      have hminB : minLoc = .B := by simp [minLoc, hpos]
      have hσ_m1 : σ = -1 := by simpa [hpos] using hσ_sgn
      have hz'_neg : abqmNextOpinion p Δt_D s i < 0 := by
        have hle := hσz' i
        rw [hσ_m1] at hle
        linarith
      rw [hiA, hminB, abqmAgentWeight_A_B]
      simp only [hz'_neg, ↓reduceIte, clampProb_eq_abs (hz'_box i), abs_of_neg hz'_neg]
      have hle := hσz' i
      rw [hσ_m1] at hle
      linarith
    · have hiB : s.2 i = .B := by simpa [Qmaj, hpos] using hi
      have hminA : minLoc = .A := by simp [minLoc, hpos]
      have hσ_1 : σ = 1 := by simpa [hpos] using hσ_sgn
      have hz'_pos : 0 < abqmNextOpinion p Δt_D s i := by
        have hle := hσz' i
        rw [hσ_1, one_mul] at hle
        linarith
      rw [hiB, hminA, abqmAgentWeight_B_A]
      simp only [hz'_pos, ↓reduceIte, clampProb_eq_abs (hz'_box i), abs_of_pos hz'_pos]
      have hle := hσz' i
      rw [hσ_1, one_mul] at hle
      exact hle
  have hwt_stay : ∀ i ∈ Qmaj,
      1 - ψ ≤ abqmAgentWeight (s.2 i) (s.2 i) (abqmNextOpinion p Δt_D s i) := by
    intro i hi
    have hup : |abqmNextOpinion p Δt_D s i| ≤ ψ := by
      apply hupper i
      by_cases hpos : 0 < queueImbalance s.2
      · simp only [hpos, ↓reduceIte]
        simpa [Qmaj, hpos] using hi
      · simp only [hpos, ↓reduceIte]
        simpa [Qmaj, hpos] using hi
    have hcl : clampProb (abqmNextOpinion p Δt_D s i) ≤ ψ := by
      rw [clampProb_eq_abs (hz'_box i)]
      exact hup
    by_cases hpos : 0 < queueImbalance s.2
    · have hiA : s.2 i = .A := by simpa [Qmaj, hpos] using hi
      rw [hiA, abqmAgentWeight_A_A]
      split_ifs <;> linarith [hψ_nn]
    · have hiB : s.2 i = .B := by simpa [Qmaj, hpos] using hi
      rw [hiB, abqmAgentWeight_B_B]
      split_ifs <;> linarith [hψ_nn]
  have hprob_set : ∀ S ∈ Qmaj.powersetCard s_sw,
      β ^ s_sw * (1 - ψ) ^ (Qmaj.card - s_sw) ≤ abqmTransitionProb p Δt_D s (targetOf S) := by
    intro S hS
    have hS_sub : S ⊆ Qmaj := (Finset.mem_powersetCard.mp hS).1
    have hS_card : S.card = s_sw := (Finset.mem_powersetCard.mp hS).2
    rw [abqmTransitionProb_def, ← hQ_union, Finset.prod_union hQ_disj]
    have hprod_min : ∏ i ∈ Qmin,
        abqmAgentWeight (s.2 i) (targetOf S i) (abqmNextOpinion p Δt_D s i) = 1 := by
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hi_notS : i ∉ S := fun hiS ↦ Finset.disjoint_left.mp hQ_disj (hS_sub hiS) hi
      simp only [targetOf, hi_notS, ↓reduceIte]
      exact hwt_min i hi
    rw [hprod_min, mul_one]
    have hQmaj_split : Qmaj = (Qmaj \ S) ∪ S := (Finset.sdiff_union_of_subset hS_sub).symm
    have hS_disj : Disjoint (Qmaj \ S) S := Finset.sdiff_disjoint
    have hprod_split :
        ∏ i ∈ Qmaj, abqmAgentWeight (s.2 i) (targetOf S i) (abqmNextOpinion p Δt_D s i) =
          (∏ i ∈ Qmaj \ S,
              abqmAgentWeight (s.2 i) (targetOf S i) (abqmNextOpinion p Δt_D s i)) *
            (∏ i ∈ S, abqmAgentWeight (s.2 i) (targetOf S i) (abqmNextOpinion p Δt_D s i)) := by
      conv_lhs => rw [hQmaj_split]
      exact Finset.prod_union hS_disj
    rw [hprod_split]
    have hprod_S : β ^ s_sw ≤
        ∏ i ∈ S, abqmAgentWeight (s.2 i) (targetOf S i) (abqmNextOpinion p Δt_D s i) := by
      calc
        β ^ s_sw = ∏ _i ∈ S, β := by rw [Finset.prod_const, hS_card]
        _ ≤ ∏ i ∈ S, abqmAgentWeight (s.2 i) (targetOf S i) (abqmNextOpinion p Δt_D s i) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ hβ_pos.le) fun i hi ↦ ?_
          simp only [targetOf, hi, ↓reduceIte]
          exact hwt_sw i (hS_sub hi)
    have hprod_stay : (1 - ψ) ^ (Qmaj.card - s_sw) ≤
        ∏ i ∈ Qmaj \ S, abqmAgentWeight (s.2 i) (targetOf S i) (abqmNextOpinion p Δt_D s i) := by
      have hcard_sdiff : (Qmaj \ S).card = Qmaj.card - s_sw := by
        rw [Finset.card_sdiff_of_subset hS_sub, hS_card]
      calc
        (1 - ψ) ^ (Qmaj.card - s_sw) = ∏ _i ∈ Qmaj \ S, (1 - ψ) := by
          rw [Finset.prod_const, hcard_sdiff]
        _ ≤ ∏ i ∈ Qmaj \ S,
              abqmAgentWeight (s.2 i) (targetOf S i) (abqmNextOpinion p Δt_D s i) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ (sub_pos.mpr hψ_lt).le) fun i hi ↦ ?_
          have hi_notS : i ∉ S := (Finset.mem_sdiff.mp hi).2
          have hi_Q : i ∈ Qmaj := (Finset.mem_sdiff.mp hi).1
          simp only [targetOf, hi_notS, ↓reduceIte]
          exact hwt_stay i hi_Q
    calc
      β ^ s_sw * (1 - ψ) ^ (Qmaj.card - s_sw)
        = (1 - ψ) ^ (Qmaj.card - s_sw) * β ^ s_sw := mul_comm _ _
      _ ≤ (∏ i ∈ Qmaj \ S, abqmAgentWeight (s.2 i) (targetOf S i) (abqmNextOpinion p Δt_D s i)) *
            (∏ i ∈ S, abqmAgentWeight (s.2 i) (targetOf S i) (abqmNextOpinion p Δt_D s i)) :=
          mul_le_mul hprod_stay hprod_S (pow_nonneg hβ_pos.le _)
            (Finset.prod_nonneg fun _ _ ↦ abqmAgentWeight_nonneg _ _ _)
  let L_sub : Finset (Fin N → QueueLoc) := (Qmaj.powersetCard s_sw).image targetOf
  have hL_nash : ∀ ℓ' ∈ L_sub, inNashBand ℓ' := by
    intro ℓ' hℓ'
    rcases Finset.mem_image.mp hℓ' with ⟨S, hS, rfl⟩
    exact htarget_nash S hS
  have hsum_img : ∑ ℓ' ∈ L_sub, abqmTransitionProb p Δt_D s ℓ' =
      ∑ S ∈ Qmaj.powersetCard s_sw, abqmTransitionProb p Δt_D s (targetOf S) :=
    Finset.sum_image htarget_inj
  have hsum_lb : (Nat.choose Qmaj.card s_sw : ℝ) * β ^ s_sw * (1 - ψ) ^ (Qmaj.card - s_sw) ≤
      ∑ ℓ' ∈ L_sub, abqmTransitionProb p Δt_D s ℓ' := by
    rw [hsum_img]
    have hconst : (Nat.choose Qmaj.card s_sw : ℝ) * β ^ s_sw * (1 - ψ) ^ (Qmaj.card - s_sw) =
        ∑ _S ∈ Qmaj.powersetCard s_sw, β ^ s_sw * (1 - ψ) ^ (Qmaj.card - s_sw) := by
      rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
      ring
    rw [hconst]
    exact Finset.sum_le_sum hprob_set
  have hpN_le : nashHitMinProb N hN_pos β ψ ≤
      (Nat.choose Qmaj.card s_sw : ℝ) * β ^ s_sw * (1 - ψ) ^ (Qmaj.card - s_sw) :=
    nashHitMinProb_le hN_pos hq1 hqN hs_sw1 hs_sw_q
  have hL_sub_set : ({s' : ABQMState N | s'.2 ∈ L_sub} : Set (ABQMState N)) ⊆
      nashBandStateSet N := fun s' hs' ↦ hL_nash s'.2 hs'
  have hmeas_le : abqmKernel p Δt_D s {s' | s'.2 ∈ L_sub} ≤
      abqmKernel p Δt_D s (nashBandStateSet N) :=
    measure_mono hL_sub_set
  have hreal_eq : abqmKernel p Δt_D s {s' | s'.2 ∈ L_sub} =
      ENNReal.ofReal ((abqmKernel p Δt_D s).real {s' | s'.2 ∈ L_sub}) := by
    rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)]
  rw [hreal_eq, abqmKernel_real_apply_snd_mem] at hmeas_le
  exact (ENNReal.ofReal_le_ofReal (hpN_le.trans hsum_lb)).trans hmeas_le

end OneStepNashBound

end Papers.arxiv_2603_27972
