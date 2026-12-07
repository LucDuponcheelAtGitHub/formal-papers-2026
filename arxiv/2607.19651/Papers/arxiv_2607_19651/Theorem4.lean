module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Penafiel, Kádmo Laxa,
   "Metastability and phase transition in a social network model with multiple opinions",
   arXiv:2607.19651v1, https://arxiv.org/abs/2607.19651v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19651.BiasedConcentration
public import Papers.arxiv_2607_19651.BiasedMetastability
public import Papers.arxiv_2607_19651.PhaseTransition
public import Papers.arxiv_2607_19651.UnbiasedConcentration
public import Papers.arxiv_2607_19651.UnbiasedMetastability

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Kernel.Composition.Power
import TauCeti.Probability.Kernel.Invariance

/-!
# Phase Transition Theorem (`Theorem 4`), Zero-Bias Equivalence, and High-Bias Remarks

This module completes the formalization of Penafiel and Laxa (`arXiv:2607.19651`) under standard
Lean axioms:
- Exact reduction of the communication-biased process at `α = 0` (`Penafiel_Laxa_arxiv.tex:1215`)
  to the unbiased process (`toUnbiasedZero`), transferring existence/uniqueness of the invariant
  measure (`theorem_1_zero`), ladder concentration and fast hitting (`theorem_2_zero_part1`,
  `theorem_2_zero_part2`), and metastability (`theorem_3_zero`).
- `theorem_3_tendsto_exp`: uniform convergence in distribution of normalized exit times to `Exp(1)`.
- `theorem_4` (Theorem 4): full two-part phase transition combining negative bias
  (`α < 0`) and non-negative subcritical bias (`0 ≤ α < 1 / (M - 1)`).
- High-bias remarks (`α > 1 / (M - 1)` and `α ≥ 1 + 1 / (M - 1)`): strictly positive pressure
  increments towards all opinions, emptiness of `biasedConsensusSet N M α o`, and dominance of
  off-opinion increments.
-/

public section

namespace Papers.arxiv_2607_19651

open Finset MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

private theorem m_sub_one_pos_t4 {M : ℕ} (hM : 2 ≤ M) : 0 < (M : ℝ) - 1 := by
  have : (2 : ℝ) ≤ M := by exact_mod_cast hM
  linarith

/-! ### Zero-bias (`α = 0`) equivalence and pathwise coupling -/

/-- For `α = 0`, the zero matrix lies in `biasedStateSpace N M 0` for all `N ≥ 1`, `M ≥ 2`. -/
theorem zero_mem_biasedStateSpace_zero_gen {N M : ℕ} [NeZero N] (hM : 2 ≤ M) :
    (0 : Matrix (Fin N) (Fin M) ℝ) ∈ biasedStateSpace N M 0 := by
  let c : Fin N → Fin M → ℕ := fun a _ ↦ a.1
  have hsum : ∀ a : Fin N, ∑ p : Fin M, c a p = M * a.1 := fun a ↦ by
    simp [c, Finset.sum_const]
  have hMne : (M : ℝ) - 1 ≠ 0 := (m_sub_one_pos_t4 hM).ne'
  refine mem_biasedStateSpace_iff.mpr ⟨c, fun a b hab ↦ ?_, ⟨0, by simp [hsum 0]⟩, fun a p ↦ ?_⟩
  · dsimp only at hab; rw [hsum a, hsum b] at hab
    exact Fin.ext ((Nat.mul_left_cancel (by omega : 0 < M)) hab)
  · simp only [Matrix.zero_apply, biasedRow_apply, gammaParam_zero, hsum a]
    simp only [c, Nat.cast_mul]; field_simp [hMne]; ring

/-- Zero matrix as an element of `BiasedState N M 0`. -/
def biasedZero (N M : ℕ) [NeZero N] (hM : 2 ≤ M) : BiasedState N M 0 :=
  ⟨0, zero_mem_biasedStateSpace_zero_gen hM⟩

@[simp, grind =]
theorem val_biasedZero (N M : ℕ) [NeZero N] (hM : 2 ≤ M) :
    (biasedZero N M hM).val = 0 := by
  unfold biasedZero; rfl

/-- At `α = 0`, `biasedStateSpace N M 0 ⊆ unbiasedStateSpace N M`. -/
theorem biasedStateSpace_zero_subset {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) :
    biasedStateSpace N M 0 ⊆ unbiasedStateSpace N M := by
  intro u hu
  rcases mem_biasedStateSpace_iff.mp hu with ⟨c, hinj, hz, hrow⟩
  have hmin : minRowNorm u = 0 :=
    biasedStateSpace_minRowNorm_eq_zero (mem_biasedStateSpace_iff.mpr ⟨c, hinj, hz, hrow⟩)
  refine mem_unbiasedStateSpace_iff.mpr ⟨fun a p ↦ ?_, hmin, fun a ↦ ?_⟩
  · refine ⟨(c a p : ℤ), (c a p : ℤ) - (∑ q : Fin M, c a q : ℕ), ?_⟩
    rw [hrow a p, biasedRow_apply, gammaParam_zero]; push_cast; ring
  · rw [Finset.sum_congr rfl fun p _ ↦ hrow a p, sum_biasedRow hM 0 (c a), mul_zero]

/-- Canonical embedding `BiasedState N M 0 → UnbiasedState N M` when `2 ≤ M`. -/
def toUnbiasedZero {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (u : BiasedState N M 0) :
    UnbiasedState N M :=
  ⟨u.val, biasedStateSpace_zero_subset hM u.mem⟩

@[simp, grind =]
theorem val_toUnbiasedZero {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (u : BiasedState N M 0) : (toUnbiasedZero hM u).val = u.val := by rfl

theorem toUnbiasedZero_injective {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) :
    Function.Injective (toUnbiasedZero (N := N) hM) := fun _ _ h ↦
  BiasedState.ext (congrArg UnbiasedState.val h)

@[simp]
theorem toUnbiasedZero_biasedZero {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) :
    toUnbiasedZero hM (biasedZero N M hM) = unbiasedZero N M := by
  ext a p; simp

theorem toUnbiasedZero_step {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (β : ℝ)
    (i : Fin N × Fin M) (u : BiasedState N M 0) :
    toUnbiasedZero hM ((biasedProcess N M hM 0 β).step i u) =
      (unbiasedProcess N M hM β).step i (toUnbiasedZero hM u) := by
  exact UnbiasedState.ext (Matrix.ext fun a p ↦ by
    have hval : (toUnbiasedZero hM u).val = u.val := rfl
    rw [val_toUnbiasedZero, biasedProcess_step, val_biasedStep,
      unbiasedProcess_step, val_unbiasedStep, hval, biasOp_zero])

theorem biasedProcess_zero_rate {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (β : ℝ)
    (u : BiasedState N M 0) (i : Fin N × Fin M) :
    (biasedProcess N M hM 0 β).rate u i =
      (unbiasedProcess N M hM β).rate (toUnbiasedZero hM u) i := by
  simp only [biasedProcess_rate, unbiasedProcess_rate, val_toUnbiasedZero]

theorem biasedLadderSet_zero_eq (N M : ℕ) [NeZero N] [NeZero M] (hM : 2 ≤ M) (o : Fin M) :
    biasedLadderSet N M 0 o = ladderSet N M o := by
  ext u; simp only [mem_biasedLadderSet_iff, mem_ladderSet_iff, gammaParam_zero]
  refine ⟨fun ⟨huS, hf, hother⟩ ↦ ⟨biasedStateSpace_zero_subset hM huS, hf, fun a p hpo ↦ ?_⟩,
      fun ⟨huS, ⟨f, hf⟩, hother⟩ ↦ ⟨?_, ⟨f, hf⟩, fun a p hpo ↦ ?_⟩⟩
  · rw [hother a p hpo]; ring
  · let c : Fin N → Fin M → ℕ := fun a q ↦ if q = o then (f a).1 else 0
    have hsum_c : ∀ a : Fin N, ∑ q : Fin M, c a q = (f a).1 := fun a ↦ by
      rw [← Finset.add_sum_erase Finset.univ _ (mem_univ o)]
      have hrest : ∑ q ∈ Finset.univ.erase o, c a q = 0 :=
        Finset.sum_eq_zero fun q hq ↦ by simp [c, Finset.ne_of_mem_erase hq]
      simp [c, hrest]
    refine mem_biasedStateSpace_iff.mpr ⟨c, fun a b hab ↦ ?_, ⟨f.symm 0, ?_⟩, fun a q ↦ ?_⟩
    · dsimp only at hab; rw [hsum_c a, hsum_c b] at hab; exact f.injective (Fin.ext hab)
    · simp [hsum_c (f.symm 0)]
    · by_cases hqo : q = o
      · subst hqo; rw [hf a, biasedRow_apply, gammaParam_zero, hsum_c a]; simp [c]; ring
      · rw [hother a q hqo, hf a, biasedRow_apply, gammaParam_zero, hsum_c a]
        simp [c, hqo]; ring
  · rw [hother a p hpo]; ring

theorem totalBiasedLadderSet_zero_eq (N M : ℕ) [NeZero N] [NeZero M] (hM : 2 ≤ M) :
    totalBiasedLadderSet N M 0 = totalLadderSet N M := by
  ext u; simp [biasedLadderSet_zero_eq N M hM]

theorem biasedConsensusSet_zero_subset (N M : ℕ) [NeZero N] [NeZero M] (hM : 2 ≤ M) (o : Fin M) :
    biasedConsensusSet N M 0 o ⊆ consensusSet N M o := fun _ hu ↦ by
  rcases mem_biasedConsensusSet_iff.mp hu with ⟨hS, hne, h1, h2⟩
  exact mem_consensusSet_iff.mpr ⟨biasedStateSpace_zero_subset hM hS, hne, h1, h2⟩

theorem otherBiasedConsensusSet_zero_eq_inter (N M : ℕ) [NeZero N] [NeZero M] (hM : 2 ≤ M)
    (o : Fin M) :
    otherBiasedConsensusSet N M 0 o = otherConsensusSet N M o ∩ biasedStateSpace N M 0 := by
  ext u; simp only [mem_otherBiasedConsensusSet_iff, Set.mem_inter_iff, mem_otherConsensusSet_iff,
    mem_biasedConsensusSet_iff, mem_consensusSet_iff]
  exact ⟨fun ⟨p, hpo, hS, hne, h1, h2⟩ ↦
      ⟨⟨p, hpo, biasedStateSpace_zero_subset hM hS, hne, h1, h2⟩, hS⟩,
    fun ⟨⟨p, hpo, _, hne, h1, h2⟩, hS⟩ ↦ ⟨p, hpo, hS, hne, h1, h2⟩⟩

private theorem ae_zero_coupling {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (β : ℝ)
    (u : BiasedState N M 0) :
    ∀ᵐ ω ∂markJumpClockMeasure (Fin N × Fin M),
      (∀ m : ℕ,
        (unbiasedProcess N M hM β).stateAtStep (toUnbiasedZero hM u) ω m =
          toUnbiasedZero hM ((biasedProcess N M hM 0 β).stateAtStep u ω m) ∧
        (unbiasedProcess N M hM β).markAtStep (toUnbiasedZero hM u) ω m =
          (biasedProcess N M hM 0 β).markAtStep u ω m ∧
        (unbiasedProcess N M hM β).holdAtStep (toUnbiasedZero hM u) ω m =
          (biasedProcess N M hM 0 β).holdAtStep u ω m ∧
        (unbiasedProcess N M hM β).jumpTime (toUnbiasedZero hM u) ω m =
          (biasedProcess N M hM 0 β).jumpTime u ω m) ∧
      (unbiasedProcess N M hM β).explosionTime (toUnbiasedZero hM u) ω = ⊤ ∧
      (biasedProcess N M hM 0 β).explosionTime u ω = ⊤ ∧
      (∀ t : ℝ, (unbiasedProcess N M hM β).processAt (toUnbiasedZero hM u) t ω =
        toUnbiasedZero hM ((biasedProcess N M hM 0 β).processAt u t ω)) := by
  let P0 := biasedProcess N M hM 0 β; let P := unbiasedProcess N M hM β
  let φ := toUnbiasedZero (N := N) hM
  have hexp0 : ∀ᵐ ω ∂markJumpClockMeasure (Fin N × Fin M), P0.explosionTime u ω = ⊤ :=
    biased_ae_explosionTime_eq_top hM (div_pos zero_lt_one (m_sub_one_pos_t4 hM)) β u
  filter_upwards [P0.ae_scaledClock_stateAtStep_injective u, P0.ae_holdAtStep_pos u, hexp0] with
    ω hinj hpos hexp
  have hscaled : ∀ (s : BiasedState N M 0) (w : Fin N × Fin M → ℝ) (i : Fin N × Fin M),
      P.scaledClock (φ s) w i = P0.scaledClock s w i := fun s w i ↦ by
    rw [MarkJumpProcess.scaledClock_apply, MarkJumpProcess.scaledClock_apply,
      biasedProcess_zero_rate]
  have hhold : ∀ (s : BiasedState N M 0) (w : Fin N × Fin M → ℝ),
      P.stepHold (φ s) w = P0.stepHold s w := fun s w ↦ by
    rw [MarkJumpProcess.stepHold_apply, MarkJumpProcess.stepHold_apply]
    simp_rw [hscaled]
  have hstep : ∀ m : ℕ, P.stateAtStep (φ u) ω m = φ (P0.stateAtStep u ω m) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [P.stateAtStep_succ, P0.stateAtStep_succ, ih]
      dsimp only [P, P0, φ]
      rw [toUnbiasedZero_step hM β]
      congr 1
      refine P.stepMark_eq_of_lt _ _ fun j hj ↦ ?_
      rw [hscaled, hscaled, P0.scaledClock_stepMark]
      exact lt_of_le_of_ne (P0.stepHold_le_scaledClock _ _ j) fun heq ↦
        hj ((hinj m) (P0.scaledClock_stepMark _ _ ▸ heq)).symm
  have hmark : ∀ m : ℕ, P.markAtStep (φ u) ω m = P0.markAtStep u ω m := fun m ↦ by
    rw [P.markAtStep_apply, P0.markAtStep_apply, hstep m]
    refine P.stepMark_eq_of_lt _ _ fun j hj ↦ ?_
    rw [hscaled, hscaled, P0.scaledClock_stepMark]
    exact lt_of_le_of_ne (P0.stepHold_le_scaledClock _ _ j) fun heq ↦
      hj ((hinj m) (P0.scaledClock_stepMark _ _ ▸ heq)).symm
  have hhold_m : ∀ m : ℕ, P.holdAtStep (φ u) ω m = P0.holdAtStep u ω m := fun m ↦ by
    rw [P.holdAtStep_apply, P0.holdAtStep_apply, hstep m, hhold]
  have hjump : ∀ m : ℕ, P.jumpTime (φ u) ω m = P0.jumpTime u ω m := fun m ↦ by
    rw [MarkJumpProcess.jumpTime_def, MarkJumpProcess.jumpTime_def]
    exact Finset.sum_congr rfl fun k _ ↦ hhold_m k
  have hexp_eq : P.explosionTime (φ u) ω = ⊤ := by
    rwa [P.explosionTime_apply, show (fun m ↦ ENNReal.ofReal (P.jumpTime (φ u) ω m)) =
      fun m ↦ ENNReal.ofReal (P0.jumpTime u ω m) from funext fun m ↦ congrArg _ (hjump m),
      ← P0.explosionTime_apply]
  refine ⟨fun m ↦ ⟨hstep m, hmark m, hhold_m m, hjump m⟩, hexp_eq, hexp, fun t ↦ ?_⟩
  rcases lt_or_ge t 0 with ht | ht
  · rw [P.processAt_of_neg (φ u) ht, P0.processAt_of_neg u ht]
  · obtain ⟨m, hm1, hm2⟩ := P0.exists_jumpTime_lt_gt ht hexp
    rw [P0.processAt_eq_of_jumpTime_le_lt u ω hm1 hm2,
      P.processAt_eq_of_jumpTime_le_lt (φ u) ω (hjump m ▸ hm1) (hjump (m + 1) ▸ hm2), hstep m]

private theorem ae_hittingTime_zero_eq {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) (β : ℝ)
    (u : BiasedState N M 0) {θ₀ : Set (BiasedState N M 0)} {θ : Set (UnbiasedState N M)}
    (hθ : ∀ s : BiasedState N M 0, s ∈ θ₀ ↔ toUnbiasedZero hM s ∈ θ) :
    ∀ᵐ ω ∂markJumpClockMeasure (Fin N × Fin M),
      (biasedProcess N M hM 0 β).hittingTime u θ₀ ω =
        (unbiasedProcess N M hM β).hittingTime (toUnbiasedZero hM u) θ ω := by
  filter_upwards [ae_zero_coupling hM β u] with ω ⟨_, _, _, hproc⟩
  simp only [MarkJumpProcess.hittingTime_apply]
  congr 1; ext x; constructor <;> rintro ⟨t, ⟨ht, hmem⟩, rfl⟩
  · have hmem' := (hθ _).mp hmem; rw [← hproc t] at hmem'; exact ⟨t, ⟨ht, hmem'⟩, rfl⟩
  · rw [hproc t] at hmem; exact ⟨t, ⟨ht, (hθ _).mpr hmem⟩, rfl⟩

/-! ### Existence, concentration, and metastability at `α = 0` -/

private def biasedZeroBoundedBox (N M : ℕ) [NeZero N] [NeZero M] (hM : 2 ≤ M) :
    Set (BiasedState N M 0) :=
  toUnbiasedZero hM ⁻¹' unbiasedBoundedBox N M

private theorem biasedZeroBoundedBox_finite {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M) :
    (biasedZeroBoundedBox N M hM).Finite :=
  (unbiasedBoundedBox_finite hM).preimage (toUnbiasedZero_injective hM).injOn

private theorem biasedZero_foldl_canonLadder {N M : ℕ} [NeZero M] (hM : 2 ≤ M)
    (β : ℝ) (f : Fin N ≃ Fin N) (l₀ : BiasedState N M 0)
    (hl0 : ∀ a : Fin N, l₀.val a 0 = (f a : ℝ))
    (hl_other : ∀ a : Fin N, ∀ p : Fin M, p ≠ 0 → l₀.val a p = -gammaParam M 0 * l₀.val a 0)
    (v : BiasedState N M 0) :
    let L : List (Fin N × Fin M) :=
      List.ofFn fun k : Fin N ↦ (f.symm ⟨N - 1 - k.1, by omega⟩, (0 : Fin M))
    L.foldl (fun s i ↦ (biasedProcess N M hM 0 β).step i s) v = l₀ := by
  intro L
  have hval : ∀ (t : ℕ) (ht : t ≤ N) (k : ℕ) (hk : k < t) (p : Fin M),
      ((L.take t).foldl (fun s i ↦ (biasedProcess N M hM 0 β).step i s) v).val
          (f.symm ⟨N - 1 - k, by omega⟩) p =
        if p = 0 then ((t - 1 - k : ℕ) : ℝ) else -gammaParam M 0 * ((t - 1 - k : ℕ) : ℝ) := by
    intro t; induction t with
    | zero => intro _ k hk; omega
    | succ t ih =>
      intro ht k hk p; have ht_len : t < L.length := by simp [L]; omega
      rw [List.take_succ_eq_append_getElem ht_len, List.foldl_append, List.foldl_cons,
        List.foldl_nil, biasedProcess_step, val_biasedStep,
        show L[t] = (f.symm ⟨N - 1 - t, by omega⟩, (0 : Fin M)) by simp [L]]
      rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hkt | rfl
      · have hne : f.symm ⟨N - 1 - k, by omega⟩ ≠ f.symm ⟨N - 1 - t, by omega⟩ := fun h ↦ by
          have hv := congrArg Fin.val (f.symm.injective h); dsimp at hv; omega
        have hsub : t + 1 - 1 - k = (t - 1 - k) + 1 := by omega
        by_cases hp : p = 0
        · rw [biasOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hne,
            ite_eq_left_iff.mpr fun h ↦ absurd hp h, ih (Nat.le_of_lt ht) k hkt p]
          simp only [hp, ite_true, hsub]; push_cast; rfl
        · rw [biasOp_eq_gamma 0 _ _ _ _ p hne hp, ih (Nat.le_of_lt ht) k hkt p]
          simp only [hp, ite_false, hsub]; push_cast; ring
      · simp [biasOp_apply]
  ext a p; have hsub : N - 1 - (N - 1 - (f a).1) = (f a).1 := by have := (f a).2; omega
  have ha_eq : f.symm ⟨N - 1 - (N - 1 - (f a).1), by omega⟩ = a := by
    rw [show (⟨N - 1 - (N - 1 - (f a).1), by omega⟩ : Fin N) = f a from Fin.ext hsub,
      f.symm_apply_apply]
  have h0 := hval N le_rfl (N - 1 - (f a).1) (by have := (f a).2; omega) p
  rw [List.take_of_length_le (by simp [L]), ha_eq, hsub] at h0; rw [h0]
  by_cases hp : p = 0 <;> simp [hp, hl_other a p, hl0 a]

/-- Uniform `2N`-step Doeblin minorization for the `α = 0` embedded skeleton chain onto
`{canonBiasedLadder 0 0}`. -/
theorem biasedZero_embedded_minorization {N M : ℕ} [NeZero N] [NeZero M] (hM : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ u : BiasedState N M 0, ENNReal.ofReal ε ≤
      ((biasedProcess N M hM 0 β).embeddedKernel ^ (2 * N)) u {canonBiasedLadder 0 0} := by
  classical
  let P0 := biasedProcess N M hM 0 β; let P := unbiasedProcess N M hM β
  let l₀ := canonBiasedLadder (N := N) 0 (0 : Fin M)
  rcases mem_biasedLadderSet_iff.mp
    (mem_biasedSet_iff.mp (canonBiasedLadder_mem_biasedLadderSet (N := N) 0 (0 : Fin M)))
    with ⟨_, ⟨f, hf⟩, hother⟩
  let Bfin : Finset (BiasedState N M 0) := (biasedZeroBoundedBox_finite (N := N) hM).toFinset
  have hBne : Bfin.Nonempty := ⟨biasedZero N M hM,
    (biasedZeroBoundedBox_finite hM).mem_toFinset.mpr <| by
      simpa [biasedZeroBoundedBox] using unbiasedZero_mem_unbiasedBoundedBox N M⟩
  let L : List (Fin N × Fin M) :=
    List.ofFn fun k : Fin N ↦ (f.symm ⟨N - 1 - k.1, by omega⟩, (0 : Fin M))
  have hstep_pos (v : BiasedState N M 0) : 0 < (P0.embeddedKernel ^ N) v {l₀} := by
    rw [P0.embeddedKernel_pow_apply v N {l₀}]
    refine lt_of_lt_of_le (markPath_pos_prob P0 v L) (measure_mono fun ω hω ↦ ?_)
    have hst := stateAtStep_of_markPath P0 v L hω; rw [show L.length = N by simp [L]] at hst
    exact Set.mem_singleton_iff.mpr
      (hst.trans (biasedZero_foldl_canonLadder hM β f l₀ hf hother v))
  let ε_enn : ℝ≥0∞ := Bfin.inf' hBne fun v ↦ (P0.embeddedKernel ^ N) v {l₀}
  have hε_pos_enn : 0 < ε_enn := (Finset.lt_inf'_iff hBne).mpr fun v _ ↦ hstep_pos v
  have hε_lt_top : ε_enn < ⊤ :=
    let ⟨_, hv₀⟩ := hBne
    (Finset.inf'_le (f := fun v ↦ (P0.embeddedKernel ^ N) v {l₀}) hv₀).trans_lt (measure_lt_top _ _)
  refine ⟨zetaBeta N M β ^ N * ε_enn.toReal,
    mul_pos (pow_pos (zetaBeta_pos N M β) N) (ENNReal.toReal_pos hε_pos_enn.ne' hε_lt_top.ne),
    fun u ↦ ?_⟩
  have hfirst_congr : markJumpClockMeasure (Fin N × Fin M)
        {ω | P0.stateAtStep u ω N ∈ biasedZeroBoundedBox N M hM} =
      markJumpClockMeasure (Fin N × Fin M)
        {ω | P.stateAtStep (toUnbiasedZero hM u) ω N ∈ unbiasedBoundedBox N M} := by
    refine measure_congr ?_
    filter_upwards [ae_zero_coupling hM β u] with ω ⟨hm, _, _, _⟩
    have hmem : toUnbiasedZero hM (P0.stateAtStep u ω N) =
        P.stateAtStep (toUnbiasedZero hM u) ω N := (hm N).1.symm
    rw [biasedZeroBoundedBox, Set.mem_preimage]
    exact ⟨fun h ↦ hmem ▸ h, fun h ↦ hmem.symm ▸ h⟩
  have hfirst : ENNReal.ofReal (zetaBeta N M β ^ N) ≤
      (P0.embeddedKernel ^ N) u (biasedZeroBoundedBox N M hM) := by
    rw [P0.embeddedKernel_pow_apply u N (biasedZeroBoundedBox N M hM), hfirst_congr]
    exact (prop4 hM hβ (toUnbiasedZero hM u) N).trans (measure_mono fun ω hω ↦
      mem_unbiasedBoundedBox_iff.mpr fun a o ↦ prop2 hM β (toUnbiasedZero hM u)
        (fun j hj ↦ (Set.mem_iInter.mp ((Set.mem_iInter.mp hω) j)) (Finset.mem_range.mpr hj)) a o)
  rw [show 2 * N = N + N by omega,
    Kernel.pow_add_apply_eq_lintegral P0.embeddedKernel N N u (measurableSet_singleton l₀)]
  calc ENNReal.ofReal (zetaBeta N M β ^ N * ε_enn.toReal)
      = ENNReal.ofReal (zetaBeta N M β ^ N) * ε_enn := by
        rw [ENNReal.ofReal_mul (pow_nonneg (zetaBeta_pos N M β).le N),
          ENNReal.ofReal_toReal hε_lt_top.ne]
    _ ≤ (P0.embeddedKernel ^ N) u (biasedZeroBoundedBox N M hM) * ε_enn := by gcongr
    _ = ∫⁻ _ in biasedZeroBoundedBox N M hM, ε_enn ∂((P0.embeddedKernel ^ N) u) := by
        rw [setLIntegral_const, mul_comm]
    _ ≤ ∫⁻ v in biasedZeroBoundedBox N M hM, (P0.embeddedKernel ^ N) v {l₀}
        ∂((P0.embeddedKernel ^ N) u) :=
        setLIntegral_mono' (DiscreteMeasurableSpace.forall_measurableSet _) fun v hv ↦
          Finset.inf'_le (f := fun v ↦ (P0.embeddedKernel ^ N) v {l₀})
            ((biasedZeroBoundedBox_finite hM).mem_toFinset.mpr hv)
    _ ≤ ∫⁻ v, (P0.embeddedKernel ^ N) v {l₀} ∂((P0.embeddedKernel ^ N) u) :=
        setLIntegral_le_lintegral _ _

/-- Existence and uniqueness of the embedded invariant probability measure at `α = 0`. -/
theorem biasedZero_embedded_existsUnique {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N)
    (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) : ∃! μ : Measure (BiasedState N M 0),
      IsProbabilityMeasure μ ∧ (biasedProcess N M hM 0 β).embeddedKernel.Invariant μ :=
  let ⟨_, hε, hmin⟩ := biasedZero_embedded_minorization (N := N) (M := M) hM hβ
  Kernel.existsUnique_invariant_of_pow_singleton_ge (by omega : 1 ≤ 2 * N) hε hmin

/-- Unique embedded invariant probability measure at `α = 0`. -/
noncomputable def biasedZeroEmbeddedInvariant {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N)
    (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) : Measure (BiasedState N M 0) :=
  Classical.choose (biasedZero_embedded_existsUnique hN hM hβ).exists

instance isProbabilityMeasure_biasedZeroEmbeddedInvariant {N M : ℕ} [NeZero N] [NeZero M]
    (hN : 3 ≤ N) (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) :
    IsProbabilityMeasure (biasedZeroEmbeddedInvariant hN hM hβ) :=
  (Classical.choose_spec (biasedZero_embedded_existsUnique hN hM hβ).exists).1

theorem biasedZeroEmbeddedInvariant_invariant {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N)
    (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) :
    (biasedProcess N M hM 0 β).embeddedKernel.Invariant (biasedZeroEmbeddedInvariant hN hM hβ) :=
  (Classical.choose_spec (biasedZero_embedded_existsUnique hN hM hβ).exists).2

/-- Unique continuous-time invariant probability measure at `α = 0`. -/
noncomputable def biasedZeroInvariantMeasure {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N)
    (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) : Measure (BiasedState N M 0) :=
  (biasedProcess N M hM 0 β).stationaryMeasureOfEmbedded (biasedZeroEmbeddedInvariant hN hM hβ)

instance isProbabilityMeasure_biasedZeroInvariantMeasure {N M : ℕ} [NeZero N] [NeZero M]
    (hN : 3 ≤ N) (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) :
    IsProbabilityMeasure (biasedZeroInvariantMeasure hN hM hβ) :=
  (biasedProcess N M hM 0 β).isProbabilityMeasure_stationaryMeasureOfEmbedded
    (Nat.cast_pos.mpr (NeZero.pos M)) (biased_totalRate_ge hM 0 β)

theorem biasedZeroInvariantMeasure_invariant {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N)
    (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) {t : ℝ} (ht : 0 ≤ t) :
    ((biasedProcess N M hM 0 β).transitionKernel t).Invariant
      (biasedZeroInvariantMeasure hN hM hβ) :=
  (biasedProcess N M hM 0 β).stationaryMeasureOfEmbedded_invariant
    (biasedZeroEmbeddedInvariant_invariant hN hM hβ)
    (Nat.cast_pos.mpr (NeZero.pos M)) (biased_totalRate_ge hM 0 β)
    (theorem_1_2_nonexplosive hN hM (div_pos zero_lt_one (m_sub_one_pos_t4 hM)) hβ) ht

/-- Adapted Theorem 1 for `α = 0` on `BiasedState N M 0`. -/
theorem theorem_1_zero {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {β : ℝ} (hβ : 0 ≤ β) :
    (∀ u : BiasedState N M 0, ∀ᵐ ω ∂markJumpClockMeasure (Fin N × Fin M),
        (biasedProcess N M hM 0 β).explosionTime u ω = ⊤) ∧
      (∃! π : Measure (BiasedState N M 0), IsProbabilityMeasure π ∧
        ∀ t : ℝ, 0 ≤ t → ((biasedProcess N M hM 0 β).transitionKernel t).Invariant π) := by
  obtain ⟨ε, hε, hmin⟩ := biasedZero_embedded_minorization (N := N) (M := M) hM hβ
  have hexp := theorem_1_2_nonexplosive (N := N) (M := M) hN hM
    (div_pos zero_lt_one (m_sub_one_pos_t4 hM)) hβ
  exact ⟨hexp, (biasedProcess N M hM 0 β).existsUnique_invariant_of_embedded_pow_singleton_ge
    (by omega : 1 ≤ 2 * N) hε hmin (Nat.cast_pos.mpr (NeZero.pos M))
    (biased_totalRate_ge hM 0 β) hexp⟩

/-- Pushing forward `biasedZeroInvariantMeasure` along `toUnbiasedZero` yields
`unbiasedInvariantMeasure`. -/
theorem biasedZeroInvariantMeasure_map_eq {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N)
    (hM : 2 ≤ M) {β : ℝ} (hβ : 0 ≤ β) :
    (biasedZeroInvariantMeasure hN hM hβ).map (toUnbiasedZero hM) =
      unbiasedInvariantMeasure hN hM hβ := by
  let P0 := biasedProcess N M hM 0 β; let P := unbiasedProcess N M hM β
  let φ := toUnbiasedZero (N := N) hM
  let π₀ := biasedZeroInvariantMeasure hN hM hβ
  have hφ_meas : Measurable φ := Measurable.of_discrete
  have : IsProbabilityMeasure (π₀.map φ) :=
    (Measure.isProbabilityMeasure_map_iff hφ_meas.aemeasurable).mpr inferInstance
  refine eq_unbiasedInvariantMeasure_of_invariant hN hM hβ fun t ht ↦ ?_
  have hkernel : ∀ u : BiasedState N M 0,
      P.transitionKernel t (φ u) = (P0.transitionKernel t u).map φ := fun u ↦ by
      rw [P.transitionKernel_apply, P0.transitionKernel_apply,
        Measure.map_map hφ_meas (P0.measurable_processAt u t)]
      refine Measure.map_congr ?_
      filter_upwards [ae_zero_coupling hM β u] with ω ⟨_, _, _, hproc⟩
      exact hproc t
  change (π₀.map φ).bind (P.transitionKernel t) = π₀.map φ
  rw [Measure.bind_map hφ_meas.aemeasurable (Kernel.aemeasurable _)]
  simp_rw [hkernel]
  rw [← Measure.map_bind (Kernel.aemeasurable _) hφ_meas.aemeasurable]
  exact congrArg (Measure.map φ) (biasedZeroInvariantMeasure_invariant hN hM hβ ht).def

/-- Adapted Theorem 2, Part 1, for `α = 0` on `BiasedState N M 0`. -/
theorem theorem_2_zero_part1 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ {β : ℝ} (hβ : 0 ≤ β),
      1 - C * Real.exp (-β / ((M : ℝ) - 1)) ≤
        (biasedZeroInvariantMeasure hN hM hβ).real (biasedSet (totalBiasedLadderSet N M 0)) := by
  obtain ⟨C, hC, hpart1⟩ := theorem_2_part1 hN hM
  refine ⟨C, hC, fun {β} hβ ↦ ?_⟩
  have hpre : toUnbiasedZero hM ⁻¹' unbiasedSet (totalLadderSet N M) =
      biasedSet (totalBiasedLadderSet N M 0) := by
    ext u; simp [totalBiasedLadderSet_zero_eq N M hM]
  have hmeas_eq : (biasedZeroInvariantMeasure hN hM hβ).real
        (biasedSet (totalBiasedLadderSet N M 0)) =
      (unbiasedInvariantMeasure hN hM hβ).real (unbiasedSet (totalLadderSet N M)) := by
    rw [← hpre, ← map_measureReal_apply Measurable.of_discrete
        (DiscreteMeasurableSpace.forall_measurableSet _),
      biasedZeroInvariantMeasure_map_eq hN hM hβ]
  exact hmeas_eq ▸ hpart1 hβ

/-- Adapted Theorem 2, Part 2, for `α = 0` on `BiasedState N M 0`. -/
theorem theorem_2_zero_part2 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    {δ : ℝ} (hδ : 0 < δ) :
    Filter.Tendsto (fun β : ℝ ↦ sSup
      ((fun u : BiasedState N M 0 ↦ (markJumpClockMeasure (Fin N × Fin M)).real
        {ω | ENNReal.ofReal (Real.exp (-(β / ((M : ℝ) - 1)) * (1 - δ))) <
          (biasedProcess N M hM 0 β).hittingTime
            u (biasedSet (totalBiasedLadderSet N M 0)) ω}) ''
        {u : BiasedState N M 0 | u.val ≠ 0}))
      Filter.atTop (nhds 0) := by
  let P0 := biasedProcess N M hM 0; let P := unbiasedProcess N M hM
  let S₀ : Set (BiasedState N M 0) := {u | u.val ≠ 0}
  rcases mem_biasedLadderSet_iff.mp
    (mem_biasedSet_iff.mp (canonBiasedLadder_mem_biasedLadderSet (N := N) 0 (0 : Fin M)))
    with ⟨_, ⟨f, hf⟩, _⟩
  have hS₀_ne : S₀.Nonempty := ⟨canonBiasedLadder 0 0, fun h0 ↦ by
    have hv := congrFun (congrFun h0 (f.symm ⟨1, by omega⟩)) 0
    rw [hf, Equiv.apply_symm_apply, Matrix.zero_apply] at hv; norm_num at hv⟩
  have hsub : ∀ β : ℝ,
      ((fun u : BiasedState N M 0 ↦ (markJumpClockMeasure (Fin N × Fin M)).real
          {ω | ENNReal.ofReal (Real.exp (-(β / ((M : ℝ) - 1)) * (1 - δ))) <
            (P0 β).hittingTime u (biasedSet (totalBiasedLadderSet N M 0)) ω}) '' S₀) ⊆
        ((fun u : UnbiasedState N M ↦ (markJumpClockMeasure (Fin N × Fin M)).real
          {ω | ENNReal.ofReal (Real.exp (-(β / ((M : ℝ) - 1)) * (1 - δ))) <
            (P β).hittingTime u (unbiasedSet (totalLadderSet N M)) ω}) ''
          {u : UnbiasedState N M | u ≠ unbiasedZero N M}) := by
    rintro β _ ⟨u, hu, rfl⟩
    refine ⟨toUnbiasedZero hM u, fun heq ↦ hu ((congrArg UnbiasedState.val heq).trans
      (val_unbiasedZero N M)), ?_⟩
    have hae : {ω : JumpClockSpace (Fin N × Fin M) |
          ENNReal.ofReal (Real.exp (-(β / ((M : ℝ) - 1)) * (1 - δ))) <
            (P β).hittingTime (toUnbiasedZero hM u) (unbiasedSet (totalLadderSet N M)) ω} =ᵐ[
          markJumpClockMeasure (Fin N × Fin M)]
        {ω | ENNReal.ofReal (Real.exp (-(β / ((M : ℝ) - 1)) * (1 - δ))) <
          (P0 β).hittingTime u (biasedSet (totalBiasedLadderSet N M 0)) ω} := by
      filter_upwards [ae_hittingTime_zero_eq hM β u (θ₀ := biasedSet (totalBiasedLadderSet N M 0))
        (θ := unbiasedSet (totalLadderSet N M)) fun s ↦ by
          simp [totalBiasedLadderSet_zero_eq N M hM]] with ω hω
      exact ⟨fun h ↦ hω ▸ h, fun h ↦ hω.symm ▸ h⟩
    exact measureReal_congr hae
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (theorem_2_part2 hN hM hδ)
    (Filter.Eventually.of_forall fun _ ↦ by
      obtain ⟨u₀, hu₀⟩ := hS₀_ne
      exact le_trans measureReal_nonneg
        (le_csSup ⟨1, by rintro _ ⟨u, _, rfl⟩; exact measureReal_le_one⟩ ⟨u₀, hu₀, rfl⟩))
    (Filter.Eventually.of_forall fun β ↦ csSup_le_csSup ⟨1, by
        rintro _ ⟨u, _, rfl⟩; exact measureReal_le_one⟩
      (hS₀_ne.image _) (hsub β))

/-- Adapted Theorem 3 for `α = 0` on `BiasedState N M 0`. -/
theorem theorem_3_zero {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M) :
    ∃ β₀ C₁ C₂ : ℝ, 0 < β₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ C₂ < 1 / 2 ∧
      ∀ {β : ℝ}, β₀ ≤ β → ∀ o : Fin M, ∀ u : BiasedState N M 0,
        u.val ∈ biasedConsensusSet N M 0 o →
        Integrable (fun ω ↦ ((biasedProcess N M hM 0 β).hittingTime u
          (biasedSet (otherBiasedConsensusSet N M 0 o)) ω).toReal)
          (markJumpClockMeasure (Fin N × Fin M)) ∧
        0 < (∫ ω, ((biasedProcess N M hM 0 β).hittingTime u
          (biasedSet (otherBiasedConsensusSet N M 0 o)) ω).toReal
          ∂markJumpClockMeasure (Fin N × Fin M)) ∧
        (⨆ t : {t : ℝ // 0 ≤ t},
          |(markJumpClockMeasure (Fin N × Fin M)).real
            {ω | t.1 < ((biasedProcess N M hM 0 β).hittingTime u
              (biasedSet (otherBiasedConsensusSet N M 0 o)) ω).toReal /
              (∫ ω', ((biasedProcess N M hM 0 β).hittingTime u
                (biasedSet (otherBiasedConsensusSet N M 0 o)) ω').toReal
                ∂markJumpClockMeasure (Fin N × Fin M))} - Real.exp (-t.1)| ≤
          C₁ * β ^ 3 * Real.exp (-C₂ * β)) ∧
        (∀ v : BiasedState N M 0, v.val ∈ biasedConsensusSet N M 0 o →
          |(∫ ω, ((biasedProcess N M hM 0 β).hittingTime u
            (biasedSet (otherBiasedConsensusSet N M 0 o)) ω).toReal
            ∂markJumpClockMeasure (Fin N × Fin M)) /
            (∫ ω, ((biasedProcess N M hM 0 β).hittingTime v
              (biasedSet (otherBiasedConsensusSet N M 0 o)) ω).toReal
              ∂markJumpClockMeasure (Fin N × Fin M)) - 1| ≤
            C₁ * β ^ 3 * Real.exp (-C₂ * β)) := by
  obtain ⟨β₀, C₁, C₂, hβ₀, hC₁, hC₂, hC₂_lt, hthm⟩ := theorem_3 (N := N) (M := M) hN hM
  refine ⟨β₀, C₁, C₂, hβ₀, hC₁, hC₂, hC₂_lt, fun {β} hβ o u hu ↦ ?_⟩
  have hcoupl : ∀ w : BiasedState N M 0, ∀ᵐ ω ∂markJumpClockMeasure (Fin N × Fin M),
      (biasedProcess N M hM 0 β).hittingTime w
        (biasedSet (otherBiasedConsensusSet N M 0 o)) ω =
      (unbiasedProcess N M hM β).hittingTime (toUnbiasedZero hM w)
        (unbiasedSet (otherConsensusSet N M o)) ω := fun w ↦
    ae_hittingTime_zero_eq hM β w fun s ↦ by
      simp [otherBiasedConsensusSet_zero_eq_inter N M hM o, s.mem]
  obtain ⟨hInt, hEpos, hsup, hratio⟩ := hthm hβ o (toUnbiasedZero hM u)
    (biasedConsensusSet_zero_subset N M hM o hu)
  have heq_u : (fun ω ↦ ((biasedProcess N M hM 0 β).hittingTime u
        (biasedSet (otherBiasedConsensusSet N M 0 o)) ω).toReal) =ᵐ[
      markJumpClockMeasure (Fin N × Fin M)]
      fun ω ↦ ((unbiasedProcess N M hM β).hittingTime (toUnbiasedZero hM u)
        (unbiasedSet (otherConsensusSet N M o)) ω).toReal := by
    filter_upwards [hcoupl u] with ω hω; rw [hω]
  have hint_eq_u : (∫ ω, ((biasedProcess N M hM 0 β).hittingTime u
        (biasedSet (otherBiasedConsensusSet N M 0 o)) ω).toReal
        ∂markJumpClockMeasure (Fin N × Fin M)) =
      (∫ ω, ((unbiasedProcess N M hM β).hittingTime (toUnbiasedZero hM u)
        (unbiasedSet (otherConsensusSet N M o)) ω).toReal
        ∂markJumpClockMeasure (Fin N × Fin M)) := integral_congr_ae heq_u
  refine ⟨hInt.congr heq_u.symm, hint_eq_u ▸ hEpos, ?_, fun v hv ↦ ?_⟩
  · have hsup_eq : ∀ t : {t : ℝ // 0 ≤ t},
        (markJumpClockMeasure (Fin N × Fin M)).real
          {ω | t.1 < ((biasedProcess N M hM 0 β).hittingTime u
            (biasedSet (otherBiasedConsensusSet N M 0 o)) ω).toReal /
            (∫ ω', ((biasedProcess N M hM 0 β).hittingTime u
              (biasedSet (otherBiasedConsensusSet N M 0 o)) ω').toReal
              ∂markJumpClockMeasure (Fin N × Fin M))} =
        (markJumpClockMeasure (Fin N × Fin M)).real
          {ω | t.1 < ((unbiasedProcess N M hM β).hittingTime (toUnbiasedZero hM u)
            (unbiasedSet (otherConsensusSet N M o)) ω).toReal /
            (∫ ω', ((unbiasedProcess N M hM β).hittingTime (toUnbiasedZero hM u)
              (unbiasedSet (otherConsensusSet N M o)) ω').toReal
              ∂markJumpClockMeasure (Fin N × Fin M))} := fun t ↦
      measureReal_congr (by
        filter_upwards [heq_u] with ω hω
        rw [hω, hint_eq_u])
    simpa only [hsup_eq] using hsup
  · have heq_v : (fun ω ↦ ((biasedProcess N M hM 0 β).hittingTime v
          (biasedSet (otherBiasedConsensusSet N M 0 o)) ω).toReal) =ᵐ[
        markJumpClockMeasure (Fin N × Fin M)]
        fun ω ↦ ((unbiasedProcess N M hM β).hittingTime (toUnbiasedZero hM v)
          (unbiasedSet (otherConsensusSet N M o)) ω).toReal := by
      filter_upwards [hcoupl v] with ω hω; rw [hω]
    rw [hint_eq_u, integral_congr_ae heq_v]
    exact hratio (toUnbiasedZero hM v) (biasedConsensusSet_zero_subset N M hM o hv)

/-! ### `Exp(1)` distribution-convergence corollary, `Theorem 4`, and high-bias remarks -/

/-- Distribution convergence corollary of Theorem 3 (`Penafiel_Laxa_arxiv.tex`
lines 188–190): normalized exit times from `\mathcal{C}^o` converge to `Exp(1)` as `β → +∞`. -/
theorem theorem_3_tendsto_exp {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M)
    (o : Fin M) (u : UnbiasedState N M) (hu : u.val ∈ consensusSet N M o) {t : ℝ} (ht : 0 ≤ t) :
    Filter.Tendsto (fun β : ℝ ↦ (markJumpClockMeasure (Fin N × Fin M)).real
        {ω | t < ((unbiasedProcess N M hM β).hittingTime u
          (unbiasedSet (otherConsensusSet N M o)) ω).toReal /
          (∫ ω', ((unbiasedProcess N M hM β).hittingTime u
            (unbiasedSet (otherConsensusSet N M o)) ω').toReal
            ∂markJumpClockMeasure (Fin N × Fin M))})
      Filter.atTop (nhds (Real.exp (-t))) := by
  obtain ⟨β₀, C₁, C₂, _, hC₁, hC₂, _, hthm⟩ := theorem_3 (N := N) (M := M) hN hM
  have hpoly : Filter.Tendsto (fun β : ℝ ↦ C₁ * β ^ 3 * Real.exp (-C₂ * β))
      Filter.atTop (nhds 0) := by
    have hpow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 3).comp
      (Filter.Tendsto.atTop_mul_const hC₂ Filter.tendsto_id)
    have hscaled : Filter.Tendsto (fun β : ℝ ↦ (C₁ / C₂ ^ 3) * ((β * C₂) ^ 3 *
        Real.exp (-(β * C₂)))) Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := C₁ / C₂ ^ 3)).mul hpow
    refine hscaled.congr fun β ↦ ?_; field_simp [hC₂.ne']
  rw [Metric.tendsto_atTop] at hpoly ⊢; intro ε hε
  obtain ⟨β₁, hβ₁⟩ := hpoly ε hε
  refine ⟨max β₀ β₁, fun β hβ ↦ ?_⟩
  have hbd : |(markJumpClockMeasure (Fin N × Fin M)).real
        {ω | t < ((unbiasedProcess N M hM β).hittingTime u
          (unbiasedSet (otherConsensusSet N M o)) ω).toReal /
          (∫ ω', ((unbiasedProcess N M hM β).hittingTime u
            (unbiasedSet (otherConsensusSet N M o)) ω').toReal
            ∂markJumpClockMeasure (Fin N × Fin M))} - Real.exp (-t)| ≤
      C₁ * β ^ 3 * Real.exp (-C₂ * β) := by
    have hsup := (hthm (le_trans (le_max_left _ _) hβ) o u hu).2.2.1
    have hbdd : BddAbove (Set.range fun s : {t : ℝ // 0 ≤ t} ↦
        |(markJumpClockMeasure (Fin N × Fin M)).real
          {ω | s.1 < ((unbiasedProcess N M hM β).hittingTime u
            (unbiasedSet (otherConsensusSet N M o)) ω).toReal /
            (∫ ω', ((unbiasedProcess N M hM β).hittingTime u
              (unbiasedSet (otherConsensusSet N M o)) ω').toReal
              ∂markJumpClockMeasure (Fin N × Fin M))} - Real.exp (-s.1)|) :=
      ⟨1, by
        rintro _ ⟨s, rfl⟩
        have hp0 : 0 ≤ (markJumpClockMeasure (Fin N × Fin M)).real
            {ω | s.1 < ((unbiasedProcess N M hM β).hittingTime u
              (unbiasedSet (otherConsensusSet N M o)) ω).toReal /
              (∫ ω', ((unbiasedProcess N M hM β).hittingTime u
                (unbiasedSet (otherConsensusSet N M o)) ω').toReal
                ∂markJumpClockMeasure (Fin N × Fin M))} := measureReal_nonneg
        have hp1 : (markJumpClockMeasure (Fin N × Fin M)).real
            {ω | s.1 < ((unbiasedProcess N M hM β).hittingTime u
              (unbiasedSet (otherConsensusSet N M o)) ω).toReal /
              (∫ ω', ((unbiasedProcess N M hM β).hittingTime u
                (unbiasedSet (otherConsensusSet N M o)) ω').toReal
                ∂markJumpClockMeasure (Fin N × Fin M))} ≤ 1 := measureReal_le_one
        have he0 : 0 ≤ Real.exp (-s.1) := (Real.exp_pos _).le
        have he1 : Real.exp (-s.1) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr s.2)
        exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩⟩
    exact (le_ciSup hbdd ⟨t, ht⟩).trans hsup
  rw [Real.dist_eq]
  have h1 := hβ₁ β (le_trans (le_max_right _ _) hβ)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg] at h1
  · exact hbd.trans_lt h1
  · exact mul_nonneg (mul_nonneg hC₁.le (pow_nonneg (by
      have := lt_of_lt_of_le (by positivity : 0 < β₀) (le_trans (le_max_left _ _) hβ)
      exact this.le) 3)) (Real.exp_pos _).le

/-- Theorem 4 (Phase transition):
1. For any `β > 0`, `α < 0`, and `u : BiasedState N M α`, almost surely all actors except one
   eventually stop expressing opinions.
2. For any `0 ≤ α < 1 / (M - 1)`, the communication-biased process satisfies the adapted versions
   of Theorems 1, 2 (with exponential rate `1 / (M - 1)` when `α = 0` and `(M - 1) * α` when
   `0 < α < 1 / (M - 1)`), and 3. -/
theorem theorem_4 {N M : ℕ} [NeZero N] [NeZero M] (hN : 3 ≤ N) (hM : 2 ≤ M) :
    (∀ {α β : ℝ}, α < 0 → 0 < β → ∀ u : BiasedState N M α,
      markJumpClockMeasure (Fin N × Fin M)
        (⋃ n ≥ 1, ⋂ m ≥ n, {ω | ((biasedProcess N M hM α β).markAtStep u ω (n - 1)).1 =
          ((biasedProcess N M hM α β).markAtStep u ω (m - 1)).1}) = 1) ∧
    (∀ {α : ℝ}, 0 ≤ α → α < 1 / ((M : ℝ) - 1) →
      let r : ℝ := if α = 0 then 1 / ((M : ℝ) - 1) else ((M : ℝ) - 1) * α
      (∀ {β : ℝ}, 0 ≤ β →
        (∀ u : BiasedState N M α, ∀ᵐ ω ∂markJumpClockMeasure (Fin N × Fin M),
          (biasedProcess N M hM α β).explosionTime u ω = ⊤) ∧
        (∃! π : Measure (BiasedState N M α), IsProbabilityMeasure π ∧
          ∀ t : ℝ, 0 ≤ t → ((biasedProcess N M hM α β).transitionKernel t).Invariant π)) ∧
      (∃ C : ℝ, 0 < C ∧ ∀ {β : ℝ}, 0 ≤ β →
        ∀ π : Measure (BiasedState N M α), IsProbabilityMeasure π →
          (∀ t : ℝ, 0 ≤ t → ((biasedProcess N M hM α β).transitionKernel t).Invariant π) →
          1 - C * Real.exp (-β * r) ≤ π.real (biasedSet (totalBiasedLadderSet N M α))) ∧
      (∀ {δ : ℝ}, 0 < δ → Filter.Tendsto (fun β : ℝ ↦ sSup
        ((fun u : BiasedState N M α ↦ (markJumpClockMeasure (Fin N × Fin M)).real
          {ω | ENNReal.ofReal (Real.exp (-β * r * (1 - δ))) <
            (biasedProcess N M hM α β).hittingTime
              u (biasedSet (totalBiasedLadderSet N M α)) ω}) ''
          {u : BiasedState N M α | u.val ≠ 0}))
        Filter.atTop (nhds 0)) ∧
      (∃ β₀ C₁ C₂ : ℝ, 0 < β₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧ C₂ < 1 / 2 ∧
        ∀ {β : ℝ}, β₀ ≤ β → ∀ o : Fin M, ∀ u : BiasedState N M α,
          u.val ∈ biasedConsensusSet N M α o →
          Integrable (fun ω ↦ ((biasedProcess N M hM α β).hittingTime u
            (biasedSet (otherBiasedConsensusSet N M α o)) ω).toReal)
            (markJumpClockMeasure (Fin N × Fin M)) ∧
          0 < (∫ ω, ((biasedProcess N M hM α β).hittingTime u
            (biasedSet (otherBiasedConsensusSet N M α o)) ω).toReal
            ∂markJumpClockMeasure (Fin N × Fin M)) ∧
          (⨆ t : {t : ℝ // 0 ≤ t},
            |(markJumpClockMeasure (Fin N × Fin M)).real
              {ω | t.1 < ((biasedProcess N M hM α β).hittingTime u
                (biasedSet (otherBiasedConsensusSet N M α o)) ω).toReal /
                (∫ ω', ((biasedProcess N M hM α β).hittingTime u
                  (biasedSet (otherBiasedConsensusSet N M α o)) ω').toReal
                  ∂markJumpClockMeasure (Fin N × Fin M))} - Real.exp (-t.1)| ≤
            C₁ * β ^ 3 * Real.exp (-C₂ * β)) ∧
          (∀ v : BiasedState N M α, v.val ∈ biasedConsensusSet N M α o →
            |(∫ ω, ((biasedProcess N M hM α β).hittingTime u
              (biasedSet (otherBiasedConsensusSet N M α o)) ω).toReal
              ∂markJumpClockMeasure (Fin N × Fin M)) /
              (∫ ω, ((biasedProcess N M hM α β).hittingTime v
                (biasedSet (otherBiasedConsensusSet N M α o)) ω).toReal
                ∂markJumpClockMeasure (Fin N × Fin M)) - 1| ≤
              C₁ * β ^ 3 * Real.exp (-C₂ * β)))) := by
  refine ⟨fun {α β} hα hβ u ↦ theorem_4_part1 hN hM hα hβ u, fun {α} hα0 hα ↦ ?_⟩
  rcases eq_or_lt_of_le hα0 with rfl | hα_pos
  · refine ⟨fun {β} hβ ↦ theorem_1_zero hN hM hβ, ?_, ?_, theorem_3_zero hN hM⟩
    · obtain ⟨C, hC, hpart1⟩ := theorem_2_zero_part1 (N := N) (M := M) hN hM
      refine ⟨C, hC, fun {β} hβ π hprob hinv ↦ ?_⟩
      have huniq : π = biasedZeroInvariantMeasure hN hM hβ :=
        (theorem_1_zero hN hM hβ).2.unique ⟨hprob, hinv⟩
          ⟨isProbabilityMeasure_biasedZeroInvariantMeasure hN hM hβ,
            fun _ ht ↦ biasedZeroInvariantMeasure_invariant hN hM hβ ht⟩
      rw [huniq, ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      rw [show -β * (1 / ((M : ℝ) - 1)) = -β / ((M : ℝ) - 1) by ring]
      exact hpart1 hβ
    · intro δ hδ; rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
      simp_rw [show ∀ β : ℝ,
          -β * (1 / ((M : ℝ) - 1)) * (1 - δ) = -(β / ((M : ℝ) - 1)) * (1 - δ) from
        fun β ↦ by ring]
      exact theorem_2_zero_part2 (N := N) (M := M) hN hM hδ
  · refine ⟨fun {β} hβ ↦ theorem_1_2 hN hM hα_pos hα hβ, ?_, ?_,
        theorem_3_2 hN hM hα_pos hα⟩
    · obtain ⟨C, hC, hpart1⟩ := theorem_2_2_part1 (N := N) (M := M) hN hM hα_pos hα
      refine ⟨C, hC, fun {β} hβ π hprob hinv ↦ ?_⟩
      rw [eq_biasedInvariantMeasure_of_invariant hN hM hα_pos hα hβ hinv]
      simpa [hα_pos.ne'] using hpart1 hβ
    · intro δ hδ
      simpa [hα_pos.ne'] using theorem_2_2_part2 (N := N) (M := M) hN hM hα_pos hα hδ

/-- High-bias remark (`Penafiel_Laxa_arxiv.tex:254–255`): when `α > 1 / (M - 1)`, any opinion
expression strictly increases the social pressure of every non-expressing actor `b ≠ a` towards
every opinion `p`. -/
theorem biasOp_gt_of_gt_inv_sub {N M : ℕ} {α : ℝ} (hα : 1 / ((M : ℝ) - 1) < α)
    (a : Fin N) (o : Fin M) (u : Matrix (Fin N) (Fin M) ℝ) {b : Fin N} (hb : b ≠ a)
    (p : Fin M) : u b p < biasOp α a o u b p := by
  by_cases hp : p = o
  · simp [biasOp_apply, hb, hp]
  · rw [biasOp_eq_gamma α a o u b p hb hp, gammaParam_def]; linarith

/-- High-bias remark (`Penafiel_Laxa_arxiv.tex:254–255, 292`): when `α > 1 / (M - 1)`, every
non-zero row of any `u ∈ biasedStateSpace N M α` has strictly positive entries, so
`biasedConsensusSet N M α o = ∅`. -/
theorem biasedStateSpace_pos_of_gt_inv_sub {N M : ℕ} {α : ℝ}
    (hα : 1 / ((M : ℝ) - 1) < α) {u : Matrix (Fin N) (Fin M) ℝ} (hu : u ∈ biasedStateSpace N M α)
    {a : Fin N} (ha : ∃ p : Fin M, u a p ≠ 0) (q : Fin M) : 0 < u a q := by
  rcases mem_biasedStateSpace_iff.mp hu with ⟨c, _, _, hrow⟩
  have hγ : gammaParam M α < 0 := by rw [gammaParam_def]; linarith
  have hn_pos : 0 < ∑ p : Fin M, c a p := by
    by_contra h0; push Not at h0
    have hcz : ∀ p, c a p = 0 := fun p ↦
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ p)).trans
        h0)
    obtain ⟨p, hp⟩ := ha; apply hp; simp [hrow a p, biasedRow_apply, hcz]
  have hcq_le : (c a q : ℝ) ≤ ((∑ p : Fin M, c a p : ℕ) : ℝ) := by
    exact_mod_cast Finset.single_le_sum (f := c a) (fun _ _ ↦ Nat.zero_le _) (mem_univ q)
  have hn_pos_r : (1 : ℝ) ≤ ((∑ p : Fin M, c a p : ℕ) : ℝ) := by exact_mod_cast hn_pos
  rw [hrow a q, biasedRow_apply]
  by_cases h1γ : 0 ≤ 1 + gammaParam M α
  · have : 0 ≤ (c a q : ℝ) * (1 + gammaParam M α) := mul_nonneg (Nat.cast_nonneg _) h1γ
    nlinarith
  · push Not at h1γ
    have hid : (c a q : ℝ) * (1 + gammaParam M α) -
          gammaParam M α * ((∑ p : Fin M, c a p : ℕ) : ℝ) =
        -(1 + gammaParam M α) * (((∑ p : Fin M, c a p : ℕ) : ℝ) - (c a q : ℝ)) +
          ((∑ p : Fin M, c a p : ℕ) : ℝ) := by ring
    rw [hid]; nlinarith

theorem biasedConsensusSet_eq_empty_of_gt_inv_sub {N M : ℕ} (hM : 2 ≤ M)
    {α : ℝ} (hα : 1 / ((M : ℝ) - 1) < α) (o : Fin M) :
    biasedConsensusSet N M α o = ∅ := by
  ext u; simp only [Set.mem_empty_iff_false, iff_false]; intro hu
  rcases mem_biasedConsensusSet_iff.mp hu with ⟨huS, hu0, _, hneg⟩
  obtain ⟨a, p₀, hap₀⟩ : ∃ (a : Fin N) (p : Fin M), u a p ≠ 0 := by
    by_contra hnone; push Not at hnone; exact hu0 (Matrix.ext hnone)
  obtain ⟨q, hqo⟩ : ∃ q : Fin M, q ≠ o := by
    refine ⟨⟨if o.1 = 0 then 1 else 0, by have := hM; split_ifs <;> omega⟩, fun h ↦ ?_⟩
    have hv := congrArg Fin.val h; dsimp at hv; split_ifs at hv <;> omega
  linarith [biasedStateSpace_pos_of_gt_inv_sub hα huS ⟨p₀, hap₀⟩ q, hneg a q hqo]

/-- Degenerate high-bias remark (`Penafiel_Laxa_arxiv.tex:254–255, 292`): when
`α ≥ 1 + 1 / (M - 1)`, any expression increases social pressure toward off-opinions `p ≠ o` by
at least as much as toward the expressed opinion `o` (and strictly more when `α > 1 + 1 / (M - 1)`).
-/
theorem biasOp_offOpinion_ge_of_ge_one_add {N M : ℕ} {α : ℝ}
    (hα : 1 + 1 / ((M : ℝ) - 1) ≤ α) (a : Fin N) (o : Fin M) (u : Matrix (Fin N) (Fin M) ℝ)
    {b : Fin N} (hb : b ≠ a) {p : Fin M} (hp : p ≠ o) :
    biasOp α a o u b o - u b o ≤ biasOp α a o u b p - u b p ∧
      (1 + 1 / ((M : ℝ) - 1) < α →
        biasOp α a o u b o - u b o < biasOp α a o u b p - u b p) := by
  simp only [biasOp_apply, ite_eq_right_iff.mpr fun h ↦ absurd h hb, ite_true,
    ite_eq_right_iff.mpr fun h ↦ absurd h hp]
  constructor <;> [skip; intro hlt] <;> linarith

end Papers.arxiv_2607_19651
