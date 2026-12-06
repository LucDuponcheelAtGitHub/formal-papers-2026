module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sharang M. Sriramu, Lampros Gavalakis,
   Ioannis Kontoyiannis, Aaron B. Wagner, "Polarization on Bounded Euclidean Spaces and More
   General Compact Groups", arXiv:2610.32760 (v1), https://arxiv.org/abs/2610.32760. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_32760.PolarTransform
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.UniformIntegrable

import Mathlib.Analysis.PSeries

/-!
# Finite-Blocklength Polarization Bound (`Theorem 1`) and Almost-Sure Convergence

This module proves the main theorem (`Theorem 1`) and `Remark 4` of Sriramu,
Gavalakis, Kontoyiannis, and Wagner (`arXiv:2610.32760v1`) unconditionally under standard Lean
axioms:

1. **Finite-$n$ polarization rate (`Theorem 1`)**: For a standard Borel source
   alphabet `X`, a connected compact metrizable abelian group `Y` (modeled by a compact,
   Hausdorff, second-countable, connected topological additive group), a joint probability
   distribution `P` on `X × Y` with `-∞ < h(Y | X) ≤ 0`, any `n > 1`, and any
   `0 < ε < min (-h(Y | X)) (1 / 8)`,
   `|\{i : -h(U_i | U_1^{i-1}, X^N) ≥ ε\}| / 2^n ≤ 4 (-h(Y | X))^{1/6} / (n ε^{10})^{1/12}`,
   where `N = 2^n` and `U^N = Y^N B_N [[1,0],[1,1]]^{\otimes n}`.
2. **Almost-sure convergence to `0` and failure of `L¹` / uniform integrability (`Remark 4`)**:
   The negentropy martingale `(I_k)_{k ≥ 0}` converges almost surely to `0`, whereas for `I_0 > 0`
   it does not converge in `L¹` (`eLpNorm · 1`) and is not uniformly integrable.

## Main declarations

- `Papers.arxiv_2610_32760.hitTime`, `Papers.arxiv_2610_32760.stoppedWalk`: bounded
  discrete-time hitting times along the Bernoulli negentropy walk and stopped martingales.
- `Papers.arxiv_2610_32760.integral_stoppedWalk`: optional stopping identity
  `E[I_{τ ∧ N}] = I_0`.
- `Papers.arxiv_2610_32760.sum_sq_stoppedWalk_increments_le`: orthogonality of stopped
  martingale increments `∑_{i=0}^K E[(J_{i+1} - J_i)^2] ≤ E[J_{K+1}^2]`.
- `Papers.arxiv_2610_32760.polar_rate_bound`: channel-level polarization bound
  `Pr(I_n ≥ ε) ≤ 4 I(W)^{1/6} / (n ε^{10})^{1/12}`.
- `Papers.arxiv_2610_32760.thm_main`: **`Theorem 1`** for `N = 2^n` i.i.d.
  pairs `(X^N, Y^N) ~ P^{\otimes N}`.
- `Papers.arxiv_2610_32760.ae_tendsto_negEntropyWalk_zero`,
  `Papers.arxiv_2610_32760.not_tendsto_eLpNorm_negEntropyWalk`,
  `Papers.arxiv_2610_32760.not_uniformIntegrable_negEntropyWalk`: **`Remark 4`**.

## Source correspondence

Corresponds to `template_ITW_2027.tex`, Sections III–IV:
- `Theorem 1` (Equation (8)): `Papers.arxiv_2610_32760.thm_main`,
  `Papers.arxiv_2610_32760.polar_rate_bound`.
- Equations (28)–(44): stopping-time bounds in Section
  `StoppingTimes` and `MainRateBound`.
- `Remark 4`: `Papers.arxiv_2610_32760.ae_tendsto_negEntropyWalk_zero`,
  `Papers.arxiv_2610_32760.not_tendsto_eLpNorm_negEntropyWalk`,
  `Papers.arxiv_2610_32760.not_uniformIntegrable_negEntropyWalk`.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory Filter Set
open scoped ENNReal NNReal Topology ProbabilityTheory BigOperators

namespace Papers.arxiv_2610_32760

open scoped Papers.arxiv_2610_32760 Papers.arxiv_2610_32760.Channel

universe u v

section StoppingTimes

variable {Y : Type v} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]

/-- Discrete-time hitting time of `Q` along `negEntropyWalk W`, capped at horizon `N : ℕ`:
returns the least `k < N` with `Q (negEntropyWalk W k ω)` if one exists, and `N` otherwise. -/
@[nolint defsWithUnderscore]
noncomputable def hitTime (Q : ℝ → Prop) [DecidablePred Q] (W : Channel.{u, v} Y) [Nonempty Y] :
    (N : ℕ) → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | N + 1, ω =>
      let t := hitTime Q W N ω
      if t < N then t else if Q (negEntropyWalk W N ω) then N else N + 1

/-- Stopped negentropy process `I_{τ_N ∧ N}` evaluated at `hitTime Q W N`. -/
@[nolint defsWithUnderscore]
noncomputable def stoppedWalk (Q : ℝ → Prop) [DecidablePred Q] (W : Channel.{u, v} Y) [Nonempty Y]
    (N : ℕ) (ω : ℕ → Bool) : ℝ :=
  negEntropyWalk W (hitTime Q W N ω) ω

/-- Active event `{ω | hitTime Q W N ω = N ∧ ¬ Q (negEntropyWalk W N ω)}` on which the stopped
walk advances from step `N` to step `N + 1`. -/
@[nolint defsWithUnderscore]
def activeSet (Q : ℝ → Prop) [DecidablePred Q] (W : Channel.{u, v} Y) [Nonempty Y] (N : ℕ) :
    Set (ℕ → Bool) :=
  {ω | hitTime Q W N ω = N ∧ ¬ Q (negEntropyWalk W N ω)}

theorem hitTime_le (Q : ℝ → Prop) [DecidablePred Q] (W : Channel.{u, v} Y) [Nonempty Y] :
    ∀ (N : ℕ) (ω : ℕ → Bool), hitTime Q W N ω ≤ N := by
  intro N
  induction N with
  | zero => intro ω; show hitTime Q W 0 ω ≤ 0; exact le_rfl
  | succ N ih =>
      intro ω
      dsimp only [hitTime]
      split_ifs
      · exact Nat.le_succ_of_le (ih ω)
      · exact Nat.le_succ N
      · exact le_rfl

theorem hitTime_lt_iff (Q : ℝ → Prop) [DecidablePred Q] (W : Channel.{u, v} Y) [Nonempty Y] :
    ∀ (N : ℕ) (ω : ℕ → Bool), hitTime Q W N ω < N ↔ ∃ j < N, Q (negEntropyWalk W j ω) := by
  intro N
  induction N with
  | zero => intro _; simp [hitTime]
  | succ N ih =>
      intro ω
      dsimp only [hitTime]
      split_ifs with hlt hQ
      · constructor
        · intro _
          rcases (ih ω).mp hlt with ⟨j, hjN, hjQ⟩
          exact ⟨j, Nat.lt_succ_of_lt hjN, hjQ⟩
        · intro _
          exact Nat.lt_succ_of_lt hlt
      · constructor
        · intro _
          exact ⟨N, Nat.lt_succ_self N, hQ⟩
        · intro _
          exact Nat.lt_succ_self N
      · constructor
        · intro h
          exact absurd h (lt_irrefl _)
        · rintro ⟨j, hj, hjQ⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjN | rfl
          · exact absurd ((ih ω).mpr ⟨j, hjN, hjQ⟩) hlt
          · exact absurd hjQ hQ

theorem hitTime_eq_self_iff (Q : ℝ → Prop) [DecidablePred Q] (W : Channel.{u, v} Y) [Nonempty Y]
    (N : ℕ) (ω : ℕ → Bool) :
    hitTime Q W N ω = N ↔ ∀ j < N, ¬ Q (negEntropyWalk W j ω) := by
  have hle := hitTime_le Q W N ω
  constructor
  · intro heq j hj hQ
    have hlt := (hitTime_lt_iff Q W N ω).mpr ⟨j, hj, hQ⟩
    omega
  · intro hall
    by_contra hne
    have hlt : hitTime Q W N ω < N := lt_of_le_of_ne hle hne
    rcases (hitTime_lt_iff Q W N ω).mp hlt with ⟨j, hj, hQ⟩
    exact hall j hj hQ

theorem Q_of_hitTime_lt (Q : ℝ → Prop) [DecidablePred Q] (W : Channel.{u, v} Y) [Nonempty Y] :
    ∀ (N : ℕ) (ω : ℕ → Bool), hitTime Q W N ω < N → Q (negEntropyWalk W (hitTime Q W N ω) ω) := by
  intro N
  induction N with
  | zero => intro ω h; exact absurd (show hitTime Q W 0 ω < 0 from h) (Nat.not_lt_zero _)
  | succ N ih =>
      intro ω h
      dsimp only [hitTime] at h ⊢
      split_ifs at h ⊢ with hlt hQ
      · exact ih ω hlt
      · exact hQ
      · exact absurd h (lt_irrefl (N + 1))

theorem not_Q_of_lt_hitTime (Q : ℝ → Prop) [DecidablePred Q] (W : Channel.{u, v} Y) [Nonempty Y] :
    ∀ (N : ℕ) (ω : ℕ → Bool) {j : ℕ}, j < hitTime Q W N ω → ¬ Q (negEntropyWalk W j ω)
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | N + 1, ω, j, hj => by
      dsimp only [hitTime] at hj
      split_ifs at hj with hlt hQ
      · exact not_Q_of_lt_hitTime Q W N ω hj
      · have heq : hitTime Q W N ω = N :=
          le_antisymm (hitTime_le Q W N ω) (Nat.not_lt.mp hlt)
        exact (hitTime_eq_self_iff Q W N ω).mp heq j hj
      · have heq : hitTime Q W N ω = N :=
          le_antisymm (hitTime_le Q W N ω) (Nat.not_lt.mp hlt)
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjN | rfl
        · exact (hitTime_eq_self_iff Q W N ω).mp heq j hjN
        · exact hQ

theorem hitTime_eq_of_le_of_lt (Q : ℝ → Prop) [DecidablePred Q] (W : Channel.{u, v} Y) [Nonempty Y]
    {K : ℕ} : ∀ {N : ℕ}, K ≤ N → ∀ ω : ℕ → Bool, hitTime Q W K ω < K →
      hitTime Q W N ω = hitTime Q W K ω
  | 0, hK0, _, hlt => by
      have : K = 0 := Nat.eq_zero_of_le_zero hK0
      subst this
      exact absurd hlt (Nat.not_lt_zero _)
  | N + 1, hKN1, ω, hlt => by
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hKN1) with hKN | rfl
      · have hle : K ≤ N := Nat.lt_succ_iff.mp hKN
        have ih := hitTime_eq_of_le_of_lt Q W hle ω hlt
        dsimp only [hitTime]
        split_ifs with hlt' hQ'
        · exact ih
        · exact absurd (ih ▸ lt_of_lt_of_le hlt hle) hlt'
        · exact absurd (ih ▸ lt_of_lt_of_le hlt hle) hlt'
      · rfl

theorem min_hitTime_eq (Q : ℝ → Prop) [DecidablePred Q] (W : Channel.{u, v} Y) [Nonempty Y]
    {K N : ℕ} (hKN : K ≤ N) (ω : ℕ → Bool) :
    min (hitTime Q W N ω) K = hitTime Q W K ω := by
  by_cases hlt : hitTime Q W K ω < K
  · rw [hitTime_eq_of_le_of_lt Q W hKN ω hlt]
    exact min_eq_left (le_of_lt hlt)
  · have heq : hitTime Q W K ω = K :=
      le_antisymm (hitTime_le Q W K ω) (Nat.not_lt.mp hlt)
    have hge : K ≤ hitTime Q W N ω := by
      by_contra hltN
      have hQ := Q_of_hitTime_lt Q W N ω (lt_of_lt_of_le (Nat.not_le.mp hltN) hKN)
      exact (hitTime_eq_self_iff Q W K ω).mp heq _ (Nat.not_le.mp hltN) hQ
    rw [min_eq_right hge, heq]

theorem measurableSet_negEntropyWalk_pred (W : Channel.{u, v} Y) [Nonempty Y] (N : ℕ)
    (P : ℝ → Prop) :
    MeasurableSet[prefixFiltration N] {ω | P (negEntropyWalk W N ω)} :=
  ⟨{b : Fin N → Bool | P (W.treeChannel b).negEntropy}, .of_discrete, rfl⟩

theorem measurableSet_hitTime_eq (Q : ℝ → Prop) [DecidablePred Q]
    (W : Channel.{u, v} Y) [Nonempty Y] :
    ∀ (N k : ℕ), MeasurableSet[prefixFiltration N] {ω | hitTime Q W N ω = k}
  | 0, k => by
      by_cases hk : 0 = k
      · have hset : {ω : ℕ → Bool | hitTime Q W 0 ω = k} = Set.univ := by
          ext ω; simp [hitTime, hk]
        rw [hset]; exact @MeasurableSet.univ _ (prefixFiltration 0)
      · have hset : {ω : ℕ → Bool | hitTime Q W 0 ω = k} = ∅ := by
          ext ω; simp [hitTime, hk]
        rw [hset]; exact @MeasurableSet.empty _ (prefixFiltration 0)
  | N + 1, k => by
      classical
      have hN : MeasurableSet[prefixFiltration N] {ω | hitTime Q W N ω = N} :=
        measurableSet_hitTime_eq Q W N N
      have hnotQ : MeasurableSet[prefixFiltration N] {ω | ¬ Q (negEntropyWalk W N ω)} :=
        @MeasurableSet.compl _ _ (prefixFiltration N) (measurableSet_negEntropyWalk_pred W N Q)
      have hA : MeasurableSet[prefixFiltration N] (activeSet Q W N) :=
        @MeasurableSet.inter _ (prefixFiltration N) _ _ hN hnotQ
      have hstep : ∀ ω, hitTime Q W (N + 1) ω =
          if ω ∈ activeSet Q W N then N + 1 else hitTime Q W N ω := by
        intro ω
        by_cases hA : ω ∈ activeSet Q W N
        · rcases hA with ⟨heq, hnotQ_ω⟩
          have hlhs : hitTime Q W (N + 1) ω = N + 1 := by
            dsimp only [hitTime]
            split_ifs with hlt
            · omega
            · rfl
          rw [hlhs]
          exact (ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨heq, hnotQ_ω⟩ hnot).symm
        · have hlhs : hitTime Q W (N + 1) ω = hitTime Q W N ω := by
            dsimp only [hitTime]
            split_ifs with hlt hQ
            · rfl
            · exact (le_antisymm (hitTime_le Q W N ω) (Nat.not_lt.mp hlt)).symm
            · have hmem : ω ∈ activeSet Q W N :=
                show hitTime Q W N ω = N ∧ ¬ Q (negEntropyWalk W N ω) from
                  ⟨le_antisymm (hitTime_le Q W N ω) (Nat.not_lt.mp hlt), hQ⟩
              exact absurd hmem hA
          rw [hlhs]
          exact (ite_eq_right_iff.mpr fun hmem ↦ absurd hmem hA).symm
      by_cases hk : k = N + 1
      · subst hk
        have hset : {ω | hitTime Q W (N + 1) ω = N + 1} = activeSet Q W N := by
          ext ω
          simp only [Set.mem_ofPred_eq, hstep ω]
          by_cases hω : ω ∈ activeSet Q W N
          · simp [hω]
          · have hle := hitTime_le Q W N ω
            simp only [hω, ↓reduceIte, iff_false]
            omega
        rw [hset]
        exact prefixFiltration.mono (Nat.le_succ N) _ hA
      · have hset : {ω | hitTime Q W (N + 1) ω = k} =
            {ω | hitTime Q W N ω = k} \ activeSet Q W N := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_sdiff, hstep ω]
          by_cases hω : ω ∈ activeSet Q W N
          · simp [hω, Ne.symm hk]
          · simp [hω]
        rw [hset]
        exact prefixFiltration.mono (Nat.le_succ N) _
          (@MeasurableSet.diff _ (prefixFiltration N) _ _ (measurableSet_hitTime_eq Q W N k) hA)

theorem measurableSet_activeSet (Q : ℝ → Prop) [DecidablePred Q] (W : Channel.{u, v} Y) [Nonempty Y]
    (N : ℕ) :
    MeasurableSet[prefixFiltration N] (activeSet Q W N) :=
  @MeasurableSet.inter _ (prefixFiltration N) _ _ (measurableSet_hitTime_eq Q W N N)
    (@MeasurableSet.compl _ _ (prefixFiltration N) (measurableSet_negEntropyWalk_pred W N Q))

private lemma stronglyMeasurable_finset_sum {m : MeasurableSpace (ℕ → Bool)} {ι : Type*}
    (s : Finset ι) {f : ι → (ℕ → Bool) → ℝ} (hf : ∀ i ∈ s, StronglyMeasurable[m] (f i)) :
    StronglyMeasurable[m] (fun ω ↦ ∑ i ∈ s, f i ω) :=
  Finset.stronglyMeasurable_fun_sum s hf

theorem stronglyAdapted_stoppedWalk (Q : ℝ → Prop) [DecidablePred Q] (W : Channel.{u, v} Y)
    [Nonempty Y] :
    StronglyAdapted prefixFiltration (stoppedWalk Q W) := by
  intro N
  have heq : stoppedWalk Q W N =
      fun ω ↦ ∑ k ∈ Finset.range (N + 1),
        ({ω | hitTime Q W N ω = k} : Set (ℕ → Bool)).indicator (negEntropyWalk W k) ω := by
    ext ω
    rw [stoppedWalk, Finset.sum_eq_single (hitTime Q W N ω)]
    · simp
    · intro k _ hne
      simp [Set.indicator_of_notMem, Ne.symm hne]
    · intro hnot
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hitTime_le Q W N ω))) hnot
  rw [heq]
  refine stronglyMeasurable_finset_sum _ fun k hk ↦ ?_
  have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hmeas_set : MeasurableSet[prefixFiltration N] {ω | hitTime Q W N ω = k} :=
    measurableSet_hitTime_eq Q W N k
  have hsm_k : StronglyMeasurable[prefixFiltration N] (negEntropyWalk W k) :=
    (stronglyAdapted_negEntropyWalk W k).mono (prefixFiltration.mono hkN)
  exact hsm_k.indicator hmeas_set

theorem integrable_stoppedWalk (Q : ℝ → Prop) [DecidablePred Q] (W : Channel.{u, v} Y) [Nonempty Y]
    (N : ℕ) :
    Integrable (stoppedWalk Q W N) bernoulliSeqMeasure := by
  let C : ℝ := ∑ k ∈ Finset.range (N + 1), ∑ b : Fin k → Bool, |(W.treeChannel b).negEntropy|
  refine Integrable.of_bound
    ((stronglyAdapted_stoppedWalk Q W N).mono (prefixFiltration.le N)).aestronglyMeasurable
    C (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, stoppedWalk]
  have h1 : |(W.treeChannel (prefixProj (hitTime Q W N ω) ω)).negEntropy| ≤
      ∑ b : Fin (hitTime Q W N ω) → Bool, |(W.treeChannel b).negEntropy| :=
    Finset.single_le_sum
      (f := fun b : Fin (hitTime Q W N ω) → Bool ↦ |(W.treeChannel b).negEntropy|)
      (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
  have h2 : (∑ b : Fin (hitTime Q W N ω) → Bool, |(W.treeChannel b).negEntropy|) ≤ C :=
    Finset.single_le_sum
      (f := fun k ↦ ∑ b : Fin k → Bool, |(W.treeChannel b).negEntropy|)
      (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hitTime_le Q W N ω)))
  exact h1.trans h2

theorem stoppedWalk_nonneg (Q : ℝ → Prop) [DecidablePred Q] (W : Channel.{u, v} Y) [Nonempty Y]
    (N : ℕ) (ω : ℕ → Bool) :
    0 ≤ stoppedWalk Q W N ω := by
  rw [stoppedWalk]
  exact Channel.negEntropy_nonneg (W.treeChannel _)

theorem stoppedWalk_succ_sub (Q : ℝ → Prop) [DecidablePred Q] (W : Channel.{u, v} Y) [Nonempty Y]
    (N : ℕ) (ω : ℕ → Bool) :
    stoppedWalk Q W (N + 1) ω - stoppedWalk Q W N ω =
      (activeSet Q W N).indicator
        (fun ω ↦ negEntropyWalk W (N + 1) ω - negEntropyWalk W N ω) ω := by
  dsimp only [stoppedWalk]
  by_cases hA : ω ∈ activeSet Q W N
  · rcases hA with ⟨heq, hnotQ⟩
    have hsucc : hitTime Q W (N + 1) ω = N + 1 := by
      dsimp only [hitTime]
      split_ifs with hlt
      · omega
      · rfl
    rw [hsucc, heq, Set.indicator_of_mem (show ω ∈ activeSet Q W N from ⟨heq, hnotQ⟩)]
  · have hsame : hitTime Q W (N + 1) ω = hitTime Q W N ω := by
      dsimp only [hitTime]
      split_ifs with hlt hQ
      · rfl
      · exact (le_antisymm (hitTime_le Q W N ω) (Nat.not_lt.mp hlt)).symm
      · have hmem : ω ∈ activeSet Q W N :=
          show hitTime Q W N ω = N ∧ ¬ Q (negEntropyWalk W N ω) from
            ⟨le_antisymm (hitTime_le Q W N ω) (Nat.not_lt.mp hlt), hQ⟩
        exact absurd hmem hA
    rw [hsame, sub_self, Set.indicator_of_notMem hA]

/-- **Optional stopping** for bounded discrete-time hitting times along `negEntropyWalk W`. -/
theorem integral_stoppedWalk (Q : ℝ → Prop) [DecidablePred Q] (W : Channel.{u, v} Y) [Nonempty Y]
    (hfin : W.condKlDiv ≠ ⊤) :
    ∀ N : ℕ, ∫ ω, stoppedWalk Q W N ω ∂bernoulliSeqMeasure = W.negEntropy
  | 0 => by
      have heq : stoppedWalk Q W 0 = fun _ ↦ W.negEntropy := by
        ext ω
        simp [stoppedWalk, hitTime, Channel.treeChannel_zero]
      rw [heq, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
  | N + 1 => by
      have hm := martingale_negEntropyWalk W hfin
      have hA_meas : MeasurableSet (activeSet Q W N) :=
        prefixFiltration.le N _ (measurableSet_activeSet Q W N)
      have hdiff_int : ∫ ω, (stoppedWalk Q W (N + 1) ω - stoppedWalk Q W N ω)
          ∂bernoulliSeqMeasure = 0 := by
        have hfun : (fun ω ↦ stoppedWalk Q W (N + 1) ω - stoppedWalk Q W N ω) =
            (activeSet Q W N).indicator
              (fun ω ↦ negEntropyWalk W (N + 1) ω - negEntropyWalk W N ω) :=
          funext (stoppedWalk_succ_sub Q W N)
        rw [hfun, integral_indicator hA_meas,
          integral_sub (integrable_negEntropyWalk W (N + 1)).integrableOn
            (integrable_negEntropyWalk W N).integrableOn,
          hm.setIntegral_eq (Nat.le_succ N) (measurableSet_activeSet Q W N), sub_self]
      have hsub := integral_sub (integrable_stoppedWalk Q W (N + 1)) (integrable_stoppedWalk Q W N)
      linarith only [hdiff_int, hsub, integral_stoppedWalk Q W hfin N]

private lemma integrable_sq_of_bounded {f : (ℕ → Bool) → ℝ}
    (hf : Integrable f bernoulliSeqMeasure) {B : ℝ} (hB : ∀ ω, |f ω| ≤ B) :
    Integrable (fun ω ↦ (f ω) ^ 2) bernoulliSeqMeasure := by
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB (fun _ ↦ false))
  refine Integrable.of_bound (hf.aestronglyMeasurable.pow 2) (B ^ 2) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hB ω) 2

private lemma integrable_stoppedWalk_sq (Q : ℝ → Prop) [DecidablePred Q] (W : Channel.{u, v} Y)
    [Nonempty Y] (N : ℕ) :
    Integrable (fun ω ↦ (stoppedWalk Q W N ω) ^ 2) bernoulliSeqMeasure := by
  let B : ℝ := ∑ k ∈ Finset.range (N + 1), ∑ b : Fin k → Bool, |(W.treeChannel b).negEntropy|
  refine integrable_sq_of_bounded (integrable_stoppedWalk Q W N) (B := B) fun ω ↦ ?_
  rw [stoppedWalk]
  exact (Finset.single_le_sum
    (f := fun b : Fin (hitTime Q W N ω) → Bool ↦ |(W.treeChannel b).negEntropy|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)).trans
    (Finset.single_le_sum
      (f := fun k ↦ ∑ b : Fin k → Bool, |(W.treeChannel b).negEntropy|)
      (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (hitTime_le Q W N ω))))

private lemma integral_stoppedWalk_sq_succ (Q : ℝ → Prop) [DecidablePred Q] (W : Channel.{u, v} Y)
    [Nonempty Y] (hfin : W.condKlDiv ≠ ⊤) (N : ℕ) :
    ∫ ω, (stoppedWalk Q W (N + 1) ω) ^ 2 ∂bernoulliSeqMeasure =
      (∫ ω, (stoppedWalk Q W N ω) ^ 2 ∂bernoulliSeqMeasure) +
        (∫ ω, (stoppedWalk Q W (N + 1) ω - stoppedWalk Q W N ω) ^ 2 ∂bernoulliSeqMeasure) := by
  classical
  have hm := martingale_negEntropyWalk W hfin
  have hA_filt : MeasurableSet[prefixFiltration N] (activeSet Q W N) :=
    measurableSet_activeSet Q W N
  rcases hA_filt with ⟨S, _, hS_eq⟩
  let Sfin : Finset (Fin N → Bool) := Finset.univ.filter (fun b ↦ b ∈ S)
  have hcyl_meas : ∀ b : Fin N → Bool, MeasurableSet (prefixProj N ⁻¹' {b}) := fun b ↦
    (measurable_prefixProj N) (measurableSet_singleton b)
  have hprod_eq :
      (fun ω ↦ stoppedWalk Q W N ω * (stoppedWalk Q W (N + 1) ω - stoppedWalk Q W N ω)) =
        (activeSet Q W N).indicator
          (fun ω ↦ stoppedWalk Q W N ω *
            (negEntropyWalk W (N + 1) ω - negEntropyWalk W N ω)) := by
    ext ω
    rw [stoppedWalk_succ_sub Q W N ω]
    by_cases hω : ω ∈ activeSet Q W N
    · simp [hω]
    · simp [hω]
  have hrew :
      (fun ω ↦ stoppedWalk Q W N ω * (stoppedWalk Q W (N + 1) ω - stoppedWalk Q W N ω)) =
        fun ω ↦ ∑ b ∈ Sfin, (prefixProj N ⁻¹' {b}).indicator
          (fun ω ↦ (W.treeChannel b).negEntropy *
            (negEntropyWalk W (N + 1) ω - negEntropyWalk W N ω)) ω := by
    ext ω
    rw [funext_iff.mp hprod_eq ω]
    by_cases hω : ω ∈ activeSet Q W N
    · have hJN : stoppedWalk Q W N ω = (W.treeChannel (prefixProj N ω)).negEntropy := by
        rw [stoppedWalk, hω.1]
        rfl
      rw [Set.indicator_of_mem hω, hJN, Finset.sum_eq_single (prefixProj N ω)]
      · simp
      · intro b _ hne
        simp [Set.indicator_of_notMem, Ne.symm hne]
      · intro hnot
        have hmem : prefixProj N ω ∈ S := by
          change ω ∈ prefixProj N ⁻¹' S
          rw [hS_eq]
          exact hω
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩) hnot
    · rw [Set.indicator_of_notMem hω]
      symm
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      rw [Set.indicator_of_notMem]
      intro hmem_b
      have hmemS : prefixProj N ω ∈ S := by
        have hbS : b ∈ S := (Finset.mem_filter.mp hb).2
        have hEq : prefixProj N ω = b := hmem_b
        rwa [hEq]
      have hωA : ω ∈ activeSet Q W N := hS_eq ▸ hmemS
      exact hω hωA
  have hterm_int : ∀ b : Fin N → Bool,
      Integrable ((prefixProj N ⁻¹' {b}).indicator
        (fun ω ↦ (W.treeChannel b).negEntropy *
          (negEntropyWalk W (N + 1) ω - negEntropyWalk W N ω))) bernoulliSeqMeasure :=
    fun b ↦ (((integrable_negEntropyWalk W (N + 1)).sub
      (integrable_negEntropyWalk W N)).const_mul _).indicator (hcyl_meas b)
  have hprod_int : Integrable
      (fun ω ↦ stoppedWalk Q W N ω * (stoppedWalk Q W (N + 1) ω - stoppedWalk Q W N ω))
      bernoulliSeqMeasure := by
    rw [hrew]
    exact integrable_finsetSum Sfin fun b _ ↦ hterm_int b
  have hcross : ∫ ω, stoppedWalk Q W N ω * (stoppedWalk Q W (N + 1) ω - stoppedWalk Q W N ω)
      ∂bernoulliSeqMeasure = 0 := by
    rw [hrew, integral_finsetSum Sfin (fun b _ ↦ hterm_int b)]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [integral_indicator (hcyl_meas b), integral_const_mul,
      integral_sub (integrable_negEntropyWalk W (N + 1)).integrableOn
        (integrable_negEntropyWalk W N).integrableOn,
      hm.setIntegral_eq (Nat.le_succ N) ⟨{b}, .of_discrete, rfl⟩, sub_self, mul_zero]
  have hinc_int : Integrable (fun ω ↦ (stoppedWalk Q W (N + 1) ω - stoppedWalk Q W N ω) ^ 2)
      bernoulliSeqMeasure := by
    let B : ℝ := (∑ k ∈ Finset.range (N + 2), ∑ b : Fin k → Bool,
        |(W.treeChannel b).negEntropy|) +
      (∑ k ∈ Finset.range (N + 1), ∑ b : Fin k → Bool, |(W.treeChannel b).negEntropy|)
    refine integrable_sq_of_bounded
      ((integrable_stoppedWalk Q W (N + 1)).sub (integrable_stoppedWalk Q W N)) (B := B) fun ω ↦ ?_
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [stoppedWalk]
      exact (Finset.single_le_sum
        (f := fun b : Fin (hitTime Q W (N + 1) ω) → Bool ↦ |(W.treeChannel b).negEntropy|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)).trans
        (Finset.single_le_sum
          (f := fun k ↦ ∑ b : Fin k → Bool, |(W.treeChannel b).negEntropy|)
          (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (hitTime_le Q W (N + 1) ω))))
    · rw [stoppedWalk]
      exact (Finset.single_le_sum
        (f := fun b : Fin (hitTime Q W N ω) → Bool ↦ |(W.treeChannel b).negEntropy|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)).trans
        (Finset.single_le_sum
          (f := fun k ↦ ∑ b : Fin k → Bool, |(W.treeChannel b).negEntropy|)
          (fun k _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le (hitTime_le Q W N ω))))
  have hid : (fun ω ↦ (stoppedWalk Q W (N + 1) ω) ^ 2) =
      fun ω ↦ (stoppedWalk Q W N ω) ^ 2 + (stoppedWalk Q W (N + 1) ω - stoppedWalk Q W N ω) ^ 2 +
        2 * (stoppedWalk Q W N ω * (stoppedWalk Q W (N + 1) ω - stoppedWalk Q W N ω)) :=
    funext fun ω ↦ by ring
  have hsum1_int : Integrable (fun ω ↦ (stoppedWalk Q W N ω) ^ 2 +
      (stoppedWalk Q W (N + 1) ω - stoppedWalk Q W N ω) ^ 2) bernoulliSeqMeasure :=
    (integrable_stoppedWalk_sq Q W N).add hinc_int
  have h1 := integral_add (integrable_stoppedWalk_sq Q W N) hinc_int
  have h2 := integral_add hsum1_int (hprod_int.const_mul 2)
  rw [hid, h2, h1, integral_const_mul, hcross, mul_zero, add_zero]

/-- **Orthogonality of stopped martingale increments**:
`∑_{i=0}^K E[(J_{i+1} - J_i)^2] ≤ E[J_{K+1}^2]`. -/
theorem sum_sq_stoppedWalk_increments_le (Q : ℝ → Prop) [DecidablePred Q] (W : Channel.{u, v} Y)
    [Nonempty Y] (hfin : W.condKlDiv ≠ ⊤) :
    ∀ K : ℕ,
      (∑ i ∈ Finset.range (K + 1),
        ∫ ω, (stoppedWalk Q W (i + 1) ω - stoppedWalk Q W i ω) ^ 2 ∂bernoulliSeqMeasure) ≤
        ∫ ω, (stoppedWalk Q W (K + 1) ω) ^ 2 ∂bernoulliSeqMeasure
  | 0 => by
      rw [Finset.sum_range_one, integral_stoppedWalk_sq_succ Q W hfin 0]
      have hsq0 : 0 ≤ ∫ ω, (stoppedWalk Q W 0 ω) ^ 2 ∂bernoulliSeqMeasure :=
        integral_nonneg fun ω ↦ sq_nonneg _
      linarith only [hsq0]
  | K + 1 => by
      rw [Finset.sum_range_succ, integral_stoppedWalk_sq_succ Q W hfin (K + 1)]
      have ih := sum_sq_stoppedWalk_increments_le Q W hfin K
      linarith only [ih]

end StoppingTimes

section MainRateBound

private lemma rpow_twelve_eq {x : ℝ} (hx : 0 ≤ x) :
    (x ^ ((1 : ℝ) / 12)) ^ (12 : ℕ) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma rpow_twelve_eq' {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (12 : ℕ)) ^ ((1 : ℝ) / 12) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  norm_num

private lemma threshold_bounds {I₀ ε : ℝ} {n : ℕ}
    (hI₀ : 0 < I₀) (hε0 : 0 < ε) (hn : 1 < n)
    (hbig : (4 * I₀ ^ ((1 : ℝ) / 6)) ^ (12 : ℕ) < (n : ℝ) * ε ^ (10 : ℕ)) :
    let M : ℝ := (10 ^ 10 * I₀ ^ 10 * (n : ℝ) * ε ^ 10 / 2312) ^ ((1 : ℝ) / 12)
    let epsTilde : ℝ := (231200 * I₀ ^ 2 * ε ^ 2 / (n : ℝ)) ^ ((1 : ℝ) / 12)
    I₀ < M ∧ epsTilde < ε ∧ 0 < epsTilde ∧ 0 < M ∧
      2312 * M * I₀ / ((n : ℝ) * epsTilde ^ 10) + I₀ / M + epsTilde / ε ≤
        4 * I₀ ^ ((1 : ℝ) / 6) / ((n : ℝ) * ε ^ 10) ^ ((1 : ℝ) / 12) := by
  intro M epsTilde
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one hn)
  have hIpow : (I₀ ^ ((1 : ℝ) / 6)) ^ (12 : ℕ) = I₀ ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hI₀.le]
    norm_num
  have h4pow : (4 * I₀ ^ ((1 : ℝ) / 6)) ^ (12 : ℕ) = 4 ^ 12 * I₀ ^ 2 := by
    rw [mul_pow, hIpow]
  have hbig' : 4 ^ 12 * I₀ ^ 2 < (n : ℝ) * ε ^ 10 := by
    linarith only [hbig, h4pow]
  have hM_arg_pos : 0 < 10 ^ 10 * I₀ ^ 10 * (n : ℝ) * ε ^ 10 / 2312 := by positivity
  have heps_arg_pos : 0 < 231200 * I₀ ^ 2 * ε ^ 2 / (n : ℝ) := by positivity
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hM_arg_pos _
  have heps_pos : 0 < epsTilde := Real.rpow_pos_of_pos heps_arg_pos _
  have hM12 : M ^ 12 = 10 ^ 10 * I₀ ^ 10 * (n : ℝ) * ε ^ 10 / 2312 :=
    rpow_twelve_eq hM_arg_pos.le
  have heps12 : epsTilde ^ 12 = 231200 * I₀ ^ 2 * ε ^ 2 / (n : ℝ) :=
    rpow_twelve_eq heps_arg_pos.le
  -- `I₀ < M`
  have hI₀_lt_M : I₀ < M := by
    have hpow_lt : I₀ ^ 12 < M ^ 12 := by
      rw [hM12]
      have h1 : I₀ ^ 12 * 2312 < 10 ^ 10 * I₀ ^ 10 * (4 ^ 12 * I₀ ^ 2) := by
        have hI12 : 0 < I₀ ^ 12 := pow_pos hI₀ 12
        nlinarith only [hI12]
      have h2 : 10 ^ 10 * I₀ ^ 10 * (4 ^ 12 * I₀ ^ 2) <
          10 ^ 10 * I₀ ^ 10 * ((n : ℝ) * ε ^ 10) := by
        have h10 : 0 < 10 ^ 10 * I₀ ^ 10 := by positivity
        exact mul_lt_mul_of_pos_left hbig' h10
      linarith only [h1, h2]
    exact lt_of_pow_lt_pow_left₀ 12 hM_pos.le hpow_lt
  -- `epsTilde < ε`
  have heps_lt_ε : epsTilde < ε := by
    have hpow_lt : epsTilde ^ 12 < ε ^ 12 := by
      rw [heps12, div_lt_iff₀ hn_pos]
      have h1 : 231200 * I₀ ^ 2 < 4 ^ 12 * I₀ ^ 2 := by
        have hI2 : 0 < I₀ ^ 2 := pow_pos hI₀ 2
        nlinarith only [hI2]
      have h2 : 231200 * I₀ ^ 2 < (n : ℝ) * ε ^ 10 := lt_trans h1 hbig'
      calc 231200 * I₀ ^ 2 * ε ^ 2 < ((n : ℝ) * ε ^ 10) * ε ^ 2 :=
            mul_lt_mul_of_pos_right h2 (pow_pos hε0 2)
        _ = ε ^ 12 * (n : ℝ) := by ring
    exact lt_of_pow_lt_pow_left₀ 12 hε0.le hpow_lt
  -- Algebra for the sum of the three error terms
  let X₀ : ℝ := I₀ ^ ((1 : ℝ) / 6) / ((n : ℝ) * ε ^ 10) ^ ((1 : ℝ) / 12)
  have hX₀_pos : 0 < X₀ := by positivity
  have hX₀_12 : X₀ ^ 12 = I₀ ^ 2 / ((n : ℝ) * ε ^ 10) := by
    dsimp only [X₀]
    rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hI₀.le,
      rpow_twelve_eq (by positivity)]
    norm_num
  have h231200_12 : ((231200 : ℝ) ^ ((1 : ℝ) / 12)) ^ (12 : ℕ) = 231200 :=
    rpow_twelve_eq (by norm_num)
  have hterm2 : I₀ / M = (231200 ^ ((1 : ℝ) / 12) / 10) * X₀ := by
    have hpos_rhs : 0 ≤ (231200 ^ ((1 : ℝ) / 12) / 10) * X₀ := by positivity
    refine (pow_left_inj₀ (by positivity) hpos_rhs (by norm_num : 12 ≠ 0)).mp ?_
    rw [div_pow, mul_pow, div_pow, hX₀_12, hM12, h231200_12]
    field_simp
    norm_num
  have hterm3 : epsTilde / ε = 231200 ^ ((1 : ℝ) / 12) * X₀ := by
    have hpos_rhs : 0 ≤ 231200 ^ ((1 : ℝ) / 12) * X₀ := by positivity
    refine (pow_left_inj₀ (by positivity) hpos_rhs (by norm_num : 12 ≠ 0)).mp ?_
    rw [div_pow, mul_pow, hX₀_12, heps12, h231200_12]
    field_simp
  have hterm1 : 2312 * M * I₀ / ((n : ℝ) * epsTilde ^ 10) = I₀ / M := by
    have hpos_lhs : 0 ≤ 2312 * M * I₀ / ((n : ℝ) * epsTilde ^ 10) := by positivity
    refine (pow_left_inj₀ hpos_lhs (by positivity) (by norm_num : 12 ≠ 0)).mp ?_
    rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, hM12,
      show (epsTilde ^ 10) ^ 12 = (epsTilde ^ 12) ^ 10 by ring, heps12]
    field_simp
    norm_num
  have h231200_le : (231200 : ℝ) ^ ((1 : ℝ) / 12) ≤ 3 := by
    have h3 : (3 : ℝ) = ((3 : ℝ) ^ 12) ^ ((1 : ℝ) / 12) :=
      (rpow_twelve_eq' (by norm_num)).symm
    rw [h3]
    exact Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
  have hsum_le : 2312 * M * I₀ / ((n : ℝ) * epsTilde ^ 10) + I₀ / M + epsTilde / ε ≤ 4 * X₀ := by
    rw [hterm1, hterm2, hterm3]
    calc (231200 ^ ((1 : ℝ) / 12) / 10) * X₀ + (231200 ^ ((1 : ℝ) / 12) / 10) * X₀ +
          231200 ^ ((1 : ℝ) / 12) * X₀
        = ((6 / 5) * 231200 ^ ((1 : ℝ) / 12)) * X₀ := by ring
      _ ≤ ((6 / 5) * 3) * X₀ := by nlinarith only [h231200_le, hX₀_pos]
      _ ≤ 4 * X₀ := by linarith only [hX₀_pos]
  exact ⟨hI₀_lt_M, heps_lt_ε, heps_pos, hM_pos,
    by simpa only [X₀, mul_div_assoc] using hsum_le⟩

variable {Y : Type v} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y]
  [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]

private lemma prefixProj_succ_eq_snoc (i : ℕ) (ω : ℕ → Bool) :
    prefixProj (i + 1) ω = Fin.snoc (prefixProj i ω) (ω i) := by
  ext j
  refine Fin.lastCases ?_ (fun r ↦ ?_) j
  · simp [Fin.snoc]
  · simp [Fin.snoc]

private lemma negEntropyWalk_succ_le_two_mul (W : Channel.{u, v} Y) (hfin : W.condKlDiv ≠ ⊤)
    (i : ℕ) (ω : ℕ → Bool) :
    negEntropyWalk W (i + 1) ω ≤ 2 * negEntropyWalk W i ω := by
  let b := prefixProj i ω
  have hsum := W.sum_treeChannel_negEntropy_snoc hfin b
  have h0 : 0 ≤ (W.treeChannel (Fin.snoc b false)).negEntropy := Channel.negEntropy_nonneg _
  have h1 : 0 ≤ (W.treeChannel (Fin.snoc b true)).negEntropy := Channel.negEntropy_nonneg _
  change (W.treeChannel (prefixProj (i + 1) ω)).negEntropy ≤ 2 * (W.treeChannel b).negEntropy
  rw [prefixProj_succ_eq_snoc i ω]
  cases hbit : ω i
  · linarith only [hsum, h1]
  · linarith only [hsum, h0]

private lemma bound_tau_event [ConnectedSpace Y]
    (W : Channel.{u, v} Y) (hfin : W.condKlDiv ≠ ⊤)
    {M epsTilde : ℝ} (hIM : W.negEntropy < M) (heps0 : 0 < epsTilde) (heps8 : epsTilde < 1 / 8)
    {n : ℕ} (hn : 1 < n) :
    let Qτ : ℝ → Prop := fun x ↦ x ≤ epsTilde ∨ M < x
    bernoulliSeqMeasure.real {ω | hitTime Qτ W n ω = n} ≤
      2312 * M * W.negEntropy / ((n : ℝ) * epsTilde ^ 10) := by
  classical
  intro Qτ
  let K := n - 1
  have hn_eq : n = K + 1 := (Nat.sub_add_cancel (le_of_lt hn)).symm
  have hM0 : 0 < M := lt_of_le_of_lt (Channel.negEntropy_nonneg W) hIM
  -- Step 1: pointwise upper bound `stoppedWalk Qτ W (K + 1) ω ≤ 2 * M`.
  have hJ_le : ∀ ω, stoppedWalk Qτ W (K + 1) ω ≤ 2 * M := by
    intro ω
    dsimp only [stoppedWalk]
    cases ht : hitTime Qτ W (K + 1) ω with
    | zero =>
      have h0 : negEntropyWalk W 0 ω = W.negEntropy := by
        simp [Channel.treeChannel_zero]
      rw [h0]
      linarith only [hIM, hM0]
    | succ m =>
      have hm_lt : m < hitTime Qτ W (K + 1) ω := ht ▸ Nat.lt_succ_self m
      have hnotQ : ¬ Qτ (negEntropyWalk W m ω) := not_Q_of_lt_hitTime Qτ W (K + 1) ω hm_lt
      have hm_le : negEntropyWalk W m ω ≤ M := by
        by_contra hgt
        exact hnotQ (Or.inr (lt_of_not_ge hgt))
      have hstep := negEntropyWalk_succ_le_two_mul W hfin m ω
      linarith only [hm_le, hstep]
  -- Step 2: `E[J_{K+1}^2] ≤ 2 * M * I₀`.
  have hEJ2_le : ∫ ω, (stoppedWalk Qτ W (K + 1) ω) ^ 2 ∂bernoulliSeqMeasure ≤
      2 * M * W.negEntropy := by
    have hpt : ∀ ω, (stoppedWalk Qτ W (K + 1) ω) ^ 2 ≤ (2 * M) * stoppedWalk Qτ W (K + 1) ω :=
      fun ω ↦ by
        have hnn := stoppedWalk_nonneg Qτ W (K + 1) ω
        have hle := hJ_le ω
        nlinarith only [hnn, hle]
    have hint := integral_mono (integrable_stoppedWalk_sq Qτ W (K + 1))
      ((integrable_stoppedWalk Qτ W (K + 1)).const_mul (2 * M)) hpt
    rw [integral_const_mul, integral_stoppedWalk Qτ W hfin (K + 1)] at hint
    exact hint
  -- Step 3: pointwise lower bound on `(J_{i+1} - J_i)^2` on `activeSet Qτ W i`.
  have hinc_ge : ∀ (i : ℕ) (ω : ℕ → Bool),
      (epsTilde ^ 10 / 1156) * (activeSet Qτ W i).indicator (fun _ ↦ (1 : ℝ)) ω ≤
        (stoppedWalk Qτ W (i + 1) ω - stoppedWalk Qτ W i ω) ^ 2 := by
    intro i ω
    rw [stoppedWalk_succ_sub Qτ W i ω]
    by_cases hA : ω ∈ activeSet Qτ W i
    · rw [Set.indicator_of_mem hA, Set.indicator_of_mem hA, mul_one]
      have hnotQ : ¬ Qτ (negEntropyWalk W i ω) := hA.2
      have hge_eps : epsTilde ≤ (W.treeChannel (prefixProj i ω)).negEntropy := by
        by_contra hlt
        exact hnotQ (Or.inl (le_of_lt (lt_of_not_ge hlt)))
      obtain ⟨heq_symm, hstep_jump⟩ :=
        stepwise_bound W hfin heps0 heps8 (prefixProj i ω) hge_eps
      have habs : epsTilde ^ 5 / 34 ≤ |negEntropyWalk W (i + 1) ω - negEntropyWalk W i ω| := by
        change epsTilde ^ 5 / 34 ≤
          |(W.treeChannel (prefixProj (i + 1) ω)).negEntropy -
            (W.treeChannel (prefixProj i ω)).negEntropy|
        rw [prefixProj_succ_eq_snoc i ω]
        cases hbit : ω i
        · have hneg : (W.treeChannel (Fin.snoc (prefixProj i ω) false)).negEntropy -
              (W.treeChannel (prefixProj i ω)).negEntropy ≤ -(epsTilde ^ 5 / 34) := by
            linarith only [hstep_jump]
          have hpos : 0 ≤ epsTilde ^ 5 / 34 := by positivity
          rw [abs_of_nonpos (by linarith only [hneg, hpos])]
          linarith only [hneg]
        · have hpos_diff : epsTilde ^ 5 / 34 ≤
              (W.treeChannel (Fin.snoc (prefixProj i ω) true)).negEntropy -
                (W.treeChannel (prefixProj i ω)).negEntropy := by
            linarith only [heq_symm, hstep_jump]
          rw [abs_of_nonneg (le_trans (by positivity) hpos_diff)]
          exact hpos_diff
      have hsq : (epsTilde ^ 5 / 34) ^ 2 ≤
          |negEntropyWalk W (i + 1) ω - negEntropyWalk W i ω| ^ 2 :=
        pow_le_pow_left₀ (by positivity) habs 2
      rw [sq_abs] at hsq
      have hconst_eq : (epsTilde ^ 5 / 34) ^ 2 = epsTilde ^ 10 / 1156 := by ring
      linarith only [hsq, hconst_eq]
    · rw [Set.indicator_of_notMem hA, Set.indicator_of_notMem hA, mul_zero]
      exact sq_nonneg _
  -- Step 4: sum of active indicators equals `hitTime Qτ W (K + 1) ω`.
  have hsum_ind : ∀ ω,
      (∑ i ∈ Finset.range (K + 1), (activeSet Qτ W i).indicator (fun _ ↦ (1 : ℝ)) ω) =
        (hitTime Qτ W (K + 1) ω : ℝ) := by
    intro ω
    have haux : ∀ m : ℕ,
        (∑ i ∈ Finset.range m, (activeSet Qτ W i).indicator (fun _ ↦ (1 : ℝ)) ω) =
          (hitTime Qτ W m ω : ℝ) := by
      intro m
      induction m with
      | zero => simp [hitTime]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        by_cases hA : ω ∈ activeSet Qτ W m
        · rcases hA with ⟨heq, hnotQ⟩
          have hsucc : hitTime Qτ W (m + 1) ω = m + 1 := by
            dsimp only [hitTime]
            split_ifs with hlt
            · omega
            · rfl
          rw [Set.indicator_of_mem (show ω ∈ activeSet Qτ W m from ⟨heq, hnotQ⟩), hsucc, heq]
          push_cast
          ring
        · have hsame : hitTime Qτ W (m + 1) ω = hitTime Qτ W m ω := by
            dsimp only [hitTime]
            split_ifs with hlt hQ
            · rfl
            · exact (le_antisymm (hitTime_le Qτ W m ω) (Nat.not_lt.mp hlt)).symm
            · have hmem : ω ∈ activeSet Qτ W m :=
                show hitTime Qτ W m ω = m ∧ ¬ Qτ (negEntropyWalk W m ω) from
                  ⟨le_antisymm (hitTime_le Qτ W m ω) (Nat.not_lt.mp hlt), hQ⟩
              exact absurd hmem hA
          rw [Set.indicator_of_notMem hA, hsame, add_zero]
    exact haux (K + 1)
  -- Step 5: integrate and apply Markov's inequality.
  have hA_meas : ∀ i, MeasurableSet (activeSet Qτ W i) := fun i ↦
    prefixFiltration.le i _ (measurableSet_activeSet Qτ W i)
  have hint_ind : ∀ i, Integrable ((activeSet Qτ W i).indicator (fun _ ↦ (1 : ℝ)))
      bernoulliSeqMeasure := fun i ↦
    (integrable_const (1 : ℝ)).indicator (hA_meas i)
  have hint_inc : ∀ i, Integrable (fun ω ↦ (stoppedWalk Qτ W (i + 1) ω - stoppedWalk Qτ W i ω) ^ 2)
      bernoulliSeqMeasure := fun i ↦ by
    have hrew : (fun ω ↦ (stoppedWalk Qτ W (i + 1) ω - stoppedWalk Qτ W i ω) ^ 2) =
        (activeSet Qτ W i).indicator
          (fun ω ↦ (negEntropyWalk W (i + 1) ω - negEntropyWalk W i ω) ^ 2) := by
      ext ω
      rw [stoppedWalk_succ_sub Qτ W i ω]
      by_cases hω : ω ∈ activeSet Qτ W i
      · simp [hω]
      · simp [hω]
    rw [hrew]
    refine Integrable.indicator ?_ (hA_meas i)
    have hdiff := (integrable_negEntropyWalk W (i + 1)).sub (integrable_negEntropyWalk W i)
    let B : ℝ := (∑ b : Fin (i + 1) → Bool, |(W.treeChannel b).negEntropy|) +
      (∑ b : Fin i → Bool, |(W.treeChannel b).negEntropy|)
    refine integrable_sq_of_bounded hdiff (B := B) fun ω ↦ ?_
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · exact Finset.single_le_sum
        (f := fun b : Fin (i + 1) → Bool ↦ |(W.treeChannel b).negEntropy|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
    · exact Finset.single_le_sum
        (f := fun b : Fin i → Bool ↦ |(W.treeChannel b).negEntropy|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ _)
  have hsum_int :
      (epsTilde ^ 10 / 1156) * ∫ ω, (hitTime Qτ W (K + 1) ω : ℝ) ∂bernoulliSeqMeasure ≤
        ∑ i ∈ Finset.range (K + 1),
          ∫ ω, (stoppedWalk Qτ W (i + 1) ω - stoppedWalk Qτ W i ω) ^ 2 ∂bernoulliSeqMeasure := by
    have h1 : (∑ i ∈ Finset.range (K + 1),
          ∫ ω, (epsTilde ^ 10 / 1156) * (activeSet Qτ W i).indicator (fun _ ↦ (1 : ℝ)) ω
            ∂bernoulliSeqMeasure) ≤
        ∑ i ∈ Finset.range (K + 1),
          ∫ ω, (stoppedWalk Qτ W (i + 1) ω - stoppedWalk Qτ W i ω) ^ 2 ∂bernoulliSeqMeasure :=
      Finset.sum_le_sum fun i _ ↦ integral_mono ((hint_ind i).const_mul _) (hint_inc i) (hinc_ge i)
    have h2 : (∑ i ∈ Finset.range (K + 1),
          ∫ ω, (epsTilde ^ 10 / 1156) * (activeSet Qτ W i).indicator (fun _ ↦ (1 : ℝ)) ω
            ∂bernoulliSeqMeasure) =
        (epsTilde ^ 10 / 1156) * ∫ ω, (hitTime Qτ W (K + 1) ω : ℝ) ∂bernoulliSeqMeasure := by
      simp_rw [integral_const_mul]
      rw [← Finset.mul_sum, ← integral_finsetSum _ (fun i _ ↦ hint_ind i)]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun ω ↦ hsum_ind ω)
    linarith only [h1, h2]
  have horth := sum_sq_stoppedWalk_increments_le Qτ W hfin K
  have hEtau : ∫ ω, (hitTime Qτ W n ω : ℝ) ∂bernoulliSeqMeasure ≤
      2312 * M * W.negEntropy / epsTilde ^ 10 := by
    rw [hn_eq]
    have hprod_le :
        (epsTilde ^ 10 / 1156) * ∫ ω, (hitTime Qτ W (K + 1) ω : ℝ) ∂bernoulliSeqMeasure ≤
          2 * M * W.negEntropy :=
      le_trans hsum_int (le_trans horth hEJ2_le)
    have heps10_pos : 0 < epsTilde ^ 10 := pow_pos heps0 10
    rw [le_div_iff₀ heps10_pos]
    linarith only [hprod_le]
  have hhit_int : Integrable (fun ω ↦ (hitTime Qτ W n ω : ℝ)) bernoulliSeqMeasure := by
    have hfun : (fun ω ↦ (hitTime Qτ W n ω : ℝ)) =
        fun ω ↦ ∑ k ∈ Finset.range (n + 1),
          ({ω | hitTime Qτ W n ω = k} : Set (ℕ → Bool)).indicator (fun _ ↦ (k : ℝ)) ω := by
      ext ω
      rw [Finset.sum_eq_single (hitTime Qτ W n ω)]
      · simp
      · intro k _ hne; simp [Set.indicator_of_notMem, Ne.symm hne]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hitTime_le Qτ W n ω))) hnot
    rw [hfun]
    refine integrable_finsetSum _ fun k _ ↦ ?_
    exact (integrable_const (k : ℝ)).indicator
      (prefixFiltration.le n _ (measurableSet_hitTime_eq Qτ W n k))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one hn)
  have hmarkov : (n : ℝ) * bernoulliSeqMeasure.real {ω | (n : ℝ) ≤ (hitTime Qτ W n ω : ℝ)} ≤
      ∫ ω, (hitTime Qτ W n ω : ℝ) ∂bernoulliSeqMeasure :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ Nat.cast_nonneg _) hhit_int (n : ℝ)
  have hset_eq : {ω | hitTime Qτ W n ω = n} = {ω | (n : ℝ) ≤ (hitTime Qτ W n ω : ℝ)} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Nat.cast_le]
    exact ⟨fun h ↦ h.symm.le, fun h ↦ le_antisymm (hitTime_le Qτ W n ω) h⟩
  rw [hset_eq, div_eq_mul_inv, mul_inv, mul_comm (n : ℝ)⁻¹, ← mul_assoc,
    le_mul_inv_iff₀ hn_pos, mul_comm _ (n : ℝ)]
  exact le_trans hmarkov hEtau

private lemma bound_sigma_event (W : Channel.{u, v} Y) (hfin : W.condKlDiv ≠ ⊤)
    {M : ℝ} (hM0 : 0 < M) (n : ℕ) :
    bernoulliSeqMeasure.real {ω | ∃ j ≤ n, M < negEntropyWalk W j ω} ≤ W.negEntropy / M := by
  classical
  let Qσ : ℝ → Prop := fun x ↦ M < x
  have hmarkov : M * bernoulliSeqMeasure.real {ω | M ≤ stoppedWalk Qσ W n ω} ≤
      ∫ ω, stoppedWalk Qσ W n ω ∂bernoulliSeqMeasure :=
    mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun ω ↦ stoppedWalk_nonneg Qσ W n ω)
      (integrable_stoppedWalk Qσ W n) M
  rw [integral_stoppedWalk Qσ W hfin n] at hmarkov
  have hsub : {ω | ∃ j ≤ n, M < negEntropyWalk W j ω} ⊆ {ω | M ≤ stoppedWalk Qσ W n ω} := by
    rintro ω ⟨j, hjn, hjM⟩
    by_cases hlt : hitTime Qσ W n ω < n
    · exact le_of_lt (Q_of_hitTime_lt Qσ W n ω hlt)
    · have heq : hitTime Qσ W n ω = n :=
        le_antisymm (hitTime_le Qσ W n ω) (Nat.not_lt.mp hlt)
      rcases lt_or_eq_of_le hjn with hjn_lt | rfl
      · exact absurd ((hitTime_lt_iff Qσ W n ω).mpr ⟨j, hjn_lt, hjM⟩) hlt
      · change M ≤ negEntropyWalk W (hitTime Qσ W j ω) ω
        rw [heq]
        exact le_of_lt hjM
  have hmono : bernoulliSeqMeasure.real {ω | ∃ j ≤ n, M < negEntropyWalk W j ω} ≤
      bernoulliSeqMeasure.real {ω | M ≤ stoppedWalk Qσ W n ω} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have h1 : M * bernoulliSeqMeasure.real {ω | ∃ j ≤ n, M < negEntropyWalk W j ω} ≤ W.negEntropy :=
    le_trans (mul_le_mul_of_nonneg_left hmono hM0.le) hmarkov
  exact (le_div_iff₀ hM0).mpr (by linarith only [h1])

private lemma bound_omega_event (W : Channel.{u, v} Y) (hfin : W.condKlDiv ≠ ⊤)
    {ε epsTilde : ℝ} (hε0 : 0 < ε) (heps0 : 0 < epsTilde) (n : ℕ) :
    bernoulliSeqMeasure.real
        {ω | hitTime (fun x ↦ x ≤ epsTilde) W n ω < n ∧ ε ≤ negEntropyWalk W n ω} ≤
      epsTilde / ε := by
  classical
  let Qω : ℝ → Prop := fun x ↦ x ≤ epsTilde
  let E : Set (ℕ → Bool) := {ω | hitTime Qω W n ω < n}
  have hE_filt : MeasurableSet[prefixFiltration n] E := by
    have hcompl : Eᶜ = {ω | hitTime Qω W n ω = n} := by
      ext ω
      simp only [E, Set.mem_compl_iff, Set.mem_ofPred_eq, not_lt]
      exact ⟨fun h ↦ le_antisymm (hitTime_le Qω W n ω) h, fun h ↦ h.symm.le⟩
    rw [← compl_compl E, hcompl]
    exact @MeasurableSet.compl _ _ (prefixFiltration n) (measurableSet_hitTime_eq Qω W n n)
  have hE_meas : MeasurableSet E := prefixFiltration.le n _ hE_filt
  -- Compare `∫ ω in E, I_n ω` with `∫ ω in E, stoppedWalk Qω W n ω` via complement `Eᶜ`.
  have hcompl_eq : Set.EqOn (negEntropyWalk W n) (stoppedWalk Qω W n) Eᶜ := by
    intro ω hω
    have heq : hitTime Qω W n ω = n :=
      le_antisymm (hitTime_le Qω W n ω) (Nat.not_lt.mp hω)
    dsimp only [stoppedWalk]
    rw [heq]
  have hint_compl : ∫ ω in Eᶜ, negEntropyWalk W n ω ∂bernoulliSeqMeasure =
      ∫ ω in Eᶜ, stoppedWalk Qω W n ω ∂bernoulliSeqMeasure :=
    setIntegral_congr_fun hE_meas.compl hcompl_eq
  have hint_add_In : (∫ ω in E, negEntropyWalk W n ω ∂bernoulliSeqMeasure) +
      (∫ ω in Eᶜ, negEntropyWalk W n ω ∂bernoulliSeqMeasure) = W.negEntropy := by
    rw [integral_add_compl hE_meas (integrable_negEntropyWalk W n),
      integral_negEntropyWalk W hfin n]
  have hint_add_stop : (∫ ω in E, stoppedWalk Qω W n ω ∂bernoulliSeqMeasure) +
      (∫ ω in Eᶜ, stoppedWalk Qω W n ω ∂bernoulliSeqMeasure) = W.negEntropy := by
    rw [integral_add_compl hE_meas (integrable_stoppedWalk Qω W n),
      integral_stoppedWalk Qω W hfin n]
  have hint_E_eq : ∫ ω in E, negEntropyWalk W n ω ∂bernoulliSeqMeasure =
      ∫ ω in E, stoppedWalk Qω W n ω ∂bernoulliSeqMeasure := by
    linarith only [hint_compl, hint_add_In, hint_add_stop]
  have hstop_le : ∫ ω in E, stoppedWalk Qω W n ω ∂bernoulliSeqMeasure ≤ epsTilde := by
    rw [← integral_indicator hE_meas]
    have hpt : ∀ ω, E.indicator (stoppedWalk Qω W n) ω ≤ epsTilde := by
      intro ω
      by_cases hω : ω ∈ E
      · rw [Set.indicator_of_mem hω]
        exact Q_of_hitTime_lt Qω W n ω hω
      · rw [Set.indicator_of_notMem hω]
        exact heps0.le
    have h := integral_mono ((integrable_stoppedWalk Qω W n).indicator hE_meas)
      (integrable_const epsTilde) hpt
    rw [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at h
    exact h
  have hmarkov : ε * bernoulliSeqMeasure.real {ω | ε ≤ E.indicator (negEntropyWalk W n) ω} ≤
      ∫ ω, E.indicator (negEntropyWalk W n) ω ∂bernoulliSeqMeasure :=
    mul_meas_ge_le_integral_of_nonneg
      (ae_of_all _ fun ω ↦ Set.indicator_nonneg (fun _ _ ↦ Channel.negEntropy_nonneg _) ω)
      ((integrable_negEntropyWalk W n).indicator hE_meas) ε
  rw [integral_indicator hE_meas, hint_E_eq] at hmarkov
  have hsub : {ω | hitTime Qω W n ω < n ∧ ε ≤ negEntropyWalk W n ω} ⊆
      {ω | ε ≤ E.indicator (negEntropyWalk W n) ω} := by
    rintro ω ⟨hωE, hε⟩
    simp only [Set.mem_ofPred_eq]
    rw [Set.indicator_of_mem hωE]
    exact hε
  have hmono : bernoulliSeqMeasure.real {ω | hitTime Qω W n ω < n ∧ ε ≤ negEntropyWalk W n ω} ≤
      bernoulliSeqMeasure.real {ω | ε ≤ E.indicator (negEntropyWalk W n) ω} :=
    ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
  have h1 : ε * bernoulliSeqMeasure.real {ω | hitTime Qω W n ω < n ∧ ε ≤ negEntropyWalk W n ω} ≤
      epsTilde :=
    le_trans (mul_le_mul_of_nonneg_left hmono hε0.le) (le_trans hmarkov hstop_le)
  exact (le_div_iff₀ hε0).mpr (by linarith only [h1])

/-- **Channel-level finite-$n$ polarization bound**: on any connected compact metrizable abelian
group `Y`, for any channel `W` with `W.condKlDiv ≠ ⊤`, `n > 1`, and
`0 < ε < min W.negEntropy (1 / 8)`,
`Pr(I_n ≥ ε) ≤ 4 W.negEntropy^{1/6} / (n ε^{10})^{1/12}`. -/
theorem polar_rate_bound [ConnectedSpace Y]
    (W : Channel.{u, v} Y) (hfin : W.condKlDiv ≠ ⊤)
    {n : ℕ} (hn : 1 < n) {ε : ℝ} (hε0 : 0 < ε) (hε_ub : ε < min W.negEntropy (1 / 8)) :
    bernoulliSeqMeasure.real {ω | ε ≤ negEntropyWalk W n ω} ≤
      4 * W.negEntropy ^ ((1 : ℝ) / 6) / ((n : ℝ) * ε ^ 10) ^ ((1 : ℝ) / 12) := by
  classical
  have hI₀_pos : 0 < W.negEntropy := lt_of_lt_of_le hε0 (le_trans hε_ub.le (min_le_left _ _))
  have hε8 : ε < 1 / 8 := lt_of_lt_of_le hε_ub (min_le_right _ _)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (lt_trans zero_lt_one hn)
  have hdenom_pos : 0 < ((n : ℝ) * ε ^ 10) ^ ((1 : ℝ) / 12) := by positivity
  by_cases hbig : (4 * W.negEntropy ^ ((1 : ℝ) / 6)) ^ (12 : ℕ) < (n : ℝ) * ε ^ (10 : ℕ)
  · obtain ⟨hIM, heps_lt_ε, heps0, hM0, hsum_le⟩ :=
      threshold_bounds hI₀_pos hε0 hn hbig
    have heps8 : (231200 * W.negEntropy ^ 2 * ε ^ 2 / (n : ℝ)) ^ ((1 : ℝ) / 12) < 1 / 8 :=
      lt_trans heps_lt_ε hε8
    set M : ℝ := (10 ^ 10 * W.negEntropy ^ 10 * (n : ℝ) * ε ^ 10 / 2312) ^ ((1 : ℝ) / 12)
    set epsTilde : ℝ := (231200 * W.negEntropy ^ 2 * ε ^ 2 / (n : ℝ)) ^ ((1 : ℝ) / 12)
    let Qτ : ℝ → Prop := fun x ↦ x ≤ epsTilde ∨ M < x
    let Qω : ℝ → Prop := fun x ↦ x ≤ epsTilde
    let E₁ : Set (ℕ → Bool) := {ω | ∃ j ≤ n, M < negEntropyWalk W j ω}
    let E₂ : Set (ℕ → Bool) := {ω | hitTime Qτ W n ω = n}
    let E₃ : Set (ℕ → Bool) := {ω | hitTime Qω W n ω < n ∧ ε ≤ negEntropyWalk W n ω}
    have hcover : {ω | ε ≤ negEntropyWalk W n ω} ⊆ E₁ ∪ (E₂ ∪ E₃) := by
      intro ω hε
      by_cases h1 : ω ∈ E₁
      · exact Or.inl h1
      · by_cases h2 : ω ∈ E₂
        · exact Or.inr (Or.inl h2)
        · refine Or.inr (Or.inr ⟨?_, hε⟩)
          have hτ_lt : hitTime Qτ W n ω < n :=
            lt_of_le_of_ne (hitTime_le Qτ W n ω) h2
          have hQτ := Q_of_hitTime_lt Qτ W n ω hτ_lt
          rcases hQτ with hle_eps | hgt_M
          · exact (hitTime_lt_iff Qω W n ω).mpr ⟨hitTime Qτ W n ω, hτ_lt, hle_eps⟩
          · exact absurd ⟨hitTime Qτ W n ω, le_of_lt hτ_lt, hgt_M⟩ h1
    have hsubadd : bernoulliSeqMeasure.real {ω | ε ≤ negEntropyWalk W n ω} ≤
        bernoulliSeqMeasure.real E₁ + bernoulliSeqMeasure.real E₂ +
          bernoulliSeqMeasure.real E₃ := by
      have hm1 : bernoulliSeqMeasure {ω | ε ≤ negEntropyWalk W n ω} ≤
          bernoulliSeqMeasure E₁ + (bernoulliSeqMeasure E₂ + bernoulliSeqMeasure E₃) :=
        le_trans (measure_mono hcover)
          (le_trans (measure_union_le E₁ (E₂ ∪ E₃))
            (add_le_add (le_refl _) (measure_union_le E₂ E₃)))
      have hm2 : bernoulliSeqMeasure.real {ω | ε ≤ negEntropyWalk W n ω} ≤
          bernoulliSeqMeasure.real E₁ +
            (bernoulliSeqMeasure.real E₂ + bernoulliSeqMeasure.real E₃) := by
        have h := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _,
          ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩⟩) hm1
        rw [ENNReal.toReal_add (measure_ne_top _ _)
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩),
          ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at h
        exact h
      linarith only [hm2]
    have hb1 := bound_sigma_event W hfin hM0 n
    have hb2 := bound_tau_event W hfin hIM heps0 heps8 hn
    have hb3 := bound_omega_event W hfin hε0 heps0 n
    linarith only [hsubadd, hb1, hb2, hb3, hsum_le]
  · -- Trivial regime: `n * ε^10 ≤ (4 * I₀^(1/6))^12`, so RHS ≥ 1 ≥ LHS.
    have hle : (n : ℝ) * ε ^ (10 : ℕ) ≤ (4 * W.negEntropy ^ ((1 : ℝ) / 6)) ^ (12 : ℕ) :=
      not_lt.mp hbig
    have hrpow : ((n : ℝ) * ε ^ (10 : ℕ)) ^ ((1 : ℝ) / 12) ≤
        4 * W.negEntropy ^ ((1 : ℝ) / 6) := by
      have h := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 1 / 12)
      rwa [rpow_twelve_eq' (by positivity)] at h
    have hrhs_ge : 1 ≤ 4 * W.negEntropy ^ ((1 : ℝ) / 6) /
        ((n : ℝ) * ε ^ 10) ^ ((1 : ℝ) / 12) :=
      (one_le_div hdenom_pos).mpr hrpow
    have hlhs_le : bernoulliSeqMeasure.real {ω | ε ≤ negEntropyWalk W n ω} ≤ 1 := by
      have h := ENNReal.toReal_mono ENNReal.one_ne_top
        (prob_le_one (μ := bernoulliSeqMeasure) (s := {ω | ε ≤ negEntropyWalk W n ω}))
      simpa [Measure.real] using h
    linarith only [hlhs_le, hrhs_ge]

/-- **Theorem 1 (Equation (8))**:
Let `X` be a standard Borel space and `Y` a connected, compact, metrizable abelian topological
group. Let `P` be a joint probability distribution on `X × Y` with `-∞ < h(Y | X) ≤ 0`. For all
`n > 1` and `0 < ε < min (-h(Y | X)) (1 / 8)`,
`|\{i : -h(U_i | U_1^{i-1}, X^N) ≥ ε\}| / 2^n ≤ 4 (-h(Y | X))^{1/6} / (n ε^{10})^{1/12}`,
where `N = 2^n` and `U^N = Y^N B_N [[1,0],[1,1]]^{\otimes n}`. -/
theorem thm_main [ConnectedSpace Y]
    {X : Type u} [MeasurableSpace X] [StandardBorelSpace X]
    (P : Measure (X × Y)) [IsProbabilityMeasure P]
    (hfin : (Channel.ofJoint P).entropy ≠ ⊥)
    {n : ℕ} (hn : 1 < n) {ε : ℝ}
    (hε0 : 0 < ε) (hε_ub : ε < min (-(Channel.ofJoint P).entropy.toReal) (1 / 8)) :
    ((Finset.univ.filter fun i : Fin (2 ^ n) ↦
      ε ≤ -(jointSubchannel P n i).entropy.toReal).card : ℝ) / (2 : ℝ) ^ n ≤
      4 * (-(Channel.ofJoint P).entropy.toReal) ^ ((1 : ℝ) / 6) /
        ((n : ℝ) * ε ^ 10) ^ ((1 : ℝ) / 12) := by
  have hkl : (Channel.ofJoint P).condKlDiv ≠ ⊤ :=
    (Channel.ofJoint P).entropy_ne_bot_iff.mp hfin
  have hcard : (Finset.univ.filter fun i : Fin (2 ^ n) ↦
        ε ≤ -(jointSubchannel P n i).entropy.toReal) =
      Finset.univ.filter fun i : Fin (2 ^ n) ↦
        ε ≤ (jointSubchannel P n i).negEntropy := by
    ext i
    simp [Channel.negEntropy_eq_neg_toReal_entropy]
  rw [hcard, ← target_prob_eq_card_div P n ε, ← Channel.negEntropy_eq_neg_toReal_entropy]
  have hε_ub' : ε < min (Channel.ofJoint P).negEntropy (1 / 8) := by
    rwa [Channel.negEntropy_eq_neg_toReal_entropy]
  exact polar_rate_bound (Channel.ofJoint P) hkl hn hε0 hε_ub'

end MainRateBound

section Remark4

variable {Y : Type v} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  [T2Space Y] [CompactSpace Y] [SecondCountableTopology Y]
  [Nonempty Y] [MeasurableSpace Y] [BorelSpace Y]

private lemma ae_eventually_negEntropyWalk_lt [ConnectedSpace Y]
    (W : Channel.{u, v} Y) (hfin : W.condKlDiv ≠ ⊤)
    {ε : ℝ} (hε0 : 0 < ε) (hε_ub : ε < min W.negEntropy (1 / 8)) :
    ∀ᵐ ω ∂bernoulliSeqMeasure, ∀ᶠ r : ℕ in atTop,
      negEntropyWalk W ((r + 2) ^ 24) ω < ε := by
  let S : ℕ → Set (ℕ → Bool) := fun r ↦ {ω | ε ≤ negEntropyWalk W ((r + 2) ^ 24) ω}
  let C : ℝ := 4 * W.negEntropy ^ ((1 : ℝ) / 6) / (ε ^ 10) ^ ((1 : ℝ) / 12)
  have hC_nn : 0 ≤ C := div_nonneg
    (mul_nonneg (by norm_num) (Real.rpow_nonneg (Channel.negEntropy_nonneg W) _))
    (Real.rpow_nonneg (pow_nonneg hε0.le 10) _)
  have hbound : ∀ r : ℕ, bernoulliSeqMeasure (S r) ≤
      ENNReal.ofReal (C * (1 / ((r + 2 : ℝ) ^ 2))) := by
    intro r
    have hn_gt : 1 < (r + 2) ^ 24 := by
      have : 2 ≤ r + 2 := by omega
      calc 1 < 2 ^ 24 := by norm_num
        _ ≤ (r + 2) ^ 24 := Nat.pow_le_pow_left this 24
    have hrate := polar_rate_bound W hfin hn_gt hε0 hε_ub
    have hr_pos : (0 : ℝ) < (r + 2 : ℝ) := by positivity
    have hrpow24 : ((((r + 2) ^ 24 : ℕ) : ℝ) * ε ^ 10) ^ ((1 : ℝ) / 12) =
        (ε ^ 10) ^ ((1 : ℝ) / 12) * (r + 2 : ℝ) ^ 2 := by
      rw [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat,
        Real.mul_rpow (by positivity) (by positivity)]
      have h24 : ((r + 2 : ℝ) ^ (24 : ℕ)) ^ ((1 : ℝ) / 12) = (r + 2 : ℝ) ^ 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le]
        norm_num
      rw [h24, mul_comm]
    have hreal : bernoulliSeqMeasure.real (S r) ≤ C * (1 / ((r + 2 : ℝ) ^ 2)) := by
      dsimp only [S]
      refine hrate.trans_eq ?_
      rw [hrpow24]
      dsimp only [C]
      rw [mul_one_div, div_div]
    rw [← ofReal_measureReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hsumm_base : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) ^ 2)) := by
    simp only [one_div]
    exact Real.summable_nat_pow_inv.mpr one_lt_two
  have hsumm_shift : Summable (fun r : ℕ ↦ 1 / (((r + 2 : ℕ) : ℝ) ^ 2)) :=
    (summable_nat_add_iff 2).mpr hsumm_base
  have hsumm_real : Summable (fun r : ℕ ↦ C * (1 / ((r + 2 : ℝ) ^ 2))) := by
    simpa [Nat.cast_add, Nat.cast_ofNat] using hsumm_shift.mul_left C
  have hsumm_enn : (∑' r : ℕ, bernoulliSeqMeasure (S r)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hbound)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun r ↦ mul_nonneg hC_nn (by positivity)) hsumm_real]
    exact ENNReal.ofReal_ne_top
  have hlimsup : bernoulliSeqMeasure (Filter.atTop.limsup S) = 0 :=
    measure_limsup_atTop_eq_zero hsumm_enn
  have hae_not : ∀ᵐ ω ∂bernoulliSeqMeasure, ω ∉ Filter.atTop.limsup S := by
    rw [ae_iff]
    simpa using hlimsup
  filter_upwards [hae_not] with ω hω
  rw [Filter.limsup_eq_iInf_iSup_of_nat] at hω
  simp only [S, Set.iSup_eq_iUnion, Set.iInf_eq_iInter, Set.mem_iInter, Set.mem_iUnion,
    Set.mem_ofPred_eq, not_forall, not_exists, not_le] at hω
  rcases hω with ⟨R, hR⟩
  exact Filter.eventually_atTop.mpr ⟨R, hR⟩

/-- **Remark 4 (Almost-sure convergence to `0`)**: on any connected compact metrizable abelian
group `Y`, the negentropy martingale `(I_k)_{k ≥ 0}` converges almost surely to `0` with respect
to `bernoulliSeqMeasure`. -/
theorem ae_tendsto_negEntropyWalk_zero [ConnectedSpace Y]
    (W : Channel.{u, v} Y) (hfin : W.condKlDiv ≠ ⊤) :
    ∀ᵐ ω ∂bernoulliSeqMeasure,
      Tendsto (fun k ↦ negEntropyWalk W k ω) atTop (𝓝 0) := by
  by_cases hI₀ : W.negEntropy = 0
  · have hae_each : ∀ k : ℕ, ∀ᵐ ω ∂bernoulliSeqMeasure, negEntropyWalk W k ω = 0 := by
      intro k
      have hint := integral_negEntropyWalk W hfin k
      rw [hI₀] at hint
      have h0 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ Channel.negEntropy_nonneg _)
        (integrable_negEntropyWalk W k)).mp hint
      filter_upwards [h0] with ω hω
      exact hω
    filter_upwards [ae_all_iff.mpr hae_each] with ω hω
    simp_rw [hω]
    exact tendsto_const_nhds
  · have hI₀_pos : 0 < W.negEntropy :=
      lt_of_le_of_ne (Channel.negEntropy_nonneg W) (Ne.symm hI₀)
    let epsSeq : ℕ → ℝ := fun m ↦ min (W.negEntropy / 2) (1 / ((m : ℝ) + 9))
    have hae_all : ∀ᵐ ω ∂bernoulliSeqMeasure, ∀ m : ℕ,
        ∀ᶠ r : ℕ in atTop, negEntropyWalk W ((r + 2) ^ 24) ω < epsSeq m := by
      rw [ae_all_iff]
      intro m
      have hm_pos : 0 < epsSeq m := lt_min (by positivity) (by positivity)
      have hm_lt : epsSeq m < min W.negEntropy (1 / 8) := by
        refine lt_min ?_ ?_
        · exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hI₀_pos)
        · refine lt_of_le_of_lt (min_le_right _ _) ?_
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
          linarith only [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
      exact ae_eventually_negEntropyWalk_lt W hfin hm_pos hm_lt
    have hsub_mono : Tendsto (fun r : ℕ ↦ (r + 2) ^ 24) atTop atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun r hr ↦ ?_⟩
      have h1 : b ≤ r + 2 := by omega
      have h2 : r + 2 ≤ (r + 2) ^ 24 := Nat.le_self_pow (by norm_num) (r + 2)
      exact le_trans h1 h2
    filter_upwards [ae_tendsto_negEntropyWalk W hfin, hae_all] with ω ⟨c, hc⟩ hω_eps
    have hc_nonneg : 0 ≤ c := ge_of_tendsto' hc (fun k ↦ Channel.negEntropy_nonneg _)
    have hc_le_zero : c ≤ 0 := by
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
      have hm_bound : 1 / ((m : ℝ) + 9) < δ := by
        have hδ_pos : 0 < δ := hδ
        have hm1 : 1 / δ < (m : ℝ) + 9 := lt_trans hm (by linarith only)
        rw [div_lt_iff₀ hδ_pos] at hm1
        rw [div_lt_iff₀ (by positivity)]
        linarith only [hm1]
      have hsub_tendsto : Tendsto (fun r : ℕ ↦ negEntropyWalk W ((r + 2) ^ 24) ω) atTop (𝓝 c) :=
        hc.comp hsub_mono
      have hc_le_eps : c ≤ epsSeq m := le_of_tendsto hsub_tendsto
        (by filter_upwards [hω_eps m] with r hr; exact hr.le)
      exact le_trans hc_le_eps
        (le_trans (min_le_right _ _) (le_trans hm_bound.le (by linarith only)))
    have hc_zero : c = 0 := le_antisymm hc_le_zero hc_nonneg
    rwa [hc_zero] at hc

/-- **Remark 4 (Failure of $L^1$ convergence)**: whenever `W.negEntropy > 0`, the negentropy
martingale `(I_k)_{k ≥ 0}` has constant $L^1$-norm `E[|I_k - 0|] = E[I_k] = I_0 > 0` and therefore
does not converge to `0` in $L^1$ (`eLpNorm · 1`). -/
theorem not_tendsto_eLpNorm_negEntropyWalk (W : Channel.{u, v} Y) (hfin : W.condKlDiv ≠ ⊤)
    (hpos : 0 < W.negEntropy) :
    ¬ Tendsto (fun k ↦ eLpNorm (negEntropyWalk W k) 1 bernoulliSeqMeasure) atTop (𝓝 0) := by
  have heq : ∀ k : ℕ,
      eLpNorm (negEntropyWalk W k) 1 bernoulliSeqMeasure = ENNReal.ofReal W.negEntropy := by
    intro k
    have hae : AEStronglyMeasurable (negEntropyWalk W k) bernoulliSeqMeasure :=
      ((stronglyAdapted_negEntropyWalk W k).mono (prefixFiltration.le k)).aestronglyMeasurable
    rw [eLpNorm_one_eq_lintegral_eNorm hae]
    have hnorm : (fun ω ↦ ‖negEntropyWalk W k ω‖ₑ) =
        fun ω ↦ ENNReal.ofReal (negEntropyWalk W k ω) := by
      ext ω
      simp only [negEntropyWalk_apply, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (Channel.negEntropy_nonneg _)]
    rw [hnorm, ← ofReal_integral_eq_lintegral_ofReal (integrable_negEntropyWalk W k)
      (ae_of_all _ fun ω ↦ Channel.negEntropy_nonneg _), integral_negEntropyWalk W hfin k]
  simp_rw [heq]
  rw [tendsto_const_nhds_iff]
  exact ENNReal.ofReal_ne_zero_iff.mpr hpos

/-- **Remark 4 (Failure of measure-theoretic uniform integrability)**: on any connected compact
metrizable abelian group `Y`, whenever `W.negEntropy > 0`, `(I_k)_{k ≥ 0}` is not uniformly
integrable (`UnifIntegrable`). -/
theorem not_unifIntegrable_negEntropyWalk [ConnectedSpace Y]
    (W : Channel.{u, v} Y) (hfin : W.condKlDiv ≠ ⊤)
    (hpos : 0 < W.negEntropy) :
    ¬ UnifIntegrable (negEntropyWalk W) 1 bernoulliSeqMeasure := by
  intro hui
  have hmeas : ∀ k, AEStronglyMeasurable (negEntropyWalk W k) bernoulliSeqMeasure := fun k ↦
    ((stronglyAdapted_negEntropyWalk W k).mono (prefixFiltration.le k)).aestronglyMeasurable
  have hL1 := tendsto_Lp_finite_of_tendsto_ae le_rfl ENNReal.one_ne_top hmeas
    MemLp.zero hui (ae_tendsto_negEntropyWalk_zero W hfin)
  have hL1' : Tendsto (fun k ↦ eLpNorm (negEntropyWalk W k) 1 bernoulliSeqMeasure) atTop (𝓝 0) := by
    simpa only [sub_zero] using hL1
  exact not_tendsto_eLpNorm_negEntropyWalk W hfin hpos hL1'

/-- **Remark 4 (Failure of probabilistic uniform integrability)**: on any connected compact
metrizable abelian group `Y`, whenever `W.negEntropy > 0`, `(I_k)_{k ≥ 0}` is not uniformly
integrable (`UniformIntegrable`). -/
theorem not_uniformIntegrable_negEntropyWalk [ConnectedSpace Y]
    (W : Channel.{u, v} Y) (hfin : W.condKlDiv ≠ ⊤)
    (hpos : 0 < W.negEntropy) :
    ¬ UniformIntegrable (negEntropyWalk W) 1 bernoulliSeqMeasure :=
  fun hui ↦ not_unifIntegrable_negEntropyWalk W hfin hpos hui.unifIntegrable

end Remark4

end Papers.arxiv_2610_32760
