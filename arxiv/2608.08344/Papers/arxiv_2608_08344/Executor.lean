module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blessings Mambwe, "PRISM: A Predictive
   Protocol for Permutation Optimization via Landscape Diagnostics", arXiv:2608.08344 (v1),
   https://arxiv.org/abs/2608.08344v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_08344.Landscapes
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import TauCeti.Probability.Kernel.PMF
import Mathlib.Data.Finset.Max

/-!
# Elitist Permutation Executor and Distinct-Evaluation Cache

Formalizes the elitist evolutionary permutation executor (Algorithm 1, Figure 9) and its
distinct-evaluation cache accounting from Section 3 and Appendix A of Mambwe (2026).

## Main declarations

* `Papers.arxiv_2608_08344.Population`: population state `Fin m → Equiv.Perm (Fin n)`.
* `Papers.arxiv_2608_08344.bestFitness`, `HasOptimum`, `eliteIndex`, `worstNonEliteIndex`:
  population fitness maximum, optimum containment, elite retention index, and worst non-elite
  replacement slot (Algorithm 1).
* `Papers.arxiv_2608_08344.elitistReplace`, `elitistStepPMF`, and `elitistKernel`: single-step
  elitist transition operator and induced Markov kernel on `Population n m`.
* `Papers.arxiv_2608_08344.bestFitness_le_of_pos_elitistStep`: elitist monotonicity guaranteeing
  that the best population fitness never decreases.
* `Papers.arxiv_2608_08344.pos_elitistStep_swap_of_two_le`: positive-probability single-step
  transposition transition for populations of size `m ≥ 2`.
* `Papers.arxiv_2608_08344.updateCache` and `card_updateCache_eq`: distinct-evaluation cache
  invariant showing duplicate proposals incur zero budget increment.

## Source correspondence

* `sections/02_protocol.tex` (Section 3, Algorithm 1)
* `sections/a_theory.tex` (Appendix A, Figure 9)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_08344

/-! ### 1. Population States, Elitism, and Worst Non-Elite Replacement (`alg:executor`) -/

/-- Discrete measurable space on `Equiv.Perm (Fin n)`. -/
local instance instMeasurableSpacePerm {n : ℕ} : MeasurableSpace (Equiv.Perm (Fin n)) := ⊤

/-- Discrete measurable singletons on `Equiv.Perm (Fin n)`. -/
local instance instMeasurableSingletonClassPerm {n : ℕ} :
    MeasurableSingletonClass (Equiv.Perm (Fin n)) := ⟨fun _ => trivial⟩

/-- A population of `m` candidate permutations in `Equiv.Perm (Fin n)`. -/
abbrev Population (n m : ℕ) := Fin m → Equiv.Perm (Fin n)

/-- Best fitness currently present in a nonempty population `P`. -/
def bestFitness {n m : ℕ} [NeZero m] (F : Equiv.Perm (Fin n) → ℝ) (P : Population n m) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => F (P i))

/-- Every member of `P` has fitness at most `bestFitness F P`. -/
theorem le_bestFitness {n m : ℕ} [NeZero m] (F : Equiv.Perm (Fin n) → ℝ)
    (P : Population n m) (i : Fin m) :
    F (P i) ≤ bestFitness F P := by
  rw [bestFitness]
  exact Finset.le_sup' (fun j => F (P j)) (Finset.mem_univ i)

/-- Population best fitness never exceeds the global maximum `maxFitness F`. -/
theorem bestFitness_le_maxFitness {n m : ℕ} [NeZero m] (F : Equiv.Perm (Fin n) → ℝ)
    (P : Population n m) :
    bestFitness F P ≤ maxFitness F := by
  rw [bestFitness]
  exact (Finset.sup'_le_iff Finset.univ_nonempty (fun i => F (P i))).2 fun i _ =>
    le_maxFitness F (P i)

/-- Predicate stating that population `P` contains at least one global optimum in `optimaSet F`. -/
def HasOptimum {n m : ℕ} (F : Equiv.Perm (Fin n) → ℝ) (P : Population n m) : Prop :=
  ∃ i : Fin m, P i ∈ optimaSet F

/-- Definitional unfolding lemma for `HasOptimum`. -/
theorem hasOptimum_def {n m : ℕ} (F : Equiv.Perm (Fin n) → ℝ) (P : Population n m) :
    HasOptimum F P = ∃ i : Fin m, P i ∈ optimaSet F := by
  rw [HasOptimum]

/-- `P` contains a global optimum iff `bestFitness F P = maxFitness F`. -/
theorem hasOptimum_iff_bestFitness_eq_maxFitness {n m : ℕ} [NeZero m]
    (F : Equiv.Perm (Fin n) → ℝ) (P : Population n m) :
    HasOptimum F P ↔ bestFitness F P = maxFitness F := by
  constructor
  · rintro ⟨i, hi⟩
    apply le_antisymm (bestFitness_le_maxFitness F P)
    rw [← (mem_optimaSet_iff_eq_maxFitness F (P i)).1 hi]
    exact le_bestFitness F P i
  · intro heq
    obtain ⟨i, _, hmax⟩ :=
      Finset.exists_max_image Finset.univ (fun j => F (P j)) Finset.univ_nonempty
    refine ⟨i, (mem_optimaSet_iff_eq_maxFitness F (P i)).2 ?_⟩
    apply le_antisymm (le_maxFitness F (P i))
    rw [← heq, bestFitness]
    exact (Finset.sup'_le_iff Finset.univ_nonempty (fun j => F (P j))).2 fun j _ =>
      hmax j (Finset.mem_univ j)

private theorem exists_elite_slot {n m : ℕ} [NeZero m] (F : Equiv.Perm (Fin n) → ℝ)
    (P : Population n m) :
    ∃ i : Fin m, ∀ j : Fin m, F (P j) ≤ F (P i) := by
  obtain ⟨i, _, hmax⟩ :=
    Finset.exists_max_image Finset.univ (fun j => F (P j)) Finset.univ_nonempty
  exact ⟨i, fun j => hmax j (Finset.mem_univ j)⟩

/-- Canonical elite index achieving `bestFitness F P`. -/
noncomputable def eliteIndex {n m : ℕ} [NeZero m] (F : Equiv.Perm (Fin n) → ℝ)
    (P : Population n m) : Fin m :=
  Classical.choose (exists_elite_slot F P)

/-- Every member has fitness at most that of `eliteIndex F P`. -/
theorem le_eliteIndex {n m : ℕ} [NeZero m] (F : Equiv.Perm (Fin n) → ℝ)
    (P : Population n m) (j : Fin m) :
    F (P j) ≤ F (P (eliteIndex F P)) :=
  Classical.choose_spec (exists_elite_slot F P) j

/-- The elite member's fitness equals `bestFitness F P`. -/
theorem fitness_eliteIndex_eq_bestFitness {n m : ℕ} [NeZero m]
    (F : Equiv.Perm (Fin n) → ℝ) (P : Population n m) :
    F (P (eliteIndex F P)) = bestFitness F P := by
  apply le_antisymm (le_bestFitness F P (eliteIndex F P))
  rw [bestFitness]
  exact (Finset.sup'_le_iff Finset.univ_nonempty (fun j => F (P j))).2 fun j _ =>
    le_eliteIndex F P j

private theorem exists_worst_non_elite {n m : ℕ} (hm : 2 ≤ m)
    (F : Equiv.Perm (Fin n) → ℝ) (P : Population n m) :
    have : NeZero m := ⟨by omega⟩
    ∃ r : Fin m, r ≠ eliteIndex F P ∧
      ∀ j : Fin m, j ≠ eliteIndex F P → F (P r) ≤ F (P j) := by
  have : NeZero m := ⟨by omega⟩
  let S : Finset (Fin m) := Finset.univ.filter (fun j => j ≠ eliteIndex F P)
  have hS : S.Nonempty := by
    have hcard : 1 < (Finset.univ : Finset (Fin m)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨j, hj⟩ := Finset.exists_mem_ne hcard (eliteIndex F P)
    exact ⟨j, Finset.mem_filter.2 hj⟩
  obtain ⟨r, hrS, hmin⟩ := Finset.exists_min_image S (fun j => F (P j)) hS
  rw [Finset.mem_filter] at hrS
  refine ⟨r, hrS.2, fun j hj => hmin j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)⟩

/-- Worst non-elite slot in a population of size `m ≥ 2` (`alg:executor`). -/
noncomputable def worstNonEliteIndex {n m : ℕ} (hm : 2 ≤ m)
    (F : Equiv.Perm (Fin n) → ℝ) (P : Population n m) : Fin m :=
  Classical.choose (exists_worst_non_elite hm F P)

/-- `worstNonEliteIndex` is strictly distinct from `eliteIndex`. -/
theorem worstNonEliteIndex_ne_eliteIndex {n m : ℕ} (hm : 2 ≤ m)
    (F : Equiv.Perm (Fin n) → ℝ) (P : Population n m) :
    have : NeZero m := ⟨by omega⟩
    worstNonEliteIndex hm F P ≠ eliteIndex F P := by
  have : NeZero m := ⟨by omega⟩
  exact (Classical.choose_spec (exists_worst_non_elite hm F P)).1

/-- `worstNonEliteIndex` minimizes fitness among all non-elite members. -/
theorem worstNonEliteIndex_le {n m : ℕ} (hm : 2 ≤ m)
    (F : Equiv.Perm (Fin n) → ℝ) (P : Population n m) {j : Fin m}
    (hj : have : NeZero m := ⟨by omega⟩; j ≠ eliteIndex F P) :
    F (P (worstNonEliteIndex hm F P)) ≤ F (P j) := by
  have : NeZero m := ⟨by omega⟩
  exact (Classical.choose_spec (exists_worst_non_elite hm F P)).2 j hj

/-- Elitist population update: for `m ≥ 2`, replaces the worst non-elite member with `π'` while
retaining `eliteIndex F P`; for `m = 1`, replaces the sole member iff `F (P 0) ≤ F π'`
(`alg:executor`). -/
noncomputable def elitistReplace {n m : ℕ} [NeZero m]
    (F : Equiv.Perm (Fin n) → ℝ) (P : Population n m) (π' : Equiv.Perm (Fin n)) :
    Population n m :=
  if hm : 2 ≤ m then
    Function.update P (worstNonEliteIndex hm F P) π'
  else
    if F (P 0) ≤ F π' then fun _ => π' else P

/-- Definitional unfolding lemma for `elitistReplace`. -/
theorem elitistReplace_def {n m : ℕ} [NeZero m]
    (F : Equiv.Perm (Fin n) → ℝ) (P : Population n m) (π' : Equiv.Perm (Fin n)) :
    elitistReplace F P π' =
      if hm : 2 ≤ m then Function.update P (worstNonEliteIndex hm F P) π'
      else if F (P 0) ≤ F π' then fun _ => π' else P := by
  rw [elitistReplace]

/-- Elitism guarantees that `bestFitness` never decreases after `elitistReplace`. -/
theorem bestFitness_le_elitistReplace {n m : ℕ} [NeZero m]
    (F : Equiv.Perm (Fin n) → ℝ) (P : Population n m) (π' : Equiv.Perm (Fin n)) :
    bestFitness F P ≤ bestFitness F (elitistReplace F P π') := by
  rw [elitistReplace]
  split_ifs with hm hle
  · have hne : worstNonEliteIndex hm F P ≠ eliteIndex F P :=
      worstNonEliteIndex_ne_eliteIndex hm F P
    calc
      bestFitness F P = F (P (eliteIndex F P)) := (fitness_eliteIndex_eq_bestFitness F P).symm
      _ = F ((Function.update P (worstNonEliteIndex hm F P) π') (eliteIndex F P)) := by
        rw [Function.update_of_ne hne.symm]
      _ ≤ bestFitness F (Function.update P (worstNonEliteIndex hm F P) π') :=
        le_bestFitness F _ _
  · have hm1 : m = 1 := by
      have hpos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
      omega
    subst hm1
    calc
      bestFitness F P = F (P 0) := by
        apply le_antisymm _ (le_bestFitness F P 0)
        rw [bestFitness]
        exact (Finset.sup'_le_iff Finset.univ_nonempty (fun j => F (P j))).2 fun j _ => by
          rw [Subsingleton.elim j 0]
      _ ≤ F π' := hle
      _ ≤ bestFitness F (fun _ : Fin 1 => π') := le_bestFitness F (fun _ : Fin 1 => π') 0
  · exact le_rfl

/-- Containing a global optimum is preserved under `elitistReplace`. -/
theorem hasOptimum_elitistReplace_of_hasOptimum {n m : ℕ} [NeZero m]
    (F : Equiv.Perm (Fin n) → ℝ) {P : Population n m} (hP : HasOptimum F P)
    (π' : Equiv.Perm (Fin n)) :
    HasOptimum F (elitistReplace F P π') := by
  rw [hasOptimum_iff_bestFitness_eq_maxFitness] at hP ⊢
  apply le_antisymm (bestFitness_le_maxFitness F _)
  rw [← hP]
  exact bestFitness_le_elitistReplace F P π'

/-- For `m ≥ 2`, the candidate `π'` appears at `worstNonEliteIndex hm F P` after replacement. -/
theorem elitistReplace_worstNonEliteIndex {n m : ℕ} (hm : 2 ≤ m)
    (F : Equiv.Perm (Fin n) → ℝ) (P : Population n m) (π' : Equiv.Perm (Fin n)) :
    have : NeZero m := ⟨by omega⟩
    elitistReplace F P π' (worstNonEliteIndex hm F P) = π' := by
  have : NeZero m := ⟨by omega⟩
  simp [elitistReplace, hm]

/-! ### 2. One-Step Elitist Markov Kernel (`fig:evolutionary-loop`) -/

/-- One-step transition distribution of the elitist executor with parent-selection kernel `sel`
and mutation proposal kernel `mutate` (`alg:executor`, `fig:evolutionary-loop`). -/
noncomputable def elitistStepPMF {n m : ℕ} [NeZero m]
    (F : Equiv.Perm (Fin n) → ℝ)
    (sel : Population n m → PMF (Fin m))
    (mutate : Equiv.Perm (Fin n) → PMF (Equiv.Perm (Fin n)))
    (P : Population n m) : PMF (Population n m) :=
  (sel P).bind fun i => (mutate (P i)).map fun π' => elitistReplace F P π'

/-- Definitional unfolding lemma for `elitistStepPMF`. -/
theorem elitistStepPMF_def {n m : ℕ} [NeZero m]
    (F : Equiv.Perm (Fin n) → ℝ)
    (sel : Population n m → PMF (Fin m))
    (mutate : Equiv.Perm (Fin n) → PMF (Equiv.Perm (Fin n)))
    (P : Population n m) :
    elitistStepPMF F sel mutate P =
      (sel P).bind fun i => (mutate (P i)).map fun π' => elitistReplace F P π' := by
  rw [elitistStepPMF]

/-- Markov kernel on `Population n m` induced by `elitistStepPMF`. -/
noncomputable def elitistKernel {n m : ℕ} [NeZero m]
    (F : Equiv.Perm (Fin n) → ℝ)
    (sel : Population n m → PMF (Fin m))
    (mutate : Equiv.Perm (Fin n) → PMF (Equiv.Perm (Fin n))) :
    ProbabilityTheory.Kernel (Population n m) (Population n m) :=
  ProbabilityTheory.Kernel.ofPMF (elitistStepPMF F sel mutate)

/-- Definitional unfolding lemma for `elitistKernel`. -/
theorem elitistKernel_def {n m : ℕ} [NeZero m]
    (F : Equiv.Perm (Fin n) → ℝ)
    (sel : Population n m → PMF (Fin m))
    (mutate : Equiv.Perm (Fin n) → PMF (Equiv.Perm (Fin n))) :
    elitistKernel F sel mutate = ProbabilityTheory.Kernel.ofPMF (elitistStepPMF F sel mutate) := by
  rw [elitistKernel]

instance {n m : ℕ} [NeZero m]
    (F : Equiv.Perm (Fin n) → ℝ)
    (sel : Population n m → PMF (Fin m))
    (mutate : Equiv.Perm (Fin n) → PMF (Equiv.Perm (Fin n))) :
    ProbabilityTheory.IsMarkovKernel (elitistKernel F sel mutate) := by
  rw [elitistKernel_def]
  infer_instance

/-- Every transition with positive probability under `elitistStepPMF` preserves or improves
`bestFitness`. -/
theorem bestFitness_le_of_pos_elitistStep {n m : ℕ} [NeZero m]
    (F : Equiv.Perm (Fin n) → ℝ)
    (sel : Population n m → PMF (Fin m))
    (mutate : Equiv.Perm (Fin n) → PMF (Equiv.Perm (Fin n)))
    {P P' : Population n m}
    (hpos : 0 < elitistStepPMF F sel mutate P P') :
    bestFitness F P ≤ bestFitness F P' := by
  have hmem : P' ∈ (elitistStepPMF F sel mutate P).support := (PMF.mem_support_iff _ _).2 hpos.ne'
  rw [elitistStepPMF, PMF.mem_support_bind_iff] at hmem
  obtain ⟨i, _, hmap⟩ := hmem
  rw [PMF.mem_support_map_iff] at hmap
  obtain ⟨π', _, rfl⟩ := hmap
  exact bestFitness_le_elitistReplace F P π'

/-- The set `{ P | HasOptimum F P }` is absorbing for `elitistKernel F sel mutate`. -/
theorem elitistKernel_absorbing_hasOptimum {n m : ℕ} [NeZero m]
    (F : Equiv.Perm (Fin n) → ℝ)
    (sel : Population n m → PMF (Fin m))
    (mutate : Equiv.Perm (Fin n) → PMF (Equiv.Perm (Fin n)))
    {P : Population n m} (hP : HasOptimum F P) :
    elitistKernel F sel mutate P { P' | HasOptimum F P' } = 1 := by
  rw [elitistKernel, ProbabilityTheory.Kernel.ofPMF_apply, PMF.toMeasure_apply_eq_one_iff]
  · intro P' hsupp
    rw [elitistStepPMF, PMF.mem_support_bind_iff] at hsupp
    obtain ⟨i, _, hmap⟩ := hsupp
    rw [PMF.mem_support_map_iff] at hmap
    obtain ⟨π', _, rfl⟩ := hmap
    exact hasOptimum_elitistReplace_of_hasOptimum F hP π'
  · exact MeasurableSet.of_discrete

/-- For `m ≥ 2`, if parent `i` has positive selection probability and `mutate (P i)` proposes
`Equiv.swap a b * P i` with positive probability, then `elitistReplace F P (Equiv.swap a b * P i)`
is reached in one step with positive probability and contains `Equiv.swap a b * P i`. -/
theorem pos_elitistStep_swap_of_two_le {n m : ℕ} (hm : 2 ≤ m)
    (F : Equiv.Perm (Fin n) → ℝ)
    (sel : Population n m → PMF (Fin m))
    (mutate : Equiv.Perm (Fin n) → PMF (Equiv.Perm (Fin n)))
    (P : Population n m) (i : Fin m) (a b : Fin n)
    (hsel : 0 < sel P i)
    (hmut : 0 < mutate (P i) (Equiv.swap a b * P i)) :
    have : NeZero m := ⟨by omega⟩
    let P' := elitistReplace F P (Equiv.swap a b * P i)
    0 < elitistStepPMF F sel mutate P P' ∧ ∃ j : Fin m, P' j = Equiv.swap a b * P i := by
  have : NeZero m := ⟨by omega⟩
  dsimp only
  refine ⟨?_, ⟨worstNonEliteIndex hm F P, elitistReplace_worstNonEliteIndex hm F P _⟩⟩
  rw [pos_iff_ne_zero, ← PMF.mem_support_iff, elitistStepPMF, PMF.mem_support_bind_iff]
  refine ⟨i, (PMF.mem_support_iff _ _).2 hsel.ne', ?_⟩
  rw [PMF.mem_support_map_iff]
  exact ⟨Equiv.swap a b * P i, (PMF.mem_support_iff _ _).2 hmut.ne', rfl⟩

/-! ### 3. Distinct-Evaluation Cache Accounting (`alg:executor`) -/

/-- Inserts a proposed permutation `π'` into the evaluated cache. -/
noncomputable def updateCache {n : ℕ} (cache : Finset (Equiv.Perm (Fin n)))
    (π' : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) := by
  classical
  exact insert π' cache

/-- Distinct-evaluation counter increment (`1` if `π'` is unseen, `0` if already cached). -/
noncomputable def distinctEvalDelta {n : ℕ} (cache : Finset (Equiv.Perm (Fin n)))
    (π' : Equiv.Perm (Fin n)) : ℕ := by
  classical
  exact if π' ∈ cache then 0 else 1

/-- Updating the cache increments the distinct-evaluation count by `1` iff `π'` was unseen
(`alg:executor`). -/
theorem card_updateCache_eq {n : ℕ} (cache : Finset (Equiv.Perm (Fin n)))
    (π' : Equiv.Perm (Fin n)) :
    (updateCache cache π').card = cache.card + distinctEvalDelta cache π' := by
  classical
  simp only [updateCache, distinctEvalDelta]
  by_cases hmem : π' ∈ cache
  · simp [Finset.insert_eq_of_mem hmem, hmem]
  · simp [Finset.card_insert_of_notMem hmem, hmem]

end Papers.arxiv_2608_08344
