module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Katende, "What Must Survive? Exact
   Task-Information--State Frontiers Under Partial Task Revelation", arXiv:2609.21523 (v2),
   https://arxiv.org/abs/2609.21523. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_21523.Defs
public import Mathlib.Order.SupIndep

import Papers.arxiv_2609_21523.ExactFrontier
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Direct-Sum Makespan Equivalence and Graham's LPT Guarantee

Formalizes the direct-sum equivalence between retained-state minimization and identical-machine
makespan scheduling $P \parallel C_{\max}$ as well as Graham's 1969 longest-processing-time-first
(LPT) guarantee $(4/3 - 1/(3K))$ in Proposition 2.6 (`prop:ptas`, eq. `eq:lpt`) of Katende
(arXiv:2609.21523v2).

## Main declarations

- **Makespan scheduling equivalence**: `assignMakespan`, `makespan_eq_sInf_assignMakespan`,
  `exists_assign_makespan`, `le_assignMakespan`, `makespan_le_assignMakespan`,
  `sum_le_mul_makespan`, `partitionFrontier`, `partitionFrontier_partitionOfAdvice_eq`,
  `exactFrontier_sub_commonCore_eq_makespan`.
- **Graham's LPT algorithm & bound (`eq:lpt`)**: `minLoadMachine`, `greedySeq`, `lptAssign`,
  `graham_lpt_nat_bound`, `graham_lpt_bound`, `prop_ptas_lpt`.

## Source correspondence

- `main.tex` (arXiv:2609.21523v2): Proposition 2.6 (`prop:ptas`,
  L239–257), eq. `eq:lpt` (L241–245).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_21523

open Module

/-! ### Section 1: Identical-Machine Makespan Equivalence (`P || C_max`) -/

section SchedulingEquiv

/-- Makespan of a machine assignment `a : ι → Fin K` for job sizes `g : ι → ℕ`. -/
def assignMakespan {ι : Type*} [Fintype ι]
    (g : ι → ℕ) (K : ℕ) (a : ι → Fin K) : ℕ :=
  (Finset.univ : Finset (Fin K)).sup fun j ↦
    ∑ u ∈ Finset.univ.filter (fun v ↦ a v = j), g u

lemma assignMakespan_def {ι : Type*} [Fintype ι]
    (g : ι → ℕ) (K : ℕ) (a : ι → Fin K) :
    assignMakespan g K a = (Finset.univ : Finset (Fin K)).sup fun j ↦
      ∑ u ∈ Finset.univ.filter (fun v ↦ a v = j), g u := by
  rfl

lemma assignMakespan_of_partition {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ℕ) {K : ℕ} (a : ι → Fin K) :
    (partitionOfAdvice a).parts.sup (fun C ↦ ∑ u ∈ C, g u) = assignMakespan g K a := by
  classical
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun C hC ↦ ?_
    obtain ⟨_, j, hj⟩ := (mem_parts_partitionOfAdvice_iff a C).mp hC
    rw [hj, assignMakespan_def]
    exact Finset.le_sup (f := fun j' : Fin K ↦
      ∑ u ∈ Finset.univ.filter (fun v ↦ a v = j'), g u) (Finset.mem_univ j)
  · refine Finset.sup_le fun j _ ↦ ?_
    let Cj := Finset.univ.filter (fun v : ι ↦ a v = j)
    by_cases hne : Cj.Nonempty
    · have hmem : Cj ∈ (partitionOfAdvice a).parts :=
        (mem_parts_partitionOfAdvice_iff a Cj).mpr ⟨hne, j, rfl⟩
      exact Finset.le_sup (f := fun C : Finset ι ↦ ∑ u ∈ C, g u) hmem
    · have h0 : Cj = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      change ∑ u ∈ Cj, g u ≤ _
      rw [h0, Finset.sum_empty]
      exact Nat.zero_le _

/-- Equivalence between `makespan g K` (partition formulation) and minimum assignment makespan on
`K` identical machines. -/
theorem makespan_eq_sInf_assignMakespan {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ℕ) {K : ℕ} (hK : 1 ≤ K) :
    makespan g K = sInf { m : ℕ | ∃ a : ι → Fin K, assignMakespan g K a = m } := by
  classical
  rw [makespan_def g hK]
  let S_part : Set ℕ := { m : ℕ | ∃ P : Finpartition (Finset.univ : Finset ι),
    P.parts.card ≤ K ∧ P.parts.sup (fun C ↦ ∑ u ∈ C, g u) = m }
  let S_ass : Set ℕ := { m : ℕ | ∃ a : ι → Fin K, assignMakespan g K a = m }
  have ha0 : S_ass.Nonempty := ⟨assignMakespan g K (fun _ ↦ ⟨0, hK⟩), fun _ ↦ ⟨0, hK⟩, rfl⟩
  have hp0 : S_part.Nonempty := by
    let a0 : ι → Fin K := fun _ ↦ ⟨0, hK⟩
    exact ⟨_, partitionOfAdvice a0, card_partitionOfAdvice_le a0, rfl⟩
  refine le_antisymm ?_ ?_
  · refine le_csInf ha0 ?_
    rintro m ⟨a, rfl⟩
    refine Nat.sInf_le (s := S_part) ⟨partitionOfAdvice a, card_partitionOfAdvice_le a, ?_⟩
    exact assignMakespan_of_partition g a
  · refine le_csInf hp0 ?_
    rintro m ⟨P, hcard, rfl⟩
    obtain ⟨a, _, hfib_P⟩ := exists_advice_of_finpartition P hcard
    have hle : assignMakespan g K a ≤ P.parts.sup (fun C ↦ ∑ u ∈ C, g u) := by
      refine Finset.sup_le fun j _ ↦ ?_
      let Cj := Finset.univ.filter (fun v ↦ a v = j)
      by_cases hne : Cj.Nonempty
      · exact Finset.le_sup (f := fun C ↦ ∑ u ∈ C, g u) (hfib_P j hne)
      · have h0 : Cj = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        change ∑ u ∈ Cj, g u ≤ _
        rw [h0, Finset.sum_empty]
        exact Nat.zero_le _
    exact (Nat.sInf_le (s := S_ass) ⟨a, rfl⟩).trans hle

theorem exists_assign_makespan {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ℕ) {K : ℕ} (hK : 1 ≤ K) :
    ∃ a : ι → Fin K, assignMakespan g K a = makespan g K := by
  rw [makespan_eq_sInf_assignMakespan g hK]
  have hne : { m : ℕ | ∃ a : ι → Fin K, assignMakespan g K a = m }.Nonempty :=
    ⟨assignMakespan g K (fun _ ↦ ⟨0, hK⟩), fun _ ↦ ⟨0, hK⟩, rfl⟩
  exact Nat.sInf_mem hne

theorem makespan_le_assignMakespan {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ℕ) {K : ℕ} (hK : 1 ≤ K) (a : ι → Fin K) :
    makespan g K ≤ assignMakespan g K a := by
  rw [makespan_eq_sInf_assignMakespan g hK]
  exact Nat.sInf_le (s := { m : ℕ | ∃ a' : ι → Fin K, assignMakespan g K a' = m }) ⟨a, rfl⟩

theorem le_assignMakespan {ι : Type*} [Fintype ι]
    (g : ι → ℕ) (K : ℕ) (a : ι → Fin K) (u : ι) :
    g u ≤ assignMakespan g K a := by
  have hu : u ∈ Finset.univ.filter (fun v ↦ a v = a u) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
  have h1 : g u ≤ ∑ v ∈ Finset.univ.filter (fun v ↦ a v = a u), g v :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hu
  exact h1.trans (Finset.le_sup (f := fun j : Fin K ↦
    ∑ v ∈ Finset.univ.filter (fun v ↦ a v = j), g v) (Finset.mem_univ (a u)))

theorem le_makespan {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ℕ) {K : ℕ} (hK : 1 ≤ K) (u : ι) :
    g u ≤ makespan g K := by
  obtain ⟨a, ha⟩ := exists_assign_makespan g hK
  rw [← ha]
  exact le_assignMakespan g K a u

private lemma sum_eq_sum_assignLoads {ι : Type*} [Fintype ι]
    (g : ι → ℕ) (K : ℕ) (a : ι → Fin K) :
    ∑ u : ι, g u = ∑ j : Fin K, ∑ u ∈ Finset.univ.filter (fun v ↦ a v = j), g u := by
  rw [← Finset.sum_fiberwise (Finset.univ : Finset ι) a g]

theorem sum_le_mul_assignMakespan {ι : Type*} [Fintype ι]
    (g : ι → ℕ) (K : ℕ) (a : ι → Fin K) :
    ∑ u : ι, g u ≤ K * assignMakespan g K a := by
  calc ∑ u : ι, g u
      = ∑ j : Fin K, ∑ u ∈ Finset.univ.filter (fun v ↦ a v = j), g u :=
        sum_eq_sum_assignLoads g K a
    _ ≤ ∑ _j : Fin K, assignMakespan g K a :=
        Finset.sum_le_sum fun j hj ↦
          Finset.le_sup (f := fun j' : Fin K ↦
            ∑ u ∈ Finset.univ.filter (fun v ↦ a v = j'), g u) hj
    _ = K * assignMakespan g K a := by simp

theorem sum_le_mul_makespan {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ℕ) {K : ℕ} (hK : 1 ≤ K) :
    ∑ u : ι, g u ≤ K * makespan g K := by
  obtain ⟨a, ha⟩ := exists_assign_makespan g hK
  rw [← ha]
  exact sum_le_mul_assignMakespan g K a

/-- Retained dimension of a partition `P` for task family `T`. -/
noncomputable def partitionFrontier {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (P : Finpartition (Finset.univ : Finset ι)) : ℕ :=
  P.parts.sup (fun C ↦ stackedRank T C)

lemma partitionFrontier_def {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (P : Finpartition (Finset.univ : Finset ι)) :
    partitionFrontier T P = P.parts.sup (fun C ↦ stackedRank T C) := by
  rfl

private lemma finrank_biSup_eq_sum_of_iSupIndep_loc {ι : Type*} {E : Type*}
    [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {S : ι → Submodule ℝ E} (hind : iSupIndep S) (C : Finset ι) :
    Module.finrank ℝ (↥(⨆ u ∈ C, S u : Submodule ℝ E)) =
      ∑ u ∈ C, Module.finrank ℝ (S u) := by
  classical
  induction C using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hsup_eq : (⨆ u ∈ insert a s, S u) = S a ⊔ ⨆ u ∈ s, S u := by
      refine le_antisymm ?_ ?_
      · refine iSup₂_le fun u hu ↦ ?_
        rcases Finset.mem_insert.mp hu with rfl | hus
        · exact le_sup_left
        · exact (le_biSup S hus).trans le_sup_right
      · exact sup_le (le_biSup S (Finset.mem_insert_self a s))
          (iSup₂_le fun u hus ↦ le_biSup S (Finset.mem_insert_of_mem hus))
    rw [hsup_eq, Finset.sum_insert ha]
    have hdisj : Disjoint (S a) (⨆ u ∈ s, S u) := by
      have h1 : (⨆ u ∈ s, S u) ≤ ⨆ u ∈ ({a}ᶜ : Set ι), S u := by
        refine iSup₂_le fun u hu ↦ ?_
        have hne : u ≠ a := fun heq ↦ ha (heq ▸ hu)
        exact le_iSup₂ (f := fun v _ ↦ S v) u hne
      exact (hind.disjoint_biSup (x := a) (y := ({a}ᶜ : Set ι)) (by simp)).mono_right h1
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (S a) (⨆ u ∈ s, S u)
    rw [hdisj.eq_bot, finrank_bot, add_zero] at hadd
    rw [hadd, ih]

/-- Under globally direct quotient innovations, the retained dimension of `partitionOfAdvice a`
equals `c + assignMakespan g K a`. -/
theorem partitionFrontier_partitionOfAdvice_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (hind : iSupIndep (quotientInnovation T)) {K : ℕ} (a : ι → Fin K) :
    let c := Module.finrank ℝ (commonCore T)
    let g := fun u ↦ Module.finrank ℝ (quotientInnovation T u)
    partitionFrontier T (partitionOfAdvice a) = c + assignMakespan g K a := by
  intro c g
  rw [partitionFrontier_def, ← assignMakespan_of_partition g a]
  obtain ⟨u₀⟩ := ‹Nonempty ι›
  let C₀ : Finset ι := Finset.univ.filter (fun v ↦ a v = a u₀)
  have hC₀_mem : C₀ ∈ (partitionOfAdvice a).parts :=
    (mem_parts_partitionOfAdvice_iff a C₀).mpr
      ⟨⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩, a u₀, rfl⟩
  have hrank_cell : ∀ C ∈ (partitionOfAdvice a).parts,
      stackedRank T C = c + ∑ u ∈ C, g u := fun C hC ↦ by
    have hne : C.Nonempty := ((mem_parts_partitionOfAdvice_iff a C).mp hC).1
    rw [stackedRank_eq_finrank_commonCore_add_biSup T hne,
      finrank_biSup_eq_sum_of_iSupIndep_loc hind C]
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun C hC ↦ ?_
    rw [hrank_cell C hC]
    exact Nat.add_le_add_left (Finset.le_sup (f := fun D ↦ ∑ u ∈ D, g u) hC) c
  · have hc_le : c ≤ (partitionOfAdvice a).parts.sup (fun C ↦ stackedRank T C) := by
      have h0 : c ≤ stackedRank T C₀ := by rw [hrank_cell C₀ hC₀_mem]; exact Nat.le_add_right _ _
      exact h0.trans (Finset.le_sup (f := fun C ↦ stackedRank T C) hC₀_mem)
    refine Nat.add_le_of_le_sub' hc_le (Finset.sup_le fun C hC ↦ ?_)
    have h1 := Finset.le_sup (f := fun D ↦ stackedRank T D) hC
    rw [hrank_cell C hC] at h1
    omega

/-- **Proposition 2.6 (`prop:ptas`, direct-sum scheduling equivalence).**
After subtracting the irreducible core `c`, minimizing retained state equals minimizing
identical-machine makespan `M_K(g)`. -/
theorem exactFrontier_sub_commonCore_eq_makespan {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (hind : iSupIndep (quotientInnovation T)) {K : ℕ} (hK : 1 ≤ K) :
    let c := Module.finrank ℝ (commonCore T)
    let g := fun u ↦ Module.finrank ℝ (quotientInnovation T u)
    c ≤ exactFrontier T K ∧ exactFrontier T K - c = makespan g K := by
  intro c g
  have heq := exactFrontier_eq_commonCore_add_makespan_of_iSupIndep T hind hK
  exact ⟨by rw [heq]; exact Nat.le_add_right _ _, by rw [heq]; exact Nat.add_sub_cancel_left _ _⟩

end SchedulingEquiv

/-! ### Section 2: Longest-Processing-Time-First (LPT) and Graham's 1969 Bound -/

section GrahamLPT

/-- Aux helper selecting the index `< k` (up to `K`) with minimum load. -/
def minLoadAux {K : ℕ} (hK : 1 ≤ K) (loads : Fin K → ℕ) : ℕ → Fin K
  | 0 => ⟨0, hK⟩
  | k + 1 =>
    let best := minLoadAux hK loads k
    if hk : k < K then
      if loads ⟨k, hk⟩ < loads best then ⟨k, hk⟩ else best
    else best

lemma minLoadAux_le {K : ℕ} (hK : 1 ≤ K) (loads : Fin K → ℕ) :
    ∀ k (j : Fin K), j.1 < k → loads (minLoadAux hK loads k) ≤ loads j
  | 0, j, hj => by omega
  | k + 1, j, hj => by
    simp only [minLoadAux]
    by_cases hk : k < K
    · simp only [hk, ↓reduceDIte]
      have hjk : j.1 < k ∨ j.1 = k := by omega
      rcases hjk with hlt | heq
      · have ih := minLoadAux_le hK loads k j hlt
        split_ifs with hc
        · exact hc.le.trans ih
        · exact ih
      · have hjeq : j = ⟨k, hk⟩ := Fin.ext heq
        subst hjeq
        split_ifs with hc
        · exact le_rfl
        · exact Nat.le_of_not_lt hc
    · simp only [hk, ↓reduceDIte]
      exact minLoadAux_le hK loads k j (Nat.lt_of_lt_of_le j.isLt (Nat.not_lt.mp hk))

/-- Machine index `< K` with minimum current load. -/
def minLoadMachine {K : ℕ} (hK : 1 ≤ K) (loads : Fin K → ℕ) : Fin K :=
  minLoadAux hK loads K

theorem minLoadMachine_le {K : ℕ} (hK : 1 ≤ K) (loads : Fin K → ℕ) (j : Fin K) :
    loads (minLoadMachine hK loads) ≤ loads j :=
  minLoadAux_le hK loads K j j.2

/-- Prefix execution of greedy list scheduling on sorted jobs `w : Fin m → ℕ`. -/
def greedySeq {m K : ℕ} (hK : 1 ≤ K) (w : Fin m → ℕ) :
    ℕ → (Fin m → Fin K) × (Fin K → ℕ)
  | 0 => (fun _ ↦ ⟨0, hK⟩, fun _ ↦ 0)
  | t + 1 =>
    let st := greedySeq hK w t
    if ht : t < m then
      let j₀ := minLoadMachine hK st.2
      (fun i ↦ if i.1 = t then j₀ else st.1 i,
       fun j ↦ if j = j₀ then st.2 j + w ⟨t, ht⟩ else st.2 j)
    else st

private lemma greedySeq_assign_eq {m K : ℕ} (hK : 1 ≤ K) (w : Fin m → ℕ)
    {t k : ℕ} (htk : t ≤ k) {i : Fin m} (hit : i.1 < t) :
    (greedySeq hK w k).1 i = (greedySeq hK w t).1 i := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_or_lt_of_le htk with rfl | hlt
    · rfl
    · have hle : t ≤ k := Nat.le_of_lt_succ hlt
      simp only [greedySeq]
      split_ifs with hk
      · have hne : i.1 ≠ k := by omega
        simp only [hne, ↓reduceIte, ih hle]
      · exact ih hle

private lemma greedySeq_loads_eq {m K : ℕ} (hK : 1 ≤ K) (w : Fin m → ℕ)
    (k : ℕ) (hk : k ≤ m) (j : Fin K) :
    (greedySeq hK w k).2 j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k ∧ (greedySeq hK w k).1 i = j), w i := by
  induction k with
  | zero =>
    simp [greedySeq]
  | succ k ih =>
    have hk_lt : k < m := hk
    have hk_le : k ≤ m := Nat.le_of_lt hk_lt
    have ihj := ih hk_le
    let st := greedySeq hK w k
    let j₀ := minLoadMachine hK st.2
    have hstep : greedySeq hK w (k + 1) =
        (fun i ↦ if i.1 = k then j₀ else st.1 i,
         fun j' ↦ if j' = j₀ then st.2 j' + w ⟨k, hk_lt⟩ else st.2 j') := by
      simp [greedySeq, hk_lt, st, j₀]
    rw [hstep]
    have hfilt_eq : Finset.univ.filter
        (fun i : Fin m ↦ i.1 < k + 1 ∧ (if i.1 = k then j₀ else st.1 i) = j) =
        if j = j₀ then
          insert ⟨k, hk_lt⟩ (Finset.univ.filter (fun i : Fin m ↦ i.1 < k ∧ st.1 i = j))
        else Finset.univ.filter (fun i : Fin m ↦ i.1 < k ∧ st.1 i = j) := by
      ext i
      split_ifs with hjj
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]
        constructor
        · rintro ⟨hlt, ha⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hi | hi
          · right; exact ⟨hi, by simpa [show i.1 ≠ k by omega] using ha⟩
          · left; exact hi
        · rintro (heq | ⟨hi, ha⟩)
          · rw [heq]; exact ⟨Nat.lt_succ_self k, by simp [hjj]⟩
          · exact ⟨Nat.lt_succ_of_lt hi, by simp [show i.1 ≠ k by omega, ha]⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hlt, ha⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hi | hi
          · exact ⟨hi, by simpa [show i.1 ≠ k by omega] using ha⟩
          · simp [hi] at ha; exact absurd ha.symm hjj
        · rintro ⟨hi, ha⟩
          exact ⟨Nat.lt_succ_of_lt hi, by simp [show i.1 ≠ k by omega, ha]⟩
    dsimp only
    rw [hfilt_eq]
    split_ifs with hjj
    · have hnot : ⟨k, hk_lt⟩ ∉
          Finset.univ.filter (fun i : Fin m ↦ i.1 < k ∧ st.1 i = j) := by
        simp
      rw [Finset.sum_insert hnot, ihj, add_comm]
    · exact ihj

private lemma greedySeq_loads_sum {m K : ℕ} (hK : 1 ≤ K) (w : Fin m → ℕ)
    (k : ℕ) (hk : k ≤ m) :
    ∑ j : Fin K, (greedySeq hK w k).2 j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k), w i := by
  have hloads : ∀ j : Fin K, (greedySeq hK w k).2 j =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k ∧ (greedySeq hK w k).1 i = j), w i :=
    fun j ↦ greedySeq_loads_eq hK w k hk j
  simp_rw [hloads]
  rw [← Finset.sum_fiberwise (Finset.univ.filter (fun i : Fin m ↦ i.1 < k))
    (greedySeq hK w k).1 w]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

private lemma greedySeq_mono_loads {m K : ℕ} (hK : 1 ≤ K) (w : Fin m → ℕ) :
    ∀ k j, (greedySeq hK w k).2 j ≤ (greedySeq hK w (k + 1)).2 j := fun k j ↦ by
  dsimp only [greedySeq]
  split_ifs with hk
  · dsimp only; split_ifs <;> omega
  · exact le_rfl

private lemma greedySeq_sup_mono {m K : ℕ} (hK : 1 ≤ K) (w : Fin m → ℕ) :
    Monotone (fun k ↦ (Finset.univ : Finset (Fin K)).sup (greedySeq hK w k).2) := by
  intro a b hab
  induction hab with
  | refl => exact le_rfl
  | step _ ih =>
    refine ih.trans (Finset.sup_le fun j hj ↦ ?_)
    exact (greedySeq_mono_loads hK w _ j).trans
      (Finset.le_sup (f := (greedySeq hK w _).2) hj)

/-- Graham's 1969 LPT bound on a descending job sequence `w : Fin m → ℕ`. -/
theorem graham_lpt_nat_bound {m K : ℕ} (hK : 1 ≤ K) {w : Fin m → ℕ} (hw : Antitone w) :
    3 * K * assignMakespan w K (greedySeq hK w m).1 ≤ (4 * K - 1) * makespan w K := by
  classical
  let a := (greedySeq hK w m).1
  let M := assignMakespan w K a
  let opt := makespan w K
  have hM_eq : M = (Finset.univ : Finset (Fin K)).sup (greedySeq hK w m).2 := by
    simp only [M, assignMakespan_def]
    congr 1; ext j
    have h := greedySeq_loads_eq hK w m le_rfl j
    rw [h]
    congr 1; ext i; simp [a]
  by_cases hle : M ≤ opt
  · calc 3 * K * M ≤ 3 * K * opt := Nat.mul_le_mul_left _ hle
      _ ≤ (4 * K - 1) * opt := Nat.mul_le_mul_right _ (by omega)
  have hopt_lt : opt < M := Nat.lt_of_not_ge hle
  let stepMax (k : ℕ) : ℕ := (Finset.univ : Finset (Fin K)).sup (greedySeq hK w k).2
  have hex : ∃ k, M ≤ stepMax k := ⟨m, le_of_eq hM_eq⟩
  let k₀ := Nat.find hex
  have hk₀_le : k₀ ≤ m := Nat.find_min' hex (le_of_eq hM_eq)
  have hk₀_spec : M ≤ stepMax k₀ := Nat.find_spec hex
  have hk₀_pos : 1 ≤ k₀ := by
    by_contra! h0
    have hz : k₀ = 0 := by omega
    have hmax0 : stepMax 0 = 0 := by simp [stepMax, greedySeq]
    rw [hz, hmax0] at hk₀_spec
    omega
  let t := k₀ - 1
  have ht_eq : k₀ = t + 1 := by omega
  have ht_lt : t < m := by omega
  have hprev_lt : stepMax t < M := by
    have h := Nat.find_min hex (show t < k₀ by omega)
    omega
  let loads := (greedySeq hK w t).2
  let j₀ := minLoadMachine hK loads
  have hstep_loads : (greedySeq hK w (t + 1)).2 =
      fun j ↦ if j = j₀ then loads j + w ⟨t, ht_lt⟩ else loads j := by
    simp [greedySeq, ht_lt, loads, j₀]
  have hM_att : M = loads j₀ + w ⟨t, ht_lt⟩ := by
    have hsup_le : stepMax (t + 1) ≤ max (stepMax t) (loads j₀ + w ⟨t, ht_lt⟩) := by
      refine Finset.sup_le fun j hj ↦ ?_
      change (greedySeq hK w (t + 1)).2 j ≤ _
      rw [hstep_loads]
      dsimp only
      split_ifs with hjj
      · subst hjj; exact le_max_right _ _
      · exact (Finset.le_sup (f := loads) hj).trans (le_max_left _ _)
    have hj₀_le : loads j₀ + w ⟨t, ht_lt⟩ ≤ stepMax (t + 1) := by
      dsimp only [stepMax]
      have h1 := Finset.le_sup (f := fun j ↦ if j = j₀ then loads j + w ⟨t, ht_lt⟩ else loads j)
        (Finset.mem_univ j₀)
      simp only [↓reduceIte] at h1
      rwa [← hstep_loads] at h1
    have hstep_le_M : stepMax (t + 1) ≤ M := by
      rw [hM_eq]; exact greedySeq_sup_mono hK w (by omega)
    have hk₀_ge : M ≤ stepMax (t + 1) := ht_eq ▸ hk₀_spec
    have hstep_eq_M : stepMax (t + 1) = M := le_antisymm hstep_le_M hk₀_ge
    omega
  by_cases hsmall : 3 * w ⟨t, ht_lt⟩ ≤ opt
  · have hsum_t : K * loads j₀ + w ⟨t, ht_lt⟩ ≤ K * opt := by
      have hmin_sum : K * loads j₀ ≤ ∑ j : Fin K, loads j := by
        calc K * loads j₀
            = ∑ _j : Fin K, loads j₀ := by simp
          _ ≤ ∑ j : Fin K, loads j :=
              Finset.sum_le_sum fun j _ ↦ minLoadMachine_le hK loads j
      have hloads_sum : ∑ j : Fin K, loads j =
          ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < t), w i :=
        greedySeq_loads_sum hK w t ht_lt.le
      have htot_sum : (∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < t), w i) +
          w ⟨t, ht_lt⟩ ≤ ∑ i : Fin m, w i := by
        have hnot : ⟨t, ht_lt⟩ ∉ Finset.univ.filter (fun i : Fin m ↦ i.1 < t) := by simp
        rw [add_comm, ← Finset.sum_insert hnot]
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
      exact (Nat.add_le_add_right (hmin_sum.trans_eq hloads_sum) _).trans
        (htot_sum.trans (sum_le_mul_makespan w hK))
    have hKM : K * M ≤ K * opt + (K - 1) * w ⟨t, ht_lt⟩ := by
      have h1 : K * M = K * loads j₀ + K * w ⟨t, ht_lt⟩ := by rw [hM_att, mul_add]
      have h2 : K * w ⟨t, ht_lt⟩ = w ⟨t, ht_lt⟩ + (K - 1) * w ⟨t, ht_lt⟩ := by
        cases K with | zero => omega | succ k => simp [Nat.succ_mul]; omega
      linarith
    calc 3 * K * M = 3 * (K * M) := by ring
      _ ≤ 3 * (K * opt + (K - 1) * w ⟨t, ht_lt⟩) := Nat.mul_le_mul_left 3 hKM
      _ = 3 * K * opt + (K - 1) * (3 * w ⟨t, ht_lt⟩) := by ring
      _ ≤ 3 * K * opt + (K - 1) * opt := Nat.add_le_add_left (Nat.mul_le_mul_left _ hsmall) _
      _ = (3 * K + (K - 1)) * opt := by ring
      _ = (4 * K - 1) * opt := by congr 1; omega
  · exfalso
    have hbig : opt < 3 * w ⟨t, ht_lt⟩ := Nat.lt_of_not_ge hsmall
    have hj₀_pos : 1 ≤ loads j₀ := by
      by_contra! h0
      have hz : loads j₀ = 0 := by omega
      have hw_le : w ⟨t, ht_lt⟩ ≤ opt := le_makespan w hK ⟨t, ht_lt⟩
      rw [hz, zero_add] at hM_att
      omega
    let at_fn := (greedySeq hK w t).1
    let cellAt (j : Fin K) : Finset (Fin m) :=
      Finset.univ.filter (fun i : Fin m ↦ i.1 < t ∧ at_fn i = j)
    let cnt (j : Fin K) : ℕ := (cellAt j).card
    have hloads_cell : ∀ j : Fin K, loads j = ∑ i ∈ cellAt j, w i :=
      fun j ↦ greedySeq_loads_eq hK w t ht_lt.le j
    have hcnt_pos : ∀ j : Fin K, 1 ≤ cnt j := fun j ↦ by
      by_contra! h0
      have hc0 : cellAt j = ∅ := Finset.card_eq_zero.mp (by change cnt j = 0; omega)
      have hlj0 : loads j = 0 := by rw [hloads_cell j, hc0, Finset.sum_empty]
      have hle_j : loads j₀ ≤ loads j := minLoadMachine_le hK loads j
      omega
    have hbig_sum : opt < loads j₀ + w ⟨t, ht_lt⟩ := by
      rw [← hM_att]; exact hopt_lt
    let R₁ : Finset (Fin K) := Finset.univ.filter (fun j ↦ cnt j = 1)
    let R₂ : Finset (Fin K) := Finset.univ.filter (fun j ↦ 2 ≤ cnt j)
    have hpart_K : R₁ ∪ R₂ = Finset.univ ∧ Disjoint R₁ R₂ := by
      constructor
      · ext j; simp only [R₁, R₂, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; have := hcnt_pos j; omega
      · rw [Finset.disjoint_left]
        intro j h1 h2
        simp only [R₁, R₂, Finset.mem_filter] at h1 h2
        omega
    have hsum_cnt : t = ∑ j : Fin K, cnt j := by
      let S_t : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.1 < t)
      have hS_t_card : S_t.card = t := by
        have himg : S_t.image Fin.val = Finset.range t := by
          ext x
          simp only [S_t, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_range]
          constructor
          · rintro ⟨i, hi, rfl⟩; exact hi
          · intro hx; exact ⟨⟨x, hx.trans ht_lt⟩, hx, rfl⟩
        rw [← Finset.card_image_of_injective S_t Fin.val_injective, himg, Finset.card_range]
      have hfib : S_t.card = ∑ j : Fin K, (S_t.filter (fun i ↦ at_fn i = j)).card := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := at_fn) (t := Finset.univ)
          (fun _ _ ↦ Finset.mem_univ _)]
      rw [← hS_t_card, hfib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; ext i
      simp only [S_t, cellAt, Finset.mem_filter, Finset.mem_univ, true_and]
    let r := R₁.card
    have hr_le : r ≤ K := (Finset.card_le_univ R₁).trans_eq (Fintype.card_fin K)
    have hR₂_card : R₂.card = K - r := by
      have h1 := Finset.card_union_of_disjoint hpart_K.2
      rw [hpart_K.1, Finset.card_univ, Fintype.card_fin] at h1
      omega
    have ht_ge : 2 * K - r ≤ t := by
      have hsum_split : ∑ j : Fin K, cnt j = (∑ j ∈ R₁, cnt j) + (∑ j ∈ R₂, cnt j) := by
        rw [← hpart_K.1, Finset.sum_union hpart_K.2]
      have hr1 : ∑ j ∈ R₁, cnt j = r := by
        calc ∑ j ∈ R₁, cnt j = ∑ _j ∈ R₁, 1 :=
              Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp hj).2
          _ = r := by simp [r]
      have hr2 : 2 * (K - r) ≤ ∑ j ∈ R₂, cnt j := by
        calc 2 * (K - r) = ∑ _j ∈ R₂, 2 := by simp [hR₂_card, mul_comm]
          _ ≤ ∑ j ∈ R₂, cnt j :=
              Finset.sum_le_sum fun j hj ↦ (Finset.mem_filter.mp hj).2
      omega
    have hR₁_ex : ∀ j ∈ R₁, ∃ q : Fin m, cellAt j = {q} ∧ loads j = w q := fun j hj ↦ by
      have h1 : (cellAt j).card = 1 := (Finset.mem_filter.mp hj).2
      obtain ⟨q, hq⟩ := Finset.card_eq_one.mp h1
      exact ⟨q, hq, by rw [hloads_cell j, hq, Finset.sum_singleton]⟩
    let q : Fin K → Fin m := fun j ↦
      if hj : j ∈ R₁ then (hR₁_ex j hj).choose else ⟨t, ht_lt⟩
    have hq_spec : ∀ {j}, j ∈ R₁ → cellAt j = {q j} ∧ loads j = w (q j) := fun {j} hj ↦ by
      simp only [q, hj, ↓reduceDIte]
      exact (hR₁_ex j hj).choose_spec
    have hq_lt : ∀ {j}, j ∈ R₁ → (q j).1 < t := fun {j} hj ↦ by
      have hmem : q j ∈ cellAt j := by rw [(hq_spec hj).1]; exact Finset.mem_singleton_self _
      exact (Finset.mem_filter.mp hmem).2.1
    have hq_at : ∀ {j}, j ∈ R₁ → at_fn (q j) = j := fun {j} hj ↦ by
      have hmem : q j ∈ cellAt j := by rw [(hq_spec hj).1]; exact Finset.mem_singleton_self _
      exact (Finset.mem_filter.mp hmem).2.2
    have hq_inj : Set.InjOn q R₁ := fun j₁ hj₁ j₂ hj₂ heq ↦ by
      rw [← hq_at hj₁, ← hq_at hj₂, heq]
    have hw_pair_gt : ∀ {j}, j ∈ R₁ → ∀ {i : Fin m}, i.1 ≤ t →
        opt < w (q j) + w i := by
      intro j hj i hi
      have h1 : loads j₀ ≤ w (q j) := by
        rw [← (hq_spec hj).2]
        exact minLoadMachine_le hK loads j
      have h2 : w ⟨t, ht_lt⟩ ≤ w i := hw hi
      omega
    obtain ⟨a_opt, ha_opt⟩ := exists_assign_makespan w hK
    let usedMachs : Finset (Fin K) := R₁.image (fun j ↦ a_opt (q j))
    have hused_inj : Set.InjOn (fun j ↦ a_opt (q j)) R₁ := by
      intro j₁ hj₁ j₂ hj₂ heq
      by_contra hne
      have hq_ne : q j₁ ≠ q j₂ := fun h ↦ hne (hq_inj hj₁ hj₂ h)
      have hle_sum : w (q j₁) + w (q j₂) ≤
          ∑ i ∈ Finset.univ.filter (fun v ↦ a_opt v = a_opt (q j₁)), w i := by
        have h1 : q j₁ ∈ Finset.univ.filter (fun v ↦ a_opt v = a_opt (q j₁)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have h2 : q j₂ ∈ Finset.univ.filter (fun v ↦ a_opt v = a_opt (q j₁)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
        rw [← Finset.sum_pair hq_ne]
        exact Finset.sum_le_sum_of_subset fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h1
          · rw [Finset.mem_singleton.mp hx']; exact h2
      have hle_opt : w (q j₁) + w (q j₂) ≤ opt :=
        (hle_sum.trans (Finset.le_sup (f := fun j' : Fin K ↦
          ∑ i ∈ Finset.univ.filter (fun v ↦ a_opt v = j'), w i)
          (Finset.mem_univ _))).trans_eq ha_opt
      have hgt := hw_pair_gt hj₁ (hq_lt hj₂).le
      omega
    have hused_card : usedMachs.card = r :=
      Finset.card_image_of_injOn hused_inj
    let S_le : Finset (Fin m) := Finset.univ.filter (fun i : Fin m ↦ i.1 ≤ t)
    have hS_le_card : S_le.card = t + 1 := by
      have himg : S_le.image Fin.val = Finset.range (t + 1) := by
        ext x
        simp only [S_le, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_range]
        constructor
        · rintro ⟨i, hi, rfl⟩; omega
        · intro hx; exact ⟨⟨x, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp hx) ht_lt⟩,
            Nat.lt_succ_iff.mp hx, rfl⟩
      rw [← Finset.card_image_of_injective S_le Fin.val_injective, himg, Finset.card_range]
    let Q_set : Finset (Fin m) := R₁.image q
    have hQ_sub : Q_set ⊆ S_le := fun i hi ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hq_lt hj).le⟩
    have hQ_card : Q_set.card = r := Finset.card_image_of_injOn hq_inj
    let S_rem : Finset (Fin m) := S_le \ Q_set
    have hS_rem_card : S_rem.card = (t + 1) - r := by
      rw [Finset.card_sdiff_of_subset hQ_sub, hS_le_card, hQ_card]
    have hmap_unused : ∀ i ∈ S_rem, a_opt i ∈ (Finset.univ \ usedMachs) := fun i hi ↦ by
      rw [Finset.mem_sdiff, Finset.mem_filter] at hi
      have hi_le : i.1 ≤ t := hi.1.2
      have hi_notQ : i ∉ Q_set := hi.2
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_univ _, fun hm ↦ ?_⟩
      obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hm
      have hine : q j ≠ i := fun h ↦ hi_notQ (Finset.mem_image.mpr ⟨j, hj, h⟩)
      have hsum_pair : w (q j) + w i ≤
          ∑ v ∈ Finset.univ.filter (fun v ↦ a_opt v = a_opt (q j)), w v := by
        have h1 : q j ∈ Finset.univ.filter (fun v ↦ a_opt v = a_opt (q j)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
        have h2 : i ∈ Finset.univ.filter (fun v ↦ a_opt v = a_opt (q j)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.symm⟩
        rw [← Finset.sum_pair hine]
        exact Finset.sum_le_sum_of_subset fun x hx ↦ by
          rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact h1
          · rw [Finset.mem_singleton.mp hx']; exact h2
      have hle_opt : w (q j) + w i ≤ opt :=
        (hsum_pair.trans (Finset.le_sup (f := fun j' : Fin K ↦
          ∑ v ∈ Finset.univ.filter (fun v ↦ a_opt v = j'), w v)
          (Finset.mem_univ _))).trans_eq ha_opt
      have hgt := hw_pair_gt hj hi_le
      omega
    have hfib_le_two : ∀ m' : Fin K, (S_rem.filter (fun i ↦ a_opt i = m')).card ≤ 2 := by
      intro m'
      by_contra! hgt2
      have h3 : 3 ≤ (S_rem.filter (fun i ↦ a_opt i = m')).card := hgt2
      have hsum_big : 3 * w ⟨t, ht_lt⟩ ≤
          ∑ i ∈ S_rem.filter (fun i ↦ a_opt i = m'), w i := by
        calc 3 * w ⟨t, ht_lt⟩
            ≤ (S_rem.filter (fun i ↦ a_opt i = m')).card * w ⟨t, ht_lt⟩ :=
              Nat.mul_le_mul_right _ h3
          _ = ∑ _i ∈ S_rem.filter (fun i ↦ a_opt i = m'), w ⟨t, ht_lt⟩ := by
              rw [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ i ∈ S_rem.filter (fun i ↦ a_opt i = m'), w i := by
              refine Finset.sum_le_sum fun i hi ↦ hw ?_
              have hiS := (Finset.mem_filter.mp hi).1
              exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hiS).1).2
      have hsub : S_rem.filter (fun i ↦ a_opt i = m') ⊆
          Finset.univ.filter (fun i ↦ a_opt i = m') := fun i hi ↦
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩
      have hle_opt : ∑ i ∈ S_rem.filter (fun i ↦ a_opt i = m'), w i ≤ opt :=
        ((Finset.sum_le_sum_of_subset hsub).trans (Finset.le_sup (f := fun j' : Fin K ↦
          ∑ i ∈ Finset.univ.filter (fun v ↦ a_opt v = j'), w i) (Finset.mem_univ m'))).trans_eq
          ha_opt
      omega
    have hrem_le : S_rem.card ≤ 2 * (K - r) := by
      have hcard_fib : S_rem.card =
          ∑ m' ∈ Finset.univ \ usedMachs, (S_rem.filter (fun i ↦ a_opt i = m')).card :=
        Finset.card_eq_sum_card_fiberwise hmap_unused
      have hunused_card : (Finset.univ \ usedMachs).card = K - r := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, hused_card]
      calc S_rem.card
          = ∑ m' ∈ Finset.univ \ usedMachs, (S_rem.filter (fun i ↦ a_opt i = m')).card := hcard_fib
        _ ≤ ∑ _m' ∈ Finset.univ \ usedMachs, 2 :=
            Finset.sum_le_sum fun m' _ ↦ hfib_le_two m'
        _ = 2 * (K - r) := by simp [hunused_card, mul_comm]
    omega

/-- LPT assignment for arbitrary task family `g : ι → ℕ` on `K` machines (`1 ≤ K`). -/
noncomputable def lptAssign {ι : Type*} [Fintype ι]
    (g : ι → ℕ) {K : ℕ} (hK : 1 ≤ K) : ι → Fin K :=
  let e := Fintype.equivFin ι
  let w₀ := g ∘ e.symm
  let σ := Tuple.sortDesc w₀
  let w := w₀ ∘ σ
  let a := (greedySeq hK w (Fintype.card ι)).1
  fun u ↦ a (σ.symm (e u))

private lemma assignMakespan_perm {ι κ : Type*} [Fintype ι]
    [Fintype κ] (π : κ ≃ ι) (g : ι → ℕ) (K : ℕ) (a : ι → Fin K) :
    assignMakespan (g ∘ π) K (a ∘ π) = assignMakespan g K a := by
  simp only [assignMakespan_def]
  congr 1; ext j
  refine Finset.sum_bij (fun k _ ↦ π k) (fun k hk ↦ ?_) (fun k₁ _ k₂ _ h ↦ π.injective h)
    (fun i hi ↦ ⟨π.symm i, ?_, by simp⟩) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hk ⊢
    exact hk
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
      Equiv.apply_symm_apply] at hi ⊢
    exact hi

private lemma makespan_perm {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (π : κ ≃ ι) (g : ι → ℕ) {K : ℕ} (hK : 1 ≤ K) :
    makespan (g ∘ π) K = makespan g K := by
  rw [makespan_eq_sInf_assignMakespan _ hK, makespan_eq_sInf_assignMakespan _ hK]
  congr 1; ext m
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨a ∘ π.symm, ?_⟩
    have := assignMakespan_perm π g K (a ∘ π.symm)
    simpa [Function.comp_def] using this.symm
  · rintro ⟨a, rfl⟩
    exact ⟨a ∘ π, assignMakespan_perm π g K a⟩

/-- **Graham's 1969 LPT bound (`eq:lpt`)** on abstract job weights `g : ι → ℕ`. -/
theorem graham_lpt_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ℕ) {K : ℕ} (hK : 1 ≤ K) :
    (assignMakespan g K (lptAssign g hK) : ℝ) ≤
      (4 / 3 - 1 / (3 * (K : ℝ))) * (makespan g K : ℝ) := by
  let e := Fintype.equivFin ι
  let w₀ := g ∘ e.symm
  let σ := Tuple.sortDesc w₀
  let π : Fin (Fintype.card ι) ≃ ι := σ.trans e.symm
  have hw : Antitone (g ∘ π) := Tuple.antitone_sortDesc w₀
  have hnat := graham_lpt_nat_bound hK hw
  have ha_eq : lptAssign g hK ∘ π = (greedySeq hK (g ∘ π) (Fintype.card ι)).1 := by
    ext k; simp [lptAssign, π, w₀, σ, e, Function.comp_def]
  have hm1 : assignMakespan g K (lptAssign g hK) =
      assignMakespan (g ∘ π) K (greedySeq hK (g ∘ π) (Fintype.card ι)).1 := by
    rw [← ha_eq, assignMakespan_perm π g K (lptAssign g hK)]
  have hm2 : makespan g K = makespan (g ∘ π) K := (makespan_perm π g hK).symm
  rw [← hm1, ← hm2] at hnat
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK
  have hcast : (3 : ℝ) * (K : ℝ) * (assignMakespan g K (lptAssign g hK) : ℝ) ≤
      (4 * (K : ℝ) - 1) * (makespan g K : ℝ) := by
    have h4K : 1 ≤ 4 * K := by omega
    have hsub : ((4 * K - 1 : ℕ) : ℝ) = 4 * (K : ℝ) - 1 := by
      rw [Nat.cast_sub h4K]; norm_num
    have hnat' : ((3 * K * assignMakespan g K (lptAssign g hK) : ℕ) : ℝ) ≤
        (((4 * K - 1) * makespan g K : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa [Nat.cast_mul, hsub] using hnat'
  have h3K_pos : (0 : ℝ) < 3 * (K : ℝ) := by linarith
  have hdiv := (div_le_div_iff_of_pos_right h3K_pos).mpr hcast
  calc (assignMakespan g K (lptAssign g hK) : ℝ)
      = (3 * (K : ℝ) * (assignMakespan g K (lptAssign g hK) : ℝ)) / (3 * (K : ℝ)) := by
        field_simp
    _ ≤ ((4 * (K : ℝ) - 1) * (makespan g K : ℝ)) / (3 * (K : ℝ)) := hdiv
    _ = (4 / 3 - 1 / (3 * (K : ℝ))) * (makespan g K : ℝ) := by
        field_simp

/-- **Proposition 2.6 (`prop:ptas`, LPT guarantee eq. `eq:lpt`).**
Under globally direct quotient innovations and for `K ≥ 2`, the LPT partition satisfies
$p_{\mathrm{LPT}}(K) - c \le \bigl(\frac{4}{3} - \frac{1}{3K}\bigr)(p^*(K) - c)$. -/
theorem prop_ptas_lpt {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n : ℕ} {r : ι → ℕ}
    (T : ∀ u : ι, EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin (r u)))
    (hind : iSupIndep (quotientInnovation T)) {K : ℕ} (hK : 2 ≤ K) :
    let c := Module.finrank ℝ (commonCore T)
    let g := fun u ↦ Module.finrank ℝ (quotientInnovation T u)
    let hK1 : 1 ≤ K := le_trans (by decide) hK
    let P_lpt := partitionOfAdvice (lptAssign g hK1)
    P_lpt.parts.card ≤ K ∧
      ((partitionFrontier T P_lpt : ℝ) - c) ≤
        (4 / 3 - 1 / (3 * (K : ℝ))) * ((exactFrontier T K : ℝ) - c) := by
  intro c g hK1 P_lpt
  refine ⟨card_partitionOfAdvice_le _, ?_⟩
  have hpart := partitionFrontier_partitionOfAdvice_eq T hind (lptAssign g hK1)
  have heq := exactFrontier_sub_commonCore_eq_makespan T hind hK1
  have hbound := graham_lpt_bound g hK1
  have h_lpt_sub : (partitionFrontier T P_lpt : ℝ) - (c : ℝ) =
      (assignMakespan g K (lptAssign g hK1) : ℝ) := by
    rw [hpart, Nat.cast_add]; ring
  have h_opt_sub : (exactFrontier T K : ℝ) - (c : ℝ) = (makespan g K : ℝ) := by
    have hce : exactFrontier T K = c + makespan g K := by
      have := exactFrontier_eq_commonCore_add_makespan_of_iSupIndep T hind hK1
      exact this
    rw [hce, Nat.cast_add]; ring
  rw [h_lpt_sub, h_opt_sub]
  exact hbound

end GrahamLPT

end Papers.arxiv_2609_21523
