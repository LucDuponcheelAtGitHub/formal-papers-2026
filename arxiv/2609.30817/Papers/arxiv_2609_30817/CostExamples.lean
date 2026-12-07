module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahul Chandelkar, Samrath Singh Chadha,
   "Quadratic bounds for uncompletable words and matrix mortality", arXiv:2609.30817 (v2),
   https://arxiv.org/abs/2609.30817. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_30817.CostFinal
public import Papers.arxiv_2609_30817.ExecutableExamples

/-!
# Concrete Singleton Runs of the Cost-Accounted Solver (`arXiv:2609.30817v2`)

Defines concrete length-1 binary inputs `full = [[0], [1]]`, `cyclic = [[0]]`, and
`noPure = [[1]]` passed to `CostFinal.solveW` (`completeRun`, `cycleRun`, `missingPureRun`), proves
functional correctness of `completeRun.value` and `cycleRun.value` (`completeRun_value`,
`cycleRun_value`) and kernel-verifies `missingPureRun` (`missingPureRun_eq`), along with polynomial
cost bounds for all three runs (`completeRun_cost_le`, `cycleRun_cost_le`,
`missingPureRun_cost_le`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_30817.CostExamples.full`,
  `Papers.arxiv_2609_30817.CostExamples.full_def`,
  `Papers.arxiv_2609_30817.CostExamples.cyclic`,
  `Papers.arxiv_2609_30817.CostExamples.cyclic_def`,
  `Papers.arxiv_2609_30817.CostExamples.noPure`,
  `Papers.arxiv_2609_30817.CostExamples.noPure_def`
* `Papers.arxiv_2609_30817.CostExamples.full_lengths`,
  `Papers.arxiv_2609_30817.CostExamples.cyclic_lengths`,
  `Papers.arxiv_2609_30817.CostExamples.noPure_lengths`
* `Papers.arxiv_2609_30817.CostExamples.runSingletons`,
  `Papers.arxiv_2609_30817.CostExamples.runSingletons_def`
* `Papers.arxiv_2609_30817.CostExamples.completeRun`,
  `Papers.arxiv_2609_30817.CostExamples.completeRun_def`,
  `Papers.arxiv_2609_30817.CostExamples.completeRun_value`,
  `Papers.arxiv_2609_30817.CostExamples.completeRun_cost_le`
* `Papers.arxiv_2609_30817.CostExamples.cycleRun`,
  `Papers.arxiv_2609_30817.CostExamples.cycleRun_def`,
  `Papers.arxiv_2609_30817.CostExamples.cycleRun_value`,
  `Papers.arxiv_2609_30817.CostExamples.cycleRun_cost_le`
* `Papers.arxiv_2609_30817.CostExamples.missingPureRun`,
  `Papers.arxiv_2609_30817.CostExamples.missingPureRun_def`,
  `Papers.arxiv_2609_30817.CostExamples.missingPureRun_eq`,
  `Papers.arxiv_2609_30817.CostExamples.missingPureRun_cost_le`

## Source correspondence

* `code-bounds-proof.tex`.
* `anc/proof/Proof/CostExamples.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace CostExamples

open CostModel Target

/-- Complete length-1 binary code list `[[0], [1]]`. -/
def full : List (List (Fin 2)) := [[0], [1]]

/-- Definitional unfolding of `full`. -/
theorem full_def : full = ([[0], [1]] : List (List (Fin 2))) := rfl

/-- Incomplete cyclic length-1 binary code list `[[0]]`. -/
def cyclic : List (List (Fin 2)) := [[0]]

/-- Definitional unfolding of `cyclic`. -/
theorem cyclic_def : cyclic = ([[0]] : List (List (Fin 2))) := rfl

/-- Incomplete non-pure length-1 binary code list `[[1]]`. -/
def noPure : List (List (Fin 2)) := [[1]]

/-- Definitional unfolding of `noPure`. -/
theorem noPure_def : noPure = ([[1]] : List (List (Fin 2))) := rfl

/-- Every codeword in `full` has length `1`. -/
theorem full_lengths : ∀ c ∈ full, c.length = 1 := by
  intro c hc
  rw [full_def] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl <;> rfl

/-- Every codeword in `cyclic` has length `1`. -/
theorem cyclic_lengths : ∀ c ∈ cyclic, c.length = 1 := by
  intro c hc
  rw [cyclic_def] at hc
  have : c = [0] := by simpa using hc
  subst c
  rfl

/-- Every codeword in `noPure` has length `1`. -/
theorem noPure_lengths : ∀ c ∈ noPure, c.length = 1 := by
  intro c hc
  rw [noPure_def] at hc
  have : c = [1] := by simpa using hc
  subst c
  rfl

/-- Execute `CostFinal.solveW` on a duplicate-free nonempty list of length-1 binary codewords. -/
def runSingletons (cs : List (List (Fin 2))) (hcs : cs.Nodup) (hne : cs ≠ [])
    (hwords : ∀ c ∈ cs, c.length = 1) : Work (Option (List (Fin 2))) :=
  CostFinal.solveW cs hcs hne
    (fun c hc ↦ by rw [hwords c hc]; decide)
    (ExecutableExamples.length_one_isCode cs.toFinset
      (fun c hc ↦ hwords c (List.mem_toFinset.mp hc)))

/-- Definitional unfolding of `runSingletons`. -/
theorem runSingletons_def (cs : List (List (Fin 2))) (hcs : cs.Nodup) (hne : cs ≠ [])
    (hwords : ∀ c ∈ cs, c.length = 1) :
    runSingletons cs hcs hne hwords =
      CostFinal.solveW cs hcs hne
        (fun c hc ↦ by rw [hwords c hc]; decide)
        (ExecutableExamples.length_one_isCode cs.toFinset
          (fun c hc ↦ hwords c (List.mem_toFinset.mp hc))) := rfl

/-- Cost-accounted run of `CostFinal.solveW` on `full = [[0], [1]]`. -/
def completeRun : Work (Option (List (Fin 2))) :=
  runSingletons full (by decide) (by decide) full_lengths

/-- Definitional unfolding of `completeRun`. -/
theorem completeRun_def :
    completeRun = runSingletons full (by decide) (by decide) full_lengths := rfl

/-- Cost-accounted run of `CostFinal.solveW` on `cyclic = [[0]]`. -/
def cycleRun : Work (Option (List (Fin 2))) :=
  runSingletons cyclic (by decide) (by decide) cyclic_lengths

/-- Definitional unfolding of `cycleRun`. -/
theorem cycleRun_def :
    cycleRun = runSingletons cyclic (by decide) (by decide) cyclic_lengths := rfl

/-- Cost-accounted run of `CostFinal.solveW` on `noPure = [[1]]`. -/
def missingPureRun : Work (Option (List (Fin 2))) :=
  runSingletons noPure (by decide) (by decide) noPure_lengths

/-- Definitional unfolding of `missingPureRun`. -/
theorem missingPureRun_def :
    missingPureRun = runSingletons noPure (by decide) (by decide) noPure_lengths := rfl

private theorem full_completable (w : List (Fin 2)) : Completable full.toFinset w := by
  rw [completable_def]
  refine ⟨w.map List.singleton, ?_, ?_⟩
  · intro c hc
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
    rw [full_def]
    simp only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
      Finset.mem_insert, Finset.mem_singleton]
    match a with
    | ⟨0, _⟩ => left; rfl
    | ⟨1, _⟩ => right; rfl
  · have hflat : (w.map List.singleton).flatten = w := by
      induction w with
      | nil => rfl
      | cons a w ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl
    rw [hflat]

private theorem cyclic_not_completable_one : ¬ Completable cyclic.toFinset [1] := by
  rw [completable_def]
  rintro ⟨cs, hcs, hinf⟩
  have hmem : (1 : Fin 2) ∈ cs.flatten := hinf.subset (by simp)
  obtain ⟨c, hc, h1⟩ := List.mem_flatten.mp hmem
  have hc0 : c = [0] := by simpa [cyclic_def] using hcs c hc
  subst hc0
  simp at h1

/-- `completeRun` outputs `none`, certifying completeness of `[[0], [1]]`. -/
theorem completeRun_value : completeRun.value = none := by
  have hs := CostFinal.solveW_flower_correct full (by decide) (by decide)
    (fun c hc ↦ by rw [full_lengths c hc]; decide)
    (ExecutableExamples.length_one_isCode full.toFinset
      (fun c hc ↦ full_lengths c (List.mem_toFinset.mp hc)))
  rw [← runSingletons_def full _ _ full_lengths, ← completeRun_def] at hs
  cases h : completeRun.value with
  | none => rfl
  | some w =>
    rw [h] at hs
    exact (hs.2.1 (full_completable w)).elim

/-- Register work of `completeRun` satisfies the explicit degree-14 polynomial bound. -/
theorem completeRun_cost_le :
    completeRun.cost ≤ 4174 * (CodeAutomaton.totalLength full.toFinset + 2 + 1) ^ 14 := by
  rw [completeRun_def, runSingletons_def]
  exact CostFinal.solveW_polynomial full (by decide) (by decide)
    (fun c hc ↦ by rw [full_lengths c hc]; decide)
    (ExecutableExamples.length_one_isCode full.toFinset
      (fun c hc ↦ full_lengths c (List.mem_toFinset.mp hc)))

/-- `cycleRun` outputs `some [1]` (a length-1 uncompletable word for `[[0]]`). -/
theorem cycleRun_value : cycleRun.value = some [1] := by
  have hmax : CodeAutomaton.maxLength cyclic.toFinset = 1 := by
    apply Nat.le_antisymm
    · rw [CodeAutomaton.maxLength_def]
      refine Finset.sup_le fun c hc ↦ ?_
      rw [cyclic_lengths c (List.mem_toFinset.mp hc)]
    · have hc : [0] ∈ cyclic.toFinset := by simp [cyclic_def]
      simpa using CodeAutomaton.word_length_le_maxLength cyclic.toFinset [0] hc
  have hs := CostFinal.solveW_flower_correct cyclic (by decide) (by decide)
    (fun c hc ↦ by rw [cyclic_lengths c hc]; decide)
    (ExecutableExamples.length_one_isCode cyclic.toFinset
      (fun c hc ↦ cyclic_lengths c (List.mem_toFinset.mp hc)))
  rw [← runSingletons_def cyclic _ _ cyclic_lengths, ← cycleRun_def, hmax] at hs
  cases h : cycleRun.value with
  | none =>
    rw [h] at hs
    exact (cyclic_not_completable_one (hs [1])).elim
  | some w =>
    rw [h] at hs
    rcases hs with ⟨hlen, hnot, _⟩
    cases w with
    | nil =>
      have hnil : Completable cyclic.toFinset [] := by
        rw [completable_def]
        exact ⟨[], by simp, by simp⟩
      exact (hnot hnil).elim
    | cons a t =>
      have ht : t = [] := by
        simp only [List.length_cons] at hlen
        exact List.length_eq_zero_iff.mp (by omega)
      subst ht
      match a with
      | ⟨0, _⟩ =>
        have hzero : Completable cyclic.toFinset [0] := by
          rw [completable_def]
          refine ⟨[[0]], ?_, by simp⟩
          intro c hc
          simp only [List.mem_singleton] at hc
          subst hc
          simp [cyclic_def]
        exact (hnot hzero).elim
      | ⟨1, _⟩ => rfl

/-- Register work of `cycleRun` satisfies the explicit degree-14 polynomial bound. -/
theorem cycleRun_cost_le :
    cycleRun.cost ≤ 4174 * (CodeAutomaton.totalLength cyclic.toFinset + 2 + 1) ^ 14 := by
  rw [cycleRun_def, runSingletons_def]
  exact CostFinal.solveW_polynomial cyclic (by decide) (by decide)
    (fun c hc ↦ by rw [cyclic_lengths c hc]; decide)
    (ExecutableExamples.length_one_isCode cyclic.toFinset
      (fun c hc ↦ cyclic_lengths c (List.mem_toFinset.mp hc)))

/-- `missingPureRun` outputs `some [0]` with register cost `28`. -/
theorem missingPureRun_eq : (missingPureRun.value, missingPureRun.cost) = (some [0], 28) := by
  decide

/-- Register work of `missingPureRun` satisfies the explicit degree-14 polynomial bound. -/
theorem missingPureRun_cost_le :
    missingPureRun.cost ≤ 4174 * (CodeAutomaton.totalLength noPure.toFinset + 2 + 1) ^ 14 := by
  rw [missingPureRun_def, runSingletons_def]
  exact CostFinal.solveW_polynomial noPure (by decide) (by decide)
    (fun c hc ↦ by rw [noPure_lengths c hc]; decide)
    (ExecutableExamples.length_one_isCode noPure.toFinset
      (fun c hc ↦ noPure_lengths c (List.mem_toFinset.mp hc)))

end CostExamples

end Papers.arxiv_2609_30817
