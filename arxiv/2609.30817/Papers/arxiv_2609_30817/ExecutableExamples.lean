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

public import Papers.arxiv_2609_30817.ExecutableSolver

/-!
# Concrete Runs of the Executable Quotient Solver (`arXiv:2609.30817v2`)

Kernel-verified execution examples for `CodeAutomaton.solve` on the complete binary code
`{[0], [1]}` (`completeRun = none`) and the incomplete binary code `{[0]}` (`incompleteRun =
some [1]`), verified under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_30817.ExecutableExamples.singleton_flatten`,
  `Papers.arxiv_2609_30817.ExecutableExamples.length_one_isCode`
* `Papers.arxiv_2609_30817.ExecutableExamples.full`,
  `Papers.arxiv_2609_30817.ExecutableExamples.full_def`,
  `Papers.arxiv_2609_30817.ExecutableExamples.full_lengths`
* `Papers.arxiv_2609_30817.ExecutableExamples.partialCode`,
  `Papers.arxiv_2609_30817.ExecutableExamples.partialCode_def`,
  `Papers.arxiv_2609_30817.ExecutableExamples.partial_lengths`
* `Papers.arxiv_2609_30817.ExecutableExamples.completeRun`,
  `Papers.arxiv_2609_30817.ExecutableExamples.completeRun_def`,
  `Papers.arxiv_2609_30817.ExecutableExamples.completeRun_eq`
* `Papers.arxiv_2609_30817.ExecutableExamples.incompleteRun`,
  `Papers.arxiv_2609_30817.ExecutableExamples.incompleteRun_def`,
  `Papers.arxiv_2609_30817.ExecutableExamples.incompleteRun_eq`

## Source correspondence

* `code-bounds-proof.tex` ( and
  ).
* `anc/proof/Proof/ExecutableExamples.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace ExecutableExamples

open CodeAutomaton Target

/-- Mapping `List.singleton` over a flattened list of length-1 words recovers the original list.
-/
theorem singleton_flatten {α : Type*} (u : List (List α))
    (hu : ∀ c ∈ u, c.length = 1) : u.flatten.map List.singleton = u := by
  induction u with
  | nil => rfl
  | cons c u ih =>
    have hc := hu c (by simp)
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp hc
    simp only [List.flatten_cons, List.map_cons, List.singleton_append]
    congr 1
    exact ih (fun c hc => hu c (by simp [hc]))

/-- Any finite set of length-1 words is a uniquely decipherable code. -/
theorem length_one_isCode {α : Type*} (C : Finset (List α))
    (hC : ∀ c ∈ C, c.length = 1) : IsCode C := by
  intro u v hu hv heq
  calc
    u = u.flatten.map List.singleton := (singleton_flatten u (fun c hc => hC c (hu c hc))).symm
    _ = v.flatten.map List.singleton := congrArg (List.map List.singleton) heq
    _ = v := singleton_flatten v (fun c hc => hC c (hv c hc))

/-- The complete length-1 binary code `{[0], [1]}`. -/
def full : Finset (List (Fin 2)) := {[0], [1]}

/-- Definitional unfolding of `full`. -/
theorem full_def : full = ({[0], [1]} : Finset (List (Fin 2))) := rfl

/-- The incomplete length-1 binary code `{[0]}`. -/
def partialCode : Finset (List (Fin 2)) := {[0]}

/-- Definitional unfolding of `partialCode`. -/
theorem partialCode_def : partialCode = ({[0]} : Finset (List (Fin 2))) := rfl

/-- Every word in `full` has length `1`. -/
theorem full_lengths : ∀ c ∈ full, c.length = 1 := by
  intro c hc
  rw [full_def] at hc
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl <;> rfl

/-- Every word in `partialCode` has length `1`. -/
theorem partial_lengths : ∀ c ∈ partialCode, c.length = 1 := by
  intro c hc
  rw [partialCode_def] at hc
  have : c = [0] := by simpa using hc
  subst c
  rfl

private theorem full_completable (w : List (Fin 2)) : Completable full w := by
  rw [completable_def]
  refine ⟨w.map List.singleton, ?_, ?_⟩
  · intro c hc
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hc
    rw [full_def]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    match a with
    | ⟨0, _⟩ => left; rfl
    | ⟨1, _⟩ => right; rfl
  · have hflat : (w.map List.singleton).flatten = w := by
      induction w with
      | nil => rfl
      | cons a w ih => simp only [List.map_cons, List.flatten_cons, ih]; rfl
    rw [hflat]

private theorem partialCode_not_completable_one : ¬ Completable partialCode [1] := by
  rw [completable_def]
  rintro ⟨cs, hcs, hinf⟩
  have hmem : (1 : Fin 2) ∈ cs.flatten := hinf.subset (by simp)
  obtain ⟨c, hc, h1⟩ := List.mem_flatten.mp hmem
  rw [partialCode_def] at hcs
  have hc0 : c = [0] := by simpa using hcs c hc
  subst hc0
  simp at h1

/-- Result of running `CodeAutomaton.solve` on the complete code `full`. -/
def completeRun : Option (List (Fin 2)) :=
  resultWord (solve full 1 (by decide) (by decide)
    (by intro c hc; rw [full_lengths c hc]; decide) (length_one_isCode full full_lengths))

/-- Definitional unfolding of `completeRun`. -/
theorem completeRun_def :
    completeRun =
      resultWord (solve full 1 (by decide) (by decide)
        (by intro c hc; rw [full_lengths c hc]; decide)
        (length_one_isCode full full_lengths)) := rfl

/-- Result of running `CodeAutomaton.solve` on the incomplete code `partialCode`. -/
def incompleteRun : Option (List (Fin 2)) :=
  resultWord (solve partialCode 1 (by decide) (by decide)
    (by intro c hc; rw [partial_lengths c hc]; decide)
    (length_one_isCode partialCode partial_lengths))

/-- Definitional unfolding of `incompleteRun`. -/
theorem incompleteRun_def :
    incompleteRun =
      resultWord (solve partialCode 1 (by decide) (by decide)
        (by intro c hc; rw [partial_lengths c hc]; decide)
        (length_one_isCode partialCode partial_lengths)) := rfl

/-- Running the solver on `full` returns `none`, certifying completeness. -/
theorem completeRun_eq : completeRun = none := by
  have hspec := solve_correct full 1 (by decide) (by decide)
    (by intro c hc; rw [full_lengths c hc]; decide) (length_one_isCode full full_lengths)
  rw [← completeRun_def] at hspec
  cases h : completeRun with
  | none => rfl
  | some w =>
    rw [h] at hspec
    exact (hspec.2 (full_completable w)).elim

/-- Running the solver on `partialCode` returns `some [1]`, the uncompletable witness word. -/
theorem incompleteRun_eq : incompleteRun = some [1] := by
  have hspec := solve_correct partialCode 1 (by decide) (by decide)
    (by intro c hc; rw [partial_lengths c hc]; decide)
    (length_one_isCode partialCode partial_lengths)
  rw [← incompleteRun_def] at hspec
  cases h : incompleteRun with
  | none =>
    rw [h] at hspec
    exact (partialCode_not_completable_one (hspec [1])).elim
  | some w =>
    rw [h] at hspec
    rcases hspec with ⟨hlen, hnot⟩
    cases w with
    | nil =>
      have hnil : Completable partialCode [] := by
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
        have hzero : Completable partialCode [0] := by
          rw [completable_def]
          refine ⟨[[0]], ?_, by simp⟩
          intro c hc
          rw [partialCode_def]
          simpa using hc
        exact (hnot hzero).elim
      | ⟨1, _⟩ => rfl

end ExecutableExamples

end Papers.arxiv_2609_30817
