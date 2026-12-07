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

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.List.Infix
public import Mathlib.Order.Lattice.Nat

/-!
# Code Definitions and Target Quadratic Bounds (`arXiv:2609.30817v2`)

Core definitions for uniquely decipherable finite codes, completable and uncompletable words, the
minimum uncompletable word length `uncompletableMinLen`, and the universal quadratic bound
propositions over finite alphabets.

## Main declarations

* `Papers.arxiv_2609_30817.Target.IsCode`,
  `Papers.arxiv_2609_30817.Target.isCode_def`
* `Papers.arxiv_2609_30817.Target.Completable`,
  `Papers.arxiv_2609_30817.Target.completable_def`
* `Papers.arxiv_2609_30817.Target.uncompletableMinLen`,
  `Papers.arxiv_2609_30817.Target.uncompletableMinLen_def`,
  `Papers.arxiv_2609_30817.Target.exists_uncompletable_length_eq_uncompletableMinLen`,
  `Papers.arxiv_2609_30817.Target.uncompletableMinLen_le_of_not_completable`,
  `Papers.arxiv_2609_30817.Target.uncompletableMinLen_le_iff`
* `Papers.arxiv_2609_30817.Target.QuadraticBoundForCodes`,
  `Papers.arxiv_2609_30817.Target.quadraticBoundForCodes_def`
* `Papers.arxiv_2609_30817.Target.QuadraticBoundForGeneralCodes`,
  `Papers.arxiv_2609_30817.Target.quadraticBoundForGeneralCodes_def`,
  `Papers.arxiv_2609_30817.Target.quadraticBoundForCodes_of_general`

## Source correspondence

* `code-bounds-proof.tex` (,
  `\eqref{eq:quadratic}`, and the definitions of uniquely decipherable codes, $\mathrm{Fac}(C^*)$,
  and $U(C)$ in Section 1).
* `anc/proof/Proof/Statement.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817

namespace Target

/-- A finite set of words `C` is a (uniquely decipherable) code if equality of flattened
concatenations of codewords forces equality of the underlying codeword lists. -/
def IsCode {α : Type*} (C : Finset (List α)) : Prop :=
  ∀ u v : List (List α),
    (∀ c ∈ u, c ∈ C) → (∀ c ∈ v, c ∈ C) →
    u.flatten = v.flatten → u = v

/-- Definitional unfolding of `IsCode`. -/
theorem isCode_def {α : Type*} (C : Finset (List α)) :
    IsCode C =
      ∀ u v : List (List α),
        (∀ c ∈ u, c ∈ C) → (∀ c ∈ v, c ∈ C) →
        u.flatten = v.flatten → u = v := rfl

/-- A word `w` is completable with respect to `C` if it occurs as a contiguous factor (infix) of
some concatenation of words from `C`. -/
def Completable {α : Type*} (C : Finset (List α)) (w : List α) : Prop :=
  ∃ cs : List (List α), (∀ c ∈ cs, c ∈ C) ∧ w.IsInfix cs.flatten

/-- Definitional unfolding of `Completable`. -/
theorem completable_def {α : Type*} (C : Finset (List α)) (w : List α) :
    Completable C w =
      ∃ cs : List (List α), (∀ c ∈ cs, c ∈ C) ∧ w.IsInfix cs.flatten := rfl

/-- The minimum length of an uncompletable word over `C` (defaulting to `0` if `C` is complete). -/
noncomputable def uncompletableMinLen {α : Type*} (C : Finset (List α)) : ℕ :=
  sInf {n : ℕ | ∃ w : List α, w.length = n ∧ ¬ Completable C w}

/-- Definitional unfolding of `uncompletableMinLen`. -/
theorem uncompletableMinLen_def {α : Type*} (C : Finset (List α)) :
    uncompletableMinLen C =
      sInf {n : ℕ | ∃ w : List α, w.length = n ∧ ¬ Completable C w} := rfl

/-- When `C` is incomplete, some uncompletable word attains length `uncompletableMinLen C`. -/
theorem exists_uncompletable_length_eq_uncompletableMinLen {α : Type*}
    (C : Finset (List α)) (hincomplete : ∃ z, ¬ Completable C z) :
    ∃ w : List α, w.length = uncompletableMinLen C ∧ ¬ Completable C w := by
  obtain ⟨z, hz⟩ := hincomplete
  have hne : ({n : ℕ | ∃ w : List α, w.length = n ∧ ¬ Completable C w}).Nonempty :=
    ⟨z.length, z, rfl, hz⟩
  simpa [uncompletableMinLen_def] using Nat.sInf_mem hne

/-- Any uncompletable word gives an upper bound on `uncompletableMinLen C`. -/
theorem uncompletableMinLen_le_of_not_completable {α : Type*}
    (C : Finset (List α)) {w : List α} (hw : ¬ Completable C w) :
    uncompletableMinLen C ≤ w.length := by
  rw [uncompletableMinLen_def]
  exact Nat.sInf_le ⟨w, rfl, hw⟩

/-- For an incomplete code `C`, `uncompletableMinLen C ≤ B` holds if and only if `C` admits an
uncompletable word of length at most `B`. -/
theorem uncompletableMinLen_le_iff {α : Type*} (C : Finset (List α))
    (hincomplete : ∃ z, ¬ Completable C z) (B : ℕ) :
    uncompletableMinLen C ≤ B ↔ ∃ w : List α, w.length ≤ B ∧ ¬ Completable C w := by
  constructor
  · intro hle
    obtain ⟨w, hlen, hw⟩ := exists_uncompletable_length_eq_uncompletableMinLen C hincomplete
    exact ⟨w, hlen ▸ hle, hw⟩
  · rintro ⟨w, hlen, hw⟩
    exact (uncompletableMinLen_le_of_not_completable C hw).trans hlen

/-- The universal quadratic bound on shortest uncompletable words for finite nonempty incomplete
codes over `Fin d`. -/
def QuadraticBoundForCodes : Prop :=
  ∀ d k : ℕ, 1 ≤ k →
    ∀ C : Finset (List (Fin d)), C.Nonempty →
      (∀ c ∈ C, 0 < c.length ∧ c.length ≤ k) →
      IsCode C →
      (∃ z, ¬ Completable C z) →
      ∃ w, w.length ≤ 4 * k ^ 2 - 3 * k ∧ ¬ Completable C w

/-- Definitional unfolding of `QuadraticBoundForCodes`. -/
theorem quadraticBoundForCodes_def :
    QuadraticBoundForCodes =
      ∀ d k : ℕ, 1 ≤ k →
        ∀ C : Finset (List (Fin d)), C.Nonempty →
          (∀ c ∈ C, 0 < c.length ∧ c.length ≤ k) →
          IsCode C →
          (∃ z, ¬ Completable C z) →
          ∃ w, w.length ≤ 4 * k ^ 2 - 3 * k ∧ ¬ Completable C w := rfl

/-- The universal quadratic bound on shortest uncompletable words for finite nonempty incomplete
codes over an arbitrary finite alphabet `α`. -/
def QuadraticBoundForGeneralCodes.{u} : Prop :=
  ∀ (α : Type u) [Fintype α] (k : ℕ), 1 ≤ k →
    ∀ C : Finset (List α), C.Nonempty →
      (∀ c ∈ C, 0 < c.length ∧ c.length ≤ k) →
      IsCode C →
      (∃ z, ¬ Completable C z) →
      ∃ w, w.length ≤ 4 * k ^ 2 - 3 * k ∧ ¬ Completable C w

/-- Definitional unfolding of `QuadraticBoundForGeneralCodes`. -/
theorem quadraticBoundForGeneralCodes_def.{u} :
    QuadraticBoundForGeneralCodes.{u} =
      ∀ (α : Type u) [Fintype α] (k : ℕ), 1 ≤ k →
        ∀ C : Finset (List α), C.Nonempty →
          (∀ c ∈ C, 0 < c.length ∧ c.length ≤ k) →
          IsCode C →
          (∃ z, ¬ Completable C z) →
          ∃ w, w.length ≤ 4 * k ^ 2 - 3 * k ∧ ¬ Completable C w := rfl

/-- Specializing `QuadraticBoundForGeneralCodes` to `Fin d` yields `QuadraticBoundForCodes`. -/
theorem quadraticBoundForCodes_of_general :
    QuadraticBoundForGeneralCodes.{0} → QuadraticBoundForCodes := by
  intro hgen d k hk C hne hwords hcode hincomplete
  exact hgen (Fin d) k hk C hne hwords hcode hincomplete

end Target

end Papers.arxiv_2609_30817
