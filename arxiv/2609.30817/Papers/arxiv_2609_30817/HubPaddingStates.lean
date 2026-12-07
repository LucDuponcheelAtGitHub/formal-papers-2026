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

public import Papers.arxiv_2609_30817.HubGraph
public import Mathlib.Data.Matrix.Block

/-!
# Zero-Padding States for Matrix Mortality Lower Bounds (`arXiv:2609.30817v2`)

Pads a nonnegative matrix family `B : α → Matrix Q Q ℕ` with isolated zero states `P` via
`Matrix.fromBlocks (B a) 0 0 0`, preserving word products on `Q` (`zeroPad_word`,
`zeroPad_zero_iff`), finiteness of the generated matrix monoid (`zeroPad_finite`), and the
cycle-hub property of the support graph (`zeroPad_graph`).

## Main declarations

* `Papers.arxiv_2609_30817.Hub.zeroPad`,
  `Papers.arxiv_2609_30817.Hub.zeroPad_def`,
  `Papers.arxiv_2609_30817.Hub.zeroPad_word`,
  `Papers.arxiv_2609_30817.Hub.zeroPad_left`,
  `Papers.arxiv_2609_30817.Hub.zeroPad_zero_iff`,
  `Papers.arxiv_2609_30817.Hub.zeroPad_finite`,
  `Papers.arxiv_2609_30817.Hub.zeroPad_reach_left`,
  `Papers.arxiv_2609_30817.Hub.zeroPad_reach_from_right`,
  `Papers.arxiv_2609_30817.Hub.zeroPad_graph`

## Source correspondence

* `code-bounds-proof.tex` (Section 5, padding isolated states
  for all dimensions `n ≥ 3`).
* `anc/proof/Proof/HubPaddingStates.lean`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30817.Hub

open scoped BigOperators
open PrefixExtraction

section ZeroPadding

/-- Add isolated states `P`, all of whose letter transitions are zero. -/
def zeroPad {α Q P : Type*} (B : α → Matrix Q Q ℕ) (a : α) : Matrix (Q ⊕ P) (Q ⊕ P) ℕ :=
  Matrix.fromBlocks (B a) 0 0 0

/-- Definitional unfolding of `zeroPad`. -/
theorem zeroPad_def {α Q P : Type*} (B : α → Matrix Q Q ℕ) (a : α) :
    zeroPad (P := P) B a = Matrix.fromBlocks (B a) 0 0 0 := rfl

variable {α Q P : Type*} [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P]

/-- Nonempty word products of `zeroPad B` remain block-diagonal with `wordMatrix B w` in the
top-left block. -/
theorem zeroPad_word (B : α → Matrix Q Q ℕ) (w : List α) (hw : w ≠ []) :
    wordMatrix (zeroPad (P := P) B) w = Matrix.fromBlocks (wordMatrix B w) 0 0 0 := by
  induction w with
  | nil => exact (hw rfl).elim
  | cons a w ih =>
    cases w with
    | nil => simp [wordMatrix_cons, wordMatrix_nil, zeroPad_def]
    | cons b w =>
      rw [wordMatrix_cons, ih (by simp)]
      simp [zeroPad_def, Matrix.fromBlocks_multiply, wordMatrix_cons]

/-- Restriction of `wordMatrix (zeroPad B) w` to the top-left `Q × Q` block recovers
`wordMatrix B w`. -/
theorem zeroPad_left (B : α → Matrix Q Q ℕ) (w : List α) (p q : Q) :
    wordMatrix (zeroPad (P := P) B) w (Sum.inl p) (Sum.inl q) = wordMatrix B w p q := by
  cases w with
  | nil => simp [wordMatrix_nil, Matrix.one_apply]
  | cons a w => rw [zeroPad_word B _ (by simp)]; rfl

/-- When `Q` is nonempty, `wordMatrix (zeroPad B) w = 0` iff `wordMatrix B w = 0`. -/
theorem zeroPad_zero_iff [Nonempty Q] (B : α → Matrix Q Q ℕ) (w : List α) :
    wordMatrix (zeroPad (P := P) B) w = 0 ↔ wordMatrix B w = 0 := by
  constructor
  · intro hz
    ext p q
    simpa [zeroPad_left] using congrFun (congrFun hz (Sum.inl p)) (Sum.inl q)
  · intro hz
    classical
    have hw : w ≠ [] := by
      intro he
      let p : Q := Classical.choice inferInstance
      have hh := congrFun (congrFun hz p) p
      simp [he, wordMatrix_nil] at hh
    rw [zeroPad_word B w hw, hz]
    ext p q
    cases p <;> cases q <;> rfl

/-- Padding with isolated states preserves finiteness of the generated matrix monoid. -/
theorem zeroPad_finite (B : α → Matrix Q Q ℕ)
    (hf : (Set.range (wordMatrix B)).Finite) :
    (Set.range (wordMatrix (zeroPad (P := P) B))).Finite := by
  let f : Matrix Q Q ℕ → Matrix (Q ⊕ P) (Q ⊕ P) ℕ := fun A ↦ Matrix.fromBlocks A 0 0 0
  apply Set.Finite.subset
    (Set.finite_singleton (1 : Matrix (Q ⊕ P) (Q ⊕ P) ℕ) |>.union (hf.image f))
  rintro A ⟨w, rfl⟩
  by_cases hw : w = []
  · left; simp [hw, wordMatrix_nil]
  · right
    exact ⟨wordMatrix B w, ⟨w, rfl⟩, (zeroPad_word B w hw).symm⟩

/-- Reachability between `Q` states in `zeroPad B` coincides with reachability in `B`. -/
theorem zeroPad_reach_left (B : α → Matrix Q Q ℕ) (p q : Q) :
    Reach (zeroPad (P := P) B) (Sum.inl p) (Sum.inl q) ↔ Reach B p q := by
  simp only [Reach_def, zeroPad_left]

/-- An isolated state `Sum.inr p` can only reach itself under `zeroPad B`. -/
theorem zeroPad_reach_from_right (B : α → Matrix Q Q ℕ) (p : P) (q : Q ⊕ P) :
    Reach (zeroPad B) (Sum.inr p) q ↔ q = Sum.inr p := by
  constructor
  · rintro ⟨w, hw⟩
    cases w with
    | nil =>
      by_contra hn
      simp [wordMatrix_nil, Ne.symm hn] at hw
    | cons a w =>
      rw [zeroPad_word B _ (by simp)] at hw
      cases q <;> simp at hw
  · rintro rfl
    exact reach_refl _ _

/-- Zero-padding preserves `CycleHubProperty` on the support graph. -/
theorem zeroPad_graph (B : α → Matrix Q Q ℕ) (hg : CycleHubProperty B) :
    CycleHubProperty (zeroPad (P := P) B) := by
  intro p
  cases p with
  | inl p =>
    obtain ⟨q, hq, ha⟩ := hg p
    refine ⟨Sum.inl q, ⟨(zeroPad_reach_left B p q).mpr hq.1,
      (zeroPad_reach_left B q p).mpr hq.2⟩, ?_⟩
    intro u hu
    let f : Q ⊕ P → Q := Sum.elim id (fun _ ↦ p)
    apply ha (f u)
    apply Relation.TransGen.lift f (fun x y he ↦ ?_) u u hu
    obtain ⟨hx, hy, hxq, hyq, a, hedge⟩ := he
    cases x with
    | inr x => cases y <;> simp [zeroPad_def] at hedge
    | inl x =>
      cases y with
      | inr y => simp [zeroPad_def] at hedge
      | inl y =>
        refine ⟨⟨(zeroPad_reach_left B p x).mp hx.1, (zeroPad_reach_left B x p).mp hx.2⟩,
          ⟨(zeroPad_reach_left B p y).mp hy.1, (zeroPad_reach_left B y p).mp hy.2⟩,
          ?_, ?_, a, hedge⟩
        · simpa [f] using hxq
        · simpa [f] using hyq
  | inr p =>
    refine ⟨Sum.inr p, ⟨reach_refl _ _, reach_refl _ _⟩, ?_⟩
    intro u hu
    have hnone : ∀ x y,
        ¬ ComponentAvoidEdge (zeroPad (P := P) B) (Sum.inr p) (Sum.inr p) x y := by
      intro x y he
      have hx : x = Sum.inr p := (zeroPad_reach_from_right B p x).mp he.1.1
      exact he.2.2.1 hx
    have hh : ∀ x y, Relation.TransGen
        (ComponentAvoidEdge (zeroPad (P := P) B) (Sum.inr p) (Sum.inr p)) x y → False := by
      intro x y h
      induction h with
      | single he => exact hnone _ _ he
      | tail _ he _ => exact hnone _ _ he
    exact hh u u hu

end ZeroPadding

end Papers.arxiv_2609_30817.Hub
