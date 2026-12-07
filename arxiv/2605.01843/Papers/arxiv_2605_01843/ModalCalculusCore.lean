module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Baptiste Joinet, Carlos Olarte,
   "Collusion Relations and their Applications to Balance Theory", arXiv:2605.01843 (v2),
   https://arxiv.org/abs/2605.01843, DOI: https://doi.org/10.4204/EPTCS.449.10. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01843.ModalLogic

import Mathlib.Tactic.FinCases

/-!
# Canonical Labeled Sequent Calculus `G3CP` and Cut Admissibility

Formalization of the canonical Negri-style labeled sequent calculus `G3CP_S` (repaired version of
Figures `\label{fig:K}` and `\label{fig:ext}` from Section 5 of Joinet and Olarte, *Collusion
Relations and their Applications to Balance Theory*, `arXiv:2605.01843`), including Kripke
soundness, height-preserving label substitution, weakening, invertibility, contraction, relational
cut admissibility, and formula cut admissibility under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2605_01843.RelAtom`, `LabForm`, `RuleKind`, `seqLabels`, `freshLabel`,
  `substRel`, `substForm`: labeled sequent components and label renaming.
- `Papers.arxiv_2605_01843.G3CP.Derives`, `G3CP.FrameSatisfiesRules`, `G3CP.sound`:
  height-indexed labeled sequent calculus and frame soundness.
- `G3CP.Derives.perm`, `G3CP.Derives.mono`, `G3CP.Derives.subst`, `G3CP.Derives.weaken`:
  height-preserving structural rules.
- `G3CP.Derives.cutRel`, `G3CP.Derives.cut`: relational and formula cut admissibility.

## Source correspondence

- `arxiv.tex`, Section 5: canonical cut-admissible labeled sequent calculus.

## Formalization Notes

See `Papers/arxiv_2605_01843/ModalLiteralErrata.lean` (`LiteralG3K`) for Lean counterexamples
to the literal `\LBOX_L`, non-fresh `\RDIAM_L`/`\LDIAM_L`, and non-retaining
`\RDIAM_R`/`\LDIAM_R` rules.
-/

@[expose] public section

namespace Papers.arxiv_2605_01843

open scoped SetRel

section G3CPCore

/-- Relational atom `x R_i y` in a labeled sequent. -/
abbrev RelAtom (ι : Type*) := ℕ × ι × ℕ

/-- Labeled modal formula `x : A` in a labeled sequent. -/
abbrev LabForm (ι K : Type*) := ℕ × BiModalFormula ι K

/-- Structural relational rule extensions for the labeled sequent calculus `G3CP_S`. -/
inductive RuleKind (ι : Type*)
  | total (i : ι)
  | surj (i : ι)
  | collusive (i : ι)
  | refl (i : ι)
  | symm (i : ι)
  | nover (i j : ι)
  | cc (i j : ι)
  deriving DecidableEq

/-- World labels appearing in a list of relational atoms. -/
def relLabels {ι : Type*} (Γr : List (RelAtom ι)) : List ℕ :=
  Γr.flatMap fun a ↦ [a.1, a.2.2]

/-- World labels appearing in a list of labeled formulas. -/
def formLabels {ι K : Type*} (Γf : List (LabForm ι K)) : List ℕ :=
  Γf.map Prod.fst

/-- All world labels occurring in a labeled sequent `(Γr, Γf ⊢ Δr, Δf)`. -/
def seqLabels {ι K : Type*} (Γr : List (RelAtom ι)) (Γf : List (LabForm ι K))
    (Δr : List (RelAtom ι)) (Δf : List (LabForm ι K)) : List ℕ :=
  relLabels Γr ++ formLabels Γf ++ relLabels Δr ++ formLabels Δf

/-- A fresh world label strictly larger than every element of `L`. -/
def freshLabel (L : List ℕ) : ℕ :=
  L.foldr max 0 + 1

private lemma lt_freshLabel_of_mem {L : List ℕ} {x : ℕ} (hx : x ∈ L) : x < freshLabel L := by
  induction L with
  | nil => cases hx
  | cons a tl ih =>
    simp only [freshLabel, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp hx with rfl | htl
    · omega
    · have := ih htl; omega

/-- `freshLabel L` is strictly fresh outside `L`. -/
lemma freshLabel_not_mem (L : List ℕ) : freshLabel L ∉ L :=
  fun h ↦ Nat.lt_irrefl _ (lt_freshLabel_of_mem h)

/-- Membership characterization for `relLabels`. -/
lemma mem_relLabels_iff {ι : Type*} {Γr : List (RelAtom ι)} {y : ℕ} :
    y ∈ relLabels Γr ↔ ∃ a ∈ Γr, y = a.1 ∨ y = a.2.2 := by
  simp [relLabels, List.mem_flatMap]

/-- Membership characterization for `formLabels`. -/
lemma mem_formLabels_iff {ι K : Type*} {Γf : List (LabForm ι K)} {y : ℕ} :
    y ∈ formLabels Γf ↔ ∃ p ∈ Γf, y = p.1 := by
  simp [formLabels, eq_comm]

/-- Membership characterization for `seqLabels`. -/
lemma mem_seqLabels_iff {ι K : Type*} {Γr Δr : List (RelAtom ι)}
    {Γf Δf : List (LabForm ι K)} {y : ℕ} :
    y ∈ seqLabels Γr Γf Δr Δf ↔
      y ∈ relLabels Γr ∨ y ∈ formLabels Γf ∨ y ∈ relLabels Δr ∨ y ∈ formLabels Δf := by
  simp [seqLabels]

/-- Invariance of `seqLabels` membership under component-wise permutations. -/
lemma seqLabels_perm_mem {ι K : Type*} {Γr Γr' Δr Δr' : List (RelAtom ι)}
    {Γf Γf' Δf Δf' : List (LabForm ι K)} (h1 : Γr.Perm Γr') (h2 : Γf.Perm Γf')
    (h3 : Δr.Perm Δr') (h4 : Δf.Perm Δf') {y : ℕ} :
    y ∈ seqLabels Γr Γf Δr Δf ↔ y ∈ seqLabels Γr' Γf' Δr' Δf' := by
  simp only [mem_seqLabels_iff, mem_relLabels_iff, mem_formLabels_iff,
    h1.mem_iff, h2.mem_iff, h3.mem_iff, h4.mem_iff]

/-- Any label occurring in `Γf` belongs to `seqLabels Γr Γf Δr Δf`. -/
lemma mem_seqLabels_of_mem_Γf {ι K : Type*} {Γr Δr : List (RelAtom ι)}
    {Γf Δf : List (LabForm ι K)} {x : ℕ} {A : BiModalFormula ι K} (h : (x, A) ∈ Γf) :
    x ∈ seqLabels Γr Γf Δr Δf :=
  mem_seqLabels_iff.mpr (Or.inr (Or.inl (mem_formLabels_iff.mpr ⟨(x, A), h, rfl⟩)))

/-- Any label occurring in `Δf` belongs to `seqLabels Γr Γf Δr Δf`. -/
lemma mem_seqLabels_of_mem_Δf {ι K : Type*} {Γr Δr : List (RelAtom ι)}
    {Γf Δf : List (LabForm ι K)} {x : ℕ} {A : BiModalFormula ι K} (h : (x, A) ∈ Δf) :
    x ∈ seqLabels Γr Γf Δr Δf :=
  mem_seqLabels_iff.mpr (Or.inr (Or.inr (Or.inr (mem_formLabels_iff.mpr ⟨(x, A), h, rfl⟩))))

/-- Apply a label renaming `σ : ℕ → ℕ` to a list of relational atoms. -/
def substRel {ι : Type*} (σ : ℕ → ℕ) (Γr : List (RelAtom ι)) : List (RelAtom ι) :=
  Γr.map fun a ↦ (σ a.1, a.2.1, σ a.2.2)

/-- Apply a label renaming `σ : ℕ → ℕ` to a list of labeled formulas. -/
def substForm {ι K : Type*} (σ : ℕ → ℕ) (Γf : List (LabForm ι K)) : List (LabForm ι K) :=
  Γf.map fun p ↦ (σ p.1, p.2)

/-- Updating `σ` at a label absent from `relLabels Γr` leaves `substRel σ Γr` unchanged. -/
lemma substRel_update_eq {ι : Type*} (σ : ℕ → ℕ) (y y' : ℕ) {Γr : List (RelAtom ι)}
    (hy : y ∉ relLabels Γr) :
    substRel (Function.update σ y y') Γr = substRel σ Γr := by
  apply List.map_congr_left
  intro a ha
  have h1 : a.1 ≠ y := fun h ↦ hy (mem_relLabels_iff.mpr ⟨a, ha, Or.inl h.symm⟩)
  have h2 : a.2.2 ≠ y := fun h ↦ hy (mem_relLabels_iff.mpr ⟨a, ha, Or.inr h.symm⟩)
  simp [Function.update_of_ne h1, Function.update_of_ne h2]

/-- Updating `σ` at a label absent from `formLabels Γf` leaves `substForm σ Γf` unchanged. -/
lemma substForm_update_eq {ι K : Type*} (σ : ℕ → ℕ) (y y' : ℕ) {Γf : List (LabForm ι K)}
    (hy : y ∉ formLabels Γf) :
    substForm (Function.update σ y y') Γf = substForm σ Γf := by
  apply List.map_congr_left
  intro p hp
  have h1 : p.1 ≠ y := fun h ↦ hy (mem_formLabels_iff.mpr ⟨p, hp, h.symm⟩)
  simp [Function.update_of_ne h1]

namespace G3CP

/-- Height-indexed canonical Negri-style labeled sequent calculus `G3CP_S` with retained principal
formulas in `\RBOX_L`, `\LBOX_L`, `\RDIAM_R`, `\LDIAM_R` and retained relational atoms in
`symm` and `collusive`. -/
inductive Derives {ι K : Type*} (S : Set (RuleKind ι)) :
    ℕ → List (RelAtom ι) → List (LabForm ι K) → List (RelAtom ι) → List (LabForm ι K) → Prop
  | idForm {h Γr Γf Δr Δf x k} :
      (x, .var k) ∈ Γf → (x, .var k) ∈ Δf → Derives S h Γr Γf Δr Δf
  | idRel {h Γr Γf Δr Δf x i y} :
      (x, i, y) ∈ Γr → (x, i, y) ∈ Δr → Derives S h Γr Γf Δr Δf
  | botL {h Γr Γf Δr Δf x} :
      (x, .bot) ∈ Γf → Derives S h Γr Γf Δr Δf
  | andL {h Γr Γf Γf' Δr Δf x A B} :
      Γf.Perm ((x, .and A B) :: Γf') →
      Derives S h Γr ((x, A) :: (x, B) :: Γf') Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | andR {h Γr Γf Δr Δf Δf' x A B} :
      Δf.Perm ((x, .and A B) :: Δf') →
      Derives S h Γr Γf Δr ((x, A) :: Δf') →
      Derives S h Γr Γf Δr ((x, B) :: Δf') →
      Derives S (h + 1) Γr Γf Δr Δf
  | orL {h Γr Γf Γf' Δr Δf x A B} :
      Γf.Perm ((x, .or A B) :: Γf') →
      Derives S h Γr ((x, A) :: Γf') Δr Δf →
      Derives S h Γr ((x, B) :: Γf') Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | orR {h Γr Γf Δr Δf Δf' x A B} :
      Δf.Perm ((x, .or A B) :: Δf') →
      Derives S h Γr Γf Δr ((x, A) :: (x, B) :: Δf') →
      Derives S (h + 1) Γr Γf Δr Δf
  | impL {h Γr Γf Γf' Δr Δf x A B} :
      Γf.Perm ((x, .imp A B) :: Γf') →
      Derives S h Γr Γf' Δr ((x, A) :: Δf) →
      Derives S h Γr ((x, B) :: Γf') Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | impR {h Γr Γf Δr Δf Δf' x A B} :
      Δf.Perm ((x, .imp A B) :: Δf') →
      Derives S h Γr ((x, A) :: Γf) Δr ((x, B) :: Δf') →
      Derives S (h + 1) Γr Γf Δr Δf
  | negL {h Γr Γf Γf' Δr Δf x A} :
      Γf.Perm ((x, .neg A) :: Γf') →
      Derives S h Γr Γf' Δr ((x, A) :: Δf) →
      Derives S (h + 1) Γr Γf Δr Δf
  | negR {h Γr Γf Δr Δf Δf' x A} :
      Δf.Perm ((x, .neg A) :: Δf') →
      Derives S h Γr ((x, A) :: Γf) Δr Δf' →
      Derives S (h + 1) Γr Γf Δr Δf
  | rboxL {h Γr Γf Δr Δf x i y A} :
      (x, i, y) ∈ Γr → (x, .rbox i A) ∈ Γf →
      Derives S h Γr ((y, A) :: Γf) Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | rboxR {h Γr Γf Δr Δf Δf' x i y A} :
      Δf.Perm ((x, .rbox i A) :: Δf') → y ∉ seqLabels Γr Γf Δr Δf →
      Derives S h ((x, i, y) :: Γr) Γf Δr ((y, A) :: Δf') →
      Derives S (h + 1) Γr Γf Δr Δf
  | rdiaL {h Γr Γf Γf' Δr Δf x i y A} :
      Γf.Perm ((x, .rdia i A) :: Γf') → y ∉ seqLabels Γr Γf Δr Δf →
      Derives S h ((x, i, y) :: Γr) ((y, A) :: Γf') Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | rdiaR {h Γr Γf Δr Δf x i y A} :
      (x, i, y) ∈ Γr → (x, .rdia i A) ∈ Δf →
      Derives S h Γr Γf Δr ((y, A) :: Δf) →
      Derives S (h + 1) Γr Γf Δr Δf
  | lboxL {h Γr Γf Δr Δf x i y A} :
      (y, i, x) ∈ Γr → (x, .lbox i A) ∈ Γf →
      Derives S h Γr ((y, A) :: Γf) Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | lboxR {h Γr Γf Δr Δf Δf' x i y A} :
      Δf.Perm ((x, .lbox i A) :: Δf') → y ∉ seqLabels Γr Γf Δr Δf →
      Derives S h ((y, i, x) :: Γr) Γf Δr ((y, A) :: Δf') →
      Derives S (h + 1) Γr Γf Δr Δf
  | ldiaL {h Γr Γf Γf' Δr Δf x i y A} :
      Γf.Perm ((x, .ldia i A) :: Γf') → y ∉ seqLabels Γr Γf Δr Δf →
      Derives S h ((y, i, x) :: Γr) ((y, A) :: Γf') Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | ldiaR {h Γr Γf Δr Δf x i y A} :
      (y, i, x) ∈ Γr → (x, .ldia i A) ∈ Δf →
      Derives S h Γr Γf Δr ((y, A) :: Δf) →
      Derives S (h + 1) Γr Γf Δr Δf
  | total {h Γr Γf Δr Δf x i y} :
      RuleKind.total i ∈ S → y ≠ x → y ∉ seqLabels Γr Γf Δr Δf →
      Derives S h ((x, i, y) :: Γr) Γf Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | surj {h Γr Γf Δr Δf x i y} :
      RuleKind.surj i ∈ S → y ≠ x → y ∉ seqLabels Γr Γf Δr Δf →
      Derives S h ((y, i, x) :: Γr) Γf Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | collusive {h Γr Γf Δr Δf x x' y z i} :
      RuleKind.collusive i ∈ S →
      (x, i, y) ∈ Γr → (x', i, y) ∈ Γr → (x, i, z) ∈ Γr →
      Derives S h ((x', i, z) :: Γr) Γf Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | refl {h Γr Γf Δr Δf x i} :
      RuleKind.refl i ∈ S →
      Derives S h ((x, i, x) :: Γr) Γf Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | symm {h Γr Γf Δr Δf x y i} :
      RuleKind.symm i ∈ S → (x, i, y) ∈ Γr →
      Derives S h ((y, i, x) :: Γr) Γf Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf
  | nover {h Γr Γf Δr Δf x y i j} :
      RuleKind.nover i j ∈ S → (x, i, y) ∈ Γr → (x, j, y) ∈ Γr →
      Derives S h Γr Γf Δr Δf
  | cc {h Γr Γf Δr Δf x y i j} :
      RuleKind.cc i j ∈ S →
      Derives S h ((x, i, y) :: Γr) Γf Δr Δf →
      Derives S h ((x, j, y) :: Γr) Γf Δr Δf →
      Derives S (h + 1) Γr Γf Δr Δf

/-- Semantic frame validity of every rule in `S` on `(X, R)`. -/
def FrameSatisfiesRules {ι X : Type*} (S : Set (RuleKind ι)) (R : ι → SetRel X X) : Prop :=
  (∀ i, RuleKind.total i ∈ S → IsTotalRel (R i)) ∧
  (∀ i, RuleKind.surj i ∈ S → IsSurjectiveRel (R i)) ∧
  (∀ i, RuleKind.collusive i ∈ S → IsCollusive (R i)) ∧
  (∀ i, RuleKind.refl i ∈ S → (R i).IsRefl) ∧
  (∀ i, RuleKind.symm i ∈ S → (R i).IsSymm) ∧
  (∀ i j, RuleKind.nover i j ∈ S → Disjoint (R i) (R j)) ∧
  (∀ i j, RuleKind.cc i j ∈ S → ∀ x y : X, (x, y) ∈ R i ∨ (x, y) ∈ R j)

/-- Unfolding equation for `FrameSatisfiesRules`. -/
lemma frameSatisfiesRules_def {ι X : Type*} (S : Set (RuleKind ι)) (R : ι → SetRel X X) :
    FrameSatisfiesRules S R =
      ((∀ i, RuleKind.total i ∈ S → IsTotalRel (R i)) ∧
      (∀ i, RuleKind.surj i ∈ S → IsSurjectiveRel (R i)) ∧
      (∀ i, RuleKind.collusive i ∈ S → IsCollusive (R i)) ∧
      (∀ i, RuleKind.refl i ∈ S → (R i).IsRefl) ∧
      (∀ i, RuleKind.symm i ∈ S → (R i).IsSymm) ∧
      (∀ i j, RuleKind.nover i j ∈ S → Disjoint (R i) (R j)) ∧
      (∀ i j, RuleKind.cc i j ∈ S → ∀ x y : X, (x, y) ∈ R i ∨ (x, y) ∈ R j)) := rfl

private lemma update_rel_mem {ι X : Type*} (R : ι → SetRel X X) (ρ : ℕ → X)
    {y : ℕ} (w : X) {Γr : List (RelAtom ι)} (hy : y ∉ relLabels Γr) {a : RelAtom ι}
    (ha : a ∈ Γr) :
    (Function.update ρ y w a.1, Function.update ρ y w a.2.2) ∈ R a.2.1 ↔
      (ρ a.1, ρ a.2.2) ∈ R a.2.1 := by
  have h1 : a.1 ≠ y := fun h ↦ hy (mem_relLabels_iff.mpr ⟨a, ha, Or.inl h.symm⟩)
  have h2 : a.2.2 ≠ y := fun h ↦ hy (mem_relLabels_iff.mpr ⟨a, ha, Or.inr h.symm⟩)
  simp [Function.update_of_ne h1, Function.update_of_ne h2]

private lemma update_form_mem {ι K X : Type*} (R : ι → SetRel X X) (V : K → Set X) (ρ : ℕ → X)
    {y : ℕ} (w : X) {Γf : List (LabForm ι K)} (hy : y ∉ formLabels Γf) {p : LabForm ι K}
    (hp : p ∈ Γf) :
    p.2.Satisfies R V (Function.update ρ y w p.1) ↔ p.2.Satisfies R V (ρ p.1) := by
  have h1 : p.1 ≠ y := fun h ↦ hy (mem_formLabels_iff.mpr ⟨p, hp, h.symm⟩)
  simp [Function.update_of_ne h1]

/-- Split freshness of `y` outside `seqLabels Γr Γf Δr Δf` into freshness in all four components. -/
lemma seq_not_mem_parts {ι K : Type*} {Γr Δr : List (RelAtom ι)}
    {Γf Δf : List (LabForm ι K)} {y : ℕ} (hy : y ∉ seqLabels Γr Γf Δr Δf) :
    y ∉ relLabels Γr ∧ y ∉ formLabels Γf ∧ y ∉ relLabels Δr ∧ y ∉ formLabels Δf := by
  simp only [mem_seqLabels_iff, not_or] at hy
  exact ⟨hy.1, hy.2.1, hy.2.2.1, hy.2.2.2⟩

private lemma sound_shift_out {ι K X : Type*} {R : ι → SetRel X X} {V : K → Set X}
    {ρ : ℕ → X} {y : ℕ} {w : X} {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hy : y ∉ seqLabels Γr Γf Δr Δf)
    (res : (∃ a ∈ Δr, (Function.update ρ y w a.1, Function.update ρ y w a.2.2) ∈ R a.2.1) ∨
      (∃ p ∈ Δf, p.2.Satisfies R V (Function.update ρ y w p.1))) :
    (∃ a ∈ Δr, (ρ a.1, ρ a.2.2) ∈ R a.2.1) ∨ (∃ p ∈ Δf, p.2.Satisfies R V (ρ p.1)) := by
  have ⟨_, _, h3, h4⟩ := seq_not_mem_parts hy
  rcases res with ⟨a, ma, ha⟩ | ⟨p, mp, hp⟩
  · exact Or.inl ⟨a, ma, (update_rel_mem R ρ w h3 ma).mp ha⟩
  · exact Or.inr ⟨p, mp, (update_form_mem R V ρ w h4 mp).mp hp⟩

private lemma sound_boxR_aux {ι K X : Type*} {R : ι → SetRel X X} {V : K → Set X}
    {ρ : ℕ → X} {y x : ℕ} {w : X} {Γr Δr : List (RelAtom ι)}
    {Γf Δf Δf' : List (LabForm ι K)} (a₀ : RelAtom ι) {B A : BiModalFormula ι K}
    (hp : Δf.Perm ((x, B) :: Δf')) (hy : y ∉ seqLabels Γr Γf Δr Δf)
    (ha₀sat : (Function.update ρ y w a₀.1, Function.update ρ y w a₀.2.2) ∈ R a₀.2.1)
    (ih : ∀ (ρ' : ℕ → X) (V : K → Set X),
      (∀ a ∈ a₀ :: Γr, (ρ' a.1, ρ' a.2.2) ∈ R a.2.1) →
      (∀ p ∈ Γf, p.2.Satisfies R V (ρ' p.1)) →
      (∃ a ∈ Δr, (ρ' a.1, ρ' a.2.2) ∈ R a.2.1) ∨
      (∃ p ∈ (y, A) :: Δf', p.2.Satisfies R V (ρ' p.1)))
    (hΓr : ∀ a ∈ Γr, (ρ a.1, ρ a.2.2) ∈ R a.2.1) (hΓf : ∀ p ∈ Γf, p.2.Satisfies R V (ρ p.1))
    (hA : ¬ A.Satisfies R V w) :
    (∃ a ∈ Δr, (ρ a.1, ρ a.2.2) ∈ R a.2.1) ∨ (∃ p ∈ Δf, p.2.Satisfies R V (ρ p.1)) := by
  have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts hy
  let ρ' := Function.update ρ y w
  rcases ih ρ' V
    (fun a ha ↦ (List.mem_cons.mp ha).elim (fun h ↦ h ▸ ha₀sat)
      (fun h ↦ (update_rel_mem R ρ w h1 h).mpr (hΓr a h)))
    (fun p mp ↦ (update_form_mem R V ρ w h2 mp).mpr (hΓf p mp)) with ⟨a, ma, ha⟩ | ⟨p, mp, hs⟩
  · exact Or.inl ⟨a, ma, (update_rel_mem R ρ w h3 ma).mp ha⟩
  · rcases List.mem_cons.mp mp with rfl | mp'
    · exact False.elim (hA (by simpa [ρ'] using hs))
    · have mpΔ := hp.mem_iff.mpr (.tail _ mp')
      exact Or.inr ⟨p, mpΔ, (update_form_mem R V ρ w h4 mpΔ).mp hs⟩

private lemma sound_fresh_rel_aux {ι K X : Type*} {R : ι → SetRel X X} {V : K → Set X}
    {ρ : ℕ → X} {y : ℕ} (w : X) {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (a₀ : RelAtom ι) (hy : y ∉ seqLabels Γr Γf Δr Δf)
    (ha₀sat : (Function.update ρ y w a₀.1, Function.update ρ y w a₀.2.2) ∈ R a₀.2.1)
    (ih : ∀ (ρ' : ℕ → X) (V : K → Set X),
      (∀ a ∈ a₀ :: Γr, (ρ' a.1, ρ' a.2.2) ∈ R a.2.1) →
      (∀ p ∈ Γf, p.2.Satisfies R V (ρ' p.1)) →
      (∃ a ∈ Δr, (ρ' a.1, ρ' a.2.2) ∈ R a.2.1) ∨
      (∃ p ∈ Δf, p.2.Satisfies R V (ρ' p.1)))
    (hΓr : ∀ a ∈ Γr, (ρ a.1, ρ a.2.2) ∈ R a.2.1) (hΓf : ∀ p ∈ Γf, p.2.Satisfies R V (ρ p.1)) :
    (∃ a ∈ Δr, (ρ a.1, ρ a.2.2) ∈ R a.2.1) ∨ (∃ p ∈ Δf, p.2.Satisfies R V (ρ p.1)) := by
  have ⟨h1, h2, _, _⟩ := seq_not_mem_parts hy
  let ρ' := Function.update ρ y w
  exact sound_shift_out hy (ih ρ' V
    (fun a ha ↦ (List.mem_cons.mp ha).elim (fun h ↦ h ▸ ha₀sat)
      (fun h ↦ (update_rel_mem R ρ w h1 h).mpr (hΓr a h)))
    (fun p mp ↦ (update_form_mem R V ρ w h2 mp).mpr (hΓf p mp)))

/-- Soundness of `G3CP.Derives S` with respect to any frame `(X, R)` satisfying all rules in `S`.
-/
theorem sound {ι K X : Type*} {S : Set (RuleKind ι)} {R : ι → SetRel X X}
    (hS : FrameSatisfiesRules S R) {h : ℕ} {Γr Δr : List (RelAtom ι)}
    {Γf Δf : List (LabForm ι K)} (hd : Derives S h Γr Γf Δr Δf) :
    ∀ (ρ : ℕ → X) (V : K → Set X),
      (∀ a ∈ Γr, (ρ a.1, ρ a.2.2) ∈ R a.2.1) →
      (∀ p ∈ Γf, p.2.Satisfies R V (ρ p.1)) →
      (∃ a ∈ Δr, (ρ a.1, ρ a.2.2) ∈ R a.2.1) ∨
      (∃ p ∈ Δf, p.2.Satisfies R V (ρ p.1)) := by
  classical
  match hd with
  | .idForm hL hR => intro ρ V _ hΓf; exact Or.inr ⟨_, hR, hΓf _ hL⟩
  | .idRel hL hR => intro ρ _ hΓr _; exact Or.inl ⟨_, hR, hΓr _ hL⟩
  | .botL hL => intro ρ V _ hΓf; exact False.elim (hΓf _ hL)
  | .andL hp d =>
    intro ρ V hΓr hΓf
    have hAB := hΓf _ (hp.mem_iff.mpr List.mem_cons_self)
    refine sound hS d ρ V hΓr fun p mp ↦ ?_
    rcases List.mem_cons.mp mp with rfl | mp'
    · exact hAB.1
    · rcases List.mem_cons.mp mp' with rfl | mp''
      · exact hAB.2
      · exact hΓf _ (hp.mem_iff.mpr (.tail _ mp''))
  | .andR hp d1 d2 =>
    intro ρ V hΓr hΓf
    rcases sound hS d1 ρ V hΓr hΓf with hΔr | ⟨p, mp, h1⟩
    · exact Or.inl hΔr
    · rcases List.mem_cons.mp mp with rfl | mp'
      · rcases sound hS d2 ρ V hΓr hΓf with hΔr | ⟨q, mq, h2⟩
        · exact Or.inl hΔr
        · exact (List.mem_cons.mp mq).elim
            (fun h ↦ by subst h; exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, ⟨h1, h2⟩⟩)
            (fun h ↦ Or.inr ⟨_, hp.mem_iff.mpr (.tail _ h), h2⟩)
      · exact Or.inr ⟨_, hp.mem_iff.mpr (.tail _ mp'), h1⟩
  | .orL hp d1 d2 =>
    intro ρ V hΓr hΓf
    rcases hΓf _ (hp.mem_iff.mpr List.mem_cons_self) with hA | hB
    · exact sound hS d1 ρ V hΓr fun p mp ↦
        (List.mem_cons.mp mp).elim (fun h ↦ h ▸ hA) (fun h ↦ hΓf _ (hp.mem_iff.mpr (.tail _ h)))
    · exact sound hS d2 ρ V hΓr fun p mp ↦
        (List.mem_cons.mp mp).elim (fun h ↦ h ▸ hB) (fun h ↦ hΓf _ (hp.mem_iff.mpr (.tail _ h)))
  | .orR hp d =>
    intro ρ V hΓr hΓf
    rcases sound hS d ρ V hΓr hΓf with hΔr | ⟨p, mp, hs⟩
    · exact Or.inl hΔr
    · rcases List.mem_cons.mp mp with rfl | mp'
      · exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, Or.inl hs⟩
      · rcases List.mem_cons.mp mp' with rfl | mp''
        · exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, Or.inr hs⟩
        · exact Or.inr ⟨_, hp.mem_iff.mpr (.tail _ mp''), hs⟩
  | .impL (x := x) (A := A) hp d1 d2 =>
    intro ρ V hΓr hΓf
    have hAB := hΓf _ (hp.mem_iff.mpr List.mem_cons_self)
    by_cases hA : A.Satisfies R V (ρ x)
    · exact sound hS d2 ρ V hΓr fun p mp ↦ (List.mem_cons.mp mp).elim
        (fun h ↦ h ▸ hAB hA) (fun h ↦ hΓf _ (hp.mem_iff.mpr (.tail _ h)))
    · rcases sound hS d1 ρ V hΓr (fun p mp ↦ hΓf _ (hp.mem_iff.mpr (.tail _ mp))) with
        hΔr | ⟨p, mp, hs⟩
      · exact Or.inl hΔr
      · exact (List.mem_cons.mp mp).elim (fun h ↦ by subst h; exact False.elim (hA hs))
          (fun h ↦ Or.inr ⟨_, h, hs⟩)
  | .impR (x := x) (A := A) hp d =>
    intro ρ V hΓr hΓf
    by_cases hA : A.Satisfies R V (ρ x)
    · rcases sound hS d ρ V hΓr (fun p mp ↦ (List.mem_cons.mp mp).elim (fun h ↦ h ▸ hA) (hΓf p))
        with hΔr | ⟨p, mp, hs⟩
      · exact Or.inl hΔr
      · exact (List.mem_cons.mp mp).elim
          (fun h ↦ by subst h; exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, fun _ ↦ hs⟩)
          (fun h ↦ Or.inr ⟨_, hp.mem_iff.mpr (.tail _ h), hs⟩)
    · exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, fun h ↦ False.elim (hA h)⟩
  | .negL hp d =>
    intro ρ V hΓr hΓf
    have hnA := hΓf _ (hp.mem_iff.mpr List.mem_cons_self)
    rcases sound hS d ρ V hΓr (fun p mp ↦ hΓf _ (hp.mem_iff.mpr (.tail _ mp))) with
      hΔr | ⟨p, mp, hs⟩
    · exact Or.inl hΔr
    · exact (List.mem_cons.mp mp).elim (fun h ↦ by subst h; exact False.elim (hnA hs))
        (fun h ↦ Or.inr ⟨_, h, hs⟩)
  | .negR (x := x) (A := A) hp d =>
    intro ρ V hΓr hΓf
    by_cases hA : A.Satisfies R V (ρ x)
    · rcases sound hS d ρ V hΓr (fun p mp ↦ (List.mem_cons.mp mp).elim (fun h ↦ h ▸ hA) (hΓf p))
        with hΔr | ⟨p, mp, hs⟩
      · exact Or.inl hΔr
      · exact Or.inr ⟨_, hp.mem_iff.mpr (.tail _ mp), hs⟩
    · exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, hA⟩
  | .rboxL hr hf d =>
    intro ρ V hΓr hΓf
    exact sound hS d ρ V hΓr fun p mp ↦
      (List.mem_cons.mp mp).elim (fun h ↦ h ▸ hΓf _ hf _ (hΓr _ hr)) (hΓf p)
  | .rboxR (x := x) (i := i) (y := y) (A := A) hp hy d =>
    intro ρ V hΓr hΓf
    by_cases hbox : ∀ w : X, (ρ x, w) ∈ R i → A.Satisfies R V w
    · exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, hbox⟩
    · push Not at hbox; obtain ⟨w, hxw, hnA⟩ := hbox
      have hne : y ≠ x :=
        fun h ↦ hy (h ▸ mem_seqLabels_of_mem_Δf (hp.mem_iff.mpr List.mem_cons_self))
      exact sound_boxR_aux (x, i, y) hp hy (by simp [Function.update_of_ne hne.symm, hxw])
        (fun ρ' V' ↦ sound hS d ρ' V') hΓr hΓf hnA
  | .rdiaL (x := x) (y := y) hp hy d =>
    intro ρ V hΓr hΓf
    obtain ⟨w, hxw, hA⟩ := hΓf _ (hp.mem_iff.mpr List.mem_cons_self)
    have hne : y ≠ x :=
      fun h ↦ hy (h ▸ mem_seqLabels_of_mem_Γf (hp.mem_iff.mpr List.mem_cons_self))
    have ⟨h1, h2, _, _⟩ := seq_not_mem_parts hy
    let ρ' := Function.update ρ y w
    refine sound_shift_out hy (sound hS d ρ' V
      (fun a ha ↦ (List.mem_cons.mp ha).elim
        (fun h ↦ by subst h; simp [ρ', Function.update_of_ne hne.symm, hxw])
        (fun h ↦ (update_rel_mem R ρ w h1 h).mpr (hΓr a h)))
      (fun p mp ↦ (List.mem_cons.mp mp).elim (fun h ↦ by subst h; simpa [ρ'] using hA)
        (fun h ↦ (update_form_mem R V ρ w h2 (hp.mem_iff.mpr (.tail _ h))).mpr
          (hΓf p (hp.mem_iff.mpr (.tail _ h))))))
  | .rdiaR hr hf d =>
    intro ρ V hΓr hΓf
    rcases sound hS d ρ V hΓr hΓf with hΔr | ⟨p, mp, hs⟩
    · exact Or.inl hΔr
    · exact (List.mem_cons.mp mp).elim
        (fun h ↦ by subst h; exact Or.inr ⟨_, hf, ⟨_, hΓr _ hr, hs⟩⟩) (fun h ↦ Or.inr ⟨_, h, hs⟩)
  | .lboxL hr hf d =>
    intro ρ V hΓr hΓf
    exact sound hS d ρ V hΓr fun p mp ↦
      (List.mem_cons.mp mp).elim (fun h ↦ h ▸ hΓf _ hf _ (hΓr _ hr)) (hΓf p)
  | .lboxR (x := x) (i := i) (y := y) (A := A) hp hy d =>
    intro ρ V hΓr hΓf
    by_cases hbox : ∀ w : X, (w, ρ x) ∈ R i → A.Satisfies R V w
    · exact Or.inr ⟨_, hp.mem_iff.mpr List.mem_cons_self, hbox⟩
    · push Not at hbox; obtain ⟨w, hwx, hnA⟩ := hbox
      have hne : y ≠ x :=
        fun h ↦ hy (h ▸ mem_seqLabels_of_mem_Δf (hp.mem_iff.mpr List.mem_cons_self))
      exact sound_boxR_aux (y, i, x) hp hy (by simp [Function.update_of_ne hne.symm, hwx])
        (fun ρ' V' ↦ sound hS d ρ' V') hΓr hΓf hnA
  | .ldiaL (x := x) (y := y) hp hy d =>
    intro ρ V hΓr hΓf
    obtain ⟨w, hwx, hA⟩ := hΓf _ (hp.mem_iff.mpr List.mem_cons_self)
    have hne : y ≠ x :=
      fun h ↦ hy (h ▸ mem_seqLabels_of_mem_Γf (hp.mem_iff.mpr List.mem_cons_self))
    have ⟨h1, h2, _, _⟩ := seq_not_mem_parts hy
    let ρ' := Function.update ρ y w
    refine sound_shift_out hy (sound hS d ρ' V
      (fun a ha ↦ (List.mem_cons.mp ha).elim
        (fun h ↦ by subst h; simp [ρ', Function.update_of_ne hne.symm, hwx])
        (fun h ↦ (update_rel_mem R ρ w h1 h).mpr (hΓr a h)))
      (fun p mp ↦ (List.mem_cons.mp mp).elim (fun h ↦ by subst h; simpa [ρ'] using hA)
        (fun h ↦ (update_form_mem R V ρ w h2 (hp.mem_iff.mpr (.tail _ h))).mpr
          (hΓf p (hp.mem_iff.mpr (.tail _ h))))))
  | .ldiaR hr hf d =>
    intro ρ V hΓr hΓf
    rcases sound hS d ρ V hΓr hΓf with hΔr | ⟨p, mp, hs⟩
    · exact Or.inl hΔr
    · exact (List.mem_cons.mp mp).elim
        (fun h ↦ by subst h; exact Or.inr ⟨_, hf, ⟨_, hΓr _ hr, hs⟩⟩) (fun h ↦ Or.inr ⟨_, h, hs⟩)
  | .total (x := x) (i := i) (y := y) hmem hne hy d =>
    intro ρ V hΓr hΓf
    obtain ⟨w, hxw⟩ := hS.1 _ hmem (ρ x)
    exact sound_fresh_rel_aux w (x, i, y) hy (by simp [Function.update_of_ne hne.symm, hxw])
      (fun ρ' V' ↦ sound hS d ρ' V') hΓr hΓf
  | .surj (x := x) (i := i) (y := y) hmem hne hy d =>
    intro ρ V hΓr hΓf
    obtain ⟨w, hwx⟩ := hS.2.1 _ hmem (ρ x)
    exact sound_fresh_rel_aux w (y, i, x) hy (by simp [Function.update_of_ne hne.symm, hwx])
      (fun ρ' V' ↦ sound hS d ρ' V') hΓr hΓf
  | .collusive hmem h1 h2 h3 d =>
    intro ρ V hΓr hΓf
    exact sound hS d ρ V (fun a ha ↦ (List.mem_cons.mp ha).elim
      (fun h ↦ h ▸ hS.2.2.1 _ hmem (hΓr _ h1) (hΓr _ h3) (hΓr _ h2)) (hΓr a)) hΓf
  | .refl hmem d =>
    intro ρ V hΓr hΓf
    exact sound hS d ρ V (fun a ha ↦ (List.mem_cons.mp ha).elim
      (fun h ↦ h ▸ (hS.2.2.2.1 _ hmem).refl (ρ _)) (hΓr a)) hΓf
  | .symm hmem hr d =>
    intro ρ V hΓr hΓf
    exact sound hS d ρ V (fun a ha ↦ (List.mem_cons.mp ha).elim
      (fun h ↦ h ▸ (hS.2.2.2.2.1 _ hmem).symm _ _ (hΓr _ hr)) (hΓr a)) hΓf
  | .nover hmem h1 h2 =>
    intro ρ _ hΓr _
    exact False.elim (Set.disjoint_left.mp (hS.2.2.2.2.2.1 _ _ hmem) (hΓr _ h1) (hΓr _ h2))
  | .cc hmem d1 d2 =>
    intro ρ V hΓr hΓf
    rcases hS.2.2.2.2.2.2 _ _ hmem (ρ _) (ρ _) with hi | hj
    · exact sound hS d1 ρ V (fun a ha ↦ (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hi) (hΓr a)) hΓf
    · exact sound hS d2 ρ V (fun a ha ↦ (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hj) (hΓr a)) hΓf

/-- Height-preserving permutation (exchange) admissibility for all four sequent components. -/
theorem Derives.perm {ι K : Type*} {S : Set (RuleKind ι)} {h : ℕ}
    {Γr Γr' Δr Δr' : List (RelAtom ι)} {Γf Γf' Δf Δf' : List (LabForm ι K)}
    (hd : Derives S h Γr Γf Δr Δf)
    (h1 : Γr.Perm Γr') (h2 : Γf.Perm Γf') (h3 : Δr.Perm Δr') (h4 : Δf.Perm Δf') :
    Derives S h Γr' Γf' Δr' Δf' := by
  match hd with
  | .idForm hl hr => exact .idForm (h2.mem_iff.mp hl) (h4.mem_iff.mp hr)
  | .idRel hl hr => exact .idRel (h1.mem_iff.mp hl) (h3.mem_iff.mp hr)
  | .botL hl => exact .botL (h2.mem_iff.mp hl)
  | .andL hp d => exact .andL (h2.symm.trans hp) (d.perm h1 .rfl h3 h4)
  | .andR hp d1 d2 => exact .andR (h4.symm.trans hp) (d1.perm h1 h2 h3 .rfl) (d2.perm h1 h2 h3 .rfl)
  | .orL hp d1 d2 => exact .orL (h2.symm.trans hp) (d1.perm h1 .rfl h3 h4) (d2.perm h1 .rfl h3 h4)
  | .orR hp d => exact .orR (h4.symm.trans hp) (d.perm h1 h2 h3 .rfl)
  | .impL hp d1 d2 =>
    exact .impL (h2.symm.trans hp) (d1.perm h1 .rfl h3 (h4.cons _)) (d2.perm h1 .rfl h3 h4)
  | .impR hp d => exact .impR (h4.symm.trans hp) (d.perm h1 (h2.cons _) h3 .rfl)
  | .negL hp d => exact .negL (h2.symm.trans hp) (d.perm h1 .rfl h3 (h4.cons _))
  | .negR hp d => exact .negR (h4.symm.trans hp) (d.perm h1 (h2.cons _) h3 .rfl)
  | .rboxL hr hf d =>
    exact .rboxL (h1.mem_iff.mp hr) (h2.mem_iff.mp hf) (d.perm h1 (h2.cons _) h3 h4)
  | .rboxR hp hy d =>
    exact .rboxR (h4.symm.trans hp) (fun hm ↦ hy ((seqLabels_perm_mem h1 h2 h3 h4).mpr hm))
      (d.perm (h1.cons _) h2 h3 .rfl)
  | .rdiaL hp hy d =>
    exact .rdiaL (h2.symm.trans hp) (fun hm ↦ hy ((seqLabels_perm_mem h1 h2 h3 h4).mpr hm))
      (d.perm (h1.cons _) .rfl h3 h4)
  | .rdiaR hr hf d =>
    exact .rdiaR (h1.mem_iff.mp hr) (h4.mem_iff.mp hf) (d.perm h1 h2 h3 (h4.cons _))
  | .lboxL hr hf d =>
    exact .lboxL (h1.mem_iff.mp hr) (h2.mem_iff.mp hf) (d.perm h1 (h2.cons _) h3 h4)
  | .lboxR hp hy d =>
    exact .lboxR (h4.symm.trans hp) (fun hm ↦ hy ((seqLabels_perm_mem h1 h2 h3 h4).mpr hm))
      (d.perm (h1.cons _) h2 h3 .rfl)
  | .ldiaL hp hy d =>
    exact .ldiaL (h2.symm.trans hp) (fun hm ↦ hy ((seqLabels_perm_mem h1 h2 h3 h4).mpr hm))
      (d.perm (h1.cons _) .rfl h3 h4)
  | .ldiaR hr hf d =>
    exact .ldiaR (h1.mem_iff.mp hr) (h4.mem_iff.mp hf) (d.perm h1 h2 h3 (h4.cons _))
  | .total hs hne hy d =>
    exact .total hs hne (fun hm ↦ hy ((seqLabels_perm_mem h1 h2 h3 h4).mpr hm))
      (d.perm (h1.cons _) h2 h3 h4)
  | .surj hs hne hy d =>
    exact .surj hs hne (fun hm ↦ hy ((seqLabels_perm_mem h1 h2 h3 h4).mpr hm))
      (d.perm (h1.cons _) h2 h3 h4)
  | .collusive hs ha hb hc d =>
    exact .collusive hs (h1.mem_iff.mp ha) (h1.mem_iff.mp hb) (h1.mem_iff.mp hc)
      (d.perm (h1.cons _) h2 h3 h4)
  | .refl hs d => exact .refl hs (d.perm (h1.cons _) h2 h3 h4)
  | .symm hs hr d => exact .symm hs (h1.mem_iff.mp hr) (d.perm (h1.cons _) h2 h3 h4)
  | .nover hs ha hb => exact .nover hs (h1.mem_iff.mp ha) (h1.mem_iff.mp hb)
  | .cc hs d1 d2 => exact .cc hs (d1.perm (h1.cons _) h2 h3 h4) (d2.perm (h1.cons _) h2 h3 h4)

/-- Height monotonicity: any derivation of height `h` yields a derivation of any height `h' ≥ h`.
-/
theorem Derives.mono {ι K : Type*} {S : Set (RuleKind ι)} {h h' : ℕ}
    {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hle : h ≤ h') (hd : Derives S h Γr Γf Δr Δf) : Derives S h' Γr Γf Δr Δf := by
  match hd with
  | .idForm hl hr => exact .idForm hl hr
  | .idRel hl hr => exact .idRel hl hr
  | .botL hl => exact .botL hl
  | .nover hs ha hb => exact .nover hs ha hb
  | .andL hp d => cases h' with | zero => cases hle | succ m => exact .andL hp (d.mono (by omega))
  | .andR hp d1 d2 =>
    cases h' with | zero => cases hle | succ m =>
      exact .andR hp (d1.mono (by omega)) (d2.mono (by omega))
  | .orL hp d1 d2 =>
    cases h' with | zero => cases hle | succ m =>
      exact .orL hp (d1.mono (by omega)) (d2.mono (by omega))
  | .orR hp d => cases h' with | zero => cases hle | succ m => exact .orR hp (d.mono (by omega))
  | .impL hp d1 d2 =>
    cases h' with | zero => cases hle | succ m =>
      exact .impL hp (d1.mono (by omega)) (d2.mono (by omega))
  | .impR hp d => cases h' with | zero => cases hle | succ m => exact .impR hp (d.mono (by omega))
  | .negL hp d => cases h' with | zero => cases hle | succ m => exact .negL hp (d.mono (by omega))
  | .negR hp d => cases h' with | zero => cases hle | succ m => exact .negR hp (d.mono (by omega))
  | .rboxL hr hf d =>
    cases h' with | zero => cases hle | succ m => exact .rboxL hr hf (d.mono (by omega))
  | .rboxR hp hy d =>
    cases h' with | zero => cases hle | succ m => exact .rboxR hp hy (d.mono (by omega))
  | .rdiaL hp hy d =>
    cases h' with | zero => cases hle | succ m => exact .rdiaL hp hy (d.mono (by omega))
  | .rdiaR hr hf d =>
    cases h' with | zero => cases hle | succ m => exact .rdiaR hr hf (d.mono (by omega))
  | .lboxL hr hf d =>
    cases h' with | zero => cases hle | succ m => exact .lboxL hr hf (d.mono (by omega))
  | .lboxR hp hy d =>
    cases h' with | zero => cases hle | succ m => exact .lboxR hp hy (d.mono (by omega))
  | .ldiaL hp hy d =>
    cases h' with | zero => cases hle | succ m => exact .ldiaL hp hy (d.mono (by omega))
  | .ldiaR hr hf d =>
    cases h' with | zero => cases hle | succ m => exact .ldiaR hr hf (d.mono (by omega))
  | .total hs hn hy d =>
    cases h' with | zero => cases hle | succ m => exact .total hs hn hy (d.mono (by omega))
  | .surj hs hn hy d =>
    cases h' with | zero => cases hle | succ m => exact .surj hs hn hy (d.mono (by omega))
  | .collusive hs ha hb hc d =>
    cases h' with | zero => cases hle | succ m => exact .collusive hs ha hb hc (d.mono (by omega))
  | .refl hs d => cases h' with | zero => cases hle | succ m => exact .refl hs (d.mono (by omega))
  | .symm hs hr d =>
    cases h' with | zero => cases hle | succ m => exact .symm hs hr (d.mono (by omega))
  | .cc hs d1 d2 =>
    cases h' with | zero => cases hle | succ m =>
      exact .cc hs (d1.mono (by omega)) (d2.mono (by omega))

/-- Action of `substRel` on a cons relational context. -/
lemma substRel_cons {ι : Type*} (σ : ℕ → ℕ) (x : ℕ) (i : ι) (y : ℕ)
    (l : List (RelAtom ι)) :
    substRel σ ((x, i, y) :: l) = (σ x, i, σ y) :: substRel σ l := rfl

/-- Action of `substForm` on a cons formula context. -/
lemma substForm_cons {ι K : Type*} (σ : ℕ → ℕ) (x : ℕ) (A : BiModalFormula ι K)
    (l : List (LabForm ι K)) :
    substForm σ ((x, A) :: l) = (σ x, A) :: substForm σ l := rfl

private lemma substRel_perm {ι : Type*} {σ : ℕ → ℕ} {l₁ l₂ : List (RelAtom ι)}
    (h : l₁.Perm l₂) : (substRel σ l₁).Perm (substRel σ l₂) := h.map _

private lemma substForm_perm {ι K : Type*} {σ : ℕ → ℕ} {l₁ l₂ : List (LabForm ι K)}
    (h : l₁.Perm l₂) : (substForm σ l₁).Perm (substForm σ l₂) := h.map _

private lemma mem_substRel {ι : Type*} {σ : ℕ → ℕ} {x y : ℕ} {i : ι} {l : List (RelAtom ι)}
    (h : (x, i, y) ∈ l) : (σ x, i, σ y) ∈ substRel σ l :=
  List.mem_map.mpr ⟨(x, i, y), h, rfl⟩

private lemma mem_substForm {ι K : Type*} {σ : ℕ → ℕ} {x : ℕ} {A : BiModalFormula ι K}
    {l : List (LabForm ι K)} (h : (x, A) ∈ l) : (σ x, A) ∈ substForm σ l :=
  List.mem_map.mpr ⟨(x, A), h, rfl⟩

/-- Freshness outside a permuted formula list `l.Perm (p :: l')` implies freshness outside `l'`.
-/
lemma not_mem_formLabels_tail {ι K : Type*} {l l' : List (LabForm ι K)}
    {p : LabForm ι K} {y : ℕ} (hp : l.Perm (p :: l')) (hy : y ∉ formLabels l) :
    y ∉ formLabels l' := fun hm ↦ by
  obtain ⟨q, mq, rfl⟩ := mem_formLabels_iff.mp hm
  exact hy (mem_formLabels_iff.mpr ⟨q, hp.mem_iff.mpr (.tail _ mq), rfl⟩)

/-- Height-preserving label substitution (renaming) admissibility for `G3CP.Derives`. -/
theorem Derives.subst {ι K : Type*} {S : Set (RuleKind ι)} {h : ℕ}
    {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives S h Γr Γf Δr Δf) (σ : ℕ → ℕ) :
    Derives S h (substRel σ Γr) (substForm σ Γf) (substRel σ Δr) (substForm σ Δf) := by
  match hd with
  | .idForm hl hr => exact .idForm (mem_substForm hl) (mem_substForm hr)
  | .idRel hl hr => exact .idRel (mem_substRel hl) (mem_substRel hr)
  | .botL hl => exact .botL (mem_substForm hl)
  | .andL hp d => exact .andL (substForm_perm hp) (d.subst σ)
  | .andR hp d1 d2 => exact .andR (substForm_perm hp) (d1.subst σ) (d2.subst σ)
  | .orL hp d1 d2 => exact .orL (substForm_perm hp) (d1.subst σ) (d2.subst σ)
  | .orR hp d => exact .orR (substForm_perm hp) (d.subst σ)
  | .impL hp d1 d2 => exact .impL (substForm_perm hp) (d1.subst σ) (d2.subst σ)
  | .impR hp d => exact .impR (substForm_perm hp) (d.subst σ)
  | .negL hp d => exact .negL (substForm_perm hp) (d.subst σ)
  | .negR hp d => exact .negR (substForm_perm hp) (d.subst σ)
  | .rboxL hr hf d => exact .rboxL (mem_substRel hr) (mem_substForm hf) (d.subst σ)
  | .rboxR (x := x) (i := i) (y := y) (A := A) (Δf' := Δf') hp hy d =>
    have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts hy
    have h4' := not_mem_formLabels_tail hp h4
    have hne : y ≠ x := fun e ↦ hy (e ▸ mem_seqLabels_of_mem_Δf (hp.mem_iff.mpr List.mem_cons_self))
    let y' := freshLabel (seqLabels (substRel σ Γr) (substForm σ Γf) (substRel σ Δr)
      (substForm σ Δf))
    have ih := d.subst (Function.update σ y y')
    rw [substRel_cons, substForm_cons, Function.update_self, Function.update_of_ne hne.symm,
      substRel_update_eq σ y y' h1, substForm_update_eq σ y y' h2,
      substRel_update_eq σ y y' h3, substForm_update_eq σ y y' h4'] at ih
    exact .rboxR (substForm_perm hp) (freshLabel_not_mem _) ih
  | .rdiaL (x := x) (i := i) (y := y) (A := A) (Γf' := Γf') hp hy d =>
    have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts hy
    have h2' := not_mem_formLabels_tail hp h2
    have hne : y ≠ x := fun e ↦ hy (e ▸ mem_seqLabels_of_mem_Γf (hp.mem_iff.mpr List.mem_cons_self))
    let y' := freshLabel (seqLabels (substRel σ Γr) (substForm σ Γf) (substRel σ Δr)
      (substForm σ Δf))
    have ih := d.subst (Function.update σ y y')
    rw [substRel_cons, substForm_cons, Function.update_self, Function.update_of_ne hne.symm,
      substRel_update_eq σ y y' h1, substForm_update_eq σ y y' h2',
      substRel_update_eq σ y y' h3, substForm_update_eq σ y y' h4] at ih
    exact .rdiaL (substForm_perm hp) (freshLabel_not_mem _) ih
  | .rdiaR hr hf d => exact .rdiaR (mem_substRel hr) (mem_substForm hf) (d.subst σ)
  | .lboxL hr hf d => exact .lboxL (mem_substRel hr) (mem_substForm hf) (d.subst σ)
  | .lboxR (x := x) (i := i) (y := y) (A := A) (Δf' := Δf') hp hy d =>
    have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts hy
    have h4' := not_mem_formLabels_tail hp h4
    have hne : y ≠ x := fun e ↦ hy (e ▸ mem_seqLabels_of_mem_Δf (hp.mem_iff.mpr List.mem_cons_self))
    let y' := freshLabel (seqLabels (substRel σ Γr) (substForm σ Γf) (substRel σ Δr)
      (substForm σ Δf))
    have ih := d.subst (Function.update σ y y')
    rw [substRel_cons, substForm_cons, Function.update_self, Function.update_of_ne hne.symm,
      substRel_update_eq σ y y' h1, substForm_update_eq σ y y' h2,
      substRel_update_eq σ y y' h3, substForm_update_eq σ y y' h4'] at ih
    exact .lboxR (substForm_perm hp) (freshLabel_not_mem _) ih
  | .ldiaL (x := x) (i := i) (y := y) (A := A) (Γf' := Γf') hp hy d =>
    have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts hy
    have h2' := not_mem_formLabels_tail hp h2
    have hne : y ≠ x := fun e ↦ hy (e ▸ mem_seqLabels_of_mem_Γf (hp.mem_iff.mpr List.mem_cons_self))
    let y' := freshLabel (seqLabels (substRel σ Γr) (substForm σ Γf) (substRel σ Δr)
      (substForm σ Δf))
    have ih := d.subst (Function.update σ y y')
    rw [substRel_cons, substForm_cons, Function.update_self, Function.update_of_ne hne.symm,
      substRel_update_eq σ y y' h1, substForm_update_eq σ y y' h2',
      substRel_update_eq σ y y' h3, substForm_update_eq σ y y' h4] at ih
    exact .ldiaL (substForm_perm hp) (freshLabel_not_mem _) ih
  | .ldiaR hr hf d => exact .ldiaR (mem_substRel hr) (mem_substForm hf) (d.subst σ)
  | .total (x := x) (i := i) (y := y) hs hne hy d =>
    have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts hy
    let L := σ x :: seqLabels (substRel σ Γr) (substForm σ Γf) (substRel σ Δr) (substForm σ Δf)
    let y' := freshLabel L
    have hy' := freshLabel_not_mem L
    have ih := d.subst (Function.update σ y y')
    rw [substRel_cons, Function.update_self, Function.update_of_ne hne.symm,
      substRel_update_eq σ y y' h1, substForm_update_eq σ y y' h2,
      substRel_update_eq σ y y' h3, substForm_update_eq σ y y' h4] at ih
    exact .total hs (fun e ↦ hy' (List.mem_cons.mpr (Or.inl e)))
      (fun m ↦ hy' (List.mem_cons.mpr (Or.inr m))) ih
  | .surj (x := x) (i := i) (y := y) hs hne hy d =>
    have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts hy
    let L := σ x :: seqLabels (substRel σ Γr) (substForm σ Γf) (substRel σ Δr) (substForm σ Δf)
    let y' := freshLabel L
    have hy' := freshLabel_not_mem L
    have ih := d.subst (Function.update σ y y')
    rw [substRel_cons, Function.update_self, Function.update_of_ne hne.symm,
      substRel_update_eq σ y y' h1, substForm_update_eq σ y y' h2,
      substRel_update_eq σ y y' h3, substForm_update_eq σ y y' h4] at ih
    exact .surj hs (fun e ↦ hy' (List.mem_cons.mpr (Or.inl e)))
      (fun m ↦ hy' (List.mem_cons.mpr (Or.inr m))) ih
  | .collusive hs ha hb hc d =>
    exact .collusive hs (mem_substRel ha) (mem_substRel hb) (mem_substRel hc) (d.subst σ)
  | .refl hs d => exact .refl hs (d.subst σ)
  | .symm hs hr d => exact .symm hs (mem_substRel hr) (d.subst σ)
  | .nover hs ha hb => exact .nover hs (mem_substRel ha) (mem_substRel hb)
  | .cc hs d1 d2 => exact .cc hs (d1.subst σ) (d2.subst σ)

/-- Identity label renaming acts trivially on relational contexts. -/
lemma substRel_id {ι : Type*} (Γr : List (RelAtom ι)) : substRel id Γr = Γr := by
  simp [substRel]

/-- Identity label renaming acts trivially on formula contexts. -/
lemma substForm_id {ι K : Type*} (Γf : List (LabForm ι K)) : substForm id Γf = Γf := by
  simp [substForm]

private lemma perm_middle_two {α : Type*} {l₁ l₂ : List α} {a b : α} :
    (l₁ ++ a :: b :: l₂).Perm (a :: b :: (l₁ ++ l₂)) :=
  List.perm_middle.trans (List.perm_middle.cons a)

/-- Height-preserving weakening admissibility for prepending arbitrary relational and formula
contexts on both sides. -/
theorem Derives.weaken {ι K : Type*} {S : Set (RuleKind ι)} {h : ℕ}
    {Γr Γr₀ Δr Δr₀ : List (RelAtom ι)} {Γf Γf₀ Δf Δf₀ : List (LabForm ι K)}
    (hd : Derives S h Γr Γf Δr Δf) :
    Derives S h (Γr₀ ++ Γr) (Γf₀ ++ Γf) (Δr₀ ++ Δr) (Δf₀ ++ Δf) := by
  induction h generalizing Γr Γr₀ Γf Γf₀ Δr Δr₀ Δf Δf₀ with
  | zero =>
    match hd with
    | .idForm hl hr =>
      exact .idForm (List.mem_append_right _ hl) (List.mem_append_right _ hr)
    | .idRel hl hr =>
      exact .idRel (List.mem_append_right _ hl) (List.mem_append_right _ hr)
    | .botL hl => exact .botL (List.mem_append_right _ hl)
    | .nover hs ha hb =>
      exact .nover hs (List.mem_append_right _ ha) (List.mem_append_right _ hb)
  | succ m ih =>
    match hd with
    | .idForm hl hr =>
      exact .idForm (List.mem_append_right _ hl) (List.mem_append_right _ hr)
    | .idRel hl hr =>
      exact .idRel (List.mem_append_right _ hl) (List.mem_append_right _ hr)
    | .botL hl => exact .botL (List.mem_append_right _ hl)
    | .nover hs ha hb =>
      exact .nover hs (List.mem_append_right _ ha) (List.mem_append_right _ hb)
    | .andL hp d =>
      exact .andL ((hp.append_left Γf₀).trans List.perm_middle)
        ((ih d).perm .rfl perm_middle_two .rfl .rfl)
    | .andR hp d1 d2 =>
      exact .andR ((hp.append_left Δf₀).trans List.perm_middle)
        ((ih d1).perm .rfl .rfl .rfl List.perm_middle)
        ((ih d2).perm .rfl .rfl .rfl List.perm_middle)
    | .orL hp d1 d2 =>
      exact .orL ((hp.append_left Γf₀).trans List.perm_middle)
        ((ih d1).perm .rfl List.perm_middle .rfl .rfl)
        ((ih d2).perm .rfl List.perm_middle .rfl .rfl)
    | .orR hp d =>
      exact .orR ((hp.append_left Δf₀).trans List.perm_middle)
        ((ih d).perm .rfl .rfl .rfl perm_middle_two)
    | .impL hp d1 d2 =>
      exact .impL ((hp.append_left Γf₀).trans List.perm_middle)
        ((ih d1).perm .rfl .rfl .rfl List.perm_middle)
        ((ih d2).perm .rfl List.perm_middle .rfl .rfl)
    | .impR hp d =>
      exact .impR ((hp.append_left Δf₀).trans List.perm_middle)
        ((ih d).perm .rfl List.perm_middle .rfl List.perm_middle)
    | .negL hp d =>
      exact .negL ((hp.append_left Γf₀).trans List.perm_middle)
        ((ih d).perm .rfl .rfl .rfl List.perm_middle)
    | .negR hp d =>
      exact .negR ((hp.append_left Δf₀).trans List.perm_middle)
        ((ih d).perm .rfl List.perm_middle .rfl .rfl)
    | .rboxL hr hf d =>
      exact .rboxL (List.mem_append_right _ hr) (List.mem_append_right _ hf)
        ((ih d).perm .rfl List.perm_middle .rfl .rfl)
    | .rboxR (x := x) (i := i) (y := y) (A := A) (Δf' := Δf') hp hy d =>
      have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts hy
      have h4' := not_mem_formLabels_tail hp h4
      have hne : y ≠ x :=
        fun e ↦ hy (e ▸ mem_seqLabels_of_mem_Δf (hp.mem_iff.mpr List.mem_cons_self))
      let y' := freshLabel (seqLabels (Γr₀ ++ Γr) (Γf₀ ++ Γf) (Δr₀ ++ Δr) (Δf₀ ++ Δf))
      have d' := d.subst (Function.update id y y')
      rw [substRel_cons, substForm_cons, Function.update_self, Function.update_of_ne hne.symm,
        substRel_update_eq id y y' h1, substForm_update_eq id y y' h2,
        substRel_update_eq id y y' h3, substForm_update_eq id y y' h4',
        substRel_id, substForm_id, substRel_id, substForm_id] at d'
      exact .rboxR ((hp.append_left Δf₀).trans List.perm_middle) (freshLabel_not_mem _)
        ((ih d').perm List.perm_middle .rfl .rfl List.perm_middle)
    | .rdiaL (x := x) (i := i) (y := y) (A := A) (Γf' := Γf') hp hy d =>
      have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts hy
      have h2' := not_mem_formLabels_tail hp h2
      have hne : y ≠ x :=
        fun e ↦ hy (e ▸ mem_seqLabels_of_mem_Γf (hp.mem_iff.mpr List.mem_cons_self))
      let y' := freshLabel (seqLabels (Γr₀ ++ Γr) (Γf₀ ++ Γf) (Δr₀ ++ Δr) (Δf₀ ++ Δf))
      have d' := d.subst (Function.update id y y')
      rw [substRel_cons, substForm_cons, Function.update_self, Function.update_of_ne hne.symm,
        substRel_update_eq id y y' h1, substForm_update_eq id y y' h2',
        substRel_update_eq id y y' h3, substForm_update_eq id y y' h4,
        substRel_id, substForm_id, substRel_id, substForm_id] at d'
      exact .rdiaL ((hp.append_left Γf₀).trans List.perm_middle) (freshLabel_not_mem _)
        ((ih d').perm List.perm_middle List.perm_middle .rfl .rfl)
    | .rdiaR hr hf d =>
      exact .rdiaR (List.mem_append_right _ hr) (List.mem_append_right _ hf)
        ((ih d).perm .rfl .rfl .rfl List.perm_middle)
    | .lboxL hr hf d =>
      exact .lboxL (List.mem_append_right _ hr) (List.mem_append_right _ hf)
        ((ih d).perm .rfl List.perm_middle .rfl .rfl)
    | .lboxR (x := x) (i := i) (y := y) (A := A) (Δf' := Δf') hp hy d =>
      have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts hy
      have h4' := not_mem_formLabels_tail hp h4
      have hne : y ≠ x :=
        fun e ↦ hy (e ▸ mem_seqLabels_of_mem_Δf (hp.mem_iff.mpr List.mem_cons_self))
      let y' := freshLabel (seqLabels (Γr₀ ++ Γr) (Γf₀ ++ Γf) (Δr₀ ++ Δr) (Δf₀ ++ Δf))
      have d' := d.subst (Function.update id y y')
      rw [substRel_cons, substForm_cons, Function.update_self, Function.update_of_ne hne.symm,
        substRel_update_eq id y y' h1, substForm_update_eq id y y' h2,
        substRel_update_eq id y y' h3, substForm_update_eq id y y' h4',
        substRel_id, substForm_id, substRel_id, substForm_id] at d'
      exact .lboxR ((hp.append_left Δf₀).trans List.perm_middle) (freshLabel_not_mem _)
        ((ih d').perm List.perm_middle .rfl .rfl List.perm_middle)
    | .ldiaL (x := x) (i := i) (y := y) (A := A) (Γf' := Γf') hp hy d =>
      have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts hy
      have h2' := not_mem_formLabels_tail hp h2
      have hne : y ≠ x :=
        fun e ↦ hy (e ▸ mem_seqLabels_of_mem_Γf (hp.mem_iff.mpr List.mem_cons_self))
      let y' := freshLabel (seqLabels (Γr₀ ++ Γr) (Γf₀ ++ Γf) (Δr₀ ++ Δr) (Δf₀ ++ Δf))
      have d' := d.subst (Function.update id y y')
      rw [substRel_cons, substForm_cons, Function.update_self, Function.update_of_ne hne.symm,
        substRel_update_eq id y y' h1, substForm_update_eq id y y' h2',
        substRel_update_eq id y y' h3, substForm_update_eq id y y' h4,
        substRel_id, substForm_id, substRel_id, substForm_id] at d'
      exact .ldiaL ((hp.append_left Γf₀).trans List.perm_middle) (freshLabel_not_mem _)
        ((ih d').perm List.perm_middle List.perm_middle .rfl .rfl)
    | .ldiaR hr hf d =>
      exact .ldiaR (List.mem_append_right _ hr) (List.mem_append_right _ hf)
        ((ih d).perm .rfl .rfl .rfl List.perm_middle)
    | .total (x := x) (y := y) hs hne hy d =>
      have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts hy
      let L := x :: seqLabels (Γr₀ ++ Γr) (Γf₀ ++ Γf) (Δr₀ ++ Δr) (Δf₀ ++ Δf)
      let y' := freshLabel L
      have hy' := freshLabel_not_mem L
      have d' := d.subst (Function.update id y y')
      rw [substRel_cons, Function.update_self, Function.update_of_ne hne.symm,
        substRel_update_eq id y y' h1, substForm_update_eq id y y' h2,
        substRel_update_eq id y y' h3, substForm_update_eq id y y' h4,
        substRel_id, substForm_id, substRel_id, substForm_id] at d'
      exact .total hs (fun e ↦ hy' (List.mem_cons.mpr (Or.inl e)))
        (fun m ↦ hy' (List.mem_cons.mpr (Or.inr m)))
        ((ih d').perm List.perm_middle .rfl .rfl .rfl)
    | .surj (x := x) (y := y) hs hne hy d =>
      have ⟨h1, h2, h3, h4⟩ := seq_not_mem_parts hy
      let L := x :: seqLabels (Γr₀ ++ Γr) (Γf₀ ++ Γf) (Δr₀ ++ Δr) (Δf₀ ++ Δf)
      let y' := freshLabel L
      have hy' := freshLabel_not_mem L
      have d' := d.subst (Function.update id y y')
      rw [substRel_cons, Function.update_self, Function.update_of_ne hne.symm,
        substRel_update_eq id y y' h1, substForm_update_eq id y y' h2,
        substRel_update_eq id y y' h3, substForm_update_eq id y y' h4,
        substRel_id, substForm_id, substRel_id, substForm_id] at d'
      exact .surj hs (fun e ↦ hy' (List.mem_cons.mpr (Or.inl e)))
        (fun m ↦ hy' (List.mem_cons.mpr (Or.inr m)))
        ((ih d').perm List.perm_middle .rfl .rfl .rfl)
    | .collusive hs ha hb hc d =>
      exact .collusive hs (List.mem_append_right _ ha) (List.mem_append_right _ hb)
        (List.mem_append_right _ hc) ((ih d).perm List.perm_middle .rfl .rfl .rfl)
    | .refl hs d => exact .refl hs ((ih d).perm List.perm_middle .rfl .rfl .rfl)
    | .symm hs hr d =>
      exact .symm hs (List.mem_append_right _ hr) ((ih d).perm List.perm_middle .rfl .rfl .rfl)
    | .cc hs d1 d2 =>
      exact .cc hs ((ih d1).perm List.perm_middle .rfl .rfl .rfl)
        ((ih d2).perm List.perm_middle .rfl .rfl .rfl)

/-- Height-preserving left relational weakening admissibility in `G3CP`. -/
lemma Derives.weakenRelL {ι K : Type*} {S : Set (RuleKind ι)} {h : ℕ} {a : RelAtom ι}
    {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives S h Γr Γf Δr Δf) : Derives S h (a :: Γr) Γf Δr Δf :=
  hd.weaken (Γr₀ := [a]) (Γf₀ := []) (Δr₀ := []) (Δf₀ := [])

/-- Height-preserving left formula weakening admissibility in `G3CP`. -/
lemma Derives.weakenFormL {ι K : Type*} {S : Set (RuleKind ι)} {h : ℕ} {p : LabForm ι K}
    {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives S h Γr Γf Δr Δf) : Derives S h Γr (p :: Γf) Δr Δf :=
  hd.weaken (Γr₀ := []) (Γf₀ := [p]) (Δr₀ := []) (Δf₀ := [])

/-- Height-preserving right relational weakening admissibility in `G3CP`. -/
lemma Derives.weakenRelR {ι K : Type*} {S : Set (RuleKind ι)} {h : ℕ} {a : RelAtom ι}
    {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives S h Γr Γf Δr Δf) : Derives S h Γr Γf (a :: Δr) Δf :=
  hd.weaken (Γr₀ := []) (Γf₀ := []) (Δr₀ := [a]) (Δf₀ := [])

/-- Height-preserving right formula weakening admissibility in `G3CP`. -/
lemma Derives.weakenFormR {ι K : Type*} {S : Set (RuleKind ι)} {h : ℕ} {p : LabForm ι K}
    {Γr Δr : List (RelAtom ι)} {Γf Δf : List (LabForm ι K)}
    (hd : Derives S h Γr Γf Δr Δf) : Derives S h Γr Γf Δr (p :: Δf) :=
  hd.weaken (Γr₀ := []) (Γf₀ := []) (Δr₀ := []) (Δf₀ := [p])

end G3CP

end G3CPCore

end Papers.arxiv_2605_01843
