module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim T. Waddington, Alexander V.
   Gheorghiu, David J. Pym, "Inferentialist Game Semantics (Extended Abstract)",
   arXiv:2607.13855, https://arxiv.org/abs/2607.13855. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13855.BaseExtension
public import Papers.arxiv_2607_13855.Games

/-!
# Translations Between Bases and Arenas

Formalization of the mutual structural translations between atomic trees / arenas and base rules /
bases (Definition 12) and their mutual-inverse property (Lemma 13), following Section 5 and
Appendix B of Waddington, Gheorghiu, and Pym (*Inferentialist Game Semantics*,
`arXiv:2607.13855v2`).

All results are proved under standard Lean axioms over an arbitrary universe-polymorphic atom
carrier `At : Type u`.

## Main declarations

- **Translations (Definition 12)**: `toBaseTree`, `toArenaRule`, `toBase`, `toArena`, together
  with their structural API lemmas (`conclusion_toBaseTree`, `mem_premisses_toBaseTree_iff`,
  `toBaseTree_leaf`, `label_toArenaRule`, `mem_children_toArenaRule_iff`, `toArenaRule_atom`,
  `toBase_def`, `mem_toBase_iff`, `toArena_def`, `mem_toArena_iff`).
- **Mutual inverse (Lemma 13)**: `toArenaRule_toBaseTree`, `toBaseTree_toArenaRule`,
  `toArena_toBase`, `toBase_toArena`, `toBase_mono`, `toArena_mono`, `toBase_union`,
  `toArena_union`, `toBaseTree_injective`, `toArenaRule_injective`, `toArena_coe_premisses`,
  `toBase_coe_children`.

## Source correspondence

- `arxiv__2_.tex` (`arXiv:2607.13855v2`):
  - Definition 12 (`\label{def:arena-rule-function}`, lines 707–727): `toBaseTree`, `toArenaRule`,
    `toBase`, `toArena`.
  - Lemma 13 (`\label{lemma:inverse}`, lines 732–740; proof in `\label{app:sec-arenas-and-bases}`,
    lines 1318–1382): `toArenaRule_toBaseTree`, `toBaseTree_toArenaRule`, `toArena_toBase`,
    `toBase_toArena`.
-/

universe u

public section

namespace Papers.arxiv_2607_13855

/-! ### Translations Between Atomic Trees / Arenas and Base Rules / Bases -/

/-- Structural translation from an atomic tree `T` to a base rule `toBaseTree T`. -/
noncomputable def toBaseTree {At : Type u} (T : AtomicTree At) : BaseRule At :=
  let _ := Classical.decEq (BaseRule At)
  BaseRule.mk (T.children.attach.image fun (U : { x // x ∈ T.children }) ↦
    have _hlt : U.1.depth < T.depth := AtomicTree.depth_lt_of_mem_children U.2
    toBaseTree U.1) T.label
termination_by T.depth

/-- The conclusion of `toBaseTree T` is `T.label`. -/
@[simp] theorem conclusion_toBaseTree {At : Type u} (T : AtomicTree At) :
    (toBaseTree T).conclusion = T.label := by
  rw [toBaseTree, BaseRule.conclusion_mk]

/-- Characterization of membership in `(toBaseTree T).premisses`. -/
theorem mem_premisses_toBaseTree_iff {At : Type u} {T : AtomicTree At} {ρ : BaseRule At} :
    ρ ∈ (toBaseTree T).premisses ↔ ∃ U ∈ T.children, toBaseTree U = ρ := by
  let _ := Classical.decEq (BaseRule At)
  rw [toBaseTree, BaseRule.premisses_mk, Finset.mem_image]
  simp

/-- Translating a leaf atomic tree yields the corresponding `0`th-level atomic rule. -/
@[simp] theorem toBaseTree_leaf {At : Type u} (p : At) :
    toBaseTree (AtomicTree.leaf p) = BaseRule.atom p := by
  apply BaseRule.ext
  · ext ρ
    rw [mem_premisses_toBaseTree_iff, AtomicTree.children_leaf, BaseRule.premisses_atom]
    simp
  · rw [conclusion_toBaseTree, AtomicTree.label_leaf, BaseRule.conclusion_atom]

/-- Structural translation from a base rule `ρ` to an atomic tree `toArenaRule ρ`. -/
noncomputable def toArenaRule {At : Type u} (ρ : BaseRule At) : AtomicTree At :=
  let _ := Classical.decEq (AtomicTree At)
  AtomicTree.mk ρ.conclusion (ρ.premisses.attach.image fun (σ : { x // x ∈ ρ.premisses }) ↦
    have _hlt : σ.1.level < ρ.level := BaseRule.level_lt_of_mem_premisses σ.2
    toArenaRule σ.1)
termination_by ρ.level

/-- The root label of `toArenaRule ρ` is `ρ.conclusion`. -/
@[simp] theorem label_toArenaRule {At : Type u} (ρ : BaseRule At) :
    (toArenaRule ρ).label = ρ.conclusion := by
  rw [toArenaRule, AtomicTree.label_mk]

/-- Characterization of membership in `(toArenaRule ρ).children`. -/
theorem mem_children_toArenaRule_iff {At : Type u} {ρ : BaseRule At} {U : AtomicTree At} :
    U ∈ (toArenaRule ρ).children ↔ ∃ σ ∈ ρ.premisses, toArenaRule σ = U := by
  let _ := Classical.decEq (AtomicTree At)
  rw [toArenaRule, AtomicTree.children_mk, Finset.mem_image]
  simp

/-- Translating a `0`th-level atomic rule yields the corresponding leaf atomic tree. -/
@[simp] theorem toArenaRule_atom {At : Type u} (p : At) :
    toArenaRule (BaseRule.atom p) = AtomicTree.leaf p := by
  apply AtomicTree.ext
  · rw [label_toArenaRule, BaseRule.conclusion_atom, AtomicTree.label_leaf]
  · ext U
    rw [mem_children_toArenaRule_iff, BaseRule.premisses_atom, AtomicTree.children_leaf]
    simp

/-- Elementwise translation from an atomic arena `A` to a base `toBase A`. -/
noncomputable def toBase {At : Type u} (A : AtomicArena At) : Base At := toBaseTree '' A

/-- Definitional unfolding of `toBase`. -/
theorem toBase_def {At : Type u} : toBase (At := At) = fun A ↦ toBaseTree '' A := by rfl

/-- Membership characterization for `toBase A`. -/
@[simp] theorem mem_toBase_iff {At : Type u} {A : AtomicArena At} {ρ : BaseRule At} :
    ρ ∈ toBase A ↔ ∃ T ∈ A, toBaseTree T = ρ := Iff.rfl

/-- Elementwise translation from a base `B` to an atomic arena `toArena B`. -/
noncomputable def toArena {At : Type u} (B : Base At) : AtomicArena At := toArenaRule '' B

/-- Definitional unfolding of `toArena`. -/
theorem toArena_def {At : Type u} : toArena (At := At) = fun B ↦ toArenaRule '' B := by rfl

/-- Membership characterization for `toArena B`. -/
@[simp] theorem mem_toArena_iff {At : Type u} {B : Base At} {T : AtomicTree At} :
    T ∈ toArena B ↔ ∃ ρ ∈ B, toArenaRule ρ = T := Iff.rfl

/-- `toArenaRule` is left-inverse to `toBaseTree`. -/
@[simp] theorem toArenaRule_toBaseTree {At : Type u} (T : AtomicTree At) :
    toArenaRule (toBaseTree T) = T := by
  induction T using AtomicTree.inductionOn with
  | mk a cs ih =>
      apply AtomicTree.ext
      · rw [label_toArenaRule, conclusion_toBaseTree]
      · ext U
        rw [mem_children_toArenaRule_iff]
        constructor
        · rintro ⟨σ, hσ, rfl⟩
          rw [mem_premisses_toBaseTree_iff, AtomicTree.children_mk] at hσ
          rcases hσ with ⟨V, hV, rfl⟩
          rw [ih V hV, AtomicTree.children_mk]
          exact hV
        · intro hU
          rw [AtomicTree.children_mk] at hU
          refine ⟨toBaseTree U, ?_, ih U hU⟩
          rw [mem_premisses_toBaseTree_iff, AtomicTree.children_mk]
          exact ⟨U, hU, rfl⟩

/-- `toBaseTree` is left-inverse to `toArenaRule`. -/
@[simp] theorem toBaseTree_toArenaRule {At : Type u} (ρ : BaseRule At) :
    toBaseTree (toArenaRule ρ) = ρ := by
  induction ρ using BaseRule.inductionOn with
  | mk s c ih =>
      apply BaseRule.ext
      · ext σ
        rw [mem_premisses_toBaseTree_iff]
        constructor
        · rintro ⟨U, hU, rfl⟩
          rw [mem_children_toArenaRule_iff, BaseRule.premisses_mk] at hU
          rcases hU with ⟨τ, hτ, rfl⟩
          rw [ih τ hτ, BaseRule.premisses_mk]
          exact hτ
        · intro hσ
          rw [BaseRule.premisses_mk] at hσ
          refine ⟨toArenaRule σ, ?_, ih σ hσ⟩
          rw [mem_children_toArenaRule_iff, BaseRule.premisses_mk]
          exact ⟨σ, hσ, rfl⟩
      · rw [conclusion_toBaseTree, label_toArenaRule]

/-- `toBaseTree` is injective. -/
theorem toBaseTree_injective {At : Type u} : Function.Injective (toBaseTree (At := At)) :=
  Function.LeftInverse.injective toArenaRule_toBaseTree

/-- `toArenaRule` is injective. -/
theorem toArenaRule_injective {At : Type u} : Function.Injective (toArenaRule (At := At)) :=
  Function.LeftInverse.injective toBaseTree_toArenaRule

/-- `toArena` is left-inverse to `toBase`. -/
@[simp] theorem toArena_toBase {At : Type u} (A : AtomicArena At) : toArena (toBase A) = A := by
  ext T
  simp only [mem_toArena_iff, mem_toBase_iff]
  exact ⟨fun ⟨_, ⟨U, hU, rfl⟩, hT⟩ ↦ by rw [toArenaRule_toBaseTree] at hT; exact hT ▸ hU,
    fun hT ↦ ⟨toBaseTree T, ⟨T, hT, rfl⟩, toArenaRule_toBaseTree T⟩⟩

/-- `toBase` is left-inverse to `toArena`. -/
@[simp] theorem toBase_toArena {At : Type u} (B : Base At) : toBase (toArena B) = B := by
  ext ρ
  simp only [mem_toBase_iff, mem_toArena_iff]
  exact ⟨fun ⟨_, ⟨σ, hσ, rfl⟩, hρ⟩ ↦ by rw [toBaseTree_toArenaRule] at hρ; exact hρ ▸ hσ,
    fun hρ ↦ ⟨toArenaRule ρ, ⟨ρ, hρ, rfl⟩, toBaseTree_toArenaRule ρ⟩⟩

/-- `toBase` is monotone with respect to arena inclusion. -/
theorem toBase_mono {At : Type u} {A₁ A₂ : AtomicArena At} (h : A₁ ⊆ A₂) :
    toBase A₁ ⊆ toBase A₂ :=
  Set.image_mono h

/-- `toArena` is monotone with respect to base inclusion. -/
theorem toArena_mono {At : Type u} {B₁ B₂ : Base At} (h : B₁ ⊆ B₂) :
    toArena B₁ ⊆ toArena B₂ :=
  Set.image_mono h

/-- `toBase` preserves unions of arenas. -/
theorem toBase_union {At : Type u} (A₁ A₂ : AtomicArena At) :
    toBase (A₁ ∪ A₂) = toBase A₁ ∪ toBase A₂ :=
  Set.image_union toBaseTree A₁ A₂

/-- `toArena` preserves unions of bases. -/
theorem toArena_union {At : Type u} (B₁ B₂ : Base At) :
    toArena (B₁ ∪ B₂) = toArena B₁ ∪ toArena B₂ :=
  Set.image_union toArenaRule B₁ B₂

/-- Image of a premiss set under `toArena` coincides with the children of `toArenaRule π`. -/
theorem toArena_coe_premisses {At : Type u} (π : BaseRule At) :
    toArena (↑π.premisses : Base At) = (↑(toArenaRule π).children : AtomicArena At) := by
  ext U
  simp only [mem_toArena_iff, Finset.mem_coe, mem_children_toArenaRule_iff]

/-- Image of a children set under `toBase` coincides with the premisses of `toBaseTree U`. -/
theorem toBase_coe_children {At : Type u} (U : AtomicTree At) :
    toBase (↑U.children : AtomicArena At) = (↑(toBaseTree U).premisses : Base At) := by
  ext ρ
  simp only [mem_toBase_iff, Finset.mem_coe, mem_premisses_toBaseTree_iff]

end Papers.arxiv_2607_13855

end
