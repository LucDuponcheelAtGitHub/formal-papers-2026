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

public import Papers.arxiv_2605_01843.Relations

import Mathlib.Tactic.FinCases

/-!
# The Agonal Interpretation and Protection Relations

Formalization of Section 3 of Joinet and Olarte,
*Collusion Relations and their Applications to Balance Theory* (`arXiv:2605.01843`),
developing the agonal (attack) interpretation of binary relations, the induced protection and
actual protection relations, structural preservation theorems, and consistent protection.

## Main declarations

- `Papers.arxiv_2605_01843.protects`, `Papers.arxiv_2605_01843.actualProtects`:
  protection and actual protection relations induced by an attack relation $R$.
- `Papers.arxiv_2605_01843.protects_of_isInitial`,
  `Papers.arxiv_2605_01843.actualProtects_eq_protects_of_isSurjectiveRel`:
  initial elements are vacuously protected by every element, and actual protection coincides with
  protection for surjective relations.
- `Papers.arxiv_2605_01843.protects_isRefl_iff_isSymm`:
  reflexivity of `protects R` is equivalent to symmetry of $R$.
- `Papers.arxiv_2605_01843.figR1`, `Papers.arxiv_2605_01843.figR2`,
  `Papers.arxiv_2605_01843.figR3`: finite benchmark attack relations separating symmetry,
  transitivity, and collusiveness of `protects R`.
- `Papers.arxiv_2605_01843.IsCollusive.protects_of_isSurjectiveRel`,
  `Papers.arxiv_2605_01843.IsCollusive.actualProtects`,
  `Papers.arxiv_2605_01843.IsCoConfluent.collusion_protects`:
  inheritance of collusiveness and collusion properties under protection and actual protection.
- `Papers.arxiv_2605_01843.IsConsistentProtection`,
  `Papers.arxiv_2605_01843.IsConsistentCompleteProtection`:
  consistency (disjointness from attack) and completeness of protection.
- `Papers.arxiv_2605_01843.isConsistentProtection_of_isIrrefl`,
  `Papers.arxiv_2605_01843.isConsistentProtection_iff_isIrrefl_of_isCoConfluent`,
  `Papers.arxiv_2605_01843.isConsistentProtection_of_isAntitrans`:
  irreflexivity and anti-transitivity criteria for consistent protection.

## Source correspondence

- `arxiv.tex`, Section 3:
  - `\label{sec:protection}`, `\label{def:protection}`: `protects`, `protects_def`,
    `mem_protects_iff`.
  - `\label{obs:all-all}`: `protects_of_isInitial`.
  - Actual protection: `actualProtects`, `actualProtects_def`, `mem_actualProtects_iff`,
    `actualProtects_subset_protects`, `not_isInitial_of_mem_actualProtects`,
    `mem_actualProtects_iff_not_isInitial_and_mem_protects`,
    `actualProtects_eq_protects_of_isSurjectiveRel`.
  - `\label{sec:properties}`, `\label{obs:RandP}`: `exists_mem_and_mem_protects`,
    `exists_mem_and_notMem_protects`, `exists_notMem_and_mem_protects`,
    `exists_notMem_and_notMem_protects`.
  - `\label{obs:refl-prot}`: `exists_not_isRefl_protects`, `protects_isRefl_iff_isSymm`.
  - `\label{fig:rels:obs}`, `\label{pr:tr:symm}`: `figR1`, `figR2`, `figR3`,
    `not_isSymm_protects_figR1`, `exists_not_isSymm_protects`, `not_isTrans_protects_figR2`,
    `exists_not_isTrans_protects`.
  - Surjectivity observation: `exists_isSurjectiveRel_not_isSurjectiveRel_protects`,
    `exists_not_isSurjectiveRel_protects`.
  - `\label{obs:col:pro}`: `not_isCollusive_protects_figR3`, `exists_not_isCollusive_protects`.
  - `\label{th:col-prot}` and corollary: `exists_isCollusive_not_isCollusive_protects`,
    `IsCollusive.protects_of_isSurjectiveRel`, `IsCollusive.actualProtects`.
  - Co-confluent collusion theorem: `IsCoConfluent.collusion_protects`.
  - `\label{sec:cons-prop}`: `IsConsistentProtection`, `IsConsistentCompleteProtection`,
    `\label{lem:irefl}` (`not_mem_of_mem_protects_of_not_self`), `\label{ob:ir-cons}`
    (`isConsistentProtection_of_isIrrefl`, `exists_isConsistentProtection_not_isIrrefl`),
    co-confluent equivalence (`isConsistentProtection_iff_isIrrefl_of_isCoConfluent`), and
    anti-transitivity comparison (`isIrrefl_of_isAntitrans`,
    `isConsistentProtection_of_isAntitrans`, `exists_isIrrefl_not_isAntitrans`,
    `exists_isConsistentProtection_not_isAntitrans`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_01843

open scoped SetRel

section ProtectionDefinitions

variable {X : Type*}

/-- The *protection relation* induced by an attack relation $R$ on $X$: $x$ protects $z$ iff $x$
attacks every $R$-attacker $y$ of $z$, i.e., $\forall y \in X,\ (y, z) \in R \to (x, y) \in R$. -/
def protects (R : SetRel X X) : SetRel X X :=
  {(x, z) | ∀ y : X, (y, z) ∈ R → (x, y) ∈ R}

/-- Definitional expansion of `protects`. -/
lemma protects_def (R : SetRel X X) :
    protects R = {(x, z) | ∀ y : X, (y, z) ∈ R → (x, y) ∈ R} :=
  rfl

/-- Unfolding characterization of membership in `protects R`. -/
@[simp, grind =]
theorem mem_protects_iff {R : SetRel X X} {x z : X} :
    (x, z) ∈ protects R ↔ ∀ y : X, (y, z) ∈ R → (x, y) ∈ R :=
  Iff.rfl

/-- Every element of $X$ vacuously protects any initial element $z$ of $R$. -/
theorem protects_of_isInitial {R : SetRel X X} {z : X} (hz : IsInitial R z) :
    ∀ x : X, (x, z) ∈ protects R :=
  fun _ _ hyz ↦ False.elim (isInitial_iff.mp hz _ hyz)

/-- The *actual protection relation* induced by an attack relation $R$ on $X$: $x$ actually
protects $z$ iff $z$ has at least one $R$-attacker and $x$ attacks every $R$-attacker of $z$. -/
def actualProtects (R : SetRel X X) : SetRel X X :=
  {(x, z) | (∃ y : X, (y, z) ∈ R) ∧ ∀ y : X, (y, z) ∈ R → (x, y) ∈ R}

/-- Definitional expansion of `actualProtects`. -/
lemma actualProtects_def (R : SetRel X X) :
    actualProtects R = {(x, z) | (∃ y : X, (y, z) ∈ R) ∧ ∀ y : X, (y, z) ∈ R → (x, y) ∈ R} :=
  rfl

/-- Unfolding characterization of membership in `actualProtects R`. -/
@[simp, grind =]
theorem mem_actualProtects_iff {R : SetRel X X} {x z : X} :
    (x, z) ∈ actualProtects R ↔ (∃ y : X, (y, z) ∈ R) ∧ ∀ y : X, (y, z) ∈ R → (x, y) ∈ R :=
  Iff.rfl

/-- Every actual protection pair is a protection pair: `actualProtects R ⊆ protects R`. -/
theorem actualProtects_subset_protects (R : SetRel X X) :
    actualProtects R ⊆ protects R := by
  rintro ⟨x, z⟩ h
  exact mem_protects_iff.mpr (mem_actualProtects_iff.mp h).2

/-- An element that is actually protected by some $x$ cannot be initial for $R$. -/
theorem not_isInitial_of_mem_actualProtects {R : SetRel X X} {x z : X}
    (h : (x, z) ∈ actualProtects R) : ¬ IsInitial R z := by
  intro hz
  obtain ⟨y, hyz⟩ := (mem_actualProtects_iff.mp h).1
  exact isInitial_iff.mp hz y hyz

/-- An initial element receives no actual protection from any $x \in X$. -/
theorem not_mem_actualProtects_of_isInitial {R : SetRel X X} {z : X} (hz : IsInitial R z) (x : X) :
    (x, z) ∉ actualProtects R :=
  fun h ↦ not_isInitial_of_mem_actualProtects h hz

/-- Actual protection holds iff $z$ is non-initial for $R$ and $x$ protects $z$. -/
theorem mem_actualProtects_iff_not_isInitial_and_mem_protects {R : SetRel X X} {x z : X} :
    (x, z) ∈ actualProtects R ↔ ¬ IsInitial R z ∧ (x, z) ∈ protects R := by
  simp [mem_actualProtects_iff, isInitial_iff, mem_protects_iff]

/-- When $R$ is surjective, every element has an attacker, so `actualProtects R = protects R`. -/
theorem actualProtects_eq_protects_of_isSurjectiveRel {R : SetRel X X}
    (hR : IsSurjectiveRel R) : actualProtects R = protects R := by
  ext ⟨x, z⟩
  simp only [mem_actualProtects_iff, mem_protects_iff]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨isSurjectiveRel_iff.mp hR z, h⟩⟩

end ProtectionDefinitions

section ProtectionProperties

variable {X : Type*}

/-- Attack and protection can hold simultaneously: `{(0, 0)}` on `Fin 1`. -/
theorem exists_mem_and_mem_protects :
    ∃ (X : Type) (R : SetRel X X) (x y : X), (x, y) ∈ R ∧ (x, y) ∈ protects R := by
  let R : SetRel (Fin 1) (Fin 1) := {((0 : Fin 1), (0 : Fin 1))}
  refine ⟨Fin 1, R, 0, 0, rfl, ?_⟩
  intro y _
  fin_cases y
  exact rfl

/-- Attack can hold without protection: `{(0, 1)}` on `Fin 2`. -/
theorem exists_mem_and_notMem_protects :
    ∃ (X : Type) (R : SetRel X X) (x y : X), (x, y) ∈ R ∧ (x, y) ∉ protects R := by
  let R : SetRel (Fin 2) (Fin 2) := {((0 : Fin 2), (1 : Fin 2))}
  refine ⟨Fin 2, R, 0, 1, rfl, ?_⟩
  intro hprot
  have h00 : ((0 : Fin 2), (0 : Fin 2)) ∈ R := mem_protects_iff.mp hprot 0 rfl
  simp [R] at h00

/-- Protection can hold without attack: `{(0, 1), (1, 2)}` on `Fin 3`. -/
theorem exists_notMem_and_mem_protects :
    ∃ (X : Type) (R : SetRel X X) (x y : X), (x, y) ∉ R ∧ (x, y) ∈ protects R := by
  let R : SetRel (Fin 3) (Fin 3) := {((0 : Fin 3), (1 : Fin 3)), (1, 2)}
  refine ⟨Fin 3, R, 0, 2, by simp [R], ?_⟩
  intro y hy
  simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hy
  rcases hy with ⟨rfl, h⟩ | ⟨rfl, _⟩
  · cases h
  · simp [R]

/-- Neither attack nor protection needs to hold: `{(1, 2)}` on `Fin 3` at `(0, 2)`. -/
theorem exists_notMem_and_notMem_protects :
    ∃ (X : Type) (R : SetRel X X) (x y : X), (x, y) ∉ R ∧ (x, y) ∉ protects R := by
  let R : SetRel (Fin 3) (Fin 3) := {((1 : Fin 3), (2 : Fin 3))}
  refine ⟨Fin 3, R, 0, 2, by simp [R], ?_⟩
  intro hprot
  have h01 : ((0 : Fin 3), (1 : Fin 3)) ∈ R := mem_protects_iff.mp hprot 1 rfl
  simp [R] at h01

/-- In general, `protects R` need not be reflexive: `{(1, 0)}` on `Fin 2`. -/
theorem exists_not_isRefl_protects :
    ∃ (X : Type) (R : SetRel X X), ¬ (protects R).IsRefl := by
  let R : SetRel (Fin 2) (Fin 2) := {((1 : Fin 2), (0 : Fin 2))}
  refine ⟨Fin 2, R, fun hrefl ↦ ?_⟩
  have h01 : ((0 : Fin 2), (1 : Fin 2)) ∈ R := mem_protects_iff.mp (hrefl.refl 0) 1 rfl
  simp [R] at h01

/-- The protection relation `protects R` is reflexive iff $R$ is symmetric. -/
theorem protects_isRefl_iff_isSymm {R : SetRel X X} :
    (protects R).IsRefl ↔ R.IsSymm := by
  constructor
  · intro hrefl
    exact ⟨fun x y hxy ↦ mem_protects_iff.mp (hrefl.refl y) x hxy⟩
  · intro hsymm
    exact ⟨fun y x hxy ↦ R.symm hxy⟩

/-- Benchmark attack relation $R_1$ on `Fin 3` (`1 ↦ 0, 2 ↦ 1, 3 ↦ 2`) with directed edges
`(0, 1)`, `(1, 0)`, and `(1, 2)`. -/
def figR1 : SetRel (Fin 3) (Fin 3) :=
  {((0 : Fin 3), (1 : Fin 3)), (1, 0), (1, 2)}

/-- Membership characterization for `figR1`. -/
@[simp, grind =]
theorem mem_figR1_iff {x y : Fin 3} :
    (x, y) ∈ figR1 ↔ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) := by
  simp [figR1]

/-- Benchmark attack relation $R_2$ on `Fin 5` (`1 ↦ 0, ..., 5 ↦ 4`) with directed edges
`(0, 1)`, `(1, 2)`, `(2, 0)`, `(0, 4)`, `(3, 4)`, and `(2, 3)`. -/
def figR2 : SetRel (Fin 5) (Fin 5) :=
  {((0 : Fin 5), (1 : Fin 5)), (1, 2), (2, 0), (0, 4), (3, 4), (2, 3)}

/-- Membership characterization for `figR2`. -/
@[simp, grind =]
theorem mem_figR2_iff {x y : Fin 5} :
    (x, y) ∈ figR2 ↔
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 0) ∨
      (x = 0 ∧ y = 4) ∨ (x = 3 ∧ y = 4) ∨ (x = 2 ∧ y = 3) := by
  simp [figR2]

/-- Benchmark attack relation $R_3$ on `Fin 6` (`1 ↦ 0, ..., 6 ↦ 5`) with directed edges
`(0, 1)`, `(1, 2)`, `(3, 4)`, `(4, 5)`, and `(3, 1)`. -/
def figR3 : SetRel (Fin 6) (Fin 6) :=
  {((0 : Fin 6), (1 : Fin 6)), (1, 2), (3, 4), (4, 5), (3, 1)}

/-- Membership characterization for `figR3`. -/
@[simp, grind =]
theorem mem_figR3_iff {x y : Fin 6} :
    (x, y) ∈ figR3 ↔
      (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2) ∨ (x = 3 ∧ y = 4) ∨
      (x = 4 ∧ y = 5) ∨ (x = 3 ∧ y = 1) := by
  simp [figR3]

/-- The protection relation induced by `figR1` is not symmetric: `(0, 2) ∈ protects figR1`
while `(2, 0) ∉ protects figR1`. -/
theorem not_isSymm_protects_figR1 : ¬ (protects figR1).IsSymm := by
  intro hsymm
  have h02 : ((0 : Fin 3), (2 : Fin 3)) ∈ protects figR1 := by
    intro y hy
    simp only [mem_figR1_iff] at hy ⊢
    rcases hy with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, _⟩
    · cases h
    · cases h
    · exact Or.inl ⟨trivial, rfl⟩
  have h20 : ((2 : Fin 3), (0 : Fin 3)) ∈ protects figR1 := hsymm.symm _ _ h02
  have h21 : ((2 : Fin 3), (1 : Fin 3)) ∈ figR1 :=
    mem_protects_iff.mp h20 1 (by simp [mem_figR1_iff])
  simp at h21

/-- In general, `protects R` need not be symmetric. -/
theorem exists_not_isSymm_protects :
    ∃ (X : Type) (R : SetRel X X), ¬ (protects R).IsSymm :=
  ⟨Fin 3, figR1, not_isSymm_protects_figR1⟩

/-- The protection relation induced by `figR2` is not transitive: `(0, 2)` and `(2, 4)` belong to
`protects figR2`, while `(0, 4) ∉ protects figR2`. -/
theorem not_isTrans_protects_figR2 : ¬ (protects figR2).IsTrans := by
  intro htrans
  have h02 : ((0 : Fin 5), (2 : Fin 5)) ∈ protects figR2 := by
    intro y hy
    simp only [mem_figR2_iff] at hy ⊢
    rcases hy with ⟨rfl, h⟩ | ⟨rfl, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · cases h
    · exact Or.inl ⟨trivial, rfl⟩
    · cases h
    · cases h
    · cases h
    · cases h
  have h24 : ((2 : Fin 5), (4 : Fin 5)) ∈ protects figR2 := by
    intro y hy
    simp only [mem_figR2_iff] at hy ⊢
    rcases hy with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, h⟩
    · cases h
    · cases h
    · cases h
    · exact Or.inr (Or.inr (Or.inl ⟨trivial, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, rfl⟩))))
    · cases h
  have h04 : ((0 : Fin 5), (4 : Fin 5)) ∈ protects figR2 := htrans.trans _ _ _ h02 h24
  have h00 : ((0 : Fin 5), (0 : Fin 5)) ∈ figR2 :=
    mem_protects_iff.mp h04 0 (by simp [mem_figR2_iff])
  simp at h00

/-- In general, `protects R` need not be transitive. -/
theorem exists_not_isTrans_protects :
    ∃ (X : Type) (R : SetRel X X), ¬ (protects R).IsTrans :=
  ⟨Fin 5, figR2, not_isTrans_protects_figR2⟩

/-- Surjectivity of $R$ does not imply surjectivity of `protects R`:
`{(0, 2), (1, 2), (0, 0), (1, 1)}` on `Fin 3`. -/
theorem exists_isSurjectiveRel_not_isSurjectiveRel_protects :
    ∃ (X : Type) (R : SetRel X X), IsSurjectiveRel R ∧ ¬ IsSurjectiveRel (protects R) := by
  let R : SetRel (Fin 3) (Fin 3) := {((0 : Fin 3), (2 : Fin 3)), (1, 2), (0, 0), (1, 1)}
  refine ⟨Fin 3, R, ?_, ?_⟩
  · intro y
    fin_cases y
    · exact ⟨0, by simp [R]⟩
    · exact ⟨1, by simp [R]⟩
    · exact ⟨0, by simp [R]⟩
  · intro hsurj
    obtain ⟨x, hx⟩ := isSurjectiveRel_iff.mp hsurj 2
    have hx0 : (x, (0 : Fin 3)) ∈ R := mem_protects_iff.mp hx 0 (by simp [R])
    have hx1 : (x, (1 : Fin 3)) ∈ R := mem_protects_iff.mp hx 1 (by simp [R])
    fin_cases x <;> simp [R] at hx0 hx1

/-- In general, `protects R` need not be surjective. -/
theorem exists_not_isSurjectiveRel_protects :
    ∃ (X : Type) (R : SetRel X X), ¬ IsSurjectiveRel (protects R) := by
  obtain ⟨X, R, _, h⟩ := exists_isSurjectiveRel_not_isSurjectiveRel_protects
  exact ⟨X, R, h⟩

/-- The protection relation induced by `figR3` is not collusive: `(3, 2)`, `(3, 5)`, and `(0, 2)`
belong to `protects figR3`, while `(0, 5) ∉ protects figR3`. -/
theorem not_isCollusive_protects_figR3 : ¬ IsCollusive (protects figR3) := by
  intro hcol
  have h32 : ((3 : Fin 6), (2 : Fin 6)) ∈ protects figR3 := by
    intro y hy
    simp only [mem_figR3_iff] at hy ⊢
    rcases hy with ⟨rfl, h⟩ | ⟨rfl, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · cases h
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨trivial, rfl⟩)))
    · cases h
    · cases h
    · cases h
  have h35 : ((3 : Fin 6), (5 : Fin 6)) ∈ protects figR3 := by
    intro y hy
    simp only [mem_figR3_iff] at hy ⊢
    rcases hy with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, _⟩ | ⟨rfl, h⟩
    · cases h
    · cases h
    · cases h
    · exact Or.inr (Or.inr (Or.inl ⟨trivial, rfl⟩))
    · cases h
  have h02 : ((0 : Fin 6), (2 : Fin 6)) ∈ protects figR3 := by
    intro y hy
    simp only [mem_figR3_iff] at hy ⊢
    rcases hy with ⟨rfl, h⟩ | ⟨rfl, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
    · cases h
    · exact Or.inl ⟨trivial, rfl⟩
    · cases h
    · cases h
    · cases h
  have h05 : ((0 : Fin 6), (5 : Fin 6)) ∈ protects figR3 := isCollusive_iff.mp hcol h32 h35 h02
  have h04 : ((0 : Fin 6), (4 : Fin 6)) ∈ figR3 :=
    mem_protects_iff.mp h05 4 (by simp [mem_figR3_iff])
  simp at h04

/-- In general, `protects R` need not be collusive. -/
theorem exists_not_isCollusive_protects :
    ∃ (X : Type) (R : SetRel X X), ¬ IsCollusive (protects R) :=
  ⟨Fin 6, figR3, not_isCollusive_protects_figR3⟩

/-- Collusiveness of $R$ alone does not imply collusiveness of `protects R`: `{(0, 1), (1, 2)}` on
`Fin 5` is collusive, while `protects R` fails collusiveness due to initial vertex `4`. -/
theorem exists_isCollusive_not_isCollusive_protects :
    ∃ (X : Type) (R : SetRel X X), IsCollusive R ∧ ¬ IsCollusive (protects R) := by
  let R : SetRel (Fin 5) (Fin 5) := {((0 : Fin 5), (1 : Fin 5)), (1, 2)}
  refine ⟨Fin 5, R, ?_, ?_⟩
  · intro x y z w hxy hxz hwy
    simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hxy hxz hwy ⊢
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hxz with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      rcases hwy with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp_all
  · intro hcol
    have h4init : IsInitial R (4 : Fin 5) := by
      intro y hy
      simp [R] at hy
    have h04 : ((0 : Fin 5), (4 : Fin 5)) ∈ protects R := protects_of_isInitial h4init 0
    have h34 : ((3 : Fin 5), (4 : Fin 5)) ∈ protects R := protects_of_isInitial h4init 3
    have h02 : ((0 : Fin 5), (2 : Fin 5)) ∈ protects R := by
      intro y hy
      simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hy
      rcases hy with ⟨rfl, h⟩ | ⟨rfl, _⟩
      · cases h
      · simp [R]
    have h32 : ((3 : Fin 5), (2 : Fin 5)) ∈ protects R := isCollusive_iff.mp hcol h04 h02 h34
    have h31 : ((3 : Fin 5), (1 : Fin 5)) ∈ R := mem_protects_iff.mp h32 1 (by simp [R])
    simp [R] at h31

/-- If $R$ is collusive and surjective, then `protects R` is collusive. -/
theorem IsCollusive.protects_of_isSurjectiveRel {R : SetRel X X}
    (hcol : IsCollusive R) (hsurj : IsSurjectiveRel R) : IsCollusive (protects R) := by
  intro x z z' x' hxz hxz' hx'z w' hw'z'
  have hxw' : (x, w') ∈ R := mem_protects_iff.mp hxz' w' hw'z'
  obtain ⟨y, hyz⟩ := isSurjectiveRel_iff.mp hsurj z
  have hxy : (x, y) ∈ R := mem_protects_iff.mp hxz y hyz
  have hx'y : (x', y) ∈ R := mem_protects_iff.mp hx'z y hyz
  exact isCollusive_iff.mp hcol hxy hxw' hx'y

/-- If $R$ is collusive, then `actualProtects R` is collusive without requiring surjectivity. -/
theorem IsCollusive.actualProtects {R : SetRel X X} (hcol : IsCollusive R) :
    IsCollusive (actualProtects R) := by
  intro x z z' x' hxz hxz' hx'z
  obtain ⟨⟨y, hyz⟩, hxzp⟩ := mem_actualProtects_iff.mp hxz
  obtain ⟨⟨y', hy'z'⟩, hxz'p⟩ := mem_actualProtects_iff.mp hxz'
  have hx'zp := (mem_actualProtects_iff.mp hx'z).2
  refine mem_actualProtects_iff.mpr ⟨⟨y', hy'z'⟩, fun w' hw'z' ↦ ?_⟩
  exact isCollusive_iff.mp hcol (hxzp y hyz) (hxz'p w' hw'z') (hx'zp y hyz)

/-- Under co-confluence of $R$, any two-step $R$-path yields a protection pair:
`R ○ R ⊆ protects R`. -/
theorem IsCoConfluent.comp_subset_protects {R : SetRel X X} (hcoc : IsCoConfluent R) :
    R ○ R ⊆ protects R := by
  rintro ⟨x, z⟩ ⟨y, hxy, hyz⟩ y' hy'z
  exact isCoConfluent_iff.mp hcoc hyz hxy hy'z

/-- If $R$ is co-confluent, $(x, y) \in R$ and $(y, z) \in R$ imply
$(x, z) \in \mathrm{protects}\ R$. -/
theorem IsCoConfluent.mem_protects_of_mem_of_mem {R : SetRel X X} (hcoc : IsCoConfluent R)
    {x y z : X} (hxy : (x, y) ∈ R) (hyz : (y, z) ∈ R) : (x, z) ∈ protects R :=
  hcoc.comp_subset_protects ⟨y, hxy, hyz⟩

/-- If $R$ is a co-confluent (protective) collusion, then `protects R` is also a collusion. -/
theorem IsCoConfluent.collusion_protects {R : SetRel X X}
    (hcoc : IsCoConfluent R) (hcol : IsCollusion R) : IsCollusion (protects R) := by
  refine isCollusion_iff.mpr ⟨hcol.isCollusive.protects_of_isSurjectiveRel hcol.isSurjectiveRel,
    ?_, ?_⟩
  · intro x
    obtain ⟨y, hxy⟩ := hcol.isSerial x
    obtain ⟨z, hyz⟩ := hcol.isSerial y
    exact ⟨z, hcoc.mem_protects_of_mem_of_mem hxy hyz⟩
  · intro z
    obtain ⟨y, hyz⟩ := isSurjectiveRel_iff.mp hcol.isSurjectiveRel z
    obtain ⟨x, hxy⟩ := isSurjectiveRel_iff.mp hcol.isSurjectiveRel y
    exact ⟨x, hcoc.mem_protects_of_mem_of_mem hxy hyz⟩

/-- Non-vacuity benchmark: the directed 3-cycle on `Fin 3` is a non-symmetric co-confluent
collusion, so `protects R` is also a collusion distinct from `R`. -/
theorem exists_isCoConfluent_collusion :
    ∃ (X : Type) (R : SetRel X X),
      IsCoConfluent R ∧ IsCollusion R ∧ ¬ R.IsSymm ∧ protects R ≠ R := by
  let R : SetRel (Fin 3) (Fin 3) := {p | p.2 = p.1 + 1}
  have hcoc : IsCoConfluent R := by
    intro x y z w hxy hzx hwy
    simp only [R, Set.mem_ofPred_eq] at hxy hzx hwy ⊢
    omega
  have hcol : IsCollusion R := by
    refine isCollusion_iff.mpr ⟨?_, fun x ↦ ⟨x + 1, rfl⟩, fun y ↦ ⟨y - 1, by simp [R]⟩⟩
    intro x y z w hxy hxz hwy
    simp only [R, Set.mem_ofPred_eq] at hxy hxz hwy ⊢
    omega
  refine ⟨Fin 3, R, hcoc, hcol, ?_, ?_⟩
  · intro hsymm
    have h10 : ((1 : Fin 3), (0 : Fin 3)) ∈ R := hsymm.symm 0 1 rfl
    simp only [R, Set.mem_ofPred_eq] at h10
    omega
  · intro heq
    have h02prot : ((0 : Fin 3), (2 : Fin 3)) ∈ protects R :=
      hcoc.mem_protects_of_mem_of_mem (y := 1) rfl rfl
    have h02 : ((0 : Fin 3), (2 : Fin 3)) ∈ R := heq ▸ h02prot
    simp only [R, Set.mem_ofPred_eq] at h02
    omega

end ProtectionProperties

section ConsistentProtection

variable {X : Type*}

/-- The protection relation `protects R` is *consistent* if no protector of an element $y$
simultaneously attacks $y$: $\forall x, y \in X,\ (x, y) \in \mathrm{protects}\ R \to
(x, y) \notin R$. -/
def IsConsistentProtection (R : SetRel X X) : Prop :=
  ∀ ⦃x y : X⦄, (x, y) ∈ protects R → (x, y) ∉ R

/-- Definitional expansion of `IsConsistentProtection`. -/
lemma isConsistentProtection_def (R : SetRel X X) :
    IsConsistentProtection R = ∀ ⦃x y : X⦄, (x, y) ∈ protects R → (x, y) ∉ R :=
  rfl

/-- Unfolding characterization of `IsConsistentProtection`. -/
@[simp, grind =]
theorem isConsistentProtection_iff {R : SetRel X X} :
    IsConsistentProtection R ↔ ∀ ⦃x y : X⦄, (x, y) ∈ protects R → (x, y) ∉ R :=
  Iff.rfl

/-- Protection is consistent iff `protects R` and `R` are disjoint: `protects R ∩ R = ∅`. -/
theorem isConsistentProtection_iff_inter_empty {R : SetRel X X} :
    IsConsistentProtection R ↔ protects R ∩ R = ∅ := by
  constructor
  · intro h
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun hp hr ↦ h hp hr
  · intro h x y hp hr
    have hmem : (x, y) ∈ protects R ∩ R := ⟨hp, hr⟩
    rw [h] at hmem
    exact hmem

/-- The protection relation `protects R` is *consistent and complete* if protection coincides
with non-attack: $\forall x, y \in X,\ (x, y) \in \mathrm{protects}\ R \leftrightarrow
(x, y) \notin R$. -/
def IsConsistentCompleteProtection (R : SetRel X X) : Prop :=
  ∀ ⦃x y : X⦄, (x, y) ∈ protects R ↔ (x, y) ∉ R

/-- Definitional expansion of `IsConsistentCompleteProtection`. -/
lemma isConsistentCompleteProtection_def (R : SetRel X X) :
    IsConsistentCompleteProtection R = ∀ ⦃x y : X⦄, (x, y) ∈ protects R ↔ (x, y) ∉ R :=
  rfl

/-- Unfolding characterization of `IsConsistentCompleteProtection`. -/
@[simp, grind =]
theorem isConsistentCompleteProtection_iff {R : SetRel X X} :
    IsConsistentCompleteProtection R ↔ ∀ ⦃x y : X⦄, (x, y) ∈ protects R ↔ (x, y) ∉ R :=
  Iff.rfl

/-- Consistent and complete protection implies consistent protection. -/
theorem IsConsistentCompleteProtection.isConsistentProtection {R : SetRel X X}
    (h : IsConsistentCompleteProtection R) : IsConsistentProtection R :=
  fun _ _ hp ↦ (h.mp hp)

/-- An agent $x$ that does not attack itself never attacks any element $y$ that it protects. -/
theorem not_mem_of_mem_protects_of_not_self {R : SetRel X X} {x : X} (hxx : (x, x) ∉ R) :
    ∀ ⦃y : X⦄, (x, y) ∈ protects R → (x, y) ∉ R :=
  fun _ hprot hxy ↦ hxx (mem_protects_iff.mp hprot x hxy)

/-- If $R$ is irreflexive, then `protects R` is consistent. -/
theorem isConsistentProtection_of_isIrrefl {R : SetRel X X} (hirr : R.IsIrrefl) :
    IsConsistentProtection R :=
  fun x _ hprot ↦ not_mem_of_mem_protects_of_not_self (hirr.irrefl x) hprot

/-- Consistency of `protects R` does not imply irreflexivity of $R$: `{(0, 1), (1, 1)}` on
`Fin 2`. -/
theorem exists_isConsistentProtection_not_isIrrefl :
    ∃ (X : Type) (R : SetRel X X), IsConsistentProtection R ∧ ¬ R.IsIrrefl := by
  let R : SetRel (Fin 2) (Fin 2) := {((0 : Fin 2), (1 : Fin 2)), (1, 1)}
  refine ⟨Fin 2, R, ?_, fun hirr ↦ hirr.irrefl 1 (by simp [R])⟩
  intro x y hprot hxy
  simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hxy
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have h00 : ((0 : Fin 2), (0 : Fin 2)) ∈ R := mem_protects_iff.mp hprot 0 (by simp [R])
    simp [R] at h00
  · have h10 : ((1 : Fin 2), (0 : Fin 2)) ∈ R := mem_protects_iff.mp hprot 0 (by simp [R])
    simp [R] at h10

/-- For a co-confluent attack relation $R$, `protects R` is consistent iff $R$ is irreflexive. -/
theorem isConsistentProtection_iff_isIrrefl_of_isCoConfluent {R : SetRel X X}
    (hcoc : IsCoConfluent R) : IsConsistentProtection R ↔ R.IsIrrefl := by
  refine ⟨fun hcons ↦ ⟨fun x hxx ↦ ?_⟩, isConsistentProtection_of_isIrrefl⟩
  have hnotprot : (x, x) ∉ protects R := fun hprot ↦ hcons hprot hxx
  simp only [mem_protects_iff, not_forall] at hnotprot
  obtain ⟨y, hyx, hnxy⟩ := hnotprot
  exact hnxy (isCoConfluent_iff.mp hcoc hxx hxx hyx)

/-- Anti-transitivity of $R$ implies irreflexivity of $R$. -/
theorem isIrrefl_of_isAntitrans {R : SetRel X X} (h : IsAntitrans R) : R.IsIrrefl :=
  h.isIrrefl

/-- Anti-transitivity of $R$ implies consistency of `protects R`. -/
theorem isConsistentProtection_of_isAntitrans {R : SetRel X X} (h : IsAntitrans R) :
    IsConsistentProtection R :=
  isConsistentProtection_of_isIrrefl h.isIrrefl

/-- Irreflexivity of $R$ does not imply anti-transitivity of $R$: `{(0, 1), (1, 2), (0, 2)}` on
`Fin 3`. -/
theorem exists_isIrrefl_not_isAntitrans :
    ∃ (X : Type) (R : SetRel X X), R.IsIrrefl ∧ ¬ IsAntitrans R := by
  let R : SetRel (Fin 3) (Fin 3) := {((0 : Fin 3), (1 : Fin 3)), (1, 2), (0, 2)}
  refine ⟨Fin 3, R, ⟨fun x hxx ↦ ?_⟩, fun hant ↦ ?_⟩
  · simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hxx
    rcases hxx with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h
  · exact isAntitrans_iff.mp hant (x := 0) (y := 1) (z := 2) (by simp [R]) (by simp [R])
      (by simp [R])

/-- Consistency of `protects R` does not imply anti-transitivity of $R$:
`{(0, 1), (1, 2), (0, 2), (3, 2)}` on `Fin 4`. -/
theorem exists_isConsistentProtection_not_isAntitrans :
    ∃ (X : Type) (R : SetRel X X), IsConsistentProtection R ∧ ¬ IsAntitrans R := by
  let R : SetRel (Fin 4) (Fin 4) := {((0 : Fin 4), (1 : Fin 4)), (1, 2), (0, 2), (3, 2)}
  have hirr : R.IsIrrefl := ⟨fun x hxx ↦ by
    simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hxx
    rcases hxx with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> cases h⟩
  refine ⟨Fin 4, R, isConsistentProtection_of_isIrrefl hirr, fun hant ↦ ?_⟩
  exact isAntitrans_iff.mp hant (x := 0) (y := 1) (z := 2) (by simp [R]) (by simp [R])
    (by simp [R])

/-- Non-vacuity witness for `IsConsistentCompleteProtection`: the symmetric irreflexive relation
`{(0, 1), (1, 0)}` on `Fin 2`. -/
theorem exists_isConsistentCompleteProtection :
    ∃ (X : Type) (R : SetRel X X),
      IsConsistentCompleteProtection R ∧ R.Nonempty ∧ R ≠ Set.univ := by
  let R : SetRel (Fin 2) (Fin 2) := {((0 : Fin 2), (1 : Fin 2)), (1, 0)}
  refine ⟨Fin 2, R, fun x y ↦ ?_, ⟨(0, 1), by simp [R]⟩, fun huniv ↦ ?_⟩
  · constructor
    · intro hprot hxy
      simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hxy
      rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have h00 : ((0 : Fin 2), (0 : Fin 2)) ∈ R := mem_protects_iff.mp hprot 0 (by simp [R])
        simp [R] at h00
      · have h11 : ((1 : Fin 2), (1 : Fin 2)) ∈ R := mem_protects_iff.mp hprot 1 (by simp [R])
        simp [R] at h11
    · intro hnxy z hzy
      fin_cases x <;> fin_cases y <;> fin_cases z <;> simp [R] at hzy hnxy ⊢
  · have h00 : ((0 : Fin 2), (0 : Fin 2)) ∈ R := huniv ▸ Set.mem_univ _
    simp [R] at h00

end ConsistentProtection

end Papers.arxiv_2605_01843
