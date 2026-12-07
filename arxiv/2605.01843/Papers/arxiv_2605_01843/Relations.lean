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

public import PaperLib.Logic.Modal.Correspondence

/-!
# Quadrangular Relations and Collusions

Formalization of Section 2 of Joinet and Olarte,
*Collusion Relations and their Applications to Balance Theory* (`arXiv:2605.01843`),
using Mathlib's `SetRel` and `PaperLib.Logic.Modal.Correspondence` (`SetRel.IsSerial`).

## Main declarations

- `Papers.arxiv_2605_01843.IsInitial`: zero indegree (source / initial) element of a relation.
- `Papers.arxiv_2605_01843.IsTotalRel`, `Papers.arxiv_2605_01843.IsSurjectiveRel`,
  `Papers.arxiv_2605_01843.IsAntitrans`: totality, surjectivity, and anti-transitivity.
- `Papers.arxiv_2605_01843.QuadrangularShape`, `Papers.arxiv_2605_01843.IsQuadrangularShape`,
  `Papers.arxiv_2605_01843.IsQuadrangular`: general quadrangular schema and its 8 canonical cases.
- `Papers.arxiv_2605_01843.IsConfluent`, `Papers.arxiv_2605_01843.IsCoConfluent`,
  `Papers.arxiv_2605_01843.IsCollusive`, `Papers.arxiv_2605_01843.IsQ4`,
  `Papers.arxiv_2605_01843.IsQ5`, `Papers.arxiv_2605_01843.IsQ6`,
  `Papers.arxiv_2605_01843.IsQ7`, `Papers.arxiv_2605_01843.IsQ8`: the eight quadrangular
  properties $Q_1$ through $Q_8$.
- `Papers.arxiv_2605_01843.QuadrangularShape.IsBipartite`: characterization showing that $Q_3$
  (collusiveness) is the unique quadrangular shape separating vertices into sources and targets.
- `Papers.arxiv_2605_01843.IsHeteroCollusive`, `Papers.arxiv_2605_01843.IsHeteroCollusion`,
  `Papers.arxiv_2605_01843.IsCollusion`: heterogeneous and homogeneous collusiveness and
  collusions, converse closure, equivalence characterization, and separation witnesses.

## Source correspondence

- `arxiv.tex`, Section 2:
  - Initial elements, totality, surjectivity, anti-transitivity: `IsInitial`, `IsTotalRel`,
    `IsSurjectiveRel`, `IsAntitrans` (reusing `SetRel.IsRefl`, `SetRel.IsIrrefl`,
    `SetRel.IsSymm`, `SetRel.IsTrans`, `SetRel.IsSerial`).
  - `\label{def:rel}` & `\label{fig:rel}`: `QuadrangularShape`, `IsQuadrangularShape`,
    `IsQuadrangular`, `IsConfluent` ($Q_1$), `IsCoConfluent` ($Q_2$), `IsCollusive` ($Q_3$),
    `IsQ4`–`IsQ8` ($Q_4$–$Q_8$), `isQuadrangularShape_iff_cases`,
    `QuadrangularShape.isBipartite_q3Shape`, `QuadrangularShape.isBipartite_canonical_iff`.
  - Heterogeneous collusions & `\label{def:collusion}`: `IsHeteroCollusive`,
    `IsHeteroCollusion`, `IsCollusion`, `isCollusion_iff_isHeteroCollusion`.
  - Converse closure and equivalence/symmetry properties referenced in Sections 1, 4, 5, 6:
    `IsCollusive.inv`, `IsCollusion.inv`, `isCollusive_iff_symm_and_trans_of_isRefl`,
    `isCollusion_iff_equivalence_of_isRefl`, `isConfluent_iff_isCollusive_of_isSymm`,
    `isCoConfluent_iff_isCollusive_of_isSymm`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_01843

open scoped SetRel

section BasicRelationalProperties

variable {X : Type*} {Y : Type*}

/-- An element $x \in X$ is a *source* or *initial* element for a binary relation $R$ on $X$
if its indegree is zero, i.e., $\forall y \in X,\ (y, x) \notin R$. -/
def IsInitial (R : SetRel X X) (x : X) : Prop :=
  ∀ y : X, (y, x) ∉ R

/-- Definitional expansion of `IsInitial`. -/
lemma isInitial_def (R : SetRel X X) (x : X) :
    IsInitial R x = ∀ y : X, (y, x) ∉ R :=
  rfl

/-- Unfolding characterization of `IsInitial`. -/
@[simp, grind =]
theorem isInitial_iff {R : SetRel X X} {x : X} :
    IsInitial R x ↔ ∀ y : X, (y, x) ∉ R :=
  Iff.rfl

/-- An element $x$ is initial for $R$ iff it does not belong to the codomain of $R$. -/
theorem isInitial_iff_notMem_cod {R : SetRel X X} {x : X} :
    IsInitial R x ↔ x ∉ R.cod := by
  simp [IsInitial, SetRel.mem_cod]

/-- A binary relation $R \subseteq X \times Y$ is *total* if every $x \in X$ has at least one
$R$-target $y \in Y$. -/
def IsTotalRel (R : SetRel X Y) : Prop :=
  ∀ x : X, ∃ y : Y, (x, y) ∈ R

/-- Definitional expansion of `IsTotalRel`. -/
lemma isTotalRel_def (R : SetRel X Y) :
    IsTotalRel R = ∀ x : X, ∃ y : Y, (x, y) ∈ R :=
  rfl

/-- Unfolding characterization of `IsTotalRel`. -/
@[simp, grind =]
theorem isTotalRel_iff {R : SetRel X Y} :
    IsTotalRel R ↔ ∀ x : X, ∃ y : Y, (x, y) ∈ R :=
  Iff.rfl

/-- A relation $R \subseteq X \times Y$ is total iff its domain equals `Set.univ`. -/
theorem isTotalRel_iff_dom_eq_univ {R : SetRel X Y} :
    IsTotalRel R ↔ R.dom = Set.univ := by
  simp [IsTotalRel, Set.eq_univ_iff_forall, SetRel.mem_dom]

/-- On a homogeneous relation `R : SetRel X X`, `IsTotalRel R` coincides with `R.IsSerial`. -/
theorem isTotalRel_iff_isSerial {R : SetRel X X} :
    IsTotalRel R ↔ R.IsSerial :=
  Iff.rfl

/-- Every reflexive relation is total (`IsTotalRel`). -/
theorem isTotalRel_of_isRefl (R : SetRel X X) [R.IsRefl] : IsTotalRel R :=
  SetRel.isSerial_of_isRefl R

/-- A binary relation $R \subseteq X \times Y$ is *surjective* if every $y \in Y$ has at least one
$R$-preimage $x \in X$. -/
def IsSurjectiveRel (R : SetRel X Y) : Prop :=
  ∀ y : Y, ∃ x : X, (x, y) ∈ R

/-- Definitional expansion of `IsSurjectiveRel`. -/
lemma isSurjectiveRel_def (R : SetRel X Y) :
    IsSurjectiveRel R = ∀ y : Y, ∃ x : X, (x, y) ∈ R :=
  rfl

/-- Unfolding characterization of `IsSurjectiveRel`. -/
@[simp, grind =]
theorem isSurjectiveRel_iff {R : SetRel X Y} :
    IsSurjectiveRel R ↔ ∀ y : Y, ∃ x : X, (x, y) ∈ R :=
  Iff.rfl

/-- A relation $R \subseteq X \times Y$ is surjective iff its codomain equals `Set.univ`. -/
theorem isSurjectiveRel_iff_cod_eq_univ {R : SetRel X Y} :
    IsSurjectiveRel R ↔ R.cod = Set.univ := by
  simp [IsSurjectiveRel, Set.eq_univ_iff_forall, SetRel.mem_cod]

/-- A homogeneous relation $R$ is surjective iff it has no initial elements. -/
theorem isSurjectiveRel_iff_forall_not_isInitial {R : SetRel X X} :
    IsSurjectiveRel R ↔ ∀ x : X, ¬ IsInitial R x := by
  simp [IsSurjectiveRel, IsInitial]

/-- Every reflexive relation is surjective. -/
theorem isSurjectiveRel_of_isRefl (R : SetRel X X) [R.IsRefl] : IsSurjectiveRel R :=
  fun x ↦ ⟨x, R.refl x⟩

/-- Every symmetric serial relation is surjective. -/
theorem isSurjectiveRel_of_isSerial_of_isSymm {R : SetRel X X} [R.IsSymm]
    (hser : R.IsSerial) : IsSurjectiveRel R := by
  intro y
  obtain ⟨x, hyx⟩ := hser y
  exact ⟨x, R.symm hyx⟩

/-- The converse relation $R^{-1}$ is total iff $R$ is surjective. -/
theorem isTotalRel_inv_iff_isSurjectiveRel {R : SetRel X Y} :
    IsTotalRel R.inv ↔ IsSurjectiveRel R := by
  simp [IsTotalRel, IsSurjectiveRel]

/-- The converse relation $R^{-1}$ is surjective iff $R$ is total. -/
theorem isSurjectiveRel_inv_iff_isTotalRel {R : SetRel X Y} :
    IsSurjectiveRel R.inv ↔ IsTotalRel R := by
  simp [IsTotalRel, IsSurjectiveRel]

/-- A homogeneous relation $R \subseteq X \times X$ is *anti-transitive* if whenever $(x, y) \in R$
and $(y, z) \in R$, we have $(x, z) \notin R$. -/
def IsAntitrans (R : SetRel X X) : Prop :=
  ∀ ⦃x y z : X⦄, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∉ R

/-- Definitional expansion of `IsAntitrans`. -/
lemma isAntitrans_def (R : SetRel X X) :
    IsAntitrans R = ∀ ⦃x y z : X⦄, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∉ R :=
  rfl

/-- Unfolding characterization of `IsAntitrans`. -/
@[simp, grind =]
theorem isAntitrans_iff {R : SetRel X X} :
    IsAntitrans R ↔ ∀ ⦃x y z : X⦄, (x, y) ∈ R → (y, z) ∈ R → (x, z) ∉ R :=
  Iff.rfl

/-- Every anti-transitive relation is irreflexive. -/
theorem IsAntitrans.isIrrefl {R : SetRel X X} (h : IsAntitrans R) : R.IsIrrefl :=
  ⟨fun _ hxx ↦ h hxx hxx hxx⟩

/-- Anti-transitivity is preserved by taking the converse relation. -/
theorem isAntitrans_inv_iff {R : SetRel X X} :
    IsAntitrans R.inv ↔ IsAntitrans R := by
  refine ⟨fun h x y z hxy hyz hxz ↦ h hyz hxy hxz, fun h x y z hxy hyz hxz ↦ h hyz hxy hxz⟩

end BasicRelationalProperties

section QuadrangularProperties

variable {X : Type*}

/-- Orientation of an atomic relation edge between two vertices in a quadrangular diagram. -/
inductive EdgeDir : Type
  | forward
  | backward
  deriving DecidableEq, Repr

/-- Flipping the direction of an atomic edge. -/
def EdgeDir.flip : EdgeDir → EdgeDir
  | .forward => .backward
  | .backward => .forward

@[simp]
lemma EdgeDir.flip_flip (d : EdgeDir) : d.flip.flip = d := by
  cases d <;> rfl

/-- Atomic relation predicate $A(a, b)$ corresponding to `EdgeDir`: either $(a, b) \in R$
(`forward`) or $(b, a) \in R$ (`backward`). -/
def orientedRel (R : SetRel X X) (d : EdgeDir) (a b : X) : Prop :=
  match d with
  | .forward => (a, b) ∈ R
  | .backward => (b, a) ∈ R

@[simp, grind =]
lemma orientedRel_forward {R : SetRel X X} {a b : X} :
    orientedRel R .forward a b ↔ (a, b) ∈ R :=
  Iff.rfl

@[simp, grind =]
lemma orientedRel_backward {R : SetRel X X} {a b : X} :
    orientedRel R .backward a b ↔ (b, a) ∈ R :=
  Iff.rfl

@[simp, grind =]
lemma orientedRel_flip {R : SetRel X X} {d : EdgeDir} {a b : X} :
    orientedRel R d.flip a b ↔ orientedRel R d b a := by
  cases d <;> rfl

@[simp, grind =]
lemma orientedRel_inv {R : SetRel X X} {d : EdgeDir} {a b : X} :
    orientedRel R.inv d a b ↔ orientedRel R d.flip a b := by
  cases d <;> simp [SetRel.mem_inv]

/-- Choice of orientations $(A_1(x, y), A_2(x, z), A_3(y, w), A_4(z, w))$ defining a quadrangular
relational schema. -/
structure QuadrangularShape : Type where
  /-- Direction of edge between vertices `x` and `y`. -/
  dir12 : EdgeDir
  /-- Direction of edge between vertices `x` and `z`. -/
  dir13 : EdgeDir
  /-- Direction of edge between vertices `y` and `w`. -/
  dir24 : EdgeDir
  /-- Direction of edge between vertices `z` and `w`. -/
  dir34 : EdgeDir
  deriving DecidableEq, Repr

/-- First-order quadrangular condition induced by a `QuadrangularShape` $s$ on a relation $R$:
$\forall x, y, z, w \in X,\ A_1(x, y) \land A_2(x, z) \land A_3(y, w) \to A_4(z, w)$. -/
def IsQuadrangularShape (s : QuadrangularShape) (R : SetRel X X) : Prop :=
  ∀ x y z w : X, orientedRel R s.dir12 x y → orientedRel R s.dir13 x z →
    orientedRel R s.dir24 y w → orientedRel R s.dir34 z w

/-- Definitional expansion of `IsQuadrangularShape`. -/
lemma isQuadrangularShape_def (s : QuadrangularShape) (R : SetRel X X) :
    IsQuadrangularShape s R =
      ∀ x y z w : X, orientedRel R s.dir12 x y → orientedRel R s.dir13 x z →
        orientedRel R s.dir24 y w → orientedRel R s.dir34 z w :=
  rfl

section QuadrangularUniverse
universe u

/-- A relational property $P$ (uniformly on any carrier $X$) is *quadrangular* if it coincides with
`IsQuadrangularShape s` for some `QuadrangularShape` $s$. -/
def IsQuadrangular (P : ∀ {X : Type u}, SetRel X X → Prop) : Prop :=
  ∃ s : QuadrangularShape, ∀ {X : Type u} (R : SetRel X X), P R ↔ IsQuadrangularShape s R

end QuadrangularUniverse

/-- Swapping `(x, y)` and `(z, w)` simultaneously flips `dir12` and `dir34` while exchanging
`dir13` and `dir24`, yielding an equivalent quadrangular property. -/
theorem isQuadrangularShape_swap_iff (s : QuadrangularShape) (R : SetRel X X) :
    IsQuadrangularShape s R ↔
      IsQuadrangularShape ⟨s.dir12.flip, s.dir24, s.dir13, s.dir34.flip⟩ R := by
  constructor
  · intro h x y z w h12 h13 h24
    exact orientedRel_flip.mpr (h y x w z (orientedRel_flip.mp h12) h24 h13)
  · intro h x y z w h12 h13 h24
    exact orientedRel_flip.mp (h y x w z (orientedRel_flip.mpr h12) h24 h13)

/-- The shape corresponding to $Q_1$ (confluence). -/
def q1Shape : QuadrangularShape := ⟨.forward, .forward, .forward, .forward⟩

/-- The shape corresponding to $Q_2$ (co-confluence / protection). -/
def q2Shape : QuadrangularShape := ⟨.forward, .backward, .backward, .forward⟩

/-- The shape corresponding to $Q_3$ (collusiveness). -/
def q3Shape : QuadrangularShape := ⟨.forward, .forward, .backward, .backward⟩

/-- The shape corresponding to $Q_4$. -/
def q4Shape : QuadrangularShape := ⟨.forward, .forward, .forward, .backward⟩

/-- The shape corresponding to $Q_5$. -/
def q5Shape : QuadrangularShape := ⟨.forward, .forward, .backward, .forward⟩

/-- The shape corresponding to $Q_6$. -/
def q6Shape : QuadrangularShape := ⟨.forward, .backward, .forward, .forward⟩

/-- The shape corresponding to $Q_7$. -/
def q7Shape : QuadrangularShape := ⟨.forward, .backward, .forward, .backward⟩

/-- The shape corresponding to $Q_8$. -/
def q8Shape : QuadrangularShape := ⟨.forward, .backward, .backward, .backward⟩

/-- $Q_1$ (*confluence*): $\forall x, y, z, w,\ (x, y) \in R \to (x, z) \in R \to (y, w) \in R
\to (z, w) \in R$. -/
def IsConfluent (R : SetRel X X) : Prop :=
  ∀ ⦃x y z w : X⦄, (x, y) ∈ R → (x, z) ∈ R → (y, w) ∈ R → (z, w) ∈ R

/-- Definitional expansion of `IsConfluent`. -/
lemma isConfluent_def (R : SetRel X X) :
    IsConfluent R = ∀ ⦃x y z w : X⦄, (x, y) ∈ R → (x, z) ∈ R → (y, w) ∈ R → (z, w) ∈ R :=
  rfl

/-- Unfolding characterization of `IsConfluent`. -/
@[simp, grind =]
theorem isConfluent_iff {R : SetRel X X} :
    IsConfluent R ↔ ∀ ⦃x y z w : X⦄, (x, y) ∈ R → (x, z) ∈ R → (y, w) ∈ R → (z, w) ∈ R :=
  Iff.rfl

/-- $Q_2$ (*co-confluence* or *protectiveness*): $\forall x, y, z, w,\ (x, y) \in R \to
(z, x) \in R \to (w, y) \in R \to (z, w) \in R$. -/
def IsCoConfluent (R : SetRel X X) : Prop :=
  ∀ ⦃x y z w : X⦄, (x, y) ∈ R → (z, x) ∈ R → (w, y) ∈ R → (z, w) ∈ R

/-- Definitional expansion of `IsCoConfluent`. -/
lemma isCoConfluent_def (R : SetRel X X) :
    IsCoConfluent R = ∀ ⦃x y z w : X⦄, (x, y) ∈ R → (z, x) ∈ R → (w, y) ∈ R → (z, w) ∈ R :=
  rfl

/-- Unfolding characterization of `IsCoConfluent`. -/
@[simp, grind =]
theorem isCoConfluent_iff {R : SetRel X X} :
    IsCoConfluent R ↔ ∀ ⦃x y z w : X⦄, (x, y) ∈ R → (z, x) ∈ R → (w, y) ∈ R → (z, w) ∈ R :=
  Iff.rfl

/-- $Q_3$ (*collusiveness*): $\forall x, y, z, w,\ (x, y) \in R \to (x, z) \in R \to
(w, y) \in R \to (w, z) \in R$. -/
def IsCollusive (R : SetRel X X) : Prop :=
  ∀ ⦃x y z w : X⦄, (x, y) ∈ R → (x, z) ∈ R → (w, y) ∈ R → (w, z) ∈ R

/-- Definitional expansion of `IsCollusive`. -/
lemma isCollusive_def (R : SetRel X X) :
    IsCollusive R = ∀ ⦃x y z w : X⦄, (x, y) ∈ R → (x, z) ∈ R → (w, y) ∈ R → (w, z) ∈ R :=
  rfl

/-- Unfolding characterization of `IsCollusive`. -/
@[simp, grind =]
theorem isCollusive_iff {R : SetRel X X} :
    IsCollusive R ↔ ∀ ⦃x y z w : X⦄, (x, y) ∈ R → (x, z) ∈ R → (w, y) ∈ R → (w, z) ∈ R :=
  Iff.rfl

/-- $Q_4$: $\forall x, y, z, w,\ (x, y) \in R \to (x, z) \in R \to (y, w) \in R \to
(w, z) \in R$. -/
def IsQ4 (R : SetRel X X) : Prop :=
  ∀ ⦃x y z w : X⦄, (x, y) ∈ R → (x, z) ∈ R → (y, w) ∈ R → (w, z) ∈ R

/-- Definitional expansion of `IsQ4`. -/
lemma isQ4_def (R : SetRel X X) :
    IsQ4 R = ∀ ⦃x y z w : X⦄, (x, y) ∈ R → (x, z) ∈ R → (y, w) ∈ R → (w, z) ∈ R :=
  rfl

/-- Unfolding characterization of `IsQ4`. -/
@[simp, grind =]
theorem isQ4_iff {R : SetRel X X} :
    IsQ4 R ↔ ∀ ⦃x y z w : X⦄, (x, y) ∈ R → (x, z) ∈ R → (y, w) ∈ R → (w, z) ∈ R :=
  Iff.rfl

/-- $Q_5$: $\forall x, y, z, w,\ (x, y) \in R \to (x, z) \in R \to (w, y) \in R \to
(z, w) \in R$. -/
def IsQ5 (R : SetRel X X) : Prop :=
  ∀ ⦃x y z w : X⦄, (x, y) ∈ R → (x, z) ∈ R → (w, y) ∈ R → (z, w) ∈ R

/-- Definitional expansion of `IsQ5`. -/
lemma isQ5_def (R : SetRel X X) :
    IsQ5 R = ∀ ⦃x y z w : X⦄, (x, y) ∈ R → (x, z) ∈ R → (w, y) ∈ R → (z, w) ∈ R :=
  rfl

/-- Unfolding characterization of `IsQ5`. -/
@[simp, grind =]
theorem isQ5_iff {R : SetRel X X} :
    IsQ5 R ↔ ∀ ⦃x y z w : X⦄, (x, y) ∈ R → (x, z) ∈ R → (w, y) ∈ R → (z, w) ∈ R :=
  Iff.rfl

/-- $Q_6$: $\forall x, y, z, w,\ (x, y) \in R \to (z, x) \in R \to (y, w) \in R \to
(z, w) \in R$. -/
def IsQ6 (R : SetRel X X) : Prop :=
  ∀ ⦃x y z w : X⦄, (x, y) ∈ R → (z, x) ∈ R → (y, w) ∈ R → (z, w) ∈ R

/-- Definitional expansion of `IsQ6`. -/
lemma isQ6_def (R : SetRel X X) :
    IsQ6 R = ∀ ⦃x y z w : X⦄, (x, y) ∈ R → (z, x) ∈ R → (y, w) ∈ R → (z, w) ∈ R :=
  rfl

/-- Unfolding characterization of `IsQ6`. -/
@[simp, grind =]
theorem isQ6_iff {R : SetRel X X} :
    IsQ6 R ↔ ∀ ⦃x y z w : X⦄, (x, y) ∈ R → (z, x) ∈ R → (y, w) ∈ R → (z, w) ∈ R :=
  Iff.rfl

/-- $Q_7$: $\forall x, y, z, w,\ (x, y) \in R \to (z, x) \in R \to (y, w) \in R \to
(w, z) \in R$. -/
def IsQ7 (R : SetRel X X) : Prop :=
  ∀ ⦃x y z w : X⦄, (x, y) ∈ R → (z, x) ∈ R → (y, w) ∈ R → (w, z) ∈ R

/-- Definitional expansion of `IsQ7`. -/
lemma isQ7_def (R : SetRel X X) :
    IsQ7 R = ∀ ⦃x y z w : X⦄, (x, y) ∈ R → (z, x) ∈ R → (y, w) ∈ R → (w, z) ∈ R :=
  rfl

/-- Unfolding characterization of `IsQ7`. -/
@[simp, grind =]
theorem isQ7_iff {R : SetRel X X} :
    IsQ7 R ↔ ∀ ⦃x y z w : X⦄, (x, y) ∈ R → (z, x) ∈ R → (y, w) ∈ R → (w, z) ∈ R :=
  Iff.rfl

/-- $Q_8$: $\forall x, y, z, w,\ (x, y) \in R \to (z, x) \in R \to (w, y) \in R \to
(w, z) \in R$. -/
def IsQ8 (R : SetRel X X) : Prop :=
  ∀ ⦃x y z w : X⦄, (x, y) ∈ R → (z, x) ∈ R → (w, y) ∈ R → (w, z) ∈ R

/-- Definitional expansion of `IsQ8`. -/
lemma isQ8_def (R : SetRel X X) :
    IsQ8 R = ∀ ⦃x y z w : X⦄, (x, y) ∈ R → (z, x) ∈ R → (w, y) ∈ R → (w, z) ∈ R :=
  rfl

/-- Unfolding characterization of `IsQ8`. -/
@[simp, grind =]
theorem isQ8_iff {R : SetRel X X} :
    IsQ8 R ↔ ∀ ⦃x y z w : X⦄, (x, y) ∈ R → (z, x) ∈ R → (w, y) ∈ R → (w, z) ∈ R :=
  Iff.rfl

/-- `IsConfluent` matches `q1Shape`. -/
theorem isConfluent_iff_shape (R : SetRel X X) :
    IsConfluent R ↔ IsQuadrangularShape q1Shape R :=
  Iff.rfl

/-- `IsCoConfluent` matches `q2Shape`. -/
theorem isCoConfluent_iff_shape (R : SetRel X X) :
    IsCoConfluent R ↔ IsQuadrangularShape q2Shape R :=
  Iff.rfl

/-- `IsCollusive` matches `q3Shape`. -/
theorem isCollusive_iff_shape (R : SetRel X X) :
    IsCollusive R ↔ IsQuadrangularShape q3Shape R :=
  Iff.rfl

/-- `IsQ4` matches `q4Shape`. -/
theorem isQ4_iff_shape (R : SetRel X X) :
    IsQ4 R ↔ IsQuadrangularShape q4Shape R :=
  Iff.rfl

/-- `IsQ5` matches `q5Shape`. -/
theorem isQ5_iff_shape (R : SetRel X X) :
    IsQ5 R ↔ IsQuadrangularShape q5Shape R :=
  Iff.rfl

/-- `IsQ6` matches `q6Shape`. -/
theorem isQ6_iff_shape (R : SetRel X X) :
    IsQ6 R ↔ IsQuadrangularShape q6Shape R :=
  Iff.rfl

/-- `IsQ7` matches `q7Shape`. -/
theorem isQ7_iff_shape (R : SetRel X X) :
    IsQ7 R ↔ IsQuadrangularShape q7Shape R :=
  Iff.rfl

/-- `IsQ8` matches `q8Shape`. -/
theorem isQ8_iff_shape (R : SetRel X X) :
    IsQ8 R ↔ IsQuadrangularShape q8Shape R :=
  Iff.rfl

/-- Confluence (`IsConfluent`) is a quadrangular property (`q1Shape`). -/
theorem isQuadrangular_isConfluent : IsQuadrangular @IsConfluent := ⟨q1Shape, fun _ ↦ Iff.rfl⟩
/-- Co-confluence (`IsCoConfluent`) is a quadrangular property (`q2Shape`). -/
theorem isQuadrangular_isCoConfluent : IsQuadrangular @IsCoConfluent := ⟨q2Shape, fun _ ↦ Iff.rfl⟩
/-- Collusiveness (`IsCollusive`) is a quadrangular property (`q3Shape`). -/
theorem isQuadrangular_isCollusive : IsQuadrangular @IsCollusive := ⟨q3Shape, fun _ ↦ Iff.rfl⟩
/-- Property $Q_4$ (`IsQ4`) is a quadrangular property (`q4Shape`). -/
theorem isQuadrangular_isQ4 : IsQuadrangular @IsQ4 := ⟨q4Shape, fun _ ↦ Iff.rfl⟩
/-- Property $Q_5$ (`IsQ5`) is a quadrangular property (`q5Shape`). -/
theorem isQuadrangular_isQ5 : IsQuadrangular @IsQ5 := ⟨q5Shape, fun _ ↦ Iff.rfl⟩
/-- Property $Q_6$ (`IsQ6`) is a quadrangular property (`q6Shape`). -/
theorem isQuadrangular_isQ6 : IsQuadrangular @IsQ6 := ⟨q6Shape, fun _ ↦ Iff.rfl⟩
/-- Property $Q_7$ (`IsQ7`) is a quadrangular property (`q7Shape`). -/
theorem isQuadrangular_isQ7 : IsQuadrangular @IsQ7 := ⟨q7Shape, fun _ ↦ Iff.rfl⟩
/-- Property $Q_8$ (`IsQ8`) is a quadrangular property (`q8Shape`). -/
theorem isQuadrangular_isQ8 : IsQuadrangular @IsQ8 := ⟨q8Shape, fun _ ↦ Iff.rfl⟩

section
universe u

/-- Every quadrangular shape reduces, up to variable renaming, to one of the eight canonical
properties $Q_1$ through $Q_8$. -/
theorem isQuadrangularShape_iff_cases (s : QuadrangularShape) :
    (∀ {X : Type u} (R : SetRel X X), IsQuadrangularShape s R ↔ IsConfluent R) ∨
    (∀ {X : Type u} (R : SetRel X X), IsQuadrangularShape s R ↔ IsCoConfluent R) ∨
    (∀ {X : Type u} (R : SetRel X X), IsQuadrangularShape s R ↔ IsCollusive R) ∨
    (∀ {X : Type u} (R : SetRel X X), IsQuadrangularShape s R ↔ IsQ4 R) ∨
    (∀ {X : Type u} (R : SetRel X X), IsQuadrangularShape s R ↔ IsQ5 R) ∨
    (∀ {X : Type u} (R : SetRel X X), IsQuadrangularShape s R ↔ IsQ6 R) ∨
    (∀ {X : Type u} (R : SetRel X X), IsQuadrangularShape s R ↔ IsQ7 R) ∨
    (∀ {X : Type u} (R : SetRel X X), IsQuadrangularShape s R ↔ IsQ8 R) := by
  rcases s with ⟨d12, d13, d24, d34⟩
  cases d12
  · cases d13 <;> cases d24 <;> cases d34
    · exact Or.inl (fun R ↦ Iff.rfl)
    · exact Or.inr (Or.inr (Or.inr (Or.inl (fun R ↦ Iff.rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fun R ↦ Iff.rfl)))))
    · exact Or.inr (Or.inr (Or.inl (fun R ↦ Iff.rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fun R ↦ Iff.rfl))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fun R ↦ Iff.rfl)))))))
    · exact Or.inr (Or.inl (fun R ↦ Iff.rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (fun R ↦ Iff.rfl)))))))
  · cases d13 <;> cases d24 <;> cases d34
    · exact Or.inr (Or.inr (Or.inr (Or.inl (fun R ↦
        isQuadrangularShape_swap_iff ⟨.backward, .forward, .forward, .forward⟩ R))))
    · exact Or.inl (fun R ↦
        isQuadrangularShape_swap_iff ⟨.backward, .forward, .forward, .backward⟩ R)
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fun R ↦
        isQuadrangularShape_swap_iff ⟨.backward, .forward, .backward, .forward⟩ R)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fun R ↦
        isQuadrangularShape_swap_iff ⟨.backward, .forward, .backward, .backward⟩ R))))))
    · exact Or.inr (Or.inr (Or.inl (fun R ↦
        isQuadrangularShape_swap_iff ⟨.backward, .backward, .forward, .forward⟩ R)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (fun R ↦
        isQuadrangularShape_swap_iff ⟨.backward, .backward, .forward, .backward⟩ R)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (fun R ↦
        isQuadrangularShape_swap_iff ⟨.backward, .backward, .backward, .forward⟩ R)))))))
    · exact Or.inr (Or.inl (fun R ↦
        isQuadrangularShape_swap_iff ⟨.backward, .backward, .backward, .backward⟩ R))

end

/-- A `QuadrangularShape` admits a source/target bipartition if its four vertices (`0 = x`, `1 = y`,
`2 = z`, `3 = w`) can be partitioned into pure sources (`false`) and pure targets (`true`) so that
every directed edge goes from `false` to `true`. -/
def QuadrangularShape.IsBipartite (s : QuadrangularShape) : Prop :=
  ∃ c : Fin 4 → Bool,
    (if s.dir12 = .forward then c 0 = false ∧ c 1 = true else c 1 = false ∧ c 0 = true) ∧
    (if s.dir13 = .forward then c 0 = false ∧ c 2 = true else c 2 = false ∧ c 0 = true) ∧
    (if s.dir24 = .forward then c 1 = false ∧ c 3 = true else c 3 = false ∧ c 1 = true) ∧
    (if s.dir34 = .forward then c 2 = false ∧ c 3 = true else c 3 = false ∧ c 2 = true)

/-- Collusiveness (`q3Shape`) admits a pure source/target bipartition: `{x, w}` act as sources and
`{y, z}` act as targets. -/
theorem QuadrangularShape.isBipartite_q3Shape : q3Shape.IsBipartite := by
  refine ⟨fun i ↦ match i with | 0 => false | 1 => true | 2 => true | 3 => false, ?_⟩
  simp [q3Shape]

/-- Among the eight canonical quadrangular shapes $Q_1$–$Q_8$, collusiveness ($Q_3$) is the unique
one whose directed diagram separates vertices into pure sources and pure targets. -/
theorem QuadrangularShape.isBipartite_canonical_iff (s : QuadrangularShape)
    (hs : s ∈ [q1Shape, q2Shape, q3Shape, q4Shape, q5Shape, q6Shape, q7Shape, q8Shape]) :
    s.IsBipartite ↔ s = q3Shape := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    simp only [QuadrangularShape.IsBipartite, q1Shape, q2Shape, q3Shape, q4Shape,
      q5Shape, q6Shape, q7Shape, q8Shape, ↓reduceIte, reduceCtorEq]
  · constructor
    · rintro ⟨c, ⟨_, h1t⟩, _, ⟨h1f, _⟩, _⟩; simp_all
    · intro h; cases h
  · constructor
    · rintro ⟨c, ⟨h0f, _⟩, ⟨_, h0t⟩, _⟩; simp_all
    · intro h; cases h
  · exact ⟨fun _ ↦ trivial, fun _ ↦ isBipartite_q3Shape⟩
  · constructor
    · rintro ⟨c, ⟨_, h1t⟩, _, ⟨h1f, _⟩, _⟩; simp_all
    · intro h; cases h
  · constructor
    · rintro ⟨c, _, ⟨_, h2t⟩, _, ⟨h2f, _⟩⟩; simp_all
    · intro h; cases h
  · constructor
    · rintro ⟨c, ⟨h0f, _⟩, ⟨_, h0t⟩, _⟩; simp_all
    · intro h; cases h
  · constructor
    · rintro ⟨c, ⟨h0f, _⟩, ⟨_, h0t⟩, _⟩; simp_all
    · intro h; cases h
  · constructor
    · rintro ⟨c, ⟨h0f, _⟩, ⟨_, h0t⟩, _⟩; simp_all
    · intro h; cases h

end QuadrangularProperties

section Collusions

variable {X : Type*} {Y : Type*}

/-- A heterogeneous binary relation $R \subseteq X \times Y$ is *collusive* if whenever $x, w \in X$
share a target $y \in Y$, every target $z \in Y$ of $x$ is also a target of $w$. -/
def IsHeteroCollusive (R : SetRel X Y) : Prop :=
  ∀ ⦃x w : X⦄ ⦃y z : Y⦄, (x, y) ∈ R → (x, z) ∈ R → (w, y) ∈ R → (w, z) ∈ R

/-- Definitional expansion of `IsHeteroCollusive`. -/
lemma isHeteroCollusive_def (R : SetRel X Y) :
    IsHeteroCollusive R =
      ∀ ⦃x w : X⦄ ⦃y z : Y⦄, (x, y) ∈ R → (x, z) ∈ R → (w, y) ∈ R → (w, z) ∈ R :=
  rfl

/-- Unfolding characterization of `IsHeteroCollusive`. -/
@[simp, grind =]
theorem isHeteroCollusive_iff {R : SetRel X Y} :
    IsHeteroCollusive R ↔
      ∀ ⦃x w : X⦄ ⦃y z : Y⦄, (x, y) ∈ R → (x, z) ∈ R → (w, y) ∈ R → (w, z) ∈ R :=
  Iff.rfl

/-- On a homogeneous relation `R : SetRel X X`, `IsCollusive R` coincides with
`IsHeteroCollusive R`. -/
theorem isCollusive_iff_isHeteroCollusive {R : SetRel X X} :
    IsCollusive R ↔ IsHeteroCollusive R :=
  ⟨fun h _ _ _ _ hxy hxz hwy ↦ h hxy hxz hwy, fun h _ _ _ _ hxy hxz hwy ↦ h hxy hxz hwy⟩

/-- A heterogeneous relation $R \subseteq X \times Y$ is a *heterogeneous collusion* if it is
heterogeneously collusive, total, and surjective. -/
def IsHeteroCollusion (R : SetRel X Y) : Prop :=
  IsHeteroCollusive R ∧ IsTotalRel R ∧ IsSurjectiveRel R

/-- Definitional expansion of `IsHeteroCollusion`. -/
lemma isHeteroCollusion_def (R : SetRel X Y) :
    IsHeteroCollusion R = (IsHeteroCollusive R ∧ IsTotalRel R ∧ IsSurjectiveRel R) :=
  rfl

/-- Unfolding characterization of `IsHeteroCollusion`. -/
@[simp, grind =]
theorem isHeteroCollusion_iff {R : SetRel X Y} :
    IsHeteroCollusion R ↔ IsHeteroCollusive R ∧ IsTotalRel R ∧ IsSurjectiveRel R :=
  Iff.rfl

/-- A homogeneous relation $R \subseteq X \times X$ is a *collusion* if it is collusive,
serial (total), and surjective. -/
def IsCollusion (R : SetRel X X) : Prop :=
  IsCollusive R ∧ R.IsSerial ∧ IsSurjectiveRel R

/-- Definitional expansion of `IsCollusion`. -/
lemma isCollusion_def (R : SetRel X X) :
    IsCollusion R = (IsCollusive R ∧ R.IsSerial ∧ IsSurjectiveRel R) :=
  rfl

/-- Unfolding characterization of `IsCollusion`. -/
@[simp, grind =]
theorem isCollusion_iff {R : SetRel X X} :
    IsCollusion R ↔ IsCollusive R ∧ R.IsSerial ∧ IsSurjectiveRel R :=
  Iff.rfl

/-- A homogeneous relation is a collusion iff it is a heterogeneous collusion on $X \times X$. -/
theorem isCollusion_iff_isHeteroCollusion {R : SetRel X X} :
    IsCollusion R ↔ IsHeteroCollusion R :=
  ⟨fun ⟨h1, h2⟩ ↦ ⟨isCollusive_iff_isHeteroCollusive.mp h1, h2⟩,
   fun ⟨h1, h2⟩ ↦ ⟨isCollusive_iff_isHeteroCollusive.mpr h1, h2⟩⟩

/-- Projection from `IsHeteroCollusion` to `IsHeteroCollusive`. -/
lemma IsHeteroCollusion.isHeteroCollusive {R : SetRel X Y} (h : IsHeteroCollusion R) :
    IsHeteroCollusive R :=
  h.1

/-- Projection from `IsHeteroCollusion` to `IsTotalRel`. -/
lemma IsHeteroCollusion.isTotalRel {R : SetRel X Y} (h : IsHeteroCollusion R) :
    IsTotalRel R :=
  h.2.1

/-- Projection from `IsHeteroCollusion` to `IsSurjectiveRel`. -/
lemma IsHeteroCollusion.isSurjectiveRel {R : SetRel X Y} (h : IsHeteroCollusion R) :
    IsSurjectiveRel R :=
  h.2.2

/-- Projection from `IsCollusion` to `IsCollusive`. -/
lemma IsCollusion.isCollusive {R : SetRel X X} (h : IsCollusion R) :
    IsCollusive R :=
  h.1

/-- Projection from `IsCollusion` to `SetRel.IsSerial`. -/
lemma IsCollusion.isSerial {R : SetRel X X} (h : IsCollusion R) :
    R.IsSerial :=
  h.2.1

/-- Projection from `IsCollusion` to `IsSurjectiveRel`. -/
lemma IsCollusion.isSurjectiveRel {R : SetRel X X} (h : IsCollusion R) :
    IsSurjectiveRel R :=
  h.2.2

end Collusions

section StructuralLemmas

variable {X : Type*} {Y : Type*}

/-- Converse of a heterogeneously collusive relation is heterogeneously collusive. -/
theorem IsHeteroCollusive.inv {R : SetRel X Y} (hR : IsHeteroCollusive R) :
    IsHeteroCollusive R.inv := by
  intro y z x w hyx hyw hzx
  exact hR (SetRel.mem_inv.mp hyx) (SetRel.mem_inv.mp hzx) (SetRel.mem_inv.mp hyw)

/-- A heterogeneous relation $R$ is collusive iff its converse $R^{-1}$ is collusive. -/
theorem isHeteroCollusive_inv_iff {R : SetRel X Y} :
    IsHeteroCollusive R.inv ↔ IsHeteroCollusive R :=
  ⟨fun h ↦ R.inv_inv ▸ h.inv, IsHeteroCollusive.inv⟩

/-- Converse of a heterogeneous collusion is a heterogeneous collusion. -/
theorem IsHeteroCollusion.inv {R : SetRel X Y} (hR : IsHeteroCollusion R) :
    IsHeteroCollusion R.inv :=
  ⟨hR.1.inv, isTotalRel_inv_iff_isSurjectiveRel.mpr hR.2.2,
    isSurjectiveRel_inv_iff_isTotalRel.mpr hR.2.1⟩

/-- A heterogeneous relation $R$ is a collusion iff its converse $R^{-1}$ is a collusion. -/
theorem isHeteroCollusion_inv_iff {R : SetRel X Y} :
    IsHeteroCollusion R.inv ↔ IsHeteroCollusion R :=
  ⟨fun h ↦ R.inv_inv ▸ h.inv, IsHeteroCollusion.inv⟩

/-- Converse of a collusive homogeneous relation is collusive. -/
theorem IsCollusive.inv {R : SetRel X X} (hR : IsCollusive R) : IsCollusive R.inv :=
  isCollusive_iff_isHeteroCollusive.mpr (isCollusive_iff_isHeteroCollusive.mp hR).inv

/-- A homogeneous relation $R$ is collusive iff its converse $R^{-1}$ is collusive. -/
theorem isCollusive_inv_iff {R : SetRel X X} :
    IsCollusive R.inv ↔ IsCollusive R :=
  ⟨fun h ↦ R.inv_inv ▸ h.inv, IsCollusive.inv⟩

/-- Converse of a collusion is a collusion. -/
theorem IsCollusion.inv {R : SetRel X X} (hR : IsCollusion R) : IsCollusion R.inv :=
  isCollusion_iff_isHeteroCollusion.mpr (isCollusion_iff_isHeteroCollusion.mp hR).inv

/-- A homogeneous relation $R$ is a collusion iff its converse $R^{-1}$ is a collusion. -/
theorem isCollusion_inv_iff {R : SetRel X X} :
    IsCollusion R.inv ↔ IsCollusion R :=
  ⟨fun h ↦ R.inv_inv ▸ h.inv, IsCollusion.inv⟩

/-- Relational composition characterization of collusiveness: $R \circ R^{-1} \circ R \subseteq R$.
-/
theorem isCollusive_iff_comp_inv_comp_subset {R : SetRel X X} :
    IsCollusive R ↔ R ○ R.inv ○ R ⊆ R := by
  constructor
  · rintro h ⟨w, z⟩ ⟨x, ⟨y, hwy, hyx⟩, hxz⟩
    exact h (SetRel.mem_inv.mp hyx) hxz hwy
  · intro h x y z w hxy hxz hwy
    exact h ⟨x, ⟨y, hwy, SetRel.mem_inv.mpr hxy⟩, hxz⟩

/-- Successor-set characterization of collusiveness: any two elements sharing a target have equal
successor sets. -/
theorem isCollusive_iff_succ_eq_of_inter_nonempty {R : SetRel X X} :
    IsCollusive R ↔ ∀ ⦃x w : X⦄, (R.succ x ∩ R.succ w).Nonempty → R.succ x = R.succ w := by
  constructor
  · intro h x w ⟨y, hxy, hwy⟩
    ext z
    simp only [SetRel.mem_succ_iff] at hxy hwy ⊢
    exact ⟨fun hxz ↦ h hxy hxz hwy, fun hwz ↦ h hwy hwz hxy⟩
  · intro h x y z w hxy hxz hwy
    have heq : R.succ x = R.succ w := h ⟨y, hxy, hwy⟩
    exact SetRel.mem_succ_iff.mp (heq ▸ SetRel.mem_succ_iff.mpr hxz)

/-- Under converse, $Q_1$ (confluence) corresponds to $Q_2$ (co-confluence). -/
theorem isConfluent_inv_iff_isCoConfluent {R : SetRel X X} :
    IsConfluent R.inv ↔ IsCoConfluent R := by
  constructor
  · intro h x y z w hxy hzx hwy
    exact SetRel.mem_inv.mp (h (SetRel.mem_inv.mpr hxy) (SetRel.mem_inv.mpr hwy)
      (SetRel.mem_inv.mpr hzx))
  · intro h x y z w hxy hxz hyw
    exact SetRel.mem_inv.mpr (h (SetRel.mem_inv.mp hxy) (SetRel.mem_inv.mp hyw)
      (SetRel.mem_inv.mp hxz))

/-- Under converse, $Q_2$ (co-confluence) corresponds to $Q_1$ (confluence). -/
theorem isCoConfluent_inv_iff_isConfluent {R : SetRel X X} :
    IsCoConfluent R.inv ↔ IsConfluent R := by
  rw [← isConfluent_inv_iff_isCoConfluent, SetRel.inv_inv]

/-- Converse of a co-confluent relation is confluent. -/
theorem IsCoConfluent.inv {R : SetRel X X} (hR : IsCoConfluent R) : IsConfluent R.inv :=
  isConfluent_inv_iff_isCoConfluent.mpr hR

/-- Converse of a confluent relation is co-confluent. -/
theorem IsConfluent.inv {R : SetRel X X} (hR : IsConfluent R) : IsCoConfluent R.inv :=
  isCoConfluent_inv_iff_isConfluent.mpr hR

/-- Under converse, $Q_8$ corresponds to $Q_4$. -/
theorem isQ8_inv_iff_isQ4 {R : SetRel X X} :
    IsQ8 R.inv ↔ IsQ4 R := by
  constructor
  · intro h x y z w hxy hxz hyw
    exact SetRel.mem_inv.mp (h (SetRel.mem_inv.mpr hxy) (SetRel.mem_inv.mpr hyw)
      (SetRel.mem_inv.mpr hxz))
  · intro h x y z w hxy hzx hwy
    exact SetRel.mem_inv.mpr (h (SetRel.mem_inv.mp hxy) (SetRel.mem_inv.mp hwy)
      (SetRel.mem_inv.mp hzx))

/-- Under converse, $Q_4$ corresponds to $Q_8$. -/
theorem isQ4_inv_iff_isQ8 {R : SetRel X X} :
    IsQ4 R.inv ↔ IsQ8 R := by
  rw [← isQ8_inv_iff_isQ4, SetRel.inv_inv]

/-- $Q_5$ is invariant under taking the converse relation. -/
theorem isQ5_inv_iff {R : SetRel X X} :
    IsQ5 R.inv ↔ IsQ5 R := by
  constructor
  · intro h x y z w hxy hxz hwy
    exact SetRel.mem_inv.mp (h (SetRel.mem_inv.mpr hxy) (SetRel.mem_inv.mpr hwy)
      (SetRel.mem_inv.mpr hxz))
  · intro h x y z w hxy hxz hwy
    exact SetRel.mem_inv.mpr (h (SetRel.mem_inv.mp hxy) (SetRel.mem_inv.mp hwy)
      (SetRel.mem_inv.mp hxz))

/-- $Q_6$ is invariant under taking the converse relation. -/
theorem isQ6_inv_iff {R : SetRel X X} :
    IsQ6 R.inv ↔ IsQ6 R := by
  constructor
  · intro h x y z w hxy hzx hyw
    exact SetRel.mem_inv.mp (h (SetRel.mem_inv.mpr hxy) (SetRel.mem_inv.mpr hyw)
      (SetRel.mem_inv.mpr hzx))
  · intro h x y z w hxy hzx hyw
    exact SetRel.mem_inv.mpr (h (SetRel.mem_inv.mp hxy) (SetRel.mem_inv.mp hyw)
      (SetRel.mem_inv.mp hzx))

/-- $Q_7$ is invariant under taking the converse relation. -/
theorem isQ7_inv_iff {R : SetRel X X} :
    IsQ7 R.inv ↔ IsQ7 R := by
  constructor
  · intro h x y z w hxy hzx hyw
    exact SetRel.mem_inv.mp (h (SetRel.mem_inv.mpr hxy) (SetRel.mem_inv.mpr hyw)
      (SetRel.mem_inv.mpr hzx))
  · intro h x y z w hxy hzx hyw
    exact SetRel.mem_inv.mpr (h (SetRel.mem_inv.mp hxy) (SetRel.mem_inv.mp hyw)
      (SetRel.mem_inv.mp hzx))

/-- Every symmetric relation satisfies `IsConfluent` iff it satisfies `IsCollusive`. -/
theorem isConfluent_iff_isCollusive_of_isSymm {R : SetRel X X} [R.IsSymm] :
    IsConfluent R ↔ IsCollusive R := by
  constructor
  · intro h x y z w hxy hxz hwy
    exact R.symm (h hxy hxz (R.symm hwy))
  · intro h x y z w hxy hxz hyw
    exact R.symm (h hxy hxz (R.symm hyw))

/-- Every symmetric relation satisfies `IsCoConfluent` iff it satisfies `IsCollusive`. -/
theorem isCoConfluent_iff_isCollusive_of_isSymm {R : SetRel X X} [R.IsSymm] :
    IsCoConfluent R ↔ IsCollusive R := by
  constructor
  · intro h x y z w hxy hxz hwy
    exact R.symm (h hxy (R.symm hxz) hwy)
  · intro h x y z w hxy hzx hwy
    exact R.symm (h hxy (R.symm hzx) hwy)

/-- For a symmetric relation, all eight quadrangular properties $Q_1$–$Q_8$ collapse to
collusiveness. -/
theorem quadrangular_collapse_of_isSymm {R : SetRel X X} [R.IsSymm] :
    (IsConfluent R ↔ IsCollusive R) ∧
    (IsCoConfluent R ↔ IsCollusive R) ∧
    (IsQ4 R ↔ IsCollusive R) ∧
    (IsQ5 R ↔ IsCollusive R) ∧
    (IsQ6 R ↔ IsCollusive R) ∧
    (IsQ7 R ↔ IsCollusive R) ∧
    (IsQ8 R ↔ IsCollusive R) := by
  refine ⟨isConfluent_iff_isCollusive_of_isSymm, isCoConfluent_iff_isCollusive_of_isSymm,
    ⟨fun h x y z w hxy hxz hwy ↦ h hxy hxz (R.symm hwy),
     fun h x y z w hxy hxz hyw ↦ h hxy hxz (R.symm hyw)⟩,
    ⟨fun h x y z w hxy hxz hwy ↦ R.symm (h hxy hxz hwy),
     fun h x y z w hxy hxz hwy ↦ R.symm (h hxy hxz hwy)⟩,
    ⟨fun h x y z w hxy hxz hwy ↦ R.symm (h hxy (R.symm hxz) (R.symm hwy)),
     fun h x y z w hxy hzx hyw ↦ R.symm (h hxy (R.symm hzx) (R.symm hyw))⟩,
    ⟨fun h x y z w hxy hxz hwy ↦ h hxy (R.symm hxz) (R.symm hwy),
     fun h x y z w hxy hzx hyw ↦ h hxy (R.symm hzx) (R.symm hyw)⟩,
    ⟨fun h x y z w hxy hxz hwy ↦ h hxy (R.symm hxz) hwy,
     fun h x y z w hxy hzx hwy ↦ h hxy (R.symm hzx) hwy⟩⟩

/-- Any reflexive collusive relation is symmetric. -/
theorem IsCollusive.isSymm_of_isRefl {R : SetRel X X} [R.IsRefl] (hR : IsCollusive R) :
    R.IsSymm :=
  ⟨fun x y hxy ↦ hR hxy (R.refl x) (R.refl y)⟩

/-- Any reflexive collusive relation is transitive. -/
theorem IsCollusive.isTrans_of_isRefl {R : SetRel X X} [R.IsRefl] (hR : IsCollusive R) :
    R.IsTrans :=
  ⟨fun _ y _ hxy hyz ↦ hR (R.refl y) hyz hxy⟩

/-- Any symmetric and transitive relation is collusive. -/
theorem isCollusive_of_isSymm_of_isTrans (R : SetRel X X) [R.IsSymm] [R.IsTrans] :
    IsCollusive R :=
  fun _ _ _ _ hxy hxz hwy ↦ R.trans hwy (R.trans (R.symm hxy) hxz)

/-- A reflexive relation is collusive iff it is both symmetric and transitive. -/
theorem isCollusive_iff_symm_and_trans_of_isRefl {R : SetRel X X} [R.IsRefl] :
    IsCollusive R ↔ R.IsSymm ∧ R.IsTrans :=
  ⟨fun h ↦ ⟨h.isSymm_of_isRefl, h.isTrans_of_isRefl⟩,
   fun ⟨hsymm, htrans⟩ ↦ @isCollusive_of_isSymm_of_isTrans X R hsymm htrans⟩

/-- Any reflexive collusive relation induces a Lean `Equivalence` relation. -/
theorem IsCollusive.equivalence_of_isRefl {R : SetRel X X} [R.IsRefl] (hR : IsCollusive R) :
    Equivalence (fun x y ↦ (x, y) ∈ R) :=
  ⟨R.refl, fun hxy ↦ hR.isSymm_of_isRefl.symm _ _ hxy,
    fun hxy hyz ↦ hR.isTrans_of_isRefl.trans _ _ _ hxy hyz⟩

/-- A reflexive relation is a collusion iff it is an equivalence relation. -/
theorem isCollusion_iff_equivalence_of_isRefl {R : SetRel X X} [R.IsRefl] :
    IsCollusion R ↔ Equivalence (fun x y ↦ (x, y) ∈ R) := by
  constructor
  · intro h
    exact h.1.equivalence_of_isRefl
  · intro heq
    have hsymm : R.IsSymm := ⟨fun _ _ h ↦ heq.symm h⟩
    have htrans : R.IsTrans := ⟨fun _ _ _ h1 h2 ↦ heq.trans h1 h2⟩
    exact ⟨isCollusive_of_isSymm_of_isTrans R,
      isTotalRel_of_isRefl R, isSurjectiveRel_of_isRefl R⟩

end StructuralLemmas

section BenchmarksAndWitnesses

/-- The directed 3-cycle on `Fin 3` is an irreflexive, non-symmetric collusion. -/
theorem exists_asymmetric_irrefl_collusion :
    ∃ (R : SetRel (Fin 3) (Fin 3)),
      IsCollusion R ∧ R.IsIrrefl ∧ ¬ R.IsSymm := by
  let R : SetRel (Fin 3) (Fin 3) := {p | p.2 = p.1 + 1}
  refine ⟨R, ⟨?_, ?_, ?_⟩, ⟨?_⟩, ?_⟩
  · intro x y z w hxy hxz hwy
    simp only [R, Set.mem_ofPred_eq] at hxy hxz hwy ⊢
    omega
  · intro x
    exact ⟨x + 1, rfl⟩
  · intro y
    exact ⟨y - 1, by simp [R]⟩
  · intro x hxx
    simp only [R, Set.mem_ofPred_eq] at hxx
    omega
  · intro hsymm
    have h01 : ((0 : Fin 3), (1 : Fin 3)) ∈ R := rfl
    have h10 : ((1 : Fin 3), (0 : Fin 3)) ∈ R := hsymm.symm _ _ h01
    simp only [R, Set.mem_ofPred_eq] at h10
    omega

/-- The complete bipartite graph $K_{2,2}$ on `Fin 4` is a symmetric, irreflexive, non-transitive
collusion. -/
theorem exists_symm_irrefl_nontrans_collusion :
    ∃ (R : SetRel (Fin 4) (Fin 4)),
      IsCollusion R ∧ R.IsSymm ∧ R.IsIrrefl ∧ ¬ R.IsTrans := by
  let R : SetRel (Fin 4) (Fin 4) := {p | p.1.val % 2 ≠ p.2.val % 2}
  refine ⟨R, ⟨?_, ?_, ?_⟩, ⟨?_⟩, ⟨?_⟩, ?_⟩
  · intro x y z w hxy hxz hwy
    simp only [R, Set.mem_ofPred_eq] at hxy hxz hwy ⊢
    omega
  · intro x
    refine ⟨⟨1 - x.val % 2, by omega⟩, ?_⟩
    simp only [R, Set.mem_ofPred_eq]
    omega
  · intro y
    refine ⟨⟨1 - y.val % 2, by omega⟩, ?_⟩
    simp only [R, Set.mem_ofPred_eq]
    omega
  · intro x y hxy
    simp only [R, Set.mem_ofPred_eq] at hxy ⊢
    omega
  · intro x hxx
    simp only [R, Set.mem_ofPred_eq] at hxx
    exact hxx rfl
  · intro htrans
    have h01 : ((0 : Fin 4), (1 : Fin 4)) ∈ R := by simp [R]
    have h12 : ((1 : Fin 4), (2 : Fin 4)) ∈ R := by simp [R]
    have h02 : ((0 : Fin 4), (2 : Fin 4)) ∈ R := htrans.trans _ _ _ h01 h12
    simp [R] at h02

/-- A collusive relation need not be total or surjective: a single directed edge on `Fin 2`. -/
theorem exists_collusive_not_collusion :
    ∃ (R : SetRel (Fin 2) (Fin 2)),
      IsCollusive R ∧ ¬ R.IsSerial ∧ ¬ IsSurjectiveRel R := by
  let R : SetRel (Fin 2) (Fin 2) := {((0 : Fin 2), (1 : Fin 2))}
  refine ⟨R, ?_, ?_, ?_⟩
  · intro x y z w hxy hxz hwy
    simp only [R, Set.mem_singleton_iff, Prod.mk.injEq] at hxy hxz hwy ⊢
    exact ⟨hwy.1, hxz.2⟩
  · intro hser
    obtain ⟨y, hy⟩ := hser 1
    simp [R] at hy
  · intro hsurj
    obtain ⟨x, hx⟩ := hsurj 0
    simp [R] at hx

/-- A nontrivial heterogeneous collusion between `Fin 2` and `Fin 3`. -/
theorem exists_heteroCollusion :
    ∃ (R : SetRel (Fin 2) (Fin 3)),
      IsHeteroCollusion R ∧ R ≠ Set.univ := by
  let R : SetRel (Fin 2) (Fin 3) := {p | (p.1 = 0 ∧ p.2 ≠ 2) ∨ (p.1 = 1 ∧ p.2 = 2)}
  refine ⟨R, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x w y z hxy hxz hwy
    simp only [R, Set.mem_ofPred_eq] at hxy hxz hwy ⊢
    rcases hxy with ⟨rfl, hy⟩ | ⟨rfl, rfl⟩
    · rcases hwy with ⟨rfl, -⟩ | ⟨rfl, rfl⟩
      · rcases hxz with ⟨-, hz⟩ | ⟨h, _⟩
        · exact Or.inl ⟨rfl, hz⟩
        · cases h
      · exact False.elim (hy rfl)
    · rcases hwy with ⟨rfl, hy⟩ | ⟨rfl, -⟩
      · exact False.elim (hy rfl)
      · rcases hxz with ⟨h, _⟩ | ⟨-, hz⟩
        · cases h
        · exact Or.inr ⟨rfl, hz⟩
  · intro x
    match x with
    | 0 => exact ⟨0, Or.inl ⟨rfl, by decide⟩⟩
    | 1 => exact ⟨2, Or.inr ⟨rfl, rfl⟩⟩
  · intro y
    match y with
    | 0 => exact ⟨0, Or.inl ⟨rfl, by decide⟩⟩
    | 1 => exact ⟨0, Or.inl ⟨rfl, by decide⟩⟩
    | 2 => exact ⟨1, Or.inr ⟨rfl, rfl⟩⟩
  · intro huniv
    have h : ((0 : Fin 2), (2 : Fin 3)) ∈ R := huniv ▸ Set.mem_univ _
    simp [R] at h

/-- A symmetric relation need not be collusive: the 3-path $0 - 1 - 2 - 3$ on `Fin 4`. -/
theorem exists_symm_not_collusive :
    ∃ (R : SetRel (Fin 4) (Fin 4)),
      R.IsSymm ∧ ¬ IsCollusive R := by
  let R : SetRel (Fin 4) (Fin 4) :=
    {((0 : Fin 4), (1 : Fin 4)), (1, 0), (1, 2), (2, 1), (2, 3), (3, 2)}
  refine ⟨R, ⟨?_⟩, ?_⟩
  · intro x y hxy
    simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hxy ⊢
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    all_goals simp
  · intro hcol
    have h12 : ((1 : Fin 4), (2 : Fin 4)) ∈ R := by simp [R]
    have h10 : ((1 : Fin 4), (0 : Fin 4)) ∈ R := by simp [R]
    have h32 : ((3 : Fin 4), (2 : Fin 4)) ∈ R := by simp [R]
    have h30 : ((3 : Fin 4), (0 : Fin 4)) ∈ R := hcol h12 h10 h32
    simp [R] at h30

/-- Separation of $Q_1$, $Q_2$, and $Q_3$ in the non-symmetric setting:
`{(0, 1), (0, 2), (2, 1), (2, 2)}` is collusive ($Q_3$) but neither confluent ($Q_1$) nor
co-confluent ($Q_2$). -/
theorem exists_collusive_not_confluent_not_coConfluent :
    ∃ (R : SetRel (Fin 3) (Fin 3)),
      IsCollusive R ∧ ¬ IsConfluent R ∧ ¬ IsCoConfluent R := by
  let R : SetRel (Fin 3) (Fin 3) := {((0 : Fin 3), (1 : Fin 3)), (0, 2), (2, 1), (2, 2)}
  refine ⟨R, ?_, ?_, ?_⟩
  · intro x y z w hxy hxz hwy
    simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hxy hxz hwy ⊢
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hxz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      rcases hwy with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp_all
  · intro hconf
    have h02 : ((0 : Fin 3), (2 : Fin 3)) ∈ R := by simp [R]
    have h01 : ((0 : Fin 3), (1 : Fin 3)) ∈ R := by simp [R]
    have h22 : ((2 : Fin 3), (2 : Fin 3)) ∈ R := by simp [R]
    have h12 : ((1 : Fin 3), (2 : Fin 3)) ∈ R := hconf h02 h01 h22
    simp [R] at h12
  · intro hcoconf
    have h21 : ((2 : Fin 3), (1 : Fin 3)) ∈ R := by simp [R]
    have h22 : ((2 : Fin 3), (2 : Fin 3)) ∈ R := by simp [R]
    have h01 : ((0 : Fin 3), (1 : Fin 3)) ∈ R := by simp [R]
    have h20 : ((2 : Fin 3), (0 : Fin 3)) ∈ R := hcoconf h21 h22 h01
    simp [R] at h20

/-- Separation of $Q_1$ from $Q_3$: `{(0, 1), (0, 2), (1, 2), (2, 2)}` is confluent ($Q_1$)
but not collusive ($Q_3$). -/
theorem exists_confluent_not_collusive :
    ∃ (R : SetRel (Fin 3) (Fin 3)),
      IsConfluent R ∧ ¬ IsCollusive R := by
  let R : SetRel (Fin 3) (Fin 3) := {((0 : Fin 3), (1 : Fin 3)), (0, 2), (1, 2), (2, 2)}
  refine ⟨R, ?_, ?_⟩
  · intro x y z w hxy hxz hyw
    simp only [R, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hxy hxz hyw ⊢
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hxz with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      rcases hyw with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp_all
  · intro hcol
    have h02 : ((0 : Fin 3), (2 : Fin 3)) ∈ R := by simp [R]
    have h01 : ((0 : Fin 3), (1 : Fin 3)) ∈ R := by simp [R]
    have h12 : ((1 : Fin 3), (2 : Fin 3)) ∈ R := by simp [R]
    have h11 : ((1 : Fin 3), (1 : Fin 3)) ∈ R := hcol h02 h01 h12
    simp [R] at h11

end BenchmarksAndWitnesses

end Papers.arxiv_2605_01843
