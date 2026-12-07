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
public import PaperLib.Combinatorics.SignedGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE
import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph

/-!
# Collusions and Balance Theory

Formalization of Sections 4.1 and 4.2
of Joinet and Olarte, *Collusion Relations and their Applications to Balance Theory*
(`arXiv:2605.01843`), developing signed frames, Harary's balance theorem, Davis's weak balance
theorem via `PaperLib.Combinatorics.SignedGraph.Basic`, the collusion characterizations of strong
and weak balance for collectively connected symmetric signed frames, and concrete triad/bipartite
witnesses.

## Main declarations

- `Papers.arxiv_2605_01843.SignedFrame`: signed frames $\langle X, R^+, R^- \rangle$ with
  symmetry (`IsSymm`), collective connectedness (`IsCollConnected`), and extension (`Extends`).
- `Papers.arxiv_2605_01843.SignedFrame.IsLocalBalanced`,
  `Papers.arxiv_2605_01843.SignedFrame.IsLocalWeakBalanced`: local balance and local weak balance
  properties on triads.
- `Papers.arxiv_2605_01843.SignedFrame.toSimpleGraph`,
  `Papers.arxiv_2605_01843.SignedFrame.walkNegCount`,
  `Papers.arxiv_2605_01843.SignedFrame.toSignedGraph`: underlying simple graph, negative-edge
  walk counter, and embedding into `SignedGraph X (Sym2 X)`.
- `Papers.arxiv_2605_01843.SignedFrame.isStronglyBalanced_iff_hasBiPartition`,
  `Papers.arxiv_2605_01843.SignedFrame.hasBiPartition_iff_hasEvenNegCycles`,
  `Papers.arxiv_2605_01843.SignedFrame.isStronglyBalanced_iff_hasEvenNegCycles`,
  `Papers.arxiv_2605_01843.SignedFrame.balance_tfae`: Harary's balance theorem on arbitrary sets.
- `Papers.arxiv_2605_01843.SignedFrame.isWeaklyBalanced_iff_hasClusterPartition`,
  `Papers.arxiv_2605_01843.SignedFrame.hasClusterPartition_iff_exists_indexed`,
  `Papers.arxiv_2605_01843.SignedFrame.hasClusterPartition_iff_hasNoSingleNegCycle`,
  `Papers.arxiv_2605_01843.SignedFrame.isWeaklyBalanced_iff_hasNoSingleNegCycle`,
  `Papers.arxiv_2605_01843.SignedFrame.weakBalance_tfae`: Davis's weak balance theorem via
  `SignedGraph.davis_isClusterable_iff`.
- `Papers.arxiv_2605_01843.SignedFrame.isLocalBalanced_iff_isCollusive_of_isCollConnected`,
  `Papers.arxiv_2605_01843.SignedFrame.isLocalBalanced_iff_isCollusion_of_isCollConnected`,
  `Papers.arxiv_2605_01843.SignedFrame.isLocalWeakBalanced_iff_isCollusive_of_isCollConnected`,
  `Papers.arxiv_2605_01843.SignedFrame.isLocalWeakBalanced_iff_isCollusion_of_isCollConnected`:
  collusion and collusiveness characterizations of strong and weak balance.
- `Papers.arxiv_2605_01843.fig2a`, `Papers.arxiv_2605_01843.fig2b`,
  `Papers.arxiv_2605_01843.fig2c`, `Papers.arxiv_2605_01843.fig2d`,
  `Papers.arxiv_2605_01843.k22Frame`, `Papers.arxiv_2605_01843.allPosFrame`: concrete triad
  configurations, $K_{2,2}$, and sharpness witness for `F.neg.Nonempty`.

## Source correspondence

- `arxiv.tex`, Section 4.1:
  - `\label{def:signed}`: `SignedFrame`, `SignedFrame.IsSymm`, `SignedFrame.IsCollConnected`,
    `SignedFrame.Extends`, `SignedFrame.neg_isIrrefl`.
  - `\label{fig:balance}`: `fig2a`, `fig2b`, `fig2c`, `fig2d` and their balance classifications.
  - `\label{def:local-balance}`: `SignedFrame.IsLocalBalanced`.
  - `\label{def:local-weak-balance}`: `SignedFrame.IsLocalWeakBalanced`,
    `SignedFrame.IsLocalBalanced.isLocalWeakBalanced`.
  - `\label{thm:balance}`: `SignedFrame.IsStronglyBalanced`, `SignedFrame.HasBiPartition`,
    `SignedFrame.HasEvenNegCycles`, `SignedFrame.isStronglyBalanced_iff_hasBiPartition`,
    `SignedFrame.hasBiPartition_iff_hasEvenNegCycles`,
    `SignedFrame.isStronglyBalanced_iff_hasEvenNegCycles`, `SignedFrame.balance_tfae`.
  - `\label{thm:weak}`: `SignedFrame.IsWeaklyBalanced`, `SignedFrame.HasClusterPartition`,
    `SignedFrame.hasClusterPartition_iff_exists_indexed`, `SignedFrame.HasNoSingleNegCycle`,
    `SignedFrame.isClusterable_toSignedGraph_iff`,
    `SignedFrame.hasNoSingleNegCycle_iff_forall_not_isWeaklyNegCircle`,
    `SignedFrame.hasClusterPartition_iff_hasNoSingleNegCycle`,
    `SignedFrame.isWeaklyBalanced_iff_hasNoSingleNegCycle`, `SignedFrame.weakBalance_tfae`.
- `arxiv.tex`, Section 4.2:
  - `SignedFrame.isStronglyBalanced_iff_isLocalBalanced_of_isCollConnected`,
    `SignedFrame.isWeaklyBalanced_iff_isLocalWeakBalanced_of_isCollConnected`.
  - `\label{th:new-balance-strong}`:
    `SignedFrame.isLocalBalanced_iff_isCollusive_of_isCollConnected`,
    `SignedFrame.isStronglyBalanced_iff_isCollusive_of_isCollConnected`.
  - Corollary (`arxiv.tex:1421`):
    `SignedFrame.isLocalBalanced_iff_isCollusion_of_isCollConnected`,
    `SignedFrame.isStronglyBalanced_iff_isCollusion_of_isCollConnected`.
  - `\label{th:new-weak-balance}`:
    `SignedFrame.isLocalWeakBalanced_iff_isCollusive_of_isCollConnected`,
    `SignedFrame.isWeaklyBalanced_iff_isCollusive_of_isCollConnected`.
  - Corollary (`arxiv.tex:1460`):
    `SignedFrame.isLocalWeakBalanced_iff_isCollusion_of_isCollConnected`,
    `SignedFrame.isWeaklyBalanced_iff_isCollusion_of_isCollConnected`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2605_01843

open scoped Graph SetRel Sym2

universe u

section SignedFrames

variable {X : Type u}

/-- A *signed frame* $\langle X, R^+, R^- \rangle$ consists of a carrier $X$, a reflexive and
symmetric positive relation `pos`, and a negative relation `neg` that is disjoint from `pos`. -/
@[ext]
structure SignedFrame (X : Type*) where
  /-- The positive (friendship / agreement) binary relation $R^+$. -/
  pos : SetRel X X
  /-- The negative (enmity / disagreement) binary relation $R^-$. -/
  neg : SetRel X X
  /-- Every agent agrees with itself: $R^+$ is reflexive. -/
  pos_refl : ∀ x : X, (x, x) ∈ pos
  /-- Positive agreement is symmetric. -/
  pos_symm : ∀ ⦃x y : X⦄, (x, y) ∈ pos → (y, x) ∈ pos
  /-- Positive and negative relations are non-overlapping. -/
  disjoint : ∀ ⦃x y : X⦄, (x, y) ∉ pos ∨ (x, y) ∉ neg

namespace SignedFrame

/-- The positive relation of a signed frame is reflexive (`SetRel.IsRefl`). -/
theorem pos_isRefl (F : SignedFrame X) : F.pos.IsRefl := ⟨F.pos_refl⟩

/-- The positive relation of a signed frame is symmetric (`SetRel.IsSymm`). -/
theorem pos_isSymm (F : SignedFrame X) : F.pos.IsSymm := ⟨F.pos_symm⟩

/-- The positive and negative relations of a signed frame are disjoint sets of pairs. -/
theorem disjoint_pos_neg (F : SignedFrame X) : Disjoint F.pos F.neg :=
  Set.disjoint_left.mpr fun ⟨x, y⟩ hpos hneg ↦ (F.disjoint (x := x) (y := y)).elim (· hpos) (· hneg)

/-- If $(x, y) \in F.\mathrm{pos}$, then $(x, y) \notin F.\mathrm{neg}$. -/
lemma notMem_neg_of_mem_pos (F : SignedFrame X) {x y : X} (h : (x, y) ∈ F.pos) :
    (x, y) ∉ F.neg :=
  (F.disjoint (x := x) (y := y)).resolve_left (not_not.mpr h)

/-- If $(x, y) \in F.\mathrm{neg}$, then $(x, y) \notin F.\mathrm{pos}$. -/
lemma notMem_pos_of_mem_neg (F : SignedFrame X) {x y : X} (h : (x, y) ∈ F.neg) :
    (x, y) ∉ F.pos :=
  (F.disjoint (x := x) (y := y)).resolve_right (not_not.mpr h)

/-- By reflexivity of `pos` and non-overlapping, the negative relation `neg` is irreflexive. -/
theorem neg_isIrrefl (F : SignedFrame X) : F.neg.IsIrrefl :=
  ⟨fun x hxx ↦ F.notMem_neg_of_mem_pos (F.pos_refl x) hxx⟩

/-- Distinctness of endpoints linked by `F.neg`. -/
lemma ne_of_mem_neg (F : SignedFrame X) {x y : X} (h : (x, y) ∈ F.neg) : x ≠ y := by
  rintro rfl; exact F.neg_isIrrefl.irrefl x h

/-- A signed frame $F$ is a *symmetric signed frame* (s.s.f.) if `F.neg` is symmetric. -/
def IsSymm (F : SignedFrame X) : Prop := F.neg.IsSymm

/-- Definitional expansion of `SignedFrame.IsSymm`. -/
lemma isSymm_def (F : SignedFrame X) : F.IsSymm = F.neg.IsSymm := rfl

/-- Unfolding characterization of `SignedFrame.IsSymm`. -/
@[simp, grind =]
theorem isSymm_iff {F : SignedFrame X} :
    F.IsSymm ↔ ∀ ⦃x y : X⦄, (x, y) ∈ F.neg → (y, x) ∈ F.neg :=
  ⟨fun h _ _ hxy ↦ h.symm _ _ hxy, fun h ↦ ⟨h⟩⟩

/-- Symmetry of `F.neg` derived from `F.IsSymm`. -/
lemma IsSymm.neg_symm {F : SignedFrame X} (hF : F.IsSymm) {x y : X} (h : (x, y) ∈ F.neg) :
    (y, x) ∈ F.neg :=
  hF.symm _ _ h

/-- Symmetry equivalence for `F.neg` under `F.IsSymm`. -/
lemma IsSymm.neg_comm {F : SignedFrame X} (hF : F.IsSymm) {x y : X} :
    (x, y) ∈ F.neg ↔ (y, x) ∈ F.neg :=
  ⟨hF.neg_symm, hF.neg_symm⟩

/-- A signed frame $F$ is *collectively connected* (c.c.) if every pair $(x, y)$ lies in
`F.pos` or `F.neg`. -/
def IsCollConnected (F : SignedFrame X) : Prop :=
  ∀ x y : X, (x, y) ∈ F.pos ∨ (x, y) ∈ F.neg

/-- Definitional expansion of `SignedFrame.IsCollConnected`. -/
lemma isCollConnected_def (F : SignedFrame X) :
    F.IsCollConnected = ∀ x y : X, (x, y) ∈ F.pos ∨ (x, y) ∈ F.neg := rfl

/-- Unfolding characterization of `SignedFrame.IsCollConnected`. -/
@[simp, grind =]
theorem isCollConnected_iff {F : SignedFrame X} :
    F.IsCollConnected ↔ ∀ x y : X, (x, y) ∈ F.pos ∨ (x, y) ∈ F.neg := Iff.rfl

/-- Every collectively connected signed frame is automatically symmetric (`IsSymm`). -/
theorem isSymm_of_isCollConnected (F : SignedFrame X) (hcc : F.IsCollConnected) : F.IsSymm := by
  refine isSymm_iff.mpr fun x y hxy ↦ ?_
  rcases hcc y x with hyx | hyx
  · exact False.elim (F.notMem_pos_of_mem_neg hxy (F.pos_symm hyx))
  · exact hyx

/-- In a collectively connected signed frame, `(x, y) ∉ F.pos` iff `(x, y) ∈ F.neg`. -/
lemma notMem_pos_iff_mem_neg_of_isCollConnected {F : SignedFrame X} (hcc : F.IsCollConnected)
    {x y : X} : (x, y) ∉ F.pos ↔ (x, y) ∈ F.neg :=
  ⟨fun h ↦ (hcc x y).resolve_left h, F.notMem_pos_of_mem_neg⟩

/-- In a collectively connected signed frame, `(x, y) ∉ F.neg` iff `(x, y) ∈ F.pos`. -/
lemma notMem_neg_iff_mem_pos_of_isCollConnected {F : SignedFrame X} (hcc : F.IsCollConnected)
    {x y : X} : (x, y) ∉ F.neg ↔ (x, y) ∈ F.pos :=
  ⟨fun h ↦ (hcc x y).resolve_right h, F.notMem_neg_of_mem_pos⟩

/-- A signed frame $F'$ extends $F$ (`F.Extends F'`) if `F.pos ⊆ F'.pos` and `F.neg ⊆ F'.neg`. -/
def Extends (F F' : SignedFrame X) : Prop := F.pos ⊆ F'.pos ∧ F.neg ⊆ F'.neg

/-- Definitional expansion of `SignedFrame.Extends`. -/
lemma extends_def (F F' : SignedFrame X) :
    F.Extends F' = (F.pos ⊆ F'.pos ∧ F.neg ⊆ F'.neg) := rfl

/-- Unfolding characterization of `SignedFrame.Extends`. -/
@[simp, grind =]
theorem extends_iff {F F' : SignedFrame X} :
    F.Extends F' ↔ F.pos ⊆ F'.pos ∧ F.neg ⊆ F'.neg := Iff.rfl

/-- Frame extension is reflexive. -/
theorem extends_refl (F : SignedFrame X) : F.Extends F := ⟨Set.Subset.rfl, Set.Subset.rfl⟩

/-- Frame extension is transitive. -/
theorem Extends.trans {F₁ F₂ F₃ : SignedFrame X} (h₁₂ : F₁.Extends F₂)
    (h₂₃ : F₂.Extends F₃) : F₁.Extends F₃ :=
  ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.trans h₂₃.2⟩

/-- Any extension of a collectively connected signed frame coincides with the original frame. -/
theorem eq_of_isCollConnected_of_extends {F F' : SignedFrame X} (hcc : F.IsCollConnected)
    (hext : F.Extends F') : F' = F := by
  ext ⟨x, y⟩
  · refine ⟨fun h ↦ (hcc x y).elim id fun hn ↦
      False.elim (F'.notMem_neg_of_mem_pos h (hext.2 hn)), fun h ↦ hext.1 h⟩
  · refine ⟨fun h ↦ (hcc x y).elim (fun hp ↦
      False.elim (F'.notMem_pos_of_mem_neg h (hext.1 hp))) id, fun h ↦ hext.2 h⟩

/-- Construct a collectively connected symmetric signed frame from an irreflexive symmetric negative
relation `neg` by taking `pos := negᶜ`. -/
def ofSymmNeg (neg : SetRel X X) (hirr : neg.IsIrrefl) (hsymm : neg.IsSymm) :
    SignedFrame X where
  pos := negᶜ
  neg := neg
  pos_refl x := hirr.irrefl x
  pos_symm _ _ hxy hyx := hxy (hsymm.symm _ _ hyx)
  disjoint x y := (em ((x, y) ∈ neg)).elim (fun h ↦ Or.inl (not_not.mpr h)) Or.inr

/-- Membership in the positive relation of `SignedFrame.ofSymmNeg`. -/
@[simp]
lemma ofSymmNeg_pos (neg : SetRel X X) (hirr : neg.IsIrrefl) (hsymm : neg.IsSymm) :
    (ofSymmNeg neg hirr hsymm).pos = negᶜ := rfl

/-- Membership in the negative relation of `SignedFrame.ofSymmNeg`. -/
@[simp]
lemma ofSymmNeg_neg (neg : SetRel X X) (hirr : neg.IsIrrefl) (hsymm : neg.IsSymm) :
    (ofSymmNeg neg hirr hsymm).neg = neg := rfl

/-- `SignedFrame.ofSymmNeg` is always symmetric (`IsSymm`). -/
theorem isSymm_ofSymmNeg (neg : SetRel X X) (hirr : neg.IsIrrefl) (hsymm : neg.IsSymm) :
    (ofSymmNeg neg hirr hsymm).IsSymm := hsymm

/-- `SignedFrame.ofSymmNeg` is always collectively connected (`IsCollConnected`). -/
theorem isCollConnected_ofSymmNeg (neg : SetRel X X) (hirr : neg.IsIrrefl) (hsymm : neg.IsSymm) :
    (ofSymmNeg neg hirr hsymm).IsCollConnected := fun x y ↦
  (em ((x, y) ∈ neg)).elim Or.inr Or.inl

end SignedFrame

end SignedFrames

section LocalBalance

variable {X : Type u}

namespace SignedFrame

/-- A signed frame $F$ has the *local balance* (or *strong balance*) property if for all
$x, y, z \in X$: (1) positive-positive or negative-negative steps yield a positive edge $(x, z)$,
and (2) mixed positive-negative steps yield a negative edge $(x, z)$. -/
def IsLocalBalanced (F : SignedFrame X) : Prop :=
  ∀ x y z : X,
    ((((x, y) ∈ F.pos ∧ (y, z) ∈ F.pos) ∨ ((x, y) ∈ F.neg ∧ (y, z) ∈ F.neg)) → (x, z) ∈ F.pos) ∧
    ((((x, y) ∈ F.pos ∧ (y, z) ∈ F.neg) ∨ ((x, y) ∈ F.neg ∧ (y, z) ∈ F.pos)) → (x, z) ∈ F.neg)

/-- Definitional expansion of `SignedFrame.IsLocalBalanced`. -/
lemma isLocalBalanced_def (F : SignedFrame X) :
    F.IsLocalBalanced = ∀ x y z : X,
      ((((x, y) ∈ F.pos ∧ (y, z) ∈ F.pos) ∨ ((x, y) ∈ F.neg ∧ (y, z) ∈ F.neg)) →
        (x, z) ∈ F.pos) ∧
      ((((x, y) ∈ F.pos ∧ (y, z) ∈ F.neg) ∨ ((x, y) ∈ F.neg ∧ (y, z) ∈ F.pos)) →
        (x, z) ∈ F.neg) := rfl

/-- Unfolding characterization of `SignedFrame.IsLocalBalanced`. -/
@[simp, grind =]
theorem isLocalBalanced_iff {F : SignedFrame X} :
    F.IsLocalBalanced ↔ ∀ x y z : X,
      ((((x, y) ∈ F.pos ∧ (y, z) ∈ F.pos) ∨ ((x, y) ∈ F.neg ∧ (y, z) ∈ F.neg)) →
        (x, z) ∈ F.pos) ∧
      ((((x, y) ∈ F.pos ∧ (y, z) ∈ F.neg) ∨ ((x, y) ∈ F.neg ∧ (y, z) ∈ F.pos)) →
        (x, z) ∈ F.neg) := Iff.rfl

/-- Positive-positive transitivity from local balance. -/
lemma IsLocalBalanced.pos_of_pos_pos {F : SignedFrame X} (h : F.IsLocalBalanced)
    {x y z : X} (hxy : (x, y) ∈ F.pos) (hyz : (y, z) ∈ F.pos) : (x, z) ∈ F.pos :=
  (h x y z).1 (Or.inl ⟨hxy, hyz⟩)

/-- Negative-negative cancellation into positive from local balance. -/
lemma IsLocalBalanced.pos_of_neg_neg {F : SignedFrame X} (h : F.IsLocalBalanced)
    {x y z : X} (hxy : (x, y) ∈ F.neg) (hyz : (y, z) ∈ F.neg) : (x, z) ∈ F.pos :=
  (h x y z).1 (Or.inr ⟨hxy, hyz⟩)

/-- Positive-then-negative composition from local balance. -/
lemma IsLocalBalanced.neg_of_pos_neg {F : SignedFrame X} (h : F.IsLocalBalanced)
    {x y z : X} (hxy : (x, y) ∈ F.pos) (hyz : (y, z) ∈ F.neg) : (x, z) ∈ F.neg :=
  (h x y z).2 (Or.inl ⟨hxy, hyz⟩)

/-- Negative-then-positive composition from local balance. -/
lemma IsLocalBalanced.neg_of_neg_pos {F : SignedFrame X} (h : F.IsLocalBalanced)
    {x y z : X} (hxy : (x, y) ∈ F.neg) (hyz : (y, z) ∈ F.pos) : (x, z) ∈ F.neg :=
  (h x y z).2 (Or.inr ⟨hxy, hyz⟩)

/-- A signed frame $F$ has the *local weak balance* property if for all $x, y, z \in X$:
(1) positive-positive steps yield a positive edge $(x, z)$, and (2) mixed positive-negative steps
yield a negative edge $(x, z)$. -/
def IsLocalWeakBalanced (F : SignedFrame X) : Prop :=
  ∀ x y z : X,
    (((x, y) ∈ F.pos ∧ (y, z) ∈ F.pos) → (x, z) ∈ F.pos) ∧
    ((((x, y) ∈ F.pos ∧ (y, z) ∈ F.neg) ∨ ((x, y) ∈ F.neg ∧ (y, z) ∈ F.pos)) → (x, z) ∈ F.neg)

/-- Definitional expansion of `SignedFrame.IsLocalWeakBalanced`. -/
lemma isLocalWeakBalanced_def (F : SignedFrame X) :
    F.IsLocalWeakBalanced = ∀ x y z : X,
      (((x, y) ∈ F.pos ∧ (y, z) ∈ F.pos) → (x, z) ∈ F.pos) ∧
      ((((x, y) ∈ F.pos ∧ (y, z) ∈ F.neg) ∨ ((x, y) ∈ F.neg ∧ (y, z) ∈ F.pos)) →
        (x, z) ∈ F.neg) := rfl

/-- Unfolding characterization of `SignedFrame.IsLocalWeakBalanced`. -/
@[simp, grind =]
theorem isLocalWeakBalanced_iff {F : SignedFrame X} :
    F.IsLocalWeakBalanced ↔ ∀ x y z : X,
      (((x, y) ∈ F.pos ∧ (y, z) ∈ F.pos) → (x, z) ∈ F.pos) ∧
      ((((x, y) ∈ F.pos ∧ (y, z) ∈ F.neg) ∨ ((x, y) ∈ F.neg ∧ (y, z) ∈ F.pos)) →
        (x, z) ∈ F.neg) := Iff.rfl

/-- Positive transitivity from local weak balance. -/
lemma IsLocalWeakBalanced.pos_of_pos_pos {F : SignedFrame X} (h : F.IsLocalWeakBalanced)
    {x y z : X} (hxy : (x, y) ∈ F.pos) (hyz : (y, z) ∈ F.pos) : (x, z) ∈ F.pos :=
  (h x y z).1 ⟨hxy, hyz⟩

/-- Positive-then-negative composition from local weak balance. -/
lemma IsLocalWeakBalanced.neg_of_pos_neg {F : SignedFrame X} (h : F.IsLocalWeakBalanced)
    {x y z : X} (hxy : (x, y) ∈ F.pos) (hyz : (y, z) ∈ F.neg) : (x, z) ∈ F.neg :=
  (h x y z).2 (Or.inl ⟨hxy, hyz⟩)

/-- Negative-then-positive composition from local weak balance. -/
lemma IsLocalWeakBalanced.neg_of_neg_pos {F : SignedFrame X} (h : F.IsLocalWeakBalanced)
    {x y z : X} (hxy : (x, y) ∈ F.neg) (hyz : (y, z) ∈ F.pos) : (x, z) ∈ F.neg :=
  (h x y z).2 (Or.inr ⟨hxy, hyz⟩)

/-- Under local weak balance, `F.pos` is transitive (`SetRel.IsTrans`). -/
theorem IsLocalWeakBalanced.pos_isTrans {F : SignedFrame X} (h : F.IsLocalWeakBalanced) :
    F.pos.IsTrans :=
  ⟨fun _ _ _ hxy hyz ↦ h.pos_of_pos_pos hxy hyz⟩

/-- Every locally balanced signed frame is locally weakly balanced. -/
theorem IsLocalBalanced.isLocalWeakBalanced {F : SignedFrame X} (h : F.IsLocalBalanced) :
    F.IsLocalWeakBalanced := fun x y z ↦
  ⟨fun hp ↦ h.pos_of_pos_pos hp.1 hp.2, (h x y z).2⟩

end SignedFrame

end LocalBalance

section SimpleGraphAndWalkNegCount

variable {X : Type u}

namespace SignedFrame

/-- The underlying undirected simple graph of a symmetric signed frame $F$: distinct vertices
`x ≠ y` are adjacent iff `(x, y) ∈ F.pos` or `(x, y) ∈ F.neg`. -/
def toSimpleGraph (F : SignedFrame X) (hF : F.IsSymm) : SimpleGraph X where
  Adj x y := x ≠ y ∧ ((x, y) ∈ F.pos ∨ (x, y) ∈ F.neg)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.imp (fun hp ↦ F.pos_symm hp) (fun hn ↦ hF.neg_symm hn)⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `SignedFrame.toSimpleGraph`. -/
@[simp, grind =]
theorem toSimpleGraph_adj_iff (F : SignedFrame X) (hF : F.IsSymm) {x y : X} :
    (F.toSimpleGraph hF).Adj x y ↔ x ≠ y ∧ ((x, y) ∈ F.pos ∨ (x, y) ∈ F.neg) := Iff.rfl

/-- An adjacent pair in `F.toSimpleGraph hF` with `(x, y) ∉ F.neg` belongs to `F.pos`. -/
lemma mem_pos_of_adj_of_notMem_neg {F : SignedFrame X} {hF : F.IsSymm} {x y : X}
    (hadj : (F.toSimpleGraph hF).Adj x y) (hnot : (x, y) ∉ F.neg) : (x, y) ∈ F.pos :=
  hadj.2.resolve_right hnot

/-- Number of negative edges traversed along a walk in `F.toSimpleGraph hF`. -/
noncomputable def walkNegCount (F : SignedFrame X) (hF : F.IsSymm) :
    ∀ {u v : X}, (F.toSimpleGraph hF).Walk u v → ℕ
  | _, _, .nil => 0
  | u, _, .cons (v := w) _ p =>
      (@ite _ ((u, w) ∈ F.neg) (Classical.propDecidable _) 1 0) + F.walkNegCount hF p

/-- `walkNegCount` on a trivial walk is `0`. -/
@[simp]
theorem walkNegCount_nil (F : SignedFrame X) (hF : F.IsSymm) (u : X) :
    F.walkNegCount hF (.nil : (F.toSimpleGraph hF).Walk u u) = 0 := rfl

/-- `walkNegCount` on a `cons` walk adds `1` if the first step is in `F.neg` and `0` otherwise. -/
theorem walkNegCount_cons (F : SignedFrame X) (hF : F.IsSymm) {u w v : X}
    (h : (F.toSimpleGraph hF).Adj u w) (p : (F.toSimpleGraph hF).Walk w v) :
    F.walkNegCount hF (.cons h p) =
      (@ite _ ((u, w) ∈ F.neg) (Classical.propDecidable _) 1 0) + F.walkNegCount hF p := rfl

/-- `walkNegCount` step formula when `(u, w) ∈ F.neg`. -/
theorem walkNegCount_cons_of_mem_neg (F : SignedFrame X) (hF : F.IsSymm) {u w v : X}
    (h : (F.toSimpleGraph hF).Adj u w) (p : (F.toSimpleGraph hF).Walk w v)
    (hneg : (u, w) ∈ F.neg) :
    F.walkNegCount hF (.cons h p) = 1 + F.walkNegCount hF p := by
  rw [walkNegCount_cons]; split_ifs; rfl

/-- `walkNegCount` step formula when `(u, w) ∉ F.neg`. -/
theorem walkNegCount_cons_of_notMem_neg (F : SignedFrame X) (hF : F.IsSymm) {u w v : X}
    (h : (F.toSimpleGraph hF).Adj u w) (p : (F.toSimpleGraph hF).Walk w v)
    (hnot : (u, w) ∉ F.neg) :
    F.walkNegCount hF (.cons h p) = F.walkNegCount hF p := by
  rw [walkNegCount_cons]; split_ifs; exact Nat.zero_add _

/-- `walkNegCount` step formula when `(u, w) ∈ F.pos`. -/
theorem walkNegCount_cons_of_mem_pos (F : SignedFrame X) (hF : F.IsSymm) {u w v : X}
    (h : (F.toSimpleGraph hF).Adj u w) (p : (F.toSimpleGraph hF).Walk w v)
    (hpos : (u, w) ∈ F.pos) :
    F.walkNegCount hF (.cons h p) = F.walkNegCount hF p :=
  F.walkNegCount_cons_of_notMem_neg hF h p (F.notMem_neg_of_mem_pos hpos)

/-- Copying endpoints does not change `walkNegCount`. -/
@[simp]
theorem walkNegCount_copy (F : SignedFrame X) (hF : F.IsSymm) {u v u' v' : X}
    (p : (F.toSimpleGraph hF).Walk u v) (hu : u = u') (hv : v = v') :
    F.walkNegCount hF (p.copy hu hv) = F.walkNegCount hF p := by
  subst hu hv; rfl

/-- `walkNegCount` is additive under walk concatenation. -/
@[simp]
theorem walkNegCount_append (F : SignedFrame X) (hF : F.IsSymm) {u v w : X}
    (p : (F.toSimpleGraph hF).Walk u v) (q : (F.toSimpleGraph hF).Walk v w) :
    F.walkNegCount hF (p.append q) = F.walkNegCount hF p + F.walkNegCount hF q := by
  induction p with
  | nil => simp
  | cons h p ih => simp only [SimpleGraph.Walk.cons_append, walkNegCount_cons, ih, Nat.add_assoc]

/-- `walkNegCount` of `p.concat hadj`. -/
theorem walkNegCount_concat (F : SignedFrame X) (hF : F.IsSymm) {u v w : X}
    (p : (F.toSimpleGraph hF).Walk u v) (hadj : (F.toSimpleGraph hF).Adj v w) :
    F.walkNegCount hF (p.concat hadj) =
      F.walkNegCount hF p + @ite _ ((v, w) ∈ F.neg) (Classical.propDecidable _) 1 0 := by
  rw [SimpleGraph.Walk.concat_eq_append, walkNegCount_append, walkNegCount_cons, walkNegCount_nil,
    Nat.add_zero]

/-- Reversing a walk preserves `walkNegCount` by symmetry of `F.neg`. -/
@[simp]
theorem walkNegCount_reverse (F : SignedFrame X) (hF : F.IsSymm) {u v : X}
    (p : (F.toSimpleGraph hF).Walk u v) :
    F.walkNegCount hF p.reverse = F.walkNegCount hF p := by
  induction p with
  | nil => rfl
  | @cons x y z h q ih =>
    rw [SimpleGraph.Walk.reverse_cons, walkNegCount_append, ih, walkNegCount_cons,
      walkNegCount_cons, walkNegCount_nil, Nat.add_zero]
    have hcomm := hF.neg_comm (x := x) (y := y)
    split_ifs <;> simp_all [Nat.add_comm]

/-- The `SignedGraph X (Sym2 X)` associated to a symmetric signed frame $F$: its multigraph is
`Graph.ofSimpleGraph (F.toSimpleGraph hF)` and each unordered pair `s(x, y)` receives sign `.neg`
iff `(x, y) ∈ F.neg`. -/
noncomputable def toSignedGraph (F : SignedFrame X) (hF : F.IsSymm) :
    SignedGraph X (Sym2 X) where
  graph := Graph.ofSimpleGraph (F.toSimpleGraph hF)
  sign := Sym2.lift
    ⟨fun x y ↦ @ite _ ((x, y) ∈ F.neg) (Classical.propDecidable _) Graph.Sign.neg .pos,
      fun x y ↦ by classical simp [hF.neg_comm]⟩

/-- The underlying multigraph of `F.toSignedGraph hF` is `Graph.ofSimpleGraph (F.toSimpleGraph hF)`.
-/
@[simp]
theorem graph_toSignedGraph (F : SignedFrame X) (hF : F.IsSymm) :
    (F.toSignedGraph hF).graph = Graph.ofSimpleGraph (F.toSimpleGraph hF) := rfl

/-- Every element of `X` is an actual vertex of `(F.toSignedGraph hF).graph`. -/
theorem vertexSet_toSignedGraph (F : SignedFrame X) (hF : F.IsSymm) :
    V((F.toSignedGraph hF).graph) = Set.univ := rfl

/-- Value of `(F.toSignedGraph hF).sign` on an unordered pair `s(x, y)`. -/
@[simp]
theorem toSignedGraph_sign_mk (F : SignedFrame X) (hF : F.IsSymm) (x y : X) :
    (F.toSignedGraph hF).sign s(x, y) =
      @ite _ ((x, y) ∈ F.neg) (Classical.propDecidable _) Graph.Sign.neg .pos := rfl

/-- `(F.toSignedGraph hF).sign s(x, y) = .neg` iff `(x, y) ∈ F.neg`. -/
theorem toSignedGraph_sign_eq_neg_iff (F : SignedFrame X) (hF : F.IsSymm) (x y : X) :
    (F.toSignedGraph hF).sign s(x, y) = .neg ↔ (x, y) ∈ F.neg := by
  classical simp [toSignedGraph]

/-- `(F.toSignedGraph hF).sign s(x, y) = .pos` iff `(x, y) ∉ F.neg`. -/
theorem toSignedGraph_sign_eq_pos_iff (F : SignedFrame X) (hF : F.IsSymm) (x y : X) :
    (F.toSignedGraph hF).sign s(x, y) = .pos ↔ (x, y) ∉ F.neg := by
  classical simp [toSignedGraph]

/-- Link characterization in `(F.toSignedGraph hF).graph`. -/
theorem toSignedGraph_isLink_iff (F : SignedFrame X) (hF : F.IsSymm)
    {e : Sym2 X} {x y : X} :
    (F.toSignedGraph hF).graph.IsLink e x y ↔
      e = s(x, y) ∧ (F.toSimpleGraph hF).Adj x y := by
  rw [graph_toSignedGraph, Graph.ofSimpleGraph_isLink]
  constructor
  · rintro ⟨rfl, hmem⟩; exact ⟨rfl, by simpa using hmem⟩
  · rintro ⟨rfl, hadj⟩; exact ⟨rfl, by simpa using hadj⟩

/-- `F.walkNegCount hF p` counts the edges `e` in `p.edges` assigned sign `.neg` in
`F.toSignedGraph hF`. -/
theorem walkNegCount_eq_countP_edges (F : SignedFrame X) (hF : F.IsSymm) {u v : X}
    (p : (F.toSimpleGraph hF).Walk u v) :
    F.walkNegCount hF p =
      p.edges.countP (fun e ↦ (F.toSignedGraph hF).sign e == Graph.Sign.neg) := by
  classical
  induction p with
  | nil => simp
  | @cons x y z h q ih =>
    rw [walkNegCount_cons, SimpleGraph.Walk.edges_cons, List.countP_cons, ih]
    by_cases hneg : (x, y) ∈ F.neg
    · have hsign : ((F.toSignedGraph hF).sign s(x, y) == Graph.Sign.neg) = true := by simp [hneg]
      rw [hsign]; split_ifs <;> simp_all [Nat.add_comm]
    · have hsign : ((F.toSignedGraph hF).sign s(x, y) == Graph.Sign.neg) = false := by simp [hneg]
      rw [hsign]; split_ifs <;> simp_all

end SignedFrame

end SimpleGraphAndWalkNegCount

section HararyBalanceTheorem

variable {X : Type u}

namespace SignedFrame

/-- A signed frame $F$ is *strongly balanced* (balanced) if it extends to a collectively connected,
symmetric signed frame $F'$ satisfying the local balance property. -/
def IsStronglyBalanced (F : SignedFrame X) : Prop :=
  ∃ F' : SignedFrame X,
    F'.IsSymm ∧ F'.IsCollConnected ∧ F.pos ⊆ F'.pos ∧ F.neg ⊆ F'.neg ∧ F'.IsLocalBalanced

/-- Definitional expansion of `SignedFrame.IsStronglyBalanced`. -/
lemma isStronglyBalanced_def (F : SignedFrame X) :
    F.IsStronglyBalanced = (∃ F' : SignedFrame X, F'.IsSymm ∧ F'.IsCollConnected ∧
      F.pos ⊆ F'.pos ∧ F.neg ⊆ F'.neg ∧ F'.IsLocalBalanced) := rfl

/-- Unfolding characterization of `SignedFrame.IsStronglyBalanced`. -/
@[simp, grind =]
theorem isStronglyBalanced_iff {F : SignedFrame X} :
    F.IsStronglyBalanced ↔ ∃ F' : SignedFrame X, F'.IsSymm ∧ F'.IsCollConnected ∧
      F.pos ⊆ F'.pos ∧ F.neg ⊆ F'.neg ∧ F'.IsLocalBalanced := Iff.rfl

/-- Extension characterization of `SignedFrame.IsStronglyBalanced`. -/
theorem isStronglyBalanced_iff_extends {F : SignedFrame X} :
    F.IsStronglyBalanced ↔
      ∃ F' : SignedFrame X, F'.IsSymm ∧ F'.IsCollConnected ∧ F.Extends F' ∧ F'.IsLocalBalanced :=
  ⟨fun ⟨F', hs, hc, hp, hn, hl⟩ ↦ ⟨F', hs, hc, ⟨hp, hn⟩, hl⟩,
   fun ⟨F', hs, hc, he, hl⟩ ↦ ⟨F', hs, hc, he.1, he.2, hl⟩⟩

/-- A signed frame $F$ *admits a bipartition* (`HasBiPartition`) if `X` can be partitioned into
disjoint sets `S₁, S₂` (allowing either side to be empty when `F.neg = ∅` or `Subsingleton X`) such
that every positive edge joins two vertices in the same part and every negative edge joins vertices
in opposite parts. -/
def HasBiPartition (F : SignedFrame X) : Prop :=
  ∃ S₁ S₂ : Set X, S₁ ∪ S₂ = Set.univ ∧ Disjoint S₁ S₂ ∧
    (∀ ⦃x y : X⦄, (x, y) ∈ F.pos → (x ∈ S₁ ∧ y ∈ S₁) ∨ (x ∈ S₂ ∧ y ∈ S₂)) ∧
    (∀ ⦃x y : X⦄, (x, y) ∈ F.neg → (x ∈ S₁ ∧ y ∈ S₂) ∨ (x ∈ S₂ ∧ y ∈ S₁))

/-- Definitional expansion of `SignedFrame.HasBiPartition`. -/
lemma hasBiPartition_def (F : SignedFrame X) :
    F.HasBiPartition = (∃ S₁ S₂ : Set X, S₁ ∪ S₂ = Set.univ ∧ Disjoint S₁ S₂ ∧
      (∀ ⦃x y : X⦄, (x, y) ∈ F.pos → (x ∈ S₁ ∧ y ∈ S₁) ∨ (x ∈ S₂ ∧ y ∈ S₂)) ∧
      (∀ ⦃x y : X⦄, (x, y) ∈ F.neg → (x ∈ S₁ ∧ y ∈ S₂) ∨ (x ∈ S₂ ∧ y ∈ S₁))) := rfl

/-- Unfolding characterization of `SignedFrame.HasBiPartition`. -/
@[simp, grind =]
theorem hasBiPartition_iff {F : SignedFrame X} :
    F.HasBiPartition ↔ ∃ S₁ S₂ : Set X, S₁ ∪ S₂ = Set.univ ∧ Disjoint S₁ S₂ ∧
      (∀ ⦃x y : X⦄, (x, y) ∈ F.pos → (x ∈ S₁ ∧ y ∈ S₁) ∨ (x ∈ S₂ ∧ y ∈ S₂)) ∧
      (∀ ⦃x y : X⦄, (x, y) ∈ F.neg → (x ∈ S₁ ∧ y ∈ S₂) ∨ (x ∈ S₂ ∧ y ∈ S₁)) := Iff.rfl

/-- A symmetric signed frame $F$ has *only even-negative cycles* (`HasEvenNegCycles`) if every
simple cycle in `F.toSimpleGraph hF` contains an even number of negative edges. -/
def HasEvenNegCycles (F : SignedFrame X) (hF : F.IsSymm) : Prop :=
  ∀ ⦃u : X⦄ (c : (F.toSimpleGraph hF).Walk u u), c.IsCycle → Even (F.walkNegCount hF c)

/-- Definitional expansion of `SignedFrame.HasEvenNegCycles`. -/
lemma hasEvenNegCycles_def (F : SignedFrame X) (hF : F.IsSymm) :
    F.HasEvenNegCycles hF =
      (∀ ⦃u : X⦄ (c : (F.toSimpleGraph hF).Walk u u), c.IsCycle → Even (F.walkNegCount hF c)) :=
  rfl

/-- Unfolding characterization of `SignedFrame.HasEvenNegCycles`. -/
@[simp, grind =]
theorem hasEvenNegCycles_iff {F : SignedFrame X} {hF : F.IsSymm} :
    F.HasEvenNegCycles hF ↔
      ∀ ⦃u : X⦄ (c : (F.toSimpleGraph hF).Walk u u), c.IsCycle → Even (F.walkNegCount hF c) :=
  Iff.rfl

/-- From strong balance (extension to a c.c. s.s.f. with local balance) to a bipartition. -/
theorem IsStronglyBalanced.hasBiPartition {F : SignedFrame X} (h : F.IsStronglyBalanced) :
    F.HasBiPartition := by
  rcases h with ⟨F', _, hcc, hpos, hneg, hloc⟩
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    refine ⟨{y | (x₀, y) ∈ F'.pos}, {y | (x₀, y) ∈ F'.neg}, ?_, ?_, ?_, ?_⟩
    · ext y; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]; exact hcc x₀ y
    · exact Set.disjoint_left.mpr fun y hp hn ↦ F'.notMem_neg_of_mem_pos hp hn
    · intro x y hxy
      rcases hcc x₀ x with hx | hx
      · exact Or.inl ⟨hx, hloc.pos_of_pos_pos hx (hpos hxy)⟩
      · exact Or.inr ⟨hx, hloc.neg_of_neg_pos hx (hpos hxy)⟩
    · intro x y hxy
      rcases hcc x₀ x with hx | hx
      · exact Or.inl ⟨hx, hloc.neg_of_pos_neg hx (hneg hxy)⟩
      · exact Or.inr ⟨hx, hloc.pos_of_neg_neg hx (hneg hxy)⟩
  · refine ⟨∅, ∅, ?_, Set.disjoint_empty ∅, fun x _ _ ↦ False.elim (hne ⟨x⟩),
      fun x _ _ ↦ False.elim (hne ⟨x⟩)⟩
    ext x; exact False.elim (hne ⟨x⟩)

/-- From a bipartition to strong balance by completing within-part edges positively and cross-part
edges negatively. -/
theorem HasBiPartition.isStronglyBalanced {F : SignedFrame X} (h : F.HasBiPartition) :
    F.IsStronglyBalanced := by
  rcases h with ⟨S₁, S₂, hunion, hdisj, hpos, hneg⟩
  have hcover : ∀ x : X, x ∈ S₁ ∨ x ∈ S₂ := fun x ↦ by
    rw [← Set.mem_union, hunion]; exact Set.mem_univ x
  have hmem : ∀ a : X, (a ∈ S₁ ∧ a ∉ S₂) ∨ (a ∉ S₁ ∧ a ∈ S₂) := fun a ↦
    (hcover a).elim (fun h ↦ Or.inl ⟨h, Set.disjoint_left.mp hdisj h⟩)
      (fun h ↦ Or.inr ⟨Set.disjoint_right.mp hdisj h, h⟩)
  let F' : SignedFrame X := {
    pos := {p | (p.1 ∈ S₁ ∧ p.2 ∈ S₁) ∨ (p.1 ∈ S₂ ∧ p.2 ∈ S₂)}
    neg := {p | (p.1 ∈ S₁ ∧ p.2 ∈ S₂) ∨ (p.1 ∈ S₂ ∧ p.2 ∈ S₁)}
    pos_refl := fun x ↦ (hcover x).elim (fun hx ↦ Or.inl ⟨hx, hx⟩) (fun hx ↦ Or.inr ⟨hx, hx⟩)
    pos_symm := fun _ _ hxy ↦ hxy.elim (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)
      (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩)
    disjoint := fun x y ↦ by
      rcases hmem x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
        rcases hmem y with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;> simp [hx1, hx2, hy1, hy2] }
  refine ⟨F', ⟨fun _ _ hxy ↦ hxy.elim (fun ⟨hx, hy⟩ ↦ Or.inr ⟨hy, hx⟩)
      (fun ⟨hx, hy⟩ ↦ Or.inl ⟨hy, hx⟩)⟩, fun x y ↦ ?_,
    fun _ hxy ↦ hpos hxy, fun _ hxy ↦ hneg hxy, fun x y z ↦ ?_⟩
  · rcases hcover x with hx | hx <;> rcases hcover y with hy | hy
    exacts [Or.inl (Or.inl ⟨hx, hy⟩), Or.inr (Or.inl ⟨hx, hy⟩),
      Or.inr (Or.inr ⟨hx, hy⟩), Or.inl (Or.inr ⟨hx, hy⟩)]
  · rcases hmem x with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;>
      rcases hmem y with ⟨hy1, hy2⟩ | ⟨hy1, hy2⟩ <;>
      rcases hmem z with ⟨hz1, hz2⟩ | ⟨hz1, hz2⟩ <;>
      simp [F', hx1, hx2, hy1, hy2, hz1, hz2]

/-- Along any walk in `F.toSimpleGraph hF`, parity of `walkNegCount` tracks whether the endpoints
lie in the same part of a bipartition `(S₁, S₂)`. -/
private lemma walkNegCount_even_iff_of_biPartition {F : SignedFrame X} {hF : F.IsSymm}
    {S₁ S₂ : Set X} (hdisj : Disjoint S₁ S₂)
    (hpos : ∀ ⦃x y : X⦄, (x, y) ∈ F.pos → (x ∈ S₁ ∧ y ∈ S₁) ∨ (x ∈ S₂ ∧ y ∈ S₂))
    (hneg : ∀ ⦃x y : X⦄, (x, y) ∈ F.neg → (x ∈ S₁ ∧ y ∈ S₂) ∨ (x ∈ S₂ ∧ y ∈ S₁))
    {u v : X} (p : (F.toSimpleGraph hF).Walk u v) :
    Even (F.walkNegCount hF p) ↔ (u ∈ S₁ ↔ v ∈ S₁) := by
  induction p with
  | nil => simp
  | @cons x y z hadj q ih =>
    by_cases hn : (x, y) ∈ F.neg
    · rw [walkNegCount_cons_of_mem_neg F hF hadj q hn, Nat.even_add, ih]
      have hnot1 : ¬ Even (1 : ℕ) := by decide
      have hflip : x ∈ S₁ ↔ y ∉ S₁ := by
        rcases hneg hn with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact ⟨fun _ ↦ Set.disjoint_right.mp hdisj hy, fun _ ↦ hx⟩
        · exact ⟨fun hx' ↦ False.elim (Set.disjoint_left.mp hdisj hx' hx),
            fun hy' ↦ False.elim (hy' hy)⟩
      rw [iff_false_intro hnot1, false_iff, hflip]; tauto
    · have hp : (x, y) ∈ F.pos := F.mem_pos_of_adj_of_notMem_neg hadj hn
      have hsame : x ∈ S₁ ↔ y ∈ S₁ := by
        rcases hpos hp with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact ⟨fun _ ↦ hy, fun _ ↦ hx⟩
        · exact ⟨fun hx' ↦ False.elim (Set.disjoint_left.mp hdisj hx' hx),
            fun hy' ↦ False.elim (Set.disjoint_left.mp hdisj hy' hy)⟩
      rw [walkNegCount_cons_of_notMem_neg F hF hadj q hn, ih, hsame]

/-- From a bipartition to even negative-edge count on all simple cycles. -/
theorem HasBiPartition.hasEvenNegCycles {F : SignedFrame X} {hF : F.IsSymm}
    (h : F.HasBiPartition) : F.HasEvenNegCycles hF := by
  rcases h with ⟨S₁, S₂, _, hdisj, hpos, hneg⟩
  intro u c _
  exact (walkNegCount_even_iff_of_biPartition hdisj hpos hneg c).mpr Iff.rfl

/-- Every walk with a repeated vertex in its support decomposes around a nonempty closed subwalk. -/
private lemma exists_closed_subwalk_of_not_support_nodup {G : SimpleGraph X} :
    ∀ {u v : X} (q : G.Walk u v), ¬ q.support.Nodup →
      ∃ x : X, ∃ (q₁ : G.Walk u x) (c : G.Walk x x) (q₂ : G.Walk x v),
        0 < c.length ∧ q = q₁.append (c.append q₂) := by
  classical
  intro u v q hnot
  induction q with
  | nil => simp at hnot
  | @cons a b w he r ih =>
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnot
    by_cases har : a ∈ r.support
    · refine ⟨a, .nil, .cons he (r.takeUntil a har), r.dropUntil a har, by simp, ?_⟩
      simp [r.take_spec har]
    · obtain ⟨x, r₁, c, r₂, hcpos, rfl⟩ := ih fun hr ↦ hnot ⟨har, hr⟩
      exact ⟨x, .cons he r₁, c, r₂, hcpos, by simp⟩

/-- When every simple cycle has an even number of negative edges, every closed walk has an even
number of negative edges. -/
theorem HasEvenNegCycles.even_walkNegCount_closed {F : SignedFrame X} {hF : F.IsSymm}
    (hcyc : F.HasEvenNegCycles hF) ⦃u : X⦄ (p : (F.toSimpleGraph hF).Walk u u) :
    Even (F.walkNegCount hF p) := by
  classical
  suffices ∀ n : ℕ, ∀ ⦃u : X⦄ (p : (F.toSimpleGraph hF).Walk u u),
      p.length = n → Even (F.walkNegCount hF p) from
    this p.length p rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u p hlen
    cases p with
    | nil => simp
    | @cons _ w _ hadj q =>
      by_cases hpath : q.IsPath
      · by_cases hedge : s(w, u) ∈ q.edges
        · have hq : q = (q.adj_of_mem_edges hedge).toWalk :=
            hpath.eq_adj_toWalk_of_mem_edges hedge
          rw [hq, walkNegCount_cons, SimpleGraph.Adj.toWalk, walkNegCount_cons, walkNegCount_nil,
            Nat.add_zero]
          have hcomm := hF.neg_comm (x := u) (y := w)
          split_ifs <;> simp_all
        · exact hcyc (.cons hadj q) ((SimpleGraph.Walk.cons_isCycle_iff q hadj).mpr
            ⟨hpath, by rwa [Sym2.eq_swap]⟩)
      · obtain ⟨x, q₁, c, q₂, hcpos, rfl⟩ := exists_closed_subwalk_of_not_support_nodup q
          fun hnd ↦ hpath (SimpleGraph.Walk.IsPath.mk' hnd)
        let p' : (F.toSimpleGraph hF).Walk u u := .cons hadj (q₁.append q₂)
        have hlen_sum : p'.length + c.length = n := by
          subst hlen; simp only [p', SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_append]
          omega
        have hp'pos : 0 < p'.length := by simp [p']
        have hep' : Even (F.walkNegCount hF p') := ih p'.length (by omega) p' rfl
        have hec : Even (F.walkNegCount hF c) := ih c.length (by omega) c rfl
        have hcnt : F.walkNegCount hF (.cons hadj (q₁.append (c.append q₂))) =
            F.walkNegCount hF p' + F.walkNegCount hF c := by
          simp only [p', walkNegCount_cons, walkNegCount_append]; omega
        exact hcnt ▸ hep'.add hec

/-- Parity step helper using closed-walk evenness for `HasEvenNegCycles.hasBiPartition`. -/
private lemma parity_step_of_even_closed {F : SignedFrame X} {hF : F.IsSymm}
    (hclosed : ∀ ⦃u : X⦄ (w : (F.toSimpleGraph hF).Walk u u), Even (F.walkNegCount hF w))
    {b x y : X} (px : (F.toSimpleGraph hF).Walk b x) (py : (F.toSimpleGraph hF).Walk b y)
    (hadj : (F.toSimpleGraph hF).Adj x y) :
    Even (F.walkNegCount hF px +
      (@ite _ ((x, y) ∈ F.neg) (Classical.propDecidable _) 1 0 + F.walkNegCount hF py)) := by
  simpa [walkNegCount_cons, Nat.add_assoc] using hclosed (px.append (.cons hadj py.reverse))

/-- From even negative cycles to a bipartition, choosing one representative basepoint per connected
component of `F.toSimpleGraph hF` and coloring by `walkNegCount` parity. -/
theorem HasEvenNegCycles.hasBiPartition {F : SignedFrame X} {hF : F.IsSymm}
    (hcyc : F.HasEvenNegCycles hF) : F.HasBiPartition := by
  classical
  have hclosed := hcyc.even_walkNegCount_closed
  let G := F.toSimpleGraph hF
  let base : X → X := fun y ↦ @Quotient.out X G.reachableSetoid (G.connectedComponentMk y)
  have hreach : ∀ y : X, G.Reachable (base y) y := fun y ↦
    Quotient.exact (@Quotient.out_eq X G.reachableSetoid (G.connectedComponentMk y))
  let p : ∀ y : X, G.Walk (base y) y := fun y ↦ Classical.choice (hreach y)
  let S₁ : Set X := {y | Even (F.walkNegCount hF (p y))}
  let S₂ : Set X := {y | Odd (F.walkNegCount hF (p y))}
  refine ⟨S₁, S₂, ?_, Set.disjoint_left.mpr fun _ hy₁ hy₂ ↦
      (Nat.not_even_iff_odd.mpr hy₂) hy₁, ?_, ?_⟩
  · ext y; simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S₁, S₂]
    exact Nat.even_or_odd _
  · intro x y hxy
    by_cases hxyeq : x = y
    · subst hxyeq
      rcases Nat.even_or_odd (F.walkNegCount hF (p x)) with hx | hx
      exacts [Or.inl ⟨hx, hx⟩, Or.inr ⟨hx, hx⟩]
    · have hadj : G.Adj x y := ⟨hxyeq, Or.inl hxy⟩
      have hbase : base x = base y := congrArg (@Quotient.out X G.reachableSetoid)
        (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj)
      have hstep := parity_step_of_even_closed hclosed (p x) ((p y).copy hbase.symm rfl) hadj
      rw [walkNegCount_copy] at hstep
      have hnot : (x, y) ∉ F.neg := F.notMem_neg_of_mem_pos hxy
      rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hnot h)), Nat.zero_add, Nat.even_add] at hstep
      rcases Nat.even_or_odd (F.walkNegCount hF (p x)) with hx | hx
      · exact Or.inl ⟨hx, hstep.mp hx⟩
      · exact Or.inr ⟨hx, Nat.not_even_iff_odd.mp fun hy ↦
          (Nat.not_even_iff_odd.mpr hx) (hstep.mpr hy)⟩
  · intro x y hxy
    have hadj : G.Adj x y := ⟨F.ne_of_mem_neg hxy, Or.inr hxy⟩
    have hbase : base x = base y := congrArg (@Quotient.out X G.reachableSetoid)
      (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hadj)
    have hstep := parity_step_of_even_closed hclosed (p x) ((p y).copy hbase.symm rfl) hadj
    rw [walkNegCount_copy, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hxy)), Nat.even_add] at hstep
    have hodd_one : ¬ Even (1 : ℕ) := by decide
    rw [Nat.even_add, iff_false_intro hodd_one, false_iff] at hstep
    rcases Nat.even_or_odd (F.walkNegCount hF (p x)) with hx | hx
    · exact Or.inl ⟨hx, Nat.not_even_iff_odd.mp fun hy ↦ hstep.mp hx hy⟩
    · exact Or.inr ⟨hx, Classical.not_not.mp fun hy ↦
        (Nat.not_even_iff_odd.mpr hx) (hstep.mpr hy)⟩

/-- **Harary's Balance Theorem** ((1) ↔ (2)): a signed frame is strongly balanced iff it admits a
bipartition. -/
theorem isStronglyBalanced_iff_hasBiPartition (F : SignedFrame X) :
    F.IsStronglyBalanced ↔ F.HasBiPartition :=
  ⟨IsStronglyBalanced.hasBiPartition, HasBiPartition.isStronglyBalanced⟩

/-- **Harary's Balance Theorem** ((2) ↔ (3)): a symmetric signed frame admits a bipartition iff
every simple cycle has an even number of negative edges. -/
theorem hasBiPartition_iff_hasEvenNegCycles (F : SignedFrame X) (hF : F.IsSymm) :
    F.HasBiPartition ↔ F.HasEvenNegCycles hF :=
  ⟨HasBiPartition.hasEvenNegCycles, HasEvenNegCycles.hasBiPartition⟩

/-- **Harary's Balance Theorem** ((1) ↔ (3)): a symmetric signed frame is strongly balanced iff
every simple cycle has an even number of negative edges. -/
theorem isStronglyBalanced_iff_hasEvenNegCycles (F : SignedFrame X) (hF : F.IsSymm) :
    F.IsStronglyBalanced ↔ F.HasEvenNegCycles hF :=
  (F.isStronglyBalanced_iff_hasBiPartition).trans (F.hasBiPartition_iff_hasEvenNegCycles hF)

/-- **Harary's Balance Theorem (TFAE)**: for a symmetric signed frame $F$, strong balance,
existence of a bipartition, and evenness of negative edges on all simple cycles are equivalent. -/
theorem balance_tfae (F : SignedFrame X) (hF : F.IsSymm) :
    List.TFAE [F.IsStronglyBalanced, F.HasBiPartition, F.HasEvenNegCycles hF] := by
  tfae_have 1 ↔ 2 := F.isStronglyBalanced_iff_hasBiPartition
  tfae_have 2 ↔ 3 := F.hasBiPartition_iff_hasEvenNegCycles hF
  tfae_finish

end SignedFrame

end HararyBalanceTheorem

section DavisWeakBalanceTheorem

variable {X : Type u}

namespace SignedFrame

/-- A signed frame $F$ is *weakly balanced* if it extends to a collectively connected, symmetric
signed frame $F'$ satisfying the local weak balance property. -/
def IsWeaklyBalanced (F : SignedFrame X) : Prop :=
  ∃ F' : SignedFrame X,
    F'.IsSymm ∧ F'.IsCollConnected ∧ F.pos ⊆ F'.pos ∧ F.neg ⊆ F'.neg ∧ F'.IsLocalWeakBalanced

/-- Definitional expansion of `SignedFrame.IsWeaklyBalanced`. -/
lemma isWeaklyBalanced_def (F : SignedFrame X) :
    F.IsWeaklyBalanced = (∃ F' : SignedFrame X, F'.IsSymm ∧ F'.IsCollConnected ∧
      F.pos ⊆ F'.pos ∧ F.neg ⊆ F'.neg ∧ F'.IsLocalWeakBalanced) := rfl

/-- Unfolding characterization of `SignedFrame.IsWeaklyBalanced`. -/
@[simp, grind =]
theorem isWeaklyBalanced_iff {F : SignedFrame X} :
    F.IsWeaklyBalanced ↔ ∃ F' : SignedFrame X, F'.IsSymm ∧ F'.IsCollConnected ∧
      F.pos ⊆ F'.pos ∧ F.neg ⊆ F'.neg ∧ F'.IsLocalWeakBalanced := Iff.rfl

/-- Extension characterization of `SignedFrame.IsWeaklyBalanced`. -/
theorem isWeaklyBalanced_iff_extends {F : SignedFrame X} :
    F.IsWeaklyBalanced ↔
      ∃ F' : SignedFrame X,
        F'.IsSymm ∧ F'.IsCollConnected ∧ F.Extends F' ∧ F'.IsLocalWeakBalanced :=
  ⟨fun ⟨F', hs, hc, hp, hn, hl⟩ ↦ ⟨F', hs, hc, ⟨hp, hn⟩, hl⟩,
   fun ⟨F', hs, hc, he, hl⟩ ↦ ⟨F', hs, hc, he.1, he.2, hl⟩⟩

/-- Every strongly balanced signed frame is weakly balanced. -/
theorem IsStronglyBalanced.isWeaklyBalanced {F : SignedFrame X} (h : F.IsStronglyBalanced) :
    F.IsWeaklyBalanced := by
  rcases h with ⟨F', hs, hc, hp, hn, hl⟩
  exact ⟨F', hs, hc, hp, hn, hl.isLocalWeakBalanced⟩

/-- A signed frame $F$ *admits a cluster partition* (`HasClusterPartition`) if there is a
`Partition (Set.univ : Set X)` placing every positively related pair in the same part and every
negatively related pair in distinct parts. -/
def HasClusterPartition (F : SignedFrame X) : Prop :=
  ∃ P : Partition (Set.univ : Set X),
    (∀ ⦃x y : X⦄, (x, y) ∈ F.pos → P.Rel x y) ∧
    (∀ ⦃x y : X⦄, (x, y) ∈ F.neg → ¬ P.Rel x y)

/-- Definitional expansion of `SignedFrame.HasClusterPartition`. -/
lemma hasClusterPartition_def (F : SignedFrame X) :
    F.HasClusterPartition = (∃ P : Partition (Set.univ : Set X),
      (∀ ⦃x y : X⦄, (x, y) ∈ F.pos → P.Rel x y) ∧
      (∀ ⦃x y : X⦄, (x, y) ∈ F.neg → ¬ P.Rel x y)) := rfl

/-- Unfolding characterization of `SignedFrame.HasClusterPartition`. -/
@[simp, grind =]
theorem hasClusterPartition_iff {F : SignedFrame X} :
    F.HasClusterPartition ↔ ∃ P : Partition (Set.univ : Set X),
      (∀ ⦃x y : X⦄, (x, y) ∈ F.pos → P.Rel x y) ∧
      (∀ ⦃x y : X⦄, (x, y) ∈ F.neg → ¬ P.Rel x y) := Iff.rfl

/-- Equivalence between `SignedFrame.HasClusterPartition` and an indexed family
$\{S_i\}_{i \in I}$ of pairwise disjoint nonempty subsets covering $X$ such that positive pairs lie
in a common part and negative pairs lie in distinct parts. -/
theorem hasClusterPartition_iff_exists_indexed (F : SignedFrame X) :
    F.HasClusterPartition ↔
      ∃ (I : Type u) (S : I → Set X),
        (∀ i : I, (S i).Nonempty) ∧ Pairwise (Function.onFun Disjoint S) ∧
          (⋃ i : I, S i) = Set.univ ∧
          (∀ ⦃x y : X⦄, (x, y) ∈ F.pos → ∃ j : I, x ∈ S j ∧ y ∈ S j) ∧
          (∀ ⦃x y : X⦄, (x, y) ∈ F.neg → ∃ j k : I, j ≠ k ∧ x ∈ S j ∧ y ∈ S k) := by
  constructor
  · rintro ⟨P, hpos, hneg⟩
    refine ⟨P.parts, Subtype.val, fun i ↦ P.nonempty_of_mem i.2,
      fun i j hij ↦ P.disjoint i.2 j.2 (fun h ↦ hij (Subtype.ext h)), ?_, ?_, ?_⟩
    · ext x
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Subtype.exists]
      obtain ⟨t, ht, hxt⟩ := P.mem_iff_exists.mp (Set.mem_univ x)
      exact ⟨t, ht, hxt⟩
    · intro x y hxy
      obtain ⟨t, ht, hx, hy⟩ := (hpos hxy).exists
      exact ⟨⟨t, ht⟩, hx, hy⟩
    · intro x y hxy
      obtain ⟨tx, htx, hx⟩ := P.mem_iff_exists.mp (Set.mem_univ x)
      obtain ⟨ty, hty, hy⟩ := P.mem_iff_exists.mp (Set.mem_univ y)
      refine ⟨⟨tx, htx⟩, ⟨ty, hty⟩, fun heq ↦ ?_, hx, hy⟩
      have htxy : tx = ty := congrArg Subtype.val heq
      exact hneg hxy ⟨tx, htx, hx, htxy ▸ hy⟩
  · rintro ⟨I, S, hne, hdisj, hunion, hpos, hneg⟩
    let P : Partition (Set.univ : Set X) := {
      parts := Set.range S
      sSupIndep' := Set.PairwiseDisjoint.sSupIndep <| by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne_ij
        exact hdisj fun heq ↦ hne_ij (congrArg S heq)
      bot_notMem' := by
        rintro ⟨i, hi⟩
        simp only [Set.bot_eq_empty] at hi
        exact (hne i).ne_empty hi
      sSup_eq' := by rw [Set.sSup_eq_sUnion, Set.sUnion_range]; exact hunion }
    refine ⟨P, fun x y hxy ↦ ?_, fun x y hxy hrel ↦ ?_⟩
    · obtain ⟨j, hx, hy⟩ := hpos hxy; exact ⟨S j, ⟨j, rfl⟩, hx, hy⟩
    · obtain ⟨j, k, hjk, hxj, hyk⟩ := hneg hxy
      obtain ⟨_, ⟨i, rfl⟩, hxi, hyi⟩ := hrel.exists
      have hji : j = i := by_contra fun hne_ji ↦ Set.disjoint_left.mp (hdisj hne_ji) hxj hxi
      have hki : k = i := by_contra fun hne_ki ↦ Set.disjoint_left.mp (hdisj hne_ki) hyk hyi
      exact hjk (hji.trans hki.symm)

/-- A symmetric signed frame $F$ has *no single-negative cycle* (`HasNoSingleNegCycle`) if no
simple cycle in `F.toSimpleGraph hF` has `walkNegCount` equal to `1`. -/
def HasNoSingleNegCycle (F : SignedFrame X) (hF : F.IsSymm) : Prop :=
  ∀ ⦃u : X⦄ (c : (F.toSimpleGraph hF).Walk u u), c.IsCycle → F.walkNegCount hF c ≠ 1

/-- Definitional expansion of `SignedFrame.HasNoSingleNegCycle`. -/
lemma hasNoSingleNegCycle_def (F : SignedFrame X) (hF : F.IsSymm) :
    F.HasNoSingleNegCycle hF =
      (∀ ⦃u : X⦄ (c : (F.toSimpleGraph hF).Walk u u), c.IsCycle → F.walkNegCount hF c ≠ 1) :=
  rfl

/-- Unfolding characterization of `SignedFrame.HasNoSingleNegCycle`. -/
@[simp, grind =]
theorem hasNoSingleNegCycle_iff {F : SignedFrame X} {hF : F.IsSymm} :
    F.HasNoSingleNegCycle hF ↔
      ∀ ⦃u : X⦄ (c : (F.toSimpleGraph hF).Walk u u), c.IsCycle → F.walkNegCount hF c ≠ 1 :=
  Iff.rfl

/-- From weak balance (extension to a c.c. s.s.f. with local weak balance) to a cluster partition,
taking the equivalence classes of `F'.pos`. -/
theorem IsWeaklyBalanced.hasClusterPartition {F : SignedFrame X} (h : F.IsWeaklyBalanced) :
    F.HasClusterPartition := by
  rcases h with ⟨F', _, _, hpos, hneg, hloc⟩
  have htrans := hloc.pos_isTrans
  let P : Partition (Set.univ : Set X) := {
    parts := Set.range (fun x : X ↦ {y : X | (x, y) ∈ F'.pos})
    sSupIndep' := Set.PairwiseDisjoint.sSupIndep <| by
      rintro A ⟨x, rfl⟩ B ⟨z, rfl⟩ hne
      refine Set.disjoint_left.mpr fun w hxw hzw ↦ hne ?_
      have hxw' : (x, w) ∈ F'.pos := hxw
      have hzw' : (z, w) ∈ F'.pos := hzw
      ext y
      exact ⟨fun hxy ↦ htrans.trans z x y (htrans.trans z w x hzw' (F'.pos_symm hxw')) hxy,
        fun hzy ↦ htrans.trans x z y (htrans.trans x w z hxw' (F'.pos_symm hzw')) hzy⟩
    bot_notMem' := by
      rintro ⟨x, hx⟩
      have hxx : x ∈ {y : X | (x, y) ∈ F'.pos} := F'.pos_refl x
      simp only [Set.bot_eq_empty] at hx; rw [hx] at hxx; exact hxx
    sSup_eq' := by
      rw [Set.sSup_eq_sUnion, Set.sUnion_range]
      ext x; simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact ⟨x, F'.pos_refl x⟩ }
  refine ⟨P, fun x y hxy ↦ ⟨{z : X | (x, z) ∈ F'.pos}, ⟨x, rfl⟩, F'.pos_refl x, hpos hxy⟩,
    fun x y hxy hrel ↦ ?_⟩
  obtain ⟨_, ⟨z, rfl⟩, hzx, hzy⟩ := hrel.exists
  exact F'.notMem_neg_of_mem_pos (htrans.trans x z y (F'.pos_symm hzx) hzy) (hneg hxy)

/-- From a cluster partition to weak balance by completing intra-cluster pairs positively and
inter-cluster pairs negatively. -/
theorem HasClusterPartition.isWeaklyBalanced {F : SignedFrame X} (h : F.HasClusterPartition) :
    F.IsWeaklyBalanced := by
  rcases h with ⟨P, hpos, hneg⟩
  let F' : SignedFrame X := {
    pos := {p | P.Rel p.1 p.2}
    neg := {p | ¬ P.Rel p.1 p.2}
    pos_refl := fun x ↦ P.rel_rfl_iff.mpr (Set.mem_univ x)
    pos_symm := fun _ _ hxy ↦ hxy.symm
    disjoint := fun x y ↦ (em (P.Rel x y)).elim (fun h ↦ Or.inr (not_not.mpr h)) Or.inl }
  refine ⟨F', ⟨fun _ _ hxy hrel ↦ hxy hrel.symm⟩, fun x y ↦ em (P.Rel x y),
    fun _ hxy ↦ hpos hxy, fun _ hxy ↦ hneg hxy, fun x y z ↦ ?_⟩
  refine ⟨fun ⟨hxy, hyz⟩ ↦ hxy.trans hyz, ?_⟩
  rintro (⟨hxy, hyz⟩ | ⟨hxy, hyz⟩) hxz
  · exact hyz (hxy.symm.trans hxz)
  · exact hxy (hxz.trans hyz.symm)

/-- A symmetric signed frame admits a cluster partition iff `F.toSignedGraph hF` is clusterable
in the sense of `PaperLib.Combinatorics.SignedGraph.Basic`. -/
theorem isClusterable_toSignedGraph_iff (F : SignedFrame X) (hF : F.IsSymm) :
    F.HasClusterPartition ↔ (F.toSignedGraph hF).IsClusterable := by
  rw [SignedGraph.isClusterable_def]
  constructor
  · rintro ⟨P, hpos, hneg⟩
    refine ⟨P, SignedGraph.isClustering_iff_forall_isLink.mpr fun e x y hlink ↦ ?_⟩
    obtain ⟨rfl, hadj⟩ := (F.toSignedGraph_isLink_iff hF).mp hlink
    rw [F.toSignedGraph_sign_eq_pos_iff hF]
    exact ⟨fun hn ↦ hpos (F.mem_pos_of_adj_of_notMem_neg hadj hn), fun hrel hn ↦ hneg hn hrel⟩
  · rintro ⟨P, hP⟩
    have hlink_iff := SignedGraph.isClustering_iff_forall_isLink.mp hP
    refine ⟨P, fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
    · by_cases hxyeq : x = y
      · subst hxyeq; exact P.rel_rfl_iff.mpr (Set.mem_univ x)
      · have hlink : (F.toSignedGraph hF).graph.IsLink s(x, y) x y :=
          (F.toSignedGraph_isLink_iff hF).mpr ⟨rfl, ⟨hxyeq, Or.inl hxy⟩⟩
        exact (hlink_iff hlink).mp
          ((F.toSignedGraph_sign_eq_pos_iff hF x y).mpr (F.notMem_neg_of_mem_pos hxy))
    · have hlink : (F.toSignedGraph hF).graph.IsLink s(x, y) x y :=
        (F.toSignedGraph_isLink_iff hF).mpr ⟨rfl, ⟨F.ne_of_mem_neg hxy, Or.inr hxy⟩⟩
      intro hrel
      exact ((F.toSignedGraph_sign_eq_pos_iff hF x y).mp ((hlink_iff hlink).mpr hrel)) hxy

/-- A `Nodup` list `l` has exactly one element satisfying `q` iff `l.countP q = 1`. -/
private lemma countP_eq_one_iff_existsUnique {α : Type*} {q : α → Bool} :
    ∀ {l : List α}, l.Nodup → (l.countP q = 1 ↔ ∃! e, e ∈ l ∧ q e = true)
  | [], _ => by simp
  | a :: t, hnd => by
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hnd
    have ih := countP_eq_one_iff_existsUnique (q := q) ht
    rw [List.countP_cons]
    by_cases hqa : q a = true
    · simp only [hqa, ↓reduceIte, Nat.add_eq_right]
      refine ⟨fun hcnt ↦ ⟨a, ⟨List.mem_cons_self, hqa⟩, fun e he ↦ ?_⟩,
        fun ⟨e, ⟨_, _⟩, huniq⟩ ↦ ?_⟩
      · rcases List.mem_cons.mp he.1 with rfl | het
        · rfl
        · rw [List.countP_eq_zero] at hcnt; exact False.elim (hcnt e het he.2)
      · have hea : e = a := (huniq a ⟨List.mem_cons_self, hqa⟩).symm
        subst hea; rw [List.countP_eq_zero]
        exact fun f hft hqf ↦ ha ((huniq f ⟨List.mem_cons_of_mem e hft, hqf⟩) ▸ hft)
    · have hqf : q a = false := Bool.eq_false_iff.mpr hqa
      simp only [hqf, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, ih]
      refine existsUnique_congr fun e ↦ ⟨fun ⟨het, hqe⟩ ↦ ⟨List.mem_cons_of_mem a het, hqe⟩,
        fun ⟨he, hqe⟩ ↦ ?_⟩
      rcases List.mem_cons.mp he with rfl | het
      · exact False.elim (hqa hqe)
      · exact ⟨het, hqe⟩

/-- A symmetric signed frame has no cycle with `walkNegCount = 1` iff `F.toSignedGraph hF` has
no weakly negative circle. -/
theorem hasNoSingleNegCycle_iff_forall_not_isWeaklyNegCircle (F : SignedFrame X) (hF : F.IsSymm) :
    F.HasNoSingleNegCycle hF ↔ ∀ C, ¬ (F.toSignedGraph hF).IsWeaklyNegCircle C := by
  classical
  let q : Sym2 X → Bool := fun e ↦ (F.toSignedGraph hF).sign e == Graph.Sign.neg
  have hq : ∀ e, q e = true ↔ (F.toSignedGraph hF).sign e = .neg := fun e ↦ by simp [q]
  constructor
  · intro hno C hC
    rw [SignedGraph.isWeaklyNegCircle_def] at hC
    rcases hC with ⟨hcircle, huniq⟩
    rw [graph_toSignedGraph, Graph.isCircle_iff_exists_isCycle] at hcircle
    rcases hcircle with ⟨u, -, p, hp, hpC⟩
    let c : (F.toSimpleGraph hF).Walk u u := p.toSimpleGraph
    have hc : c.IsCycle := (Graph.Walk.isCycle_toSimpleGraph_iff p).mpr hp
    have heq : ∀ e, e ∈ c.edges ↔ e ∈ C := fun e ↦ by
      rw [← hpC, Graph.Walk.edges_toSimpleGraph]; rfl
    have huniq' : ∃! e, e ∈ c.edges ∧ q e = true := by simpa only [heq, hq] using huniq
    exact hno c hc ((F.walkNegCount_eq_countP_edges hF c).trans
      ((countP_eq_one_iff_existsUnique hc.isTrail.edges_nodup).mpr huniq'))
  · intro hno u c hc hcnt
    have huniq := (countP_eq_one_iff_existsUnique hc.isTrail.edges_nodup).mp
      ((F.walkNegCount_eq_countP_edges hF c).symm.trans hcnt)
    have huniq' : ∃! e, e ∈ {f | f ∈ c.edges} ∧ (F.toSignedGraph hF).sign e = .neg := by
      simpa only [Set.mem_ofPred_eq, beq_iff_eq] using huniq
    have hcircle : (F.toSignedGraph hF).graph.IsCircle {f | f ∈ c.edges} := by
      rw [graph_toSignedGraph, Graph.isCircle_iff_exists_isCycle]
      exact ⟨u, Set.mem_univ u, c.toGraph, (SimpleGraph.Walk.isCycle_toGraph_iff c).mpr hc,
        by ext e; simp⟩
    exact hno {f | f ∈ c.edges} ((SignedGraph.isWeaklyNegCircle_def _ _).mpr ⟨hcircle, huniq'⟩)

/-- **Davis's Weak Balance Theorem** ((2) ↔ (3)): a symmetric signed frame admits a cluster
partition iff it contains no cycle with a unique negative edge (via
`SignedGraph.davis_isClusterable_iff`). -/
theorem hasClusterPartition_iff_hasNoSingleNegCycle (F : SignedFrame X) (hF : F.IsSymm) :
    F.HasClusterPartition ↔ F.HasNoSingleNegCycle hF :=
  (F.isClusterable_toSignedGraph_iff hF).trans
    ((F.toSignedGraph hF).davis_isClusterable_iff.trans
      (F.hasNoSingleNegCycle_iff_forall_not_isWeaklyNegCircle hF).symm)

/-- **Davis's Weak Balance Theorem** ((1) ↔ (2)): a signed frame is weakly balanced iff it admits
a cluster partition. -/
theorem isWeaklyBalanced_iff_hasClusterPartition (F : SignedFrame X) :
    F.IsWeaklyBalanced ↔ F.HasClusterPartition :=
  ⟨IsWeaklyBalanced.hasClusterPartition, HasClusterPartition.isWeaklyBalanced⟩

/-- **Davis's Weak Balance Theorem** ((1) ↔ (3)): a symmetric signed frame is weakly balanced iff
it contains no cycle with a unique negative edge. -/
theorem isWeaklyBalanced_iff_hasNoSingleNegCycle (F : SignedFrame X) (hF : F.IsSymm) :
    F.IsWeaklyBalanced ↔ F.HasNoSingleNegCycle hF :=
  (F.isWeaklyBalanced_iff_hasClusterPartition).trans
    (F.hasClusterPartition_iff_hasNoSingleNegCycle hF)

/-- **Davis's Weak Balance Theorem (TFAE)**: for a symmetric signed frame $F$, weak balance,
existence of a cluster partition, and absence of cycles with a unique negative edge are equivalent.
-/
theorem weakBalance_tfae (F : SignedFrame X) (hF : F.IsSymm) :
    List.TFAE [F.IsWeaklyBalanced, F.HasClusterPartition, F.HasNoSingleNegCycle hF] := by
  tfae_have 1 ↔ 2 := F.isWeaklyBalanced_iff_hasClusterPartition
  tfae_have 2 ↔ 3 := F.hasClusterPartition_iff_hasNoSingleNegCycle hF
  tfae_finish

end SignedFrame

end DavisWeakBalanceTheorem

section CollusionCharacterizations

variable {X : Type u}

namespace SignedFrame

/-- For a collectively connected symmetric signed frame, strong balance (`IsStronglyBalanced`)
coincides with local balance (`IsLocalBalanced`). -/
theorem isStronglyBalanced_iff_isLocalBalanced_of_isCollConnected (F : SignedFrame X)
    (hF : F.IsSymm) (hcc : F.IsCollConnected) :
    F.IsStronglyBalanced ↔ F.IsLocalBalanced := by
  refine ⟨?_, fun hloc ↦ ⟨F, hF, hcc, Set.Subset.rfl, Set.Subset.rfl, hloc⟩⟩
  rintro ⟨F', _, _, hpos, hneg, hloc⟩
  exact (eq_of_isCollConnected_of_extends hcc ⟨hpos, hneg⟩) ▸ hloc

/-- For a collectively connected symmetric signed frame, weak balance (`IsWeaklyBalanced`)
coincides with local weak balance (`IsLocalWeakBalanced`). -/
theorem isWeaklyBalanced_iff_isLocalWeakBalanced_of_isCollConnected (F : SignedFrame X)
    (hF : F.IsSymm) (hcc : F.IsCollConnected) :
    F.IsWeaklyBalanced ↔ F.IsLocalWeakBalanced := by
  refine ⟨?_, fun hloc ↦ ⟨F, hF, hcc, Set.Subset.rfl, Set.Subset.rfl, hloc⟩⟩
  rintro ⟨F', _, _, hpos, hneg, hloc⟩
  exact (eq_of_isCollConnected_of_extends hcc ⟨hpos, hneg⟩) ▸ hloc

/-- Because `F.pos` is always reflexive, `F.pos` is a collusion iff it is collusive. -/
theorem isCollusion_pos_iff_isCollusive (F : SignedFrame X) :
    IsCollusion F.pos ↔ IsCollusive F.pos := by
  have hrefl : F.pos.IsRefl := F.pos_isRefl
  rw [isCollusion_iff]
  exact ⟨fun h ↦ h.1,
    fun h ↦ ⟨h, isTotalRel_of_isRefl F.pos, isSurjectiveRel_of_isRefl F.pos⟩⟩

/-- Collusive characterization of strong local balance for a collectively connected symmetric signed
frame: `F.IsLocalBalanced ↔ IsCollusive F.pos ∧ IsCollusive F.neg`. -/
theorem isLocalBalanced_iff_isCollusive_of_isCollConnected (F : SignedFrame X)
    (hF : F.IsSymm) (hcc : F.IsCollConnected) :
    F.IsLocalBalanced ↔ IsCollusive F.pos ∧ IsCollusive F.neg := by
  constructor
  · intro hloc
    refine ⟨?_, ?_⟩
    · rw [isCollusive_iff]
      exact fun x y z w hxy hxz hwy ↦
        hloc.pos_of_pos_pos (hloc.pos_of_pos_pos hwy (F.pos_symm hxy)) hxz
    · rw [isCollusive_iff]
      exact fun x y z w hxy hxz hwy ↦
        hloc.neg_of_pos_neg (hloc.pos_of_neg_neg hwy (hF.neg_symm hxy)) hxz
  · rintro ⟨hpos_col, hneg_col⟩
    have hrefl : F.pos.IsRefl := F.pos_isRefl
    have htrans : F.pos.IsTrans := hpos_col.isTrans_of_isRefl
    intro x y z
    refine ⟨?_, ?_⟩
    · rintro (⟨hxy, hyz⟩ | ⟨hxy, hyz⟩)
      · exact htrans.trans x y z hxy hyz
      · refine (notMem_neg_iff_mem_pos_of_isCollConnected hcc).mp fun hxz ↦ ?_
        exact F.neg_isIrrefl.irrefl z
          ((isCollusive_iff.mp hneg_col) (hF.neg_symm hxy) hyz (hF.neg_symm hxz))
    · rintro (⟨hxy, hyz⟩ | ⟨hxy, hyz⟩)
      · refine (notMem_pos_iff_mem_neg_of_isCollConnected hcc).mp fun hxz ↦ ?_
        exact F.notMem_neg_of_mem_pos (htrans.trans y x z (F.pos_symm hxy) hxz) hyz
      · refine (notMem_pos_iff_mem_neg_of_isCollConnected hcc).mp fun hxz ↦ ?_
        exact F.notMem_neg_of_mem_pos (htrans.trans x z y hxz (F.pos_symm hyz)) hxy

/-- Collusive characterization of strong balance for a collectively connected symmetric signed
frame: `F.IsStronglyBalanced ↔ IsCollusive F.pos ∧ IsCollusive F.neg`. -/
theorem isStronglyBalanced_iff_isCollusive_of_isCollConnected (F : SignedFrame X)
    (hF : F.IsSymm) (hcc : F.IsCollConnected) :
    F.IsStronglyBalanced ↔ IsCollusive F.pos ∧ IsCollusive F.neg :=
  (F.isStronglyBalanced_iff_isLocalBalanced_of_isCollConnected hF hcc).trans
    (F.isLocalBalanced_iff_isCollusive_of_isCollConnected hF hcc)

/-- Collusion characterization of strong local balance for a collectively connected symmetric signed
frame with `F.neg.Nonempty`: `F.IsLocalBalanced ↔ IsCollusion F.pos ∧ IsCollusion F.neg`. -/
theorem isLocalBalanced_iff_isCollusion_of_isCollConnected (F : SignedFrame X)
    (hF : F.IsSymm) (hcc : F.IsCollConnected) (hneg : F.neg.Nonempty) :
    F.IsLocalBalanced ↔ IsCollusion F.pos ∧ IsCollusion F.neg := by
  constructor
  · intro hloc
    obtain ⟨hpos_col, hneg_col⟩ :=
      (F.isLocalBalanced_iff_isCollusive_of_isCollConnected hF hcc).mp hloc
    have hser : F.neg.IsSerial := by
      rw [← isTotalRel_iff_isSerial, isTotalRel_iff]
      obtain ⟨⟨a, b⟩, hab⟩ := hneg
      intro x
      rcases hcc x a with hxa | hxa
      · exact ⟨b, hloc.neg_of_pos_neg hxa hab⟩
      · exact ⟨a, hxa⟩
    have hsurj : IsSurjectiveRel F.neg :=
      @isSurjectiveRel_of_isSerial_of_isSymm X F.neg hF hser
    exact ⟨(F.isCollusion_pos_iff_isCollusive).mpr hpos_col,
      isCollusion_iff.mpr ⟨hneg_col, hser, hsurj⟩⟩
  · rintro ⟨hpos_col, hneg_col⟩
    exact (F.isLocalBalanced_iff_isCollusive_of_isCollConnected hF hcc).mpr
      ⟨hpos_col.isCollusive, hneg_col.isCollusive⟩

/-- Collusion characterization of strong balance for a collectively connected symmetric signed
frame with `F.neg.Nonempty`: `F.IsStronglyBalanced ↔ IsCollusion F.pos ∧ IsCollusion F.neg`. -/
theorem isStronglyBalanced_iff_isCollusion_of_isCollConnected (F : SignedFrame X)
    (hF : F.IsSymm) (hcc : F.IsCollConnected) (hneg : F.neg.Nonempty) :
    F.IsStronglyBalanced ↔ IsCollusion F.pos ∧ IsCollusion F.neg :=
  (F.isStronglyBalanced_iff_isLocalBalanced_of_isCollConnected hF hcc).trans
    (F.isLocalBalanced_iff_isCollusion_of_isCollConnected hF hcc hneg)

/-- Collusive characterization of local weak balance for a collectively connected signed frame:
`F.IsLocalWeakBalanced ↔ IsCollusive F.pos`. -/
theorem isLocalWeakBalanced_iff_isCollusive_of_isCollConnected (F : SignedFrame X)
    (hcc : F.IsCollConnected) :
    F.IsLocalWeakBalanced ↔ IsCollusive F.pos := by
  have hrefl : F.pos.IsRefl := F.pos_isRefl
  have hsymm : F.pos.IsSymm := F.pos_isSymm
  constructor
  · intro hloc
    exact isCollusive_iff_symm_and_trans_of_isRefl.mpr ⟨hsymm, hloc.pos_isTrans⟩
  · intro hcol
    have htrans : F.pos.IsTrans := hcol.isTrans_of_isRefl
    intro x y z
    refine ⟨fun ⟨hxy, hyz⟩ ↦ htrans.trans x y z hxy hyz, ?_⟩
    rintro (⟨hxy, hyz⟩ | ⟨hxy, hyz⟩)
    · refine (notMem_pos_iff_mem_neg_of_isCollConnected hcc).mp fun hxz ↦ ?_
      exact F.notMem_neg_of_mem_pos (htrans.trans y x z (F.pos_symm hxy) hxz) hyz
    · refine (notMem_pos_iff_mem_neg_of_isCollConnected hcc).mp fun hxz ↦ ?_
      exact F.notMem_neg_of_mem_pos (htrans.trans x z y hxz (F.pos_symm hyz)) hxy

/-- Collusive characterization of weak balance for a collectively connected symmetric signed frame:
`F.IsWeaklyBalanced ↔ IsCollusive F.pos`. -/
theorem isWeaklyBalanced_iff_isCollusive_of_isCollConnected (F : SignedFrame X)
    (hF : F.IsSymm) (hcc : F.IsCollConnected) :
    F.IsWeaklyBalanced ↔ IsCollusive F.pos :=
  (F.isWeaklyBalanced_iff_isLocalWeakBalanced_of_isCollConnected hF hcc).trans
    (F.isLocalWeakBalanced_iff_isCollusive_of_isCollConnected hcc)

/-- Collusion characterization of local weak balance for a collectively connected signed frame:
`F.IsLocalWeakBalanced ↔ IsCollusion F.pos`. -/
theorem isLocalWeakBalanced_iff_isCollusion_of_isCollConnected (F : SignedFrame X)
    (hcc : F.IsCollConnected) :
    F.IsLocalWeakBalanced ↔ IsCollusion F.pos :=
  (F.isLocalWeakBalanced_iff_isCollusive_of_isCollConnected hcc).trans
    (F.isCollusion_pos_iff_isCollusive).symm

/-- Collusion characterization of weak balance for a collectively connected symmetric signed frame:
`F.IsWeaklyBalanced ↔ IsCollusion F.pos`. -/
theorem isWeaklyBalanced_iff_isCollusion_of_isCollConnected (F : SignedFrame X)
    (hF : F.IsSymm) (hcc : F.IsCollConnected) :
    F.IsWeaklyBalanced ↔ IsCollusion F.pos :=
  (F.isWeaklyBalanced_iff_isLocalWeakBalanced_of_isCollConnected hF hcc).trans
    (F.isLocalWeakBalanced_iff_isCollusion_of_isCollConnected hcc)

end SignedFrame

end CollusionCharacterizations

section ConcreteInstantiationsAndWitnesses

/-- All-positive signed frame on an arbitrary carrier $X$: every pair is in `pos` and `neg = ∅`.
-/
def allPosFrame (X : Type*) : SignedFrame X where
  pos := Set.univ
  neg := ∅
  pos_refl _ := Set.mem_univ _
  pos_symm _ _ _ := Set.mem_univ _
  disjoint _ _ := Or.inr (Set.notMem_empty _)

/-- `allPosFrame X` is symmetric (`IsSymm`). -/
theorem allPosFrame_isSymm (X : Type*) : (allPosFrame X).IsSymm := ⟨fun _ _ h ↦ h⟩

/-- `allPosFrame X` is collectively connected (`IsCollConnected`). -/
theorem allPosFrame_isCollConnected (X : Type*) : (allPosFrame X).IsCollConnected :=
  fun _ _ ↦ Or.inl (Set.mem_univ _)

/-- `allPosFrame X` is locally balanced (and hence strongly and weakly balanced). -/
theorem allPosFrame_isLocalBalanced (X : Type*) : (allPosFrame X).IsLocalBalanced :=
  fun _ _ _ ↦ ⟨fun _ ↦ Set.mem_univ _,
    fun h ↦ h.elim (fun ⟨_, hyz⟩ ↦ False.elim hyz) (fun ⟨hxy, _⟩ ↦ False.elim hxy)⟩

/-- Sharpness of `F.neg.Nonempty`: for any nonempty carrier $X$, `allPosFrame X` is locally
balanced (and both `pos` and `neg` are collusive), yet `neg = ∅` is not a collusion. -/
theorem allPosFrame_not_isCollusion_neg (X : Type*) [Nonempty X] :
    (allPosFrame X).IsLocalBalanced ∧ IsCollusive (allPosFrame X).pos ∧
      IsCollusive (allPosFrame X).neg ∧ ¬ IsCollusion (allPosFrame X).neg := by
  refine ⟨allPosFrame_isLocalBalanced X, fun _ _ _ _ _ _ _ ↦ Set.mem_univ _,
    fun _ _ _ _ h ↦ False.elim h, fun hcol ↦ ?_⟩
  obtain ⟨x⟩ := ‹Nonempty X›; obtain ⟨_, hy⟩ := hcol.isSerial x; exact hy

/-- Concrete finite sharpness witness on `Fin 2` for `F.neg.Nonempty` in the collusion
characterization of strong balance. -/
theorem exists_isLocalBalanced_not_isCollusion_neg :
    ∃ F : SignedFrame (Fin 2),
      F.IsSymm ∧ F.IsCollConnected ∧ F.IsLocalBalanced ∧ ¬ IsCollusion F.neg :=
  ⟨allPosFrame (Fin 2), allPosFrame_isSymm (Fin 2), allPosFrame_isCollConnected (Fin 2),
    allPosFrame_isLocalBalanced (Fin 2), (allPosFrame_not_isCollusion_neg (Fin 2)).2.2.2⟩

/-- Triad configuration `(a)` on `Fin 3` (`0 ↔ x, 1 ↔ y, 2 ↔ z`): all three distinct pairs are
positive (`+ + +`). -/
def fig2a : SignedFrame (Fin 3) := allPosFrame (Fin 3)

/-- Triad configuration `(b)` on `Fin 3` (`0 ↔ x, 1 ↔ y, 2 ↔ z`): `0` and `1` are positive, while
`2` is negatively related to both `0` and `1` (`- - +`). -/
def fig2b : SignedFrame (Fin 3) :=
  SignedFrame.ofSymmNeg {p : Fin 3 × Fin 3 | (p.1 = 2) ≠ (p.2 = 2)}
    ⟨fun _ h ↦ h rfl⟩ ⟨fun _ _ h ↦ h.symm⟩

/-- Triad configuration `(c)` on `Fin 3` (`0 ↔ x, 1 ↔ y, 2 ↔ z`): all distinct pairs are negative
(`- - -`). -/
def fig2c : SignedFrame (Fin 3) :=
  SignedFrame.ofSymmNeg {p : Fin 3 × Fin 3 | p.1 ≠ p.2}
    ⟨fun _ h ↦ h rfl⟩ ⟨fun _ _ h ↦ h.symm⟩

/-- Triad configuration `(d)` on `Fin 3` (`0 ↔ x, 1 ↔ y, 2 ↔ z`): `(0, 2)` and `(1, 2)` are
positive while `(0, 1)` is negative (`+ + -`). -/
def fig2d : SignedFrame (Fin 3) :=
  SignedFrame.ofSymmNeg {p : Fin 3 × Fin 3 | (p.1 = 0 ∧ p.2 = 1) ∨ (p.1 = 1 ∧ p.2 = 0)}
    ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact absurd (h1.symm.trans h2) (by decide)⟩
    ⟨fun _ _ h ↦ by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩⟩

/-- All four triad configurations `fig2a`, `fig2b`, `fig2c`, `fig2d` are collectively connected
symmetric signed frames. -/
theorem fig2_isSymm_and_isCollConnected :
    (fig2a.IsSymm ∧ fig2a.IsCollConnected) ∧ (fig2b.IsSymm ∧ fig2b.IsCollConnected) ∧
    (fig2c.IsSymm ∧ fig2c.IsCollConnected) ∧ (fig2d.IsSymm ∧ fig2d.IsCollConnected) :=
  ⟨⟨allPosFrame_isSymm (Fin 3), allPosFrame_isCollConnected (Fin 3)⟩,
   ⟨SignedFrame.isSymm_ofSymmNeg _ _ _, SignedFrame.isCollConnected_ofSymmNeg _ _ _⟩,
   ⟨SignedFrame.isSymm_ofSymmNeg _ _ _, SignedFrame.isCollConnected_ofSymmNeg _ _ _⟩,
   ⟨SignedFrame.isSymm_ofSymmNeg _ _ _, SignedFrame.isCollConnected_ofSymmNeg _ _ _⟩⟩

/-- Triad `(a)` is locally balanced, strongly balanced, locally weakly balanced, and weakly
balanced. -/
theorem fig2a_balanced :
    fig2a.IsLocalBalanced ∧ fig2a.IsStronglyBalanced ∧
      fig2a.IsLocalWeakBalanced ∧ fig2a.IsWeaklyBalanced := by
  have hloc : fig2a.IsLocalBalanced := allPosFrame_isLocalBalanced (Fin 3)
  have hstr : fig2a.IsStronglyBalanced :=
    (fig2a.isStronglyBalanced_iff_isLocalBalanced_of_isCollConnected
      (allPosFrame_isSymm (Fin 3)) (allPosFrame_isCollConnected (Fin 3))).mpr hloc
  exact ⟨hloc, hstr, hloc.isLocalWeakBalanced, hstr.isWeaklyBalanced⟩

/-- Triad `(b)` is locally balanced, strongly balanced, locally weakly balanced, and weakly
balanced, and both `fig2b.pos` and `fig2b.neg` are collusions. -/
theorem fig2b_balanced :
    fig2b.IsLocalBalanced ∧ fig2b.IsStronglyBalanced ∧
      fig2b.IsLocalWeakBalanced ∧ fig2b.IsWeaklyBalanced ∧
      IsCollusion fig2b.pos ∧ IsCollusion fig2b.neg := by
  have hsymm : fig2b.IsSymm := SignedFrame.isSymm_ofSymmNeg _ _ _
  have hcc : fig2b.IsCollConnected := SignedFrame.isCollConnected_ofSymmNeg _ _ _
  have hloc : fig2b.IsLocalBalanced := fun x y z ↦ by
    simp only [fig2b, SignedFrame.ofSymmNeg_pos, SignedFrame.ofSymmNeg_neg,
      Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
    fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  have hstr := (fig2b.isStronglyBalanced_iff_isLocalBalanced_of_isCollConnected hsymm hcc).mpr hloc
  have hcol := (fig2b.isLocalBalanced_iff_isCollusion_of_isCollConnected hsymm hcc
    ⟨(0, 2), by simp [fig2b]⟩).mp hloc
  exact ⟨hloc, hstr, hloc.isLocalWeakBalanced, hstr.isWeaklyBalanced, hcol.1, hcol.2⟩

/-- Triad `(c)` is locally weakly balanced and weakly balanced (and `fig2c.pos` is a collusion),
but neither locally balanced nor strongly balanced (and `fig2c.neg` is not collusive). -/
theorem fig2c_weaklyBalanced_not_stronglyBalanced :
    fig2c.IsLocalWeakBalanced ∧ fig2c.IsWeaklyBalanced ∧
      ¬ fig2c.IsLocalBalanced ∧ ¬ fig2c.IsStronglyBalanced ∧
      IsCollusion fig2c.pos ∧ ¬ IsCollusive fig2c.neg := by
  have hsymm : fig2c.IsSymm := SignedFrame.isSymm_ofSymmNeg _ _ _
  have hcc : fig2c.IsCollConnected := SignedFrame.isCollConnected_ofSymmNeg _ _ _
  have hwloc : fig2c.IsLocalWeakBalanced := fun x y z ↦ by
    simp only [fig2c, SignedFrame.ofSymmNeg_pos, SignedFrame.ofSymmNeg_neg,
      Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
    fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  have hw := (fig2c.isWeaklyBalanced_iff_isLocalWeakBalanced_of_isCollConnected hsymm hcc).mpr hwloc
  have hnot_loc : ¬ fig2c.IsLocalBalanced := fun hloc ↦ by
    have h02 := hloc.pos_of_neg_neg (by simp [fig2c] : ((0 : Fin 3), (1 : Fin 3)) ∈ fig2c.neg)
      (by simp [fig2c] : ((1 : Fin 3), (2 : Fin 3)) ∈ fig2c.neg)
    simp [fig2c] at h02
  have hnot_str : ¬ fig2c.IsStronglyBalanced := fun hstr ↦ hnot_loc
    ((fig2c.isStronglyBalanced_iff_isLocalBalanced_of_isCollConnected hsymm hcc).mp hstr)
  have hpos_col : IsCollusion fig2c.pos :=
    (fig2c.isLocalWeakBalanced_iff_isCollusion_of_isCollConnected hcc).mp hwloc
  have hneg_not_col : ¬ IsCollusive fig2c.neg := fun hneg ↦
    hnot_loc ((fig2c.isLocalBalanced_iff_isCollusive_of_isCollConnected hsymm hcc).mpr
      ⟨hpos_col.isCollusive, hneg⟩)
  exact ⟨hwloc, hw, hnot_loc, hnot_str, hpos_col, hneg_not_col⟩

/-- Triad `(d)` fails local weak balance, weak balance, local strong balance, and strong balance,
and `fig2d.pos` is not collusive. -/
theorem fig2d_not_weaklyBalanced :
    ¬ fig2d.IsLocalWeakBalanced ∧ ¬ fig2d.IsWeaklyBalanced ∧
      ¬ fig2d.IsLocalBalanced ∧ ¬ fig2d.IsStronglyBalanced ∧ ¬ IsCollusive fig2d.pos := by
  have hsymm : fig2d.IsSymm := SignedFrame.isSymm_ofSymmNeg _ _ _
  have hcc : fig2d.IsCollConnected := SignedFrame.isCollConnected_ofSymmNeg _ _ _
  have hnot_wloc : ¬ fig2d.IsLocalWeakBalanced := fun hwloc ↦ by
    have h01 := hwloc.pos_of_pos_pos (by simp [fig2d] : ((0 : Fin 3), (2 : Fin 3)) ∈ fig2d.pos)
      (by simp [fig2d] : ((2 : Fin 3), (1 : Fin 3)) ∈ fig2d.pos)
    simp [fig2d] at h01
  have hnot_w : ¬ fig2d.IsWeaklyBalanced := fun hw ↦ hnot_wloc
    ((fig2d.isWeaklyBalanced_iff_isLocalWeakBalanced_of_isCollConnected hsymm hcc).mp hw)
  have hnot_loc : ¬ fig2d.IsLocalBalanced := fun hloc ↦ hnot_wloc hloc.isLocalWeakBalanced
  have hnot_str : ¬ fig2d.IsStronglyBalanced := fun hstr ↦ hnot_w hstr.isWeaklyBalanced
  have hnot_col : ¬ IsCollusive fig2d.pos := fun hcol ↦ hnot_wloc
    ((fig2d.isLocalWeakBalanced_iff_isCollusive_of_isCollConnected hcc).mpr hcol)
  exact ⟨hnot_wloc, hnot_w, hnot_loc, hnot_str, hnot_col⟩

/-- The complete bipartite signed frame $K_{2,2}$ on `Fin 4` with parts `{0, 2}` and `{1, 3}`:
`pos` links same-parity vertices and `neg` links opposite-parity vertices. -/
def k22Frame : SignedFrame (Fin 4) :=
  SignedFrame.ofSymmNeg {p : Fin 4 × Fin 4 | p.1.val % 2 ≠ p.2.val % 2}
    ⟨fun _ h ↦ h rfl⟩ ⟨fun _ _ h ↦ h.symm⟩

/-- `k22Frame` is a nonempty-`neg` collectively connected symmetric signed frame that is locally
balanced (and strongly balanced), with both `pos` and `neg` collusions, while `neg` is not
transitive. -/
theorem k22Frame_balanced :
    k22Frame.IsSymm ∧ k22Frame.IsCollConnected ∧ k22Frame.neg.Nonempty ∧
      k22Frame.IsLocalBalanced ∧ k22Frame.IsStronglyBalanced ∧
      IsCollusion k22Frame.pos ∧ IsCollusion k22Frame.neg ∧ ¬ k22Frame.neg.IsTrans := by
  have hsymm : k22Frame.IsSymm := SignedFrame.isSymm_ofSymmNeg _ _ _
  have hcc : k22Frame.IsCollConnected := SignedFrame.isCollConnected_ofSymmNeg _ _ _
  have hneg : k22Frame.neg.Nonempty := ⟨(0, 1), by simp [k22Frame]⟩
  have hloc : k22Frame.IsLocalBalanced := fun x y z ↦ by
    simp only [k22Frame, SignedFrame.ofSymmNeg_pos, SignedFrame.ofSymmNeg_neg,
      Set.mem_compl_iff, Set.mem_ofPred_eq, not_not]
    fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  have hstr : k22Frame.IsStronglyBalanced :=
    (k22Frame.isStronglyBalanced_iff_isLocalBalanced_of_isCollConnected hsymm hcc).mpr hloc
  have hcol := (k22Frame.isLocalBalanced_iff_isCollusion_of_isCollConnected hsymm hcc hneg).mp hloc
  have hnot_trans : ¬ k22Frame.neg.IsTrans := fun ht ↦ by
    have h02 := ht.trans 0 1 2 (by simp [k22Frame] : ((0 : Fin 4), (1 : Fin 4)) ∈ k22Frame.neg)
      (by simp [k22Frame] : ((1 : Fin 4), (2 : Fin 4)) ∈ k22Frame.neg)
    simp [k22Frame] at h02
  exact ⟨hsymm, hcc, hneg, hloc, hstr, hcol.1, hcol.2, hnot_trans⟩

end ConcreteInstantiationsAndWitnesses

end Papers.arxiv_2605_01843
