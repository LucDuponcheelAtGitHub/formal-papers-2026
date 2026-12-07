module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Byrne, Colby Sherwood, Brian Wilmarth,
   "Clean handshake sequences", arXiv:2610.17602 (v2), https://arxiv.org/abs/2610.17602.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Mathlib.Data.Sym.Sym2

/-!
# Handshake Sequences and Contamination States

This module formalizes oriented glove sides, single- and double-gloved handshakes, recursive
contamination updates, and cleanliness from Byrne, Sherwood, and Wilmarth (*Clean handshake
sequences*, `arXiv:2610.17602v2`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2610.17602».Orientation`, `Papers.«arxiv-2610.17602».GloveSide`,
  `Papers.«arxiv-2610.17602».Handshake`: oriented glove sides, single-gloved handshakes
  `x | a ā | y`, and double-gloved handshakes `x | a ā | b̄ b | y` using two distinct gloves.
- `Papers.«arxiv-2610.17602».stepContam`, `Papers.«arxiv-2610.17602».stepIsClean`,
  `Papers.«arxiv-2610.17602».contamAfter`, `Papers.«arxiv-2610.17602».IsCleanFrom`,
  `Papers.«arxiv-2610.17602».IsClean`: recursive contamination sequence and cleanliness predicate.
- `Papers.«arxiv-2610.17602».Handshake.flip`, `Papers.«arxiv-2610.17602».stepContam_flip`,
  `Papers.«arxiv-2610.17602».stepIsClean_flip`: mirror symmetry of handshakes.
- `Papers.«arxiv-2610.17602».IsClean.sublist`,
  `Papers.«arxiv-2610.17602».IsCleanFrom.touchesSide_unique`,
  `Papers.«arxiv-2610.17602».IsClean.ncard_touchedByGlove_le_two`: sublist cleanness and the
  property that in a clean sequence each glove is directly touched by at most two vertices.

## Source correspondence

- `revised.tex` (`arXiv:2610.17602v2`, `\label{glove number}`): `Orientation`, `GloveSide`,
  `Handshake`, `stepContam`, `stepIsClean`, `contamAfter`, `IsCleanFrom`, `IsClean`.
- `revised.tex` (Remark, lines 214–216): `Handshake.flip`, `stepContam_flip`, `stepIsClean_flip`.
- `revised.tex` (Sections 1.2 & 3.5, lines 273, 517–519):
  `IsCleanFrom.touchesSide_unique`, `IsClean.ncard_touchedByGlove_le_two`.

## Formalization notes

- In `revised.tex` (line 165), double-gloved glove choices `C` write `a ≠ b` instead of
  `γ(a) ≠ γ(b)`; allowing `b = ā` makes lines 182–183 inconsistent and contradicts line 367. We
  enforce `a.glove ≠ b.glove` in `Handshake.double`.
-/

@[expose] public section

namespace Papers.arxiv_2610_17602

/-! ### Glove sides and handshakes -/

/-- Orientation of a reversible glove (`neg` corresponds to `-`, `pos` corresponds to `+`). -/
inductive Orientation : Type
  | neg
  | pos
  deriving DecidableEq, Repr

namespace Orientation

/-- Flipping a glove orientation inside out. -/
def flip : Orientation → Orientation
  | neg => pos
  | pos => neg

@[simp] theorem flip_neg : neg.flip = pos := rfl
@[simp] theorem flip_pos : pos.flip = neg := rfl

@[simp] theorem flip_flip (o : Orientation) : o.flip.flip = o := by
  cases o <;> rfl

@[simp] theorem flip_ne_self (o : Orientation) : o.flip ≠ o := by
  cases o <;> decide

@[simp] theorem self_ne_flip (o : Orientation) : o ≠ o.flip := by
  cases o <;> decide

theorem flip_injective : Function.Injective flip := by
  intro a b h
  cases a <;> cases b <;> simp_all

@[simp] theorem flip_inj {a b : Orientation} : a.flip = b.flip ↔ a = b :=
  flip_injective.eq_iff

end Orientation

/-- An oriented glove side `(A, ±)` from glove set `G`. -/
@[ext]
structure GloveSide (G : Type*) where
  /-- The underlying physical glove `γ(a)`. -/
  glove : G
  /-- The orientation (`+` or `-`) of this side. -/
  side : Orientation
  deriving DecidableEq, Repr

namespace GloveSide

variable {G H : Type*}

/-- Positive (`+`) side of glove `g`. -/
def pos (g : G) : GloveSide G := ⟨g, .pos⟩

/-- Negative (`-`) side of glove `g`. -/
def neg (g : G) : GloveSide G := ⟨g, .neg⟩

/-- Flipping a glove side `a` to the opposite side `ā` of the same glove `a.glove`. -/
def flip (a : GloveSide G) : GloveSide G := ⟨a.glove, a.side.flip⟩

@[simp] theorem pos_glove (g : G) : (pos g).glove = g := rfl
@[simp] theorem pos_side (g : G) : (pos g).side = .pos := rfl
@[simp] theorem neg_glove (g : G) : (neg g).glove = g := rfl
@[simp] theorem neg_side (g : G) : (neg g).side = .neg := rfl
@[simp] theorem flip_pos (g : G) : (pos g).flip = neg g := rfl
@[simp] theorem flip_neg (g : G) : (neg g).flip = pos g := rfl

@[simp] theorem flip_glove (a : GloveSide G) : a.flip.glove = a.glove := rfl
@[simp] theorem flip_side (a : GloveSide G) : a.flip.side = a.side.flip := rfl

@[simp] theorem flip_flip (a : GloveSide G) : a.flip.flip = a := by
  ext <;> simp

@[simp] theorem flip_ne_self (a : GloveSide G) : a.flip ≠ a := by
  intro h
  have hs := congrArg side h
  simp at hs

@[simp] theorem self_ne_flip (a : GloveSide G) : a ≠ a.flip :=
  (flip_ne_self a).symm

theorem flip_injective : Function.Injective (flip : GloveSide G → GloveSide G) := by
  intro a b h
  ext
  · simpa using congrArg glove h
  · exact Orientation.flip_injective (congrArg side h)

@[simp] theorem flip_inj {a b : GloveSide G} : a.flip = b.flip ↔ a = b :=
  flip_injective.eq_iff

theorem eq_or_eq_flip_of_glove_eq {a b : GloveSide G} (h : a.glove = b.glove) :
    b = a ∨ b = a.flip := by
  rcases a with ⟨ga, sa⟩
  rcases b with ⟨gb, sb⟩
  simp only at h
  subst h
  cases sa <;> cases sb <;> simp [flip]

theorem glove_ne_of_ne_of_ne_flip {a b : GloveSide G} (h1 : a ≠ b) (h2 : a ≠ b.flip) :
    a.glove ≠ b.glove := by
  intro h
  rcases eq_or_eq_flip_of_glove_eq h.symm with rfl | rfl
  · exact h1 rfl
  · exact h2 rfl

/-- Map a glove side along a function `f : G → H` on gloves. -/
def map (f : G → H) (a : GloveSide G) : GloveSide H := ⟨f a.glove, a.side⟩

@[simp] theorem map_glove (f : G → H) (a : GloveSide G) : (a.map f).glove = f a.glove := rfl
@[simp] theorem map_side (f : G → H) (a : GloveSide G) : (a.map f).side = a.side := rfl
@[simp] theorem map_flip (f : G → H) (a : GloveSide G) : (a.flip).map f = (a.map f).flip := rfl
@[simp] theorem map_id (a : GloveSide G) : a.map id = a := rfl

end GloveSide

/-- A handshake between vertices in `V` using gloves from `G`: either single-gloved
`x | a ā | y` or double-gloved `x | a ā | b̄ b | y` with distinct gloves `a.glove ≠ b.glove`. -/
inductive Handshake (V G : Type*) : Type _
  | single (lhs : V) (a : GloveSide G) (rhs : V)
  | double (lhs : V) (a b : GloveSide G) (hab : a.glove ≠ b.glove) (rhs : V)

namespace Handshake

variable {V W G H : Type*}

/-- Left participant of a handshake. -/
def lhs : Handshake V G → V
  | single x _ _ => x
  | double x _ _ _ _ => x

/-- Right participant of a handshake. -/
def rhs : Handshake V G → V
  | single _ _ y => y
  | double _ _ _ _ y => y

@[simp] theorem lhs_single (x : V) (a : GloveSide G) (y : V) :
    (single x a y).lhs = x := rfl
@[simp] theorem rhs_single (x : V) (a : GloveSide G) (y : V) :
    (single x a y).rhs = y := rfl
@[simp] theorem lhs_double (x : V) (a b : GloveSide G) (hab : a.glove ≠ b.glove) (y : V) :
    (double x a b hab y).lhs = x := rfl
@[simp] theorem rhs_double (x : V) (a b : GloveSide G) (hab : a.glove ≠ b.glove) (y : V) :
    (double x a b hab y).rhs = y := rfl

/-- The unordered pair `{lhs, rhs}` covered by a handshake. -/
def edge (h : Handshake V G) : Sym2 V := s(h.lhs, h.rhs)

theorem edge_def (h : Handshake V G) : h.edge = s(h.lhs, h.rhs) := rfl

@[simp] theorem edge_single (x : V) (a : GloveSide G) (y : V) :
    (single x a y).edge = s(x, y) := rfl

@[simp] theorem edge_double (x : V) (a b : GloveSide G) (hab : a.glove ≠ b.glove) (y : V) :
    (double x a b hab y).edge = s(x, y) := rfl

/-- Predicate distinguishing double-gloved handshakes from single-gloved ones. -/
def IsDouble : Handshake V G → Prop
  | single _ _ _ => False
  | double _ _ _ _ _ => True

@[simp] theorem not_isDouble_single (x : V) (a : GloveSide G) (y : V) :
    ¬ (single x a y).IsDouble := id

@[simp] theorem isDouble_double (x : V) (a b : GloveSide G) (hab : a.glove ≠ b.glove) (y : V) :
    (double x a b hab y).IsDouble := trivial

/-- Mirror image of a handshake (`x | a ā | y ↦ y | ā a | x` and
`x | a ā | b̄ b | y ↦ y | b b̄ | ā a | x`). -/
def flip : Handshake V G → Handshake V G
  | single x a y => single y a.flip x
  | double x a b hab y => double y b a hab.symm x

@[simp] theorem flip_single (x : V) (a : GloveSide G) (y : V) :
    (single x a y).flip = single y a.flip x := rfl

@[simp] theorem flip_double (x : V) (a b : GloveSide G) (hab : a.glove ≠ b.glove) (y : V) :
    (double x a b hab y).flip = double y b a hab.symm x := rfl

@[simp] theorem flip_flip (h : Handshake V G) : h.flip.flip = h := by
  cases h <;> simp

@[simp] theorem edge_flip (h : Handshake V G) : h.flip.edge = h.edge := by
  cases h <;> simp [Sym2.eq_swap]

/-- Set of physical gloves used in a single handshake. -/
def usedGloves : Handshake V G → Set G
  | single _ a _ => {a.glove}
  | double _ a b _ _ => {a.glove, b.glove}

@[simp] theorem usedGloves_single (x : V) (a : GloveSide G) (y : V) :
    (single x a y).usedGloves = {a.glove} := rfl

@[simp] theorem usedGloves_double (x : V) (a b : GloveSide G) (hab : a.glove ≠ b.glove) (y : V) :
    (double x a b hab y).usedGloves = {a.glove, b.glove} := rfl

theorem usedGloves_finite (h : Handshake V G) : h.usedGloves.Finite := by
  cases h with
  | single _ a _ => exact Set.finite_singleton _
  | double _ a b _ _ => exact (Set.finite_singleton _).insert _

/-- Predicate that vertex `v` directly touches glove side `s` during handshake `h`. -/
def TouchesSide : Handshake V G → V → GloveSide G → Prop
  | single x a y, v, s => (v = x ∧ s = a) ∨ (v = y ∧ s = a.flip)
  | double x a b _ y, v, s => (v = x ∧ s = a) ∨ (v = y ∧ s = b)

@[simp] theorem touchesSide_single (x : V) (a : GloveSide G) (y v : V) (s : GloveSide G) :
    (single x a y).TouchesSide v s ↔ (v = x ∧ s = a) ∨ (v = y ∧ s = a.flip) := Iff.rfl

@[simp] theorem touchesSide_double (x : V) (a b : GloveSide G) (hab : a.glove ≠ b.glove)
    (y v : V) (s : GloveSide G) :
    (double x a b hab y).TouchesSide v s ↔ (v = x ∧ s = a) ∨ (v = y ∧ s = b) := Iff.rfl

@[simp] theorem touchesSide_flip (h : Handshake V G) (v : V) (s : GloveSide G) :
    h.flip.TouchesSide v s ↔ h.TouchesSide v s := by
  cases h <;> simp [or_comm]

/-- Predicate that vertex `v` directly touches physical glove `g` during handshake `h`. -/
def TouchesGlove (h : Handshake V G) (v : V) (g : G) : Prop :=
  ∃ s : GloveSide G, s.glove = g ∧ h.TouchesSide v s

theorem touchesGlove_iff_single (x : V) (a : GloveSide G) (y v : V) (g : G) :
    (single x a y).TouchesGlove v g ↔ (v = x ∨ v = y) ∧ g = a.glove := by
  simp only [TouchesGlove, touchesSide_single]
  constructor
  · rintro ⟨s, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
  · rintro ⟨rfl | rfl, rfl⟩
    · exact ⟨a, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨a.flip, rfl, Or.inr ⟨rfl, rfl⟩⟩

theorem touchesGlove_iff_double (x : V) (a b : GloveSide G) (hab : a.glove ≠ b.glove)
    (y v : V) (g : G) :
    (double x a b hab y).TouchesGlove v g ↔ (v = x ∧ g = a.glove) ∨ (v = y ∧ g = b.glove) := by
  simp only [TouchesGlove, touchesSide_double]
  constructor
  · rintro ⟨s, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨a, rfl, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨b, rfl, Or.inr ⟨rfl, rfl⟩⟩

theorem touchesGlove_mem_usedGloves {h : Handshake V G} {v : V} {g : G}
    (ht : h.TouchesGlove v g) : g ∈ h.usedGloves := by
  cases h with
  | single x a y =>
    rw [touchesGlove_iff_single] at ht
    simp [ht.2]
  | double x a b hab y =>
    rw [touchesGlove_iff_double] at ht
    rcases ht with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

theorem exists_touchesGlove_of_mem_edge {h : Handshake V G} {v : V} (hv : v ∈ h.edge) :
    ∃ g : G, h.TouchesGlove v g := by
  cases h with
  | single x a y =>
    simp only [edge_single, Sym2.mem_iff] at hv
    exact ⟨a.glove, (touchesGlove_iff_single x a y v a.glove).mpr ⟨hv, rfl⟩⟩
  | double x a b hab y =>
    simp only [edge_double, Sym2.mem_iff] at hv
    rcases hv with rfl | rfl
    · exact ⟨a.glove, (touchesGlove_iff_double _ _ _ _ _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩
    · exact ⟨b.glove, (touchesGlove_iff_double _ _ _ _ _ _ _).mpr (Or.inr ⟨rfl, rfl⟩)⟩

/-- Map vertices along `fv : V → W` and gloves along an injection `fg : G → H`. -/
def map (fv : V → W) {fg : G → H} (hfg : Function.Injective fg) :
    Handshake V G → Handshake W H
  | single x a y => single (fv x) (a.map fg) (fv y)
  | double x a b hab y =>
      double (fv x) (a.map fg) (b.map fg) (fun heq ↦ hab (hfg heq)) (fv y)

@[simp] theorem map_lhs (fv : V → W) {fg : G → H} (hfg : Function.Injective fg)
    (h : Handshake V G) : (h.map fv hfg).lhs = fv h.lhs := by
  cases h <;> rfl

@[simp] theorem map_rhs (fv : V → W) {fg : G → H} (hfg : Function.Injective fg)
    (h : Handshake V G) : (h.map fv hfg).rhs = fv h.rhs := by
  cases h <;> rfl

@[simp] theorem map_edge (fv : V → W) {fg : G → H} (hfg : Function.Injective fg)
    (h : Handshake V G) : (h.map fv hfg).edge = Sym2.map fv h.edge := by
  cases h <;> rfl

@[simp] theorem usedGloves_map (fv : V → W) {fg : G → H} (hfg : Function.Injective fg)
    (h : Handshake V G) : (h.map fv hfg).usedGloves = fg '' h.usedGloves := by
  cases h <;> simp [usedGloves, map]

end Handshake

/-! ### Contamination sequence and cleanliness -/

section Contamination

variable {V G : Type*}

/-- Contamination assignment mapping each oriented glove side to its set of germs. -/
abbrev ContamState (V G : Type*) := GloveSide G → Set V

/-- Single-step contamination update `t ↦ t'` across handshake `h`. -/
def stepContam (t : ContamState V G) : Handshake V G → ContamState V G
  | .single x a y => fun c ↦ {v |
      v ∈ t c ∨ (c = a ∧ v = x) ∨ (c = a.flip ∧ v = y)}
  | .double x a b _ y => fun c ↦ {v |
      (c ≠ a.flip ∧ c ≠ b.flip ∧ v ∈ t c) ∨
      (c = a ∧ v = x) ∨
      (c = b ∧ v = y) ∨
      ((c = a.flip ∨ c = b.flip) ∧ (v ∈ t a.flip ∨ v ∈ t b.flip))}

@[simp] theorem mem_stepContam_single (t : ContamState V G) (x : V) (a : GloveSide G) (y : V)
    (c : GloveSide G) (v : V) :
    v ∈ stepContam t (.single x a y) c ↔
      v ∈ t c ∨ (c = a ∧ v = x) ∨ (c = a.flip ∧ v = y) := Iff.rfl

@[simp] theorem mem_stepContam_double (t : ContamState V G) (x : V) (a b : GloveSide G)
    (hab : a.glove ≠ b.glove) (y : V) (c : GloveSide G) (v : V) :
    v ∈ stepContam t (.double x a b hab y) c ↔
      (c ≠ a.flip ∧ c ≠ b.flip ∧ v ∈ t c) ∨
      (c = a ∧ v = x) ∨
      (c = b ∧ v = y) ∨
      ((c = a.flip ∨ c = b.flip) ∧ (v ∈ t a.flip ∨ v ∈ t b.flip)) := Iff.rfl

@[simp] theorem stepContam_single_left (t : ContamState V G) (x : V) (a : GloveSide G) (y : V) :
    stepContam t (.single x a y) a = t a ∪ {x} := by
  ext v
  simp only [mem_stepContam_single, Set.mem_union, Set.mem_singleton_iff,
    GloveSide.self_ne_flip, true_and, false_and, or_false]

@[simp] theorem stepContam_single_right (t : ContamState V G) (x : V) (a : GloveSide G) (y : V) :
    stepContam t (.single x a y) a.flip = t a.flip ∪ {y} := by
  ext v
  simp only [mem_stepContam_single, Set.mem_union, Set.mem_singleton_iff,
    GloveSide.flip_ne_self, true_and, false_and, false_or]

@[simp] theorem stepContam_single_other (t : ContamState V G) (x : V) (a : GloveSide G) (y : V)
    {c : GloveSide G} (hca : c ≠ a) (hcaf : c ≠ a.flip) :
    stepContam t (.single x a y) c = t c := by
  ext v
  simp [hca, hcaf]

theorem stepContam_single_other_glove (t : ContamState V G) (x : V) (a : GloveSide G) (y : V)
    {c : GloveSide G} (hcg : c.glove ≠ a.glove) :
    stepContam t (.single x a y) c = t c :=
  stepContam_single_other t x a y
    (fun h ↦ hcg (congrArg GloveSide.glove h))
    (fun h ↦ hcg (by simpa using congrArg GloveSide.glove h))

private lemma double_sides_disjoint {a b : GloveSide G} (hab : a.glove ≠ b.glove) :
    a ≠ b ∧ a ≠ b.flip ∧ a.flip ≠ b ∧ a.flip ≠ b.flip :=
  ⟨fun h ↦ hab (congrArg GloveSide.glove h),
   fun h ↦ hab (by simpa using congrArg GloveSide.glove h),
   fun h ↦ hab (by simpa using congrArg GloveSide.glove h),
   fun h ↦ hab (by simpa using congrArg GloveSide.glove h)⟩

@[simp] theorem stepContam_double_left (t : ContamState V G) (x : V) (a b : GloveSide G)
    (hab : a.glove ≠ b.glove) (y : V) :
    stepContam t (.double x a b hab y) a = t a ∪ {x} := by
  have ⟨h1, h2, _, _⟩ := double_sides_disjoint hab
  ext v
  simp only [mem_stepContam_double, Set.mem_union, Set.mem_singleton_iff,
    GloveSide.self_ne_flip, ne_eq, not_false_eq_true, h2, true_and, h1, false_and, or_false]

@[simp] theorem stepContam_double_right (t : ContamState V G) (x : V) (a b : GloveSide G)
    (hab : a.glove ≠ b.glove) (y : V) :
    stepContam t (.double x a b hab y) b = t b ∪ {y} := by
  have ⟨h1, _, h3, _⟩ := double_sides_disjoint hab
  ext v
  simp only [mem_stepContam_double, Set.mem_union, Set.mem_singleton_iff,
    GloveSide.self_ne_flip, ne_eq, not_false_eq_true, h3.symm, h1.symm, true_and, false_and,
    false_or, or_false]

@[simp] theorem stepContam_double_mid_left (t : ContamState V G) (x : V) (a b : GloveSide G)
    (hab : a.glove ≠ b.glove) (y : V) :
    stepContam t (.double x a b hab y) a.flip = t a.flip ∪ t b.flip := by
  have ⟨_, _, h3, _⟩ := double_sides_disjoint hab
  ext v
  simp [h3, GloveSide.flip_ne_self]

@[simp] theorem stepContam_double_mid_right (t : ContamState V G) (x : V) (a b : GloveSide G)
    (hab : a.glove ≠ b.glove) (y : V) :
    stepContam t (.double x a b hab y) b.flip = t a.flip ∪ t b.flip := by
  have ⟨_, h2, _, _⟩ := double_sides_disjoint hab
  ext v
  simp [h2.symm, GloveSide.flip_ne_self]

@[simp] theorem stepContam_double_other (t : ContamState V G) (x : V) (a b : GloveSide G)
    (hab : a.glove ≠ b.glove) (y : V) {c : GloveSide G}
    (hca : c ≠ a) (hcb : c ≠ b) (hcaf : c ≠ a.flip) (hcbf : c ≠ b.flip) :
    stepContam t (.double x a b hab y) c = t c := by
  ext v
  simp [hca, hcb, hcaf, hcbf]

theorem stepContam_double_other_glove (t : ContamState V G) (x : V) (a b : GloveSide G)
    (hab : a.glove ≠ b.glove) (y : V) {c : GloveSide G}
    (hca : c.glove ≠ a.glove) (hcb : c.glove ≠ b.glove) :
    stepContam t (.double x a b hab y) c = t c :=
  stepContam_double_other t x a b hab y
    (fun h ↦ hca (congrArg GloveSide.glove h))
    (fun h ↦ hcb (congrArg GloveSide.glove h))
    (fun h ↦ hca (by simpa using congrArg GloveSide.glove h))
    (fun h ↦ hcb (by simpa using congrArg GloveSide.glove h))

theorem stepContam_other_of_notMem_usedGloves (t : ContamState V G) (h : Handshake V G)
    {c : GloveSide G} (hc : c.glove ∉ h.usedGloves) :
    stepContam t h c = t c := by
  cases h with
  | single x a y =>
    exact stepContam_single_other_glove t x a y (by simpa using hc)
  | double x a b hab y =>
    simp only [Handshake.usedGloves_double, Set.mem_insert_iff, Set.mem_singleton_iff,
      not_or] at hc
    exact stepContam_double_other_glove t x a b hab y hc.1 hc.2

/-- Replacing a handshake by its mirror image does not change the contamination update. -/
@[simp] theorem stepContam_flip (t : ContamState V G) (h : Handshake V G) :
    stepContam t h.flip = stepContam t h := by
  funext c
  cases h with
  | single x a y =>
    by_cases hca : c = a
    · subst hca
      have h1 : stepContam t (Handshake.single y c.flip x) c = t c ∪ {x} := by
        simpa using stepContam_single_right t y c.flip x
      rw [Handshake.flip_single, h1, stepContam_single_left]
    · by_cases hcaf : c = a.flip
      · subst hcaf
        rw [Handshake.flip_single, stepContam_single_left, stepContam_single_right]
      · simp [hca, hcaf]
  | double x a b hab y =>
    by_cases hca : c = a
    · subst hca; simp
    · by_cases hcb : c = b
      · subst hcb; simp
      · by_cases hcaf : c = a.flip
        · subst hcaf; simp [Set.union_comm]
        · by_cases hcbf : c = b.flip
          · subst hcbf; simp [Set.union_comm]
          · simp [hca, hcb, hcaf, hcbf]

theorem subset_stepContam (t : ContamState V G) (h : Handshake V G) (c : GloveSide G) :
    t c ⊆ stepContam t h c := by
  intro v hv
  cases h with
  | single x a y =>
    rw [mem_stepContam_single]
    exact Or.inl hv
  | double x a b hab y =>
    rw [mem_stepContam_double]
    by_cases h1 : c = a.flip
    · subst h1; exact Or.inr (Or.inr (Or.inr ⟨Or.inl rfl, Or.inl hv⟩))
    · by_cases h2 : c = b.flip
      · subst h2; exact Or.inr (Or.inr (Or.inr ⟨Or.inr rfl, Or.inr hv⟩))
      · exact Or.inl ⟨h1, h2, hv⟩

theorem stepContam_mono {t₁ t₂ : ContamState V G} (hle : ∀ c, t₁ c ⊆ t₂ c)
    (h : Handshake V G) (c : GloveSide G) :
    stepContam t₁ h c ⊆ stepContam t₂ h c := by
  intro v hv
  cases h with
  | single x a y =>
    rw [mem_stepContam_single] at hv ⊢
    rcases hv with hv | hv | hv
    · exact Or.inl (hle c hv)
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr hv)
  | double x a b hab y =>
    rw [mem_stepContam_double] at hv ⊢
    rcases hv with ⟨h1, h2, hv⟩ | hv | hv | ⟨h1, hv⟩
    · exact Or.inl ⟨h1, h2, hle c hv⟩
    · exact Or.inr (Or.inl hv)
    · exact Or.inr (Or.inr (Or.inl hv))
    · exact Or.inr (Or.inr (Or.inr ⟨h1, hv.elim (fun h' ↦ Or.inl (hle _ h'))
        (fun h' ↦ Or.inr (hle _ h'))⟩))

/-- Whether handshake `h` is clean given pre-handshake contamination state `t`. -/
def stepIsClean (t : ContamState V G) : Handshake V G → Prop
  | .single x a y => t a ⊆ {x} ∧ t a.flip ⊆ {y}
  | .double x a b _ y => t a ⊆ {x} ∧ t b ⊆ {y}

@[simp] theorem stepIsClean_single (t : ContamState V G) (x : V) (a : GloveSide G) (y : V) :
    stepIsClean t (.single x a y) ↔ t a ⊆ {x} ∧ t a.flip ⊆ {y} := Iff.rfl

@[simp] theorem stepIsClean_double (t : ContamState V G) (x : V) (a b : GloveSide G)
    (hab : a.glove ≠ b.glove) (y : V) :
    stepIsClean t (.double x a b hab y) ↔ t a ⊆ {x} ∧ t b ⊆ {y} := Iff.rfl

/-- Replacing a handshake by its mirror image preserves cleanliness. -/
@[simp] theorem stepIsClean_flip (t : ContamState V G) (h : Handshake V G) :
    stepIsClean t h.flip ↔ stepIsClean t h := by
  cases h <;> simp [and_comm]

theorem stepIsClean_mono {t₁ t₂ : ContamState V G} (hle : ∀ c, t₁ c ⊆ t₂ c)
    {h : Handshake V G} (hc : stepIsClean t₂ h) : stepIsClean t₁ h := by
  cases h with
  | single x a y => exact ⟨(hle a).trans hc.1, (hle a.flip).trans hc.2⟩
  | double x a b hab y => exact ⟨(hle a).trans hc.1, (hle b).trans hc.2⟩

theorem stepIsClean_touchesSide {t : ContamState V G} {h : Handshake V G}
    (hc : stepIsClean t h) {v : V} {s : GloveSide G} (hts : h.TouchesSide v s) :
    t s ⊆ {v} := by
  cases h with
  | single x a y =>
    rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hc.1
    · exact hc.2
  | double x a b hab y =>
    rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hc.1
    · exact hc.2

theorem touchesSide_mem_stepContam {t : ContamState V G} {h : Handshake V G}
    {v : V} {s : GloveSide G} (hts : h.TouchesSide v s) :
    v ∈ stepContam t h s := by
  cases h with
  | single x a y =>
    rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  | double x a b hab y =>
    rcases hts with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- Contamination state obtained after executing a list `l` of handshakes starting from `t₀`. -/
def contamAfter (t₀ : ContamState V G) (l : List (Handshake V G)) : ContamState V G :=
  l.foldl stepContam t₀

@[simp] theorem contamAfter_nil (t₀ : ContamState V G) :
    contamAfter t₀ [] = t₀ := rfl

@[simp] theorem contamAfter_cons (t₀ : ContamState V G) (h : Handshake V G)
    (hs : List (Handshake V G)) :
    contamAfter t₀ (h :: hs) = contamAfter (stepContam t₀ h) hs := rfl

@[simp] theorem contamAfter_append (t₀ : ContamState V G) (l₁ l₂ : List (Handshake V G)) :
    contamAfter t₀ (l₁ ++ l₂) = contamAfter (contamAfter t₀ l₁) l₂ :=
  List.foldl_append

theorem subset_contamAfter (t₀ : ContamState V G) (l : List (Handshake V G)) (c : GloveSide G) :
    t₀ c ⊆ contamAfter t₀ l c := by
  induction l generalizing t₀ with
  | nil => exact Set.Subset.rfl
  | cons h hs ih =>
    exact (subset_stepContam t₀ h c).trans (ih (stepContam t₀ h))

theorem contamAfter_mono {t₁ t₂ : ContamState V G} (hle : ∀ c, t₁ c ⊆ t₂ c)
    (l : List (Handshake V G)) (c : GloveSide G) :
    contamAfter t₁ l c ⊆ contamAfter t₂ l c := by
  induction l generalizing t₁ t₂ with
  | nil => exact hle c
  | cons h hs ih => exact ih (stepContam_mono hle h)

theorem contamAfter_eq_of_forall_notMem (t₀ : ContamState V G) (l : List (Handshake V G))
    {c : GloveSide G} (hc : ∀ h ∈ l, c.glove ∉ h.usedGloves) :
    contamAfter t₀ l c = t₀ c := by
  induction l generalizing t₀ with
  | nil => rfl
  | cons h hs ih =>
    rw [contamAfter_cons, ih _ (fun h' hh' ↦ hc h' (List.mem_cons_of_mem h hh')),
      stepContam_other_of_notMem_usedGloves _ _ (hc h List.mem_cons_self)]

/-- Cleanliness of a handshake list starting from an initial contamination state `t₀`. -/
def IsCleanFrom (t₀ : ContamState V G) : List (Handshake V G) → Prop
  | [] => True
  | h :: hs => stepIsClean t₀ h ∧ IsCleanFrom (stepContam t₀ h) hs

@[simp] theorem isCleanFrom_nil (t₀ : ContamState V G) : IsCleanFrom t₀ [] ↔ True := Iff.rfl

@[simp] theorem isCleanFrom_cons (t₀ : ContamState V G) (h : Handshake V G)
    (hs : List (Handshake V G)) :
    IsCleanFrom t₀ (h :: hs) ↔ stepIsClean t₀ h ∧ IsCleanFrom (stepContam t₀ h) hs := Iff.rfl

@[simp] theorem isCleanFrom_append (t₀ : ContamState V G) (l₁ l₂ : List (Handshake V G)) :
    IsCleanFrom t₀ (l₁ ++ l₂) ↔ IsCleanFrom t₀ l₁ ∧ IsCleanFrom (contamAfter t₀ l₁) l₂ := by
  induction l₁ generalizing t₀ with
  | nil => simp
  | cons h hs ih => simp [ih, and_assoc]

theorem isCleanFrom_mono {t₁ t₂ : ContamState V G} (hle : ∀ c, t₁ c ⊆ t₂ c)
    {l : List (Handshake V G)} (hc : IsCleanFrom t₂ l) : IsCleanFrom t₁ l := by
  induction l generalizing t₁ t₂ with
  | nil => trivial
  | cons h hs ih =>
    exact ⟨stepIsClean_mono hle hc.1, ih (stepContam_mono hle h) hc.2⟩

theorem IsCleanFrom.sublist {t₀ : ContamState V G} {l₁ l₂ : List (Handshake V G)}
    (hsub : l₁.Sublist l₂) (hc : IsCleanFrom t₀ l₂) : IsCleanFrom t₀ l₁ := by
  induction hsub generalizing t₀ with
  | slnil => trivial
  | cons a _ ih => exact isCleanFrom_mono (subset_stepContam t₀ a) (ih hc.2)
  | cons_cons _ _ ih => exact ⟨hc.1, ih hc.2⟩

/-- Cleanliness of a handshake list starting from all-empty contamination. -/
def IsClean (l : List (Handshake V G)) : Prop := IsCleanFrom (fun _ ↦ ∅) l

theorem isClean_def (l : List (Handshake V G)) : IsClean l = IsCleanFrom (fun _ ↦ ∅) l := rfl

@[simp] theorem isClean_nil : IsClean ([] : List (Handshake V G)) := trivial

theorem IsClean.sublist {l₁ l₂ : List (Handshake V G)}
    (hsub : l₁.Sublist l₂) (hc : IsClean l₂) : IsClean l₁ :=
  IsCleanFrom.sublist hsub hc

theorem IsCleanFrom.touchesSide_unique {t₀ : ContamState V G} {l : List (Handshake V G)}
    (hc : IsCleanFrom t₀ l) {h₁ h₂ : Handshake V G} (hh₁ : h₁ ∈ l) (hh₂ : h₂ ∈ l)
    {v₁ v₂ : V} {s : GloveSide G} (ht₁ : h₁.TouchesSide v₁ s) (ht₂ : h₂.TouchesSide v₂ s) :
    v₁ = v₂ := by
  induction l generalizing t₀ with
  | nil => cases hh₁
  | cons a hs ih =>
    simp only [List.mem_cons] at hh₁ hh₂
    rcases hh₁ with rfl | hh₁ <;> rcases hh₂ with rfl | hh₂
    · cases h₂ with
      | single x side y =>
        rcases ht₁ with ⟨rfl, hs1⟩ | ⟨rfl, hs1⟩ <;> rcases ht₂ with ⟨rfl, hs2⟩ | ⟨rfl, hs2⟩
        · rfl
        · exact (GloveSide.self_ne_flip side (hs1.symm.trans hs2)).elim
        · exact (GloveSide.flip_ne_self side (hs1.symm.trans hs2)).elim
        · rfl
      | double x a b hab y =>
        rcases ht₁ with ⟨rfl, hs1⟩ | ⟨rfl, hs1⟩ <;> rcases ht₂ with ⟨rfl, hs2⟩ | ⟨rfl, hs2⟩
        · rfl
        · exact (hab (congrArg GloveSide.glove (hs1.symm.trans hs2))).elim
        · exact (hab (congrArg GloveSide.glove (hs2.symm.trans hs1))).elim
        · rfl
    · have hmem : v₁ ∈ stepContam t₀ h₁ s := touchesSide_mem_stepContam ht₁
      clear ih
      suffices ∀ (t : ContamState V G) (k : List (Handshake V G)),
          IsCleanFrom t k → h₂ ∈ k → v₁ ∈ t s → v₁ = v₂ from
        this _ hs hc.2 hh₂ hmem
      intro t k hck hh2k hv1t
      induction k generalizing t with
      | nil => cases hh2k
      | cons b ks ihk =>
        rcases List.mem_cons.mp hh2k with rfl | hh2ks
        · exact Set.mem_singleton_iff.mp (stepIsClean_touchesSide hck.1 ht₂ hv1t)
        · exact ihk _ hck.2 hh2ks (subset_stepContam t b s hv1t)
    · have hmem : v₂ ∈ stepContam t₀ h₂ s := touchesSide_mem_stepContam ht₂
      clear ih
      suffices ∀ (t : ContamState V G) (k : List (Handshake V G)),
          IsCleanFrom t k → h₁ ∈ k → v₂ ∈ t s → v₁ = v₂ from
        this _ hs hc.2 hh₁ hmem
      intro t k hck hh1k hv2t
      induction k generalizing t with
      | nil => cases hh1k
      | cons b ks ihk =>
        rcases List.mem_cons.mp hh1k with rfl | hh1ks
        · exact (Set.mem_singleton_iff.mp (stepIsClean_touchesSide hck.1 ht₁ hv2t)).symm
        · exact ihk _ hck.2 hh1ks (subset_stepContam t b s hv2t)
    · exact ih hc.2 hh₁ hh₂

/-- In a clean handshake list, every physical glove `g` is directly touched by at most 2 vertices
(at most one on its `+` side and at most one on its `-` side). -/
theorem IsClean.ncard_touchedByGlove_le_two {l : List (Handshake V G)} (hc : IsClean l) (g : G) :
    {v : V | ∃ h ∈ l, h.TouchesGlove v g}.ncard ≤ 2 := by
  classical
  let S : Set V := {v : V | ∃ h ∈ l, h.TouchesGlove v g}
  have hsub : S ⊆ {v : V | ∃ h ∈ l, h.TouchesSide v (.pos g)} ∪
      {v : V | ∃ h ∈ l, h.TouchesSide v (.neg g)} := by
    rintro v ⟨h, hhl, s, rfl, hts⟩
    cases hs : s.side
    · right
      have hseq : s = .neg s.glove := by ext <;> simp [hs]
      exact ⟨h, hhl, hseq ▸ hts⟩
    · left
      have hseq : s = .pos s.glove := by ext <;> simp [hs]
      exact ⟨h, hhl, hseq ▸ hts⟩
  have hsub_pos : Set.Subsingleton {v : V | ∃ h ∈ l, h.TouchesSide v (.pos g)} := by
    rintro v₁ ⟨h₁, hh₁, ht₁⟩ v₂ ⟨h₂, hh₂, ht₂⟩
    exact hc.touchesSide_unique hh₁ hh₂ ht₁ ht₂
  have hsub_neg : Set.Subsingleton {v : V | ∃ h ∈ l, h.TouchesSide v (.neg g)} := by
    rintro v₁ ⟨h₁, hh₁, ht₁⟩ v₂ ⟨h₂, hh₂, ht₂⟩
    exact hc.touchesSide_unique hh₁ hh₂ ht₁ ht₂
  have hfin : ({v : V | ∃ h ∈ l, h.TouchesSide v (.pos g)} ∪
      {v : V | ∃ h ∈ l, h.TouchesSide v (.neg g)}).Finite :=
    hsub_pos.finite.union hsub_neg.finite
  calc S.ncard
      ≤ ({v : V | ∃ h ∈ l, h.TouchesSide v (.pos g)} ∪
          {v : V | ∃ h ∈ l, h.TouchesSide v (.neg g)}).ncard := Set.ncard_le_ncard hsub hfin
    _ ≤ {v : V | ∃ h ∈ l, h.TouchesSide v (.pos g)}.ncard +
          {v : V | ∃ h ∈ l, h.TouchesSide v (.neg g)}.ncard := Set.ncard_union_le _ _
    _ ≤ 1 + 1 := add_le_add ((Set.ncard_le_one hsub_pos.finite).mpr hsub_pos)
        ((Set.ncard_le_one hsub_neg.finite).mpr hsub_neg)
    _ = 2 := rfl

end Contamination

end Papers.arxiv_2610_17602
