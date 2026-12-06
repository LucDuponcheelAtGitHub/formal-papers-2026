module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abilio Rodrigues, Marcelo E. Coniglio,
   "Positive, Negative, and Reliable Information in a First-Order Logic of Evidence and Truth",
   arXiv:2604.18526 (v1), https://arxiv.org/abs/2604.18526. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Fintype.Order
public import Mathlib.Order.BooleanAlgebra.Defs

/-!
# Six-Valued Twist Structure for $LET_F^+$ and $QLET_F^+$

This module formalizes the six-valued twist structure $\mathcal{M} = \langle \mathsf{B}, \mathrm{D},
\mathcal{O} \rangle$ over the two-element Boolean algebra $\mathcal{B}_2 = \{0, 1\}$ (`Bool`), its
designated and non-designated subsets, its truth-functional propositional connectives and truth
tables, and its infinitary complete-Boolean-algebra quantifier operations for the first-order logic
of evidence and truth $QLET_F^+$.

## Main declarations

- `IsSnapshot`: snapshot predicate on `Bool × Bool × Bool`, requiring `z.2.2 ≤ z.1 ⊔ z.2.1` and
  `z.1 ⊓ z.2.1 ⊓ z.2.2 = false`.
- `TwistVal`: the six-element subtype of valid snapshots over `Bool`, equipped with coordinate
  projections `pos`, `neg`, `rel`, `toTriple`, and `Fintype` structure of cardinality `6`.
- `TwistVal.valT`, `TwistVal.valT0`, `TwistVal.valB`, `TwistVal.valN`, `TwistVal.valF0`,
  `TwistVal.valF`: the six canonical semantic values $(1, 0, 1)$, $(1, 0, 0)$, $(1, 1, 0)$,
  $(0, 0, 0)$, $(0, 1, 0)$, $(0, 1, 1)$.
- `TwistVal.IsDesignated`, `TwistVal.designatedSet`, `TwistVal.IsNonDesignated`,
  `TwistVal.nonDesignatedSet`: designated and non-designated semantic value sets.
- `TwistVal.and`, `TwistVal.or`, `TwistVal.negOp`, `TwistVal.conOp`: the twist algebra connectives
  $\tilde{\land}$, $\tilde{\lor}$, $\tilde{\neg}$, $\tilde{\circ}$, together with their
  singleton-set characterizations, algebraic identities, and complete truth tables.
- `TwistVal.forallOp`, `TwistVal.existsOp`: infinitary universal and existential quantifier
  operations via complete-lattice infima and suprema in `Bool`, together with their coordinate
  truth characterizations.

## Source correspondence

`QLETF+.tex`:
- **Section 2.3** (lines 469–736):
  - **Definition 2.5** (items i–iii, clauses `(1)`–`(4)` and `(1')`–`(4')`, and line 632 exclusion
    of `(0, 0, 1)` and `(1, 1, 1)`): `IsSnapshot`, `not_isSnapshot_false_false_true`,
    `not_isSnapshot_true_true_true`, `TwistVal`, `TwistVal.valT`, `TwistVal.valT0`,
    `TwistVal.valB`, `TwistVal.valN`, `TwistVal.valF0`, `TwistVal.valF`, `TwistVal.cases_six`,
    `TwistVal.univ_eq`, `TwistVal.card_eq_six`, `TwistVal.IsDesignated`, `TwistVal.designatedSet`,
    `TwistVal.designatedSet_eq`, `TwistVal.IsNonDesignated`, `TwistVal.nonDesignatedSet`,
    `TwistVal.nonDesignatedSet_eq`, `TwistVal.and`, `TwistVal.or`, `TwistVal.negOp`,
    `TwistVal.conOp`, `TwistVal.setOf_and_spec_eq_singleton`,
    `TwistVal.setOf_or_spec_eq_singleton`, `TwistVal.setOf_negOp_spec_eq_singleton`,
    `TwistVal.setOf_conOp_spec_eq_singleton`.
  - **Definition 2.6** (four truth tables on lines 678–732):
    `TwistVal.and_valT_valT` through `TwistVal.and_valF_valF`,
    `TwistVal.or_valT_valT` through `TwistVal.or_valF_valF`,
    `TwistVal.negOp_valT` through `TwistVal.negOp_valF`,
    `TwistVal.conOp_valT` through `TwistVal.conOp_valF`.
- **Section 4.2** (lines 2021–2045 and 2182–2219):
  - **Definition 4.6** (quantifier clauses `(6)` and `(7)`):
    `TwistVal.forallOp`, `TwistVal.existsOp`, `TwistVal.pos_forallOp_eq_sInf`,
    `TwistVal.neg_forallOp_eq_sSup`, `TwistVal.rel_forallOp_eq_sInf_sup_sSup`,
    `TwistVal.pos_existsOp_eq_sSup`, `TwistVal.neg_existsOp_eq_sInf`,
    `TwistVal.rel_existsOp_eq_sInf_sup_sSup`.
  - **Lemma 4.9** (items (i) and (ii)):
    `TwistVal.rel_forallOp_eq_true_iff`, `TwistVal.rel_existsOp_eq_true_iff`.
-/

public section

namespace Papers.arxiv_2604_18526

/-! ### 1. Twist Structure Carrier (`IsSnapshot` and `TwistVal`) -/

/-- A triple `z = (z₁, z₂, z₃)` over the two-element Boolean algebra `Bool` is a valid snapshot
when `z₃ ≤ z₁ ⊔ z₂` and `z₁ ⊓ z₂ ⊓ z₃ = false`. -/
@[expose] def IsSnapshot (z : Bool × Bool × Bool) : Prop :=
  (z.2.2 ≤ (z.1 ⊔ z.2.1)) ∧ (z.1 ⊓ z.2.1 ⊓ z.2.2 = false)

/-- Explicit unfolding equation for `IsSnapshot` in Boolean lattice operations. -/
theorem isSnapshot_def (z : Bool × Bool × Bool) :
    IsSnapshot z = ((z.2.2 ≤ (z.1 ⊔ z.2.1)) ∧ (z.1 ⊓ z.2.1 ⊓ z.2.2 = false)) :=
  rfl

/-- Decidability of `IsSnapshot` on `Bool × Bool × Bool`. -/
instance instDecidablePredIsSnapshot : DecidablePred IsSnapshot :=
  fun z ↦ inferInstanceAs (Decidable ((z.2.2 ≤ (z.1 ⊔ z.2.1)) ∧ (z.1 ⊓ z.2.1 ⊓ z.2.2 = false)))

@[grind =]
theorem isSnapshot_iff (z : Bool × Bool × Bool) :
    IsSnapshot z ↔
      (z.2.2 = true → z.1 = true ∨ z.2.1 = true) ∧
        ¬(z.1 = true ∧ z.2.1 = true ∧ z.2.2 = true) := by
  rcases z with ⟨z₁, z₂, z₃⟩
  cases z₁ <;> cases z₂ <;> cases z₃ <;> decide

/-- Lattice-form equivalence for `IsSnapshot`. -/
theorem isSnapshot_iff_lattice (z : Bool × Bool × Bool) :
    IsSnapshot z ↔ (z.2.2 ≤ (z.1 ⊔ z.2.1)) ∧ (z.1 ⊓ z.2.1 ⊓ z.2.2 = false) :=
  Iff.rfl

/-- The triple `(false, false, true)` — reliable information with neither positive nor negative
evidence — is excluded from the snapshot domain. -/
theorem not_isSnapshot_false_false_true : ¬IsSnapshot (false, false, true) := by
  decide

/-- The triple `(true, true, true)` — reliable contradictory information — is excluded from the
snapshot domain. -/
theorem not_isSnapshot_true_true_true : ¬IsSnapshot (true, true, true) := by
  decide

/-- The carrier type `TwistVal` of valid snapshots `(z₁, z₂, z₃)` over `Bool`, representing
positive, negative, and reliable information in the six-valued twist structure. -/
@[expose] def TwistVal : Type :=
  { z : Bool × Bool × Bool // IsSnapshot z }

/-- Decidable equality on `TwistVal`. -/
instance TwistVal.instDecidableEq : DecidableEq TwistVal :=
  inferInstanceAs (DecidableEq { z : Bool × Bool × Bool // IsSnapshot z })

namespace TwistVal

/-- Positive-information coordinate `z₁` of a semantic value `z`. -/
@[expose] def pos (z : TwistVal) : Bool :=
  z.1.1

/-- Negative-information coordinate `z₂` of a semantic value `z`. -/
@[expose] def neg (z : TwistVal) : Bool :=
  z.1.2.1

/-- Reliability coordinate `z₃` of a semantic value `z`. -/
@[expose] def rel (z : TwistVal) : Bool :=
  z.1.2.2

/-- Underlying Boolean triple `(pos, neg, rel)` of a semantic value `z`. -/
@[expose] def toTriple (z : TwistVal) : Bool × Bool × Bool :=
  (z.pos, z.neg, z.rel)

/-- Constructor building a `TwistVal` from three `Bool` coordinates and an `IsSnapshot` proof. -/
@[expose] def mk (pos neg rel : Bool) (valid : IsSnapshot (pos, neg, rel)) : TwistVal :=
  ⟨(pos, neg, rel), valid⟩

theorem pos_def (z : TwistVal) : z.pos = z.1.1 := rfl
theorem neg_def (z : TwistVal) : z.neg = z.1.2.1 := rfl
theorem rel_def (z : TwistVal) : z.rel = z.1.2.2 := rfl
theorem toTriple_def (z : TwistVal) : z.toTriple = (z.pos, z.neg, z.rel) := rfl

@[simp, grind =]
theorem pos_mk (p n r : Bool) (h : IsSnapshot (p, n, r)) : (mk p n r h).pos = p := rfl

@[simp, grind =]
theorem neg_mk (p n r : Bool) (h : IsSnapshot (p, n, r)) : (mk p n r h).neg = n := rfl

@[simp, grind =]
theorem rel_mk (p n r : Bool) (h : IsSnapshot (p, n, r)) : (mk p n r h).rel = r := rfl

@[simp, grind =]
theorem toTriple_mk (p n r : Bool) (h : IsSnapshot (p, n, r)) :
    (mk p n r h).toTriple = (p, n, r) := rfl

/-- Every `TwistVal` satisfies `IsSnapshot` on its coordinate triple. -/
theorem valid (z : TwistVal) : IsSnapshot (z.pos, z.neg, z.rel) :=
  z.2

/-- Every `TwistVal` satisfies `IsSnapshot` on `z.toTriple`. -/
theorem isSnapshot_toTriple (z : TwistVal) : IsSnapshot z.toTriple :=
  z.2

/-- Two semantic values in `TwistVal` are equal when their `pos`, `neg`, and `rel` coordinates
agree. -/
@[ext]
theorem ext {z w : TwistVal} (hpos : z.pos = w.pos) (hneg : z.neg = w.neg)
    (hrel : z.rel = w.rel) : z = w := by
  rcases z with ⟨⟨z₁, z₂, z₃⟩, hz⟩
  rcases w with ⟨⟨w₁, w₂, w₃⟩, hw⟩
  cases hpos
  cases hneg
  cases hrel
  rfl

/-- The embedding `toTriple : TwistVal → Bool × Bool × Bool` is injective. -/
theorem toTriple_injective : Function.Injective toTriple := by
  intro z w h
  injection h with h₁ h₂₃
  injection h₂₃ with h₂ h₃
  exact ext h₁ h₂ h₃

@[simp, grind =]
theorem toTriple_inj {z w : TwistVal} : z.toTriple = w.toTriple ↔ z = w :=
  toTriple_injective.eq_iff

/-- First snapshot constraint on a semantic value: `z.rel ≤ z.pos ⊔ z.neg`. -/
theorem rel_le_pos_sup_neg (z : TwistVal) : z.rel ≤ z.pos ⊔ z.neg :=
  z.valid.1

/-- Second snapshot constraint on a semantic value: `z.pos ⊓ z.neg ⊓ z.rel = false`. -/
@[grind =]
theorem pos_inf_neg_inf_rel (z : TwistVal) : z.pos ⊓ z.neg ⊓ z.rel = false :=
  z.valid.2

@[simp, grind =]
theorem pos_and_neg_and_rel (z : TwistVal) : (z.pos && z.neg && z.rel) = false :=
  z.valid.2

/-- When reliability holds (`z.rel = true`), negative information is the Boolean negation of
positive information. -/
theorem neg_eq_not_pos_of_rel {z : TwistVal} (h : z.rel = true) : z.neg = !z.pos := by
  rcases z with ⟨⟨z₁, z₂, z₃⟩, hz⟩
  cases z₁ <;> cases z₂ <;> cases z₃
  all_goals
    revert h hz
    decide

/-- When reliability holds (`z.rel = true`), positive information is the Boolean negation of
negative information. -/
theorem pos_eq_not_neg_of_rel {z : TwistVal} (h : z.rel = true) : z.pos = !z.neg := by
  rw [neg_eq_not_pos_of_rel h, Bool.not_not]

/-- When reliability holds (`z.rel = true`), positive and negative coordinates neither both equal
`false` nor both equal `true`. -/
theorem not_both_zero_one_of_rel {z : TwistVal} (h : z.rel = true) :
    (z.pos = true ∨ z.neg = true) ∧ ¬(z.pos = true ∧ z.neg = true) := by
  have hv := (isSnapshot_iff (z.pos, z.neg, z.rel)).mp z.valid
  exact ⟨hv.1 h, fun ⟨hp, hn⟩ ↦ hv.2 ⟨hp, hn, h⟩⟩

/-! ### 2. The Six Canonical Semantic Values, `Fintype`, and Designated Sets -/

/-- Reliable positive information `T = (true, false, true)`. -/
@[expose] def valT : TwistVal :=
  mk true false true (by decide)

/-- Unreliable positive information `T₀ = (true, false, false)`. -/
@[expose] def valT0 : TwistVal :=
  mk true false false (by decide)

/-- Contradictory information `B = (true, true, false)`. -/
@[expose] def valB : TwistVal :=
  mk true true false (by decide)

/-- Absence of positive and negative information `N = (false, false, false)`. -/
@[expose] def valN : TwistVal :=
  mk false false false (by decide)

/-- Unreliable negative information `F₀ = (false, true, false)`. -/
@[expose] def valF0 : TwistVal :=
  mk false true false (by decide)

/-- Reliable negative information `F = (false, true, true)`. -/
@[expose] def valF : TwistVal :=
  mk false true true (by decide)

@[simp, grind =] theorem pos_valT : valT.pos = true := rfl
@[simp, grind =] theorem neg_valT : valT.neg = false := rfl
@[simp, grind =] theorem rel_valT : valT.rel = true := rfl
@[simp, grind =] theorem toTriple_valT : valT.toTriple = (true, false, true) := rfl

@[simp, grind =] theorem pos_valT0 : valT0.pos = true := rfl
@[simp, grind =] theorem neg_valT0 : valT0.neg = false := rfl
@[simp, grind =] theorem rel_valT0 : valT0.rel = false := rfl
@[simp, grind =] theorem toTriple_valT0 : valT0.toTriple = (true, false, false) := rfl

@[simp, grind =] theorem pos_valB : valB.pos = true := rfl
@[simp, grind =] theorem neg_valB : valB.neg = true := rfl
@[simp, grind =] theorem rel_valB : valB.rel = false := rfl
@[simp, grind =] theorem toTriple_valB : valB.toTriple = (true, true, false) := rfl

@[simp, grind =] theorem pos_valN : valN.pos = false := rfl
@[simp, grind =] theorem neg_valN : valN.neg = false := rfl
@[simp, grind =] theorem rel_valN : valN.rel = false := rfl
@[simp, grind =] theorem toTriple_valN : valN.toTriple = (false, false, false) := rfl

@[simp, grind =] theorem pos_valF0 : valF0.pos = false := rfl
@[simp, grind =] theorem neg_valF0 : valF0.neg = true := rfl
@[simp, grind =] theorem rel_valF0 : valF0.rel = false := rfl
@[simp, grind =] theorem toTriple_valF0 : valF0.toTriple = (false, true, false) := rfl

@[simp, grind =] theorem pos_valF : valF.pos = false := rfl
@[simp, grind =] theorem neg_valF : valF.neg = true := rfl
@[simp, grind =] theorem rel_valF : valF.rel = true := rfl
@[simp, grind =] theorem toTriple_valF : valF.toTriple = (false, true, true) := rfl

@[simp] theorem valT_ne_valT0 : valT ≠ valT0 := by decide
@[simp] theorem valT_ne_valB : valT ≠ valB := by decide
@[simp] theorem valT_ne_valN : valT ≠ valN := by decide
@[simp] theorem valT_ne_valF0 : valT ≠ valF0 := by decide
@[simp] theorem valT_ne_valF : valT ≠ valF := by decide
@[simp] theorem valT0_ne_valB : valT0 ≠ valB := by decide
@[simp] theorem valT0_ne_valN : valT0 ≠ valN := by decide
@[simp] theorem valT0_ne_valF0 : valT0 ≠ valF0 := by decide
@[simp] theorem valT0_ne_valF : valT0 ≠ valF := by decide
@[simp] theorem valB_ne_valN : valB ≠ valN := by decide
@[simp] theorem valB_ne_valF0 : valB ≠ valF0 := by decide
@[simp] theorem valB_ne_valF : valB ≠ valF := by decide
@[simp] theorem valN_ne_valF0 : valN ≠ valF0 := by decide
@[simp] theorem valN_ne_valF : valN ≠ valF := by decide
@[simp] theorem valF0_ne_valF : valF0 ≠ valF := by decide

/-- Pairwise distinctness of the six canonical semantic values. -/
theorem pairwise_ne_six :
    List.Pairwise (· ≠ ·) [valT, valT0, valB, valN, valF0, valF] := by
  decide

/-- Exhaustiveness of the six-valued domain: every snapshot in `TwistVal` equals one of
`valT`, `valT0`, `valB`, `valN`, `valF0`, or `valF`. -/
theorem cases_six (z : TwistVal) :
    z = valT ∨ z = valT0 ∨ z = valB ∨ z = valN ∨ z = valF0 ∨ z = valF := by
  rcases z with ⟨⟨z₁, z₂, z₃⟩, hz⟩
  cases z₁ <;> cases z₂ <;> cases z₃
  · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  · exact False.elim (not_isSnapshot_false_false_true hz)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact False.elim (not_isSnapshot_true_true_true hz)

/-- Explicit `Fintype` instance on `TwistVal` enumerating the six canonical semantic values. -/
instance instFintype : Fintype TwistVal where
  elems := {valT, valT0, valB, valN, valF0, valF}
  complete z := by
    rcases cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

/-- `TwistVal` is inhabited by `valT`. -/
instance instInhabited : Inhabited TwistVal :=
  ⟨valT⟩

/-- The finite universe of `TwistVal` consists of `{valT, valT0, valB, valN, valF0, valF}`. -/
theorem univ_eq :
    (Finset.univ : Finset TwistVal) = {valT, valT0, valB, valN, valF0, valF} :=
  rfl

/-- The six-valued twist structure has cardinality `6`. -/
@[simp, grind =]
theorem card_eq_six : Fintype.card TwistVal = 6 := by
  decide

/-- A semantic value `z` is designated when its positive coordinate is `true` (`z₁ = 1`). -/
@[expose] def IsDesignated (z : TwistVal) : Prop :=
  z.pos = true

theorem isDesignated_def (z : TwistVal) : z.IsDesignated = (z.pos = true) :=
  rfl

/-- Decidability of `IsDesignated`. -/
instance instDecidablePredIsDesignated : DecidablePred IsDesignated :=
  fun z ↦ inferInstanceAs (Decidable (z.pos = true))

@[simp, grind =]
theorem isDesignated_iff (z : TwistVal) : z.IsDesignated ↔ z.pos = true :=
  Iff.rfl

/-- The set `D = {z ∈ B | z₁ = 1}` of designated semantic values. -/
@[expose] def designatedSet : Set TwistVal :=
  {z | z.IsDesignated}

theorem designatedSet_def : designatedSet = {z : TwistVal | z.IsDesignated} :=
  rfl

@[simp, grind =]
theorem mem_designatedSet_iff (z : TwistVal) : z ∈ designatedSet ↔ z.IsDesignated :=
  Iff.rfl

/-- Characterization of designated values as `{valT, valT0, valB}`. -/
theorem isDesignated_iff_eq (z : TwistVal) :
    z.IsDesignated ↔ z = valT ∨ z = valT0 ∨ z = valB := by
  rcases cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The set of designated semantic values equals `{valT, valT0, valB}`. -/
theorem designatedSet_eq : designatedSet = {valT, valT0, valB} := by
  ext z
  simp only [mem_designatedSet_iff, isDesignated_iff_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]

/-- A semantic value `z` is non-designated when its positive coordinate is not `true` (`z₁ ≠ 1`). -/
@[expose] def IsNonDesignated (z : TwistVal) : Prop :=
  z.pos ≠ true

theorem isNonDesignated_def (z : TwistVal) : z.IsNonDesignated = (z.pos ≠ true) :=
  rfl

/-- Decidability of `IsNonDesignated`. -/
instance instDecidablePredIsNonDesignated : DecidablePred IsNonDesignated :=
  fun z ↦ inferInstanceAs (Decidable (z.pos ≠ true))

@[simp, grind =]
theorem isNonDesignated_iff (z : TwistVal) : z.IsNonDesignated ↔ z.pos = false := by
  rw [isNonDesignated_def]
  cases z.pos <;> simp

theorem isNonDesignated_iff_not_isDesignated (z : TwistVal) :
    z.IsNonDesignated ↔ ¬z.IsDesignated :=
  Iff.rfl

/-- The set `ND = {z ∈ B | z₁ ≠ 1}` of non-designated semantic values. -/
@[expose] def nonDesignatedSet : Set TwistVal :=
  {z | z.IsNonDesignated}

theorem nonDesignatedSet_def : nonDesignatedSet = {z : TwistVal | z.IsNonDesignated} :=
  rfl

@[simp, grind =]
theorem mem_nonDesignatedSet_iff (z : TwistVal) : z ∈ nonDesignatedSet ↔ z.IsNonDesignated :=
  Iff.rfl

/-- Characterization of non-designated values as `{valN, valF0, valF}`. -/
theorem isNonDesignated_iff_eq (z : TwistVal) :
    z.IsNonDesignated ↔ z = valN ∨ z = valF0 ∨ z = valF := by
  rcases cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The set of non-designated semantic values equals `{valN, valF0, valF}`. -/
theorem nonDesignatedSet_eq : nonDesignatedSet = {valN, valF0, valF} := by
  ext z
  simp only [mem_nonDesignatedSet_iff, isNonDesignated_iff_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]

/-- `{z | z.IsNonDesignated}` equals `{valN, valF0, valF}`. -/
theorem setOf_isNonDesignated_eq : {z : TwistVal | z.IsNonDesignated} = {valN, valF0, valF} :=
  nonDesignatedSet_eq

/-- The non-designated set is the set-theoretic complement of `designatedSet`. -/
theorem nonDesignatedSet_eq_compl : nonDesignatedSet = designatedSetᶜ :=
  rfl

/-- `designatedSet` and `nonDesignatedSet` cover `TwistVal`. -/
theorem designatedSet_union_nonDesignatedSet :
    designatedSet ∪ nonDesignatedSet = Set.univ := by
  ext z
  rcases cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [IsNonDesignated]

/-- `designatedSet` and `nonDesignatedSet` have empty intersection. -/
theorem designatedSet_inter_nonDesignatedSet :
    designatedSet ∩ nonDesignatedSet = ∅ := by
  ext z
  rcases cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [IsNonDesignated]

/-! ### 3. Twist Algebra Propositional Operations and Truth Tables -/

/-- Snapshot validity for the coordinate formula of twist conjunction. -/
theorem isSnapshot_and (z w : TwistVal) :
    IsSnapshot
      (z.pos ⊓ w.pos,
        z.neg ⊔ w.neg,
        (z.pos ⊓ z.rel ⊓ w.pos ⊓ w.rel) ⊔ (z.neg ⊓ z.rel) ⊔ (w.neg ⊓ w.rel)) := by
  rcases cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases cases_six w with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- Snapshot validity for the coordinate formula of twist disjunction. -/
theorem isSnapshot_or (z w : TwistVal) :
    IsSnapshot
      (z.pos ⊔ w.pos,
        z.neg ⊓ w.neg,
        (z.neg ⊓ z.rel ⊓ w.neg ⊓ w.rel) ⊔ (z.pos ⊓ z.rel) ⊔ (w.pos ⊓ w.rel)) := by
  rcases cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases cases_six w with rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

/-- Snapshot validity for the coordinate formula of twist negation. -/
theorem isSnapshot_negOp (z : TwistVal) :
    IsSnapshot (z.neg, z.pos, z.rel) := by
  rcases cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Snapshot validity for the coordinate formula of twist classicality. -/
theorem isSnapshot_conOp (z : TwistVal) :
    IsSnapshot (z.rel, z.relᶜ, true) := by
  rcases cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Twist conjunction `z.and w` (`z \tilde{\land} w`) defined by Boolean lattice operations:
`pos = z.pos ⊓ w.pos`, `neg = z.neg ⊔ w.neg`, and
`rel = (z.pos ⊓ z.rel ⊓ w.pos ⊓ w.rel) ⊔ (z.neg ⊓ z.rel) ⊔ (w.neg ⊓ w.rel)`. -/
@[expose] def and (z w : TwistVal) : TwistVal :=
  mk (z.pos ⊓ w.pos) (z.neg ⊔ w.neg)
    ((z.pos ⊓ z.rel ⊓ w.pos ⊓ w.rel) ⊔ (z.neg ⊓ z.rel) ⊔ (w.neg ⊓ w.rel))
    (isSnapshot_and z w)

/-- Twist disjunction `z.or w` (`z \tilde{\lor} w`) defined by Boolean lattice operations:
`pos = z.pos ⊔ w.pos`, `neg = z.neg ⊓ w.neg`, and
`rel = (z.neg ⊓ z.rel ⊓ w.neg ⊓ w.rel) ⊔ (z.pos ⊓ z.rel) ⊔ (w.pos ⊓ w.rel)`. -/
@[expose] def or (z w : TwistVal) : TwistVal :=
  mk (z.pos ⊔ w.pos) (z.neg ⊓ w.neg)
    ((z.neg ⊓ z.rel ⊓ w.neg ⊓ w.rel) ⊔ (z.pos ⊓ z.rel) ⊔ (w.pos ⊓ w.rel))
    (isSnapshot_or z w)

/-- Twist negation `z.negOp` (`\tilde{\neg} z`), swapping positive and negative coordinates while
preserving reliability: `(z.neg, z.pos, z.rel)`. -/
@[expose] def negOp (z : TwistVal) : TwistVal :=
  mk z.neg z.pos z.rel (isSnapshot_negOp z)

/-- Twist reliability/classicality operator `z.conOp` (`\tilde{\circ} z`), defined by
`(z.rel, z.relᶜ, true)` where `z.relᶜ = !z.rel`. -/
@[expose] def conOp (z : TwistVal) : TwistVal :=
  mk z.rel z.relᶜ true (isSnapshot_conOp z)

theorem and_def (z w : TwistVal) :
    z.and w = mk (z.pos ⊓ w.pos) (z.neg ⊔ w.neg)
      ((z.pos ⊓ z.rel ⊓ w.pos ⊓ w.rel) ⊔ (z.neg ⊓ z.rel) ⊔ (w.neg ⊓ w.rel))
      (isSnapshot_and z w) :=
  rfl

theorem or_def (z w : TwistVal) :
    z.or w = mk (z.pos ⊔ w.pos) (z.neg ⊓ w.neg)
      ((z.neg ⊓ z.rel ⊓ w.neg ⊓ w.rel) ⊔ (z.pos ⊓ z.rel) ⊔ (w.pos ⊓ w.rel))
      (isSnapshot_or z w) :=
  rfl

theorem negOp_def (z : TwistVal) :
    z.negOp = mk z.neg z.pos z.rel (isSnapshot_negOp z) :=
  rfl

theorem conOp_def (z : TwistVal) :
    z.conOp = mk z.rel z.relᶜ true (isSnapshot_conOp z) :=
  rfl

@[simp, grind =]
theorem pos_and (z w : TwistVal) : (z.and w).pos = z.pos ⊓ w.pos := rfl

@[simp, grind =]
theorem neg_and (z w : TwistVal) : (z.and w).neg = z.neg ⊔ w.neg := rfl

@[simp, grind =]
theorem rel_and (z w : TwistVal) :
    (z.and w).rel = (z.pos ⊓ z.rel ⊓ w.pos ⊓ w.rel) ⊔ (z.neg ⊓ z.rel) ⊔ (w.neg ⊓ w.rel) := rfl

@[simp, grind =]
theorem pos_or (z w : TwistVal) : (z.or w).pos = z.pos ⊔ w.pos := rfl

@[simp, grind =]
theorem neg_or (z w : TwistVal) : (z.or w).neg = z.neg ⊓ w.neg := rfl

@[simp, grind =]
theorem rel_or (z w : TwistVal) :
    (z.or w).rel = (z.neg ⊓ z.rel ⊓ w.neg ⊓ w.rel) ⊔ (z.pos ⊓ z.rel) ⊔ (w.pos ⊓ w.rel) := rfl

@[simp, grind =]
theorem pos_negOp (z : TwistVal) : z.negOp.pos = z.neg := rfl

@[simp, grind =]
theorem neg_negOp (z : TwistVal) : z.negOp.neg = z.pos := rfl

@[simp, grind =]
theorem rel_negOp (z : TwistVal) : z.negOp.rel = z.rel := rfl

@[simp, grind =]
theorem pos_conOp (z : TwistVal) : z.conOp.pos = z.rel := rfl

@[simp, grind =]
theorem neg_conOp (z : TwistVal) : z.conOp.neg = !z.rel := rfl

theorem neg_conOp_eq_compl (z : TwistVal) : z.conOp.neg = z.relᶜ := rfl

@[simp, grind =]
theorem rel_conOp (z : TwistVal) : z.conOp.rel = true := rfl

/-- Singleton-set characterization of twist conjunction `z.and w`. -/
theorem setOf_and_spec_eq_singleton (z w : TwistVal) :
    {u : TwistVal | u.pos = z.pos ⊓ w.pos ∧ u.neg = z.neg ⊔ w.neg ∧
      u.rel = (z.pos ⊓ z.rel ⊓ w.pos ⊓ w.rel) ⊔ (z.neg ⊓ z.rel) ⊔ (w.neg ⊓ w.rel)} =
      {z.and w} := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨hp, hn, hr⟩ ↦ ext hp hn hr, fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩⟩

/-- Singleton-set characterization of twist disjunction `z.or w`. -/
theorem setOf_or_spec_eq_singleton (z w : TwistVal) :
    {u : TwistVal | u.pos = z.pos ⊔ w.pos ∧ u.neg = z.neg ⊓ w.neg ∧
      u.rel = (z.neg ⊓ z.rel ⊓ w.neg ⊓ w.rel) ⊔ (z.pos ⊓ z.rel) ⊔ (w.pos ⊓ w.rel)} =
      {z.or w} := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨hp, hn, hr⟩ ↦ ext hp hn hr, fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩⟩

/-- Singleton-set characterization of twist negation `z.negOp`. -/
theorem setOf_negOp_spec_eq_singleton (z : TwistVal) :
    {u : TwistVal | u.pos = z.neg ∧ u.neg = z.pos ∧ u.rel = z.rel} = {z.negOp} := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨hp, hn, hr⟩ ↦ ext hp hn hr, fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩⟩

/-- Singleton-set characterization of twist classicality `z.conOp`. -/
theorem setOf_conOp_spec_eq_singleton (z : TwistVal) :
    {u : TwistVal | u.pos = z.rel ∧ u.neg = z.relᶜ ∧ u.rel = true} = {z.conOp} := by
  ext u
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨hp, hn, hr⟩ ↦ ext hp hn hr, fun h ↦ by subst h; exact ⟨rfl, rfl, rfl⟩⟩

/-! #### Algebraic Identities on `TwistVal` -/

/-- Double twist negation is the identity (`\tilde{\neg} \tilde{\neg} z = z`). -/
@[simp, grind =]
theorem negOp_negOp (z : TwistVal) : z.negOp.negOp = z :=
  ext rfl rfl rfl

/-- Reliability is invariant under twist negation
(`\tilde{\circ} \tilde{\neg} z = \tilde{\circ} z`). -/
@[simp, grind =]
theorem conOp_negOp (z : TwistVal) : z.negOp.conOp = z.conOp :=
  ext rfl rfl rfl

/-- Iterated twist reliability always evaluates to `valT` (`\tilde{\circ} \tilde{\circ} z = T`). -/
@[simp, grind =]
theorem conOp_conOp (z : TwistVal) : z.conOp.conOp = valT :=
  ext rfl rfl rfl

/-- `z.conOp` equals `valT` if `z.rel = true` and `valF` otherwise. -/
theorem conOp_eq_ite (z : TwistVal) :
    z.conOp = if z.rel = true then valT else valF := by
  rcases cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Commutativity of twist conjunction. -/
theorem and_comm (z w : TwistVal) : z.and w = w.and z := by
  revert z w
  decide

/-- Associativity of twist conjunction. -/
theorem and_assoc (u v w : TwistVal) : (u.and v).and w = u.and (v.and w) := by
  revert u v w
  decide

/-- Idempotence of twist conjunction. -/
@[simp, grind =]
theorem and_idem (z : TwistVal) : z.and z = z := by
  revert z
  decide

/-- Commutativity of twist disjunction. -/
theorem or_comm (z w : TwistVal) : z.or w = w.or z := by
  revert z w
  decide

/-- Associativity of twist disjunction. -/
theorem or_assoc (u v w : TwistVal) : (u.or v).or w = u.or (v.or w) := by
  revert u v w
  decide

/-- Idempotence of twist disjunction. -/
@[simp, grind =]
theorem or_idem (z : TwistVal) : z.or z = z := by
  revert z
  decide

/-- Left distributivity of twist conjunction over twist disjunction. -/
theorem and_or_distrib_left (u v w : TwistVal) :
    u.and (v.or w) = (u.and v).or (u.and w) := by
  revert u v w
  decide

/-- Right distributivity of twist conjunction over twist disjunction. -/
theorem and_or_distrib_right (u v w : TwistVal) :
    (u.or v).and w = (u.and w).or (v.and w) := by
  revert u v w
  decide

/-- Left distributivity of twist disjunction over twist conjunction. -/
theorem or_and_distrib_left (u v w : TwistVal) :
    u.or (v.and w) = (u.or v).and (u.or w) := by
  revert u v w
  decide

/-- Right distributivity of twist disjunction over twist conjunction. -/
theorem or_and_distrib_right (u v w : TwistVal) :
    (u.and v).or w = (u.or w).and (v.or w) := by
  revert u v w
  decide

/-- De Morgan law for twist negation of conjunction. -/
@[simp, grind =]
theorem negOp_and (z w : TwistVal) : (z.and w).negOp = z.negOp.or w.negOp := by
  revert z w
  decide

/-- De Morgan law for twist negation of disjunction. -/
@[simp, grind =]
theorem negOp_or (z w : TwistVal) : (z.or w).negOp = z.negOp.and w.negOp := by
  revert z w
  decide

/-- `valT` is the left identity for twist conjunction. -/
@[simp, grind =]
theorem valT_and (z : TwistVal) : valT.and z = z := by
  revert z
  decide

/-- `valT` is the right identity for twist conjunction. -/
@[simp, grind =]
theorem and_valT (z : TwistVal) : z.and valT = z := by
  revert z
  decide

/-- `valF` is the left absorbing element for twist conjunction. -/
@[simp, grind =]
theorem valF_and (z : TwistVal) : valF.and z = valF := by
  revert z
  decide

/-- `valF` is the right absorbing element for twist conjunction. -/
@[simp, grind =]
theorem and_valF (z : TwistVal) : z.and valF = valF := by
  revert z
  decide

/-- `valF` is the left identity for twist disjunction. -/
@[simp, grind =]
theorem valF_or (z : TwistVal) : valF.or z = z := by
  revert z
  decide

/-- `valF` is the right identity for twist disjunction. -/
@[simp, grind =]
theorem or_valF (z : TwistVal) : z.or valF = z := by
  revert z
  decide

/-- `valT` is the left absorbing element for twist disjunction. -/
@[simp, grind =]
theorem valT_or (z : TwistVal) : valT.or z = valT := by
  revert z
  decide

/-- `valT` is the right absorbing element for twist disjunction. -/
@[simp, grind =]
theorem or_valT (z : TwistVal) : z.or valT = valT := by
  revert z
  decide

@[grind =]
theorem isDesignated_and_iff (z w : TwistVal) :
    (z.and w).IsDesignated ↔ z.IsDesignated ∧ w.IsDesignated := by
  revert z w
  decide

@[grind =]
theorem isDesignated_or_iff (z w : TwistVal) :
    (z.or w).IsDesignated ↔ z.IsDesignated ∨ w.IsDesignated := by
  revert z w
  decide

@[grind =]
theorem isDesignated_negOp_iff (z : TwistVal) :
    z.negOp.IsDesignated ↔ z.neg = true :=
  Iff.rfl

@[grind =]
theorem isDesignated_conOp_iff (z : TwistVal) :
    z.conOp.IsDesignated ↔ z.rel = true :=
  Iff.rfl

/-! #### Complete Truth Tables on `{valT, valT0, valB, valN, valF0, valF}` -/

-- Truth table for twist conjunction `\tilde{\land}` (36 entries):
@[simp, grind =] theorem and_valT_valT : valT.and valT = valT := rfl
@[simp, grind =] theorem and_valT_valT0 : valT.and valT0 = valT0 := rfl
@[simp, grind =] theorem and_valT_valB : valT.and valB = valB := rfl
@[simp, grind =] theorem and_valT_valN : valT.and valN = valN := rfl
@[simp, grind =] theorem and_valT_valF0 : valT.and valF0 = valF0 := rfl
@[simp, grind =] theorem and_valT_valF : valT.and valF = valF := rfl

@[simp, grind =] theorem and_valT0_valT : valT0.and valT = valT0 := rfl
@[simp, grind =] theorem and_valT0_valT0 : valT0.and valT0 = valT0 := rfl
@[simp, grind =] theorem and_valT0_valB : valT0.and valB = valB := rfl
@[simp, grind =] theorem and_valT0_valN : valT0.and valN = valN := rfl
@[simp, grind =] theorem and_valT0_valF0 : valT0.and valF0 = valF0 := rfl
@[simp, grind =] theorem and_valT0_valF : valT0.and valF = valF := rfl

@[simp, grind =] theorem and_valB_valT : valB.and valT = valB := rfl
@[simp, grind =] theorem and_valB_valT0 : valB.and valT0 = valB := rfl
@[simp, grind =] theorem and_valB_valB : valB.and valB = valB := rfl
@[simp, grind =] theorem and_valB_valN : valB.and valN = valF0 := rfl
@[simp, grind =] theorem and_valB_valF0 : valB.and valF0 = valF0 := rfl
@[simp, grind =] theorem and_valB_valF : valB.and valF = valF := rfl

@[simp, grind =] theorem and_valN_valT : valN.and valT = valN := rfl
@[simp, grind =] theorem and_valN_valT0 : valN.and valT0 = valN := rfl
@[simp, grind =] theorem and_valN_valB : valN.and valB = valF0 := rfl
@[simp, grind =] theorem and_valN_valN : valN.and valN = valN := rfl
@[simp, grind =] theorem and_valN_valF0 : valN.and valF0 = valF0 := rfl
@[simp, grind =] theorem and_valN_valF : valN.and valF = valF := rfl

@[simp, grind =] theorem and_valF0_valT : valF0.and valT = valF0 := rfl
@[simp, grind =] theorem and_valF0_valT0 : valF0.and valT0 = valF0 := rfl
@[simp, grind =] theorem and_valF0_valB : valF0.and valB = valF0 := rfl
@[simp, grind =] theorem and_valF0_valN : valF0.and valN = valF0 := rfl
@[simp, grind =] theorem and_valF0_valF0 : valF0.and valF0 = valF0 := rfl
@[simp, grind =] theorem and_valF0_valF : valF0.and valF = valF := rfl

@[simp, grind =] theorem and_valF_valT : valF.and valT = valF := rfl
@[simp, grind =] theorem and_valF_valT0 : valF.and valT0 = valF := rfl
@[simp, grind =] theorem and_valF_valB : valF.and valB = valF := rfl
@[simp, grind =] theorem and_valF_valN : valF.and valN = valF := rfl
@[simp, grind =] theorem and_valF_valF0 : valF.and valF0 = valF := rfl
@[simp, grind =] theorem and_valF_valF : valF.and valF = valF := rfl

-- Truth table for twist disjunction `\tilde{\lor}` (36 entries):
@[simp, grind =] theorem or_valT_valT : valT.or valT = valT := rfl
@[simp, grind =] theorem or_valT_valT0 : valT.or valT0 = valT := rfl
@[simp, grind =] theorem or_valT_valB : valT.or valB = valT := rfl
@[simp, grind =] theorem or_valT_valN : valT.or valN = valT := rfl
@[simp, grind =] theorem or_valT_valF0 : valT.or valF0 = valT := rfl
@[simp, grind =] theorem or_valT_valF : valT.or valF = valT := rfl

@[simp, grind =] theorem or_valT0_valT : valT0.or valT = valT := rfl
@[simp, grind =] theorem or_valT0_valT0 : valT0.or valT0 = valT0 := rfl
@[simp, grind =] theorem or_valT0_valB : valT0.or valB = valT0 := rfl
@[simp, grind =] theorem or_valT0_valN : valT0.or valN = valT0 := rfl
@[simp, grind =] theorem or_valT0_valF0 : valT0.or valF0 = valT0 := rfl
@[simp, grind =] theorem or_valT0_valF : valT0.or valF = valT0 := rfl

@[simp, grind =] theorem or_valB_valT : valB.or valT = valT := rfl
@[simp, grind =] theorem or_valB_valT0 : valB.or valT0 = valT0 := rfl
@[simp, grind =] theorem or_valB_valB : valB.or valB = valB := rfl
@[simp, grind =] theorem or_valB_valN : valB.or valN = valT0 := rfl
@[simp, grind =] theorem or_valB_valF0 : valB.or valF0 = valB := rfl
@[simp, grind =] theorem or_valB_valF : valB.or valF = valB := rfl

@[simp, grind =] theorem or_valN_valT : valN.or valT = valT := rfl
@[simp, grind =] theorem or_valN_valT0 : valN.or valT0 = valT0 := rfl
@[simp, grind =] theorem or_valN_valB : valN.or valB = valT0 := rfl
@[simp, grind =] theorem or_valN_valN : valN.or valN = valN := rfl
@[simp, grind =] theorem or_valN_valF0 : valN.or valF0 = valN := rfl
@[simp, grind =] theorem or_valN_valF : valN.or valF = valN := rfl

@[simp, grind =] theorem or_valF0_valT : valF0.or valT = valT := rfl
@[simp, grind =] theorem or_valF0_valT0 : valF0.or valT0 = valT0 := rfl
@[simp, grind =] theorem or_valF0_valB : valF0.or valB = valB := rfl
@[simp, grind =] theorem or_valF0_valN : valF0.or valN = valN := rfl
@[simp, grind =] theorem or_valF0_valF0 : valF0.or valF0 = valF0 := rfl
@[simp, grind =] theorem or_valF0_valF : valF0.or valF = valF0 := rfl

@[simp, grind =] theorem or_valF_valT : valF.or valT = valT := rfl
@[simp, grind =] theorem or_valF_valT0 : valF.or valT0 = valT0 := rfl
@[simp, grind =] theorem or_valF_valB : valF.or valB = valB := rfl
@[simp, grind =] theorem or_valF_valN : valF.or valN = valN := rfl
@[simp, grind =] theorem or_valF_valF0 : valF.or valF0 = valF0 := rfl
@[simp, grind =] theorem or_valF_valF : valF.or valF = valF := rfl

-- Truth table for twist negation `\tilde{\neg}` (6 entries):
@[simp, grind =] theorem negOp_valT : valT.negOp = valF := rfl
@[simp, grind =] theorem negOp_valT0 : valT0.negOp = valF0 := rfl
@[simp, grind =] theorem negOp_valB : valB.negOp = valB := rfl
@[simp, grind =] theorem negOp_valN : valN.negOp = valN := rfl
@[simp, grind =] theorem negOp_valF0 : valF0.negOp = valT0 := rfl
@[simp, grind =] theorem negOp_valF : valF.negOp = valT := rfl

-- Truth table for twist classicality `\tilde{\circ}` (6 entries):
@[simp, grind =] theorem conOp_valT : valT.conOp = valT := rfl
@[simp, grind =] theorem conOp_valT0 : valT0.conOp = valF := rfl
@[simp, grind =] theorem conOp_valB : valB.conOp = valF := rfl
@[simp, grind =] theorem conOp_valN : valN.conOp = valF := rfl
@[simp, grind =] theorem conOp_valF0 : valF0.conOp = valF := rfl
@[simp, grind =] theorem conOp_valF : valF.conOp = valT := rfl

/-! ### 4. Infinitary Quantifier Operations on `TwistVal` -/

private lemma bool_sup_eq_true_iff (x y : Bool) : (x ⊔ y) = true ↔ x = true ∨ y = true := by
  cases x <;> cases y <;> decide

private lemma bool_inf_eq_true_iff (x y : Bool) : (x ⊓ y) = true ↔ x = true ∧ y = true := by
  cases x <;> cases y <;> decide

private lemma bool_iInf_eq_true_iff {D : Type*} (g : D → Bool) :
    (⨅ a, g a) = true ↔ ∀ a, g a = true := by
  have htop : (⨅ a, g a) = (⊤ : Bool) ↔ ∀ a, g a = (⊤ : Bool) := iInf_eq_top
  exact htop

private lemma bool_iSup_eq_false_iff {D : Type*} (g : D → Bool) :
    (⨆ a, g a) = false ↔ ∀ a, g a = false := by
  have hbot : (⨆ a, g a) = (⊥ : Bool) ↔ ∀ a, g a = (⊥ : Bool) := iSup_eq_bot
  exact hbot

private lemma bool_iSup_eq_true_iff {D : Type*} (g : D → Bool) :
    (⨆ a, g a) = true ↔ ∃ a, g a = true := by
  rw [← Bool.not_eq_false, bool_iSup_eq_false_iff]
  push Not
  simp only [Bool.not_eq_false]

private lemma bool_iInf_eq_false_iff {D : Type*} (g : D → Bool) :
    (⨅ a, g a) = false ↔ ∃ a, g a = false := by
  rw [← Bool.not_eq_true, bool_iInf_eq_true_iff]
  push Not
  simp only [Bool.not_eq_true]

/-- Snapshot validity for the coordinate formula of `forallOp`. -/
theorem isSnapshot_forallOp {D : Type*} (f : D → TwistVal) :
    IsSnapshot
      (⨅ a, (f a).pos,
        ⨆ a, (f a).neg,
        (⨅ a, ((f a).rel ⊓ (f a).pos)) ⊔ (⨆ a, ((f a).rel ⊓ (f a).neg))) := by
  rw [isSnapshot_iff]
  have hrel_iff :
      ((⨅ a, ((f a).rel ⊓ (f a).pos)) ⊔ (⨆ a, ((f a).rel ⊓ (f a).neg))) = true ↔
        (∀ a, (f a).rel = true ∧ (f a).pos = true) ∨
          (∃ a, (f a).rel = true ∧ (f a).neg = true) := by
    rw [bool_sup_eq_true_iff, bool_iInf_eq_true_iff, bool_iSup_eq_true_iff]
    simp only [bool_inf_eq_true_iff]
  constructor
  · intro hrel
    rcases hrel_iff.mp hrel with hall | ⟨a, _, hneg_a⟩
    · left
      rw [bool_iInf_eq_true_iff]
      exact fun a ↦ (hall a).2
    · right
      rw [bool_iSup_eq_true_iff]
      exact ⟨a, hneg_a⟩
  · rintro ⟨hpos, hneg, hrel⟩
    rw [bool_iInf_eq_true_iff] at hpos
    rw [bool_iSup_eq_true_iff] at hneg
    rcases hrel_iff.mp hrel with hall | ⟨a, hrel_a, hneg_a⟩
    · rcases hneg with ⟨a, hneg_a⟩
      have hv := (isSnapshot_iff ((f a).pos, (f a).neg, (f a).rel)).mp (f a).valid
      exact hv.2 ⟨(hall a).2, hneg_a, (hall a).1⟩
    · have hv := (isSnapshot_iff ((f a).pos, (f a).neg, (f a).rel)).mp (f a).valid
      exact hv.2 ⟨hpos a, hneg_a, hrel_a⟩

/-- Snapshot validity for the coordinate formula of `existsOp`. -/
theorem isSnapshot_existsOp {D : Type*} (f : D → TwistVal) :
    IsSnapshot
      (⨆ a, (f a).pos,
        ⨅ a, (f a).neg,
        (⨅ a, ((f a).rel ⊓ (f a).neg)) ⊔ (⨆ a, ((f a).rel ⊓ (f a).pos))) := by
  rw [isSnapshot_iff]
  have hrel_iff :
      ((⨅ a, ((f a).rel ⊓ (f a).neg)) ⊔ (⨆ a, ((f a).rel ⊓ (f a).pos))) = true ↔
        (∀ a, (f a).rel = true ∧ (f a).neg = true) ∨
          (∃ a, (f a).rel = true ∧ (f a).pos = true) := by
    rw [bool_sup_eq_true_iff, bool_iInf_eq_true_iff, bool_iSup_eq_true_iff]
    simp only [bool_inf_eq_true_iff]
  constructor
  · intro hrel
    rcases hrel_iff.mp hrel with hall | ⟨a, _, hpos_a⟩
    · right
      rw [bool_iInf_eq_true_iff]
      exact fun a ↦ (hall a).2
    · left
      rw [bool_iSup_eq_true_iff]
      exact ⟨a, hpos_a⟩
  · rintro ⟨hpos, hneg, hrel⟩
    rw [bool_iSup_eq_true_iff] at hpos
    rw [bool_iInf_eq_true_iff] at hneg
    rcases hrel_iff.mp hrel with hall | ⟨a, hrel_a, hpos_a⟩
    · rcases hpos with ⟨a, hpos_a⟩
      have hv := (isSnapshot_iff ((f a).pos, (f a).neg, (f a).rel)).mp (f a).valid
      exact hv.2 ⟨hpos_a, (hall a).2, (hall a).1⟩
    · have hv := (isSnapshot_iff ((f a).pos, (f a).neg, (f a).rel)).mp (f a).valid
      exact hv.2 ⟨hpos_a, hneg a, hrel_a⟩

section Quantifiers

/-- Infinitary universal quantifier operation `forallOp f`, evaluated in the complete Boolean
algebra `Bool`: `pos = ⨅ a, (f a).pos`, `neg = ⨆ a, (f a).neg`, and
`rel = (⨅ a, ((f a).rel ⊓ (f a).pos)) ⊔ (⨆ a, ((f a).rel ⊓ (f a).neg))`. -/
@[expose] noncomputable def forallOp {D : Type*} (f : D → TwistVal) : TwistVal :=
  mk (⨅ a, (f a).pos) (⨆ a, (f a).neg)
    ((⨅ a, ((f a).rel ⊓ (f a).pos)) ⊔ (⨆ a, ((f a).rel ⊓ (f a).neg)))
    (isSnapshot_forallOp f)

/-- Infinitary existential quantifier operation `existsOp f`, evaluated in the complete Boolean
algebra `Bool`: `pos = ⨆ a, (f a).pos`, `neg = ⨅ a, (f a).neg`, and
`rel = (⨅ a, ((f a).rel ⊓ (f a).neg)) ⊔ (⨆ a, ((f a).rel ⊓ (f a).pos))`. -/
@[expose] noncomputable def existsOp {D : Type*} (f : D → TwistVal) : TwistVal :=
  mk (⨆ a, (f a).pos) (⨅ a, (f a).neg)
    ((⨅ a, ((f a).rel ⊓ (f a).neg)) ⊔ (⨆ a, ((f a).rel ⊓ (f a).pos)))
    (isSnapshot_existsOp f)

theorem forallOp_def {D : Type*} (f : D → TwistVal) :
    forallOp f = mk (⨅ a, (f a).pos) (⨆ a, (f a).neg)
      ((⨅ a, ((f a).rel ⊓ (f a).pos)) ⊔ (⨆ a, ((f a).rel ⊓ (f a).neg)))
      (isSnapshot_forallOp f) :=
  rfl

theorem existsOp_def {D : Type*} (f : D → TwistVal) :
    existsOp f = mk (⨆ a, (f a).pos) (⨅ a, (f a).neg)
      ((⨅ a, ((f a).rel ⊓ (f a).neg)) ⊔ (⨆ a, ((f a).rel ⊓ (f a).pos)))
      (isSnapshot_existsOp f) :=
  rfl

theorem pos_forallOp {D : Type*} (f : D → TwistVal) :
    (forallOp f).pos = ⨅ a, (f a).pos :=
  rfl

theorem neg_forallOp {D : Type*} (f : D → TwistVal) :
    (forallOp f).neg = ⨆ a, (f a).neg :=
  rfl

theorem rel_forallOp {D : Type*} (f : D → TwistVal) :
    (forallOp f).rel =
      (⨅ a, ((f a).rel ⊓ (f a).pos)) ⊔ (⨆ a, ((f a).rel ⊓ (f a).neg)) :=
  rfl

theorem pos_existsOp {D : Type*} (f : D → TwistVal) :
    (existsOp f).pos = ⨆ a, (f a).pos :=
  rfl

theorem neg_existsOp {D : Type*} (f : D → TwistVal) :
    (existsOp f).neg = ⨅ a, (f a).neg :=
  rfl

theorem rel_existsOp {D : Type*} (f : D → TwistVal) :
    (existsOp f).rel =
      (⨅ a, ((f a).rel ⊓ (f a).neg)) ⊔ (⨆ a, ((f a).rel ⊓ (f a).pos)) :=
  rfl

/-- Set-infimum presentation of `(forallOp f).pos` as `sInf { (f a).pos | a : D }`. -/
theorem pos_forallOp_eq_sInf {D : Type*} (f : D → TwistVal) :
    (forallOp f).pos = sInf (Set.range fun a ↦ (f a).pos) :=
  sInf_range.symm

/-- Set-supremum presentation of `(forallOp f).neg` as `sSup { (f a).neg | a : D }`. -/
theorem neg_forallOp_eq_sSup {D : Type*} (f : D → TwistVal) :
    (forallOp f).neg = sSup (Set.range fun a ↦ (f a).neg) :=
  sSup_range.symm

/-- Set-infimum/supremum presentation of `(forallOp f).rel`. -/
theorem rel_forallOp_eq_sInf_sup_sSup {D : Type*} (f : D → TwistVal) :
    (forallOp f).rel =
      sInf (Set.range fun a ↦ (f a).rel ⊓ (f a).pos) ⊔
        sSup (Set.range fun a ↦ (f a).rel ⊓ (f a).neg) := by
  rw [sInf_range, sSup_range, rel_forallOp]

/-- Set-supremum presentation of `(existsOp f).pos` as `sSup { (f a).pos | a : D }`. -/
theorem pos_existsOp_eq_sSup {D : Type*} (f : D → TwistVal) :
    (existsOp f).pos = sSup (Set.range fun a ↦ (f a).pos) :=
  sSup_range.symm

/-- Set-infimum presentation of `(existsOp f).neg` as `sInf { (f a).neg | a : D }`. -/
theorem neg_existsOp_eq_sInf {D : Type*} (f : D → TwistVal) :
    (existsOp f).neg = sInf (Set.range fun a ↦ (f a).neg) :=
  sInf_range.symm

/-- Set-infimum/supremum presentation of `(existsOp f).rel`. -/
theorem rel_existsOp_eq_sInf_sup_sSup {D : Type*} (f : D → TwistVal) :
    (existsOp f).rel =
      sInf (Set.range fun a ↦ (f a).rel ⊓ (f a).neg) ⊔
        sSup (Set.range fun a ↦ (f a).rel ⊓ (f a).pos) := by
  rw [sInf_range, sSup_range, rel_existsOp]

/-- `(forallOp f).pos = true` if and only if `(f a).pos = true` for every `a : D`. -/
@[simp, grind =]
theorem pos_forallOp_eq_true_iff {D : Type*} (f : D → TwistVal) :
    (forallOp f).pos = true ↔ ∀ a, (f a).pos = true :=
  bool_iInf_eq_true_iff _

/-- `(forallOp f).pos = false` if and only if `(f a).pos = false` for some `a : D`. -/
@[simp, grind =]
theorem pos_forallOp_eq_false_iff {D : Type*} (f : D → TwistVal) :
    (forallOp f).pos = false ↔ ∃ a, (f a).pos = false :=
  bool_iInf_eq_false_iff _

/-- `(forallOp f).neg = true` if and only if `(f a).neg = true` for some `a : D`. -/
@[simp, grind =]
theorem neg_forallOp_eq_true_iff {D : Type*} (f : D → TwistVal) :
    (forallOp f).neg = true ↔ ∃ a, (f a).neg = true :=
  bool_iSup_eq_true_iff _

/-- `(forallOp f).neg = false` if and only if `(f a).neg = false` for every `a : D`. -/
@[simp, grind =]
theorem neg_forallOp_eq_false_iff {D : Type*} (f : D → TwistVal) :
    (forallOp f).neg = false ↔ ∀ a, (f a).neg = false :=
  bool_iSup_eq_false_iff _

/-- Reliability of universal quantification: `(forallOp f).rel = true` if and only if either
`(f a).rel = true ∧ (f a).pos = true` for every `a : D`, or `(f a).rel = true ∧ (f a).neg = true`
for some `a : D`. -/
@[simp, grind =]
theorem rel_forallOp_eq_true_iff {D : Type*} (f : D → TwistVal) :
    (forallOp f).rel = true ↔
      (∀ a, (f a).rel = true ∧ (f a).pos = true) ∨
        (∃ a, (f a).rel = true ∧ (f a).neg = true) := by
  rw [rel_forallOp, bool_sup_eq_true_iff, bool_iInf_eq_true_iff, bool_iSup_eq_true_iff]
  simp only [bool_inf_eq_true_iff]

/-- `(existsOp f).pos = true` if and only if `(f a).pos = true` for some `a : D`. -/
@[simp, grind =]
theorem pos_existsOp_eq_true_iff {D : Type*} (f : D → TwistVal) :
    (existsOp f).pos = true ↔ ∃ a, (f a).pos = true :=
  bool_iSup_eq_true_iff _

/-- `(existsOp f).pos = false` if and only if `(f a).pos = false` for every `a : D`. -/
@[simp, grind =]
theorem pos_existsOp_eq_false_iff {D : Type*} (f : D → TwistVal) :
    (existsOp f).pos = false ↔ ∀ a, (f a).pos = false :=
  bool_iSup_eq_false_iff _

/-- `(existsOp f).neg = true` if and only if `(f a).neg = true` for every `a : D`. -/
@[simp, grind =]
theorem neg_existsOp_eq_true_iff {D : Type*} (f : D → TwistVal) :
    (existsOp f).neg = true ↔ ∀ a, (f a).neg = true :=
  bool_iInf_eq_true_iff _

/-- `(existsOp f).neg = false` if and only if `(f a).neg = false` for some `a : D`. -/
@[simp, grind =]
theorem neg_existsOp_eq_false_iff {D : Type*} (f : D → TwistVal) :
    (existsOp f).neg = false ↔ ∃ a, (f a).neg = false :=
  bool_iInf_eq_false_iff _

/-- Reliability of existential quantification: `(existsOp f).rel = true` if and only if either
`(f a).rel = true ∧ (f a).pos = true` for some `a : D`, or `(f a).rel = true ∧ (f a).neg = true`
for every `a : D`. -/
@[simp, grind =]
theorem rel_existsOp_eq_true_iff {D : Type*} (f : D → TwistVal) :
    (existsOp f).rel = true ↔
      (∃ a, (f a).rel = true ∧ (f a).pos = true) ∨
        (∀ a, (f a).rel = true ∧ (f a).neg = true) := by
  rw [rel_existsOp, bool_sup_eq_true_iff, bool_iInf_eq_true_iff, bool_iSup_eq_true_iff, Or.comm]
  simp only [bool_inf_eq_true_iff]

/-- `(forallOp f)` is designated if and only if `f a` is designated for every `a : D`. -/
@[grind =]
theorem isDesignated_forallOp_iff {D : Type*} (f : D → TwistVal) :
    (forallOp f).IsDesignated ↔ ∀ a, (f a).IsDesignated :=
  pos_forallOp_eq_true_iff f

/-- `(existsOp f)` is designated if and only if `f a` is designated for some `a : D`. -/
@[grind =]
theorem isDesignated_existsOp_iff {D : Type*} (f : D → TwistVal) :
    (existsOp f).IsDesignated ↔ ∃ a, (f a).IsDesignated :=
  pos_existsOp_eq_true_iff f

/-- De Morgan duality between `forallOp` and `existsOp` under twist negation `negOp`. -/
@[simp, grind =]
theorem negOp_forallOp {D : Type*} (f : D → TwistVal) :
    (forallOp f).negOp = existsOp (fun a ↦ (f a).negOp) := by
  ext <;> rfl

/-- De Morgan duality between `existsOp` and `forallOp` under twist negation `negOp`. -/
@[simp, grind =]
theorem negOp_existsOp {D : Type*} (f : D → TwistVal) :
    (existsOp f).negOp = forallOp (fun a ↦ (f a).negOp) := by
  ext <;> rfl

/-- Constant-family idempotence for `forallOp` on a nonempty domain. -/
@[simp]
theorem forallOp_const {D : Type*} [Nonempty D] (z : TwistVal) :
    forallOp (fun _ : D ↦ z) = z := by
  apply TwistVal.ext
  · simp [pos_forallOp]
  · simp [neg_forallOp]
  · simp only [rel_forallOp, ciInf_const, ciSup_const]
    rcases cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- Constant-family idempotence for `existsOp` on a nonempty domain. -/
@[simp]
theorem existsOp_const {D : Type*} [Nonempty D] (z : TwistVal) :
    existsOp (fun _ : D ↦ z) = z := by
  apply TwistVal.ext
  · simp [pos_existsOp]
  · simp [neg_existsOp]
  · simp only [rel_existsOp, ciInf_const, ciSup_const]
    rcases cases_six z with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

end Quantifiers

end TwistVal

end Papers.arxiv_2604_18526
