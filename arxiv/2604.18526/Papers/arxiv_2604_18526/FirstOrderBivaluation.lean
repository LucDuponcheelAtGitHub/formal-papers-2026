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

public import Papers.arxiv_2604_18526.FirstOrderSemantics

/-!
# Bivalued Semantics and Equivalence with Six-Valued Semantics for $QLET_F^+$

This module formalizes induced first-order bivaluations (`IsQBivaluation`) over `L[[S.Domain]]`,
proves the equivalence between the propagation clauses `(9)–(18)` and the compact clauses
`(4')–(7')` (`isQBivaluationPropClauses_iff_altClauses`), constructs the correspondence `bivalOfVal`
and `valOfBival`, and establishes the equivalence between six-valued consequence
(`SixValEntailsOn`) and bivalued consequence (`BivalEntailsOn`).

## Main declarations

- `IsQBivaluationBase`, `IsQBivaluationPropClauses`, `IsQBivaluationAltClauses`,
  `IsQBivaluationFOClauses`, `IsQBivaluation`: bivaluation clauses on sentences of `L[[S.Domain]]`.
- `BivalEntailsOn`, `BivalEntails`: bivalued semantic consequence $\models_{QF}^2$.
- `isQBivaluationPropClauses_iff_altClauses`: equivalence of propagation and compact clauses.
- `bivalOfVal`, `isQBivaluation_bivalOfVal`, `valOfBival`, `diagramVal_eq_valOfBival_of_isSent`,
  `bival_eq_bivalOfVal_of_isSent`: bijection on sentences between `diagramVal` and `IsQBivaluation`.
- `sixValEntailsOn_iff_bivalEntailsOn`, `sixValEntails_iff_bivalEntails`: equivalence of
  $\models_{QF}^6$ and $\models_{QF}^2$.

## Source correspondence

`QLETF+.tex`:
- **Section 4.2** (lines 2073–2443):
  - **Definition 4.7**: `IsQBivaluation`, `BivalEntailsOn`, `BivalEntails`.
  - **Proposition 4.8**: `isQBivaluationPropClauses_iff_altClauses`.
  - **Proposition 4.10**: `bivalOfVal`, `isQBivaluation_bivalOfVal`.
  - **Proposition 4.11**: `valOfBival`, `diagramVal_eq_valOfBival_of_isSent`.
  - **Proposition 4.12** (line 2436): `sixValEntailsOn_iff_bivalEntailsOn`,
    `sixValEntails_iff_bivalEntails`.
-/

universe u v w

namespace Papers.arxiv_2604_18526

open FirstOrder

public section

section BivaluedSemantics
variable {L : Language.{u, v}}

/-- Sentential base clauses (1)–(8) for a first-order bivaluation `ρ` on sentences of
`L[[S.Domain]]`. -/
@[expose] def IsQBivaluationBase (S : QStruct.{u, v, w} L)
    (ρ : QFormula (L[[S.Domain]]) → Bool) : Prop :=
  (∀ {A B : QFormula (L[[S.Domain]])},
    A.IsSent → B.IsSent → (ρ (A.and B) = true ↔ ρ A = true ∧ ρ B = true)) ∧
  (∀ {A B : QFormula (L[[S.Domain]])},
    A.IsSent → B.IsSent → (ρ (A.or B) = true ↔ ρ A = true ∨ ρ B = true)) ∧
  (∀ {A : QFormula (L[[S.Domain]])}, A.IsSent → (ρ A.neg.neg = true ↔ ρ A = true)) ∧
  (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
    (ρ (A.and B).neg = true ↔ ρ A.neg = true ∨ ρ B.neg = true)) ∧
  (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
    (ρ (A.or B).neg = true ↔ ρ A.neg = true ∧ ρ B.neg = true)) ∧
  (∀ {A : QFormula (L[[S.Domain]])}, A.IsSent → ρ A.con = true → (ρ A.neg = true ↔ ρ A = false)) ∧
  (∀ {A : QFormula (L[[S.Domain]])}, A.IsSent → ρ A.con.con = true) ∧
  (∀ {A : QFormula (L[[S.Domain]])}, A.IsSent → ρ A.neg.con = ρ A.con)

theorem isQBivaluationBase_def (S : QStruct.{u, v, w} L) (ρ : QFormula (L[[S.Domain]]) → Bool) :
    IsQBivaluationBase S ρ =
      ((∀ {A B : QFormula (L[[S.Domain]])},
          A.IsSent → B.IsSent → (ρ (A.and B) = true ↔ ρ A = true ∧ ρ B = true)) ∧
        (∀ {A B : QFormula (L[[S.Domain]])},
          A.IsSent → B.IsSent → (ρ (A.or B) = true ↔ ρ A = true ∨ ρ B = true)) ∧
        (∀ {A : QFormula (L[[S.Domain]])}, A.IsSent → (ρ A.neg.neg = true ↔ ρ A = true)) ∧
        (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
          (ρ (A.and B).neg = true ↔ ρ A.neg = true ∨ ρ B.neg = true)) ∧
        (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
          (ρ (A.or B).neg = true ↔ ρ A.neg = true ∧ ρ B.neg = true)) ∧
        (∀ {A : QFormula (L[[S.Domain]])},
          A.IsSent → ρ A.con = true → (ρ A.neg = true ↔ ρ A = false)) ∧
        (∀ {A : QFormula (L[[S.Domain]])}, A.IsSent → ρ A.con.con = true) ∧
        (∀ {A : QFormula (L[[S.Domain]])}, A.IsSent → ρ A.neg.con = ρ A.con)) := rfl

theorem isQBivaluationBase_iff (S : QStruct.{u, v, w} L) (ρ : QFormula (L[[S.Domain]]) → Bool) :
    IsQBivaluationBase S ρ ↔
      ((∀ {A B : QFormula (L[[S.Domain]])},
          A.IsSent → B.IsSent → (ρ (A.and B) = true ↔ ρ A = true ∧ ρ B = true)) ∧
        (∀ {A B : QFormula (L[[S.Domain]])},
          A.IsSent → B.IsSent → (ρ (A.or B) = true ↔ ρ A = true ∨ ρ B = true)) ∧
        (∀ {A : QFormula (L[[S.Domain]])}, A.IsSent → (ρ A.neg.neg = true ↔ ρ A = true)) ∧
        (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
          (ρ (A.and B).neg = true ↔ ρ A.neg = true ∨ ρ B.neg = true)) ∧
        (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
          (ρ (A.or B).neg = true ↔ ρ A.neg = true ∧ ρ B.neg = true)) ∧
        (∀ {A : QFormula (L[[S.Domain]])},
          A.IsSent → ρ A.con = true → (ρ A.neg = true ↔ ρ A = false)) ∧
        (∀ {A : QFormula (L[[S.Domain]])}, A.IsSent → ρ A.con.con = true) ∧
        (∀ {A : QFormula (L[[S.Domain]])}, A.IsSent → ρ A.neg.con = ρ A.con)) := by rfl

/-- Sentential classicality propagation clauses (9)–(18) for a first-order bivaluation `ρ` on
sentences of `L[[S.Domain]]`. -/
@[expose] def IsQBivaluationPropClauses (S : QStruct.{u, v, w} L)
    (ρ : QFormula (L[[S.Domain]]) → Bool) : Prop :=
  (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
    ρ A.con = true ∧ ρ A = true ∧ ρ B.con = true ∧ ρ B = true → ρ (A.and B).con = true) ∧
  (∀ {A B : QFormula (L[[S.Domain]])},
    A.IsSent → B.IsSent → ρ A.con = true ∧ ρ A.neg = true → ρ (A.and B).con = true) ∧
  (∀ {A B : QFormula (L[[S.Domain]])},
    A.IsSent → B.IsSent → ρ B.con = true ∧ ρ B.neg = true → ρ (A.and B).con = true) ∧
  (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
    ρ (A.and B).con = true ∧ ρ A = true ∧ ρ B = true → ρ A.con = true ∧ ρ B.con = true) ∧
  (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
    ρ (A.and B).con = true ∧ (ρ A.neg = true ∨ ρ B.neg = true) →
      (ρ A.con = true ∧ ρ A.neg = true) ∨ (ρ B.con = true ∧ ρ B.neg = true)) ∧
  (∀ {A B : QFormula (L[[S.Domain]])},
    A.IsSent → B.IsSent → ρ A.con = true ∧ ρ A = true → ρ (A.or B).con = true) ∧
  (∀ {A B : QFormula (L[[S.Domain]])},
    A.IsSent → B.IsSent → ρ B.con = true ∧ ρ B = true → ρ (A.or B).con = true) ∧
  (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
    ρ A.con = true ∧ ρ A.neg = true ∧ ρ B.con = true ∧ ρ B.neg = true → ρ (A.or B).con = true) ∧
  (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
    ρ (A.or B).con = true ∧ (ρ A = true ∨ ρ B = true) →
      (ρ A.con = true ∧ ρ A = true) ∨ (ρ B.con = true ∧ ρ B = true)) ∧
  (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
    ρ (A.or B).con = true ∧ ρ A = false ∧ ρ B = false → ρ A.con = true ∧ ρ B.con = true)

theorem isQBivaluationPropClauses_def (S : QStruct.{u, v, w} L)
    (ρ : QFormula (L[[S.Domain]]) → Bool) :
    IsQBivaluationPropClauses S ρ =
      ((∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
          ρ A.con = true ∧ ρ A = true ∧ ρ B.con = true ∧ ρ B = true → ρ (A.and B).con = true) ∧
        (∀ {A B : QFormula (L[[S.Domain]])},
          A.IsSent → B.IsSent → ρ A.con = true ∧ ρ A.neg = true → ρ (A.and B).con = true) ∧
        (∀ {A B : QFormula (L[[S.Domain]])},
          A.IsSent → B.IsSent → ρ B.con = true ∧ ρ B.neg = true → ρ (A.and B).con = true) ∧
        (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
          ρ (A.and B).con = true ∧ ρ A = true ∧ ρ B = true → ρ A.con = true ∧ ρ B.con = true) ∧
        (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
          ρ (A.and B).con = true ∧ (ρ A.neg = true ∨ ρ B.neg = true) →
            (ρ A.con = true ∧ ρ A.neg = true) ∨ (ρ B.con = true ∧ ρ B.neg = true)) ∧
        (∀ {A B : QFormula (L[[S.Domain]])},
          A.IsSent → B.IsSent → ρ A.con = true ∧ ρ A = true → ρ (A.or B).con = true) ∧
        (∀ {A B : QFormula (L[[S.Domain]])},
          A.IsSent → B.IsSent → ρ B.con = true ∧ ρ B = true → ρ (A.or B).con = true) ∧
        (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
          ρ A.con = true ∧ ρ A.neg = true ∧ ρ B.con = true ∧ ρ B.neg = true →
            ρ (A.or B).con = true) ∧
        (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
          ρ (A.or B).con = true ∧ (ρ A = true ∨ ρ B = true) →
            (ρ A.con = true ∧ ρ A = true) ∨ (ρ B.con = true ∧ ρ B = true)) ∧
        (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
          ρ (A.or B).con = true ∧ ρ A = false ∧ ρ B = false →
            ρ A.con = true ∧ ρ B.con = true)) := rfl

theorem isQBivaluationPropClauses_iff (S : QStruct.{u, v, w} L)
    (ρ : QFormula (L[[S.Domain]]) → Bool) :
    IsQBivaluationPropClauses S ρ ↔
      ((∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
          ρ A.con = true ∧ ρ A = true ∧ ρ B.con = true ∧ ρ B = true → ρ (A.and B).con = true) ∧
        (∀ {A B : QFormula (L[[S.Domain]])},
          A.IsSent → B.IsSent → ρ A.con = true ∧ ρ A.neg = true → ρ (A.and B).con = true) ∧
        (∀ {A B : QFormula (L[[S.Domain]])},
          A.IsSent → B.IsSent → ρ B.con = true ∧ ρ B.neg = true → ρ (A.and B).con = true) ∧
        (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
          ρ (A.and B).con = true ∧ ρ A = true ∧ ρ B = true → ρ A.con = true ∧ ρ B.con = true) ∧
        (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
          ρ (A.and B).con = true ∧ (ρ A.neg = true ∨ ρ B.neg = true) →
            (ρ A.con = true ∧ ρ A.neg = true) ∨ (ρ B.con = true ∧ ρ B.neg = true)) ∧
        (∀ {A B : QFormula (L[[S.Domain]])},
          A.IsSent → B.IsSent → ρ A.con = true ∧ ρ A = true → ρ (A.or B).con = true) ∧
        (∀ {A B : QFormula (L[[S.Domain]])},
          A.IsSent → B.IsSent → ρ B.con = true ∧ ρ B = true → ρ (A.or B).con = true) ∧
        (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
          ρ A.con = true ∧ ρ A.neg = true ∧ ρ B.con = true ∧ ρ B.neg = true →
            ρ (A.or B).con = true) ∧
        (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
          ρ (A.or B).con = true ∧ (ρ A = true ∨ ρ B = true) →
            (ρ A.con = true ∧ ρ A = true) ∨ (ρ B.con = true ∧ ρ B = true)) ∧
        (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
          ρ (A.or B).con = true ∧ ρ A = false ∧ ρ B = false →
            ρ A.con = true ∧ ρ B.con = true)) := by rfl

/-- Compact propagation clauses `(4')`–`(7')` formulated via $A^T$ and $A^F$. -/
@[expose] def IsQBivaluationAltClauses (S : QStruct.{u, v, w} L)
    (ρ : QFormula (L[[S.Domain]]) → Bool) : Prop :=
  (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
    (ρ (A.and B).posRel = true ↔ ρ A.posRel = true ∧ ρ B.posRel = true)) ∧
  (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
    (ρ (A.or B).posRel = true ↔ ρ A.posRel = true ∨ ρ B.posRel = true)) ∧
  (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
    (ρ (A.and B).negRel = true ↔ ρ A.negRel = true ∨ ρ B.negRel = true)) ∧
  (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
    (ρ (A.or B).negRel = true ↔ ρ A.negRel = true ∧ ρ B.negRel = true))

theorem isQBivaluationAltClauses_def (S : QStruct.{u, v, w} L)
    (ρ : QFormula (L[[S.Domain]]) → Bool) :
    IsQBivaluationAltClauses S ρ =
      ((∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
          (ρ (A.and B).posRel = true ↔ ρ A.posRel = true ∧ ρ B.posRel = true)) ∧
        (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
          (ρ (A.or B).posRel = true ↔ ρ A.posRel = true ∨ ρ B.posRel = true)) ∧
        (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
          (ρ (A.and B).negRel = true ↔ ρ A.negRel = true ∨ ρ B.negRel = true)) ∧
        (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
          (ρ (A.or B).negRel = true ↔ ρ A.negRel = true ∧ ρ B.negRel = true))) := rfl

theorem isQBivaluationAltClauses_iff (S : QStruct.{u, v, w} L)
    (ρ : QFormula (L[[S.Domain]]) → Bool) :
    IsQBivaluationAltClauses S ρ ↔
      ((∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
          (ρ (A.and B).posRel = true ↔ ρ A.posRel = true ∧ ρ B.posRel = true)) ∧
        (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
          (ρ (A.or B).posRel = true ↔ ρ A.posRel = true ∨ ρ B.posRel = true)) ∧
        (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
          (ρ (A.and B).negRel = true ↔ ρ A.negRel = true ∨ ρ B.negRel = true)) ∧
        (∀ {A B : QFormula (L[[S.Domain]])}, A.IsSent → B.IsSent →
          (ρ (A.or B).negRel = true ↔ ρ A.negRel = true ∧ ρ B.negRel = true))) := by rfl

/-- First-order atomic and quantifier clauses `(1')`–`(3')` and `(8')`–`(13')` for a bivaluation
`ρ` induced by `S`. -/
@[expose] def IsQBivaluationFOClauses (S : QStruct.{u, v, w} L)
    (ρ : QFormula (L[[S.Domain]]) → Bool) : Prop :=
  (∀ {n} (P : L.Relations n) (cs : Fin n → (L[[S.Domain]]).Constants),
    ρ (.pred ((L.lhomWithConstants S.Domain).onRelation P) fun i ↦ .const (cs i)) = true ↔
      (fun i ↦ S.expandDiagram.interpConst (cs i)) ∈ S.posExt P) ∧
  (∀ {n} (P : L.Relations n) (cs : Fin n → (L[[S.Domain]]).Constants),
    ρ (QFormula.pred ((L.lhomWithConstants S.Domain).onRelation P)
        fun i ↦ .const (cs i)).neg = true ↔
      (fun i ↦ S.expandDiagram.interpConst (cs i)) ∈ S.negExt P) ∧
  (∀ {n} (P : L.Relations n) (cs : Fin n → (L[[S.Domain]]).Constants),
    ρ (QFormula.pred ((L.lhomWithConstants S.Domain).onRelation P)
        fun i ↦ .const (cs i)).con = true ↔
      (fun i ↦ S.expandDiagram.interpConst (cs i)) ∈ S.conExt P) ∧
  (∀ {x} {B : QFormula (L[[S.Domain]])}, (B.all x).IsSent →
    (ρ (B.all x) = true ↔ ∀ a : S.Domain, ρ (B.substConst x (L.con a)) = true)) ∧
  (∀ {x} {B : QFormula (L[[S.Domain]])}, (B.ex x).IsSent →
    (ρ (B.ex x) = true ↔ ∃ a : S.Domain, ρ (B.substConst x (L.con a)) = true)) ∧
  (∀ {x} {B : QFormula (L[[S.Domain]])}, (B.all x).IsSent →
    (ρ (B.all x).neg = true ↔ ∃ a : S.Domain, ρ (B.substConst x (L.con a)).neg = true)) ∧
  (∀ {x} {B : QFormula (L[[S.Domain]])}, (B.ex x).IsSent →
    (ρ (B.ex x).neg = true ↔ ∀ a : S.Domain, ρ (B.substConst x (L.con a)).neg = true)) ∧
  (∀ {x} {B : QFormula (L[[S.Domain]])}, (B.all x).IsSent →
    (ρ (B.all x).con = true ↔
      (∀ a : S.Domain,
        ρ (B.substConst x (L.con a)) = true ∧ ρ (B.substConst x (L.con a)).con = true) ∨
      (∃ a : S.Domain,
        ρ (B.substConst x (L.con a)).neg = true ∧ ρ (B.substConst x (L.con a)).con = true))) ∧
  (∀ {x} {B : QFormula (L[[S.Domain]])}, (B.ex x).IsSent →
    (ρ (B.ex x).con = true ↔
      (∃ a : S.Domain,
        ρ (B.substConst x (L.con a)) = true ∧ ρ (B.substConst x (L.con a)).con = true) ∨
      (∀ a : S.Domain,
        ρ (B.substConst x (L.con a)).neg = true ∧ ρ (B.substConst x (L.con a)).con = true)))

theorem isQBivaluationFOClauses_def (S : QStruct.{u, v, w} L)
    (ρ : QFormula (L[[S.Domain]]) → Bool) :
    IsQBivaluationFOClauses S ρ =
      ((∀ {n} (P : L.Relations n) (cs : Fin n → (L[[S.Domain]]).Constants),
          ρ (.pred ((L.lhomWithConstants S.Domain).onRelation P) fun i ↦ .const (cs i)) = true ↔
            (fun i ↦ S.expandDiagram.interpConst (cs i)) ∈ S.posExt P) ∧
        (∀ {n} (P : L.Relations n) (cs : Fin n → (L[[S.Domain]]).Constants),
          ρ (QFormula.pred ((L.lhomWithConstants S.Domain).onRelation P)
              fun i ↦ .const (cs i)).neg = true ↔
            (fun i ↦ S.expandDiagram.interpConst (cs i)) ∈ S.negExt P) ∧
        (∀ {n} (P : L.Relations n) (cs : Fin n → (L[[S.Domain]]).Constants),
          ρ (QFormula.pred ((L.lhomWithConstants S.Domain).onRelation P)
              fun i ↦ .const (cs i)).con = true ↔
            (fun i ↦ S.expandDiagram.interpConst (cs i)) ∈ S.conExt P) ∧
        (∀ {x} {B : QFormula (L[[S.Domain]])}, (B.all x).IsSent →
          (ρ (B.all x) = true ↔ ∀ a : S.Domain, ρ (B.substConst x (L.con a)) = true)) ∧
        (∀ {x} {B : QFormula (L[[S.Domain]])}, (B.ex x).IsSent →
          (ρ (B.ex x) = true ↔ ∃ a : S.Domain, ρ (B.substConst x (L.con a)) = true)) ∧
        (∀ {x} {B : QFormula (L[[S.Domain]])}, (B.all x).IsSent →
          (ρ (B.all x).neg = true ↔ ∃ a : S.Domain, ρ (B.substConst x (L.con a)).neg = true)) ∧
        (∀ {x} {B : QFormula (L[[S.Domain]])}, (B.ex x).IsSent →
          (ρ (B.ex x).neg = true ↔ ∀ a : S.Domain, ρ (B.substConst x (L.con a)).neg = true)) ∧
        (∀ {x} {B : QFormula (L[[S.Domain]])}, (B.all x).IsSent →
          (ρ (B.all x).con = true ↔
            (∀ a : S.Domain,
              ρ (B.substConst x (L.con a)) = true ∧ ρ (B.substConst x (L.con a)).con = true) ∨
            (∃ a : S.Domain,
              ρ (B.substConst x (L.con a)).neg = true ∧ ρ (B.substConst x (L.con a)).con = true))) ∧
        (∀ {x} {B : QFormula (L[[S.Domain]])}, (B.ex x).IsSent →
          (ρ (B.ex x).con = true ↔
            (∃ a : S.Domain,
              ρ (B.substConst x (L.con a)) = true ∧ ρ (B.substConst x (L.con a)).con = true) ∨
            (∀ a : S.Domain,
              ρ (B.substConst x (L.con a)).neg = true ∧
                ρ (B.substConst x (L.con a)).con = true)))) := rfl

theorem isQBivaluationFOClauses_iff (S : QStruct.{u, v, w} L)
    (ρ : QFormula (L[[S.Domain]]) → Bool) :
    IsQBivaluationFOClauses S ρ ↔
      ((∀ {n} (P : L.Relations n) (cs : Fin n → (L[[S.Domain]]).Constants),
          ρ (.pred ((L.lhomWithConstants S.Domain).onRelation P) fun i ↦ .const (cs i)) = true ↔
            (fun i ↦ S.expandDiagram.interpConst (cs i)) ∈ S.posExt P) ∧
        (∀ {n} (P : L.Relations n) (cs : Fin n → (L[[S.Domain]]).Constants),
          ρ (QFormula.pred ((L.lhomWithConstants S.Domain).onRelation P)
              fun i ↦ .const (cs i)).neg = true ↔
            (fun i ↦ S.expandDiagram.interpConst (cs i)) ∈ S.negExt P) ∧
        (∀ {n} (P : L.Relations n) (cs : Fin n → (L[[S.Domain]]).Constants),
          ρ (QFormula.pred ((L.lhomWithConstants S.Domain).onRelation P)
              fun i ↦ .const (cs i)).con = true ↔
            (fun i ↦ S.expandDiagram.interpConst (cs i)) ∈ S.conExt P) ∧
        (∀ {x} {B : QFormula (L[[S.Domain]])}, (B.all x).IsSent →
          (ρ (B.all x) = true ↔ ∀ a : S.Domain, ρ (B.substConst x (L.con a)) = true)) ∧
        (∀ {x} {B : QFormula (L[[S.Domain]])}, (B.ex x).IsSent →
          (ρ (B.ex x) = true ↔ ∃ a : S.Domain, ρ (B.substConst x (L.con a)) = true)) ∧
        (∀ {x} {B : QFormula (L[[S.Domain]])}, (B.all x).IsSent →
          (ρ (B.all x).neg = true ↔ ∃ a : S.Domain, ρ (B.substConst x (L.con a)).neg = true)) ∧
        (∀ {x} {B : QFormula (L[[S.Domain]])}, (B.ex x).IsSent →
          (ρ (B.ex x).neg = true ↔ ∀ a : S.Domain, ρ (B.substConst x (L.con a)).neg = true)) ∧
        (∀ {x} {B : QFormula (L[[S.Domain]])}, (B.all x).IsSent →
          (ρ (B.all x).con = true ↔
            (∀ a : S.Domain,
              ρ (B.substConst x (L.con a)) = true ∧ ρ (B.substConst x (L.con a)).con = true) ∨
            (∃ a : S.Domain,
              ρ (B.substConst x (L.con a)).neg = true ∧ ρ (B.substConst x (L.con a)).con = true))) ∧
        (∀ {x} {B : QFormula (L[[S.Domain]])}, (B.ex x).IsSent →
          (ρ (B.ex x).con = true ↔
            (∃ a : S.Domain,
              ρ (B.substConst x (L.con a)) = true ∧ ρ (B.substConst x (L.con a)).con = true) ∨
            (∀ a : S.Domain,
              ρ (B.substConst x (L.con a)).neg = true ∧
                ρ (B.substConst x (L.con a)).con = true)))) := by rfl

/-- Predicate characterizing bivaluations induced by a $QLET_F^+$-structure `S`. -/
@[expose] def IsQBivaluation (S : QStruct.{u, v, w} L)
    (ρ : QFormula (L[[S.Domain]]) → Bool) : Prop :=
  IsQBivaluationBase S ρ ∧ IsQBivaluationPropClauses S ρ ∧ IsQBivaluationFOClauses S ρ

theorem isQBivaluation_def (S : QStruct.{u, v, w} L) (ρ : QFormula (L[[S.Domain]]) → Bool) :
    IsQBivaluation S ρ =
      (IsQBivaluationBase S ρ ∧ IsQBivaluationPropClauses S ρ ∧ IsQBivaluationFOClauses S ρ) :=
  rfl

theorem isQBivaluation_iff (S : QStruct.{u, v, w} L) (ρ : QFormula (L[[S.Domain]]) → Bool) :
    IsQBivaluation S ρ ↔
      IsQBivaluationBase S ρ ∧ IsQBivaluationPropClauses S ρ ∧ IsQBivaluationFOClauses S ρ :=
  by rfl

/-- Bivalued semantic consequence $\Gamma \models_{QF}^2 A$ over structures with domain in
`Type w`. -/
@[expose] def BivalEntailsOn (Γ : Set (QFormula L)) (A : QFormula L) : Prop :=
  ∀ (S : QStruct.{u, v, w} L) (ρ : QFormula (L[[S.Domain]]) → Bool),
    IsQBivaluation S ρ →
    (∀ B ∈ Γ, ρ (B.mapLang (L.lhomWithConstants S.Domain)) = true) →
    ρ (A.mapLang (L.lhomWithConstants S.Domain)) = true

theorem bivalEntailsOn_def (Γ : Set (QFormula L)) (A : QFormula L) :
    BivalEntailsOn.{u, v, w} Γ A =
      ∀ (S : QStruct.{u, v, w} L) (ρ : QFormula (L[[S.Domain]]) → Bool),
        IsQBivaluation S ρ →
        (∀ B ∈ Γ, ρ (B.mapLang (L.lhomWithConstants S.Domain)) = true) →
        ρ (A.mapLang (L.lhomWithConstants S.Domain)) = true := rfl

/-- Canonical bivalued semantic consequence $\Gamma \models_{QF}^2 A$ at universe level
`max u v` matching `QFormula L`. -/
abbrev BivalEntails (Γ : Set (QFormula L)) (A : QFormula L) : Prop :=
  BivalEntailsOn.{u, v, max u v} Γ A

/-- Under base clauses (1)–(8), propagation clauses (9)–(18) are equivalent to compact clauses
`(4')`–`(7')`. -/
theorem isQBivaluationPropClauses_iff_altClauses {S : QStruct.{u, v, w} L}
    {ρ : QFormula (L[[S.Domain]]) → Bool} (hbase : IsQBivaluationBase S ρ) :
    IsQBivaluationPropClauses S ρ ↔ IsQBivaluationAltClauses S ρ := by
  rcases hbase with ⟨hand, hor, _, hnand, hnor, hcl, _, _⟩
  have hpos : ∀ {X : QFormula (L[[S.Domain]])}, X.IsSent →
      (ρ X.posRel = true ↔ ρ X.con = true ∧ ρ X = true) := fun hX ↦ by
    rw [QFormula.posRel_def, hand ((QFormula.isSent_con _).mpr hX) hX]
  have hneg : ∀ {X : QFormula (L[[S.Domain]])}, X.IsSent →
      (ρ X.negRel = true ↔ ρ X.con = true ∧ ρ X.neg = true) := fun hX ↦ by
    rw [QFormula.negRel_def, hand ((QFormula.isSent_con _).mpr hX) ((QFormula.isSent_neg _).mpr hX)]
  refine ⟨fun ⟨c9, c10, c11, c12, c13, c14, c15, c16, c17, c18⟩ ↦
    ⟨fun hA hB ↦ by
        simp only [hpos ((QFormula.isSent_and _ _).mpr ⟨hA, hB⟩), hpos hA, hpos hB, hand hA hB]
        exact ⟨fun ⟨hc, h1, h2⟩ ↦
            ⟨⟨(c12 hA hB ⟨hc, h1, h2⟩).1, h1⟩, ⟨(c12 hA hB ⟨hc, h1, h2⟩).2, h2⟩⟩,
          fun ⟨⟨hcA, h1⟩, ⟨hcB, h2⟩⟩ ↦ ⟨c9 hA hB ⟨hcA, h1, hcB, h2⟩, h1, h2⟩⟩,
      fun hA hB ↦ by
        simp only [hpos ((QFormula.isSent_or _ _).mpr ⟨hA, hB⟩), hpos hA, hpos hB, hor hA hB]
        exact ⟨fun ⟨hc, hAB⟩ ↦ c17 hA hB ⟨hc, hAB⟩, fun h ↦
          h.elim (fun ⟨hcA, h1⟩ ↦ ⟨c14 hA hB ⟨hcA, h1⟩, .inl h1⟩)
            (fun ⟨hcB, h2⟩ ↦ ⟨c15 hA hB ⟨hcB, h2⟩, .inr h2⟩)⟩,
      fun hA hB ↦ by
        simp only [hneg ((QFormula.isSent_and _ _).mpr ⟨hA, hB⟩), hneg hA, hneg hB, hnand hA hB]
        exact ⟨fun ⟨hc, hAB⟩ ↦ c13 hA hB ⟨hc, hAB⟩, fun h ↦
          h.elim (fun ⟨hcA, hnA⟩ ↦ ⟨c10 hA hB ⟨hcA, hnA⟩, .inl hnA⟩)
            (fun ⟨hcB, hnB⟩ ↦ ⟨c11 hA hB ⟨hcB, hnB⟩, .inr hnB⟩)⟩,
      fun {A B} hA hB ↦ ?_⟩, fun ⟨a4, a5, a6, a7⟩ ↦ ?_⟩
  · simp only [hneg ((QFormula.isSent_or _ _).mpr ⟨hA, hB⟩), hneg hA, hneg hB, hnor hA hB]
    refine ⟨fun ⟨hc, hnA, hnB⟩ ↦ ?_,
      fun ⟨⟨hcA, hnA⟩, ⟨hcB, hnB⟩⟩ ↦ ⟨c16 hA hB ⟨hcA, hnA, hcB, hnB⟩, hnA, hnB⟩⟩
    have hf : ρ (A.or B) = false :=
      (hcl ((QFormula.isSent_or _ _).mpr ⟨hA, hB⟩) hc).mp ((hnor hA hB).mpr ⟨hnA, hnB⟩)
    have hAf : ρ A = false :=
      Bool.eq_false_iff.mpr fun h1 ↦ Bool.false_ne_true (hf ▸ (hor hA hB).mpr (.inl h1))
    have hBf : ρ B = false :=
      Bool.eq_false_iff.mpr fun h2 ↦ Bool.false_ne_true (hf ▸ (hor hA hB).mpr (.inr h2))
    exact ⟨⟨(c18 hA hB ⟨hc, hAf, hBf⟩).1, hnA⟩, ⟨(c18 hA hB ⟨hc, hAf, hBf⟩).2, hnB⟩⟩
  · refine ⟨fun hA hB ⟨hcA, h1, hcB, h2⟩ ↦
        ((hpos ((QFormula.isSent_and _ _).mpr ⟨hA, hB⟩)).mp
          ((a4 hA hB).mpr ⟨(hpos hA).mpr ⟨hcA, h1⟩, (hpos hB).mpr ⟨hcB, h2⟩⟩)).1,
      fun hA hB ⟨hcA, hnA⟩ ↦ ((hneg ((QFormula.isSent_and _ _).mpr ⟨hA, hB⟩)).mp
        ((a6 hA hB).mpr (.inl ((hneg hA).mpr ⟨hcA, hnA⟩)))).1,
      fun hA hB ⟨hcB, hnB⟩ ↦ ((hneg ((QFormula.isSent_and _ _).mpr ⟨hA, hB⟩)).mp
        ((a6 hA hB).mpr (.inr ((hneg hB).mpr ⟨hcB, hnB⟩)))).1,
      fun hA hB ⟨hc, h1, h2⟩ ↦
        let hp := (a4 hA hB).mp
          ((hpos ((QFormula.isSent_and _ _).mpr ⟨hA, hB⟩)).mpr ⟨hc, (hand hA hB).mpr ⟨h1, h2⟩⟩)
        ⟨((hpos hA).mp hp.1).1, ((hpos hB).mp hp.2).1⟩,
      fun hA hB ⟨hc, hnAB⟩ ↦
        ((a6 hA hB).mp ((hneg ((QFormula.isSent_and _ _).mpr ⟨hA, hB⟩)).mpr
          ⟨hc, (hnand hA hB).mpr hnAB⟩)).imp (fun h ↦ (hneg hA).mp h) (fun h ↦ (hneg hB).mp h),
      fun hA hB ⟨hcA, h1⟩ ↦ ((hpos ((QFormula.isSent_or _ _).mpr ⟨hA, hB⟩)).mp
        ((a5 hA hB).mpr (.inl ((hpos hA).mpr ⟨hcA, h1⟩)))).1,
      fun hA hB ⟨hcB, h2⟩ ↦ ((hpos ((QFormula.isSent_or _ _).mpr ⟨hA, hB⟩)).mp
        ((a5 hA hB).mpr (.inr ((hpos hB).mpr ⟨hcB, h2⟩)))).1,
      fun hA hB ⟨hcA, hnA, hcB, hnB⟩ ↦
        ((hneg ((QFormula.isSent_or _ _).mpr ⟨hA, hB⟩)).mp
          ((a7 hA hB).mpr ⟨(hneg hA).mpr ⟨hcA, hnA⟩, (hneg hB).mpr ⟨hcB, hnB⟩⟩)).1,
      fun hA hB ⟨hc, hAB⟩ ↦
        ((a5 hA hB).mp ((hpos ((QFormula.isSent_or _ _).mpr ⟨hA, hB⟩)).mpr
          ⟨hc, (hor hA hB).mpr hAB⟩)).imp (fun h ↦ (hpos hA).mp h) (fun h ↦ (hpos hB).mp h),
      fun {A B} hA hB ⟨hc, hAf, hBf⟩ ↦ ?_⟩
    have horf : ρ (A.or B) = false := Bool.eq_false_iff.mpr fun horv ↦
      ((hor hA hB).mp horv).elim (Bool.eq_false_iff.mp hAf) (Bool.eq_false_iff.mp hBf)
    have hn := (a7 hA hB).mp
      ((hneg ((QFormula.isSent_or _ _).mpr ⟨hA, hB⟩)).mpr
        ⟨hc, (hcl ((QFormula.isSent_or _ _).mpr ⟨hA, hB⟩) hc).mpr horf⟩)
    exact ⟨((hneg hA).mp hn.1).1, ((hneg hB).mp hn.2).1⟩

/-- Bivaluation $\rho_v$ induced by a six-valued structure `S`, sending `A` to `(diagramVal S
A).pos`. -/
@[expose] noncomputable def bivalOfVal (S : QStruct.{u, v, w} L)
    (A : QFormula (L[[S.Domain]])) : Bool :=
  (diagramVal S A).pos

@[simp] theorem bivalOfVal_apply (S : QStruct.{u, v, w} L) (A : QFormula (L[[S.Domain]])) :
    bivalOfVal S A = (diagramVal S A).pos := rfl

private lemma isQBivaluationBase_bivalOfVal (S : QStruct.{u, v, w} L) :
    IsQBivaluationBase S (bivalOfVal S) := by
  simp only [IsQBivaluationBase, bivalOfVal_apply, diagramVal_and, diagramVal_or,
    diagramVal_neg, diagramVal_con]
  exact ⟨fun _ _ ↦ (by decide : ∀ z w : TwistVal, (z.and w).pos = true ↔
        z.pos = true ∧ w.pos = true) _ _,
    fun _ _ ↦ (by decide : ∀ z w : TwistVal, (z.or w).pos = true ↔
        z.pos = true ∨ w.pos = true) _ _,
    fun _ ↦ (by decide : ∀ z : TwistVal, z.negOp.negOp.pos = true ↔ z.pos = true) _,
    fun _ _ ↦ (by decide : ∀ z w : TwistVal, (z.and w).negOp.pos = true ↔
        z.negOp.pos = true ∨ w.negOp.pos = true) _ _,
    fun _ _ ↦ (by decide : ∀ z w : TwistVal, (z.or w).negOp.pos = true ↔
        z.negOp.pos = true ∧ w.negOp.pos = true) _ _,
    fun _ ↦ (by decide : ∀ z : TwistVal, z.conOp.pos = true →
        (z.negOp.pos = true ↔ z.pos = false)) _,
    fun _ ↦ (by decide : ∀ z : TwistVal, z.conOp.conOp.pos = true) _,
    fun _ ↦ (by decide : ∀ z : TwistVal, z.negOp.conOp.pos = z.conOp.pos) _⟩

/-- Characterization of `IsQBivaluation` via base, compact alt, and first-order clauses. -/
theorem isQBivaluation_iff_base_alt_fo {S : QStruct.{u, v, w} L}
    {ρ : QFormula (L[[S.Domain]]) → Bool} :
    IsQBivaluation S ρ ↔
      IsQBivaluationBase S ρ ∧ IsQBivaluationAltClauses S ρ ∧ IsQBivaluationFOClauses S ρ := by
  refine ⟨fun ⟨hb, hp, hfo⟩ ↦ ⟨hb, (isQBivaluationPropClauses_iff_altClauses hb).mp hp, hfo⟩,
    fun ⟨hb, ha, hfo⟩ ↦ ⟨hb, (isQBivaluationPropClauses_iff_altClauses hb).mpr ha, hfo⟩⟩

/-- The bivaluation `bivalOfVal S` satisfies `IsQBivaluation S`. -/
theorem isQBivaluation_bivalOfVal (S : QStruct.{u, v, w} L) :
    IsQBivaluation S (bivalOfVal S) := by
  rw [isQBivaluation_iff_base_alt_fo]
  refine ⟨isQBivaluationBase_bivalOfVal S, ?_, ?_⟩
  · simp only [IsQBivaluationAltClauses, bivalOfVal_apply, diagramVal_posRel, diagramVal_negRel,
      diagramVal_and, diagramVal_or]
    exact ⟨fun _ _ ↦ (by decide : ∀ z w : TwistVal, ((z.and w).conOp.and (z.and w)).pos = true ↔
          (z.conOp.and z).pos = true ∧ (w.conOp.and w).pos = true) _ _,
      fun _ _ ↦ (by decide : ∀ z w : TwistVal, ((z.or w).conOp.and (z.or w)).pos = true ↔
          (z.conOp.and z).pos = true ∨ (w.conOp.and w).pos = true) _ _,
      fun _ _ ↦ (by decide : ∀ z w : TwistVal,
          ((z.and w).conOp.and (z.and w).negOp).pos = true ↔
          (z.conOp.and z.negOp).pos = true ∨ (w.conOp.and w.negOp).pos = true) _ _,
      fun _ _ ↦ (by decide : ∀ z w : TwistVal,
          ((z.or w).conOp.and (z.or w).negOp).pos = true ↔
          (z.conOp.and z.negOp).pos = true ∧ (w.conOp.and w.negOp).pos = true) _ _⟩
  · refine ⟨fun P cs ↦ ?_, fun P cs ↦ ?_, fun P cs ↦ ?_,
      fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩
    · simp only [bivalOfVal_apply, diagramVal_pred, evalTermClosed_const]
      exact Iff.rfl
    · simp only [bivalOfVal_apply, diagramVal_neg, diagramVal_pred, evalTermClosed_const,
        TwistVal.pos_negOp]
      exact Iff.rfl
    · simp only [bivalOfVal_apply, diagramVal_con, diagramVal_pred, evalTermClosed_const,
        TwistVal.pos_conOp]
      exact Iff.rfl
    · simp [bivalOfVal]
    · simp [bivalOfVal]
    · simp [bivalOfVal, TwistVal.pos_negOp]
    · simp [bivalOfVal, TwistVal.pos_negOp]
    · simp only [bivalOfVal_apply, diagramVal_con, diagramVal_neg, TwistVal.pos_conOp,
        TwistVal.pos_negOp]
      exact (rel_diagramVal_all_eq_true_iff S _ _).trans
        (or_congr (forall_congr' fun _ ↦ and_comm) (exists_congr fun _ ↦ and_comm))
    · simp only [bivalOfVal_apply, diagramVal_con, diagramVal_neg, TwistVal.pos_conOp,
        TwistVal.pos_negOp]
      exact (rel_diagramVal_ex_eq_true_iff S _ _).trans
        (or_congr (exists_congr fun _ ↦ and_comm) (forall_congr' fun _ ↦ and_comm))

/-- Snapshot validity of `(ρ A, ρ (¬A), ρ (∘A))` for a sentence `A` under `IsQBivaluationBase`. -/
theorem IsQBivaluationBase.isSnapshot {S : QStruct.{u, v, w} L}
    {ρ : QFormula (L[[S.Domain]]) → Bool} (hbase : IsQBivaluationBase S ρ)
    {A : QFormula (L[[S.Domain]])} (hA : A.IsSent) : IsSnapshot (ρ A, ρ A.neg, ρ A.con) := by
  rw [isSnapshot_iff]; dsimp only
  have hcl : ρ A.con = true → (ρ A.neg = true ↔ ρ A = false) := hbase.2.2.2.2.2.1 hA
  refine ⟨fun hcon ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ by rw [(hcl h3).mp h2] at h1; cases h1⟩
  cases hAv : ρ A
  · exact .inr ((hcl hcon).mpr hAv)
  · exact .inl rfl

/-- Six-valued valuation $v_\rho$ induced by a bivaluation `ρ` satisfying `IsQBivaluation S ρ`,
mapping each sentence `A` to `(ρ A, ρ (¬A), ρ (∘A))`. -/
@[expose] def valOfBival {S : QStruct.{u, v, w} L} {ρ : QFormula (L[[S.Domain]]) → Bool}
    (hρ : IsQBivaluation S ρ) (A : QFormula (L[[S.Domain]])) (hA : A.IsSent) : TwistVal :=
  TwistVal.mk (ρ A) (ρ A.neg) (ρ A.con) (hρ.1.isSnapshot hA)

@[simp] theorem pos_valOfBival {S : QStruct.{u, v, w} L} {ρ : QFormula (L[[S.Domain]]) → Bool}
    (hρ : IsQBivaluation S ρ) {A : QFormula (L[[S.Domain]])} (hA : A.IsSent) :
    (valOfBival hρ A hA).pos = ρ A := TwistVal.pos_mk _ _ _ _

@[simp] theorem neg_valOfBival {S : QStruct.{u, v, w} L} {ρ : QFormula (L[[S.Domain]]) → Bool}
    (hρ : IsQBivaluation S ρ) {A : QFormula (L[[S.Domain]])} (hA : A.IsSent) :
    (valOfBival hρ A hA).neg = ρ A.neg := TwistVal.neg_mk _ _ _ _

@[simp] theorem rel_valOfBival {S : QStruct.{u, v, w} L} {ρ : QFormula (L[[S.Domain]]) → Bool}
    (hρ : IsQBivaluation S ρ) {A : QFormula (L[[S.Domain]])} (hA : A.IsSent) :
    (valOfBival hρ A hA).rel = ρ A.con := TwistVal.rel_mk _ _ _ _

private lemma exists_const_pred_of_isSent {L₀ : Language.{u, v}} {n : ℕ}
    {P : L₀.Relations n} {ts : Fin n → QTerm L₀} (hs : (QFormula.pred P ts).IsSent) :
    ∃ cs : Fin n → L₀.Constants, ts = fun i ↦ .const (cs i) := by
  have hf : ∀ i, ∃ c : L₀.Constants, ts i = .const c := fun i ↦ by
    cases hti : ts i with
    | var x =>
      exfalso
      have hm : x ∈ (QFormula.pred P ts).freeVars :=
        Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, by simp [hti]⟩
      simp [hs.1] at hm
    | const c => exact ⟨c, rfl⟩
  choose cs hcs using hf
  exact ⟨cs, funext hcs⟩

private lemma diagramVal_eq_valOfBival_aux {S : QStruct.{u, v, w} L}
    {ρ : QFormula (L[[S.Domain]]) → Bool} (hρ : IsQBivaluation S ρ) :
    ∀ (n : ℕ) (A : QFormula (L[[S.Domain]])), A.complexity ≤ n → (hA : A.IsSent) →
      diagramVal S A = valOfBival hρ A hA
  | 0, A, hcmp, _ => absurd A.complexity_pos (by omega)
  | n + 1, .pred P ts, _, hA => by
    rcases P with P₀ | e
    · rcases exists_const_pred_of_isSent hA with ⟨cs, rfl⟩
      have hfo := hρ.2.2
      change diagramVal S (.pred ((L.lhomWithConstants S.Domain).onRelation P₀) _) = _
      apply TwistVal.ext
      · rw [Bool.eq_iff_iff]; simp only [diagramVal_pred, evalTermClosed_const, pos_valOfBival]
        exact (hfo.1 P₀ cs).symm
      · rw [Bool.eq_iff_iff]; simp only [diagramVal_pred, evalTermClosed_const, neg_valOfBival]
        exact (hfo.2.1 P₀ cs).symm
      · rw [Bool.eq_iff_iff]; simp only [diagramVal_pred, evalTermClosed_const, rel_valOfBival]
        exact (hfo.2.2.1 P₀ cs).symm
    · exact Empty.elim e
  | n + 1, .neg B, hcmp, hA => by
    simp only [QFormula.complexity_neg] at hcmp
    have hBs : B.IsSent := (QFormula.isSent_neg B).mp hA
    rw [diagramVal_neg, diagramVal_eq_valOfBival_aux hρ n B (by omega) hBs]
    have ⟨_, _, hdn, _, _, _, _, hcn⟩ := hρ.1
    apply TwistVal.ext
    · rfl
    · simp only [TwistVal.neg_negOp, pos_valOfBival, neg_valOfBival]
      exact (Bool.eq_iff_iff.mpr (hdn hBs)).symm
    · simp only [TwistVal.rel_negOp, rel_valOfBival]
      exact (hcn hBs).symm
  | n + 1, .con B, hcmp, hA => by
    simp only [QFormula.complexity_con] at hcmp
    have hBs : B.IsSent := (QFormula.isSent_con B).mp hA
    rw [diagramVal_con, diagramVal_eq_valOfBival_aux hρ n B (by omega) hBs]
    have ⟨_, _, _, _, _, hcl, hcc, _⟩ := hρ.1
    apply TwistVal.ext
    · rfl
    · simp only [TwistVal.neg_conOp, rel_valOfBival, neg_valOfBival]
      have hinc := hcl ((QFormula.isSent_con B).mpr hBs) (hcc hBs)
      cases h1 : ρ B.con <;> cases h2 : ρ B.con.neg <;> simp_all
    · simp only [TwistVal.rel_conOp, rel_valOfBival]
      exact (hcc hBs).symm
  | n + 1, .and B C, hcmp, hA => by
    simp only [QFormula.complexity_and] at hcmp
    have hBC := (QFormula.isSent_and B C).mp hA
    have ⟨⟨hand, _, _, hnand, _, _, _, _⟩, ⟨a4, _, a6, _⟩, _⟩ :=
      isQBivaluation_iff_base_alt_fo.mp hρ
    have hcon_iff : ∀ {X : QFormula (L[[S.Domain]])}, X.IsSent →
        (ρ X.con = true ↔ ρ X.posRel = true ∨ ρ X.negRel = true) := fun {X} hX ↦ by
      rw [QFormula.posRel_def, QFormula.negRel_def,
        hand ((QFormula.isSent_con _).mpr hX) hX,
        hand ((QFormula.isSent_con _).mpr hX) ((QFormula.isSent_neg _).mpr hX)]
      refine ⟨fun hc ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      cases hXv : ρ X
      · exact .inr ⟨hc, (hρ.1.2.2.2.2.2.1 hX hc).mpr hXv⟩
      · exact .inl ⟨hc, rfl⟩
    have hpos : ∀ {X : QFormula (L[[S.Domain]])}, X.IsSent →
        (ρ X.posRel = true ↔ ρ X.con = true ∧ ρ X = true) := fun hX ↦ by
      rw [QFormula.posRel_def, hand ((QFormula.isSent_con _).mpr hX) hX]
    have hneg : ∀ {X : QFormula (L[[S.Domain]])}, X.IsSent →
        (ρ X.negRel = true ↔ ρ X.con = true ∧ ρ X.neg = true) := fun hX ↦ by
      rw [QFormula.negRel_def,
        hand ((QFormula.isSent_con _).mpr hX) ((QFormula.isSent_neg _).mpr hX)]
    rw [diagramVal_and, diagramVal_eq_valOfBival_aux hρ n B (by omega) hBC.1,
      diagramVal_eq_valOfBival_aux hρ n C (by omega) hBC.2]
    apply TwistVal.ext
    · simp only [TwistVal.pos_and, pos_valOfBival]; rw [Bool.eq_iff_iff, hand hBC.1 hBC.2]
      cases ρ B <;> cases ρ C <;> decide
    · simp only [TwistVal.neg_and, neg_valOfBival]; rw [Bool.eq_iff_iff, hnand hBC.1 hBC.2]
      cases ρ B.neg <;> cases ρ C.neg <;> decide
    · simp only [TwistVal.rel_and, rel_valOfBival, pos_valOfBival, neg_valOfBival]
      rw [Bool.eq_iff_iff, hcon_iff hA, a4 hBC.1 hBC.2, a6 hBC.1 hBC.2,
        hpos hBC.1, hpos hBC.2, hneg hBC.1, hneg hBC.2]
      cases ρ B <;> cases ρ B.neg <;> cases ρ B.con <;>
        cases ρ C <;> cases ρ C.neg <;> cases ρ C.con <;> decide
  | n + 1, .or B C, hcmp, hA => by
    simp only [QFormula.complexity_or] at hcmp
    have hBC := (QFormula.isSent_or B C).mp hA
    have ⟨⟨hand, hor, _, _, hnor, _, _, _⟩, ⟨_, a5, _, a7⟩, _⟩ :=
      isQBivaluation_iff_base_alt_fo.mp hρ
    have hcon_iff : ∀ {X : QFormula (L[[S.Domain]])}, X.IsSent →
        (ρ X.con = true ↔ ρ X.posRel = true ∨ ρ X.negRel = true) := fun {X} hX ↦ by
      rw [QFormula.posRel_def, QFormula.negRel_def,
        hand ((QFormula.isSent_con _).mpr hX) hX,
        hand ((QFormula.isSent_con _).mpr hX) ((QFormula.isSent_neg _).mpr hX)]
      refine ⟨fun hc ↦ ?_, fun h ↦ h.elim And.left And.left⟩
      cases hXv : ρ X
      · exact .inr ⟨hc, (hρ.1.2.2.2.2.2.1 hX hc).mpr hXv⟩
      · exact .inl ⟨hc, rfl⟩
    have hpos : ∀ {X : QFormula (L[[S.Domain]])}, X.IsSent →
        (ρ X.posRel = true ↔ ρ X.con = true ∧ ρ X = true) := fun hX ↦ by
      rw [QFormula.posRel_def, hand ((QFormula.isSent_con _).mpr hX) hX]
    have hneg : ∀ {X : QFormula (L[[S.Domain]])}, X.IsSent →
        (ρ X.negRel = true ↔ ρ X.con = true ∧ ρ X.neg = true) := fun hX ↦ by
      rw [QFormula.negRel_def,
        hand ((QFormula.isSent_con _).mpr hX) ((QFormula.isSent_neg _).mpr hX)]
    rw [diagramVal_or, diagramVal_eq_valOfBival_aux hρ n B (by omega) hBC.1,
      diagramVal_eq_valOfBival_aux hρ n C (by omega) hBC.2]
    apply TwistVal.ext
    · simp only [TwistVal.pos_or, pos_valOfBival]; rw [Bool.eq_iff_iff, hor hBC.1 hBC.2]
      cases ρ B <;> cases ρ C <;> decide
    · simp only [TwistVal.neg_or, neg_valOfBival]; rw [Bool.eq_iff_iff, hnor hBC.1 hBC.2]
      cases ρ B.neg <;> cases ρ C.neg <;> decide
    · simp only [TwistVal.rel_or, rel_valOfBival, pos_valOfBival, neg_valOfBival]
      rw [Bool.eq_iff_iff, hcon_iff hA, a5 hBC.1 hBC.2, a7 hBC.1 hBC.2,
        hpos hBC.1, hpos hBC.2, hneg hBC.1, hneg hBC.2]
      cases ρ B <;> cases ρ B.neg <;> cases ρ B.con <;>
        cases ρ C <;> cases ρ C.neg <;> cases ρ C.con <;> decide
  | n + 1, .all x B, hcmp, hA => by
    simp only [QFormula.complexity_all] at hcmp
    have hih : ∀ a : S.Domain,
        diagramVal S (B.substConst x (L.con a)) =
          valOfBival hρ (B.substConst x (L.con a)) (hA.substConst_of_all (L.con a)) := fun a ↦
      diagramVal_eq_valOfBival_aux hρ n _ (by simp; omega) _
    have hfo := hρ.2.2
    rw [diagramVal_all]
    simp_rw [hih]
    apply TwistVal.ext
    · rw [Bool.eq_iff_iff, TwistVal.pos_forallOp_eq_true_iff, pos_valOfBival]
      simpa only [pos_valOfBival] using (hfo.2.2.2.1 hA).symm
    · rw [Bool.eq_iff_iff, TwistVal.neg_forallOp_eq_true_iff, neg_valOfBival]
      simpa only [neg_valOfBival] using (hfo.2.2.2.2.2.1 hA).symm
    · rw [Bool.eq_iff_iff, TwistVal.rel_forallOp_eq_true_iff, rel_valOfBival]
      have hcon := (hfo.2.2.2.2.2.2.2.1 hA).symm
      simp only [rel_valOfBival, pos_valOfBival, neg_valOfBival]
      exact (or_congr (forall_congr' fun _ ↦ and_comm) (exists_congr fun _ ↦ and_comm)).trans hcon
  | n + 1, .ex x B, hcmp, hA => by
    simp only [QFormula.complexity_ex] at hcmp
    have hih : ∀ a : S.Domain,
        diagramVal S (B.substConst x (L.con a)) =
          valOfBival hρ (B.substConst x (L.con a)) (hA.substConst_of_ex (L.con a)) := fun a ↦
      diagramVal_eq_valOfBival_aux hρ n _ (by simp; omega) _
    have hfo := hρ.2.2
    rw [diagramVal_ex]
    simp_rw [hih]
    apply TwistVal.ext
    · rw [Bool.eq_iff_iff, TwistVal.pos_existsOp_eq_true_iff, pos_valOfBival]
      simpa only [pos_valOfBival] using (hfo.2.2.2.2.1 hA).symm
    · rw [Bool.eq_iff_iff, TwistVal.neg_existsOp_eq_true_iff, neg_valOfBival]
      simpa only [neg_valOfBival] using (hfo.2.2.2.2.2.2.1 hA).symm
    · rw [Bool.eq_iff_iff, TwistVal.rel_existsOp_eq_true_iff, rel_valOfBival]
      have hcon := (hfo.2.2.2.2.2.2.2.2 hA).symm
      simp only [rel_valOfBival, pos_valOfBival, neg_valOfBival]
      exact (or_congr (exists_congr fun _ ↦ and_comm) (forall_congr' fun _ ↦ and_comm)).trans hcon

/-- Any bivaluation `ρ` satisfying `IsQBivaluation S ρ` induces `diagramVal S` on all sentences. -/
theorem diagramVal_eq_valOfBival_of_isSent {S : QStruct.{u, v, w} L}
    {ρ : QFormula (L[[S.Domain]]) → Bool} (hρ : IsQBivaluation S ρ)
    {A : QFormula (L[[S.Domain]])} (hA : A.IsSent) :
    diagramVal S A = valOfBival hρ A hA :=
  diagramVal_eq_valOfBival_aux hρ A.complexity A le_rfl hA

/-- Any bivaluation `ρ` satisfying `IsQBivaluation S ρ` agrees with `bivalOfVal S` on every
sentence. -/
theorem bival_eq_bivalOfVal_of_isSent {S : QStruct.{u, v, w} L}
    {ρ : QFormula (L[[S.Domain]]) → Bool} (hρ : IsQBivaluation S ρ)
    {A : QFormula (L[[S.Domain]])} (hA : A.IsSent) :
    ρ A = bivalOfVal S A := by
  have heq := congrArg TwistVal.pos (diagramVal_eq_valOfBival_of_isSent hρ hA)
  simpa using heq.symm

/-- Equivalence between six-valued and bivalued semantic consequence for sets of sentences
`Γ ∪ {A} ⊆ Sent(L)`. -/
theorem sixValEntailsOn_iff_bivalEntailsOn {Γ : Set (QFormula L)} {A : QFormula L}
    (hΓ : ∀ B ∈ Γ, B.IsSent) (hA : A.IsSent) :
    SixValEntailsOn.{u, v, w} Γ A ↔ BivalEntailsOn.{u, v, w} Γ A := by
  refine ⟨fun h6 S ρ hρ hG ↦ ?_, fun h2 S hG ↦ ?_⟩
  · have hS : S.Models A := h6 S fun B hB ↦ by
      rw [QStruct.models_iff, ← bivalOfVal_apply,
        ← bival_eq_bivalOfVal_of_isSent hρ ((QFormula.isSent_mapLang _ _).mpr (hΓ B hB))]
      exact hG B hB
    rw [QStruct.models_iff, ← bivalOfVal_apply,
      ← bival_eq_bivalOfVal_of_isSent hρ ((QFormula.isSent_mapLang _ _).mpr hA)] at hS
    exact hS
  · exact h2 S (bivalOfVal S) (isQBivaluation_bivalOfVal S) hG

/-- Canonical-universe equivalence $\Gamma \models_{QF}^6 A \leftrightarrow \Gamma \models_{QF}^2 A$
for sentences `Γ ∪ {A} ⊆ Sent(L)`. -/
theorem sixValEntails_iff_bivalEntails {Γ : Set (QFormula L)} {A : QFormula L}
    (hΓ : ∀ B ∈ Γ, B.IsSent) (hA : A.IsSent) :
    SixValEntails Γ A ↔ BivalEntails Γ A :=
  sixValEntailsOn_iff_bivalEntailsOn hΓ hA

end BivaluedSemantics

end
end Papers.arxiv_2604_18526
