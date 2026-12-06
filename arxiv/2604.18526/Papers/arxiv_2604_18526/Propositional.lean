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

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2604_18526.TwistAlgebra
import Mathlib.Order.Zorn

/-!
# Propositional Logic $LET_F^+$: Syntax, Natural Deduction, and Semantics

This module formalizes the sentential logic of evidence and truth $LET_F^+$ (and its minimal
subsystem $LET_F^-$): propositional syntax over an arbitrary variable type `V`, derived
connectives ($A^T, A^F, \bullet A, A \to B$), generalized literals and complexity, natural
deduction systems $LET_F^-$ and $ND_F$, bivalued semantics ($\models_F^2$) and compact propagation
clauses, six-valued twist semantics ($\models_F^6$), semantic equivalence, soundness and Zorn
completeness of $ND_F$, and material implication counterexamples and classical recovery.

## Main declarations

- `PropFormula`: formulas over `V`, `posRel`, `negRel`, `incon`, `matImp`, `IsAtomic`,
  `IsGenLiteral`, and `complexity`.
- `NDFMinus`, `NDF`: natural deduction for $LET_F^-$ and $LET_F^+$, with `NDF.mono`, `NDF.cut`,
  `NDF.iff_exists_finite_subset`, and `PropFormula.MutuallyDerivable`.
- `IsBivaluationBase`, `IsBivaluationPropClauses`, `IsBivaluation`, `IsBivaluationAltClauses`,
  `PropFormula.BivalEntails`, `isBivaluationPropClauses_iff_altClauses`.
- `PropFormula.evalTwist`, `IsSixValuation`, `sixValuationEquiv`, `PropFormula.SixValEntails`,
  `PropFormula.sixValEntails_iff_bivalEntails`, `ndf_iff_sixValEntails`, `ndf_iff_bivalEntails`,
  `ndf_sixValEntails_bivalEntails_tfae`.
- `not_ndf_matImp_mp_of_ne`, `not_forall_ndf_matImp_mp`, `not_ndf_empty_matImp_self`,
  `ndf_con_matImp_mp`, `not_forall_ndf_matImp_deduction`, `ndf_con_matImp_deduction`.

## Source correspondence

`QLETF+.tex`:
- **Section 2** (lines 251–768):
  - Language $\mathcal{L}_0$ & **Def. 2.1–2.2** (line 407): `PropFormula`, `PropFormula.IsAtomic`,
    `PropFormula.posRel`, `PropFormula.negRel`, `NDFMinus`, `NDF`, `NDF.of_ndfMinus`,
    `ndf_posRel_negRel_explosion`, `not_ndf_empty_posRel_or_negRel`.
  - **Def. 2.4 & 2.6**: `IsBivaluationBase`, `IsBivaluationPropClauses`, `IsBivaluation`,
    `PropFormula.BivalEntails`, `PropFormula.evalTwist`, `IsSixValuation`,
    `isSixValuation_evalTwist`, `eq_evalTwist_of_isSixValuation`, `sixValuationEquiv`,
    `PropFormula.SixValEntails`.
  - **Theorem 2.7**: `PropFormula.sixValEntails_iff_bivalEntails`, `NDF.sixValEntails`,
    `NDF.bivalEntails`, `ndf_of_bivalEntails`, `ndf_iff_sixValEntails`, `ndf_iff_bivalEntails`,
    `ndf_sixValEntails_bivalEntails_tfae`.
- **Section 3** (lines 774–789 and 944–1083):
  - Material implication (lines 774–789) & **Prop. 3.3**: `PropFormula.matImp`,
    `not_ndf_matImp_mp_of_ne`, `not_forall_ndf_matImp_mp`, `not_ndf_empty_matImp_self`,
    `not_forall_ndf_matImp_deduction`, `ndf_con_matImp_mp`, `ndf_con_matImp_deduction_insert`,
    `ndf_con_matImp_deduction`, `PropFormula.incon`.
  - **Lemma 3.4 & Def. 3.5–3.6**: `IsBivaluation.con_of_con_and`, `IsBivaluation.con_of_con_or`,
    `IsBivaluation.con_eq_true_iff_incon_eq_false`, `PropFormula.IsGenLiteral`,
    `PropFormula.complexity`.
- **Section 4.2** (Def. 4.7, **Prop. 4.8**): `IsBivaluationAltClauses`,
  `isBivaluationPropClauses_iff_altClauses`, `isBivaluation_iff_base_and_altClauses`.
-/

public section

namespace Papers.arxiv_2604_18526

/-! ### 1. Propositional Syntax, Generalized Literals, and Formula Complexity -/

/-- Propositional formulas of $\mathcal{L}_0$ over variables `V` and connectives `∧, ∨, ¬, ∘`. -/
inductive PropFormula (V : Type*) : Type _
  | atom (p : V) : PropFormula V
  | neg (A : PropFormula V) : PropFormula V
  | and (A B : PropFormula V) : PropFormula V
  | or (A B : PropFormula V) : PropFormula V
  | con (A : PropFormula V) : PropFormula V
  deriving DecidableEq

namespace PropFormula
section Syntax
variable {V : Type*}

/-- Reliable positive information formula $A^T := \circ A \land A$. -/
@[expose] def posRel (A : PropFormula V) : PropFormula V := .and (.con A) A
/-- Reliable negative information formula $A^F := \circ A \land \neg A$. -/
@[expose] def negRel (A : PropFormula V) : PropFormula V := .and (.con A) (.neg A)
/-- Non-classicality (unreliability) operator $\bullet A := \neg \circ A$. -/
@[expose] def incon (A : PropFormula V) : PropFormula V := .neg (.con A)
/-- Material implication $A \to B := \neg A \lor B$. -/
@[expose] def matImp (A B : PropFormula V) : PropFormula V := .or (.neg A) B

theorem posRel_def (A : PropFormula V) : A.posRel = A.con.and A := rfl
theorem negRel_def (A : PropFormula V) : A.negRel = A.con.and A.neg := rfl
theorem incon_def (A : PropFormula V) : A.incon = A.con.neg := rfl
theorem matImp_def (A B : PropFormula V) : A.matImp B = A.neg.or B := rfl
/-- A propositional formula is atomic when it is of the form `PropFormula.atom p` for some `p`. -/
@[expose] def IsAtomic (A : PropFormula V) : Prop := ∃ p : V, A = .atom p
theorem isAtomic_def (A : PropFormula V) : A.IsAtomic = ∃ p : V, A = .atom p := rfl
theorem isAtomic_iff (A : PropFormula V) : A.IsAtomic ↔ ∃ p : V, A = .atom p := Iff.rfl
@[simp] theorem isAtomic_atom (p : V) : (PropFormula.atom p).IsAtomic := ⟨p, rfl⟩
@[simp] theorem not_isAtomic_neg (A : PropFormula V) : ¬A.neg.IsAtomic := by rintro ⟨_, ⟨⟩⟩
@[simp] theorem not_isAtomic_and (A B : PropFormula V) : ¬(A.and B).IsAtomic := by rintro ⟨_, ⟨⟩⟩
@[simp] theorem not_isAtomic_or (A B : PropFormula V) : ¬(A.or B).IsAtomic := by rintro ⟨_, ⟨⟩⟩
@[simp] theorem not_isAtomic_con (A : PropFormula V) : ¬A.con.IsAtomic := by rintro ⟨_, ⟨⟩⟩
/-- A generalized literal is an atom `p`, negated atom `¬p`, or reliability atom `∘p` (`p : V`). -/
@[expose] def IsGenLiteral (A : PropFormula V) : Prop :=
  ∃ p : V, A = .atom p ∨ A = .neg (.atom p) ∨ A = .con (.atom p)
theorem isGenLiteral_def (A : PropFormula V) :
    A.IsGenLiteral = ∃ p : V, A = .atom p ∨ A = .neg (.atom p) ∨ A = .con (.atom p) := rfl
theorem isGenLiteral_iff (A : PropFormula V) :
    A.IsGenLiteral ↔ ∃ p : V, A = .atom p ∨ A = .neg (.atom p) ∨ A = .con (.atom p) := Iff.rfl
/-- Characterization of generalized literals in terms of `IsAtomic`. -/
theorem isGenLiteral_iff_exists_isAtomic (A : PropFormula V) :
    A.IsGenLiteral ↔ ∃ B : PropFormula V, B.IsAtomic ∧ (A = B ∨ A = B.neg ∨ A = B.con) :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨.atom p, ⟨p, rfl⟩, hp⟩, fun ⟨_, ⟨p, rfl⟩, hp⟩ ↦ ⟨p, hp⟩⟩
@[simp] theorem isGenLiteral_atom (p : V) : (PropFormula.atom p).IsGenLiteral := ⟨p, Or.inl rfl⟩
@[simp] theorem isGenLiteral_neg_atom (p : V) : (PropFormula.atom p).neg.IsGenLiteral :=
  ⟨p, Or.inr (Or.inl rfl)⟩
@[simp] theorem isGenLiteral_con_atom (p : V) : (PropFormula.atom p).con.IsGenLiteral :=
  ⟨p, Or.inr (Or.inr rfl)⟩
@[simp] theorem not_isGenLiteral_and (A B : PropFormula V) : ¬(A.and B).IsGenLiteral := by
  rintro ⟨_, h | h | h⟩ <;> cases h
@[simp] theorem not_isGenLiteral_or (A B : PropFormula V) : ¬(A.or B).IsGenLiteral := by
  rintro ⟨_, h | h | h⟩ <;> cases h

/-- Every atomic formula is a generalized literal. -/
theorem IsAtomic.isGenLiteral {A : PropFormula V} (h : A.IsAtomic) : A.IsGenLiteral := by
  rcases h with ⟨p, rfl⟩; exact isGenLiteral_atom p

/-- Formula complexity `c(A)` assigning `1` to atoms, `+1` for `¬, ∧, ∨`, and `+2` for `∘`. -/
@[expose] def complexity : PropFormula V → ℕ
  | .atom _ => 1
  | .neg A => A.complexity + 1
  | .and A B => A.complexity + B.complexity + 1
  | .or A B => A.complexity + B.complexity + 1
  | .con A => A.complexity + 2

@[simp, grind =] theorem complexity_atom (p : V) : (PropFormula.atom p).complexity = 1 := rfl
@[simp, grind =] theorem complexity_neg (A : PropFormula V) : A.neg.complexity = A.complexity + 1 :=
  rfl
@[simp, grind =] theorem complexity_and (A B : PropFormula V) :
    (A.and B).complexity = A.complexity + B.complexity + 1 := rfl
@[simp, grind =] theorem complexity_or (A B : PropFormula V) :
    (A.or B).complexity = A.complexity + B.complexity + 1 := rfl
@[simp, grind =] theorem complexity_con (A : PropFormula V) : A.con.complexity = A.complexity + 2 :=
  rfl
@[simp, grind =] theorem complexity_posRel (A : PropFormula V) :
    A.posRel.complexity = 2 * A.complexity + 3 := by
  rw [posRel_def, complexity_and, complexity_con]; omega
@[simp, grind =] theorem complexity_negRel (A : PropFormula V) :
    A.negRel.complexity = 2 * A.complexity + 4 := by
  rw [negRel_def, complexity_and, complexity_con, complexity_neg]; omega
@[simp, grind =] theorem complexity_incon (A : PropFormula V) :
    A.incon.complexity = A.complexity + 3 := rfl
@[simp, grind =] theorem complexity_matImp (A B : PropFormula V) :
    (A.matImp B).complexity = A.complexity + B.complexity + 2 := by
  rw [matImp_def, complexity_or, complexity_neg]; omega
/-- Every propositional formula has strictly positive complexity (`1 ≤ A.complexity`). -/
theorem complexity_pos (A : PropFormula V) : 0 < A.complexity := by cases A <;> simp
end Syntax
end PropFormula

/-! ### 2. Natural Deduction Systems `NDFMinus` ($LET_F^-$) and `NDF` ($LET_F^+$) -/

/-- Natural deduction derivability `Γ ⊢_{F^-} A` for the minimal logic $LET_F^-$ (first-degree
entailment rules $I\land, E\land, I\lor, E\lor, I\neg\land, E\neg\land, I\neg\lor, E\neg\lor, DN$
plus $EXP^\circ$ and $PEM^\circ$). -/
inductive NDFMinus {V : Type*} : Set (PropFormula V) → PropFormula V → Prop
  | ax {Γ} {A : PropFormula V} (h : A ∈ Γ) : NDFMinus Γ A
  | andIntro {Γ} {A B : PropFormula V} : NDFMinus Γ A → NDFMinus Γ B → NDFMinus Γ (A.and B)
  | andElimLeft {Γ} {A B : PropFormula V} : NDFMinus Γ (A.and B) → NDFMinus Γ A
  | andElimRight {Γ} {A B : PropFormula V} : NDFMinus Γ (A.and B) → NDFMinus Γ B
  | orIntroLeft {Γ} {A B : PropFormula V} : NDFMinus Γ A → NDFMinus Γ (A.or B)
  | orIntroRight {Γ} {A B : PropFormula V} : NDFMinus Γ B → NDFMinus Γ (A.or B)
  | orElim {Γ} {A B C : PropFormula V} :
      NDFMinus Γ (A.or B) → NDFMinus (insert A Γ) C → NDFMinus (insert B Γ) C → NDFMinus Γ C
  | negAndIntroLeft {Γ} {A B : PropFormula V} : NDFMinus Γ A.neg → NDFMinus Γ (A.and B).neg
  | negAndIntroRight {Γ} {A B : PropFormula V} : NDFMinus Γ B.neg → NDFMinus Γ (A.and B).neg
  | negAndElim {Γ} {A B C : PropFormula V} :
      NDFMinus Γ (A.and B).neg → NDFMinus (insert A.neg Γ) C → NDFMinus (insert B.neg Γ) C →
        NDFMinus Γ C
  | negOrIntro {Γ} {A B : PropFormula V} :
      NDFMinus Γ A.neg → NDFMinus Γ B.neg → NDFMinus Γ (A.or B).neg
  | negOrElimLeft {Γ} {A B : PropFormula V} : NDFMinus Γ (A.or B).neg → NDFMinus Γ A.neg
  | negOrElimRight {Γ} {A B : PropFormula V} : NDFMinus Γ (A.or B).neg → NDFMinus Γ B.neg
  | dnIntro {Γ} {A : PropFormula V} : NDFMinus Γ A → NDFMinus Γ A.neg.neg
  | dnElim {Γ} {A : PropFormula V} : NDFMinus Γ A.neg.neg → NDFMinus Γ A
  | expCon {Γ} {A B : PropFormula V} :
      NDFMinus Γ A.con → NDFMinus Γ A → NDFMinus Γ A.neg → NDFMinus Γ B
  | pemCon {Γ} {A : PropFormula V} : NDFMinus Γ A.con → NDFMinus Γ (A.or A.neg)

/-- Natural deduction derivability `Γ ⊢_F A` (`ND_F`) for $LET_F^+$, extending $LET_F^-$ with
propagation rules $I\circ\circ, I\circ\neg, E\circ\neg, I\land T, I\land F, I\lor T, I\lor F,
E\land T, E\land F, E\lor T, E\lor F$. -/
inductive NDF {V : Type*} : Set (PropFormula V) → PropFormula V → Prop
  | ax {Γ} {A : PropFormula V} (h : A ∈ Γ) : NDF Γ A
  | andIntro {Γ} {A B : PropFormula V} : NDF Γ A → NDF Γ B → NDF Γ (A.and B)
  | andElimLeft {Γ} {A B : PropFormula V} : NDF Γ (A.and B) → NDF Γ A
  | andElimRight {Γ} {A B : PropFormula V} : NDF Γ (A.and B) → NDF Γ B
  | orIntroLeft {Γ} {A B : PropFormula V} : NDF Γ A → NDF Γ (A.or B)
  | orIntroRight {Γ} {A B : PropFormula V} : NDF Γ B → NDF Γ (A.or B)
  | orElim {Γ} {A B C : PropFormula V} :
      NDF Γ (A.or B) → NDF (insert A Γ) C → NDF (insert B Γ) C → NDF Γ C
  | negAndIntroLeft {Γ} {A B : PropFormula V} : NDF Γ A.neg → NDF Γ (A.and B).neg
  | negAndIntroRight {Γ} {A B : PropFormula V} : NDF Γ B.neg → NDF Γ (A.and B).neg
  | negAndElim {Γ} {A B C : PropFormula V} :
      NDF Γ (A.and B).neg → NDF (insert A.neg Γ) C → NDF (insert B.neg Γ) C → NDF Γ C
  | negOrIntro {Γ} {A B : PropFormula V} : NDF Γ A.neg → NDF Γ B.neg → NDF Γ (A.or B).neg
  | negOrElimLeft {Γ} {A B : PropFormula V} : NDF Γ (A.or B).neg → NDF Γ A.neg
  | negOrElimRight {Γ} {A B : PropFormula V} : NDF Γ (A.or B).neg → NDF Γ B.neg
  | dnIntro {Γ} {A : PropFormula V} : NDF Γ A → NDF Γ A.neg.neg
  | dnElim {Γ} {A : PropFormula V} : NDF Γ A.neg.neg → NDF Γ A
  | expCon {Γ} {A B : PropFormula V} : NDF Γ A.con → NDF Γ A → NDF Γ A.neg → NDF Γ B
  | pemCon {Γ} {A : PropFormula V} : NDF Γ A.con → NDF Γ (A.or A.neg)
  | conConIntro {Γ} {A : PropFormula V} : NDF Γ A.con.con
  | conNegIntro {Γ} {A : PropFormula V} : NDF Γ A.con → NDF Γ A.neg.con
  | conNegElim {Γ} {A : PropFormula V} : NDF Γ A.neg.con → NDF Γ A.con
  | andPosIntro {Γ} {A B : PropFormula V} : NDF Γ A.posRel → NDF Γ B.posRel → NDF Γ (A.and B).posRel
  | andNegIntroLeft {Γ} {A B : PropFormula V} : NDF Γ A.negRel → NDF Γ (A.and B).negRel
  | andNegIntroRight {Γ} {A B : PropFormula V} : NDF Γ B.negRel → NDF Γ (A.and B).negRel
  | orPosIntroLeft {Γ} {A B : PropFormula V} : NDF Γ A.posRel → NDF Γ (A.or B).posRel
  | orPosIntroRight {Γ} {A B : PropFormula V} : NDF Γ B.posRel → NDF Γ (A.or B).posRel
  | orNegIntro {Γ} {A B : PropFormula V} : NDF Γ A.negRel → NDF Γ B.negRel → NDF Γ (A.or B).negRel
  | andPosElimLeft {Γ} {A B : PropFormula V} : NDF Γ (A.and B).posRel → NDF Γ A.posRel
  | andPosElimRight {Γ} {A B : PropFormula V} : NDF Γ (A.and B).posRel → NDF Γ B.posRel
  | andNegElim {Γ} {A B C : PropFormula V} :
      NDF Γ (A.and B).negRel → NDF (insert A.negRel Γ) C → NDF (insert B.negRel Γ) C → NDF Γ C
  | orPosElim {Γ} {A B C : PropFormula V} :
      NDF Γ (A.or B).posRel → NDF (insert A.posRel Γ) C → NDF (insert B.posRel Γ) C → NDF Γ C
  | orNegElimLeft {Γ} {A B : PropFormula V} : NDF Γ (A.or B).negRel → NDF Γ A.negRel
  | orNegElimRight {Γ} {A B : PropFormula V} : NDF Γ (A.or B).negRel → NDF Γ B.negRel

section Deduction
variable {V : Type*}

/-- Every $LET_F^-$ deduction lifts directly to an $ND_F$ deduction in $LET_F^+$. -/
theorem NDF.of_ndfMinus {Γ : Set (PropFormula V)} {A : PropFormula V} (h : NDFMinus Γ A) :
    NDF Γ A :=
  NDFMinus.rec (fun hm ↦ .ax hm)
    (fun _ _ i1 i2 ↦ .andIntro i1 i2) (fun _ i ↦ .andElimLeft i) (fun _ i ↦ .andElimRight i)
    (fun _ i ↦ .orIntroLeft i) (fun _ i ↦ .orIntroRight i) (fun _ _ _ i1 i2 i3 ↦ .orElim i1 i2 i3)
    (fun _ i ↦ .negAndIntroLeft i) (fun _ i ↦ .negAndIntroRight i)
    (fun _ _ _ i1 i2 i3 ↦ .negAndElim i1 i2 i3) (fun _ _ i1 i2 ↦ .negOrIntro i1 i2)
    (fun _ i ↦ .negOrElimLeft i) (fun _ i ↦ .negOrElimRight i) (fun _ i ↦ .dnIntro i)
    (fun _ i ↦ .dnElim i) (fun _ _ _ i1 i2 i3 ↦ .expCon i1 i2 i3) (fun _ i ↦ .pemCon i) h

/-- Monotonicity (weakening) for $ND_F$ natural deduction. -/
theorem NDF.mono {Γ Δ : Set (PropFormula V)} {A : PropFormula V} (h : NDF Γ A) (hsub : Γ ⊆ Δ) :
    NDF Δ A :=
  let ins {X} {Γ' Δ' : Set (PropFormula V)} (hs : Γ' ⊆ Δ') := Set.insert_subset_insert (a := X) hs
  NDF.rec (motive := fun Γ A _ ↦ ∀ Δ, Γ ⊆ Δ → NDF Δ A)
    (fun hm _ hs ↦ .ax (hs hm)) (fun _ _ i1 i2 _ hs ↦ .andIntro (i1 _ hs) (i2 _ hs))
    (fun _ i _ hs ↦ .andElimLeft (i _ hs)) (fun _ i _ hs ↦ .andElimRight (i _ hs))
    (fun _ i _ hs ↦ .orIntroLeft (i _ hs)) (fun _ i _ hs ↦ .orIntroRight (i _ hs))
    (fun _ _ _ i1 i2 i3 _ hs ↦ .orElim (i1 _ hs) (i2 _ (ins hs)) (i3 _ (ins hs)))
    (fun _ i _ hs ↦ .negAndIntroLeft (i _ hs)) (fun _ i _ hs ↦ .negAndIntroRight (i _ hs))
    (fun _ _ _ i1 i2 i3 _ hs ↦ .negAndElim (i1 _ hs) (i2 _ (ins hs)) (i3 _ (ins hs)))
    (fun _ _ i1 i2 _ hs ↦ .negOrIntro (i1 _ hs) (i2 _ hs))
    (fun _ i _ hs ↦ .negOrElimLeft (i _ hs)) (fun _ i _ hs ↦ .negOrElimRight (i _ hs))
    (fun _ i _ hs ↦ .dnIntro (i _ hs)) (fun _ i _ hs ↦ .dnElim (i _ hs))
    (fun _ _ _ i1 i2 i3 _ hs ↦ .expCon (i1 _ hs) (i2 _ hs) (i3 _ hs))
    (fun _ i _ hs ↦ .pemCon (i _ hs)) (fun _ _ ↦ .conConIntro)
    (fun _ i _ hs ↦ .conNegIntro (i _ hs)) (fun _ i _ hs ↦ .conNegElim (i _ hs))
    (fun _ _ i1 i2 _ hs ↦ .andPosIntro (i1 _ hs) (i2 _ hs))
    (fun _ i _ hs ↦ .andNegIntroLeft (i _ hs)) (fun _ i _ hs ↦ .andNegIntroRight (i _ hs))
    (fun _ i _ hs ↦ .orPosIntroLeft (i _ hs)) (fun _ i _ hs ↦ .orPosIntroRight (i _ hs))
    (fun _ _ i1 i2 _ hs ↦ .orNegIntro (i1 _ hs) (i2 _ hs))
    (fun _ i _ hs ↦ .andPosElimLeft (i _ hs)) (fun _ i _ hs ↦ .andPosElimRight (i _ hs))
    (fun _ _ _ i1 i2 i3 _ hs ↦ .andNegElim (i1 _ hs) (i2 _ (ins hs)) (i3 _ (ins hs)))
    (fun _ _ _ i1 i2 i3 _ hs ↦ .orPosElim (i1 _ hs) (i2 _ (ins hs)) (i3 _ (ins hs)))
    (fun _ i _ hs ↦ .orNegElimLeft (i _ hs)) (fun _ i _ hs ↦ .orNegElimRight (i _ hs)) h Δ hsub
/-- Simultaneous substitution (cut) for $ND_F$: from `Γ ⊢_F A` and `∀ B ∈ Γ, Δ ⊢_F B` infer
`Δ ⊢_F A`. -/
theorem NDF.cut {Γ Δ : Set (PropFormula V)} {A : PropFormula V}
    (h : NDF Γ A) (hΔ : ∀ B ∈ Γ, NDF Δ B) : NDF Δ A :=
  let step {Γ' Δ' : Set (PropFormula V)} (X : PropFormula V) (hG : ∀ B ∈ Γ', NDF Δ' B) :
      ∀ B ∈ insert X Γ', NDF (insert X Δ') B := fun B hB ↦
    (Set.mem_insert_iff.mp hB).elim (fun e ↦ e.symm ▸ .ax (Set.mem_insert X _))
      (fun hm ↦ (hG B hm).mono (Set.subset_insert X _))
  NDF.rec (motive := fun Γ A _ ↦ ∀ Δ, (∀ B ∈ Γ, NDF Δ B) → NDF Δ A)
    (fun hm _ hD ↦ hD _ hm) (fun _ _ i1 i2 _ hD ↦ .andIntro (i1 _ hD) (i2 _ hD))
    (fun _ i _ hD ↦ .andElimLeft (i _ hD)) (fun _ i _ hD ↦ .andElimRight (i _ hD))
    (fun _ i _ hD ↦ .orIntroLeft (i _ hD)) (fun _ i _ hD ↦ .orIntroRight (i _ hD))
    (fun _ _ _ i1 i2 i3 _ hD ↦ .orElim (i1 _ hD) (i2 _ (step _ hD)) (i3 _ (step _ hD)))
    (fun _ i _ hD ↦ .negAndIntroLeft (i _ hD)) (fun _ i _ hD ↦ .negAndIntroRight (i _ hD))
    (fun _ _ _ i1 i2 i3 _ hD ↦ .negAndElim (i1 _ hD) (i2 _ (step _ hD)) (i3 _ (step _ hD)))
    (fun _ _ i1 i2 _ hD ↦ .negOrIntro (i1 _ hD) (i2 _ hD))
    (fun _ i _ hD ↦ .negOrElimLeft (i _ hD)) (fun _ i _ hD ↦ .negOrElimRight (i _ hD))
    (fun _ i _ hD ↦ .dnIntro (i _ hD)) (fun _ i _ hD ↦ .dnElim (i _ hD))
    (fun _ _ _ i1 i2 i3 _ hD ↦ .expCon (i1 _ hD) (i2 _ hD) (i3 _ hD))
    (fun _ i _ hD ↦ .pemCon (i _ hD)) (fun _ _ ↦ .conConIntro)
    (fun _ i _ hD ↦ .conNegIntro (i _ hD)) (fun _ i _ hD ↦ .conNegElim (i _ hD))
    (fun _ _ i1 i2 _ hD ↦ .andPosIntro (i1 _ hD) (i2 _ hD))
    (fun _ i _ hD ↦ .andNegIntroLeft (i _ hD)) (fun _ i _ hD ↦ .andNegIntroRight (i _ hD))
    (fun _ i _ hD ↦ .orPosIntroLeft (i _ hD)) (fun _ i _ hD ↦ .orPosIntroRight (i _ hD))
    (fun _ _ i1 i2 _ hD ↦ .orNegIntro (i1 _ hD) (i2 _ hD))
    (fun _ i _ hD ↦ .andPosElimLeft (i _ hD)) (fun _ i _ hD ↦ .andPosElimRight (i _ hD))
    (fun _ _ _ i1 i2 i3 _ hD ↦ .andNegElim (i1 _ hD) (i2 _ (step _ hD)) (i3 _ (step _ hD)))
    (fun _ _ _ i1 i2 i3 _ hD ↦ .orPosElim (i1 _ hD) (i2 _ (step _ hD)) (i3 _ (step _ hD)))
    (fun _ i _ hD ↦ .orNegElimLeft (i _ hD)) (fun _ i _ hD ↦ .orNegElimRight (i _ hD)) h Δ hΔ

/-- Single-premise cut for $ND_F$: from `Γ ⊢_F A` and `insert A Γ ⊢_F B` infer `Γ ⊢_F B`. -/
theorem NDF.cut_insert {Γ : Set (PropFormula V)} {A B : PropFormula V}
    (hA : NDF Γ A) (hB : NDF (insert A Γ) B) : NDF Γ B :=
  hB.cut fun _ hC ↦ (Set.mem_insert_iff.mp hC).elim (fun h ↦ h.symm ▸ hA) .ax
private lemma fs_u {Γ : Set (PropFormula V)} {A B : PropFormula V}
    (ih : ∃ Δ ⊆ Γ, Δ.Finite ∧ NDF Δ A) (rule : ∀ {Δ}, NDF Δ A → NDF Δ B) :
    ∃ Δ ⊆ Γ, Δ.Finite ∧ NDF Δ B := let ⟨Δ, hs, hf, h⟩ := ih; ⟨Δ, hs, hf, rule h⟩
private lemma fs_b {Γ : Set (PropFormula V)} {A B C : PropFormula V}
    (ih1 : ∃ Δ ⊆ Γ, Δ.Finite ∧ NDF Δ A) (ih2 : ∃ Δ ⊆ Γ, Δ.Finite ∧ NDF Δ B)
    (rule : ∀ {Δ}, NDF Δ A → NDF Δ B → NDF Δ C) : ∃ Δ ⊆ Γ, Δ.Finite ∧ NDF Δ C := by
  rcases ih1 with ⟨Δ₁, hs1, hf1, h1⟩; rcases ih2 with ⟨Δ₂, hs2, hf2, h2⟩
  exact ⟨Δ₁ ∪ Δ₂, Set.union_subset hs1 hs2, hf1.union hf2,
    rule (h1.mono Set.subset_union_left) (h2.mono Set.subset_union_right)⟩
private lemma fs_e {Γ : Set (PropFormula V)} {M X Y C : PropFormula V}
    (ih1 : ∃ Δ ⊆ Γ, Δ.Finite ∧ NDF Δ M) (ih2 : ∃ Δ ⊆ insert X Γ, Δ.Finite ∧ NDF Δ C)
    (ih3 : ∃ Δ ⊆ insert Y Γ, Δ.Finite ∧ NDF Δ C)
    (rule : ∀ {Δ}, NDF Δ M → NDF (insert X Δ) C → NDF (insert Y Δ) C → NDF Δ C) :
    ∃ Δ ⊆ Γ, Δ.Finite ∧ NDF Δ C := by
  classical
  rcases ih1 with ⟨Δ₁, hs1, hf1, h1⟩; rcases ih2 with ⟨Δ₂, hs2, hf2, h2⟩
  rcases ih3 with ⟨Δ₃, hs3, hf3, h3⟩
  refine ⟨Δ₁ ∪ (Δ₂ \ {X}) ∪ (Δ₃ \ {Y}),
    Set.union_subset (Set.union_subset hs1 (Set.sdiff_singleton_subset_iff.mpr hs2))
      (Set.sdiff_singleton_subset_iff.mpr hs3), (hf1.union hf2.sdiff).union hf3.sdiff,
    rule (h1.mono (Set.subset_union_left.trans Set.subset_union_left))
      (h2.mono fun z hz ↦ ?_) (h3.mono fun z hz ↦ ?_)⟩
  · rcases eq_or_ne z X with rfl | hzx
    · exact Set.mem_insert z _
    · exact Set.mem_insert_of_mem X (Set.mem_union_left _ (Set.mem_union_right _ ⟨hz, hzx⟩))
  · rcases eq_or_ne z Y with rfl | hzy
    · exact Set.mem_insert z _
    · exact Set.mem_insert_of_mem Y (Set.mem_union_right _ ⟨hz, hzy⟩)
/-- Syntactic compactness (finite support) of $ND_F$: `Γ ⊢_F A` iff `Δ ⊢_F A` for some finite
`Δ ⊆ Γ`. -/
theorem NDF.iff_exists_finite_subset {Γ : Set (PropFormula V)} {A : PropFormula V} :
    NDF Γ A ↔ ∃ Δ ⊆ Γ, Δ.Finite ∧ NDF Δ A :=
  ⟨fun h ↦ NDF.rec (motive := fun Γ A _ ↦ ∃ Δ ⊆ Γ, Δ.Finite ∧ NDF Δ A)
    (fun hm ↦ ⟨{_}, Set.singleton_subset_iff.mpr hm, Set.finite_singleton _,
      .ax (Set.mem_singleton _)⟩)
    (fun _ _ i1 i2 ↦ fs_b i1 i2 .andIntro) (fun _ i ↦ fs_u i .andElimLeft)
    (fun _ i ↦ fs_u i .andElimRight) (fun _ i ↦ fs_u i .orIntroLeft)
    (fun _ i ↦ fs_u i .orIntroRight) (fun _ _ _ i1 i2 i3 ↦ fs_e i1 i2 i3 .orElim)
    (fun _ i ↦ fs_u i .negAndIntroLeft) (fun _ i ↦ fs_u i .negAndIntroRight)
    (fun _ _ _ i1 i2 i3 ↦ fs_e i1 i2 i3 .negAndElim) (fun _ _ i1 i2 ↦ fs_b i1 i2 .negOrIntro)
    (fun _ i ↦ fs_u i .negOrElimLeft) (fun _ i ↦ fs_u i .negOrElimRight)
    (fun _ i ↦ fs_u i .dnIntro) (fun _ i ↦ fs_u i .dnElim)
    (fun _ _ _ ⟨Δ₁, hs1, hf1, h1⟩ ⟨Δ₂, hs2, hf2, h2⟩ ⟨Δ₃, hs3, hf3, h3⟩ ↦
      ⟨Δ₁ ∪ Δ₂ ∪ Δ₃, Set.union_subset (Set.union_subset hs1 hs2) hs3, (hf1.union hf2).union hf3,
        .expCon (h1.mono (Set.subset_union_left.trans Set.subset_union_left))
          (h2.mono (Set.subset_union_right.trans Set.subset_union_left))
          (h3.mono Set.subset_union_right)⟩)
    (fun _ i ↦ fs_u i .pemCon) ⟨∅, Set.empty_subset _, Set.finite_empty, .conConIntro⟩
    (fun _ i ↦ fs_u i .conNegIntro) (fun _ i ↦ fs_u i .conNegElim)
    (fun _ _ i1 i2 ↦ fs_b i1 i2 .andPosIntro) (fun _ i ↦ fs_u i .andNegIntroLeft)
    (fun _ i ↦ fs_u i .andNegIntroRight) (fun _ i ↦ fs_u i .orPosIntroLeft)
    (fun _ i ↦ fs_u i .orPosIntroRight) (fun _ _ i1 i2 ↦ fs_b i1 i2 .orNegIntro)
    (fun _ i ↦ fs_u i .andPosElimLeft) (fun _ i ↦ fs_u i .andPosElimRight)
    (fun _ _ _ i1 i2 i3 ↦ fs_e i1 i2 i3 .andNegElim) (fun _ _ _ i1 i2 i3 ↦ fs_e i1 i2 i3 .orPosElim)
    (fun _ i ↦ fs_u i .orNegElimLeft) (fun _ i ↦ fs_u i .orNegElimRight) h,
    fun ⟨_, hsub, _, hΔ⟩ ↦ hΔ.mono hsub⟩
/-- Mutual derivability `A ⊣⊢_F B` in $ND_F$, meaning `{A} ⊢_F B` and `{B} ⊢_F A`. -/
@[expose] def PropFormula.MutuallyDerivable (A B : PropFormula V) : Prop := NDF {A} B ∧ NDF {B} A
theorem PropFormula.mutuallyDerivable_def (A B : PropFormula V) :
    A.MutuallyDerivable B = (NDF {A} B ∧ NDF {B} A) := rfl
@[grind =] theorem PropFormula.mutuallyDerivable_iff (A B : PropFormula V) :
    A.MutuallyDerivable B ↔ NDF {A} B ∧ NDF {B} A := Iff.rfl
/-- Reflexivity of mutual derivability in $ND_F$. -/
@[refl] theorem PropFormula.MutuallyDerivable.refl (A : PropFormula V) : A.MutuallyDerivable A :=
  ⟨.ax (Set.mem_singleton A), .ax (Set.mem_singleton A)⟩
/-- Symmetry of mutual derivability in $ND_F$. -/
@[symm] theorem PropFormula.MutuallyDerivable.symm {A B : PropFormula V}
    (h : A.MutuallyDerivable B) : B.MutuallyDerivable A := ⟨h.2, h.1⟩
/-- Transitivity of mutual derivability in $ND_F$. -/
@[trans] theorem PropFormula.MutuallyDerivable.trans {A B C : PropFormula V}
    (hAB : A.MutuallyDerivable B) (hBC : B.MutuallyDerivable C) : A.MutuallyDerivable C :=
  ⟨hBC.1.cut fun _ h ↦ (Set.mem_singleton_iff.mp h) ▸ hAB.1,
    hAB.2.cut fun _ h ↦ (Set.mem_singleton_iff.mp h) ▸ hBC.2⟩
/-- Mutual derivability `PropFormula.MutuallyDerivable` is an equivalence relation. -/
theorem PropFormula.equivalence_mutuallyDerivable :
    Equivalence (@PropFormula.MutuallyDerivable V) :=
  ⟨PropFormula.MutuallyDerivable.refl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩
/-- Reliable positive and reliable negative information on `A` explode (`{A^T, A^F} ⊢_F B`). -/
theorem ndf_posRel_negRel_explosion (A B : PropFormula V) : NDF {A.posRel, A.negRel} B := by
  have hpos : NDF {A.posRel, A.negRel} (A.con.and A) :=
    PropFormula.posRel_def A ▸ .ax (Set.mem_insert _ _)
  have hneg : NDF {A.posRel, A.negRel} (A.con.and A.neg) :=
    PropFormula.negRel_def A ▸ .ax (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  exact .expCon (.andElimLeft hpos) (.andElimRight hpos) (.andElimRight hneg)
end Deduction

/-! ### 3. Bivalued Semantics ($\models_F^2$) and Compact Propagation Clauses -/

section Bivalued
variable {V : Type*}

/-- Base clauses (1)–(8) of a bivaluation `ρ : PropFormula V → Bool` for $LET_F^+$. -/
@[expose] def IsBivaluationBase (ρ : PropFormula V → Bool) : Prop :=
  (∀ A B : PropFormula V, ρ (A.and B) = true ↔ ρ A = true ∧ ρ B = true) ∧
  (∀ A B : PropFormula V, ρ (A.or B) = true ↔ ρ A = true ∨ ρ B = true) ∧
  (∀ A : PropFormula V, ρ A.neg.neg = true ↔ ρ A = true) ∧
  (∀ A B : PropFormula V, ρ (A.and B).neg = true ↔ ρ A.neg = true ∨ ρ B.neg = true) ∧
  (∀ A B : PropFormula V, ρ (A.or B).neg = true ↔ ρ A.neg = true ∧ ρ B.neg = true) ∧
  (∀ A : PropFormula V, ρ A.con = true → (ρ A.neg = true ↔ ρ A = false)) ∧
  (∀ A : PropFormula V, ρ A.con.con = true) ∧ (∀ A : PropFormula V, ρ A.neg.con = ρ A.con)

theorem isBivaluationBase_def (ρ : PropFormula V → Bool) :
    IsBivaluationBase ρ = ((∀ A B : PropFormula V, ρ (A.and B) = true ↔ ρ A = true ∧ ρ B = true) ∧
      (∀ A B : PropFormula V, ρ (A.or B) = true ↔ ρ A = true ∨ ρ B = true) ∧
      (∀ A : PropFormula V, ρ A.neg.neg = true ↔ ρ A = true) ∧
      (∀ A B : PropFormula V, ρ (A.and B).neg = true ↔ ρ A.neg = true ∨ ρ B.neg = true) ∧
      (∀ A B : PropFormula V, ρ (A.or B).neg = true ↔ ρ A.neg = true ∧ ρ B.neg = true) ∧
      (∀ A : PropFormula V, ρ A.con = true → (ρ A.neg = true ↔ ρ A = false)) ∧
      (∀ A : PropFormula V, ρ A.con.con = true) ∧
      (∀ A : PropFormula V, ρ A.neg.con = ρ A.con)) := rfl

/-- Classicality propagation clauses (9)–(18) of a bivaluation `ρ : PropFormula V → Bool`. -/
@[expose] def IsBivaluationPropClauses (ρ : PropFormula V → Bool) : Prop :=
  (∀ A B : PropFormula V,
    ρ A.con = true ∧ ρ A = true ∧ ρ B.con = true ∧ ρ B = true → ρ (A.and B).con = true) ∧
  (∀ A B : PropFormula V, ρ A.con = true ∧ ρ A.neg = true → ρ (A.and B).con = true) ∧
  (∀ A B : PropFormula V, ρ B.con = true ∧ ρ B.neg = true → ρ (A.and B).con = true) ∧
  (∀ A B : PropFormula V,
    ρ (A.and B).con = true ∧ ρ A = true ∧ ρ B = true → ρ A.con = true ∧ ρ B.con = true) ∧
  (∀ A B : PropFormula V, ρ (A.and B).con = true ∧ (ρ A.neg = true ∨ ρ B.neg = true) →
    (ρ A.con = true ∧ ρ A.neg = true) ∨ (ρ B.con = true ∧ ρ B.neg = true)) ∧
  (∀ A B : PropFormula V, ρ A.con = true ∧ ρ A = true → ρ (A.or B).con = true) ∧
  (∀ A B : PropFormula V, ρ B.con = true ∧ ρ B = true → ρ (A.or B).con = true) ∧
  (∀ A B : PropFormula V,
    ρ A.con = true ∧ ρ A.neg = true ∧ ρ B.con = true ∧ ρ B.neg = true → ρ (A.or B).con = true) ∧
  (∀ A B : PropFormula V, ρ (A.or B).con = true ∧ (ρ A = true ∨ ρ B = true) →
    (ρ A.con = true ∧ ρ A = true) ∨ (ρ B.con = true ∧ ρ B = true)) ∧
  (∀ A B : PropFormula V,
    ρ (A.or B).con = true ∧ ρ A = false ∧ ρ B = false → ρ A.con = true ∧ ρ B.con = true)

theorem isBivaluationPropClauses_def (ρ : PropFormula V → Bool) :
    IsBivaluationPropClauses ρ =
      ((∀ A B : PropFormula V,
          ρ A.con = true ∧ ρ A = true ∧ ρ B.con = true ∧ ρ B = true → ρ (A.and B).con = true) ∧
        (∀ A B : PropFormula V, ρ A.con = true ∧ ρ A.neg = true → ρ (A.and B).con = true) ∧
        (∀ A B : PropFormula V, ρ B.con = true ∧ ρ B.neg = true → ρ (A.and B).con = true) ∧
        (∀ A B : PropFormula V,
          ρ (A.and B).con = true ∧ ρ A = true ∧ ρ B = true → ρ A.con = true ∧ ρ B.con = true) ∧
        (∀ A B : PropFormula V, ρ (A.and B).con = true ∧ (ρ A.neg = true ∨ ρ B.neg = true) →
          (ρ A.con = true ∧ ρ A.neg = true) ∨ (ρ B.con = true ∧ ρ B.neg = true)) ∧
        (∀ A B : PropFormula V, ρ A.con = true ∧ ρ A = true → ρ (A.or B).con = true) ∧
        (∀ A B : PropFormula V, ρ B.con = true ∧ ρ B = true → ρ (A.or B).con = true) ∧
        (∀ A B : PropFormula V, ρ A.con = true ∧ ρ A.neg = true ∧ ρ B.con = true ∧ ρ B.neg = true →
          ρ (A.or B).con = true) ∧
        (∀ A B : PropFormula V, ρ (A.or B).con = true ∧ (ρ A = true ∨ ρ B = true) →
          (ρ A.con = true ∧ ρ A = true) ∨ (ρ B.con = true ∧ ρ B = true)) ∧
        (∀ A B : PropFormula V, ρ (A.or B).con = true ∧ ρ A = false ∧ ρ B = false →
          ρ A.con = true ∧ ρ B.con = true)) := rfl

/-- A bivaluation for $LET_F^+$ satisfies base clauses (1)–(8) and propagation clauses (9)–(18). -/
@[expose] def IsBivaluation (ρ : PropFormula V → Bool) : Prop :=
  IsBivaluationBase ρ ∧ IsBivaluationPropClauses ρ
theorem isBivaluation_def (ρ : PropFormula V → Bool) :
    IsBivaluation ρ = (IsBivaluationBase ρ ∧ IsBivaluationPropClauses ρ) := rfl
@[grind =] theorem isBivaluation_iff (ρ : PropFormula V → Bool) :
    IsBivaluation ρ ↔ IsBivaluationBase ρ ∧ IsBivaluationPropClauses ρ := Iff.rfl

/-- Bivalued semantic consequence `Γ ⊨_F^2 A`: every bivaluation making `Γ` true makes `A` true. -/
@[expose] def PropFormula.BivalEntails (Γ : Set (PropFormula V)) (A : PropFormula V) : Prop :=
  ∀ ρ : PropFormula V → Bool, IsBivaluation ρ → (∀ B ∈ Γ, ρ B = true) → ρ A = true
theorem PropFormula.bivalEntails_def (Γ : Set (PropFormula V)) (A : PropFormula V) :
    PropFormula.BivalEntails Γ A =
      ∀ ρ : PropFormula V → Bool, IsBivaluation ρ → (∀ B ∈ Γ, ρ B = true) → ρ A = true := rfl
theorem PropFormula.bivalEntails_iff (Γ : Set (PropFormula V)) (A : PropFormula V) :
    PropFormula.BivalEntails Γ A ↔
      ∀ ρ : PropFormula V → Bool, IsBivaluation ρ → (∀ B ∈ Γ, ρ B = true) → ρ A = true := Iff.rfl

/-- Compact propagation clauses `(4')`–`(7')` formulated directly in terms of $A^T$ and $A^F$. -/
@[expose] def IsBivaluationAltClauses (ρ : PropFormula V → Bool) : Prop :=
  (∀ A B : PropFormula V, ρ (A.and B).posRel = true ↔ ρ A.posRel = true ∧ ρ B.posRel = true) ∧
  (∀ A B : PropFormula V, ρ (A.or B).posRel = true ↔ ρ A.posRel = true ∨ ρ B.posRel = true) ∧
  (∀ A B : PropFormula V, ρ (A.and B).negRel = true ↔ ρ A.negRel = true ∨ ρ B.negRel = true) ∧
  (∀ A B : PropFormula V, ρ (A.or B).negRel = true ↔ ρ A.negRel = true ∧ ρ B.negRel = true)

theorem isBivaluationAltClauses_def (ρ : PropFormula V → Bool) : IsBivaluationAltClauses ρ =
    ((∀ A B : PropFormula V, ρ (A.and B).posRel = true ↔ ρ A.posRel = true ∧ ρ B.posRel = true) ∧
      (∀ A B : PropFormula V, ρ (A.or B).posRel = true ↔ ρ A.posRel = true ∨ ρ B.posRel = true) ∧
      (∀ A B : PropFormula V, ρ (A.and B).negRel = true ↔ ρ A.negRel = true ∨ ρ B.negRel = true) ∧
      (∀ A B : PropFormula V,
        ρ (A.or B).negRel = true ↔ ρ A.negRel = true ∧ ρ B.negRel = true)) := rfl

private lemma base_con_iff {ρ : PropFormula V → Bool} (hb : IsBivaluationBase ρ)
    (X : PropFormula V) : ρ X.con = true ↔ ρ X.posRel = true ∨ ρ X.negRel = true := by
  rw [PropFormula.posRel_def, PropFormula.negRel_def, hb.1, hb.1]
  refine ⟨fun hc ↦ ?_, fun h ↦ h.elim And.left And.left⟩
  cases hX : ρ X
  · exact Or.inr ⟨hc, (hb.2.2.2.2.2.1 X hc).mpr hX⟩
  · exact Or.inl ⟨hc, rfl⟩

/-- Under base clauses (1)–(8), propagation clauses (9)–(18) are equivalent to compact clauses
`(4')`–`(7')`. -/
theorem isBivaluationPropClauses_iff_altClauses {ρ : PropFormula V → Bool}
    (hbase : IsBivaluationBase ρ) : IsBivaluationPropClauses ρ ↔ IsBivaluationAltClauses ρ := by
  rcases hbase with ⟨hand, hor, _, hnand, hnor, hcl, _, _⟩
  have hpos : ∀ X : PropFormula V, ρ X.posRel = true ↔ ρ X.con = true ∧ ρ X = true := fun X ↦ by
    rw [PropFormula.posRel_def, hand]
  have hneg : ∀ X : PropFormula V, ρ X.negRel = true ↔ ρ X.con = true ∧ ρ X.neg = true := fun X ↦ by
    rw [PropFormula.negRel_def, hand]
  refine ⟨fun ⟨c9, c10, c11, c12, c13, c14, c15, c16, c17, c18⟩ ↦
    ⟨fun A B ↦ by simp only [hpos, hand]; exact
        ⟨fun ⟨hc, hA, hB⟩ ↦ ⟨⟨(c12 A B ⟨hc, hA, hB⟩).1, hA⟩, ⟨(c12 A B ⟨hc, hA, hB⟩).2, hB⟩⟩,
          fun ⟨⟨hcA, hA⟩, ⟨hcB, hB⟩⟩ ↦ ⟨c9 A B ⟨hcA, hA, hcB, hB⟩, hA, hB⟩⟩,
      fun A B ↦ by simp only [hpos, hor]; exact ⟨fun ⟨hc, hAB⟩ ↦ c17 A B ⟨hc, hAB⟩, fun h ↦
        h.elim (fun ⟨hcA, hA⟩ ↦ ⟨c14 A B ⟨hcA, hA⟩, .inl hA⟩)
          (fun ⟨hcB, hB⟩ ↦ ⟨c15 A B ⟨hcB, hB⟩, .inr hB⟩)⟩,
      fun A B ↦ by simp only [hneg, hnand]; exact ⟨fun ⟨hc, hAB⟩ ↦ c13 A B ⟨hc, hAB⟩, fun h ↦
        h.elim (fun ⟨hcA, hnA⟩ ↦ ⟨c10 A B ⟨hcA, hnA⟩, .inl hnA⟩)
          (fun ⟨hcB, hnB⟩ ↦ ⟨c11 A B ⟨hcB, hnB⟩, .inr hnB⟩)⟩, fun A B ↦ ?_⟩,
    fun ⟨a4, a5, a6, a7⟩ ↦ ?_⟩
  · simp only [hneg, hnor]
    refine ⟨fun ⟨hc, hnA, hnB⟩ ↦ ?_,
      fun ⟨⟨hcA, hnA⟩, ⟨hcB, hnB⟩⟩ ↦ ⟨c16 A B ⟨hcA, hnA, hcB, hnB⟩, hnA, hnB⟩⟩
    have hf : ρ (A.or B) = false := (hcl (A.or B) hc).mp ((hnor A B).mpr ⟨hnA, hnB⟩)
    have hAf : ρ A = false :=
      Bool.eq_false_iff.mpr fun hA ↦ Bool.false_ne_true (hf ▸ (hor A B).mpr (.inl hA))
    have hBf : ρ B = false :=
      Bool.eq_false_iff.mpr fun hB ↦ Bool.false_ne_true (hf ▸ (hor A B).mpr (.inr hB))
    exact ⟨⟨(c18 A B ⟨hc, hAf, hBf⟩).1, hnA⟩, ⟨(c18 A B ⟨hc, hAf, hBf⟩).2, hnB⟩⟩
  · refine ⟨fun A B ⟨hcA, hA, hcB, hB⟩ ↦
        ((hpos (A.and B)).mp ((a4 A B).mpr ⟨(hpos A).mpr ⟨hcA, hA⟩, (hpos B).mpr ⟨hcB, hB⟩⟩)).1,
      fun A B ⟨hcA, hnA⟩ ↦ ((hneg (A.and B)).mp ((a6 A B).mpr (.inl ((hneg A).mpr ⟨hcA, hnA⟩)))).1,
      fun A B ⟨hcB, hnB⟩ ↦ ((hneg (A.and B)).mp ((a6 A B).mpr (.inr ((hneg B).mpr ⟨hcB, hnB⟩)))).1,
      fun A B ⟨hc, hA, hB⟩ ↦
        let hp := (a4 A B).mp ((hpos (A.and B)).mpr ⟨hc, (hand A B).mpr ⟨hA, hB⟩⟩)
        ⟨((hpos A).mp hp.1).1, ((hpos B).mp hp.2).1⟩,
      fun A B ⟨hc, hnAB⟩ ↦ ((a6 A B).mp ((hneg (A.and B)).mpr ⟨hc, (hnand A B).mpr hnAB⟩)).imp
        (fun h ↦ (hneg A).mp h) (fun h ↦ (hneg B).mp h),
      fun A B ⟨hcA, hA⟩ ↦ ((hpos (A.or B)).mp ((a5 A B).mpr (.inl ((hpos A).mpr ⟨hcA, hA⟩)))).1,
      fun A B ⟨hcB, hB⟩ ↦ ((hpos (A.or B)).mp ((a5 A B).mpr (.inr ((hpos B).mpr ⟨hcB, hB⟩)))).1,
      fun A B ⟨hcA, hnA, hcB, hnB⟩ ↦
        ((hneg (A.or B)).mp ((a7 A B).mpr ⟨(hneg A).mpr ⟨hcA, hnA⟩, (hneg B).mpr ⟨hcB, hnB⟩⟩)).1,
      fun A B ⟨hc, hAB⟩ ↦ ((a5 A B).mp ((hpos (A.or B)).mpr ⟨hc, (hor A B).mpr hAB⟩)).imp
        (fun h ↦ (hpos A).mp h) (fun h ↦ (hpos B).mp h), fun A B ⟨hc, hAf, hBf⟩ ↦ ?_⟩
    have horf : ρ (A.or B) = false := Bool.eq_false_iff.mpr fun horv ↦
      ((hor A B).mp horv).elim (Bool.eq_false_iff.mp hAf) (Bool.eq_false_iff.mp hBf)
    have hn := (a7 A B).mp ((hneg (A.or B)).mpr ⟨hc, (hcl (A.or B) hc).mpr horf⟩)
    exact ⟨((hneg A).mp hn.1).1, ((hneg B).mp hn.2).1⟩
/-- `IsBivaluation ρ` holds iff `IsBivaluationBase ρ` and `IsBivaluationAltClauses ρ` hold. -/
theorem isBivaluation_iff_base_and_altClauses (ρ : PropFormula V → Bool) :
    IsBivaluation ρ ↔ IsBivaluationBase ρ ∧ IsBivaluationAltClauses ρ :=
  ⟨fun ⟨hb, hp⟩ ↦ ⟨hb, (isBivaluationPropClauses_iff_altClauses hb).mp hp⟩,
    fun ⟨hb, ha⟩ ↦ ⟨hb, (isBivaluationPropClauses_iff_altClauses hb).mpr ha⟩⟩
/-- If `ρ` is a bivaluation and `ρ (∘(A ∧ B)) = true`, then `ρ (∘A) = true` or `ρ (∘B) = true`. -/
theorem IsBivaluation.con_of_con_and {ρ : PropFormula V → Bool} (hρ : IsBivaluation ρ)
    {A B : PropFormula V} (h : ρ (A.and B).con = true) : ρ A.con = true ∨ ρ B.con = true := by
  have ⟨hb, a4, _, a6, _⟩ := (isBivaluation_iff_base_and_altClauses ρ).mp hρ
  exact ((base_con_iff hb (A.and B)).mp h).elim
    (fun hp ↦ .inl ((base_con_iff hb A).mpr (.inl ((a4 A B).mp hp).1)))
    (fun hn ↦ ((a6 A B).mp hn).imp (fun hA ↦ (base_con_iff hb A).mpr (.inr hA))
      (fun hB ↦ (base_con_iff hb B).mpr (.inr hB)))
/-- If `ρ` is a bivaluation and `ρ (∘(A ∨ B)) = true`, then `ρ (∘A) = true` or `ρ (∘B) = true`. -/
theorem IsBivaluation.con_of_con_or {ρ : PropFormula V → Bool} (hρ : IsBivaluation ρ)
    {A B : PropFormula V} (h : ρ (A.or B).con = true) : ρ A.con = true ∨ ρ B.con = true := by
  have ⟨hb, _, a5, _, a7⟩ := (isBivaluation_iff_base_and_altClauses ρ).mp hρ
  exact ((base_con_iff hb (A.or B)).mp h).elim
    (fun hp ↦ ((a5 A B).mp hp).imp (fun hA ↦ (base_con_iff hb A).mpr (.inl hA))
      (fun hB ↦ (base_con_iff hb B).mpr (.inl hB)))
    (fun hn ↦ .inl ((base_con_iff hb A).mpr (.inr ((a7 A B).mp hn).1)))
/-- Under any bivaluation `ρ`, `ρ (∘A) = true` holds if and only if `ρ (•A) = false`. -/
theorem IsBivaluation.con_eq_true_iff_incon_eq_false {ρ : PropFormula V → Bool}
    (hρ : IsBivaluation ρ) (A : PropFormula V) : ρ A.con = true ↔ ρ A.incon = false := by
  have hiff := hρ.1.2.2.2.2.2.1 A.con (hρ.1.2.2.2.2.2.2.1 A)
  rw [← PropFormula.incon_def] at hiff; cases h1 : ρ A.con <;> cases h2 : ρ A.incon <;> simp_all
end Bivalued

/-! ### 4. Six-Valued Twist Valuation Semantics ($\models_F^6$) -/

section SixValued
variable {V : Type*}

namespace PropFormula
/-- Recursive evaluation of a propositional formula in `TwistVal` from `v₀ : V → TwistVal`. -/
@[expose] def evalTwist (v₀ : V → TwistVal) : PropFormula V → TwistVal
  | .atom p => v₀ p
  | .neg A => (evalTwist v₀ A).negOp
  | .and A B => (evalTwist v₀ A).and (evalTwist v₀ B)
  | .or A B => (evalTwist v₀ A).or (evalTwist v₀ B)
  | .con A => (evalTwist v₀ A).conOp
@[simp, grind =] theorem evalTwist_atom (v₀ : V → TwistVal) (p : V) :
    evalTwist v₀ (.atom p) = v₀ p := rfl
@[simp, grind =] theorem evalTwist_neg (v₀ : V → TwistVal) (A : PropFormula V) :
    evalTwist v₀ A.neg = (evalTwist v₀ A).negOp := rfl
@[simp, grind =] theorem evalTwist_and (v₀ : V → TwistVal) (A B : PropFormula V) :
    evalTwist v₀ (A.and B) = (evalTwist v₀ A).and (evalTwist v₀ B) := rfl
@[simp, grind =] theorem evalTwist_or (v₀ : V → TwistVal) (A B : PropFormula V) :
    evalTwist v₀ (A.or B) = (evalTwist v₀ A).or (evalTwist v₀ B) := rfl
@[simp, grind =] theorem evalTwist_con (v₀ : V → TwistVal) (A : PropFormula V) :
    evalTwist v₀ A.con = (evalTwist v₀ A).conOp := rfl
@[simp, grind =] theorem evalTwist_posRel (v₀ : V → TwistVal) (A : PropFormula V) :
    evalTwist v₀ A.posRel = (evalTwist v₀ A).conOp.and (evalTwist v₀ A) := rfl
@[simp, grind =] theorem evalTwist_negRel (v₀ : V → TwistVal) (A : PropFormula V) :
    evalTwist v₀ A.negRel = (evalTwist v₀ A).conOp.and (evalTwist v₀ A).negOp := rfl
@[simp, grind =] theorem evalTwist_incon (v₀ : V → TwistVal) (A : PropFormula V) :
    evalTwist v₀ A.incon = (evalTwist v₀ A).conOp.negOp := rfl
@[simp, grind =] theorem evalTwist_matImp (v₀ : V → TwistVal) (A B : PropFormula V) :
    evalTwist v₀ (A.matImp B) = (evalTwist v₀ A).negOp.or (evalTwist v₀ B) := rfl
end PropFormula

/-- A six-valued valuation `v : PropFormula V → TwistVal` satisfying clauses `(v1)`–`(v4)`. -/
@[expose] def IsSixValuation (v : PropFormula V → TwistVal) : Prop :=
  (∀ A B : PropFormula V, v (A.and B) = (v A).and (v B)) ∧
  (∀ A B : PropFormula V, v (A.or B) = (v A).or (v B)) ∧
  (∀ A : PropFormula V, v A.neg = (v A).negOp) ∧ (∀ A : PropFormula V, v A.con = (v A).conOp)
theorem isSixValuation_def (v : PropFormula V → TwistVal) :
    IsSixValuation v = ((∀ A B : PropFormula V, v (A.and B) = (v A).and (v B)) ∧
      (∀ A B : PropFormula V, v (A.or B) = (v A).or (v B)) ∧
      (∀ A : PropFormula V, v A.neg = (v A).negOp) ∧
      (∀ A : PropFormula V, v A.con = (v A).conOp)) := rfl
theorem isSixValuation_iff (v : PropFormula V → TwistVal) :
    IsSixValuation v ↔ (∀ A B : PropFormula V, v (A.and B) = (v A).and (v B)) ∧
      (∀ A B : PropFormula V, v (A.or B) = (v A).or (v B)) ∧
      (∀ A : PropFormula V, v A.neg = (v A).negOp) ∧
      (∀ A : PropFormula V, v A.con = (v A).conOp) := Iff.rfl
/-- Preservation of conjunction under a six-valued valuation. -/
theorem IsSixValuation.map_and {v : PropFormula V → TwistVal} (hv : IsSixValuation v)
    (A B : PropFormula V) : v (A.and B) = (v A).and (v B) := hv.1 A B
/-- Preservation of disjunction under a six-valued valuation. -/
theorem IsSixValuation.map_or {v : PropFormula V → TwistVal} (hv : IsSixValuation v)
    (A B : PropFormula V) : v (A.or B) = (v A).or (v B) := hv.2.1 A B
/-- Preservation of negation under a six-valued valuation. -/
theorem IsSixValuation.map_neg {v : PropFormula V → TwistVal} (hv : IsSixValuation v)
    (A : PropFormula V) : v A.neg = (v A).negOp := hv.2.2.1 A
/-- Preservation of classicality under a six-valued valuation. -/
theorem IsSixValuation.map_con {v : PropFormula V → TwistVal} (hv : IsSixValuation v)
    (A : PropFormula V) : v A.con = (v A).conOp := hv.2.2.2 A
/-- `PropFormula.evalTwist v₀` is a six-valued valuation for every `v₀ : V → TwistVal`. -/
theorem isSixValuation_evalTwist (v₀ : V → TwistVal) : IsSixValuation (PropFormula.evalTwist v₀) :=
  ⟨fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Every six-valued valuation `v` is uniquely determined by `fun p ↦ v (.atom p)`. -/
theorem eq_evalTwist_of_isSixValuation {v : PropFormula V → TwistVal} (hv : IsSixValuation v) :
    v = PropFormula.evalTwist (fun p ↦ v (.atom p)) := by
  funext A; induction A with
  | atom _ => rfl
  | neg _ ih => rw [hv.map_neg, PropFormula.evalTwist_neg, ih]
  | and _ _ ihA ihB => rw [hv.map_and, PropFormula.evalTwist_and, ihA, ihB]
  | or _ _ ihA ihB => rw [hv.map_or, PropFormula.evalTwist_or, ihA, ihB]
  | con _ ih => rw [hv.map_con, PropFormula.evalTwist_con, ih]
/-- Bijection between six-valued valuations on `PropFormula V` and atomic maps `V → TwistVal`. -/
@[expose] def sixValuationEquiv :
    {v : PropFormula V → TwistVal // IsSixValuation v} ≃ (V → TwistVal) where
  toFun v p := v.1 (.atom p)
  invFun v₀ := ⟨PropFormula.evalTwist v₀, isSixValuation_evalTwist v₀⟩
  left_inv v := Subtype.ext (eq_evalTwist_of_isSixValuation v.2).symm
  right_inv _ := rfl
@[simp, grind =] theorem sixValuationEquiv_apply
    (v : {v : PropFormula V → TwistVal // IsSixValuation v}) (p : V) :
    sixValuationEquiv v p = v.1 (.atom p) := rfl
@[simp, grind =] theorem sixValuationEquiv_symm_apply (v₀ : V → TwistVal) (A : PropFormula V) :
    (sixValuationEquiv.symm v₀).1 A = PropFormula.evalTwist v₀ A := rfl
/-- Six-valued semantic consequence `Γ ⊨_F^6 A`: every six-valued valuation designating `Γ`
designates `A`. -/
@[expose] def PropFormula.SixValEntails (Γ : Set (PropFormula V)) (A : PropFormula V) : Prop :=
  ∀ v : PropFormula V → TwistVal, IsSixValuation v →
    (∀ B ∈ Γ, (v B).IsDesignated) → (v A).IsDesignated
theorem PropFormula.sixValEntails_def (Γ : Set (PropFormula V)) (A : PropFormula V) :
    PropFormula.SixValEntails Γ A = ∀ v : PropFormula V → TwistVal, IsSixValuation v →
      (∀ B ∈ Γ, (v B).IsDesignated) → (v A).IsDesignated := rfl
theorem PropFormula.sixValEntails_iff (Γ : Set (PropFormula V)) (A : PropFormula V) :
    PropFormula.SixValEntails Γ A ↔ ∀ v : PropFormula V → TwistVal, IsSixValuation v →
      (∀ B ∈ Γ, (v B).IsDesignated) → (v A).IsDesignated := Iff.rfl
/-- Characterization of `PropFormula.SixValEntails` via atomic assignments `v₀ : V → TwistVal`. -/
theorem PropFormula.sixValEntails_iff_evalTwist {Γ : Set (PropFormula V)}
    {A : PropFormula V} : PropFormula.SixValEntails Γ A ↔ ∀ v₀ : V → TwistVal,
      (∀ B ∈ Γ, (PropFormula.evalTwist v₀ B).IsDesignated) →
        (PropFormula.evalTwist v₀ A).IsDesignated := by
  refine ⟨fun h v₀ hΓ ↦ h _ (isSixValuation_evalTwist v₀) hΓ, fun h v hv hΓ ↦ ?_⟩
  rw [eq_evalTwist_of_isSixValuation hv] at hΓ ⊢; exact h (fun p ↦ v (.atom p)) hΓ
end SixValued

/-! ### 5. Semantic Equivalence, Soundness, and Zorn Completeness of `NDF` -/

section SoundnessCompleteness
variable {V : Type*}

/-- Positive-coordinate projection `fun A ↦ (v A).pos` of any six-valued valuation is a
bivaluation for $LET_F^+$. -/
theorem IsSixValuation.isBivaluation {v : PropFormula V → TwistVal} (hv : IsSixValuation v) :
    IsBivaluation (fun A ↦ (v A).pos) := by
  rw [eq_evalTwist_of_isSixValuation hv, isBivaluation_iff_base_and_altClauses]
  let E := PropFormula.evalTwist fun p ↦ v (.atom p)
  change IsBivaluationBase (fun A ↦ (E A).pos) ∧ IsBivaluationAltClauses (fun A ↦ (E A).pos)
  simp only [IsBivaluationBase, IsBivaluationAltClauses, E, PropFormula.evalTwist_and,
    PropFormula.evalTwist_or, PropFormula.evalTwist_neg, PropFormula.evalTwist_con,
    PropFormula.evalTwist_posRel, PropFormula.evalTwist_negRel]
  exact ⟨⟨fun A B ↦ (by decide : ∀ z w : TwistVal, (z.and w).pos = true ↔
        z.pos = true ∧ w.pos = true) _ _,
      fun A B ↦ (by decide : ∀ z w : TwistVal, (z.or w).pos = true ↔
        z.pos = true ∨ w.pos = true) _ _,
      fun A ↦ (by decide : ∀ z : TwistVal, z.negOp.negOp.pos = true ↔ z.pos = true) _,
      fun A B ↦ (by decide : ∀ z w : TwistVal, (z.and w).negOp.pos = true ↔
        z.negOp.pos = true ∨ w.negOp.pos = true) _ _,
      fun A B ↦ (by decide : ∀ z w : TwistVal, (z.or w).negOp.pos = true ↔
        z.negOp.pos = true ∧ w.negOp.pos = true) _ _,
      fun A ↦ (by decide : ∀ z : TwistVal, z.conOp.pos = true →
        (z.negOp.pos = true ↔ z.pos = false)) _,
      fun A ↦ (by decide : ∀ z : TwistVal, z.conOp.conOp.pos = true) _,
      fun A ↦ (by decide : ∀ z : TwistVal, z.negOp.conOp.pos = z.conOp.pos) _⟩,
    ⟨fun A B ↦ (by decide : ∀ z w : TwistVal, ((z.and w).conOp.and (z.and w)).pos = true ↔
        (z.conOp.and z).pos = true ∧ (w.conOp.and w).pos = true) _ _,
      fun A B ↦ (by decide : ∀ z w : TwistVal, ((z.or w).conOp.and (z.or w)).pos = true ↔
        (z.conOp.and z).pos = true ∨ (w.conOp.and w).pos = true) _ _,
      fun A B ↦ (by decide : ∀ z w : TwistVal, ((z.and w).conOp.and (z.and w).negOp).pos = true ↔
        (z.conOp.and z.negOp).pos = true ∨ (w.conOp.and w.negOp).pos = true) _ _,
      fun A B ↦ (by decide : ∀ z w : TwistVal, ((z.or w).conOp.and (z.or w).negOp).pos = true ↔
        (z.conOp.and z.negOp).pos = true ∧ (w.conOp.and w.negOp).pos = true) _ _⟩⟩

/-- Under base clauses (1)–(8), `(ρ A, ρ (¬A), ρ (∘A))` is a valid snapshot for every `A`. -/
theorem IsBivaluationBase.isSnapshot {ρ : PropFormula V → Bool} (hbase : IsBivaluationBase ρ)
    (A : PropFormula V) : IsSnapshot (ρ A, ρ A.neg, ρ A.con) := by
  rw [isSnapshot_iff]; dsimp only; have hcl := hbase.2.2.2.2.2.1 A
  refine ⟨fun hcon ↦ ?_, fun ⟨hA, hnA, hcon⟩ ↦ by rw [(hcl hcon).mp hnA] at hA; cases hA⟩
  cases hA : ρ A
  · exact Or.inr ((hcl hcon).mpr hA)
  · exact Or.inl rfl

namespace IsBivaluation

/-- Six-valued valuation induced by a bivaluation `ρ`, mapping `A` to `(ρ A, ρ (¬A), ρ (∘A))`. -/
@[expose] def toSixValuation {ρ : PropFormula V → Bool} (hρ : IsBivaluation ρ) (A : PropFormula V) :
    TwistVal := TwistVal.mk (ρ A) (ρ A.neg) (ρ A.con) (hρ.1.isSnapshot A)
theorem toSixValuation_def {ρ : PropFormula V → Bool} (hρ : IsBivaluation ρ) (A : PropFormula V) :
    hρ.toSixValuation A = TwistVal.mk (ρ A) (ρ A.neg) (ρ A.con) (hρ.1.isSnapshot A) := rfl
@[simp, grind =] theorem pos_toSixValuation {ρ : PropFormula V → Bool} (hρ : IsBivaluation ρ)
    (A : PropFormula V) : (hρ.toSixValuation A).pos = ρ A := TwistVal.pos_mk _ _ _ _
@[simp, grind =] theorem neg_toSixValuation {ρ : PropFormula V → Bool} (hρ : IsBivaluation ρ)
    (A : PropFormula V) : (hρ.toSixValuation A).neg = ρ A.neg := TwistVal.neg_mk _ _ _ _
@[simp, grind =] theorem rel_toSixValuation {ρ : PropFormula V → Bool} (hρ : IsBivaluation ρ)
    (A : PropFormula V) : (hρ.toSixValuation A).rel = ρ A.con := TwistVal.rel_mk _ _ _ _
/-- `hρ.toSixValuation A` is designated if and only if `ρ A = true`. -/
@[grind =] theorem isDesignated_toSixValuation_iff {ρ : PropFormula V → Bool}
    (hρ : IsBivaluation ρ) (A : PropFormula V) :
    (hρ.toSixValuation A).IsDesignated ↔ ρ A = true := TwistVal.isDesignated_iff _

/-- `hρ.toSixValuation` induced by any bivaluation `ρ` is a six-valued valuation. -/
theorem isSixValuation_toSixValuation {ρ : PropFormula V → Bool} (hρ : IsBivaluation ρ) :
    IsSixValuation hρ.toSixValuation := by
  have ⟨⟨hand, hor, hdn, hnand, hnor, _, hcc, hcn⟩, a4, a5, a6, a7⟩ :=
    (isBivaluation_iff_base_and_altClauses ρ).mp hρ
  have hpos : ∀ X : PropFormula V, ρ X.posRel = true ↔ ρ X.con = true ∧ ρ X = true := fun X ↦ by
    rw [PropFormula.posRel_def, hand]
  have hneg : ∀ X : PropFormula V, ρ X.negRel = true ↔ ρ X.con = true ∧ ρ X.neg = true := fun X ↦ by
    rw [PropFormula.negRel_def, hand]
  refine ⟨fun A B ↦ TwistVal.ext ?_ ?_ ?_, fun A B ↦ TwistVal.ext ?_ ?_ ?_,
    fun A ↦ TwistVal.ext rfl (Bool.eq_iff_iff.mpr (hdn A)) (hcn A),
    fun A ↦ TwistVal.ext rfl ?_ (hcc A)⟩
  · simp only [pos_toSixValuation, TwistVal.pos_and]; rw [Bool.eq_iff_iff, hand]
    cases ρ A <;> cases ρ B <;> decide
  · simp only [neg_toSixValuation, TwistVal.neg_and]; rw [Bool.eq_iff_iff, hnand]
    cases ρ A.neg <;> cases ρ B.neg <;> decide
  · simp only [rel_toSixValuation, pos_toSixValuation, neg_toSixValuation, TwistVal.rel_and]
    rw [Bool.eq_iff_iff, base_con_iff hρ.1, a4, a6, hpos, hpos, hneg, hneg]
    cases ρ A <;> cases ρ A.neg <;> cases ρ A.con <;>
      cases ρ B <;> cases ρ B.neg <;> cases ρ B.con <;> decide
  · simp only [pos_toSixValuation, TwistVal.pos_or]; rw [Bool.eq_iff_iff, hor]
    cases ρ A <;> cases ρ B <;> decide
  · simp only [neg_toSixValuation, TwistVal.neg_or]; rw [Bool.eq_iff_iff, hnor]
    cases ρ A.neg <;> cases ρ B.neg <;> decide
  · simp only [rel_toSixValuation, pos_toSixValuation, neg_toSixValuation, TwistVal.rel_or]
    rw [Bool.eq_iff_iff, base_con_iff hρ.1, a5, a7, hpos, hpos, hneg, hneg]
    cases ρ A <;> cases ρ A.neg <;> cases ρ A.con <;>
      cases ρ B <;> cases ρ B.neg <;> cases ρ B.con <;> decide
  · simp only [neg_toSixValuation, TwistVal.neg_conOp, rel_toSixValuation]
    have hinc := hρ.con_eq_true_iff_incon_eq_false A; rw [PropFormula.incon_def] at hinc
    cases hc : ρ A.con <;> cases hnc : ρ A.con.neg <;> simp_all
end IsBivaluation

/-- Equivalence between six-valued twist entailment and bivalued entailment for $LET_F^+$. -/
theorem PropFormula.sixValEntails_iff_bivalEntails {Γ : Set (PropFormula V)}
    {A : PropFormula V} : PropFormula.SixValEntails Γ A ↔ PropFormula.BivalEntails Γ A := by
  refine ⟨fun h6 ρ hρ hΓ ↦ ?_, fun h2 v hv hΓ ↦ (TwistVal.isDesignated_iff _).mpr
    (h2 (fun B ↦ (v B).pos) hv.isBivaluation
      fun B hB ↦ (TwistVal.isDesignated_iff (v B)).mp (hΓ B hB))⟩
  show ρ A = true
  exact (hρ.isDesignated_toSixValuation_iff A).mp
    (h6 hρ.toSixValuation hρ.isSixValuation_toSixValuation
      fun B hB ↦ (hρ.isDesignated_toSixValuation_iff B).mpr (hΓ B hB))

private lemma bival_elim_split {Γ : Set (PropFormula V)} {X Y C : PropFormula V}
    {ρ : PropFormula V → Bool} (hΓ : ∀ D ∈ Γ, ρ D = true) (hXY : ρ X = true ∨ ρ Y = true)
    (ihX : (∀ D ∈ insert X Γ, ρ D = true) → ρ C = true)
    (ihY : (∀ D ∈ insert Y Γ, ρ D = true) → ρ C = true) : ρ C = true :=
  hXY.elim
    (fun hX ↦ ihX fun D hD ↦ (Set.mem_insert_iff.mp hD).elim (fun e ↦ e.symm ▸ hX) (hΓ D))
    (fun hY ↦ ihY fun D hD ↦ (Set.mem_insert_iff.mp hD).elim (fun e ↦ e.symm ▸ hY) (hΓ D))

/-- Soundness of $ND_F$ with respect to bivalued semantics (`PropFormula.BivalEntails`). -/
theorem NDF.bivalEntails {Γ : Set (PropFormula V)} {A : PropFormula V} (h : NDF Γ A) :
    PropFormula.BivalEntails Γ A := by
  intro ρ hρ hΓ
  have ⟨⟨hand, hor, hdn, hnand, hnor, hcl, hcc, hcn⟩, ⟨a4, a5, a6, a7⟩⟩ :=
    (isBivaluation_iff_base_and_altClauses ρ).mp hρ
  exact NDF.rec (motive := fun Γ A _ ↦ (∀ B ∈ Γ, ρ B = true) → ρ A = true)
    (fun hm hG ↦ hG _ hm) (fun _ _ i1 i2 hG ↦ (hand _ _).mpr ⟨i1 hG, i2 hG⟩)
    (fun _ i hG ↦ ((hand _ _).mp (i hG)).1) (fun _ i hG ↦ ((hand _ _).mp (i hG)).2)
    (fun _ i hG ↦ (hor _ _).mpr (.inl (i hG))) (fun _ i hG ↦ (hor _ _).mpr (.inr (i hG)))
    (fun _ _ _ i1 i2 i3 hG ↦ bival_elim_split hG ((hor _ _).mp (i1 hG)) i2 i3)
    (fun _ i hG ↦ (hnand _ _).mpr (.inl (i hG))) (fun _ i hG ↦ (hnand _ _).mpr (.inr (i hG)))
    (fun _ _ _ i1 i2 i3 hG ↦ bival_elim_split hG ((hnand _ _).mp (i1 hG)) i2 i3)
    (fun _ _ i1 i2 hG ↦ (hnor _ _).mpr ⟨i1 hG, i2 hG⟩)
    (fun _ i hG ↦ ((hnor _ _).mp (i hG)).1) (fun _ i hG ↦ ((hnor _ _).mp (i hG)).2)
    (fun _ i hG ↦ (hdn _).mpr (i hG)) (fun _ i hG ↦ (hdn _).mp (i hG))
    (fun _ _ _ i1 i2 i3 hG ↦ absurd (i2 hG) (by simp [(hcl _ (i1 hG)).mp (i3 hG)]))
    (fun {_ A} _ i hG ↦ (hor _ _).mpr (by
      cases hA : ρ A
      · exact Or.inr ((hcl A (i hG)).mpr hA)
      · exact Or.inl rfl))
    (fun _ ↦ hcc _) (fun _ i hG ↦ (hcn _).symm ▸ i hG) (fun _ i hG ↦ hcn _ ▸ i hG)
    (fun _ _ i1 i2 hG ↦ (a4 _ _).mpr ⟨i1 hG, i2 hG⟩)
    (fun _ i hG ↦ (a6 _ _).mpr (.inl (i hG))) (fun _ i hG ↦ (a6 _ _).mpr (.inr (i hG)))
    (fun _ i hG ↦ (a5 _ _).mpr (.inl (i hG))) (fun _ i hG ↦ (a5 _ _).mpr (.inr (i hG)))
    (fun _ _ i1 i2 hG ↦ (a7 _ _).mpr ⟨i1 hG, i2 hG⟩)
    (fun _ i hG ↦ ((a4 _ _).mp (i hG)).1) (fun _ i hG ↦ ((a4 _ _).mp (i hG)).2)
    (fun _ _ _ i1 i2 i3 hG ↦ bival_elim_split hG ((a6 _ _).mp (i1 hG)) i2 i3)
    (fun _ _ _ i1 i2 i3 hG ↦ bival_elim_split hG ((a5 _ _).mp (i1 hG)) i2 i3)
    (fun _ i hG ↦ ((a7 _ _).mp (i hG)).1) (fun _ i hG ↦ ((a7 _ _).mp (i hG)).2) h hΓ

/-- Soundness of $ND_F$ with respect to six-valued twist semantics
(`PropFormula.SixValEntails`). -/
theorem NDF.sixValEntails {Γ : Set (PropFormula V)} {A : PropFormula V} (h : NDF Γ A) :
    PropFormula.SixValEntails Γ A :=
  PropFormula.sixValEntails_iff_bivalEntails.mpr h.bivalEntails

/-- The disjunction $p^T \lor p^F$ is not derivable from empty premises in $ND_F$. -/
theorem not_ndf_empty_posRel_or_negRel (p : V) :
    ¬NDF (∅ : Set (PropFormula V))
      ((PropFormula.atom p).posRel.or (PropFormula.atom p).negRel) := by
  intro h
  have hd := (PropFormula.sixValEntails_iff_evalTwist.mp h.sixValEntails)
    (fun _ ↦ TwistVal.valN) (fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem))
  simp only [PropFormula.evalTwist_or, PropFormula.evalTwist_posRel, PropFormula.evalTwist_negRel,
    PropFormula.evalTwist_atom, TwistVal.conOp_valN, TwistVal.negOp_valN, TwistVal.and_valF_valN,
    TwistVal.or_valF_valF, TwistVal.isDesignated_iff, TwistVal.pos_valF] at hd
  exact Bool.false_ne_true hd

private lemma finite_subset_mem_chain {C : Set (Set (PropFormula V))}
    (hchain : IsChain (· ⊆ ·) C) (hCne : C.Nonempty)
    {F : Set (PropFormula V)} (hFfin : F.Finite) (hFsub : F ⊆ ⋃₀ C) : ∃ Δ ∈ C, F ⊆ Δ := by
  refine Set.Finite.induction_on (motive := fun s _ ↦ s ⊆ ⋃₀ C → ∃ Δ ∈ C, s ⊆ Δ) F hFfin
    (fun _ ↦ let ⟨Δ₀, hΔ₀⟩ := hCne; ⟨Δ₀, hΔ₀, Set.empty_subset Δ₀⟩) (fun {x s} _ _ ih hsub ↦ ?_)
    hFsub
  rcases Set.mem_sUnion.mp (hsub (Set.mem_insert x s)) with ⟨Δ₁, hΔ₁, hx₁⟩
  rcases ih ((Set.subset_insert x s).trans hsub) with ⟨Δ₂, hΔ₂, hs₂⟩
  exact (hchain.total hΔ₁ hΔ₂).elim (fun h12 ↦ ⟨Δ₂, hΔ₂, Set.insert_subset (h12 hx₁) hs₂⟩)
    (fun h21 ↦ ⟨Δ₁, hΔ₁, Set.insert_subset hx₁ (hs₂.trans h21)⟩)

/-- Completeness of $ND_F$ with respect to bivalued entailment over an arbitrary variable type `V`,
proved via Zorn's lemma on maximal `A`-non-deriving extensions of `Γ`. -/
theorem ndf_of_bivalEntails {Γ : Set (PropFormula V)} {A : PropFormula V}
    (h : PropFormula.BivalEntails Γ A) : NDF Γ A := by
  classical
  by_contra hnot
  let S : Set (Set (PropFormula V)) := {Δ | Γ ⊆ Δ ∧ ¬NDF Δ A}
  have hchain_ub : ∀ C ⊆ S, IsChain (· ⊆ ·) C → C.Nonempty → ∃ ub ∈ S, ∀ s ∈ C, s ⊆ ub := by
    intro C hCS hchain ⟨Δ₀, hΔ₀⟩
    refine ⟨⋃₀ C, ⟨(hCS hΔ₀).1.trans (Set.subset_sUnion_of_mem hΔ₀), fun hU ↦ ?_⟩,
      fun _ hs ↦ Set.subset_sUnion_of_mem hs⟩
    rcases NDF.iff_exists_finite_subset.mp hU with ⟨F, hFsub, hFfin, hFA⟩
    rcases finite_subset_mem_chain hchain ⟨Δ₀, hΔ₀⟩ hFfin hFsub with ⟨Δ, hΔC, hFΔ⟩
    exact (hCS hΔC).2 (hFA.mono hFΔ)
  obtain ⟨Δ, hΓΔ, hmax⟩ := zorn_subset_nonempty S hchain_ub Γ ⟨Set.Subset.rfl, hnot⟩
  have hnotA : ¬NDF Δ A := hmax.prop.2
  have hclosed : ∀ {B}, NDF Δ B → B ∈ Δ := fun hB ↦ by
    have hno : ¬NDF (insert _ Δ) A := fun hins ↦ hnotA (NDF.cut_insert hB hins)
    exact hmax.eq_of_subset ⟨hΓΔ.trans (Set.subset_insert _ Δ), hno⟩ (Set.subset_insert _ Δ) ▸
      Set.mem_insert _ Δ
  have hder : ∀ {X}, X ∉ Δ → NDF (insert X Δ) A := fun hX ↦ by
    by_contra hno
    exact hX (hmax.eq_of_subset ⟨hΓΔ.trans (Set.subset_insert _ Δ), hno⟩ (Set.subset_insert _ Δ) ▸
      Set.mem_insert _ Δ)
  have hsplit : ∀ {X Y}, (NDF (insert X Δ) A → NDF (insert Y Δ) A → NDF Δ A) → X ∈ Δ ∨ Y ∈ Δ := by
    intro X Y helim; by_contra hXY; push Not at hXY
    exact hnotA (helim (hder hXY.1) (hder hXY.2))
  let ρ : PropFormula V → Bool := fun B ↦ decide (B ∈ Δ)
  have hρ_bival : IsBivaluation ρ := by
    rw [isBivaluation_iff_base_and_altClauses]
    simp only [ρ, IsBivaluationBase, IsBivaluationAltClauses, decide_eq_true_eq,
      decide_eq_false_iff_not]
    refine ⟨⟨fun B C ↦ ⟨fun h ↦ ⟨hclosed (.andElimLeft (.ax h)), hclosed (.andElimRight (.ax h))⟩,
          fun ⟨hB, hC⟩ ↦ hclosed (.andIntro (.ax hB) (.ax hC))⟩,
        fun B C ↦ ⟨fun h ↦ hsplit (.orElim (.ax h)), fun h ↦
          h.elim (fun hB ↦ hclosed (.orIntroLeft (.ax hB)))
            (fun hC ↦ hclosed (.orIntroRight (.ax hC)))⟩,
        fun B ↦ ⟨fun h ↦ hclosed (.dnElim (.ax h)), fun h ↦ hclosed (.dnIntro (.ax h))⟩,
        fun B C ↦ ⟨fun h ↦ hsplit (.negAndElim (.ax h)), fun h ↦
          h.elim (fun hB ↦ hclosed (.negAndIntroLeft (.ax hB)))
            (fun hC ↦ hclosed (.negAndIntroRight (.ax hC)))⟩,
        fun B C ↦ ⟨fun h ↦ ⟨hclosed (.negOrElimLeft (.ax h)), hclosed (.negOrElimRight (.ax h))⟩,
          fun ⟨hB, hC⟩ ↦ hclosed (.negOrIntro (.ax hB) (.ax hC))⟩,
        fun B hcon ↦ ⟨fun hnB hB ↦ hnotA (.expCon (.ax hcon) (.ax hB) (.ax hnB)),
          fun hnB ↦ (hsplit (.orElim (.pemCon (.ax hcon)))).resolve_left hnB⟩,
        fun B ↦ hclosed .conConIntro,
        fun B ↦ Bool.eq_iff_iff.mpr
          ⟨fun hnc ↦ decide_eq_true_eq.mpr (hclosed (.conNegElim (.ax (decide_eq_true_eq.mp hnc)))),
            fun hc ↦ decide_eq_true_eq.mpr (hclosed (.conNegIntro (.ax (decide_eq_true_eq.mp hc))))⟩
        ⟩,
      ⟨fun B C ↦ ⟨fun h ↦ ⟨hclosed (.andPosElimLeft (.ax h)), hclosed (.andPosElimRight (.ax h))⟩,
          fun ⟨hB, hC⟩ ↦ hclosed (.andPosIntro (.ax hB) (.ax hC))⟩,
        fun B C ↦ ⟨fun h ↦ hsplit (.orPosElim (.ax h)), fun h ↦
          h.elim (fun hB ↦ hclosed (.orPosIntroLeft (.ax hB)))
            (fun hC ↦ hclosed (.orPosIntroRight (.ax hC)))⟩,
        fun B C ↦ ⟨fun h ↦ hsplit (.andNegElim (.ax h)), fun h ↦
          h.elim (fun hB ↦ hclosed (.andNegIntroLeft (.ax hB)))
            (fun hC ↦ hclosed (.andNegIntroRight (.ax hC)))⟩,
        fun B C ↦ ⟨fun h ↦ ⟨hclosed (.orNegElimLeft (.ax h)), hclosed (.orNegElimRight (.ax h))⟩,
          fun ⟨hB, hC⟩ ↦ hclosed (.orNegIntro (.ax hB) (.ax hC))⟩⟩⟩
  exact hnotA (.ax (decide_eq_true_eq.mp (h ρ hρ_bival fun B hB ↦ decide_eq_true_eq.mpr (hΓΔ hB))))

/-- Soundness and completeness of $ND_F$ for bivalued entailment (`Γ ⊢_F A ↔ Γ ⊨_F^2 A`). -/
theorem ndf_iff_bivalEntails {Γ : Set (PropFormula V)} {A : PropFormula V} :
    NDF Γ A ↔ PropFormula.BivalEntails Γ A := ⟨NDF.bivalEntails, ndf_of_bivalEntails⟩
/-- Soundness and completeness of $ND_F$ for six-valued twist entailment (`Γ ⊢_F A ↔ Γ ⊨_F^6 A`). -/
theorem ndf_iff_sixValEntails {Γ : Set (PropFormula V)} {A : PropFormula V} :
    NDF Γ A ↔ PropFormula.SixValEntails Γ A :=
  ndf_iff_bivalEntails.trans PropFormula.sixValEntails_iff_bivalEntails.symm
/-- Three-way equivalence of `NDF Γ A`, `PropFormula.SixValEntails Γ A`, and
`PropFormula.BivalEntails Γ A`. -/
theorem ndf_sixValEntails_bivalEntails_tfae (Γ : Set (PropFormula V)) (A : PropFormula V) :
    List.TFAE [NDF Γ A, PropFormula.SixValEntails Γ A, PropFormula.BivalEntails Γ A] := by
  have h12 : NDF Γ A ↔ PropFormula.SixValEntails Γ A := ndf_iff_sixValEntails
  have h23 : PropFormula.SixValEntails Γ A ↔ PropFormula.BivalEntails Γ A :=
    PropFormula.sixValEntails_iff_bivalEntails
  simp only [List.TFAE, List.mem_cons, List.not_mem_nil, or_false]
  rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) <;>
    first | exact Iff.rfl | exact h12 | exact h12.symm | exact h23 | exact h23.symm |
      exact h12.trans h23 | exact (h12.trans h23).symm
end SoundnessCompleteness

/-! ### 6. Material Implication: Counterexamples and Classical Recovery -/

section MaterialImplication
variable {V : Type*}

/-- Unrestricted modus ponens fails in $ND_F$ for $A \to B := \neg A \lor B$ whenever `p ≠ q`. -/
theorem not_ndf_matImp_mp_of_ne {p q : V} (hne : p ≠ q) :
    ¬NDF {.atom p, (PropFormula.atom p).matImp (.atom q)} (.atom q) := by
  classical
  intro h; let v₀ : V → TwistVal := fun r ↦ if r = p then TwistVal.valB else TwistVal.valN
  have hd := (PropFormula.sixValEntails_iff_evalTwist.mp h.sixValEntails) v₀ (by
    intro B hB; rcases Set.mem_insert_iff.mp hB with rfl | hmem
    · simp [v₀]
    · rw [Set.mem_singleton_iff.mp hmem]; by_cases hqp : q = p <;> simp [v₀, hqp])
  have hq : v₀ q = TwistVal.valN := by simp [v₀, Ne.symm hne]
  simp only [PropFormula.evalTwist_atom, hq, TwistVal.isDesignated_iff, TwistVal.pos_valN] at hd
  exact Bool.false_ne_true hd
/-- Unrestricted modus ponens fails universally over `PropFormula ℕ` for material implication. -/
theorem not_forall_ndf_matImp_mp : ¬∀ A B : PropFormula ℕ, NDF {A, A.matImp B} B := fun hall ↦
  not_ndf_matImp_mp_of_ne (by decide : (0 : ℕ) ≠ 1) (hall (.atom 0) (.atom 1))
/-- Material self-implication $p \to p := \neg p \lor p$ is not derivable from `∅` in $ND_F$. -/
theorem not_ndf_empty_matImp_self (p : V) :
    ¬NDF (∅ : Set (PropFormula V)) ((PropFormula.atom p).matImp (.atom p)) := by
  intro h; have hd := (PropFormula.sixValEntails_iff_evalTwist.mp h.sixValEntails)
    (fun _ ↦ TwistVal.valN) (fun _ hmem ↦ False.elim (Set.notMem_empty _ hmem))
  simp only [PropFormula.evalTwist_matImp, PropFormula.evalTwist_atom, TwistVal.negOp_valN,
    TwistVal.or_valN_valN, TwistVal.isDesignated_iff, TwistVal.pos_valN] at hd
  exact Bool.false_ne_true hd
/-- The unrestricted deduction theorem fails over `PropFormula ℕ` for material implication. -/
theorem not_forall_ndf_matImp_deduction :
    ¬∀ A B : PropFormula ℕ, NDF {A} B → NDF ∅ (A.matImp B) := fun hall ↦
  not_ndf_empty_matImp_self (0 : ℕ) (hall (.atom 0) (.atom 0) (.ax (Set.mem_singleton _)))
/-- Classical recovery of modus ponens in $ND_F$: `{∘A, A, A → B} ⊢_F B`. -/
theorem ndf_con_matImp_mp (A B : PropFormula V) : NDF {A.con, A, A.matImp B} B := by
  let Γ₀ : Set (PropFormula V) := {A.con, A, A.matImp B}
  have hcon : NDF Γ₀ A.con := .ax (Set.mem_insert _ _)
  have hA : NDF Γ₀ A := .ax (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have himp : NDF Γ₀ (A.neg.or B) := PropFormula.matImp_def A B ▸
    .ax (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  exact .orElim himp (.expCon (hcon.mono (Set.subset_insert _ _)) (hA.mono (Set.subset_insert _ _))
    (.ax (Set.mem_insert _ _))) (.ax (Set.mem_insert _ _))
/-- Classical recovery of the deduction theorem in $ND_F$ with context `Γ`:
if `insert (∘A) (insert A Γ) ⊢_F B`, then `insert (∘A) Γ ⊢_F A → B`. -/
theorem ndf_con_matImp_deduction_insert {Γ : Set (PropFormula V)} {A B : PropFormula V}
    (h : NDF (insert A.con (insert A Γ)) B) : NDF (insert A.con Γ) (A.matImp B) := by
  rw [PropFormula.matImp_def]
  refine .orElim (.pemCon (.ax (Set.mem_insert _ _))) ?_ (.orIntroLeft (.ax (Set.mem_insert _ _)))
  refine .orIntroRight (h.mono fun C hC ↦ (Set.mem_insert_iff.mp hC).elim
    (fun e ↦ e ▸ Set.mem_insert_of_mem _ (Set.mem_insert _ _)) fun hmem ↦
    (Set.mem_insert_iff.mp hmem).elim (fun e ↦ e ▸ Set.mem_insert _ _)
      fun hΓ ↦ Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hΓ))
/-- Classical recovery of the deduction theorem in $ND_F$: `{∘A, A} ⊢_F B → {∘A} ⊢_F A → B`. -/
theorem ndf_con_matImp_deduction {A B : PropFormula V} (h : NDF {A.con, A} B) :
    NDF {A.con} (A.matImp B) :=
  (ndf_con_matImp_deduction_insert (Γ := ∅) (h.mono fun _ hC ↦ by simpa using hC)).mono
    fun _ hC ↦ by simpa using hC
end MaterialImplication
end Papers.arxiv_2604_18526
