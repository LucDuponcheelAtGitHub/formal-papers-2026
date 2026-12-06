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

public import Papers.arxiv_2604_18526.FirstOrderCut
import Mathlib.Data.Set.Finite.Lattice

/-!
# Primitive-Connective Natural Deduction System $ND'_{QF}$ for $QLET_F^+$

This module defines the primitive-connective natural deduction system `NDQFPrime` ($ND'_{QF}$),
which replaces all rules formulated using the derived $A^T$ and $A^F$ connectives with direct
introduction and elimination rules for $\circ(A \land B)$, $\circ(A \lor B)$, $\circ \forall x B$,
$\circ \exists x B$, and the classicality constant-domain rule $CD^\circ$ (while retaining $CD$),
and proves its deductive equivalence with `NDQF` when `L.Constants` is infinite.

## Main declarations

- `NDQFPrime`: primitive-connective natural deduction derivability `Γ ⊢'_{QF} A` on sentences of
  `QFormula L`.
- `NDQFPrime.isSent`, `NDQFPrime.mono`: well-formedness and monotonicity for `NDQFPrime`.
- `ndqfPrime_iff_ndqf`: equivalence `NDQFPrime Γ A ↔ NDQF Γ A` when `L.Constants` is infinite.

## Source correspondence

`QLETF+.tex`:
- **Section 4.1**, **Proposition 4.2** (lines 1737–1834): `NDQFPrime`
  and `ndqfPrime_iff_ndqf`.

## Formalization notes

- **Proposition 4.2** (lines 1739–1744): the paper states $ND'_{QF}$ by
  adding only the eight quantifier rules ($\forall I, \forall E, \exists I, \exists E,
  \neg\forall I, \neg\forall E, \neg\exists I, \neg\exists E$) plus the $\circ$-quantifier rules
  and $CD^\circ$ to $ND'_F$, omitting the unrestricted constant-domain rule $CD$; `NDQFPrime`
  includes `NDQFPrime.cd` so equivalence with `NDQF` holds (the omitted-`CD` version is refuted in
  `Papers.arxiv_2604_18526.Errata`). In addition, like `NDFPrime`, `NDQFPrime` retains the three
  unary $\circ$-rules (`conConIntro`, `conNegIntro`, `conNegElim`) from Definition 2.2 omitted in
  the prose of Proposition 3.1.
-/

universe u v

namespace Papers.arxiv_2604_18526

open FirstOrder

public section

/-! ### 1. Primitive-Connective Natural Deduction System `NDQFPrime` ($ND'_{QF}$) -/

/-- Primitive-connective natural deduction derivability `Γ ⊢'_{QF} A` ($ND'_{QF}$) on sentences
of `QFormula L`, including `cd` alongside the propositional `∘`-rules, quantifier `∘`-rules, and
`cdPosRel` ($CD^\circ$). -/
inductive NDQFPrime {L : Language.{u, v}} : Set (QFormula L) → QFormula L → Prop
  | ax {Γ} {A : QFormula L} (h : A ∈ Γ) (hs : A.IsSent) : NDQFPrime Γ A
  | weak {Γ Δ} {A : QFormula L} (hsub : Γ ⊆ Δ) (h : NDQFPrime Γ A) : NDQFPrime Δ A
  | andIntro {Γ} {A B : QFormula L} : NDQFPrime Γ A → NDQFPrime Γ B → NDQFPrime Γ (A.and B)
  | andElimLeft {Γ} {A B : QFormula L} : NDQFPrime Γ (A.and B) → NDQFPrime Γ A
  | andElimRight {Γ} {A B : QFormula L} : NDQFPrime Γ (A.and B) → NDQFPrime Γ B
  | orIntroLeft {Γ} {A B : QFormula L} (hsB : B.IsSent) : NDQFPrime Γ A → NDQFPrime Γ (A.or B)
  | orIntroRight {Γ} {A B : QFormula L} (hsA : A.IsSent) : NDQFPrime Γ B → NDQFPrime Γ (A.or B)
  | orElim {Γ} {A B C : QFormula L} :
      NDQFPrime Γ (A.or B) → NDQFPrime (insert A Γ) C → NDQFPrime (insert B Γ) C → NDQFPrime Γ C
  | negAndIntroLeft {Γ} {A B : QFormula L} (hsB : B.IsSent) :
      NDQFPrime Γ A.neg → NDQFPrime Γ (A.and B).neg
  | negAndIntroRight {Γ} {A B : QFormula L} (hsA : A.IsSent) :
      NDQFPrime Γ B.neg → NDQFPrime Γ (A.and B).neg
  | negAndElim {Γ} {A B C : QFormula L} :
      NDQFPrime Γ (A.and B).neg → NDQFPrime (insert A.neg Γ) C →
        NDQFPrime (insert B.neg Γ) C → NDQFPrime Γ C
  | negOrIntro {Γ} {A B : QFormula L} :
      NDQFPrime Γ A.neg → NDQFPrime Γ B.neg → NDQFPrime Γ (A.or B).neg
  | negOrElimLeft {Γ} {A B : QFormula L} : NDQFPrime Γ (A.or B).neg → NDQFPrime Γ A.neg
  | negOrElimRight {Γ} {A B : QFormula L} : NDQFPrime Γ (A.or B).neg → NDQFPrime Γ B.neg
  | dnIntro {Γ} {A : QFormula L} : NDQFPrime Γ A → NDQFPrime Γ A.neg.neg
  | dnElim {Γ} {A : QFormula L} : NDQFPrime Γ A.neg.neg → NDQFPrime Γ A
  | expCon {Γ} {A B : QFormula L} (hsB : B.IsSent) :
      NDQFPrime Γ A.con → NDQFPrime Γ A → NDQFPrime Γ A.neg → NDQFPrime Γ B
  | pemCon {Γ} {A : QFormula L} : NDQFPrime Γ A.con → NDQFPrime Γ (A.or A.neg)
  | conConIntro {Γ} {A : QFormula L} (hsA : A.IsSent) : NDQFPrime Γ A.con.con
  | conNegIntro {Γ} {A : QFormula L} : NDQFPrime Γ A.con → NDQFPrime Γ A.neg.con
  | conNegElim {Γ} {A : QFormula L} : NDQFPrime Γ A.neg.con → NDQFPrime Γ A.con
  | conAndIntro1 {Γ} {A B : QFormula L} :
      NDQFPrime Γ A.con → NDQFPrime Γ A → NDQFPrime Γ B.con → NDQFPrime Γ B →
        NDQFPrime Γ (A.and B).con
  | conAndIntro2Left {Γ} {A B : QFormula L} (hsB : B.IsSent) :
      NDQFPrime Γ A.con → NDQFPrime Γ A.neg → NDQFPrime Γ (A.and B).con
  | conAndIntro2Right {Γ} {A B : QFormula L} (hsA : A.IsSent) :
      NDQFPrime Γ B.con → NDQFPrime Γ B.neg → NDQFPrime Γ (A.and B).con
  | conAndElim1 {Γ} {A B : QFormula L} :
      NDQFPrime Γ (A.and B).con → NDQFPrime Γ A → NDQFPrime Γ B → NDQFPrime Γ (A.con.and B.con)
  | conAndElim2 {Γ} {A B : QFormula L} :
      NDQFPrime Γ (A.and B).con → NDQFPrime Γ (A.neg.or B.neg) →
        NDQFPrime Γ ((A.con.and A.neg).or (B.con.and B.neg))
  | conOrIntro1 {Γ} {A B : QFormula L} :
      NDQFPrime Γ A.con → NDQFPrime Γ A.neg → NDQFPrime Γ B.con → NDQFPrime Γ B.neg →
        NDQFPrime Γ (A.or B).con
  | conOrIntro2Left {Γ} {A B : QFormula L} (hsB : B.IsSent) :
      NDQFPrime Γ A.con → NDQFPrime Γ A → NDQFPrime Γ (A.or B).con
  | conOrIntro2Right {Γ} {A B : QFormula L} (hsA : A.IsSent) :
      NDQFPrime Γ B.con → NDQFPrime Γ B → NDQFPrime Γ (A.or B).con
  | conOrElim1 {Γ} {A B : QFormula L} :
      NDQFPrime Γ (A.or B).con → NDQFPrime Γ A.neg → NDQFPrime Γ B.neg →
        NDQFPrime Γ (A.con.and B.con)
  | conOrElim2 {Γ} {A B : QFormula L} :
      NDQFPrime Γ (A.or B).con → NDQFPrime Γ (A.or B) →
        NDQFPrime Γ ((A.con.and A).or (B.con.and B))
  | allIntro {Γ} {x : ℕ} {A : QFormula L} {c : L.Constants} (hs : (A.all x).IsSent)
      (hcA : c ∉ A.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) :
      NDQFPrime Γ (A.substConst x c) → NDQFPrime Γ (A.all x)
  | allElim {Γ} {x : ℕ} {A : QFormula L} (c : L.Constants) :
      NDQFPrime Γ (A.all x) → NDQFPrime Γ (A.substConst x c)
  | exIntro {Γ} {x : ℕ} {A : QFormula L} (c : L.Constants) (hs : (A.ex x).IsSent) :
      NDQFPrime Γ (A.substConst x c) → NDQFPrime Γ (A.ex x)
  | exElim {Γ} {x : ℕ} {A C : QFormula L} {c : L.Constants}
      (hcA : c ∉ A.consts) (hcC : c ∉ C.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) :
      NDQFPrime Γ (A.ex x) → NDQFPrime (insert (A.substConst x c) Γ) C → NDQFPrime Γ C
  | negAllIntro {Γ} {x : ℕ} {A : QFormula L} (c : L.Constants) (hs : (A.all x).IsSent) :
      NDQFPrime Γ (A.substConst x c).neg → NDQFPrime Γ (A.all x).neg
  | negAllElim {Γ} {x : ℕ} {A C : QFormula L} {c : L.Constants}
      (hcA : c ∉ A.consts) (hcC : c ∉ C.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) :
      NDQFPrime Γ (A.all x).neg → NDQFPrime (insert (A.substConst x c).neg Γ) C → NDQFPrime Γ C
  | negExIntro {Γ} {x : ℕ} {A : QFormula L} {c : L.Constants} (hs : (A.ex x).IsSent)
      (hcA : c ∉ A.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) :
      NDQFPrime Γ (A.substConst x c).neg → NDQFPrime Γ (A.ex x).neg
  | negExElim {Γ} {x : ℕ} {A : QFormula L} (c : L.Constants) :
      NDQFPrime Γ (A.ex x).neg → NDQFPrime Γ (A.substConst x c).neg
  | cd {Γ} {x : ℕ} {B A : QFormula L} (hsB : B.IsSent) :
      NDQFPrime Γ ((B.or A).all x) → NDQFPrime Γ (B.or (A.all x))
  | conAllIntro1 {Γ} {x : ℕ} {B : QFormula L} :
      NDQFPrime Γ ((B.and B.con).all x) → NDQFPrime Γ (B.all x).con
  | conAllIntro2 {Γ} {x : ℕ} {B : QFormula L} :
      NDQFPrime Γ ((B.neg.and B.con).ex x) → NDQFPrime Γ (B.all x).con
  | conAllElim {Γ} {x : ℕ} {B : QFormula L} :
      NDQFPrime Γ (B.all x).con → NDQFPrime Γ (((B.and B.con).all x).or ((B.neg.and B.con).ex x))
  | conExIntro1 {Γ} {x : ℕ} {B : QFormula L} :
      NDQFPrime Γ ((B.and B.con).ex x) → NDQFPrime Γ (B.ex x).con
  | conExIntro2 {Γ} {x : ℕ} {B : QFormula L} :
      NDQFPrime Γ ((B.neg.and B.con).all x) → NDQFPrime Γ (B.ex x).con
  | conExElim {Γ} {x : ℕ} {B : QFormula L} :
      NDQFPrime Γ (B.ex x).con → NDQFPrime Γ (((B.and B.con).ex x).or ((B.neg.and B.con).all x))
  | cdPosRel {Γ} {x : ℕ} {B A : QFormula L} (hsB : B.IsSent) :
      NDQFPrime Γ ((B.or (A.con.and A)).all x) → NDQFPrime Γ (B.or ((A.all x).con.and (A.all x)))

/-! ### 2. Well-Formedness and Monotonicity -/

section BasicProps
variable {L : Language.{u, v}}

private lemma isSent_all_and_con_iff {x : ℕ} {B : QFormula L} :
    ((B.and B.con).all x).IsSent ↔ (B.all x).IsSent := by
  rw [QFormula.isSent_iff, QFormula.freeVars_all, QFormula.noVoidQuantifiers_all,
    QFormula.isSent_iff, QFormula.freeVars_all, QFormula.noVoidQuantifiers_all]
  simp only [QFormula.freeVars_and, QFormula.freeVars_con, Finset.union_self,
    QFormula.noVoidQuantifiers_and, QFormula.noVoidQuantifiers_con, and_self]

private lemma isSent_ex_neg_and_con_iff {x : ℕ} {B : QFormula L} :
    ((B.neg.and B.con).ex x).IsSent ↔ (B.all x).IsSent := by
  rw [QFormula.isSent_iff, QFormula.freeVars_ex, QFormula.noVoidQuantifiers_ex,
    QFormula.isSent_iff, QFormula.freeVars_all, QFormula.noVoidQuantifiers_all]
  simp only [QFormula.freeVars_and, QFormula.freeVars_neg, QFormula.freeVars_con,
    Finset.union_self, QFormula.noVoidQuantifiers_and, QFormula.noVoidQuantifiers_neg,
    QFormula.noVoidQuantifiers_con, and_self]

private lemma isSent_ex_and_con_iff {x : ℕ} {B : QFormula L} :
    ((B.and B.con).ex x).IsSent ↔ (B.ex x).IsSent := by
  rw [QFormula.isSent_iff, QFormula.freeVars_ex, QFormula.noVoidQuantifiers_ex,
    QFormula.isSent_iff, QFormula.freeVars_ex, QFormula.noVoidQuantifiers_ex]
  simp only [QFormula.freeVars_and, QFormula.freeVars_con, Finset.union_self,
    QFormula.noVoidQuantifiers_and, QFormula.noVoidQuantifiers_con, and_self]

private lemma isSent_all_neg_and_con_iff {x : ℕ} {B : QFormula L} :
    ((B.neg.and B.con).all x).IsSent ↔ (B.ex x).IsSent := by
  rw [QFormula.isSent_iff, QFormula.freeVars_all, QFormula.noVoidQuantifiers_all,
    QFormula.isSent_iff, QFormula.freeVars_ex, QFormula.noVoidQuantifiers_ex]
  simp only [QFormula.freeVars_and, QFormula.freeVars_neg, QFormula.freeVars_con,
    Finset.union_self, QFormula.noVoidQuantifiers_and, QFormula.noVoidQuantifiers_neg,
    QFormula.noVoidQuantifiers_con, and_self]

/-- Every derived conclusion in `NDQFPrime` is a valid sentence (`A.IsSent`). -/
theorem NDQFPrime.isSent {Γ : Set (QFormula L)} {A : QFormula L} (h : NDQFPrime Γ A) :
    A.IsSent := by
  induction h with
  | ax _ hs | conConIntro hs | allIntro hs _ _ _ | exIntro _ hs _ | negAllIntro _ hs _
  | negExIntro hs _ _ _ => exact hs
  | weak _ _ ih | dnIntro _ ih | dnElim _ ih | conNegIntro _ ih | conNegElim _ ih
  | orElim _ _ _ _ _ ih | negAndElim _ _ _ _ _ ih | exElim _ _ _ _ _ _ ih
  | negAllElim _ _ _ _ _ _ ih => exact ih
  | andIntro _ _ i1 i2 => exact (QFormula.isSent_and _ _).mpr ⟨i1, i2⟩
  | conAndElim1 _ _ _ _ i2 i3 | conOrElim1 _ _ _ _ i2 i3 =>
    exact (QFormula.isSent_and _ _).mpr ⟨i2, i3⟩
  | andElimLeft _ i => exact ((QFormula.isSent_and _ _).mp i).1
  | andElimRight _ i => exact ((QFormula.isSent_and _ _).mp i).2
  | orIntroLeft hsB _ i => exact (QFormula.isSent_or _ _).mpr ⟨i, hsB⟩
  | orIntroRight hsA _ i => exact (QFormula.isSent_or _ _).mpr ⟨hsA, i⟩
  | negAndIntroLeft hsB _ i | conAndIntro2Left hsB _ _ i _ =>
    exact (QFormula.isSent_and _ _).mpr ⟨i, hsB⟩
  | negAndIntroRight hsA _ i | conAndIntro2Right hsA _ _ _ i =>
    exact (QFormula.isSent_and _ _).mpr ⟨hsA, i⟩
  | conOrIntro2Left hsB _ _ i _ => exact (QFormula.isSent_or _ _).mpr ⟨i, hsB⟩
  | conOrIntro2Right hsA _ _ _ i => exact (QFormula.isSent_or _ _).mpr ⟨hsA, i⟩
  | negOrIntro _ _ i1 i2 => exact (QFormula.isSent_or _ _).mpr ⟨i1, i2⟩
  | negOrElimLeft _ i => exact ((QFormula.isSent_and _ _).mp ((QFormula.isSent_neg _).mp i)).1
  | negOrElimRight _ i => exact ((QFormula.isSent_and _ _).mp ((QFormula.isSent_neg _).mp i)).2
  | expCon hsB _ _ _ _ _ _ => exact hsB
  | pemCon _ i => exact (QFormula.isSent_or _ _).mpr ⟨i, i⟩
  | conAndIntro1 _ _ _ _ i1 _ i3 _ => exact (QFormula.isSent_and _ _).mpr ⟨i1, i3⟩
  | conAndElim2 _ _ _ i2 =>
    have h12 := (QFormula.isSent_or _ _).mp i2
    exact (QFormula.isSent_or _ _).mpr ⟨(QFormula.isSent_and _ _).mpr ⟨h12.1, h12.1⟩,
      (QFormula.isSent_and _ _).mpr ⟨h12.2, h12.2⟩⟩
  | conOrIntro1 _ _ _ _ i1 _ i3 _ => exact (QFormula.isSent_or _ _).mpr ⟨i1, i3⟩
  | conOrElim2 _ _ _ i2 =>
    have h12 := (QFormula.isSent_or _ _).mp i2
    exact (QFormula.isSent_or _ _).mpr ⟨(QFormula.isSent_and _ _).mpr ⟨h12.1, h12.1⟩,
      (QFormula.isSent_and _ _).mpr ⟨h12.2, h12.2⟩⟩
  | allElim c _ i => exact i.substConst_of_all c
  | negExElim c _ i => exact ((QFormula.isSent_neg _).mp i).substConst_of_ex c
  | cd hsB _ i =>
    rw [QFormula.isSent_or]; refine ⟨hsB, ?_⟩
    rw [QFormula.isSent_iff, QFormula.freeVars_all, QFormula.noVoidQuantifiers_all] at i ⊢
    simp only [QFormula.freeVars_or, QFormula.noVoidQuantifiers_or, hsB.1, Finset.empty_union] at i
    exact ⟨i.1, i.2.1, i.2.2.2⟩
  | conAllIntro1 _ i => exact isSent_all_and_con_iff.mp i
  | conAllIntro2 _ i => exact isSent_ex_neg_and_con_iff.mp i
  | conAllElim _ i =>
    exact (QFormula.isSent_or _ _).mpr
      ⟨isSent_all_and_con_iff.mpr i, isSent_ex_neg_and_con_iff.mpr i⟩
  | conExIntro1 _ i => exact isSent_ex_and_con_iff.mp i
  | conExIntro2 _ i => exact isSent_all_neg_and_con_iff.mp i
  | conExElim _ i =>
    exact (QFormula.isSent_or _ _).mpr
      ⟨isSent_ex_and_con_iff.mpr i, isSent_all_neg_and_con_iff.mpr i⟩
  | cdPosRel hsB _ i =>
    rw [QFormula.isSent_or, QFormula.isSent_and, QFormula.isSent_con, and_self]
    refine ⟨hsB, ?_⟩
    rw [QFormula.isSent_iff, QFormula.freeVars_all, QFormula.noVoidQuantifiers_all] at i ⊢
    simp only [QFormula.freeVars_or, QFormula.freeVars_and, QFormula.freeVars_con,
      Finset.union_self, QFormula.noVoidQuantifiers_or, QFormula.noVoidQuantifiers_and,
      QFormula.noVoidQuantifiers_con, hsB.1, Finset.empty_union, and_self] at i
    exact ⟨i.1, i.2.1, i.2.2.2⟩

/-- Monotonicity (weakening) for `NDQFPrime`. -/
theorem NDQFPrime.mono {Γ Δ : Set (QFormula L)} {A : QFormula L}
    (h : NDQFPrime Γ A) (hsub : Γ ⊆ Δ) : NDQFPrime Δ A := .weak hsub h

end BasicProps

/-! ### 3. Deductive Equivalence of `NDQFPrime` and `NDQF` -/

section Equivalence
variable {L : Language.{u, v}}

private lemma exists_fresh_const_set [Infinite L.Constants] {Γ : Set (QFormula L)}
    (hΓ : Γ.Finite) (S : Set L.Constants) (hS : S.Finite) :
    ∃ c : L.Constants, c ∉ S ∧ ∀ G ∈ Γ, c ∉ G.consts := by
  let T := S ∪ ⋃ G ∈ Γ, G.consts
  have hT : T.Finite := hS.union (hΓ.biUnion fun G _ ↦ G.consts_finite)
  obtain ⟨c, hc⟩ := hT.infinite_compl.nonempty
  exact ⟨c, fun h ↦ hc (.inl h), fun G hG h ↦ hc (.inr (Set.mem_biUnion hG h))⟩

private lemma ndqf_conAllIntro1 [Infinite L.Constants] {x : ℕ} {B : QFormula L}
    (hs : ((B.and B.con).all x).IsSent) : NDQF {(B.and B.con).all x} (B.all x).con := by
  obtain ⟨c, hc⟩ := B.consts_finite.infinite_compl.nonempty
  have hax : NDQF {(B.and B.con).all x} ((B.and B.con).all x) := .ax (Set.mem_singleton _) hs
  have hel := NDQF.allElim c hax
  simp only [QFormula.substConst_and, QFormula.substConst_con] at hel
  have hp : NDQF {(B.and B.con).all x} (B.substConst x c).posRel :=
    QFormula.posRel_def _ ▸ ndqf_and_comm hel
  have hall : (B.all x).IsSent := isSent_all_and_con_iff.mp hs
  have hpos := NDQF.allPosRelIntro hall hc (fun G hG hm ↦
    hc (by simpa [Set.mem_singleton_iff.mp hG] using hm)) hp
  exact .andElimLeft (QFormula.posRel_def _ ▸ hpos)

private lemma ndqf_conAllIntro2 [Infinite L.Constants] {x : ℕ} {B : QFormula L}
    (hs : ((B.neg.and B.con).ex x).IsSent) : NDQF {(B.neg.and B.con).ex x} (B.all x).con := by
  obtain ⟨c, hc⟩ := B.consts_finite.infinite_compl.nonempty
  have hall : (B.all x).IsSent := isSent_ex_neg_and_con_iff.mp hs
  refine .exElim (by simpa using hc) (by simpa using hc)
    (fun G hG hm ↦ hc (by simpa [Set.mem_singleton_iff.mp hG] using hm))
    (.ax (Set.mem_singleton _) hs) ?_
  have hsub : ((B.neg.and B.con).substConst x c).IsSent := hs.substConst_of_ex c
  have hax : NDQF (insert ((B.neg.and B.con).substConst x c) {(B.neg.and B.con).ex x})
      ((B.substConst x c).neg.and (B.substConst x c).con) := .ax (Set.mem_insert _ _) hsub
  have hn : NDQF _ (B.substConst x c).negRel := QFormula.negRel_def _ ▸ ndqf_and_comm hax
  exact .andElimLeft (QFormula.negRel_def _ ▸ NDQF.allNegRelIntro c hall hn)

private lemma ndqf_conAllElim [Infinite L.Constants] {x : ℕ} {B : QFormula L}
    (hs : (B.all x).IsSent) :
    NDQF {(B.all x).con} (((B.and B.con).all x).or ((B.neg.and B.con).ex x)) := by
  obtain ⟨c, hc⟩ := B.consts_finite.infinite_compl.nonempty
  have hs1 : ((B.and B.con).all x).IsSent := isSent_all_and_con_iff.mpr hs
  have hs2 : ((B.neg.and B.con).ex x).IsSent := isSent_ex_neg_and_con_iff.mpr hs
  refine .orElim (.pemCon (.ax (Set.mem_singleton _) hs)) ?_ ?_
  · refine .orIntroLeft hs2 (.allIntro hs1 (by simpa using hc) (fun G hG hm ↦ ?_) ?_)
    · rcases Set.mem_insert_iff.mp hG with rfl | hG
      · exact hc (by simpa using hm)
      · exact hc (by simpa [Set.mem_singleton_iff.mp hG] using hm)
    · have hp : NDQF (insert (B.all x) {(B.all x).con}) (B.all x).posRel :=
        QFormula.posRel_def _ ▸ .andIntro (.ax (Set.mem_insert_of_mem _ (Set.mem_singleton _)) hs)
          (.ax (Set.mem_insert _ _) hs)
      have hel := NDQF.allPosRelElim c hp
      rw [QFormula.posRel_def] at hel
      simpa only [QFormula.substConst_and, QFormula.substConst_con] using ndqf_and_comm hel
  · have hnr : NDQF (insert (B.all x).neg {(B.all x).con}) (B.all x).negRel :=
      QFormula.negRel_def _ ▸ .andIntro (.ax (Set.mem_insert_of_mem _ (Set.mem_singleton _)) hs)
        (.ax (Set.mem_insert _ _) hs)
    refine .allNegRelElim hc (by simpa using hc) (fun G hG hm ↦ ?_) hnr ?_
    · rcases Set.mem_insert_iff.mp hG with rfl | hG
      · exact hc (by simpa using hm)
      · exact hc (by simpa [Set.mem_singleton_iff.mp hG] using hm)
    · have hsSub : (B.substConst x c).negRel.IsSent :=
        (QFormula.isSent_negRel _).mpr (hs.substConst_of_all c)
      have hax : NDQF (insert (B.substConst x c).negRel
          (insert (B.all x).neg {(B.all x).con}))
          ((B.substConst x c).con.and (B.substConst x c).neg) := by
        rw [← QFormula.negRel_def]; exact .ax (Set.mem_insert _ _) hsSub
      refine .orIntroRight hs1 (.exIntro c hs2 ?_)
      simpa only [QFormula.substConst_and, QFormula.substConst_neg, QFormula.substConst_con] using
        ndqf_and_comm hax

private lemma ndqf_conExIntro1 [Infinite L.Constants] {x : ℕ} {B : QFormula L}
    (hs : ((B.and B.con).ex x).IsSent) : NDQF {(B.and B.con).ex x} (B.ex x).con := by
  obtain ⟨c, hc⟩ := B.consts_finite.infinite_compl.nonempty
  have hex : (B.ex x).IsSent := isSent_ex_and_con_iff.mp hs
  refine .exElim (by simpa using hc) (by simpa using hc)
    (fun G hG hm ↦ hc (by simpa [Set.mem_singleton_iff.mp hG] using hm))
    (.ax (Set.mem_singleton _) hs) ?_
  have hsub : ((B.and B.con).substConst x c).IsSent := hs.substConst_of_ex c
  have hax : NDQF (insert ((B.and B.con).substConst x c) {(B.and B.con).ex x})
      ((B.substConst x c).and (B.substConst x c).con) := .ax (Set.mem_insert _ _) hsub
  have hp : NDQF _ (B.substConst x c).posRel := QFormula.posRel_def _ ▸ ndqf_and_comm hax
  exact .andElimLeft (QFormula.posRel_def _ ▸ NDQF.exPosRelIntro c hex hp)

private lemma ndqf_conExIntro2 [Infinite L.Constants] {x : ℕ} {B : QFormula L}
    (hs : ((B.neg.and B.con).all x).IsSent) : NDQF {(B.neg.and B.con).all x} (B.ex x).con := by
  obtain ⟨c, hc⟩ := B.consts_finite.infinite_compl.nonempty
  have hax : NDQF {(B.neg.and B.con).all x} ((B.neg.and B.con).all x) :=
    .ax (Set.mem_singleton _) hs
  have hel := NDQF.allElim c hax
  simp only [QFormula.substConst_and, QFormula.substConst_neg, QFormula.substConst_con] at hel
  have hn : NDQF {(B.neg.and B.con).all x} (B.substConst x c).negRel :=
    QFormula.negRel_def _ ▸ ndqf_and_comm hel
  have hex : (B.ex x).IsSent := isSent_all_neg_and_con_iff.mp hs
  have hneg := NDQF.exNegRelIntro hex hc (fun G hG hm ↦
    hc (by simpa [Set.mem_singleton_iff.mp hG] using hm)) hn
  exact .andElimLeft (QFormula.negRel_def _ ▸ hneg)

private lemma ndqf_conExElim [Infinite L.Constants] {x : ℕ} {B : QFormula L}
    (hs : (B.ex x).IsSent) :
    NDQF {(B.ex x).con} (((B.and B.con).ex x).or ((B.neg.and B.con).all x)) := by
  obtain ⟨c, hc⟩ := B.consts_finite.infinite_compl.nonempty
  have hs1 : ((B.and B.con).ex x).IsSent := isSent_ex_and_con_iff.mpr hs
  have hs2 : ((B.neg.and B.con).all x).IsSent := isSent_all_neg_and_con_iff.mpr hs
  refine .orElim (.pemCon (.ax (Set.mem_singleton _) hs)) ?_ ?_
  · have hpr : NDQF (insert (B.ex x) {(B.ex x).con}) (B.ex x).posRel :=
      QFormula.posRel_def _ ▸ .andIntro (.ax (Set.mem_insert_of_mem _ (Set.mem_singleton _)) hs)
        (.ax (Set.mem_insert _ _) hs)
    refine .exPosRelElim hc (by simpa using hc) (fun G hG hm ↦ ?_) hpr ?_
    · rcases Set.mem_insert_iff.mp hG with rfl | hG
      · exact hc (by simpa using hm)
      · exact hc (by simpa [Set.mem_singleton_iff.mp hG] using hm)
    · have hsSub : (B.substConst x c).posRel.IsSent :=
        (QFormula.isSent_posRel _).mpr (hs.substConst_of_ex c)
      have hax : NDQF (insert (B.substConst x c).posRel
          (insert (B.ex x) {(B.ex x).con}))
          ((B.substConst x c).con.and (B.substConst x c)) := by
        rw [← QFormula.posRel_def]; exact .ax (Set.mem_insert _ _) hsSub
      refine .orIntroLeft hs2 (.exIntro c hs1 ?_)
      simpa only [QFormula.substConst_and, QFormula.substConst_con] using ndqf_and_comm hax
  · refine .orIntroRight hs1 (.allIntro hs2 (by simpa using hc) (fun G hG hm ↦ ?_) ?_)
    · rcases Set.mem_insert_iff.mp hG with rfl | hG
      · exact hc (by simpa using hm)
      · exact hc (by simpa [Set.mem_singleton_iff.mp hG] using hm)
    · have hnr : NDQF (insert (B.ex x).neg {(B.ex x).con}) (B.ex x).negRel :=
        QFormula.negRel_def _ ▸ .andIntro (.ax (Set.mem_insert_of_mem _ (Set.mem_singleton _)) hs)
          (.ax (Set.mem_insert _ _) hs)
      have hel := NDQF.exNegRelElim c hnr
      rw [QFormula.negRel_def] at hel
      simpa only [QFormula.substConst_and, QFormula.substConst_neg, QFormula.substConst_con] using
        ndqf_and_comm hel

/-- Every `NDQFPrime` deduction lifts to an `NDQF` deduction when `L.Constants` is infinite. -/
theorem NDQFPrime.to_ndf [Infinite L.Constants] {Γ : Set (QFormula L)} {A : QFormula L}
    (h : NDQFPrime Γ A) : NDQF Γ A := by
  induction h with
  | ax h hs => exact .ax h hs
  | weak hsub _ ih => exact .weak hsub ih
  | andIntro _ _ i1 i2 => exact .andIntro i1 i2
  | andElimLeft _ i => exact .andElimLeft i
  | andElimRight _ i => exact .andElimRight i
  | orIntroLeft hsB _ i => exact .orIntroLeft hsB i
  | orIntroRight hsA _ i => exact .orIntroRight hsA i
  | orElim _ _ _ i1 i2 i3 => exact .orElim i1 i2 i3
  | negAndIntroLeft hsB _ i => exact .negAndIntroLeft hsB i
  | negAndIntroRight hsA _ i => exact .negAndIntroRight hsA i
  | negAndElim _ _ _ i1 i2 i3 => exact .negAndElim i1 i2 i3
  | negOrIntro _ _ i1 i2 => exact .negOrIntro i1 i2
  | negOrElimLeft _ i => exact .negOrElimLeft i
  | negOrElimRight _ i => exact .negOrElimRight i
  | dnIntro _ i => exact .dnIntro i
  | dnElim _ i => exact .dnElim i
  | expCon hsB _ _ _ i1 i2 i3 => exact .expCon hsB i1 i2 i3
  | pemCon _ i => exact .pemCon i
  | conConIntro hsA => exact .conConIntro hsA
  | conNegIntro _ i => exact .conNegIntro i
  | conNegElim _ i => exact .conNegElim i
  | conAndIntro1 _ _ _ _ i1 i2 i3 i4 =>
    exact .andElimLeft (QFormula.posRel_def _ ▸ NDQF.andPosIntro
      (QFormula.posRel_def _ ▸ NDQF.andIntro i1 i2) (QFormula.posRel_def _ ▸ NDQF.andIntro i3 i4))
  | conAndIntro2Left hsB _ _ i1 i2 =>
    exact .andElimLeft (QFormula.negRel_def _ ▸
      NDQF.andNegIntroLeft hsB (QFormula.negRel_def _ ▸ NDQF.andIntro i1 i2))
  | conAndIntro2Right hsA _ _ i1 i2 =>
    exact .andElimLeft (QFormula.negRel_def _ ▸
      NDQF.andNegIntroRight hsA (QFormula.negRel_def _ ▸ NDQF.andIntro i1 i2))
  | conAndElim1 _ _ _ i1 i2 i3 =>
    have hp : NDQF _ _ := QFormula.posRel_def _ ▸ NDQF.andIntro i1 (NDQF.andIntro i2 i3)
    exact .andIntro (.andElimLeft (QFormula.posRel_def _ ▸ NDQF.andPosElimLeft hp))
      (.andElimLeft (QFormula.posRel_def _ ▸ NDQF.andPosElimRight hp))
  | @conAndElim2 Γ₀ A B _ _ i1 i2 =>
    have hsAB := (QFormula.isSent_or _ _).mp i2.isSent
    have hsA := (QFormula.isSent_negRel A).mpr hsAB.1
    have hsB := (QFormula.isSent_negRel B).mpr hsAB.2
    refine .orElim i2 ?_ ?_
    · have hn : NDQF (insert A.neg Γ₀) (A.and B).negRel := QFormula.negRel_def _ ▸
        .andIntro (i1.mono (Set.subset_insert _ _)) (.negAndIntroLeft hsAB.2 (.ax (by simp) hsAB.1))
      exact .andNegElim hn (.orIntroLeft hsB (QFormula.negRel_def _ ▸ .ax (Set.mem_insert _ _) hsA))
        (.orIntroRight hsA (QFormula.negRel_def _ ▸ .ax (Set.mem_insert _ _) hsB))
    · have hn : NDQF (insert B.neg Γ₀) (A.and B).negRel := QFormula.negRel_def _ ▸
        .andIntro (i1.mono (Set.subset_insert _ _))
          (.negAndIntroRight hsAB.1 (.ax (by simp) hsAB.2))
      exact .andNegElim hn (.orIntroLeft hsB (QFormula.negRel_def _ ▸ .ax (Set.mem_insert _ _) hsA))
        (.orIntroRight hsA (QFormula.negRel_def _ ▸ .ax (Set.mem_insert _ _) hsB))
  | conOrIntro1 _ _ _ _ i1 i2 i3 i4 =>
    exact .andElimLeft (QFormula.negRel_def _ ▸ NDQF.orNegIntro
      (QFormula.negRel_def _ ▸ NDQF.andIntro i1 i2) (QFormula.negRel_def _ ▸ NDQF.andIntro i3 i4))
  | conOrIntro2Left hsB _ _ i1 i2 =>
    exact .andElimLeft (QFormula.posRel_def _ ▸
      NDQF.orPosIntroLeft hsB (QFormula.posRel_def _ ▸ NDQF.andIntro i1 i2))
  | conOrIntro2Right hsA _ _ i1 i2 =>
    exact .andElimLeft (QFormula.posRel_def _ ▸
      NDQF.orPosIntroRight hsA (QFormula.posRel_def _ ▸ NDQF.andIntro i1 i2))
  | conOrElim1 _ _ _ i1 i2 i3 =>
    have hn : NDQF _ _ := QFormula.negRel_def _ ▸ NDQF.andIntro i1 (NDQF.negOrIntro i2 i3)
    exact .andIntro (.andElimLeft (QFormula.negRel_def _ ▸ NDQF.orNegElimLeft hn))
      (.andElimLeft (QFormula.negRel_def _ ▸ NDQF.orNegElimRight hn))
  | @conOrElim2 Γ₀ A B _ _ i1 i2 =>
    have hsAB := (QFormula.isSent_or _ _).mp i2.isSent
    have hsA := (QFormula.isSent_posRel A).mpr hsAB.1
    have hsB := (QFormula.isSent_posRel B).mpr hsAB.2
    refine .orElim i2 ?_ ?_
    · have hp : NDQF (insert A Γ₀) (A.or B).posRel := QFormula.posRel_def _ ▸
        .andIntro (i1.mono (Set.subset_insert _ _)) (.orIntroLeft hsAB.2 (.ax (by simp) hsAB.1))
      exact .orPosElim hp (.orIntroLeft hsB (QFormula.posRel_def _ ▸ .ax (Set.mem_insert _ _) hsA))
        (.orIntroRight hsA (QFormula.posRel_def _ ▸ .ax (Set.mem_insert _ _) hsB))
    · have hp : NDQF (insert B Γ₀) (A.or B).posRel := QFormula.posRel_def _ ▸
        .andIntro (i1.mono (Set.subset_insert _ _)) (.orIntroRight hsAB.1 (.ax (by simp) hsAB.2))
      exact .orPosElim hp (.orIntroLeft hsB (QFormula.posRel_def _ ▸ .ax (Set.mem_insert _ _) hsA))
        (.orIntroRight hsA (QFormula.posRel_def _ ▸ .ax (Set.mem_insert _ _) hsB))
  | allIntro hs hcA hcΓ _ i => exact .allIntro hs hcA hcΓ i
  | allElim c _ i => exact .allElim c i
  | exIntro c hs _ i => exact .exIntro c hs i
  | exElim hcA hcC hcΓ _ _ i1 i2 => exact .exElim hcA hcC hcΓ i1 i2
  | negAllIntro c hs _ i => exact .negAllIntro c hs i
  | negAllElim hcA hcC hcΓ _ _ i1 i2 => exact .negAllElim hcA hcC hcΓ i1 i2
  | negExIntro hs hcA hcΓ _ i => exact .negExIntro hs hcA hcΓ i
  | negExElim c _ i => exact .negExElim c i
  | cd hsB _ i => exact .cd hsB i
  | conAllIntro1 _ i =>
    exact (ndqf_conAllIntro1 i.isSent).cut fun _ hm _ ↦ (Set.mem_singleton_iff.mp hm) ▸ i
  | conAllIntro2 _ i =>
    exact (ndqf_conAllIntro2 i.isSent).cut fun _ hm _ ↦ (Set.mem_singleton_iff.mp hm) ▸ i
  | conAllElim _ i =>
    exact (ndqf_conAllElim i.isSent).cut fun _ hm _ ↦ (Set.mem_singleton_iff.mp hm) ▸ i
  | conExIntro1 _ i =>
    exact (ndqf_conExIntro1 i.isSent).cut fun _ hm _ ↦ (Set.mem_singleton_iff.mp hm) ▸ i
  | conExIntro2 _ i =>
    exact (ndqf_conExIntro2 i.isSent).cut fun _ hm _ ↦ (Set.mem_singleton_iff.mp hm) ▸ i
  | conExElim _ i =>
    exact (ndqf_conExElim i.isSent).cut fun _ hm _ ↦ (Set.mem_singleton_iff.mp hm) ▸ i
  | cdPosRel hsB _ i => exact .cdPosRel hsB i

private lemma ndqfPrime_and_comm {Γ : Set (QFormula L)} {A B : QFormula L}
    (h : NDQFPrime Γ (A.and B)) : NDQFPrime Γ (B.and A) :=
  .andIntro (.andElimRight h) (.andElimLeft h)

private lemma ndqfPrime_ex_and_swap [Infinite L.Constants] {Γ : Set (QFormula L)}
    (hΓ : Γ.Finite) {x : ℕ} {A B : QFormula L} (h : NDQFPrime Γ ((A.and B).ex x)) :
    NDQFPrime Γ ((B.and A).ex x) := by
  obtain ⟨d, hdS, hdΓ⟩ := exists_fresh_const_set hΓ (A.consts ∪ B.consts)
    (A.consts_finite.union B.consts_finite)
  have hsent := h.isSent
  have hs' : ((B.and A).ex x).IsSent := by
    rw [QFormula.isSent_iff, QFormula.freeVars_ex, QFormula.noVoidQuantifiers_ex] at hsent ⊢
    simp only [QFormula.freeVars_and, QFormula.noVoidQuantifiers_and, Finset.union_comm,
      and_comm] at hsent ⊢
    exact hsent
  refine .exElim (A := A.and B) (by simpa using hdS)
    (by simpa [or_comm] using hdS) hdΓ h ?_
  have hax : NDQFPrime (insert ((A.and B).substConst x d) Γ) ((A.and B).substConst x d) :=
    .ax (Set.mem_insert _ _) (hsent.substConst_of_ex d)
  simp only [QFormula.substConst_and] at hax
  exact .exIntro d hs' (by simpa only [QFormula.substConst_and] using ndqfPrime_and_comm hax)

private lemma ndqfPrime_allPosRelElim [Infinite L.Constants] {Γ : Set (QFormula L)}
    (hΓ : Γ.Finite) {x : ℕ} {A : QFormula L} (c : L.Constants)
    (h : NDQFPrime Γ (A.all x).posRel) : NDQFPrime Γ (A.substConst x c).posRel := by
  have hcon := NDQFPrime.conAllElim (.andElimLeft (QFormula.posRel_def _ ▸ h))
  refine .orElim hcon ?_ ?_
  · have hax : NDQFPrime (insert ((A.and A.con).all x) Γ) ((A.and A.con).all x) :=
      .ax (Set.mem_insert _ _) (isSent_all_and_con_iff.mpr ((QFormula.isSent_posRel _).mp h.isSent))
    have hel := NDQFPrime.allElim c hax
    rw [QFormula.posRel_def]
    simpa only [QFormula.substConst_and, QFormula.substConst_con] using ndqfPrime_and_comm hel
  · obtain ⟨d, hdS, hdΓ⟩ := exists_fresh_const_set hΓ (A.consts ∪ (A.substConst x c).consts)
      (A.consts_finite.union (A.substConst x c).consts_finite)
    have hsn := isSent_ex_neg_and_con_iff.mpr ((QFormula.isSent_posRel _).mp h.isSent)
    have hsub : ((A.neg.and A.con).substConst x d).IsSent := hsn.substConst_of_ex d
    have hax : NDQFPrime (insert ((A.neg.and A.con).ex x) Γ) ((A.neg.and A.con).ex x) :=
      .ax (Set.mem_insert _ _) hsn
    refine .exElim (by simpa using fun hm ↦ hdS (.inl hm))
      (by simpa [QFormula.consts_posRel] using fun hm ↦ hdS (.inr hm)) (fun G hG hm ↦ ?_) hax ?_
    · rcases Set.mem_insert_iff.mp hG with rfl | hG
      · exact hdS (.inl (by simpa using hm))
      · exact hdΓ G hG hm
    · have h1 : NDQFPrime (insert ((A.neg.and A.con).substConst x d)
          (insert ((A.neg.and A.con).ex x) Γ)) ((A.neg.and A.con).substConst x d) :=
        .ax (Set.mem_insert _ _) hsub
      simp only [QFormula.substConst_and, QFormula.substConst_neg, QFormula.substConst_con] at h1
      have hall0 : NDQFPrime Γ (A.all x) := .andElimRight (QFormula.posRel_def _ ▸ h)
      have hall : NDQFPrime (insert ((A.substConst x d).neg.and (A.substConst x d).con)
          (insert ((A.neg.and A.con).ex x) Γ)) (A.all x) :=
        (hall0.mono (Set.subset_insert _ _)).mono (Set.subset_insert _ _)
      have hsC : (A.substConst x c).posRel.IsSent :=
        (QFormula.isSent_posRel _).mpr
          (((QFormula.isSent_posRel _).mp h.isSent).substConst_of_all c)
      exact .expCon hsC (.andElimRight h1) (.allElim d hall) (.andElimLeft h1)

private lemma ndqfPrime_exNegRelElim [Infinite L.Constants] {Γ : Set (QFormula L)}
    (hΓ : Γ.Finite) {x : ℕ} {A : QFormula L} (c : L.Constants)
    (h : NDQFPrime Γ (A.ex x).negRel) : NDQFPrime Γ (A.substConst x c).negRel := by
  have hcon := NDQFPrime.conExElim (.andElimLeft (QFormula.negRel_def _ ▸ h))
  refine .orElim hcon ?_ ?_
  · obtain ⟨d, hdS, hdΓ⟩ := exists_fresh_const_set hΓ (A.consts ∪ (A.substConst x c).consts)
      (A.consts_finite.union (A.substConst x c).consts_finite)
    have hsp := isSent_ex_and_con_iff.mpr ((QFormula.isSent_negRel _).mp h.isSent)
    have hsub : ((A.and A.con).substConst x d).IsSent := hsp.substConst_of_ex d
    have hax : NDQFPrime (insert ((A.and A.con).ex x) Γ) ((A.and A.con).ex x) :=
      .ax (Set.mem_insert _ _) hsp
    refine .exElim (by simpa using fun hm ↦ hdS (.inl hm))
      (by simpa [QFormula.consts_negRel] using fun hm ↦ hdS (.inr hm)) (fun G hG hm ↦ ?_) hax ?_
    · rcases Set.mem_insert_iff.mp hG with rfl | hG
      · exact hdS (.inl (by simpa using hm))
      · exact hdΓ G hG hm
    · have h1 : NDQFPrime (insert ((A.and A.con).substConst x d)
          (insert ((A.and A.con).ex x) Γ)) ((A.and A.con).substConst x d) :=
        .ax (Set.mem_insert _ _) hsub
      simp only [QFormula.substConst_and, QFormula.substConst_con] at h1
      have hnex0 : NDQFPrime Γ (A.ex x).neg := .andElimRight (QFormula.negRel_def _ ▸ h)
      have hnex : NDQFPrime (insert ((A.substConst x d).and (A.substConst x d).con)
          (insert ((A.and A.con).ex x) Γ)) (A.ex x).neg :=
        (hnex0.mono (Set.subset_insert _ _)).mono (Set.subset_insert _ _)
      have hsC : (A.substConst x c).negRel.IsSent :=
        (QFormula.isSent_negRel _).mpr (((QFormula.isSent_negRel _).mp h.isSent).substConst_of_ex c)
      exact .expCon hsC (.andElimRight h1) (.andElimLeft h1) (.negExElim d hnex)
  · have hax : NDQFPrime (insert ((A.neg.and A.con).all x) Γ) ((A.neg.and A.con).all x) :=
      .ax (Set.mem_insert _ _)
        (isSent_all_neg_and_con_iff.mpr ((QFormula.isSent_negRel _).mp h.isSent))
    have hel := NDQFPrime.allElim c hax
    rw [QFormula.negRel_def]
    simpa only [QFormula.substConst_and, QFormula.substConst_neg, QFormula.substConst_con] using
      ndqfPrime_and_comm hel

private lemma ndqfPrime_exPosRelElim [Infinite L.Constants] {Γ : Set (QFormula L)}
    (hΓ : Γ.Finite) {x : ℕ} {A C : QFormula L} {c : L.Constants}
    (hcA : c ∉ A.consts) (hcC : c ∉ C.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts)
    (h1 : NDQFPrime Γ (A.ex x).posRel)
    (h2 : NDQFPrime (insert (A.substConst x c).posRel Γ) C) : NDQFPrime Γ C := by
  have hsA : (A.ex x).IsSent := (QFormula.isSent_posRel _).mp h1.isSent
  have hcon := NDQFPrime.conExElim (.andElimLeft (QFormula.posRel_def _ ▸ h1))
  refine .orElim hcon ?_ ?_
  · have hswap := ndqfPrime_ex_and_swap (hΓ.insert _)
      (.ax (Set.mem_insert _ _) (isSent_ex_and_con_iff.mpr hsA))
    refine .exElim (by simpa using hcA) hcC (fun G hG hm ↦ ?_) hswap ?_
    · rcases Set.mem_insert_iff.mp hG with rfl | hG
      · exact hcA (by simpa using hm)
      · exact hcΓ G hG hm
    · exact h2.mono (Set.insert_subset_insert (Set.subset_insert _ _))
  · obtain ⟨d, hdS, hdΓ⟩ := exists_fresh_const_set hΓ (A.consts ∪ C.consts)
      (A.consts_finite.union C.consts_finite)
    have hsn := isSent_all_neg_and_con_iff.mpr hsA
    have hex : NDQFPrime (insert ((A.neg.and A.con).all x) Γ) (A.ex x) :=
      (QFormula.posRel_def _ ▸ h1).andElimRight.mono (Set.subset_insert _ _)
    refine .exElim (fun hm ↦ hdS (.inl hm)) (fun hm ↦ hdS (.inr hm)) (fun G hG hm ↦ ?_) hex ?_
    · rcases Set.mem_insert_iff.mp hG with rfl | hG
      · exact hdS (.inl (by simpa using hm))
      · exact hdΓ G hG hm
    · have hax : NDQFPrime (insert (A.substConst x d)
          (insert ((A.neg.and A.con).all x) Γ)) (A.substConst x d) :=
        .ax (Set.mem_insert _ _) (hsA.substConst_of_ex d)
      have hall : NDQFPrime (insert (A.substConst x d)
          (insert ((A.neg.and A.con).all x) Γ)) ((A.neg.and A.con).all x) :=
        .ax (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) hsn
      have hel := NDQFPrime.allElim d hall
      simp only [QFormula.substConst_and, QFormula.substConst_neg, QFormula.substConst_con] at hel
      exact .expCon h2.isSent (.andElimRight hel) hax (.andElimLeft hel)

private lemma ndqfPrime_allNegRelElim [Infinite L.Constants] {Γ : Set (QFormula L)}
    (hΓ : Γ.Finite) {x : ℕ} {A C : QFormula L} {c : L.Constants}
    (hcA : c ∉ A.consts) (hcC : c ∉ C.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts)
    (h1 : NDQFPrime Γ (A.all x).negRel)
    (h2 : NDQFPrime (insert (A.substConst x c).negRel Γ) C) : NDQFPrime Γ C := by
  have hsA : (A.all x).IsSent := (QFormula.isSent_negRel _).mp h1.isSent
  have hcon := NDQFPrime.conAllElim (.andElimLeft (QFormula.negRel_def _ ▸ h1))
  refine .orElim hcon ?_ ?_
  · obtain ⟨d, hdS, hdΓ⟩ := exists_fresh_const_set hΓ (A.consts ∪ C.consts)
      (A.consts_finite.union C.consts_finite)
    have hsp := isSent_all_and_con_iff.mpr hsA
    have hnall : NDQFPrime (insert ((A.and A.con).all x) Γ) (A.all x).neg :=
      (QFormula.negRel_def _ ▸ h1).andElimRight.mono (Set.subset_insert _ _)
    refine .negAllElim (fun hm ↦ hdS (.inl hm)) (fun hm ↦ hdS (.inr hm)) (fun G hG hm ↦ ?_)
        hnall ?_
    · rcases Set.mem_insert_iff.mp hG with rfl | hG
      · exact hdS (.inl (by simpa using hm))
      · exact hdΓ G hG hm
    · have hax : NDQFPrime (insert (A.substConst x d).neg
          (insert ((A.and A.con).all x) Γ)) (A.substConst x d).neg :=
        .ax (Set.mem_insert _ _) ((QFormula.isSent_neg _).mpr (hsA.substConst_of_all d))
      have hall : NDQFPrime (insert (A.substConst x d).neg
          (insert ((A.and A.con).all x) Γ)) ((A.and A.con).all x) :=
        .ax (Set.mem_insert_of_mem _ (Set.mem_insert _ _)) hsp
      have hel := NDQFPrime.allElim d hall
      simp only [QFormula.substConst_and, QFormula.substConst_con] at hel
      exact .expCon h2.isSent (.andElimRight hel) (.andElimLeft hel) hax
  · have hswap := ndqfPrime_ex_and_swap (hΓ.insert _)
      (.ax (Set.mem_insert _ _) (isSent_ex_neg_and_con_iff.mpr hsA))
    refine .exElim (by simpa using hcA) hcC (fun G hG hm ↦ ?_) hswap ?_
    · rcases Set.mem_insert_iff.mp hG with rfl | hG
      · exact hcA (by simpa using hm)
      · exact hcΓ G hG hm
    · exact h2.mono (Set.insert_subset_insert (Set.subset_insert _ _))

private lemma to_ndfPrime_finite [Infinite L.Constants] {Γ : Set (QFormula L)} {A : QFormula L}
    (h : NDQF Γ A) : Γ.Finite → NDQFPrime Γ A := by
  induction h with
  | ax h hs => intro _; exact .ax h hs
  | weak hsub _ ih => intro hΓ; exact .weak hsub (ih (hΓ.subset hsub))
  | andIntro _ _ i1 i2 => intro hΓ; exact .andIntro (i1 hΓ) (i2 hΓ)
  | andElimLeft _ i => intro hΓ; exact .andElimLeft (i hΓ)
  | andElimRight _ i => intro hΓ; exact .andElimRight (i hΓ)
  | orIntroLeft hsB _ i => intro hΓ; exact .orIntroLeft hsB (i hΓ)
  | orIntroRight hsA _ i => intro hΓ; exact .orIntroRight hsA (i hΓ)
  | orElim _ _ _ i1 i2 i3 =>
    intro hΓ; exact .orElim (i1 hΓ) (i2 (hΓ.insert _)) (i3 (hΓ.insert _))
  | negAndIntroLeft hsB _ i => intro hΓ; exact .negAndIntroLeft hsB (i hΓ)
  | negAndIntroRight hsA _ i => intro hΓ; exact .negAndIntroRight hsA (i hΓ)
  | negAndElim _ _ _ i1 i2 i3 =>
    intro hΓ; exact .negAndElim (i1 hΓ) (i2 (hΓ.insert _)) (i3 (hΓ.insert _))
  | negOrIntro _ _ i1 i2 => intro hΓ; exact .negOrIntro (i1 hΓ) (i2 hΓ)
  | negOrElimLeft _ i => intro hΓ; exact .negOrElimLeft (i hΓ)
  | negOrElimRight _ i => intro hΓ; exact .negOrElimRight (i hΓ)
  | dnIntro _ i => intro hΓ; exact .dnIntro (i hΓ)
  | dnElim _ i => intro hΓ; exact .dnElim (i hΓ)
  | expCon hsB _ _ _ i1 i2 i3 => intro hΓ; exact .expCon hsB (i1 hΓ) (i2 hΓ) (i3 hΓ)
  | pemCon _ i => intro hΓ; exact .pemCon (i hΓ)
  | conConIntro hsA => intro _; exact .conConIntro hsA
  | conNegIntro _ i => intro hΓ; exact .conNegIntro (i hΓ)
  | conNegElim _ i => intro hΓ; exact .conNegElim (i hΓ)
  | andPosIntro _ _ i1 i2 =>
    intro hΓ; have p1 := i1 hΓ; have p2 := i2 hΓ; rw [QFormula.posRel_def] at p1 p2 ⊢
    exact .andIntro (.conAndIntro1 (.andElimLeft p1) (.andElimRight p1)
      (.andElimLeft p2) (.andElimRight p2)) (.andIntro (.andElimRight p1) (.andElimRight p2))
  | andNegIntroLeft hsB _ i =>
    intro hΓ; have p := i hΓ; rw [QFormula.negRel_def] at p ⊢
    exact .andIntro (.conAndIntro2Left hsB (.andElimLeft p) (.andElimRight p))
      (.negAndIntroLeft hsB (.andElimRight p))
  | andNegIntroRight hsA _ i =>
    intro hΓ; have p := i hΓ; rw [QFormula.negRel_def] at p ⊢
    exact .andIntro (.conAndIntro2Right hsA (.andElimLeft p) (.andElimRight p))
      (.negAndIntroRight hsA (.andElimRight p))
  | orPosIntroLeft hsB _ i =>
    intro hΓ; have p := i hΓ; rw [QFormula.posRel_def] at p ⊢
    exact .andIntro (.conOrIntro2Left hsB (.andElimLeft p) (.andElimRight p))
      (.orIntroLeft hsB (.andElimRight p))
  | orPosIntroRight hsA _ i =>
    intro hΓ; have p := i hΓ; rw [QFormula.posRel_def] at p ⊢
    exact .andIntro (.conOrIntro2Right hsA (.andElimLeft p) (.andElimRight p))
      (.orIntroRight hsA (.andElimRight p))
  | orNegIntro _ _ i1 i2 =>
    intro hΓ; have p1 := i1 hΓ; have p2 := i2 hΓ; rw [QFormula.negRel_def] at p1 p2 ⊢
    exact .andIntro (.conOrIntro1 (.andElimLeft p1) (.andElimRight p1)
      (.andElimLeft p2) (.andElimRight p2)) (.negOrIntro (.andElimRight p1) (.andElimRight p2))
  | andPosElimLeft _ i =>
    intro hΓ; have p := i hΓ; rw [QFormula.posRel_def] at p ⊢; have h1 := NDQFPrime.andElimRight p
    exact .andIntro
      (.andElimLeft (.conAndElim1 (.andElimLeft p) (.andElimLeft h1) (.andElimRight h1)))
      (.andElimLeft h1)
  | andPosElimRight _ i =>
    intro hΓ; have p := i hΓ; rw [QFormula.posRel_def] at p ⊢; have h1 := NDQFPrime.andElimRight p
    exact .andIntro
      (.andElimRight (.conAndElim1 (.andElimLeft p) (.andElimLeft h1) (.andElimRight h1)))
      (.andElimRight h1)
  | @andNegElim Γ₀ A₀ B₀ _ _ _ _ i1 i2 i3 =>
    intro hΓ; have p1 := i1 hΓ; rw [QFormula.negRel_def] at p1
    have hsAB := (QFormula.isSent_and _ _).mp ((QFormula.isSent_neg _).mp
      (NDQFPrime.andElimRight p1).isSent)
    have hdn : NDQFPrime Γ₀ (A₀.neg.or B₀.neg) := .negAndElim (.andElimRight p1)
      (.orIntroLeft hsAB.2 (.ax (Set.mem_insert _ _) hsAB.1))
      (.orIntroRight hsAB.1 (.ax (Set.mem_insert _ _) hsAB.2))
    exact .orElim (.conAndElim2 (.andElimLeft p1) hdn) (i2 (hΓ.insert _)) (i3 (hΓ.insert _))
  | orPosElim _ _ _ i1 i2 i3 =>
    intro hΓ; have p1 := i1 hΓ; rw [QFormula.posRel_def] at p1
    exact .orElim (.conOrElim2 (.andElimLeft p1) (.andElimRight p1))
      (i2 (hΓ.insert _)) (i3 (hΓ.insert _))
  | orNegElimLeft _ i =>
    intro hΓ; have p := i hΓ; rw [QFormula.negRel_def] at p ⊢; have h1 := NDQFPrime.andElimRight p
    exact .andIntro (.andElimLeft (.conOrElim1 (.andElimLeft p)
      (.negOrElimLeft h1) (.negOrElimRight h1))) (.negOrElimLeft h1)
  | orNegElimRight _ i =>
    intro hΓ; have p := i hΓ; rw [QFormula.negRel_def] at p ⊢; have h1 := NDQFPrime.andElimRight p
    exact .andIntro (.andElimRight (.conOrElim1 (.andElimLeft p)
      (.negOrElimLeft h1) (.negOrElimRight h1))) (.negOrElimRight h1)
  | allIntro hs hcA hcΓ _ i => intro hΓ; exact .allIntro hs hcA hcΓ (i hΓ)
  | allElim c _ i => intro hΓ; exact .allElim c (i hΓ)
  | exIntro c hs _ i => intro hΓ; exact .exIntro c hs (i hΓ)
  | exElim hcA hcC hcΓ _ _ i1 i2 =>
    intro hΓ; exact .exElim hcA hcC hcΓ (i1 hΓ) (i2 (hΓ.insert _))
  | negAllIntro c hs _ i => intro hΓ; exact .negAllIntro c hs (i hΓ)
  | negAllElim hcA hcC hcΓ _ _ i1 i2 =>
    intro hΓ; exact .negAllElim hcA hcC hcΓ (i1 hΓ) (i2 (hΓ.insert _))
  | negExIntro hs hcA hcΓ _ i => intro hΓ; exact .negExIntro hs hcA hcΓ (i hΓ)
  | negExElim c _ i => intro hΓ; exact .negExElim c (i hΓ)
  | cd hsB _ i => intro hΓ; exact .cd hsB (i hΓ)
  | @allPosRelIntro Γ₀ x A c hs hcA hcΓ _ i =>
    intro hΓ; have p := i hΓ
    have h1 : NDQFPrime Γ₀ ((A.and A.con).substConst x c) := by
      simpa only [QFormula.substConst_and, QFormula.substConst_con] using
        ndqfPrime_and_comm (QFormula.posRel_def _ ▸ p)
    exact .andIntro (.conAllIntro1 (.allIntro (isSent_all_and_con_iff.mpr hs)
      (by simpa using hcA) hcΓ h1))
      (.allIntro hs hcA hcΓ (.andElimRight (QFormula.posRel_def _ ▸ p)))
  | allPosRelElim c _ i => intro hΓ; exact ndqfPrime_allPosRelElim hΓ c (i hΓ)
  | @exPosRelIntro Γ₀ x A c hs _ i =>
    intro hΓ; have p := i hΓ
    have h1 : NDQFPrime Γ₀ ((A.and A.con).substConst x c) := by
      simpa only [QFormula.substConst_and, QFormula.substConst_con] using
        ndqfPrime_and_comm (QFormula.posRel_def _ ▸ p)
    exact .andIntro (.conExIntro1 (.exIntro c (isSent_ex_and_con_iff.mpr hs) h1))
      (.exIntro c hs (.andElimRight (QFormula.posRel_def _ ▸ p)))
  | exPosRelElim hcA hcC hcΓ _ _ i1 i2 =>
    intro hΓ; exact ndqfPrime_exPosRelElim hΓ hcA hcC hcΓ (i1 hΓ) (i2 (hΓ.insert _))
  | @allNegRelIntro Γ₀ x A c hs _ i =>
    intro hΓ; have p := i hΓ
    have h1 : NDQFPrime Γ₀ ((A.neg.and A.con).substConst x c) := by
      simpa only [QFormula.substConst_and, QFormula.substConst_neg, QFormula.substConst_con] using
        ndqfPrime_and_comm (QFormula.negRel_def _ ▸ p)
    exact .andIntro (.conAllIntro2 (.exIntro c (isSent_ex_neg_and_con_iff.mpr hs) h1))
      (.negAllIntro c hs (.andElimRight (QFormula.negRel_def _ ▸ p)))
  | allNegRelElim hcA hcC hcΓ _ _ i1 i2 =>
    intro hΓ; exact ndqfPrime_allNegRelElim hΓ hcA hcC hcΓ (i1 hΓ) (i2 (hΓ.insert _))
  | @exNegRelIntro Γ₀ x A c hs hcA hcΓ _ i =>
    intro hΓ; have p := i hΓ
    have h1 : NDQFPrime Γ₀ ((A.neg.and A.con).substConst x c) := by
      simpa only [QFormula.substConst_and, QFormula.substConst_neg, QFormula.substConst_con] using
        ndqfPrime_and_comm (QFormula.negRel_def _ ▸ p)
    exact .andIntro (.conExIntro2 (.allIntro (isSent_all_neg_and_con_iff.mpr hs)
      (by simpa using hcA) hcΓ h1))
      (.negExIntro hs hcA hcΓ (.andElimRight (QFormula.negRel_def _ ▸ p)))
  | exNegRelElim c _ i => intro hΓ; exact ndqfPrime_exNegRelElim hΓ c (i hΓ)
  | cdPosRel hsB _ i => intro hΓ; exact .cdPosRel hsB (i hΓ)

/-- Every `NDQF` deduction lifts to an `NDQFPrime` deduction when `L.Constants` is infinite. -/
theorem NDQF.to_ndfPrime [Infinite L.Constants] {Γ : Set (QFormula L)} {A : QFormula L}
    (h : NDQF Γ A) : NDQFPrime Γ A := by
  rcases NDQF.iff_exists_finite_subset.mp h with ⟨Δ, hsub, hfin, hΔ⟩
  exact (to_ndfPrime_finite hΔ hfin).mono hsub

/-- Equivalence of `NDQFPrime` and `NDQF` when `L.Constants` is infinite. -/
theorem ndqfPrime_iff_ndqf [Infinite L.Constants] {Γ : Set (QFormula L)} {A : QFormula L} :
    NDQFPrime Γ A ↔ NDQF Γ A :=
  ⟨NDQFPrime.to_ndf, NDQF.to_ndfPrime⟩

end Equivalence
end
end Papers.arxiv_2604_18526
