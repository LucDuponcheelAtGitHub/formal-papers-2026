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
public import Papers.arxiv_2604_18526.FirstOrderDeduction
public import Papers.arxiv_2604_18526.Propositional

/-!
# Counterexamples to Compiled-Source Discrepancies in `arXiv:2604.18526v1`

This module formalizes compiling counterexamples on genuine carriers for three statement
discrepancies in `QLETF+.tex` (`arXiv:2604.18526v1`):

1. **Definition 4.1 (`QLETF+.tex`, line 1668)**: the paper prints the freshness side
   condition placing `c` outside `A`, `C`, and undischarged assumptions on unary $I\forall F$
   instead of binary $E\forall F$. We define `NDQFPaperDef41`, derive $(P(c_0))^F$ from
   $(\forall x_0\, P(x_0))^F$ (`errata_def41_derivable`), and refute six-valued soundness
   (`not_sound_ndqfPaperDef41`) via `errataStruct1`.
2. **Proposition 4.2 (`QLETF+.tex`, lines 1739–1744)**: the paper defines $ND'_{QF}$
   by adding the eight quantifier rules, six $\circ$-quantifier rules, and $CD^\circ$ to $ND'_F$,
   omitting unrestricted $CD$. We define `NDQFPrimeNoCD` without `cd`, derive
   $\forall x_0 (q \lor P(x_0)) \vdash q \lor \forall x_0 P(x_0)$ in `NDQF` (`ndqf_cd_instance`),
   and refute it in `NDQFPrimeNoCD` via a two-world variable-domain Kripke model
   (`not_ndqfPrimeNoCD_cd_instance`, `exists_ndqf_not_ndqfPrimeNoCD`).
3. **Proposition 3.1 (`QLETF+.tex`, lines 795–838)**: the paper defines $ND'_F$
   by adding only the ten binary $\circ$-propagation rules to $LET_F^-$ (Definition 2.1), omitting
   the three unary $\circ$-rules $I\circ\circ$, $I\circ\neg$, and $E\circ\neg$ of Definition 2.2
   (line 352). We define `NDFPrimePaperProp31` without those three unary rules and prove it is
   strictly weaker than `NDF`: nothing is derivable from `∅` (`not_ndfPrimePaperProp31_empty`),
   and a four-coordinate valuation separates both `conNegIntro`
   (`not_ndfPrimePaperProp31_con_to_con_neg`, `exists_ndf_not_ndfPrimePaperProp31`) and
   `conNegElim` (`not_ndfPrimePaperProp31_con_neg_to_con`) on nonempty singleton premises.

## Main declarations

- `NDQFPaperDef41`, `errataLang1`, `errata_def41_derivable`, `errataStruct1`,
  `errataStruct1_models_premise`, `errataStruct1_not_models_concl`, `not_sound_ndqfPaperDef41`.
- `NDQFPrimeNoCD`, `errataLang2`, `qSent`, `pForm`, `ndqf_cd_instance`,
  `not_ndqfPrimeNoCD_cd_instance`, `exists_ndqf_not_ndqfPrimeNoCD`.
- `NDFPrimePaperProp31`, `not_ndfPrimePaperProp31_empty`, `not_ndfPrimePaperProp31_con_to_con_neg`,
  `not_ndfPrimePaperProp31_con_neg_to_con`, `exists_ndf_not_ndfPrimePaperProp31`.
-/

universe u v

namespace Papers.arxiv_2604_18526

open FirstOrder

public section

/-! ### 1. Erratum 1: Freshness Condition on $I\forall F$ vs. $E\forall F$ (Definition 4.1) -/

/-- Literal formalization of the printed natural deduction system $ND_{QF}$ from Definition 4.1
(`QLETF+.tex`, line 1668), placing the freshness side condition on unary `allNegRelIntro`
($I\forall F$) while leaving binary `allNegRelElim` ($E\forall F$) unrestricted. -/
inductive NDQFPaperDef41 {L : Language.{u, v}} : Set (QFormula L) → QFormula L → Prop
  | ax {Γ : Set (QFormula L)} {A : QFormula L} (h : A ∈ Γ) (hs : A.IsSent) : NDQFPaperDef41 Γ A
  | weak {Γ Δ : Set (QFormula L)} {A : QFormula L} (hsub : Γ ⊆ Δ) (h : NDQFPaperDef41 Γ A) :
      NDQFPaperDef41 Δ A
  | andIntro {Γ : Set (QFormula L)} {A B : QFormula L} :
      NDQFPaperDef41 Γ A → NDQFPaperDef41 Γ B → NDQFPaperDef41 Γ (A.and B)
  | andElimLeft {Γ : Set (QFormula L)} {A B : QFormula L} :
      NDQFPaperDef41 Γ (A.and B) → NDQFPaperDef41 Γ A
  | andElimRight {Γ : Set (QFormula L)} {A B : QFormula L} :
      NDQFPaperDef41 Γ (A.and B) → NDQFPaperDef41 Γ B
  | orIntroLeft {Γ : Set (QFormula L)} {A B : QFormula L} (hsB : B.IsSent) :
      NDQFPaperDef41 Γ A → NDQFPaperDef41 Γ (A.or B)
  | orIntroRight {Γ : Set (QFormula L)} {A B : QFormula L} (hsA : A.IsSent) :
      NDQFPaperDef41 Γ B → NDQFPaperDef41 Γ (A.or B)
  | orElim {Γ : Set (QFormula L)} {A B C : QFormula L} : NDQFPaperDef41 Γ (A.or B) →
      NDQFPaperDef41 (insert A Γ) C → NDQFPaperDef41 (insert B Γ) C → NDQFPaperDef41 Γ C
  | negAndIntroLeft {Γ : Set (QFormula L)} {A B : QFormula L} (hsB : B.IsSent) :
      NDQFPaperDef41 Γ A.neg → NDQFPaperDef41 Γ (A.and B).neg
  | negAndIntroRight {Γ : Set (QFormula L)} {A B : QFormula L} (hsA : A.IsSent) :
      NDQFPaperDef41 Γ B.neg → NDQFPaperDef41 Γ (A.and B).neg
  | negAndElim {Γ : Set (QFormula L)} {A B C : QFormula L} : NDQFPaperDef41 Γ (A.and B).neg →
      NDQFPaperDef41 (insert A.neg Γ) C →
      NDQFPaperDef41 (insert B.neg Γ) C → NDQFPaperDef41 Γ C
  | negOrIntro {Γ : Set (QFormula L)} {A B : QFormula L} :
      NDQFPaperDef41 Γ A.neg → NDQFPaperDef41 Γ B.neg → NDQFPaperDef41 Γ (A.or B).neg
  | negOrElimLeft {Γ : Set (QFormula L)} {A B : QFormula L} :
      NDQFPaperDef41 Γ (A.or B).neg → NDQFPaperDef41 Γ A.neg
  | negOrElimRight {Γ : Set (QFormula L)} {A B : QFormula L} :
      NDQFPaperDef41 Γ (A.or B).neg → NDQFPaperDef41 Γ B.neg
  | dnIntro {Γ : Set (QFormula L)} {A : QFormula L} :
      NDQFPaperDef41 Γ A → NDQFPaperDef41 Γ A.neg.neg
  | dnElim {Γ : Set (QFormula L)} {A : QFormula L} : NDQFPaperDef41 Γ A.neg.neg → NDQFPaperDef41 Γ A
  | expCon {Γ : Set (QFormula L)} {A B : QFormula L} (hsB : B.IsSent) :
      NDQFPaperDef41 Γ A.con → NDQFPaperDef41 Γ A → NDQFPaperDef41 Γ A.neg → NDQFPaperDef41 Γ B
  | pemCon {Γ : Set (QFormula L)} {A : QFormula L} :
      NDQFPaperDef41 Γ A.con → NDQFPaperDef41 Γ (A.or A.neg)
  | conConIntro {Γ : Set (QFormula L)} {A : QFormula L} (hsA : A.IsSent) :
      NDQFPaperDef41 Γ A.con.con
  | conNegIntro {Γ : Set (QFormula L)} {A : QFormula L} :
      NDQFPaperDef41 Γ A.con → NDQFPaperDef41 Γ A.neg.con
  | conNegElim {Γ : Set (QFormula L)} {A : QFormula L} :
      NDQFPaperDef41 Γ A.neg.con → NDQFPaperDef41 Γ A.con
  | andPosIntro {Γ : Set (QFormula L)} {A B : QFormula L} :
      NDQFPaperDef41 Γ A.posRel → NDQFPaperDef41 Γ B.posRel → NDQFPaperDef41 Γ (A.and B).posRel
  | andNegIntroLeft {Γ : Set (QFormula L)} {A B : QFormula L} (hsB : B.IsSent) :
      NDQFPaperDef41 Γ A.negRel → NDQFPaperDef41 Γ (A.and B).negRel
  | andNegIntroRight {Γ : Set (QFormula L)} {A B : QFormula L} (hsA : A.IsSent) :
      NDQFPaperDef41 Γ B.negRel → NDQFPaperDef41 Γ (A.and B).negRel
  | orPosIntroLeft {Γ : Set (QFormula L)} {A B : QFormula L} (hsB : B.IsSent) :
      NDQFPaperDef41 Γ A.posRel → NDQFPaperDef41 Γ (A.or B).posRel
  | orPosIntroRight {Γ : Set (QFormula L)} {A B : QFormula L} (hsA : A.IsSent) :
      NDQFPaperDef41 Γ B.posRel → NDQFPaperDef41 Γ (A.or B).posRel
  | orNegIntro {Γ : Set (QFormula L)} {A B : QFormula L} :
      NDQFPaperDef41 Γ A.negRel → NDQFPaperDef41 Γ B.negRel → NDQFPaperDef41 Γ (A.or B).negRel
  | andPosElimLeft {Γ : Set (QFormula L)} {A B : QFormula L} :
      NDQFPaperDef41 Γ (A.and B).posRel → NDQFPaperDef41 Γ A.posRel
  | andPosElimRight {Γ : Set (QFormula L)} {A B : QFormula L} :
      NDQFPaperDef41 Γ (A.and B).posRel → NDQFPaperDef41 Γ B.posRel
  | andNegElim {Γ : Set (QFormula L)} {A B C : QFormula L} : NDQFPaperDef41 Γ (A.and B).negRel →
      NDQFPaperDef41 (insert A.negRel Γ) C →
      NDQFPaperDef41 (insert B.negRel Γ) C → NDQFPaperDef41 Γ C
  | orPosElim {Γ : Set (QFormula L)} {A B C : QFormula L} : NDQFPaperDef41 Γ (A.or B).posRel →
      NDQFPaperDef41 (insert A.posRel Γ) C →
      NDQFPaperDef41 (insert B.posRel Γ) C → NDQFPaperDef41 Γ C
  | orNegElimLeft {Γ : Set (QFormula L)} {A B : QFormula L} :
      NDQFPaperDef41 Γ (A.or B).negRel → NDQFPaperDef41 Γ A.negRel
  | orNegElimRight {Γ : Set (QFormula L)} {A B : QFormula L} :
      NDQFPaperDef41 Γ (A.or B).negRel → NDQFPaperDef41 Γ B.negRel
  | allIntro {Γ : Set (QFormula L)} {x : ℕ} {A : QFormula L} {c : L.Constants}
      (hs : (A.all x).IsSent) (hcA : c ∉ A.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) :
      NDQFPaperDef41 Γ (A.substConst x c) → NDQFPaperDef41 Γ (A.all x)
  | allElim {Γ : Set (QFormula L)} {x : ℕ} {A : QFormula L} (c : L.Constants) :
      NDQFPaperDef41 Γ (A.all x) → NDQFPaperDef41 Γ (A.substConst x c)
  | exIntro {Γ : Set (QFormula L)} {x : ℕ} {A : QFormula L} (c : L.Constants)
      (hs : (A.ex x).IsSent) : NDQFPaperDef41 Γ (A.substConst x c) → NDQFPaperDef41 Γ (A.ex x)
  | exElim {Γ : Set (QFormula L)} {x : ℕ} {A C : QFormula L} {c : L.Constants} (hcA : c ∉ A.consts)
      (hcC : c ∉ C.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) : NDQFPaperDef41 Γ (A.ex x) →
      NDQFPaperDef41 (insert (A.substConst x c) Γ) C → NDQFPaperDef41 Γ C
  | negAllIntro {Γ : Set (QFormula L)} {x : ℕ} {A : QFormula L} (c : L.Constants)
      (hs : (A.all x).IsSent) :
      NDQFPaperDef41 Γ (A.substConst x c).neg → NDQFPaperDef41 Γ (A.all x).neg
  | negAllElim {Γ : Set (QFormula L)} {x : ℕ} {A C : QFormula L} {c : L.Constants}
      (hcA : c ∉ A.consts) (hcC : c ∉ C.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) :
      NDQFPaperDef41 Γ (A.all x).neg → NDQFPaperDef41 (insert (A.substConst x c).neg Γ) C →
      NDQFPaperDef41 Γ C
  | negExIntro {Γ : Set (QFormula L)} {x : ℕ} {A : QFormula L} {c : L.Constants}
      (hs : (A.ex x).IsSent) (hcA : c ∉ A.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) :
      NDQFPaperDef41 Γ (A.substConst x c).neg → NDQFPaperDef41 Γ (A.ex x).neg
  | negExElim {Γ : Set (QFormula L)} {x : ℕ} {A : QFormula L} (c : L.Constants) :
      NDQFPaperDef41 Γ (A.ex x).neg → NDQFPaperDef41 Γ (A.substConst x c).neg
  | cd {Γ : Set (QFormula L)} {x : ℕ} {B A : QFormula L} (hsB : B.IsSent) :
      NDQFPaperDef41 Γ ((B.or A).all x) → NDQFPaperDef41 Γ (B.or (A.all x))
  | allPosRelIntro {Γ : Set (QFormula L)} {x : ℕ} {A : QFormula L} {c : L.Constants}
      (hs : (A.all x).IsSent) (hcA : c ∉ A.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) :
      NDQFPaperDef41 Γ (A.substConst x c).posRel → NDQFPaperDef41 Γ (A.all x).posRel
  | allPosRelElim {Γ : Set (QFormula L)} {x : ℕ} {A : QFormula L} (c : L.Constants) :
      NDQFPaperDef41 Γ (A.all x).posRel → NDQFPaperDef41 Γ (A.substConst x c).posRel
  | exPosRelIntro {Γ : Set (QFormula L)} {x : ℕ} {A : QFormula L} (c : L.Constants)
      (hs : (A.ex x).IsSent) :
      NDQFPaperDef41 Γ (A.substConst x c).posRel → NDQFPaperDef41 Γ (A.ex x).posRel
  | exPosRelElim {Γ : Set (QFormula L)} {x : ℕ} {A C : QFormula L} {c : L.Constants}
      (hcA : c ∉ A.consts) (hcC : c ∉ C.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) :
      NDQFPaperDef41 Γ (A.ex x).posRel → NDQFPaperDef41 (insert (A.substConst x c).posRel Γ) C →
      NDQFPaperDef41 Γ C
  | allNegRelIntro {Γ : Set (QFormula L)} {x : ℕ} {A : QFormula L} {c : L.Constants}
      (hs : (A.all x).IsSent) (hcA : c ∉ A.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) :
      NDQFPaperDef41 Γ (A.substConst x c).negRel → NDQFPaperDef41 Γ (A.all x).negRel
  | allNegRelElim {Γ : Set (QFormula L)} {x : ℕ} {A C : QFormula L} (c : L.Constants) :
      NDQFPaperDef41 Γ (A.all x).negRel →
      NDQFPaperDef41 (insert (A.substConst x c).negRel Γ) C → NDQFPaperDef41 Γ C
  | exNegRelIntro {Γ : Set (QFormula L)} {x : ℕ} {A : QFormula L} {c : L.Constants}
      (hs : (A.ex x).IsSent) (hcA : c ∉ A.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) :
      NDQFPaperDef41 Γ (A.substConst x c).negRel → NDQFPaperDef41 Γ (A.ex x).negRel
  | exNegRelElim {Γ : Set (QFormula L)} {x : ℕ} {A : QFormula L} (c : L.Constants) :
      NDQFPaperDef41 Γ (A.ex x).negRel → NDQFPaperDef41 Γ (A.substConst x c).negRel
  | cdPosRel {Γ : Set (QFormula L)} {x : ℕ} {B A : QFormula L} (hsB : B.IsSent) :
      NDQFPaperDef41 Γ ((B.or A.posRel).all x) → NDQFPaperDef41 Γ (B.or (A.all x).posRel)

/-- First-order language with `ℕ` constants and a single unary predicate `P`. -/
abbrev errataLang1 : Language.{0, 0} :=
  ⟨fun | 0 => ℕ | _ + 1 => Empty, fun | 1 => Unit | _ => Empty⟩

private lemma errata1_premise_isSent :
    ((QFormula.all 0 (.pred (L := errataLang1) (n := 1) () (fun _ ↦ .var 0))).negRel).IsSent := by
  rw [QFormula.isSent_negRel, QFormula.isSent_iff, QFormula.freeVars_all,
    QFormula.noVoidQuantifiers_all]
  refine ⟨by ext z; simp, ?_, trivial⟩
  simp only [QFormula.freeVars_pred, Finset.mem_biUnion, Finset.mem_univ, true_and]
  exact ⟨0, by simp⟩

private lemma errata1_concl_isSent :
    ((QFormula.pred (L := errataLang1) (n := 1) () (fun _ ↦ .const 0)).negRel).IsSent := by
  rw [QFormula.isSent_negRel, QFormula.isSent_iff]
  exact ⟨by ext z; simp, trivial⟩

/-- In `NDQFPaperDef41`, unrestricted `allNegRelElim` derives `(P(c₀))^F` from `(∀ x₀ P(x₀))^F`
by taking `C := (P(c₀))^F`. -/
theorem errata_def41_derivable :
    NDQFPaperDef41 (L := errataLang1)
      {(QFormula.all 0 (.pred (n := 1) () (fun _ ↦ .var 0))).negRel}
      ((QFormula.pred (L := errataLang1) (n := 1) () (fun _ ↦ .const 0)).negRel) :=
  .allNegRelElim (x := 0) (A := .pred (n := 1) () (fun _ ↦ .var 0)) (0 : ℕ)
    (.ax (Set.mem_singleton _) errata1_premise_isSent)
    (.ax (Set.mem_insert _ _) errata1_concl_isSent)

/-- Two-element countermodel over `errataLang1` with `Bool` domain, `interpConst _ := false`,
`P(false) := valT`, and `P(true) := valF`. -/
abbrev errataStruct1 : QStruct.{0, 0, 0} errataLang1 :=
  { Domain := Bool
    interpConst := fun _ ↦ false
    interpRel := fun {n} P xs ↦ match n with
      | 1 => if xs 0 then TwistVal.valF else TwistVal.valT
      | 0 | _ + 2 => Empty.elim P }

private lemma diagramVal_errataStruct1_pred_var (a : Bool) :
    diagramVal errataStruct1
      (((QFormula.pred (L := errataLang1) (n := 1) () (fun _ ↦ .var 0)).mapLang
        (errataLang1.lhomWithConstants Bool)).substConst 0 (errataLang1.con a)) =
      if a then TwistVal.valF else TwistVal.valT := by
  simp only [QFormula.mapLang_pred, QFormula.substConst_pred, diagramVal_pred,
    QTerm.mapConst_var, QTerm.substConst_var_self, evalTermClosed_const]
  cases a <;> rfl

/-- `errataStruct1` satisfies `(∀ x₀ P(x₀))^F`, since `∀ x₀ P(x₀)` evaluates to `valF`. -/
theorem errataStruct1_models_premise :
    errataStruct1.Models (QFormula.all 0 (.pred (n := 1) () (fun _ ↦ .var 0))).negRel := by
  rw [QStruct.models_iff, QFormula.mapLang_negRel, QFormula.mapLang_all, diagramVal_negRel,
    diagramVal_all]
  have hval :
      TwistVal.forallOp (fun a : Bool ↦
        diagramVal errataStruct1 (((QFormula.pred (L := errataLang1) (n := 1) ()
          (fun _ ↦ .var 0)).mapLang
            (errataLang1.lhomWithConstants Bool)).substConst 0 (errataLang1.con a))) =
        TwistVal.valF := by
    apply TwistVal.ext
    · rw [TwistVal.pos_valF, ← Bool.not_eq_true, TwistVal.pos_forallOp_eq_true_iff]
      intro hp; have ht := hp true; rw [diagramVal_errataStruct1_pred_var true] at ht
      exact absurd ht (by decide)
    · rw [TwistVal.neg_valF, TwistVal.neg_forallOp_eq_true_iff]
      exact ⟨true, by rw [diagramVal_errataStruct1_pred_var true]; rfl⟩
    · rw [TwistVal.rel_valF, TwistVal.rel_forallOp_eq_true_iff]
      exact .inr ⟨true, by rw [diagramVal_errataStruct1_pred_var true]; exact ⟨rfl, rfl⟩⟩
  rw [hval]; rfl

/-- `errataStruct1` refutes `(P(c₀))^F`, since `c₀` interprets to `false` and `P(false) = valT`. -/
theorem errataStruct1_not_models_concl :
    ¬errataStruct1.Models
      ((QFormula.pred (L := errataLang1) (n := 1) () (fun _ ↦ .const 0)).negRel) := by
  rw [QStruct.models_iff, QFormula.mapLang_negRel, QFormula.mapLang_pred, diagramVal_negRel,
    diagramVal_pred]
  have hval :
      errataStruct1.expandDiagram.interpRel
        ((errataLang1.lhomWithConstants Bool).onRelation (n := 1) ())
        (fun _ ↦ evalTermClosed errataStruct1.expandDiagram
          ((QTerm.const (L := errataLang1) 0).mapConst
            (@(errataLang1.lhomWithConstants Bool).onFunction 0))) = TwistVal.valT := rfl
  rw [hval]; decide

/-- Six-valued soundness fails for `NDQFPaperDef41` as printed in Definition 4.1, even over
languages with infinitely many constants and non-empty predicate sets. -/
theorem not_sound_ndqfPaperDef41 :
    ¬∀ {L : Language.{0, 0}} [Infinite L.Constants] [Nonempty (Σ n, L.Relations n)]
      {Γ : Set (QFormula L)} {A : QFormula L},
      NDQFPaperDef41 Γ A → SixValEntailsOn.{0, 0, 0} Γ A := by
  intro hsound
  exact errataStruct1_not_models_concl
    (@hsound errataLang1 inferInstance ⟨⟨1, ()⟩⟩ _ _ errata_def41_derivable errataStruct1
      fun B hB ↦ by rw [Set.mem_singleton_iff.mp hB]; exact errataStruct1_models_premise)

/-! ### 2. Erratum 2: Omitted Rule `CD` in $ND'_{QF}$ (Proposition 4.2) -/

/-- Literal formalization of the system $ND'_{QF}$ as stated in Proposition 4.2
(`QLETF+.tex`, lines 1739–1744), omitting the unrestricted constant-domain rule `cd` while
retaining all propositional rules, all eight quantifier rules, all six $\circ$-quantifier rules,
and `cdPosRel` ($CD^\circ$). -/
inductive NDQFPrimeNoCD {L : Language.{u, v}} : Set (QFormula L) → QFormula L → Prop
  | ax {Γ} {A : QFormula L} (h : A ∈ Γ) (hs : A.IsSent) : NDQFPrimeNoCD Γ A
  | weak {Γ Δ} {A : QFormula L} (hsub : Γ ⊆ Δ) (h : NDQFPrimeNoCD Γ A) : NDQFPrimeNoCD Δ A
  | andIntro {Γ} {A B : QFormula L} :
      NDQFPrimeNoCD Γ A → NDQFPrimeNoCD Γ B → NDQFPrimeNoCD Γ (A.and B)
  | andElimLeft {Γ} {A B : QFormula L} : NDQFPrimeNoCD Γ (A.and B) → NDQFPrimeNoCD Γ A
  | andElimRight {Γ} {A B : QFormula L} : NDQFPrimeNoCD Γ (A.and B) → NDQFPrimeNoCD Γ B
  | orIntroLeft {Γ} {A B : QFormula L} (hsB : B.IsSent) :
      NDQFPrimeNoCD Γ A → NDQFPrimeNoCD Γ (A.or B)
  | orIntroRight {Γ} {A B : QFormula L} (hsA : A.IsSent) :
      NDQFPrimeNoCD Γ B → NDQFPrimeNoCD Γ (A.or B)
  | orElim {Γ} {A B C : QFormula L} : NDQFPrimeNoCD Γ (A.or B) →
      NDQFPrimeNoCD (insert A Γ) C → NDQFPrimeNoCD (insert B Γ) C → NDQFPrimeNoCD Γ C
  | negAndIntroLeft {Γ} {A B : QFormula L} (hsB : B.IsSent) :
      NDQFPrimeNoCD Γ A.neg → NDQFPrimeNoCD Γ (A.and B).neg
  | negAndIntroRight {Γ} {A B : QFormula L} (hsA : A.IsSent) :
      NDQFPrimeNoCD Γ B.neg → NDQFPrimeNoCD Γ (A.and B).neg
  | negAndElim {Γ} {A B C : QFormula L} : NDQFPrimeNoCD Γ (A.and B).neg →
      NDQFPrimeNoCD (insert A.neg Γ) C → NDQFPrimeNoCD (insert B.neg Γ) C → NDQFPrimeNoCD Γ C
  | negOrIntro {Γ} {A B : QFormula L} :
      NDQFPrimeNoCD Γ A.neg → NDQFPrimeNoCD Γ B.neg → NDQFPrimeNoCD Γ (A.or B).neg
  | negOrElimLeft {Γ} {A B : QFormula L} : NDQFPrimeNoCD Γ (A.or B).neg → NDQFPrimeNoCD Γ A.neg
  | negOrElimRight {Γ} {A B : QFormula L} : NDQFPrimeNoCD Γ (A.or B).neg → NDQFPrimeNoCD Γ B.neg
  | dnIntro {Γ} {A : QFormula L} : NDQFPrimeNoCD Γ A → NDQFPrimeNoCD Γ A.neg.neg
  | dnElim {Γ} {A : QFormula L} : NDQFPrimeNoCD Γ A.neg.neg → NDQFPrimeNoCD Γ A
  | expCon {Γ} {A B : QFormula L} (hsB : B.IsSent) :
      NDQFPrimeNoCD Γ A.con → NDQFPrimeNoCD Γ A → NDQFPrimeNoCD Γ A.neg → NDQFPrimeNoCD Γ B
  | pemCon {Γ} {A : QFormula L} : NDQFPrimeNoCD Γ A.con → NDQFPrimeNoCD Γ (A.or A.neg)
  | conConIntro {Γ} {A : QFormula L} (hsA : A.IsSent) : NDQFPrimeNoCD Γ A.con.con
  | conNegIntro {Γ} {A : QFormula L} : NDQFPrimeNoCD Γ A.con → NDQFPrimeNoCD Γ A.neg.con
  | conNegElim {Γ} {A : QFormula L} : NDQFPrimeNoCD Γ A.neg.con → NDQFPrimeNoCD Γ A.con
  | conAndIntro1 {Γ} {A B : QFormula L} : NDQFPrimeNoCD Γ A.con → NDQFPrimeNoCD Γ A →
      NDQFPrimeNoCD Γ B.con → NDQFPrimeNoCD Γ B → NDQFPrimeNoCD Γ (A.and B).con
  | conAndIntro2Left {Γ} {A B : QFormula L} (hsB : B.IsSent) :
      NDQFPrimeNoCD Γ A.con → NDQFPrimeNoCD Γ A.neg → NDQFPrimeNoCD Γ (A.and B).con
  | conAndIntro2Right {Γ} {A B : QFormula L} (hsA : A.IsSent) :
      NDQFPrimeNoCD Γ B.con → NDQFPrimeNoCD Γ B.neg → NDQFPrimeNoCD Γ (A.and B).con
  | conAndElim1 {Γ} {A B : QFormula L} : NDQFPrimeNoCD Γ (A.and B).con →
      NDQFPrimeNoCD Γ A → NDQFPrimeNoCD Γ B → NDQFPrimeNoCD Γ (A.con.and B.con)
  | conAndElim2 {Γ} {A B : QFormula L} : NDQFPrimeNoCD Γ (A.and B).con →
      NDQFPrimeNoCD Γ (A.neg.or B.neg) → NDQFPrimeNoCD Γ ((A.con.and A.neg).or (B.con.and B.neg))
  | conOrIntro1 {Γ} {A B : QFormula L} : NDQFPrimeNoCD Γ A.con → NDQFPrimeNoCD Γ A.neg →
      NDQFPrimeNoCD Γ B.con → NDQFPrimeNoCD Γ B.neg → NDQFPrimeNoCD Γ (A.or B).con
  | conOrIntro2Left {Γ} {A B : QFormula L} (hsB : B.IsSent) :
      NDQFPrimeNoCD Γ A.con → NDQFPrimeNoCD Γ A → NDQFPrimeNoCD Γ (A.or B).con
  | conOrIntro2Right {Γ} {A B : QFormula L} (hsA : A.IsSent) :
      NDQFPrimeNoCD Γ B.con → NDQFPrimeNoCD Γ B → NDQFPrimeNoCD Γ (A.or B).con
  | conOrElim1 {Γ} {A B : QFormula L} : NDQFPrimeNoCD Γ (A.or B).con →
      NDQFPrimeNoCD Γ A.neg → NDQFPrimeNoCD Γ B.neg → NDQFPrimeNoCD Γ (A.con.and B.con)
  | conOrElim2 {Γ} {A B : QFormula L} : NDQFPrimeNoCD Γ (A.or B).con →
      NDQFPrimeNoCD Γ (A.or B) → NDQFPrimeNoCD Γ ((A.con.and A).or (B.con.and B))
  | allIntro {Γ} {x : ℕ} {A : QFormula L} {c : L.Constants} (hs : (A.all x).IsSent)
      (hcA : c ∉ A.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) :
      NDQFPrimeNoCD Γ (A.substConst x c) → NDQFPrimeNoCD Γ (A.all x)
  | allElim {Γ} {x : ℕ} {A : QFormula L} (c : L.Constants) :
      NDQFPrimeNoCD Γ (A.all x) → NDQFPrimeNoCD Γ (A.substConst x c)
  | exIntro {Γ} {x : ℕ} {A : QFormula L} (c : L.Constants) (hs : (A.ex x).IsSent) :
      NDQFPrimeNoCD Γ (A.substConst x c) → NDQFPrimeNoCD Γ (A.ex x)
  | exElim {Γ} {x : ℕ} {A C : QFormula L} {c : L.Constants} (hcA : c ∉ A.consts)
      (hcC : c ∉ C.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) :
      NDQFPrimeNoCD Γ (A.ex x) → NDQFPrimeNoCD (insert (A.substConst x c) Γ) C → NDQFPrimeNoCD Γ C
  | negAllIntro {Γ} {x : ℕ} {A : QFormula L} (c : L.Constants) (hs : (A.all x).IsSent) :
      NDQFPrimeNoCD Γ (A.substConst x c).neg → NDQFPrimeNoCD Γ (A.all x).neg
  | negAllElim {Γ} {x : ℕ} {A C : QFormula L} {c : L.Constants} (hcA : c ∉ A.consts)
      (hcC : c ∉ C.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) : NDQFPrimeNoCD Γ (A.all x).neg →
      NDQFPrimeNoCD (insert (A.substConst x c).neg Γ) C → NDQFPrimeNoCD Γ C
  | negExIntro {Γ} {x : ℕ} {A : QFormula L} {c : L.Constants} (hs : (A.ex x).IsSent)
      (hcA : c ∉ A.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) :
      NDQFPrimeNoCD Γ (A.substConst x c).neg → NDQFPrimeNoCD Γ (A.ex x).neg
  | negExElim {Γ} {x : ℕ} {A : QFormula L} (c : L.Constants) :
      NDQFPrimeNoCD Γ (A.ex x).neg → NDQFPrimeNoCD Γ (A.substConst x c).neg
  | conAllIntro1 {Γ} {x : ℕ} {B : QFormula L} :
      NDQFPrimeNoCD Γ ((B.and B.con).all x) → NDQFPrimeNoCD Γ (B.all x).con
  | conAllIntro2 {Γ} {x : ℕ} {B : QFormula L} :
      NDQFPrimeNoCD Γ ((B.neg.and B.con).ex x) → NDQFPrimeNoCD Γ (B.all x).con
  | conAllElim {Γ} {x : ℕ} {B : QFormula L} : NDQFPrimeNoCD Γ (B.all x).con →
      NDQFPrimeNoCD Γ (((B.and B.con).all x).or ((B.neg.and B.con).ex x))
  | conExIntro1 {Γ} {x : ℕ} {B : QFormula L} :
      NDQFPrimeNoCD Γ ((B.and B.con).ex x) → NDQFPrimeNoCD Γ (B.ex x).con
  | conExIntro2 {Γ} {x : ℕ} {B : QFormula L} :
      NDQFPrimeNoCD Γ ((B.neg.and B.con).all x) → NDQFPrimeNoCD Γ (B.ex x).con
  | conExElim {Γ} {x : ℕ} {B : QFormula L} : NDQFPrimeNoCD Γ (B.ex x).con →
      NDQFPrimeNoCD Γ (((B.and B.con).ex x).or ((B.neg.and B.con).all x))
  | cdPosRel {Γ} {x : ℕ} {B A : QFormula L} (hsB : B.IsSent) : NDQFPrimeNoCD Γ
      ((B.or (A.con.and A)).all x) → NDQFPrimeNoCD Γ (B.or ((A.all x).con.and (A.all x)))

/-- First-order language with `ℕ` constants, a nullary predicate `q`, and a unary predicate `P`. -/
abbrev errataLang2 : Language.{0, 0} :=
  ⟨fun | 0 => ℕ | _ + 1 => Empty, fun | 0 => Unit | 1 => Unit | _ + 2 => Empty⟩

/-- The nullary predicate sentence `q` in `errataLang2`. -/
@[expose] def qSent : QFormula errataLang2 := .pred (n := 0) () finZeroElim

/-- The unary atomic formula `P(x₀)` in `errataLang2`. -/
@[expose] def pForm : QFormula errataLang2 := .pred (n := 1) () (fun _ ↦ .var 0)

private lemma qSent_isSent : qSent.IsSent := by
  rw [qSent, QFormula.isSent_iff]; exact ⟨by ext z; simp, trivial⟩

private lemma qSent_or_pForm_all_isSent : ((qSent.or pForm).all 0).IsSent := by
  rw [QFormula.isSent_iff, QFormula.freeVars_all, QFormula.noVoidQuantifiers_all,
    QFormula.freeVars_or, QFormula.noVoidQuantifiers_or]
  refine ⟨by ext z; simp [qSent, pForm], ?_, qSent_isSent.2, trivial⟩
  simp only [pForm, QFormula.freeVars_pred, Finset.mem_union, Finset.mem_biUnion,
    Finset.mem_univ, true_and]
  exact .inr ⟨0, by simp⟩

/-- The constant-domain instance `∀ x₀ (q ∨ P(x₀)) ⊢_{QF} q ∨ ∀ x₀ P(x₀)` holds in `NDQF`. -/
theorem ndqf_cd_instance : NDQF {(qSent.or pForm).all 0} (qSent.or (pForm.all 0)) :=
  .cd qSent_isSent (.ax (Set.mem_singleton _) qSent_or_pForm_all_isSent)

/-! #### Two-World Variable-Domain Kripke Soundness for `NDQFPrimeNoCD` -/

private lemma isSnapshot_kripkeAll (f₀ : TwistVal) (g : Bool → TwistVal) :
    IsSnapshot (f₀.pos && (g false).pos && (g true).pos, f₀.neg,
      (f₀.rel && f₀.pos && (g false).rel && (g false).pos && (g true).rel && (g true).pos) ||
        (f₀.rel && f₀.neg)) := by
  have hf₀ := f₀.pos_and_neg_and_rel
  cases h0p : f₀.pos <;> cases h0n : f₀.neg <;> cases h0r : f₀.rel <;> simp_all [isSnapshot_iff]

private lemma isSnapshot_kripkeEx (f₀ : TwistVal) (g : Bool → TwistVal) :
    IsSnapshot (f₀.pos, f₀.neg && (g false).neg && (g true).neg,
      (f₀.rel && f₀.neg && (g false).rel && (g false).neg && (g true).rel && (g true).neg) ||
        (f₀.rel && f₀.pos)) := by
  have hf₀ := f₀.pos_and_neg_and_rel
  cases h0p : f₀.pos <;> cases h0n : f₀.neg <;> cases h0r : f₀.rel <;> simp_all [isSnapshot_iff]

private def kripkeAll (f₀ : TwistVal) (g : Bool → TwistVal) : TwistVal :=
  TwistVal.mk (f₀.pos && (g false).pos && (g true).pos) f₀.neg
    ((f₀.rel && f₀.pos && (g false).rel && (g false).pos && (g true).rel && (g true).pos) ||
      (f₀.rel && f₀.neg)) (isSnapshot_kripkeAll f₀ g)

private def kripkeEx (f₀ : TwistVal) (g : Bool → TwistVal) : TwistVal :=
  TwistVal.mk f₀.pos (f₀.neg && (g false).neg && (g true).neg)
    ((f₀.rel && f₀.neg && (g false).rel && (g false).neg && (g true).rel && (g true).neg) ||
      (f₀.rel && f₀.pos)) (isSnapshot_kripkeEx f₀ g)

private def evalTerm (ρ : ℕ → Bool) (env : ℕ → Bool) : QTerm errataLang2 → Bool
  | .var x => env x
  | .const c => ρ c

private noncomputable def evalTrue (ρ env : ℕ → Bool) : QFormula errataLang2 → TwistVal
  | .pred (n := 0) _ _ => TwistVal.valT0
  | .pred (n := 1) _ ts => if evalTerm ρ env (ts 0) then TwistVal.valN else TwistVal.valT0
  | .pred (n := _ + 2) P _ => Empty.elim P
  | .neg A => (evalTrue ρ env A).negOp
  | .and A B => (evalTrue ρ env A).and (evalTrue ρ env B)
  | .or A B => (evalTrue ρ env A).or (evalTrue ρ env B)
  | .con A => (evalTrue ρ env A).conOp
  | .all x A => TwistVal.forallOp fun b : Bool ↦ evalTrue ρ (Function.update env x b) A
  | .ex x A => TwistVal.existsOp fun b : Bool ↦ evalTrue ρ (Function.update env x b) A

private noncomputable def evalFalse : QFormula errataLang2 → TwistVal
  | .pred (n := 0) _ _ => TwistVal.valN
  | .pred (n := 1) _ _ => TwistVal.valT0
  | .pred (n := _ + 2) P _ => Empty.elim P
  | .neg A => (evalFalse A).negOp
  | .and A B => (evalFalse A).and (evalFalse B)
  | .or A B => (evalFalse A).or (evalFalse B)
  | .con A => (evalFalse A).conOp
  | .all x A => kripkeAll (evalFalse A)
      fun b : Bool ↦ evalTrue (fun _ ↦ false) (Function.update (fun _ ↦ false) x b) A
  | .ex x A => kripkeEx (evalFalse A)
      fun b : Bool ↦ evalTrue (fun _ ↦ false) (Function.update (fun _ ↦ false) x b) A

private lemma update_const_false (x : ℕ) :
    Function.update (fun _ : ℕ ↦ false) x false = fun _ ↦ false :=
  funext fun z ↦ by simp [Function.update]

private lemma evalTrue_all {ρ env x A} : evalTrue ρ env (A.all x) =
    TwistVal.forallOp fun b : Bool ↦ evalTrue ρ (Function.update env x b) A := rfl
private lemma evalTrue_ex {ρ env x A} : evalTrue ρ env (A.ex x) =
    TwistVal.existsOp fun b : Bool ↦ evalTrue ρ (Function.update env x b) A := rfl
private lemma evalFalse_all {x A} : evalFalse (A.all x) = kripkeAll (evalFalse A)
    fun b : Bool ↦ evalTrue (fun _ ↦ false) (Function.update (fun _ ↦ false) x b) A := rfl
private lemma evalFalse_ex {x A} : evalFalse (A.ex x) = kripkeEx (evalFalse A)
    fun b : Bool ↦ evalTrue (fun _ ↦ false) (Function.update (fun _ ↦ false) x b) A := rfl

private lemma evalTrue_substConst (A : QFormula errataLang2) (ρ env : ℕ → Bool) (x c : ℕ) :
    evalTrue ρ env (A.substConst x c) = evalTrue ρ (Function.update env x (ρ c)) A := by
  induction A generalizing env with
  | @pred n P ts =>
    rcases n with _ | _ | _
    · rfl
    · simp only [QFormula.substConst_pred, evalTrue]
      cases hts : ts 0 with
      | var y => by_cases hy : y = x <;> [subst hy; skip] <;> simp [evalTerm, *]
      | const _ => rfl
    · exact Empty.elim P
  | neg _ ih => rw [QFormula.substConst_neg]; dsimp only [evalTrue]; rw [ih]
  | and _ _ ih1 ih2 => rw [QFormula.substConst_and]; dsimp only [evalTrue]; rw [ih1, ih2]
  | or _ _ ih1 ih2 => rw [QFormula.substConst_or]; dsimp only [evalTrue]; rw [ih1, ih2]
  | con _ ih => rw [QFormula.substConst_con]; dsimp only [evalTrue]; rw [ih]
  | all y _ ih =>
    by_cases hy : y = x
    · subst hy; rw [QFormula.substConst_all_self, evalTrue_all, evalTrue_all]
      exact congrArg TwistVal.forallOp (funext fun _ ↦ by rw [Function.update_idem])
    · rw [QFormula.substConst_all_of_ne hy, evalTrue_all, evalTrue_all]
      exact congrArg TwistVal.forallOp
        (funext fun _ ↦ by rw [ih, Function.update_comm (Ne.symm hy)])
  | ex y _ ih =>
    by_cases hy : y = x
    · subst hy; rw [QFormula.substConst_ex_self, evalTrue_ex, evalTrue_ex]
      exact congrArg TwistVal.existsOp (funext fun _ ↦ by rw [Function.update_idem])
    · rw [QFormula.substConst_ex_of_ne hy, evalTrue_ex, evalTrue_ex]
      exact congrArg TwistVal.existsOp
        (funext fun _ ↦ by rw [ih, Function.update_comm (Ne.symm hy)])

private lemma evalFalse_substConst (A : QFormula errataLang2) (x c : ℕ) :
    evalFalse (A.substConst x c) = evalFalse A := by
  induction A with
  | @pred n P _ => rcases n with _ | _ | _ <;> [rfl; rfl; exact Empty.elim P]
  | neg _ ih => rw [QFormula.substConst_neg]; dsimp only [evalFalse]; rw [ih]
  | and _ _ ih1 ih2 => rw [QFormula.substConst_and]; dsimp only [evalFalse]; rw [ih1, ih2]
  | or _ _ ih1 ih2 => rw [QFormula.substConst_or]; dsimp only [evalFalse]; rw [ih1, ih2]
  | con _ ih => rw [QFormula.substConst_con]; dsimp only [evalFalse]; rw [ih]
  | all y _ ih =>
    by_cases hy : y = x
    · subst hy; rw [QFormula.substConst_all_self]
    · rw [QFormula.substConst_all_of_ne hy, evalFalse_all, evalFalse_all, ih]
      congr 1; funext b; rw [evalTrue_substConst, Function.update_comm hy, update_const_false]
  | ex y _ ih =>
    by_cases hy : y = x
    · subst hy; rw [QFormula.substConst_ex_self]
    · rw [QFormula.substConst_ex_of_ne hy, evalFalse_ex, evalFalse_ex, ih]
      congr 1; funext b; rw [evalTrue_substConst, Function.update_comm hy, update_const_false]

private lemma evalTrue_eqOn_freeVars (A : QFormula errataLang2) (ρ : ℕ → Bool)
    {env₁ env₂ : ℕ → Bool} (h : ∀ z ∈ A.freeVars, env₁ z = env₂ z) :
    evalTrue ρ env₁ A = evalTrue ρ env₂ A := by
  induction A generalizing env₁ env₂ with
  | @pred n P ts =>
    rcases n with _ | _ | _
    · rfl
    · simp only [evalTrue]
      cases hts : ts 0 with
      | var z =>
        have hz : z ∈ (QFormula.pred P ts).freeVars :=
          Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, by simp [hts]⟩
        rw [evalTerm, evalTerm, h z hz]
      | const _ => rfl
    · exact Empty.elim P
  | neg _ ih => dsimp only [evalTrue]; rw [ih h]
  | and _ _ ih1 ih2 =>
    simp only [QFormula.freeVars_and, Finset.mem_union] at h
    dsimp only [evalTrue]; rw [ih1 fun z hz ↦ h z (.inl hz), ih2 fun z hz ↦ h z (.inr hz)]
  | or _ _ ih1 ih2 =>
    simp only [QFormula.freeVars_or, Finset.mem_union] at h
    dsimp only [evalTrue]; rw [ih1 fun z hz ↦ h z (.inl hz), ih2 fun z hz ↦ h z (.inr hz)]
  | con _ ih => dsimp only [evalTrue]; rw [ih h]
  | all y _ ih =>
    simp only [QFormula.freeVars_all, Finset.mem_erase] at h
    rw [evalTrue_all, evalTrue_all]
    exact congrArg TwistVal.forallOp (funext fun _ ↦ ih fun z hz ↦ by
      by_cases hzy : z = y <;> [subst hzy; skip] <;> simp [*, h z ⟨_, hz⟩])
  | ex y _ ih =>
    simp only [QFormula.freeVars_ex, Finset.mem_erase] at h
    rw [evalTrue_ex, evalTrue_ex]
    exact congrArg TwistVal.existsOp (funext fun _ ↦ ih fun z hz ↦ by
      by_cases hzy : z = y <;> [subst hzy; skip] <;> simp [*, h z ⟨_, hz⟩])

private lemma evalTrue_eqOn_consts (A : QFormula errataLang2) {ρ₁ ρ₂ : ℕ → Bool}
    (h : ∀ d ∈ A.consts, ρ₁ d = ρ₂ d) (env : ℕ → Bool) :
    evalTrue ρ₁ env A = evalTrue ρ₂ env A := by
  induction A generalizing env with
  | @pred n P ts =>
    rcases n with _ | _ | _
    · rfl
    · simp only [evalTrue]
      cases hts : ts 0 with
      | var _ => rfl
      | const d =>
        have hd := h d (Set.mem_iUnion.mpr ⟨0, by simp [hts]⟩)
        rw [evalTerm, evalTerm, hd]
    · exact Empty.elim P
  | neg _ ih => dsimp only [evalTrue]; rw [ih h]
  | and _ _ ih1 ih2 =>
    simp only [QFormula.consts_and, Set.mem_union] at h
    dsimp only [evalTrue]; rw [ih1 fun d hd ↦ h d (.inl hd), ih2 fun d hd ↦ h d (.inr hd)]
  | or _ _ ih1 ih2 =>
    simp only [QFormula.consts_or, Set.mem_union] at h
    dsimp only [evalTrue]; rw [ih1 fun d hd ↦ h d (.inl hd), ih2 fun d hd ↦ h d (.inr hd)]
  | con _ ih => dsimp only [evalTrue]; rw [ih h]
  | all _ _ ih =>
    rw [evalTrue_all, evalTrue_all]; exact congrArg TwistVal.forallOp (funext fun _ ↦ ih h _)
  | ex _ _ ih =>
    rw [evalTrue_ex, evalTrue_ex]; exact congrArg TwistVal.existsOp (funext fun _ ↦ ih h _)

private lemma evalTrue_update_const_fresh {c : ℕ} {b : Bool} {ρ env : ℕ → Bool}
    {G : QFormula errataLang2} (hc : c ∉ G.consts) :
    evalTrue (Function.update ρ c b) env G = evalTrue ρ env G :=
  evalTrue_eqOn_consts G (fun d hd ↦ Function.update_of_ne (fun (e : d = c) ↦ hc (e ▸ hd)) _ _) _

private lemma evalTrue_update_const_subst {c : ℕ} {b : Bool} {ρ env : ℕ → Bool}
    {x : ℕ} {A : QFormula errataLang2} (hc : c ∉ A.consts) :
    evalTrue (Function.update ρ c b) env (A.substConst x c) =
      evalTrue ρ (Function.update env x b) A := by
  rw [evalTrue_substConst, Function.update_self, evalTrue_update_const_fresh hc]

private abbrev TriClass (A : QFormula errataLang2) : Prop :=
  ((∀ ρ env, evalTrue ρ env A = TwistVal.valT) ∧ evalFalse A = TwistVal.valT) ∨
  ((∀ ρ env, evalTrue ρ env A = TwistVal.valF) ∧ evalFalse A = TwistVal.valF) ∨
  ((∀ ρ env, (evalTrue ρ env A).rel = false) ∧ (evalFalse A).rel = false)

private lemma eval_all_rel_false {B : QFormula errataLang2}
    (hBt : ∀ ρ env, (evalTrue ρ env B).rel = false) (hBf : (evalFalse B).rel = false) :
    (∀ ρ env x, (evalTrue ρ env (B.all x)).rel = false) ∧
    (∀ x, (evalFalse (B.all x)).rel = false) := by
  refine ⟨fun ρ env x ↦ ?_, fun x ↦ ?_⟩
  · rw [evalTrue_all, ← Bool.not_eq_true, TwistVal.rel_forallOp_eq_true_iff]
    rintro (h1 | ⟨b, hb, _⟩)
    · exact absurd (h1 false).1 (by simp [hBt])
    · exact absurd hb (by simp [hBt])
  · simp [evalFalse_all, kripkeAll, hBt, hBf]

private lemma eval_ex_rel_false {B : QFormula errataLang2}
    (hBt : ∀ ρ env, (evalTrue ρ env B).rel = false) (hBf : (evalFalse B).rel = false) :
    (∀ ρ env x, (evalTrue ρ env (B.ex x)).rel = false) ∧
    (∀ x, (evalFalse (B.ex x)).rel = false) := by
  refine ⟨fun ρ env x ↦ ?_, fun x ↦ ?_⟩
  · rw [evalTrue_ex, ← Bool.not_eq_true, TwistVal.rel_existsOp_eq_true_iff]
    rintro (⟨b, hb, _⟩ | h1)
    · exact absurd hb (by simp [hBt])
    · exact absurd (h1 false).1 (by simp [hBt])
  · simp [evalFalse_ex, kripkeEx, hBt, hBf]

private lemma eval_tripartition (A : QFormula errataLang2) : TriClass A := by
  induction A with
  | @pred n P ts =>
    rcases n with _ | _ | _
    · exact .inr (.inr ⟨fun _ _ ↦ rfl, rfl⟩)
    · refine .inr (.inr ⟨fun ρ env ↦ ?_, rfl⟩)
      simp only [evalTrue]; cases evalTerm ρ env (ts 0) <;> rfl
    · exact Empty.elim P
  | neg _ ih =>
    rcases ih with ⟨ht, hf⟩ | ⟨ht, hf⟩ | ⟨ht, hf⟩
    · exact .inr (.inl ⟨fun ρ env ↦ by dsimp only [evalTrue]; rw [ht]; rfl,
        by dsimp only [evalFalse]; rw [hf]; rfl⟩)
    · exact .inl ⟨fun ρ env ↦ by dsimp only [evalTrue]; rw [ht]; rfl,
        by dsimp only [evalFalse]; rw [hf]; rfl⟩
    · exact .inr (.inr ⟨fun ρ env ↦ by dsimp only [evalTrue]; rw [TwistVal.rel_negOp, ht],
        by dsimp only [evalFalse]; rw [TwistVal.rel_negOp, hf]⟩)
  | and _ _ ihB ihC =>
    rcases ihB with ⟨hBt, hBf⟩ | ⟨hBt, hBf⟩ | ⟨hBt, hBf⟩ <;>
      rcases ihC with ⟨hCt, hCf⟩ | ⟨hCt, hCf⟩ | ⟨hCt, hCf⟩
    · exact .inl ⟨fun ρ env ↦ by simp [evalTrue, hBt, hCt], by simp [evalFalse, hBf, hCf]⟩
    · exact .inr (.inl ⟨fun ρ env ↦ by simp [evalTrue, hCt], by simp [evalFalse, hCf]⟩)
    · exact .inr (.inr ⟨fun ρ env ↦ by simp [evalTrue, hBt, hCt], by simp [evalFalse, hBf, hCf]⟩)
    · exact .inr (.inl ⟨fun ρ env ↦ by simp [evalTrue, hBt], by simp [evalFalse, hBf]⟩)
    · exact .inr (.inl ⟨fun ρ env ↦ by simp [evalTrue, hBt], by simp [evalFalse, hBf]⟩)
    · exact .inr (.inl ⟨fun ρ env ↦ by simp [evalTrue, hBt], by simp [evalFalse, hBf]⟩)
    · exact .inr (.inr ⟨fun ρ env ↦ by simp [evalTrue, hCt, hBt], by simp [evalFalse, hCf, hBf]⟩)
    · exact .inr (.inl ⟨fun ρ env ↦ by simp [evalTrue, hCt], by simp [evalFalse, hCf]⟩)
    · exact .inr (.inr ⟨fun ρ env ↦ by simp [evalTrue, TwistVal.rel_and, hBt, hCt],
        by simp [evalFalse, TwistVal.rel_and, hBf, hCf]⟩)
  | or _ _ ihB ihC =>
    rcases ihB with ⟨hBt, hBf⟩ | ⟨hBt, hBf⟩ | ⟨hBt, hBf⟩ <;>
      rcases ihC with ⟨hCt, hCf⟩ | ⟨hCt, hCf⟩ | ⟨hCt, hCf⟩
    · exact .inl ⟨fun ρ env ↦ by simp [evalTrue, hBt], by simp [evalFalse, hBf]⟩
    · exact .inl ⟨fun ρ env ↦ by simp [evalTrue, hBt], by simp [evalFalse, hBf]⟩
    · exact .inl ⟨fun ρ env ↦ by simp [evalTrue, hBt], by simp [evalFalse, hBf]⟩
    · exact .inl ⟨fun ρ env ↦ by simp [evalTrue, hCt], by simp [evalFalse, hCf]⟩
    · exact .inr (.inl ⟨fun ρ env ↦ by simp [evalTrue, hBt, hCt], by simp [evalFalse, hBf, hCf]⟩)
    · exact .inr (.inr ⟨fun ρ env ↦ by simp [evalTrue, hBt, hCt], by simp [evalFalse, hBf, hCf]⟩)
    · exact .inl ⟨fun ρ env ↦ by simp [evalTrue, hCt], by simp [evalFalse, hCf]⟩
    · exact .inr (.inr ⟨fun ρ env ↦ by simp [evalTrue, hCt, hBt], by simp [evalFalse, hCf, hBf]⟩)
    · exact .inr (.inr ⟨fun ρ env ↦ by simp [evalTrue, TwistVal.rel_or, hBt, hCt],
        by simp [evalFalse, TwistVal.rel_or, hBf, hCf]⟩)
  | con _ ih =>
    rcases ih with ⟨ht, hf⟩ | ⟨ht, hf⟩ | ⟨ht, hf⟩
    · exact .inl ⟨fun ρ env ↦ by simp [evalTrue, ht], by simp [evalFalse, hf]⟩
    · exact .inl ⟨fun ρ env ↦ by simp [evalTrue, ht], by simp [evalFalse, hf]⟩
    · exact .inr (.inl ⟨fun ρ env ↦ by simp [evalTrue, TwistVal.conOp_eq_ite, ht],
        by simp [evalFalse, TwistVal.conOp_eq_ite, hf]⟩)
  | all x _ ih =>
    rcases ih with ⟨ht, hf⟩ | ⟨ht, hf⟩ | ⟨ht, hf⟩
    · exact .inl ⟨fun ρ env ↦ by simp [evalTrue_all, ht], by simp [evalFalse_all, ht, hf]; rfl⟩
    · exact .inr (.inl ⟨fun ρ env ↦ by simp [evalTrue_all, ht],
        by simp [evalFalse_all, ht, hf]; rfl⟩)
    · exact .inr (.inr ⟨fun ρ env ↦ (eval_all_rel_false ht hf).1 ρ env x,
        (eval_all_rel_false ht hf).2 x⟩)
  | ex x _ ih =>
    rcases ih with ⟨ht, hf⟩ | ⟨ht, hf⟩ | ⟨ht, hf⟩
    · exact .inl ⟨fun ρ env ↦ by simp [evalTrue_ex, ht], by simp [evalFalse_ex, ht, hf]; rfl⟩
    · exact .inr (.inl ⟨fun ρ env ↦ by simp [evalTrue_ex, ht],
        by simp [evalFalse_ex, ht, hf]; rfl⟩)
    · exact .inr (.inr ⟨fun ρ env ↦ (eval_ex_rel_false ht hf).1 ρ env x,
        (eval_ex_rel_false ht hf).2 x⟩)

private lemma evalFalse_pos_neg_le_evalTrue (A : QFormula errataLang2) :
    ((evalFalse A).pos = true → (evalTrue (fun _ ↦ false) (fun _ ↦ false) A).pos = true) ∧
    ((evalFalse A).neg = true → (evalTrue (fun _ ↦ false) (fun _ ↦ false) A).neg = true) := by
  induction A with
  | @pred n P ts =>
    rcases n with _ | _ | _
    · exact ⟨fun h ↦ Bool.noConfusion h, fun h ↦ Bool.noConfusion h⟩
    · refine ⟨fun _ ↦ ?_, fun h ↦ Bool.noConfusion h⟩
      simp only [evalTrue]; cases ts 0 <;> rfl
    · exact Empty.elim P
  | neg _ ih => exact ⟨ih.2, ih.1⟩
  | and B C ihB ihC =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have h' := (TwistVal.isDesignated_and_iff _ _).mp h
      exact (TwistVal.isDesignated_and_iff _ _).mpr ⟨ihB.1 h'.1, ihC.1 h'.2⟩
    · rcases (by decide : ∀ x y : TwistVal, (x.and y).neg = true → x.neg = true ∨ y.neg = true)
        (evalFalse B) (evalFalse C) h with hB | hC
      · exact (by decide : ∀ x y : TwistVal, x.neg = true → (x.and y).neg = true) _ _ (ihB.2 hB)
      · exact (by decide : ∀ x y : TwistVal, y.neg = true → (x.and y).neg = true) _ _ (ihC.2 hC)
  | or B C ihB ihC =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases (TwistVal.isDesignated_or_iff _ _).mp h with hB | hC
      · exact (TwistVal.isDesignated_or_iff _ _).mpr (.inl (ihB.1 hB))
      · exact (TwistVal.isDesignated_or_iff _ _).mpr (.inr (ihC.1 hC))
    · have h' := (by decide : ∀ x y : TwistVal,
        (x.or y).neg = true → x.neg = true ∧ y.neg = true) _ _ h
      exact (by decide : ∀ x y : TwistVal,
        x.neg = true → y.neg = true → (x.or y).neg = true) _ _ (ihB.2 h'.1) (ihC.2 h'.2)
  | con B =>
    rcases eval_tripartition B with ⟨ht, hf⟩ | ⟨ht, hf⟩ | ⟨ht, hf⟩ <;>
      simp [evalFalse, evalTrue, TwistVal.conOp_eq_ite, ht, hf]
  | all x _ ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simp only [evalFalse_all, kripkeAll, TwistVal.pos_mk, Bool.and_eq_true] at h
      rw [evalTrue_all, TwistVal.pos_forallOp_eq_true_iff]
      intro b; cases b <;> [exact h.1.2; exact h.2]
    · simp only [evalFalse_all, kripkeAll, TwistVal.neg_mk] at h
      rw [evalTrue_all, TwistVal.neg_forallOp_eq_true_iff]
      exact ⟨false, by rw [update_const_false]; exact ih.2 h⟩
  | ex x _ ih =>
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simp only [evalFalse_ex, kripkeEx, TwistVal.pos_mk] at h
      rw [evalTrue_ex, TwistVal.pos_existsOp_eq_true_iff]
      exact ⟨false, by rw [update_const_false]; exact ih.1 h⟩
    · simp only [evalFalse_ex, kripkeEx, TwistVal.neg_mk, Bool.and_eq_true] at h
      rw [evalTrue_ex, TwistVal.neg_existsOp_eq_true_iff]
      intro b; cases b <;> [exact h.1.2; exact h.2]

private inductive IsWorld : (QFormula errataLang2 → TwistVal) → Prop
  | t (ρ env : ℕ → Bool) : IsWorld (evalTrue ρ env)
  | f : IsWorld evalFalse

private lemma IsWorld.neg {ev} (h : IsWorld ev) (X) : ev X.neg = (ev X).negOp := by cases h <;> rfl
private lemma IsWorld.and {ev} (h : IsWorld ev) (X Y) :
    ev (X.and Y) = (ev X).and (ev Y) := by cases h <;> rfl
private lemma IsWorld.or {ev} (h : IsWorld ev) (X Y) :
    ev (X.or Y) = (ev X).or (ev Y) := by cases h <;> rfl
private lemma IsWorld.con {ev} (h : IsWorld ev) (X) : ev X.con = (ev X).conOp := by cases h <;> rfl

private lemma eval_all_ex_pos_false {B C : QFormula errataLang2}
    (hBt : ∀ ρ env, (evalTrue ρ env B).rel = false) (hBf : (evalFalse B).rel = false) (x : ℕ) :
    (∀ {ev}, IsWorld ev → (ev ((C.and B.con).all x)).pos = false) ∧
    (∀ {ev}, IsWorld ev → (ev ((C.and B.con).ex x)).pos = false) := by
  have hF : (∀ ρ env, evalTrue ρ env (C.and B.con) = TwistVal.valF) ∧
      evalFalse (C.and B.con) = TwistVal.valF :=
    ⟨fun ρ env ↦ by
      dsimp only [evalTrue]; rw [TwistVal.conOp_eq_ite, hBt]; simp [TwistVal.and_valF],
     by dsimp only [evalFalse]; rw [TwistVal.conOp_eq_ite, hBf]; simp [TwistVal.and_valF]⟩
  refine ⟨?_, ?_⟩ <;> rintro _ (⟨ρ, env⟩ | _) <;>
    simp [evalTrue_all, evalTrue_ex, evalFalse_all, evalFalse_ex, kripkeAll, kripkeEx, hF.1, hF.2]

private lemma ndqfPrimeNoCD_kripke_sound
    {Γ : Set (QFormula errataLang2)} {A : QFormula errataLang2} (h : NDQFPrimeNoCD Γ A) :
    ∀ ⦃ev⦄, IsWorld ev → (∀ G ∈ Γ, (ev G).pos = true) → (ev A).pos = true := by
  induction h with
  | ax hm _ => exact fun _ _ hΓ ↦ hΓ _ hm
  | weak hsub _ ih => exact fun _ hev hΓ ↦ ih hev fun G hG ↦ hΓ G (hsub hG)
  | andIntro _ _ i1 i2 =>
    intro _ hev hΓ; rw [hev.and]
    exact (TwistVal.isDesignated_and_iff _ _).mpr ⟨i1 hev hΓ, i2 hev hΓ⟩
  | andElimLeft _ i =>
    intro _ hev hΓ; have h := i hev hΓ; rw [hev.and] at h
    exact ((TwistVal.isDesignated_and_iff _ _).mp h).1
  | andElimRight _ i =>
    intro _ hev hΓ; have h := i hev hΓ; rw [hev.and] at h
    exact ((TwistVal.isDesignated_and_iff _ _).mp h).2
  | orIntroLeft _ _ i =>
    intro _ hev hΓ; rw [hev.or]; exact (TwistVal.isDesignated_or_iff _ _).mpr (.inl (i hev hΓ))
  | orIntroRight _ _ i =>
    intro _ hev hΓ; rw [hev.or]; exact (TwistVal.isDesignated_or_iff _ _).mpr (.inr (i hev hΓ))
  | orElim _ _ _ i1 i2 i3 =>
    intro _ hev hΓ; have h := i1 hev hΓ; rw [hev.or] at h
    exact ((TwistVal.isDesignated_or_iff _ _).mp h).elim
      (fun hA ↦ i2 hev fun G hG ↦ (Set.mem_insert_iff.mp hG).elim (· ▸ hA) (hΓ G))
      (fun hB ↦ i3 hev fun G hG ↦ (Set.mem_insert_iff.mp hG).elim (· ▸ hB) (hΓ G))
  | negAndIntroLeft _ _ i =>
    intro _ hev hΓ; have h1 := i hev hΓ; rw [hev.neg] at h1; rw [hev.neg, hev.and]
    exact (by decide : ∀ x y : TwistVal, x.negOp.pos = true → (x.and y).negOp.pos = true) _ _ h1
  | negAndIntroRight _ _ i =>
    intro _ hev hΓ; have h1 := i hev hΓ; rw [hev.neg] at h1; rw [hev.neg, hev.and]
    exact (by decide : ∀ x y : TwistVal, y.negOp.pos = true → (x.and y).negOp.pos = true) _ _ h1
  | negAndElim _ _ _ i1 i2 i3 =>
    intro _ hev hΓ; have h := i1 hev hΓ; rw [hev.neg, hev.and] at h
    rcases (by decide : ∀ x y : TwistVal, (x.and y).negOp.pos = true →
      x.negOp.pos = true ∨ y.negOp.pos = true) _ _ h with hA | hB
    · rw [← hev.neg] at hA
      exact i2 hev fun G hG ↦ (Set.mem_insert_iff.mp hG).elim (· ▸ hA) (hΓ G)
    · rw [← hev.neg] at hB
      exact i3 hev fun G hG ↦ (Set.mem_insert_iff.mp hG).elim (· ▸ hB) (hΓ G)
  | negOrIntro _ _ i1 i2 =>
    intro _ hev hΓ; have h1 := i1 hev hΓ; have h2 := i2 hev hΓ
    rw [hev.neg] at h1 h2; rw [hev.neg, hev.or]
    exact (by decide : ∀ x y : TwistVal,
      x.negOp.pos = true → y.negOp.pos = true → (x.or y).negOp.pos = true) _ _ h1 h2
  | negOrElimLeft _ i =>
    intro _ hev hΓ; have h1 := i hev hΓ; rw [hev.neg, hev.or] at h1; rw [hev.neg]
    exact (by decide : ∀ x y : TwistVal, (x.or y).negOp.pos = true → x.negOp.pos = true) _ _ h1
  | negOrElimRight _ i =>
    intro _ hev hΓ; have h1 := i hev hΓ; rw [hev.neg, hev.or] at h1; rw [hev.neg]
    exact (by decide : ∀ x y : TwistVal, (x.or y).negOp.pos = true → y.negOp.pos = true) _ _ h1
  | dnIntro _ i | dnElim _ i =>
    intro _ hev hΓ
    have h1 := i hev hΓ
    simp only [hev.neg, TwistVal.negOp_negOp] at h1 ⊢
    exact h1
  | conNegIntro _ i | conNegElim _ i =>
    intro _ hev hΓ
    have h1 := i hev hΓ
    simp only [hev.con, hev.neg, TwistVal.conOp_negOp] at h1 ⊢
    exact h1
  | expCon _ _ _ _ i1 i2 i3 =>
    intro _ hev hΓ; have h1 := i1 hev hΓ; have h3 := i3 hev hΓ
    rw [hev.con] at h1; rw [hev.neg] at h3
    exact absurd ⟨i2 hev hΓ, h3⟩ (TwistVal.not_both_zero_one_of_rel h1).2
  | pemCon _ i =>
    intro _ hev hΓ; have h1 := i hev hΓ; rw [hev.con] at h1; rw [hev.or, hev.neg]
    exact (by decide : ∀ x : TwistVal, x.conOp.pos = true → (x.or x.negOp).pos = true) _ h1
  | conConIntro _ => exact fun _ hev _ ↦ by rw [hev.con, hev.con]; rfl
  | conAndIntro1 _ _ _ _ i1 i2 i3 i4 =>
    intro _ hev hΓ; have h1 := i1 hev hΓ; have h3 := i3 hev hΓ
    rw [hev.con] at h1 h3; rw [hev.con, hev.and]
    exact (by decide : ∀ x y : TwistVal, x.conOp.pos = true → x.pos = true →
      y.conOp.pos = true → y.pos = true → (x.and y).conOp.pos = true)
        _ _ h1 (i2 hev hΓ) h3 (i4 hev hΓ)
  | conAndIntro2Left _ _ _ i1 i2 =>
    intro _ hev hΓ; have h1 := i1 hev hΓ; have h2 := i2 hev hΓ
    rw [hev.con] at h1; rw [hev.neg] at h2; rw [hev.con, hev.and]
    exact (by decide : ∀ x y : TwistVal,
      x.conOp.pos = true → x.negOp.pos = true → (x.and y).conOp.pos = true) _ _ h1 h2
  | conAndIntro2Right _ _ _ i1 i2 =>
    intro _ hev hΓ; have h1 := i1 hev hΓ; have h2 := i2 hev hΓ
    rw [hev.con] at h1; rw [hev.neg] at h2; rw [hev.con, hev.and]
    exact (by decide : ∀ x y : TwistVal,
      y.conOp.pos = true → y.negOp.pos = true → (x.and y).conOp.pos = true) _ _ h1 h2
  | conAndElim1 _ _ _ i1 i2 i3 =>
    intro _ hev hΓ; have h1 := i1 hev hΓ
    rw [hev.con, hev.and] at h1; rw [hev.and, hev.con, hev.con]
    exact (by decide : ∀ x y : TwistVal, (x.and y).conOp.pos = true →
      x.pos = true → y.pos = true → (x.conOp.and y.conOp).pos = true)
        _ _ h1 (i2 hev hΓ) (i3 hev hΓ)
  | conAndElim2 _ _ i1 i2 =>
    intro _ hev hΓ; have h1 := i1 hev hΓ; have h2 := i2 hev hΓ
    rw [hev.con, hev.and] at h1; rw [hev.or, hev.neg, hev.neg] at h2
    rw [hev.or, hev.and, hev.and, hev.con, hev.con, hev.neg, hev.neg]
    exact (by decide : ∀ x y : TwistVal, (x.and y).conOp.pos = true →
      (x.negOp.or y.negOp).pos = true →
      ((x.conOp.and x.negOp).or (y.conOp.and y.negOp)).pos = true) _ _ h1 h2
  | conOrIntro1 _ _ _ _ i1 i2 i3 i4 =>
    intro _ hev hΓ; have h1 := i1 hev hΓ; have h2 := i2 hev hΓ
    have h3 := i3 hev hΓ; have h4 := i4 hev hΓ
    rw [hev.con] at h1 h3; rw [hev.neg] at h2 h4; rw [hev.con, hev.or]
    exact (by decide : ∀ x y : TwistVal, x.conOp.pos = true → x.negOp.pos = true →
      y.conOp.pos = true → y.negOp.pos = true → (x.or y).conOp.pos = true) _ _ h1 h2 h3 h4
  | conOrIntro2Left _ _ _ i1 i2 =>
    intro _ hev hΓ; have h1 := i1 hev hΓ; rw [hev.con] at h1; rw [hev.con, hev.or]
    exact (by decide : ∀ x y : TwistVal,
      x.conOp.pos = true → x.pos = true → (x.or y).conOp.pos = true) _ _ h1 (i2 hev hΓ)
  | conOrIntro2Right _ _ _ i1 i2 =>
    intro _ hev hΓ; have h1 := i1 hev hΓ; rw [hev.con] at h1; rw [hev.con, hev.or]
    exact (by decide : ∀ x y : TwistVal,
      y.conOp.pos = true → y.pos = true → (x.or y).conOp.pos = true) _ _ h1 (i2 hev hΓ)
  | conOrElim1 _ _ _ i1 i2 i3 =>
    intro _ hev hΓ; have h1 := i1 hev hΓ; have h2 := i2 hev hΓ; have h3 := i3 hev hΓ
    rw [hev.con, hev.or] at h1; rw [hev.neg] at h2 h3; rw [hev.and, hev.con, hev.con]
    exact (by decide : ∀ x y : TwistVal, (x.or y).conOp.pos = true →
      x.negOp.pos = true → y.negOp.pos = true → (x.conOp.and y.conOp).pos = true) _ _ h1 h2 h3
  | conOrElim2 _ _ i1 i2 =>
    intro _ hev hΓ; have h1 := i1 hev hΓ; have h2 := i2 hev hΓ
    rw [hev.con, hev.or] at h1; rw [hev.or] at h2
    rw [hev.or, hev.and, hev.and, hev.con, hev.con]
    exact (by decide : ∀ x y : TwistVal, (x.or y).conOp.pos = true → (x.or y).pos = true →
      ((x.conOp.and x).or (y.conOp.and y)).pos = true) _ _ h1 h2
  | @allIntro Γ₀ x A₀ c _ hcA hcΓ _ i =>
    have hstep : ∀ ρ env, (∀ G ∈ Γ₀, (evalTrue ρ env G).pos = true) →
        ∀ b, (evalTrue ρ (Function.update env x b) A₀).pos = true := fun ρ env hΓ b ↦ by
      rw [← evalTrue_update_const_subst (c := c) hcA]
      exact i (.t (Function.update ρ c b) env) fun G hG ↦ by
        rw [evalTrue_update_const_fresh (hcΓ G hG)]; exact hΓ G hG
    rintro _ (⟨ρ, env⟩ | _) hΓ
    · exact (TwistVal.pos_forallOp_eq_true_iff _).mpr (hstep ρ env hΓ)
    · have hΓt := fun G hG ↦ (evalFalse_pos_neg_le_evalTrue G).1 (hΓ G hG)
      simp only [evalFalse_all, kripkeAll, TwistVal.pos_mk, Bool.and_eq_true]
      exact ⟨⟨by have hm := i .f hΓ; rwa [evalFalse_substConst] at hm, hstep _ _ hΓt false⟩,
        hstep _ _ hΓt true⟩
  | @allElim Γ₀ x A₀ c _ i =>
    rintro _ (⟨ρ, env⟩ | _) hΓ
    · rw [evalTrue_substConst]
      exact (TwistVal.pos_forallOp_eq_true_iff _).mp (i (.t ρ env) hΓ) (ρ c)
    · have hm := i .f hΓ
      simp only [evalFalse_all, kripkeAll, TwistVal.pos_mk, Bool.and_eq_true] at hm
      rw [evalFalse_substConst]; exact hm.1.1
  | @exIntro Γ₀ x A₀ c _ _ i =>
    rintro _ (⟨ρ, env⟩ | _) hΓ
    · have hm := i (.t ρ env) hΓ; rw [evalTrue_substConst] at hm
      exact (TwistVal.pos_existsOp_eq_true_iff _).mpr ⟨ρ c, hm⟩
    · have hm := i .f hΓ; rw [evalFalse_substConst] at hm; exact hm
  | @exElim Γ₀ x A₀ C₀ c hcA hcC hcΓ _ _ i1 i2 =>
    rintro _ (⟨ρ, env⟩ | _) hΓ
    · rcases (TwistVal.pos_existsOp_eq_true_iff _).mp (i1 (.t ρ env) hΓ) with ⟨b, hb⟩
      rw [← evalTrue_update_const_fresh (c := c) (b := b) hcC]
      exact i2 (.t (Function.update ρ c b) env) fun G hG ↦ (Set.mem_insert_iff.mp hG).elim
        (fun e ↦ e ▸ by rwa [evalTrue_update_const_subst hcA])
        (fun hGG ↦ by rw [evalTrue_update_const_fresh (hcΓ G hGG)]; exact hΓ G hGG)
    · exact i2 .f fun G hG ↦ (Set.mem_insert_iff.mp hG).elim
        (fun e ↦ e ▸ by rw [evalFalse_substConst]; exact i1 .f hΓ) (hΓ G)
  | @negAllIntro Γ₀ x A₀ c _ _ i =>
    rintro _ (⟨ρ, env⟩ | _) hΓ
    · have hm := i (.t ρ env) hΓ
      dsimp only [evalTrue] at hm ⊢; rw [TwistVal.pos_negOp, evalTrue_substConst] at hm
      exact (TwistVal.neg_forallOp_eq_true_iff _).mpr ⟨ρ c, hm⟩
    · have hm := i .f hΓ; dsimp only [evalFalse] at hm ⊢
      rwa [TwistVal.pos_negOp, evalFalse_substConst] at hm
  | @negAllElim Γ₀ x A₀ C₀ c hcA hcC hcΓ _ _ i1 i2 =>
    rintro _ (⟨ρ, env⟩ | _) hΓ
    · rcases (TwistVal.neg_forallOp_eq_true_iff _).mp (i1 (.t ρ env) hΓ) with ⟨b, hb⟩
      rw [← evalTrue_update_const_fresh (c := c) (b := b) hcC]
      exact i2 (.t (Function.update ρ c b) env) fun G hG ↦ (Set.mem_insert_iff.mp hG).elim
        (fun e ↦ e ▸ by
          dsimp only [evalTrue]; rwa [TwistVal.pos_negOp, evalTrue_update_const_subst hcA])
        (fun hGG ↦ by rw [evalTrue_update_const_fresh (hcΓ G hGG)]; exact hΓ G hGG)
    · exact i2 .f fun G hG ↦ (Set.mem_insert_iff.mp hG).elim
        (fun e ↦ e ▸ by
          dsimp only [evalFalse]; rw [TwistVal.pos_negOp, evalFalse_substConst]; exact i1 .f hΓ)
        (hΓ G)
  | @negExIntro Γ₀ x A₀ c _ hcA hcΓ _ i =>
    have hstep : ∀ ρ env, (∀ G ∈ Γ₀, (evalTrue ρ env G).pos = true) →
        ∀ b, (evalTrue ρ (Function.update env x b) A₀).neg = true := fun ρ env hΓ b ↦ by
      rw [← evalTrue_update_const_subst (c := c) hcA, ← TwistVal.pos_negOp]
      exact i (.t (Function.update ρ c b) env) fun G hG ↦ by
        rw [evalTrue_update_const_fresh (hcΓ G hG)]; exact hΓ G hG
    rintro _ (⟨ρ, env⟩ | _) hΓ
    · exact (TwistVal.neg_existsOp_eq_true_iff _).mpr (hstep ρ env hΓ)
    · have hΓt := fun G hG ↦ (evalFalse_pos_neg_le_evalTrue G).1 (hΓ G hG)
      have hm' : (evalFalse A₀).neg = true := by
        have hm := i .f hΓ
        dsimp only [evalFalse] at hm
        rwa [TwistVal.pos_negOp, evalFalse_substConst] at hm
      simp only [evalFalse, kripkeEx, TwistVal.pos_negOp, TwistVal.neg_mk, Bool.and_eq_true]
      exact ⟨⟨hm', hstep _ _ hΓt false⟩, hstep _ _ hΓt true⟩
  | @negExElim Γ₀ x A₀ c _ i =>
    rintro _ (⟨ρ, env⟩ | _) hΓ
    · dsimp only [evalTrue]; rw [TwistVal.pos_negOp, evalTrue_substConst]
      exact (TwistVal.neg_existsOp_eq_true_iff _).mp (i (.t ρ env) hΓ) (ρ c)
    · have hm := i .f hΓ; simp only [evalFalse, kripkeEx, TwistVal.pos_negOp,
        TwistVal.neg_mk, Bool.and_eq_true] at hm ⊢
      rw [evalFalse_substConst]; exact hm.1.1
  | @conAllIntro1 Γ₀ x B _ i | @conAllIntro2 Γ₀ x B _ i =>
    rintro _ hev hΓ
    rcases eval_tripartition B with ⟨hBt, hBf⟩ | ⟨hBt, hBf⟩ | ⟨hBt, hBf⟩
    · cases hev <;> simp [evalTrue, evalFalse, kripkeAll, hBt, hBf]
    · cases hev <;> simp [evalTrue, evalFalse, kripkeAll, hBt, hBf]
    · first
      | exact absurd (i hev hΓ) (by rw [(eval_all_ex_pos_false (C := B) hBt hBf x).1 hev]; decide)
      | exact absurd (i hev hΓ)
          (by rw [(eval_all_ex_pos_false (C := B.neg) hBt hBf x).2 hev]; decide)
  | @conAllElim Γ₀ x B _ i =>
    rintro _ hev hΓ
    rcases eval_tripartition B with ⟨hBt, hBf⟩ | ⟨hBt, hBf⟩ | ⟨hBt, hBf⟩
    · cases hev <;> simp [evalTrue, evalFalse, kripkeAll, hBt, hBf]
    · cases hev <;> simp [evalTrue, evalFalse, kripkeEx, hBt, hBf]
    · have hm := i hev hΓ; rw [hev.con, TwistVal.conOp_eq_ite] at hm
      cases hev with
      | t ρ env => rw [(eval_all_rel_false hBt hBf).1] at hm; exact absurd hm (by decide)
      | f => rw [(eval_all_rel_false hBt hBf).2] at hm; exact absurd hm (by decide)
  | @conExIntro1 Γ₀ x B _ i | @conExIntro2 Γ₀ x B _ i =>
    rintro _ hev hΓ
    rcases eval_tripartition B with ⟨hBt, hBf⟩ | ⟨hBt, hBf⟩ | ⟨hBt, hBf⟩
    · cases hev <;> simp [evalTrue, evalFalse, kripkeEx, hBt, hBf]
    · cases hev <;> simp [evalTrue, evalFalse, kripkeEx, hBt, hBf]
    · first
      | exact absurd (i hev hΓ) (by rw [(eval_all_ex_pos_false (C := B) hBt hBf x).2 hev]; decide)
      | exact absurd (i hev hΓ)
          (by rw [(eval_all_ex_pos_false (C := B.neg) hBt hBf x).1 hev]; decide)
  | @conExElim Γ₀ x B _ i =>
    rintro _ hev hΓ
    rcases eval_tripartition B with ⟨hBt, hBf⟩ | ⟨hBt, hBf⟩ | ⟨hBt, hBf⟩
    · cases hev <;> simp [evalTrue, evalFalse, kripkeEx, hBt, hBf]
    · cases hev <;> simp [evalTrue, evalFalse, kripkeAll, hBt, hBf]
    · have hm := i hev hΓ; rw [hev.con, TwistVal.conOp_eq_ite] at hm
      cases hev with
      | t ρ env => rw [(eval_ex_rel_false hBt hBf).1] at hm; exact absurd hm (by decide)
      | f => rw [(eval_ex_rel_false hBt hBf).2] at hm; exact absurd hm (by decide)
  | @cdPosRel Γ₀ x B₀ A₀ hsB _ i =>
    rintro _ hev hΓ
    rcases eval_tripartition A₀ with ⟨hAt, hAf⟩ | ⟨hAt, hAf⟩ | ⟨hAt, hAf⟩
    · cases hev <;> simp [evalTrue, evalFalse, kripkeAll, hAt, hAf]
    · cases hev with
      | t ρ env =>
        have hm := (TwistVal.pos_forallOp_eq_true_iff _).mp (i (.t ρ env) hΓ) false
        simp only [evalTrue, hAt, TwistVal.conOp_valF, TwistVal.and_valF, TwistVal.or_valF,
          TwistVal.forallOp_const] at hm ⊢
        rwa [evalTrue_eqOn_freeVars B₀ ρ (fun z hz ↦ by simp [hsB.1] at hz)] at hm
      | f =>
        have hk : kripkeAll TwistVal.valF (fun _ ↦ TwistVal.valF) = TwistVal.valF := by decide
        have hm := i .f hΓ
        simp only [evalFalse_all, kripkeAll, TwistVal.pos_mk, Bool.and_eq_true] at hm
        have hm0 := hm.1.1
        simp only [evalFalse, hAt, hAf, hk, TwistVal.conOp_valF, TwistVal.and_valF,
          TwistVal.or_valF] at hm0 ⊢
        exact hm0
    · cases hev with
      | t ρ env =>
        have hpr1 : evalTrue ρ (Function.update env x false) (B₀.or (A₀.con.and A₀)) =
            evalTrue ρ (Function.update env x false) B₀ := by
          change (evalTrue ρ (Function.update env x false) B₀).or
            ((evalTrue ρ (Function.update env x false) A₀).conOp.and _) = _
          rw [TwistVal.conOp_eq_ite, hAt]; simp
        have hpr2 : evalTrue ρ env (B₀.or ((A₀.all x).con.and (A₀.all x))) =
            evalTrue ρ env B₀ := by
          change (evalTrue ρ env B₀).or ((evalTrue ρ env (A₀.all x)).conOp.and _) = _
          rw [TwistVal.conOp_eq_ite, (eval_all_rel_false hAt hAf).1]; simp
        have hm := (TwistVal.pos_forallOp_eq_true_iff _).mp (i (.t ρ env) hΓ) false
        rw [hpr1, evalTrue_eqOn_freeVars B₀ ρ (fun z hz ↦ by simp [hsB.1] at hz)] at hm
        rwa [hpr2]
      | f =>
        have hm := i .f hΓ
        simp only [evalFalse_all, kripkeAll, TwistVal.pos_mk, Bool.and_eq_true] at hm
        have hm0 := hm.1.1
        have hpf1 : evalFalse (B₀.or (A₀.con.and A₀)) = evalFalse B₀ := by
          change (evalFalse B₀).or ((evalFalse A₀).conOp.and _) = _
          rw [TwistVal.conOp_eq_ite, hAf]; simp
        have hpf2 : evalFalse (B₀.or ((A₀.all x).con.and (A₀.all x))) = evalFalse B₀ := by
          change (evalFalse B₀).or ((evalFalse (A₀.all x)).conOp.and _) = _
          rw [TwistVal.conOp_eq_ite, (eval_all_rel_false hAt hAf).2]; simp
        rw [hpf1] at hm0; rwa [hpf2]

/-- `NDQFPrimeNoCD` cannot derive the constant-domain schema `∀ x₀ (q ∨ P(x₀)) ⊢ q ∨ ∀ x₀ P(x₀)`. -/
theorem not_ndqfPrimeNoCD_cd_instance :
    ¬NDQFPrimeNoCD {(qSent.or pForm).all 0} (qSent.or (pForm.all 0)) := by
  intro h
  have hsound := ndqfPrimeNoCD_kripke_sound h .f fun G hG ↦ by
    rw [Set.mem_singleton_iff.mp hG]
    simp only [kripkeAll, TwistVal.pos_mk, qSent, pForm, evalTrue, evalFalse, evalTerm,
      Function.update_self]
    decide
  simp only [kripkeAll, qSent, pForm, evalTrue, evalFalse, evalTerm, Function.update_self] at hsound
  revert hsound
  decide

/-- There exists a first-order language `L` with infinitely many constants and nonempty predicate
symbols, a premise set `Γ`, and a sentence `A` such that `NDQF Γ A` holds while
`NDQFPrimeNoCD Γ A` fails. -/
theorem exists_ndqf_not_ndqfPrimeNoCD :
    ∃ (L : Language.{0, 0}) (_ : Infinite L.Constants) (_ : Nonempty (Σ n, L.Relations n))
      (Γ : Set (QFormula L)) (A : QFormula L),
      NDQF Γ A ∧ ¬NDQFPrimeNoCD Γ A :=
  ⟨errataLang2, inferInstance, ⟨⟨1, ()⟩⟩, {(qSent.or pForm).all 0}, qSent.or (pForm.all 0),
    ndqf_cd_instance, not_ndqfPrimeNoCD_cd_instance⟩

/-! ### 3. Erratum 3: Omitted Unary $\circ$-Rules in $ND'_F$ (Proposition 3.1) -/

/-- Literal formalization of the system $ND'_F$ as stated in Proposition 3.1
(`QLETF+.tex`, lines 795–838), extending `NDFMinus` with only the ten binary $\circ$-propagation
rules for `∧` and `∨`, omitting the three unary rules `conConIntro` ($I\circ\circ$),
`conNegIntro` ($I\circ\neg$), and `conNegElim` ($E\circ\neg$) of Definition 2.2. -/
inductive NDFPrimePaperProp31 {V : Type*} : Set (PropFormula V) → PropFormula V → Prop
  | ax {Γ} {A : PropFormula V} (h : A ∈ Γ) : NDFPrimePaperProp31 Γ A
  | andIntro {Γ} {A B : PropFormula V} :
      NDFPrimePaperProp31 Γ A → NDFPrimePaperProp31 Γ B → NDFPrimePaperProp31 Γ (A.and B)
  | andElimLeft {Γ} {A B : PropFormula V} :
      NDFPrimePaperProp31 Γ (A.and B) → NDFPrimePaperProp31 Γ A
  | andElimRight {Γ} {A B : PropFormula V} :
      NDFPrimePaperProp31 Γ (A.and B) → NDFPrimePaperProp31 Γ B
  | orIntroLeft {Γ} {A B : PropFormula V} :
      NDFPrimePaperProp31 Γ A → NDFPrimePaperProp31 Γ (A.or B)
  | orIntroRight {Γ} {A B : PropFormula V} :
      NDFPrimePaperProp31 Γ B → NDFPrimePaperProp31 Γ (A.or B)
  | orElim {Γ} {A B C : PropFormula V} :
      NDFPrimePaperProp31 Γ (A.or B) → NDFPrimePaperProp31 (insert A Γ) C →
        NDFPrimePaperProp31 (insert B Γ) C → NDFPrimePaperProp31 Γ C
  | negAndIntroLeft {Γ} {A B : PropFormula V} :
      NDFPrimePaperProp31 Γ A.neg → NDFPrimePaperProp31 Γ (A.and B).neg
  | negAndIntroRight {Γ} {A B : PropFormula V} :
      NDFPrimePaperProp31 Γ B.neg → NDFPrimePaperProp31 Γ (A.and B).neg
  | negAndElim {Γ} {A B C : PropFormula V} :
      NDFPrimePaperProp31 Γ (A.and B).neg → NDFPrimePaperProp31 (insert A.neg Γ) C →
        NDFPrimePaperProp31 (insert B.neg Γ) C → NDFPrimePaperProp31 Γ C
  | negOrIntro {Γ} {A B : PropFormula V} :
      NDFPrimePaperProp31 Γ A.neg → NDFPrimePaperProp31 Γ B.neg →
        NDFPrimePaperProp31 Γ (A.or B).neg
  | negOrElimLeft {Γ} {A B : PropFormula V} :
      NDFPrimePaperProp31 Γ (A.or B).neg → NDFPrimePaperProp31 Γ A.neg
  | negOrElimRight {Γ} {A B : PropFormula V} :
      NDFPrimePaperProp31 Γ (A.or B).neg → NDFPrimePaperProp31 Γ B.neg
  | dnIntro {Γ} {A : PropFormula V} :
      NDFPrimePaperProp31 Γ A → NDFPrimePaperProp31 Γ A.neg.neg
  | dnElim {Γ} {A : PropFormula V} :
      NDFPrimePaperProp31 Γ A.neg.neg → NDFPrimePaperProp31 Γ A
  | expCon {Γ} {A B : PropFormula V} :
      NDFPrimePaperProp31 Γ A.con → NDFPrimePaperProp31 Γ A → NDFPrimePaperProp31 Γ A.neg →
        NDFPrimePaperProp31 Γ B
  | pemCon {Γ} {A : PropFormula V} :
      NDFPrimePaperProp31 Γ A.con → NDFPrimePaperProp31 Γ (A.or A.neg)
  | conAndIntro1 {Γ} {A B : PropFormula V} :
      NDFPrimePaperProp31 Γ A.con → NDFPrimePaperProp31 Γ A →
        NDFPrimePaperProp31 Γ B.con → NDFPrimePaperProp31 Γ B → NDFPrimePaperProp31 Γ (A.and B).con
  | conAndIntro2Left {Γ} {A B : PropFormula V} :
      NDFPrimePaperProp31 Γ A.con → NDFPrimePaperProp31 Γ A.neg →
        NDFPrimePaperProp31 Γ (A.and B).con
  | conAndIntro2Right {Γ} {A B : PropFormula V} :
      NDFPrimePaperProp31 Γ B.con → NDFPrimePaperProp31 Γ B.neg →
        NDFPrimePaperProp31 Γ (A.and B).con
  | conAndElim1 {Γ} {A B : PropFormula V} :
      NDFPrimePaperProp31 Γ (A.and B).con → NDFPrimePaperProp31 Γ A →
        NDFPrimePaperProp31 Γ B → NDFPrimePaperProp31 Γ (A.con.and B.con)
  | conAndElim2 {Γ} {A B : PropFormula V} :
      NDFPrimePaperProp31 Γ (A.and B).con → NDFPrimePaperProp31 Γ (A.neg.or B.neg) →
        NDFPrimePaperProp31 Γ ((A.con.and A.neg).or (B.con.and B.neg))
  | conOrIntro1 {Γ} {A B : PropFormula V} :
      NDFPrimePaperProp31 Γ A.con → NDFPrimePaperProp31 Γ A.neg →
        NDFPrimePaperProp31 Γ B.con → NDFPrimePaperProp31 Γ B.neg →
          NDFPrimePaperProp31 Γ (A.or B).con
  | conOrIntro2Left {Γ} {A B : PropFormula V} :
      NDFPrimePaperProp31 Γ A.con → NDFPrimePaperProp31 Γ A → NDFPrimePaperProp31 Γ (A.or B).con
  | conOrIntro2Right {Γ} {A B : PropFormula V} :
      NDFPrimePaperProp31 Γ B.con → NDFPrimePaperProp31 Γ B → NDFPrimePaperProp31 Γ (A.or B).con
  | conOrElim1 {Γ} {A B : PropFormula V} :
      NDFPrimePaperProp31 Γ (A.or B).con → NDFPrimePaperProp31 Γ A.neg →
        NDFPrimePaperProp31 Γ B.neg → NDFPrimePaperProp31 Γ (A.con.and B.con)
  | conOrElim2 {Γ} {A B : PropFormula V} :
      NDFPrimePaperProp31 Γ (A.or B).con → NDFPrimePaperProp31 Γ (A.or B) →
        NDFPrimePaperProp31 Γ ((A.con.and A).or (B.con.and B))

/-- Every derivation in `NDFPrimePaperProp31` requires a nonempty premise set, since every rule
has at least one premise. -/
theorem NDFPrimePaperProp31.nonempty_premises {V : Type*} {Γ : Set (PropFormula V)}
    {A : PropFormula V} (h : NDFPrimePaperProp31 Γ A) : Γ.Nonempty := by
  induction h with
  | ax hm => exact ⟨_, hm⟩
  | andIntro _ _ i1 _ | orElim _ _ _ i1 _ _ | negAndElim _ _ _ i1 _ _ | negOrIntro _ _ i1 _
  | expCon _ _ _ i1 _ _ | conAndIntro1 _ _ _ _ i1 _ _ _ | conAndIntro2Left _ _ i1 _
  | conAndIntro2Right _ _ i1 _ | conAndElim1 _ _ _ i1 _ _ | conAndElim2 _ _ i1 _
  | conOrIntro1 _ _ _ _ i1 _ _ _ | conOrIntro2Left _ _ i1 _ | conOrIntro2Right _ _ i1 _
  | conOrElim1 _ _ _ i1 _ _ | conOrElim2 _ _ i1 _ => exact i1
  | andElimLeft _ i | andElimRight _ i | orIntroLeft _ i | orIntroRight _ i
  | negAndIntroLeft _ i | negAndIntroRight _ i | negOrElimLeft _ i | negOrElimRight _ i
  | dnIntro _ i | dnElim _ i | pemCon _ i => exact i

/-- `NDFPrimePaperProp31` cannot derive any formula from the empty premise set `∅`. -/
theorem not_ndfPrimePaperProp31_empty {V : Type*} (A : PropFormula V) :
    ¬NDFPrimePaperProp31 (V := V) ∅ A := fun h ↦
  h.nonempty_premises.ne_empty rfl

private structure QuadVal where
  pos : Bool
  neg : Bool
  rel : Bool
  negRel : Bool
  classical_ok : (rel = true ∨ negRel = true) → neg = !pos

private def QuadVal.and (a b : QuadVal) : QuadVal where
  pos := a.pos && b.pos
  neg := a.neg || b.neg
  rel := (a.pos && a.rel && b.pos && b.rel) || (a.neg && a.rel) || (b.neg && b.rel)
  negRel := false
  classical_ok := by
    rintro (h | h)
    · rcases a with ⟨ap, an, ar, anr, ha⟩
      rcases b with ⟨bp, bn, br, bnr, hb⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with (⟨⟨⟨hap, har⟩, hbp⟩, hbr⟩ | ⟨han, har⟩) | ⟨hbn, hbr⟩
      · have han := ha (Or.inl har)
        have hbn := hb (Or.inl hbr)
        simp [hap, hbp, han, hbn]
      · have hap := ha (Or.inl har)
        cases ap
        · simp [han]
        · rw [han] at hap; cases hap
      · have hbp := hb (Or.inl hbr)
        cases bp
        · simp [hbn]
        · rw [hbn] at hbp; cases hbp
    · cases h

private def QuadVal.or (a b : QuadVal) : QuadVal where
  pos := a.pos || b.pos
  neg := a.neg && b.neg
  rel := (a.neg && a.rel && b.neg && b.rel) || (a.pos && a.rel) || (b.pos && b.rel)
  negRel := false
  classical_ok := by
    rintro (h | h)
    · rcases a with ⟨ap, an, ar, anr, ha⟩
      rcases b with ⟨bp, bn, br, bnr, hb⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true] at h
      dsimp only
      rcases h with (⟨⟨⟨_han, har⟩, _hbn⟩, hbr⟩ | ⟨hap, har⟩) | ⟨hbp, hbr⟩
      · have hap := ha (Or.inl har)
        have hbp := hb (Or.inl hbr)
        simp [hap, hbp]
      · have han := ha (Or.inl har)
        simp [han, hap]
      · have hbn := hb (Or.inl hbr)
        simp [hbn, hbp]
    · cases h

private def QuadVal.negOp (a : QuadVal) : QuadVal where
  pos := a.neg
  neg := a.pos
  rel := a.negRel
  negRel := a.rel
  classical_ok := by
    rcases a with ⟨p, n, r, nr, ha⟩
    intro h
    have hok := ha (Or.symm h)
    dsimp only
    rw [hok]
    cases p <;> rfl

private def QuadVal.conOp (a : QuadVal) : QuadVal where
  pos := a.rel
  neg := !a.rel
  rel := true
  negRel := true
  classical_ok := fun _ ↦ rfl

private def evalQuad {V : Type*} (v : V → QuadVal) : PropFormula V → QuadVal
  | .atom p => v p
  | .neg A => (evalQuad v A).negOp
  | .and A B => (evalQuad v A).and (evalQuad v B)
  | .or A B => (evalQuad v A).or (evalQuad v B)
  | .con A => (evalQuad v A).conOp

private lemma evalQuad_sound {V : Type*} {Γ : Set (PropFormula V)} {A : PropFormula V}
    (h : NDFPrimePaperProp31 Γ A) (v : V → QuadVal)
    (hΓ : ∀ B ∈ Γ, (evalQuad v B).pos = true) : (evalQuad v A).pos = true := by
  induction h with
  | ax hm => exact hΓ _ hm
  | andIntro _ _ i1 i2 => simp [evalQuad, QuadVal.and, i1 hΓ, i2 hΓ]
  | andElimLeft _ i =>
    have hi := i hΓ
    simp only [evalQuad, QuadVal.and, Bool.and_eq_true] at hi
    exact hi.1
  | andElimRight _ i =>
    have hi := i hΓ
    simp only [evalQuad, QuadVal.and, Bool.and_eq_true] at hi
    exact hi.2
  | orIntroLeft _ i => simp [evalQuad, QuadVal.or, i hΓ]
  | orIntroRight _ i => simp [evalQuad, QuadVal.or, i hΓ]
  | orElim _ _ _ i1 i2 i3 =>
    have h1 := i1 hΓ
    simp only [evalQuad, QuadVal.or, Bool.or_eq_true] at h1
    rcases h1 with hA | hB
    · exact i2 (Set.forall_mem_insert.mpr ⟨hA, hΓ⟩)
    · exact i3 (Set.forall_mem_insert.mpr ⟨hB, hΓ⟩)
  | negAndIntroLeft _ i =>
    have hi := i hΓ
    simp only [evalQuad, QuadVal.negOp] at hi
    simp [evalQuad, QuadVal.negOp, QuadVal.and, hi]
  | negAndIntroRight _ i =>
    have hi := i hΓ
    simp only [evalQuad, QuadVal.negOp] at hi
    simp [evalQuad, QuadVal.negOp, QuadVal.and, hi]
  | negAndElim _ _ _ i1 i2 i3 =>
    have h1 := i1 hΓ
    simp only [evalQuad, QuadVal.negOp, QuadVal.and, Bool.or_eq_true] at h1
    rcases h1 with hA | hB
    · exact i2 (Set.forall_mem_insert.mpr ⟨hA, hΓ⟩)
    · exact i3 (Set.forall_mem_insert.mpr ⟨hB, hΓ⟩)
  | negOrIntro _ _ i1 i2 =>
    have h1 := i1 hΓ
    have h2 := i2 hΓ
    simp only [evalQuad, QuadVal.negOp] at h1 h2
    simp [evalQuad, QuadVal.negOp, QuadVal.or, h1, h2]
  | negOrElimLeft _ i =>
    have hi := i hΓ
    simp only [evalQuad, QuadVal.negOp, QuadVal.or, Bool.and_eq_true] at hi
    exact hi.1
  | negOrElimRight _ i =>
    have hi := i hΓ
    simp only [evalQuad, QuadVal.negOp, QuadVal.or, Bool.and_eq_true] at hi
    exact hi.2
  | dnIntro _ i => simpa [evalQuad, QuadVal.negOp] using i hΓ
  | dnElim _ i => simpa [evalQuad, QuadVal.negOp] using i hΓ
  | @expCon _ A₀ _ _ _ _ i1 i2 i3 =>
    have h1 := i1 hΓ
    have h2 := i2 hΓ
    have h3 := i3 hΓ
    simp only [evalQuad, QuadVal.conOp] at h1
    simp only [evalQuad, QuadVal.negOp] at h3
    have hok := (evalQuad v A₀).classical_ok (Or.inl h1)
    rw [h2] at hok
    cases h3.symm.trans hok
  | @pemCon _ A₀ _ i =>
    have h1 := i hΓ
    simp only [evalQuad, QuadVal.conOp] at h1
    have hok := (evalQuad v A₀).classical_ok (Or.inl h1)
    simp only [evalQuad, QuadVal.or, QuadVal.negOp, Bool.or_eq_true]
    cases hp : (evalQuad v A₀).pos
    · simp only [hp, Bool.not_false] at hok
      exact .inr hok
    · exact .inl rfl
  | conAndIntro1 _ _ _ _ i1 i2 i3 i4 =>
    have h1 := i1 hΓ
    have h2 := i2 hΓ
    have h3 := i3 hΓ
    have h4 := i4 hΓ
    simp only [evalQuad, QuadVal.conOp] at h1 h3
    simp [evalQuad, QuadVal.conOp, QuadVal.and, h1, h2, h3, h4]
  | conAndIntro2Left _ _ i1 i2 =>
    have h1 := i1 hΓ
    have h2 := i2 hΓ
    simp only [evalQuad, QuadVal.conOp, QuadVal.negOp] at h1 h2
    simp [evalQuad, QuadVal.conOp, QuadVal.and, h1, h2]
  | conAndIntro2Right _ _ i1 i2 =>
    have h1 := i1 hΓ
    have h2 := i2 hΓ
    simp only [evalQuad, QuadVal.conOp, QuadVal.negOp] at h1 h2
    simp [evalQuad, QuadVal.conOp, QuadVal.and, h1, h2]
  | @conAndElim1 _ A₀ B₀ _ _ _ i1 i2 i3 =>
    have h1 := i1 hΓ
    have h2 := i2 hΓ
    have h3 := i3 hΓ
    simp only [evalQuad, QuadVal.conOp, QuadVal.and] at h1 ⊢
    rcases hA : evalQuad v A₀ with ⟨ap, an, ar, anr, ha⟩
    rcases hB : evalQuad v B₀ with ⟨bp, bn, br, bnr, hb⟩
    simp only [hA, hB, Bool.or_eq_true, Bool.and_eq_true] at h1 h2 h3 ⊢
    rcases h1 with (⟨⟨⟨_, har⟩, _⟩, hbr⟩ | ⟨han, har⟩) | ⟨hbn, hbr⟩
    · exact ⟨har, hbr⟩
    · have hca := ha (Or.inl har)
      rw [h2, han] at hca
      cases hca
    · have hcb := hb (Or.inl hbr)
      rw [h3, hbn] at hcb
      cases hcb
  | @conAndElim2 _ A₀ B₀ _ _ i1 i2 =>
    have h1 := i1 hΓ
    have h2 := i2 hΓ
    simp only [evalQuad, QuadVal.conOp, QuadVal.negOp, QuadVal.and, QuadVal.or] at h1 h2 ⊢
    rcases hA : evalQuad v A₀ with ⟨ap, an, ar, anr, ha⟩
    rcases hB : evalQuad v B₀ with ⟨bp, bn, br, bnr, hb⟩
    simp only [hA, hB, Bool.or_eq_true, Bool.and_eq_true] at h1 h2 ⊢
    rcases h1 with (⟨⟨⟨hap, har⟩, hbp⟩, hbr⟩ | ⟨han, har⟩) | ⟨hbn, hbr⟩
    · have hca := ha (Or.inl har)
      have hcb := hb (Or.inl hbr)
      rcases h2 with h | h
      · rw [hap, h] at hca; cases hca
      · rw [hbp, h] at hcb; cases hcb
    · exact .inl ⟨har, han⟩
    · exact .inr ⟨hbr, hbn⟩
  | conOrIntro1 _ _ _ _ i1 i2 i3 i4 =>
    have h1 := i1 hΓ
    have h2 := i2 hΓ
    have h3 := i3 hΓ
    have h4 := i4 hΓ
    simp only [evalQuad, QuadVal.conOp, QuadVal.negOp] at h1 h2 h3 h4
    simp [evalQuad, QuadVal.conOp, QuadVal.or, h1, h2, h3, h4]
  | conOrIntro2Left _ _ i1 i2 =>
    have h1 := i1 hΓ
    have h2 := i2 hΓ
    simp only [evalQuad, QuadVal.conOp] at h1
    simp [evalQuad, QuadVal.conOp, QuadVal.or, h1, h2]
  | conOrIntro2Right _ _ i1 i2 =>
    have h1 := i1 hΓ
    have h2 := i2 hΓ
    simp only [evalQuad, QuadVal.conOp] at h1
    simp [evalQuad, QuadVal.conOp, QuadVal.or, h1, h2]
  | @conOrElim1 _ A₀ B₀ _ _ _ i1 i2 i3 =>
    have h1 := i1 hΓ
    have h2 := i2 hΓ
    have h3 := i3 hΓ
    simp only [evalQuad, QuadVal.conOp, QuadVal.negOp, QuadVal.or, QuadVal.and] at h1 h2 h3 ⊢
    rcases hA : evalQuad v A₀ with ⟨ap, an, ar, anr, ha⟩
    rcases hB : evalQuad v B₀ with ⟨bp, bn, br, bnr, hb⟩
    simp only [hA, hB, Bool.or_eq_true, Bool.and_eq_true] at h1 h2 h3 ⊢
    rcases h1 with (⟨⟨⟨_, har⟩, _⟩, hbr⟩ | ⟨hap, har⟩) | ⟨hbp, hbr⟩
    · exact ⟨har, hbr⟩
    · have hca := ha (Or.inl har)
      rw [hap, h2] at hca
      cases hca
    · have hcb := hb (Or.inl hbr)
      rw [hbp, h3] at hcb
      cases hcb
  | @conOrElim2 _ A₀ B₀ _ _ i1 i2 =>
    have h1 := i1 hΓ
    have h2 := i2 hΓ
    simp only [evalQuad, QuadVal.conOp, QuadVal.or, QuadVal.and] at h1 h2 ⊢
    rcases hA : evalQuad v A₀ with ⟨ap, an, ar, anr, ha⟩
    rcases hB : evalQuad v B₀ with ⟨bp, bn, br, bnr, hb⟩
    simp only [hA, hB, Bool.or_eq_true, Bool.and_eq_true] at h1 h2 ⊢
    rcases h1 with (⟨⟨⟨han, har⟩, hbn⟩, hbr⟩ | ⟨hap, har⟩) | ⟨hbp, hbr⟩
    · have hca := ha (Or.inl har)
      have hcb := hb (Or.inl hbr)
      rcases h2 with h | h
      · rw [han, h] at hca; cases hca
      · rw [hbn, h] at hcb; cases hcb
    · exact .inl ⟨har, hap⟩
    · exact .inr ⟨hbr, hbp⟩

/-- `NDFPrimePaperProp31` fails to derive `∘(¬p)` from `∘p` (rule $I\circ\neg$). -/
theorem not_ndfPrimePaperProp31_con_to_con_neg :
    ¬NDFPrimePaperProp31 {(PropFormula.atom (0 : ℕ)).con} (PropFormula.atom (0 : ℕ)).neg.con := by
  intro h
  have hs := evalQuad_sound h (fun _ ↦ ⟨true, false, true, false, fun _ ↦ rfl⟩)
    (fun B hB ↦ by rw [Set.mem_singleton_iff.mp hB]; rfl)
  cases hs

/-- `NDFPrimePaperProp31` fails to derive `∘p` from `∘(¬p)` (rule $E\circ\neg$). -/
theorem not_ndfPrimePaperProp31_con_neg_to_con :
    ¬NDFPrimePaperProp31 {(PropFormula.atom (0 : ℕ)).neg.con} (PropFormula.atom (0 : ℕ)).con := by
  intro h
  have hs := evalQuad_sound h (fun _ ↦ ⟨true, false, false, true, fun _ ↦ rfl⟩)
    (fun B hB ↦ by rw [Set.mem_singleton_iff.mp hB]; rfl)
  cases hs

/-- `NDFPrimePaperProp31` is strictly weaker than `NDF`: e.g., `∘p ⊢_F ∘(¬p)` holds in `NDF`
by `conNegIntro`, whereas `NDFPrimePaperProp31 {∘p} (∘(¬p))` fails. -/
theorem exists_ndf_not_ndfPrimePaperProp31 :
    ∃ (Γ : Set (PropFormula ℕ)) (A : PropFormula ℕ),
      NDF Γ A ∧ ¬NDFPrimePaperProp31 Γ A :=
  ⟨{(PropFormula.atom 0).con}, (PropFormula.atom 0).neg.con,
    .conNegIntro (.ax (Set.mem_singleton _)), not_ndfPrimePaperProp31_con_to_con_neg⟩

end
end Papers.arxiv_2604_18526
