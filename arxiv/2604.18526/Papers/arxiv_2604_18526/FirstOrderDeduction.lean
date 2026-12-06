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

public import Papers.arxiv_2604_18526.FirstOrderTranslation

/-!
# Natural Deduction System $ND_{QF}$ for $QLET_F^+$

This module defines the natural deduction system `NDQF` ($ND_{QF}$) for $QLET_F^+$ over sentences
of `QFormula L`, together with well-formedness (`NDQF.isSent`), monotonicity (`NDQF.mono`),
translation along constant-injective language maps (`NDQF.mapLang`, `NDQF.mapConst`), and basic
derived rules for conjunction, disjunction, and non-classicality $\bullet A$.

## Main declarations

- `NDQF`: natural deduction derivability `Γ ⊢_{QF} A` on sentences of `QFormula L`.
- `NDQF.isSent`, `NDQF.mono`, `NDQF.mapLang`, `NDQF.mapConst`: structural invariance.
- `ndqf_and_comm`, `ndqf_or_comm`, `ndqf_incon_intro`, `ndqf_con_or_incon`,
  `ndqf_con_incon_explosion`: derived structural and non-classicality rules.

## Source correspondence

`QLETF+.tex`:
- **Section 4.1**, **Definition 4.1** (lines 1503–1731): `NDQF` and basic
  derivability properties.

## Formalization notes

- **Definition 4.1** (line 1668): the restriction placing $c$ outside $A$, $C$,
  and undischarged assumptions is printed on unary $I\forall F$ instead of binary $E\forall F$; here
  `NDQF.allNegRelElim` ($E\forall F$) carries the freshness side condition while
  `NDQF.allNegRelIntro` ($I\forall F$) is unrestricted.
-/

universe u v u' v'

namespace Papers.arxiv_2604_18526

open FirstOrder

public section

/-! ### 1. Natural Deduction System `NDQF` ($ND_{QF}$) -/

/-- Natural deduction derivability `Γ ⊢_{QF} A` ($ND_{QF}$) on sentences of `QFormula L`. The
freshness side condition is placed on binary `allNegRelElim` ($E\forall F$), while unary
`allNegRelIntro` ($I\forall F$) is unrestricted. -/
inductive NDQF {L : Language.{u, v}} : Set (QFormula L) → QFormula L → Prop
  | ax {Γ} {A : QFormula L} (h : A ∈ Γ) (hs : A.IsSent) : NDQF Γ A
  | weak {Γ Δ} {A : QFormula L} (hsub : Γ ⊆ Δ) (h : NDQF Γ A) : NDQF Δ A
  | andIntro {Γ} {A B : QFormula L} : NDQF Γ A → NDQF Γ B → NDQF Γ (A.and B)
  | andElimLeft {Γ} {A B : QFormula L} : NDQF Γ (A.and B) → NDQF Γ A
  | andElimRight {Γ} {A B : QFormula L} : NDQF Γ (A.and B) → NDQF Γ B
  | orIntroLeft {Γ} {A B : QFormula L} (hsB : B.IsSent) : NDQF Γ A → NDQF Γ (A.or B)
  | orIntroRight {Γ} {A B : QFormula L} (hsA : A.IsSent) : NDQF Γ B → NDQF Γ (A.or B)
  | orElim {Γ} {A B C : QFormula L} :
      NDQF Γ (A.or B) → NDQF (insert A Γ) C → NDQF (insert B Γ) C → NDQF Γ C
  | negAndIntroLeft {Γ} {A B : QFormula L} (hsB : B.IsSent) : NDQF Γ A.neg → NDQF Γ (A.and B).neg
  | negAndIntroRight {Γ} {A B : QFormula L} (hsA : A.IsSent) : NDQF Γ B.neg → NDQF Γ (A.and B).neg
  | negAndElim {Γ} {A B C : QFormula L} :
      NDQF Γ (A.and B).neg → NDQF (insert A.neg Γ) C → NDQF (insert B.neg Γ) C → NDQF Γ C
  | negOrIntro {Γ} {A B : QFormula L} : NDQF Γ A.neg → NDQF Γ B.neg → NDQF Γ (A.or B).neg
  | negOrElimLeft {Γ} {A B : QFormula L} : NDQF Γ (A.or B).neg → NDQF Γ A.neg
  | negOrElimRight {Γ} {A B : QFormula L} : NDQF Γ (A.or B).neg → NDQF Γ B.neg
  | dnIntro {Γ} {A : QFormula L} : NDQF Γ A → NDQF Γ A.neg.neg
  | dnElim {Γ} {A : QFormula L} : NDQF Γ A.neg.neg → NDQF Γ A
  | expCon {Γ} {A B : QFormula L} (hsB : B.IsSent) :
      NDQF Γ A.con → NDQF Γ A → NDQF Γ A.neg → NDQF Γ B
  | pemCon {Γ} {A : QFormula L} : NDQF Γ A.con → NDQF Γ (A.or A.neg)
  | conConIntro {Γ} {A : QFormula L} (hsA : A.IsSent) : NDQF Γ A.con.con
  | conNegIntro {Γ} {A : QFormula L} : NDQF Γ A.con → NDQF Γ A.neg.con
  | conNegElim {Γ} {A : QFormula L} : NDQF Γ A.neg.con → NDQF Γ A.con
  | andPosIntro {Γ} {A B : QFormula L} : NDQF Γ A.posRel → NDQF Γ B.posRel → NDQF Γ (A.and B).posRel
  | andNegIntroLeft {Γ} {A B : QFormula L} (hsB : B.IsSent) :
      NDQF Γ A.negRel → NDQF Γ (A.and B).negRel
  | andNegIntroRight {Γ} {A B : QFormula L} (hsA : A.IsSent) :
      NDQF Γ B.negRel → NDQF Γ (A.and B).negRel
  | orPosIntroLeft {Γ} {A B : QFormula L} (hsB : B.IsSent) :
      NDQF Γ A.posRel → NDQF Γ (A.or B).posRel
  | orPosIntroRight {Γ} {A B : QFormula L} (hsA : A.IsSent) :
      NDQF Γ B.posRel → NDQF Γ (A.or B).posRel
  | orNegIntro {Γ} {A B : QFormula L} : NDQF Γ A.negRel → NDQF Γ B.negRel → NDQF Γ (A.or B).negRel
  | andPosElimLeft {Γ} {A B : QFormula L} : NDQF Γ (A.and B).posRel → NDQF Γ A.posRel
  | andPosElimRight {Γ} {A B : QFormula L} : NDQF Γ (A.and B).posRel → NDQF Γ B.posRel
  | andNegElim {Γ} {A B C : QFormula L} :
      NDQF Γ (A.and B).negRel → NDQF (insert A.negRel Γ) C → NDQF (insert B.negRel Γ) C → NDQF Γ C
  | orPosElim {Γ} {A B C : QFormula L} :
      NDQF Γ (A.or B).posRel → NDQF (insert A.posRel Γ) C → NDQF (insert B.posRel Γ) C → NDQF Γ C
  | orNegElimLeft {Γ} {A B : QFormula L} : NDQF Γ (A.or B).negRel → NDQF Γ A.negRel
  | orNegElimRight {Γ} {A B : QFormula L} : NDQF Γ (A.or B).negRel → NDQF Γ B.negRel
  | allIntro {Γ} {x : ℕ} {A : QFormula L} {c : L.Constants} (hs : (A.all x).IsSent)
      (hcA : c ∉ A.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) :
      NDQF Γ (A.substConst x c) → NDQF Γ (A.all x)
  | allElim {Γ} {x : ℕ} {A : QFormula L} (c : L.Constants) :
      NDQF Γ (A.all x) → NDQF Γ (A.substConst x c)
  | exIntro {Γ} {x : ℕ} {A : QFormula L} (c : L.Constants) (hs : (A.ex x).IsSent) :
      NDQF Γ (A.substConst x c) → NDQF Γ (A.ex x)
  | exElim {Γ} {x : ℕ} {A C : QFormula L} {c : L.Constants}
      (hcA : c ∉ A.consts) (hcC : c ∉ C.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) :
      NDQF Γ (A.ex x) → NDQF (insert (A.substConst x c) Γ) C → NDQF Γ C
  | negAllIntro {Γ} {x : ℕ} {A : QFormula L} (c : L.Constants) (hs : (A.all x).IsSent) :
      NDQF Γ (A.substConst x c).neg → NDQF Γ (A.all x).neg
  | negAllElim {Γ} {x : ℕ} {A C : QFormula L} {c : L.Constants}
      (hcA : c ∉ A.consts) (hcC : c ∉ C.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) :
      NDQF Γ (A.all x).neg → NDQF (insert (A.substConst x c).neg Γ) C → NDQF Γ C
  | negExIntro {Γ} {x : ℕ} {A : QFormula L} {c : L.Constants} (hs : (A.ex x).IsSent)
      (hcA : c ∉ A.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) :
      NDQF Γ (A.substConst x c).neg → NDQF Γ (A.ex x).neg
  | negExElim {Γ} {x : ℕ} {A : QFormula L} (c : L.Constants) :
      NDQF Γ (A.ex x).neg → NDQF Γ (A.substConst x c).neg
  | cd {Γ} {x : ℕ} {B A : QFormula L} (hsB : B.IsSent) :
      NDQF Γ ((B.or A).all x) → NDQF Γ (B.or (A.all x))
  | allPosRelIntro {Γ} {x : ℕ} {A : QFormula L} {c : L.Constants} (hs : (A.all x).IsSent)
      (hcA : c ∉ A.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) :
      NDQF Γ (A.substConst x c).posRel → NDQF Γ (A.all x).posRel
  | allPosRelElim {Γ} {x : ℕ} {A : QFormula L} (c : L.Constants) :
      NDQF Γ (A.all x).posRel → NDQF Γ (A.substConst x c).posRel
  | exPosRelIntro {Γ} {x : ℕ} {A : QFormula L} (c : L.Constants) (hs : (A.ex x).IsSent) :
      NDQF Γ (A.substConst x c).posRel → NDQF Γ (A.ex x).posRel
  | exPosRelElim {Γ} {x : ℕ} {A C : QFormula L} {c : L.Constants}
      (hcA : c ∉ A.consts) (hcC : c ∉ C.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) :
      NDQF Γ (A.ex x).posRel → NDQF (insert (A.substConst x c).posRel Γ) C → NDQF Γ C
  | allNegRelIntro {Γ} {x : ℕ} {A : QFormula L} (c : L.Constants) (hs : (A.all x).IsSent) :
      NDQF Γ (A.substConst x c).negRel → NDQF Γ (A.all x).negRel
  | allNegRelElim {Γ} {x : ℕ} {A C : QFormula L} {c : L.Constants}
      (hcA : c ∉ A.consts) (hcC : c ∉ C.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) :
      NDQF Γ (A.all x).negRel → NDQF (insert (A.substConst x c).negRel Γ) C → NDQF Γ C
  | exNegRelIntro {Γ} {x : ℕ} {A : QFormula L} {c : L.Constants} (hs : (A.ex x).IsSent)
      (hcA : c ∉ A.consts) (hcΓ : ∀ G ∈ Γ, c ∉ G.consts) :
      NDQF Γ (A.substConst x c).negRel → NDQF Γ (A.ex x).negRel
  | exNegRelElim {Γ} {x : ℕ} {A : QFormula L} (c : L.Constants) :
      NDQF Γ (A.ex x).negRel → NDQF Γ (A.substConst x c).negRel
  | cdPosRel {Γ} {x : ℕ} {B A : QFormula L} (hsB : B.IsSent) :
      NDQF Γ ((B.or A.posRel).all x) → NDQF Γ (B.or (A.all x).posRel)

/-! ### 2. Well-Formedness, Language Functoriality, and Derived Rules -/

section BasicProps
variable {L : Language.{u, v}}

/-- Every derived conclusion in `NDQF` is a valid sentence (`A.IsSent`). -/
theorem NDQF.isSent {Γ : Set (QFormula L)} {A : QFormula L} (h : NDQF Γ A) : A.IsSent := by
  induction h with
  | ax _ hs | allIntro hs _ _ _ | exIntro _ hs _ | negAllIntro _ hs _ | negExIntro hs _ _ _
  | conConIntro hs => exact hs
  | weak _ _ ih | dnIntro _ ih | dnElim _ ih | conNegIntro _ ih | conNegElim _ ih
  | orElim _ _ _ _ _ ih | negAndElim _ _ _ _ _ ih | andNegElim _ _ _ _ _ ih
  | orPosElim _ _ _ _ _ ih | exElim _ _ _ _ _ _ ih | negAllElim _ _ _ _ _ _ ih
  | exPosRelElim _ _ _ _ _ _ ih | allNegRelElim _ _ _ _ _ _ ih => exact ih
  | andIntro _ _ i1 i2 => exact (QFormula.isSent_and _ _).mpr ⟨i1, i2⟩
  | andElimLeft _ i => exact ((QFormula.isSent_and _ _).mp i).1
  | andElimRight _ i => exact ((QFormula.isSent_and _ _).mp i).2
  | orIntroLeft hsB _ i => exact (QFormula.isSent_or _ _).mpr ⟨i, hsB⟩
  | orIntroRight hsA _ i => exact (QFormula.isSent_or _ _).mpr ⟨hsA, i⟩
  | negAndIntroLeft hsB _ i => exact (QFormula.isSent_and _ _).mpr ⟨i, hsB⟩
  | negAndIntroRight hsA _ i => exact (QFormula.isSent_and _ _).mpr ⟨hsA, i⟩
  | negOrIntro _ _ i1 i2 => exact (QFormula.isSent_or _ _).mpr ⟨i1, i2⟩
  | negOrElimLeft _ i => exact ((QFormula.isSent_and _ _).mp ((QFormula.isSent_neg _).mp i)).1
  | negOrElimRight _ i => exact ((QFormula.isSent_and _ _).mp ((QFormula.isSent_neg _).mp i)).2
  | expCon hsB _ _ _ => exact hsB
  | pemCon _ i => exact (QFormula.isSent_or _ _).mpr ⟨i, i⟩
  | andPosIntro _ _ i1 i2 =>
    rw [QFormula.isSent_posRel, QFormula.isSent_and]
    exact ⟨(QFormula.isSent_posRel _).mp i1, (QFormula.isSent_posRel _).mp i2⟩
  | andNegIntroLeft hsB _ i =>
    rw [QFormula.isSent_negRel, QFormula.isSent_and]
    exact ⟨(QFormula.isSent_negRel _).mp i, hsB⟩
  | andNegIntroRight hsA _ i =>
    rw [QFormula.isSent_negRel, QFormula.isSent_and]
    exact ⟨hsA, (QFormula.isSent_negRel _).mp i⟩
  | orPosIntroLeft hsB _ i =>
    rw [QFormula.isSent_posRel, QFormula.isSent_or]
    exact ⟨(QFormula.isSent_posRel _).mp i, hsB⟩
  | orPosIntroRight hsA _ i =>
    rw [QFormula.isSent_posRel, QFormula.isSent_or]
    exact ⟨hsA, (QFormula.isSent_posRel _).mp i⟩
  | orNegIntro _ _ i1 i2 =>
    rw [QFormula.isSent_negRel, QFormula.isSent_or]
    exact ⟨(QFormula.isSent_negRel _).mp i1, (QFormula.isSent_negRel _).mp i2⟩
  | andPosElimLeft _ i =>
    exact (QFormula.isSent_posRel _).mpr
      ((QFormula.isSent_and _ _).mp ((QFormula.isSent_posRel _).mp i)).1
  | andPosElimRight _ i =>
    exact (QFormula.isSent_posRel _).mpr
      ((QFormula.isSent_and _ _).mp ((QFormula.isSent_posRel _).mp i)).2
  | orNegElimLeft _ i =>
    exact (QFormula.isSent_negRel _).mpr
      ((QFormula.isSent_or _ _).mp ((QFormula.isSent_negRel _).mp i)).1
  | orNegElimRight _ i =>
    exact (QFormula.isSent_negRel _).mpr
      ((QFormula.isSent_or _ _).mp ((QFormula.isSent_negRel _).mp i)).2
  | allElim c _ i => exact i.substConst_of_all c
  | negExElim c _ i => exact ((QFormula.isSent_neg _).mp i).substConst_of_ex c
  | cd hsB _ i =>
    rw [QFormula.isSent_or]; refine ⟨hsB, ?_⟩
    rw [QFormula.isSent_iff, QFormula.freeVars_all, QFormula.noVoidQuantifiers_all] at i ⊢
    simp only [QFormula.freeVars_or, QFormula.noVoidQuantifiers_or, hsB.1, Finset.empty_union] at i
    exact ⟨i.1, i.2.1, i.2.2.2⟩
  | allPosRelIntro hs _ _ _ => exact (QFormula.isSent_posRel _).mpr hs
  | allPosRelElim c _ i =>
    rw [QFormula.isSent_posRel]
    exact ((QFormula.isSent_posRel _).mp i).substConst_of_all c
  | exPosRelIntro _ hs _ => exact (QFormula.isSent_posRel _).mpr hs
  | allNegRelIntro _ hs _ => exact (QFormula.isSent_negRel _).mpr hs
  | exNegRelIntro hs _ _ _ => exact (QFormula.isSent_negRel _).mpr hs
  | exNegRelElim c _ i =>
    rw [QFormula.isSent_negRel]
    exact ((QFormula.isSent_negRel _).mp i).substConst_of_ex c
  | cdPosRel hsB _ i =>
    rw [QFormula.isSent_or, QFormula.isSent_posRel]; refine ⟨hsB, ?_⟩
    rw [QFormula.isSent_iff, QFormula.freeVars_all, QFormula.noVoidQuantifiers_all] at i ⊢
    simp only [QFormula.freeVars_or, QFormula.freeVars_posRel, QFormula.noVoidQuantifiers_or,
      QFormula.noVoidQuantifiers_posRel, hsB.1, Finset.empty_union] at i
    exact ⟨i.1, i.2.1, i.2.2.2⟩

/-- Monotonicity (weakening) for `NDQF`. -/
theorem NDQF.mono {Γ Δ : Set (QFormula L)} {A : QFormula L} (h : NDQF Γ A) (hsub : Γ ⊆ Δ) :
    NDQF Δ A := NDQF.weak hsub h

/-- Translation of an `NDQF` derivation along a constant-injective language homomorphism. -/
theorem NDQF.mapLang {L' : Language.{u', v'}} (ϕ : L →ᴸ L')
    (hinj : Function.Injective (@ϕ.onFunction 0)) {Γ : Set (QFormula L)} {A : QFormula L}
    (h : NDQF Γ A) : NDQF (QFormula.mapLang ϕ '' Γ) (A.mapLang ϕ) := by
  have hmem_c : ∀ {c : L.Constants} {B : QFormula L},
      ϕ.onFunction c ∈ (B.mapLang ϕ).consts → c ∈ B.consts := by
    rintro c B hc; rw [QFormula.consts_mapLang] at hc
    rcases hc with ⟨d, hd, hcd⟩; exact hinj hcd ▸ hd
  induction h with
  | ax hm hs => exact .ax (Set.mem_image_of_mem _ hm) ((QFormula.isSent_mapLang ϕ _).mpr hs)
  | weak hsub _ ih => exact .weak (Set.image_mono hsub) ih
  | andIntro _ _ i1 i2 => exact .andIntro i1 i2
  | andElimLeft _ i => exact .andElimLeft i
  | andElimRight _ i => exact .andElimRight i
  | orIntroLeft hsB _ i => exact .orIntroLeft ((QFormula.isSent_mapLang ϕ _).mpr hsB) i
  | orIntroRight hsA _ i => exact .orIntroRight ((QFormula.isSent_mapLang ϕ _).mpr hsA) i
  | orElim _ _ _ i1 i2 i3 => rw [Set.image_insert_eq] at i2 i3; exact .orElim i1 i2 i3
  | negAndIntroLeft hsB _ i =>
    exact .negAndIntroLeft ((QFormula.isSent_mapLang ϕ _).mpr hsB) i
  | negAndIntroRight hsA _ i =>
    exact .negAndIntroRight ((QFormula.isSent_mapLang ϕ _).mpr hsA) i
  | negAndElim _ _ _ i1 i2 i3 =>
    rw [Set.image_insert_eq] at i2 i3; exact .negAndElim i1 i2 i3
  | negOrIntro _ _ i1 i2 => exact .negOrIntro i1 i2
  | negOrElimLeft _ i => exact .negOrElimLeft i
  | negOrElimRight _ i => exact .negOrElimRight i
  | dnIntro _ i => exact .dnIntro i
  | dnElim _ i => exact .dnElim i
  | expCon hsB _ _ _ i1 i2 i3 =>
    exact .expCon ((QFormula.isSent_mapLang ϕ _).mpr hsB) i1 i2 i3
  | pemCon _ i => exact .pemCon i
  | conConIntro hsA => exact .conConIntro ((QFormula.isSent_mapLang ϕ _).mpr hsA)
  | conNegIntro _ i => exact .conNegIntro i
  | conNegElim _ i => exact .conNegElim i
  | andPosIntro _ _ i1 i2 => exact .andPosIntro i1 i2
  | andNegIntroLeft hsB _ i =>
    exact .andNegIntroLeft ((QFormula.isSent_mapLang ϕ _).mpr hsB) i
  | andNegIntroRight hsA _ i =>
    exact .andNegIntroRight ((QFormula.isSent_mapLang ϕ _).mpr hsA) i
  | orPosIntroLeft hsB _ i =>
    exact .orPosIntroLeft ((QFormula.isSent_mapLang ϕ _).mpr hsB) i
  | orPosIntroRight hsA _ i =>
    exact .orPosIntroRight ((QFormula.isSent_mapLang ϕ _).mpr hsA) i
  | orNegIntro _ _ i1 i2 => exact .orNegIntro i1 i2
  | andPosElimLeft _ i => exact .andPosElimLeft i
  | andPosElimRight _ i => exact .andPosElimRight i
  | andNegElim _ _ _ i1 i2 i3 => rw [Set.image_insert_eq] at i2 i3; exact .andNegElim i1 i2 i3
  | orPosElim _ _ _ i1 i2 i3 => rw [Set.image_insert_eq] at i2 i3; exact .orPosElim i1 i2 i3
  | orNegElimLeft _ i => exact .orNegElimLeft i
  | orNegElimRight _ i => exact .orNegElimRight i
  | allIntro hs hcA hcΓ _ i =>
    rw [QFormula.substConst_mapLang] at i
    exact .allIntro ((QFormula.isSent_mapLang ϕ _).mpr hs) (fun hm ↦ hcA (hmem_c hm))
      (by rintro _ ⟨G, hG, rfl⟩ hm; exact hcΓ G hG (hmem_c hm)) i
  | allElim c _ i => simpa only [QFormula.substConst_mapLang] using .allElim (ϕ.onFunction c) i
  | exIntro c hs _ i =>
    rw [QFormula.substConst_mapLang] at i
    exact .exIntro (ϕ.onFunction c) ((QFormula.isSent_mapLang ϕ _).mpr hs) i
  | exElim hcA hcC hcΓ _ _ i1 i2 =>
    rw [Set.image_insert_eq, QFormula.substConst_mapLang] at i2
    exact .exElim (fun hm ↦ hcA (hmem_c hm)) (fun hm ↦ hcC (hmem_c hm))
      (by rintro _ ⟨G, hG, rfl⟩ hm; exact hcΓ G hG (hmem_c hm)) i1 i2
  | negAllIntro c hs _ i =>
    rw [QFormula.mapLang_neg, QFormula.substConst_mapLang] at i
    exact .negAllIntro (ϕ.onFunction c) ((QFormula.isSent_mapLang ϕ _).mpr hs) i
  | negAllElim hcA hcC hcΓ _ _ i1 i2 =>
    rw [Set.image_insert_eq, QFormula.mapLang_neg, QFormula.substConst_mapLang] at i2
    exact .negAllElim (fun hm ↦ hcA (hmem_c hm)) (fun hm ↦ hcC (hmem_c hm))
      (by rintro _ ⟨G, hG, rfl⟩ hm; exact hcΓ G hG (hmem_c hm)) i1 i2
  | negExIntro hs hcA hcΓ _ i =>
    rw [QFormula.mapLang_neg, QFormula.substConst_mapLang] at i
    exact .negExIntro ((QFormula.isSent_mapLang ϕ _).mpr hs) (fun hm ↦ hcA (hmem_c hm))
      (by rintro _ ⟨G, hG, rfl⟩ hm; exact hcΓ G hG (hmem_c hm)) i
  | negExElim c _ i =>
    simpa only [QFormula.mapLang_neg, QFormula.substConst_mapLang] using
      .negExElim (ϕ.onFunction c) i
  | cd hsB _ i => exact .cd ((QFormula.isSent_mapLang ϕ _).mpr hsB) i
  | allPosRelIntro hs hcA hcΓ _ i =>
    rw [QFormula.mapLang_posRel, QFormula.substConst_mapLang] at i
    exact .allPosRelIntro ((QFormula.isSent_mapLang ϕ _).mpr hs) (fun hm ↦ hcA (hmem_c hm))
      (by rintro _ ⟨G, hG, rfl⟩ hm; exact hcΓ G hG (hmem_c hm)) i
  | allPosRelElim c _ i =>
    simpa only [QFormula.mapLang_posRel, QFormula.substConst_mapLang] using
      .allPosRelElim (ϕ.onFunction c) i
  | exPosRelIntro c hs _ i =>
    rw [QFormula.mapLang_posRel, QFormula.substConst_mapLang] at i
    exact .exPosRelIntro (ϕ.onFunction c) ((QFormula.isSent_mapLang ϕ _).mpr hs) i
  | exPosRelElim hcA hcC hcΓ _ _ i1 i2 =>
    rw [Set.image_insert_eq, QFormula.mapLang_posRel, QFormula.substConst_mapLang] at i2
    exact .exPosRelElim (fun hm ↦ hcA (hmem_c hm)) (fun hm ↦ hcC (hmem_c hm))
      (by rintro _ ⟨G, hG, rfl⟩ hm; exact hcΓ G hG (hmem_c hm)) i1 i2
  | allNegRelIntro c hs _ i =>
    rw [QFormula.mapLang_negRel, QFormula.substConst_mapLang] at i
    exact .allNegRelIntro (ϕ.onFunction c) ((QFormula.isSent_mapLang ϕ _).mpr hs) i
  | allNegRelElim hcA hcC hcΓ _ _ i1 i2 =>
    rw [Set.image_insert_eq, QFormula.mapLang_negRel, QFormula.substConst_mapLang] at i2
    exact .allNegRelElim (fun hm ↦ hcA (hmem_c hm)) (fun hm ↦ hcC (hmem_c hm))
      (by rintro _ ⟨G, hG, rfl⟩ hm; exact hcΓ G hG (hmem_c hm)) i1 i2
  | exNegRelIntro hs hcA hcΓ _ i =>
    rw [QFormula.mapLang_negRel, QFormula.substConst_mapLang] at i
    exact .exNegRelIntro ((QFormula.isSent_mapLang ϕ _).mpr hs) (fun hm ↦ hcA (hmem_c hm))
      (by rintro _ ⟨G, hG, rfl⟩ hm; exact hcΓ G hG (hmem_c hm)) i
  | exNegRelElim c _ i =>
    simpa only [QFormula.mapLang_negRel, QFormula.substConst_mapLang] using
      .exNegRelElim (ϕ.onFunction c) i
  | cdPosRel hsB _ i => exact .cdPosRel ((QFormula.isSent_mapLang ϕ _).mpr hsB) i

/-- Translation of an `NDQF` derivation along an injective map on constants. -/
theorem NDQF.mapConst (f : L.Constants → L.Constants) (hf : Function.Injective f)
    {Γ : Set (QFormula L)} {A : QFormula L} (h : NDQF Γ A) :
    NDQF (QFormula.mapConst f '' Γ) (A.mapConst f) := by
  have h1 := NDQF.mapLang (QFormula.ofConstMap f) hf h
  have himg : QFormula.mapLang (QFormula.ofConstMap f) '' Γ = QFormula.mapConst f '' Γ := by
    ext B; simp
  rwa [himg, QFormula.mapLang_ofConstMap] at h1

/-- Commutativity of conjunction in `NDQF`: `Γ ⊢_{QF} A ∧ B → Γ ⊢_{QF} B ∧ A`. -/
theorem ndqf_and_comm {Γ : Set (QFormula L)} {A B : QFormula L} (h : NDQF Γ (A.and B)) :
    NDQF Γ (B.and A) := .andIntro (.andElimRight h) (.andElimLeft h)

/-- Commutativity of disjunction in `NDQF`: `Γ ⊢_{QF} A ∨ B → Γ ⊢_{QF} B ∨ A`. -/
theorem ndqf_or_comm {Γ : Set (QFormula L)} {A B : QFormula L} (h : NDQF Γ (A.or B)) :
    NDQF Γ (B.or A) :=
  have hs := (QFormula.isSent_or _ _).mp h.isSent
  .orElim h (.orIntroRight hs.2 (.ax (Set.mem_insert _ _) hs.1))
    (.orIntroLeft hs.1 (.ax (Set.mem_insert _ _) hs.2))

/-- Derived rule `I•`: `Γ ⊢_{QF} A → Γ ⊢_{QF} ¬A → Γ ⊢_{QF} •A`. -/
theorem ndqf_incon_intro {Γ : Set (QFormula L)} {A : QFormula L} (hA : NDQF Γ A)
    (hnA : NDQF Γ A.neg) : NDQF Γ A.incon := by
  have hsA := hA.isSent
  refine .orElim (.pemCon (.conConIntro hsA)) ?_ (.ax (Set.mem_insert _ _) hsA)
  exact .expCon hsA (.ax (Set.mem_insert _ _) hsA) (hA.mono (Set.subset_insert _ _))
    (hnA.mono (Set.subset_insert _ _))

/-- Derived rule `Comp`: `Γ ⊢_{QF} ∘A ∨ •A` for any sentence `A`. -/
theorem ndqf_con_or_incon {Γ : Set (QFormula L)} {A : QFormula L} (hsA : A.IsSent) :
    NDQF Γ (A.con.or A.incon) := .pemCon (.conConIntro hsA)

/-- Derived rule `Cons`: `Γ ⊢_{QF} ∘A → Γ ⊢_{QF} •A → Γ ⊢_{QF} B` for any sentence `B`. -/
theorem ndqf_con_incon_explosion {Γ : Set (QFormula L)} {A B : QFormula L} (hsB : B.IsSent)
    (hc : NDQF Γ A.con) (hi : NDQF Γ A.incon) : NDQF Γ B :=
  .expCon hsB (.conConIntro ((QFormula.isSent_con _).mp hc.isSent)) hc hi

end BasicProps
end
end Papers.arxiv_2604_18526
